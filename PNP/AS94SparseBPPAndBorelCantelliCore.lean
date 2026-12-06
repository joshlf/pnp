/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AS94PMeasureUnionAndConservationCore

/-!
# Allender–Strauss (1994): `SPARSE`, `BPP` Measure Theorems, and Random Oracles

This module develops the core complexity-theoretic applications of Eric Allender and Martin Strauss,
*"Measure on Small Complexity Classes, with Applications for BPP"*, *Proceedings of the 35th Annual
Symposium on Foundations of Computer Science (FOCS '94)*, pp. 807–818, IEEE Computer Society, 1994
(`doi:10.1109/sfcs.1994.365713`):

## Contents

1. **Relativization Closure (`P^P = P`), Finite Patching, and Subexponential `E_{1/r}`-Measure (`Section 1`):**
   - Query-count and query-length soundness (`evalProg_query_bounds`), syntactic oracle inlining
     (`inlineOracle`), relativization closure `inPA_trans_inP` (`InP A → InPA A L → InP L`), and
     finite patching (`inPA_of_eventually_eq`).
   - Exact subexponential resource-bounded measure `EepsMartingale r` / `HasEepsMeasureZero r`
     (time `2^{O(n^{1/r})}`) sitting strictly between `P`-measure and Lutz `E`-measure
     (`hasPMeasureZero_imp_hasEepsMeasureZero`, `hasEepsMeasureZero_imp_hasEMeasureZero`).
2. **`TALLY`, Polynomial-Density Sparse Classes, and Full `SPARSE` (`Section 2`):**
   - Unconditional `HasPMeasureZero {L | IsTally L}` (`hasPMeasureZero_tally`) and unconditional
     `HasPMeasureZero {L | IsSparseWith (fun n => c * (n + 1) ^ k) L}` for every fixed polynomial
     density bound (`hasPMeasureZero_sparseWith`).
   - Unconditional `HasEMeasureZero {L | IsPolySparse L}` (`hasEMeasureZero_polySparse`) via a
     single `(3/2, 1/2)` exponential martingale.
3. **`BPP`, Pure-`ℚ` Majority Amplification, and Oracle-Derandomization Core (`Section 3`):**
   - Concrete `BPPProg`, `InBPP`, `inP_subset_inBPP`, `LogBPPProg`, and `InLogBPP`, plus pure-`ℚ`
     majority-vote error amplification (`majority_error_le_pow_eight_ninths`,
     `bpp_amplify_error_pow_two`).
   - Unconditional sharpness barrier `hasPMeasureZero_badOracles_implies_inP` /
     `hasPMeasureZero_badOracles_iff_inP` showing that `HasPMeasureZero {A | ¬ InPA A L}` already
     forces `L ∈ InP` (via `¬ HasPMeasureZero InP` and `P^P = P`).
   - Shared injective oracle-addressing (`bppAddr`), majority-vote derandomization predicates
     (`bppDerandScore`, `bppDerandLang`, `bppDerandLang_ne_imp_half_bad`), and exact single-trial
     conditional-expectation martingales (`bppTrialMart`, `isMartingale_bppTrialMart`,
     `bppTrialMart_full_bad_ge`), consumed by `PNP.AS94DependencyOrderAndSharpnessTheorem` to prove
     the Allender–Strauss `E_{1/r}`, `E`, and `LogBPP` `P`-measure theorems.
-/

set_option autoImplicit false

namespace PNP.AS94SparseBPPAndBorelCantelliCore

open scoped BigOperators
open PNP.AS94OrderMartingaleAndPMeasureCore PNP.AS94PMeasureUnionAndConservationCore

/-! ## Section 1: Relativization Closure (`P^P = P`), Finite Patching, and `E_{1/r}`-Measure -/

/-- `(valToWord v).length + 1 ≤ valSize v` for every `Val`. -/
theorem valToWord_length_lt_valSize (v : Val) : (valToWord v).length + 1 ≤ valSize v := by
  cases v with
  | nil => simp [valToWord, valSize]
  | word w => simp [valToWord, valSize]
  | rat q => have := one_le_valSize (.rat q); simp only [valToWord, List.length_nil]; omega
  | pair a b => have := one_le_valSize (.pair a b); simp only [valToWord, List.length_nil]; omega

/-- Mutual query-count and query-length soundness for `evalProg` and `evalRepeat`:
every halting run emits at most `fuel - r` queries, each of length `< maxEnvSize env + (fuel - r)`. -/
theorem evalProg_query_bounds_mutual :
    ∀ fuel,
      (∀ A env p v tr r, evalProg A fuel env p = some (v, tr, r) →
        tr.length ≤ fuel - r ∧ ∀ q ∈ tr, q.length + 1 ≤ maxEnvSize env + (fuel - r)) ∧
      (∀ A env step cnt acc v tr r, evalRepeat A fuel env step cnt acc = some (v, tr, r) →
        tr.length ≤ fuel - r ∧
        ∀ q ∈ tr, q.length + 1 ≤ max (valSize acc) (maxEnvSize env) + (fuel - r)) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
        exact ⟨fun _ _ _ _ _ _ h => by simp [evalProg] at h,
               fun _ _ _ _ _ _ _ _ h => by simp [evalRepeat] at h⟩
    | succ f =>
      have ihP := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihR := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).2
      constructor
      · intro A env p v tr r h
        cases p with
        | var _ =>
            simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; exact ⟨by simp, fun _ hq => by cases hq⟩
        | constVal _ =>
            simp only [evalProg, chargeCost] at h; split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩; exact ⟨by simp, fun _ hq => by cases hq⟩
            · cases h
        | prim _ e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := chargeCost_rem_le h2; rw [min_eq_left hf₂]
            have htr2 : tr₂ = [] := by unfold chargeCost at h2; split at h2 <;> simp_all
            subst htr2
            rcases ihP f (le_refl f) A env e v₁ tr₁ f₁ h1 with ⟨hl, hq⟩
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            simp only [List.append_nil] at hqm
            exact le_trans (hq q hqm) (by omega)
        | query e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := chargeCost_rem_le h2; rw [min_eq_left hf₂]
            have htr2 : tr₂ = [valToWord v₁] ∧ (valToWord v₁).length + 1 ≤ f₁ - f₂ := by
              dsimp only at h2; unfold chargeCost at h2; split at h2
              · simp only [Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨rfl, by omega⟩
              · cases h2
            rcases htr2 with ⟨rfl, hcost⟩
            rcases ihP f (le_refl f) A env e v₁ tr₁ f₁ h1 with ⟨hl, hq⟩
            have hsz := evalProg_valSize_le h1
            have hwl := valToWord_length_lt_valSize v₁
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            simp only [List.mem_append, List.mem_singleton] at hqm
            rcases hqm with hqm | rfl
            · exact le_trans (hq q hqm) (by omega)
            · omega
        | mkPair e₁ e₂ =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            rcases evalBind_eq_some h2 with ⟨v₂, tr₂a, f₂a, tr₂b, f₂b, h2a, h2b, rfl, rfl⟩
            have hf₂a := evalProg_rem_le h2a; rw [min_eq_left hf₂a] at h2b ⊢
            have hf₂b := chargeCost_rem_le h2b
            rw [min_eq_left hf₂b, min_eq_left (le_trans hf₂b hf₂a)]
            have htrb : tr₂b = [] := by unfold chargeCost at h2b; split at h2b <;> simp_all
            subst htrb
            rcases ihP f (le_refl f) A env e₁ v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A env e₂ v₂ tr₂a f₂a h2a with ⟨hl2, hq2⟩
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            simp only [List.append_nil, List.mem_append] at hqm
            rcases hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by omega)
            · exact le_trans (hq2 q hqm) (by omega)
        | ite c t e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨vc, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env c vc tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A env _ v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by omega)
            · exact le_trans (hq2 q hqm) (by omega)
        | letIn e₁ e₂ =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env e₁ v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A (v₁ :: env) e₂ v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by omega)
            · have := hq2 q hqm; simp only [maxEnvSize] at this; omega
        | call arg sub =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨va, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env arg va tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A [va] sub v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1
            have hva := one_le_valSize va
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by omega)
            · have := hq2 q hqm; simp only [maxEnvSize] at this; omega
        | repeatW ci step =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨vci, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env ci vci tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihR f₁ hf₁ A env step _ _ v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1
            have hvci := one_le_valSize vci
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by omega)
            · have := hq2 q hqm
              cases vci with
              | pair c i => simp only [valSize] at hsz; dsimp only at this; omega
              | _ => dsimp only at this; simp only [valSize] at this; omega
        | simProg e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            rcases ihP f (le_refl f) A env e v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            have h2info : tr₂ = [] ∧ f₂ ≤ f₁ := by
              split at h2
              · split at h2
                · simp only [Option.some.injEq, Prod.mk.injEq] at h2
                  rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨rfl, by omega⟩
                · cases h2
              · simp only [Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨rfl, le_refl _⟩
            rcases h2info with ⟨rfl, hf₂⟩
            rw [min_eq_left hf₂]
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            simp only [List.append_nil] at hqm
            exact le_trans (hq1 q hqm) (by omega)
      · intro A env step cnt acc v tr r h
        cases cnt with
        | zero =>
            simp only [evalRepeat, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, rfl⟩; exact ⟨by simp, fun _ hq => by cases hq⟩
        | succ m =>
            rw [evalRepeat] at h
            rcases evalBind_eq_some h with ⟨acc', tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A (acc :: env) step acc' tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihR f₁ hf₁ A env step m acc' v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1
            refine ⟨by simp; omega, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · have := hq1 q hqm; simp only [maxEnvSize] at this; omega
            · have := hq2 q hqm; simp only [maxEnvSize] at hsz; omega

/-- Query-count and query-length soundness corollary for `evalProg`. -/
theorem evalProg_query_bounds {A : Oracle} {fuel : ℕ} {env : List Val} {p : WordProg}
    {v : Val} {tr : List Word} {r : ℕ} (h : evalProg A fuel env p = some (v, tr, r)) :
    tr.length ≤ fuel - r ∧ ∀ q ∈ tr, q.length + 1 ≤ maxEnvSize env + (fuel - r) :=
  (evalProg_query_bounds_mutual fuel).1 A env p v tr r h

/-- Syntactic oracle inlining: replaces every `.query e` in `p` by a `.call` to oracle decider `pA`. -/
def inlineOracle (pA : WordProg) : WordProg → WordProg
  | .var i => .var i
  | .constVal v => .constVal v
  | .mkPair e₁ e₂ => .mkPair (inlineOracle pA e₁) (inlineOracle pA e₂)
  | .prim op e => .prim op (inlineOracle pA e)
  | .ite c t e => .ite (inlineOracle pA c) (inlineOracle pA t) (inlineOracle pA e)
  | .letIn e₁ e₂ => .letIn (inlineOracle pA e₁) (inlineOracle pA e₂)
  | .query e => .call (.prim .toWord (inlineOracle pA e)) pA
  | .call arg sub => .call (inlineOracle pA arg) (inlineOracle pA sub)
  | .repeatW ci step => .repeatW (inlineOracle pA ci) (inlineOracle pA step)
  | .simProg e => .simProg (inlineOracle pA e)

/-- If `pA` is oracle-free, then `inlineOracle pA p` is oracle-free for every `p`. -/
theorem inlineOracle_isOracleFree {pA : WordProg} (hof : pA.isOracleFree = true) :
    ∀ p : WordProg, (inlineOracle pA p).isOracleFree = true
  | .var _ | .constVal _ => rfl
  | .mkPair e₁ e₂ => by
      simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof e₁,
        inlineOracle_isOracleFree hof e₂]
  | .prim _ e => by simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof e]
  | .ite c t e => by
      simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof c,
        inlineOracle_isOracleFree hof t, inlineOracle_isOracleFree hof e]
  | .letIn e₁ e₂ => by
      simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof e₁,
        inlineOracle_isOracleFree hof e₂]
  | .query e => by
      simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof e, hof]
  | .call a s => by
      simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof a,
        inlineOracle_isOracleFree hof s]
  | .repeatW ci st => by
      simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof ci,
        inlineOracle_isOracleFree hof st]
  | .simProg e => by simp [inlineOracle, WordProg.isOracleFree, inlineOracle_isOracleFree hof e]

/-- Mutual simulation soundness for `inlineOracle`: inlining an oracle decider `pA` running in
fuel `B` on every queried string simulates `evalProg A` in fuel `(fuel - r) + tr.length * (B + 6)`. -/
theorem evalProg_inlineOracle_mutual (A : Oracle) (pA : WordProg) (B : ℕ) :
    ∀ fuel,
      (∀ env p v tr r, evalProg A fuel env p = some (v, tr, r) →
        (∀ q ∈ tr, RunsIn emptyOracle [.word q] pA B (boolVal (A q)) []) →
        RunsIn emptyOracle env (inlineOracle pA p) ((fuel - r) + tr.length * (B + 6)) v []) ∧
      (∀ env step cnt acc v tr r, evalRepeat A fuel env step cnt acc = some (v, tr, r) →
        (∀ q ∈ tr, RunsIn emptyOracle [.word q] pA B (boolVal (A q)) []) →
        ∀ F, (fuel - r) + tr.length * (B + 6) ≤ F →
          ∃ r', evalRepeat emptyOracle F env (inlineOracle pA step) cnt acc = some (v, [], r') ∧
            F - ((fuel - r) + tr.length * (B + 6)) ≤ r') := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
        exact ⟨fun _ _ _ _ _ h _ => by simp [evalProg] at h,
               fun _ _ _ _ _ _ _ h _ => by simp [evalRepeat] at h⟩
    | succ f =>
      have ihP := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).1
      have ihR := fun m (hm : m ≤ f) => (ih m (Nat.lt_succ_of_le hm)).2
      constructor
      · intro env p v tr r h hA
        cases p with
        | var i =>
            simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact runsIn_mono (runsIn_var emptyOracle env i) (by simp)
        | constVal c =>
            simp only [evalProg, chargeCost] at h; split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              exact runsIn_mono (runsIn_const emptyOracle env c) (by simp; omega)
            · cases h
        | prim op e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := chargeCost_rem_le h2; rw [min_eq_left hf₂]
            have h2' : v = evalPrim op v₁ ∧ tr₂ = [] ∧ primCost op v₁ ≤ f₁ - f₂ := by
              unfold chargeCost at h2; split at h2
              · simp only [Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
              · cases h2
            rcases h2' with ⟨rfl, rfl, hcost⟩
            have he := ihP f (le_refl f) env e v₁ tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            exact runsIn_mono (runsIn_prim (op := op) he) (by simp; omega)
        | query e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := chargeCost_rem_le h2; rw [min_eq_left hf₂]
            have h2' : v = boolVal (A (valToWord v₁)) ∧ tr₂ = [valToWord v₁] ∧
                (valToWord v₁).length + 1 ≤ f₁ - f₂ := by
              dsimp only at h2; unfold chargeCost at h2; split at h2
              · simp only [Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
              · cases h2
            rcases h2' with ⟨rfl, rfl, hcost⟩
            have he := ihP f (le_refl f) env e v₁ tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            have htw := runsIn_prim (op := .toWord) he
            simp only [evalPrim] at htw
            have hq := hA (valToWord v₁) (List.mem_append_right _ (List.mem_singleton_self _))
            have hcall := runsIn_call htw hq
            simp only [List.append_nil] at hcall
            refine runsIn_mono hcall ?_
            have hpc : primCost .toWord v₁ = (valToWord v₁).length + 1 := rfl
            rw [hpc]
            simp only [List.length_append, List.length_singleton]
            have hmul : (tr₁.length + 1) * (B + 6) = tr₁.length * (B + 6) + (B + 6) := by ring
            omega
        | mkPair e₁ e₂ =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            rcases evalBind_eq_some h2 with ⟨v₂, tr₂a, f₂a, tr₂b, f₂b, h2a, h2b, rfl, rfl⟩
            have hf₂a := evalProg_rem_le h2a; rw [min_eq_left hf₂a] at h2b ⊢
            have hf₂b := chargeCost_rem_le h2b
            rw [min_eq_left hf₂b, min_eq_left (le_trans hf₂b hf₂a)]
            have h2b' : v = .pair v₁ v₂ ∧ tr₂b = [] ∧ valSize (.pair v₁ v₂) ≤ f₂a - f₂b := by
              unfold chargeCost at h2b; split at h2b
              · simp only [Option.some.injEq, Prod.mk.injEq] at h2b
                rcases h2b with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, by omega⟩
              · cases h2b
            rcases h2b' with ⟨rfl, rfl, hcost⟩
            have he1 := ihP f (le_refl f) env e₁ v₁ tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            have he2 := ihP f₁ hf₁ env e₂ v₂ tr₂a f₂a h2a
              (fun q hq => hA q (List.mem_append_right _ (List.mem_append_left _ hq)))
            have hp := runsIn_mkPair he1 he2
            simp only [List.append_nil] at hp
            refine runsIn_mono hp ?_
            simp only [List.append_nil, List.length_append]
            have hmul : (tr₁.length + tr₂a.length) * (B + 6) =
                tr₁.length * (B + 6) + tr₂a.length * (B + 6) := by ring
            omega
        | ite c t e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨vc, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have hc := ihP f (le_refl f) env c vc tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            have hb := ihP f₁ hf₁ env (if valIsTrue vc then t else e) v tr₂ f₂ h2
              (fun q hq => hA q (List.mem_append_right _ hq))
            have hb' : RunsIn emptyOracle env
                (if valIsTrue vc then inlineOracle pA t else inlineOracle pA e)
                ((f₁ - f₂) + tr₂.length * (B + 6)) v [] := by
              cases hvc : valIsTrue vc <;> simp only [hvc, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> exact hb
            have hi := runsIn_ite hc hb'
            simp only [List.append_nil] at hi
            refine runsIn_mono hi ?_
            simp only [List.length_append]
            have hmul : (tr₁.length + tr₂.length) * (B + 6) =
                tr₁.length * (B + 6) + tr₂.length * (B + 6) := by ring
            omega
        | letIn e₁ e₂ =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have he1 := ihP f (le_refl f) env e₁ v₁ tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            have he2 := ihP f₁ hf₁ (v₁ :: env) e₂ v tr₂ f₂ h2
              (fun q hq => hA q (List.mem_append_right _ hq))
            have hl := runsIn_letIn he1 he2
            simp only [List.append_nil] at hl
            refine runsIn_mono hl ?_
            simp only [List.length_append]
            have hmul : (tr₁.length + tr₂.length) * (B + 6) =
                tr₁.length * (B + 6) + tr₂.length * (B + 6) := by ring
            omega
        | call arg sub =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨va, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have he1 := ihP f (le_refl f) env arg va tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            have he2 := ihP f₁ hf₁ [va] sub v tr₂ f₂ h2
              (fun q hq => hA q (List.mem_append_right _ hq))
            have hl := runsIn_call he1 he2
            simp only [List.append_nil] at hl
            refine runsIn_mono hl ?_
            simp only [List.length_append]
            have hmul : (tr₁.length + tr₂.length) * (B + 6) =
                tr₁.length * (B + 6) + tr₂.length * (B + 6) := by ring
            omega
        | repeatW ci step =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨vci, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            have hci := ihP f (le_refl f) env ci vci tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            have hrep := ihR f₁ hf₁ env step _ _ v tr₂ f₂ h2
              (fun q hq => hA q (List.mem_append_right _ hq))
            intro F hF
            have hmul : (tr₁ ++ tr₂).length * (B + 6) =
                tr₁.length * (B + 6) + tr₂.length * (B + 6) := by simp; ring
            rcases hci (F - 1) (by omega) with ⟨r1, hr1, hge1⟩
            rcases hrep r1 (by omega) with ⟨r2, hr2, hge2⟩
            rw [show F = (F - 1) + 1 by omega, inlineOracle, evalProg]
            exact ⟨r2, evalBind_some_intro hr1 (evalProg_rem_le hr1) hr2 (evalRepeat_rem_le hr2),
              by omega⟩
        | simProg e =>
            rw [evalProg] at h
            rcases evalBind_eq_some h with ⟨v₁, tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have he := ihP f (le_refl f) env e v₁ tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            intro F hF
            split at h2
            · rename_i code arg tbl budget
              split at h2
              · rename_i hle
                simp only [Option.some.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, rfl, rfl⟩
                rw [min_eq_left (by omega : f₁ - (budget.length * (valSize tbl + 1) + 1) ≤ f₁)] at hF ⊢
                simp only [List.append_nil] at hF ⊢
                rcases he (F - 1) (by omega) with ⟨r1, hr1, hge1⟩
                have hle' : budget.length * (valSize tbl + 1) + 1 ≤ r1 := by omega
                rw [show F = (F - 1) + 1 by omega, inlineOracle, evalProg]
                refine ⟨r1 - (budget.length * (valSize tbl + 1) + 1), ?_, by omega⟩
                have hk : (if h' : budget.length * (valSize tbl + 1) + 1 ≤ min r1 (F - 1) then
                    some (match evalProg (lookupTable (decodeTable tbl)) budget.length [arg]
                        (decodeWordProg (wordToNat code)) with
                      | none => Val.nil | some (rv, _, _) => Val.pair (.word [true]) rv,
                      ([] : List Word), min r1 (F - 1) - (budget.length * (valSize tbl + 1) + 1)) else none) =
                    some (match evalProg (lookupTable (decodeTable tbl)) budget.length [arg]
                        (decodeWordProg (wordToNat code)) with
                      | none => Val.nil | some (rv, _, _) => Val.pair (.word [true]) rv,
                      ([] : List Word), r1 - (budget.length * (valSize tbl + 1) + 1)) := by
                  rw [min_eq_left (evalProg_rem_le hr1)]; simp [hle']
                exact evalBind_some_intro hr1 (evalProg_rem_le hr1)
                  (by rw [min_eq_left (evalProg_rem_le hr1)] at hk; exact hk) (by omega)
              · cases h2
            · rename_i hnot
              simp only [Option.some.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl, rfl⟩
              rw [min_eq_left (le_refl f₁)] at hF ⊢
              simp only [List.append_nil] at hF ⊢
              rcases he (F - 1) (by omega) with ⟨r1, hr1, hge1⟩
              rw [show F = (F - 1) + 1 by omega, inlineOracle, evalProg]
              refine ⟨r1, evalBind_some_intro hr1 (evalProg_rem_le hr1) ?_ (le_refl r1), by omega⟩
              cases v₁ with
              | nil | word _ | rat _ => rfl
              | pair a b =>
                  cases a with
                  | nil | rat _ | pair _ _ => rfl
                  | word code =>
                      cases b with
                      | nil | word _ | rat _ => rfl
                      | pair arg c =>
                          cases c with
                          | nil | word _ | rat _ => rfl
                          | pair tbl d =>
                              cases d with
                              | nil | rat _ | pair _ _ => rfl
                              | word budget => exact absurd rfl (hnot code arg tbl budget)
      · intro env step cnt acc v tr r h hA F hF
        cases cnt with
        | zero =>
            simp only [evalRepeat, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rw [show F = (F - 1) + 1 by omega, evalRepeat]
            exact ⟨F - 1, rfl, by simp⟩
        | succ m =>
            rw [evalRepeat] at h
            rcases evalBind_eq_some h with ⟨acc', tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            have hs := ihP f (le_refl f) (acc :: env) step acc' tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            have hrep := ihR f₁ hf₁ env step m acc' v tr₂ f₂ h2
              (fun q hq => hA q (List.mem_append_right _ hq))
            have hmul : (tr₁ ++ tr₂).length * (B + 6) =
                tr₁.length * (B + 6) + tr₂.length * (B + 6) := by simp; ring
            rcases hs (F - 1) (by omega) with ⟨r1, hr1, hge1⟩
            rcases hrep r1 (by omega) with ⟨r2, hr2, hge2⟩
            rw [show F = (F - 1) + 1 by omega, evalRepeat]
            exact ⟨r2, evalBind_some_intro hr1 (evalProg_rem_le hr1) hr2 (evalRepeat_rem_le hr2),
              by omega⟩

/-- **Relativization Closure (`inPA_trans_inP`, `P^P = P`):**
If `A ∈ InP` and `L ∈ InPA A`, then `L ∈ InP`. -/
theorem inPA_trans_inP {A L : Lang} (hA : InP A) (hL : InPA A L) : InP L := by
  rcases hA with ⟨pA, cA, kA, hofA, hpA⟩
  rcases hL with ⟨pL, cL, kL, hpL⟩
  let K := (kL + 1) * (kA + 1)
  let C := (cL + 1) * (cA * (cL + 2) ^ kA + 8)
  refine ⟨inlineOracle pA pL, C, K, inlineOracle_isOracleFree hofA pL, fun x => ?_⟩
  set n := x.length + 1
  rcases hpL x with ⟨tr, r, hev⟩
  rcases evalProg_query_bounds hev with ⟨htrLen, htrQ⟩
  set TL := cL * n ^ kL
  set Bq := cA * ((cL + 2) * n ^ (kL + 1)) ^ kA
  have hQ : ∀ q ∈ tr, RunsIn emptyOracle [.word q] pA Bq (boolVal (A q)) [] := by
    intro q hq
    rcases hpA q with ⟨rq, hrq⟩
    have hqLen : q.length + 1 ≤ (cL + 2) * n ^ (kL + 1) := by
      have h1 := htrQ q hq
      simp only [maxEnvSize, valSize] at h1
      have hnp : n ≤ n ^ (kL + 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ kL + 1)
      have hnk : n ^ kL ≤ n ^ (kL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hTL : TL ≤ cL * n ^ (kL + 1) := Nat.mul_le_mul_left _ hnk
      have h2 : (cL + 2) * n ^ (kL + 1) = cL * n ^ (kL + 1) + 2 * n ^ (kL + 1) := by ring
      omega
    have hB : cA * (q.length + 1) ^ kA ≤ Bq :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqLen kA)
    exact runsIn_mono (runsIn_of_eval hrq) hB
  have hrun := (evalProg_inlineOracle_mutual A pA Bq TL).1 [.word x] pL (boolVal (L x)) tr r hev hQ
  refine (runsIn_mono hrun (B' := C * n ^ K) ?_).eval
  have hBq_le : Bq ≤ cA * (cL + 2) ^ kA * n ^ ((kL + 1) * kA) := by
    dsimp only [Bq]; rw [mul_pow, ← pow_mul]; ring_nf; exact le_refl _
  have hTL_le : TL ≤ (cL + 1) * n ^ (kL + 1) := by
    have hnk : n ^ kL ≤ n ^ (kL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc cL * n ^ kL ≤ (cL + 1) * n ^ kL := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (cL + 1) * n ^ (kL + 1) := Nat.mul_le_mul_left _ hnk
  have h1 : 1 ≤ n ^ ((kL + 1) * kA) := Nat.one_le_pow _ _ (by omega)
  have hBq7 : Bq + 7 ≤ (cA * (cL + 2) ^ kA + 8) * n ^ ((kL + 1) * kA) := by
    have hmul : (cA * (cL + 2) ^ kA + 8) * n ^ ((kL + 1) * kA) =
        cA * (cL + 2) ^ kA * n ^ ((kL + 1) * kA) + 8 * n ^ ((kL + 1) * kA) := by ring
    omega
  have hprod : (TL - r) + tr.length * (Bq + 6) ≤ TL * (Bq + 7) := by
    have h1' : tr.length * (Bq + 6) ≤ TL * (Bq + 6) := Nat.mul_le_mul_right _ (by omega)
    have h2' : TL + TL * (Bq + 6) = TL * (Bq + 7) := by ring
    omega
  have hKeq : n ^ (kL + 1) * n ^ ((kL + 1) * kA) = n ^ K := by
    rw [← pow_add]; congr 1; dsimp only [K]; ring
  calc (TL - r) + tr.length * (Bq + 6) ≤ TL * (Bq + 7) := hprod
    _ ≤ ((cL + 1) * n ^ (kL + 1)) * ((cA * (cL + 2) ^ kA + 8) * n ^ ((kL + 1) * kA)) :=
        Nat.mul_le_mul hTL_le hBq7
    _ = C * (n ^ (kL + 1) * n ^ ((kL + 1) * kA)) := by dsimp only [C]; ring
    _ = C * n ^ K := by rw [hKeq]

/-- Helper: looking up `x` in the finite prefix table `List.range N` returns `L x` when `wordToNat x < N`. -/
private theorem lookupTable_range (L : Lang) :
    ∀ (N : ℕ) (x : Word), wordToNat x < N →
      lookupTable ((List.range N).map (fun i => (natToWord i, L (natToWord i)))) x = L x
  | 0, _, h => by omega
  | N + 1, x, h => by
      rw [List.range_succ, List.map_append, List.map_singleton]
      have happ : ∀ (xs ys : List (Word × Bool)) (q : Word),
          (∀ p ∈ xs, p.1 ≠ q) → lookupTable (xs ++ ys) q = lookupTable ys q := by
        intro xs ys q hne
        induction xs with
        | nil => rfl
        | cons p ps ih =>
            rw [List.cons_append, lookupTable_cons]
            have hp : p.1 ≠ q := hne p (List.mem_cons_self ..)
            simp only [hp, ↓reduceIte]
            exact ih (fun r hr => hne r (List.mem_cons_of_mem _ hr))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
      · have hhead : ∀ (xs ys : List (Word × Bool)) (q : Word),
            (∃ p ∈ xs, p.1 = q) → lookupTable (xs ++ ys) q = lookupTable xs q := by
          intro xs ys q ⟨p, hp, hpq⟩
          induction xs with
          | nil => cases hp
          | cons a as ih =>
              rw [List.cons_append, lookupTable_cons, lookupTable_cons]
              by_cases haq : a.1 = q
              · simp [haq]
              · simp only [haq, ↓reduceIte]
                rcases List.mem_cons.mp hp with rfl | hps
                · exact absurd hpq haq
                · exact ih hps
        rw [hhead _ _ x ⟨(x, L x), List.mem_map.mpr ⟨wordToNat x, List.mem_range.mpr hlt,
          by simp [natToWord_wordToNat]⟩, rfl⟩]
        exact lookupTable_range L N x hlt
      · rw [happ _ _ x (fun p hp => by
          rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
          intro heqi
          have := congrArg wordToNat heqi
          rw [wordToNat_natToWord] at this
          have := List.mem_range.mp hi; omega)]
        rw [lookupTable_cons, ← heq, natToWord_wordToNat]; simp

/-- **Finite Patching (`inPA_of_eventually_eq`):**
If `L₁ ∈ InPA A` and `L₁` agrees with `L₂` on all sufficiently large inputs (`wordToNat x ≥ N`),
then `L₂ ∈ InPA A`. -/
theorem inPA_of_eventually_eq {A L₁ L₂ : Lang} (hL₁ : InPA A L₁)
    (heq : ∃ N : ℕ, ∀ x : Word, N ≤ wordToNat x → L₁ x = L₂ x) : InPA A L₂ := by
  rcases hL₁ with ⟨p₁, c₁, k₁, hp₁⟩
  rcases heq with ⟨N, hN⟩
  let tbl : List (Word × Bool) := (List.range N).map (fun i => (natToWord i, L₂ (natToWord i)))
  let patchProg : WordProg :=
    .ite (.prim .ltWord (.mkPair (.var 0) (.constVal (.word (natToWord N)))))
      (.prim .tableLookup (.mkPair (.constVal (encodeTable tbl)) (.var 0)))
      p₁
  let C := c₁ + 4 * valSize (encodeTable tbl) + 4 * (natToWord N).length + 40
  let K := max k₁ 1
  refine ⟨patchProg, C, K, fun x => ?_⟩
  set n := x.length + 1
  have hlt := runsIn_prim (op := .ltWord)
    (runsIn_mkPair (runsIn_var_eq (A := A) (env := [.word x]) (i := 0) (v := .word x) rfl)
      (runsIn_const A [.word x] (.word (natToWord N))))
  simp only [List.append_nil] at hlt
  have hn1 : 1 ≤ n ^ K := Nat.one_le_pow _ _ (by omega)
  have hnK : n ≤ n ^ K := by
    simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (le_max_right k₁ 1)
  have hnk : n ^ k₁ ≤ n ^ K := Nat.pow_le_pow_right (by omega) (le_max_left k₁ 1)
  have hc1K : c₁ * n ^ k₁ ≤ c₁ * n ^ K := Nat.mul_le_mul_left _ hnk
  have hCeq : C * n ^ K = c₁ * n ^ K + 4 * (valSize (encodeTable tbl) * n ^ K) +
      4 * ((natToWord N).length * n ^ K) + 40 * n ^ K := by dsimp only [C]; ring
  have htblK : valSize (encodeTable tbl) ≤ valSize (encodeTable tbl) * n ^ K :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hNK : (natToWord N).length ≤ (natToWord N).length * n ^ K :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hpcL := (primCost_bool_le (.pair (.word x) (.word (natToWord N)))).1
  by_cases hltN : wordToNat x < N
  · have hcmp : wordToNat x < wordToNat (natToWord N) := by rw [wordToNat_natToWord]; exact hltN
    have hlu := runsIn_prim (op := .tableLookup)
      (runsIn_mkPair (runsIn_const A [.word x] (encodeTable tbl))
        (runsIn_var_eq (A := A) (env := [.word x]) (i := 0) (v := .word x) rfl))
    simp only [evalPrim, valToWord, decodeTable_encodeTable, List.append_nil] at hlu
    rw [lookupTable_range L₂ N x hltN] at hlu
    have hite := runsIn_ite (e := p₁) hlt (by
      simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hlu)
    simp only [List.append_nil] at hite
    have hbv := valSize_boolVal_le (L₂ x)
    have hpcT : primCost .tableLookup (.pair (encodeTable tbl) (.word x)) ≤
        valSize (encodeTable tbl) + x.length + 4 := by
      simp only [primCost, evalPrim, valToWord, decodeTable_encodeTable, valSize]
      have := valSize_boolVal_le (lookupTable tbl x); omega
    rcases (runsIn_mono hite (B' := C * n ^ K) (by
      simp only [valSize]; omega)).eval with ⟨r, hr⟩
    exact ⟨[], r, hr⟩
  · have hgeN : N ≤ wordToNat x := Nat.le_of_not_lt hltN
    have hcmp : ¬ wordToNat x < wordToNat (natToWord N) := by rw [wordToNat_natToWord]; exact hltN
    rcases hp₁ x with ⟨tr, r₁, hr₁⟩
    have hrun1 : RunsIn A [.word x] p₁ (c₁ * n ^ k₁) (boolVal (L₂ x)) tr := by
      rw [← hN x hgeN]; exact runsIn_of_eval hr₁
    have hite := runsIn_ite
      (t := .prim .tableLookup (.mkPair (.constVal (encodeTable tbl)) (.var 0)))
      hlt (by simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
        Bool.false_eq_true, ↓reduceIte]; exact hrun1)
    simp only [List.nil_append] at hite
    rcases (runsIn_mono hite (B' := C * n ^ K) (by
      simp only [valSize]; omega)).eval with ⟨r, hr⟩
    exact ⟨tr, r, hr⟩

/-- **Subexponential `E_{1/r}`-Martingale (`EepsMartingale r`, Allender–Strauss 1994):**
A rational martingale computable in time `2 ^ (c * (natRootCeil r (|x| + 1) + 1))`
querying only strictly earlier strings `wordToNat q < wordToNat x`. -/
structure EepsMartingale (r : ℕ) where
  d : RatMartingale
  isMart : IsMartingale d
  prog : WordProg
  c : ℕ
  spec : ∀ (L : Lang) (x : Word),
    ∃ tr rem, evalProg L (2 ^ (c * (natRootCeil r (x.length + 1) + 1))) [.word x] prog =
      some (.rat (d (charPrefix L (wordToNat x))), tr, rem) ∧
      (∀ q ∈ tr, wordToNat q < wordToNat x)

/-- A class `X` has `E_{1/r}`-measure zero (`HasEepsMeasureZero r X`) iff some
`EepsMartingale r` succeeds on every `L ∈ X`. -/
def HasEepsMeasureZero (r : ℕ) (X : Set Lang) : Prop :=
  ∃ M : EepsMartingale r, ∀ L ∈ X, Succeeds M.d L

/-- Every `P`-measure-zero class has `E_{1/r}`-measure zero for every `r ≥ 1`. -/
theorem hasPMeasureZero_imp_hasEepsMeasureZero {r : ℕ} (hr : 1 ≤ r) {X : Set Lang}
    (hX : HasPMeasureZero X) : HasEepsMeasureZero r X := by
  rcases hX with ⟨M, hM⟩
  refine ⟨⟨M.d, M.isMart, M.prog, M.c + r * M.k + 1, fun L x => ?_⟩, hM⟩
  rcases M.spec L x with ⟨tr, rem, hev, htr⟩
  have hle : M.c * (x.length + 1) ^ M.k ≤
      2 ^ ((M.c + r * M.k + 1) * (natRootCeil r (x.length + 1) + 1)) := by
    set rt := natRootCeil r (x.length + 1)
    have hrt : x.length + 1 ≤ rt ^ r := le_pow_natRootCeil hr (x.length + 1)
    have hpow : (x.length + 1) ^ M.k ≤ 2 ^ (r * M.k * (rt + 1)) := by
      calc (x.length + 1) ^ M.k ≤ (rt ^ r) ^ M.k := Nat.pow_le_pow_left hrt M.k
        _ = rt ^ (r * M.k) := (pow_mul rt r M.k).symm
        _ ≤ (2 ^ (rt + 1)) ^ (r * M.k) :=
            Nat.pow_le_pow_left (le_trans (nat_le_two_pow rt)
              (Nat.pow_le_pow_right (by omega) (by omega))) _
        _ = 2 ^ ((rt + 1) * (r * M.k)) := (pow_mul 2 _ _).symm
        _ = 2 ^ (r * M.k * (rt + 1)) := by rw [Nat.mul_comm]
    have hc : M.c ≤ 2 ^ (M.c * (rt + 1)) :=
      le_trans (nat_le_two_pow M.c)
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right M.c (by omega)))
    calc M.c * (x.length + 1) ^ M.k
        ≤ 2 ^ (M.c * (rt + 1)) * 2 ^ (r * M.k * (rt + 1)) := Nat.mul_le_mul hc hpow
      _ = 2 ^ (M.c * (rt + 1) + r * M.k * (rt + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((M.c + r * M.k + 1) * (rt + 1)) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
  rcases evalProg_mono hle hev with ⟨r', hr', _⟩
  exact ⟨tr, r', hr', fun q hq => M.validDep.strict_earlier x q (htr q hq)⟩

/-- Every `E_{1/r}`-measure-zero class has Lutz `E`-measure zero (`HasEMeasureZero`). -/
theorem hasEepsMeasureZero_imp_hasEMeasureZero {r : ℕ} {X : Set Lang}
    (hX : HasEepsMeasureZero r X) : HasEMeasureZero X := by
  rcases hX with ⟨M, hM⟩
  refine ⟨⟨M.d, M.isMart, M.prog, 2 * M.c, fun L x => ?_⟩, hM⟩
  rcases M.spec L x with ⟨tr, rem, hev, htr⟩
  have hle : 2 ^ (M.c * (natRootCeil r (x.length + 1) + 1)) ≤
      2 ^ (2 * M.c * (x.length + 1)) := by
    apply Nat.pow_le_pow_right (by omega)
    have hrt := natRootCeil_le r (x.length + 1)
    have h1 : M.c * (natRootCeil r (x.length + 1) + 1) ≤ M.c * (2 * (x.length + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    linarith
  rcases evalProg_mono hle hev with ⟨r', hr', _⟩
  exact ⟨tr, r', hr', htr⟩

/-! ## Section 2: `TALLY`, `SparseWith p`, Full `SPARSE`, and Dependency-Set Sharpness -/

/-- A language `L` is **tally** (`IsTally L`) iff every accepted word consists solely of `true` bits (`1^n`). -/
def IsTally (L : Lang) : Prop :=
  ∀ x : Word, L x = true → ∀ b ∈ x, b = true

/-- A language `L` is **`p`-sparse** (`IsSparseWith p L`) iff for every length `n`,
at most `p n` words of length `n` belong to `L`. -/
def IsSparseWith (p : ℕ → ℕ) (L : Lang) : Prop :=
  ∀ n : ℕ, ((wordsOfLen n).filter (fun x => L x)).length ≤ p n

/-- A language `L` is **polynomially sparse** (`IsPolySparse L`, i.e. `L ∈ SPARSE`) iff
there exist `c, k : ℕ` with `IsSparseWith (fun n => c * (n + 1) ^ k) L`. -/
def IsPolySparse (L : Lang) : Prop :=
  ∃ c k : ℕ, IsSparseWith (fun n => c * (n + 1) ^ k) L

/-- Every tally language has at most `1` accepted string of each length (`IsSparseWith (fun _ => 1) L`). -/
theorem isTally_imp_isSparseWith_one {L : Lang} (hL : IsTally L) :
    IsSparseWith (fun _ => 1) L := by
  intro n
  have hsub : ∀ w ∈ (wordsOfLen n).filter (fun x => L x), w = List.replicate n true := by
    intro w hw
    rw [List.mem_filter, mem_wordsOfLen_iff] at hw
    exact List.eq_replicate_iff.mpr ⟨hw.1, hL w hw.2⟩
  have hnd : ((wordsOfLen n).filter (fun x => L x)).Nodup := (wordsOfLen_nodup n).filter _
  cases hf : (wordsOfLen n).filter (fun x => L x) with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ =>
          rw [hf] at hnd hsub
          have ha := hsub a (List.mem_cons_self ..)
          have hb := hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact absurd (by simp [ha.trans hb.symm]) (List.nodup_cons.mp hnd).1

/-- Every tally language is polynomially sparse (`IsTally L → IsPolySparse L`). -/
theorem isTally_imp_isPolySparse {L : Lang} (hL : IsTally L) : IsPolySparse L :=
  ⟨1, 0, fun n => by simpa using isTally_imp_isSparseWith_one hL n⟩

/-- Tally dependency set: all `zerosWord (m + 1)` strictly preceding `x`. -/
def tallyDep (x : Word) : List Word :=
  ((List.range x.length).map (fun m => zerosWord (m + 1))).filter
    (fun y => decide (wordToNat y < wordToNat x))

/-- Tally betting multiplier on word `y` and bit `b`: bets `(2, 0)` on `zerosWord (m + 1)` (`false^{m+1}`),
abstaining (`1`) on all other words. -/
def tallyMult (y : Word) (b : Bool) : ℚ :=
  if 1 ≤ y.length ∧ y = zerosWord y.length then (if b then 0 else 2) else 1

/-- Tally product martingale betting `(2, 0)` on every non-empty all-zero word `false^{m+1}`. -/
def tallyMart (w : List Bool) : ℚ :=
  ∏ i ∈ Finset.range w.length, tallyMult (natToWord i) (w.getD i false)

/-- One-bit extension identity for `tallyMart`. -/
theorem tallyMart_append_singleton (w : List Bool) (b : Bool) :
    tallyMart (w ++ [b]) = tallyMart w * tallyMult (natToWord w.length) b := by
  unfold tallyMart
  rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hil : i < w.length := Finset.mem_range.mp hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
  · simp [List.getD_eq_getElem?_getD]

/-- `tallyMart` is an exact rational martingale. -/
theorem isMartingale_tallyMart : IsMartingale tallyMart := by
  have hnn : ∀ y b, 0 ≤ tallyMult y b := fun y b => by
    unfold tallyMult; split_ifs <;> norm_num
  have hsum : ∀ y, tallyMult y false + tallyMult y true = 2 := fun y => by
    by_cases h : 1 ≤ y.length ∧ y = zerosWord y.length
    · rw [tallyMult, tallyMult, ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
      norm_num
    · rw [tallyMult, tallyMult, ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      norm_num
  refine ⟨fun w => ?_, fun w => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp [tallyMart]
    | append_singleton w b ih => rw [tallyMart_append_singleton]; exact mul_nonneg ih (hnn _ _)
  · rw [tallyMart_append_singleton, tallyMart_append_singleton, ← mul_add, hsum]; ring

/-- Two strictly `wordToNat`-sorted lists with identical membership are equal. -/
theorem eq_of_pairwise_wordToNat_mem_iff :
    ∀ {l₁ l₂ : List Word},
      l₁.Pairwise (fun u v => wordToNat u < wordToNat v) →
      l₂.Pairwise (fun u v => wordToNat u < wordToNat v) →
      (∀ w, w ∈ l₁ ↔ w ∈ l₂) → l₁ = l₂
  | [], l₂, _, _, hm => by
      cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((hm b).mpr (List.mem_cons_self ..)) (by simp)
  | a :: as, l₂, h1, h2, hm => by
      cases l₂ with
      | nil => exact absurd ((hm a).mp (List.mem_cons_self ..)) (by simp)
      | cons b bs =>
          have h1' := List.pairwise_cons.mp h1
          have h2' := List.pairwise_cons.mp h2
          have hab : a = b := by
            have ha2 : a ∈ b :: bs := (hm a).mp (List.mem_cons_self ..)
            have hb1 : b ∈ a :: as := (hm b).mpr (List.mem_cons_self ..)
            rcases List.mem_cons.mp ha2 with rfl | habs
            · rfl
            · rcases List.mem_cons.mp hb1 with rfl | hbas
              · rfl
              · exact absurd (h1'.1 b hbas) (lt_asymm (h2'.1 a habs))
          subst hab
          congr 1
          refine eq_of_pairwise_wordToNat_mem_iff h1'.2 h2'.2 fun w => ?_
          constructor
          · intro hw
            have hne : w ≠ a := fun h => lt_irrefl _ (h ▸ h1'.1 w hw)
            rcases List.mem_cons.mp ((hm w).mp (List.mem_cons_of_mem _ hw)) with rfl | hwb
            · exact absurd rfl hne
            · exact hwb
          · intro hw
            have hne : w ≠ a := fun h => lt_irrefl _ (h ▸ h2'.1 w hw)
            rcases List.mem_cons.mp ((hm w).mpr (List.mem_cons_of_mem _ hw)) with rfl | hwa
            · exact absurd rfl hne
            · exact hwa

/-- Closed-form expression for `tallyMart (charPrefix L (wordToNat x))` as a product over `tallyDep x`. -/
theorem tallyMart_eq_prod_tallyDep (L : Lang) (x : Word) :
    tallyMart (charPrefix L (wordToNat x)) =
      ((tallyDep x).map (fun y => if L y then (0 : ℚ) else 2)).prod := by
  have hkey : ∀ (k : ℕ),
      tallyMart (charPrefix L k) =
        (((List.range k).filter (fun i =>
          decide (1 ≤ (natToWord i).length ∧ natToWord i = zerosWord (natToWord i).length))).map
          (fun i => if L (natToWord i) then (0 : ℚ) else 2)).prod := by
    intro k
    induction k with
    | zero => simp [tallyMart, charPrefix]
    | succ k ih =>
        rw [charPrefix_succ, tallyMart_append_singleton, charPrefix_length, ih,
          List.range_succ, List.filter_append, List.map_append, List.prod_append]
        unfold tallyMult
        by_cases h : 1 ≤ (natToWord k).length ∧ natToWord k = zerosWord (natToWord k).length
        · have hdec : decide (1 ≤ (natToWord k).length ∧ natToWord k = zerosWord (natToWord k).length) = true :=
            decide_eq_true h
          rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
          simp only [List.filter_cons, List.filter_nil, hdec, ↓reduceIte,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        · have hdec : decide (1 ≤ (natToWord k).length ∧ natToWord k = zerosWord (natToWord k).length) = false :=
            decide_eq_false h
          rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
          simp only [List.filter_cons, List.filter_nil, hdec, Bool.false_eq_true, ↓reduceIte,
            List.map_nil, List.prod_nil, mul_one]
  rw [hkey (wordToNat x)]
  -- Show the two filtered lists map to the exact same list of words!
  have hlist :
      ((List.range (wordToNat x)).filter (fun i =>
          decide (1 ≤ (natToWord i).length ∧ natToWord i = zerosWord (natToWord i).length))).map
        natToWord = tallyDep x := by
    -- Both lists are strictly `wordToNat`-sorted with the exact same elements!
    have hnd1 : (((List.range (wordToNat x)).filter (fun i =>
        decide (1 ≤ (natToWord i).length ∧ natToWord i = zerosWord (natToWord i).length))).map
        natToWord).Pairwise (fun u v => wordToNat u < wordToNat v) := by
      rw [List.pairwise_map]
      refine (List.pairwise_lt_range.filter _).imp fun {a b} hab => ?_
      simpa [wordToNat_natToWord] using hab
    have hnd2 : (tallyDep x).Pairwise (fun u v => wordToNat u < wordToNat v) := by
      unfold tallyDep
      refine (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => ?_)).filter _
      exact wordToNat_length_lt (by simp [zerosWord]; omega)
    have hmem : ∀ w : Word,
        w ∈ (((List.range (wordToNat x)).filter (fun i =>
            decide (1 ≤ (natToWord i).length ∧ natToWord i = zerosWord (natToWord i).length))).map
          natToWord) ↔ w ∈ tallyDep x := by
      intro w
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, tallyDep]
      constructor
      · rintro ⟨i, ⟨hi, hlen, hzw⟩, rfl⟩
        have hlt : wordToNat (natToWord i) < wordToNat x := by rwa [wordToNat_natToWord]
        have hwle : (natToWord i).length ≤ x.length := length_le_of_wordToNat_le (Nat.le_of_lt hlt)
        refine ⟨⟨(natToWord i).length - 1, ?_, ?_⟩, hlt⟩
        · by_cases heqL : (natToWord i).length = x.length
          · rw [hzw, heqL, wordToNat_zerosWord] at hlt
            have hb := (wordToNat_bounds x).1; omega
          · omega
        · rw [show (natToWord i).length - 1 + 1 = (natToWord i).length by omega]; exact hzw.symm
      · rintro ⟨⟨m, hm, rfl⟩, hlt⟩
        refine ⟨wordToNat (zerosWord (m + 1)), ⟨hlt, ?_, ?_⟩, natToWord_wordToNat _⟩
        · rw [natToWord_wordToNat]; simp [zerosWord]
        · rw [natToWord_wordToNat]; simp [zerosWord]
    have hEqSorted : ∀ (l₁ l₂ : List Word),
        l₁.Pairwise (fun u v => wordToNat u < wordToNat v) →
        l₂.Pairwise (fun u v => wordToNat u < wordToNat v) →
        (∀ w, w ∈ l₁ ↔ w ∈ l₂) → l₁ = l₂ := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ _ _ hm
          cases l₂ with | nil => rfl | cons b _ => exact absurd ((hm b).mpr (List.mem_cons_self ..)) (by simp)
      | cons a as ih =>
          intro l₂ h1 h2 hm
          cases l₂ with
          | nil => exact absurd ((hm a).mp (List.mem_cons_self ..)) (by simp)
          | cons b bs =>
              have h1' := List.pairwise_cons.mp h1
              have h2' := List.pairwise_cons.mp h2
              have hab : a = b := by
                have ha2 : a ∈ b :: bs := (hm a).mp (List.mem_cons_self ..)
                have hb1 : b ∈ a :: as := (hm b).mpr (List.mem_cons_self ..)
                rcases List.mem_cons.mp ha2 with rfl | habs
                · rfl
                · rcases List.mem_cons.mp hb1 with rfl | hbas
                  · rfl
                  · exact absurd (h1'.1 b hbas) (lt_asymm (h2'.1 a habs))
              subst hab
              congr 1
              refine ih bs h1'.2 h2'.2 fun w => ?_
              constructor
              · intro hw
                have hne : w ≠ a := fun h => lt_irrefl _ (h ▸ h1'.1 w hw)
                rcases List.mem_cons.mp ((hm w).mp (List.mem_cons_of_mem _ hw)) with rfl | hwb
                · exact absurd rfl hne
                · exact hwb
              · intro hw
                have hne : w ≠ a := fun h => lt_irrefl _ (h ▸ h2'.1 w hw)
                rcases List.mem_cons.mp ((hm w).mpr (List.mem_cons_of_mem _ hw)) with rfl | hwa
                · exact absurd rfl hne
                · exact hwa
    exact hEqSorted _ _ hnd1 hnd2 hmem
  rw [← hlist, List.map_map]
  rfl

/-- **Tally Languages Have `P`-Measure Zero (`hasPMeasureZero_tally`):**
Unconditionally, `{L | IsTally L}` has Allender–Strauss `P`-measure zero. -/
theorem hasPMeasureZero_tally : HasPMeasureZero {L : Lang | IsTally L} := by
  have hvalid : ValidDepSet tallyDep := by
    refine ⟨fun x y hy => ?_, fun x y hxy z hz => ?_, fun x => ?_, ⟨1, 1, fun x => ?_⟩, ?_⟩
    · simp only [tallyDep, List.mem_filter, decide_eq_true_eq] at hy; exact hy.2
    · simp only [tallyDep, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hz ⊢
      rcases hz with ⟨⟨m, hm, rfl⟩, hzy⟩
      have hlen := length_le_of_wordToNat_le hxy
      exact ⟨⟨m, by omega, rfl⟩, lt_of_lt_of_le hzy hxy⟩
    · unfold tallyDep
      refine (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => ?_)).filter _
      exact wordToNat_length_lt (by simp [zerosWord]; omega)
    · have hlen : (tallyDep x).length ≤ x.length := by
        unfold tallyDep
        exact le_trans (List.length_filter_le _ _) (by simp)
      simp; omega
    · -- Compute `tallyDep x` in reverse (`m = x.length - 1` down to `0`) so `cons` produces sorted order!
      let stepD : WordProg :=
        .letIn (.prim .fst (.var 0))
          (.letIn (.prim .snd (.var 1))
            (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
              (.mkPair (.prim .tailWord (.var 1)) (.mkPair (.var 1) (.var 0)))
              (.mkPair (.prim .tailWord (.var 1)) (.var 0))))
      let pD : WordProg :=
        .prim .snd (.repeatW (.mkPair (.prim .wordLenUnary (.var 0))
          (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal .nil))) stepD)
      refine ⟨pD, 120, 3, by simp [pD, stepD, WordProg.isOracleFree], fun x => ?_⟩
      set n := x.length + 1
      have hcnt : RunsIn emptyOracle [.word x]
          (.mkPair (.prim .wordLenUnary (.var 0))
            (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal .nil)))
          (6 * n + 20)
          (.pair (.word (zerosWord x.length)) (.pair (.word (zerosWord x.length)) .nil)) [] := by
        have h1 := runsIn_prim (op := .wordLenUnary)
          (runsIn_var_eq (A := emptyOracle) (env := [.word x]) (i := 0) (v := .word x) rfl)
        have h2 := runsIn_mkPair h1 (runsIn_const emptyOracle [.word x] .nil)
        have h3 := runsIn_mkPair h1 h2
        simp only [evalPrim, valToWord, List.append_nil] at h3
        refine runsIn_mono h3 ?_
        simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate]; omega
      let invD (j : ℕ) (acc : Val) : Prop :=
        acc = .pair (.word (zerosWord (x.length - j)))
          (encodeWordList (((List.range j).map (fun t => zerosWord (x.length - j + t + 1))).filter
            (fun y => decide (wordToNat y < wordToNat x))))
      set Bstep := 20 * n * n + 40
      have hstep : ∀ j acc, j < x.length → invD j acc →
          ∃ acc' tr', RunsIn emptyOracle (acc :: [.word x]) stepD Bstep acc' tr' ∧
            invD (j + 1) acc' ∧ ∀ q ∈ tr', False := by
        intro j acc hj hacc; dsimp only [invD] at hacc; subst hacc
        set ws := ((List.range j).map (fun t => zerosWord (x.length - j + t + 1))).filter
          (fun y => decide (wordToNat y < wordToNat x))
        have hwsLen : ws.length ≤ n := by
          dsimp only [ws]; exact le_trans (List.length_filter_le _ _) (by simp; omega)
        have hwsSz : valSize (encodeWordList ws) ≤ n * (n + 2) + 1 := by
          have h1 := valSize_encodeWordList_le ws x.length (fun w hw => by
            dsimp only [ws] at hw; rw [List.mem_filter, List.mem_map] at hw
            rcases hw.1 with ⟨t, ht, rfl⟩; simp [zerosWord]; have := List.mem_range.mp ht; omega)
          have h2 : ws.length * (x.length + 2) ≤ n * (n + 2) := Nat.mul_le_mul hwsLen (by omega)
          omega
        set cur := zerosWord (x.length - j)
        have htailEq : cur.tail = zerosWord (x.length - (j + 1)) := by
          have h1 : x.length - j = (x.length - (j + 1)) + 1 := by omega
          simp [cur, zerosWord, h1]
        have hwsNext : ((List.range (j + 1)).map (fun t => zerosWord (x.length - (j + 1) + t + 1))).filter
            (fun y => decide (wordToNat y < wordToNat x)) =
            if wordToNat cur < wordToNat x then cur :: ws else ws := by
          have hr : List.range (j + 1) = 0 :: (List.range j).map Nat.succ := List.range_succ_eq_map
          rw [hr, List.map_cons, List.map_map, List.filter_cons]
          have h0 : zerosWord (x.length - (j + 1) + 0 + 1) = cur := by
            dsimp only [cur]; congr 1; omega
          have hmap : ((List.range j).map ((fun t => zerosWord (x.length - (j + 1) + t + 1)) ∘ Nat.succ)) =
              (List.range j).map (fun t => zerosWord (x.length - j + t + 1)) := by
            refine List.map_congr_left fun t _ => ?_
            simp only [Function.comp_apply]; congr 1; omega
          rw [h0, hmap]
          by_cases hlt : wordToNat cur < wordToNat x <;> simp [hlt, ws]
        set d0 : List Val := [.pair (.word cur) (encodeWordList ws), .word x]
        have h0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := emptyOracle) (env := d0) (i := 0)
          (v := .pair (.word cur) (encodeWordList ws)) rfl)
        simp only [evalPrim] at h0
        set d1 : List Val := .word cur :: d0
        have h1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := emptyOracle) (env := d1) (i := 1)
          (v := .pair (.word cur) (encodeWordList ws)) rfl)
        simp only [evalPrim] at h1
        set d2 : List Val := encodeWordList ws :: d1
        have hlt := runsIn_prim (op := .ltWord) (runsIn_mkPair
          (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 1) (v := .word cur) rfl)
          (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 3) (v := .word x) rfl))
        simp only [List.append_nil] at hlt
        have htail := runsIn_prim (op := .tailWord)
          (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 1) (v := .word cur) rfl)
        simp only [evalPrim, valToWord, htailEq] at htail
        have hpcL := (primCost_bool_le (.pair (.word cur) (.word x))).1
        have hpcF : primCost .fst (.pair (.word cur) (encodeWordList ws)) = cur.length + 1 := rfl
        have hpcS : primCost .snd (.pair (.word cur) (encodeWordList ws)) = valSize (encodeWordList ws) := rfl
        have hpcT : primCost .tailWord (.word cur) = (x.length - (j + 1)) + 1 := by
          simp [primCost, evalPrim, valToWord, htailEq, valSize, zerosWord]
        have hcurLen : cur.length = x.length - j := List.length_replicate
        have hnn : n * (n + 2) = n * n + 2 * n := by ring
        have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
        by_cases hcmp : wordToNat cur < wordToNat x
        · have hthen := runsIn_mkPair htail (runsIn_mkPair
            (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 1) (v := .word cur) rfl)
            (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 0) (v := encodeWordList ws) rfl))
          simp only [List.append_nil] at hthen
          have hite := runsIn_ite (e := .mkPair (.prim .tailWord (.var 1)) (.var 0)) hlt (by
            simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
          have hfull := runsIn_letIn h0 (runsIn_letIn h1 hite)
          simp only [List.append_nil] at hfull
          refine ⟨_, [], runsIn_mono hfull ?_, ?_, fun _ h => by cases h⟩
          · rw [hpcF, hpcS, hpcT]; simp only [valSize, zerosWord, List.length_replicate, hcurLen, Bstep]
            have : 20 * n * n = 20 * (n * n) := by ring
            omega
          · dsimp only [invD]; simp only [hwsNext, hcmp, ↓reduceIte]; rfl
        · have helse := runsIn_mkPair htail
            (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 0) (v := encodeWordList ws) rfl)
          simp only [List.append_nil] at helse
          have hite := runsIn_ite (t := .mkPair (.prim .tailWord (.var 1)) (.mkPair (.var 1) (.var 0)))
            hlt (by simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
              Bool.false_eq_true, ↓reduceIte]; exact helse)
          have hfull := runsIn_letIn h0 (runsIn_letIn h1 hite)
          simp only [List.append_nil] at hfull
          refine ⟨_, [], runsIn_mono hfull ?_, ?_, fun _ h => by cases h⟩
          · rw [hpcF, hpcS, hpcT]; simp only [valSize, zerosWord, List.length_replicate, hcurLen, Bstep]
            have : 20 * n * n = 20 * (n * n) := by ring
            omega
          · dsimp only [invD]; simp only [hwsNext, hcmp, ↓reduceIte]
      rcases runsIn_repeatW invD (fun _ => False) hcnt (by simp [invD, encodeWordList])
        (fun j acc hj hinv => hstep j acc (by simpa [zerosWord] using hj) hinv)
        with ⟨accE, trE, hrep, hinvE, htrF⟩
      have htr : trE = [] := by
        cases trE with | nil => rfl | cons q _ => exact False.elim (htrF q (List.mem_cons_self ..))
      subst htr
      have hlenX : (zerosWord x.length).length = x.length := List.length_replicate
      rw [hlenX] at hrep hinvE
      dsimp only [invD] at hinvE
      simp only [Nat.sub_self, Nat.zero_add] at hinvE
      change accE = .pair (.word (zerosWord 0)) (encodeWordList (tallyDep x)) at hinvE
      subst hinvE
      simp only [List.nil_append] at hrep
      have hsnd := runsIn_prim (op := .snd) hrep
      simp only [evalPrim] at hsnd
      refine (runsIn_mono hsnd (B' := 120 * n ^ 3) ?_).eval
      have hszTD : valSize (encodeWordList (tallyDep x)) ≤ n * (n + 2) + 1 := by
        have h1 := valSize_encodeWordList_le (tallyDep x) x.length (fun w hw => by
          simp only [tallyDep, List.mem_filter, List.mem_map, List.mem_range] at hw
          rcases hw.1 with ⟨m, hm, rfl⟩; simp [zerosWord]; omega)
        have hlen : (tallyDep x).length ≤ n := le_trans (List.length_filter_le _ _) (by simp; omega)
        have h2 : (tallyDep x).length * (x.length + 2) ≤ n * (n + 2) := Nat.mul_le_mul hlen (by omega)
        omega
      have hpcS : primCost .snd (.pair (.word (zerosWord 0)) (encodeWordList (tallyDep x))) =
          valSize (encodeWordList (tallyDep x)) := rfl
      rw [hpcS]
      have h1 : n ≤ n ^ 3 := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ 3)
      have h2 : n * n ≤ n ^ 3 := by
        rw [show n * n = n ^ 2 by ring]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : n * (n * n) = n ^ 3 := by ring
      have h4 : x.length * (Bstep + 1) ≤ n * (Bstep + 1) := Nat.mul_le_mul_right _ (by omega)
      have h5 : n * (Bstep + 1) = 20 * (n * (n * n)) + 41 * n := by dsimp only [Bstep]; ring
      have h6 : n * (n + 2) = n * n + 2 * n := by ring
      omega
  -- Now construct the `PTimeMartingale` program computing `tallyMart (charPrefix L (wordToNat x))`
  let stepM : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
          (.mkPair (.prim .tailWord (.var 1))
            (.ite (.query (.var 1))
              (.constVal (.rat 0))
              (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2))))))
          (.mkPair (.prim .tailWord (.var 1)) (.var 0))))
  let progT : WordProg :=
    .prim .snd (.repeatW (.mkPair (.prim .wordLenUnary (.var 0))
      (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal (.rat 1)))) stepM)
  refine ⟨⟨tallyMart, isMartingale_tallyMart, tallyDep, hvalid, progT, 160, 3, fun L x => ?_⟩,
    fun L hL B => ?_⟩
  · set n := x.length + 1
    have hsz0 : ratSize 0 ≤ 4 := le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
    have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
    have hsz2 : ratSize 2 ≤ 4 := le_trans (ratSize_le_ratMaxLog 2) (by simp [ratMaxLog]; decide)
    let subList (j : ℕ) : List Word :=
      ((List.range j).map (fun t => zerosWord (x.length - j + t + 1))).filter
        (fun y => decide (wordToNat y < wordToNat x))
    let qVal (j : ℕ) : ℚ := ((subList j).map (fun y => if L y then (0 : ℚ) else 2)).prod
    have hqPow : ∀ j ≤ x.length, qVal j = 0 ∨ ∃ t ≤ j, qVal j = (2 : ℚ) ^ t := by
      intro j _
      have haux : ∀ (ws : List Word),
          (ws.map (fun y => if L y then (0 : ℚ) else 2)).prod = 0 ∨
          ∃ t ≤ ws.length, (ws.map (fun y => if L y then (0 : ℚ) else 2)).prod = (2 : ℚ) ^ t := by
        intro ws; induction ws with
        | nil => right; exact ⟨0, le_refl 0, by simp⟩
        | cons w ws ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons]
            cases L w
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rcases ih with h0 | ⟨t, ht, hp⟩
              · left; rw [h0, mul_zero]
              · right; exact ⟨t + 1, by omega, by rw [hp, pow_succ']⟩
            · left; simp
      rcases haux (subList j) with h0 | ⟨t, ht, hp⟩
      · exact Or.inl h0
      · have hlen : (subList j).length ≤ j := le_trans (List.length_filter_le _ _) (by simp)
        exact Or.inr ⟨t, le_trans ht hlen, hp⟩
    have hszQ : ∀ j ≤ x.length, ratSize (qVal j) ≤ 2 * n + 6 := by
      intro j hj
      refine le_trans (ratSize_le_ratMaxLog _) ?_
      rcases hqPow j hj with h0 | ⟨t, ht, hp⟩
      · rw [h0]; have hlog : Nat.log 2 2 = 1 := by decide
        simp [ratMaxLog, hlog]
      · rw [hp]
        have hcast : ((2 : ℚ) ^ t) = ((2 ^ t : ℕ) : ℚ) := by norm_cast
        rw [hcast]; unfold ratMaxLog
        simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
        have h1 : Nat.log 2 (2 ^ t + 1) ≤ t + 1 := by
          apply Nat.le_of_lt_succ
          exact Nat.log_lt_of_lt_pow (by positivity) (by
            have hpos : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by omega)
            rw [pow_succ, pow_succ]; omega)
        have h2 : Nat.log 2 (1 + 1) = 1 := by decide
        omega
    have hcnt : RunsIn L [.word x]
        (.mkPair (.prim .wordLenUnary (.var 0))
          (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal (.rat 1))))
        (6 * n + 30)
        (.pair (.word (zerosWord x.length)) (.pair (.word (zerosWord x.length)) (.rat 1))) [] := by
      have h1 := runsIn_prim (op := .wordLenUnary)
        (runsIn_var_eq (A := L) (env := [.word x]) (i := 0) (v := .word x) rfl)
      have h2 := runsIn_mkPair h1 (runsIn_const L [.word x] (.rat 1))
      have h3 := runsIn_mkPair h1 h2
      simp only [evalPrim, valToWord, List.append_nil] at h3
      refine runsIn_mono h3 ?_
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate]; omega
    set Bstep := 18 * n + 80
    have hstep : ∀ j acc, j < x.length →
        acc = .pair (.word (zerosWord (x.length - j))) (.rat (qVal j)) →
        ∃ acc' tr', RunsIn L (acc :: [.word x]) stepM Bstep acc' tr' ∧
          acc' = .pair (.word (zerosWord (x.length - (j + 1)))) (.rat (qVal (j + 1))) ∧
          ∀ q ∈ tr', q ∈ tallyDep x := by
      intro j acc hj hacc; subst hacc
      set cur := zerosWord (x.length - j)
      have htailEq : cur.tail = zerosWord (x.length - (j + 1)) := by
        have h1 : x.length - j = (x.length - (j + 1)) + 1 := by omega
        simp [cur, zerosWord, h1]
      have hsubNext : subList (j + 1) = if wordToNat cur < wordToNat x then cur :: subList j else subList j := by
        dsimp only [subList]
        have hr : List.range (j + 1) = 0 :: (List.range j).map Nat.succ := List.range_succ_eq_map
        rw [hr, List.map_cons, List.map_map, List.filter_cons]
        have h0 : zerosWord (x.length - (j + 1) + 0 + 1) = cur := by dsimp only [cur]; congr 1; omega
        have hmap : ((List.range j).map ((fun t => zerosWord (x.length - (j + 1) + t + 1)) ∘ Nat.succ)) =
            (List.range j).map (fun t => zerosWord (x.length - j + t + 1)) := by
          refine List.map_congr_left fun t _ => ?_; simp only [Function.comp_apply]; congr 1; omega
        rw [h0, hmap]
        by_cases hlt : wordToNat cur < wordToNat x <;> simp [hlt]
      have hszQj := hszQ j (by omega)
      have hszQj1 := hszQ (j + 1) (by omega)
      set m0 : List Val := [.pair (.word cur) (.rat (qVal j)), .word x]
      have h0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := L) (env := m0) (i := 0)
        (v := .pair (.word cur) (.rat (qVal j))) rfl)
      simp only [evalPrim] at h0
      set m1 : List Val := .word cur :: m0
      have h1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := L) (env := m1) (i := 1)
        (v := .pair (.word cur) (.rat (qVal j))) rfl)
      simp only [evalPrim] at h1
      set m2 : List Val := .rat (qVal j) :: m1
      have hlt := runsIn_prim (op := .ltWord) (runsIn_mkPair
        (runsIn_var_eq (A := L) (env := m2) (i := 1) (v := .word cur) rfl)
        (runsIn_var_eq (A := L) (env := m2) (i := 3) (v := .word x) rfl))
      simp only [List.append_nil] at hlt
      have htail := runsIn_prim (op := .tailWord)
        (runsIn_var_eq (A := L) (env := m2) (i := 1) (v := .word cur) rfl)
      simp only [evalPrim, valToWord, htailEq] at htail
      have hpcL := (primCost_bool_le (.pair (.word cur) (.word x))).1
      have hpcF : primCost .fst (.pair (.word cur) (.rat (qVal j))) = cur.length + 1 := rfl
      have hpcS : primCost .snd (.pair (.word cur) (.rat (qVal j))) = ratSize (qVal j) := rfl
      have hpcT : primCost .tailWord (.word cur) = (x.length - (j + 1)) + 1 := by
        simp [primCost, evalPrim, valToWord, htailEq, valSize, zerosWord]
      have hcurLen : cur.length = x.length - j := List.length_replicate
      by_cases hcmp : wordToNat cur < wordToNat x
      · have hqStep : qVal (j + 1) = if L cur then 0 else qVal j * 2 := by
          dsimp only [qVal]; simp only [hsubNext, hcmp, ↓reduceIte, List.map_cons, List.prod_cons]
          cases L cur <;> simp [mul_comm]
        have hqry := runsIn_query (runsIn_var_eq (A := L) (env := m2) (i := 1) (v := .word cur) rfl)
        simp only [valToWord] at hqry
        have hbr : RunsIn L m2
            (if valIsTrue (boolVal (L cur)) then .constVal (.rat 0)
             else .prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2))))
            (4 * n + 26) (.rat (qVal (j + 1))) [] := by
          rw [hqStep]
          cases hLc : L cur with
          | true =>
              simp only [valIsTrue_boolVal, ↓reduceIte]
              exact runsIn_mono (runsIn_const L m2 (.rat 0)) (by simp [valSize]; omega)
          | false =>
              simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
              have hm := runsIn_prim (op := .ratMul) (runsIn_mkPair
                (runsIn_var_eq (A := L) (env := m2) (i := 0) (v := .rat (qVal j)) rfl)
                (runsIn_const L m2 (.rat 2)))
              simp only [evalPrim, valToRat, List.append_nil] at hm
              refine runsIn_mono hm ?_
              have hpcM : primCost .ratMul (.pair (.rat (qVal j)) (.rat 2)) = ratSize (qVal (j + 1)) := by
                rw [hqStep, hLc]; simp [primCost, evalPrim, valToRat, valSize]
              rw [hpcM]; simp only [valSize]; omega
        have hiteQ := runsIn_ite hqry hbr
        have hthen := runsIn_mkPair htail hiteQ
        simp only [List.nil_append, List.append_nil] at hthen
        have hite := runsIn_ite (e := .mkPair (.prim .tailWord (.var 1)) (.var 0)) hlt (by
          simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
        have hfull := runsIn_letIn h0 (runsIn_letIn h1 hite)
        simp only [List.nil_append] at hfull
        refine ⟨_, [cur], runsIn_mono hfull ?_, rfl, fun q hq => ?_⟩
        · rw [hpcF, hpcS, hpcT]
          simp only [valSize, zerosWord, List.length_replicate, hcurLen, Bstep]; omega
        · simp only [List.mem_singleton] at hq; subst hq
          simp only [tallyDep, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
          exact ⟨⟨x.length - j - 1, by omega, by dsimp only [cur]; congr 1; omega⟩, hcmp⟩
      · have hqStep : qVal (j + 1) = qVal j := by dsimp only [qVal]; simp only [hsubNext, hcmp, ↓reduceIte]
        have helse := runsIn_mkPair htail
          (runsIn_var_eq (A := L) (env := m2) (i := 0) (v := .rat (qVal j)) rfl)
        simp only [List.append_nil] at helse
        have hite := runsIn_ite
          (t := .mkPair (.prim .tailWord (.var 1))
            (.ite (.query (.var 1)) (.constVal (.rat 0))
              (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2))))))
          hlt (by simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
            Bool.false_eq_true, ↓reduceIte]; exact helse)
        have hfull := runsIn_letIn h0 (runsIn_letIn h1 hite)
        simp only [List.append_nil] at hfull
        refine ⟨_, [], runsIn_mono hfull ?_, by rw [hqStep], fun _ h => by cases h⟩
        rw [hpcF, hpcS, hpcT]
        simp only [valSize, zerosWord, List.length_replicate, hcurLen, Bstep]; omega
    rcases runsIn_repeatW (fun j acc => acc = .pair (.word (zerosWord (x.length - j))) (.rat (qVal j)))
      (fun q => q ∈ tallyDep x) hcnt (by simp [qVal, subList])
      (fun j acc hj hinv => hstep j acc (by simpa [zerosWord] using hj) hinv)
      with ⟨accE, trE, hrep, haccE, htrE⟩
    have hlenX : (zerosWord x.length).length = x.length := List.length_replicate
    rw [hlenX, List.nil_append] at hrep; rw [hlenX] at haccE
    have hqFin : qVal x.length = tallyMart (charPrefix L (wordToNat x)) := by
      rw [tallyMart_eq_prod_tallyDep]; dsimp only [qVal, subList, tallyDep]; simp
    rw [hqFin] at haccE; subst haccE
    have hsnd := runsIn_prim (op := .snd) hrep
    simp only [evalPrim] at hsnd
    have hprogT : RunsIn L [.word x] progT (160 * n ^ 3)
        (.rat (tallyMart (charPrefix L (wordToNat x)))) trE := by
      refine runsIn_mono hsnd ?_
      have hszFin : ratSize (tallyMart (charPrefix L (wordToNat x))) ≤ 2 * n + 6 := by
        rw [← hqFin]; exact hszQ x.length (le_refl _)
      have hpcS : primCost .snd (.pair (.word (zerosWord (x.length - x.length)))
          (.rat (tallyMart (charPrefix L (wordToNat x))))) =
          ratSize (tallyMart (charPrefix L (wordToNat x))) := rfl
      rw [hpcS]
      have h1 : n ≤ n ^ 3 := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ 3)
      have h2 : n * n ≤ n ^ 3 := by
        rw [show n * n = n ^ 2 by ring]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : x.length * (Bstep + 1) ≤ n * (Bstep + 1) := Nat.mul_le_mul_right _ (by omega)
      have h4 : n * (Bstep + 1) = 18 * (n * n) + 81 * n := by dsimp only [Bstep]; ring
      omega
    rcases hprogT.eval with ⟨r, hr⟩
    exact ⟨trE, r, hr, htrE⟩
  · -- For every `L ∈ {L | IsTally L}`, `L (zerosWord (m + 1)) = false` for all `m`, so `tallyMart` hits `2 ^ t`!
    let t : ℕ := B.num.natAbs + 1
    have ht : B ≤ (t : ℚ) := by
      have hden1 : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.den_pos
      have hnum : (B.num : ℚ) ≤ (B.num.natAbs : ℚ) := by
        have hInt : B.num ≤ (B.num.natAbs : ℤ) := Int.le_natAbs
        rw [← Int.cast_natCast]; exact_mod_cast hInt
      have hB : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
      rw [hB, div_le_iff₀ (by positivity)]
      have hle1 : (B.num.natAbs : ℚ) ≤ (t : ℚ) := by dsimp only [t]; push_cast; linarith
      have hle2 : (t : ℚ) ≤ (t : ℚ) * (B.den : ℚ) := le_mul_of_one_le_right (by positivity) hden1
      linarith
    refine ⟨wordToNat (zerosWord (t + 1)), ?_⟩
    dsimp only
    rw [tallyMart_eq_prod_tallyDep]
    have htd : tallyDep (zerosWord (t + 1)) = (List.range t).map (fun m => zerosWord (m + 1)) := by
      unfold tallyDep
      have hlen : (zerosWord (t + 1)).length = t + 1 := List.length_replicate
      rw [hlen, List.range_succ, List.map_append, List.map_singleton, List.filter_append,
        List.filter_cons, List.filter_nil]
      have hnot : decide (wordToNat (zerosWord (t + 1)) < wordToNat (zerosWord (t + 1))) = false := by
        simp
      rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [List.filter_eq_self]
      intro y hy
      rw [List.mem_map] at hy; rcases hy with ⟨m, hm, rfl⟩
      rw [decide_eq_true_eq]
      exact wordToNat_length_lt (by simp [zerosWord, List.mem_range.mp hm])
    rw [htd, List.map_map]
    have hfalse : ∀ m ∈ List.range t, (fun y => if L y then (0 : ℚ) else 2) (zerosWord (m + 1)) = 2 := by
      intro m _
      have hLm : L (zerosWord (m + 1)) = false := by
        cases hval : L (zerosWord (m + 1)) with
        | false => rfl
        | true =>
            have hmem : false ∈ zerosWord (m + 1) := by simp [zerosWord]
            exact absurd (hL (zerosWord (m + 1)) hval false hmem) (by decide)
      simp [hLm]
    have hmap : ((List.range t).map ((fun y => if L y then (0 : ℚ) else 2) ∘ fun m => zerosWord (m + 1))) =
        List.replicate t (2 : ℚ) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
        exact hfalse i (List.mem_range.mpr hi1)
    rw [hmap, List.prod_replicate]
    have h2t : (t : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast nat_le_two_pow t
    linarith

/-- Helper: bit-size upper bound `ratMaxLog (3 / 2 : ℚ) ≤ 2` and `ratMaxLog (1 / 2 : ℚ) ≤ 2`. -/
private theorem ratMaxLog_three_halves : ratMaxLog (3 / 2 : ℚ) ≤ 2 ∧ ratMaxLog (1 / 2 : ℚ) ≤ 2 := by
  constructor
  · have h32 : (3 / 2 : ℚ) = Rat.divInt 3 2 := by rw [Rat.divInt_eq_div]; norm_num
    have hnum : (3 / 2 : ℚ).num = 3 := by rw [h32]; decide
    have hden : (3 / 2 : ℚ).den = 2 := by rw [h32]; decide
    unfold ratMaxLog; rw [hnum, hden]; decide
  · simpa using ratMaxLog_half_pow 1

/-- Helper: for `L` with at most `p` accepted strings inside a nodup list `ws` of length `≥ 4 * p + 2`,
the `(3/2, 1/2)` product over `ws` is at least `2`. -/
private theorem sparse_block_prod_ge_two (L : Lang) (ws : List Word) (p : ℕ)
    (hcnt : (ws.filter (fun y => L y)).length ≤ p)
    (hlen : 4 * p + 2 ≤ ws.length) :
    (2 : ℚ) ≤ (ws.map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod := by
  have hpow : ∀ (xs : List Word),
      (xs.map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod =
        (1 / 2 : ℚ) ^ (xs.filter (fun y => L y)).length *
        (3 / 2 : ℚ) ^ (xs.length - (xs.filter (fun y => L y)).length) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
        have hle := List.length_filter_le (fun y => L y) as
        simp only [List.map_cons, List.prod_cons, List.filter_cons, List.length_cons, ih]
        cases ha : L a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub : as.length + 1 - (as.filter (fun y => L y)).length =
              (as.length - (as.filter (fun y => L y)).length) + 1 := by omega
          rw [hsub, pow_succ]; ring
        · simp only [↓reduceIte, List.length_cons]
          have hsub : as.length + 1 - ((as.filter (fun y => L y)).length + 1) =
              as.length - (as.filter (fun y => L y)).length := by omega
          rw [hsub, pow_succ]; ring
  rw [hpow ws]
  set k := (ws.filter (fun y => L y)).length
  have hrem : 3 * k + 2 ≤ ws.length - k := by omega
  have h1 : (3 / 2 : ℚ) ^ (3 * k + 2) ≤ (3 / 2 : ℚ) ^ (ws.length - k) :=
    pow_le_pow_right₀ (by norm_num) hrem
  have h2 : (1 / 2 : ℚ) ^ k * (3 / 2 : ℚ) ^ (3 * k + 2) = (27 / 16 : ℚ) ^ k * (9 / 4 : ℚ) := by
    rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow]
    norm_num
  have h3 : (1 : ℚ) ≤ (27 / 16 : ℚ) ^ k := one_le_pow₀ (by norm_num)
  have h4 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ k := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 h4
  linarith

/-- Active sparse betting block at length `m`: empty for `m < N₀`, and otherwise the first
`4 * c * (m + 2) ^ k + 2` words of length `m`. -/
def sparseBlock (c k N₀ m : ℕ) : List Word :=
  if m < N₀ then []
  else (List.range (4 * c * (m + 2) ^ k + 2)).map (fun j => natToWord (2 ^ m - 1 + j))

/-- Dependency set for fixed-polynomial sparse classes: all words in `sparseBlock c k N₀ m`
(`m ≤ |x|`) strictly preceding `x`. -/
def sparseDep (c k N₀ : ℕ) (x : Word) : List Word :=
  ((List.range (x.length + 1)).flatMap (sparseBlock c k N₀)).filter
    (fun y => decide (wordToNat y < wordToNat x))

/-- Single-step `(3/2, 1/2)` multiplier on words in `sparseBlock c k N₀ |y|` (abstaining elsewhere). -/
def sparseMult (c k N₀ : ℕ) (y : Word) (b : Bool) : ℚ :=
  if y ∈ sparseBlock c k N₀ y.length then (if b then 1 / 2 else 3 / 2) else 1

/-- Rational martingale for `IsSparseWith (fun n => c * (n + 1) ^ k)`. -/
def sparseMart (c k N₀ : ℕ) (w : List Bool) : ℚ :=
  ∏ i ∈ Finset.range w.length, sparseMult c k N₀ (natToWord i) (w.getD i false)

/-- One-bit extension identity for `sparseMart`. -/
theorem sparseMart_append_singleton (c k N₀ : ℕ) (w : List Bool) (b : Bool) :
    sparseMart c k N₀ (w ++ [b]) = sparseMart c k N₀ w * sparseMult c k N₀ (natToWord w.length) b := by
  unfold sparseMart
  rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hil : i < w.length := Finset.mem_range.mp hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
  · simp [List.getD_eq_getElem?_getD]

/-- Every `sparseMart c k N₀` is an exact rational martingale. -/
theorem isMartingale_sparseMart (c k N₀ : ℕ) : IsMartingale (sparseMart c k N₀) := by
  have hnn : ∀ y b, 0 ≤ sparseMult c k N₀ y b := fun y b => by
    unfold sparseMult; split_ifs <;> norm_num
  have hsum : ∀ y, sparseMult c k N₀ y false + sparseMult c k N₀ y true = 2 := fun y => by
    by_cases h : y ∈ sparseBlock c k N₀ y.length
    · rw [sparseMult, sparseMult, ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true h)]; norm_num
    · rw [sparseMult, sparseMult, ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false h)]; norm_num
  refine ⟨fun w => ?_, fun w => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp [sparseMart]
    | append_singleton w b ih => rw [sparseMart_append_singleton]; exact mul_nonneg ih (hnn _ _)
  · rw [sparseMart_append_singleton, sparseMart_append_singleton, ← mul_add, hsum]; ring

/-- Length and sorting invariants for `sparseBlock c k N₀ m` when `4 * c * (m + 2) ^ k + 2 ≤ 2 ^ m`. -/
private theorem sparseBlock_props {c k N₀ m : ℕ}
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t) :
    (∀ y ∈ sparseBlock c k N₀ m, y.length = m) ∧
    (sparseBlock c k N₀ m).Pairwise (fun u v => wordToNat u < wordToNat v) := by
  unfold sparseBlock
  by_cases hm : m < N₀
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hfm : 4 * c * (m + 2) ^ k + 2 ≤ 2 ^ m := hfit m (by omega)
    constructor
    · intro y hy
      rw [List.mem_map] at hy; rcases hy with ⟨j, hj, rfl⟩
      have hjm : j < 2 ^ m := lt_of_lt_of_le (List.mem_range.mp hj) hfm
      have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
      have h1 : m ≤ (natToWord (2 ^ m - 1 + j)).length :=
        (natToWord_length_ge_iff _ m).mpr (by omega)
      have h2 : (natToWord (2 ^ m - 1 + j)).length ≤ m :=
        (natToWord_length_le_iff _ m).mpr (by rw [pow_succ]; omega)
      omega
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp fun {a b} hab => ?_
      simp [wordToNat_natToWord, hab]

/-- Closed-form product expression for `sparseMart c k N₀` along `sparseDep c k N₀ x`. -/
private theorem sparseMart_eq_prod_sparseDep {c k N₀ : ℕ}
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t) (L : Lang) (x : Word) :
    sparseMart c k N₀ (charPrefix L (wordToNat x)) =
      ((sparseDep c k N₀ x).map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod := by
  have hkey : ∀ m : ℕ,
      sparseMart c k N₀ (charPrefix L m) =
        (((List.range m).filter (fun i =>
          decide (natToWord i ∈ sparseBlock c k N₀ (natToWord i).length))).map
          (fun i => if L (natToWord i) then (1 / 2 : ℚ) else 3 / 2)).prod := by
    intro m; induction m with
    | zero => simp [sparseMart, charPrefix]
    | succ m ih =>
        rw [charPrefix_succ, sparseMart_append_singleton, charPrefix_length, ih,
          List.range_succ, List.filter_append, List.map_append, List.prod_append]
        unfold sparseMult
        by_cases h : natToWord m ∈ sparseBlock c k N₀ (natToWord m).length
        · have hdec : decide (natToWord m ∈ sparseBlock c k N₀ (natToWord m).length) = true :=
            decide_eq_true h
          rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
          simp only [List.filter_cons, List.filter_nil, hdec, ↓reduceIte,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        · have hdec : decide (natToWord m ∈ sparseBlock c k N₀ (natToWord m).length) = false :=
            decide_eq_false h
          rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
          simp only [List.filter_cons, List.filter_nil, hdec, Bool.false_eq_true, ↓reduceIte,
            List.map_nil, List.prod_nil, mul_one]
  rw [hkey (wordToNat x)]
  have hnd1 : (((List.range (wordToNat x)).filter (fun i =>
      decide (natToWord i ∈ sparseBlock c k N₀ (natToWord i).length))).map natToWord).Pairwise
      (fun u v => wordToNat u < wordToNat v) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp fun {a b} hab => ?_
    simpa [wordToNat_natToWord] using hab
  have hflatPair : ∀ M : ℕ, ((List.range M).flatMap (sparseBlock c k N₀)).Pairwise
      (fun u v => wordToNat u < wordToNat v) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
        refine ⟨ih, (sparseBlock_props hfit).2, fun a ha b hb => ?_⟩
        rw [List.mem_flatMap] at ha; rcases ha with ⟨t, ht, hat⟩
        have haLen := (sparseBlock_props hfit).1 a hat
        have hbLen := (sparseBlock_props hfit).1 b hb
        exact wordToNat_length_lt (by rw [haLen, hbLen]; exact List.mem_range.mp ht)
  have hnd2 : (sparseDep c k N₀ x).Pairwise (fun u v => wordToNat u < wordToNat v) :=
    (hflatPair (x.length + 1)).filter _
  have hmem : ∀ w : Word,
      w ∈ (((List.range (wordToNat x)).filter (fun i =>
        decide (natToWord i ∈ sparseBlock c k N₀ (natToWord i).length))).map natToWord) ↔
      w ∈ sparseDep c k N₀ x := by
    intro w
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
      sparseDep, List.mem_flatMap]
    constructor
    · rintro ⟨i, ⟨hi, hbl⟩, rfl⟩
      have hlt : wordToNat (natToWord i) < wordToNat x := by rwa [wordToNat_natToWord]
      have hwle : (natToWord i).length ≤ x.length := length_le_of_wordToNat_le (Nat.le_of_lt hlt)
      exact ⟨⟨(natToWord i).length, by omega, hbl⟩, hlt⟩
    · rintro ⟨⟨m, hm, hbl⟩, hlt⟩
      have hwLen : w.length = m := (sparseBlock_props hfit).1 w hbl
      refine ⟨wordToNat w, ⟨hlt, ?_⟩, natToWord_wordToNat w⟩
      rw [natToWord_wordToNat, hwLen]; exact hbl
  have hlist := eq_of_pairwise_wordToNat_mem_iff hnd1 hnd2 hmem
  rw [← hlist, List.map_map]; rfl

/-- **Fixed-Polynomial Sparse Classes Have `P`-Measure Zero (`hasPMeasureZero_sparseWith`):**
For every fixed polynomial bound `p(n) = c * (n + 1) ^ k`, `{L | IsSparseWith p L}` has
Allender–Strauss `P`-measure zero. -/
theorem hasPMeasureZero_sparseWith (c k : ℕ) :
    HasPMeasureZero {L : Lang | IsSparseWith (fun n => c * (n + 1) ^ k) L} := by
  rcases poly_eventually_le_two_pow ((4 * c + 2) * 2 ^ k) k with ⟨N₀, hN₀⟩
  have hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t := by
    intro t ht
    have h2 : (t + 2) ^ k ≤ 2 ^ k * (t + 1) ^ k := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
    have h1 := hN₀ t ht
    have h3 : 4 * c * (t + 2) ^ k + 2 ≤ (4 * c + 2) * 2 ^ k * (t + 1) ^ k := by
      have hp1 : 1 ≤ 2 ^ k * (t + 1) ^ k :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
      have h4 := Nat.mul_le_mul_left (4 * c) h2
      have hexp : (4 * c + 2) * 2 ^ k * (t + 1) ^ k =
          4 * c * (2 ^ k * (t + 1) ^ k) + 2 * (2 ^ k * (t + 1) ^ k) := by ring
      omega
    exact le_trans h3 h1
  have hflatPair : ∀ M : ℕ, ((List.range M).flatMap (sparseBlock c k N₀)).Pairwise
      (fun u v => wordToNat u < wordToNat v) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
        refine ⟨ih, (sparseBlock_props hfit).2, fun a ha b hb => ?_⟩
        rw [List.mem_flatMap] at ha; rcases ha with ⟨t, ht, hat⟩
        have haLen := (sparseBlock_props hfit).1 a hat
        have hbLen := (sparseBlock_props hfit).1 b hb
        exact wordToNat_length_lt (by rw [haLen, hbLen]; exact List.mem_range.mp ht)
  have hltU : ∀ a b : ℕ, wordToNat (zerosWord a) < wordToNat (zerosWord b) ↔ a < b := by
    intro a b; rw [wordToNat_zerosWord, wordToNat_zerosWord]
    constructor
    · intro h; by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
    · intro h
      have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
      have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ] at h1; omega
  have hcardDep : ∀ x : Word, (sparseDep c k N₀ x).length ≤
      (4 * c + 2) * 2 ^ k * (x.length + 1) ^ (k + 1) := by
    intro x
    have hlenF : ∀ M : ℕ, ((List.range M).flatMap (sparseBlock c k N₀)).length ≤
        M * (4 * c * (M + 1) ^ k + 2) := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
          have hbl : (sparseBlock c k N₀ M).length ≤ 4 * c * (M + 2) ^ k + 2 := by
            unfold sparseBlock; split_ifs <;> simp
          have hmono : 4 * c * (M + 1) ^ k + 2 ≤ 4 * c * (M + 2) ^ k + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)) 2
          have hih := le_trans ih (Nat.mul_le_mul_left M hmono)
          have hmul : (M + 1) * (4 * c * (M + 2) ^ k + 2) =
              M * (4 * c * (M + 2) ^ k + 2) + (4 * c * (M + 2) ^ k + 2) := by ring
          have hM2 : M + 1 + 1 = M + 2 := by omega
          rw [hM2]; omega
    have h1 : (sparseDep c k N₀ x).length ≤ (x.length + 1) * (4 * c * (x.length + 2) ^ k + 2) :=
      le_trans (List.length_filter_le _ _) (hlenF (x.length + 1))
    have h2 : (x.length + 2) ^ k ≤ 2 ^ k * (x.length + 1) ^ k := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
    have hp1 : 1 ≤ 2 ^ k * (x.length + 1) ^ k :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have h3 : 4 * c * (x.length + 2) ^ k + 2 ≤ (4 * c + 2) * 2 ^ k * (x.length + 1) ^ k := by
      have h4 := Nat.mul_le_mul_left (4 * c) h2
      have hexp : (4 * c + 2) * 2 ^ k * (x.length + 1) ^ k =
          4 * c * (2 ^ k * (x.length + 1) ^ k) + 2 * (2 ^ k * (x.length + 1) ^ k) := by ring
      omega
    calc (sparseDep c k N₀ x).length
        ≤ (x.length + 1) * (4 * c * (x.length + 2) ^ k + 2) := h1
      _ ≤ (x.length + 1) * ((4 * c + 2) * 2 ^ k * (x.length + 1) ^ k) := Nat.mul_le_mul_left _ h3
      _ = (4 * c + 2) * 2 ^ k * (x.length + 1) ^ (k + 1) := by rw [pow_succ]; ring
  -- Inner helper for `pDep`: appends words of `sparseBlock c k N₀ m` strictly `< x` to sorted list `acc`
  let stepInD : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.ite (.prim .ltWord (.mkPair (.var 1) (.var 6)))
          (.mkPair (.prim .nextW (.var 1))
            (.prim .mergeWordLists (.mkPair (.var 0) (.mkPair (.var 1) (.constVal .nil)))))
          (.mkPair (.prim .nextW (.var 1)) (.var 0))))
  let stepOutD : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.ite (.prim .ltWord (.mkPair (.var 1) (.constVal (.word (zerosWord N₀)))))
          (.mkPair (.prim .consFalse (.var 1)) (.var 0))
          (.mkPair (.prim .consFalse (.var 1))
            (.prim .snd (.repeatW
              (.mkPair (.prim .consFalse (.prim .consFalse (.call (.var 1) (unaryPowProg (4 * c) k))))
                (.mkPair (.var 1) (.var 0))) stepInD)))))
  let progDep : WordProg :=
    .prim .snd (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
      (.mkPair (.constVal (.word [])) (.constVal .nil))) stepOutD)
  have hvalidDep : ValidDepSet (sparseDep c k N₀) := by
    refine ⟨fun x y hy => (List.mem_filter.mp hy).2 |> of_decide_eq_true,
      fun x y hxy z hz => ?_, fun x => (hflatPair (x.length + 1)).filter _,
      ⟨(4 * c + 2) * 2 ^ k, k + 1, hcardDep⟩, ?_⟩
    · simp only [sparseDep, List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq] at hz ⊢
      rcases hz with ⟨⟨m, hm, hzm⟩, hzy⟩
      have hlen := length_le_of_wordToNat_le hxy
      exact ⟨⟨m, by omega, hzm⟩, lt_of_lt_of_le hzy hxy⟩
    · set A := (4 * c + 2) * 2 ^ k
      set KD := 2 * k + 6
      set CD := 200 * (A * A + (4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) + N₀ + 10) + 400
      refine ⟨progDep, CD, KD, by
        simp [progDep, stepOutD, stepInD, WordProg.isOracleFree, unaryPowProg_isOracleFree], fun x => ?_⟩
      set n := x.length + 1
      set Mmax := 4 * c * (x.length + 2) ^ k + 2
      have hMmax : Mmax ≤ A * n ^ k := by
        have h2 : (x.length + 2) ^ k ≤ 2 ^ k * n ^ k := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
        have hp1 : 1 ≤ 2 ^ k * n ^ k :=
          Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
        have h4 := Nat.mul_le_mul_left (4 * c) h2
        have hexp : A * n ^ k = 4 * c * (2 ^ k * n ^ k) + 2 * (2 ^ k * n ^ k) := by dsimp only [A]; ring
        dsimp only [Mmax]; omega
      let prefixDep (m : ℕ) : List Word :=
        ((List.range m).flatMap (sparseBlock c k N₀)).filter (fun y => decide (wordToNat y < wordToNat x))
      have hprefSub : ∀ m ≤ n, ∀ w ∈ prefixDep m, w ∈ sparseDep c k N₀ x := by
        intro m hm w hw
        simp only [prefixDep, sparseDep, List.mem_filter, List.mem_flatMap, List.mem_range] at hw ⊢
        rcases hw with ⟨⟨t, ht, hwt⟩, hlt⟩; exact ⟨⟨t, by omega, hwt⟩, hlt⟩
      have hprefLen : ∀ m ≤ n, (prefixDep m).length ≤ A * n ^ (k + 1) := fun m hm => by
        have hnd : (prefixDep m).Nodup :=
          ((hflatPair m).filter _).imp (fun {u v} h => fun heq => lt_irrefl _ (heq ▸ h))
        exact le_trans (List.Subperm.length_le (List.subperm_of_subset hnd (hprefSub m hm))) (hcardDep x)
      have hprefSz : ∀ m ≤ n, valSize (encodeWordList (prefixDep m)) ≤ A * n ^ (k + 1) * (n + 2) + 1 := by
        intro m hm
        have h1 := valSize_encodeWordList_le (prefixDep m) x.length (fun w hw =>
          length_le_of_wordToNat_le (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hw).2)))
        have h2 := Nat.mul_le_mul (hprefLen m hm) (show x.length + 2 ≤ n + 2 by omega)
        omega
      have hcntD : RunsIn emptyOracle [.word x]
          (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
            (.mkPair (.constVal (.word [])) (.constVal .nil)))
          (4 * n + 20) (.pair (.word (zerosWord n)) (.pair (.word []) .nil)) [] := by
        have h1 := runsIn_prim (op := .consFalse) (runsIn_prim (op := .wordLenUnary)
          (runsIn_var_eq (A := emptyOracle) (env := [.word x]) (i := 0) (v := .word x) rfl))
        have h2 := runsIn_mkPair h1 (runsIn_mkPair (runsIn_const emptyOracle [.word x] (.word []))
          (runsIn_const emptyOracle [.word x] .nil))
        have hzw : false :: zerosWord x.length = zerosWord n := rfl
        simp only [evalPrim, valToWord, List.append_nil, hzw] at h2
        refine runsIn_mono h2 ?_
        simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
          List.length_replicate, List.length_nil]; omega
      set SzMax := A * n ^ (k + 1) * (n + 2) + 1
      set BstepIn := 8 * SzMax + 12 * n + 60
      set BstepOut := Mmax * (BstepIn + 1) + (4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) +
        6 * SzMax + 8 * Mmax + 4 * N₀ + 12 * n + 120
      have hstepOut : ∀ m acc, m < n →
          acc = .pair (.word (zerosWord m)) (encodeWordList (prefixDep m)) →
          ∃ acc' tr', RunsIn emptyOracle (acc :: [.word x]) stepOutD BstepOut acc' tr' ∧
            acc' = .pair (.word (zerosWord (m + 1))) (encodeWordList (prefixDep (m + 1))) ∧
            ∀ q ∈ tr', False := by
        intro m acc hm hacc; subst hacc
        set d0 : List Val := [.pair (.word (zerosWord m)) (encodeWordList (prefixDep m)), .word x]
        have ho0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := emptyOracle) (env := d0) (i := 0)
          (v := .pair (.word (zerosWord m)) (encodeWordList (prefixDep m))) rfl)
        simp only [evalPrim] at ho0
        set d1 : List Val := .word (zerosWord m) :: d0
        have ho1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := emptyOracle) (env := d1) (i := 1)
          (v := .pair (.word (zerosWord m)) (encodeWordList (prefixDep m))) rfl)
        simp only [evalPrim] at ho1
        set d2 : List Val := encodeWordList (prefixDep m) :: d1
        have hltN := runsIn_prim (op := .ltWord) (runsIn_mkPair
          (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 1) (v := .word (zerosWord m)) rfl)
          (runsIn_const emptyOracle d2 (.word (zerosWord N₀))))
        simp only [List.append_nil] at hltN
        have hcf := runsIn_prim (op := .consFalse)
          (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 1) (v := .word (zerosWord m)) rfl)
        have hzwM : false :: zerosWord m = zerosWord (m + 1) := rfl
        simp only [evalPrim, valToWord, hzwM] at hcf
        have hpcLN := (primCost_bool_le (.pair (.word (zerosWord m)) (.word (zerosWord N₀)))).1
        have hpcF : primCost .fst (.pair (.word (zerosWord m)) (encodeWordList (prefixDep m))) = m + 1 := by
          simp [primCost, evalPrim, valSize, zerosWord]
        have hpcS : primCost .snd (.pair (.word (zerosWord m)) (encodeWordList (prefixDep m))) =
            valSize (encodeWordList (prefixDep m)) := rfl
        have hpcC : primCost .consFalse (.word (zerosWord m)) = m + 2 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        have hszPm := hprefSz m (by omega)
        by_cases hmN : m < N₀
        · have hcmp := (hltU m N₀).mpr hmN
          have hprefEq : prefixDep (m + 1) = prefixDep m := by
            simp [prefixDep, List.range_succ, List.flatMap_append, sparseBlock, hmN]
          have hthen := runsIn_mkPair hcf
            (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 0) (v := encodeWordList (prefixDep m)) rfl)
          simp only [List.append_nil] at hthen
          have hite := runsIn_ite
            (e := .mkPair (.prim .consFalse (.var 1))
              (.prim .snd (.repeatW
                (.mkPair (.prim .consFalse (.prim .consFalse (.call (.var 1) (unaryPowProg (4 * c) k))))
                  (.mkPair (.var 1) (.var 0))) stepInD))) hltN (by
            simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
          have hfull := runsIn_letIn ho0 (runsIn_letIn ho1 hite)
          simp only [List.append_nil] at hfull
          refine ⟨_, [], runsIn_mono hfull ?_, by rw [hprefEq], fun _ h => by cases h⟩
          rw [hpcF, hpcS, hpcC]
          simp only [valSize, zerosWord, List.length_replicate] at hpcLN hszPm ⊢
          dsimp only [BstepOut, SzMax, Mmax]; omega
        · have hcmp : ¬ wordToNat (zerosWord m) < wordToNat (zerosWord N₀) :=
            fun h => hmN ((hltU m N₀).mp h)
          set Mm := 4 * c * (m + 2) ^ k + 2
          have hMm_le : Mm ≤ Mmax :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)) 2
          rcases runsIn_unaryPowProg (4 * c) k (zerosWord m) with ⟨Bpow, hBpow, hrunPow⟩
          have hpowCall := runsIn_call
            (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 1) (v := .word (zerosWord m)) rfl) hrunPow
          have hlenZm : (zerosWord m).length = m := List.length_replicate
          rw [hlenZm] at hBpow hpowCall
          have hcntIn' := runsIn_mkPair
            (runsIn_prim (op := .consFalse) (runsIn_prim (op := .consFalse) hpowCall))
            (runsIn_mkPair (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 1) (v := .word (zerosWord m)) rfl)
              (runsIn_var_eq (A := emptyOracle) (env := d2) (i := 0) (v := encodeWordList (prefixDep m)) rfl))
          have hzwMm : false :: false :: zerosWord (4 * c * (m + 2) ^ k) = zerosWord Mm := rfl
          simp only [evalPrim, valToWord, List.append_nil, hzwMm] at hcntIn'
          let subIn (j : ℕ) : List Word :=
            prefixDep m ++ (((List.range j).map (fun t => natToWord (2 ^ m - 1 + t))).filter
              (fun y => decide (wordToNat y < wordToNat x)))
          have hsubPair : ∀ j ≤ Mm, (subIn j).Pairwise (fun u v => wordToNat u < wordToNat v) := by
            intro j hj
            rw [List.pairwise_append]
            refine ⟨(hflatPair m).filter _, ?_, fun a ha b hb => ?_⟩
            · refine (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {u v} huv => by
                simp [wordToNat_natToWord, huv])).filter _
            · rw [List.mem_filter, List.mem_flatMap] at ha; rcases ha.1 with ⟨t, ht, hat⟩
              rw [List.mem_filter, List.mem_map] at hb; rcases hb.1 with ⟨u, hu, rfl⟩
              have haL := (sparseBlock_props hfit).1 a hat
              have hfm := hfit m (by omega)
              have huL : (natToWord (2 ^ m - 1 + u)).length = m := by
                have hum : u < 2 ^ m := lt_of_lt_of_le (lt_of_lt_of_le (List.mem_range.mp hu) hj) hfm
                have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
                have h1 := (natToWord_length_ge_iff (2 ^ m - 1 + u) m).mpr (by omega)
                have h2 := (natToWord_length_le_iff (2 ^ m - 1 + u) m).mpr (by rw [pow_succ]; omega)
                omega
              exact wordToNat_length_lt (by rw [haL, huL]; exact List.mem_range.mp ht)
          have hsubSz : ∀ j ≤ Mm, valSize (encodeWordList (subIn j)) ≤ SzMax := by
            intro j hj
            have hsubX : ∀ w ∈ subIn j, w ∈ sparseDep c k N₀ x := by
              intro w hw
              rcases List.mem_append.mp hw with hw | hw
              · exact hprefSub m (by omega) w hw
              · rw [List.mem_filter, List.mem_map] at hw
                rcases hw with ⟨⟨u, hu, rfl⟩, hlt⟩
                have hum : u < Mm := lt_of_lt_of_le (List.mem_range.mp hu) hj
                simp only [sparseDep, List.mem_filter, List.mem_flatMap, List.mem_range]
                refine ⟨⟨m, by omega, ?_⟩, hlt⟩
                simp only [sparseBlock, hmN, ↓reduceIte, List.mem_map, List.mem_range]
                exact ⟨u, hum, rfl⟩
            have hnd : (subIn j).Nodup :=
              (hsubPair j hj).imp (fun {u v} h => fun heq => lt_irrefl _ (heq ▸ h))
            have hlen : (subIn j).length ≤ A * n ^ (k + 1) :=
              le_trans (List.Subperm.length_le (List.subperm_of_subset hnd hsubX)) (hcardDep x)
            have h1 := valSize_encodeWordList_le (subIn j) x.length (fun w hw =>
              length_le_of_wordToNat_le (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp (hsubX w hw)).2)))
            have h2 := Nat.mul_le_mul hlen (show x.length + 2 ≤ n + 2 by omega)
            dsimp only [SzMax]; omega
          have hstepIn : ∀ j acc, j < Mm →
              acc = .pair (.word (natToWord (2 ^ m - 1 + j))) (encodeWordList (subIn j)) →
              ∃ acc' tr', RunsIn emptyOracle (acc :: d2) stepInD BstepIn acc' tr' ∧
                acc' = .pair (.word (natToWord (2 ^ m - 1 + (j + 1)))) (encodeWordList (subIn (j + 1))) ∧
                ∀ q ∈ tr', False := by
            intro j acc hj hacc; subst hacc
            set y := natToWord (2 ^ m - 1 + j)
            have hnextY : nextWord y = natToWord (2 ^ m - 1 + (j + 1)) := by
              simp [nextWord, y, wordToNat_natToWord, Nat.add_assoc]
            have hfm := hfit m (by omega)
            have hyLen : y.length = m := by
              have hjm : j < 2 ^ m := lt_of_lt_of_le hj hfm
              have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
              have h1 := (natToWord_length_ge_iff (2 ^ m - 1 + j) m).mpr (by omega)
              have h2 := (natToWord_length_le_iff (2 ^ m - 1 + j) m).mpr (by rw [pow_succ]; omega)
              dsimp only [y]; omega
            have hnyLen : (natToWord (2 ^ m - 1 + (j + 1))).length ≤ n := by
              rw [← hnextY]; exact le_trans (nextWord_length_le y) (by omega)
            have hszJ := hsubSz j (by omega)
            have hszJ1 := hsubSz (j + 1) (by omega)
            set r0 : List Val := .pair (.word y) (encodeWordList (subIn j)) :: d2
            have hi0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := emptyOracle) (env := r0) (i := 0)
              (v := .pair (.word y) (encodeWordList (subIn j))) rfl)
            simp only [evalPrim] at hi0
            set r1 : List Val := .word y :: r0
            have hi1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := emptyOracle) (env := r1) (i := 1)
              (v := .pair (.word y) (encodeWordList (subIn j))) rfl)
            simp only [evalPrim] at hi1
            set r2 : List Val := encodeWordList (subIn j) :: r1
            have hltX := runsIn_prim (op := .ltWord) (runsIn_mkPair
              (runsIn_var_eq (A := emptyOracle) (env := r2) (i := 1) (v := .word y) rfl)
              (runsIn_var_eq (A := emptyOracle) (env := r2) (i := 6) (v := .word x) rfl))
            simp only [List.append_nil] at hltX
            have hnx := runsIn_prim (op := .nextW)
              (runsIn_var_eq (A := emptyOracle) (env := r2) (i := 1) (v := .word y) rfl)
            simp only [evalPrim, valToWord, hnextY] at hnx
            have hpcLX := (primCost_bool_le (.pair (.word y) (.word x))).1
            have hpcF0 : primCost .fst (.pair (.word y) (encodeWordList (subIn j))) = y.length + 1 := rfl
            have hpcS0 : primCost .snd (.pair (.word y) (encodeWordList (subIn j))) =
                valSize (encodeWordList (subIn j)) := rfl
            have hpcN : primCost .nextW (.word y) = (natToWord (2 ^ m - 1 + (j + 1))).length + 1 := by
              simp [primCost, evalPrim, valToWord, hnextY, valSize]
            by_cases hcmp : wordToNat y < wordToNat x
            · have hmrgEq : mergeSortedWords (subIn j) [y] = subIn (j + 1) := by
                refine eq_of_pairwise_wordToNat_mem_iff
                  (mergeSortedWords_pairwise _ _ (hsubPair j (by omega)) (List.pairwise_singleton _ _))
                  (hsubPair (j + 1) (by omega)) fun w => ?_
                rw [mem_mergeSortedWords]
                simp only [subIn, List.range_succ, List.map_append, List.map_singleton,
                  List.filter_append, List.filter_cons, List.filter_nil, List.mem_append,
                  List.mem_singleton, y, decide_eq_true hcmp, ↓reduceIte, or_assoc]
              have hmrg := runsIn_prim (op := .mergeWordLists) (runsIn_mkPair
                (runsIn_var_eq (A := emptyOracle) (env := r2) (i := 0) (v := encodeWordList (subIn j)) rfl)
                (runsIn_mkPair (runsIn_var_eq (A := emptyOracle) (env := r2) (i := 1) (v := .word y) rfl)
                  (runsIn_const emptyOracle r2 .nil)))
              have hdec1 : decodeWordList (.pair (.word y) .nil) = [y] := rfl
              simp only [evalPrim, decodeWordList_encodeWordList, hdec1, hmrgEq, List.append_nil] at hmrg
              have hthen := runsIn_mkPair hnx hmrg
              simp only [List.append_nil] at hthen
              have hite := runsIn_ite (e := .mkPair (.prim .nextW (.var 1)) (.var 0)) hltX (by
                simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
              have hfull := runsIn_letIn hi0 (runsIn_letIn hi1 hite)
              simp only [List.append_nil] at hfull
              refine ⟨_, [], runsIn_mono hfull ?_, rfl, fun _ h => by cases h⟩
              have hpcM : primCost .mergeWordLists (.pair (encodeWordList (subIn j)) (.pair (.word y) .nil)) =
                  valSize (encodeWordList (subIn j)) + (y.length + 1 + 1 + 1) + 1 +
                  valSize (encodeWordList (subIn (j + 1))) := by
                simp only [primCost, evalPrim, decodeWordList_encodeWordList, hdec1, hmrgEq, valSize]
              rw [hpcF0, hpcS0, hpcN, hpcM]
              simp only [valSize, BstepIn]; omega
            · have hsubEq : subIn (j + 1) = subIn j := by
                have hdecF : decide (wordToNat (natToWord (2 ^ m - 1 + j)) < wordToNat x) = false :=
                  decide_eq_false hcmp
                simp only [subIn, List.range_succ, List.map_append, List.map_singleton,
                  List.filter_append, List.filter_cons, List.filter_nil, hdecF, Bool.false_eq_true,
                  ↓reduceIte, List.append_nil]
              have helse := runsIn_mkPair hnx
                (runsIn_var_eq (A := emptyOracle) (env := r2) (i := 0) (v := encodeWordList (subIn j)) rfl)
              simp only [List.append_nil] at helse
              have hite := runsIn_ite
                (t := .mkPair (.prim .nextW (.var 1))
                  (.prim .mergeWordLists (.mkPair (.var 0) (.mkPair (.var 1) (.constVal .nil))))) hltX (by
                simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
                  Bool.false_eq_true, ↓reduceIte]; exact helse)
              have hfull := runsIn_letIn hi0 (runsIn_letIn hi1 hite)
              simp only [List.append_nil] at hfull
              refine ⟨_, [], runsIn_mono hfull ?_, by rw [hsubEq], fun _ h => by cases h⟩
              rw [hpcF0, hpcS0, hpcN]; simp only [valSize, BstepIn]; omega
          have hinitEq : zerosWord m = natToWord (2 ^ m - 1 + 0) := by
            rw [Nat.add_zero, ← wordToNat_zerosWord m, natToWord_wordToNat]
          rcases runsIn_repeatW
            (fun j acc => acc = .pair (.word (natToWord (2 ^ m - 1 + j))) (encodeWordList (subIn j)))
            (fun _ => False) hcntIn' (by simp only [hinitEq, subIn, List.range_zero, List.map_nil,
              List.filter_nil, List.append_nil])
            (fun j acc hj hinv => hstepIn j acc (by simpa [zerosWord] using hj) hinv)
            with ⟨accIn, trIn, hrepIn, haccIn, htrInF⟩
          have htrIn : trIn = [] := by
            cases trIn with | nil => rfl | cons q _ => exact False.elim (htrInF q (List.mem_cons_self ..))
          subst htrIn
          have hlenMm : (zerosWord Mm).length = Mm := List.length_replicate
          rw [hlenMm, List.nil_append] at hrepIn; rw [hlenMm] at haccIn
          have hsubEnd : subIn Mm = prefixDep (m + 1) := by
            dsimp only [subIn, prefixDep]
            conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append]
            congr 1; simp only [sparseBlock, hmN, ↓reduceIte, Mm]
          rw [hsubEnd] at haccIn; subst haccIn
          have hsndIn := runsIn_prim (op := .snd) hrepIn
          simp only [evalPrim] at hsndIn
          have helse := runsIn_mkPair hcf hsndIn
          simp only [List.append_nil] at helse
          have hite := runsIn_ite (t := .mkPair (.prim .consFalse (.var 1)) (.var 0)) hltN (by
            simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
              Bool.false_eq_true, ↓reduceIte]; exact helse)
          have hfull := runsIn_letIn ho0 (runsIn_letIn ho1 hite)
          simp only [List.append_nil] at hfull
          refine ⟨_, [], runsIn_mono hfull ?_, rfl, fun _ h => by cases h⟩
          have hszPm1 := hprefSz (m + 1) (by omega)
          have hpcC1 : primCost .consFalse (.word (zerosWord (4 * c * (m + 2) ^ k))) = Mm := by
            simp [primCost, evalPrim, valToWord, valSize, zerosWord, Mm]
          have hpcC2 : primCost .consFalse (.word (false :: zerosWord (4 * c * (m + 2) ^ k))) = Mm + 1 := by
            simp [primCost, evalPrim, valToWord, valSize, zerosWord, Mm]
          have hpcSIn : primCost .snd (.pair (.word (natToWord (2 ^ m - 1 + Mm)))
              (encodeWordList (prefixDep (m + 1)))) = valSize (encodeWordList (prefixDep (m + 1))) := rfl
          have hpowMono : (m + 2) ^ (k + 1) ≤ (x.length + 2) ^ (k + 1) :=
            Nat.pow_le_pow_left (by omega) _
          have hBpow' : Bpow ≤ (4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) + 20 :=
            le_trans hBpow (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpowMono) 20)
          have hmulMm : Mm * (BstepIn + 1) ≤ Mmax * (BstepIn + 1) := Nat.mul_le_mul_right _ hMm_le
          have hszPm' : valSize (encodeWordList (prefixDep m)) ≤ SzMax := hszPm
          have hszPm1' : valSize (encodeWordList (prefixDep (m + 1))) ≤ SzMax := hszPm1
          rw [hpcF, hpcS, hpcC, hpcC1, hpcC2, hpcSIn]
          simp only [valSize, zerosWord, List.length_replicate] at hpcLN ⊢
          have hMm' : Mm ≤ Mmax := hMm_le
          dsimp only [BstepOut, Mm, Mmax] at hMm' hmulMm ⊢
          omega
      rcases runsIn_repeatW
        (fun m acc => acc = .pair (.word (zerosWord m)) (encodeWordList (prefixDep m)))
        (fun _ => False) hcntD (by simp [prefixDep, encodeWordList, zerosWord])
        (fun m acc hm hinv => hstepOut m acc (by simpa [zerosWord] using hm) hinv)
        with ⟨accEnd, trEnd, hrepEnd, haccEnd, htrEndF⟩
      have htrEnd : trEnd = [] := by
        cases trEnd with | nil => rfl | cons q _ => exact False.elim (htrEndF q (List.mem_cons_self ..))
      subst htrEnd
      have hlenN : (zerosWord n).length = n := List.length_replicate
      rw [hlenN, List.nil_append] at hrepEnd; rw [hlenN] at haccEnd
      have hprefFin : prefixDep n = sparseDep c k N₀ x := rfl
      rw [hprefFin] at haccEnd; subst haccEnd
      have hsndEnd := runsIn_prim (op := .snd) hrepEnd
      simp only [evalPrim] at hsndEnd
      refine (runsIn_mono hsndEnd (B' := CD * n ^ KD) ?_).eval
      have hszFin := hprefSz n (le_refl n)
      have hpcSE : primCost .snd (.pair (.word (zerosWord n)) (encodeWordList (sparseDep c k N₀ x))) =
          valSize (encodeWordList (sparseDep c k N₀ x)) := rfl
      rw [hpcSE]
      -- Polynomial arithmetic bound: every term is `≤ const * n ^ KD`
      have hA1 : 1 ≤ A := by dsimp only [A]; exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
      have hSzLe : SzMax ≤ 4 * A * n ^ (k + 2) := by
        have h1 : n + 2 ≤ 3 * n := by omega
        have h2 : A * n ^ (k + 1) * (n + 2) ≤ 3 * A * n ^ (k + 2) := by
          calc A * n ^ (k + 1) * (n + 2) ≤ A * n ^ (k + 1) * (3 * n) := Nat.mul_le_mul_left _ h1
            _ = 3 * A * (n ^ (k + 1) * n) := by ring
            _ = 3 * A * n ^ (k + 2) := by rw [← pow_succ]
        have h3 : 1 ≤ A * n ^ (k + 2) := Nat.mul_pos hA1 (Nat.one_le_pow _ _ (by omega))
        have h4 : 4 * A * n ^ (k + 2) = 3 * A * n ^ (k + 2) + A * n ^ (k + 2) := by ring
        dsimp only [SzMax]; omega
      have hBstepInLe : BstepIn + 1 ≤ 32 * A * n ^ (k + 2) + 73 * n := by
        have h8 : 8 * (4 * A * n ^ (k + 2)) = 32 * A * n ^ (k + 2) := by ring
        dsimp only [BstepIn]; omega
      have hMB : Mmax * (BstepIn + 1) ≤ 32 * (A * A * n ^ (2 * k + 2)) + 73 * (A * n ^ (k + 1)) := by
        have h1 := Nat.mul_le_mul hMmax hBstepInLe
        have hexp : (A * n ^ k) * (32 * A * n ^ (k + 2) + 73 * n) =
            32 * (A * A * (n ^ k * n ^ (k + 2))) + 73 * (A * (n ^ k * n)) := by ring
        rw [hexp, ← pow_add, ← pow_succ, show k + (k + 2) = 2 * k + 2 by omega] at h1
        exact h1
      have h2n : (x.length + 2) ^ (k + 1) ≤ 2 ^ (k + 1) * n ^ (k + 1) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have hnk1 : n ^ (k + 1) * n ≤ n ^ KD := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hnk2 : n ^ (k + 2) * n ≤ n ^ KD := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hn2k2 : n ^ (2 * k + 2) * n ≤ n ^ KD := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hn1 : 1 ≤ n ^ KD := Nat.one_le_pow _ _ (by omega)
      have hnL : n ≤ n ^ KD := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ KD)
      have hn2L : n * n ≤ n ^ KD := by
        rw [show n * n = n ^ 2 by ring]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hAA : A ≤ A * A := Nat.le_mul_of_pos_left A hA1
      have hCD : CD * n ^ KD = 200 * (A * A * n ^ KD) +
          200 * ((4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) * n ^ KD) +
          200 * (N₀ * n ^ KD) + 2400 * n ^ KD := by dsimp only [CD]; ring
      have hT1 : n * (Mmax * (BstepIn + 1)) ≤ 32 * (A * A * n ^ KD) + 73 * (A * n ^ KD) := by
        calc n * (Mmax * (BstepIn + 1))
            ≤ n * (32 * (A * A * n ^ (2 * k + 2)) + 73 * (A * n ^ (k + 1))) := Nat.mul_le_mul_left n hMB
          _ = 32 * (A * A * (n ^ (2 * k + 2) * n)) + 73 * (A * (n ^ (k + 1) * n)) := by ring
          _ ≤ 32 * (A * A * n ^ KD) + 73 * (A * n ^ KD) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn2k2))
                (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnk1))
      have hT2 : n * ((4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1)) ≤
          (4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) * n ^ KD := by
        calc n * ((4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1))
            ≤ n * ((4 * c + 1) * (40 * (k + 1)) * (2 ^ (k + 1) * n ^ (k + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2n)
          _ = (4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) * (n ^ (k + 1) * n) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hnk1
      have hT3 : n * SzMax ≤ 4 * (A * A * n ^ KD) := by
        calc n * SzMax ≤ n * (4 * A * n ^ (k + 2)) := Nat.mul_le_mul_left n hSzLe
          _ = 4 * (A * (n ^ (k + 2) * n)) := by ring
          _ ≤ 4 * (A * A * n ^ KD) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hAA hnk2)
      have hT4 : n * Mmax ≤ A * A * n ^ KD := by
        calc n * Mmax ≤ n * (A * n ^ k) := Nat.mul_le_mul_left n hMmax
          _ = A * (n ^ (k + 1)) := by rw [pow_succ]; ring
          _ ≤ A * A * n ^ KD := Nat.mul_le_mul hAA (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hnk1)
      have hT5 : n * N₀ ≤ N₀ * n ^ KD := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left N₀ hnL
      have hSzFin : SzMax ≤ 4 * (A * A * n ^ KD) :=
        le_trans (Nat.le_mul_of_pos_left SzMax (by omega)) hT3
      have hOutExp : n * (BstepOut + 1) = n * (Mmax * (BstepIn + 1)) +
          n * ((4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1)) +
          6 * (n * SzMax) + 8 * (n * Mmax) + 4 * (n * N₀) + 12 * (n * n) + 121 * n := by
        dsimp only [BstepOut]; ring
      have hAnK : A * n ^ KD ≤ A * A * n ^ KD := Nat.mul_le_mul_right _ hAA
      have hszFin' : valSize (encodeWordList (sparseDep c k N₀ x)) ≤ SzMax := hszFin
      omega
  -- Now construct the `PTimeMartingale` program computing `sparseMart c k N₀` by folding over `progDep`!
  let stepFold : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.mkPair (.prim .snd (.var 1))
          (.prim .ratMul (.mkPair (.var 0)
            (.ite (.query (.prim .fst (.var 1)))
              (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2))))))))
  rcases hvalidDep.poly_comp with ⟨pD, cD, kD, hofD, hpD⟩
  let progMartClean : WordProg :=
    .letIn pD
      (.prim .snd (.repeatW (.mkPair (.prim .listLenUnary (.var 0))
        (.mkPair (.var 0) (.constVal (.rat 1)))) stepFold))
  set A := (4 * c + 2) * 2 ^ k
  set KM := max kD (2 * k + 6)
  set CM := 200 * (cD + A * A + 10) + 400
  refine ⟨⟨sparseMart c k N₀, isMartingale_sparseMart c k N₀, sparseDep c k N₀, hvalidDep,
    progMartClean, CM, KM, fun L x => ?_⟩, fun L hL B => ?_⟩
  · set n := x.length + 1
    set depX := sparseDep c k N₀ x
    have hdepLen : depX.length ≤ A * n ^ (k + 1) := hcardDep x
    have hdepW : ∀ w ∈ depX, w.length ≤ x.length := fun w hw =>
      length_le_of_wordToNat_le (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hw).2))
    have hszDep : valSize (encodeWordList depX) ≤ A * n ^ (k + 1) * (n + 2) + 1 := by
      have h1 := valSize_encodeWordList_le depX x.length hdepW
      have h2 := Nat.mul_le_mul hdepLen (show x.length + 2 ≤ n + 2 by omega)
      omega
    rcases hpD x with ⟨rD, hrD⟩
    have hpD_L : RunsIn L [.word x] pD (cD * n ^ kD) (encodeWordList depX) [] :=
      runsIn_of_eval (evalProg_oracleFree_indep hofD emptyOracle L _ _ hrD)
    have hpairLen : pairListLen (encodeWordList depX) = depX.length := by
      induction depX with | nil => rfl | cons _ _ ih => simp [encodeWordList, pairListLen, ih]
    have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
    have hszHalf : ratSize (1 / 2 : ℚ) ≤ 6 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_three_halves.2; omega)
    have hsz32 : ratSize (3 / 2 : ℚ) ≤ 6 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_three_halves.1; omega)
    let qPref (j : ℕ) : ℚ := ((depX.take j).map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod
    have hmlQ : ∀ j ≤ depX.length, ratMaxLog (qPref j) ≤ 4 * j + 1 := by
      intro j hj; induction j with
      | zero => simp [qPref, ratMaxLog]; decide
      | succ t ih =>
          have iht := ih (by omega)
          have hstepQ : qPref (t + 1) = qPref t * (if L depX[t] then (1 / 2 : ℚ) else 3 / 2) := by
            dsimp only [qPref]
            rw [List.take_succ_eq_append_getElem (by omega : t < depX.length), List.map_append,
              List.map_singleton, List.prod_append, List.prod_singleton]
          rw [hstepQ]
          have hm := ratMaxLog_mul_le (qPref t) (if L depX[t] then (1 / 2 : ℚ) else 3 / 2)
          have hmf : ratMaxLog (if L depX[t] then (1 / 2 : ℚ) else 3 / 2) ≤ 2 := by
            cases L depX[t]
            · simpa using ratMaxLog_three_halves.1
            · simpa using ratMaxLog_three_halves.2
          omega
    set envD : List Val := [encodeWordList depX, .word x]
    have hcntF := runsIn_mkPair
      (runsIn_prim (op := .listLenUnary) (runsIn_var_eq (A := L) (env := envD) (i := 0)
        (v := encodeWordList depX) rfl))
      (runsIn_mkPair (runsIn_var_eq (A := L) (env := envD) (i := 0) (v := encodeWordList depX) rfl)
        (runsIn_const L envD (.rat 1)))
    simp only [evalPrim, hpairLen, List.append_nil] at hcntF
    set SzMax := A * n ^ (k + 1) * (n + 2) + 1
    set BstepF := 4 * SzMax + 32 * depX.length + 4 * n + 80
    have hstepF : ∀ j acc, j < depX.length →
        acc = .pair (encodeWordList (depX.drop j)) (.rat (qPref j)) →
        ∃ acc' tr', RunsIn L (acc :: envD) stepFold BstepF acc' tr' ∧
          acc' = .pair (encodeWordList (depX.drop (j + 1))) (.rat (qPref (j + 1))) ∧
          ∀ q ∈ tr', q ∈ depX := by
      intro j acc hj hacc; subst hacc
      have hdrop : depX.drop j = depX[j] :: depX.drop (j + 1) := List.drop_eq_getElem_cons hj
      set y := depX[j]
      have hyMem : y ∈ depX := List.getElem_mem hj
      have hyLen : y.length ≤ x.length := hdepW y hyMem
      have hszD0 : valSize (encodeWordList (depX.drop j)) ≤ SzMax := by
        have h1 := valSize_encodeWordList_le (depX.drop j) x.length (fun w hw => hdepW w (List.mem_of_mem_drop hw))
        have h2 : (depX.drop j).length * (x.length + 2) ≤ A * n ^ (k + 1) * (n + 2) :=
          Nat.mul_le_mul (by simp; omega) (by omega)
        dsimp only [SzMax]; omega
      have hszD1 : valSize (encodeWordList (depX.drop (j + 1))) ≤ SzMax := by
        have h1 := valSize_encodeWordList_le (depX.drop (j + 1)) x.length
          (fun w hw => hdepW w (List.mem_of_mem_drop hw))
        have h2 : (depX.drop (j + 1)).length * (x.length + 2) ≤ A * n ^ (k + 1) * (n + 2) :=
          Nat.mul_le_mul (by simp; omega) (by omega)
        dsimp only [SzMax]; omega
      have hszQj : ratSize (qPref j) ≤ 8 * depX.length + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := hmlQ j (by omega); omega)
      have hszQj1 : ratSize (qPref (j + 1)) ≤ 8 * depX.length + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by have := hmlQ (j + 1) (by omega); omega)
      have hqStep : qPref j * (if L y then (1 / 2 : ℚ) else 3 / 2) = qPref (j + 1) := by
        dsimp only [qPref, y]
        rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton]
      set f0 : List Val := .pair (encodeWordList (depX.drop j)) (.rat (qPref j)) :: envD
      have hf0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := L) (env := f0) (i := 0)
        (v := .pair (encodeWordList (depX.drop j)) (.rat (qPref j))) rfl)
      simp only [evalPrim] at hf0
      set f1 : List Val := encodeWordList (depX.drop j) :: f0
      have hf1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := L) (env := f1) (i := 1)
        (v := .pair (encodeWordList (depX.drop j)) (.rat (qPref j))) rfl)
      simp only [evalPrim] at hf1
      set f2 : List Val := .rat (qPref j) :: f1
      have hsndD : RunsIn L f2 (.prim .snd (.var 1))
          (1 + primCost .snd (encodeWordList (depX.drop j)) + 1)
          (encodeWordList (depX.drop (j + 1))) [] := by
        have h := runsIn_prim (op := .snd) (runsIn_var_eq (A := L) (env := f2) (i := 1)
          (v := encodeWordList (depX.drop j)) rfl)
        have hev : evalPrim .snd (encodeWordList (depX.drop j)) = encodeWordList (depX.drop (j + 1)) := by
          rw [hdrop]; rfl
        rwa [hev] at h
      have hfstY : RunsIn L f2 (.prim .fst (.var 1))
          (1 + primCost .fst (encodeWordList (depX.drop j)) + 1) (.word y) [] := by
        have h := runsIn_prim (op := .fst) (runsIn_var_eq (A := L) (env := f2) (i := 1)
          (v := encodeWordList (depX.drop j)) rfl)
        have hev : evalPrim .fst (encodeWordList (depX.drop j)) = .word y := by rw [hdrop]; rfl
        rwa [hev] at h
      have hqry := runsIn_query hfstY
      simp only [valToWord, List.nil_append] at hqry
      have hite := runsIn_ite hqry (by
        show RunsIn L f2 (if valIsTrue (boolVal (L y)) then .constVal (.rat (1 / 2)) else .constVal (.rat (3 / 2)))
          10 (.rat (if L y then 1 / 2 else 3 / 2)) []
        cases L y
        · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
          exact runsIn_mono (runsIn_const L f2 (.rat (3 / 2))) (by simp only [valSize]; omega)
        · simp only [valIsTrue_boolVal, ↓reduceIte]
          exact runsIn_mono (runsIn_const L f2 (.rat (1 / 2))) (by simp only [valSize]; omega))
      simp only [List.append_nil] at hite
      have hmul := runsIn_prim (op := .ratMul) (runsIn_mkPair
        (runsIn_var_eq (A := L) (env := f2) (i := 0) (v := .rat (qPref j)) rfl) hite)
      simp only [evalPrim, valToRat, hqStep, List.nil_append] at hmul
      have hout := runsIn_mkPair hsndD hmul
      have hfull := runsIn_letIn hf0 (runsIn_letIn hf1 hout)
      simp only [List.nil_append] at hfull
      refine ⟨_, [y], runsIn_mono hfull ?_, rfl,
        fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hyMem⟩
      have hpcF0 : primCost .fst (.pair (encodeWordList (depX.drop j)) (.rat (qPref j))) =
          valSize (encodeWordList (depX.drop j)) := rfl
      have hpcS0 : primCost .snd (.pair (encodeWordList (depX.drop j)) (.rat (qPref j))) = ratSize (qPref j) := rfl
      have hpcFD : primCost .fst (encodeWordList (depX.drop j)) = y.length + 1 := by rw [hdrop]; rfl
      have hpcSD : primCost .snd (encodeWordList (depX.drop j)) = valSize (encodeWordList (depX.drop (j + 1))) := by
        rw [hdrop]; rfl
      have hpcM : primCost .ratMul (.pair (.rat (qPref j)) (.rat (if L y then 1 / 2 else 3 / 2))) =
          ratSize (qPref (j + 1)) := by
        simp only [primCost, evalPrim, valToRat, hqStep, valSize]
      have hszM : ratSize (if L y then (1 / 2 : ℚ) else 3 / 2) ≤ 6 := by cases L y <;> assumption
      rw [hpcF0, hpcS0, hpcFD, hpcSD, hpcM]
      simp only [valSize, BstepF]; omega
    rcases runsIn_repeatW (fun j acc => acc = .pair (encodeWordList (depX.drop j)) (.rat (qPref j)))
      (fun q => q ∈ depX) hcntF (by simp [qPref])
      (fun j acc hj hinv => hstepF j acc (by simpa [zerosWord] using hj) hinv)
      with ⟨accE, trE, hrepE, haccE, htrE⟩
    have hlenD : (zerosWord depX.length).length = depX.length := List.length_replicate
    rw [hlenD, List.nil_append] at hrepE; rw [hlenD] at haccE
    have hqFin : qPref depX.length = sparseMart c k N₀ (charPrefix L (wordToNat x)) := by
      rw [sparseMart_eq_prod_sparseDep hfit]; dsimp only [qPref, depX]; rw [List.take_length]
    rw [hqFin] at haccE; subst haccE
    have hsndE := runsIn_prim (op := .snd) hrepE
    simp only [evalPrim] at hsndE
    have hprog := runsIn_letIn hpD_L hsndE
    simp only [List.nil_append] at hprog
    have hprogM : RunsIn L [.word x] progMartClean (CM * n ^ KM)
        (.rat (sparseMart c k N₀ (charPrefix L (wordToNat x)))) trE := by
      refine runsIn_mono hprog ?_
      have hszFin : ratSize (sparseMart c k N₀ (charPrefix L (wordToNat x))) ≤ 8 * depX.length + 4 := by
        rw [← hqFin]; exact le_trans (ratSize_le_ratMaxLog _) (by have := hmlQ depX.length (le_refl _); omega)
      have hA1 : 1 ≤ A := by dsimp only [A]; exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
      have hAA : A ≤ A * A := Nat.le_mul_of_pos_left A hA1
      have hSzLe : SzMax ≤ 4 * A * n ^ (k + 2) := by
        have h1 : n + 2 ≤ 3 * n := by omega
        have h2 : A * n ^ (k + 1) * (n + 2) ≤ 3 * A * n ^ (k + 2) := by
          calc A * n ^ (k + 1) * (n + 2) ≤ A * n ^ (k + 1) * (3 * n) := Nat.mul_le_mul_left _ h1
            _ = 3 * A * (n ^ (k + 1) * n) := by ring
            _ = 3 * A * n ^ (k + 2) := by rw [← pow_succ]
        have h3 : 1 ≤ A * n ^ (k + 2) := Nat.mul_pos hA1 (Nat.one_le_pow _ _ (by omega))
        have h4 : 4 * A * n ^ (k + 2) = 3 * A * n ^ (k + 2) + A * n ^ (k + 2) := by ring
        dsimp only [SzMax]; omega
      have hnkD : n ^ kD ≤ n ^ KM := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hn1 : 1 ≤ n ^ KM := Nat.one_le_pow _ _ (by omega)
      have hnL : n ≤ n ^ KM := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n)
          (le_trans (show 1 ≤ 2 * k + 6 by omega) (le_max_right kD (2 * k + 6)))
      have hnk1 : n ^ (k + 1) ≤ n ^ KM :=
        Nat.pow_le_pow_right (by omega) (le_trans (by omega) (le_max_right kD (2 * k + 6)))
      have hnk2 : n ^ (k + 2) ≤ n ^ KM :=
        Nat.pow_le_pow_right (by omega) (le_trans (by omega) (le_max_right kD (2 * k + 6)))
      have hn2k3 : n ^ (2 * k + 3) ≤ n ^ KM :=
        Nat.pow_le_pow_right (by omega) (le_trans (by omega) (le_max_right kD (2 * k + 6)))
      have hdepKM : depX.length ≤ A * A * n ^ KM := le_trans hdepLen (Nat.mul_le_mul hAA hnk1)
      have hSzKM : SzMax ≤ 4 * (A * A * n ^ KM) := le_trans hSzLe (by
        calc 4 * A * n ^ (k + 2) = 4 * (A * n ^ (k + 2)) := by ring
          _ ≤ 4 * (A * A * n ^ KM) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hAA hnk2))
      have hDSz : depX.length * SzMax ≤ 4 * (A * A * n ^ KM) := by
        calc depX.length * SzMax ≤ (A * n ^ (k + 1)) * (4 * A * n ^ (k + 2)) := Nat.mul_le_mul hdepLen hSzLe
          _ = 4 * (A * A * (n ^ (k + 1) * n ^ (k + 2))) := by ring
          _ = 4 * (A * A * n ^ (2 * k + 3)) := by rw [← pow_add, show (k + 1) + (k + 2) = 2 * k + 3 by omega]
          _ ≤ 4 * (A * A * n ^ KM) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn2k3)
      have hDD : depX.length * depX.length ≤ A * A * n ^ KM := by
        calc depX.length * depX.length ≤ (A * n ^ (k + 1)) * (A * n ^ (k + 1)) := Nat.mul_le_mul hdepLen hdepLen
          _ = A * A * (n ^ (k + 1) * n ^ (k + 1)) := by ring
          _ = A * A * n ^ (2 * k + 2) := by rw [← pow_add, show (k + 1) + (k + 1) = 2 * k + 2 by omega]
          _ ≤ A * A * n ^ KM := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
              (le_trans (by omega) (le_max_right kD (2 * k + 6))))
      have hDn : depX.length * n ≤ A * A * n ^ KM := by
        calc depX.length * n ≤ (A * n ^ (k + 1)) * n := Nat.mul_le_mul_right n hdepLen
          _ = A * (n ^ (k + 1) * n) := by ring
          _ = A * n ^ (k + 2) := by rw [← pow_succ]
          _ ≤ A * A * n ^ KM := Nat.mul_le_mul hAA hnk2
      have hStepExp : depX.length * (BstepF + 1) =
          4 * (depX.length * SzMax) + 32 * (depX.length * depX.length) + 4 * (depX.length * n) + 81 * depX.length := by
        dsimp only [BstepF]; ring
      have hcDK : cD * n ^ kD ≤ cD * n ^ KM := Nat.mul_le_mul_left cD hnkD
      have hCM : CM * n ^ KM = 200 * (cD * n ^ KM) + 200 * (A * A * n ^ KM) + 2400 * n ^ KM := by
        dsimp only [CM]; ring
      have hpcL : primCost .listLenUnary (encodeWordList depX) = valSize (encodeWordList depX) + depX.length + 1 := by
        simp only [primCost, evalPrim, hpairLen, valSize, zerosWord, List.length_replicate]; omega
      have hpcS : primCost .snd (.pair (encodeWordList (depX.drop depX.length))
          (.rat (sparseMart c k N₀ (charPrefix L (wordToNat x))))) =
          ratSize (sparseMart c k N₀ (charPrefix L (wordToNat x))) := rfl
      rw [hpcL, hpcS]
      simp only [valSize, zerosWord, List.length_replicate]
      have hszDep' : valSize (encodeWordList depX) ≤ SzMax := hszDep
      omega
    rcases hprogM.eval with ⟨r, hr⟩
    exact ⟨trE, r, hr, htrE⟩
  · -- Succeeds on every `L` with `IsSparseWith (fun n => c * (n + 1) ^ k) L`
    let t : ℕ := B.num.natAbs + 1
    have ht : B ≤ (t : ℚ) := by
      have hden1 : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast B.den_pos
      have hnum : (B.num : ℚ) ≤ (B.num.natAbs : ℚ) := by
        have hInt : B.num ≤ (B.num.natAbs : ℤ) := Int.le_natAbs
        rw [← Int.cast_natCast]; exact_mod_cast hInt
      have hB : B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
      rw [hB, div_le_iff₀ (by positivity)]
      have hle1 : (B.num.natAbs : ℚ) ≤ (t : ℚ) := by dsimp only [t]; push_cast; linarith
      have hle2 : (t : ℚ) ≤ (t : ℚ) * (B.den : ℚ) := le_mul_of_one_le_right (by positivity) hden1
      linarith
    refine ⟨wordToNat (zerosWord (N₀ + t)), ?_⟩
    dsimp only
    rw [sparseMart_eq_prod_sparseDep hfit]
    have hdepEq : sparseDep c k N₀ (zerosWord (N₀ + t)) =
        (List.range (N₀ + t)).flatMap (sparseBlock c k N₀) := by
      unfold sparseDep
      have hlen : (zerosWord (N₀ + t)).length = N₀ + t := List.length_replicate
      rw [hlen, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append]
      have hfilt1 : (((List.range (N₀ + t)).flatMap (sparseBlock c k N₀)).filter
          (fun y => decide (wordToNat y < wordToNat (zerosWord (N₀ + t))))) =
          (List.range (N₀ + t)).flatMap (sparseBlock c k N₀) := by
        rw [List.filter_eq_self]
        intro y hy
        rw [List.mem_flatMap] at hy; rcases hy with ⟨m, hm, hym⟩
        have hyL := (sparseBlock_props hfit).1 y hym
        rw [decide_eq_true_eq]
        exact wordToNat_length_lt (by rw [hyL, hlen]; exact List.mem_range.mp hm)
      have hfilt2 : ((sparseBlock c k N₀ (N₀ + t)).filter
          (fun y => decide (wordToNat y < wordToNat (zerosWord (N₀ + t))))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have hyL := (sparseBlock_props hfit).1 y hy
        simp only [decide_eq_true_eq, not_lt]
        rw [wordToNat_zerosWord]
        have hb := (wordToNat_bounds y).1; rw [hyL] at hb; exact hb
      rw [hfilt1, hfilt2, List.append_nil]
    rw [hdepEq]
    have hflatProd : ∀ M : ℕ,
        (((List.range M).flatMap (sparseBlock c k N₀)).map
          (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod =
        ∏ m ∈ Finset.range M,
          ((sparseBlock c k N₀ m).map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
            List.prod_append, Finset.prod_range_succ, ih]
    rw [hflatProd, Finset.prod_range_add]
    have hpre : (∏ m ∈ Finset.range N₀,
        ((sparseBlock c k N₀ m).map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod) = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      simp [sparseBlock, Finset.mem_range.mp hm]
    rw [hpre, one_mul]
    have hge2 : ∀ j < t, (2 : ℚ) ≤
        ((sparseBlock c k N₀ (N₀ + j)).map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod := by
      intro j _
      set m := N₀ + j
      have hmN : ¬ m < N₀ := by omega
      have hsub : ∀ w ∈ (sparseBlock c k N₀ m).filter (fun y => L y),
          w ∈ (wordsOfLen m).filter (fun y => L y) := by
        intro w hw
        rw [List.mem_filter] at hw ⊢
        exact ⟨(mem_wordsOfLen_iff m w).mpr ((sparseBlock_props hfit).1 w hw.1), hw.2⟩
      have hnd : ((sparseBlock c k N₀ m).filter (fun y => L y)).Nodup :=
        ((sparseBlock_props hfit).2.imp (fun {u v} h => fun (heq : u = v) => lt_irrefl _ (heq ▸ h))).filter _
      have hcnt := le_trans (List.Subperm.length_le (List.subperm_of_subset hnd hsub)) (hL m)
      have hlen : 4 * (c * (m + 1) ^ k) + 2 ≤ (sparseBlock c k N₀ m).length := by
        simp only [sparseBlock, hmN, ↓reduceIte, List.length_map, List.length_range]
        have hmono : (m + 1) ^ k ≤ (m + 2) ^ k := Nat.pow_le_pow_left (by omega) k
        have := Nat.mul_le_mul_left (4 * c) hmono
        linarith
      exact sparse_block_prod_ge_two L (sparseBlock c k N₀ m) (c * (m + 1) ^ k) hcnt hlen
    have hprod2 : ∀ s, (∀ j < s, (2 : ℚ) ≤
        ((sparseBlock c k N₀ (N₀ + j)).map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod) →
        (2 : ℚ) ^ s ≤ ∏ j ∈ Finset.range s,
          ((sparseBlock c k N₀ (N₀ + j)).map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2)).prod := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ih =>
          intro hs
          rw [pow_succ, Finset.prod_range_succ]
          have h1 := ih (fun j hj => hs j (by omega))
          have h2 := hs s (by omega)
          have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ s := by positivity
          nlinarith
    have hprodT := hprod2 t hge2
    have h2t : (t : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast nat_le_two_pow t
    linarith

/-- Single-step multiplier of the universal exponential sparse martingale:
abstains (`1`) on strings of length `< 4`, and bets `(3/2, 1/2)` on every string of length `≥ 4`. -/
def eSparseMult (y : Word) (b : Bool) : ℚ :=
  if y.length < 4 then 1 else if b then 1 / 2 else 3 / 2

/-- Universal exponential sparse martingale succeeding on every polynomially sparse language. -/
def eSparseMart (w : List Bool) : ℚ :=
  ∏ i ∈ Finset.range w.length, eSparseMult (natToWord i) (w.getD i false)

/-- One-bit extension identity for `eSparseMart`. -/
theorem eSparseMart_append_singleton (w : List Bool) (b : Bool) :
    eSparseMart (w ++ [b]) = eSparseMart w * eSparseMult (natToWord w.length) b := by
  unfold eSparseMart
  rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hil : i < w.length := Finset.mem_range.mp hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
  · simp [List.getD_eq_getElem?_getD]

/-- `eSparseMart` is an exact rational martingale. -/
theorem isMartingale_eSparseMart : IsMartingale eSparseMart := by
  have hnn : ∀ y b, 0 ≤ eSparseMult y b := fun y b => by unfold eSparseMult; split_ifs <;> norm_num
  have hsum : ∀ y, eSparseMult y false + eSparseMult y true = 2 := fun y => by
    by_cases h : y.length < 4
    · rw [eSparseMult, eSparseMult, ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true h)]; norm_num
    · rw [eSparseMult, eSparseMult, ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false h)]; norm_num
  refine ⟨fun w => ?_, fun w => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp [eSparseMart]
    | append_singleton w b ih => rw [eSparseMart_append_singleton]; exact mul_nonneg ih (hnn _ _)
  · rw [eSparseMart_append_singleton, eSparseMart_append_singleton, ← mul_add, hsum]; ring

/-- `eSparseMart w` is always strictly positive (`0 < eSparseMart w`). -/
theorem eSparseMart_pos (w : List Bool) : 0 < eSparseMart w := by
  induction w using List.reverseRecOn with
  | nil => simp [eSparseMart]
  | append_singleton w b ih =>
      rw [eSparseMart_append_singleton]
      have hpos : 0 < eSparseMult (natToWord w.length) b := by
        unfold eSparseMult; split_ifs <;> norm_num
      exact mul_pos ih hpos

/-- Bit-size bound: `ratMaxLog (eSparseMart w) ≤ 4 * w.length + 1`. -/
theorem ratMaxLog_eSparseMart_le (w : List Bool) : ratMaxLog (eSparseMart w) ≤ 4 * w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp [eSparseMart, ratMaxLog]; decide
  | append_singleton w b ih =>
      rw [eSparseMart_append_singleton, List.length_append, List.length_singleton]
      have hm := ratMaxLog_mul_le (eSparseMart w) (eSparseMult (natToWord w.length) b)
      have h1 : ratMaxLog (1 : ℚ) ≤ 2 := by simp [ratMaxLog]; decide
      have hmf : ratMaxLog (eSparseMult (natToWord w.length) b) ≤ 2 := by
        unfold eSparseMult; split_ifs
        · exact h1
        · exact ratMaxLog_three_halves.2
        · exact ratMaxLog_three_halves.1
      omega

/-- **All Polynomially Sparse Languages Have `E`-Measure Zero (`hasEMeasureZero_polySparse`):**
Unconditionally, `{L | IsPolySparse L}` has Lutz `E`-measure zero (`HasEMeasureZero`). -/
theorem hasEMeasureZero_polySparse : HasEMeasureZero {L : Lang | IsPolySparse L} := by
  let stepE : WordProg :=
    .letIn (.prim .fst (.var 0))
      (.letIn (.prim .snd (.var 1))
        (.mkPair (.prim .nextW (.var 1))
          (.prim .ratMul (.mkPair (.var 0)
            (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 1)) (.constVal (.word (zerosWord 4)))))
              (.constVal (.rat 1))
              (.ite (.query (.var 1)) (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2)))))))))
  let progE : WordProg :=
    .prim .snd (.repeatW (.mkPair wordToNatUnaryProg
      (.mkPair (.constVal (.word [])) (.constVal (.rat 1)))) stepE)
  refine ⟨⟨eSparseMart, isMartingale_eSparseMart, progE, 12, fun L x => ?_⟩, fun L hL B => ?_⟩
  · set n := x.length + 1
    set N := 2 ^ n
    have hwx : wordToNat x < N := by have := (wordToNat_bounds x).2; dsimp only [N, n]; omega
    have hnN : n ≤ N := nat_le_two_pow n
    have hsz1 : ratSize 1 ≤ 4 := le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
    have hszHalf : ratSize (1 / 2 : ℚ) ≤ 6 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_three_halves.2; omega)
    have hsz32 : ratSize (3 / 2 : ℚ) ≤ 6 :=
      le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_three_halves.1; omega)
    have hcnt := runsIn_mkPair (runsIn_wordToNatUnaryProg L x)
      (runsIn_mkPair (runsIn_const L [.word x] (.word [])) (runsIn_const L [.word x] (.rat 1)))
    simp only [List.append_nil] at hcnt
    set Bstep := 40 * N + 160
    have hlt4 : ∀ a : ℕ, wordToNat (zerosWord a) < wordToNat (zerosWord 4) ↔ a < 4 := by
      intro a; rw [wordToNat_zerosWord, wordToNat_zerosWord]
      constructor
      · intro h; by_contra hge; push Not at hge
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
      · intro h
        have h1 : 2 ^ (a + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) h
        have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ] at h1; omega
    have hstep : ∀ i acc, i < wordToNat x →
        acc = .pair (.word (natToWord i)) (.rat (eSparseMart (charPrefix L i))) →
        ∃ acc' tr', RunsIn L (acc :: [.word x]) stepE Bstep acc' tr' ∧
          acc' = .pair (.word (natToWord (i + 1))) (.rat (eSparseMart (charPrefix L (i + 1)))) ∧
          ∀ q ∈ tr', wordToNat q < wordToNat x := by
      intro i acc hi hacc; subst hacc
      set y := natToWord i
      have hyx : wordToNat y < wordToNat x := by simp [y, wordToNat_natToWord, hi]
      have hyLen : y.length ≤ x.length := length_le_of_wordToNat_le (Nat.le_of_lt hyx)
      have hnextY : nextWord y = natToWord (i + 1) := by simp [nextWord, y, wordToNat_natToWord]
      have hnyLen : (natToWord (i + 1)).length ≤ n := by
        rw [← hnextY]; exact le_trans (nextWord_length_le y) (by omega)
      set qi := eSparseMart (charPrefix L i)
      set qi1 := eSparseMart (charPrefix L (i + 1))
      have hszQi : ratSize qi ≤ 8 * N + 4 :=
        le_trans (ratSize_le_ratMaxLog qi) (by
          have h := ratMaxLog_eSparseMart_le (charPrefix L i)
          rw [charPrefix_length] at h; dsimp only [qi]; omega)
      have hszQi1 : ratSize qi1 ≤ 8 * N + 12 :=
        le_trans (ratSize_le_ratMaxLog qi1) (by
          have h := ratMaxLog_eSparseMart_le (charPrefix L (i + 1))
          rw [charPrefix_length] at h; dsimp only [qi1]; omega)
      have hqEq : qi * eSparseMult y (L y) = qi1 := by
        dsimp only [qi, qi1, y]; rw [charPrefix_succ, eSparseMart_append_singleton, charPrefix_length]
      set e0 : List Val := [.pair (.word y) (.rat qi), .word x]
      have h0 := runsIn_prim (op := .fst) (runsIn_var_eq (A := L) (env := e0) (i := 0)
        (v := .pair (.word y) (.rat qi)) rfl)
      simp only [evalPrim] at h0
      set e1 : List Val := .word y :: e0
      have h1 := runsIn_prim (op := .snd) (runsIn_var_eq (A := L) (env := e1) (i := 1)
        (v := .pair (.word y) (.rat qi)) rfl)
      simp only [evalPrim] at h1
      set e2 : List Val := .rat qi :: e1
      have hlt := runsIn_prim (op := .ltWord) (runsIn_mkPair
        (runsIn_prim (op := .wordLenUnary) (runsIn_var_eq (A := L) (env := e2) (i := 1) (v := .word y) rfl))
        (runsIn_const L e2 (.word (zerosWord 4))))
      simp only [List.append_nil] at hlt
      have hmult : ∃ trM, RunsIn L e2
          (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 1)) (.constVal (.word (zerosWord 4)))))
            (.constVal (.rat 1))
            (.ite (.query (.var 1)) (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2)))))
          (4 * n + 60) (.rat (eSparseMult y (L y))) trM ∧
          ∀ q ∈ trM, wordToNat q < wordToNat x := by
        have hpcL := (primCost_bool_le (.pair (.word (zerosWord y.length)) (.word (zerosWord 4)))).1
        have hpcW : primCost .wordLenUnary (.word y) = y.length + 1 := by
          simp [primCost, evalPrim, valToWord, valSize, zerosWord]
        by_cases hy4 : y.length < 4
        · have hcmp := (hlt4 y.length).mpr hy4
          have hmEq : eSparseMult y (L y) = 1 := by simp [eSparseMult, hy4]
          have hite := runsIn_ite
            (e := .ite (.query (.var 1)) (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2)))) hlt (by
            simp only [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]
            exact runsIn_const L e2 (.rat 1))
          refine ⟨[], runsIn_mono (by rw [hmEq]; exact hite) ?_, fun _ h => by cases h⟩
          rw [hpcW]; simp only [evalPrim, valToWord, valSize, zerosWord, List.length_replicate] at hpcL ⊢
          omega
        · have hcmp : ¬ wordToNat (zerosWord y.length) < wordToNat (zerosWord 4) :=
            fun h => hy4 ((hlt4 y.length).mp h)
          have hmEq : eSparseMult y (L y) = if L y then 1 / 2 else 3 / 2 := by simp [eSparseMult, hy4]
          have hqry := runsIn_query (runsIn_var_eq (A := L) (env := e2) (i := 1) (v := .word y) rfl)
          simp only [valToWord] at hqry
          have hiteQ := runsIn_ite hqry (by
            show RunsIn L e2 (if valIsTrue (boolVal (L y)) then .constVal (.rat (1 / 2)) else .constVal (.rat (3 / 2)))
              10 (.rat (if L y then 1 / 2 else 3 / 2)) []
            cases L y
            · simp only [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
              exact runsIn_mono (runsIn_const L e2 (.rat (3 / 2))) (by simp only [valSize]; omega)
            · simp only [valIsTrue_boolVal, ↓reduceIte]
              exact runsIn_mono (runsIn_const L e2 (.rat (1 / 2))) (by simp only [valSize]; omega))
          have hite := runsIn_ite (t := .constVal (.rat 1)) hlt (by
            simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
              Bool.false_eq_true, ↓reduceIte]; exact hiteQ)
          simp only [List.nil_append, List.append_nil] at hite
          refine ⟨[y], runsIn_mono (by rw [hmEq]; exact hite) ?_,
            fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hyx⟩
          rw [hpcW]; simp only [evalPrim, valToWord, valSize, zerosWord, List.length_replicate] at hpcL ⊢
          omega
      rcases hmult with ⟨trM, hrunM, htrM⟩
      have hnx := runsIn_prim (op := .nextW) (runsIn_var_eq (A := L) (env := e2) (i := 1) (v := .word y) rfl)
      simp only [evalPrim, valToWord, hnextY] at hnx
      have hmul := runsIn_prim (op := .ratMul) (runsIn_mkPair
        (runsIn_var_eq (A := L) (env := e2) (i := 0) (v := .rat qi) rfl) hrunM)
      simp only [evalPrim, valToRat, hqEq, List.nil_append] at hmul
      have hout := runsIn_mkPair hnx hmul
      have hfull := runsIn_letIn h0 (runsIn_letIn h1 hout)
      simp only [List.nil_append] at hfull
      refine ⟨_, trM, runsIn_mono hfull ?_, rfl, htrM⟩
      have hpcF : primCost .fst (.pair (.word y) (.rat qi)) = y.length + 1 := rfl
      have hpcS : primCost .snd (.pair (.word y) (.rat qi)) = ratSize qi := rfl
      have hpcN : primCost .nextW (.word y) = (natToWord (i + 1)).length + 1 := by
        simp [primCost, evalPrim, valToWord, hnextY, valSize]
      have hpcM : primCost .ratMul (.pair (.rat qi) (.rat (eSparseMult y (L y)))) = ratSize qi1 := by
        simp [primCost, evalPrim, valToRat, hqEq, valSize]
      have hszM : ratSize (eSparseMult y (L y)) ≤ 6 := by
        unfold eSparseMult; split_ifs <;> omega
      rw [hpcF, hpcS, hpcN, hpcM]; simp only [valSize, Bstep]; omega
    rcases runsIn_repeatW
      (fun i acc => acc = .pair (.word (natToWord i)) (.rat (eSparseMart (charPrefix L i))))
      (fun q => wordToNat q < wordToNat x) hcnt
      (by have h0 : natToWord 0 = [] := natToWord_wordToNat []; rw [h0]; simp [eSparseMart])
      (fun i acc hi hinv => hstep i acc (by simpa [zerosWord] using hi) hinv)
      with ⟨accE, trE, hrepE, haccE, htrE⟩
    have hlenW : (zerosWord (wordToNat x)).length = wordToNat x := List.length_replicate
    rw [hlenW, List.nil_append] at hrepE; rw [hlenW] at haccE; subst haccE
    have hsndE := runsIn_prim (op := .snd) hrepE
    simp only [evalPrim] at hsndE
    have hprogE : RunsIn L [.word x] progE (2 ^ (12 * n))
        (.rat (eSparseMart (charPrefix L (wordToNat x)))) trE := by
      refine runsIn_mono hsndE ?_
      have hszFin : ratSize (eSparseMart (charPrefix L (wordToNat x))) ≤ 8 * N + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := ratMaxLog_eSparseMart_le (charPrefix L (wordToNat x)); rw [charPrefix_length] at h; omega)
      have hpcS : primCost .snd (.pair (.word (natToWord (wordToNat x)))
          (.rat (eSparseMart (charPrefix L (wordToNat x))))) =
          ratSize (eSparseMart (charPrefix L (wordToNat x))) := rfl
      rw [hpcS]
      have h1024 : 1024 * (N * N) ≤ 2 ^ (12 * n) := by
        have h1 : 1024 ≤ 2 ^ (10 * n) := by
          have : 2 ^ 10 ≤ 2 ^ (10 * n) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        have h2 : 2 ^ (10 * n) * (N * N) = 2 ^ (12 * n) := by
          dsimp only [N]; rw [← pow_add, ← pow_add]; congr 1; ring
        calc 1024 * (N * N) ≤ 2 ^ (10 * n) * (N * N) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (12 * n) := h2
      have hNle : N ≤ N * N := Nat.le_mul_of_pos_left N (by omega)
      have h1N : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
      have hnN2 : n * N ≤ N * N := Nat.mul_le_mul_right N hnN
      have hmulW : wordToNat x * (Bstep + 1) ≤ N * (Bstep + 1) := Nat.mul_le_mul_right _ (by omega)
      have hBexp : N * (Bstep + 1) = 40 * (N * N) + 161 * N := by dsimp only [Bstep]; ring
      have hWexp : (x.length + 1) * (20 * 2 ^ (x.length + 1) + 60) = 20 * (n * N) + 60 * n := by
        change n * (20 * N + 60) = _; ring
      simp only [valSize, zerosWord, List.length_replicate, List.length_nil]
      omega
    rcases hprogE.eval with ⟨r, hr⟩
    exact ⟨trE, r, hr, htrE⟩
  · -- Succeeds on every `L ∈ IsPolySparse`
    rcases hL with ⟨c, k, hsp⟩
    rcases poly_eventually_le_two_pow (4 * c + 2) k with ⟨N₁, hN₁⟩
    set N := max N₁ 4
    have hshift : ∀ a K : ℕ, eSparseMart (charPrefix L (a + K)) =
        eSparseMart (charPrefix L a) *
          ∏ j ∈ Finset.range K, eSparseMult (natToWord (a + j)) (L (natToWord (a + j))) := by
      intro a K; induction K with
      | zero => simp
      | succ K ih =>
          rw [← Nat.add_assoc, charPrefix_succ, eSparseMart_append_singleton, charPrefix_length,
            Finset.prod_range_succ, ih, mul_assoc]
    have hlistProd : ∀ (a K : ℕ),
        (((List.range K).map (fun j => natToWord (a + j))).map
          (fun y => eSparseMult y (L y))).prod =
        ∏ j ∈ Finset.range K, eSparseMult (natToWord (a + j)) (L (natToWord (a + j))) := by
      intro a K; induction K with
      | zero => simp
      | succ K ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.map_append,
            List.map_singleton, List.prod_append, List.prod_singleton, Finset.prod_range_succ, ih]
    have hblock : ∀ m ≥ N,
        (2 : ℚ) ≤ ∏ j ∈ Finset.range (2 ^ m),
          eSparseMult (natToWord (2 ^ m - 1 + j)) (L (natToWord (2 ^ m - 1 + j))) := by
      intro m hm
      set ws := (List.range (2 ^ m)).map (fun j => natToWord (2 ^ m - 1 + j))
      have hlenW : ∀ w ∈ ws, w.length = m := by
        intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨j, hj, rfl⟩
        have hjm : j < 2 ^ m := List.mem_range.mp hj
        have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
        have h1 := (natToWord_length_ge_iff (2 ^ m - 1 + j) m).mpr (by omega)
        have h2 := (natToWord_length_le_iff (2 ^ m - 1 + j) m).mpr (by rw [pow_succ]; omega)
        omega
      have hnd : (ws.filter (fun y => L y)).Nodup := by
        have hp : ws.Pairwise (fun u v => wordToNat u < wordToNat v) :=
          List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {u v} huv => by
            simp [wordToNat_natToWord, huv])
        exact (hp.imp (fun {u v} h => fun (heq : u = v) => lt_irrefl _ (heq ▸ h))).filter _
      have hsub : ∀ w ∈ ws.filter (fun y => L y), w ∈ (wordsOfLen m).filter (fun y => L y) := by
        intro w hw; rw [List.mem_filter] at hw ⊢
        exact ⟨(mem_wordsOfLen_iff m w).mpr (hlenW w hw.1), hw.2⟩
      have hcnt := le_trans (List.Subperm.length_le (List.subperm_of_subset hnd hsub)) (hsp m)
      have hlen : 4 * (c * (m + 1) ^ k) + 2 ≤ ws.length := by
        have h1 := hN₁ m (le_trans (le_max_left _ _) hm)
        have hp1 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
        have hexp : (4 * c + 2) * (m + 1) ^ k = 4 * (c * (m + 1) ^ k) + 2 * (m + 1) ^ k := by ring
        simp only [ws, List.length_map, List.length_range]; omega
      have h2 := sparse_block_prod_ge_two L ws (c * (m + 1) ^ k) hcnt hlen
      have hmapEq : ws.map (fun y => if L y then (1 / 2 : ℚ) else 3 / 2) =
          ws.map (fun y => eSparseMult y (L y)) := by
        refine List.map_congr_left fun w hw => ?_
        have hwm : ¬ w.length < 4 := by have := hlenW w hw; omega
        simp [eSparseMult, hwm]
      rw [hmapEq, hlistProd] at h2; exact h2
    set c₀ := eSparseMart (charPrefix L (2 ^ N - 1))
    have hc₀ : 0 < c₀ := eSparseMart_pos _
    have hgrow : ∀ t : ℕ, c₀ * (2 : ℚ) ^ t ≤ eSparseMart (charPrefix L (2 ^ (N + t) - 1)) := by
      intro t; induction t with
      | zero => simp [c₀]
      | succ t ih =>
          have hidx : 2 ^ (N + (t + 1)) - 1 = (2 ^ (N + t) - 1) + 2 ^ (N + t) := by
            have h1 : 1 ≤ 2 ^ (N + t) := Nat.one_le_pow _ _ (by omega)
            rw [← Nat.add_assoc, pow_succ]; omega
          rw [hidx, hshift, pow_succ, ← mul_assoc]
          have hbl := hblock (N + t) (by omega)
          have hpos : (0 : ℚ) ≤ c₀ * (2 : ℚ) ^ t := by positivity
          nlinarith
    set q := B / c₀
    set t : ℕ := q.num.natAbs + 1
    have hqt : q ≤ (t : ℚ) := by
      have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
      have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
        have hInt : q.num ≤ (q.num.natAbs : ℤ) := Int.le_natAbs
        rw [← Int.cast_natCast]; exact_mod_cast hInt
      have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hq, div_le_iff₀ (by positivity)]
      have hle1 : (q.num.natAbs : ℚ) ≤ (t : ℚ) := by dsimp only [t]; push_cast; linarith
      have hle2 : (t : ℚ) ≤ (t : ℚ) * (q.den : ℚ) := le_mul_of_one_le_right (by positivity) hden1
      linarith
    have h2t : (t : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast nat_le_two_pow t
    have hB : B ≤ c₀ * (2 : ℚ) ^ t := by
      have hq2 : B / c₀ ≤ (2 : ℚ) ^ t := le_trans hqt h2t
      rw [div_le_iff₀ hc₀] at hq2; linarith
    exact ⟨2 ^ (N + t) - 1, le_trans hB (hgrow t)⟩


/-! ## Section 3: `BPP`, Pure-`ℚ` Majority Amplification, and Oracle-Derandomization Core -/

/-- A concrete bit-cost-clocked randomized polynomial-time (`BPP`) decider for `L` with
polynomial random-tape length `cRand * (|x| + 2) ^ kRand` and two-sided error `≤ 1 / 3`. -/
structure BPPProg (L : Lang) where
  prog : WordProg
  isOF : prog.isOracleFree = true
  cTime : ℕ
  kTime : ℕ
  cRand : ℕ
  kRand : ℕ
  hcRand : 1 ≤ cRand
  out : Word → Word → Bool
  eval_spec : ∀ (x r : Word), r.length = cRand * (x.length + 2) ^ kRand →
    ∃ rem, evalProg emptyOracle (cTime * (x.length + 1) ^ kTime) [.pair (.word x) (.word r)] prog =
      some (boolVal (out x r), [], rem)
  err_bound : ∀ x : Word,
    3 * ((wordsOfLen (cRand * (x.length + 2) ^ kRand)).filter
      (fun r => decide (out x r ≠ L x))).length ≤
      2 ^ (cRand * (x.length + 2) ^ kRand)

/-- Random-tape length of a `BPPProg` on inputs of length `n`. -/
def BPPProg.rLen {L : Lang} (M : BPPProg L) (n : ℕ) : ℕ :=
  M.cRand * (n + 2) ^ M.kRand

/-- **Bounded-Error Probabilistic Polynomial Time (`InBPP`):**
A language `L` belongs to `BPP` iff it has a concrete `BPPProg L`. -/
def InBPP (L : Lang) : Prop := Nonempty (BPPProg L)

/-- Every deterministic polynomial-time language belongs to `BPP` (`P ⊆ BPP`). -/
theorem inP_subset_inBPP {L : Lang} (hL : InP L) : InBPP L := by
  rcases hL with ⟨p, c, k, hof, hp⟩
  refine ⟨⟨.call (.prim .fst (.var 0)) p, by simp [WordProg.isOracleFree, hof],
    c + 12, k + 1, 1, 0, le_refl 1, fun x _ => L x, fun x r hr => ?_, fun x => ?_⟩⟩
  · rcases hp x with ⟨rem, hrem⟩
    have hrunP := runsIn_of_eval hrem
    have hfst := runsIn_prim (op := .fst)
      (runsIn_var_eq (A := emptyOracle) (env := [.pair (.word x) (.word r)]) (i := 0)
        (v := .pair (.word x) (.word r)) rfl)
    simp only [evalPrim] at hfst
    have hcall := runsIn_call hfst hrunP
    simp only [List.append_nil] at hcall
    have hpc : primCost .fst (.pair (.word x) (.word r)) = x.length + 1 := rfl
    refine (runsIn_mono hcall ?_).eval
    set n := x.length + 1
    have hnk : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnL : n ≤ n ^ (k + 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (by omega : 1 ≤ k + 1)
    have hexp : (c + 12) * n ^ (k + 1) = c * n ^ (k + 1) + 12 * n ^ (k + 1) := by ring
    have hc : c * n ^ k ≤ c * n ^ (k + 1) := Nat.mul_le_mul_left c hnk
    rw [hpc]; omega
  · simp

/-- A concrete `LogBPP` decider using `cLog * (Nat.log 2 (|x| + 1) + 1)` random bits and error `≤ 1 / 3`. -/
structure LogBPPProg (L : Lang) where
  prog : WordProg
  isOF : prog.isOracleFree = true
  cTime : ℕ
  kTime : ℕ
  cLog : ℕ
  hcLog : 1 ≤ cLog
  out : Word → Word → Bool
  eval_spec : ∀ (x r : Word), r.length = cLog * (Nat.log 2 (x.length + 1) + 1) →
    ∃ rem, evalProg emptyOracle (cTime * (x.length + 1) ^ kTime) [.pair (.word x) (.word r)] prog =
      some (boolVal (out x r), [], rem)
  err_bound : ∀ x : Word,
    3 * ((wordsOfLen (cLog * (Nat.log 2 (x.length + 1) + 1))).filter
      (fun r => decide (out x r ≠ L x))).length ≤
      2 ^ (cLog * (Nat.log 2 (x.length + 1) + 1))

/-- Random-tape length of a `LogBPPProg` on inputs of length `n`. -/
def LogBPPProg.rLen {L : Lang} (M : LogBPPProg L) (n : ℕ) : ℕ :=
  M.cLog * (Nat.log 2 (n + 1) + 1)

/-- Logarithmic-randomness `BPP` (`InLogBPP`). -/
def InLogBPP (L : Lang) : Prop := Nonempty (LogBPPProg L)

/-- All `T`-tuples of elements drawn from `ws` (Cartesian power `ws^T` as a `List`). -/
def wordTuples (ws : List Word) : ℕ → List (List Word)
  | 0 => [[]]
  | t + 1 => ws.flatMap (fun r => (wordTuples ws t).map (r :: ·))

/-- Cardinality of `wordTuples ws T` is `ws.length ^ T`. -/
@[simp] theorem wordTuples_length (ws : List Word) : ∀ T, (wordTuples ws T).length = ws.length ^ T
  | 0 => rfl
  | t + 1 => by
      simp only [wordTuples, List.length_flatMap, List.length_map, wordTuples_length ws t,
        List.map_const', List.sum_replicate, smul_eq_mul, pow_succ']

/-- Product-of-sums identity over `wordTuples ws T` in `ℚ`. -/
theorem sum_prod_wordTuples (ws : List Word) (f : Word → ℚ) : ∀ T,
    ((wordTuples ws T).map (fun rs => (rs.map f).prod)).sum = (ws.map f).sum ^ T
  | 0 => by simp [wordTuples]
  | t + 1 => by
      have hflat : ∀ (xs : List Word),
          ((xs.flatMap (fun r => (wordTuples ws t).map (r :: ·))).map
            (fun rs => (rs.map f).prod)).sum =
          (xs.map f).sum * ((wordTuples ws t).map (fun rs => (rs.map f).prod)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons a as ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ih, add_mul]
            congr 1
            have hmul : ∀ (ls : List (List Word)),
                ((ls.map (a :: ·)).map (fun rs => (rs.map f).prod)).sum =
                f a * (ls.map (fun rs => (rs.map f).prod)).sum := by
              intro ls; induction ls with
              | nil => simp
              | cons l ls ihL =>
                  simp only [List.map_cons, List.prod_cons, List.sum_cons, ihL, mul_add]
            exact hmul (wordTuples ws t)
      rw [wordTuples, hflat, sum_prod_wordTuples ws f t, pow_succ']

/-- **Pure-`ℚ` Majority-Vote Error Amplification (`majority_error_le_pow_eight_ninths`):**
Repeating a test with error rate `≤ 1 / 3` independently `2 * t` times reduces the fraction of
tuples where at least `t` trials err to at most `(8 / 9) ^ t`. -/
theorem majority_error_le_pow_eight_ninths (ws : List Word) (bad : Word → Bool) (t : ℕ)
    (herr : 3 * (ws.filter bad).length ≤ ws.length) :
    (((wordTuples ws (2 * t)).filter (fun rs => decide (t ≤ (rs.filter bad).length))).length : ℚ) ≤
      (8 / 9 : ℚ) ^ t * (ws.length : ℚ) ^ (2 * t) := by
  let w : Word → ℚ := fun r => if bad r then 2 else 1
  have hsumW : (ws.map w).sum ≤ (4 / 3 : ℚ) * (ws.length : ℚ) := by
    have hEq : ∀ xs : List Word, (xs.map w).sum = (xs.length : ℚ) + ((xs.filter bad).length : ℚ) := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, ih]
          dsimp only [w]
          cases bad a <;> simp <;> ring
    rw [hEq ws]
    have herrQ : (3 : ℚ) * ((ws.filter bad).length : ℚ) ≤ (ws.length : ℚ) := by exact_mod_cast herr
    linarith
  have hmarkov : ∀ (ls : List (List Word)),
      (2 : ℚ) ^ t * ((ls.filter (fun rs => decide (t ≤ (rs.filter bad).length))).length : ℚ) ≤
        (ls.map (fun rs => (rs.map w).prod)).sum := by
    have hprod_ge : ∀ rs : List Word, (2 : ℚ) ^ (rs.filter bad).length = (rs.map w).prod := by
      intro rs; induction rs with
      | nil => simp
      | cons a as ih =>
          simp only [List.filter_cons, List.map_cons, List.prod_cons]
          rw [← ih]
          cases ha : bad a
          · simp [w, ha]
          · simp [w, ha, pow_succ']
    intro ls; induction ls with
    | nil => simp
    | cons rs rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hpos : (0 : ℚ) ≤ (rs.map w).prod := by rw [← hprod_ge]; positivity
        by_cases hbad : t ≤ (rs.filter bad).length
        · simp only [decide_eq_true hbad, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hpow : (2 : ℚ) ^ t ≤ (rs.map w).prod := by
            rw [← hprod_ge]; exact pow_le_pow_right₀ (by norm_num) hbad
          linarith
        · simp only [decide_eq_false hbad, Bool.false_eq_true, ↓reduceIte]
          linarith
  have h1 := hmarkov (wordTuples ws (2 * t))
  rw [sum_prod_wordTuples ws w (2 * t)] at h1
  have h2 : (ws.map w).sum ^ (2 * t) ≤ ((4 / 3 : ℚ) * (ws.length : ℚ)) ^ (2 * t) := by
    have hnn : (0 : ℚ) ≤ (ws.map w).sum := by
      refine List.sum_nonneg fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      dsimp only [w]; split_ifs <;> norm_num
    exact pow_le_pow_left₀ hnn hsumW (2 * t)
  have h3 : ((4 / 3 : ℚ) * (ws.length : ℚ)) ^ (2 * t) =
      (2 : ℚ) ^ t * ((8 / 9 : ℚ) ^ t * (ws.length : ℚ) ^ (2 * t)) := by
    rw [mul_pow, pow_mul (4 / 3 : ℚ) 2 t, ← mul_assoc, ← mul_pow]
    norm_num
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
  nlinarith

/-- **Exponential Majority Amplification (`bpp_amplify_error_pow_two`):**
Taking `12 * s` independent trials (`t = 6 * s`) amplifies error `≤ 1 / 3` to at most `(1 / 2) ^ s`. -/
theorem bpp_amplify_error_pow_two (ws : List Word) (bad : Word → Bool) (s : ℕ)
    (herr : 3 * (ws.filter bad).length ≤ ws.length) :
    (((wordTuples ws (12 * s)).filter (fun rs => decide (6 * s ≤ (rs.filter bad).length))).length : ℚ) ≤
      (1 / 2 : ℚ) ^ s * (ws.length : ℚ) ^ (12 * s) := by
  have h1 := majority_error_le_pow_eight_ninths ws bad (6 * s) herr
  have h12 : 2 * (6 * s) = 12 * s := by omega
  rw [h12] at h1
  have h89 : (8 / 9 : ℚ) ^ (6 * s) ≤ (1 / 2 : ℚ) ^ s := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num : (8 / 9 : ℚ) ^ 6 ≤ 1 / 2) s
  have hnn : (0 : ℚ) ≤ (ws.length : ℚ) ^ (12 * s) := by positivity
  nlinarith

/-- **Unconditional Sharpness Barrier for `P`-Measure and `BPP` (`hasPMeasureZero_badOracles_implies_inP`):**
If the set of oracles `A` failing to put `L` in `P^A` has `P`-measure zero, then `L` is ALREADY
in deterministic polynomial time `P` (via `not_hasPMeasureZero_inP` and `P^P = P`). -/
theorem hasPMeasureZero_badOracles_implies_inP (L : Lang)
    (h : HasPMeasureZero {A : Oracle | ¬ InPA A L}) : InP L := by
  by_contra hnot
  have hsub : {A : Lang | InP A} ⊆ {A : Oracle | ¬ InPA A L} := fun A hA hLA => hnot (inPA_trans_inP hA hLA)
  exact not_hasPMeasureZero_inP (hasPMeasureZero_mono hsub h)

/-- Exact characterization: `{A | ¬ InPA A L}` has `P`-measure zero iff `L ∈ P`. -/
theorem hasPMeasureZero_badOracles_iff_inP (L : Lang) :
    HasPMeasureZero {A : Oracle | ¬ InPA A L} ↔ InP L := by
  constructor
  · exact hasPMeasureZero_badOracles_implies_inP L
  · intro hL
    have hempty : {A : Oracle | ¬ InPA A L} = ∅ := by
      ext A; simp [inP_subset_inPA hL A]
    rw [hempty]; exact hasPMeasureZero_empty

/-- Self-delimiting oracle address used for `BPP` oracle derandomization and product martingales. -/
def bppAddr (e pad : ℕ) (x : Word) (τ j : ℕ) : Word :=
  zerosWord pad ++ [true] ++ zerosWord e ++ [true] ++ zerosWord τ ++ [true] ++ zerosWord j ++ [true] ++ x

/-- Exact length of `bppAddr e pad x τ j`. -/
@[simp] theorem bppAddr_length (e pad : ℕ) (x : Word) (τ j : ℕ) :
    (bppAddr e pad x τ j).length = pad + e + τ + j + x.length + 4 := by
  simp only [bppAddr, zerosWord, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Helper: prefix `zerosWord a ++ [true]` uniquely determines `a` and the suffix. -/
theorem zerosWord_true_append_inj : ∀ {a b : ℕ} {u v : Word},
    zerosWord a ++ [true] ++ u = zerosWord b ++ [true] ++ v → a = b ∧ u = v
  | 0, 0, u, v, h => by simpa [zerosWord] using h
  | 0, b + 1, _, _, h => by simp [zerosWord, List.replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [zerosWord, List.replicate_succ] at h
  | a + 1, b + 1, u, v, h => by
      simp only [zerosWord, List.replicate_succ, List.cons_append, List.cons.injEq] at h
      rcases zerosWord_true_append_inj h.2 with ⟨hab, huv⟩
      exact ⟨by omega, huv⟩

/-- `bppAddr` is injective in all five coordinates `(pad, e, τ, j, x)`. -/
theorem bppAddr_injective {e₁ e₂ pad₁ pad₂ τ₁ τ₂ j₁ j₂ : ℕ} {x₁ x₂ : Word}
    (h : bppAddr e₁ pad₁ x₁ τ₁ j₁ = bppAddr e₂ pad₂ x₂ τ₂ j₂) :
    pad₁ = pad₂ ∧ e₁ = e₂ ∧ τ₁ = τ₂ ∧ j₁ = j₂ ∧ x₁ = x₂ := by
  simp only [bppAddr, List.append_assoc] at h
  have h1 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h)
  have h2 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h1.2)
  have h3 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h2.2)
  have h4 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h3.2)
  exact ⟨h1.1, h2.1, h3.1, h4.1, h4.2⟩

/-- `bppAddr` is strictly increasing in the bit index `j`. -/
theorem bppAddr_lt_of_lt (e pad : ℕ) (x : Word) (τ : ℕ) {j₁ j₂ : ℕ} (h : j₁ < j₂) :
    wordToNat (bppAddr e pad x τ j₁) < wordToNat (bppAddr e pad x τ j₂) :=
  wordToNat_length_lt (by simp only [bppAddr_length]; omega)

/-- Number of amplified trials per input length `n` (`12 * (3 * n + 4)`). -/
def bppNumTrials (n : ℕ) : ℕ := 12 * (3 * n + 4)

/-- Random string of length `m₀` read from oracle `A` for trial `τ` of input `x`. -/
def oracleRandWord (A : Oracle) (e pad : ℕ) (x : Word) (τ m₀ : ℕ) : Word :=
  (List.range m₀).map (fun j => A (bppAddr e pad x τ j))

/-- `oracleRandWord` always has exact length `m₀`. -/
@[simp] theorem oracleRandWord_length (A : Oracle) (e pad : ℕ) (x : Word) (τ m₀ : ℕ) :
    (oracleRandWord A e pad x τ m₀).length = m₀ := by
  simp [oracleRandWord]

/-- Signed majority-vote score (`+1` for `true`, `-1` for `false`) across `bppNumTrials |x|` trials. -/
def bppDerandScore (out : Word → Word → Bool) (A : Oracle) (e pad : ℕ) (x : Word) (m₀ : ℕ) : ℤ :=
  ((List.range (bppNumTrials x.length)).map
    (fun τ => if out x (oracleRandWord A e pad x τ m₀) then (1 : ℤ) else -1)).sum

/-- Oracle-derandomized language deciding `x` by majority vote over `bppNumTrials |x|` trials. -/
def bppDerandLang (out : Word → Word → Bool) (rLen pad : ℕ → ℕ) (e : ℕ) (A : Oracle) (x : Word) : Bool :=
  decide ((0 : ℤ) ≤ bppDerandScore out A e (pad x.length) x (rLen x.length))

/-- If the majority-vote derandomization disagrees with `b`, at least half of the trials err. -/
theorem bppDerandLang_ne_imp_half_bad (out : Word → Word → Bool) (rLen pad : ℕ → ℕ)
    (e : ℕ) (A : Oracle) (x : Word) (b : Bool)
    (hne : bppDerandLang out rLen pad e A x ≠ b) :
    6 * (3 * x.length + 4) ≤
      ((List.range (bppNumTrials x.length)).filter
        (fun τ => decide (out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) ≠ b))).length := by
  let pred : ℕ → Bool := fun τ => out x (oracleRandWord A e (pad x.length) x τ (rLen x.length))
  have hsum : ∀ (ls : List ℕ),
      (ls.map (fun τ => if pred τ then (1 : ℤ) else -1)).sum =
        2 * ((ls.filter pred).length : ℤ) - (ls.length : ℤ) := by
    intro ls; induction ls with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, ih]
        cases pred a <;> simp <;> ring
  have hpart : ∀ (ls : List ℕ),
      (ls.filter pred).length + (ls.filter (fun τ => !pred τ)).length = ls.length := by
    intro ls; induction ls with
    | nil => simp
    | cons a as ih => simp only [List.filter_cons, List.length_cons]; cases pred a <;> simp <;> omega
  have hS : bppDerandScore out A e (pad x.length) x (rLen x.length) =
      2 * (((List.range (bppNumTrials x.length)).filter pred).length : ℤ) -
        ((bppNumTrials x.length : ℕ) : ℤ) := by
    simpa [bppDerandScore, pred] using hsum (List.range (bppNumTrials x.length))
  have hP := hpart (List.range (bppNumTrials x.length))
  simp only [List.length_range] at hP
  cases b
  · have hge : (0 : ℤ) ≤ bppDerandScore out A e (pad x.length) x (rLen x.length) := by
      have : bppDerandLang out rLen pad e A x = true := by
        cases h : bppDerandLang out rLen pad e A x <;> simp_all
      simpa [bppDerandLang] using this
    rw [hS] at hge
    have hfilt : (List.range (bppNumTrials x.length)).filter
        (fun τ => decide (out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) ≠ false)) =
        (List.range (bppNumTrials x.length)).filter pred := by
      refine List.filter_congr fun τ _ => ?_
      dsimp only [pred]; cases out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) <;> rfl
    rw [hfilt]; simp only [bppNumTrials] at hge ⊢; omega
  · have hlt : ¬ (0 : ℤ) ≤ bppDerandScore out A e (pad x.length) x (rLen x.length) := by
      have : bppDerandLang out rLen pad e A x = false := by
        cases h : bppDerandLang out rLen pad e A x <;> simp_all
      simpa [bppDerandLang] using this
    rw [hS] at hlt
    have hfilt : (List.range (bppNumTrials x.length)).filter
        (fun τ => decide (out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) ≠ true)) =
        (List.range (bppNumTrials x.length)).filter (fun τ => !pred τ) := by
      refine List.filter_congr fun τ _ => ?_
      dsimp only [pred]; cases out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) <;> rfl
    rw [hfilt]; simp only [bppNumTrials] at hlt hP ⊢; omega

/-- Helper: integer rational bit-size bound `ratMaxLog (z : ℚ) ≤ z.natAbs + 2`. -/
theorem ratMaxLog_int_cast_le (z : ℤ) : ratMaxLog (z : ℚ) ≤ z.natAbs + 2 := by
  unfold ratMaxLog
  have hnum : ((z : ℚ).num.natAbs) = z.natAbs := by simp
  have hden : (z : ℚ).den = 1 := by simp
  rw [hnum, hden]
  have hlog1 : Nat.log 2 (z.natAbs + 1) ≤ z.natAbs := by
    by_cases hz : z.natAbs = 0
    · simp [hz]
    · have := Nat.log_lt_self 2 (by omega : z.natAbs + 1 ≠ 0); omega
  have hlog2 : Nat.log 2 (1 + 1) = 1 := by decide
  omega

/-- Majority output of `out x ·` over all random tapes of length `m₀`. -/
def bppMajBit (out : Word → Word → Bool) (m₀ : ℕ) (x : Word) : Bool :=
  decide (2 ^ m₀ ≤ 2 * ((wordsOfLen m₀).filter (fun r => out x r)).length)

/-- Number of random tapes of length `m₀` disagreeing with `bppMajBit out m₀ x`. -/
def bppCntBadAll (out : Word → Word → Bool) (m₀ : ℕ) (x : Word) : ℕ :=
  let cntTrue := ((wordsOfLen m₀).filter (fun r => out x r)).length
  if bppMajBit out m₀ x then 2 ^ m₀ - cntTrue else cntTrue

/-- If `out x ·` agrees with `b` on at least `2/3` of `wordsOfLen m₀`, then `bppMajBit = b`
and `3 * bppCntBadAll ≤ 2 ^ m₀`. -/
theorem bppMajBit_eq_of_err_bound (out : Word → Word → Bool) (m₀ : ℕ) (x : Word) (b : Bool)
    (herr : 3 * ((wordsOfLen m₀).filter (fun r => decide (out x r ≠ b))).length ≤ 2 ^ m₀) :
    bppMajBit out m₀ x = b ∧ 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀ := by
  have hpart : ((wordsOfLen m₀).filter (fun r => out x r)).length +
      ((wordsOfLen m₀).filter (fun r => !out x r)).length = 2 ^ m₀ := by
    have h : ∀ ls : List Word, (ls.filter (fun r => out x r)).length +
        (ls.filter (fun r => !out x r)).length = ls.length := by
      intro ls; induction ls with
      | nil => simp
      | cons a as ih => simp only [List.filter_cons, List.length_cons]; cases out x a <;> simp <;> omega
    simpa [wordsOfLen_length] using h (wordsOfLen m₀)
  have hpos : 1 ≤ 2 ^ m₀ := Nat.one_le_pow _ _ (by omega)
  cases b
  · have hf : ((wordsOfLen m₀).filter (fun r => decide (out x r ≠ false))).length =
        ((wordsOfLen m₀).filter (fun r => out x r)).length := by
      congr 1; exact List.filter_congr fun r _ => by cases out x r <;> rfl
    rw [hf] at herr
    have hm : bppMajBit out m₀ x = false := by simp [bppMajBit]; omega
    exact ⟨hm, by simp [bppCntBadAll, hm]; omega⟩
  · have hf : ((wordsOfLen m₀).filter (fun r => decide (out x r ≠ true))).length =
        ((wordsOfLen m₀).filter (fun r => !out x r)).length := by
      congr 1; exact List.filter_congr fun r _ => by cases out x r <;> rfl
    rw [hf] at herr
    have hm : bppMajBit out m₀ x = true := by simp [bppMajBit]; omega
    exact ⟨hm, by simp [bppCntBadAll, hm]; omega⟩

/-- Number of bits of trial `(e, pad, x, τ)` strictly preceding prefix length `N`. -/
def bppTrialPrefixLen (e pad m₀ : ℕ) (x : Word) (τ N : ℕ) : ℕ :=
  ((List.range m₀).filter (fun j => decide (wordToNat (bppAddr e pad x τ j) < N))).length

/-- Exact single-trial conditional-expectation martingale for trial `(e, pad, x, τ)`:
abstains (`1`) whenever `3 * bppCntBadAll > 2 ^ m₀`, and otherwise equals
`1 + (3 / 4) * (q(u) - p_x)` where `u` is the prefix of trial `τ`'s oracle bits revealed in `w`. -/
def bppTrialMart (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) (τ : ℕ) (w : List Bool) : ℚ :=
  let cntBadAll := bppCntBadAll out m₀ x
  if 3 * cntBadAll ≤ 2 ^ m₀ then
    let k := bppTrialPrefixLen e pad m₀ x τ w.length
    let u := (List.range k).map (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false)
    let cntU := ((wordsOfLen (m₀ - k)).filter (fun v => out x (u ++ v))).length
    let cntBadU := if bppMajBit out m₀ x then 2 ^ (m₀ - k) - cntU else cntU
    1 + (3 / 4 : ℚ) * ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ) - (cntBadAll : ℚ) / (2 ^ m₀ : ℚ))
  else 1

/-- Helper: `bppTrialPrefixLen` is bounded by `m₀`, and when `j < bppTrialPrefixLen`,
`wordToNat (bppAddr e pad x τ j) < N`. -/
theorem bppTrialPrefixLen_props (e pad m₀ : ℕ) (x : Word) (τ N : ℕ) :
    bppTrialPrefixLen e pad m₀ x τ N ≤ m₀ ∧
    ∀ j < m₀, j < bppTrialPrefixLen e pad m₀ x τ N ↔ wordToNat (bppAddr e pad x τ j) < N := by
  have hmono : ∀ a b, a < b → wordToNat (bppAddr e pad x τ a) < wordToNat (bppAddr e pad x τ b) :=
    fun _ _ h => bppAddr_lt_of_lt e pad x τ h
  have hfilt : ∀ m, (List.range m).filter (fun j => decide (wordToNat (bppAddr e pad x τ j) < N)) =
      List.range ((List.range m).filter (fun j => decide (wordToNat (bppAddr e pad x τ j) < N))).length := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        by_cases hm : wordToNat (bppAddr e pad x τ m) < N
        · have hall : (List.range m).filter (fun j => decide (wordToNat (bppAddr e pad x τ j) < N)) = List.range m := by
            rw [List.filter_eq_self]
            intro j hj; exact decide_eq_true (lt_trans (hmono j m (List.mem_range.mp hj)) hm)
          rw [decide_eq_true hm]; simp only [↓reduceIte, hall, List.length_append, List.length_range,
            List.length_singleton, List.range_succ]
        · rw [decide_eq_false hm]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact ih
  refine ⟨by simpa [bppTrialPrefixLen] using List.length_filter_le _ (List.range m₀), fun j hj => ?_⟩
  have hmem : j ∈ (List.range m₀).filter (fun j => decide (wordToNat (bppAddr e pad x τ j) < N)) ↔
      j ∈ List.range (bppTrialPrefixLen e pad m₀ x τ N) := by
    rw [bppTrialPrefixLen, ← hfilt m₀]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hj, true_and] at hmem
  exact hmem.symm

/-- `bppTrialMart` is always at least `3 / 4` (hence strictly positive and non-negative). -/
theorem bppTrialMart_ge_three_fourths (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) :
    (3 / 4 : ℚ) ≤ bppTrialMart out e pad m₀ x τ w := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · simp only [bppTrialMart, hguard, ↓reduceIte]
    have hp : (bppCntBadAll out m₀ x : ℚ) / (2 ^ m₀ : ℚ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3 : ℚ) * (bppCntBadAll out m₀ x : ℚ) ≤ (2 ^ m₀ : ℚ) := by exact_mod_cast hguard
      linarith
    have hq : (0 : ℚ) ≤ ((if bppMajBit out m₀ x = true then
        2 ^ (m₀ - bppTrialPrefixLen e pad m₀ x τ w.length) -
          (List.filter (fun v => out x (List.map (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false)
            (List.range (bppTrialPrefixLen e pad m₀ x τ w.length)) ++ v))
            (wordsOfLen (m₀ - bppTrialPrefixLen e pad m₀ x τ w.length))).length
      else (List.filter (fun v => out x (List.map (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false)
            (List.range (bppTrialPrefixLen e pad m₀ x τ w.length)) ++ v))
            (wordsOfLen (m₀ - bppTrialPrefixLen e pad m₀ x τ w.length))).length : ℕ) : ℚ) /
        (2 ^ (m₀ - bppTrialPrefixLen e pad m₀ x τ w.length) : ℚ) := by positivity
    linarith
  · simp only [bppTrialMart, hguard, ↓reduceIte]; norm_num

/-- Before its first bit `bppAddr e pad x τ 0`, `bppTrialMart` equals `1`. -/
theorem bppTrialMart_eq_one_of_le (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) (hle : w.length ≤ wordToNat (bppAddr e pad x τ 0)) :
    bppTrialMart out e pad m₀ x τ w = 1 := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · simp only [bppTrialMart, hguard, ↓reduceIte]
    have hk0 : bppTrialPrefixLen e pad m₀ x τ w.length = 0 := by
      unfold bppTrialPrefixLen
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro j _
      simp only [decide_eq_true_eq, not_lt]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hle
      · exact le_trans hle (Nat.le_of_lt (bppAddr_lt_of_lt e pad x τ hj))
    simp only [hk0, Nat.sub_zero, List.range_zero, List.map_nil, List.nil_append, bppCntBadAll]
    ring
  · simp only [bppTrialMart, hguard, ↓reduceIte]

/-- On any step whose address is not one of `bppAddr e pad x τ j` (`j < m₀`), `bppTrialMart` is unchanged. -/
theorem bppTrialMart_eq_of_not_hit (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) (b : Bool)
    (hnh : ∀ j < m₀, wordToNat (bppAddr e pad x τ j) ≠ w.length) :
    bppTrialMart out e pad m₀ x τ (w ++ [b]) = bppTrialMart out e pad m₀ x τ w := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · simp only [bppTrialMart, hguard, ↓reduceIte]
    have hkEq : bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length =
        bppTrialPrefixLen e pad m₀ x τ w.length := by
      unfold bppTrialPrefixLen
      congr 1; refine List.filter_congr fun j hj => ?_
      have hj' := List.mem_range.mp hj
      have hne := hnh j hj'
      simp only [List.length_append, List.length_singleton, decide_eq_decide]
      omega
    have huEq : (List.range (bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length)).map
          (fun j => (w ++ [b]).getD (wordToNat (bppAddr e pad x τ j)) false) =
        (List.range (bppTrialPrefixLen e pad m₀ x τ w.length)).map
          (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false) := by
      rw [hkEq]; refine List.map_congr_left fun j hj => ?_
      have hlt : j < bppTrialPrefixLen e pad m₀ x τ w.length := List.mem_range.mp hj
      have hjm : j < m₀ := lt_of_lt_of_le hlt (bppTrialPrefixLen_props e pad m₀ x τ w.length).1
      have hwlt := ((bppTrialPrefixLen_props e pad m₀ x τ w.length).2 j hjm).mp hlt
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hwlt]
    rw [huEq, hkEq]
  · simp only [bppTrialMart, hguard, ↓reduceIte]

/-- Every `bppTrialMart` is an exact rational martingale. -/
theorem isMartingale_bppTrialMart (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) (τ : ℕ) :
    IsMartingale (bppTrialMart out e pad m₀ x τ) := by
  refine ⟨fun w => le_trans (by norm_num) (bppTrialMart_ge_three_fourths out e pad m₀ x τ w), fun w => ?_⟩
  by_cases hhit : ∃ j < m₀, wordToNat (bppAddr e pad x τ j) = w.length
  · rcases hhit with ⟨j₀, hj₀, haddr⟩
    by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
    · simp only [bppTrialMart, hguard, ↓reduceIte]
      have hkW : bppTrialPrefixLen e pad m₀ x τ w.length = j₀ := by
        have hprops := bppTrialPrefixLen_props e pad m₀ x τ w.length
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := (hprops.2 (bppTrialPrefixLen e pad m₀ x τ w.length) (lt_trans hlt hj₀)).not.mp (lt_irrefl _)
          exact h1 (lt_of_lt_of_eq (bppAddr_lt_of_lt e pad x τ hlt) haddr)
        · have h1 := (hprops.2 j₀ hj₀).mp hgt
          omega
      have hkS : ∀ b : Bool, bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length = j₀ + 1 := by
        intro b
        have hprops := bppTrialPrefixLen_props e pad m₀ x τ (w ++ [b]).length
        have hlen1 : (w ++ [b]).length = w.length + 1 := by simp
        have hge : j₀ + 1 ≤ bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length := by
          have := (hprops.2 j₀ hj₀).mpr (by omega); omega
        have hle : bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length ≤ j₀ + 1 := by
          by_contra hgt; push Not at hgt
          have hj1 : j₀ + 1 < m₀ := lt_of_lt_of_le hgt hprops.1
          have h1 := (hprops.2 (j₀ + 1) hj1).mp hgt
          have h2 := bppAddr_lt_of_lt e pad x τ (show j₀ < j₀ + 1 by omega)
          omega
        omega
      set u := (List.range j₀).map (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false)
      have huS : ∀ b : Bool, (List.range (j₀ + 1)).map
            (fun j => (w ++ [b]).getD (wordToNat (bppAddr e pad x τ j)) false) = u ++ [b] := by
        intro b
        rw [List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · refine List.map_congr_left fun j hj => ?_
          have hwlt : wordToNat (bppAddr e pad x τ j) < w.length :=
            lt_of_lt_of_eq (bppAddr_lt_of_lt e pad x τ (List.mem_range.mp hj)) haddr
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hwlt]
        · simp [haddr, List.getD_eq_getElem?_getD]
      set r := m₀ - (j₀ + 1)
      have hsub : m₀ - j₀ = r + 1 := by omega
      have hsplit : ((wordsOfLen (r + 1)).filter (fun v => out x (u ++ v))).length =
          ((wordsOfLen r).filter (fun v => out x ((u ++ [false]) ++ v))).length +
          ((wordsOfLen r).filter (fun v => out x ((u ++ [true]) ++ v))).length := by
        simp only [wordsOfLen, List.filter_append, List.length_append, List.filter_map,
          List.length_map, Function.comp_def, List.append_assoc, List.singleton_append]
      have hcntLe : ∀ (u' : Word), ((wordsOfLen r).filter (fun v => out x (u' ++ v))).length ≤ 2 ^ r := fun u' =>
        le_trans (List.length_filter_le _ _) (by simp)
      have hleF := hcntLe (u ++ [false])
      have hleT := hcntLe (u ++ [true])
      rw [hkW, hkS false, hkS true, huS false, huS true, hsub]
      have huDef : (List.range j₀).map (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false) = u := rfl
      have hrDef : m₀ - (j₀ + 1) = r := rfl
      rw [huDef, hrDef]
      cases bppMajBit out m₀ x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hsplit, Nat.cast_add, pow_succ]
        field_simp; ring
      · simp only [↓reduceIte]
        have hsubEq : (2 ^ (r + 1) - ((wordsOfLen (r + 1)).filter (fun v => out x (u ++ v))).length : ℕ) =
            (2 ^ r - ((wordsOfLen r).filter (fun v => out x ((u ++ [false]) ++ v))).length) +
            (2 ^ r - ((wordsOfLen r).filter (fun v => out x ((u ++ [true]) ++ v))).length) := by
          rw [hsplit, pow_succ]; omega
        rw [hsubEq, Nat.cast_add, pow_succ]; field_simp; ring
    · simp only [bppTrialMart, hguard, ↓reduceIte]; ring
  · push Not at hhit
    rw [bppTrialMart_eq_of_not_hit out e pad m₀ x τ w false hhit,
      bppTrialMart_eq_of_not_hit out e pad m₀ x τ w true hhit]; ring

/-- Once all `m₀` bits of trial `τ` are revealed (`wordToNat (bppAddr e pad x τ m₀) ≤ N`) and the
trial errs against `bppMajBit`, `bppTrialMart` reaches at least `3 / 2`. -/
theorem bppTrialMart_full_bad_ge (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (A : Oracle) (N : ℕ)
    (hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀)
    (hrev : ∀ j < m₀, wordToNat (bppAddr e pad x τ j) < N)
    (herr : out x (oracleRandWord A e pad x τ m₀) ≠ bppMajBit out m₀ x) :
    (3 / 2 : ℚ) ≤ bppTrialMart out e pad m₀ x τ (charPrefix A N) := by
  simp only [bppTrialMart, hguard, ↓reduceIte]
  have hkFull : bppTrialPrefixLen e pad m₀ x τ (charPrefix A N).length = m₀ := by
    rw [charPrefix_length]; unfold bppTrialPrefixLen
    have hself : (List.range m₀).filter (fun j => decide (wordToNat (bppAddr e pad x τ j) < N)) = List.range m₀ :=
      List.filter_eq_self.mpr fun j hj => decide_eq_true (hrev j (List.mem_range.mp hj))
    rw [hself, List.length_range]
  have huFull : (List.range m₀).map
        (fun j => (charPrefix A N).getD (wordToNat (bppAddr e pad x τ j)) false) =
      oracleRandWord A e pad x τ m₀ := by
    unfold oracleRandWord
    refine List.map_congr_left fun j hj => ?_
    have hlt := hrev j (List.mem_range.mp hj)
    simp [charPrefix, List.getD_eq_getElem?_getD, hlt, natToWord_wordToNat]
  rw [hkFull, huFull]
  simp only [Nat.sub_self, wordsOfLen, List.filter_cons, List.filter_nil, List.append_nil, pow_zero]
  have hbad1 : (if bppMajBit out m₀ x = true then
      1 - (if out x (oracleRandWord A e pad x τ m₀) = true then ([[]] : List Word) else []).length
    else (if out x (oracleRandWord A e pad x τ m₀) = true then ([[]] : List Word) else []).length) = 1 := by
    cases hm : bppMajBit out m₀ x <;> cases ho : out x (oracleRandWord A e pad x τ m₀) <;>
      simp_all
  rw [hbad1]
  have hp : (bppCntBadAll out m₀ x : ℚ) / (2 ^ m₀ : ℚ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℚ) * (bppCntBadAll out m₀ x : ℚ) ≤ (2 ^ m₀ : ℚ) := by exact_mod_cast hguard
    linarith
  push_cast; linarith

/-- Product martingale over all `bppNumTrials |x|` independent trials for a single input `x`. -/
def bppWordMart (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) (w : List Bool) : ℚ :=
  ∏ τ ∈ Finset.range (bppNumTrials x.length), bppTrialMart out e pad m₀ x τ w

/-- `bppWordMart` equals `1` before the first address `bppAddr e pad x 0 0`. -/
theorem bppWordMart_eq_one_of_le (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (w : List Bool) (hle : w.length ≤ wordToNat (bppAddr e pad x 0 0)) :
    bppWordMart out e pad m₀ x w = 1 := by
  refine Finset.prod_eq_one fun τ _ => bppTrialMart_eq_one_of_le out e pad m₀ x τ w ?_
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · exact hle
  · exact le_trans hle (Nat.le_of_lt (wordToNat_length_lt (by simp only [bppAddr_length]; omega)))

/-- Every `bppWordMart` is non-negative. -/
theorem bppWordMart_nonneg (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) (w : List Bool) :
    0 ≤ bppWordMart out e pad m₀ x w := by
  unfold bppWordMart
  have h : ∀ n : ℕ, 0 ≤ ∏ τ ∈ Finset.range n, bppTrialMart out e pad m₀ x τ w := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        exact mul_nonneg ih (le_trans (by norm_num) (bppTrialMart_ge_three_fourths out e pad m₀ x n w))
  exact h (bppNumTrials x.length)

/-- Every `bppWordMart` is an exact rational martingale. -/
theorem isMartingale_bppWordMart (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) :
    IsMartingale (bppWordMart out e pad m₀ x) := by
  refine ⟨bppWordMart_nonneg out e pad m₀ x, fun w => ?_⟩
  by_cases hhit : ∃ τ ∈ Finset.range (bppNumTrials x.length),
      ∃ j < m₀, wordToNat (bppAddr e pad x τ j) = w.length
  · rcases hhit with ⟨τ₀, hτ₀, j₀, hj₀, haddr⟩
    have hother : ∀ τ ∈ Finset.range (bppNumTrials x.length), τ ≠ τ₀ → ∀ b : Bool,
        bppTrialMart out e pad m₀ x τ (w ++ [b]) = bppTrialMart out e pad m₀ x τ w := by
      intro τ _ hne b
      refine bppTrialMart_eq_of_not_hit out e pad m₀ x τ w b fun j _ heq => ?_
      have hword : bppAddr e pad x τ j = bppAddr e pad x τ₀ j₀ := by
        have := congrArg natToWord (heq.trans haddr.symm)
        simpa [natToWord_wordToNat] using this
      exact hne (bppAddr_injective hword).2.2.1
    have hprod : ∀ b : Bool, bppWordMart out e pad m₀ x (w ++ [b]) =
        bppTrialMart out e pad m₀ x τ₀ (w ++ [b]) *
          ∏ τ ∈ (Finset.range (bppNumTrials x.length)).erase τ₀, bppTrialMart out e pad m₀ x τ w := by
      intro b; unfold bppWordMart
      rw [← Finset.mul_prod_erase _ _ hτ₀]
      congr 1
      refine Finset.prod_congr rfl fun τ hτ =>
        hother τ (Finset.mem_of_mem_erase hτ) (Finset.ne_of_mem_erase hτ) b
    rw [hprod false, hprod true, ← add_mul, ← (isMartingale_bppTrialMart out e pad m₀ x τ₀).2 w]
    unfold bppWordMart; rw [← Finset.mul_prod_erase _ _ hτ₀]; ring
  · push Not at hhit
    have hsame : ∀ b : Bool, bppWordMart out e pad m₀ x (w ++ [b]) = bppWordMart out e pad m₀ x w :=
      fun b => Finset.prod_congr rfl fun τ hτ => bppTrialMart_eq_of_not_hit out e pad m₀ x τ w b (hhit τ hτ)
    rw [hsame false, hsame true]; ring

/-- When at least half of the `bppNumTrials |x|` trials err on `x`, `bppWordMart` reaches `≥ 2 ^ (3 * |x| + 4)`. -/
theorem bppWordMart_ge_pow_two_of_maj_err (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (A : Oracle) (N : ℕ)
    (hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀)
    (hrev : ∀ τ < bppNumTrials x.length, ∀ j < m₀, wordToNat (bppAddr e pad x τ j) < N)
    (hmaj : 6 * (3 * x.length + 4) ≤
      ((List.range (bppNumTrials x.length)).filter
        (fun τ => decide (out x (oracleRandWord A e pad x τ m₀) ≠ bppMajBit out m₀ x))).length) :
    (2 : ℚ) ^ (3 * x.length + 4) ≤ bppWordMart out e pad m₀ x (charPrefix A N) := by
  let S := (Finset.range (bppNumTrials x.length)).filter
    (fun τ => out x (oracleRandWord A e pad x τ m₀) ≠ bppMajBit out m₀ x)
  have hcard : 6 * (3 * x.length + 4) ≤ S.card := by
    have hEq : S.card = ((List.range (bppNumTrials x.length)).filter
        (fun τ => decide (out x (oracleRandWord A e pad x τ m₀) ≠ bppMajBit out m₀ x))).length := by
      have hnd : ((List.range (bppNumTrials x.length)).filter
          (fun τ => decide (out x (oracleRandWord A e pad x τ m₀) ≠ bppMajBit out m₀ x))).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext τ; simp [S]
    omega
  have h1 : ∏ τ ∈ Finset.range (bppNumTrials x.length),
      (if τ ∈ S then (3 / 2 : ℚ) else 3 / 4) ≤ bppWordMart out e pad m₀ x (charPrefix A N) := by
    have hind : ∀ n ≤ bppNumTrials x.length,
        ∏ τ ∈ Finset.range n, (if τ ∈ S then (3 / 2 : ℚ) else 3 / 4) ≤
          ∏ τ ∈ Finset.range n, bppTrialMart out e pad m₀ x τ (charPrefix A N) := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
          intro hn
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hih := ih (by omega)
          have hnnL : (0 : ℚ) ≤ ∏ τ ∈ Finset.range n, (if τ ∈ S then (3 / 2 : ℚ) else 3 / 4) := by
            clear hih ih hn
            induction n with
            | zero => simp
            | succ m ihm => rw [Finset.prod_range_succ]; exact mul_nonneg ihm (by split_ifs <;> norm_num)
          have hterm : (if n ∈ S then (3 / 2 : ℚ) else 3 / 4) ≤
              bppTrialMart out e pad m₀ x n (charPrefix A N) := by
            split_ifs with hmem
            · have herr : out x (oracleRandWord A e pad x n m₀) ≠ bppMajBit out m₀ x :=
                (Finset.mem_filter.mp hmem).2
              exact bppTrialMart_full_bad_ge out e pad m₀ x n A N hguard (hrev n (by omega)) herr
            · exact bppTrialMart_ge_three_fourths out e pad m₀ x n (charPrefix A N)
          have hnnR : (0 : ℚ) ≤ bppTrialMart out e pad m₀ x n (charPrefix A N) :=
            le_trans (by norm_num) (bppTrialMart_ge_three_fourths out e pad m₀ x n (charPrefix A N))
          exact mul_le_mul hih hterm (by split_ifs <;> norm_num) (le_trans hnnL hih)
    exact hind (bppNumTrials x.length) (le_refl _)
  have hsplit : ∏ τ ∈ Finset.range (bppNumTrials x.length), (if τ ∈ S then (3 / 2 : ℚ) else 3 / 4) =
      (3 / 2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (bppNumTrials x.length - S.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (bppNumTrials x.length)) (· ∈ S)]
    have hA : (Finset.range (bppNumTrials x.length)).filter (· ∈ S) = S := by
      ext τ; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => (Finset.mem_filter.mp h).1
    have hB : ((Finset.range (bppNumTrials x.length)).filter (· ∉ S)).card =
        bppNumTrials x.length - S.card := by
      have hsub : S ⊆ Finset.range (bppNumTrials x.length) := Finset.filter_subset _ _
      have heq : (Finset.range (bppNumTrials x.length)).filter (· ∉ S) =
          Finset.range (bppNumTrials x.length) \ S := by ext τ; simp [Finset.mem_sdiff]
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
    rw [Finset.prod_congr rfl (fun τ hτ => ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_filter.mp hτ).2)),
      Finset.prod_congr rfl (fun τ hτ => ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_filter.mp hτ).2)),
      Finset.prod_const, Finset.prod_const, hA, hB]
  rw [hsplit] at h1
  set t := 6 * (3 * x.length + 4)
  have hScLe : S.card ≤ 2 * t := by
    have : S.card ≤ (Finset.range (bppNumTrials x.length)).card := Finset.card_le_card (Finset.filter_subset _ _)
    simp only [Finset.card_range, bppNumTrials] at this; dsimp only [t]; omega
  have h2t : bppNumTrials x.length = 2 * t := by dsimp only [bppNumTrials, t]; omega
  have hpow : (9 / 8 : ℚ) ^ t ≤ (3 / 2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (bppNumTrials x.length - S.card) := by
    rw [h2t]
    have hdiff : (3 / 2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (2 * t - S.card) =
        (2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (2 * t) := by
      have h32 : (3 / 2 : ℚ) = 2 * (3 / 4 : ℚ) := by norm_num
      rw [h32, mul_pow, mul_assoc, ← pow_add, show S.card + (2 * t - S.card) = 2 * t by omega]
    rw [hdiff]
    have h2ge : (2 : ℚ) ^ t ≤ (2 : ℚ) ^ S.card := pow_le_pow_right₀ (by norm_num) hcard
    have h98 : (9 / 8 : ℚ) ^ t = (2 : ℚ) ^ t * (3 / 4 : ℚ) ^ (2 * t) := by
      rw [pow_mul (3 / 4 : ℚ) 2 t, ← mul_pow]; norm_num
    rw [h98]; exact mul_le_mul_of_nonneg_right h2ge (by positivity)
  have h2pow : (2 : ℚ) ^ (3 * x.length + 4) ≤ (9 / 8 : ℚ) ^ t := by
    dsimp only [t]; rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℚ) ≤ (9 / 8 : ℚ) ^ 6) _
  linarith

/-- Helper: bit-size bound for `bppTrialMart`: `ratMaxLog (bppTrialMart ...) ≤ 4 * m₀ + 36`. -/
theorem ratMaxLog_bppTrialMart_le (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) :
    ratMaxLog (bppTrialMart out e pad m₀ x τ w) ≤ 4 * m₀ + 36 := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · simp only [bppTrialMart, hguard, ↓reduceIte]
    set k := bppTrialPrefixLen e pad m₀ x τ w.length
    set u := (List.range k).map (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false)
    set cntU := ((wordsOfLen (m₀ - k)).filter (fun v => out x (u ++ v))).length
    set cntBadU := if bppMajBit out m₀ x then 2 ^ (m₀ - k) - cntU else cntU
    set cntBadAll := bppCntBadAll out m₀ x
    have hleAll : cntBadAll ≤ 2 ^ m₀ := by
      dsimp only [cntBadAll, bppCntBadAll]
      have h1 : ((wordsOfLen m₀).filter (fun r => out x r)).length ≤ 2 ^ m₀ :=
        le_trans (List.length_filter_le _ _) (by simp)
      split_ifs <;> omega
    have hleU : cntBadU ≤ 2 ^ (m₀ - k) := by
      dsimp only [cntBadU, cntU]
      have h1 : ((wordsOfLen (m₀ - k)).filter (fun v => out x (u ++ v))).length ≤ 2 ^ (m₀ - k) :=
        le_trans (List.length_filter_le _ _) (by simp)
      split_ifs <;> omega
    have hlogPow : ∀ a b, a ≤ 2 ^ b → Nat.log 2 (a + 1) ≤ b + 1 := fun a b hab => by
      have hlt : a + 1 < 2 ^ (b + 2) := by
        have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ, pow_succ]; omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt)
    have hmlA : ratMaxLog ((cntBadAll : ℚ) / (2 ^ m₀ : ℚ)) ≤ 2 * m₀ + 8 := by
      have h1 := ratMaxLog_div_le (cntBadAll : ℚ) ((2 : ℚ) ^ m₀)
      have h2 := ratMaxLog_nat_cast_le cntBadAll
      have h3 := ratMaxLog_two_pow_le m₀
      have h4 := hlogPow cntBadAll m₀ hleAll
      simpa using (show ratMaxLog ((cntBadAll : ℚ) / ((2 : ℚ) ^ m₀)) ≤ 2 * m₀ + 8 by omega)
    have hmlU : ratMaxLog ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ)) ≤ 2 * (m₀ - k) + 8 := by
      have h1 := ratMaxLog_div_le (cntBadU : ℚ) ((2 : ℚ) ^ (m₀ - k))
      have h2 := ratMaxLog_nat_cast_le cntBadU
      have h3 := ratMaxLog_two_pow_le (m₀ - k)
      have h4 := hlogPow cntBadU (m₀ - k) hleU
      simpa using (show ratMaxLog ((cntBadU : ℚ) / ((2 : ℚ) ^ (m₀ - k))) ≤ 2 * (m₀ - k) + 8 by omega)
    have hneg : ∀ q : ℚ, ratMaxLog (-q) = ratMaxLog q := fun q => by simp [ratMaxLog]
    have hsub : ratMaxLog ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ) - (cntBadAll : ℚ) / (2 ^ m₀ : ℚ)) ≤
        4 * m₀ + 19 := by
      rw [sub_eq_add_neg]
      have := ratMaxLog_add_le ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ)) (-((cntBadAll : ℚ) / (2 ^ m₀ : ℚ)))
      rw [hneg] at this; omega
    have h34 : ratMaxLog (3 / 4 : ℚ) ≤ 4 := by
      have hq : (3 / 4 : ℚ) = Rat.divInt 3 4 := by rw [Rat.divInt_eq_div]; norm_num
      have hnum : (3 / 4 : ℚ).num = 3 := by rw [hq]; decide
      have hden : (3 / 4 : ℚ).den = 4 := by rw [hq]; decide
      unfold ratMaxLog; rw [hnum, hden]; decide
    have h1 : ratMaxLog (1 : ℚ) ≤ 4 := by simp [ratMaxLog]; decide
    have hmul := ratMaxLog_mul_le (3 / 4 : ℚ)
      ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ) - (cntBadAll : ℚ) / (2 ^ m₀ : ℚ))
    have hadd := ratMaxLog_add_le (1 : ℚ)
      ((3 / 4 : ℚ) * ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ) - (cntBadAll : ℚ) / (2 ^ m₀ : ℚ)))
    omega
  · simp only [bppTrialMart, hguard, ↓reduceIte]
    have h1 : ratMaxLog (1 : ℚ) ≤ 4 := by simp [ratMaxLog]; decide
    omega

/-- Helper: bit-size bound for `bppWordMart`:
`ratMaxLog (bppWordMart ...) ≤ bppNumTrials |x| * (4 * m₀ + 38) + 4`. -/
theorem ratMaxLog_bppWordMart_le (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) (w : List Bool) :
    ratMaxLog (bppWordMart out e pad m₀ x w) ≤ bppNumTrials x.length * (4 * m₀ + 38) + 4 := by
  unfold bppWordMart
  have h : ∀ t, ratMaxLog (∏ τ ∈ Finset.range t, bppTrialMart out e pad m₀ x τ w) ≤
      t * (4 * m₀ + 38) + 4 := by
    intro t; induction t with
    | zero => simp [ratMaxLog]; decide
    | succ t ih =>
        rw [Finset.prod_range_succ]
        have hm := ratMaxLog_mul_le (∏ τ ∈ Finset.range t, bppTrialMart out e pad m₀ x τ w)
          (bppTrialMart out e pad m₀ x t w)
        have ht := ratMaxLog_bppTrialMart_le out e pad m₀ x t w
        have hexp : (t + 1) * (4 * m₀ + 38) = t * (4 * m₀ + 38) + (4 * m₀ + 38) := by ring
        omega
  exact h (bppNumTrials x.length)

end PNP.AS94SparseBPPAndBorelCantelliCore
