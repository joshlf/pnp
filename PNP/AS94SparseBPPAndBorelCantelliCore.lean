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

private abbrev rv (A : Oracle) (env : List Val) (i : ℕ) {v : Val}
    (hv : env.getD i .nil = v := by rfl) : RunsIn A env (.var i) 1 v [] :=
  runsIn_var_eq hv
private abbrev rvE (env : List Val) (i : ℕ) {v : Val}
    (hv : env.getD i .nil = v := by rfl) : RunsIn emptyOracle env (.var i) 1 v [] :=
  runsIn_var_eq hv
private abbrev rC (A : Oracle) (env : List Val) (v : Val) := runsIn_const A env v
private abbrev rcE (env : List Val) (v : Val) := runsIn_const emptyOracle env v
private abbrev rp {A : Oracle} {env : List Val} {e : WordProg} {B : ℕ} {v : Val} {tr : List Word}
    (op : PrimOp) (h : RunsIn A env e B v tr) :
    RunsIn A env (.prim op e) (B + primCost op v + 1) (evalPrim op v) tr :=
  runsIn_prim (op := op) h
private abbrev rp2 {A : Oracle} {env : List Val} {e₁ e₂ : WordProg} {B₁ B₂ : ℕ} {v₁ v₂ : Val}
    {tr₁ tr₂ : List Word} (op : PrimOp) (h₁ : RunsIn A env e₁ B₁ v₁ tr₁) (h₂ : RunsIn A env e₂ B₂ v₂ tr₂) :=
  runsIn_prim (op := op) (runsIn_mkPair h₁ h₂)

private abbrev rV (A : Oracle) (env : List Val) (i : ℕ) (v : Val)
    (hv : env.getD i .nil = v := by rfl) : RunsIn A env (.var i) 1 v [] :=
  runsIn_var_eq hv
private abbrev rVE (env : List Val) (i : ℕ) (v : Val)
    (hv : env.getD i .nil = v := by rfl) : RunsIn emptyOracle env (.var i) 1 v [] :=
  runsIn_var_eq hv
private theorem let2 {A : Oracle} {env : List Val} {e₁ e₂ e₃ : WordProg} {B₁ B₂ B₃ : ℕ}
    {v₁ v₂ v₃ : Val} {tr₁ tr₂ tr₃ : List Word}
    (h1 : RunsIn A env e₁ B₁ v₁ tr₁) (h2 : RunsIn A (v₁ :: env) e₂ B₂ v₂ tr₂)
    (h3 : RunsIn A (v₂ :: v₁ :: env) e₃ B₃ v₃ tr₃) :
    RunsIn A env (.letIn e₁ (.letIn e₂ e₃)) (B₁ + (B₂ + B₃ + 1) + 1) v₃ (tr₁ ++ (tr₂ ++ tr₃)) :=
  runsIn_letIn h1 (runsIn_letIn h2 h3)

local macro "ebind" h:ident v1:ident tr1:ident f1:ident tr2:ident f2:ident h1:ident h2:ident hf1:ident : tactic =>
  `(tactic| rw [evalProg] at $h:ident <;>
    rcases evalBind_eq_some $h with ⟨$v1, $tr1, $f1, $tr2, $f2, $h1, $h2, htr, hr⟩ <;>
    subst htr <;> subst hr <;>
    have $hf1 := evalProg_rem_le $h1 <;> rw [min_eq_left $hf1] at $h2:ident ⊢)
local macro "ebind2" h2:ident v2:ident tr2a:ident f2a:ident tr2b:ident f2b:ident
    h2a:ident h2b:ident hf2a:ident : tactic =>
  `(tactic| rcases evalBind_eq_some $h2 with ⟨$v2, $tr2a, $f2a, $tr2b, $f2b, $h2a, $h2b, htr, hr⟩ <;>
    subst htr <;> subst hr <;>
    have $hf2a := evalProg_rem_le $h2a <;> rw [min_eq_left $hf2a] at $h2b:ident ⊢)
local syntax "co" (ppSpace colGt ident)* : tactic
macro_rules
  | `(tactic| co $hs:ident*) => `(tactic| (clear * - $hs*; omega))
local syntax "cos" (ppSpace colGt ident)* : tactic
macro_rules
  | `(tactic| cos $hs:ident*) => `(tactic| (clear * - $hs*; simp; omega))
local macro "qdec" p:term : tactic => `(tactic| exact_mod_cast (by decide : $p))
private theorem pcF (a b : Val) : primCost .fst (.pair a b) = valSize a := rfl
private theorem pcS (a b : Val) : primCost .snd (.pair a b) = valSize b := rfl
private abbrev tMult (L : Lang) : Word → ℚ := fun y => if L y then (0 : ℚ) else 2
private abbrev sMult (L : Lang) : Word → ℚ := fun y => if L y then (1 / 2 : ℚ) else 3 / 2
local syntax "soa" (ppSpace colGt ident)* "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| soa $hs:ident* [$xs,*]) => `(tactic| simp only [$xs,*] at $hs*)
local syntax "soah" (ppSpace colGt ident)* "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| soah $hs:ident* [$xs,*]) => `(tactic| simp only [$xs,*] at $hs* ⊢)
local syntax "sat" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sat [$xs,*]) => `(tactic| simp only [$xs,*] at *)
local syntax "so" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| so [$xs,*]) => `(tactic| simp only [$xs,*])
local syntax "dso" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| dso [$xs,*]) => `(tactic| dsimp only [$xs,*])
private theorem nat_le_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : n ≤ n ^ k := by
  simpa [pow_one] using Nat.pow_le_pow_right hn hk
private theorem nat_sq_le_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) : n * n ≤ n ^ k := by
  have h : n * n = n ^ 2 := (pow_two n).symm
  rw [h]; exact Nat.pow_le_pow_right hn hk
private theorem nat_pow_succ_le {n a K : ℕ} (hn : 1 ≤ n) (h : a + 1 ≤ K) : n ^ a * n ≤ n ^ K := by
  rw [← pow_succ]; exact Nat.pow_le_pow_right hn h
private theorem nat_pow_add_le {n a b K : ℕ} (hn : 1 ≤ n) (h : a + b ≤ K) : n ^ a * n ^ b ≤ n ^ K := by
  rw [← pow_add]; exact Nat.pow_le_pow_right hn h
private theorem zerosWord_lt_iff (a b : ℕ) :
    wordToNat (zerosWord a) < wordToNat (zerosWord b) ↔ a < b := by
  rw [wordToNat_zerosWord, wordToNat_zerosWord]
  constructor
  · intro h; by_contra hge; push Not at hge
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge; omega
  · intro h
    have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ] at h1; omega
private theorem list_eq_nil_of_forall_false {α : Type*} {l : List α} (h : ∀ x ∈ l, False) : l = [] := by
  cases l with | nil => rfl | cons q _ => exact False.elim (h q (List.mem_cons_self ..))
private theorem natToWord_shifted_len {m j B : ℕ} (hj : j < B) (hfm : B ≤ 2 ^ m) :
    (natToWord (2 ^ m - 1 + j)).length = m := by
  have hjm : j < 2 ^ m := lt_of_lt_of_le hj hfm
  have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have h1 : m ≤ (natToWord (2 ^ m - 1 + j)).length := (natToWord_length_ge_iff _ m).mpr (by omega)
  have h2 : (natToWord (2 ^ m - 1 + j)).length ≤ m :=
    (natToWord_length_le_iff _ m).mpr (by rw [pow_succ]; omega)
  omega
private theorem two_pos_q : (0 : ℚ) < 2 := by qdec (0 < 2)
private theorem two_nonneg_q : (0 : ℚ) ≤ 2 := two_pos_q.le
private theorem three_pos_q : (0 : ℚ) < 3 := by qdec (0 < 3)
private theorem three_nonneg_q : (0 : ℚ) ≤ 3 := three_pos_q.le
private theorem four_pos_q : (0 : ℚ) < 4 := by qdec (0 < 4)
private theorem half_nonneg_q : (0 : ℚ) ≤ 1 / 2 := div_nonneg zero_le_one two_nonneg_q
private theorem three_halves_nonneg_q : (0 : ℚ) ≤ 3 / 2 := div_nonneg three_nonneg_q two_nonneg_q
private theorem three_halves_pos_q : (0 : ℚ) < 3 / 2 := div_pos three_pos_q two_pos_q
private theorem three_halves_ge_one_q : (1 : ℚ) ≤ 3 / 2 :=
  (one_le_div two_pos_q).mpr (by exact_mod_cast (by decide : (2 : ℕ) ≤ 3))
private theorem three_fourths_nonneg_q : (0 : ℚ) ≤ 3 / 4 := div_nonneg three_nonneg_q four_pos_q.le
private theorem one_third_pos_q : (0 : ℚ) < 1 / 3 := div_pos zero_lt_one three_pos_q
private theorem rat_le_natAbs_succ (q : ℚ) : q ≤ ((q.num.natAbs + 1 : ℕ) : ℚ) := by
  have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hden0 : (0 : ℚ) < (q.den : ℚ) := lt_of_lt_of_le zero_lt_one hden1
  have h1 : q.num ≤ (q.num.natAbs : ℤ) := Int.le_natAbs
  have h2 : (q.num.natAbs : ℤ) ≤ ((q.num.natAbs + 1 : ℕ) : ℤ) := Int.ofNat_le.mpr (Nat.le_succ _)
  have hnum : (q.num : ℚ) ≤ ((q.num.natAbs + 1 : ℕ) : ℚ) := by
    rw [← Int.cast_natCast]; exact Int.cast_le.mpr (Int.le_trans h1 h2)
  have hmul : ((q.num.natAbs + 1 : ℕ) : ℚ) ≤ ((q.num.natAbs + 1 : ℕ) : ℚ) * (q.den : ℚ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hden1
  have hq := Rat.num_div_den q
  conv_lhs => rw [← hq]
  rw [div_le_iff₀ hden0]
  exact le_trans hnum hmul
private theorem rat_le_two_pow_natAbs_succ (q : ℚ) : q ≤ (2 : ℚ) ^ (q.num.natAbs + 1) :=
  le_trans (rat_le_natAbs_succ q) (by exact_mod_cast nat_le_two_pow (q.num.natAbs + 1))
private theorem ratMaxLog_zero_le : ratMaxLog 0 ≤ 2 := by simp [ratMaxLog]; decide
private theorem ratMaxLog_one_le : ratMaxLog 1 ≤ 2 := by simp [ratMaxLog]; decide
private theorem ratSize_zero_le : ratSize 0 ≤ 4 :=
  le_trans (ratSize_le_ratMaxLog 0) (by simp [ratMaxLog]; decide)
private theorem ratSize_one_le : ratSize 1 ≤ 4 :=
  le_trans (ratSize_le_ratMaxLog 1) (by simp [ratMaxLog]; decide)
private theorem ratSize_two_le : ratSize 2 ≤ 4 :=
  le_trans (ratSize_le_ratMaxLog 2) (by simp [ratMaxLog]; decide)
private theorem chargeCost_eq_some {v : Val} {c : ℕ} {tr : List Word} {f : ℕ}
    {v' : Val} {tr' : List Word} {r : ℕ}
    (h : chargeCost v c tr f = some (v', tr', r)) :
    v' = v ∧ tr' = tr ∧ c ≤ f ∧ r = f - c := by
  unfold chargeCost at h; split at h
  · rename_i hc
    soa h [Option.some.injEq, Prod.mk.injEq]
    rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hc, rfl⟩
  · cases h
private theorem rfl_valIsTrue_ite {α : Type*} (b : Bool) (x y : α) :
    (if valIsTrue (boolVal b) then x else y) = (if b then x else y) := by
  cases b <;> rfl
private theorem finset_prod_ge_pow_two (s : ℕ) (g : ℕ → ℚ)
    (hg : ∀ j < s, (2 : ℚ) ≤ g j) : (2 : ℚ) ^ s ≤ ∏ j ∈ Finset.range s, g j := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have h1 := ih (fun j hj => hg j (by omega))
      exact mul_le_mul h1 (hg s (by omega)) two_nonneg_q (le_trans (pow_nonneg two_nonneg_q s) h1)
private theorem sparse_szMax_le {A n k : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n) :
    A * n ^ (k + 1) * (n + 2) + 1 ≤ 4 * A * n ^ (k + 2) := by
  have hm1 : A * n ^ (k + 1) * (n + 2) ≤ A * n ^ (k + 1) * (3 * n) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm2 : A * n ^ (k + 1) * (3 * n) = 3 * A * n ^ (k + 2) := by
    rw [Nat.mul_left_comm (A * n ^ (k + 1)) 3 n, Nat.mul_assoc A, ← pow_succ n (k + 1),
      ← Nat.mul_assoc 3 A]
  have h3 : 1 ≤ A * n ^ (k + 2) := Nat.mul_pos hA (Nat.one_le_pow _ _ hn)
  have h4 : 4 * A * n ^ (k + 2) = 3 * A * n ^ (k + 2) + A * n ^ (k + 2) := by
    rw [show (4 : ℕ) = 3 + 1 by decide, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have h2 := le_trans hm1 hm2.le
  co h2 h3 h4
private theorem sparse_sub_nodup_count {ws : List Word} (L : Lang) (m : ℕ)
    (hlen : ∀ w ∈ ws, w.length = m) (hp : ws.Pairwise (fun u v => wordToNat u < wordToNat v)) :
    (ws.filter (fun y => L y)).length ≤ ((wordsOfLen m).filter (fun y => L y)).length := by
  have hsub : ∀ w ∈ ws.filter (fun y => L y), w ∈ (wordsOfLen m).filter (fun y => L y) := by
    intro w hw; rw [List.mem_filter] at hw ⊢
    exact ⟨(mem_wordsOfLen_iff m w).mpr (hlen w hw.1), hw.2⟩
  have hnd : (ws.filter (fun y => L y)).Nodup :=
    (hp.imp (fun {u v} h => fun (heq : u = v) => lt_irrefl _ (heq ▸ h))).filter _
  exact List.Subperm.length_le (List.subperm_of_subset hnd hsub)

/-! ## Section 1: Relativization Closure (`P^P = P`), Finite Patching, and `E_{1/r}`-Measure -/

/-- `(valToWord v).length + 1 ≤ valSize v` for every `Val`. -/
theorem valToWord_length_lt_valSize (v : Val) : (valToWord v).length + 1 ≤ valSize v := by
  cases v with
  | nil => simp [valToWord, valSize]
  | word w => simp [valToWord, valSize]
  | rat q => have := one_le_valSize (.rat q); so [valToWord, List.length_nil]; omega
  | pair a b => have := one_le_valSize (.pair a b); so [valToWord, List.length_nil]; omega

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
            soa h [evalProg, Option.some.injEq, Prod.mk.injEq]
            rcases h with ⟨_, rfl, rfl⟩; exact ⟨by simp, by simp⟩
        | constVal _ =>
            soa h [evalProg]
            rcases chargeCost_eq_some h with ⟨_, rfl, _, rfl⟩
            exact ⟨by simp, by simp⟩
        | prim _ e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁
            rcases chargeCost_eq_some h2 with ⟨_, rfl, hcost, rfl⟩
            rw [min_eq_left (Nat.sub_le _ _)]
            rcases ihP f (le_refl f) A env e v₁ tr₁ f₁ h1 with ⟨hl, hq⟩
            refine ⟨by cos hl, fun q hqm => ?_⟩
            soa hqm [List.append_nil]
            exact le_trans (hq q hqm) (by co hcost)
        | query e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁
            rcases chargeCost_eq_some h2 with ⟨_, rfl, hcost, rfl⟩
            rw [min_eq_left (Nat.sub_le _ _)]
            rcases ihP f (le_refl f) A env e v₁ tr₁ f₁ h1 with ⟨hl, hq⟩
            have hsz := evalProg_valSize_le h1
            have hwl := valToWord_length_lt_valSize v₁
            refine ⟨by cos hl hcost hf₁, fun q hqm => ?_⟩
            soa hqm [List.mem_append, List.mem_singleton]
            rcases hqm with hqm | rfl
            · exact le_trans (hq q hqm) (by co hcost)
            · co hsz hwl hcost hf₁
        | mkPair e₁ e₂ =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; ebind2 h2 v₂ tr₂a f₂a tr₂b f₂b h2a h2b hf₂a
            rcases chargeCost_eq_some h2b with ⟨_, rfl, hcost, rfl⟩
            rcases ihP f (le_refl f) A env e₁ v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A env e₂ v₂ tr₂a f₂a h2a with ⟨hl2, hq2⟩
            refine ⟨by cos hl1 hl2 hf₁ hf₂a hcost, fun q hqm => ?_⟩
            soa hqm [List.append_nil, List.mem_append]
            rcases hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by co hf₂a hcost)
            · exact le_trans (hq2 q hqm) (by co hf₁ hf₂a hcost)
        | ite c t e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env c v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A env _ v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            refine ⟨by cos hl1 hl2 hf₁ hf₂, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by co hf₂)
            · exact le_trans (hq2 q hqm) (by co hf₁)
        | letIn e₁ e₂ =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env e₁ v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A (v₁ :: env) e₂ v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1
            refine ⟨by cos hl1 hl2 hf₁ hf₂, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by co hf₂)
            · have := hq2 q hqm; soa this [maxEnvSize]; co this hsz hf₁ hf₂
        | call arg sub =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env arg v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihP f₁ hf₁ A [v₁] sub v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1; have hva := one_le_valSize v₁
            refine ⟨by cos hl1 hl2 hf₁ hf₂, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by co hf₂)
            · have := hq2 q hqm; soa this [maxEnvSize]; co this hsz hva hf₁ hf₂
        | repeatW ci step =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A env ci v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihR f₁ hf₁ A env step _ _ v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1; have hvci := one_le_valSize v₁
            refine ⟨by cos hl1 hl2 hf₁ hf₂, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · exact le_trans (hq1 q hqm) (by co hf₂)
            · have := hq2 q hqm
              cases v₁ with
              | pair c i => soa hsz [valSize]; dsimp only at this; co this hsz hf₁ hf₂
              | _ => dsimp only at this; soa this [valSize]; co this hvci hf₁ hf₂
        | simProg e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁
            rcases ihP f (le_refl f) A env e v₁ tr₁ f₁ h1 with ⟨hl1, hq1⟩
            have h2info : tr₂ = [] ∧ f₂ ≤ f₁ := by
              split at h2
              · split at h2
                · soa h2 [Option.some.injEq, Prod.mk.injEq]
                  rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨rfl, by co⟩
                · cases h2
              · soa h2 [Option.some.injEq, Prod.mk.injEq]
                rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨rfl, le_refl _⟩
            rcases h2info with ⟨rfl, hf₂⟩
            rw [min_eq_left hf₂]
            refine ⟨by cos hl1 hf₂, fun q hqm => ?_⟩
            soa hqm [List.append_nil]
            exact le_trans (hq1 q hqm) (by co hf₂)
      · intro A env step cnt acc v tr r h
        cases cnt with
        | zero =>
            soa h [evalRepeat, Option.some.injEq, Prod.mk.injEq]
            rcases h with ⟨_, rfl, rfl⟩; exact ⟨by simp, by simp⟩
        | succ m =>
            rw [evalRepeat] at h
            rcases evalBind_eq_some h with ⟨acc', tr₁, f₁, tr₂, f₂, h1, h2, rfl, rfl⟩
            have hf₁ := evalProg_rem_le h1; rw [min_eq_left hf₁] at h2 ⊢
            have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            rcases ihP f (le_refl f) A (acc :: env) step acc' tr₁ f₁ h1 with ⟨hl1, hq1⟩
            rcases ihR f₁ hf₁ A env step m acc' v tr₂ f₂ h2 with ⟨hl2, hq2⟩
            have hsz := evalProg_valSize_le h1
            refine ⟨by cos hl1 hl2 hf₁ hf₂, fun q hqm => ?_⟩
            rcases List.mem_append.mp hqm with hqm | hqm
            · have := hq1 q hqm; soa this [maxEnvSize]; co this hf₂
            · have := hq2 q hqm; soa hsz [maxEnvSize]; co this hsz hf₁ hf₂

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
    ∀ p : WordProg, (inlineOracle pA p).isOracleFree = true := by
  intro p; induction p with
  | var _ | constVal _ => rfl
  | prim _ e ih => so [inlineOracle, WordProg.isOracleFree, ih]
  | query e ih => so [inlineOracle, WordProg.isOracleFree, ih, hof, Bool.and_self]
  | simProg e ih => so [inlineOracle, WordProg.isOracleFree, ih]
  | mkPair e₁ e₂ ih1 ih2 | letIn e₁ e₂ ih1 ih2 | call e₁ e₂ ih1 ih2 | repeatW e₁ e₂ ih1 ih2 =>
      so [inlineOracle, WordProg.isOracleFree, ih1, ih2, Bool.and_self]
  | ite c t e ihc iht ihe => so [inlineOracle, WordProg.isOracleFree, ihc, iht, ihe, Bool.and_self]

private theorem hA_L {pA : WordProg} {A : Oracle} {B : ℕ} {tr₁ tr₂ : List Word}
    (hA : ∀ q ∈ tr₁ ++ tr₂, RunsIn emptyOracle [.word q] pA B (boolVal (A q)) []) :
    ∀ q ∈ tr₁, RunsIn emptyOracle [.word q] pA B (boolVal (A q)) [] :=
  fun q hq => hA q (List.mem_append_left _ hq)

private theorem hA_R {pA : WordProg} {A : Oracle} {B : ℕ} {tr₁ tr₂ : List Word}
    (hA : ∀ q ∈ tr₁ ++ tr₂, RunsIn emptyOracle [.word q] pA B (boolVal (A q)) []) :
    ∀ q ∈ tr₂, RunsIn emptyOracle [.word q] pA B (boolVal (A q)) [] :=
  fun q hq => hA q (List.mem_append_right _ hq)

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
            soa h [evalProg, Option.some.injEq, Prod.mk.injEq]
            rcases h with ⟨rfl, rfl, rfl⟩
            exact runsIn_mono (runsIn_var emptyOracle env i) (by simp)
        | constVal c =>
            soa h [evalProg]
            rcases chargeCost_eq_some h with ⟨hv, rfl, hcost, rfl⟩
            rw [hv]; exact runsIn_mono (runsIn_const emptyOracle env c) (by cos hcost)
        | prim op e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; rcases chargeCost_eq_some h2 with ⟨rfl, rfl, hcost, rfl⟩
            rw [min_eq_left (Nat.sub_le _ _)]
            have he := ihP f (le_refl f) env e v₁ tr₁ f₁ h1 (hA_L hA)
            exact runsIn_mono (runsIn_prim (op := op) he) (by cos hcost hf₁)
        | query e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; rcases chargeCost_eq_some h2 with ⟨rfl, rfl, hcost, rfl⟩
            rw [min_eq_left (Nat.sub_le _ _)]
            have he := ihP f (le_refl f) env e v₁ tr₁ f₁ h1 (hA_L hA)
            have htw := runsIn_prim (op := .toWord) he
            soa htw [evalPrim]
            have hcall := runsIn_call htw (hA (valToWord v₁) (List.mem_append_right _ (List.mem_singleton_self _)))
            soa hcall [List.append_nil]
            refine runsIn_mono hcall ?_
            have hpc : primCost .toWord v₁ = (valToWord v₁).length + 1 := rfl
            rw [hpc]; so [List.length_append, List.length_singleton]
            have hmul : (tr₁.length + 1) * (B + 6) = tr₁.length * (B + 6) + (B + 6) := Nat.succ_mul _ _
            co hmul hcost hf₁
        | mkPair e₁ e₂ =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁
            ebind2 h2 v₂ tr₂a f₂a tr₂b f₂b h2a h2b hf₂a
            rcases chargeCost_eq_some h2b with ⟨rfl, rfl, hcost, rfl⟩
            have he1 := ihP f (le_refl f) env e₁ v₁ tr₁ f₁ h1 (hA_L hA)
            have he2 := ihP f₁ hf₁ env e₂ v₂ tr₂a f₂a h2a (hA_L (hA_R hA))
            have hp := runsIn_mkPair he1 he2
            soa hp [List.append_nil]
            refine runsIn_mono hp ?_; so [List.append_nil, List.length_append]
            have hmul := Nat.add_mul tr₁.length tr₂a.length (B + 6); co hmul hf₁ hf₂a hcost
        | ite c t e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have hc := ihP f (le_refl f) env c v₁ tr₁ f₁ h1 (hA_L hA)
            have hb := ihP f₁ hf₁ env (if valIsTrue v₁ then t else e) v tr₂ f₂ h2 (hA_R hA)
            have hb' : RunsIn emptyOracle env (if valIsTrue v₁ then inlineOracle pA t else inlineOracle pA e)
                ((f₁ - f₂) + tr₂.length * (B + 6)) v [] := by
              cases hv₁ : valIsTrue v₁ <;> soah hb [hv₁, ↓reduceIte, Bool.false_eq_true] <;> exact hb
            have hi := runsIn_ite hc hb'
            soa hi [List.append_nil]
            refine runsIn_mono hi ?_; so [List.length_append]
            have hmul := Nat.add_mul tr₁.length tr₂.length (B + 6); co hmul hf₁ hf₂
        | letIn e₁ e₂ =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have he1 := ihP f (le_refl f) env e₁ v₁ tr₁ f₁ h1 (hA_L hA)
            have he2 := ihP f₁ hf₁ (v₁ :: env) e₂ v tr₂ f₂ h2 (hA_R hA)
            have hl := runsIn_letIn he1 he2
            soa hl [List.append_nil]
            refine runsIn_mono hl ?_; so [List.length_append]
            have hmul := Nat.add_mul tr₁.length tr₂.length (B + 6); co hmul hf₁ hf₂
        | call arg sub =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalProg_rem_le h2; rw [min_eq_left hf₂]
            have he1 := ihP f (le_refl f) env arg v₁ tr₁ f₁ h1 (hA_L hA)
            have he2 := ihP f₁ hf₁ [v₁] sub v tr₂ f₂ h2 (hA_R hA)
            have hl := runsIn_call he1 he2
            soa hl [List.append_nil]
            refine runsIn_mono hl ?_; so [List.length_append]
            have hmul := Nat.add_mul tr₁.length tr₂.length (B + 6); co hmul hf₁ hf₂
        | repeatW ci step =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁; have hf₂ := evalRepeat_rem_le h2; rw [min_eq_left hf₂]
            have hci := ihP f (le_refl f) env ci v₁ tr₁ f₁ h1 (hA_L hA)
            have hrep := ihR f₁ hf₁ env step _ _ v tr₂ f₂ h2 (hA_R hA)
            intro F hF
            have hmul : (tr₁ ++ tr₂).length * (B + 6) =
                tr₁.length * (B + 6) + tr₂.length * (B + 6) := by rw [List.length_append, Nat.add_mul]
            rcases hci (F - 1) (by co hF hmul hf₁ hf₂) with ⟨r1, hr1, hge1⟩
            rcases hrep r1 (by co hge1 hF hmul hf₁ hf₂) with ⟨r2, hr2, hge2⟩
            rw [show F = (F - 1) + 1 by co hF hf₁ hf₂, inlineOracle, evalProg]
            exact ⟨r2, evalBind_some_intro hr1 (evalProg_rem_le hr1) hr2 (evalRepeat_rem_le hr2),
              by co hF hge1 hge2 hmul hf₁ hf₂⟩
        | simProg e =>
            ebind h v₁ tr₁ f₁ tr₂ f₂ h1 h2 hf₁
            have he := ihP f (le_refl f) env e v₁ tr₁ f₁ h1
              (fun q hq => hA q (List.mem_append_left _ hq))
            intro F hF
            split at h2
            · rename_i code arg tbl budget
              split at h2
              · rename_i hle
                soa h2 [Option.some.injEq, Prod.mk.injEq]
                rcases h2 with ⟨rfl, rfl, rfl⟩
                have hmin : f₁ - (budget.length * (valSize tbl + 1) + 1) ≤ f₁ := Nat.sub_le _ _
                rw [min_eq_left hmin] at hF ⊢
                soah hF [List.append_nil]
                rcases he (F - 1) (by co hF hf₁ hle) with ⟨r1, hr1, hge1⟩
                have hle' : budget.length * (valSize tbl + 1) + 1 ≤ r1 := by
                  co hge1 hF hf₁ hle
                rw [show F = (F - 1) + 1 by co hF hf₁ hle, inlineOracle, evalProg]
                refine ⟨r1 - (budget.length * (valSize tbl + 1) + 1), ?_,
                  by co hge1 hf₁ hle⟩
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
                  (by rw [min_eq_left (evalProg_rem_le hr1)] at hk; exact hk)
                  (by co hle')
              · cases h2
            · rename_i hnot
              soa h2 [Option.some.injEq, Prod.mk.injEq]
              rcases h2 with ⟨rfl, rfl, rfl⟩
              rw [min_eq_left (le_refl f₁)] at hF ⊢
              soah hF [List.append_nil]
              rcases he (F - 1) (by co hF hf₁) with ⟨r1, hr1, hge1⟩
              rw [show F = (F - 1) + 1 by co hF hf₁, inlineOracle, evalProg]
              refine ⟨r1, evalBind_some_intro hr1 (evalProg_rem_le hr1) ?_ (le_refl r1),
                by co hge1 hf₁⟩
              split
              · exact absurd rfl (hnot _ _ _ _)
              · rfl
      · intro env step cnt acc v tr r h hA F hF
        cases cnt with
        | zero =>
            soa h [evalRepeat, Option.some.injEq, Prod.mk.injEq]
            rcases h with ⟨rfl, rfl, rfl⟩
            rw [show F = (F - 1) + 1 by co hF, evalRepeat]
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
                tr₁.length * (B + 6) + tr₂.length * (B + 6) := by
              rw [List.length_append, Nat.add_mul]
            rcases hs (F - 1) (by co hF hmul hf₁ hf₂) with ⟨r1, hr1, hge1⟩
            rcases hrep r1 (by co hge1 hF hmul hf₁ hf₂) with ⟨r2, hr2, hge2⟩
            rw [show F = (F - 1) + 1 by co hF hf₁ hf₂, evalRepeat]
            exact ⟨r2, evalBind_some_intro hr1 (evalProg_rem_le hr1) hr2 (evalRepeat_rem_le hr2),
              by co hF hge1 hge2 hmul hf₁ hf₂⟩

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
      soa h1 [maxEnvSize, valSize]
      have hnp : n ≤ n ^ (kL + 1) := nat_le_pow (by omega) (by omega)
      have hnk : n ^ kL ≤ n ^ (kL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hTL : TL ≤ cL * n ^ (kL + 1) := Nat.mul_le_mul_left _ hnk
      have h2 : (cL + 2) * n ^ (kL + 1) = cL * n ^ (kL + 1) + 2 * n ^ (kL + 1) := Nat.add_mul _ _ _
      co h1 hnp hTL h2
    have hB : cA * (q.length + 1) ^ kA ≤ Bq :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqLen kA)
    exact runsIn_mono (runsIn_of_eval hrq) hB
  have hrun := (evalProg_inlineOracle_mutual A pA Bq TL).1 [.word x] pL (boolVal (L x)) tr r hev hQ
  refine (runsIn_mono hrun (B' := C * n ^ K) ?_).eval
  have hBq_le : Bq ≤ cA * (cL + 2) ^ kA * n ^ ((kL + 1) * kA) := by
    dso [Bq]; rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
  have hTL_le : TL ≤ (cL + 1) * n ^ (kL + 1) := by
    have h1 : cL * n ^ kL ≤ (cL + 1) * n ^ kL := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  have h1 : 1 ≤ n ^ ((kL + 1) * kA) := Nat.one_le_pow _ _ (by omega)
  have hBq7 : Bq + 7 ≤ (cA * (cL + 2) ^ kA + 8) * n ^ ((kL + 1) * kA) := by
    have hmul : (cA * (cL + 2) ^ kA + 8) * n ^ ((kL + 1) * kA) =
        cA * (cL + 2) ^ kA * n ^ ((kL + 1) * kA) + 8 * n ^ ((kL + 1) * kA) := Nat.add_mul _ _ _
    co hBq_le h1 hmul
  have hprod : (TL - r) + tr.length * (Bq + 6) ≤ TL * (Bq + 7) := by
    have h1' : tr.length * (Bq + 6) ≤ TL * (Bq + 6) :=
      Nat.mul_le_mul_right _ (le_trans htrLen (Nat.sub_le TL r))
    have h2' : TL + TL * (Bq + 6) = TL * (Bq + 7) := by
      rw [show Bq + 7 = (Bq + 6) + 1 by co]
      rw [Nat.mul_add TL (Bq + 6) 1, Nat.mul_one, Nat.add_comm]
    co h1' h2'
  have hKeq : n ^ (kL + 1) * n ^ ((kL + 1) * kA) = n ^ K := by
    rw [← pow_add, Nat.add_comm (kL + 1), ← Nat.mul_succ]
  have hmul := le_trans hprod (Nat.mul_le_mul hTL_le hBq7)
  rwa [Nat.mul_mul_mul_comm, hKeq] at hmul

/-- Helper: looking up `x` in the finite prefix table `List.range N` returns `L x` when `wordToNat x < N`. -/
private theorem lookupTable_range (L : Lang) :
    ∀ (N : ℕ) (x : Word), wordToNat x < N →
      lookupTable ((List.range N).map (fun i => (natToWord i, L (natToWord i)))) x = L x := by
  intro N
  induction N with
  | zero => intro x h; omega
  | succ N ih =>
      intro x h
      rw [List.range_succ, List.map_append, List.map_singleton]
      have happ : ∀ (xs ys : List (Word × Bool)) (q : Word),
          (∀ p ∈ xs, p.1 ≠ q) → lookupTable (xs ++ ys) q = lookupTable ys q := by
        intro xs ys q hne
        induction xs with
        | nil => rfl
        | cons p ps ihs =>
            rw [List.cons_append, lookupTable_cons]
            have hp : p.1 ≠ q := hne p (List.mem_cons_self ..)
            so [hp, ↓reduceIte]
            exact ihs (fun r hr => hne r (List.mem_cons_of_mem _ hr))
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
      · have hhead : ∀ (xs ys : List (Word × Bool)) (q : Word),
            (∃ p ∈ xs, p.1 = q) → lookupTable (xs ++ ys) q = lookupTable xs q := by
          intro xs ys q ⟨p, hp, hpq⟩
          induction xs with
          | nil => cases hp
          | cons a as iha =>
              rw [List.cons_append, lookupTable_cons, lookupTable_cons]
              by_cases haq : a.1 = q
              · simp [haq]
              · so [haq, ↓reduceIte]
                rcases List.mem_cons.mp hp with rfl | hps
                · exact absurd hpq haq
                · exact iha hps
        rw [hhead _ _ x ⟨(x, L x), List.mem_map.mpr ⟨wordToNat x, List.mem_range.mpr hlt,
          by simp [natToWord_wordToNat]⟩, rfl⟩]
        exact ih x hlt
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
  have hlt := rp2 .ltWord (rv A [.word x] 0 (v := .word x) rfl) (rC A [.word x] (.word (natToWord N)))
  soa hlt [List.append_nil]
  have hn1 : 1 ≤ n ^ K := Nat.one_le_pow _ _ (by omega)
  have hnK : n ≤ n ^ K := nat_le_pow (by omega) (le_max_right k₁ 1)
  have hnk : n ^ k₁ ≤ n ^ K := Nat.pow_le_pow_right (by omega) (le_max_left k₁ 1)
  have hc1K : c₁ * n ^ k₁ ≤ c₁ * n ^ K := Nat.mul_le_mul_left _ hnk
  have hCeq : C * n ^ K = c₁ * n ^ K + 4 * (valSize (encodeTable tbl) * n ^ K) +
      4 * ((natToWord N).length * n ^ K) + 40 * n ^ K := by
    dso [C]; simp only [Nat.add_mul, Nat.mul_assoc]
  have htblK : valSize (encodeTable tbl) ≤ valSize (encodeTable tbl) * n ^ K :=
    Nat.le_mul_of_pos_right _ hn1
  have hNK : (natToWord N).length ≤ (natToWord N).length * n ^ K :=
    Nat.le_mul_of_pos_right _ hn1
  have hpcL := (primCost_bool_le (.pair (.word x) (.word (natToWord N)))).1
  by_cases hltN : wordToNat x < N
  · have hcmp : wordToNat x < wordToNat (natToWord N) := by rw [wordToNat_natToWord]; exact hltN
    have hlu := rp2 .tableLookup (rC A [.word x] (encodeTable tbl)) (rV A [.word x] 0 (.word x))
    soa hlu [evalPrim, valToWord, decodeTable_encodeTable, List.append_nil]
    rw [lookupTable_range L₂ N x hltN] at hlu
    have hite := runsIn_ite (e := p₁) hlt (by
      so [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hlu)
    soa hite [List.append_nil]
    have hbv := valSize_boolVal_le (L₂ x)
    have hpcT : primCost .tableLookup (.pair (encodeTable tbl) (.word x)) ≤
        valSize (encodeTable tbl) + x.length + 4 := by
      so [primCost, evalPrim, valToWord, decodeTable_encodeTable, valSize]
      have := valSize_boolVal_le (lookupTable tbl x); omega
    rcases (runsIn_mono hite (B' := C * n ^ K) (by
      so [valSize]
      co hpcL hpcT hbv hCeq hn1 hnK htblK hNK)).eval with ⟨r, hr⟩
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
    soa hite [List.nil_append]
    rcases (runsIn_mono hite (B' := C * n ^ K) (by
      so [valSize]
      co hpcL hCeq hn1 hnK hNK hc1K)).eval with ⟨r, hr⟩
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
      have h1 : (x.length + 1) ^ M.k ≤ (rt ^ r) ^ M.k := Nat.pow_le_pow_left hrt M.k
      have h2 : rt ^ (r * M.k) ≤ (2 ^ (rt + 1)) ^ (r * M.k) :=
        Nat.pow_le_pow_left (le_trans (nat_le_two_pow rt)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))) _
      rw [← pow_mul] at h1 h2
      rw [Nat.mul_comm (rt + 1) (r * M.k)] at h2
      exact le_trans h1 h2
    have hc : M.c ≤ 2 ^ (M.c * (rt + 1)) :=
      le_trans (nat_le_two_pow M.c)
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right M.c (Nat.succ_pos _)))
    have hmul := Nat.mul_le_mul hc hpow
    rw [← pow_add] at hmul
    refine le_trans hmul (Nat.pow_le_pow_right (by omega) ?_)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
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
    rw [Nat.mul_comm 2 M.c, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by co hrt)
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
    unfold tallyMult; split_ifs
    · exact (zero_le_one : (0 : ℚ) ≤ 1)
    · exact two_nonneg_q
    · exact zero_le_one
  have hsum : ∀ y, tallyMult y false + tallyMult y true = 2 := fun y => by
    by_cases h : 1 ≤ y.length ∧ y = zerosWord y.length
    · rw [tallyMult, tallyMult, ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
      qdec (2 + 0 = 2)
    · rw [tallyMult, tallyMult, ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      qdec (1 + 1 = 2)
  refine ⟨fun w => ?_, fun w => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp [tallyMart]
    | append_singleton w b ih => rw [tallyMart_append_singleton]; exact mul_nonneg ih (hnn _ _)
  · rw [tallyMart_append_singleton, tallyMart_append_singleton, ← mul_add, hsum, mul_comm _ 2]

/-- Two strictly `wordToNat`-sorted lists with identical membership are equal. -/
theorem eq_of_pairwise_wordToNat_mem_iff :
    ∀ {l₁ l₂ : List Word},
      l₁.Pairwise (fun u v => wordToNat u < wordToNat v) →
      l₂.Pairwise (fun u v => wordToNat u < wordToNat v) →
      (∀ w, w ∈ l₁ ↔ w ∈ l₂) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ _ _ hm
      cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((hm b).mpr (List.mem_cons_self ..)) (by simp)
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
          refine ih h1'.2 h2'.2 fun w => ?_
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
  have hlist :
      ((List.range (wordToNat x)).filter (fun i =>
          decide (1 ≤ (natToWord i).length ∧ natToWord i = zerosWord (natToWord i).length))).map
        natToWord = tallyDep x := by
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
      so [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, tallyDep]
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
    exact eq_of_pairwise_wordToNat_mem_iff hnd1 hnd2 hmem
  rw [← hlist, List.map_map]
  rfl
private def tallyDepStep : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
        (.mkPair (.prim .tailWord (.var 1)) (.mkPair (.var 1) (.var 0)))
        (.mkPair (.prim .tailWord (.var 1)) (.var 0))))
private def tallyDepProg : WordProg :=
  .prim .snd (.repeatW (.mkPair (.prim .wordLenUnary (.var 0))
    (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal .nil))) tallyDepStep)
private def tallySubList (x : Word) (j : ℕ) : List Word :=
  ((List.range j).map (fun t => zerosWord (x.length - j + t + 1))).filter
    (fun y => decide (wordToNat y < wordToNat x))
private theorem tallySubList_succ (x : Word) {j : ℕ} (hj : j < x.length) :
    tallySubList x (j + 1) =
      if wordToNat (zerosWord (x.length - j)) < wordToNat x
      then zerosWord (x.length - j) :: tallySubList x j else tallySubList x j := by
  dso [tallySubList]
  have hr : List.range (j + 1) = 0 :: (List.range j).map Nat.succ := List.range_succ_eq_map
  rw [hr, List.map_cons, List.map_map, List.filter_cons]
  have h0 : zerosWord (x.length - (j + 1) + 0 + 1) = zerosWord (x.length - j) := by
    congr 1; co hj
  have hmap : ((List.range j).map ((fun t => zerosWord (x.length - (j + 1) + t + 1)) ∘ Nat.succ)) =
      (List.range j).map (fun t => zerosWord (x.length - j + t + 1)) := by
    refine List.map_congr_left fun t _ => ?_
    so [Function.comp_apply]; congr 1; co hj
  rw [h0, hmap]
  by_cases hlt : wordToNat (zerosWord (x.length - j)) < wordToNat x <;> simp [hlt]
private theorem tallyDep_step_runs (x : Word) (j : ℕ) (acc : Val) (hj : j < x.length)
    (hacc : acc = .pair (.word (zerosWord (x.length - j))) (encodeWordList (tallySubList x j))) :
    ∃ acc' tr', RunsIn emptyOracle (acc :: [.word x]) tallyDepStep (20 * (x.length + 1) ^ 2 + 40) acc' tr' ∧
      acc' = .pair (.word (zerosWord (x.length - (j + 1)))) (encodeWordList (tallySubList x (j + 1))) ∧
      ∀ q ∈ tr', False := by
  subst hacc
  set n := x.length + 1
  set ws := tallySubList x j
  have hwsLen : ws.length ≤ n := by
    dso [ws, tallySubList]; exact le_trans (List.length_filter_le _ _) (by simp; omega)
  have hwsSz : valSize (encodeWordList ws) ≤ n * (n + 2) + 1 := by
    have h1 := valSize_encodeWordList_le ws x.length (fun w hw => by
      dsimp only [ws, tallySubList] at hw; rw [List.mem_filter, List.mem_map] at hw
      rcases hw.1 with ⟨t, ht, rfl⟩; simp [zerosWord]; have := List.mem_range.mp ht; omega)
    have h2 : ws.length * (x.length + 2) ≤ n * (n + 2) := Nat.mul_le_mul hwsLen (by omega)
    co h1 h2
  set cur := zerosWord (x.length - j)
  have htailEq : cur.tail = zerosWord (x.length - (j + 1)) := by
    have h1 : x.length - j = (x.length - (j + 1)) + 1 := by co hj
    simp [cur, zerosWord, h1]
  have hwsNext := tallySubList_succ x hj
  set d0 : List Val := [.pair (.word cur) (encodeWordList ws), .word x]
  have h0 := rp .fst (rVE d0 0 (.pair (.word cur) (encodeWordList ws)))
  soa h0 [evalPrim]
  set d1 : List Val := .word cur :: d0
  have h1 := rp .snd (rVE d1 1 (.pair (.word cur) (encodeWordList ws)))
  soa h1 [evalPrim]
  set d2 : List Val := encodeWordList ws :: d1
  have hlt := rp2 .ltWord (rVE d2 1 (.word cur)) (rVE d2 3 (.word x))
  soa hlt [List.append_nil]
  have htail := rp .tailWord (rVE d2 1 (.word cur))
  soa htail [evalPrim, valToWord, htailEq]
  have hpcL := (primCost_bool_le (.pair (.word cur) (.word x))).1
  have hpcT : primCost .tailWord (.word cur) = (x.length - (j + 1)) + 1 := by
    simp [primCost, evalPrim, valToWord, htailEq, valSize, zerosWord]
  have hcurLen : cur.length = x.length - j := List.length_replicate
  have hnn : n * (n + 2) = n * n + 2 * n := by rw [Nat.mul_add, Nat.mul_comm n 2]
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_left n (by omega)
  have hsq : n * n = n ^ 2 := (pow_two n).symm
  by_cases hcmp : wordToNat cur < wordToNat x
  · have hthen := runsIn_mkPair htail (runsIn_mkPair (rVE d2 1 (.word cur))
      (rVE d2 0 (encodeWordList ws)))
    soa hthen [List.append_nil]
    have hite := runsIn_ite (e := .mkPair (.prim .tailWord (.var 1)) (.var 0)) hlt (by
      so [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
    have hfull := let2 h0 h1 hite
    soa hfull [List.append_nil]
    refine ⟨_, [], runsIn_mono hfull ?_, ?_, by simp⟩
    · so [pcF, pcS, hpcT, valSize, zerosWord, List.length_replicate, hcurLen]
      co hpcL hwsSz hnn hn2 hsq
    · have hcmp' : wordToNat (zerosWord (x.length - j)) < wordToNat x := hcmp
      so [hwsNext, hcmp', ↓reduceIte]; rfl
  · have helse := runsIn_mkPair htail (rVE d2 0 (encodeWordList ws))
    soa helse [List.append_nil]
    have hite := runsIn_ite (t := .mkPair (.prim .tailWord (.var 1)) (.mkPair (.var 1) (.var 0)))
      hlt (by simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
        Bool.false_eq_true, ↓reduceIte]; exact helse)
    have hfull := let2 h0 h1 hite
    soa hfull [List.append_nil]
    refine ⟨_, [], runsIn_mono hfull ?_, ?_, by simp⟩
    · so [pcF, pcS, hpcT, valSize, zerosWord, List.length_replicate, hcurLen]
      co hpcL hwsSz hnn hn2 hsq
    · have hcmp' : ¬ wordToNat (zerosWord (x.length - j)) < wordToNat x := hcmp
      rw [hwsNext]; so [hcmp', ↓reduceIte]; rfl
private theorem tallyDep_valid : ValidDepSet tallyDep := by
  refine ⟨fun x y hy => ?_, fun x y hxy z hz => ?_, fun x => ?_, ⟨1, 1, fun x => ?_⟩, ?_⟩
  · soa hy [tallyDep, List.mem_filter, decide_eq_true_eq]; exact hy.2
  · soah hz [tallyDep, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    rcases hz with ⟨⟨m, hm, rfl⟩, hzy⟩
    have hlen := length_le_of_wordToNat_le hxy
    exact ⟨⟨m, by co hm hlen, rfl⟩, lt_of_lt_of_le hzy hxy⟩
  · unfold tallyDep
    refine (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {a b} hab => ?_)).filter _
    exact wordToNat_length_lt (by simp [zerosWord]; omega)
  · have hlen : (tallyDep x).length ≤ x.length := by
      unfold tallyDep; exact le_trans (List.length_filter_le _ _) (by simp)
    simp; omega
  · refine ⟨tallyDepProg, 120, 3, by simp [tallyDepProg, tallyDepStep, WordProg.isOracleFree], fun x => ?_⟩
    set n := x.length + 1
    have hcnt : RunsIn emptyOracle [.word x]
        (.mkPair (.prim .wordLenUnary (.var 0))
          (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal .nil)))
        (6 * n + 20)
        (.pair (.word (zerosWord x.length)) (.pair (.word (zerosWord x.length)) .nil)) [] := by
      have h1 := rp .wordLenUnary (rvE [.word x] 0 (v := .word x) rfl)
      have h2 := runsIn_mkPair h1 (rcE [.word x] .nil)
      have h3 := runsIn_mkPair h1 h2
      soa h3 [evalPrim, valToWord, List.append_nil]
      refine runsIn_mono h3 ?_
      so [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate]; omega
    set Bstep := 20 * n ^ 2 + 40
    rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (zerosWord (x.length - j))) (encodeWordList (tallySubList x j)))
      (fun _ => False) hcnt (by simp [tallySubList, encodeWordList])
      (fun j acc hj hinv => tallyDep_step_runs x j acc (by simpa [zerosWord] using hj) hinv)
      with ⟨accE, trE, hrep, hinvE, htrF⟩
    have htr : trE = [] := list_eq_nil_of_forall_false htrF
    subst htr
    have hlenX : (zerosWord x.length).length = x.length := List.length_replicate
    rw [hlenX] at hrep hinvE
    soa hinvE [Nat.sub_self]
    have hsubEnd : tallySubList x x.length = tallyDep x := by simp [tallySubList, tallyDep]
    rw [hsubEnd] at hinvE
    subst hinvE
    soa hrep [List.nil_append]
    have hsnd := rp .snd hrep
    soa hsnd [evalPrim]
    refine (runsIn_mono hsnd (B' := 120 * n ^ 3) ?_).eval
    have hszTD : valSize (encodeWordList (tallyDep x)) ≤ n * (n + 2) + 1 := by
      have h1 := valSize_encodeWordList_le (tallyDep x) x.length (fun w hw => by
        soa hw [tallyDep, List.mem_filter, List.mem_map, List.mem_range]
        rcases hw.1 with ⟨m, hm, rfl⟩; simp [zerosWord]; omega)
      have hlen : (tallyDep x).length ≤ n := le_trans (List.length_filter_le _ _) (by simp; omega)
      have h2 : (tallyDep x).length * (x.length + 2) ≤ n * (n + 2) := Nat.mul_le_mul hlen (by omega)
      co h1 h2
    rw [pcS]
    have h1 : n ≤ n ^ 3 := nat_le_pow (by omega) (by omega)
    have h2 : n * n ≤ n ^ 3 := nat_sq_le_pow (by omega) (by omega)
    have h3 : n * n ^ 2 = n ^ 3 := (pow_succ' n 2).symm
    have h4 : x.length * (20 * (x.length + 1) ^ 2 + 40 + 1) ≤ n * (Bstep + 1) :=
      Nat.mul_le_mul_right _ (by co)
    have h5 : n * (Bstep + 1) = 20 * (n * n ^ 2) + 41 * n := by
      rw [show Bstep + 1 = 20 * n ^ 2 + 41 by dsimp [Bstep], Nat.mul_add,
        Nat.mul_left_comm n 20, Nat.mul_comm n 41]
    have h6 : n * (n + 2) = n * n + 2 * n := by rw [Nat.mul_add, Nat.mul_comm n 2]
    co hszTD h1 h2 h3 h4 h5 h6
private def tallyMartStep : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.ite (.prim .ltWord (.mkPair (.var 1) (.var 3)))
        (.mkPair (.prim .tailWord (.var 1))
          (.ite (.query (.var 1))
            (.constVal (.rat 0))
            (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2))))))
        (.mkPair (.prim .tailWord (.var 1)) (.var 0))))
private def tallyMartProg : WordProg :=
  .prim .snd (.repeatW (.mkPair (.prim .wordLenUnary (.var 0))
    (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal (.rat 1)))) tallyMartStep)
private theorem tallyMart_qVal_ratSize (L : Lang) (x : Word) (j : ℕ) (hj : j ≤ x.length) :
    ratSize (((tallySubList x j).map (tMult L)).prod) ≤ 2 * (x.length + 1) + 6 := by
  have haux : ∀ (ws : List Word),
      (ws.map (tMult L)).prod = 0 ∨
      ∃ t ≤ ws.length, (ws.map (tMult L)).prod = (2 : ℚ) ^ t := by
    intro ws; induction ws with
    | nil => right; exact ⟨0, le_refl 0, by simp⟩
    | cons w ws ih =>
        so [tMult, List.map_cons, List.prod_cons, List.length_cons]
        cases hw : L w
        · so [Bool.false_eq_true, ↓reduceIte, hw]
          rcases ih with h0 | ⟨t, ht, hp⟩
          · left; rw [h0, mul_zero]
          · right; exact ⟨t + 1, by omega, by rw [hp, pow_succ']⟩
        · left; so [↓reduceIte, hw, zero_mul]
  refine le_trans (ratSize_le_ratMaxLog _) ?_
  rcases haux (tallySubList x j) with h0 | ⟨t, ht, hp⟩
  · rw [h0]; have := ratMaxLog_zero_le; omega
  · have hlen : (tallySubList x j).length ≤ j := by
      dso [tallySubList]; exact le_trans (List.length_filter_le _ _) (by simp)
    have htj : t ≤ x.length := le_trans ht (le_trans hlen hj)
    rw [hp]
    have h2t := ratMaxLog_two_pow_le t
    co h2t htj
private theorem tallyMart_step_runs (L : Lang) (x : Word) (j : ℕ) (acc : Val) (hj : j < x.length)
    (hacc : acc = .pair (.word (zerosWord (x.length - j)))
      (.rat (((tallySubList x j).map (tMult L)).prod))) :
    ∃ acc' tr', RunsIn L (acc :: [.word x]) tallyMartStep (18 * (x.length + 1) + 80) acc' tr' ∧
      acc' = .pair (.word (zerosWord (x.length - (j + 1))))
        (.rat (((tallySubList x (j + 1)).map (tMult L)).prod)) ∧
      ∀ q ∈ tr', q ∈ tallyDep x := by
  subst hacc
  set n := x.length + 1
  set cur := zerosWord (x.length - j)
  let qVal (k : ℕ) : ℚ := ((tallySubList x k).map (tMult L)).prod
  have htailEq : cur.tail = zerosWord (x.length - (j + 1)) := by
    have h1 : x.length - j = (x.length - (j + 1)) + 1 := by co hj
    simp [cur, zerosWord, h1]
  have hsubNext := tallySubList_succ x hj
  have hszQj : ratSize (qVal j) ≤ 2 * (x.length + 1) + 6 :=
    tallyMart_qVal_ratSize L x j (by co hj)
  have hszQj1 : ratSize (qVal (j + 1)) ≤ 2 * (x.length + 1) + 6 :=
    tallyMart_qVal_ratSize L x (j + 1) (by co hj)
  have hsz0 := ratSize_zero_le
  have hsz2 := ratSize_two_le
  set m0 : List Val := [.pair (.word cur) (.rat (qVal j)), .word x]
  have h0 := rp .fst (rV L m0 0 (.pair (.word cur) (.rat (qVal j))))
  soa h0 [evalPrim]
  set m1 : List Val := .word cur :: m0
  have h1 := rp .snd (rV L m1 1 (.pair (.word cur) (.rat (qVal j))))
  soa h1 [evalPrim]
  set m2 : List Val := .rat (qVal j) :: m1
  have hlt := rp2 .ltWord (rV L m2 1 (.word cur)) (rV L m2 3 (.word x))
  soa hlt [List.append_nil]
  have htail := rp .tailWord (rV L m2 1 (.word cur))
  soa htail [evalPrim, valToWord, htailEq]
  have hpcL := (primCost_bool_le (.pair (.word cur) (.word x))).1
  have hpcT : primCost .tailWord (.word cur) = (x.length - (j + 1)) + 1 := by
    simp [primCost, evalPrim, valToWord, htailEq, valSize, zerosWord]
  have hcurLen : cur.length = x.length - j := List.length_replicate
  by_cases hcmp : wordToNat cur < wordToNat x
  · have hcmp' : wordToNat (zerosWord (x.length - j)) < wordToNat x := hcmp
    have hqStep : qVal (j + 1) = if L cur then 0 else qVal j * 2 := by
      dso [qVal, tMult, cur]
      so [hsubNext, hcmp', ↓reduceIte, List.map_cons, List.prod_cons]
      cases hLc : L (zerosWord (x.length - j)) <;> simp [hLc, mul_comm]
    have hqry := runsIn_query (rV L m2 1 (.word cur))
    soa hqry [valToWord]
    have hbr : RunsIn L m2
        (if valIsTrue (boolVal (L cur)) then .constVal (.rat 0)
         else .prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2))))
        (4 * n + 26) (.rat (qVal (j + 1))) [] := by
      rw [hqStep]
      cases hLc : L cur with
      | true =>
          so [valIsTrue_boolVal, ↓reduceIte]
          exact runsIn_mono (rC L m2 (.rat 0)) (by simp [valSize]; co hsz0)
      | false =>
          so [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
          have hm := rp2 .ratMul (rV L m2 0 (.rat (qVal j))) (rC L m2 (.rat 2))
          soa hm [evalPrim, valToRat, List.append_nil]
          refine runsIn_mono hm ?_
          have hpcM : primCost .ratMul (.pair (.rat (qVal j)) (.rat 2)) = ratSize (qVal (j + 1)) := by
            rw [hqStep, hLc]; simp [primCost, evalPrim, valToRat, valSize]
          rw [hpcM]; so [valSize]; co hszQj hszQj1 hsz2
    have hiteQ := runsIn_ite hqry hbr
    have hthen := runsIn_mkPair htail hiteQ
    soa hthen [List.nil_append, List.append_nil]
    have hite := runsIn_ite (e := .mkPair (.prim .tailWord (.var 1)) (.var 0)) hlt (by
      so [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
    have hfull := let2 h0 h1 hite
    soa hfull [List.nil_append]
    refine ⟨_, [cur], runsIn_mono hfull ?_, rfl, fun q hq => ?_⟩
    · so [pcF, pcS, hpcT, valSize, zerosWord, List.length_replicate, hcurLen]
      co hpcL hszQj hszQj1 hj
    · soa hq [List.mem_singleton]; subst hq
      so [tallyDep, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨x.length - j - 1, by co hj, by dso [cur]; congr 1; co hj⟩, hcmp⟩
  · have hcmp' : ¬ wordToNat (zerosWord (x.length - j)) < wordToNat x := hcmp
    have hqStep : qVal (j + 1) = qVal j := by
      dso [qVal]; simp only [hsubNext, hcmp', ↓reduceIte]
    have helse := runsIn_mkPair htail (rV L m2 0 (.rat (qVal j)))
    soa helse [List.append_nil]
    have hite := runsIn_ite
      (t := .mkPair (.prim .tailWord (.var 1))
        (.ite (.query (.var 1)) (.constVal (.rat 0))
          (.prim .ratMul (.mkPair (.var 0) (.constVal (.rat 2))))))
      hlt (by simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
        Bool.false_eq_true, ↓reduceIte]; exact helse)
    have hfull := let2 h0 h1 hite
    soa hfull [List.append_nil]
    refine ⟨_, [], runsIn_mono hfull ?_, congrArg (Val.pair _) (congrArg Val.rat hqStep.symm), by simp⟩
    so [pcF, pcS, hpcT, valSize, zerosWord, List.length_replicate, hcurLen]
    co hpcL hszQj hj

/-- **Tally Languages Have `P`-Measure Zero (`hasPMeasureZero_tally`):**
Unconditionally, `{L | IsTally L}` has Allender–Strauss `P`-measure zero. -/
theorem hasPMeasureZero_tally : HasPMeasureZero {L : Lang | IsTally L} := by
  refine ⟨⟨tallyMart, isMartingale_tallyMart, tallyDep, tallyDep_valid, tallyMartProg, 160, 3, fun L x => ?_⟩,
    fun L hL B => ?_⟩
  · set n := x.length + 1
    have hsz1 := ratSize_one_le
    have hcnt : RunsIn L [.word x]
        (.mkPair (.prim .wordLenUnary (.var 0))
          (.mkPair (.prim .wordLenUnary (.var 0)) (.constVal (.rat 1))))
        (6 * n + 30)
        (.pair (.word (zerosWord x.length)) (.pair (.word (zerosWord x.length)) (.rat 1))) [] := by
      have h1 := rp .wordLenUnary (rv L [.word x] 0 (v := .word x) rfl)
      have h2 := runsIn_mkPair h1 (rC L [.word x] (.rat 1))
      have h3 := runsIn_mkPair h1 h2
      soa h3 [evalPrim, valToWord, List.append_nil]
      refine runsIn_mono h3 ?_
      so [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_replicate]
      co hsz1
    set Bstep := 18 * n + 80
    rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (zerosWord (x.length - j)))
        (.rat (((tallySubList x j).map (tMult L)).prod)))
      (fun q => q ∈ tallyDep x) hcnt (by simp [tallySubList])
      (fun j acc hj hinv => tallyMart_step_runs L x j acc (by simpa [zerosWord] using hj) hinv)
      with ⟨accE, trE, hrep, haccE, htrE⟩
    have hlenX : (zerosWord x.length).length = x.length := List.length_replicate
    rw [hlenX, List.nil_append] at hrep; rw [hlenX] at haccE
    have hqFin : ((tallySubList x x.length).map (tMult L)).prod =
        tallyMart (charPrefix L (wordToNat x)) := by
      rw [tallyMart_eq_prod_tallyDep]; dso [tallySubList, tallyDep]; simp
    rw [hqFin] at haccE; subst haccE
    have hsnd := rp .snd hrep
    soa hsnd [evalPrim]
    have hprogT : RunsIn L [.word x] tallyMartProg (160 * n ^ 3)
        (.rat (tallyMart (charPrefix L (wordToNat x)))) trE := by
      refine runsIn_mono hsnd ?_
      have hszFin : ratSize (tallyMart (charPrefix L (wordToNat x))) ≤ 2 * n + 6 := by
        rw [← hqFin]; exact tallyMart_qVal_ratSize L x x.length (le_refl _)
      so [pcS, valSize]
      have h1 : n ≤ n ^ 3 := nat_le_pow (by omega) (by omega)
      have h2 : n * n ≤ n ^ 3 := nat_sq_le_pow (by omega) (by omega)
      have h3 : x.length * (18 * (x.length + 1) + 80 + 1) ≤ n * (Bstep + 1) :=
        Nat.mul_le_mul_right _ (by co)
      have h4 : n * (Bstep + 1) = 18 * (n * n) + 81 * n := by
        rw [show Bstep + 1 = 18 * n + 81 by dsimp [Bstep],
          Nat.mul_add, Nat.mul_left_comm n 18 n, Nat.mul_comm n 81]
      clear * - hszFin h1 h2 h3 h4; dsimp only [n] at hszFin; omega
    rcases hprogT.eval with ⟨r, hr⟩
    exact ⟨trE, r, hr, htrE⟩
  · let t : ℕ := B.num.natAbs + 1
    have ht : B ≤ (2 : ℚ) ^ t := rat_le_two_pow_natAbs_succ B
    refine ⟨wordToNat (zerosWord (t + 1)), ?_⟩
    dsimp only
    rw [tallyMart_eq_prod_tallyDep]
    have htd : tallyDep (zerosWord (t + 1)) = (List.range t).map (fun m => zerosWord (m + 1)) := by
      unfold tallyDep
      have hlen : (zerosWord (t + 1)).length = t + 1 := List.length_replicate
      rw [hlen, List.range_succ, List.map_append, List.map_singleton, List.filter_append,
        List.filter_cons, List.filter_nil]
      have hnot : decide (wordToNat (zerosWord (t + 1)) < wordToNat (zerosWord (t + 1))) = false := by simp
      rw [hnot]; so [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [List.filter_eq_self]
      intro y hy
      rw [List.mem_map] at hy; rcases hy with ⟨m, hm, rfl⟩
      rw [decide_eq_true_eq]
      exact wordToNat_length_lt (by simp [zerosWord, List.mem_range.mp hm])
    rw [htd, List.map_map]
    have hfalse : ∀ m ∈ List.range t, (tMult L) (zerosWord (m + 1)) = 2 := by
      intro m _
      have hLm : L (zerosWord (m + 1)) = false := by
        cases hval : L (zerosWord (m + 1)) with
        | false => rfl
        | true =>
            have hmem : false ∈ zerosWord (m + 1) := by simp [zerosWord]
            exact absurd (hL (zerosWord (m + 1)) hval false hmem) (by decide)
      simp [hLm]
    have hmap : ((List.range t).map ((tMult L) ∘ fun m => zerosWord (m + 1))) =
        List.replicate t (2 : ℚ) := List.eq_replicate_iff.mpr ⟨by simp, fun q hq => by
      rcases List.mem_map.mp hq with ⟨m, hm, rfl⟩; exact hfalse m hm⟩
    rw [hmap, List.prod_replicate]
    exact ht
private theorem rat_half_add_three_halves : (1 / 2 : ℚ) + 3 / 2 = 2 := by
  rw [← add_div, div_eq_iff (ne_of_gt two_pos_q)]
  qdec (1 + 3 = 2 * 2)

/-- Helper: bit-size upper bound `ratMaxLog (3 / 2 : ℚ) ≤ 2` and `ratMaxLog (1 / 2 : ℚ) ≤ 2`. -/
private theorem ratMaxLog_three_halves : ratMaxLog (3 / 2 : ℚ) ≤ 2 ∧ ratMaxLog (1 / 2 : ℚ) ≤ 2 := by
  constructor
  · have h32 : (3 / 2 : ℚ) = Rat.divInt 3 2 := by
      rw [Rat.divInt_eq_div]; so [Int.cast_ofNat]
    have hnum : (3 / 2 : ℚ).num = 3 := by rw [h32]; decide
    have hden : (3 / 2 : ℚ).den = 2 := by rw [h32]; decide
    unfold ratMaxLog; rw [hnum, hden]; decide
  · simpa using ratMaxLog_half_pow 1
private theorem ratSize_half_le : ratSize (1 / 2 : ℚ) ≤ 6 :=
  le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_three_halves.2; omega)
private theorem ratSize_three_halves_le : ratSize (3 / 2 : ℚ) ≤ 6 :=
  le_trans (ratSize_le_ratMaxLog _) (by have := ratMaxLog_three_halves.1; omega)
private theorem runsIn_ite_half_three_halves (L : Lang) (env : List Val) (q : WordProg) {B : ℕ}
    {y : Word} {tr : List Word} (hqry : RunsIn L env (.query q) B (boolVal (L y)) tr) :
    RunsIn L env (.ite (.query q) (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2))))
      (B + 10 + 1) (.rat (if L y then 1 / 2 else 3 / 2)) tr := by
  have h := runsIn_ite hqry (by
    show RunsIn L env (if valIsTrue (boolVal (L y)) then .constVal (.rat (1 / 2)) else .constVal (.rat (3 / 2)))
      10 (.rat (if L y then 1 / 2 else 3 / 2)) []
    cases L y
    · so [valIsTrue_boolVal, Bool.false_eq_true, ↓reduceIte]
      exact runsIn_mono (rC L env (.rat (3 / 2))) (by have := ratSize_three_halves_le; so [valSize]; omega)
    · so [valIsTrue_boolVal, ↓reduceIte]
      exact runsIn_mono (rC L env (.rat (1 / 2))) (by have := ratSize_half_le; so [valSize]; omega))
  simpa only [List.append_nil] using h

/-- Helper: for `L` with at most `p` accepted strings inside a nodup list `ws` of length `≥ 4 * p + 2`,
the `(3/2, 1/2)` product over `ws` is at least `2`. -/
private theorem sparse_block_prod_ge_two (L : Lang) (ws : List Word) (p : ℕ)
    (hcnt : (ws.filter (fun y => L y)).length ≤ p)
    (hlen : 4 * p + 2 ≤ ws.length) :
    (2 : ℚ) ≤ (ws.map (sMult L)).prod := by
  have hpow : ∀ (xs : List Word),
      (xs.map (sMult L)).prod =
        (1 / 2 : ℚ) ^ (xs.filter (fun y => L y)).length *
        (3 / 2 : ℚ) ^ (xs.length - (xs.filter (fun y => L y)).length) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
        have hle := List.length_filter_le (fun y => L y) as
        so [sMult, List.map_cons, List.prod_cons, List.filter_cons, List.length_cons, ih]
        cases ha : L a
        · so [Bool.false_eq_true, ↓reduceIte]
          have hsub : as.length + 1 - (as.filter (fun y => L y)).length =
              (as.length - (as.filter (fun y => L y)).length) + 1 := by co hle
          rw [hsub, pow_succ', mul_left_comm]
        · so [↓reduceIte, List.length_cons]
          have hsub : as.length + 1 - ((as.filter (fun y => L y)).length + 1) =
              as.length - (as.filter (fun y => L y)).length := by co hle
          rw [hsub, pow_succ, ← mul_assoc, mul_comm ((1 / 2 : ℚ) ^ _), mul_assoc]
  rw [hpow ws]
  set k := (ws.filter (fun y => L y)).length
  have hrem : 3 * k + 2 ≤ ws.length - k := by co hcnt hlen
  have h1 : (3 / 2 : ℚ) ^ (3 * k + 2) ≤ (3 / 2 : ℚ) ^ (ws.length - k) :=
    pow_le_pow_right₀ three_halves_ge_one_q hrem
  have h1232 : (1 / 2 : ℚ) * (3 / 2 : ℚ) ^ 3 = (27 : ℚ) / 16 := by
    rw [div_pow, div_mul_div_comm, one_mul,
      show (3 : ℚ) ^ 3 = 27 by qdec (3 ^ 3 = 27),
      show (2 : ℚ) * 2 ^ 3 = 16 by qdec (2 * 2 ^ 3 = 16)]
  have h32sq : (3 / 2 : ℚ) ^ 2 = (9 : ℚ) / 4 := by
    rw [div_pow, show (3 : ℚ) ^ 2 = 9 by qdec (3 ^ 2 = 9),
      show (2 : ℚ) ^ 2 = 4 by qdec (2 ^ 2 = 4)]
  have h2 : (1 / 2 : ℚ) ^ k * (3 / 2 : ℚ) ^ (3 * k + 2) = (27 / 16 : ℚ) ^ k * (9 / 4 : ℚ) := by
    rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow, h1232, h32sq]
  have h3 : (1 : ℚ) ≤ (27 / 16 : ℚ) ^ k :=
    one_le_pow₀ ((one_le_div (by qdec (0 < 16))).mpr
      (by qdec (16 ≤ 27)))
  have h4 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ k := pow_nonneg half_nonneg_q _
  have h5 := le_trans (le_of_eq h2.symm) (mul_le_mul_of_nonneg_left h1 h4)
  have h94 : (2 : ℚ) ≤ 9 / 4 := (le_div_iff₀ four_pos_q).mpr (by qdec (2 * 4 ≤ 9))
  have h294 : (2 : ℚ) ≤ (27 / 16 : ℚ) ^ k * (9 / 4 : ℚ) := by
    simpa [one_mul] using mul_le_mul h3 h94 two_nonneg_q (le_trans zero_le_one h3)
  exact le_trans h294 h5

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
    unfold sparseMult; split_ifs
    · exact half_nonneg_q
    · exact three_halves_nonneg_q
    · exact zero_le_one
  have hsum : ∀ y, sparseMult c k N₀ y false + sparseMult c k N₀ y true = 2 := fun y => by
    by_cases h : y ∈ sparseBlock c k N₀ y.length
    · rw [sparseMult, sparseMult, ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
      so [Bool.false_eq_true, ↓reduceIte]; rw [add_comm]; exact rat_half_add_three_halves
    · rw [sparseMult, sparseMult, ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      qdec (1 + 1 = 2)
  refine ⟨fun w => ?_, fun w => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp [sparseMart]
    | append_singleton w b ih => rw [sparseMart_append_singleton]; exact mul_nonneg ih (hnn _ _)
  · rw [sparseMart_append_singleton, sparseMart_append_singleton, ← mul_add, hsum, mul_comm _ 2]

/-- Length and sorting invariants for `sparseBlock c k N₀ m` when `4 * c * (m + 2) ^ k + 2 ≤ 2 ^ m`. -/
private theorem sparseBlock_props {c k N₀ m : ℕ}
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t) :
    (∀ y ∈ sparseBlock c k N₀ m, y.length = m) ∧
    (sparseBlock c k N₀ m).Pairwise (fun u v => wordToNat u < wordToNat v) := by
  unfold sparseBlock
  by_cases hm : m < N₀
  · simp [hm]
  · so [hm, ↓reduceIte]
    have hfm : 4 * c * (m + 2) ^ k + 2 ≤ 2 ^ m := hfit m (by co hm)
    constructor
    · intro y hy
      rw [List.mem_map] at hy; rcases hy with ⟨j, hj, rfl⟩
      exact natToWord_shifted_len (List.mem_range.mp hj) hfm
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp fun {a b} hab => ?_
      simp [wordToNat_natToWord, hab]
private theorem sparseBlock_flatMap_pairwise {c k N₀ : ℕ}
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t) :
    ∀ M : ℕ, ((List.range M).flatMap (sparseBlock c k N₀)).Pairwise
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

/-- Closed-form product expression for `sparseMart c k N₀` along `sparseDep c k N₀ x`. -/
private theorem sparseMart_eq_prod_sparseDep {c k N₀ : ℕ}
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t) (L : Lang) (x : Word) :
    sparseMart c k N₀ (charPrefix L (wordToNat x)) =
      ((sparseDep c k N₀ x).map (sMult L)).prod := by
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
  have hnd2 : (sparseDep c k N₀ x).Pairwise (fun u v => wordToNat u < wordToNat v) :=
    (sparseBlock_flatMap_pairwise hfit (x.length + 1)).filter _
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
      exact ⟨⟨(natToWord i).length, by co hwle, hbl⟩, hlt⟩
    · rintro ⟨⟨m, hm, hbl⟩, hlt⟩
      have hwLen : w.length = m := (sparseBlock_props hfit).1 w hbl
      refine ⟨wordToNat w, ⟨hlt, ?_⟩, natToWord_wordToNat w⟩
      rw [natToWord_wordToNat, hwLen]; exact hbl
  have hlist := eq_of_pairwise_wordToNat_mem_iff hnd1 hnd2 hmem
  rw [← hlist, List.map_map]; rfl
private theorem sparse_fit_le (c k t : ℕ) :
    4 * c * (t + 2) ^ k + 2 ≤ (4 * c + 2) * 2 ^ k * (t + 1) ^ k := by
  have h2 : (t + 2) ^ k ≤ 2 ^ k * (t + 1) ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) k
  have hp1 : 1 ≤ 2 ^ k * (t + 1) ^ k :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  have h4 := Nat.mul_le_mul_left (4 * c) h2
  have hexp : (4 * c + 2) * 2 ^ k * (t + 1) ^ k =
      4 * c * (2 ^ k * (t + 1) ^ k) + 2 * (2 ^ k * (t + 1) ^ k) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (4 * c), Nat.mul_assoc 2]
  co hp1 h4 hexp
private def sparseDepStepIn : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.ite (.prim .ltWord (.mkPair (.var 1) (.var 6)))
        (.mkPair (.prim .nextW (.var 1))
          (.prim .mergeWordLists (.mkPair (.var 0) (.mkPair (.var 1) (.constVal .nil)))))
        (.mkPair (.prim .nextW (.var 1)) (.var 0))))
private def sparseDepStepOut (c k N₀ : ℕ) : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.ite (.prim .ltWord (.mkPair (.var 1) (.constVal (.word (zerosWord N₀)))))
        (.mkPair (.prim .consFalse (.var 1)) (.var 0))
        (.mkPair (.prim .consFalse (.var 1))
          (.prim .snd (.repeatW
            (.mkPair (.prim .consFalse (.prim .consFalse (.call (.var 1) (unaryPowProg (4 * c) k))))
              (.mkPair (.var 1) (.var 0))) sparseDepStepIn)))))
private def sparseDepProg (c k N₀ : ℕ) : WordProg :=
  .prim .snd (.repeatW (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
    (.mkPair (.constVal (.word [])) (.constVal .nil))) (sparseDepStepOut c k N₀))
private def sparsePrefixDep (c k N₀ : ℕ) (x : Word) (m : ℕ) : List Word :=
  ((List.range m).flatMap (sparseBlock c k N₀)).filter (fun y => decide (wordToNat y < wordToNat x))
private def sparseSubIn (c k N₀ : ℕ) (x : Word) (m j : ℕ) : List Word :=
  sparsePrefixDep c k N₀ x m ++
    (((List.range j).map (fun t => natToWord (2 ^ m - 1 + t))).filter
      (fun y => decide (wordToNat y < wordToNat x)))
private theorem sparseDep_stepIn_runs (c k N₀ : ℕ)
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t)
    (x : Word) (m : ℕ) (hm : m < x.length + 1) (hmN : ¬ m < N₀)
    (hcardDep : (sparseDep c k N₀ x).length ≤ (4 * c + 2) * 2 ^ k * (x.length + 1) ^ (k + 1))
    (d2 : List Val) (hd2_x : d2.getD 3 .nil = .word x) :
    let Mm := 4 * c * (m + 2) ^ k + 2
    let SzMax := (4 * c + 2) * 2 ^ k * (x.length + 1) ^ (k + 1) * (x.length + 1 + 2) + 1
    let BstepIn := 8 * SzMax + 12 * (x.length + 1) + 60
    ∀ j acc, j < Mm →
      acc = .pair (.word (natToWord (2 ^ m - 1 + j))) (encodeWordList (sparseSubIn c k N₀ x m j)) →
      ∃ acc' tr', RunsIn emptyOracle (acc :: d2) sparseDepStepIn BstepIn acc' tr' ∧
        acc' = .pair (.word (natToWord (2 ^ m - 1 + (j + 1))))
          (encodeWordList (sparseSubIn c k N₀ x m (j + 1))) ∧
        ∀ q ∈ tr', False := by
  intro Mm SzMax BstepIn j acc hj hacc
  subst hacc
  set n := x.length + 1
  have hflatPair := sparseBlock_flatMap_pairwise hfit
  have hsubPair : ∀ j' ≤ Mm, (sparseSubIn c k N₀ x m j').Pairwise (fun u v => wordToNat u < wordToNat v) := by
    intro j' hj'
    rw [sparseSubIn, List.pairwise_append]
    refine ⟨(hflatPair m).filter _, ?_, fun a ha b hb => ?_⟩
    · refine (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {u v} huv => by
        simp [wordToNat_natToWord, huv])).filter _
    · rw [sparsePrefixDep, List.mem_filter, List.mem_flatMap] at ha; rcases ha.1 with ⟨t, ht, hat⟩
      rw [List.mem_filter, List.mem_map] at hb; rcases hb.1 with ⟨u, hu, rfl⟩
      have haL := (sparseBlock_props hfit).1 a hat
      have hfm := hfit m (by co hmN)
      have huL := natToWord_shifted_len (lt_of_lt_of_le (List.mem_range.mp hu) hj') hfm
      exact wordToNat_length_lt (by rw [haL, huL]; exact List.mem_range.mp ht)
  have hsubSz : ∀ j' ≤ Mm, valSize (encodeWordList (sparseSubIn c k N₀ x m j')) ≤ SzMax := by
    intro j' hj'
    have hsubX : ∀ w ∈ sparseSubIn c k N₀ x m j', w ∈ sparseDep c k N₀ x := by
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · soah hw [sparsePrefixDep, sparseDep, List.mem_filter, List.mem_flatMap, List.mem_range]
        rcases hw with ⟨⟨t, ht, hwt⟩, hlt⟩; exact ⟨⟨t, by co ht hm, hwt⟩, hlt⟩
      · rw [List.mem_filter, List.mem_map] at hw
        rcases hw with ⟨⟨u, hu, rfl⟩, hlt⟩
        have hum : u < Mm := lt_of_lt_of_le (List.mem_range.mp hu) hj'
        so [sparseDep, List.mem_filter, List.mem_flatMap, List.mem_range]
        refine ⟨⟨m, hm, ?_⟩, hlt⟩
        so [sparseBlock, hmN, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨u, hum, rfl⟩
    have hnd : (sparseSubIn c k N₀ x m j').Nodup :=
      (hsubPair j' hj').imp (fun {u v} h => fun heq => lt_irrefl _ (heq ▸ h))
    have hlen : (sparseSubIn c k N₀ x m j').length ≤ (4 * c + 2) * 2 ^ k * n ^ (k + 1) :=
      le_trans (List.Subperm.length_le (List.subperm_of_subset hnd hsubX)) hcardDep
    have h1 := valSize_encodeWordList_le (sparseSubIn c k N₀ x m j') x.length (fun w hw =>
      length_le_of_wordToNat_le (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp (hsubX w hw)).2)))
    have h2 := Nat.mul_le_mul hlen (show x.length + 2 ≤ n + 2 by omega)
    dsimp only [SzMax, n] at h2 ⊢; co h1 h2
  set y := natToWord (2 ^ m - 1 + j)
  have hnextY : nextWord y = natToWord (2 ^ m - 1 + (j + 1)) := by
    simp [nextWord, y, wordToNat_natToWord, Nat.add_assoc]
  have hfm := hfit m (by co hmN)
  have hyLen : y.length = m := natToWord_shifted_len hj hfm
  have hnyLen : (natToWord (2 ^ m - 1 + (j + 1))).length ≤ n := by
    rw [← hnextY]; exact le_trans (nextWord_length_le y) (by co hyLen hm)
  have hszJ := hsubSz j (by co hj)
  have hszJ1 := hsubSz (j + 1) (by co hj)
  set r0 : List Val := .pair (.word y) (encodeWordList (sparseSubIn c k N₀ x m j)) :: d2
  have hi0 := rp .fst (rVE r0 0 (.pair (.word y) (encodeWordList (sparseSubIn c k N₀ x m j))))
  soa hi0 [evalPrim]
  set r1 : List Val := .word y :: r0
  have hi1 := rp .snd (rVE r1 1 (.pair (.word y) (encodeWordList (sparseSubIn c k N₀ x m j))))
  soa hi1 [evalPrim]
  set r2 : List Val := encodeWordList (sparseSubIn c k N₀ x m j) :: r1
  have hltX := rp2 .ltWord (rVE r2 1 (.word y))
    (rvE r2 6 (v := .word x) (by simpa [r2, r1, r0] using hd2_x))
  soa hltX [List.append_nil]
  have hnx := rp .nextW (rVE r2 1 (.word y))
  soa hnx [evalPrim, valToWord, hnextY]
  have hpcLX := (primCost_bool_le (.pair (.word y) (.word x))).1
  have hpcN : primCost .nextW (.word y) = (natToWord (2 ^ m - 1 + (j + 1))).length + 1 := by
    simp [primCost, evalPrim, valToWord, hnextY, valSize]
  by_cases hcmp : wordToNat y < wordToNat x
  · have hmrgEq : mergeSortedWords (sparseSubIn c k N₀ x m j) [y] = sparseSubIn c k N₀ x m (j + 1) := by
      refine eq_of_pairwise_wordToNat_mem_iff
        (mergeSortedWords_pairwise _ _ (hsubPair j (by co hj)) (List.pairwise_singleton _ _))
        (hsubPair (j + 1) (by co hj)) fun w => ?_
      rw [mem_mergeSortedWords]
      simp only [sparseSubIn, List.range_succ, List.map_append, List.map_singleton,
        List.filter_append, List.filter_cons, List.filter_nil, List.mem_append,
        List.mem_singleton, y, decide_eq_true hcmp, ↓reduceIte, or_assoc]
    have hmrg := rp2 .mergeWordLists (rVE r2 0 (encodeWordList (sparseSubIn c k N₀ x m j)))
      (runsIn_mkPair (rVE r2 1 (.word y)) (rcE r2 .nil))
    have hdec1 : decodeWordList (.pair (.word y) .nil) = [y] := rfl
    soa hmrg [evalPrim, decodeWordList_encodeWordList, hdec1, hmrgEq, List.append_nil]
    have hthen := runsIn_mkPair hnx hmrg
    soa hthen [List.append_nil]
    have hite := runsIn_ite (e := .mkPair (.prim .nextW (.var 1)) (.var 0)) hltX (by
      so [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
    have hfull := let2 hi0 hi1 hite
    soa hfull [List.append_nil]
    refine ⟨_, [], runsIn_mono hfull ?_, rfl, by simp⟩
    have hpcM : primCost .mergeWordLists
        (.pair (encodeWordList (sparseSubIn c k N₀ x m j)) (.pair (.word y) .nil)) =
        valSize (encodeWordList (sparseSubIn c k N₀ x m j)) + (y.length + 1 + 1 + 1) + 1 +
        valSize (encodeWordList (sparseSubIn c k N₀ x m (j + 1))) := by
      so [primCost, evalPrim, decodeWordList_encodeWordList, hdec1, hmrgEq, valSize]
    so [pcF, pcS, hpcN, hpcM, valSize, BstepIn]; co hyLen hnyLen hm hszJ hszJ1 hpcLX
  · have hsubEq : sparseSubIn c k N₀ x m (j + 1) = sparseSubIn c k N₀ x m j := by
      have hdecF : decide (wordToNat (natToWord (2 ^ m - 1 + j)) < wordToNat x) = false :=
        decide_eq_false hcmp
      simp only [sparseSubIn, List.range_succ, List.map_append, List.map_singleton,
        List.filter_append, List.filter_cons, List.filter_nil, hdecF, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
    have helse := runsIn_mkPair hnx (rVE r2 0 (encodeWordList (sparseSubIn c k N₀ x m j)))
    soa helse [List.append_nil]
    have hite := runsIn_ite
      (t := .mkPair (.prim .nextW (.var 1))
        (.prim .mergeWordLists (.mkPair (.var 0) (.mkPair (.var 1) (.constVal .nil))))) hltX (by
      simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
        Bool.false_eq_true, ↓reduceIte]; exact helse)
    have hfull := let2 hi0 hi1 hite
    soa hfull [List.append_nil]
    refine ⟨_, [], runsIn_mono hfull ?_, by rw [hsubEq], by simp⟩
    so [pcF, pcS, hpcN, valSize, BstepIn]; co hyLen hnyLen hm hszJ hpcLX
private theorem sparseDep_stepOut_runs (c k N₀ : ℕ)
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t)
    (hcardDep : ∀ w : Word, (sparseDep c k N₀ w).length ≤ (4 * c + 2) * 2 ^ k * (w.length + 1) ^ (k + 1))
    (x : Word) (m : ℕ) (acc : Val) (hm : m < x.length + 1)
    (hacc : acc = .pair (.word (zerosWord m)) (encodeWordList (sparsePrefixDep c k N₀ x m))) :
    let n := x.length + 1
    let Mmax := 4 * c * (x.length + 2) ^ k + 2
    let SzMax := (4 * c + 2) * 2 ^ k * n ^ (k + 1) * (n + 2) + 1
    let BstepIn := 8 * SzMax + 12 * n + 60
    let BstepOut := Mmax * (BstepIn + 1) + (4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) +
      6 * SzMax + 8 * Mmax + 4 * N₀ + 12 * n + 120
    ∃ acc' tr', RunsIn emptyOracle (acc :: [.word x]) (sparseDepStepOut c k N₀) BstepOut acc' tr' ∧
      acc' = .pair (.word (zerosWord (m + 1))) (encodeWordList (sparsePrefixDep c k N₀ x (m + 1))) ∧
      ∀ q ∈ tr', False := by
  intro n Mmax SzMax BstepIn BstepOut
  subst hacc
  have hflatPair := sparseBlock_flatMap_pairwise hfit
  have hprefSub : ∀ m' ≤ n, ∀ w ∈ sparsePrefixDep c k N₀ x m', w ∈ sparseDep c k N₀ x := by
    intro m' hm' w hw
    soah hw [sparsePrefixDep, sparseDep, List.mem_filter, List.mem_flatMap, List.mem_range]
    rcases hw with ⟨⟨t, ht, hwt⟩, hlt⟩; exact ⟨⟨t, by co ht hm', hwt⟩, hlt⟩
  have hprefSz : ∀ m' ≤ n, valSize (encodeWordList (sparsePrefixDep c k N₀ x m')) ≤ SzMax := by
    intro m' hm'
    have hnd : (sparsePrefixDep c k N₀ x m').Nodup :=
      ((hflatPair m').filter _).imp (fun {u v} h => fun heq => lt_irrefl _ (heq ▸ h))
    have hlen := le_trans (List.Subperm.length_le (List.subperm_of_subset hnd (hprefSub m' hm'))) (hcardDep x)
    have h1 := valSize_encodeWordList_le (sparsePrefixDep c k N₀ x m') x.length (fun w hw =>
      length_le_of_wordToNat_le (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hw).2)))
    have h2 := Nat.mul_le_mul hlen (show x.length + 2 ≤ n + 2 by omega)
    dsimp only [SzMax, n] at h2 ⊢; co h1 h2
  set d0 : List Val := [.pair (.word (zerosWord m)) (encodeWordList (sparsePrefixDep c k N₀ x m)), .word x]
  have ho0 := rp .fst (rVE d0 0 (.pair (.word (zerosWord m)) (encodeWordList (sparsePrefixDep c k N₀ x m))))
  soa ho0 [evalPrim]
  set d1 : List Val := .word (zerosWord m) :: d0
  have ho1 := rp .snd (rVE d1 1 (.pair (.word (zerosWord m)) (encodeWordList (sparsePrefixDep c k N₀ x m))))
  soa ho1 [evalPrim]
  set d2 : List Val := encodeWordList (sparsePrefixDep c k N₀ x m) :: d1
  have hltN := rp2 .ltWord (rVE d2 1 (.word (zerosWord m))) (rcE d2 (.word (zerosWord N₀)))
  soa hltN [List.append_nil]
  have hcf := rp .consFalse (rVE d2 1 (.word (zerosWord m)))
  have hzwM : false :: zerosWord m = zerosWord (m + 1) := rfl
  soa hcf [evalPrim, valToWord, hzwM]
  have hpcLN := (primCost_bool_le (.pair (.word (zerosWord m)) (.word (zerosWord N₀)))).1
  have hpcF : primCost .fst (.pair (.word (zerosWord m)) (encodeWordList (sparsePrefixDep c k N₀ x m))) = m + 1 := by
    simp [primCost, evalPrim, valSize, zerosWord]
  have hpcC : primCost .consFalse (.word (zerosWord m)) = m + 2 := by
    simp [primCost, evalPrim, valToWord, valSize, zerosWord]
  have hszPm := hprefSz m (by co hm)
  by_cases hmN : m < N₀
  · have hcmp := (zerosWord_lt_iff m N₀).mpr hmN
    have hprefEq : sparsePrefixDep c k N₀ x (m + 1) = sparsePrefixDep c k N₀ x m := by
      simp [sparsePrefixDep, List.range_succ, List.flatMap_append, sparseBlock, hmN]
    have hthen := runsIn_mkPair hcf (rVE d2 0 (encodeWordList (sparsePrefixDep c k N₀ x m)))
    soa hthen [List.append_nil]
    have hite := runsIn_ite
      (e := .mkPair (.prim .consFalse (.var 1))
        (.prim .snd (.repeatW
          (.mkPair (.prim .consFalse (.prim .consFalse (.call (.var 1) (unaryPowProg (4 * c) k))))
            (.mkPair (.var 1) (.var 0))) sparseDepStepIn))) hltN (by
      so [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]; exact hthen)
    have hfull := let2 ho0 ho1 hite
    soa hfull [List.append_nil]
    refine ⟨_, [], runsIn_mono hfull ?_, by rw [hprefEq], by simp⟩
    rw [hpcF, pcS, hpcC]
    soah hpcLN hszPm [valSize, zerosWord, List.length_replicate]
    dso [BstepOut, SzMax, Mmax]; co hm hmN hpcLN hszPm
  · have hcmp : ¬ wordToNat (zerosWord m) < wordToNat (zerosWord N₀) :=
      fun h => hmN ((zerosWord_lt_iff m N₀).mp h)
    set Mm := 4 * c * (m + 2) ^ k + 2
    have hMm_le : Mm ≤ Mmax :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by co hm) k)) 2
    rcases runsIn_unaryPowProg (4 * c) k (zerosWord m) with ⟨Bpow, hBpow, hrunPow⟩
    have hpowCall := runsIn_call (rVE d2 1 (.word (zerosWord m))) hrunPow
    have hlenZm : (zerosWord m).length = m := List.length_replicate
    rw [hlenZm] at hBpow hpowCall
    have hcntIn' := runsIn_mkPair (rp .consFalse (rp .consFalse hpowCall))
      (runsIn_mkPair (rVE d2 1 (.word (zerosWord m)))
        (rVE d2 0 (encodeWordList (sparsePrefixDep c k N₀ x m))))
    have hzwMm : false :: false :: zerosWord (4 * c * (m + 2) ^ k) = zerosWord Mm := rfl
    soa hcntIn' [evalPrim, valToWord, List.append_nil, hzwMm]
    have hinitEq : zerosWord m = natToWord (2 ^ m - 1 + 0) := by
      rw [Nat.add_zero, ← wordToNat_zerosWord m, natToWord_wordToNat]
    rcases runsIn_repeatW
      (fun j acc => acc = .pair (.word (natToWord (2 ^ m - 1 + j))) (encodeWordList (sparseSubIn c k N₀ x m j)))
      (fun _ => False) hcntIn' (by simp only [hinitEq, sparseSubIn, List.range_zero, List.map_nil,
        List.filter_nil, List.append_nil])
      (fun j acc hj hinv => sparseDep_stepIn_runs c k N₀ hfit x m hm hmN (hcardDep x) d2 rfl
        j acc (by simpa [zerosWord] using hj) hinv)
      with ⟨accIn, trIn, hrepIn, haccIn, htrInF⟩
    have htrIn : trIn = [] := list_eq_nil_of_forall_false htrInF
    subst htrIn
    have hlenMm : (zerosWord Mm).length = Mm := List.length_replicate
    rw [hlenMm, List.nil_append] at hrepIn; rw [hlenMm] at haccIn
    have hsubEnd : sparseSubIn c k N₀ x m Mm = sparsePrefixDep c k N₀ x (m + 1) := by
      dso [sparseSubIn, sparsePrefixDep]
      conv_rhs => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append]
      congr 1; so [sparseBlock, hmN, ↓reduceIte, Mm]
    rw [hsubEnd] at haccIn; subst haccIn
    have hsndIn := rp .snd hrepIn
    soa hsndIn [evalPrim]
    have helse := runsIn_mkPair hcf hsndIn
    soa helse [List.append_nil]
    have hite := runsIn_ite (t := .mkPair (.prim .consFalse (.var 1)) (.var 0)) hltN (by
      simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
        Bool.false_eq_true, ↓reduceIte]; exact helse)
    have hfull := let2 ho0 ho1 hite
    soa hfull [List.append_nil]
    refine ⟨_, [], runsIn_mono hfull ?_, rfl, by simp⟩
    have hszPm1 := hprefSz (m + 1) (by co hm)
    have hpcC1 : primCost .consFalse (.word (zerosWord (4 * c * (m + 2) ^ k))) = Mm := by
      simp [primCost, evalPrim, valToWord, valSize, zerosWord, Mm]
    have hpcC2 : primCost .consFalse (.word (false :: zerosWord (4 * c * (m + 2) ^ k))) = Mm + 1 := by
      simp [primCost, evalPrim, valToWord, valSize, zerosWord, Mm]
    have hpowMono : (m + 2) ^ (k + 1) ≤ (x.length + 2) ^ (k + 1) :=
      Nat.pow_le_pow_left (by co hm) _
    have hBpow' : Bpow ≤ (4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) + 20 :=
      le_trans hBpow (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpowMono) 20)
    have hmulMm : Mm * (BstepIn + 1) ≤ Mmax * (BstepIn + 1) := Nat.mul_le_mul_right _ hMm_le
    rw [hpcF, pcS, hpcC, hpcC1, hpcC2, pcS]
    soah hpcLN [valSize, zerosWord, List.length_replicate]
    dsimp only [BstepOut, BstepIn, SzMax, n] at hszPm hszPm1 hmulMm ⊢
    co hm hpcLN hszPm hszPm1 hBpow' hmulMm hMm_le
private theorem sparseDep_valid (c k N₀ : ℕ)
    (hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t)
    (hcardDep : ∀ w : Word, (sparseDep c k N₀ w).length ≤ (4 * c + 2) * 2 ^ k * (w.length + 1) ^ (k + 1)) :
    ValidDepSet (sparseDep c k N₀) := by
  have hflatPair := sparseBlock_flatMap_pairwise hfit
  refine ⟨fun x y hy => (List.mem_filter.mp hy).2 |> of_decide_eq_true,
    fun x y hxy z hz => ?_, fun x => (hflatPair (x.length + 1)).filter _,
    ⟨(4 * c + 2) * 2 ^ k, k + 1, hcardDep⟩, ?_⟩
  · soah hz [sparseDep, List.mem_filter, List.mem_flatMap, List.mem_range, decide_eq_true_eq]
    rcases hz with ⟨⟨m, hm, hzm⟩, hzy⟩
    have hlen := length_le_of_wordToNat_le hxy
    exact ⟨⟨m, by co hm hlen, hzm⟩, lt_of_lt_of_le hzy hxy⟩
  · set A := (4 * c + 2) * 2 ^ k
    set KD := 2 * k + 6
    set CD := 200 * (A * A + (4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) + N₀ + 10) + 400
    refine ⟨sparseDepProg c k N₀, CD, KD, by
      simp [sparseDepProg, sparseDepStepOut, sparseDepStepIn, WordProg.isOracleFree, unaryPowProg_isOracleFree],
      fun x => ?_⟩
    set n := x.length + 1
    set Mmax := 4 * c * (x.length + 2) ^ k + 2
    have hMmax : Mmax ≤ A * n ^ k := sparse_fit_le c k x.length
    have hcntD : RunsIn emptyOracle [.word x]
        (.mkPair (.prim .consFalse (.prim .wordLenUnary (.var 0)))
          (.mkPair (.constVal (.word [])) (.constVal .nil)))
        (4 * n + 20) (.pair (.word (zerosWord n)) (.pair (.word []) .nil)) [] := by
      have h1 := rp .consFalse (rp .wordLenUnary (rvE [.word x] 0 (v := .word x) rfl))
      have h2 := runsIn_mkPair h1 (runsIn_mkPair (rcE [.word x] (.word [])) (rcE [.word x] .nil))
      have hzw : false :: zerosWord x.length = zerosWord n := rfl
      soa h2 [evalPrim, valToWord, List.append_nil, hzw]
      refine runsIn_mono h2 ?_
      simp only [primCost, evalPrim, valToWord, valSize, zerosWord, List.length_cons,
        List.length_replicate, List.length_nil]; omega
    set SzMax := A * n ^ (k + 1) * (n + 2) + 1
    set BstepIn := 8 * SzMax + 12 * n + 60
    set BstepOut := Mmax * (BstepIn + 1) + (4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) +
      6 * SzMax + 8 * Mmax + 4 * N₀ + 12 * n + 120
    rcases runsIn_repeatW
      (fun m acc => acc = .pair (.word (zerosWord m)) (encodeWordList (sparsePrefixDep c k N₀ x m)))
      (fun _ => False) hcntD (by simp [sparsePrefixDep, encodeWordList, zerosWord])
      (fun m acc hm hinv => sparseDep_stepOut_runs c k N₀ hfit hcardDep x m acc
        (by simpa [zerosWord] using hm) hinv)
      with ⟨accEnd, trEnd, hrepEnd, haccEnd, htrEndF⟩
    have htrEnd : trEnd = [] := list_eq_nil_of_forall_false htrEndF
    subst htrEnd
    have hlenN : (zerosWord n).length = n := List.length_replicate
    rw [hlenN, List.nil_append] at hrepEnd; rw [hlenN] at haccEnd
    have hprefFin : sparsePrefixDep c k N₀ x n = sparseDep c k N₀ x := rfl
    rw [hprefFin] at haccEnd; subst haccEnd
    have hsndEnd := rp .snd hrepEnd
    soa hsndEnd [evalPrim]
    have hszFin : valSize (encodeWordList (sparseDep c k N₀ x)) ≤ SzMax := by
      have h1 := valSize_encodeWordList_le (sparseDep c k N₀ x) x.length (fun w hw =>
        length_le_of_wordToNat_le (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hw).2)))
      have h2 := Nat.mul_le_mul (hcardDep x) (show x.length + 2 ≤ n + 2 by omega)
      dsimp only [SzMax, n] at h2 ⊢; co h1 h2
    have hsndEnd' : RunsIn emptyOracle [.word x] (sparseDepProg c k N₀)
        (4 * n + 20 + n * (BstepOut + 1) + 2 +
          valSize (encodeWordList (sparseDep c k N₀ x)) + 1)
        (encodeWordList (sparseDep c k N₀ x)) [] := hsndEnd
    refine (runsIn_mono hsndEnd' (B' := CD * n ^ KD) ?_).eval
    have hA1 : 1 ≤ A := by dso [A]; exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have hSzLe : SzMax ≤ 4 * A * n ^ (k + 2) := sparse_szMax_le hA1 (by clear * -; dsimp [n]; omega)
    have hBstepInLe : BstepIn + 1 ≤ 32 * A * n ^ (k + 2) + 73 * n := by
      have h8 : 8 * (4 * A * n ^ (k + 2)) = 32 * A * n ^ (k + 2) := by
        rw [← Nat.mul_assoc 8 (4 * A), ← Nat.mul_assoc 8 4 A]
      have h8Sz := Nat.mul_le_mul_left 8 hSzLe
      dso [BstepIn]; co h8 h8Sz
    have hMB : Mmax * (BstepIn + 1) ≤ 32 * (A * A * n ^ (2 * k + 2)) + 73 * (A * n ^ (k + 1)) := by
      have h1 := Nat.mul_le_mul hMmax hBstepInLe
      have hexp : (A * n ^ k) * (32 * A * n ^ (k + 2) + 73 * n) =
          32 * (A * A * (n ^ k * n ^ (k + 2))) + 73 * (A * (n ^ k * n)) := by
        rw [Nat.mul_add, Nat.mul_mul_mul_comm, Nat.mul_left_comm A 32 A, Nat.mul_assoc 32 (A * A),
          Nat.mul_mul_mul_comm A (n ^ k) 73 n, Nat.mul_comm A 73, Nat.mul_assoc 73 A]
      rw [hexp, ← pow_add, ← pow_succ, show k + (k + 2) = 2 * k + 2 by omega] at h1
      exact h1
    have h2n : (x.length + 2) ^ (k + 1) ≤ 2 ^ (k + 1) * n ^ (k + 1) := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have hnk1 : n ^ (k + 1) * n ≤ n ^ KD := nat_pow_succ_le (by omega) (by omega)
    have hnk2 : n ^ (k + 2) * n ≤ n ^ KD := nat_pow_succ_le (by omega) (by omega)
    have hn2k2 : n ^ (2 * k + 2) * n ≤ n ^ KD := nat_pow_succ_le (by omega) (by omega)
    have hn1 : 1 ≤ n ^ KD := Nat.one_le_pow _ _ (by omega)
    have hnL : n ≤ n ^ KD := nat_le_pow (by omega) (by omega)
    have hn2L : n * n ≤ n ^ KD := nat_sq_le_pow (by omega) (by omega)
    have hAA : A ≤ A * A := Nat.le_mul_of_pos_left A hA1
    have hCD0 : CD = 200 * (A * A) +
        200 * ((4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1)) + 200 * N₀ + 2400 := by
      clear * -; dsimp [CD]; omega
    have hCD : CD * n ^ KD = 200 * (A * A * n ^ KD) +
        200 * ((4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) * n ^ KD) +
        200 * (N₀ * n ^ KD) + 2400 * n ^ KD := by
      rw [hCD0, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc 200, Nat.mul_assoc 200, Nat.mul_assoc 200]
    have hT1 : n * (Mmax * (BstepIn + 1)) ≤ 32 * (A * A * n ^ KD) + 73 * (A * n ^ KD) := by
      have h1 := Nat.mul_le_mul_left n hMB
      rw [Nat.mul_add n (32 * _), Nat.mul_left_comm n 32, Nat.mul_left_comm n (A * A),
        Nat.mul_comm n (n ^ (2 * k + 2)), Nat.mul_left_comm n 73, Nat.mul_left_comm n A,
        Nat.mul_comm n (n ^ (k + 1))] at h1
      exact le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn2k2))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnk1)))
    have hT2 : n * ((4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1)) ≤
        (4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) * n ^ KD := by
      have h1 := Nat.mul_le_mul_left n (Nat.mul_le_mul_left ((4 * c + 1) * (40 * (k + 1))) h2n)
      have h2 : n * ((4 * c + 1) * (40 * (k + 1)) * (2 ^ (k + 1) * n ^ (k + 1))) =
          (4 * c + 1) * (40 * (k + 1)) * 2 ^ (k + 1) * (n ^ (k + 1) * n) := by
        rw [Nat.mul_left_comm n ((4 * c + 1) * (40 * (k + 1))), Nat.mul_left_comm n (2 ^ (k + 1)),
          Nat.mul_comm n (n ^ (k + 1)), ← Nat.mul_assoc ((4 * c + 1) * (40 * (k + 1))) (2 ^ (k + 1))]
      exact le_trans (le_trans h1 (le_of_eq h2)) (Nat.mul_le_mul_left _ hnk1)
    have hT3 : n * SzMax ≤ 4 * (A * A * n ^ KD) := by
      have h1 := Nat.mul_le_mul_left n hSzLe
      rw [Nat.mul_left_comm n (4 * A), Nat.mul_comm n (n ^ (k + 2)), Nat.mul_assoc 4 A] at h1
      exact le_trans h1 (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hAA hnk2))
    have hT4 : n * Mmax ≤ A * A * n ^ KD := by
      have h1 := Nat.mul_le_mul_left n hMmax
      rw [Nat.mul_left_comm n A, Nat.mul_comm n (n ^ k), ← pow_succ] at h1
      exact le_trans h1 (Nat.mul_le_mul hAA (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hnk1))
    have hT5 : n * N₀ ≤ N₀ * n ^ KD := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left N₀ hnL
    have hSzFin' : SzMax ≤ 4 * (A * A * n ^ KD) :=
      le_trans (Nat.le_mul_of_pos_left SzMax (by omega)) hT3
    have hB0 : BstepOut + 1 = Mmax * (BstepIn + 1) +
        (4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1) +
        6 * SzMax + 8 * Mmax + 4 * N₀ + 12 * n + 121 := by dsimp [BstepOut]
    have hOutExp : n * (BstepOut + 1) = n * (Mmax * (BstepIn + 1)) +
        n * ((4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1)) +
        6 * (n * SzMax) + 8 * (n * Mmax) + 4 * (n * N₀) + 12 * (n * n) + 121 * n := by
      rw [hB0, Nat.mul_add n _ 121, Nat.mul_add n _ (12 * n), Nat.mul_add n _ (4 * N₀),
        Nat.mul_add n _ (8 * Mmax), Nat.mul_add n _ (6 * SzMax),
        Nat.mul_add n _ ((4 * c + 1) * (40 * (k + 1)) * (x.length + 2) ^ (k + 1)),
        Nat.mul_left_comm n 6, Nat.mul_left_comm n 8, Nat.mul_left_comm n 4,
        Nat.mul_left_comm n 12, Nat.mul_comm n 121]
    have hAnK : A * n ^ KD ≤ A * A * n ^ KD := Nat.mul_le_mul_right _ hAA
    co hszFin hT1 hT2 hT3 hT4 hT5 hSzFin' hOutExp hAnK hCD hn1 hnL hn2L
private def sparseMartStepFold : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.mkPair (.prim .snd (.var 1))
        (.prim .ratMul (.mkPair (.var 0)
          (.ite (.query (.prim .fst (.var 1)))
            (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2))))))))
private def sparseMartProg (pD : WordProg) : WordProg :=
  .letIn pD
    (.prim .snd (.repeatW (.mkPair (.prim .listLenUnary (.var 0))
      (.mkPair (.var 0) (.constVal (.rat 1)))) sparseMartStepFold))
private theorem sparseMart_qPref_ratMaxLog (L : Lang) (ws : List Word) :
    ∀ j ≤ ws.length, ratMaxLog (((ws.take j).map (sMult L)).prod) ≤ 4 * j + 1 := by
  intro j hj; induction j with
  | zero => simp [ratMaxLog]; decide
  | succ t ih =>
      have iht := ih (by co hj)
      have hstepQ : ((ws.take (t + 1)).map (sMult L)).prod =
          ((ws.take t).map (sMult L)).prod *
            (if L ws[t] then (1 / 2 : ℚ) else 3 / 2) := by
        rw [List.take_succ_eq_append_getElem (by co hj), List.map_append,
          List.map_singleton, List.prod_append, List.prod_singleton]
      rw [hstepQ]
      have hm := ratMaxLog_mul_le (((ws.take t).map (sMult L)).prod)
        (if L ws[t] then (1 / 2 : ℚ) else 3 / 2)
      have hmf : ratMaxLog (if L ws[t] then (1 / 2 : ℚ) else 3 / 2) ≤ 2 := by
        cases L ws[t]
        · simpa using ratMaxLog_three_halves.1
        · simpa using ratMaxLog_three_halves.2
      co iht hm hmf
private theorem sparseMart_stepFold_runs (L : Lang) (x : Word) (depX : List Word)
    (hdepW : ∀ w ∈ depX, w.length ≤ x.length) (SzMax : ℕ)
    (hszDrop : ∀ j ≤ depX.length, valSize (encodeWordList (depX.drop j)) ≤ SzMax)
    (envD : List Val) :
    let BstepF := 4 * SzMax + 32 * depX.length + 4 * (x.length + 1) + 80
    ∀ j acc, j < depX.length →
      acc = .pair (encodeWordList (depX.drop j))
        (.rat (((depX.take j).map (sMult L)).prod)) →
      ∃ acc' tr', RunsIn L (acc :: envD) sparseMartStepFold BstepF acc' tr' ∧
        acc' = .pair (encodeWordList (depX.drop (j + 1)))
          (.rat (((depX.take (j + 1)).map (sMult L)).prod)) ∧
        ∀ q ∈ tr', q ∈ depX := by
  intro BstepF j acc hj hacc
  subst hacc
  let qPref (k' : ℕ) : ℚ := ((depX.take k').map (sMult L)).prod
  have hdrop : depX.drop j = depX[j] :: depX.drop (j + 1) := List.drop_eq_getElem_cons hj
  set y := depX[j]
  have hyMem : y ∈ depX := List.getElem_mem hj
  have hyLen : y.length ≤ x.length := hdepW y hyMem
  have hszD0 := hszDrop j (by co hj)
  have hszD1 := hszDrop (j + 1) (by co hj)
  have hszQj : ratSize (qPref j) ≤ 8 * depX.length + 4 := by
    dso [qPref]
    exact le_trans (ratSize_le_ratMaxLog _)
      (by have := sparseMart_qPref_ratMaxLog L depX j (by co hj); co this hj)
  have hszQj1 : ratSize (qPref (j + 1)) ≤ 8 * depX.length + 4 := by
    dso [qPref]
    exact le_trans (ratSize_le_ratMaxLog _)
      (by have := sparseMart_qPref_ratMaxLog L depX (j + 1) (by co hj); co this hj)
  have hqStep : qPref j * (if L y then (1 / 2 : ℚ) else 3 / 2) = qPref (j + 1) := by
    dso [qPref, y]
    rw [List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
  have hszHalf := ratSize_half_le
  have hsz32 := ratSize_three_halves_le
  set f0 : List Val := .pair (encodeWordList (depX.drop j)) (.rat (qPref j)) :: envD
  have hf0 := rp .fst (rV L f0 0 (.pair (encodeWordList (depX.drop j)) (.rat (qPref j))))
  soa hf0 [evalPrim]
  set f1 : List Val := encodeWordList (depX.drop j) :: f0
  have hf1 := rp .snd (rV L f1 1 (.pair (encodeWordList (depX.drop j)) (.rat (qPref j))))
  soa hf1 [evalPrim]
  set f2 : List Val := .rat (qPref j) :: f1
  have hsndD : RunsIn L f2 (.prim .snd (.var 1))
      (1 + primCost .snd (encodeWordList (depX.drop j)) + 1)
      (encodeWordList (depX.drop (j + 1))) [] := by
    have h := rp .snd (rV L f2 1 (encodeWordList (depX.drop j)))
    have hev : evalPrim .snd (encodeWordList (depX.drop j)) = encodeWordList (depX.drop (j + 1)) := by
      rw [hdrop]; rfl
    rwa [hev] at h
  have hfstY : RunsIn L f2 (.prim .fst (.var 1))
      (1 + primCost .fst (encodeWordList (depX.drop j)) + 1) (.word y) [] := by
    have h := rp .fst (rV L f2 1 (encodeWordList (depX.drop j)))
    have hev : evalPrim .fst (encodeWordList (depX.drop j)) = .word y := by rw [hdrop]; rfl
    rwa [hev] at h
  have hqry := runsIn_query hfstY
  soa hqry [valToWord, List.nil_append]
  have hite := runsIn_ite_half_three_halves L f2 (.prim .fst (.var 1)) hqry
  have hmul := rp2 .ratMul (rV L f2 0 (.rat (qPref j))) hite
  soa hmul [evalPrim, valToRat, hqStep, List.nil_append]
  have hout := runsIn_mkPair hsndD hmul
  have hfull := let2 hf0 hf1 hout
  soa hfull [List.nil_append]
  refine ⟨_, [y], runsIn_mono hfull ?_, rfl,
    fun q hq => by soa hq [List.mem_singleton]; subst hq; exact hyMem⟩
  have hpcM : primCost .ratMul (.pair (.rat (qPref j)) (.rat (if L y then 1 / 2 else 3 / 2))) =
      ratSize (qPref (j + 1)) := by
    so [primCost, evalPrim, valToRat, hqStep, valSize]
  have hszM : ratSize (if L y then (1 / 2 : ℚ) else 3 / 2) ≤ 6 := by cases L y <;> assumption
  rw [pcF, pcS, hdrop]
  so [encodeWordList, pcF, pcS, hpcM, valSize, BstepF]; co hszD0 hszD1 hszQj hszQj1 hszM hyLen

/-- **Fixed-Polynomial Sparse Classes Have `P`-Measure Zero (`hasPMeasureZero_sparseWith`):**
For every fixed polynomial bound `p(n) = c * (n + 1) ^ k`, `{L | IsSparseWith p L}` has
Allender–Strauss `P`-measure zero. -/
theorem hasPMeasureZero_sparseWith (c k : ℕ) :
    HasPMeasureZero {L : Lang | IsSparseWith (fun n => c * (n + 1) ^ k) L} := by
  rcases poly_eventually_le_two_pow ((4 * c + 2) * 2 ^ k) k with ⟨N₀, hN₀⟩
  have hfit : ∀ t ≥ N₀, 4 * c * (t + 2) ^ k + 2 ≤ 2 ^ t := fun t ht =>
    le_trans (sparse_fit_le c k t) (hN₀ t ht)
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
              M * (4 * c * (M + 2) ^ k + 2) + (4 * c * (M + 2) ^ k + 2) := Nat.succ_mul _ _
          have hM2 : M + 1 + 1 = M + 2 := by omega
          rw [hM2]; co hbl hih hmul
    have h1 : (sparseDep c k N₀ x).length ≤ (x.length + 1) * (4 * c * (x.length + 2) ^ k + 2) :=
      le_trans (List.length_filter_le _ _) (hlenF (x.length + 1))
    have h2 := Nat.mul_le_mul_left (x.length + 1) (sparse_fit_le c k x.length)
    have h3 : (x.length + 1) * ((4 * c + 2) * 2 ^ k * (x.length + 1) ^ k) =
        (4 * c + 2) * 2 ^ k * (x.length + 1) ^ (k + 1) := by
      rw [Nat.mul_left_comm, ← pow_succ']
    exact le_trans h1 (h3 ▸ h2)
  have hvalidDep : ValidDepSet (sparseDep c k N₀) := sparseDep_valid c k N₀ hfit hcardDep
  rcases hvalidDep.poly_comp with ⟨pD, cD, kD, hofD, hpD⟩
  set A := (4 * c + 2) * 2 ^ k
  set KM := max kD (2 * k + 6)
  set CM := 200 * (cD + A * A + 10) + 400
  refine ⟨⟨sparseMart c k N₀, isMartingale_sparseMart c k N₀, sparseDep c k N₀, hvalidDep,
    sparseMartProg pD, CM, KM, fun L x => ?_⟩, fun L hL B => ?_⟩
  · set n := x.length + 1
    set depX := sparseDep c k N₀ x
    have hdepLen : depX.length ≤ A * n ^ (k + 1) := hcardDep x
    have hdepW : ∀ w ∈ depX, w.length ≤ x.length := fun w hw =>
      length_le_of_wordToNat_le (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hw).2))
    set SzMax := A * n ^ (k + 1) * (n + 2) + 1
    have hszDrop : ∀ j ≤ depX.length, valSize (encodeWordList (depX.drop j)) ≤ SzMax := by
      intro j _
      have h1 := valSize_encodeWordList_le (depX.drop j) x.length (fun w hw => hdepW w (List.mem_of_mem_drop hw))
      have hlenD : (depX.drop j).length ≤ depX.length := by simp
      have h2 := Nat.mul_le_mul (le_trans hlenD hdepLen) (show x.length + 2 ≤ n + 2 by omega)
      dsimp only [SzMax, n] at h2 ⊢; co h1 h2
    have hszDep : valSize (encodeWordList depX) ≤ SzMax := by simpa using hszDrop 0 (Nat.zero_le _)
    rcases hpD x with ⟨rD, hrD⟩
    have hpD_L : RunsIn L [.word x] pD (cD * n ^ kD) (encodeWordList depX) [] :=
      runsIn_of_eval (evalProg_oracleFree_indep hofD emptyOracle L _ _ hrD)
    have hpairLen : pairListLen (encodeWordList depX) = depX.length := by
      induction depX with | nil => rfl | cons _ _ ih => simp [encodeWordList, pairListLen, ih]
    have hsz1 := ratSize_one_le
    set envD : List Val := [encodeWordList depX, .word x]
    have hcntF := runsIn_mkPair
      (rp .listLenUnary (rV L envD 0 (encodeWordList depX)))
      (runsIn_mkPair (rV L envD 0 (encodeWordList depX)) (rC L envD (.rat 1)))
    soa hcntF [evalPrim, hpairLen, List.append_nil]
    set BstepF := 4 * SzMax + 32 * depX.length + 4 * n + 80
    rcases runsIn_repeatW
      (fun j acc => acc = .pair (encodeWordList (depX.drop j))
        (.rat (((depX.take j).map (sMult L)).prod)))
      (fun q => q ∈ depX) hcntF (by simp)
      (fun j acc hj hinv => sparseMart_stepFold_runs L x depX hdepW SzMax hszDrop envD j acc
        (by simpa [zerosWord] using hj) hinv)
      with ⟨accE, trE, hrepE, haccE, htrE⟩
    have hlenD : (zerosWord depX.length).length = depX.length := List.length_replicate
    rw [hlenD, List.nil_append] at hrepE; rw [hlenD] at haccE
    have hqFin : ((depX.take depX.length).map (sMult L)).prod =
        sparseMart c k N₀ (charPrefix L (wordToNat x)) := by
      rw [sparseMart_eq_prod_sparseDep hfit]; dso [depX]; rw [List.take_length]
    rw [hqFin] at haccE; subst haccE
    have hsndE := rp .snd hrepE
    soa hsndE [evalPrim]
    have hprog := runsIn_letIn hpD_L hsndE
    soa hprog [List.nil_append]
    have hprog' : RunsIn L [.word x] (sparseMartProg pD)
        (cD * n ^ kD + (1 + primCost .listLenUnary (encodeWordList depX) + 1 +
          (1 + (valSize (.rat 1) + 1) + valSize (.pair (encodeWordList depX) (.rat 1)) + 1) +
          valSize (.pair (.word (zerosWord depX.length)) (.pair (encodeWordList depX) (.rat 1))) + 1 +
          depX.length * (BstepF + 1) + 2 +
          ratSize (sparseMart c k N₀ (charPrefix L (wordToNat x))) + 1) + 1)
        (.rat (sparseMart c k N₀ (charPrefix L (wordToNat x)))) trE := hprog
    have hprogM : RunsIn L [.word x] (sparseMartProg pD) (CM * n ^ KM)
        (.rat (sparseMart c k N₀ (charPrefix L (wordToNat x)))) trE := by
      refine runsIn_mono hprog' ?_
      have hszFin : ratSize (sparseMart c k N₀ (charPrefix L (wordToNat x))) ≤ 8 * depX.length + 4 := by
        rw [← hqFin]
        exact le_trans (ratSize_le_ratMaxLog _)
          (by have := sparseMart_qPref_ratMaxLog L depX depX.length (le_refl _); omega)
      have hA1 : 1 ≤ A := by dso [A]; exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
      have hAA : A ≤ A * A := Nat.le_mul_of_pos_left A hA1
      have hSzLe : SzMax ≤ 4 * A * n ^ (k + 2) := sparse_szMax_le hA1 (by clear * -; dsimp [n]; omega)
      have hpowKM : ∀ e, e ≤ 2 * k + 6 → n ^ e ≤ n ^ KM := fun e he =>
        Nat.pow_le_pow_right (by omega) (le_trans he (le_max_right kD (2 * k + 6)))
      have hnkD : n ^ kD ≤ n ^ KM := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hn1 : 1 ≤ n ^ KM := Nat.one_le_pow _ _ (by omega)
      have hnL : n ≤ n ^ KM := nat_le_pow (by omega) (le_trans (by omega) (le_max_right kD (2 * k + 6)))
      have hnk1 : n ^ (k + 1) ≤ n ^ KM := hpowKM _ (by omega)
      have hnk2 : n ^ (k + 2) ≤ n ^ KM := hpowKM _ (by omega)
      have hn2k3 : n ^ (2 * k + 3) ≤ n ^ KM := hpowKM _ (by omega)
      have hdepKM : depX.length ≤ A * A * n ^ KM := le_trans hdepLen (Nat.mul_le_mul hAA hnk1)
      have hSzKM : SzMax ≤ 4 * (A * A * n ^ KM) := by
        rw [Nat.mul_assoc 4 A] at hSzLe
        exact le_trans hSzLe (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hAA hnk2))
      have hDSz : depX.length * SzMax ≤ 4 * (A * A * n ^ KM) := by
        have h1 := Nat.mul_le_mul hdepLen hSzLe
        have h2 : (A * n ^ (k + 1)) * (4 * A * n ^ (k + 2)) =
            4 * (A * A * (n ^ (k + 1) * n ^ (k + 2))) := by
          rw [Nat.mul_mul_mul_comm, Nat.mul_left_comm A 4 A, Nat.mul_assoc 4 (A * A)]
        rw [h2, ← pow_add, show (k + 1) + (k + 2) = 2 * k + 3 by omega] at h1
        exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn2k3))
      have hDD : depX.length * depX.length ≤ A * A * n ^ KM := by
        have h1 := Nat.mul_le_mul hdepLen hdepLen
        rw [Nat.mul_mul_mul_comm, ← pow_add, show (k + 1) + (k + 1) = 2 * k + 2 by omega] at h1
        exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (le_trans (by omega) (le_max_right kD (2 * k + 6)))))
      have hDn : depX.length * n ≤ A * A * n ^ KM := by
        have h1 := Nat.mul_le_mul_right n hdepLen
        rw [Nat.mul_assoc A, ← pow_succ] at h1
        exact le_trans h1 (Nat.mul_le_mul hAA hnk2)
      have hB0 : BstepF + 1 = 4 * SzMax + 32 * depX.length + 4 * n + 81 := by dsimp [BstepF]
      have hStepExp : depX.length * (BstepF + 1) = 4 * (depX.length * SzMax) +
          32 * (depX.length * depX.length) + 4 * (depX.length * n) + 81 * depX.length := by
        rw [hB0, Nat.mul_add depX.length _ 81, Nat.mul_add depX.length _ (4 * n),
          Nat.mul_add depX.length _ (32 * depX.length),
          Nat.mul_left_comm depX.length 4 SzMax, Nat.mul_left_comm depX.length 32 depX.length,
          Nat.mul_left_comm depX.length 4 n, Nat.mul_comm depX.length 81]
      have hcDK : cD * n ^ kD ≤ cD * n ^ KM := Nat.mul_le_mul_left cD hnkD
      have hCM0 : CM = 200 * cD + 200 * (A * A) + 2400 := by clear * -; dsimp [CM]; omega
      have hCM : CM * n ^ KM = 200 * (cD * n ^ KM) + 200 * (A * A * n ^ KM) + 2400 * n ^ KM := by
        rw [hCM0, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 200, Nat.mul_assoc 200]
      have hpcL : primCost .listLenUnary (encodeWordList depX) =
          valSize (encodeWordList depX) + depX.length + 1 := by
        so [primCost, evalPrim, hpairLen, valSize, zerosWord, List.length_replicate]; omega
      rw [hpcL]
      so [valSize, zerosWord, List.length_replicate]
      co hszDep hsz1 hszFin hdepKM hSzKM hDSz hDD hDn hStepExp hcDK hCM hn1 hnL
    rcases hprogM.eval with ⟨r, hr⟩
    exact ⟨trE, r, hr, htrE⟩
  · let t : ℕ := B.num.natAbs + 1
    have ht : B ≤ (t : ℚ) := rat_le_natAbs_succ B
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
        so [decide_eq_true_eq, not_lt]
        rw [wordToNat_zerosWord]
        have hb := (wordToNat_bounds y).1; rw [hyL] at hb; exact hb
      rw [hfilt1, hfilt2, List.append_nil]
    rw [hdepEq]
    have hflatProd : ∀ M : ℕ,
        (((List.range M).flatMap (sparseBlock c k N₀)).map
          (sMult L)).prod =
        ∏ m ∈ Finset.range M,
          ((sparseBlock c k N₀ m).map (sMult L)).prod := by
      intro M; induction M with
      | zero => simp
      | succ M ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
            List.prod_append, Finset.prod_range_succ, ih]
    rw [hflatProd, Finset.prod_range_add]
    have hpre : (∏ m ∈ Finset.range N₀,
        ((sparseBlock c k N₀ m).map (sMult L)).prod) = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      simp [sparseBlock, Finset.mem_range.mp hm]
    rw [hpre, one_mul]
    have hge2 : ∀ j < t, (2 : ℚ) ≤
        ((sparseBlock c k N₀ (N₀ + j)).map (sMult L)).prod := by
      intro j _
      set m := N₀ + j
      have hmN : ¬ m < N₀ := by co
      have hcnt := le_trans (sparse_sub_nodup_count L m (fun w hw => (sparseBlock_props hfit).1 w hw)
        (sparseBlock_props hfit).2) (hL m)
      have hlen : 4 * (c * (m + 1) ^ k) + 2 ≤ (sparseBlock c k N₀ m).length := by
        so [sparseBlock, hmN, ↓reduceIte, List.length_map, List.length_range]
        have hmono := Nat.mul_le_mul_left (4 * c) (Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) k)
        rw [Nat.mul_assoc 4 c] at hmono
        co hmono
      exact sparse_block_prod_ge_two L (sparseBlock c k N₀ m) (c * (m + 1) ^ k) hcnt hlen
    have h2t : (t : ℚ) ≤ (2 : ℚ) ^ t := by exact_mod_cast nat_le_two_pow t
    exact le_trans ht (le_trans h2t (finset_prod_ge_pow_two t _ hge2))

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
  have hnn : ∀ y b, 0 ≤ eSparseMult y b := fun y b => by
    unfold eSparseMult; split_ifs
    · exact (zero_le_one : (0 : ℚ) ≤ 1)
    · exact half_nonneg_q
    · exact three_halves_nonneg_q
  have hsum : ∀ y, eSparseMult y false + eSparseMult y true = 2 := fun y => by
    by_cases h : y.length < 4
    · so [eSparseMult, h, ↓reduceIte]; exact one_add_one_eq_two
    · so [eSparseMult, h, ↓reduceIte, Bool.false_eq_true]
      rw [add_comm]; exact rat_half_add_three_halves
  refine ⟨fun w => ?_, fun w => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => simp [eSparseMart]
    | append_singleton w b ih => rw [eSparseMart_append_singleton]; exact mul_nonneg ih (hnn _ _)
  · rw [eSparseMart_append_singleton, eSparseMart_append_singleton, ← mul_add, hsum]
    exact mul_comm _ _

/-- `eSparseMart w` is always strictly positive (`0 < eSparseMart w`). -/
theorem eSparseMart_pos (w : List Bool) : 0 < eSparseMart w := by
  induction w using List.reverseRecOn with
  | nil => simp [eSparseMart]
  | append_singleton w b ih =>
      rw [eSparseMart_append_singleton]
      have hpos : 0 < eSparseMult (natToWord w.length) b := by
        unfold eSparseMult; split_ifs
        · exact zero_lt_one
        · exact div_pos zero_lt_one two_pos_q
        · exact three_halves_pos_q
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
private def eSparseStep : WordProg :=
  .letIn (.prim .fst (.var 0))
    (.letIn (.prim .snd (.var 1))
      (.mkPair (.prim .nextW (.var 1))
        (.prim .ratMul (.mkPair (.var 0)
          (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 1)) (.constVal (.word (zerosWord 4)))))
            (.constVal (.rat 1))
            (.ite (.query (.var 1)) (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2)))))))))
private def eSparseProg : WordProg :=
  .prim .snd (.repeatW (.mkPair wordToNatUnaryProg
    (.mkPair (.constVal (.word [])) (.constVal (.rat 1)))) eSparseStep)
private theorem eSparse_step_runs (L : Lang) (x : List Bool) (i : ℕ)
    (hi : i < wordToNat x) :
    let n := x.length + 1
    let N := 2 ^ n
    ∃ tr', RunsIn L [.pair (.word (natToWord i)) (.rat (eSparseMart (charPrefix L i))), .word x]
        eSparseStep (40 * N + 160)
        (.pair (.word (natToWord (i + 1))) (.rat (eSparseMart (charPrefix L (i + 1))))) tr' ∧
      ∀ q ∈ tr', wordToNat q < wordToNat x := by
  intro n N
  set y := natToWord i
  have hyx : wordToNat y < wordToNat x := by simp [y, wordToNat_natToWord, hi]
  have hyLen : y.length ≤ x.length := length_le_of_wordToNat_le (Nat.le_of_lt hyx)
  have hnextY : nextWord y = natToWord (i + 1) := by simp [nextWord, y, wordToNat_natToWord]
  have hnyLen : (natToWord (i + 1)).length ≤ n := by
    rw [← hnextY]; exact le_trans (nextWord_length_le y) (by clear * - hyLen; dsimp [n]; omega)
  have hwx : wordToNat x < N := by
    have := (wordToNat_bounds x).2; clear * - this; dsimp [N, n]; omega
  set qi := eSparseMart (charPrefix L i)
  set qi1 := eSparseMart (charPrefix L (i + 1))
  have hszQi : ratSize qi ≤ 8 * N + 4 := le_trans (ratSize_le_ratMaxLog qi) (by
    have h := ratMaxLog_eSparseMart_le (charPrefix L i); rw [charPrefix_length] at h
    clear * - h hi hwx; dsimp [qi]; omega)
  have hszQi1 : ratSize qi1 ≤ 8 * N + 12 := le_trans (ratSize_le_ratMaxLog qi1) (by
    have h := ratMaxLog_eSparseMart_le (charPrefix L (i + 1)); rw [charPrefix_length] at h
    clear * - h hi hwx; dsimp [qi1]; omega)
  have hqEq : qi * eSparseMult y (L y) = qi1 := by
    dsimp [qi, qi1, y]; rw [charPrefix_succ, eSparseMart_append_singleton, charPrefix_length]
  set e0 : List Val := [.pair (.word y) (.rat qi), .word x]
  have h0 := rp .fst (rV L e0 0 (.pair (.word y) (.rat qi)))
  set e1 : List Val := .word y :: e0
  have h1 := rp .snd (rV L e1 1 (.pair (.word y) (.rat qi)))
  set e2 : List Val := .rat qi :: e1
  have hlt := rp2 .ltWord
    (rp .wordLenUnary (rV L e2 1 (.word y)))
    (rC L e2 (.word (zerosWord 4)))
  have hpcL := (primCost_bool_le (.pair (.word (zerosWord y.length)) (.word [false, false, false, false]))).1
  have hpcW : primCost .wordLenUnary (.word y) = y.length + 1 := by
    simp [primCost, evalPrim, valToWord, valSize, zerosWord]
  have hsz1 : ratSize 1 ≤ 4 := ratSize_one_le
  have hszHalf := ratSize_half_le
  have hsz32 := ratSize_three_halves_le
  have hmult : ∃ trM, RunsIn L e2
      (.ite (.prim .ltWord (.mkPair (.prim .wordLenUnary (.var 1)) (.constVal (.word (zerosWord 4)))))
        (.constVal (.rat 1))
        (.ite (.query (.var 1)) (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2)))))
      (4 * n + 60) (.rat (eSparseMult y (L y))) trM ∧
      ∀ q ∈ trM, wordToNat q < wordToNat x := by
    by_cases hy4 : y.length < 4
    · have hcmp := (zerosWord_lt_iff y.length 4).mpr hy4
      have hmEq : eSparseMult y (L y) = 1 := by simp [eSparseMult, hy4]
      have hite := runsIn_ite
        (e := .ite (.query (.var 1)) (.constVal (.rat (1 / 2))) (.constVal (.rat (3 / 2)))) hlt (by
        so [evalPrim, valToWord, hcmp, decide_true, valIsTrue_boolVal, ↓reduceIte]
        exact rC L e2 (.rat 1))
      refine ⟨[], runsIn_mono (by rw [hmEq]; exact hite) ?_, by simp⟩
      rw [hpcW]; soah hpcL [evalPrim, valToWord, valSize, zerosWord, List.length_replicate]
      clear * - hpcL hyLen hsz1; dsimp [n]; omega
    · have hcmp : ¬ wordToNat (zerosWord y.length) < wordToNat (zerosWord 4) :=
        fun h => hy4 ((zerosWord_lt_iff y.length 4).mp h)
      have hmEq : eSparseMult y (L y) = if L y then 1 / 2 else 3 / 2 := by simp [eSparseMult, hy4]
      have hqry := runsIn_query (rV L e2 1 (.word y))
      soa hqry [valToWord]
      have hiteQ := runsIn_ite_half_three_halves L e2 (.var 1) hqry
      have hite := runsIn_ite (t := .constVal (.rat 1)) hlt (by
        simp only [evalPrim, valToWord, hcmp, decide_false, valIsTrue_boolVal,
          Bool.false_eq_true, ↓reduceIte]; exact hiteQ)
      refine ⟨[y], runsIn_mono (by rw [hmEq]; exact hite) ?_,
        fun q hq => by soa hq [List.mem_singleton]; subst hq; exact hyx⟩
      rw [hpcW]; soah hpcL [evalPrim, valToWord, valSize, zerosWord, List.length_replicate]
      clear * - hpcL hyLen; dsimp [n]; omega
  rcases hmult with ⟨trM, hrunM, htrM⟩
  have hnx := rp .nextW (rV L e2 1 (.word y))
  soa hnx [evalPrim, valToWord, hnextY]
  have hmul := rp2 .ratMul (rV L e2 0 (.rat qi)) hrunM
  soa hmul [evalPrim, valToRat, hqEq, List.nil_append]
  have hfull := runsIn_letIn h0 (runsIn_letIn h1 (runsIn_mkPair hnx hmul))
  soa hfull [List.nil_append]
  refine ⟨trM, runsIn_mono hfull ?_, htrM⟩
  have hpcN : primCost .nextW (.word y) = (natToWord (i + 1)).length + 1 := by
    simp [primCost, evalPrim, valToWord, hnextY, valSize]
  have hpcM : primCost .ratMul (.pair (.rat qi) (.rat (eSparseMult y (L y)))) = ratSize qi1 := by
    simp [primCost, evalPrim, valToRat, hqEq, valSize]
  have hszM : ratSize (eSparseMult y (L y)) ≤ 6 := by
    unfold eSparseMult; split_ifs <;> co hsz1 hszHalf hsz32
  so [pcF, pcS, hpcN, hpcM, valSize]
  have hnN : n ≤ N := nat_le_two_pow n
  clear * - hyLen hnyLen hszQi hszQi1 hszM hnN; dsimp [n] at hnN ⊢; omega

/-- **All Polynomially Sparse Languages Have `E`-Measure Zero (`hasEMeasureZero_polySparse`):**
Unconditionally, `{L | IsPolySparse L}` has Lutz `E`-measure zero (`HasEMeasureZero`). -/
theorem hasEMeasureZero_polySparse : HasEMeasureZero {L : Lang | IsPolySparse L} := by
  refine ⟨⟨eSparseMart, isMartingale_eSparseMart, eSparseProg, 12, fun L x => ?_⟩, fun L hL B => ?_⟩
  · set n := x.length + 1
    set N := 2 ^ n
    have hwx : wordToNat x < N := by have := (wordToNat_bounds x).2; clear * - this; dsimp [N, n]; omega
    have hnN : n ≤ N := nat_le_two_pow n
    have hsz1 := ratSize_one_le
    have hcnt := runsIn_mkPair (runsIn_wordToNatUnaryProg L x)
      (runsIn_mkPair (rC L [.word x] (.word [])) (rC L [.word x] (.rat 1)))
    soa hcnt [List.append_nil]
    set Bstep := 40 * N + 160
    rcases runsIn_repeatW
      (fun i acc => acc = .pair (.word (natToWord i)) (.rat (eSparseMart (charPrefix L i))))
      (fun q => wordToNat q < wordToNat x) hcnt
      (by have h0 : natToWord 0 = [] := natToWord_wordToNat []; rw [h0]; simp [eSparseMart])
      (fun i acc hi hinv => by
        subst hinv
        rcases eSparse_step_runs L x i (by simpa [zerosWord] using hi) with ⟨tr', hrun, htr⟩
        exact ⟨_, tr', hrun, rfl, htr⟩)
      with ⟨accE, trE, hrepE, haccE, htrE⟩
    have hlenW : (zerosWord (wordToNat x)).length = wordToNat x := List.length_replicate
    rw [hlenW, List.nil_append] at hrepE; rw [hlenW] at haccE; subst haccE
    have hsndE := rp .snd hrepE
    soa hsndE [evalPrim]
    have hprogE : RunsIn L [.word x] eSparseProg (2 ^ (12 * n))
        (.rat (eSparseMart (charPrefix L (wordToNat x)))) trE := by
      refine runsIn_mono hsndE ?_
      have hszFin : ratSize (eSparseMart (charPrefix L (wordToNat x))) ≤ 8 * N + 4 :=
        le_trans (ratSize_le_ratMaxLog _) (by
          have h := ratMaxLog_eSparseMart_le (charPrefix L (wordToNat x)); rw [charPrefix_length] at h
          co h hwx)
      so [pcS, valSize]
      have h1024 : 1024 * (N * N) ≤ 2 ^ (12 * n) := by
        have h2p : 2 ^ 10 ≤ 2 ^ (10 * n) := Nat.pow_le_pow_right (by decide) (by clear * -; dsimp [n]; omega)
        have h1 : 1024 * (N * N) ≤ 2 ^ (10 * n) * (N * N) := Nat.mul_le_mul_right _ h2p
        have h2 : 2 ^ (10 * n) * (N * N) = 2 ^ (12 * n) := by
          dsimp [N]; rw [← pow_add, ← pow_add, show 10 * n + (n + n) = 12 * n by co]
        exact Nat.le_trans h1 (Nat.le_of_eq h2)
      have hNpos : 0 < N := pow_pos (by decide) _
      have hNle : N ≤ N * N := Nat.le_mul_of_pos_left N hNpos
      have h1N : 1 ≤ N * N := Nat.mul_pos hNpos hNpos
      have hnN2 : n * N ≤ N * N := Nat.mul_le_mul_right N hnN
      have hmulW : wordToNat x * (40 * 2 ^ (x.length + 1) + 160 + 1) ≤ N * (Bstep + 1) :=
        Nat.mul_le_mul_right _ hwx.le
      have hBexp : N * (Bstep + 1) = 40 * (N * N) + 161 * N := by
        rw [show Bstep + 1 = 40 * N + 161 by dsimp [Bstep],
          Nat.mul_add, Nat.mul_left_comm N 40, Nat.mul_comm N 161]
      have hmulW' : wordToNat x * (40 * 2 ^ (x.length + 1) + 160 + 1) ≤ 40 * (N * N) + 161 * N :=
        hBexp ▸ hmulW
      have hWexp : (x.length + 1) * (20 * 2 ^ (x.length + 1) + 60) = 20 * (n * N) + 60 * n := by
        change n * (20 * N + 60) = _; rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm n 60]
      so [valSize, zerosWord, List.length_replicate, List.length_nil]
      have hwx2 : wordToNat x ≤ N := hwx.le
      clear * - hsz1 hszFin h1024 hNle h1N hnN2 hmulW' hWexp hnN hwx2
      dsimp only [N] at hszFin hwx2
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
        have hge : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        have h1 := (natToWord_length_ge_iff (2 ^ m - 1 + j) m).mpr (by co hge)
        have h2 := (natToWord_length_le_iff (2 ^ m - 1 + j) m).mpr (by rw [pow_succ]; co hjm hge)
        co h1 h2
      have hcnt := le_trans (sparse_sub_nodup_count L m hlenW
        (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {u v} huv => by
          simp [wordToNat_natToWord, huv]))) (hsp m)
      have hlen : 4 * (c * (m + 1) ^ k) + 2 ≤ ws.length := by
        have h1 := hN₁ m (le_trans (le_max_left _ _) hm)
        have hp1 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos m)
        have hexp : (4 * c + 2) * (m + 1) ^ k = 4 * (c * (m + 1) ^ k) + 2 * (m + 1) ^ k := by
          rw [Nat.add_mul, Nat.mul_assoc]
        so [ws, List.length_map, List.length_range]; co h1 hp1 hexp
      have h2 := sparse_block_prod_ge_two L ws (c * (m + 1) ^ k) hcnt hlen
      have hmapEq : ws.map (sMult L) =
          ws.map (fun y => eSparseMult y (L y)) := by
        refine List.map_congr_left fun w hw => ?_
        have hwm : ¬ w.length < 4 := by
          have := hlenW w hw; clear * - this hm; dsimp [N] at hm; omega
        simp [sMult, eSparseMult, hwm]
      rw [hmapEq, hlistProd] at h2; exact h2
    set c₀ := eSparseMart (charPrefix L (2 ^ N - 1))
    have hc₀ : 0 < c₀ := eSparseMart_pos _
    have hgrow : ∀ t : ℕ, c₀ * (2 : ℚ) ^ t ≤ eSparseMart (charPrefix L (2 ^ (N + t) - 1)) := by
      intro t; induction t with
      | zero => simp [c₀]
      | succ t ih =>
          have hidx : 2 ^ (N + (t + 1)) - 1 = (2 ^ (N + t) - 1) + 2 ^ (N + t) := by
            have h1 : 1 ≤ 2 ^ (N + t) := Nat.one_le_pow _ _ (by decide)
            rw [← Nat.add_assoc, pow_succ]; co h1
          have hbl := hblock (N + t) (Nat.le_add_right N t)
          rw [hidx, hshift, pow_succ, ← mul_assoc]
          exact mul_le_mul ih hbl two_nonneg_q
            (le_trans (mul_nonneg hc₀.le (pow_nonneg two_nonneg_q _)) ih)
    set t : ℕ := (B / c₀).num.natAbs + 1
    have hB : B ≤ c₀ * (2 : ℚ) ^ t := by
      have h := (div_le_iff₀ hc₀).mp (rat_le_two_pow_natAbs_succ (B / c₀))
      rwa [mul_comm] at h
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
    have hfst := rp .fst (rv emptyOracle [.pair (.word x) (.word r)] 0 (v := .pair (.word x) (.word r)) rfl)
    have hcall := runsIn_call hfst hrunP
    soa hcall [List.append_nil]
    have hpc : primCost .fst (.pair (.word x) (.word r)) = x.length + 1 := rfl
    refine (runsIn_mono hcall ?_).eval
    set n := x.length + 1
    have hnk : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by clear * -; dsimp [n]; omega) (Nat.le_succ k)
    have hnL : n ≤ n ^ (k + 1) := by
      simpa [pow_one] using Nat.pow_le_pow_right (by clear * -; dsimp [n]; omega : 1 ≤ n)
        (by co : 1 ≤ k + 1)
    have hexp : (c + 12) * n ^ (k + 1) = c * n ^ (k + 1) + 12 * n ^ (k + 1) := Nat.add_mul c 12 _
    have hc : c * n ^ k ≤ c * n ^ (k + 1) := Nat.mul_le_mul_left c hnk
    rw [hpc]; clear * - hnL hexp hc; dsimp [n] at hnL hexp hc ⊢; omega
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
                  so [List.map_cons, List.prod_cons, List.sum_cons, ihL, mul_add]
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
          so [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, ih]
          dso [w]
          cases bad a
          · so [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            rw [add_left_comm, add_assoc]
          · so [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [← one_add_one_eq_two, add_assoc, add_assoc, add_left_comm (1 : ℚ) (as.length : ℚ),
              add_left_comm (1 : ℚ) (as.length : ℚ), add_comm (1 : ℚ) ((List.filter bad as).length : ℚ)]
    rw [hEq ws]
    have herrQ : (3 : ℚ) * ((ws.filter bad).length : ℚ) ≤ (ws.length : ℚ) := by exact_mod_cast herr
    have hdiv : ((ws.filter bad).length : ℚ) ≤ (1 / 3 : ℚ) * (ws.length : ℚ) := by
      have h := mul_le_mul_of_nonneg_left herrQ one_third_pos_q.le
      rwa [← mul_assoc, div_mul_cancel₀ 1 (ne_of_gt three_pos_q), one_mul] at h
    have h13 : (ws.length : ℚ) + ((ws.filter bad).length : ℚ) ≤
        (ws.length : ℚ) + (1 / 3 : ℚ) * (ws.length : ℚ) := add_le_add le_rfl hdiv
    have h43 : (ws.length : ℚ) + (1 / 3 : ℚ) * (ws.length : ℚ) = (4 / 3 : ℚ) * (ws.length : ℚ) := by
      have h43q : (4 / 3 : ℚ) = 1 + 1 / 3 := by
        rw [div_eq_iff (ne_of_gt three_pos_q), add_mul, one_mul, div_mul_cancel₀ 1 (ne_of_gt three_pos_q)]
        qdec (4 = 3 + 1)
      rw [h43q, add_mul, one_mul]
    exact h13.trans_eq h43
  have hmarkov : ∀ (ls : List (List Word)),
      (2 : ℚ) ^ t * ((ls.filter (fun rs => decide (t ≤ (rs.filter bad).length))).length : ℚ) ≤
        (ls.map (fun rs => (rs.map w).prod)).sum := by
    have hprod_ge : ∀ rs : List Word, (2 : ℚ) ^ (rs.filter bad).length = (rs.map w).prod := by
      intro rs; induction rs with
      | nil => simp
      | cons a as ih =>
          so [List.filter_cons, List.map_cons, List.prod_cons]
          rw [← ih]
          cases ha : bad a
          · simp [w, ha]
          · simp [w, ha, pow_succ']
    intro ls; induction ls with
    | nil => simp
    | cons rs rest ih =>
        so [List.filter_cons, List.map_cons, List.sum_cons]
        have hpos : (0 : ℚ) ≤ (rs.map w).prod := by rw [← hprod_ge]; exact pow_nonneg two_nonneg_q _
        by_cases hbad : t ≤ (rs.filter bad).length
        · so [decide_eq_true hbad, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hpow : (2 : ℚ) ^ t ≤ (rs.map w).prod := by
            rw [← hprod_ge]; exact pow_le_pow_right₀ (by qdec (1 ≤ 2)) hbad
          rw [mul_add, mul_one, add_comm]
          exact add_le_add hpow ih
        · so [decide_eq_false hbad, Bool.false_eq_true, ↓reduceIte]
          exact le_trans ih (le_add_of_nonneg_left hpos)
  have h1 := hmarkov (wordTuples ws (2 * t))
  rw [sum_prod_wordTuples ws w (2 * t)] at h1
  have h2 : (ws.map w).sum ^ (2 * t) ≤ ((4 / 3 : ℚ) * (ws.length : ℚ)) ^ (2 * t) := by
    have hnn : (0 : ℚ) ≤ (ws.map w).sum := by
      refine List.sum_nonneg fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      dso [w]; split_ifs
      · exact two_nonneg_q
      · exact zero_le_one
    exact pow_le_pow_left₀ hnn hsumW (2 * t)
  have h3 : ((4 / 3 : ℚ) * (ws.length : ℚ)) ^ (2 * t) =
      (2 : ℚ) ^ t * ((8 / 9 : ℚ) ^ t * (ws.length : ℚ) ^ (2 * t)) := by
    have hsq : (4 / 3 : ℚ) ^ 2 = 2 * (8 / 9 : ℚ) := by
      rw [div_pow, mul_div_assoc',
        show (4 : ℚ) ^ 2 = 2 * 8 by qdec (4 ^ 2 = 2 * 8),
        show (3 : ℚ) ^ 2 = 9 by qdec (3 ^ 2 = 9)]
    rw [mul_pow, pow_mul (4 / 3 : ℚ) 2 t, hsq, mul_pow, mul_assoc]
  exact le_of_mul_le_mul_left (le_trans (le_trans h1 h2) (le_of_eq h3)) (pow_pos two_pos_q t)

/-- **Exponential Majority Amplification (`bpp_amplify_error_pow_two`):**
Taking `12 * s` independent trials (`t = 6 * s`) amplifies error `≤ 1 / 3` to at most `(1 / 2) ^ s`. -/
theorem bpp_amplify_error_pow_two (ws : List Word) (bad : Word → Bool) (s : ℕ)
    (herr : 3 * (ws.filter bad).length ≤ ws.length) :
    (((wordTuples ws (12 * s)).filter (fun rs => decide (6 * s ≤ (rs.filter bad).length))).length : ℚ) ≤
      (1 / 2 : ℚ) ^ s * (ws.length : ℚ) ^ (12 * s) := by
  have h1 := majority_error_le_pow_eight_ninths ws bad (6 * s) herr
  have h12 : 2 * (6 * s) = 12 * s := by co
  rw [h12] at h1
  have h89nn : (0 : ℚ) ≤ (8 / 9 : ℚ) ^ 6 :=
    pow_nonneg (div_nonneg (by qdec (0 ≤ 8))
      (by qdec (0 ≤ 9))) 6
  have h89le : (8 / 9 : ℚ) ^ 6 ≤ 1 / 2 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (by qdec (0 < 9)) 6) two_pos_q]
    qdec (8 ^ 6 * 2 ≤ 1 * 9 ^ 6)
  have h89 : (8 / 9 : ℚ) ^ (6 * s) ≤ (1 / 2 : ℚ) ^ s := by
    rw [pow_mul]; exact pow_le_pow_left₀ h89nn h89le s
  exact le_trans h1 (mul_le_mul_of_nonneg_right h89 (pow_nonneg (Nat.cast_nonneg _) _))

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
  so [bppAddr, zerosWord, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Helper: prefix `zerosWord a ++ [true]` uniquely determines `a` and the suffix. -/
theorem zerosWord_true_append_inj : ∀ {a b : ℕ} {u v : Word},
    zerosWord a ++ [true] ++ u = zerosWord b ++ [true] ++ v → a = b ∧ u = v := by
  intro a
  induction a with
  | zero =>
      intro b u v h; cases b with
      | zero => simpa [zerosWord] using h
      | succ b => simp [zerosWord, List.replicate_succ] at h
  | succ a ih =>
      intro b u v h; cases b with
      | zero => simp [zerosWord, List.replicate_succ] at h
      | succ b =>
          soa h [zerosWord, List.replicate_succ, List.cons_append, List.cons.injEq]
          rcases ih h.2 with ⟨hab, huv⟩
          exact ⟨congrArg Nat.succ hab, huv⟩

/-- `bppAddr` is injective in all five coordinates `(pad, e, τ, j, x)`. -/
theorem bppAddr_injective {e₁ e₂ pad₁ pad₂ τ₁ τ₂ j₁ j₂ : ℕ} {x₁ x₂ : Word}
    (h : bppAddr e₁ pad₁ x₁ τ₁ j₁ = bppAddr e₂ pad₂ x₂ τ₂ j₂) :
    pad₁ = pad₂ ∧ e₁ = e₂ ∧ τ₁ = τ₂ ∧ j₁ = j₂ ∧ x₁ = x₂ := by
  soa h [bppAddr, List.append_assoc]
  have h1 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h)
  have h2 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h1.2)
  have h3 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h2.2)
  have h4 := zerosWord_true_append_inj (by simpa [List.append_assoc] using h3.2)
  exact ⟨h1.1, h2.1, h3.1, h4.1, h4.2⟩

/-- `bppAddr` is strictly increasing in the bit index `j`. -/
theorem bppAddr_lt_of_lt (e pad : ℕ) (x : Word) (τ : ℕ) {j₁ j₂ : ℕ} (h : j₁ < j₂) :
    wordToNat (bppAddr e pad x τ j₁) < wordToNat (bppAddr e pad x τ j₂) :=
  wordToNat_length_lt (by so [bppAddr_length]; omega)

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
        so [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, ih]
        cases pred a <;>
          so [↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one] <;>
          clear * - <;> omega
  have hpart : ∀ (ls : List ℕ),
      (ls.filter pred).length + (ls.filter (fun τ => !pred τ)).length = ls.length := by
    intro ls; induction ls with
    | nil => simp
    | cons a as ih => so [List.filter_cons, List.length_cons]; cases pred a <;> simp <;> omega
  have hS : bppDerandScore out A e (pad x.length) x (rLen x.length) =
      2 * (((List.range (bppNumTrials x.length)).filter pred).length : ℤ) -
        ((bppNumTrials x.length : ℕ) : ℤ) := by
    simpa [bppDerandScore, pred] using hsum (List.range (bppNumTrials x.length))
  have hP := hpart (List.range (bppNumTrials x.length))
  soa hP [List.length_range]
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
      dso [pred]; cases out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) <;> rfl
    rw [hfilt]; soah hge [bppNumTrials]; omega
  · have hlt : ¬ (0 : ℤ) ≤ bppDerandScore out A e (pad x.length) x (rLen x.length) := by
      have : bppDerandLang out rLen pad e A x = false := by
        cases h : bppDerandLang out rLen pad e A x <;> simp_all
      simpa [bppDerandLang] using this
    rw [hS] at hlt
    have hfilt : (List.range (bppNumTrials x.length)).filter
        (fun τ => decide (out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) ≠ true)) =
        (List.range (bppNumTrials x.length)).filter (fun τ => !pred τ) := by
      refine List.filter_congr fun τ _ => ?_
      dso [pred]; cases out x (oracleRandWord A e (pad x.length) x τ (rLen x.length)) <;> rfl
    rw [hfilt]; soah hlt hP [bppNumTrials]; omega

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
      | cons a as ih => so [List.filter_cons, List.length_cons]; cases out x a <;> simp <;> omega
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
        · rw [decide_eq_false hm]; so [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact ih
  refine ⟨by simpa [bppTrialPrefixLen] using List.length_filter_le _ (List.range m₀), fun j hj => ?_⟩
  have hmem : j ∈ (List.range m₀).filter (fun j => decide (wordToNat (bppAddr e pad x τ j) < N)) ↔
      j ∈ List.range (bppTrialPrefixLen e pad m₀ x τ N) := by
    rw [bppTrialPrefixLen, ← hfilt m₀]
  soa hmem [List.mem_filter, List.mem_range, decide_eq_true_eq, hj, true_and]
  exact hmem.symm
private theorem bppCntBadAll_div_le (out : Word → Word → Bool) (m₀ : ℕ) (x : Word)
    (h : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀) :
    (bppCntBadAll out m₀ x : ℚ) / (2 ^ m₀ : ℚ) ≤ 1 / 3 := by
  rw [div_le_iff₀ (pow_pos two_pos_q _)]
  have h3 : (3 : ℚ) * (bppCntBadAll out m₀ x : ℚ) ≤ (2 ^ m₀ : ℚ) := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left h3 one_third_pos_q.le
  rwa [← mul_assoc, div_mul_cancel₀ 1 (ne_of_gt three_pos_q), one_mul] at hm
private theorem rat_split_half_mart (A₀ C₀ A₁ B₁ D : ℚ) (hA : A₀ = A₁ + B₁) :
    (1 + (3 / 4 : ℚ) * (A₁ / D - C₀)) + (1 + (3 / 4 : ℚ) * (B₁ / D - C₀)) =
      2 * (1 + (3 / 4 : ℚ) * (A₀ / (2 * D) - C₀)) := by
  have hL : (1 + (3 / 4 : ℚ) * (A₁ / D - C₀)) + (1 + (3 / 4 : ℚ) * (B₁ / D - C₀)) =
      2 + (3 / 4 : ℚ) * (A₀ / D - 2 * C₀) := by
    rw [add_add_add_comm, one_add_one_eq_two, ← mul_add,
      sub_add_sub_comm, ← add_div, ← hA, ← two_mul]
  have hR : 2 * (1 + (3 / 4 : ℚ) * (A₀ / (2 * D) - C₀)) =
      2 + (3 / 4 : ℚ) * (A₀ / D - 2 * C₀) := by
    rw [mul_add, mul_one, mul_left_comm (2 : ℚ) (3 / 4 : ℚ), mul_sub,
      ← mul_div_assoc, mul_div_mul_left A₀ D (ne_of_gt two_pos_q)]
  exact hL.trans hR.symm

/-- `bppTrialMart` is always at least `3 / 4` (hence strictly positive and non-negative). -/
theorem bppTrialMart_ge_three_fourths (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) :
    (3 / 4 : ℚ) ≤ bppTrialMart out e pad m₀ x τ w := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · so [bppTrialMart, hguard, ↓reduceIte]
    have hp := bppCntBadAll_div_le out m₀ x hguard
    have h34q : (1 : ℚ) + (3 / 4 : ℚ) * (0 - 1 / 3) = 3 / 4 := by
      rw [zero_sub, mul_neg, ← sub_eq_add_neg, div_mul_div_comm, mul_comm 4 3,
        mul_div_mul_left (1 : ℚ) 4 (ne_of_gt three_pos_q), sub_eq_iff_eq_add, ← add_div,
        eq_div_iff (ne_of_gt four_pos_q)]
      qdec (1 * 4 = 3 + 1)
    refine le_trans h34q.symm.le (add_le_add (le_refl (1 : ℚ)) (mul_le_mul_of_nonneg_left
      (sub_le_sub (div_nonneg (Nat.cast_nonneg _) (pow_nonneg two_nonneg_q _)) hp) three_fourths_nonneg_q))
  · so [bppTrialMart, hguard, ↓reduceIte]
    exact (div_le_one four_pos_q).mpr (by qdec (3 ≤ 4))

/-- Before its first bit `bppAddr e pad x τ 0`, `bppTrialMart` equals `1`. -/
theorem bppTrialMart_eq_one_of_le (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) (hle : w.length ≤ wordToNat (bppAddr e pad x τ 0)) :
    bppTrialMart out e pad m₀ x τ w = 1 := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · so [bppTrialMart, hguard, ↓reduceIte]
    have hk0 : bppTrialPrefixLen e pad m₀ x τ w.length = 0 := by
      unfold bppTrialPrefixLen
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro j _
      so [decide_eq_true_eq, not_lt]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hle
      · exact le_trans hle (Nat.le_of_lt (bppAddr_lt_of_lt e pad x τ hj))
    simp only [hk0, Nat.sub_zero, List.range_zero, List.map_nil, List.nil_append, bppCntBadAll,
      sub_self, mul_zero, add_zero]
  · so [bppTrialMart, hguard, ↓reduceIte]

/-- On any step whose address is not one of `bppAddr e pad x τ j` (`j < m₀`), `bppTrialMart` is unchanged. -/
theorem bppTrialMart_eq_of_not_hit (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) (b : Bool)
    (hnh : ∀ j < m₀, wordToNat (bppAddr e pad x τ j) ≠ w.length) :
    bppTrialMart out e pad m₀ x τ (w ++ [b]) = bppTrialMart out e pad m₀ x τ w := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · so [bppTrialMart, hguard, ↓reduceIte]
    have hkEq : bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length =
        bppTrialPrefixLen e pad m₀ x τ w.length := by
      unfold bppTrialPrefixLen
      congr 1; refine List.filter_congr fun j hj => ?_
      have hj' := List.mem_range.mp hj
      have hne := hnh j hj'
      so [List.length_append, List.length_singleton, decide_eq_decide]
      co hne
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
  · so [bppTrialMart, hguard, ↓reduceIte]

/-- Every `bppTrialMart` is an exact rational martingale. -/
theorem isMartingale_bppTrialMart (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) (τ : ℕ) :
    IsMartingale (bppTrialMart out e pad m₀ x τ) := by
  refine ⟨fun w => le_trans three_fourths_nonneg_q (bppTrialMart_ge_three_fourths out e pad m₀ x τ w), fun w => ?_⟩
  by_cases hhit : ∃ j < m₀, wordToNat (bppAddr e pad x τ j) = w.length
  · rcases hhit with ⟨j₀, hj₀, haddr⟩
    by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
    · so [bppTrialMart, hguard, ↓reduceIte]
      have hkW : bppTrialPrefixLen e pad m₀ x τ w.length = j₀ := by
        have hprops := bppTrialPrefixLen_props e pad m₀ x τ w.length
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := (hprops.2 (bppTrialPrefixLen e pad m₀ x τ w.length) (lt_trans hlt hj₀)).not.mp (lt_irrefl _)
          exact h1 (lt_of_lt_of_eq (bppAddr_lt_of_lt e pad x τ hlt) haddr)
        · have h1 := (hprops.2 j₀ hj₀).mp hgt
          co h1 haddr
      have hkS : ∀ b : Bool, bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length = j₀ + 1 := by
        intro b
        have hprops := bppTrialPrefixLen_props e pad m₀ x τ (w ++ [b]).length
        have hlen1 : (w ++ [b]).length = w.length + 1 := by simp
        have hge : j₀ + 1 ≤ bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length := by
          have h1 := (hprops.2 j₀ hj₀).mpr (by co hlen1 haddr)
          co h1
        have hle : bppTrialPrefixLen e pad m₀ x τ (w ++ [b]).length ≤ j₀ + 1 := by
          by_contra hgt; push Not at hgt
          have hj1 : j₀ + 1 < m₀ := lt_of_lt_of_le hgt hprops.1
          have h1 := (hprops.2 (j₀ + 1) hj1).mp hgt
          have h2 := bppAddr_lt_of_lt e pad x τ (show j₀ < j₀ + 1 by co)
          co h1 h2 hlen1 haddr
        co hge hle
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
      have hsub : m₀ - j₀ = r + 1 := by clear * - hj₀; dsimp [r]; omega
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
      · so [Bool.false_eq_true, ↓reduceIte, pow_succ']
        refine (rat_split_half_mart _ _ _ _ ((2 : ℚ) ^ r) ?_).symm
        exact_mod_cast hsplit
      · so [↓reduceIte, pow_succ']
        have hsubEq : (2 ^ (r + 1) - ((wordsOfLen (r + 1)).filter (fun v => out x (u ++ v))).length : ℕ) =
            (2 ^ r - ((wordsOfLen r).filter (fun v => out x ((u ++ [false]) ++ v))).length) +
            (2 ^ r - ((wordsOfLen r).filter (fun v => out x ((u ++ [true]) ++ v))).length) := by
          rw [hsplit, pow_succ]; co hleF hleT
        rw [pow_succ'] at hsubEq
        refine (rat_split_half_mart _ _ _ _ ((2 : ℚ) ^ r) ?_).symm
        exact_mod_cast hsubEq
    · so [bppTrialMart, hguard, ↓reduceIte]; rw [mul_one]; exact one_add_one_eq_two.symm
  · push Not at hhit
    rw [bppTrialMart_eq_of_not_hit out e pad m₀ x τ w false hhit,
      bppTrialMart_eq_of_not_hit out e pad m₀ x τ w true hhit, two_mul]

/-- Once all `m₀` bits of trial `τ` are revealed (`wordToNat (bppAddr e pad x τ m₀) ≤ N`) and the
trial errs against `bppMajBit`, `bppTrialMart` reaches at least `3 / 2`. -/
theorem bppTrialMart_full_bad_ge (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (A : Oracle) (N : ℕ)
    (hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀)
    (hrev : ∀ j < m₀, wordToNat (bppAddr e pad x τ j) < N)
    (herr : out x (oracleRandWord A e pad x τ m₀) ≠ bppMajBit out m₀ x) :
    (3 / 2 : ℚ) ≤ bppTrialMart out e pad m₀ x τ (charPrefix A N) := by
  so [bppTrialMart, hguard, ↓reduceIte]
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
  so [Nat.sub_self, wordsOfLen, List.filter_cons, List.filter_nil, List.append_nil, pow_zero]
  have hbad1 : (if bppMajBit out m₀ x = true then
      1 - (if out x (oracleRandWord A e pad x τ m₀) = true then ([[]] : List Word) else []).length
    else (if out x (oracleRandWord A e pad x τ m₀) = true then ([[]] : List Word) else []).length) = 1 := by
    cases hm : bppMajBit out m₀ x <;> cases ho : out x (oracleRandWord A e pad x τ m₀) <;>
      simp_all
  rw [hbad1]
  so [Nat.cast_one, div_one]
  have hp := bppCntBadAll_div_le out m₀ x hguard
  have h := add_le_add (le_refl (1 : ℚ)) (mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) three_fourths_nonneg_q)
  have h13 : (1 : ℚ) - 1 / 3 = 2 / 3 := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (ne_of_gt three_pos_q)]
    qdec (1 * 3 = 2 + 1)
  have h32q : (1 : ℚ) + (3 / 4 : ℚ) * (1 - 1 / 3) = 3 / 2 := by
    rw [h13, div_mul_div_comm,
      show ((3 : ℚ) * 2) / (4 * 3) = 1 / 2 by
        rw [div_eq_div_iff (mul_ne_zero (ne_of_gt four_pos_q) (ne_of_gt three_pos_q)) (ne_of_gt two_pos_q)]
        qdec (3 * 2 * 2 = 1 * (4 * 3))]
    conv_lhs => lhs; rw [← div_self (ne_of_gt two_pos_q)]
    rw [← add_div]; exact congrArg (· / (2 : ℚ)) (by qdec (2 + 1 = 3))
  rwa [h32q] at h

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
  · exact le_trans hle (Nat.le_of_lt (wordToNat_length_lt (by so [bppAddr_length]; co hτ)))

/-- Every `bppWordMart` is non-negative. -/
theorem bppWordMart_nonneg (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word) (w : List Bool) :
    0 ≤ bppWordMart out e pad m₀ x w := by
  unfold bppWordMart
  have h : ∀ n : ℕ, 0 ≤ ∏ τ ∈ Finset.range n, bppTrialMart out e pad m₀ x τ w := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        exact mul_nonneg ih (le_trans three_fourths_nonneg_q (bppTrialMart_ge_three_fourths out e pad m₀ x n w))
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
    rw [hprod false, hprod true, ← add_mul, ← (isMartingale_bppTrialMart out e pad m₀ x τ₀).2 w, mul_assoc]
    unfold bppWordMart; rw [← Finset.mul_prod_erase _ _ hτ₀]
  · push Not at hhit
    have hsame : ∀ b : Bool, bppWordMart out e pad m₀ x (w ++ [b]) = bppWordMart out e pad m₀ x w :=
      fun b => Finset.prod_congr rfl fun τ hτ => bppTrialMart_eq_of_not_hit out e pad m₀ x τ w b (hhit τ hτ)
    rw [hsame false, hsame true, two_mul]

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
    co hmaj hEq
  have htermNn : ∀ {P : Prop} [Decidable P], (0 : ℚ) ≤ if P then (3 / 2 : ℚ) else 3 / 4 := by
    intro P _; split_ifs
    · exact three_halves_nonneg_q
    · exact three_fourths_nonneg_q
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
          have hih := ih (Nat.le_of_succ_le hn)
          have hnnL : (0 : ℚ) ≤ ∏ τ ∈ Finset.range n, (if τ ∈ S then (3 / 2 : ℚ) else 3 / 4) := by
            clear * - htermNn
            induction n with
            | zero => simp
            | succ m ihm => rw [Finset.prod_range_succ]; exact mul_nonneg ihm htermNn
          have hterm : (if n ∈ S then (3 / 2 : ℚ) else 3 / 4) ≤
              bppTrialMart out e pad m₀ x n (charPrefix A N) := by
            split_ifs with hmem
            · have herr : out x (oracleRandWord A e pad x n m₀) ≠ bppMajBit out m₀ x :=
                (Finset.mem_filter.mp hmem).2
              exact bppTrialMart_full_bad_ge out e pad m₀ x n A N hguard (hrev n hn) herr
            · exact bppTrialMart_ge_three_fourths out e pad m₀ x n (charPrefix A N)
          exact mul_le_mul hih hterm htermNn (le_trans hnnL hih)
    exact hind (bppNumTrials x.length) (le_refl _)
  have hsplit : ∏ τ ∈ Finset.range (bppNumTrials x.length), (if τ ∈ S then (3 / 2 : ℚ) else 3 / 4) =
      (3 / 2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (bppNumTrials x.length - S.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (bppNumTrials x.length)) (· ∈ S)]
    have hA : (Finset.range (bppNumTrials x.length)).filter (· ∈ S) = S := by
      ext τ; so [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => (Finset.mem_filter.mp h).1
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
    soa this [Finset.card_range, bppNumTrials]; clear * - this; dsimp [t]; omega
  have h2t : bppNumTrials x.length = 2 * t := by clear * -; dsimp [bppNumTrials, t]; omega
  have hpow : (9 / 8 : ℚ) ^ t ≤ (3 / 2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (bppNumTrials x.length - S.card) := by
    rw [h2t]
    have hdiff : (3 / 2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (2 * t - S.card) =
        (2 : ℚ) ^ S.card * (3 / 4 : ℚ) ^ (2 * t) := by
      have h32 : (3 / 2 : ℚ) = 2 * (3 / 4 : ℚ) := by
        rw [mul_div_assoc', div_eq_div_iff (ne_of_gt two_pos_q) (ne_of_gt four_pos_q)]
        qdec (3 * 4 = 2 * 3 * 2)
      rw [h32, mul_pow, mul_assoc, ← pow_add, show S.card + (2 * t - S.card) = 2 * t by co hScLe]
    rw [hdiff]
    have h2ge : (2 : ℚ) ^ t ≤ (2 : ℚ) ^ S.card :=
      pow_le_pow_right₀ (by qdec (1 ≤ 2)) hcard
    have h98 : (9 / 8 : ℚ) ^ t = (2 : ℚ) ^ t * (3 / 4 : ℚ) ^ (2 * t) := by
      have h98q : (2 : ℚ) * (3 / 4 : ℚ) ^ 2 = 9 / 8 := by
        rw [div_pow, mul_div_assoc', div_eq_div_iff (pow_ne_zero 2 (ne_of_gt four_pos_q))
          (by exact_mod_cast (by decide : (8 : ℕ) ≠ 0))]
        qdec (2 * 3 ^ 2 * 8 = 9 * 4 ^ 2)
      rw [pow_mul (3 / 4 : ℚ) 2 t, ← mul_pow, h98q]
    rw [h98]; exact mul_le_mul_of_nonneg_right h2ge (pow_nonneg three_fourths_nonneg_q _)
  have h2pow : (2 : ℚ) ^ (3 * x.length + 4) ≤ (9 / 8 : ℚ) ^ t := by
    dso [t]; rw [pow_mul]
    have h2le : (2 : ℚ) ≤ (9 / 8 : ℚ) ^ 6 := by
      rw [div_pow, le_div_iff₀ (pow_pos (by qdec (0 < 8)) 6)]
      qdec (2 * 8 ^ 6 ≤ 9 ^ 6)
    exact pow_le_pow_left₀ two_nonneg_q h2le _
  exact le_trans (le_trans h2pow hpow) h1
private theorem ratMaxLog_div_pow_two_le (a b : ℕ) (hab : a ≤ 2 ^ b) :
    ratMaxLog ((a : ℚ) / (2 ^ b : ℚ)) ≤ 2 * b + 8 := by
  have hlt : a + 1 < 2 ^ (b + 2) := by
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ, pow_succ]; co hab h1
  have hlog : Nat.log 2 a.succ ≤ b + 1 :=
    Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (Nat.succ_ne_zero a)).mpr hlt)
  dsimp only [Nat.succ_eq_add_one] at hlog
  have h1 := ratMaxLog_div_le (a : ℚ) ((2 : ℚ) ^ b)
  have h2 := ratMaxLog_nat_cast_le a
  have h3 := ratMaxLog_two_pow_le b
  simpa using (show ratMaxLog ((a : ℚ) / ((2 : ℚ) ^ b)) ≤ 2 * b + 8 by co h1 h2 h3 hlog)

/-- Helper: bit-size bound for `bppTrialMart`: `ratMaxLog (bppTrialMart ...) ≤ 4 * m₀ + 36`. -/
theorem ratMaxLog_bppTrialMart_le (out : Word → Word → Bool) (e pad m₀ : ℕ) (x : Word)
    (τ : ℕ) (w : List Bool) :
    ratMaxLog (bppTrialMart out e pad m₀ x τ w) ≤ 4 * m₀ + 36 := by
  by_cases hguard : 3 * bppCntBadAll out m₀ x ≤ 2 ^ m₀
  · so [bppTrialMart, hguard, ↓reduceIte]
    set k := bppTrialPrefixLen e pad m₀ x τ w.length
    set u := (List.range k).map (fun j => w.getD (wordToNat (bppAddr e pad x τ j)) false)
    set cntU := ((wordsOfLen (m₀ - k)).filter (fun v => out x (u ++ v))).length
    set cntBadU := if bppMajBit out m₀ x then 2 ^ (m₀ - k) - cntU else cntU
    set cntBadAll := bppCntBadAll out m₀ x
    have hleAll : cntBadAll ≤ 2 ^ m₀ := by
      dso [cntBadAll, bppCntBadAll]
      have h1 : ((wordsOfLen m₀).filter (fun r => out x r)).length ≤ 2 ^ m₀ :=
        le_trans (List.length_filter_le _ _) (by simp)
      split_ifs <;> clear * - h1 <;> omega
    have hleU : cntBadU ≤ 2 ^ (m₀ - k) := by
      dso [cntBadU, cntU]
      have h1 : ((wordsOfLen (m₀ - k)).filter (fun v => out x (u ++ v))).length ≤ 2 ^ (m₀ - k) :=
        le_trans (List.length_filter_le _ _) (by simp)
      split_ifs <;> clear * - h1 <;> omega
    have hmlA := ratMaxLog_div_pow_two_le cntBadAll m₀ hleAll
    have hmlU := ratMaxLog_div_pow_two_le cntBadU (m₀ - k) hleU
    have hneg : ∀ q : ℚ, ratMaxLog (-q) = ratMaxLog q := fun q => by simp [ratMaxLog]
    have hsub : ratMaxLog ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ) - (cntBadAll : ℚ) / (2 ^ m₀ : ℚ)) ≤
        4 * m₀ + 19 := by
      rw [sub_eq_add_neg]
      have h := ratMaxLog_add_le ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ)) (-((cntBadAll : ℚ) / (2 ^ m₀ : ℚ)))
      rw [hneg] at h; co h hmlA hmlU
    have h34 : ratMaxLog (3 / 4 : ℚ) ≤ 4 := by
      have hq : (3 / 4 : ℚ) = Rat.divInt 3 4 := by
        rw [Rat.divInt_eq_div]; so [Int.cast_ofNat]
      have hnum : (3 / 4 : ℚ).num = 3 := by rw [hq]; decide
      have hden : (3 / 4 : ℚ).den = 4 := by rw [hq]; decide
      unfold ratMaxLog; rw [hnum, hden]; decide
    have h1 := ratMaxLog_one_le
    have hmul := ratMaxLog_mul_le (3 / 4 : ℚ)
      ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ) - (cntBadAll : ℚ) / (2 ^ m₀ : ℚ))
    have hadd := ratMaxLog_add_le (1 : ℚ)
      ((3 / 4 : ℚ) * ((cntBadU : ℚ) / (2 ^ (m₀ - k) : ℚ) - (cntBadAll : ℚ) / (2 ^ m₀ : ℚ)))
    co h34 h1 hmul hadd hsub
  · so [bppTrialMart, hguard, ↓reduceIte]
    have h1 := ratMaxLog_one_le
    co h1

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
        rw [Nat.succ_mul]; omega
  exact h (bppNumTrials x.length)

end PNP.AS94SparseBPPAndBorelCantelliCore
