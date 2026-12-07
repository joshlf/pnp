/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IT89BlockOracleAndDecisionTreeCore

/-!
# Impagliazzo–Tardos (1989): Super-Polynomial Search-vs-Decision Separation Core

This module formalizes the two flagship theorems of Russell Impagliazzo and Gábor Tardos,
*"Decision versus search problems in super-polynomial time"*, *30th Annual Symposium on Foundations
of Computer Science (FOCS '89)*, pp. 222–227, 1989 (`doi:10.1109/sfcs.1989.63482`), together with
the contrasting polynomial-overhead self-reducibility theorem:

## Main Results

1. **Flagship Theorem 1 — Exact Search-vs-`NP`-Decision Trade-Off Lower Bound
   (`it89_search_vs_np_decision_query_lb`):**
   For any deterministic adaptive algorithm `t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n)))`
   solving the `NP^O` needle-search relation `R_O(1^n, w) :↔ O(w) = true` using `T` direct queries
   and `q` width-`w` `NP^O`-decision queries (`emptyConsistent`, returning `none` on the empty
   oracle and `some wStar` on every single-needle oracle `needleOracle wStar`), we prove
   unconditionally:
   - **`2 ^ n ≤ T + q * w`** (`it89_search_vs_np_decision_query_lb`),
   - **Explicit half-budget corollary (`it89_search_vs_np_decision_half_budget_cor`):** If `n ≥ 1`,
     `T < 2 ^ (n - 1)`, and `w ≥ 1`, then `q * w ≥ 2 ^ (n - 1)` and `q ≥ 2 ^ (n - 1) / w`
     (in particular, for polynomial witness width `w = (n + 1) ^ c`, `q ≥ 2 ^ (n - 1) / (n + 1) ^ c`),
   - **Promised single-needle variant (`it89_promised_search_vs_np_decision_query_lb`):** Even
     under the promise that a unique needle exists (`∀ wStar, t.eval (needleOracle wStar) = wStar`),
     `2 ^ n ≤ T + q * w + 1`.

2. **Flagship Theorem 2 — Super-Polynomial Limit Oracle Separating `NP^{O*}` Search from `P^{O*}`
   Decision (`it89_superpoly_oracle_decision_fast_search_hard`):**
   Constructs an explicit diagonalized limit oracle `it89LimitOracle : Oracle` by stagewise
   finite-extension diagonalization over ALL clocked deterministic oracle programs `p : OracleProg`
   along the even-length schedule `stageLen e = 64 + 2 * e`:
   - **Stagewise `NP^{O*}` Search Relation `needleRel O`:** `needleRel O x w :↔ x = unary w.length ∧
     O w = true`. At every stage length `n_e = 64 + 2 * e`, `it89LimitOracle` plants a unique
     witness `stageNeedle e ∈ {0, 1}^{n_e}` avoiding all queries frozen in stages `< e`, all
     queries issued by `decodeProg e` at budget `diagBudget n_e = 2 ^ (n_e / 2)`, and the output of
     `decodeProg e`.
   - **Totality & `NP^{O*}` Membership:** `needleRel it89LimitOracle` is total on every stage
     length (`∀ e, ∃ w, needleRel it89LimitOracle (unary (stageLen e)) w`) and belongs to
     `NPRelationRel it89LimitOracle (needleRel it89LimitOracle)`.
   - **Decision in `P^{O*}`:** Its exact domain decision language `stageDecisionLang` is decided by
     an explicit query-free linear-time `OracleProg` (`stageDecisionProg`) in `DTIME^{O*}(O(n))`,
     hence lies in `InPRel it89LimitOracle`.
   - **Super-Polynomial Search Lower Bound:** NO deterministic `OracleProg` running within any time
     bound `T(n)` eventually dominated by `2 ^ (n / 2)` — including ALL `2 ^ (n / (c * log₂ n + 1))`
     bounds (`c ≥ 1`), ALL `2 ^ (Nat.sqrt n)` bounds, ALL quasi-polynomial bounds
     `n^{O(log n)}`, and ALL polynomial bounds — solves
     `SearchProblemRel it89LimitOracle T (needleRel it89LimitOracle)`!

3. **Explicit Contrast — Prefix Self-Reducibility (`it89_self_reducible_search_poly_overhead`):**
   When a relation `R` over `{0, 1}^n` admits a prefix-extension decision oracle
   `D_pref u = true ↔ ∃ v, u.length + v.length = n ∧ R (u ++ v)`, an explicit adaptive
   prefix-search procedure (`prefixSearch`) recovers a valid length-`n` witness using at most **`n`**
   adaptive calls to `D_pref` (total cost `n * T_dec(n)` when each prefix decision takes time
   `T_dec(n)`), contrasting sharply with Impagliazzo–Tardos's exponential search-vs-decision gap.
-/

set_option autoImplicit false

namespace PNP.IT89

/-! ## Section 1: Flagship Theorem 1 — Unconditional `T + q * w ≥ 2 ^ n` Trade-Off -/

/-- **Flagship Theorem 1 (`it89_search_vs_np_decision_query_lb`):**
For every `n w : Nat` and every `emptyConsistent` deterministic adaptive searcher
`t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n)))` that solves certified single-needle search
over `{0, 1}^n` (`t.eval (emptyOracle (2 ^ n)) = none` and
`∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar`), the direct-query depth
`T = t.directDepth` and `NP`-decision query depth `q = t.npDepth` satisfy unconditionally:
**`2 ^ n ≤ T + q * w`**. -/
theorem it89_search_vs_np_decision_query_lb (n w : Nat)
    (t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n))))
    (hEC : t.emptyConsistent)
    (hEmpty : t.eval (emptyOracle (2 ^ n)) = none)
    (hSolve : ∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar) :
    2 ^ n ≤ t.directDepth + t.npDepth * w :=
  (it89_block_search_query_lower_bound (N := 2 ^ n) (w := w)).2 t hEC hEmpty hSolve

/-- **Promised Single-Needle Trade-Off (`it89_promised_search_vs_np_decision_query_lb`):**
Even under the promise that a unique needle `wStar ∈ {0, 1}^n` exists, every deterministic adaptive
searcher `t : HybridSearchTree (2 ^ n) w (Fin (2 ^ n))` recovering `wStar` satisfies
**`2 ^ n ≤ t.directDepth + t.npDepth * w + 1`**. -/
theorem it89_promised_search_vs_np_decision_query_lb (n w : Nat)
    (t : HybridSearchTree (2 ^ n) w (Fin (2 ^ n)))
    (hSolve : ∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = wStar) :
    2 ^ n ≤ t.directDepth + t.npDepth * w + 1 :=
  (it89_block_search_query_lower_bound (N := 2 ^ n) (w := w)).1 t hSolve

/-- **Half-Budget Corollary (`it89_search_vs_np_decision_half_budget_cor`):**
If `n ≥ 1`, `w ≥ 1`, and a certified single-needle searcher `t` over `{0, 1}^n` uses strictly fewer
than `2 ^ (n - 1)` direct queries (`t.directDepth < 2 ^ (n - 1)`), then its width-`w` `NP`-decision
query count `q = t.npDepth` must satisfy `2 ^ (n - 1) ≤ q * w` and **`2 ^ (n - 1) / w ≤ q`**. -/
theorem it89_search_vs_np_decision_half_budget_cor (n w : Nat) (hn : 1 ≤ n)
    (t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n))))
    (hEC : t.emptyConsistent)
    (hEmpty : t.eval (emptyOracle (2 ^ n)) = none)
    (hSolve : ∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar)
    (hDirect : t.directDepth < 2 ^ (n - 1)) :
    2 ^ (n - 1) ≤ t.npDepth * w ∧ 2 ^ (n - 1) / w ≤ t.npDepth := by
  have hlb := it89_search_vs_np_decision_query_lb n w t hEC hEmpty hSolve
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have hsplit : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsplit, Nat.pow_succ, Nat.mul_two]
  have hmul : 2 ^ (n - 1) ≤ t.npDepth * w := by omega
  refine ⟨hmul, ?_⟩
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hmul)

/-- **Polynomial-Width `NP` Decision Query Lower Bound (`it89_poly_width_np_query_lb`):**
Instantiating `w = (n + 1) ^ c` (so `w ≥ 1`), any certified searcher making `< 2 ^ (n - 1)` direct
queries must issue at least `2 ^ (n - 1) / (n + 1) ^ c` width-`(n + 1) ^ c` `NP`-decision
queries. -/
theorem it89_poly_width_np_query_lb (n c : Nat) (hn : 1 ≤ n)
    (t : HybridSearchTree (2 ^ n) ((n + 1) ^ c) (Option (Fin (2 ^ n))))
    (hEC : t.emptyConsistent)
    (hEmpty : t.eval (emptyOracle (2 ^ n)) = none)
    (hSolve : ∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar)
    (hDirect : t.directDepth < 2 ^ (n - 1)) :
    2 ^ (n - 1) / (n + 1) ^ c ≤ t.npDepth :=
  (it89_search_vs_np_decision_half_budget_cor n ((n + 1) ^ c) hn t hEC hEmpty hSolve hDirect).2

/-- **Rational Ratio Form (`it89_search_vs_np_decision_rat_lb`):**
Over `ℚ`, for `n ≥ 1`, `w ≥ 1`, and `T < 2 ^ (n - 1)`, the number of width-`w` `NP`-decision
queries satisfies `(2 ^ (n - 1) : ℚ) / (w : ℚ) ≤ (t.npDepth : ℚ)`. -/
theorem it89_search_vs_np_decision_rat_lb (n w : Nat) (hn : 1 ≤ n) (hw : 1 ≤ w)
    (t : HybridSearchTree (2 ^ n) w (Option (Fin (2 ^ n))))
    (hEC : t.emptyConsistent)
    (hEmpty : t.eval (emptyOracle (2 ^ n)) = none)
    (hSolve : ∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar)
    (hDirect : t.directDepth < 2 ^ (n - 1)) :
    ((2 ^ (n - 1) : Nat) : ℚ) / (w : ℚ) ≤ (t.npDepth : ℚ) := by
  have hmul : 2 ^ (n - 1) ≤ t.npDepth * w :=
    (it89_search_vs_np_decision_half_budget_cor n w hn t hEC hEmpty hSolve hDirect).1
  have hwpos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (by omega : 0 < w)
  rw [div_le_iff₀ hwpos]
  exact_mod_cast hmul

/-! ## Section 2: Stagewise Finite-Extension Super-Polynomial Diagonalization -/

/-- Canonical stage length schedule `stageLen e = 64 + 2 * e`: every even length `≥ 64`.
- Strictly increasing and injective (`stageLen_strictMono`, `stageLen_injective`),
- Membership `∃ e, n = stageLen e` is equivalent to `64 ≤ n ∧ n % 2 = 0` (`exists_stageLen_iff`),
- Yields `stageLen e / 2 = 32 + e ≥ e + 2`, guaranteeing exponential headroom for the cumulative
  frozen-query set across all stages `0, ..., e`. -/
def stageLen (e : Nat) : Nat := 64 + 2 * e

/-- Every stage length is at least `64`. -/
theorem stageLen_ge (e : Nat) : 64 ≤ stageLen e := by
  simp only [stageLen]; omega

/-- `stageLen` is strictly increasing. -/
theorem stageLen_strictMono : StrictMono stageLen := by
  intro a b hab
  simp only [stageLen]; omega

/-- `stageLen` is injective. -/
theorem stageLen_injective : Function.Injective stageLen :=
  stageLen_strictMono.injective

/-- Characterization of stage lengths: `n` is a stage length iff `64 ≤ n ∧ n % 2 = 0`. -/
theorem exists_stageLen_iff (n : Nat) :
    (∃ e : Nat, n = stageLen e) ↔ 64 ≤ n ∧ n % 2 = 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    simp only [stageLen]
    omega
  · rintro ⟨hge, heven⟩
    exact ⟨(n - 64) / 2, by simp only [stageLen]; omega⟩

/-- Super-polynomial stage fuel budget used during diagonalization: `diagBudget n = 2 ^ (n / 2)`.
Dominates `2 ^ (n / (c * Nat.log 2 n + 1))` (for `c ≥ 1`, `n ≥ 4`), `2 ^ (Nat.sqrt n)` (for
`n ≥ 4`), every quasi-polynomial `n^{O(log n)}`, and every polynomial bound. -/
def diagBudget (n : Nat) : Nat := 2 ^ (n / 2)

/-- Pick the first length-`n` binary word not occurring in a forbidden list `forbid` of length
`< 2 ^ n` (falls back to `natToBits n 0` if none exists). -/
def chooseFreshWord (n : Nat) (forbid : List Word) : Word :=
  ((allWords n).find? (fun w => !decide (w ∈ forbid))).getD (natToBits n 0)

/-- `chooseFreshWord n forbid` always has length `n`. -/
theorem chooseFreshWord_length (n : Nat) (forbid : List Word) :
    (chooseFreshWord n forbid).length = n := by
  unfold chooseFreshWord
  cases hf : (allWords n).find? (fun w => !decide (w ∈ forbid)) with
  | none => simp
  | some w =>
      have hmem := List.mem_of_find?_eq_some hf
      exact (mem_allWords_iff n w).mp hmem

/-- Whenever `forbid.length < 2 ^ n`, `chooseFreshWord n forbid` is genuinely absent from `forbid`. -/
theorem chooseFreshWord_not_mem (n : Nat) (forbid : List Word)
    (hlt : forbid.length < 2 ^ n) :
    chooseFreshWord n forbid ∉ forbid := by
  have hex : ∃ w ∈ allWords n, w ∉ forbid := by
    by_contra hall
    push Not at hall
    have hsub : (allWords n).toFinset ⊆ forbid.toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      exact hall w hw
    have hcard1 : (allWords n).toFinset.card = 2 ^ n := by
      rw [List.toFinset_card_of_nodup (allWords_nodup n), allWords_length]
    have hcard2 : forbid.toFinset.card ≤ forbid.length := List.toFinset_card_le forbid
    have hle := Finset.card_le_card hsub
    omega
  have hsome : ((allWords n).find? (fun w => !decide (w ∈ forbid))).isSome = true := by
    rw [List.find?_isSome]
    rcases hex with ⟨w, hwm, hwn⟩
    exact ⟨w, hwm, by simp [hwn]⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨w, hw⟩
  have hpred := List.find?_some hw
  simp only [chooseFreshWord, hw, Option.getD_some]
  simpa using hpred

/-- Decode the `e`-th clocked `OracleProg` from `Encodable OracleProg` (falling back to `.prim .id`
for codes outside the image). -/
def decodeProg (e : Nat) : OracleProg :=
  (Encodable.decode (α := OracleProg) e).getD (.prim .id)

/-- Every `OracleProg` appears at code `e = Encodable.encode p`. -/
theorem decodeProg_encode (p : OracleProg) :
    decodeProg (Encodable.encode p) = p := by
  simp [decodeProg, Encodable.encodek]

/-- Finite-stage extension state: `needles` lists the planted needles committed in stages `< k`,
and `frozen` lists all oracle queries issued by stages `< k` (frozen to their stage values). -/
structure StageState where
  needles : List Word
  frozen : List Word
  deriving DecidableEq, Repr

/-- Oracle induced by a finite list of planted needles `needles`: `true` iff `w ∈ needles`. -/
def finiteNeedleOracle (needles : List Word) : Oracle :=
  fun w => decide (w ∈ needles)

/-- Stage-`e` diagonalization step: runs `decodeProg e` on `unary (stageLen e)` against the
current finite oracle `finiteNeedleOracle st.needles` with fuel `diagBudget (stageLen e)`, then
plants a fresh length-`stageLen e` needle avoiding `st.frozen`, `r.queries`, and `r.output`, and
freezes `r.queries` for all future stages. -/
def stageStep (e : Nat) (st : StageState) : StageState :=
  let n := stageLen e
  let O_cur := finiteNeedleOracle st.needles
  let r := runProg O_cur (diagBudget n) (decodeProg e) (unary n)
  let forbid := st.frozen ++ r.queries ++ [r.output]
  let w_e := chooseFreshWord n forbid
  ⟨w_e :: st.needles, r.queries ++ st.frozen⟩

/-- Recursive finite-extension state after completing stages `0, 1, ..., k - 1`. -/
def buildStage : Nat → StageState
  | 0 => ⟨[], []⟩
  | k + 1 => stageStep k (buildStage k)

/-- The planted needle committed at stage `e`. -/
def stageNeedle (e : Nat) : Word :=
  let st := buildStage e
  let n := stageLen e
  let O_cur := finiteNeedleOracle st.needles
  let r := runProg O_cur (diagBudget n) (decodeProg e) (unary n)
  chooseFreshWord n (st.frozen ++ r.queries ++ [r.output])

/-- `stageNeedle e` always has exact length `stageLen e`. -/
theorem stageNeedle_length (e : Nat) : (stageNeedle e).length = stageLen e :=
  chooseFreshWord_length (stageLen e) _

/-- `buildStage (e + 1)` prepends `stageNeedle e` to `needles`. -/
theorem buildStage_succ_needles (e : Nat) :
    (buildStage (e + 1)).needles = stageNeedle e :: (buildStage e).needles := rfl

/-- Characterization of `(buildStage k).needles`: exact set `{stageNeedle e | e < k}`. -/
theorem mem_buildStage_needles_iff (k : Nat) (w : Word) :
    w ∈ (buildStage k).needles ↔ ∃ e < k, w = stageNeedle e := by
  induction k with
  | zero => simp [buildStage]
  | succ k ih =>
      rw [buildStage_succ_needles, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨e, he, rfl⟩)
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨e, Nat.lt_succ_of_lt he, rfl⟩
      · rintro ⟨e, he, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with hlt | rfl
        · exact Or.inr ⟨e, hlt, rfl⟩
        · exact Or.inl rfl

/-- Frozen-query count invariant: `(buildStage k).frozen.length ≤ k * diagBudget (stageLen k)`. -/
theorem buildStage_frozen_length_le (k : Nat) :
    (buildStage k).frozen.length ≤ k * diagBudget (stageLen k) := by
  induction k with
  | zero => simp [buildStage]
  | succ k ih =>
      simp only [buildStage, stageStep, List.length_append]
      have hq : (runProg (finiteNeedleOracle (buildStage k).needles) (diagBudget (stageLen k))
          (decodeProg k) (unary (stageLen k))).queries.length ≤ diagBudget (stageLen k) :=
        runProg_queries_le_fuel _ _ _ _
      have hmono : diagBudget (stageLen k) ≤ diagBudget (stageLen (k + 1)) := by
        apply Nat.pow_le_pow_right (by omega)
        simp only [stageLen]
        omega
      have h1 : k * diagBudget (stageLen k) ≤ k * diagBudget (stageLen (k + 1)) :=
        Nat.mul_le_mul_left k hmono
      rw [Nat.succ_mul]
      omega

/-- Exponential headroom lemma: for every stage `e`, the combined forbidden list
`st.frozen ++ r.queries ++ [r.output]` has length strictly less than `2 ^ (stageLen e)`. -/
theorem stage_forbid_length_lt (e : Nat) :
    let st := buildStage e
    let n := stageLen e
    let r := runProg (finiteNeedleOracle st.needles) (diagBudget n) (decodeProg e) (unary n)
    (st.frozen ++ r.queries ++ [r.output]).length < 2 ^ n := by
  dsimp only
  have hf := buildStage_frozen_length_le e
  have hq : (runProg (finiteNeedleOracle (buildStage e).needles) (diagBudget (stageLen e))
      (decodeProg e) (unary (stageLen e))).queries.length ≤ diagBudget (stageLen e) :=
    runProg_queries_le_fuel _ _ _ _
  have hlen : ((buildStage e).frozen ++
      (runProg (finiteNeedleOracle (buildStage e).needles) (diagBudget (stageLen e))
        (decodeProg e) (unary (stageLen e))).queries ++
      [(runProg (finiteNeedleOracle (buildStage e).needles) (diagBudget (stageLen e))
        (decodeProg e) (unary (stageLen e))).output]).length ≤
      (e + 1) * diagBudget (stageLen e) + 1 := by
    simp only [List.length_append, List.length_singleton]
    rw [Nat.succ_mul]
    omega
  have h2e : e + 2 ≤ 2 ^ (stageLen e / 2) := by
    have hhalf : e + 2 ≤ stageLen e / 2 := by
      simp only [stageLen]; omega
    exact Nat.le_trans hhalf (Nat.le_of_lt Nat.lt_two_pow_self)
  have hpow_eq : 2 ^ (stageLen e) = 2 ^ (stageLen e / 2) * 2 ^ (stageLen e / 2) := by
    have heven : stageLen e = stageLen e / 2 + stageLen e / 2 := by
      simp only [stageLen]; omega
    conv_lhs => rw [heven, Nat.pow_add]
  have h2ge : 2 ≤ 2 ^ (stageLen e / 2) := by
    have hge1 : 1 ≤ stageLen e / 2 := by simp only [stageLen]; omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (stageLen e / 2) := Nat.pow_le_pow_right (by omega) hge1
  have hstrict : (e + 1) * 2 ^ (stageLen e / 2) + 1 <
      2 ^ (stageLen e / 2) * 2 ^ (stageLen e / 2) := by
    have hmul : (e + 2) * 2 ^ (stageLen e / 2) ≤
        2 ^ (stageLen e / 2) * 2 ^ (stageLen e / 2) :=
      Nat.mul_le_mul_right _ h2e
    nlinarith
  rw [hpow_eq]
  change _ < _
  simp only [diagBudget] at hlen
  exact Nat.lt_of_le_of_lt hlen hstrict

/-- Every query frozen at or before stage `k₁` remains frozen at every later stage `k₂ ≥ k₁`. -/
theorem buildStage_frozen_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    ∀ w ∈ (buildStage k₁).frozen, w ∈ (buildStage k₂).frozen := by
  induction hle with
  | refl => intro w hw; exact hw
  | step _ ih =>
      intro w hw
      simp only [buildStage, stageStep, List.mem_append]
      exact Or.inr (ih w hw)

/-- At stage `e`, `stageNeedle e` avoids all previously frozen queries, all queries of stage `e`,
and the output of stage `e`. -/
theorem stageNeedle_fresh (e : Nat) :
    let st := buildStage e
    let n := stageLen e
    let r := runProg (finiteNeedleOracle st.needles) (diagBudget n) (decodeProg e) (unary n)
    stageNeedle e ∉ st.frozen ∧ stageNeedle e ∉ r.queries ∧ stageNeedle e ≠ r.output := by
  dsimp only
  have hnot := chooseFreshWord_not_mem (stageLen e) _ (stage_forbid_length_lt e)
  change stageNeedle e ∉ _ at hnot
  simp only [List.mem_append, List.mem_singleton, not_or] at hnot
  exact ⟨hnot.1.1, hnot.1.2, hnot.2⟩

/-- **The Impagliazzo–Tardos Limit Oracle `it89LimitOracle`:**
Answers `true` on `w` iff `w = stageNeedle e` for some stage `e : Nat`. -/
noncomputable def it89LimitOracle : Oracle :=
  fun w => (Classical.propDecidable (∃ e : Nat, w = stageNeedle e)).decide

/-- Characterization of `it89LimitOracle`: `it89LimitOracle w = true ↔ ∃ e, w = stageNeedle e`. -/
theorem it89LimitOracle_iff (w : Word) :
    it89LimitOracle w = true ↔ ∃ e : Nat, w = stageNeedle e := by
  simp [it89LimitOracle]

/-- At stage length `stageLen e`, `stageNeedle e` is the UNIQUE word accepted by
`it89LimitOracle`. -/
theorem it89LimitOracle_unique_at_stage (e : Nat) (w : Word) (hlen : w.length = stageLen e) :
    it89LimitOracle w = true ↔ w = stageNeedle e := by
  rw [it89LimitOracle_iff]
  constructor
  · rintro ⟨e', rfl⟩
    have heq : stageLen e' = stageLen e := by
      rw [← stageNeedle_length e', hlen]
    have : e' = e := stageLen_injective heq
    subst this
    rfl
  · rintro rfl
    exact ⟨e, rfl⟩

/-- **Non-interference Lemma:** For every stage `e`, `it89LimitOracle` agrees with
`finiteNeedleOracle (buildStage e).needles` on EVERY word queried during the stage-`e` run of
`decodeProg e` on `unary (stageLen e)` with fuel `diagBudget (stageLen e)`. -/
theorem it89LimitOracle_agrees_on_stage_queries (e : Nat) :
    let st := buildStage e
    let n := stageLen e
    let r := runProg (finiteNeedleOracle st.needles) (diagBudget n) (decodeProg e) (unary n)
    ∀ q ∈ r.queries, finiteNeedleOracle st.needles q = it89LimitOracle q := by
  dsimp only
  intro q hq
  apply Bool.eq_iff_iff.mpr
  rw [finiteNeedleOracle, decide_eq_true_eq, mem_buildStage_needles_iff, it89LimitOracle_iff]
  constructor
  · rintro ⟨e', _, rfl⟩
    exact ⟨e', rfl⟩
  · rintro ⟨e', rfl⟩
    by_cases hlt : e' < e
    · exact ⟨e', hlt, rfl⟩
    · by_cases heq : e' = e
      · subst heq
        exact absurd hq (stageNeedle_fresh e').2.1
      · have hgt : e + 1 ≤ e' := by omega
        have hq_in_succ : stageNeedle e' ∈ (buildStage (e + 1)).frozen := by
          simp only [buildStage, stageStep, List.mem_append]
          exact Or.inl hq
        have hq_in_e' : stageNeedle e' ∈ (buildStage e').frozen :=
          buildStage_frozen_mono hgt _ hq_in_succ
        exact absurd hq_in_e' (stageNeedle_fresh e').1

/-- **Stagewise Defeat Theorem:** At stage `e`, running `decodeProg e` against the full limit
oracle `it89LimitOracle` on `unary (stageLen e)` with budget `diagBudget (stageLen e)` produces
an output distinct from `stageNeedle e`. -/
theorem it89LimitOracle_defeats_stage (e : Nat) :
    let n := stageLen e
    let r := runProg it89LimitOracle (diagBudget n) (decodeProg e) (unary n)
    r.output ≠ stageNeedle e := by
  dsimp only
  have hcongr := runProg_oracle_congr (finiteNeedleOracle (buildStage e).needles) it89LimitOracle
    (diagBudget (stageLen e)) (decodeProg e) (unary (stageLen e))
    (it89LimitOracle_agrees_on_stage_queries e)
  rw [← hcongr]
  exact (stageNeedle_fresh e).2.2.symm

/-! ## Section 3: `NP^{O*}` Needle Relation, `P^{O*}` Decision, and Super-Polynomial Hardness -/

/-- The canonical `NP^O` needle-search relation:
`needleRel O x w` holds iff `x = unary w.length` and `O w = true`. -/
def needleRel (O : Oracle) (x w : Word) : Prop :=
  x = unary w.length ∧ O w = true

/-- Exact `OracleProg` verifier for `needleRel O`: checks `x.all id = true`, `x.length = w.length`,
and `O w = true` in constant (`12`) steps! -/
def needleVerifierProg : OracleProg :=
  .seq
    (.pair
      (.seq (.pair (.seq (.prim .fst) (.prim .isUnary)) (.prim .eqLen)) (.prim .andBit))
      (.seq (.prim .snd) .query))
    (.prim .andBit)

/-- `needleVerifierProg` halts in `13` steps on every `pairWord x w` and decides
`needleRel O x w`. -/
theorem needleVerifierProg_spec (O : Oracle) (x w : Word) (fuel : Nat) (hf : 13 ≤ fuel) :
    let r := runProg O fuel needleVerifierProg (pairWord x w)
    r.halted = true ∧ (r.output.headD false = true ↔ needleRel O x w) := by
  have h13 : runProg O 13 needleVerifierProg (pairWord x w) =
      ⟨[(x.all id && decide (x.length = w.length)) && O w], 13, [w], true⟩ := by
    simp [needleVerifierProg, runProg, evalPrimOp]
  have hmono := runProg_fuel_mono O needleVerifierProg (pairWord x w) hf (by rw [h13])
  rw [hmono, h13]
  refine ⟨rfl, ?_⟩
  simp only [List.headD_cons, Bool.and_eq_true, decide_eq_true_eq, all_id_iff_eq_unary, needleRel]
  constructor
  · rintro ⟨⟨hx, hlen⟩, hO⟩
    exact ⟨hlen ▸ hx, hO⟩
  · rintro ⟨rfl, hO⟩
    exact ⟨⟨by simp [unary], by simp [unary]⟩, hO⟩

/-- For EVERY oracle `O`, `needleRel O` belongs to `NPRelationRel O` (`NP^O` search relation) with
linear verifier time `T(n) = n + 13`. -/
theorem needleRel_in_NPRelationRel (O : Oracle) :
    NPRelationRel O (needleRel O) := by
  refine ⟨needleVerifierProg, fun n => n + 13, ⟨13, 1, fun n => by simp; omega⟩, fun x w => ?_⟩
  have hspec := needleVerifierProg_spec O x w (x.length + 13) (by omega)
  constructor
  · intro hR
    refine ⟨?_, hspec.1, hspec.2.mpr hR⟩
    rcases hR with ⟨rfl, _⟩
    simp [unary]
  · rintro ⟨_, _, hacc⟩
    exact hspec.2.mp hacc

/-- Domain decision language of `needleRel it89LimitOracle`:
accepts `x` iff `x = unary (stageLen e)` for some `e : Nat`, i.e., `x.all id`, `64 ≤ x.length`,
and `x.length % 2 = 0`. -/
def stageDecisionLang (x : Word) : Bool :=
  x.all id && decide (64 ≤ x.length) && decide (x.length % 2 = 0)

/-- `stageDecisionLang` is the EXACT decision language `L_{R_{O*}}` of `needleRel it89LimitOracle`. -/
theorem stageDecisionLang_decides_domain :
    DecidesRelationDomain (needleRel it89LimitOracle) stageDecisionLang := by
  intro x
  simp only [stageDecisionLang, Bool.and_eq_true, all_id_iff_eq_unary, decide_eq_true_eq,
    needleRel, and_assoc]
  constructor
  · rintro ⟨hx, hge, heven⟩
    rcases (exists_stageLen_iff x.length).mpr ⟨hge, heven⟩ with ⟨e, hlen⟩
    refine ⟨stageNeedle e, ?_, (it89LimitOracle_iff _).mpr ⟨e, rfl⟩⟩
    rw [stageNeedle_length, ← hlen]
    exact hx
  · rintro ⟨w, rfl, hO⟩
    rcases (it89LimitOracle_iff w).mp hO with ⟨e, rfl⟩
    have hstage := (exists_stageLen_iff (stageLen e)).mp ⟨e, rfl⟩
    refine ⟨by simp [unary], ?_, ?_⟩
    · simpa [unary, stageNeedle_length] using hstage.1
    · simpa [unary, stageNeedle_length] using hstage.2

private theorem runProg_seq_of_halted {O : Oracle} {fuel : Nat} {p q : OracleProg} {x : Word}
    {out₁ out₂ : Word} {s₁ s₂ : Nat} {qs₁ qs₂ : List Word}
    (h1 : runProg O fuel p x = ⟨out₁, s₁, qs₁, true⟩)
    (h2 : runProg O (fuel - s₁) q out₁ = ⟨out₂, s₂, qs₂, true⟩) :
    runProg O (fuel + 1) (.seq p q) x = ⟨out₂, s₁ + s₂ + 1, qs₁ ++ qs₂, true⟩ := by
  conv_lhs => unfold runProg
  rw [h1]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [h2]

private theorem runProg_pair_of_halted {O : Oracle} {fuel : Nat} {p q : OracleProg} {x : Word}
    {out₁ out₂ : Word} {s₁ s₂ : Nat} {qs₁ qs₂ : List Word}
    (h1 : runProg O fuel p x = ⟨out₁, s₁, qs₁, true⟩)
    (h2 : runProg O (fuel - s₁) q x = ⟨out₂, s₂, qs₂, true⟩) :
    runProg O (fuel + 1) (.pair p q) x = ⟨pairWord out₁ out₂, s₁ + s₂ + 1, qs₁ ++ qs₂, true⟩ := by
  conv_lhs => unfold runProg
  rw [h1]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [h2]

private theorem runProg_loop_of_halted {O : Oracle} {fuel : Nat} {cnt body : OracleProg} {x : Word}
    {out₀ out₁ : Word} {s₀ s₁ : Nat} {qs₀ qs₁ : List Word}
    (h0 : runProg O fuel cnt x = ⟨out₀, s₀, qs₀, true⟩)
    (h1 : runProg.iter O body (fuel - s₀) out₀.length x = ⟨out₁, s₁, qs₁, true⟩) :
    runProg O (fuel + 1) (.loop cnt body) x = ⟨out₁, s₀ + s₁ + 1, qs₀ ++ qs₁, true⟩ := by
  conv_lhs => unfold runProg
  rw [h0]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [h1]

/-- Query-free `OracleProg` computing `[decide (64 ≤ x.length)]`: applies `.tail` `63` times via a
fixed-count loop and checks `!isEmpty`. -/
def checkLenGe64Prog : OracleProg :=
  .seq
    (.seq (.loop (.prim (.const (unary 63))) (.prim .tail)) (.prim .isEmpty))
    (.prim .flipBit)

private theorem tail_drop_eq_drop_succ (acc : Word) (k : Nat) :
    acc.tail.drop k = acc.drop (k + 1) := by
  cases acc with
  | nil => simp
  | cons b bs => simp

private theorem runProg_iter_tail (O : Oracle) (rem k : Nat) (acc : Word) (hrem : 2 * k ≤ rem) :
    runProg.iter O (.prim .tail) rem k acc = ⟨acc.drop k, 2 * k, [], true⟩ := by
  induction k generalizing rem acc with
  | zero =>
      simp [runProg.iter]
  | succ k ih =>
      have hnz : rem ≠ 0 := by omega
      unfold runProg.iter
      simp only [hnz, ↓reduceIte]
      have hbody : runProg O (rem - 1) (.prim .tail) acc = ⟨acc.tail, 1, [], true⟩ := by
        cases hrem1 : rem - 1 with
        | zero => omega
        | succ m => simp [runProg, evalPrimOp]
      rw [hbody]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (rem - 1 - 1) acc.tail (by omega)
      rw [hrec]
      simp only [List.nil_append, tail_drop_eq_drop_succ]
      congr 1
      omega

/-- `checkLenGe64Prog` halts in `132` steps with zero queries and outputs
`[decide (64 ≤ x.length)]`. -/
theorem checkLenGe64Prog_spec (O : Oracle) (x : Word) (fuel : Nat) (hf : 132 ≤ fuel) :
    runProg O fuel checkLenGe64Prog x = ⟨[decide (64 ≤ x.length)], 132, [], true⟩ := by
  have h132 : runProg O 132 checkLenGe64Prog x = ⟨[decide (64 ≤ x.length)], 132, [], true⟩ := by
    have hloop : runProg O 128 (.loop (.prim (.const (unary 63))) (.prim .tail)) x =
        ⟨x.drop 63, 128, [], true⟩ := by
      have hcnt : runProg O 127 (.prim (.const (unary 63))) x = ⟨unary 63, 1, [], true⟩ := by
        simp [runProg, evalPrimOp]
      have h1 := runProg_loop_of_halted hcnt (by
        rw [unary_length]
        exact runProg_iter_tail O 126 63 x (by omega))
      simpa using h1
    have hseq1 : runProg O 130
        (.seq (.loop (.prim (.const (unary 63))) (.prim .tail)) (.prim .isEmpty)) x =
        ⟨[(x.drop 63).isEmpty], 130, [], true⟩ := by
      have h1 := runProg_seq_of_halted
        ((runProg_fuel_mono O _ x (by omega : 128 ≤ 129) (by rw [hloop])).trans hloop)
        (by simp [runProg, evalPrimOp] :
          runProg O (129 - 128) (.prim .isEmpty) (x.drop 63) =
            ⟨[(x.drop 63).isEmpty], 1, [], true⟩)
      simpa using h1
    have htop := runProg_seq_of_halted
      ((runProg_fuel_mono O _ x (by omega : 130 ≤ 131) (by rw [hseq1])).trans hseq1)
      (by simp [runProg, evalPrimOp] :
        runProg O (131 - 130) (.prim .flipBit) [(x.drop 63).isEmpty] =
          ⟨[!(x.drop 63).isEmpty], 1, [], true⟩)
    have hbool : (!(x.drop 63).isEmpty) = decide (64 ≤ x.length) := by
      apply Bool.eq_iff_iff.mpr
      cases hx : x.drop 63 with
      | nil =>
          have hle : x.length ≤ 63 := List.drop_eq_nil_iff.mp hx
          simp [show ¬ (64 ≤ x.length) by omega]
      | cons b bs =>
          have hne : x.drop 63 ≠ [] := by rw [hx]; exact List.cons_ne_nil _ _
          have hgt : ¬ x.length ≤ 63 := fun h => hne (List.drop_eq_nil_iff.mpr h)
          simp [show 64 ≤ x.length by omega]
    rw [hbool] at htop
    simpa [checkLenGe64Prog] using htop
  have hmono := runProg_fuel_mono O checkLenGe64Prog x hf (by rw [h132])
  exact hmono.trans h132

/-- One-step parity-flip loop body operating on `pairWord x [b]`: preserves `x` and flips `b`. -/
def parityStepProg : OracleProg :=
  .pair (.prim .fst) (.seq (.prim .snd) (.prim .flipBit))

/-- Query-free `OracleProg` computing `[decide (x.length % 2 = 0)]` in `6 * x.length + 8` steps. -/
def checkEvenLenProg : OracleProg :=
  .seq
    (.seq
      (.pair (.prim .id) (.prim (.const [true])))
      (.loop (.prim .fst) parityStepProg))
    (.prim .snd)

private theorem runProg_parityStep (O : Oracle) (rem : Nat) (x : Word) (b : Bool) (hrem : 5 ≤ rem) :
    runProg O rem parityStepProg (pairWord x [b]) = ⟨pairWord x [!b], 5, [], true⟩ := by
  have h5 : runProg O 5 parityStepProg (pairWord x [b]) = ⟨pairWord x [!b], 5, [], true⟩ := by
    simp [parityStepProg, runProg, evalPrimOp]
  exact (runProg_fuel_mono O parityStepProg (pairWord x [b]) hrem (by rw [h5])).trans h5

private theorem runProg_iter_parity (O : Oracle) (rem k : Nat) (x : Word) (b : Bool)
    (hrem : 6 * k ≤ rem) :
    runProg.iter O parityStepProg rem k (pairWord x [b]) =
      ⟨pairWord x [if k % 2 = 0 then b else !b], 6 * k, [], true⟩ := by
  induction k generalizing rem b with
  | zero =>
      simp [runProg.iter]
  | succ k ih =>
      have hnz : rem ≠ 0 := by omega
      unfold runProg.iter
      simp only [hnz, ↓reduceIte]
      rw [runProg_parityStep O (rem - 1) x b (by omega)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih (rem - 1 - 5) (!b) (by omega)]
      simp only [List.nil_append]
      have hpar : (if k % 2 = 0 then !b else !!b) = (if (k + 1) % 2 = 0 then b else !b) := by
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp [hk, hk1]
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp [hk, hk1]
      rw [hpar]
      congr 1
      omega

/-- `checkEvenLenProg` halts in `6 * x.length + 8` steps with zero queries and outputs
`[decide (x.length % 2 = 0)]`. -/
theorem checkEvenLenProg_spec (O : Oracle) (x : Word) (fuel : Nat)
    (hf : 6 * x.length + 8 ≤ fuel) :
    runProg O fuel checkEvenLenProg x =
      ⟨[decide (x.length % 2 = 0)], 6 * x.length + 8, [], true⟩ := by
  have hbase : runProg O (6 * x.length + 8) checkEvenLenProg x =
      ⟨[decide (x.length % 2 = 0)], 6 * x.length + 8, [], true⟩ := by
    have hpair : runProg O (6 * x.length + 6)
        (.pair (.prim .id) (.prim (.const [true]))) x = ⟨pairWord x [true], 3, [], true⟩ := by
      have h3 : runProg O 3 (.pair (.prim .id) (.prim (.const [true]))) x =
          ⟨pairWord x [true], 3, [], true⟩ := by
        simp [runProg, evalPrimOp]
      exact (runProg_fuel_mono O _ x (by omega) (by rw [h3])).trans h3
    have hloop : runProg O (6 * x.length + 3)
        (.loop (.prim .fst) parityStepProg) (pairWord x [true]) =
        ⟨pairWord x [if x.length % 2 = 0 then true else false], 6 * x.length + 2, [], true⟩ := by
      have hfst : runProg O (6 * x.length + 2) (.prim .fst) (pairWord x [true]) =
          ⟨x, 1, [], true⟩ := by
        simp [runProg, evalPrimOp]
      have h1 := runProg_loop_of_halted hfst (by
        have hrem : 6 * x.length + 2 - 1 = 6 * x.length + 1 := by omega
        rw [hrem]
        exact runProg_iter_parity O (6 * x.length + 1) x.length x true (by omega))
      have hstep : 1 + 6 * x.length + 1 = 6 * x.length + 2 := by omega
      have hfuel : 6 * x.length + 2 + 1 = 6 * x.length + 3 := by omega
      rw [hfuel, hstep] at h1
      simpa using h1
    have hseq1 : runProg O (6 * x.length + 7)
        (.seq (.pair (.prim .id) (.prim (.const [true]))) (.loop (.prim .fst) parityStepProg)) x =
        ⟨pairWord x [if x.length % 2 = 0 then true else false], 6 * x.length + 6, [], true⟩ := by
      have h1 := runProg_seq_of_halted hpair (by
        have hrem : 6 * x.length + 6 - 3 = 6 * x.length + 3 := by omega
        rw [hrem]
        exact hloop)
      have hstep : 3 + (6 * x.length + 2) + 1 = 6 * x.length + 6 := by omega
      have hfuel : 6 * x.length + 6 + 1 = 6 * x.length + 7 := by omega
      rw [hfuel, hstep] at h1
      simpa using h1
    have hsnd : runProg O (6 * x.length + 7 - (6 * x.length + 6)) (.prim .snd)
        (pairWord x [if x.length % 2 = 0 then true else false]) =
        ⟨[if x.length % 2 = 0 then true else false], 1, [], true⟩ := by
      have hrem : 6 * x.length + 7 - (6 * x.length + 6) = 1 := by omega
      rw [hrem]
      simp [runProg, evalPrimOp]
    have htop := runProg_seq_of_halted hseq1 hsnd
    have hdec : (if x.length % 2 = 0 then true else false) = decide (x.length % 2 = 0) := by
      by_cases h : x.length % 2 = 0 <;> simp [h]
    have hstep : 6 * x.length + 6 + 1 + 1 = 6 * x.length + 8 := by omega
    have hfuel : 6 * x.length + 7 + 1 = 6 * x.length + 8 := by omega
    rw [hfuel, hstep] at htop
    simpa [checkEvenLenProg, hdec] using htop
  exact (runProg_fuel_mono O checkEvenLenProg x hf (by rw [hbase])).trans hbase

/-- Query-free linear-time `OracleProg` deciding `stageDecisionLang`:
checks `x.all id && decide (64 ≤ x.length) && decide (x.length % 2 = 0)` in `6 * |x| + 147`
steps with zero oracle queries. -/
def stageDecisionProg : OracleProg :=
  .seq
    (.pair
      (.seq (.pair (.prim .isUnary) checkLenGe64Prog) (.prim .andBit))
      checkEvenLenProg)
    (.prim .andBit)

/-- Exact specification of `stageDecisionProg`: halts in `6 * x.length + 147` steps with zero
oracle queries and outputs `[stageDecisionLang x]`. -/
theorem stageDecisionProg_spec (O : Oracle) (x : Word) (fuel : Nat)
    (hf : 6 * x.length + 147 ≤ fuel) :
    runProg O fuel stageDecisionProg x =
      ⟨[stageDecisionLang x], 6 * x.length + 147, [], true⟩ := by
  have h134 : runProg O 134 (.pair (.prim .isUnary) checkLenGe64Prog) x =
      ⟨pairWord [x.all id] [decide (64 ≤ x.length)], 134, [], true⟩ := by
    have hun : runProg O 133 (.prim .isUnary) x = ⟨[x.all id], 1, [], true⟩ := by
      simp [runProg, evalPrimOp]
    have h1 := runProg_pair_of_halted hun (checkLenGe64Prog_spec O x 132 (le_refl _))
    simpa using h1
  have h136 : runProg O 136 (.seq (.pair (.prim .isUnary) checkLenGe64Prog) (.prim .andBit)) x =
      ⟨[x.all id && decide (64 ≤ x.length)], 136, [], true⟩ := by
    have hand : runProg O (135 - 134) (.prim .andBit)
        (pairWord [x.all id] [decide (64 ≤ x.length)]) =
        ⟨[x.all id && decide (64 ≤ x.length)], 1, [], true⟩ := by
      simp [runProg, evalPrimOp]
    have h1 := runProg_seq_of_halted
      ((runProg_fuel_mono O _ x (by omega : 134 ≤ 135) (by rw [h134])).trans h134) hand
    simpa using h1
  have hbase : runProg O (6 * x.length + 147) stageDecisionProg x =
      ⟨[stageDecisionLang x], 6 * x.length + 147, [], true⟩ := by
    have hmid := runProg_pair_of_halted
      ((runProg_fuel_mono O _ x (by omega : 136 ≤ 6 * x.length + 145) (by rw [h136])).trans h136)
      (by
        have hrem : 6 * x.length + 145 - 136 = 6 * x.length + 9 := by omega
        rw [hrem]
        exact checkEvenLenProg_spec O x (6 * x.length + 9) (by omega))
    have hand2 : runProg O (6 * x.length + 145 + 1 - (136 + (6 * x.length + 8) + 1))
        (.prim .andBit)
        (pairWord [x.all id && decide (64 ≤ x.length)] [decide (x.length % 2 = 0)]) =
        ⟨[stageDecisionLang x], 1, [], true⟩ := by
      have hrem : 6 * x.length + 145 + 1 - (136 + (6 * x.length + 8) + 1) = 1 := by omega
      rw [hrem]
      simp [runProg, evalPrimOp, stageDecisionLang]
    have htop := runProg_seq_of_halted hmid hand2
    have hstep : 136 + (6 * x.length + 8) + 1 + 1 + 1 = 6 * x.length + 147 := by omega
    have hfuel : 6 * x.length + 145 + 1 + 1 = 6 * x.length + 147 := by omega
    rw [hfuel, hstep] at htop
    simpa [stageDecisionProg] using htop
  exact (runProg_fuel_mono O stageDecisionProg x hf (by rw [hbase])).trans hbase

/-- `stageDecisionLang` is decidable in linear deterministic time `DTIME^O(6 * n + 147)` relative
to EVERY oracle `O` (with zero oracle queries). -/
theorem stageDecisionLang_inDTIMERel (O : Oracle) :
    InDTIMERel O (fun n => 6 * n + 147) stageDecisionLang := by
  refine ⟨stageDecisionProg, fun x => ?_⟩
  rw [stageDecisionProg_spec O x (6 * x.length + 147) (le_refl _)]
  exact ⟨rfl, rfl⟩

/-- `stageDecisionLang` belongs to `P^O` (`InPRel O`) for every oracle `O`, and in particular
belongs to `P^{it89LimitOracle}`. -/
theorem stageDecisionLang_inPRel (O : Oracle) : InPRel O stageDecisionLang :=
  ⟨fun n => 6 * n + 147, ⟨147, 1, fun n => by simp; omega⟩, stageDecisionLang_inDTIMERel O⟩

/-- Syntactic padding of an `OracleProg` by an unreachable `else` branch carrying `unary k`:
preserves exact semantics with `+2` step overhead while providing infinitely many distinct
`Encodable` program codes for the same program `p`. -/
def padProg (k : Nat) (p : OracleProg) : OracleProg :=
  .ite (.prim (.const [true])) p (.prim (.const (unary k)))

/-- `padProg · p` is injective in the padding index `k`. -/
theorem padProg_injective (p : OracleProg) : Function.Injective (fun k => padProg k p) := by
  intro k₁ k₂ h
  injection h with _ _ h3
  injection h3 with h4
  injection h4 with h5
  have := congrArg List.length h5
  simpa [unary_length] using this

/-- Every `OracleProg` `p` has a padded copy `padProg k p` whose `Encodable.encode` code is at
least any given threshold `N`. -/
theorem exists_padProg_code_ge (p : OracleProg) (N : Nat) :
    ∃ k : Nat, N ≤ Encodable.encode (padProg k p) := by
  by_contra h
  push Not at h
  let g : Nat → Nat := fun k => Encodable.encode (padProg k p)
  have hginj : Function.Injective g := fun a b hab =>
    padProg_injective p (Encodable.encode_injective hab)
  have hsub : (Finset.range (N + 1)).image g ⊆ Finset.range N := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (h k)
  have hcard1 : ((Finset.range (N + 1)).image g).card = N + 1 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_range]
  have hcard2 : ((Finset.range (N + 1)).image g).card ≤ (Finset.range N).card :=
    Finset.card_le_card hsub
  rw [hcard1, Finset.card_range] at hcard2
  omega

/-- Running `padProg k p` with `fuel + 2` steps reproduces the exact output and halting behavior of
running `p` with `fuel` steps. -/
theorem runProg_padProg (O : Oracle) (fuel k : Nat) (p : OracleProg) (x : Word) :
    (runProg O (fuel + 2) (padProg k p) x).halted = (runProg O fuel p x).halted ∧
    (runProg O (fuel + 2) (padProg k p) x).output = (runProg O fuel p x).output := by
  have h1 : fuel + 2 = (fuel + 1) + 1 := by omega
  rw [h1]
  simp [padProg, runProg, evalPrimOp]

/-- **Master Super-Polynomial Search Lower Bound (`it89_no_search_of_sub_diagBudget`):**
For ANY time bound `T : Nat → Nat` satisfying `∃ n₀, ∀ n ≥ n₀, T n + 2 ≤ diagBudget n`, NO
deterministic `OracleProg` solves `SearchProblemRel it89LimitOracle T (needleRel it89LimitOracle)`. -/
theorem it89_no_search_of_sub_diagBudget {T : Nat → Nat}
    (hDom : DominatedBy (fun n => T n + 2) diagBudget) :
    ¬SearchProblemRel it89LimitOracle T (needleRel it89LimitOracle) := by
  rintro ⟨p, hp⟩
  rcases hDom with ⟨n₀, hn₀⟩
  rcases exists_padProg_code_ge p n₀ with ⟨k, hk⟩
  set e := Encodable.encode (padProg k p)
  set n := stageLen e
  have hge : n₀ ≤ n := by
    have h1 : e ≤ stageLen e := by simp [stageLen]; omega
    exact Nat.le_trans hk h1
  have hTle : T n + 2 ≤ diagBudget n := hn₀ n hge
  have hex : ∃ w : Word, needleRel it89LimitOracle (unary n) w :=
    ⟨stageNeedle e, by simp [stageNeedle_length, n],
      (it89LimitOracle_iff _).mpr ⟨e, rfl⟩⟩
  have hsolve := hp (unary n) hex
  simp only [unary_length] at hsolve
  have hpad := runProg_padProg it89LimitOracle (T n) k p (unary n)
  have hpadHalt : (runProg it89LimitOracle (T n + 2) (padProg k p) (unary n)).halted = true :=
    hpad.1.trans hsolve.1
  have hmono := runProg_fuel_mono it89LimitOracle (padProg k p) (unary n) hTle hpadHalt
  have hout : (runProg it89LimitOracle (diagBudget n) (decodeProg e) (unary n)).output =
      (runProg it89LimitOracle (T n) p (unary n)).output := by
    rw [show decodeProg e = padProg k p from decodeProg_encode (padProg k p), hmono, hpad.2]
  have hvalid : needleRel it89LimitOracle (unary n)
      (runProg it89LimitOracle (diagBudget n) (decodeProg e) (unary n)).output := by
    rw [hout]
    exact hsolve.2
  rcases hvalid with ⟨huniq, hO⟩
  have hlen : (runProg it89LimitOracle (diagBudget n) (decodeProg e) (unary n)).output.length =
      stageLen e := by
    have := congrArg List.length huniq
    simpa [unary_length, n] using this.symm
  have heq := (it89LimitOracle_unique_at_stage e _ hlen).mp hO
  exact it89LimitOracle_defeats_stage e heq

/-- Every `2 ^ (n / (c * Nat.log 2 n + 1))` bound (with `c ≥ 1`) is eventually strictly dominated
by `diagBudget n = 2 ^ (n / 2)` (with `+ 2` headroom). -/
theorem exp_n_div_clog_dominated (c : Nat) (hc : 1 ≤ c) :
    DominatedBy (fun n => 2 ^ (n / (c * Nat.log 2 n + 1)) + 2) diagBudget := by
  refine ⟨16, fun n hn => ?_⟩
  have hlog : 4 ≤ Nat.log 2 n := by
    have h16 : 2 ^ 4 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : n ≠ 0)).mpr h16
  have hden : 3 ≤ c * Nat.log 2 n + 1 := by nlinarith
  have hdiv : n / (c * Nat.log 2 n + 1) ≤ n / 3 :=
    Nat.div_le_div_left hden (by omega)
  have hexp : n / 3 + 1 ≤ n / 2 := by omega
  have hpow1 : 2 ^ (n / (c * Nat.log 2 n + 1)) ≤ 2 ^ (n / 3) :=
    Nat.pow_le_pow_right (by omega) hdiv
  have hpow2 : 2 ^ (n / 3) + 2 ≤ 2 ^ (n / 3 + 1) := by
    have hge2 : 2 ≤ 2 ^ (n / 3) := by
      have h1 : 1 ≤ n / 3 := by omega
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n / 3) := Nat.pow_le_pow_right (by omega) h1
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hpow3 : 2 ^ (n / 3 + 1) ≤ 2 ^ (n / 2) :=
    Nat.pow_le_pow_right (by omega) hexp
  simp only [diagBudget]
  omega

/-- Every `2 ^ (c * Nat.sqrt n)` bound is eventually dominated by `diagBudget n = 2 ^ (n / 2)`
(with `+ 2` headroom). -/
theorem exp_csqrt_dominated (c : Nat) :
    DominatedBy (fun n => 2 ^ (c * Nat.sqrt n) + 2) diagBudget := by
  refine ⟨(4 * c + 4) ^ 2, fun n hn => ?_⟩
  have hs_ge : 4 * c + 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
  have hs_sq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hexp : c * Nat.sqrt n + 1 ≤ n / 2 := by
    have h2 : 2 * (c * Nat.sqrt n + 1) ≤ Nat.sqrt n * Nat.sqrt n := by nlinarith
    omega
  have hpow1 : 2 ^ (c * Nat.sqrt n) + 2 ≤ 2 ^ (c * Nat.sqrt n + 1) + 1 := by
    rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ (c * Nat.sqrt n) := Nat.one_le_pow _ 2 (by omega)
    omega
  by_cases hc0 : c = 0
  · subst hc0
    have h4 : 2 ≤ n / 2 := by omega
    have hge4 : 4 ≤ 2 ^ (n / 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) h4
    simp only [Nat.zero_mul, Nat.pow_zero, diagBudget]
    omega
  · have hc1 : 1 ≤ c := by omega
    have hge1 : 1 ≤ c * Nat.sqrt n := Nat.mul_le_mul hc1 (by omega : 1 ≤ Nat.sqrt n)
    have hge2 : 2 ≤ 2 ^ (c * Nat.sqrt n) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c * Nat.sqrt n) := Nat.pow_le_pow_right (by omega) hge1
    have hadd : 2 ^ (c * Nat.sqrt n) + 2 ≤ 2 ^ (c * Nat.sqrt n + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    have hpow2 : 2 ^ (c * Nat.sqrt n + 1) ≤ 2 ^ (n / 2) :=
      Nat.pow_le_pow_right (by omega) hexp
    simp only [diagBudget]
    omega

private theorem cube_le_two_pow (m : Nat) (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
        nlinarith
      rw [hpow]
      omega

/-- Every `QuasiPolyBound T` (`n^{O(log n)}`) is eventually dominated by `diagBudget n = 2 ^ (n / 2)`
(with `+ 2` headroom). -/
theorem quasiPolyBound_dominated {T : Nat → Nat} (hQ : QuasiPolyBound T) :
    DominatedBy (fun n => T n + 2) diagBudget := by
  rcases hQ with ⟨c, hc⟩
  refine ⟨2 ^ (8 * c + 16), fun n hn => ?_⟩
  set m := Nat.log 2 (n + 2)
  have hm_ge : 8 * c + 16 ≤ m := by
    have hle : 2 ^ (8 * c + 16) ≤ n + 2 := by omega
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : n + 2 ≠ 0)).mpr hle
  have h2m_le : 2 ^ m ≤ n + 2 := Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hlt : n + 2 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
  have hTn : T n ≤ 2 ^ (c * (m + 1) ^ 2) := by
    calc T n ≤ (n + 2) ^ (c * (m + 1)) := hc n
      _ ≤ (2 ^ (m + 1)) ^ (c * (m + 1)) := Nat.pow_le_pow_left (Nat.le_of_lt hlt) _
      _ = 2 ^ ((m + 1) * (c * (m + 1))) := (Nat.pow_mul 2 (m + 1) (c * (m + 1))).symm
      _ = 2 ^ (c * (m + 1) ^ 2) := by congr 1; ring
  have hcube : m ^ 3 ≤ 2 ^ m := cube_le_two_pow m (by omega)
  have hexp : c * (m + 1) ^ 2 + 1 ≤ n / 2 := by
    have h1 : 2 * (c * (m + 1) ^ 2 + 1) + 2 ≤ m ^ 3 := by nlinarith
    omega
  by_cases hc0 : c = 0
  · subst hc0
    have h4 : 2 ≤ n / 2 := by
      have : 4 ≤ 2 ^ 16 := by decide
      have : 2 ^ 16 ≤ n := by simpa using hn
      omega
    have hge4 : 4 ≤ 2 ^ (n / 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) h4
    simp only [Nat.zero_mul, Nat.pow_zero] at hTn
    simp only [diagBudget]
    omega
  · have hc1 : 1 ≤ c := by omega
    have hge1 : 1 ≤ c * (m + 1) ^ 2 := Nat.mul_le_mul hc1 (Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m))
    have hge2 : 2 ≤ 2 ^ (c * (m + 1) ^ 2) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c * (m + 1) ^ 2) := Nat.pow_le_pow_right (by omega) hge1
    have hadd : 2 ^ (c * (m + 1) ^ 2) + 2 ≤ 2 ^ (c * (m + 1) ^ 2 + 1) := by
      have hsucc : 2 ^ (c * (m + 1) ^ 2 + 1) = 2 * 2 ^ (c * (m + 1) ^ 2) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow2 : 2 ^ (c * (m + 1) ^ 2 + 1) ≤ 2 ^ (n / 2) :=
      Nat.pow_le_pow_right (by omega) hexp
    simp only [diagBudget]
    omega

/-- Every `PolyBound T` is a `QuasiPolyBound T`. -/
theorem polyBound_to_quasiPolyBound {T : Nat → Nat} (hP : PolyBound T) :
    QuasiPolyBound T := by
  rcases hP with ⟨c, k, hck⟩
  refine ⟨c + k + 1, fun n => ?_⟩
  have hc_pow : c ≤ (n + 2) ^ c := by
    calc c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
  have h1 : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have h2 : c * (n + 1) ^ k + c ≤ (n + 2) ^ (c + k + 1) := by
    have ha : c * (n + 1) ^ k ≤ (n + 2) ^ c * (n + 2) ^ k := Nat.mul_le_mul hc_pow h1
    have hb : (n + 2) ^ c ≤ (n + 2) ^ c * (n + 2) ^ k :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hpow : (n + 2) ^ (c + k + 1) = (n + 2) ^ c * (n + 2) ^ k * (n + 2) := by
      rw [Nat.pow_succ, Nat.pow_add]
    nlinarith
  have hexp : c + k + 1 ≤ (c + k + 1) * (Nat.log 2 (n + 2) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact Nat.le_trans (hck n) (Nat.le_trans h2 (Nat.pow_le_pow_right (by omega) hexp))

/-- **Flagship Theorem 2 — Impagliazzo–Tardos Super-Polynomial Oracle Separation
(`it89_superpoly_oracle_decision_fast_search_hard`):**
There exists a concrete oracle `O* = it89LimitOracle` and an `NP^{O*}` search relation
`R = needleRel O*` with exact domain decision language `L = stageDecisionLang` such that:
1. **Stagewise totality:** For every stage `e : Nat`, `R (unary (stageLen e))` has a valid
   witness `stageNeedle e` (of length `stageLen e = 64 + 2 * e`);
2. **`NP^{O*}` membership:** `NPRelationRel O* R`;
3. **Fast `P^{O*}` decision:** `DecidesRelationDomain R L`, `InDTIMERel O* (fun n => 6 * n + 146) L`,
   and `InPRel O* L`;
4. **Super-polynomial search hardness:** NO deterministic clocked `OracleProg` solves
   `SearchProblemRel O* T R` within:
   - `T(n) = 2 ^ (n / (c * Nat.log 2 n + 1))` for ANY `c ≥ 1`,
   - `T(n) = 2 ^ (c * Nat.sqrt n)` for ANY `c : Nat`,
   - ANY quasi-polynomial time bound `QuasiPolyBound T` (`n^{O(log n)}`), or
   - ANY polynomial time bound `PolyBound T`! -/
theorem it89_superpoly_oracle_decision_fast_search_hard :
    ∃ (O : Oracle) (R : Word → Word → Prop) (L : Lang),
      (∀ e : Nat, ∃ w : Word, w.length = stageLen e ∧ R (unary (stageLen e)) w) ∧
      NPRelationRel O R ∧
      DecidesRelationDomain R L ∧
      InDTIMERel O (fun n => 6 * n + 147) L ∧
      InPRel O L ∧
      (∀ c : Nat, 1 ≤ c →
        ¬SearchProblemRel O (fun n => 2 ^ (n / (c * Nat.log 2 n + 1))) R) ∧
      (∀ c : Nat, ¬SearchProblemRel O (fun n => 2 ^ (c * Nat.sqrt n)) R) ∧
      (∀ T : Nat → Nat, QuasiPolyBound T → ¬SearchProblemRel O T R) ∧
      (∀ T : Nat → Nat, PolyBound T → ¬SearchProblemRel O T R) := by
  refine ⟨it89LimitOracle, needleRel it89LimitOracle, stageDecisionLang, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro e
    exact ⟨stageNeedle e, stageNeedle_length e,
      ⟨by simp [stageNeedle_length], (it89LimitOracle_iff _).mpr ⟨e, rfl⟩⟩⟩
  · exact needleRel_in_NPRelationRel it89LimitOracle
  · exact stageDecisionLang_decides_domain
  · exact stageDecisionLang_inDTIMERel it89LimitOracle
  · exact stageDecisionLang_inPRel it89LimitOracle
  · intro c hc
    exact it89_no_search_of_sub_diagBudget (exp_n_div_clog_dominated c hc)
  · intro c
    exact it89_no_search_of_sub_diagBudget (exp_csqrt_dominated c)
  · intro T hQ
    exact it89_no_search_of_sub_diagBudget (quasiPolyBound_dominated hQ)
  · intro T hP
    exact it89_no_search_of_sub_diagBudget (quasiPolyBound_dominated (polyBound_to_quasiPolyBound hP))

/-! ## Section 4: Contrast — Prefix Self-Reducibility Collapses Search to `n` Decision Calls -/

/-- A Boolean oracle `D : Word → Bool` is a prefix-extension decision oracle for a witness
predicate `R : Word → Prop` at length `n` iff for every prefix `u` of length `≤ n`,
`D u = true` iff `u` extends to some length-`n` valid witness `u ++ v`. -/
def IsPrefixOracle (n : Nat) (R : Word → Prop) (D : Word → Bool) : Prop :=
  ∀ u : Word, u.length ≤ n → (D u = true ↔ ∃ v : Word, u.length + v.length = n ∧ R (u ++ v))

/-- Adaptive binary prefix-search decision tree extending prefix `u` by `k` remaining bits using
a prefix-extension decision oracle `D : Word → Bool`. -/
def prefixSearchTree : Word → Nat → OracleQueryTree Word Word
  | u, 0 => .leaf u
  | u, k + 1 =>
      .branch (u ++ [true])
        (prefixSearchTree (u ++ [false]) k)
        (prefixSearchTree (u ++ [true]) k)

/-- Exact depth of `prefixSearchTree u k` is `k`. -/
@[simp] theorem prefixSearchTree_depth (u : Word) (k : Nat) :
    (prefixSearchTree u k).depth = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
      simp only [prefixSearchTree, OracleQueryTree.depth, ih, Nat.max_self]
      omega

/-- Along every oracle `D`, `prefixSearchTree u k` issues exact length `k` queries. -/
theorem prefixSearchTree_trace_length (D : Word → Bool) (u : Word) (k : Nat) :
    ((prefixSearchTree u k).trace D).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
      simp only [prefixSearchTree, OracleQueryTree.trace, List.length_cons]
      split <;> simp [ih]

/-- Length invariant: `prefixSearchTree u k` always outputs a word of length `u.length + k`. -/
theorem prefixSearchTree_eval_length (D : Word → Bool) (u : Word) (k : Nat) :
    ((prefixSearchTree u k).eval D).length = u.length + k := by
  induction k generalizing u with
  | zero => simp [prefixSearchTree, OracleQueryTree.eval]
  | succ k ih =>
      simp only [prefixSearchTree, OracleQueryTree.eval]
      split <;> simp [ih] <;> omega

private theorem prefixSearchTree_correct_aux (n : Nat) (R : Word → Prop) (D : Word → Bool)
    (hD : IsPrefixOracle n R D) (k : Nat) (u : Word) (huk : u.length + k = n)
    (hExt : ∃ v : Word, u.length + v.length = n ∧ R (u ++ v)) :
    R ((prefixSearchTree u k).eval D) := by
  induction k generalizing u with
  | zero =>
      rcases hExt with ⟨v, hvlen, hR⟩
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hv0
      simpa [prefixSearchTree, OracleQueryTree.eval] using hR
  | succ k ih =>
      simp only [prefixSearchTree, OracleQueryTree.eval]
      have hlen1 : (u ++ [true]).length ≤ n := by simp; omega
      have hlen0 : (u ++ [false]).length ≤ n := by simp; omega
      cases htrue : D (u ++ [true]) with
      | true =>
          simp only [↓reduceIte]
          have hExt1 : ∃ v : Word, (u ++ [true]).length + v.length = n ∧ R ((u ++ [true]) ++ v) :=
            (hD (u ++ [true]) hlen1).mp htrue
          exact ih (u ++ [true]) (by simp; omega) hExt1
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hExt with ⟨v, hvlen, hR⟩
          cases v with
          | nil =>
              simp at hvlen
              omega
          | cons b bs =>
              cases b with
              | true =>
                  have h1 : D (u ++ [true]) = true :=
                    (hD (u ++ [true]) hlen1).mpr
                      ⟨bs, by simp at hvlen ⊢; omega, by simpa [List.append_assoc] using hR⟩
                  rw [htrue] at h1
                  exact Bool.noConfusion h1
              | false =>
                  have hExt0 : ∃ v' : Word, (u ++ [false]).length + v'.length = n ∧
                      R ((u ++ [false]) ++ v') :=
                    ⟨bs, by simp at hvlen ⊢; omega, by simpa [List.append_assoc] using hR⟩
                  exact ih (u ++ [false]) (by simp; omega) hExt0

/-- One adaptive step of the clocked prefix-search `OracleProg` on `pairWord (unary n) u`:
queries `D (u ++ [true])` and extends `u` by `true` if accepted, otherwise by `false`. -/
def prefixSearchStepProg : OracleProg :=
  .ite
    (.seq (.seq (.prim .snd) (.prim (.snocBit true))) .query)
    (.pair (.prim .fst) (.seq (.prim .snd) (.prim (.snocBit true))))
    (.pair (.prim .fst) (.seq (.prim .snd) (.prim (.snocBit false))))

/-- Concrete clocked `OracleProg` implementing `n`-query binary prefix search on input `unary n`
against a prefix-extension oracle `D`. -/
def prefixSearchProg : OracleProg :=
  .seq
    (.seq
      (.pair (.prim .id) (.prim (.const [])))
      (.loop (.prim .fst) prefixSearchStepProg))
    (.prim .snd)

private theorem runProg_prefixSearchStep (D : Oracle) (rem : Nat) (x u : Word) (hrem : 11 ≤ rem) :
    let b := D (u ++ [true])
    runProg D rem prefixSearchStepProg (pairWord x u) =
      ⟨pairWord x (u ++ [b]), 11, [u ++ [true]], true⟩ := by
  have h11 : runProg D 11 prefixSearchStepProg (pairWord x u) =
      ⟨pairWord x (u ++ [D (u ++ [true])]), 11, [u ++ [true]], true⟩ := by
    cases hD : D (u ++ [true]) <;>
      simp [prefixSearchStepProg, runProg, evalPrimOp, hD]
  exact (runProg_fuel_mono D prefixSearchStepProg (pairWord x u) hrem (by rw [h11])).trans h11

private theorem runProg_iter_prefixSearch (D : Oracle) (rem k : Nat) (x u : Word)
    (hrem : 12 * k ≤ rem) :
    runProg.iter D prefixSearchStepProg rem k (pairWord x u) =
      ⟨pairWord x ((prefixSearchTree u k).eval D), 12 * k, (prefixSearchTree u k).trace D, true⟩ := by
  induction k generalizing rem u with
  | zero =>
      simp [runProg.iter, prefixSearchTree, OracleQueryTree.eval, OracleQueryTree.trace]
  | succ k ih =>
      have hnz : rem ≠ 0 := by omega
      unfold runProg.iter
      simp only [hnz, ↓reduceIte]
      rw [runProg_prefixSearchStep D (rem - 1) x u (by omega)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih (rem - 1 - 11) (u ++ [D (u ++ [true])]) (by omega)]
      cases hD : D (u ++ [true]) <;>
        simp only [hD, prefixSearchTree, OracleQueryTree.eval, OracleQueryTree.trace,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      · congr 1; omega
      · congr 1; omega

/-- Exact specification of `prefixSearchProg`: on input `unary n`, it halts in `12 * n + 8` steps,
issues exact `n` queries matching `(prefixSearchTree [] n).trace D`, and outputs
`(prefixSearchTree [] n).eval D`. -/
theorem prefixSearchProg_spec (D : Oracle) (n : Nat) (fuel : Nat) (hf : 12 * n + 8 ≤ fuel) :
    let r := runProg D fuel prefixSearchProg (unary n)
    r.halted = true ∧
    r.output = (prefixSearchTree [] n).eval D ∧
    r.queries.length = n ∧
    r.steps = 12 * n + 8 := by
  have hbase : runProg D (12 * n + 8) prefixSearchProg (unary n) =
      ⟨(prefixSearchTree [] n).eval D, 12 * n + 8, (prefixSearchTree [] n).trace D, true⟩ := by
    have hpair : runProg D (12 * n + 6) (.pair (.prim .id) (.prim (.const []))) (unary n) =
        ⟨pairWord (unary n) [], 3, [], true⟩ := by
      have h3 : runProg D 3 (.pair (.prim .id) (.prim (.const []))) (unary n) =
          ⟨pairWord (unary n) [], 3, [], true⟩ := by
        simp [runProg, evalPrimOp]
      exact (runProg_fuel_mono D _ _ (by omega) (by rw [h3])).trans h3
    have hloop : runProg D (12 * n + 3) (.loop (.prim .fst) prefixSearchStepProg)
        (pairWord (unary n) []) =
        ⟨pairWord (unary n) ((prefixSearchTree [] n).eval D), 12 * n + 2,
          (prefixSearchTree [] n).trace D, true⟩ := by
      have hfst : runProg D (12 * n + 2) (.prim .fst) (pairWord (unary n) []) =
          ⟨unary n, 1, [], true⟩ := by
        simp [runProg, evalPrimOp]
      have h1 := runProg_loop_of_halted hfst (by
        have hrem : 12 * n + 2 - 1 = 12 * n + 1 := by omega
        rw [hrem, unary_length]
        exact runProg_iter_prefixSearch D (12 * n + 1) n (unary n) [] (by omega))
      have hstep : 1 + 12 * n + 1 = 12 * n + 2 := by omega
      have hfuel : 12 * n + 2 + 1 = 12 * n + 3 := by omega
      rw [hfuel, hstep] at h1
      simpa using h1
    have hseq1 : runProg D (12 * n + 7)
        (.seq (.pair (.prim .id) (.prim (.const [])))
          (.loop (.prim .fst) prefixSearchStepProg)) (unary n) =
        ⟨pairWord (unary n) ((prefixSearchTree [] n).eval D), 12 * n + 6,
          (prefixSearchTree [] n).trace D, true⟩ := by
      have h1 := runProg_seq_of_halted hpair (by
        have hrem : 12 * n + 6 - 3 = 12 * n + 3 := by omega
        rw [hrem]
        exact hloop)
      have hstep : 3 + (12 * n + 2) + 1 = 12 * n + 6 := by omega
      have hfuel : 12 * n + 6 + 1 = 12 * n + 7 := by omega
      rw [hfuel, hstep] at h1
      simpa using h1
    have hsnd : runProg D (12 * n + 7 - (12 * n + 6)) (.prim .snd)
        (pairWord (unary n) ((prefixSearchTree [] n).eval D)) =
        ⟨(prefixSearchTree [] n).eval D, 1, [], true⟩ := by
      have hrem : 12 * n + 7 - (12 * n + 6) = 1 := by omega
      rw [hrem]
      simp [runProg, evalPrimOp]
    have htop := runProg_seq_of_halted hseq1 hsnd
    have hstep : 12 * n + 6 + 1 + 1 = 12 * n + 8 := by omega
    have hfuel : 12 * n + 7 + 1 = 12 * n + 8 := by omega
    rw [hfuel, hstep] at htop
    simpa [prefixSearchProg, List.append_nil] using htop
  have hmono := runProg_fuel_mono D prefixSearchProg (unary n) hf (by rw [hbase])
  rw [hmono, hbase]
  exact ⟨rfl, rfl, prefixSearchTree_trace_length D [] n, rfl⟩

/-- **Prefix Self-Reducibility Polynomial-Overhead Contrast
(`it89_self_reducible_search_poly_overhead`):**
Contrast with `it89_search_vs_np_decision_query_lb` and
`it89_superpoly_oracle_decision_fast_search_hard`: whenever a length-`n` witness relation `R`
admits a prefix-extension decision oracle `D` (`IsPrefixOracle n R D`) whose each query costs at
most `T_dec` steps:
1. The adaptive decision tree `prefixSearchTree [] n` has exact depth `n`, recovers a valid
   length-`n` witness whenever one exists, and incurs total decision-oracle cost at most
   **`n * T_dec`** (only a factor-`n` multiplicative overhead over decision!);
2. The concrete clocked `OracleProg` `prefixSearchProg` recovers that exact witness on `unary n`
   in `12 * n + 8` steps making exact `n` queries to `D`. -/
theorem it89_self_reducible_search_poly_overhead (n T_dec : Nat) (R : Word → Prop) (D : Oracle)
    (hD : IsPrefixOracle n R D)
    (hEx : ∃ w : Word, w.length = n ∧ R w) :
    let t := prefixSearchTree [] n
    let r := runProg D (12 * n + 8) prefixSearchProg (unary n)
    t.depth = n ∧
    (t.trace D).length = n ∧
    (t.trace D).length * T_dec ≤ n * T_dec ∧
    (t.eval D).length = n ∧
    R (t.eval D) ∧
    r.halted = true ∧
    r.output = t.eval D ∧
    r.queries.length = n ∧
    R r.output := by
  have hR : R ((prefixSearchTree [] n).eval D) := by
    apply prefixSearchTree_correct_aux n R D hD n [] (by simp)
    rcases hEx with ⟨w, hwlen, hRw⟩
    exact ⟨w, by simpa using hwlen, by simpa using hRw⟩
  have hlen : ((prefixSearchTree [] n).eval D).length = n := by
    simpa using prefixSearchTree_eval_length D [] n
  have htr : ((prefixSearchTree [] n).trace D).length = n :=
    prefixSearchTree_trace_length D [] n
  have hprog := prefixSearchProg_spec D n (12 * n + 8) (le_refl _)
  refine ⟨prefixSearchTree_depth [] n, htr, by rw [htr], hlen, hR,
    hprog.1, hprog.2.1, hprog.2.2.1, hprog.2.1.symm ▸ hR⟩

end PNP.IT89
