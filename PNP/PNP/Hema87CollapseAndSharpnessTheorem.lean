/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hema87CensusOracleElimCore

/-!
# Hemachandra (1987) Strong Exponential Hierarchy Collapse and Sharpness

This module establishes the headline collapse theorem of Lane A. Hemachandra,
*"The Strong Exponential Hierarchy Collapses"* (2nd Annual Structure in Complexity Theory
Conference / STOC 1987, `doi:10.1109/psct.1987.10319270`; *J. Comput. System Sci.*
**39**(3):299–322, 1989), together with quantitative sharpness theorems and kernel-checked
computational witnesses:

1. **Flagship Theorem 3 — Collapse of the Strong Exponential Hierarchy**:
   - `hema87_np_ne_eq_p_ne`: `NP^{NE} = P^{NE}`.
   - `hema87_co_np_ne_eq_p_ne`: `co-NP^{NE} = P^{NE}` and `NP^{NE}` is closed under complement.
   - `hema87_seh_collapse_level`: for every `k ≥ 2`, `SEH k L ↔ InP_NE L`.
   - `hema87_strong_exp_hierarchy_collapses`: the entire Strong Exponential Hierarchy
     `SEH = ⋃_k SEH_k` collapses to `P^{NE}`.
   - `hema87_seh_poly_adaptive_queries` & `hema87_p_ne_eq_poly_adaptive`: every language in `SEH`
     is decided in deterministic polynomial time with polynomially many adaptive queries to a
     single `ConcreteNE` oracle, and `P^{NE}_{||} ⊆ P^{NE}`.

2. **Flagship Theorem 4 — Sharpness Counterexamples and Concrete Kernel-Checked Witnesses**:
   - **Census-Size Blowup Sharpness (`census_blowup_sharpness`)**: on the dense `ConcreteNE`
     oracle `denseOracle`, `oracleCensus denseOracle m = 2 ^ (m + 1) - 1`, so any exact witness
     certificate list has length `≥ 2 ^ (m + 1) - 1` — beating every polynomial `c * (m + 1) ^ d`
     for sufficiently large `m` while fitting inside `2 ^ (m + 1)` (`NE`). This quantitatively
     isolates why the Census Technique collapses `SEH` (`NP^{NE} = P^{NE}`) yet fails to collapse
     the Polynomial Hierarchy (`NP^{NP}` vs `P^{NP}`).
   - **Under-Counting Unsoundness Sharpness (`undercount_census_unsound`)**: on an explicit 3-bit
     oracle `sharpOracle3` with `oracleCensus sharpOracle3 3 = 3` and a concrete well-clocked
     negative-query `NP^A` machine `negQueryMachine3`, exact census `C = 3` faithfully rejects `[]`,
     whereas supplying an under-counted census `C' = 2 < 3` yields a **false positive** by omitting
     a true oracle element from the witness table.
   - **Kernel-Checked `rfl`/`decide` Witnesses**: concrete binary-search executions on oracles over
     `{0, 1}^{≤ 2}` and `{0, 1}^{≤ 3}` (finding `oracleCensus = 5` in `4` adaptive queries) and
     end-to-end `AcceptWithCensus` positive/negative certificates verified by `decide`.
-/

namespace PNP.Hema87

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton (wordsOfLen wordsUpTo)
open PNP.OracleComplexityClasses (pairWord unpairWord)

/-! ## Section 1: Flagship Theorem 3 — Hemachandra (1987) Collapse of `SEH` -/

/-- **Hemachandra (1987), Main Collapse (`NP^{NE} = P^{NE}`):**
a language lies in `NP^{NE}` if and only if it lies in `P^{NE}`. -/
theorem hema87_np_ne_eq_p_ne (L : Word → Bool) : InNP_NE L ↔ InP_NE L :=
  ⟨np_ne_subset_p_ne, p_ne_subset_np_ne⟩

/-- **`co-NP^{NE} = P^{NE}`:** the complement of a language lies in `NP^{NE}` if and only if
the language lies in `P^{NE}`. -/
theorem hema87_co_np_ne_eq_p_ne (L : Word → Bool) :
    InNP_NE (fun x => !L x) ↔ InP_NE L := by
  constructor
  · intro h
    have hcomp : InP_NE (fun x => !L x) := np_ne_subset_p_ne h
    have hdbl : InP_NE (fun x => !(!L x)) := p_ne_compl_closed hcomp
    have heq : (fun x => !(!L x)) = L := funext fun x => Bool.not_not (L x)
    rwa [heq] at hdbl
  · intro h
    exact p_ne_subset_np_ne (p_ne_compl_closed h)

/-- Closure of `NP^{NE}` under complement (`NP^{NE} = co-NP^{NE}`). -/
theorem hema87_np_ne_compl_closed {L : Word → Bool} (h : InNP_NE L) :
    InNP_NE (fun x => !L x) :=
  (hema87_co_np_ne_eq_p_ne L).mpr (np_ne_subset_p_ne h)

/-- **Inductive Collapse of Every Level `SEH k` (`k ≥ 2`):**
for every `k ≥ 2` and every language `L`, `SEH k L ↔ InP_NE L`. -/
theorem hema87_seh_collapse_level :
    ∀ (k : Nat), 2 ≤ k → ∀ (L : Word → Bool), SEH k L ↔ InP_NE L := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    intro L
    exact Iff.rfl
  | succ m ih =>
    intro L
    cases m with
    | zero =>
      -- `2 + 1 = 3`: `SEH 3 L = InNP_NE L ↔ InP_NE L`.
      exact hema87_np_ne_eq_p_ne L
    | succ m' =>
      -- `2 + (m' + 2) = m' + 4`: `SEH (m' + 4) L = InNPClass (SEH (m' + 3)) L`.
      have hidx : 2 + (m' + 1 + 1) = m' + 4 := by omega
      have hprev : 2 + (m' + 1) = m' + 3 := by omega
      rw [hidx]
      constructor
      · rintro ⟨B, hB, hNP⟩
        have hB_pne : InP_NE B := (ih (by omega) B).mp (by rwa [hprev])
        obtain ⟨A, hA, hPB⟩ := hB_pne
        exact np_ne_subset_p_ne ⟨A, hA, inNPOracle_comp_inPOracle hPB hNP⟩
      · intro hP
        exact seh_mono (by omega : 2 ≤ m' + 4) hP

/-- **`SEH = P^{NE}`:** the union of all levels of the Strong Exponential Hierarchy equals `P^{NE}`. -/
theorem hema87_seh_eq_p_ne (L : Word → Bool) : InSEH L ↔ InP_NE L := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h2 : 2 ≤ k
    · exact (hema87_seh_collapse_level k h2 L).mp hk
    · exact seh_mono (by omega : k ≤ 2) hk
  · intro hP
    exact ⟨2, hP⟩

/-- **Flagship Theorem 3 — Hemachandra (1987) Strong Exponential Hierarchy Collapse:**
bundles the level-by-level collapse `∀ k ≥ 2, SEH_k = P^{NE}`, the full hierarchy collapse
`SEH = P^{NE}`, `NP^{NE} = P^{NE}`, `co-NP^{NE} = P^{NE}`, and complement closure of `P^{NE}`. -/
theorem hema87_strong_exp_hierarchy_collapses :
    (∀ k : Nat, 2 ≤ k → ∀ L : Word → Bool, SEH k L ↔ InP_NE L) ∧
    (∀ L : Word → Bool, InSEH L ↔ InP_NE L) ∧
    (∀ L : Word → Bool, InNP_NE L ↔ InP_NE L) ∧
    (∀ L : Word → Bool, InNP_NE (fun x => !L x) ↔ InP_NE L) ∧
    (∀ L : Word → Bool, InP_NE L → InP_NE (fun x => !L x)) :=
  ⟨hema87_seh_collapse_level, hema87_seh_eq_p_ne, hema87_np_ne_eq_p_ne,
    hema87_co_np_ne_eq_p_ne, fun _ => p_ne_compl_closed⟩

/-- **Quantitative Adaptive-Query Collapse (`SEH ⊆ P^{NE}_{[poly]}`):**
every language in `SEH` is decided in deterministic polynomial time using polynomially many
(`≤ c * (|x| + 1)^d + 2`) adaptive queries to a single `ConcreteNE` oracle. -/
theorem hema87_seh_poly_adaptive_queries {L : Word → Bool} (hL : InSEH L) :
    ∃ (U : Word → Bool) (c d : Nat), ConcreteNE U ∧
      InPOracleBounded U (fun n => c * (n + 1) ^ d + 2) L := by
  have hNP : InNP_NE L := p_ne_subset_np_ne ((hema87_seh_eq_p_ne L).mp hL)
  obtain ⟨A, hA, M, hM, hdec⟩ := hNP
  obtain ⟨U, hU, hB⟩ := np_ne_subset_p_ne_bounded hA hM hdec
  exact ⟨U, M.tConst, M.tDeg, hU, hB⟩

/-- **Exact Characterization of `P^{NE}` by Polynomially Bounded Adaptive Queries:**
every `InP_NE` language is decided with at most `c * (n + 1)^d` adaptive queries to a
`ConcreteNE` oracle, and conversely. -/
theorem hema87_p_ne_eq_poly_adaptive (L : Word → Bool) :
    InP_NE L ↔
      ∃ (U : Word → Bool) (c d : Nat), ConcreteNE U ∧
        InPOracleBounded U (fun n => c * (n + 1) ^ d) L := by
  constructor
  · rintro ⟨U, hU, p, c, d, hsteps, hdec⟩
    refine ⟨U, c, d, hU, p, c, d, hsteps, ?_, hdec⟩
    intro x
    exact Nat.le_trans (runProg_queryCount_le U p x) (hsteps U x)
  · rintro ⟨U, _, _, hU, p, c, d, hsteps, _, hdec⟩
    exact ⟨U, hU, p, c, d, hsteps, hdec⟩

/-- Every language in `P^{NE}_{||}` (parallel polynomial-time queries to an `NE` oracle) lies in
`P^{NE}` (and hence in `SEH`). -/
theorem hema87_parallel_ne_subset_p_ne {A L : Word → Bool}
    (hA : ConcreteNE A) (hpar : InPParallelOracle A L) : InP_NE L :=
  ⟨A, hA, inPParallelOracle_subset_inPOracle hpar⟩

/-! ## Section 2: Flagship Theorem 4a — Census-Size Blowup Sharpness (`SEH` vs `PH`) -/

/-- The all-true (maximally dense) oracle `denseOracle w = true`. -/
def denseOracle (_ : Word) : Bool := true

/-- `denseOracle` lies in `ConcreteNE` (in fact in `ConcreteE`). -/
theorem denseOracle_mem_ConcreteNE : ConcreteNE denseOracle := by
  refine ⟨.const [true], 0, 2, rfl, ?_, ?_⟩
  · intro x w _
    simp only [runProg, List.length_singleton]
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  · intro x
    simp only [denseOracle, true_iff]
    exact ⟨[], by simp, by simp [runProg]⟩

/-- Exact cardinality `|wordsOfLen k| = 2 ^ k`. -/
theorem wordsOfLen_length (k : Nat) : (wordsOfLen k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Exact cardinality `|wordsUpTo m| = 2 ^ (m + 1) - 1`. -/
theorem wordsUpTo_length (m : Nat) : (wordsUpTo m).length = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [wordsUpTo, List.length_append, ih, wordsOfLen_length]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    omega

/-- On `denseOracle`, every word of length `≤ m` is a `YES`-instance, so
`oracleCensus denseOracle m = 2 ^ (m + 1) - 1`. -/
theorem oracleCensus_denseOracle (m : Nat) :
    oracleCensus denseOracle m = 2 ^ (m + 1) - 1 := by
  simp only [oracleCensus, oracleYesList, denseOracle, List.filter_true, wordsUpTo_length]

/-- Elementary linear-vs-exponential bound: for any divisor `r ≥ 1`, `n + 1 ≤ 2 ^ r * 2 ^ (n / r)`. -/
private theorem linear_le_exp_div {r : Nat} (hr : 1 ≤ r) (n : Nat) :
    n + 1 ≤ 2 ^ r * 2 ^ (n / r) := by
  have hr_pos : 0 < r := by omega
  have hdiv : n < r * (n / r + 1) := by
    have h1 := Nat.div_add_mod n r
    have h2 := Nat.mod_lt n hr_pos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hr_pow : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
  have hq_pow : n / r + 1 ≤ 2 ^ (n / r) := by
    have h1 : n / r < 2 ^ (n / r) := Nat.lt_two_pow_self
    omega
  exact Nat.le_trans hdiv (Nat.mul_le_mul hr_pow hq_pow)

/-- For every polynomial `c * (m + 1) ^ d`, there exists an explicit threshold `m₀` such that
`c * (m + 1) ^ d < 2 ^ (m + 1) - 1` for all `m ≥ m₀`. -/
theorem poly_lt_two_pow_sub_one (c d : Nat) :
    ∃ m₀ : Nat, ∀ m : Nat, m₀ ≤ m → c * (m + 1) ^ d < 2 ^ (m + 1) - 1 := by
  let r := d + 1
  let B := c * 2 ^ (d * r) + 2
  refine ⟨r * B, fun m hm => ?_⟩
  let q := m / r
  have hr_pos : 0 < r := Nat.succ_pos d
  have hq_ge : B ≤ q := (Nat.le_div_iff_mul_le hr_pos).mpr (by simpa [Nat.mul_comm] using hm)
  have hlin : m + 1 ≤ 2 ^ r * 2 ^ q := linear_le_exp_div (Nat.succ_pos d) m
  have hpow_d : (m + 1) ^ d ≤ 2 ^ (d * r) * 2 ^ (d * q) := by
    calc (m + 1) ^ d ≤ (2 ^ r * 2 ^ q) ^ d := Nat.pow_le_pow_left hlin d
      _ = (2 ^ r) ^ d * (2 ^ q) ^ d := mul_pow _ _ d
      _ = 2 ^ (d * r) * 2 ^ (d * q) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm r d, Nat.mul_comm q d]
  have hB_lt : c * 2 ^ (d * r) < 2 ^ q := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    dsimp only [B] at hq_ge
    omega
  have h2dq_pos : 0 < 2 ^ (d * q) := Nat.pos_of_ne_zero (by positivity)
  have hstrict : c * (m + 1) ^ d < 2 ^ q * 2 ^ (d * q) := by
    calc c * (m + 1) ^ d
        ≤ c * (2 ^ (d * r) * 2 ^ (d * q)) := Nat.mul_le_mul_left c hpow_d
      _ = (c * 2 ^ (d * r)) * 2 ^ (d * q) := by rw [Nat.mul_assoc]
      _ < 2 ^ q * 2 ^ (d * q) := Nat.mul_lt_mul_of_pos_right hB_lt h2dq_pos
  have hcomb : 2 ^ q * 2 ^ (d * q) = 2 ^ (r * q) := by
    rw [← pow_add]
    congr 1
    dsimp only [r]
    ring
  have hrq_le : r * q ≤ m := Nat.mul_div_le m r
  have h2m : 2 ^ (r * q) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hrq_le
  have h2m_lt : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  rw [hcomb] at hstrict
  exact Nat.lt_of_lt_of_le hstrict (Nat.le_trans h2m h2m_lt)

/-- **Flagship Theorem 4a — Census-Size Blowup Sharpness (`census_blowup_sharpness`):**
for `denseOracle ∈ ConcreteNE`:
1. `oracleCensus denseOracle m = 2 ^ (m + 1) - 1`;
2. every certified witness list `T` of size `oracleCensus denseOracle m` has bit-encoding length
   `≥ 2 ^ (m + 1) - 1`;
3. for EVERY polynomial `c * (m + 1) ^ d`, `c * (m + 1) ^ d < oracleCensus denseOracle m` for all
   sufficiently large `m` (exceeding every polynomial witness budget of `NP`, explaining why the
   Census Technique does not collapse `PH`);
4. yet `oracleCensus denseOracle m ≤ 2 ^ (m + 1)`, fitting inside `NE = NTIME(2^{O(m)})` (which
   is precisely why Hemachandra's Census Technique collapses `SEH`). -/
theorem census_blowup_sharpness :
    ConcreteNE denseOracle ∧
    (∀ m : Nat, oracleCensus denseOracle m = 2 ^ (m + 1) - 1) ∧
    (∀ (m : Nat) (T : List Word), T.length = oracleCensus denseOracle m →
      2 ^ (m + 1) - 1 ≤ (encodeWordList T).length) ∧
    (∀ c d : Nat, ∃ m₀ : Nat, ∀ m : Nat, m₀ ≤ m →
      c * (m + 1) ^ d < oracleCensus denseOracle m) ∧
    (∀ m : Nat, oracleCensus denseOracle m ≤ 2 ^ (m + 1)) := by
  refine ⟨denseOracle_mem_ConcreteNE, oracleCensus_denseOracle, ?_, ?_, ?_⟩
  · intro m T hlen
    rw [← oracleCensus_denseOracle m, ← hlen]
    exact length_le_encodeWordList T
  · intro c d
    obtain ⟨m₀, hm₀⟩ := poly_lt_two_pow_sub_one c d
    exact ⟨m₀, fun m hm => by rw [oracleCensus_denseOracle m]; exact hm₀ m hm⟩
  · intro m
    exact oracleCensus_le_two_pow denseOracle m

/-! ## Section 3: Flagship Theorem 4b — Under-Counting Census Unsoundness Sharpness -/

/-- Concrete 3-bit oracle `sharpOracle3` accepting exactly 3 strings of length `≤ 3`:
`[false, false, false]`, `[false, false, true]`, and `[false, true, false]`. -/
def sharpOracle3 (w : Word) : Bool :=
  (w == [false, false, false]) || (w == [false, false, true]) || (w == [false, true, false])

/-- `sharpOracle3` has exact census `3` on `{0, 1}^{≤ 3}` (kernel-checked by `decide`). -/
theorem sharpOracle3_census : oracleCensus sharpOracle3 3 = 3 := by decide

/-- Concrete negative-query `NP^A` oracle machine `negQueryMachine3`: accepts any input `x` iff
`A [false, false, false] = false`. -/
def negQueryMachine3 : ConcreteNPOracleMachine where
  prog := .notB (.query (.const [false, false, false]))
  wConst := 0
  wDeg := 0
  tConst := 12
  tDeg := 0

/-- `negQueryMachine3` is well-clocked uniformly over all oracles `A`. -/
theorem negQueryMachine3_wellClocked : negQueryMachine3.WellClocked := by
  intro A x w _
  simp only [negQueryMachine3, runProg, ConcreteNPOracleMachine.tBound, Nat.pow_zero, Nat.mul_one,
    List.length_cons, List.length_nil]
  omega

/-- Exact acceptance characterization of `negQueryMachine3`: accepts `x` under oracle `A` iff
`A [false, false, false] = false`. -/
theorem negQueryMachine3_accepts_iff (A : Word → Bool) (x : Word) :
    negQueryMachine3.accepts A x ↔ A [false, false, false] = false := by
  simp only [ConcreteNPOracleMachine.accepts, negQueryMachine3, ConcreteNPOracleMachine.wBound,
    Nat.pow_zero, Nat.mul_one, runProg, wordToBool_singleton, Bool.not_eq_true']
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨[], Nat.zero_le _, h⟩

/-- Concrete under-counted witness table `T_bad` of size `2 < 3 = oracleCensus sharpOracle3 3`:
contains two valid `YES`-instances of `sharpOracle3`, omitting `[false, false, false]`. -/
def sharpUndercountTable : List Word :=
  [[false, false, true], [false, true, false]]

/-- Kernel-checked verification that `sharpUndercountTable` has `2` distinct valid elements of
length `≤ 3` in `sharpOracle3` and causes `negQueryMachine3` to falsely accept `[]`. -/
theorem sharpUndercountTable_falsely_accepts :
    sharpUndercountTable.Nodup ∧
    sharpUndercountTable.length = 2 ∧
    (∀ y ∈ sharpUndercountTable, y.length ≤ 3 ∧ sharpOracle3 y = true) ∧
    wordToBool (runProg (fun q => decide (q ∈ sharpUndercountTable)) negQueryMachine3.prog
      (pairWord [] [])).val = true := by
  refine ⟨by decide, rfl, ?_, by decide⟩
  intro y hy
  simp only [sharpUndercountTable, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> decide

/-- **Flagship Theorem 4b — Under-Counting Census Unsoundness Sharpness (`undercount_census_unsound`):**
exact census equality `C = oracleCensus A m` is strictly required for soundness of
`AcceptWithCensusPred`:
1. `oracleCensus sharpOracle3 3 = 3`;
2. `negQueryMachine3` genuinely rejects `[]` under `sharpOracle3`;
3. with the exact census `C = 3`, `AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 3` is
   `False` (soundness holds);
4. with the under-counted census `C' = 2 < 3`, `AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 2`
   is **`True`** (a concrete false positive!). -/
theorem undercount_census_unsound :
    oracleCensus sharpOracle3 3 = 3 ∧
    ¬ negQueryMachine3.accepts sharpOracle3 [] ∧
    ¬ AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 3 ∧
    AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 2 := by
  have hcen : oracleCensus sharpOracle3 3 = 3 := sharpOracle3_census
  have hrej : ¬ negQueryMachine3.accepts sharpOracle3 [] := by
    rw [negQueryMachine3_accepts_iff]
    decide
  have hsound : ¬ AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 3 := by
    rw [← hcen]
    intro hpred
    obtain ⟨T, hTnd, hTlen, hTvalid, w, hw, hacc⟩ := hpred
    have hsub : ∀ q : Word, q.length ≤ 3 → decide (q ∈ T) = sharpOracle3 q :=
      census_table_decides_all_queries hTnd hTvalid hTlen
    have hq_eq : (runProg (fun q => decide (q ∈ T)) negQueryMachine3.prog (pairWord [] w)).val =
        (runProg sharpOracle3 negQueryMachine3.prog (pairWord [] w)).val := by
      simp only [negQueryMachine3, runProg, wordToBool_singleton]
      exact congrArg (fun b => [!b]) (hsub [false, false, false] (by decide))
    rw [hq_eq] at hacc
    exact hrej ⟨w, hw, hacc⟩
  have hfp : AcceptWithCensusPred negQueryMachine3 sharpOracle3 [] 3 2 := by
    obtain ⟨hnd, hlen, hval, hacc⟩ := sharpUndercountTable_falsely_accepts
    exact ⟨sharpUndercountTable, hnd, hlen, hval, [], by simp [negQueryMachine3, ConcreteNPOracleMachine.wBound], hacc⟩
  exact ⟨hcen, hrej, hsound, hfp⟩

/-! ## Section 4: Flagship Theorem 4c — Concrete Kernel-Checked `rfl`/`decide` Witnesses -/

/-- Concrete oracle on `{0, 1}^{≤ 2}` accepting exactly `3` strings: `[]`, `[false]`, and
`[true, false]`. -/
def demoOracle2 (w : Word) : Bool :=
  (w == []) || (w == [false]) || (w == [true, false])

/-- Concrete oracle on `{0, 1}^{≤ 3}` accepting exactly `5` of the `8` length-3 strings:
`[false,false,false]`, `[false,false,true]`, `[false,true,false]`, `[true,false,false]`,
and `[true,true,true]`. -/
def demoOracle3 (w : Word) : Bool :=
  (w == [false, false, false]) || (w == [false, false, true]) ||
  (w == [false, true, false]) || (w == [true, false, false]) ||
  (w == [true, true, true])

/-- Concrete `NP^A` oracle machine checking a negative query on `[true, true, false]` (length 3):
accepts `x` iff `A [true, true, false] = false`. -/
def negQueryMissing3 : ConcreteNPOracleMachine where
  prog := .notB (.query (.const [true, true, false]))
  wConst := 0
  wDeg := 0
  tConst := 12
  tDeg := 0

/-- `negQueryMissing3` is well-clocked. -/
theorem negQueryMissing3_wellClocked : negQueryMissing3.WellClocked := by
  intro A x w _
  simp only [negQueryMissing3, runProg, ConcreteNPOracleMachine.tBound, Nat.pow_zero, Nat.mul_one,
    List.length_cons, List.length_nil]
  omega

/-- Purely structural (kernel-reducible) binary search on `[lo, hi]` matching `computeCensusLoop`
when `pred k = O (encodeCensusQuery m k)`. -/
def censusSearchNat (pred : Nat → Bool) : Nat → Nat × Nat → Nat × Nat
  | 0, lh => lh
  | t + 1, (lo, hi) =>
      let mid := (lo + hi + 1) / 2
      censusSearchNat pred t (if pred mid then (mid, hi) else (lo, mid - 1))

/-- Exact step-for-step correspondence between `censusSearchNat` and `computeCensusLoop`. -/
theorem censusSearchNat_eq_computeCensusLoop (A : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (lh : Nat × Nat),
      censusSearchNat (fun k => decide (k ≤ oracleCensus A m)) t lh =
        computeCensusLoop (censusThresholdLang A) m t lh := by
  intro t
  induction t with
  | zero => intro lh; rfl
  | succ t ih =>
    intro ⟨lo, hi⟩
    simp only [censusSearchNat, computeCensusLoop, computeCensusStep, censusThresholdLang_encode]
    exact ih _

/-- Kernel-checked `rfl`/`decide` witnesses for `demoOracle2` on `{0, 1}^{≤ 2}`:
exact census `3`, structural binary search reaches `(3, 3)` in `3` queries (`rfl`),
`computeCensus` returns `3`, and `computeCensusProg` outputs `natToBits 3` in `3` queries. -/
theorem demoOracle2_kernel_witness :
    oracleCensus demoOracle2 2 = 3 ∧
    (censusSearchNat (fun k => decide (k ≤ oracleCensus demoOracle2 2)) 3 (0, 7)).1 = 3 ∧
    computeCensus (censusThresholdLang demoOracle2) 2 = 3 ∧
    (runProg (censusThresholdLang demoOracle2) computeCensusProg [true, true]).val = natToBits 3 ∧
    (runProg (censusThresholdLang demoOracle2) computeCensusProg [true, true]).queryCount = 3 := by
  have hdec : oracleCensus demoOracle2 2 = 3 ∧
      (censusSearchNat (fun k => decide (k ≤ oracleCensus demoOracle2 2)) 3 (0, 7)).1 = 3 := by
    decide
  have hprog := runProg_computeCensusProg_exact demoOracle2 2
  refine ⟨hdec.1, hdec.2, ?_, ?_, ?_⟩
  · rw [computeCensus_exact, hdec.1]
  · simpa [List.replicate, hdec.1] using hprog.1
  · simpa [List.replicate] using hprog.2

/-- Kernel-checked `rfl`/`decide` witnesses for `demoOracle3` on `{0, 1}^{≤ 3}`:
exact census `5`, structural binary search reaches `(5, 5)` in `4` queries (`rfl`),
`computeCensus` returns `5`, and `computeCensusProg` outputs `natToBits 5` in `4` (`≤ 3 + 2`) queries. -/
theorem demoOracle3_kernel_witness :
    oracleCensus demoOracle3 3 = 5 ∧
    (censusSearchNat (fun k => decide (k ≤ oracleCensus demoOracle3 3)) 4 (0, 15)).1 = 5 ∧
    computeCensus (censusThresholdLang demoOracle3) 3 = 5 ∧
    (runProg (censusThresholdLang demoOracle3) computeCensusProg [true, true, true]).val = natToBits 5 ∧
    (runProg (censusThresholdLang demoOracle3) computeCensusProg [true, true, true]).queryCount = 4 := by
  have hdec : oracleCensus demoOracle3 3 = 5 ∧
      (censusSearchNat (fun k => decide (k ≤ oracleCensus demoOracle3 3)) 4 (0, 15)).1 = 5 := by
    decide
  have hprog := runProg_computeCensusProg_exact demoOracle3 3
  refine ⟨hdec.1, hdec.2, ?_, ?_, ?_⟩
  · rw [computeCensus_exact, hdec.1]
  · simpa [List.replicate, hdec.1] using hprog.1
  · simpa [List.replicate] using hprog.2

/-- End-to-end kernel-checked witness of `AcceptWithCensusPred` on `demoOracle3` (`census = 5`):
the exact census table `oracleYesList demoOracle3 3` has `5` distinct valid entries and makes
`negQueryMissing3` accept `[]` (matching `demoOracle3 [true, true, false] = false`) while
making `negQueryMachine3` reject `[]` (matching `demoOracle3 [false, false, false] = true`). -/
theorem demoOracle3_acceptWithCensus_end_to_end :
    (oracleYesList demoOracle3 3).length = 5 ∧
    wordToBool (runProg (fun q => decide (q ∈ oracleYesList demoOracle3 3))
      negQueryMissing3.prog (pairWord [] [])).val = true ∧
    wordToBool (runProg (fun q => decide (q ∈ oracleYesList demoOracle3 3))
      negQueryMachine3.prog (pairWord [] [])).val = false ∧
    AcceptWithCensusPred negQueryMissing3 demoOracle3 [] 3 5 ∧
    negQueryMissing3.accepts demoOracle3 [] := by
  have hdec : (oracleYesList demoOracle3 3).length = 5 ∧
      wordToBool (runProg (fun q => decide (q ∈ oracleYesList demoOracle3 3))
        negQueryMissing3.prog (pairWord [] [])).val = true ∧
      wordToBool (runProg (fun q => decide (q ∈ oracleYesList demoOracle3 3))
        negQueryMachine3.prog (pairWord [] [])).val = false := by
    decide
  refine ⟨hdec.1, hdec.2.1, hdec.2.2, ?_, ?_⟩
  · refine ⟨oracleYesList demoOracle3 3, oracleYesList_nodup demoOracle3 3, hdec.1, ?_,
      [], by simp [negQueryMissing3, ConcreteNPOracleMachine.wBound], hdec.2.1⟩
    intro y hy
    exact (mem_oracleYesList_iff demoOracle3 3 y).mp hy
  · refine ⟨[], by simp [negQueryMissing3, ConcreteNPOracleMachine.wBound], ?_⟩
    decide

end PNP.Hema87
