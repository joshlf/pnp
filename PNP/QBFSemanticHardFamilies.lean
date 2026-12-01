/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFCapacityQResLowerBounds
import PNP.QBFStrategyAndSeparations
import PNP.QBFExpansionAndLDQResBounds
import PNP.QBFLatticeCompleteSeparations
import PNP.QBFFregeParitySeparation
import PNP.QBFFregeHierarchySim

/-!
# Explicit High-Cost QBF Families and Purely Semantic Exponential Separations (`PNP.QBFSemanticHardFamilies`)

Building on `PNP.QBFCostAndCapacityCore` and `PNP.QBFCapacityQResLowerBounds`, this module
constructs explicit deterministic false QBF families attaining exponential Beyersdorff–Blinkhorn–Hinde
(*STACS 2018* / *Log. Methods Comput. Sci. (LMCS)* 15(1):13, 2019, DOI `10.23638/LMCS-15(1:13)2019`)
semantic cost `qbfCost Φ = 2 ^ n` (and total cost up to `4 ^ n`), derives unconditional `2 ^ n`
proof-size lower bounds for `Q-Res`, `QU-Res`, `∀Exp+Res`, `Tree-∀Exp+Res`, and `IR-calc` purely
semantically without circuit lower bounds or pigeonhole reductions, and pairs them with explicit
linear/polynomial refutations in `LD-Q-Res`, `IR(M)-calc`, and constant-depth `AC⁰-Frege + ∀-red`
(as well as fixed-input propositional resolution):

## Prior-Art Context

Propositional resolution and QBF syntax infrastructure in Lean 4 appears in
`cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/*`,
`Logics/Propositional/QBF/*`). Our QBF calculi and benchmark formulas build directly on
Beyersdorff–Chew–Janota (*ACM Trans. Comput. Theory (TOCT)* 11(4):26, 2019, DOI `10.1145/3352155`)
and Beyersdorff–Bonacina–Chew–Pich (*J. ACM* 67(2):9, 2020) in `PNP.QBFStrategyAndSeparations`,
`PNP.QBFExpansionAndLDQResBounds`, `PNP.QBFLatticeCompleteSeparations`, and
`PNP.QBFFregeParitySeparation`. This module establishes:

1. **Equality Formulas (`equalityQBF n := eqPCNF n`):**
   - `equalityQBF_unique_winning_strategy`: unique winning universal response `u_i = x_i`.
   - `equalityQBF_qbfCost_eq_two_pow` & `equalityQBF_qbfTotalCost_eq_two_pow`:
     exact semantic cost `qbfCost (equalityQBF n) = 2 ^ n` (for `1 ≤ n`) and
     `qbfTotalCost (equalityQBF n) = 2 ^ n`.
   - `equalityQBF_exp_lb_qRes_quRes_expRes`: `2 ^ n` lower bounds for `Q-Res`, `QU-Res`,
     `∀Exp+Res`, `Tree-∀Exp+Res`, and star-width capacity `2 ^ n ≤ π.size * 2 ^ ldMaxStarWidth`
     for `LD-Q-Res`, purely via Module 2's BBH Capacity Theorems.
   - `irCalc_equalityQBF_exp_lower_bound`: unconditional `2 ^ n ≤ π.size` lower bound for `IR-calc`.
   - `ldQRes_equalityQBF_linear_refutation`: explicit `5 * n + 1`-step `LD-Q-Res` refutation.
   - `qAC0Frege_equalityQBF_poly_refutation`: explicit depth-`2`, `O(n)`-step, `O((n + 1) ^ 2)`
     symbol-size `AC⁰-Frege + ∀-red` refutation (lifting directly to `TC⁰-Frege + ∀-red`,
     `Frege + ∀-red`, `EF + ∀-red`, and `IR(M)-calc`).
   - `equalityQBF_fixed_xu_poly_dagRes`: explicit `O(n)`-step, constant-width propositional
     `DAGResProof` under every fixed counterexample play `(x, u = x)`.
2. **Five-Block Twin Equality Formulas (`twinEqualityQBF n`, `Σ_5`):**
   - `twinEqualityQBF_qbfCost_eq_two_pow` (`qbfCost = 2 ^ n`) versus
     `twinEqualityQBF_qbfTotalCost_eq_four_pow` (`qbfTotalCost = 2 ^ (2 * n)`), proving `≥ 2 ^ n`
     for `Q-Res`/`QU-Res` and `≥ 2 ^ (2 * n)` for `∀Exp+Res`/`Tree-∀Exp+Res`.
3. **Alternating Completion (`completionQBF n := jmsPCNF n`), Prefix-Parity Gadget
   (`parityGadgetQBF n := qprefixParityPCNF n`), and Constant-Cost Contrast (`qparity_qbfCost_eq_two`):**
   - `completionQBF n`: `qbfCost = 2` vs `qbfTotalCost = 2 ^ n` (`Q-Res` linear vs `∀Exp+Res ≥ 2 ^ n`).
   - `parityGadgetQBF n`: `qbfCost = 2 ^ n` (`Q-Res`, `QU-Res`, `∀Exp+Res ≥ 2 ^ n`).
   - `qparity_qbfCost_eq_two`: `qbfCost (qparityPCNF n) = 2` (`1 ≤ n`), separating semantic cost
     from `PARITY ∉ AC⁰` circuit-complexity hardness.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QBFSemanticHardFamilies

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.ParisWilkieAC0FregeIndependence (listSubsetBool listSubsetBool_eq_true_iff)
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.IRMStrategyExtraction
open PNP.IRMStrategySoundness
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFLatticeCompleteSeparations
open PNP.TC0Frege
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeHierarchySim
open PNP.QBFCostAndCapacityCore
open PNP.QBFCapacityQResLowerBounds

/-! ## Section 1: Elementary Utilities & Equality Formulas (`equalityQBF n`) -/

private theorem range_append_shift_shf (a : Nat) : ∀ b : Nat,
    List.range a ++ (List.range b).map (a + ·) = List.range (a + b)
  | 0 => by simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
  | b + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
        range_append_shift_shf a b, Nat.add_succ, List.range_succ]

private theorem eqPrefix_vars_shf (n : Nat) : prefixVars (eqPCNF n).qprefix = List.range (3 * n) := by
  dsimp only [eqPCNF, prefixVars]
  simp only [List.map_append, List.map_map]
  change (List.range n).map id ++ (List.range n).map (n + ·) ++ (List.range n).map (2 * n + ·) =
    List.range (3 * n)
  rw [List.map_id, range_append_shift_shf n n, show n + n = 2 * n from by omega,
    range_append_shift_shf (2 * n) n, show 2 * n + n = 3 * n from by omega]

private theorem levelOf_of_prefixVars_range_shf {P : Prefix} {N : Nat}
    (h : prefixVars P = List.range N) {v : Nat} (hv : v < N) : levelOf P v = v := by
  have haux : ∀ (Q : Prefix) (s len : Nat), prefixVars Q = List.range' s len →
      ∀ w : Nat, s ≤ w → w < s + len → levelOf Q w = w - s := by
    intro Q
    induction Q with
    | nil =>
        intro s len hq w hs hlt
        cases len with
        | zero => omega
        | succ _ => cases hq
    | cons hd tl ih =>
        rcases hd with ⟨_, u⟩
        intro s len hq w hs hlt
        cases len with
        | zero => cases hq
        | succ len' =>
            simp only [prefixVars, List.map_cons, List.range'_succ, List.cons.injEq] at hq
            obtain ⟨rfl, htl⟩ := hq
            dsimp only [levelOf]
            by_cases hwu : w = u
            · simp only [hwu, ↓reduceIte, Nat.sub_self]
            · simp only [hwu, ↓reduceIte]
              have := ih (u + 1) len' htl w (by omega) (by omega)
              omega
  rw [List.range_eq_range'] at h
  simpa only [Nat.sub_zero] using haux P 0 N h v (Nat.zero_le v) (by omega)

private theorem wordsOfLen_map_wordToQAssign_dist (n : Nat) :
    let inputs := (wordsOfLen n).map wordToQAssign
    ∀ i j : Fin inputs.length, i ≠ j →
      (List.range n).map (inputs[i.val]'i.isLt) ≠ (List.range n).map (inputs[j.val]'j.isLt) := by
  intro inputs i j hij heq
  let ws := wordsOfLen n
  have hi : i.val < ws.length := by simpa [ws, inputs] using i.isLt
  have hj : j.val < ws.length := by simpa [ws, inputs] using j.isLt
  have hwi_eq : (List.range n).map (wordToQAssign (ws[i.val]'hi)) = ws[i.val]'hi :=
    map_wordToQAssign_full (List.getElem_mem hi)
  have hwj_eq : (List.range n).map (wordToQAssign (ws[j.val]'hj)) = ws[j.val]'hj :=
    map_wordToQAssign_full (List.getElem_mem hj)
  have hweq : ws[i.val]'hi = ws[j.val]'hj := by
    rw [← hwi_eq, ← hwj_eq]
    simpa only [inputs, List.getElem_map] using heq
  exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp hweq))

private theorem mergeLitInto_not_mem_var : ∀ (acc : LDClause) (l : LDLit),
    (∀ x ∈ acc, x.var ≠ l.var) → mergeLitInto acc l = acc ++ [l]
  | [], _, _ => rfl
  | h :: t, l, hne => by
      have hh : h.var ≠ l.var := hne h List.mem_cons_self
      dsimp only [mergeLitInto]
      rw [beq_false_of_ne hh]
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact congrArg (h :: ·) (mergeLitInto_not_mem_var t l fun x hx => hne x (List.mem_cons_of_mem _ hx))

private theorem foldl_mergeLitInto_of_nodup : ∀ (c acc : LDClause),
    (∀ x ∈ acc, ∀ y ∈ c, x.var ≠ y.var) → (c.map LDLit.var).Nodup →
    c.foldl mergeLitInto acc = acc ++ c
  | [], acc, _, _ => (List.append_nil acc).symm
  | l :: ls, acc, hdis, hnd => by
      obtain ⟨hl_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [List.foldl]
      rw [mergeLitInto_not_mem_var acc l (fun x hx => hdis x hx l List.mem_cons_self)]
      have hdis' : ∀ x ∈ acc ++ [l], ∀ y ∈ ls, x.var ≠ y.var := by
        intro x hx y hy
        rcases List.mem_append.mp hx with h1 | h2
        · exact hdis x h1 y (List.mem_cons_of_mem _ hy)
        · obtain rfl := List.mem_singleton.mp h2
          intro heq
          exact hl_nin (heq ▸ List.mem_map_of_mem hy)
      rw [foldl_mergeLitInto_of_nodup ls (acc ++ [l]) hdis' hls_nd, List.append_assoc,
        List.singleton_append]

private theorem normLDClause_eq_self_of_nodup {c : LDClause} (hnd : (c.map LDLit.var).Nodup) :
    normLDClause c = c := by
  simpa only [normLDClause, List.nil_append] using
    foldl_mergeLitInto_of_nodup c [] (fun _ h => by cases h) hnd

private theorem univVars_sigma3_shf {Φ : PCNF} (sp : Sigma3Split Φ) :
    univVars Φ.qprefix = sp.varsU := by
  have hfe : ∀ ls : List Nat, (ls.map (Quant.exist, ·)).filter (fun p => p.1 == .univ) = [] := by
    intro ls; induction ls with | nil => rfl | cons _ _ ih => exact ih
  have hfu : ∀ ls : List Nat,
      (ls.map (Quant.univ, ·)).filter (fun p => p.1 == .univ) = ls.map (Quant.univ, ·) := by
    intro ls; induction ls with | nil => rfl | cons _ _ ih => simp [List.filter_cons, ih]
  dsimp only [univVars]
  rw [sp.qprefix_eq, List.filter_append, List.filter_append, hfe, hfu, hfe]
  simp [List.map_map, Function.comp_def]

/-- **Beyersdorff–Blinkhorn–Hinde `Equality_n` QBF Family (`equalityQBF n`):**
Alias for the closed `Σ_3` formula `eqPCNF n` (`∃ x_0..x_{n-1} ∀ u_0..u_{n-1} ∃ t_0..t_{n-1}`
with clauses `x_i ∨ u_i ∨ ¬t_i`, `¬x_i ∨ ¬u_i ∨ ¬t_i`, and `t_0 ∨ ⋯ ∨ t_{n-1}`). -/
abbrev equalityQBF (n : Nat) : PCNF := eqPCNF n

/-- Every `equalityQBF n` is false (`evalPCNF (equalityQBF n) = false`). -/
theorem equalityQBF_false (n : Nat) : evalPCNF (equalityQBF n) = false := eq_false n

/-- **Unique Winning Universal Strategy on `equalityQBF n`:**
Every winning universal countermodel strategy `S` for `equalityQBF n` is uniquely forced to copy
every outer existential input bit: `S.resp (n + i) e = e i` for every `i < n` and `e : QAssign`. -/
theorem equalityQBF_unique_winning_strategy (n : Nat) (S : UnivStrategy (equalityQBF n))
    (hS : S.falsifies) (e : QAssign) {i : Nat} (hi : i < n) :
    S.resp (n + i) e = e i := by
  by_contra hne
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint (eqSplit n)
  obtain ⟨_, hqX, hqU, hqT, _⟩ := sigma3_var_props (eqSplit n)
  let e' : QAssign := fun v =>
    if v < n then e v
    else if 2 * n ≤ v ∧ v < 3 * n then !(S.resp (v - n) e == e (v - 2 * n))
    else false
  have hag_u : ∀ k < n, S.resp (n + k) e' = S.resp (n + k) e := by
    intro k hk
    have hu_in : n + k ∈ (eqSplit n).varsU := List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    refine S.respects_prefix (n + k) (hqU (n + k) hu_in).1 e' e fun x hqx hlt => ?_
    have hx_lt : x < 3 * n := List.mem_range.mp ((eqPrefix_vars_shf n) ▸ mem_vars_of_quantOf_eq_some hqx)
    have hlu : levelOf (eqPCNF n).qprefix (n + k) = n + k :=
      levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by omega)
    have hlx : levelOf (eqPCNF n).qprefix x = x :=
      levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) hx_lt
    have hx_n : x < n := by
      by_contra hge
      have hge' : n ≤ x := Nat.le_of_not_lt hge
      dsimp only [equalityQBF] at hlt
      rw [hlu, hlx] at hlt
      have hx_in_u : x ∈ (eqSplit n).varsU := List.mem_map.mpr ⟨x - n, List.mem_range.mpr (by omega), by omega⟩
      have hqu := (hqU x hx_in_u).1
      dsimp only [equalityQBF] at hqx
      rw [hqu] at hqx; cases hqx
    dsimp only [e']; simp only [hx_n, ↓reduceIte]
  let A := S.playAssign e'
  have hA_X : ∀ k < n, A k = e k := by
    intro k hk
    have hqk : quantOf (eqPCNF n).qprefix k = some .exist := hqX k (List.mem_range.mpr hk)
    dsimp only [A, UnivStrategy.playAssign, equalityQBF]
    rw [hqk]
    simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, e', hk]
  have hA_U : ∀ k < n, A (n + k) = S.resp (n + k) e := by
    intro k hk
    have hu_in : n + k ∈ (eqSplit n).varsU := List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    dsimp only [A, UnivStrategy.playAssign, equalityQBF]
    rw [(hqU (n + k) hu_in).1]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact hag_u k hk
  have hA_T : ∀ k < n, A (2 * n + k) = !(S.resp (n + k) e == e k) := by
    intro k hk
    have ht_in : 2 * n + k ∈ (eqSplit n).varsT := List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    dsimp only [A, UnivStrategy.playAssign, equalityQBF]
    rw [hqT (2 * n + k) ht_in]
    simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, e', show ¬(2 * n + k < n) from by omega, show 2 * n ≤ 2 * n + k from by omega,
      show 2 * n + k < 3 * n from by omega, and_self,
      show 2 * n + k - n = n + k from by omega, show 2 * n + k - 2 * n = k from by omega]
  have hmat : evalMatrix (equalityQBF n).matrix A = true := by
    dsimp only [equalityQBF, eqPCNF, eqMatrix]
    simp only [evalMatrix_append, Bool.and_eq_true, evalMatrix_flatMap_eq_true, List.mem_range]
    refine ⟨fun k hk => ?_, ?_⟩
    · simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_X k hk, hA_U k hk, hA_T k hk]
      cases S.resp (n + k) e <;> cases e k <;> decide
    · simp only [evalMatrix, List.all_cons, List.all_nil, Bool.and_true]
      refine (QClause.eval_eq_true_iff _ A).mpr ⟨⟨2 * n + i, true⟩,
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
      dsimp only [QLit.eval]
      rw [hA_T i hi]
      cases h1 : S.resp (n + i) e <;> cases h2 : e i
      · exact False.elim (hne (h1.trans h2.symm))
      · rfl
      · rfl
      · exact False.elim (hne (h1.trans h2.symm))
  have hf := hS e'
  change evalMatrix (equalityQBF n).matrix A = false at hf
  rw [hmat] at hf; cases hf

/-- **Exact Semantic Cost of `equalityQBF n` (`qbfCost (equalityQBF n) = 2 ^ n` for `1 ≤ n`):**
For every `1 ≤ n`, every winning universal strategy of `equalityQBF n` emits all `2 ^ n` response
vectors on the universal block `U = {n, ..., 2n - 1}`, so `qbfCost (equalityQBF n) = 2 ^ n`. -/
theorem equalityQBF_qbfCost_eq_two_pow {n : Nat} (hn : 1 ≤ n) :
    qbfCost (equalityQBF n) = 2 ^ n := by
  have hU_ne : (eqSplit n).varsU ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [eqSplit, List.length_map, List.length_range, List.length_nil] at hlen
    omega
  have hub : univBlocks (equalityQBF n).qprefix = [(eqSplit n).varsU] :=
    univBlocks_sigma3 (eqSplit n) hU_ne
  have hle : qbfCost (equalityQBF n) ≤ 2 ^ n := by
    have h := qbfCost_le_two_pow_of_single_block hub
    simpa only [eqSplit, List.length_map, List.length_range] using h
  have hge : 2 ^ n ≤ qbfCost (equalityQBF n) := by
    let inputs := (wordsOfLen n).map wordToQAssign
    have h := (qbfCost_mono_of_unique_response (equalityQBF_false n)
      (hub ▸ List.mem_cons_self) inputs (fun e => (List.range n).map e)
      (fun S hS e _ => by
        dsimp only [strategyBlockResponse, eqSplit]
        rw [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        exact equalityQBF_unique_winning_strategy n S hS e (List.mem_range.mp hi))
      (wordsOfLen_map_wordToQAssign_dist n)).2
    simpa only [inputs, List.length_map, wordsOfLen_length] using h
  exact Nat.le_antisymm hle hge

/-- **Exact Total Semantic Cost of `equalityQBF n` (`qbfTotalCost (equalityQBF n) = 2 ^ n`):**
Holds unconditionally for all `n : Nat`. -/
theorem equalityQBF_qbfTotalCost_eq_two_pow (n : Nat) :
    qbfTotalCost (equalityQBF n) = 2 ^ n := by
  have huv : univVars (equalityQBF n).qprefix = (eqSplit n).varsU :=
    univVars_sigma3_shf (eqSplit n)
  have hle : qbfTotalCost (equalityQBF n) ≤ 2 ^ n := by
    have h := qbfTotalCost_le_two_pow_univVars (equalityQBF n)
    simpa only [huv, eqSplit, List.length_map, List.length_range] using h
  have hge : 2 ^ n ≤ qbfTotalCost (equalityQBF n) := by
    let inputs := (wordsOfLen n).map wordToQAssign
    have h := qbfTotalCost_mono_of_unique_response (equalityQBF_false n) inputs
      (fun e => (List.range n).map e)
      (fun S hS e _ => by
        dsimp only [strategyBlockResponse]
        rw [huv]; dsimp only [eqSplit]; rw [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        exact equalityQBF_unique_winning_strategy n S hS e (List.mem_range.mp hi))
      (wordsOfLen_map_wordToQAssign_dist n)
    simpa only [inputs, List.length_map, wordsOfLen_length] using h
  exact Nat.le_antisymm hle hge

/-- **Purely Semantic `2 ^ n` Lower Bounds for `Q-Res`, `QU-Res`, `∀Exp+Res`, `Tree-∀Exp+Res`,
and Star-Width-Bounded `LD-Q-Res` on `equalityQBF n`:**
Derived directly from Module 2's BBH Capacity Theorems with zero circuit lower bounds and zero
pigeonhole reductions. -/
theorem equalityQBF_exp_lb_qRes_quRes_expRes (n : Nat) :
    (∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : TreeForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : LDQResProof (equalityQBF n),
      2 ^ n ≤ π.size * 2 ^ ldMaxStarWidth (eqSplit n).varsU π.steps) := by
  have htot := equalityQBF_qbfTotalCost_eq_two_pow n
  cases n with
  | zero =>
      refine ⟨fun π => π.one_le_size, fun π => π.one_le_size,
        fun π => by simpa only [htot] using forallExpRes_size_ge_qbfTotalCost π,
        fun π => by simpa only [htot] using (treeForallExpRes_size_ge_qbfCost π).2,
        fun π => ?_⟩
      have h1 : 1 ≤ π.size := π.one_le_size
      have h2 : 1 ≤ 2 ^ ldMaxStarWidth (eqSplit 0).varsU π.steps := Nat.one_le_two_pow
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  | succ m =>
      have hcost := equalityQBF_qbfCost_eq_two_pow (n := m + 1) (Nat.succ_pos m)
      refine ⟨fun π => by rw [← hcost]; exact qRes_size_ge_qbfCost π,
        fun π => by rw [← hcost]; exact quRes_size_ge_qbfCost π,
        fun π => by rw [← htot]; exact forallExpRes_size_ge_qbfTotalCost π,
        fun π => by rw [← htot]; exact (treeForallExpRes_size_ge_qbfCost π).2,
        fun π => by rw [← hcost]; exact ldQRes_sigma3_star_capacity_bound (eqSplit (m + 1)) π⟩

/-! ## Section 2: Unconditional `2 ^ n` `IR-calc` Lower Bound on `equalityQBF n` -/

private theorem irLookup_append_shf (τ₁ τ₂ : List (Nat × Bool)) (u : Nat) :
    irLookup (τ₁ ++ τ₂) u = (irLookup τ₁ u).or (irLookup τ₂ u) := by
  induction τ₁ with
  | nil => rfl
  | cons p ps ih =>
      dsimp only [List.cons_append, irLookup, List.find?]
      cases hp : (p.1 == u)
      · exact ih
      · rfl

private theorem irLookup_filterMap_prefix {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x u : Nat) (τ : List (Nat × Bool)) (hqu : quantOf P u = some .univ)
    (hlt : levelOf P u < levelOf P x) :
    irLookup (canonAnnot P x τ) u = irLookup τ u := by
  dsimp only [canonAnnot]
  have haux : ∀ (Q : Prefix), (prefixVars Q).Nodup →
      (u ∈ prefixVars Q → (Quant.univ, u) ∈ Q) →
      (∀ w, w ∈ prefixVars Q → w = u → levelOf P w < levelOf P x) →
      irLookup (Q.filterMap fun p =>
        if p.1 == .univ && decide (levelOf P p.2 < levelOf P x) then
          (irLookup τ p.2).map (p.2, ·)
        else none) u =
      if u ∈ prefixVars Q then irLookup τ u else none := by
    intro Q
    induction Q with
    | nil => intro _ _ _; rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, w⟩
        intro hqnd hmem hlev
        obtain ⟨hw_nin, htl_nd⟩ := List.nodup_cons.mp hqnd
        have htl_mem : u ∈ prefixVars tl → (Quant.univ, u) ∈ tl := fun hu => by
          have hin : (Quant.univ, u) ∈ (q, w) :: tl := hmem (List.mem_cons_of_mem _ hu)
          rcases List.mem_cons.mp hin with heq | hrest
          · cases heq; exact False.elim (hw_nin hu)
          · exact hrest
        have htl_lev : ∀ z, z ∈ prefixVars tl → z = u → levelOf P z < levelOf P x :=
          fun z hz hzu => hlev z (List.mem_cons_of_mem _ hz) hzu
        dsimp only [List.filterMap]
        by_cases hwu : w = u
        · subst hwu
          have hq_eq : q = .univ := by
            have hin := hmem List.mem_cons_self
            rcases List.mem_cons.mp hin with heq | hrest
            · cases heq; rfl
            · exact False.elim (hw_nin (List.mem_map.mpr ⟨(.univ, w), hrest, rfl⟩))
          subst hq_eq
          have hw_lt : levelOf P w < levelOf P x := hlev w List.mem_cons_self rfl
          simp only [beq_self_eq_true, decide_eq_true hw_lt, Bool.and_self, ↓reduceIte,
            prefixVars, List.map_cons, List.mem_cons_self]
          cases hlu : irLookup τ w with
          | none =>
              simp only [Option.map_none]
              have hrec := ih htl_nd htl_mem htl_lev
              simp only [hw_nin, ↓reduceIte] at hrec
              exact hrec
          | some b =>
              simp only [Option.map_some, irLookup, List.find?, beq_self_eq_true]
        · have htl_rec := ih htl_nd htl_mem htl_lev
          have hu_iff : (u ∈ prefixVars ((q, w) :: tl)) ↔ (u ∈ prefixVars tl) := by
            simp only [prefixVars, List.map_cons, List.mem_cons, Ne.symm hwu, false_or]
          by_cases hcond : (q == .univ && decide (levelOf P w < levelOf P x)) = true
          · simp only [hcond, ↓reduceIte]
            cases hlu : irLookup τ w with
            | none =>
                simp only [Option.map_none]
                rw [htl_rec]; simp only [hu_iff]
            | some b =>
                simp only [Option.map_some, irLookup, List.find?, beq_false_of_ne hwu]
                dsimp only [irLookup] at htl_rec
                rw [htl_rec]; simp only [hu_iff]
          · have hf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
              Bool.eq_false_iff.mpr hcond
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            rw [htl_rec]; simp only [hu_iff]
  have hu_mem : u ∈ prefixVars P := mem_vars_of_quantOf_eq_some hqu
  have h1 := haux P hnd (fun _ => mem_prefix_of_quantOf hqu) (fun _ _ h => h ▸ hlt)
  simpa only [hu_mem, ↓reduceIte] using h1

private theorem canonAnnot_eqPCNF_indep {n j : Nat} (hj : j < n) (τ : List (Nat × Bool)) :
    canonAnnot (eqPCNF n).qprefix (2 * n + j) τ = canonAnnot (eqPCNF n).qprefix (2 * n) τ := by
  dsimp only [canonAnnot]
  have haux : ∀ (Q : Prefix),
      (∀ p ∈ Q, p.1 = .univ → levelOf (eqPCNF n).qprefix p.2 < 2 * n) →
      Q.filterMap (fun p =>
        if p.1 == .univ && decide (levelOf (eqPCNF n).qprefix p.2 < levelOf (eqPCNF n).qprefix (2 * n + j)) then
          (irLookup τ p.2).map (p.2, ·)
        else none) =
      Q.filterMap (fun p =>
        if p.1 == .univ && decide (levelOf (eqPCNF n).qprefix p.2 < levelOf (eqPCNF n).qprefix (2 * n)) then
          (irLookup τ p.2).map (p.2, ·)
        else none) := by
    intro Q
    induction Q with
    | nil => intro _; rfl
    | cons p ps ih =>
        intro hQ
        dsimp only [List.filterMap]
        have hrec := ih (fun q hq => hQ q (List.mem_cons_of_mem _ hq))
        rcases p with ⟨q, v⟩
        cases q with
        | exist => simp only [show (Quant.exist == Quant.univ) = false from rfl, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]; exact hrec
        | univ =>
            have hv_lt : levelOf (eqPCNF n).qprefix v < 2 * n := hQ (.univ, v) List.mem_cons_self rfl
            have hl1 : levelOf (eqPCNF n).qprefix (2 * n + j) = 2 * n + j :=
              levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by omega)
            have hl0 : levelOf (eqPCNF n).qprefix (2 * n) = 2 * n :=
              levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by omega)
            have h1 : levelOf (eqPCNF n).qprefix v < levelOf (eqPCNF n).qprefix (2 * n + j) := by omega
            have h0 : levelOf (eqPCNF n).qprefix v < levelOf (eqPCNF n).qprefix (2 * n) := by omega
            simp only [beq_self_eq_true, decide_eq_true h1, decide_eq_true h0, Bool.and_self,
              ↓reduceIte]
            cases irLookup τ v <;> simp only [Option.map_none, Option.map_some, hrec]
  refine haux (eqPCNF n).qprefix fun p hp hqu => ?_
  have hp_mem : p.2 ∈ prefixVars (eqPCNF n).qprefix := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hqp : quantOf (eqPCNF n).qprefix p.2 = some .univ := by
    rw [← hqu]; exact quantOf_eq_some_of_mem_prefix (eqPCNF n).wf_prefix hp
  have hu_in : p.2 ∈ (eqSplit n).varsU := (sigma3_var_props (eqSplit n)).2.2.2.2 p.2 hqp
  obtain ⟨k, hk_r, hk_eq⟩ := List.mem_map.mp hu_in
  have hk := List.mem_range.mp hk_r
  rw [levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by omega)]; omega

private theorem irStepsValid_indexed_shf {Φ : PCNF} {steps : List IRStep}
    (hv : irStepsValid Φ [] steps = true) :
    ∀ k (hk : k < steps.length),
      (steps[k]'hk).isValid Φ ((steps.take k).map IRStep.clause) = true := by
  suffices h : ∀ (prev : List IRClause) (ss : List IRStep),
      irStepsValid Φ prev ss = true →
      ∀ k (hk : k < ss.length),
        (ss[k]'hk).isValid Φ (prev ++ (ss.take k).map IRStep.clause) = true by
    intro k hk; simpa using h [] steps hv k hk
  intro prev ss
  induction ss generalizing prev with
  | nil => intro _ _ hk; cases hk
  | cons s rest ih =>
      intro hval k hk
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      cases k with
      | zero => simpa using hs
      | succ k' =>
          have h1 := ih (prev ++ [s.clause]) hrest k' (Nat.lt_of_succ_lt_succ hk)
          simpa [List.append_assoc] using h1

private theorem irClauseEq_mem_iff_shf {c₁ c₂ : IRClause} (h : irClauseEq c₁ c₂ = true) (l : IRLit) :
    l ∈ c₁ ↔ l ∈ c₂ := by
  simp only [irClauseEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun hm => h.1 l hm, fun hm => h.2 l hm⟩

/-- **Unconditional `2 ^ n` Lower Bound for `IR-calc` on `equalityQBF n`:**
Every `IRCalcProof (equalityQBF n)` requires at least `2 ^ n` steps (`2 ^ n ≤ π.size`), because
every Boolean input `x ∈ {0, 1}^n` (`n ≥ 1`) forces at least one `.resolve` step whose pivot
annotation `τ` matches `x` simultaneously on all `n` universal variables `u_0, ..., u_{n-1}`. -/
theorem irCalc_equalityQBF_exp_lower_bound (n : Nat) (π : IRCalcProof (equalityQBF n)) :
    2 ^ n ≤ π.size := by
  cases n with
  | zero => exact π.one_le_size
  | succ m =>
      let N := m + 1
      have hN_pos : 1 ≤ N := Nat.succ_pos m
      obtain ⟨_, hqX, hqU, hqT, _⟩ := sigma3_var_props (eqSplit N)
      have hsteps := irStepsValid_indexed_shf π.valid
      let fullMatch (x : QAssign) (τ : List (Nat × Bool)) : Prop :=
        ∀ j < N, irLookup τ (N + j) = some (x j)
      let eqIRInv (x : QAssign) (C : IRClause) : Prop :=
        (∃ j < N, ∃ τ, ({ var := j, sign := x j, annot := τ } : IRLit) ∈ C) ∨
        (∃ j < N, ∃ τ, ({ var := 2 * N + j, sign := false, annot := τ } : IRLit) ∈ C ∧
          irLookup τ (N + j) = some (x j)) ∨
        (∃ τStar : List (Nat × Bool),
          (∀ j < N, irLookup τStar (N + j) = some (x j) ∨
            ({ var := 2 * N + j, sign := true, annot := τStar } : IRLit) ∈ C) ∧
          (fullMatch x τStar → ∃ j < N, ({ var := 2 * N + j, sign := true, annot := τStar } : IRLit) ∈ C))
      have hneed_res : ∀ x : QAssign,
          ∃ (k : Nat) (hk : k < π.steps.length),
            match π.steps[k]'hk with
            | .resolve _ τ _ _ _ => fullMatch x τ
            | _ => False := by
        intro x
        by_contra hno
        have hno_res : ∀ (k : Nat) (hk : k < π.steps.length) (v : Nat) (τ : List (Nat × Bool))
            (iL iR : Nat) (c : IRClause),
            π.steps[k]'hk = .resolve v τ iL iR c → ¬fullMatch x τ := by
          intro k hk v τ iL iR c heq hfm
          apply hno; refine ⟨k, hk, ?_⟩; rw [heq]; exact hfm
        have hall_inv : ∀ (k : Nat) (hk : k < π.steps.length), eqIRInv x (π.steps[k]'hk).clause := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
              intro hk
              have hvk := hsteps k hk
              let prevK := (π.steps.take k).map IRStep.clause
              change (π.steps[k]'hk).isValid (equalityQBF N) prevK = true at hvk
              cases hsk : π.steps[k]'hk with
              | axiomClause raw c =>
                  rw [hsk] at hvk
                  dsimp only [IRStep.isValid, IRStep.clause] at hvk ⊢
                  simp only [Bool.and_eq_true] at hvk
                  rcases huf : univLitsFalsifying (eqPCNF N).qprefix raw with _ | ξ <;>
                    rw [huf] at hvk
                  · cases hvk.2
                  · have hraw : raw ∈ eqMatrix N := of_decide_eq_true hvk.1.1
                    have hceq := hvk.2
                    dsimp only [eqMatrix] at hraw
                    rcases List.mem_append.mp hraw with hpair | hgoal
                    · obtain ⟨j, hj_r, hj_c⟩ := List.mem_flatMap.mp hpair
                      have hj : j < N := List.mem_range.mp hj_r
                      have hqj : quantOf (eqPCNF N).qprefix j = some .exist := hqX j hj_r
                      have hqt : quantOf (eqPCNF N).qprefix (2 * N + j) = some .exist :=
                        hqT (2 * N + j) (List.mem_map.mpr ⟨j, hj_r, rfl⟩)
                      have hqu : quantOf (eqPCNF N).qprefix (N + j) = some .univ :=
                        (hqU (N + j) (List.mem_map.mpr ⟨j, hj_r, rfl⟩)).1
                      have hlt_ut : levelOf (eqPCNF N).qprefix (N + j) <
                          levelOf (eqPCNF N).qprefix (2 * N + j) :=
                        (hqU (N + j) (List.mem_map.mpr ⟨j, hj_r, rfl⟩)).2 (2 * N + j)
                          (List.mem_map.mpr ⟨j, hj_r, rfl⟩)
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj_c
                      rcases hj_c with rfl | rfl
                      · cases hxj : x j with
                        | true =>
                            left; refine ⟨j, hj, canonAnnot (eqPCNF N).qprefix j ξ, ?_⟩
                            refine (irClauseEq_mem_iff_shf hceq _).mpr ?_
                            dsimp only [irAxiomClause]
                            exact List.mem_map.mpr ⟨⟨j, true⟩,
                              List.mem_filter.mpr ⟨List.mem_cons_self, by simp [isExistVar, hqj]⟩,
                              by simp [hxj]⟩
                        | false =>
                            right; left
                            refine ⟨j, hj, canonAnnot (eqPCNF N).qprefix (2 * N + j) ξ, ?_, ?_⟩
                            · refine (irClauseEq_mem_iff_shf hceq _).mpr ?_
                              dsimp only [irAxiomClause]
                              exact List.mem_map.mpr ⟨⟨2 * N + j, false⟩,
                                List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                  List.mem_cons_self), by simp [isExistVar, hqt]⟩, rfl⟩
                            · rw [irLookup_filterMap_prefix (eqPCNF N).wf_prefix (2 * N + j) (N + j) ξ hqu hlt_ut]
                              simp only [univLitsFalsifying, isUnivVar, hqj, hqt, hqu, beq_self_eq_true,
                                show (some Quant.exist == some Quant.univ) = false from rfl,
                                Bool.false_eq_true, ↓reduceIte, irLookup, List.find?,
                                Option.map_none, Bool.not_true, Option.some.injEq] at huf
                              subst huf
                              simp [irLookup, hxj]
                      · cases hxj : x j with
                        | false =>
                            left; refine ⟨j, hj, canonAnnot (eqPCNF N).qprefix j ξ, ?_⟩
                            refine (irClauseEq_mem_iff_shf hceq _).mpr ?_
                            dsimp only [irAxiomClause]
                            exact List.mem_map.mpr ⟨⟨j, false⟩,
                              List.mem_filter.mpr ⟨List.mem_cons_self, by simp [isExistVar, hqj]⟩,
                              by simp [hxj]⟩
                        | true =>
                            right; left
                            refine ⟨j, hj, canonAnnot (eqPCNF N).qprefix (2 * N + j) ξ, ?_, ?_⟩
                            · refine (irClauseEq_mem_iff_shf hceq _).mpr ?_
                              dsimp only [irAxiomClause]
                              exact List.mem_map.mpr ⟨⟨2 * N + j, false⟩,
                                List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                  List.mem_cons_self), by simp [isExistVar, hqt]⟩, rfl⟩
                            · rw [irLookup_filterMap_prefix (eqPCNF N).wf_prefix (2 * N + j) (N + j) ξ hqu hlt_ut]
                              simp only [univLitsFalsifying, isUnivVar, hqj, hqt, hqu, beq_self_eq_true,
                                show (some Quant.exist == some Quant.univ) = false from rfl,
                                Bool.false_eq_true, ↓reduceIte, irLookup, List.find?,
                                Option.map_none, Bool.not_false, Option.some.injEq] at huf
                              subst huf
                              simp [irLookup, hxj]
                    · obtain rfl := List.mem_singleton.mp hgoal
                      have hξ_nil : ξ = [] := by
                        have haux_nil : ∀ (ls : List QLit),
                            (∀ l ∈ ls, isUnivVar (eqPCNF N).qprefix l.var = false) →
                            univLitsFalsifying (eqPCNF N).qprefix ls = some [] := by
                          intro ls; induction ls with
                          | nil => intro _; rfl
                          | cons a as iha =>
                              intro hall
                              dsimp only [univLitsFalsifying]
                              rw [iha (fun l hl => hall l (List.mem_cons_of_mem _ hl)),
                                hall a List.mem_cons_self]
                              rfl
                        have h := haux_nil ((List.range N).map fun i => ⟨2 * N + i, true⟩) fun l hl => by
                          obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl
                          simp [isUnivVar, hqT (2 * N + i) (List.mem_map.mpr ⟨i, hi_r, rfl⟩)]
                        rw [h] at huf; exact (Option.some.inj huf).symm
                      subst hξ_nil
                      have hcan_nil : ∀ j < N, canonAnnot (eqPCNF N).qprefix (2 * N + j) [] = [] := by
                        intro j _
                        have haux : ∀ (Q : Prefix), Q.filterMap (fun p =>
                            if p.1 == .univ && decide (levelOf (eqPCNF N).qprefix p.2 <
                                levelOf (eqPCNF N).qprefix (2 * N + j)) then
                              (irLookup [] p.2).map (p.2, ·)
                            else none) = [] := by
                          intro Q; induction Q with
                          | nil => rfl
                          | cons p ps ihp =>
                              rw [List.filterMap_cons]
                              have hnone : (if (p.1 == .univ && decide (levelOf (eqPCNF N).qprefix p.2 <
                                    levelOf (eqPCNF N).qprefix (2 * N + j))) then
                                  (irLookup [] p.2).map (p.2, ·) else none) = none := by
                                simp [irLookup]
                              rw [hnone]; exact ihp
                        exact haux (eqPCNF N).qprefix
                      right; right; refine ⟨[], fun j hj => Or.inr ?_, fun hfm => ?_⟩
                      · refine (irClauseEq_mem_iff_shf hceq _).mpr ?_
                        dsimp only [irAxiomClause]
                        have hqt := hqT (2 * N + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
                        refine List.mem_map.mpr ⟨⟨2 * N + j, true⟩,
                          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩,
                            by simp [isExistVar, hqt]⟩, ?_⟩
                        simp only [hcan_nil j hj]
                      · have h0 := hfm 0 hN_pos; cases h0
              | inst idx ξ c =>
                  rw [hsk] at hvk
                  dsimp only [IRStep.isValid, IRStep.clause] at hvk ⊢
                  rcases hget : prevK[idx]? with _ | c₀ <;> rw [hget] at hvk
                  · simp at hvk
                  · have hidx_k : idx < k := by
                      have := (List.getElem?_eq_some_iff.mp hget).1
                      simp only [prevK, List.length_map, List.length_take] at this; omega
                    have hc₀_eq : (π.steps[idx]'(Nat.lt_trans hidx_k hk)).clause = c₀ := by
                      have h := (List.getElem?_eq_some_iff.mp hget).2
                      simpa only [prevK, List.getElem_map, List.getElem_take] using h
                    have hceq := (Bool.and_eq_true_iff.mp hvk).2
                    have hinv0 : eqIRInv x c₀ := hc₀_eq ▸ ih idx hidx_k (Nat.lt_trans hidx_k hk)
                    rcases hinv0 with ⟨j, hj, τ, hmem⟩ | ⟨j, hj, τ, hmem, hlu⟩ | ⟨τStar, hcov, hfm_imp⟩
                    · left
                      refine ⟨j, hj, irInstAnnot (eqPCNF N).qprefix j τ ξ,
                        (irClauseEq_mem_iff_shf hceq _).mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)⟩
                    · right; left
                      have hqu : quantOf (eqPCNF N).qprefix (N + j) = some .univ :=
                        (hqU (N + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)).1
                      have hlt_ut : levelOf (eqPCNF N).qprefix (N + j) <
                          levelOf (eqPCNF N).qprefix (2 * N + j) :=
                        (hqU (N + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)).2
                          (2 * N + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
                      refine ⟨j, hj, irInstAnnot (eqPCNF N).qprefix (2 * N + j) τ ξ,
                        (irClauseEq_mem_iff_shf hceq _).mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩), ?_⟩
                      dsimp only [irInstAnnot]
                      rw [irLookup_filterMap_prefix (eqPCNF N).wf_prefix (2 * N + j) (N + j) _ hqu hlt_ut,
                        irLookup_append_shf, hlu]; rfl
                    · right; right
                      let τNext := canonAnnot (eqPCNF N).qprefix (2 * N) (τStar ++ ξ)
                      have hinst_lit : ∀ j (hj : j < N),
                          ({ var := 2 * N + j, sign := true, annot := τStar } : IRLit) ∈ c₀ →
                          ({ var := 2 * N + j, sign := true, annot := τNext } : IRLit) ∈ c := by
                        intro j hj hmem
                        refine (irClauseEq_mem_iff_shf hceq _).mpr ?_
                        refine List.mem_map.mpr ⟨⟨2 * N + j, true, τStar⟩, hmem, ?_⟩
                        dsimp only [irInstLit, irInstAnnot, τNext]
                        rw [canonAnnot_eqPCNF_indep hj]
                      refine ⟨τNext, fun j hj => ?_, fun hfmNext => ?_⟩
                      · rcases hcov j hj with hlu | hmem
                        · left
                          have hqu : quantOf (eqPCNF N).qprefix (N + j) = some .univ :=
                            (hqU (N + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)).1
                          have hlt_u0 : levelOf (eqPCNF N).qprefix (N + j) <
                              levelOf (eqPCNF N).qprefix (2 * N) := by
                            have := (hqU (N + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)).2
                              (2 * N + 0) (List.mem_map.mpr ⟨0, List.mem_range.mpr hN_pos, rfl⟩)
                            simpa only [Nat.add_zero] using this
                          dsimp only [τNext]
                          rw [irLookup_filterMap_prefix (eqPCNF N).wf_prefix (2 * N) (N + j) _ hqu hlt_u0,
                            irLookup_append_shf, hlu]; rfl
                        · exact Or.inr (hinst_lit j hj hmem)
                      · by_cases hfmOld : fullMatch x τStar
                        · obtain ⟨j, hj, hmem⟩ := hfm_imp hfmOld
                          exact ⟨j, hj, hinst_lit j hj hmem⟩
                        · have hex_miss : ∃ j < N, irLookup τStar (N + j) ≠ some (x j) := by
                            by_contra hall
                            apply hfmOld; intro j hj
                            by_contra hne; exact hall ⟨j, hj, hne⟩
                          obtain ⟨j, hj, hmiss⟩ := hex_miss
                          exact ⟨j, hj, hinst_lit j hj ((hcov j hj).resolve_left hmiss)⟩
              | resolve v τ iL iR c =>
                  rw [hsk] at hvk
                  dsimp only [IRStep.isValid, IRStep.clause] at hvk ⊢
                  rcases hL : prevK[iL]? with _ | cL <;> rw [hL] at hvk
                  · simp at hvk
                  · rcases hR : prevK[iR]? with _ | cR <;> rw [hR] at hvk
                    · simp at hvk
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hvk
                      obtain ⟨⟨⟨hv_ex, _⟩, _⟩, ⟨_, _⟩, hceq⟩ := hvk
                      have hiL : iL < k := by
                        have := (List.getElem?_eq_some_iff.mp hL).1
                        simp only [prevK, List.length_map, List.length_take] at this; omega
                      have hiR : iR < k := by
                        have := (List.getElem?_eq_some_iff.mp hR).1
                        simp only [prevK, List.length_map, List.length_take] at this; omega
                      have hcL_eq : (π.steps[iL]'(Nat.lt_trans hiL hk)).clause = cL := by
                        have h := (List.getElem?_eq_some_iff.mp hL).2
                        simpa only [prevK, List.getElem_map, List.getElem_take] using h
                      have hcR_eq : (π.steps[iR]'(Nat.lt_trans hiR hk)).clause = cR := by
                        have h := (List.getElem?_eq_some_iff.mp hR).2
                        simpa only [prevK, List.getElem_map, List.getElem_take] using h
                      have hinvL : eqIRInv x cL := hcL_eq ▸ ih iL hiL (Nat.lt_trans hiL hk)
                      have hinvR : eqIRInv x cR := hcR_eq ▸ ih iR hiR (Nat.lt_trans hiR hk)
                      have hmemL : ∀ l ∈ cL, l ≠ ⟨v, true, τ⟩ → l ∈ c := fun l hl hne =>
                        (irClauseEq_mem_iff_shf hceq l).mpr
                          (List.mem_append_left _ (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩))
                      have hmemR : ∀ l ∈ cR, l ≠ ⟨v, false, τ⟩ → l ∈ c := fun l hl hne =>
                        (irClauseEq_mem_iff_shf hceq l).mpr
                          (List.mem_append_right _ (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩))
                      have hnot_fm : ¬fullMatch x τ := hno_res k hk v τ iL iR c hsk
                      have hv_mem : v ∈ prefixVars (eqPCNF N).qprefix :=
                        mem_vars_of_quantOf_eq_some (by simp only [isExistVar, beq_iff_eq] at hv_ex; exact hv_ex)
                      rcases (sigma3_var_props (eqSplit N)).1 v hv_mem with hvX | hvU | hvT
                      · have hv_lt : v < N := List.mem_range.mp hvX
                        cases hxv : x v with
                        | true =>
                            rcases hinvR with ⟨j, hj, τ', hmem⟩ | ⟨j, hj, τ', hmem, hlu⟩ | ⟨τStar, hcov, hfm_imp⟩
                            · left; refine ⟨j, hj, τ', hmemR _ hmem fun heq => ?_⟩
                              injection heq with hvj hsj _
                              subst hvj; rw [hxv] at hsj; cases hsj
                            · right; left
                              refine ⟨j, hj, τ', hmemR _ hmem (fun h => by injection h with hvj _ _; omega), hlu⟩
                            · right; right
                              refine ⟨τStar, fun j hj => (hcov j hj).imp_right fun hm =>
                                hmemR _ hm (fun h => by injection h with _ hsj _; cases hsj),
                                fun hfm => let ⟨j, hj, hm⟩ := hfm_imp hfm
                                  ⟨j, hj, hmemR _ hm (fun h => by injection h with _ hsj _; cases hsj)⟩⟩
                        | false =>
                            rcases hinvL with ⟨j, hj, τ', hmem⟩ | ⟨j, hj, τ', hmem, hlu⟩ | ⟨τStar, hcov, hfm_imp⟩
                            · left; refine ⟨j, hj, τ', hmemL _ hmem fun heq => ?_⟩
                              injection heq with hvj hsj _
                              subst hvj; rw [hxv] at hsj; cases hsj
                            · right; left
                              refine ⟨j, hj, τ', hmemL _ hmem (fun h => by injection h with _ hsj _; cases hsj), hlu⟩
                            · right; right
                              refine ⟨τStar, fun j hj => (hcov j hj).imp_right fun hm =>
                                hmemL _ hm (fun h => by injection h with hvj _ _; omega),
                                fun hfm => let ⟨j, hj, hm⟩ := hfm_imp hfm
                                  ⟨j, hj, hmemL _ hm (fun h => by injection h with hvj _ _; omega)⟩⟩
                      · exfalso
                        have := (hqU v hvU).1; simp only [isExistVar, this] at hv_ex; cases hv_ex
                      · obtain ⟨idxT, hidxT_r, rfl⟩ := List.mem_map.mp hvT
                        have hidxT : idxT < N := List.mem_range.mp hidxT_r
                        by_cases hlu_piv : irLookup τ (N + idxT) = some (x idxT)
                        · rcases hinvL with ⟨j, hj, τ', hmem⟩ | ⟨j, hj, τ', hmem, hlu⟩ | ⟨τStar, hcov, hfm_imp⟩
                          · left; refine ⟨j, hj, τ', hmemL _ hmem (fun h => by injection h with hvj _ _; omega)⟩
                          · right; left
                            refine ⟨j, hj, τ', hmemL _ hmem (fun h => by injection h with _ hsj _; cases hsj), hlu⟩
                          · right; right
                            by_cases hτeq : τStar = τ
                            · subst hτeq
                              refine ⟨τStar, fun j hj => ?_, fun hfm => False.elim (hnot_fm hfm)⟩
                              by_cases hjeq : j = idxT
                              · subst hjeq; exact Or.inl hlu_piv
                              · exact (hcov j hj).imp_right fun hm =>
                                  hmemL _ hm (fun h => by injection h with hvj _ _; omega)
                            · refine ⟨τStar, fun j hj => (hcov j hj).imp_right fun hm =>
                                hmemL _ hm (fun h => by injection h with _ _ hτ; exact hτeq hτ),
                                fun hfm => let ⟨j, hj, hm⟩ := hfm_imp hfm;
                                  ⟨j, hj, hmemL _ hm (fun h => by injection h with _ _ hτ; exact hτeq hτ)⟩⟩
                        · rcases hinvR with ⟨j, hj, τ', hmem⟩ | ⟨j, hj, τ', hmem, hlu⟩ | ⟨τStar, hcov, hfm_imp⟩
                          · left; refine ⟨j, hj, τ', hmemR _ hmem (fun h => by injection h with hvj _ _; omega)⟩
                          · right; left; refine ⟨j, hj, τ', hmemR _ hmem fun heq => ?_, hlu⟩
                            injection heq with hvj _ hτj
                            have hjeq : j = idxT := by omega
                            subst hjeq; subst hτj; exact hlu_piv hlu
                          · right; right
                            refine ⟨τStar, fun j hj => (hcov j hj).imp_right fun hm =>
                              hmemR _ hm (fun h => by injection h with _ hsj _; cases hsj),
                              fun hfm => let ⟨j, hj, hm⟩ := hfm_imp hfm;
                                ⟨j, hj, hmemR _ hm (fun h => by injection h with _ hsj _; cases hsj)⟩⟩
        have hpos : 0 < π.steps.length := π.one_le_size
        have hlast_lt : π.steps.length - 1 < π.steps.length := by omega
        have hlast_nil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
          rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
        have hinv_last := hall_inv (π.steps.length - 1) hlast_lt
        rw [hlast_nil] at hinv_last
        rcases hinv_last with ⟨_, _, _, hm⟩ | ⟨_, _, _, hm, _⟩ | ⟨τStar, hcov, hfm_imp⟩
        · cases hm
        · cases hm
        · have hfm : fullMatch x τStar := fun j hj => (hcov j hj).resolve_right (by intro h; cases h)
          obtain ⟨_, _, hm⟩ := hfm_imp hfm; cases hm
      let ws := wordsOfLen N
      let matchStep (i : Fin ws.length) (k : Nat) : Bool :=
        match π.steps[k]? with
        | some (.resolve _ τ _ _ _) =>
            (List.range N).all fun j => irLookup τ (N + j) == some (wordToQAssign (ws[i.val]'i.isLt) j)
        | _ => false
      let pick (i : Fin ws.length) : Nat := ((List.range π.steps.length).find? (matchStep i)).getD 0
      have hpick : ∀ i : Fin ws.length, pick i < π.steps.length ∧ matchStep i (pick i) = true := by
        intro i
        obtain ⟨k₀, hk₀_lt, hk₀_fm⟩ := hneed_res (wordToQAssign (ws[i.val]'i.isLt))
        have hk₀_ok : matchStep i k₀ = true := by
          dsimp only [matchStep]
          rw [List.getElem?_eq_getElem hk₀_lt]
          cases hsk : π.steps[k₀]'hk₀_lt with
          | axiomClause _ _ | inst _ _ _ => rw [hsk] at hk₀_fm; exact False.elim hk₀_fm
          | resolve _ τ _ _ _ =>
              rw [hsk] at hk₀_fm
              exact List.all_eq_true.mpr fun j hj => beq_iff_eq.mpr (hk₀_fm j (List.mem_range.mp hj))
        rcases hf : (List.range π.steps.length).find? (matchStep i) with _ | kF
        · exact False.elim ((List.find?_eq_none.mp hf) k₀ (List.mem_range.mpr hk₀_lt) hk₀_ok)
        · have hp_eq : pick i = kF := by dsimp only [pick]; rw [hf]; rfl
          rw [hp_eq]
          exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), List.find?_some (p := matchStep i) hf⟩
      have hinj : ws.length ≤ π.steps.length := by
        refine inj_fin_le pick (fun i => (hpick i).1) fun i j hij => ?_
        have hmi := (hpick i).2
        have hmj := (hpick j).2
        rw [hij] at hmi
        have hlt := (hpick j).1
        dsimp only [matchStep] at hmi hmj
        rw [List.getElem?_eq_getElem hlt] at hmi hmj
        cases hst : π.steps[pick j]'hlt with
        | axiomClause _ _ | inst _ _ _ => rw [hst] at hmi; cases hmi
        | resolve _ τ _ _ _ =>
            rw [hst] at hmi hmj
            have hbits : (List.range N).map (wordToQAssign (ws[i.val]'i.isLt)) =
                (List.range N).map (wordToQAssign (ws[j.val]'j.isLt)) := by
              refine List.map_congr_left fun b hb => ?_
              have h1 := eq_of_beq (List.all_eq_true.mp hmi b hb)
              have h2 := eq_of_beq (List.all_eq_true.mp hmj b hb)
              have h12 : some (wordToQAssign (ws[i.val]'i.isLt) b) =
                  some (wordToQAssign (ws[j.val]'j.isLt) b) := h1.symm.trans h2
              exact Option.some.inj h12
            rw [map_wordToQAssign_full (List.getElem_mem i.isLt),
              map_wordToQAssign_full (List.getElem_mem j.isLt)] at hbits
            exact Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup N)).mp hbits)
      simpa only [ws, wordsOfLen_length, IRCalcProof.size] using hinj

/-! ## Section 3: Linear `LD-Q-Res`, Depth-2 `AC⁰-Frege + ∀-red`, & Fixed-Input Propositional Refutations -/

private def eqLDPhase1 (n : Nat) : List LDStep :=
  (List.range n).flatMap fun i =>
    [ .axiomClause [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩],
      .axiomClause [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩],
      .ldResolve i (3 * i) (3 * i + 1) [⟨n + i, .star⟩, ⟨2 * n + i, .neg⟩] ]

private def eqLDGoalRem (n k : Nat) : LDClause :=
  (List.range' k (n - k)).map (fun i => ⟨2 * n + i, .pos⟩) ++
  (List.range k).map (fun i => ⟨n + i, .star⟩)

private def eqLDPhase2 (n : Nat) : List LDStep :=
  .axiomClause ((List.range n).map fun i => ⟨2 * n + i, true⟩) ::
  (List.range n).map fun k =>
    .ldResolve (2 * n + k) (3 * n + k) (3 * k + 2) (eqLDGoalRem n (k + 1))

private def eqLDPhase3 (n : Nat) : List LDStep :=
  (List.range n).map fun k =>
    .univRed (n + k) (4 * n + k) ((List.range' (k + 1) (n - (k + 1))).map fun i => ⟨n + i, .star⟩)

private theorem eqLD_nodup_range'_map {s len : Nat} {f : Nat → LDLit}
    (hinj : ∀ a b, (f a).var = (f b).var → a = b) :
    (((List.range' s len).map f).map LDLit.var).Nodup := by
  rw [List.map_map]
  exact nodup_map_of_inj List.nodup_range' fun a b h => hinj a b h

private theorem eqLD_goalRem_nodup (n k : Nat) :
    ((eqLDGoalRem n k).map LDLit.var).Nodup := by
  dsimp only [eqLDGoalRem]
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨eqLD_nodup_range'_map (fun a b h => by dsimp at h; omega),
    by rw [List.map_map]; exact nodup_map_of_inj List.nodup_range (fun a b h => by dsimp at h; omega),
    fun a ha b hb heq => ?_⟩
  obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp hl1
  obtain ⟨l2, hl2, rfl⟩ := List.mem_map.mp hb
  obtain ⟨i2, hi2, rfl⟩ := List.mem_map.mp hl2
  have h1 := List.mem_range'.mp hi1
  have h2 := List.mem_range.mp hi2
  dsimp only at heq
  omega

/-- **Explicit `5 * n + 1`-Step Linear `LD-Q-Res` Refutation of `equalityQBF n`:**
Merges `x_i ∨ u_i ∨ ¬t_i` and `¬x_i ∨ ¬u_i ∨ ¬t_i` on `x_i` into `[u_i^*, ¬t_i]` (`3 * n` steps),
resolves the goal clause `[t_0, ..., t_{n-1}]` sequentially into `[u_0^*, ..., u_{n-1}^*]`
(`n + 1` steps), and universally reduces `u_0, ..., u_{n-1}` (`n` steps). -/
theorem ldQRes_equalityQBF_linear_refutation (n : Nat) :
    ∃ π : LDQResProof (equalityQBF n),
      π.size = 5 * n + 1 ∧ π.litSize ≤ 2 * (n + 1) ^ 2 + 16 * n + 2 := by
  obtain ⟨_, hqX, hqU, hqT, _⟩ := sigma3_var_props (eqSplit n)
  let p1 := eqLDPhase1 n
  let p2 := eqLDPhase2 n
  let p3 := eqLDPhase3 n
  let allSteps := p1 ++ p2 ++ p3
  have hp1_len : p1.length = 3 * n := by
    dsimp only [p1, eqLDPhase1]
    have hgen : ∀ m : Nat, ((List.range m).flatMap fun i =>
        [ LDStep.axiomClause [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩],
          .axiomClause [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩],
          .ldResolve i (3 * i) (3 * i + 1) [⟨n + i, .star⟩, ⟨2 * n + i, .neg⟩] ]).length = 3 * m := by
      intro m; induction m with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
          simp only [List.length_cons, List.length_nil]; omega
    exact hgen n
  have hp2_len : p2.length = n + 1 := by simp [p2, eqLDPhase2]
  have hp3_len : p3.length = n := by simp [p3, eqLDPhase3]
  have hax_pair_mem : ∀ i < n,
      [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩] ∈ (equalityQBF n).matrix ∧
      [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩] ∈ (equalityQBF n).matrix := by
    intro i hi
    dsimp only [equalityQBF, eqPCNF, eqMatrix]
    refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩),
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  have hax_goal_mem : ((List.range n).map fun i => ⟨2 * n + i, true⟩) ∈ (equalityQBF n).matrix :=
    List.mem_append_right _ List.mem_cons_self
  have hpair_norm : ∀ i < n, ∀ b : Bool,
      normLDClause (ldClauseFromQClause [⟨i, b⟩, ⟨n + i, b⟩, ⟨2 * n + i, false⟩]) =
        [⟨i, if b then .pos else .neg⟩, ⟨n + i, if b then .pos else .neg⟩, ⟨2 * n + i, .neg⟩] := by
    intro i hi b
    refine normLDClause_eq_self_of_nodup ?_
    simp only [ldClauseFromQClause, ldLitFromQLit, List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hp1_valid : ldStepsValid (equalityQBF n) [] p1 = true ∧
      ∀ k < n, (let cls := p1.map LDStep.clause; cls[3 * k + 2]?) =
        some [⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] := by
    suffices hgen : ∀ m ≤ n,
        let seg := (List.range m).flatMap fun i =>
          [ LDStep.axiomClause [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩],
            .axiomClause [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩],
            .ldResolve i (3 * i) (3 * i + 1) [⟨n + i, .star⟩, ⟨2 * n + i, .neg⟩] ]
        seg.length = 3 * m ∧
        ldStepsValid (equalityQBF n) [] seg = true ∧
        ∀ k < m, (let cls := seg.map LDStep.clause; cls[3 * k + 2]?) =
          some [⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] by
      have h := hgen n (Nat.le_refl n)
      exact ⟨h.2.1, h.2.2⟩
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
        intro hk_le
        obtain ⟨hlen_k, hval_k, hget_k⟩ := ih (by omega)
        have hk : k < n := by omega
        let segK := (List.range k).flatMap fun i =>
          [ LDStep.axiomClause [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩],
            .axiomClause [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩],
            .ldResolve i (3 * i) (3 * i + 1) [⟨n + i, .star⟩, ⟨2 * n + i, .neg⟩] ]
        let tri : List LDStep :=
          [ .axiomClause [⟨k, true⟩, ⟨n + k, true⟩, ⟨2 * n + k, false⟩],
            .axiomClause [⟨k, false⟩, ⟨n + k, false⟩, ⟨2 * n + k, false⟩],
            .ldResolve k (3 * k) (3 * k + 1) [⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] ]
        have hsplit : ((List.range (k + 1)).flatMap fun i =>
            [ LDStep.axiomClause [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩],
              .axiomClause [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩],
              .ldResolve i (3 * i) (3 * i + 1) [⟨n + i, .star⟩, ⟨2 * n + i, .neg⟩] ]) = segK ++ tri := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [hsplit]
        have hprev_len : (segK.map LDStep.clause).length = 3 * k := by rw [List.length_map, hlen_k]
        have hnt1 : isNonTaut [⟨k, true⟩, ⟨n + k, true⟩, ⟨2 * n + k, false⟩] = true := by
          refine isNonTaut_of_nodup_vars ?_
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        have hnt2 : isNonTaut [⟨k, false⟩, ⟨n + k, false⟩, ⟨2 * n + k, false⟩] = true := by
          refine isNonTaut_of_nodup_vars ?_
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, List.nodup_nil, not_false_eq_true, and_true, not_or]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        have htri_val : ldStepsValid (equalityQBF n) (segK.map LDStep.clause) tri = true := by
          dsimp only [tri, ldStepsValid, LDStep.isValid, LDStep.clause]
          have hax1 := (hax_pair_mem k hk).1
          have hax2 := (hax_pair_mem k hk).2
          let cls2 := (segK.map LDStep.clause ++ [normLDClause (ldClauseFromQClause
              [⟨k, true⟩, ⟨n + k, true⟩, ⟨2 * n + k, false⟩])]) ++
              [normLDClause (ldClauseFromQClause [⟨k, false⟩, ⟨n + k, false⟩, ⟨2 * n + k, false⟩])]
          have hgetL : cls2[3 * k]? =
              some [⟨k, .pos⟩, ⟨n + k, .pos⟩, ⟨2 * n + k, .neg⟩] := by
            dsimp only [cls2]
            rw [List.append_assoc, List.getElem?_append_right (by omega), hprev_len, Nat.sub_self,
              List.cons_append, List.getElem?_cons_zero, hpair_norm k hk true]; rfl
          have hgetR : cls2[3 * k + 1]? =
              some [⟨k, .neg⟩, ⟨n + k, .neg⟩, ⟨2 * n + k, .neg⟩] := by
            dsimp only [cls2]
            rw [List.append_assoc, List.getElem?_append_right (by omega), hprev_len,
              show 3 * k + 1 - 3 * k = 1 from by omega, List.cons_append, List.nil_append,
              List.getElem?_cons_succ, List.getElem?_cons_zero, hpair_norm k hk false]; rfl
          dsimp only [cls2] at hgetL hgetR
          rw [hgetL, hgetR]
          have hqk : isExistVar (eqPCNF n).qprefix k = true := by
            simp [isExistVar, hqX k (List.mem_range.mpr hk)]
          have hqu : isExistVar (eqPCNF n).qprefix (n + k) = false := by
            simp [isExistVar, (hqU (n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1]
          have hqt : isExistVar (eqPCNF n).qprefix (2 * n + k) = true := by
            simp [isExistVar, hqT (2 * n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)]
          have hlev_ku : ¬(levelOf (eqPCNF n).qprefix (n + k) < levelOf (eqPCNF n).qprefix k) := by
            rw [levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by omega),
              levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by omega)]; omega
          have hmrg : ldMergeClauses [⟨k, .pos⟩, ⟨n + k, .pos⟩, ⟨2 * n + k, .neg⟩]
              [⟨k, .neg⟩, ⟨n + k, .neg⟩, ⟨2 * n + k, .neg⟩] k = [⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] := by
            dsimp only [ldMergeClauses, normLDClause, List.filter]
            have h1 : (k != k) = false := by simp
            have h2 : (n + k != k) = true := bne_iff_ne.mpr (by omega)
            have h3 : (2 * n + k != k) = true := bne_iff_ne.mpr (by omega)
            have h4 : (n + k == 2 * n + k) = false := beq_false_of_ne (by omega)
            have h5 : (n + k == n + k) = true := beq_self_eq_true _
            have h6 : (2 * n + k == 2 * n + k) = true := beq_self_eq_true _
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
              List.foldl_cons, List.foldl_nil, mergeLitInto, h4, h5, h6, mergeLDPol]
          have hne_ku : (k != n + k) = true := bne_iff_ne.mpr (by omega)
          have hne_kt : (k != 2 * n + k) = true := bne_iff_ne.mpr (by omega)
          have hne_uk : (n + k != k) = true := bne_iff_ne.mpr (by omega)
          have hne_tk : (2 * n + k != k) = true := bne_iff_ne.mpr (by omega)
          have hne_ut : (n + k != 2 * n + k) = true := bne_iff_ne.mpr (by omega)
          have hne_tu : (2 * n + k != n + k) = true := bne_iff_ne.mpr (by omega)
          have heq_uk_f : (n + k == k) = false := beq_false_of_ne (by omega)
          have heq_tk_f : (2 * n + k == k) = false := beq_false_of_ne (by omega)
          simp only [decide_eq_true hax1, hnt1, decide_eq_true hax2, hnt2, hqk,
            List.mem_cons, true_or, decide_true, List.all_cons, List.all_nil,
            bne_self_eq_false, beq_self_eq_true, heq_uk_f, heq_tk_f,
            hne_uk, hne_tk, Bool.true_or, Bool.and_true, Bool.true_and,
            ldResolveCompat, ldExistWellFormed, hne_ku, hne_kt, hne_ut, hne_tu,
            hqu, hqt, hlev_ku, hmrg, decide_true, Bool.false_eq_true, ↓reduceIte]
          decide
        refine ⟨by rw [List.length_append, hlen_k]; dsimp [tri]; omega, ?_, fun j hj => ?_⟩
        · rw [ldStepsValid_append, hval_k, Bool.true_and]
          simpa only [List.nil_append] using htri_val
        · by_cases hjk : j < k
          · rw [List.map_append, List.getElem?_append_left (by rw [List.length_map, hlen_k]; omega)]
            exact hget_k j hjk
          · have hjeq : j = k := by omega
            subst j
            rw [List.map_append, List.getElem?_append_right (by rw [List.length_map, hlen_k]; omega),
              hprev_len, show 3 * k + 2 - 3 * k = 2 from by omega]; rfl
  have hgoal_norm : normLDClause (ldClauseFromQClause ((List.range n).map fun i => ⟨2 * n + i, true⟩)) =
      eqLDGoalRem n 0 := by
    have heq_l : ldClauseFromQClause ((List.range n).map fun i => ⟨2 * n + i, true⟩) = eqLDGoalRem n 0 := by
      simp only [ldClauseFromQClause, eqLDGoalRem, Nat.sub_zero, List.range_zero, List.map_nil,
        List.append_nil, ← List.range_eq_range', List.map_map, Function.comp_def, ldLitFromQLit, ↓reduceIte]
    rw [heq_l]
    exact normLDClause_eq_self_of_nodup (eqLD_goalRem_nodup n 0)
  have hp2_valid : ldStepsValid (equalityQBF n) (p1.map LDStep.clause) p2 = true ∧
      (let cls := (p1 ++ p2).map LDStep.clause; cls[4 * n]?) = some (eqLDGoalRem n n) := by
    have hgoal_nt : isNonTaut ((List.range n).map fun i => ⟨2 * n + i, true⟩) = true := by
      refine isNonTaut_of_nodup_vars ?_
      rw [List.map_map]
      exact nodup_map_of_inj List.nodup_range fun a b h => by dsimp at h; omega
    have hstep0 : (LDStep.axiomClause ((List.range n).map fun i => ⟨2 * n + i, true⟩)).isValid
        (equalityQBF n) (p1.map LDStep.clause) = true := by
      simp only [LDStep.isValid, decide_eq_true hax_goal_mem, hgoal_nt, Bool.and_self]
    let p1Cl := p1.map LDStep.clause
    have hp1Cl_len : p1Cl.length = 3 * n := by simp [p1Cl, hp1_len]
    suffices hgen : ∀ m ≤ n,
        let seg := (List.range m).map fun k =>
          LDStep.ldResolve (2 * n + k) (3 * n + k) (3 * k + 2) (eqLDGoalRem n (k + 1))
        let cls := (p1Cl ++ [eqLDGoalRem n 0]) ++ seg.map LDStep.clause
        ldStepsValid (equalityQBF n) (p1Cl ++ [eqLDGoalRem n 0]) seg = true ∧
        cls[3 * n + m]? = some (eqLDGoalRem n m) by
      obtain ⟨hv, hget⟩ := hgen n (Nat.le_refl n)
      have hv_all : ldStepsValid (equalityQBF n) p1Cl p2 = true := by
        dsimp only [p2, eqLDPhase2, ldStepsValid]
        rw [hstep0, Bool.true_and]
        dsimp only [LDStep.clause]; rw [hgoal_norm]
        exact hv
      refine ⟨hv_all, ?_⟩
      have hmap : (p1 ++ p2).map LDStep.clause =
          (p1Cl ++ [eqLDGoalRem n 0]) ++
            ((List.range n).map fun k =>
              LDStep.ldResolve (2 * n + k) (3 * n + k) (3 * k + 2) (eqLDGoalRem n (k + 1))).map
                LDStep.clause := by
        simp only [p2, eqLDPhase2, List.map_append, List.map_cons, LDStep.clause, hgoal_norm,
          List.append_assoc, List.singleton_append, p1Cl]
      rw [hmap, show 4 * n = 3 * n + n from by omega]
      exact hget
    intro m; induction m with
    | zero =>
        intro _
        refine ⟨rfl, ?_⟩
        simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
        rw [List.getElem?_append_right (by omega), hp1Cl_len, Nat.sub_self]; rfl
    | succ k ih =>
        intro hk_le
        obtain ⟨hv_k, hget_k⟩ := ih (by omega)
        have hk : k < n := by omega
        let segK := (List.range k).map fun j =>
          LDStep.ldResolve (2 * n + j) (3 * n + j) (3 * j + 2) (eqLDGoalRem n (j + 1))
        let stK := LDStep.ldResolve (2 * n + k) (3 * n + k) (3 * k + 2) (eqLDGoalRem n (k + 1))
        let prev := (p1Cl ++ [eqLDGoalRem n 0]) ++ segK.map LDStep.clause
        have hprev_len : prev.length = 3 * n + k + 1 := by
          simp [prev, hp1Cl_len, segK]; omega
        have hgetL : prev[3 * n + k]? = some (eqLDGoalRem n k) := hget_k
        have hgetR : prev[3 * k + 2]? = some [⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] := by
          dsimp only [prev]
          rw [List.append_assoc, List.getElem?_append_left (by omega)]
          exact hp1_valid.2 k hk
        have hstK_val : stK.isValid (equalityQBF n) prev = true := by
          dsimp only [stK, LDStep.isValid]
          rw [hgetL, hgetR]
          have hqt : isExistVar (eqPCNF n).qprefix (2 * n + k) = true := by
            simp [isExistVar, hqT (2 * n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)]
          have hsplit_r : List.range' k (n - k) = k :: List.range' (k + 1) (n - (k + 1)) := by
            rw [show n - k = (n - (k + 1)) + 1 from by omega, List.range'_succ]
          have hpos_in : ({ var := 2 * n + k, pol := .pos } : LDLit) ∈ eqLDGoalRem n k := by
            dsimp only [eqLDGoalRem]; rw [hsplit_r]
            exact List.mem_append_left _ List.mem_cons_self
          have honlyL : (eqLDGoalRem n k).all (fun l => l.var != 2 * n + k || l.pol == .pos) = true := by
            refine List.all_eq_true.mpr fun l hl => ?_
            rcases List.mem_append.mp hl with h1 | h2
            · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; simp
            · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
              have := List.mem_range.mp hi; simp [bne_iff_ne]; omega
          have honlyR : ([⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] : LDClause).all
              (fun l => l.var != 2 * n + k || l.pol == .neg) = true := by
            simp [bne_iff_ne]; omega
          have hcomp : ldResolveCompat (eqPCNF n).qprefix (2 * n + k)
              (eqLDGoalRem n k) [⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] = true := by
            simp only [ldResolveCompat, Bool.and_eq_true, List.all_eq_true]
            refine ⟨⟨fun l hl l' hl' => ?_, ?_⟩, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
              rcases hl' with rfl | rfl
              · have hne : l.var ≠ n + k := by
                  rcases List.mem_append.mp hl with h1 | h2
                  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; dsimp; omega
                  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
                    have := List.mem_range.mp hi; dsimp; omega
                simp [bne_iff_ne.mpr hne]
              · by_cases heq : l.var = 2 * n + k
                · simp [heq]
                · simp [bne_iff_ne.mpr heq]
            · refine List.all_eq_true.mpr fun l hl => ?_
              rcases List.mem_append.mp hl with h1 | h2
              · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
                have hi_b := List.mem_range'.mp hi
                have hex : isExistVar (eqPCNF n).qprefix (2 * n + i) = true := by
                  simp [isExistVar, hqT (2 * n + i) (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)]
                simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
                  Bool.or_eq_true, beq_iff_eq]
                refine ⟨by decide, fun l' hl' => ?_⟩
                rcases List.mem_append.mp hl' with h1' | h2'
                · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1'; exact Or.inr rfl
                · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2'
                  have := List.mem_range.mp hj; left; dsimp; omega
              · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
                have hnex : isExistVar (eqPCNF n).qprefix (n + i) = false := by
                  simp [isExistVar, (hqU (n + i) (List.mem_map.mpr ⟨i,
                    List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hi) hk), rfl⟩)).1]
                simp [hnex]
            · have hnex : isExistVar (eqPCNF n).qprefix (n + k) = false := by
                simp [isExistVar, (hqU (n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1]
              have hne_ut : (n + k != 2 * n + k) = true := bne_iff_ne.mpr (by omega)
              simp [ldExistWellFormed, hnex, hqt, hne_ut]
          have hmrg : ldMergeClauses (eqLDGoalRem n k) [⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] (2 * n + k) =
              eqLDGoalRem n (k + 1) := by
            have hfiltL : (eqLDGoalRem n k).filter (fun l => l.var != 2 * n + k) =
                (List.range' (k + 1) (n - (k + 1))).map (fun i => ⟨2 * n + i, .pos⟩) ++
                (List.range k).map (fun i => ⟨n + i, .star⟩) := by
              dsimp only [eqLDGoalRem]
              rw [hsplit_r, List.map_cons, List.cons_append, List.filter_cons]
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filter_append]
              rw [List.filter_eq_self.mpr (fun l hl => by
                    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
                    have := List.mem_range'.mp hi; exact bne_iff_ne.mpr (by dsimp; omega)),
                List.filter_eq_self.mpr (fun l hl => by
                    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
                    have := List.mem_range.mp hi; exact bne_iff_ne.mpr (by dsimp; omega))]
            have hfiltR : ([⟨n + k, .star⟩, ⟨2 * n + k, .neg⟩] : LDClause).filter
                (fun l => l.var != 2 * n + k) = [⟨n + k, .star⟩] := by
              have hne_ut : (n + k != 2 * n + k) = true := bne_iff_ne.mpr (by omega)
              simp [hne_ut]
            dsimp only [ldMergeClauses]
            rw [hfiltL, hfiltR, List.append_assoc]
            have hcomb_eq : (List.range' (k + 1) (n - (k + 1))).map (fun i => ⟨2 * n + i, .pos⟩) ++
                ((List.range k).map (fun i => ⟨n + i, .star⟩) ++ [⟨n + k, .star⟩]) =
                eqLDGoalRem n (k + 1) := by
              dsimp only [eqLDGoalRem]
              rw [List.range_succ, List.map_append, List.map_singleton]
            rw [hcomb_eq]
            exact normLDClause_eq_self_of_nodup (eqLD_goalRem_nodup n (k + 1))
          simp only [hqt, decide_eq_true hpos_in, List.mem_cons, true_or, or_true, decide_true,
            honlyL, honlyR, hcomp, hmrg, Bool.and_self]
        have hsplit_s : ((List.range (k + 1)).map fun j =>
            LDStep.ldResolve (2 * n + j) (3 * n + j) (3 * j + 2) (eqLDGoalRem n (j + 1))) =
            segK ++ [stK] := by
          rw [List.range_succ, List.map_append, List.map_singleton]
        rw [hsplit_s]
        refine ⟨?_, ?_⟩
        · rw [ldStepsValid_append, hv_k, Bool.true_and]
          dsimp only [ldStepsValid]
          rw [hstK_val]; rfl
        · rw [List.map_append, List.map_singleton, ← List.append_assoc]
          let cls' := prev ++ [stK.clause]
          change cls'[3 * n + (k + 1)]? = some (eqLDGoalRem n (k + 1))
          dsimp only [cls']
          rw [List.getElem?_append_right (by omega), hprev_len,
            show 3 * n + (k + 1) - (3 * n + k + 1) = 0 from by omega]; rfl
  have hp3_valid : ldStepsValid (equalityQBF n) ((p1 ++ p2).map LDStep.clause) p3 = true := by
    let base := (p1 ++ p2).map LDStep.clause
    have hbase_len : base.length = 4 * n + 1 := by simp [base, hp1_len, hp2_len]; omega
    suffices hgen : ∀ m ≤ n,
        let seg := (List.range m).map fun k =>
          LDStep.univRed (n + k) (4 * n + k)
            ((List.range' (k + 1) (n - (k + 1))).map fun i => ⟨n + i, .star⟩)
        let cls := base ++ seg.map LDStep.clause
        ldStepsValid (equalityQBF n) base seg = true ∧
        cls[4 * n + m]? =
          some ((List.range' m (n - m)).map fun i => ⟨n + i, .star⟩) from (hgen n (Nat.le_refl n)).1
    intro m; induction m with
    | zero =>
        intro _
        refine ⟨rfl, ?_⟩
        simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
        have heq0 : eqLDGoalRem n n = (List.range' 0 (n - 0)).map fun i => ⟨n + i, .star⟩ := by
          simp [eqLDGoalRem, ← List.range_eq_range']
        rw [← heq0]; exact hp2_valid.2
    | succ k ih =>
        intro hk_le
        obtain ⟨hv_k, hget_k⟩ := ih (by omega)
        have hk : k < n := by omega
        let segK := (List.range k).map fun j =>
          LDStep.univRed (n + j) (4 * n + j)
            ((List.range' (j + 1) (n - (j + 1))).map fun i => ⟨n + i, .star⟩)
        let stK := LDStep.univRed (n + k) (4 * n + k)
          ((List.range' (k + 1) (n - (k + 1))).map fun i => ⟨n + i, .star⟩)
        let prev := base ++ segK.map LDStep.clause
        have hprev_len : prev.length = 4 * n + k + 1 := by simp [prev, hbase_len, segK]; omega
        have hstK_val : stK.isValid (equalityQBF n) prev = true := by
          dsimp only [stK, LDStep.isValid]
          rw [hget_k]
          have hqu : isUnivVar (eqPCNF n).qprefix (n + k) = true := by
            simp [isUnivVar, (hqU (n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1]
          have hnoex : ((List.range' k (n - k)).map fun i => (⟨n + i, .star⟩ : LDLit)).all
              (fun l => !isExistVar (eqPCNF n).qprefix l.var ||
                decide (levelOf (eqPCNF n).qprefix l.var < levelOf (eqPCNF n).qprefix (n + k))) = true := by
            refine List.all_eq_true.mpr fun l hl => ?_
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
            have hi_b := List.mem_range'.mp hi
            have hnex : isExistVar (eqPCNF n).qprefix (n + i) = false := by
              simp [isExistVar, (hqU (n + i) (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)).1]
            simp [hnex]
          have hfilt : ((List.range' k (n - k)).map fun i => (⟨n + i, .star⟩ : LDLit)).filter
              (fun l => l.var != n + k) =
              (List.range' (k + 1) (n - (k + 1))).map fun i => (⟨n + i, .star⟩ : LDLit) := by
            rw [show n - k = (n - (k + 1)) + 1 from by omega, List.range'_succ, List.map_cons,
              List.filter_cons]
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact List.filter_eq_self.mpr fun l hl => by
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
              have := List.mem_range'.mp hi; exact bne_iff_ne.mpr (by dsimp; omega)
          simp only [hqu, hnoex, hfilt, decide_true, Bool.and_self]
        have hsplit_s : ((List.range (k + 1)).map fun j =>
            LDStep.univRed (n + j) (4 * n + j)
              ((List.range' (j + 1) (n - (j + 1))).map fun i => ⟨n + i, .star⟩)) = segK ++ [stK] := by
          rw [List.range_succ, List.map_append, List.map_singleton]
        rw [hsplit_s]
        refine ⟨?_, ?_⟩
        · rw [ldStepsValid_append, hv_k, Bool.true_and]
          dsimp only [ldStepsValid]; rw [hstK_val]; rfl
        · rw [List.map_append, List.map_singleton, ← List.append_assoc]
          let cls' := prev ++ [stK.clause]
          change cls'[4 * n + (k + 1)]? = _
          dsimp only [cls']
          rw [List.getElem?_append_right (by omega), hprev_len,
            show 4 * n + (k + 1) - (4 * n + k + 1) = 0 from by omega]; rfl
  have hall_len : allSteps.length = 5 * n + 1 := by
    simp only [allSteps, List.length_append, hp1_len, hp2_len, hp3_len]; omega
  have hall_ne : allSteps ≠ [] := by intro h; rw [h] at hall_len; simp at hall_len
  have hall_val : ldStepsValid (equalityQBF n) [] allSteps = true := by
    dsimp only [allSteps]
    rw [ldStepsValid_append, ldStepsValid_append, hp1_valid.1, Bool.true_and]
    simp only [List.nil_append]
    rw [hp2_valid.1, Bool.true_and]
    exact hp3_valid
  have hall_last : (allSteps.getLast hall_ne).clause = [] := by
    cases n with
    | zero => rfl
    | succ m =>
        have hp3_ne : p3 ≠ [] := by intro h; rw [h] at hp3_len; simp at hp3_len
        have hlast_eq : allSteps.getLast hall_ne = p3.getLast hp3_ne :=
          List.getLast_append_of_ne_nil hall_ne hp3_ne
        rw [hlast_eq, List.getLast_eq_getElem hp3_ne]
        dsimp only [p3, eqLDPhase3]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
          LDStep.clause, show m + 1 - 1 + 1 = m + 1 from by omega, Nat.sub_self, List.range'_zero,
          List.map_nil]
  let π : LDQResProof (equalityQBF n) := ⟨allSteps, hall_ne, hall_val, hall_last⟩
  have hlit : π.litSize ≤ 2 * (n + 1) ^ 2 + 16 * n + 2 := by
    have hfold_bound : ∀ (ss : List LDStep) (B init : Nat), (∀ s ∈ ss, s.litCost ≤ B) →
        ss.foldl (fun acc s => acc + s.litCost) init ≤ init + ss.length * B := by
      intro ss; induction ss with
      | nil => intro _ _ _; simp
      | cons s rest ih =>
          intro B init hall
          simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
          have h1 := hall s List.mem_cons_self
          have h2 := ih B (init + s.litCost) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          omega
    have hp1_c : ∀ s ∈ p1, s.litCost ≤ 4 := by
      intro s hs
      obtain ⟨i, _, hi_s⟩ := List.mem_flatMap.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_s
      rcases hi_s with rfl | rfl | rfl <;> simp [LDStep.litCost]
    have hp2_c : ∀ s ∈ p2, s.litCost ≤ n + 1 := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hrest
      · simp [LDStep.litCost]
      · obtain ⟨k, hk_r, rfl⟩ := List.mem_map.mp hrest
        have hk := List.mem_range.mp hk_r
        simp only [LDStep.litCost, eqLDGoalRem, List.length_append, List.length_map,
          List.length_range', List.length_range]; omega
    have hp3_c : ∀ s ∈ p3, s.litCost ≤ n + 1 := by
      intro s hs
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
      simp only [LDStep.litCost, List.length_map, List.length_range']; omega
    have h1 := hfold_bound p1 4 0 hp1_c
    have h2 := hfold_bound p2 (n + 1) (p1.foldl (fun acc s => acc + s.litCost) 0) hp2_c
    have h3 := hfold_bound p3 (n + 1) ((p1 ++ p2).foldl (fun acc s => acc + s.litCost) 0) hp3_c
    dsimp only [π, LDQResProof.litSize, allSteps]
    rw [List.foldl_append, List.foldl_append]
    rw [List.foldl_append] at h3
    rw [hp1_len] at h1; rw [hp2_len] at h2; rw [hp3_len] at h3
    have hsq : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two (n + 1)
    have hlin : n * (n + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (Nat.le_succ n)
    omega
  exact ⟨π, hall_len, hlit⟩

/-! ### Depth-2 Polynomial `AC⁰-Frege + ∀-red` Refutation of `equalityQBF n` -/

private structure EqAC0Trace (B : Nat) (Φ : PCNF) where
  steps : List (QPKTStep Φ)
  valid : qpktStepsValid Φ [] steps = true
  depth_le : ∀ s ∈ steps, s.sequent.depth ≤ 2
  no_th : ∀ s ∈ steps, pktSeqHasNoTh s.sequent = true
  size_le : ∀ s ∈ steps, s.sequent.size ≤ B

private def EqAC0Trace.empty (B : Nat) (Φ : PCNF) : EqAC0Trace B Φ where
  steps := []
  valid := rfl
  depth_le := fun _ h => by cases h
  no_th := fun _ h => by cases h
  size_le := fun _ h => by cases h

private def EqAC0Trace.lines {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ) :
    List (PKTSequent (pcnfVarBound Φ)) :=
  qpktRun [] t.steps

private theorem EqAC0Trace.lines_length {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ) :
    t.lines.length = t.steps.length := by
  rw [EqAC0Trace.lines, qpktRun_nil_eq_map, List.length_map]

private def EqAC0Trace.push {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ) (s : QPKTStep Φ)
    (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ 2)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) : EqAC0Trace B Φ where
  steps := t.steps ++ [s]
  valid := by
    rw [qpktStepsValid_append, t.valid]
    simp only [qpktStepsValid, Bool.true_and, Bool.and_true]; exact hv
  depth_le := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact t.depth_le x h1
    · rw [List.mem_singleton.mp h2]; exact hd
  no_th := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact t.no_th x h1
    · rw [List.mem_singleton.mp h2]; exact hnt
  size_le := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact t.size_le x h1
    · rw [List.mem_singleton.mp h2]; exact hsz

private theorem EqAC0Trace.push_lines {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ) (s : QPKTStep Φ)
    (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ 2)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) :
    (t.push s hv hd hnt hsz).lines = t.lines ++ [s.sequent] := by
  simp only [EqAC0Trace.push, EqAC0Trace.lines, qpktRun_append, qpktRun]

private theorem EqAC0Trace.push_len {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ) (s : QPKTStep Φ)
    (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ 2)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) :
    (t.push s hv hd hnt hsz).steps.length = t.steps.length + 1 := by
  simp only [EqAC0Trace.push, List.length_append, List.length_singleton]

private theorem EqAC0Trace.push_getElem?_old {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ)
    (s : QPKTStep Φ) (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ 2)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) {k : Nat}
    (hk : k < t.steps.length) :
    (t.push s hv hd hnt hsz).lines[k]? = t.lines[k]? := by
  rw [t.push_lines s hv hd hnt hsz, List.getElem?_append_left (t.lines_length.symm ▸ hk)]

private theorem EqAC0Trace.push_getElem?_new {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ)
    (s : QPKTStep Φ) (hv : s.isValid Φ t.lines = true) (hd : s.sequent.depth ≤ 2)
    (hnt : pktSeqHasNoTh s.sequent = true) (hsz : s.sequent.size ≤ B) :
    (t.push s hv hd hnt hsz).lines[t.steps.length]? = some s.sequent := by
  rw [t.push_lines s hv hd hnt hsz, ← t.lines_length,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

private def EqAC0Trace.append {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ)
    (ss : List (QPKTStep Φ))
    (hv : qpktStepsValid Φ t.lines ss = true)
    (hd : ∀ s ∈ ss, s.sequent.depth ≤ 2)
    (hnt : ∀ s ∈ ss, pktSeqHasNoTh s.sequent = true)
    (hsz : ∀ s ∈ ss, s.sequent.size ≤ B) : EqAC0Trace B Φ where
  steps := t.steps ++ ss
  valid := by
    rw [qpktStepsValid_append, t.valid, Bool.true_and]
    exact hv
  depth_le := fun x hx => (List.mem_append.mp hx).elim (t.depth_le x) (hd x)
  no_th := fun x hx => (List.mem_append.mp hx).elim (t.no_th x) (hnt x)
  size_le := fun x hx => (List.mem_append.mp hx).elim (t.size_le x) (hsz x)

private theorem EqAC0Trace.append_lines {B : Nat} {Φ : PCNF} (t : EqAC0Trace B Φ)
    (ss : List (QPKTStep Φ)) (hv hd hnt hsz) :
    (t.append ss hv hd hnt hsz).lines = t.lines ++ ss.map QPKTStep.sequent := by
  dsimp only [EqAC0Trace.append, EqAC0Trace.lines]
  rw [qpktRun_append, qpktRun_eq_append_map]

private theorem eq_var_lt_bound (n : Nat) {v : Nat} (hv : v < 3 * n) :
    v < pcnfVarBound (equalityQBF n) :=
  lt_pcnfVarBound_of_mem_prefixVars (by rw [equalityQBF, eqPrefix_vars_shf]; exact List.mem_range.mpr hv)

private def eqFin (n v : Nat) (hv : v < 3 * n) : Fin (pcnfVarBound (equalityQBF n)) :=
  ⟨v, eq_var_lt_bound n hv⟩

private def eqFX (n i : Nat) (hi : i < n) : PKTFormula (pcnfVarBound (equalityQBF n)) :=
  .var (eqFin n i (by omega))

private def eqFU (n i : Nat) (hi : i < n) : PKTFormula (pcnfVarBound (equalityQBF n)) :=
  .var (eqFin n (n + i) (by omega))

private def eqFT (n i : Nat) (hi : i < n) : PKTFormula (pcnfVarBound (equalityQBF n)) :=
  .var (eqFin n (2 * n + i) (by omega))

private def eqMismatch (n i : Nat) (hi : i < n) : PKTFormula (pcnfVarBound (equalityQBF n)) :=
  .andList [.orList [eqFX n i hi, eqFU n i hi], .orList [.neg (eqFX n i hi), .neg (eqFU n i hi)]]

private def eqMismatchSubst (n i : Nat) (hi : i < n) (b : Bool) :
    PKTFormula (pcnfVarBound (equalityQBF n)) :=
  .andList [.orList [eqFX n i hi, .const b], .orList [.neg (eqFX n i hi), .neg (.const b)]]

private def eqMismatchList (n : Nat) : (m : Nat) → m ≤ n → List (PKTFormula (pcnfVarBound (equalityQBF n)))
  | 0, _ => []
  | k + 1, hk => eqMismatch n k (by omega) :: eqMismatchList n k (by omega)

private theorem eqMismatch_props {n i : Nat} (hi : i < n) :
    (eqMismatch n i hi).depth = 2 ∧ (eqMismatch n i hi).size = 9 ∧
    (eqMismatch n i hi).hasNoThreshold = true := by
  refine ⟨rfl, rfl, rfl⟩

private theorem eqMismatchSubst_props {n i : Nat} (hi : i < n) (b : Bool) :
    (eqMismatchSubst n i hi b).depth = 2 ∧ (eqMismatchSubst n i hi b).size = 9 ∧
    (eqMismatchSubst n i hi b).hasNoThreshold = true := by
  refine ⟨rfl, rfl, rfl⟩

private theorem eqMismatch_mem_list {n i : Nat} (hi : i < n) :
    ∀ (m : Nat) (hm : m ≤ n), i < m → eqMismatch n i hi ∈ eqMismatchList n m hm
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k + 1, hk, hik => by
      dsimp only [eqMismatchList]
      by_cases heq : i = k
      · subst heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (eqMismatch_mem_list hi k (by omega) (by omega))

private theorem eqMismatchList_props (n : Nat) : ∀ (m : Nat) (hm : m ≤ n),
    PKTFormula.depth.maxDepth (eqMismatchList n m hm) ≤ 2 ∧
    PKTFormula.size.sumSize (eqMismatchList n m hm) = 9 * m ∧
    (eqMismatchList n m hm).all PKTFormula.hasNoThreshold = true
  | 0, _ => ⟨Nat.zero_le 2, rfl, rfl⟩
  | k + 1, hk => by
      obtain ⟨hd, hsz, hnt⟩ := eqMismatchList_props n k (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [eqMismatchList, PKTFormula.depth.maxDepth, (eqMismatch_props (n := n) (i := k) (by omega)).1]
        omega
      · simp only [eqMismatchList, PKTFormula.size.sumSize, (eqMismatch_props (n := n) (i := k) (by omega)).2.1, hsz]
        omega
      · simp only [eqMismatchList, List.all_cons, (eqMismatch_props (n := n) (i := k) (by omega)).2.2, hnt,
          Bool.and_self]

private theorem pktOccursIn_eqMismatch {n i : Nat} (hi : i < n) (v : Fin (pcnfVarBound (equalityQBF n))) :
    pktOccursIn v (eqMismatch n i hi) = true → v.val = i ∨ v.val = n + i := by
  intro h
  dsimp only [eqMismatch, eqFX, eqFU, pktOccursIn, pktOccursIn.anyOccurs] at h
  simp only [Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h1 | h2) | (h3 | h4)
  · left; exact congrArg Fin.val h1
  · right; exact congrArg Fin.val h2
  · left; exact congrArg Fin.val h3
  · right; exact congrArg Fin.val h4

private theorem pktSubstVar_eqMismatch_self {n k : Nat} (hk : k < n) (b : Bool) :
    pktSubstVar (eqFin n (n + k) (by omega)) b (eqMismatch n k hk) = eqMismatchSubst n k hk b := by
  have hne : eqFin n k (by omega) ≠ eqFin n (n + k) (by omega) := by
    intro h; have := congrArg Fin.val h; dsimp [eqFin] at this; omega
  simp only [eqMismatch, eqMismatchSubst, eqFX, eqFU, pktSubstVar, pktSubstVar.mapSubst,
    hne, ↓reduceIte]

private theorem pktSubstVar_eqMismatch_ne {n i k : Nat} (hi : i < n) (hk : k < n) (hne_ik : i ≠ k) (b : Bool) :
    pktSubstVar (eqFin n (n + k) (by omega)) b (eqMismatch n i hi) = eqMismatch n i hi := by
  have hne1 : eqFin n i (by omega) ≠ eqFin n (n + k) (by omega) := by
    intro h; have := congrArg Fin.val h; dsimp [eqFin] at this; omega
  have hne2 : eqFin n (n + i) (by omega) ≠ eqFin n (n + k) (by omega) := by
    intro h; have := congrArg Fin.val h; dsimp [eqFin] at this; omega
  simp only [eqMismatch, eqFX, eqFU, pktSubstVar, pktSubstVar.mapSubst, hne1, hne2, ↓reduceIte]

private theorem pktSubstVar_eqMismatchList {n : Nat} (k : Nat) (hk : k < n) (b : Bool) :
    ∀ (m : Nat) (hm : m ≤ k),
      (eqMismatchList n m (by omega)).map (pktSubstVar (eqFin n (n + k) (by omega)) b) =
        eqMismatchList n m (by omega)
  | 0, _ => rfl
  | j + 1, hj => by
      simp only [eqMismatchList, List.map_cons,
        pktSubstVar_eqMismatch_ne (n := n) (i := j) (k := k) (by omega) hk (by omega) b,
        pktSubstVar_eqMismatchList k hk b j (by omega)]

private theorem pktSeqOccursIn_eqMismatchList {n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (v : Fin (pcnfVarBound (equalityQBF n))),
      pktSeqOccursIn v ⟨[], eqMismatchList n m hm⟩ = true → v.val < n + m
  | 0, _, _, h => by cases h
  | k + 1, hk, v, h => by
      simp only [pktSeqOccursIn, List.any_nil, Bool.false_or, eqMismatchList, List.any_cons,
        Bool.or_eq_true] at h
      rcases h with hhead | htail
      · rcases pktOccursIn_eqMismatch (by omega) v hhead with hv | hv <;> omega
      · have := pktSeqOccursIn_eqMismatchList k (by omega) v (by
          simp only [pktSeqOccursIn, List.any_nil, Bool.false_or]; exact htail)
        omega

/-- Helper: derive `⟨[eqFT n i hi], eqMismatchList n n (Nat.le_refl n)⟩` in `26` steps. -/
private theorem eqAC0_derive_pair {n i B : Nat} (hi : i < n) (hB : 9 * n + 25 ≤ B)
    (t : EqAC0Trace B (equalityQBF n)) :
    ∃ (t' : EqAC0Trace B (equalityQBF n)) (idx : Nat),
      t'.steps.length = t.steps.length + 26 ∧
      (∀ k < t.steps.length, t'.lines[k]? = t.lines[k]?) ∧
      idx < t'.steps.length ∧
      t'.lines[idx]? = some ⟨[eqFT n i hi], eqMismatchList n n (Nat.le_refl n)⟩ := by
  let X := eqFX n i hi
  let U := eqFU n i hi
  let T := eqFT n i hi
  let D1 := PKTFormula.orList [X, U]
  let D2 := PKTFormula.orList [.neg X, .neg U]
  let cl0 : PKTFormula (pcnfVarBound (equalityQBF n)) := .orList [X, U, .neg T]
  let cl1 : PKTFormula (pcnfVarBound (equalityQBF n)) := .orList [.neg X, .neg U, .neg T]
  let c0 : PigeonholeTreeResolution.Clause (pcnfVarBound (equalityQBF n)) :=
    [⟨eqFin n i (by omega), true⟩, ⟨eqFin n (n + i) (by omega), true⟩,
     ⟨eqFin n (2 * n + i) (by omega), false⟩]
  let c1 : PigeonholeTreeResolution.Clause (pcnfVarBound (equalityQBF n)) :=
    [⟨eqFin n i (by omega), false⟩, ⟨eqFin n (n + i) (by omega), false⟩,
     ⟨eqFin n (2 * n + i) (by omega), false⟩]
  have hc0_in : c0 ∈ pcnfToCNF (equalityQBF n) := by
    have hq : [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩] ∈ (equalityQBF n).matrix :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩)
    simpa only [c0, eqFin, qClauseToClause, eq_var_lt_bound n (show i < 3 * n by omega),
      eq_var_lt_bound n (show n + i < 3 * n by omega),
      eq_var_lt_bound n (show 2 * n + i < 3 * n by omega), ↓reduceDIte] using
      mem_pcnfToCNF_of_mem hq
  have hc1_in : c1 ∈ pcnfToCNF (equalityQBF n) := by
    have hq : [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩] ∈ (equalityQBF n).matrix :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    simpa only [c1, eqFin, qClauseToClause, eq_var_lt_bound n (show i < 3 * n by omega),
      eq_var_lt_bound n (show n + i < 3 * n by omega),
      eq_var_lt_bound n (show 2 * n + i < 3 * n by omega), ↓reduceDIte] using
      mem_pcnfToCNF_of_mem hq
  let L := t.steps.length
  let ΔAll := eqMismatchList n n (Nat.le_refl n)
  let ss : List (QPKTStep (equalityQBF n)) :=
    [ .prop (.hyp c0),
      .prop (.ax X),
      .prop (.orR (L + 1) 0 [X, U] [X] []),
      .prop (.struct (L + 2) [X, T] [D1]),
      .prop (.ax U),
      .prop (.orR (L + 4) 1 [X, U] [U] []),
      .prop (.struct (L + 5) [U, T] [D1]),
      .prop (.ax T),
      .prop (.negL (L + 7) T [T] []),
      .prop (.struct (L + 8) [.neg T, T] [D1]),
      .prop (.orL [L + 3, L + 6, L + 9] [X, U, .neg T] [T] [D1]),
      .prop (.struct L [T] [cl0, D1]),
      .prop (.cut (L + 11) (L + 10) cl0 [T] [D1]),
      .prop (.hyp c1),
      .prop (.ax (.neg X)),
      .prop (.orR (L + 14) 0 [.neg X, .neg U] [.neg X] []),
      .prop (.struct (L + 15) [.neg X, T] [D2]),
      .prop (.ax (.neg U)),
      .prop (.orR (L + 17) 1 [.neg X, .neg U] [.neg U] []),
      .prop (.struct (L + 18) [.neg U, T] [D2]),
      .prop (.struct (L + 8) [.neg T, T] [D2]),
      .prop (.orL [L + 16, L + 19, L + 20] [.neg X, .neg U, .neg T] [T] [D2]),
      .prop (.struct (L + 13) [T] [cl1, D2]),
      .prop (.cut (L + 22) (L + 21) cl1 [T] [D2]),
      .prop (.andR [L + 12, L + 23] [D1, D2] [T] []),
      .prop (.struct (L + 24) [T] ΔAll) ]
  have hget : ∀ (tl : List (PKTSequent (pcnfVarBound (equalityQBF n)))) (j : Nat),
      (let ls := t.lines ++ tl; ls[L + j]?) = tl[j]? := fun tl j => by
    dsimp only [L]
    rw [← t.lines_length, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have hget0 : ∀ (tl : List (PKTSequent (pcnfVarBound (equalityQBF n)))),
      (let ls := t.lines ++ tl; ls[L]?) = tl[0]? := fun tl => by
    simpa only [Nat.add_zero] using hget tl 0
  have hv : qpktStepsValid (equalityQBF n) t.lines ss = true := by
    dsimp only [ss, qpktStepsValid, QPKTStep.isValid, PKTStep.isValid, QPKTStep.sequent,
      PKTStep.sequent]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Bool.and_eq_true,
      decide_eq_true hc0_in, decide_eq_true hc1_in, hget, hget0, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.length_cons, List.length_nil, List.zip_cons_cons,
      List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
      List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      cl0, cl1, D1, D2, clauseToPKT, c0, c1, litToPKT, X, U, T, eqFX, eqFU, eqFT,
      ↓reduceIte, Bool.false_eq_true, decide_true, true_and, and_true,
      listSubsetBool_eq_true_iff]
    repeat' constructor
    all_goals first
      | rfl
      | trivial
      | (intro f hf; exact False.elim (List.not_mem_nil hf))
      | (intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢;
         rcases hf with rfl | rfl | rfl <;> simp)
      | (intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf;
         subst hf; exact eqMismatch_mem_list hi n (Nat.le_refl n) hi)
  have hΔ := eqMismatchList_props n n (Nat.le_refl n)
  have hd : ∀ s ∈ ss, s.sequent.depth ≤ 2 := by
    intro s hs; dsimp only [ss] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth,
        PKTFormula.depth, clauseToPKT, c0, c1, litToPKT, cl0, cl1, D1, D2, X, U, T,
        eqFX, eqFU, eqFT, ΔAll, List.map_cons, List.map_nil, ↓reduceIte, Bool.false_eq_true];
       have := hΔ.1; omega)
  have hnt : ∀ s ∈ ss, pktSeqHasNoTh s.sequent = true := by
    intro s hs; dsimp only [ss] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (simp only [QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons, List.all_nil,
        PKTFormula.hasNoThreshold, PKTFormula.hasNoThreshold.allNoTh, clauseToPKT, c0, c1,
        litToPKT, cl0, cl1, D1, D2, X, U, T, eqFX, eqFU, eqFT, ΔAll, hΔ.2.2,
        List.map_cons, List.map_nil, ↓reduceIte, Bool.false_eq_true, Bool.and_self,
        Bool.and_true, Bool.true_and])
  have hsz : ∀ s ∈ ss, s.sequent.size ≤ B := by
    intro s hs; dsimp only [ss] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize,
        PKTFormula.size, clauseToPKT, c0, c1, litToPKT, cl0, cl1, D1, D2, X, U, T,
        eqFX, eqFU, eqFT, ΔAll, hΔ.2.1, List.map_cons, List.map_nil, ↓reduceIte,
        Bool.false_eq_true]; omega)
  let t' := t.append ss hv hd hnt hsz
  refine ⟨t', L + 25, by simp [t', EqAC0Trace.append, ss, L], fun k hk => ?_,
    by simp [t', EqAC0Trace.append, ss, L], ?_⟩
  · rw [t.append_lines ss hv hd hnt hsz, List.getElem?_append_left (t.lines_length.symm ▸ hk)]
  · rw [t.append_lines ss hv hd hnt hsz, hget]; rfl

/-- Helper: peel universal variable `u_k` (`k < n`) from `⟨[], eqMismatchList n (k + 1) _⟩` to
`⟨[], eqMismatchList n k _⟩` in `20` depth-`≤ 2` threshold-free steps. -/
private theorem eqAC0_peel_step {n k B : Nat} (hk : k < n) (hB : 9 * n + 25 ≤ B)
    (t : EqAC0Trace B (equalityQBF n)) (srcIdx : Nat) (hsrc : srcIdx < t.steps.length)
    (hget : t.lines[srcIdx]? = some ⟨[], eqMismatchList n (k + 1) (by omega)⟩) :
    ∃ (t' : EqAC0Trace B (equalityQBF n)) (outIdx : Nat),
      t'.steps.length = t.steps.length + 20 ∧
      outIdx = t.steps.length + 19 ∧
      t'.lines[outIdx]? = some ⟨[], eqMismatchList n k (by omega)⟩ := by
  let X := eqFX n k hk
  let uFin := eqFin n (n + k) (by omega)
  let Δ := eqMismatchList n k (by omega)
  let M0 := eqMismatchSubst n k hk false
  let M1 := eqMismatchSubst n k hk true
  let L := t.steps.length
  obtain ⟨_, _, hqU, _, _⟩ := sigma3_var_props (eqSplit n)
  have hu_univ : quantOf (equalityQBF n).qprefix uFin.val = some .univ :=
    (hqU (n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1
  have hlev_ok : (List.finRange (pcnfVarBound (equalityQBF n))).all (fun v =>
      !pktSeqOccursIn v ⟨[], eqMismatchList n (k + 1) (by omega)⟩ ||
        decide (levelOf (equalityQBF n).qprefix v.val ≤
          levelOf (equalityQBF n).qprefix uFin.val)) = true := by
    refine List.all_eq_true.mpr fun v _ => ?_
    cases hocc : pktSeqOccursIn v ⟨[], eqMismatchList n (k + 1) (by omega)⟩ with
    | false => rfl
    | true =>
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
        have hv_lt : v.val < n + (k + 1) :=
          pktSeqOccursIn_eqMismatchList (k + 1) (by omega) v hocc
        have hl1 : levelOf (equalityQBF n).qprefix v.val = v.val :=
          levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by omega)
        have hl2 : levelOf (equalityQBF n).qprefix uFin.val = n + k :=
          levelOf_of_prefixVars_range_shf (eqPrefix_vars_shf n) (by dsimp [uFin, eqFin]; omega)
        dsimp only [uFin, eqFin] at hl2 ⊢
        omega
  have hsubst_seq : ∀ b : Bool,
      pktSeqSubstVar uFin b ⟨[], eqMismatchList n (k + 1) (by omega)⟩ =
        ⟨[], eqMismatchSubst n k hk b :: Δ⟩ := by
    intro b
    simp only [pktSeqSubstVar, uFin, List.map_nil, eqMismatchList, List.map_cons,
      pktSubstVar_eqMismatch_self hk b, pktSubstVar_eqMismatchList k hk b k (Nat.le_refl k), Δ]
  have hΔ := eqMismatchList_props n k (by omega)
  have hM0 := eqMismatchSubst_props hk false
  have hM1 := eqMismatchSubst_props hk true
  let ss : List (QPKTStep (equalityQBF n)) :=
    [ .univRed uFin false srcIdx ⟨[], M0 :: Δ⟩,
      .prop (.ax X),
      .prop .constFalseL,
      .prop (.struct (L + 2) [.const false] [X]),
      .prop (.orL [L + 1, L + 3] [X, .const false] [] [X]),
      .prop (.andL (L + 4) 0 [.orList [X, .const false], .orList [.neg X, .neg (.const false)]] [] [X]),
      .prop (.struct (L + 5) [M0] (X :: Δ)),
      .prop (.struct L [] (M0 :: X :: Δ)),
      .prop (.cut (L + 7) (L + 6) M0 [] (X :: Δ)),
      .univRed uFin true srcIdx ⟨[], M1 :: Δ⟩,
      .prop (.negL (L + 1) X [X] []),
      .prop .constTrueR,
      .prop (.negL (L + 11) (.const true) [] []),
      .prop (.struct (L + 12) [.neg (.const true), X] []),
      .prop (.orL [L + 10, L + 13] [.neg X, .neg (.const true)] [X] []),
      .prop (.andL (L + 14) 1 [.orList [X, .const true], .orList [.neg X, .neg (.const true)]] [X] []),
      .prop (.struct (L + 15) [M1, X] Δ),
      .prop (.struct (L + 9) [X] (M1 :: Δ)),
      .prop (.cut (L + 17) (L + 16) M1 [X] Δ),
      .prop (.cut (L + 8) (L + 18) X [] Δ) ]
  have hget_off : ∀ (tl : List (PKTSequent (pcnfVarBound (equalityQBF n)))) (j : Nat),
      (let ls := t.lines ++ tl; ls[L + j]?) = tl[j]? := fun tl j => by
    dsimp only [L]
    rw [← t.lines_length, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have hget0 : ∀ (tl : List (PKTSequent (pcnfVarBound (equalityQBF n)))),
      (let ls := t.lines ++ tl; ls[L]?) = tl[0]? := fun tl => by
    simpa only [Nat.add_zero] using hget_off tl 0
  have hget_src : ∀ (tl : List (PKTSequent (pcnfVarBound (equalityQBF n)))),
      (let ls := t.lines ++ tl; ls[srcIdx]?) =
        some ⟨[], eqMismatchList n (k + 1) (by omega)⟩ := fun tl => by
    dsimp only
    rw [List.getElem?_append_left (t.lines_length.symm ▸ hsrc), hget]
  have hv : qpktStepsValid (equalityQBF n) t.lines ss = true := by
    dsimp only [ss, qpktStepsValid, QPKTStep.isValid, PKTStep.isValid, QPKTStep.sequent,
      PKTStep.sequent]
    simp only [List.append_assoc, List.cons_append, List.nil_append, Bool.and_eq_true,
      hget_off, hget0, hget_src, hget, hu_univ, hlev_ok, hsubst_seq, beq_self_eq_true,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.length_cons, List.length_nil,
      List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true,
      Bool.true_and, List.getD_cons_zero, List.getD_cons_succ,
      M0, M1, eqMismatchSubst, decide_true, true_and, and_true,
      listSubsetBool_eq_true_iff]
    repeat' constructor
    all_goals first
      | rfl
      | trivial
      | (intro f hf; exact False.elim (List.not_mem_nil hf))
      | (intro f hf; exact hf)
      | (intro f hf; rcases List.mem_cons.mp hf with rfl | hr
         · exact List.mem_cons_self
         · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      | (intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; tauto)
  have hd : ∀ s ∈ ss, s.sequent.depth ≤ 2 := by
    intro s hs; dsimp only [ss] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth,
        PKTFormula.depth, M0, M1, Δ, hM0.1, hM1.1, X, eqFX]; have := hΔ.1; omega)
  have hnt : ∀ s ∈ ss, pktSeqHasNoTh s.sequent = true := by
    intro s hs; dsimp only [ss] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (simp only [QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons, List.all_nil,
        M0, M1, Δ, hM0.2.2, hM1.2.2, hΔ.2.2, X, eqFX, PKTFormula.hasNoThreshold,
        PKTFormula.hasNoThreshold.allNoTh, Bool.and_self, Bool.and_true, Bool.true_and])
  have hsz : ∀ s ∈ ss, s.sequent.size ≤ B := by
    intro s hs; dsimp only [ss] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize,
        PKTFormula.size, M0, M1, Δ, hM0.2.1, hM1.2.1, hΔ.2.1, X, eqFX]; omega)
  let t' := t.append ss hv hd hnt hsz
  refine ⟨t', L + 19, by simp [t', EqAC0Trace.append, ss, L], rfl, ?_⟩
  rw [t.append_lines ss hv hd hnt hsz, hget_off]; rfl

/-- **Explicit Depth-`2`, `O(n)`-Step, `O((n + 1) ^ 2)` Symbol-Size `AC⁰-Frege + ∀-red` Refutation
of `equalityQBF n`:**
Derives `⇒ M_0, ..., M_{n-1}` where `M_i := (x_i ∨ u_i) ∧ (¬x_i ∨ ¬u_i)` (depth `2`, threshold-free)
from the matrix clauses, eliminating all `t_i`, then peels `u_{n-1}` down to `u_0` via two `∀-red`
steps and one cut on `x_k` per coordinate. -/
theorem qAC0Frege_equalityQBF_poly_refutation (n : Nat) :
    ∃ π : QAC0FregeProof 2 (equalityQBF n),
      π.steps.length ≤ 46 * n + 4 ∧ π.symbolSize ≤ 1200 * (n + 1) ^ 2 := by
  let B := 10 * n + 25
  let ΔAll := eqMismatchList n n (Nat.le_refl n)
  let cG : PigeonholeTreeResolution.Clause (pcnfVarBound (equalityQBF n)) :=
    qClauseToClause (pcnfVarBound (equalityQBF n)) ((List.range n).map fun i => ⟨2 * n + i, true⟩)
  have hcG_in : cG ∈ pcnfToCNF (equalityQBF n) :=
    mem_pcnfToCNF_of_mem (List.mem_append_right _ List.mem_cons_self)
  have hcG_fs : cG.map litToPKT = (List.range n).attach.map fun p =>
      eqFT n p.val (List.mem_range.mp p.property) := by
    have haux : ∀ (ls : List Nat) (hls : ∀ i ∈ ls, i < n),
        (qClauseToClause (pcnfVarBound (equalityQBF n)) (ls.map fun i => ⟨2 * n + i, true⟩)).map litToPKT =
          ls.attach.map fun p => eqFT n p.val (hls p.val p.property) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons a as ih =>
          intro hls
          have ha : a < n := hls a List.mem_cons_self
          have hlt : 2 * n + a < pcnfVarBound (equalityQBF n) := eq_var_lt_bound n (by omega)
          simp only [List.map_cons, qClauseToClause, hlt, ↓reduceDIte, litToPKT, List.attach_cons,
            List.map_map, Function.comp_def, ↓reduceIte, eqFT, eqFin]
          exact congrArg _ (ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)))
    exact haux (List.range n) (fun _ h => List.mem_range.mp h)
  -- Collect all n pair derivations `T_i ⇒ ΔAll`.
  have hbuild_pairs : ∀ (m : Nat) (hm : m ≤ n),
      ∃ (t : EqAC0Trace B (equalityQBF n)) (idxs : List Nat),
        t.steps.length = 26 * m ∧
        idxs.length = m ∧
        ∀ p ∈ idxs.zip ((List.range m).attach.map fun q =>
            eqFT n q.val (by have := List.mem_range.mp q.property; omega)),
          t.lines[p.1]? = some ⟨[p.2], ΔAll⟩ := by
    intro m; induction m with
    | zero => intro _; exact ⟨EqAC0Trace.empty B (equalityQBF n), [], rfl, rfl, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk
        obtain ⟨tPrev, idxsPrev, hlenP, hilenP, hzipP⟩ := ih (by omega)
        obtain ⟨tNext, idxK, hlenN, holdN, _, hgetK⟩ :=
          eqAC0_derive_pair (n := n) (i := k) (B := B) (by omega) (by dsimp [B]; omega) tPrev
        refine ⟨tNext, idxsPrev ++ [idxK], by omega, by simp [hilenP], fun p hp => ?_⟩
        have hrange : ((List.range (k + 1)).attach.map fun q =>
            eqFT n q.val (by have := List.mem_range.mp q.property; omega)) =
            ((List.range k).attach.map fun q =>
              eqFT n q.val (by have := List.mem_range.mp q.property; omega)) ++
            [eqFT n k (by omega)] := by
          have hgen : ∀ (l₁ l₂ : List Nat) (h1 : ∀ a ∈ l₁, a < n) (h2 : ∀ a ∈ l₂, a < n),
              ((l₁ ++ l₂).attach.map fun q => eqFT n q.val
                ((List.mem_append.mp q.property).elim (h1 _) (h2 _))) =
              (l₁.attach.map fun q => eqFT n q.val (h1 q.val q.property)) ++
              (l₂.attach.map fun q => eqFT n q.val (h2 q.val q.property)) := by
            intro l₁; induction l₁ with
            | nil => intro l₂ _ _; simp
            | cons a as iha =>
                intro l₂ h1 h2
                simp only [List.cons_append, List.attach_cons, List.map_cons, List.map_map,
                  Function.comp_def]
                exact congrArg _ (iha l₂ (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2)
          have h := hgen (List.range k) [k] (fun a ha => by have := List.mem_range.mp ha; omega)
            (fun a ha => by rw [List.mem_singleton.mp ha]; omega)
          have heq_r : ∀ (l₁ l₂ : List Nat) (heq : l₁ = l₂) (h1 : ∀ a ∈ l₁, a < n) (h2 : ∀ a ∈ l₂, a < n),
              (l₁.attach.map fun q => eqFT n q.val (h1 q.val q.property)) =
              (l₂.attach.map fun q => eqFT n q.val (h2 q.val q.property)) := by
            intro l₁ l₂ heq; subst heq; intro _ _; rfl
          rw [heq_r (List.range (k + 1)) (List.range k ++ [k]) List.range_succ
            (fun a ha => by have := List.mem_range.mp ha; omega)
            (fun a ha => (List.mem_append.mp ha).elim
              (fun h1 => by have := List.mem_range.mp h1; omega)
              (fun h2 => by rw [List.mem_singleton.mp h2]; omega)), h]; rfl
        rw [hrange] at hp
        have hzip_app : (idxsPrev ++ [idxK]).zip
            (((List.range k).attach.map fun q =>
                eqFT n q.val (by have := List.mem_range.mp q.property; omega)) ++ [eqFT n k (by omega)]) =
            idxsPrev.zip ((List.range k).attach.map fun q =>
                eqFT n q.val (by have := List.mem_range.mp q.property; omega)) ++ [(idxK, eqFT n k (by omega))] := by
          refine List.zip_append (by simp [hilenP])
        rw [hzip_app] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · have hp_old := hzipP p h1
          have hp_lt : p.1 < tPrev.steps.length := by
            have := (List.getElem?_eq_some_iff.mp hp_old).1
            rwa [tPrev.lines_length] at this
          rw [holdN p.1 hp_lt, hp_old]
        · obtain rfl := List.mem_singleton.mp h2; exact hgetK
  obtain ⟨tP, idxsP, htP_len, hidxsP_len, hzipP⟩ := hbuild_pairs n (Nat.le_refl n)
  let fsG := cG.map litToPKT
  have hfsG_len : fsG.length = n := by dsimp only [fsG]; rw [hcG_fs]; simp
  have hfsG_d : PKTFormula.depth.maxDepth (cG.map litToPKT) = 0 := by
    rw [hcG_fs]
    have haux : ∀ (ls : List (PKTFormula (pcnfVarBound (equalityQBF n)))),
        (∀ f ∈ ls, f.depth = 0) → PKTFormula.depth.maxDepth ls = 0 := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons a as ih =>
          intro h; simp [PKTFormula.depth.maxDepth, h a List.mem_cons_self,
            ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    refine haux _ fun f hf => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hfsG_sz : PKTFormula.size.sumSize (cG.map litToPKT) = n := by
    rw [hcG_fs]
    have haux : ∀ (ls : List (PKTFormula (pcnfVarBound (equalityQBF n)))),
        (∀ f ∈ ls, f.size = 1) → PKTFormula.size.sumSize ls = ls.length := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons a as ih =>
          intro h; simp [PKTFormula.size.sumSize, h a List.mem_cons_self,
            ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; omega
    refine (haux _ fun f hf => ?_).trans (by simp)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hfsG_nt : (cG.map litToPKT).all PKTFormula.hasNoThreshold = true := by
    rw [hcG_fs]
    refine List.all_eq_true.mpr fun f hf => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hΔAll_d := (eqMismatchList_props n n (Nat.le_refl n)).1
  have hΔAll_sz := (eqMismatchList_props n n (Nat.le_refl n)).2.1
  have hΔAll_nt := (eqMismatchList_props n n (Nat.le_refl n)).2.2
  have hAllNoTh : PKTFormula.hasNoThreshold.allNoTh (cG.map litToPKT) = true := by
    have haux : ∀ (ls : List (PKTFormula (pcnfVarBound (equalityQBF n)))),
        PKTFormula.hasNoThreshold.allNoTh ls = ls.all PKTFormula.hasNoThreshold := by
      intro ls; induction ls with
      | nil => rfl
      | cons a as ih => simp [PKTFormula.hasNoThreshold.allNoTh, ih]
    rw [haux, hfsG_nt]
  -- Push hyp cG, orL, struct, cut → ⟨[], ΔAll⟩ (4 steps!)
  let tG0 := tP.push (.prop (.hyp cG))
    (by dsimp only [QPKTStep.isValid, PKTStep.isValid]; exact decide_eq_true hcG_in)
    (by simp only [QPKTStep.sequent, PKTStep.sequent, clauseToPKT, PKTSequent.depth,
      PKTFormula.depth.maxDepth, PKTFormula.depth, hfsG_d]; omega)
    (by simp only [QPKTStep.sequent, PKTStep.sequent, clauseToPKT, pktSeqHasNoTh, List.all_nil,
      List.all_cons, PKTFormula.hasNoThreshold, hAllNoTh, Bool.and_self])
    (by simp only [QPKTStep.sequent, PKTStep.sequent, clauseToPKT, PKTSequent.size,
      PKTFormula.size.sumSize, PKTFormula.size, hfsG_sz]; omega)
  let tG1 := tG0.push (.prop (.orL idxsP fsG [] ΔAll)) (by
    dsimp only [QPKTStep.isValid, PKTStep.isValid, tG0]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨by omega, fun p hp => ?_⟩
    dsimp only [fsG] at hp; rw [hcG_fs] at hp
    have hp_old := hzipP p hp
    have hp_lt : p.1 < tP.steps.length := by
      have := (List.getElem?_eq_some_iff.mp hp_old).1; rwa [tP.lines_length] at this
    rw [tP.push_getElem?_old _ _ _ _ _ hp_lt, hp_old])
    (by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth,
      PKTFormula.depth, fsG, ΔAll, hfsG_d]; have := hΔAll_d; omega)
    (by simp only [QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_cons, List.all_nil,
      PKTFormula.hasNoThreshold, fsG, ΔAll, hAllNoTh, hΔAll_nt, Bool.and_self, Bool.and_true])
    (by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize,
      PKTFormula.size, fsG, ΔAll, hfsG_sz, hΔAll_sz]; omega)
  let tG2 := tG1.push (.prop (.struct tP.steps.length [] (.orList fsG :: ΔAll))) (by
    dsimp only [QPKTStep.isValid, PKTStep.isValid, tG1, tG0]
    rw [tG0.push_getElem?_old _ _ _ _ _ (by simp [tG0, EqAC0Trace.push_len]), tP.push_getElem?_new]
    simp only [QPKTStep.sequent, PKTStep.sequent, clauseToPKT, fsG, Bool.and_eq_true,
      listSubsetBool_eq_true_iff]
    exact ⟨fun _ h => False.elim (List.not_mem_nil h),
      fun f hf => by rw [List.mem_singleton.mp hf]; exact List.mem_cons_self⟩)
    (by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth,
      PKTFormula.depth, fsG, ΔAll, hfsG_d]; have := hΔAll_d; omega)
    (by simp only [QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil, List.all_cons,
      PKTFormula.hasNoThreshold, fsG, ΔAll, hAllNoTh, hΔAll_nt, Bool.and_self, Bool.true_and])
    (by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize,
      PKTFormula.size, fsG, ΔAll, hfsG_sz, hΔAll_sz]; omega)
  let tG3 := tG2.push (.prop (.cut (tP.steps.length + 2) (tP.steps.length + 1) (.orList fsG) [] ΔAll)) (by
    have hl0 : tG0.steps.length = tP.steps.length + 1 := tP.push_len _ _ _ _ _
    have hl1 : tG1.steps.length = tP.steps.length + 2 := by rw [tG0.push_len, hl0]
    dsimp only [QPKTStep.isValid, PKTStep.isValid, tG2]
    rw [show tP.steps.length + 2 = tG1.steps.length from hl1.symm, tG1.push_getElem?_new,
      tG1.push_getElem?_old _ _ _ _ _ (by omega), show tP.steps.length + 1 = tG0.steps.length from hl0.symm,
      tG0.push_getElem?_new]
    simp only [QPKTStep.sequent, PKTStep.sequent, decide_true, Bool.and_self])
    (by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.depth, PKTFormula.depth.maxDepth, ΔAll]
        have := hΔAll_d; omega)
    (by simp only [QPKTStep.sequent, PKTStep.sequent, pktSeqHasNoTh, List.all_nil, ΔAll, hΔAll_nt,
      Bool.and_self])
    (by simp only [QPKTStep.sequent, PKTStep.sequent, PKTSequent.size, PKTFormula.size.sumSize, ΔAll,
      hΔAll_sz]; omega)
  have htG3_len : tG3.steps.length = 26 * n + 4 := by
    dsimp only [tG3, tG2, tG1, tG0]
    rw [EqAC0Trace.push_len, EqAC0Trace.push_len, EqAC0Trace.push_len, EqAC0Trace.push_len, htP_len]
  have htG3_last : tG3.lines[26 * n + 3]? = some ⟨[], ΔAll⟩ := by
    have hl2 : tG2.steps.length = 26 * n + 3 := by
      dsimp only [tG2, tG1, tG0]
      rw [EqAC0Trace.push_len, EqAC0Trace.push_len, EqAC0Trace.push_len, htP_len]
    dsimp only [tG3]; rw [show 26 * n + 3 = tG2.steps.length from hl2.symm, tG2.push_getElem?_new]; rfl
  -- Now peel from m = n down to m = 0 (20 steps per peel!).
  have hpeel : ∀ (m : Nat) (hm : m ≤ n) (tCur : EqAC0Trace B (equalityQBF n)),
      1 ≤ tCur.steps.length →
      tCur.lines[tCur.steps.length - 1]? = some ⟨[], eqMismatchList n m hm⟩ →
      ∃ (tFin : EqAC0Trace B (equalityQBF n)),
        tFin.steps.length = tCur.steps.length + 20 * m ∧
        tFin.lines[tFin.steps.length - 1]? = some ⟨[], []⟩ := by
    intro m; induction m with
    | zero =>
        intro _ tCur _ hlast
        exact ⟨tCur, by omega, hlast⟩
    | succ k ih =>
        intro hk tCur hpos hlast
        obtain ⟨tNext, outIdx, hlenN, houtEq, hgetN⟩ :=
          eqAC0_peel_step (n := n) (k := k) (B := B) (by omega) (by dsimp [B]; omega)
            tCur (tCur.steps.length - 1) (by omega) hlast
        have hlastN : tNext.lines[tNext.steps.length - 1]? = some ⟨[], eqMismatchList n k (by omega)⟩ := by
          rw [show tNext.steps.length - 1 = outIdx by omega]; exact hgetN
        obtain ⟨tFin, hlenF, hlastF⟩ := ih (by omega) tNext (by omega) hlastN
        exact ⟨tFin, by omega, hlastF⟩
  obtain ⟨tFin, hlenFin, hlastFin⟩ := hpeel n (Nat.le_refl n) tG3 (by omega) (by
    rw [show tG3.steps.length - 1 = 26 * n + 3 by omega]; exact htG3_last)
  have hfin_len : tFin.steps.length = 46 * n + 4 := by omega
  have hfin_ne : tFin.steps ≠ [] := by intro h; rw [h] at hfin_len; simp at hfin_len
  have hfin_empty : (tFin.steps.getLast hfin_ne).sequent = ⟨[], []⟩ := by
    have hmap : tFin.lines = tFin.steps.map QPKTStep.sequent := by
      rw [EqAC0Trace.lines, qpktRun_nil_eq_map]
    rw [hmap, List.getElem?_map,
      List.getElem?_eq_getElem (show tFin.steps.length - 1 < tFin.steps.length by omega)] at hlastFin
    simp only [Option.map_some, Option.some.injEq] at hlastFin
    rw [List.getLast_eq_getElem hfin_ne]; exact hlastFin
  let π : QAC0FregeProof 2 (equalityQBF n) :=
    ⟨tFin.steps, tFin.valid, hfin_ne, hfin_empty, tFin.depth_le, tFin.no_th⟩
  have hsym : π.symbolSize ≤ 1200 * (n + 1) ^ 2 := by
    have hfold : ∀ (xs : List (PKTSequent (pcnfVarBound (equalityQBF n)))) (init : Nat),
        (∀ S ∈ xs, S.size ≤ B) →
        xs.foldl (fun acc S => acc + S.size) init ≤ init + xs.length * B := by
      intro xs; induction xs with
      | nil => intro init _; simp
      | cons S ss ih =>
          intro init hall
          simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
          have h1 := hall S List.mem_cons_self
          have h2 := ih (init + S.size) (fun T hT => hall T (List.mem_cons_of_mem _ hT))
          omega
    have hallB : ∀ S ∈ tFin.steps.map QPKTStep.sequent, S.size ≤ B := by
      intro S hS
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hS
      exact tFin.size_le st hst
    have h1 := hfold (tFin.steps.map QPKTStep.sequent) 0 hallB
    dsimp only [π, QAC0FregeProof.symbolSize]
    rw [List.length_map, hfin_len] at h1
    have hB_le : B ≤ 25 * (n + 1) := by dsimp only [B]; omega
    have hL_le : 46 * n + 4 ≤ 46 * (n + 1) := by omega
    have hmul : (46 * n + 4) * B ≤ (46 * (n + 1)) * (25 * (n + 1)) := Nat.mul_le_mul hL_le hB_le
    have hsq : (46 * (n + 1)) * (25 * (n + 1)) = 1150 * (n + 1) ^ 2 := by
      rw [Nat.pow_two]; ring
    have hpos_sq : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
    omega
  exact ⟨π, by dsimp [π]; omega, hsym⟩

/-- **Combined Polynomial Upper Bounds for `equalityQBF n` Across `LD-Q-Res`, `IR(M)-calc`,
and the Full Line-Based QBF Frege Hierarchy (`AC⁰`/`TC⁰`/`Frege`/`EF + ∀-red`):**
Packages the linear `LD-Q-Res` refutation (`5 * n + 1` steps), the depth-`2` `AC⁰-Frege + ∀-red`
refutation (`≤ 46 * n + 4` steps, `≤ 1200 * (n + 1) ^ 2` symbol size), and induced polynomial
refutations in `IR(M)-calc`, `TC⁰-Frege + ∀-red`, `Frege + ∀-red`, and `EF + ∀-red`. -/
theorem equalityQBF_poly_ldQRes_and_ac0Frege (n : Nat) :
    (∃ π : LDQResProof (equalityQBF n), π.size = 5 * n + 1) ∧
    (∃ π : IRMCalcProof (equalityQBF n), π.size ≤ 200 * (n + 1) ^ 3) ∧
    (∃ π : QAC0FregeProof 2 (equalityQBF n),
      π.steps.length ≤ 46 * n + 4 ∧ π.symbolSize ≤ 1200 * (n + 1) ^ 2) ∧
    (∃ π : QTC0FregeProof 2 (equalityQBF n), π.symbolSize ≤ 1200 * (n + 1) ^ 2) ∧
    Nonempty (QFregeProof (equalityQBF n)) ∧
    Nonempty (QEFProof (equalityQBF n)) := by
  obtain ⟨πLD, hLD_sz, hLD_lit⟩ := ldQRes_equalityQBF_linear_refutation n
  obtain ⟨πIRM, hIRM_sz⟩ := irmCalc_p_simulates_ldQRes πLD
  obtain ⟨πAC0, hAC0_st, hAC0_sym⟩ := qAC0Frege_equalityQBF_poly_refutation n
  obtain ⟨πTC0, hTC0_sym⟩ := qAC0Frege_p_simulates_in_qTC0Frege πAC0
  obtain ⟨πF, _⟩ := qTC0Frege_p_simulates_in_qFrege πTC0
  obtain ⟨πEF, _⟩ := qFrege_p_simulates_in_qEF πF
  have hIRM_bound : πIRM.size ≤ 200 * (n + 1) ^ 3 := by
    have hlit_le : πLD.litSize + 2 ≤ 22 * (n + 1) ^ 2 := by
      have hsq : (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two (n + 1)
      have hn_le : n ≤ (n + 1) ^ 2 := by nlinarith
      have hpos2 : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos n)
      omega
    have hsz_le : πLD.size ≤ 6 * (n + 1) := by omega
    have hmul := Nat.mul_le_mul hlit_le hsz_le
    have hcb : 22 * (n + 1) ^ 2 * (6 * (n + 1)) = 132 * (n + 1) ^ 3 := by ring
    have hpos3 : 1 ≤ (n + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos n)
    omega
  exact ⟨⟨πLD, hLD_sz⟩, ⟨πIRM, hIRM_bound⟩, ⟨πAC0, hAC0_st, hAC0_sym⟩,
    ⟨πTC0, hTC0_sym ▸ hAC0_sym⟩, ⟨πF⟩, ⟨πEF⟩⟩

/-! ### Fixed-Input Propositional Easiness of `equalityQBF n` (`O(n)` Steps, Width `≤ 3`) -/

/-- Propositional CNF obtained from `equalityQBF n` by fixing the outer existential vector `x`
and the winning universal response `u = x` via unit clauses (`3 * n` variables). -/
def equalityFixedXUCNF (n : Nat) (x : List Bool) : PigeonholeTreeResolution.CNF (3 * n) :=
  (equalityQBF n).matrix.map (qClauseToClause (3 * n)) ++
  ((List.range n).attach.flatMap fun i =>
    let hi := List.mem_range.mp i.property
    [ [⟨⟨i.val, by omega⟩, OracleCircuit.lookup x i.val⟩],
      [⟨⟨n + i.val, by omega⟩, OracleCircuit.lookup x i.val⟩] ])

/-- **Propositional Easiness of `equalityQBF n`:**
For every fixed counterexample play `(x, u = x)`, `equalityFixedXUCNF n x` has an explicit
`DAGResProof` of linear size `6 * n + 1` and maximum clause width `≤ max n 3`, demonstrating zero
propositional hardness. -/
theorem equalityQBF_fixed_xu_poly_dagRes (n : Nat) (x : List Bool) :
    ∃ π : DAGResProof (equalityFixedXUCNF n x), π.size = 6 * n + 1 := by
  let F := equalityFixedXUCNF n x
  let mkLit (v : Nat) (hv : v < 3 * n) (s : Bool) : PigeonholeTreeResolution.Lit (3 * n) :=
    ⟨⟨v, hv⟩, s⟩
  have hunit_mem : ∀ (i : Nat) (hi : i < n),
      [mkLit i (by omega) (OracleCircuit.lookup x i)] ∈ F ∧
      [mkLit (n + i) (by omega) (OracleCircuit.lookup x i)] ∈ F := by
    intro i hi
    refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i, List.mem_range.mpr hi⟩,
      List.mem_attach _ _, List.mem_cons_self⟩),
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨i, List.mem_range.mpr hi⟩,
        List.mem_attach _ _, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  have hpair_mem : ∀ (i : Nat) (hi : i < n) (b : Bool),
      [mkLit i (by omega) b, mkLit (n + i) (by omega) b, mkLit (2 * n + i) (by omega) false] ∈ F := by
    intro i hi b
    have hq : [⟨i, b⟩, ⟨n + i, b⟩, ⟨2 * n + i, false⟩] ∈ (equalityQBF n).matrix := by
      dsimp only [equalityQBF, eqPCNF, eqMatrix]
      cases b
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩)
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_self⟩)
    have hm : qClauseToClause (3 * n) [⟨i, b⟩, ⟨n + i, b⟩, ⟨2 * n + i, false⟩] ∈ F :=
      List.mem_append_left _ (List.mem_map_of_mem hq)
    simpa only [qClauseToClause, show i < 3 * n by omega, show n + i < 3 * n by omega,
      show 2 * n + i < 3 * n by omega, ↓reduceDIte, mkLit] using hm
  have hgoal_mem : ((List.range n).attach.map fun i =>
      mkLit (2 * n + i.val) (by have := List.mem_range.mp i.property; omega) true) ∈ F := by
    have hq : ((List.range n).map fun i => ⟨2 * n + i, true⟩) ∈ (equalityQBF n).matrix :=
      List.mem_append_right _ List.mem_cons_self
    have hm : qClauseToClause (3 * n) ((List.range n).map fun i => ⟨2 * n + i, true⟩) ∈ F :=
      List.mem_append_left _ (List.mem_map_of_mem (f := qClauseToClause (3 * n)) hq)
    have heq : qClauseToClause (3 * n) ((List.range n).map fun i => ⟨2 * n + i, true⟩) =
        (List.range n).attach.map fun i =>
          mkLit (2 * n + i.val) (by have := List.mem_range.mp i.property; omega) true := by
      have haux : ∀ (ls : List Nat) (hls : ∀ i ∈ ls, i < n),
          qClauseToClause (3 * n) (ls.map fun i => ⟨2 * n + i, true⟩) =
            ls.attach.map fun i => mkLit (2 * n + i.val) (by have := hls i.val i.property; omega) true := by
        intro ls; induction ls with
        | nil => intro _; rfl
        | cons a as ih =>
            intro hls
            have ha := hls a List.mem_cons_self
            simp only [List.map_cons, qClauseToClause, show 2 * n + a < 3 * n by omega, ↓reduceDIte,
              List.attach_cons, List.map_map, Function.comp_def, mkLit]
            exact congrArg _ (ih (fun y hy => hls y (List.mem_cons_of_mem _ hy)))
      exact haux (List.range n) (fun _ h => List.mem_range.mp h)
    rwa [← heq]
  have hres_valid : ∀ {prev : List (PigeonholeTreeResolution.Clause (3 * n))}
      {piv : Fin (3 * n)} {iL iR : Nat} {cL cR c : PigeonholeTreeResolution.Clause (3 * n)},
      prev[iL]? = some cL → prev[iR]? = some cR →
      ⟨piv, true⟩ ∈ cL → ⟨piv, false⟩ ∈ cR →
      (∀ l ∈ cL, l = ⟨piv, true⟩ ∨ l ∈ c) →
      (∀ l ∈ cR, l = ⟨piv, false⟩ ∨ l ∈ c) →
      (DAGResStep.resolve piv iL iR c).isValid F prev = true := by
    intro prev piv iL iR cL cR c hL hR hmL hmR hsL hsR
    dsimp only [DAGResStep.isValid]; rw [hL, hR]
    simp only [decide_eq_true hmL, decide_eq_true hmR, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, true_and]
    exact ⟨hsL, hsR⟩
  have hdag_app : ∀ {prev : List (PigeonholeTreeResolution.Clause (3 * n))}
      {s₁ s₂ : List (DAGResStep (3 * n))},
      dagStepsValid F prev s₁ = true →
      dagStepsValid F (prev ++ s₁.map DAGResStep.clause) s₂ = true →
      dagStepsValid F prev (s₁ ++ s₂) = true := by
    intro prev s₁ s₂ h1 h2
    induction s₁ generalizing prev with
    | nil => simpa using h2
    | cons s ss ih =>
        simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at h1 ⊢
        refine ⟨h1.1, ih h1.2 ?_⟩
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2
  -- Phase 1: derive `[¬t_i]` in 5 steps per coordinate `i < m`.
  have hphase1 : ∀ (m : Nat) (hm : m ≤ n),
      ∃ s₁ : List (DAGResStep (3 * n)),
        s₁.length = 5 * m ∧
        dagStepsValid F [] s₁ = true ∧
        ∀ (i : Nat) (hi : i < m),
          (let cls := s₁.map DAGResStep.clause; cls[5 * i + 4]?) =
            some [mkLit (2 * n + i) (by omega) false] := by
    intro m; induction m with
    | zero => intro _; exact ⟨[], rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
        intro hk_le
        obtain ⟨sPrev, hlenP, hvalP, hgetP⟩ := ih (by omega)
        have hk : k < n := by omega
        let b := OracleCircuit.lookup x k
        let pivX : Fin (3 * n) := ⟨k, by omega⟩
        let pivU : Fin (3 * n) := ⟨n + k, by omega⟩
        let lX := mkLit k (by omega) (!b)
        let lU := mkLit (n + k) (by omega) (!b)
        let lT := mkLit (2 * n + k) (by omega) false
        let ux := mkLit k (by omega) b
        let uu := mkLit (n + k) (by omega) b
        let c5 : List (DAGResStep (3 * n)) :=
          [ .axiomClause [lX, lU, lT],
            .axiomClause [ux],
            if b then .resolve pivX (5 * k + 1) (5 * k) [lU, lT]
            else .resolve pivX (5 * k) (5 * k + 1) [lU, lT],
            .axiomClause [uu],
            if b then .resolve pivU (5 * k + 3) (5 * k + 2) [lT]
            else .resolve pivU (5 * k + 2) (5 * k + 3) [lT] ]
        have hc5_val : dagStepsValid F (sPrev.map DAGResStep.clause) c5 = true := by
          have hpl : (sPrev.map DAGResStep.clause).length = 5 * k := by rw [List.length_map, hlenP]
          have hm0 := hpair_mem k hk (!b)
          have hm1 := (hunit_mem k hk).1
          have hm3 := (hunit_mem k hk).2
          have hget : ∀ (tl : List (PigeonholeTreeResolution.Clause (3 * n))) (j : Nat),
              (let cls := sPrev.map DAGResStep.clause ++ tl; cls[5 * k + j]?) = tl[j]? := fun tl j => by
            dsimp only
            rw [List.getElem?_append_right (by omega), hpl, Nat.add_sub_cancel_left]
          dsimp only [c5, dagStepsValid, DAGResStep.clause]
          simp only [List.append_assoc, List.singleton_append, Bool.and_eq_true]
          refine ⟨decide_eq_true hm0, decide_eq_true hm1, ?_, decide_eq_true hm3, ?_, trivial⟩
          · cases hb : b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine hres_valid (hget _ 0) (hget _ 1)
                  (by simp [lX, mkLit, pivX, hb]) (by simp [ux, mkLit, pivX, hb])
                  (fun l hl => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                    rcases hl with rfl | rfl | rfl
                    · left; simp [lX, mkLit, pivX, hb]
                    · exact Or.inr List.mem_cons_self
                    · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
                  (fun l hl => Or.inl (by rw [List.mem_singleton.mp hl]; simp [ux, mkLit, pivX, hb]))
            | true =>
                simp only [↓reduceIte]
                refine hres_valid (hget _ 1) (hget _ 0)
                  (by simp [ux, mkLit, pivX, hb]) (by simp [lX, mkLit, pivX, hb])
                  (fun l hl => Or.inl (by rw [List.mem_singleton.mp hl]; simp [ux, mkLit, pivX, hb]))
                  (fun l hl => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                    rcases hl with rfl | rfl | rfl
                    · left; simp [lX, mkLit, pivX, hb]
                    · exact Or.inr List.mem_cons_self
                    · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
          · cases hb : b with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine hres_valid (hget _ 2) (hget _ 3)
                  (by simp [lU, mkLit, pivU, hb]) (by simp [uu, mkLit, pivU, hb])
                  (fun l hl => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                    rcases hl with rfl | rfl
                    · left; simp [lU, mkLit, pivU, hb]
                    · exact Or.inr List.mem_cons_self)
                  (fun l hl => Or.inl (by rw [List.mem_singleton.mp hl]; simp [uu, mkLit, pivU, hb]))
            | true =>
                simp only [↓reduceIte]
                refine hres_valid (hget _ 3) (hget _ 2)
                  (by simp [uu, mkLit, pivU, hb]) (by simp [lU, mkLit, pivU, hb])
                  (fun l hl => Or.inl (by rw [List.mem_singleton.mp hl]; simp [uu, mkLit, pivU, hb]))
                  (fun l hl => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                    rcases hl with rfl | rfl
                    · left; simp [lU, mkLit, pivU, hb]
                    · exact Or.inr List.mem_cons_self)
        refine ⟨sPrev ++ c5, by simp [List.length_append, hlenP, c5]; omega,
          hdag_app hvalP (by simpa only [List.nil_append] using hc5_val), fun i hi => ?_⟩
        by_cases hik : i < k
        · rw [List.map_append, List.getElem?_append_left (by rw [List.length_map, hlenP]; omega)]
          exact hgetP i hik
        · have hieq : i = k := by omega
          subst i
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map, hlenP]; omega),
            List.length_map, hlenP, show 5 * k + 4 - 5 * k = 4 from by omega]
          dsimp only [c5, lT]; cases b <;> rfl
  obtain ⟨s₁, hs₁_len, hs₁_val, hs₁_get⟩ := hphase1 n (Nat.le_refl n)
  let remGoal (k : Nat) : PigeonholeTreeResolution.Clause (3 * n) :=
    (List.range' k (n - k)).attach.map fun p =>
      mkLit (2 * n + p.val) (by have := List.mem_range'.mp p.property; omega) true
  have hgoal_eq0 : remGoal 0 = (List.range n).attach.map fun i =>
      mkLit (2 * n + i.val) (by have := List.mem_range.mp i.property; omega) true := by
    have haux : ∀ (l₁ l₂ : List Nat) (heq : l₁ = l₂) (h1 : ∀ a ∈ l₁, a < n) (h2 : ∀ a ∈ l₂, a < n),
        (l₁.attach.map fun p => mkLit (2 * n + p.val) (by have := h1 p.val p.property; omega) true) =
        (l₂.attach.map fun p => mkLit (2 * n + p.val) (by have := h2 p.val p.property; omega) true) := by
      intro l₁ l₂ heq; subst heq; intro _ _; rfl
    exact haux (List.range' 0 (n - 0)) (List.range n) (by simp [List.range_eq_range'])
      (fun a ha => by have := List.mem_range'.mp ha; omega) (fun a ha => List.mem_range.mp ha)
  let s₂₀ : List (DAGResStep (3 * n)) := s₁ ++ [.axiomClause (remGoal 0)]
  have hs₂₀_val : dagStepsValid F [] s₂₀ = true :=
    hdag_app hs₁_val (by simp only [List.nil_append, dagStepsValid, DAGResStep.isValid, hgoal_eq0,
      decide_eq_true hgoal_mem, Bool.and_self])
  have hphase2 : ∀ (m : Nat) (hm : m ≤ n),
      ∃ s₂ : List (DAGResStep (3 * n)),
        s₂.length = 5 * n + 1 + m ∧
        dagStepsValid F [] s₂ = true ∧
        (let cls := s₂.map DAGResStep.clause; cls[5 * n + m]?) = some (remGoal m) ∧
        ∀ (i : Nat) (hi : i < n),
          (let cls := s₂.map DAGResStep.clause; cls[5 * i + 4]?) =
            some [mkLit (2 * n + i) (by omega) false] := by
    intro m; induction m with
    | zero =>
        intro _
        refine ⟨s₂₀, by simp [s₂₀, hs₁_len], hs₂₀_val, ?_, fun i hi => ?_⟩
        · simp only [s₂₀, List.map_append, List.map_singleton, Nat.add_zero]
          rw [List.getElem?_append_right (by rw [List.length_map, hs₁_len]), List.length_map, hs₁_len,
            Nat.sub_self]; rfl
        · simp only [s₂₀, List.map_append]
          rw [List.getElem?_append_left (by rw [List.length_map, hs₁_len]; omega)]
          exact hs₁_get i hi
    | succ k ih =>
        intro hk_le
        obtain ⟨sPrev, hlenP, hvalP, hgetG, hgetU⟩ := ih (by omega)
        have hk : k < n := by omega
        let pivT : Fin (3 * n) := ⟨2 * n + k, by omega⟩
        let st := DAGResStep.resolve pivT (5 * n + k) (5 * k + 4) (remGoal (k + 1))
        have hsplit : remGoal k = mkLit (2 * n + k) (by omega) true :: remGoal (k + 1) := by
          have haux : ∀ (l₁ l₂ : List Nat) (heq : l₁ = l₂) (h1 : ∀ a ∈ l₁, a < n) (h2 : ∀ a ∈ l₂, a < n),
              (l₁.attach.map fun p => mkLit (2 * n + p.val) (by have := h1 p.val p.property; omega) true) =
              (l₂.attach.map fun p => mkLit (2 * n + p.val) (by have := h2 p.val p.property; omega) true) := by
            intro l₁ l₂ heq; subst heq; intro _ _; rfl
          have h1 := haux (List.range' k (n - k)) (k :: List.range' (k + 1) (n - (k + 1)))
            (by rw [show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ])
            (fun a ha => by have := List.mem_range'.mp ha; omega)
            (fun a ha => by
              rcases List.mem_cons.mp ha with rfl | hrest
              · exact hk
              · have := List.mem_range'.mp hrest; omega)
          simpa only [remGoal, List.attach_cons, List.map_cons, List.map_map, Function.comp_def] using h1
        have hst_val : st.isValid F (sPrev.map DAGResStep.clause) = true := by
          refine hres_valid hgetG (hgetU k hk)
            (by rw [hsplit]; exact List.mem_cons_self) List.mem_cons_self
            (fun l hl => by
              rw [hsplit] at hl
              rcases List.mem_cons.mp hl with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr hrest)
            (fun l hl => Or.inl (List.mem_singleton.mp hl))
        refine ⟨sPrev ++ [st], by simp [hlenP]; omega,
          hdag_app hvalP (by simp only [List.nil_append, dagStepsValid, hst_val, Bool.and_self]), ?_, fun i hi => ?_⟩
        · rw [List.map_append, List.map_singleton,
            List.getElem?_append_right (by rw [List.length_map, hlenP]; omega),
            List.length_map, hlenP, show 5 * n + (k + 1) - (5 * n + 1 + k) = 0 by omega]; rfl
        · rw [List.map_append, List.getElem?_append_left (by rw [List.length_map, hlenP]; omega)]
          exact hgetU i hi
  obtain ⟨sFin, hlenF, hvalF, hlastF, _⟩ := hphase2 n (Nat.le_refl n)
  have hneF : sFin ≠ [] := by intro h; rw [h] at hlenF; simp at hlenF; omega
  have hnilF : (sFin.getLast hneF).clause = [] := by
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at hlastF
    simp only [Option.map_some, Option.some.injEq] at hlastF
    have hidx : sFin[sFin.length - 1]'(by omega) = sFin[5 * n + n]'(by omega) := by
      congr 1; omega
    rw [List.getLast_eq_getElem hneF, hidx, hlastF]
    simp [remGoal]
  exact ⟨⟨sFin, hvalF, hneF, hnilF⟩, by dsimp [DAGResProof.size]; omega⟩

/-! ## Section 4: Five-Block Twin Equality Formulas (`twinEqualityQBF n`, `Σ_5`) -/

/-- Quantifier prefix of `twinEqualityQBF n` (`Σ_5`, `6 * n` variables):
`∃ X₁(n) ∀ U₁(n) ∃ X₂(n) ∀ U₂(n) ∃ T(2n)`. -/
def twinEqualityPrefix (n : Nat) : Prefix :=
  (List.range n).map (Quant.exist, ·) ++
  ((List.range n).map (n + ·)).map (Quant.univ, ·) ++
  ((List.range n).map (2 * n + ·)).map (Quant.exist, ·) ++
  ((List.range n).map (3 * n + ·)).map (Quant.univ, ·) ++
  ((List.range (2 * n)).map (4 * n + ·)).map (Quant.exist, ·)

/-- Matrix of `twinEqualityQBF n`: two independent `Equality_n` gadgets linked to `t_0..t_{2n-1}`
plus the shared disjunction `t_0 ∨ ⋯ ∨ t_{2n-1}`. -/
def twinEqualityMatrix (n : Nat) : List QClause :=
  ((List.range n).flatMap fun i =>
    [ [⟨i, true⟩, ⟨n + i, true⟩, ⟨4 * n + i, false⟩],
      [⟨i, false⟩, ⟨n + i, false⟩, ⟨4 * n + i, false⟩] ]) ++
  ((List.range n).flatMap fun i =>
    [ [⟨2 * n + i, true⟩, ⟨3 * n + i, true⟩, ⟨5 * n + i, false⟩],
      [⟨2 * n + i, false⟩, ⟨3 * n + i, false⟩, ⟨5 * n + i, false⟩] ]) ++
  [(List.range (2 * n)).map fun i => ⟨4 * n + i, true⟩]

private theorem twinEqualityPrefix_vars (n : Nat) :
    prefixVars (twinEqualityPrefix n) = List.range (6 * n) := by
  dsimp only [twinEqualityPrefix, prefixVars]
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
  rw [range_append_shift_shf n n, show n + n = 2 * n from by omega,
    range_append_shift_shf (2 * n) n, show 2 * n + n = 3 * n from by omega,
    range_append_shift_shf (3 * n) n, show 3 * n + n = 4 * n from by omega,
    range_append_shift_shf (4 * n) (2 * n), show 4 * n + 2 * n = 6 * n from by omega]

/-- **Five-Block Twin Equality QBF Family (`twinEqualityQBF n`, `Σ_5`):**
Demonstrates arbitrary-alternation BBH Cost/Capacity beyond `Σ_3`: `qbfCost = 2 ^ n` while
`qbfTotalCost = 2 ^ (2 * n) = 4 ^ n`, separating single-block capacity (`Q-Res`, `QU-Res ≥ 2 ^ n`)
from joint-instantiation capacity (`∀Exp+Res`, `Tree-∀Exp+Res ≥ 4 ^ n`). -/
def twinEqualityQBF (n : Nat) : PCNF where
  qprefix := twinEqualityPrefix n
  matrix := twinEqualityMatrix n
  wf_prefix := by
    change (prefixVars (twinEqualityPrefix n)).Nodup
    rw [twinEqualityPrefix_vars]; exact List.nodup_range
  wf_matrix := by
    intro c hc l hl
    change l.var ∈ prefixVars (twinEqualityPrefix n)
    rw [twinEqualityPrefix_vars, List.mem_range]
    dsimp only [twinEqualityMatrix] at hc
    rcases List.mem_append.mp hc with h12 | hgoal
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp h1
        have := List.mem_range.mp hi_r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
        rcases hi_c with rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
           rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)
      · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp h2
        have := List.mem_range.mp hi_r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
        rcases hi_c with rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
           rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)
    · obtain rfl := List.mem_singleton.mp hgoal
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hi_r; dsimp only; omega

private theorem twinEquality_quantOf (n : Nat) {v : Nat} (hv : v < 6 * n) :
    quantOf (twinEqualityQBF n).qprefix v =
      some (if (n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n) then .univ else .exist) := by
  have hmem : (if (n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n) then Quant.univ else Quant.exist, v) ∈
      (twinEqualityQBF n).qprefix := by
    dsimp only [twinEqualityQBF, twinEqualityPrefix]
    by_cases h1 : v < n
    · have hc : ¬((n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n)) := by omega
      simp only [hc, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_range.mpr h1, rfl⟩))))
    · by_cases h2 : v < 2 * n
      · have hc : (n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n) := Or.inl ⟨by omega, h2⟩
        simp only [hc, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_map.mpr
            ⟨v - n, List.mem_range.mpr (by omega), by omega⟩, rfl⟩))))
      · by_cases h3 : v < 3 * n
        · have hc : ¬((n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n)) := by omega
          simp only [hc, ↓reduceIte]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_map.mpr
              ⟨v - 2 * n, List.mem_range.mpr (by omega), by omega⟩, rfl⟩)))
        · by_cases h4 : v < 4 * n
          · have hc : (n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n) := Or.inr ⟨by omega, h4⟩
            simp only [hc, ↓reduceIte]
            exact List.mem_append_left _
              (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_map.mpr
                ⟨v - 3 * n, List.mem_range.mpr (by omega), by omega⟩, rfl⟩))
          · have hc : ¬((n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n)) := by omega
            simp only [hc, ↓reduceIte]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_map.mpr
              ⟨v - 4 * n, List.mem_range.mpr (by omega), by omega⟩, rfl⟩)
  exact quantOf_eq_some_of_mem_prefix (twinEqualityQBF n).wf_prefix hmem

/-- `twinEqualityQBF n` is false for every `n : Nat`. -/
theorem twinEqualityQBF_false (n : Nat) : evalPCNF (twinEqualityQBF n) = false := by
  let S : UnivStrategy (twinEqualityQBF n) := {
    resp := fun u e => if u < 2 * n then e (u - n) else e (u - n)
    respects_prefix := fun u hu a₁ a₂ hag => by
      have hu_lt : u < 6 * n :=
        List.mem_range.mp (twinEqualityPrefix_vars n ▸ mem_vars_of_quantOf_eq_some hu)
      have hqu := twinEquality_quantOf n hu_lt
      rw [hu, Option.some.injEq] at hqu
      have hcond : (n ≤ u ∧ u < 2 * n) ∨ (3 * n ≤ u ∧ u < 4 * n) := by
        by_contra hnc; simp only [hnc, ↓reduceIte] at hqu; cases hqu
      have hsub_lt : u - n < 6 * n := by omega
      have hq_sub : quantOf (twinEqualityQBF n).qprefix (u - n) = some .exist := by
        rw [twinEquality_quantOf n hsub_lt]
        have hnc : ¬((n ≤ u - n ∧ u - n < 2 * n) ∨ (3 * n ≤ u - n ∧ u - n < 4 * n)) := by omega
        simp only [hnc, ↓reduceIte]
      have hlev : levelOf (twinEqualityQBF n).qprefix (u - n) < levelOf (twinEqualityQBF n).qprefix u := by
        change levelOf (twinEqualityPrefix n) (u - n) < levelOf (twinEqualityPrefix n) u
        rw [levelOf_of_prefixVars_range_shf (twinEqualityPrefix_vars n) hsub_lt,
          levelOf_of_prefixVars_range_shf (twinEqualityPrefix_vars n) hu_lt]; omega
      simp only [ite_self]
      exact hag (u - n) hq_sub hlev
  }
  refine (evalPCNF_eq_false_iff_exists_strategy (twinEqualityQBF n)).mpr ⟨S, fun e => ?_⟩
  cases hev : evalMatrix (twinEqualityQBF n).matrix (S.playAssign e) with
  | false => rfl
  | true =>
      exfalso
      change evalMatrix (twinEqualityMatrix n) (S.playAssign e) = true at hev
      dsimp only [twinEqualityMatrix] at hev
      simp only [evalMatrix_append, Bool.and_eq_true, evalMatrix_flatMap_eq_true, List.mem_range] at hev
      obtain ⟨⟨hp1, hp2⟩, hgoal⟩ := hev
      have hplay_ex : ∀ v < 6 * n, ¬((n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n)) →
          S.playAssign e v = e v := by
        intro v hv hnc
        dsimp only [UnivStrategy.playAssign]
        rw [twinEquality_quantOf n hv]; simp only [hnc, ↓reduceIte]; rfl
      have hplay_u : ∀ v < 6 * n, ((n ≤ v ∧ v < 2 * n) ∨ (3 * n ≤ v ∧ v < 4 * n)) →
          S.playAssign e v = e (v - n) := by
        intro v hv hc
        dsimp only [UnivStrategy.playAssign]
        rw [twinEquality_quantOf n hv]; simp only [hc, ↓reduceIte, beq_self_eq_true, S, ite_self]
      have hT_f : ∀ k < 2 * n, S.playAssign e (4 * n + k) = false := by
        intro k hk
        by_cases hkn : k < n
        · have hp := hp1 k hkn
          have hx := hplay_ex k (by omega) (by omega)
          have hu := hplay_u (n + k) (by omega) (Or.inl ⟨by omega, by omega⟩)
          rw [show n + k - n = k from by omega] at hu
          simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
            List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hx, hu] at hp
          cases ht : S.playAssign e (4 * n + k) <;> cases hbe : e k <;>
            rw [ht, hbe] at hp <;> first | rfl | cases hp
        · have hkn2 : k - n < n := by omega
          have hp := hp2 (k - n) hkn2
          have hx := hplay_ex (2 * n + (k - n)) (by omega) (by omega)
          have hu := hplay_u (3 * n + (k - n)) (by omega) (Or.inr ⟨by omega, by omega⟩)
          rw [show 3 * n + (k - n) - n = 2 * n + (k - n) from by omega] at hu
          rw [show 5 * n + (k - n) = 4 * n + k from by omega] at hp
          simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
            List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hx, hu] at hp
          cases ht : S.playAssign e (4 * n + k) <;> cases hbe : e (2 * n + (k - n)) <;>
            rw [ht, hbe] at hp <;> first | rfl | cases hp
      dsimp only [evalMatrix] at hgoal
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hgoal
      obtain ⟨l, hl, hl_ev⟩ := (QClause.eval_eq_true_iff _ (S.playAssign e)).mp hgoal
      obtain ⟨k, hk_r, rfl⟩ := List.mem_map.mp hl
      dsimp only [QLit.eval] at hl_ev
      rw [hT_f k (List.mem_range.mp hk_r)] at hl_ev; cases hl_ev

/-- **Unique Winning Strategy on `twinEqualityQBF n`:**
Every winning universal strategy `S` is uniquely forced to satisfy `S.resp (n + i) e = e i` on `U₁`
and `S.resp (3 * n + i) e = e (2 * n + i)` on `U₂` for all `i < n`. -/
theorem twinEqualityQBF_unique_winning_strategy (n : Nat) (S : UnivStrategy (twinEqualityQBF n))
    (hS : S.falsifies) (e : QAssign) {i : Nat} (hi : i < n) :
    S.resp (n + i) e = e i ∧ S.resp (3 * n + i) e = e (2 * n + i) := by
  have hcheck : ∀ (vU vX vT : Nat),
      (vU = n + i ∧ vX = i ∧ vT = 4 * n + i) ∨
      (vU = 3 * n + i ∧ vX = 2 * n + i ∧ vT = 5 * n + i) →
      S.resp vU e = e vX := by
    intro vU vX vT hcase
    by_contra hne
    let e' : QAssign := fun v =>
      if v < 4 * n then e v
      else if v < 5 * n then !(S.resp (v - 3 * n) e == e (v - 4 * n))
      else if v < 6 * n then !(S.resp (v - 2 * n) e == e (v - 3 * n))
      else false
    have hag_u : ∀ u < 4 * n, quantOf (twinEqualityQBF n).qprefix u = some .univ →
        S.resp u e' = S.resp u e := by
      intro u hu hqu
      refine S.respects_prefix u hqu e' e fun x hqx hlt => ?_
      dsimp only [twinEqualityQBF] at hqx hlt
      have hx_lt : x < 6 * n :=
        List.mem_range.mp (twinEqualityPrefix_vars n ▸ mem_vars_of_quantOf_eq_some hqx)
      have hl1 := levelOf_of_prefixVars_range_shf (twinEqualityPrefix_vars n) hx_lt
      have hl2 := levelOf_of_prefixVars_range_shf (twinEqualityPrefix_vars n) (by omega : u < 6 * n)
      dsimp only [e']; simp only [show x < 4 * n by omega, ↓reduceIte]
    let A := S.playAssign e'
    have hA_X1 : ∀ k < n, A k = e k := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign]
      have hq : quantOf (twinEqualityQBF n).qprefix k = some .exist := by
        rw [twinEquality_quantOf n (by omega)]; split <;> first | omega | rfl
      rw [hq]
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, e', show k < 4 * n by omega]
    have hA_U1 : ∀ k < n, A (n + k) = S.resp (n + k) e := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign]
      have hqu : quantOf (twinEqualityQBF n).qprefix (n + k) = some .univ := by
        rw [twinEquality_quantOf n (by omega)]; split <;> first | rfl | omega
      rw [hqu]; simp only [beq_self_eq_true, ↓reduceIte]
      exact hag_u (n + k) (by omega) hqu
    have hA_X2 : ∀ k < n, A (2 * n + k) = e (2 * n + k) := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign]
      have hq : quantOf (twinEqualityQBF n).qprefix (2 * n + k) = some .exist := by
        rw [twinEquality_quantOf n (by omega)]; split <;> first | omega | rfl
      rw [hq]
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, e', show 2 * n + k < 4 * n by omega]
    have hA_U2 : ∀ k < n, A (3 * n + k) = S.resp (3 * n + k) e := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign]
      have hqu : quantOf (twinEqualityQBF n).qprefix (3 * n + k) = some .univ := by
        rw [twinEquality_quantOf n (by omega)]; split <;> first | rfl | omega
      rw [hqu]; simp only [beq_self_eq_true, ↓reduceIte]
      exact hag_u (3 * n + k) (by omega) hqu
    have hA_T1 : ∀ k < n, A (4 * n + k) = !(S.resp (n + k) e == e k) := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign]
      have hq : quantOf (twinEqualityQBF n).qprefix (4 * n + k) = some .exist := by
        rw [twinEquality_quantOf n (by omega)]; split <;> first | omega | rfl
      rw [hq]
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, e', show ¬(4 * n + k < 4 * n) by omega, show 4 * n + k < 5 * n by omega,
        show 4 * n + k - 3 * n = n + k by omega, show 4 * n + k - 4 * n = k by omega]
    have hA_T2 : ∀ k < n, A (5 * n + k) = !(S.resp (3 * n + k) e == e (2 * n + k)) := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign]
      have hq : quantOf (twinEqualityQBF n).qprefix (5 * n + k) = some .exist := by
        rw [twinEquality_quantOf n (by omega)]; split <;> first | omega | rfl
      rw [hq]
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, e', show ¬(5 * n + k < 4 * n) by omega, show ¬(5 * n + k < 5 * n) by omega,
        show 5 * n + k < 6 * n by omega,
        show 5 * n + k - 2 * n = 3 * n + k by omega, show 5 * n + k - 3 * n = 2 * n + k by omega]
    have hmat : evalMatrix (twinEqualityQBF n).matrix A = true := by
      dsimp only [twinEqualityQBF, twinEqualityMatrix]
      simp only [evalMatrix_append, Bool.and_eq_true, evalMatrix_flatMap_eq_true, List.mem_range]
      refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
      · simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_X1 k hk, hA_U1 k hk, hA_T1 k hk]
        cases S.resp (n + k) e <;> cases e k <;> decide
      · simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_X2 k hk, hA_U2 k hk, hA_T2 k hk]
        cases S.resp (3 * n + k) e <;> cases e (2 * n + k) <;> decide
      · simp only [evalMatrix, List.all_cons, List.all_nil, Bool.and_true]
        rcases hcase with ⟨hvU, hvX, _⟩ | ⟨hvU, hvX, _⟩
        · rw [hvU, hvX] at hne
          refine (QClause.eval_eq_true_iff _ A).mpr ⟨⟨4 * n + i, true⟩,
            List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
          dsimp only [QLit.eval]; rw [hA_T1 i hi]
          cases h1 : S.resp (n + i) e <;> cases h2 : e i
          · exact False.elim (hne (h1.trans h2.symm))
          · rfl
          · rfl
          · exact False.elim (hne (h1.trans h2.symm))
        · rw [hvU, hvX] at hne
          refine (QClause.eval_eq_true_iff _ A).mpr ⟨⟨4 * n + (n + i), true⟩,
            List.mem_map.mpr ⟨n + i, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
          dsimp only [QLit.eval]
          rw [show 4 * n + (n + i) = 5 * n + i by omega, hA_T2 i hi]
          cases h1 : S.resp (3 * n + i) e <;> cases h2 : e (2 * n + i)
          · exact False.elim (hne (h1.trans h2.symm))
          · rfl
          · rfl
          · exact False.elim (hne (h1.trans h2.symm))
    have hf := hS e'
    change evalMatrix (twinEqualityQBF n).matrix A = false at hf
    rw [hmat] at hf; cases hf
  exact ⟨hcheck (n + i) i (4 * n + i) (Or.inl ⟨rfl, rfl, rfl⟩),
    hcheck (3 * n + i) (2 * n + i) (5 * n + i) (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Universal quantifier blocks of `twinEqualityQBF n` (`1 ≤ n`) are `[U₁, U₂]`, each of size `n`. -/
theorem twinEqualityQBF_univBlocks {n : Nat} (hn : 1 ≤ n) :
    univBlocks (twinEqualityQBF n).qprefix =
      [(List.range n).map (n + ·), (List.range n).map (3 * n + ·)] := by
  have hne : ∀ (l : List Nat), l.length = n → l ≠ [] := fun l hl h => by rw [h] at hl; simp at hl; omega
  have hne1 : List.range n ≠ [] := hne _ (List.length_range)
  have hne2 : (List.range n).map (n + ·) ≠ [] := hne _ (by simp)
  have hne3 : (List.range n).map (2 * n + ·) ≠ [] := hne _ (by simp)
  have hne4 : (List.range n).map (3 * n + ·) ≠ [] := hne _ (by simp)
  have hne5 : (List.range (2 * n)).map (4 * n + ·) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hpb : prefixBlocks (twinEqualityQBF n).qprefix =
      [(.exist, List.range n), (.univ, (List.range n).map (n + ·)),
       (.exist, (List.range n).map (2 * n + ·)), (.univ, (List.range n).map (3 * n + ·)),
       (.exist, (List.range (2 * n)).map (4 * n + ·))] := by
    let P1 := (List.range n).map (Quant.exist, ·)
    let P2 := ((List.range n).map (n + ·)).map (Quant.univ, ·)
    let P3 := ((List.range n).map (2 * n + ·)).map (Quant.exist, ·)
    let P4 := ((List.range n).map (3 * n + ·)).map (Quant.univ, ·)
    let P5 := ((List.range (2 * n)).map (4 * n + ·)).map (Quant.exist, ·)
    have hb1 : prefixBlocks P1 = [(.exist, List.range n)] := prefixBlocks_map_const .exist _ hne1
    have hb2 : prefixBlocks P2 = [(.univ, (List.range n).map (n + ·))] := prefixBlocks_map_const .univ _ hne2
    have hb3 : prefixBlocks P3 = [(.exist, (List.range n).map (2 * n + ·))] := prefixBlocks_map_const .exist _ hne3
    have hb4 : prefixBlocks P4 = [(.univ, (List.range n).map (3 * n + ·))] := prefixBlocks_map_const .univ _ hne4
    have hb5 : prefixBlocks P5 = [(.exist, (List.range (2 * n)).map (4 * n + ·))] :=
      prefixBlocks_map_const .exist _ hne5
    have h45 : prefixBlocks (P4 ++ P5) =
        [(.univ, (List.range n).map (3 * n + ·)), (.exist, (List.range (2 * n)).map (4 * n + ·))] := by
      rw [prefixBlocks_append_ne_quant P4 P5 (fun q1 _ bs1 q2 _ _ h1 h2 => by
        rw [hb4] at h1; rw [hb5] at h2
        have hq1 : q1 = .univ := by
          cases bs1 with | nil => cases h1; rfl | cons _ ts => cases ts <;> simp at h1
        have hq2 : q2 = .exist := by cases h2; rfl
        rw [hq1, hq2]; decide), hb4, hb5]; rfl
    have h345 : prefixBlocks (P3 ++ (P4 ++ P5)) =
        [(.exist, (List.range n).map (2 * n + ·)), (.univ, (List.range n).map (3 * n + ·)),
         (.exist, (List.range (2 * n)).map (4 * n + ·))] := by
      rw [prefixBlocks_append_ne_quant P3 (P4 ++ P5) (fun q1 _ bs1 q2 _ _ h1 h2 => by
        rw [hb3] at h1; rw [h45] at h2
        have hq1 : q1 = .exist := by
          cases bs1 with | nil => cases h1; rfl | cons _ ts => cases ts <;> simp at h1
        have hq2 : q2 = .univ := by cases h2; rfl
        rw [hq1, hq2]; decide), hb3, h45]; rfl
    have h2345 : prefixBlocks (P2 ++ (P3 ++ (P4 ++ P5))) =
        [(.univ, (List.range n).map (n + ·)), (.exist, (List.range n).map (2 * n + ·)),
         (.univ, (List.range n).map (3 * n + ·)), (.exist, (List.range (2 * n)).map (4 * n + ·))] := by
      rw [prefixBlocks_append_ne_quant P2 (P3 ++ (P4 ++ P5)) (fun q1 _ bs1 q2 _ _ h1 h2 => by
        rw [hb2] at h1; rw [h345] at h2
        have hq1 : q1 = .univ := by
          cases bs1 with | nil => cases h1; rfl | cons _ ts => cases ts <;> simp at h1
        have hq2 : q2 = .exist := by cases h2; rfl
        rw [hq1, hq2]; decide), hb2, h345]; rfl
    have h12345 : prefixBlocks (P1 ++ (P2 ++ (P3 ++ (P4 ++ P5)))) =
        [(.exist, List.range n), (.univ, (List.range n).map (n + ·)),
         (.exist, (List.range n).map (2 * n + ·)), (.univ, (List.range n).map (3 * n + ·)),
         (.exist, (List.range (2 * n)).map (4 * n + ·))] := by
      rw [prefixBlocks_append_ne_quant P1 (P2 ++ (P3 ++ (P4 ++ P5))) (fun q1 _ bs1 q2 _ _ h1 h2 => by
        rw [hb1] at h1; rw [h2345] at h2
        have hq1 : q1 = .exist := by
          cases bs1 with | nil => cases h1; rfl | cons _ ts => cases ts <;> simp at h1
        have hq2 : q2 = .univ := by cases h2; rfl
        rw [hq1, hq2]; decide), hb1, h2345]; rfl
    dsimp only [twinEqualityQBF, twinEqualityPrefix]
    simpa only [P1, P2, P3, P4, P5, List.append_assoc] using h12345
  simp [univBlocks, hpb]

/-- **Exact Single-Block Cost of `twinEqualityQBF n` (`qbfCost = 2 ^ n` for `1 ≤ n`):**
Each of the two universal blocks `U₁, U₂` has size `n`, so `qbfCost (twinEqualityQBF n) = 2 ^ n`. -/
theorem twinEqualityQBF_qbfCost_eq_two_pow {n : Nat} (hn : 1 ≤ n) :
    qbfCost (twinEqualityQBF n) = 2 ^ n := by
  have hub := twinEqualityQBF_univBlocks hn
  have hle : qbfCost (twinEqualityQBF n) ≤ 2 ^ n := by
    obtain ⟨S, hS, hEq⟩ := exists_min_cost_winning_strategy (twinEqualityQBF_false n)
    rw [← hEq]
    refine strategyCost_le_of_all_blocks S fun U hU => ?_
    rw [hub] at hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · simpa only [List.length_map, List.length_range] using
        strategyBlockCost_le_two_pow (twinEqualityQBF n) S ((List.range n).map (n + ·))
    · simpa only [List.length_map, List.length_range] using
        strategyBlockCost_le_two_pow (twinEqualityQBF n) S ((List.range n).map (3 * n + ·))
  have hge : 2 ^ n ≤ qbfCost (twinEqualityQBF n) := by
    let inputs := (wordsOfLen n).map wordToQAssign
    have h := (qbfCost_mono_of_unique_response (twinEqualityQBF_false n)
      (hub ▸ List.mem_cons_self) inputs (fun e => (List.range n).map e)
      (fun S hS e _ => by
        dsimp only [strategyBlockResponse]
        rw [List.map_map]
        refine List.map_congr_left fun i hi => ?_
        exact (twinEqualityQBF_unique_winning_strategy n S hS e (List.mem_range.mp hi)).1)
      (wordsOfLen_map_wordToQAssign_dist n)).2
    simpa only [inputs, List.length_map, wordsOfLen_length] using h
  exact Nat.le_antisymm hle hge

/-- **Exact Joint Total Cost of `twinEqualityQBF n` (`qbfTotalCost = 2 ^ (2 * n)`):**
Across both universal blocks `U₁ ++ U₂`, every winning strategy must emit all `2 ^ (2 * n) = 4 ^ n`
joint response pairs `(x₁, x₂)`. -/
theorem twinEqualityQBF_qbfTotalCost_eq_four_pow (n : Nat) :
    qbfTotalCost (twinEqualityQBF n) = 2 ^ (2 * n) := by
  have huv : univVars (twinEqualityQBF n).qprefix =
      (List.range n).map (n + ·) ++ (List.range n).map (3 * n + ·) := by
    have hfe : ∀ ls : List Nat,
        List.filter (fun p : Quant × Nat => p.1 == .univ) (ls.map (Quant.exist, ·)) = [] := by
      intro ls; induction ls with | nil => rfl | cons _ _ ih => exact ih
    have hfu : ∀ ls : List Nat,
        List.filter (fun p : Quant × Nat => p.1 == .univ) (ls.map (Quant.univ, ·)) =
          ls.map (Quant.univ, ·) := by
      intro ls; induction ls with | nil => rfl | cons a as ih => simp [List.filter_cons, ih]
    dsimp only [univVars, twinEqualityQBF, twinEqualityPrefix]
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      hfe, hfu, hfe, hfu, hfe]
    simp [List.map_map, Function.comp_def]
  have hle : qbfTotalCost (twinEqualityQBF n) ≤ 2 ^ (2 * n) := by
    have h := qbfTotalCost_le_two_pow_univVars (twinEqualityQBF n)
    rw [huv, List.length_append, List.length_map, List.length_map, List.length_range,
      show n + n = 2 * n by omega] at h
    exact h
  have hge : 2 ^ (2 * n) ≤ qbfTotalCost (twinEqualityQBF n) := by
    let mkAssign (w : List Bool) : QAssign := fun v =>
      if v < n then OracleCircuit.lookup w v
      else if 2 * n ≤ v ∧ v < 3 * n then OracleCircuit.lookup w (v - n)
      else false
    let inputs := (wordsOfLen (2 * n)).map mkAssign
    have hwin : ∀ (w : List Bool), w ∈ wordsOfLen (2 * n) →
        (List.range n).map (mkAssign w) ++ (List.range n).map (fun i => mkAssign w (2 * n + i)) = w := by
      intro w hw
      have hlen : w.length = 2 * n := (mem_wordsOfLen_iff (2 * n) w).mp hw
      have h1 : (List.range n).map (mkAssign w) = (List.range n).map (OracleCircuit.lookup w) := by
        refine List.map_congr_left fun i hi => ?_
        have hi_lt := List.mem_range.mp hi; simp [mkAssign, hi_lt]
      have h2 : (List.range n).map (fun i => mkAssign w (2 * n + i)) =
          (List.range n).map (fun i => OracleCircuit.lookup w (n + i)) := by
        refine List.map_congr_left fun i hi => ?_
        have hi_lt := List.mem_range.mp hi
        dsimp only [mkAssign]
        have h1 : ¬(2 * n + i < n) := by omega
        have h2 : 2 * n ≤ 2 * n + i ∧ 2 * n + i < 3 * n := by omega
        simp only [h1, h2, and_self, ↓reduceIte, show 2 * n + i - n = n + i by omega]
      have h2' : (List.range n).map (fun i => OracleCircuit.lookup w (n + i)) =
          ((List.range n).map (n + ·)).map (OracleCircuit.lookup w) := by
        rw [List.map_map]; rfl
      rw [h1, h2, h2', ← List.map_append,
        range_append_shift_shf n n, show n + n = 2 * n by omega]
      exact map_wordToQAssign_full hw
    have h := qbfTotalCost_mono_of_unique_response (twinEqualityQBF_false n) inputs
      (fun e => (List.range n).map e ++ (List.range n).map (fun i => e (2 * n + i)))
      (fun S hS e _ => by
        dsimp only [strategyBlockResponse]
        rw [huv, List.map_append, List.map_map, List.map_map]
        congr 1
        · exact List.map_congr_left fun i hi =>
            (twinEqualityQBF_unique_winning_strategy n S hS e (List.mem_range.mp hi)).1
        · exact List.map_congr_left fun i hi =>
            (twinEqualityQBF_unique_winning_strategy n S hS e (List.mem_range.mp hi)).2)
      (fun i j hij heq => by
        let ws := wordsOfLen (2 * n)
        have hi : i.val < ws.length := by simpa [ws, inputs] using i.isLt
        have hj : j.val < ws.length := by simpa [ws, inputs] using j.isLt
        simp only [inputs, List.getElem_map] at heq
        rw [hwin _ (List.getElem_mem hi), hwin _ (List.getElem_mem hj)] at heq
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup (2 * n))).mp heq)))
    simpa only [inputs, List.length_map, wordsOfLen_length] using h
  exact Nat.le_antisymm hle hge

/-- **Arbitrary-Alternation (`Σ_5`) BBH Capacity Lower Bounds on `twinEqualityQBF n`:**
`Q-Res` and `QU-Res` require `≥ 2 ^ n` steps, while `∀Exp+Res` and `Tree-∀Exp+Res` require
`≥ 2 ^ (2 * n) = 4 ^ n` steps, purely via Module 2's BBH Capacity Theorems. -/
theorem twinEqualityQBF_exp_lbs (n : Nat) :
    (∀ π : QResProof (twinEqualityQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : QUResProof (twinEqualityQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : ForallExpResProof (twinEqualityQBF n), 2 ^ (2 * n) ≤ π.size) ∧
    (∀ π : TreeForallExpResProof (twinEqualityQBF n), 2 ^ (2 * n) ≤ π.size) := by
  have htot := twinEqualityQBF_qbfTotalCost_eq_four_pow n
  cases n with
  | zero =>
      exact ⟨fun π => π.one_le_size, fun π => π.one_le_size,
        fun π => by simpa only [htot] using forallExpRes_size_ge_qbfTotalCost π,
        fun π => by simpa only [htot] using (treeForallExpRes_size_ge_qbfCost π).2⟩
  | succ m =>
      have hcost := twinEqualityQBF_qbfCost_eq_two_pow (n := m + 1) (Nat.succ_pos m)
      exact ⟨fun π => by rw [← hcost]; exact qRes_size_ge_qbfCost π,
        fun π => by rw [← hcost]; exact quRes_size_ge_qbfCost π,
        fun π => by rw [← htot]; exact forallExpRes_size_ge_qbfTotalCost π,
        fun π => by rw [← htot]; exact (treeForallExpRes_size_ge_qbfCost π).2⟩

/-! ## Section 5: `completionQBF`, `parityGadgetQBF`, and Constant-Cost Contrast on `QParity_n` -/

/-- **Alternating Completion QBF Family (`completionQBF n := jmsPCNF n`):**
Has `2 * n + 1` alternating quantifier blocks (`∃ x_0 ∀ u_0 ∃ t_0 ⋯`), with every universal block
singleton (`qbfCost = 2`) yet joint universal response range `2 ^ n` (`qbfTotalCost = 2 ^ n`). -/
abbrev completionQBF (n : Nat) : PCNF := jmsPCNF n

private theorem prefixBlocks_head_quant (q : Quant) (v : Nat) (rest : Prefix) :
    ∃ vs bs, prefixBlocks ((q, v) :: rest) = (q, vs) :: bs := by
  dsimp only [prefixBlocks]
  cases prefixBlocks rest with
  | nil => exact ⟨[v], [], rfl⟩
  | cons b bs =>
      rcases b with ⟨q', vs'⟩
      by_cases hqq : q = q'
      · subst hqq; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨v :: vs', bs, rfl⟩
      · simp only [beq_false_of_ne hqq, Bool.false_eq_true, ↓reduceIte]; exact ⟨[v], (q', vs') :: bs, rfl⟩

private theorem univBlocks_cons_exist_univ_exist (x u t : Nat) (rest : Prefix)
    (hrest : ∀ p, rest.head? = some p → p.1 = .exist) :
    univBlocks ((.exist, x) :: (.univ, u) :: (.exist, t) :: rest) = [u] :: univBlocks rest := by
  have ht_ub : univBlocks ((.exist, t) :: rest) = univBlocks rest ∧
      ∃ vs bs, prefixBlocks ((.exist, t) :: rest) = (.exist, vs) :: bs := by
    cases rest with
    | nil => exact ⟨rfl, [t], [], rfl⟩
    | cons p ps =>
        rcases p with ⟨q, w⟩
        have hq : q = .exist := hrest (q, w) rfl
        subst hq
        obtain ⟨vs, bs, hpb⟩ := prefixBlocks_head_quant .exist w ps
        have h1 : prefixBlocks ((.exist, t) :: (.exist, w) :: ps) = (.exist, t :: vs) :: bs := by
          rw [prefixBlocks]; rw [hpb]; simp
        refine ⟨?_, t :: vs, bs, h1⟩
        simp only [univBlocks, h1, hpb, List.filterMap_cons,
          show (Quant.exist == Quant.univ) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨h_ub, vs, bs, hpb_t⟩ := ht_ub
  have hpb_u : prefixBlocks ((.univ, u) :: (.exist, t) :: rest) = (.univ, [u]) :: (.exist, vs) :: bs := by
    rw [prefixBlocks]; rw [hpb_t]; rfl
  have hpb_x : prefixBlocks ((.exist, x) :: (.univ, u) :: (.exist, t) :: rest) =
      (.exist, [x]) :: (.univ, [u]) :: (.exist, vs) :: bs := by
    rw [prefixBlocks]; rw [hpb_u]; rfl
  rw [univBlocks, hpb_x]
  simp only [List.filterMap_cons,
    show (Quant.exist == Quant.univ) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  congr 1
  have htail : List.filterMap (fun b => if (b.1 == Quant.univ) = true then some b.2 else none) bs =
      univBlocks ((.exist, t) :: rest) := by
    rw [univBlocks, hpb_t]
    simp only [List.filterMap_cons,
      show (Quant.exist == Quant.univ) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [htail, h_ub]

private theorem jms_univBlocks_eq (n : Nat) :
    univBlocks (completionQBF n).qprefix = (List.range n).map fun i => [3 * i + 1] := by
  have hgen : ∀ (k s : Nat),
      univBlocks ((List.range' s k).flatMap fun i =>
        [(.exist, 3 * i), (.univ, 3 * i + 1), (.exist, 3 * i + 2)]) =
      (List.range' s k).map fun i => [3 * i + 1] := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ m ih =>
        intro s
        rw [List.range'_succ, List.flatMap_cons, List.map_cons]
        have hhead : ∀ p, ((List.range' (s + 1) m).flatMap fun i =>
            [(Quant.exist, 3 * i), (Quant.univ, 3 * i + 1), (Quant.exist, 3 * i + 2)]).head? = some p →
            p.1 = Quant.exist := by
          cases m with
          | zero => intro _ h; cases h
          | succ m' => intro p hp; rw [List.range'_succ, List.flatMap_cons] at hp; cases hp; rfl
        simpa only [List.cons_append, List.nil_append, ih (s + 1)] using
          univBlocks_cons_exist_univ_exist (3 * s) (3 * s + 1) (3 * s + 2) _ hhead
  dsimp only [completionQBF, jmsPCNF, jmsPrefix]
  rw [List.range_eq_range']; exact hgen n 0

private theorem jmsPrefix_vars_shf : ∀ n : Nat, prefixVars (jmsPrefix n) = List.range (3 * n)
  | 0 => rfl
  | n + 1 => by
      dsimp only [jmsPrefix, prefixVars]
      rw [List.range_succ, List.flatMap_append, List.map_append]
      change prefixVars (jmsPrefix n) ++ [3 * n, 3 * n + 1, 3 * n + 2] = List.range (3 * (n + 1))
      rw [jmsPrefix_vars_shf n, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 from by omega,
        List.range_succ, List.range_succ, List.range_succ]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem jms_quantOf_shf (n : Nat) {v : Nat} (hv : v < 3 * n) :
    quantOf (jmsPCNF n).qprefix v = some (if v % 3 == 1 then .univ else .exist) := by
  have hmem : (if v % 3 == 1 then Quant.univ else Quant.exist, v) ∈ jmsPrefix n := by
    dsimp only [jmsPrefix]
    refine List.mem_flatMap.mpr ⟨v / 3, List.mem_range.mpr (by omega), ?_⟩
    have hrem : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · have hv_eq : 3 * (v / 3) = v := by omega
      simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, hv_eq]
      exact List.mem_cons_self
    · have hv_eq : 3 * (v / 3) + 1 = v := by omega
      simp only [h1, beq_self_eq_true, ↓reduceIte, hv_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have hv_eq : 3 * (v / 3) + 2 = v := by omega
      simp only [h2, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, hv_eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact quantOf_eq_some_of_mem_prefix (jmsPCNF n).wf_prefix hmem

/-- **Exact Block Cost vs. Total Cost Separation on `completionQBF n` (`1 ≤ n`):**
Every universal block has size `1`, forcing `qbfCost (completionQBF n) = 2` (matching linear
`7 * n + 1` `Q-Res` refutations), while on all `t = 0` plays the winning universal strategy is
uniquely forced to satisfy `u_i = x_i` across all `n` coordinates, forcing
`qbfTotalCost (completionQBF n) = 2 ^ n` (yielding `∀Exp+Res ≥ 2 ^ n` directly from Module 2's BBH
Capacity Theorem). -/
theorem completionQBF_cost_and_totalCost {n : Nat} (hn : 1 ≤ n) :
    qbfCost (completionQBF n) = 2 ∧ qbfTotalCost (completionQBF n) = 2 ^ n := by
  have hub := jms_univBlocks_eq n
  have huv : univVars (completionQBF n).qprefix = (List.range n).map fun i => 3 * i + 1 := by
    have hgen : ∀ m : Nat, univVars (jmsPrefix m) = (List.range m).map fun i => 3 * i + 1 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih =>
          dsimp only [univVars, jmsPrefix] at ih ⊢
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
            List.map_append, ih, List.map_append, List.map_singleton]; rfl
    exact hgen n
  have huniq_zeroT : ∀ (S : UnivStrategy (completionQBF n)), S.falsifies →
      ∀ (e : QAssign), (∀ j < n, e (3 * j + 2) = false) →
        ∀ i < n, S.resp (3 * i + 1) e = e (3 * i) := by
    intro S hS e hzeroT i hi
    by_contra hne
    let e' : QAssign := fun v => if v = 3 * i + 2 then true else e v
    have hqu_i : quantOf (jmsPCNF n).qprefix (3 * i + 1) = some .univ := by
      rw [jms_quantOf_shf n (by omega)]; simp [show (3 * i + 1) % 3 = 1 by omega]
    have hag_i : S.resp (3 * i + 1) e' = S.resp (3 * i + 1) e := by
      refine S.respects_prefix (3 * i + 1) hqu_i e' e fun x hqx hlt => ?_
      dsimp only [completionQBF, jmsPCNF] at hqx hlt
      have hx_lt : x < 3 * n :=
        List.mem_range.mp (jmsPrefix_vars_shf n ▸ mem_vars_of_quantOf_eq_some hqx)
      have hl1 := levelOf_of_prefixVars_range_shf (jmsPrefix_vars_shf n) hx_lt
      have hl2 := levelOf_of_prefixVars_range_shf (jmsPrefix_vars_shf n) (by omega : 3 * i + 1 < 3 * n)
      dsimp only [e']; simp only [show x ≠ 3 * i + 2 by omega, ↓reduceIte]
    let A := S.playAssign e'
    have hA_X : ∀ k < n, A (3 * k) = e (3 * k) := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign, completionQBF]
      rw [jms_quantOf_shf n (by omega)]
      simp only [show (3 * k) % 3 = 0 by omega, show (0 == 1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, show (some Quant.exist == some Quant.univ) = false from rfl, e',
        show 3 * k ≠ 3 * i + 2 by omega]
    have hA_T : ∀ k < n, A (3 * k + 2) = decide (k = i) := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign, completionQBF]
      rw [jms_quantOf_shf n (by omega)]
      simp only [show (3 * k + 2) % 3 = 2 by omega, show (2 == 1) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, show (some Quant.exist == some Quant.univ) = false from rfl, e']
      by_cases hki : k = i
      · subst hki; simp
      · simp [show 3 * k + 2 ≠ 3 * i + 2 by omega, hki, hzeroT k hk]
    have hA_Ui : A (3 * i + 1) = S.resp (3 * i + 1) e := by
      dsimp only [A, UnivStrategy.playAssign, completionQBF]
      rw [hqu_i]; simp only [beq_self_eq_true, ↓reduceIte]; exact hag_i
    have hmat : evalMatrix (completionQBF n).matrix A = true := by
      dsimp only [completionQBF, jmsPCNF, jmsMatrix]
      simp only [evalMatrix_append, Bool.and_eq_true, evalMatrix_flatMap_eq_true, List.mem_range]
      refine ⟨fun k hk => ?_, ?_⟩
      · by_cases hki : k = i
        · subst hki
          simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
            List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_X k hk, hA_Ui, hA_T k hk,
            decide_true]
          cases h1 : S.resp (3 * k + 1) e <;> cases h2 : e (3 * k)
          · exact False.elim (hne (h1.trans h2.symm))
          · rfl
          · rfl
          · exact False.elim (hne (h1.trans h2.symm))
        · simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
            List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_T k hk,
            decide_eq_false hki]; simp
      · simp only [evalMatrix, List.all_cons, List.all_nil, Bool.and_true]
        refine (QClause.eval_eq_true_iff _ A).mpr ⟨⟨3 * i + 2, true⟩,
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
        dsimp only [QLit.eval]; rw [hA_T i hi]; simp
    have hf := hS e'
    change evalMatrix (completionQBF n).matrix A = false at hf
    rw [hmat] at hf; cases hf
  have hle_cost : qbfCost (completionQBF n) ≤ 2 := by
    obtain ⟨S, _, hEq⟩ := exists_min_cost_winning_strategy (jms_false n)
    rw [← hEq]
    refine strategyCost_le_of_all_blocks S fun U hU => ?_
    rw [hub] at hU
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
    simpa only [List.length_singleton, Nat.pow_one] using
      strategyBlockCost_le_two_pow (completionQBF n) S [3 * i + 1]
  have hge_cost : 2 ≤ qbfCost (completionQBF n) := by
    have hmem0 : [1] ∈ univBlocks (completionQBF n).qprefix := by
      rw [hub]; exact List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩
    let e0 : QAssign := fun _ => false
    let e1 : QAssign := fun v => decide (v = 0)
    have h := (qbfCost_mono_of_unique_response (jms_false n) hmem0 [e0, e1] (fun e => [e 0])
      (fun S hS e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        simp only [strategyBlockResponse, List.map_cons, List.map_nil]
        rcases he with rfl | rfl
        · rw [show (1 : Nat) = 3 * 0 + 1 from rfl, huniq_zeroT S hS e0 (fun _ _ => rfl) 0 hn]
        · rw [show (1 : Nat) = 3 * 0 + 1 from rfl,
            huniq_zeroT S hS e1 (fun j _ => by dsimp [e1]; simp [show 3 * j + 2 ≠ 0 by omega]) 0 hn])
      (fun i j hij heq => by
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        dsimp only [List.length_cons, List.length_nil] at hiv hjv
        have hcases : (iv = 0 ∧ jv = 1) ∨ (iv = 1 ∧ jv = 0) := by
          have : iv ≠ jv := fun h => hij (Fin.ext h); omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases heq)).2
    exact h
  have hle_tot : qbfTotalCost (completionQBF n) ≤ 2 ^ n := by
    have h := qbfTotalCost_le_two_pow_univVars (completionQBF n)
    simpa only [huv, List.length_map, List.length_range] using h
  have hge_tot : 2 ^ n ≤ qbfTotalCost (completionQBF n) := by
    let mkJ (w : List Bool) : QAssign := fun v =>
      if v % 3 == 0 then OracleCircuit.lookup w (v / 3) else false
    let inputs := (wordsOfLen n).map mkJ
    have h := qbfTotalCost_mono_of_unique_response (jms_false n) inputs
      (fun e => (List.range n).map fun i => e (3 * i))
      (fun S hS e he => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp he
        dsimp only [strategyBlockResponse]
        rw [huv, List.map_map]
        refine List.map_congr_left fun i hi => ?_
        exact huniq_zeroT S hS (mkJ w) (fun j _ => by
          dsimp [mkJ]; simp [show (3 * j + 2) % 3 = 2 by omega]) i (List.mem_range.mp hi))
      (fun i j hij heq => by
        let ws := wordsOfLen n
        have hi : i.val < ws.length := by simpa [ws, inputs] using i.isLt
        have hj : j.val < ws.length := by simpa [ws, inputs] using j.isLt
        simp only [inputs, List.getElem_map] at heq
        have hrec : ∀ w ∈ wordsOfLen n, (List.range n).map (fun k => mkJ w (3 * k)) = w := by
          intro w hw
          have heq_m : (List.range n).map (fun k => mkJ w (3 * k)) = (List.range n).map (wordToQAssign w) := by
            refine List.map_congr_left fun k _ => ?_
            dsimp [mkJ, wordToQAssign]; simp [show (3 * k) % 3 = 0 by omega, show 3 * k / 3 = k by omega]
          rw [heq_m]; exact map_wordToQAssign_full hw
        rw [hrec _ (List.getElem_mem hi), hrec _ (List.getElem_mem hj)] at heq
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp heq)))
    simpa only [inputs, List.length_map, wordsOfLen_length] using h
  exact ⟨Nat.le_antisymm hle_cost hge_cost, Nat.le_antisymm hle_tot hge_tot⟩

/-- **BBH Semantic `2 ^ n` Lower Bound for `∀Exp+Res` on `completionQBF n`:**
Direct 1-line corollary of `forallExpRes_size_ge_qbfTotalCost`. -/
theorem completionQBF_exp_lb_forallExpRes (n : Nat) (π : ForallExpResProof (completionQBF n)) :
    2 ^ n ≤ π.size := by
  cases n with
  | zero => exact π.one_le_size
  | succ m =>
      have htot := (completionQBF_cost_and_totalCost (n := m + 1) (Nat.succ_pos m)).2
      rw [← htot]; exact forallExpRes_size_ge_qbfTotalCost π

/-- **Multi-Universal Prefix-Parity QBF Family (`parityGadgetQBF n := qprefixParityPCNF n`):**
Closed `Σ_3` formula whose unique winning universal strategy computes running prefix parities
`z_i = x_0 ⊕ ⋯ ⊕ x_i`, attaining `qbfCost (parityGadgetQBF n) = 2 ^ n`. -/
abbrev parityGadgetQBF (n : Nat) : PCNF := qprefixParityPCNF n

/-- **Exact Semantic Cost of `parityGadgetQBF n` (`qbfCost = 2 ^ n` for `1 ≤ n`):** -/
theorem parityGadgetQBF_qbfCost_eq_two_pow {n : Nat} (hn : 1 ≤ n) :
    qbfCost (parityGadgetQBF n) = 2 ^ n := by
  let sp := qprefixParitySplit n
  obtain ⟨_, hqX, hqU, hqT, _⟩ := sigma3_var_props sp
  have hU_ne : sp.varsU ≠ [] := by
    intro h; have := congrArg List.length h; simp [sp, qprefixParitySplit] at this; omega
  have hub : univBlocks (parityGadgetQBF n).qprefix = [sp.varsU] := univBlocks_sigma3 sp hU_ne
  have hle : qbfCost (parityGadgetQBF n) ≤ 2 ^ n := by
    have h := qbfCost_le_two_pow_of_single_block hub
    simpa only [sp, qprefixParitySplit, List.length_map, List.length_range] using h
  have hpre_vars : prefixVars (qprefixParityPCNF n).qprefix = List.range (4 * n) := by
    dsimp only [qprefixParityPCNF, prefixVars]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
    rw [range_append_shift_shf n n, show n + n = 2 * n by omega,
      range_append_shift_shf (2 * n) (2 * n), show 2 * n + 2 * n = 4 * n by omega]
  have huniq : ∀ (S : UnivStrategy (parityGadgetQBF n)), S.falsifies →
      ∀ (e : QAssign) (i : Nat), i < n →
        S.resp (n + i) e = parityWord ((List.range (i + 1)).map e) := by
    intro S hS e i hi
    by_contra hne
    let e' : QAssign := fun v =>
      if v < n then e v
      else if 2 * n ≤ v ∧ v < 3 * n then parityWord ((List.range (v - 2 * n + 1)).map e)
      else if 3 * n ≤ v ∧ v < 4 * n then
        !(S.resp (v - 2 * n) e == parityWord ((List.range (v - 3 * n + 1)).map e))
      else false
    have hag_u : ∀ k < n, S.resp (n + k) e' = S.resp (n + k) e := by
      intro k hk
      have hqu := (hqU (n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1
      refine S.respects_prefix (n + k) hqu e' e fun x hqx hlt => ?_
      dsimp only [parityGadgetQBF] at hqx hlt
      have hx_lt : x < 4 * n :=
        List.mem_range.mp (hpre_vars ▸ mem_vars_of_quantOf_eq_some hqx)
      have hl1 := levelOf_of_prefixVars_range_shf hpre_vars hx_lt
      have hl2 := levelOf_of_prefixVars_range_shf hpre_vars (by omega : n + k < 4 * n)
      have hx_n : x < n := by
        by_contra hge
        have hx_in : x ∈ sp.varsU := List.mem_map.mpr ⟨x - n, List.mem_range.mpr (by omega), by omega⟩
        have := (hqU x hx_in).1; rw [this] at hqx; cases hqx
      dsimp only [e']; simp only [hx_n, ↓reduceIte]
    let A := S.playAssign e'
    have hA_X : ∀ k < n, A k = e k := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign, parityGadgetQBF]
      rw [hqX k (List.mem_range.mpr hk)]
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, e', hk]
    have hA_U : ∀ k < n, A (n + k) = S.resp (n + k) e := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign, parityGadgetQBF]
      rw [(hqU (n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)).1]
      simp only [beq_self_eq_true, ↓reduceIte]; exact hag_u k hk
    have hA_T : ∀ k < n, A (2 * n + k) = parityWord ((List.range (k + 1)).map e) := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign, parityGadgetQBF]
      rw [hqT (2 * n + k) (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)]
      have h1 : ¬(2 * n + k < n) := by omega
      have h2 : 2 * n ≤ 2 * n + k ∧ 2 * n + k < 3 * n := by omega
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, e', h1, h2, and_self, show 2 * n + k - 2 * n = k by omega]
    have hA_S : ∀ k < n, A (3 * n + k) =
        !(S.resp (n + k) e == parityWord ((List.range (k + 1)).map e)) := by
      intro k hk; dsimp only [A, UnivStrategy.playAssign, parityGadgetQBF]
      rw [hqT (3 * n + k) (List.mem_map.mpr ⟨n + k, List.mem_range.mpr (by omega), by omega⟩)]
      have h1 : ¬(3 * n + k < n) := by omega
      have h2 : ¬(2 * n ≤ 3 * n + k ∧ 3 * n + k < 3 * n) := by omega
      have h3 : 3 * n ≤ 3 * n + k ∧ 3 * n + k < 4 * n := by omega
      simp only [show (some Quant.exist == some Quant.univ) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, e', h1, h2, h3, and_self,
        show 3 * n + k - 2 * n = n + k by omega, show 3 * n + k - 3 * n = k by omega]
    have hmat : evalMatrix (parityGadgetQBF n).matrix A = true := by
      have hpar_succ : ∀ (f : QAssign) (k : Nat),
          parityWord ((List.range (k + 1)).map f) =
            xor (parityWord ((List.range k).map f)) (f k) := by
        intro f k
        rw [List.range_succ, List.map_append, List.map_singleton, parityWord_append,
          parityWord_cons, parityWord_nil, Bool.xor_false]
      have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
      dsimp only [parityGadgetQBF, qprefixParityPCNF, qprefixParityMatrix, xorChainClauses]
      simp only [hn0, Bool.false_eq_true, ↓reduceIte, evalMatrix_append, Bool.and_eq_true,
        evalMatrix_flatMap_eq_true, List.mem_range]
      refine ⟨⟨⟨?_, fun k hk => ?_⟩, fun k hk => ?_⟩, ?_⟩
      · simp only [eqGateClauses, evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        have h0 := hA_T 0 hn
        rw [Nat.add_zero, List.range_one, List.map_singleton, parityWord_cons, parityWord_nil,
          Bool.xor_false] at h0
        rw [h0, hA_X 0 hn]; cases e 0 <;> decide
      · simp only [xorGateClauses, evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
        have ht0 := hA_T k (by omega)
        have ht1 := hA_T (k + 1) (by omega)
        rw [show 2 * n + k + 1 = 2 * n + (k + 1) by omega, ht1, ht0, hA_X (k + 1) (by omega),
          hpar_succ e (k + 1)]
        cases parityWord ((List.range (k + 1)).map e) <;> cases e (k + 1) <;> decide
      · simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_U k hk, hA_T k hk, hA_S k hk]
        cases S.resp (n + k) e <;> cases parityWord ((List.range (k + 1)).map e) <;> decide
      · simp only [evalMatrix, List.all_cons, List.all_nil, Bool.and_true]
        refine (QClause.eval_eq_true_iff _ A).mpr ⟨⟨3 * n + i, true⟩,
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
        dsimp only [QLit.eval]; rw [hA_S i hi]
        cases h1 : S.resp (n + i) e <;> cases h2 : parityWord ((List.range (i + 1)).map e)
        · exact False.elim (hne (h1.trans h2.symm))
        · rfl
        · rfl
        · exact False.elim (hne (h1.trans h2.symm))
    have hf := hS e'
    change evalMatrix (parityGadgetQBF n).matrix A = false at hf
    rw [hmat] at hf; cases hf
  have hge : 2 ^ n ≤ qbfCost (parityGadgetQBF n) := by
    let inputs := (wordsOfLen n).map wordToQAssign
    let winU (e : QAssign) : List Bool := (List.range n).map fun k => parityWord ((List.range (k + 1)).map e)
    have hdist : ∀ i j : Fin inputs.length, i ≠ j →
        winU (inputs[i.val]'i.isLt) ≠ winU (inputs[j.val]'j.isLt) := by
      intro i j hij heq
      let ws := wordsOfLen n
      have hi : i.val < ws.length := by simpa [ws, inputs] using i.isLt
      have hj : j.val < ws.length := by simpa [ws, inputs] using j.isLt
      simp only [inputs, List.getElem_map, winU] at heq
      have hpar_eq : ∀ k < n, parityWord ((List.range (k + 1)).map (wordToQAssign (ws[i.val]'hi))) =
          parityWord ((List.range (k + 1)).map (wordToQAssign (ws[j.val]'hj))) := by
        intro k hk
        have hget := congrArg (fun l : List Bool => l[k]?) heq
        simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hget
        exact hget
      have hpar_succ : ∀ (f : QAssign) (k : Nat),
          parityWord ((List.range (k + 1)).map f) =
            xor (parityWord ((List.range k).map f)) (f k) := by
        intro f k
        rw [List.range_succ, List.map_append, List.map_singleton, parityWord_append,
          parityWord_cons, parityWord_nil, Bool.xor_false]
      have hbit : ∀ k < n, wordToQAssign (ws[i.val]'hi) k = wordToQAssign (ws[j.val]'hj) k := by
        intro k hk
        cases k with
        | zero =>
            simpa only [Nat.zero_add, List.range_one, List.map_singleton, parityWord_cons,
              parityWord_nil, Bool.xor_false] using hpar_eq 0 hk
        | succ m =>
            have h1 := hpar_eq (m + 1) hk
            have h0 := hpar_eq m (by omega)
            rw [hpar_succ (wordToQAssign (ws[i.val]'hi)) (m + 1),
              hpar_succ (wordToQAssign (ws[j.val]'hj)) (m + 1), h0] at h1
            cases hp : parityWord ((List.range (m + 1)).map (wordToQAssign (ws[j.val]'hj))) <;>
              cases hb1 : wordToQAssign (ws[i.val]'hi) (m + 1) <;>
              cases hb2 : wordToQAssign (ws[j.val]'hj) (m + 1) <;>
              rw [hp, hb1, hb2] at h1 <;> first | rfl | cases h1
      have hw : ws[i.val]'hi = ws[j.val]'hj := by
        rw [← map_wordToQAssign_full (List.getElem_mem hi), ← map_wordToQAssign_full (List.getElem_mem hj)]
        exact List.map_congr_left fun k hk => hbit k (List.mem_range.mp hk)
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp hw))
    have h := (qbfCost_mono_of_unique_response (qprefixParity_false n) (hub ▸ List.mem_cons_self)
      inputs winU (fun S hS e _ => by
        dsimp only [strategyBlockResponse, sp, qprefixParitySplit, winU]
        rw [List.map_map]
        exact List.map_congr_left fun k hk => huniq S hS e k (List.mem_range.mp hk)) hdist).2
    simpa only [inputs, List.length_map, wordsOfLen_length] using h
  exact Nat.le_antisymm hle hge

/-- **Purely Semantic `2 ^ n` Lower Bounds for `Q-Res`, `QU-Res`, `∀Exp+Res`, and `Tree-∀Exp+Res`
on `parityGadgetQBF n`:** -/
theorem parityGadgetQBF_exp_lb_qRes_quRes_expRes (n : Nat) :
    (∀ π : QResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : QUResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : ForallExpResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) ∧
    (∀ π : TreeForallExpResProof (parityGadgetQBF n), 2 ^ n ≤ π.size) := by
  cases n with
  | zero => exact ⟨fun π => π.one_le_size, fun π => π.one_le_size,
      fun π => π.one_le_size, fun π => by
        have h := π.toForallExpRes.one_le_size
        rwa [treeForallExpRes_embeds_in_forallExpRes] at h⟩
  | succ m =>
      have hcost := parityGadgetQBF_qbfCost_eq_two_pow (n := m + 1) (Nat.succ_pos m)
      exact ⟨fun π => by rw [← hcost]; exact qRes_size_ge_qbfCost π,
        fun π => by rw [← hcost]; exact quRes_size_ge_qbfCost π,
        fun π => by rw [← hcost]; exact forallExpRes_size_ge_qbfCost π,
        fun π => by rw [← hcost]; exact (treeForallExpRes_size_ge_qbfCost π).1⟩

/-- **Constant Semantic Cost Contrast on `QParity_n` (`qparity_qbfCost_eq_two`):**
For every `1 ≤ n`, `qbfCost (qparityPCNF n) = 2` (and `qbfTotalCost (qparityPCNF n) = 2`), because
`qparityPCNF n` has a single universal variable `z = n` forced to compute `parityWord x`. Thus BBH
semantic cost is constant `2` on `QParity_n`, proving that `QParity_n`'s superpolynomial hardness
for `Q-Res`, `QU-Res`, and `AC⁰-Frege + ∀-red` stems strictly from `PARITY ∉ AC⁰` strategy circuit
complexity rather than semantic response-range size. -/
theorem qparity_qbfCost_eq_two {n : Nat} (hn : 1 ≤ n) :
    qbfCost (qparityPCNF n) = 2 ∧ qbfTotalCost (qparityPCNF n) = 2 := by
  let sp : Sigma3Split (qparityPCNF n) := {
    varsX := List.range n
    varsU := [n]
    varsT := (List.range n).map (n + 1 + ·)
    qprefix_eq := by
      dsimp only [qparityPCNF, qparityPrefix, embedExistentialPrefix]
      simp [List.map_map, Function.comp_def]
  }
  have hU_ne : sp.varsU ≠ [] := List.cons_ne_nil n []
  have hub : univBlocks (qparityPCNF n).qprefix = [[n]] :=
    univBlocks_sigma3 sp hU_ne
  have huv : univVars (qparityPCNF n).qprefix = [n] := univVars_sigma3_shf sp
  have hle_tot : qbfTotalCost (qparityPCNF n) ≤ 2 := by
    have h := qbfTotalCost_le_two_pow_univVars (qparityPCNF n)
    simpa only [huv, List.length_singleton, Nat.pow_one] using h
  have hge_cost : 2 ≤ qbfCost (qparityPCNF n) := by
    let w0 : List Bool := List.replicate n false
    let w1 : List Bool := true :: List.replicate (n - 1) false
    have hw0_mem : w0 ∈ wordsOfLen n := (mem_wordsOfLen_iff n w0).mpr (List.length_replicate)
    have hw1_mem : w1 ∈ wordsOfLen n :=
      (mem_wordsOfLen_iff n w1).mpr (by simp [w1]; omega)
    have hpar_rep : ∀ k, parityWord (List.replicate k false) = false := by
      intro k; induction k with
      | zero => rfl
      | succ j ih => rw [List.replicate_succ, parityWord_cons, ih]; rfl
    have hpar0 : parityWord w0 = false := hpar_rep n
    have hpar1 : parityWord w1 = true := by
      dsimp only [w1]; rw [parityWord_cons, hpar_rep]; rfl
    let inputs : List QAssign := [wordToQAssign w0, wordToQAssign w1]
    have h := (qbfCost_mono_of_unique_response (qparity_false n) (hub ▸ List.mem_cons_self)
      inputs (fun e => [parityWord ((List.range n).map e)])
      (fun S hS e he => by
        simp only [strategyBlockResponse, List.map_cons, List.map_nil]
        simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [qparity_unique_winning_strategy hn S hS w0 hw0_mem, map_wordToQAssign_full hw0_mem]
        · rw [qparity_unique_winning_strategy hn S hS w1 hw1_mem, map_wordToQAssign_full hw1_mem])
      (fun i j hij heq => by
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        dsimp only [inputs, List.length_cons, List.length_nil] at hiv hjv
        have hcases : (iv = 0 ∧ jv = 1) ∨ (iv = 1 ∧ jv = 0) := by
          have : iv ≠ jv := fun h => hij (Fin.ext h); omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp only [inputs, List.getElem_cons_zero, List.getElem_cons_succ,
            map_wordToQAssign_full hw0_mem, map_wordToQAssign_full hw1_mem, hpar0, hpar1] at heq;
           cases heq))).2
    exact h
  have hle_c_t := qbfCost_le_qbfTotalCost (qparityPCNF n)
  exact ⟨by omega, by omega⟩

end PNP.QBFSemanticHardFamilies

