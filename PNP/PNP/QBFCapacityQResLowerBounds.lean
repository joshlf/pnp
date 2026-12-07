/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFCostAndCapacityCore
import PNP.LongDistanceQResCore
import PNP.IRMCalcCore

/-!
# Beyersdorff–Blinkhorn–Hinde Semantic Capacity Lower Bounds (`PNP.QBFCapacityQResLowerBounds`)

This module proves the semantic cost–capacity lower bounds of Olaf Beyersdorff, Joshua Blinkhorn,
and Luke Hinde (*STACS 2018* / *Log. Methods Comput. Sci. (LMCS)* 15(1):13, 2019,
DOI `10.23638/LMCS-15(1:13)2019`) and Beyersdorff, Blinkhorn, and Meena Mahajan
(*STACS 2019* / *TOCT*) across `Q-Res`, `QU-Res`, `∀Exp+Res`, `Tree-∀Exp+Res`, `Π_2` `IR-calc`,
and star-width-bounded `Σ_3` `LD-Q-Res`.

## Prior-Art Context

Propositional resolution and QBF syntax infrastructure in Lean 4 appears in
`cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/*`,
`Logics/Propositional/QBF/*`), and our underlying QBF calculi follow Beyersdorff–Chew–Janota
(*ACM Trans. Comput. Theory (TOCT)* 11(4):26, 2019, DOI `10.1145/3352155`) in
`PNP.QBFProofComplexityCore`, `PNP.LongDistanceQResCore`, and `PNP.IRMCalcCore`.
Building directly on `PNP.QBFCostAndCapacityCore`, this module proves purely semantic proof-size
lower bounds with zero circuit lower bounds or pigeonhole reductions:

1. **Block-Monotone Strategy Extraction & Capacity = `1` for `Q-Res` and `QU-Res`:**
   For *any* closed `PCNF` `Φ` with arbitrary quantifier alternation, `extractBBHQUResStrategy π`
   selects at each universal quantifier block `U_k` the earliest pure-false clause `C_{m_k}` in `π`,
   enforcing a monotonically non-increasing chain `m_1 ≥ m_2 ≥ ⋯ ≥ m_r` that certifies winningness
   while emitting at most `1` response vector per proof clause:
   - `quRes_size_ge_qbfCost`: `qbfCost Φ ≤ π.size` for every `π : QUResProof Φ`.
   - `qRes_size_ge_qbfCost`: `qbfCost Φ ≤ π.size` for every `π : QResProof Φ`.
2. **Active-Instantiation Component Capacity for `∀Exp+Res` and `Tree-∀Exp+Res`:**
   For *any* closed `PCNF` `Φ` with arbitrary quantifier alternation, `extractBBHForallExpStrategy π`
   filters `extractActiveInstantiations π` block-by-block into variable-disjoint unsatisfiable
   components, emitting only joint universal tuples already present in the `≤ π.size` active
   instantiations:
   - `forallExpRes_size_ge_qbfTotalCost`: `qbfTotalCost Φ ≤ π.size`.
   - `forallExpRes_size_ge_qbfCost`: `qbfCost Φ ≤ π.size`.
   - `treeForallExpRes_size_ge_qbfCost`: `qbfCost Φ ≤ π.size`.
3. **Bounded-Block `IR-calc` Capacity (`irCalc_pi2_size_ge_qbfCost`):**
   Every `IRCalcProof Φ` on any `Π_2` formula satisfies `qbfCost Φ ≤ qbfTotalCost Φ ≤ π.size`.
4. **`LD-Q-Res` Merged-Literal Star-Width Capacity (`ldQRes_sigma3_star_capacity_bound`):**
   On any `Σ_3` formula (`sp : Sigma3Split Φ`), every clause `C` in an `LDQResProof Φ` has
   response capacity at most `2 ^ ldStarCount sp.varsU C`, yielding
   `qbfCost Φ ≤ π.size * 2 ^ ldMaxStarWidth sp.varsU π.steps` (and `qbfCost Φ ≤ π.size` when
   star-free).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

namespace PNP.QBFCapacityQResLowerBounds

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.LongDistanceQResCore
open PNP.IRMCalcCore
open PNP.QBFCostAndCapacityCore

private theorem find?_congr_bbh {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.find?, h a List.mem_cons_self]
      cases q a <;> simp only [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem all_congr_bbh {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem any_congr_bbh {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.any_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-! ## Section 1: Prefix-Block Position Lemmas and Block Assignment Updates -/

/-- Update assignment `cur` simultaneously on all variables in `vs` using values from `vals`. -/
def updateAssignBlock (cur : QAssign) (vs : List Nat) (vals : QAssign) : QAssign :=
  fun v => if decide (v ∈ vs) then vals v else cur v

/-- Reading `v ∈ vs` from `updateAssignBlock cur vs vals` returns `vals v`. -/
@[simp] theorem updateAssignBlock_mem (cur : QAssign) {vs : List Nat} (vals : QAssign)
    {v : Nat} (hv : v ∈ vs) : updateAssignBlock cur vs vals v = vals v := by
  simp only [updateAssignBlock, decide_eq_true hv, ↓reduceIte]

/-- Reading `v ∉ vs` from `updateAssignBlock cur vs vals` returns `cur v`. -/
@[simp] theorem updateAssignBlock_not_mem (cur : QAssign) {vs : List Nat} (vals : QAssign)
    {v : Nat} (hv : v ∉ vs) : updateAssignBlock cur vs vals v = cur v := by
  simp only [updateAssignBlock, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte]

private theorem prefixVars_map_const_eq (q : Quant) (vs : List Nat) :
    prefixVars (vs.map (q, ·)) = vs := by
  simp only [prefixVars, List.map_map]; exact List.map_id'' (fun _ => rfl) vs

private theorem split_block_props {PFull P₁ : Prefix} (hnd : (prefixVars PFull).Nodup)
    {q : Quant} {vs : List Nat} {rest : List (Quant × List Nat)}
    (heq : PFull = P₁ ++ blocksToPrefix ((q, vs) :: rest)) :
    let P₁' := P₁ ++ vs.map (q, ·)
    PFull = P₁' ++ blocksToPrefix rest ∧
    P₁'.length = P₁.length + vs.length ∧
    (∀ v ∈ vs, v ∉ prefixVars P₁ ∧ v ∉ prefixVars (blocksToPrefix rest) ∧
      quantOf PFull v = some q ∧ P₁.length ≤ levelOf PFull v ∧
      levelOf PFull v < P₁.length + vs.length) ∧
    (∀ v ∈ prefixVars P₁, levelOf PFull v < P₁.length ∧ v ∉ vs ∧
      v ∉ prefixVars (blocksToPrefix rest)) ∧
    (∀ v ∈ prefixVars (blocksToPrefix rest),
      P₁.length + vs.length ≤ levelOf PFull v ∧ v ∉ vs ∧ v ∉ prefixVars P₁) ∧
    (∀ v, levelOf PFull v < P₁.length → v ∈ prefixVars P₁) ∧
    (∀ v, levelOf PFull v < P₁.length + vs.length → v ∈ prefixVars P₁ ∨ v ∈ vs) := by
  have hflat : blocksToPrefix ((q, vs) :: rest) = vs.map (q, ·) ++ blocksToPrefix rest := rfl
  have heq' : PFull = (P₁ ++ vs.map (q, ·)) ++ blocksToPrefix rest := by
    rw [heq, hflat, List.append_assoc]
  have hnd_split : ((prefixVars P₁ ++ vs) ++ prefixVars (blocksToPrefix rest)).Nodup := by
    rw [heq'] at hnd
    simpa only [prefixVars, List.map_append, List.map_map, Function.comp_def, List.map_id'] using hnd
  obtain ⟨hnd_p1vs, _, hdis_rest⟩ := List.nodup_append.mp hnd_split
  obtain ⟨_, _, hdis_p1vs⟩ := List.nodup_append.mp hnd_p1vs
  have hp1'_vars : prefixVars (P₁ ++ vs.map (q, ·)) = prefixVars P₁ ++ vs := by
    simp only [prefixVars, List.map_append, List.map_map, Function.comp_def, List.map_id']
  have hp1'_len : (P₁ ++ vs.map (q, ·)).length = P₁.length + vs.length := by
    simp only [List.length_append, List.length_map]
  refine ⟨heq', hp1'_len, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv_not_p1 : v ∉ prefixVars P₁ := fun h => hdis_p1vs v h v hv rfl
    have hv_not_rest : v ∉ prefixVars (blocksToPrefix rest) :=
      fun h => hdis_rest v (List.mem_append_right _ hv) v h rfl
    have hv_in_p1' : v ∈ prefixVars (P₁ ++ vs.map (q, ·)) := by
      rw [hp1'_vars]; exact List.mem_append_right _ hv
    have hqv : quantOf PFull v = some q := by
      rw [heq', quantOf_append_left hv_in_p1', quantOf_append_right hv_not_p1]
      exact quantOf_map_const q vs hv
    have hge : P₁.length ≤ levelOf PFull v := by
      rw [heq, levelOf_append_right hv_not_p1]; omega
    have hlt : levelOf PFull v < P₁.length + vs.length := by
      rw [heq', levelOf_append_left hv_in_p1', ← hp1'_len]
      exact levelOf_lt_length_iff_mem_vars.mpr hv_in_p1'
    exact ⟨hv_not_p1, hv_not_rest, hqv, hge, hlt⟩
  · intro v hv
    have hlt : levelOf PFull v < P₁.length := by
      rw [heq, levelOf_append_left hv]
      exact levelOf_lt_length_iff_mem_vars.mpr hv
    have hv_not_vs : v ∉ vs := fun h => hdis_p1vs v hv v h rfl
    have hv_not_rest : v ∉ prefixVars (blocksToPrefix rest) :=
      fun h => hdis_rest v (List.mem_append_left _ hv) v h rfl
    exact ⟨hlt, hv_not_vs, hv_not_rest⟩
  · intro v hv
    have hv_not_p1' : v ∉ prefixVars (P₁ ++ vs.map (q, ·)) := by
      rw [hp1'_vars]; intro hm; exact hdis_rest v hm v hv rfl
    have hge : P₁.length + vs.length ≤ levelOf PFull v := by
      rw [heq', levelOf_append_right hv_not_p1', hp1'_len]; omega
    have hv_not_vs : v ∉ vs := fun h => hv_not_p1' (by rw [hp1'_vars]; exact List.mem_append_right _ h)
    have hv_not_p1 : v ∉ prefixVars P₁ :=
      fun h => hv_not_p1' (by rw [hp1'_vars]; exact List.mem_append_left _ h)
    exact ⟨hge, hv_not_vs, hv_not_p1⟩
  · intro v hlt
    by_contra hnin
    have hge : P₁.length ≤ levelOf PFull v := by rw [heq, levelOf_append_right hnin]; omega
    omega
  · intro v hlt
    by_contra hnin
    have hnin' : v ∉ prefixVars (P₁ ++ vs.map (q, ·)) := by
      rw [hp1'_vars, List.mem_append]; exact hnin
    have hge : P₁.length + vs.length ≤ levelOf PFull v := by
      rw [heq', levelOf_append_right hnin', hp1'_len]; omega
    omega

private theorem exists_min_true_bbh : ∀ (p : Nat → Bool) (k : Nat), p k = true →
    ∃ m ≤ k, p m = true ∧ ∀ j < m, p j = false
  | _, 0, h0 => ⟨0, Nat.le_refl 0, h0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | p, k + 1, hk1 => by
      cases hp0 : p 0 with
      | true => exact ⟨0, Nat.zero_le _, hp0, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | false =>
          obtain ⟨m, hm_le, hpm, hmin⟩ := exists_min_true_bbh (fun i => p (i + 1)) k hk1
          refine ⟨m + 1, Nat.succ_le_succ hm_le, hpm, fun j hj => ?_⟩
          cases j with
          | zero => exact hp0
          | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj)

/-! ## Section 2: Clause-Level Response Capacity & BBH Lower Bounds for `Q-Res` and `QU-Res` -/

/-- Canonical universal response vector extracted from a single clause `c` on block `U`:
sets `u := false` if `⟨u, true⟩ ∈ c`, and `u := true` otherwise (falsifying all `U`-literals of
any non-tautological clause `c`). -/
def clauseBlockPattern (U : List Nat) (c : QClause) : List Bool :=
  U.map fun u => !decide (({ var := u, sign := true } : QLit) ∈ c)

/-- Clause-level universal response cover across all steps of a `Q-Res`/`QU-Res` derivation:
each proof clause contributes at most one distinct response pattern (`capacity = 1`). -/
def clauseResponseCapacity (U : List Nat) (steps : List QBFResStep) : List (List Bool) :=
  steps.map fun s => clauseBlockPattern U s.clause

/-- `clauseResponseCapacity U steps` has length equal to `steps.length`. -/
@[simp] theorem clauseResponseCapacity_length (U : List Nat) (steps : List QBFResStep) :
    (clauseResponseCapacity U steps).length = steps.length :=
  List.length_map _

/-- Check whether clause `c` has no existential literals at level `≥ minLev` and all its literals
strictly preceding `minLev` evaluate to `false` under `cur`. -/
def isBlockPureFalse (P : Prefix) (minLev : Nat) (cur : QAssign) (c : QClause) : Bool :=
  c.all fun l =>
    !(quantOf P l.var == some .exist && decide (minLev ≤ levelOf P l.var)) &&
    (if decide (levelOf P l.var < minLev) then !l.eval cur else true)

/-- Earliest step index `m < steps.length` whose clause satisfies `isBlockPureFalse P minLev cur`. -/
def firstPureFalseIdx (P : Prefix) (minLev : Nat) (cur : QAssign) (steps : List QBFResStep) : Nat :=
  ((List.range steps.length).find? fun k =>
    isBlockPureFalse P minLev cur ((steps.getD k (.axiomClause [])).clause)).getD (steps.length - 1)

private theorem isBlockPureFalse_congr {P : Prefix} {minLev : Nat} {c : QClause}
    {cur₁ cur₂ : QAssign} (hag : ∀ v, levelOf P v < minLev → cur₁ v = cur₂ v) :
    isBlockPureFalse P minLev cur₁ c = isBlockPureFalse P minLev cur₂ c := by
  dsimp only [isBlockPureFalse]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.all_cons, ih]
      congr 1; congr 1
      by_cases hlt : levelOf P l.var < minLev
      · simp only [decide_eq_true hlt, ↓reduceIte, QLit.eval, hag l.var hlt]
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]

private theorem firstPureFalseIdx_spec {P : Prefix} {minLev : Nat} {cur : QAssign}
    {steps : List QBFResStep} {m₀ : Nat} (hm₀ : m₀ < steps.length)
    (hpf₀ : isBlockPureFalse P minLev cur (steps[m₀]'hm₀).clause = true) :
    let m := firstPureFalseIdx P minLev cur steps
    m < steps.length ∧
    m ≤ m₀ ∧
    isBlockPureFalse P minLev cur (steps[m]'(by
      dsimp only [m, firstPureFalseIdx]
      rcases hf : (List.range steps.length).find? _ with _ | k
      · simp only [Option.getD_none]; omega
      · exact List.mem_range.mp (List.mem_of_find?_eq_some hf))).clause = true ∧
    ∀ j (hj : j < m),
      isBlockPureFalse P minLev cur (steps[j]'(Nat.lt_trans hj (by
        dsimp only [m, firstPureFalseIdx]
        rcases hf : (List.range steps.length).find? _ with _ | k
        · simp only [Option.getD_none]; omega
        · exact List.mem_range.mp (List.mem_of_find?_eq_some hf)))).clause = false := by
  let pred : Nat → Bool := fun k =>
    isBlockPureFalse P minLev cur ((steps.getD k (.axiomClause [])).clause)
  have hm₀_pred : pred m₀ = true := by
    dsimp only [pred]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₀, Option.getD_some]
    exact hpf₀
  obtain ⟨mMin, hmMin_le, hmMin_true, hmMin_lt⟩ := exists_min_true_bbh pred m₀ hm₀_pred
  have hmMin_lt_len : mMin < steps.length := Nat.lt_of_le_of_lt hmMin_le hm₀
  have hfind_eq : (List.range steps.length).find? pred = some mMin := by
    have haux : ∀ (s len : Nat), s ≤ mMin → mMin < s + len →
        (∀ j, s ≤ j → j < mMin → pred j = false) →
        (List.range' s len).find? pred = some mMin := by
      intro s len; induction len generalizing s with
      | zero => intro _ hlt _; omega
      | succ len ih =>
          intro hs hlt hfalse
          dsimp only [List.range', List.find?]
          by_cases hsm : s = mMin
          · subst hsm; rw [hmMin_true]
          · rw [hfalse s (Nat.le_refl s) (by omega)]
            exact ih (s + 1) (by omega) (by omega) (fun j hj1 hj2 => hfalse j (by omega) hj2)
    rw [List.range_eq_range']
    exact haux 0 steps.length (Nat.zero_le mMin) (by omega) (fun j _ hj => hmMin_lt j hj)
  have hidx_eq : firstPureFalseIdx P minLev cur steps = mMin := by
    dsimp only [firstPureFalseIdx]; rw [hfind_eq]; rfl
  refine ⟨by rw [hidx_eq]; exact hmMin_lt_len, by rw [hidx_eq]; exact hmMin_le, ?_, ?_⟩
  · have hget : (steps.getD mMin (.axiomClause [])).clause = (steps[mMin]'hmMin_lt_len).clause := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmMin_lt_len, Option.getD_some]
    simpa only [hidx_eq, pred, hget] using hmMin_true
  · intro j hj
    have hj_m : j < mMin := by rwa [hidx_eq] at hj
    have hj_len : j < steps.length := Nat.lt_trans hj_m hmMin_lt_len
    have hget : (steps.getD j (.axiomClause [])).clause = (steps[j]'hj_len).clause := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len, Option.getD_some]
    have hf := hmMin_lt j hj_m
    simpa only [pred, hget] using hf

/-- Block-by-block BBH strategy runner over `prefixBlocks Φ.qprefix`: at each universal block
`(.univ, us)` starting at level `minLev`, selects the earliest pure-false step `m` and sets every
`u ∈ us` simultaneously via `clauseBlockPattern us C_m`. -/
def runBBHBlocksAux (PFull : Prefix) (steps : List QBFResStep) :
    Nat → List (Quant × List Nat) → QAssign → QAssign → QAssign
  | _, [], cur, _ => cur
  | minLev, (.exist, xs) :: rest, cur, e =>
      runBBHBlocksAux PFull steps (minLev + xs.length) rest (updateAssignBlock cur xs e) e
  | minLev, (.univ, us) :: rest, cur, e =>
      let m := firstPureFalseIdx PFull minLev cur steps
      let cM := (steps.getD m (.axiomClause [])).clause
      let αM : QAssign := fun u => !decide (({ var := u, sign := true } : QLit) ∈ cM)
      runBBHBlocksAux PFull steps (minLev + us.length) rest (updateAssignBlock cur us αM) e

private theorem runBBHBlocksAux_preserves_before (PFull : Prefix) (steps : List QBFResStep)
    (hnd : (prefixVars PFull).Nodup) :
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      PFull = P₁ ++ blocksToPrefix bs →
      ∀ (cur e : QAssign) (v : Nat), v ∈ prefixVars P₁ →
        runBBHBlocksAux PFull steps P₁.length bs cur e v = cur v := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _; rfl
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq cur e v hv
      obtain ⟨heq', hlen', _, hp1, _, _, _⟩ := split_block_props hnd heq
      have hv_not_vs : v ∉ vs := (hp1 v hv).2.1
      have hv_in_p1' : v ∈ prefixVars (P₁ ++ vs.map (q, ·)) := by
        simp only [prefixVars, List.map_append]; exact List.mem_append_left _ hv
      cases q with
      | exist =>
          dsimp only [runBBHBlocksAux]
          rw [← hlen', ih (P₁ ++ vs.map (Quant.exist, ·)) heq' _ e v hv_in_p1']
          exact updateAssignBlock_not_mem cur e hv_not_vs
      | univ =>
          dsimp only [runBBHBlocksAux]
          rw [← hlen', ih (P₁ ++ vs.map (Quant.univ, ·)) heq' _ e v hv_in_p1']
          exact updateAssignBlock_not_mem cur _ hv_not_vs

private theorem runBBHBlocksAux_congr_univ (PFull : Prefix) (steps : List QBFResStep)
    (hnd : (prefixVars PFull).Nodup) :
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      PFull = P₁ ++ blocksToPrefix bs →
      ∀ (cur₁ cur₂ e₁ e₂ : QAssign) (u : Nat),
        u ∈ prefixVars (blocksToPrefix bs) →
        quantOf PFull u = some .univ →
        (∀ v, levelOf PFull v < P₁.length → cur₁ v = cur₂ v) →
        AgreeBeforeExist PFull u e₁ e₂ →
        runBBHBlocksAux PFull steps P₁.length bs cur₁ e₁ u =
          runBBHBlocksAux PFull steps P₁.length bs cur₂ e₂ u := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ hu; cases hu
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq cur₁ cur₂ e₁ e₂ u hu hqu hcur hag
      obtain ⟨heq', hlen', hvs, hp1, hrest, hlt1, hlt2⟩ := split_block_props hnd heq
      have hvars_eq : prefixVars (blocksToPrefix ((q, vs) :: rest)) =
          vs ++ prefixVars (blocksToPrefix rest) := by
        simp only [blocksToPrefix, List.flatMap_cons, prefixVars, List.map_append,
          List.map_map, Function.comp_def, List.map_id']
      cases q with
      | exist =>
          have hu_not_vs : u ∉ vs := fun h => by
            have := (hvs u h).2.2.1; rw [hqu] at this; cases this
          have hu_rest : u ∈ prefixVars (blocksToPrefix rest) :=
            (List.mem_append.mp (hvars_eq ▸ hu)).resolve_left hu_not_vs
          have hu_ge : P₁.length + vs.length ≤ levelOf PFull u := (hrest u hu_rest).1
          dsimp only [runBBHBlocksAux]
          rw [← hlen']
          refine ih (P₁ ++ vs.map (Quant.exist, ·)) heq' _ _ e₁ e₂ u hu_rest hqu ?_ hag
          intro v hv_lt
          rw [hlen'] at hv_lt
          rcases hlt2 v hv_lt with hv1 | hv_vs
          · rw [updateAssignBlock_not_mem _ _ (hp1 v hv1).2.1,
              updateAssignBlock_not_mem _ _ (hp1 v hv1).2.1]
            exact hcur v (hp1 v hv1).1
          · rw [updateAssignBlock_mem _ _ hv_vs, updateAssignBlock_mem _ _ hv_vs]
            exact hag v (hvs v hv_vs).2.2.1 (Nat.lt_of_lt_of_le (hvs v hv_vs).2.2.2.2 hu_ge)
      | univ =>
          have hm_eq : firstPureFalseIdx PFull P₁.length cur₁ steps =
              firstPureFalseIdx PFull P₁.length cur₂ steps := by
            dsimp only [firstPureFalseIdx]
            congr 1
            refine find?_congr_bbh fun k _ => ?_
            exact isBlockPureFalse_congr hcur
          dsimp only [runBBHBlocksAux]
          rw [hm_eq]
          let m := firstPureFalseIdx PFull P₁.length cur₂ steps
          let αM : QAssign := fun w =>
            !decide (({ var := w, sign := true } : QLit) ∈ (steps.getD m (.axiomClause [])).clause)
          by_cases hu_vs : u ∈ vs
          · have hu_in_p1' : u ∈ prefixVars (P₁ ++ vs.map (Quant.univ, ·)) := by
              simp only [prefixVars, List.map_append, prefixVars_map_const_eq]
              exact List.mem_append_right _ hu_vs
            rw [← hlen',
              runBBHBlocksAux_preserves_before PFull steps hnd rest (P₁ ++ vs.map (Quant.univ, ·))
                heq' _ e₁ u hu_in_p1',
              runBBHBlocksAux_preserves_before PFull steps hnd rest (P₁ ++ vs.map (Quant.univ, ·))
                heq' _ e₂ u hu_in_p1',
              updateAssignBlock_mem _ _ hu_vs, updateAssignBlock_mem _ _ hu_vs]
          · have hu_rest : u ∈ prefixVars (blocksToPrefix rest) :=
              (List.mem_append.mp (hvars_eq ▸ hu)).resolve_left hu_vs
            rw [← hlen']
            refine ih (P₁ ++ vs.map (Quant.univ, ·)) heq' _ _ e₁ e₂ u hu_rest hqu ?_ hag
            intro v hv_lt
            rw [hlen'] at hv_lt
            rcases hlt2 v hv_lt with hv1 | hv_vs
            · rw [updateAssignBlock_not_mem _ _ (hp1 v hv1).2.1,
                updateAssignBlock_not_mem _ _ (hp1 v hv1).2.1]
              exact hcur v (hp1 v hv1).1
            · rw [updateAssignBlock_mem _ _ hv_vs, updateAssignBlock_mem _ _ hv_vs]

private theorem runBBHBlocksAux_exist_eq (PFull : Prefix) (steps : List QBFResStep)
    (hnd : (prefixVars PFull).Nodup) :
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      PFull = P₁ ++ blocksToPrefix bs →
      ∀ (cur e : QAssign) (x : Nat),
        x ∈ prefixVars (blocksToPrefix bs) →
        quantOf PFull x = some .exist →
        runBBHBlocksAux PFull steps P₁.length bs cur e x = e x := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ hx; cases hx
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq cur e x hx hqx
      obtain ⟨heq', hlen', hvs, _, _, _, _⟩ := split_block_props hnd heq
      have hvars_eq : prefixVars (blocksToPrefix ((q, vs) :: rest)) =
          vs ++ prefixVars (blocksToPrefix rest) := by
        simp only [blocksToPrefix, List.flatMap_cons, prefixVars, List.map_append,
          List.map_map, Function.comp_def, List.map_id']
      cases q with
      | exist =>
          dsimp only [runBBHBlocksAux]
          by_cases hx_vs : x ∈ vs
          · have hx_in_p1' : x ∈ prefixVars (P₁ ++ vs.map (Quant.exist, ·)) := by
              simp only [prefixVars, List.map_append, prefixVars_map_const_eq]
              exact List.mem_append_right _ hx_vs
            rw [← hlen',
              runBBHBlocksAux_preserves_before PFull steps hnd rest (P₁ ++ vs.map (Quant.exist, ·))
                heq' _ e x hx_in_p1',
              updateAssignBlock_mem _ _ hx_vs]
          · have hx_rest : x ∈ prefixVars (blocksToPrefix rest) :=
              (List.mem_append.mp (hvars_eq ▸ hx)).resolve_left hx_vs
            rw [← hlen']
            exact ih (P₁ ++ vs.map (Quant.exist, ·)) heq' _ e x hx_rest hqx
      | univ =>
          have hx_not_vs : x ∉ vs := fun h => by
            have := (hvs x h).2.2.1; rw [hqx] at this; cases this
          have hx_rest : x ∈ prefixVars (blocksToPrefix rest) :=
            (List.mem_append.mp (hvars_eq ▸ hx)).resolve_left hx_not_vs
          dsimp only [runBBHBlocksAux]
          rw [← hlen']
          exact ih (P₁ ++ vs.map (Quant.univ, ·)) heq' _ e x hx_rest hqx

/-- **BBH Block-Monotone `QU-Res` Strategy Extractor:**
Extracts a causal universal countermodel strategy whose block response on every universal block
`U ∈ univBlocks Φ.qprefix` is determined by a single proof clause (`capacity = 1`). -/
def extractBBHQUResStrategy {Φ : PCNF} (π : QUResProof Φ) : UnivStrategy Φ where
  resp u e := runBBHBlocksAux Φ.qprefix π.steps 0 (prefixBlocks Φ.qprefix) (fun _ => false) e u
  respects_prefix u hu e₁ e₂ hag :=
    runBBHBlocksAux_congr_univ Φ.qprefix π.steps Φ.wf_prefix (prefixBlocks Φ.qprefix) []
      (by simp [blocksToPrefix_prefixBlocks]) (fun _ => false) (fun _ => false) e₁ e₂ u
      (by rw [blocksToPrefix_prefixBlocks]; exact mem_vars_of_quantOf_eq_some hu) hu
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) hag

/-- **BBH Block-Monotone `Q-Res` Strategy Extractor:**
Delegates directly to `extractBBHQUResStrategy π.toQURes`. -/
def extractBBHQResStrategy {Φ : PCNF} (π : QResProof Φ) : UnivStrategy Φ :=
  extractBBHQUResStrategy π.toQURes

private theorem runBBHBlocksAux_block_pattern {Φ : PCNF} (π : QUResProof Φ) :
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      Φ.qprefix = P₁ ++ blocksToPrefix bs →
      ∀ (cur e : QAssign) (U : List Nat), (.univ, U) ∈ bs →
        ∃ (m : Nat) (hm : m < π.steps.length),
          U.map (runBBHBlocksAux Φ.qprefix π.steps P₁.length bs cur e) =
            clauseBlockPattern U (π.steps[m]'hm).clause := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ h; cases h
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq cur e U hU
      obtain ⟨heq', hlen', _, _, _, _, _⟩ := split_block_props Φ.wf_prefix heq
      rcases List.mem_cons.mp hU with hhead | htail
      · cases hhead
        let m := firstPureFalseIdx Φ.qprefix P₁.length cur π.steps
        have hpos : 0 < π.steps.length := π.one_le_size
        have hm_lt : m < π.steps.length := by
          dsimp only [m, firstPureFalseIdx]
          rcases hf : (List.range π.steps.length).find? _ with _ | k
          · simp only [Option.getD_none]; omega
          · exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
        refine ⟨m, hm_lt, ?_⟩
        dsimp only [runBBHBlocksAux, clauseBlockPattern]
        refine List.map_congr_left fun u hu => ?_
        have hu_in_p1' : u ∈ prefixVars (P₁ ++ vs.map (Quant.univ, ·)) := by
          simp only [prefixVars, List.map_append, prefixVars_map_const_eq]
          exact List.mem_append_right _ hu
        rw [← hlen',
          runBBHBlocksAux_preserves_before Φ.qprefix π.steps Φ.wf_prefix rest
            (P₁ ++ vs.map (Quant.univ, ·)) heq' _ e u hu_in_p1',
          updateAssignBlock_mem _ _ hu]
        have hget : (π.steps.getD m (.axiomClause [])).clause = (π.steps[m]'hm_lt).clause := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
        dsimp only [m] at hget ⊢
        rw [hget]
      · cases q with
        | exist =>
            dsimp only [runBBHBlocksAux]
            rw [← hlen']
            exact ih (P₁ ++ vs.map (Quant.exist, ·)) heq' _ e U htail
        | univ =>
            dsimp only [runBBHBlocksAux]
            rw [← hlen']
            exact ih (P₁ ++ vs.map (Quant.univ, ·)) heq' _ e U htail

/-- Every universal-block response of `extractBBHQUResStrategy π` lies in
`clauseResponseCapacity U π.steps` (size `π.size`). -/
theorem extractBBHQUResStrategy_block_mem {Φ : PCNF} (π : QUResProof Φ)
    {U : List Nat} (hU : U ∈ univBlocks Φ.qprefix) (e : QAssign) :
    strategyBlockResponse (extractBBHQUResStrategy π) U e ∈ clauseResponseCapacity U π.steps := by
  obtain ⟨⟨q, vs⟩, hb, hsome⟩ := List.mem_filterMap.mp hU
  cases q with
  | exist => simp at hsome
  | univ =>
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      obtain ⟨m, hm_lt, hm_eq⟩ := runBBHBlocksAux_block_pattern π (prefixBlocks Φ.qprefix) []
        (by simp [blocksToPrefix_prefixBlocks]) (fun _ => false) e vs hb
      have hresp : strategyBlockResponse (extractBBHQUResStrategy π) vs e =
          clauseBlockPattern vs (π.steps[m]'hm_lt).clause := hm_eq
      rw [hresp]
      exact List.mem_map.mpr ⟨π.steps[m]'hm_lt, List.getElem_mem hm_lt, rfl⟩

/-- Every universal block cost of `extractBBHQUResStrategy π` is at most `π.size`. -/
theorem extractBBHQUResStrategy_cost_le {Φ : PCNF} (π : QUResProof Φ) :
    strategyCost Φ (extractBBHQUResStrategy π) ≤ π.size := by
  refine strategyCost_le_of_all_blocks _ fun U hU => ?_
  have hle := strategyBlockCost_le_of_cover (extractBBHQUResStrategy π)
    (fun u hu => mem_univBlocks_quantOf Φ.wf_prefix hU hu)
    (extractBBHQUResStrategy_block_mem π hU)
  simpa only [clauseResponseCapacity_length, QUResProof.size] using hle

private theorem runBBHBlocksAux_chain_inv {Φ : PCNF} (π : QUResProof Φ) (e : QAssign) :
    let a := runBBHBlocksAux Φ.qprefix π.steps 0 (prefixBlocks Φ.qprefix) (fun _ => false) e
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      Φ.qprefix = P₁ ++ blocksToPrefix bs →
      ∀ (cur : QAssign),
        (∀ v ∈ prefixVars P₁, cur v = a v) →
        (∀ v ∈ prefixVars (blocksToPrefix bs),
          runBBHBlocksAux Φ.qprefix π.steps P₁.length bs cur e v = a v) →
        ∀ (mPrev : Nat) (hmPrev : mPrev < π.steps.length),
          isBlockPureFalse Φ.qprefix P₁.length cur (π.steps[mPrev]'hmPrev).clause = true →
          ∃ mEnd ≤ mPrev,
            ∃ hmEnd : mEnd < π.steps.length,
              QClause.eval (π.steps[mEnd]'hmEnd).clause a = false ∧
              ∀ (u₀ : Nat) (j : Nat) (hj : j < mEnd),
                u₀ ∈ prefixVars (blocksToPrefix bs) →
                quantOf Φ.qprefix u₀ = some .univ →
                ∃ (blkMin : Nat),
                  blkMin ≤ levelOf Φ.qprefix u₀ ∧
                  (∀ x, quantOf Φ.qprefix x = some .exist →
                    levelOf Φ.qprefix x < levelOf Φ.qprefix u₀ → levelOf Φ.qprefix x < blkMin) ∧
                  isBlockPureFalse Φ.qprefix blkMin a (π.steps[j]'(Nat.lt_trans hj hmEnd)).clause =
                    false := by
  intro a bs
  have hsteps := qbfStepsValid_indexed (prev := []) (fun _ h => by cases h) π.valid
  simp only [List.nil_append] at hsteps
  induction bs with
  | nil =>
      intro P₁ heq cur hcur _ mPrev hmPrev hpf
      refine ⟨mPrev, Nat.le_refl _, hmPrev, ?_, fun _ _ _ hu => by cases hu⟩
      have hlen_full : P₁.length = Φ.qprefix.length := by
        rw [heq, blocksToPrefix, List.flatMap_nil, List.append_nil]
      refine (QClause.eval_eq_false_iff _ a).mpr fun l hl => ?_
      have hl_mem := (hsteps mPrev hmPrev).2.2 l hl
      have hl_lt : levelOf Φ.qprefix l.var < P₁.length := by
        rw [hlen_full]; exact levelOf_lt_length_iff_mem_vars.mpr hl_mem
      have hl_p1 : l.var ∈ prefixVars P₁ := by
        rw [heq, blocksToPrefix, List.flatMap_nil, List.append_nil] at hl_mem; exact hl_mem
      have hpf_l := List.all_eq_true.mp hpf l hl
      simp only [decide_eq_true hl_lt, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hpf_l
      dsimp only [QLit.eval] at hpf_l ⊢
      rw [← hcur l.var hl_p1]; exact hpf_l.2
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq cur hcur htrace mPrev hmPrev hpf
      obtain ⟨heq', hlen', hvs, hp1, hrest, hlt1, hlt2⟩ := split_block_props Φ.wf_prefix heq
      have hvars_eq : prefixVars (blocksToPrefix ((q, vs) :: rest)) =
          vs ++ prefixVars (blocksToPrefix rest) := by
        simp only [blocksToPrefix, List.flatMap_cons, prefixVars, List.map_append,
          List.map_map, Function.comp_def, List.map_id']
      cases q with
      | exist =>
          let cur' := updateAssignBlock cur vs e
          have hcur' : ∀ v ∈ prefixVars (P₁ ++ vs.map (Quant.exist, ·)), cur' v = a v := by
            intro v hv
            simp only [prefixVars, List.map_append, prefixVars_map_const_eq, List.mem_append] at hv
            rcases hv with hv1 | hv_vs
            · dsimp only [cur']
              rw [updateAssignBlock_not_mem _ _ (hp1 v hv1).2.1]; exact hcur v hv1
            · dsimp only [cur']
              rw [updateAssignBlock_mem _ _ hv_vs]
              have hv_bs : v ∈ prefixVars (blocksToPrefix ((Quant.exist, vs) :: rest)) := by
                rw [hvars_eq]; exact List.mem_append_left _ hv_vs
              have hv_eq := htrace v hv_bs
              dsimp only [runBBHBlocksAux] at hv_eq
              rw [← hlen',
                runBBHBlocksAux_preserves_before Φ.qprefix π.steps Φ.wf_prefix rest
                  (P₁ ++ vs.map (Quant.exist, ·)) heq' cur' e v
                  (by simp only [prefixVars, List.map_append, prefixVars_map_const_eq];
                      exact List.mem_append_right _ hv_vs)] at hv_eq
              dsimp only [cur'] at hv_eq
              rwa [updateAssignBlock_mem _ _ hv_vs] at hv_eq
          have htrace' : ∀ v ∈ prefixVars (blocksToPrefix rest),
              runBBHBlocksAux Φ.qprefix π.steps (P₁ ++ vs.map (Quant.exist, ·)).length rest cur' e v =
                a v := by
            intro v hv
            have hv_bs : v ∈ prefixVars (blocksToPrefix ((Quant.exist, vs) :: rest)) := by
              rw [hvars_eq]; exact List.mem_append_right _ hv
            have h := htrace v hv_bs
            dsimp only [runBBHBlocksAux] at h
            rwa [← hlen'] at h
          have hpf' : isBlockPureFalse Φ.qprefix (P₁ ++ vs.map (Quant.exist, ·)).length cur'
              (π.steps[mPrev]'hmPrev).clause = true := by
            refine List.all_eq_true.mpr fun l hl => ?_
            have hpf_l := List.all_eq_true.mp hpf l hl
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpf_l ⊢
            obtain ⟨hno_ex, hlt_ev⟩ := hpf_l
            rw [hlen']
            refine ⟨?_, ?_⟩
            · cases hq_l : (quantOf Φ.qprefix l.var == some .exist) with
              | false => rfl
              | true =>
                  have hlt_p1 : levelOf Φ.qprefix l.var < P₁.length := by
                    rw [hq_l, Bool.true_and, decide_eq_false_iff_not] at hno_ex; omega
                  simp only [Bool.true_and, decide_eq_false (show ¬(P₁.length + vs.length ≤
                    levelOf Φ.qprefix l.var) by omega)]
            · by_cases hlt_new : levelOf Φ.qprefix l.var < P₁.length + vs.length
              · rcases hlt2 l.var hlt_new with hv1 | hv_vs
                · have hlt_old : levelOf Φ.qprefix l.var < P₁.length := (hp1 l.var hv1).1
                  simp only [decide_eq_true hlt_old, ↓reduceIte] at hlt_ev
                  simp only [decide_eq_true hlt_new, ↓reduceIte, QLit.eval, cur',
                    updateAssignBlock_not_mem _ _ (hp1 l.var hv1).2.1]
                  exact hlt_ev
                · exfalso
                  have hql_ex := (hvs l.var hv_vs).2.2.1
                  have hge_old := (hvs l.var hv_vs).2.2.2.1
                  rw [hql_ex] at hno_ex
                  simp only [beq_self_eq_true, decide_eq_true hge_old, Bool.and_self] at hno_ex
                  cases hno_ex
              · simp only [decide_eq_false hlt_new, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨mEnd, hmEnd_le, hmEnd_lt, hcl_f, hrest_blks⟩ :=
            ih (P₁ ++ vs.map (Quant.exist, ·)) heq' cur' hcur' htrace' mPrev hmPrev hpf'
          refine ⟨mEnd, hmEnd_le, hmEnd_lt, hcl_f, fun u₀ j hj hu₀ hqu₀ => ?_⟩
          have hu₀_not_vs : u₀ ∉ vs := fun h => by
            have := (hvs u₀ h).2.2.1; rw [hqu₀] at this; cases this
          have hu₀_rest : u₀ ∈ prefixVars (blocksToPrefix rest) :=
            (List.mem_append.mp (hvars_eq ▸ hu₀)).resolve_left hu₀_not_vs
          exact hrest_blks u₀ j hj hu₀_rest hqu₀
      | univ =>
          obtain ⟨hm_lt, hm_le, hm_pf, hm_min⟩ := firstPureFalseIdx_spec hmPrev hpf
          let m := firstPureFalseIdx Φ.qprefix P₁.length cur π.steps
          let cM := (π.steps[m]'hm_lt).clause
          let αM : QAssign := fun u => !decide (({ var := u, sign := true } : QLit) ∈ cM)
          have hget_m : (π.steps.getD m (.axiomClause [])).clause = cM := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
          let cur' := updateAssignBlock cur vs αM
          have hcur' : ∀ v ∈ prefixVars (P₁ ++ vs.map (Quant.univ, ·)), cur' v = a v := by
            intro v hv
            simp only [prefixVars, List.map_append, prefixVars_map_const_eq, List.mem_append] at hv
            rcases hv with hv1 | hv_vs
            · dsimp only [cur']
              rw [updateAssignBlock_not_mem _ _ (hp1 v hv1).2.1]; exact hcur v hv1
            · dsimp only [cur']
              rw [updateAssignBlock_mem _ _ hv_vs]
              have hv_bs : v ∈ prefixVars (blocksToPrefix ((Quant.univ, vs) :: rest)) := by
                rw [hvars_eq]; exact List.mem_append_left _ hv_vs
              have hv_eq := htrace v hv_bs
              dsimp only [runBBHBlocksAux] at hv_eq
              rw [hget_m] at hv_eq
              rw [← hlen',
                runBBHBlocksAux_preserves_before Φ.qprefix π.steps Φ.wf_prefix rest
                  (P₁ ++ vs.map (Quant.univ, ·)) heq' cur' e v
                  (by simp only [prefixVars, List.map_append, prefixVars_map_const_eq];
                      exact List.mem_append_right _ hv_vs)] at hv_eq
              dsimp only [cur'] at hv_eq
              rwa [updateAssignBlock_mem _ _ hv_vs] at hv_eq
          have htrace' : ∀ v ∈ prefixVars (blocksToPrefix rest),
              runBBHBlocksAux Φ.qprefix π.steps (P₁ ++ vs.map (Quant.univ, ·)).length rest cur' e v =
                a v := by
            intro v hv
            have hv_bs : v ∈ prefixVars (blocksToPrefix ((Quant.univ, vs) :: rest)) := by
              rw [hvars_eq]; exact List.mem_append_right _ hv
            have h := htrace v hv_bs
            dsimp only [runBBHBlocksAux] at h
            rw [hget_m] at h
            rwa [← hlen'] at h
          have hpf' : isBlockPureFalse Φ.qprefix (P₁ ++ vs.map (Quant.univ, ·)).length cur' cM = true := by
            refine List.all_eq_true.mpr fun l hl => ?_
            have hpf_l := List.all_eq_true.mp hm_pf l hl
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpf_l ⊢
            obtain ⟨hno_ex, hlt_ev⟩ := hpf_l
            rw [hlen']
            refine ⟨?_, ?_⟩
            · cases hq_l : (quantOf Φ.qprefix l.var == some .exist) with
              | false => rfl
              | true =>
                  have hlt_p1 : levelOf Φ.qprefix l.var < P₁.length := by
                    rw [hq_l, Bool.true_and, decide_eq_false_iff_not] at hno_ex; omega
                  simp only [Bool.true_and, decide_eq_false (show ¬(P₁.length + vs.length ≤
                    levelOf Φ.qprefix l.var) by omega)]
            · by_cases hlt_new : levelOf Φ.qprefix l.var < P₁.length + vs.length
              · rcases hlt2 l.var hlt_new with hv1 | hv_vs
                · have hlt_old : levelOf Φ.qprefix l.var < P₁.length := (hp1 l.var hv1).1
                  simp only [decide_eq_true hlt_old, ↓reduceIte] at hlt_ev
                  simp only [decide_eq_true hlt_new, ↓reduceIte, QLit.eval, cur',
                    updateAssignBlock_not_mem _ _ (hp1 l.var hv1).2.1]
                  exact hlt_ev
                · simp only [decide_eq_true hlt_new, ↓reduceIte, QLit.eval, cur',
                    updateAssignBlock_mem _ _ hv_vs, αM]
                  have hnt_m : isNonTaut cM = true := (hsteps m hm_lt).2.1
                  rcases l with ⟨lv, ls⟩
                  cases ls with
                  | true =>
                      simp only [decide_eq_true hl, Bool.not_true]; rfl
                  | false =>
                      have hnot_pos : ({ var := lv, sign := true } : QLit) ∉ cM :=
                        fun hpos => nonTaut_no_complementary hnt_m hpos hl
                      simp only [decide_eq_false hnot_pos, Bool.not_false]; rfl
              · simp only [decide_eq_false hlt_new, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨mEnd, hmEnd_le_m, hmEnd_lt, hcl_f, hrest_blks⟩ :=
            ih (P₁ ++ vs.map (Quant.univ, ·)) heq' cur' hcur' htrace' m hm_lt hpf'
          refine ⟨mEnd, Nat.le_trans hmEnd_le_m hm_le, hmEnd_lt, hcl_f, fun u₀ j hj hu₀ hqu₀ => ?_⟩
          by_cases hu₀_vs : u₀ ∈ vs
          · refine ⟨P₁.length, (hvs u₀ hu₀_vs).2.2.2.1, fun x hqx hlt_xu => ?_, ?_⟩
            · have hlt_sum : levelOf Φ.qprefix x < P₁.length + vs.length :=
                Nat.lt_trans hlt_xu (hvs u₀ hu₀_vs).2.2.2.2
              rcases hlt2 x hlt_sum with hx1 | hx_vs
              · exact (hp1 x hx1).1
              · exfalso; have := (hvs x hx_vs).2.2.1; rw [hqx] at this; cases this
            · have hj_m : j < m := Nat.lt_of_lt_of_le hj hmEnd_le_m
              have hmin_j := hm_min j hj_m
              rw [← isBlockPureFalse_congr (fun v hv => hcur v (hlt1 v hv))]
              exact hmin_j
          · have hu₀_rest : u₀ ∈ prefixVars (blocksToPrefix rest) :=
              (List.mem_append.mp (hvars_eq ▸ hu₀)).resolve_left hu₀_vs
            exact hrest_blks u₀ j hj hu₀_rest hqu₀

/-- **Soundness of BBH Block-Monotone Strategy Extraction for `QU-Res`:**
For every `π : QUResProof Φ` over arbitrary quantifier alternation, `extractBBHQUResStrategy π`
is a winning universal countermodel strategy falsifying `Φ`. -/
theorem extractBBHQUResStrategy_falsifies {Φ : PCNF} (π : QUResProof Φ) :
    (extractBBHQUResStrategy π).falsifies := by
  intro e
  let a := runBBHBlocksAux Φ.qprefix π.steps 0 (prefixBlocks Φ.qprefix) (fun _ => false) e
  have hplay_agree : ∀ v ∈ prefixVars Φ.qprefix, (extractBBHQUResStrategy π).playAssign e v = a v := by
    intro v hv
    dsimp only [UnivStrategy.playAssign]
    cases hq : quantOf Φ.qprefix v with
    | none => exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) hv)
    | some q =>
        cases q with
        | univ => simp only [beq_self_eq_true, ↓reduceIte]; rfl
        | exist =>
            simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            exact (runBBHBlocksAux_exist_eq Φ.qprefix π.steps Φ.wf_prefix (prefixBlocks Φ.qprefix) []
              (by simp [blocksToPrefix_prefixBlocks]) (fun _ => false) e v
              (by rw [blocksToPrefix_prefixBlocks]; exact hv) hq).symm
  rw [evalMatrix_congr (fun c hc l hl => hplay_agree l.var (Φ.wf_matrix c hc l hl))]
  have hsteps := qbfStepsValid_indexed (prev := []) (fun _ h => by cases h) π.valid
  simp only [List.nil_append] at hsteps
  have hS_pos : 0 < π.steps.length := π.one_le_size
  have hlast_lt : π.steps.length - 1 < π.steps.length := by omega
  have hlast_nil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
  have hpf0 : isBlockPureFalse Φ.qprefix 0 (fun _ => false)
      (π.steps[π.steps.length - 1]'hlast_lt).clause = true := by
    rw [hlast_nil]; rfl
  obtain ⟨mEnd, _, hmEnd_lt, hmEnd_f, hblk_min⟩ :=
    runBBHBlocksAux_chain_inv π e (prefixBlocks Φ.qprefix) []
      (by simp [blocksToPrefix_prefixBlocks]) (fun _ => false)
      (fun _ h => by cases h) (fun _ _ => rfl) (π.steps.length - 1) hlast_lt hpf0
  let p : Nat → Bool := fun k =>
    if hk : k < π.steps.length then !QClause.eval (π.steps[k]'hk).clause a else false
  have hp_end : p mEnd = true := by
    dsimp only [p]
    split
    · rw [hmEnd_f]; rfl
    · contradiction
  obtain ⟨m, hm_le, hpm, hm_first⟩ := exists_min_true_bbh p mEnd hp_end
  have hm_lt : m < π.steps.length := Nat.lt_of_le_of_lt hm_le hmEnd_lt
  have hcm_f : QClause.eval (π.steps[m]'hm_lt).clause a = false := by
    simp only [p, hm_lt, ↓reduceDIte, Bool.not_eq_true'] at hpm; exact hpm
  have hprev_t : ∀ j (hj : j < m), QClause.eval (π.steps[j]'(Nat.lt_trans hj hm_lt)).clause a = true := by
    intro j hj
    have hf := hm_first j hj
    simp only [p, Nat.lt_trans hj hm_lt, ↓reduceDIte, Bool.not_eq_false'] at hf; exact hf
  obtain ⟨hvm, _, _⟩ := hsteps m hm_lt
  let prevM := (π.steps.take m).map QBFResStep.clause
  change (π.steps[m]'hm_lt).isValid true Φ prevM = true at hvm
  cases hsm : π.steps[m]'hm_lt with
  | axiomClause c =>
      rw [hsm] at hvm hcm_f
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvm hcm_f
      exact (evalMatrix_eq_false_iff Φ.matrix a).mpr
        ⟨c, of_decide_eq_true (Bool.and_eq_true_iff.mp hvm).1, hcm_f⟩
  | resolve piv iL iR c =>
      exfalso
      rw [hsm] at hvm hcm_f
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvm hcm_f
      rcases hL : prevM[iL]? with _ | cL <;> rw [hL] at hvm
      · cases hvm
      · rcases hR : prevM[iR]? with _ | cR <;> rw [hR] at hvm
        · cases hvm
        · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true] at hvm
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hvm
          have hiL : iL < m := by
            have := (List.getElem?_eq_some_iff.mp hL).1
            simp only [prevM, List.length_map, List.length_take] at this; omega
          have hiR : iR < m := by
            have := (List.getElem?_eq_some_iff.mp hR).1
            simp only [prevM, List.length_map, List.length_take] at this; omega
          have hcL_eq : (π.steps[iL]'(Nat.lt_trans hiL hm_lt)).clause = cL := by
            have h := (List.getElem?_eq_some_iff.mp hL).2
            simpa only [prevM, List.getElem_map, List.getElem_take] using h
          have hcR_eq : (π.steps[iR]'(Nat.lt_trans hiR hm_lt)).clause = cR := by
            have h := (List.getElem?_eq_some_iff.mp hR).2
            simpa only [prevM, List.getElem_map, List.getElem_take] using h
          cases hpiv : a piv with
          | false =>
              obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cL a).mp (hcL_eq ▸ hprev_t iL hiL)
              rcases hsL l hl with rfl | hin
              · simp only [QLit.eval, hpiv] at hev; cases hev
              · rw [(QClause.eval_eq_true_iff c a).mpr ⟨l, hin, hev⟩] at hcm_f; cases hcm_f
          | true =>
              obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cR a).mp (hcR_eq ▸ hprev_t iR hiR)
              rcases hsR l hl with rfl | hin
              · simp only [QLit.eval, hpiv] at hev; cases hev
              · rw [(QClause.eval_eq_true_iff c a).mpr ⟨l, hin, hev⟩] at hcm_f; cases hcm_f
  | univRed u₀ idx c =>
      exfalso
      rw [hsm] at hvm hcm_f
      dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvm hcm_f
      rcases hget : prevM[idx]? with _ | c₀ <;> rw [hget] at hvm
      · cases hvm
      · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq] at hvm
        obtain ⟨⟨⟨⟨hu₀_u, hlev_c₀⟩, hc₀_sub⟩, _⟩, _⟩ := hvm
        have hidx_m : idx < m := by
          have := (List.getElem?_eq_some_iff.mp hget).1
          simp only [prevM, List.length_map, List.length_take] at this; omega
        have hidx_end : idx < mEnd := Nat.lt_of_lt_of_le hidx_m hm_le
        have hc₀_eq : (π.steps[idx]'(Nat.lt_trans hidx_end hmEnd_lt)).clause = c₀ := by
          have h := (List.getElem?_eq_some_iff.mp hget).2
          simpa only [prevM, List.getElem_map, List.getElem_take] using h
        obtain ⟨blkMin, hblk_le, hblk_ex, hblk_false⟩ :=
          hblk_min u₀ idx hidx_end
            (by rw [blocksToPrefix_prefixBlocks]; exact mem_vars_of_quantOf_eq_some hu₀_u) hu₀_u
        rw [hc₀_eq] at hblk_false
        have hpf_c₀ : isBlockPureFalse Φ.qprefix blkMin a c₀ = true := by
          refine List.all_eq_true.mpr fun l hl => ?_
          simp only [Bool.and_eq_true, Bool.not_eq_true']
          refine ⟨?_, ?_⟩
          · cases hql : (quantOf Φ.qprefix l.var == some .exist) with
            | false => rfl
            | true =>
                have hql_eq : quantOf Φ.qprefix l.var = some .exist := beq_iff_eq.mp hql
                have hlt_lu : levelOf Φ.qprefix l.var < levelOf Φ.qprefix u₀ := by
                  rcases hlev_c₀ l hl with hnot | hok
                  · rw [hql_eq] at hnot; cases hnot
                  · exact hok
                have hlt_blk : levelOf Φ.qprefix l.var < blkMin := hblk_ex l.var hql_eq hlt_lu
                simp only [Bool.true_and, decide_eq_false (show ¬(blkMin ≤ levelOf Φ.qprefix l.var) by omega)]
          · by_cases hlt_blk : levelOf Φ.qprefix l.var < blkMin
            · have hne_u₀ : l.var ≠ u₀ := fun h => by rw [h] at hlt_blk; omega
              have hl_in_c : l ∈ c := (hc₀_sub l hl).resolve_left hne_u₀
              have hl_f : l.eval a = false := (QClause.eval_eq_false_iff c a).mp hcm_f l hl_in_c
              simp only [decide_eq_true hlt_blk, ↓reduceIte, hl_f, Bool.not_false]
            · simp only [decide_eq_false hlt_blk, Bool.false_eq_true, ↓reduceIte]
        rw [hpf_c₀] at hblk_false; cases hblk_false

/-- **BBH Semantic Cost Lower Bound for `QU-Res` (`quRes_size_ge_qbfCost`):**
For every closed `PCNF` `Φ` (arbitrary quantifier alternation), every `QU-Res` refutation `π`
satisfies `qbfCost Φ ≤ π.size`. -/
theorem quRes_size_ge_qbfCost {Φ : PCNF} (π : QUResProof Φ) : qbfCost Φ ≤ π.size :=
  Nat.le_trans (qbfCost_le_strategyCost_of_winning (extractBBHQUResStrategy_falsifies π))
    (extractBBHQUResStrategy_cost_le π)

/-- **BBH Semantic Cost Lower Bound for `Q-Res` (`qRes_size_ge_qbfCost`):**
For every closed `PCNF` `Φ` (arbitrary quantifier alternation), every `Q-Res` refutation `π`
satisfies `qbfCost Φ ≤ π.size`. -/
theorem qRes_size_ge_qbfCost {Φ : PCNF} (π : QResProof Φ) : qbfCost Φ ≤ π.size :=
  quRes_size_ge_qbfCost π.toQURes

/-! ## Section 3: BBH Expansion-Annotation Capacity for `∀Exp+Res` and `Tree-∀Exp+Res` -/

/-- Check whether two finite universal assignment maps agree on every variable in `U`. -/
def agreeOnList (U : List Nat) (m₁ m₂ : List (Nat × Bool)) : Bool :=
  U.all fun u => lookupUAssign m₁ u == lookupUAssign m₂ u

/-- Check whether propositional assignment `σ` over `annVars` agrees with `e` on all annotated
existential variables whose underlying variable lies strictly below `minLev`. -/
def matchesPrefixExist (PFull : Prefix) (minLev : Nat) (e : QAssign)
    (annVars : List AnnVar) (σ : FiniteSearch.Assignment annVars.length) : Bool :=
  (List.finRange annVars.length).all fun j =>
    let v := (annVars[j.val]).var
    if quantOf PFull v == some .exist && decide (levelOf PFull v < minLev) then
      σ j == e v
    else true

/-- Computable unsatisfiability check for `expandedCNF Φ annVars act'` restricted to assignments
agreeing with `e` on existential variables below `minLev`. -/
def isExpUnsatAt (Φ : PCNF) (annVars : List AnnVar) (minLev : Nat) (e : QAssign)
    (act' : List (QClause × List (Nat × Bool))) : Bool :=
  (wordsOfLen annVars.length).all fun w =>
    let σ : FiniteSearch.Assignment annVars.length := fun j => OracleCircuit.lookup w j.val
    !matchesPrefixExist Φ.qprefix minLev e annVars σ ||
    !PigeonholeTreeResolution.CNF.eval (expandedCNF Φ annVars act') σ

private theorem lookup_map_finRange {m : Nat} (σ : FiniteSearch.Assignment m) (j : Fin m) :
    OracleCircuit.lookup ((List.finRange m).map σ) j.val = σ j := by
  simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_eq_getElem
    (show j.val < (List.finRange m).length by simp), Option.map_some, Option.getD_some,
    List.getElem_finRange]
  exact congrArg σ (Fin.ext rfl)

private theorem isExpUnsatAt_iff {Φ : PCNF} {annVars : List AnnVar} {minLev : Nat} {e : QAssign}
    {act' : List (QClause × List (Nat × Bool))} :
    isExpUnsatAt Φ annVars minLev e act' = true ↔
      ∀ σ : FiniteSearch.Assignment annVars.length,
        matchesPrefixExist Φ.qprefix minLev e annVars σ = true →
        PigeonholeTreeResolution.CNF.eval (expandedCNF Φ annVars act') σ = false := by
  simp only [isExpUnsatAt, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hall σ hmat
    let w : List Bool := (List.finRange annVars.length).map σ
    have hw_mem : w ∈ wordsOfLen annVars.length :=
      (mem_wordsOfLen_iff annVars.length w).mpr (by simp [w])
    have hσ_eq : (fun j : Fin annVars.length => OracleCircuit.lookup w j.val) = σ := by
      funext j; exact lookup_map_finRange σ j
    rcases hall w hw_mem with hno | hf
    · rw [hσ_eq, hmat] at hno; cases hno
    · rwa [hσ_eq] at hf
  · intro hall w _
    let σ : FiniteSearch.Assignment annVars.length := fun j => OracleCircuit.lookup w j.val
    cases hm : matchesPrefixExist Φ.qprefix minLev e annVars σ with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hall σ hm)

private theorem isExpUnsatAt_congr {Φ : PCNF} {annVars : List AnnVar} {minLev : Nat}
    {e₁ e₂ : QAssign} {act' : List (QClause × List (Nat × Bool))}
    (hag : ∀ x, quantOf Φ.qprefix x = some .exist → levelOf Φ.qprefix x < minLev → e₁ x = e₂ x) :
    isExpUnsatAt Φ annVars minLev e₁ act' = isExpUnsatAt Φ annVars minLev e₂ act' := by
  dsimp only [isExpUnsatAt]
  congr 1; funext w
  congr 1; congr 1
  dsimp only [matchesPrefixExist]
  congr 1; funext j
  by_cases hcond : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
      decide (levelOf Φ.qprefix (annVars[j.val]).var < minLev)) = true
  · obtain ⟨hqb, hlt⟩ := Bool.and_eq_true_iff.mp hcond
    simp only [hcond, ↓reduceIte, hag _ (beq_iff_eq.mp hqb) (of_decide_eq_true hlt)]
  · have hf : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
        decide (levelOf Φ.qprefix (annVars[j.val]).var < minLev)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem expandExistLits_vars_in {P : Prefix} {annVars : List AnnVar} {c : QClause}
    {uMap : List (Nat × Bool)} {ec : PigeonholeTreeResolution.Clause annVars.length}
    (hexp : expandExistLits P annVars c uMap = some ec) :
    ∀ lt ∈ ec, ∃ l ∈ c, quantOf P l.var = some .exist ∧
      annVars[lt.var.val] = annotOf P l.var uMap := by
  induction c generalizing ec with
  | nil =>
      simp only [expandExistLits, Option.some.injEq] at hexp
      subst hexp; intro _ h; cases h
  | cons hd ls ih =>
      dsimp only [expandExistLits] at hexp
      cases hq : (quantOf P hd.var == some .exist) with
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte] at hexp
          intro lt hlt
          obtain ⟨l, hl, hql, hav⟩ := ih hexp lt hlt
          exact ⟨l, List.mem_cons_of_mem _ hl, hql, hav⟩
      | true =>
          simp only [hq, ↓reduceIte] at hexp
          rcases hidx : indexOfAnnVar? annVars (annotOf P hd.var uMap) with _ | idx <;>
            rw [hidx] at hexp
          · cases hexp
          · rcases hrest : expandExistLits P annVars ls uMap with _ | rest <;>
              rw [hrest] at hexp
            · cases hexp
            · simp only [Option.some.injEq] at hexp; subst hexp
              intro lt hlt
              rcases List.mem_cons.mp hlt with rfl | hlt_r
              · exact ⟨hd, List.mem_cons_self, beq_iff_eq.mp hq, indexOfAnnVar?_getElem hidx⟩
              · obtain ⟨l, hl, hql, hav⟩ := ih hrest lt hlt_r
                exact ⟨l, List.mem_cons_of_mem _ hl, hql, hav⟩

private theorem precUnivVars_mem_iff_local {P : Prefix} (hnd : (prefixVars P).Nodup) {x u : Nat} :
    u ∈ precUnivVars P x ↔ quantOf P u = some .univ ∧ levelOf P u < levelOf P x := by
  dsimp only [precUnivVars]
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨q, w⟩, hmem, rfl⟩
    obtain ⟨hp, hc⟩ := List.mem_filter.mp hmem
    obtain ⟨hqb, hlt⟩ := Bool.and_eq_true_iff.mp hc
    have hqu : q = .univ := beq_iff_eq.mp hqb
    subst hqu
    exact ⟨quantOf_eq_some_of_mem_prefix hnd hp, of_decide_eq_true hlt⟩
  · rintro ⟨hqu, hlt⟩
    exact ⟨(.univ, u), List.mem_filter.mpr ⟨mem_prefix_of_quantOf hqu,
      Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hlt⟩⟩, rfl⟩

private theorem exp_component_split {Φ : PCNF} {annVars : List AnnVar} {minLev : Nat}
    {us : List Nat} {cur : QAssign} {curAct : List (QClause × List (Nat × Bool))}
    (hus_u : ∀ u ∈ us, quantOf Φ.qprefix u = some .univ)
    (hus_lt : ∀ u ∈ us, ∀ x : Nat, quantOf Φ.qprefix x = some .exist →
      minLev ≤ levelOf Φ.qprefix x → levelOf Φ.qprefix u < levelOf Φ.qprefix x)
    (hunsat : isExpUnsatAt Φ annVars minLev cur curAct = true) :
    ∃ inst ∈ curAct,
      isExpUnsatAt Φ annVars minLev cur
        (curAct.filter fun p => agreeOnList us p.2 inst.2) = true := by
  by_contra hnone
  have hall_sat : ∀ inst ∈ curAct,
      ∃ w ∈ wordsOfLen annVars.length,
        matchesPrefixExist Φ.qprefix minLev cur annVars
          (fun j => OracleCircuit.lookup w j.val) = true ∧
        PigeonholeTreeResolution.CNF.eval
          (expandedCNF Φ annVars (curAct.filter fun p => agreeOnList us p.2 inst.2))
          (fun j => OracleCircuit.lookup w j.val) = true := by
    intro inst hinst
    have hnf : isExpUnsatAt Φ annVars minLev cur
        (curAct.filter fun p => agreeOnList us p.2 inst.2) = false :=
      Bool.eq_false_iff.mpr fun ht => hnone ⟨inst, hinst, ht⟩
    obtain ⟨w, hw_mem, hw_f⟩ := list_all_eq_false_iff.mp hnf
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hw_f
    exact ⟨w, hw_mem, hw_f.1, hw_f.2⟩
  let pickWord (inst : QClause × List (Nat × Bool)) : List Bool :=
    ((wordsOfLen annVars.length).find? fun w =>
      matchesPrefixExist Φ.qprefix minLev cur annVars (fun j => OracleCircuit.lookup w j.val) &&
      PigeonholeTreeResolution.CNF.eval
        (expandedCNF Φ annVars (curAct.filter fun p => agreeOnList us p.2 inst.2))
        (fun j => OracleCircuit.lookup w j.val)).getD []
  have hpickWord : ∀ inst ∈ curAct,
      matchesPrefixExist Φ.qprefix minLev cur annVars
        (fun j => OracleCircuit.lookup (pickWord inst) j.val) = true ∧
      PigeonholeTreeResolution.CNF.eval
        (expandedCNF Φ annVars (curAct.filter fun p => agreeOnList us p.2 inst.2))
        (fun j => OracleCircuit.lookup (pickWord inst) j.val) = true := by
    intro inst hinst
    obtain ⟨w₀, hw₀_mem, hw₀_m, hw₀_e⟩ := hall_sat inst hinst
    dsimp only [pickWord]
    rcases hf : (wordsOfLen annVars.length).find? (fun w =>
      matchesPrefixExist Φ.qprefix minLev cur annVars (fun j => OracleCircuit.lookup w j.val) &&
      PigeonholeTreeResolution.CNF.eval
        (expandedCNF Φ annVars (curAct.filter fun p => agreeOnList us p.2 inst.2))
        (fun j => OracleCircuit.lookup w j.val)) with _ | wFound
    · exfalso
      exact (List.find?_eq_none.mp hf) w₀ hw₀_mem (Bool.and_eq_true_iff.mpr ⟨hw₀_m, hw₀_e⟩)
    · exact Bool.and_eq_true_iff.mp (List.find?_some (p := fun w =>
        matchesPrefixExist Φ.qprefix minLev cur annVars (fun j => OracleCircuit.lookup w j.val) &&
        PigeonholeTreeResolution.CNF.eval
          (expandedCNF Φ annVars (curAct.filter fun p => agreeOnList us p.2 inst.2))
          (fun j => OracleCircuit.lookup w j.val)) hf)
  let σStar : FiniteSearch.Assignment annVars.length := fun j =>
    let av := annVars[j.val]
    if quantOf Φ.qprefix av.var == some .exist && decide (levelOf Φ.qprefix av.var < minLev) then
      cur av.var
    else
      match curAct.find? (fun inst => agreeOnList us inst.2 av.annot) with
      | some inst => OracleCircuit.lookup (pickWord inst) j.val
      | none => false
  have hmat_star : matchesPrefixExist Φ.qprefix minLev cur annVars σStar = true := by
    refine List.all_eq_true.mpr fun j _ => ?_
    by_cases hc : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
        decide (levelOf Φ.qprefix (annVars[j.val]).var < minLev)) = true
    · simp only [hc, ↓reduceIte, σStar, beq_self_eq_true]
    · have hf : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
          decide (levelOf Φ.qprefix (annVars[j.val]).var < minLev)) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have hsat_star : PigeonholeTreeResolution.CNF.eval (expandedCNF Φ annVars curAct) σStar = true := by
    refine (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ σStar).mpr fun ec hec => ?_
    obtain ⟨inst₀, hinst₀_mem, hax₀⟩ := List.mem_filterMap.mp hec
    dsimp only [expandAxiom] at hax₀
    cases hcond : (decide (inst₀.1 ∈ Φ.matrix) && univLitsFalsified Φ.qprefix inst₀.1 inst₀.2)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hax₀; cases hax₀
    · simp only [hcond, ↓reduceIte] at hax₀
      have hself_ag : agreeOnList us inst₀.2 inst₀.2 = true :=
        List.all_eq_true.mpr fun _ _ => beq_self_eq_true _
      rcases hf₁ : curAct.find? (fun inst => agreeOnList us inst.2 inst₀.2) with _ | inst₁
      · exact False.elim ((List.find?_eq_none.mp hf₁) inst₀ hinst₀_mem hself_ag)
      · have hinst₁_mem : inst₁ ∈ curAct := List.mem_of_find?_eq_some hf₁
        have hag₁₀ : agreeOnList us inst₁.2 inst₀.2 = true :=
          List.find?_some (p := fun (inst : QClause × List (Nat × Bool)) =>
            agreeOnList us inst.2 inst₀.2) hf₁
        have hag₀₁ : agreeOnList us inst₀.2 inst₁.2 = true := by
          refine List.all_eq_true.mpr fun u hu => ?_
          have h := eq_of_beq (List.all_eq_true.mp hag₁₀ u hu)
          exact beq_iff_eq.mpr h.symm
        have hec_in₁ : ec ∈ expandedCNF Φ annVars (curAct.filter fun p => agreeOnList us p.2 inst₁.2) := by
          refine List.mem_filterMap.mpr ⟨inst₀, List.mem_filter.mpr ⟨hinst₀_mem, hag₀₁⟩, ?_⟩
          dsimp only [expandAxiom]; simp only [hcond, ↓reduceIte, hax₀]
        obtain ⟨hm₁, he₁⟩ := hpickWord inst₁ hinst₁_mem
        have hcl_true := (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ _).mp he₁ ec hec_in₁
        obtain ⟨lt, hlt_ec, hlt_ev⟩ := (PigeonholeTreeResolution.Clause.eval_eq_true_iff ec _).mp hcl_true
        refine (PigeonholeTreeResolution.Clause.eval_eq_true_iff ec σStar).mpr ⟨lt, hlt_ec, ?_⟩
        obtain ⟨l, _, hql, hav_eq⟩ := expandExistLits_vars_in hax₀ lt hlt_ec
        have hσ_eq : σStar lt.var = OracleCircuit.lookup (pickWord inst₁) lt.var.val := by
          have hvar_eq : (annVars[lt.var.val]).var = l.var := congrArg AnnVar.var hav_eq
          by_cases hlt_min : levelOf Φ.qprefix l.var < minLev
          · have hcm : (quantOf Φ.qprefix (annVars[lt.var.val]).var == some .exist &&
                decide (levelOf Φ.qprefix (annVars[lt.var.val]).var < minLev)) = true := by
              rw [hvar_eq, hql]; simp [hlt_min]
            have hm_j := List.all_eq_true.mp hm₁ lt.var (List.mem_finRange lt.var)
            simp only [hcm, ↓reduceIte, beq_iff_eq] at hm_j
            simp only [σStar, hcm, ↓reduceIte, hm_j]
          · have hcm : (quantOf Φ.qprefix (annVars[lt.var.val]).var == some .exist &&
                decide (levelOf Φ.qprefix (annVars[lt.var.val]).var < minLev)) = false := by
              rw [hvar_eq, hql]; simp [hlt_min]
            have hge_min : minLev ≤ levelOf Φ.qprefix l.var := Nat.le_of_not_lt hlt_min
            have hannot_ag : ∀ u ∈ us,
                lookupUAssign (annVars[lt.var.val]).annot u = lookupUAssign inst₀.2 u := by
              intro u hu
              rw [hav_eq]; dsimp only [annotOf]
              have hu_prec : u ∈ precUnivVars Φ.qprefix l.var :=
                (precUnivVars_mem_iff_local Φ.wf_prefix).mpr ⟨hus_u u hu, hus_lt u hu l.var hql hge_min⟩
              exact lookupUAssign_map_nodup' (nodup_map_filter' _ Prod.snd Φ.wf_prefix)
                (lookupUAssign inst₀.2) hu_prec
            have hfind_eq : curAct.find? (fun inst => agreeOnList us inst.2 (annVars[lt.var.val]).annot) =
                curAct.find? (fun inst => agreeOnList us inst.2 inst₀.2) := by
              refine find?_congr_bbh fun inst _ => ?_
              dsimp only [agreeOnList]
              exact all_congr_bbh fun u hu => by rw [hannot_ag u hu]
            simp only [σStar, hcm, Bool.false_eq_true, ↓reduceIte, hfind_eq, hf₁]
        dsimp only [PigeonholeTreeResolution.Lit.eval] at hlt_ev ⊢
        rwa [hσ_eq]
  have hf := isExpUnsatAt_iff.mp hunsat σStar hmat_star
  rw [hsat_star] at hf; cases hf

/-- Block-by-block BBH strategy runner over `prefixBlocks Φ.qprefix` for `∀Exp+Res`:
filters `curAct` at each universal block `(.univ, us)` onto the first unsatisfiable `us`-component. -/
def runBBHExpBlocksAux (Φ : PCNF) (annVars : List AnnVar) :
    Nat → List (Quant × List Nat) → List (QClause × List (Nat × Bool)) → QAssign → QAssign →
      QAssign × List (QClause × List (Nat × Bool))
  | _, [], curAct, cur, _ => (cur, curAct)
  | minLev, (.exist, xs) :: rest, curAct, cur, e =>
      runBBHExpBlocksAux Φ annVars (minLev + xs.length) rest curAct (updateAssignBlock cur xs e) e
  | minLev, (.univ, us) :: rest, curAct, cur, e =>
      let pick := (curAct.find? fun inst =>
        isExpUnsatAt Φ annVars minLev cur
          (curAct.filter fun p => agreeOnList us p.2 inst.2)).getD ([], [])
      let nextAct := curAct.filter fun p => agreeOnList us p.2 pick.2
      runBBHExpBlocksAux Φ annVars (minLev + us.length) rest nextAct
        (updateAssignBlock cur us (lookupUAssign pick.2)) e

private theorem runBBHExpBlocksAux_preserves_before (Φ : PCNF) (annVars : List AnnVar) :
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      Φ.qprefix = P₁ ++ blocksToPrefix bs →
      ∀ (curAct : List (QClause × List (Nat × Bool))) (cur e : QAssign) (v : Nat),
        v ∈ prefixVars P₁ →
        (runBBHExpBlocksAux Φ annVars P₁.length bs curAct cur e).1 v = cur v := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq curAct cur e v hv
      obtain ⟨heq', hlen', _, hp1, _, _, _⟩ := split_block_props Φ.wf_prefix heq
      have hv_in_p1' : v ∈ prefixVars (P₁ ++ vs.map (q, ·)) := by
        simp only [prefixVars, List.map_append]; exact List.mem_append_left _ hv
      cases q with
      | exist =>
          dsimp only [runBBHExpBlocksAux]
          rw [← hlen', ih (P₁ ++ vs.map (Quant.exist, ·)) heq' curAct _ e v hv_in_p1']
          exact updateAssignBlock_not_mem cur e (hp1 v hv).2.1
      | univ =>
          dsimp only [runBBHExpBlocksAux]
          rw [← hlen', ih (P₁ ++ vs.map (Quant.univ, ·)) heq' _ _ e v hv_in_p1']
          exact updateAssignBlock_not_mem cur _ (hp1 v hv).2.1

private theorem runBBHExpBlocksAux_congr_univ (Φ : PCNF) (annVars : List AnnVar) :
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      Φ.qprefix = P₁ ++ blocksToPrefix bs →
      ∀ (curAct : List (QClause × List (Nat × Bool))) (cur₁ cur₂ e₁ e₂ : QAssign) (u : Nat),
        u ∈ prefixVars (blocksToPrefix bs) →
        quantOf Φ.qprefix u = some .univ →
        (∀ x, quantOf Φ.qprefix x = some .exist → levelOf Φ.qprefix x < P₁.length → cur₁ x = cur₂ x) →
        AgreeBeforeExist Φ.qprefix u e₁ e₂ →
        (runBBHExpBlocksAux Φ annVars P₁.length bs curAct cur₁ e₁).1 u =
          (runBBHExpBlocksAux Φ annVars P₁.length bs curAct cur₂ e₂).1 u := by
  intro bs
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ hu; cases hu
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq curAct cur₁ cur₂ e₁ e₂ u hu hqu hcur hag
      obtain ⟨heq', hlen', hvs, hp1, hrest, _, hlt2⟩ := split_block_props Φ.wf_prefix heq
      have hvars_eq : prefixVars (blocksToPrefix ((q, vs) :: rest)) =
          vs ++ prefixVars (blocksToPrefix rest) := by
        simp only [blocksToPrefix, List.flatMap_cons, prefixVars, List.map_append,
          List.map_map, Function.comp_def, List.map_id']
      cases q with
      | exist =>
          have hu_not_vs : u ∉ vs := fun h => by
            have := (hvs u h).2.2.1; rw [hqu] at this; cases this
          have hu_rest : u ∈ prefixVars (blocksToPrefix rest) :=
            (List.mem_append.mp (hvars_eq ▸ hu)).resolve_left hu_not_vs
          have hu_ge : P₁.length + vs.length ≤ levelOf Φ.qprefix u := (hrest u hu_rest).1
          dsimp only [runBBHExpBlocksAux]
          rw [← hlen']
          refine ih (P₁ ++ vs.map (Quant.exist, ·)) heq' curAct _ _ e₁ e₂ u hu_rest hqu ?_ hag
          intro x hqx hx_lt
          rw [hlen'] at hx_lt
          rcases hlt2 x hx_lt with hx1 | hx_vs
          · rw [updateAssignBlock_not_mem _ _ (hp1 x hx1).2.1,
              updateAssignBlock_not_mem _ _ (hp1 x hx1).2.1]
            exact hcur x hqx (hp1 x hx1).1
          · rw [updateAssignBlock_mem _ _ hx_vs, updateAssignBlock_mem _ _ hx_vs]
            exact hag x hqx (Nat.lt_of_lt_of_le (hvs x hx_vs).2.2.2.2 hu_ge)
      | univ =>
          have hpick_eq :
              (curAct.find? fun inst => isExpUnsatAt Φ annVars P₁.length cur₁
                (curAct.filter fun p => agreeOnList vs p.2 inst.2)) =
              (curAct.find? fun inst => isExpUnsatAt Φ annVars P₁.length cur₂
                (curAct.filter fun p => agreeOnList vs p.2 inst.2)) :=
            find?_congr_bbh fun inst _ => isExpUnsatAt_congr hcur
          dsimp only [runBBHExpBlocksAux]
          rw [hpick_eq]
          by_cases hu_vs : u ∈ vs
          · have hu_in_p1' : u ∈ prefixVars (P₁ ++ vs.map (Quant.univ, ·)) := by
              simp only [prefixVars, List.map_append, prefixVars_map_const_eq]
              exact List.mem_append_right _ hu_vs
            rw [← hlen',
              runBBHExpBlocksAux_preserves_before Φ annVars rest (P₁ ++ vs.map (Quant.univ, ·))
                heq' _ _ e₁ u hu_in_p1',
              runBBHExpBlocksAux_preserves_before Φ annVars rest (P₁ ++ vs.map (Quant.univ, ·))
                heq' _ _ e₂ u hu_in_p1',
              updateAssignBlock_mem _ _ hu_vs, updateAssignBlock_mem _ _ hu_vs]
          · have hu_rest : u ∈ prefixVars (blocksToPrefix rest) :=
              (List.mem_append.mp (hvars_eq ▸ hu)).resolve_left hu_vs
            rw [← hlen']
            refine ih (P₁ ++ vs.map (Quant.univ, ·)) heq' _ _ _ e₁ e₂ u hu_rest hqu ?_ hag
            intro x hqx hx_lt
            rw [hlen'] at hx_lt
            rcases hlt2 x hx_lt with hx1 | hx_vs
            · rw [updateAssignBlock_not_mem _ _ (hp1 x hx1).2.1,
                updateAssignBlock_not_mem _ _ (hp1 x hx1).2.1]
              exact hcur x hqx (hp1 x hx1).1
            · exfalso; have := (hvs x hx_vs).2.2.1; rw [hqx] at this; cases this

/-- **BBH Active-Instantiation `∀Exp+Res` Strategy Extractor (Arbitrary Alternation):**
Constructs a causal universal countermodel strategy whose entire joint universal response vector
belongs to the active instantiations of `π`. -/
def extractBBHForallExpStrategy {Φ : PCNF} (π : ForallExpResProof Φ) : UnivStrategy Φ where
  resp u e :=
    (runBBHExpBlocksAux Φ π.annVars 0 (prefixBlocks Φ.qprefix)
      (extractActiveInstantiations π) (fun _ => false) e).1 u
  respects_prefix u hu e₁ e₂ hag :=
    runBBHExpBlocksAux_congr_univ Φ π.annVars (prefixBlocks Φ.qprefix) []
      (by simp [blocksToPrefix_prefixBlocks]) (extractActiveInstantiations π)
      (fun _ => false) (fun _ => false) e₁ e₂ u
      (by rw [blocksToPrefix_prefixBlocks]; exact mem_vars_of_quantOf_eq_some hu) hu
      (fun _ _ h => False.elim (Nat.not_lt_zero _ h)) hag

private theorem runBBHExpBlocksAux_sound_inv {Φ : PCNF} (annVars : List AnnVar)
    (act0 : List (QClause × List (Nat × Bool))) (e : QAssign) :
    ∀ (bs : List (Quant × List Nat)) (P₁ : Prefix),
      Φ.qprefix = P₁ ++ blocksToPrefix bs →
      ∀ (curAct : List (QClause × List (Nat × Bool))) (cur : QAssign),
        (∀ inst ∈ curAct, inst ∈ act0 ∧
          ∀ u ∈ prefixVars P₁, quantOf Φ.qprefix u = some .univ →
            lookupUAssign inst.2 u = cur u) →
        (∀ x ∈ prefixVars P₁, quantOf Φ.qprefix x = some .exist → cur x = e x) →
        isExpUnsatAt Φ annVars P₁.length cur curAct = true →
        let res := runBBHExpBlocksAux Φ annVars P₁.length bs curAct cur e
        (∀ inst ∈ res.2, inst ∈ act0 ∧
          ∀ u ∈ prefixVars Φ.qprefix, quantOf Φ.qprefix u = some .univ →
            lookupUAssign inst.2 u = res.1 u) ∧
        (∀ x ∈ prefixVars Φ.qprefix, quantOf Φ.qprefix x = some .exist → res.1 x = e x) ∧
        isExpUnsatAt Φ annVars Φ.qprefix.length res.1 res.2 = true := by
  intro bs
  induction bs with
  | nil =>
      intro P₁ heq curAct cur hact hcur hunsat
      have hP₁ : P₁ = Φ.qprefix := by
        rw [heq, blocksToPrefix, List.flatMap_nil, List.append_nil]
      subst hP₁
      exact ⟨hact, hcur, hunsat⟩
  | cons b rest ih =>
      rcases b with ⟨q, vs⟩
      intro P₁ heq curAct cur hact hcur hunsat
      obtain ⟨heq', hlen', hvs, hp1, hrest, hlt1, hlt2⟩ := split_block_props Φ.wf_prefix heq
      cases q with
      | exist =>
          let cur' := updateAssignBlock cur vs e
          have hact' : ∀ inst ∈ curAct, inst ∈ act0 ∧
              ∀ u ∈ prefixVars (P₁ ++ vs.map (Quant.exist, ·)), quantOf Φ.qprefix u = some .univ →
                lookupUAssign inst.2 u = cur' u := by
            intro inst hinst
            refine ⟨(hact inst hinst).1, fun u hu hqu => ?_⟩
            simp only [prefixVars, List.map_append, prefixVars_map_const_eq, List.mem_append] at hu
            rcases hu with hu1 | hu_vs
            · dsimp only [cur']
              rw [updateAssignBlock_not_mem _ _ (hp1 u hu1).2.1]
              exact (hact inst hinst).2 u hu1 hqu
            · exfalso; have := (hvs u hu_vs).2.2.1; rw [hqu] at this; cases this
          have hcur' : ∀ x ∈ prefixVars (P₁ ++ vs.map (Quant.exist, ·)),
              quantOf Φ.qprefix x = some .exist → cur' x = e x := by
            intro x hx hqx
            simp only [prefixVars, List.map_append, prefixVars_map_const_eq, List.mem_append] at hx
            rcases hx with hx1 | hx_vs
            · dsimp only [cur']
              rw [updateAssignBlock_not_mem _ _ (hp1 x hx1).2.1]; exact hcur x hx1 hqx
            · dsimp only [cur']
              rw [updateAssignBlock_mem _ _ hx_vs]
          have hunsat' : isExpUnsatAt Φ annVars (P₁ ++ vs.map (Quant.exist, ·)).length cur' curAct =
              true := by
            refine isExpUnsatAt_iff.mpr fun σ hmat => ?_
            refine isExpUnsatAt_iff.mp hunsat σ ?_
            refine List.all_eq_true.mpr fun j _ => ?_
            by_cases hc : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
                decide (levelOf Φ.qprefix (annVars[j.val]).var < P₁.length)) = true
            · obtain ⟨hqb, hltb⟩ := Bool.and_eq_true_iff.mp hc
              have hlt_old : levelOf Φ.qprefix (annVars[j.val]).var < P₁.length :=
                of_decide_eq_true hltb
              have hlt_new : levelOf Φ.qprefix (annVars[j.val]).var <
                  (P₁ ++ vs.map (Quant.exist, ·)).length := by rw [hlen']; omega
              have hm_j := List.all_eq_true.mp hmat j (List.mem_finRange j)
              have hc' : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
                  decide (levelOf Φ.qprefix (annVars[j.val]).var <
                    (P₁ ++ vs.map (Quant.exist, ·)).length)) = true :=
                Bool.and_eq_true_iff.mpr ⟨hqb, decide_eq_true hlt_new⟩
              simp only [hc', ↓reduceIte] at hm_j
              simp only [hc, ↓reduceIte]
              have hv_p1 : (annVars[j.val]).var ∈ prefixVars P₁ := hlt1 _ hlt_old
              dsimp only [cur'] at hm_j
              rwa [updateAssignBlock_not_mem _ _ (hp1 _ hv_p1).2.1] at hm_j
            · have hf : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
                  decide (levelOf Φ.qprefix (annVars[j.val]).var < P₁.length)) = false :=
                Bool.eq_false_iff.mpr hc
              simp only [hf, Bool.false_eq_true, ↓reduceIte]
          dsimp only [runBBHExpBlocksAux]
          rw [← hlen']
          exact ih (P₁ ++ vs.map (Quant.exist, ·)) heq' curAct cur' hact' hcur' hunsat'
      | univ =>
          have hus_u : ∀ u ∈ vs, quantOf Φ.qprefix u = some .univ := fun u hu => (hvs u hu).2.2.1
          have hus_lt : ∀ u ∈ vs, ∀ x : Nat, quantOf Φ.qprefix x = some .exist →
              P₁.length ≤ levelOf Φ.qprefix x → levelOf Φ.qprefix u < levelOf Φ.qprefix x := by
            intro u hu x hqx hge
            by_contra hnot
            have hlt_sum : levelOf Φ.qprefix x < P₁.length + vs.length :=
              Nat.lt_of_le_of_lt (Nat.le_of_not_lt hnot) (hvs u hu).2.2.2.2
            rcases hlt2 x hlt_sum with hx1 | hx_vs
            · have := (hp1 x hx1).1; omega
            · have := (hvs x hx_vs).2.2.1; rw [hqx] at this; cases this
          obtain ⟨inst₀, hinst₀_mem, hinst₀_unsat⟩ := exp_component_split hus_u hus_lt hunsat
          rcases hfind : curAct.find? (fun inst => isExpUnsatAt Φ annVars P₁.length cur
              (curAct.filter fun p => agreeOnList vs p.2 inst.2)) with _ | pick
          · exact False.elim ((List.find?_eq_none.mp hfind) inst₀ hinst₀_mem hinst₀_unsat)
          · have hpick_unsat : isExpUnsatAt Φ annVars P₁.length cur
                (curAct.filter fun p => agreeOnList vs p.2 pick.2) = true :=
              List.find?_some (p := fun (inst : QClause × List (Nat × Bool)) =>
                isExpUnsatAt Φ annVars P₁.length cur
                  (curAct.filter fun p => agreeOnList vs p.2 inst.2)) hfind
            let nextAct := curAct.filter fun p => agreeOnList vs p.2 pick.2
            let cur' := updateAssignBlock cur vs (lookupUAssign pick.2)
            have hact' : ∀ inst ∈ nextAct, inst ∈ act0 ∧
                ∀ u ∈ prefixVars (P₁ ++ vs.map (Quant.univ, ·)), quantOf Φ.qprefix u = some .univ →
                  lookupUAssign inst.2 u = cur' u := by
              intro inst hinst
              obtain ⟨hinst_cur, hag_pick⟩ := List.mem_filter.mp hinst
              refine ⟨(hact inst hinst_cur).1, fun u hu hqu => ?_⟩
              simp only [prefixVars, List.map_append, prefixVars_map_const_eq, List.mem_append] at hu
              rcases hu with hu1 | hu_vs
              · dsimp only [cur']
                rw [updateAssignBlock_not_mem _ _ (hp1 u hu1).2.1]
                exact (hact inst hinst_cur).2 u hu1 hqu
              · dsimp only [cur']
                rw [updateAssignBlock_mem _ _ hu_vs]
                exact eq_of_beq (List.all_eq_true.mp hag_pick u hu_vs)
            have hcur' : ∀ x ∈ prefixVars (P₁ ++ vs.map (Quant.univ, ·)),
                quantOf Φ.qprefix x = some .exist → cur' x = e x := by
              intro x hx hqx
              simp only [prefixVars, List.map_append, prefixVars_map_const_eq, List.mem_append] at hx
              rcases hx with hx1 | hx_vs
              · dsimp only [cur']
                rw [updateAssignBlock_not_mem _ _ (hp1 x hx1).2.1]; exact hcur x hx1 hqx
              · exfalso; have := (hvs x hx_vs).2.2.1; rw [hqx] at this; cases this
            have hunsat' : isExpUnsatAt Φ annVars (P₁ ++ vs.map (Quant.univ, ·)).length cur' nextAct =
                true := by
              refine isExpUnsatAt_iff.mpr fun σ hmat => ?_
              refine isExpUnsatAt_iff.mp hpick_unsat σ ?_
              refine List.all_eq_true.mpr fun j _ => ?_
              by_cases hc : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
                  decide (levelOf Φ.qprefix (annVars[j.val]).var < P₁.length)) = true
              · obtain ⟨hqb, hltb⟩ := Bool.and_eq_true_iff.mp hc
                have hlt_old := of_decide_eq_true hltb
                have hlt_new : levelOf Φ.qprefix (annVars[j.val]).var <
                    (P₁ ++ vs.map (Quant.univ, ·)).length := by rw [hlen']; omega
                have hm_j := List.all_eq_true.mp hmat j (List.mem_finRange j)
                have hc' : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
                    decide (levelOf Φ.qprefix (annVars[j.val]).var <
                      (P₁ ++ vs.map (Quant.univ, ·)).length)) = true :=
                  Bool.and_eq_true_iff.mpr ⟨hqb, decide_eq_true hlt_new⟩
                simp only [hc', ↓reduceIte] at hm_j
                simp only [hc, ↓reduceIte]
                have hv_p1 := hlt1 _ hlt_old
                dsimp only [cur'] at hm_j
                rwa [updateAssignBlock_not_mem _ _ (hp1 _ hv_p1).2.1] at hm_j
              · have hf : (quantOf Φ.qprefix (annVars[j.val]).var == some .exist &&
                    decide (levelOf Φ.qprefix (annVars[j.val]).var < P₁.length)) = false :=
                  Bool.eq_false_iff.mpr hc
                simp only [hf, Bool.false_eq_true, ↓reduceIte]
            dsimp only [runBBHExpBlocksAux]
            rw [hfind]; dsimp only [Option.getD_some]
            rw [← hlen']
            exact ih (P₁ ++ vs.map (Quant.univ, ·)) heq' nextAct cur' hact' hcur' hunsat'

/-- **Winningness and Active-Instantiation Cover for `extractBBHForallExpStrategy`:**
For every `π : ForallExpResProof Φ` over arbitrary quantifier alternation:
1. `(extractBBHForallExpStrategy π).falsifies`, and
2. For every existential play `e`, there is an active instantiation `inst ∈ extractActiveInstantiations π`
   matching `(extractBBHForallExpStrategy π).resp` on every universal variable of `Φ`. -/
theorem extractBBHForallExpStrategy_spec {Φ : PCNF} (π : ForallExpResProof Φ) :
    (extractBBHForallExpStrategy π).falsifies ∧
    ∀ e : QAssign, ∃ inst ∈ extractActiveInstantiations π,
      strategyBlockResponse (extractBBHForallExpStrategy π) (univVars Φ.qprefix) e =
        (univVars Φ.qprefix).map (lookupUAssign inst.2) := by
  obtain ⟨_, _, hact_valid⟩ := forallExpRes_active_instantiations_valid π
  have hunsat0 : isExpUnsatAt Φ π.annVars 0 (fun _ => false) (extractActiveInstantiations π) = true := by
    refine isExpUnsatAt_iff.mpr fun σ _ => ?_
    have hdπ : DAGResProof (expandedCNF Φ π.annVars (extractActiveInstantiations π)) :=
      ⟨π.dagProof.steps, hact_valid, π.dagProof.nonempty, π.dagProof.last_nil⟩
    exact dagRes_sound hdπ σ
  have hrun : ∀ e : QAssign,
      let res := runBBHExpBlocksAux Φ π.annVars 0 (prefixBlocks Φ.qprefix)
        (extractActiveInstantiations π) (fun _ => false) e
      (∀ inst ∈ res.2, inst ∈ extractActiveInstantiations π ∧
        ∀ u ∈ prefixVars Φ.qprefix, quantOf Φ.qprefix u = some .univ →
          lookupUAssign inst.2 u = res.1 u) ∧
      (∀ x ∈ prefixVars Φ.qprefix, quantOf Φ.qprefix x = some .exist → res.1 x = e x) ∧
      isExpUnsatAt Φ π.annVars Φ.qprefix.length res.1 res.2 = true := fun e =>
    runBBHExpBlocksAux_sound_inv π.annVars (extractActiveInstantiations π) e
      (prefixBlocks Φ.qprefix) [] (by simp [blocksToPrefix_prefixBlocks])
      (extractActiveInstantiations π) (fun _ => false)
      (fun inst h => ⟨h, fun _ hv => by cases hv⟩) (fun _ hv => by cases hv) hunsat0
  have hfals : ∀ e : QAssign,
      let res := runBBHExpBlocksAux Φ π.annVars 0 (prefixBlocks Φ.qprefix)
        (extractActiveInstantiations π) (fun _ => false) e
      ∃ inst ∈ res.2, inst.1 ∈ Φ.matrix ∧
        QClause.eval inst.1 ((extractBBHForallExpStrategy π).playAssign e) = false := by
    intro e
    obtain ⟨hact_fin, hex_fin, hunsat_fin⟩ := hrun e
    let res := runBBHExpBlocksAux Φ π.annVars 0 (prefixBlocks Φ.qprefix)
      (extractActiveInstantiations π) (fun _ => false) e
    let σ_e : FiniteSearch.Assignment π.annVars.length := fun j => e (π.annVars[j.val]).var
    have hmat_e : matchesPrefixExist Φ.qprefix Φ.qprefix.length res.1 π.annVars σ_e = true := by
      refine List.all_eq_true.mpr fun j _ => ?_
      by_cases hc : (quantOf Φ.qprefix (π.annVars[j.val]).var == some .exist &&
          decide (levelOf Φ.qprefix (π.annVars[j.val]).var < Φ.qprefix.length)) = true
      · obtain ⟨hqb, _⟩ := Bool.and_eq_true_iff.mp hc
        have hqx : quantOf Φ.qprefix (π.annVars[j.val]).var = some .exist := beq_iff_eq.mp hqb
        have hres_eq : res.1 (π.annVars[j.val]).var = e (π.annVars[j.val]).var :=
          hex_fin _ (mem_vars_of_quantOf_eq_some hqx) hqx
        simp only [hc, ↓reduceIte, σ_e, hres_eq, beq_self_eq_true]
      · have hf : (quantOf Φ.qprefix (π.annVars[j.val]).var == some .exist &&
            decide (levelOf Φ.qprefix (π.annVars[j.val]).var < Φ.qprefix.length)) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hcnf_f := isExpUnsatAt_iff.mp hunsat_fin σ_e hmat_e
    obtain ⟨ec, hec_mem, hec_f⟩ := list_all_eq_false_iff.mp hcnf_f
    obtain ⟨inst, hinst_res, hax⟩ := List.mem_filterMap.mp hec_mem
    dsimp only [expandAxiom] at hax
    cases hcond : (decide (inst.1 ∈ Φ.matrix) && univLitsFalsified Φ.qprefix inst.1 inst.2)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hax; cases hax
    · simp only [hcond, ↓reduceIte] at hax
      obtain ⟨hc_in_b, huf⟩ := Bool.and_eq_true_iff.mp hcond
      have hc_in : inst.1 ∈ Φ.matrix := of_decide_eq_true hc_in_b
      refine ⟨inst, hinst_res, hc_in, (QClause.eval_eq_false_iff inst.1 _).mpr fun l hl => ?_⟩
      have hl_mem := Φ.wf_matrix inst.1 hc_in l hl
      dsimp only [QLit.eval, UnivStrategy.playAssign]
      rcases hql : quantOf Φ.qprefix l.var with _ | (_ | _)
      · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hql) hl_mem)
      · simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        cases hle : (e l.var == l.sign) with
        | false => rfl
        | true =>
            exfalso
            have ht : PigeonholeTreeResolution.Clause.eval ec σ_e = true :=
              expandExistLits_eval_true_local hax hl hql fun k hk => by
                have hvar : (π.annVars[k.val]).var = l.var := congrArg AnnVar.var hk
                dsimp only [σ_e]; rwa [hvar]
            rw [ht] at hec_f; cases hec_f
      · simp only [beq_self_eq_true, ↓reduceIte]
        have hu_eq : (extractBBHForallExpStrategy π).resp l.var e = lookupUAssign inst.2 l.var :=
          ((hact_fin inst hinst_res).2 l.var hl_mem hql).symm
        rw [hu_eq]
        simpa only [hql, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] using
          List.all_eq_true.mp huf l hl
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨inst, _, hc_in, hcl_f⟩ := hfals e
    exact (evalMatrix_eq_false_iff Φ.matrix _).mpr ⟨inst.1, hc_in, hcl_f⟩
  · obtain ⟨hact_fin, _, _⟩ := hrun e
    obtain ⟨inst, hinst_res, _, _⟩ := hfals e
    refine ⟨inst, (hact_fin inst hinst_res).1, ?_⟩
    dsimp only [strategyBlockResponse]
    refine List.map_congr_left fun u hu => ?_
    have hqu := (mem_univVars_iff Φ.wf_prefix).mp hu
    exact ((hact_fin inst hinst_res).2 u (mem_vars_of_quantOf_eq_some hqu) hqu).symm

/-- **BBH Joint-Response Capacity Lower Bound for `∀Exp+Res` (`forallExpRes_size_ge_qbfTotalCost`):**
For every closed `PCNF` `Φ` (arbitrary quantifier alternation), every general DAG `∀Exp+Res`
refutation `π` satisfies `qbfTotalCost Φ ≤ π.size`. -/
theorem forallExpRes_size_ge_qbfTotalCost {Φ : PCNF} (π : ForallExpResProof Φ) :
    qbfTotalCost Φ ≤ π.size := by
  obtain ⟨hfals, hcov⟩ := extractBBHForallExpStrategy_spec π
  obtain ⟨hlen_act, _, _⟩ := forallExpRes_active_instantiations_valid π
  let cover : List (List Bool) :=
    (extractActiveInstantiations π).map fun inst => (univVars Φ.qprefix).map (lookupUAssign inst.2)
  have hcov_mem : ∀ e : QAssign,
      strategyBlockResponse (extractBBHForallExpStrategy π) (univVars Φ.qprefix) e ∈ cover := by
    intro e
    obtain ⟨inst, hinst, heq⟩ := hcov e
    rw [heq]; exact List.mem_map_of_mem hinst
  exact (qbfTotalCost_le_of_winning_total_capacity hfals
    (by simpa only [cover, List.length_map] using hlen_act) hcov_mem).2

/-- **BBH Semantic Cost Lower Bound for `∀Exp+Res` (`forallExpRes_size_ge_qbfCost`):**
For every closed `PCNF` `Φ` (arbitrary quantifier alternation), every general DAG `∀Exp+Res`
refutation `π` satisfies `qbfCost Φ ≤ π.size`. -/
theorem forallExpRes_size_ge_qbfCost {Φ : PCNF} (π : ForallExpResProof Φ) :
    qbfCost Φ ≤ π.size :=
  Nat.le_trans (qbfCost_le_qbfTotalCost Φ) (forallExpRes_size_ge_qbfTotalCost π)

/-- **BBH Semantic Cost Lower Bound for `Tree-∀Exp+Res` (`treeForallExpRes_size_ge_qbfCost`):**
For every closed `PCNF` `Φ` (arbitrary quantifier alternation), every `Tree-∀Exp+Res` refutation `π`
satisfies `qbfCost Φ ≤ qbfTotalCost Φ ≤ π.size`. -/
theorem treeForallExpRes_size_ge_qbfCost {Φ : PCNF} (π : TreeForallExpResProof Φ) :
    qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size := by
  have htot := forallExpRes_size_ge_qbfTotalCost π.toForallExpRes
  rw [treeForallExpRes_embeds_in_forallExpRes] at htot
  exact ⟨Nat.le_trans (qbfCost_le_qbfTotalCost Φ) htot, htot⟩

/-! ## Section 4: Bounded-Block `IR-calc` Capacity (`Π_2` Prefix) -/

private theorem irStepsValid_indexed_bbh {Φ : PCNF} {steps : List IRStep}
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

private theorem univLitsFalsifying_spec {P : Prefix} :
    ∀ (c : QClause) (ξ : List (Nat × Bool)),
      univLitsFalsifying P c = some ξ →
      ∀ l ∈ c, quantOf P l.var = some .univ →
        irLookup ξ l.var = some (!l.sign) := by
  intro c
  induction c with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ih =>
      intro ξ huf l hl hql
      dsimp only [univLitsFalsifying] at huf
      cases htl : univLitsFalsifying P tl with
      | none => rw [htl] at huf; cases huf
      | some acc =>
          rw [htl] at huf
          by_cases hhd_u : isUnivVar P hd.var = true
          · simp only [hhd_u, ↓reduceIte] at huf
            cases hlu : irLookup acc hd.var with
            | none =>
                rw [hlu] at huf
                simp only [Option.some.injEq] at huf; subst huf
                rcases List.mem_cons.mp hl with rfl | hmem
                · simp [irLookup]
                · by_cases hveq : l.var = hd.var
                  · have hacc := ih acc htl l hmem hql
                    rw [hveq] at hacc; rw [hacc] at hlu; cases hlu
                  · dsimp only [irLookup, List.find?]
                    simp only [beq_false_of_ne (Ne.symm hveq)]
                    exact ih acc htl l hmem hql
            | some b =>
                rw [hlu] at huf
                cases hb : (b == !hd.sign) with
                | false => simp [hb] at huf
                | true =>
                    simp only [hb, ↓reduceIte, Option.some.injEq] at huf; subst huf
                    rcases List.mem_cons.mp hl with rfl | hmem
                    · rw [hlu, beq_iff_eq.mp hb]
                    · exact ih acc htl l hmem hql
          · simp only [hhd_u, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at huf
            subst huf
            rcases List.mem_cons.mp hl with rfl | hmem
            · exfalso; apply hhd_u; simp [isUnivVar, hql]
            · exact ih acc htl l hmem hql

private theorem irClauseEq_mem_iff_bbh {c₁ c₂ : IRClause} (h : irClauseEq c₁ c₂ = true) (l : IRLit) :
    l ∈ c₁ ↔ l ∈ c₂ := by
  simp only [irClauseEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun hm => h.1 l hm, fun hm => h.2 l hm⟩

/-- **BBH Semantic Cost Lower Bound for `Π_2` `IR-calc` (`irCalc_pi2_size_ge_qbfCost`):**
On any `Π_2` formula `Φ` (`IsPi2PCNF Φ`), every `IRCalcProof Φ` satisfies
`qbfCost Φ ≤ qbfTotalCost Φ ≤ π.size`. -/
theorem irCalc_pi2_size_ge_qbfCost {Φ : PCNF} (hPi2 : IsPi2PCNF Φ) (π : IRCalcProof Φ) :
    qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size := by
  have hsteps := irStepsValid_indexed_bbh π.valid
  let evalIR (e : QAssign) (c : IRClause) : Bool := c.any fun l => e l.var == l.sign
  let stepFalsAxiom (e : QAssign) (s : IRStep) : Bool :=
    match s with
    | .axiomClause raw c =>
        decide (raw ∈ Φ.matrix) && (univLitsFalsifying Φ.qprefix raw).isSome && !evalIR e c
    | _ => false
  let stepUMap : IRStep → List (Nat × Bool)
    | .axiomClause raw _ => (univLitsFalsifying Φ.qprefix raw).getD []
    | _ => []
  let S : UnivStrategy Φ := {
    resp := fun u e =>
      match π.steps.find? (stepFalsAxiom e) with
      | some s => (irLookup (stepUMap s) u).getD false
      | none => false
    respects_prefix := fun u hu a₁ a₂ hag => by
      have hfind : π.steps.find? (stepFalsAxiom a₁) = π.steps.find? (stepFalsAxiom a₂) := by
        refine find?_congr_bbh fun s hs => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
        have hvk := hsteps k hk
        cases hs_eq : π.steps[k]'hk with
        | inst _ _ _ | resolve _ _ _ _ _ => rfl
        | axiomClause raw c =>
            rw [hs_eq] at hvk
            simp only [IRStep.isValid, Bool.and_eq_true] at hvk
            have hwf_c := hvk.1.2
            dsimp only [stepFalsAxiom, evalIR]
            have hcongr : c.any (fun l => a₁ l.var == l.sign) = c.any (fun l => a₂ l.var == l.sign) := by
              refine any_congr_bbh fun l hl => ?_
              have hwf_l := List.all_eq_true.mp hwf_c l hl
              have hqx : quantOf Φ.qprefix l.var = some .exist := by
                have hex := (Bool.and_eq_true_iff.mp hwf_l).1
                simp only [isExistVar, beq_iff_eq] at hex; exact hex
              rw [hag l.var hqx (hPi2 l.var u hqx hu)]
            rw [hcongr]
      rw [hfind]
  }
  have hex_ax : ∀ e : QAssign, ∃ s ∈ π.steps,
      π.steps.find? (stepFalsAxiom e) = some s ∧ stepFalsAxiom e s = true := by
    intro e
    have hpos : 0 < π.steps.length := π.one_le_size
    have hlast_lt : π.steps.length - 1 < π.steps.length := by omega
    have hlast_nil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
      rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
    let p : Nat → Bool := fun k =>
      if hk : k < π.steps.length then !evalIR e (π.steps[k]'hk).clause else false
    have hp_last : p (π.steps.length - 1) = true := by
      simp only [p, hlast_lt, ↓reduceDIte, hlast_nil, evalIR, List.any_nil, Bool.not_false]
    obtain ⟨m, hm_le, hpm, hm_min⟩ := exists_min_true_bbh p (π.steps.length - 1) hp_last
    have hm_lt : m < π.steps.length := by omega
    have hcm_f : evalIR e (π.steps[m]'hm_lt).clause = false := by
      simp only [p, hm_lt, ↓reduceDIte, Bool.not_eq_true'] at hpm; exact hpm
    have hprev_t : ∀ j (hj : j < m), evalIR e (π.steps[j]'(Nat.lt_trans hj hm_lt)).clause = true := by
      intro j hj
      have hf := hm_min j hj
      simp only [p, Nat.lt_trans hj hm_lt, ↓reduceDIte, Bool.not_eq_false'] at hf; exact hf
    have hvm := hsteps m hm_lt
    let prevM := (π.steps.take m).map IRStep.clause
    change (π.steps[m]'hm_lt).isValid Φ prevM = true at hvm
    have hm_ax : stepFalsAxiom e (π.steps[m]'hm_lt) = true := by
      cases hsm : π.steps[m]'hm_lt with
      | axiomClause raw c =>
          rw [hsm] at hvm hcm_f
          dsimp only [IRStep.isValid, IRStep.clause] at hvm hcm_f
          dsimp only [stepFalsAxiom]
          rcases huf : univLitsFalsifying Φ.qprefix raw with _ | ξ <;> rw [huf] at hvm
          · simp at hvm
          · simp only [Bool.and_eq_true] at hvm ⊢
            exact ⟨⟨hvm.1.1, rfl⟩, by simp [hcm_f]⟩
      | inst idx ξ c =>
          exfalso
          rw [hsm] at hvm hcm_f
          dsimp only [IRStep.isValid, IRStep.clause] at hvm hcm_f
          rcases hget : prevM[idx]? with _ | c₀ <;> rw [hget] at hvm
          · simp at hvm
          · have hidx : idx < m := by
              have := (List.getElem?_eq_some_iff.mp hget).1
              simp only [prevM, List.length_map, List.length_take] at this; omega
            have hc₀_eq : (π.steps[idx]'(Nat.lt_trans hidx hm_lt)).clause = c₀ := by
              have h := (List.getElem?_eq_some_iff.mp hget).2
              simpa only [prevM, List.getElem_map, List.getElem_take] using h
            obtain ⟨l, hl_c₀, hl_ev⟩ := List.any_eq_true.mp (hc₀_eq ▸ hprev_t idx hidx)
            have heq := (Bool.and_eq_true_iff.mp hvm).2
            have hin : irInstLit Φ.qprefix ξ l ∈ c :=
              (irClauseEq_mem_iff_bbh heq _).mpr (List.mem_map_of_mem hl_c₀)
            have ht : evalIR e c = true := List.any_eq_true.mpr ⟨irInstLit Φ.qprefix ξ l, hin, hl_ev⟩
            rw [ht] at hcm_f; cases hcm_f
      | resolve v τ iL iR c =>
          exfalso
          rw [hsm] at hvm hcm_f
          dsimp only [IRStep.isValid, IRStep.clause] at hvm hcm_f
          rcases hL : prevM[iL]? with _ | cL <;> rw [hL] at hvm
          · simp at hvm
          · rcases hR : prevM[iR]? with _ | cR <;> rw [hR] at hvm
            · simp at hvm
            · simp only [Bool.and_eq_true] at hvm
              have hiL : iL < m := by
                have := (List.getElem?_eq_some_iff.mp hL).1
                simp only [prevM, List.length_map, List.length_take] at this; omega
              have hiR : iR < m := by
                have := (List.getElem?_eq_some_iff.mp hR).1
                simp only [prevM, List.length_map, List.length_take] at this; omega
              have hcL_eq : (π.steps[iL]'(Nat.lt_trans hiL hm_lt)).clause = cL := by
                have h := (List.getElem?_eq_some_iff.mp hL).2
                simpa only [prevM, List.getElem_map, List.getElem_take] using h
              have hcR_eq : (π.steps[iR]'(Nat.lt_trans hiR hm_lt)).clause = cR := by
                have h := (List.getElem?_eq_some_iff.mp hR).2
                simpa only [prevM, List.getElem_map, List.getElem_take] using h
              have heq := hvm.2.2
              cases hv_e : e v with
              | false =>
                  obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp (hcL_eq ▸ hprev_t iL hiL)
                  have hne : l ≠ ⟨v, true, τ⟩ := fun h => by
                    rw [h, hv_e] at hle; cases hle
                  have hin : l ∈ c := (irClauseEq_mem_iff_bbh heq l).mpr
                    (List.mem_append_left _ (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩))
                  have ht : evalIR e c = true := List.any_eq_true.mpr ⟨l, hin, hle⟩
                  rw [ht] at hcm_f; cases hcm_f
              | true =>
                  obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp (hcR_eq ▸ hprev_t iR hiR)
                  have hne : l ≠ ⟨v, false, τ⟩ := fun h => by
                    rw [h, hv_e] at hle; cases hle
                  have hin : l ∈ c := (irClauseEq_mem_iff_bbh heq l).mpr
                    (List.mem_append_right _ (List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩))
                  have ht : evalIR e c = true := List.any_eq_true.mpr ⟨l, hin, hle⟩
                  rw [ht] at hcm_f; cases hcm_f
    rcases hf : π.steps.find? (stepFalsAxiom e) with _ | sFound
    · exact False.elim ((List.find?_eq_none.mp hf) (π.steps[m]'hm_lt) (List.getElem_mem hm_lt) hm_ax)
    · exact ⟨sFound, List.mem_of_find?_eq_some hf, rfl, List.find?_some hf⟩
  have hS_fals : S.falsifies := by
    intro e
    obtain ⟨s, hs_mem, hs_find, hs_ok⟩ := hex_ax e
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs_mem
    have hvk := hsteps k hk
    cases hsk : π.steps[k]'hk with
    | inst _ _ _ | resolve _ _ _ _ _ => rw [hsk] at hs_ok; cases hs_ok
    | axiomClause raw c =>
        rw [hsk] at hvk hs_ok hs_find
        simp only [IRStep.isValid, Bool.and_eq_true] at hvk
        rcases huf : univLitsFalsifying Φ.qprefix raw with _ | ξ <;> rw [huf] at hvk
        · cases hvk.2
        · have hraw_in : raw ∈ Φ.matrix := of_decide_eq_true hvk.1.1
          have hc_eq := hvk.2
          have hc_f : evalIR e c = false := by
            dsimp only [stepFalsAxiom] at hs_ok
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs_ok; exact hs_ok.2
          refine (evalMatrix_eq_false_iff Φ.matrix _).mpr
            ⟨raw, hraw_in, (QClause.eval_eq_false_iff raw _).mpr fun l hl => ?_⟩
          have hl_mem := Φ.wf_matrix raw hraw_in l hl
          dsimp only [QLit.eval, UnivStrategy.playAssign]
          rcases hql : quantOf Φ.qprefix l.var with _ | (_ | _)
          · exact False.elim ((quantOf_eq_none_iff_not_mem.mp hql) hl_mem)
          · simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            have hin_ax : ⟨l.var, l.sign, canonAnnot Φ.qprefix l.var ξ⟩ ∈
                irAxiomClause Φ.qprefix raw ξ := by
              dsimp only [irAxiomClause]
              exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [isExistVar, hql]⟩, rfl⟩
            have hin_c := (irClauseEq_mem_iff_bbh hc_eq _).mpr hin_ax
            cases hle : (e l.var == l.sign) with
            | false => rfl
            | true =>
                have ht : evalIR e c = true := List.any_eq_true.mpr ⟨_, hin_c, hle⟩
                rw [ht] at hc_f; cases hc_f
          · simp only [beq_self_eq_true, ↓reduceIte, S, hs_find, stepUMap, huf, Option.getD_some]
            rw [univLitsFalsifying_spec raw ξ huf l hl hql]
            cases l.sign <;> rfl
  let cover : List (List Bool) :=
    π.steps.map fun s => (univVars Φ.qprefix).map fun u => (irLookup (stepUMap s) u).getD false
  have hcov : ∀ e : QAssign, strategyBlockResponse S (univVars Φ.qprefix) e ∈ cover := by
    intro e
    obtain ⟨s, hs_mem, hs_find, _⟩ := hex_ax e
    refine List.mem_map.mpr ⟨s, hs_mem, ?_⟩
    dsimp only [strategyBlockResponse, S]
    simp only [hs_find]
  exact qbfTotalCost_le_of_winning_total_capacity hS_fals
    (by simp only [cover, List.length_map, IRCalcProof.size, Nat.le_refl]) hcov

/-! ## Section 5: `LD-Q-Res` Merged-Literal Star-Width Capacity (`Σ_3` Prefix) -/

/-- Count how many universal variables in `U` appear with merged polarity `.star` in `LDClause c`. -/
def ldStarCount (U : List Nat) (c : LDClause) : Nat :=
  (U.filter fun u => decide (⟨u, .star⟩ ∈ c)).length

/-- Maximum `.star`-literal width over universal block `U` across all clauses of `steps`. -/
def ldMaxStarWidth (U : List Nat) (steps : List LDStep) : Nat :=
  maxNatList (steps.map fun s => ldStarCount U s.clause)

/-- All Boolean response vectors on `U` compatible with `LDClause c`: non-star occurrences fix a
unique bit (`false` for `.pos`, `true` for `.neg`, `false` if absent), whereas each `.star`
occurrence permits both `false` and `true`. -/
def ldClauseCompatPatterns (c : LDClause) : List Nat → List (List Bool)
  | [] => [[]]
  | u :: us =>
      let rest := ldClauseCompatPatterns c us
      if decide (⟨u, .pos⟩ ∈ c) then rest.map (false :: ·)
      else if decide (⟨u, .neg⟩ ∈ c) then rest.map (true :: ·)
      else if decide (⟨u, .star⟩ ∈ c) then rest.map (false :: ·) ++ rest.map (true :: ·)
      else rest.map (false :: ·)

/-- Whenever `c` has unique variable names (`(c.map LDLit.var).Nodup`), `ldClauseCompatPatterns c U`
has exact cardinality `2 ^ ldStarCount U c`. -/
theorem ldClauseCompatPatterns_length {c : LDClause} (hnd : (c.map LDLit.var).Nodup) (U : List Nat) :
    (ldClauseCompatPatterns c U).length = 2 ^ ldStarCount U c := by
  induction U with
  | nil => rfl
  | cons u us ih =>
      dsimp only [ldClauseCompatPatterns, ldStarCount]
      rw [List.filter_cons]
      dsimp only [ldStarCount] at ih
      have huniq : ∀ p₁ p₂ : LDPol, ⟨u, p₁⟩ ∈ c → ⟨u, p₂⟩ ∈ c → p₁ = p₂ := by
        intro p₁ p₂ h₁ h₂
        obtain ⟨i₁, hi₁, heq₁⟩ := List.mem_iff_getElem.mp h₁
        obtain ⟨i₂, hi₂, heq₂⟩ := List.mem_iff_getElem.mp h₂
        let vs := c.map LDLit.var
        have hv : vs[i₁]'(by simp [vs]; exact hi₁) = vs[i₂]'(by simp [vs]; exact hi₂) := by
          simp only [vs, List.getElem_map, heq₁, heq₂]
        have hi : i₁ = i₂ := (List.Nodup.getElem_inj_iff hnd).mp hv
        subst hi
        have hEq : (⟨u, p₁⟩ : LDLit) = ⟨u, p₂⟩ := heq₁.symm.trans heq₂
        injection hEq
      by_cases hpos : ⟨u, .pos⟩ ∈ c
      · have hns : ⟨u, .star⟩ ∉ c := fun h => by cases huniq .pos .star hpos h
        simp only [decide_eq_true hpos, decide_eq_false hns, Bool.false_eq_true, ↓reduceIte,
          List.length_map, ih]
      · by_cases hneg : ⟨u, .neg⟩ ∈ c
        · have hns : ⟨u, .star⟩ ∉ c := fun h => by cases huniq .neg .star hneg h
          simp only [decide_eq_false hpos, decide_eq_true hneg, decide_eq_false hns,
            Bool.false_eq_true, ↓reduceIte, List.length_map, ih]
        · by_cases hst : ⟨u, .star⟩ ∈ c
          · simp only [decide_eq_false hpos, decide_eq_false hneg, decide_eq_true hst,
              Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map,
              List.length_cons, ih, Nat.pow_succ]
            omega
          · simp only [decide_eq_false hpos, decide_eq_false hneg, decide_eq_false hst,
              Bool.false_eq_true, ↓reduceIte, List.length_map, ih]

private theorem mem_ldClauseCompatPatterns_of_agree {c : LDClause} (U : List Nat) (f : QAssign)
    (hf : ∀ u ∈ U,
      (⟨u, .pos⟩ ∈ c → f u = false) ∧
      (⟨u, .pos⟩ ∉ c → ⟨u, .neg⟩ ∈ c → f u = true) ∧
      (⟨u, .pos⟩ ∉ c → ⟨u, .neg⟩ ∉ c → ⟨u, .star⟩ ∉ c → f u = false)) :
    U.map f ∈ ldClauseCompatPatterns c U := by
  induction U with
  | nil => exact List.mem_singleton.mpr rfl
  | cons u us ih =>
      have hrest := ih (fun w hw => hf w (List.mem_cons_of_mem _ hw))
      obtain ⟨h1, h2, h3⟩ := hf u List.mem_cons_self
      simp only [List.map_cons]
      dsimp only [ldClauseCompatPatterns]
      by_cases hpos : ⟨u, .pos⟩ ∈ c
      · simp only [decide_eq_true hpos, ↓reduceIte, h1 hpos]
        exact List.mem_map.mpr ⟨_, hrest, rfl⟩
      · by_cases hneg : ⟨u, .neg⟩ ∈ c
        · simp only [decide_eq_false hpos, decide_eq_true hneg, Bool.false_eq_true, ↓reduceIte,
            h2 hpos hneg]
          exact List.mem_map.mpr ⟨_, hrest, rfl⟩
        · by_cases hst : ⟨u, .star⟩ ∈ c
          · simp only [decide_eq_false hpos, decide_eq_false hneg, decide_eq_true hst,
              Bool.false_eq_true, ↓reduceIte]
            cases f u
            · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hrest, rfl⟩)
            · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hrest, rfl⟩)
          · simp only [decide_eq_false hpos, decide_eq_false hneg, decide_eq_false hst,
              Bool.false_eq_true, ↓reduceIte, h3 hpos hneg hst]
            exact List.mem_map.mpr ⟨_, hrest, rfl⟩

/-- Evaluate a non-star `LDLit` under assignment `a`. -/
private def ldLitEval (l : LDLit) (a : QAssign) : Bool :=
  match l.pol with
  | .pos => a l.var
  | .neg => !a l.var
  | .star => false

/-- Check whether `LDClause c` contains an outer existential literal in `sp.varsX` satisfied by `e`. -/
private def hasTrueXLit {Φ : PCNF} (sp : Sigma3Split Φ) (e : QAssign) (c : LDClause) : Bool :=
  c.any fun l => decide (l.var ∈ sp.varsX) && ldLitEval l e

/-- Single-step restriction of an `LD-Q-Res` proof on a `Σ_3` prefix by outer existential assignment `e`. -/
def stepRestrictLDByX {Φ : PCNF} (sp : Sigma3Split Φ) (e : QAssign)
    (cores : List (Option LDClause)) : LDStep → Option LDClause
  | .axiomClause c =>
      let nc := normLDClause (ldClauseFromQClause c)
      if hasTrueXLit sp e nc then none
      else some (nc.filter fun l => !decide (l.var ∈ sp.varsX))
  | .univRed u idx _ =>
      match cores.getD idx none with
      | none => none
      | some d₀ => some (d₀.filter fun l => l.var != u)
  | .ldResolve piv iL iR _ =>
      if decide (piv ∈ sp.varsX) then
        if e piv then cores.getD iR none else cores.getD iL none
      else
        match cores.getD iL none, cores.getD iR none with
        | none, _ => none
        | _, none => none
        | some dL, some dR =>
            if !decide (⟨piv, .pos⟩ ∈ dL) then some dL
            else if !decide (⟨piv, .neg⟩ ∈ dR) then some dR
            else some (ldMergeClauses dL dR piv)

/-- Sequentially compute the `X`-restricted star-free active cores across `steps`. -/
def restrictLDByX {Φ : PCNF} (sp : Sigma3Split Φ) (e : QAssign) (steps : List LDStep) :
    List (Option LDClause) :=
  steps.foldl (fun acc s => acc ++ [stepRestrictLDByX sp e acc s]) []

private theorem ldStepsValid_indexed_bbh {Φ : PCNF} {steps : List LDStep}
    (hv : ldStepsValid Φ [] steps = true) :
    ∀ k (hk : k < steps.length),
      (steps[k]'hk).isValid Φ ((steps.take k).map LDStep.clause) = true ∧
      ((steps[k]'hk).clause.map LDLit.var).Nodup ∧
      ldExistWellFormed Φ.qprefix (steps[k]'hk).clause = true ∧
      ∀ l ∈ (steps[k]'hk).clause, l.var ∈ prefixVars Φ.qprefix := by
  suffices h : ∀ (prev : List LDClause) (ss : List LDStep),
      (∀ c ∈ prev, (c.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix c = true ∧
        ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) →
      ldStepsValid Φ prev ss = true →
      ∀ k (hk : k < ss.length),
        (ss[k]'hk).isValid Φ (prev ++ (ss.take k).map LDStep.clause) = true ∧
        ((ss[k]'hk).clause.map LDLit.var).Nodup ∧
        ldExistWellFormed Φ.qprefix (ss[k]'hk).clause = true ∧
        ∀ l ∈ (ss[k]'hk).clause, l.var ∈ prefixVars Φ.qprefix by
    intro k hk; simpa using h [] steps (fun _ hm => by cases hm) hv k hk
  intro prev ss
  induction ss generalizing prev with
  | nil => intro _ _ _ hk; cases hk
  | cons s rest ih =>
      intro hprev hval k hk
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      have hswf := ldStep_preserves_wf hprev hs
      cases k with
      | zero =>
          simp only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero]
          exact ⟨hs, hswf.1, hswf.2.1, hswf.2.2⟩
      | succ k' =>
          have hprev' : ∀ c ∈ prev ++ [s.clause], (c.map LDLit.var).Nodup ∧
              ldExistWellFormed Φ.qprefix c = true ∧ ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix := by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev c h1
            · obtain rfl := List.mem_singleton.mp h2; exact hswf
          have h1 := ih (prev ++ [s.clause]) hprev' hrest k' (Nat.lt_of_succ_lt_succ hk)
          simpa [List.append_assoc] using h1

private theorem mem_ldMerge_approx {cL cR : LDClause} {piv : Nat} {l : LDLit}
    (hmem : l ∈ cL ∨ l ∈ cR) (hne : l.var ≠ piv) :
    l ∈ ldMergeClauses cL cR piv ∨ ⟨l.var, .star⟩ ∈ ldMergeClauses cL cR piv := by
  let comb := cL.filter (fun x => x.var != piv) ++ cR.filter (fun x => x.var != piv)
  have hl_comb : l ∈ comb := by
    rcases hmem with hL | hR
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hL, bne_iff_ne.mpr hne⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hR, bne_iff_ne.mpr hne⟩)
  obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 l hl_comb
  rcases hpy with hpeq | hst
  · have hy_eq : y = l := by cases y; cases l; dsimp at hvy hpeq; subst hvy hpeq; rfl
    exact Or.inl (hy_eq ▸ hy_in)
  · have hy_eq : y = ⟨l.var, .star⟩ := by cases y; dsimp at hvy hst; subst hvy hst; rfl
    exact Or.inr (hy_eq ▸ hy_in)

private theorem ldMerge_exact_nonStar_mem {cL cR : LDClause} {piv : Nat} {l : LDLit}
    (hL_ns : ∀ x ∈ cL, x.pol ≠ .star) (hR_ns : ∀ x ∈ cR, x.pol ≠ .star)
    (hcompat : ∀ x ∈ cL, ∀ y ∈ cR, x.var = y.var → x.var ≠ piv → x.pol = y.pol)
    (hndL : (cL.map LDLit.var).Nodup) (hndR : (cR.map LDLit.var).Nodup) :
    (∀ x ∈ ldMergeClauses cL cR piv, x.pol ≠ .star) ∧
    (l ∈ ldMergeClauses cL cR piv ↔
      (l ∈ cL ∧ l.var ≠ piv) ∨ (l ∈ cR ∧ l.var ≠ piv)) := by
  let comb := cL.filter (fun x => x.var != piv) ++ cR.filter (fun x => x.var != piv)
  have hcomb_ns : ∀ x ∈ comb, x.pol ≠ .star := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hL_ns x (List.mem_filter.mp h1).1
    · exact hR_ns x (List.mem_filter.mp h2).1
  have huniq : ∀ {c : LDClause}, (c.map LDLit.var).Nodup →
      ∀ x ∈ c, ∀ y ∈ c, x.var = y.var → x.pol = y.pol := by
    intro c hnd x hx y hy hxy
    obtain ⟨i, hi, heqi⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, heqj⟩ := List.mem_iff_getElem.mp hy
    let vs := c.map LDLit.var
    have hv : vs[i]'(by simp [vs]; exact hi) = vs[j]'(by simp [vs]; exact hj) := by
      simp only [vs, List.getElem_map, heqi, heqj, hxy]
    have hij := (List.Nodup.getElem_inj_iff hnd).mp hv
    subst hij
    exact congrArg LDLit.pol (heqi.symm.trans heqj)
  have hcomb_ag : ∀ x ∈ comb ++ [], ∀ y ∈ comb ++ [], x.var = y.var → x.pol = y.pol := by
    intro x hx y hy hxy
    rw [List.append_nil] at hx hy
    rcases List.mem_append.mp hx with hxL | hxR <;> rcases List.mem_append.mp hy with hyL | hyR
    · exact huniq hndL x (List.mem_filter.mp hxL).1 y (List.mem_filter.mp hyL).1 hxy
    · exact hcompat x (List.mem_filter.mp hxL).1 y (List.mem_filter.mp hyR).1 hxy
        (bne_iff_ne.mp (List.mem_filter.mp hxL).2)
    · exact (hcompat y (List.mem_filter.mp hyL).1 x (List.mem_filter.mp hxR).1 hxy.symm
        (bne_iff_ne.mp (List.mem_filter.mp hyL).2)).symm
    · exact huniq hndR x (List.mem_filter.mp hxR).1 y (List.mem_filter.mp hyR).1 hxy
  have hmem_iff := mem_foldl_mergeLitInto_compat comb [] hcomb_ns (fun _ h => by cases h) hcomb_ag
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' : x ∈ comb := ((hmem_iff x).mp hx).resolve_right (by intro h; cases h)
    exact hcomb_ns x hx'
  · dsimp only [ldMergeClauses, normLDClause]
    rw [hmem_iff l]
    simp only [comb, List.not_mem_nil, or_false, List.mem_append, List.mem_filter, bne_iff_ne]

private def restrictLDByXInv {Φ : PCNF} (sp : Sigma3Split Φ) (e : QAssign)
    (steps : List LDStep) (cores : List (Option LDClause)) : Prop :=
  cores.length = steps.length ∧
  ∀ k (hk : k < steps.length),
    let cK := (steps[k]'hk).clause
    match cores.getD k none with
    | none => hasTrueXLit sp e cK = true
    | some d =>
        (d.map LDLit.var).Nodup ∧
        (∀ l ∈ d, l.var ∉ sp.varsX) ∧
        (∀ l ∈ d, l.pol ≠ .star) ∧
        (∀ l ∈ d, l ∈ cK ∨ ⟨l.var, .star⟩ ∈ cK) ∧
        (∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix)

private theorem restrictLDByX_inv {Φ : PCNF} (sp : Sigma3Split Φ) (e : QAssign)
    (π : LDQResProof Φ) :
    restrictLDByXInv sp e π.steps (restrictLDByX sp e π.steps) := by
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  obtain ⟨hmem_all, hqX, hqU, hqT, _⟩ := sigma3_var_props sp
  have hsteps := ldStepsValid_indexed_bbh π.valid
  suffices hfold : ∀ (ss : List LDStep) (accSteps : List LDStep) (cores : List (Option LDClause)),
      (∀ (all : List LDStep), all = accSteps ++ ss →
        ∀ k (hk : k < all.length),
          (all[k]'hk).isValid Φ ((all.take k).map LDStep.clause) = true ∧
          ((all[k]'hk).clause.map LDLit.var).Nodup ∧
          ldExistWellFormed Φ.qprefix (all[k]'hk).clause = true ∧
          ∀ l ∈ (all[k]'hk).clause, l.var ∈ prefixVars Φ.qprefix) →
      restrictLDByXInv sp e accSteps cores →
      restrictLDByXInv sp e (accSteps ++ ss)
        (ss.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e cs s]) cores) by
    simpa only [restrictLDByX, List.nil_append] using
      hfold π.steps [] [] (fun all hall k hk => by subst hall; simpa only [List.nil_append] using hsteps k hk)
        ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  intro ss
  induction ss with
  | nil =>
      intro accSteps cores _ hinv
      simpa only [List.append_nil, List.foldl_nil] using hinv
  | cons s rest ih =>
      intro accSteps cores hall ⟨hlen, hk_inv⟩
      let all := accSteps ++ s :: rest
      let curIdx := accSteps.length
      have hcur_lt : curIdx < all.length := by simp [all, curIdx]
      obtain ⟨hsv, hnd_s, _, hwf_s⟩ := hall all rfl curIdx hcur_lt
      have hget_s : all[curIdx]'hcur_lt = s := by simp [all, curIdx]
      have htake_s : all.take curIdx = accSteps := by
        simp [all, curIdx]
      rw [hget_s] at hsv hnd_s hwf_s
      rw [htake_s] at hsv
      let prevCl := accSteps.map LDStep.clause
      have hprev_eq : ∀ {idx : Nat} {c₀ : LDClause}, prevCl[idx]? = some c₀ →
          ∃ hidx : idx < accSteps.length, (accSteps[idx]'hidx).clause = c₀ := by
        intro idx c₀ hg
        obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hg
        have hidx : idx < accSteps.length := by simpa only [prevCl, List.length_map] using hlt
        exact ⟨hidx, by simpa only [prevCl, List.getElem_map] using hval⟩
      let dNew := stepRestrictLDByX sp e cores s
      have hdNew_ok : match dNew with
          | none => hasTrueXLit sp e s.clause = true
          | some d =>
              (d.map LDLit.var).Nodup ∧
              (∀ l ∈ d, l.var ∉ sp.varsX) ∧
              (∀ l ∈ d, l.pol ≠ .star) ∧
              (∀ l ∈ d, l ∈ s.clause ∨ ⟨l.var, .star⟩ ∈ s.clause) ∧
              (∀ l ∈ d, l.var ∈ prefixVars Φ.qprefix) := by
        cases hs_eq : s with
        | axiomClause c =>
            rw [hs_eq] at hsv hnd_s hwf_s
            dsimp only [LDStep.isValid, LDStep.clause] at hsv hnd_s hwf_s
            dsimp only [dNew]; rw [hs_eq]; dsimp only [stepRestrictLDByX, LDStep.clause]
            cases htx : hasTrueXLit sp e (normLDClause (ldClauseFromQClause c)) with
            | true => simp only [↓reduceIte, htx]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hnt : isNonTaut c = true := (Bool.and_eq_true_iff.mp hsv).2
                refine ⟨nodup_map_filter' _ LDLit.var hnd_s,
                  fun l hl => by
                    have hf := (List.mem_filter.mp hl).2
                    simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hf,
                  fun l hl => by
                    have hm := (mem_normLDClause_of_nonTaut hnt l).mp (List.mem_filter.mp hl).1
                    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm
                    exact ldLitFromQLit_ne_star q,
                  fun l hl => Or.inl (List.mem_filter.mp hl).1,
                  fun l hl => hwf_s l (List.mem_filter.mp hl).1⟩
        | univRed u idx qc =>
            rw [hs_eq] at hsv hnd_s hwf_s
            dsimp only [LDStep.isValid, LDStep.clause] at hsv hnd_s hwf_s
            rcases hget : prevCl[idx]? with _ | c₀ <;> rw [hget] at hsv
            · cases hsv
            · obtain ⟨hidx, hc₀_eq⟩ := hprev_eq hget
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
              obtain ⟨⟨hu_u, _⟩, hqc_eq⟩ := hsv
              have hu_not_X : u ∉ sp.varsX := fun hx => by
                have := hqX u hx; simp only [isUnivVar, this] at hu_u; cases hu_u
              have hinv_idx := hk_inv idx hidx
              rw [hc₀_eq] at hinv_idx
              dsimp only [dNew]; rw [hs_eq]; dsimp only [stepRestrictLDByX, LDStep.clause]
              cases hcd : cores.getD idx none with
              | none =>
                  rw [hcd] at hinv_idx
                  obtain ⟨l, hl_c₀, hl_tx⟩ := List.any_eq_true.mp hinv_idx
                  obtain ⟨hlX, hlev⟩ := Bool.and_eq_true_iff.mp hl_tx
                  have hne_u : l.var ≠ u := fun h => hu_not_X (h ▸ of_decide_eq_true hlX)
                  refine List.any_eq_true.mpr ⟨l, ?_, hl_tx⟩
                  rw [hqc_eq]; exact List.mem_filter.mpr ⟨hl_c₀, bne_iff_ne.mpr hne_u⟩
              | some d₀ =>
                  rw [hcd] at hinv_idx
                  obtain ⟨hnd0, hnoX0, hns0, happ0, hwf0⟩ := hinv_idx
                  refine ⟨nodup_map_filter' _ LDLit.var hnd0,
                    fun l hl => hnoX0 l (List.mem_filter.mp hl).1,
                    fun l hl => hns0 l (List.mem_filter.mp hl).1,
                    fun l hl => ?_,
                    fun l hl => hwf0 l (List.mem_filter.mp hl).1⟩
                  obtain ⟨hl0, hne_u⟩ := List.mem_filter.mp hl
                  rw [hqc_eq]
                  rcases happ0 l hl0 with h1 | h2
                  · exact Or.inl (List.mem_filter.mpr ⟨h1, hne_u⟩)
                  · exact Or.inr (List.mem_filter.mpr ⟨h2, hne_u⟩)
        | ldResolve piv iL iR qc =>
            rw [hs_eq] at hsv hnd_s hwf_s
            dsimp only [LDStep.isValid, LDStep.clause] at hsv hnd_s hwf_s
            rcases hL : prevCl[iL]? with _ | cL <;> rw [hL] at hsv
            · cases hsv
            · rcases hR : prevCl[iR]? with _ | cR <;> rw [hR] at hsv
              · cases hsv
              · obtain ⟨hiL, hcL_eq⟩ := hprev_eq hL
                obtain ⟨hiR, hcR_eq⟩ := hprev_eq hR
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hsv
                obtain ⟨⟨⟨⟨⟨⟨hpiv_ex, hposL⟩, hnegR⟩, honlyL⟩, honlyR⟩, hcomp⟩, hqc_eq⟩ := hsv
                have hinvL := hk_inv iL hiL; rw [hcL_eq] at hinvL
                have hinvR := hk_inv iR hiR; rw [hcR_eq] at hinvR
                have hmerge_tx : ∀ (cP : LDClause) (hside : cP = cL ∨ cP = cR),
                    hasTrueXLit sp e cP = true →
                    (∀ l ∈ cP, l.var ∈ sp.varsX → l.var = piv → ldLitEval l e = false) →
                    hasTrueXLit sp e qc = true := by
                  intro cP hside htx hne_piv
                  obtain ⟨l, hl_cP, hl_ok⟩ := List.any_eq_true.mp htx
                  obtain ⟨hlX_b, hlev⟩ := Bool.and_eq_true_iff.mp hl_ok
                  have hne_p : l.var ≠ piv := fun h => by
                    rw [hne_piv l hl_cP (of_decide_eq_true hlX_b) h] at hlev; cases hlev
                  have hl_ex : isExistVar Φ.qprefix l.var = true := by
                    simp [isExistVar, hqX l.var (of_decide_eq_true hlX_b)]
                  have hns_l : l.pol ≠ .star := fun hst => by
                    dsimp only [ldLitEval] at hlev; rw [hst] at hlev; cases hlev
                  have hl_in_qc : l ∈ qc := by
                    rw [hqc_eq]
                    have hmem_pair : l ∈ cL ∨ l ∈ cR := hside.elim (fun h => Or.inl (h ▸ hl_cP))
                      (fun h => Or.inr (h ▸ hl_cP))
                    rcases mem_ldMerge_approx hmem_pair hne_p with hin | hst
                    · exact hin
                    · exfalso
                      have hwf_all := (hall all rfl curIdx hcur_lt).2.2.1
                      rw [hget_s, hs_eq] at hwf_all
                      dsimp only [LDStep.clause] at hwf_all
                      have hwf_l := List.all_eq_true.mp hwf_all ⟨l.var, .star⟩ (hqc_eq ▸ hst)
                      simp only [hl_ex, ↓reduceIte, Bool.and_eq_true] at hwf_l
                      cases hwf_l.1
                  exact List.any_eq_true.mpr ⟨l, hl_in_qc, hl_ok⟩
                dsimp only [dNew]; rw [hs_eq]; dsimp only [stepRestrictLDByX, LDStep.clause]
                by_cases hpivX : piv ∈ sp.varsX
                · simp only [decide_eq_true hpivX, ↓reduceIte]
                  cases he_p : e piv with
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hcL : cores.getD iL none with
                      | none =>
                          rw [hcL] at hinvL
                          exact hmerge_tx cL (Or.inl rfl) hinvL fun l hl _ hlv => by
                            have hp := (honlyL l hl).resolve_left (by simp [hlv])
                            dsimp only [ldLitEval]; rw [beq_iff_eq.mp hp, hlv, he_p]
                      | some dL =>
                          rw [hcL] at hinvL
                          obtain ⟨hndL, hnoXL, hnsL, happL, hwfL⟩ := hinvL
                          refine ⟨hndL, hnoXL, hnsL, fun l hl => ?_, hwfL⟩
                          have hne_p : l.var ≠ piv := fun h => hnoXL l hl (h ▸ hpivX)
                          rw [hqc_eq]
                          rcases happL l hl with h1 | h2
                          · exact mem_ldMerge_approx (Or.inl h1) hne_p
                          · rcases mem_ldMerge_approx (Or.inl h2) hne_p with hst | hst <;>
                              exact Or.inr hst
                  | true =>
                      simp only [↓reduceIte]
                      cases hcR : cores.getD iR none with
                      | none =>
                          rw [hcR] at hinvR
                          exact hmerge_tx cR (Or.inr rfl) hinvR fun l hl _ hlv => by
                            have hp := (honlyR l hl).resolve_left (by simp [hlv])
                            dsimp only [ldLitEval]; rw [beq_iff_eq.mp hp, hlv, he_p]; rfl
                      | some dR =>
                          rw [hcR] at hinvR
                          obtain ⟨hndR, hnoXR, hnsR, happR, hwfR⟩ := hinvR
                          refine ⟨hndR, hnoXR, hnsR, fun l hl => ?_, hwfR⟩
                          have hne_p : l.var ≠ piv := fun h => hnoXR l hl (h ▸ hpivX)
                          rw [hqc_eq]
                          rcases happR l hl with h1 | h2
                          · exact mem_ldMerge_approx (Or.inr h1) hne_p
                          · rcases mem_ldMerge_approx (Or.inr h2) hne_p with hst | hst <;>
                              exact Or.inr hst
                · simp only [decide_eq_false hpivX, Bool.false_eq_true, ↓reduceIte]
                  have hpivT : piv ∈ sp.varsT := by
                    have hpiv_in : piv ∈ prefixVars Φ.qprefix :=
                      mem_vars_of_quantOf_eq_some (by simp only [isExistVar, beq_iff_eq] at hpiv_ex; exact hpiv_ex)
                    rcases hmem_all piv hpiv_in with hx | hu | ht
                    · exact False.elim (hpivX hx)
                    · exfalso; have := (hqU piv hu).1; simp only [isExistVar, this] at hpiv_ex; cases hpiv_ex
                    · exact ht
                  cases hcL : cores.getD iL none with
                  | none =>
                      rw [hcL] at hinvL
                      exact hmerge_tx cL (Or.inl rfl) hinvL fun _ _ hlX hlv =>
                        False.elim (hpivX (hlv ▸ hlX))
                  | some dL =>
                      rw [hcL] at hinvL
                      cases hcR : cores.getD iR none with
                      | none =>
                          rw [hcR] at hinvR
                          exact hmerge_tx cR (Or.inr rfl) hinvR fun _ _ hlX hlv =>
                            False.elim (hpivX (hlv ▸ hlX))
                      | some dR =>
                          rw [hcR] at hinvR
                          obtain ⟨hndL, hnoXL, hnsL, happL, hwfL⟩ := hinvL
                          obtain ⟨hndR, hnoXR, hnsR, happR, hwfR⟩ := hinvR
                          have hcompat_d : ∀ x ∈ dL, ∀ y ∈ dR, x.var = y.var → x.var ≠ piv →
                              x.pol = y.pol := by
                            intro x hx y hy hxy hne_p
                            have hcomp_all := (Bool.and_eq_true_iff.mp
                              (Bool.and_eq_true_iff.mp hcomp).1).1
                            have hchk : ∀ lx ∈ cL, ∀ ly ∈ cR, lx.var = ly.var → lx.var ≠ piv →
                                lx.pol ≠ .star ∧ ly.pol ≠ .star ∧ lx.pol = ly.pol := by
                              intro lx hlx ly hly hlv hlp
                              have hc := List.all_eq_true.mp (List.all_eq_true.mp hcomp_all lx hlx) ly hly
                              have hne1 : (lx.var != ly.var) = false := by simp [hlv]
                              have heq2 : (lx.var == piv) = false := beq_false_of_ne hlp
                              simp only [hne1, heq2, Bool.false_eq_true, ↓reduceIte] at hc
                              rcases hmem_all lx.var ((hall all rfl iL (by simp [all, curIdx]; omega)).2.2.2 lx
                                (by
                                  have hgetL : all[iL]'(by simp [all, curIdx]; omega) =
                                      accSteps[iL]'hiL := by simp [all, List.getElem_append_left hiL]
                                  rwa [hgetL, hcL_eq])) with hlX | hlU | hlT
                              · have hex : isExistVar Φ.qprefix lx.var = true := by
                                  simp [isExistVar, hqX lx.var hlX]
                                simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
                                exact ⟨hc.1.1, hc.1.2, hc.2⟩
                              · have hnex : isExistVar Φ.qprefix lx.var = false := by
                                  simp [isExistVar, (hqU lx.var hlU).1]
                                have hlt_ut : levelOf Φ.qprefix lx.var < levelOf Φ.qprefix piv :=
                                  (hqU lx.var hlU).2 piv hpivT
                                simp only [hnex, Bool.false_eq_true, ↓reduceIte, hlt_ut,
                                  Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
                                exact ⟨hc.1.1, hc.1.2, hc.2⟩
                              · have hex : isExistVar Φ.qprefix lx.var = true := by
                                  simp [isExistVar, hqT lx.var hlT]
                                simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
                                exact ⟨hc.1.1, hc.1.2, hc.2⟩
                            rcases happL x hx with hx1 | hx2 <;> rcases happR y hy with hy1 | hy2
                            · exact (hchk x hx1 y hy1 hxy hne_p).2.2
                            · exact False.elim ((hchk x hx1 ⟨y.var, .star⟩ hy2 hxy hne_p).2.1 rfl)
                            · exact False.elim ((hchk ⟨x.var, .star⟩ hx2 y hy1 hxy hne_p).1 rfl)
                            · exact False.elim ((hchk ⟨x.var, .star⟩ hx2 ⟨y.var, .star⟩ hy2 hxy hne_p).1 rfl)
                          by_cases hpos_dL : ⟨piv, .pos⟩ ∈ dL
                          · by_cases hneg_dR : ⟨piv, .neg⟩ ∈ dR
                            · simp only [decide_eq_true hpos_dL, decide_eq_true hneg_dR,
                                Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              have hmg_spec := fun l =>
                                ldMerge_exact_nonStar_mem (l := l) hnsL hnsR hcompat_d hndL hndR
                              refine ⟨(normLDClause_spec _).1, ?_, (hmg_spec ⟨0, .pos⟩).1, ?_, ?_⟩
                              · intro l hl
                                rcases (hmg_spec l).2.mp hl with ⟨h1, _⟩ | ⟨h2, _⟩
                                · exact hnoXL l h1
                                · exact hnoXR l h2
                              · intro l hl
                                rw [hqc_eq]
                                rcases (hmg_spec l).2.mp hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
                                · rcases happL l h1 with ha | hb
                                  · exact mem_ldMerge_approx (Or.inl ha) hne
                                  · rcases mem_ldMerge_approx (Or.inl hb) hne with hst | hst <;> exact Or.inr hst
                                · rcases happR l h2 with ha | hb
                                  · exact mem_ldMerge_approx (Or.inr ha) hne
                                  · rcases mem_ldMerge_approx (Or.inr hb) hne with hst | hst <;> exact Or.inr hst
                              · intro l hl
                                rcases (hmg_spec l).2.mp hl with ⟨h1, _⟩ | ⟨h2, _⟩
                                · exact hwfL l h1
                                · exact hwfR l h2
                            · simp only [decide_eq_true hpos_dL, decide_eq_false hneg_dR,
                                Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                              refine ⟨hndR, hnoXR, hnsR, fun l hl => ?_, hwfR⟩
                              have hne_p : l.var ≠ piv := by
                                intro hlv
                                rcases happR l hl with h1 | h2
                                · have hp := beq_iff_eq.mp ((honlyR l h1).resolve_left (by simp [hlv]))
                                  have heq : l = ⟨piv, .neg⟩ := by cases l; dsimp at hlv hp; subst hlv hp; rfl
                                  exact hneg_dR (heq ▸ hl)
                                · have hp := beq_iff_eq.mp ((honlyR ⟨l.var, .star⟩ h2).resolve_left (by simp [hlv]))
                                  cases hp
                              rw [hqc_eq]
                              rcases happR l hl with h1 | h2
                              · exact mem_ldMerge_approx (Or.inr h1) hne_p
                              · rcases mem_ldMerge_approx (Or.inr h2) hne_p with hst | hst <;> exact Or.inr hst
                          · simp only [decide_eq_false hpos_dL, Bool.not_false, ↓reduceIte]
                            refine ⟨hndL, hnoXL, hnsL, fun l hl => ?_, hwfL⟩
                            have hne_p : l.var ≠ piv := by
                              intro hlv
                              rcases happL l hl with h1 | h2
                              · have hp := beq_iff_eq.mp ((honlyL l h1).resolve_left (by simp [hlv]))
                                have heq : l = ⟨piv, .pos⟩ := by cases l; dsimp at hlv hp; subst hlv hp; rfl
                                exact hpos_dL (heq ▸ hl)
                              · have hp := beq_iff_eq.mp ((honlyL ⟨l.var, .star⟩ h2).resolve_left (by simp [hlv]))
                                cases hp
                            rw [hqc_eq]
                            rcases happL l hl with h1 | h2
                            · exact mem_ldMerge_approx (Or.inl h1) hne_p
                            · rcases mem_ldMerge_approx (Or.inl h2) hne_p with hst | hst <;> exact Or.inr hst
      have hinv' : restrictLDByXInv sp e (accSteps ++ [s]) (cores ++ [dNew]) := by
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun k hk => ?_⟩
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < accSteps.length
        · have hk_c : k < cores.length := by omega
          simp only [List.getElem_append_left hlt, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hk_c]
          simpa only [List.getD_eq_getElem?_getD] using hk_inv k hlt
        · have hkeq : k = accSteps.length := by omega
          subst hkeq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_singleton]
          rw [← hlen]
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hdNew_ok
      have hrec := ih (accSteps ++ [s]) (cores ++ [dNew])
        (fun all' hall' k hk => hall all' (by simpa only [List.append_assoc, List.singleton_append] using hall') k hk)
        hinv'
      simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using hrec

private theorem restrictLDByX_congr {Φ : PCNF} (sp : Sigma3Split Φ) {e₁ e₂ : QAssign}
    (hag : ∀ x ∈ sp.varsX, e₁ x = e₂ x) (steps : List LDStep) :
    restrictLDByX sp e₁ steps = restrictLDByX sp e₂ steps := by
  have hstep : ∀ cores s, stepRestrictLDByX sp e₁ cores s = stepRestrictLDByX sp e₂ cores s := by
    intro cores s
    cases s with
    | axiomClause c =>
        have htx : hasTrueXLit sp e₁ (normLDClause (ldClauseFromQClause c)) =
            hasTrueXLit sp e₂ (normLDClause (ldClauseFromQClause c)) := by
          refine any_congr_bbh fun l _ => ?_
          by_cases hx : l.var ∈ sp.varsX
          · simp only [decide_eq_true hx, Bool.true_and, ldLitEval, hag l.var hx]
          · simp only [decide_eq_false hx, Bool.false_and]
        dsimp only [stepRestrictLDByX]
        rw [htx]
    | univRed _ _ _ => rfl
    | ldResolve piv _ _ _ =>
        dsimp only [stepRestrictLDByX]
        by_cases hx : piv ∈ sp.varsX
        · simp only [decide_eq_true hx, ↓reduceIte, hag piv hx]
        · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
  suffices h : ∀ (ss : List LDStep) (acc : List (Option LDClause)),
      ss.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e₁ cs s]) acc =
      ss.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e₂ cs s]) acc from h steps []
  intro ss; induction ss with
  | nil => intro _; rfl
  | cons s rest ih => intro acc; simp only [List.foldl_cons, hstep, ih]

/-- **BBH/BBM `Σ_3` Star-Width Strategy Extractor for `LD-Q-Res`:**
Selects the earliest `T`-free active core `d_m` of `restrictLDByX sp e π.steps` and uses the
clause-level polarity of `C_m` for non-star literals and `d_m` for `.star` literals. -/
def extractBBHLDQResSigma3Strategy {Φ : PCNF} (sp : Sigma3Split Φ) (π : LDQResProof Φ) :
    UnivStrategy Φ where
  resp u e :=
    let cores := restrictLDByX sp e π.steps
    let isTFree (k : Nat) : Bool :=
      match cores.getD k none with
      | none => false
      | some d => d.all fun l => !decide (l.var ∈ sp.varsT)
    let m := ((List.range π.steps.length).find? isTFree).getD (π.steps.length - 1)
    let cM := (π.steps.getD m (.axiomClause [])).clause
    let dM := (cores.getD m none).getD []
    if decide (⟨u, .pos⟩ ∈ cM) then false
    else if decide (⟨u, .neg⟩ ∈ cM) then true
    else if decide (⟨u, .star⟩ ∈ cM) then !decide (⟨u, .pos⟩ ∈ dM)
    else false
  respects_prefix u hu a₁ a₂ hag := by
    obtain ⟨_, hqX, hqU, _, huniv_in_U⟩ := sigma3_var_props sp
    have hu_in_U : u ∈ sp.varsU := huniv_in_U u hu
    have hagX : ∀ x ∈ sp.varsX, a₁ x = a₂ x := by
      intro x hx
      refine hag x (hqX x hx) ?_
      obtain ⟨hdis_xu, _, _, _⟩ := sigma3_disjoint sp
      have hP_eq : Φ.qprefix =
          sp.varsX.map (Quant.exist, ·) ++ (sp.varsU.map (Quant.univ, ·) ++
            sp.varsT.map (Quant.exist, ·)) := by
        rw [sp.qprefix_eq, List.append_assoc]
      have hx_in : x ∈ prefixVars (sp.varsX.map (Quant.exist, ·)) := by
        rw [prefixVars_map_const_eq]; exact hx
      have hu_nin : u ∉ prefixVars (sp.varsX.map (Quant.exist, ·)) := by
        rw [prefixVars_map_const_eq]; exact fun h => hdis_xu u h hu_in_U
      have hlx : levelOf Φ.qprefix x < (sp.varsX.map (Quant.exist, ·)).length := by
        rw [hP_eq, levelOf_append_left hx_in]
        exact levelOf_lt_length_iff_mem_vars.mpr hx_in
      have hlu : (sp.varsX.map (Quant.exist, ·)).length ≤ levelOf Φ.qprefix u := by
        rw [hP_eq, levelOf_append_right hu_nin]; omega
      omega
    rw [restrictLDByX_congr sp hagX π.steps]

/-- **`LD-Q-Res` `Σ_3` Star-Width Semantic Capacity Theorem (`ldQRes_sigma3_star_capacity_bound`):**
On any `Σ_3` `PCNF` (`sp : Sigma3Split Φ`), every `LD-Q-Res` refutation `π` satisfies
`qbfCost Φ ≤ π.size * 2 ^ ldMaxStarWidth sp.varsU π.steps`. -/
theorem ldQRes_sigma3_star_capacity_bound {Φ : PCNF} (sp : Sigma3Split Φ) (π : LDQResProof Φ) :
    qbfCost Φ ≤ π.size * 2 ^ ldMaxStarWidth sp.varsU π.steps := by
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  obtain ⟨hmem_all, hqX, hqU, hqT, huniv_in_U⟩ := sigma3_var_props sp
  have hsteps := ldStepsValid_indexed_bbh π.valid
  let S := extractBBHLDQResSigma3Strategy sp π
  have hS_fals : S.falsifies := by
    intro e
    cases hmat : evalMatrix Φ.matrix (S.playAssign e) with
    | false => rfl
    | true =>
        exfalso
        let cores := restrictLDByX sp e π.steps
        have hinv := restrictLDByX_inv sp e π
        have hpos : 0 < π.steps.length := π.one_le_size
        have hlast_lt : π.steps.length - 1 < π.steps.length := by omega
        have hlast_nil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
          rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
        have hlast_core : cores.getD (π.steps.length - 1) none = some [] := by
          have h := hinv.2 (π.steps.length - 1) hlast_lt
          rw [hlast_nil] at h
          cases hc : cores.getD (π.steps.length - 1) none with
          | none => rw [hc] at h; cases h
          | some d =>
              rw [hc] at h
              cases d with
              | nil => rfl
              | cons l _ =>
                  rcases h.2.2.2.1 l List.mem_cons_self with h1 | h2
                  · cases h1
                  · cases h2
        let isTFree (k : Nat) : Bool :=
          match cores.getD k none with
          | none => false
          | some d => d.all fun l => !decide (l.var ∈ sp.varsT)
        have htf_last : isTFree (π.steps.length - 1) = true := by
          simp only [isTFree, hlast_core, List.all_nil]
        obtain ⟨m, hm_le, hm_tf, hm_min⟩ := exists_min_true_bbh isTFree (π.steps.length - 1) htf_last
        have hm_lt : m < π.steps.length := by omega
        have hfind_eq : (List.range π.steps.length).find? isTFree = some m := by
          have haux : ∀ (s len : Nat), s ≤ m → m < s + len →
              (∀ j, s ≤ j → j < m → isTFree j = false) →
              (List.range' s len).find? isTFree = some m := by
            intro s len; induction len generalizing s with
            | zero => intro _ hlt _; omega
            | succ len ih =>
                intro hs hlt hf
                dsimp only [List.range', List.find?]
                by_cases hsm : s = m
                · subst hsm; rw [hm_tf]
                · rw [hf s (Nat.le_refl s) (by omega)]
                  exact ih (s + 1) (by omega) (by omega) (fun j hj1 hj2 => hf j (by omega) hj2)
          rw [List.range_eq_range']
          exact haux 0 π.steps.length (Nat.zero_le m) (by omega) (fun j _ hj => hm_min j hj)
        let A := S.playAssign e
        have hA_X : ∀ x ∈ sp.varsX, A x = e x := by
          intro x hx; dsimp only [A, UnivStrategy.playAssign]; rw [hqX x hx]; rfl
        have hall_sat : ∀ j (hj_le : j ≤ m),
            ∀ d, cores.getD j none = some d →
              d.any (fun l => ldLitEval l A) = true := by
          intro j
          induction j using Nat.strongRecOn with
          | ind j ih =>
              intro hj_le d hcd
              have hj_lt : j < π.steps.length := Nat.lt_of_le_of_lt hj_le hm_lt
              have hj_eq_step : cores.getD j none =
                  stepRestrictLDByX sp e (cores.take j) (π.steps[j]'hj_lt) := by
                suffices hgen : ∀ (ss : List LDStep) (acc : List (Option LDClause)) (k : Nat)
                    (hk : k < ss.length),
                    (ss.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e cs s]) acc).getD
                      (acc.length + k) none =
                    stepRestrictLDByX sp e
                      ((ss.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e cs s]) acc).take
                        (acc.length + k)) (ss[k]'hk) by
                  simpa only [cores, restrictLDByX, List.length_nil, Nat.zero_add] using
                    hgen π.steps [] j hj_lt
                intro ss; induction ss with
                | nil => intro _ _ hk; cases hk
                | cons s0 rest ihs =>
                    intro acc k hk
                    cases k with
                    | zero =>
                        have hlen_pre : ∀ (ts : List LDStep) (a0 : List (Option LDClause)) (i : Nat),
                            i < a0.length →
                            (ts.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e cs s]) a0).getD i none =
                              a0.getD i none ∧
                            (ts.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e cs s]) a0).take a0.length =
                              a0 := by
                          intro ts; induction ts with
                          | nil => intro a0 _ _; exact ⟨rfl, List.take_length⟩
                          | cons t0 ts' iht =>
                              intro a0 i hi
                              have hlt1 : i < (a0 ++ [stepRestrictLDByX sp e a0 t0]).length := by
                                simp; omega
                              obtain ⟨hg1, htk1⟩ := iht (a0 ++ [stepRestrictLDByX sp e a0 t0]) i hlt1
                              refine ⟨?_, ?_⟩
                              · simp only [List.foldl_cons, hg1, List.getD_eq_getElem?_getD,
                                  List.getElem?_append_left hi]
                              · have htk_le : ((ts'.foldl _ (a0 ++ [stepRestrictLDByX sp e a0 t0])).take
                                    (a0 ++ [stepRestrictLDByX sp e a0 t0]).length).take a0.length =
                                    (a0 ++ [stepRestrictLDByX sp e a0 t0]).take a0.length :=
                                  congrArg (List.take a0.length) htk1
                                rw [List.take_take, Nat.min_eq_left (by simp),
                                  List.take_append_of_le_length (Nat.le_refl _), List.take_length] at htk_le
                                exact htk_le
                        let a1 := acc ++ [stepRestrictLDByX sp e acc s0]
                        obtain ⟨hg1, htk1⟩ := hlen_pre rest a1 acc.length (by simp [a1])
                        have htk_acc : (rest.foldl (fun cs s => cs ++ [stepRestrictLDByX sp e cs s]) a1).take
                            acc.length = acc := by
                          have := congrArg (List.take acc.length) htk1
                          rw [List.take_take, Nat.min_eq_left (by simp [a1])] at this
                          simpa only [a1, List.take_append_of_le_length (Nat.le_refl _),
                            List.take_length] using this
                        dsimp only [a1] at hg1 htk_acc
                        simp only [Nat.add_zero, List.foldl_cons, List.getElem_cons_zero, hg1, htk_acc]
                        simp only [List.getD_eq_getElem?_getD,
                          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                          List.getElem?_cons_zero, Option.getD_some]
                    | succ k' =>
                        have h1 := ihs (acc ++ [stepRestrictLDByX sp e acc s0]) k'
                          (Nat.lt_of_succ_lt_succ hk)
                        have hidx : (acc ++ [stepRestrictLDByX sp e acc s0]).length + k' =
                            acc.length + (k' + 1) := by simp; omega
                        simpa only [List.foldl_cons, List.getElem_cons_succ, hidx] using h1
              obtain ⟨hvj, _, _, _⟩ := hsteps j hj_lt
              let prevJ := (π.steps.take j).map LDStep.clause
              change (π.steps[j]'hj_lt).isValid Φ prevJ = true at hvj
              rw [hcd] at hj_eq_step
              cases hsj : π.steps[j]'hj_lt with
              | axiomClause c =>
                  rw [hsj] at hvj hj_eq_step
                  dsimp only [LDStep.isValid, stepRestrictLDByX] at hvj hj_eq_step
                  obtain ⟨hc_in_b, hnt⟩ := Bool.and_eq_true_iff.mp hvj
                  cases htx : hasTrueXLit sp e (normLDClause (ldClauseFromQClause c))
                  · simp only [htx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hj_eq_step
                    have hsat_c := (evalMatrix_eq_true_iff Φ.matrix A).mp hmat c (of_decide_eq_true hc_in_b)
                    obtain ⟨ql, hql_c, hql_ev⟩ := (QClause.eval_eq_true_iff c A).mp hsat_c
                    have hl_nc : ldLitFromQLit ql ∈ normLDClause (ldClauseFromQClause c) :=
                      (mem_normLDClause_of_nonTaut hnt _).mpr (List.mem_map_of_mem hql_c)
                    have hl_eval : ldLitEval (ldLitFromQLit ql) A = true := by
                      rcases ql with ⟨qv, qs⟩; dsimp only [QLit.eval] at hql_ev
                      cases qs <;> cases hqA : A qv <;> rw [hqA] at hql_ev
                      · simp only [ldLitFromQLit, Bool.false_eq_true, ↓reduceIte, ldLitEval, hqA]; rfl
                      · cases hql_ev
                      · cases hql_ev
                      · simp only [ldLitFromQLit, ↓reduceIte, ldLitEval, hqA]
                    have hl_not_X : (ldLitFromQLit ql).var ∉ sp.varsX := by
                      intro hx
                      have hl_eval_e : ldLitEval (ldLitFromQLit ql) e = true := by
                        dsimp only [ldLitEval] at hl_eval ⊢
                        rw [← hA_X (ldLitFromQLit ql).var hx]; exact hl_eval
                      have ht : hasTrueXLit sp e (normLDClause (ldClauseFromQClause c)) = true :=
                        List.any_eq_true.mpr ⟨ldLitFromQLit ql, hl_nc,
                          Bool.and_eq_true_iff.mpr ⟨decide_eq_true hx, hl_eval_e⟩⟩
                      rw [ht] at htx; cases htx
                    refine List.any_eq_true.mpr ⟨ldLitFromQLit ql, ?_, hl_eval⟩
                    rw [hj_eq_step]
                    exact List.mem_filter.mpr ⟨hl_nc, by simp [hl_not_X]⟩
                  · simp only [htx, ↓reduceIte] at hj_eq_step; cases hj_eq_step
              | univRed uRed idx qc =>
                  rw [hsj] at hvj hj_eq_step
                  dsimp only [LDStep.isValid, stepRestrictLDByX] at hvj hj_eq_step
                  rcases hget : prevJ[idx]? with _ | c₀ <;> rw [hget] at hvj
                  · cases hvj
                  · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      Bool.not_eq_true', decide_eq_true_eq] at hvj
                    obtain ⟨⟨hu_u, hlev_c₀⟩, _⟩ := hvj
                    have hidx_j : idx < j := by
                      have := (List.getElem?_eq_some_iff.mp hget).1
                      simp only [prevJ, List.length_map, List.length_take] at this; omega
                    have hc₀_eq : (π.steps[idx]'(Nat.lt_trans hidx_j hj_lt)).clause = c₀ := by
                      have h := (List.getElem?_eq_some_iff.mp hget).2
                      simpa only [prevJ, List.getElem_map, List.getElem_take] using h
                    have htake_idx : (cores.take j).getD idx none = cores.getD idx none := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx_j]
                    rw [htake_idx] at hj_eq_step
                    cases hc_idx : cores.getD idx none with
                    | none => rw [hc_idx] at hj_eq_step; cases hj_eq_step
                    | some d₀ =>
                        exfalso
                        have hmin_idx := hm_min idx (by omega)
                        dsimp only [isTFree] at hmin_idx
                        rw [hc_idx] at hmin_idx
                        obtain ⟨l, hl_d₀, hl_T⟩ := list_all_eq_false_iff.mp hmin_idx
                        simp only [Bool.not_eq_false', decide_eq_true_eq] at hl_T
                        have hinv_idx := hinv.2 idx (Nat.lt_trans hidx_j hj_lt)
                        rw [hc_idx, hc₀_eq] at hinv_idx
                        have hlu : levelOf Φ.qprefix uRed < levelOf Φ.qprefix l.var := by
                          have hu_in_U : uRed ∈ sp.varsU :=
                            huniv_in_U uRed (by simp only [isUnivVar, beq_iff_eq] at hu_u; exact hu_u)
                          exact (hqU uRed hu_in_U).2 l.var hl_T
                        have hle_ex : ∀ l' ∈ c₀, l'.var = l.var → False := fun l' hl' hlv => by
                          rcases hlev_c₀ l' hl' with hne | hlt
                          · simp only [isExistVar, hlv, hqT l.var hl_T] at hne; cases hne
                          · rw [hlv] at hlt; omega
                        rcases hinv_idx.2.2.2.1 l hl_d₀ with h1 | h2
                        · exact hle_ex l h1 rfl
                        · exact hle_ex ⟨l.var, .star⟩ h2 rfl
              | ldResolve piv iL iR qc =>
                  rw [hsj] at hvj hj_eq_step
                  dsimp only [LDStep.isValid, stepRestrictLDByX] at hvj hj_eq_step
                  rcases hL : prevJ[iL]? with _ | cL <;> rw [hL] at hvj
                  · cases hvj
                  · rcases hR : prevJ[iR]? with _ | cR <;> rw [hR] at hvj
                    · cases hvj
                    · have hiL : iL < j := by
                        have := (List.getElem?_eq_some_iff.mp hL).1
                        simp only [prevJ, List.length_map, List.length_take] at this; omega
                      have hiR : iR < j := by
                        have := (List.getElem?_eq_some_iff.mp hR).1
                        simp only [prevJ, List.length_map, List.length_take] at this; omega
                      have htkL : (cores.take j).getD iL none = cores.getD iL none := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiL]
                      have htkR : (cores.take j).getD iR none = cores.getD iR none := by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiR]
                      rw [htkL, htkR] at hj_eq_step
                      by_cases hpivX : piv ∈ sp.varsX
                      · simp only [decide_eq_true hpivX, ↓reduceIte] at hj_eq_step
                        cases he : e piv with
                        | false =>
                            simp only [he, Bool.false_eq_true, ↓reduceIte] at hj_eq_step
                            exact ih iL hiL (by omega) d hj_eq_step.symm
                        | true =>
                            simp only [he, ↓reduceIte] at hj_eq_step
                            exact ih iR hiR (by omega) d hj_eq_step.symm
                      · simp only [decide_eq_false hpivX, Bool.false_eq_true, ↓reduceIte] at hj_eq_step
                        cases hcL : cores.getD iL none with
                        | none => rw [hcL] at hj_eq_step; cases hj_eq_step
                        | some dL =>
                            rw [hcL] at hj_eq_step
                            cases hcR : cores.getD iR none with
                            | none => rw [hcR] at hj_eq_step; cases hj_eq_step
                            | some dR =>
                                rw [hcR] at hj_eq_step
                                by_cases hpL : ⟨piv, .pos⟩ ∈ dL
                                · by_cases hnR : ⟨piv, .neg⟩ ∈ dR
                                  · simp only [decide_eq_true hpL, decide_eq_true hnR,
                                      Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                      Option.some.injEq] at hj_eq_step
                                    have hsatL := ih iL hiL (by omega) dL hcL
                                    have hsatR := ih iR hiR (by omega) dR hcR
                                    have hinv_m := hinv.2 j hj_lt; rw [hcd] at hinv_m
                                    have hinvL := hinv.2 iL (Nat.lt_trans hiL hj_lt); rw [hcL] at hinvL
                                    have hinvR := hinv.2 iR (Nat.lt_trans hiR hj_lt); rw [hcR] at hinvR
                                    cases hpv : A piv with
                                    | false =>
                                        obtain ⟨l, hl_dL, hl_ev⟩ := List.any_eq_true.mp hsatL
                                        have hne_p : l.var ≠ piv := by
                                          intro hlv
                                          obtain ⟨a1, ha1, hq1⟩ := List.mem_iff_getElem.mp hl_dL
                                          obtain ⟨a2, ha2, hq2⟩ := List.mem_iff_getElem.mp hpL
                                          let vs := dL.map LDLit.var
                                          have hv : vs[a1]'(by simp [vs]; exact ha1) =
                                              vs[a2]'(by simp [vs]; exact ha2) := by
                                            simp only [vs, List.getElem_map, hq1, hq2, hlv]
                                          have ha : a1 = a2 := (List.Nodup.getElem_inj_iff hinvL.1).mp hv
                                          subst ha
                                          have hlp : l = ⟨piv, .pos⟩ := hq1.symm.trans hq2
                                          rw [hlp] at hl_ev; simp [ldLitEval, hpv] at hl_ev
                                        rcases mem_ldMerge_approx (cL := dL) (cR := dR) (Or.inl hl_dL)
                                          hne_p with hin | hst
                                        · exact List.any_eq_true.mpr ⟨l, hj_eq_step ▸ hin, hl_ev⟩
                                        · exact False.elim (hinv_m.2.2.1 _ (hj_eq_step ▸ hst) rfl)
                                    | true =>
                                        obtain ⟨l, hl_dR, hl_ev⟩ := List.any_eq_true.mp hsatR
                                        have hne_p : l.var ≠ piv := by
                                          intro hlv
                                          obtain ⟨a1, ha1, hq1⟩ := List.mem_iff_getElem.mp hl_dR
                                          obtain ⟨a2, ha2, hq2⟩ := List.mem_iff_getElem.mp hnR
                                          let vs := dR.map LDLit.var
                                          have hv : vs[a1]'(by simp [vs]; exact ha1) =
                                              vs[a2]'(by simp [vs]; exact ha2) := by
                                            simp only [vs, List.getElem_map, hq1, hq2, hlv]
                                          have ha : a1 = a2 := (List.Nodup.getElem_inj_iff hinvR.1).mp hv
                                          subst ha
                                          have hlp : l = ⟨piv, .neg⟩ := hq1.symm.trans hq2
                                          rw [hlp] at hl_ev; simp [ldLitEval, hpv] at hl_ev
                                        rcases mem_ldMerge_approx (cL := dL) (cR := dR) (Or.inr hl_dR)
                                          hne_p with hin | hst
                                        · exact List.any_eq_true.mpr ⟨l, hj_eq_step ▸ hin, hl_ev⟩
                                        · exact False.elim (hinv_m.2.2.1 _ (hj_eq_step ▸ hst) rfl)
                                  · simp only [decide_eq_true hpL, decide_eq_false hnR,
                                      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                                      Option.some.injEq] at hj_eq_step
                                    rw [hj_eq_step]; exact ih iR hiR (by omega) dR hcR
                                · simp only [decide_eq_false hpL, Bool.not_false, ↓reduceIte,
                                    Option.some.injEq] at hj_eq_step
                                  rw [hj_eq_step]; exact ih iL hiL (by omega) dL hcL
        cases hcm : cores.getD m none with
        | none => dsimp only [isTFree] at hm_tf; rw [hcm] at hm_tf; cases hm_tf
        | some dM =>
            have hinv_m := hinv.2 m hm_lt; rw [hcm] at hinv_m
            obtain ⟨hndM, hnoXM, hnsM, happM, hwfM⟩ := hinv_m
            have hnoTM : ∀ l ∈ dM, l.var ∉ sp.varsT := by
              intro l hl ht
              dsimp only [isTFree] at hm_tf; rw [hcm] at hm_tf
              have := List.all_eq_true.mp hm_tf l hl
              simp [ht] at this
            obtain ⟨l, hl_dM, hl_ev⟩ := List.any_eq_true.mp (hall_sat m (Nat.le_refl m) dM hcm)
            have hlU : l.var ∈ sp.varsU := by
              rcases hmem_all l.var (hwfM l hl_dM) with hX | hU | hT
              · exact False.elim (hnoXM l hl_dM hX)
              · exact hU
              · exact False.elim (hnoTM l hl_dM hT)
            have hA_l : A l.var = S.resp l.var e := by
              dsimp only [A, UnivStrategy.playAssign]
              rw [(hqU l.var hlU).1]; simp
            have hget_m : (π.steps.getD m (.axiomClause [])).clause = (π.steps[m]'hm_lt).clause := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
            have hS_l : S.resp l.var e =
                if decide (⟨l.var, .pos⟩ ∈ (π.steps[m]'hm_lt).clause) then false
                else if decide (⟨l.var, .neg⟩ ∈ (π.steps[m]'hm_lt).clause) then true
                else if decide (⟨l.var, .star⟩ ∈ (π.steps[m]'hm_lt).clause) then
                  !decide (⟨l.var, .pos⟩ ∈ dM)
                else false := by
              dsimp only [S, extractBBHLDQResSigma3Strategy]
              have hf : (List.range π.steps.length).find? (fun k =>
                  match (restrictLDByX sp e π.steps).getD k none with
                  | none => false
                  | some d => d.all fun l => !decide (l.var ∈ sp.varsT)) = some m := hfind_eq
              simp only [hf, Option.getD_some, hget_m]
              have hcm' : (restrictLDByX sp e π.steps).getD m none = some dM := hcm
              simp only [hcm', Option.getD_some]
            have hnd_cM := (hsteps m hm_lt).2.1
            have huniq_cM : ∀ p₁ p₂ : LDPol,
                ⟨l.var, p₁⟩ ∈ (π.steps[m]'hm_lt).clause →
                ⟨l.var, p₂⟩ ∈ (π.steps[m]'hm_lt).clause → p₁ = p₂ := by
              intro p₁ p₂ h1 h2
              obtain ⟨i1, hi1, he1⟩ := List.mem_iff_getElem.mp h1
              obtain ⟨i2, hi2, he2⟩ := List.mem_iff_getElem.mp h2
              let vs := (π.steps[m]'hm_lt).clause.map LDLit.var
              have hv : vs[i1]'(by simp [vs]; exact hi1) = vs[i2]'(by simp [vs]; exact hi2) := by
                simp only [vs, List.getElem_map, he1, he2]
              have hi : i1 = i2 := (List.Nodup.getElem_inj_iff hnd_cM).mp hv
              subst hi
              exact congrArg LDLit.pol (he1.symm.trans he2)
            rcases l with ⟨lv, lp⟩
            dsimp only at hA_l hS_l huniq_cM
            cases lp with
            | star => exact hnsM ⟨lv, .star⟩ hl_dM rfl
            | pos =>
                dsimp only [ldLitEval] at hl_ev
                rw [hA_l, hS_l] at hl_ev
                rcases happM ⟨lv, .pos⟩ hl_dM with hp_in | hs_in
                · simp only [decide_eq_true hp_in, ↓reduceIte] at hl_ev; cases hl_ev
                · have hnp : ⟨lv, .pos⟩ ∉ (π.steps[m]'hm_lt).clause := fun h => by
                    cases huniq_cM .pos .star h hs_in
                  have hnn : ⟨lv, .neg⟩ ∉ (π.steps[m]'hm_lt).clause := fun h => by
                    cases huniq_cM .neg .star h hs_in
                  simp only [decide_eq_false hnp, decide_eq_false hnn, decide_eq_true hs_in,
                    decide_eq_true hl_dM, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hl_ev
            | neg =>
                dsimp only [ldLitEval] at hl_ev
                rw [hA_l, hS_l] at hl_ev
                rcases happM ⟨lv, .neg⟩ hl_dM with hn_in | hs_in
                · have hnp : ⟨lv, .pos⟩ ∉ (π.steps[m]'hm_lt).clause := fun h => by
                    cases huniq_cM .pos .neg h hn_in
                  simp only [decide_eq_false hnp, decide_eq_true hn_in, Bool.false_eq_true,
                    ↓reduceIte, Bool.not_true] at hl_ev
                · have hnp : ⟨lv, .pos⟩ ∉ (π.steps[m]'hm_lt).clause := fun h => by
                    cases huniq_cM .pos .star h hs_in
                  have hnn : ⟨lv, .neg⟩ ∉ (π.steps[m]'hm_lt).clause := fun h => by
                    cases huniq_cM .neg .star h hs_in
                  have hnp_dM : ⟨lv, .pos⟩ ∉ dM := fun hpos => by
                    obtain ⟨i1, hi1, he1⟩ := List.mem_iff_getElem.mp hpos
                    obtain ⟨i2, hi2, he2⟩ := List.mem_iff_getElem.mp hl_dM
                    let vs := dM.map LDLit.var
                    have hv : vs[i1]'(by simp [vs]; exact hi1) = vs[i2]'(by simp [vs]; exact hi2) := by
                      simp only [vs, List.getElem_map, he1, he2]
                    have hi : i1 = i2 := (List.Nodup.getElem_inj_iff hndM).mp hv
                    subst hi
                    have := congrArg LDLit.pol (he1.symm.trans he2); cases this
                  simp only [decide_eq_false hnp, decide_eq_false hnn, decide_eq_true hs_in,
                    decide_eq_false hnp_dM, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                    Bool.not_true] at hl_ev
  by_cases hU_nil : sp.varsU = []
  · have hub : univBlocks Φ.qprefix = [] := univBlocks_sigma3_nil sp hU_nil
    refine Nat.le_trans (qbfCost_le_strategyCost_of_winning hS_fals) ?_
    simp [strategyCost, hub, maxNatList]
  · have hub : univBlocks Φ.qprefix = [sp.varsU] := univBlocks_sigma3 sp hU_nil
    let cover : List (List Bool) := π.steps.flatMap fun s => ldClauseCompatPatterns s.clause sp.varsU
    have hcov_len : cover.length ≤ π.size * 2 ^ ldMaxStarWidth sp.varsU π.steps := by
      have hgen : ∀ (ss : List LDStep),
          (∀ s ∈ ss, (s.clause.map LDLit.var).Nodup ∧
            ldStarCount sp.varsU s.clause ≤ ldMaxStarWidth sp.varsU π.steps) →
          (ss.flatMap fun s => ldClauseCompatPatterns s.clause sp.varsU).length ≤
            ss.length * 2 ^ ldMaxStarWidth sp.varsU π.steps := by
        intro ss; induction ss with
        | nil => intro _; simp
        | cons s0 rest ih =>
            intro hall
            obtain ⟨hnd0, hle0⟩ := hall s0 List.mem_cons_self
            have hrec := ih (fun s hs => hall s (List.mem_cons_of_mem _ hs))
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            rw [ldClauseCompatPatterns_length hnd0 sp.varsU]
            have hpow : 2 ^ ldStarCount sp.varsU s0.clause ≤
                2 ^ ldMaxStarWidth sp.varsU π.steps := Nat.pow_le_pow_right (by omega) hle0
            omega
      refine hgen π.steps fun s hs => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      exact ⟨(hsteps k hk).2.1, le_maxNatList_of_mem (List.mem_map_of_mem hs)⟩
    refine qbfCost_le_of_winning_block_capacity hS_fals fun U hU => ?_
    rw [hub] at hU
    obtain rfl := List.mem_singleton.mp hU
    refine ⟨cover, hcov_len, fun e => ?_⟩
    let cores := restrictLDByX sp e π.steps
    let isTFree (k : Nat) : Bool :=
      match cores.getD k none with
      | none => false
      | some d => d.all fun l => !decide (l.var ∈ sp.varsT)
    let m := ((List.range π.steps.length).find? isTFree).getD (π.steps.length - 1)
    have hpos : 0 < π.steps.length := π.one_le_size
    have hm_lt : m < π.steps.length := by
      dsimp only [m]
      rcases hf : (List.range π.steps.length).find? isTFree with _ | k
      · simp only [Option.getD_none]; omega
      · exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hget_m : (π.steps.getD m (.axiomClause [])).clause = (π.steps[m]'hm_lt).clause := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
    refine List.mem_flatMap.mpr ⟨π.steps[m]'hm_lt, List.getElem_mem hm_lt, ?_⟩
    refine mem_ldClauseCompatPatterns_of_agree sp.varsU (fun u => S.resp u e) fun u _ => ?_
    have hresp_eq : S.resp u e =
        if decide (⟨u, .pos⟩ ∈ (π.steps[m]'hm_lt).clause) then false
        else if decide (⟨u, .neg⟩ ∈ (π.steps[m]'hm_lt).clause) then true
        else if decide (⟨u, .star⟩ ∈ (π.steps[m]'hm_lt).clause) then
          !decide (⟨u, .pos⟩ ∈ (cores.getD m none).getD [])
        else false := by
      dsimp only [S, extractBBHLDQResSigma3Strategy]
      change (if decide (⟨u, .pos⟩ ∈ (π.steps.getD m (.axiomClause [])).clause) then false
        else if decide (⟨u, .neg⟩ ∈ (π.steps.getD m (.axiomClause [])).clause) then true
        else if decide (⟨u, .star⟩ ∈ (π.steps.getD m (.axiomClause [])).clause) then
          !decide (⟨u, .pos⟩ ∈ (cores.getD m none).getD [])
        else false) = _
      rw [hget_m]
    rw [hresp_eq]
    refine ⟨fun hp => by simp only [decide_eq_true hp, ↓reduceIte],
      fun hnp hn => by simp only [decide_eq_false hnp, decide_eq_true hn, Bool.false_eq_true, ↓reduceIte],
      fun hnp hnn hns => by
        simp only [decide_eq_false hnp, decide_eq_false hnn, decide_eq_false hns,
          Bool.false_eq_true, ↓reduceIte]⟩

/-- **Star-Free `LD-Q-Res` Semantic Capacity Corollary:**
Any `LD-Q-Res` refutation of a `Σ_3` formula with zero merged universal `.star` literals
(`ldMaxStarWidth sp.varsU π.steps = 0`) satisfies `qbfCost Φ ≤ π.size`. -/
theorem ldQRes_sigma3_starFree_ge_qbfCost {Φ : PCNF} (sp : Sigma3Split Φ) (π : LDQResProof Φ)
    (hfree : ldMaxStarWidth sp.varsU π.steps = 0) : qbfCost Φ ≤ π.size := by
  have h := ldQRes_sigma3_star_capacity_bound sp π
  simpa only [hfree, Nat.pow_zero, Nat.mul_one] using h

/-! ## Section 6: Unified BBH Semantic Capacity Theorem Suite -/

/-- **Unified Beyersdorff–Blinkhorn–Hinde Semantic Capacity Lower Bounds:**
Packages the unconditional semantic cost lower bounds across `Q-Res`, `QU-Res`, `∀Exp+Res`,
`Tree-∀Exp+Res`, `Π_2` `IR-calc`, and star-width-bounded `Σ_3` `LD-Q-Res`. -/
theorem bbh_semantic_capacity_lower_bounds :
    (∀ (Φ : PCNF) (π : QResProof Φ), qbfCost Φ ≤ π.size) ∧
    (∀ (Φ : PCNF) (π : QUResProof Φ), qbfCost Φ ≤ π.size) ∧
    (∀ (Φ : PCNF) (π : ForallExpResProof Φ), qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size) ∧
    (∀ (Φ : PCNF) (π : TreeForallExpResProof Φ), qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size) ∧
    (∀ (Φ : PCNF), IsPi2PCNF Φ → ∀ (π : IRCalcProof Φ), qbfCost Φ ≤ π.size ∧ qbfTotalCost Φ ≤ π.size) ∧
    (∀ (Φ : PCNF) (sp : Sigma3Split Φ) (π : LDQResProof Φ),
      qbfCost Φ ≤ π.size * 2 ^ ldMaxStarWidth sp.varsU π.steps) :=
  ⟨fun _ π => qRes_size_ge_qbfCost π,
   fun _ π => quRes_size_ge_qbfCost π,
   fun _ π => ⟨forallExpRes_size_ge_qbfCost π, forallExpRes_size_ge_qbfTotalCost π⟩,
   fun _ π => treeForallExpRes_size_ge_qbfCost π,
   fun _ hPi2 π => irCalc_pi2_size_ge_qbfCost hPi2 π,
   fun _ sp π => ldQRes_sigma3_star_capacity_bound sp π⟩

end PNP.QBFCapacityQResLowerBounds
