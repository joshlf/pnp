/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Aggarwal–Vitter (1988) External-Memory Sorting, Matrix Transposition, & Hong–Kung (1981) MatMul
Formalizes single-disk external-memory (DAM) sorting, permuting, matrix transposition, and MatMul I/O complexity:
1. **Model (`Section 1`):** `Config`, `Window`, `Stores`, `Internal`, `Input`, `Output`, `Run`, `file`, `Routes`,
   `Action`, `comparisons`, `Policy`, `execute`, `SortsAtCost`, `worst`, `average`, `sortingScale`.
2. **Upper Bound (`Section 2`):** Constructive `(M/B)`-way merge sort (`M = 2`, `3 ≤ M < 3B`, `3B ≤ M`) achieving
   `worst C cost ≤ hi * sortingScale C` for `2 ≤ C.memory`, `N₀ ≤ C.records`.
3. **Lower Bounds (`Section 3`):** Potential-function decision-tree lower bounds `Ω(S)` (comparisons) and `Ω(min N S)`
   (rank-aware), discharging `sorting_io_bounds` and regime witnesses at `(2, 4, 128)` (`S > N`) and `(4, 16, 256)`.
4. **Matrix Transposition (`Section 4`, AV '88 Thm. 3.3):** Exact `min(p, q)` witness and `1+` positive-log guard.
5. **MatMul Lower Bound (`Section 5`, Hong–Kung '81):** 3D Loomis–Whitney and `Ω(n^3 / (B √M))` red-blue pebble bound.
Refs: Aggarwal–Vitter (*Commun. ACM* 31(9), 1988, `doi:10.1145/48529.48535`); Hong–Kung (*STOC*, 1981,
`doi:10.1145/800076.802486`).
-/
namespace PNP.AggarwalVitterExternalSortingCore
open scoped BigOperators
local macro "sO" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [$ts,*])
local macro "sO" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [$ts,*] $loc:location)
local macro "sA" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" " using " e:term : tactic =>
  `(tactic| simpa only [$ts,*] using $e)
local macro "dO" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| dsimp only [$ts,*])
local macro "lO" "[" ts:term,* "]" : tactic => `(tactic| linarith only [$ts,*]) local macro "om" : term => `(by omega)
local macro "dO0" : tactic => `(tactic| dsimp only) local macro "pz" : term => `(by positivity)
local macro "cA" : term => `(congrArg) local macro "nN" : tactic => `(tactic| norm_num)
local macro "sIf" : tactic => `(tactic| split_ifs)
local macro "sIf" loc:Lean.Parser.Tactic.location : tactic => `(tactic| split_ifs $loc:location)
local macro "dO" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| dsimp only [$ts,*] $loc:location)
/-! ## Section 1: Single-Disk External-Memory & Sorting Policy Model -/
/-- External-memory parameters: `N = records`, `M = memory` internal slots, `B = block`, `0 < B ≤ M < N`. -/
structure Config where
  records : ℕ -- Size of the original file.
  memory : ℕ -- Number of internal slots.
  block : ℕ -- Width of a disk transfer window.
  block_pos : 0 < block -- The block is nonempty.
  block_le : block ≤ memory -- At least one block fits in memory.
  memory_lt : memory < records -- The entire file does not fit in memory.
/-- Unaligned transfer window: `count` injective lanes pairing disk offsets `[base, base + B)` with RAM slots. -/
structure Window (C : Config) where
  base : ℕ -- First disk address in the window, counting from zero.
  count : ℕ -- Number of selected positions (which may be zero).
  disk : Fin count ↪ Fin C.block -- Disk offsets within this single window.
  ram : Fin count ↪ Fin C.memory -- Corresponding locations in fast memory.
/-- Absolute disk address of a transfer lane. -/
def Window.address {C : Config} (w : Window C) (i : Fin w.count) : ℕ := w.base + w.disk i
/-- Every lane address of `w` lies in `[w.base, w.base + C.block)`. -/
theorem Window.address_mem {C : Config} (w : Window C) (i : Fin w.count) : w.address i ∈ Set.Ico w.base (w.base +
  C.block) := by have hi := (w.disk i).isLt; unfold Window.address; exact ⟨om, om⟩
/-- Distinct lanes of a window address distinct disk slots. -/
theorem Window.address_injective {C : Config} (w : Window C) : Function.Injective w.address := by
 intro i j h; exact w.disk.injective (Fin.ext (Nat.add_left_cancel h))
/-- Every window transfers at most `C.block` records. -/
theorem Window.count_le {C : Config} (w : Window C) : w.count ≤ C.block := by
 simpa using Fintype.card_le_of_injective w.disk w.disk.injective
/-- The two stores, with `none` for an empty slot. -/
structure Stores (C : Config) (α : Type*) where
  ram : Fin C.memory → Option α -- Internal memory.
  disk : ℕ → Option α -- Disk slots; addresses are unbounded.
variable {C : Config} {α : Type*}
/-- A free operation within internal memory: disk is unchanged, and every new resident came from RAM. -/
def Internal (s t : Stores C α) : Prop := t.disk = s.disk ∧ ∀ j a, t.ram j = some a → ∃ i, s.ram i = some a
/-- Input copies selected disk slots to matched memory slots, clearing source slots iff `erase = true`. -/
def Input (w : Window C) (erase : Bool) (s t : Stores C α) : Prop := (∀ i, t.ram (w.ram i) = s.disk (w.address i)) ∧ (∀
  j, (∀ i, w.ram i ≠ j) → t.ram j = s.ram j) ∧ (∀ i, t.disk (w.address i) = if erase then none else s.disk (w.address
  i)) ∧ (∀ j, (∀ i, w.address i ≠ j) → t.disk j = s.disk j)
/-- Output copies selected memory slots to matched disk slots, clearing memory slots iff `erase = true`. -/
def Output (w : Window C) (erase : Bool) (s t : Stores C α) : Prop := (∀ i, t.disk (w.address i) = s.ram (w.ram i)) ∧ (∀
  j, (∀ i, w.address i ≠ j) → t.disk j = s.disk j) ∧ (∀ i, t.ram (w.ram i) = if erase then none else s.ram (w.ram i)) ∧
  (∀ j, (∀ i, w.ram i ≠ j) → t.ram j = s.ram j)
/-- A simple input moves records, instead of copying them, into previously empty RAM slots. -/
def SimpleInput (w : Window C) (s t : Stores C α) : Prop := Input w true s t ∧ ∀ i, s.ram (w.ram i) = none
/-- A simple output moves records into previously empty disk slots. -/
def SimpleOutput (w : Window C) (s t : Stores C α) : Prop := Output w true s t ∧ ∀ i, s.disk (w.address i) = none
/-- Finite computation indexed by exact number of input/output I/Os (rearrangements cost `0`). -/
inductive Run : ℕ → Stores C α → Stores C α → Prop where
  | nil (s) : Run 0 s s -- Empty trace.
  | internal {n s t u} : Run n s t → Internal t u → Run n s u -- Execute an internal step after the prefix.
  -- Execute one input after the prefix.
  | input {n s t u} (w : Window C) (erase : Bool) : Run n s t → Input w erase t u → Run (n + 1) s u
  | output {n s t u} (w : Window C) (erase : Bool) : -- Execute one output after the prefix.
      Run n s t → Output w erase t u → Run (n + 1) s u
/-- Internal computation alone cannot change a disk slot. -/
theorem Run.disk_eq_of_zero {s t : Stores C α} (h : Run 0 s t) : t.disk = s.disk := by {
 generalize hn : 0 = k at h; induction h with
 | nil => { rfl } | internal _ hi ih => { exact hi.1.trans (ih hn) } | input => { omega } | output => { omega }   }
/-- Concatenating two runs adds their I/O counts. -/
theorem Run.trans {m n : ℕ} {s t u : Stores C α} (h : Run m s t) (k : Run n t u) : Run (m + n) s u := by {
 induction k with
 | nil => { simpa using h } | internal _ hi ih => { exact .internal (ih h) hi }
 | input w erase _ hi ih => { exact .input w erase (ih h) hi }
 | output w erase _ hi ih => { exact .output w erase (ih h) hi }   }
/-- Initial configuration: `N` records at disk addresses `0, …, N-1`; remaining disk and RAM are empty. -/
def file (C : Config) (f : Fin C.records → α) : Stores C α := ⟨fun _ => none, fun j => if h : j < C.records then some (f
  ⟨j, h⟩) else none⟩
/-- Physical routing problem: some run of `ios` I/Os takes `file C f` to `file C g` (desired order known). -/
def Routes (C : Config) (f g : Fin C.records → α) (ios : ℕ) : Prop := Run ios (file C f) (file C g)
/-- Distinct initial and final orderings cannot be achieved with zero I/Os. -/
theorem Routes.eq_of_zero {f g : Fin C.records → α} (h : Routes C f g 0) : g = f := by
 funext i; have hh := congrFun h.disk_eq_of_zero i.val; simpa [file, i.isLt] using hh
/-- Choice of one internal rearrangement (copying/discarding resident slots), one input, or one output. -/
inductive Action (C : Config) where
  | rearrange (source : Fin C.memory → Option (Fin C.memory)) -- Copy or discard resident records.
  | input (w : Window C) (erase : Bool) -- Read one window, either copying or moving its selected entries.
  | output (w : Window C) (erase : Bool) -- Write one window, either copying or moving its selected entries.
/-- Number of I/Os charged for an action. -/
def Action.cost : Action C → ℕ | .rearrange _ => 0 | .input _ _ | .output _ _ => 1
/-- Single-step store update; all source values come from the pre-action store. -/
noncomputable def Action.perform : Action C → Stores C α → Stores C α
  | .rearrange src, s => ⟨fun j => (src j).bind s.ram, s.disk⟩
  | .input w erase, s => ⟨Function.extend w.ram (fun i => s.disk (w.address i)) s.ram,
    Function.extend w.address (fun i => if erase then none else s.disk (w.address i)) s.disk⟩
  | .output w erase, s => ⟨Function.extend w.ram (fun i => if erase then none else s.ram (w.ram i)) s.ram,
    Function.extend w.address (fun i => s.ram (w.ram i)) s.disk⟩
/-- Every policy action has a physical trace at exactly its indicated cost. -/
theorem Action.legal (a : Action C) (s : Stores C α) : Run a.cost s (a.perform s) := by cases a with
 | rearrange src => {
 apply Run.internal (.nil s); refine ⟨rfl, fun j v hj => ?_⟩; change (src j).bind s.ram = some v at hj;
 cases h : src j with | none => { simp [h] at hj } | some i => { exact ⟨i, by simpa [h] using hj⟩ } }
 | input w erase => {
  apply Run.input w erase (.nil s); sO [Input, Action.perform]
  exact ⟨w.ram.injective.extend_apply _ _, (fun _ h => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi),
   w.address_injective.extend_apply _ _, fun _ h => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi⟩ }
 | output w erase => {
  apply Run.output w erase (.nil s); sO [Output, Action.perform]
  exact ⟨w.address_injective.extend_apply _ _, (fun _ h => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi),
   w.ram.injective.extend_apply _ _, fun _ h => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi⟩ }
/-- Comparisons reveal occupied slots and pairwise order of resident records; absent slots give `false`. -/
def comparisons (C : Config) (ram : Fin C.memory → Option (Fin C.records)) : (Fin C.memory → Bool) × (Fin C.memory → Fin
 C.memory → Bool) := (fun i => (ram i).isSome, fun i j => match ram i, ram j with
 | some x, some y => decide (x ≤ y) | _, _ => false)
/-- Deterministic control: maps observation history (newest first) to halt or next action without reading disk. -/
abbrev Policy (C : Config) (Obs : Type*) := List Obs → Option (Action C)
/-- Fuel-bounded execution; returns total I/O cost (rearrangements cost `0`) and final stores on halt. -/
noncomputable def execute {Obs : Type*} (observe : (Fin C.memory → Option α) → Obs) (policy : Policy C
 Obs) : ℕ → List Obs → Stores C α → Option (ℕ × Stores C α)
 | 0, _, _ => none
 | n + 1, history, s => let log := observe s.ram :: history; match policy log with
  | none => some (0, s) | some a => (execute observe policy n log (a.perform s)).map fun (k, t) => (a.cost + k, t)
/-- The completed execution returned by `execute` witnesses the physical I/O cost. -/
theorem execute_legal {Obs : Type*} (obs : (Fin C.memory → Option α) → Obs) (p : Policy C Obs) (fuel : ℕ)
 {hist : List Obs} {s t : Stores C α} {k : ℕ} (h : execute obs p fuel hist s = some (k, t)) : Run k s t := by {
 induction fuel generalizing hist s k t with
 | zero => { simp [execute] at h } | succ n ih => {
  cases ha : p (obs s.ram :: hist) with
  | none => { sO [execute, ha, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .nil _ }
  | some a => cases he : execute obs p n (obs s.ram :: hist) (a.perform s) with
    | none => { simp [execute, ha, he] at h }
    | some res => { simp [execute, ha, he] at h; obtain ⟨rfl, rfl⟩ := h; exact (a.legal s).trans (ih he) } } }
/-- Policy sorting cost: halts from every permuted `file C π` with empty RAM and `0, …, N-1` in first `N` disk slots. -/
def SortsAtCost {Obs : Type*} (C : Config) (obs : (Fin C.memory → Option (Fin C.records)) → Obs) (p : Policy C Obs)
 (cost : Equiv.Perm (Fin C.records) → ℕ) : Prop := ∀ π : Equiv.Perm (Fin C.records), ∃ fuel t, execute obs p fuel []
 (file C π) = some (cost π, t) ∧ (∀ j, t.ram j = none) ∧ ∀ i : Fin C.records, t.disk i.val = some i
/-- Worst-case cost over all orders of the `N` distinct keys. -/
noncomputable def worst (C : Config) (cost : Equiv.Perm (Fin C.records) → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun π => (cost π : ℝ)
/-- Uniform average over the `N!` input orders, for *one* sorting policy. -/
noncomputable def average (C : Config) (cost : Equiv.Perm (Fin C.records) → ℕ) : ℝ := (∑ π, (cost π :
  ℝ)) / (Fintype.card (Equiv.Perm (Fin C.records)) : ℝ)
/-- **Single-disk sorting scale.** `S = (N / B) · log(1 + N / B) / log(1 + M / B)`, where `N = C.records`, `M =
C.memory`, `B = C.block` and the division is real; the ratio of logarithms does not depend on their base. -/
noncomputable def sortingScale (C : Config) : ℝ := ((C.records : ℝ) / C.block) * Real.log (1 + (C.records : ℝ) /
  C.block) / Real.log (1 + (C.memory : ℝ) / C.block)
section MacroSec
local macro "lNB " c:ident : term => `(Real.log (1 + (($c).records : ℝ) / ($c).block))
local macro "lMB " c:ident : term => `(Real.log (1 + (($c).memory : ℝ) / ($c).block))
local macro "NB " c:ident : term => `((($c).records : ℝ) / ($c).block) local macro "cCho" : term => `(Classical.choose)
local macro "MB " c:ident : term => `((($c).memory : ℝ) / ($c).block) local macro "aR" : term => `(Action.rearrange)
local macro "B12 " c:ident : term => `(12 * (1 + (($c).memory : ℝ) / ($c).block))
local macro "PermR " c:ident : term => `(Equiv.Perm (Fin ($c).records)) local macro "aO" : term => `(Action.output)
local macro "StoresR " c:ident : term => `(Stores ($c) (Fin ($c).records)) local macro "aI" : term => `(Action.input)
local macro "FR " c:ident : term => `(Fin ($c).records) local macro "FM " c:ident : term => `(Fin ($c).memory)
local macro "cN " c:ident : term => `(($c).records) local macro "finR " c:ident : term => `(List.finRange ($c).records)
local macro "sSc " c:ident : term => `(sortingScale $c) local macro "bPos " c:ident : term => `((($c).block_pos))
local macro "pNB " c:ident : term => `(1 + (($c).records : ℝ) / ($c).block) local macro "nZl" : term => `(Nat.zero_le)
local macro "pMB " c:ident : term => `(1 + (($c).memory : ℝ) / ($c).block) local macro "nZAdd" : term => `(Nat.zero_add)
local macro "cSpe" : term => `(Classical.choose_spec) local macro "mfmp" : term => `(Finset.mem_filter.mp)
local macro "mfmpr" : term => `(Finset.mem_filter.mpr) local macro "mImp" : term => `(Finset.mem_image.mp)
local macro "mImpr" : term => `(Finset.mem_image.mpr) local macro "mIof" : term => `(Finset.mem_image_of_mem)
local macro "mSmp" : term => `(Finset.mem_sdiff.mp) local macro "extAp" : term => `(Function.extend_apply')
local macro "mlml" : term => `(mul_le_mul_of_nonneg_left) local macro "mlmr" : term => `(mul_le_mul_of_nonneg_right)
local macro "pzt" : tactic => `(tactic| positivity) local macro "dEqT" : term => `(dite_eq_left_of_eq_true)
local macro "dEqF" : term => `(dite_eq_right_of_eq_false) local macro "cVal" : term => `(congrArg Fin.val)
local macro "isEx" : term => `(Option.isSome_iff_exists.mp) local macro "mUv" : term => `(Finset.mem_univ)
local macro "emc " t:term : tactic => `(tactic| exact_mod_cast $t) local macro "nMMR" : term => `(Nat.mul_le_mul_right)
local macro "nMML" : term => `(Nat.mul_le_mul_left) local macro "bNC" : term => `(Bool.noConfusion)
local macro "oInj" : term => `(Option.some.inj) local macro "cPos'" : term => `(Nat.cast_pos.mpr)
local macro "fEqT" : term => `(Bool.false_eq_true) local macro "lAA" : term => `(List.append_assoc)
local macro "nSub0" : term => `(Nat.sub_zero) local macro "nAdd0" : term => `(Nat.add_zero)
local macro "nAA" : term => `(Nat.add_assoc) local macro "nMC" : term => `(Nat.mul_comm)
local macro "oSIeq" : term => `(Option.some.injEq) local macro "pMIeq" : term => `(Prod.mk.injEq)
local macro "dEqTT" : term => `(decide_eq_true_eq) local macro "cN(" c:ident ")" : term => `(($c).records)
local macro "cM(" c:ident ")" : term => `(($c).memory) local macro "cB(" c:ident ")" : term => `(($c).block)
local macro "bP(" c:ident ")" : term => `(($c).block_pos) local macro "cC(" c:ident ")" : term => `(comparisons $c)
local macro "lLA" : term => `(List.length_append) local macro "lLC" : term => `(List.length_cons)
local macro "nAp" : term => `(List.nil_append) local macro "aNl" : term => `(List.append_nil)
local macro "mNl" : term => `(List.map_nil) local macro "mCS" : term => `(List.mem_cons_self)
local macro "mCM" : term => `(List.mem_cons_of_mem) local macro "nMN" : term => `(List.not_mem_nil)
local macro "gDs" : term => `(Option.getD_some) local macro "sSf" : term => `(Nat.sub_self)
local macro "nCn" : term => `(Nat.cast_nonneg) local macro "mCc" : term => `(List.map_cons)
local macro "lLeL" : term => `(Real.log_le_log) local macro "pLePL" : term => `(pow_le_pow_left₀)
local macro "lNn" : term => `(Real.log_nonneg) local macro "cLeC" : term => `(Finset.card_le_card)
open Finset (mem_filter mem_image mem_range mem_biUnion mem_sdiff mem_union mem_singleton mem_product mem_powerset
 mem_powersetCard card_image_of_injOn card_biUnion_le sum_le_sum mem_coe univ range sdiff_subset filter_subset sum_const
 prod_insert card_image_le mem_insert_of_mem inter_subset_left card_product card_range card_univ card_image_of_injective
 card_powerset card_powersetCard mem_inter mem_union_left mem_union_right card_union_of_disjoint sum_insert
 mem_insert_self card_union_le card_le_univ not_nonempty_iff_eq_empty sum_empty card_le_one sum_congr
 sum_fiberwise_of_maps_to card_le_card_of_injOn card_singleton card_bij prod_congr sum_add_distrib sum_sub_distrib
 filter_congr image_congr image_subset_image filter_subset_filter sdiff_union_inter disjoint_left union_empty card_empty
 prod_singleton filter_true_of_mem prod_mul_distrib subset_union_left subset_union_right card_filter_le mul_sum sum_mul
 sum_nonneg sum_le_univ_sum_of_nonneg mem_insert card_eq_sum_card_fiberwise coe_product disjoint_filter insert_eq_of_mem
 univ_nonempty sup'_le_iff prod_eq_one card_lt_card card_pos prod_nonneg filter_eq_empty_iff image_union union_singleton
 prod_sdiff eq_empty_iff_forall_notMem singleton_biUnion eq_univ_iff_forall eq_of_subset_of_card_le notMem_empty
 subset_iff sum_range_succ sum_le_sum_of_subset_of_nonneg prod_empty image_image sum_image sum_subset subset_univ
 sum_product_right) open Real (log exp exp_pos add_one_le_exp log_pos log_pow log_mul log_div log_neg log_lt_log log_exp
 sqrt exp_neg exp_add exp_nat_mul log_le_log_iff log_le_sub_one_of_pos sq_sqrt sqrt_pos sqrt_le_iff sqrt_mul) open
 Option (map_some map_eq_some_iff some_injective isSome_iff_ne_none bind_some map_none isSome_some bind_none isSome_map
 isSome_none) open Nat (clog zero_le div_add_mod mod_lt div_mul_le_self div_lt_of_lt_mul not_lt_zero div_eq_of_lt
 cast_le choose_le_choose sub_add_cancel succ_mul choose_mul_factorial_mul_factorial cast_prod cast_mul cast_add
 cast_one add_sub_cancel_right add_sub_cancel_left factorial_pos choose_zero_right mod_eq_of_lt le_div_iff_mul_le
 strong_induction_on le_pow_clog clog_pos clog_le_iff_le_pow add_mul_div_left div_le_div_right factorial_succ
 one_le_iff_ne_zero zero_lt_of_lt div_le_of_le_mul cast_sub) open List (pairwise_cons mem_cons mem_append ext_getElem
 mem_map flatMap_cons length_nil sum_cons length_singleton nodup_cons singleton_append map_append map_singleton
 sum_append sum_singleton nodup_finRange pairwise_iff_getElem finRange map_congr_left flatMap_append getElem_map
 getElem_finRange perm_append_comm getElem_mem idxOf_lt_length_iff getElem_idxOf getElem?_eq_getElem getElem_take
 mem_take_iff_getElem pairwise_map flatMap_singleton range_succ mem_finRange length_finRange getElem_append_left
 getElem_append_right pairwise_append pairwise_singleton perm_ext_iff_of_nodup toFinset_cons mem_toFinset finRange_zero
 set_cons_zero set_cons_succ take_append_drop perm_middle) open Function (Injective) open Set (InjOn) open Bool
 (and_eq_true) open Equiv (Perm symm_apply_apply apply_symm_apply ofBijective coe_fn_mk) open Fintype (card_fin
 card_perm card_prod bijective_iff_injective_and_card equivFin sum_prod_type)
/-! ## Section 2: Constructive `(M/B)`-Way Merge Sort Upper Bound -/
private def repM {σ Obs : Type*} {C : Config} (st₀ : σ) (step : σ → Obs → Option (Action C × σ)) :
  List Obs → Option (Action C × σ) | [] => none | [o] => step st₀ o | o :: rest => match repM st₀ step rest with
  | none => none | some (_, st) => step st o
private def polM {σ Obs : Type*} {C : Config} (st₀ : σ) (step : σ → Obs → Option (Action C × σ)) : Policy C Obs :=
 fun lg => (repM st₀ step lg).map Prod.fst
private theorem exPolMAux {α σ Obs : Type*} {C : Config} (obs : (FM C → Option α) → Obs) (st₀ : σ) (z8 : σ → Obs →
 Option (Action C × σ)) (Inv : σ → Stores C α → Prop) (Done : Stores C α → Prop) (z9 : σ → ℕ) (pot : σ → ℕ) (z1 : ∀ st
 s, Inv st s → z8 st (obs s.ram) = none → Done s) (z5 : ∀ st s a st', Inv st s → z8 st (obs s.ram) = some (a, st') → Inv
 st' (a.perform s) ∧ z9 st' < z9 st ∧ pot st' + a.cost ≤ pot st) : ∀ (m : ℕ) (st : σ) (hist : List Obs) (s : Stores C
 α), z9 st ≤ m → Inv st s → (hist = [] → st = st₀) → (hist ≠ [] → ∃ a0, repM st₀ z8 hist = some (a0, st)) → ∃ fuel k t,
 execute obs (polM st₀ z8) fuel hist s = some (k, t) ∧ Done t ∧ k ≤ pot st := by {
 have hstep : ∀ {st : σ} {hist : List Obs}, (hist = [] → st = st₀) →
   (hist ≠ [] → ∃ a0, repM st₀ z8 hist = some (a0, st)) → ∀ o, repM st₀ z8 (o :: hist) = z8 st o :=
  fun {st hist} hnil hne o => by cases hist with
   | nil => rw [hnil rfl]; rfl | cons _ _ => obtain ⟨_, h⟩ := hne (by simp); simp [repM, h]
 have z2 : ∀ {st : σ} {hist : List Obs} {s : Stores C α}, Inv st s → (hist = [] → st = st₀) → (hist ≠ [] → ∃ a0, repM
 st₀ z8 hist = some (a0, st)) → z8 st (obs s.ram) = none → ∃ fuel k t, execute obs (polM st₀ z8) fuel hist s = some (k,
 t) ∧ Done t ∧ k ≤ pot st := fun {st hist s} z7 hnil hne hnone_s => ⟨1, 0, s,
 (by simp [execute, polM, hstep hnil hne, hnone_s]), z1 _ _ z7 hnone_s, nZl _⟩; intro m; induction m with
 | zero => { intro st hist s hm z7 hnil hne; exact z2 z7 hnil hne (by {
  cases hs : z8 st (obs s.ram) with | none => rfl | some p => have := z5 st s p.1 p.2 z7 hs; omega }) }
 | succ m ih => {
  intro st hist s hm z7 hnil hne; cases hs : z8 st (obs s.ram) with | none => { exact z2 z7 hnil hne hs } | some p => {
   obtain ⟨z7', hmeas', hpot'⟩ := z5 st s p.1 p.2 z7 hs; have z0 := (hstep hnil hne (obs s.ram)).trans hs;
   obtain ⟨fuel, k, t, z3, z4, hk⟩ := ih p.2 (obs s.ram :: hist) (p.1.perform s) om z7' (by simp)
    (fun _ => ⟨p.1, z0⟩); exact ⟨fuel + 1, p.1.cost + k, t, (by simp [execute, polM, z0, z3]), z4, om⟩ } } }
private theorem exPolM {α σ Obs : Type*} {C : Config} (obs : (FM C → Option α) → Obs) (st₀ : σ) (step : σ → Obs → Option
 (Action C × σ)) (Inv : σ → Stores C α → Prop) (Done : Stores C α → Prop) (meas : σ → ℕ) (pot : σ → ℕ) {s₀ : Stores C α}
 (hinit : Inv st₀ s₀) (hnone : ∀ st s, Inv st s → step st (obs s.ram) = none → Done s) (hsome : ∀ st s a st', Inv st s →
 step st (obs s.ram) = some (a, st') → Inv st' (a.perform s) ∧ meas st' < meas st ∧ pot st' + a.cost ≤ pot st) : ∃ fuel
 k t, execute obs (polM st₀ step) fuel [] s₀ = some (k, t) ∧ Done t ∧ k ≤ pot st₀ := exPolMAux obs st₀ step Inv Done
 meas pot hnone hsome (meas st₀) st₀ [] s₀ le_rfl hinit (fun _ => rfl) (fun h => False.elim (h rfl))
private def mkW (C : Config) (base len ramOff : ℕ) (hlenB : len ≤ cB(C)) (hram : ramOff + len ≤ cM(C)) : Window C :=
  ⟨base, len, ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hlenB⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩, ⟨fun i => ⟨ramOff +
  i.val, by { have := i.isLt; omega }⟩, fun i j h => Fin.ext (by have := Fin.mk.inj h; omega)⟩⟩
private def sIdx (M : ℕ) (cmp : Fin M → Fin M → Bool) : List (Fin M) → List (Fin M)
| [] => [] | x :: xs => insIdx M cmp x (sIdx M cmp xs)
where /-- Insert an index `x` into a sorted index list using `cmp`. -/ insIdx (M : ℕ) (cmp : Fin M → Fin M → Bool) (x :
  Fin M) : List (Fin M) → List (Fin M)
| [] => [x] | y :: ys => if cmp x y then x :: y :: ys else y :: insIdx M cmp x ys
private theorem insIdxLen (M : ℕ) (cmp : Fin M → Fin M → Bool) (x : Fin M) : ∀ xs : List (Fin M),
    (sIdx.insIdx M cmp x xs).length = xs.length + 1
 | [] => rfl | y :: ys => by sO [sIdx.insIdx]; sIf <;> simp [insIdxLen M cmp x ys]
private theorem sIdxLen (M : ℕ) (cmp : Fin M → Fin M → Bool) : ∀ xs : List (Fin M), (sIdx M cmp xs).length = xs.length
 | [] => rfl | x :: xs => by sO [sIdx, insIdxLen, sIdxLen M cmp xs, lLC]
private theorem memInsIdx {M : ℕ} {cmp : Fin M → Fin M → Bool} {x z : Fin M} : ∀ {xs : List (Fin M)},
    z ∈ sIdx.insIdx M cmp x xs ↔ z = x ∨ z ∈ xs
 | [] => by simp [sIdx.insIdx] | y :: ys => by sO [sIdx.insIdx]; sIf; simp; simp [memInsIdx, or_left_comm]
private theorem memSIdx {M : ℕ} {cmp : Fin M → Fin M → Bool} {z : Fin M} : ∀ {xs : List (Fin M)},
    z ∈ sIdx M cmp xs ↔ z ∈ xs
 | [] => by simp [sIdx] | x :: xs => by simp [sIdx, memInsIdx, memSIdx]
private theorem pwInsIdx {M N : ℕ} (cmp : Fin M → Fin M → Bool) (val : Fin M → Fin N) (P : Fin M → Prop) (z0 : ∀ i j, P
 i → P j → cmp i j = decide (val i ≤ val j)) {x : Fin M} (hx : P x) : ∀ {xs : List (Fin M)}, (∀ y ∈ xs, P y) →
 xs.Pairwise (fun a b => val a ≤ val b) → (sIdx.insIdx M cmp x xs).Pairwise (fun a b => val a ≤ val b)
 | [] => fun _ _ => by simp [sIdx.insIdx]
 | y :: ys => fun hxs hpw => by {
  have hy := hxs y (by simp); have hys : ∀ z ∈ ys, P z := fun z hz => hxs z (by simp [hz]); sO [sIdx.insIdx];
  split_ifs with hc; {
  rw [z0 x y hx hy, dEqTT] at hc; exact pairwise_cons.mpr ⟨fun z hz =>
   (mem_cons.mp hz).elim (fun h => h ▸ hc) fun h => hc.trans ((pairwise_cons.mp hpw).1 z h), hpw⟩ }; {
  have hlt : val y ≤ val x := le_of_not_ge fun hle => hc (by rw [z0 x y hx hy, dEqTT]; exact hle);
  exact pairwise_cons.mpr ⟨fun z hz => by {
   rw [memInsIdx] at hz; rcases hz with rfl | hz; exact hlt;
   exact (pairwise_cons.mp hpw).1 z hz }, pwInsIdx cmp val P z0 hx hys (pairwise_cons.mp hpw).2⟩ } }
private theorem permInsIdx (M : ℕ) (cmp : Fin M → Fin M → Bool) (z : Fin M) :
  ∀ zs, (sIdx.insIdx M cmp z zs).Perm (z :: zs)
 | [] => by simp [sIdx.insIdx]
 | w :: ws => by sO [sIdx.insIdx]; sIf; exact .refl _; exact ((permInsIdx M cmp z ws).cons w).trans (.swap z w ws)
private theorem sIdxSortPerm {M N : ℕ} (cmp : Fin M → Fin M → Bool) (val : Fin M → Fin N) (P : Fin M → Prop) (z3 : ∀ i
  j, P i → P j → cmp i j = decide (val i ≤ val j)) : ∀ xs : List (Fin M), (∀ y ∈ xs, P y) →
  (sIdx M cmp xs).Pairwise (fun a b => val a ≤ val b) ∧ (sIdx M cmp xs).Perm xs
 | [] => fun _ => ⟨.nil, .nil⟩ | x :: xs => fun hxs => by {
  have hx := hxs x (by simp); have hxs' : ∀ y ∈ xs, P y := fun y hy => hxs y (by simp [hy]);
  obtain ⟨hpw, z1⟩ := sIdxSortPerm cmp val P z3 xs hxs';
  exact ⟨pwInsIdx cmp val P z3 hx (fun y hy => hxs' y (memSIdx.mp hy)) hpw, (permInsIdx M cmp x _).trans (z1.cons x)⟩ }
/-! ### `mkW` & Contiguous Disk-Slice Lemmas -/
private theorem piMkWf {C : Config} {α : Type*} (base len ramOff : ℕ) (hB : len ≤ cB(C)) (hM : ramOff + len ≤
  cM(C)) (s : Stores C α) : let t := (aI (mkW C base len ramOff hB hM) false).perform s; t.disk = s.disk ∧ (∀ i : Fin
  len, t.ram ⟨ramOff + i.val, by { have := i.isLt; omega }⟩ = s.disk (base + i.val)) ∧ (∀ j : FM C, j.val < ramOff ∨
  ramOff + len ≤ j.val → t.ram j = s.ram j) := by {
 dO [Action.perform, mkW, Window.address]; refine ⟨funext fun x => ?_, fun i => ?_, fun j hj => ?_⟩; {
  by_cases hx : ∃ i : Fin len, base + i.val = x; {
   rcases hx with ⟨i, rfl⟩;
   have z0 : Injective (fun a : Fin len => base + a.val) := fun a b h => Fin.ext (Nat.add_left_cancel h);
   exact z0.extend_apply (fun a : Fin len => s.disk (base + a.val)) s.disk i }; { exact extAp _ _ _ hx } }; {
  have z0 : Injective (fun a : Fin len => (⟨ramOff + a.val, by { have := a.isLt; omega }⟩ : FM C)) := fun a b h =>
   Fin.ext (by have := Fin.mk.inj h; omega); exact z0.extend_apply _ s.ram i };
 { apply extAp; rintro ⟨i, hi⟩; have hval : ramOff + i.val = j.val := cVal hi; have := i.isLt; omega } }
private theorem poMkWt {C : Config} {α : Type*} (base len ramOff : ℕ) (hB : len ≤ cB(C)) (hM : ramOff + len ≤
  cM(C)) (s : Stores C α) : let t := (aO (mkW C base len ramOff hB hM) true).perform s; (∀ i : Fin len, t.disk (base +
  i.val) = s.ram ⟨ramOff + i.val, by { have := i.isLt; omega }⟩) ∧ (∀ x : ℕ, x < base ∨ base + len ≤ x → t.disk x =
  s.disk x) ∧ (∀ i : Fin len, t.ram ⟨ramOff + i.val, by { have := i.isLt; omega }⟩ = none) ∧ (∀ j : FM C, j.val <
  ramOff ∨ ramOff + len ≤ j.val → t.ram j = s.ram j) := by {
 dO [Action.perform, mkW, Window.address];
 have z1 : Injective (fun a : Fin len => base + a.val) := fun a b h => Fin.ext (Nat.add_left_cancel h);
 have z0 : Injective (fun a : Fin len => (⟨ramOff + a.val, by { have := a.isLt; omega }⟩ : FM C)) := fun a b h =>
  Fin.ext (by have := Fin.mk.inj h; omega); refine ⟨?_, ?_, ?_, ?_⟩;
 { intro i; exact z1.extend_apply (fun a : Fin len => s.ram ⟨ramOff + a.val, by { have := a.isLt; omega }⟩) s.disk i };
 { intro x hx; apply extAp; rintro ⟨i, hi⟩; have z2 : base + i.val = x := hi; have := i.isLt; omega };
 { intro i; exact z0.extend_apply (fun _ => none) s.ram i };
 { intro j hj; apply extAp; rintro ⟨i, hi⟩; have z2 : ramOff + i.val = j.val := cVal hi; have := i.isLt; omega } }
private def dVL {α : Type*} (dflt : α) (disk : ℕ → Option α) (base len : ℕ) : List α := (finRange len).map (fun i =>
  (disk (base + i.val)).getD dflt)
private def rVL {M : ℕ} {α : Type*} (dflt : α) (ram : Fin M → Option α) (ramOff len : ℕ) : List α := (finRange
  len).map (fun i => if h : ramOff + i.val < M then (ram ⟨ramOff + i.val, h⟩).getD dflt else dflt)
private theorem dVL0 {α : Type*} (d : α) (k : ℕ → Option α) (b : ℕ) : dVL d k b 0 = [] := rfl
private theorem rVL0 {M : ℕ} {α : Type*} (d : α) (r : Fin M → Option α) (o : ℕ) : rVL d r o 0 = [] := rfl
@[simp] private theorem dVLLen {α : Type*} (dflt : α) (disk : ℕ → Option α) (base len : ℕ) : (dVL dflt disk base
  len).length = len := by simp [dVL]
@[simp] private theorem rVLLen {M : ℕ} {α : Type*} (dflt : α) (ram : Fin M → Option α) (ramOff len : ℕ) : (rVL dflt ram
  ramOff len).length = len := by simp [rVL]
private theorem dVLFileP (C : Config) (π : PermR C) : let dflt : FR C := ⟨0, lt_of_lt_of_le bP(C) (C.block_le.trans
 C.memory_lt.le)⟩; (dVL dflt (file C π).disk 0 cN(C)).Perm (finR C) := by {
 intro dflt; have heq : dVL dflt (file C π).disk 0 cN(C) = (finR C).map π := (by {
 apply ext_getElem; { simp }; { intro i h1 h2; have hi : i < cN(C) := (by simpa using h2); simp [dVL, file] } });
 rw [heq]; exact ((perm_ext_iff_of_nodup ((nodup_finRange cN(C)).map π.injective) (nodup_finRange cN(C))).mpr (fun x =>
 (by sO [mem_map, mem_finRange, true_and]; exact ⟨fun _ => trivial, fun _ => ⟨π.symm x, (by simp)⟩⟩))) }
private theorem eqFinRPw {N : ℕ} {L : List (Fin N)} (hpw : L.Pairwise (· ≤ ·)) (z0 : L.Perm (finRange N)) : L = finRange
 N := by {
 refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) hpw ?_ z0;
 exact pairwise_iff_getElem.mpr fun i j hi hj hij => (by simp [Fin.le_def, Nat.le_of_lt hij]) }
private theorem dVLEq {α : Type*} (z0 : α) {d₁ d₂ : ℕ → Option α} {base len : ℕ} (h : ∀ i < len, d₁ (base + i) = d₂
 (base + i)) : dVL z0 d₁ base len = dVL z0 d₂ base len := by
 unfold dVL; refine map_congr_left fun i _ => ?_; exact cA (fun o => Option.getD o z0) (h i.val i.isLt)
private theorem dVLAdd {α : Type*} (z0 : α) (disk : ℕ → Option α) (base a b : ℕ) : dVL z0 disk base (a + b) = dVL z0
 disk base a ++ dVL z0 disk (base + a) b := by {
 apply ext_getElem; { simp }; {
 intro i h1 h2; have hi : i < a + b := (by simpa using h1); by_cases ha : i < a;
 { rw [getElem_append_left (by simpa using ha)]; simp [dVL] }; {
 rw [getElem_append_right (by simpa using Nat.le_of_not_lt ha)]; have hb : i - a < b := om;
 simp [dVL, nAA, show a + (i - a) = i by omega] } } }
private def pBud (k b N R : ℕ) : ℕ := if R ≤ 1 then 0 else if k ≤ 1 then 0 else (2 * N / b + 2 * R) + pBud k b N ((R + k
  - 1) / k)
termination_by R
decreasing_by exact div_lt_of_lt_mul (by have := nMMR R (om : 2 ≤ k); have := nMML k (om : 2 ≤ R); omega)
private theorem pBudLe (k b N : ℕ) (hk : 2 ≤ k) : ∀ R : ℕ, 1 ≤ R → pBud k b N R ≤ clog k R * (2 * N / b) + 6 * R := by {
 intro R; induction R using strong_induction_on with | _ R ih => {
 intro hR; by_cases hR1 : R ≤ 1; { rw [show R = 1 by omega]; simp [pBud] }; {
 have hk1 : 1 < k := om; have z0 : (R + k - 1) / k < R := div_lt_of_lt_mul (by {
 have := nMMR R hk; have := nMML k (om : 2 ≤ R); omega }); have hdiv_two_thirds : 3 * ((R + k - 1) / k) ≤ 2 * R := (by {
 have h1 : (R + k - 1) / k ≤ (R + 1) / 2 := (Nat.div_le_iff_le_mul_add_pred om).mpr (by {
 have := nMMR ((R + 1) / 2) hk; omega }); omega }); have hcpos : 1 ≤ clog k R := clog_pos hk1 om; have z2 : (R + k - 1)
  / k ≤ k ^ (clog k R - 1) := (Nat.div_le_iff_le_mul_add_pred om).mpr (by {
 have z1 := le_pow_clog hk1 R; rw [show k ^ clog k R = k * k ^ (clog k R -
 1) by { conv_lhs => rw [show clog k R = (clog k R - 1) + 1 by omega, pow_succ'] }] at z1; omega });
 have ih_bd := ih ((R + k - 1) / k) z0 (Nat.div_pos om om);
 rw [pBud, ite_eq_right_iff.mpr fun h => absurd h hR1, ite_eq_right_iff.mpr fun h => absurd h om]; have hm := nMMR (2 *
 N / b) ((clog_le_iff_le_pow hk1).mpr z2); have hadd : (clog k R - 1) * (2 * N / b) + 2 * N / b = clog k R * (2 * N / b)
  := (by { rw [← Nat.add_one_mul, show clog k R - 1 + 1 = clog k R by omega] }); omega } }   }
/-! ### Shared Buffer, Run-List, and Arithmetic Helpers -/
private def dR (C : Config) : FR C := ⟨0, lt_of_lt_of_le bP(C) (C.block_le.trans C.memory_lt.le)⟩
private def rVal (C : Config) (dflt : FR C) (disk : ℕ → Option (FR C)) (bound : ℕ) (runs : List (ℕ × ℕ)) : Prop := ∀ r ∈
 runs, 0 < r.2 ∧ r.1 + r.2 ≤ bound ∧ (∀ i < r.2, (disk (r.1 + i)).isSome) ∧ (dVL dflt disk r.1 r.2).Pairwise (· ≤ ·)
private def rCat {α : Type*} (dflt : α) (disk : ℕ → Option α) (runs : List (ℕ × ℕ)) : List α := runs.flatMap fun r =>
  dVL dflt disk r.1 r.2
private def rTot (runs : List (ℕ × ℕ)) : ℕ := (runs.map Prod.snd).sum
local macro "dR(" c:ident ")" : term => `(dR $c) local macro "dV(" c:ident ")" : term => `(dVL (dR $c))
local macro "rV(" c:ident ")" : term => `(rVL (dR $c)) local macro "rC(" c:ident ")" : term => `(rCat (dR $c))
local macro "rVa(" c:ident ")" : term => `(rVal ($c) (dR $c))
private theorem rLenLeTot (C : Config) (z2 : FR C) (disk : ℕ → Option (FR C)) (z0 : ℕ) (runs : List (ℕ × ℕ)) (hv :
  rVal C z2 disk z0 runs) : runs.length ≤ rTot runs := by induction runs with
 | nil => { simp [rTot] }
 | cons r rs ih => { have h1 : 0 < r.2 := (hv r (by simp)).1; have h2 := ih fun x hx => hv x (by simp [hx]);
                     sO [rTot, lLC, mCc, sum_cons] at h2 ⊢; omega }
private theorem rCatLen {α : Type*} (z1 : α) (disk : ℕ → Option α) (z0 : List (ℕ × ℕ)) : (rCat z1 disk z0).length =
  rTot z0 := by induction z0 <;> simp [rCat, rTot]
private theorem rValMono (C : Config) (z2 : FR C) {d₁ d₂ : ℕ → Option (FR C)} {b1 b2 : ℕ} {runs : List (ℕ × ℕ)} (hb : b1
 ≤ b2) (heq : ∀ x < b1, d₂ x = d₁ x) (hv : rVal C z2 d₁ b1 runs) : rVal C z2 d₂ b2 runs := by {
 intro r hr; obtain ⟨z1, hbd, z0, hpw⟩ := hv r hr; refine ⟨z1, om, fun i hi => by {
 rw [heq (r.1 + i) om]; exact z0 i hi }, ?_⟩; rwa [dVLEq z2 fun i hi => heq (r.1 + i) om] }
private theorem rCatEq {α : Type*} (z0 : α) {d₁ d₂ : ℕ → Option α} {bound : ℕ} {runs : List (ℕ × ℕ)} (hbd : ∀ r ∈ runs,
  r.1 + r.2 ≤ bound) (heq : ∀ x < bound, d₂ x = d₁ x) : rCat z0 d₂ runs = rCat z0 d₁ runs := by induction runs with
 | nil => { rfl } | cons r rs ih => {
 sO [rCat, flatMap_cons]; have hr : r.1 + r.2 ≤ bound := hbd r (by simp); rw [dVLEq z0 fun i hi => heq (r.1 + i) om];
 congr 1; exact ih fun x hx => hbd x (by simp [hx]) }
private theorem rCatSwap3 {α : Type*} (z0 : α) (disk : ℕ → Option α) (A B C : List (ℕ × ℕ)) : (rCat z0 disk (A ++ B ++
 C)).Perm (rCat z0 disk B ++ rCat z0 disk (A ++ C)) := by
 sO [rCat, flatMap_append]; exact (perm_append_comm.append_right _).trans (by simp [lAA])
private theorem rTotPerm {N : ℕ} (z2 : Fin N) (disk : ℕ → Option (Fin N)) (z1 : List (ℕ × ℕ)) (hperm : (rCat z2 disk
  z1).Perm (finRange N)) : rTot z1 = N := by have h1 := hperm.length_eq; rwa [rCatLen, length_finRange] at h1
private theorem pwAppMin {α : Type*} [LinearOrder α] {L R1 R2 : List α} {x : α} (hL : L.Pairwise (· ≤ ·)) (z0 : ∀ a ∈ L,
 (∀ b ∈ x :: R1, a ≤ b) ∧ (∀ b ∈ R2, a ≤ b)) (hx1 : (x :: R1).Pairwise (· ≤ ·)) (hx2 : ∀ b ∈ R2, x ≤ b) : (L ++
 [x]).Pairwise (· ≤ ·) ∧ (∀ a ∈ L ++ [x], (∀ b ∈ R1, a ≤ b) ∧ (∀ b ∈ R2, a ≤ b)) := by {
 refine ⟨pairwise_append.mpr ⟨hL, pairwise_singleton _ _, fun a ha b hb => (by {
 sO [List.mem_singleton] at hb; rw [hb]; exact (z0 a ha).1 x (by simp) })⟩, fun a ha => ?_⟩;
 rcases mem_append.mp ha with ha | ha; { exact ⟨fun b hb => (z0 a ha).1 b (mCM x hb), (z0 a ha).2⟩ };
 { sO [List.mem_singleton] at ha; subst ha; exact ⟨(pairwise_cons.mp hx1).1, hx2⟩ } }
private theorem dVLSucc {α : Type*} (z0 : α) (disk : ℕ → Option α) (base pos : ℕ) (v : α) (hv : disk (base + pos) = some
  v) : dVL z0 disk base (pos + 1) = dVL z0 disk base pos ++ [v] := by rw [dVLAdd]; congr 1; simp [dVL, hv]
private theorem dVLCons {α : Type*} (z0 : α) (disk : ℕ → Option α) (base pos len : ℕ) (hlt : pos < len) (v : α) (hv :
 disk (base + pos) = some v) : dVL z0 disk (base + pos) (len - pos) = v :: dVL z0 disk (base + (pos + 1)) (len - (pos +
 1)) := by {
 rw [show len - pos = 1 + (len - (pos + 1)) by omega, dVLAdd];
 simp [dVL, hv, show base + pos + 1 = base + (pos + 1) by omega] }
private theorem memGetSome {α : Type*} : ∀ (xs : List α) (idx : ℕ) (x : α), xs[idx]? = some x → x ∈ xs
| [], _, _, h => by simp at h
| _ :: _, 0, _, h => by simp at h; subst h; exact mCS
| _ :: ys, idx + 1, x, h => by simp at h; exact mCM _ (memGetSome ys idx x h)
private def cDiv (a b : ℕ) : ℕ := (a + b - 1) / b
@[simp] private theorem cDiv0 {b : ℕ} (hb : 1 ≤ b) : cDiv 0 b = 0 := div_eq_of_lt om
private theorem cDiv1 {n k : ℕ} (hn : 1 ≤ n) (hle : n ≤ k) : cDiv n k = 1 := by {
 unfold cDiv; have h1 := Nat.div_pos (om : k ≤ n + k - 1) (om : 0 < k); have h2 := div_lt_of_lt_mul (om : n + k - 1 < k
 * 2); omega }
private theorem cDivLe {n k : ℕ} (hk : 1 ≤ k) : cDiv n k ≤ n := by {
 unfold cDiv; by_cases hn0 : n = 0; { subst hn0; simp [div_eq_of_lt (om : k - 1 < k)] }; by_cases hk1 : k = 1;
 { subst hk1; simp }; by_cases hn1 : n = 1; { subst hn1; simp [Nat.div_self (om : 0 < k)] }; apply div_le_of_le_mul;
 have h1 : 2 * n ≤ k * n := nMMR n om; have h2 : 2 * k ≤ k * n := (by {
 rw [nMC 2 k]; exact nMML k (show 2 ≤ n by omega) }); omega }
private theorem cDivLeDiv1 {a b : ℕ} (hb : 1 ≤ b) : cDiv a b ≤ a / b + 1 := by {
 unfold cDiv; have hdiv := div_add_mod a b; have hmod := mod_lt a hb; have h2 := div_lt_of_lt_mul (show a + b - 1 < b *
 (a / b + 2) by { rw [show b * (a / b + 2) = b * (a / b) + 2 * b by ring]; omega }); omega }
private theorem cDivSubMin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : cDiv (a - min b a) b + 1 = cDiv a b := by {
 by_cases hle : a ≤ b; { rw [min_eq_right hle, sSf, cDiv0 hb, cDiv1 ha hle] }; {
 rw [min_eq_left (om : b ≤ a)]; unfold cDiv;
 rw [show a - b + b - 1 = a - 1 by omega, show a + b - 1 = (a - 1) + b * 1 by omega, add_mul_div_left _ _ hb] } }
private theorem cDivAddLe (a c : ℕ) {b : ℕ} (hb : 1 ≤ b) : cDiv a b + cDiv c b ≤ cDiv (a + c) b + 1 := by {
 rcases Nat.eq_zero_or_pos a with rfl | ha; { rw [cDiv0 hb, nZAdd, nZAdd]; omega };
 rcases Nat.eq_zero_or_pos c with rfl | hc; { sO [cDiv0 hb, nAdd0]; omega }; have hlt : ∀ x : ℕ, 0 < x → (cDiv x b - 1)
  * b < x ∧ 1 ≤ cDiv x b := (by {
 intro x hx; have hx1 : x + b - 1 = (x - 1) + b * 1 := om; unfold cDiv; sO [hx1, add_mul_div_left _ _ hb]; have z0 : (x
 - 1) / b * b ≤ x - 1 := div_mul_le_self _ _; rw [Nat.add_sub_cancel]; exact ⟨lt_of_le_of_lt z0 om, Nat.le_add_left 1
 _⟩ }); obtain ⟨hxa, hca⟩ := hlt a ha; obtain ⟨hxc, hcc⟩ := hlt c hc; have hac_le : a + c ≤ cDiv (a + c) b * b := (by {
 unfold cDiv; set m := b * ((a + c + b - 1) / b); have hmod : m + (a + c + b - 1) % b = a + c + b - 1 := div_add_mod (a
 + c + b - 1) b; have hltm : (a + c + b - 1) % b < b := mod_lt _ hb; simpa [m, nMC] using (om : a + c ≤ m) }); have hsub
  : (cDiv a b + cDiv c b - 2) * b = (cDiv a b - 1) * b + (cDiv c b - 1) * b := (by {
 rw [show cDiv a b + cDiv c b - 2 = (cDiv a b - 1) + (cDiv c b - 1) by omega, Nat.add_mul] });
 have hsub_lt := Nat.lt_of_mul_lt_mul_right (show (cDiv a b + cDiv c b - 2) * b < cDiv (a + c) b * b by omega); omega }
private theorem oneAddCDivSub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 1 + cDiv (n - k) k = cDiv n k := by {
 unfold cDiv;
 rw [show n - k + k - 1 = n - 1 by omega, show n + k - 1 = (n - 1) + k * 1 by omega, add_mul_div_left _ _ hk]; omega }
private theorem divAddDivLe (a c b : ℕ) (hb : 1 ≤ b) : a / b + c / b ≤ (a + c) / b := (le_div_iff_mul_le hb).mpr
 ((Nat.add_mul (a / b) (c / b) b).symm ▸ Nat.add_le_add (div_mul_le_self a b) (div_mul_le_self c b))
private theorem sumCDivLe (rs : List (ℕ × ℕ)) {b : ℕ} (hb : 1 ≤ b) : (rs.map fun r => cDiv r.2 b).sum ≤ rTot rs / b +
  rs.length := by induction rs with
 | nil => { simp [rTot] } | cons r rs ih => {
 have h1 := cDivLeDiv1 (a := r.2) hb; have z0 := divAddDivLe r.2 (rTot rs) b hb;
 sO [mCc, sum_cons, lLC, rTot] at ih z0 ⊢; omega }
private theorem rVLAdd {M : ℕ} {α : Type*} (z0 : α) (ram : Fin M → Option α) (ramOff a b : ℕ) : rVL z0 ram ramOff (a +
 b) = rVL z0 ram ramOff a ++ rVL z0 ram (ramOff + a) b := by {
 apply ext_getElem; { simp }; intro i h1 _; have hi : i < a + b := (by simpa using h1); by_cases ha : i < a;
 { rw [getElem_append_left (by simpa using ha)]; simp [rVL] };
 { rw [getElem_append_right (by simpa using Nat.le_of_not_lt ha)]; simp [rVL, nAA, show a + (i - a) = i by omega] } }
private theorem rVLEq {M : ℕ} {α : Type*} (z0 : α) {r₁ r₂ : Fin M → Option α} {ramOff len : ℕ} (h : ∀ j : Fin M, ramOff
 ≤ j.val → j.val < ramOff + len → r₁ j = r₂ j) : rVL z0 r₁ ramOff len = rVL z0 r₂ ramOff len := by {
 unfold rVL; refine map_congr_left fun i _ => ?_; split_ifs with hi;
 { exact cA (fun o => o.getD z0) (h ⟨ramOff + i.val, hi⟩ (by simp) (by simp [i.isLt])) }; { rfl } }
private theorem rVLIn {C : Config} {α : Type*} (z1 : α) (s : Stores C α) (base rd cnt ramOff : ℕ) (hB : cnt ≤ cB(C)) (hM
 : ramOff + rd + cnt ≤ cM(C)) : rVL z1 ((aI (mkW C base cnt (ramOff + rd) hB hM) false).perform s).ram ramOff (rd + cnt)
 = rVL z1 s.ram ramOff rd ++ dVL z1 s.disk base cnt := by {
 have z0 := piMkWf (C := C) base cnt (ramOff + rd) hB hM s; rw [rVLAdd]; congr 1;
 { exact rVLEq z1 fun j _ hj2 => z0.2.2 j (Or.inl om) }; {
 apply ext_getElem; { simp }; {
 intro i h1 _; have hi : i < cnt := (by simpa using h1); sO [rVL, dVL, getElem_map, getElem_finRange, Fin.cast_mk]; sIf;
 { exact cA (fun o => o.getD z1) (z0.2.1 ⟨i, hi⟩) }; { omega } } } }
private theorem dVLOut {C : Config} {α : Type*} (z1 : α) (s : Stores C α) (base wr cnt ramOff : ℕ) (hB : cnt ≤ cB(C))
 (hM : ramOff + cnt ≤ cM(C)) : dVL z1 ((aO (mkW C (base + wr) cnt ramOff hB hM) true).perform s).disk base (wr + cnt) =
 dVL z1 s.disk base wr ++ rVL z1 s.ram ramOff cnt := by {
 have z0 := poMkWt (C := C) (base + wr) cnt ramOff hB hM s; rw [dVLAdd]; congr 1;
 { exact dVLEq z1 fun i hi => z0.2.1 (base + i) (Or.inl om) }; {
 apply ext_getElem; { simp }; {
 intro i h1 _; have hi : i < cnt := (by simpa using h1); sO [dVL, rVL, getElem_map, getElem_finRange, Fin.cast_mk]; sIf;
 { exact cA (fun o => o.getD z1) (z0.1 ⟨i, hi⟩) }; { omega } } } }
private def sPfx (M : ℕ) (cmp : Fin M → Fin M → Bool) (len : ℕ) : Fin M → Option (Fin M) :=
  let sorted := sIdx M cmp ((finRange M).take len); fun j => sorted[j.val]?
private theorem prSPfx {C : Config} (s : StoresR C) (len : ℕ) (z6 : len ≤ cM(C)) (z5 : ∀ i (hi : i < len), (s.ram ⟨i,
  lt_of_lt_of_le hi z6⟩).isSome) : let a := aR (sPfx cM(C) (cC(C) s.ram).2 len); let t := a.perform s; (∀ i (hi : i
  < len), (t.ram ⟨i, lt_of_lt_of_le hi z6⟩).isSome) ∧ (rV(C) t.ram 0 len).Pairwise (· ≤ ·) ∧ (rV(C) t.ram 0
  len).Perm (rV(C) s.ram 0 len) := by {
 let z8 : List (FM C) := (finRange cM(C)).take len; let z2 := sIdx cM(C) (cC(C) s.ram).2 z8;
 let val : FM C → FR C := fun j => (s.ram j).getD dR(C); have z1 : z8.length = len := (by {
 simp [z8, min_eq_left z6] }); have z0 : z2.length = len := (by simp [z2, sIdxLen, z1]); have z9 : ∀ i j, i.val < len →
  j.val < len → (cC(C) s.ram).2 i j = decide (val i ≤ val j) := fun i j hi hj => (by {
 obtain ⟨vi, hvi⟩ := isEx (z5 i.val hi); obtain ⟨vj, hvj⟩ := isEx (z5 j.val hj); simp [comparisons, val, hvi, hvj] });
 have hsp := sIdxSortPerm (cC(C) s.ram).2 val (fun j : FM C => j.val < len) z9 z8 (fun y hy => by {
 obtain ⟨k, hk, heq⟩ := mem_take_iff_getElem.mp hy; have : k = y.val := (by simpa using cVal heq); omega }); have z3 :
  rV(C) ((aR (sPfx cM(C) (cC(C) s.ram).2 len)).perform s).ram 0 len = z2.map val := (by {
 apply ext_getElem; { simp [z0] }; {
  intro i h1 _; have hi : i < len := (by simpa using h1); sO [rVL, Action.perform,
  sPfx, getElem_map, getElem_finRange, Fin.cast_mk, nZAdd]; sIf; { rw [getElem?_eq_getElem (z0.symm ▸ hi)]; rfl };
  { omega } } }); have z4 : rV(C) s.ram 0 len = z8.map val := (by { apply ext_getElem; { simp [z1] }; {
  intro i h1 _;
  have hi : i < len := (by simpa using h1); sO [rVL, getElem_map, getElem_finRange, Fin.cast_mk, nZAdd, z8,
  getElem_take, val]; sIf; { rfl }; { omega } } });
 refine ⟨fun i hi => ?_, by { rw [z3]; exact pairwise_map.mpr hsp.1 }, by { rw [z3, z4]; exact hsp.2.map val }⟩;
 obtain ⟨k, hk, z7⟩ := mem_take_iff_getElem.mp (hsp.2.mem_iff.mp (getElem_mem (om : i < z2.length)));
 have hkv : k = z2[i].val := (by simpa using cVal z7); sO [Action.perform, sPfx];
 change (z2[i]?.bind s.ram).isSome = true; rw [getElem?_eq_getElem (om : i < z2.length), bind_some, show z2[i] = ⟨k,
 lt_of_lt_of_le om z6⟩ from Fin.ext hkv.symm]; exact z5 k om }
@[reducible] private def mk1W (C : Config) (addr ramSlot : ℕ) (hram : ramSlot < cM(C)) : Window C :=
  mkW C addr 1 ramSlot bP(C) om
@[simp] private theorem cIn1 (C : Config) (addr ramSlot : ℕ) (hram : ramSlot < cM(C)) (e : Bool) : (aI (mk1W C addr
  ramSlot hram) e).cost = 1 := rfl
@[simp] private theorem cOut1 (C : Config) (addr ramSlot : ℕ) (hram : ramSlot < cM(C)) (e : Bool) : (aO (mk1W C addr
  ramSlot hram) e).cost = 1 := rfl
@[simp] private theorem prDisk {C : Config} {α : Type*} (f : FM C → Option (FM C)) (s : Stores C α) : ((aR f).perform
  s).disk = s.disk := rfl
@[simp] private theorem cRearr {C : Config} (f : FM C → Option (FM C)) : (aR f).cost = 0 := rfl
private theorem piMk1Wf {C : Config} {α : Type*} (addr ramSlot : ℕ) (z0 : ramSlot < cM(C)) (s : Stores C α) : ((aI (mk1W
 C addr ramSlot z0) false).perform s).disk = s.disk ∧ ((aI (mk1W C addr ramSlot z0) false).perform s).ram ⟨ramSlot, z0⟩
 = s.disk addr ∧ ∀ j : FM C, j.val ≠ ramSlot → ((aI (mk1W C addr ramSlot z0) false).perform s).ram j = s.ram j := by {
 have h := piMkWf (C := C) addr 1 ramSlot (bPos C) om s; exact ⟨h.1, by { simpa using h.2.1 ⟨0, om⟩ }, fun j hj => h.2.2
 j om⟩ }
private theorem poMk1Wt {C : Config} {α : Type*} (addr ramSlot : ℕ) (z0 : ramSlot < cM(C)) (s : Stores C α) : ((aO (mk1W
 C addr ramSlot z0) true).perform s).disk addr = s.ram ⟨ramSlot, z0⟩ ∧ (∀ x : ℕ, x ≠ addr → ((aO (mk1W C addr ramSlot
 z0) true).perform s).disk x = s.disk x) ∧ ((aO (mk1W C addr ramSlot z0) true).perform s).ram ⟨ramSlot, z0⟩ = none ∧ ∀ j
 : FM C, j.val ≠ ramSlot → ((aO (mk1W C addr ramSlot z0) true).perform s).ram j = s.ram j := by {
 have h := poMkWt (C := C) addr 1 ramSlot (bPos C) om s; exact ⟨by { simpa using h.1 ⟨0, om⟩ }, fun x hx => h.2.1 x om,
 by { simpa using h.2.2.1 ⟨0, om⟩ }, fun j hj => h.2.2.2 j om⟩ }
/-! ### Streaming 2-Way Merge Sort for `C.memory ≥ 2` (`M = 2` Specialization) -/
private inductive M2Ph where
  -- Merging run `(baseA, lenA)` and `(baseB, lenB)` into `outBase`.
  | merge (baseA lenA posA baseB lenB posB outBase outPos : ℕ) (has0 has1 : Bool)
  | dispatch -- Dispatching next merge batch or starting a new pass.
  | copy (srcBase pos : ℕ) (loaded : Bool) -- Copying the final sorted run at `srcBase` back to `[0, N)`.
  | clearRam -- Clearing RAM before halting.
  | done -- Halted.
  deriving DecidableEq, Repr
private structure M2St where
  phase : M2Ph -- Active phase.
  pd : List (ℕ × ℕ) -- Pending sorted runs `(base, len)` in current merge pass.
  oR : List (ℕ × ℕ) -- Completed sorted runs `(base, len)` of current merge pass.
  nF : ℕ -- Next unused disk address (`≥ N`).
  deriving DecidableEq, Repr
private def iSR (N : ℕ) : List (ℕ × ℕ) := (List.range N).map fun i => (i, 1)
private def sM2Init (N : ℕ) : M2St := ⟨.dispatch, iSR N, [], N⟩
private def sM2Step (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (obs : (FM C → Bool) × (FM C → FM C →
 Bool)) : Option (Action C × M2St) := let r0 : FM C := ⟨0, om⟩; let r1 : FM C := ⟨1, om⟩; match st.phase with
 | .done => none
 | .clearRam => some (.rearrange (fun _ => none), { st with phase := .done })
 | .copy srcBase pos loaded => if pos < cN(C) then if !loaded then some (.input (mk1W C (srcBase + pos) 0 om)
  false, { st with phase := .copy srcBase pos true }) else some (.output (mk1W C pos 0 om) true,
  { st with phase := .copy srcBase (pos + 1) false }) else some (.rearrange (fun _ => none),
  { st with phase := .clearRam })
 | .dispatch => match st.pd with
  | (bA, lA) :: (bB, lB) :: rest => some (.rearrange (fun _ => none), ⟨.merge bA lA 0 bB lB 0 st.nF 0 false false, rest,
   st.oR, st.nF + lA + lB⟩)
  | last => match st.oR ++ last with
   | [] => some (.rearrange (fun _ => none), { st with phase := .clearRam })
   | [(b0, _)] => some (.rearrange (fun _ => none), ⟨.copy b0 0 false, [], [], st.nF⟩)
   | nextPass => some (.rearrange (fun _ => none), ⟨.dispatch, nextPass, [], st.nF⟩)
 | .merge bA lA pA bB lB pB outB outP h0 h1 => if !h0 && pA < lA then some (.input (mk1W C (bA + pA) 0 om) false,
  { st with phase := .merge bA lA (pA + 1) bB lB pB outB outP true h1 }) else if !h1 && pB < lB then some (.input (mk1W
  C (bB + pB) 1 om) false, { st with phase := .merge bA lA pA bB lB (pB + 1) outB outP h0 true }) else if h0 && h1 then
  if obs.2 r0 r1 then some (.output (mk1W C (outB + outP) 0 om) true,
  { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) false h1 }) else some (.output (mk1W C (outB + outP) 1 om)
  true, { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) h0 false }) else if h0 then some (.output (mk1W C
  (outB + outP) 0 om) true, { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) false h1 }) else if h1 then some
  (.output (mk1W C (outB + outP) 1 om) true, { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) h0 false })
  else some (.rearrange (fun _ => none), { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
private def m2V (C : Config) (dflt : FR C) (s : StoresR C) (b l p : ℕ) (has : Bool) (slot : FM C) : List (FR C) :=
  (if has then [(s.ram slot).getD dflt] else []) ++ dVL dflt s.disk (b + p) (l - p)
local macro "m2(" c:ident ")" : term => `(m2V ($c) (dR $c))
private def IM2 (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (s : StoresR C) : Prop := cN(C) ≤ st.nF ∧
 match st.phase with
 | .done => (∀ j, s.ram j = none) ∧ (∀ i < cN(C), (s.disk i).isSome) ∧ (dV(C) s.disk 0 cN(C)).Pairwise (· ≤ ·) ∧
  (dV(C) s.disk 0 cN(C)).Perm (finR C)
 | .clearRam => (∀ i < cN(C), (s.disk i).isSome) ∧ (dV(C) s.disk 0 cN(C)).Pairwise (· ≤ ·) ∧ (dV(C) s.disk 0
  cN(C)).Perm (finR C)
 | .copy srcBase pos loaded => cN(C) ≤ srcBase ∧ srcBase + cN(C) ≤ st.nF ∧ pos ≤ cN(C) ∧ (loaded = true → pos < cN(C) ∧
  s.ram ⟨0, om⟩ = s.disk (srcBase + pos)) ∧ (∀ i < cN(C), (s.disk (srcBase + i)).isSome) ∧ (dV(C) s.disk srcBase
  cN(C)).Pairwise (· ≤ ·) ∧ (dV(C) s.disk srcBase cN(C)).Perm (finR C) ∧ (∀ i < pos, s.disk i = s.disk (srcBase + i))
 | .dispatch => rVa(C) s.disk st.nF st.pd ∧ rVa(C) s.disk st.nF st.oR ∧ (∀ r ∈ st.oR, cN(C) ≤ r.1) ∧ ((∀ r ∈
  st.pd, cN(C) ≤ r.1) ∨ 2 ≤ st.pd.length + 2 * st.oR.length) ∧ 1 ≤ (st.pd ++ st.oR).length ∧ rTot (st.oR ++ st.pd) =
  cN(C) ∧ (rC(C) s.disk (st.oR ++ st.pd)).Perm (finR C)
 | .merge bA lA pA bB lB pB outB outP h0 h1 =>
  let r0 : FM C := ⟨0, om⟩;
  let r1 : FM C := ⟨1, om⟩; 0 < lA ∧ 0 < lB ∧ pA ≤ lA ∧ pB ≤ lB ∧ cN(C) ≤ outB ∧ bA + lA ≤ outB ∧ bB + lB ≤
   outB ∧ outB + lA + lB ≤ st.nF ∧ outP + (if h0 then 1 else 0) + (lA - pA) + (if h1 then 1 else 0) + (lB - pB) = lA +
   lB ∧ (h0 = true → ∃ x, s.ram r0 = some x) ∧ (h1 = true → ∃ x, s.ram r1 = some x) ∧ rVa(C) s.disk outB st.pd ∧
   rVa(C) s.disk outB st.oR ∧ (∀ r ∈ st.oR, cN(C) ≤ r.1) ∧ (∀ i < lA, (s.disk (bA + i)).isSome) ∧ (∀ i < lB, (s.disk
   (bB + i)).isSome) ∧ (∀ i < outP, (s.disk (outB + i)).isSome) ∧ (m2(C) s bA lA pA h0 r0).Pairwise (· ≤ ·) ∧
   (m2(C) s bB lB pB h1 r1).Pairwise (· ≤ ·) ∧ (dV(C) s.disk outB outP).Pairwise (· ≤ ·) ∧ (∀ x ∈ dV(C) s.disk
   outB outP, (∀ y ∈ m2(C) s bA lA pA h0 r0, x ≤ y) ∧ (∀ y ∈ m2(C) s bB lB pB h1 r1, x ≤ y)) ∧ ((dV(C) s.disk
   outB outP ++ m2(C) s bA lA pA h0 r0 ++ m2(C) s bB lB pB h1 r1 ++ rC(C) s.disk (st.oR ++
   st.pd)).Perm (finR C))
private def m2PR (st : M2St) : ℕ := match st.phase with
  | .merge .. => st.oR.length + 1 + (st.pd.length + 1) / 2 | _ => st.oR.length + (st.pd.length + 1) / 2
private def pM2 (N : ℕ) (st : M2St) : ℕ := match st.phase with
  | .done | .clearRam => 0
  | .copy _ pos loaded => 2 * (N - pos) - (if loaded then 1 else 0)
  | .dispatch => 2 * rTot st.pd + pBud 2 1 N (m2PR st) + 2 * N
  | .merge _ lA pA _ lB pB _ outP _ _ => (lA - pA) + (lB - pB) + (lA + lB - outP) + 2 * rTot st.pd + pBud 2 1 N (m2PR
   st) + 2 * N
private def mM2 (N : ℕ) (st : M2St) : ℕ := match st.phase with
  | .done => 0 | .clearRam => 1
  | .copy _ pos loaded => 2 + 3 * (N - pos) + (if loaded then 0 else 1)
  | .dispatch => 4 + 3 * N + (10 * N + 20) * m2PR st + 3 * rTot st.pd + 4 * st.pd.length + 2 * st.oR.length
  | .merge _ lA pA _ lB pB _ outP _ _ => 4 + 3 * N + (10 * N + 20) * m2PR st + 3 * rTot st.pd + 4 * st.pd.length + 2 *
   st.oR.length + 3 + (lA - pA) + (lB - pB) + (lA + lB - outP)
@[simp] private theorem runsTotalLen_initSingletonRuns (N : ℕ) : rTot (iSR N) = N := by
 have z0 : (iSR N).map Prod.snd = List.replicate N 1 := (by apply ext_getElem <;> simp [iSR]); simp [rTot, z0]
private theorem rCatISR {α : Type*} (z0 : α) (disk : ℕ → Option α) (k : ℕ) : rCat z0 disk (iSR k) =
  dVL z0 disk 0 k := by induction k with
 | zero => { simp [iSR, rCat, dVL] }
 | succ k ih => { rw [show iSR (k + 1) = iSR k ++ [(k, 1)] by simp [iSR, range_succ], rCat, flatMap_append];
                  exact (cA (· ++ _) ih).trans (by simp [dVLAdd]) }
private theorem invM2_init (C : Config) (hM : 2 ≤ cM(C)) (π : PermR C) : IM2 C hM (sM2Init cN(C)) (file C π) := by {
 dO [IM2, sM2Init]; have z0 : 0 < cN(C) := lt_of_lt_of_le bP(C) (C.block_le.trans C.memory_lt.le);
 have z1 : rVa(C) (file C π).disk cN(C) (iSR cN(C)) := (by {
 intro r hr; sO [iSR, mem_map, List.mem_range] at hr; rcases hr with ⟨i, hi, rfl⟩; exact ⟨om, om, fun j hj =>
 by { rw [show j = 0 by omega]; simp [file, hi] }, (by simp [dVL])⟩ }); have hN2 : 2 ≤ cN(C) := (lt_of_le_of_lt
 hM C.memory_lt).le; refine ⟨le_rfl, z1, fun _ h => by simp at h, fun _ h => by simp at h, Or.inr (by {
 simp [iSR]; omega }), by { simp [iSR]; exact z0 }, by simp, ?_⟩; rw [nAp, rCatISR]; simpa [dR] using dVLFileP C π }
private theorem sM2DispC (C : Config) (hM : 2 ≤ cM(C)) (pend outR : List (ℕ × ℕ)) (nf b0 l0 : ℕ) (s : StoresR C) (hNF
  : cN(C) ≤ nf) (z3 : cN(C) ≤ b0) (hr0 : 0 < l0 ∧ b0 + l0 ≤ nf ∧ (∀ i < l0, (s.disk (b0 + i)).isSome) ∧ (dV(C)
  s.disk b0 l0).Pairwise (· ≤ ·)) (z2 : rTot (outR ++ pend) = cN(C)) (z0 : (rC(C) s.disk (outR ++ pend)).Perm
  (finR C)) (z1 : outR ++ pend = [(b0, l0)]) (hm : mM2 cN(C) ⟨.copy b0 0 false, [], [], nf⟩ < mM2 cN(C) ⟨.dispatch,
  pend, outR, nf⟩) (hp : pM2 cN(C) ⟨.copy b0 0 false, [], [], nf⟩ ≤ pM2 cN(C) ⟨.dispatch, pend, outR,
  nf⟩) : let a := aR (fun _ : FM C => none); let st' : M2St := ⟨.copy b0 0 false, [], [], nf⟩; IM2 C hM st' (a.perform
  s) ∧ mM2 cN(C) st' < mM2 cN(C) ⟨.dispatch, pend, outR, nf⟩ ∧ pM2 cN(C) st' + a.cost ≤ pM2 cN(C) ⟨.dispatch, pend,
  outR, nf⟩ := by {
 have hl0 : l0 = cN(C) := (by rw [z1] at z2; simpa [rTot] using z2);
 have hc : dV(C) s.disk b0 cN(C) = rC(C) s.disk (outR ++ pend) := (by rw [z1, hl0]; simp [rCat]); exact ⟨⟨hNF, z3,
 by { dO0; omega }, nZl _, fun h => bNC h, by { simpa [hl0] using hr0.2.2.1 }, by {
 simpa [hl0] using hr0.2.2.2 }, by { sO [prDisk]; rw [hc]; exact z0 }, fun _ hi => absurd hi (not_lt_zero _)⟩, hm, hp⟩ }
private theorem sM2DispN (C : Config) (hM : 2 ≤ cM(C)) (pend outR : List (ℕ × ℕ)) (nf : ℕ) (s : StoresR C) (hNF :
  cN(C) ≤ nf) (z8 : rVa(C) s.disk nf pend) (z9 : rVa(C) s.disk nf outR) (htot : rTot (outR ++ pend) = cN(C)) (z7
  : (rC(C) s.disk (outR ++ pend)).Perm (finR C)) (z3 : 2 ≤ (outR ++ pend).length) (z5 : pend = [] ∨ ∃ r, pend =
  [r]) : let a := aR (fun _ : FM C => none); let st' : M2St := ⟨.dispatch, outR ++ pend, [], nf⟩;
  IM2 C hM st' (a.perform s) ∧ mM2 cN(C) st' < mM2 cN(C) ⟨.dispatch, pend, outR, nf⟩ ∧ pM2 cN(C) st' + a.cost ≤
  pM2 cN(C) ⟨.dispatch, pend, outR, nf⟩ := by {
 have z4' : rVa(C) s.disk nf (outR ++ pend) := fun r hr => (mem_append.mp hr).elim (z9 r) (z8 r); have z2 := (by {
 simpa [htot] using rLenLeTot C dR(C) s.disk nf _ z4' }); have z1 := rLenLeTot C dR(C) s.disk nf outR z9;
 have z6 : (pend.length + 1) / 2 = pend.length := (by rcases z5 with rfl | ⟨r, rfl⟩ <;> simp); have hdiv : (outR.length
 + pend.length + 1) / 2 < outR.length + pend.length := (by simp at z3; omega);
 have hmul : (10 * cN(C) + 20) * ((outR.length + pend.length + 1) / 2) + (10 * cN(C) + 20) ≤ (10 * cN(C) + 20) *
  (outR.length + pend.length) := (by rw [← Nat.mul_succ]; exact nMML (10 * cN(C) + 20) hdiv); have z0 : pBud 2 1 cN(C)
  (outR ++ pend).length = (2 * cN(C) / 1 + 2 * (outR ++ pend).length) + pBud 2 1 cN(C) (((outR ++ pend).length + 2 - 1)
 / 2) := (by {
 rw [pBud]; simp [show ¬ outR.length + pend.length ≤ 1 by { simp at z3; omega }] }); have hsub : ((outR ++ pend).length
 + 1) / 2 = ((outR ++ pend).length + 2 - 1) / 2 := om;
 have htr : rTot outR + rTot pend = cN(C) := (by simpa [rTot] using htot); refine ⟨⟨hNF, z4', fun _ h => (by simp at h),
 fun _ h => (by simp at h), Or.inr (by simp at z3 ⊢; omega), by { simp; omega }, (by simpa using htot),
 (by simpa using z7)⟩, by { sO [mM2, m2PR, length_nil, lLA, nZAdd, z6] at hmul htr z1 z2 ⊢; omega },
 (by { sO [pM2, m2PR, length_nil, lLA, cRearr, nZAdd, z6] at z0 hsub htr ⊢; rw [z0, Nat.div_one, ← hsub]; omega })⟩ }
private theorem sM2In (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (bA lA pA bB lB pB outB outP : ℕ) (h0 h1 : Bool) (is0 :
  Bool) (s : StoresR C) (hph : st.phase = .merge bA lA pA bB lB pB outB outP h0 h1) (hinv : IM2 C hM st s) (hh_f : (if
  is0 then h0 else h1) = false) (hlt : (if is0 then pA < lA else pB < lB)) :
  let addr := if is0 then bA + pA else bB + pB; let slot := if is0 then 0 else 1;
  let a := aI (mk1W C addr slot (by dO [slot]; sIf <;> omega)) false;
  let st' : M2St := ⟨.merge bA lA (if is0 then pA + 1 else pA) bB lB (if is0 then pB else pB + 1) outB outP (if is0 then
   true else h0) (if is0 then h1 else true), st.pd, st.oR, st.nF⟩; IM2 C hM st' (a.perform s) ∧ mM2 cN(C) st' <
   mM2 cN(C) st ∧ pM2 cN(C) st' + a.cost ≤ pM2 cN(C) st := by {
 rcases hinv with ⟨hNF, invM⟩; rw [hph] at invM; rcases invM with ⟨hlA, hlB, hpA, hpB, z10, z8, z6, z1, z7, hs0, hs1,
 z5, hout, z4, z2, z0, z3, hpwA, hpwB, hpwO, hdom, z9⟩; intro addr slot a st';
 have hdisk : (a.perform s).disk = s.disk := (piMk1Wf (C := C) addr slot (by dO [slot]; sIf <;> omega) s).1; have ⟨hs0',
 hs1', hmA, hmB, hm2, hp2⟩ : ((if is0 then true else h0) = true → ∃ x, (a.perform s).ram ⟨0, om⟩ = some x) ∧ ((if is0
 then h1 else true) = true → ∃ x, (a.perform s).ram ⟨1, om⟩ = some x) ∧ m2(C) (a.perform s) bA lA (if is0 then pA + 1
 else pA) (if is0 then true else h0) ⟨0, om⟩ = m2(C) s bA lA pA h0 ⟨0, om⟩ ∧ m2(C) (a.perform s) bB lB (if is0 then pB
 else pB + 1) (if is0 then h1 else true) ⟨1, om⟩ = m2(C) s bB lB pB h1 ⟨1, om⟩ ∧ mM2 cN(C) st' < mM2 cN(C) st ∧ pM2
  cN(C) st' + a.cost ≤ pM2 cN(C) st := (by {
 cases is0; {
 dO [addr, slot, a, st']; sO [fEqT, ↓reduceIte] at hh_f hlt ⊢; subst hh_f;
 have hact := piMk1Wf (C := C) (bB + pB) 1 om s; obtain ⟨v, hv⟩ := isEx (z0 pB hlt); have hr1' : ((aI (mk1W C (bB + pB)
 1 om) false).perform s).ram ⟨1, om⟩ = some v := (by rw [hact.2.1, hv]); have hr0' : ((aI (mk1W C (bB + pB) 1 om)
 false).perform s).ram ⟨0, om⟩ = s.ram ⟨0, om⟩ := hact.2.2 ⟨0, om⟩ (by simp); refine ⟨fun hh0 =>
 by { rw [hr0']; exact hs0 hh0 }, fun _ => ⟨v, hr1'⟩, (by sO [m2V]; rw [hact.1, hr0']), (by {
 sO [m2V, fEqT, ↓reduceIte, nAp]; rw [hact.1, hr1']; sO [gDs, singleton_append]; exact (dVLCons dR(C) s.disk bB pB lB
 hlt v hv).symm }), (by { sO [mM2, hph, m2PR]; omega }), (by { sO [pM2, hph, m2PR, cIn1]; omega })⟩ }; {
 dO [addr, slot, a, st']; sO [↓reduceIte] at hh_f hlt ⊢; subst hh_f; have hact := piMk1Wf (C := C) (bA + pA) 0 om s;
 obtain ⟨v, hv⟩ := isEx (z2 pA hlt);
 have hr0' : ((aI (mk1W C (bA + pA) 0 om) false).perform s).ram ⟨0, om⟩ = some v := (by rw [hact.2.1, hv]);
 have hr1' : ((aI (mk1W C (bA + pA) 0 om) false).perform s).ram ⟨1, om⟩ = s.ram ⟨1, om⟩ := hact.2.2 ⟨1, om⟩ (by simp);
 refine ⟨fun _ => ⟨v, hr0'⟩, fun hh1 => by { rw [hr1']; exact hs1 hh1 }, (by {
 sO [m2V, fEqT, ↓reduceIte, nAp]; rw [hact.1, hr0']; sO [gDs, singleton_append]; exact (dVLCons dR(C) s.disk bA pA lA
 hlt v hv).symm }), (by sO [m2V]; rw [hact.1, hr1']), (by { sO [mM2, hph, m2PR]; omega }),
 (by { sO [pM2, hph, m2PR, cIn1]; omega })⟩ } }); refine ⟨⟨hNF, hlA, hlB, ?_, ?_, z10, z8, z6, z1, ?_, hs0', hs1',
 (by rw [hdisk]; exact z5), (by rw [hdisk]; exact hout), z4, (by rw [hdisk]; exact z2), (by rw [hdisk]; exact z0),
 (by rw [hdisk]; exact z3), (by rw [hmA]; exact hpwA), (by rw [hmB]; exact hpwB), (by rw [hdisk]; exact hpwO),
 (by rw [hdisk, hmA, hmB]; exact hdom), (by rw [hdisk, hmA, hmB]; exact z9)⟩, hm2, hp2⟩;
 all_goals { cases is0 <;> { sO [fEqT, ↓reduceIte] at hh_f hlt ⊢; subst hh_f; simp at z7 ⊢; omega } } }
private theorem sM2Out (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (bA lA pA bB lB pB outB outP : ℕ) (h0 h1 : Bool) (is0
  : Bool) (s : StoresR C) (hph : st.phase = .merge bA lA pA bB lB pB outB outP h0 h1) (hinv : IM2 C hM st s) (hh_t :
  (if is0 then h0 else h1) = true) (hmin : ∀ x ∈ m2(C) s (if is0 then bB else bA) (if is0 then lB else lA) (if is0
  then pB else pA) (if is0 then h1 else h0) ⟨if is0 then 1 else 0, by sIf <;> omega⟩, (s.ram ⟨if is0 then 0 else
  1, by sIf <;> omega⟩).getD dR(C) ≤ x) :
  let a := aO (mk1W C (outB + outP) (if is0 then 0 else 1) (by sIf <;> omega)) true;
  let st' : M2St := ⟨.merge bA lA pA bB lB pB outB (outP + 1) (if is0 then false else h0) (if is0 then h1 else false),
   st.pd, st.oR, st.nF⟩; IM2 C hM st' (a.perform s) ∧ mM2 cN(C) st' < mM2 cN(C) st ∧ pM2 cN(C) st' + a.cost ≤
   pM2 cN(C) st := by
 rcases hinv with ⟨hNF, invM⟩; rw [hph] at invM; rcases invM with ⟨hlA, hlB, hpA, hpB, z22, z17, z15, z6, z16, hs0, hs1,
 z14, hout, z12, z9, z5, z10, hpwA, hpwB, hpwO, hdom, z19⟩; let slot : FM C := ⟨if is0 then 0 else 1,
 by sIf <;> omega⟩; let s' := (aO (mk1W C (outB + outP) slot.val slot.isLt) true).perform s;
 have hact := poMk1Wt (C := C) (outB + outP) slot.val slot.isLt s; have z8 : ∀ x < outB + outP, s'.disk x = s.disk x :=
 fun x hx => hact.2.1 x om; have z2 : ∀ x < outB, s'.disk x = s.disk x := fun x hx => z8 x om;
 have z11 : ∃ v, s.ram slot = some v := (by {
 cases is0 <;> sO [↓reduceIte, fEqT] at hh_t ⊢ <;> [exact hs1 hh_t; exact hs0 hh_t] }); rcases z11 with ⟨v, hv⟩;
 have z7 : s'.disk (outB + outP) = some v := (by rw [hact.1, hv])
 have z4 : dV(C) s'.disk outB (outP + 1) = dV(C) s.disk outB outP ++ [v] := by
  rw [dVLSucc _ _ outB outP v z7, dVLEq dR(C) fun i hi => z8 (outB + i) om]
 have z16' : outP + 1 + (if (if is0 then false else h0) then 1 else 0) + (lA - pA) + (if (if is0 then h1 else false)
  then 1 else 0) + (lB - pB) = lA + lB := (by
  cases is0 <;> sO [↓reduceIte, fEqT] at hh_t z16 ⊢ <;> rw [hh_t] at z16 <;> sO [↓reduceIte] at z16 <;> omega)
 have hs0' : (if is0 then false else h0) = true → ∃ v, s'.ram ⟨0, om⟩ = some v := fun h => by
  cases is0; exact (by rw [hact.2.2.2 ⟨0, om⟩ (by simp [slot])]; exact hs0 h); exact bNC h
 have hs1' : (if is0 then h1 else false) = true → ∃ v, s'.ram ⟨1, om⟩ = some v := fun h => by
  cases is0; exact bNC h; exact (by rw [hact.2.2.2 ⟨1, om⟩ (by simp [slot])]; exact hs1 h)
 have z23 : rC(C) s'.disk (st.oR ++ st.pd) = rC(C) s.disk (st.oR ++ st.pd) := rCatEq dR(C) (fun r hr =>
 (mem_append.mp hr).elim (fun h => (hout r h).2.1) (fun h => (z14 r h).2.1)) z2; suffices hrest : (m2(C) s' bA lA pA
 (if is0 then false else h0) ⟨0, om⟩).Pairwise (· ≤ ·) ∧ (m2(C) s' bB lB pB (if is0 then h1 else false) ⟨1,
 om⟩).Pairwise (· ≤ ·) ∧ (dV(C) s'.disk outB (outP + 1)).Pairwise (· ≤ ·) ∧ (∀ x ∈ dV(C) s'.disk outB (outP
 + 1), (∀ y ∈ m2(C) s' bA lA pA (if is0 then false else h0) ⟨0, om⟩, x ≤ y) ∧ (∀ y ∈ m2(C) s' bB lB pB (if
 is0 then h1 else false) ⟨1, om⟩, x ≤ y)) ∧ ((dV(C) s'.disk outB (outP + 1) ++ m2(C) s' bA lA pA (if is0
 then false else h0) ⟨0, om⟩ ++ m2(C) s' bB lB pB (if is0 then h1 else false) ⟨1, om⟩ ++
 rC(C) s'.disk (st.oR ++ st.pd)).Perm (finR C)) from ⟨⟨hNF, hlA, hlB, hpA, hpB, z22, z17, z15, z6, z16', hs0', hs1',
 rValMono C dR(C) le_rfl z2 z14, rValMono C dR(C) le_rfl z2 hout, z12,
 (fun i hi => by rw [z2 (bA + i) om]; exact z9 i hi), (fun i hi => by rw [z2 (bB + i) om]; exact z5 i hi),
 (fun i hi => if hip : i = outP then by rw [hip]; change (s'.disk (outB + outP)).isSome = true; simp [z7] else by
  rw [z8 (outB + i) om]; exact z10 i om), hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
 hrest.2.2.2.2⟩, by { sO [mM2, hph, m2PR]; omega }, by { sO [pM2, hph, m2PR, cOut1]; omega }⟩; cases is0; {
 sO [fEqT, ↓reduceIte, slot] at hh_t hmin hv z4 ⊢; subst hh_t
 have hr0' : s'.ram ⟨0, om⟩ = s.ram ⟨0, om⟩ := hact.2.2.2 ⟨0, om⟩ (by simp [slot])
 have z18 : m2(C) s bB lB pB true ⟨1, om⟩ = v :: dV(C) s.disk (bB + pB) (lB - pB) := by simp [m2V, hv]
 have z20 : m2(C) s' bB lB pB false ⟨1, om⟩ = dV(C) s.disk (bB + pB) (lB - pB) := by
  simpa [m2V] using dVLEq dR(C) fun i hi => z2 (bB + pB + i) om
 have z13 : m2(C) s' bA lA pA h0 ⟨0, om⟩ = m2(C) s bA lA pA h0 ⟨0, om⟩ := by
  sO [m2V, hr0']; congr 1; exact dVLEq dR(C) fun i hi => z2 (bA + pA + i) om
 have z0 : (v :: dV(C) s.disk (bB + pB) (lB - pB)).Pairwise (· ≤ ·) := by rwa [← z18]
 have z3 := pwAppMin hpwO (fun a ha => ⟨fun b hb => (hdom a ha).2 b (by simpa [z18] using hb), (hdom a ha).1⟩) z0 fun
  x hx => by simpa [hv] using hmin x hx
 refine ⟨(by rw [z13]; exact hpwA), (by rw [z20]; exact (pairwise_cons.mp z0).2), (by rw [z4]; exact z3.1),
  (by rw [z4, z13, z20]; exact fun x hx => ⟨(z3.2 x hx).2, (z3.2 x hx).1⟩), ?_⟩
 rw [z4, z13, z20, z23]; rw [z18] at z19; simpa [lAA] using ((((perm_append_comm (l₁ := [v]) (l₂ := m2(C) s bA lA pA h0
  ⟨0, om⟩)).append_left _).append_right _).append_right _).trans (by simpa [lAA] using z19) }; {
 sO [↓reduceIte, slot] at hh_t hmin hv z4 ⊢; subst hh_t
 have hr1' : s'.ram ⟨1, om⟩ = s.ram ⟨1, om⟩ := hact.2.2.2 ⟨1, om⟩ (by simp [slot])
 have z21 : m2(C) s bA lA pA true ⟨0, om⟩ = v :: dV(C) s.disk (bA + pA) (lA - pA) := by simp [m2V, hv]
 have z13 : m2(C) s' bA lA pA false ⟨0, om⟩ = dV(C) s.disk (bA + pA) (lA - pA) := by
  simpa [m2V] using dVLEq dR(C) fun i hi => z2 (bA + pA + i) om
 have z20 : m2(C) s' bB lB pB h1 ⟨1, om⟩ = m2(C) s bB lB pB h1 ⟨1, om⟩ := by
  sO [m2V, hr1']; congr 1; exact dVLEq dR(C) fun i hi => z2 (bB + pB + i) om
 have z1 : (v :: dV(C) s.disk (bA + pA) (lA - pA)).Pairwise (· ≤ ·) := by rwa [← z21]
 have z3 := pwAppMin hpwO (by simpa [z21] using hdom) z1 fun b hb => by simpa [hv] using hmin b hb
 exact ⟨(by rw [z13]; exact (pairwise_cons.mp z1).2), (by rw [z20]; exact hpwB), (by rw [z4]; exact z3.1),
  (by rw [z4, z13, z20]; exact z3.2), (by rw [z4, z13, z20, z23]; simpa [z21, lAA] using z19)⟩ }
private def M2OK (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (s : StoresR C) : Prop := match sM2Step C hM st (cC(C) s.ram)
  with
  | none => (∀ j, s.ram j = none) ∧ ∀ i : FR C, s.disk i.val = some i
  | some (a, st') => IM2 C hM st' (a.perform s) ∧ mM2 cN(C) st' < mM2 cN(C) st ∧ pM2 cN(C) st' + a.cost ≤ pM2 cN(C) st
private theorem sM2Disp (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (s : StoresR C) (hinv : IM2 C hM st s) (hphase :
 st.phase = .dispatch) : M2OK C hM st s := by {
 rcases hinv with ⟨hNF, hph⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hphase hNF hph; subst hphase;
 rcases hph with ⟨z10, hout, z8, z12, hne, htot, z15⟩; unfold M2OK; sO [sM2Step]; cases pend with
  | nil => {
    cases outR with
    | nil => { exfalso; sO [aNl, length_nil, Nat.not_le_of_lt Nat.zero_lt_one] at hne }
    | cons r0 tl => {
 rcases r0 with ⟨b0, l0⟩; cases tl with
      | nil => exact sM2DispC C hM [] [(b0, l0)] nf b0 l0 s hNF (z8 (b0, l0) mCS) (hout (b0, l0) mCS) htot z15 rfl
                (by sO [mM2, nSub0, fEqT, ↓reduceIte]; omega) (by sO [pM2, nSub0, fEqT, ↓reduceIte]; omega)
      | cons r1 tl2 => {
 exact sM2DispN C hM [] ((b0, l0) :: r1 :: tl2) nf s hNF z10 hout htot z15 (by sO [lLA, lLC]; omega)
  (Or.inl rfl) }   }   }
  | cons rA tl => {
 rcases rA with ⟨bA, lA⟩; cases tl with
    | nil => {
      cases outR with
      | nil => {
 exact sM2DispC C hM [(bA, lA)] [] nf bA lA s hNF (z12.elim (fun hb => hb (bA, lA) mCS) (fun h2 =>
  (by sO [lLC, length_nil] at h2; omega))) (z10 (bA, lA) mCS) htot z15 rfl (by sO [mM2, nSub0, fEqT, ↓reduceIte]; omega)
  (by sO [pM2, nSub0, fEqT, ↓reduceIte]; omega) }
      | cons r0 rrest => {
 have z21 := sM2DispN C hM [(bA, lA)] (r0 :: rrest) nf s hNF z10 hout htot z15 (by sO [lLA, lLC]; omega) (Or.inr ⟨(bA,
  lA), rfl⟩); rcases rrest with _ | ⟨_, _⟩ <;> exact z21 }   }
    | cons rB rest => {
 rcases rB with ⟨bB, lB⟩; have hA := z10 (bA, lA) mCS; have hB := z10 (bB, lB) (mCM _ mCS);
 have htot' : lA + lB + rTot rest = rTot ((bA, lA) :: (bB, lB) :: rest) := (by sO [rTot, mCc, sum_cons]; omega); have
  z15' : (dV(C) s.disk bA lA ++ dV(C) s.disk bB lB ++ rC(C) s.disk (outR ++ rest)).Perm (finR C) := (by {
 have hsw := (rCatSwap3 dR(C) s.disk outR [(bA, lA), (bB, lB)] rest).symm.trans
  (by sA [lAA, List.cons_append, nAp] using z15); sA [rCat, flatMap_cons, List.flatMap_nil, aNl, lAA] using hsw });
 have z2 : outR.length + 1 + (rest.length + 1) / 2 = outR.length + (rest.length + 1 + 1 + 1) / 2 := om;
 refine ⟨⟨(by dO0; omega), hA.1, hB.1, nZl _, nZl _, hNF, hA.2.1, hB.2.1, le_rfl,
  (by sO [fEqT, ↓reduceIte, nSub0, nZAdd]; omega), fun h => bNC h, fun h => bNC h, rValMono C dR(C) om (fun _ _ => rfl)
  (fun r hr => z10 r (mCM _ (mCM _ hr))), (by sA [prDisk] using hout), z8, hA.2.2.1, hB.2.2.1, fun _ h => absurd h
  (not_lt_zero _), (by sA [m2V, Action.perform, fEqT, ↓reduceIte, nAp, nAdd0, nSub0] using hA.2.2.2),
  (by sA [m2V, Action.perform, fEqT, ↓reduceIte, nAp, nAdd0, nSub0] using hB.2.2.2), (by sO [dVL0, List.Pairwise.nil]),
  fun _ h => (by sO [dVL0, nMN] at h),
  (by sA [dVL, m2V, fEqT, ↓reduceIte, finRange_zero, mNl, nAp, nAdd0, nSub0, prDisk] using z15')⟩,
  (by sO [mM2, m2PR, lLC, rTot, mCc, sum_cons]; rw [z2]; omega),
  (by sO [pM2, m2PR, lLC, cRearr, rTot, mCc, sum_cons]; rw [z2]; omega)⟩ }   }   }
private theorem sM2Merge (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (s : StoresR C) (hinv : IM2 C hM st s) (bA lA pA bB
 lB pB outB outP : ℕ) (h0 h1 : Bool) (hphase : st.phase = .merge bA lA pA bB lB pB outB outP h0 h1) : M2OK C hM st s
 := by {
 have z1 : IM2 C hM st s := hinv; unfold M2OK; rcases hinv with ⟨hNF, hph⟩; rw [hphase] at hph; rcases hph with ⟨hlA,
 hlB, hpA, hpB, z20, hAout, hBout, houtNF, z11, hs0, hs1, z10, hout, z8, hsomeA, hsomeB, z6, hpwA, hpwB, hpwO, hdom,
 z15⟩; sO [sM2Step, hphase]; by_cases hb1 : (!h0 && pA < lA) = true; {
 sO [hb1, ↓reduceIte]; sO [and_eq_true, Bool.not_eq_true', dEqTT] at hb1; rcases hb1 with ⟨rfl, hltA⟩;
 sA [↓reduceIte] using sM2In C hM st bA lA pA bB lB pB outB outP false h1 true s hphase z1 rfl hltA }; {
 have hb1' : h0 = false → lA ≤ pA := fun hh0 => (by {
 by_contra hlt; exact hb1 (by sO [hh0, Bool.not_false, Bool.true_and, dEqTT]; omega) }); sO [hb1, fEqT, ↓reduceIte];
 by_cases hb2 : (!h1 && pB < lB) = true; {
 sO [hb2, ↓reduceIte]; sO [and_eq_true, Bool.not_eq_true', dEqTT] at hb2; rcases hb2 with ⟨rfl, hltB⟩;
 sA [fEqT, ↓reduceIte] using sM2In C hM st bA lA pA bB lB pB outB outP h0 false false s hphase z1 rfl hltB }; {
 have hb2' : h1 = false → lB ≤ pB := fun hh1 => (by {
 by_contra hlt; exact hb2 (by sO [hh1, Bool.not_false, Bool.true_and, dEqTT]; omega) }); sO [hb2, fEqT, ↓reduceIte];
 by_cases hboth : (h0 && h1) = true; {
 sO [hboth, ↓reduceIte]; sO [and_eq_true] at hboth; rcases hboth with ⟨rfl, rfl⟩; obtain ⟨v0, hv0⟩ := hs0 rfl;
 obtain ⟨v1, hv1⟩ := hs1 rfl; have hcmp : (cC(C) s.ram).2 ⟨0, om⟩ ⟨1, om⟩ = decide (v0 ≤ v1) :=
                               (by sO [comparisons, hv0, hv1]); by_cases hle : (cC(C) s.ram).2 ⟨0, om⟩ ⟨1, om⟩ = true; {
 sO [hle, ↓reduceIte]; rw [hcmp, dEqTT] at hle;
 sA [↓reduceIte, cOut1] using sM2Out C hM st bA lA pA bB lB pB outB outP true true true s hphase z1 rfl fun b hb => by
  have z22 : (v1 :: dV(C) s.disk (bB + pB) (lB - pB)).Pairwise (· ≤ ·) :=
   by sA [m2V, ↓reduceIte, hv1, gDs, singleton_append] using hpwB
  rcases mem_cons.mp (by sA [m2V, ↓reduceIte, hv1, gDs, singleton_append] using hb) with rfl | hb_tl <;>
   sO [↓reduceIte, hv0, gDs]
  exact hle; exact le_trans hle ((pairwise_cons.mp z22).1 b hb_tl) }; {
 sO [hle, fEqT, ↓reduceIte]; have z14 : v1 ≤ v0 := le_of_not_ge (by sA [hcmp, dEqTT] using hle)
 sA [fEqT, ↓reduceIte, cOut1] using sM2Out C hM st bA lA pA bB lB pB outB outP true true false s hphase z1 rfl fun a ha
   => by
  have z17 : (v0 :: dV(C) s.disk (bA + pA) (lA - pA)).Pairwise (· ≤ ·) :=
   by sA [m2V, ↓reduceIte, hv0, gDs, singleton_append] using hpwA
  rcases mem_cons.mp (by sA [m2V, fEqT, ↓reduceIte, hv0, gDs, singleton_append] using ha) with rfl | ha_tl <;>
   sO [fEqT, ↓reduceIte, hv1, gDs]
  exact z14; exact le_trans z14 ((pairwise_cons.mp z17).1 a ha_tl) } }; {
 sO [hboth, fEqT, ↓reduceIte]; cases hh0 : h0; {
 sO [fEqT, ↓reduceIte]; have hpAf := le_antisymm hpA (hb1' hh0); cases hh1 : h1; {
 sO [fEqT, ↓reduceIte]; have hpBf := le_antisymm hpB (hb2' hh1);
 have houtP_eq : outP = lA + lB := by { rw [hh0, hh1] at z11; sO [fEqT, ↓reduceIte] at z11; omega };
 have z0 : rVa(C) s.disk st.nF (st.oR ++ [(outB, outP)]) := fun r hr => (mem_append.mp hr).elim (fun h => rValMono C
  dR(C) om (fun _ _ => rfl) hout r h) (fun h => (by sO [List.mem_singleton] at h; subst h; exact ⟨om, om, z6, hpwO⟩));
 have z15' : (rC(C) s.disk ((st.oR ++ [(outB, outP)]) ++ st.pd)).Perm (finR C) := (by {
 have hsw := rCatSwap3 dR(C) s.disk st.oR [(outB, outP)] st.pd; sO [rCat, flatMap_singleton] at hsw;
 rw [hh0, hh1, show m2(C) s bA lA pA false ⟨0, om⟩ = [] by { sO [m2V, fEqT, ↓reduceIte, nAp]; rw [hpAf, sSf, dVL0] },
   show m2(C) s bB lB pB false ⟨1, om⟩ = [] by { sO [m2V, fEqT, ↓reduceIte, nAp]; rw [hpBf, sSf, dVL0] }]
   at z15; exact hsw.trans (by sA [rCat, aNl, lAA] using z15) }); refine ⟨⟨hNF, rValMono C dR(C) (by dO0; omega) (fun _
 _ => rfl) z10, (by sA [prDisk] using z0), fun r hr => (mem_append.mp hr).elim (z8 r) (fun h =>
 (by sO [List.mem_singleton] at h; subst h; exact z20)), Or.inr (by sO [lLA, length_singleton]; omega),
 (by sO [lLA, length_singleton]; omega), rTotPerm dR(C) s.disk _ z15', (by sA [prDisk] using z15')⟩,
 (by sO [mM2, hphase, m2PR, lLA, length_singleton]; omega),
 (by sO [pM2, hphase, m2PR, cRearr, lLA, length_singleton]; omega)⟩ }; {
 rw [hh0, hh1] at hphase; sO [↓reduceIte]; sA [Nat.not_lt_of_ge hpAf.ge, cOut1, fEqT, ↓reduceIte] using sM2Out C hM st
  bA lA pA bB lB pB outB outP false true false s hphase z1 rfl fun a ha => (by {
 sO [m2V, fEqT, ↓reduceIte, nAp] at ha; rw [hpAf, sSf, dVL0] at ha; exact (nMN ha).elim }) } }; {
 have hh1f : h1 = false :=
  by { cases hh1' : h1; rfl; sO [hh0, hh1', Bool.and_self] at hboth; exact absurd trivial hboth };
 rw [hh0, hh1f] at hphase; rw [hh1f]; sO [↓reduceIte]; have hpBf := le_antisymm hpB (hb2' hh1f);
 sA [Nat.not_lt_of_ge hpBf.ge, cOut1, fEqT, ↓reduceIte] using sM2Out C hM st bA lA pA bB lB pB outB outP true false true
  s hphase z1 rfl fun b hb => (by {
 sO [m2V, fEqT, ↓reduceIte, nAp] at hb; rw [hpBf, sSf, dVL0] at hb; exact (nMN hb).elim }) } } } } }
private theorem sM2Spec (C : Config) (hM : 2 ≤ cM(C)) (st : M2St) (s : StoresR C) (hinv : IM2 C hM st s) : M2OK C hM st
 s := by {
 rcases hinv with ⟨hNF, hph⟩; cases hphase : st.phase with
  | done => {
 unfold M2OK; rw [hphase] at hph; rcases hph with ⟨hram, z19, hpw, z15⟩; sO [sM2Step, hphase]; refine ⟨hram, fun i =>
 ?_⟩; obtain ⟨v, hv⟩ := isEx (z19 i.val i.isLt); have he := cA (fun L => L[i.val]?) (eqFinRPw hpw z15); sA [dVL,
 List.getElem?_map, List.getElem?_eq_getElem, length_finRange, i.isLt, getElem_finRange, Fin.cast_mk, Fin.eta, map_some,
 nZAdd, hv, gDs] using he }
  | clearRam => {
 unfold M2OK; rw [hphase] at hph; rcases hph with ⟨z19, hpw, z15⟩; sO [sM2Step, hphase]; exact ⟨⟨hNF, fun _ => rfl, z19,
 hpw, z15⟩, (by sO [mM2, hphase]; omega), (by sO [pM2, hphase, cRearr]; omega)⟩ }
  | copy srcBase pos loaded => {
 unfold M2OK; rw [hphase] at hph; rcases hph with ⟨z18, z7, z13, hld, z19, hpw, z15, z5⟩; sO [sM2Step, hphase];
 by_cases hlt : pos < cN(C) <;> sO [hlt, ↓reduceIte]; {
     cases loaded with
         | false => {
 have hact := piMk1Wf (C := C) (srcBase + pos) 0 om s; sO [Bool.not_false, ↓reduceIte]; exact ⟨⟨hNF, z18, z7, z13, fun _
 => ⟨hlt, (by rw [hact.1, hact.2.1])⟩, fun i hi => (by rw [hact.1]; exact z19 i hi), (by rw [hact.1]; exact hpw),
 (by rw [hact.1]; exact z15), fun i hi => (by rw [hact.1]; exact z5 i hi)⟩,
 (by sO [mM2, hphase, fEqT, ↓reduceIte]; omega), (by sO [pM2, hphase, fEqT, ↓reduceIte, cIn1]; omega)⟩ }
         | true => {
 obtain ⟨_, z9⟩ := hld rfl; have hact := poMk1Wt (C := C) pos 0 om s; have z16 : ∀ i < cN(C), ((aO (mk1W C pos 0 om)
 true).perform s).disk (srcBase + i) = s.disk (srcBase + i) := fun i hi => hact.2.1 (srcBase + i) om;
 sO [Bool.not_true]; refine ⟨⟨hNF, z18, z7, om, fun h => bNC h, fun i hi => (by rw [z16 i hi]; exact z19 i hi),
 (by rw [dVLEq dR(C) z16]; exact hpw), (by rw [dVLEq dR(C) z16]; exact z15), fun i hi => ?_⟩,
 (by sO [mM2, hphase, fEqT, ↓reduceIte]; omega), (by sO [pM2, hphase, fEqT, ↓reduceIte, cOut1]; omega)⟩;
 by_cases hip : i = pos; { rw [hip, hact.1, z16 pos hlt, z9] }; { rw [hact.2.1 i hip, z16 i om]; exact z5 i om } }    };
 {
 have z4 : pos = cN(C) := om; have z3 : dV(C) s.disk 0 cN(C) = dV(C) s.disk srcBase cN(C) := map_congr_left fun i _ =>
                               (by sA [nZAdd] using cA (fun o => o.getD dR(C)) (z5 i.val om)); refine ⟨⟨hNF, fun i hi =>
 (by sO [prDisk]; rw [z5 i om]; exact z19 i hi), (by sA [prDisk, z3] using hpw), (by sA [prDisk, z3] using z15)⟩, ?_,
 (by sO [pM2, hphase, cRearr, z4, sSf, Nat.mul_zero]; omega)⟩;
 cases loaded <;> sO [mM2, hphase, z4, sSf, Nat.mul_zero, nAdd0, fEqT, ↓reduceIte] <;>
   omega   } }
  | dispatch => exact sM2Disp C hM st s ⟨hNF, hph⟩ hphase
  | merge bA lA pA bB lB pB outB outP h0 h1 =>
    exact sM2Merge C hM st s ⟨hNF, hph⟩ bA lA pA bB lB pB outB outP h0 h1 hphase   }
private theorem sM2Sorts (C : Config) (hM : 2 ≤ cM(C)) : ∃ p cost, SortsAtCost C cC(C) p cost ∧ ∀ π : PermR C, cost π ≤
 clog 2 cN(C) * (2 * cN(C)) + 8 * cN(C) := by {
 let p := polM (sM2Init cN(C)) (sM2Step C hM); have z4 : ∀ π : PermR C, ∃ fuel k t, execute cC(C) p fuel [] (file C π) =
  some (k, t) ∧ ((∀ j, t.ram j = none) ∧ ∀ i : FR C, t.disk i.val = some i) ∧ k ≤ pM2 cN(C) (sM2Init cN(C)) := fun π =>
  exPolM cC(C) (sM2Init cN(C)) (sM2Step C hM) (IM2 C hM) (fun t => (∀ j, t.ram j = none) ∧ ∀ i : FR C, t.disk i.val =
 some i) (mM2 cN(C)) (pM2 cN(C)) (invM2_init C hM π) (fun st s hinv hnone => by {
 have hs := sM2Spec C hM st s hinv; unfold M2OK at hs; rwa [hnone] at hs }) (fun st s a st' hinv hsome => by {
 have hs := sM2Spec C hM st s hinv; unfold M2OK at hs; rwa [hsome] at hs }); refine ⟨p, fun π => cCho (cSpe (z4 π)), fun
 π => ?_, fun π => ?_⟩;
 { have hsp := cSpe (cSpe (cSpe (z4 π))); exact ⟨cCho (z4 π), cCho (cSpe (cSpe (z4 π))), hsp.1, hsp.2.1⟩ }; {
 have hsp := cSpe (cSpe (cSpe (z4 π))); have hN : 2 ≤ cN(C) := (lt_of_le_of_lt hM C.memory_lt).le; have z3 : pM2 cN(C)
  (sM2Init cN(C)) ≤ clog 2 cN(C) * (2 * cN(C)) + 8 * cN(C) := (by {
 sO [pM2, sM2Init, m2PR, runsTotalLen_initSingletonRuns, length_nil, nZAdd];
 have z0 : (iSR cN(C)).length = cN(C) := (by simp [iSR]); rw [z0]; have z2 := pBudLe 2 1 cN(C) (le_refl 2) ((cN(C) + 1)
 / 2) om; sO [Nat.div_one] at z2; have z1 : clog 2 ((cN(C) + 1) / 2) ≤ clog 2 cN(C) := Nat.clog_mono_right 2 om;
 have hmul : clog 2 ((cN(C) + 1) / 2) * (2 * cN(C)) ≤ clog 2 cN(C) * (2 * cN(C)) := nMMR (2 * cN(C)) z1; omega });
 exact hsp.2.2.trans z3 } }
/-! ### General `(M / B)`-Way External Merge Sort for `C.memory ≥ 3` -/
/-- Buffer size `b` per merge stream when `3 ≤ C.memory`: `M / 3` if `M < 3B`, else `B`. -/
def m3Blk (C : Config) : ℕ := if cM(C) < 3 * cB(C) then cM(C) / 3 else cB(C)
/-- Merge fan-in `k` when `3 ≤ C.memory`: `2` if `M < 3B`, else `M / B - 1`. -/
def m3Fan (C : Config) : ℕ := if cM(C) < 3 * cB(C) then 2 else cM(C) / cB(C) - 1
private theorem b3Pos (C : Config) (hM : 3 ≤ cM(C)) : 1 ≤ m3Blk C := by
 unfold m3Blk; sIf <;> [exact Nat.div_pos hM om; exact bP(C)]
private theorem b3LeB (C : Config) : m3Blk C ≤ cB(C) := by
 unfold m3Blk; sIf <;> [exact (Nat.div_le_iff_le_mul om).mpr om; exact le_rfl]
private theorem k3Ge2 (C : Config) : 2 ≤ m3Fan C := by {
 unfold m3Fan; sIf; { omega }; { have h3 : 3 ≤ cM(C) / cB(C) := (le_div_iff_mul_le bP(C)).mpr om; omega } }
private theorem k3b3LeM (C : Config) : (m3Fan C + 1) * m3Blk C ≤ cM(C) := by {
 unfold m3Fan m3Blk; sIf; { simpa using Nat.mul_div_le cM(C) 3 }; {
 have h1 : 1 ≤ cM(C) / cB(C) := Nat.div_pos C.block_le bP(C); rw [show cM(C) / cB(C) - 1 + 1 =
 cM(C) / cB(C) by omega]; exact div_mul_le_self cM(C) cB(C) } }
private theorem bLe5b3 (C : Config) (hM : 3 ≤ cM(C)) : cB(C) ≤ 5 * m3Blk C := by
 unfold m3Blk; sIf; { exact C.block_le.trans (om : cM(C) ≤ 5 * (cM(C) / 3)) }; { have := (bPos C); omega }
local macro "B3 " c:ident : term => `(m3Blk $c) local macro "K3 " c:ident : term => `(m3Fan $c)
private theorem k3b3AddLeM (C : Config) : K3 C * B3 C + B3 C ≤ cM(C) :=
  (Nat.add_one_mul (K3 C) (B3 C)).symm.le.trans (k3b3LeM C)
private structure M3C where
  slot : ℕ -- Assigned RAM buffer index (`< k`).
  base : ℕ -- Disk base of this sorted run.
  len : ℕ -- Total length of this sorted run.
  dPos : ℕ -- Number of elements already fetched from disk (`≤ len`).
  rPos : ℕ -- Next unread RAM offset inside buffer `slot` (`≤ rLen`).
  rLen : ℕ -- Number of valid buffered elements in RAM buffer `slot` (`≤ b`).
  deriving DecidableEq, Repr
private inductive M3Ph where
  | buildInit (pos len rd wr : ℕ) (sorted : Bool) -- Load, sort, flush `len` items.
  | dispatch -- Dispatch up to `k` pd runs or advance to next merge pass / copy.
  | merge (cS : List M3C) (outB outP oL bT : ℕ) -- Active `k`-way merge.
  | copy (srcBase pos bufLen : ℕ) -- Block-copy final sorted run back to `[0, N)`.
  | clearRam -- Clear RAM before halting.
  | done -- Halted.
  deriving DecidableEq, Repr
private structure M3St where
  phase : M3Ph -- Active execution phase.
  pd : List (ℕ × ℕ) -- Pending sorted runs `(base, len)` in current merge pass.
  oR : List (ℕ × ℕ) -- Completed sorted runs `(base, len)` in current merge pass.
  nF : ℕ -- Next unused disk address (`≥ N`).
  deriving DecidableEq, Repr
private def sM3Init (C : Config) : M3St := ⟨.buildInit 0 cM(C) 0 0 false, [], [], cN(C)⟩
private def fEM3 (idx : ℕ) : List M3C → Option (ℕ × M3C)
| [] => none | c :: cs => if c.rPos == c.rLen && c.dPos < c.len then some (idx, c) else fEM3 (idx + 1) cs
private def pMM3 (M b : ℕ) (cmp : Fin M → Fin M → Bool) (idx : ℕ) : List M3C → Option (ℕ × Fin M)
  | [] => none
  | c :: cs =>
      let rest := pMM3 M b cmp (idx + 1) cs; if h : c.rPos < c.rLen ∧ c.slot * b + c.rPos < M then
        let s0 : Fin M := ⟨c.slot * b + c.rPos, h.2⟩
        match rest with | none => some (idx, s0) | some (j, s1) => if cmp s0 s1 then some (idx, s0) else some (j, s1)
      else rest
private def mkM3C (idx : ℕ) : List (ℕ × ℕ) → List M3C
| [] => [] | (b, l) :: rs => ⟨idx, b, l, 0, 0, 0⟩ :: mkM3C (idx + 1) rs
private def sM3Step (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (obs : (FM C → Bool) × (FM C → FM C →
 Bool)) : Option (Action C × M3St) := let b := B3 C; let k := K3 C; have hb_pos : 1 ≤ b := b3Pos C hM
 have hb_le : b ≤ cB(C) := b3LeB C; have hk_ge : 2 ≤ k := k3Ge2 C; have hmem : (k + 1) * b ≤ cM(C) := k3b3LeM C
 match st.phase with
 | .done => none | .clearRam => some (.rearrange (fun _ => none), { st with phase := .done })
 | .copy srcB pos bufLen => if pos < cN(C) then if bufLen == 0 then let cnt := min cB(C) (cN(C) - pos)
  have hcnt_le : cnt ≤ cB(C) := min_le_left _ _; have hram : 0 + cnt ≤ cM(C) :=
   (by have := hcnt_le.trans C.block_le; omega)
  some (.input (mkW C (srcB + pos) cnt 0 hcnt_le hram) false, { st with phase := .copy srcB pos cnt })
  else if hbuf : bufLen ≤ cB(C) then have hram : 0 + bufLen ≤ cM(C) := (by have := hbuf.trans C.block_le; omega)
   some (.output (mkW C pos bufLen 0 hbuf hram) true, { st with phase := .copy srcB (pos + bufLen) 0 })
  else some (.rearrange (fun _ => none), { st with phase := .clearRam })
  else some (.rearrange (fun _ => none), { st with phase := .clearRam })
 | .buildInit pos len rd wr sorted => if !sorted then if hrd : rd < len ∧ len ≤ cM(C) then
  let cnt := min cB(C) (len - rd); have hcnt_le : cnt ≤ cB(C) := min_le_left _ _;
  some (.input (mkW C (pos + rd) cnt rd hcnt_le om) false, { st with phase := .buildInit pos len (rd + cnt) wr false })
  else some (.rearrange (sPfx cM(C) obs.2 len), { st with phase := .buildInit pos len rd wr true })
  else if hwr : wr < len ∧ len ≤ cM(C) then let cnt := min cB(C) (len - wr);
   have hcnt_le : cnt ≤ cB(C) := min_le_left _ _;
  some (.output (mkW C (st.nF + wr) cnt wr hcnt_le om) true, { st with phase := .buildInit pos len rd (wr + cnt) true })
  else let nextRuns := st.oR ++ [(st.nF, len)]; let nextPos := pos + len; let nf' := st.nF + len
  if nextPos < cN(C) then some (.rearrange (fun _ => none), ⟨.buildInit nextPos (min cM(C) (cN(C) - nextPos)) 0 0 false,
   [], nextRuns, nf'⟩) else some (.rearrange (fun _ => none), ⟨.dispatch, nextRuns, [], nf'⟩)
 | .dispatch => match st.pd with
  | _ :: _ :: _ => let batch := st.pd.take k; let tot := rTot batch
   some (.rearrange (fun _ => none), ⟨.merge (mkM3C 0 batch) st.nF 0 0 tot, st.pd.drop k, st.oR, st.nF + tot⟩)
  | last => match st.oR ++ last with
   | [] => some (.rearrange (fun _ => none), { st with phase := .clearRam })
   | [(b0, _)] => some (.rearrange (fun _ => none), ⟨.copy b0 0 0, [], [], st.nF⟩)
   | nextPass => some (.rearrange (fun _ => none), ⟨.dispatch, nextPass, [], st.nF⟩)
 | .merge cS outB outP oL bT => match fEM3 0 cS with
  | some (idx, c) => if hfit : c.slot < k ∧ c.dPos < c.len then let cnt := min b (c.len - c.dPos)
   have hcnt_leB : cnt ≤ cB(C) := (min_le_left _ _).trans hb_le; have hram : c.slot * b + cnt ≤ cM(C) := (by
    have h1 : c.slot + 1 ≤ k := hfit.1; have h2 := nMMR b h1; rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 := min_le_left b (c.len - c.dPos); have h4 : (k + 1) * b = k * b + b := (by ring); omega)
   let c' : M3C := { c with dPos := c.dPos + cnt, rPos := 0, rLen := cnt }
   some (.input (mkW C (c.base + c.dPos) cnt (c.slot * b) hcnt_leB hram) false,
    { st with phase := .merge (cS.set idx c') outB outP oL bT })
   else some (.rearrange (fun _ => none), { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
  | none => if hfull : oL = b then have hram : k * b + b ≤ cM(C) := k3b3AddLeM C
   some (.output (mkW C (outB + outP) b (k * b) hb_le hram) true, { st with phase := .merge cS outB (outP + b) 0 bT })
   else match pMM3 cM(C) b obs.2 0 cS with
    | some (idx, srcSlot) => if hfit : oL < b ∧ idx < cS.length then
     have hdst : k * b + oL < cM(C) := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hfit.1 _) (k3b3AddLeM C)
     let dstSlot : FM C := ⟨k * b + oL, hdst⟩
     let f : FM C → Option (FM C) := fun j => if j = dstSlot then some srcSlot else if j = srcSlot then none else some j
     some (.rearrange f,
      { st with phase := .merge (cS.set idx { cS[idx] with rPos := cS[idx].rPos + 1 }) outB outP (oL + 1) bT })
     else some (.rearrange (fun _ => none), { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
    | none => if hrem : 0 < oL ∧ oL ≤ b then
     have hram : k * b + oL ≤ cM(C) := (Nat.add_le_add_left hrem.2 _).trans (k3b3AddLeM C)
     some (.output (mkW C (outB + outP) oL (k * b) (hrem.2.trans hb_le) hram) true,
      { st with phase := .merge cS outB (outP + oL) 0 bT })
     else some (.rearrange (fun _ => none), { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
private theorem pBudMono (k b N : ℕ) (hk : 2 ≤ k) : ∀ R₂ R₁ : ℕ, R₁ ≤ R₂ → pBud k b N R₁ ≤ pBud k b N R₂ := by {
 intro R₂; induction R₂ using strong_induction_on with
 | _ R₂ ih => { intro R₁ h12; by_cases hR1 : R₁ ≤ 1; { rw [pBud]; simp [hR1] }; {
 have hR2 : ¬ R₂ ≤ 1 := om; have z0 : ¬ k ≤ 1 := om; conv_lhs => { rw [pBud] }; simp [hR1, z0];
 conv_rhs => { rw [pBud] }; simp [hR2, z0]; have hlt : (R₂ + k - 1) / k < R₂ := (by {
 have := nMMR R₂ hk; have := nMML k (om : 2 ≤ R₂); exact div_lt_of_lt_mul om }); have := ih ((R₂ + k - 1) / k) hlt ((R₁
 + k - 1) / k) (div_le_div_right om); omega } }   }
private def cV (C : Config) (dflt : FR C) (s : StoresR C) (b : ℕ) (c : M3C) : List (FR C) := rVL dflt s.ram (c.slot
  * b + c.rPos) (c.rLen - c.rPos) ++ dVL dflt s.disk (c.base + c.dPos) (c.len - c.dPos)
private def cCat (C : Config) (dflt : FR C) (s : StoresR C) (b : ℕ) (cs : List M3C) : List (FR C) := cs.flatMap (cV
  C dflt s b)
local macro "cV(" c:ident ")" : term => `(cV ($c) (dR $c))
private theorem cVLen (C : Config) (dflt : FR C) (s : StoresR C) (b : ℕ) (c : M3C) : (cV C dflt s b c).length =
  (c.rLen - c.rPos) + (c.len - c.dPos) := by sO [cV, rVL, dVL, lLA, List.length_map, length_finRange]
private theorem cCatLen (C : Config) (z0 : FR C) (s : StoresR C) (b : ℕ) (cs : List M3C) : (cCat C z0 s b cs).length =
 (cs.map fun c => c.rLen - c.rPos + (c.len - c.dPos)).sum := by induction cs with
 | nil => sO [cCat, List.flatMap_nil, length_nil, mNl, List.sum_nil]
 | cons c cs ih => sO [cCat, flatMap_cons, lLA, mCc, sum_cons, cVLen]; exact cA _ ih
private theorem mkM3CSpec (C : Config) (z5 : FR C) (s : StoresR C) (b : ℕ) : ∀ (idx : ℕ) (rs : List (ℕ × ℕ)), (mkM3C idx
 rs).length = rs.length ∧ (mkM3C idx rs).map M3C.slot = List.range' idx rs.length ∧ (∀ c ∈ mkM3C idx rs, idx ≤ c.slot ∧
 c.slot < idx + rs.length ∧ c.dPos = 0 ∧ c.rPos = 0 ∧ c.rLen = 0) ∧ (∀ c ∈ mkM3C idx rs, ∃ r ∈ rs, c.base = r.1 ∧ c.len
 = r.2) ∧ cCat C z5 s b (mkM3C idx rs) = rCat z5 s.disk rs := by {
 intro idx rs; induction rs generalizing idx with
 | nil => {
 sO [mkM3C, cCat, rCat, length_nil, mNl, List.range'_zero, List.flatMap_nil]; exact ⟨trivial, trivial, fun _ h => (nMN
 h).elim, fun _ h => (nMN h).elim, trivial⟩ }
 | cons r rs ih => {
 rcases r with ⟨rb, rl⟩; obtain ⟨z1, z2, z4, z3, z0⟩ := ih (idx + 1); refine ⟨(by sO [mkM3C, lLC, z1]),
 (by sO [mkM3C, mCc, lLC, List.range'_succ, z2]), fun c hc => ?_, fun c hc => ?_, ?_⟩; {
 rcases mem_cons.mp hc with rfl | hc; { exact ⟨le_rfl, by sO [lLC]; omega, rfl, rfl, rfl⟩ };
 { obtain ⟨h1, h2, h3⟩ := z4 c hc; exact ⟨om, by sO [lLC]; omega, h3⟩ } }; {
 rcases mem_cons.mp hc with rfl | hc; { exact ⟨(rb, rl), mCS, rfl, rfl⟩ };
 { obtain ⟨r', hr', hb, hl⟩ := z3 c hc; exact ⟨r', mCM _ hr', hb, hl⟩ } };
 { sO [cCat, mkM3C, flatMap_cons, rCat, cV, rVL0, nAp, nAdd0, nSub0]; exact cA (dVL z5 s.disk rb rl ++ ·) z0 } }   }
private theorem fEM3Some : ∀ (cs : List M3C) (idx j : ℕ) (c : M3C), fEM3 idx cs = some (j, c) → idx ≤ j ∧ j - idx <
 cs.length ∧ cs[j - idx]? = some c ∧ c.rPos = c.rLen ∧ c.dPos < c.len := by {
 intro cs; induction cs with
 | nil => intro _ _ _ h; sO [fEM3, reduceCtorEq] at h
 | cons x xs ih => {
 intro idx j c h; sO [fEM3] at h; by_cases hx : (x.rPos == x.rLen && decide (x.dPos < x.len)) = true; {
 sO [hx, ↓reduceIte, oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h; sO [and_eq_true, beq_iff_eq, dEqTT] at hx;
 exact ⟨le_rfl, (by sO [lLC, sSf]; omega), (by sO [sSf, List.getElem?_cons_zero]), hx.1, hx.2⟩ }; {
 sO [eq_false hx, ↓reduceIte] at h; obtain ⟨h1, h2, h3, h4, h5⟩ := ih (idx + 1) j c h; refine ⟨om, (by sO [lLC]; omega),
 ?_, h4, h5⟩; rw [show j - idx = (j - (idx + 1)) + 1 by omega, List.getElem?_cons_succ]; exact h3 } } }
private theorem fEM3None : ∀ (cs : List M3C) (idx : ℕ), fEM3 idx cs = none → ∀ c ∈ cs, c.rPos ≠ c.rLen ∨ c.len ≤ c.dPos
| [], _, _, _, hc => (nMN hc).elim
| x :: xs, idx, h, c, hc => by {
 sO [fEM3] at h; by_cases hx : (x.rPos == x.rLen && decide (x.dPos < x.len)) = true;
 { sO [hx, ↓reduceIte, reduceCtorEq] at h }; {
 sO [eq_false hx, ↓reduceIte] at h; sO [and_eq_true, beq_iff_eq, dEqTT, not_and, not_lt] at hx; rcases mem_cons.mp hc
  with rfl | hc <;> [exact by_cases (fun he : c.rPos = c.rLen => Or.inr (hx he)) Or.inl;
   exact fEM3None xs (idx + 1) h c hc]  } }
private theorem pMM3None (M b : ℕ) (cmp : Fin M → Fin M → Bool) : ∀ (cs : List M3C) (idx : ℕ), pMM3 M b cmp idx cs =
 none → ∀ c ∈ cs, ¬ (c.rPos < c.rLen ∧ c.slot * b + c.rPos < M) := by
 intro cs; induction cs with
 | nil => intro _ _ c hc; exact (nMN hc).elim
 | cons x xs ih =>
   intro idx h c hc; sO [pMM3] at h; by_cases hx : x.rPos < x.rLen ∧ x.slot * b + x.rPos < M
   {
    sO [hx] at h; cases hrest : pMM3 M b cmp (idx + 1) xs with
     | none => rw [hrest] at h; cases h | some p => rw [hrest] at h; dsimp only at h; sIf at h };
   { sO [hx, ↓reduceDIte] at h; rcases mem_cons.mp hc with rfl | hc <;> [exact hx; exact ih (idx + 1) h c hc] }
private theorem pMM3Some {C : Config} (s : StoresR C) (b : ℕ) : ∀ (cs : List M3C) (idx j : ℕ) (src : FM C),
    (∀ c ∈ cs, ∀ i, c.rPos ≤ i → i < c.rLen → ∃ hM : c.slot * b + i < cM(C), (s.ram ⟨c.slot * b + i, hM⟩).isSome) →
    pMM3 cM(C) b (cC(C) s.ram).2 idx cs = some (j, src) → ∃ c, idx ≤ j ∧ j - idx < cs.length ∧
    cs[j - idx]? = some c ∧ c.rPos < c.rLen ∧ c.slot * b + c.rPos = src.val ∧ (s.ram src).isSome ∧
    ∀ c' ∈ cs, (h' : c'.rPos < c'.rLen) → ∀ hM' : c'.slot * b + c'.rPos < cM(C),
    (s.ram src).getD dR(C) ≤ (s.ram ⟨c'.slot * b + c'.rPos, hM'⟩).getD dR(C)
| [], _, _, _, _, h => by sO [pMM3, reduceCtorEq] at h
| x :: xs, idx, j, src, hvalid, h => by {
 sO [pMM3] at h; have hxs_v : ∀ c ∈ xs, ∀ i, c.rPos ≤ i → i < c.rLen → ∃ hM : c.slot * b + i < cM(C), (s.ram ⟨c.slot * b
 + i, hM⟩).isSome := fun c hc => hvalid c (mCM _ hc); by_cases hx : x.rPos < x.rLen ∧ x.slot * b + x.rPos < cM(C); {
 rw [dEqT (eq_true hx)] at h; obtain ⟨hMx, hsomex⟩ := hvalid x mCS x.rPos le_rfl hx.1;
   cases hrest : pMM3 cM(C) b (cC(C) s.ram).2 (idx + 1) xs with
   | none => {
 rw [hrest] at h; sO [oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h; refine ⟨x, le_rfl,
 (by sO [lLC, sSf, Nat.zero_lt_succ]), (by sO [sSf, List.getElem?_cons_zero]), hx.1, rfl, hsomex, fun c' hc' h' hM' =>
 ?_⟩; rcases mem_cons.mp hc' with rfl | hc' <;> [exact le_rfl; exact absurd ⟨h',
  hM'⟩ (pMM3None _ _ _ xs (idx + 1) hrest c' hc')]   }
   | some p => {
 rcases p with ⟨j1, s1⟩; rw [hrest] at h; dsimp only at h;
 obtain ⟨c1, hj1, hlt1, hget1, hpos1, hslot1, hsome1, hmin1⟩ := pMM3Some s b xs (idx + 1) j1 s1 hxs_v hrest; obtain ⟨vx,
 hvx⟩ := isEx hsomex; obtain ⟨v1, hv1⟩ := isEx hsome1;
 have hcmp : (cC(C) s.ram).2 ⟨x.slot * b + x.rPos, hx.2⟩ s1 = decide (vx ≤ v1) := (by sO [comparisons, hvx, hv1]);
 by_cases hle : (cC(C) s.ram).2 ⟨x.slot * b + x.rPos, hx.2⟩ s1 = true; {
 sO [hle, ↓reduceIte, oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h; rw [hcmp, dEqTT] at hle; refine ⟨x, le_rfl,
 (by sO [lLC, sSf, Nat.zero_lt_succ]), (by sO [sSf, List.getElem?_cons_zero]), hx.1, rfl, hsomex, fun c' hc' h' hM' =>
 ?_⟩; rcases mem_cons.mp hc' with rfl | hc'; { exact le_rfl };
 { have h1 := hmin1 c' hc' h' hM'; rw [hvx, gDs]; rw [hv1, gDs] at h1; exact hle.trans h1 } }; {
 sO [eq_false hle, ↓reduceIte, oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h;
 have hlt : v1 ≤ vx := le_of_not_ge (by sA [hcmp, dEqTT] using hle); refine ⟨c1, om, (by sO [lLC]; omega),
 (by rw [show j1 - idx = (j1 - (idx + 1)) + 1 by omega, List.getElem?_cons_succ]; exact hget1), hpos1, hslot1, hsome1,
 fun c' hc' h' hM' => ?_⟩; rcases mem_cons.mp hc' with rfl | hc' <;>
  [exact (by rw [hv1, gDs, hvx, gDs]; exact hlt); exact hmin1 c' hc' h' hM']  } }   }; {
 rw [dEqF (eq_false hx)] at h; obtain ⟨c1, hj1, hlt1, hget1, hpos1, hslot1, hsome1, hmin1⟩ := pMM3Some s b xs (idx + 1)
                                j src hxs_v h; refine ⟨c1, om, (by sO [lLC]; omega),
 (by rw [show j - idx = (j - (idx + 1)) + 1 by omega, List.getElem?_cons_succ]; exact hget1), hpos1, hslot1, hsome1, fun
 c' hc' h' hM' => ?_⟩; rcases mem_cons.mp hc' with rfl | hc' <;> [exact absurd ⟨h',
  hM'⟩ hx; exact hmin1 c' hc' h' hM'] } }
private def CursorOK (C : Config) (b : ℕ) (s : StoresR C) (c : M3C) : Prop := (∀ i, c.rPos ≤ i → i < c.rLen → ∃ hfit :
  c.slot * b + i < cM(C), (s.ram ⟨c.slot * b + i, hfit⟩).isSome) ∧ (∀ i < c.len, (s.disk (c.base + i)).isSome) ∧
  (cV(C) s b c).Pairwise (· ≤ ·)
private def IM3 (C : Config) (_hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) : Prop := let b := B3 C;
 let k := K3 C; cN(C) ≤ st.nF ∧ match st.phase with
 | .done => (∀ j, s.ram j = none) ∧ (∀ i < cN(C), (s.disk i).isSome) ∧ (dV(C) s.disk 0 cN(C)).Pairwise (· ≤ ·) ∧
  (dV(C) s.disk 0 cN(C)).Perm (finR C)
 | .clearRam => (∀ i < cN(C), (s.disk i).isSome) ∧ (dV(C) s.disk 0 cN(C)).Pairwise (· ≤ ·) ∧ (dV(C) s.disk 0
  cN(C)).Perm (finR C)
 | .copy srcB pos bufLen => cN(C) ≤ srcB ∧ srcB + cN(C) ≤ st.nF ∧ pos ≤ cN(C) ∧ bufLen ≤ cB(C) ∧ pos + bufLen ≤
  cN(C) ∧ (∀ j < bufLen, ∃ hfit : j < cM(C), s.ram ⟨j, hfit⟩ = s.disk (srcB + pos + j)) ∧ (∀ i < cN(C), (s.disk (srcB
  + i)).isSome) ∧ (dV(C) s.disk srcB cN(C)).Pairwise (· ≤ ·) ∧ (dV(C) s.disk srcB cN(C)).Perm (finR C) ∧ (∀ i <
  pos, s.disk i = s.disk (srcB + i))
 | .buildInit pos len rd wr sorted => pos < cN(C) ∧ pos + len ≤ cN(C) ∧ 0 < len ∧ len ≤ cM(C) ∧ rd ≤ len ∧ wr ≤ len ∧
  (pos + len < cN(C) → len = cM(C)) ∧ (sorted = true → rd = len) ∧ (sorted = false → wr = 0) ∧ st.pd = [] ∧
  rTot st.oR = pos ∧ rVa(C) s.disk st.nF st.oR ∧ (∀ r ∈ st.oR, cN(C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀ i < cN(C), (s.disk
  i).isSome) ∧ (dV(C) s.disk 0 cN(C)).Perm (finR C) ∧ (rC(C) s.disk st.oR).Perm (dV(C) s.disk 0 pos) ∧
  (sorted = false → (∀ i < rd, ∃ hfit : i < cM(C), (s.ram ⟨i, hfit⟩).isSome) ∧ rV(C) s.ram 0 rd = dV(C) s.disk
  pos rd) ∧ (sorted = true → (∀ i, wr ≤ i → i < len → ∃ hfit : i < cM(C), (s.ram ⟨i, hfit⟩).isSome) ∧ (∀ i < wr,
  (s.disk (st.nF + i)).isSome) ∧ (dV(C) s.disk st.nF wr ++ rV(C) s.ram wr (len - wr)).Pairwise (· ≤ ·) ∧ (dV(C)
  s.disk st.nF wr ++ rV(C) s.ram wr (len - wr)).Perm (dV(C) s.disk pos len))
 | .dispatch => rVa(C) s.disk st.nF st.pd ∧ rVa(C) s.disk st.nF st.oR ∧ (∀ r ∈ st.oR, cN(C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀
  r ∈ st.pd, cN(C) ≤ r.1 ∧ 1 ≤ r.2) ∧ 1 ≤ (st.pd ++ st.oR).length ∧ rTot (st.oR ++ st.pd) = cN(C) ∧ (rC(C) s.disk
  (st.oR ++ st.pd)).Perm (finR C)
 | .merge cS outB outP oL bT => 0 < bT ∧ cN(C) ≤ outB ∧ outB + bT ≤ st.nF ∧ cS.length ≤ k ∧ oL ≤ b ∧ outP + oL +
  (cS.map fun c => c.rLen - c.rPos + (c.len - c.dPos)).sum = bT ∧ (cS.map M3C.slot).Nodup ∧ (∀ c ∈ cS, c.slot < k ∧
  c.base + c.len ≤ outB ∧ c.dPos ≤ c.len ∧ c.rPos ≤ c.rLen ∧ c.rLen ≤ b) ∧ rVa(C) s.disk outB st.pd ∧
  rVa(C) s.disk outB st.oR ∧ (∀ r ∈ st.pd, cN(C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀ r ∈ st.oR, cN(C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀ c ∈
  cS, CursorOK C b s c) ∧ (∀ i, i < oL → ∃ hfit : k * b + i < cM(C), (s.ram ⟨k * b + i, hfit⟩).isSome) ∧ (∀ i < outP,
  (s.disk (outB + i)).isSome) ∧ (dV(C) s.disk outB outP ++ rV(C) s.ram (k * b) oL).Pairwise (· ≤ ·) ∧ (∀ x ∈
  dV(C) s.disk outB outP ++ rV(C) s.ram (k * b) oL, ∀ c ∈ cS, ∀ y ∈ cV(C) s b c, x ≤ y) ∧ ((dV(C) s.disk outB
  outP ++ rV(C) s.ram (k * b) oL ++ cCat C dR(C) s b cS ++ rC(C) s.disk (st.oR ++ st.pd)).Perm (finR C))
private def pM3 (C : Config) (st : M3St) : ℕ := let b := B3 C;
 let k := K3 C; let copyCost := 2 * cDiv cN(C) cB(C); match st.phase with
 | .done | .clearRam => 0
 | .copy _ pos bufLen => if bufLen == 0 then 2 * cDiv (cN(C) - pos) cB(C) else 2 * cDiv (cN(C) - pos - bufLen) cB(C) + 1
 | .buildInit pos len rd wr sorted =>
  let cur := (if sorted then 0 else cDiv (len - rd) cB(C)) + cDiv (len - wr) cB(C); let rem := cN(C) - (pos + len);
  let remRuns := cDiv rem cM(C);
  let totRuns := st.oR.length + 1 + remRuns; cur + 2 * cDiv rem cB(C) + 2 * remRuns + 2 * (cN(C) / b) + 2 * (totRuns +
   1) + pBud k b cN(C) totRuns + copyCost
 | .dispatch => 2 * (rTot st.pd / b) + 2 * st.pd.length + pBud k b cN(C) (st.oR.length + cDiv st.pd.length k) + copyCost
 | .merge cS _ outP _ bT => (cS.map fun c => cDiv (c.len - c.dPos) b).sum + cDiv (bT - outP) b + 2 * (rTot st.pd / b) +
  2 * st.pd.length + pBud k b cN(C) (st.oR.length + 1 + cDiv st.pd.length k) + copyCost
private def mM3 (C : Config) (st : M3St) : ℕ := let N := cN(C); let k := (K3 C)
  let passRuns := match st.phase with
    | .buildInit pos len _ _ _ => st.oR.length + 1 + cDiv (N - (pos + len)) cM(C)
    | .dispatch => st.oR.length + cDiv st.pd.length k | .merge .. => st.oR.length + 1 + cDiv st.pd.length k
    | _ => 0
  match st.phase with
  | .done => 0 | .clearRam => 1
  | .copy _ pos bufLen => 2 + 2 * (N - pos) + (if bufLen == 0 then 1 else 0)
  | .buildInit pos len rd wr sorted => 3 + 2 * N + (10 * N + 20) * (N + 1) + 7 * (N - (pos + len)) + 2 * ((if sorted
   then len + 1 else 2 * len + 2 - rd) - wr)
  | .dispatch => 3 + 2 * N + (10 * N + 20) * passRuns + 5 * rTot st.pd + 4 * st.pd.length + 2 * st.oR.length
  | .merge cS _ outP oL bT =>
      let remCur := (cS.map fun c => 2 * (c.len - c.dPos) + (c.rLen - c.rPos)).sum
      3 + 2 * N + (10 * N + 20) * passRuns + 5 * rTot st.pd + 4 * st.pd.length +
          2 * st.oR.length +
        3 + remCur + (bT - outP) + (bT - outP - oL)
private theorem invM3_init (C : Config) (hM : 3 ≤ cM(C)) (π : PermR C) : IM3 C hM (sM3Init C) (file C π) := by {
 dO [IM3, sM3Init]; have hN := C.memory_lt; refine ⟨le_rfl, om, om, om, le_rfl, nZl _, nZl _, fun _ => rfl, fun h => bNC
 h, fun _ => rfl, rfl, (by sO [rTot, mNl, List.sum_nil]), fun _ h => (nMN h).elim, fun _ h => (nMN h).elim, fun i hi =>
 (by sO [file, hi, ↓reduceDIte, isSome_some]), ?_,
 (by sO [rCat, dVL, List.flatMap_nil, finRange_zero, mNl]; exact List.Perm.refl _), fun _ => ⟨fun _ hi => absurd hi
 (not_lt_zero _), (by sO [rVL0, dVL0])⟩, fun h => bNC h⟩; sA [dR] using dVLFileP C π }
private theorem slotAddLt {s k b i : ℕ} (hs : s < k) (hi : i < b) : s * b + i < k * b := by
 have : (s + 1) * b ≤ k * b := nMMR b (om : s + 1 ≤ k); have : (s + 1) * b = s * b + b := (by ring); omega
private theorem slotDisj {s₁ s₂ b i : ℕ} (hne : s₁ ≠ s₂) (hi : i < b) : s₁ * b + i < s₂ * b ∨ s₂ * b + b ≤ s₁ * b + i
 := by {
 rcases Nat.lt_or_gt_of_ne hne with hlt | hgt; { exact Or.inl (slotAddLt hlt hi) }; {
 right; have : (s₂ + 1) * b ≤ s₁ * b := nMMR b (om : s₂ + 1 ≤ s₁); have : (s₂ + 1) * b = s₂ * b + b := (by ring);
 omega } }
private theorem cVCgr (C : Config) (z2 : FR C) (s₁ s₂ : StoresR C) (b : ℕ) (c : M3C) (z1 : ∀ j : FM C, c.slot * b +
 c.rPos ≤ j.val → j.val < c.slot * b + c.rLen → s₂.ram j = s₁.ram j) (z0 : ∀ i < c.len - c.dPos, s₂.disk (c.base +
 c.dPos + i) = s₁.disk (c.base + c.dPos + i)) : cV C z2 s₂ b c = cV C z2 s₁ b c := by
 sO [cV]; rw [rVLEq z2 fun j hj1 hj2 => z1 j hj1 om, dVLEq z2 z0]
private theorem cOKCgr (C : Config) (b : ℕ) (s₁ s₂ : StoresR C) (c : M3C) (hc : CursorOK C b s₁ c) (z2 : ∀ j : FM C,
 c.slot * b + c.rPos ≤ j.val → j.val < c.slot * b + c.rLen → s₂.ram j = s₁.ram j) (z0 : ∀ i < c.len, s₂.disk (c.base +
 i) = s₁.disk (c.base + i)) : cV(C) s₂ b c = cV(C) s₁ b c ∧ CursorOK C b s₂ c := by {
 have hcv := cVCgr C dR(C) s₁ s₂ b c z2 fun i hi => by { have h1 := z0 (c.dPos + i) om; rwa [← Nat.add_assoc] at h1 };
 refine ⟨hcv, fun i hi1 hi2 => ?_, fun i hi => (by rw [z0 i hi]; exact hc.2.1 i hi), (by rw [hcv]; exact hc.2.2)⟩;
 obtain ⟨z1, hs⟩ := hc.1 i hi1 hi2; exact ⟨z1,
 (by rw [z2 ⟨c.slot * b + i, z1⟩ (by dO0; omega) (by dO0; omega)]; exact hs)⟩ }
private theorem cCatCgr (C : Config) (dflt : FR C) (s₁ s₂ : StoresR C) (b : ℕ) : ∀ cs : List M3C, (∀ c0 ∈ cs, cV C dflt
 s₂ b c0 = cV C dflt s₁ b c0) → cCat C dflt s₂ b cs = cCat C dflt s₁ b cs := by {
 intro cs; induction cs with
 | nil => intro _; rfl
 | cons y ys ih => intro h; sO [cCat, flatMap_cons, h y mCS]; exact cA _ (ih fun c hc => h c (mCM _ hc)) }
private theorem memSetC : ∀ (cs : List M3C) (idx : ℕ) (c c' x : M3C), (cs.map M3C.slot).Nodup → cs[idx]? = some c → x ∈
 cs.set idx c' → x = c' ∨ (x ∈ cs ∧ x.slot ≠ c.slot)
 | [], _, _, _, _, _, h, _ => by sO [List.getElem?_nil, reduceCtorEq] at h
 | y :: ys, 0, c, c', x, hnd, hget, hx => by {
  sO [mCc, nodup_cons, mem_map] at hnd
  sO [List.getElem?_cons_zero, oSIeq] at hget; subst hget; sO [set_cons_zero, mem_cons] at hx
  rcases hx with rfl | hx <;> [exact Or.inl rfl; exact Or.inr ⟨mCM _ hx, fun he => hnd.1 ⟨_, hx, he⟩⟩] }
 | y :: ys, idx + 1, c, c', x, hnd, hget, hx => by {
  sO [mCc, nodup_cons, mem_map] at hnd
  sO [set_cons_succ, mem_cons] at hx; sO [List.getElem?_cons_succ] at hget; rcases hx with rfl | hx
  { exact Or.inr ⟨mCS, fun he => hnd.1 ⟨c, memGetSome ys idx c hget, he.symm⟩⟩ }
  {
   rcases memSetC ys idx c c' x hnd.2 hget hx with rfl | ⟨hm, hn⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨mCM _
   hm, hn⟩] } }
private theorem mapSlotSet : ∀ (cs : List M3C) (idx : ℕ) (c c' : M3C), cs[idx]? = some c → c'.slot = c.slot →
 (cs.set idx c').map M3C.slot = cs.map M3C.slot
 | [], _, _, _, h, _ => by sO [List.getElem?_nil, reduceCtorEq] at h
 | _ :: _, 0, c, c', h, hs => by sO [List.getElem?_cons_zero, oSIeq] at h; subst h; sO [set_cons_zero, mCc, hs]
 | y :: ys, idx + 1, c, c', h, hs => by sO [set_cons_succ, mCc]; exact cA (y.slot :: ·) (mapSlotSet ys idx c c' h hs)
private theorem sumSetAdd {α : Type*} (f : α → ℕ) : ∀ (xs : List α) (idx : ℕ) (a b : α) (d : ℕ), xs[idx]? = some a →
 f b + d = f a → ((xs.set idx b).map f).sum + d = (xs.map f).sum
 | [], _, _, _, _, h, _ => by sO [List.getElem?_nil, reduceCtorEq] at h
 | _ :: _, 0, a, b, d, h, _ => by
  sO [List.getElem?_cons_zero, oSIeq] at h; subst h; sO [set_cons_zero, mCc, sum_cons]; omega
 | y :: ys, idx + 1, a, b, d, h, hd => by
  have ih' := sumSetAdd f ys idx a b d h hd; sO [set_cons_succ, mCc, sum_cons] at ih' ⊢; omega
private theorem cCatSetEq (C : Config) (dflt : FR C) (s₁ s₂ : StoresR C) (b : ℕ) : ∀ (cs : List M3C) (idx : ℕ) (c c' :
 M3C), (cs.map M3C.slot).Nodup → cs[idx]? = some c → c'.slot = c.slot → cV C dflt s₂ b c' = cV C dflt s₁ b c → (∀ c0 ∈
 cs, c0.slot ≠ c.slot → cV C dflt s₂ b c0 = cV C dflt s₁ b c0) → cCat C dflt s₂ b (cs.set idx c') = cCat C dflt s₁ b cs
 | [], _, _, _, _, h, _, _, _ => by sO [List.getElem?_nil, reduceCtorEq] at h
 | y :: ys, 0, c, c', hnd, hget, _, hnew, hoth => by {
  sO [mCc, nodup_cons, mem_map] at hnd
  sO [List.getElem?_cons_zero, oSIeq] at hget; subst hget; sO [set_cons_zero, cCat, flatMap_cons, hnew]; congr 1
  exact cCatCgr C dflt s₁ s₂ b ys fun c0 hc0 => hoth c0 (mCM _ hc0) fun he => hnd.1 ⟨c0, hc0, he⟩ }
 | y :: ys, idx + 1, c, c', hnd, hget, hs, hnew, hoth => by {
  sO [mCc, nodup_cons, mem_map] at hnd
  sO [List.getElem?_cons_succ] at hget; have hy := hoth y mCS fun he => hnd.1 ⟨c, memGetSome ys idx c hget, he.symm⟩
  sO [set_cons_succ, cCat, flatMap_cons, hy]; congr 1
  exact cCatSetEq C dflt s₁ s₂ b ys idx c c' hnd.2 hget hs hnew fun c0 hc0 => hoth c0 (mCM _ hc0) }
private theorem cCatSetPerm (C : Config) (dflt : FR C) (s₁ s₂ : StoresR C) (b : ℕ) (x : FR C) : ∀ (cs : List M3C) (idx :
 ℕ) (c c' : M3C), (cs.map M3C.slot).Nodup → cs[idx]? = some c → c'.slot = c.slot → cV C dflt s₁ b c = x :: cV C dflt s₂
 b c' → (∀ c0 ∈ cs, c0.slot ≠ c.slot → cV C dflt s₂ b c0 = cV C dflt s₁ b c0) → (cCat C dflt s₁ b cs).Perm (x :: cCat C
 dflt s₂ b (cs.set idx c'))
 | [], _, _, _, _, h, _, _, _ => by sO [List.getElem?_nil, reduceCtorEq] at h
 | y :: ys, 0, c, c', hnd, hget, _, hhead, hoth => by {
  sO [mCc, nodup_cons, mem_map] at hnd
  have hxc : y = c := oInj (by sA [List.getElem?_cons_zero] using hget); subst y; rw [set_cons_zero]
  have hys := cCatCgr C dflt s₁ s₂ b ys fun c0 hc0 => hoth c0 (mCM _ hc0) fun he => hnd.1 ⟨c0, hc0, he⟩
  sO [cCat, flatMap_cons] at hys ⊢; rw [hhead, List.cons_append, hys] }
 | y :: ys, idx + 1, c, c', hnd, hget, hs, hhead, hoth => by {
  sO [mCc, nodup_cons, mem_map] at hnd
  sO [List.getElem?_cons_succ] at hget; have hy := hoth y mCS fun he => hnd.1 ⟨c, memGetSome ys idx c hget, he.symm⟩
  have ih' := cCatSetPerm C dflt s₁ s₂ b x ys idx c c' hnd.2 hget hs hhead fun c0 hc0 => hoth c0 (mCM _ hc0)
  sO [set_cons_succ, cCat, flatMap_cons] at ih' ⊢; rw [hy]; exact (ih'.append_left _).trans perm_middle }
private theorem cDivLt {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) : cDiv n k < n := by
 unfold cDiv; have := nMMR n hk; have := nMML k hn; exact div_lt_of_lt_mul om
private theorem mkM3CCdSum (b : ℕ) : ∀ (idx : ℕ) (rs : List (ℕ × ℕ)), ((mkM3C idx rs).map fun c => cDiv (c.len - c.dPos)
 b).sum = (rs.map fun r => cDiv r.2 b).sum
 | _, [] => rfl | idx, _ :: rs => by sO [mkM3C, mCc, sum_cons, nSub0, mkM3CCdSum b (idx + 1) rs]
private theorem mkM3CRemSum : ∀ (idx : ℕ) (rs : List (ℕ × ℕ)), ((mkM3C idx rs).map fun c => 2 * (c.len - c.dPos) +
 (c.rLen - c.rPos)).sum = 2 * rTot rs
 | _, [] => rfl | idx, _ :: rs => by
  have ih' := mkM3CRemSum (idx + 1) rs; sO [mkM3C, mCc, sum_cons, nSub0, ih', rTot]; omega
private theorem cCatNil (C : Config) (dflt : FR C) (s : StoresR C) (b : ℕ) : ∀ cs : List M3C, (∀ c ∈ cs, c.rPos = c.rLen
 ∧ c.dPos = c.len) → cCat C dflt s b cs = [] := by {
 intro cs; induction cs with
 | nil => intro _; rfl
 | cons c cs ih => {
 intro h; obtain ⟨hr, hd⟩ := h c mCS;
 have h0 : cV C dflt s b c = [] := by { sO [cV, rVL, dVL]; rw [hr, hd, sSf, sSf, finRange_zero, mNl, mNl, aNl] };
 rw [cCat, flatMap_cons, h0, nAp]; exact ih fun x hx => h x (mCM _ hx) } }
private theorem sumRem0 : ∀ (cs : List M3C), (∀ c ∈ cs, c.rPos = c.rLen ∧ c.dPos = c.len) → (cs.map fun c => c.rLen -
 c.rPos + (c.len - c.dPos)).sum = 0 := by {
 intro cs; induction cs with
 | nil => intro _; rfl
 | cons c cs ih => {
 intro h; obtain ⟨hr, hd⟩ := h c mCS; sO [mCc, sum_cons, hr, hd, sSf, nAdd0, nZAdd]; exact ih fun x hx => h x (mCM _
 hx) } }
private theorem sumCd0 {b : ℕ} (hb : 1 ≤ b) : ∀ (cs : List M3C), (∀ c ∈ cs, c.dPos = c.len) → (cs.map fun c => cDiv
 (c.len - c.dPos) b).sum = 0 := by {
 intro cs; induction cs with
 | nil => intro _; rfl
 | cons c cs ih => { intro h; sO [mCc, sum_cons, h c mCS, sSf, cDiv0 hb, nZAdd]; exact ih fun x hx => h x (mCM _ hx) } }
private def M3OK (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) : Prop := match sM3Step C hM st (cC(C)
 s.ram) with
 | none => (∀ j, s.ram j = none) ∧ ∀ i : FR C, s.disk i.val = some i
 | some (a, st') => IM3 C hM st' (a.perform s) ∧ mM3 C st' < mM3 C st ∧ pM3 C st' + a.cost ≤ pM3 C st
private theorem sM3Copy (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) (hinv : IM3 C hM st s) (hph : st.phase
 = .done ∨ st.phase = .clearRam ∨ ∃ srcB pos bufLen, st.phase = .copy srcB pos bufLen) : M3OK C hM st s := by {
 rcases hinv with ⟨hNF, hInv⟩; unfold M3OK; rcases hph with hdone | hclr | ⟨srcB, pos, bufLen, hcp⟩; {
 rw [hdone] at hInv; rcases hInv with ⟨hram, z11, hpw, z9⟩; sO [sM3Step, hdone]; refine ⟨hram, fun i => ?_⟩; obtain ⟨v,
 hv⟩ := isEx (z11 i.val i.isLt); have he := cA (fun L => L[i.val]?) (eqFinRPw hpw z9); sA [dVL, List.getElem?_map,
 List.getElem?_eq_getElem, length_finRange, i.isLt, getElem_finRange, Fin.cast_mk, Fin.eta, map_some, nZAdd, hv,
 gDs] using he }; {
 rw [hclr] at hInv; rcases hInv with ⟨z11, hpw, z9⟩; sO [sM3Step, hclr]; exact ⟨⟨hNF, fun _ => rfl, z11, hpw, z9⟩,
 (by sO [mM3, hclr]; omega), (by sO [pM3, hclr, cRearr]; omega)⟩ }; {
 rw [hcp] at hInv; rcases hInv with ⟨z10, z6, z8, z7, hposBuf, z5, z11, hpw, z9, z4⟩; sO [sM3Step, hcp];
 by_cases hpos : pos < cN(C) <;> sO [hpos, ↓reduceIte]; {
 by_cases hb0 : bufLen = 0; {
 sO [hb0, beq_self_eq_true, ↓reduceIte]; let cnt := min cB(C) (cN(C) - pos);
 have hcnt_pos : 0 < cnt := Nat.lt_min.mpr ⟨bP(C), om⟩; have z3 : cnt ≤ cB(C) := min_le_left _ _;
 have hram : 0 + cnt ≤ cM(C) := (by have := z3.trans C.block_le; omega);
 have hact := piMkWf (C := C) (srcB + pos) cnt 0 z3 hram s; have hne0 : (cnt == 0) = false := beq_false_of_ne om;
 have hc := cDivSubMin (a := cN(C) - pos) (b := cB(C)) om bP(C); refine ⟨⟨hNF, z10, z6, z8, z3, om, fun j hj => ⟨by {
 dO [cnt] at hj hram; omega } , by { rw [hact.1]; sA [nZAdd, nAA] using hact.2.1 ⟨j, hj⟩ }⟩, fun i hi =>
  by { rw [hact.1]; exact z11 i hi }, by { rw [hact.1]; exact hpw }, by { rw [hact.1]; exact z9 }, fun i hi =>
  by { rw [hact.1]; exact z4 i hi }⟩, ?_, ?_⟩; {
 sO [mM3, hcp, hb0, beq_self_eq_true, ↓reduceIte]; rw [show (min cB(C) (cN(C) - pos) == 0) = false from hne0];
 sO [fEqT, ↓reduceIte]; omega }; {
 sO [pM3, hcp, hb0, beq_self_eq_true, ↓reduceIte, Action.cost];
 rw [show (min cB(C) (cN(C) - pos) == 0) = false from hne0]; sO [fEqT, ↓reduceIte]; dsimp [cnt] at *; omega } }; {
 have hbf : (bufLen == 0) = false := beq_false_of_ne hb0; sO [hbf, fEqT, ↓reduceIte, z7, ↓reduceDIte];
 have hram : 0 + bufLen ≤ cM(C) := (by have := z7.trans C.block_le; omega);
 have hact := poMkWt (C := C) pos bufLen 0 z7 hram s; have z0 : ∀ i < cN(C), ((aO (mkW C pos bufLen 0 z7 hram)
 true).perform s).disk (srcB + i) = s.disk (srcB + i) := fun i hi => hact.2.1 (srcB + i) (Or.inr om); refine ⟨⟨hNF, z10,
 z6, om, nZl _, om, fun _ h => absurd h (not_lt_zero _), fun i hi => by { rw [z0 i hi]; exact z11 i hi },
 by { rw [dVLEq dR(C) z0]; exact hpw }, by { rw [dVLEq dR(C) z0]; exact z9 }, fun i hi => ?_⟩,
 by { sO [mM3, hcp, hbf, fEqT, beq_self_eq_true, ↓reduceIte]; omega },
 by { sO [pM3, hcp, hbf, fEqT, beq_self_eq_true, ↓reduceIte, Action.cost, Nat.sub_add_eq]; omega }⟩; rw [z0 i om];
 by_cases hip : i < pos; { rw [hact.2.1 i (Or.inl hip)]; exact z4 i hip }; {
 have hd := hact.1 ⟨i - pos, om⟩; obtain ⟨_, hreq⟩ := z5 (i - pos) om;
 sA [nZAdd, show pos + (i - pos) = i by omega, show srcB + pos + (i - pos) = srcB + i by omega, hreq] using hd } } }; {
 have z2 : pos = cN(C) := om; subst z2; have z1 : dV(C) s.disk 0 cN(C) = dV(C) s.disk srcB cN(C) := map_congr_left fun i
  _ => (by { sA [nZAdd] using cA (fun o => o.getD dR(C)) (z4 i.val i.isLt) }); refine ⟨⟨hNF, fun i hi => by {
 sO [prDisk]; rw [z4 i hi]; exact z11 i hi }, by { sO [prDisk, z1]; exact hpw }, by { sO [prDisk, z1]; exact z9 }⟩,
 by { cases hb : bufLen == 0 <;> sO [mM3, hcp, hb, fEqT, ↓reduceIte] <;> omega },
 by { sO [pM3, hcp, cRearr, sSf]; sIf <;> omega }⟩ } } }
private theorem sM3Build (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) (hinv : IM3 C hM st s) (pos len rd wr
 : ℕ) (z23 : Bool) (hph : st.phase = .buildInit pos len rd wr z23) : M3OK C hM st s := by {
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨z30, hplN, z5, z26, hrd, hwr, z21, z18, z12, z28, htot, z22, z27, z0, z1, z4, z2, z11⟩;
 unfold M3OK sM3Step; dO0; cases z23 with
  | false => {
 obtain ⟨z6, z24⟩ := z2 rfl; have hwr0 := z12 rfl; subst hwr0; sO [Bool.not_false, ↓reduceIte];
 by_cases hrd_lt : rd < len; {
 rw [dEqT (eq_true ⟨hrd_lt, z26⟩)]; dO0; let cnt := min cB(C) (len - rd); have z15 : cnt ≤ cB(C) := min_le_left _ _;
 have hram : rd + cnt ≤ cM(C) := om; have hact := piMkWf (C := C) (pos + rd) cnt rd z15 hram s; have z3 : ∀ i < rd +
  cnt, ∃ hfit : i < cM(C), (((aI (mkW C (pos + rd) cnt rd z15 hram) false).perform s).ram ⟨i, hfit⟩).isSome := fun i hi
  => (by {
 refine ⟨om, ?_⟩; by_cases hird : i < rd; { rw [hact.2.2 ⟨i, om⟩ (Or.inl hird)]; exact (z6 i hird).2 }; {
 rw [show (⟨i, om⟩ : FM C) = ⟨rd + (i - rd), om⟩ from Fin.ext (by dsimp; omega), hact.2.1 ⟨i - rd, om⟩]; exact z0 (pos +
 rd + (i - rd)) om } }); have z8 : rV(C) ((aI (mkW C (pos + rd) cnt rd z15 hram) false).perform s).ram 0 (rd + cnt) =
  dV(C) s.disk pos (rd + cnt) := (by sA [nZAdd, z24, ← dVLAdd] using rVLIn dR(C) s (pos + rd) rd cnt 0 z15 om);
 have hc := cDivSubMin (a := len - rd) (b := cB(C)) om bP(C); refine ⟨⟨hNF, z30, hplN, z5, z26, om, nZl _, z21, fun hc
 => bNC hc, fun _ => rfl, z28, htot, (by rwa [hact.1]), z27, fun i hi => (by rw [hact.1]; exact z0 i hi),
 (by rw [hact.1]; exact z1), (by rw [hact.1]; exact z4), fun _ => ⟨z3, (by rw [hact.1]; exact z8)⟩, fun hc => bNC hc⟩,
 (by have := bP(C); sO [mM3, fEqT, ↓reduceIte]; omega), ?_⟩; sO [pM3, fEqT, ↓reduceIte, Action.cost];
 rw [← show len - (rd + min cB(C) (len - rd)) = (len - rd) - min cB(C) (len - rd) by omega] at hc; omega }; {
 have z20 : rd = len := om; subst rd; rw [dEqF (eq_false fun hc => hrd_lt hc.1)]; dO0;
 have hsp := prSPfx (s := s) len z26 fun i hi => (z6 i hi).2; refine ⟨⟨hNF, z30, hplN, z5, z26, le_rfl, nZl _, z21, fun
 _ => rfl, fun hc => bNC hc, z28, htot, z22, z27, z0, z1, z4, fun hc => bNC hc, fun _ => ⟨fun i _ hi => ⟨_, hsp.1 i hi⟩,
 fun i hi => absurd hi (not_lt_zero _), (by dO0; rw [prDisk]; sA [dVL, sSf, finRange_zero, mNl, aNl, nAp, nSub0] using
 hsp.2.1), (by dO0; rw [prDisk]; sA [dVL, z24, sSf, finRange_zero, mNl, aNl, nAp, nSub0] using hsp.2.2)⟩⟩,
 (by sO [mM3, fEqT, ↓reduceIte]; omega), (by sO [pM3, fEqT, ↓reduceIte, sSf, cDiv0 bP(C), cRearr]; omega)⟩ } }
  | true => {
 obtain ⟨z6, z13, hpw, z32⟩ := z11 rfl; have z20 := z18 rfl; subst rd; sO [Bool.not_true, fEqT, ↓reduceIte];
 by_cases hwr_lt : wr < len; {
 rw [dEqT (eq_true ⟨hwr_lt, z26⟩)]; dO0; let cnt := min cB(C) (len - wr); have z15 : cnt ≤ cB(C) := min_le_left _ _;
 have hram : wr + cnt ≤ cM(C) := om; let act := aO (mkW C (nf + wr) cnt wr z15 hram) true; have hact := poMkWt (C := C)
  (nf + wr) cnt wr z15 hram s; have z19 : ∀ x < nf, (act.perform s).disk x = s.disk x := fun x hx => hact.2.1 x
  (Or.inl om);
 have z10 : dV(C) (act.perform s).disk nf (wr + cnt) ++ rV(C) (act.perform s).ram (wr + cnt) (len - (wr + cnt)) = dV(C)
  s.disk nf wr ++ rV(C) s.ram wr (len - wr) := (by rw [dVLOut, rVLEq dR(C) fun j hj1 _ => hact.2.2.2 j (Or.inr hj1),
  lAA, ← rVLAdd, show cnt + (len - (wr + cnt)) = len - wr by omega]);
 have hc := cDivSubMin (a := len - wr) (b := cB(C)) om bP(C); refine ⟨⟨hNF, z30, hplN, z5, z26, le_rfl, om, z21, fun _
 => rfl, fun hc => bNC hc, z28, htot, rValMono C dR(C) le_rfl z19 z22, z27, fun i hi =>
 (by rw [z19 i om]; exact z0 i hi), (by rw [dVLEq dR(C) fun i hi => z19 (0 + i) om]; exact z1),
 (by rw [rCatEq dR(C) (fun r hr => (z22 r hr).2.1) z19, dVLEq dR(C) fun i hi => z19 (0 + i) om]; exact z4), fun hc =>
 bNC hc, fun _ => ⟨fun i hi1 hi2 => ⟨om, (by rw [hact.2.2.2 ⟨i, om⟩ (Or.inr hi1)]; exact (z6 i om hi2).2)⟩, fun i hi =>
 if hiw : i < wr then (by rw [hact.2.1 (nf + i) (Or.inl om)]; exact z13 i hiw) else (by {
  have h1 := hact.1 ⟨i - wr, om⟩; sO [show nf + wr + (i - wr) = nf + i by omega, show wr + (i - wr) = i by omega] at h1;
  rw [h1]; exact (z6 i om om).2 }), (by rw [z10]; exact hpw),
 (by rw [z10, dVLEq dR(C) fun i hi => z19 (pos + i) om]; exact z32)⟩⟩, (by have := bP(C); sO [mM3, ↓reduceIte]; omega),
 ?_⟩; sO [pM3, ↓reduceIte, Action.cost];
 rw [← show len - (wr + min cB(C) (len - wr)) = (len - wr) - min cB(C) (len - wr) by omega] at hc; omega }; {
 have hwr_eq : wr = len := om; subst wr; rw [dEqF (eq_false fun hc => hwr_lt hc.1)];
 rw [show rV(C) s.ram len (len - len) = [] by rw [sSf, rVL0], aNl] at hpw z32; have z16 : rVa(C) s.disk (nf + len) (outR
 ++ [(nf, len)]) := fun r hr => (by sA [mem_append, List.mem_singleton] using hr : r ∈ outR ∨ r = (nf, len)).elim (fun h
 => rValMono C dR(C) om (fun _ _ => rfl) z22 r h) (fun h => h ▸ ⟨z5, le_rfl, z13, hpw⟩);
 have z27' : ∀ r ∈ outR ++ [(nf, len)], cN(C) ≤ r.1 ∧ 1 ≤ r.2 := fun r hr =>
  (by sA [mem_append, List.mem_singleton] using hr : r ∈ outR ∨ r = (nf, len)).elim (z27 r) (fun h => h ▸ ⟨hNF, z5⟩);
 have z31' : (rC(C) s.disk (outR ++ [(nf, len)])).Perm (dV(C) s.disk 0 (pos + len)) := (by {
  rw [show rC(C) s.disk
  (outR ++ [(nf, len)]) = rC(C) s.disk outR ++ dV(C) s.disk nf len by sO [rCat, flatMap_append, flatMap_singleton],
  dVLAdd, nZAdd]; exact z4.append z32 }); have htot' : rTot (outR ++ [(nf, len)]) = pos + len := (by {
  sO [rTot, map_append, map_singleton, sum_append, sum_singleton] at htot ⊢; omega });
 by_cases hnext : pos + len < cN(C) <;> sO [hnext, ↓reduceIte]; {
 set nextLen := min cM(C) (cN(C) - (pos + len)); set rem := cN(C) - (pos + len); have z9 := cDivSubMin (a := rem) (b :=
 cM(C)) om om; have z17 := cDivAddLe nextLen (rem - nextLen) bP(C);
 rw [show nextLen + (rem - nextLen) = rem by dsimp [nextLen, rem]; omega] at z17; refine ⟨⟨(by dsimp; omega), hnext, om,
 Nat.lt_min.mpr ⟨om, om⟩, min_le_left _ _, nZl _, nZl _, fun _ => min_eq_left om, fun hc => bNC hc, fun _ => rfl, rfl,
 htot', z16, z27', z0, z1, z31', fun _ => ⟨fun _ hi => absurd hi (not_lt_zero _), (by sO [rVL0, dVL0])⟩, fun hc => bNC
 hc⟩, (by sO [mM3, fEqT, ↓reduceIte]; omega), ?_⟩;
 sO [pM3, fEqT, ↓reduceIte, nSub0, sSf, cDiv0 bP(C), lLA, length_singleton, cRearr]; dO [nextLen, rem] at z9 z17 ⊢;
 rw [show cN(C) - (pos + len + min cM(C) (cN(C) - (pos + len))) = cN(C) - (pos + len) -
   min cM(C) (cN(C) - (pos + len)) by omega, show outR.length + 1 + 1 + cDiv (cN(C) - (pos + len) -
   min cM(C) (cN(C) - (pos + len))) cM(C) = outR.length + 1 + cDiv (cN(C) - (pos + len)) cM(C) by
   omega]; omega }; {
 have z25 : pos + len = cN(C) := om; rw [z25] at htot' z31'; have z29 := k3Ge2 C; have z7 : cDiv (outR.length + 1) (K3
 C) ≤ outR.length + 1 := cDivLe om; have z14 : outR.length + 1 ≤ cN(C) := (by
  sA [htot', lLA, length_singleton] using rLenLeTot C dR(C) s.disk (nf + len) _ z16); have hmul_le := nMML (10 * cN(C) +
 20) (z7.trans z14); have hpb := pBudMono (K3 C) (B3 C) cN(C) z29 _ _ z7; refine ⟨⟨(by dsimp; omega), z16, fun _ h =>
 (nMN h).elim, fun _ h => (nMN h).elim, z27', (by sO [lLA, length_singleton, length_nil, nAdd0]; omega),
 (by sA [nAp] using htot'), (by rw [nAp]; exact z31'.trans z1)⟩, by {
  sO [mM3, lLA, length_singleton, length_nil, htot',
  ↓reduceIte, nZAdd]; rw [show (10 * cN(C) + 20) * (cN(C) + 1) = (10 * cN(C) + 20) * cN(C) + (10 * cN(C) + 20) by
  ring]; omega }, ?_⟩; sO [pM3, ↓reduceIte, sSf, cDiv0 bP(C), length_nil, rTot, nAdd0, nZAdd, cRearr] at hpb ⊢;
 rw [show cN(C) - (pos + len) = 0 by omega, cDiv0 bP(C), cDiv0 (om : 1 ≤ cM(C)), show (List.map Prod.snd (outR ++
 [(nf, len)])).sum = cN(C) by sA [rTot] using htot']; sO [lLA, length_singleton, nAdd0] at hpb ⊢; omega } } } }
/-- Step preservation for `.dispatch` in `SortM3` when at most one pd run remains (`[]` or `[r0]`). -/
private theorem sM3DispL (C : Config) (hM : 3 ≤ cM(C)) (pend outR : List (ℕ × ℕ)) (nf : ℕ) (s : StoresR C) (hNF : cN(C)
 ≤ nf) (z10 : rVa(C) s.disk nf pend) (hout : rVa(C) s.disk nf outR) (z8 : ∀ r ∈ outR, cN(C) ≤ r.1 ∧ 1 ≤ r.2) (z6 : ∀ r ∈
 pend, cN(C) ≤ r.1 ∧ 1 ≤ r.2) (hne : 1 ≤ (pend ++ outR).length) (htot : rTot (outR ++ pend) = cN(C)) (z14 : (rC(C)
 s.disk (outR ++ pend)).Perm (finR C)) (z11 : pend = [] ∨ ∃ r, pend = [r]) : M3OK C hM ⟨.dispatch, pend, outR, nf⟩ s
 := by {
 have z7 : 1 ≤ B3 C := b3Pos C hM; have z12 : 2 ≤ K3 C := k3Ge2 C;
 have z0 : rVa(C) s.disk nf (outR ++ pend) := fun r hr => (mem_append.mp hr).elim (hout r) (z10 r);
 have z15 : ∀ r ∈ outR ++ pend, cN(C) ≤ r.1 ∧ 1 ≤ r.2 := fun r hr => (mem_append.mp hr).elim (z8 r) (z6 r); have z4 :
  cDiv pend.length (K3 C) = pend.length := (by {
 rcases z11 with rfl | ⟨r, rfl⟩; { sO [length_nil, cDiv0 (om : 1 ≤ K3 C)] };
 { sA [length_singleton] using cDiv1 (le_refl 1) (om : 1 ≤ K3 C) } }); have z9' : ∀ b0 l0, outR ++ pend = [(b0, l0)] →
  IM3 C hM ⟨.copy b0 0 0, [], [], nf⟩ ((Action.rearrange (C := C) (fun _ => none)).perform s) ∧ mM3 C ⟨.copy b0 0 0, [],
 [], nf⟩ < mM3 C ⟨.dispatch, pend, outR, nf⟩ ∧ pM3 C ⟨.copy b0 0 0, [], [], nf⟩ + (Action.rearrange (C := C) (fun _ =>
 none)).cost ≤ pM3 C ⟨.dispatch, pend, outR, nf⟩ := (by {
 intro b0 l0 hconc; have hl0 : l0 = cN(C) :=
                     (by rw [hconc] at htot; sA [rTot, map_singleton, sum_singleton] using htot); have hr0 := z0 (b0,
 l0) (hconc ▸ mCS); have hc : dV(C) s.disk b0 cN(C) = rC(C) s.disk (outR ++ pend) :=
                     (by rw [hconc, hl0]; sO [rCat, flatMap_singleton]);
 have hpr : 1 ≤ outR.length + cDiv pend.length (K3 C) := (by rw [z4]; sO [lLA] at hne; omega); refine ⟨⟨hNF, (z15 (b0,
 l0) (hconc ▸ mCS)).1, (by dO0; omega), nZl _, bP(C).le, nZl _, fun _ h => absurd h (not_lt_zero _),
 (by have h1 := hr0.2.2.1; dsimp only at h1; rw [prDisk]; exact hl0 ▸ h1),
 (by have h2 := hr0.2.2.2; dsimp only at h2; rw [prDisk]; exact hl0 ▸ h2), (by rw [prDisk, hc]; exact z14), fun _ h =>
 absurd h (not_lt_zero _)⟩, (by sO [mM3, beq_self_eq_true, ↓reduceIte]; have := nMML (10 * cN(C) + 20) hpr; omega),
 (by sO [pM3, beq_self_eq_true, ↓reduceIte, nSub0, cRearr]; omega)⟩ }); have z13 : 2 ≤ (outR ++ pend).length → IM3 C hM
  ⟨.dispatch, outR ++ pend, [], nf⟩ ((Action.rearrange (C := C) (fun _ => none)).perform s) ∧ mM3 C ⟨.dispatch, outR ++
 pend, [], nf⟩ < mM3 C ⟨.dispatch, pend, outR, nf⟩ ∧ pM3 C ⟨.dispatch, outR ++ pend, [], nf⟩ + (Action.rearrange (C :=
 C) (fun _ => none)).cost ≤ pM3 C ⟨.dispatch, pend, outR, nf⟩ := (by {
 intro hnext2; have z3 : (outR ++ pend).length ≤ cN(C) := (by sA [htot] using rLenLeTot C dR(C) s.disk nf _ z0);
 have hmul : (10 * cN(C) + 20) * cDiv (outR ++ pend).length (K3 C) + (10 * cN(C) + 20) ≤ (10 * cN(C) + 20) * (outR ++
  pend).length := (by rw [← Nat.mul_succ]; exact nMML _ (cDivLt z12 hnext2)); have z1 : pBud (K3 C) (B3 C) cN(C)
  (outR.length + pend.length) = (2 * cN(C) / B3 C + 2 * (outR.length + pend.length)) + pBud (K3 C) (B3 C) cN(C) (cDiv
 (outR.length + pend.length) (K3 C)) := (by {
     rw [pBud]; sO [show ¬ outR.length + pend.length ≤ 1 by sO [lLA] at hnext2; omega,
       show ¬ (K3 C) ≤ 1 by omega, ↓reduceIte]; rfl });
 have z5 : 2 * (cN(C) / B3 C) ≤ 2 * cN(C) / B3 C := (by rw [two_mul, two_mul]; exact divAddDivLe cN(C) cN(C) (B3 C) z7);
 have z2 : mM3 C ⟨.dispatch, outR ++ pend, [], nf⟩ < mM3 C ⟨.dispatch, pend, outR, nf⟩ := (by {
 sO [mM3, length_nil, lLA, nZAdd] at hmul z3 ⊢; rw [z4, htot]; omega }); refine ⟨⟨hNF, (by sA [prDisk] using z0), fun _
 h => (nMN h).elim, fun _ h => (nMN h).elim, z15, (by sO [lLA] at hnext2 ⊢; omega), (by sA [nAp] using htot),
 (by sA [prDisk, nAp] using z14)⟩, z2, by {
 sO [pM3, length_nil, rTot, cRearr, lLA, nZAdd] at z1 z5 htot ⊢;
 rw [z4, show (List.map Prod.snd (outR ++ pend)).sum = cN(C) by sA [rTot] using htot, z1]; omega }⟩ });
 rcases z11 with rfl | ⟨⟨b0, l0⟩, rfl⟩; {
  cases hO : outR with
   | nil => exfalso; sO [hO, aNl, length_nil, Nat.not_le_of_lt Nat.zero_lt_one] at hne
   | cons rA tl => cases tl with
 | nil => { rcases rA with ⟨bA, lA⟩; sA [M3OK, sM3Step, hO, aNl] using z9' bA lA (by sO [hO, aNl]) }
 | cons _ _ => { sA [M3OK, sM3Step, hO, List.cons_append] using z13 (by sO [hO, lLA, lLC]; omega) } }; {
  cases hO : outR with
   | nil => sA [M3OK, sM3Step, hO, nAp] using z9' b0 l0 (by sO [hO, nAp])
   | cons _ tl => {
 cases tl <;> sA [M3OK, sM3Step, hO, List.cons_append, nAp, Prod.mk.eta] using
 z13 (by sO [hO, lLA, lLC]; omega)    }    } }
private theorem sM3Disp (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) (hinv : IM3 C hM st s) (hph : st.phase
 = .dispatch) : M3OK C hM st s := by {
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨z17, hout, z16, z10, hne, htot, z19⟩; have z11 : 1 ≤ B3 C := b3Pos C hM;
 have hk_ge : 2 ≤ K3 C := k3Ge2 C; unfold M3OK sM3Step; dO0; match pend with
 | r1 :: r2 :: rest => {
 let z18 := (r1 :: r2 :: rest).take (K3 C); let rest' := (r1 :: r2 :: rest).drop (K3 C); let tot := rTot z18;
 have z13 : z18 ++ rest' = r1 :: r2 :: rest := take_append_drop _ _; have z2 : z18.length + rest'.length = (r1 :: r2 ::
 rest).length := (by rw [← lLA, z13]); have z1 : tot + rTot rest' = rTot (r1 :: r2 :: rest) := (cA rTot z13).symm ▸
  (by sO [rTot, map_append, sum_append, tot]); have z3 : 2 ≤ z18.length := (by sO [z18, List.length_take, lLC]; omega);
 have z6 : 0 < tot := (by {
  have := rLenLeTot C dR(C) s.disk nf z18 fun r hr =>
  z17 r (z13 ▸ List.mem_append_left _ hr); dsimp [tot]; omega }); have hmk := mkM3CSpec C dR(C) s (B3 C) 0 z18
 have z4 : (mkM3C 0 z18 |>.map fun c => c.rLen - c.rPos + (c.len - c.dPos)).sum = tot := by
  rw [← cCatLen C dR(C) s (B3 C), hmk.2.2.2.2, rCatLen]
 have z7 : ∀ c ∈ mkM3C 0 z18, c.slot < K3 C ∧ c.base + c.len ≤ nf ∧ c.dPos ≤ c.len ∧ c.rPos ≤ c.rLen ∧ c.rLen ≤
  B3 C := fun c hc => by {
  obtain ⟨_, hs1, hd, hrp, hrl⟩ := hmk.2.2.1 c hc; obtain ⟨r, hm, hb, hl⟩ := hmk.2.2.2.1 c hc
  have hrv := z17 r (z13 ▸ List.mem_append_left _ hm); exact ⟨lt_of_lt_of_le (nZAdd z18.length ▸ hs1)
   (List.length_take_le (K3 C) (r1 :: r2 :: rest)), (by rw [hb, hl]; exact hrv.2.1), om, om, om⟩ }
 have z8 : ∀ c ∈ mkM3C 0 z18, CursorOK C (B3 C) (((aR (fun _ => none))).perform s) c := fun c hc => by {
  obtain ⟨_, _, hd, hrp, hrl⟩ := hmk.2.2.1 c hc; obtain ⟨r, hm, hb, hl⟩ := hmk.2.2.2.1 c hc
  have hrv := z17 r (z13 ▸ List.mem_append_left _ hm); refine ⟨fun _ _ _ => om, (fun i _ => by
   rw [prDisk, hb]; exact hrv.2.2.1 i om), ?_⟩
  rw [cV, hrp, hrl, sSf, hd, nSub0]; sO [rVL0, nAp, prDisk, hb, hl, nAdd0]; exact hrv.2.2.2 }
 have z9 : cCat C dR(C) (((aR (fun _ => none))).perform s) (B3 C) (mkM3C 0 z18) = cCat C dR(C) s (B3 C) (mkM3C 0 z18) :=
  cCatCgr C dR(C) s _ (B3 C) _ fun c hc => (by {
   obtain ⟨_, _, _, hrp, hrl⟩ := hmk.2.2.1 c hc; exact cVCgr C dR(C) s _ (B3 C) c (fun _ _ _ => om) (fun _ _ => rfl) })
 have z0 : (cCat C dR(C) s (B3 C) (mkM3C 0 z18) ++ rC(C) s.disk (outR ++ rest')).Perm (finR C) := (by {
 rw [hmk.2.2.2.2]; have h1 : rC(C) s.disk (outR ++ (r1 :: r2 :: rest)) = rC(C) s.disk outR ++ (rC(C) s.disk z18 ++ rC(C)
 s.disk rest') := (by { conv_lhs => { rw [← z13] }; sO [rCat, flatMap_append] }); have hsw := (perm_append_comm (l₁ :=
 rC(C) s.disk z18) (l₂ := rC(C) s.disk outR)).append_right (rC(C) s.disk rest');
 rw [show rC(C) s.disk (outR ++ rest') = rC(C) s.disk outR ++ rC(C) s.disk rest' from flatMap_append]; exact
  List.Perm.trans (by sA [lAA] using hsw) (by {
 rw [← h1]; exact z19 }) }); have z5 : 1 + cDiv rest'.length (K3 C) = cDiv (r1 :: r2 :: rest).length (K3 C) := (by {
 by_cases hle : K3 C ≤ (r1 :: r2 :: rest).length; {
 rw [show rest'.length = (r1 :: r2 :: rest).length - K3 C from List.length_drop]; exact oneAddCDivSub om hle }; {
 dO [rest']; rw [List.drop_eq_nil_of_le om, length_nil, cDiv0 om, nAdd0]; exact (cDiv1 (by sO [lLC]; omega) om).symm } }
  ); refine ⟨⟨by { dsimp; omega }, z6, hNF, le_rfl, hmk.1 ▸ List.length_take_le _ _, nZl _,
 by sA [tot, nZAdd] using z4, by { rw [hmk.2.1]; exact List.nodup_range' }, z7, by {
 sA [rest', prDisk] using rValMono C dR(C) le_rfl (fun _ _ => rfl) fun r hr => z17 r (z13 ▸ List.mem_append_right _
  hr) },
 rValMono C dR(C) le_rfl (fun _ _ => rfl) hout, fun r hr => z10 r (z13 ▸ List.mem_append_right _ hr), z16, z8,
 fun _ hi => absurd hi (not_lt_zero _), fun _ hi => absurd hi (not_lt_zero _),
 by sO [dVL0, rVL0, aNl, List.Pairwise.nil],
 fun _ hx => by sO [dVL0, rVL0, aNl, nMN] at hx,
 by { dO [z18, rest'] at z9 z0 ⊢; sA [dVL0, rVL0, aNl, nAp, prDisk, z9] using z0 }⟩, ?_, ?_⟩; {
 sO [mM3, nSub0]; have := mkM3CRemSum 0 z18; dO [z18, rest', tot] at this z1 z2 z5 z3 z6 ⊢;
 rw [this, ← z5, ← nAA, ← z1, ← z2]; omega }; {
 sO [pM3, cRearr, nSub0]; have z14 := sumCDivLe z18 z11; have z15 := cDivLeDiv1 (a := tot) z11;
 have hdiv : tot / B3 C + rTot rest' / B3 C ≤ rTot (r1 :: r2 :: rest) / B3 C := z1 ▸ divAddDivLe tot (rTot rest') (B3 C)
  z11; have z12 := mkM3CCdSum (B3 C) 0 z18; dO [z18, rest', tot] at z14 z15 hdiv z12 z5 z3 z2 ⊢;
 rw [z12, ← z5, ← nAA, ← z2]; omega } }
 | [] => { exact sM3DispL C hM [] outR nf s hNF z17 hout z16 z10 hne htot z19 (Or.inl rfl) }
 | [r0] => { exact sM3DispL C hM [r0] outR nf s hNF z17 hout z16 z10 hne htot z19 (Or.inr ⟨r0, rfl⟩) }   }
private theorem sM3Flush (C : Config) (hM : 3 ≤ cM(C)) (pend outR : List (ℕ × ℕ)) (nf : ℕ) (cS : List M3C) (outB outP
  oL bT : ℕ) (s : StoresR C) (hinv : IM3 C hM ⟨.merge cS outB outP oL bT, pend, outR, nf⟩ s) (hpos : 0 < oL) (hleB :
  oL ≤ cB(C)) (hram : K3 C * B3 C + oL ≤ cM(C)) (hroom : outP + oL ≤ bT) (hpot : cDiv (bT - (outP + oL)) (B3 C) +
  1 ≤ cDiv (bT - outP) (B3 C)) : let a := aO (mkW C (outB + outP) oL (K3 C * B3 C) hleB hram) true;
  let st' : M3St := ⟨.merge cS outB (outP + oL) 0 bT, pend, outR, nf⟩; IM3 C hM st' (a.perform s) ∧ mM3 C st' <
  mM3 C ⟨.merge cS outB outP oL bT, pend, outR, nf⟩ ∧ pM3 C st' + a.cost ≤ pM3 C ⟨.merge cS outB outP oL bT, pend, outR,
  nf⟩ := by {
 rcases hinv with ⟨hNF, hbt, z6, z9, z5, houtLen_le, hsum_bt, z8, z14, z16, hout, z11, z15, z13, z7, z0, z12, z4, z17⟩;
 let a := aO (mkW C (outB + outP) oL (K3 C * B3 C) hleB hram) true; have hact := poMkWt (C := C) (outB + outP) oL (K3 C
 * B3 C) hleB hram s; have z10 : ∀ x < outB, (a.perform s).disk x = s.disk x := fun x hx => hact.2.1 x (Or.inl om); have
  z2 : dV(C) (a.perform s).disk outB (outP + oL) ++ rV(C) (a.perform s).ram (K3 C * B3 C) 0 = dV(C) s.disk outB outP ++
  rV(C) s.ram (K3 C * B3 C) oL := (by {
 sA [a, rVL0, aNl] using dVLOut dR(C) s outB outP oL (K3 C * B3 C) hleB hram })
 have z3 : ∀ c0 ∈ cS, cV(C) (a.perform s) (B3 C) c0 = cV(C) s (B3 C) c0 ∧ CursorOK C (B3 C) (a.perform s) c0 :=
  fun c0 hc0 => by {
  obtain ⟨z18, _⟩ := z14 c0 hc0; refine cOKCgr C (B3 C) s (a.perform s) c0 (z13 c0 hc0)
   (fun j _ hj2 => ?_) (fun i _ => z10 (c0.base + i) om); have h3 : c0.slot * B3 C + B3 C ≤ K3 C * B3 C := by {
    rw [← Nat.add_one_mul]; exact nMMR (B3 C) z18 }; exact hact.2.2.2 j (Or.inl (lt_of_lt_of_le hj2 om)) }
 have z1 := cCatCgr C (dR C) s (a.perform s) (B3 C) cS fun c0 hc0 => (z3 c0 hc0).1
 refine ⟨⟨hNF, hbt, z6, z9, z5, nZl _, om, z8, z14, rValMono C dR(C) le_rfl z10 z16, rValMono C dR(C) le_rfl z10 hout,
  z11, z15, fun c0 hc0 => (z3 c0 hc0).2, fun _ hi => absurd hi (not_lt_zero _), (fun i hi => by
   by_cases hip : i < outP; { rw [hact.2.1 (outB + i) (Or.inl om)]; exact z0 i hip }
   {
    have h1 := hact.1 ⟨i - outP, om⟩; rw [show outB + outP + (i - outP) = outB + i by omega] at h1; rw [h1]; exact
    (z7 (i - outP) om).2 }), (by rw [z2]; exact z12), (fun x hx c0 hc0 y hy => by
   rw [z2] at hx; rw [(z3 c0 hc0).1] at hy; exact z4 x hx c0 hc0 y hy),
  (by rw [z2, z1, rCatEq dR(C) (runs := outR ++ pend) (fun r hr =>
    (mem_append.mp hr).elim (fun h => (hout r h).2.1) (fun h => (z16 r h).2.1)) z10]; exact z17)⟩,
  (by sO [mM3]; omega), (by sO [pM3, Action.cost]; omega)⟩ }
private theorem sM3Load (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) (hinv : IM3 C hM st s) (cS : List
  M3C) (outB outP oL bT idx : ℕ) (c : M3C) (hph : st.phase = .merge cS outB outP oL bT) (hfe : fEM3 0 cS = some (idx,
  c)) (hfit : c.slot < K3 C ∧ c.dPos < c.len) (hram : c.slot * B3 C + min (B3 C) (c.len - c.dPos) ≤ cM(C)) :
  let b := B3 C; let cnt := min b (c.len - c.dPos);
  let a := aI (mkW C (c.base + c.dPos) cnt (c.slot * b) ((min_le_left _ _).trans (b3LeB C)) hram) false; let st' :=
  { st with phase := .merge (cS.set idx { c with dPos := c.dPos + cnt, rPos := 0, rLen := cnt }) outB outP oL bT };
  IM3 C hM st' (a.perform s) ∧ mM3 C st' < mM3 C st ∧ pM3 C st' + a.cost ≤ pM3 C st := by {
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨hbt, z15, z19, z13, z2, hsum_bt, z20, z27, z30, hout, z22, z29, z26, z16, z9, z24, z12, z34⟩;
 have z23 : 1 ≤ B3 C := b3Pos C hM; have z31 := b3LeB C; obtain ⟨_, z14, hget, z35, z32⟩ := fEM3Some cS 0 idx c hfe;
 rw [nSub0] at z14 hget; have z25 := memGetSome cS idx c hget; obtain ⟨z18, z36, hc_d, hc_r, hc_rl⟩ := z27 c z25;
 let cnt := min (B3 C) (c.len - c.dPos); have hcnt_pos : 0 < cnt := Nat.lt_min.mpr ⟨z23, om⟩;
 have z3 : cnt ≤ B3 C := min_le_left _ _; have hmem := k3b3LeM C; have hkm : K3 C * B3 C ≤ cM(C) := Nat.le_trans (nMMR _
 (Nat.le_succ _)) hmem; let a := aI (mkW C (c.base + c.dPos) cnt (c.slot * B3 C) (z3.trans z31) hram) false;
 have hact := piMkWf (C := C) (c.base + c.dPos) cnt (c.slot * B3 C) (z3.trans z31) hram s;
 let c' : M3C := { c with dPos := c.dPos + cnt, rPos := 0, rLen := cnt }; have z0' : cV(C) (a.perform s) (B3 C) c' =
  cV(C) s (B3 C) c := (by {
 have z21' : rV(C) (a.perform s).ram (c.slot * B3 C) cnt = dV(C) s.disk (c.base + c.dPos) cnt := (by {
 sO [rVL, dVL]; refine map_congr_left fun i _ => ?_; rw [dEqT (eq_true (by have := i.isLt; omega)), hact.2.1 i] });
 have z7 : cnt + (c.len - (c.dPos + cnt)) = c.len - c.dPos := (by dsimp [cnt]; omega); have z11 : rV(C) s.ram (c.slot *
 B3 C + c.rPos) (c.rLen - c.rPos) = [] := by { rw [z35, sSf, rVL0] }; sO [cV, c', nAdd0, nSub0, z11, nAp];
 rw [hact.1, z21']; conv_rhs => { rw [← z7, dVLAdd] };
 rw [show c.base + (c.dPos + cnt) = c.base + c.dPos + cnt by omega, nAA] }); have z6 : ∀ c0 ∈ cS, c0.slot ≠ c.slot →
  cV(C) (a.perform s) (B3 C) c0 = cV(C) s (B3 C) c0 ∧ CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 hne => (by {
 obtain ⟨hc0_s, _, _, _, hc0_rl⟩ := z27 c0 hc0; refine cOKCgr C (B3 C) s (a.perform s) c0 (z26 c0 hc0) (fun j hj1 hj2 =>
 hact.2.2 j ?_) (fun i _ => (by rw [hact.1]));
 rcases slotDisj hne (om : j.val - c0.slot * B3 C < B3 C) with hlt | hgt <;> [left; right] <;> omega });
 have z10 := cCatSetEq C dR(C) s (a.perform s) (B3 C) cS idx c c' z20 hget rfl z0' fun c0 hc0 hne => (z6 c0 hc0 hne).1;
 have z1 : rV(C) (a.perform s).ram (K3 C * B3 C) oL = rV(C) s.ram (K3 C * B3 C) oL := rVLEq dR(C)
   fun j hj1 _ => hact.2.2 j (Or.inr (by
     have h1 : c.slot * B3 C + cnt ≤ K3 C * B3 C :=
       (Nat.add_le_add_left z3 _).trans ((Nat.add_one_mul c.slot (B3 C)).symm.le.trans (nMMR (B3 C) z18))
     omega)); have z26' : ∀ c0 ∈ cS.set idx c', CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 => (by {
 rcases memSetC cS idx c c' c0 z20 hget hc0 with rfl | ⟨z17, z33⟩; {
 refine ⟨fun i hi1 hi2 => ?_, fun i hi => (by rw [hact.1]; exact (z26 c z25).2.1 i hi),
  (by rw [z0']; exact (z26 c z25).2.2)⟩; dO [c', cnt] at hi1 hi2; have hib : i < B3 C := hi2.trans_le z3;
 refine ⟨(by have := slotAddLt z18 hib; dO [c']; omega), ?_⟩; have z28 := hact.2.1 ⟨i, hi2⟩; sO [nAA] at z28 ⊢; dO [c'];
 rw [z28]; exact (z26 c z25).2.1 (c.dPos + i) om }; { exact (z6 c0 z17 z33).2 } }); have z8' := sumSetAdd (fun x : M3C
 => x.rLen - x.rPos + (x.len - x.dPos)) cS idx c c' 0 hget (by sO [c', nSub0, nAdd0, z35, sSf, nZAdd]; omega);
 have z4 := sumSetAdd (fun x : M3C => 2 * (x.len - x.dPos) + (x.rLen - x.rPos)) cS idx c c' cnt hget
  (by sO [c', nSub0, nAdd0, z35, sSf]; omega); have hcd := cDivSubMin (a := c.len - c.dPos) (b := B3 C) om z23;
 have z5 := sumSetAdd (fun x : M3C => cDiv (x.len - x.dPos) (B3 C)) cS idx c c' 1 hget (by
   sO [c']; rwa [show c.len - (c.dPos + cnt) = c.len - c.dPos - min (B3 C) (c.len - c.dPos) by dsimp [cnt]; omega]);
 refine ⟨⟨hNF, hbt, z15, z19, (by sA [List.length_set] using z13), z2, (by dO [c', cnt] at z8'; omega),
 (by rw [mapSlotSet cS idx c c' hget rfl]; exact z20), fun c0 hc0 => (memSetC cS idx c c' c0 z20 hget hc0).elim (fun h
 => h ▸ ⟨z18, z36, (by sO [c']; omega), (by sO [c']; exact zero_le _), z3⟩) (fun h => z27 c0 h.1),
 (by rw [hact.1]; exact z30), (by rw [hact.1]; exact hout), z22, z29, z26', fun i hi => ⟨(z16 i hi).1, by {
 have h2 : c.slot * B3 C + B3 C ≤ K3 C * B3 C := (succ_mul c.slot (B3 C)).symm.trans_le (nMMR (B3 C) z18); rw [hact.2.2
 ⟨K3 C * B3 C + i, (z16 i hi).1⟩ (Or.inr ((Nat.add_le_add_left z3 (c.slot * B3 C)).trans (h2.trans (Nat.le_add_right _
 i))))]; exact (z16 i hi).2 }⟩, fun i hi => (by rw [hact.1]; exact z9 i hi), (by rw [hact.1, z1]; exact z24), fun x hx
 c0 hc0 y hy => by {
 rw [hact.1, z1] at hx; rcases memSetC cS idx c c' c0 z20 hget hc0 with rfl | ⟨z17, z33⟩;
 { rw [z0'] at hy; exact z12 x hx c z25 y hy }; { rw [(z6 c0 z17 z33).1] at hy; exact z12 x hx c0 z17 y hy } },
 (by rw [hact.1, z1, z10]; exact z34)⟩, (by sO [mM3]; dO [c', cnt] at z4; omega),
 (by sO [pM3, Action.cost]; dO [c', cnt] at z5; omega)⟩ }
private theorem sM3Pick (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) (hinv : IM3 C hM st s) (cS : List
    M3C) (outB outP oL bT idx : ℕ) (srcSlot : FM C) (hph : st.phase = .merge cS outB outP oL bT)
    (z40 : ∀ c ∈ cS, c.rPos ≠ c.rLen ∨ c.len ≤ c.dPos) (z19 : oL < B3 C)
    (hpm : pMM3 cM(C) (B3 C) (cC(C) s.ram).2 0 cS = some (idx, srcSlot)) (hfit : oL < B3 C ∧ idx < cS.length)
    (hdst : K3 C * B3 C + oL < cM(C)) : let b := B3 C; let k := K3 C; let z23 : FM C := ⟨k * b + oL, hdst⟩;
    let a := aR fun j => if j = z23 then some srcSlot else if j = srcSlot then none else some j;
    let st' := { st with phase := .merge (cS.set idx { cS[idx] with rPos := cS[idx].rPos + 1 }) outB outP (oL + 1) bT };
    IM3 C hM st' (a.perform s) ∧ mM3 C st' < mM3 C st ∧ pM3 C st' + a.cost ≤ pM3 C st := by {
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨hbt, z18, z27, z15, houtLen_le, z16, z28, z33, z37, hout, z29, z36, z32, z21, z9, z31, z14, z42⟩;
 have hmem := k3b3LeM C; have hkm : K3 C * B3 C ≤ cM(C) := Nat.le_trans (nMMR _ (Nat.le_succ _)) hmem; obtain ⟨c, _,
 z17, hget, hc_rlt, z24, z3, z6⟩ := pMM3Some s (B3 C) cS 0 idx srcSlot (fun c0 hc0 => (z32 c0 hc0).1) hpm;
 rw [nSub0] at z17 hget; have z30 := memGetSome cS idx c hget; obtain ⟨_, z8⟩ := List.getElem_of_getElem? hget;
 obtain ⟨z25, z43, hc_d, hc_r, z41⟩ := z33 c z30; let z23 : FM C := ⟨K3 C * B3 C + oL, hdst⟩; let f : FM C → Option (FM
 C) := fun j => if j = z23 then some srcSlot else if j = srcSlot then none else some j; let a := aR f;
 let c' : M3C := { c with rPos := c.rPos + 1 };
 have hsrc_lt_kb : srcSlot.val < K3 C * B3 C := (by have := slotAddLt z25 (om : c.rPos < B3 C); omega);
 obtain ⟨x, z35⟩ := isEx z3; have z13 : (a.perform s).ram z23 = some x := (by {
  change (f z23).bind s.ram = some x; sO [f, ↓reduceIte, bind_some, z35] })
 have z10 : ∀ j : FM C, j ≠ z23 → j ≠ srcSlot → (a.perform s).ram j = s.ram j := fun j h1 h2 =>
  (by change (f j).bind s.ram = s.ram j; sO [f, h1, h2, ↓reduceIte, bind_some]); have hfr1 : finRange 1 = [0] := rfl;
 have hnv : ∀ {a b : FM C}, a.val ≠ b.val → a ≠ b := fun h e => h (cVal e); have z0 : rV(C) (a.perform s).ram (K3 C * B3
 C) (oL + 1) = rV(C) s.ram (K3 C * B3 C) oL ++ [x] := (by {
 rw [rVLAdd]; congr 1; { exact rVLEq dR(C) fun j hj1 hj2 => z10 j (hnv (by sO [z23]; omega)) (hnv om) }; {
 sO [rVL, hfr1, mCc, mNl, Fin.val_zero, nAdd0, dEqT (eq_true hdst)]; change [((a.perform s).ram z23).getD dR(C)] = [x];
 sO [z13, gDs] } }); have z2 : cV(C) s (B3 C) c = x :: cV(C) (a.perform s) (B3 C) c' := (by {
 sO [cV, c']; rw [show c.rLen - c.rPos = 1 + (c.rLen - (c.rPos + 1)) by omega, rVLAdd, lAA, ← singleton_append];
 congr 1; {
 have hcM : c.slot * B3 C + c.rPos < cM(C) := om; sO [rVL, hfr1, mCc, mNl, Fin.val_zero, nAdd0, dEqT (eq_true hcM)];
 rw [show (⟨c.slot * B3 C + c.rPos, hcM⟩ : FM C) = srcSlot from Fin.ext z24, z35, gDs] }; {
  congr 1; exact rVLEq dR(C) fun j hj1 hj2 => (z10 j (hnv (by
       sO [z23]; have := slotAddLt z25 (om : j.val - c.slot * B3 C < B3 C); omega)) (hnv om)).symm } }); have z5 : ∀ c0
  ∈ cS, c0.slot ≠ c.slot → cV(C) (a.perform s) (B3 C) c0 = cV(C) s (B3 C) c0 ∧ CursorOK C (B3 C) (a.perform s) c0 := fun
  c0 hc0 hne => (by {
 obtain ⟨z44, _⟩ := z33 c0 hc0; refine cOKCgr C (B3 C) s (a.perform s) c0 (z32 c0 hc0) (fun j _ hj2 => z10 j (hnv (by {
 sO [z23]; have := slotAddLt z44 (om : j.val - c0.slot * B3 C < B3 C); omega })) (hnv (by
     rcases slotDisj hne (om : j.val - c0.slot * B3 C < B3 C) with h | h <;> omega))) (fun _ _ => rfl)   }); have z11 :
  ∀ c0 ∈ cS, ∀ y ∈ cV(C) s (B3 C) c0, x ≤ y := fun c0 hc0 y hy => (by {
 obtain ⟨z44, _, _, _, hc0_rl⟩ := z33 c0 hc0; by_cases hc0_lt : c0.rPos < c0.rLen; {
 have hM0 : c0.slot * B3 C + c0.rPos < cM(C) := (by have := slotAddLt z44 (om : c0.rPos < B3 C); omega);
 have z38 := z6 c0 hc0 hc0_lt hM0; rw [z35, gDs] at z38; have z26 : cV(C) s (B3 C) c0 = (s.ram ⟨c0.slot * B3 C +
 c0.rPos, hM0⟩).getD dR(C) :: (rV(C) s.ram (c0.slot * B3 C + (c0.rPos + 1)) (c0.rLen - (c0.rPos + 1)) ++ dV(C) s.disk
 (c0.base + c0.dPos) (c0.len - c0.dPos)) := (by {
 sO [cV, show c0.rLen - c0.rPos = 1 + (c0.rLen - (c0.rPos + 1)) by omega, rVLAdd, lAA]; rw [← singleton_append];
 congr 1; sO [rVL, hfr1, mCc, mNl, Fin.val_zero, nAdd0, dEqT (eq_true hM0)] }); have hpw0 := (z32 c0 hc0).2.2;
 rw [z26] at hpw0 hy; exact (mem_cons.mp hy).elim (fun h => h ▸ z38) fun htl => z38.trans ((pairwise_cons.mp hpw0).1 y
 htl) }; {
 have z34 : c0.rPos = c0.rLen := om; have hd_ge : c0.len ≤ c0.dPos := (z40 c0 hc0).elim (fun h => absurd z34 h) id;
 have hd0 : c0.len - c0.dPos = 0 := om; rw [cV, z34, sSf, hd0] at hy; sO [rVL0, dVL0, aNl] at hy;
  exact (nMN hy).elim } }); have z32' : ∀ c0 ∈ cS.set idx c', CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 =>
  (memSetC cS idx c c' c0 z28 hget hc0).elim (fun h => h ▸ ⟨fun i hi1 hi2 => by {
   dO [c'] at hi1 hi2;
   obtain ⟨hfit0, hs⟩ := (z32 c z30).1 i om hi2; refine ⟨hfit0, ?_⟩; rw [z10 ⟨c.slot * B3 C + i, hfit0⟩ (hnv (by {
   dO [z23]; have := slotAddLt z25 (om : i < B3 C); omega })) (hnv (by dO0; rw [← z24]; omega))]; exact hs },
   (z32 c z30).2.1, (by have hpwc := (z32 c z30).2.2; rw [z2] at hpwc; exact (pairwise_cons.mp hpwc).2)⟩) fun h =>
  (z5 c0 h.1 h.2).2
 have z4 := cCatSetPerm C dR(C) s (a.perform s) (B3 C) x cS idx c c' z28 hget rfl z2 fun c0 hc0 hne => (z5 c0 hc0 hne).1
 have z7' := sumSetAdd (fun y : M3C => y.rLen - y.rPos + (y.len - y.dPos)) cS idx c c' 1 hget (by sO [c']; omega)
 have z1 := sumSetAdd (fun y : M3C => 2 * (y.len - y.dPos) + (y.rLen - y.rPos)) cS idx c c' 1 hget (by sO [c']; omega)
 have z12 := sumSetAdd (fun y : M3C => cDiv (y.len - y.dPos) (B3 C)) cS idx c c' 0 hget (by sO [c', nAdd0])
 dO0; rw [z8]; dO [c'] at z7' z1 z12 ⊢; refine ⟨⟨hNF, hbt, z18, z27, (by sA [List.length_set] using z15), om,
  (by rw [← z16]; omega), (by rw [mapSlotSet cS idx c c' hget rfl]; exact z28), fun c0 hc0 =>
   (memSetC cS idx c c' c0 z28 hget hc0).elim (fun h => h ▸ ⟨z25, z43, hc_d, (by sO [c']; omega), z41⟩)
    (fun h => z33 c0 h.1), z37, hout, z29, z36, z32', (fun i hi => by
   by_cases hio : i < oL; {
    obtain ⟨hfit0, hs⟩ := z21 i hio; exact ⟨hfit0, (by rw [z10 ⟨K3 C * B3 C + i, hfit0⟩
    (hnv (by dO [z23]; omega)) (hnv (by dO0; omega))]; exact hs)⟩ }
   { rw [show i = oL by omega]; exact ⟨hdst, by sO [z23] at z13 ⊢; rw [z13]; rfl⟩ }), z9,
  (by rw [z0, ← lAA]; exact pairwise_append.mpr ⟨z31, pairwise_singleton _ _, fun u hu v hv => by
   rw [List.mem_singleton.mp hv]; exact z14 u hu c z30 _ (by rw [z2]; exact mCS)⟩),
  (fun z hz c0 hc0 y hy => by
   rw [z0, ← lAA] at hz; obtain ⟨c1, hc1, hy1⟩ : ∃ c1 ∈ cS, y ∈ cV(C) s (B3 C) c1 := (memSetC cS idx c c' c0 z28
    hget hc0).elim (fun h => ⟨c, z30, (by rw [z2]; exact mCM _ (h ▸ hy))⟩) (fun h => ⟨c0, h.1,
     (by rw [← (z5 c0 h.1 h.2).1]; exact hy)⟩)
   exact (mem_append.mp hz).elim (fun h => z14 z h c1 hc1 y hy1) fun h => (List.mem_singleton.mp h) ▸ z11 c1 hc1 y hy1),
  (by {
   rw [prDisk, z0]; sA [lAA, singleton_append] using (((z4.symm.append_right _).append_left _).append_left _).trans
    (by sA [lAA] using z42) })⟩, (by sO [mM3]; omega), (by sO [pM3]; change _ + 0 ≤ _; omega)⟩ }
private theorem sM3Merge (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) (hinv : IM3 C hM st s) (cS : List
 M3C) (outB outP oL bT : ℕ) (hph : st.phase = .merge cS outB outP oL bT) : M3OK C hM st s := by {
 have z1 := hinv; rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv;
 subst hph; rcases hInv with ⟨hbt, z6, houtNF, hcurLen, z0, hsum_bt, hnodup, z14, z16, hout, z8, z15, z13, hramOut, z3,
 z12, hdomOut, z20⟩; have z10 : 1 ≤ B3 C := b3Pos C hM; have z17 := b3LeB C; have hmem := k3b3LeM C;
 have hkm : K3 C * B3 C ≤ cM(C) := Nat.le_trans (nMMR _ (Nat.le_succ _)) hmem; unfold M3OK sM3Step; dO0;
 cases hfe : fEM3 0 cS with
  | some p => {
 rcases p with ⟨idx, c⟩; obtain ⟨_, _, hget, _, z18⟩ := fEM3Some cS 0 idx c hfe;
 have hfit : c.slot < K3 C ∧ c.dPos < c.len := ⟨(z14 c (memGetSome cS (idx - 0) c hget)).1, z18⟩; dO0; rw [dEqT
  (eq_true hfit)]; exact sM3Load C hM _ s z1 cS outB outP oL bT idx c rfl hfe hfit ((Nat.add_le_add_left (min_le_left
   _ _) _).trans ((Nat.add_one_mul _ _).symm.le.trans ((nMMR _ hfit.1).trans ((Nat.le_add_right _ _).trans (k3b3AddLeM
   C))))) }
  | none => {
 have z19 := fEM3None cS 0 hfe; dO0; by_cases hfull : oL = B3 C; {
 sO [hfull, ↓reduceDIte]; subst oL; have hc := cDivSubMin (a := bT - outP) (b := B3 C) om z10
 rw [min_eq_left om] at hc; exact sM3Flush C hM pend outR nf cS outB outP (B3 C) bT s z1 z10 z17 (k3b3AddLeM C) om
  (by rw [show bT - (outP + B3 C) = bT - outP - B3 C by omega]; omega) }; {
 sO [hfull, ↓reduceDIte]; have z7 : oL < B3 C := om; cases hpm : pMM3 cM(C) (B3 C) (cC(C) s.ram).2 0 cS with
         | some p => {
 rcases p with ⟨idx, srcSlot⟩; obtain ⟨c, _, hidx_lt, _⟩ := pMM3Some s (B3 C) cS 0 idx srcSlot (fun c0 hc0 => (z13 c0
  hc0).1) hpm; have z11 : oL < B3 C ∧ idx < cS.length := ⟨z7, om⟩; dO0; sO [z11]; exact sM3Pick C hM _ s z1 cS outB outP
  oL bT idx srcSlot rfl z19 z7 hpm z11 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left z7 _) (k3b3AddLeM C)) }
         | none => {
 dO0; have z4 := pMM3None cM(C) (B3 C) (cC(C) s.ram).2 cS 0 hpm; have z2 : ∀ c0 ∈ cS, c0.rPos = c0.rLen ∧ c0.dPos =
  c0.len := fun c0 hc0 => (by {
 obtain ⟨z21, _⟩ := z14 c0 hc0; have z22 : c0.rPos = c0.rLen := by_contra fun hne => z4 c0 hc0 ⟨om, by
   have := slotAddLt z21 (om : c0.rPos < B3 C); omega⟩; exact ⟨z22, le_antisymm (z14 c0 hc0).2.2.1 ((z19 c0 hc0).elim
 (fun hn => absurd z22 hn) id)⟩ }); have hsum0 := sumRem0 cS z2; by_cases hrem : 0 < oL; {
 rw [dEqT (eq_true ⟨hrem, z0⟩)]; exact sM3Flush C hM pend outR nf cS outB outP oL bT s z1 hrem (z0.trans z17)
  ((Nat.add_le_add_left z0 _).trans (k3b3AddLeM C)) om (by {
   rw [show bT - (outP + oL) = 0 by omega, cDiv0 z10]
   exact Nat.div_pos (om : B3 C ≤ bT - outP + B3 C - 1) z10 }) }; {
 rw [dEqF (eq_false fun hc => hrem hc.1)]; have z5 : oL = 0 := om; subst z5
 have z9 := cCatNil C dR(C) s (B3 C) cS z2; have z20' : (rC(C) s.disk ((outR ++ [(outB, outP)]) ++ pend)).Perm
  (finR C) := (by {
  sO [rVL0, aNl, z9] at z20; have hsw := rCatSwap3 dR(C) s.disk outR [(outB, outP)] pend; sO [rCat,
  flatMap_singleton] at hsw; exact hsw.trans (by sA [rCat, flatMap_append, lAA] using z20) })
 refine ⟨⟨hNF, rValMono C dR(C) (by dO0; omega) (fun _ _ => rfl) z16, (fun r hr => (mem_append.mp hr).elim
  (fun h => rValMono C dR(C) (by dO0; omega) (fun _ _ => rfl) hout r h) (fun h => by
   sO [List.mem_singleton] at h; subst h; exact ⟨by dO0; omega, by dO0; omega, z3, by
    sA [Action.perform, rVL0, aNl] using z12⟩)), (fun r hr => (mem_append.mp hr).elim (z15 r) (fun h => by
   rw [List.mem_singleton.mp h]; exact ⟨z6, by dO0; omega⟩)), z8, (by sO [lLA, length_singleton]; omega),
  rTotPerm dR(C) s.disk _ z20', z20'⟩, (by sO [mM3, lLA, length_singleton]; omega), (by {
   sO [pM3, lLA, length_singleton, cRearr]; rw [show bT - outP = 0 by omega, cDiv0 z10, sumCd0 z10 cS fun c hc =>
    (z2 c hc).2]; omega })⟩ } } } } }
private theorem sM3Spec (C : Config) (hM : 3 ≤ cM(C)) (st : M3St) (s : StoresR C) (z0 : IM3 C hM st
  s) : M3OK C hM st s := by cases hp : st.phase with
 | done => exact sM3Copy C hM st s z0 (Or.inl hp) | clearRam => exact sM3Copy C hM st s z0 (Or.inr (Or.inl hp))
 | copy srcB pos bufLen => exact sM3Copy C hM st s z0 (Or.inr (Or.inr ⟨srcB, pos, bufLen, hp⟩))
 | buildInit pos len rd wr sorted => exact sM3Build C hM st s z0 pos len rd wr sorted hp
 | dispatch => exact sM3Disp C hM st s z0 hp
 | merge cS outB outP oL bT => exact sM3Merge C hM st s z0 cS outB outP oL bT hp
private theorem sM3Sorts (C : Config) (hM : 3 ≤ cM(C)) : ∃ p cost, SortsAtCost C cC(C) p cost ∧ ∀ π : PermR C, cost π ≤
 pM3 C (sM3Init C) := by {
 let p := polM (sM3Init C) (sM3Step C hM); have z0 : ∀ π : PermR C, ∃ fuel k t, execute cC(C) p fuel [] (file C π) =
  some (k, t) ∧ ((∀ j, t.ram j = none) ∧ ∀ i : FR C, t.disk i.val = some i) ∧ k ≤ pM3 C (sM3Init C) := fun π => exPolM
  cC(C) (sM3Init C) (sM3Step C hM) (IM3 C hM) (fun t => (∀ j, t.ram j = none) ∧ ∀ i : FR C, t.disk i.val = some i) (mM3
 C) (pM3 C) (invM3_init C hM π) (fun st s hinv hnone => by {
 have hs := sM3Spec C hM st s hinv; unfold M3OK at hs; rwa [hnone] at hs }) (fun st s a st' hinv hsome => (by {
 have hs := sM3Spec C hM st s hinv; unfold M3OK at hs; rwa [hsome] at hs })); refine ⟨p, fun π => cCho (cSpe (z0 π)),
 fun π => ?_, fun π => ?_⟩;
 { have hsp := cSpe (cSpe (cSpe (z0 π))); exact ⟨cCho (z0 π), cCho (cSpe (cSpe (z0 π))), hsp.1, hsp.2.1⟩ };
 { exact (cSpe (cSpe (cSpe (z0 π)))).2.2 } }
/-! ### Comparison Upper Bound Summary (`sorting_io_ub`) -/
private theorem r1AddDiv3 (n : ℕ) (hn : 1 ≤ n) : ((n + 1 : ℝ) / n) ^ n ≤ 3 := by {
 have z1 : (0 : ℝ) < n := cPos' hn;
 rw [show ((n + 1 : ℝ) / n) ^ n = (1 / (n : ℝ) + 1) ^ n by congr 1; field_simp; ring, add_pow]; have z3 : ∀ m : ℕ, 2 ^
  (m - 1) ≤ m.factorial := fun m => (by {
 induction m with | zero => simp | succ m ih => {
 rcases eq_or_ne m 0 with rfl | hm; { simp }; {
 have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := (by rw [← pow_succ', show (m - 1) + 1 = m by omega]); rw [factorial_succ];
 exact (hpow ▸ nMMR (2 ^ (m - 1)) (om : 2 ≤ m + 1)).trans (nMML _ ih) } }  }); have z2 : ∀ j ∈ range (n + 1), (1 / (n :
 ℝ)) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) ≤ if j = 0 then 1 else (1 / 2 : ℝ) ^ (j - 1) := fun j _ => (by {
 rcases eq_or_ne j 0 with rfl | hj0; { simp }; sO [hj0, ↓reduceIte, one_pow, mul_one, one_div]; have z7 : (n.choose j :
 ℝ) * (2 : ℝ) ^ (j - 1) ≤ (n : ℝ) ^ j := (by emc ((nMML _ (z3 j)).trans
 (by { rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n j }))); rw [inv_pow,
 inv_pow, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos z1 j), mul_comm, ← div_eq_mul_inv,
 le_div_iff₀ (pow_pos (by nN) _)]; exact z7 });
 have z4 : ∀ m : ℕ, ∑ i ∈ range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := fun m =>
  by { induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring };
 have z6 := sum_le_sum z2; rw [show (∑ j ∈ range (n + 1), (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1))) = 1 + ∑ i
 ∈ range n, (1 / 2 : ℝ) ^ i by {
 rw [Finset.sum_range_succ']; sO [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; ring },
 z4 n] at z6; lO [z6, (pz : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)] }
private theorem nPowLe3Fac (n : ℕ) : (n : ℝ) ^ n ≤ (3 : ℝ) ^ n * (n.factorial : ℝ) := by induction n with
 | zero => simp | succ n ih => { rcases eq_or_ne n 0 with rfl | hn; nN; {
 have hn1 : 1 ≤ n := one_le_iff_ne_zero.mpr hn; have z0 := r1AddDiv3 n hn1; rw [div_pow] at z0; have z1 : ((n + 1 : ℝ) ^
 n) ≤ 3 * (n : ℝ) ^ n := (div_le_iff₀ (pow_pos (cPos' hn1) n)).mp z0; push_cast; rw [show ((n + 1 : ℝ) ^ (n + 1)) = (n +
 1 : ℝ) * (n + 1 : ℝ) ^ n by ring, factorial_succ, cast_mul, cast_add, cast_one]; exact ((mlml z1 pz).trans (mlml (mlml
 ih (by nN)) pz)).trans_eq (by ring) } }
private theorem ch3Pow (n k : ℕ) (hk : 1 ≤ k) : (n.choose k : ℝ) ≤ (3 * (n : ℝ) / k) ^ k := by {
 have h1 : (n.choose k * k.factorial : ℝ) ≤ (n : ℝ) ^ k :=
  (by emc (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k));
 have h2 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (n.choose k * k.factorial : ℝ) := (mlml (nPowLe3Fac k)
  pz).trans_eq (by ring); rw [div_pow, le_div_iff₀ (pow_pos (cPos' hk) k), mul_pow]; exact h2.trans (mlml h1 pz) }
private theorem chAddM {k1 a1 k2 a2 : ℕ} (h1 : k1 ≤ a1) (h2 : k2 ≤ a2) : (k1 + k2).choose k1 ≤ (a1 + a2).choose a1 :=
  by {
 have z0 : ∀ d, (k1 + k2).choose k1 ≤ (k1 + d + k2).choose (k1 + d) := fun d => (by {
 induction d with
 | zero => { simp }
 | succ d ih => { refine ih.trans ?_; rw [show k1 + (d + 1) + k2 = (k1 + d + k2) + 1 by omega, show k1 + (d + 1) = (k1
                  + d) + 1 by omega, Nat.choose_succ_succ]; omega }    }); have z1 : (a1 + k2).choose a1 ≤ (a1 +
 a2).choose a1 := choose_le_choose a1 om; have hst := z0 (a1 - k1); rw [show k1 + (a1 - k1) = a1 by omega] at hst;
 exact hst.trans z1 }
private theorem clogLe {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) : (clog b n : ℝ) ≤ 1 + log n / log b := by {
 have z0 : 1 ≤ clog b n := clog_pos om om; have z3 : b ^ (clog b n - 1) < n := (by {
 by_contra hge; have hle := (clog_le_iff_le_pow (om : 1 < b)).mpr (not_lt.mp hge); omega }); have z1 : (b : ℝ) ^ (clog b
 n - 1) < n := (by emc z3); have z2 : log ((b : ℝ) ^ (clog b n - 1)) < log n := log_lt_log pz z1;
 rw [log_pow, cast_sub z0, cast_one] at z2; have hlt := (lt_div_iff₀ (log_pos (by emc hb : (1 : ℝ) < b))).mpr z2;
 lO [hlt] }
private theorem sScGe (C : Config) : NB C ≤ sSc C := by
 unfold sortingScale; have hB : (0 : ℝ) < cB(C) := cPos' bP(C)
 have hm1 : 1 < pMB C := lt_add_of_pos_right 1 (div_pos (cPos' (bP(C).trans_le C.block_le)) hB)
 have z0 : (cM(C) : ℝ) < cN(C) := Nat.cast_lt.mpr C.memory_lt
 have hlt : pMB C < pNB C := add_lt_add_right (div_lt_div_of_pos_right z0 hB) 1
 have z1 : 1 ≤ lNB C / lMB C := (one_le_div (log_pos hm1)).mpr (lLeL (zero_lt_one.trans hm1) hlt.le); calc (NB C)
 _ ≤ NB C * (lNB C / lMB C) := le_mul_of_one_le_right pz z1
 _ = NB C * lNB C / lMB C := by ring
private theorem cDivRealLe {a b : ℕ} (z0 : 1 ≤ a) (hba : b ≤ a) (hb : 1 ≤ b) (N : ℕ) : ∀ x ≤ N, (cDiv x a : ℝ) ≤ (N :
  ℝ) / b + 1 := fun x hx => by
 have h1 : cDiv x a ≤ x / a + 1 := cDivLeDiv1 (a := x) z0; have h2 : x / a ≤ N / b := (Nat.div_le_div_left hba
 hb).trans (div_le_div_right hx); have hleR : (cDiv x a : ℝ) ≤ (N / b : ℕ) + 1 := (by {
 emc h1.trans (Nat.add_le_add_right h2 1) }); have hB : (0 : ℝ) < b := cPos' hb; have hdiv : ((N / b : ℕ) : ℝ) ≤ (N :
 ℝ) / b := (by rw [le_div_iff₀ hB]; emc div_mul_le_self N b); exact hleR.trans (add_le_add_left hdiv 1)
private theorem sorting_io_ub_m2 (C : Config) (hN : 4 ≤ cN(C)) (hM : 2 ≤ cM(C)) (hM2 : cM(C) = 2) (hB : (0 : ℝ) < cB(C))
 (z14 : NB C ≤ sSc C) (z12 : 0 < lMB C) (hNB1 : (1 : ℝ) ≤ NB C) : ∃ p cost, SortsAtCost C cC(C) p cost ∧ worst C cost ≤
 320 * sSc C := by {
 obtain ⟨p, cost, z11, hbd⟩ := sM2Sorts C hM; refine ⟨p, cost, z11, ?_⟩; unfold worst; rw [sup'_le_iff]; intro π _;
 have hc : (cost π : ℝ) ≤ (clog 2 cN(C) : ℝ) * (2 * cN(C)) + 8 * cN(C) := (by emc hbd π);
 have hclog := clogLe (b := 2) (n := cN(C)) (le_refl 2) om;
 have hB2 : (cB(C) : ℝ) ≤ 2 := (by emc C.block_le.trans hM2.le); have hB1 : (1 : ℝ) ≤ cB(C) := (by emc bP(C)); have hsqN
  : (cN(C) : ℝ) ≤ pNB C ^ 2 := (by {
 have h1 : (1 + (cN(C) : ℝ) / 2) ^ 2 = 1 + cN(C) + (cN(C) : ℝ) ^ 2 / 4 := (by ring);
 exact (by lO [h1, (pz : (0 : ℝ) ≤ (cN(C) : ℝ) ^ 2 / 4)] : (cN(C) : ℝ) ≤ (1 + (cN(C) : ℝ) / 2) ^ 2).trans (pLePL pz
  (by lO [div_le_div_of_nonneg_left (nCn cN(C)) hB hB2]) 2) });
 have z3 : log cN(C) ≤ 2 * lNB C := (by simpa [log_pow] using lLeL (cPos' om) hsqN); have hlogM_le : lMB C ≤ 2 * log 2
  := (by {
 have hMB : pMB C ≤ 4 := (by lO [div_le_div₀ (by nN) (by emc hM2.le : (cM(C) : ℝ) ≤ 2) one_pos hB1]);
 simpa [show (4 : ℝ) = 2 ^ 2 by nN, log_pow] using lLeL pz hMB }); have hN_le : (cN(C) : ℝ) ≤ 2 * NB C :=
  by { rw [mul_div_assoc', le_div_iff₀ hB]; exact (mlml hB2 (nCn _)).trans_eq (mul_comm _ _) }; have h1_le_rat : 2 ≤ log
  cN(C) / log 2 := (by {
 rw [le_div_iff₀ (log_pos (by nN)), show (2 : ℝ) * log 2 = log ((2 : ℝ) ^ 2) by rw [log_pow]; nN];
 exact lLeL (by nN) (by emc (om : 2 ^ 2 ≤ cN(C))) }); have z8 : (clog 2 cN(C) : ℝ) ≤ 6 * (lNB C / lMB C) := (by {
 have hlogN_nn : 0 ≤ lNB C := lNn (by lO [hNB1]); have hr : log cN(C) / log 2 ≤ 4 * (lNB C / lMB C) := (div_le_div₀ pz
 z3 (div_pos z12 (by nN : (0 : ℝ) < 2)) (by lO [hlogM_le])).trans_eq (by ring); lO [hclog, h1_le_rat, hr] });
 have hm' : (clog 2 cN(C) : ℝ) * (2 * cN(C)) ≤ 24 * sSc C := (mul_le_mul z8
  (by lO [hN_le] : (2 : ℝ) * cN(C) ≤ 2 * (2 * NB C)) pz (mul_nonneg (by nN) (div_nonneg (lNn (by lO [hNB1]))
  z12.le))).trans_eq (by unfold sortingScale; ring); unfold sortingScale at hm' z14 ⊢; lO [hc, hm', hN_le, z14] }
/-- Upper bound for external-memory comparison sorting (`O((N/B) log(1 + N/B) / log(1 + M/B))`):
there exists `hi > 0` and `N₀` (`hi = 320, N₀ = 4`) such that for every configuration with
`N₀ ≤ C.records` and `2 ≤ C.memory`, `(M/B)`-way merge sort achieves `worst C cost ≤ hi * sortingScale C`. -/
theorem sorting_io_ub : ∃ hi : ℝ, 0 < hi ∧ ∃ N₀ : ℕ, ∀ C : Config, N₀ ≤ cN(C) → 2 ≤ cM(C) → ∃ p cost, SortsAtCost C
 cC(C) p cost ∧ worst C cost ≤ hi * sSc C := by {
 refine ⟨320, (by nN), 4, fun C hN hM => ?_⟩; have hB : (0 : ℝ) < cB(C) := cPos' bP(C);
 have z14 : NB C ≤ sSc C := sScGe C;
 have hNB1 : (1 : ℝ) ≤ NB C := (one_le_div hB).mpr (by emc (C.block_le.trans C.memory_lt.le));
 have hm1 : 1 < pMB C := lt_add_of_pos_right 1 (div_pos (cPos' om) hB); have z12 : 0 < lMB C := log_pos hm1;
 by_cases hM2 : cM(C) = 2; { exact sorting_io_ub_m2 C hN hM hM2 hB z14 z12 hNB1 }; {
 have hM3 : 3 ≤ cM(C) := om; obtain ⟨p, cost, z11, hbd⟩ := sM3Sorts C hM3; refine ⟨p, cost, z11, ?_⟩; unfold worst;
 rw [sup'_le_iff]; intro π _; have z10 := b3Pos C hM3; have z5 : (0 : ℝ) < B3 C := cPos' z10; have z16 := k3Ge2 C;
 let b := B3 C; let k := K3 C; let rem := cN(C) - min cM(C) cN(C); let R := 1 + cDiv rem cM(C);
 have z6 : min cM(C) cN(C) = cM(C) := min_eq_left C.memory_lt.le; have hR_le_5 : (R : ℝ) ≤ 5 * NB C := (by {
 have hcd1 : (cDiv (cN(C) - cM(C)) cM(C) : ℝ) ≤ (((cN(C) - cM(C)) / cM(C) : ℕ) : ℝ) + 1 :=
  (by emc cDivLeDiv1 (a := cN(C) - cM(C)) (b := cM(C)) om); have z4 : (0 : ℝ) < cM(C) := pz;
 have hcd2 : (((cN(C) - cM(C)) / cM(C) : ℕ) : ℝ) ≤ (cN(C) : ℝ) / cM(C) - 1 :=
  (by rw [← div_self z4.ne', ← sub_div, ← cast_sub C.memory_lt.le, le_div_iff₀ z4]; emc div_mul_le_self _ _);
 have hdivB : (cN(C) : ℝ) / cM(C) ≤ NB C := div_le_div_of_nonneg_left (nCn _) hB (by emc C.block_le); dO [R, rem];
 rw [z6]; sO [cast_add, cast_one]; lO [hcd1, hcd2, hdivB, hNB1] });
 have z2 : pM3 C (sM3Init C) = cDiv cM(C) cB(C) + cDiv cM(C) cB(C) + 2 * cDiv (cN(C) - cM(C)) cB(C) + 2 * cDiv (cN(C) -
  cM(C)) cM(C) + 2 * (cN(C) / b) + 2 * (R + 1) + pBud k b cN(C) R + 2 * cDiv cN(C) cB(C) :=
  (by simp [pM3, sM3Init, z6, R, rem, b, k]); have h5b : (cB(C) : ℝ) ≤ 5 * (b : ℝ) := (by emc bLe5b3 C hM3);
 have hCB : (cN(C) : ℝ) = NB C * (cB(C) : ℝ) := (div_mul_cancel₀ _ hB.ne').symm;
 have z17 : (cN(C) : ℝ) / b ≤ 5 * NB C := (div_le_iff₀ z5).mpr ((hCB ▸ mlml h5b pz).trans_eq (by ring)); have z1 : pMB C
  ≤ (k : ℝ) ^ 3 := (by {
 dO [k]; unfold m3Fan; split_ifs with hlt; { have h3 : MB C < 3 := (div_lt_iff₀ hB).mpr (by emc hlt); nN; lO [h3] }; {
 have z15 : MB C < (cM(C) / cB(C) : ℕ) + 1 :=
  (div_lt_iff₀ hB).mpr (by emc ((Nat.lt_mul_div_succ cM(C) bP(C)).trans_le (mul_comm cB(C) _).le))
 have hq : 3 ≤ cM(C) / cB(C) := (le_div_iff_mul_le bP(C)).mpr om; set q := cM(C) / cB(C) - 1;
 have hqR : (2 : ℝ) ≤ q := (by emc (om : 2 ≤ q)); have h1q : pMB C < (q : ℝ) + 3 :=
  (by rw [show (cM(C) / cB(C) : ℕ) = q + 1 by omega, cast_add, cast_one] at z15; lO [z15]); have hq3 : (4 : ℝ) * q ≤ q ^
  3 := (by {
 have h4 : (4 : ℝ) ≤ q ^ 2 := (by nN : (4 : ℝ) = 2 ^ 2).trans_le (pLePL (by nN) hqR 2); rw [pow_succ];
 exact mlmr h4 pz }); lO [h1q, hq3, hqR] } }); have hlogN_nn : 0 ≤ lNB C := lNn (by lO [hNB1]); have z0 : (clog k R : ℝ)
  ≤ 1 + 9 * (lNB C / lMB C) := (by {
 by_cases hR2 : R < 2; { simp [show R = 1 by dsimp [R] at *; omega]; pzt }; {
 have hc1 := clogLe (b := k) (n := R) z16 om; have z13 : 0 < log k := log_pos (by emc z16); have z9 : (R : ℝ) ≤ pNB C ^
  3 := (by {
 have hx2 : NB C ≤ NB C ^ 2 := le_self_pow₀ hNB1 (by nN); have hx3 : NB C ≤ NB C ^ 3 := le_self_pow₀ hNB1 (by nN);
 have hexp : pNB C ^ 3 = 1 + 3 * NB C + 3 * NB C ^ 2 + NB C ^ 3 := (by ring); lO [hR_le_5, hNB1, hx2, hx3, hexp] });
 have h1 := lLeL (cPos' (by dsimp [R]; omega)) z9; have h2 := lLeL (by lO [hm1]) z1; rw [log_pow] at h1 h2;
 norm_num at h1 h2; have hrat : log (R : ℝ) / log (k : ℝ) ≤ 9 * (lNB C / lMB C) := (by {
 have hd1 : log (R : ℝ) / log (k : ℝ) ≤ (3 * lNB C) / log (k : ℝ) := div_le_div_of_nonneg_right h1 z13.le; have hd2 : (3
 * lNB C) / log (k : ℝ) ≤ (3 * lNB C) / (lMB C / 3) := div_le_div_of_nonneg_left (mul_nonneg (by nN) hlogN_nn) (div_pos
 z12 (by nN : (0 : ℝ) < 3)) (by lO [h2]); exact (hd1.trans hd2).trans_eq (by ring) }); lO [hc1, hrat] } });
 let hcd := cDivRealLe bP(C) (le_refl cB(C)) bP(C) cN(C); have hcdN := hcd cN(C) (le_refl _)
 have hcdM := hcd cM(C) C.memory_lt.le; have hcdRemB := hcd (cN(C) - cM(C)) om
 have hcdRemM := cDivRealLe om C.block_le bP(C) cN(C) (cN(C) - cM(C)) om
 have hNdivb : ((cN(C) / b : ℕ) : ℝ) ≤ 5 * NB C := ((le_div_iff₀ z5).mpr (by emc div_mul_le_self cN(C) b)).trans z17;
 have z7 : ((2 * cN(C) / b : ℕ) : ℝ) ≤ 10 * NB C := (by
  have hdiv_r : ((2 * cN(C) / b : ℕ) : ℝ) ≤ 2 * ((cN(C) : ℝ) / b) := (by
   rw [show 2 * ((cN(C) : ℝ) / b) = ((2 * cN(C) : ℕ) : ℝ) / b by { push_cast; ring }]
   exact (le_div_iff₀ z5).mpr (by emc div_mul_le_self (2 * cN(C)) b)); lO [hdiv_r, z17]); have hpbR : (pBud k b cN(C)
 R : ℝ) ≤ (clog k R : ℝ) * ((2 * cN(C) / b : ℕ) : ℝ) + 6 * R := (by emc pBudLe k b cN(C) z16 R (by dsimp [R]; omega));
 have hlog_mul_NB : (clog k R : ℝ) * ((2 * cN(C) / b : ℕ) : ℝ) ≤ 100 * sSc C := (by {
 have h1 := mul_le_mul z0 z7 (nCn _) (add_nonneg zero_le_one (mul_nonneg (by nN) (div_nonneg hlogN_nn z12.le)));
 have h2 : (1 + 9 * (lNB C / lMB C)) * (10 * NB C) = 10 * NB C + 90 * sSc C := (by unfold sortingScale; ring);
 lO [h1, h2, z14] }); have z18 : (pM3 C (sM3Init C) : ℝ) ≤ 320 * sSc C := (by {
 rw [z2]; push_cast; lO [hcdN, hcdM, hcdRemB, hcdRemM, hNdivb, hR_le_5, hpbR, hlog_mul_NB, hNB1, z14] });
 exact (by emc hbd π : (cost π : ℝ) ≤ pM3 C (sM3Init C)).trans z18 } }
/-! ## Section 3: Comparison & Rank-Aware Permuting Lower Bounds (`sorting_io_bounds`) -/
private def HBlock (C : Config) (g : PermR C) : Prop := ∀ i : FR C, (g i).val / cB(C) = i.val / cB(C)
private def S0Block (C : Config) (π : PermR C) : Prop := ∀ i j : FR C, i.val / cB(C) = j.val / cB(C) → i < j → π i < π j
private theorem rtZeroId {C : Config} {π : PermR C} {Obs : Type*} {obs : (FM C → Option (FR C)) → Obs}
 {p : Policy C Obs} {cost : PermR C → ℕ} (hs : SortsAtCost C obs p cost) (hc0 : cost π = 0) : π = 1 := by {
 obtain ⟨fuel, t, z1, _, z0⟩ := hs π; rw [hc0] at z1; have hd := (execute_legal obs p fuel z1).disk_eq_of_zero; ext i;
 sO [Perm.coe_one, id_eq]; have h2 := z0 i; have h3 : (file C π).disk i.val = some (π i) := (by simp [file, i.isLt]);
 rw [hd, h3] at h2; exact cVal (oInj h2) }
private theorem smNAvgLb {Obs : Type*} (C : Config) (obs : (FM C → Option (FR C)) → Obs) (p : Policy C Obs) (z8 : PermR
 C → ℕ) (hs : SortsAtCost C obs p z8) (hN : 16 ≤ cN(C)) (_hM : 2 ≤ cM(C)) (hlt : cN(C) < 32 * cB(C)) : (1 / 400 : ℝ) *
 sSc C ≤ average C z8 := by {
 have hcard : 2 ≤ Fintype.card (PermR C) :=
  (by { rw [card_perm, card_fin]; exact Nat.le_trans (by nN) (Nat.factorial_le (om : 2 ≤ cN(C))) }); have z7 :
  Fintype.card (PermR C) ≤ 2 * ∑ π : PermR C, z8 π := (by {
 have z3 : ∑ _π ∈ univ.erase (1 : PermR C), 1 ≤ ∑ π : PermR C, z8 π := (sum_le_sum fun π hπ =>
  by { by_contra h0; exact Finset.ne_of_mem_erase hπ (rtZeroId hs om) }).trans (sum_le_univ_sum_of_nonneg fun _ => nZl
  _); rw [sum_const, Finset.card_erase_of_mem (mUv _), card_univ, smul_eq_mul, mul_one] at z3; omega }); have havg : (1
 / 2 : ℝ) ≤ average C z8 := (by {
 unfold average; rw [le_div_iff₀ (cPos' (om : 0 < Fintype.card (PermR C)))];
 have hsumR : (Fintype.card (PermR C) : ℝ) ≤ 2 * ∑ π, (z8 π : ℝ) := (by emc z7); lO [hsumR] }); have hS_lt : sSc C ≤ 192
  := (by {
 unfold sortingScale; have hB : (0 : ℝ) < cB(C) := cPos' bP(C);
 have hNB : NB C < 32 := (div_lt_iff₀ hB).mpr (by emc hlt);
 have hM_ge : 1 ≤ MB C := (one_le_div hB).mpr (by emc C.block_le); have z1 : lNB C ≤ 6 * log 2 :=
  (by sA [log_pow, Nat.cast_ofNat] using lLeL (pz : (0 : ℝ) < pNB C) (by lO [hNB] : pNB C ≤ (2 : ℝ) ^ 6));
 exact (div_le_div₀ pz (mul_le_mul hNB.le z1 (lNn (le_add_of_nonneg_right (div_nonneg (nCn cN(C)) hB.le))) pz) (log_pos
  (by nN : (1 : ℝ) < 2)) (lLeL (by nN) (by lO [hM_ge] : (2 : ℝ) ≤ pMB C))).trans_eq (by field_simp; nN) });
 lO [havg, hS_lt] }
private theorem chMulCh {r1 a1 r2 a2 : ℕ} : r1.choose a1 * r2.choose a2 ≤ (r1 + r2).choose (a1 + a2) := by {
 induction r2 generalizing a2 with
 | zero => { cases a2 <;> simp } | succ r2 ih => {
 cases a2 with
 | zero => { sO [choose_zero_right, mul_one, nAdd0]; exact choose_le_choose a1 om }
 | succ a2 => { rw [Nat.choose_succ_succ r2 a2, mul_add, show r1 + (r2 + 1) = (r1 + r2) + 1 by omega, show a1 + (a2 +
                1) = (a1 + a2) + 1 by omega, Nat.choose_succ_succ (r1 + r2) (a1 + a2)]; exact Nat.add_le_add ih
                 ih }    }   }
private theorem ch2Pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by {
 have hk : k ∈ range (n + 1) ∨ n < k := le_or_gt k n |>.imp Finset.mem_range_succ_iff.mpr id; rcases hk with hmem | hgt;
 {
 exact (Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => nZl _) hmem).trans (by {
 rw [Nat.sum_range_choose] }) }; { rw [Nat.choose_eq_zero_of_lt hgt]; exact nZl _ } }
private theorem prodChLe {β : Type*} [DecidableEq β] (G : Finset β) (r a : β → ℕ) : ∏ g ∈ G, (r g).choose (a g) ≤ (∑ g ∈
 G, r g).choose (∑ g ∈ G, a g) := by classical {
 induction G using Finset.induction with
 | empty => { simp }
 | @insert g G hg ih => { rw [prod_insert hg, sum_insert hg, sum_insert hg]; exact (nMML _ ih).trans chMulCh }    }
private theorem multLe {β : Type*} [DecidableEq β] (G : Finset β) (k a : β → ℕ) (hle : ∀ g ∈ G, k g ≤ a g) : (∑ g ∈ G, k
 g).factorial * ∏ g ∈ G, (a g).factorial ≤ (∑ g ∈ G, a g).factorial * ∏ g ∈ G, (k g).factorial := by classical {
 induction G using Finset.induction with
 | empty => { simp } | @insert g G hg ih => {
 rw [sum_insert hg, sum_insert hg, prod_insert hg, prod_insert hg]; have hgg : k g ≤ a g := hle g (mem_insert_self _ _);
 have z0 : ∑ h ∈ G, k h ≤ ∑ h ∈ G, a h := sum_le_sum fun h hh => hle h (mem_insert_of_mem hh);
 have hih := ih fun h hh => hle h (mem_insert_of_mem hh); set K := ∑ h ∈ G, k h; set A := ∑ h ∈ G, a h;
 have z2 := choose_mul_factorial_mul_factorial (Nat.le_add_right (k g) K);
 have z1 := choose_mul_factorial_mul_factorial (Nat.le_add_right (a g) A); rw [add_sub_cancel_left] at z2 z1; have z4 :
  (k g + K).factorial * ((a g).factorial * A.factorial) ≤ (a g + A).factorial * ((k g).factorial * K.factorial) := (by {
 have h1 : (k g + K).factorial * ((a g).factorial * A.factorial) = (k g + K).choose (k g) * ((k g).factorial *
  K.factorial * (a g).factorial * A.factorial) := (by rw [← z2]; ring); exact (h1.le.trans (nMMR _ (chAddM hgg
 z0))).trans_eq (by rw [← z1]; ring) }); have z3 : (k g + K).factorial * ((a g).factorial * ∏ h ∈ G, (a h).factorial) *
  (K.factorial * A.factorial) ≤ ((a g + A).factorial * ((k g).factorial * ∏ h ∈ G, (k h).factorial)) * (K.factorial *
 A.factorial) := (by {
 have h1 : (k g + K).factorial * ((a g).factorial * ∏ h ∈ G, (a h).factorial) * (K.factorial * A.factorial) = (k g +
  K).factorial * ((a g).factorial * A.factorial) * (K.factorial * ∏ h ∈ G, (a h).factorial) := (by ring);
 exact (h1.le.trans (Nat.mul_le_mul z4 hih)).trans_eq (by ring) }); exact Nat.le_of_mul_le_mul_right z3 (Nat.mul_pos
 (factorial_pos K) (factorial_pos A)) }   }
private def bAsgn (C : Config) (π : PermR C) (x : FR C) : ℕ := (π⁻¹ x).val / cB(C)
private def bList (C : Config) (f : FR C → ℕ) (b : ℕ) : List (FR C) := (finR C).filter (fun x => decide (f x = b))
private theorem bLEq (C : Config) (π : PermR C) (b : ℕ) : (bList C (bAsgn C π) b).length = (univ.filter (fun j : FR C =>
  j.val / cB(C) = b)).card := by {
 unfold bList bAsgn; rw [← List.toFinset_card_of_nodup ((nodup_finRange _).filter _),
  show ((finR C).filter fun x => decide ((π⁻¹ x).val / cB(C) = b)).toFinset = univ.filter (fun x : FR C =>
   (π⁻¹ x).val / cB(C) = b) by ext x; simp]; exact card_bij (fun x _ => π⁻¹ x) (fun x hx => (by simpa using hx)) (fun _
 _ _ _ h => π.symm.injective h) (fun j hj => ⟨π j, (by simpa using hj), (by simp)⟩)  }
private theorem bLLt (C : Config) (π : PermR C) (i : FR C) : i.val % cB(C) < (bList C (bAsgn C π) (i.val /
  cB(C))).length := by {
 rw [bLEq]; have z1 : ((range (i.val % cB(C) + 1)).image (fun o => cB(C) * (i.val / cB(C)) + o)) ⊆ (univ.filter (fun j :
 FR C => j.val / cB(C) = i.val / cB(C))).image Fin.val := fun d hd => (by {
 sO [mem_image, mem_range] at hd; rcases hd with ⟨o, ho, rfl⟩;
 have hlt : cB(C) * (i.val / cB(C)) + o < cN(C) := (by have := div_add_mod i.val cB(C); have := i.isLt; omega);
 refine mImpr ⟨⟨cB(C) * (i.val / cB(C)) + o, hlt⟩, mfmpr ⟨mUv _, ?_⟩, rfl⟩;
 change (cB(C) * (i.val / cB(C)) + o) / cB(C) = i.val / cB(C); have hm := mod_lt i.val bP(C);
 rw [Nat.add_comm (cB(C) * (i.val / cB(C))) o, add_mul_div_left _ _ bP(C), div_eq_of_lt om, nZAdd] }); have z0 := (cLeC
 z1).trans card_image_le; rw [card_image_of_injective _ (fun _ _ h => om), card_range] at z0; omega }
private noncomputable def sBF (C : Config) (π : PermR C) (i : FR C) : FR C := (bList C (bAsgn C π) (i.val /
  cB(C)))[i.val % cB(C)]'(bLLt C π i)
private theorem sBFInj (C : Config) (π : PermR C) : Injective (sBF C π) := by
 intro i j h; have hb : ∀ k : FR C, bAsgn C π (sBF C π k) = k.val / cB(C) := fun k =>
 of_decide_eq_true (List.mem_filter.mp (getElem_mem (bLLt C π k))).2;
 have z1 : i.val / cB(C) = j.val / cB(C) := (by rw [← hb i, h, hb j]); have z0 : (bList C (bAsgn C π) (i.val /
 cB(C))).Nodup := (nodup_finRange _).filter _; have z3 : (bList C (bAsgn C π) (i.val / cB(C)))[i.val % cB(C)]'(bLLt C
 π i) = (bList C (bAsgn C π) (i.val / cB(C)))[j.val % cB(C)]'(by rw [z1]; exact bLLt C π j) := (by {
 simpa [sBF, z1] using h }); have z2 : i.val % cB(C) = j.val % cB(C) := (z0.getElem_inj_iff (hi := bLLt C π i)
 (hj := by { rw [z1]; exact bLLt C π j })).mp z3; have d1 := div_add_mod i.val cB(C);
 have d2 := div_add_mod j.val cB(C); exact Fin.ext (by rw [← d1, ← d2, z1, z2])
private noncomputable def sBP (C : Config) (π : PermR C) : PermR C := ofBijective (sBF C
  π) ((bijective_iff_injective_and_card _).mpr ⟨sBFInj C π, rfl⟩)
private theorem sBPMemS0 (C : Config) (π : PermR C) : S0Block C (sBP C π) := by {
 intro i j hdiv hlt; have z0 : i.val % cB(C) < j.val % cB(C) := (by {
 have d1 := div_add_mod i.val cB(C); have d2 := div_add_mod j.val cB(C); have h1 : i.val < j.val := hlt;
 rw [← d1, ← d2, hdiv] at h1; omega }); have hpw : (bList C (bAsgn C π) (i.val / cB(C))).Pairwise (· < ·) := (by {
 apply List.Pairwise.filter; rw [pairwise_iff_getElem]; intro _ _ _ _ hab; simpa using hab }); simpa [sBP, sBF,
 hdiv] using pairwise_iff_getElem.mp hpw (i.val % cB(C)) (j.val % cB(C)) (bLLt C π i) (by {
 rw [hdiv]; exact bLLt C π j }) z0 }
private theorem bASBP (C : Config) (π : PermR C) : bAsgn C (sBP C π) = bAsgn C π := by {
 ext x; set j := (sBP C π)⁻¹ x; have hx : sBP C π j = x := apply_symm_apply _ x;
 have hm := of_decide_eq_true (List.mem_filter.mp (getElem_mem (bLLt C π j))).2;
 change bAsgn C π (sBF C π j) = j.val / cB(C) at hm; rw [show sBF C π j = sBP C π j from rfl, hx] at hm; exact hm.symm }
private theorem sBPCgr (C : Config) {π₁ π₂ : PermR C} (h : bAsgn C π₁ = bAsgn C π₂) : sBP C π₁ = sBP C π₂ := by
 ext i; simp [sBP, sBF, h]
private theorem facHBlk (C : Config) (π : PermR C) : HBlock C ((sBP C π)⁻¹ * π) := fun i => by
 have heq : bAsgn C (sBP C π) (π i) = bAsgn C π (π i) := congrFun (bASBP C π) (π i); simpa [bAsgn,
 Perm.mul_apply] using heq
private theorem S0Coset (C : Config) : letI := Classical.decPred (HBlock C); let S0 := univ.image (sBP C);
  let H := univ.filter (fun g : PermR C => HBlock C g); InjOn (fun x : PermR C × (PermR C) => x.1 * x.2) (S0 ×ˢ
  H : Finset _) ∧ univ ⊆ (S0 ×ˢ H).image (fun x => x.1 * x.2) ∧ (∀ π₀ ∈ S0, S0Block C π₀) := by classical {
 refine ⟨?_, ?_, fun π₀ h => ?_⟩; {
 intro ⟨π₁, g₁⟩ h1 ⟨π₂, g₂⟩ h2 heq;
 sO [coe_product, Set.mem_prod, mem_coe, mem_image, mUv, true_and, mem_filter] at h1 h2; obtain ⟨⟨p₁, rfl⟩, hg₁⟩ := h1;
 obtain ⟨⟨p₂, rfl⟩, hg₂⟩ := h2; have hba : bAsgn C p₁ = bAsgn C p₂ := (by {
 have z0 : ∀ p g, HBlock C g → ∀ x, bAsgn C (sBP C p * g) x = bAsgn C p x := fun p g hg x => (by {
 have z1 : g ((sBP C p * g)⁻¹ x) = (sBP C p)⁻¹ x := (by simp [Perm.mul_apply, mul_inv_rev]); change ((sBP C p * g)⁻¹
 x).val / cB(C) = bAsgn C p x; rw [← congrFun (bASBP C p) x]; sO [bAsgn]; rw [← z1]; exact (hg _).symm }); ext x;
 dsimp only at heq; rw [← z0 p₁ g₁ hg₁ x, ← z0 p₂ g₂ hg₂ x, heq] }); have hsp := sBPCgr C hba; rw [hsp] at heq ⊢;
 exact Prod.ext rfl (mul_left_cancel heq) }; {
 intro π _; exact mImpr ⟨(sBP C π, (sBP C π)⁻¹ * π), mem_product.mpr ⟨mImpr ⟨π, mUv _, rfl⟩, mfmpr ⟨mUv _, facHBlk C
 π⟩⟩, (by simp)⟩ }; { obtain ⟨p, _, rfl⟩ := mImp h; exact sBPMemS0 C p } }
private theorem S0CardGe (C : Config) : ((cN(C) : ℝ) / (3 * cB(C))) ^ cN(C) ≤ ((univ.image (sBP C)).card : ℝ)
 := by classical {
 let S0 := univ.image (sBP C); let H := univ.filter (fun g : PermR C => HBlock C g); obtain ⟨z6, z2, _⟩ := S0Coset C;
 have z0 : Fintype.card (PermR C) ≤ S0.card * H.card := (cLeC z2).trans ((card_image_of_injOn z6).trans (card_product S0
  H)).le; have z3 : H.card ≤ cB(C) ^ cN(C) := (by {
 have z5 : InjOn (fun (g : PermR C) (i : FR C) => (⟨(g i).val % cB(C), mod_lt _ (bPos C)⟩ : Fin cB(C))) (H : Set _) :=
  fun g₁ hg₁ g₂ hg₂ h => (by {
 sO [Finset.coe_filter, mUv, true_and, Set.mem_ofPred_eq, H] at hg₁ hg₂; ext i; have hd := cA (fun f => (f i).val) h;
 dsimp only at hd; rw [← div_add_mod (g₁ i).val cB(C), ← div_add_mod (g₂ i).val cB(C), hg₁ i, hg₂ i, hd] });
 exact (card_image_of_injOn z5).symm.le.trans ((card_le_univ _).trans (by simp [card_fin])) }); have z4 :
  (cN(C).factorial : ℝ) ≤ (S0.card : ℝ) * (cB(C) : ℝ) ^ cN(C) := (by {
 have h1 := z0.trans (nMML _ z3); rw [card_perm, card_fin] at h1; emc h1 });
 have z1 : (0 : ℝ) < (3 * (cB(C) : ℝ)) ^ cN(C) := (by have := (bPos C); pzt); rw [div_pow, div_le_iff₀ z1];
 exact ((nPowLe3Fac cN(C)).trans (mlml z4 pz)).trans_eq (by ring) }
/-! ### Block-Equivalence Potential (`mF` & `φB`) -/
private def mSt {C : Config} {α β : Type*} (f : α → β) (s : Stores C α) : Stores C β := ⟨fun j => (s.ram j).map f, fun d
  => (s.disk d).map f⟩
private theorem mStPerf {C : Config} {α β : Type*} (f : α → β) (a : Action C) (s : Stores C α) : mSt f (a.perform s) =
  a.perform (mSt f s) := by cases a with
 | rearrange src => { sO [mSt, Action.perform]; congr 1; funext j; cases src j <;> rfl }
 | input w erase => {
 sO [mSt, Action.perform]; congr 1; {
 funext j; by_cases hj : ∃ i, w.ram i = j; { obtain ⟨i, rfl⟩ := hj; simp [w.ram.injective.extend_apply] };
 { rw [extAp _ _ _ hj, extAp _ _ _ hj] } }; {
 funext d; by_cases hd : ∃ i, w.address i = d;
 { obtain ⟨i, rfl⟩ := hd; sO [w.address_injective.extend_apply]; cases erase <;> simp };
 { rw [extAp _ _ _ hd, extAp _ _ _ hd] } } }
 | output w erase => {
 sO [mSt, Action.perform]; congr 1; {
 funext j; by_cases hj : ∃ i, w.ram i = j;
 { obtain ⟨i, rfl⟩ := hj; sO [w.ram.injective.extend_apply]; cases erase <;> simp };
 { rw [extAp _ _ _ hj, extAp _ _ _ hj] } }; {
 funext d; by_cases hd : ∃ i, w.address i = d; { obtain ⟨i, rfl⟩ := hd; simp [w.address_injective.extend_apply] };
 { rw [extAp _ _ _ hd, extAp _ _ _ hd] } } }
private def bSlots {α : Type*} (B : ℕ) (disk : ℕ → Option α) (b : ℕ) : Finset ℕ := ((range B).image (fun o => b * B +
  o)).filter (fun d => (disk d).isSome)
private theorem mBSlots {α : Type*} {B : ℕ} (hB : 1 ≤ B) (disk : ℕ → Option α) (b d : ℕ) : d ∈ bSlots B disk b ↔ d / B =
 b ∧ (disk d).isSome := by {
 sO [bSlots, mem_filter, mem_image, mem_range]; constructor; {
 rintro ⟨⟨o, ho, rfl⟩, hs⟩; refine ⟨?_, hs⟩;
 rw [Nat.add_comm (b * B) o, Nat.add_mul_div_right _ _ hB, div_eq_of_lt ho, nZAdd] };
 { rintro ⟨rfl, hs⟩; exact ⟨⟨d % B, mod_lt d hB, by { simpa [mul_comm] using div_add_mod d B }⟩, hs⟩ } }
private theorem bSlotsCard {α : Type*} (B : ℕ) (disk : ℕ → Option α) (b : ℕ) : (bSlots B disk b).card ≤ B :=
  (card_filter_le _ _).trans (card_image_le.trans (by simp))
private def wA {C : Config} (w : Window C) : Finset ℕ := univ.image w.address
private theorem wADiv {C : Config} (w : Window C) {d : ℕ} (hd : d ∈ wA w) : d / cB(C) = w.base / cB(C) ∨ d / cB(C) =
 w.base / cB(C) + 1 := by {
 sO [wA, mem_image, mUv, true_and] at hd; rcases hd with ⟨i, rfl⟩; have hm := Window.address_mem w i;
 have h1 : w.base / cB(C) ≤ w.address i / cB(C) := div_le_div_right hm.1; have h2 : w.address i / cB(C) ≤ (w.base +
 cB(C)) / cB(C) := div_le_div_right hm.2.le; have h3 : (w.base + cB(C)) / cB(C) = w.base / cB(C) + 1 := (by {
 rw [show w.base + cB(C) = w.base + 1 * cB(C) by ring, Nat.add_mul_div_right _ _ bP(C)] }); omega }
private theorem prodFibDvd {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) : (∏ y ∈ S.image f, (S.filter (fun x
 => f x = y)).card.factorial) ∣ S.card.factorial := by classical {
 have z2 : ∀ T : Finset β, (∏ y ∈ T, (S.filter (fun x => f x = y)).card.factorial) ∣ (S.filter (fun x => f x ∈
 T)).card.factorial := fun T => (by {
  induction T using Finset.induction with
  | empty => { simp }
  | @insert y T hy ih => {
   rw [prod_insert hy]; have z1 : Disjoint (S.filter fun x => f x = y) (S.filter fun x => f x ∈
                           T) := disjoint_filter.mpr fun _ _ hxy hxT => hy (hxy ▸ hxT); have z0 : S.filter (fun x => f x
                           ∈ insert y T) = (S.filter fun x => f x = y) ∪ (S.filter fun x => f x ∈ T) := by {
 ext x; sO [mem_filter, mem_union, mem_insert, and_or_left] }; rw [z0, card_union_of_disjoint z1];
                           exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add _
                          _) }   });
 have z3 : S.filter (fun x => f x ∈ S.image f) = S := filter_true_of_mem fun x hx => mIof f hx; have hg := z2 (S.image
 f); rwa [z3] at hg }
private noncomputable def fProd (S : Finset ℕ) (gen : ℕ → ℕ) : ℝ := ∏ g ∈ S.image gen, ((S.filter fun d => gen d =
  g).card.factorial : ℝ)
private theorem fPPos (S : Finset ℕ) (gen : ℕ → ℕ) : 0 < fProd S gen := Finset.prod_pos fun _ _ => cPos' (factorial_pos
  _)
private theorem fPSup {S : Finset ℕ} {gen : ℕ → ℕ} {G : Finset ℕ} (z0 : S.image gen ⊆ G) : ∏ g ∈ G, ((S.filter fun d =>
 gen d = g).card.factorial : ℝ) = fProd S gen := by {
 rw [← prod_sdiff z0, prod_eq_one, one_mul]; rfl; intro g hg; have he : S.filter (fun d => gen d =
 g) = ∅ := filter_eq_empty_iff.mpr fun d hd heq => (mSmp hg).2 (mImpr ⟨d, hd, heq⟩); simp [he] }
private theorem sumFiltCard (S : Finset ℕ) (gen : ℕ → ℕ) {G : Finset ℕ} (z0 : S.image gen ⊆ G) : ∑ g ∈ G, (S.filter fun
 d => gen d = g).card = S.card := by {
 rw [← Finset.card_biUnion (fun _ _ _ _ hab => disjoint_filter.mpr fun _ _ ha hb => hab (ha.symm.trans hb))]; congr 1;
 ext d; sO [mem_biUnion, mem_filter]; exact ⟨fun ⟨_, _, hd, _⟩ => hd, fun hd => ⟨gen d, z0 (mIof gen hd), hd, rfl⟩⟩ }
private noncomputable def mF (S : Finset ℕ) (gen : ℕ → ℕ) : ℝ := (S.card.factorial : ℝ) / fProd S gen
private theorem le1mF (S : Finset ℕ) (gen : ℕ → ℕ) : 1 ≤ mF S gen := by {
 unfold mF; rw [one_le_div (fPPos S gen)];
 have h1 : (∏ y ∈ S.image gen, (S.filter fun x => gen x = y).card.factorial) ≤ S.card.factorial := Nat.le_of_dvd
  (factorial_pos _) (prodFibDvd S gen); have h2 : ((∏ y ∈ S.image gen, (S.filter fun x => gen x = y).card.factorial : ℕ)
 : ℝ) ≤ S.card.factorial := (by emc h1); simpa [fProd, cast_prod] using h2 }
private theorem mFCgr {S₁ S₂ : Finset ℕ} {g₁ g₂ : ℕ → ℕ} (hS : S₁ = S₂) (hg : ∀ d ∈ S₁, g₁ d = g₂ d) : mF S₁ g₁ = mF S₂
 g₂ := by {
 subst hS; unfold mF fProd; rw [image_congr hg]; congr 1; refine prod_congr rfl fun g _ => ?_; congr 1; congr 1;
 exact cA Finset.card (filter_congr fun d hd => (by rw [hg d hd])) }
private theorem mFSub {K S : Finset ℕ} (gen : ℕ → ℕ) (hKS : K ⊆ S) : mF K gen ≤ mF S gen := by classical {
 unfold mF; rw [div_le_div_iff₀ (fPPos K gen) (fPPos S gen)]; rw [← fPSup (image_subset_image hKS : K.image gen ⊆
 S.image gen), ← fPSup (le_refl _)]; have z0 := multLe (S.image gen) (fun g => (K.filter fun d => gen d = g).card) (fun
 g => (S.filter fun d => gen d = g).card) (fun g _ => cLeC (filter_subset_filter _ hKS));
 rw [sumFiltCard K gen (image_subset_image hKS), sumFiltCard S gen (le_refl _)] at z0; simpa [fProd,
 cast_prod] using (by emc z0 : (K.card.factorial : ℝ) * ∏ g ∈ S.image gen, ((S.filter fun d => gen d = g).card.factorial
 : ℝ) ≤ (S.card.factorial : ℝ) * ∏ g ∈ S.image gen, ((K.filter fun d => gen d = g).card.factorial : ℝ)) }
private theorem mFDisj {K W S : Finset ℕ} (gen : ℕ → ℕ) (z7 : Disjoint K W) (hKW : K ∪ W = S) : mF W gen * mF K gen ≤ mF
 S gen := by classical {
 have z2 := fPPos S gen; have z3 := fPPos K gen; have z4 := fPPos W gen; have hKS : K ⊆ S := hKW ▸ subset_union_left;
 have hWS : W ⊆ S := hKW ▸ subset_union_right; have z6 : ∏ g ∈ S.image gen, ((S.filter fun d => gen d = g).card).choose
  ((W.filter fun d => gen d = g).card) ≤ S.card.choose W.card := (by {
 simpa [sumFiltCard S gen (le_refl _), sumFiltCard W gen (image_subset_image hWS)] using prodChLe (S.image gen) (fun g
  => (S.filter fun d => gen d = g).card) (fun g => (W.filter fun d => gen d = g).card) }); have z0 : fProd S gen = fProd
  K gen * fProd W gen * ∏ g ∈ S.image gen, (((S.filter fun d => gen d = g).card).choose ((W.filter fun d => gen d =
 g).card) : ℝ) := (by {
 rw [fProd, ← fPSup (image_subset_image hKS), ← fPSup (image_subset_image hWS), ← prod_mul_distrib, ← prod_mul_distrib];
 refine prod_congr rfl fun g _ => ?_; have z1 : (K.filter fun d => gen d = g).card + (W.filter fun d => gen d = g).card
  = (S.filter fun d => gen d = g).card := (by {
 rw [← card_union_of_disjoint (disjoint_left.mpr fun x hx hy => disjoint_left.mp z7 (mfmp hx).1 (mfmp hy).1)]; congr 1;
 ext d; sO [← hKW, mem_filter, mem_union]; exact ⟨fun h => h.elim (fun ⟨hk, hg⟩ => ⟨Or.inl hk, hg⟩) (fun ⟨hw, hg⟩ =>
 ⟨Or.inr hw, hg⟩), fun ⟨h, hg⟩ => h.elim (fun hk => Or.inl ⟨hk, hg⟩) (fun hw => Or.inr ⟨hw, hg⟩)⟩ });
 have hid := choose_mul_factorial_mul_factorial (show (W.filter fun d => gen d = g).card ≤ (S.filter fun d => gen d =
  g).card from cLeC (filter_subset_filter _ hWS)); rw [← z1, add_sub_cancel_right] at hid;
 emc (by { rw [← z1, ← hid]; ring  }: (S.filter fun d => gen d = g).card.factorial = (K.filter fun d => gen d =
  g).card.factorial * (W.filter fun d => gen d = g).card.factorial * (S.filter fun d => gen d = g).card.choose (W.filter
  fun d => gen d = g).card) }); have z8 := choose_mul_factorial_mul_factorial (cLeC hWS);
 rw [show S.card - W.card =
 K.card by { have := card_union_of_disjoint z7; rw [hKW] at this; omega }] at z8; unfold mF; rw [div_mul_div_comm,
 div_le_iff₀ (mul_pos z4 z3), div_mul_eq_mul_div, le_div_iff₀ z2, z0]; have z5 : (S.card.factorial : ℝ) = (S.card.choose
 W.card : ℝ) * W.card.factorial * K.card.factorial := (by emc z8.symm); exact (mlml (mlml
 (by emc z6 : _ ≤ (S.card.choose W.card : ℝ)) pz) pz).trans_eq (by rw [z5]; ring) }
private theorem fPUC {K W S : Finset ℕ} {gen gen' : ℕ → ℕ} {nG : ℕ} (_hdisj : Disjoint K W) (hKW : K ∪ W = S) (z4 : ∀ d
 ∈ K, gen d < nG) (hK : ∀ d ∈ K, gen' d = gen d) (hW : ∀ d ∈ W, gen' d = nG) : fProd S gen' = (W.card.factorial : ℝ) *
 fProd K gen := by classical {
 unfold fProd; have z1 : nG ∉ K.image gen := fun h => (by {
 obtain ⟨d, hd, hdg⟩ := mImp h; exact lt_irrefl _ (hdg ▸ z4 d hd) }); have z3 : ∀ g ∈ K.image gen, S.filter (fun d =>
 gen' d = g) = K.filter (fun d => gen d = g) := fun g hg => (by {
 ext d; sO [mem_filter]; constructor; {
 rintro ⟨hdS, hgd⟩; rw [← hKW, mem_union] at hdS; rcases hdS with hdK | hdW; { exact ⟨hdK, hK d hdK ▸ hgd⟩ };
 { exfalso; rw [hW d hdW] at hgd; exact z1 (hgd ▸ hg) } };
 { rintro ⟨hdK, hgd⟩; exact ⟨hKW ▸ mem_union_left _ hdK, (hK d hdK).trans hgd⟩ } }); have z2 : S.filter (fun d => gen' d
 = nG) = W := (by {
 ext d; sO [mem_filter]; constructor; {
 rintro ⟨hdS, hgd⟩; rw [← hKW, mem_union] at hdS; rcases hdS with hdK | hdW;
 { exfalso; exact lt_irrefl _ ((hK d hdK).symm.trans hgd ▸ z4 d hdK) }; { exact hdW } };
 { intro hdW; exact ⟨hKW ▸ mem_union_right _ hdW, hW d hdW⟩ } }); by_cases hWe : W.Nonempty; {
 have z5 : S.image gen' = insert nG (K.image gen) := (by {
 rw [← hKW, image_union, image_congr hK]; obtain ⟨w0, hw0⟩ := hWe; rw [show W.image gen' = {nG} by {
 ext g; sO [mem_image, mem_singleton]; exact ⟨fun ⟨d, hd, hdg⟩ => hdg ▸ hW d hd, fun h => ⟨w0, hw0, h ▸ hW w0 hw0⟩⟩ }
  , union_singleton] }); rw [z5, prod_insert z1, z2]; congr 1; exact prod_congr rfl fun g hg => (by rw [z3 g hg]) }; {
 have z0 := not_nonempty_iff_eq_empty.mp hWe; have hKe : K = S := (by rw [← hKW, z0, union_empty]);
 sO [z0, card_empty, Nat.factorial_zero, cast_one, one_mul]; rw [← hKe, image_congr hK];
 exact prod_congr rfl fun g _ => by { rw [filter_congr fun d hd => by rw [hK d hd]]  } } }
private noncomputable def φB {N : ℕ} (B : ℕ) (disk : ℕ → Option (Fin N)) (gen : ℕ → ℕ) (b : ℕ) : ℝ := mF (bSlots B disk
  b) gen
private theorem le1φB {N : ℕ} (B : ℕ) (disk : ℕ → Option (Fin N)) (gen : ℕ → ℕ) (b : ℕ) : 1 ≤ φB B disk gen b :=
  le1mF _ _
private theorem φB1 {N : ℕ} (B : ℕ) (disk : ℕ → Option (Fin N)) (gen : ℕ → ℕ) (b g0 : ℕ) (h : ∀ d ∈ bSlots B disk b, gen
 d = g0) : φB B disk gen b = 1 := by classical {
 unfold φB mF fProd; set S := bSlots B disk b; by_cases hS : S = ∅; { simp [hS] }; {
 obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hS; have himg : S.image gen = {g0} := (by {
 ext g; sO [mem_image, mem_singleton]; exact ⟨fun ⟨d, hd, hg⟩ => hg ▸ h d hd, fun hg => ⟨d0, hd0, hg ▸ h d0 hd0⟩⟩ });
 rw [himg, prod_singleton, filter_true_of_mem h, div_self pz] } }
private theorem φBEqOn {N : ℕ} (B : ℕ) {d₁ d₂ : ℕ → Option (Fin N)} {g₁ g₂ : ℕ → ℕ} {b : ℕ} (hd : ∀ d, d / B = b → d₁ d
  = d₂ d) (hg : ∀ d, d / B = b → g₁ d = g₂ d) (hB : 1 ≤ B) : φB B d₁ g₁ b = φB B d₂ g₂ b := mFCgr (by
  ext d; sO [mBSlots hB]; rw [and_congr_right fun h => by rw [hd d h]]) fun d h => hg d ((mBSlots hB d₁ b d).mp h).1
private theorem φBSplit {C : Config} (S K W : Finset ℕ) (gen gen' : ℕ → ℕ) (nG : ℕ) (hdisj : Disjoint K W) (hKW : K ∪ W
 = S) (hS_le : S.card ≤ cB(C)) (hfresh : ∀ d ∈ K, gen d < nG) (hK : ∀ d ∈ K, gen' d = gen d) (hW : ∀ d ∈ W, gen' d = nG)
 : mF S gen' = (S.card.choose W.card : ℝ) * mF K gen ∧ (S.card.choose W.card : ℝ) ≤ (2 : ℝ) ^ cB(C) := by
 have hWS : W ⊆ S := hKW ▸ subset_union_right; have hch_id := choose_mul_factorial_mul_factorial (cLeC hWS)
 rw [show S.card - W.card = K.card by { have := card_union_of_disjoint hdisj; rw [hKW] at this; omega }] at hch_id
 have hchR : (S.card.factorial : ℝ) = (S.card.choose W.card : ℝ) * W.card.factorial * K.card.factorial := (by
   emc hch_id.symm)
 refine ⟨?_, by emc (ch2Pow S.card W.card).trans (Nat.pow_le_pow_right (by nN) hS_le)⟩; unfold mF
 rw [fPUC hdisj hKW hfresh hK hW, hchR]; field_simp [fPPos K gen]
private theorem φBOut {C : Config} (w : Window C) (disk disk' : ℕ → Option (FR C)) (gen gen' : ℕ → ℕ) (nG b : ℕ)
 (hsub_old : ∀ d, d / cB(C) = b → d ∉ wA w → disk' d = disk d ∧ gen' d = gen d) (hgen_fresh : ∀ d, (disk d).isSome → gen
 d < nG) (hgen_new : ∀ d, d ∈ wA w → gen' d = nG) : φB cB(C) disk' gen' b ≤ (2 : ℝ) ^ cB(C) * φB cB(C) disk gen b
 := by classical {
 have hB := bP(C); set S := bSlots cB(C) disk b; set S' := bSlots cB(C) disk' b; set K := S' \ wA w; set W := S' ∩ wA w;
 have hdisj : Disjoint K W := disjoint_left.mpr fun x hx hy => (mSmp hx).2 (mem_inter.mp hy).2
 have hKS : K ⊆ S := fun d hd => by rw [mem_sdiff] at hd; rw [mBSlots hB] at hd ⊢; exact ⟨hd.1.1, by
   have h := hd.1.2; rwa [← (hsub_old d hd.1.1 hd.2).1]⟩
 obtain ⟨hmult_eq, hch_le⟩ := φBSplit S' K W gen gen' nG hdisj (sdiff_union_inter S' (wA w)) (bSlotsCard cB(C) disk' b)
   (fun d hd => hgen_fresh d ((mBSlots hB _ _ _).mp (hKS hd)).2) (fun d hd => (hsub_old d ((mBSlots hB _ _ _).mp
     (sdiff_subset hd)).1 (mSmp hd).2).2) (fun d hd => hgen_new d (mem_inter.mp hd).2)
 exact (mlmr hch_le (by positivity [le1mF K gen])).trans' (by unfold φB; exact hmult_eq.le) |>.trans
   (mlml (mFSub gen hKS) pz)   }
private theorem φBIn {C : Config} (w : Window C) (erase : Bool) (disk disk' : ℕ → Option (FR C)) (gen gen' : ℕ → ℕ) (nG
  b : ℕ) (hdisk_same : ∀ d, d / cB(C) = b → d ∉ wA w → disk' d = disk d ∧ gen' d = gen d) (hdisk_in : ∀ d, d ∈ wA w → d
  / cB(C) = b → (erase = true → disk' d = none) ∧ (erase = false → disk' d = disk d ∧ gen' d = nG)) (hgen_fresh : ∀ d,
  (disk d).isSome → gen d < nG) : let W := bSlots cB(C) disk b ∩ wA w; mF W gen * φB cB(C) disk' gen' b ≤ (2 :
  ℝ) ^ cB(C) * φB cB(C) disk gen b := by classical {
 dO0; have hB := bP(C); set S := bSlots cB(C) disk b; set W := S ∩ wA w; set S' := bSlots cB(C) disk' b;
 set K := S \ wA w; have hdisj : Disjoint K W := disjoint_left.mpr fun x hx hy => (mSmp hx).2 (mem_inter.mp hy).2;
 have hsplit := mFDisj gen hdisj (sdiff_union_inter S (wA w)); cases he : erase; {
 have hS'_eq : S' = S := (by {
 ext d; sO [S', S, mBSlots hB]; by_cases hw : d ∈ wA w;
 { exact and_congr_right fun hb => by rw [(hdisk_in d hw hb).2 he |>.1] };
 { exact and_congr_right fun hb => by rw [(hdisk_same d hb hw).1] } });
 obtain ⟨hmult_eq, hch_le⟩ := φBSplit S K W gen gen' nG hdisj (sdiff_union_inter S (wA w)) (bSlotsCard cB(C) disk b)
  (fun d hd => hgen_fresh d ((mBSlots hB _ _ _).mp (sdiff_subset hd)).2) (fun d hd => (hdisk_same d ((mBSlots hB _ _
  _).mp (sdiff_subset hd)).1 (mSmp hd).2).2) (fun d hd => ((hdisk_in d (mem_inter.mp hd).2 ((mBSlots hB _ _ _).mp
  (inter_subset_left hd)).1).2 he).2); have hphi_eq : φB cB(C) disk' gen' b = (S.card.choose W.card : ℝ) * mF K gen :=
  (by { unfold φB; change mF S' gen' = _; rw [hS'_eq, hmult_eq] });
 rw [hphi_eq, show mF W gen * ((S.card.choose W.card : ℝ) * mF K gen) = (S.card.choose W.card : ℝ) * (mF W gen *
   mF K gen) by ring]; exact (mlml hsplit pz).trans (mlmr hch_le (by positivity [le1mF S gen]))  } ; {
 have hS'_eq : S' = K := (by {
 ext d; dO [S', K]; rw [mem_sdiff, mBSlots hB, mBSlots hB]; constructor; {
 rintro ⟨hb, hs⟩; by_cases hw : d ∈ wA w; { exfalso; simp [(hdisk_in d hw hb).1 he] at hs };
 { exact ⟨⟨hb, by have h0 := hs; rwa [← (hdisk_same d hb hw).1]⟩, hw⟩ } };
 { rintro ⟨⟨hb, hs⟩, hw⟩; exact ⟨hb, by rw [(hdisk_same d hb hw).1]; exact hs⟩ } }); have hphi_eq : φB cB(C) disk' gen'
  b = mF K gen := (by {
 unfold φB; change mF S' gen' = _; exact mFCgr hS'_eq fun d hd => (by {
 rw [hS'_eq] at hd; exact (hdisk_same d ((mBSlots hB _ _ _).mp (sdiff_subset hd)).1 (mSmp hd).2).2 }) }); rw [hphi_eq];
 exact hsplit.trans (le_mul_of_one_le_left (by positivity [le1mF S gen]) (by
   emc Nat.one_le_pow cB(C) 2 (by nN) : (1 : ℝ) ≤ (2 : ℝ) ^ cB(C)))   } }
/-! ### Stabilizer Bound & Comparison Lower Bound (`cmp_lb`) -/
private theorem diteThen {P : Prop} [Decidable P] {α : Sort*} {a : P → α} {b : ¬ P → α} (h : P) : (if h' : P then a h'
  else b h') = a h := by sIf; rfl
private theorem re1Le4 : exp 1 ≤ 4 := by {
 have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := (by lO [add_one_le_exp (-(1 / 2 : ℝ))]); rw [exp_neg] at h1;
 have hp := exp_pos (1 / 2 : ℝ); have h2 : exp (1 / 2 : ℝ) ≤ 2 := ((le_inv_comm₀ (by nN : (0 : ℝ) < 1 / 2) hp).mp
 h1).trans_eq (by nN); rw [show exp (1 : ℝ) = exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) by rw [← exp_add]; nN];
 exact (mul_le_mul h2 h2 hp.le (by nN)).trans_eq (by nN) }
private theorem ch12Pow {M B k : ℕ} (hB : 1 ≤ B) (_hBM : B ≤ M) (hk : k ≤ B) : (M.choose k : ℝ) ≤ (12 * (1 + (M : ℝ) /
 B)) ^ B := by {
 have hBR : (0 : ℝ) < B := cPos' hB; have hdiv_nn : 0 ≤ (M : ℝ) / B := div_nonneg (nCn M) hBR.le; have z3 : 1 ≤ 12 * (1
 + (M : ℝ) / B) := (by lO [hdiv_nn]); rcases Nat.eq_zero_or_pos k with rfl | hkpos;
 { sO [choose_zero_right, cast_one]; exact one_le_pow₀ z3 }; {
 have hch := ch3Pow M k hkpos; have hkR : (0 : ℝ) < k := cPos' hkpos;
 have z0 : 3 * (M : ℝ) / k = (3 * ((M : ℝ) / B)) * ((B : ℝ) / k) := (by field_simp); rw [z0, mul_pow] at hch;
 have z3' : 1 ≤ 3 * (1 + (M : ℝ) / B) := (by lO [hdiv_nn]);
 have z2 : (3 * ((M : ℝ) / B)) ^ k ≤ (3 * (1 + (M : ℝ) / B)) ^ B := (pLePL pz (by lO [hdiv_nn]) k).trans
  (pow_le_pow_right₀ z3' hk); have z1 : ((B : ℝ) / k) ^ k ≤ (4 : ℝ) ^ B := (by {
 have hp1 : ((B : ℝ) / k) ^ k ≤ (exp ((B : ℝ) / k)) ^ k := pLePL pz (by lO [add_one_le_exp ((B : ℝ) / k)]) k;
 rw [← exp_nat_mul, show ((k : ℕ) : ℝ) * ((B : ℝ) / k) = (B : ℝ) * 1 by field_simp, exp_nat_mul] at hp1;
 exact hp1.trans (pLePL (exp_pos 1).le re1Le4 B) });
 exact (hch.trans (mul_le_mul z2 z1 pz pz)).trans_eq (by rw [← mul_pow]; ring) } }
private noncomputable def extSubPerm {n : ℕ} (F : Finset (Fin n)) (e : ↥F ≃ Fin F.card)
    (σ : Perm (Fin F.card)) : Perm (Fin n) where
  toFun i := if hi : i ∈ F then (e.symm (σ (e ⟨i, hi⟩))).val else i
  invFun i := if hi : i ∈ F then (e.symm (σ⁻¹ (e ⟨i, hi⟩))).val else i
  left_inv i := by by_cases hi : i ∈ F <;> simp [hi]
  right_inv i := by by_cases hi : i ∈ F <;> simp [hi]
private theorem pStabGe (n : ℕ) (gen : Fin n → ℕ) (G : Finset ℕ) : ∏ γ ∈ G, (univ.filter (fun i : Fin n => gen i =
 γ)).card.factorial ≤ (univ.filter (fun τ : Perm (Fin n) => (∀ i, gen i ∈ G → gen (τ i) = gen i) ∧ (∀ i, gen i ∉ G → τ i
 = i))).card := by classical {
 induction G using Finset.induction with
 | empty => { sO [prod_empty, notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
              not_false_eq_true, forall_true_left]; exact card_pos.mpr ⟨1, mfmpr ⟨mUv _, fun _ => rfl⟩⟩ }
 | @insert γ G hγ ih => {
 rw [prod_insert hγ]; let F := univ.filter (fun i : Fin n => gen i = γ)
 have hnf : ∀ (h : Perm (Fin n)), (∀ i, gen i ∈ G → gen (h i) = gen i) → ∀ i, gen i ∈ G → h i ∉ F :=
  fun h hh i hiG hF => hγ ((mfmp hF).2 ▸ hh i hiG ▸ hiG)
 let e : ↥F ≃ Fin F.card := (equivFin ↥F).trans (finCongr (Fintype.card_coe F)); let SA := univ.filter (fun τ : Perm
 (Fin n) => (∀ i, gen i ∈ G → gen (τ i) = gen i) ∧ (∀ i, gen i ∉ G → τ i = i)); let SB := univ.filter (fun τ : Perm (Fin
 n) => (∀ i, gen i ∈ insert γ G → gen (τ i) = gen i) ∧ (∀ i, gen i ∉ insert γ G → τ i = i)); have z2 : ∀ σ : Perm (Fin
 F.card), ∀ h ∈ SA, extSubPerm F e σ * h ∈ SB := fun σ h hh => (by {
 sO [SA, SB, mem_filter, mUv, true_and] at hh ⊢; refine ⟨fun i hi => ?_, fun i hni => (by {
 have hnf : i ∉ F := fun hF => hni ((mfmp hF).2 ▸ mem_insert_self γ G);
 sO [Perm.mul_apply, extSubPerm, hh.2 i fun hg => hni (mem_insert_of_mem hg), coe_fn_mk, hnf, ↓reduceDIte] })⟩;
 rcases mem_insert.mp hi with rfl | hiG; {
 have hiF : i ∈ F := mfmpr ⟨mUv _, rfl⟩; rw [Perm.mul_apply, show extSubPerm F e σ (h i) = (e.symm (σ (e ⟨i, hiF⟩))).val
 by sO [extSubPerm, hh.2 i hγ, coe_fn_mk, hiF, ↓reduceDIte]]; exact (mfmp (Subtype.coe_prop (e.symm (σ (e ⟨i,
 hiF⟩))))).2 }; {
 sO [Perm.mul_apply, extSubPerm, coe_fn_mk, hnf h hh.1 i hiG, ↓reduceDIte, hh.1 i hiG] } }); have z3 : InjOn (fun p :
 Perm (Fin F.card) × Perm (Fin n) => extSubPerm F e p.1 * p.2) ((univ ×ˢ SA : Finset (Perm (Fin F.card) × Perm (Fin
 n))) : Set _) := (by {
 intro ⟨σ₁, h₁⟩ h1 ⟨σ₂, h₂⟩ h2 heq
 sO [coe_product, Set.mem_prod, mem_coe, mUv, true_and, mem_filter, SA] at h1 h2
 have z1 : h₁ = h₂ := Perm.ext fun i => (by {
  by_cases hiG : gen i ∈ G
  {
   sA [Perm.mul_apply, extSubPerm, coe_fn_mk, hnf h₁ h1.1 i hiG, hnf h₂ h2.1 i hiG, ↓reduceDIte] using cA (fun τ :
   Perm (Fin n) => τ i) heq }
  { rw [h1.2 i hiG, h2.2 i hiG] } }); subst z1; refine Prod.ext (Perm.ext fun x => e.symm.injective
 (Subtype.ext ?_)) rfl; sA [extSubPerm, coe_fn_mk, mem_coe.mp (Subtype.coe_prop (e.symm x)), ↓reduceDIte,
 Subtype.coe_eta, apply_symm_apply] using cA (fun τ : Perm (Fin n) => τ (e.symm x).val) (mul_right_cancel heq) });
 have z0 : (univ ×ˢ SA : Finset (Perm (Fin F.card) × Perm (Fin n))).card ≤ SB.card := card_le_card_of_injOn _ (fun ⟨σ,
  h⟩ hp => z2 σ h (mem_product.mp hp).2) z3; rw [card_product, card_univ, card_perm, card_fin] at z0; exact (nMML _
 ih).trans z0 }    }
private theorem ordLeMF (n : ℕ) (gen : Fin n → ℕ) (F : Finset (Fin n → ℕ)) (hF : ∀ σ ∈ F, ∃ τ : Perm (Fin n), ∀ i, σ i =
 gen (τ i)) : (F.card : ℝ) * (∏ γ ∈ univ.image gen, ((univ.filter (fun i : Fin n => gen i = γ)).card.factorial : ℝ)) ≤
 (n.factorial : ℝ) := by classical {
 let Stab := univ.filter (fun τ : Perm (Fin n) => ∀ i, gen (τ i) = gen i); have z0 : ∏ γ ∈ univ.image gen, (univ.filter
 (fun i : Fin n => gen i = γ)).card.factorial ≤ Stab.card := (pStabGe n gen (univ.image gen)).trans (cLeC fun τ hτ =>
 mfmpr ⟨mUv _, fun i => (mfmp hτ).2.1 i (mIof gen (mUv i))⟩);
 let z1 (σ : Fin n → ℕ) : Perm (Fin n) := if h : σ ∈ F then cCho (hF σ h) else 1; have z2 : InjOn (fun p : (Fin n → ℕ) ×
 Perm (Fin n) => p.2 * z1 p.1) ((F ×ˢ Stab : Finset ((Fin n → ℕ) × Perm (Fin n))) : Set _) := fun ⟨σ₁, h₁⟩ h1 ⟨σ₂, h₂⟩
  h2 heq => (by {
 sO [coe_product, Set.mem_prod, mem_coe, mem_filter, mUv, true_and, Stab] at h1 h2; have hσ : σ₁ = σ₂ := funext fun i =>
  (by {
 have ht1 : σ₁ i = gen (z1 σ₁ i) := (by sO [z1, diteThen h1.1]; exact cSpe (hF σ₁ h1.1) i); have ht2 : σ₂ i = gen (z1 σ₂
 i) := (by sO [z1, diteThen h2.1]; exact cSpe (hF σ₂ h2.1) i); rw [ht1, ht2, ← h1.2 (z1 σ₁ i), ← h2.2 (z1 σ₂ i)];
 exact cA (fun τ : Perm (Fin n) => gen (τ i)) heq }); subst hσ; exact Prod.ext rfl (mul_right_cancel heq) }); have hle :
  F.card * Stab.card ≤ n.factorial := (by {
 sA [card_product, card_univ, card_perm, card_fin] using (card_le_card_of_injOn _ (fun p _ => mUv _) z2 : (F ×ˢ
  Stab).card ≤ (univ : Finset (Perm (Fin n))).card) });
 sA [cast_mul, cast_prod] using (by { emc (nMML _ z0).trans hle  }: ((F.card * ∏ γ ∈ univ.image gen, (univ.filter (fun
  i : Fin n => gen i = γ)).card.factorial : ℕ) : ℝ) ≤ _) }
private noncomputable def rkM {C : Config} (g π₀ : PermR C) {α : Type*} (f : α → FR C) (S : Finset α) (x : α) : ℕ :=
  (S.filter (fun y => π₀ (g (f y)) < π₀ (g (f x)))).card
private theorem fltCardLt {α : Type*} (S : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hsub : ∀ z ∈
 S, p z → q z) {w : α} (hw : w ∈ S) (hn : ¬ p w) (hq : q w) : (S.filter p).card < (S.filter q).card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => let ⟨hzS, hzp⟩ := mfmp hz; mfmpr ⟨hzS, hsub z hzS hzp⟩,
  fun he => hn (mfmp ((Finset.ext_iff.mp he w).mpr (mfmpr ⟨hw, hq⟩))).2⟩)
private theorem rkMLt' {C : Config} (g π₀ : PermR C) {α : Type*} (f : α → FR C) (S : Finset α) {x : α} (hx : x ∈ S) :
 rkM g π₀ f S x < S.card := by {
 have hlt := fltCardLt S (fun y => π₀ (g (f y)) < π₀ (g (f x))) (fun _ => True) (fun _ _ _ => trivial) hx (lt_irrefl _)
  trivial; simpa [rkM] using hlt }
private theorem rkMInj {C : Config} (g π₀ : PermR C) {α : Type*} (f : α → FR C) {S : Finset α} (hf : InjOn f (S
  : Set α)) : InjOn (rkM g π₀ f S) (S : Set α) := fun x hx y hy hxy => by
 rcases lt_trichotomy (π₀ (g (f x))) (π₀ (g (f y))) with hlt | heq | hgt; {
 exact absurd hxy (Nat.ne_of_lt (fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f x))) (fun z => π₀ (g (f z)) < π₀ (g (f
  y))) (fun _ _ hz => hz.trans hlt) hx (lt_irrefl _) hlt)) }; { exact hf hx hy (g.injective (π₀.injective heq)) }; {
 exact absurd hxy.symm (Nat.ne_of_lt (fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f y))) (fun z => π₀ (g (f z)) < π₀ (g
  (f x))) (fun _ _ hz => hz.trans hgt) hy (lt_irrefl _) hgt)) }
private theorem rkMLt {C : Config} (g π₀ : PermR C) {α : Type*} (f : α → FR C) (S : Finset α) (hf : InjOn f (S : Set α))
 {x y : α} (hx : x ∈ S) (hy : y ∈ S) : rkM g π₀ f S x < rkM g π₀ f S y ↔ π₀ (g (f x)) < π₀ (g (f y)) := by {
 constructor; {
 intro hlt; by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt;
 { rw [hf hy hx (g.injective (π₀.injective heq))] at hlt; exact lt_irrefl _ hlt }; {
 exact absurd hlt (not_lt_of_ge (fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f y))) (fun z => π₀ (g (f z)) < π₀ (g (f
  x))) (fun _ _ hz => hz.trans hgt) hy (lt_irrefl _) hgt).le) } }; {
 intro hlt; exact fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f x))) (fun z => π₀ (g (f z)) < π₀ (g (f y))) (fun _ _ hz
 => hz.trans hlt) hx (lt_irrefl _) hlt } }
private theorem rkMSurj {C : Config} (g π₀ : PermR C) {α : Type*} (f : α → FR C) (S : Finset α) (hf : InjOn f (S
  : Set α)) : ∀ r < S.card, ∃ x ∈ S, rkM g π₀ f S x = r := fun r hr => by
 have z1 : S.image (rkM g π₀ f S) = range S.card := (by {
 apply eq_of_subset_of_card_le;
 { intro k hk; rcases mImp hk with ⟨x, hx, rfl⟩; exact mem_range.mpr (rkMLt' g π₀ f S hx) };
 { rw [card_range, card_image_of_injOn (rkMInj g π₀ f hf)] } }); obtain ⟨x, hx, z0⟩ := mImp (z1 ▸ mem_range.mpr hr);
 exact ⟨x, hx, z0⟩
private noncomputable def rkFinEq {C : Config} (g π₀ : PermR C) {α : Type*} [DecidableEq α] (f : α → FR C) (S :
  Finset α) (hf : InjOn f (S : Set α)) : ↥S ≃ Fin S.card := ofBijective (fun x => ⟨rkM g π₀ f S x.val, rkMLt' g π₀ f
  S x.prop⟩) ((bijective_iff_injective_and_card _).mpr ⟨fun x y h => Subtype.ext (rkMInj g π₀ f hf x.prop y.prop (cVal
  h)), by sO [Fintype.card_coe, card_fin]⟩)
private def mRam {C : Config} {α β : Type*} (f : α → β) (r : FM C → Option α) : FM C → Option β := fun j => (r j).map f
private theorem getDInjSome {C : Config} (disk : ℕ → Option (FR C)) (W : Finset ℕ) (z1 : ∀ d ∈ W, (disk d).isSome) (z0 :
 InjOn disk (W : Set ℕ)) (z2 : FR C) : InjOn (fun d => (disk d).getD z2) (W : Set ℕ) := by {
 intro d₁ hd₁ d₂ hd₂ heq; obtain ⟨x₁, hx₁⟩ := isEx (z1 d₁ hd₁); obtain ⟨x₂, hx₂⟩ := isEx (z1 d₂ hd₂); dsimp only at heq;
 rw [hx₁, gDs, hx₂, gDs] at heq; exact z0 hd₁ hd₂ (by rw [hx₁, hx₂, heq]) }
private def GOInv (C : Config) (g : PermR C) (E : Finset (PermR C)) (P : StoresR C) (gen : ℕ → ℕ) : Prop :=
  ∀ d₁ d₂ : ℕ, ∀ x₁ x₂ : FR C, P.disk d₁ = some x₁ → P.disk d₂ = some x₂ → d₁ / cB(C) = d₂ / cB(C) → gen d₁ =
  gen d₂ → ∀ π₁ ∈ E, ∀ π₂ ∈ E, (π₁ (g x₁) ≤ π₁ (g x₂) ↔ π₂ (g x₁) ≤ π₂ (g x₂))
private noncomputable def bTag {C : Config} (g π₀ : PermR C) (W : Finset ℕ) (disk : ℕ → Option (FR C)) (gen : ℕ → ℕ)
 (hsome : ∀ d ∈ W, (disk d).isSome) (hwinj : InjOn disk (W : Set ℕ)) (dflt : FR C) : Fin W.card → ℕ :=
  fun r => let rk := rkFinEq g π₀ (fun d => (disk d).getD dflt) W (getDInjSome disk W hsome hwinj dflt); gen (rk.symm
  r).val
private theorem bTagCard {C : Config} (g : PermR C) (E : Finset (PermR C)) (W : Finset ℕ) (disk : ℕ → Option (FR C))
 (gen : ℕ → ℕ) (z3 : ∀ d ∈ W, (disk d).isSome) (z2 : InjOn disk (W : Set ℕ)) (z4 : FR C) : ((E.image (fun π₀ => bTag g
 π₀ W disk gen z3 z2 z4)).card : ℝ) ≤ mF W gen := by classical {
 let e : ↥W ≃ Fin W.card := (equivFin ↥W).trans (finCongr (Fintype.card_coe W));
 let z5 : Fin W.card → ℕ := fun i => gen (e.symm i).val; have z6 := ordLeMF W.card z5 (E.image (fun π₀ => bTag g π₀ W
 disk gen z3 z2 z4)) (fun σ hσ => by {
 rcases mImp hσ with ⟨π₀, _, rfl⟩; let rk := rkFinEq g π₀ (fun d => (disk d).getD z4) W (getDInjSome disk W z3 z2 z4);
 refine ⟨⟨fun r => e (rk.symm r), fun i => rk (e.symm i), fun r =>
  by { dO0; rw [e.symm_apply_apply, rk.apply_symm_apply] }, fun i =>
  by { dO0; rw [rk.symm_apply_apply, e.apply_symm_apply] }⟩, fun i => ?_⟩; dO [bTag, z5, coe_fn_mk];
 rw [e.symm_apply_apply] }); have z1 : univ.image z5 = W.image gen := (by {
 ext γ; sO [mem_image, mUv, true_and, z5]; exact ⟨fun ⟨i, hi⟩ => ⟨(e.symm i).val, Subtype.coe_prop _, hi⟩, fun ⟨d, hd,
 hdg⟩ => ⟨e ⟨d, hd⟩, (by sA [symm_apply_apply] using hdg)⟩⟩ }); have z0 : ∏ γ ∈ univ.image z5, ((univ.filter (fun i :
 Fin W.card => z5 i = γ)).card.factorial : ℝ) = fProd W gen := (by {
 unfold fProd; rw [z1]; refine prod_congr rfl fun γ _ => cA (fun n : ℕ => (n.factorial : ℝ)) ?_; exact card_bij (fun i _
 => (e.symm i).val) (fun i hi => mfmpr ⟨Subtype.coe_prop _, (mfmp hi).2⟩) (fun _ _ _ _ hij => e.symm.injective
 (Subtype.ext hij)) (fun d hd => ⟨e ⟨d, (mfmp hd).1⟩, mfmpr ⟨mUv _, (by sA [z5, symm_apply_apply] using (mfmp hd).2)⟩,
 (by sO [symm_apply_apply])⟩) }); rw [z0] at z6; unfold mF; rwa [le_div_iff₀ (fPPos W gen)] }
private theorem bTagOrd {C : Config} (g : PermR C) (E : Finset (PermR C)) (P : StoresR C) (gen : ℕ → ℕ) (b : ℕ) (z5 :
 GOInv C g E P gen) (W : Finset ℕ) (hWb : ∀ d ∈ W, d / cB(C) = b) (z3 : ∀ d ∈ W, (P.disk d).isSome) (z2 : InjOn P.disk
 (W : Set ℕ)) (z8 : FR C) {π₁ π₂ : PermR C} (hπ₁ : π₁ ∈ E) (hπ₂ : π₂ ∈ E) (z6 : bTag g π₁ W P.disk gen z3 z2 z8 = bTag g
 π₂ W P.disk gen z3 z2 z8) : ∀ d₁ ∈ W, rkM g π₁ (fun d => (P.disk d).getD z8) W d₁ = rkM g π₂ (fun d => (P.disk d).getD
 z8) W d₁ := by {
 let f : ℕ → FR C := fun d => (P.disk d).getD z8; have z1 := getDInjSome P.disk W z3 z2 z8; have z0 : ∀ r < W.card, ∀ d
  ∈ W, rkM g π₁ f W d = r ↔ rkM g π₂ f W d = r := (by {
 intro r; induction r using strong_induction_on with
 | h r ih => {
 intro hr; obtain ⟨d₁, hd₁, hr₁⟩ := rkMSurj g π₁ f W z1 r hr; obtain ⟨d₂, hd₂, hr₂⟩ := rkMSurj g π₂ f W z1 r hr; have
  hd_eq : d₁ = d₂ := (by {
 by_contra hne; have hge₂ : r ≤ rkM g π₂ f W d₁ := (by {
 by_contra hlt; have hlt' := not_le.mp hlt; have := (ih _ hlt' (lt_trans hlt' hr) d₁ hd₁).mpr rfl; omega });
 have hgt₂ : rkM g π₂ f W d₂ < rkM g π₂ f W d₁ := hr₂ ▸ lt_of_le_of_ne hge₂ fun heq => hne (rkMInj g π₂ f z1 hd₁ hd₂
  (hr₂ ▸ heq.symm)); have hge₁ : r ≤ rkM g π₁ f W d₂ := (by {
 by_contra hlt; have hlt' := not_le.mp hlt; have := (ih _ hlt' (lt_trans hlt' hr) d₂ hd₂).mp rfl; omega });
 have hgt₁ : rkM g π₁ f W d₁ < rkM g π₁ f W d₂ := hr₁ ▸ lt_of_le_of_ne hge₁ fun heq => hne (rkMInj g π₁ f z1 hd₁ hd₂
  (hr₁.trans heq)); have z7 : gen d₁ = gen d₂ := (by
  have hrk : ∀ π d (hd : d ∈ W), rkM g π f W d = r → (rkFinEq g π f W z1).symm ⟨r, hr⟩ = ⟨d, hd⟩ := fun π d hd h =>
   (rkFinEq g π f W z1).injective ((rkFinEq g π f W z1).apply_symm_apply ⟨r, hr⟩ |>.trans (Fin.ext h.symm))
  sA [bTag, f, hrk π₁ d₁ hd₁ hr₁, hrk π₂ d₂ hd₂ hr₂] using congrFun z6 ⟨r, hr⟩)
 obtain ⟨x₁, hx₁⟩ := isEx (z3 d₁ hd₁); obtain ⟨x₂, hx₂⟩ := isEx (z3 d₂ hd₂)
 have hltπ₂ := (rkMLt g π₂ f W z1 hd₂ hd₁).mp hgt₂; have hltπ₁ := (rkMLt g π₁ f W z1 hd₁ hd₂).mp hgt₁
 have z4 := z5 d₁ d₂ x₁ x₂ hx₁ hx₂ ((hWb d₁ hd₁).trans (hWb d₂ hd₂).symm) z7 π₁ hπ₁ π₂ hπ₂
 sO [f, hx₁, hx₂, gDs] at hltπ₁ hltπ₂
 exact absurd (z4.mp hltπ₁.le) (not_le_of_gt hltπ₂) }); subst d₂; intro d hd; exact ⟨(fun h => by
  rw [rkMInj g π₁ f z1 hd hd₁ (h.trans hr₁.symm)]; exact hr₂), fun h => by
  rw [rkMInj g π₂ f z1 hd hd₁ (h.trans hr₂.symm)]; exact hr₁⟩ } }); intro d₁ hd₁
 exact ((z0 (rkM g π₁ f W d₁) (rkMLt' g π₁ f W hd₁) d₁ hd₁).mp rfl).symm }
private theorem bRepEq {C : Config} (g π₁ π₂ : PermR C) (U Uk : Finset (FR C)) (Wk' : Finset ℕ) (disk : ℕ → Option (FR
 C)) (rep : FR C → ℕ) (z8 : FR C) (z9 : Uk ⊆ U) (z4 : Wk' = Uk.image rep) (z0 : ∀ x ∈ Uk, disk (rep x) = some x) (z1 :
 InjOn rep (Uk : Set _)) (z6 : InjOn disk (Wk' : Set ℕ)) (z7 : ∀ d ∈ Wk', (disk d).isSome) (hAk : Uk.image (rkM g π₁ id
 U) = Uk.image (rkM g π₂ id U)) (z2 : ∀ d ∈ Wk', rkM g π₁ (fun d => (disk d).getD z8) Wk' d = rkM g π₂ (fun d => (disk
 d).getD z8) Wk' d) {r : ℕ} {x₁ x₂ : FR C} (hx1 : x₁ ∈ Uk) (hx2 : x₂ ∈ Uk) (hr1 : rkM g π₁ id U x₁ = r) (hr2 : rkM g π₂
 id U x₂ = r) : x₁ = x₂ := by {
 have hid : InjOn id (U : Set (FR C)) := fun _ _ _ _ h => h; have z5 : ∀ (π : PermR C) {x : FR C} (hx : x ∈ Uk),
 rkM g π id U x = r → rkM g π (fun d => (disk d).getD z8) Wk' (rep x) = ((Uk.image (rkM g π id U)).filter (· <
 r)).card := (by {
 intro π x hx hr; refine (card_bij (fun d _ => (disk d).getD z8) (fun d hd => by {
   rcases mfmp hd with ⟨hdW, hlt⟩; rw [z4] at hdW; rcases mImp hdW with ⟨y, hyk, rfl⟩
   have hpy := z0 y hyk; have hpx := z0 x hx; dsimp only at hlt; rw [hpy, gDs, hpx, gDs] at hlt
   rw [hpy, gDs]; exact mfmpr ⟨hyk, hlt⟩ })
  (fun _ hd₁ _ hd₂ he => getDInjSome disk Wk' z7 z6 z8 (mfmp hd₁).1 (mfmp hd₂).1 he) (fun y hy => by {
   rcases mfmp hy with ⟨hyk, hlt⟩; have hpy := z0 y hyk; have hpx := z0 x hx
   exact ⟨rep y, mfmpr ⟨z4 ▸ mIof _ hyk, (by dO0; rw [hpy, gDs, hpx, gDs]; exact hlt)⟩, (by simp [hpy])⟩ })).trans
  (card_bij (fun y _ => rkM g π id U y) (fun y hy => let hyk := (mfmp hy).1; mfmpr ⟨mIof _ hyk,
    hr ▸ (rkMLt g π id U hid (z9 hyk) (z9 hx)).mpr (mfmp hy).2⟩)
   (fun _ hy₁ _ hy₂ he => rkMInj g π id hid (z9 (mfmp hy₁).1) (z9 (mfmp hy₂).1) he) (fun k hk => by {
    rcases mfmp hk with ⟨hkI, hkr⟩; rcases mImp hkI with ⟨y, hyk, rfl⟩
    exact ⟨y, mfmpr ⟨hyk, (by simpa [id] using (rkMLt g π id U hid (z9 hyk) (z9 hx)).mp (hr.symm ▸ hkr))⟩, rfl⟩ })) });
 have z3 : rkM g π₁ (fun d => (disk d).getD z8) Wk' (rep x₁) = rkM g π₁ (fun d => (disk d).getD z8) Wk' (rep
 x₂) := (by rw [z2 (rep x₂) (z4 ▸ mIof _ hx2), z5 π₁ hx1 hr1, z5 π₂ hx2 hr2, hAk]); exact z1 hx1 hx2 (rkMInj g π₁ _
 (getDInjSome disk Wk' z7 z6 z8) (z4 ▸ mIof _ hx1) (z4 ▸ mIof _ hx2) z3) }
private theorem inBrBd {C : Config} (g : PermR C) (E : Finset (PermR C)) (P : StoresR C) (w : Window C) (z19 :
  Bool) (gen : ℕ → ℕ) (hInv : GOInv C g E P gen) (z7 : ∀ π₁ ∈ E, ∀ π₂ ∈ E, cC(C) (mRam ⇑(π₁ * g) P.ram) = cC(C)
  (mRam ⇑(π₂ * g) P.ram)) : let P' := (aI w z19).perform P; let b₀ := w.base / cB(C); let b₁ := b₀ + 1;
  let W₀ := bSlots cB(C) P.disk b₀ ∩ wA w; let W₁ := bSlots cB(C) P.disk b₁ ∩ wA w; ((E.image (fun π₀ => cC(C)
  (mRam ⇑(π₀ * g) P'.ram))).card : ℝ) ≤ B12 C ^ (2 * cB(C)) * mF W₀ gen * mF W₁ gen := by classical {
 dO0; have hB := bP(C); let P' := (aI w z19).perform P; let b₀ := w.base / cB(C); let b₁ := b₀ + 1;
 let W₀ := bSlots cB(C) P.disk b₀ ∩ wA w; let W₁ := bSlots cB(C) P.disk b₁ ∩ wA w;
 let U : Finset (FR C) := univ.filter fun x => ∃ j : FM C, P'.ram j = some x; let dflt : FR C := ⟨0, zero_lt_of_lt
 (hB.trans_le (C.block_le.trans C.memory_lt.le))⟩; have z16 : U.card ≤ cM(C) := (by {
 let z12 : FR C → FM C := fun x => if hx : ∃ j, P'.ram j = some x then cCho hx else ⟨0, hB.trans_le C.block_le⟩; have z0
  : InjOn z12 (U : Set _) := fun x hx y hy hxy => (by {
 have hx' : P'.ram (z12 x) = some x := (by sA [z12, diteThen (mfmp hx).2] using cSpe (mfmp hx).2);
 have hy' : P'.ram (z12 y) = some y := (by sA [z12, diteThen (mfmp hy).2] using cSpe (mfmp hy).2);
 exact oInj (hx'.symm.trans (hxy ▸ hy')) }); exact (card_le_card_of_injOn z12 (fun _ _ => mUv _) z0).trans_eq (card_fin
 cM(C)) }); let U_old := U.filter fun x => ∃ j : FM C, P.ram j = some x;
 let U₀ := (U \ U_old).filter fun x => ∃ d ∈ W₀, P.disk d = some x;
 let U₁ := ((U \ U_old) \ U₀).filter fun x => ∃ d ∈ W₁, P.disk d = some x; have z13 : ∀ x ∈ U, x ∈ U_old ∨ x ∈ U₀ ∨ x ∈
  U₁ := fun x hx => (by {
 by_cases hxo : x ∈ U_old; exact Or.inl hxo; obtain ⟨j, hj⟩ := (mfmp hx).2; obtain ⟨i, rfl⟩ : ∃ i, w.ram i = j :=
 by_contra fun hno => hxo (mfmpr ⟨hx, j, (by { dO [P', Action.perform]; exact (extAp _ _ _ hno).symm } : P.ram j
 = P'.ram j) ▸ hj⟩); have hdx : P.disk (w.address i) = some x := (by {
  dO [P', Action.perform];
  exact w.ram.injective.extend_apply _ _ _ } : P'.ram (w.ram i) = P.disk (w.address i)) ▸ hj; have hwm : w.address i ∈
 wA w := mIof _ (mUv _); rcases wADiv w hwm with hb0 | hb1; {
 exact Or.inr (Or.inl (mfmpr ⟨mem_sdiff.mpr ⟨hx, hxo⟩,
 w.address i, mem_inter.mpr ⟨(mBSlots hB _ _ _).mpr ⟨hb0, by sO [hdx, isSome_some]⟩, hwm⟩, hdx⟩)) }; {
 exact if hx0 :
 x ∈ U₀ then Or.inr (Or.inl hx0) else Or.inr (Or.inr (mfmpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hxo⟩, hx0⟩, w.address i,
 mem_inter.mpr ⟨(mBSlots hB _ _ _).mpr ⟨hb1, (by sO [hdx, isSome_some])⟩, hwm⟩, hdx⟩)) } });
 let rep0 : FR C → ℕ := fun x => if hx : ∃ d ∈ W₀, P.disk d = some x then cCho hx else 0;
 let rep1 : FR C → ℕ := fun x => if hx : ∃ d ∈ W₁, P.disk d = some x then cCho hx else 0; have z4 : ∀ (Wk : Finset ℕ)
  (Uk : Finset (FR C)) (repk : FR C → ℕ), (∀ x ∈ Uk, ∃ d ∈ Wk, P.disk d = some x) → (∀ x, repk x = if hx : ∃ d ∈ Wk,
 P.disk d = some x then cCho hx else 0) → Uk.image repk ⊆ Wk ∧ (∀ x ∈ Uk, P.disk (repk x) = some x) ∧ InjOn repk (Uk :
 Set _) ∧ (∀ d ∈ Uk.image repk, (P.disk d).isSome) ∧ InjOn P.disk (Uk.image repk : Set ℕ) := fun Wk Uk repk hEx hRep =>
  (by {
 have hrD : ∀ x ∈ Uk, P.disk (repk x) = some x := fun x hx => (by {
  sO [hRep x, diteThen (hEx x hx)]; exact (cSpe (hEx x hx)).2 })
 have hrW : ∀ d ∈ Uk.image repk, d ∈ Wk := fun d hd => (by {
  rcases mImp hd with ⟨x, hx, rfl⟩; sA [hRep x, diteThen (hEx x hx)] using (cSpe (hEx x hx)).1 })
 exact ⟨hrW, hrD, fun x hx y hy hxy => oInj ((hrD x hx).symm.trans (hxy ▸ hrD y hy)), fun d hd => (by {
  rcases mImp hd with ⟨x, hx, rfl⟩; sO [hrD x hx, isSome_some] }), fun _ hd₁ _ hd₂ heq => (by {
  rcases mImp hd₁ with ⟨x₁, hx₁, rfl⟩; rcases mImp hd₂ with ⟨x₂, hx₂, rfl⟩; rw [hrD x₁ hx₁, hrD x₂ hx₂] at heq;
  cases heq; rfl })⟩ });
 let W₀' := U₀.image rep0; let W₁' := U₁.image rep1; obtain ⟨hW₀'_sub, hrep₀_disk, hrep₀_inj,
 hW₀'_some, hW₀'_inj⟩ := z4 W₀ U₀ rep0 (fun _ hx => (mfmp hx).2) (fun _ => rfl); obtain ⟨hW₁'_sub, hrep₁_disk,
 hrep₁_inj, hW₁'_some, hW₁'_inj⟩ := z4 W₁ U₁ rep1 (fun _ hx => (mfmp hx).2) (fun _ => rfl);
 let z1 (π₀ : PermR C) := (U₀.image (rkM g π₀ id U), U₁.image (rkM g π₀ id U), bTag g π₀ W₀' P.disk gen hW₀'_some
  hW₀'_inj dflt, bTag g π₀ W₁' P.disk gen hW₁'_some hW₁'_inj dflt);
 have hU₀_sub : U₀ ⊆ U := filter_subset _ _ |>.trans sdiff_subset;
 have hU₁_sub : U₁ ⊆ U := filter_subset _ _ |>.trans sdiff_subset |>.trans sdiff_subset; have hid : InjOn id (U : Set
 (FR C)) := fun _ _ _ _ h => h; have z5 : ∀ π₁ ∈ E, ∀ π₂ ∈ E, z1 π₁ = z1 π₂ →
  cC(C) (mRam ⇑(π₁ * g) P'.ram) = cC(C) (mRam ⇑(π₂ * g) P'.ram) := fun π₁ hπ₁ π₂ hπ₂ htag => (by {
 have hA₀ := cA (·.1) htag; have hA₁ := cA (·.2.1) htag; have hW₀'_ord := bTagOrd g E P gen b₀ hInv W₀' (fun
 d hd => ((mBSlots hB _ _ _).mp (inter_subset_left (hW₀'_sub hd))).1) hW₀'_some hW₀'_inj dflt hπ₁ hπ₂ (cA
 (·.2.2.1) htag); have hW₁'_ord := bTagOrd g E P gen b₁ hInv W₁' (fun d hd => ((mBSlots hB _ _ _).mp (inter_subset_left
 (hW₁'_sub hd))).1) hW₁'_some hW₁'_inj dflt hπ₁ hπ₂ (cA (·.2.2.2) htag);
 have z18 : ∀ r < U.card, ∀ x ∈ U, rkM g π₁ id U x = r ↔ rkM g π₂ id U x = r := (by {
 intro r; induction r using strong_induction_on with
 | h r ih => {
 intro hr; obtain ⟨x₁, hx₁, hr₁⟩ := rkMSurj g π₁ id U hid r hr; obtain ⟨x₂, hx₂, hr₂⟩ := rkMSurj g π₂ id U hid r hr;
 have hx_eq : x₁ = x₂ := (by {
 have z8 : ∀ (Uk : Finset (FR C)), Uk ⊆ U → Uk.image (rkM g π₁ id U) = Uk.image (rkM g π₂ id U) → (x₁ ∈ Uk ↔ x₂ ∈ Uk) :=
  fun Uk hUk hAk => (by {
 have hin : ∀ π₀ x₀, x₀ ∈ U → rkM g π₀ id U x₀ = r → (x₀ ∈ Uk ↔ r ∈ Uk.image (rkM g π₀ id U)) := fun π₀ x₀ hx₀ hr₀ =>
  ⟨fun h => mImpr ⟨x₀, h, hr₀⟩, fun h => by {
 rcases mImp h with ⟨x, hx, hrx⟩; rwa [← rkMInj g π₀ id hid (hUk hx) hx₀ (hrx.trans hr₀.symm)] }⟩;
 rw [hin π₁ x₁ hx₁ hr₁, hAk, ← hin π₂ x₂ hx₂ hr₂] }); have hmem₀ := z8 U₀ hU₀_sub hA₀; have hmem₁ := z8 U₁ hU₁_sub hA₁;
 rcases z13 x₁ hx₁ with hx1_o | hx1_0 | hx1_1; {
 have z15 : x₂ ∈ U_old := (z13 x₂ hx₂).elim id (fun h => h.elim (fun h => absurd (hmem₀.mpr h) fun h0 => (mSmp (mfmp
  h0).1).2 hx1_o) (fun h => absurd (hmem₁.mpr h) fun h1 => (mSmp (mSmp (mfmp h1).1).1).2 hx1_o)); by_contra hne
 have hlt1 : π₁ (g x₁) < π₁ (g x₂) := (rkMLt g π₁ id U hid hx₁ hx₂).mp (by
  have : rkM g π₁ id U x₂ ≠ r := fun he => hne (rkMInj g π₁ id hid hx₁ hx₂ (hr₁.trans he.symm))
  have : ¬ rkM g π₁ id U x₂ < r := fun hlt => by { have := (ih _ hlt (lt_trans hlt hr) x₂ hx₂).mp rfl; omega }; omega)
 have hlt2 : π₂ (g x₂) < π₂ (g x₁) := (rkMLt g π₂ id U hid hx₂ hx₁).mp (by
  have : rkM g π₂ id U x₁ ≠ r := fun he => hne (rkMInj g π₂ id hid hx₁ hx₂ (he.trans hr₂.symm))
  have : ¬ rkM g π₂ id U x₁ < r := fun hlt => by { have := (ih _ hlt (lt_trans hlt hr) x₁ hx₁).mpr rfl; omega }; omega)
 obtain ⟨j₁, hj₁⟩ := (mfmp hx1_o).2; obtain ⟨j₂, hj₂⟩ := (mfmp z15).2; have hobs := cA (fun c => c.2 j₁ j₂) (z7 π₁ hπ₁
 π₂ hπ₂); sO [comparisons, mRam, map_some, hj₁, hj₂, decide_eq_decide] at hobs;
 exact absurd (hobs.mp hlt1.le) (not_le_of_gt hlt2) }; {
 exact bRepEq g π₁ π₂ U U₀ W₀' P.disk rep0 dflt hU₀_sub rfl hrep₀_disk hrep₀_inj hW₀'_inj hW₀'_some hA₀ hW₀'_ord hx1_0
  (hmem₀.mp hx1_0) hr₁ hr₂ }; {
 exact bRepEq g π₁ π₂ U U₁ W₁' P.disk rep1 dflt hU₁_sub rfl hrep₁_disk hrep₁_inj hW₁'_inj hW₁'_some hA₁ hW₁'_ord hx1_1
  (hmem₁.mp hx1_1) hr₁ hr₂ } }); subst x₂; intro x hx; exact ⟨fun h => by {
 rw [rkMInj g π₁ id hid hx hx₁ (h.trans hr₁.symm)]; exact hr₂ }, fun h =>
 by { rw [rkMInj g π₂ id hid hx hx₁ (h.trans hr₂.symm)]; exact hr₁ }⟩ }   });
 refine Prod.ext (funext fun i => by sO [comparisons, mRam, isSome_map]) (funext fun i => funext fun j => ?_)
 sO [comparisons, mRam]; cases hi : P'.ram i <;> cases hj : P'.ram j <;> sO [map_none, map_some, decide_eq_decide]
 rename_i x y; have hxU : x ∈ U := mfmpr ⟨mUv _, ⟨i, hi⟩⟩;
 have hyU : y ∈ U := mfmpr ⟨mUv _, ⟨j, hj⟩⟩; have hreq := (z18 _ (rkMLt' g π₁ id U hxU) x hxU).mp rfl;
 have z17 := (z18 _ (rkMLt' g π₁ id U hyU) y hyU).mp rfl; by_cases hxy : x = y; { subst y; sO [le_refl] }; {
 have z6 : ∀ πa : PermR C, πa (g x) ≤ πa (g y) ↔ rkM g πa id U x < rkM g πa id U y := fun πa => ⟨fun h => (rkMLt g πa id
  U hid hxU hyU).mpr (lt_of_le_of_ne h fun he => hxy (g.injective (πa.injective he))), fun h => ((rkMLt g πa id U hid
  hxU hyU).mp h).le⟩; sO [Perm.mul_apply, z6 π₁, z6 π₂, hreq, z17] } });
 have z10 : (E.image (fun π₀ => cC(C) (mRam ⇑(π₀ * g) P'.ram))).card ≤ (E.image z1).card := (by {
  let f : _ → (FM C → Bool) × (FM C → FM C → Bool) := fun t => if h : ∃ π₀ ∈ E, z1 π₀ = t then
   cC(C) (mRam ⇑(cCho h * g) P'.ram) else cC(C) (mRam ⇑g P'.ram); refine (cLeC fun c hc => ?_).trans (card_image_le
   (s := E.image z1) (f := f)); rcases mImp hc with ⟨π₀, hπ₀, rfl⟩; have hex : ∃ π ∈ E, z1 π = z1 π₀ := ⟨π₀, hπ₀, rfl⟩;
  exact mImpr ⟨z1 π₀, mIof _ hπ₀, (by sO [f, diteThen hex]; exact z5 _ (cSpe hex).1 _ hπ₀ (cSpe hex).2)⟩ });
 let P₀ := (range U.card).powersetCard U₀.card; let P₁ := (range U.card).powersetCard U₁.card; let T₀ := E.image (fun π₀
 => bTag g π₀ W₀' P.disk gen hW₀'_some hW₀'_inj dflt); let T₁ := E.image (fun π₀ => bTag g π₀ W₁' P.disk gen hW₁'_some
 hW₁'_inj dflt); have z14 : ∀ (Uk : Finset (FR C)), Uk ⊆ U → ∀ π₀ : PermR C, Uk.image (rkM g π₀ id U) ∈ (range
 U.card).powersetCard Uk.card := fun Uk hUk π₀ => (by {
 sO [mem_powersetCard, subset_iff, mem_image, mem_range]; exact ⟨fun _ ⟨x, hx, heq⟩ => heq ▸ rkMLt' g π₀ id U (hUk hx),
 card_image_of_injOn fun x hx y hy hxy => rkMInj g π₀ id hid (hUk hx) (hUk hy) hxy⟩ }); have z3 : E.image z1 ⊆ P₀ ×ˢ P₁
  ×ˢ T₀ ×ˢ T₁ := fun t ht => (by {
 rcases mImp ht with ⟨π₀, hπ₀, rfl⟩; exact mem_product.mpr ⟨z14 U₀ hU₀_sub π₀, mem_product.mpr ⟨z14 U₁ hU₁_sub π₀,
 mem_product.mpr ⟨mIof _ hπ₀, mIof _ hπ₀⟩⟩⟩ }); have hPR : ∀ (Uk : Finset (FR C)) (Pk : Finset (Finset ℕ)) (Wk' : Finset
 ℕ) (repk : FR C → ℕ) (bk : ℕ), Pk = (range U.card).powersetCard Uk.card → Wk' = Uk.image repk → InjOn repk (Uk : Set _)
  → Wk' ⊆ bSlots cB(C) P.disk bk ∩ wA w → (Pk.card : ℝ) ≤ B12 C ^ cB(C) := (by {
 intro Uk Pk Wk' repk bk hPk hWk hrep hinj; rw [hPk, show (((range U.card).powersetCard Uk.card).card : ℝ) =
 ((U.card.choose Uk.card : ℕ) : ℝ) by sO [card_powersetCard, card_range]]; have z11 : Uk.card ≤ cB(C) := by
  rw [← card_image_of_injOn hrep, ← hWk]; exact (cLeC (hinj.trans inter_subset_left)).trans (bSlotsCard _ _ _)
 exact ((by emc choose_le_choose _ z16) : (U.card.choose Uk.card : ℝ) ≤ cM(C).choose Uk.card).trans (ch12Pow
 bP(C) C.block_le z11) }); have z2 : (E.image z1).card ≤ P₀.card * P₁.card * T₀.card * T₁.card := (by
  have h1 := cLeC z3; sO [card_product] at h1; exact h1.trans_eq (by ring));
 have z9 : ((P₀.card * P₁.card * T₀.card * T₁.card : ℕ) : ℝ) ≤ (B12 C ^ cB(C) * B12 C ^ cB(C)) * (mF W₀ gen * mF W₁
  gen) := (by push_cast; exact (mul_le_mul (mul_le_mul (hPR U₀ P₀ W₀' rep0 b₀ rfl rfl hrep₀_inj hW₀'_sub) (hPR U₁ P₁ W₁'
  rep1 b₁ rfl rfl hrep₁_inj hW₁'_sub) (nCn _) pz) (mul_le_mul ((bTagCard g E W₀' P.disk gen hW₀'_some hW₀'_inj
  dflt).trans (mFSub gen hW₀'_sub)) ((bTagCard g E W₁' P.disk gen hW₁'_some hW₁'_inj dflt).trans (mFSub gen hW₁'_sub))
  (nCn _) (le_trans zero_le_one (le1mF W₀ gen))) (mul_nonneg (nCn _) (nCn _)) pz).trans_eq' (by ring));
 exact (cast_le.mpr (z10.trans z2) : _ ≤ ((P₀.card * P₁.card * T₀.card * T₁.card : ℕ) : ℝ)).trans (z9.trans_eq (by
  rw [← pow_add, show cB(C) + cB(C) = 2 * cB(C) by ring]; ring)) }
private noncomputable def φD (C : Config) (disk : ℕ → Option (FR C)) (gen : ℕ → ℕ) (S : Finset ℕ) : ℝ := ∏ b ∈ S,
  φB cB(C) disk gen b
private theorem le1φD (C : Config) (disk : ℕ → Option (FR C)) (gen : ℕ → ℕ) (S : Finset ℕ) : 1 ≤ φD C disk gen S
 := by classical {
 unfold φD; induction S using Finset.induction with
 | empty => { simp } | @insert b s hb ih => {
  rw [prod_insert hb]; exact one_le_mul_of_one_le_of_one_le (le1φB cB(C) disk gen b) ih }   }
private theorem φDEmp (C : Config) (disk : ℕ → Option (FR C)) (gen : ℕ → ℕ) (S : Finset ℕ) (b : ℕ) (he : ∀ d, d / cB(C)
 = b → disk d = none) : φD C disk gen (insert b S) = φD C disk gen S := by classical {
 by_cases hb : b ∈ S; { rw [insert_eq_of_mem hb] }; {
 unfold φD; rw [prod_insert hb]; have hphi : φB cB(C) disk gen b = 1 := (by {
 have hempty : bSlots cB(C) disk b = ∅ := (by {
 ext d; sO [mBSlots bP(C), notMem_empty, iff_false, not_and]; intro hd; simp [he d hd] });
 simp [φB, hempty, mF, fProd] }); rw [hphi, one_mul] } }
private def DSup (C : Config) (P : StoresR C) (S : Finset ℕ) : Prop := ∀ d, (P.disk d).isSome → d / cB(C) ∈ S
private theorem φD2 (C : Config) (P P' : StoresR C) (gen gen' : ℕ → ℕ) (S : Finset ℕ) (b₀ b₁ : ℕ) (m₀ m₁ : ℝ) (_hm₀ : 0
 ≤ m₀) (hm₁ : 0 ≤ m₁) (hb_ne : b₀ ≠ b₁) (hSup : DSup C P S) (hpb0 : m₀ * φB cB(C) P'.disk gen' b₀ ≤ (2 : ℝ) ^ cB(C) * φB
 cB(C) P.disk gen b₀) (hpb1 : m₁ * φB cB(C) P'.disk gen' b₁ ≤ (2 : ℝ) ^ cB(C) * φB cB(C) P.disk gen b₁) (hDisj : ∀ d, d
 / cB(C) ≠ b₀ → d / cB(C) ≠ b₁ → P'.disk d = P.disk d ∧ gen' d = gen d) : m₀ * m₁ * φD C P'.disk gen' (insert b₀ (insert
 b₁ S)) ≤ (4 : ℝ) ^ cB(C) * φD C P.disk gen S := by classical {
 let S' := insert b₀ (insert b₁ S); let T_rest := S' \ {b₀, b₁}; have hS'_split : S' = insert b₀ (insert b₁ T_rest) :=
  (by {
 ext b; sO [S', T_rest, mem_insert, mem_sdiff, mem_singleton];
 by_cases h0 : b = b₀ <;> by_cases h1 : b = b₁ <;> simp [h0, h1] });
 have hb0_notin : b₀ ∉ insert b₁ T_rest := (by simp [T_rest, hb_ne]);
 have hb1_notin : b₁ ∉ T_rest := (by simp [T_rest]);
 have hdne : ∀ {x d}, x ∈ T_rest → d / cB(C) = x → d / cB(C) ≠ b₀ ∧ d / cB(C) ≠ b₁ := fun {x d} hb hd => hd.symm ▸ ⟨fun
  h => (mSmp hb).2 (by simp [h]), fun h => (mSmp hb).2 (by simp [h])⟩;
 have hrest_eq : ∏ b ∈ T_rest, φB cB(C) P'.disk gen' b = ∏ b ∈ T_rest, φB cB(C) P.disk gen b := prod_congr rfl fun b hb
  => φBEqOn cB(C) (fun d hd => (hDisj d (hdne hb hd).1 (hdne hb hd).2).1) (fun d hd => (hDisj d (hdne hb hd).1 (hdne hb
  hd).2).2) bP(C); have hS'_eq : φD C P.disk gen S' = φD C P.disk gen S := (by {
 have hnone : ∀ b, b ∉ S → ∀ d, d / cB(C) = b → P.disk d = none := fun b hnb d hd => by_contra fun hne => hnb (hd ▸ hSup
  d (isSome_iff_ne_none.mpr hne));
 have e1 : φD C P.disk gen (insert b₁ S) = φD C P.disk gen S := if h : b₁ ∈ S then by rw [insert_eq_of_mem h] else φDEmp
  C P.disk gen S b₁ (hnone b₁ h); have e0 : φD C P.disk gen S' = φD C P.disk gen (insert b₁ S) := if h : b₀ ∈ insert b₁
  S then by { dO [S']; rw [insert_eq_of_mem h] } else by {
 dO [S']; exact φDEmp C P.disk gen (insert b₁ S) b₀ fun d hd => hnone b₀ (fun hs => h (mem_insert_of_mem hs)) d hd };
 exact e0.trans e1 }); rw [← hS'_eq]; change m₀ * m₁ * φD C P'.disk gen' S' ≤ _; unfold φD; rw [hS'_split,
 prod_insert hb0_notin, prod_insert hb1_notin, prod_insert hb0_notin, prod_insert hb1_notin, hrest_eq]; have h22 : (m₀ *
 φB cB(C) P'.disk gen' b₀) * (m₁ * φB cB(C) P'.disk gen' b₁) ≤ (4 : ℝ) ^ cB(C) * (φB cB(C) P.disk gen b₀ * φB cB(C)
 P.disk gen b₁) := (mul_le_mul hpb0 hpb1 (mul_nonneg hm₁ (le_trans zero_le_one (le1φB _ _ _ _))) (mul_nonneg pz
 (le_trans zero_le_one (le1φB _ _ _ _)))).trans_eq (by rw [show (4 : ℝ) = 2 * 2 by nN, mul_pow]; ring); exact ((mlmr h22
 (prod_nonneg fun _ _ => le_trans zero_le_one (le1φB _ _ _ _))).trans_eq (by ring)).trans_eq' (by ring) }
private theorem exMono {Obs : Type*} (obs : (FM C → Option (FR C)) → Obs) (p : Policy C Obs) :
    ∀ {fuel₁ fuel₂ : ℕ} {hist : List Obs} {s : StoresR C} {res : ℕ × StoresR C}, fuel₁ ≤ fuel₂ → execute obs p fuel₁
     hist s = some res → execute obs p fuel₂ hist s = some res
| 0, _, _, _, _, _, h => by simp [execute] at h
| n + 1, fuel₂, hist, s, res, hle, h => by {
 obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hle; rw [show m + (n + 1) = (m + n) + 1 by omega]; sO [execute] at h ⊢;
 cases hp : p (obs s.ram :: hist) with
  | none => { simpa [hp] using h }
  | some a => {
   rw [hp] at h; cases hex : execute obs p n (obs s.ram :: hist) (a.perform s) with
    | none => { simp [hex] at h }
    | some r0 => { dsimp only at h ⊢; rw [hex] at h; rw [exMono obs p (Nat.le_add_left n m) hex]; exact h } }   }
private noncomputable def cBase (C : Config) : ℝ := B12 C ^ (2 * cB(C)) * (4 : ℝ) ^ cB(C)
private theorem p4LeB (C : Config) : (4 : ℝ) ^ cB(C) ≤ cBase C := by {
 unfold cBase; have hnn : 0 ≤ MB C := pz; exact le_mul_of_one_le_left pz (one_le_pow₀ (by lO [hnn])) }
private theorem cIOInv {C : Config} (g : PermR C) (E' : Finset (PermR C)) (P P' : StoresR C) (w : Window C) (gen gen' :
 ℕ → ℕ) (nG : ℕ) (z4 : GOInv C g E' P gen) (hnw : ∀ d, d ∉ wA w → P'.disk d = P.disk d ∧ gen' d = gen d) (z1 : ∀ d,
 (P.disk d).isSome → gen d < nG) (z0 : ∀ d ∈ wA w, gen' d = nG) (z2 : ∀ d₁ d₂ x₁ x₂, d₁ ∈ wA w → d₂ ∈ wA w → P'.disk d₁
 = some x₁ → P'.disk d₂ = some x₂ → ∀ π₁ ∈ E', ∀ π₂ ∈ E', decide (π₁ (g x₁) ≤ π₁ (g x₂)) = decide (π₂ (g x₁) ≤ π₂ (g
 x₂))) : GOInv C g E' P' gen' := by {
 intro d₁ d₂ x₁ x₂ hx₁ hx₂ hb hgen π₁ hπ₁ π₂ hπ₂; by_cases hw₁ : d₁ ∈ wA w; {
 have hg₁ := z0 d₁ hw₁; have hw₂ : d₂ ∈ wA w := (by {
 by_contra hn₂; have z5 : (P.disk d₂).isSome := (by rw [← (hnw d₂ hn₂).1, hx₂]; simp);
 exact Nat.ne_of_lt (z1 d₂ z5) (by rw [← (hnw d₂ hn₂).2, ← hgen, hg₁]) }); exact decide_eq_decide.mp (z2 d₁ d₂ x₁ x₂ hw₁
 hw₂ hx₁ hx₂ π₁ hπ₁ π₂ hπ₂) }; {
 have hw₂ : d₂ ∉ wA w := fun hw2 => (by {
 have z3 : (P.disk d₁).isSome := (by rw [← (hnw d₁ hw₁).1, hx₁]; simp); exact Nat.ne_of_lt (z1 d₁ z3) (by {
 rw [← (hnw d₁ hw₁).2, hgen, z0 d₂ hw2] }) }); exact z4 d₁ d₂ x₁ x₂ ((hnw d₁ hw₁).1 ▸ hx₁) ((hnw d₂ hw₂).1 ▸
 hx₂) hb ((hnw d₁ hw₁).2 ▸ (hnw d₂ hw₂).2 ▸ hgen) π₁ hπ₁ π₂ hπ₂ } }
private theorem cIOCalc (C : Config) (P P' : StoresR C) (gen gen' : ℕ → ℕ) (S S' : Finset ℕ) (B_scale : ℝ) (rC : (PermR
 C) → ℕ) (E : Finset (PermR C)) (z4 : ∀ π₀ ∈ E, 1 ≤ rC π₀) (z3 : ∑ π₀ ∈ E, (cBase C)⁻¹ ^ (rC π₀ - 1) ≤ B_scale * φD C
 P'.disk gen' S') (z2 : B_scale * φD C P'.disk gen' S' ≤ cBase C * φD C P.disk gen S) : ∑ π₀ ∈ E, (cBase C)⁻¹ ^ rC π₀ ≤
 φD C P.disk gen S := by {
 have z0 : 0 < cBase C := (by unfold cBase; have h12 : 0 < B12 C := pz; pzt); have z1 : ∑ π₀ ∈ E, (cBase C)⁻¹ ^ rC π₀ =
  (cBase C)⁻¹ * ∑ π₀ ∈ E, (cBase C)⁻¹ ^ (rC π₀ - 1) := (by {
 rw [mul_sum]; refine sum_congr rfl fun π₀ hπ₀ => ?_; have hc1 := z4 π₀ hπ₀;
 rw [← pow_succ', show rC π₀ - 1 + 1 = rC π₀ by omega] }); rw [z1];
 exact ((mlml z3 pz).trans (mlml z2 pz)).trans_eq (by { rw [← mul_assoc, inv_mul_cancel₀ z0.ne', one_mul] }) }
private theorem cIOPres {C : Config} (P P' : StoresR C) (w : Window C) (gen : ℕ → ℕ) (nG : ℕ) (S : Finset ℕ) (z1 : ∀
  d, d ∉ wA w → P'.disk d = P.disk d) (z0 : ∀ d, (P.disk d).isSome → gen d < nG) (z2 : DSup C P S) :
  let gen' := fun d => if d ∈ wA w then nG else gen d;
  let S' := insert (w.base / cB(C)) (insert (w.base / cB(C) + 1) S); (∀ d, d ∉ wA w → P'.disk d = P.disk d ∧ gen' d =
   gen d) ∧ (∀ d, d / cB(C) ≠ w.base / cB(C) → d / cB(C) ≠ w.base / cB(C) + 1 → P'.disk d = P.disk d ∧ gen' d = gen
   d) ∧ (∀ d, (P'.disk d).isSome → gen' d < nG + 1) ∧ DSup C P' S' := by {
 refine ⟨fun d hn => ⟨z1 d hn, by sO [hn, ↓reduceIte]⟩, fun d hb0 hb1 => ⟨z1 d fun hw => by {
 rcases wADiv w hw with h | h <;> contradiction },
 by sO [show d ∉ wA w from fun hw => by rcases wADiv w hw with h | h <;> contradiction, ↓reduceIte]⟩,
 fun d hd => ?_, fun d hd => ?_⟩; {
 by_cases hw : d ∈ wA w; { sO [hw, ↓reduceIte, Nat.lt_succ_self] };
 { sO [hw, ↓reduceIte]; exact (z0 d (z1 d hw ▸ hd)).trans (Nat.lt_succ_self _) } }; {
 by_cases hw : d ∈ wA w; { rcases wADiv w hw with h | h <;> sO [h, mem_insert, true_or, or_true] };
 { exact mem_insert_of_mem (mem_insert_of_mem (z2 d (z1 d hw ▸ hd))) } } }
private theorem cmp_tree_sum (C : Config) (g : PermR C) (p : Policy C ((FM C → Bool) × (FM C → FM C → Bool))) : ∀ (fuel
 : ℕ) (rC : PermR C → ℕ) (hist : List ((FM C → Bool) × (FM C → FM C → Bool))) (P : (StoresR C)) (gen : ℕ → ℕ) (nG : ℕ)
 (S : Finset ℕ) (E : Finset (PermR C)), (∀ d, (P.disk d).isSome → gen d < nG) → DSup C P S → GOInv C g E P gen → (∀ π₁ ∈
 E, ∀ π₂ ∈ E, cC(C) (mRam ⇑(π₁ * g) P.ram) = cC(C) (mRam ⇑(π₂ * g) P.ram)) → (∀ π₀ ∈ E, ∃ t, execute cC(C) p fuel hist
 (mSt (π₀ * g) P) = some (rC π₀, t) ∧ ∀ i : FR C, t.disk i.val = some i) → ∑ π₀ ∈ E, (cBase C)⁻¹ ^ rC π₀ ≤ φD C P.disk
 gen S := by classical {
 intro fuel; induction fuel with
 | zero => {
 intro rC hist P gen nG S E _ _ _ _ hrun; by_cases hEe : E.Nonempty;
 { obtain ⟨π₀, hπ₀⟩ := hEe; obtain ⟨_, h1, _⟩ := hrun π₀ hπ₀; sO [execute, reduceCtorEq] at h1 };
 { rw [not_nonempty_iff_eq_empty.mp hEe, sum_empty]; exact (pz : (0 : ℝ) ≤ 1).trans (le1φD C P.disk gen S) } }
 | succ fuel ih => {
 intro rC hist P gen nG S E z7 hSup hInv hRamObs hrun; by_cases hEe : E.Nonempty; {
 obtain ⟨π_rep, hπ_rep⟩ := hEe; let obs0 := cC(C) (mRam ⇑(π_rep * g) P.ram); have z3 : ∀ π₀ ∈ E, cC(C) (mRam ⇑(π₀ * g)
 P.ram) = obs0 := fun π₀ hπ₀ => hRamObs π₀ hπ₀ π_rep hπ_rep; have z0 : ∀ π₀ : PermR C, (mSt (π₀ * g) P).ram = mRam ⇑(π₀
 * g) P.ram := fun _ => rfl; cases hp : p (obs0 :: hist) with
     | none => {
 have hE1 : E.card ≤ 1 := card_le_one.mpr fun π₁ hπ₁ π₂ hπ₂ => (by {
 obtain ⟨t₁, he₁, hd₁⟩ := hrun π₁ hπ₁; obtain ⟨t₂, he₂, hd₂⟩ := hrun π₂ hπ₂;
 sO [execute, z0, z3 _ hπ₁, hp, oSIeq, pMIeq] at he₁; sO [execute, z0, z3 _ hπ₂, hp, oSIeq, pMIeq] at he₂;
 refine mul_right_cancel (b := g) (inv_injective (Perm.ext fun i => ?_)); have hi₁ := hd₁ i; have hi₂ := hd₂ i;
 rw [← he₁.2] at hi₁; rw [← he₂.2] at hi₂; sO [mSt, map_eq_some_iff] at hi₁ hi₂; obtain ⟨x, hPx, hx₁⟩ := hi₁; obtain ⟨y,
 hPy, hy₂⟩ := hi₂; rw [hPx] at hPy; obtain rfl := oInj hPy; exact (hx₁ ▸ symm_apply_apply (π₁ * g) x).trans (hy₂ ▸
 symm_apply_apply (π₂ * g) x).symm }); have z8 : ∀ π₀ ∈ E, rC π₀ = 0 := fun π₀ hπ₀ =>
  (by obtain ⟨_, he, _⟩ := hrun π₀ hπ₀; sO [execute, z0, z3 _ hπ₀, hp, oSIeq, pMIeq] at he; exact he.1.symm);
 exact ((sum_congr rfl fun π₀ hπ₀ => show (cBase C)⁻¹ ^ rC π₀ = (1 : ℝ) by sO [z8 π₀ hπ₀, pow_zero]).trans_le
  (by sO [sum_const, nsmul_eq_mul, mul_one]; emc hE1)).trans (le1φD C P.disk gen S) }
     | some a => {
 have z12 : ∀ π₀ ∈ E, a.cost ≤ rC π₀ ∧ ∃ t, execute cC(C) p fuel (obs0 :: hist) (mSt (π₀ * g) (a.perform P)) = some (rC
 π₀ - a.cost, t) ∧ ∀ i : FR C, t.disk i.val = some i := fun π₀ hπ₀ => (by {
 obtain ⟨t, he, hd⟩ := hrun π₀ hπ₀; sO [execute, z0, z3 π₀ hπ₀, hp] at he; rw [mStPerf];
 cases hex : execute cC(C) p fuel (obs0 :: hist) (a.perform (mSt (π₀ * g) P)) with
 | none => { rw [hex] at he; sO [map_none, reduceCtorEq] at he } | some res => {
 rw [hex] at he;
 sO [map_some, oSIeq, pMIeq] at he; obtain ⟨hc, rfl⟩ := he;
 exact ⟨om, res.2, (by rw [← hc, Nat.add_sub_cancel_left]), hd⟩ } });
 have z1 : ∀ π₀ ∈ E, ∃ t, execute cC(C) p fuel (obs0 :: hist) (mSt (π₀
 * g) (a.perform P)) = some (rC π₀ - a.cost, t) ∧ ∀ i : FR C, t.disk i.val = some i := fun π₀ hπ₀ => (z12 π₀ hπ₀).2;
 have z2 : ∀ π₀ ∈ E, a.cost ≤ rC π₀ := fun π₀ hπ₀ => (z12 π₀ hπ₀).1; cases a with
       | rearrange src => {
 have hRam' : ∀ π₁ ∈ E, ∀ π₂ ∈ E, cC(C) (mRam ⇑(π₁ * g) ((aR src).perform P).ram) = cC(C) (mRam ⇑(π₂ * g) ((aR
 src).perform P).ram) := fun π₁ hπ₁ π₂ hπ₂ => Prod.ext (funext fun j => by {
 rcases hsi : src j with _ | a; { sO [comparisons, mRam, Action.perform, hsi, bind_none, map_none] }; {
 sO [comparisons, mRam, Action.perform, hsi, bind_some]; exact cA (fun c => c.1 a) (hRamObs π₁ hπ₁ π₂ hπ₂) } }) (funext
 fun i => funext fun j => by {
 rcases hsi : src i with _ | i' <;> rcases hsj : src j with _ | j';
 { sO [comparisons, mRam, Action.perform, hsi, hsj, bind_none, map_none] };
 { sO [comparisons, mRam, Action.perform, hsi, hsj, bind_none, bind_some, map_none] }; {
 sO [comparisons, mRam, Action.perform, hsi, hsj, bind_none, bind_some, map_none]; cases P.ram i' <;> rfl }; {
 sO [comparisons, mRam, Action.perform, hsi, hsj, bind_some]; exact cA (fun c => c.2 i' j') (hRamObs π₁ hπ₁ π₂ hπ₂) } }
 ); exact ih rC (obs0 :: hist) ((aR src).perform P) gen nG S E z7 hSup hInv hRam' z1 }
       | output w erase => {
 let P' := (aO w erase).perform P; let gen' := fun d => if d ∈ wA w then nG else gen d; let b₀ := w.base / cB(C);
 let b₁ := b₀ + 1; let S' := insert b₀ (insert b₁ S);
 obtain ⟨hnw, z11, z7', hSup'⟩ := cIOPres P P' w gen nG S (fun d hn => by
   dO [P', Action.perform]; exact extAp _ _ _ fun ⟨i, hi⟩ => by subst hi; exact hn (mIof _ (mUv _))) z7 hSup; have hInv'
  := cIOInv g E P P' w gen gen' nG hInv hnw z7 (fun d hd => (by sO [gen', hd, ↓reduceIte])) fun d₁ d₂ x₁ x₂ hw₁ hw₂ hx₁
  hx₂ π₁ hπ₁ π₂ hπ₂ => (by {
 rcases mImp hw₁ with ⟨i₁, _, rfl⟩; rcases mImp hw₂ with ⟨i₂, _, rfl⟩;
 have hp' : ∀ i, P'.disk (w.address i) = P.ram (w.ram i) := fun i =>
  (by dO [P', Action.perform]; exact w.address_injective.extend_apply _ _ _);
 sA [comparisons, mRam, (hp' i₁) ▸ hx₁, (hp' i₂) ▸ hx₂, map_some, Perm.mul_apply] using cA (fun c => c.2 (w.ram i₁)
  (w.ram i₂)) (hRamObs π₁ hπ₁ π₂ hπ₂) });
 have hRam' : ∀ π₁ ∈ E, ∀ π₂ ∈ E, cC(C) (mRam ⇑(π₁ * g) P'.ram) = cC(C) (mRam ⇑(π₂ * g) P'.ram) := fun π₁ hπ₁ π₂ hπ₂ =>
  (by {
 have z9 : ∀ j, P'.ram j = P.ram j ∨ P'.ram j = none := fun j => (by {
 by_cases hj : ∃ i, w.ram i = j; {
  obtain ⟨i, rfl⟩ := hj;
  have ha : P'.ram (w.ram i) = if erase then none else P.ram (w.ram i) := (by {
   dO [P', Action.perform]; exact w.ram.injective.extend_apply _ _ _ });
  cases erase <;> sO [ha, ↓reduceIte, fEqT, or_true, true_or] }; {
  left; dO [P', Action.perform]; exact extAp _ _ _ hj } }
  ); refine Prod.ext (funext fun j => (z9 j).elim (fun h =>
 (by sO [comparisons, mRam, h]; exact cA (fun c => c.1 j) (hRamObs π₁ hπ₁ π₂ hπ₂))) (fun h =>
 (by sO [comparisons, mRam, h, map_none]))) (funext fun j₁ => funext fun j₂ => by {
 rcases z9 j₁ with h1 | h1 <;> rcases z9 j₂ with h2 | h2 <;> sO [comparisons, mRam, h1, h2, map_none];
 { exact cA (fun c => c.2 j₁ j₂) (hRamObs π₁ hπ₁ π₂ hπ₂) }; { cases P.ram j₁ <;> rfl } }) });
 have z5 := φD2 C P P' gen gen' S b₀ b₁ 1 1 zero_le_one zero_le_one om hSup
  (by sA [one_mul] using φBOut w P.disk P'.disk gen gen' nG b₀ (fun d _ => hnw d) z7 (fun d hd => (by sO [gen', hd,
  ↓reduceIte]))) (by sA [one_mul] using φBOut w P.disk P'.disk gen gen' nG b₁ (fun d _ => hnw d) z7 (fun d hd => (by sO
  [gen', hd, ↓reduceIte]))) z11;
 exact cIOCalc C P P' gen gen' S S' 1 rC E (fun π₀ hπ₀ => by sA [Action.cost] using z2 π₀ hπ₀) (by {
  sA [one_mul] using ih (fun π₀ => rC π₀ - 1) (obs0 :: hist) P' gen' (nG + 1) S' E z7' hSup' hInv' hRam' fun π₀
   hπ₀ => by dO [P']; sA [Action.cost] using z1 π₀ hπ₀ })
  (by rw [one_mul, one_mul] at z5; exact (one_mul _).trans_le (z5.trans
  (mlmr (p4LeB C) (le_trans zero_le_one (le1φD C P.disk gen S))))) }
       | input w erase => {
 let P' := (aI w erase).perform P; let gen' := fun d => if d ∈ wA w then nG else gen d; let b₀ := w.base / cB(C);
 let b₁ := b₀ + 1; let S' := insert b₀ (insert b₁ S);
  obtain ⟨hnw, z11, z7', hSup'⟩ := cIOPres P P' w gen nG S (fun d hn => (by {
   dO [P', Action.perform]; exact extAp _ _ _ fun ⟨i, hi⟩ => by subst hi; exact hn (mIof _ (mUv _)) })) z7 hSup
 let z10 (π₀ : PermR C) := cC(C) (mRam ⇑(π₀ * g) P'.ram)
 have z6 : ∀ σ ∈ E.image z10, ∑ π₀ ∈ E.filter (fun π => z10 π = σ), (cBase C)⁻¹ ^ (rC π₀ - 1) ≤ φD C P'.disk gen' S'
  := fun σ _ => (by {
  let Eσ := E.filter (fun π => z10 π = σ)
  exact ih (fun π₀ => rC π₀ - 1) (obs0 :: hist) P' gen' (nG + 1) S' Eσ z7' hSup' (cIOInv g Eσ P P' w gen gen' nG
    (fun d₁ d₂ x₁ x₂ hx₁ hx₂ hb hg π₁ h₁ π₂ h₂ => hInv d₁ d₂ x₁
   x₂ hx₁ hx₂ hb hg π₁ (mfmp h₁).1 π₂ (mfmp h₂).1) hnw z7 (fun d hd => (by sO [gen', hd, ↓reduceIte])) fun d₁ d₂ x₁ x₂
   hw₁ hw₂ hx₁ hx₂ π₁ hπ₁ π₂ hπ₂ => by {
    rcases mImp hw₁ with ⟨i₁, _, hi₁⟩; rcases mImp hw₂ with ⟨i₂, _, hi₂⟩
    have hrm : ∀ i d, w.address i = d → P'.ram (w.ram i) = P.disk d ∧ P'.disk (w.address i) = if erase then none else
     P.disk (w.address i) := fun i d hd => ⟨(by {
      dO [P', Action.perform]; rw [← hd]; exact w.ram.injective.extend_apply _ _ _ }),
      (by dO [P', Action.perform]; exact w.address_injective.extend_apply _ _ _)⟩
    have hdeq : ∀ i d x, w.address i = d → P'.disk d = some x → (P'.disk (w.address i) = if erase then none else
     P.disk (w.address i)) → P.disk d = some x := fun i d x hi hx hact => by {
     rw [← hi] at hx ⊢; cases he : erase <;>
     sO [he, fEqT, ↓reduceIte] at hact; exact hact.symm.trans hx; sO [hact, reduceCtorEq] at hx }
    sA [z10, comparisons, mRam, map_some, Perm.mul_apply, (hrm i₁ d₁ hi₁).1.trans (hdeq i₁ d₁ x₁ hi₁ hx₁ (hrm i₁ d₁
     hi₁).2), (hrm i₂ d₂ hi₂).1.trans (hdeq i₂ d₂ x₂ hi₂ hx₂ (hrm i₂ d₂ hi₂).2)] using cA (fun c => c.2 (w.ram i₁)
     (w.ram i₂)) ((mfmp hπ₁).2.trans (mfmp hπ₂).2.symm) }) (fun π₁ h1 π₂ h2 => (mfmp h1).2.trans (mfmp h2).2.symm)
   (fun π₀ hπ₀ => (by dO [P']; sA [Action.cost] using z1 π₀ (mfmp hπ₀).1)) })
 have z4 : ∀ d, d ∈ wA w → (erase = true → P'.disk d = none) ∧ (erase = false → P'.disk d = P.disk d ∧ gen' d = nG) :=
  fun d hd => by {
   rcases mImp hd with ⟨i, _, rfl⟩
   have hact : P'.disk (w.address i) = if erase then none else P.disk (w.address i) :=
    (by dO [P', Action.perform]; exact w.address_injective.extend_apply _ _ _);
   exact ⟨(fun ht => by sO [hact, ht, ↓reduceIte]), fun hf => ⟨(by sO [hact, hf, fEqT, ↓reduceIte]),
    (by sO [gen', hd, ↓reduceIte])⟩⟩ }
 let W₀ := bSlots cB(C) P.disk b₀ ∩ wA w; let W₁ := bSlots cB(C) P.disk b₁ ∩ wA w
 have z5 := φD2 C P P' gen gen' S b₀ b₁ (mF W₀ gen) (mF W₁ gen) (le_trans zero_le_one (le1mF W₀ gen)) (le_trans
  zero_le_one (le1mF W₁ gen)) om hSup (φBIn w erase P.disk P'.disk gen gen' nG b₀ (fun d _ => hnw d) (fun d hd _ => z4 d
  hd) z7) (φBIn w erase P.disk P'.disk gen gen' nG b₁ (fun d _ => hnw d) (fun d hd _ => z4 d hd) z7) z11
 refine cIOCalc C P P' gen gen' S S' (B12 C ^ (2 * cB(C)) * (mF W₀ gen * mF W₁ gen)) rC E (fun π₀ hπ₀ => by
  sA [Action.cost] using z2 π₀ hπ₀) (by {
  rw [← sum_fiberwise_of_maps_to (fun π hπ => mIof z10 hπ)]; exact
   ((sum_le_sum z6).trans (by rw [sum_const, nsmul_eq_mul])).trans ((mlmr (inBrBd g E P w erase gen hInv hRamObs)
   (le_trans zero_le_one (le1φD C P'.disk gen' S'))).trans_eq (by ring)) }) (by {
  rw [show cBase C = B12 C ^ (2 * cB(C)) * (4 : ℝ) ^ cB(C) by unfold cBase; ring, mul_assoc]
  exact (mlml z5 pz).trans_eq (by ring) }) } } };
 { rw [not_nonempty_iff_eq_empty.mp hEe, sum_empty]; exact (pz : (0 : ℝ) ≤ 1).trans (le1φD C P.disk gen S) } } }
private theorem ltCDiv {d N B : ℕ} (hB : 1 ≤ B) (hd : d < N) : d / B < cDiv N B := by {
 unfold cDiv; have hdiv := div_add_mod d B; have hlt : (d / B + 1) * B ≤ N + B - 1 := (by {
 have := mod_lt d hB; rw [Nat.add_mul, Nat.one_mul, nMC (d / B) B]; omega }); exact (le_div_iff_mul_le hB).mpr hlt }
private theorem logS0Ge (C : Config) (hge : 32 * cB(C) ≤ cN(C)) : (cN(C) : ℝ) / 2 * lNB C ≤ log ((univ.image (sBP
 C)).card : ℝ) := by {
 have hB : (0 : ℝ) < cB(C) := cPos' bP(C); have hNB32 : (32 : ℝ) ≤ NB C := (le_div_iff₀ hB).mpr (by emc hge); have z1 :
  pNB C ≤ ((cN(C) : ℝ) / (3 * cB(C))) ^ 2 := (by {
 set X := (cN(C) : ℝ) / (3 * cB(C)); have hX : (4 : ℝ) ≤ X := (by rw [show X = NB C / 3 by ring]; lO [hNB32]);
 have hmul : X * 4 ≤ X ^ 2 := (by rw [pow_two]; exact mlml hX (by lO [hX])); have h1 : pNB C = 1 + 3 * X := (by ring);
 lO [hmul, hX, h1] }); have z2 := lLeL (by lO [hNB32] : 0 < pNB C) z1; rw [log_pow] at z2;
 have z0 : (0 : ℝ) < cN(C) := cPos' (by have := bP(C); omega); have z3 := lLeL (pow_pos (div_pos z0 pz) _) (S0CardGe C);
 rw [log_pow] at z3; have hmul := mlml z2 (pz : (0 : ℝ) ≤ cN(C) / 2); lO [hmul, z3] }
private theorem scMulLog (C : Config) : sSc C * (cB(C) * lMB C) = cN(C) * lNB C := by
 have hB : (0 : ℝ) < cB(C) := cPos' bP(C); have z0 : 0 < lMB C := log_pos (by
   have h1 : (1 : ℝ) ≤ MB C := (one_le_div hB).mpr (by emc C.block_le); lO [h1])
 unfold sortingScale; rw [show ((NB C)
 * lNB C / lMB C) * (cB(C) * lMB C) = (NB C * cB(C)) * lNB C * (lMB C / lMB C) by ring,
 div_mul_cancel₀ _ hB.ne', div_self z0.ne', mul_one]
private theorem avgGeLow (C : Config) (cost : PermR C → ℕ) (K₀ : ℕ) (z6 : ℝ) (_z4 : 0 ≤ z6) (hK₀ : z6 ≤ (K₀ : ℝ) +
  1) (z9 : letI := Classical.decPred (HBlock C); ∀ g ∈ univ.filter (fun g : PermR C => HBlock C g), (((univ.image (sBP
  C)).filter fun π₀ => cost (π₀ * g) ≤ K₀).card : ℝ) ≤ ((univ.image (sBP C)).card : ℝ) / 2) : (1 / 2 : ℝ) * z6 ≤
  average C cost := by classical {
 let S0 := univ.image (sBP C); let H := univ.filter (fun g : PermR C => HBlock C g); obtain ⟨hinj, z5, _⟩ := S0Coset C;
 have z7 : ∀ g ∈ H, ∑ π₀ ∈ S0, (cost (π₀ * g) : ℝ) ≥ (1 / 2 : ℝ) * z6 * (S0.card : ℝ) := fun g hg => (by {
 let Low := S0.filter fun π₀ => cost (π₀ * g) ≤ K₀; let High := S0.filter fun π₀ => K₀ + 1 ≤ cost (π₀ * g); have hU :
  Low ∪ High = S0 := (by {
 ext π; sO [Low, High, mem_union, mem_filter]; exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1), fun h =>
 by { by_cases hc : cost (π * g) ≤ K₀; exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, om⟩ }⟩ }); have z3 : (S0.card : ℝ) / 2 ≤
  (High.card : ℝ) := (by {
 have hcd : Low.card + High.card = S0.card :=
  (by rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => om), hU])
 lO [(by emc hcd : (Low.card : ℝ) + High.card = S0.card), z9 g hg] }); have hs1 : (High.card : ℝ) * ((K₀ : ℝ) + 1) ≤
  ∑ π₀ ∈ S0, (cost (π₀ * g) : ℝ) := (by {
  have := (sum_le_sum fun π₀ hπ₀ => (by emc (mfmp hπ₀).2) : ∑ _π₀ ∈ High, ((K₀ : ℝ) + 1) ≤ ∑ π₀ ∈ High, (cost (π₀ *
   g) : ℝ)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => nCn _);
  rw [sum_const, nsmul_eq_mul] at this; exact this });
 exact ((by ring : (1 / 2 : ℝ) * z6 * (S0.card : ℝ) = z6 * ((S0.card : ℝ) / 2)).le.trans (mul_le_mul hK₀ z3 pz
  pz)).trans ((mul_comm _ _).le.trans hs1) }); have z0 : (1 / 2 : ℝ) * z6 * (S0.card * H.card : ℝ) ≤ ∑ π : PermR C,
  (cost π : ℝ) := (by {
  rw [← (by {
   rw [← sum_image (g := fun x : PermR C × PermR C => x.1 * x.2) (f := fun π => (cost π : ℝ)) hinj]
   exact sum_subset (subset_univ _) fun π _ hnot => False.elim (hnot (z5 (mUv π))) } :
   ∑ x ∈ S0 ×ˢ H, (cost (x.1 * x.2) : ℝ) = ∑ π : PermR C, (cost π : ℝ)), sum_product_right]
  exact (le_of_eq (by rw [sum_const, nsmul_eq_mul]; ring)).trans (sum_le_sum z7) });
 have z1 : S0.card * H.card = Fintype.card (PermR C) := (by {
  rw [← card_product, ← card_image_of_injOn hinj]; exact cA Finset.card (eq_univ_iff_forall.mpr fun π => z5 (mUv π)) });
 unfold average; rw [le_div_iff₀ (cPos' Fintype.card_pos),
  ← (by emc z1 : (S0.card : ℝ) * H.card = (Fintype.card (PermR C) : ℝ))]; exact z0 }
private theorem s0_pow_le_half (C : Config) (hge : 32 * cB(C) ≤ cN(C)) (K₀ : ℕ) (B : ℝ) (z6 : 0 < B) (hKm : (K₀ : ℝ) *
 log B ≤ (1 / 4 : ℝ) * cN(C) * lNB C) : B ^ K₀ ≤ ((univ.image (sBP C)).card : ℝ) / 2 := by {
 have hB : (0 : ℝ) < cB(C) := cPos' bP(C); have z2 : (0 : ℝ) < (univ.image (sBP C)).card := (pow_pos (div_pos (cPos'
 (by have := (bPos C); omega)) pz) _).trans_le (S0CardGe C); have z5 : log 2 ≤ 1 := (lLeL (by nN)
 (by lO [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1)).trans (by rw [log_exp]); have z4 : (1 : ℝ) ≤ lNB C := (log_exp
 1).symm.le.trans (lLeL (exp_pos 1)
 (by have h32 := (le_div_iff₀ hB).mpr (by emc hge : (32 : ℝ) * cB(C) ≤ cN(C)); lO [h32, re1Le4]));
 have z7 : (32 : ℝ) ≤ cN(C) := (by emc le_trans (Nat.le_mul_of_pos_right 32 bP(C)) hge); have z1 : (32 : ℝ) ≤ (cN(C) :
 ℝ) * lNB C := (by sA [mul_one] using mul_le_mul z7 z4 zero_le_one pz); exact (log_le_log_iff (pow_pos z6 K₀) (half_pos
 z2)).mp (by rw [log_pow, log_div z2.ne' (by nN)]; lO [hKm, logS0Ge C hge, z5, z1]) }
private theorem cLbPow (C : Config) (hge : 32 * cB(C) ≤ cN(C)) (K₀ : ℕ) (hK₀_le : (K₀ : ℝ) ≤ (1 / 48 : ℝ) * sSc C) :
 (cBase C) ^ K₀ ≤ ((univ.image (sBP C)).card : ℝ) / 2 := by {
 have hB : (0 : ℝ) < cB(C) := cPos' bP(C); have hm_ge1 : (1 : ℝ) ≤ MB C := (one_le_div hB).mpr (by emc C.block_le);
 have h1p : (2 : ℝ) ≤ pMB C := (by lO [hm_ge1]); have z0 : cBase C ≤ pMB C ^ (12 * cB(C)) := (by {
 have h16 := pLePL (by nN) h1p 4; norm_num at h16;
 have h16m : 16 * pMB C ≤ pMB C ^ 5 := (by { rw [pow_succ]; exact mlmr h16 (by lO [h1p] : (0 : ℝ) ≤ pMB C) });
 have h4 : (4 : ℝ) ≤ pMB C ^ 2 := (by { have := pLePL (by nN) h1p 2; norm_num at this; exact this }); unfold cBase;
 refine (mul_le_mul (pLePL pz (by lO [h16m, h1p] : B12 C ≤ pMB C ^ 5) _) (pLePL pz h4 _) pz pz).trans_eq ?_;
 rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring }); have z1 : 0 < cBase C := lt_of_lt_of_le pz (p4LeB C);
 have hlp := lLeL z1 z0; rw [log_pow, cast_mul, Nat.cast_ofNat] at hlp;
 have h1 : (K₀ : ℝ) * ((12 : ℝ) * cB(C) * lMB C) ≤ (1 / 4 : ℝ) * cN(C) * lNB C := (mlmr hK₀_le (mul_nonneg pz (lNn
  (by lO [hm_ge1])))).trans (by rw [show ((1 / 48 : ℝ) * sSc C) * ((12 : ℝ) * cB(C) * lMB C) = (1 / 4 : ℝ) * (sSc C *
  (cB(C) * lMB C)) by ring, scMulLog C]; exact le_of_eq (by ring)); exact s0_pow_le_half C hge K₀ (cBase C) z1 (le_trans
 (mlml hlp (nCn K₀)) h1)  }
private theorem cmp_lb (C : Config) (p : Policy C ((FM C → Bool) × (FM C → FM C → Bool))) (cost : PermR C → ℕ) (hs :
 SortsAtCost C cC(C) p cost) (hN : 16 ≤ cN(C)) (hM : 2 ≤ cM(C)) : (1 / 400 : ℝ) * sSc C ≤ average C cost
 := by classical {
 by_cases hlt : cN(C) < 32 * cB(C); { exact smNAvgLb C cC(C) p cost hs hN hM hlt };
 have z9 : 32 * cB(C) ≤ cN(C) := le_of_not_gt hlt;
 have z6 : 0 ≤ sSc C := (div_nonneg (nCn _) (cPos' bP(C)).le).trans (sScGe C); let K₀ : ℕ := Nat.floor ((1 / 48 : ℝ) *
 sSc C); have hK₀_le : (K₀ : ℝ) ≤ (1 / 48 : ℝ) * sSc C := Nat.floor_le (mul_nonneg (by nN) z6); have hK₀_ge : (1 / 96 :
 ℝ) * sSc C ≤ (K₀ : ℝ) + 1 := (by have hlt' := Nat.lt_floor_add_one ((1 / 48 : ℝ) * sSc C); lO [hlt', z6]);
 have z0 := cLbPow C z9 K₀ hK₀_le; have hlow : ∀ g ∈ univ.filter (fun g : PermR C => HBlock C g), (((univ.image (sBP
 C)).filter fun π₀ => cost (π₀ * g) ≤ K₀).card : ℝ) ≤ ((univ.image (sBP C)).card : ℝ) / 2 := fun g hg => (by {
 let S0 := univ.image (sBP C); obtain ⟨_, _, z5⟩ := S0Coset C;
 let F_max := univ.sup' univ_nonempty fun π : PermR C => cCho (hs π); have z3 : ∀ π₀ ∈ S0, ∃ t, execute cC(C) p F_max []
  (mSt (π₀ * g) (file C id)) = some (cost (π₀ * g), t) ∧ ∀ i : FR C, t.disk i.val = some i := fun π₀ _ => (by {
 obtain ⟨t, hex, _, z8⟩ := cSpe (hs (π₀ * g)); exact ⟨t,
 (by dO [mSt, file]; congr 1; funext d; sIf <;> rfl : mSt (π₀ * g) (file C id) = file C (π₀ * g)) ▸ exMono cC(C) p
 (Finset.le_sup' _ (mUv _)) hex, z8⟩ }); let S_init := range (cDiv cN(C) cB(C)); have z2 : DSup C (file C id) S_init :=
  fun d hd => (by {
 sO [file] at hd; split_ifs at hd with h; exact mem_range.mpr (ltCDiv bP(C) h);
 exact absurd hd (by sO [isSome_none, fEqT, not_false_eq_true]) }); have z1 : GOInv C g S0 (file C id) (fun _ => 0) :=
  fun d₁ d₂ x₁ x₂ hx₁ hx₂ hb _ π₁ hπ₁ π₂ hπ₂ => (by {
 sO [file] at hx₁ hx₂; by_cases h1 : d₁ < cN(C) <;> [skip; (sO [h1, ↓reduceDIte, reduceCtorEq] at hx₁)];
 by_cases h2 : d₂ < cN(C) <;> [skip; (sO [h2, ↓reduceDIte, reduceCtorEq] at hx₂)];
 obtain rfl := oInj (by sA [h1, ↓reduceDIte, id_eq] using hx₁ : some ⟨d₁, h1⟩ = some x₁);
 obtain rfl := oInj (by sA [h2, ↓reduceDIte, id_eq] using hx₂ : some ⟨d₂, h2⟩ = some x₂); have hgx : (g ⟨d₁, h1⟩).val /
  cB(C) = (g ⟨d₂, h2⟩).val / cB(C) := (by { have hg' := (mfmp hg).2; rw [hg' ⟨d₁, h1⟩, hg' ⟨d₂, h2⟩]; exact hb });
 rcases lt_trichotomy (g ⟨d₁, h1⟩) (g ⟨d₂, h2⟩) with hlt' | heq' | hgt';
 { exact iff_of_true (z5 π₁ hπ₁ _ _ hgx hlt').le (z5 π₂ hπ₂ _ _ hgx hlt').le };
 { exact heq' ▸ iff_of_true le_rfl le_rfl }; {
 have h1' := z5 π₁ hπ₁ _ _ hgx.symm hgt'; have h2' := z5 π₂ hπ₂ _ _ hgx.symm hgt';
 exact iff_of_false (not_le_of_gt h1') (not_le_of_gt h2') } }); have z10 := cmp_tree_sum C g p F_max (fun π₀ => cost (π₀
 * g)) [] (file C id) (fun _ => 0) 1 S_init S0 (fun _ _ => Nat.zero_lt_one) z2 z1 (fun _ _ _ _ =>
 (by sO [comparisons, mRam, file, map_none])) z3;
 have z7 : φD C (file C id).disk (fun _ => 0) S_init = 1 := prod_eq_one fun b _ => φB1 cB(C) _ _ b 0 fun _ _ => rfl;
 rw [z7] at z10; have hbase_ge2 : (2 : ℝ) ≤ cBase C := (by {
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ cB(C) :=
  (by sA [pow_one] using pow_le_pow_right₀ (by nN : (1 : ℝ) ≤ 4) bP(C)); have hp := p4LeB C; lO [h4, hp] })
 let Low := S0.filter fun π₀ => cost (π₀ * g) ≤ K₀; have z11 : (Low.card : ℝ) * (cBase C)⁻¹ ^ K₀ ≤ 1 :=
  ((by sO [sum_const, nsmul_eq_mul] : (Low.card : ℝ) * (cBase C)⁻¹ ^ K₀ = ∑ _π₀ ∈ Low, _).trans_le (sum_le_sum fun π₀
  hπ₀ => pow_le_pow_of_le_one pz (inv_le_one_of_one_le₀ (by lO [hbase_ge2])) (mfmp hπ₀).2)).trans
  ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pz).trans z10);
 rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by lO [hbase_ge2]) K₀)] at z11;
 exact (by lO [z11] : (Low.card : ℝ) ≤ (cBase C) ^ K₀).trans z0 }); have havg := avgGeLow C cost K₀ ((1 / 96 : ℝ) * sSc
 C) (mul_nonneg (by nN) z6) hK₀_ge hlow; lO [havg, z6] }
/-! ### Rank-Aware Permuting Lower Bound (`perm_lb`), `sorting_io_bounds`, & Regime Crossovers -/
private theorem prodEqMul {n : ℕ} (g π₁ π₂ : Perm (Fin n)) (S : Finset (Fin n)) (hS : ∀ x ∈ S, g x ∈ S) (h1 : ∀ i ∈ S, ∀
 j ∈ S, i < j → π₁ i < π₁ j) (h2 : ∀ i ∈ S, ∀ j ∈ S, i < j → π₂ i < π₂ j) (heq : S.image (fun x => π₁ (g x)) = S.image
 (fun x => π₂ (g x))) : ∀ x ∈ S, π₁ x = π₂ x := by {
 have z1 : S.image g = S := eq_of_subset_of_card_le (fun y hy => by {
 rcases mImp hy with ⟨x, hx, rfl⟩; exact hS x hx }) (by rw [card_image_of_injective _ g.injective]);
 have z3 : S.image π₁ = S.image π₂ := (by rw [← z1]; sA [image_image, Function.comp_def] using heq); intro x hx;
 have z0 : ∀ (π : Perm (Fin n)), (∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j) → (S.filter (· < x)).card = ((S.image π).filter
 (· < π x)).card := fun π hmono => card_bij (fun y _ => π y) (fun y hy => mfmpr ⟨mIof _ (mfmp hy).1, hmono y (mfmp hy).1
 x hx (mfmp hy).2⟩) (fun _ _ _ _ he => π.injective he) (fun z hz => (by {
 rcases mfmp hz with ⟨hzI, hlt⟩; rcases mImp hzI with ⟨y, hy, rfl⟩; exact ⟨y, mfmpr ⟨hy, by {
 rcases lt_trichotomy y x with h | rfl | h; exact h; exact absurd hlt (lt_irrefl _);
 exact absurd hlt (not_lt_of_gt (hmono x hx y hy h)) }⟩, rfl⟩ }));
 have z2 : ((S.image π₂).filter (· < π₁ x)).card = ((S.image π₂).filter (· < π₂
 x)).card := (by conv_lhs => rw [← z3]; exact (z0 π₁ h1).symm.trans (z0 π₂ h2));
 rcases lt_trichotomy (π₁ x) (π₂ x) with hlt | heq' | hgt
 { exact absurd z2 (Nat.ne_of_lt (fltCardLt (S.image π₂) (· < π₁ x) (· < π₂ x) (fun _ _ hz => hz.trans hlt)
   (z3 ▸ mIof _ hx) (lt_irrefl _) hlt)) }; exact heq'
 exact absurd z2.symm (Nat.ne_of_lt (fltCardLt (S.image π₂) (· < π₂ x) (· < π₁ x) (fun _ _ hz => hz.trans hgt)
  (mIof _ hx) (lt_irrefl _) hgt)) }
private structure PSDesc (N L : ℕ) where
  rS : Finset (Fin N)
  dB : Fin L → Finset (Fin N) deriving DecidableEq
private theorem nAdd1Le2p : ∀ b : ℕ, b + 1 ≤ 2 ^ b | 0 => by nN | b + 1 => by have := nAdd1Le2p b; rw [pow_succ']; omega
private noncomputable def pBIn (C : Config) (L : ℕ) (desc : PSDesc cN(C) L) : Finset (PSDesc cN(C) L) := by classical
 exact ((((univ : Finset (Fin L × Fin L)) ×ˢ ((desc.rS.powerset.filter (fun U => U.card ≤ cB(C))).biUnion fun U =>
  U.powerset.image fun U₀ => (U, U₀))).image fun ⟨⟨b₀, b₁⟩, ⟨U, U₀⟩⟩ => ⟨desc.rS \ U, fun b => if b = b₀ then desc.dB b
  ∪ U₀ else if b = b₁ then desc.dB b ∪ (U \ U₀) else desc.dB b⟩).filter fun d => d.rS.card ≤ cM(C) ∧ ∀ b, (d.dB b).card
  ≤ cB(C))
private noncomputable def pBOut (C : Config) (L : ℕ) (desc : PSDesc cN(C) L) : Finset (PSDesc cN(C) L) := by classical
 exact ((((univ : Finset (Fin L × Fin L)).biUnion fun p => ((desc.dB p.1).powerset ×ˢ (desc.dB p.2).powerset).image fun
  ⟨U₀, U₁⟩ => (p.1, p.2, U₀, U₁)).image fun ⟨b₀, b₁, U₀, U₁⟩ => ⟨desc.rS ∪ U₀ ∪ U₁, fun b => if b = b₀ then desc.dB b \
  U₀ else if b = b₁ then desc.dB b \ U₁ else desc.dB b⟩).filter fun d => d.rS.card ≤ cM(C) ∧ ∀ b, (d.dB b).card ≤
  cB(C))
private noncomputable def pBSteps (C : Config) (L : ℕ) (desc : PSDesc cN(C) L) : Finset (PSDesc cN(C) L) :=
  {desc} ∪ (pBIn C L desc ∪ pBOut C L desc)
private noncomputable def pBSet (C : Config) (L : ℕ) (desc₀ : PSDesc cN(C) L) : ℕ → Finset (PSDesc cN(C) L)
| 0 => {desc₀}
| k + 1 => (pBSet C L desc₀ k).biUnion (pBSteps C L)
private theorem pBStepsLe (C : Config) {L : ℕ} (hL : 1 ≤ L) (hM : cB(C) ≤ cM(C)) (desc : PSDesc cN(C) L) (hc :
 desc.rS.card ≤ cM(C)) (hd : ∀ b, (desc.dB b).card ≤ cB(C)) : ((pBSteps C L desc).card : ℝ) ≤ 3 * (L : ℝ) ^ 2 * (48 *
 pMB C) ^ cB(C) := by classical {
 have hMB_nn : 0 ≤ MB C := div_nonneg (nCn cM(C)) (cPos' bP(C)).le; let z4 := desc.rS.powerset.filter (fun U => U.card ≤
 cB(C)); have z0 : (z4.card : ℝ) ≤ (24 * pMB C) ^ cB(C) := (by {
 let subs := (range (cB(C) + 1)).biUnion fun k => desc.rS.powersetCard k;
 have hsub : z4 ⊆ subs := fun U hU => mem_biUnion.mpr ⟨U.card, mem_range.mpr (by have := (mfmp hU).2; omega),
  mem_powersetCard.mpr ⟨mem_powerset.mp (mfmp hU).1, rfl⟩⟩; have h2 : (subs.card : ℝ) ≤ ∑ k ∈ range (cB(C) + 1),
  (desc.rS.card.choose k : ℝ) := (by {
 have hn : (subs.card : ℝ) ≤ ((∑ k ∈ range (cB(C) + 1), (desc.rS.powersetCard k).card : ℕ) : ℝ) := cast_le.mpr
  card_biUnion_le; push_cast at hn; sA [card_powersetCard] using hn });
 have z3 : ∑ k ∈ range (cB(C) + 1), (desc.rS.card.choose k : ℝ) ≤ ((cB(C) + 1 : ℕ) : ℝ) * B12 C ^ cB(C) := (sum_le_sum
  fun k hk => (cast_le.mpr (choose_le_choose k hc)).trans (ch12Pow bP(C) hM (by rw [mem_range] at hk; omega))).trans
  (by rw [sum_const, card_range, nsmul_eq_mul]); exact (((cast_le.mpr (cLeC hsub)).trans (h2.trans z3)).trans (mlmr
 (by emc nAdd1Le2p cB(C) : ((cB(C) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ cB(C)) pz)).trans_eq (by rw [← mul_pow]; congr 1; ring) });
 have hin_le : ((pBIn C L desc).card : ℝ) ≤ (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C) := (by {
 unfold pBIn; refine le_trans (cast_le.mpr ((cLeC (filter_subset _ _)).trans card_image_le)) ?_;
 rw [card_product, card_univ, card_prod, card_fin]; have hbi : (z4.biUnion fun U => U.powerset.image fun U₀ => (U,
 U₀)).card ≤ z4.card * 2 ^ cB(C) := card_biUnion_le.trans ((sum_le_sum fun U hU => show (U.powerset.image fun U₀ => (U,
 U₀)).card ≤ 2 ^ cB(C) from card_image_le.trans
 (by rw [card_powerset]; exact Nat.pow_le_pow_right (by nN) (mfmp hU).2)).trans (by rw [sum_const, smul_eq_mul]));
 have z9 : ((z4.biUnion fun U => U.powerset.image fun U₀ => (U, U₀)).card : ℝ) ≤ (48 * pMB C) ^ cB(C) :=
  ((by emc hbi : _ ≤ (z4.card : ℝ) * (2 : ℝ) ^ cB(C)).trans (mlmr z0 pz)).trans_eq (by rw [← mul_pow]; congr 1; ring);
 push_cast; rw [show (L : ℝ) * L = (L : ℝ) ^ 2 by ring]; exact mlml z9 pz }); have hout_le : ((pBOut C L desc).card : ℝ)
  ≤ (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C) := (by {
 have z2 : (pBOut C L desc).card ≤ L * L * 4 ^ cB(C) := (by {
 unfold pBOut; refine (cLeC (filter_subset _ _)).trans (card_image_le.trans (card_biUnion_le.trans ?_)); have z7 : ∀ p :
  Fin L × Fin L, (((desc.dB p.1).powerset ×ˢ (desc.dB p.2).powerset).image fun ⟨U₀, U₁⟩ => (p.1, p.2, U₀, U₁)).card ≤ 4
  ^ cB(C) := fun p => (by {
 refine card_image_le.trans ?_;
 rw [card_product, card_powerset, card_powerset, ← show 2 ^ cB(C) * 2 ^ cB(C) = 4 ^ cB(C) by rw [← Nat.mul_pow]];
 exact Nat.mul_le_mul (Nat.pow_le_pow_right (by nN) (hd p.1)) (Nat.pow_le_pow_right (by nN) (hd p.2)) });
 exact (sum_le_sum fun p _ => z7 p).trans (by rw [sum_const, smul_eq_mul, card_univ, card_prod, card_fin]) });
 exact ((cast_le.mpr z2).trans_eq
  (by push_cast; ring : ((L * L * 4 ^ cB(C) : ℕ) : ℝ) = (L : ℝ) ^ 2 * (4 : ℝ) ^ cB(C))).trans (mlml (pLePL (by nN)
  (by lO [hMB_nn] : (4 : ℝ) ≤ 48 * pMB C) cB(C)) pz) });
 have h1le : (1 : ℝ) ≤ (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by emc hL))
  (one_le_pow₀ (by lO [hMB_nn] : (1 : ℝ) ≤ 48 * pMB C)); have z8 : (pBSteps C L desc).card ≤ 1 + (pBIn C L desc).card +
  (pBOut C L desc).card := (by {
 unfold pBSteps; have h1 := card_union_le ({desc} : Finset (PSDesc cN(C) L)) (pBIn C L desc ∪ pBOut C L desc);
 have h2 := card_union_le (pBIn C L desc) (pBOut C L desc); rw [card_singleton] at h1; omega }); lO [(by emc z8 :
 ((pBSteps C L desc).card : ℝ) ≤ 1 + (pBIn C L desc).card + (pBOut C L desc).card), h1le, hin_le, hout_le] }
private theorem pBSetVal (C : Config) {L : ℕ} (desc₀ : PSDesc cN(C) L) (hc₀ : desc₀.rS.card ≤ cM(C))
    (hd₀ : ∀ b, (desc₀.dB b).card ≤ cB(C)) : ∀ k, ∀ d ∈ pBSet C L desc₀ k, d.rS.card ≤ cM(C) ∧ ∀ b, (d.dB b).card ≤
     cB(C)
| 0, d, hd => by { sO [pBSet, mem_singleton] at hd; subst hd; exact ⟨hc₀, hd₀⟩ }
| k + 1, d, hd => by
 rcases mem_biUnion.mp hd with ⟨p, hp, hdp⟩; unfold pBSteps at hdp; rcases mem_union.mp hdp with h1 | h1
 { rw [mem_singleton.mp h1]; exact pBSetVal C desc₀ hc₀ hd₀ k p hp }
 rcases mem_union.mp h1 with h2 | h2; { unfold pBIn at h2; exact (mfmp h2).2 }; unfold pBOut at h2; exact (mfmp h2).2
private theorem pBSetLe (C : Config) {L : ℕ} (hL : 1 ≤ L) (hM : cB(C) ≤ cM(C)) (desc₀ : PSDesc cN(C) L)
    (hc₀ : desc₀.rS.card ≤ cM(C)) (hd₀ : ∀ b, (desc₀.dB b).card ≤ cB(C)) : ∀ k : ℕ, ((pBSet C L desc₀ k).card : ℝ) ≤
     (3 * (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C)) ^ k
| 0 => by sO [pBSet, card_singleton, cast_one, pow_zero, le_refl]
| k + 1 => by {
 have z1 : ((pBSet C L desc₀ (k + 1)).card : ℝ) ≤ ∑ p ∈ pBSet C L desc₀ k, ((pBSteps C L p).card : ℝ) :=
  (by emc (card_biUnion_le : ((pBSet C L desc₀ k).biUnion (pBSteps C L)).card ≤ _)); exact (z1.trans (sum_le_sum fun p
 hp => pBStepsLe C hL hM p (pBSetVal C desc₀ hc₀ hd₀ k p hp).1 (pBSetVal C desc₀ hc₀ hd₀ k p hp).2)).trans (by {
 rw [sum_const, nsmul_eq_mul]; exact (mlmr (pBSetLe C hL hM desc₀ hc₀ hd₀ k) pz).trans_eq (pow_succ _ k).symm }) }
private inductive TraceRun (C : Config) (active : Finset ℕ) : ℕ → StoresR C → StoresR C → Prop where
  | nil (s) : TraceRun C active 0 s s
  | internal {n s t u} : TraceRun C active n s t → Internal t u → TraceRun C active n s u
  | input {n s t u} (w : Window C) (erase : Bool) : w.base / cB(C) ∈ active → w.base / cB(C) + 1 ∈ active →
      TraceRun C active n s t → Input w erase t u → TraceRun C active (n + 1) s u
  | output {n s t u} (w : Window C) (erase : Bool) : w.base / cB(C) ∈ active → w.base / cB(C) + 1 ∈ active →
      TraceRun C active n s t → Output w erase t u → TraceRun C active (n + 1) s u
private theorem trMono {C : Config} {A₁ A₂ : Finset ℕ} (z0 : A₁ ⊆ A₂) : ∀ {k s t}, TraceRun C A₁ k s t → TraceRun C A₂ k
 s t
 | _, _, _, .nil s => .nil s | _, _, _, .internal h hi => .internal (trMono z0 h) hi
 | _, _, _, .input w e h0 h1 h hi => .input w e (z0 h0) (z0 h1) (trMono z0 h) hi
 | _, _, _, .output w e h0 h1 h ho => .output w e (z0 h0) (z0 h1) (trMono z0 h) ho
private theorem rToTr {C : Config} : ∀ {k : ℕ} {s t : StoresR C}, Run k s t → ∃ ts : List ℕ, ts.length ≤ 2 * k ∧
 TraceRun C ts.toFinset k s t := by {
 intro k s t hrun; induction hrun with
 | nil s => exact ⟨[], by sO [length_nil, Nat.mul_zero, le_refl], .nil s⟩
 | internal _ hi ih => obtain ⟨ts, z1, htr⟩ := ih; exact ⟨ts, z1, .internal htr hi⟩
 | input w erase _ hi ih => {
 obtain ⟨ts, z1, htr⟩ := ih; let ts' := w.base / cB(C) :: (w.base / cB(C) + 1) :: ts; refine ⟨ts',
 (by sO [ts', lLC]; omega), .input w erase (by sO [ts', toFinset_cons, mem_insert, true_or])
 (by sO [ts', toFinset_cons, mem_insert, true_or, or_true]) (trMono (fun x hx =>
 by { sO [ts', toFinset_cons, mem_insert]; right; right; exact hx }) htr) hi⟩ }
 | output w erase _ ho ih => {
 obtain ⟨ts, z1, htr⟩ := ih; let ts' := w.base / cB(C) :: (w.base / cB(C) + 1) :: ts; refine ⟨ts',
 (by sO [ts', lLC]; omega), .output w erase (by sO [ts', toFinset_cons, mem_insert, true_or])
 (by sO [ts', toFinset_cons, mem_insert, true_or, or_true]) (trMono (fun x hx =>
 by { sO [ts', toFinset_cons, mem_insert]; right; right; exact hx }) htr) ho⟩ } }
private def mkBTag (L₀ M₀ : ℕ) (hL₀ : 1 ≤ L₀) (ts : List ℕ) (hts : ts.length ≤ M₀) (b : ℕ) : Fin (L₀ + M₀) :=
  if hb : b < L₀ then ⟨b, om⟩ else if hmem : b ∈ ts then ⟨L₀ + ts.idxOf b, by {
 have := idxOf_lt_length_iff.mpr hmem; omega }⟩ else ⟨0, om⟩
private theorem mkBTagInj (L₀ M₀ : ℕ) (hL₀ : 1 ≤ L₀) (ts : List ℕ) (hts : ts.length ≤ M₀) : InjOn (mkBTag L₀ M₀ hL₀
  ts hts) ({b | b < L₀ ∨ b ∈ ts} : Set ℕ) := by {
 intro x hx y hy heq; change x < L₀ ∨ x ∈ ts at hx; change y < L₀ ∨ y ∈ ts at hy; unfold mkBTag at heq;
 by_cases hxL : x < L₀ <;> by_cases hyL : y < L₀; { sO [hxL, hyL, ↓reduceDIte, Fin.mk.injEq] at heq; exact heq };
 { have hyt : y ∈ ts := hy.resolve_left hyL; sO [hxL, hyL, hyt, ↓reduceDIte, Fin.mk.injEq] at heq; omega };
 { have hxt : x ∈ ts := hx.resolve_left hxL; sO [hxL, hyL, hxt, ↓reduceDIte, Fin.mk.injEq] at heq; omega }; {
 have hxt : x ∈ ts := hx.resolve_left hxL; have hyt : y ∈ ts := hy.resolve_left hyL;
 sO [hxL, hyL, hxt, hyt, ↓reduceDIte, Fin.mk.injEq] at heq; have hidx : ts.idxOf x = ts.idxOf y := om;
 have h1 := getElem_idxOf (idxOf_lt_length_iff.mpr hxt); have h2 := getElem_idxOf (idxOf_lt_length_iff.mpr hyt);
 rw [← h1, ← h2]; congr 1 } }
private theorem pBSetSub (C : Config) {L : ℕ} (desc desc' : PSDesc cN(C) L) (z0 : desc ∈ pBSteps C L desc') : ∀ k d, d ∈
 pBSet C L desc k → d ∈ pBSet C L desc' (k + 1) := by {
 intro k; induction k with
 | zero => { intro d hd; sO [pBSet, mem_singleton] at hd; subst hd; sO [pBSet, singleton_biUnion]; exact z0 }
 | succ k ih => {
 intro d hd; unfold pBSet at hd ⊢; rcases mem_biUnion.mp hd with ⟨p, hp, hdp⟩; exact mem_biUnion.mpr ⟨p, ih p hp,
  hdp⟩ }   }
private theorem dBlkLe (C : Config) {L : ℕ} (tag : ℕ → Fin L) (z2 : Finset ℕ) (z0 : InjOn tag (z2 : Set ℕ)) (disk : ℕ →
 Option (FR C)) (B : Finset (FR C)) (b : Fin L) (z5 : ∀ x ∈ B, ∃ d, d / cB(C) ∈ z2 ∧ tag (d / cB(C)) = b ∧ disk d = some
 x) : B.card ≤ cB(C) := by classical {
 by_cases hBe : B.Nonempty; {
 obtain ⟨x₀, hx₀⟩ := hBe; obtain ⟨d₀, ha₀, hb₀, _⟩ := z5 x₀ hx₀; let z4 := d₀ / cB(C); have z6 : B.image some ⊆ (range
 cB(C)).image (fun off => disk (z4 * cB(C) + off)) := (by {
 intro o ho; rcases mImp ho with ⟨x, hx, rfl⟩; obtain ⟨d, ha, hb, hdx⟩ := z5 x hx;
 have z3 : d / cB(C) = z4 := z0 ha ha₀ (hb.trans hb₀.symm); have z1 : d % cB(C) < cB(C) := mod_lt d bP(C);
 have z7 : z4 * cB(C) + d % cB(C) = d := (by rw [← z3, nMC (d / cB(C)) cB(C), div_add_mod]); exact mImpr ⟨d % cB(C),
 mem_range.mpr z1, (by rw [z7, hdx])⟩ }); exact (card_image_of_injective B (@some_injective
 (FR C))).symm.le.trans ((cLeC z6).trans (card_image_le.trans (by rw [card_range]))) };
 { rw [not_nonempty_iff_eq_empty.mp hBe, card_empty]; exact nZl _ } }
private theorem rSetLe (C : Config) (ram : FM C → Option (FR C)) (R : Finset (FR C)) (z0 : ∀ x ∈ R, ∃ j, ram j = some x)
 : R.card ≤ cM(C) := by classical {
 have z1 : R.image some ⊆ univ.image ram := fun o ho => (by {
 rcases mImp ho with ⟨x, hx, rfl⟩; obtain ⟨j, hj⟩ := z0 x hx; exact mImpr ⟨j, mUv j, hj⟩ });
 exact (card_image_of_injective R (@some_injective (FR C))).symm.le.trans ((cLeC z1).trans (card_image_le.trans
  (by rw [card_univ, card_fin]))) }
private def PCovAll {N L : ℕ} (desc : PSDesc N L) : Prop := ∀ x : Fin N, x ∈ desc.rS ∨ ∃ b, x ∈ desc.dB b
private theorem runPCov (C : Config) {L : ℕ} (tag : ℕ → Fin L) (z6 : Finset ℕ) (z2 : InjOn tag (z6 : Set ℕ)) : ∀ {k : ℕ}
 {s t : StoresR C}, TraceRun C z6 k s t → ∀ desc' : PSDesc cN(C) L, desc'.rS.card ≤ cM(C) → (∀ b, (desc'.dB b).card ≤
 cB(C)) → (∀ x ∈ desc'.rS, ∃ j, t.ram j = some x) → (∀ b x, x ∈ desc'.dB b → ∃ d, d / cB(C) ∈ z6 ∧ tag (d / cB(C)) = b ∧
 t.disk d = some x) → PCovAll desc' → ∃ desc ∈ pBSet C L desc' k, (∀ x ∈ desc.rS, ∃ j, s.ram j = some x) ∧ (∀ b x, x ∈
 desc.dB b → ∃ d, d / cB(C) ∈ z6 ∧ tag (d / cB(C)) = b ∧ s.disk d = some x) ∧ PCovAll desc := by classical {
 intro k s t hrun; induction hrun with
 | nil _ => { exact fun desc' _ _ hr hd_cov hcovAll => ⟨desc', by simp [pBSet], hr, hd_cov, hcovAll⟩ }
 | internal _ hInt ih =>
  exact fun desc' hc hd hr hd_cov hcovAll => ih desc' hc hd (fun x hx => let ⟨j, hj⟩ := hr x hx; hInt.2 j x hj)
   (fun b x hx => let ⟨d, ha, hb, hde⟩ := hd_cov b x hx; ⟨d, ha, hb, hInt.1 ▸ hde⟩) hcovAll
 | @input _ _ s_mid u w erase hb0_act hb1_act _ hIn ih => {
 intro desc' hc _ hr hd_cov hcovAll;
 have z9 : tag (w.base / cB(C)) ≠ tag (w.base / cB(C) + 1) := fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (z2 hb0_act
  hb1_act h); let U := desc'.rS.filter fun x => ¬ ∃ j, s_mid.ram j = some x;
 let U₀ := U.filter fun x => ∃ d, d / cB(C) = w.base / cB(C) ∧ s_mid.disk d = some x; let b₀ := tag (w.base / cB(C));
 let b₁ := tag (w.base / cB(C) + 1); let desc : PSDesc cN(C) L := ⟨desc'.rS \ U, fun b => if b = b₀ then desc'.dB b ∪ U₀
 else if b = b₁ then desc'.dB b ∪ (U \ U₀) else desc'.dB b⟩; have z7 : ∀ x ∈ U, ∃ i : Fin w.count, u.ram (w.ram i) =
  some x ∧ s_mid.disk (w.address i) = some x := fun x hx => (by {
 obtain ⟨hxR, hnot⟩ := mfmp hx; obtain ⟨j, hj⟩ := hr x hxR; obtain ⟨i, rfl⟩ : ∃ i, w.ram i = j := by_contra fun hn =>
 hnot ⟨j, (hIn.2.1 j fun i hi => hn ⟨i, hi⟩).symm.trans hj⟩; exact ⟨i, hj, (hIn.1 i).symm.trans hj⟩ }); have z3 : U.card
  ≤ cB(C) := (by {
 have himg : U.image some ⊆ (univ : Finset (Fin w.count)).image (fun i => u.ram (w.ram i)) := fun o ho => (by {
 rcases mImp ho with ⟨x, hx, rfl⟩; obtain ⟨i, hi, _⟩ := z7 x hx; exact mImpr ⟨i, mUv i, hi⟩ }); exact
  (card_image_of_injective U (@some_injective (FR C))).symm.le.trans ((cLeC himg).trans (card_image_le.trans (by {
 rw [card_univ, card_fin]; exact w.count_le }))) }); have z1 : ∀ x ∈ desc.rS, ∃ j, s_mid.ram j = some x := fun x hx =>
  (by dO [desc] at hx; rcases mSmp hx with ⟨hxR, hxU⟩; exact by_contra fun hn => hxU (mfmpr ⟨hxR, hn⟩)); have z0 : ∀ b
  x, x ∈ desc.dB b → ∃ d, d / cB(C) ∈ z6 ∧ tag (d / cB(C)) = b ∧ s_mid.disk d = some x := fun b x hx => (by {
 have z10 : ∀ b x, x ∈ desc'.dB b → ∃ d, d / cB(C) ∈ z6 ∧ tag (d / cB(C)) = b ∧ s_mid.disk d = some x := fun b x hx =>
  (by {
 obtain ⟨d, ha, hb, hdu⟩ := hd_cov b x hx; by_cases hw : ∃ i, w.address i = d; {
 obtain ⟨i, rfl⟩ := hw; have h3 := hIn.2.2.1 i; cases he : erase <;> sO [he, fEqT, ↓reduceIte] at h3; exact ⟨w.address
 i, ha, hb, h3.symm.trans hdu⟩; simp [h3] at hdu }; {
 exact ⟨d, ha, hb, (hIn.2.2.2 d fun i hi => hw ⟨i, hi⟩).symm.trans
 hdu⟩ } }); dO [desc] at hx; split_ifs at hx with hb0 hb1; {
 subst hb0; exact (mem_union.mp hx).elim (z10 _ x) fun h =>
 let ⟨d, hd0, hds⟩ := (mfmp h).2; ⟨d, hd0 ▸ hb0_act, (by rw [hd0]), hds⟩ }; {
 subst hb1;
 exact (mem_union.mp hx).elim (z10 _ x) fun h => (by {
  rcases mSmp h with ⟨hxU, z11⟩; obtain ⟨i, _, hds⟩ := z7 x hxU;
  exact (wADiv w (mIof _ (mUv i))).elim (fun hd0 => absurd (mfmpr ⟨hxU, ⟨w.address i, hd0, hds⟩⟩) z11)
   (fun hd1 => ⟨w.address i, hd1 ▸ hb1_act, (by rw [hd1]), hds⟩) }) };
 { exact z10 b x hx } }); have hhc : desc.rS.card ≤ cM(C) := (cLeC sdiff_subset).trans hc; have hhd : ∀ b, (desc.dB
 b).card ≤ cB(C) := fun b => dBlkLe C tag z6 z2 s_mid.disk (desc.dB b) b (z0 b);
 have z13 : desc ∈ pBSteps C L desc' := mem_union_right _ (mem_union_left _ (mfmpr ⟨mImpr ⟨((b₀, b₁), (U, U₀)),
  mem_product.mpr ⟨mUv _, mem_biUnion.mpr ⟨U, mfmpr ⟨mem_powerset.mpr (filter_subset _ _), z3⟩, mImpr ⟨U₀,
  mem_powerset.mpr (filter_subset _ _), rfl⟩⟩⟩, rfl⟩, hhc, hhd⟩)); have hcov : PCovAll desc := fun x => (hcovAll x).elim
  (fun hxR => if hxU : x ∈ U then Or.inr (if hx0 : x ∈ U₀ then ⟨b₀, (by simp [desc, hx0])⟩ else ⟨b₁, (by {
 dO [desc]; split_ifs with h1 h2; exact absurd h1.symm z9; exact mem_union_right _ (mem_sdiff.mpr ⟨hxU, hx0⟩);
 exact absurd rfl h2 })⟩) else Or.inl (mem_sdiff.mpr ⟨hxR, hxU⟩)) (fun ⟨b, hxb⟩ => Or.inr ⟨b, by {
 dO [desc]; sIf <;> simp [hxb] }⟩); obtain ⟨d0, z5, z14, z12, z4⟩ := ih desc hhc hhd z1 z0 hcov; exact ⟨d0, pBSetSub C
 desc desc' z13 _ d0 z5, z14, z12, z4⟩ }
 | @output _ _ s_mid u w erase hb0_act hb1_act _ hOut ih => {
 intro desc' _ _ hr hd_cov hcovAll; let b₀ := tag (w.base / cB(C)); let b₁ := tag (w.base / cB(C) + 1);
 let U₀ := (desc'.dB b₀).filter fun x => ¬ ∃ d, d / cB(C) ∈ z6 ∧ tag (d / cB(C)) = b₀ ∧ s_mid.disk d = some x;
 let U₁ := (desc'.dB b₁).filter fun x => ¬ ∃ d, d / cB(C) ∈ z6 ∧ tag (d / cB(C)) = b₁ ∧ s_mid.disk d = some x;
 let desc : PSDesc cN(C) L := ⟨desc'.rS ∪ U₀ ∪ U₁, fun b => if b = b₀ then desc'.dB b \ U₀ else if b = b₁ then desc'.dB
  b \ U₁ else desc'.dB b⟩; have z8 : ∀ b, ∀ x ∈ desc'.dB b, (¬ ∃ d, d / cB(C) ∈ z6 ∧ tag (d / cB(C)) = b ∧ s_mid.disk d
 = some x) → ∃ j, s_mid.ram j = some x := fun b x hxb hnot => (by {
 obtain ⟨d, ha, hb, hdu⟩ := hd_cov b x hxb; by_cases hw : ∃ i, w.address i = d;
 { obtain ⟨i, rfl⟩ := hw; exact ⟨w.ram i, (hOut.1 i).symm.trans hdu⟩ };
 { exact absurd ⟨d, ha, hb, (hOut.2.1 d fun i hi => hw ⟨i, hi⟩).symm.trans hdu⟩ hnot } }); have z1 : ∀ x ∈ desc.rS, ∃ j,
  s_mid.ram j = some x := fun x hx => (by {
 rcases mem_union.mp hx with h01 | h1; {
 rcases mem_union.mp h01 with hxR | hx0; {
 obtain ⟨j, hj⟩ := hr x hxR; by_cases hw : ∃ i, w.ram i = j; {
 obtain ⟨i, rfl⟩ := hw; have h3 := hOut.2.2.1 i; cases he : erase <;> sO [he, fEqT, ↓reduceIte] at h3;
 { exact ⟨w.ram i, h3.symm.trans hj⟩ }; { simp [h3] at hj } };
 { exact ⟨j, (hOut.2.2.2 j fun i hi => hw ⟨i, hi⟩).symm.trans hj⟩ } };
 { obtain ⟨hxb, hnot⟩ := mfmp hx0; exact z8 b₀ x hxb hnot } };
 { obtain ⟨hxb, hnot⟩ := mfmp h1; exact z8 b₁ x hxb hnot } }); have z0 : ∀ b x, x ∈ desc.dB b → ∃ d, d / cB(C) ∈ z6 ∧
  tag (d / cB(C)) = b ∧ s_mid.disk d = some x := fun b x hx => (by {
 dO [desc] at hx; split_ifs at hx with hb0 hb1;
 { subst hb0; exact not_not.mp fun hn => (mSmp hx).2 (mfmpr ⟨(mSmp hx).1, hn⟩) };
 { subst hb1; exact not_not.mp fun hn => (mSmp hx).2 (mfmpr ⟨(mSmp hx).1, hn⟩) }; {
 obtain ⟨d, ha, hb, hdu⟩ := hd_cov b x hx; by_cases hw : ∃ i, w.address i = d; {
 obtain ⟨i, rfl⟩ := hw; exact (wADiv w (mIof _ (mUv i))).elim (fun hd0 => absurd (by rw [← hb, hd0]) hb0) (fun hd1 =>
 absurd (by rw [← hb, hd1]) hb1) }; { exact ⟨d, ha, hb, (hOut.2.1 d fun i hi => hw ⟨i, hi⟩).symm.trans hdu⟩ } } });
 have hhc := rSetLe C s_mid.ram desc.rS z1;
 have hhd : ∀ b, (desc.dB b).card ≤ cB(C) := fun b => dBlkLe C tag z6 z2 s_mid.disk (desc.dB b) b (z0 b);
 have z13 : desc ∈ pBSteps C L desc' := mem_union_right _ (mem_union_right _ (mfmpr ⟨mImpr ⟨(b₀, b₁, U₀, U₁),
  mem_biUnion.mpr ⟨(b₀, b₁), mUv _, mImpr ⟨(U₀, U₁), mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
  mem_powerset.mpr (filter_subset _ _)⟩, rfl⟩⟩, rfl⟩, hhc, hhd⟩)); have hcov : PCovAll desc := fun x => (hcovAll x).elim
  (fun hxR => Or.inl (mem_union_left _ (mem_union_left _ hxR))) fun ⟨b, hxb⟩ => if hb0 : b = b₀ then (by {
  subst hb0; exact if hx0 : x ∈ U₀ then Or.inl (mem_union_left _ (mem_union_right _ hx0)) else Or.inr ⟨b₀,
   (by simp [desc, hxb, hx0])⟩ }) else if hb1 : b = b₁ then (by {
  subst hb1; exact if hx1 : x ∈ U₁ then Or.inl (mem_union_right _ hx1) else Or.inr ⟨b₁,
   (by simp [desc, hb0, hxb, hx1])⟩ }) else Or.inr ⟨b, (by simp [desc, hb0, hb1, hxb])⟩;
 obtain ⟨d0, z5, z14, z12, z4⟩ := ih desc hhc hhd z1 z0 hcov; exact ⟨d0, pBSetSub C desc desc' z13 _ d0 z5, z14, z12,
 z4⟩ }   }
private theorem hLeL2 : (1 / 2 : ℝ) ≤ log 2 := by {
 have hsq : (exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := (by rw [← exp_nat_mul]; nN; exact re1Le4); exact (log_exp (1 / 2 :
 ℝ)).symm.trans_le (lLeL (exp_pos _) (le_of_pow_le_pow_left₀ two_ne_zero (by nN) hsq)) }
private theorem sScLe2 (C : Config) : sSc C ≤ 2 * NB C ^ 2 := by {
 have hB : (0 : ℝ) < cB(C) := cPos' (bPos C); have hMB_ge1 : (1 : ℝ) ≤ MB C := (one_le_div hB).mpr (by emc C.block_le);
 have hNB_nn : 0 ≤ NB C := div_nonneg (nCn cN(C)) hB.le; have z0 : lNB C ≤ NB C := (by {
 have h1 := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hNB_nn : (0 : ℝ) < pNB C); lO [h1] });
 have z1 : NB C * lNB C ≤ NB C ^ 2 := (by rw [pow_two]; exact mlml z0 hNB_nn); unfold sortingScale; exact (div_le_div₀
 pz z1 (by nN) (hLeL2.trans (lLeL (by nN) (by lO [hMB_ge1])))).trans_eq (by ring) }
private theorem pLbPow (C : Config) (hge : 32 * cB(C) ≤ cN(C)) (K₀ L : ℕ) (z4 : 1 ≤ L) (hK₀_leN : (K₀ : ℝ) ≤ (cN(C) : ℝ)
 / 32) (hK₀_leS : (K₀ : ℝ) ≤ (1 / 120 : ℝ) * sSc C) (z6 : (L : ℝ) ≤ (1 / 10 : ℝ) * pNB C ^ 2) : (6 * (L : ℝ) ^ 2 * (48 *
 pMB C) ^ cB(C)) ^ K₀ ≤ ((univ.image (sBP C)).card : ℝ) / 2 := by {
 have hB : (0 : ℝ) < cB(C) := cPos' bP(C); have hm_ge1 : (1 : ℝ) ≤ MB C := (one_le_div hB).mpr (by emc C.block_le);
 let z1 : ℝ := 6 * (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C); have z9 : 0 < z1 := (by {
  have hL1 : (1 : ℝ) ≤ L := (by emc z4); have h48 : (1 : ℝ) ≤ (48 * pMB C) ^ cB(C) := one_le_pow₀ (by lO [hm_ge1]);
  dO [z1]; pzt }); have z5 : 48 * pMB C ≤ pMB C ^ 7 := (by {
  have h6 := pLePL (by nN) (by lO [hm_ge1] : (2 : ℝ) ≤ pMB C) 6; norm_num at h6;
  have h7 : 64 * pMB C ≤ pMB C ^ 7 := (by { rw [pow_succ]; exact mlmr h6 (by lO [hm_ge1] : (0 : ℝ) ≤ pMB C) });
  lO [h7, hm_ge1] }); have h6L2 : 6 * (L : ℝ) ^ 2 ≤ pNB C ^ 4 := (by {
  have hsq := pLePL (nCn L) z6 2;
  have h4 : ((1 / 10 : ℝ) * pNB C ^ 2) ^ 2 = (1 / 100 : ℝ) * pNB C ^ 4 := (by ring); have hp4 : 0 ≤ pNB C ^ 4 := pz;
  lO [hsq, h4, hp4] }); have z2 : z1 ≤ pNB C ^ 4 * pMB C ^ (7 * cB(C)) := (by {
  have z8 := pLePL pz z5 cB(C); rw [← pow_mul] at z8; exact mul_le_mul h6L2 z8 pz pz });
 have z0 : log z1 ≤ 4 * lNB C + (7 * (cB(C) : ℝ)) * lMB C := (by {
  refine (lLeL z9 z2).trans_eq ?_; rw [log_mul pz pz, log_pow, log_pow]; push_cast; ring });
 have hlogN_nn : 0 ≤ lNB C := lNn (le_add_of_nonneg_right (div_nonneg (nCn cN(C)) hB.le)); have z3 : (K₀ : ℝ) * (4 * lNB
 C) ≤ (1 / 8 : ℝ) * cN(C) * lNB C := (mlmr hK₀_leN (mul_nonneg (by nN) hlogN_nn)).trans (le_of_eq (by ring)); have z7 :
  (K₀ : ℝ) * ((7 * cB(C) : ℝ) * lMB C) ≤ (7 / 120 : ℝ) * cN(C) * lNB C := (mlmr hK₀_leS (mul_nonneg pz (lNn
 (by lO [hm_ge1])))).trans_eq (by rw [show (1 / 120 : ℝ) * sSc C * ((7 * cB(C) : ℝ) * lMB C) = (7 / 120 : ℝ) * (sSc C *
  (cB(C) * lMB C)) by ring, scMulLog C]; ring); exact s0_pow_le_half C hge K₀ z1 z9 (by {
  have hmul := mlml z0 (nCn K₀); have hRR := mlmr hlogN_nn (nCn cN(C)); lO [hmul, z3, z7, hRR] }) }
private theorem perm_lb (C : Config) (p : Policy C (FM C → Option (FR C))) (cost : PermR C → ℕ) (hs : SortsAtCost C id p
 cost) (hN : 16 ≤ cN(C)) (hM : 2 ≤ cM(C)) : (1 / 400 : ℝ) * min (cN(C) : ℝ) (sSc C) ≤ average C cost := by classical {
 by_cases hlt : cN(C) < 32 * cB(C);
 { exact (mlml (min_le_right _ _) (by nN : (0 : ℝ) ≤ 1 / 400)).trans (smNAvgLb C id p cost hs hN hM hlt) };
 have z25 : 32 * cB(C) ≤ cN(C) := le_of_not_gt hlt; let S0 := univ.image (sBP C); obtain ⟨_, _, z7⟩ := S0Coset C;
 have hB : (0 : ℝ) < cB(C) := cPos' bP(C); have hNB32 : (32 : ℝ) ≤ NB C := (le_div_iff₀ hB).mpr (by emc z25);
 have hm_ge1 : (1 : ℝ) ≤ MB C := (one_le_div hB).mpr (by emc C.block_le); have z22 : 0 ≤ sSc C := (div_nonneg (nCn _)
 hB.le).trans (sScGe C); let K₀ : ℕ := Nat.floor (min ((cN(C) : ℝ) / 32) ((1 / 120 : ℝ) * sSc C)); have hK₀_fl : (K₀ :
 ℝ) ≤ min ((cN(C) : ℝ) / 32) ((1 / 120 : ℝ) * sSc C) := Nat.floor_le (le_min pz (mul_nonneg (by nN : (0 : ℝ) ≤ 1 / 120)
 z22)); have hK₀_leN : (K₀ : ℝ) ≤ (cN(C) : ℝ) / 32 := hK₀_fl.trans (min_le_left _ _); have hK₀_leS : (K₀ : ℝ) ≤ (1 / 120
 : ℝ) * sSc C := hK₀_fl.trans (min_le_right _ _); have hK₀_ge : (1 / 200 : ℝ) * min (cN(C) : ℝ) (sSc C) ≤ (K₀ : ℝ) + 1
  := (by {
  have hlt' := Nat.lt_floor_add_one (min ((cN(C) : ℝ) / 32) ((1 / 120 : ℝ) * sSc C));
  have hmin_nn : 0 ≤ min (cN(C) : ℝ) (sSc C) := le_min (nCn _) z22; have hm120 : (1 / 120 : ℝ) * min (cN(C) : ℝ) (sSc C)
   ≤ min ((cN(C) : ℝ) / 32) ((1 / 120 : ℝ) * sSc C) := le_min ((mlml (min_le_left _ _) (by nN)).trans
   (by lO [hmin_nn])) (mlml (min_le_right _ _) (by nN)); lO [hlt', hm120, hmin_nn] });
 let L₀ := cDiv cN(C) cB(C); have hL₀_pos : 1 ≤ L₀ := Nat.div_pos (by have := bP(C); omega) bP(C); let L := L₀ + 2 * K₀;
 have z16 : 1 ≤ L := om; let z11 : ℝ := 6 * (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C); have hL₀_leR : (L₀ : ℝ) ≤ NB C + 1 :=
  (by lO [(by emc cDivLeDiv1 bP(C) : (L₀ : ℝ) ≤ ((cN(C) / cB(C) : ℕ) : ℝ) + 1),
   ((le_div_iff₀ hB).mpr (by emc div_mul_le_self _ _) : ((cN(C) / cB(C) : ℕ) : ℝ) ≤ NB C)]);
 have z20 : (L : ℝ) ≤ (1 / 10 : ℝ) * pNB C ^ 2 := (by {
  have hsc := sScLe2 C; have hsq : NB C ^ 2 ≤ pNB C ^ 2 := pLePL pz (by lO [hNB32]) 2; have h1 : 33 * pNB C ≤ pNB C *
   pNB C := mlmr (by lO [hNB32]) (by lO [hNB32]); have hsq33 : 33 * pNB C ≤ pNB C ^ 2 := by lO [h1, pow_two (pNB C)]
  dO [L]; push_cast; lO [hL₀_leR, hsc, hsq, hsq33, hK₀_leS, hNB32] });
 have hstepBase_ge2 : (2 : ℝ) ≤ z11 := (by {
  have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C) := one_le_mul_of_one_le_of_one_le (one_le_pow₀
   (by emc z16 : (1 : ℝ) ≤ L)) (one_le_pow₀ (by lO [hm_ge1])); dO [z11]; lO [h1] });
 have z0 : z11 ^ K₀ ≤ (S0.card : ℝ) / 2 := pLbPow C z25 K₀ L z16 hK₀_leN hK₀_leS z20; let desc₀ : PSDesc cN(C) L := ⟨∅,
 fun b => if b.val < L₀ then univ.filter (fun i : FR C => i.val / cB(C) = b.val) else ∅⟩;
 have hdesc₀_hc : desc₀.rS.card ≤ cM(C) := (by sO [desc₀, card_empty, nZl]); have hdesc₀_hd : ∀ b, (desc₀.dB b).card
  ≤ cB(C) := fun b => (by {
  dO [desc₀]; split_ifs with hb; {
  refine (cLeC (subset_iff.mpr fun i hi => mImpr ⟨i.val % cB(C), mem_range.mpr (mod_lt i.val (bPos C)), ?_⟩ : _ ⊆
   (range cB(C)).image fun off => if h : b.val * cB(C) + off < cN(C) then ⟨b.val * cB(C) + off, h⟩ else ⟨0, by {
   have := bP(C); omega }⟩)).trans (card_image_le.trans (by rw [card_range]))
  have z23 : b.val * cB(C) + i.val % cB(C) = i.val := (by rw [← (mfmp hi).2, nMC (i.val / cB(C)) cB(C), div_add_mod])
  rw [diteThen (z23.symm ▸ i.isLt)]; exact Fin.ext z23 }; { sO [card_empty, nZl] } });
 have hlow : ∀ g ∈ univ.filter (fun g : PermR C => HBlock C g), ((S0.filter fun π₀ =>
 cost (π₀ * g) ≤ K₀).card : ℝ) ≤ (S0.card : ℝ) / 2 := fun g hg => (by {
 let Low := S0.filter fun π₀ => cost (π₀ * g) ≤ K₀; let Reach := (range (K₀ + 1)).biUnion (pBSet C L desc₀); have z12 :
  ∀ π₀ ∈ Low, ∃ desc ∈ Reach, ∀ b₀ : Fin L₀, desc.dB ⟨b₀.val, om⟩ = (univ.filter fun i : FR C => i.val / cB(C) =
 b₀.val).image (fun i => π₀ (g i)) := fun π₀ hπ₀ => (by {
 have z10 : cost (π₀ * g) ≤ K₀ := (mfmp hπ₀).2; obtain ⟨fuel, t, hex, _, z21⟩ := hs (π₀ * g);
 obtain ⟨ts, hts, z17⟩ := rToTr (execute_legal id p fuel hex); let tag := mkBTag L₀ (2 * K₀) hL₀_pos ts (hts.trans (nMML
 2 z10)); let z18 := range L₀ ∪ ts.toFinset;
 have z8 : InjOn tag (z18 : Set ℕ) := (mkBTagInj L₀ (2 * K₀) hL₀_pos ts (hts.trans (nMML 2 z10))).mono fun d hd =>
  (by { sO [z18, mem_coe, mem_union, mem_range, mem_toFinset] at hd; exact hd })
 obtain ⟨desc, z4, z13, z15, z6⟩ := runPCov C tag z18 z8 (trMono subset_union_right z17) desc₀ hdesc₀_hc hdesc₀_hd
  (fun _ h => absurd h (by sO [desc₀, notMem_empty, not_false_eq_true])) (fun b x hx => by {
   dO [desc₀] at hx;
   split_ifs at hx with hb; exact ⟨x.val, mem_union_left _ (mem_range.mpr ((mfmp hx).2 ▸ hb)),
    (by sO [tag, mkBTag, (mfmp hx).2, hb, ↓reduceDIte]), z21 x⟩; exact absurd hx (by sO [notMem_empty,
    not_false_eq_true]) }) (fun x => Or.inr ⟨⟨x.val / cB(C), by have := ltCDiv bP(C) x.isLt; omega⟩, by {
   sO [desc₀];
   split_ifs with h; exact mfmpr ⟨mUv _, rfl⟩; exact absurd (ltCDiv bP(C) x.isLt) h }⟩)
 have z3 : desc.rS = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by {
  obtain ⟨j, hj⟩ := z13 x hx; sO [file, reduceCtorEq] at hj }
 have z2 : ∀ b₀ : Fin L₀, desc.dB ⟨b₀.val, om⟩ ⊆
  (univ.filter fun i : FR C => i.val / cB(C) = b₀.val).image (fun i => π₀ (g i)) := fun b₀ x hx => (by {
 obtain ⟨d, _, htb, hsd⟩ := z15 ⟨b₀.val, om⟩ x hx; sO [file] at hsd; split_ifs at hsd with hd_lt;
 obtain rfl := oInj hsd; have hd_L₀ := ltCDiv bP(C) hd_lt; dO [tag, mkBTag] at htb; rw [dEqT (eq_true hd_L₀)] at htb;
 exact mImpr ⟨⟨d, hd_lt⟩, mfmpr ⟨mUv _, cVal htb⟩, rfl⟩ }); have z1 : ∀ b : Fin L, L₀ ≤ b.val → desc.dB b = ∅ := fun b
  hb => eq_empty_iff_forall_notMem.mpr fun x hx => (by {
 obtain ⟨d, _, htb, hsd⟩ := z15 b x hx; sO [file] at hsd; split_ifs at hsd with hd_lt; have hd_L₀ := ltCDiv bP(C) hd_lt;
 dO [tag, mkBTag] at htb; rw [dEqT (eq_true hd_L₀)] at htb; have hfv := cVal htb; dsimp only at hfv; omega });
 refine ⟨desc, mem_biUnion.mpr ⟨cost (π₀ * g), mem_range.mpr om, z4⟩, fun b₀ => ?_⟩; by_contra hne; have hN_le : cN(C) ≤
  ∑ b : Fin L₀, (desc.dB ⟨b.val, om⟩).card := ((card_fin cN(C)).symm.le.trans (cLeC fun x _ => (z6 x).elim (fun hr =>
 by { rw [z3] at hr; exact absurd hr (by sO [notMem_empty, not_false_eq_true]) }) fun ⟨b, hxb⟩ => if hbl : b.val < L₀
 then mem_biUnion.mpr ⟨⟨b.val, hbl⟩, mUv _, hxb⟩ else absurd hxb (by {
 rw [z1 b (not_lt.mp hbl)]; sO [notMem_empty, not_false_eq_true] }))).trans card_biUnion_le;
 let blk (b : ℕ) := (univ.filter fun i : FR C => i.val / cB(C) = b).image fun i => π₀ (g i);
 have hsum_strict : ∑ b : Fin L₀, (desc.dB ⟨b.val, om⟩).card < ∑ b : Fin L₀, (blk b.val).card := Finset.sum_lt_sum (fun
  b _ => cLeC (z2 b)) ⟨b₀, mUv b₀, card_lt_card (ssubset_iff_subset_ne.mpr ⟨z2 b₀, hne⟩)⟩; have hsum_eq : ∑ b : Fin L₀,
  (blk b.val).card = cN(C) := (by {
 have hinj : ∀ b : Fin L₀, (blk b.val).card = (univ.filter fun i : FR C => i.val / cB(C) = b.val).card := fun b =>
  card_image_of_injective _ fun x y h => g.injective (π₀.injective h); rw [sum_congr rfl fun b _ => hinj b];
 have hfib := card_eq_sum_card_fiberwise (f := fun i : FR C => (⟨i.val / cB(C), ltCDiv (bPos C) i.isLt⟩ : Fin L₀)) (s :=
  (univ : Finset (FR C))) (t := (univ : Finset (Fin L₀))) (fun _ _ => mUv _); rw [card_univ, card_fin] at hfib;
 exact (sum_congr rfl fun b _ => cA Finset.card (filter_congr fun i _ => Fin.ext_iff.symm)).trans hfib.symm }); omega }
  ); let z24 : PermR C → PSDesc cN(C) L := fun π₀ => if h : π₀ ∈ Low then cCho (z12 π₀ h) else desc₀; have z19 : InjOn
  z24 (Low : Set (PermR C)) := fun π₁ h₁ π₂ h₂ heq => Perm.ext fun i => (by {
 let b₀ : Fin L₀ := ⟨i.val / cB(C), ltCDiv bP(C) i.isLt⟩; exact prodEqMul g π₁ π₂ (univ.filter fun j : FR C => j.val /
 cB(C) = b₀.val) (fun x hx => mfmpr ⟨mUv _, ((mfmp hg).2 x).trans (mfmp hx).2⟩) (fun x hx y hy hxy => z7 π₁ (mfmp h₁).1
 x y ((mfmp hx).2.trans (mfmp hy).2.symm) hxy) (fun x hx y hy hxy => z7 π₂ (mfmp h₂).1 x y ((mfmp hx).2.trans (mfmp
 hy).2.symm) hxy) (by {
 change (if h : π₁ ∈ Low then cCho (z12 π₁ h) else desc₀) = (if h : π₂ ∈ Low then cCho (z12 π₂ h) else desc₀) at heq;
 rw [dEqT (eq_true (mem_coe.mp h₁)), dEqT (eq_true (mem_coe.mp h₂))] at heq;
 rw [← (cSpe (z12 π₁ h₁)).2 b₀, ← (cSpe (z12 π₂ h₂)).2 b₀, heq] }) i (mfmpr ⟨mUv _, rfl⟩) });
 have z9 : Low.card ≤ Reach.card := card_le_card_of_injOn z24 (fun π₀ hπ₀ =>
  by { rw [show z24 π₀ = cCho (z12 π₀ hπ₀) from dEqT (eq_true hπ₀)]; exact (cSpe (z12 π₀ hπ₀)).1 }) z19; have z5 :
  (Reach.card : ℝ) ≤ z11 ^ K₀ := (by {
 have z26 : ∀ k ∈ range (K₀ + 1), ((pBSet C L desc₀ k).card : ℝ) ≤ (z11 / 2) ^ K₀ := fun k hk => (by {
 rw [mem_range] at hk; exact (pBSetLe C z16 C.block_le desc₀ hdesc₀_hc hdesc₀_hd k).trans (by {
 rw [← (by { dO [z11]; ring  }: z11 / 2 = 3 * (L : ℝ) ^ 2 * (48 * pMB C) ^ cB(C))];
 exact pow_le_pow_right₀ (by lO [hstepBase_ge2]) om }) }); have hK2 : ((K₀ + 1 : ℕ) : ℝ) ≤ (2 :
 ℝ) ^ K₀ := (by emc nAdd1Le2p K₀); exact (((by { emc (card_biUnion_le : Reach.card ≤ _)  }: (Reach.card : ℝ) ≤ _).trans
 (sum_le_sum z26)).trans (by rw [sum_const, card_range, nsmul_eq_mul])).trans ((mlmr hK2 pz).trans_eq (by {
 rw [← mul_pow]; congr 1; ring })) }); exact (by emc z9 : (Low.card : ℝ) ≤ Reach.card).trans (z5.trans z0) });
 have havg := avgGeLow C cost K₀ ((1 / 200 : ℝ) * min (cN(C) : ℝ) (sSc C)) (mul_nonneg (by nN) (le_min (nCn _) z22))
  hK₀_ge hlow; lO [havg, z22] }
/-- **Aggarwal–Vitter (1988) Single-Disk Sorting Theorem (`sorting_io_bounds`):**
Discharges open `atlas-lean` `WantedExt/ComputerScience/ExternalMemorySortingWanted.lean#L40-L46` unifying `(M/B)`-way
merge sort UB, comparison LB `Ω(S)`, and rank-aware permuting LB `Ω(min(N, S))` for `N₀ ≤ C.records`, `2 ≤ C.memory`. -/
theorem sorting_io_bounds : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∃ N₀ : ℕ, ∀ C : Config, N₀ ≤ cN(C) → 2 ≤ cM(C) → (∃ p cost,
 SortsAtCost C cC(C) p cost ∧ worst C cost ≤ hi * sSc C) ∧ (∀ p cost, SortsAtCost C cC(C) p cost → lo * (sSc C) ≤
 average C cost) ∧ (∀ p cost, SortsAtCost C id p cost → lo * min (cN(C) : ℝ) (sSc C) ≤ average C cost) := by {
 obtain ⟨hi, hhi, N₀, hub⟩ := sorting_io_ub; refine ⟨1 / 400, hi, (by nN), hhi, max 16 N₀, fun C hN hM => ?_⟩;
 have h16 : 16 ≤ cN(C) := (le_max_left 16 N₀).trans hN; have hN0 : N₀ ≤ cN(C) := (le_max_right 16 N₀).trans hN;
 exact ⟨hub C hN0 hM, fun p cost hs => cmp_lb C p cost hs h16 hM, fun p cost hs => perm_lb C p cost hs h16 hM⟩ }
/-- **AV '88 Rank-Aware vs. Comparison Crossover Witnesses:** `(B,M,N) = (2,4,128)` has `sortingScale C > N` (permuting
beats comparison sorting); `(B,M,N) = (4,16,256)` has `sortingScale C < N` (`(M/B)`-way merge is sub-linear). -/
theorem av88_sorting_permuting_crossover_witnesses :
  let cSmallB : Config := ⟨128, 4, 2, by nN, by nN, by nN⟩;
  let cTallM : Config := ⟨256, 16, 4, by nN, by nN, by nN⟩; (cSmallB.records : ℝ) <
   sortingScale cSmallB ∧ sortingScale cTallM < (cTallM.records : ℝ) := by {
 intro cSmallB cTallM; unfold sortingScale; dO [cSmallB, cTallM]; push_cast; constructor
 { have hlg : 3 * log 3 < log 65 := (by {
    sA [log_pow, Nat.cast_ofNat] using log_lt_log (pz : (0 : ℝ) < 3 ^ 3)
     (by nN : (3 : ℝ) ^ 3 < 65) }); have z0 : (3 : ℝ) < log (1 + (128 : ℝ) / 2) / log (1 + (4 : ℝ) / 2) := (by
    rw [show 1 + (128 : ℝ) / 2 = 65 by nN, show 1 + (4 : ℝ) / 2 = 3 by nN, lt_div_iff₀ (log_pos (by nN))]
    lO [hlg]); rw [mul_div_assoc]; norm_num at z0 ⊢; lO [z0] }
 { have hlg : log 65 < 3 * log 5 := (by {
    sA [log_pow, Nat.cast_ofNat] using log_lt_log (by nN : (0 : ℝ) < 65)
     (by nN : (65 : ℝ) < 5 ^ 3) }); have z0 : log (1 + (256 : ℝ) / 4) / log (1 + (16 : ℝ) / 4) < 3 := (by
    rw [show 1 + (256 : ℝ) / 4 = 65 by nN, show 1 + (16 : ℝ) / 4 = 5 by nN, div_lt_iff₀ (log_pos (by nN))]
    lO [hlg]); rw [mul_div_assoc]; norm_num at z0 ⊢; lO [z0] } }
/-! ## Section 4: Aggarwal–Vitter '88 Theorem 3.3 General `p × q` Matrix Transposition -/
/-- Aggarwal–Vitter '88 Theorem 3.3 matrix transposition I/O scale with `N = p * q`, exact `min(p, q)`
asymmetry, and mandatory `1 +` inside logarithms
(`Θ((N/B)(1 + log(1 + min(M, 1 + min(p, q), 1 + N/B)) / log(1 + M/B)))`). -/
noncomputable def transposeScale (p q M B : ℕ) : ℝ := (((p * q : ℕ) : ℝ) / B) * (1 + log (1 + min (M : ℝ) (min (1 +
  min (p : ℝ) (q : ℝ)) (1 + ((p * q : ℕ) : ℝ) / B))) / log (1 + (M : ℝ) / B))
/-- **`1 +` Positive-Logarithm Guard Witness (`av88_transpose_one_plus_guard_witness`):**
At `p = 2, q = 4` (`N = 8`), `B = 16`, `M = 16`, dropping `1 +` inside `log(N / B)` gives a
negative logarithm `log(8 / 16) < 0`, whereas `transposeScale 2 4 16 16 > 0`. -/
theorem av88_transpose_one_plus_guard_witness : log ((8 : ℝ) / 16) < 0 ∧ 0 < log (1 + ((2 * 4 : ℕ) : ℝ) / 16) ∧ 0 <
 transposeScale 2 4 16 16 := by {
 refine ⟨log_neg (by nN) (by nN), log_pos (by nN), ?_⟩; unfold transposeScale; exact mul_pos (by nN)
  (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (lNn (le_add_of_nonneg_right (pz : (0 : ℝ) ≤ min _ _))) (log_pos
  (by nN)).le)) }
/-- Asymmetric `p × q` transpose witness (`N = 65536, M = 512, B = 16`): `256 × 256` strictly exceeds thin `2 × 32768`,
confirming AV '88 Theorem 3.3's exact `min(p, q)` dependence rather than symmetric `√N`. -/
theorem av88_transpose_asymmetric_min_pq_witness : 256 * 256 = 2 * 32768 ∧ transposeScale 2 32768 512 16 <
 transposeScale 256 256 512 16 := by {
 refine ⟨(by nN), ?_⟩; unfold transposeScale; push_cast; norm_num [min_def]; exact div_lt_div_of_pos_right (log_lt_log
 (by nN) (by nN)) (log_pos (by nN)) }
private theorem transPerm_inv_aux (a b : ℕ) (x : Fin (a * b)) : ((x.val % b) * a + x.val / b) % a * b + ((x.val % b) * a
 + x.val / b) / a = x.val := by {
 rcases Nat.eq_zero_or_pos a with rfl | ha; { simp at x; exact Fin.elim0 x };
 rcases Nat.eq_zero_or_pos b with rfl | hb; { simp at x; exact Fin.elim0 x };
 have hd : x.val / b < a := div_lt_of_lt_mul (nMC a b ▸ x.isLt); rw [Nat.add_comm ((x.val % b) * a),
  Nat.add_mul_mod_self_right, mod_eq_of_lt hd, Nat.add_mul_div_right _ _ ha, div_eq_of_lt hd, nZAdd];
 have hdm := div_add_mod x.val b; rw [nMC b (x.val / b)] at hdm; omega }
/-- Bijection for row-major to column-major transposition of a `p × q` matrix. -/
def transPerm (p q : ℕ) : Equiv.Perm (Fin (p * q)) where
  toFun i := ⟨(i.val % q) * p + i.val / q, by
   rcases Nat.eq_zero_or_pos q with rfl | hq; { simp at i; exact Fin.elim0 i };
   have h1 : (i.val % q + 1) * p ≤ q * p := nMMR p (mod_lt i.val hq); rw [Nat.add_one_mul] at h1;
   exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (nMC p q))) _)
    (h1.trans_eq (nMC q p))⟩
  invFun j := ⟨(j.val % p) * q + j.val / p, by
   rcases Nat.eq_zero_or_pos p with rfl | hp; { simp at j; exact Fin.elim0 j };
   have h1 : (j.val % p + 1) * q ≤ p * q := nMMR q (mod_lt j.val hp); rw [Nat.add_one_mul] at h1;
   exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (div_lt_of_lt_mul j.isLt) _) h1⟩
  left_inv i := Fin.ext (transPerm_inv_aux p q i)
  right_inv j := Fin.ext (transPerm_inv_aux q p ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (nMC p q)⟩)
/-- **`AV '88` Thm. 3.3 `p × q` Transpose Scale Bound (`av88_matrix_transpose_io_theta`):** For `1 ≤ p, q, B ≤ M < p*q`,
`0 < transposeScale p q M B ≤ N / B + 2 * sortingScale C`, and `transPerm p q` needs ≥ 1 I/O when `2 ≤ min p q`. -/
theorem av88_matrix_transpose_io_theta (p q M B : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hB : 1 ≤ B) (hBM : B ≤ M) (hMN : M < p *
  q) : let C : Config := ⟨p * q, M, B, hB, hBM, hMN⟩; 0 < transposeScale p q M B ∧ transposeScale p q M B ≤ ((p * q : ℕ)
  : ℝ) / B + 2 * sortingScale C ∧ (2 ≤ p → 2 ≤ q → ∀ t, Run 0 (file C (transPerm p q)) t → (∀ i : Fin cN(C), t.disk
  i.val = some i) → False) := by {
 intro C; have z7 : (0 : ℝ) < B := cPos' hB; have z0 : 0 < log (1 + (M : ℝ) / B) := log_pos
  (by have : (1 : ℝ) ≤ (M : ℝ) / B := (one_le_div z7).mpr (by emc hBM); lO [this]); have z3 : (1 : ℝ) ≤ ((p * q : ℕ) :
 ℝ) / B := (one_le_div z7).mpr (by emc le_trans hBM hMN.le); have z2 : 0 ≤ min (M : ℝ) (min (1 + min (p : ℝ) (q : ℝ)) (1
 + ((p * q : ℕ) : ℝ) / B)) := pz; refine ⟨mul_pos (div_pos (cPos' (Nat.mul_pos hp hq)) z7) (add_pos_of_pos_of_nonneg
 zero_lt_one (div_nonneg (lNn (le_add_of_nonneg_right z2)) z0.le)), ?_, fun _ hq2 t hrun hdisk => ?_⟩; {
 unfold transposeScale sortingScale; dO [C]; set x := ((p * q : ℕ) : ℝ) / B; have hmin : min (M : ℝ) (min (1 + min (p :
 ℝ) (q : ℝ)) (1 + x)) ≤ 1 + x := (min_le_right _ _).trans (min_le_right _ _); have hsqx : 1 + (1 + x) ≤ (1 + x) ^ 2 :=
  (by {
 have h1 : (1 + x) * 2 ≤ (1 + x) ^ 2 := by { rw [pow_two]; exact mlml (by lO [z3]) (by lO [z3]) }; lO [h1, z3] }); have
  hdiv : log (1 + min (M : ℝ) (min (1 + min (p : ℝ) (q : ℝ)) (1 + x))) / log (1 + (M : ℝ) / B) ≤ 2 * (log (1 + x) / log
 (1 + (M : ℝ) / B)) := (by {
 rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (((lLeL pz (by lO [hmin])).trans (lLeL pz hsqx)).trans_eq
 (by rw [log_pow]; ring)) z0.le }); exact (mlml (add_le_add_right hdiv 1) pz).trans_eq (by dO [x]; ring) }; {
 have z5 := hrun.disk_eq_of_zero; have z6 : 1 < cN(C) := Nat.lt_of_lt_of_le hq2 (Nat.le_mul_of_pos_left q hp);
 have h1' := hdisk ⟨1, z6⟩; rw [congrFun z5 1] at h1'; have hfi : (file C (transPerm p q)).disk 1 = some (transPerm p q
  ⟨1, z6⟩) := (by sO [file, z6, ↓reduceDIte]); rw [hfi, oSIeq] at h1'; have hv := cVal h1'; change (1 % q) * p + 1 / q
  = 1 at hv; rw [mod_eq_of_lt hq2, div_eq_of_lt hq2] at hv; omega } }
/-! ## Section 5: Hong–Kung '81 Red-Blue Pebble `Ω(n^3 / (B √M))` MatMul Lower Bound -/
/-- 3D Loomis–Whitney Cauchy–Schwarz inequality: `T.card ^ 2 ≤ U_A.card * U_B.card * U_C.card` for `T` projections. -/
theorem hong_kung_loomis_whitney_3d (n : ℕ) (T : Finset (Fin n × Fin n × Fin n)) : let U_A := T.image fun p => (p.1,
  p.2.2); let U_B := T.image fun p => (p.2.2, p.2.1); let U_C := T.image fun p => (p.1, p.2.1); T.card ^ 2 ≤ U_A.card *
  U_B.card * U_C.card := by classical {
 intro U_A U_B U_C; let f : Fin n × Fin n → ℕ := fun q => (T.filter fun p => (p.1, p.2.1) = q).card;
 let a : Fin n → ℕ := fun i => (U_A.filter fun r => r.1 = i).card; let b : Fin n → ℕ := fun j => (U_B.filter fun r =>
 r.2 = j).card; have z3 : T.card = ∑ q ∈ U_C, f q := card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n × Fin n =>
 (p.1, p.2.1)) (s := T) (t := U_C) (fun _ hp => mIof _ hp); have z4 : ∀ q : Fin n × Fin n, f q ≤ a q.1 ∧ f q ≤ b q.2 :=
  fun q => ⟨card_le_card_of_injOn (fun p => (p.1, p.2.2)) (fun _ hp => by {
 rcases mfmp hp with ⟨hpT, rfl⟩; exact mfmpr ⟨mIof _ hpT, rfl⟩ }) (fun _ h1 _ h2 heq => (by {
 rcases Prod.mk.inj heq with ⟨hi, hk⟩; rcases Prod.mk.inj ((mfmp h1).2.trans (mfmp h2).2.symm) with ⟨_, hj⟩;
 exact Prod.ext hi (Prod.ext hj hk) })), card_le_card_of_injOn (fun p => (p.2.2, p.2.1)) (fun _ hp => by {
 rcases mfmp hp with ⟨hpT, rfl⟩; exact mfmpr ⟨mIof _ hpT, rfl⟩ }) (fun _ h1 _ h2 heq => (by {
 rcases Prod.mk.inj heq with ⟨hk, hj⟩; rcases Prod.mk.inj ((mfmp h1).2.trans (mfmp h2).2.symm) with ⟨hi, _⟩;
 exact Prod.ext hi (Prod.ext hj hk) }))⟩;
 have z5 : (T.card : ℝ) ^ 2 ≤ (U_C.card : ℝ) * ∑ q ∈ U_C, (f q : ℝ) ^ 2 := (by {
  have hnn : (0 : ℝ) ≤ ∑ x ∈ U_C, ∑ y ∈ U_C, ((f x : ℝ) - (f y : ℝ)) ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _
   => sq_nonneg _; have z6 : ∑ x ∈ U_C, ∑ y ∈ U_C, ((f x : ℝ) - (f y : ℝ)) ^ 2 = 2 * (U_C.card : ℝ) * (∑ x ∈ U_C, (f x
   : ℝ) ^ 2) - 2 * (∑ x ∈ U_C, (f x : ℝ)) ^ 2 := (by {
   simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
   nsmul_eq_mul, mul_assoc, ← mul_sum, ← sum_mul]; ring }); rw [(by emc z3 : (T.card : ℝ) = ∑ q ∈ U_C, (f q : ℝ))];
  lO [hnn, z6] }); have z0 : ∑ q ∈ U_C, (f q : ℝ) ^ 2 ≤ (U_A.card : ℝ) * (U_B.card : ℝ) := (by {
  have z1 : ∑ i : Fin n, a i = U_A.card := (card_eq_sum_card_fiberwise (f := fun r : Fin n × Fin n => r.1) (s := U_A)
   (t := univ) (fun _ _ => mUv _)).symm; have z2 : ∑ j : Fin n, b j = U_B.card := (card_eq_sum_card_fiberwise (f := fun
   r : Fin n × Fin n => r.2) (s := U_B) (t := univ) (fun _ _ => mUv _)).symm; have h3 : ∑ q : Fin n × Fin n, a q.1 * b
   q.2 = (∑ i : Fin n, a i) * (∑ j : Fin n, b j) := (by {
   rw [sum_prod_type, sum_mul]; exact sum_congr rfl fun _ _ => by dO0; rw [← mul_sum] }); emc (sum_le_sum fun q _ =>
   (by rw [pow_two]; exact Nat.mul_le_mul (z4 q).1 (z4 q).2)).trans ((sum_le_univ_sum_of_nonneg (fun _ => nZl _) :
   ∑ q ∈ U_C, a q.1 * b q.2 ≤ _).trans (by rw [h3, z1, z2])) });
 emc (by push_cast; exact z5.trans ((mlml z0 (nCn _)).trans_eq (by ring)) : ((T.card ^ 2 : ℕ) : ℝ) ≤
  ((U_A.card * U_B.card * U_C.card : ℕ) : ℝ)) }
/-- **`Hong–Kung '81` Red-Blue Pebble `Ω(n^3 / (B √M))` MatMul Lower Bound (`hong_kung_81_matmul_io_lb`):** Every phase
with `≤ 2M` operand accesses satisfies `|P_r| ≤ (2M)^{3/2}`, forcing `I/Os ≥ Ω(n³ / (B √M))` for `8M ≤ n²`. -/
theorem hong_kung_81_matmul_io_lb (n M B R : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) (hB : 1 ≤ B) (hm2 : 8 * M ≤ n ^ 2) (P : Fin R
 → Finset (Fin n × Fin n × Fin n)) (hcover : ∀ t : Fin n × Fin n × Fin n, ∃ r : Fin R, t ∈ P r) (hcap : ∀ r : Fin R, ((P
 r).image fun p => (p.1, p.2.2)).card ≤ 2 * M ∧ ((P r).image fun p => (p.2.2, p.2.1)).card ≤ 2 * M ∧ ((P r).image fun p
 => (p.1, p.2.1)).card ≤ 2 * M) : (1 / 16 : ℝ) * (n : ℝ) ^ 3 / ((B : ℝ) * sqrt (M : ℝ)) ≤ ((R - 1 : ℕ) : ℝ) * ((M : ℝ) /
 B) + (M : ℝ) / B := by {
 have _ := hm2; have z3 : ∀ r : Fin R, ((P r).card : ℝ) ≤ (2 * (M : ℝ)) * sqrt (2 * (M : ℝ)) := fun r => by {
  rcases hcap r with ⟨ha, hb, hc⟩; have h1 : (P r).card ^ 2 ≤ (2 * M) ^ 3 := (by {
   sA [pow_three, mul_assoc] using
   (hong_kung_loomis_whitney_3d n (P r)).trans (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) });
  exact (abs_le_of_sq_le_sq' (by {
   rw [mul_pow, sq_sqrt pz, show (2 * (M : ℝ)) ^ 2 * (2 * (M : ℝ)) = (2 * (M : ℝ)) ^ 3 by ring]; emc h1 }) pz).2 }
 have z7 : (n : ℝ) ^ 3 ≤ (R : ℝ) * ((2 * (M : ℝ)) * sqrt (2 * (M : ℝ))) := (by
  have z6 := (cLeC fun t (_ : t ∈ univ) => by obtain ⟨r, hr⟩ := hcover t; exact mem_biUnion.mpr ⟨r, mUv r, hr⟩).trans
   card_biUnion_le;
  rw [show (univ : Finset (Fin n × Fin n × Fin n)).card = n ^ 3 by sO [card_univ, card_prod, card_fin]; ring] at z6;
  exact (by emc z6 : (n : ℝ) ^ 3 ≤ ∑ r : Fin R, ((P r).card : ℝ)).trans ((sum_le_sum (s := (univ : Finset (Fin R)))
   fun r _ => z3 r).trans (by sO [sum_const, card_univ, card_fin, nsmul_eq_mul, le_refl])) )
 have z1 : (0 : ℝ) < B := cPos' hB; have z0 : 0 < sqrt (M : ℝ) := sqrt_pos.mpr (cPos' hM); have z2 : 1 ≤ R := (by {
 by_contra h0; have hR0 : R = 0 := om; rw [hR0, Nat.cast_zero, zero_mul] at z7;
 lO [z7, pow_pos (cPos' hn : (0 : ℝ) < n) 3] });
 have z5 : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := (by emc sub_add_cancel z2); rw [show ((R - 1 : ℕ) : ℝ) * ((M : ℝ) / B) +
  (M : ℝ) / B = (R : ℝ) * (M : ℝ) / B by rw [← add_one_mul, z5]; ring]; rw [sqrt_mul (by nN) (M : ℝ)] at z7;
 have z4 : (n : ℝ) ^ 3 ≤ 4 * (R : ℝ) * (M : ℝ) * sqrt (M : ℝ) := z7.trans ((by ring : (R : ℝ) * ((2 * (M : ℝ)) *
  (sqrt 2 * sqrt (M : ℝ))) = (2 * sqrt 2) * ((R : ℝ) * (M : ℝ) * sqrt (M : ℝ))).le.trans ((mlmr (show 2 * sqrt 2 ≤ 4 by
  lO [(sqrt_le_iff.mpr ⟨(by nN), (by nN)⟩ : sqrt 2 ≤ 2)]) pz).trans_eq (by ring)));
 rw [div_le_div_iff₀ (mul_pos z1 z0) z1]; lO [mlml z4 z1.le, (pz : 0 ≤ (R : ℝ) * (M : ℝ) * ((B : ℝ) * sqrt (M : ℝ)))] }
end MacroSec
end PNP.AggarwalVitterExternalSortingCore
