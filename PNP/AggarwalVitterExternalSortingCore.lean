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
  C.block) := by have hi := (w.disk i).isLt; unfold Window.address; exact ⟨by omega, by omega⟩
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
theorem Run.disk_eq_of_zero {s t : Stores C α} (h : Run 0 s t) : t.disk = s.disk := by
 generalize hn : 0 = k at h; induction h with
 | nil => { rfl } | internal _ hi ih => { exact hi.1.trans (ih hn) } | input => { omega } | output => { omega }
/-- Concatenating two runs adds their I/O counts. -/
theorem Run.trans {m n : ℕ} {s t u : Stores C α} (h : Run m s t) (k : Run n t u) : Run (m + n) s u := by
 induction k with
 | nil => { simpa using h } | internal _ hi ih => { exact .internal (ih h) hi }
 | input w erase _ hi ih => { exact .input w erase (ih h) hi }
 | output w erase _ hi ih => { exact .output w erase (ih h) hi }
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
def Action.cost : Action C → ℕ
| .rearrange _ => 0
| .input _ _ | .output _ _ => 1
/-- Single-step store update; all source values come from the pre-action store. -/
noncomputable def Action.perform : Action C → Stores C α → Stores C α
  | .rearrange src, s => ⟨fun j => (src j).bind s.ram, s.disk⟩
  | .input w erase, s =>
    ⟨Function.extend w.ram (fun i => s.disk (w.address i)) s.ram,
      Function.extend w.address (fun i => if erase then none else s.disk (w.address i)) s.disk⟩
  | .output w erase, s =>
    ⟨Function.extend w.ram (fun i => if erase then none else s.ram (w.ram i)) s.ram,
      Function.extend w.address (fun i => s.ram (w.ram i)) s.disk⟩
/-- Every policy action has a physical trace at exactly its indicated cost. -/
theorem Action.legal (a : Action C) (s : Stores C α) : Run a.cost s (a.perform s) := by cases a with
 | rearrange src => {
 apply Run.internal (.nil s); refine ⟨rfl, fun j v hj => ?_⟩; change (src j).bind s.ram = some v at hj;
 cases h : src j with | none => { simp [h] at hj } | some i => { exact ⟨i, by simpa [h] using hj⟩ } }
 | input w erase => {
 apply Run.input w erase (.nil s); simp only [Input, Action.perform]; exact ⟨w.ram.injective.extend_apply _ _, fun _ h
 => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi, w.address_injective.extend_apply _ _, fun _ h =>
 Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi⟩ }
 | output w erase => {
 apply Run.output w erase (.nil s); simp only [Output, Action.perform]; exact ⟨w.address_injective.extend_apply _ _, fun
 _ h => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi, w.ram.injective.extend_apply _ _, fun _ h =>
 Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i hi⟩ }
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
theorem execute_legal {Obs : Type*} (obs : (Fin C.memory → Option α) → Obs) (p : Policy C Obs) (fuel :
  ℕ) {hist : List Obs} {s t : Stores C α} {k : ℕ} (h : execute obs p fuel hist s = some (k, t)) : Run k s t := by
 induction fuel generalizing hist s k t with
 | zero => { simp [execute] at h } | succ n ih => {
 cases ha : p (obs s.ram :: hist) with
 | none => {
 have he : (0, s) = (k, t) := (by { simpa [execute, ha] using h }); obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact .nil _ }
 | some a => {
 cases he : execute obs p n (obs s.ram :: hist) (a.perform s) with
 | none => { simp [execute, ha, he] at h }
 | some res => { obtain ⟨j, u⟩ := res; have hx : (a.cost + j, u) = (k, t) := (by { simpa [execute, ha, he] using h });
                 obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx; exact (a.legal s).trans (ih he) } } }
/-- Policy sorting cost: halts from every permuted `file C π` with empty RAM and `0, …, N-1` in first `N` disk slots. -/
def SortsAtCost {Obs : Type*} (C : Config) (obs : (Fin C.memory → Option (Fin C.records)) → Obs) (p : Policy C
  Obs) (cost : Equiv.Perm (Fin C.records) → ℕ) : Prop := ∀ π : Equiv.Perm (Fin C.records), ∃ fuel t,
  execute obs p fuel [] (file C π) = some (cost π, t) ∧ (∀ j, t.ram j = none) ∧ ∀ i : Fin C.records, t.disk i.val =
  some i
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
local macro "NB " c:ident : term => `((($c).records : ℝ) / ($c).block)
local macro "MB " c:ident : term => `((($c).memory : ℝ) / ($c).block)
local macro "B12 " c:ident : term => `(12 * (1 + (($c).memory : ℝ) / ($c).block))
local macro "PermR " c:ident : term => `(Equiv.Perm (Fin ($c).records))
local macro "StoresR " c:ident : term => `(Stores ($c) (Fin ($c).records))
local macro "FR " c:ident : term => `(Fin ($c).records)
local macro "FM " c:ident : term => `(Fin ($c).memory)
local macro "cN " c:ident : term => `(($c).records)
local macro "cM " c:ident : term => `(($c).memory)
local macro "cB " c:ident : term => `(($c).block)
local macro "finR " c:ident : term => `(List.finRange ($c).records)
local macro "cmpC " c:ident : term => `(comparisons $c)
local macro "sSc " c:ident : term => `(sortingScale $c)
local macro "bPos " c:ident : term => `((($c).block_pos))
local macro "cCho" : term => `(Classical.choose) local macro "cSpe" : term => `(Classical.choose_spec)
local macro "mfmp" : term => `(Finset.mem_filter.mp) local macro "mfmpr" : term => `(Finset.mem_filter.mpr)
local macro "mImp" : term => `(Finset.mem_image.mp) local macro "mImpr" : term => `(Finset.mem_image.mpr)
local macro "mIof" : term => `(Finset.mem_image_of_mem) local macro "mSmp" : term => `(Finset.mem_sdiff.mp)
local macro "extAp" : term => `(Function.extend_apply') local macro "mlml" : term => `(mul_le_mul_of_nonneg_left)
local macro "mlmr" : term => `(mul_le_mul_of_nonneg_right) local macro "aR" : term => `(Action.rearrange)
local macro "aO" : term => `(Action.output) local macro "aI" : term => `(Action.input)
local macro "pzt" : tactic => `(tactic| positivity) local macro "dEqT" : term => `(dite_eq_left_of_eq_true)
local macro "dEqF" : term => `(dite_eq_right_of_eq_false) local macro "cVal" : term => `(congrArg Fin.val)
local macro "isEx" : term => `(Option.isSome_iff_exists.mp)
local macro "emc " t:term : tactic => `(tactic| exact_mod_cast $t)
local macro "nMMR" : term => `(Nat.mul_le_mul_right) local macro "nMML" : term => `(Nat.mul_le_mul_left)
local macro "bNC" : term => `(Bool.noConfusion) local macro "oInj" : term => `(Option.some.inj)
local macro "cPos'" : term => `(Nat.cast_pos.mpr) local macro "fEqT" : term => `(Bool.false_eq_true)
local macro "nZl" : term => `(Nat.zero_le) local macro "lAA" : term => `(List.append_assoc)
local macro "nZAdd" : term => `(Nat.zero_add) local macro "nSub0" : term => `(Nat.sub_zero)
local macro "nAdd0" : term => `(Nat.add_zero) local macro "nAA" : term => `(Nat.add_assoc)
local macro "nMC" : term => `(Nat.mul_comm) local macro "oSIeq" : term => `(Option.some.injEq)
local macro "pMIeq" : term => `(Prod.mk.injEq) local macro "dEqTT" : term => `(decide_eq_true_eq)
local macro "pNB " c:ident : term => `(1 + (($c).records : ℝ) / ($c).block)
local macro "pMB " c:ident : term => `(1 + (($c).memory : ℝ) / ($c).block)
local macro "lLeL" : term => `(Real.log_le_log) local macro "pLePL" : term => `(pow_le_pow_left₀)
local macro "lNn" : term => `(Real.log_nonneg) local macro "cLeC" : term => `(Finset.card_le_card)
local macro "mUv" : term => `(Finset.mem_univ)
open Finset (mem_filter mem_image mem_range mem_biUnion mem_sdiff mem_union mem_singleton mem_product mem_powerset
 mem_powersetCard card_image_of_injOn card_biUnion_le sum_le_sum mem_coe mem_image_of_mem univ range sdiff_subset
  filter_subset sum_const prod_insert card_image_le mem_insert_of_mem inter_subset_left card_product card_range
   card_univ card_image_of_injective card_powerset card_powersetCard mem_inter mem_union_left mem_union_right
    card_union_of_disjoint sum_insert mem_insert_self card_union_le card_le_univ not_nonempty_iff_eq_empty sum_empty
     card_le_one sum_congr sum_fiberwise_of_maps_to card_le_card_of_injOn card_singleton card_bij prod_congr
      sum_add_distrib sum_sub_distrib filter_congr image_congr image_subset_image filter_subset_filter sdiff_union_inter
       disjoint_left union_empty card_empty prod_singleton filter_true_of_mem prod_mul_distrib subset_union_left
        subset_union_right card_filter_le mul_sum sum_mul sum_nonneg sum_le_univ_sum_of_nonneg mem_insert
         card_eq_sum_card_fiberwise coe_product disjoint_filter insert_eq_of_mem univ_nonempty sup'_le_iff prod_eq_one
          card_lt_card card_pos prod_nonneg filter_eq_empty_iff image_union union_singleton prod_sdiff
           eq_empty_iff_forall_notMem singleton_biUnion eq_univ_iff_forall eq_of_subset_of_card_le)
open Real (log exp exp_pos add_one_le_exp log_le_log log_pos log_pow log_mul log_div log_neg log_nonneg log_lt_log
 log_exp sqrt exp_neg exp_add exp_nat_mul log_le_log_iff log_le_sub_one_of_pos sq_sqrt sqrt_pos sqrt_le_iff sqrt_mul)
open Option (getD_some isSome_iff_exists map_some map_eq_some_iff some_injective isSome_iff_ne_none bind_some)
open Nat (clog cast_nonneg zero_le div_add_mod mod_lt div_mul_le_self div_lt_of_lt_mul not_lt_zero div_eq_of_lt cast_le
 choose_le_choose sub_add_cancel succ_mul le_of_lt_succ choose_mul_factorial_mul_factorial cast_prod cast_mul cast_add
  cast_one add_sub_cancel_right add_sub_cancel_left factorial_pos choose_zero_right mod_eq_of_lt le_div_iff_mul_le
   strong_induction_on le_pow_clog clog_pos clog_le_iff_le_pow add_mul_div_left div_le_div_right factorial_succ
    one_le_iff_ne_zero zero_lt_of_lt div_le_of_le_mul)
open List (append_assoc map_cons pairwise_cons mem_cons mem_append mem_cons_of_mem length_append mem_cons_self
 ext_getElem mem_map flatMap_cons nil_append length_nil sum_cons length_singleton nodup_cons length_cons
  singleton_append map_append map_singleton sum_append sum_singleton nodup_finRange pairwise_iff_getElem finRange
   map_congr_left flatMap_append getElem_map getElem_finRange perm_append_comm getElem_mem idxOf_lt_length_iff
    getElem_idxOf getElem?_eq_getElem getElem_take mem_take_iff_getElem pairwise_map flatMap_singleton range_succ
     mem_finRange length_finRange getElem_append_left getElem_append_right pairwise_append pairwise_singleton
      perm_ext_iff_of_nodup)
open Classical (choose_spec)
open Bool (false_eq_true)
open Equiv (Perm symm_apply_apply apply_symm_apply ofBijective)
open Fintype (card_fin card_perm card_prod bijective_iff_injective_and_card equivFin card_le_of_injective sum_prod_type)
/-! ## Section 2: Constructive `(M/B)`-Way Merge Sort Upper Bound -/
private def repM {σ Obs : Type*} {C : Config} (st₀ : σ) (step : σ → Obs → Option (Action C ×
 σ)) : List Obs → Option (Action C × σ)
 | [] => none
 | [o] => step st₀ o
 | o :: rest => match repM st₀ step rest with
  | none => none | some (_, st) => step st o
private def polM {σ Obs : Type*} {C : Config} (st₀ : σ) (step : σ → Obs → Option (Action C × σ)) : Policy C Obs :=
  fun lg => (repM st₀ step lg).map Prod.fst
private theorem exPolMAux {α σ Obs : Type*} {C : Config} (obs : ((FM C) → Option α) → Obs) (st₀ : σ) (z8 : σ → Obs →
  Option (Action C × σ)) (Inv : σ → Stores C α → Prop) (Done : Stores C α → Prop) (z9 : σ → ℕ) (pot : σ → ℕ) (z1 : ∀ st
  s, Inv st s → z8 st (obs s.ram) = none → Done s) (z5 : ∀ st s a st', Inv st s → z8 st (obs s.ram) = some (a, st') →
  Inv st' (a.perform s) ∧ z9 st' < z9 st ∧ pot st' + a.cost ≤ pot st) : ∀ (m : ℕ) (st : σ) (hist : List Obs) (s : Stores
  C α), z9 st ≤ m → Inv st s → (hist = [] → st = st₀) → (hist ≠ [] → ∃ a0, repM st₀ z8 hist = some (a0,
  st)) → ∃ fuel k t, execute obs (polM st₀ z8) fuel hist s = some (k, t) ∧ Done t ∧ k ≤ pot st := by
 have z2 : ∀ {st : σ} {hist : List Obs} {s : Stores C α}, Inv st s → (hist = [] → st = st₀) → (hist ≠ [] → ∃ a0, repM
 st₀ z8 hist = some (a0, st)) → z8 st (obs s.ram) = none → ∃ fuel k t, execute obs (polM st₀ z8) fuel hist s = some (k,
 t) ∧ Done t ∧ k ≤ pot st := (by {
 intro st hist s z7 hnil hne hnone_s; have hpol : polM st₀ z8 (obs s.ram :: hist) = none := (by {
 unfold polM; cases hist with
 | nil => { have hst := hnil rfl; subst hst; simp [repM, hnone_s] }
 | cons o rest => { obtain ⟨a0, z6⟩ := hne (by simp); simp [repM, z6, hnone_s] } }); exact ⟨1, 0, s,
 by simp [execute, hpol], z1 st s z7 hnone_s, nZl _⟩ }); intro m; induction m with
 | zero => { intro st hist s hm z7 hnil hne;
             exact z2 z7 hnil hne (by {
             cases hs : z8 st (obs s.ram) with | none => rfl | some p => have := z5 st s p.1 p.2 z7 hs; omega }) }
 | succ m ih => {
 intro st hist s hm z7 hnil hne; cases hs : z8 st (obs s.ram) with
 | none => { exact z2 z7 hnil hne hs }
 | some p => { rcases p with ⟨a, st'⟩; obtain ⟨z7', hmeas', hpot'⟩ := z5 st s a st' z7 hs;
               have z0 : repM st₀ z8 (obs s.ram :: hist) = some (a, st') := (by {
               cases hist with
               | nil => { have hst := hnil rfl; subst hst; simp [repM, hs] }
               | cons o rest => { obtain ⟨a0, z6⟩ := hne (by simp); simp [repM, z6, hs] } }); obtain ⟨fuel, k, t, z3,
               z4, hk⟩ := ih st' (obs s.ram :: hist) (a.perform s) (by omega) z7' (fun h => by cases h) (fun _ => ⟨a,
               z0⟩); exact ⟨fuel + 1, a.cost + k, t, by { simp [execute, polM, z0, z3] }, z4, by omega⟩ } }
private theorem exPolM {α σ Obs : Type*} {C : Config} (obs : ((FM C) → Option α) → Obs) (st₀ : σ) (step : σ → Obs →
  Option (Action C × σ)) (Inv : σ → Stores C α → Prop) (Done : Stores C α → Prop) (meas : σ → ℕ) (pot : σ →
  ℕ) {s₀ : Stores C α} (hinit : Inv st₀ s₀) (hnone : ∀ st s, Inv st s → step st (obs s.ram) = none → Done s) (hsome : ∀
  st s a st', Inv st s → step st (obs s.ram) = some (a, st') → Inv st' (a.perform s) ∧ meas st' < meas st ∧ pot st' +
  a.cost ≤ pot st) : ∃ fuel k t, execute obs (polM st₀ step) fuel [] s₀ = some (k, t) ∧ Done t ∧ k ≤ pot st₀ :=
  exPolMAux obs st₀ step Inv Done meas pot hnone hsome (meas st₀) st₀ [] s₀ le_rfl hinit (fun _ => rfl) (fun h =>
  False.elim (h rfl))
private def mkW (C : Config) (base len ramOff : ℕ) (hlenB : len ≤ (cB C)) (hram : ramOff + len ≤ (cM C)) : Window C :=
  ⟨base, len, ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hlenB⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩, ⟨fun i => ⟨ramOff +
  i.val, by { have := i.isLt; omega }⟩, fun i j h => Fin.ext (by { have := Fin.mk.inj h; omega })⟩⟩
private def sIdx (M : ℕ) (cmp : Fin M → Fin M → Bool) : List (Fin M) → List (Fin M)
| [] => []
| x :: xs => insIdx M cmp x (sIdx M cmp xs)
where /-- Insert an index `x` into a sorted index list using `cmp`. -/ insIdx (M : ℕ) (cmp : Fin M → Fin M → Bool) (x :
  Fin M) : List (Fin M) → List (Fin M)
| [] => [x]
| y :: ys => if cmp x y then x :: y :: ys else y :: insIdx M cmp x ys
private theorem insIdxLen (M : ℕ) (cmp : Fin M → Fin M → Bool) (x : Fin M) (xs : List (Fin M)) : (sIdx.insIdx M cmp x
  xs).length = xs.length + 1 := by
 induction xs with | nil => { rfl } | cons y ys ih => { simp only [sIdx.insIdx]; split_ifs <;> simp [ih] }
private theorem sIdxLen (M : ℕ) (cmp : Fin M → Fin M → Bool) (xs : List (Fin M)) : (sIdx M cmp xs).length =
  xs.length := by induction xs with | nil => { rfl } | cons x xs ih => { simp only [sIdx, insIdxLen, ih, length_cons] }
private theorem memInsIdx {M : ℕ} {cmp : Fin M → Fin M → Bool} {x z : Fin M} {xs : List (Fin
  M)} : z ∈ sIdx.insIdx M cmp x xs ↔ z = x ∨ z ∈ xs := by induction xs with
 | nil => { simp [sIdx.insIdx] }
 | cons y ys ih => { simp only [sIdx.insIdx]; split_ifs; { simp }; { simp [ih, or_left_comm] } }
private theorem memSIdx {M : ℕ} {cmp : Fin M → Fin M → Bool} {z : Fin M} {xs : List (Fin M)} : z ∈ sIdx M cmp xs ↔
  z ∈ xs := by induction xs with | nil => { simp [sIdx] } | cons x xs ih => { simp [sIdx, memInsIdx, ih] }
private theorem pwInsIdx {M N : ℕ} (cmp : Fin M → Fin M → Bool) (val : Fin M → Fin N) (P : Fin M → Prop) (z0 : ∀ i j, P
  i → P j → cmp i j = decide (val i ≤ val j)) {x : Fin M} {xs : List (Fin M)} (hx : P x) (hxs : ∀ y ∈ xs, P y) (hpw :
  xs.Pairwise (fun a b => val a ≤ val b)) : (sIdx.insIdx M cmp x xs).Pairwise (fun a b => val a ≤ val b) := by
 induction xs with
 | nil => { simp [sIdx.insIdx] } | cons y ys ih => {
 have hy : P y := hxs y (by simp); have hys : ∀ z ∈ ys, P z := fun z hz => hxs z (by simp [hz]);
 simp only [sIdx.insIdx]; split_ifs with hc; {
 rw [z0 x y hx hy, dEqTT] at hc; refine pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩;
 rcases mem_cons.mp hz with rfl | hz; { exact hc }; { exact hc.trans ((pairwise_cons.mp hpw).1 z hz) } }; {
 have z1 : ¬ val x ≤ val y := (by { intro hle; apply hc; rw [z0 x y hx hy, dEqTT]; exact hle });
 have hlt : val y ≤ val x := le_of_not_ge z1; refine pairwise_cons.mpr ⟨fun z hz => ?_, ih hys (pairwise_cons.mp
 hpw).2⟩; rw [memInsIdx] at hz; rcases hz with rfl | hz; { exact hlt }; { exact (pairwise_cons.mp hpw).1 z hz } } }
private theorem sIdxSortPerm {M N : ℕ} (cmp : Fin M → Fin M → Bool) (val : Fin M → Fin N) (P : Fin M → Prop) (z3 : ∀ i
  j, P i → P j → cmp i j = decide (val i ≤ val j)) (xs : List (Fin M)) (hxs : ∀ y ∈ xs, P y) : (sIdx M cmp
  xs).Pairwise (fun a b => val a ≤ val b) ∧ (sIdx M cmp xs).Perm xs := by induction xs with
 | nil => { exact ⟨.nil, .nil⟩ } | cons x xs ih => {
 have hx : P x := hxs x (by simp); have hxs' : ∀ y ∈ xs, P y := fun y hy => hxs y (by simp [hy]); obtain ⟨hpw, z1⟩ :=
 ih hxs'; have z2 : ∀ y ∈ sIdx M cmp xs, P y := fun y hy => hxs' y (memSIdx.mp hy); refine ⟨pwInsIdx cmp val P z3 hx z2
 hpw, ?_⟩; have z0 : ∀ (z : Fin M) (zs : List (Fin M)), (sIdx.insIdx M cmp z zs).Perm (z :: zs) := (by {
 intro z zs; induction zs with
 | nil => { simp [sIdx.insIdx] } | cons w ws ihw => {
 simp only [sIdx.insIdx]; split_ifs; { exact .refl _ }; { exact (ihw.cons w).trans (.swap z w ws) } } }); exact (z0 x
 _).trans (z1.cons x) }
/-! ### `mkW` & Contiguous Disk-Slice Lemmas -/
private theorem piMkWf {C : Config} {α : Type*} (base len ramOff : ℕ) (hB : len ≤ (cB C)) (hM : ramOff + len ≤
  (cM C)) (s : Stores C α) : let t := (aI (mkW C base len ramOff hB hM) false).perform s; t.disk = s.disk ∧ (∀ i : Fin
  len, t.ram ⟨ramOff + i.val, by { have := i.isLt; omega }⟩ = s.disk (base + i.val)) ∧ (∀ j : (FM C), j.val < ramOff ∨
  ramOff + len ≤ j.val → t.ram j = s.ram j) := by
 dsimp only [Action.perform, mkW, Window.address]; refine ⟨?_, ?_, ?_⟩; {
 funext x; by_cases hx : ∃ i : Fin len, base + i.val = x; {
 rcases hx with ⟨i, rfl⟩; have z0 : Function.Injective (fun a : Fin len => base +
 a.val) := fun a b h => Fin.ext (Nat.add_left_cancel h); exact z0.extend_apply (fun a : Fin len => s.disk (base +
 a.val)) s.disk i }; { exact extAp _ _ _ hx } }; {
 intro i; have z0 : Function.Injective (fun a : Fin len => (⟨ramOff + a.val, by { have := a.isLt; omega }⟩ :
 (FM C))) := fun a b h => Fin.ext (by { have := Fin.mk.inj h; omega }); exact z0.extend_apply (fun a : Fin len => s.disk
 (base + a.val)) s.ram i };
 { intro j hj; apply extAp; rintro ⟨i, hi⟩; have hval : ramOff + i.val = j.val := cVal hi; have := i.isLt; omega }
private theorem poMkWt {C : Config} {α : Type*} (base len ramOff : ℕ) (hB : len ≤ (cB C)) (hM : ramOff + len ≤
  (cM C)) (s : Stores C α) : let t := (aO (mkW C base len ramOff hB hM) true).perform s; (∀ i : Fin len, t.disk (base +
  i.val) = s.ram ⟨ramOff + i.val, by { have := i.isLt; omega }⟩) ∧ (∀ x : ℕ, x < base ∨ base + len ≤ x → t.disk x =
  s.disk x) ∧ (∀ i : Fin len, t.ram ⟨ramOff + i.val, by { have := i.isLt; omega }⟩ = none) ∧ (∀ j : (FM C), j.val <
  ramOff ∨ ramOff + len ≤ j.val → t.ram j = s.ram j) := by
 dsimp only [Action.perform, mkW, Window.address]; have z1 : Function.Injective (fun a : Fin len => base +
 a.val) := fun a b h => Fin.ext (Nat.add_left_cancel h); have z0 : Function.Injective (fun a : Fin len => (⟨ramOff +
 a.val, by { have := a.isLt; omega }⟩ : (FM C))) := fun a b h => Fin.ext (by { have := Fin.mk.inj h; omega });
 refine ⟨?_, ?_, ?_, ?_⟩;
 { intro i; exact z1.extend_apply (fun a : Fin len => s.ram ⟨ramOff + a.val, by { have := a.isLt; omega }⟩) s.disk i };
 { intro x hx; apply extAp; rintro ⟨i, hi⟩; have z2 : base + i.val = x := hi; have := i.isLt; omega };
 { intro i; exact z0.extend_apply (fun _ => none) s.ram i };
 { intro j hj; apply extAp; rintro ⟨i, hi⟩; have z2 : ramOff + i.val = j.val := cVal hi; have := i.isLt; omega }
private def dVL {α : Type*} (dflt : α) (disk : ℕ → Option α) (base len : ℕ) : List α := (finRange len).map (fun i =>
  (disk (base + i.val)).getD dflt)
private def rVL {M : ℕ} {α : Type*} (dflt : α) (ram : Fin M → Option α) (ramOff len : ℕ) : List α := (finRange
  len).map (fun i => if h : ramOff + i.val < M then (ram ⟨ramOff + i.val, h⟩).getD dflt else dflt)
@[simp] private theorem dVLLen {α : Type*} (dflt : α) (disk : ℕ → Option α) (base len : ℕ) : (dVL dflt disk base
  len).length = len := by simp [dVL]
@[simp] private theorem rVLLen {M : ℕ} {α : Type*} (dflt : α) (ram : Fin M → Option α) (ramOff len : ℕ) : (rVL dflt ram
  ramOff len).length = len := by simp [rVL]
private theorem dVLFileP (C : Config) (π : (PermR C)) : let dflt : (FR C) := ⟨0, lt_of_lt_of_le (bPos C)
  (C.block_le.trans C.memory_lt.le)⟩; (dVL dflt (file C π).disk 0 (cN C)).Perm (finR C) := by
 intro dflt; have heq : dVL dflt (file C π).disk 0 (cN C) = (finR C).map π := (by {
 apply ext_getElem; { simp }; { intro i h1 h2; have hi : i < (cN C) := (by simpa using h2); simp [dVL, file] } });
 rw [heq]; exact ((perm_ext_iff_of_nodup ((nodup_finRange (cN C)).map π.injective) (nodup_finRange (cN C))).mpr (fun x
 => (by { simp only [mem_map, mem_finRange, true_and]; exact ⟨fun _ => trivial, fun _ => ⟨π.symm x, by simp⟩⟩ })))
private theorem eqFinRPw {N : ℕ} {L : List (Fin N)} (hpw : L.Pairwise (· ≤ ·)) (z0 : L.Perm (finRange N)) : L =
  finRange N := by
 refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2) hpw ?_ z0;
 exact pairwise_iff_getElem.mpr fun i j hi hj hij => by { simp [Fin.le_def, Nat.le_of_lt hij] }
private theorem dVLEq {α : Type*} (z0 : α) {d₁ d₂ : ℕ → Option α} {base len : ℕ} (h : ∀ i < len, d₁ (base + i) = d₂
  (base + i)) : dVL z0 d₁ base len = dVL z0 d₂ base len := by
 unfold dVL; refine map_congr_left fun i _ => ?_; exact congrArg (fun o => Option.getD o z0) (h i.val i.isLt)
private theorem dVLAdd {α : Type*} (z0 : α) (disk : ℕ → Option α) (base a b : ℕ) : dVL z0 disk base (a + b) =
  dVL z0 disk base a ++ dVL z0 disk (base + a) b := by
 apply ext_getElem; { simp }; {
 intro i h1 h2; have hi : i < a + b := (by simpa using h1); by_cases ha : i < a;
 { rw [getElem_append_left (by simpa using ha)]; simp [dVL] }; {
 rw [getElem_append_right (by { simpa using Nat.le_of_not_lt ha })]; have hb : i - a < b := (by omega); simp [dVL, nAA,
 show a + (i - a) = i by omega] } }
private def pBud (k b N R : ℕ) : ℕ := if R ≤ 1 then 0 else if k ≤ 1 then 0 else (2 * N / b + 2 * R) + pBud k b N ((R + k
  - 1) / k)
termination_by R
decreasing_by
  have hk : 2 ≤ k := by omega
  have hR : 2 ≤ R := by omega
  have := nMMR R hk; have := nMML k hR; exact div_lt_of_lt_mul (by omega)
private theorem pBudLe (k b N : ℕ) (hk : 2 ≤ k) : ∀ R : ℕ, 1 ≤ R → pBud k b N R ≤ clog k R * (2 * N / b) + 6 * R := by
 intro R; induction R using strong_induction_on with
 | _ R ih => {
 intro hR; by_cases hR1 : R ≤ 1; { rw [show R = 1 by omega]; simp [pBud] }; {
 have hk1 : 1 < k := (by omega); have z0 : (R + k - 1) / k < R := div_lt_of_lt_mul (by {
 have := nMMR R hk; have := nMML k (by omega : 2 ≤ R); omega }); have hdiv_two_thirds : 3 * ((R + k - 1) /
 k) ≤ 2 * R := (by {
 have h1 : (R + k - 1) / k ≤ (R + 1) / 2 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by {
 have := nMMR ((R + 1) / 2) hk; omega }); omega }); have hcpos : 1 ≤ clog k R := clog_pos hk1 (by omega); have z2 : (R +
 k - 1) / k ≤ k ^ (clog k R - 1) := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by {
 have z1 := le_pow_clog hk1 R; rw [show k ^ clog k R = k * k ^ (clog k R -
 1) by { conv_lhs => rw [show clog k R = (clog k R - 1) + 1 by omega, pow_succ'] }] at z1; omega });
 have ih_bd := ih ((R + k - 1) / k) z0 (Nat.div_pos (by omega) (by omega)); rw [pBud, ite_eq_right_iff.mpr fun h =>
 absurd h hR1, ite_eq_right_iff.mpr fun h => absurd h (by omega)]; have hm := nMMR (2 * N / b) ((clog_le_iff_le_pow
 hk1).mpr z2); have hadd : (clog k R - 1) * (2 * N / b) + 2 * N / b = clog k R * (2 * N / b) := (by {
 rw [← Nat.add_one_mul, show clog k R - 1 + 1 = clog k R by omega] }); omega } }
/-! ### Shared Buffer, Run-List, and Arithmetic Helpers -/
private def dR (C : Config) : (FR C) := ⟨0, lt_of_lt_of_le (bPos C) (C.block_le.trans C.memory_lt.le)⟩
private def rVal (C : Config) (dflt : (FR C)) (disk : ℕ → Option (FR C)) (bound : ℕ) (runs : List (ℕ × ℕ)) : Prop :=
  ∀ r ∈ runs, 0 < r.2 ∧ r.1 + r.2 ≤ bound ∧ (∀ i < r.2, (disk (r.1 + i)).isSome) ∧ (dVL dflt disk r.1 r.2).Pairwise (· ≤
  ·)
private def rCat {α : Type*} (dflt : α) (disk : ℕ → Option α) (runs : List (ℕ × ℕ)) : List α := runs.flatMap fun r =>
  dVL dflt disk r.1 r.2
private def rTot (runs : List (ℕ × ℕ)) : ℕ := (runs.map Prod.snd).sum
local macro "dVLd " c:ident : term => `(dVL (dR $c))
local macro "rVLd " c:ident : term => `(rVL (dR $c))
local macro "rCatd " c:ident : term => `(rCat (dR $c))
local macro "rVald " c:ident : term => `(rVal ($c) (dR $c))
private theorem rLenLeTot (C : Config) (z2 : (FR C)) (disk : ℕ → Option (FR C)) (z0 : ℕ) (runs : List (ℕ × ℕ)) (hv :
  rVal C z2 disk z0 runs) : runs.length ≤ rTot runs := by induction runs with
 | nil => { simp [rTot] }
 | cons r rs ih => { have h1 : 0 < r.2 := (hv r (by simp)).1; have h2 := ih fun x hx => hv x (by simp [hx]);
                     simp only [rTot, length_cons, map_cons, sum_cons] at h2 ⊢; omega }
private theorem rCatLen {α : Type*} (z1 : α) (disk : ℕ → Option α) (z0 : List (ℕ × ℕ)) : (rCat z1 disk z0).length =
  rTot z0 := by induction z0 <;> simp [rCat, rTot]
private theorem rValMono (C : Config) (z2 : (FR C)) {d₁ d₂ : ℕ → Option (FR C)} {b1 b2 : ℕ} {runs : List (ℕ × ℕ)} (hb :
  b1 ≤ b2) (heq : ∀ x < b1, d₂ x = d₁ x) (hv : rVal C z2 d₁ b1 runs) : rVal C z2 d₂ b2 runs := by
 intro r hr; obtain ⟨z1, hbd, z0, hpw⟩ := hv r hr; refine ⟨z1, by omega, fun i hi => by {
 rw [heq (r.1 + i) (by omega)]; exact z0 i hi }, ?_⟩; rwa [dVLEq z2 fun i hi => heq (r.1 + i) (by omega)]
private theorem rCatEq {α : Type*} (z0 : α) {d₁ d₂ : ℕ → Option α} {bound : ℕ} {runs : List (ℕ × ℕ)} (hbd : ∀ r ∈ runs,
  r.1 + r.2 ≤ bound) (heq : ∀ x < bound, d₂ x = d₁ x) : rCat z0 d₂ runs = rCat z0 d₁ runs := by induction runs with
 | nil => { rfl } | cons r rs ih => {
 simp only [rCat, flatMap_cons]; have hr : r.1 + r.2 ≤ bound := hbd r (by simp); rw [dVLEq z0 fun i hi => heq (r.1 +
 i) (by omega)]; congr 1; exact ih fun x hx => hbd x (by simp [hx]) }
private theorem rCatSwap3 {α : Type*} (z0 : α) (disk : ℕ → Option α) (A B C : List (ℕ × ℕ)) : (rCat z0 disk (A ++ B ++
  C)).Perm (rCat z0 disk B ++ rCat z0 disk (A ++ C)) := by
 simp only [rCat, flatMap_append]; exact (perm_append_comm.append_right _).trans (by simp [lAA])
private theorem rTotPerm {N : ℕ} (z2 : Fin N) (disk : ℕ → Option (Fin N)) (z1 : List (ℕ × ℕ)) (hperm : (rCat z2 disk
  z1).Perm (finRange N)) : rTot z1 = N := by have h1 := hperm.length_eq; rwa [rCatLen, length_finRange] at h1
private theorem pwAppMin {α : Type*} [LinearOrder α] {L R1 R2 : List α} {x : α} (hL : L.Pairwise (· ≤ ·)) (z0 : ∀ a ∈ L,
  (∀ b ∈ x :: R1, a ≤ b) ∧ (∀ b ∈ R2, a ≤ b)) (hx1 : (x :: R1).Pairwise (· ≤ ·)) (hx2 : ∀ b ∈ R2, x ≤ b) : (L ++
  [x]).Pairwise (· ≤ ·) ∧ (∀ a ∈ L ++ [x], (∀ b ∈ R1, a ≤ b) ∧ (∀ b ∈ R2, a ≤ b)) := by
 refine ⟨pairwise_append.mpr ⟨hL, pairwise_singleton _ _, fun a ha b hb => (by {
 simp only [List.mem_singleton] at hb; rw [hb]; exact (z0 a ha).1 x (by simp) })⟩, fun a ha => ?_⟩;
 rcases mem_append.mp ha with ha | ha; { exact ⟨fun b hb => (z0 a ha).1 b (mem_cons_of_mem x hb), (z0 a ha).2⟩ };
 { simp only [List.mem_singleton] at ha; subst ha; exact ⟨(pairwise_cons.mp hx1).1, hx2⟩ }
private theorem dVLSucc {α : Type*} (z0 : α) (disk : ℕ → Option α) (base pos : ℕ) (v : α) (hv : disk (base + pos) = some
  v) : dVL z0 disk base (pos + 1) = dVL z0 disk base pos ++ [v] := by rw [dVLAdd]; congr 1; simp [dVL, hv]
private theorem dVLCons {α : Type*} (z0 : α) (disk : ℕ → Option α) (base pos len : ℕ) (hlt : pos < len) (v : α) (hv :
  disk (base + pos) = some v) : dVL z0 disk (base + pos) (len - pos) = v :: dVL z0 disk (base + (pos + 1)) (len - (pos +
  1)) := by
 rw [show len - pos = 1 + (len - (pos + 1)) by omega, dVLAdd]; simp [dVL, hv, show base + pos + 1 = base + (pos +
 1) by omega]
private theorem memGetSome {α : Type*} : ∀ (xs : List α) (idx : ℕ) (x : α), xs[idx]? = some x → x ∈ xs
| [], _, _, h => by simp at h
| _ :: _, 0, _, h => by { simp at h; subst h; exact mem_cons_self }
| _ :: ys, idx + 1, x, h => by { simp at h; exact mem_cons_of_mem _ (memGetSome ys idx x h) }
private def cDiv (a b : ℕ) : ℕ := (a + b - 1) / b
@[simp] private theorem cDiv0 {b : ℕ} (hb : 1 ≤ b) : cDiv 0 b = 0 := div_eq_of_lt (by omega)
private theorem cDiv1 {n k : ℕ} (hn : 1 ≤ n) (hle : n ≤ k) : cDiv n k = 1 := by
 unfold cDiv; have h1 := Nat.div_pos (by omega : k ≤ n + k - 1) (by omega : 0 < k);
 have h2 := div_lt_of_lt_mul (by omega : n + k - 1 < k * 2); omega
private theorem cDivLe {n k : ℕ} (hk : 1 ≤ k) : cDiv n k ≤ n := by
 unfold cDiv; by_cases hn0 : n = 0; { subst hn0; simp [div_eq_of_lt (by omega : k - 1 < k)] }; by_cases hk1 : k = 1;
 { subst hk1; simp }; by_cases hn1 : n = 1; { subst hn1; simp [Nat.div_self (by omega : 0 < k)] };
 apply div_le_of_le_mul; have h1 : 2 * n ≤ k * n := nMMR n (by omega); have h2 : 2 * k ≤ k * n := (by {
 rw [nMC 2 k]; exact nMML k (show 2 ≤ n by omega) }); omega
private theorem cDivLeDiv1 {a b : ℕ} (hb : 1 ≤ b) : cDiv a b ≤ a / b + 1 := by
 unfold cDiv; have hdiv := div_add_mod a b; have hmod := mod_lt a hb; have h2 := div_lt_of_lt_mul (show a + b - 1 < b *
 (a / b + 2) by { rw [show b * (a / b + 2) = b * (a / b) + 2 * b by ring]; omega }); omega
private theorem cDivSubMin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : cDiv (a - min b a) b + 1 = cDiv a b := by
 by_cases hle : a ≤ b; { rw [min_eq_right hle, Nat.sub_self, cDiv0 hb, cDiv1 ha hle] }; {
 rw [min_eq_left (by omega : b ≤ a)]; unfold cDiv; rw [show a - b + b - 1 = a - 1 by omega, show a + b - 1 = (a - 1) +
 b * 1 by omega, add_mul_div_left _ _ hb] }
private theorem cDivAddLe (a c : ℕ) {b : ℕ} (hb : 1 ≤ b) : cDiv a b + cDiv c b ≤ cDiv (a + c) b + 1 := by
 rcases Nat.eq_zero_or_pos a with rfl | ha; { rw [cDiv0 hb, nZAdd, nZAdd]; omega };
 rcases Nat.eq_zero_or_pos c with rfl | hc; { simp only [cDiv0 hb, nAdd0]; omega }; have hlt : ∀ x : ℕ, 0 < x → (cDiv x
 b - 1) * b < x ∧ 1 ≤ cDiv x b := (by {
 intro x hx; have hx1 : x + b - 1 = (x - 1) + b * 1 := (by omega); unfold cDiv; simp only [hx1,
 add_mul_div_left _ _ hb]; have z0 : (x - 1) / b * b ≤ x - 1 := div_mul_le_self _ _; rw [Nat.add_sub_cancel];
 exact ⟨lt_of_le_of_lt z0 (by omega), Nat.le_add_left 1 _⟩ }); obtain ⟨hxa, hca⟩ := hlt a ha; obtain ⟨hxc, hcc⟩ :=
 hlt c hc; have hac_le : a + c ≤ cDiv (a + c) b * b := (by {
 unfold cDiv; set m := b * ((a + c + b - 1) / b); have hmod : m + (a + c + b - 1) % b = a + c + b - 1 := div_add_mod (a
 + c + b - 1) b; have hltm : (a + c + b - 1) % b < b := mod_lt _ hb; simpa [m, nMC] using (by omega : a + c ≤ m) });
 have hsub : (cDiv a b + cDiv c b - 2) * b = (cDiv a b - 1) * b + (cDiv c b - 1) * b := (by {
 rw [show cDiv a b + cDiv c b - 2 = (cDiv a b - 1) + (cDiv c b - 1) by omega, Nat.add_mul] });
 have hsub_lt := Nat.lt_of_mul_lt_mul_right (show (cDiv a b + cDiv c b - 2) * b < cDiv (a + c) b * b by omega); omega
private theorem oneAddCDivSub {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : 1 + cDiv (n - k) k = cDiv n k := by
 unfold cDiv; rw [show n - k + k - 1 = n - 1 by omega, show n + k - 1 = (n - 1) + k * 1 by omega,
 add_mul_div_left _ _ hk]; omega
private theorem sumCDivLe (rs : List (ℕ × ℕ)) {b : ℕ} (hb : 1 ≤ b) : (rs.map fun r => cDiv r.2 b).sum ≤ rTot rs / b +
  rs.length := by induction rs with
 | nil => { simp [rTot] } | cons r rs ih => {
 have h1 := cDivLeDiv1 (a := r.2) hb; have z0 : r.2 / b + rTot rs / b ≤ (r.2 + rTot rs) / b := (by {
 rw [le_div_iff_mul_le hb]; have := div_mul_le_self r.2 b; have := div_mul_le_self (rTot rs) b; nlinarith });
 simp only [map_cons, sum_cons, length_cons, rTot] at ih z0 ⊢; omega }
private theorem rVLAdd {M : ℕ} {α : Type*} (z0 : α) (ram : Fin M → Option α) (ramOff a b : ℕ) : rVL z0 ram ramOff (a +
  b) = rVL z0 ram ramOff a ++ rVL z0 ram (ramOff + a) b := by
 apply ext_getElem; { simp }; intro i h1 _; have hi : i < a + b := (by simpa using h1); by_cases ha : i < a;
 { rw [getElem_append_left (by simpa using ha)]; simp [rVL] };
 { rw [getElem_append_right (by { simpa using Nat.le_of_not_lt ha })]; simp [rVL, nAA, show a + (i - a) = i by omega] }
private theorem rVLEq {M : ℕ} {α : Type*} (z0 : α) {r₁ r₂ : Fin M → Option α} {ramOff len : ℕ} (h : ∀ j : Fin M, ramOff
  ≤ j.val → j.val < ramOff + len → r₁ j = r₂ j) : rVL z0 r₁ ramOff len = rVL z0 r₂ ramOff len := by
 unfold rVL; refine map_congr_left fun i _ => ?_; split_ifs with hi;
 { exact congrArg (fun o => o.getD z0) (h ⟨ramOff + i.val, hi⟩ (by simp) (by simp [i.isLt])) }; { rfl }
private theorem rVLIn {C : Config} {α : Type*} (z1 : α) (s : Stores C α) (base rd cnt ramOff : ℕ) (hB : cnt ≤
  (cB C)) (hM : ramOff + rd + cnt ≤ (cM C)) : rVL z1 ((aI (mkW C base cnt (ramOff + rd) hB hM) false).perform
  s).ram ramOff (rd + cnt) = rVL z1 s.ram ramOff rd ++ dVL z1 s.disk base cnt := by
 have z0 := piMkWf (C := C) base cnt (ramOff + rd) hB hM s; rw [rVLAdd]; congr 1;
 { exact rVLEq z1 fun j _ hj2 => z0.2.2 j (Or.inl (by omega)) }; {
 apply ext_getElem; { simp }; {
 intro i h1 _; have hi : i < cnt := (by simpa using h1); simp only [rVL, dVL, getElem_map, getElem_finRange,
 Fin.cast_mk]; split_ifs; { exact congrArg (fun o => o.getD z1) (z0.2.1 ⟨i, hi⟩) }; { omega } } }
private theorem dVLOut {C : Config} {α : Type*} (z1 : α) (s : Stores C α) (base wr cnt ramOff : ℕ) (hB : cnt ≤
  (cB C)) (hM : ramOff + cnt ≤ (cM C)) : dVL z1 ((aO (mkW C (base + wr) cnt ramOff hB hM) true).perform s).disk base (wr
  + cnt) = dVL z1 s.disk base wr ++ rVL z1 s.ram ramOff cnt := by
 have z0 := poMkWt (C := C) (base + wr) cnt ramOff hB hM s; rw [dVLAdd]; congr 1;
 { exact dVLEq z1 fun i hi => z0.2.1 (base + i) (Or.inl (by omega)) }; {
 apply ext_getElem; { simp }; {
 intro i h1 _; have hi : i < cnt := (by simpa using h1); simp only [dVL, rVL, getElem_map, getElem_finRange,
 Fin.cast_mk]; split_ifs; { exact congrArg (fun o => o.getD z1) (z0.1 ⟨i, hi⟩) }; { omega } } }
private def sPfx (M : ℕ) (cmp : Fin M → Fin M → Bool) (len : ℕ) : Fin M → Option (Fin M) :=
  let sorted := sIdx M cmp ((finRange M).take len); fun j => sorted[j.val]?
private theorem prSPfx {C : Config} (s : (StoresR C)) (len : ℕ) (z6 : len ≤ (cM C)) (z5 : ∀ i (hi : i < len), (s.ram ⟨i,
  lt_of_lt_of_le hi z6⟩).isSome) : let a := aR (sPfx (cM C) ((cmpC C) s.ram).2 len); let t := a.perform s; (∀ i (hi : i
  < len), (t.ram ⟨i, lt_of_lt_of_le hi z6⟩).isSome) ∧ ((rVLd C) t.ram 0 len).Pairwise (· ≤ ·) ∧ ((rVLd C) t.ram 0
  len).Perm ((rVLd C) s.ram 0 len) := by
 let z8 : List (FM C) := (finRange (cM C)).take len; let z2 := sIdx (cM C) ((cmpC C) s.ram).2 z8;
 let val : (FM C) → (FR C) := fun j => (s.ram j).getD (dR C); have z1 : z8.length = len := (by {
 simp [z8, min_eq_left z6] }); have z0 : z2.length = len := (by simp [z2, sIdxLen, z1]); have z9 : ∀ i j, i.val <
 len → j.val < len → ((cmpC C) s.ram).2 i j = decide (val i ≤ val j) := fun i j hi hj => (by {
 obtain ⟨vi, hvi⟩ := isEx (z5 i.val hi); obtain ⟨vj, hvj⟩ := isEx (z5 j.val hj); simp [comparisons, val, hvi, hvj] });
 have hsp := sIdxSortPerm ((cmpC C) s.ram).2 val (fun j : (FM C) => j.val < len) z9 z8 (fun y hy => by {
 obtain ⟨k, hk, heq⟩ := mem_take_iff_getElem.mp hy; have : k = y.val := (by simpa using cVal heq); omega });
 have z3 : (rVLd C) ((aR (sPfx (cM C) ((cmpC C) s.ram).2 len)).perform s).ram 0 len = z2.map val := (by {
 apply ext_getElem; { simp [z0] }; {
 intro i h1 _; have hi : i < len := (by simpa using h1); simp only [rVL, Action.perform, sPfx, getElem_map,
 getElem_finRange, Fin.cast_mk, nZAdd]; split_ifs; { rw [getElem?_eq_getElem (z0.symm ▸ hi)]; rfl }; { omega } } });
 have z4 : (rVLd C) s.ram 0 len = z8.map val := (by {
 apply ext_getElem; { simp [z1] }; {
 intro i h1 _; have hi : i < len := (by simpa using h1); simp only [rVL, getElem_map, getElem_finRange, Fin.cast_mk,
 nZAdd, z8, getElem_take, val]; split_ifs; { rfl }; { omega } } }); refine ⟨fun i hi => ?_, by {
 rw [z3]; exact pairwise_map.mpr hsp.1 }, by { rw [z3, z4]; exact hsp.2.map val }⟩;
 obtain ⟨k, hk, z7⟩ := mem_take_iff_getElem.mp (hsp.2.mem_iff.mp (getElem_mem (by omega : i < z2.length)));
 have hkv : k = z2[i].val := (by simpa using cVal z7); simp only [Action.perform, sPfx]; change (z2[i]?.bind
 s.ram).isSome = true; rw [getElem?_eq_getElem (by omega : i < z2.length), bind_some, show z2[i] = ⟨k, lt_of_lt_of_le
 (by omega) z6⟩ from Fin.ext hkv.symm]; exact z5 k (by omega)
@[reducible] private def mk1W (C : Config) (addr ramSlot : ℕ) (hram : ramSlot < (cM C)) : Window C :=
  mkW C addr 1 ramSlot (bPos C) (by omega)
@[simp] private theorem cIn1 (C : Config) (addr ramSlot : ℕ) (hram : ramSlot < (cM C)) (e : Bool) : (aI (mk1W C addr
  ramSlot hram) e).cost = 1 := rfl
@[simp] private theorem cOut1 (C : Config) (addr ramSlot : ℕ) (hram : ramSlot < (cM C)) (e : Bool) : (aO (mk1W C addr
  ramSlot hram) e).cost = 1 := rfl
@[simp] private theorem prDisk {C : Config} {α : Type*} (f : (FM C) → Option (FM C)) (s : Stores C α) : ((aR f).perform
  s).disk = s.disk := rfl
@[simp] private theorem cRearr {C : Config} (f : (FM C) → Option (FM C)) : (aR f).cost = 0 := rfl
private theorem piMk1Wf {C : Config} {α : Type*} (addr ramSlot : ℕ) (z0 : ramSlot < (cM C)) (s : Stores C α) : ((aI
  (mk1W C addr ramSlot z0) false).perform s).disk = s.disk ∧ ((aI (mk1W C addr ramSlot z0) false).perform
  s).ram ⟨ramSlot, z0⟩ = s.disk addr ∧ ∀ j : (FM C), j.val ≠ ramSlot → ((aI (mk1W C addr ramSlot z0) false).perform
  s).ram j = s.ram j := by
 have h := piMkWf (C := C) addr 1 ramSlot (bPos C) (by omega) s; exact ⟨h.1, by { simpa using h.2.1 ⟨0, by omega⟩ }, fun
 j hj => h.2.2 j (by omega)⟩
private theorem poMk1Wt {C : Config} {α : Type*} (addr ramSlot : ℕ) (z0 : ramSlot < (cM C)) (s : Stores C α) : ((aO
  (mk1W C addr ramSlot z0) true).perform s).disk addr = s.ram ⟨ramSlot, z0⟩ ∧ (∀ x : ℕ, x ≠ addr → ((aO (mk1W C addr
  ramSlot z0) true).perform s).disk x = s.disk x) ∧ ((aO (mk1W C addr ramSlot z0) true).perform s).ram ⟨ramSlot, z0⟩ =
  none ∧ ∀ j : (FM C), j.val ≠ ramSlot → ((aO (mk1W C addr ramSlot z0) true).perform s).ram j = s.ram j := by
 have h := poMkWt (C := C) addr 1 ramSlot (bPos C) (by omega) s; exact ⟨by { simpa using h.1 ⟨0, by omega⟩ }, fun x hx
 => h.2.1 x (by omega), by { simpa using h.2.2.1 ⟨0, by omega⟩ }, fun j hj => h.2.2.2 j (by omega)⟩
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
private def sM2Step (C : Config) (hM : 2 ≤ (cM C)) (st : M2St) (obs : ((FM C) → Bool) × ((FM C) → (FM C) →
 Bool)) : Option (Action C × M2St) := let r0 : (FM C) := ⟨0, by omega⟩;
 let r1 : (FM C) := ⟨1, by omega⟩; match st.phase with
 | .done => none
 | .clearRam => some (.rearrange (fun _ => none), { st with phase := .done })
 | .copy srcBase pos loaded => if pos < (cN C) then if !loaded then some (.input (mk1W C (srcBase + pos) 0 (by omega))
  false, { st with phase := .copy srcBase pos true }) else some (.output (mk1W C pos 0 (by omega)) true,
  { st with phase := .copy srcBase (pos + 1) false }) else some (.rearrange (fun _ => none),
  { st with phase := .clearRam })
 | .dispatch => match st.pd with
  | (bA, lA) :: (bB, lB) :: rest => some (.rearrange (fun _ => none), ⟨.merge bA lA 0 bB lB 0 st.nF 0 false false, rest,
   st.oR, st.nF + lA + lB⟩)
  | last => match st.oR ++ last with
   | [] => some (.rearrange (fun _ => none), { st with phase := .clearRam })
   | [(b0, _)] => some (.rearrange (fun _ => none), ⟨.copy b0 0 false, [], [], st.nF⟩)
   | nextPass => some (.rearrange (fun _ => none), ⟨.dispatch, nextPass, [], st.nF⟩)
 | .merge bA lA pA bB lB pB outB outP h0 h1 => if !h0 && pA < lA then some (.input (mk1W C (bA + pA) 0 (by omega))
  false, { st with phase := .merge bA lA (pA + 1) bB lB pB outB outP true h1 }) else if !h1 && pB < lB then some (.input
  (mk1W C (bB + pB) 1 (by omega)) false,
  { st with phase := .merge bA lA pA bB lB (pB + 1) outB outP h0 true }) else if h0 && h1 then if obs.2 r0 r1 then some
   (.output (mk1W C (outB + outP) 0 (by omega)) true,
  { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) false h1 }) else some (.output (mk1W C (outB + outP) 1
  (by omega)) true,
  { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) h0 false }) else if h0 then some (.output (mk1W C (outB +
  outP) 0 (by omega)) true,
  { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) false h1 }) else if h1 then some (.output (mk1W C (outB +
  outP) 1 (by omega)) true,
  { st with phase := .merge bA lA pA bB lB pB outB (outP + 1) h0 false }) else some (.rearrange (fun _ => none),
  { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
private def m2V (C : Config) (dflt : (FR C)) (s : (StoresR C)) (b l p : ℕ) (has : Bool) (slot : (FM C)) : List (FR C) :=
  (if has then [(s.ram slot).getD dflt] else []) ++ dVL dflt s.disk (b + p) (l - p)
local macro "m2Vd " c:ident : term => `(m2V ($c) (dR $c))
private def IM2 (C : Config) (hM : 2 ≤ (cM C)) (st : M2St) (s : (StoresR C)) : Prop := (cN C) ≤ st.nF ∧
 match st.phase with
 | .done => (∀ j, s.ram j = none) ∧ (∀ i < (cN C), (s.disk i).isSome) ∧ ((dVLd C) s.disk 0 (cN C)).Pairwise (· ≤ ·) ∧
  ((dVLd C) s.disk 0 (cN C)).Perm (finR C)
 | .clearRam => (∀ i < (cN C), (s.disk i).isSome) ∧ ((dVLd C) s.disk 0 (cN C)).Pairwise (· ≤ ·) ∧ ((dVLd C) s.disk 0
  (cN C)).Perm (finR C)
 | .copy srcBase pos loaded => (cN C) ≤ srcBase ∧ srcBase + (cN C) ≤ st.nF ∧ pos ≤ (cN C) ∧ (loaded = true → pos <
  (cN C) ∧ s.ram ⟨0, by omega⟩ = s.disk (srcBase + pos)) ∧ (∀ i < (cN C), (s.disk (srcBase + i)).isSome) ∧ ((dVLd C)
  s.disk srcBase (cN C)).Pairwise (· ≤ ·) ∧ ((dVLd C) s.disk srcBase (cN C)).Perm (finR C) ∧ (∀ i < pos, s.disk i =
  s.disk (srcBase + i))
 | .dispatch => (rVald C) s.disk st.nF st.pd ∧ (rVald C) s.disk st.nF st.oR ∧ (∀ r ∈ st.oR, (cN C) ≤ r.1) ∧ ((∀ r ∈
  st.pd, (cN C) ≤ r.1) ∨ 2 ≤ st.pd.length + 2 * st.oR.length) ∧ 1 ≤ (st.pd ++ st.oR).length ∧ rTot (st.oR ++ st.pd) =
  (cN C) ∧ ((rCatd C) s.disk (st.oR ++ st.pd)).Perm (finR C)
 | .merge bA lA pA bB lB pB outB outP h0 h1 =>
  let r0 : (FM C) := ⟨0, by omega⟩;
  let r1 : (FM C) := ⟨1, by omega⟩; 0 < lA ∧ 0 < lB ∧ pA ≤ lA ∧ pB ≤ lB ∧ (cN C) ≤ outB ∧ bA + lA ≤ outB ∧ bB + lB ≤
   outB ∧ outB + lA + lB ≤ st.nF ∧ outP + (if h0 then 1 else 0) + (lA - pA) + (if h1 then 1 else 0) + (lB - pB) = lA +
   lB ∧ (h0 = true → ∃ x, s.ram r0 = some x) ∧ (h1 = true → ∃ x, s.ram r1 = some x) ∧ (rVald C) s.disk outB st.pd ∧
   (rVald C) s.disk outB st.oR ∧ (∀ r ∈ st.oR, (cN C) ≤ r.1) ∧ (∀ i < lA, (s.disk (bA + i)).isSome) ∧ (∀ i < lB, (s.disk
   (bB + i)).isSome) ∧ (∀ i < outP, (s.disk (outB + i)).isSome) ∧ ((m2Vd C) s bA lA pA h0 r0).Pairwise (· ≤ ·) ∧
   ((m2Vd C) s bB lB pB h1 r1).Pairwise (· ≤ ·) ∧ ((dVLd C) s.disk outB outP).Pairwise (· ≤ ·) ∧ (∀ x ∈ (dVLd C) s.disk
   outB outP, (∀ y ∈ (m2Vd C) s bA lA pA h0 r0, x ≤ y) ∧ (∀ y ∈ (m2Vd C) s bB lB pB h1 r1, x ≤ y)) ∧ (((dVLd C) s.disk
   outB outP ++ (m2Vd C) s bA lA pA h0 r0 ++ (m2Vd C) s bB lB pB h1 r1 ++ (rCatd C) s.disk (st.oR ++
   st.pd)).Perm (finR C))
private def m2PR (st : M2St) : ℕ := match st.phase with
  | .merge .. => st.oR.length + 1 + (st.pd.length + 1) / 2
  | _ => st.oR.length + (st.pd.length + 1) / 2
private def pM2 (N : ℕ) (st : M2St) : ℕ := match st.phase with
  | .done | .clearRam => 0
  | .copy _ pos loaded => 2 * (N - pos) - (if loaded then 1 else 0)
  | .dispatch => 2 * rTot st.pd + pBud 2 1 N (m2PR st) + 2 * N
  | .merge _ lA pA _ lB pB _ outP _ _ =>
      (lA - pA) + (lB - pB) + (lA + lB - outP) +
      2 * rTot st.pd + pBud 2 1 N (m2PR st) + 2 * N
private def mM2 (N : ℕ) (st : M2St) : ℕ := match st.phase with
  | .done => 0
  | .clearRam => 1
  | .copy _ pos loaded => 2 + 3 * (N - pos) + (if loaded then 0 else 1)
  | .dispatch =>
      4 + 3 * N + (10 * N + 20) * m2PR st +
      3 * rTot st.pd + 4 * st.pd.length + 2 * st.oR.length
  | .merge _ lA pA _ lB pB _ outP _ _ =>
      4 + 3 * N + (10 * N + 20) * m2PR st +
      3 * rTot st.pd + 4 * st.pd.length + 2 * st.oR.length +
      3 + (lA - pA) + (lB - pB) + (lA + lB - outP)
@[simp] private theorem runsTotalLen_initSingletonRuns (N : ℕ) : rTot (iSR N) = N := by
 have z0 : (iSR N).map Prod.snd = List.replicate N 1 := (by { apply ext_getElem <;> simp [iSR] }); simp [rTot, z0]
private theorem rCatISR {α : Type*} (z0 : α) (disk : ℕ → Option α) (k : ℕ) : rCat z0 disk (iSR k) =
  dVL z0 disk 0 k := by induction k with
 | zero => { simp [iSR, rCat, dVL] }
 | succ k ih => { rw [show iSR (k + 1) = iSR k ++ [(k, 1)] by simp [iSR, range_succ], rCat, flatMap_append];
                  exact (congrArg (· ++ _) ih).trans (by simp [dVLAdd]) }
private theorem invM2_init (C : Config) (hM : 2 ≤ (cM C)) (π : (PermR C)) : IM2 C hM (sM2Init (cN C)) (file C π) := by
 dsimp only [IM2, sM2Init]; have z0 : 0 < (cN C) := lt_of_lt_of_le (bPos C) (C.block_le.trans C.memory_lt.le);
 have z1 : (rVald C) (file C π).disk (cN C) (iSR (cN C)) := (by {
 intro r hr; simp only [iSR, mem_map, List.mem_range] at hr; rcases hr with ⟨i, hi, rfl⟩; exact ⟨by omega, by omega, fun
 j hj => by { rw [show j = 0 by omega]; simp [file, hi] }, by simp [dVL]⟩ }); have hN2 : 2 ≤ (cN C) := (lt_of_le_of_lt
 hM C.memory_lt).le; refine ⟨le_rfl, z1, fun _ h => by simp at h, fun _ h => by simp at h, Or.inr (by {
 simp [iSR]; omega }), by { simp [iSR]; exact z0 }, by simp, ?_⟩; rw [nil_append, rCatISR];
 simpa [dR] using dVLFileP C π
private theorem sM2DispC (C : Config) (hM : 2 ≤ (cM C)) (pend outR : List (ℕ × ℕ)) (nf b0 l0 : ℕ) (s : (StoresR C)) (hNF
  : (cN C) ≤ nf) (z3 : (cN C) ≤ b0) (hr0 : 0 < l0 ∧ b0 + l0 ≤ nf ∧ (∀ i < l0, (s.disk (b0 + i)).isSome) ∧ ((dVLd C)
  s.disk b0 l0).Pairwise (· ≤ ·)) (z2 : rTot (outR ++ pend) = (cN C)) (z0 : ((rCatd C) s.disk (outR ++ pend)).Perm
  (finR C)) (z1 : outR ++ pend = [(b0, l0)]) (hm : mM2 (cN C) ⟨.copy b0 0 false, [], [], nf⟩ < mM2 (cN C) ⟨.dispatch,
  pend, outR, nf⟩) (hp : pM2 (cN C) ⟨.copy b0 0 false, [], [], nf⟩ ≤ pM2 (cN C) ⟨.dispatch, pend, outR,
  nf⟩) : let a := aR (fun _ : (FM C) => none); let st' : M2St := ⟨.copy b0 0 false, [], [], nf⟩; IM2 C hM st' (a.perform
  s) ∧ mM2 (cN C) st' < mM2 (cN C) ⟨.dispatch, pend, outR, nf⟩ ∧ pM2 (cN C) st' + a.cost ≤ pM2 (cN C) ⟨.dispatch, pend,
  outR, nf⟩ := by
 have hl0 : l0 = (cN C) := (by { rw [z1] at z2; simpa [rTot] using z2 });
 have hc : (dVLd C) s.disk b0 (cN C) = (rCatd C) s.disk (outR ++ pend) := (by { rw [z1, hl0]; simp [rCat] });
 exact ⟨⟨hNF, z3, by { dsimp only; omega }, nZl _, fun h => bNC h, by { simpa [hl0] using hr0.2.2.1 }, by {
 simpa [hl0] using hr0.2.2.2 }, by { simp only [prDisk]; rw [hc]; exact z0 }, fun _ hi => absurd hi (not_lt_zero _)⟩,
 hm, hp⟩
private theorem sM2DispN (C : Config) (hM : 2 ≤ (cM C)) (pend outR : List (ℕ × ℕ)) (nf : ℕ) (s : (StoresR C)) (hNF :
  (cN C) ≤ nf) (z8 : (rVald C) s.disk nf pend) (z9 : (rVald C) s.disk nf outR) (htot : rTot (outR ++ pend) = (cN C)) (z7
  : ((rCatd C) s.disk (outR ++ pend)).Perm (finR C)) (z3 : 2 ≤ (outR ++ pend).length) (z5 : pend = [] ∨ ∃ r, pend =
  [r]) : let a := aR (fun _ : (FM C) => none); let st' : M2St := ⟨.dispatch, outR ++ pend, [], nf⟩;
  IM2 C hM st' (a.perform s) ∧ mM2 (cN C) st' < mM2 (cN C) ⟨.dispatch, pend, outR, nf⟩ ∧ pM2 (cN C) st' + a.cost ≤
  pM2 (cN C) ⟨.dispatch, pend, outR, nf⟩ := by
 have z4' : (rVald C) s.disk nf (outR ++ pend) := fun r hr => (mem_append.mp hr).elim (z9 r) (z8 r); have z2 := (by {
 simpa [htot] using rLenLeTot C (dR C) s.disk nf _ z4' }); have z1 := rLenLeTot C (dR C) s.disk nf outR z9;
 have z6 : (pend.length + 1) / 2 = pend.length := (by { rcases z5 with rfl | ⟨r, rfl⟩ <;> simp });
 have hdiv : (outR.length + pend.length + 1) / 2 < outR.length + pend.length := (by { simp at z3; omega });
 have hmul : (10 * (cN C) + 20) * ((outR.length + pend.length + 1) / 2) + (10 * (cN C) + 20) ≤ (10 * (cN C) +
 20) * (outR.length + pend.length) := (by { rw [← Nat.mul_succ]; exact nMML (10 * (cN C) + 20) hdiv });
 have z0 : pBud 2 1 (cN C) (outR ++ pend).length = (2 * (cN C) / 1 + 2 * (outR ++
 pend).length) + pBud 2 1 (cN C) (((outR ++ pend).length + 2 - 1) / 2) := (by {
 rw [pBud]; simp [show ¬ outR.length + pend.length ≤ 1 by { simp at z3; omega }] }); have hsub : ((outR ++ pend).length
 + 1) / 2 = ((outR ++ pend).length + 2 - 1) / 2 := (by omega);
 have htr : rTot outR + rTot pend = (cN C) := (by simpa [rTot] using htot); refine ⟨⟨hNF, z4', fun _ h => by simp at h,
 fun _ h => by simp at h, Or.inr (by { simp at z3 ⊢; omega }), by { simp; omega }, by simpa using htot,
 by simpa using z7⟩, by { simp only [mM2, m2PR, length_nil, length_append, nZAdd, z6] at hmul htr z1 z2 ⊢; omega },
 (by { simp only [pM2, m2PR, length_nil, length_append, cRearr, nZAdd, z6] at z0 hsub htr ⊢; rw [z0, Nat.div_one,
       ← hsub]; omega })⟩
private theorem sM2In (C : Config) (hM : 2 ≤ (cM C)) (st : M2St) (bA lA pA bB lB pB outB outP : ℕ) (h0 h1 : Bool) (is0 :
  Bool) (s : (StoresR C)) (hph : st.phase = .merge bA lA pA bB lB pB outB outP h0 h1) (hinv : IM2 C hM st s) (hh_f : (if
  is0 then h0 else h1) = false) (hlt : (if is0 then pA < lA else pB < lB)) :
  let addr := if is0 then bA + pA else bB + pB; let slot := if is0 then 0 else 1;
  let a := aI (mk1W C addr slot (by { dsimp only [slot]; split_ifs <;> omega })) false;
  let st' : M2St := ⟨.merge bA lA (if is0 then pA + 1 else pA) bB lB (if is0 then pB else pB + 1) outB outP (if is0 then
   true else h0) (if is0 then h1 else true), st.pd, st.oR, st.nF⟩; IM2 C hM st' (a.perform s) ∧ mM2 (cN C) st' <
   mM2 (cN C) st ∧ pM2 (cN C) st' + a.cost ≤ pM2 (cN C) st := by
 rcases hinv with ⟨hNF, invM⟩; rw [hph] at invM; rcases invM with ⟨hlA, hlB, hpA, hpB, z10, z8, z6, z1, z7, hs0, hs1,
 z5, hout, z4, z2, z0, z3, hpwA, hpwB, hpwO, hdom, z9⟩; cases is0; {
 simp only [fEqT, ↓reduceIte] at hh_f hlt ⊢; subst hh_f; let a := aI (mk1W C (bB + pB) 1 (by omega)) false;
 let s' := a.perform s; have hact := piMk1Wf (C := C) (bB + pB) 1 (by omega) s; obtain ⟨v, hv⟩ := isEx (z0 pB hlt);
 have hr1' : s'.ram ⟨1, by omega⟩ = some v := (by rw [hact.2.1, hv]); have hr0' : s'.ram ⟨0, by omega⟩ = s.ram ⟨0,
 by omega⟩ := hact.2.2 ⟨0, by omega⟩ (by simp); have hmB : (m2Vd C) s' bB lB (pB + 1) true ⟨1,
 by omega⟩ = (m2Vd C) s bB lB pB false ⟨1, by omega⟩ := (by {
 simp only [m2V, fEqT, ↓reduceIte, nil_append]; rw [hact.1, hr1']; simp only [getD_some, singleton_append];
 exact (dVLCons (dR C) s.disk bB pB lB hlt v hv).symm }); have hmA : (m2Vd C) s' bA lA pA h0 ⟨0,
 by omega⟩ = (m2Vd C) s bA lA pA h0 ⟨0, by omega⟩ := (by { simp only [m2V]; rw [hact.1, hr0'] }); exact ⟨⟨hNF, hlA, hlB,
 hpA, by omega, z10, z8, z6, z1, by { simp at z7 ⊢; omega }, fun hh0 => by { rw [hr0']; exact hs0 hh0 }, fun _ => ⟨v,
 hr1'⟩, by { rw [hact.1]; exact z5 }, by { rw [hact.1]; exact hout }, z4, by { rw [hact.1]; exact z2 },
 by { rw [hact.1]; exact z0 }, by { rw [hact.1]; exact z3 }, by { rw [hmA]; exact hpwA }, by { rw [hmB]; exact hpwB },
 by { rw [hact.1]; exact hpwO }, by { rw [hact.1, hmA, hmB]; exact hdom }, by { rw [hact.1, hmA, hmB]; exact z9 }⟩,
 by { simp only [mM2, hph, m2PR]; omega }, by { simp only [pM2, hph, m2PR, cIn1]; omega }⟩ }; {
 simp only [↓reduceIte] at hh_f hlt ⊢; subst hh_f; let a := aI (mk1W C (bA + pA) 0 (by omega)) false;
 let s' := a.perform s; have hact := piMk1Wf (C := C) (bA + pA) 0 (by omega) s; obtain ⟨v, hv⟩ := isEx (z2 pA hlt);
 have hr0' : s'.ram ⟨0, by omega⟩ = some v := (by rw [hact.2.1, hv]); have hr1' : s'.ram ⟨1, by omega⟩ = s.ram ⟨1,
 by omega⟩ := hact.2.2 ⟨1, by omega⟩ (by simp); have hmA : (m2Vd C) s' bA lA (pA + 1) true ⟨0,
 by omega⟩ = (m2Vd C) s bA lA pA false ⟨0, by omega⟩ := (by {
 simp only [m2V, fEqT, ↓reduceIte, nil_append]; rw [hact.1, hr0']; simp only [getD_some, singleton_append];
 exact (dVLCons (dR C) s.disk bA pA lA hlt v hv).symm }); have hmB : (m2Vd C) s' bB lB pB h1 ⟨1,
 by omega⟩ = (m2Vd C) s bB lB pB h1 ⟨1, by omega⟩ := (by { simp only [m2V]; rw [hact.1, hr1'] }); exact ⟨⟨hNF, hlA, hlB,
 by omega, hpB, z10, z8, z6, z1, by { simp at z7 ⊢; omega }, fun _ => ⟨v, hr0'⟩,
 fun hh1 => by { rw [hr1']; exact hs1 hh1 }, by { rw [hact.1]; exact z5 }, by { rw [hact.1]; exact hout }, z4,
 by { rw [hact.1]; exact z2 }, by { rw [hact.1]; exact z0 }, by { rw [hact.1]; exact z3 }, by { rw [hmA]; exact hpwA },
 by { rw [hmB]; exact hpwB }, by { rw [hact.1]; exact hpwO }, by { rw [hact.1, hmA, hmB]; exact hdom },
 by { rw [hact.1, hmA, hmB]; exact z9 }⟩, by { simp only [mM2, hph, m2PR]; omega },
 by { simp only [pM2, hph, m2PR, cIn1]; omega }⟩ }
private theorem sM2Out (C : Config) (hM : 2 ≤ (cM C)) (st : M2St) (bA lA pA bB lB pB outB outP : ℕ) (h0 h1 : Bool) (is0
  : Bool) (s : (StoresR C)) (hph : st.phase = .merge bA lA pA bB lB pB outB outP h0 h1) (hinv : IM2 C hM st s) (hh_t :
  (if is0 then h0 else h1) = true) (hmin : ∀ x ∈ (m2Vd C) s (if is0 then bB else bA) (if is0 then lB else lA) (if is0
  then pB else pA) (if is0 then h1 else h0) ⟨if is0 then 1 else 0, by split_ifs <;> omega⟩, (s.ram ⟨if is0 then 0 else
  1, by split_ifs <;> omega⟩).getD (dR C) ≤ x) :
  let a := aO (mk1W C (outB + outP) (if is0 then 0 else 1) (by split_ifs <;> omega)) true;
  let st' : M2St := ⟨.merge bA lA pA bB lB pB outB (outP + 1) (if is0 then false else h0) (if is0 then h1 else false),
   st.pd, st.oR, st.nF⟩; IM2 C hM st' (a.perform s) ∧ mM2 (cN C) st' < mM2 (cN C) st ∧ pM2 (cN C) st' + a.cost ≤
   pM2 (cN C) st := by
 rcases hinv with ⟨hNF, invM⟩; rw [hph] at invM; rcases invM with ⟨hlA, hlB, hpA, hpB, z22, z17, z15, z6, z16, hs0, hs1,
 z14, hout, z12, z9, z5, z10, hpwA, hpwB, hpwO, hdom, z19⟩; let slot : (FM C) := ⟨if is0 then 0 else 1,
 by split_ifs <;> omega⟩; let s' := (aO (mk1W C (outB + outP) slot.val slot.isLt) true).perform s;
 have hact := poMk1Wt (C := C) (outB + outP) slot.val slot.isLt s; have z8 : ∀ x < outB + outP, s'.disk x = s.disk x :=
 fun x hx => hact.2.1 x (by omega); have z2 : ∀ x < outB, s'.disk x = s.disk x := fun x hx => z8 x (by omega);
 have z11 : ∃ v, s.ram slot = some v := (by {
 cases is0 <;> simp only [↓reduceIte, fEqT] at hh_t ⊢ <;> [exact hs1 hh_t; exact hs0 hh_t] }); rcases z11 with ⟨v, hv⟩;
 have z7 : s'.disk (outB + outP) = some v := (by rw [hact.1, hv]); have z4 : (dVLd C) s'.disk outB (outP +
 1) = (dVLd C) s.disk outB outP ++ [v] := (by {
 rw [dVLSucc _ _ outB outP v z7, dVLEq (dR C) fun i hi => z8 (outB + i) (by omega)] }); have z16' : outP + 1 + (if (if
 is0 then false else h0) then 1 else 0) + (lA - pA) + (if (if is0 then h1 else false) then 1 else 0) + (lB - pB) = lA +
 lB := (by {
 cases is0 <;> simp only [↓reduceIte, fEqT] at hh_t z16 ⊢ <;> [rw [hh_t] at z16;
 rw [hh_t] at z16] <;> simp only [↓reduceIte] at z16 <;> omega }); have hs0' : (if is0 then false else h0) = true → ∃ v,
 s'.ram ⟨0, by omega⟩ = some v := fun h => (by {
 cases is0; exact (by { rw [hact.2.2.2 ⟨0, by omega⟩ (by simp [slot])]; exact hs0 h }); exact bNC h });
 have hs1' : (if is0 then h1 else false) = true → ∃ v, s'.ram ⟨1, by omega⟩ = some v := fun h => (by {
 cases is0; exact bNC h; exact (by { rw [hact.2.2.2 ⟨1, by omega⟩ (by simp [slot])]; exact hs1 h }) });
 have z23 : (rCatd C) s'.disk (st.oR ++ st.pd) = (rCatd C) s.disk (st.oR ++ st.pd) := rCatEq (dR C) (fun r hr =>
 (mem_append.mp hr).elim (fun h => (hout r h).2.1) (fun h => (z14 r h).2.1)) z2; suffices hrest : ((m2Vd C) s' bA lA pA
 (if is0 then false else h0) ⟨0, by omega⟩).Pairwise (· ≤ ·) ∧ ((m2Vd C) s' bB lB pB (if is0 then h1 else false) ⟨1,
 by omega⟩).Pairwise (· ≤ ·) ∧ ((dVLd C) s'.disk outB (outP + 1)).Pairwise (· ≤ ·) ∧ (∀ x ∈ (dVLd C) s'.disk outB (outP
 + 1), (∀ y ∈ (m2Vd C) s' bA lA pA (if is0 then false else h0) ⟨0, by omega⟩, x ≤ y) ∧ (∀ y ∈ (m2Vd C) s' bB lB pB (if
 is0 then h1 else false) ⟨1, by omega⟩, x ≤ y)) ∧ (((dVLd C) s'.disk outB (outP + 1) ++ (m2Vd C) s' bA lA pA (if is0
 then false else h0) ⟨0, by omega⟩ ++ (m2Vd C) s' bB lB pB (if is0 then h1 else false) ⟨1, by omega⟩ ++
 (rCatd C) s'.disk (st.oR ++ st.pd)).Perm (finR C)) from ⟨⟨hNF, hlA, hlB, hpA, hpB, z22, z17, z15, z6, z16', hs0', hs1',
 rValMono C (dR C) le_rfl z2 z14, rValMono C (dR C) le_rfl z2 hout, z12,
 fun i hi => by { rw [z2 (bA + i) (by omega)]; exact z9 i hi },
 fun i hi => by { rw [z2 (bB + i) (by omega)]; exact z5 i hi }, fun i hi => if hip : i = outP then (by {
 rw [hip]; change (s'.disk (outB + outP)).isSome = true; simp [z7] }) else (by {
 rw [z8 (outB + i) (by omega)]; exact z10 i (by omega) }), hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1,
 hrest.2.2.2.2⟩, by { simp only [mM2, hph, m2PR]; omega }, by { simp only [pM2, hph, m2PR, cOut1]; omega }⟩;
 cases is0; {
 simp only [fEqT, ↓reduceIte, slot] at hh_t hmin hv z4 ⊢; subst hh_t; have hr0' : s'.ram ⟨0, by omega⟩ = s.ram ⟨0,
 by omega⟩ := hact.2.2.2 ⟨0, by omega⟩ (by simp [slot]); have z18 : (m2Vd C) s bB lB pB true ⟨1,
 by omega⟩ = v :: (dVLd C) s.disk (bB + pB) (lB - pB) := (by simp [m2V, hv]); have z20 : (m2Vd C) s' bB lB pB false ⟨1,
 by omega⟩ = (dVLd C) s.disk (bB + pB) (lB - pB) := (by {
 simpa [m2V] using dVLEq (dR C) fun i hi => z2 (bB + pB + i) (by omega) }); have z13 : (m2Vd C) s' bA lA pA h0 ⟨0,
 by omega⟩ = (m2Vd C) s bA lA pA h0 ⟨0, by omega⟩ := (by {
 simp only [m2V, hr0']; congr 1; exact dVLEq (dR C) fun i hi => z2 (bA + pA + i) (by omega) }); have z0 : (v :: (dVLd C)
 s.disk (bB + pB) (lB - pB)).Pairwise (· ≤ ·) := (by rwa [← z18]); have hdom' : ∀ a ∈ (dVLd C) s.disk outB outP, (∀ b ∈
 v :: (dVLd C) s.disk (bB + pB) (lB - pB), a ≤ b) ∧ (∀ b ∈ (m2Vd C) s bA lA pA h0 ⟨0, by omega⟩, a ≤ b) := fun a ha =>
 ⟨fun b hb => (hdom a ha).2 b (by simpa [z18] using hb), (hdom a ha).1⟩;
 have z3 := pwAppMin hpwO hdom' z0 fun x hx => by { simpa [hv] using hmin x hx }; refine ⟨by { rw [z13]; exact hpwA },
 by { rw [z20]; exact (pairwise_cons.mp z0).2 }, by { rw [z4]; exact z3.1 },
 by { rw [z4, z13, z20]; exact fun x hx => ⟨(z3.2 x hx).2, (z3.2 x hx).1⟩ }, ?_⟩; rw [z4, z13, z20, z23];
 rw [z18] at z19; simpa [lAA] using ((((perm_append_comm (l₁ := [v]) (l₂ := (m2Vd C) s bA lA pA h0 ⟨0,
 by omega⟩)).append_left _).append_right _).append_right _).trans (by simpa [lAA] using z19) }; {
 simp only [↓reduceIte, slot] at hh_t hmin hv z4 ⊢; subst hh_t; have hr1' : s'.ram ⟨1, by omega⟩ = s.ram ⟨1,
 by omega⟩ := hact.2.2.2 ⟨1, by omega⟩ (by simp [slot]); have z21 : (m2Vd C) s bA lA pA true ⟨0,
 by omega⟩ = v :: (dVLd C) s.disk (bA + pA) (lA - pA) := (by simp [m2V, hv]); have z13 : (m2Vd C) s' bA lA pA false ⟨0,
 by omega⟩ = (dVLd C) s.disk (bA + pA) (lA - pA) := (by {
 simpa [m2V] using dVLEq (dR C) fun i hi => z2 (bA + pA + i) (by omega) }); have z20 : (m2Vd C) s' bB lB pB h1 ⟨1,
 by omega⟩ = (m2Vd C) s bB lB pB h1 ⟨1, by omega⟩ := (by {
 simp only [m2V, hr1']; congr 1; exact dVLEq (dR C) fun i hi => z2 (bB + pB + i) (by omega) }); have z1 : (v :: (dVLd C)
 s.disk (bA + pA) (lA - pA)).Pairwise (· ≤ ·) := (by rwa [← z21]);
 have z3 := pwAppMin hpwO (by simpa [z21] using hdom) z1 fun b hb => by { simpa [hv] using hmin b hb }; exact ⟨by {
 rw [z13]; exact (pairwise_cons.mp z1).2 }, by { rw [z20]; exact hpwB }, by { rw [z4]; exact z3.1 },
 by { rw [z4, z13, z20]; exact z3.2 }, by { rw [z4, z13, z20, z23]; simpa [z21, lAA] using z19 }⟩ }
private theorem sM2Spec (C : Config) (hM : 2 ≤ (cM C)) (st : M2St) (s : (StoresR C)) (hinv : IM2 C hM st
  s) : match sM2Step C hM st ((cmpC C) s.ram) with
 | none => (∀ j, s.ram j = none) ∧ ∀ i : (FR C), s.disk i.val = some i
 | some (a, st') => IM2 C hM st' (a.perform s) ∧ mM2 (cN C) st' < mM2 (cN C) st ∧ pM2 (cN C) st' + a.cost ≤
  pM2 (cN C) st := by
 rcases hinv with ⟨hNF, hph⟩; cases hphase : st.phase with
 | done => { rw [hphase] at hph; rcases hph with ⟨hram, z19, hpw, z15⟩; simp only [sM2Step, hphase]; refine ⟨hram, fun
             i => ?_⟩; obtain ⟨v, hv⟩ := isEx (z19 i.val i.isLt); simpa [dVL, i.isLt, hv] using congrArg (fun L =>
             L[i.val]?) (eqFinRPw hpw z15) }
 | clearRam => { rw [hphase] at hph; rcases hph with ⟨z19, hpw, z15⟩; simp only [sM2Step, hphase]; exact ⟨⟨hNF, fun _
                 => by simp [Action.perform], z19, hpw, z15⟩, by simp [mM2, hphase], by simp [pM2, hphase]⟩ }
 | copy srcBase pos loaded => {
 rw [hphase] at hph; rcases hph with ⟨z18, z7, z13, hld, z19, hpw, z15, z5⟩; simp only [sM2Step, hphase];
 by_cases hlt : pos < (cN C) <;> simp only [hlt, ↓reduceIte]; {
 cases loaded with
 | false => {
 have hact := piMk1Wf (C := C) (srcBase + pos) 0 (by omega) s; simp only [Bool.not_false, ↓reduceIte]; exact ⟨⟨hNF, z18,
 z7, z13, fun _ => ⟨hlt, by rw [hact.1, hact.2.1]⟩, fun i hi => by { rw [hact.1]; exact z19 i hi },
 by { rw [hact.1]; exact hpw }, by { rw [hact.1]; exact z15 }, fun i hi => by { rw [hact.1]; exact z5 i hi }⟩,
 by simp [mM2, hphase], by { simp [pM2, hphase]; omega }⟩ }
 | true => {
 obtain ⟨_, z9⟩ := hld rfl; have hact := poMk1Wt (C := C) pos 0 (by omega) s; have z16 : ∀ i < (cN C), ((aO (mk1W C pos
 0 (by omega)) true).perform s).disk (srcBase + i) = s.disk (srcBase + i) := fun i hi => hact.2.1 (srcBase +
 i) (by omega); simp only [Bool.not_true]; refine ⟨⟨hNF, z18, z7, by omega, fun h => bNC h, fun i hi => by {
 rw [z16 i hi]; exact z19 i hi }, by { rw [dVLEq (dR C) z16]; exact hpw }, by { rw [dVLEq (dR C) z16]; exact z15 },
 fun i hi => ?_⟩, by { simp [mM2, hphase]; omega }, by { simp [pM2, hphase]; omega }⟩; by_cases hip : i = pos;
 { rw [hip, hact.1, z16 pos hlt, z9] }; { rw [hact.2.1 i hip, z16 i (by omega)]; exact z5 i (by omega) } } }; {
 have z4 : pos = (cN C) := (by omega);
 have z3 : (dVLd C) s.disk 0 (cN C) = (dVLd C) s.disk srcBase (cN C) := map_congr_left fun i _ => by {
 simpa using congrArg (fun o => o.getD (dR C)) (z5 i.val (by omega)) }; refine ⟨⟨hNF, fun i hi => by {
 simp only [prDisk]; rw [z5 i (by omega)]; exact z19 i hi }, by simpa [z3] using hpw, by simpa [z3] using z15⟩, ?_,
 by simp [pM2, hphase]⟩; cases loaded <;> simp [mM2, hphase, z4] } }
 | dispatch => {
 rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hphase hNF hph; subst hphase; rcases hph with ⟨z10, hout, z8, z12,
 hne, htot, z15⟩; simp only [sM2Step]; match pend with
 | (bA, lA) :: (bB, lB) :: rest => {
 have hA := z10 (bA, lA) (by simp); have hB := z10 (bB, lB) (by simp); have htot' : lA + lB + rTot rest = rTot ((bA, lA)
 :: (bB, lB) :: rest) := (by { simp [rTot]; omega }); have z15' : ((dVLd C) s.disk bA lA ++ (dVLd C) s.disk bB lB ++
 (rCatd C) s.disk (outR ++ rest)).Perm (finR C) := (by {
 have hsw := (rCatSwap3 (dR C) s.disk outR [(bA, lA), (bB, lB)] rest).symm.trans (by simpa [lAA] using z15);
 simpa [rCat, lAA] using hsw }); have z2 : outR.length + 1 + (rest.length + 1) / 2 = outR.length + (rest.length + 1 + 1
 + 1) / 2 := (by omega); refine ⟨⟨by { dsimp only; omega }, hA.1, hB.1, nZl _, nZl _, hNF, hA.2.1, hB.2.1, le_rfl,
 by simp, fun h => bNC h, fun h => bNC h,
 by { simpa using (rValMono C (dR C) (by omega) (fun _ _ => rfl) (fun r hr => z10 r (by simp [hr]))) },
 by { simpa [prDisk] using hout }, z8, by simpa using hA.2.2.1, by simpa using hB.2.2.1, fun _ h =>
 absurd h (not_lt_zero _), by { simpa [m2V] using hA.2.2.2 }, by { simpa [m2V] using hB.2.2.2 }, by simp [dVL],
 fun _ h => by simp [dVL] at h, by { simpa [dVL, m2V] using z15' }⟩, ?_, ?_⟩;
 { simp only [mM2, m2PR, length_cons, rTot, map_cons, sum_cons]; rw [z2]; omega };
 { simp only [pM2, m2PR, length_cons, cRearr, rTot, map_cons, sum_cons]; rw [z2]; omega } }
 | [] => {
 match hout_eq : outR with
 | [] => { exfalso; simp at hne }
 | [(b0, l0)] => {
 exact sM2DispC C hM [] [(b0, l0)] nf b0 l0 s hNF (z8 (b0, l0) (by simp)) (hout (b0, l0) (by simp)) htot z15 rfl (by {
 simp only [mM2, nSub0, fEqT, ↓reduceIte]; omega }) (by { simp only [pM2, nSub0, fEqT, ↓reduceIte]; omega }) }
 | _ :: _ :: _ => { exact sM2DispN C hM [] _ nf s hNF z10 hout htot z15 (by simp) (Or.inl rfl) } }
 | [(bLast, lLast)] => {
 match hout_eq : outR with
 | [] => {
 exact sM2DispC C hM [(bLast, lLast)] [] nf bLast lLast s hNF (z12.elim (fun hb => hb (bLast, lLast) (by simp)) (fun h2
 => by simp at h2)) (z10 (bLast, lLast) (by simp)) htot z15 rfl (by {
 simp only [mM2, nSub0, fEqT, ↓reduceIte]; omega }) (by { simp only [pM2, nSub0, fEqT, ↓reduceIte]; omega }) }
 | _ :: rrest => {
 have z21 := sM2DispN C hM [(bLast, lLast)] _ nf s hNF z10 hout htot z15 (by simp) (Or.inr ⟨(bLast, lLast), rfl⟩);
 rcases rrest with _ | ⟨_, _⟩ <;> exact z21 } } }
 | merge bA lA pA bB lB pB outB outP h0 h1 => {
 have z1 : IM2 C hM st s := ⟨hNF, hph⟩; rw [hphase] at hph; rcases hph with ⟨hlA, hlB, hpA, hpB, z20, hAout, hBout,
 houtNF, z11, hs0, hs1, z10, hout, z8, hsomeA, hsomeB, z6, hpwA, hpwB, hpwO, hdom, z15⟩; simp only [sM2Step, hphase];
 by_cases hb1 : (!h0 && pA < lA) = true; {
 simp only [hb1, ↓reduceIte]; simp only [Bool.and_eq_true, Bool.not_eq_true', dEqTT] at hb1; rcases hb1 with ⟨rfl,
 hltA⟩; simpa using sM2In C hM st bA lA pA bB lB pB outB outP false h1 true s hphase z1 rfl hltA }; {
 have hb1' : h0 = false → lA ≤ pA := fun hh0 => (by { by_contra hlt; exact hb1 (by { simp [hh0]; omega }) });
 simp only [hb1, fEqT, ↓reduceIte]; by_cases hb2 : (!h1 && pB < lB) = true; {
 simp only [hb2, ↓reduceIte]; simp only [Bool.and_eq_true, Bool.not_eq_true', dEqTT] at hb2; rcases hb2 with ⟨rfl,
 hltB⟩; simpa using sM2In C hM st bA lA pA bB lB pB outB outP h0 false false s hphase z1 rfl hltB }; {
 have hb2' : h1 = false → lB ≤ pB := fun hh1 => (by { by_contra hlt; exact hb2 (by { simp [hh1]; omega }) });
 simp only [hb2, fEqT, ↓reduceIte]; by_cases hboth : (h0 && h1) = true; {
 simp only [hboth, ↓reduceIte]; simp only [Bool.and_eq_true] at hboth; rcases hboth with ⟨rfl, rfl⟩; obtain ⟨v0, hv0⟩ :=
 hs0 rfl; obtain ⟨v1, hv1⟩ := hs1 rfl; have hcmp : ((cmpC C) s.ram).2 ⟨0, by omega⟩ ⟨1, by omega⟩ = decide (v0 ≤
 v1) := (by { simp [comparisons, hv0, hv1] }); by_cases hle : ((cmpC C) s.ram).2 ⟨0, by omega⟩ ⟨1, by omega⟩ = true; {
 simp only [hle, ↓reduceIte]; rw [hcmp, dEqTT] at hle;
 simpa using sM2Out C hM st bA lA pA bB lB pB outB outP true true true s hphase z1 rfl fun b hb => by {
 have z22 : (v1 :: (dVLd C) s.disk (bB + pB) (lB - pB)).Pairwise (· ≤ ·) := (by { simpa [m2V, hv1] using hpwB });
 rcases mem_cons.mp (by { simpa [m2V, hv1] using hb }) with rfl | hb_tl <;> simp [hv0]; exacts [hle,
 le_trans hle ((pairwise_cons.mp z22).1 b hb_tl)] } }; {
 simp only [hle, fEqT, ↓reduceIte]; have z14 : v1 ≤ v0 := le_of_not_ge (by { simpa [hcmp, dEqTT] using hle });
 simpa using sM2Out C hM st bA lA pA bB lB pB outB outP true true false s hphase z1 rfl fun a ha => by {
 have z17 : (v0 :: (dVLd C) s.disk (bA + pA) (lA - pA)).Pairwise (· ≤ ·) := (by { simpa [m2V, hv0] using hpwA });
 rcases mem_cons.mp (by { simpa [m2V, hv0] using ha }) with rfl | ha_tl <;> simp [hv1]; exacts [z14,
 le_trans z14 ((pairwise_cons.mp z17).1 a ha_tl)] } } }; {
 simp only [hboth, fEqT, ↓reduceIte]; cases hh0 : h0; {
 simp only [fEqT, ↓reduceIte]; have hpAf := le_antisymm hpA (hb1' hh0); cases hh1 : h1; {
 simp only [fEqT, ↓reduceIte]; have hpBf := le_antisymm hpB (hb2' hh1); have houtP_eq : outP = lA + lB := (by {
 rw [hh0, hh1] at z11; simp only [fEqT, ↓reduceIte] at z11; omega }); have z0 : (rVald C) s.disk st.nF (st.oR ++ [(outB,
 outP)]) := fun r hr => (mem_append.mp hr).elim (fun h => rValMono C (dR C) (by omega) (fun _ _ => rfl) hout r h) (fun h
 => by { simp only [List.mem_singleton] at h; subst h; exact ⟨by omega, by omega, z6, hpwO⟩ }); have z15' : ((rCatd C)
 s.disk ((st.oR ++ [(outB, outP)]) ++ st.pd)).Perm (finR C) := (by {
 have hsw := rCatSwap3 (dR C) s.disk st.oR [(outB, outP)] st.pd; simp only [rCat, flatMap_singleton] at hsw; rw [hh0,
 hh1, show (m2Vd C) s bA lA pA false ⟨0, by omega⟩ = [] by simp [m2V, hpAf, dVL], show (m2Vd C) s bB lB pB false ⟨1,
 by omega⟩ = [] by simp [m2V, hpBf, dVL]] at z15; exact hsw.trans (by { simpa [rCat, lAA] using z15 }) }); refine ⟨⟨hNF,
 by { simpa using rValMono C (dR C) (by omega) (fun _ _ => rfl) z10 }, by simpa using z0, fun r hr => (mem_append.mp
 hr).elim (z8 r) (fun h => by { simp only [List.mem_singleton] at h; subst h; exact z20 }), Or.inr (by { simp; omega }),
 by { simp; omega }, rTotPerm (dR C) s.disk _ z15', by simpa using z15'⟩,
 by { simp only [mM2, hphase, m2PR, length_append, length_singleton]; omega },
 by { simp only [pM2, hphase, m2PR, cRearr, length_append, length_singleton]; omega }⟩ }; {
 rw [hh0, hh1] at hphase; simp only [↓reduceIte]; simpa [Nat.not_lt_of_ge hpAf.ge,
 cOut1] using sM2Out C hM st bA lA pA bB lB pB outB outP false true false s hphase z1 rfl fun a ha => by {
 simp [m2V, hpAf, dVL] at ha } } }; {
 have hh1f : h1 = false := (by cases h1 <;> simp_all); rw [hh0, hh1f] at hphase; rw [hh1f]; simp only [↓reduceIte];
 have hpBf := le_antisymm hpB (hb2' hh1f); simpa [Nat.not_lt_of_ge hpBf.ge,
 cOut1] using sM2Out C hM st bA lA pA bB lB pB outB outP true false true s hphase z1 rfl fun b hb => by {
 simp [m2V, hpBf, dVL] at hb } } } } } }
private theorem sM2Sorts (C : Config) (hM : 2 ≤ (cM C)) : ∃ p cost, SortsAtCost C (cmpC C) p cost ∧ ∀ π : (PermR C),
  cost π ≤ clog 2 (cN C) * (2 * (cN C)) + 8 * (cN C) := by
 let p := polM (sM2Init (cN C)) (sM2Step C hM); have z4 : ∀ π : (PermR C), ∃ fuel k t, execute (cmpC C) p fuel [] (file
 C π) = some (k, t) ∧ ((∀ j, t.ram j = none) ∧ ∀ i : (FR C), t.disk i.val = some i) ∧ k ≤ pM2 (cN C) (sM2Init (cN C)) :=
 fun π => exPolM (cmpC C) (sM2Init (cN C)) (sM2Step C hM) (IM2 C hM) (fun t => (∀ j, t.ram j = none) ∧ ∀ i : (FR C),
 t.disk i.val = some i) (mM2 (cN C)) (pM2 (cN C)) (invM2_init C hM π) (fun st s hinv hnone => by {
 have hs := sM2Spec C hM st s hinv; rwa [hnone] at hs }) (fun st s a st' hinv hsome => by {
 have hs := sM2Spec C hM st s hinv; rwa [hsome] at hs }); refine ⟨p, fun π => cCho (cSpe (z4 π)), fun π => ?_, fun π =>
 ?_⟩; { have hsp := cSpe (cSpe (cSpe (z4 π))); exact ⟨cCho (z4 π), cCho (cSpe (cSpe (z4 π))), hsp.1, hsp.2.1⟩ }; {
 have hsp := cSpe (cSpe (cSpe (z4 π))); have hN : 2 ≤ (cN C) := (lt_of_le_of_lt hM C.memory_lt).le;
 have z3 : pM2 (cN C) (sM2Init (cN C)) ≤ clog 2 (cN C) * (2 * (cN C)) + 8 * (cN C) := (by {
 simp only [pM2, sM2Init, m2PR, runsTotalLen_initSingletonRuns, length_nil, nZAdd]; have z0 : (iSR
 (cN C)).length = (cN C) := (by simp [iSR]); rw [z0]; have z2 := pBudLe 2 1 (cN C) (le_refl 2) (((cN C) + 1) /
 2) (by omega); simp only [Nat.div_one] at z2; have z1 : clog 2 (((cN C) + 1) /
 2) ≤ clog 2 (cN C) := Nat.clog_mono_right 2 (by omega); have hmul : clog 2 (((cN C) + 1) / 2) * (2 *
 (cN C)) ≤ clog 2 (cN C) * (2 * (cN C)) := nMMR (2 * (cN C)) z1; omega }); exact hsp.2.2.trans z3 }
/-! ### General `(M / B)`-Way External Merge Sort for `C.memory ≥ 3` -/
/-- Buffer size `b` per merge stream when `3 ≤ C.memory`: `M / 3` if `M < 3B`, else `B`. -/
def m3Blk (C : Config) : ℕ := if (cM C) < 3 * (cB C) then (cM C) / 3 else (cB C)
/-- Merge fan-in `k` when `3 ≤ C.memory`: `2` if `M < 3B`, else `M / B - 1`. -/
def m3Fan (C : Config) : ℕ := if (cM C) < 3 * (cB C) then 2 else (cM C) / (cB C) - 1
private theorem b3Pos (C : Config) (hM : 3 ≤ (cM C)) : 1 ≤ m3Blk C := by
 unfold m3Blk; split_ifs <;> [exact Nat.div_pos hM (by omega); exact (bPos C)]
private theorem b3LeB (C : Config) : m3Blk C ≤ (cB C) := by
 unfold m3Blk; split_ifs <;> [exact (Nat.div_le_iff_le_mul (by omega)).mpr (by omega); exact le_rfl]
private theorem k3Ge2 (C : Config) : 2 ≤ m3Fan C := by
 unfold m3Fan; split_ifs; { omega };
 { have h3 : 3 ≤ (cM C) / (cB C) := (le_div_iff_mul_le (bPos C)).mpr (by omega); omega }
private theorem k3b3LeM (C : Config) : (m3Fan C + 1) * m3Blk C ≤ (cM C) := by
 unfold m3Fan m3Blk; split_ifs; { simpa using Nat.mul_div_le (cM C) 3 }; {
 have h1 : 1 ≤ (cM C) / (cB C) := Nat.div_pos C.block_le (bPos C); rw [show (cM C) / (cB C) - 1 + 1 =
 (cM C) / (cB C) by omega]; exact div_mul_le_self (cM C) (cB C) }
private theorem bLe5b3 (C : Config) (hM : 3 ≤ (cM C)) : (cB C) ≤ 5 * m3Blk C := by
 unfold m3Blk; split_ifs; { exact C.block_le.trans (by omega : (cM C) ≤ 5 * ((cM C) / 3)) }; { have := (bPos C); omega }
local macro "B3 " c:ident : term => `(m3Blk $c)
local macro "K3 " c:ident : term => `(m3Fan $c)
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
private def sM3Init (C : Config) : M3St := ⟨.buildInit 0 (cM C) 0 0 false, [], [], (cN C)⟩
private def fEM3 (idx : ℕ) : List M3C → Option (ℕ × M3C)
| [] => none
| c :: cs => if c.rPos == c.rLen && c.dPos < c.len then some (idx, c) else fEM3 (idx + 1) cs
private def pMM3 (M b : ℕ) (cmp : Fin M → Fin M → Bool) (idx : ℕ) : List M3C → Option (ℕ × Fin M)
  | [] => none
  | c :: cs =>
      let rest := pMM3 M b cmp (idx + 1) cs
      if h : c.rPos < c.rLen ∧ c.slot * b + c.rPos < M then
        let s0 : Fin M := ⟨c.slot * b + c.rPos, h.2⟩
        match rest with | none => some (idx, s0) | some (j, s1) => if cmp s0 s1 then some (idx, s0) else some (j, s1)
      else rest
private def mkM3C (idx : ℕ) : List (ℕ × ℕ) → List M3C
| [] => []
| (b, l) :: rs => ⟨idx, b, l, 0, 0, 0⟩ :: mkM3C (idx + 1) rs
private def sM3Step (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (obs : ((FM C) → Bool) × ((FM C) → (FM C) →
 Bool)) : Option (Action C × M3St) := let b := (B3 C); let k := (K3 C); have hb_pos : 1 ≤ b := b3Pos C hM;
 have hb_le : b ≤ (cB C) := b3LeB C; have hk_ge : 2 ≤ k := k3Ge2 C;
 have hmem : (k + 1) * b ≤ (cM C) := k3b3LeM C; match st.phase with
 | .done => none
 | .clearRam => some (.rearrange (fun _ => none), { st with phase := .done })
 | .copy srcB pos bufLen => if pos < (cN C) then if bufLen == 0 then let cnt := min (cB C) ((cN C) - pos);
  have hcnt_le : cnt ≤ (cB C) := min_le_left _ _;
  have hram : 0 + cnt ≤ (cM C) := (by { have := hcnt_le.trans C.block_le; omega }); some (.input (mkW C (srcB + pos) cnt
   0 hcnt_le hram) false, { st with phase := .copy srcB pos cnt }) else if hbuf : bufLen ≤
   (cB C) then have hram : 0 + bufLen ≤ (cM C) := (by { have := hbuf.trans C.block_le; omega }); some (.output (mkW C
   pos bufLen 0 hbuf hram) true, { st with phase := .copy srcB (pos + bufLen) 0 }) else some (.rearrange (fun _ =>
   none), { st with phase := .clearRam }) else some (.rearrange (fun _ => none), { st with phase := .clearRam })
 | .buildInit pos len rd wr sorted => if !sorted then if hrd : rd < len ∧ len ≤ (cM C) then let cnt := min (cB C) (len -
  rd);
  have hcnt_le : cnt ≤ (cB C) := min_le_left _ _; some (.input (mkW C (pos + rd) cnt rd hcnt_le (by omega)) false,
   { st with phase := .buildInit pos len (rd + cnt) wr false }) else some (.rearrange (sPfx (cM C) obs.2 len),
   { st with phase := .buildInit pos len rd wr true }) else if hwr : wr < len ∧ len ≤
   (cM C) then let cnt := min (cB C) (len - wr);
  have hcnt_le : cnt ≤ (cB C) := min_le_left _ _; some (.output (mkW C (st.nF + wr) cnt wr hcnt_le (by omega)) true,
   { st with phase := .buildInit pos len rd (wr + cnt) true }) else let nextRuns := st.oR ++ [(st.nF, len)];
  let nextPos := pos + len;
  let nf' := st.nF + len; if nextPos < (cN C) then some (.rearrange (fun _ => none), ⟨.buildInit nextPos (min (cM C)
   ((cN C) - nextPos)) 0 0 false, [], nextRuns, nf'⟩) else some (.rearrange (fun _ => none), ⟨.dispatch, nextRuns, [],
   nf'⟩)
 | .dispatch => match st.pd with
  | _ :: _ :: _ =>
   let batch := st.pd.take k;
   let tot := rTot batch; some (.rearrange (fun _ => none), ⟨.merge (mkM3C 0 batch) st.nF 0 0 tot, st.pd.drop k, st.oR,
    st.nF + tot⟩)
  | last => match st.oR ++ last with
   | [] => some (.rearrange (fun _ => none), { st with phase := .clearRam })
   | [(b0, _)] => some (.rearrange (fun _ => none), ⟨.copy b0 0 0, [], [], st.nF⟩)
   | nextPass => some (.rearrange (fun _ => none), ⟨.dispatch, nextPass, [], st.nF⟩)
 | .merge cS outB outP oL bT => match fEM3 0 cS with
  | some (idx, c) => if hfit : c.slot < k ∧ c.dPos < c.len then let cnt := min b (c.len - c.dPos);
   have hcnt_leB : cnt ≤ (cB C) := (min_le_left _ _).trans hb_le; have hram : c.slot * b + cnt ≤ (cM C) := (by {
    have h1 : c.slot + 1 ≤ k := hfit.1; have h2 := nMMR b h1; rw [Nat.add_mul, Nat.one_mul] at h2;
    have h3 := min_le_left b (c.len - c.dPos); have h4 : (k + 1) * b = k * b + b := (by ring); omega });
   let c' : M3C := { c with dPos := c.dPos + cnt, rPos := 0, rLen := cnt }; some (.input (mkW C (c.base + c.dPos) cnt
    (c.slot * b) hcnt_leB hram) false,
    { st with phase := .merge (cS.set idx c') outB outP oL bT }) else some (.rearrange (fun _ => none),
    { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
  | none => if hfull : oL = b then have hram : k * b + b ≤ (cM C) := (by nlinarith); some (.output (mkW C (outB + outP)
   b (k * b) hb_le hram) true,
   { st with phase := .merge cS outB (outP + b) 0 bT }) else match pMM3 (cM C) b obs.2 0 cS with
    | some (idx, srcSlot) => if hfit : oL < b ∧ idx < cS.length then have hdst : k * b + oL < (cM C) := (by nlinarith);
     let dstSlot : (FM C) := ⟨k * b + oL, hdst⟩;
     let f : (FM C) → Option (FM C) := fun j => if j = dstSlot then some srcSlot else if j =
      srcSlot then none else some j; some (.rearrange f,
      { st with phase := .merge (cS.set idx { cS[idx] with rPos := cS[idx].rPos + 1 }) outB outP (oL + 1) bT }) else
       some (.rearrange (fun _ => none), { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
    | none => if hrem : 0 < oL ∧ oL ≤ b then have hram : k * b + oL ≤ (cM C) := (by nlinarith); some (.output (mkW C
     (outB + outP) oL (k * b) (hrem.2.trans hb_le) hram) true,
     { st with phase := .merge cS outB (outP + oL) 0 bT }) else some (.rearrange (fun _ => none),
     { st with phase := .dispatch, oR := st.oR ++ [(outB, outP)] })
private theorem pBudMono (k b N : ℕ) (hk : 2 ≤ k) : ∀ R₂ R₁ : ℕ, R₁ ≤ R₂ → pBud k b N R₁ ≤ pBud k b N R₂ := by
 intro R₂; induction R₂ using strong_induction_on with
 | _ R₂ ih => { intro R₁ h12; by_cases hR1 : R₁ ≤ 1; { rw [pBud]; simp [hR1] }; {
                have hR2 : ¬ R₂ ≤ 1 := (by omega); have z0 : ¬ k ≤ 1 := (by omega); conv_lhs => { rw [pBud] };
                simp [hR1, z0]; conv_rhs => { rw [pBud] }; simp [hR2, z0]; have hlt : (R₂ + k - 1) / k < R₂ := (by {
                have := nMMR R₂ hk; have := nMML k (by omega : 2 ≤ R₂); exact div_lt_of_lt_mul (by omega) });
                have := ih ((R₂ + k - 1) / k) hlt ((R₁ + k - 1) / k) (div_le_div_right (by omega)); omega } }
private def cV (C : Config) (dflt : (FR C)) (s : (StoresR C)) (b : ℕ) (c : M3C) : List (FR C) := rVL dflt s.ram (c.slot
  * b + c.rPos) (c.rLen - c.rPos) ++ dVL dflt s.disk (c.base + c.dPos) (c.len - c.dPos)
private def cCat (C : Config) (dflt : (FR C)) (s : (StoresR C)) (b : ℕ) (cs : List M3C) : List (FR C) := cs.flatMap (cV
  C dflt s b)
local macro "cVd " c:ident : term => `(cV ($c) (dR $c))
private theorem cVLen (C : Config) (dflt : (FR C)) (s : (StoresR C)) (b : ℕ) (c : M3C) : (cV C dflt s b c).length =
  (c.rLen - c.rPos) + (c.len - c.dPos) := by simp [cV]
private theorem cCatLen (C : Config) (z0 : (FR C)) (s : (StoresR C)) (b : ℕ) (cs : List M3C) : (cCat C z0 s b
  cs).length = (cs.map fun c => c.rLen - c.rPos + (c.len - c.dPos)).sum := by induction cs with
 | nil => { simp [cCat] }
 | cons c cs ih => { simp only [cCat, flatMap_cons, length_append, map_cons, sum_cons, cVLen]; have : (cs.flatMap (cV C
                     z0 s b)).length = (cs.map fun c => c.rLen - c.rPos + (c.len - c.dPos)).sum := ih; omega }
private theorem mkM3CSpec (C : Config) (z5 : (FR C)) (s : (StoresR C)) (b : ℕ) : ∀ (idx : ℕ) (rs : List (ℕ × ℕ)), (mkM3C
  idx rs).length = rs.length ∧ (mkM3C idx rs).map M3C.slot = List.range' idx rs.length ∧ (∀ c ∈ mkM3C idx rs, idx ≤
  c.slot ∧ c.slot < idx + rs.length ∧ c.dPos = 0 ∧ c.rPos = 0 ∧ c.rLen = 0) ∧ (∀ c ∈ mkM3C idx rs, ∃ r ∈ rs, c.base =
  r.1 ∧ c.len = r.2) ∧ cCat C z5 s b (mkM3C idx rs) = rCat z5 s.disk rs := by
 intro idx rs; induction rs generalizing idx with
 | nil => { simp [mkM3C, cCat, rCat] } | cons r rs ih => {
 rcases r with ⟨rb, rl⟩; obtain ⟨z1, z2, z4, z3, z0⟩ := ih (idx + 1); refine ⟨by simp [mkM3C, z1], by {
 simp [mkM3C, List.range'_succ, z2] }, fun c hc => ?_, fun c hc => ?_, ?_⟩; {
 rcases mem_cons.mp hc with rfl | hc; { simp };
 { obtain ⟨h1, h2, h3⟩ := z4 c hc; refine ⟨by omega, by { simp; omega }, h3⟩ } }; {
 rcases mem_cons.mp hc with rfl | hc; { exact ⟨(rb, rl), by simp, rfl, rfl⟩ };
 { obtain ⟨r', hr', hb, hl⟩ := z3 c hc; exact ⟨r', by simp [hr'], hb, hl⟩ } }; {
 simp only [cCat, mkM3C, flatMap_cons, rCat, cV, rVL, List.finRange_zero, List.map_nil, nil_append, nAdd0, nSub0];
 exact congrArg (dVL z5 s.disk rb rl ++ ·) z0 } }
private theorem fEM3Some : ∀ (cs : List M3C) (idx j : ℕ) (c : M3C), fEM3 idx cs = some (j, c) → idx ≤ j ∧ j - idx <
  cs.length ∧ cs[j - idx]? = some c ∧ c.rPos = c.rLen ∧ c.dPos < c.len
| [], _, _, _, h => by simp [fEM3] at h
| x :: xs, idx, j, c, h => by {
 simp only [fEM3] at h; split_ifs at h with hx; {
 simp only [oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h; simp only [Bool.and_eq_true, beq_iff_eq, dEqTT] at hx;
 exact ⟨le_rfl, by simp, by simp, hx.1, hx.2⟩ }; {
 obtain ⟨h1, h2, h3, h4, h5⟩ := fEM3Some xs (idx + 1) j c h; refine ⟨by omega, by { simp; omega }, ?_, h4, h5⟩;
 rw [show j - idx = (j - (idx + 1)) + 1 by omega, List.getElem?_cons_succ]; exact h3 } }
private theorem fEM3None : ∀ (cs : List M3C) (idx : ℕ), fEM3 idx cs = none → ∀ c ∈ cs, c.rPos ≠ c.rLen ∨ c.len ≤ c.dPos
| [], _, _, _, hc => by simp at hc
| x :: xs, idx, h, c, hc => by {
 simp only [fEM3] at h; split_ifs at h with hx; simp only [Bool.and_eq_true, beq_iff_eq, dEqTT, not_and, not_lt] at hx;
 rcases mem_cons.mp hc with rfl | hc; { exact by_cases (fun he : c.rPos = c.rLen => Or.inr (hx he)) Or.inl };
 { exact fEM3None xs (idx + 1) h c hc } }
private theorem pMM3None (M b : ℕ) (cmp : Fin M → Fin M → Bool) : ∀ (cs : List M3C) (idx : ℕ), pMM3 M b cmp idx cs =
  none → ∀ c ∈ cs, ¬ (c.rPos < c.rLen ∧ c.slot * b + c.rPos < M)
| [], _, _, _, hc => by simp at hc
| x :: xs, idx, h, c, hc => by {
 simp only [pMM3] at h; split_ifs at h with hx; {
 cases hrest : pMM3 M b cmp (idx + 1) xs with
 | none => { rw [hrest] at h; cases h } | some p => { rw [hrest] at h; dsimp only at h; split_ifs at h } };
 { rcases mem_cons.mp hc with rfl | hc <;> [exact hx; exact pMM3None M b cmp xs (idx + 1) h c hc] } }
private theorem pMM3Some {C : Config} (s : (StoresR C)) (b : ℕ) : ∀ (cs : List M3C) (idx j : ℕ) (src : (FM C)), (∀ c ∈
  cs, ∀ i, c.rPos ≤ i → i < c.rLen → ∃ hM : c.slot * b + i < (cM C), (s.ram ⟨c.slot * b + i,
  hM⟩).isSome) → pMM3 (cM C) b ((cmpC C) s.ram).2 idx cs = some (j, src) → ∃ c, idx ≤ j ∧ j - idx < cs.length ∧
  cs[j - idx]? = some c ∧ c.rPos < c.rLen ∧ c.slot * b + c.rPos = src.val ∧ (s.ram src).isSome ∧ ∀ c' ∈ cs, (h' :
  c'.rPos < c'.rLen) → ∀ hM' : c'.slot * b + c'.rPos < (cM C), (s.ram src).getD (dR C) ≤ (s.ram ⟨c'.slot * b + c'.rPos,
  hM'⟩).getD (dR C)
| [], _, _, _, _, h => by simp [pMM3] at h
| x :: xs, idx, j, src, hvalid, h => by {
 simp only [pMM3] at h; have hxs_v : ∀ c ∈ xs, ∀ i, c.rPos ≤ i → i < c.rLen → ∃ hM : c.slot * b + i < (cM C), (s.ram
 ⟨c.slot * b + i, hM⟩).isSome := fun c hc => hvalid c (by simp [hc]); split_ifs at h with hx; {
 obtain ⟨hMx, hsomex⟩ := hvalid x (by simp) x.rPos le_rfl hx.1; cases hrest : pMM3 (cM C) b ((cmpC C) s.ram).2 (idx +
 1) xs
  with | none => {
 rw [hrest] at h; simp only [oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h; refine ⟨x, le_rfl, by simp, by simp, hx.1,
 rfl, hsomex, fun c' hc' h' hM' => ?_⟩; rcases mem_cons.mp hc' with rfl | hc'; { simp };
 { exact absurd ⟨h', hM'⟩ (pMM3None _ _ _ xs (idx + 1) hrest c' hc') } } | some p => {
 rcases p with ⟨j1, s1⟩; rw [hrest] at h; dsimp only at h; obtain ⟨c1, hj1, hlt1, hget1, hpos1, hslot1, hsome1,
 hmin1⟩ := pMM3Some s b xs (idx + 1) j1 s1 hxs_v hrest; obtain ⟨vx, hvx⟩ := isEx hsomex; obtain ⟨v1, hv1⟩ :=
 isEx hsome1; have hcmp : ((cmpC C) s.ram).2 ⟨x.slot * b + x.rPos, hx.2⟩ s1 = decide (vx ≤ v1) := (by {
 simp [comparisons, hvx, hv1] }); split_ifs at h with hle; {
 simp only [oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h; rw [hcmp, dEqTT] at hle; refine ⟨x, le_rfl, by simp, by simp,
 hx.1, rfl, hsomex, fun c' hc' h' hM' => ?_⟩; rcases mem_cons.mp hc' with rfl | hc'; { simp };
 { have h1 := hmin1 c' hc' h' hM'; rw [hvx, getD_some]; rw [hv1, getD_some] at h1; exact hle.trans h1 } }; {
 simp only [oSIeq, pMIeq] at h; obtain ⟨rfl, rfl⟩ := h; have hlt : v1 ≤ vx := le_of_not_ge (by {
 simpa [hcmp, dEqTT] using hle }); refine ⟨c1, by omega, by { simp; omega }, ?_, hpos1, hslot1, hsome1, fun c' hc' h'
 hM' => ?_⟩; { rw [show j1 - idx = (j1 - (idx + 1)) + 1 by omega, List.getElem?_cons_succ]; exact hget1 }; {
 rcases mem_cons.mp hc' with rfl | hc'; { rw [hv1, getD_some, hvx, getD_some]; exact hlt };
 { exact hmin1 c' hc' h' hM' } } } } }; {
 obtain ⟨c1, hj1, hlt1, hget1, hpos1, hslot1, hsome1, hmin1⟩ := pMM3Some s b xs (idx + 1) j src hxs_v h; refine ⟨c1,
 by omega, by { simp; omega }, ?_, hpos1, hslot1, hsome1, fun c' hc' h' hM' => ?_⟩;
 { rw [show j - idx = (j - (idx + 1)) + 1 by omega, List.getElem?_cons_succ]; exact hget1 };
 { rcases mem_cons.mp hc' with rfl | hc'; { exact absurd ⟨h', hM'⟩ hx }; { exact hmin1 c' hc' h' hM' } } } }
private def CursorOK (C : Config) (b : ℕ) (s : (StoresR C)) (c : M3C) : Prop := (∀ i, c.rPos ≤ i → i < c.rLen → ∃ hfit :
  c.slot * b + i < (cM C), (s.ram ⟨c.slot * b + i, hfit⟩).isSome) ∧ (∀ i < c.len, (s.disk (c.base + i)).isSome) ∧
  ((cVd C) s b c).Pairwise (· ≤ ·)
private def IM3 (C : Config) (_hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) : Prop := let b := (B3 C);
 let k := (K3 C); (cN C) ≤ st.nF ∧ match st.phase with
 | .done => (∀ j, s.ram j = none) ∧ (∀ i < (cN C), (s.disk i).isSome) ∧ ((dVLd C) s.disk 0 (cN C)).Pairwise (· ≤ ·) ∧
  ((dVLd C) s.disk 0 (cN C)).Perm (finR C)
 | .clearRam => (∀ i < (cN C), (s.disk i).isSome) ∧ ((dVLd C) s.disk 0 (cN C)).Pairwise (· ≤ ·) ∧ ((dVLd C) s.disk 0
  (cN C)).Perm (finR C)
 | .copy srcB pos bufLen => (cN C) ≤ srcB ∧ srcB + (cN C) ≤ st.nF ∧ pos ≤ (cN C) ∧ bufLen ≤ (cB C) ∧ pos + bufLen ≤
  (cN C) ∧ (∀ j < bufLen, ∃ hfit : j < (cM C), s.ram ⟨j, hfit⟩ = s.disk (srcB + pos + j)) ∧ (∀ i < (cN C), (s.disk (srcB
  + i)).isSome) ∧ ((dVLd C) s.disk srcB (cN C)).Pairwise (· ≤ ·) ∧ ((dVLd C) s.disk srcB (cN C)).Perm (finR C) ∧ (∀ i <
  pos, s.disk i = s.disk (srcB + i))
 | .buildInit pos len rd wr sorted => pos < (cN C) ∧ pos + len ≤ (cN C) ∧ 0 < len ∧ len ≤ (cM C) ∧ rd ≤ len ∧ wr ≤ len ∧
  (pos + len < (cN C) → len = (cM C)) ∧ (sorted = true → rd = len) ∧ (sorted = false → wr = 0) ∧ st.pd = [] ∧
  rTot st.oR = pos ∧ (rVald C) s.disk st.nF st.oR ∧ (∀ r ∈ st.oR, (cN C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀ i < (cN C), (s.disk
  i).isSome) ∧ ((dVLd C) s.disk 0 (cN C)).Perm (finR C) ∧ ((rCatd C) s.disk st.oR).Perm ((dVLd C) s.disk 0 pos) ∧
  (sorted = false → (∀ i < rd, ∃ hfit : i < (cM C), (s.ram ⟨i, hfit⟩).isSome) ∧ (rVLd C) s.ram 0 rd = (dVLd C) s.disk
  pos rd) ∧ (sorted = true → (∀ i, wr ≤ i → i < len → ∃ hfit : i < (cM C), (s.ram ⟨i, hfit⟩).isSome) ∧ (∀ i < wr,
  (s.disk (st.nF + i)).isSome) ∧ ((dVLd C) s.disk st.nF wr ++ (rVLd C) s.ram wr (len - wr)).Pairwise (· ≤ ·) ∧ ((dVLd C)
  s.disk st.nF wr ++ (rVLd C) s.ram wr (len - wr)).Perm ((dVLd C) s.disk pos len))
 | .dispatch => (rVald C) s.disk st.nF st.pd ∧ (rVald C) s.disk st.nF st.oR ∧ (∀ r ∈ st.oR, (cN C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀
  r ∈ st.pd, (cN C) ≤ r.1 ∧ 1 ≤ r.2) ∧ 1 ≤ (st.pd ++ st.oR).length ∧ rTot (st.oR ++ st.pd) = (cN C) ∧ ((rCatd C) s.disk
  (st.oR ++ st.pd)).Perm (finR C)
 | .merge cS outB outP oL bT => 0 < bT ∧ (cN C) ≤ outB ∧ outB + bT ≤ st.nF ∧ cS.length ≤ k ∧ oL ≤ b ∧ outP + oL +
  (cS.map fun c => c.rLen - c.rPos + (c.len - c.dPos)).sum = bT ∧ (cS.map M3C.slot).Nodup ∧ (∀ c ∈ cS, c.slot < k ∧
  c.base + c.len ≤ outB ∧ c.dPos ≤ c.len ∧ c.rPos ≤ c.rLen ∧ c.rLen ≤ b) ∧ (rVald C) s.disk outB st.pd ∧
  (rVald C) s.disk outB st.oR ∧ (∀ r ∈ st.pd, (cN C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀ r ∈ st.oR, (cN C) ≤ r.1 ∧ 1 ≤ r.2) ∧ (∀ c ∈
  cS, CursorOK C b s c) ∧ (∀ i, i < oL → ∃ hfit : k * b + i < (cM C), (s.ram ⟨k * b + i, hfit⟩).isSome) ∧ (∀ i < outP,
  (s.disk (outB + i)).isSome) ∧ ((dVLd C) s.disk outB outP ++ (rVLd C) s.ram (k * b) oL).Pairwise (· ≤ ·) ∧ (∀ x ∈
  (dVLd C) s.disk outB outP ++ (rVLd C) s.ram (k * b) oL, ∀ c ∈ cS, ∀ y ∈ (cVd C) s b c, x ≤ y) ∧ (((dVLd C) s.disk outB
  outP ++ (rVLd C) s.ram (k * b) oL ++ cCat C (dR C) s b cS ++ (rCatd C) s.disk (st.oR ++ st.pd)).Perm (finR C))
private def pM3 (C : Config) (st : M3St) : ℕ := let b := (B3 C);
 let k := (K3 C); let copyCost := 2 * cDiv (cN C) (cB C); match st.phase with
 | .done | .clearRam => 0
 | .copy _ pos bufLen => if bufLen == 0 then 2 * cDiv ((cN C) - pos) (cB C) else 2 * cDiv ((cN C) - pos -
  bufLen) (cB C) + 1
 | .buildInit pos len rd wr sorted =>
  let cur := (if sorted then 0 else cDiv (len - rd) (cB C)) + cDiv (len - wr) (cB C); let rem := (cN C) - (pos + len);
  let remRuns := cDiv rem (cM C);
  let totRuns := st.oR.length + 1 + remRuns; cur + 2 * cDiv rem (cB C) + 2 * remRuns + 2 * ((cN C) / b) + 2 * (totRuns +
   1) + pBud k b (cN C) totRuns + copyCost
 | .dispatch => 2 * (rTot st.pd / b) + 2 * st.pd.length + pBud k b (cN C) (st.oR.length + cDiv st.pd.length k) +
  copyCost
 | .merge cS _ outP _ bT => (cS.map fun c => cDiv (c.len - c.dPos) b).sum + cDiv (bT - outP) b + 2 * (rTot st.pd / b) +
  2 * st.pd.length + pBud k b (cN C) (st.oR.length + 1 + cDiv st.pd.length k) + copyCost
private def mM3 (C : Config) (st : M3St) : ℕ := let N := (cN C); let k := (K3 C)
  let passRuns := match st.phase with
    | .buildInit pos len _ _ _ => st.oR.length + 1 + cDiv (N - (pos + len)) (cM C)
    | .dispatch => st.oR.length + cDiv st.pd.length k
    | .merge .. => st.oR.length + 1 + cDiv st.pd.length k
    | _ => 0
  match st.phase with
  | .done => 0
  | .clearRam => 1
  | .copy _ pos bufLen => 2 + 2 * (N - pos) + (if bufLen == 0 then 1 else 0)
  | .buildInit pos len rd wr sorted =>
      3 + 2 * N + (10 * N + 20) * (N + 1) + 7 * (N - (pos + len)) +
          2 * ((if sorted then len + 1 else 2 * len + 2 - rd) - wr)
  | .dispatch =>
      3 + 2 * N + (10 * N + 20) * passRuns + 5 * rTot st.pd + 4 * st.pd.length + 2 * st.oR.length
  | .merge cS _ outP oL bT =>
      let remCur := (cS.map fun c => 2 * (c.len - c.dPos) + (c.rLen - c.rPos)).sum
      3 + 2 * N + (10 * N + 20) * passRuns + 5 * rTot st.pd + 4 * st.pd.length +
          2 * st.oR.length +
        3 + remCur + (bT - outP) + (bT - outP - oL)
private theorem invM3_init (C : Config) (hM : 3 ≤ (cM C)) (π : (PermR C)) : IM3 C hM (sM3Init C) (file C π) := by
 dsimp only [IM3, sM3Init]; have hN := C.memory_lt; refine ⟨le_rfl, by omega, by omega, by omega, le_rfl, nZl _, nZl _,
 fun _ => rfl, fun h => bNC h, fun _ => rfl, rfl, by simp [rTot], fun _ h => by simp at h, fun _ h => by simp at h,
 fun i hi => by simp [file, hi], ?_, by simp [rCat, dVL], fun _ => ⟨fun _ hi => absurd hi (not_lt_zero _),
 by simp [rVL, dVL]⟩, fun h => bNC h⟩; simpa [dR] using dVLFileP C π
private theorem slotAddLt {s k b i : ℕ} (hs : s < k) (hi : i < b) : s * b + i < k * b := by
 have : (s + 1) * b ≤ k * b := nMMR b (by omega : s + 1 ≤ k); have : (s + 1) * b = s * b + b := (by ring); omega
private theorem slotDisj {s₁ s₂ b i : ℕ} (hne : s₁ ≠ s₂) (hi : i < b) : s₁ * b + i < s₂ * b ∨ s₂ * b + b ≤ s₁ * b +
  i := by
 rcases Nat.lt_or_gt_of_ne hne with hlt | hgt; { exact Or.inl (slotAddLt hlt hi) }; {
 right; have : (s₂ + 1) * b ≤ s₁ * b := nMMR b (by omega : s₂ + 1 ≤ s₁); have : (s₂ + 1) * b = s₂ * b + b := (by ring);
 omega }
private theorem cVCgr (C : Config) (z2 : (FR C)) (s₁ s₂ : (StoresR C)) (b : ℕ) (c : M3C) (z1 : ∀ j : (FM C), c.slot * b
  + c.rPos ≤ j.val → j.val < c.slot * b + c.rLen → s₂.ram j = s₁.ram j) (z0 : ∀ i < c.len - c.dPos, s₂.disk (c.base +
  c.dPos + i) = s₁.disk (c.base + c.dPos + i)) : cV C z2 s₂ b c = cV C z2 s₁ b c := by
 simp only [cV]; rw [rVLEq z2 fun j hj1 hj2 => z1 j hj1 (by omega), dVLEq z2 z0]
private theorem cOKCgr (C : Config) (b : ℕ) (s₁ s₂ : (StoresR C)) (c : M3C) (hc : CursorOK C b s₁ c) (z2 : ∀ j : (FM C),
  c.slot * b + c.rPos ≤ j.val → j.val < c.slot * b + c.rLen → s₂.ram j = s₁.ram j) (z0 : ∀ i < c.len, s₂.disk (c.base +
  i) = s₁.disk (c.base + i)) : (cVd C) s₂ b c = (cVd C) s₁ b c ∧ CursorOK C b s₂ c := by
 have hcv := cVCgr C (dR C) s₁ s₂ b c z2 fun i hi => (by {
 have h1 := z0 (c.dPos + i) (by omega); simpa [nAA] using h1 }); refine ⟨hcv, fun i hi1 hi2 => ?_, fun i hi => by {
 rw [z0 i hi]; exact hc.2.1 i hi }, by { rw [hcv]; exact hc.2.2 }⟩; obtain ⟨z1, hs⟩ := hc.1 i hi1 hi2; exact ⟨z1, by {
 rw [z2 ⟨c.slot * b + i, z1⟩ (by { simp; omega }) (by { simp; omega })]; exact hs }⟩
private theorem cCatCgr (C : Config) (dflt : (FR C)) (s₁ s₂ : (StoresR C)) (b : ℕ) :
    ∀ cs : List M3C, (∀ c0 ∈ cs, cV C dflt s₂ b c0 = cV C dflt s₁ b c0) →
    cCat C dflt s₂ b cs = cCat C dflt s₁ b cs
  | [], _ => rfl
  | y :: ys, h =>
      by simp only [cCat, flatMap_cons,
      h y (by simp)]; congr 1; exact cCatCgr C dflt s₁ s₂ b ys fun c hc => h c (by simp [hc])
private theorem memSetC : ∀ (cs : List M3C) (idx : ℕ) (c c' x : M3C), (cs.map M3C.slot).Nodup → cs[idx]? =
  some c → x ∈ cs.set idx c' → x = c' ∨ (x ∈ cs ∧ x.slot ≠ c.slot)
| [], _, _, _, _, _, h, _ => by simp at h
| _ :: ys, 0, _, _, _, hnd, hget, hx => by {
 simp only [map_cons, nodup_cons, mem_map] at hnd; simp only [List.getElem?_cons_zero, oSIeq] at hget; subst hget;
 rcases by simpa using hx with rfl | hx; { exact Or.inl rfl };
 { exact Or.inr ⟨mem_cons_of_mem _ hx, fun he => hnd.1 ⟨_, hx, he⟩⟩ } }
| _ :: ys, idx + 1, c, c', x, hnd, hget, hx => by {
 simp only [map_cons, nodup_cons, mem_map] at hnd; rcases by simpa using hx with rfl | hx;
 { exact Or.inr ⟨mem_cons_self, fun he => hnd.1 ⟨c, memGetSome ys idx c hget, he.symm⟩⟩ }; {
 rcases memSetC ys idx c c' x hnd.2 hget hx with rfl | ⟨hm, hn⟩; { exact Or.inl rfl };
 { exact Or.inr ⟨mem_cons_of_mem _ hm, hn⟩ } } }
private theorem mapSlotSet : ∀ (cs : List M3C) (idx : ℕ) (c c' : M3C), cs[idx]? = some c → c'.slot = c.slot → (cs.set
  idx c').map M3C.slot = cs.map M3C.slot
| [], _, _, _, h, _ => by simp at h
| _ :: _, 0, _, _, h, hs => by { simp only [List.getElem?_cons_zero, oSIeq] at h; subst h; simp [hs] }
| y :: ys, idx + 1, c, c', h, hs => by {
 simp only [List.set_cons_succ, map_cons]; exact congrArg (y.slot :: ·) (mapSlotSet ys idx c c' (by simpa using h) hs) }
private theorem sumSetAdd {α : Type*} (f : α → ℕ) : ∀ (xs : List α) (idx : ℕ) (a b : α) (d : ℕ), xs[idx]? =
  some a → f b + d = f a → ((xs.set idx b).map f).sum + d = (xs.map f).sum
| [], _, _, _, _, h, _ => by simp at h
| _ :: _, 0, _, _, _, h, hd => by { simp only [List.getElem?_cons_zero, oSIeq] at h; subst h; simp; omega }
| _ :: ys, idx + 1, a, b, d, h, hd => by {
 have ih := sumSetAdd f ys idx a b d (by simpa using h) hd; simp at ih ⊢; omega }
private theorem cCatSetEq (C : Config) (dflt : (FR C)) (s₁ s₂ : (StoresR C)) (b : ℕ) : ∀ (cs : List M3C) (idx : ℕ) (c c'
  : M3C), (cs.map M3C.slot).Nodup → cs[idx]? = some c → c'.slot = c.slot → cV C dflt s₂ b c' = cV C dflt s₁ b c → (∀ c0
  ∈ cs, c0.slot ≠ c.slot → cV C dflt s₂ b c0 = cV C dflt s₁ b c0) → cCat C dflt s₂ b (cs.set idx c') =
  cCat C dflt s₁ b cs
| [], _, _, _, _, h, _, _, _ => by simp at h
| _ :: ys, 0, _, _, hnd, hget, _, hnew, hoth => by {
 simp only [List.getElem?_cons_zero, oSIeq] at hget; subst hget; simp only [map_cons, nodup_cons, mem_map] at hnd;
 simp only [List.set_cons_zero, cCat, flatMap_cons, hnew]; congr 1; exact cCatCgr C dflt s₁ s₂ b ys fun c0 hc0 =>
 hoth c0 (mem_cons_of_mem _ hc0) fun he => hnd.1 ⟨c0, hc0, he⟩ }
| y :: ys, idx + 1, c, c', hnd, hget, hs, hnew, hoth => by {
 simp only [map_cons, nodup_cons, mem_map] at hnd; have hy := hoth y mem_cons_self fun he => hnd.1 ⟨c, memGetSome ys
 idx c hget, he.symm⟩; simp only [List.set_cons_succ, cCat, flatMap_cons, hy]; congr 1;
 exact cCatSetEq C dflt s₁ s₂ b ys idx c c' hnd.2 hget hs hnew fun c0 hc0 => hoth c0 (mem_cons_of_mem _ hc0) }
private theorem cCatSetPerm (C : Config) (dflt : (FR C)) (s₁ s₂ : (StoresR C)) (b : ℕ) (x : (FR C)) : ∀ (cs : List
  M3C) (idx : ℕ) (c c' : M3C), (cs.map M3C.slot).Nodup → cs[idx]? = some c → c'.slot = c.slot → cV C dflt s₁ b c = x ::
  cV C dflt s₂ b c' → (∀ c0 ∈ cs, c0.slot ≠ c.slot → cV C dflt s₂ b c0 = cV C dflt s₁ b c0) → (cCat C dflt s₁ b
  cs).Perm (x :: cCat C dflt s₂ b (cs.set idx c'))
| [], _, _, _, _, h, _, _, _ => by simp at h
| x0 :: ys, 0, c, c', hnd, hget, _, hhead, hoth => by {
 have hxc : x0 = c := oInj (by simpa using hget); subst x0; simp only [map_cons, nodup_cons, mem_map] at hnd;
 have hys := cCatCgr C dflt s₁ s₂ b ys fun c0 hc0 => hoth c0 (mem_cons_of_mem _ hc0) fun he => hnd.1 ⟨c0, hc0, he⟩;
 have hys' : List.flatMap (cV C dflt s₂ b) ys = List.flatMap (cV C dflt s₁ b) ys := hys; rw [List.set_cons_zero];
 simp only [cCat, flatMap_cons]; rw [hhead, List.cons_append, hys'] }
| y :: ys, idx + 1, c, c', hnd, hget, hs, hhead, hoth => by {
 simp only [map_cons, nodup_cons, mem_map] at hnd; have hy := hoth y mem_cons_self fun he => hnd.1 ⟨c, memGetSome ys
 idx c hget, he.symm⟩; have ih := cCatSetPerm C dflt s₁ s₂ b x ys idx c c' hnd.2 hget hs hhead (fun c0 hc0 => hoth c0
 (mem_cons_of_mem _ hc0)); simp only [List.set_cons_succ, cCat, flatMap_cons] at ih ⊢; rw [hy]; exact (ih.append_left
 _).trans List.perm_middle }
private theorem cDivLt {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) : cDiv n k < n := by
 unfold cDiv; have := nMMR n hk; have := nMML k hn; exact div_lt_of_lt_mul (by omega)
private theorem mkM3CCdSum (b : ℕ) : ∀ (idx : ℕ) (rs : List (ℕ × ℕ)), ((mkM3C idx rs).map fun c => cDiv (c.len - c.dPos)
  b).sum = (rs.map fun r => cDiv r.2 b).sum
| _, [] => rfl
| idx, r :: rs => by { simp [mkM3C, mkM3CCdSum b (idx + 1) rs] }
private theorem mkM3CRemSum : ∀ (idx : ℕ) (rs : List (ℕ × ℕ)), ((mkM3C idx rs).map fun c => 2 * (c.len - c.dPos) +
  (c.rLen - c.rPos)).sum = 2 * rTot rs
| _, [] => rfl
| idx, r :: rs => by {
 have ih := mkM3CRemSum (idx + 1) rs; simp only [mkM3C, map_cons, sum_cons, nSub0, ih, rTot]; omega }
private theorem cCatNil (C : Config) (dflt : (FR C)) (s : (StoresR C)) (b : ℕ) : ∀ cs : List M3C, (∀ c ∈ cs, c.rPos =
  c.rLen ∧ c.dPos = c.len) → cCat C dflt s b cs = []
| [], _ => rfl
| c :: cs, h => by {
 obtain ⟨hr, hd⟩ := h c mem_cons_self; rw [show cCat C dflt s b (c :: cs) = cV C dflt s b c ++
 cCat C dflt s b cs by { simp [cCat] }]; rw [cCatNil C dflt s b cs fun x hx => h x (mem_cons_of_mem _ hx)]; simp [cV,
 rVL, dVL, hr, hd] }
private theorem sumRem0 : ∀ (cs : List M3C), (∀ c ∈ cs, c.rPos = c.rLen ∧ c.dPos = c.len) → (cs.map fun c => c.rLen -
  c.rPos + (c.len - c.dPos)).sum = 0
| [], _ => rfl
| c :: cs, h => by {
 obtain ⟨hr, hd⟩ := h c mem_cons_self; simp [hr, hd, sumRem0 cs fun x hx => h x (mem_cons_of_mem _ hx)] }
private theorem sumCd0 {b : ℕ} (hb : 1 ≤ b) : ∀ (cs : List M3C), (∀ c ∈ cs, c.dPos = c.len) → (cs.map fun c => cDiv
  (c.len - c.dPos) b).sum = 0
| [], _ => rfl
| c :: cs, h => by { simp [h c mem_cons_self, cDiv0 hb, sumCd0 hb cs fun x hx => h x (mem_cons_of_mem _ hx)] }
private def M3OK (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) : Prop := match sM3Step C hM st ((cmpC C)
 s.ram) with
 | none => (∀ j, s.ram j = none) ∧ ∀ i : (FR C), s.disk i.val = some i
 | some (a, st') => IM3 C hM st' (a.perform s) ∧ mM3 C st' < mM3 C st ∧ pM3 C st' + a.cost ≤ pM3 C st
private theorem sM3Copy (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) (hinv : IM3 C hM st s) (hph :
  st.phase = .done ∨ st.phase = .clearRam ∨ ∃ srcB pos bufLen, st.phase = .copy srcB pos bufLen) : M3OK C hM st s := by
 rcases hinv with ⟨hNF, hInv⟩; unfold M3OK; rcases hph with hdone | hclr | ⟨srcB, pos, bufLen, hcp⟩; {
 rw [hdone] at hInv; rcases hInv with ⟨hram, z11, hpw, z9⟩; simp only [sM3Step, hdone]; refine ⟨hram, fun i => ?_⟩;
 obtain ⟨v, hv⟩ := isEx (z11 i.val i.isLt); simpa [dVL, i.isLt, hv] using congrArg (fun L => L[i.val]?) (eqFinRPw hpw
 z9) }; {
 rw [hclr] at hInv; rcases hInv with ⟨z11, hpw, z9⟩; simp only [sM3Step, hclr]; exact ⟨⟨hNF, fun j
 => by simp [Action.perform], z11, hpw, z9⟩, by simp [mM3, hclr], by simp [pM3, hclr]⟩ }; {
 rw [hcp] at hInv; rcases hInv with ⟨z10, z6, z8, z7, hposBuf, z5, z11, hpw, z9, z4⟩; simp only [sM3Step, hcp];
 by_cases hpos : pos < (cN C) <;> simp only [hpos, ↓reduceIte]; {
 by_cases hb0 : bufLen = 0; {
 simp only [hb0, beq_self_eq_true, ↓reduceIte]; let cnt := min (cB C) ((cN C) - pos);
 have hcnt_pos : 0 < cnt := Nat.lt_min.mpr ⟨(bPos C), by omega⟩; have z3 : cnt ≤ (cB C) := min_le_left _ _;
 have hram : 0 + cnt ≤ (cM C) := (by { have := z3.trans C.block_le; omega }); have hact := piMkWf (C := C) (srcB +
 pos) cnt 0 z3 hram s; have hne0 : (cnt == 0) = false := beq_false_of_ne (by omega); have hc := cDivSubMin (a := (cN C)
 - pos) (b := (cB C)) (by omega) (bPos C); refine ⟨⟨hNF, z10, z6, z8, z3, by omega, fun j hj => ⟨by {
 dsimp only [cnt] at hj hram; omega }, by { rw [hact.1]; simpa [nZAdd, nAA] using hact.2.1 ⟨j, hj⟩ }⟩,
 fun i hi => by { rw [hact.1]; exact z11 i hi }, by { rw [hact.1]; exact hpw }, by { rw [hact.1]; exact z9 },
 fun i hi => by { rw [hact.1]; exact z4 i hi }⟩, ?_, ?_⟩; {
 simp only [mM3, hcp, hb0, beq_self_eq_true, ↓reduceIte]; rw [show (min (cB C) ((cN C) - pos) == 0) = false from hne0];
 simp only [fEqT, ↓reduceIte]; omega }; {
 simp only [pM3, hcp, hb0, beq_self_eq_true, ↓reduceIte, Action.cost]; rw [show (min (cB C) ((cN C) - pos) == 0) =
 false from hne0]; simp only [fEqT, ↓reduceIte]; dsimp [cnt] at *; omega } }; {
 have hbf : (bufLen == 0) = false := beq_false_of_ne hb0; simp only [hbf, fEqT, ↓reduceIte, z7, ↓reduceDIte];
 have hram : 0 + bufLen ≤ (cM C) := (by { have := z7.trans C.block_le; omega }); have hact := poMkWt (C :=
 C) pos bufLen 0 z7 hram s; have z0 : ∀ i < (cN C), ((aO (mkW C pos bufLen 0 z7 hram) true).perform s).disk (srcB + i) =
 s.disk (srcB + i) := fun i hi => hact.2.1 (srcB + i) (Or.inr (by omega)); refine ⟨⟨hNF, z10, z6, by omega, nZl _,
 by omega, fun _ h => absurd h (not_lt_zero _), fun i hi => by { rw [z0 i hi]; exact z11 i hi },
 by { rw [dVLEq (dR C) z0]; exact hpw }, by { rw [dVLEq (dR C) z0]; exact z9 }, fun i hi => ?_⟩,
 by { simp [mM3, hcp, hbf]; omega },
 by { simp [pM3, hcp, hbf, Action.cost, show (cN C) - (pos + bufLen) = (cN C) - pos - bufLen by omega] }⟩;
 rw [z0 i (by omega)]; by_cases hip : i < pos; { rw [hact.2.1 i (Or.inl hip)]; exact z4 i hip }; {
 have hd := hact.1 ⟨i - pos, by omega⟩; obtain ⟨_, hreq⟩ := z5 (i - pos) (by omega); simpa [nZAdd, show pos + (i -
 pos) = i by omega, show srcB + pos + (i - pos) = srcB + i by omega, hreq] using hd } } }; {
 have z2 : pos = (cN C) := (by omega); subst z2;
 have z1 : (dVLd C) s.disk 0 (cN C) = (dVLd C) s.disk srcB (cN C) := map_congr_left fun i _ => by {
 simpa using congrArg (fun o => o.getD (dR C)) (z4 i.val i.isLt) }; refine ⟨⟨hNF, fun i hi => by {
 simp only [prDisk]; rw [z4 i hi]; exact z11 i hi }, by { simp only [prDisk, z1]; exact hpw },
 by { simp only [prDisk, z1]; exact z9 }⟩, by { cases hb : bufLen == 0 <;> simp [mM3, hcp, hb] },
 by simp [pM3, hcp, cRearr]⟩ } }
private theorem sM3Build (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) (hinv : IM3 C hM st s) (pos len rd
  wr : ℕ) (z23 : Bool) (hph : st.phase = .buildInit pos len rd wr z23) : M3OK C hM st s := by
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨z30, hplN, z5, z26, hrd, hwr, z21, z18, z12, z28, htot, z22, z27, z0, z1, z4, z2, z11⟩;
 unfold M3OK sM3Step; dsimp only; cases z23 with
 | false => {
 obtain ⟨z6, z24⟩ := z2 rfl; have hwr0 := z12 rfl; subst hwr0; simp only [Bool.not_false, ↓reduceIte];
 by_cases hrd_lt : rd < len; {
 rw [dEqT (eq_true ⟨hrd_lt, z26⟩)]; dsimp only; let cnt := min (cB C) (len - rd);
 have z15 : cnt ≤ (cB C) := min_le_left _ _; have hram : rd + cnt ≤ (cM C) := (by omega); have hact := piMkWf (C :=
 C) (pos + rd) cnt rd z15 hram s; have z3 : ∀ i < rd + cnt, ∃ hfit : i < (cM C), (((aI (mkW C (pos + rd) cnt rd z15
 hram) false).perform s).ram ⟨i, hfit⟩).isSome := (by {
 intro i hi; refine ⟨by omega, ?_⟩; by_cases hird : i < rd;
 { rw [hact.2.2 ⟨i, by omega⟩ (Or.inl hird)]; exact (z6 i hird).2 }; {
 rw [show (⟨i, by omega⟩ : (FM C)) = ⟨rd + (i - rd), by omega⟩ from Fin.ext (by { dsimp; omega }), hact.2.1 ⟨i - rd,
 by omega⟩]; exact z0 (pos + rd + (i - rd)) (by omega) } }); have z8 : (rVLd C) ((aI (mkW C (pos + rd) cnt rd z15 hram)
 false).perform s).ram 0 (rd + cnt) = (dVLd C) s.disk pos (rd + cnt) := (by {
 simpa [nZAdd, z24, ← dVLAdd] using rVLIn (dR C) s (pos + rd) rd cnt 0 z15 (by omega) }); have hc := cDivSubMin (a :=
 len - rd) (b := (cB C)) (by omega) (bPos C); refine ⟨⟨hNF, z30, hplN, z5, z26, by omega, nZl _, z21, fun hc => bNC hc,
 fun _ => rfl, z28, htot, by rwa [hact.1], z27, fun i hi => by { rw [hact.1]; exact z0 i hi },
 by { rw [hact.1]; exact z1 }, by { rw [hact.1]; exact z4 }, fun _ => ⟨z3, by { rw [hact.1]; exact z8 }⟩, fun hc =>
 bNC hc⟩, by { have := (bPos C); simp [mM3]; omega }, ?_⟩; simp only [pM3, fEqT, ↓reduceIte, Action.cost];
 rw [← show len - (rd + min (cB C) (len - rd)) = (len - rd) - min (cB C) (len - rd) by omega] at hc;
 omega }; {
 have z20 : rd = len := (by omega); subst rd; rw [dEqF (eq_false fun hc => hrd_lt hc.1)]; dsimp only;
 have hsp := prSPfx (s := s) len z26 fun i hi => (z6 i hi).2; refine ⟨⟨hNF, z30, hplN, z5, z26, le_rfl, nZl _, z21, fun
 _ => rfl, fun hc => bNC hc, z28, htot, z22, z27, z0, z1, z4, fun hc => bNC hc, fun _ => ⟨fun i _ hi => ⟨_, hsp.1 i hi⟩,
 fun i hi => absurd hi (not_lt_zero _), by { dsimp only; rw [prDisk]; simpa [dVL] using hsp.2.1 },
 by { dsimp only; rw [prDisk]; simpa [dVL, z24] using hsp.2.2 }⟩⟩, by { simp [mM3]; omega },
 by { simp [pM3, cDiv0 (bPos C)] }⟩ } }
 | true => {
 obtain ⟨z6, z13, hpw, z32⟩ := z11 rfl; have z20 := z18 rfl; subst rd; simp only [Bool.not_true, fEqT, ↓reduceIte];
 by_cases hwr_lt : wr < len; {
 rw [dEqT (eq_true ⟨hwr_lt, z26⟩)]; dsimp only; let cnt := min (cB C) (len - wr);
 have z15 : cnt ≤ (cB C) := min_le_left _ _; have hram : wr + cnt ≤ (cM C) := (by omega); let act := aO (mkW C (nf + wr)
 cnt wr z15 hram) true; have hact := poMkWt (C := C) (nf + wr) cnt wr z15 hram s; have z19 : ∀ x < nf, (act.perform
 s).disk x = s.disk x := fun x hx => hact.2.1 x (Or.inl (by omega)); have z10 : (dVLd C) (act.perform s).disk nf (wr +
 cnt) ++ (rVLd C) (act.perform s).ram (wr + cnt) (len - (wr + cnt)) = (dVLd C) s.disk nf wr ++ (rVLd C) s.ram wr (len -
 wr) := (by {
 rw [dVLOut, rVLEq (dR C) fun j hj1 _ => hact.2.2.2 j (Or.inr hj1), lAA, ← rVLAdd, show cnt + (len - (wr + cnt)) =
 len - wr by omega] }); have hc := cDivSubMin (a := len - wr) (b := (cB C)) (by omega) (bPos C); refine ⟨⟨hNF, z30,
 hplN, z5, z26, le_rfl, by omega, z21, fun _ => rfl, fun hc => bNC hc, z28, htot, rValMono C (dR C) le_rfl z19 z22, z27,
 fun i hi => by { rw [z19 i (by omega)]; exact z0 i hi },
 by { rw [dVLEq (dR C) fun i hi => z19 (0 + i) (by omega)]; exact z1 },
 by { rw [rCatEq (dR C) (fun r hr => (z22 r hr).2.1) z19, dVLEq (dR C) fun i hi => z19 (0 + i) (by omega)]; exact z4 },
 fun hc => bNC hc, fun _ => ⟨fun i hi1 hi2 => ⟨by omega, by {
 rw [hact.2.2.2 ⟨i, by omega⟩ (Or.inr hi1)]; exact (z6 i (by omega) hi2).2 }⟩, fun i hi => (by {
 by_cases hiw : i < wr; { rw [hact.2.1 (nf + i) (Or.inl (by omega))]; exact z13 i hiw }; {
 have h1 := hact.1 ⟨i - wr, by omega⟩; simp only [show nf + wr + (i - wr) = nf + i by omega, show wr + (i - wr) =
 i by omega] at h1; rw [h1]; exact (z6 i (by omega) (by omega)).2 } }), by { rw [z10]; exact hpw },
 by { rw [z10, dVLEq (dR C) fun i hi => z19 (pos + i) (by omega)]; exact z32 }⟩⟩,
 by { have := (bPos C); simp [mM3]; omega }, ?_⟩;
 simp only [pM3, ↓reduceIte, Action.cost]; rw [← show len - (wr + min (cB C) (len - wr)) = (len - wr) - min (cB C) (len
 - wr) by omega] at hc; omega }; {
 have hwr_eq : wr = len := (by omega); subst wr; rw [dEqF (eq_false fun hc => hwr_lt hc.1)];
 rw [show (rVLd C) s.ram len (len - len) = [] by simp [rVL], List.append_nil] at hpw z32;
 have z16 : (rVald C) s.disk (nf + len) (outR ++ [(nf,
 len)]) := fun r hr => (by simpa using hr : r ∈ outR ∨ r = (nf, len)).elim (fun h => rValMono C (dR C) (by omega) (fun _
 _ => rfl) z22 r h) (fun h => h ▸ ⟨z5, le_rfl, z13, hpw⟩); have z27' : ∀ r ∈ outR ++ [(nf, len)], (cN C) ≤ r.1 ∧ 1 ≤
 r.2 := fun r hr => (by simpa using hr : r ∈ outR ∨ r = (nf, len)).elim (z27 r) (fun h => h ▸ ⟨hNF, z5⟩);
 have z31' : ((rCatd C) s.disk (outR ++ [(nf, len)])).Perm ((dVLd C) s.disk 0 (pos + len)) := (by {
 rw [show (rCatd C) s.disk (outR ++ [(nf, len)]) = (rCatd C) s.disk outR ++ (dVLd C) s.disk nf len by simp [rCat],
 dVLAdd, nZAdd]; exact z4.append z32 }); have htot' : rTot (outR ++ [(nf, len)]) = pos + len := (by {
 simp only [rTot, map_append, map_singleton, sum_append, sum_singleton] at htot ⊢; omega }); by_cases hnext : pos +
 len < (cN C) <;> simp only [hnext, ↓reduceIte]; {
 set nextLen := min (cM C) ((cN C) - (pos + len)); set rem := (cN C) - (pos + len); have z9 := cDivSubMin (a :=
 rem) (b := (cM C)) (by omega) (by omega); have z17 := cDivAddLe nextLen (rem - nextLen) (bPos C); rw [show nextLen +
 (rem - nextLen) = rem by { dsimp [nextLen, rem]; omega }] at z17; refine ⟨⟨by { dsimp; omega }, hnext, by omega,
 Nat.lt_min.mpr ⟨by omega, by omega⟩, min_le_left _ _, nZl _, nZl _, fun _ => min_eq_left (by omega), fun hc => bNC hc,
 fun _ => rfl, rfl, htot', z16, z27', z0, z1, z31', fun _ => ⟨fun _ hi => absurd hi (not_lt_zero _),
 by simp [rVL, dVL]⟩, fun hc => bNC hc⟩, by { simp [mM3]; omega }, ?_⟩; simp only [pM3, fEqT, ↓reduceIte, nSub0,
 Nat.sub_self, cDiv0 (bPos C), length_append, length_singleton, cRearr]; dsimp only [nextLen, rem] at z9 z17 ⊢;
 rw [show (cN C) - (pos + len + min (cM C) ((cN C) - (pos + len))) = (cN C) - (pos + len) - min (cM C) ((cN C) - (pos +
 len)) by omega, show outR.length + 1 + 1 + cDiv ((cN C) - (pos + len) - min (cM C) ((cN C) - (pos + len))) (cM C) =
 outR.length + 1 + cDiv ((cN C) - (pos + len)) (cM C) by omega]; omega }; {
 have z25 : pos + len = (cN C) := (by omega); rw [z25] at htot' z31'; have z29 := k3Ge2 C; have z7 : cDiv (outR.length +
 1) (K3 C) ≤ outR.length + 1 := cDivLe (by omega); have z14 : outR.length + 1 ≤ (cN C) := (by {
 simpa [htot'] using rLenLeTot C (dR C) s.disk (nf + len) _ z16 }); have hmul_le := nMML (10 * (cN C) + 20) (z7.trans
 z14); have hpb := pBudMono (K3 C) (B3 C) (cN C) z29 _ _ z7; refine ⟨⟨by { dsimp; omega }, z16, fun _ h => by simp at h,
 fun _ h => by simp at h, z27', by simp, by simpa using htot', by { rw [nil_append]; exact z31'.trans z1 }⟩, by {
 simp [mM3]; rw [show (10 * (cN C) + 20) * ((cN C) + 1) = (10 * (cN C) + 20) * (cN C) + (10 * (cN C) + 20) by ring];
 omega }, ?_⟩; simp only [pM3, ↓reduceIte, Nat.sub_self, cDiv0 (bPos C), length_nil, rTot, nAdd0, nZAdd,
 cRearr] at hpb ⊢; rw [show (cN C) - (pos + len) = 0 by omega, cDiv0 (bPos C), cDiv0 (by omega : 1 ≤ (cM C)),
 show (List.map Prod.snd (outR ++ [(nf, len)])).sum = (cN C) by simpa [rTot] using htot']; simp only [length_append,
 length_singleton, nAdd0] at hpb ⊢; omega } } }
/-- Step preservation for `.dispatch` in `SortM3` when at most one pd run remains (`[]` or `[r0]`). -/
private theorem sM3DispL (C : Config) (hM : 3 ≤ (cM C)) (pend outR : List (ℕ × ℕ)) (nf : ℕ) (s : (StoresR C)) (hNF :
  (cN C) ≤ nf) (z10 : (rVald C) s.disk nf pend) (hout : (rVald C) s.disk nf outR) (z8 : ∀ r ∈ outR, (cN C) ≤ r.1 ∧ 1 ≤
  r.2) (z6 : ∀ r ∈ pend, (cN C) ≤ r.1 ∧ 1 ≤ r.2) (hne : 1 ≤ (pend ++ outR).length) (htot : rTot (outR ++ pend) =
  (cN C)) (z14 : ((rCatd C) s.disk (outR ++ pend)).Perm (finR C)) (z11 : pend = [] ∨ ∃ r, pend =
  [r]) : M3OK C hM ⟨.dispatch, pend, outR, nf⟩ s := by
 have z7 : 1 ≤ (B3 C) := b3Pos C hM; have z12 : 2 ≤ (K3 C) := k3Ge2 C; have z0 : (rVald C) s.disk nf (outR ++
 pend) := fun r hr => (mem_append.mp hr).elim (hout r) (z10 r); have z15 : ∀ r ∈ outR ++ pend, (cN C) ≤ r.1 ∧ 1 ≤ r.2 :=
 fun r hr => (mem_append.mp hr).elim (z8 r) (z6 r); have z4 : cDiv pend.length (K3 C) = pend.length := (by {
 rcases z11 with rfl | ⟨r, rfl⟩; { simp [cDiv0 (by omega : 1 ≤ (K3 C))] };
 { simpa using cDiv1 (le_refl 1) (by omega : 1 ≤ (K3 C)) } }); have z9' : ∀ b0 l0, outR ++ pend = [(b0,
 l0)] → IM3 C hM ⟨.copy b0 0 0, [], [], nf⟩ ((Action.rearrange (C := C) (fun _ => none)).perform s) ∧ mM3 C ⟨.copy b0 0
 0, [], [], nf⟩ < mM3 C ⟨.dispatch, pend, outR, nf⟩ ∧ pM3 C ⟨.copy b0 0 0, [], [], nf⟩ + (Action.rearrange (C := C) (fun
 _ => none)).cost ≤ pM3 C ⟨.dispatch, pend, outR, nf⟩ := (by {
 intro b0 l0 hconc; have hl0 : l0 = (cN C) := (by { rw [hconc] at htot; simpa [rTot] using htot }); have hr0 := z0 (b0,
 l0) (hconc ▸ mem_cons_self); have hc : (dVLd C) s.disk b0 (cN C) = (rCatd C) s.disk (outR ++ pend) := (by {
 rw [hconc, hl0]; simp [rCat] }); have hpr : 1 ≤ outR.length + cDiv pend.length (K3 C) := (by {
 rw [z4]; simp only [length_append] at hne; omega }); refine ⟨⟨hNF, (z15 (b0, l0) (hconc ▸ mem_cons_self)).1, by {
 dsimp only; omega }, nZl _, (bPos C).le, nZl _, fun _ h => absurd h (not_lt_zero _),
 by { simpa [hl0] using hr0.2.2.1 }, by { simpa [hl0] using hr0.2.2.2 }, by { rw [prDisk, hc]; exact z14 }, fun _ h =>
 absurd h (not_lt_zero _)⟩,
 by { simp only [mM3, beq_self_eq_true, ↓reduceIte]; have := nMML (10 * (cN C) + 20) hpr; omega },
 by { simp only [pM3, beq_self_eq_true, ↓reduceIte, nSub0, cRearr]; omega }⟩ }); have z13 : 2 ≤ (outR ++
 pend).length → IM3 C hM ⟨.dispatch, outR ++ pend, [], nf⟩ ((Action.rearrange (C := C) (fun _ => none)).perform s) ∧
 mM3 C ⟨.dispatch, outR ++ pend, [], nf⟩ < mM3 C ⟨.dispatch, pend, outR, nf⟩ ∧ pM3 C ⟨.dispatch, outR ++ pend, [], nf⟩ +
 (Action.rearrange (C := C) (fun _ => none)).cost ≤ pM3 C ⟨.dispatch, pend, outR, nf⟩ := (by {
 intro hnext2; have z3 : (outR ++ pend).length ≤ (cN C) := (by {
 simpa [htot] using rLenLeTot C (dR C) s.disk nf _ z0 }); have hmul : (10 * (cN C) + 20) * cDiv (outR ++
 pend).length (K3 C) + (10 * (cN C) + 20) ≤ (10 * (cN C) + 20) * (outR ++ pend).length := (by {
 rw [← Nat.mul_succ]; exact nMML _ (cDivLt z12 hnext2) }); have z1 : pBud (K3 C) (B3 C) (cN C) (outR.length +
 pend.length) = (2 * (cN C) / (B3 C) + 2 * (outR.length + pend.length)) + pBud (K3 C) (B3 C) (cN C) (cDiv (outR.length +
 pend.length) (K3 C)) := (by {
 rw [pBud]; simp [show ¬ outR.length + pend.length ≤ 1 by { simp at hnext2; omega }, show ¬ (K3 C) ≤ 1 by omega];
 rfl }); have z5 : 2 * ((cN C) / (B3 C)) ≤ 2 * (cN C) / (B3 C) := (by {
 rw [le_div_iff_mul_le z7]; have := div_mul_le_self (cN C) (B3 C); nlinarith }); have z2 : mM3 C ⟨.dispatch, outR ++
 pend, [], nf⟩ < mM3 C ⟨.dispatch, pend, outR, nf⟩ := (by {
 simp only [mM3, length_nil, length_append, nZAdd] at hmul z3 ⊢; rw [z4, htot]; omega }); refine ⟨⟨hNF,
 by simpa [prDisk] using z0, fun _ h => by simp at h, fun _ h => by simp at h, z15,
 by { simp only [length_append] at hnext2 ⊢; omega }, by simpa using htot, by simpa [prDisk] using z14⟩, z2, (by {
 simp only [pM3, length_nil, rTot, cRearr, length_append, nZAdd] at z1 z5 htot ⊢; rw [z4, show (List.map Prod.snd (outR
 ++ pend)).sum = (cN C) by simpa [rTot] using htot, z1]; omega })⟩ }); rcases z11 with rfl | ⟨⟨b0, l0⟩, rfl⟩; {
 cases hO : outR with
 | nil => { exfalso; simp [hO] at hne }
 | cons rA tl => { cases tl with
                   | nil => { rcases rA with ⟨bA, lA⟩; simpa [M3OK, sM3Step, hO] using z9' bA lA (by simp [hO]) }
                   | cons _ _ => { simpa [M3OK, sM3Step, hO] using z13 (by simp [hO]) } } }; {
 cases hO : outR with
 | nil => { simpa [M3OK, sM3Step, hO] using z9' b0 l0 (by simp [hO]) }
 | cons _ tl => { cases tl <;> simpa [M3OK, sM3Step, hO] using z13 (by simp [hO]) } }
private theorem sM3Disp (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) (hinv : IM3 C hM st s) (hph :
  st.phase = .dispatch) : M3OK C hM st s := by
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨z17, hout, z16, z10, hne, htot, z19⟩; have z11 : 1 ≤ (B3 C) := b3Pos C hM;
 have hk_ge : 2 ≤ (K3 C) := k3Ge2 C; unfold M3OK sM3Step; dsimp only; match pend with
 | r1 :: r2 :: rest => {
 let z18 := (r1 :: r2 :: rest).take (K3 C); let rest' := (r1 :: r2 :: rest).drop (K3 C); let tot := rTot z18;
 have z13 : z18 ++ rest' = r1 :: r2 :: rest := List.take_append_drop _ _; have z2 : z18.length + rest'.length = (r1 ::
 r2 :: rest).length := (by { rw [← length_append, z13] }); have z1 : tot + rTot rest' = rTot (r1 :: r2 ::
 rest) := (congrArg rTot z13).symm ▸ (by simp [rTot, tot]); have z3 : 2 ≤ z18.length := (by { simp [z18]; omega });
 have z6 : 0 < tot := (by {
 have := rLenLeTot C (dR C) s.disk nf z18 fun r hr => z17 r (z13 ▸ by simp [hr]); dsimp [tot]; omega });
 have hmk := mkM3CSpec C (dR C) s (B3 C) 0 z18; have z4 : (mkM3C 0 z18 |>.map fun c => c.rLen - c.rPos + (c.len -
 c.dPos)).sum = tot := (by { rw [← cCatLen C (dR C) s (B3 C), hmk.2.2.2.2, rCatLen] }); have z7 : ∀ c ∈ mkM3C 0 z18,
 c.slot < (K3 C) ∧ c.base + c.len ≤ nf ∧ c.dPos ≤ c.len ∧ c.rPos ≤ c.rLen ∧ c.rLen ≤ (B3 C) := fun c hc => (by {
 obtain ⟨_, hs1, hd, hrp, hrl⟩ := hmk.2.2.1 c hc; obtain ⟨r, hm, hb, hl⟩ := hmk.2.2.2.1 c hc; have hrv := z17 r (z13 ▸
 (by simp [hm])); exact ⟨lt_of_lt_of_le (nZAdd z18.length ▸ hs1) (List.length_take_le (K3 C) (r1 :: r2 :: rest)), by {
 rw [hb, hl]; exact hrv.2.1 }, by omega, by omega, by omega⟩ }); have z8 : ∀ c ∈ mkM3C 0 z18, CursorOK C (B3 C) (((aR
 (fun _ => none))).perform s) c := fun c hc => (by {
 obtain ⟨_, _, hd, hrp, hrl⟩ := hmk.2.2.1 c hc; obtain ⟨r, hm, hb, hl⟩ := hmk.2.2.2.1 c hc; have hrv := z17 r (z13 ▸
 List.mem_append_left _ hm); refine ⟨fun _ hi1 hi2 => by omega, fun i hi => by {
 rw [prDisk, hb]; exact hrv.2.2.1 i (by omega) }, ?_⟩; rw [cV, show c.rLen - c.rPos = 0 by omega]; simp [rVL, prDisk,
 hd, hb, hl, hrv.2.2.2] });
 have z9 : cCat C (dR C) (((aR (fun _ => none))).perform s) (B3 C) (mkM3C 0 z18) = cCat C (dR C) s (B3 C) (mkM3C 0
 z18) := cCatCgr C (dR C) s _ (B3 C) _ fun c hc => (by {
 obtain ⟨_, _, _, hrp, hrl⟩ := hmk.2.2.1 c hc; exact cVCgr C (dR C) s _ (B3 C) c (fun _ _ _ => by omega) (fun _ _ =>
 rfl) }); have z0 : (cCat C (dR C) s (B3 C) (mkM3C 0 z18) ++ (rCatd C) s.disk (outR ++ rest')).Perm (finR C) := (by {
 rw [hmk.2.2.2.2]; have h1 : (rCatd C) s.disk (outR ++ (r1 :: r2 :: rest)) = (rCatd C) s.disk outR ++ ((rCatd C) s.disk
 z18 ++ (rCatd C) s.disk rest') := (by { conv_lhs => { rw [← z13] }; simp only [rCat, flatMap_append] });
 have hsw := (perm_append_comm (l₁ := (rCatd C) s.disk z18) (l₂ := (rCatd C) s.disk outR)).append_right ((rCatd C)
 s.disk rest'); rw [show (rCatd C) s.disk (outR ++ rest') = (rCatd C) s.disk outR ++
 (rCatd C) s.disk rest' from flatMap_append]; exact List.Perm.trans (by simpa [lAA] using hsw) (by {
 rw [← h1]; exact z19 }) }); have z5 : 1 + cDiv rest'.length (K3 C) = cDiv (r1 :: r2 :: rest).length (K3 C) := (by {
 by_cases hle : (K3 C) ≤ (r1 :: r2 :: rest).length; {
 rw [show rest'.length = (r1 :: r2 :: rest).length - (K3 C) from List.length_drop];
 exact oneAddCDivSub (by omega) hle }; {
 dsimp only [rest']; rw [List.drop_eq_nil_of_le (by omega), length_nil, cDiv0 (by omega), nAdd0]; exact (cDiv1 (by simp)
 (by omega)).symm } }); refine ⟨⟨by { dsimp; omega }, z6, hNF, le_rfl, hmk.1 ▸ List.length_take_le _ _, nZl _,
 by simpa using z4, by { rw [hmk.2.1]; exact List.nodup_range' }, z7, by {
 simpa [rest'] using rValMono C (dR C) le_rfl (fun _ _ => rfl) fun r hr => z17 r (z13 ▸ List.mem_append_right _ hr) },
 rValMono C (dR C) le_rfl (fun _ _ => rfl) hout, fun r hr => z10 r (z13 ▸ List.mem_append_right _ hr), z16, z8,
 fun _ hi => absurd hi (not_lt_zero _), fun _ hi => absurd hi (not_lt_zero _), by simp [dVL, rVL],
 fun _ hx => by simp [dVL, rVL] at hx,
 by { dsimp only [z18, rest'] at z9 z0 ⊢; simpa [dVL, rVL, prDisk, z9] using z0 }⟩, ?_, ?_⟩; {
 simp only [mM3, nSub0]; have := mkM3CRemSum 0 z18; dsimp only [z18, rest', tot] at this z1 z2 z5 z3 z6 ⊢; rw [this,
 ← z5, ← nAA, ← z1, ← z2]; omega }; {
 simp only [pM3, cRearr, nSub0]; have z14 := sumCDivLe z18 z11; have z15 := cDivLeDiv1 (a := tot) z11;
 have hdiv : tot / (B3 C) + rTot rest' / (B3 C) ≤ rTot (r1 :: r2 :: rest) / (B3 C) := (by {
 rw [le_div_iff_mul_le z11, ← z1]; have := div_mul_le_self tot (B3 C); have := div_mul_le_self (rTot rest') (B3 C);
 nlinarith }); have z12 := mkM3CCdSum (B3 C) 0 z18; dsimp only [z18, rest', tot] at z14 z15 hdiv z12 z5 z3 z2 ⊢;
 rw [z12, ← z5, ← nAA, ← z2]; omega } }
 | [] => { exact sM3DispL C hM [] outR nf s hNF z17 hout z16 z10 hne htot z19 (Or.inl rfl) }
 | [r0] => { exact sM3DispL C hM [r0] outR nf s hNF z17 hout z16 z10 hne htot z19 (Or.inr ⟨r0, rfl⟩) }
private theorem sM3Flush (C : Config) (hM : 3 ≤ (cM C)) (pend outR : List (ℕ × ℕ)) (nf : ℕ) (cS : List M3C) (outB outP
  oL bT : ℕ) (s : (StoresR C)) (hinv : IM3 C hM ⟨.merge cS outB outP oL bT, pend, outR, nf⟩ s) (hpos : 0 < oL) (hleB :
  oL ≤ (cB C)) (hram : (K3 C) * (B3 C) + oL ≤ (cM C)) (hroom : outP + oL ≤ bT) (hpot : cDiv (bT - (outP + oL)) (B3 C) +
  1 ≤ cDiv (bT - outP) (B3 C)) : let a := aO (mkW C (outB + outP) oL ((K3 C) * (B3 C)) hleB hram) true;
  let st' : M3St := ⟨.merge cS outB (outP + oL) 0 bT, pend, outR, nf⟩; IM3 C hM st' (a.perform s) ∧ mM3 C st' <
  mM3 C ⟨.merge cS outB outP oL bT, pend, outR, nf⟩ ∧ pM3 C st' + a.cost ≤ pM3 C ⟨.merge cS outB outP oL bT, pend, outR,
  nf⟩ := by
 rcases hinv with ⟨hNF, hbt, z6, z9, z5, houtLen_le, hsum_bt, z8, z14, z16, hout, z11, z15, z13, z7, z0, z12, z4, z17⟩;
 let a := aO (mkW C (outB + outP) oL ((K3 C) * (B3 C)) hleB hram) true; have hact := poMkWt (C := C) (outB +
 outP) oL ((K3 C) * (B3 C)) hleB hram s; have z10 : ∀ x < outB, (a.perform s).disk x = s.disk x := fun x hx =>
 hact.2.1 x (Or.inl (by omega)); have z2 : (dVLd C) (a.perform s).disk outB (outP + oL) ++ (rVLd C) (a.perform
 s).ram ((K3 C) * (B3 C)) 0 = (dVLd C) s.disk outB outP ++ (rVLd C) s.ram ((K3 C) * (B3 C)) oL := (by {
 simpa [a, rVL] using dVLOut (dR C) s outB outP oL ((K3 C) * (B3 C)) hleB hram }); have z3 : ∀ c0 ∈ cS,
 (cVd C) (a.perform s) (B3 C) c0 = (cVd C) s (B3 C) c0 ∧ CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 => (by {
 obtain ⟨z18, hc0_bd, _, _, hc0_rl⟩ := z14 c0 hc0; refine cOKCgr C (B3 C) s (a.perform s) c0 (z13 c0 hc0) (fun j _ hj2
 => ?_) (fun i hi => z10 (c0.base + i) (by omega)); have h1 : (c0.slot +
 1) * (B3 C) ≤ (K3 C) * (B3 C) := nMMR (B3 C) z18; have h2 : (c0.slot +
 1) * (B3 C) = c0.slot * (B3 C) + (B3 C) := (by ring); have h3 : c0.slot * (B3 C) + (B3 C) ≤ (K3 C) * (B3 C) := (by {
 rw [← h2]; exact h1 }); exact hact.2.2.2 j (Or.inl (lt_of_lt_of_le hj2 (by omega))) }); have z1 := cCatCgr C (dR
 C) s (a.perform s) (B3 C) cS fun c0 hc0 => (z3 c0 hc0).1; refine ⟨⟨hNF, hbt, z6, z9, z5, nZl _, by omega, z8, z14,
 rValMono C (dR C) le_rfl z10 z16, rValMono C (dR C) le_rfl z10 hout, z11, z15, fun c0 hc0 => (z3 c0 hc0).2, fun _ hi =>
 absurd hi (not_lt_zero _), fun i hi => ?_, by { rw [z2]; exact z12 }, fun x hx c0 hc0 y hy => ?_, ?_⟩,
 by { simp only [mM3]; omega }, by { simp only [pM3, Action.cost]; omega }⟩; {
 by_cases hip : i < outP; { rw [hact.2.1 (outB + i) (Or.inl (by omega))]; exact z0 i hip }; {
 have h1 := hact.1 ⟨i - outP, by omega⟩; rw [show outB + outP + (i - outP) = outB + i by omega] at h1; rw [h1];
 exact (z7 (i - outP) (by omega)).2 } }; { rw [z2] at hx; rw [(z3 c0 hc0).1] at hy; exact z4 x hx c0 hc0 y hy }; {
 rw [z2, z1, rCatEq (dR C) (runs := outR ++ pend) (fun r hr => (mem_append.mp hr).elim (fun h => (hout r h).2.1) (fun h
 => (z16 r h).2.1)) z10]; exact z17 }
private theorem sM3Load (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) (hinv : IM3 C hM st s) (cS : List
  M3C) (outB outP oL bT idx : ℕ) (c : M3C) (hph : st.phase = .merge cS outB outP oL bT) (hfe : fEM3 0 cS = some (idx,
  c)) : let b := (B3 C); let cnt := min b (c.len - c.dPos); have hfit : c.slot < (K3 C) ∧ c.dPos < c.len := (by {
  rcases hinv with ⟨_, hInv⟩; rw [hph] at hInv; obtain ⟨_, _, _, _, _, _, _, z27, _⟩ := hInv; obtain ⟨_, _, hget, _,
  z32⟩ := fEM3Some cS 0 idx c hfe; exact ⟨(z27 c (memGetSome cS (idx - 0) c hget)).1, z32⟩ });
  have hram : c.slot * b + cnt ≤ (cM C) := (by {
  have h1 := k3b3LeM C; have h2 := nMMR (B3 C) hfit.1; have h5 : cnt ≤ (B3 C) := min_le_left _ _; dsimp only [b];
  nlinarith }); let a := aI (mkW C (c.base + c.dPos) cnt (c.slot * b) ((min_le_left _ _).trans (b3LeB C)) hram) false;
  let st' :=
  { st with phase := .merge (cS.set idx { c with dPos := c.dPos + cnt, rPos := 0, rLen := cnt }) outB outP oL bT };
  IM3 C hM st' (a.perform s) ∧ mM3 C st' < mM3 C st ∧ pM3 C st' + a.cost ≤ pM3 C st := by
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨hbt, z15, z19, z13, z2, hsum_bt, z20, z27, z30, hout, z22, z29, z26, z16, z9, z24, z12, z34⟩;
 have z23 : 1 ≤ (B3 C) := b3Pos C hM; have z31 := b3LeB C; obtain ⟨_, z14, hget, z35, z32⟩ := fEM3Some cS 0 idx c hfe;
 rw [nSub0] at z14 hget; have z25 := memGetSome cS idx c hget; obtain ⟨z18, z36, hc_d, hc_r, hc_rl⟩ := z27 c z25;
 let cnt := min (B3 C) (c.len - c.dPos); have hcnt_pos : 0 < cnt := Nat.lt_min.mpr ⟨z23, by omega⟩;
 have z3 : cnt ≤ (B3 C) := min_le_left _ _; have hmem := k3b3LeM C;
 have hkm : (K3 C) * (B3 C) ≤ (cM C) := Nat.le_trans (nMMR _ (Nat.le_succ _)) hmem;
 have hram : c.slot * (B3 C) + cnt ≤ (cM C) := (by { nlinarith [nMMR (B3 C) z18] }); let a := aI (mkW C (c.base +
 c.dPos) cnt (c.slot * (B3 C)) (z3.trans z31) hram) false; have hact := piMkWf (C := C) (c.base + c.dPos) cnt (c.slot *
 (B3 C)) (z3.trans z31) hram s; let c' : M3C := { c with dPos := c.dPos + cnt, rPos := 0, rLen := cnt };
 have z0' : (cVd C) (a.perform s) (B3 C) c' = (cVd C) s (B3 C) c := (by {
 have z21' : (rVLd C) (a.perform s).ram (c.slot * (B3 C)) cnt = (dVLd C) s.disk (c.base + c.dPos) cnt := (by {
 simp only [rVL, dVL]; refine map_congr_left fun i _ => ?_; rw [dEqT (eq_true (by { have := i.isLt; omega })),
 hact.2.1 i] }); have z7 : cnt + (c.len - (c.dPos + cnt)) = c.len - c.dPos := (by { dsimp [cnt]; omega });
 have z11 : (rVLd C) s.ram (c.slot * (B3 C) + c.rPos) (c.rLen - c.rPos) = [] := (by simp [z35, rVL]); simp only [cV, c',
 nAdd0, nSub0, z11, nil_append]; rw [hact.1, z21']; conv_rhs => { rw [← z7, dVLAdd] }; rw [show c.base + (c.dPos +
 cnt) = c.base + c.dPos + cnt by omega, nAA] });
 have z6 : ∀ c0 ∈ cS, c0.slot ≠ c.slot → (cVd C) (a.perform s) (B3 C) c0 = (cVd C) s (B3 C) c0 ∧
 CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 hne => (by {
 obtain ⟨hc0_s, _, _, _, hc0_rl⟩ := z27 c0 hc0; refine cOKCgr C (B3 C) s (a.perform s) c0 (z26 c0 hc0) (fun j hj1 hj2 =>
 hact.2.2 j ?_) (fun i _ => by rw [hact.1]);
 rcases slotDisj hne (by omega : j.val - c0.slot * (B3 C) < (B3 C)) with hlt | hgt <;> [left; right] <;> omega });
 have z10 := cCatSetEq C (dR C) s (a.perform s) (B3 C) cS idx c c' z20 hget rfl z0' fun c0 hc0 hne => (z6 c0 hc0 hne).1;
 have z1 : (rVLd C) (a.perform s).ram ((K3 C) * (B3 C)) oL = (rVLd C) s.ram ((K3 C) * (B3 C)) oL := rVLEq (dR
 C) fun j hj1 _ => hact.2.2 j (Or.inr (by nlinarith));
 have z26' : ∀ c0 ∈ cS.set idx c', CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 => (by {
 rcases memSetC cS idx c c' c0 z20 hget hc0 with rfl | ⟨z17, z33⟩; {
 refine ⟨fun i hi1 hi2 => ?_, fun i hi => by { rw [hact.1]; exact (z26 c z25).2.1 i hi }, by {
 rw [z0']; exact (z26 c z25).2.2 }⟩; dsimp only [c', cnt] at hi1 hi2; have hib : i < (B3 C) := hi2.trans_le z3;
 refine ⟨by { have := slotAddLt z18 hib; dsimp only [c']; omega }, by {
 have z28 := hact.2.1 ⟨i, hi2⟩; simp only [nAA] at z28 ⊢; dsimp only [c']; rw [z28]; exact (z26 c z25).2.1 (c.dPos +
 i) (by omega) }⟩ }; { exact (z6 c0 z17 z33).2 } }); have z8' := sumSetAdd (fun x : M3C => x.rLen - x.rPos + (x.len -
 x.dPos)) cS idx c c' 0 hget (by { simp [c', z35]; omega }); have z4 := sumSetAdd (fun x : M3C => 2 * (x.len - x.dPos) +
 (x.rLen - x.rPos)) cS idx c c' cnt hget (by { simp [c', z35]; omega }); have hcd := cDivSubMin (a := c.len -
 c.dPos) (b := (B3 C)) (by omega) z23; have z5 := sumSetAdd (fun x : M3C => cDiv (x.len - x.dPos)
 (B3 C)) cS idx c c' 1 hget (by {
 simp only [c']; rwa [show c.len - (c.dPos + cnt) = c.len - c.dPos - min (B3 C) (c.len -
 c.dPos) by { dsimp [cnt]; omega }] });
 refine ⟨⟨hNF, hbt, z15, z19, by simpa using z13, z2, by { dsimp [c', cnt] at z8'; omega }, by {
 rw [mapSlotSet cS idx c c' hget rfl]; exact z20 }, fun c0 hc0 => (memSetC cS idx c c' c0 z20 hget hc0).elim (fun h => h
 ▸ ⟨z18, z36, by { simp [c']; omega }, by simp [c'], z3⟩) (fun h => z27 c0 h.1), by { rw [hact.1]; exact z30 },
 by { rw [hact.1]; exact hout }, z22, z29, z26', fun i hi => ⟨(z16 i hi).1, by {
 have h2 : c.slot * (B3 C) + (B3 C) ≤ (K3 C) * (B3 C) := (succ_mul c.slot (B3 C)).symm.trans_le (nMMR (B3 C) z18);
 rw [hact.2.2 ⟨(K3 C) * (B3 C) + i, (z16 i hi).1⟩ (Or.inr ((Nat.add_le_add_left z3 (c.slot * (B3 C))).trans (h2.trans
 (Nat.le_add_right _ i))))]; exact (z16 i hi).2 }⟩, fun i hi => by { rw [hact.1]; exact z9 i hi },
 by { rw [hact.1, z1]; exact z24 }, fun x hx c0 hc0 y hy => (by {
 rw [hact.1, z1] at hx;
 rcases memSetC cS idx c c' c0 z20 hget hc0 with rfl | ⟨z17, z33⟩; { rw [z0'] at hy; exact z12 x hx c z25 y hy };
 { rw [(z6 c0 z17 z33).1] at hy; exact z12 x hx c0 z17 y hy } }), by { rw [hact.1, z1, z10]; exact z34 }⟩,
 by { simp only [mM3]; dsimp [c', cnt] at z4; omega },
 by { simp only [pM3, Action.cost]; dsimp [c', cnt] at z5; omega }⟩
private theorem sM3Pick (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) (hinv : IM3 C hM st s) (cS : List
  M3C) (outB outP oL bT idx : ℕ) (srcSlot : (FM C)) (hph : st.phase = .merge cS outB outP oL bT) (z40 : ∀ c ∈ cS, c.rPos
  ≠ c.rLen ∨ c.len ≤ c.dPos) (z19 : oL < (B3 C)) (hpm : pMM3 (cM C) (B3 C) ((cmpC C) s.ram).2 0 cS = some (idx,
  srcSlot)) :
  let b := (B3 C); let k := (K3 C); have hfit : oL < b ∧ idx < cS.length := (by {
   rcases hinv with ⟨_, hInv⟩; rw [hph] at hInv; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, z32, _⟩ := hInv; obtain ⟨_,
   _, z17, _⟩ := pMM3Some s b cS 0 idx srcSlot (fun c hc => (z32 c hc).1) hpm; exact ⟨z19, by omega⟩ });
  have hdst : k * b + oL < (cM C) := (by { have := k3b3LeM C; dsimp only [k, b]; nlinarith });
  let z23 : (FM C) := ⟨k * b + oL, hdst⟩;
  let a := aR fun j => if j = z23 then some srcSlot else if j = srcSlot then none else some j;
  let st' := { st with phase := .merge (cS.set idx { cS[idx] with rPos := cS[idx].rPos + 1 }) outB outP (oL + 1) bT };
   IM3 C hM st' (a.perform s) ∧ mM3 C st' < mM3 C st ∧ pM3 C st' + a.cost ≤ pM3 C st := by
 rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv; subst hph;
 rcases hInv with ⟨hbt, z18, z27, z15, houtLen_le, z16, z28, z33, z37, hout, z29, z36, z32, z21, z9, z31, z14, z42⟩;
 have hmem := k3b3LeM C; have hkm : (K3 C) * (B3 C) ≤ (cM C) := Nat.le_trans (nMMR _ (Nat.le_succ _)) hmem; obtain ⟨c,
 _, z17, hget, hc_rlt, z24, z3, z6⟩ := pMM3Some s (B3 C) cS 0 idx srcSlot (fun c0 hc0 => (z32 c0 hc0).1) hpm;
 rw [nSub0] at z17 hget; have z30 := memGetSome cS idx c hget; obtain ⟨_, z8⟩ := List.getElem_of_getElem? hget;
 obtain ⟨z25, z43, hc_d, hc_r, z41⟩ := z33 c z30; have hdst : (K3 C) * (B3 C) + oL < (cM C) := (by nlinarith);
 let z23 : (FM C) := ⟨(K3 C) * (B3 C) + oL, hdst⟩;
 let f : (FM C) → Option (FM C) := fun j => if j = z23 then some srcSlot else if j = srcSlot then none else some j;
 let a := aR f; let c' : M3C := { c with rPos := c.rPos + 1 }; have hsrc_lt_kb : srcSlot.val < (K3 C) * (B3 C) := (by {
 have := slotAddLt z25 (by omega : c.rPos < (B3 C)); omega }); obtain ⟨x, z35⟩ := isEx z3; have z13 : (a.perform
 s).ram z23 = some x := (by { change (f z23).bind s.ram = some x; simp [f, z35] }); have z10 : ∀ j : (FM C),
 j ≠ z23 → j ≠ srcSlot → (a.perform s).ram j = s.ram j := fun j h1 h2 => (by {
 change (f j).bind s.ram = s.ram j; simp [f, h1, h2] }); have hfr1 : finRange 1 = [0] := rfl;
 have hnv : ∀ {a b : (FM C)}, a.val ≠ b.val → a ≠ b := fun h e => h (cVal e);
 have z0 : (rVLd C) (a.perform s).ram ((K3 C) * (B3 C)) (oL + 1) = (rVLd C) s.ram ((K3 C) * (B3 C)) oL ++ [x] := (by {
 rw [rVLAdd]; congr 1; { exact rVLEq (dR C) fun j hj1 hj2 => z10 j (hnv (by { simp [z23]; omega })) (hnv (by omega)) };
 {
 simp only [rVL, hfr1, map_cons, List.map_nil, Fin.val_zero, nAdd0, dEqT (eq_true hdst)]; change [((a.perform s).ram
 z23).getD (dR C)] = [x]; simp [z13] } }); have z2 : (cVd C) s (B3 C) c = x :: (cVd C) (a.perform s) (B3 C) c' := (by {
 simp only [cV, c']; rw [show c.rLen - c.rPos = 1 + (c.rLen - (c.rPos + 1)) by omega, rVLAdd, lAA, ← singleton_append];
 congr 1; {
 have hcM : c.slot * (B3 C) + c.rPos < (cM C) := (by omega); simp only [rVL, hfr1, map_cons, List.map_nil, Fin.val_zero,
 nAdd0, dEqT (eq_true hcM)]; rw [show (⟨c.slot * (B3 C) + c.rPos, hcM⟩ : (FM C)) = srcSlot from Fin.ext z24, z35,
 getD_some] }; {
 congr 1; exact rVLEq (dR C) fun j hj1 hj2 => (z10 j (hnv (by {
 simp [z23]; have := slotAddLt z25 (by omega : j.val - c.slot * (B3 C) < (B3 C)); omega })) (hnv (by omega))).symm } });
 have z5 : ∀ c0 ∈ cS, c0.slot ≠ c.slot → (cVd C) (a.perform s) (B3 C) c0 = (cVd C) s (B3 C) c0 ∧
 CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 hne => (by {
 obtain ⟨z44, _⟩ := z33 c0 hc0; refine cOKCgr C (B3 C) s (a.perform s) c0 (z32 c0 hc0) (fun j _ hj2 => z10 j (hnv (by {
 simp [z23]; have := slotAddLt z44 (by omega : j.val - c0.slot * (B3 C) < (B3 C)); omega })) (hnv (by {
 rcases slotDisj hne (by omega : j.val - c0.slot * (B3 C) < (B3 C)) with h | h <;> omega }))) (fun _ _ => rfl) });
 have z11 : ∀ c0 ∈ cS, ∀ y ∈ (cVd C) s (B3 C) c0, x ≤ y := fun c0 hc0 y hy => (by {
 obtain ⟨z44, _, _, _, hc0_rl⟩ := z33 c0 hc0; by_cases hc0_lt : c0.rPos < c0.rLen; {
 have hM0 : c0.slot * (B3 C) + c0.rPos < (cM C) := (by { have := slotAddLt z44 (by omega : c0.rPos < (B3 C)); omega });
 have z38 := z6 c0 hc0 hc0_lt hM0; rw [z35, getD_some] at z38; have z26 : (cVd C) s (B3 C) c0 = (s.ram ⟨c0.slot * (B3 C)
 + c0.rPos, hM0⟩).getD (dR C) :: ((rVLd C) s.ram (c0.slot * (B3 C) + (c0.rPos + 1)) (c0.rLen - (c0.rPos + 1)) ++
 (dVLd C) s.disk (c0.base + c0.dPos) (c0.len - c0.dPos)) := (by {
 simp only [cV, show c0.rLen - c0.rPos = 1 + (c0.rLen - (c0.rPos + 1)) by omega, rVLAdd, lAA]; rw [← singleton_append];
 congr 1; simp only [rVL, hfr1, map_cons, List.map_nil, Fin.val_zero, nAdd0, dEqT (eq_true hM0)] }); have hpw0 := (z32
 c0 hc0).2.2; rw [z26] at hpw0 hy; exact (mem_cons.mp hy).elim (fun h => h ▸ z38) fun htl =>
 z38.trans ((pairwise_cons.mp hpw0).1 y htl) }; {
 have z34 : c0.rPos = c0.rLen := (by omega); have hd_ge : c0.len ≤ c0.dPos := (z40 c0 hc0).elim (fun h => absurd z34
 h) id; simp [cV, z34, show c0.len - c0.dPos = 0 by omega, rVL, dVL] at hy } });
 have z32' : ∀ c0 ∈ cS.set idx c', CursorOK C (B3 C) (a.perform s) c0 := fun c0 hc0 => (by {
 rcases memSetC cS idx c c' c0 z28 hget hc0 with rfl | ⟨z22, z39⟩; {
 refine ⟨fun i hi1 hi2 => ?_, fun i hi => (z32 c z30).2.1 i hi, by {
 have hpwc := (z32 c z30).2.2; rw [z2] at hpwc; exact (pairwise_cons.mp hpwc).2 }⟩; dsimp only [c'] at hi1 hi2;
 obtain ⟨hfit, hs⟩ := (z32 c z30).1 i (by omega) hi2; refine ⟨hfit, by {
 rw [z10 ⟨c.slot * (B3 C) + i, hfit⟩ (hnv (by {
 dsimp only [z23]; have := slotAddLt z25 (by omega : i < (B3 C)); omega })) (hnv (by {
 dsimp only; rw [← z24]; omega }))]; exact hs }⟩ }; { exact (z5 c0 z22 z39).2 } }); have z4 := cCatSetPerm C (dR
 C) s (a.perform s) (B3 C) x cS idx c c' z28 hget (by simp [c']) z2 fun c0 hc0 hne => (z5 c0 hc0 hne).1;
 have z7' := sumSetAdd (fun y : M3C => y.rLen - y.rPos + (y.len - y.dPos)) cS idx c c' 1 hget (by { simp [c']; omega });
 have z1 := sumSetAdd (fun y : M3C => 2 * (y.len - y.dPos) + (y.rLen - y.rPos)) cS idx c c' 1 hget (by {
 simp [c']; omega }); have z12 := sumSetAdd (fun y : M3C => cDiv (y.len - y.dPos)
 (B3 C)) cS idx c c' 0 hget (by simp [c']); dsimp only; rw [z8]; dsimp only [c'] at z7' z1 z12 ⊢; refine ⟨⟨hNF, hbt,
 z18, z27, by simpa using z15, by omega, by { rw [← z16]; omega },
 by { rw [mapSlotSet cS idx c c' hget (by simp [c'])]; exact z28 }, fun c0 hc0 => (memSetC cS idx c c' c0 z28 hget
 hc0).elim (fun h => h ▸ ⟨z25, z43, hc_d, by { simp [c']; omega }, z41⟩) (fun h => z33 c0 h.1), z37, hout, z29, z36,
 z32', fun i hi => (by {
 by_cases hio : i < oL; {
 obtain ⟨hfit, hs⟩ := z21 i hio; exact ⟨hfit, by {
 rw [z10 ⟨(K3 C) * (B3 C) + i, hfit⟩ (hnv (by { dsimp only [z23]; omega })) (hnv (by { dsimp only; omega }))];
 exact hs }⟩ }; { rw [show i = oL by omega]; exact ⟨hdst, by { simp only [z23] at *; rw [z13]; rfl }⟩ } }), z9, by {
 rw [z0, ← lAA]; exact pairwise_append.mpr ⟨z31, by simp, fun u hu v hv => by {
 rw [List.mem_singleton.mp hv]; exact z14 u hu c z30 _ (by { rw [z2]; simp }) }⟩ }, fun z hz c0 hc0 y hy => (by {
 rw [z0, ← lAA] at hz; obtain ⟨c1, hc1, hy1⟩ : ∃ c1 ∈ cS, y ∈ (cVd C) s (B3 C) c1 := (memSetC cS idx c c' c0 z28 hget
 hc0).elim (fun h => ⟨c, z30, by { rw [z2]; exact mem_cons_of_mem _ (h ▸ hy) }⟩) (fun h => ⟨c0, h.1, by {
 rw [← (z5 c0 h.1 h.2).1]; exact hy }⟩); exact (mem_append.mp hz).elim (fun h => z14 z h c1 hc1 y hy1) fun h =>
 (List.mem_singleton.mp h) ▸ z11 c1 hc1 y hy1 }), (by {
 have z42'' : ((dVLd C) s.disk outB outP ++ ((rVLd C) s.ram ((K3 C) * (B3 C)) oL ++ (cCat C (dR C) s (B3 C) cS ++
 (rCatd C) s.disk (outR ++ pend)))).Perm (finR C) := (by simpa [lAA] using z42); rw [prDisk, z0];
 simpa [lAA] using (((z4.symm.append_right _).append_left _).append_left _).trans z42'' })⟩,
 by { simp only [mM3]; omega }, by { simp only [pM3]; change _ + 0 ≤ _; omega }⟩
private theorem sM3Merge (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) (hinv : IM3 C hM st s) (cS : List
  M3C) (outB outP oL bT : ℕ) (hph : st.phase = .merge cS outB outP oL bT) : M3OK C hM st s := by
 have z1 := hinv; rcases hinv with ⟨hNF, hInv⟩; rcases st with ⟨ph, pend, outR, nf⟩; dsimp only at hph hNF hInv;
 subst hph; rcases hInv with ⟨hbt, z6, houtNF, hcurLen, z0, hsum_bt, hnodup, z14, z16, hout, z8, z15, z13, hramOut, z3,
 z12, hdomOut, z20⟩; have z10 : 1 ≤ (B3 C) := b3Pos C hM; have z17 := b3LeB C; have hmem := k3b3LeM C;
 have hkm : (K3 C) * (B3 C) ≤ (cM C) := Nat.le_trans (nMMR _ (Nat.le_succ _)) hmem; unfold M3OK sM3Step; dsimp only;
 cases hfe : fEM3 0 cS with
 | some p => { rcases p with ⟨idx, c⟩; obtain ⟨_, _, hget, _, z18⟩ := fEM3Some cS 0 idx c hfe;
               have hfit : c.slot < (K3 C) ∧ c.dPos < c.len := ⟨(z14 c (memGetSome cS (idx - 0) c hget)).1, z18⟩;
               dsimp only; rw [dEqT (eq_true hfit)]; exact sM3Load C hM _ s z1 cS outB outP oL bT idx c rfl hfe }
 | none => {
 have z19 := fEM3None cS 0 hfe; dsimp only; by_cases hfull : oL = (B3 C); {
 simp only [hfull, ↓reduceDIte]; subst oL; have hc := cDivSubMin (a := bT - outP) (b := (B3 C)) (by omega) z10;
 rw [min_eq_left (by omega)] at hc;
 exact sM3Flush C hM pend outR nf cS outB outP (B3 C) bT s z1 z10 z17 (by nlinarith) (by omega) (by {
 rw [show bT - (outP + (B3 C)) = bT - outP - (B3 C) by omega]; omega }) }; {
 simp only [hfull, ↓reduceDIte]; have z7 : oL < (B3 C) := (by omega);
 cases hpm : pMM3 (cM C) (B3 C) ((cmpC C) s.ram).2 0 cS with
 | some p => { rcases p with ⟨idx, srcSlot⟩; obtain ⟨c, _, hidx_lt, _⟩ := pMM3Some s (B3 C) cS 0 idx srcSlot (fun c0
               hc0 => (z13 c0 hc0).1) hpm; have z11 : oL < (B3 C) ∧ idx < cS.length := ⟨z7, by omega⟩; dsimp only;
               simp only [z11]; exact sM3Pick C hM _ s z1 cS outB outP oL bT idx srcSlot rfl z19 z7 hpm }
 | none => {
 dsimp only; have z4 := pMM3None (cM C) (B3 C) ((cmpC C) s.ram).2 cS 0 hpm; have z2 : ∀ c0 ∈ cS, c0.rPos = c0.rLen ∧
 c0.dPos = c0.len := fun c0 hc0 => (by {
 obtain ⟨z21, _⟩ := z14 c0 hc0; have z22 : c0.rPos = c0.rLen := by_contra fun hne => z4 c0 hc0 ⟨by omega, by {
 have := slotAddLt z21 (by omega : c0.rPos < (B3 C)); omega }⟩; exact ⟨z22, le_antisymm (z14 c0 hc0).2.2.1 ((z19 c0
 hc0).elim (fun hn => absurd z22 hn) id)⟩ }); have hsum0 := sumRem0 cS z2; by_cases hrem : 0 < oL; {
 rw [dEqT (eq_true ⟨hrem, z0⟩)]; exact sM3Flush C hM pend outR nf cS outB outP oL bT s z1 hrem (z0.trans
 z17) (by nlinarith) (by omega) (by {
 rw [show bT - (outP + oL) = 0 by omega, cDiv0 z10];
 exact Nat.div_pos (by omega : (B3 C) ≤ bT - outP + (B3 C) - 1) z10 }) }; {
 rw [dEqF (eq_false fun hc => hrem hc.1)]; have z5 : oL = 0 := (by omega); subst z5; have z9 := cCatNil C (dR
 C) s (B3 C) cS z2; have z20' : ((rCatd C) s.disk ((outR ++ [(outB, outP)]) ++ pend)).Perm (finR C) := (by {
 simp only [rVL, List.finRange_zero, List.map_nil, List.append_nil, z9] at z20; have hsw := rCatSwap3 (dR
 C) s.disk outR [(outB, outP)] pend; simp only [rCat, flatMap_singleton] at hsw; exact hsw.trans (by {
 simpa [rCat, lAA] using z20 }) }); refine ⟨⟨hNF, rValMono C (dR C) (by { dsimp only; omega }) (fun _ _ => rfl) z16, fun
 r hr => (mem_append.mp hr).elim (fun h => rValMono C (dR C) (by { dsimp only; omega }) (fun _ _ => rfl) hout r h) (fun
 h => by {
 simp only [List.mem_singleton] at h; subst h; exact ⟨by { dsimp only; omega }, by { dsimp only; omega }, z3,
 by simpa [rVL] using z12⟩ }), fun r hr => (mem_append.mp hr).elim (z15 r) fun h => (by {
 rw [List.mem_singleton.mp h]; exact ⟨z6, by { dsimp only; omega }⟩ }), z8, by { simp; omega }, rTotPerm (dR
 C) s.disk _ z20', z20'⟩, by { simp only [mM3, length_append, length_singleton]; omega }, by {
 simp only [pM3, length_append, length_singleton, cRearr]; rw [show bT - outP = 0 by omega, cDiv0 z10,
 sumCd0 z10 cS fun c hc => (z2 c hc).2]; omega }⟩ } } } }
private theorem sM3Spec (C : Config) (hM : 3 ≤ (cM C)) (st : M3St) (s : (StoresR C)) (z0 : IM3 C hM st
  s) : M3OK C hM st s := by cases hp : st.phase with
 | done => { exact sM3Copy C hM st s z0 (Or.inl hp) } | clearRam => { exact sM3Copy C hM st s z0 (Or.inr (Or.inl hp)) }
 | copy srcB pos bufLen => { exact sM3Copy C hM st s z0 (Or.inr (Or.inr ⟨srcB, pos, bufLen, hp⟩)) }
 | buildInit pos len rd wr sorted => { exact sM3Build C hM st s z0 pos len rd wr sorted hp }
 | dispatch => { exact sM3Disp C hM st s z0 hp }
 | merge cS outB outP oL bT => { exact sM3Merge C hM st s z0 cS outB outP oL bT hp }
private theorem sM3Sorts (C : Config) (hM : 3 ≤ (cM C)) : ∃ p cost, SortsAtCost C (cmpC C) p cost ∧ ∀ π : (PermR C),
  cost π ≤ pM3 C (sM3Init C) := by
 let p := polM (sM3Init C) (sM3Step C hM); have z0 : ∀ π : (PermR C), ∃ fuel k t, execute (cmpC C) p fuel [] (file C
 π) = some (k, t) ∧ ((∀ j, t.ram j = none) ∧ ∀ i : (FR C), t.disk i.val = some i) ∧ k ≤ pM3 C (sM3Init C) := fun π =>
 exPolM (cmpC C) (sM3Init C) (sM3Step C hM) (IM3 C hM) (fun t => (∀ j, t.ram j = none) ∧ ∀ i : (FR C), t.disk i.val =
 some i) (mM3 C) (pM3 C) (invM3_init C hM π) (fun st s hinv hnone => by {
 have hs := sM3Spec C hM st s hinv; unfold M3OK at hs; rwa [hnone] at hs }) (fun st s a st' hinv hsome => (by {
 have hs := sM3Spec C hM st s hinv; unfold M3OK at hs; rwa [hsome] at hs })); refine ⟨p, fun π => cCho (cSpe (z0 π)),
 fun π => ?_, fun π => ?_⟩;
 { have hsp := cSpe (cSpe (cSpe (z0 π))); exact ⟨cCho (z0 π), cCho (cSpe (cSpe (z0 π))), hsp.1, hsp.2.1⟩ };
 { exact (cSpe (cSpe (cSpe (z0 π)))).2.2 }
/-! ### Comparison Upper Bound Summary (`sorting_io_ub`) -/
private theorem r1AddDiv3 (n : ℕ) (hn : 1 ≤ n) : ((n + 1 : ℝ) / n) ^ n ≤ 3 := by
 have z1 : (0 : ℝ) < n := cPos' hn; have z5 : ((n + 1 : ℝ) / n) ^ n = (1 / (n : ℝ) + 1) ^ n := (by {
 congr 1; field_simp; ring }); rw [z5, add_pow]; have z3 : ∀ m : ℕ, 2 ^ (m - 1) ≤ m.factorial := fun m => (by {
 induction m with
 | zero => { simp }
 | succ m ih => { rcases eq_or_ne m 0 with rfl | hm; { simp }; {
                  have h2m : 2 ^ m ≤ (m + 1) * 2 ^ (m - 1) := (by {
                  conv_lhs => { rw [show m = (m - 1) + 1 by omega, pow_succ'] }; exact nMMR _ (by omega) });
                  rw [factorial_succ]; exact h2m.trans (nMML _ ih) } } });
 have z2 : ∀ j ∈ range (n + 1), (1 / (n : ℝ)) ^ j * (1 : ℝ) ^ (n - j) * (n.choose j : ℝ) ≤ if j = 0 then 1 else (1 / 2 :
 ℝ) ^ (j - 1) := (by {
 intro j _; rcases eq_or_ne j 0 with rfl | hj0; { simp }; {
 simp only [hj0, ↓reduceIte, one_pow, mul_one, one_div]; have hch : n.choose j * 2 ^ (j - 1) ≤ n ^ j := (nMML _ (z3
 j)).trans (by { rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n j });
 have z7 : (n.choose j : ℝ) * (2 : ℝ) ^ (j - 1) ≤ (n : ℝ) ^ j := (by emc hch); have hp1 : (0 : ℝ) < (n :
 ℝ) ^ j := pow_pos z1 j; have hp2 : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := pow_pos (by norm_num) _; rw [inv_pow, inv_pow,
 mul_comm, ← div_eq_mul_inv, div_le_iff₀ hp1, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hp2]; exact z7 } });
 have z6 := sum_le_sum z2;
 have z4 : ∀ m : ℕ, ∑ i ∈ range m, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ m := fun m =>
 (by { induction m with | zero => { simp } | succ m ih => { rw [Finset.sum_range_succ, ih, pow_succ]; ring } });
 have z0 : (∑ j ∈ range (n + 1), (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (j - 1))) = 1 + ∑ i ∈ range n, (1 / 2 :
 ℝ) ^ i := (by {
 rw [Finset.sum_range_succ']; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel];
 ring }); rw [z0, z4 n] at z6; have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := (by pzt); linarith
private theorem nPowLe3Fac (n : ℕ) : (n : ℝ) ^ n ≤ (3 : ℝ) ^ n * (n.factorial : ℝ) := by induction n with
 | zero => { simp } | succ n ih => {
 rcases eq_or_ne n 0 with rfl | hn; { norm_num }; {
 have hn1 : 1 ≤ n := one_le_iff_ne_zero.mpr hn; have z0 := r1AddDiv3 n hn1; have z1 : ((n + 1 : ℝ) ^ n) ≤ 3 * (n :
 ℝ) ^ n := (by { rw [div_pow] at z0; exact (div_le_iff₀ (pow_pos (cPos' hn1) n)).mp z0 }); push_cast; have z2 : ((n + 1
 : ℝ) ^ (n + 1)) = (n + 1 : ℝ) * (n + 1 : ℝ) ^ n := (by ring); rw [z2, factorial_succ, cast_mul, cast_add, cast_one];
 calc (n + 1 : ℝ) * (n + 1 : ℝ) ^ n
 _ ≤ (n + 1 : ℝ) * (3 * (n : ℝ) ^ n) := mlml z1 (by pzt)
 _ ≤ (n + 1 : ℝ) * (3 * ((3 : ℝ) ^ n * (n.factorial : ℝ))) := mlml (mlml ih (by norm_num)) (by pzt)
 _ = (3 : ℝ) ^ (n + 1) * ((n + 1 : ℝ) * (n.factorial : ℝ)) := (by ring) } }
private theorem ch3Pow (n k : ℕ) (hk : 1 ≤ k) : (n.choose k : ℝ) ≤ (3 * (n : ℝ) / k) ^ k := by
 have z0 : (0 : ℝ) < k := cPos' hk; have h1 : (n.choose k * k.factorial : ℝ) ≤ (n : ℝ) ^ k := (by {
 emc (by { rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k }) });
 have h2 := nPowLe3Fac k; have h3 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n.choose k : ℝ) * ((3 : ℝ) ^ k * (k.factorial :
 ℝ)) := mlml h2 (by pzt);
 have h4 : (n.choose k : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) ≤ (3 : ℝ) ^ k * (n : ℝ) ^ k := (by {
 calc (n.choose k : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ))
 _ = (3 : ℝ) ^ k * (n.choose k * k.factorial : ℝ) := (by ring)
 _ ≤ (3 : ℝ) ^ k * (n : ℝ) ^ k := mlml h1 (by pzt) });
 rw [div_pow, le_div_iff₀ (pow_pos z0 k), mul_pow]; exact h3.trans h4
private theorem chAddM {k1 a1 k2 a2 : ℕ} (h1 : k1 ≤ a1) (h2 : k2 ≤ a2) : (k1 + k2).choose k1 ≤ (a1 + a2).choose a1 := by
 have z0 : ∀ d, (k1 + k2).choose k1 ≤ (k1 + d + k2).choose (k1 + d) := fun d => (by {
 induction d with
 | zero => { simp }
 | succ d ih => { refine ih.trans ?_; rw [show k1 + (d + 1) + k2 = (k1 + d + k2) + 1 by omega, show k1 + (d + 1) = (k1
                  + d) + 1 by omega, Nat.choose_succ_succ]; omega } });
 have z1 : (a1 + k2).choose a1 ≤ (a1 + a2).choose a1 := choose_le_choose a1 (by omega); have hst := z0 (a1 - k1);
 rw [show k1 + (a1 - k1) = a1 by omega] at hst; exact hst.trans z1
private theorem clogLe {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) : (clog b n : ℝ) ≤ 1 + log n / log b := by
 have z0 : 1 ≤ clog b n := clog_pos (by omega) (by omega); have z3 : b ^ (clog b n - 1) < n := (by {
 by_contra hge; have hle := (clog_le_iff_le_pow (by omega : 1 < b)).mpr (not_lt.mp hge); omega }); have z1 : (b :
 ℝ) ^ (clog b n - 1) < n := (by emc z3); have z2 : log ((b : ℝ) ^ (clog b n - 1)) < log n := log_lt_log (by pzt) z1;
 rw [log_pow, Nat.cast_sub z0, cast_one] at z2; linarith [(lt_div_iff₀ (log_pos (by emc hb))).mpr z2]
private theorem sScGe (C : Config) : (NB C) ≤ (sSc C) := by
 unfold sortingScale; have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have hm1 : 1 < (pMB C) := (by {
 have : 0 < (MB C) := div_pos (cPos' ((bPos C).trans_le C.block_le)) hB; linarith }); have z0 : ((cM C) :
 ℝ) < (cN C) := Nat.cast_lt.mpr C.memory_lt; have hlt : (pMB C) < (pNB C) := (by {
 linarith [div_lt_div_of_pos_right z0 hB] }); have z1 : 1 ≤ (lNB C) / (lMB C) := (one_le_div (log_pos hm1)).mpr (lLeL
 (by linarith) hlt.le);
 calc (NB C)
 _ ≤ (NB C) * ((lNB C) / (lMB C)) := le_mul_of_one_le_right (by pzt) z1
 _ = (NB C) * (lNB C) / (lMB C) := (by ring)
private theorem cDivRealLe {a b : ℕ} (z0 : 1 ≤ a) (hba : b ≤ a) (hb : 1 ≤ b) (N : ℕ) : ∀ x ≤ N, (cDiv x a : ℝ) ≤ (N :
  ℝ) / b + 1 := fun x hx => by
 have h1 : cDiv x a ≤ x / a + 1 := cDivLeDiv1 (a := x) z0; have h2 : x / a ≤ N / b := (Nat.div_le_div_left hba
 hb).trans (div_le_div_right hx); have hleR : (cDiv x a : ℝ) ≤ (N / b : ℕ) + 1 := (by {
 emc h1.trans (Nat.add_le_add_right h2 1) }); have hB : (0 : ℝ) < b := cPos' hb; have hdiv : ((N / b : ℕ) : ℝ) ≤ (N :
 ℝ) / b := (by { rw [le_div_iff₀ hB]; emc div_mul_le_self N b }); linarith
/-- Upper bound for external-memory comparison sorting (`O((N/B) log(1 + N/B) / log(1 + M/B))`):
there exists `hi > 0` and `N₀` (`hi = 320, N₀ = 4`) such that for every configuration with
`N₀ ≤ C.records` and `2 ≤ C.memory`, `(M/B)`-way merge sort achieves `worst C cost ≤ hi * sortingScale C`. -/
theorem sorting_io_ub : ∃ hi : ℝ, 0 < hi ∧ ∃ N₀ : ℕ, ∀ C : Config, N₀ ≤ (cN C) → 2 ≤ (cM C) → ∃ p cost,
  SortsAtCost C (cmpC C) p cost ∧ worst C cost ≤ hi * (sSc C) := by
 refine ⟨320, by norm_num, 4, fun C hN hM => ?_⟩; have hB : (0 : ℝ) < (cB C) := cPos' (bPos C);
 have z14 : (NB C) ≤ (sSc C) := sScGe C; have hNB1 : (1 : ℝ) ≤ (NB C) := (one_le_div hB).mpr (by {
 emc (C.block_le.trans C.memory_lt.le) }); have hm1 : 1 < (pMB C) := (by {
 have : 0 < (MB C) := div_pos (cPos' (by omega)) hB; linarith }); have z12 : 0 < (lMB C) := log_pos hm1;
 have hmlt : ((cM C) : ℝ) < (cN C) := Nat.cast_lt.mpr C.memory_lt; have hlogN : 0 < (lNB C) := log_pos (by {
 have := div_lt_div_of_pos_right hmlt hB; linarith }); by_cases hM2 : (cM C) = 2; {
 obtain ⟨p, cost, z11, hbd⟩ := sM2Sorts C hM; refine ⟨p, cost, z11, ?_⟩; unfold worst; rw [sup'_le_iff]; intro π _;
 have hc : (cost π : ℝ) ≤ (clog 2 (cN C) : ℝ) * (2 * (cN C)) + 8 * (cN C) := (by emc hbd π); have hclog := clogLe (b :=
 2) (n := (cN C)) (le_refl 2) (by omega); have hB2 : ((cB C) : ℝ) ≤ 2 := (by { emc C.block_le.trans hM2.le });
 have hB1 : (1 : ℝ) ≤ (cB C) := (by { emc Nat.succ_le_of_lt (bPos C) }); have hsqN : ((cN C) : ℝ) ≤ (pNB C) ^ 2 := (by {
 nlinarith [show 0 ≤ ((cN C) : ℝ) ^ 2 / 4 + 1 by pzt]  }: ((cN C) : ℝ) ≤ (1 + ((cN C) : ℝ) / 2) ^ 2).trans (pLePL
 (by pzt) (by { linarith [div_le_div_of_nonneg_left (cast_nonneg (cN C)) hB hB2] }) 2);
 have z3 : log (cN C) ≤ 2 * (lNB C) := (by { simpa [log_pow] using lLeL (cPos' (by omega)) hsqN });
 have hlogM_le : (lMB C) ≤ 2 * log 2 := (by {
 have hMB : (pMB C) ≤ 4 := (by { linarith [div_le_div₀ (by norm_num) (by emc hM2.le : ((cM C) : ℝ) ≤ 2) one_pos hB1] });
 simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] using lLeL (by linarith) hMB }); have hN_le : ((cN C) :
 ℝ) ≤ 2 * (NB C) := (by { rw [mul_div_assoc', le_div_iff₀ hB]; nlinarith });
 have h1_le_rat : 2 ≤ log (cN C) / log 2 := (by {
 rw [le_div_iff₀ (log_pos (by norm_num)), show (2 : ℝ) * log 2 = log ((2 : ℝ) ^ 2) by { rw [log_pow]; norm_num }];
 exact lLeL (by norm_num) (by { emc (by omega : 2 ^ 2 ≤ (cN C)) }) }); have hlog_rat : log (cN C) / log 2 ≤ 4 * ((lNB C)
 / (lMB C)) := (div_le_div₀ (by pzt) z3 (div_pos z12 (by norm_num : (0 : ℝ) < 2)) (by linarith)).trans_eq (by ring);
 have z8 : (clog 2 (cN C) : ℝ) ≤ 6 * ((lNB C) / (lMB C)) := (by linarith); have hm' : (clog 2 (cN C) : ℝ) * (2 *
 (cN C)) ≤ 24 * (sSc C) := (mul_le_mul z8 (by linarith : (2 : ℝ) * (cN C) ≤ 2 * (2 * (NB C))) (by pzt)
 (by pzt)).trans_eq (by { unfold sortingScale; ring }); unfold sortingScale at hm' z14 ⊢; nlinarith }; {
 have hM3 : 3 ≤ (cM C) := (by omega); obtain ⟨p, cost, z11, hbd⟩ := sM3Sorts C hM3; refine ⟨p, cost, z11, ?_⟩;
 unfold worst; rw [sup'_le_iff]; intro π _; have z10 := b3Pos C hM3; have z5 : (0 : ℝ) < (B3 C) := cPos' z10;
 have z16 := k3Ge2 C; let b := (B3 C); let k := (K3 C); let rem := (cN C) - min (cM C) (cN C);
 let R := 1 + cDiv rem (cM C); have z6 : min (cM C) (cN C) = (cM C) := min_eq_left C.memory_lt.le; have hR_le_5 : (R :
 ℝ) ≤ 5 * (NB C) := (by {
 have hcd1 : (cDiv ((cN C) - (cM C)) (cM C) : ℝ) ≤ ((((cN C) - (cM C)) / (cM C) : ℕ) :
 ℝ) + 1 := (by { emc cDivLeDiv1 (a := (cN C) - (cM C)) (b := (cM C)) (by omega) }); have z4 : (0 :
 ℝ) < (cM C) := (by pzt); have hcd2 : ((((cN C) - (cM C)) / (cM C) : ℕ) : ℝ) ≤ ((cN C) : ℝ) / (cM C) - 1 := (by {
 rw [← div_self z4.ne', ← sub_div, ← Nat.cast_sub C.memory_lt.le, le_div_iff₀ z4]; emc div_mul_le_self _ _ });
 have hdivB : ((cN C) : ℝ) / (cM C) ≤ (NB C) := div_le_div_of_nonneg_left (cast_nonneg _) hB (by emc C.block_le);
 dsimp only [R, rem]; rw [z6]; simp only [cast_add, cast_one]; linarith }); have z2 : pM3 C (sM3Init
 C) = cDiv (cM C) (cB C) + cDiv (cM C) (cB C) + 2 * cDiv ((cN C) - (cM C)) (cB C) + 2 * cDiv ((cN C) - (cM C)) (cM C) +
 2 * ((cN C) / b) + 2 * (R + 1) + pBud k b (cN C) R + 2 * cDiv (cN C) (cB C) := (by {
 simp [pM3, sM3Init, z6, R, rem, b, k] }); have h5b : ((cB C) : ℝ) ≤ 5 * (b : ℝ) := (by emc bLe5b3 C hM3);
 have hCB : ((cN C) : ℝ) = (NB C) * ((cB C) : ℝ) := (div_mul_cancel₀ _ hB.ne').symm;
 have z17 : ((cN C) : ℝ) / b ≤ 5 * (NB C) := (div_le_iff₀ z5).mpr ((hCB ▸ mlml h5b (by pzt)).trans_eq (by ring));
 have z1 : (pMB C) ≤ (k : ℝ) ^ 3 := (by {
 dsimp only [k]; unfold m3Fan; split_ifs with hlt;
 { have h3 : (MB C) < 3 := (div_lt_iff₀ hB).mpr (by emc hlt); norm_num; linarith }; {
 have z15 : (MB C) < ((cM C) / (cB C) : ℕ) + 1 := (div_lt_iff₀ hB).mpr (by {
 emc (by { nlinarith [div_add_mod (cM C) (cB C), mod_lt (cM C) (bPos C)]  }: (cM C) < ((cM C) / (cB C) + 1) *
 (cB C)) }); have hq : 3 ≤ (cM C) / (cB C) := (le_div_iff_mul_le (bPos C)).mpr (by omega); set q := (cM C) / (cB C) - 1;
 have hqR : (2 : ℝ) ≤ q := (by emc (by omega : 2 ≤ q)); have h1q : (pMB C) < (q : ℝ) + 3 := (by {
 rw [show ((cM C) / (cB C) : ℕ) = q + 1 by omega, cast_add, cast_one] at z15; linarith }); linarith [show (q : ℝ) + 3 ≤
 (q : ℝ) ^ 3 by { nlinarith [sq_nonneg ((q : ℝ) - 2)] }] } }); have z0 : (clog k R : ℝ) ≤ 1 + 9 * ((lNB C) /
 (lMB C)) := (by {
 by_cases hR2 : R < 2; { simp [show R = 1 by { dsimp [R] at *; omega }]; pzt }; {
 have hc1 := clogLe (b := k) (n := R) z16 (by omega); have z13 : 0 < log k := log_pos (by emc z16); have z9 : (R :
 ℝ) ≤ (pNB C) ^ 3 := (by {
 have : 0 ≤ (NB C) := (by pzt); nlinarith [show (pNB C) ^ 3 = 1 + 3 * (NB C) + 3 * (NB C) ^ 2 + (NB C) ^ 3 by ring] });
 have h1 := lLeL (cPos' (by { dsimp [R]; omega })) z9; have h2 := lLeL (by linarith) z1; rw [log_pow] at h1 h2;
 norm_num at h1 h2; have hrat : log (R : ℝ) / log (k : ℝ) ≤ 9 * ((lNB C) / (lMB C)) := (by {
 have hd1 : log (R : ℝ) / log (k : ℝ) ≤ (3 * (lNB C)) / log (k : ℝ) := div_le_div_of_nonneg_right h1 z13.le;
 have hd2 : (3 * (lNB C)) / log (k : ℝ) ≤ (3 * (lNB C)) / ((lMB C) / 3) := div_le_div_of_nonneg_left (by pzt) (div_pos
 z12 (by norm_num : (0 : ℝ) < 3)) (by linarith); exact (hd1.trans hd2).trans_eq (by ring) }); linarith } });
 have hcdN := cDivRealLe (bPos C) (le_refl (cB C)) (bPos C) (cN C) (cN C) (le_refl _);
 have hcdM := cDivRealLe (bPos C) (le_refl (cB C)) (bPos C) (cN C) (cM C) C.memory_lt.le;
 have hcdRemB := cDivRealLe (bPos C) (le_refl (cB C)) (bPos C) (cN C) ((cN C) - (cM C)) (by omega);
 have hcdRemM := cDivRealLe (by omega) C.block_le (bPos C) (cN C) ((cN C) - (cM C)) (by omega); have hNdivb : (((cN C) /
 b : ℕ) : ℝ) ≤ 5 * (NB C) := ((le_div_iff₀ z5).mpr (by { emc div_mul_le_self (cN C) b })).trans z17; have z7 : ((2 *
 (cN C) / b : ℕ) : ℝ) ≤ 10 * (NB C) := (by {
 have hdiv_r : ((2 * (cN C) / b : ℕ) : ℝ) ≤ 2 * (((cN C) : ℝ) / b) := (by {
 rw [show 2 * (((cN C) : ℝ) / b) = ((2 * (cN C) : ℕ) : ℝ) / b by { push_cast; ring }]; exact (le_div_iff₀ z5).mpr (by {
 emc div_mul_le_self (2 * (cN C)) b }) }); linarith [z17] }); have hpbR : (pBud k b (cN C) R : ℝ) ≤ (clog k R : ℝ) * ((2
 * (cN C) / b : ℕ) : ℝ) + 6 * R := (by { emc pBudLe k b (cN C) z16 R (by { dsimp [R]; omega }) });
 have hlog_mul_NB : (clog k R : ℝ) * ((2 * (cN C) / b : ℕ) : ℝ) ≤ 100 * (sSc C) := (by {
 have h1 := mul_le_mul z0 z7 (by pzt) (by pzt); have h2 : (1 + 9 * ((lNB C) / (lMB C))) * (10 *
 (NB C)) = 10 * (NB C) + 90 * (sSc C) := (by { unfold sortingScale; ring }); nlinarith }); have z18 : (pM3 C (sM3Init C)
 : ℝ) ≤ 320 * (sSc C) := (by { rw [z2]; push_cast; linarith });
 exact (by emc hbd π : (cost π : ℝ) ≤ pM3 C (sM3Init C)).trans z18 }
/-! ## Section 3: Comparison & Rank-Aware Permuting Lower Bounds (`sorting_io_bounds`) -/
private def HBlock (C : Config) (g : (PermR C)) : Prop := ∀ i : (FR C), (g i).val / (cB C) = i.val / (cB C)
private def S0Block (C : Config) (π : (PermR C)) : Prop := ∀ i j : (FR C), i.val / (cB C) = j.val / (cB C) → i <
  j → π i < π j
private theorem rtZeroId {C : Config} {π : (PermR C)} {Obs : Type*} {obs : ((FM C) → Option
  (FR C)) → Obs} {p : Policy C Obs} {cost : (PermR C) → ℕ} (hs : SortsAtCost C obs p cost) (hc0 : cost π = 0) : π =
  1 := by
 obtain ⟨fuel, t, z1, _, z0⟩ := hs π; rw [hc0] at z1; have hd := (execute_legal obs p fuel z1).disk_eq_of_zero; ext i;
 simp only [Perm.coe_one, id_eq]; have h2 := z0 i; have h3 : (file C π).disk i.val = some (π
 i) := (by simp [file, i.isLt]); rw [hd, h3] at h2; exact cVal (oInj h2)
private theorem smNAvgLb {Obs : Type*} (C : Config) (obs : ((FM C) → Option (FR C)) → Obs) (p : Policy C Obs) (z8 :
  (PermR C) → ℕ) (hs : SortsAtCost C obs p z8) (hN : 16 ≤ (cN C)) (_hM : 2 ≤ (cM C)) (hlt : (cN C) < 32 * (cB C)) : (1 /
  400 : ℝ) * (sSc C) ≤ average C z8 := by
 have z5 : ∀ π : (PermR C), π ≠ 1 → 1 ≤ z8 π := fun π hne => (by { by_contra h0; exact hne (rtZeroId hs (by omega)) });
 have hcard : 2 ≤ Fintype.card (PermR C) := (by {
 rw [card_perm, card_fin]; exact Nat.le_trans (by norm_num) (Nat.factorial_le (by omega : 2 ≤ (cN C))) });
 have z7 : Fintype.card (PermR C) ≤ 2 * ∑ π : (PermR C), z8 π := (by {
 have z3 : ∑ _π ∈ univ.erase (1 : (PermR C)), 1 ≤ ∑ π : (PermR C), z8 π := (sum_le_sum fun π hπ => z5 π
 (Finset.ne_of_mem_erase hπ)).trans (sum_le_univ_sum_of_nonneg fun _ => nZl _); rw [sum_const,
 Finset.card_erase_of_mem (mUv _), card_univ, smul_eq_mul, mul_one] at z3; omega }); have havg : (1 / 2 :
 ℝ) ≤ average C z8 := (by {
 unfold average; rw [le_div_iff₀ (cPos' (by omega : 0 < Fintype.card (PermR C)))]; have hsumR : (Fintype.card (PermR C)
 : ℝ) ≤ 2 * ∑ π, (z8 π : ℝ) := (by emc z7); linarith }); have hS_lt : (sSc C) ≤ 192 := (by {
 unfold sortingScale; have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have hNB : (NB C) < 32 := (div_lt_iff₀
 hB).mpr (by emc hlt); have hM_ge : 1 ≤ (MB C) := (one_le_div hB).mpr (by emc C.block_le); have z4 : (0 :
 ℝ) < log 2 := log_pos (by norm_num); have z2 : log 2 ≤ (lMB C) := lLeL (by norm_num) (by linarith); have z0 : (0 :
 ℝ) < (pNB C) := (by pzt); have z1 : (lNB C) ≤ 6 * log 2 := (by {
 simpa [log_pow] using lLeL z0 (by linarith : (pNB C) ≤ (2 : ℝ) ^ 6) }); have z6 := div_le_div₀ (by pzt) (mul_le_mul
 hNB.le z1 (lNn (by { linarith [div_nonneg (cast_nonneg (cN C)) hB.le] })) (by pzt)) z4 z2; exact z6.trans_eq (by {
 field_simp; norm_num }) }); linarith
private theorem chMulCh {r1 a1 r2 a2 : ℕ} : r1.choose a1 * r2.choose a2 ≤ (r1 + r2).choose (a1 + a2) := by
 induction r2 generalizing a2 with
 | zero => { cases a2 <;> simp } | succ r2 ih => {
 cases a2 with
 | zero => { simp only [choose_zero_right, mul_one, nAdd0]; exact choose_le_choose a1 (by omega) }
 | succ a2 => { rw [Nat.choose_succ_succ r2 a2, mul_add, show r1 + (r2 + 1) = (r1 + r2) + 1 by omega, show a1 + (a2 +
                1) = (a1 + a2) + 1 by omega, Nat.choose_succ_succ (r1 + r2) (a1 + a2)]; exact Nat.add_le_add ih ih } }
private theorem ch2Pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
 have hk : k ∈ range (n + 1) ∨ n < k := le_or_gt k n |>.imp Finset.mem_range_succ_iff.mpr id; rcases hk with hmem | hgt;
 {
 exact (Finset.single_le_sum (f := fun j => n.choose j) (fun _ _ => nZl _) hmem).trans (by {
 rw [Nat.sum_range_choose] }) }; { rw [Nat.choose_eq_zero_of_lt hgt]; exact nZl _ }
private theorem prodChLe {β : Type*} [DecidableEq β] (G : Finset β) (r a : β → ℕ) : ∏ g ∈ G, (r g).choose (a g) ≤ (∑ g ∈
  G, r g).choose (∑ g ∈ G, a g) := by classical {
 induction G using Finset.induction with
 | empty => { simp }
 | @insert g G hg ih => { rw [prod_insert hg, sum_insert hg, sum_insert hg]; exact (nMML _ ih).trans chMulCh } }
private theorem multLe {β : Type*} [DecidableEq β] (G : Finset β) (k a : β → ℕ) (hle : ∀ g ∈ G, k g ≤ a g) : (∑ g ∈ G, k
  g).factorial * ∏ g ∈ G, (a g).factorial ≤ (∑ g ∈ G, a g).factorial * ∏ g ∈ G, (k g).factorial := by classical {
 induction G using Finset.induction with
 | empty => { simp } | @insert g G hg ih => {
 rw [sum_insert hg, sum_insert hg, prod_insert hg, prod_insert hg]; have hgg : k g ≤ a g := hle g (mem_insert_self _ _);
 have z0 : ∑ h ∈ G, k h ≤ ∑ h ∈ G, a h := sum_le_sum fun h hh => hle h (mem_insert_of_mem hh);
 have hih := ih fun h hh => hle h (mem_insert_of_mem hh); set K := ∑ h ∈ G, k h; set A := ∑ h ∈ G, a h;
 have z4 : (k g + K).factorial * ((a g).factorial * A.factorial) ≤ (a g + A).factorial * ((k g).factorial *
 K.factorial) := (by {
 have z2 := choose_mul_factorial_mul_factorial (Nat.le_add_right (k g) K);
 have z1 := choose_mul_factorial_mul_factorial (Nat.le_add_right (a g) A); rw [add_sub_cancel_left] at z2 z1;
 calc (k g + K).factorial * ((a g).factorial * A.factorial)
 _ = (k g + K).choose (k g) * ((k g).factorial * K.factorial * (a g).factorial * A.factorial) := (by {
   rw [← z2]; ring })
 _ ≤ (a g + A).choose (a g) * ((k g).factorial * K.factorial * (a g).factorial * A.factorial) := nMMR _ (chAddM hgg z0)
 _ = (a g + A).factorial * ((k g).factorial * K.factorial) := (by { rw [← z1]; ring }) });
 have z3 : (k g + K).factorial * ((a g).factorial * ∏ h ∈ G, (a h).factorial) * (K.factorial * A.factorial) ≤ ((a g +
 A).factorial * ((k g).factorial * ∏ h ∈ G, (k h).factorial)) * (K.factorial * A.factorial) := (by {
 calc (k g + K).factorial * ((a g).factorial * ∏ h ∈ G, (a h).factorial) * (K.factorial * A.factorial)
 _ = (k g + K).factorial * ((a g).factorial * A.factorial) * (K.factorial * ∏ h ∈ G, (a h).factorial) := (by { ring })
 _ ≤ ((a g + A).factorial * ((k g).factorial * K.factorial)) * (A.factorial * ∏ h ∈ G, (k h).factorial) :=
   Nat.mul_le_mul z4 hih
 _ = ((a g + A).factorial * ((k g).factorial * ∏ h ∈ G, (k h).factorial)) * (K.factorial * A.factorial) := (by ring) });
 exact Nat.le_of_mul_le_mul_right z3 (Nat.mul_pos (factorial_pos K) (factorial_pos A)) } }
private def bAsgn (C : Config) (π : (PermR C)) (x : (FR C)) : ℕ := (π⁻¹ x).val / (cB C)
private def bList (C : Config) (f : (FR C) → ℕ) (b : ℕ) : List (FR C) := (finR C).filter (fun x => decide (f x = b))
private theorem bLEq (C : Config) (π : (PermR C)) (b : ℕ) : (bList C (bAsgn C π) b).length = (univ.filter (fun j :
  (FR C) => j.val / (cB C) = b)).card := by
 unfold bList bAsgn; have z0 : ((finR C).filter fun x => decide ((π⁻¹ x).val / (cB C) = b)).Nodup := (nodup_finRange
 _).filter _; rw [← List.toFinset_card_of_nodup z0]; have z1 : ((finR C).filter (fun x => decide ((π⁻¹ x).val / (cB C) =
 b))).toFinset = univ.filter (fun x : (FR C) => (π⁻¹ x).val / (cB C) = b) := (by { ext x; simp }); rw [z1];
 exact card_bij (fun x _ => π⁻¹ x) (fun x hx => by simpa using hx) (fun _ _ _ _ h => π.symm.injective h) (fun j hj => ⟨π
 j, by simpa using hj, by simp⟩)
private theorem bLLt (C : Config) (π : (PermR C)) (i : (FR C)) : i.val % (cB C) < (bList C (bAsgn C π) (i.val /
  (cB C))).length := by
 rw [bLEq]; have z1 : ((range (i.val % (cB C) + 1)).image (fun o => (cB C) * (i.val / (cB C)) + o)) ⊆ (univ.filter (fun
 j : (FR C) => j.val / (cB C) = i.val / (cB C))).image Fin.val := (by {
 intro d hd; simp only [mem_image, mem_range] at hd; rcases hd with ⟨o, ho, rfl⟩; have hlt : (cB C) * (i.val /
 (cB C)) + o < (cN C) := (by { have := div_add_mod i.val (cB C); have := i.isLt; omega }); rw [mem_image];
 refine ⟨⟨(cB C) * (i.val / (cB C)) + o, hlt⟩, mfmpr ⟨mUv _, ?_⟩, rfl⟩; change ((cB C) * (i.val / (cB C)) +
 o) / (cB C) = i.val / (cB C); have hm := mod_lt i.val (bPos C); rw [Nat.add_comm ((cB C) * (i.val / (cB C))) o,
 add_mul_div_left _ _ (bPos C), div_eq_of_lt (by omega), nZAdd] }); have z0 := (cLeC z1).trans card_image_le;
 rw [card_image_of_injective _ (fun _ _ h => by omega), card_range] at z0; omega
private noncomputable def sBF (C : Config) (π : (PermR C)) (i : (FR C)) : (FR C) := (bList C (bAsgn C π) (i.val /
  (cB C)))[i.val % (cB C)]'(bLLt C π i)
private theorem sBFInj (C : Config) (π : (PermR C)) : Function.Injective (sBF C π) := by
 intro i j h; have hb : ∀ k : (FR C), bAsgn C π (sBF C π k) = k.val / (cB C) := fun k =>
 of_decide_eq_true (List.mem_filter.mp (getElem_mem (bLLt C π k))).2;
 have z1 : i.val / (cB C) = j.val / (cB C) := (by rw [← hb i, h, hb j]); have z0 : (bList C (bAsgn C π) (i.val /
 (cB C))).Nodup := (nodup_finRange _).filter _; have z3 : (bList C (bAsgn C π) (i.val / (cB C)))[i.val % (cB C)]'(bLLt C
 π i) = (bList C (bAsgn C π) (i.val / (cB C)))[j.val % (cB C)]'(by { rw [z1]; exact bLLt C π j }) := (by {
 simpa [sBF, z1] using h }); have z2 : i.val % (cB C) = j.val % (cB C) := (z0.getElem_inj_iff (hi := bLLt C π i)
 (hj := by { rw [z1]; exact bLLt C π j })).mp z3; have d1 := div_add_mod i.val (cB C);
 have d2 := div_add_mod j.val (cB C); exact Fin.ext (by rw [← d1, ← d2, z1, z2])
private noncomputable def sBP (C : Config) (π : (PermR C)) : (PermR C) := ofBijective (sBF C
  π) ((bijective_iff_injective_and_card _).mpr ⟨sBFInj C π, rfl⟩)
private theorem sBPMemS0 (C : Config) (π : (PermR C)) : S0Block C (sBP C π) := by
 intro i j hdiv hlt; have z0 : i.val % (cB C) < j.val % (cB C) := (by {
 have d1 := div_add_mod i.val (cB C); have d2 := div_add_mod j.val (cB C); have h1 : i.val < j.val := hlt; rw [← d1,
 ← d2, hdiv] at h1; omega }); have hpw : (bList C (bAsgn C π) (i.val / (cB C))).Pairwise (· < ·) := (by {
 apply List.Pairwise.filter; rw [pairwise_iff_getElem]; intro _ _ _ _ hab; simpa using hab }); simpa [sBP, sBF,
 hdiv] using pairwise_iff_getElem.mp hpw (i.val % (cB C)) (j.val % (cB C)) (bLLt C π i) (by {
 rw [hdiv]; exact bLLt C π j }) z0
private theorem bASBP (C : Config) (π : (PermR C)) : bAsgn C (sBP C π) = bAsgn C π := by
 ext x; set j := (sBP C π)⁻¹ x; have hx : sBP C π j = x := apply_symm_apply _ x;
 have hm := of_decide_eq_true (List.mem_filter.mp (getElem_mem (bLLt C π j))).2; change bAsgn C π (sBF C π j) =
 j.val / (cB C) at hm; rw [show sBF C π j = sBP C π j from rfl, hx] at hm; exact hm.symm
private theorem sBPCgr (C : Config) {π₁ π₂ : (PermR C)} (h : bAsgn C π₁ = bAsgn C π₂) : sBP C π₁ = sBP C π₂ := by
 ext i; simp [sBP, sBF, h]
private theorem facHBlk (C : Config) (π : (PermR C)) : HBlock C ((sBP C π)⁻¹ * π) := fun i => by
 have heq : bAsgn C (sBP C π) (π i) = bAsgn C π (π i) := congrFun (bASBP C π) (π i); simpa [bAsgn,
 Perm.mul_apply] using heq
private theorem S0Coset (C : Config) : letI := Classical.decPred (HBlock C); let S0 := univ.image (sBP C);
  let H := univ.filter (fun g : (PermR C) => HBlock C g); Set.InjOn (fun x : (PermR C) × (PermR C) => x.1 * x.2) (S0 ×ˢ
  H : Finset _) ∧ univ ⊆ (S0 ×ˢ H).image (fun x => x.1 * x.2) ∧ (∀ π₀ ∈ S0, S0Block C π₀) := by classical {
 refine ⟨?_, ?_, fun π₀ h => ?_⟩; {
 intro ⟨π₁, g₁⟩ h1 ⟨π₂, g₂⟩ h2 heq; simp only [coe_product, Set.mem_prod, mem_coe, mem_image, mUv, true_and,
 mem_filter] at h1 h2; obtain ⟨⟨p₁, rfl⟩, hg₁⟩ := h1; obtain ⟨⟨p₂, rfl⟩, hg₂⟩ := h2;
 have hba : bAsgn C p₁ = bAsgn C p₂ := (by {
 have z0 : ∀ p g, HBlock C g → ∀ x, bAsgn C (sBP C p * g) x = bAsgn C p x := fun p g hg x => (by {
 have z1 : g ((sBP C p * g)⁻¹ x) = (sBP C p)⁻¹ x := (by { simp [Perm.mul_apply, mul_inv_rev] }); change ((sBP C p * g)⁻¹
 x).val / (cB C) = bAsgn C p x; rw [← congrFun (bASBP C p) x]; simp only [bAsgn]; rw [← z1]; exact (hg _).symm });
 ext x; dsimp only at heq; rw [← z0 p₁ g₁ hg₁ x, ← z0 p₂ g₂ hg₂ x, heq] }); have hsp := sBPCgr C hba; rw [hsp] at heq ⊢;
 exact Prod.ext rfl (mul_left_cancel heq) }; {
 intro π _; exact mImpr ⟨(sBP C π, (sBP C π)⁻¹ * π), mem_product.mpr ⟨mImpr ⟨π, mUv _, rfl⟩, mfmpr ⟨mUv _, facHBlk C
 π⟩⟩, by simp⟩ }; { obtain ⟨p, _, rfl⟩ := mImp h; exact sBPMemS0 C p } }
private theorem S0CardGe (C : Config) : (((cN C) : ℝ) / (3 * (cB C))) ^ (cN C) ≤ ((univ.image (sBP C)).card :
  ℝ) := by classical {
 let S0 := univ.image (sBP C); let H := univ.filter (fun g : (PermR C) => HBlock C g); obtain ⟨z6, z2, _⟩ := S0Coset C;
 have z0 : Fintype.card (PermR C) ≤ S0.card * H.card := (cLeC z2).trans ((card_image_of_injOn z6).trans (card_product S0
 H)).le; have z3 : H.card ≤ (cB C) ^ (cN C) := (by {
 have z5 : Set.InjOn (fun (g : (PermR C)) (i : (FR C)) => (⟨(g i).val % (cB C), mod_lt _ (bPos C)⟩ : Fin (cB C))) (H :
 Set _) := fun g₁ hg₁ g₂ hg₂ h => (by {
 simp only [Finset.coe_filter, mUv, true_and, Set.mem_ofPred_eq, H] at hg₁ hg₂; ext i; have hd := congrArg (fun f => (f
 i).val) h; dsimp only at hd; rw [← div_add_mod (g₁ i).val (cB C), ← div_add_mod (g₂ i).val (cB C), hg₁ i, hg₂ i,
 hd] }); exact (card_image_of_injOn z5).symm.le.trans ((card_le_univ _).trans (by simp [card_fin])) });
 have z4 : ((cN C).factorial : ℝ) ≤ (S0.card : ℝ) * ((cB C) : ℝ) ^ (cN C) := (by {
 have h1 := z0.trans (nMML _ z3); rw [card_perm, card_fin] at h1; emc h1 }); have z1 : (0 : ℝ) < (3 * ((cB C) :
 ℝ)) ^ (cN C) := (by { have := (bPos C); pzt }); rw [div_pow, div_le_iff₀ z1]; exact ((nPowLe3Fac (cN C)).trans (mlml z4
 (by pzt))).trans_eq (by ring) }
/-! ### Block-Equivalence Potential (`mF` & `φB`) -/
private def mSt {C : Config} {α β : Type*} (f : α → β) (s : Stores C α) : Stores C β := ⟨fun j => (s.ram j).map f, fun d
  => (s.disk d).map f⟩
private theorem mStPerf {C : Config} {α β : Type*} (f : α → β) (a : Action C) (s : Stores C α) : mSt f (a.perform s) =
  a.perform (mSt f s) := by cases a with
 | rearrange src => { simp only [mSt, Action.perform]; congr 1; funext j; cases src j <;> rfl }
 | input w erase => {
 simp only [mSt, Action.perform]; congr 1; {
 funext j; by_cases hj : ∃ i, w.ram i = j; { obtain ⟨i, rfl⟩ := hj; simp [w.ram.injective.extend_apply] };
 { rw [extAp _ _ _ hj, extAp _ _ _ hj] } }; {
 funext d; by_cases hd : ∃ i, w.address i = d;
 { obtain ⟨i, rfl⟩ := hd; simp only [w.address_injective.extend_apply]; cases erase <;> simp };
 { rw [extAp _ _ _ hd, extAp _ _ _ hd] } } }
 | output w erase => {
 simp only [mSt, Action.perform]; congr 1; {
 funext j; by_cases hj : ∃ i, w.ram i = j;
 { obtain ⟨i, rfl⟩ := hj; simp only [w.ram.injective.extend_apply]; cases erase <;> simp };
 { rw [extAp _ _ _ hj, extAp _ _ _ hj] } }; {
 funext d; by_cases hd : ∃ i, w.address i = d; { obtain ⟨i, rfl⟩ := hd; simp [w.address_injective.extend_apply] };
 { rw [extAp _ _ _ hd, extAp _ _ _ hd] } } }
private def bSlots {α : Type*} (B : ℕ) (disk : ℕ → Option α) (b : ℕ) : Finset ℕ := ((range B).image (fun o => b * B +
  o)).filter (fun d => (disk d).isSome)
private theorem mBSlots {α : Type*} {B : ℕ} (hB : 1 ≤ B) (disk : ℕ → Option α) (b d : ℕ) : d ∈ bSlots B disk b ↔ d / B =
  b ∧ (disk d).isSome := by
 simp only [bSlots, mem_filter, mem_image, mem_range]; constructor; {
 rintro ⟨⟨o, ho, rfl⟩, hs⟩; refine ⟨?_, hs⟩; rw [Nat.add_comm (b * B) o, Nat.add_mul_div_right _ _ hB, div_eq_of_lt ho,
 nZAdd] }; { rintro ⟨rfl, hs⟩; exact ⟨⟨d % B, mod_lt d hB, by { simpa [mul_comm] using div_add_mod d B }⟩, hs⟩ }
private theorem bSlotsCard {α : Type*} (B : ℕ) (disk : ℕ → Option α) (b : ℕ) : (bSlots B disk b).card ≤ B :=
  (card_filter_le _ _).trans (card_image_le.trans (by simp))
private def wA {C : Config} (w : Window C) : Finset ℕ := univ.image w.address
private theorem wADiv {C : Config} (w : Window C) {d : ℕ} (hd : d ∈ wA w) : d / (cB C) = w.base / (cB C) ∨ d / (cB C) =
  w.base / (cB C) + 1 := by
 simp only [wA, mem_image, mUv, true_and] at hd; rcases hd with ⟨i, rfl⟩; have hm := Window.address_mem w i;
 have h1 : w.base / (cB C) ≤ w.address i / (cB C) := div_le_div_right hm.1; have h2 : w.address i / (cB C) ≤ (w.base +
 (cB C)) / (cB C) := div_le_div_right hm.2.le; have h3 : (w.base + (cB C)) / (cB C) = w.base / (cB C) + 1 := (by {
 rw [show w.base + (cB C) = w.base + 1 * (cB C) by ring, Nat.add_mul_div_right _ _ (bPos C)] }); omega
private theorem prodFibDvd {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) : (∏ y ∈ S.image f, (S.filter (fun x
  => f x = y)).card.factorial) ∣ S.card.factorial := by classical {
 have z2 : ∀ T : Finset β, (∏ y ∈ T, (S.filter (fun x => f x = y)).card.factorial) ∣ (S.filter (fun x => f x ∈
 T)).card.factorial := fun T => (by {
 induction T using Finset.induction with
 | empty => { simp }
 | @insert y T hy ih => { rw [prod_insert hy]; have z1 : Disjoint (S.filter fun x => f x = y) (S.filter fun x => f x ∈
                          T) := disjoint_filter.mpr fun _ _ hxy hxT => hy (hxy ▸ hxT); have z0 : S.filter (fun x => f x
                          ∈ insert y T) = (S.filter fun x => f x = y) ∪ (S.filter fun x => f x ∈ T) := (by {
                          ext x; simp [mem_insert]; tauto }); rw [z0, card_union_of_disjoint z1];
                          exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _) }
 });
 have z3 : S.filter (fun x => f x ∈ S.image f) = S := filter_true_of_mem fun x hx => mIof f hx; have hg := z2 (S.image
 f); rwa [z3] at hg }
private noncomputable def fProd (S : Finset ℕ) (gen : ℕ → ℕ) : ℝ := ∏ g ∈ S.image gen, ((S.filter fun d => gen d =
  g).card.factorial : ℝ)
private theorem fPPos (S : Finset ℕ) (gen : ℕ → ℕ) : 0 < fProd S gen := Finset.prod_pos fun _ _ => cPos' (factorial_pos
  _)
private theorem fPSup {S : Finset ℕ} {gen : ℕ → ℕ} {G : Finset ℕ} (z0 : S.image gen ⊆ G) : ∏ g ∈ G, ((S.filter fun d =>
  gen d = g).card.factorial : ℝ) = fProd S gen := by
 rw [← prod_sdiff z0, prod_eq_one, one_mul]; rfl; intro g hg; have he : S.filter (fun d => gen d =
 g) = ∅ := filter_eq_empty_iff.mpr fun d hd heq => (mSmp hg).2 (mImpr ⟨d, hd, heq⟩); simp [he]
private theorem sumFiltCard (S : Finset ℕ) (gen : ℕ → ℕ) {G : Finset ℕ} (z0 : S.image gen ⊆ G) : ∑ g ∈ G, (S.filter fun
  d => gen d = g).card = S.card := by
 rw [← Finset.card_biUnion (fun _ _ _ _ hab => disjoint_filter.mpr fun _ _ ha hb => hab (ha.symm.trans hb))]; congr 1;
 ext d; simp only [mem_biUnion, mem_filter]; exact ⟨fun ⟨_, _, hd, _⟩ => hd, fun hd => ⟨gen d, z0 (mIof gen hd), hd,
 rfl⟩⟩
private noncomputable def mF (S : Finset ℕ) (gen : ℕ → ℕ) : ℝ := (S.card.factorial : ℝ) / fProd S gen
private theorem le1mF (S : Finset ℕ) (gen : ℕ → ℕ) : 1 ≤ mF S gen := by
 unfold mF; rw [one_le_div (fPPos S gen)]; have h1 : (∏ y ∈ S.image gen, (S.filter fun x => gen x =
 y).card.factorial) ≤ S.card.factorial := Nat.le_of_dvd (factorial_pos _) (prodFibDvd S gen); have h2 : ((∏ y ∈ S.image
 gen, (S.filter fun x => gen x = y).card.factorial : ℕ) : ℝ) ≤ S.card.factorial := (by { emc h1 }); simpa [fProd,
 cast_prod] using h2
private theorem mFCgr {S₁ S₂ : Finset ℕ} {g₁ g₂ : ℕ → ℕ} (hS : S₁ = S₂) (hg : ∀ d ∈ S₁, g₁ d = g₂ d) : mF S₁ g₁ =
  mF S₂ g₂ := by
 subst hS; unfold mF fProd; rw [image_congr hg]; congr 1; refine prod_congr rfl fun g _ => ?_; congr 1; congr 1;
 exact congrArg Finset.card (filter_congr fun d hd => by rw [hg d hd])
private theorem mFSub {K S : Finset ℕ} (gen : ℕ → ℕ) (hKS : K ⊆ S) : mF K gen ≤ mF S gen := by classical {
 unfold mF; rw [div_le_div_iff₀ (fPPos K gen) (fPPos S gen)]; rw [← fPSup (image_subset_image hKS : K.image gen ⊆
 S.image gen), ← fPSup (le_refl _)]; have z0 := multLe (S.image gen) (fun g => (K.filter fun d => gen d = g).card) (fun
 g => (S.filter fun d => gen d = g).card) (fun g _ => cLeC (filter_subset_filter _ hKS));
 rw [sumFiltCard K gen (image_subset_image hKS), sumFiltCard S gen (le_refl _)] at z0; simpa [fProd,
 cast_prod] using (by emc z0 : (K.card.factorial : ℝ) * ∏ g ∈ S.image gen, ((S.filter fun d => gen d = g).card.factorial
 : ℝ) ≤ (S.card.factorial : ℝ) * ∏ g ∈ S.image gen, ((K.filter fun d => gen d = g).card.factorial : ℝ)) }
private theorem mFDisj {K W S : Finset ℕ} (gen : ℕ → ℕ) (z7 : Disjoint K W) (hKW : K ∪ W = S) : mF W gen * mF K gen ≤
  mF S gen := by classical {
 have z2 := fPPos S gen; have z3 := fPPos K gen; have z4 := fPPos W gen; have hKS : K ⊆ S := hKW ▸ subset_union_left;
 have hWS : W ⊆ S := hKW ▸ subset_union_right; have z6 : ∏ g ∈ S.image gen, ((S.filter fun d => gen d =
 g).card).choose ((W.filter fun d => gen d = g).card) ≤ S.card.choose W.card := (by {
 simpa [sumFiltCard S gen (le_refl _), sumFiltCard W gen (image_subset_image hWS)] using prodChLe (S.image gen) (fun g
 => (S.filter fun d => gen d = g).card) (fun g => (W.filter fun d => gen d = g).card) });
 have z0 : fProd S gen = fProd K gen * fProd W gen * ∏ g ∈ S.image gen, (((S.filter fun d => gen d = g).card).choose
 ((W.filter fun d => gen d = g).card) : ℝ) := (by {
 rw [fProd, ← fPSup (image_subset_image hKS), ← fPSup (image_subset_image hWS), ← prod_mul_distrib, ← prod_mul_distrib];
 refine prod_congr rfl fun g _ => ?_; have z1 : (K.filter fun d => gen d = g).card + (W.filter fun d => gen d =
 g).card = (S.filter fun d => gen d = g).card := (by {
 rw [← card_union_of_disjoint (disjoint_left.mpr fun x hx hy => disjoint_left.mp z7 (mfmp hx).1 (mfmp hy).1)]; congr 1;
 ext d; simp [← hKW]; tauto }); have hid := choose_mul_factorial_mul_factorial (show (W.filter fun d => gen d = g).card
 ≤ (S.filter fun d => gen d = g).card from cLeC (filter_subset_filter _ hWS)); rw [← z1, add_sub_cancel_right] at hid;
 emc (by { rw [← z1, ← hid]; ring  }: (S.filter fun d => gen d = g).card.factorial = (K.filter fun d => gen d =
 g).card.factorial * (W.filter fun d => gen d = g).card.factorial * (S.filter fun d => gen d = g).card.choose (W.filter
 fun d => gen d = g).card) });
 have z8 := choose_mul_factorial_mul_factorial (cLeC hWS); rw [show S.card - W.card =
 K.card by { have := card_union_of_disjoint z7; rw [hKW] at this; omega }] at z8; unfold mF; rw [div_mul_div_comm,
 div_le_iff₀ (mul_pos z4 z3), div_mul_eq_mul_div, le_div_iff₀ z2, z0]; have z5 : (S.card.factorial : ℝ) = (S.card.choose
 W.card : ℝ) * W.card.factorial * K.card.factorial := (by emc z8.symm); exact (mlml (mlml
 (by emc z6 : _ ≤ (S.card.choose W.card : ℝ)) (by pzt)) (by pzt)).trans_eq (by { rw [z5]; ring }) }
private theorem fPUC {K W S : Finset ℕ} {gen gen' : ℕ → ℕ} {nG : ℕ} (_hdisj : Disjoint K W) (hKW : K ∪ W = S) (z4 : ∀ d
  ∈ K, gen d < nG) (hK : ∀ d ∈ K, gen' d = gen d) (hW : ∀ d ∈ W, gen' d = nG) : fProd S gen' = (W.card.factorial : ℝ) *
  fProd K gen := by classical {
 unfold fProd; have z1 : nG ∉ K.image gen := fun h => (by {
 obtain ⟨d, hd, hdg⟩ := mImp h; exact lt_irrefl _ (hdg ▸ z4 d hd) });
 have z3 : ∀ g ∈ K.image gen, S.filter (fun d => gen' d = g) = K.filter (fun d => gen d = g) := fun g hg => (by {
 ext d; simp only [mem_filter]; constructor; {
 rintro ⟨hdS, hgd⟩; rw [← hKW, mem_union] at hdS;
 rcases hdS with hdK | hdW; { exact ⟨hdK, hK d hdK ▸ hgd⟩ }; { exfalso; rw [hW d hdW] at hgd; exact z1 (hgd ▸ hg) } };
 { rintro ⟨hdK, hgd⟩; exact ⟨hKW ▸ mem_union_left _ hdK, (hK d hdK).trans hgd⟩ } });
 have z2 : S.filter (fun d => gen' d = nG) = W := (by {
 ext d; simp only [mem_filter]; constructor; {
 rintro ⟨hdS, hgd⟩; rw [← hKW, mem_union] at hdS;
 rcases hdS with hdK | hdW; { exfalso; exact lt_irrefl _ ((hK d hdK).symm.trans hgd ▸ z4 d hdK) }; { exact hdW } };
 { intro hdW; exact ⟨hKW ▸ mem_union_right _ hdW, hW d hdW⟩ } }); by_cases hWe : W.Nonempty; {
 have z5 : S.image gen' = insert nG (K.image gen) := (by {
 rw [← hKW, image_union, image_congr hK]; obtain ⟨w0, hw0⟩ := hWe; rw [show W.image gen' =
 {nG} by {
 ext g; simp only [mem_image, mem_singleton]; exact ⟨fun ⟨d, hd, hdg⟩ => hdg ▸ hW d hd, fun h => ⟨w0, hw0, h ▸ hW w0
 hw0⟩⟩ }, union_singleton] }); rw [z5, prod_insert z1, z2]; congr 1; exact prod_congr rfl fun g hg => by rw [z3 g hg] };
 {
 have z0 := not_nonempty_iff_eq_empty.mp hWe; have hKe : K = S := (by { rw [← hKW, z0, union_empty] }); simp only [z0,
 card_empty, Nat.factorial_zero, cast_one, one_mul]; rw [← hKe, image_congr hK];
 exact prod_congr rfl fun g _ => by { rw [filter_congr fun d hd => by rw [hK d hd]]  }} }
private noncomputable def φB {N : ℕ} (B : ℕ) (disk : ℕ → Option (Fin N)) (gen : ℕ → ℕ) (b : ℕ) : ℝ := mF (bSlots B disk
  b) gen
private theorem le1φB {N : ℕ} (B : ℕ) (disk : ℕ → Option (Fin N)) (gen : ℕ → ℕ) (b : ℕ) : 1 ≤ φB B disk gen b :=
  le1mF _ _
private theorem φB1 {N : ℕ} (B : ℕ) (disk : ℕ → Option (Fin N)) (gen : ℕ → ℕ) (b g0 : ℕ) (h : ∀ d ∈ bSlots B disk b, gen
  d = g0) : φB B disk gen b = 1 := by classical {
 unfold φB mF fProd; set S := bSlots B disk b; by_cases hS : S = ∅; { simp [hS] }; {
 obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hS; have himg : S.image gen = {g0} := (by {
 ext g; simp only [mem_image, mem_singleton]; exact ⟨fun ⟨d, hd, hg⟩ => hg ▸ h d hd, fun hg => ⟨d0, hd0, hg ▸ h d0
 hd0⟩⟩ }); rw [himg, prod_singleton, filter_true_of_mem h, div_self (by pzt)] } }
private theorem φBEqOn {N : ℕ} (B : ℕ) {d₁ d₂ : ℕ → Option (Fin N)} {g₁ g₂ : ℕ → ℕ} {b : ℕ} (hd : ∀ d, d / B = b → d₁ d
  = d₂ d) (hg : ∀ d, d / B = b → g₁ d = g₂ d) (hB : 1 ≤ B) : φB B d₁ g₁ b = φB B d₂ g₂ b := mFCgr (by {
  ext d; simp only [mBSlots hB]; rw [and_congr_right fun h => by rw [hd d h]] }) fun d h => hg d ((mBSlots hB d₁ b d).mp
  h).1
private theorem φBSplit {C : Config} (S K W : Finset ℕ) (gen gen' : ℕ → ℕ) (nG : ℕ) (hdisj : Disjoint K W) (hKW : K ∪ W
  = S) (hS_le : S.card ≤ (cB C)) (hfresh : ∀ d ∈ K, gen d < nG) (hK : ∀ d ∈ K, gen' d = gen d) (hW : ∀ d ∈ W, gen' d =
  nG) : mF S gen' = (S.card.choose W.card : ℝ) * mF K gen ∧ (S.card.choose W.card : ℝ) ≤ (2 : ℝ) ^ (cB C) := by
 have hWS : W ⊆ S := hKW ▸ subset_union_right; have hch_id := choose_mul_factorial_mul_factorial (cLeC hWS);
 rw [show S.card - W.card = K.card by { have := card_union_of_disjoint hdisj; rw [hKW] at this; omega }] at hch_id;
 have hchR : (S.card.factorial : ℝ) = (S.card.choose W.card :
 ℝ) * W.card.factorial * K.card.factorial := (by emc hch_id.symm); refine ⟨?_, by {
 emc (ch2Pow S.card W.card).trans (Nat.pow_le_pow_right (by norm_num) hS_le) }⟩; unfold mF;
 rw [fPUC hdisj hKW hfresh hK hW, hchR]; field_simp [fPPos K gen]
private theorem φBOut {C : Config} (w : Window C) (disk disk' : ℕ → Option (FR C)) (gen gen' : ℕ → ℕ) (nG b :
  ℕ) (hsub_old : ∀ d, d / (cB C) = b → d ∉ wA w → disk' d = disk d ∧ gen' d = gen d) (hgen_fresh : ∀ d, (disk d).isSome
  → gen d < nG) (hgen_new : ∀ d, d ∈ wA w → gen' d = nG) : φB (cB C) disk' gen' b ≤ (2 : ℝ) ^ (cB C) *
  φB (cB C) disk gen b := by classical {
 have hB := (bPos C); set S := bSlots (cB C) disk b; set S' := bSlots (cB C) disk' b; set K := S' \ wA w; set W :=
 S' ∩ wA w; have hdisj : Disjoint K W := disjoint_left.mpr fun x hx hy => (mSmp hx).2 (mem_inter.mp hy).2;
 have hKS : K ⊆ S := fun d hd => (by {
 rw [mem_sdiff] at hd; rw [mBSlots hB] at hd ⊢; exact ⟨hd.1.1, by {
 have h := hd.1.2; rwa [← (hsub_old d hd.1.1 hd.2).1] }⟩ }); obtain ⟨hmult_eq, hch_le⟩ :=
 φBSplit S' K W gen gen' nG hdisj (sdiff_union_inter S' (wA w)) (bSlotsCard (cB C) disk' b) (fun d hd => hgen_fresh d
 ((mBSlots hB _ _ _).mp (hKS hd)).2) (fun d hd => (hsub_old d ((mBSlots hB _ _ _).mp (sdiff_subset hd)).1 (mSmp
 hd).2).2) (fun d hd => hgen_new d (mem_inter.mp hd).2); exact (mlmr hch_le (by positivity [le1mF K gen])).trans' (by {
 unfold φB; exact hmult_eq.le }) |>.trans (mlml (mFSub gen hKS) (by pzt)) }
private theorem φBIn {C : Config} (w : Window C) (erase : Bool) (disk disk' : ℕ → Option (FR C)) (gen gen' : ℕ → ℕ) (nG
  b : ℕ) (hdisk_same : ∀ d, d / (cB C) = b → d ∉ wA w → disk' d = disk d ∧ gen' d = gen d) (hdisk_in : ∀ d, d ∈ wA w → d
  / (cB C) = b → (erase = true → disk' d = none) ∧ (erase = false → disk' d = disk d ∧ gen' d = nG)) (hgen_fresh : ∀ d,
  (disk d).isSome → gen d < nG) : let W := bSlots (cB C) disk b ∩ wA w; mF W gen * φB (cB C) disk' gen' b ≤ (2 :
  ℝ) ^ (cB C) * φB (cB C) disk gen b := by classical {
 dsimp only; have hB := (bPos C); set S := bSlots (cB C) disk b; set W := S ∩ wA w; set S' := bSlots (cB C) disk' b;
 set K := S \ wA w; have hdisj : Disjoint K W := disjoint_left.mpr fun x hx hy => (mSmp hx).2 (mem_inter.mp hy).2;
 have hsplit := mFDisj gen hdisj (sdiff_union_inter S (wA w)); cases he : erase; {
 have hS'_eq : S' = S := (by {
 ext d; simp only [S', S, mBSlots hB]; by_cases hw : d ∈ wA w;
 { exact and_congr_right fun hb => by { rw [(hdisk_in d hw hb).2 he |>.1]  }};
 { exact and_congr_right fun hb => by { rw [(hdisk_same d hb hw).1]  }} }); obtain ⟨hmult_eq, hch_le⟩ :=
 φBSplit S K W gen gen' nG hdisj (sdiff_union_inter S (wA w)) (bSlotsCard (cB C) disk b) (fun d hd => hgen_fresh d
 ((mBSlots hB _ _ _).mp (sdiff_subset hd)).2) (fun d hd => (hdisk_same d ((mBSlots hB _ _ _).mp (sdiff_subset hd)).1
 (mSmp hd).2).2) (fun d hd => ((hdisk_in d (mem_inter.mp hd).2 ((mBSlots hB _ _ _).mp (inter_subset_left hd)).1).2
 he).2); have hphi_eq : φB (cB C) disk' gen' b = (S.card.choose W.card : ℝ) * mF K gen := (by {
 unfold φB; change mF S' gen' = _; rw [hS'_eq, hmult_eq] }); rw [hphi_eq, show mF W gen * ((S.card.choose W.card : ℝ) *
 mF K gen) = (S.card.choose W.card : ℝ) * (mF W gen * mF K gen) by ring]; exact (mlml hsplit (by pzt)).trans (mlmr
 hch_le (by positivity [le1mF S gen])) }; {
 have hS'_eq : S' = K := (by {
 ext d; dsimp only [S', K]; rw [mem_sdiff, mBSlots hB, mBSlots hB]; constructor;
 { rintro ⟨hb, hs⟩; by_cases hw : d ∈ wA w; { exfalso; simp [(hdisk_in d hw hb).1 he] at hs }; {
 exact ⟨⟨hb, by { have h0 := hs; rwa [← (hdisk_same d hb hw).1] }⟩, hw⟩ } };
 { rintro ⟨⟨hb, hs⟩, hw⟩; exact ⟨hb, by { rw [(hdisk_same d hb hw).1]; exact hs }⟩ } });
 have hphi_eq : φB (cB C) disk' gen' b = mF K gen := (by {
 unfold φB; change mF S' gen' = _; exact mFCgr hS'_eq fun d hd => by {
 rw [hS'_eq] at hd; exact (hdisk_same d ((mBSlots hB _ _ _).mp (sdiff_subset hd)).1 (mSmp hd).2).2 } }); rw [hphi_eq];
 exact hsplit.trans (le_mul_of_one_le_left (by positivity [le1mF S gen]) (by {
 emc Nat.one_le_pow (cB C) 2 (by norm_num)  }: (1 : ℝ) ≤ (2 : ℝ) ^ (cB C))) } }
/-! ### Stabilizer Bound & Comparison Lower Bound (`cmp_lb`) -/
private theorem diteThen {P : Prop} [Decidable P] {α : Sort*} {a : P → α} {b : ¬ P → α} (h : P) : (if h' : P then a h'
  else b h') = a h := by split_ifs; rfl
private theorem re1Le4 : exp 1 ≤ 4 := by
 have h1 : (1 / 2 : ℝ) ≤ exp (-(1 / 2 : ℝ)) := (by { linarith [add_one_le_exp (-(1 / 2 : ℝ))] }); rw [exp_neg] at h1;
 have hp := exp_pos (1 / 2 : ℝ); have h2 : exp (1 / 2 : ℝ) ≤ 2 := (by { nlinarith [mul_inv_cancel₀ hp.ne'] });
 have h3 : exp (1 : ℝ) = exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) := (by { rw [← exp_add]; norm_num }); rw [h3]; nlinarith
private theorem ch12Pow {M B k : ℕ} (hB : 1 ≤ B) (_hBM : B ≤ M) (hk : k ≤ B) : (M.choose k : ℝ) ≤ (12 * (1 + (M : ℝ) /
  B)) ^ B := by
 have hBR : (0 : ℝ) < B := cPos' hB; have hdiv_nn : 0 ≤ (M : ℝ) / B := div_nonneg (cast_nonneg M) hBR.le;
 have z3 : 1 ≤ 12 * (1 + (M : ℝ) / B) := (by linarith);
 rcases Nat.eq_zero_or_pos k with rfl | hkpos; { simp only [choose_zero_right, cast_one]; exact one_le_pow₀ z3 }; {
 have hch := ch3Pow M k hkpos; have hkR : (0 : ℝ) < k := cPos' hkpos; have z0 : 3 * (M : ℝ) / k = (3 * ((M : ℝ) /
 B)) * ((B : ℝ) / k) := (by field_simp); rw [z0, mul_pow] at hch; have z3' : 1 ≤ 3 * (1 + (M : ℝ) / B) := (by linarith);
 have z2 : (3 * ((M : ℝ) / B)) ^ k ≤ (3 * (1 + (M : ℝ) / B)) ^ B := (pLePL (by pzt) (by linarith)
 k).trans (pow_le_pow_right₀ z3' hk); have z1 : ((B : ℝ) / k) ^ k ≤ (4 : ℝ) ^ B := (by {
 have hp1 := pLePL (by pzt : 0 ≤ (B : ℝ) / k) (by { have := add_one_le_exp ((B : ℝ) / k); linarith }) k;
 rw [← exp_nat_mul, show ((k : ℕ) : ℝ) * ((B : ℝ) / k) = (B : ℝ) * 1 by field_simp, exp_nat_mul] at hp1;
 exact hp1.trans (pLePL (exp_pos 1).le re1Le4 B) }); exact (hch.trans (mul_le_mul z2 z1 (by pzt)
 (by pzt))).trans_eq (by { rw [← mul_pow]; ring }) }
private noncomputable def extSubPerm {n : ℕ} (F : Finset (Fin n)) (e : ↥F ≃ Fin F.card)
    (σ : Perm (Fin F.card)) : Perm (Fin n) where
  toFun i := if hi : i ∈ F then (e.symm (σ (e ⟨i, hi⟩))).val else i
  invFun i := if hi : i ∈ F then (e.symm (σ⁻¹ (e ⟨i, hi⟩))).val else i
  left_inv i := by { by_cases hi : i ∈ F <;> simp [hi] }
  right_inv i := by { by_cases hi : i ∈ F <;> simp [hi] }
private theorem pStabGe (n : ℕ) (gen : Fin n → ℕ) (G : Finset ℕ) : ∏ γ ∈ G, (univ.filter (fun i : Fin n => gen i =
  γ)).card.factorial ≤ (univ.filter (fun τ : Perm (Fin n) => (∀ i, gen i ∈ G → gen (τ i) = gen i) ∧ (∀ i, gen i ∉ G → τ
  i = i))).card := by classical {
 induction G using Finset.induction with
 | empty => { simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
              not_false_eq_true, forall_true_left]; exact card_pos.mpr ⟨1, mfmpr ⟨mUv _, fun _ => rfl⟩⟩ }
 | @insert γ G hγ ih => {
 rw [prod_insert hγ]; let F := univ.filter (fun i : Fin n => gen i = γ); let e : ↥F ≃ Fin F.card := (equivFin
 ↥F).trans (finCongr (Fintype.card_coe F)); let SA := univ.filter (fun τ : Perm (Fin n) => (∀ i, gen i ∈ G → gen (τ i) =
 gen i) ∧ (∀ i, gen i ∉ G → τ i = i)); let SB := univ.filter (fun τ : Perm (Fin n) => (∀ i, gen i ∈ insert γ G → gen (τ
 i) = gen i) ∧ (∀ i, gen i ∉ insert γ G → τ i = i));
 have z2 : ∀ σ : Perm (Fin F.card), ∀ h ∈ SA, extSubPerm F e σ * h ∈ SB := fun σ h hh => (by {
 simp only [SA, SB, mem_filter, mUv, true_and] at hh ⊢; refine ⟨fun i hi => ?_, fun i hni => (by {
 have hnf : i ∉ F := fun hF => hni ((mfmp hF).2 ▸ mem_insert_self γ G); simp [Perm.mul_apply, extSubPerm, dEqF (eq_false
 hnf), hh.2 i fun hg => hni (mem_insert_of_mem hg)] })⟩; rcases mem_insert.mp hi with rfl | hiG; {
 have hiF : i ∈ F := mfmpr ⟨mUv _, rfl⟩; rw [Perm.mul_apply, show extSubPerm F e σ (h i) = (e.symm (σ (e ⟨i,
 hiF⟩))).val by { simp [extSubPerm, hh.2 i hγ, hiF] }]; exact (mfmp (Subtype.coe_prop (e.symm (σ (e ⟨i, hiF⟩))))).2 }; {
 have hnf : h i ∉ F := fun hF => hγ ((mfmp hF).2 ▸ hh.1 i hiG ▸ hiG); simp [Perm.mul_apply, extSubPerm, dEqF (eq_false
 hnf), hh.1 i hiG] } }); have z3 : Set.InjOn (fun p : Perm (Fin F.card) × Perm (Fin n) => extSubPerm F e p.1 *
 p.2) ((univ ×ˢ SA : Finset (Perm (Fin F.card) × Perm (Fin n))) : Set _) := (by {
 intro ⟨σ₁, h₁⟩ h1 ⟨σ₂, h₂⟩ h2 heq; simp only [coe_product, Set.mem_prod, mem_coe, mUv, true_and, mem_filter,
 SA] at h1 h2; have z1 : h₁ = h₂ := Perm.ext fun i => (by {
 by_cases hiG : gen i ∈ G; {
 have nf1 : h₁ i ∉ F := fun hF => hγ ((mfmp hF).2 ▸ h1.1 i hiG ▸ hiG); have nf2 : h₂ i ∉ F := fun hF => hγ ((mfmp hF).2
 ▸ h2.1 i hiG ▸ hiG); simpa [Perm.mul_apply, extSubPerm, nf1, nf2] using congrArg (fun τ : Perm (Fin n) => τ i) heq };
 { rw [h1.2 i hiG, h2.2 i hiG] } }); subst z1; refine Prod.ext (Perm.ext fun x => e.symm.injective (Subtype.ext
 ?_)) rfl; simpa [extSubPerm, Subtype.coe_prop (e.symm x)] using congrArg (fun τ : Perm (Fin n) => τ (e.symm
 x).val) (mul_right_cancel heq) }); have z0 : (univ ×ˢ SA : Finset (Perm (Fin F.card) × Perm (Fin
 n))).card ≤ SB.card := card_le_card_of_injOn _ (fun ⟨σ, h⟩ hp => z2 σ h (mem_product.mp hp).2) z3; rw [card_product,
 card_univ, card_perm, card_fin] at z0; exact (nMML _ ih).trans z0 } }
private theorem ordLeMF (n : ℕ) (gen : Fin n → ℕ) (F : Finset (Fin n → ℕ)) (hF : ∀ σ ∈ F, ∃ τ : Perm (Fin n), ∀ i, σ i =
  gen (τ i)) : (F.card : ℝ) * (∏ γ ∈ univ.image gen, ((univ.filter (fun i : Fin n => gen i = γ)).card.factorial : ℝ)) ≤
  (n.factorial : ℝ) := by classical {
 let Stab := univ.filter (fun τ : Perm (Fin n) => ∀ i, gen (τ i) = gen i); have z0 : ∏ γ ∈ univ.image gen, (univ.filter
 (fun i : Fin n => gen i = γ)).card.factorial ≤ Stab.card := (pStabGe n gen (univ.image gen)).trans (cLeC fun τ hτ =>
 mfmpr ⟨mUv _, fun i => (mfmp hτ).2.1 i (mIof gen (mUv i))⟩); let z1 (σ : Fin n → ℕ) : Perm (Fin
 n) := if h : σ ∈ F then cCho (hF σ h) else 1; have z2 : Set.InjOn (fun p : (Fin n → ℕ) × Perm (Fin n) => p.2 * z1
 p.1) ((F ×ˢ Stab : Finset ((Fin n → ℕ) × Perm (Fin n))) : Set _) := fun ⟨σ₁, h₁⟩ h1 ⟨σ₂, h₂⟩ h2 heq => (by {
 simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mUv, true_and, Stab] at h1 h2;
 have hσ : σ₁ = σ₂ := funext fun i => (by {
 have ht1 : σ₁ i = gen (z1 σ₁ i) := (by { simp only [z1, diteThen h1.1]; exact cSpe (hF σ₁ h1.1) i });
 have ht2 : σ₂ i = gen (z1 σ₂ i) := (by { simp only [z1, diteThen h2.1]; exact cSpe (hF σ₂ h2.1) i }); rw [ht1, ht2,
 ← h1.2 (z1 σ₁ i), ← h2.2 (z1 σ₂ i)]; exact congrArg (fun τ : Perm (Fin n) => gen (τ i)) heq }); subst hσ;
 exact Prod.ext rfl (mul_right_cancel heq) }); have hle : F.card * Stab.card ≤ n.factorial := (by {
 simpa [card_product, card_perm, card_fin] using (card_le_card_of_injOn _ (fun p _ => mUv _) z2 : (F ×ˢ Stab).card ≤
 (univ : Finset (Perm (Fin n))).card) }); simpa [cast_mul, cast_prod] using (by { emc (nMML _ z0).trans hle  }: ((F.card
 * ∏ γ ∈ univ.image gen, (univ.filter (fun i : Fin n => gen i = γ)).card.factorial : ℕ) : ℝ) ≤ _) }
private noncomputable def rkM {C : Config} (g π₀ : (PermR C)) {α : Type*} (f : α → (FR C)) (S : Finset α) (x : α) : ℕ :=
  (S.filter (fun y => π₀ (g (f y)) < π₀ (g (f x)))).card
private theorem fltCardLt {α : Type*} (S : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (hsub : ∀ z ∈
  S, p z → q z) {w : α} (hw : w ∈ S) (hn : ¬ p w) (hq : q w) : (S.filter p).card < (S.filter q).card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => let ⟨hzS, hzp⟩ := mfmp hz; mfmpr ⟨hzS, hsub z hzS hzp⟩,
  fun he => hn (mfmp ((Finset.ext_iff.mp he w).mpr (mfmpr ⟨hw, hq⟩))).2⟩)
private theorem rkMLt' {C : Config} (g π₀ : (PermR C)) {α : Type*} (f : α → (FR C)) (S : Finset α) {x : α} (hx : x ∈
  S) : rkM g π₀ f S x < S.card := by
 have hlt := fltCardLt S (fun y => π₀ (g (f y)) < π₀ (g (f x))) (fun _ => True) (fun _ _ _ => trivial) hx (lt_irrefl
 _) trivial; simpa [rkM] using hlt
private theorem rkMInj {C : Config} (g π₀ : (PermR C)) {α : Type*} (f : α → (FR C)) {S : Finset α} (hf : Set.InjOn f (S
  : Set α)) : Set.InjOn (rkM g π₀ f S) (S : Set α) := fun x hx y hy hxy => by
 rcases lt_trichotomy (π₀ (g (f x))) (π₀ (g (f y))) with hlt | heq | hgt; {
 exact absurd hxy (Nat.ne_of_lt (fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f x))) (fun z => π₀ (g (f z)) < π₀ (g (f
 y))) (fun _ _ hz => hz.trans hlt) hx (lt_irrefl _) hlt)) }; { exact hf hx hy (g.injective (π₀.injective heq)) }; {
 exact absurd hxy.symm (Nat.ne_of_lt (fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f y))) (fun z => π₀ (g (f z)) < π₀ (g
 (f x))) (fun _ _ hz => hz.trans hgt) hy (lt_irrefl _) hgt)) }
private theorem rkMLt {C : Config} (g π₀ : (PermR C)) {α : Type*} (f : α → (FR C)) (S : Finset α) (hf : Set.InjOn f (S :
  Set α)) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : rkM g π₀ f S x < rkM g π₀ f S y ↔ π₀ (g (f x)) < π₀ (g (f y)) := by
 constructor; {
 intro hlt; by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt;
 { rw [hf hy hx (g.injective (π₀.injective heq))] at hlt; exact lt_irrefl _ hlt }; {
 exact absurd hlt (not_lt_of_ge (fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f y))) (fun z => π₀ (g (f z)) < π₀ (g (f
 x))) (fun _ _ hz => hz.trans hgt) hy (lt_irrefl _) hgt).le) } }; {
 intro hlt; exact fltCardLt S (fun z => π₀ (g (f z)) < π₀ (g (f x))) (fun z => π₀ (g (f z)) < π₀ (g (f y))) (fun _ _ hz
 => hz.trans hlt) hx (lt_irrefl _) hlt }
private theorem rkMSurj {C : Config} (g π₀ : (PermR C)) {α : Type*} (f : α → (FR C)) (S : Finset α) (hf : Set.InjOn f (S
  : Set α)) : ∀ r < S.card, ∃ x ∈ S, rkM g π₀ f S x = r := fun r hr => by
 have z1 : S.image (rkM g π₀ f S) = range S.card := (by {
 apply eq_of_subset_of_card_le;
 { intro k hk; rcases mImp hk with ⟨x, hx, rfl⟩; exact mem_range.mpr (rkMLt' g π₀ f S hx) };
 { rw [card_range, card_image_of_injOn (rkMInj g π₀ f hf)] } }); obtain ⟨x, hx, z0⟩ := mImp (z1 ▸ mem_range.mpr hr);
 exact ⟨x, hx, z0⟩
private noncomputable def rkFinEq {C : Config} (g π₀ : (PermR C)) {α : Type*} [DecidableEq α] (f : α → (FR C)) (S :
  Finset α) (hf : Set.InjOn f (S : Set α)) : ↥S ≃ Fin S.card := ofBijective (fun x => ⟨rkM g π₀ f S x.val, rkMLt' g π₀ f
  S x.prop⟩) ((bijective_iff_injective_and_card _).mpr ⟨fun x y h => Subtype.ext (rkMInj g π₀ f hf x.prop y.prop (cVal
  h)), by simp [Fintype.card_coe]⟩)
private def mRam {C : Config} {α β : Type*} (f : α → β) (r : (FM C) → Option α) : (FM C) → Option β := fun j => (r
  j).map f
private theorem getDInjSome {C : Config} (disk : ℕ → Option (FR C)) (W : Finset ℕ) (z1 : ∀ d ∈ W, (disk d).isSome) (z0 :
  Set.InjOn disk (W : Set ℕ)) (z2 : (FR C)) : Set.InjOn (fun d => (disk d).getD z2) (W : Set ℕ) := by
 intro d₁ hd₁ d₂ hd₂ heq; obtain ⟨x₁, hx₁⟩ := isEx (z1 d₁ hd₁); obtain ⟨x₂, hx₂⟩ := isEx (z1 d₂ hd₂); dsimp only at heq;
 rw [hx₁, getD_some, hx₂, getD_some] at heq; exact z0 hd₁ hd₂ (by rw [hx₁, hx₂, heq])
private def GOInv (C : Config) (g : (PermR C)) (E : Finset (PermR C)) (P : (StoresR C)) (gen : ℕ → ℕ) : Prop :=
  ∀ d₁ d₂ : ℕ, ∀ x₁ x₂ : (FR C), P.disk d₁ = some x₁ → P.disk d₂ = some x₂ → d₁ / (cB C) = d₂ / (cB C) → gen d₁ =
  gen d₂ → ∀ π₁ ∈ E, ∀ π₂ ∈ E, (π₁ (g x₁) ≤ π₁ (g x₂) ↔ π₂ (g x₁) ≤ π₂ (g x₂))
private noncomputable def bTag {C : Config} (g π₀ : (PermR C)) (W : Finset ℕ) (disk : ℕ → Option (FR C)) (gen : ℕ →
  ℕ) (hsome : ∀ d ∈ W, (disk d).isSome) (hwinj : Set.InjOn disk (W : Set ℕ)) (dflt : (FR C)) : Fin W.card → ℕ :=
  fun r => let rk := rkFinEq g π₀ (fun d => (disk d).getD dflt) W (getDInjSome disk W hsome hwinj dflt); gen (rk.symm
  r).val
private theorem bTagCard {C : Config} (g : (PermR C)) (E : Finset (PermR C)) (W : Finset ℕ) (disk : ℕ → Option
  (FR C)) (gen : ℕ → ℕ) (z3 : ∀ d ∈ W, (disk d).isSome) (z2 : Set.InjOn disk (W : Set ℕ)) (z4 : (FR C)) : ((E.image (fun
  π₀ => bTag g π₀ W disk gen z3 z2 z4)).card : ℝ) ≤ mF W gen := by classical {
 let e : ↥W ≃ Fin W.card := (equivFin ↥W).trans (finCongr (Fintype.card_coe W));
 let z5 : Fin W.card → ℕ := fun i => gen (e.symm i).val; have hF : ∀ σ ∈ E.image (fun π₀ => bTag g π₀ W disk gen z3 z2
 z4), ∃ τ : Perm (Fin W.card), ∀ i, σ i = z5 (τ i) := fun σ hσ => (by {
 rcases mImp hσ with ⟨π₀, _, rfl⟩; let rk := rkFinEq g π₀ (fun d => (disk d).getD z4) W (getDInjSome disk W z3 z2 z4);
 refine ⟨⟨fun r => e (rk.symm r), fun i => rk (e.symm i), fun r => by simp, fun i => by simp⟩, fun i => ?_⟩; simp [bTag,
 z5, rk] }); have z6 := ordLeMF W.card z5 (E.image (fun π₀ => bTag g π₀ W disk gen z3 z2 z4)) hF;
 have z1 : univ.image z5 = W.image gen := (by {
 ext γ; simp only [mem_image, mUv, true_and, z5]; exact ⟨fun ⟨i, hi⟩ => ⟨(e.symm i).val, Subtype.coe_prop _, hi⟩, fun
 ⟨d, hd, hdg⟩ => ⟨e ⟨d, hd⟩, by simpa using hdg⟩⟩ }); have z0 : ∏ γ ∈ univ.image z5, ((univ.filter (fun i : Fin W.card
 => z5 i = γ)).card.factorial : ℝ) = fProd W gen := (by {
 unfold fProd; rw [z1]; refine prod_congr rfl fun γ _ => ?_; congr 1; congr 1; exact card_bij (fun i _ => (e.symm
 i).val) (fun i hi => mfmpr ⟨Subtype.coe_prop _, (mfmp hi).2⟩) (fun _ _ _ _ hij => e.symm.injective (Subtype.ext
 hij)) (fun d hd => ⟨e ⟨d, (mfmp hd).1⟩, mfmpr ⟨mUv _, by { simpa [z5] using (mfmp hd).2 }⟩, by simp⟩) });
 rw [z0] at z6; unfold mF; rwa [le_div_iff₀ (fPPos W gen)] }
private theorem bTagOrd {C : Config} (g : (PermR C)) (E : Finset (PermR C)) (P : (StoresR C)) (gen : ℕ → ℕ) (b : ℕ) (z5
  : GOInv C g E P gen) (W : Finset ℕ) (hWb : ∀ d ∈ W, d / (cB C) = b) (z3 : ∀ d ∈ W, (P.disk d).isSome) (z2 : Set.InjOn
  P.disk (W : Set ℕ)) (z8 : (FR C)) {π₁ π₂ : (PermR C)} (hπ₁ : π₁ ∈ E) (hπ₂ : π₂ ∈ E) (z6 : bTag g π₁ W P.disk gen z3 z2
  z8 = bTag g π₂ W P.disk gen z3 z2 z8) : ∀ d₁ ∈ W, rkM g π₁ (fun d => (P.disk d).getD z8) W d₁ = rkM g π₂ (fun d =>
  (P.disk d).getD z8) W d₁ := by
 let f : ℕ → (FR C) := fun d => (P.disk d).getD z8; have z1 := getDInjSome P.disk W z3 z2 z8;
 have z0 : ∀ r < W.card, ∀ d ∈ W, rkM g π₁ f W d = r ↔ rkM g π₂ f W d = r := (by {
 intro r; induction r using strong_induction_on with
 | h r ih => {
 intro hr; obtain ⟨d₁, hd₁, hr₁⟩ := rkMSurj g π₁ f W z1 r hr; obtain ⟨d₂, hd₂, hr₂⟩ := rkMSurj g π₂ f W z1 r hr;
 have hd_eq : d₁ = d₂ := (by {
 by_contra hne; have hge₂ : r ≤ rkM g π₂ f W d₁ := (by {
 by_contra hlt; have hlt' := not_le.mp hlt; have := (ih _ hlt' (lt_trans hlt' hr) d₁ hd₁).mpr rfl; omega });
 have hgt₂ : rkM g π₂ f W d₂ < rkM g π₂ f W d₁ := hr₂ ▸ lt_of_le_of_ne hge₂ fun heq => hne (rkMInj g π₂ f z1 hd₁ hd₂
 (hr₂ ▸ heq.symm)); have hge₁ : r ≤ rkM g π₁ f W d₂ := (by {
 by_contra hlt; have hlt' := not_le.mp hlt; have := (ih _ hlt' (lt_trans hlt' hr) d₂ hd₂).mp rfl; omega });
 have hgt₁ : rkM g π₁ f W d₁ < rkM g π₁ f W d₂ := hr₁ ▸ lt_of_le_of_ne hge₁ fun heq => hne (rkMInj g π₁ f z1 hd₁ hd₂
 (hr₁.trans heq)); have z7 : gen d₁ = gen d₂ := (by {
 have h_rk₁ : (rkFinEq g π₁ f W z1).symm ⟨r, hr⟩ = ⟨d₁, hd₁⟩ := (rkFinEq g π₁ f W
 z1).injective (by simp [rkFinEq, hr₁]); have h_rk₂ : (rkFinEq g π₂ f W z1).symm ⟨r, hr⟩ = ⟨d₂, hd₂⟩ := (rkFinEq g π₂ f
 W z1).injective (by simp [rkFinEq, hr₂]); simpa [bTag, f, h_rk₁, h_rk₂] using congrFun z6 ⟨r, hr⟩ }); obtain ⟨x₁,
 hx₁⟩ := isEx (z3 d₁ hd₁); obtain ⟨x₂, hx₂⟩ := isEx (z3 d₂ hd₂); have hltπ₂ := (rkMLt g π₂ f W z1 hd₂ hd₁).mp hgt₂;
 have hltπ₁ := (rkMLt g π₁ f W z1 hd₁ hd₂).mp hgt₁; have z4 := z5 d₁ d₂ x₁ x₂ hx₁ hx₂ ((hWb d₁ hd₁).trans (hWb d₂
 hd₂).symm) z7 π₁ hπ₁ π₂ hπ₂; simp only [f, hx₁, hx₂, getD_some] at hltπ₁ hltπ₂; exact absurd (z4.mp
 hltπ₁.le) (not_le_of_gt hltπ₂) });
 subst d₂; intro d hd; exact ⟨fun h => by { rw [rkMInj g π₁ f z1 hd hd₁ (h.trans hr₁.symm)]; exact hr₂ }, fun h => by {
 rw [rkMInj g π₂ f z1 hd hd₁ (h.trans hr₂.symm)]; exact hr₁ }⟩ } }); intro d₁ hd₁; exact ((z0 (rkM g π₁ f W d₁) (rkMLt'
 g π₁ f W hd₁) d₁ hd₁).mp rfl).symm
private theorem bRepEq {C : Config} (g π₁ π₂ : (PermR C)) (U Uk : Finset (FR C)) (Wk' : Finset ℕ) (disk : ℕ → Option
  (FR C)) (rep : (FR C) → ℕ) (z8 : (FR C)) (z9 : Uk ⊆ U) (z4 : Wk' = Uk.image rep) (z0 : ∀ x ∈ Uk, disk (rep x) = some
  x) (z1 : Set.InjOn rep (Uk : Set _)) (z6 : Set.InjOn disk (Wk' : Set ℕ)) (z7 : ∀ d ∈ Wk', (disk d).isSome) (hAk :
  Uk.image (rkM g π₁ id U) = Uk.image (rkM g π₂ id U)) (z2 : ∀ d ∈ Wk', rkM g π₁ (fun d => (disk d).getD z8) Wk' d = rkM
  g π₂ (fun d => (disk d).getD z8) Wk' d) {r : ℕ} {x₁ x₂ : (FR C)} (hx1 : x₁ ∈ Uk) (hx2 : x₂ ∈ Uk) (hr1 : rkM g π₁ id U
  x₁ = r) (hr2 : rkM g π₂ id U x₂ = r) : x₁ = x₂ := by
 have hid : Set.InjOn id (U : Set (FR C)) := fun _ _ _ _ h => h; have z5 : ∀ (π : (PermR C)) {x : (FR C)} (hx : x ∈ Uk),
 rkM g π id U x = r → rkM g π (fun d => (disk d).getD z8) Wk' (rep x) = ((Uk.image (rkM g π id U)).filter (· <
 r)).card := (by {
 intro π x hx hr; have hc1 : (Uk.filter fun y => π (g y) < π (g x)).card = ((Uk.image (rkM g π id U)).filter (· <
 r)).card := card_bij (fun y _ => rkM g π id U y) (fun y hy => let hyk := (mfmp hy).1; mfmpr ⟨mIof _ hyk, hr ▸ (rkMLt g
 π id U hid (z9 hyk) (z9 hx)).mpr (mfmp hy).2⟩) (fun _ hy₁ _ hy₂ he => rkMInj g π id hid (z9 (mfmp hy₁).1) (z9 (mfmp
 hy₂).1) he) (fun k hk => (by {
 rcases mfmp hk with ⟨hkI, hkr⟩; rcases mImp hkI with ⟨y, hyk, rfl⟩; exact ⟨y, mfmpr ⟨hyk, by {
 simpa [id] using (rkMLt g π id U hid (z9 hyk) (z9 hx)).mp (hr.symm ▸ hkr) }⟩, rfl⟩ })); have hc2 : rkM g π (fun d =>
 (disk d).getD z8) Wk' (rep x) = (Uk.filter fun y => π (g y) < π (g x)).card := card_bij (fun d _ => (disk d).getD
 z8) (fun d hd => (by {
 rcases mfmp hd with ⟨hdW, hlt⟩; rw [z4] at hdW; rcases mImp hdW with ⟨y, hyk, rfl⟩; have hpy := z0 y hyk;
 have hpx := z0 x hx; dsimp only at hlt; rw [hpy, getD_some, hpx, getD_some] at hlt; rw [hpy, getD_some];
 exact mfmpr ⟨hyk, hlt⟩ })) (fun _ hd₁ _ hd₂ he => getDInjSome disk Wk' z7 z6 z8 (mfmp hd₁).1 (mfmp hd₂).1 he) (fun y hy
 => (by {
 rcases mfmp hy with ⟨hyk, hlt⟩; have hpy := z0 y hyk; have hpx := z0 x hx; exact ⟨rep y, mfmpr ⟨z4 ▸ mIof _ hyk, by {
 dsimp only; rw [hpy, getD_some, hpx, getD_some]; exact hlt }⟩, by simp [hpy]⟩ })); exact hc2.trans hc1 });
 have z3 : rkM g π₁ (fun d => (disk d).getD z8) Wk' (rep x₁) = rkM g π₁ (fun d => (disk d).getD z8) Wk' (rep
 x₂) := (by { rw [z2 (rep x₂) (z4 ▸ mIof _ hx2), z5 π₁ hx1 hr1, z5 π₂ hx2 hr2, hAk] }); exact z1 hx1 hx2 (rkMInj g π₁ _
 (getDInjSome disk Wk' z7 z6 z8) (z4 ▸ mIof _ hx1) (z4 ▸ mIof _ hx2) z3)
private theorem inBrBd {C : Config} (g : (PermR C)) (E : Finset (PermR C)) (P : (StoresR C)) (w : Window C) (z19 :
  Bool) (gen : ℕ → ℕ) (hInv : GOInv C g E P gen) (z7 : ∀ π₁ ∈ E, ∀ π₂ ∈ E, (cmpC C) (mRam ⇑(π₁ * g) P.ram) = (cmpC C)
  (mRam ⇑(π₂ * g) P.ram)) : let P' := (aI w z19).perform P; let b₀ := w.base / (cB C); let b₁ := b₀ + 1;
  let W₀ := bSlots (cB C) P.disk b₀ ∩ wA w; let W₁ := bSlots (cB C) P.disk b₁ ∩ wA w; ((E.image (fun π₀ => (cmpC C)
  (mRam ⇑(π₀ * g) P'.ram))).card : ℝ) ≤ (B12 C) ^ (2 * (cB C)) * mF W₀ gen * mF W₁ gen := by classical {
 dsimp only; have hB := (bPos C); let P' := (aI w z19).perform P; let b₀ := w.base / (cB C); let b₁ := b₀ + 1;
 let W₀ := bSlots (cB C) P.disk b₀ ∩ wA w; let W₁ := bSlots (cB C) P.disk b₁ ∩ wA w;
 let U : Finset (FR C) := univ.filter fun x => ∃ j : (FM C), P'.ram j = some x; let dflt : (FR C) := ⟨0, zero_lt_of_lt
 (hB.trans_le (C.block_le.trans C.memory_lt.le))⟩; have z16 : U.card ≤ (cM C) := (by {
 let z12 : (FR C) → (FM C) := fun x => if hx : ∃ j, P'.ram j = some x then cCho hx else ⟨0, hB.trans_le C.block_le⟩;
 have z0 : Set.InjOn z12 (U : Set _) := fun x hx y hy hxy => (by {
 have hx' : P'.ram (z12 x) = some x := (by { simpa only [z12, diteThen (mfmp hx).2] using cSpe (mfmp hx).2 });
 have hy' : P'.ram (z12 y) = some y := (by { simpa only [z12, diteThen (mfmp hy).2] using cSpe (mfmp hy).2 });
 exact oInj (hx'.symm.trans (hxy ▸ hy')) }); exact (card_le_card_of_injOn z12 (fun _ _ => mUv _) z0).trans_eq (card_fin
 (cM C)) }); let U_old := U.filter fun x => ∃ j : (FM C), P.ram j = some x; let U₀ := (U \
 U_old).filter fun x => ∃ d ∈ W₀, P.disk d = some x; let U₁ := ((U \ U_old) \ U₀).filter fun x => ∃ d ∈ W₁, P.disk d =
 some x; have z13 : ∀ x ∈ U, x ∈ U_old ∨ x ∈ U₀ ∨ x ∈ U₁ := fun x hx => (by {
 by_cases hxo : x ∈ U_old; exact Or.inl hxo; obtain ⟨j, hj⟩ := (mfmp hx).2; obtain ⟨i, rfl⟩ : ∃ i, w.ram i = j :=
 by_contra fun hno => hxo (mfmpr ⟨hx, j, (by { dsimp only [P', Action.perform]; exact (extAp _ _ _ hno).symm  }: P.ram j
 = P'.ram j) ▸ hj⟩); have hdx : P.disk (w.address i) = some x := (by {
 dsimp only [P', Action.perform]; exact w.ram.injective.extend_apply _ _ _  }: P'.ram (w.ram i) = P.disk (w.address
 i)) ▸ hj; have hwm : w.address i ∈ wA w := mIof _ (mUv _); rcases wADiv w hwm with hb0 | hb1; {
 exact Or.inr (Or.inl (mfmpr ⟨mem_sdiff.mpr ⟨hx, hxo⟩, w.address i, mem_inter.mpr ⟨(mBSlots hB _ _ _).mpr ⟨hb0,
 by simp [hdx]⟩, hwm⟩, hdx⟩)) }; {
 exact if hx0 : x ∈ U₀ then Or.inr (Or.inl hx0) else Or.inr (Or.inr (mfmpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hxo⟩,
 hx0⟩, w.address i, mem_inter.mpr ⟨(mBSlots hB _ _ _).mpr ⟨hb1, by simp [hdx]⟩, hwm⟩, hdx⟩)) } });
 let rep0 : (FR C) → ℕ := fun x => if hx : ∃ d ∈ W₀, P.disk d = some x then cCho hx else 0;
 let rep1 : (FR C) → ℕ := fun x => if hx : ∃ d ∈ W₁, P.disk d = some x then cCho hx else 0; have z4 : ∀ (Wk : Finset
 ℕ) (Uk : Finset (FR C)) (repk : (FR C) → ℕ), (∀ x ∈ Uk, ∃ d ∈ Wk, P.disk d = some x) → (∀ x, repk x = if hx : ∃ d ∈ Wk,
 P.disk d = some x then cCho hx else 0) → Uk.image repk ⊆ Wk ∧ (∀ x ∈ Uk, P.disk (repk x) = some x) ∧ Set.InjOn repk (Uk
 : Set _) ∧ (∀ d ∈ Uk.image repk, (P.disk d).isSome) ∧ Set.InjOn P.disk (Uk.image repk : Set ℕ) :=
 fun Wk Uk repk hEx hRep => (by {
 have hrD : ∀ x ∈ Uk, P.disk (repk x) = some x := fun x hx => (by {
 simp only [hRep x, diteThen (hEx x hx)]; exact (cSpe (hEx x hx)).2 }); have hrW : ∀ d ∈ Uk.image repk, d ∈ Wk :=
 fun d hd => (by {
 rcases mImp hd with ⟨x, hx, rfl⟩; simpa only [hRep x, diteThen (hEx x hx)] using (cSpe (hEx x hx)).1 }); exact ⟨hrW,
 hrD, fun x hx y hy hxy => oInj ((hrD x hx).symm.trans (hxy ▸ hrD y hy)),
 fun d hd => by { rcases mImp hd with ⟨x, hx, rfl⟩; simp [hrD x hx] }, fun _ hd₁ _ hd₂ heq => (by {
 rcases mImp hd₁ with ⟨x₁, hx₁, rfl⟩; rcases mImp hd₂ with ⟨x₂, hx₂, rfl⟩; rw [hrD x₁ hx₁, hrD x₂ hx₂] at heq;
 cases heq; rfl })⟩ }); let W₀' := U₀.image rep0;
 let W₁' := U₁.image rep1; obtain ⟨hW₀'_sub, hrep₀_disk, hrep₀_inj, hW₀'_some, hW₀'_inj⟩ := z4 W₀ U₀ rep0 (fun _ hx =>
 (mfmp hx).2) (fun _ => rfl); obtain ⟨hW₁'_sub, hrep₁_disk, hrep₁_inj, hW₁'_some, hW₁'_inj⟩ := z4 W₁ U₁ rep1 (fun _ hx
 => (mfmp hx).2) (fun _ => rfl); let z1 (π₀ : (PermR C)) := (U₀.image (rkM g π₀ id U), U₁.image (rkM g π₀ id U), bTag g
 π₀ W₀' P.disk gen hW₀'_some hW₀'_inj dflt, bTag g π₀ W₁' P.disk gen hW₁'_some hW₁'_inj dflt);
 have hU₀_sub : U₀ ⊆ U := filter_subset _ _ |>.trans sdiff_subset;
 have hU₁_sub : U₁ ⊆ U := filter_subset _ _ |>.trans sdiff_subset |>.trans sdiff_subset; have hid : Set.InjOn id (U :
 Set (FR C)) := fun _ _ _ _ h => h;
 have z5 : ∀ π₁ ∈ E, ∀ π₂ ∈ E, z1 π₁ = z1 π₂ → (cmpC C) (mRam ⇑(π₁ * g) P'.ram) = (cmpC C) (mRam ⇑(π₂ * g) P'.ram) :=
 fun π₁ hπ₁ π₂ hπ₂ htag => (by {
 have hA₀ := congrArg (·.1) htag; have hA₁ := congrArg (·.2.1) htag; have hW₀'_ord := bTagOrd g E P gen b₀ hInv W₀' (fun
 d hd => ((mBSlots hB _ _ _).mp (inter_subset_left (hW₀'_sub hd))).1) hW₀'_some hW₀'_inj dflt hπ₁ hπ₂ (congrArg
 (·.2.2.1) htag); have hW₁'_ord := bTagOrd g E P gen b₁ hInv W₁' (fun d hd => ((mBSlots hB _ _ _).mp (inter_subset_left
 (hW₁'_sub hd))).1) hW₁'_some hW₁'_inj dflt hπ₁ hπ₂ (congrArg (·.2.2.2) htag);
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
 h0).1).2 hx1_o) (fun h => absurd (hmem₁.mpr h) fun h1 => (mSmp (mSmp (mfmp h1).1).1).2 hx1_o)); by_contra hne;
 have hlt1 : π₁ (g x₁) < π₁ (g x₂) := (rkMLt g π₁ id U hid hx₁ hx₂).mp (by {
 have : rkM g π₁ id U x₂ ≠ r := fun he => hne (rkMInj g π₁ id hid hx₁ hx₂ (hr₁.trans he.symm));
 have : ¬ rkM g π₁ id U x₂ < r := fun hlt => (by { have := (ih _ hlt (lt_trans hlt hr) x₂ hx₂).mp rfl; omega });
 omega }); have hlt2 : π₂ (g x₂) < π₂ (g x₁) := (rkMLt g π₂ id U hid hx₂ hx₁).mp (by {
 have : rkM g π₂ id U x₁ ≠ r := fun he => hne (rkMInj g π₂ id hid hx₁ hx₂ (he.trans hr₂.symm));
 have : ¬ rkM g π₂ id U x₁ < r := fun hlt => (by { have := (ih _ hlt (lt_trans hlt hr) x₁ hx₁).mpr rfl; omega });
 omega }); obtain ⟨j₁, hj₁⟩ := (mfmp hx1_o).2; obtain ⟨j₂, hj₂⟩ := (mfmp z15).2; have hobs := congrArg (fun c => c.2 j₁
 j₂) (z7 π₁ hπ₁ π₂ hπ₂); simp only [comparisons, mRam, map_some, hj₁, hj₂, decide_eq_decide] at hobs;
 exact absurd (hobs.mp hlt1.le) (not_le_of_gt hlt2) }; {
 exact bRepEq g π₁ π₂ U U₀ W₀' P.disk rep0 dflt hU₀_sub rfl hrep₀_disk hrep₀_inj hW₀'_inj hW₀'_some hA₀ hW₀'_ord hx1_0
  (hmem₀.mp hx1_0) hr₁ hr₂ }; {
 exact bRepEq g π₁ π₂ U U₁ W₁' P.disk rep1 dflt hU₁_sub rfl hrep₁_disk hrep₁_inj hW₁'_inj hW₁'_some hA₁ hW₁'_ord hx1_1
  (hmem₁.mp hx1_1) hr₁ hr₂ } }); subst x₂; intro x hx; exact ⟨fun h => by {
 rw [rkMInj g π₁ id hid hx hx₁ (h.trans hr₁.symm)]; exact hr₂ },
 fun h => by { rw [rkMInj g π₂ id hid hx hx₁ (h.trans hr₂.symm)]; exact hr₁ }⟩ } }); refine Prod.ext (funext fun i
 => by simp [comparisons, mRam]) (funext fun i => funext fun j => ?_); simp only [comparisons, mRam];
 cases hi : P'.ram i <;> cases hj : P'.ram j <;> simp; rename_i x y; have hxU : x ∈ U := mfmpr ⟨mUv _, ⟨i, hi⟩⟩;
 have hyU : y ∈ U := mfmpr ⟨mUv _, ⟨j, hj⟩⟩; have hreq := (z18 _ (rkMLt' g π₁ id U hxU) x hxU).mp rfl; have z17 := (z18
 _ (rkMLt' g π₁ id U hyU) y hyU).mp rfl; by_cases hxy : x = y; { subst y; simp }; {
 have z6 : ∀ πa : (PermR C), πa (g x) ≤ πa (g y) ↔ rkM g πa id U x < rkM g πa id U y := fun πa => ⟨fun h => (rkMLt g πa
 id U hid hxU hyU).mpr (lt_of_le_of_ne h fun he => hxy (g.injective (πa.injective he))), fun h => ((rkMLt g πa id U hid
 hxU hyU).mp h).le⟩; rw [z6 π₁, z6 π₂, hreq, z17] } }); have z10 : (E.image (fun π₀ => (cmpC C) (mRam ⇑(π₀ * g)
 P'.ram))).card ≤ (E.image z1).card := (by {
 let f : (Finset ℕ × Finset ℕ × (Fin W₀'.card → ℕ) × (Fin W₁'.card → ℕ)) → ((FM C) → Bool) × ((FM C) → (FM C) →
 Bool) := fun t => if h : ∃ π₀ ∈ E, z1 π₀ = t then (cmpC C) (mRam ⇑(cCho h * g) P'.ram) else (cmpC C) (mRam ⇑g P'.ram);
 refine (cLeC fun c hc => ?_).trans (card_image_le (s := E.image z1) (f := f)); rcases mImp hc with ⟨π₀, hπ₀, rfl⟩;
 have hex : ∃ π ∈ E, z1 π = z1 π₀ := ⟨π₀, hπ₀, rfl⟩; exact mImpr ⟨z1 π₀, mIof _ hπ₀, by {
 simp only [f, diteThen hex]; exact z5 _ (cSpe hex).1 _ hπ₀ (cSpe hex).2 }⟩ }); let P₀ := (range
 U.card).powersetCard U₀.card; let P₁ := (range U.card).powersetCard U₁.card; let T₀ := E.image (fun π₀ => bTag g π₀ W₀'
 P.disk gen hW₀'_some hW₀'_inj dflt); let T₁ := E.image (fun π₀ => bTag g π₀ W₁' P.disk gen hW₁'_some hW₁'_inj dflt);
 have z14 : ∀ (Uk : Finset (FR C)), Uk ⊆ U → ∀ π₀ : (PermR C), Uk.image (rkM g π₀ id U) ∈ (range
 U.card).powersetCard Uk.card := fun Uk hUk π₀ => (by {
 simp only [mem_powersetCard, Finset.subset_iff, mem_image, mem_range]; exact ⟨fun _ ⟨x, hx, heq⟩ => heq ▸ rkMLt' g π₀
 id U (hUk hx), card_image_of_injOn fun x hx y hy hxy => rkMInj g π₀ id hid (hUk hx) (hUk hy) hxy⟩ });
 have z3 : E.image z1 ⊆ P₀ ×ˢ P₁ ×ˢ T₀ ×ˢ T₁ := fun t ht => (by {
 rcases mImp ht with ⟨π₀, hπ₀, rfl⟩; exact mem_product.mpr ⟨z14 U₀ hU₀_sub π₀, mem_product.mpr ⟨z14 U₁ hU₁_sub π₀,
 mem_product.mpr ⟨mIof _ hπ₀, mIof _ hπ₀⟩⟩⟩ }); have hPR : ∀ (Uk : Finset (FR C)) (Pk : Finset (Finset ℕ)) (Wk' : Finset
 ℕ) (repk : (FR C) → ℕ) (bk : ℕ), Pk = (range U.card).powersetCard Uk.card → Wk' = Uk.image repk → Set.InjOn repk (Uk :
 Set _) → Wk' ⊆ bSlots (cB C) P.disk bk ∩ wA w → (Pk.card : ℝ) ≤ (B12 C) ^ (cB C) := (by {
 intro Uk Pk Wk' repk bk hPk hWk hrep hinj; rw [hPk, show (((range U.card).powersetCard Uk.card).card : ℝ) =
 ((U.card.choose Uk.card : ℕ) : ℝ) by simp [card_powersetCard]]; have z11 : Uk.card ≤ (cB C) := (by {
 rw [← card_image_of_injOn hrep, ← hWk]; exact (cLeC (hinj.trans inter_subset_left)).trans (bSlotsCard _ _ _) });
 exact ((by { emc choose_le_choose _ z16 }) : (U.card.choose Uk.card : ℝ) ≤ (cM C).choose Uk.card).trans (ch12Pow
 (bPos C) C.block_le z11) }); have z2 : (E.image z1).card ≤ P₀.card * P₁.card * T₀.card * T₁.card := (by {
 have h1 := cLeC z3; simp only [card_product] at h1; linarith }); have z9 : ((P₀.card * P₁.card * T₀.card * T₁.card : ℕ)
 : ℝ) ≤ ((B12 C) ^ (cB C) * (B12 C) ^ (cB C)) * (mF W₀ gen * mF W₁ gen) := (by {
 push_cast; exact (mul_le_mul (mul_le_mul (hPR U₀ P₀ W₀' rep0 b₀ rfl rfl hrep₀_inj hW₀'_sub) (hPR U₁ P₁ W₁' rep1 b₁ rfl
 rfl hrep₁_inj hW₁'_sub) (cast_nonneg _) (by pzt)) (mul_le_mul ((bTagCard g E W₀' P.disk gen hW₀'_some hW₀'_inj
 dflt).trans (mFSub gen hW₀'_sub)) ((bTagCard g E W₁' P.disk gen hW₁'_some hW₁'_inj dflt).trans (mFSub gen
 hW₁'_sub)) (cast_nonneg _) (le_trans zero_le_one (le1mF W₀ gen))) (mul_nonneg (cast_nonneg _) (cast_nonneg
 _)) (by pzt)).trans_eq' (by ring) });
 exact (cast_le.mpr (z10.trans z2) : _ ≤ ((P₀.card * P₁.card * T₀.card * T₁.card : ℕ) : ℝ)).trans (z9.trans_eq (by {
 rw [← pow_add, show (cB C) + (cB C) = 2 * (cB C) by ring]; ring })) }
private noncomputable def φD (C : Config) (disk : ℕ → Option (FR C)) (gen : ℕ → ℕ) (S : Finset ℕ) : ℝ := ∏ b ∈ S,
  φB (cB C) disk gen b
private theorem le1φD (C : Config) (disk : ℕ → Option (FR C)) (gen : ℕ → ℕ) (S : Finset ℕ) : 1 ≤
  φD C disk gen S := by classical {
 unfold φD; induction S using Finset.induction with
 | empty => { simp } | @insert b s hb ih => { rw [prod_insert hb]; nlinarith [le1φB (cB C) disk gen b, ih] } }
private theorem φDEmp (C : Config) (disk : ℕ → Option (FR C)) (gen : ℕ → ℕ) (S : Finset ℕ) (b : ℕ) (he : ∀ d, d / (cB C)
  = b → disk d = none) : φD C disk gen (insert b S) = φD C disk gen S := by classical {
 by_cases hb : b ∈ S; { rw [insert_eq_of_mem hb] }; {
 unfold φD; rw [prod_insert hb]; have hphi : φB (cB C) disk gen b = 1 := (by {
 have hempty : bSlots (cB C) disk b = ∅ := (by {
 ext d; simp only [mBSlots (bPos C), Finset.notMem_empty, iff_false, not_and]; intro hd; simp [he d hd] }); simp [φB,
 hempty, mF, fProd] }); rw [hphi, one_mul] } }
private def DSup (C : Config) (P : (StoresR C)) (S : Finset ℕ) : Prop := ∀ d, (P.disk d).isSome → d / (cB C) ∈ S
private theorem φD2 (C : Config) (P P' : (StoresR C)) (gen gen' : ℕ → ℕ) (S : Finset ℕ) (b₀ b₁ : ℕ) (m₀ m₁ : ℝ) (_hm₀ :
  0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hb_ne : b₀ ≠ b₁) (hSup : DSup C P S) (hpb0 : m₀ * φB (cB C) P'.disk gen' b₀ ≤ (2 : ℝ) ^ (cB C)
  * φB (cB C) P.disk gen b₀) (hpb1 : m₁ * φB (cB C) P'.disk gen' b₁ ≤ (2 : ℝ) ^ (cB C) * φB (cB C) P.disk gen b₁) (hDisj
  : ∀ d, d / (cB C) ≠ b₀ → d / (cB C) ≠ b₁ → P'.disk d = P.disk d ∧ gen' d = gen d) : m₀ * m₁ *
  φD C P'.disk gen' (insert b₀ (insert b₁ S)) ≤ (4 : ℝ) ^ (cB C) * φD C P.disk gen S := by classical {
 let S' := insert b₀ (insert b₁ S); let T_rest := S' \ {b₀, b₁}; have hS'_split : S' = insert b₀ (insert b₁
 T_rest) := (by { ext b; simp [S', T_rest]; tauto });
 have hb0_notin : b₀ ∉ insert b₁ T_rest := (by simp [T_rest, hb_ne]);
 have hb1_notin : b₁ ∉ T_rest := (by simp [T_rest]); have hrest_eq : ∏ b ∈ T_rest, φB (cB C) P'.disk gen' b =
 ∏ b ∈ T_rest, φB (cB C) P.disk gen b := (by {
 refine prod_congr rfl fun b hb => φBEqOn (cB C) (fun d hd => (hDisj d (hd.symm ▸ fun h => (mSmp hb).2 (by simp [h]))
 (hd.symm ▸ fun h => (mSmp hb).2 (by simp [h]))).1) (fun d hd => (hDisj d (hd.symm ▸ fun h => (mSmp hb).2 (by simp [h]))
 (hd.symm ▸ fun h => (mSmp hb).2 (by simp [h]))).2) (bPos C) });
 have hS'_eq : φD C P.disk gen S' = φD C P.disk gen S := (by {
 have hnone : ∀ b, b ∉ S → ∀ d, d / (cB C) = b → P.disk d = none := fun b hnb d hd => by_contra fun hne => hnb (hd ▸
 hSup d (isSome_iff_ne_none.mpr hne)); have e1 : φD C P.disk gen (insert b₁
 S) = φD C P.disk gen S :=
 if h : b₁ ∈ S
  then
 by rw [insert_eq_of_mem h] else φDEmp C P.disk gen S b₁ (hnone b₁ h);
 have e0 : φD C P.disk gen (insert b₀ (insert b₁ S)) = φD C P.disk gen (insert b₁
 S) :=
 if h : b₀ ∈ insert b₁ S
  then
 by rw [insert_eq_of_mem h] else φDEmp C P.disk gen (insert b₁ S) b₀ fun d hd => hnone b₀ (fun hs => h
 (mem_insert_of_mem hs)) d hd; exact e0.trans e1 }); rw [← hS'_eq]; change m₀ * m₁ * φD C P'.disk gen' S' ≤ _;
 unfold φD; rw [hS'_split, prod_insert hb0_notin, prod_insert hb1_notin, prod_insert hb0_notin, prod_insert hb1_notin,
 hrest_eq];
 have h22 : (m₀ * φB (cB C) P'.disk gen' b₀) * (m₁ * φB (cB C) P'.disk gen' b₁) ≤ (4 : ℝ) ^ (cB C) * (φB (cB C) P.disk
 gen b₀ * φB (cB C) P.disk gen b₁) := (by {
 calc (m₀ * φB (cB C) P'.disk gen' b₀) * (m₁ * φB (cB C) P'.disk gen' b₁)
 _ ≤ ((2 : ℝ) ^ (cB C) * φB (cB C) P.disk gen b₀) * ((2 : ℝ) ^ (cB C) * φB (cB C) P.disk gen b₁) :=
   mul_le_mul hpb0 hpb1 (mul_nonneg hm₁ (le_trans zero_le_one (le1φB (cB C) P'.disk gen' _))) (mul_nonneg (by pzt)
   (le_trans zero_le_one (le1φB (cB C) P.disk gen _)))
 _ = ((2 : ℝ) * 2) ^ (cB C) * (φB (cB C) P.disk gen b₀ * φB (cB C) P.disk gen b₁) := (by { rw [mul_pow]; ring })
 _ = (4 : ℝ) ^ (cB C) * (φB (cB C) P.disk gen b₀ * φB (cB C) P.disk gen b₁) := (by norm_num) });
 exact ((mlmr h22 (prod_nonneg fun _ _ => le_trans zero_le_one (le1φB (cB C) P.disk gen _))).trans_eq
 (by ring)).trans_eq' (by ring) }
private theorem exMono {Obs : Type*} (obs : ((FM C) → Option (FR C)) → Obs) (p : Policy C
  Obs) : ∀ {fuel₁ fuel₂ : ℕ} {hist : List Obs} {s : (StoresR C)} {res : ℕ × (StoresR C)}, fuel₁ ≤
  fuel₂ → execute obs p fuel₁ hist s = some res → execute obs p fuel₂ hist s = some res := fun {fuel₁} => by
 induction fuel₁ with
 | zero => { intro _ _ _ _ _ h; simp [execute] at h } | succ n ih => {
 intro fuel₂ hist s res hle h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hle; rw [show m + (n + 1) = (m + n) +
 1 by omega]; simp only [execute] at h ⊢; cases hp : p (obs s.ram :: hist) with
 | none => { simpa [hp] using h }
 | some a => { rw [hp] at h;
               cases hex : execute obs p n (obs s.ram :: hist) (a.perform s) with
               | none => { simp [hex] at h }
               | some r0 => { dsimp only at h ⊢; rw [hex] at h; rw [ih (Nat.le_add_left n m) hex]; exact h } } }
private noncomputable def cBase (C : Config) : ℝ := (B12 C) ^ (2 * (cB C)) * (4 : ℝ) ^ (cB C)
private theorem p4LeB (C : Config) : (4 : ℝ) ^ (cB C) ≤ cBase C := by
 unfold cBase; have hnn : 0 ≤ (MB C) := (by pzt); exact le_mul_of_one_le_left (by pzt) (one_le_pow₀ (by linarith))
private theorem cIOInv {C : Config} (g : (PermR C)) (E' : Finset (PermR C)) (P P' : (StoresR C)) (w : Window C) (gen
  gen' : ℕ → ℕ) (nG : ℕ) (z4 : GOInv C g E' P gen) (hnw : ∀ d, d ∉ wA w → P'.disk d = P.disk d ∧ gen' d = gen d) (z1 : ∀
  d, (P.disk d).isSome → gen d < nG) (z0 : ∀ d ∈ wA w, gen' d = nG) (z2 : ∀ d₁ d₂ x₁ x₂, d₁ ∈ wA w → d₂ ∈ wA w → P'.disk
  d₁ = some x₁ → P'.disk d₂ = some x₂ → ∀ π₁ ∈ E', ∀ π₂ ∈ E', decide (π₁ (g x₁) ≤ π₁ (g x₂)) = decide (π₂ (g x₁) ≤ π₂ (g
  x₂))) : GOInv C g E' P' gen' := by
 intro d₁ d₂ x₁ x₂ hx₁ hx₂ hb hgen π₁ hπ₁ π₂ hπ₂; by_cases hw₁ : d₁ ∈ wA w; {
 have hg₁ := z0 d₁ hw₁; have hw₂ : d₂ ∈ wA w := (by {
 by_contra hn₂; have z5 : (P.disk d₂).isSome := (by { rw [← (hnw d₂ hn₂).1, hx₂]; simp }); exact Nat.ne_of_lt (z1 d₂
 z5) (by { rw [← (hnw d₂ hn₂).2, ← hgen, hg₁] }) }); exact decide_eq_decide.mp (z2 d₁ d₂ x₁ x₂ hw₁ hw₂ hx₁ hx₂ π₁ hπ₁ π₂
 hπ₂) }; {
 have hw₂ : d₂ ∉ wA w := fun hw2 => (by {
 have z3 : (P.disk d₁).isSome := (by { rw [← (hnw d₁ hw₁).1, hx₁]; simp }); exact Nat.ne_of_lt (z1 d₁ z3) (by {
 rw [← (hnw d₁ hw₁).2, hgen, z0 d₂ hw2] }) }); exact z4 d₁ d₂ x₁ x₂ ((hnw d₁ hw₁).1 ▸ hx₁) ((hnw d₂ hw₂).1 ▸
 hx₂) hb ((hnw d₁ hw₁).2 ▸ (hnw d₂ hw₂).2 ▸ hgen) π₁ hπ₁ π₂ hπ₂ }
private theorem cIOCalc (C : Config) (P P' : (StoresR C)) (gen gen' : ℕ → ℕ) (S S' : Finset ℕ) (B_scale : ℝ) (rC :
  (PermR C) → ℕ) (E : Finset (PermR C)) (z4 : ∀ π₀ ∈ E, 1 ≤ rC π₀) (z3 : ∑ π₀ ∈ E, (cBase C)⁻¹ ^ (rC π₀ - 1) ≤ B_scale *
  φD C P'.disk gen' S') (z2 : B_scale * φD C P'.disk gen' S' ≤ cBase C * φD C P.disk gen S) : ∑ π₀ ∈ E, (cBase
  C)⁻¹ ^ rC π₀ ≤ φD C P.disk gen S := by
 have z0 : 0 < cBase C := (by { unfold cBase; have h12 : 0 < (B12 C) := (by pzt); pzt }); have z1 : ∑ π₀ ∈ E, (cBase
 C)⁻¹ ^ rC π₀ = (cBase C)⁻¹ * ∑ π₀ ∈ E, (cBase C)⁻¹ ^ (rC π₀ - 1) := (by {
 rw [mul_sum]; refine sum_congr rfl fun π₀ hπ₀ => ?_; have hc1 := z4 π₀ hπ₀; rw [← pow_succ', show rC π₀ - 1 + 1 =
 rC π₀ by omega] }); rw [z1]; exact ((mlml z3 (by pzt)).trans (mlml z2 (by pzt))).trans_eq (by {
 rw [← mul_assoc, inv_mul_cancel₀ z0.ne', one_mul] })
private theorem cIOPres {C : Config} (P P' : (StoresR C)) (w : Window C) (gen : ℕ → ℕ) (nG : ℕ) (S : Finset ℕ) (z1 : ∀
  d, d ∉ wA w → P'.disk d = P.disk d) (z0 : ∀ d, (P.disk d).isSome → gen d < nG) (z2 : DSup C P S) :
  let gen' := fun d => if d ∈ wA w then nG else gen d;
  let S' := insert (w.base / (cB C)) (insert (w.base / (cB C) + 1) S); (∀ d, d ∉ wA w → P'.disk d = P.disk d ∧ gen' d =
   gen d) ∧ (∀ d, d / (cB C) ≠ w.base / (cB C) → d / (cB C) ≠ w.base / (cB C) + 1 → P'.disk d = P.disk d ∧ gen' d = gen
   d) ∧ (∀ d, (P'.disk d).isSome → gen' d < nG + 1) ∧ DSup C P' S' := by
 refine ⟨fun d hn => ⟨z1 d hn, by simp [hn]⟩, fun d hb0 hb1 => ⟨z1 d fun hw => by {
 rcases wADiv w hw with h | h <;> contradiction },
 by { simp [show d ∉ wA w from fun hw => by { rcases wADiv w hw with h | h <;> contradiction }] }⟩, fun d hd => ?_,
 fun d hd => ?_⟩; {
 by_cases hw : d ∈ wA w; { simp [hw] };
 { simp only [hw, ↓reduceIte]; exact (z0 d (z1 d hw ▸ hd)).trans (Nat.lt_succ_self _) } }; {
 by_cases hw : d ∈ wA w; { rcases wADiv w hw with h | h <;> simp [h] };
 { exact mem_insert_of_mem (mem_insert_of_mem (z2 d (z1 d hw ▸ hd))) } }
private theorem cmp_tree_sum (C : Config) (g : (PermR C)) (p : Policy C (((FM C) → Bool) × ((FM C) → (FM C) →
  Bool))) : ∀ (fuel : ℕ) (rC : (PermR C) → ℕ) (hist : List (((FM C) → Bool) × ((FM C) → (FM C) → Bool))) (P :
  (StoresR C)) (gen : ℕ → ℕ) (nG : ℕ) (S : Finset ℕ) (E : Finset (PermR C)), (∀ d, (P.disk d).isSome → gen d <
  nG) → DSup C P S → GOInv C g E P gen → (∀ π₁ ∈ E, ∀ π₂ ∈ E, (cmpC C) (mRam ⇑(π₁ * g) P.ram) = (cmpC C) (mRam ⇑(π₂ * g)
  P.ram)) → (∀ π₀ ∈ E, ∃ t, execute (cmpC C) p fuel hist (mSt (π₀ * g) P) = some (rC π₀, t) ∧ ∀ i : (FR C), t.disk i.val
  = some i) → ∑ π₀ ∈ E, (cBase C)⁻¹ ^ rC π₀ ≤ φD C P.disk gen S := by classical {
 intro fuel; induction fuel with
 | zero => {
 intro rC hist P gen nG S E _ _ _ _ hrun; by_cases hEe : E.Nonempty;
 { obtain ⟨π₀, hπ₀⟩ := hEe; obtain ⟨_, h1, _⟩ := hrun π₀ hπ₀; simp [execute] at h1 };
 { rw [not_nonempty_iff_eq_empty.mp hEe, sum_empty]; exact (by pzt : (0 : ℝ) ≤ 1).trans (le1φD C P.disk gen S) } }
 | succ fuel ih => {
 intro rC hist P gen nG S E z7 hSup hInv hRamObs hrun; by_cases hEe : E.Nonempty; {
 obtain ⟨π_rep, hπ_rep⟩ := hEe; let obs0 := (cmpC C) (mRam ⇑(π_rep * g) P.ram); have z3 : ∀ π₀ ∈ E, (cmpC C) (mRam ⇑(π₀
 * g) P.ram) = obs0 := fun π₀ hπ₀ => hRamObs π₀ hπ₀ π_rep hπ_rep; have z0 : ∀ π₀ : (PermR C), (mSt (π₀ * g) P).ram =
 mRam ⇑(π₀ * g) P.ram := fun _ => rfl; cases hp : p (obs0 :: hist) with
 | none => {
 have hE1 : E.card ≤ 1 := card_le_one.mpr fun π₁ hπ₁ π₂ hπ₂ => (by {
 obtain ⟨t₁, he₁, hd₁⟩ := hrun π₁ hπ₁; obtain ⟨t₂, he₂, hd₂⟩ := hrun π₂ hπ₂; simp only [execute, z0, z3 _ hπ₁, hp,
 oSIeq, pMIeq] at he₁; simp only [execute, z0, z3 _ hπ₂, hp, oSIeq, pMIeq] at he₂; refine mul_right_cancel (b :=
 g) (inv_injective (Perm.ext fun i => ?_)); have hi₁ := hd₁ i; have hi₂ := hd₂ i; rw [← he₁.2] at hi₁;
 rw [← he₂.2] at hi₂; simp only [mSt, map_eq_some_iff] at hi₁ hi₂; obtain ⟨x, hPx, hx₁⟩ := hi₁; obtain ⟨y, hPy, hy₂⟩ :=
 hi₂; rw [hPx] at hPy; obtain rfl := oInj hPy; exact (hx₁ ▸ symm_apply_apply (π₁ * g) x).trans (hy₂ ▸ symm_apply_apply
 (π₂ * g) x).symm }); have z8 : ∀ π₀ ∈ E, rC π₀ = 0 := fun π₀ hπ₀ => (by {
 obtain ⟨_, he, _⟩ := hrun π₀ hπ₀; simp only [execute, z0, z3 _ hπ₀, hp, oSIeq, pMIeq] at he; exact he.1.symm });
 exact ((sum_congr rfl fun π₀ hπ₀ => show (cBase C)⁻¹ ^ rC π₀ = (1 : ℝ) by simp [z8 π₀ hπ₀]).trans_le (by {
 simp; emc hE1 })).trans (le1φD C P.disk gen S) }
 | some a => {
 have z12 : ∀ π₀ ∈ E, a.cost ≤ rC π₀ ∧ ∃ t, execute (cmpC C) p fuel (obs0 :: hist) (mSt (π₀ * g) (a.perform P)) =
 some (rC π₀ - a.cost, t) ∧ ∀ i : (FR C), t.disk i.val = some i := fun π₀ hπ₀ => (by {
 obtain ⟨t, he, hd⟩ := hrun π₀ hπ₀; simp only [execute, z0, z3 π₀ hπ₀, hp] at he; rw [mStPerf];
 cases hex : execute (cmpC C) p fuel (obs0 :: hist) (a.perform (mSt (π₀ * g) P)) with
 | none => { rw [hex] at he; simp at he } | some res => {
 rw [hex] at he; simp at he; obtain ⟨hc, rfl⟩ := he; exact ⟨by omega, res.2, by { rw [← hc, add_sub_cancel_left] },
 hd⟩ } }); have z1 : ∀ π₀ ∈ E, ∃ t, execute (cmpC C) p fuel (obs0 :: hist) (mSt (π₀ * g) (a.perform P)) = some (rC π₀ -
 a.cost, t) ∧ ∀ i : (FR C), t.disk i.val = some i := fun π₀ hπ₀ => (z12 π₀ hπ₀).2; have z2 : ∀ π₀ ∈ E, a.cost ≤ rC π₀ :=
 fun π₀ hπ₀ => (z12 π₀ hπ₀).1; cases a with
 | rearrange src => {
 have hRam' : ∀ π₁ ∈ E, ∀ π₂ ∈ E, (cmpC C) (mRam ⇑(π₁ * g) ((aR src).perform P).ram) = (cmpC C) (mRam ⇑(π₂ * g) ((aR
 src).perform P).ram) := fun π₁ hπ₁ π₂ hπ₂ => Prod.ext (funext fun j => by {
 rcases hsi : src j with _ | a <;> simp [comparisons, mRam, Action.perform, hsi] }) (funext fun i => funext fun j =>
 (by {
 rcases hsi : src i with _ | i' <;> rcases hsj : src j with _ | j' <;> simp [comparisons, mRam, Action.perform, hsi,
 hsj]; simpa [comparisons, mRam] using congrArg (fun c => c.2 i' j') (hRamObs π₁ hπ₁ π₂ hπ₂) })); exact ih rC (obs0 ::
 hist) ((aR src).perform P) gen nG S E z7 hSup hInv hRam' z1 }
 | output w erase => {
 let P' := (aO w erase).perform P; let gen' := fun d => if d ∈ wA w then nG else gen d; let b₀ := w.base / (cB C);
 let b₁ := b₀ + 1; let S' := insert b₀ (insert b₁ S); obtain ⟨hnw, z11, z7', hSup'⟩ := cIOPres P P' w gen nG S (fun d hn
 => (by {
 dsimp only [P', Action.perform]; exact extAp _ _ _ fun ⟨i,
 hi⟩ => by { subst hi; exact hn (mIof _ (mUv _)) } })) z7 hSup;
 have hInv' := cIOInv g E P P' w gen gen' nG hInv hnw z7 (fun d hd
 => by simp [gen', hd]) fun d₁ d₂ x₁ x₂ hw₁ hw₂ hx₁ hx₂ π₁ hπ₁ π₂ hπ₂ => (by {
 rcases mImp hw₁ with ⟨i₁, _, rfl⟩; rcases mImp hw₂ with ⟨i₂, _, rfl⟩; have hp' : ∀ i, P'.disk (w.address i) =
 P.ram (w.ram i) := fun i => (by { dsimp only [P', Action.perform]; exact w.address_injective.extend_apply _ _ _ });
 simpa [comparisons, mRam, (hp' i₁) ▸ hx₁, (hp' i₂) ▸ hx₂] using congrArg (fun c => c.2 (w.ram i₁) (w.ram i₂)) (hRamObs
 π₁ hπ₁ π₂ hπ₂) });
 have hRam' : ∀ π₁ ∈ E, ∀ π₂ ∈ E, (cmpC C) (mRam ⇑(π₁ * g) P'.ram) = (cmpC C) (mRam ⇑(π₂ * g) P'.ram) :=
 fun π₁ hπ₁ π₂ hπ₂ => (by {
 have z9 : ∀ j, P'.ram j = P.ram j ∨ P'.ram j = none := fun j => (by {
 by_cases hj : ∃ i, w.ram i = j; {
 obtain ⟨i, rfl⟩ := hj; have ha : P'.ram (w.ram i) = if erase then none else P.ram (w.ram i) := (by {
 dsimp only [P', Action.perform]; exact w.ram.injective.extend_apply _ _ _ }); cases erase <;> simp [ha] };
 { left; dsimp only [P', Action.perform]; exact extAp _ _ _ hj } });
 refine Prod.ext (funext fun j => by { rcases z9 j with h | h <;> simp [comparisons, mRam, h] }) (funext fun j₁ =>
 funext fun j₂ => ?_);
 rcases z9 j₁ with h1 | h1 <;> rcases z9 j₂ with h2 | h2 <;> simp [comparisons, mRam, h1, h2]; simpa [comparisons, mRam,
 h1, h2] using congrArg (fun c => c.2 j₁ j₂) (hRamObs π₁ hπ₁ π₂ hπ₂) });
 have z5 := φD2 C P P' gen gen' S b₀ b₁ 1 1 zero_le_one zero_le_one (by omega) hSup (by {
 simpa using φBOut w P.disk P'.disk gen gen' nG b₀ (fun d _ => hnw d) z7 (fun d hd => by simp [gen', hd]) }) (by {
 simpa using φBOut w P.disk P'.disk gen gen' nG b₁ (fun d _ => hnw d) z7 (fun d hd => by simp [gen', hd]) }) z11;
 exact cIOCalc C P P' gen gen' S S' 1 rC E (fun π₀ hπ₀ => by { simpa [Action.cost] using z2 π₀ hπ₀ }) (by {
 simpa using ih (fun π₀ => rC π₀ - 1) (obs0 :: hist) P' gen' (nG +
 1) S' E z7' hSup' hInv' hRam' fun π₀ hπ₀ => by { dsimp only [P']; simpa [Action.cost] using z1 π₀ hπ₀ } }) (by {
 have := p4LeB C; have := le1φD C P.disk gen S; nlinarith [z5] }) }
 | input w erase => {
 let P' := (aI w erase).perform P; let gen' := fun d => if d ∈ wA w then nG else gen d; let b₀ := w.base / (cB C);
 let b₁ := b₀ + 1; let S' := insert b₀ (insert b₁ S); obtain ⟨hnw, z11, z7', hSup'⟩ := cIOPres P P' w gen nG S (fun d hn
 => (by {
 dsimp only [P', Action.perform]; exact extAp _ _ _ fun ⟨i,
 hi⟩ => by { subst hi; exact hn (mIof _ (mUv _)) } })) z7 hSup; let z10 (π₀ : (PermR C)) := (cmpC C) (mRam ⇑(π₀ * g)
 P'.ram); have z6 : ∀ σ ∈ E.image z10, ∑ π₀ ∈ E.filter (fun π => z10 π = σ), (cBase C)⁻¹ ^ (rC π₀ - 1) ≤
 φD C P'.disk gen' S' := fun σ _ => (by {
 let Eσ := E.filter (fun π => z10 π = σ); exact ih (fun π₀ => rC π₀ - 1) (obs0 :: hist) P' gen' (nG +
 1) S' Eσ z7' hSup' (cIOInv g Eσ P P' w gen gen' nG (fun d₁ d₂ x₁ x₂ hx₁ hx₂ hb hg π₁ h₁ π₂ h₂ => hInv d₁ d₂ x₁ x₂ hx₁
 hx₂ hb hg π₁ (mfmp h₁).1 π₂ (mfmp h₂).1) hnw z7 (fun d hd
 => by simp [gen', hd]) fun d₁ d₂ x₁ x₂ hw₁ hw₂ hx₁ hx₂ π₁ hπ₁ π₂ hπ₂ => (by {
 rcases mImp hw₁ with ⟨i₁, _, hi₁⟩; rcases mImp hw₂ with ⟨i₂, _, hi₂⟩; have hrm : ∀ i d, w.address i = d → P'.ram (w.ram
 i) = P.disk d ∧ P'.disk (w.address i) = if erase then none else P.disk (w.address i) := fun i d hd => ⟨by {
 dsimp only [P', Action.perform]; rw [← hd]; exact w.ram.injective.extend_apply _ _ _ },
 by { dsimp only [P', Action.perform]; exact w.address_injective.extend_apply _ _ _ }⟩; have hdeq : ∀ i d x,
 w.address i = d → P'.disk d = some x → (P'.disk (w.address i) = if erase then none else P.disk (w.address
 i)) → P.disk d = some x := fun i d x hi hx hact => (by {
 rw [← hi] at hx ⊢; cases he : erase <;> simp only [he, fEqT, ↓reduceIte] at hact; exact hact.symm.trans hx;
 simp [hact] at hx }); simpa [z10, comparisons, mRam, (hrm i₁ d₁ hi₁).1.trans (hdeq i₁ d₁ x₁ hi₁ hx₁ (hrm i₁ d₁ hi₁).2),
 (hrm i₂ d₂ hi₂).1.trans (hdeq i₂ d₂ x₂ hi₂ hx₂ (hrm i₂ d₂ hi₂).2)] using congrArg (fun c => c.2 (w.ram i₁) (w.ram
 i₂)) ((mfmp hπ₁).2.trans (mfmp hπ₂).2.symm) })) (fun π₁ h1 π₂ h2 => (mfmp h1).2.trans (mfmp h2).2.symm) (fun π₀ hπ₀
 => by { dsimp only [P']; simpa [Action.cost] using z1 π₀ (mfmp hπ₀).1 }) });
 have z4 : ∀ d, d ∈ wA w → (erase = true → P'.disk d = none) ∧ (erase = false → P'.disk d = P.disk d ∧ gen' d = nG) :=
 fun d hd => (by {
 rcases mImp hd with ⟨i, _, rfl⟩; have hact : P'.disk (w.address i) = if erase then none else P.disk (w.address
 i) := (by { dsimp only [P', Action.perform]; exact w.address_injective.extend_apply _ _ _ }); exact ⟨fun ht
 => by simp [hact, ht], fun hf => ⟨by simp [hact, hf], by simp [gen', hd]⟩⟩ });
 let W₀ := bSlots (cB C) P.disk b₀ ∩ wA w; let W₁ := bSlots (cB C) P.disk b₁ ∩ wA w;
 have z5 := φD2 C P P' gen gen' S b₀ b₁ (mF W₀ gen) (mF W₁ gen) (le_trans zero_le_one (le1mF W₀ gen)) (le_trans
 zero_le_one (le1mF W₁ gen)) (by omega) hSup (φBIn w erase P.disk P'.disk gen gen' nG b₀ (fun d _ => hnw d) (fun d hd _
 => z4 d hd) z7) (φBIn w erase P.disk P'.disk gen gen' nG b₁ (fun d _ => hnw d) (fun d hd _ => z4 d hd) z7) z11;
 refine cIOCalc C P P' gen gen' S S' ((B12 C) ^ (2 * (cB C)) * (mF W₀ gen * mF W₁ gen)) rC E (fun π₀ hπ₀ => by {
 simpa [Action.cost] using z2 π₀ hπ₀ }) (by {
 rw [← sum_fiberwise_of_maps_to (fun π hπ => mIof z10 hπ)]; exact ((sum_le_sum z6).trans (by {
 rw [sum_const, nsmul_eq_mul] })).trans ((mlmr (inBrBd g E P w erase gen hInv hRamObs) (le_trans zero_le_one (le1φD C
 P'.disk gen' S'))).trans_eq (by ring)) }) (by {
 rw [show cBase C = (B12 C) ^ (2 * (cB C)) * (4 : ℝ) ^ (cB C) by { unfold cBase; ring }, mul_assoc]; exact (mlml z5
 (by pzt)).trans_eq (by ring) }) } } };
 { rw [not_nonempty_iff_eq_empty.mp hEe, sum_empty]; exact (by pzt : (0 : ℝ) ≤ 1).trans (le1φD C P.disk gen S) } } }
private theorem ltCDiv {d N B : ℕ} (hB : 1 ≤ B) (hd : d < N) : d / B < cDiv N B := by
 unfold cDiv; have hdiv := div_add_mod d B; have hlt : (d / B + 1) * B ≤ N + B - 1 := (by {
 have := mod_lt d hB; rw [Nat.add_mul, Nat.one_mul, nMC (d / B) B]; omega }); exact (le_div_iff_mul_le hB).mpr hlt
private theorem logS0Ge (C : Config) (hge : 32 * (cB C) ≤ (cN C)) : ((cN C) : ℝ) / 2 * (lNB C) ≤ log ((univ.image (sBP
  C)).card : ℝ) := by
 have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have hNB32 : (32 : ℝ) ≤ (NB C) := (le_div_iff₀ hB).mpr (by emc hge);
 have z1 : (pNB C) ≤ (((cN C) : ℝ) / (3 * (cB C))) ^ 2 := (by {
 have hX : (4 : ℝ) ≤ ((cN C) : ℝ) / (3 * (cB C)) := (by {
 rw [show ((cN C) : ℝ) / (3 * (cB C)) = (NB C) / 3 by ring]; linarith }); rw [show (1 : ℝ) + (NB C) = 1 + 3 * (((cN C) :
 ℝ) / (3 * (cB C))) by ring]; nlinarith [hX] }); have z2 := lLeL (by linarith : 0 < (pNB C)) z1; rw [log_pow] at z2;
 have z0 : (0 : ℝ) < (cN C) := cPos' (by { have := (bPos C); omega }); have z3 := lLeL (pow_pos (div_pos z0 (by pzt))
 _) (S0CardGe C); rw [log_pow] at z3; nlinarith
private theorem scMulLog (C : Config) : (sSc C) * ((cB C) * (lMB C)) = (cN C) * (lNB C) := by
 have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have z0 : 0 < (lMB C) := log_pos (by {
 have : (1 : ℝ) ≤ (MB C) := (one_le_div hB).mpr (by emc C.block_le); linarith }); unfold sortingScale; rw [show ((NB C)
 * (lNB C) / (lMB C)) * ((cB C) * (lMB C)) = ((NB C) * (cB C)) * (lNB C) * ((lMB C) / (lMB C)) by ring,
 div_mul_cancel₀ _ hB.ne', div_self z0.ne', mul_one]
private theorem avgGeLow (C : Config) (cost : (PermR C) → ℕ) (K₀ : ℕ) (z6 : ℝ) (z4 : 0 ≤ z6) (hK₀ : z6 ≤ (K₀ : ℝ) +
  1) (z9 : letI := Classical.decPred (HBlock C); ∀ g ∈ univ.filter (fun g : (PermR C) => HBlock C g), (((univ.image (sBP
  C)).filter fun π₀ => cost (π₀ * g) ≤ K₀).card : ℝ) ≤ ((univ.image (sBP C)).card : ℝ) / 2) : (1 / 2 : ℝ) * z6 ≤
  average C cost := by classical {
 let S0 := univ.image (sBP C); let H := univ.filter (fun g : (PermR C) => HBlock C g); obtain ⟨hinj, z5, _⟩ :=
 S0Coset C; have z7 : ∀ g ∈ H, ∑ π₀ ∈ S0, (cost (π₀ * g) : ℝ) ≥ (1 / 2 : ℝ) * z6 * (S0.card : ℝ) := fun g hg => (by {
 let Low := S0.filter fun π₀ => cost (π₀ * g) ≤ K₀; let High := S0.filter fun π₀ => K₀ + 1 ≤ cost (π₀ * g);
 have hU : Low ∪ High = S0 := (by {
 ext π; simp only [Low, High, mem_union, mem_filter]; exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1), fun h
 => by { by_cases hc : cost (π * g) ≤ K₀; exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, by omega⟩ }⟩ }); have z3 : (S0.card :
 ℝ) / 2 ≤ (High.card : ℝ) := (by {
 have : (Low.card : ℝ) + (High.card : ℝ) = (S0.card : ℝ) := (by {
 emc (by { rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega), hU]  }: Low.card + High.card =
 S0.card) }); linarith [z9 g hg] }); have hs1 : (High.card : ℝ) * ((K₀ : ℝ) + 1) ≤ ∑ π₀ ∈ S0, (cost (π₀ * g) : ℝ) :=
 (by {
 have := (sum_le_sum fun π₀ hπ₀ => by emc (mfmp hπ₀).2 : ∑ _π₀ ∈ High, ((K₀ : ℝ) + 1) ≤ ∑ π₀ ∈ High, (cost (π₀ * g) :
 ℝ)).trans (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => cast_nonneg _); rw [sum_const,
 nsmul_eq_mul] at this; exact this }); nlinarith [mul_le_mul z3 hK₀ z4 (by pzt), hs1] }); have z0 : (1 / 2 :
 ℝ) * z6 * (S0.card * H.card : ℝ) ≤ ∑ π : (PermR C), (cost π : ℝ) := (by {
 have z2 : ∑ x ∈ S0 ×ˢ H, (cost (x.1 * x.2) : ℝ) = ∑ π : (PermR C), (cost π : ℝ) := (by {
 rw [← Finset.sum_image (g := fun x : (PermR C) × (PermR C) => x.1 * x.2) (f := fun π => (cost π : ℝ)) hinj];
 exact Finset.sum_subset (Finset.subset_univ _) fun π _ hnot => False.elim (hnot (z5 (mUv π))) }); rw [← z2,
 Finset.sum_product_right]; exact (le_of_eq (by { rw [sum_const, nsmul_eq_mul]; ring })).trans (sum_le_sum z7) });
 have z1 : S0.card * H.card = Fintype.card (PermR C) := (by {
 rw [← card_product, ← card_image_of_injOn hinj]; exact congrArg Finset.card (eq_univ_iff_forall.mpr fun π => z5 (mUv
 π)) }); unfold average; rw [le_div_iff₀ (cPos' Fintype.card_pos)]; have z8 : (S0.card : ℝ) * (H.card :
 ℝ) = (Fintype.card (PermR C) : ℝ) := (by emc z1); rw [← z8]; nlinarith [z0] }
private theorem s0_pow_le_half (C : Config) (hge : 32 * (cB C) ≤ (cN C)) (K₀ : ℕ) (B : ℝ) (z6 : 0 < B) (hKm : (K₀ : ℝ) *
  log B ≤ (1 / 4 : ℝ) * (cN C) * (lNB C)) : B ^ K₀ ≤ ((univ.image (sBP C)).card : ℝ) / 2 := by
 have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have z3 := logS0Ge C hge; have z2 : (0 : ℝ) < (univ.image (sBP
 C)).card := (by {
 have z0 : (0 : ℝ) < (((cN C) : ℝ) / (3 * (cB C))) ^ (cN C) := pow_pos (div_pos (cPos' (by { have := (bPos C); omega }))
 (by pzt)) _; linarith [S0CardGe C, z0] }); have z5 : log 2 ≤ 1 := (lLeL (by norm_num) (by {
 linarith [add_one_le_exp (1 : ℝ)]  }: (2 : ℝ) ≤ exp 1)).trans (by rw [log_exp]); have z7 : (32 : ℝ) ≤ (cN C) := (by {
 emc le_trans (Nat.le_mul_of_pos_right 32 (bPos C)) hge }); have z4 : (1 : ℝ) ≤ (lNB C) := (log_exp
 1).symm.le.trans (lLeL (exp_pos 1) (by {
 have := (le_div_iff₀ hB).mpr (by emc hge : (32 : ℝ) * (cB C) ≤ (cN C)); linarith [re1Le4] })); have z1 : (32 :
 ℝ) ≤ ((cN C) : ℝ) * (lNB C) := (by { simpa using mul_le_mul z7 z4 zero_le_one (by pzt) }); exact (log_le_log_iff
 (pow_pos z6 K₀) (half_pos z2)).mp (by { rw [log_pow, log_div z2.ne' (by norm_num)]; linarith [z3, z5, z1] })
private theorem cLbPow (C : Config) (hge : 32 * (cB C) ≤ (cN C)) (K₀ : ℕ) (hK₀_le : (K₀ : ℝ) ≤ (1 / 48 : ℝ) *
  (sSc C)) : (cBase C) ^ K₀ ≤ ((univ.image (sBP C)).card : ℝ) / 2 := by
 have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have hm_ge1 : (1 : ℝ) ≤ (MB C) := (one_le_div
 hB).mpr (by emc C.block_le); have z0 : cBase C ≤ (pMB C) ^ (12 * (cB C)) := (by {
 unfold cBase; have h1p : (2 : ℝ) ≤ (pMB C) := (by linarith); have h24 : (B12 C) ≤ (pMB C) ^ 5 := (by {
 have := pLePL (by norm_num) h1p 4; norm_num at this; nlinarith }); have h4 : (4 : ℝ) ≤ (pMB C) ^ 2 := (by {
 have := pLePL (by norm_num) h1p 2; norm_num at this; exact this }); refine (mul_le_mul (pLePL (by pzt) h24 _) (pLePL
 (by pzt) h4 _) (by pzt) (by pzt)).trans_eq ?_; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring });
 have z1 : 0 < cBase C := lt_of_lt_of_le (by pzt) (p4LeB C); have hlp := lLeL z1 z0; rw [log_pow, cast_mul,
 Nat.cast_ofNat] at hlp; have hsc := scMulLog C; have h1 : (K₀ : ℝ) * ((12 : ℝ) * (cB C) * (lMB C)) ≤ (1 / 4 :
 ℝ) * (cN C) * (lNB C) := (mlmr hK₀_le (mul_nonneg (by pzt) (lNn (by linarith)))).trans (by {
 rw [show ((1 / 48 : ℝ) * (sSc C)) * ((12 : ℝ) * (cB C) * (lMB C)) = (1 / 4 : ℝ) * ((sSc C) * ((cB C) *
 (lMB C))) by ring, hsc]; exact le_of_eq (by ring) }); exact s0_pow_le_half C hge K₀ (cBase C) z1 (le_trans (mlml hlp
 (cast_nonneg K₀)) h1)
private theorem cmp_lb (C : Config) (p : Policy C (((FM C) → Bool) × ((FM C) → (FM C) → Bool))) (cost : (PermR C) →
  ℕ) (hs : SortsAtCost C (cmpC C) p cost) (hN : 16 ≤ (cN C)) (hM : 2 ≤ (cM C)) : (1 / 400 : ℝ) * (sSc C) ≤
  average C cost := by classical {
 by_cases hlt : (cN C) < 32 * (cB C); { exact smNAvgLb C (cmpC C) p cost hs hN hM hlt };
 have z9 : 32 * (cB C) ≤ (cN C) := le_of_not_gt hlt; have z6 : 0 ≤ (sSc C) := (div_nonneg (cast_nonneg _) (cPos'
 (bPos C)).le).trans (sScGe C); let K₀ : ℕ := Nat.floor ((1 / 48 : ℝ) * (sSc C)); have hK₀_le : (K₀ : ℝ) ≤ (1 / 48 :
 ℝ) * (sSc C) := Nat.floor_le (mul_nonneg (by norm_num) z6); have hK₀_ge : (1 / 96 : ℝ) * (sSc C) ≤ (K₀ :
 ℝ) + 1 := (by { have := Nat.lt_floor_add_one ((1 / 48 : ℝ) * (sSc C)); linarith }); have z0 := cLbPow C z9 K₀ hK₀_le;
 have hlow : ∀ g ∈ univ.filter (fun g : (PermR C) => HBlock C g), (((univ.image (sBP C)).filter fun π₀ => cost (π₀ * g)
 ≤ K₀).card : ℝ) ≤ ((univ.image (sBP C)).card : ℝ) / 2 := fun g hg => (by {
 let S0 := univ.image (sBP C); obtain ⟨_, _, z5⟩ := S0Coset C;
 let F_max := univ.sup' univ_nonempty fun π : (PermR C) => cCho (hs π); have z3 : ∀ π₀ ∈ S0, ∃ t,
 execute (cmpC C) p F_max [] (mSt (π₀ * g) (file C id)) = some (cost (π₀ * g), t) ∧ ∀ i : (FR C), t.disk i.val =
 some i := fun π₀ _ => (by {
 obtain ⟨t, hex, _, z8⟩ := cSpe (hs (π₀ * g)); exact ⟨t,
 (by simp [mSt, file] : mSt (π₀ * g) (file C id) = file C (π₀ * g)) ▸ exMono (cmpC C) p (Finset.le_sup' _ (mUv _)) hex,
 z8⟩ }); let S_init := range (cDiv (cN C) (cB C)); have z2 : DSup C (file C id) S_init := fun d hd => (by {
 simp only [file] at hd; split_ifs at hd with h; exact mem_range.mpr (ltCDiv (bPos C) h); simp at hd });
 have z1 : GOInv C g S0 (file C id) (fun _ => 0) := fun d₁ d₂ x₁ x₂ hx₁ hx₂ hb _ π₁ hπ₁ π₂ hπ₂ => (by {
 simp only [file] at hx₁ hx₂; by_cases h1 : d₁ < (cN C) <;> [skip; (simp [h1] at hx₁)]; by_cases h2 : d₂ <
 (cN C) <;> [skip; (simp [h2] at hx₂)]; obtain rfl := oInj (by simpa [h1] using hx₁ : some (id ⟨d₁, h1⟩) = some x₁);
 obtain rfl := oInj (by simpa [h2] using hx₂ : some (id ⟨d₂, h2⟩) = some x₂); have hgx : (g ⟨d₁, h1⟩).val / (cB C) = (g
 ⟨d₂, h2⟩).val / (cB C) := (by { have hg' := (mfmp hg).2; rw [hg' ⟨d₁, h1⟩, hg' ⟨d₂, h2⟩]; exact hb });
 rcases lt_trichotomy (g ⟨d₁, h1⟩) (g ⟨d₂, h2⟩) with hlt' | heq' | hgt';
 { simp [(z5 π₁ hπ₁ _ _ hgx hlt').le, (z5 π₂ hπ₂ _ _ hgx hlt').le] }; { simp [heq'] }; {
 have h1' := z5 π₁ hπ₁ _ _ hgx.symm hgt'; have h2' := z5 π₂ hπ₂ _ _ hgx.symm hgt'; simp [not_le_of_gt h1',
 not_le_of_gt h2'] } }); have z10 := cmp_tree_sum C g p F_max (fun π₀ => cost (π₀ * g)) [] (file C id) (fun _ =>
 0) 1 S_init S0 (fun _ _ => Nat.zero_lt_one) z2 z1 (fun _ _ _ _ => by { simp [comparisons, mRam, file] }) z3;
 have z7 : φD C (file C id).disk (fun _ => 0) S_init = 1 := prod_eq_one fun b _ => φB1 (cB C) _ _ b 0 fun _ _ => rfl;
 rw [z7] at z10; have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (cB C) := (by {
 simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (bPos C) }); have hbase_ge2 : (2 : ℝ) ≤ cBase C := (by {
 have := p4LeB C; linarith }); have z4 : (0 : ℝ) < (cBase C) ^ K₀ := pow_pos (by linarith) K₀;
 let Low := S0.filter fun π₀ => cost (π₀ * g) ≤ K₀; have z11 : (Low.card : ℝ) * (cBase
 C)⁻¹ ^ K₀ ≤ 1 := ((by simp : (Low.card : ℝ) * (cBase C)⁻¹ ^ K₀ = ∑ _π₀ ∈ Low, _).trans_le (sum_le_sum fun π₀ hπ₀ =>
 pow_le_pow_of_le_one (by pzt) (inv_le_one_of_one_le₀ (by linarith)) (mfmp
 hπ₀).2)).trans ((Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by pzt).trans z10);
 rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ z4] at z11;
 exact (by linarith : (Low.card : ℝ) ≤ (cBase C) ^ K₀).trans z0 }); have havg := avgGeLow C cost K₀ ((1 / 96 : ℝ) *
 (sSc C)) (mul_nonneg (by norm_num) z6) hK₀_ge hlow; linarith }
/-! ### Rank-Aware Permuting Lower Bound (`perm_lb`), `sorting_io_bounds`, & Regime Crossovers -/
private theorem prodEqMul {n : ℕ} (g π₁ π₂ : Perm (Fin n)) (S : Finset (Fin n)) (hS : ∀ x ∈ S, g x ∈ S) (h1 : ∀ i ∈ S, ∀
  j ∈ S, i < j → π₁ i < π₁ j) (h2 : ∀ i ∈ S, ∀ j ∈ S, i < j → π₂ i < π₂ j) (heq : S.image (fun x => π₁ (g x)) = S.image
  (fun x => π₂ (g x))) : ∀ x ∈ S, π₁ x = π₂ x := by
 have z1 : S.image g = S := eq_of_subset_of_card_le (fun y hy => by {
 rcases mImp hy with ⟨x, hx, rfl⟩; exact hS x hx }) (by { rw [card_image_of_injective _ g.injective] });
 have z3 : S.image π₁ = S.image π₂ := (by { rw [← z1]; simpa [Finset.image_image, Function.comp_def] using heq });
 intro x hx;
 have z0 : ∀ (π : Perm (Fin n)), (∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j) → (S.filter (· < x)).card = ((S.image π).filter
 (· < π x)).card := fun π hmono => card_bij (fun y _ => π y) (fun y hy => mfmpr ⟨mIof _ (mfmp hy).1, hmono y (mfmp hy).1
 x hx (mfmp hy).2⟩) (fun _ _ _ _ he => π.injective he) (fun z hz => (by {
 rcases mfmp hz with ⟨hzI, hlt⟩; rcases mImp hzI with ⟨y, hy, rfl⟩; exact ⟨y, mfmpr ⟨hy, by {
 rcases lt_trichotomy y x with h | rfl | h; exact h; exact absurd hlt (lt_irrefl _); exact absurd hlt (not_lt_of_gt
 (hmono x hx y hy h)) }⟩, rfl⟩ })); have z2 : ((S.image π₂).filter (· < π₁ x)).card = ((S.image π₂).filter (· < π₂
 x)).card := (by { conv_lhs => rw [← z3]; exact (z0 π₁ h1).symm.trans (z0 π₂ h2) });
 rcases lt_trichotomy (π₁ x) (π₂ x) with hlt | heq' | hgt; {
 exact absurd z2 (Nat.ne_of_lt (fltCardLt (S.image π₂) (· < π₁ x) (· < π₂ x) (fun _ _ hz => hz.trans hlt) (z3 ▸ mIof _
 hx) (lt_irrefl _) hlt)) }; { exact heq' }; {
 exact absurd z2.symm (Nat.ne_of_lt (fltCardLt (S.image π₂) (· < π₂ x) (· < π₁ x) (fun _ _ hz => hz.trans hgt) (mIof _
 hx) (lt_irrefl _) hgt)) }
private structure PSDesc (N L : ℕ) where
  rS : Finset (Fin N)
  dB : Fin L → Finset (Fin N)
  deriving DecidableEq
private theorem nAdd1Le2p (b : ℕ) : b + 1 ≤ 2 ^ b := by
 induction b with | zero => { simp } | succ b ih => { rw [pow_succ']; omega }
private noncomputable def pBIn (C : Config) (L : ℕ) (desc : PSDesc (cN C) L) : Finset (PSDesc (cN C) L) := by classical
 {
 exact ((((univ : Finset (Fin L × Fin L)) ×ˢ ((desc.rS.powerset.filter (fun U => U.card ≤ (cB C))).biUnion fun U =>
 U.powerset.image fun U₀ => (U, U₀))).image fun ⟨⟨b₀, b₁⟩, ⟨U, U₀⟩⟩ => ⟨desc.rS \ U, fun b => if b = b₀ then desc.dB b ∪
 U₀ else if b = b₁ then desc.dB b ∪ (U \ U₀) else desc.dB b⟩).filter fun d => d.rS.card ≤ (cM C) ∧ ∀ b, (d.dB b).card ≤
 (cB C)) }
private noncomputable def pBOut (C : Config) (L : ℕ) (desc : PSDesc (cN C) L) : Finset (PSDesc (cN C) L) := by classical
 {
 exact ((((univ : Finset (Fin L × Fin L)).biUnion fun p => ((desc.dB p.1).powerset ×ˢ (desc.dB p.2).powerset).image fun
 ⟨U₀, U₁⟩ => (p.1, p.2, U₀, U₁)).image fun ⟨b₀, b₁, U₀, U₁⟩ => ⟨desc.rS ∪ U₀ ∪ U₁, fun b => if b = b₀ then desc.dB b \
 U₀ else if b = b₁ then desc.dB b \ U₁ else desc.dB b⟩).filter fun d => d.rS.card ≤ (cM C) ∧ ∀ b, (d.dB b).card ≤
 (cB C)) }
private noncomputable def pBSteps (C : Config) (L : ℕ) (desc : PSDesc (cN C) L) : Finset (PSDesc (cN C) L) :=
  {desc} ∪ (pBIn C L desc ∪ pBOut C L desc)
private noncomputable def pBSet (C : Config) (L : ℕ) (desc₀ : PSDesc (cN C) L) : ℕ → Finset (PSDesc (cN C) L)
| 0 => {desc₀}
| k + 1 => (pBSet C L desc₀ k).biUnion (pBSteps C L)
private theorem pBStepsLe (C : Config) {L : ℕ} (hL : 1 ≤ L) (hM : (cB C) ≤ (cM C)) (desc : PSDesc (cN C) L) (hc :
  desc.rS.card ≤ (cM C)) (hd : ∀ b, (desc.dB b).card ≤ (cB C)) : ((pBSteps C L desc).card : ℝ) ≤ 3 * (L : ℝ) ^ 2 * (48 *
  (pMB C)) ^ (cB C) := by classical {
 have hB_R : (0 : ℝ) < (cB C) := cPos' (bPos C); have z1 : (1 : ℝ) ≤ 48 * (pMB C) := (by {
 linarith [div_nonneg (cast_nonneg (cM C)) hB_R.le] }); let z4 := desc.rS.powerset.filter (fun U => U.card ≤ (cB C));
 have z0 : (z4.card : ℝ) ≤ (24 * (pMB C)) ^ (cB C) := (by {
 let subs := (range ((cB C) + 1)).biUnion fun k => desc.rS.powersetCard k;
 have hsub : z4 ⊆ subs := fun U hU => mem_biUnion.mpr ⟨U.card, mem_range.mpr (by { have := (mfmp hU).2; omega }),
 mem_powersetCard.mpr ⟨mem_powerset.mp (mfmp hU).1, rfl⟩⟩; have h2 : (subs.card : ℝ) ≤ ∑ k ∈ range ((cB C) + 1),
 (desc.rS.card.choose k : ℝ) := (by {
 have hn : (subs.card : ℝ) ≤ ((∑ k ∈ range ((cB C) + 1), (desc.rS.powersetCard k).card : ℕ) :
 ℝ) := cast_le.mpr card_biUnion_le; push_cast at hn; simpa [card_powersetCard] using hn });
 have z3 : ∑ k ∈ range ((cB C) + 1), (desc.rS.card.choose k : ℝ) ≤ (((cB C) + 1 : ℕ) : ℝ) * (B12 C) ^ (cB C) :=
 (sum_le_sum fun k hk => (cast_le.mpr (choose_le_choose k hc)).trans (ch12Pow (bPos C) hM (by {
 rw [mem_range] at hk; omega }))).trans (by { rw [sum_const, card_range, nsmul_eq_mul] }); have z5 : (((cB C) + 1 : ℕ) :
 ℝ) ≤ (2 : ℝ) ^ (cB C) := (by emc nAdd1Le2p (cB C)); exact (((cast_le.mpr (cLeC hsub)).trans (h2.trans z3)).trans (mlmr
 z5 (by pzt))).trans_eq (by { rw [← mul_pow]; congr 1; ring }) }); have hin_le : ((pBIn C L desc).card : ℝ) ≤ (L :
 ℝ) ^ 2 * (48 * (pMB C)) ^ (cB C) := (by {
 unfold pBIn; refine le_trans (cast_le.mpr ((cLeC (filter_subset _ _)).trans card_image_le)) ?_; rw [card_product,
 card_univ, card_prod, card_fin]; have hbi : (z4.biUnion fun U => U.powerset.image fun U₀ => (U,
 U₀)).card ≤ z4.card * 2 ^ (cB C) := card_biUnion_le.trans ((sum_le_sum fun U hU => show (U.powerset.image fun U₀ => (U,
 U₀)).card ≤ 2 ^ (cB C) from card_image_le.trans (by {
 rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (mfmp hU).2 })).trans (by {
 rw [sum_const, smul_eq_mul] })); have hbiR₀ : ((z4.biUnion fun U => U.powerset.image fun U₀ => (U, U₀)).card :
 ℝ) ≤ (z4.card : ℝ) * (2 : ℝ) ^ (cB C) := (by emc hbi); have z9 : ((z4.biUnion fun U => U.powerset.image fun U₀ => (U,
 U₀)).card : ℝ) ≤ (48 * (pMB C)) ^ (cB C) := (hbiR₀.trans (mlmr z0 (by pzt))).trans_eq (by {
 rw [← mul_pow]; congr 1; ring }); push_cast; rw [show (L : ℝ) * L = (L : ℝ) ^ 2 by ring]; exact mlml z9 (by pzt) });
 have hout_le : ((pBOut C L desc).card : ℝ) ≤ (L : ℝ) ^ 2 * (48 * (pMB C)) ^ (cB C) := (by {
 have z2 : (pBOut C L desc).card ≤ L * L * 4 ^ (cB C) := (by {
 unfold pBOut; refine (cLeC (filter_subset _ _)).trans (card_image_le.trans (card_biUnion_le.trans ?_));
 have z7 : ∀ p : Fin L × Fin L, (((desc.dB p.1).powerset ×ˢ (desc.dB p.2).powerset).image fun ⟨U₀, U₁⟩ => (p.1, p.2, U₀,
 U₁)).card ≤ 4 ^ (cB C) := fun p => card_image_le.trans (by {
 rw [card_product, card_powerset, card_powerset, ← show 2 ^ (cB C) * 2 ^ (cB C) = 4 ^ (cB C) by rw [← Nat.mul_pow]];
 exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (hd p.1)) (Nat.pow_le_pow_right (by norm_num) (hd p.2)) });
 exact (sum_le_sum fun p _ => z7 p).trans (by { rw [sum_const, smul_eq_mul, card_univ, card_prod, card_fin] }) });
 have z6 : ((L * L * 4 ^ (cB C) : ℕ) : ℝ) = (L : ℝ) ^ 2 * (4 : ℝ) ^ (cB C) := (by { push_cast; ring }); have h4le : (4 :
 ℝ) ≤ 48 * (pMB C) := (by { linarith [div_nonneg (cast_nonneg (cM C)) hB_R.le] }); exact ((cast_le.mpr z2).trans_eq
 z6).trans (mlml (pLePL (by norm_num) h4le (cB C)) (by pzt)) }); have h1le : (1 : ℝ) ≤ (L : ℝ) ^ 2 * (48 *
 (pMB C)) ^ (cB C) := (by {
 have : (1 : ℝ) ≤ L := (by emc hL); have : (1 : ℝ) ≤ (48 * (pMB C)) ^ (cB C) := one_le_pow₀ z1; nlinarith });
 have z8 : (pBSteps C L desc).card ≤ 1 + (pBIn C L desc).card + (pBOut C L desc).card := (by {
 unfold pBSteps; have h1 := card_union_le ({desc} : Finset (PSDesc (cN C) L)) (pBIn C L desc ∪ pBOut C L desc);
 have h2 := card_union_le (pBIn C L desc) (pBOut C L desc); rw [card_singleton] at h1; omega });
 linarith [(by emc z8 : ((pBSteps C L desc).card : ℝ) ≤ 1 + (pBIn C L desc).card + (pBOut C L desc).card)] }
private theorem pBSetVal (C : Config) {L : ℕ} (desc₀ : PSDesc (cN C) L) (hc₀ : desc₀.rS.card ≤ (cM C)) (hd₀ : ∀ b,
  (desc₀.dB b).card ≤ (cB C)) : ∀ k, ∀ d ∈ pBSet C L desc₀ k, d.rS.card ≤ (cM C) ∧ ∀ b, (d.dB b).card ≤ (cB C) := by
 intro k; induction k with
 | zero => { intro d hd; simp only [pBSet, mem_singleton] at hd; subst hd; exact ⟨hc₀, hd₀⟩ }
 | succ k ih => { intro d hd; rcases mem_biUnion.mp hd with ⟨p, hp, hdp⟩; have hvp := ih p hp; unfold pBSteps at hdp;
                  rcases mem_union.mp hdp with h1 | h1; { rw [mem_singleton.mp h1]; exact hvp }; {
                  rcases mem_union.mp h1 with h2 | h2; { unfold pBIn at h2; exact (mfmp h2).2 };
                  { unfold pBOut at h2; exact (mfmp h2).2 } } }
private theorem pBSetLe (C : Config) {L : ℕ} (hL : 1 ≤ L) (hM : (cB C) ≤ (cM C)) (desc₀ : PSDesc (cN C) L) (hc₀ :
  desc₀.rS.card ≤ (cM C)) (hd₀ : ∀ b, (desc₀.dB b).card ≤ (cB C)) (k : ℕ) : ((pBSet C L desc₀ k).card : ℝ) ≤ (3 * (L :
  ℝ) ^ 2 * (48 * (pMB C)) ^ (cB C)) ^ k := by induction k with
 | zero => { simp [pBSet] } | succ k ih => {
 have z1 : ((pBSet C L desc₀ (k + 1)).card : ℝ) ≤ ∑ p ∈ pBSet C L desc₀ k, ((pBSteps C L p).card : ℝ) := (by {
 emc (card_biUnion_le : ((pBSet C L desc₀ k).biUnion (pBSteps C L)).card ≤ _) }); let B : ℝ := 3 * (L : ℝ) ^ 2 * (48 *
 (pMB C)) ^ (cB C); have z0 : ∀ p ∈ pBSet C L desc₀ k, ((pBSteps C L p).card : ℝ) ≤ B := fun p hp =>
 pBStepsLe C hL hM p (pBSetVal C desc₀ hc₀ hd₀ k p hp).1 (pBSetVal C desc₀ hc₀ hd₀ k p hp).2; exact ((z1.trans
 (sum_le_sum z0)).trans (by { rw [sum_const, nsmul_eq_mul] })).trans ((mlmr ih (by pzt)).trans_eq (pow_succ B k).symm) }
private inductive TraceRun (C : Config) (active : Finset ℕ) :
    ℕ → (StoresR C) → (StoresR C) → Prop where
  | nil (s) : TraceRun C active 0 s s
  | internal {n s t u} : TraceRun C active n s t → Internal t u → TraceRun C active n s u
  | input {n s t u} (w : Window C) (erase : Bool) :
      w.base / (cB C) ∈ active → w.base / (cB C) + 1 ∈ active →
      TraceRun C active n s t → Input w erase t u → TraceRun C active (n + 1) s u
  | output {n s t u} (w : Window C) (erase : Bool) :
      w.base / (cB C) ∈ active → w.base / (cB C) + 1 ∈ active →
      TraceRun C active n s t → Output w erase t u → TraceRun C active (n + 1) s u
private theorem trMono {C : Config} {A₁ A₂ : Finset ℕ} (z0 : A₁ ⊆ A₂) : ∀ {k s t},
  TraceRun C A₁ k s t → TraceRun C A₂ k s t := by
 intro k s t h; induction h with
 | nil s => { exact .nil s } | internal _ hi ih => { exact .internal ih hi }
 | input w e h0 h1 _ hi ih => { exact .input w e (z0 h0) (z0 h1) ih hi }
 | output w e h0 h1 _ ho ih => { exact .output w e (z0 h0) (z0 h1) ih ho }
private theorem rToTr {C : Config} : ∀ {k : ℕ} {s t : (StoresR C)}, Run k s t → ∃ ts : List ℕ, ts.length ≤ 2 * k ∧
  TraceRun C ts.toFinset k s t := by
 intro k s t hrun; induction hrun with
 | nil s => { exact ⟨[], by simp, .nil s⟩ }
 | internal _ hi ih => { obtain ⟨ts, z1, htr⟩ := ih; exact ⟨ts, z1, .internal htr hi⟩ }
 | input w erase _ hi ih => {
 obtain ⟨ts, z1, htr⟩ := ih; let ts' := w.base / (cB C) :: (w.base / (cB C) + 1) :: ts;
 have z0 : ts.toFinset ⊆ ts'.toFinset := fun x hx => (by {
 simp only [ts', List.toFinset_cons, mem_insert]; right; right; exact hx }); refine ⟨ts', by { simp [ts']; omega },
 .input w erase (by simp [ts']) (by simp [ts']) (trMono z0 htr) hi⟩ }
 | output w erase _ ho ih => {
 obtain ⟨ts, z1, htr⟩ := ih; let ts' := w.base / (cB C) :: (w.base / (cB C) + 1) :: ts;
 have z0 : ts.toFinset ⊆ ts'.toFinset := fun x hx => (by {
 simp only [ts', List.toFinset_cons, mem_insert]; right; right; exact hx }); refine ⟨ts', by { simp [ts']; omega },
 .output w erase (by simp [ts']) (by simp [ts']) (trMono z0 htr) ho⟩ }
private def mkBTag (L₀ M₀ : ℕ) (hL₀ : 1 ≤ L₀) (ts : List ℕ) (hts : ts.length ≤ M₀) (b : ℕ) : Fin (L₀ + M₀) :=
  if hb : b < L₀ then ⟨b, by omega⟩ else if hmem : b ∈ ts then ⟨L₀ + ts.idxOf b, by {
  have := idxOf_lt_length_iff.mpr hmem; omega }⟩ else ⟨0, by omega⟩
private theorem mkBTagInj (L₀ M₀ : ℕ) (hL₀ : 1 ≤ L₀) (ts : List ℕ) (hts : ts.length ≤ M₀) : Set.InjOn (mkBTag L₀ M₀ hL₀
  ts hts) ({b | b < L₀ ∨ b ∈ ts} : Set ℕ) := by
 intro x hx y hy heq; change x < L₀ ∨ x ∈ ts at hx; change y < L₀ ∨ y ∈ ts at hy; unfold mkBTag at heq;
 by_cases hxL : x < L₀ <;> by_cases hyL : y < L₀; { simp only [hxL, hyL, ↓reduceDIte, Fin.mk.injEq] at heq; exact heq };
 { have hyt : y ∈ ts := hy.resolve_left hyL; simp only [hxL, hyL, hyt, ↓reduceDIte, Fin.mk.injEq] at heq; omega };
 { have hxt : x ∈ ts := hx.resolve_left hxL; simp only [hxL, hyL, hxt, ↓reduceDIte, Fin.mk.injEq] at heq; omega }; {
 have hxt : x ∈ ts := hx.resolve_left hxL; have hyt : y ∈ ts := hy.resolve_left hyL; simp only [hxL, hyL, hxt, hyt,
 ↓reduceDIte, Fin.mk.injEq] at heq; have hidx : ts.idxOf x = ts.idxOf y := (by omega);
 have h1 := getElem_idxOf (idxOf_lt_length_iff.mpr hxt); have h2 := getElem_idxOf (idxOf_lt_length_iff.mpr hyt);
 rw [← h1, ← h2]; congr 1 }
private theorem pBSetSub (C : Config) {L : ℕ} (desc desc' : PSDesc (cN C) L) (z0 : desc ∈ pBSteps C L desc') : ∀ k d,
  d ∈ pBSet C L desc k → d ∈ pBSet C L desc' (k + 1) := by
 intro k; induction k with
 | zero => {
 intro d hd; simp only [pBSet, mem_singleton] at hd; subst hd; simp only [pBSet, singleton_biUnion]; exact z0 }
 | succ k ih => {
 intro d hd; unfold pBSet at hd ⊢; rcases mem_biUnion.mp hd with ⟨p, hp, hdp⟩; exact mem_biUnion.mpr ⟨p, ih p hp, hdp⟩ }
private theorem dBlkLe (C : Config) {L : ℕ} (tag : ℕ → Fin L) (z2 : Finset ℕ) (z0 : Set.InjOn tag (z2 : Set ℕ)) (disk :
  ℕ → Option (FR C)) (B : Finset (FR C)) (b : Fin L) (z5 : ∀ x ∈ B, ∃ d, d / (cB C) ∈ z2 ∧ tag (d / (cB C)) = b ∧ disk d
  = some x) : B.card ≤ (cB C) := by classical {
 by_cases hBe : B.Nonempty; {
 obtain ⟨x₀, hx₀⟩ := hBe; obtain ⟨d₀, ha₀, hb₀, _⟩ := z5 x₀ hx₀; let z4 := d₀ / (cB C); have z6 : B.image some ⊆ (range
 (cB C)).image (fun off => disk (z4 * (cB C) + off)) := (by {
 intro o ho; rcases mImp ho with ⟨x, hx, rfl⟩; obtain ⟨d, ha, hb, hdx⟩ := z5 x hx;
 have z3 : d / (cB C) = z4 := z0 ha ha₀ (hb.trans hb₀.symm); have z1 : d % (cB C) < (cB C) := mod_lt d (bPos C);
 have z7 : z4 * (cB C) + d % (cB C) = d := (by { rw [← z3, nMC (d / (cB C)) (cB C), div_add_mod] }); exact mImpr ⟨d %
 (cB C), mem_range.mpr z1, by rw [z7, hdx]⟩ }); exact (card_image_of_injective B (@some_injective
 (FR C))).symm.le.trans ((cLeC z6).trans (card_image_le.trans (by rw [card_range]))) };
 { rw [not_nonempty_iff_eq_empty.mp hBe, card_empty]; exact nZl _ } }
private theorem rSetLe (C : Config) (ram : (FM C) → Option (FR C)) (R : Finset (FR C)) (z0 : ∀ x ∈ R, ∃ j, ram j = some
  x) : R.card ≤ (cM C) := by classical {
 have z1 : R.image some ⊆ univ.image ram := fun o ho => (by {
 rcases mImp ho with ⟨x, hx, rfl⟩; obtain ⟨j, hj⟩ := z0 x hx; exact mImpr ⟨j, mUv j, hj⟩ });
 exact (card_image_of_injective R (@some_injective (FR C))).symm.le.trans ((cLeC z1).trans (card_image_le.trans
 (by rw [card_univ, card_fin]))) }
private def PCovAll {N L : ℕ} (desc : PSDesc N L) : Prop := ∀ x : Fin N, x ∈ desc.rS ∨ ∃ b, x ∈ desc.dB b
private theorem runPCov (C : Config) {L : ℕ} (tag : ℕ → Fin L) (z6 : Finset ℕ) (z2 : Set.InjOn tag (z6 : Set
  ℕ)) : ∀ {k : ℕ} {s t : (StoresR C)}, TraceRun C z6 k s t → ∀ desc' : PSDesc (cN C) L, desc'.rS.card ≤ (cM C) → (∀ b,
  (desc'.dB b).card ≤ (cB C)) → (∀ x ∈ desc'.rS, ∃ j, t.ram j = some x) → (∀ b x, x ∈ desc'.dB b → ∃ d, d / (cB C) ∈ z6
  ∧ tag (d / (cB C)) = b ∧ t.disk d = some x) → PCovAll desc' → ∃ desc ∈ pBSet C L desc' k, (∀ x ∈ desc.rS, ∃ j, s.ram j
  = some x) ∧ (∀ b x, x ∈ desc.dB b → ∃ d, d / (cB C) ∈ z6 ∧ tag (d / (cB C)) = b ∧ s.disk d = some x) ∧
  PCovAll desc := by classical {
 intro k s t hrun; induction hrun with
 | nil _ => { exact fun desc' _ _ hr hd_cov hcovAll => ⟨desc', by simp [pBSet], hr, hd_cov, hcovAll⟩ }
 | internal _ hInt ih => {
 exact fun desc' hc hd hr hd_cov hcovAll => ih desc' hc hd (fun x hx => let ⟨j, hj⟩ := hr x hx; hInt.2 j x hj) (fun b x
 hx => let ⟨d, ha, hb, hde⟩ := hd_cov b x hx; ⟨d, ha, hb, hInt.1 ▸ hde⟩) hcovAll }
 | @input _ _ s_mid u w erase hb0_act hb1_act _ hIn ih => {
 intro desc' hc _ hr hd_cov hcovAll; have z9 : tag (w.base / (cB C)) ≠ tag (w.base / (cB C) +
 1) := fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (z2 hb0_act hb1_act h); let U := desc'.rS.filter fun x => ¬ ∃ j,
 s_mid.ram j = some x; let U₀ := U.filter fun x => ∃ d, d / (cB C) = w.base / (cB C) ∧ s_mid.disk d = some x;
 let b₀ := tag (w.base / (cB C)); let b₁ := tag (w.base / (cB C) + 1); let desc : PSDesc (cN C) L := ⟨desc'.rS \ U, fun
 b => if b = b₀ then desc'.dB b ∪ U₀ else if b = b₁ then desc'.dB b ∪ (U \ U₀) else desc'.dB b⟩; have z7 : ∀ x ∈ U,
 ∃ i : Fin w.count, u.ram (w.ram i) = some x ∧ s_mid.disk (w.address i) = some x := fun x hx => (by {
 obtain ⟨hxR, hnot⟩ := mfmp hx; obtain ⟨j, hj⟩ := hr x hxR; obtain ⟨i, rfl⟩ : ∃ i, w.ram i = j := by_contra fun hn =>
 hnot ⟨j, (hIn.2.1 j fun i hi => hn ⟨i, hi⟩).symm.trans hj⟩; exact ⟨i, hj, (hIn.1 i).symm.trans hj⟩ });
 have z3 : U.card ≤ (cB C) := (by {
 have himg : U.image some ⊆ (univ : Finset (Fin w.count)).image (fun i => u.ram (w.ram i)) := fun o ho => (by {
 rcases mImp ho with ⟨x, hx, rfl⟩; obtain ⟨i, hi, _⟩ := z7 x hx; exact mImpr ⟨i, mUv i, hi⟩ });
 exact (card_image_of_injective U (@some_injective (FR C))).symm.le.trans ((cLeC himg).trans (card_image_le.trans (by {
 rw [card_univ, card_fin]; exact w.count_le }))) }); have z1 : ∀ x ∈ desc.rS, ∃ j, s_mid.ram j = some x := fun x hx =>
 (by { dsimp only [desc] at hx; rcases mSmp hx with ⟨hxR, hxU⟩; exact by_contra fun hn => hxU (mfmpr ⟨hxR, hn⟩) });
 have z0 : ∀ b x, x ∈ desc.dB b → ∃ d, d / (cB C) ∈ z6 ∧ tag (d / (cB C)) = b ∧ s_mid.disk d = some x := fun b x hx =>
 (by {
 have z10 : ∀ b x, x ∈ desc'.dB b → ∃ d, d / (cB C) ∈ z6 ∧ tag (d / (cB C)) = b ∧ s_mid.disk d = some x := fun b x hx =>
 (by {
 obtain ⟨d, ha, hb, hdu⟩ := hd_cov b x hx; by_cases hw : ∃ i, w.address i = d; {
 obtain ⟨i, rfl⟩ := hw; have h3 := hIn.2.2.1 i; cases he : erase <;> simp only [he, fEqT, ↓reduceIte] at h3;
 exact ⟨w.address i, ha, hb, h3.symm.trans hdu⟩; simp [h3] at hdu };
 { exact ⟨d, ha, hb, (hIn.2.2.2 d fun i hi => hw ⟨i, hi⟩).symm.trans hdu⟩ } }); dsimp only [desc] at hx;
 split_ifs at hx with hb0 hb1; {
 subst hb0; exact (mem_union.mp hx).elim (z10 _ x) fun h => let ⟨d, hd0, hds⟩ := (mfmp h).2; ⟨d, hd0 ▸ hb0_act,
 by rw [hd0], hds⟩ }; {
 subst hb1; exact (mem_union.mp hx).elim (z10 _
 x) fun h => by {
 rcases mSmp h with ⟨hxU, z11⟩; obtain ⟨i, _, hds⟩ := z7 x hxU; exact (wADiv w (mIof _ (mUv i))).elim (fun hd0 => absurd
 (mfmpr ⟨hxU, ⟨w.address i, hd0, hds⟩⟩) z11) (fun hd1 => ⟨w.address i, hd1 ▸ hb1_act, by rw [hd1], hds⟩) } };
 { exact z10 b x hx } }); have hhc : desc.rS.card ≤ (cM C) := (cLeC sdiff_subset).trans hc; have hhd : ∀ b, (desc.dB
 b).card ≤ (cB C) := fun b => dBlkLe C tag z6 z2 s_mid.disk (desc.dB b) b (z0 b);
 have z13 : desc ∈ pBSteps C L desc' := mem_union_right _ (mem_union_left _ (mfmpr ⟨mImpr ⟨((b₀, b₁), (U, U₀)),
 mem_product.mpr ⟨mUv _, mem_biUnion.mpr ⟨U, mfmpr ⟨mem_powerset.mpr (filter_subset _ _), z3⟩, mImpr ⟨U₀,
 mem_powerset.mpr (filter_subset _ _), rfl⟩⟩⟩, rfl⟩, hhc, hhd⟩));
 have hcov : PCovAll desc := fun x => (hcovAll x).elim (fun hxR => if hxU : x ∈ U then Or.inr (if hx0 : x ∈ U₀ then ⟨b₀,
 by simp [desc, hx0]⟩ else ⟨b₁, (by {
 dsimp only [desc]; split_ifs with h1 h2; exact absurd h1.symm z9; exact mem_union_right _ (mem_sdiff.mpr ⟨hxU, hx0⟩);
 exact absurd rfl h2 })⟩) else Or.inl (mem_sdiff.mpr ⟨hxR, hxU⟩)) (fun ⟨b, hxb⟩ => Or.inr ⟨b, by {
 dsimp only [desc]; split_ifs <;> simp [hxb] }⟩); obtain ⟨d0, z5, z14, z12, z4⟩ := ih desc hhc hhd z1 z0 hcov;
 exact ⟨d0, pBSetSub C desc desc' z13 _ d0 z5, z14, z12, z4⟩ }
 | @output _ _ s_mid u w erase hb0_act hb1_act _ hOut ih => {
 intro desc' _ _ hr hd_cov hcovAll; let b₀ := tag (w.base / (cB C)); let b₁ := tag (w.base / (cB C) + 1);
 let U₀ := (desc'.dB b₀).filter fun x => ¬ ∃ d, d / (cB C) ∈ z6 ∧ tag (d / (cB C)) = b₀ ∧ s_mid.disk d = some x;
 let U₁ := (desc'.dB b₁).filter fun x => ¬ ∃ d, d / (cB C) ∈ z6 ∧ tag (d / (cB C)) = b₁ ∧ s_mid.disk d = some x;
 let desc : PSDesc (cN C) L := ⟨desc'.rS ∪ U₀ ∪ U₁, fun b => if b = b₀ then desc'.dB b \ U₀ else if b = b₁ then desc'.dB
 b \ U₁ else desc'.dB b⟩; have z8 : ∀ b, ∀ x ∈ desc'.dB b, (¬ ∃ d, d / (cB C) ∈ z6 ∧ tag (d / (cB C)) = b ∧ s_mid.disk d
 = some x) → ∃ j, s_mid.ram j = some x := fun b x hxb hnot => (by {
 obtain ⟨d, ha, hb, hdu⟩ := hd_cov b x hxb; by_cases hw : ∃ i, w.address i = d;
 { obtain ⟨i, rfl⟩ := hw; exact ⟨w.ram i, (hOut.1 i).symm.trans hdu⟩ };
 { exact absurd ⟨d, ha, hb, (hOut.2.1 d fun i hi => hw ⟨i, hi⟩).symm.trans hdu⟩ hnot } });
 have z1 : ∀ x ∈ desc.rS, ∃ j, s_mid.ram j = some x := fun x hx => (by {
 rcases mem_union.mp hx with h01 | h1; {
 rcases mem_union.mp h01 with hxR | hx0; {
 obtain ⟨j, hj⟩ := hr x hxR; by_cases hw : ∃ i, w.ram i = j; {
 obtain ⟨i, rfl⟩ := hw; have h3 := hOut.2.2.1 i; cases he : erase <;> simp only [he, fEqT, ↓reduceIte] at h3;
 { exact ⟨w.ram i, h3.symm.trans hj⟩ }; { simp [h3] at hj } };
 { exact ⟨j, (hOut.2.2.2 j fun i hi => hw ⟨i, hi⟩).symm.trans hj⟩ } };
 { obtain ⟨hxb, hnot⟩ := mfmp hx0; exact z8 b₀ x hxb hnot } };
 { obtain ⟨hxb, hnot⟩ := mfmp h1; exact z8 b₁ x hxb hnot } }); have z0 : ∀ b x, x ∈ desc.dB b → ∃ d, d / (cB C) ∈ z6 ∧
 tag (d / (cB C)) = b ∧ s_mid.disk d = some x := fun b x hx => (by {
 dsimp only [desc] at hx; split_ifs at hx with hb0 hb1;
 { subst hb0; exact not_not.mp fun hn => (mSmp hx).2 (mfmpr ⟨(mSmp hx).1, hn⟩) };
 { subst hb1; exact not_not.mp fun hn => (mSmp hx).2 (mfmpr ⟨(mSmp hx).1, hn⟩) }; {
 obtain ⟨d, ha, hb, hdu⟩ := hd_cov b x hx; by_cases hw : ∃ i, w.address i = d; {
 obtain ⟨i, rfl⟩ := hw; exact (wADiv w (mIof _ (mUv i))).elim (fun hd0 => absurd (by rw [← hb, hd0]) hb0) (fun hd1 =>
 absurd (by rw [← hb, hd1]) hb1) }; { exact ⟨d, ha, hb, (hOut.2.1 d fun i hi => hw ⟨i, hi⟩).symm.trans hdu⟩ } } });
 have hhc := rSetLe C s_mid.ram desc.rS z1; have hhd : ∀ b, (desc.dB b).card ≤ (cB C) := fun b =>
 dBlkLe C tag z6 z2 s_mid.disk (desc.dB b) b (z0 b);
 have z13 : desc ∈ pBSteps C L desc' := mem_union_right _ (mem_union_right _ (mfmpr ⟨mImpr ⟨(b₀, b₁, U₀, U₁),
 mem_biUnion.mpr ⟨(b₀, b₁), mUv _, mImpr ⟨(U₀, U₁), mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
 mem_powerset.mpr (filter_subset _ _)⟩, rfl⟩⟩, rfl⟩, hhc, hhd⟩)); have hcov : PCovAll desc := fun x => (hcovAll
 x).elim (fun hxR => Or.inl (mem_union_left _ (mem_union_left _ hxR))) fun ⟨b, hxb⟩ => if hb0 : b =
 b₀ then
 by subst hb0; exact if hx0 : x ∈ U₀ then Or.inl (mem_union_left _ (mem_union_right _ hx0)) else Or.inr ⟨b₀,
 by simp [desc, hxb, hx0]⟩ else if hb1 : b =
 b₁ then
 by subst hb1; exact if hx1 : x ∈ U₁ then Or.inl (mem_union_right _ hx1) else Or.inr ⟨b₁, by {
 simp [desc, hb0, hxb, hx1] }⟩ else Or.inr ⟨b, by { simp [desc, hb0, hb1, hxb] }⟩;
 obtain ⟨d0, z5, z14, z12, z4⟩ := ih desc hhc hhd z1 z0 hcov; exact ⟨d0, pBSetSub C desc desc' z13 _ d0 z5, z14, z12,
 z4⟩ } }
private theorem hLeL2 : (1 / 2 : ℝ) ≤ log 2 := by
 have hsq : (exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := (by { rw [← exp_nat_mul]; norm_num; exact re1Le4 }); exact (log_exp (1 / 2
 : ℝ)).symm.trans_le (lLeL (exp_pos _) (by { nlinarith [exp_pos (1 / 2 : ℝ)] }))
private theorem sScLe2 (C : Config) : (sSc C) ≤ 2 * (NB C) ^ 2 := by
 have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have hMB_ge1 : (1 : ℝ) ≤ (MB C) := (one_le_div
 hB).mpr (by emc C.block_le); have z0 : (lNB C) ≤ (NB C) := (by {
 have := log_le_sub_one_of_pos (by { linarith [div_nonneg (cast_nonneg (cN C)) hB.le]  }: (0 : ℝ) < (pNB C));
 linarith }); have z1 : (NB C) * (lNB C) ≤ (NB C) ^ 2 := (by {
 rw [pow_two]; exact mlml z0 (div_nonneg (cast_nonneg _) hB.le) }); unfold sortingScale; exact (div_le_div₀ (by pzt) z1
 (by norm_num) (hLeL2.trans (lLeL (by norm_num) (by linarith)))).trans_eq (by ring)
private theorem pLbPow (C : Config) (hge : 32 * (cB C) ≤ (cN C)) (K₀ L : ℕ) (z4 : 1 ≤ L) (hK₀_leN : (K₀ : ℝ) ≤ ((cN C) :
  ℝ) / 32) (hK₀_leS : (K₀ : ℝ) ≤ (1 / 120 : ℝ) * (sSc C)) (z6 : (L : ℝ) ≤ (1 / 10 : ℝ) * (pNB C) ^ 2) : (6 * (L : ℝ) ^ 2
  * (48 * (pMB C)) ^ (cB C)) ^ K₀ ≤ ((univ.image (sBP C)).card : ℝ) / 2 := by
 have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have hm_ge1 : (1 : ℝ) ≤ (MB C) := (one_le_div
 hB).mpr (by emc C.block_le); let z1 : ℝ := 6 * (L : ℝ) ^ 2 * (48 * (pMB C)) ^ (cB C); have z9 : 0 < z1 := (by {
 have hL1 : (1 : ℝ) ≤ L := (by emc z4); have h48 : (1 : ℝ) ≤ (48 * (pMB C)) ^ (cB C) := one_le_pow₀ (by linarith);
 dsimp only [z1]; pzt }); have z5 : 48 * (pMB C) ≤ (pMB C) ^ 7 := (by {
 have h6 := pLePL (by norm_num) (by linarith : (2 : ℝ) ≤ (pMB C)) 6; norm_num at h6; nlinarith }); have h6L2 : 6 * (L :
 ℝ) ^ 2 ≤ (pNB C) ^ 4 := (by {
 have hsq := pLePL (cast_nonneg L) z6 2; have h4 : ((1 / 10 : ℝ) * (pNB C) ^ 2) ^ 2 = (1 / 100 :
 ℝ) * (pNB C) ^ 4 := (by ring); linarith [show 0 ≤ (pNB C) ^ 4 by pzt] }); have z2 : z1 ≤ (pNB C) ^ 4 * (pMB C) ^ (7 *
 (cB C)) := (by {
 have z8 := pLePL (by pzt) z5 (cB C); rw [← pow_mul] at z8; exact mul_le_mul h6L2 z8 (by pzt) (by pzt) });
 have z0 : log z1 ≤ 4 * (lNB C) + (7 * ((cB C) : ℝ)) * (lMB C) := (by {
 refine (lLeL z9 z2).trans_eq ?_; rw [log_mul (by pzt) (by pzt), log_pow, log_pow]; push_cast; ring });
 have hsc := scMulLog C; have hlogN_nn : 0 ≤ (lNB C) := lNn (by { linarith [div_nonneg (cast_nonneg (cN C)) hB.le] });
 have z3 : (K₀ : ℝ) * (4 * (lNB C)) ≤ (1 / 8 : ℝ) * (cN C) * (lNB C) := (mlmr hK₀_leN (by pzt)).trans (le_of_eq
 (by ring)); have z7 : (K₀ : ℝ) * ((7 * (cB C) : ℝ) * (lMB C)) ≤ (7 / 120 : ℝ) * (cN C) * (lNB C) := (mlmr hK₀_leS
 (mul_nonneg (by pzt) (lNn (by linarith)))).trans_eq (by {
 rw [show (1 / 120 : ℝ) * (sSc C) * ((7 * (cB C) : ℝ) * (lMB C)) = (7 / 120 : ℝ) * ((sSc C) * ((cB C) *
 (lMB C))) by ring, hsc]; ring }); exact s0_pow_le_half C hge K₀ z1 z9 (by {
 have hmul := mlml z0 (cast_nonneg K₀); have hRR : 0 ≤ ((cN C) : ℝ) * (lNB C) := (by pzt); linarith [hmul, z3, z7,
 hRR] })
private theorem perm_lb (C : Config) (p : Policy C ((FM C) → Option (FR C))) (cost : (PermR C) → ℕ) (hs : SortsAtCost C
  id p cost) (hN : 16 ≤ (cN C)) (hM : 2 ≤ (cM C)) : (1 / 400 : ℝ) * min ((cN C) : ℝ) (sSc C) ≤
  average C cost := by classical {
 by_cases hlt : (cN C) < 32 * (cB C);
 { exact (mlml (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 1 / 400)).trans (smNAvgLb C id p cost hs hN hM hlt) };
 have z25 : 32 * (cB C) ≤ (cN C) := le_of_not_gt hlt; let S0 := univ.image (sBP C); obtain ⟨_, _, z7⟩ := S0Coset C;
 have hB : (0 : ℝ) < (cB C) := cPos' (bPos C); have hNB32 : (32 : ℝ) ≤ (NB C) := (le_div_iff₀ hB).mpr (by emc z25);
 have hm_ge1 : (1 : ℝ) ≤ (MB C) := (one_le_div hB).mpr (by emc C.block_le); have z22 : 0 ≤ (sSc C) := (div_nonneg
 (cast_nonneg _) hB.le).trans (sScGe C); let K₀ : ℕ := Nat.floor (min (((cN C) : ℝ) / 32) ((1 / 120 : ℝ) * (sSc C)));
 have hK₀_fl : (K₀ : ℝ) ≤ min (((cN C) : ℝ) / 32) ((1 / 120 : ℝ) * (sSc C)) := Nat.floor_le (le_min (by pzt) (mul_nonneg
 (by norm_num : (0 : ℝ) ≤ 1 / 120) z22)); have hK₀_leN : (K₀ : ℝ) ≤ ((cN C) : ℝ) / 32 := hK₀_fl.trans (min_le_left _ _);
 have hK₀_leS : (K₀ : ℝ) ≤ (1 / 120 : ℝ) * (sSc C) := hK₀_fl.trans (min_le_right _ _); have hK₀_ge : (1 / 200 :
 ℝ) * min ((cN C) : ℝ) (sSc C) ≤ (K₀ : ℝ) + 1 := (by {
 have hlt' := Nat.lt_floor_add_one (min (((cN C) : ℝ) / 32) ((1 / 120 : ℝ) * (sSc C))); have hm120 : (1 / 120 :
 ℝ) * min ((cN C) : ℝ) (sSc C) ≤ min (((cN C) : ℝ) / 32) ((1 / 120 : ℝ) * (sSc C)) := le_min ((mlml (min_le_left _ _)
 (by norm_num)).trans (by linarith)) (mlml (min_le_right _ _) (by norm_num)); have : 0 ≤ min ((cN C) :
 ℝ) (sSc C) := le_min (cast_nonneg _) z22; linarith }); let L₀ := cDiv (cN C) (cB C);
 have hL₀_pos : 1 ≤ L₀ := Nat.div_pos (by { have := (bPos C); omega }) (bPos C);
 let L := L₀ + 2 * K₀; have z16 : 1 ≤ L := (by omega); let z11 : ℝ := 6 * (L : ℝ) ^ 2 * (48 * (pMB C)) ^ (cB C);
 have hL₀_leR : (L₀ : ℝ) ≤ (NB C) + 1 := (by {
 have z14 : L₀ ≤ (cN C) / (cB C) + 1 := le_of_lt_succ (div_lt_of_lt_mul (by {
 have := div_add_mod (cN C) (cB C); have := mod_lt (cN C) (bPos C); rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one,
 Nat.mul_add, Nat.mul_one]; omega })); have hdiv_real : (((cN C) / (cB C) : ℕ) : ℝ) ≤ (NB C) := (le_div_iff₀
 hB).mpr (by emc div_mul_le_self _ _); have hc : (L₀ : ℝ) ≤ (((cN C) / (cB C) + 1 : ℕ) : ℝ) := (by emc z14);
 push_cast at hc; linarith }); have z20 : (L : ℝ) ≤ (1 / 10 : ℝ) * (pNB C) ^ 2 := (by {
 have hsc := sScLe2 C; have hsq : (NB C) ^ 2 ≤ (pNB C) ^ 2 := pLePL (by pzt) (by linarith) 2;
 have hsq33 : 33 * (pNB C) ≤ (pNB C) ^ 2 := (by nlinarith); dsimp only [L]; push_cast; linarith });
 have hstepBase_ge2 : (2 : ℝ) ≤ z11 := (by {
 have : (1 : ℝ) ≤ L := (by emc z16); have hpow1 : (1 : ℝ) ≤ (48 * (pMB C)) ^ (cB C) := one_le_pow₀ (by linarith);
 dsimp only [z11]; nlinarith }); have z0 : z11 ^ K₀ ≤ (S0.card : ℝ) / 2 := pLbPow C z25 K₀ L z16 hK₀_leN hK₀_leS z20;
 let desc₀ : PSDesc (cN C) L := ⟨∅, fun b => if b.val < L₀ then univ.filter (fun i : (FR C) => i.val / (cB C) = b.val)
 else ∅⟩; have hdesc₀_hc : desc₀.rS.card ≤ (cM C) := (by simp [desc₀]); have hdesc₀_hd : ∀ b, (desc₀.dB b).card ≤
 (cB C) := fun b => (by {
 dsimp only [desc₀]; split_ifs with hb; {
 refine (cLeC (Finset.subset_iff.mpr fun i hi => mImpr ⟨i.val % (cB C), mem_range.mpr (mod_lt i.val (bPos C)), ?_⟩ : _ ⊆
 (range (cB C)).image fun off => if h : b.val * (cB C) + off < (cN C) then ⟨b.val * (cB C) + off, h⟩ else ⟨0, by {
 have := (bPos C); omega }⟩)).trans (card_image_le.trans (by rw [card_range]));
 have z23 : b.val * (cB C) + i.val % (cB C) = i.val := (by {
 rw [← (mfmp hi).2, nMC (i.val / (cB C)) (cB C), div_add_mod] }); rw [diteThen (z23.symm ▸ i.isLt)];
 exact Fin.ext z23 }; { simp } });
 have hlow : ∀ g ∈ univ.filter (fun g : (PermR C) => HBlock C g), ((S0.filter fun π₀ => cost (π₀ * g) ≤ K₀).card : ℝ) ≤
 (S0.card : ℝ) / 2 := fun g hg => (by {
 let Low := S0.filter fun π₀ => cost (π₀ * g) ≤ K₀; let Reach := (range (K₀ + 1)).biUnion (pBSet C L desc₀);
 have z12 : ∀ π₀ ∈ Low, ∃ desc ∈ Reach, ∀ b₀ : Fin L₀, desc.dB ⟨b₀.val, by omega⟩ = (univ.filter fun i : (FR C) => i.val
 / (cB C) = b₀.val).image (fun i => π₀ (g i)) := fun π₀ hπ₀ => (by {
 have z10 : cost (π₀ * g) ≤ K₀ := (mfmp hπ₀).2; obtain ⟨fuel, t, hex, _, z21⟩ := hs (π₀ * g); obtain ⟨ts, hts, z17⟩ :=
 rToTr (execute_legal id p fuel hex); let tag := mkBTag L₀ (2 * K₀) hL₀_pos ts (hts.trans (nMML 2 z10));
 let z18 := range L₀ ∪ ts.toFinset; have z8 : Set.InjOn tag (z18 : Set ℕ) := (mkBTagInj L₀ (2 * K₀) hL₀_pos ts
 (hts.trans (nMML 2 z10))).mono fun d hd => (by simpa [z18] using hd); obtain ⟨desc, z4, z13, z15, z6⟩ :=
 runPCov C tag z18 z8 (trMono subset_union_right z17) desc₀ hdesc₀_hc hdesc₀_hd (fun _ h => by simp [desc₀] at h) (fun b
 x hx => (by {
 dsimp only [desc₀] at hx; split_ifs at hx with hb; {
 exact ⟨x.val, mem_union_left _ (mem_range.mpr ((mfmp hx).2 ▸ hb)), by { simp [tag, mkBTag, hb, (mfmp hx).2] }, z21
 x⟩ }; { simp at hx } })) (fun x => Or.inr ⟨⟨x.val / (cB C), by { have := ltCDiv (bPos C) x.isLt; omega }⟩, by {
 simp only [desc₀]; split_ifs with h; exact mfmpr ⟨mUv _, rfl⟩; exact absurd (ltCDiv (bPos C) x.isLt) h }⟩);
 have z3 : desc.rS = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => (by {
 obtain ⟨j, hj⟩ := z13 x hx; simp [file] at hj }); have z2 : ∀ b₀ : Fin L₀, desc.dB ⟨b₀.val, by omega⟩ ⊆ (univ.filter
 fun i : (FR C) => i.val / (cB C) = b₀.val).image (fun i => π₀ (g i)) := fun b₀ x hx => (by {
 obtain ⟨d, _, htb, hsd⟩ := z15 ⟨b₀.val, by omega⟩ x hx; simp only [file] at hsd; split_ifs at hsd with hd_lt;
 obtain rfl := oInj hsd; have hd_L₀ := ltCDiv (bPos C) hd_lt; dsimp only [tag, mkBTag] at htb; rw [dEqT (eq_true
 hd_L₀)] at htb; exact mImpr ⟨⟨d, hd_lt⟩, mfmpr ⟨mUv _, cVal htb⟩, by simp⟩ }); have z1 : ∀ b : Fin L, L₀ ≤
 b.val → desc.dB b = ∅ := fun b hb => eq_empty_iff_forall_notMem.mpr fun x hx => (by {
 obtain ⟨d, _, htb, hsd⟩ := z15 b x hx; simp only [file] at hsd; split_ifs at hsd with hd_lt;
 have hd_L₀ := ltCDiv (bPos C) hd_lt; dsimp only [tag, mkBTag] at htb; rw [dEqT (eq_true hd_L₀)] at htb;
 have hfv := cVal htb; dsimp only at hfv; omega }); refine ⟨desc, mem_biUnion.mpr ⟨cost (π₀ * g), mem_range.mpr
 (by omega), z4⟩, fun b₀ => ?_⟩; by_contra hne; have hN_le : (cN C) ≤ ∑ b : Fin L₀, (desc.dB ⟨b.val, by omega⟩).card :=
 ((card_fin (cN C)).symm.le.trans (cLeC fun x _ => (z6 x).elim (fun hr => by { rw [z3] at hr; simp at hr }) fun ⟨b, hxb⟩
 => if hbl : b.val < L₀ then mem_biUnion.mpr ⟨⟨b.val, hbl⟩, mUv _, hxb⟩ else absurd hxb (by {
 rw [z1 b (not_lt.mp hbl)]; simp }))).trans card_biUnion_le; have hsum_strict : ∑ b : Fin L₀, (desc.dB ⟨b.val,
 by omega⟩).card < ∑ b : Fin L₀, ((univ.filter fun i : (FR C) => i.val / (cB C) = b.val).image (fun i => π₀ (g
 i))).card := Finset.sum_lt_sum (fun b _ => cLeC (z2 b)) ⟨b₀, mUv b₀, card_lt_card (ssubset_iff_subset_ne.mpr ⟨z2 b₀,
 hne⟩)⟩; have hsum_eq : ∑ b : Fin L₀, ((univ.filter fun i : (FR C) => i.val / (cB C) = b.val).image (fun i => π₀ (g
 i))).card = (cN C) := (by {
 have hinj : ∀ b : Fin L₀, ((univ.filter fun i : (FR C) => i.val / (cB C) = b.val).image (fun i => π₀ (g i))).card =
 (univ.filter fun i : (FR C) => i.val / (cB C) = b.val).card := fun b => card_image_of_injective _ (fun x y h =>
 g.injective (π₀.injective h)); rw [sum_congr rfl fun b _ => hinj b]; have hfib := card_eq_sum_card_fiberwise (f := fun
 i : (FR C) => (⟨i.val / (cB C), ltCDiv (bPos C) i.isLt⟩ : Fin L₀)) (s := (univ : Finset (FR C))) (t := (univ : Finset
 (Fin L₀))) (fun _ _ => mUv _); rw [card_univ, card_fin] at hfib; exact (sum_congr rfl fun b _ => congrArg Finset.card
 (filter_congr fun i _ => Fin.ext_iff.symm)).trans hfib.symm }); omega });
 let z24 : (PermR C) → PSDesc (cN C) L := fun π₀ => if h : π₀ ∈ Low then cCho (z12 π₀ h) else desc₀;
 have z19 : Set.InjOn z24 (Low : Set (PermR C)) := fun π₁ h₁ π₂ h₂ heq => Perm.ext fun i => (by {
 let b₀ : Fin L₀ := ⟨i.val / (cB C), ltCDiv (bPos C) i.isLt⟩; exact prodEqMul g π₁ π₂ (univ.filter fun j : (FR C) =>
 j.val / (cB C) = b₀.val) (fun x hx => mfmpr ⟨mUv _, ((mfmp hg).2 x).trans (mfmp hx).2⟩) (fun x hx y hy hxy => z7 π₁
 (mfmp h₁).1 x y ((mfmp hx).2.trans (mfmp hy).2.symm) hxy) (fun x hx y hy hxy => z7 π₂ (mfmp h₂).1 x y ((mfmp
 hx).2.trans (mfmp hy).2.symm) hxy) (by {
 change (if h : π₁ ∈ Low then cCho (z12 π₁ h) else desc₀) = (if h : π₂ ∈ Low then cCho (z12 π₂ h) else desc₀) at heq;
 rw [dEqT (eq_true (mem_coe.mp h₁)), dEqT (eq_true (mem_coe.mp h₂))] at heq; rw [← (cSpe (z12 π₁ h₁)).2 b₀, ← (cSpe (z12
 π₂ h₂)).2 b₀, heq] }) i (mfmpr ⟨mUv _, rfl⟩) }); have z9 : Low.card ≤ Reach.card := card_le_card_of_injOn z24 (fun π₀
 hπ₀ => by { rw [show z24 π₀ = cCho (z12 π₀ hπ₀) from dEqT (eq_true hπ₀)]; exact (cSpe (z12 π₀ hπ₀)).1 }) z19;
 have z5 : (Reach.card : ℝ) ≤ z11 ^ K₀ := (by {
 have z26 : ∀ k ∈ range (K₀ + 1), ((pBSet C L desc₀ k).card : ℝ) ≤ (z11 / 2) ^ K₀ := fun k hk => (by {
 rw [mem_range] at hk; exact (pBSetLe C z16 C.block_le desc₀ hdesc₀_hc hdesc₀_hd k).trans (by {
 rw [← (by { dsimp only [z11]; ring  }: z11 / 2 = 3 * (L : ℝ) ^ 2 * (48 * (pMB C)) ^ (cB C))];
 exact pow_le_pow_right₀ (by linarith) (by omega) }) }); have hK2 : ((K₀ + 1 : ℕ) : ℝ) ≤ (2 :
 ℝ) ^ K₀ := (by emc nAdd1Le2p K₀); exact (((by { emc (card_biUnion_le : Reach.card ≤ _)  }: (Reach.card : ℝ) ≤ _).trans
 (sum_le_sum z26)).trans (by { rw [sum_const, card_range, nsmul_eq_mul] })).trans ((mlmr hK2 (by pzt)).trans_eq (by {
 rw [← mul_pow]; congr 1; ring })) }); exact (by emc z9 : (Low.card : ℝ) ≤ Reach.card).trans (z5.trans z0) });
 have havg := avgGeLow C cost K₀ ((1 / 200 : ℝ) * min ((cN C) : ℝ) (sSc C)) (mul_nonneg (by norm_num) (le_min
 (cast_nonneg _) z22)) hK₀_ge hlow; linarith }
/-- **Aggarwal–Vitter (1988) Single-Disk Sorting Theorem (`sorting_io_bounds`):**
Discharges open `atlas-lean` `WantedExt/ComputerScience/ExternalMemorySortingWanted.lean#L40-L46` unifying `(M/B)`-way
merge sort UB, comparison LB `Ω(S)`, and rank-aware permuting LB `Ω(min(N, S))` for `N₀ ≤ C.records`, `2 ≤ C.memory`. -/
theorem sorting_io_bounds : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∃ N₀ : ℕ, ∀ C : Config, N₀ ≤ (cN C) → 2 ≤ (cM C) → (∃ p cost,
  SortsAtCost C (cmpC C) p cost ∧ worst C cost ≤ hi * (sSc C)) ∧ (∀ p cost, SortsAtCost C (cmpC C) p cost → lo * (sSc C)
  ≤ average C cost) ∧ (∀ p cost, SortsAtCost C id p cost → lo * min ((cN C) : ℝ) (sSc C) ≤ average C cost) := by
 obtain ⟨hi, hhi, N₀, hub⟩ := sorting_io_ub; refine ⟨1 / 400, hi, by norm_num, hhi, max 16 N₀, fun C hN hM => ?_⟩;
 have h16 : 16 ≤ (cN C) := (le_max_left 16 N₀).trans hN; have hN0 : N₀ ≤ (cN C) := (le_max_right 16 N₀).trans hN;
 exact ⟨hub C hN0 hM, fun p cost hs => cmp_lb C p cost hs h16 hM, fun p cost hs => perm_lb C p cost hs h16 hM⟩
/-- **AV '88 Rank-Aware vs. Comparison Crossover Witnesses:** `(B,M,N) = (2,4,128)` has `sortingScale C > N` (permuting
beats comparison sorting); `(B,M,N) = (4,16,256)` has `sortingScale C < N` (`(M/B)`-way merge is sub-linear). -/
theorem av88_sorting_permuting_crossover_witnesses :
  let cSmallB : Config := ⟨128, 4, 2, by norm_num, by norm_num, by norm_num⟩;
  let cTallM : Config := ⟨256, 16, 4, by norm_num, by norm_num, by norm_num⟩; (cSmallB.records : ℝ) <
   sortingScale cSmallB ∧ sortingScale cTallM < (cTallM.records : ℝ) := by
 intro cSmallB cTallM; unfold sortingScale; dsimp only [cSmallB, cTallM]; push_cast; constructor; {
 have hlg : 3 * log 3 < log 65 := (by {
 simpa [log_pow] using log_lt_log (by pzt : (0 : ℝ) < 3 ^ 3) (by norm_num : (3 : ℝ) ^ 3 < 65) }); have z0 : (3 :
 ℝ) < log (1 + (128 : ℝ) / 2) / log (1 + (4 : ℝ) / 2) := (by {
 rw [show 1 + (128 : ℝ) / 2 = 65 by norm_num, show 1 + (4 : ℝ) / 2 = 3 by norm_num, lt_div_iff₀ (log_pos
 (by norm_num))]; linarith }); rw [mul_div_assoc]; norm_num at z0 ⊢; linarith [z0] }; {
 have hlg : log 65 < 3 * log 5 := (by {
 simpa [log_pow] using log_lt_log (by norm_num : (0 : ℝ) < 65) (by norm_num : (65 : ℝ) < 5 ^ 3) }); have z0 : log (1 +
 (256 : ℝ) / 4) / log (1 + (16 : ℝ) / 4) < 3 := (by {
 rw [show 1 + (256 : ℝ) / 4 = 65 by norm_num, show 1 + (16 : ℝ) / 4 = 5 by norm_num, div_lt_iff₀ (log_pos
 (by norm_num))]; linarith }); rw [mul_div_assoc]; norm_num at z0 ⊢; linarith [z0] }
/-! ## Section 4: Aggarwal–Vitter '88 Theorem 3.3 General `p × q` Matrix Transposition -/
/-- Aggarwal–Vitter '88 Theorem 3.3 matrix transposition I/O scale with `N = p * q`, exact `min(p, q)`
asymmetry, and mandatory `1 +` inside logarithms
(`Θ((N/B)(1 + log(1 + min(M, 1 + min(p, q), 1 + N/B)) / log(1 + M/B)))`). -/
noncomputable def transposeScale (p q M B : ℕ) : ℝ := (((p * q : ℕ) : ℝ) / B) * (1 + Real.log (1 + min (M : ℝ) (min (1 +
  min (p : ℝ) (q : ℝ)) (1 + ((p * q : ℕ) : ℝ) / B))) / Real.log (1 + (M : ℝ) / B))
/-- **`1 +` Positive-Logarithm Guard Witness (`av88_transpose_one_plus_guard_witness`):**
At `p = 2, q = 4` (`N = 8`), `B = 16`, `M = 16`, dropping `1 +` inside `log(N / B)` gives a
negative logarithm `log(8 / 16) < 0`, whereas `transposeScale 2 4 16 16 > 0`. -/
theorem av88_transpose_one_plus_guard_witness : Real.log ((8 : ℝ) / 16) < 0 ∧ 0 < Real.log (1 + ((2 * 4 : ℕ) : ℝ) /
  16) ∧ 0 < transposeScale 2 4 16 16 := by
 refine ⟨log_neg (by norm_num) (by norm_num), log_pos (by norm_num), ?_⟩; unfold transposeScale; have h1 : 0 ≤ log (1 +
 min (16 : ℝ) (min (1 + min (2 : ℝ) 4) (1 + ((2 * 4 : ℕ) : ℝ) / 16))) := lNn (by {
 linarith [show (0 : ℝ) ≤ min (16 : ℝ) (min (1 + min (2 : ℝ) 4) (1 + ((2 * 4 : ℕ) : ℝ) / 16)) by pzt] });
 exact mul_pos (by norm_num) (by {
 have : 0 ≤ _ / log (1 + (16 : ℝ) / 16) := div_nonneg h1 (log_pos (by norm_num)).le; linarith })
/-- Asymmetric `p × q` transpose witness (`N = 65536, M = 512, B = 16`): `256 × 256` strictly exceeds thin `2 × 32768`,
confirming AV '88 Theorem 3.3's exact `min(p, q)` dependence rather than symmetric `√N`. -/
theorem av88_transpose_asymmetric_min_pq_witness : 256 * 256 = 2 * 32768 ∧ transposeScale 2 32768 512 16 <
  transposeScale 256 256 512 16 := by
 refine ⟨by norm_num, ?_⟩; unfold transposeScale; push_cast; have hm1 : min (512 : ℝ) (min (1 + min (2 : ℝ) 32768) (1 +
 65536 / 16)) = 3 := (by norm_num [min_def]); have hm2 : min (512 : ℝ) (min (1 + min (256 : ℝ) 256) (1 + 65536 /
 16)) = 257 := (by norm_num [min_def]); rw [hm1, hm2]; have z0 : 0 < log (1 + (512 : ℝ) / 16) := log_pos (by norm_num);
 have hlt : log (1 + 3 : ℝ) < log (1 + 257 : ℝ) := log_lt_log (by norm_num) (by norm_num); have hdiv : log (1 + 3 :
 ℝ) / log (1 + (512 : ℝ) / 16) < log (1 + 257 : ℝ) / log (1 + (512 : ℝ) / 16) := div_lt_div_of_pos_right hlt z0;
 nlinarith
private theorem transPerm_inv_aux (a b : ℕ) (x : Fin (a * b)) : ((x.val % b) * a + x.val / b) % a * b + ((x.val % b) * a
  + x.val / b) / a = x.val := by
 rcases Nat.eq_zero_or_pos a with rfl | ha; { simp at x; exact Fin.elim0 x }; {
 rcases Nat.eq_zero_or_pos b with rfl | hb; { simp at x; exact Fin.elim0 x }; {
 have hd : x.val / b < a := div_lt_of_lt_mul (by { have := x.isLt; nlinarith [nMC a b] }); rw [Nat.add_comm ((x.val % b)
 * a), Nat.add_mul_mod_self_right, mod_eq_of_lt hd, Nat.add_mul_div_right _ _ ha, div_eq_of_lt hd, nZAdd];
 have hdm := div_add_mod x.val b; rw [nMC b (x.val / b)] at hdm; omega } }
/-- Bijection for row-major to column-major transposition of a `p × q` matrix. -/
def transPerm (p q : ℕ) : Equiv.Perm (Fin (p * q)) where
  toFun i := ⟨(i.val % q) * p + i.val / q, by {
   rcases Nat.eq_zero_or_pos q with rfl | hq; { simp at i; exact Fin.elim0 i }; {
   have hd : i.val / q < p := Nat.div_lt_of_lt_mul (by { have := i.isLt; nlinarith [Nat.mul_comm p q] });
   have h1 : (i.val % q + 1) * p ≤ q * p := Nat.mul_le_mul_right p (Nat.mod_lt i.val hq);
   nlinarith [Nat.mul_comm q p] } }⟩
  invFun j := ⟨(j.val % p) * q + j.val / p, by {
   rcases Nat.eq_zero_or_pos p with rfl | hp; { simp at j; exact Fin.elim0 j }; {
   have hd : j.val / p < q := Nat.div_lt_of_lt_mul j.isLt; have h1 : (j.val % p +
   1) * q ≤ p * q := Nat.mul_le_mul_right q (Nat.mod_lt j.val hp); nlinarith } }⟩
  left_inv i := Fin.ext (transPerm_inv_aux p q i)
  right_inv j := Fin.ext (transPerm_inv_aux q p ⟨j.val, by { nlinarith [Nat.mul_comm p q, j.isLt] }⟩)
/-- **`AV '88` Thm. 3.3 `p × q` Transpose Scale Bound (`av88_matrix_transpose_io_theta`):** For `1 ≤ p, q, B ≤ M < p*q`,
`0 < transposeScale p q M B ≤ N / B + 2 * sortingScale C`, and `transPerm p q` needs ≥ 1 I/O when `2 ≤ min p q`. -/
theorem av88_matrix_transpose_io_theta (p q M B : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hB : 1 ≤ B) (hBM : B ≤ M) (hMN : M < p *
  q) : let C : Config := ⟨p * q, M, B, hB, hBM, hMN⟩; 0 < transposeScale p q M B ∧ transposeScale p q M B ≤ ((p * q : ℕ)
  : ℝ) / B + 2 * sortingScale C ∧ (2 ≤ p → 2 ≤ q → ∀ t, Run 0 (file C (transPerm p q)) t → (∀ i : Fin C.records, t.disk
  i.val = some i) → False) := by
 intro C; have z7 : (0 : ℝ) < B := cPos' hB; have z0 : 0 < log (1 + (M : ℝ) / B) := log_pos (by {
 have : (1 : ℝ) ≤ (M : ℝ) / B := (one_le_div z7).mpr (by emc hBM); linarith }); have z3 : (1 : ℝ) ≤ ((p * q : ℕ) :
 ℝ) / B := (one_le_div z7).mpr (by emc le_trans hBM hMN.le); have h1 : 0 < transposeScale p q M B := (by {
 unfold transposeScale; have z2 : 0 ≤ min (M : ℝ) (min (1 + min (p : ℝ) (q : ℝ)) (1 + ((p * q : ℕ) : ℝ) /
 B)) := (by pzt); have z1 : 0 ≤ log (1 + min (M : ℝ) (min (1 + min (p : ℝ) (q : ℝ)) (1 + ((p * q : ℕ) : ℝ) /
 B))) := lNn (by linarith [z2]); exact mul_pos (div_pos (cPos' (Nat.mul_pos hp hq)) z7) (by {
 have := div_nonneg z1 z0.le; linarith }) }); refine ⟨h1, ?_, fun _ hq2 t hrun hdisk => ?_⟩; {
 unfold transposeScale sortingScale; dsimp only [C]; set x := ((p * q : ℕ) : ℝ) / B; have hmin_le : min (M : ℝ) (min (1
 + min (p : ℝ) (q : ℝ)) (1 + x)) ≤ 1 + x := (min_le_right _ _).trans (min_le_right _ _); have z4 : log (1 + min (M : ℝ)
 (min (1 + min (p : ℝ) (q : ℝ)) (1 + x))) ≤ 2 * log (1 + x) := ((lLeL (by pzt) (by linarith)).trans (lLeL (by pzt)
 (by nlinarith [z3] : 1 + (1 + x) ≤ (1 + x) ^ 2))).trans_eq (by { rw [log_pow]; ring }); have hdiv_le : log (1 + min (M
 : ℝ) (min (1 + min (p : ℝ) (q : ℝ)) (1 + x))) / log (1 + (M : ℝ) / B) ≤ 2 * (log (1 + x) / log (1 + (M : ℝ) / B)) :=
 (by { rw [mul_div_assoc']; exact div_le_div_of_nonneg_right z4 z0.le }); exact (mlml
 (by linarith : 1 + _ / log (1 + (M : ℝ) / B) ≤ 1 + 2 * _) (by pzt : 0 ≤ x)).trans_eq (by ring) }; {
 have z5 := hrun.disk_eq_of_zero; have z6 : 1 < (cN C) := (by { dsimp only [C]; nlinarith }); have h1' := hdisk ⟨1, z6⟩;
 rw [congrFun z5 1] at h1'; have hfi : (file C (transPerm p q)).disk 1 = some (transPerm p q ⟨1, z6⟩) := (by {
 simp only [file, z6, ↓reduceDIte] }); rw [hfi, oSIeq] at h1'; have hv := cVal h1'; change (1 % q) * p + 1 / q =
 1 at hv; rw [mod_eq_of_lt hq2, div_eq_of_lt hq2] at hv; omega }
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
 exact Prod.ext hi (Prod.ext hj hk) }))⟩; have z5 : (T.card : ℝ) ^ 2 ≤ (U_C.card : ℝ) * ∑ q ∈ U_C, (f q : ℝ) ^ 2 :=
 (by { have hnn : (0 : ℝ) ≤ ∑ x ∈ U_C, ∑ y ∈ U_C, ((f x : ℝ) - (f y : ℝ)) ^ 2 := sum_nonneg fun _ _ =>
       sum_nonneg fun _ _ => sq_nonneg _; have z6 : ∑ x ∈ U_C, ∑ y ∈ U_C, ((f x : ℝ) - (f y : ℝ)) ^ 2 = 2 * (U_C.card :
       ℝ) * (∑ x ∈ U_C, (f x : ℝ) ^ 2) - 2 * (∑ x ∈ U_C, (f x : ℝ)) ^ 2 := (by {
       have h1 : ∀ x : Fin n × Fin n, ∑ y ∈ U_C, ((f x : ℝ) - (f y : ℝ)) ^ 2 = (U_C.card : ℝ) * (f x : ℝ) ^ 2 - (f x :
       ℝ) * (2 * ∑ y ∈ U_C, (f y : ℝ)) + ∑ y ∈ U_C, (f y : ℝ) ^ 2 := fun x => (by {
       simp_rw [fun y =>
       (by ring : ((f x : ℝ) - (f y : ℝ)) ^ 2 = (f x : ℝ) ^ 2 - (f x : ℝ) * (2 * (f y : ℝ)) + (f y : ℝ) ^ 2),
       sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] }); simp_rw [h1, sum_add_distrib,
       sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]; rw [← mul_sum]; ring });
       rw [(by emc z3 : (T.card : ℝ) = ∑ q ∈ U_C, (f q : ℝ))]; linarith [hnn, z6] });
 have z0 : ∑ q ∈ U_C, (f q : ℝ) ^ 2 ≤ (U_A.card : ℝ) * (U_B.card : ℝ) := (by {
 have z1 : ∑ i : Fin n, a i = U_A.card := (card_eq_sum_card_fiberwise (f := fun r : Fin n × Fin n => r.1) (s := U_A)
 (t := univ) (fun _ _ => mUv _)).symm; have z2 : ∑ j : Fin n, b j = U_B.card := (card_eq_sum_card_fiberwise (f := fun r
 : Fin n × Fin n => r.2) (s := U_B) (t := univ) (fun _ _ => mUv _)).symm; have h3 : ∑ q : Fin n × Fin n, a q.1 * b q.2 =
 (∑ i : Fin n, a i) * (∑ j : Fin n, b j) := (by {
 rw [sum_prod_type, sum_mul]; exact sum_congr rfl fun _ _ => (by { dsimp only; rw [← mul_sum] }) }); emc (sum_le_sum fun
 q _ => (by { rw [pow_two]; exact Nat.mul_le_mul (z4 q).1 (z4 q).2 })).trans ((sum_le_univ_sum_of_nonneg (fun _ => nZl
 _) : ∑ q ∈ U_C, a q.1 * b q.2 ≤ _).trans (by rw [h3, z1, z2])) }); emc (by {
 push_cast; exact z5.trans ((mlml z0 (cast_nonneg _)).trans_eq (by ring))  }: ((T.card ^ 2 : ℕ) : ℝ) ≤ ((U_A.card *
 U_B.card * U_C.card : ℕ) : ℝ)) }
/-- **`Hong–Kung '81` Red-Blue Pebble `Ω(n^3 / (B √M))` MatMul Lower Bound (`hong_kung_81_matmul_io_lb`):** Every phase
with `≤ 2M` operand accesses satisfies `|P_r| ≤ (2M)^{3/2}`, forcing `I/Os ≥ Ω(n³ / (B √M))` for `8M ≤ n²`. -/
theorem hong_kung_81_matmul_io_lb (n M B R : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) (hB : 1 ≤ B) (hm2 : 8 * M ≤ n ^ 2) (P : Fin R
  → Finset (Fin n × Fin n × Fin n)) (hcover : ∀ t : Fin n × Fin n × Fin n, ∃ r : Fin R, t ∈ P r) (hcap : ∀ r : Fin R,
  ((P r).image fun p => (p.1, p.2.2)).card ≤ 2 * M ∧ ((P r).image fun p => (p.2.2, p.2.1)).card ≤ 2 * M ∧ ((P r).image
  fun p => (p.1, p.2.1)).card ≤ 2 * M) : (1 / 16 : ℝ) * (n : ℝ) ^ 3 / ((B : ℝ) * Real.sqrt (M : ℝ)) ≤ ((R - 1 : ℕ) :
  ℝ) * ((M : ℝ) / B) + (M : ℝ) / B := by
 have z3 : ∀ r : Fin R, ((P r).card : ℝ) ≤ (2 * (M : ℝ)) * sqrt (2 * (M : ℝ)) := fun r => (by {
 have _ := hm2; rcases hcap r with ⟨ha, hb, hc⟩; have h1 : (P r).card ^ 2 ≤ (2 * M) ^ 3 := (by {
 simpa [pow_three, mul_assoc] using (hong_kung_loomis_whitney_3d n (P r)).trans (Nat.mul_le_mul (Nat.mul_le_mul ha hb)
 hc) }); have h1R : ((P r).card : ℝ) ^ 2 ≤ (2 * (M : ℝ) * sqrt (2 * (M : ℝ))) ^ 2 := (by {
 rw [mul_pow, sq_sqrt (by pzt), show (2 * (M : ℝ)) ^ 2 * (2 * (M : ℝ)) = (2 * (M : ℝ)) ^ 3 by ring]; emc h1 });
 exact (abs_le_of_sq_le_sq' h1R (by pzt)).2 }); have z7 : (n : ℝ) ^ 3 ≤ (R : ℝ) * ((2 * (M : ℝ)) * sqrt (2 * (M :
 ℝ))) := (by {
 have z6 := (cLeC fun t (_ : t ∈ univ) => by {
 obtain ⟨r, hr⟩ := hcover t; exact mem_biUnion.mpr ⟨r, mUv r, hr⟩ }).trans card_biUnion_le; rw [show (univ : Finset (Fin
 n × Fin n × Fin n)).card = n ^ 3 by { simp [card_prod]; ring }] at z6; exact (by emc z6 : (n : ℝ) ^ 3 ≤ ∑ r : Fin R,
 ((P r).card : ℝ)).trans ((sum_le_sum (s := (univ : Finset (Fin R))) fun r _ => z3 r).trans (by simp)) }); have z1 : (0
 : ℝ) < B := cPos' hB; have z0 : 0 < sqrt (M : ℝ) := sqrt_pos.mpr (cPos' hM); have z2 : 1 ≤ R := (by {
 by_contra h0; have hR0 : R = 0 := (by omega); rw [hR0, Nat.cast_zero, zero_mul] at z7; linarith [pow_pos (cPos' hn : (0
 : ℝ) < n) 3] }); have z5 : ((R - 1 : ℕ) : ℝ) + 1 = (R : ℝ) := (by emc sub_add_cancel z2); rw [show ((R - 1 : ℕ) : ℝ) *
 ((M : ℝ) / B) + (M : ℝ) / B = (R : ℝ) * (M : ℝ) / B by { rw [← add_one_mul, z5]; ring }];
 have hsqrt2_le : sqrt 2 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; have z4 : (n : ℝ) ^ 3 ≤ 4 * (R : ℝ) * (M :
 ℝ) * sqrt (M : ℝ) := (by {
 rw [sqrt_mul (by norm_num) (M : ℝ)] at z7;
 exact z7.trans
  ((by ring : (R : ℝ) * ((2 * (M : ℝ)) * (sqrt 2 * sqrt (M : ℝ))) = (2 * sqrt 2) * ((R : ℝ) * (M : ℝ) * sqrt (M :
 ℝ))).le.trans ((mlmr (show 2 * sqrt 2 ≤ 4 by linarith) (by pzt)).trans_eq (by ring))) }); rw [div_le_div_iff₀ (mul_pos
 z1 z0) z1]; linarith [mlml z4 z1.le, (by pzt : 0 ≤ (R : ℝ) * (M : ℝ) * ((B : ℝ) * sqrt (M : ℝ)))]
end MacroSec
end PNP.AggarwalVitterExternalSortingCore
