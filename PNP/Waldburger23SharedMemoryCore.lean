/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GayMP24CAMPBroadcastCore

/-!
# Parameterized Shared-Memory Register Protocols Core (Waldburger 2023)

Formalizes the roundless and round-based parameterized shared-memory register protocol models,
concrete multiset semantics, non-counting abstract support semantics, copycat monotonicity,
abstraction soundness and completeness, and repaired normal-form step bounds from:
- Nicolas Waldburger, *"Checking Presence Reachability Properties on Parameterized Shared-Memory
  Systems"*, *48th MFCS 2023*, LIPIcs Vol. 272, Art. 88 (`doi:10.4230/LIPIcs.MFCS.2023.88`);
  extended version `arXiv:2306.17476v2` (Appendices A–B).

This module has zero `Mathlib` imports and anchors directly to `PNP.GayMP24CAMPBroadcastCore`.

## Main Contents

1. **Multiset, Map-Update, & Counting Utilities (`Section 1`):**
   - Finite-domain sums (`finSum`), multiset updates (`msAdd`, `msSub`, `msMove`), function update
     (`fnUpdate`), and duplicate-free filter counting built on
     `PNP.GayMP24CAMPBroadcastCore.nodup_length_le_of_subset` and `nodup_map_on`.
2. **Unified Parameterized Register System Engine (`Section 2`):**
   - Parametric register transition system `RegSys Loc Reg Data` supporting `read`, `write`, and
     `silent` (round-increment) steps, concrete multiset semantics (`ConcreteCfg`, `ConcreteExec`)
     with finite non-empty support, and non-counting abstract semantics (`AbstractCfg`,
     `AbstractExec`).
   - Unified `sys_copycat` (`Lemma 6`), `sys_lemma_A1`, `sys_lemma_A2`, `sys_mimicKeeping`,
     `sys_elim_reDesert`, and `sys_to_normalForm` preserving final register contents.
3. **Roundless Register Protocols (`Section 3`, Def. 1, Prop. 7, Repaired Prop. 8 NF):**
   - `RLProtocol`, `RLConcreteCfg`, `RLAbstractCfg` (enforcing `st(σ) ≠ ∅` in `Init_a`),
     `rl_copycat`, `rl_proposition_7`, `RLPresenceFormula`, `rlFormula_concrete_iff_abstract`,
     the repaired `4 * |Q| + dim` normal-form theorem (`rl_normalForm_exists`), and a concrete
     `10`-register witness (`rl_normalForm_dim_necessary`) refuting `4 * |Q|`.
4. **Round-Based Register Protocols (`Section 4`, Def. 14, Prop. 16, Repaired Lemmas B.10–B.11):**
   - `RBProtocol`, `RBConcreteCfg`, `RBAbstractCfg` (enforcing `I ≠ ∅` in `Init_a`),
     `rb_copycat`, `rb_proposition_16`, the repaired `|Q| * (2 * v + 5) + dim` per-round
     normal-form theorem (`rb_normalForm_exists`), and a concrete `10`-register witness
     (`rb_normalForm_dim_necessary`) refuting `|Q| * (2 * v + 5)`.
-/

set_option autoImplicit false

namespace PNP.Waldburger23SharedMemoryCore

open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Finite Sums, Multiset Updates, and Counting Helpers -/

section Helpers

/-- Sum of a `Nat`-valued function over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

private theorem foldl_add_init {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

private theorem foldl_add_pos_iff {α : Type} (f : α → Nat) (l : List α) :
    0 < l.foldl (fun acc x => acc + f x) 0 ↔ ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init f xs (f x)]
    constructor
    · intro hpos
      by_cases hx : 0 < f x
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have hrest : 0 < xs.foldl (fun acc y => acc + f y) 0 := by omega
        obtain ⟨y, hy, hypos⟩ := ih.1 hrest
        exact ⟨y, List.mem_cons_of_mem x hy, hypos⟩
    · rintro ⟨y, hy, hypos⟩
      rw [List.mem_cons] at hy
      cases hy with
      | inl heq => subst heq; omega
      | inr hmem =>
        have hrest : 0 < xs.foldl (fun acc z => acc + f z) 0 := ih.2 ⟨y, hmem, hypos⟩
        omega

/-- `finSum f` is positive if and only if some index `i : Fin n` has `0 < f i`. -/
theorem finSum_pos_iff {n : Nat} (f : Fin n → Nat) :
    0 < finSum f ↔ ∃ i : Fin n, 0 < f i := by
  unfold finSum
  rw [foldl_add_pos_iff]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

/-- Pointwise function update `f[k ↦ v]`. -/
def fnUpdate {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

/-- Evaluating an updated function at the updated key returns the new value. -/
@[simp] theorem fnUpdate_same {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    fnUpdate f k v k = v := by
  simp [fnUpdate]

/-- Evaluating an updated function at a different key returns the previous value. -/
theorem fnUpdate_ne {α β : Type} [DecidableEq α] (f : α → β) {k x : α} (hne : x ≠ k) (v : β) :
    fnUpdate f k v x = f x := by
  simp [fnUpdate, hne]

/-- Overwriting a key twice with the same value is idempotent. -/
theorem fnUpdate_idemp {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    fnUpdate (fnUpdate f k v) k v = fnUpdate f k v := by
  funext x
  by_cases h : x = k <;> simp [fnUpdate, h]

/-- Add one copy of `x` to a multiset represented as `α → Nat`. -/
def msAdd {α : Type} [DecidableEq α] (μ : α → Nat) (x : α) : α → Nat :=
  fun y => if y = x then μ y + 1 else μ y

/-- Remove one copy of `x` from a multiset represented as `α → Nat`. -/
def msSub {α : Type} [DecidableEq α] (μ : α → Nat) (x : α) : α → Nat :=
  fun y => if y = x then μ y - 1 else μ y

/-- Move one process from `src` to `dst` in a multiset `μ`. -/
def msMove {α : Type} [DecidableEq α] (μ : α → Nat) (src dst : α) : α → Nat :=
  msAdd (msSub μ src) dst

/-- Adding `x` commutes with moving `src → dst` whenever `0 < μ src`. -/
theorem msMove_msAdd_comm {α : Type} [DecidableEq α] (μ : α → Nat) {src dst x : α}
    (hsrc : 0 < μ src) :
    msMove (msAdd μ x) src dst = msAdd (msMove μ src dst) x := by
  funext y
  unfold msMove msAdd msSub
  by_cases h1 : y = dst
  · subst h1
    by_cases h2 : y = x
    · subst h2
      by_cases h3 : y = src
      · subst h3; simp only [↓reduceIte]; omega
      · simp only [↓reduceIte, h3]
    · by_cases h3 : y = src
      · subst h3; simp only [↓reduceIte, h2]
      · simp only [↓reduceIte, h2, h3]
  · by_cases h2 : y = x
    · subst h2
      by_cases h3 : y = src
      · subst h3; simp only [h1, ↓reduceIte]; omega
      · simp only [h1, ↓reduceIte, h3]
    · by_cases h3 : y = src
      · subst h3; simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte, h3]

/-- Moving `src → dst` leaves `dst` strictly positive. -/
theorem msMove_dst_pos {α : Type} [DecidableEq α] (μ : α → Nat) (src dst : α) :
    0 < msMove μ src dst dst := by
  unfold msMove msAdd msSub; simp

/-- Repeating `msMove` `k` times from `src` to `dst` transfers `k` copies when `src ≠ dst`. -/
theorem msMove_iter_ne {α : Type} [DecidableEq α] (μ : α → Nat) {src dst : α}
    (hne : src ≠ dst) (k : Nat) :
    Nat.repeat (fun m => msMove m src dst) k μ =
      fun y => if y = dst then μ y + k else if y = src then μ y - k else μ y := by
  induction k with
  | zero =>
    funext y
    simp only [Nat.repeat, Nat.add_zero, Nat.sub_zero]
    by_cases hd : y = dst
    · simp [hd]
    · by_cases hs : y = src <;> simp [hd, hs]
  | succ k ih =>
    funext y
    change msMove (Nat.repeat (fun m => msMove m src dst) k μ) src dst y = _
    rw [ih]
    unfold msMove msAdd msSub
    by_cases hd : y = dst
    · subst hd
      have hns : y ≠ src := hne.symm
      simp only [↓reduceIte, hns]; omega
    · by_cases hs : y = src
      · subst hs
        simp only [hd, ↓reduceIte]; omega
      · simp only [hd, hs, ↓reduceIte]

/-- Self-loop movement `msMove μ q q = μ` whenever `0 < μ q`. -/
theorem msMove_self {α : Type} [DecidableEq α] (μ : α → Nat) {q : α} (hq : 0 < μ q) :
    msMove μ q q = μ := by
  funext y
  unfold msMove msAdd msSub
  by_cases hy : y = q
  · subst hy; simp; omega
  · simp [hy]

/-- Filtering a `Nodup` list preserves `Nodup`. -/
theorem nodup_filter' {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => h.1 (List.mem_filter.1 hmem).1, ih h.2⟩

/-- Counting elements satisfying `p || q` is at most the sum of individual filter counts. -/
theorem length_filter_or_le {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

/-- Pointwise implication on `l` yields monotonicity of filtered list lengths. -/
theorem length_filter_mono {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hp : p x
    · cases q x <;> simp <;> omega
    · have hq : q x = true := h x List.mem_cons_self hp
      simp [hq]; omega

/-- If every element of `l` satisfies `p`, then `(l.filter p).length = l.length`. -/
theorem length_filter_all {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true) : (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, h x List.mem_cons_self, ↓reduceIte, List.length_cons]
    exact congrArg (· + 1) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- Injection from `l.filter p` into a finite codomain list `S` bounds `(l.filter p).length ≤ S.length`. -/
theorem length_filter_le_of_inj {α β : Type} [DecidableEq β]
    {l : List α} {S : List β} {p : α → Bool} (hn : l.Nodup) (f : α → β)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → f x = f y → x = y)
    (hmem : ∀ x ∈ l, p x = true → f x ∈ S) :
    (l.filter p).length ≤ S.length := by
  have hnf : (l.filter p).Nodup := nodup_filter' p hn
  have hnm : ((l.filter p).map f).Nodup := by
    apply nodup_map_on hnf
    intro x hx y hy hfx
    have hx' := List.mem_filter.1 hx
    have hy' := List.mem_filter.1 hy
    exact hinj x hx'.1 y hy'.1 hx'.2 hy'.2 hfx
  have hsub : ∀ z ∈ (l.filter p).map f, z ∈ S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have hx' := List.mem_filter.1 hx
    exact hmem x hx'.1 hx'.2
  simpa [List.length_map] using nodup_length_le_of_subset hnm hsub

/-- Cartesian product list `Fin n × Fin m` of length `n * m`. -/
def finProdList (n m : Nat) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap (fun i => (List.finRange m).map (fun j => (i, j)))

/-- Every pair `(i, j) : Fin n × Fin m` belongs to `finProdList n m`. -/
theorem mem_finProdList {n m : Nat} (p : Fin n × Fin m) : p ∈ finProdList n m := by
  unfold finProdList
  rw [List.mem_flatMap]
  exact ⟨p.1, List.mem_finRange p.1, List.mem_map.2 ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

/-- Length of `finProdList n m` equals `n * m`. -/
theorem length_finProdList (n m : Nat) : (finProdList n m).length = n * m := by
  unfold finProdList
  have hlen : ∀ (l : List (Fin n)),
      (l.flatMap (fun i => (List.finRange m).map (fun j => (i, j)))).length = l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons _ xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
        List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hlen, List.length_finRange]

/-- List of all `(i, b) : Fin n × Bool` pairs, of length `2 * n`. -/
def finBoolList (n : Nat) : List (Fin n × Bool) :=
  (List.finRange n).flatMap (fun i => [(i, false), (i, true)])

/-- Every pair `(i, b) : Fin n × Bool` belongs to `finBoolList n`. -/
theorem mem_finBoolList {n : Nat} (p : Fin n × Bool) : p ∈ finBoolList n := by
  rcases p with ⟨i, b⟩
  unfold finBoolList
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  cases b <;> simp

/-- Length of `finBoolList n` equals `2 * n`. -/
theorem length_finBoolList (n : Nat) : (finBoolList n).length = 2 * n := by
  unfold finBoolList
  have hlen : ∀ (l : List (Fin n)),
      (l.flatMap (fun i => [(i, false), (i, true)])).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  rw [hlen, List.length_finRange]

/-- Split a list at an arbitrary valid index `i`. -/
theorem list_split_at {α : Type} (l : List α) (i : Fin l.length) :
    l = l.take i.val ++ l[i] :: l.drop (i.val + 1) := by
  have h1 := List.take_append_drop i.val l
  rw [List.drop_eq_getElem_cons i.isLt] at h1
  exact h1.symm

/-- Snoc-based (reverse) induction principle on lists without `Mathlib`. -/
theorem list_reverse_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) : ∀ l, P l := by
  intro l
  suffices ∀ n (l : List α), l.length ≤ n → P l from this l.length l (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l hl
    have hnilL : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnilL]; exact hnil
  | succ n ih =>
    intro l hl
    cases hrev : l.reverse with
    | nil =>
      have hlen0 : l.length = 0 := by
        have := congrArg List.length hrev
        simpa using this
      rw [List.eq_nil_of_length_eq_zero hlen0]; exact hnil
    | cons x xs =>
      have hlEq : l = xs.reverse ++ [x] := by
        have h1 := congrArg List.reverse hrev
        simp only [List.reverse_reverse, List.reverse_cons] at h1
        exact h1
      rw [hlEq]
      apply hsnoc
      apply ih
      have hlenEq := congrArg List.length hlEq
      simp only [List.length_append, List.length_singleton] at hlenEq
      omega

end Helpers

/-! ## Section 2: Unified Parameterized Shared-Memory Engine -/

section UnifiedEngine

/-- Register action of a generic shared-memory transition system. -/
inductive RegAct (Reg Data : Type) where
  -- Non-atomic read of `val` from register `reg`.
  | read (reg : Reg) (val : Data)
  -- Non-atomic write of `val` to register `reg`.
  | write (reg : Reg) (val : Data)
  -- Silent move modifying only process location (used for round increments `Inc`).
  | silent
  deriving DecidableEq, Repr

/-- Generic move `(src, act, dst)` in a shared-memory transition system. -/
structure RegMove (Loc Reg Data : Type) where
  -- Source location.
  src : Loc
  -- Register or silent action.
  act : RegAct Reg Data
  -- Destination location.
  dst : Loc
  deriving DecidableEq, Repr

/-- Concrete multiset configuration `⟨st, data⟩` over locations `Loc` and registers `Reg`. -/
structure ConcreteCfg (Loc Reg Data : Type) where
  -- Multiplicity of processes at each location.
  st : Loc → Nat
  -- Current value stored in each register.
  data : Reg → Data

/-- Abstract support configuration `⟨st, data⟩` over locations `Loc` and registers `Reg`. -/
structure AbstractCfg (Loc Reg Data : Type) where
  -- Boolean indicator of populated locations.
  st : Loc → Bool
  -- Current value stored in each register.
  data : Reg → Data

/-- Extensionality for abstract configurations. -/
theorem AbstractCfg.ext {Loc Reg Data : Type} {σ₁ σ₂ : AbstractCfg Loc Reg Data}
    (hst : ∀ q, σ₁.st q = σ₂.st q) (hdata : ∀ r, σ₁.data r = σ₂.data r) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  simp only [AbstractCfg.mk.injEq]
  exact ⟨funext hst, funext hdata⟩

/-- Finite support predicate on concrete configurations (`∑ μ < ∞`). -/
def ConcreteCfg.FinSupp {Loc Reg Data : Type} (γ : ConcreteCfg Loc Reg Data) : Prop :=
  ∃ S : List Loc, ∀ q, 0 < γ.st q → q ∈ S

/-- Non-emptiness predicate on concrete configurations (`0 < ∑ μ`). -/
def ConcreteCfg.NonEmpty {Loc Reg Data : Type} (γ : ConcreteCfg Loc Reg Data) : Prop :=
  ∃ q : Loc, 0 < γ.st q

/-- Finite support predicate on abstract configurations. -/
def AbstractCfg.FinSupp {Loc Reg Data : Type} (σ : AbstractCfg Loc Reg Data) : Prop :=
  ∃ S : List Loc, ∀ q, σ.st q = true → q ∈ S

/-- Non-emptiness predicate on abstract configurations (`st(σ) ≠ ∅`). -/
def AbstractCfg.NonEmpty {Loc Reg Data : Type} (σ : AbstractCfg Loc Reg Data) : Prop :=
  ∃ q : Loc, σ.st q = true

/-- Support projection `abst(γ) := ⟨supp(γ), data(γ)⟩`. -/
def abstCfg {Loc Reg Data : Type} (γ : ConcreteCfg Loc Reg Data) : AbstractCfg Loc Reg Data :=
  ⟨fun q => decide (0 < γ.st q), γ.data⟩

/-- Single concrete step under move predicate `Allowed : RegMove Loc Reg Data → Prop`. -/
def ConcreteStep {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (Allowed : RegMove Loc Reg Data → Prop)
    (γ : ConcreteCfg Loc Reg Data) (m : RegMove Loc Reg Data)
    (γ' : ConcreteCfg Loc Reg Data) : Prop :=
  Allowed m ∧ 0 < γ.st m.src ∧ γ'.st = msMove γ.st m.src m.dst ∧
    match m.act with
    | .read r v => γ.data r = v ∧ γ'.data = γ.data
    | .write r v => γ'.data = fnUpdate γ.data r v
    | .silent => γ'.data = γ.data

/-- Concrete execution indexed by its list of moves. -/
inductive ConcreteExec {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (Allowed : RegMove Loc Reg Data → Prop) :
    ConcreteCfg Loc Reg Data → List (RegMove Loc Reg Data) → ConcreteCfg Loc Reg Data → Prop where
  | nil (γ) : ConcreteExec Allowed γ [] γ
  | cons {γ₁ γ₂ γ₃ m π} :
      ConcreteStep Allowed γ₁ m γ₂ → ConcreteExec Allowed γ₂ π γ₃ →
      ConcreteExec Allowed γ₁ (m :: π) γ₃

/-- Concatenation of concrete executions. -/
theorem ConcreteExec.append {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {γ₁ γ₂ γ₃ π₁ π₂}
    (h₁ : ConcreteExec Allowed γ₁ π₁ γ₂) (h₂ : ConcreteExec Allowed γ₂ π₂ γ₃) :
    ConcreteExec Allowed γ₁ (π₁ ++ π₂) γ₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- Concrete steps preserve finite support. -/
theorem concreteStep_finSupp {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {γ γ' m}
    (hfs : γ.FinSupp) (hs : ConcreteStep Allowed γ m γ') : γ'.FinSupp := by
  obtain ⟨S, hS⟩ := hfs
  refine ⟨m.dst :: S, fun q hq => ?_⟩
  rw [hs.2.2.1] at hq
  by_cases hqd : q = m.dst
  · subst hqd; exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (hS q ?_)
    unfold msMove msAdd msSub at hq
    simp only [hqd, ↓reduceIte] at hq
    by_cases hqs : q = m.src
    · subst hqs; simp at hq; omega
    · simp [hqs] at hq; exact hq

/-- Concrete executions preserve finite support. -/
theorem concreteExec_finSupp {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {γ γ' π}
    (hfs : γ.FinSupp) (h : ConcreteExec Allowed γ π γ') : γ'.FinSupp := by
  induction h with
  | nil _ => exact hfs
  | cons hs _ ih => exact ih (concreteStep_finSupp hfs hs)

private theorem concrete_repeat_step {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop}
    {γ : ConcreteCfg Loc Reg Data} {m : RegMove Loc Reg Data}
    (hall : Allowed m) (hread : ∀ r v, m.act = .read r v → γ.data r = v)
    (k : Nat) (hk : 1 ≤ k) (hsrc : k ≤ γ.st m.src) (hne : m.src ≠ m.dst) :
    ∃ π, ConcreteExec Allowed γ π
      ⟨Nat.repeat (fun μ => msMove μ m.src m.dst) k γ.st,
        match m.act with
        | .write r v => fnUpdate γ.data r v
        | _ => γ.data⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨[m], .cons ?_ (.nil _)⟩
      refine ⟨hall, by omega, rfl, ?_⟩
      cases hact : m.act with
      | read r v => exact ⟨hread r v hact, rfl⟩
      | write r v => rfl
      | silent => rfl
    | succ k' =>
      obtain ⟨π, hπ⟩ := ih (by omega) (by omega)
      refine ⟨π ++ [m], hπ.append (.cons ?_ (.nil _))⟩
      have hpos : 0 < Nat.repeat (fun μ => msMove μ m.src m.dst) (k' + 1) γ.st m.src := by
        rw [msMove_iter_ne γ.st hne (k' + 1)]
        simp [hne]; omega
      refine ⟨hall, hpos, rfl, ?_⟩
      cases hact : m.act with
      | read r v => exact ⟨hread r v hact, rfl⟩
      | write r v => exact (fnUpdate_idemp γ.data r v).symm
      | silent => rfl

/-- **Unified Copycat Lemma (`Lemma 6`).** Adding a process at an appropriate initial location
allows replicating a process at any populated final location. -/
theorem sys_copycat {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop}
    {γ₁ γ₂ : ConcreteCfg Loc Reg Data} {π}
    (hrun : ConcreteExec Allowed γ₁ π γ₂) {q₂ : Loc} (hq₂ : 0 < γ₂.st q₂) :
    ∃ q₁ : Loc, 0 < γ₁.st q₁ ∧
      ∃ π', ConcreteExec Allowed ⟨msAdd γ₁.st q₁, γ₁.data⟩ π' ⟨msAdd γ₂.st q₂, γ₂.data⟩ := by
  induction hrun generalizing q₂ with
  | nil γ => exact ⟨q₂, hq₂, [], .nil _⟩
  | @cons γ₁ γ₂ γ₃ m rest hstep _ ih =>
    obtain ⟨qmid, hqmid, π', hπ'⟩ := ih hq₂
    rcases hstep with ⟨hall, hsrc, hst2, hdata2⟩
    by_cases hdst : qmid = m.dst
    · subst hdst
      refine ⟨m.src, hsrc, m :: m :: π', ?_⟩
      have h1 : ConcreteStep Allowed ⟨msAdd γ₁.st m.src, γ₁.data⟩ m
          ⟨msAdd γ₂.st m.src, γ₂.data⟩ := by
        refine ⟨hall, by unfold msAdd; simp, ?_, ?_⟩
        · rw [hst2]; exact (msMove_msAdd_comm γ₁.st (dst := m.dst) (x := m.src) hsrc).symm
        · cases hact : m.act <;> rw [hact] at hdata2 <;> exact hdata2
      have h2 : ConcreteStep Allowed ⟨msAdd γ₂.st m.src, γ₂.data⟩ m
          ⟨msAdd γ₂.st m.dst, γ₂.data⟩ := by
        refine ⟨hall, by unfold msAdd; simp, ?_, ?_⟩
        · funext y
          unfold msMove msAdd msSub
          by_cases h1 : y = m.dst
          · subst h1
            by_cases h2 : m.dst = m.src
            · simp only [↓reduceIte, h2]; omega
            · simp only [↓reduceIte, h2]
          · by_cases h2 : y = m.src
            · subst h2; simp only [h1, ↓reduceIte]; omega
            · simp only [h1, h2, ↓reduceIte]
        · cases hact : m.act with
          | read r v =>
            rw [hact] at hdata2
            exact ⟨by rw [hdata2.2]; exact hdata2.1, rfl⟩
          | write r v =>
            rw [hact] at hdata2
            rw [hdata2]; exact (fnUpdate_idemp γ₁.data r v).symm
          | silent => rfl
      exact .cons h1 (.cons h2 hπ')
    · have hqmid1 : 0 < γ₁.st qmid := by
        rw [hst2] at hqmid
        unfold msMove msAdd msSub at hqmid
        simp only [hdst, ↓reduceIte] at hqmid
        by_cases hs : qmid = m.src
        · subst hs; simp at hqmid; omega
        · simp [hs] at hqmid; exact hqmid
      refine ⟨qmid, hqmid1, m :: π', .cons ?_ hπ'⟩
      refine ⟨hall, ?_, ?_, ?_⟩
      · unfold msAdd
        by_cases hq : m.src = qmid <;> simp [hq] <;> omega
      · rw [hst2]; exact (msMove_msAdd_comm γ₁.st (dst := m.dst) (x := qmid) hsrc).symm
      · cases hact : m.act <;> rw [hact] at hdata2 <;> exact hdata2

/-- Abstract step enabledness predicate. -/
def sysStepEnabled {Loc Reg Data : Type} (Allowed : RegMove Loc Reg Data → Prop)
    (σ : AbstractCfg Loc Reg Data) (m : RegMove Loc Reg Data) : Prop :=
  Allowed m ∧ σ.st m.src = true ∧
    match m.act with
    | .read r v => σ.data r = v
    | .write _ _ => True
    | .silent => True

/-- Deterministic application of a deserting or non-deserting abstract step. -/
def sysApplyStep {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ : AbstractCfg Loc Reg Data) (m : RegMove Loc Reg Data) (desert : Bool) :
    AbstractCfg Loc Reg Data :=
  { st := fun q =>
      if q = m.dst then true
      else if desert && decide (q = m.src) then false
      else σ.st q
    data := match m.act with
      | .write r v => fnUpdate σ.data r v
      | _ => σ.data }

/-- Validity of a sequence of abstract steps `(m, desert)` starting from `σ`. -/
def sysExecValid {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (Allowed : RegMove Loc Reg Data → Prop) :
    AbstractCfg Loc Reg Data → List (RegMove Loc Reg Data × Bool) → Prop
  | _, [] => True
  | σ, (m, b) :: rest =>
      sysStepEnabled Allowed σ m ∧ sysExecValid Allowed (sysApplyStep σ m b) rest

/-- Final abstract configuration reached by executing `ρ` from `σ`. -/
def sysRunFrom {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg] :
    AbstractCfg Loc Reg Data → List (RegMove Loc Reg Data × Bool) → AbstractCfg Loc Reg Data
  | σ, [] => σ
  | σ, (m, b) :: rest => sysRunFrom (sysApplyStep σ m b) rest

/-- Abstract execution `σ —ρ→ σ'`. -/
def AbstractExec {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (Allowed : RegMove Loc Reg Data → Prop)
    (σ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool))
    (σ' : AbstractCfg Loc Reg Data) : Prop :=
  sysExecValid Allowed σ ρ ∧ sysRunFrom σ ρ = σ'

/-- Running an appended step sequence equals sequential execution. -/
theorem sysRunFrom_append {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ : AbstractCfg Loc Reg Data) (ρ₁ ρ₂ : List (RegMove Loc Reg Data × Bool)) :
    sysRunFrom σ (ρ₁ ++ ρ₂) = sysRunFrom (sysRunFrom σ ρ₁) ρ₂ := by
  induction ρ₁ generalizing σ with
  | nil => rfl
  | cons e rest ih => exact ih (sysApplyStep σ e.1 e.2)

/-- Validity of an appended step sequence splits across prefix and suffix. -/
theorem sysExecValid_append {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ ρ₁ ρ₂} :
    sysExecValid Allowed σ (ρ₁ ++ ρ₂) ↔
      sysExecValid Allowed σ ρ₁ ∧ sysExecValid Allowed (sysRunFrom σ ρ₁) ρ₂ := by
  induction ρ₁ generalizing σ with
  | nil => simp [sysExecValid, sysRunFrom]
  | cons e rest ih =>
    simp only [List.cons_append, sysExecValid, sysRunFrom]
    rw [ih]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Concatenation of two abstract executions. -/
theorem AbstractExec.append {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₁ σ₂ σ₃ ρ₁ ρ₂}
    (h₁ : AbstractExec Allowed σ₁ ρ₁ σ₂) (h₂ : AbstractExec Allowed σ₂ ρ₂ σ₃) :
    AbstractExec Allowed σ₁ (ρ₁ ++ ρ₂) σ₃ :=
  ⟨sysExecValid_append.2 ⟨h₁.1, h₁.2.symm ▸ h₂.1⟩, by rw [sysRunFrom_append, h₁.2, h₂.2]⟩

/-- Single abstract step preserves non-emptiness. -/
theorem sysApplyStep_nonEmpty {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ : AbstractCfg Loc Reg Data) (m : RegMove Loc Reg Data) (b : Bool) :
    (sysApplyStep σ m b).NonEmpty :=
  ⟨m.dst, by simp [sysApplyStep]⟩

/-- Abstract executions preserve non-emptiness. -/
theorem abstractExec_nonEmpty {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ σ' ρ}
    (hne : σ.NonEmpty) (h : AbstractExec Allowed σ ρ σ') : σ'.NonEmpty := by
  have hEq := h.2
  subst hEq
  clear h
  induction ρ generalizing σ with
  | nil => exact hne
  | cons e rest ih => exact ih (sysApplyStep_nonEmpty σ e.1 e.2)

/-- **Unified Lemma A.1.** Every concrete execution projects to an abstract execution. -/
theorem sys_lemma_A1 {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop}
    {γ γ' : ConcreteCfg Loc Reg Data} {π}
    (h : ConcreteExec Allowed γ π γ') :
    ∃ ρ, AbstractExec Allowed (abstCfg γ) ρ (abstCfg γ') := by
  induction h with
  | nil γ => exact ⟨[], trivial, rfl⟩
  | @cons γ₁ γ₂ γ₃ m rest hstep _ ih =>
    obtain ⟨ρ, hρv, hρr⟩ := ih
    rcases hstep with ⟨hall, hsrc, hst2, hdata2⟩
    let desert : Bool := decide (γ₂.st m.src = 0)
    have hen : sysStepEnabled Allowed (abstCfg γ₁) m := by
      refine ⟨hall, by simp [abstCfg, hsrc], ?_⟩
      cases hact : m.act with
      | read r v => rw [hact] at hdata2; exact hdata2.1
      | write _ _ => trivial
      | silent => trivial
    have habst : sysApplyStep (abstCfg γ₁) m desert = abstCfg γ₂ := by
      apply AbstractCfg.ext
      · intro q
        simp only [sysApplyStep, abstCfg]
        by_cases hqd : q = m.dst
        · have hpos : 0 < γ₂.st m.dst := by rw [hst2]; exact msMove_dst_pos γ₁.st m.src m.dst
          simp [hqd, hpos]
        · by_cases hqs : q = m.src
          · subst hqs
            simp only [hqd, ↓reduceIte, decide_true, Bool.and_true]
            by_cases hz : γ₂.st m.src = 0
            · simp [desert, hz]
            · have hpos : 0 < γ₂.st m.src := by omega
              simp [desert, hz, hsrc, hpos]
          · have heq : γ₂.st q = γ₁.st q := by
              rw [hst2]; unfold msMove msAdd msSub; simp [hqd, hqs]
            simp [hqd, hqs, heq]
      · intro r
        simp only [sysApplyStep, abstCfg]
        cases hact : m.act with
        | read r' v => rw [hact] at hdata2; exact hdata2.2.symm ▸ rfl
        | write r' v => rw [hact] at hdata2; rw [hdata2]
        | silent => rw [hact] at hdata2; exact hdata2.symm ▸ rfl
    exact ⟨(m, desert) :: ρ, ⟨hen, habst.symm ▸ hρv⟩, by simpa [sysRunFrom, habst] using hρr⟩

/-- **Unified Lemma A.2.** Every abstract execution from a finitely supported non-empty
configuration is realized by a finitely supported non-empty concrete execution. -/
theorem sys_lemma_A2 {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop}
    {σ σ' : AbstractCfg Loc Reg Data} {ρ}
    (hne : σ.NonEmpty) (hfs : σ.FinSupp) (h : AbstractExec Allowed σ ρ σ') :
    ∃ γ γ' π, γ.NonEmpty ∧ γ.FinSupp ∧ abstCfg γ = σ ∧ abstCfg γ' = σ' ∧
      ConcreteExec Allowed γ π γ' := by
  rcases h with ⟨hval, rfl⟩
  suffices ∀ (ρ : List (RegMove Loc Reg Data × Bool)), sysExecValid Allowed σ ρ →
      ∃ γ γ' π, γ.NonEmpty ∧ γ.FinSupp ∧ abstCfg γ = σ ∧ abstCfg γ' = sysRunFrom σ ρ ∧
        ConcreteExec Allowed γ π γ' by
    exact this ρ hval
  intro ρ
  refine list_reverse_ind (P := fun ρ => sysExecValid Allowed σ ρ →
      ∃ γ γ' π, γ.NonEmpty ∧ γ.FinSupp ∧ abstCfg γ = σ ∧ abstCfg γ' = sysRunFrom σ ρ ∧
        ConcreteExec Allowed γ π γ') ?_ ?_ ρ
  · intro _
    let γ : ConcreteCfg Loc Reg Data := ⟨fun q => if σ.st q then 1 else 0, σ.data⟩
    obtain ⟨q0, hq0⟩ := hne
    obtain ⟨S, hS⟩ := hfs
    have hγfs : γ.FinSupp := ⟨S, fun q hq => hS q (by cases h : σ.st q <;> simp [γ, h] at hq ⊢)⟩
    have ha : abstCfg γ = σ := AbstractCfg.ext
      (fun q => by cases h : σ.st q <;> simp [abstCfg, γ, h]) (fun _ => rfl)
    exact ⟨γ, γ, [], ⟨q0, by simp [γ, hq0]⟩, hγfs, ha, ha, .nil γ⟩
  · intro ρinit step ih hv
    have hsplit := sysExecValid_append.1 hv
    obtain ⟨γ₁, γ₂, π, hne1, hfs1, ha1, ha2, hrun⟩ := ih hsplit.1
    rcases step with ⟨m, desert⟩
    rcases hsplit.2.1 with ⟨hall, hsrcA, hactA⟩
    have hsrcPos : 0 < γ₂.st m.src := by
      have h1 : (abstCfg γ₂).st m.src = true := ha2.symm ▸ hsrcA
      simpa [abstCfg] using h1
    have hdataEq : γ₂.data = (sysRunFrom σ ρinit).data := congrArg AbstractCfg.data ha2
    have hread : ∀ r v, m.act = .read r v → γ₂.data r = v := by
      intro r v hact; rw [hdataEq]; simpa [hact] using hactA
    have hrunEnd : sysRunFrom σ (ρinit ++ [(m, desert)]) =
        sysApplyStep (sysRunFrom σ ρinit) m desert := by
      rw [sysRunFrom_append]; rfl
    by_cases hsd : m.src = m.dst
    · let γ₃ : ConcreteCfg Loc Reg Data :=
        ⟨msMove γ₂.st m.src m.dst,
          match m.act with | .write r v => fnUpdate γ₂.data r v | _ => γ₂.data⟩
      have hs3 : ConcreteStep Allowed γ₂ m γ₃ := by
        refine ⟨hall, hsrcPos, rfl, ?_⟩
        cases hact : m.act with
        | read r v => exact ⟨hread r v hact, by simp [γ₃, hact]⟩
        | write _ _ => simp [γ₃, hact]
        | silent => simp [γ₃, hact]
      refine ⟨γ₁, γ₃, π ++ [m], hne1, hfs1, ha1, ?_, hrun.append (.cons hs3 (.nil _))⟩
      rw [hrunEnd, ← ha2]
      apply AbstractCfg.ext
      · intro q
        have hms : γ₃.st = γ₂.st := by
          change msMove γ₂.st m.src m.dst = γ₂.st
          rw [← hsd]; exact msMove_self γ₂.st hsrcPos
        simp only [abstCfg, sysApplyStep, hms]
        by_cases hqd : q = m.dst
        · have hpos : 0 < γ₂.st m.dst := hsd ▸ hsrcPos
          simp [hqd, hpos]
        · have hqs : q ≠ m.src := fun h => hqd (h.trans hsd)
          simp [hqd, hqs]
      · intro r; simp [abstCfg, sysApplyStep, γ₃]
    · cases desert with
      | false =>
        obtain ⟨q₁, hq₁, π', hπ'⟩ := sys_copycat hrun hsrcPos
        let γ₁' : ConcreteCfg Loc Reg Data := ⟨msAdd γ₁.st q₁, γ₁.data⟩
        let γ₂' : ConcreteCfg Loc Reg Data := ⟨msAdd γ₂.st m.src, γ₂.data⟩
        let γ₃ : ConcreteCfg Loc Reg Data :=
          ⟨msMove γ₂'.st m.src m.dst,
            match m.act with | .write r v => fnUpdate γ₂.data r v | _ => γ₂.data⟩
        have hs3 : ConcreteStep Allowed γ₂' m γ₃ := by
          refine ⟨hall, by unfold γ₂' msAdd; simp, rfl, ?_⟩
          cases hact : m.act with
          | read r v => exact ⟨hread r v hact, by simp [γ₃, γ₂', hact]⟩
          | write _ _ => simp [γ₃, γ₂', hact]
          | silent => simp [γ₃, γ₂', hact]
        have hfs1' : γ₁'.FinSupp := by
          obtain ⟨S, hS⟩ := hfs1
          refine ⟨q₁ :: S, fun q hq => ?_⟩
          by_cases hqq : q = q₁
          · subst hqq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hS q (by simpa [γ₁', msAdd, hqq] using hq))
        have ha1' : abstCfg γ₁' = σ := by
          rw [← ha1]
          apply AbstractCfg.ext
          · intro q
            by_cases hqq : q = q₁
            · subst hqq; simp [abstCfg, γ₁', msAdd, hq₁]
            · simp [abstCfg, γ₁', msAdd, hqq]
          · intro _; rfl
        refine ⟨γ₁', γ₃, π' ++ [m], ⟨q₁, by unfold γ₁' msAdd; simp⟩, hfs1', ha1', ?_,
          hπ'.append (.cons hs3 (.nil _))⟩
        rw [hrunEnd, ← ha2]
        apply AbstractCfg.ext
        · intro q
          simp only [abstCfg, sysApplyStep, γ₃, γ₂', msMove, msAdd, msSub, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          by_cases hqd : q = m.dst
          · simp [hqd]
          · by_cases hqs : q = m.src
            · subst hqs; simp [hqd, hsrcPos]
            · simp [hqd, hqs]
        · intro r; simp [abstCfg, sysApplyStep, γ₃]
      | true =>
        obtain ⟨πrep, hrep⟩ := concrete_repeat_step hall hread (γ₂.st m.src) hsrcPos
          (Nat.le_refl _) hsd
        refine ⟨γ₁, _, π ++ πrep, hne1, hfs1, ha1, ?_, hrun.append hrep⟩
        rw [hrunEnd, ← ha2]
        apply AbstractCfg.ext
        · intro q
          simp only [abstCfg, sysApplyStep, Bool.true_and]
          rw [msMove_iter_ne γ₂.st hsd (γ₂.st m.src)]
          by_cases hqd : q = m.dst
          · simp [hqd]; omega
          · by_cases hqs : q = m.src
            · subst hqs; simp [hqd, Nat.sub_self]
            · simp [hqd, hqs]
        · intro r; simp [abstCfg, sysApplyStep]

/-- Add locations `K` to an abstract configuration without changing register values. -/
def AbstractCfg.unionSt {Loc Reg Data : Type} (σ : AbstractCfg Loc Reg Data) (K : Loc → Bool) :
    AbstractCfg Loc Reg Data :=
  ⟨fun q => σ.st q || K q, σ.data⟩

/-- Mimic an abstract execution while never deserting any location in `K`. -/
def sysMimicKeeping {Loc Reg Data : Type} (K : Loc → Bool)
    (ρ : List (RegMove Loc Reg Data × Bool)) : List (RegMove Loc Reg Data × Bool) :=
  ρ.map (fun e => (e.1, e.2 && !K e.1.src))

/-- `sysMimicKeeping` preserves validity and commutes with `unionSt K`. -/
theorem sysMimicKeeping_correct {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} (K : Loc → Bool)
    {σ : AbstractCfg Loc Reg Data} {ρ} (hv : sysExecValid Allowed σ ρ) :
    sysExecValid Allowed (σ.unionSt K) (sysMimicKeeping K ρ) ∧
    sysRunFrom (σ.unionSt K) (sysMimicKeeping K ρ) = (sysRunFrom σ ρ).unionSt K := by
  induction ρ generalizing σ with
  | nil => exact ⟨trivial, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    have hen' : sysStepEnabled Allowed (σ.unionSt K) m :=
      ⟨hall, by simp [AbstractCfg.unionSt, hsrc], hact⟩
    have hstepEq : sysApplyStep (σ.unionSt K) m (b && !K m.src) =
        (sysApplyStep σ m b).unionSt K := by
      apply AbstractCfg.ext
      · intro q
        simp only [sysApplyStep, AbstractCfg.unionSt]
        by_cases hqd : q = m.dst
        · simp [hqd]
        · by_cases hqs : q = m.src
          · subst hqs; cases b <;> cases K m.src <;> simp [hqd]
          · simp [hqd, hqs]
      · intro _; simp [sysApplyStep, AbstractCfg.unionSt]
    obtain ⟨hv', hr'⟩ := ih hvrest
    exact ⟨⟨hen', by simpa [sysMimicKeeping, hstepEq] using hv'⟩,
      by simpa [sysMimicKeeping, sysRunFrom, hstepEq] using hr'⟩

/-- Intermediate abstract configuration after `i` steps of `ρ`. -/
def sysStateAt {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ₀ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool)) (i : Nat) :
    AbstractCfg Loc Reg Data :=
  sysRunFrom σ₀ (ρ.take i)

/-- Every step `i` in a valid execution has its source location populated at `sysStateAt σ₀ ρ i`. -/
theorem sysExecValid_src_true {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop}
    {σ₀ : AbstractCfg Loc Reg Data} {ρ} (hv : sysExecValid Allowed σ₀ ρ) (i : Fin ρ.length) :
    (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.src = true := by
  have hsplit : ρ = ρ.take i.val ++ ρ[i] :: ρ.drop (i.val + 1) := list_split_at ρ i
  rw [hsplit] at hv
  exact (sysExecValid_append.1 hv).2.1.2.1

/-- Number of deserting steps in an abstract execution. -/
def sysDesertCount {Loc Reg Data : Type} (ρ : List (RegMove Loc Reg Data × Bool)) : Nat :=
  (ρ.filter (fun e => e.2)).length

/-- Predicate: every deserting step permanently clears its source location (`src ≠ dst`, and `src`
is never populated at any subsequent step). -/
def SysNoReDesert {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ₀ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool)) : Prop :=
  ∀ i : Fin ρ.length, (ρ[i]).2 = true →
    (ρ[i]).1.src ≠ (ρ[i]).1.dst ∧
    ∀ j : Nat, i.val < j → j ≤ ρ.length → (sysStateAt σ₀ ρ j).st (ρ[i]).1.src = false

private theorem sysRunFrom_add_unused {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ : AbstractCfg Loc Reg Data} (q : Loc)
    {p : List (RegMove Loc Reg Data × Bool)}
    (hv : sysExecValid Allowed σ p) (hun : ∀ e ∈ p, e.1.src ≠ q) :
    sysExecValid Allowed (σ.unionSt (fun x => decide (x = q))) p ∧
    sysRunFrom (σ.unionSt (fun x => decide (x = q))) p =
      (sysRunFrom σ p).unionSt (fun x => decide (x = q)) := by
  induction p generalizing σ with
  | nil => exact ⟨trivial, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    have hneq : m.src ≠ q := hun (m, b) List.mem_cons_self
    rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    have hen : sysStepEnabled Allowed (σ.unionSt (fun x => decide (x = q))) m :=
      ⟨hall, by simp [AbstractCfg.unionSt, hsrc], hact⟩
    have hstepEq : sysApplyStep (σ.unionSt (fun x => decide (x = q))) m b =
        (sysApplyStep σ m b).unionSt (fun x => decide (x = q)) := by
      apply AbstractCfg.ext
      · intro x
        simp only [sysApplyStep, AbstractCfg.unionSt]
        by_cases hxd : x = m.dst
        · simp [hxd]
        · by_cases hxs : x = m.src
          · subst hxs; cases b <;> simp [hxd, hneq]
          · simp [hxd, hxs]
      · intro _; simp [sysApplyStep, AbstractCfg.unionSt]
    obtain ⟨hvr, hrr⟩ := ih hvrest (fun e' he' => hun e' (List.mem_cons_of_mem _ he'))
    exact ⟨⟨hen, hstepEq.symm ▸ hvr⟩, by simpa [sysRunFrom, hstepEq] using hrr⟩

private theorem sysSplitFirstPop {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ : AbstractCfg Loc Reg Data} (q : Loc)
    (hq0 : σ.st q = false) {post : List (RegMove Loc Reg Data × Bool)}
    (hv : sysExecValid Allowed σ post)
    (hpop : ∃ k, k ≤ post.length ∧ (sysRunFrom σ (post.take k)).st q = true) :
    ∃ p₁ m b p₂, post = p₁ ++ (m, b) :: p₂ ∧ m.dst = q ∧ m.src ≠ q ∧
      (∀ e ∈ p₁, e.1.src ≠ q) := by
  induction post generalizing σ with
  | nil =>
    obtain ⟨k, hk, hst⟩ := hpop
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [sysRunFrom, hq0] at hst
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    rcases hv with ⟨⟨_, hsrc, _⟩, hvrest⟩
    have hneq : m.src ≠ q := fun h => by rw [h, hq0] at hsrc; cases hsrc
    by_cases hdst : m.dst = q
    · exact ⟨[], m, b, rest, rfl, hdst, hneq, fun _ h => by cases h⟩
    · have hq1 : (sysApplyStep σ m b).st q = false := by
        simp [sysApplyStep, Ne.symm hdst, Ne.symm hneq, hq0]
      have hpop' : ∃ k, k ≤ rest.length ∧
          (sysRunFrom (sysApplyStep σ m b) (rest.take k)).st q = true := by
        obtain ⟨k, hk, hst⟩ := hpop
        cases k with
        | zero => simp [sysRunFrom, hq0] at hst
        | succ k' => exact ⟨k', by simp at hk; omega, by simpa [sysRunFrom] using hst⟩
      obtain ⟨p₁, m', b', p₂, heq, hdst', hsrc', hun⟩ := ih hq1 hvrest hpop'
      refine ⟨(m, b) :: p₁, m', b', p₂, by simp [heq], hdst', hsrc', ?_⟩
      intro e' he'
      rw [List.mem_cons] at he'
      cases he' with
      | inl h => subst h; exact hneq
      | inr h => exact hun e' h

private theorem sysElimOneReDesert {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₀ : AbstractCfg Loc Reg Data}
    {ρ : List (RegMove Loc Reg Data × Bool)}
    (hv : sysExecValid Allowed σ₀ ρ) (hbad : ¬ SysNoReDesert σ₀ ρ) :
    ∃ ρ', sysExecValid Allowed σ₀ ρ' ∧ sysRunFrom σ₀ ρ' = sysRunFrom σ₀ ρ ∧
      sysDesertCount ρ' < sysDesertCount ρ := by
  have hEx : ∃ i : Fin ρ.length, (ρ[i]).2 = true ∧
      ((ρ[i]).1.src = (ρ[i]).1.dst ∨
        ∃ j : Nat, i.val < j ∧ j ≤ ρ.length ∧ (sysStateAt σ₀ ρ j).st (ρ[i]).1.src = true) := by
    apply Classical.byContradiction
    intro hall
    apply hbad
    intro i hi
    apply Classical.byContradiction
    intro hneg
    apply hall
    refine ⟨i, hi, ?_⟩
    by_cases hsd : (ρ[i]).1.src = (ρ[i]).1.dst
    · exact Or.inl hsd
    · right
      apply Classical.byContradiction
      intro hno
      apply hneg
      refine ⟨hsd, fun j hj1 hj2 => ?_⟩
      cases hval : (sysStateAt σ₀ ρ j).st (ρ[i]).1.src
      · rfl
      · exact False.elim (hno ⟨j, hj1, hj2, hval⟩)
  obtain ⟨i, hi, hcase⟩ := hEx
  let pre := ρ.take i.val
  let step := ρ[i]
  let post := ρ.drop (i.val + 1)
  have hsplit : ρ = pre ++ step :: post := list_split_at ρ i
  have hpreLen : pre.length = i.val := by simp [pre, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  have hpreV : sysExecValid Allowed σ₀ pre ∧
      sysExecValid Allowed (sysRunFrom σ₀ pre) (step :: post) := by
    have hv' := hv; rw [hsplit] at hv'; exact sysExecValid_append.1 hv'
  let σmid := sysRunFrom σ₀ pre
  let m := step.1
  have hstepEq : step = (m, true) := Prod.ext rfl hi
  have hen : sysStepEnabled Allowed σmid m := by
    have h := hpreV.2; rw [hstepEq] at h; exact h.1
  have hpostV : sysExecValid Allowed (sysApplyStep σmid m true) post := by
    have h := hpreV.2; rw [hstepEq] at h; exact h.2
  let ρ' := pre ++ (m, false) :: post
  have hdc : sysDesertCount ρ' < sysDesertCount ρ := by
    unfold sysDesertCount
    conv => rhs; rw [hsplit, hstepEq]
    simp only [ρ', List.filter_append, List.filter_cons, Bool.false_eq_true, ↓reduceIte,
      List.length_append, List.length_cons]
    omega
  by_cases hsd : m.src = m.dst
  · have happEq : sysApplyStep σmid m false = sysApplyStep σmid m true := by
      apply AbstractCfg.ext
      · intro q
        simp only [sysApplyStep]
        by_cases hqd : q = m.dst
        · simp [hqd]
        · have hqs : q ≠ m.src := fun h => hqd (h.trans hsd)
          simp [hqd, hqs]
      · intro _; simp [sysApplyStep]
    refine ⟨ρ', sysExecValid_append.2 ⟨hpreV.1, ⟨hen, happEq.symm ▸ hpostV⟩⟩, ?_, hdc⟩
    conv => rhs; rw [hsplit, hstepEq]
    simp only [ρ', sysRunFrom_append, sysRunFrom, σmid, happEq]
  · have hre : ∃ j : Nat, i.val < j ∧ j ≤ ρ.length ∧ (sysStateAt σ₀ ρ j).st m.src = true := by
      cases hcase with
      | inl h => exact False.elim (hsd h)
      | inr h => exact h
    obtain ⟨j, hj1, hj2, hjst⟩ := hre
    have hqmid0 : (sysApplyStep σmid m true).st m.src = false := by
      simp [sysApplyStep, hsd]
    have hpop : ∃ k, k ≤ post.length ∧
        (sysRunFrom (sysApplyStep σmid m true) (post.take k)).st m.src = true := by
      refine ⟨j - (i.val + 1), by simp [post]; omega, ?_⟩
      have htake : ρ.take j = pre ++ (m, true) :: post.take (j - (i.val + 1)) := by
        conv => lhs; rw [hsplit]
        rw [List.take_append, List.take_of_length_le (by omega), hstepEq, hpreLen]
        have hlt : j - i.val = (j - (i.val + 1)) + 1 := by omega
        rw [hlt, List.take_succ_cons]
      have h1 : sysStateAt σ₀ ρ j =
          sysRunFrom (sysApplyStep σmid m true) (post.take (j - (i.val + 1))) := by
        unfold sysStateAt; rw [htake, sysRunFrom_append]; rfl
      simpa [h1] using hjst
    obtain ⟨p₁, m', b', p₂, hpostEq, hdst', _, hun⟩ := sysSplitFirstPop m.src hqmid0 hpostV hpop
    have happUnion : sysApplyStep σmid m false =
        (sysApplyStep σmid m true).unionSt (fun x => decide (x = m.src)) := by
      apply AbstractCfg.ext
      · intro x
        simp only [sysApplyStep, AbstractCfg.unionSt]
        by_cases hxd : x = m.dst
        · simp [hxd]
        · by_cases hxs : x = m.src
          · subst hxs; simp [hxd, hen.2.1]
          · simp [hxd, hxs]
      · intro _; simp [sysApplyStep, AbstractCfg.unionSt]
    have hpostSplit : sysExecValid Allowed (sysApplyStep σmid m true) p₁ ∧
        sysExecValid Allowed (sysRunFrom (sysApplyStep σmid m true) p₁) ((m', b') :: p₂) := by
      rw [hpostEq] at hpostV; exact sysExecValid_append.1 hpostV
    obtain ⟨hp1V, hp1R⟩ := sysRunFrom_add_unused m.src hpostSplit.1 hun
    let σb := sysRunFrom (sysApplyStep σmid m true) p₁
    have hen' : sysStepEnabled Allowed (σb.unionSt (fun x => decide (x = m.src))) m' :=
      ⟨hpostSplit.2.1.1, by simp [AbstractCfg.unionSt, σb, hpostSplit.2.1.2.1], hpostSplit.2.1.2.2⟩
    have hafterEq : sysApplyStep (σb.unionSt (fun x => decide (x = m.src))) m' b' =
        sysApplyStep σb m' b' := by
      apply AbstractCfg.ext
      · intro x
        simp only [sysApplyStep, AbstractCfg.unionSt]
        by_cases hxd : x = m'.dst
        · simp [hxd]
        · have hxnq : x ≠ m.src := fun h => hxd (h.trans hdst'.symm)
          simp [hxd, hxnq]
      · intro _; simp [sysApplyStep, AbstractCfg.unionSt]
    refine ⟨ρ', ?_, ?_, hdc⟩
    · rw [show ρ' = pre ++ (m, false) :: (p₁ ++ (m', b') :: p₂) by simp [ρ', hpostEq]]
      refine sysExecValid_append.2 ⟨hpreV.1, ⟨hen, ?_⟩⟩
      rw [happUnion]
      refine sysExecValid_append.2 ⟨hp1V, ?_⟩
      rw [hp1R]
      exact ⟨hen', hafterEq.symm ▸ hpostSplit.2.2⟩
    · conv => rhs; rw [hsplit, hstepEq]
      simp only [ρ', hpostEq, sysRunFrom_append, sysRunFrom, σmid, happUnion, hp1R, σb, hafterEq]

/-- Every abstract execution has an equivalent execution satisfying `SysNoReDesert`. -/
theorem sys_elim_reDesert {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₀ : AbstractCfg Loc Reg Data}
    {ρ : List (RegMove Loc Reg Data × Bool)} (hv : sysExecValid Allowed σ₀ ρ) :
    ∃ ρ', sysExecValid Allowed σ₀ ρ' ∧ sysRunFrom σ₀ ρ' = sysRunFrom σ₀ ρ ∧
      SysNoReDesert σ₀ ρ' := by
  suffices ∀ n ρ, sysDesertCount ρ ≤ n → sysExecValid Allowed σ₀ ρ →
      ∃ ρ', sysExecValid Allowed σ₀ ρ' ∧ sysRunFrom σ₀ ρ' = sysRunFrom σ₀ ρ ∧
        SysNoReDesert σ₀ ρ' by
    exact this (sysDesertCount ρ) ρ (Nat.le_refl _) hv
  intro n
  induction n with
  | zero =>
    intro ρ hle hv
    refine ⟨ρ, hv, rfl, fun i hi => False.elim ?_⟩
    have hmem : ρ[i] ∈ ρ.filter (fun e => e.2) :=
      List.mem_filter.2 ⟨List.getElem_mem i.isLt, hi⟩
    have hpos : 0 < sysDesertCount ρ := List.length_pos_of_mem hmem
    omega
  | succ n ih =>
    intro ρ hle hv
    by_cases hok : SysNoReDesert σ₀ ρ
    · exact ⟨ρ, hv, rfl, hok⟩
    · obtain ⟨ρ', hv', hr', hlt⟩ := sysElimOneReDesert hv hok
      obtain ⟨ρ'', hv'', hr'', hok''⟩ := ih ρ' (by omega) hv'
      exact ⟨ρ'', hv'', hr''.trans hr', hok''⟩

/-- Whether a suffix `post` overwrites register `r` before any read of `r`. -/
def sysOverwrittenBeforeRead {Loc Reg Data : Type} [DecidableEq Reg]
    (r : Reg) : List (RegMove Loc Reg Data × Bool) → Bool
  | [] => false
  | (m, _) :: rest =>
    match m.act with
    | .read r' _ => if r' = r then false else sysOverwrittenBeforeRead r rest
    | .write r' _ => if r' = r then true else sysOverwrittenBeforeRead r rest
    | .silent => sysOverwrittenBeforeRead r rest

/-- Index of the first subsequent read of register `r` before any write to `r`, if any. -/
def sysFirstReadIndex {Loc Reg Data : Type} [DecidableEq Reg]
    (r : Reg) : List (RegMove Loc Reg Data × Bool) → Option Nat
  | [] => none
  | (m, _) :: rest =>
    match m.act with
    | .read r' _ => if r' = r then some 0 else (sysFirstReadIndex r rest).map (· + 1)
    | .write r' _ => if r' = r then none else (sysFirstReadIndex r rest).map (· + 1)
    | .silent => (sysFirstReadIndex r rest).map (· + 1)

private theorem sysFirstReadIndex_spec {Loc Reg Data : Type} [DecidableEq Reg]
    (r : Reg) (l : List (RegMove Loc Reg Data × Bool)) {off : Nat}
    (h : sysFirstReadIndex r l = some off) :
    ∃ (hlt : off < l.length) (v : Data), (l[off]'hlt).1.act = .read r v ∧
      ∀ t : Nat, (ht : t < off) → ∀ v', (l[t]'(Nat.lt_trans ht hlt)).1.act ≠ .write r v' := by
  induction l generalizing off with
  | nil => simp [sysFirstReadIndex] at h
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    cases hact : m.act with
    | read r' v =>
      simp only [sysFirstReadIndex, hact] at h
      by_cases hr : r' = r
      · subst hr; simp only [↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨by simp, v, hact, fun t ht => by omega⟩
      · simp only [hr, ↓reduceIte] at h
        cases hrec : sysFirstReadIndex r rest with
        | none => simp [hrec] at h
        | some off' =>
          simp only [hrec, Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨hlt, v'', hread, hnow⟩ := ih hrec
          refine ⟨by simp; omega, v'', hread, fun t ht v''' hwa => ?_⟩
          cases t with
          | zero => simp only [List.getElem_cons_zero] at hwa; rw [hact] at hwa; cases hwa
          | succ t' => exact hnow t' (by omega) v''' hwa
    | write r' v =>
      simp only [sysFirstReadIndex, hact] at h
      by_cases hr : r' = r
      · simp [hr] at h
      · simp only [hr, ↓reduceIte] at h
        cases hrec : sysFirstReadIndex r rest with
        | none => simp [hrec] at h
        | some off' =>
          simp only [hrec, Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨hlt, v'', hread, hnow⟩ := ih hrec
          refine ⟨by simp; omega, v'', hread, fun t ht v''' hwa => ?_⟩
          cases t with
          | zero =>
            simp only [List.getElem_cons_zero] at hwa; rw [hact] at hwa; cases hwa; exact hr rfl
          | succ t' => exact hnow t' (by omega) v''' hwa
    | silent =>
      simp only [sysFirstReadIndex, hact] at h
      cases hrec : sysFirstReadIndex r rest with
      | none => simp [hrec] at h
      | some off' =>
        simp only [hrec, Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hlt, v'', hread, hnow⟩ := ih hrec
        refine ⟨by simp; omega, v'', hread, fun t ht v''' hwa => ?_⟩
        cases t with
        | zero => simp only [List.getElem_cons_zero] at hwa; rw [hact] at hwa; cases hwa
        | succ t' => exact hnow t' (by omega) v''' hwa

private theorem sys_no_write_of_not_overwritten_none {Loc Reg Data : Type} [DecidableEq Reg]
    (r : Reg) (l : List (RegMove Loc Reg Data × Bool))
    (hov : sysOverwrittenBeforeRead r l = false) (hfr : sysFirstReadIndex r l = none) :
    ∀ t : Nat, (ht : t < l.length) → ∀ v, (l[t]'ht).1.act ≠ .write r v := by
  induction l with
  | nil => intro t ht; cases ht
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    cases hact : m.act with
    | read r' v =>
      simp only [sysOverwrittenBeforeRead, sysFirstReadIndex, hact] at hov hfr
      by_cases hr : r' = r
      · simp [hr] at hfr
      · simp only [hr, ↓reduceIte] at hov hfr
        have hfr' : sysFirstReadIndex r rest = none := by
          cases hrec : sysFirstReadIndex r rest <;> simp [hrec] at hfr ⊢
        intro t ht v' hwa
        cases t with
        | zero => simp only [List.getElem_cons_zero] at hwa; rw [hact] at hwa; cases hwa
        | succ t' => exact ih hov hfr' t' (by simp at ht; omega) v' hwa
    | write r' v =>
      simp only [sysOverwrittenBeforeRead, sysFirstReadIndex, hact] at hov hfr
      by_cases hr : r' = r
      · simp [hr] at hov
      · simp only [hr, ↓reduceIte] at hov hfr
        have hfr' : sysFirstReadIndex r rest = none := by
          cases hrec : sysFirstReadIndex r rest <;> simp [hrec] at hfr ⊢
        intro t ht v' hwa
        cases t with
        | zero =>
          simp only [List.getElem_cons_zero] at hwa; rw [hact] at hwa; cases hwa; exact hr rfl
        | succ t' => exact ih hov hfr' t' (by simp at ht; omega) v' hwa
    | silent =>
      simp only [sysOverwrittenBeforeRead, sysFirstReadIndex, hact] at hov hfr
      have hfr' : sysFirstReadIndex r rest = none := by
        cases hrec : sysFirstReadIndex r rest <;> simp [hrec] at hfr ⊢
      intro t ht v' hwa
      cases t with
      | zero => simp only [List.getElem_cons_zero] at hwa; rw [hact] at hwa; cases hwa
      | succ t' => exact ih hov hfr' t' (by simp at ht; omega) v' hwa

/-- Unified normal-form predicate preserving all final register values: no re-populated deserting
steps, and every step either deserts, populates a new location, or writes a register value that is
not overwritten before its next read (including the final write to each register). -/
def SysNormalForm {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ₀ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool)) : Prop :=
  SysNoReDesert σ₀ ρ ∧
  ∀ i : Fin ρ.length,
    (ρ[i]).2 = true ∨ (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst = false ∨
      ∃ r v, (ρ[i]).1.act = .write r v ∧ sysOverwrittenBeforeRead r (ρ.drop (i.val + 1)) = false

private theorem sysRunFrom_reg_diff {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop}
    {σ₁ σ₂ : AbstractCfg Loc Reg Data} (r : Reg)
    (hst : σ₁.st = σ₂.st) (hdata : ∀ r', r' ≠ r → σ₁.data r' = σ₂.data r')
    {post : List (RegMove Loc Reg Data × Bool)}
    (hv : sysExecValid Allowed σ₁ post) (hov : sysOverwrittenBeforeRead r post = true) :
    sysExecValid Allowed σ₂ post ∧ sysRunFrom σ₂ post = sysRunFrom σ₁ post ∧
      ∀ k ≤ post.length, (sysRunFrom σ₂ (post.take k)).st = (sysRunFrom σ₁ (post.take k)).st := by
  induction post generalizing σ₁ σ₂ with
  | nil => simp [sysOverwrittenBeforeRead] at hov
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    rcases hv with ⟨⟨hall, hsrc, hact⟩, hvrest⟩
    have hst' : (sysApplyStep σ₁ m b).st = (sysApplyStep σ₂ m b).st := by
      funext q; simp [sysApplyStep, hst]
    cases hactE : m.act with
    | read r' v =>
      simp only [sysOverwrittenBeforeRead, hactE] at hov
      have hne : r' ≠ r := fun h => by subst h; simp at hov
      have hen2 : sysStepEnabled Allowed σ₂ m :=
        ⟨hall, hst ▸ hsrc, by rw [hactE] at hact; simp only [hactE]; rw [← hdata r' hne]; exact hact⟩
      have hdata' : ∀ r'', r'' ≠ r → (sysApplyStep σ₁ m b).data r'' = (sysApplyStep σ₂ m b).data r'' :=
        fun r'' hr'' => by simpa [sysApplyStep, hactE] using hdata r'' hr''
      obtain ⟨hvr, hrr, hkr⟩ := ih hst' hdata' hvrest (by simpa [hne] using hov)
      refine ⟨⟨hen2, hvr⟩, hrr, fun k hk => ?_⟩
      cases k with
      | zero => exact hst.symm
      | succ k' => simpa [sysRunFrom] using hkr k' (by simp at hk; omega)
    | silent =>
      simp only [sysOverwrittenBeforeRead, hactE] at hov
      have hen2 : sysStepEnabled Allowed σ₂ m := ⟨hall, hst ▸ hsrc, by simp [hactE]⟩
      have hdata' : ∀ r'', r'' ≠ r → (sysApplyStep σ₁ m b).data r'' = (sysApplyStep σ₂ m b).data r'' :=
        fun r'' hr'' => by simpa [sysApplyStep, hactE] using hdata r'' hr''
      obtain ⟨hvr, hrr, hkr⟩ := ih hst' hdata' hvrest hov
      refine ⟨⟨hen2, hvr⟩, hrr, fun k hk => ?_⟩
      cases k with
      | zero => exact hst.symm
      | succ k' => simpa [sysRunFrom] using hkr k' (by simp at hk; omega)
    | write r' v =>
      have hen2 : sysStepEnabled Allowed σ₂ m := ⟨hall, hst ▸ hsrc, by simp [hactE]⟩
      by_cases heq : r' = r
      · subst heq
        have hcfgEq : sysApplyStep σ₂ m b = sysApplyStep σ₁ m b := by
          apply AbstractCfg.ext
          · intro q; simp [sysApplyStep, hst]
          · intro r''
            simp only [sysApplyStep, hactE, fnUpdate]
            by_cases hrr : r'' = r'
            · simp [hrr]
            · simp [hrr, (hdata r'' hrr).symm]
        refine ⟨⟨hen2, hcfgEq.symm ▸ hvrest⟩, by simp [sysRunFrom, hcfgEq], fun k _ => ?_⟩
        cases k with
        | zero => exact hst.symm
        | succ k' => simp [sysRunFrom, hcfgEq]
      · simp only [sysOverwrittenBeforeRead, hactE, heq, ↓reduceIte] at hov
        have hdata' : ∀ r'', r'' ≠ r →
            (sysApplyStep σ₁ m b).data r'' = (sysApplyStep σ₂ m b).data r'' := by
          intro r'' hr''
          simp only [sysApplyStep, hactE, fnUpdate]
          by_cases hrr : r'' = r'
          · simp [hrr]
          · simp [hrr, hdata r'' hr'']
        obtain ⟨hvr, hrr, hkr⟩ := ih hst' hdata' hvrest hov
        refine ⟨⟨hen2, hvr⟩, hrr, fun k hk => ?_⟩
        cases k with
        | zero => exact hst.symm
        | succ k' => simpa [sysRunFrom] using hkr k' (by simp at hk; omega)

private theorem sysDeleteRedundantStep {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₀ : AbstractCfg Loc Reg Data}
    {ρ : List (RegMove Loc Reg Data × Bool)}
    (hv : sysExecValid Allowed σ₀ ρ) (hnrd : SysNoReDesert σ₀ ρ)
    (i : Fin ρ.length) (hnd : (ρ[i]).2 = false)
    (hpop : (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst = true)
    (hred : (∀ r v, (ρ[i]).1.act ≠ .write r v) ∨
      (∃ r v, (ρ[i]).1.act = .write r v ∧
        sysOverwrittenBeforeRead r (ρ.drop (i.val + 1)) = true)) :
    let ρ' := ρ.take i.val ++ ρ.drop (i.val + 1)
    sysExecValid Allowed σ₀ ρ' ∧ sysRunFrom σ₀ ρ' = sysRunFrom σ₀ ρ ∧
      SysNoReDesert σ₀ ρ' ∧ ρ'.length < ρ.length := by
  let pre := ρ.take i.val
  let step := ρ[i]
  let post := ρ.drop (i.val + 1)
  have hsplit : ρ = pre ++ step :: post := list_split_at ρ i
  have hpreLen : pre.length = i.val := by simp [pre, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  have hpostLen : post.length = ρ.length - (i.val + 1) := List.length_drop
  have hpreV : sysExecValid Allowed σ₀ pre ∧
      sysExecValid Allowed (sysRunFrom σ₀ pre) (step :: post) := by
    have hv' := hv; rw [hsplit] at hv'; exact sysExecValid_append.1 hv'
  let σmid := sysRunFrom σ₀ pre
  have hstEq : (sysApplyStep σmid step.1 step.2).st = σmid.st := by
    funext q
    simp only [sysApplyStep, step, hnd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hqd : q = (ρ[i]).1.dst
    · subst hqd; simp only [↓reduceIte]; exact hpop.symm
    · simp only [hqd, ↓reduceIte]
  have hpostOk : sysExecValid Allowed σmid post ∧
      sysRunFrom σmid post = sysRunFrom (sysApplyStep σmid step.1 step.2) post ∧
      ∀ k ≤ post.length, (sysRunFrom σmid (post.take k)).st =
        (sysRunFrom (sysApplyStep σmid step.1 step.2) (post.take k)).st := by
    cases hred with
    | inl hnowrite =>
      have hcfgEq : sysApplyStep σmid step.1 step.2 = σmid := by
        apply AbstractCfg.ext (congrFun hstEq)
        intro r'
        cases hact : step.1.act with
        | write r v => exact False.elim (hnowrite r v hact)
        | read _ _ => simp [sysApplyStep, hact]
        | silent => simp [sysApplyStep, hact]
      exact ⟨hcfgEq ▸ hpreV.2.2, by rw [hcfgEq], fun _ _ => by rw [hcfgEq]⟩
    | inr hwrite =>
      obtain ⟨r, v, hact, hov⟩ := hwrite
      have hact' : step.1.act = .write r v := hact
      exact sysRunFrom_reg_diff r hstEq
        (fun r' hr' => by simp [sysApplyStep, hact', fnUpdate, hr']) hpreV.2.2 hov
  have hlen : (pre ++ post).length < ρ.length := by
    simp only [List.length_append, hpreLen, hpostLen]; omega
  refine ⟨sysExecValid_append.2 ⟨hpreV.1, hpostOk.1⟩, ?_, ?_, hlen⟩
  · conv => rhs; rw [hsplit]
    rw [sysRunFrom_append, sysRunFrom_append]; exact hpostOk.2.1
  · intro idx hidx
    let ρ' := pre ++ post
    have hρ'Len : (List.take i.val ρ ++ List.drop (i.val + 1) ρ).length = ρ.length - 1 := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hρ'Len2 : ρ'.length = ρ.length - 1 := hρ'Len
    have hstate_map : ∀ j : Nat, j ≤ ρ'.length →
        (sysStateAt σ₀ ρ' j).st =
        (sysStateAt σ₀ ρ (if j ≤ i.val then j else j + 1)).st := by
      intro j hj
      by_cases hji : j ≤ i.val
      · simp only [hji, ↓reduceIte, sysStateAt, ρ']
        conv => rhs; rw [hsplit]
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      · simp only [hji, ↓reduceIte, sysStateAt, ρ']
        have h1 : (pre ++ post).take j = pre ++ post.take (j - i.val) := by
          rw [List.take_append, List.take_of_length_le (by omega), hpreLen]
        have h2 : ρ.take (j + 1) = pre ++ step :: post.take (j - i.val) := by
          conv => lhs; rw [hsplit]
          rw [List.take_append, List.take_of_length_le (by omega), hpreLen]
          have hsub : j + 1 - i.val = (j - i.val) + 1 := by omega
          rw [hsub, List.take_succ_cons]
        rw [h1, h2, sysRunFrom_append, sysRunFrom_append]
        exact hpostOk.2.2 (j - i.val) (by omega)
    by_cases hlt : idx.val < i.val
    · let idx0 : Fin ρ.length := ⟨idx.val, by omega⟩
      have hget : ρ'[idx] = ρ[idx0] := by
        have h1 : ρ'[idx] = pre[idx.val]'(by omega) :=
          List.getElem_append_left (by omega : idx.val < pre.length)
        rw [h1]
        exact List.getElem_take
      have horig := hnrd idx0 (by rw [← hget]; exact hidx)
      refine ⟨by rw [hget]; exact horig.1, fun j hj1 hj2 => ?_⟩
      rw [hstate_map j hj2]
      have hjLt : j ≤ ρ.length - 1 := by omega
      have horigJ := horig.2 (if j ≤ i.val then j else j + 1)
        (by dsimp [idx0]; split <;> omega) (by split <;> omega)
      rw [hget]; exact horigJ
    · have hltOrig : idx.val + 1 < ρ.length := by have := idx.isLt; omega
      let idx1 : Fin ρ.length := ⟨idx.val + 1, hltOrig⟩
      have hget : ρ'[idx] = ρ[idx1] := by
        have h1 : ρ'[idx] = post[idx.val - pre.length]'(by omega) :=
          List.getElem_append_right (by omega : pre.length ≤ idx.val)
        rw [h1]
        have h2 : post[idx.val - pre.length]'(by omega) =
            ρ[i.val + 1 + (idx.val - pre.length)]'(by omega) := List.getElem_drop
        rw [h2]; congr 1; dsimp [idx1]; omega
      have horig := hnrd idx1 (by rw [← hget]; exact hidx)
      refine ⟨by rw [hget]; exact horig.1, fun j hj1 hj2 => ?_⟩
      rw [hstate_map j hj2]
      have hnotle : ¬ j ≤ i.val := by omega
      simp only [hnotle, ↓reduceIte]
      have hjLt : j ≤ ρ.length - 1 := by omega
      have horigJ := horig.2 (j + 1) (by dsimp [idx1]; omega) (by omega)
      rw [hget]; exact horigJ

/-- **Unified Normal-Form Reduction.** Every abstract execution has an equivalent normal-form
execution preserving initial and final locations and register contents. -/
theorem sys_to_normalForm {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop} {σ₀ : AbstractCfg Loc Reg Data}
    {ρ : List (RegMove Loc Reg Data × Bool)} (hv : sysExecValid Allowed σ₀ ρ) :
    ∃ ρ', sysExecValid Allowed σ₀ ρ' ∧ sysRunFrom σ₀ ρ' = sysRunFrom σ₀ ρ ∧
      SysNormalForm σ₀ ρ' := by
  obtain ⟨ρ₁, hv₁, hr₁, hnrd₁⟩ := sys_elim_reDesert hv
  suffices ∀ n ρ, ρ.length ≤ n → sysExecValid Allowed σ₀ ρ → SysNoReDesert σ₀ ρ →
      ∃ ρ', sysExecValid Allowed σ₀ ρ' ∧ sysRunFrom σ₀ ρ' = sysRunFrom σ₀ ρ ∧
        SysNormalForm σ₀ ρ' by
    obtain ⟨ρ', hv', hr', hnf'⟩ := this ρ₁.length ρ₁ (Nat.le_refl _) hv₁ hnrd₁
    exact ⟨ρ', hv', hr'.trans hr₁, hnf'⟩
  intro n
  induction n with
  | zero =>
    intro ρ hlen hv hnrd
    have hnil : ρ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], hv, rfl, hnrd, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro ρ hlen hv hnrd
    by_cases hnf : SysNormalForm σ₀ ρ
    · exact ⟨ρ, hv, rfl, hnf⟩
    · have hbad : ∃ i : Fin ρ.length, (ρ[i]).2 = false ∧
          (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst = true ∧
          ((∀ r v, (ρ[i]).1.act ≠ .write r v) ∨
            (∃ r v, (ρ[i]).1.act = .write r v ∧
              sysOverwrittenBeforeRead r (ρ.drop (i.val + 1)) = true)) := by
        apply Classical.byContradiction
        intro hno
        apply hnf
        refine ⟨hnrd, fun i => ?_⟩
        cases hb : (ρ[i]).2
        · cases hst : (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst
          · exact Or.inr (Or.inl rfl)
          · right; right
            cases hact : (ρ[i]).1.act with
            | write r v =>
              cases hov : sysOverwrittenBeforeRead r (ρ.drop (i.val + 1)) with
              | false => exact ⟨r, v, rfl, hov⟩
              | true => exact False.elim (hno ⟨i, hb, hst, Or.inr ⟨r, v, hact, hov⟩⟩)
            | read _ _ => exact False.elim (hno ⟨i, hb, hst, Or.inl (fun _ _ h => by rw [hact] at h; cases h)⟩)
            | silent => exact False.elim (hno ⟨i, hb, hst, Or.inl (fun _ _ h => by rw [hact] at h; cases h)⟩)
        · exact Or.inl rfl
      obtain ⟨i, hnd, hpop, hred⟩ := hbad
      obtain ⟨hv', hr', hnrd', hlt⟩ := sysDeleteRedundantStep hv hnrd i hnd hpop hred
      obtain ⟨ρ'', hv'', hr'', hnf''⟩ := ih _ (by omega) hv' hnrd'
      exact ⟨ρ'', hv'', hr''.trans hr', hnf''⟩

private theorem sys_exists_desert_between {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    (σ₀ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool))
    (q : Loc) {a b : Nat} (hab : a ≤ b) (hb : b ≤ ρ.length)
    (ha : (sysStateAt σ₀ ρ a).st q = true) (hbf : (sysStateAt σ₀ ρ b).st q = false) :
    ∃ k : Fin ρ.length, a ≤ k.val ∧ k.val < b ∧ (ρ[k]).2 = true ∧ (ρ[k]).1.src = q := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rw [ha] at hbf; cases hbf
  | succ b' ih =>
    by_cases heq : a = b' + 1
    · subst heq; rw [ha] at hbf; cases hbf
    · cases hmid : (sysStateAt σ₀ ρ b').st q
      · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ih (by omega) (by omega) hmid
        exact ⟨k, hk1, by omega, hk3, hk4⟩
      · have hlt : b' < ρ.length := by omega
        have hstep : sysStateAt σ₀ ρ (b' + 1) =
            sysApplyStep (sysStateAt σ₀ ρ b') (ρ[b']'hlt).1 (ρ[b']'hlt).2 := by
          unfold sysStateAt; rw [List.take_succ_eq_append_getElem hlt, sysRunFrom_append]; rfl
        rw [hstep] at hbf
        simp only [sysApplyStep] at hbf
        by_cases hqd : q = (ρ[b']'hlt).1.dst
        · simp [hqd] at hbf
        · simp only [hqd, ↓reduceIte] at hbf
          cases hdes : (ρ[b']'hlt).2
          · simp [hdes, hmid] at hbf
          · by_cases hqs : q = (ρ[b']'hlt).1.src
            · exact ⟨⟨b', hlt⟩, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hab heq),
                Nat.lt_succ_self b', hdes, hqs.symm⟩
            · simp [hdes, hqs, hmid] at hbf

/-- Unified normal-form injectivity lemma: in any valid normal-form execution, deserting steps
are injective on `src`, populating steps are injective on `dst`, read-before-overwrite writes are
injective into their first subsequent read step, and final writes are injective on `reg`. -/
theorem sys_normalForm_step_counts {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    {Allowed : RegMove Loc Reg Data → Prop}
    {σ₀ : AbstractCfg Loc Reg Data} {ρ : List (RegMove Loc Reg Data × Bool)}
    (hv : sysExecValid Allowed σ₀ ρ) (hnf : SysNormalForm σ₀ ρ)
    (sel : Fin ρ.length → Bool)
    (Ssrc : List Loc) (hSsrc : ∀ i : Fin ρ.length, sel i = true → (ρ[i]).2 = true → (ρ[i]).1.src ∈ Ssrc)
    (Sdst : List Loc) (hSdst : ∀ i : Fin ρ.length, sel i = true →
      (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst = false → (ρ[i]).1.dst ∈ Sdst)
    (Sreg : List Reg) (hSreg : ∀ i : Fin ρ.length, sel i = true →
      ∀ r v, (ρ[i]).1.act = .write r v → r ∈ Sreg)
    (Rread : List (Fin ρ.length))
    (hRread : ∀ i : Fin ρ.length, sel i = true → ∀ r v off, (ρ[i]).1.act = .write r v →
      sysFirstReadIndex r (ρ.drop (i.val + 1)) = some off →
      ∃ (hlt : i.val + 1 + off < ρ.length), (⟨i.val + 1 + off, hlt⟩ : Fin ρ.length) ∈ Rread) :
    ((List.finRange ρ.length).filter sel).length ≤
      Ssrc.length + Sdst.length + Rread.length + Sreg.length := by
  rcases hnf with ⟨hnrd, hstep⟩
  let allIdx := List.finRange ρ.length
  have hnAll : allIdx.Nodup := List.nodup_finRange ρ.length
  let isDes : Fin ρ.length → Bool := fun i => sel i && (ρ[i]).2
  let isPop : Fin ρ.length → Bool := fun i => sel i && !(sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst
  let isWRead : Fin ρ.length → Bool := fun i =>
    sel i && !(ρ[i]).2 && (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst &&
      match (ρ[i]).1.act with
      | .write r _ => (sysFirstReadIndex r (ρ.drop (i.val + 1))).isSome
      | _ => false
  let isWLast : Fin ρ.length → Bool := fun i =>
    sel i && !(ρ[i]).2 && (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst &&
      match (ρ[i]).1.act with
      | .write r _ => !(sysFirstReadIndex r (ρ.drop (i.val + 1))).isSome
      | _ => false
  have hDesLe : (allIdx.filter isDes).length ≤ Ssrc.length := by
    apply length_filter_le_of_inj hnAll (fun i => (ρ[i]).1.src)
    · intro i _ j _ hi hj hsrcEq
      simp only [isDes, Bool.and_eq_true] at hi hj
      apply Classical.byContradiction; intro hne
      cases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with
      | inl hlt =>
        have hfalse := (hnrd i hi.2).2 j.val hlt (by omega)
        have htrue := sysExecValid_src_true hv j
        rw [← hsrcEq, hfalse] at htrue; cases htrue
      | inr hlt =>
        have hfalse := (hnrd j hj.2).2 i.val hlt (by omega)
        have htrue := sysExecValid_src_true hv i
        rw [hsrcEq, hfalse] at htrue; cases htrue
    · intro i _ hi
      simp only [isDes, Bool.and_eq_true] at hi
      exact hSsrc i hi.1 hi.2
  have hPopLe : (allIdx.filter isPop).length ≤ Sdst.length := by
    apply length_filter_le_of_inj hnAll (fun i => (ρ[i]).1.dst)
    · intro i _ j _ hi hj hdstEq
      simp only [isPop, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
      have hpopTrue : ∀ k : Fin ρ.length, (sysStateAt σ₀ ρ (k.val + 1)).st (ρ[k]).1.dst = true := by
        intro k
        have hst : sysStateAt σ₀ ρ (k.val + 1) =
            sysApplyStep (sysStateAt σ₀ ρ k.val) (ρ[k]).1 (ρ[k]).2 := by
          unfold sysStateAt; rw [List.take_succ_eq_append_getElem k.isLt, sysRunFrom_append]; rfl
        rw [hst]; simp [sysApplyStep]
      apply Classical.byContradiction; intro hne
      cases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with
      | inl hlt =>
        obtain ⟨m, _, _, hmDes, hmSrc⟩ :=
          sys_exists_desert_between σ₀ ρ (ρ[i]).1.dst (by omega) (by omega) (hpopTrue i) (hdstEq ▸ hj.2)
        have hfalse := (hnrd m hmDes).2 (j.val + 1) (by omega) (by omega)
        have htrue : (sysStateAt σ₀ ρ (j.val + 1)).st (ρ[m]).1.src = true := by
          rw [hmSrc, hdstEq]; exact hpopTrue j
        rw [hfalse] at htrue; cases htrue
      | inr hlt =>
        obtain ⟨m, _, _, hmDes, hmSrc⟩ :=
          sys_exists_desert_between σ₀ ρ (ρ[j]).1.dst (by omega) (by omega) (hpopTrue j) (hdstEq.symm ▸ hi.2)
        have hfalse := (hnrd m hmDes).2 (i.val + 1) (by omega) (by omega)
        have htrue : (sysStateAt σ₀ ρ (i.val + 1)).st (ρ[m]).1.src = true := by
          rw [hmSrc, ← hdstEq]; exact hpopTrue i
        rw [hfalse] at htrue; cases htrue
    · intro i _ hi
      simp only [isPop, Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact hSdst i hi.1 hi.2
  have hWReadLe : (allIdx.filter isWRead).length ≤ Rread.length := by
    let mapRead : Fin ρ.length → Nat := fun i =>
      match (ρ[i]).1.act with
      | .write r _ =>
        match sysFirstReadIndex r (ρ.drop (i.val + 1)) with
        | some off => i.val + 1 + off
        | none => 0
      | _ => 0
    have h := length_filter_le_of_inj (S := Rread.map Fin.val) (p := isWRead) hnAll mapRead
      (by
        intro i _ j _ hi hj hmapEq
        simp only [isWRead, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
        cases hacti : (ρ[i]).1.act with
        | read _ _ => have h := hi.2; simp only [hacti] at h; cases h
        | silent => have h := hi.2; simp only [hacti] at h; cases h
        | write ri vi =>
          cases hactj : (ρ[j]).1.act with
          | read _ _ => have h := hj.2; simp only [hactj] at h; cases h
          | silent => have h := hj.2; simp only [hactj] at h; cases h
          | write rj vj =>
            have hi2 := hi.2; simp only [hacti] at hi2
            have hj2 := hj.2; simp only [hactj] at hj2
            cases hfri : sysFirstReadIndex ri (ρ.drop (i.val + 1)) with
            | none => rw [hfri] at hi2; cases hi2
            | some offi =>
              cases hfrj : sysFirstReadIndex rj (ρ.drop (j.val + 1)) with
              | none => rw [hfrj] at hj2; cases hj2
              | some offj =>
                have hacti' : (ρ[i.val]'i.isLt).1.act = .write ri vi := hacti
                have hactj' : (ρ[j.val]'j.isLt).1.act = .write rj vj := hactj
                have hmEq : i.val + 1 + offi = j.val + 1 + offj := by
                  simpa [mapRead, hacti', hactj', hfri, hfrj] using hmapEq
                obtain ⟨hli, vi', hri, hnowi⟩ := sysFirstReadIndex_spec ri _ hfri
                obtain ⟨hlj, vj', hrj, hnowj⟩ := sysFirstReadIndex_spec rj _ hfrj
                have hli' : i.val + 1 + offi < ρ.length := by simp at hli; omega
                have hlj' : j.val + 1 + offj < ρ.length := by simp at hlj; omega
                have hri' : (ρ[i.val + 1 + offi]'hli').1.act = .read ri vi' := by
                  simpa [List.getElem_drop] using hri
                have hrj' : (ρ[j.val + 1 + offj]'hlj').1.act = .read rj vj' := by
                  simpa [List.getElem_drop] using hrj
                have hregEq : ri = rj := by
                  have hsame : (ρ[i.val + 1 + offi]'hli').1.act =
                      (ρ[j.val + 1 + offj]'hlj').1.act := by simp only [hmEq]
                  rw [hri', hrj'] at hsame; cases hsame; rfl
                subst hregEq
                apply Classical.byContradiction; intro hne
                cases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with
                | inl hlt =>
                  have hnw := hnowi (j.val - (i.val + 1)) (by omega) vj
                  simp only [List.getElem_drop] at hnw
                  have hidxEq : i.val + 1 + (j.val - (i.val + 1)) = j.val := by omega
                  exact hnw (by simpa [hidxEq] using hactj')
                | inr hlt =>
                  have hnw := hnowj (i.val - (j.val + 1)) (by omega) vi
                  simp only [List.getElem_drop] at hnw
                  have hidxEq : j.val + 1 + (i.val - (j.val + 1)) = i.val := by omega
                  exact hnw (by simpa [hidxEq] using hacti'))
      (by
        intro i _ hi
        simp only [isWRead, Bool.and_eq_true, Bool.not_eq_true'] at hi
        cases hacti : (ρ[i]).1.act with
        | read _ _ => have h := hi.2; simp only [hacti] at h; cases h
        | silent => have h := hi.2; simp only [hacti] at h; cases h
        | write ri vi =>
          have hi2 := hi.2; simp only [hacti] at hi2
          cases hfri : sysFirstReadIndex ri (ρ.drop (i.val + 1)) with
          | none => rw [hfri] at hi2; cases hi2
          | some offi =>
            have hacti' : (ρ[i.val]'i.isLt).1.act = .write ri vi := hacti
            obtain ⟨hlt, hmemR⟩ := hRread i hi.1.1.1 ri vi offi hacti hfri
            exact List.mem_map.2 ⟨⟨i.val + 1 + offi, hlt⟩, hmemR, by simp [mapRead, hacti', hfri]⟩)
    simpa [List.length_map] using h
  have hWLastLe : (allIdx.filter isWLast).length ≤ Sreg.length := by
    let mapReg : Fin ρ.length → Option Reg := fun i =>
      match (ρ[i]).1.act with | .write r _ => some r | _ => none
    have h := length_filter_le_of_inj (S := Sreg.map some) (p := isWLast) hnAll mapReg
      (by
        intro i _ j _ hi hj hmapEq
        simp only [isWLast, Bool.and_eq_true, Bool.not_eq_true'] at hi hj
        cases hacti : (ρ[i]).1.act with
        | read _ _ => have h := hi.2; simp only [hacti] at h; cases h
        | silent => have h := hi.2; simp only [hacti] at h; cases h
        | write ri vi =>
          cases hactj : (ρ[j]).1.act with
          | read _ _ => have h := hj.2; simp only [hactj] at h; cases h
          | silent => have h := hj.2; simp only [hactj] at h; cases h
          | write rj vj =>
            have hacti' : (ρ[i.val]'i.isLt).1.act = .write ri vi := hacti
            have hactj' : (ρ[j.val]'j.isLt).1.act = .write rj vj := hactj
            have hregEq : ri = rj := Option.some.inj (by simpa [mapReg, hacti', hactj'] using hmapEq)
            subst hregEq
            have hfri : sysFirstReadIndex ri (ρ.drop (i.val + 1)) = none := by
              have hi2 := hi.2; simp only [hacti] at hi2
              cases hf : sysFirstReadIndex ri (ρ.drop (i.val + 1)) with
              | none => rfl
              | some _ => rw [hf] at hi2; cases hi2
            have hfrj : sysFirstReadIndex ri (ρ.drop (j.val + 1)) = none := by
              have hj2 := hj.2; simp only [hactj] at hj2
              cases hf : sysFirstReadIndex ri (ρ.drop (j.val + 1)) with
              | none => rfl
              | some _ => rw [hf] at hj2; cases hj2
            have hovi : sysOverwrittenBeforeRead ri (ρ.drop (i.val + 1)) = false := by
              rcases hstep i with hb | hp | ⟨r', v', hwa, hov⟩
              · rw [hb] at hi; exact absurd hi.1.1.2 (by decide)
              · rw [hp] at hi; exact absurd hi.1.2 (by decide)
              · rw [hacti] at hwa; cases hwa; exact hov
            have hovj : sysOverwrittenBeforeRead ri (ρ.drop (j.val + 1)) = false := by
              rcases hstep j with hb | hp | ⟨r', v', hwa, hov⟩
              · rw [hb] at hj; exact absurd hj.1.1.2 (by decide)
              · rw [hp] at hj; exact absurd hj.1.2 (by decide)
              · rw [hactj] at hwa; cases hwa; exact hov
            apply Classical.byContradiction; intro hne
            cases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with
            | inl hlt =>
              have hnw := sys_no_write_of_not_overwritten_none ri (ρ.drop (i.val + 1)) hovi hfri
                (j.val - (i.val + 1)) (by simp; omega) vj
              simp only [List.getElem_drop] at hnw
              have hidxEq : i.val + 1 + (j.val - (i.val + 1)) = j.val := by omega
              exact hnw (by simpa [hidxEq] using hactj')
            | inr hlt =>
              have hnw := sys_no_write_of_not_overwritten_none ri (ρ.drop (j.val + 1)) hovj hfrj
                (i.val - (j.val + 1)) (by simp; omega) vi
              simp only [List.getElem_drop] at hnw
              have hidxEq : j.val + 1 + (i.val - (j.val + 1)) = i.val := by omega
              exact hnw (by simpa [hidxEq] using hacti'))
      (by
        intro i _ hi
        simp only [isWLast, Bool.and_eq_true, Bool.not_eq_true'] at hi
        cases hacti : (ρ[i]).1.act with
        | read _ _ => have h := hi.2; simp only [hacti] at h; cases h
        | silent => have h := hi.2; simp only [hacti] at h; cases h
        | write ri vi =>
          have hacti' : (ρ[i.val]'i.isLt).1.act = .write ri vi := hacti
          exact List.mem_map.2 ⟨ri, hSreg i hi.1.1.1 ri vi hacti, by simp [mapReg, hacti']⟩)
    simpa [List.length_map] using h
  have hsub : (allIdx.filter sel).length ≤
      (allIdx.filter (fun i => (isDes i || isPop i) || (isWRead i || isWLast i))).length := by
    apply length_filter_mono
    intro i _ hsel
    cases hb : (ρ[i]).2
    · cases hp : (sysStateAt σ₀ ρ i.val).st (ρ[i]).1.dst
      · simp only [isPop, hsel, hp, Bool.not_false, Bool.and_true, Bool.or_true, Bool.true_or]
      · rcases hstep i with hbt | hpf | ⟨r, v, hwa, _⟩
        · rw [hb] at hbt; cases hbt
        · rw [hp] at hpf; cases hpf
        · cases hfr : sysFirstReadIndex r (ρ.drop (i.val + 1)) with
          | none =>
            dsimp only [isWLast]
            simp only [hsel, hb, hp, hwa, hfr, Option.isSome_none, Bool.not_false, Bool.and_true,
              Bool.or_true]
          | some _ =>
            dsimp only [isWRead]
            simp only [hsel, hb, hp, hwa, hfr, Option.isSome_some, Bool.not_false, Bool.and_true,
              Bool.true_or, Bool.or_true]
    · simp only [isDes, hsel, hb, Bool.and_true, Bool.true_or]
  have h1 := length_filter_or_le (fun i => isDes i || isPop i) (fun i => isWRead i || isWLast i) allIdx
  have h2 := length_filter_or_le isDes isPop allIdx
  have h3 := length_filter_or_le isWRead isWLast allIdx
  change (allIdx.filter sel).length ≤ _
  omega

/-- Counting non-`d0` registers changed along any execution is bounded by the step count. -/
theorem sys_nonInitRegs_le_steps {Loc Reg Data : Type} [DecidableEq Loc] [DecidableEq Reg]
    [DecidableEq Data] (d0 : Data) (regs : List Reg) (hn : regs.Nodup)
    (σ₀ : AbstractCfg Loc Reg Data) (hinit : ∀ r ∈ regs, σ₀.data r = d0)
    (ρ : List (RegMove Loc Reg Data × Bool)) :
    (regs.filter (fun r => decide ((sysRunFrom σ₀ ρ).data r ≠ d0))).length ≤ ρ.length := by
  suffices ∀ (σ : AbstractCfg Loc Reg Data) (ρ : List (RegMove Loc Reg Data × Bool)),
      (regs.filter (fun r => decide ((sysRunFrom σ ρ).data r ≠ d0))).length ≤
      (regs.filter (fun r => decide (σ.data r ≠ d0))).length + ρ.length by
    have h0 : (regs.filter (fun r => decide (σ₀.data r ≠ d0))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r hr; simp [hinit r hr]
    have := this σ₀ ρ; omega
  intro σ ρ
  induction ρ generalizing σ with
  | nil => simp only [sysRunFrom, List.length_nil, Nat.add_zero]; exact Nat.le_refl _
  | cons e rest ih =>
    rcases e with ⟨m, b⟩
    have hstep : (regs.filter (fun r => decide ((sysApplyStep σ m b).data r ≠ d0))).length ≤
        (regs.filter (fun r => decide (σ.data r ≠ d0))).length + 1 := by
      cases hact : m.act with
      | read _ _ => simp only [sysApplyStep, hact]; omega
      | silent => simp only [sysApplyStep, hact]; omega
      | write rw vw =>
        simp only [sysApplyStep, hact]
        have hle : ∀ l : List Reg, l.Nodup →
            (l.filter (fun r => decide (fnUpdate σ.data rw vw r ≠ d0))).length ≤
            (l.filter (fun r => decide (σ.data r ≠ d0))).length + 1 := by
          intro l hnl
          induction l with
          | nil => simp
          | cons x xs ihx =>
            rw [List.nodup_cons] at hnl
            simp only [List.filter_cons]
            by_cases hxr : x = rw
            · subst hxr
              have hrestEq : xs.filter (fun r => decide (fnUpdate σ.data x vw r ≠ d0)) =
                  xs.filter (fun r => decide (σ.data r ≠ d0)) := by
                apply List.filter_congr
                intro y hy
                have hyne : y ≠ x := fun h => hnl.1 (h ▸ hy)
                simp [fnUpdate, hyne]
              rw [hrestEq]
              cases decide (fnUpdate σ.data x vw x ≠ d0) <;>
                cases decide (σ.data x ≠ d0) <;> simp <;> omega
            · have hsame : decide (fnUpdate σ.data rw vw x ≠ d0) = decide (σ.data x ≠ d0) := by
                simp [fnUpdate, hxr]
              rw [hsame]
              have hdx := ihx hnl.2
              cases hcd : decide (σ.data x ≠ d0) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        exact hle regs hn
    have hrec := ih (sysApplyStep σ m b)
    change (regs.filter (fun r => decide ((sysRunFrom (sysApplyStep σ m b) rest).data r ≠ d0))).length ≤
      (regs.filter (fun r => decide (σ.data r ≠ d0))).length + (rest.length + 1)
    omega

end UnifiedEngine

/-! ## Section 3: Roundless Register Protocols (Def. 1, Prop. 7, Repaired `4|Q| + dim`) -/

section RoundlessProtocols

/-- Action of a roundless register protocol (`Definition 1`). -/
inductive RLAction (dim numData : Nat) where
  -- Read `val` from register `reg`.
  | read (reg : Fin dim) (val : Fin numData)
  -- Write `val` to register `reg`.
  | write (reg : Fin dim) (val : Fin numData)
  deriving DecidableEq, Repr

/-- Transition `(src, act, dst)` of a roundless register protocol. -/
structure RLTransition (numStates dim numData : Nat) where
  -- Source state `q ∈ Q`.
  src : Fin numStates
  -- Shared-memory read or write action.
  act : RLAction dim numData
  -- Destination state `q' ∈ Q`.
  dst : Fin numStates
  deriving DecidableEq, Repr

/-- Roundless register protocol `P = ⟨Q, Q_0, dim, D, d_0, Δ⟩` (`Definition 1`). -/
structure RLProtocol where
  -- Number of states `|Q|`.
  numStates : Nat
  -- Number of shared registers `dim`.
  dim : Nat
  -- Size of the data alphabet `|D|`.
  numData : Nat
  -- Distinguished initial register symbol `d_0 ∈ D`.
  d0 : Fin numData
  -- Initial state membership predicate `Q_0 ⊆ Q`.
  initState : Fin numStates → Bool
  -- Finite list of transitions `Δ`.
  trans : List (RLTransition numStates dim numData)

/-- Protocol size `|P| := |Q| + |D| + |Δ| + dim` (`Section 2.1`). -/
def RLProtocol.size (P : RLProtocol) : Nat :=
  P.numStates + P.numData + P.trans.length + P.dim

/-- Well-formedness: no transition writes `d_0`. -/
def RLProtocol.WellFormed (P : RLProtocol) : Prop :=
  ∀ δ ∈ P.trans, ∀ r d, δ.act = .write r d → d ≠ P.d0

/-- Uninitialized protocol: no transition reads `d_0` (`Section 3.2`). -/
def RLProtocol.Uninitialized (P : RLProtocol) : Prop :=
  ∀ δ ∈ P.trans, ∀ r, δ.act ≠ .read r P.d0

/-- Convert a roundless transition to a generic register move. -/
def RLTransition.toMove {n d m : Nat} (δ : RLTransition n d m) :
    RegMove (Fin n) (Fin d) (Fin m) :=
  ⟨δ.src, match δ.act with | .read r v => .read r v | .write r v => .write r v, δ.dst⟩

/-- Roundless move admissibility predicate for `P`. -/
def rlAllowed (P : RLProtocol) (m : RegMove (Fin P.numStates) (Fin P.dim) (Fin P.numData)) : Prop :=
  ∃ δ ∈ P.trans, δ.toMove = m

/-- Roundless concrete configuration `γ = ⟨μ, d⟩`. -/
abbrev RLConcreteCfg (n d m : Nat) := ConcreteCfg (Fin n) (Fin d) (Fin m)

/-- Roundless abstract configuration `σ = ⟨st, d⟩`. -/
abbrev RLAbstractCfg (n d m : Nat) := AbstractCfg (Fin n) (Fin d) (Fin m)

/-- Every roundless concrete configuration has finite support (`Fin n`). -/
theorem rlConcrete_finSupp {n d m : Nat} (γ : RLConcreteCfg n d m) : γ.FinSupp :=
  ⟨List.finRange n, fun q _ => List.mem_finRange q⟩

/-- Every roundless abstract configuration has finite support (`Fin n`). -/
theorem rlAbstract_finSupp {n d m : Nat} (σ : RLAbstractCfg n d m) : σ.FinSupp :=
  ⟨List.finRange n, fun q _ => List.mem_finRange q⟩

/-- Initial roundless concrete configuration (`Init_c`): `0 < ∑ μ < ∞`, `supp ⊆ Q_0`, `data = d_0`. -/
def RLConcreteInit (P : RLProtocol)
    (γ : RLConcreteCfg P.numStates P.dim P.numData) : Prop :=
  0 < finSum γ.st ∧ (∀ q, 0 < γ.st q → P.initState q = true) ∧ (∀ r, γ.data r = P.d0)

/-- Initial roundless abstract configuration (`Init_a`), enforcing `st(σ) ≠ ∅`. -/
def RLAbstractInit (P : RLProtocol)
    (σ : RLAbstractCfg P.numStates P.dim P.numData) : Prop :=
  σ.NonEmpty ∧ (∀ q, σ.st q = true → P.initState q = true) ∧ (∀ r, σ.data r = P.d0)

/-- Roundless concrete execution. -/
abbrev RLConcreteExec (P : RLProtocol) := ConcreteExec (rlAllowed P)

/-- Roundless abstract execution. -/
abbrev RLAbstractExec (P : RLProtocol) := AbstractExec (rlAllowed P)

/-- **Lemma 6 (Copycat, roundless).** -/
theorem rl_copycat {P : RLProtocol} {γ₁ γ₂ π}
    (hrun : RLConcreteExec P γ₁ π γ₂) {q₂ : Fin P.numStates} (hq₂ : 0 < γ₂.st q₂) :
    ∃ q₁ : Fin P.numStates, 0 < γ₁.st q₁ ∧
      ∃ π', RLConcreteExec P ⟨msAdd γ₁.st q₁, γ₁.data⟩ π' ⟨msAdd γ₂.st q₂, γ₂.data⟩ :=
  sys_copycat hrun hq₂

/-- **Proposition 7 (Soundness and completeness of the roundless abstraction).** -/
theorem rl_proposition_7 (P : RLProtocol) (S : Fin P.numStates → Bool)
    (d : Fin P.dim → Fin P.numData) :
    (∃ γ₀ π γ, RLConcreteInit P γ₀ ∧ RLConcreteExec P γ₀ π γ ∧
        (∀ q, decide (0 < γ.st q) = S q) ∧ γ.data = d) ↔
    (∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ σ.st = S ∧ σ.data = d) := by
  constructor
  · rintro ⟨γ₀, π, γ, hinit, hrun, hS, hd⟩
    obtain ⟨ρ, hρ⟩ := sys_lemma_A1 hrun
    obtain ⟨q0, hq0⟩ := (finSum_pos_iff γ₀.st).1 hinit.1
    have hinitA : RLAbstractInit P (abstCfg γ₀) :=
      ⟨⟨q0, by simp [abstCfg, hq0]⟩, fun q hq => hinit.2.1 q (by simpa [abstCfg] using hq),
        hinit.2.2⟩
    exact ⟨abstCfg γ₀, ρ, abstCfg γ, hinitA, hρ, funext hS, hd⟩
  · rintro ⟨σ₀, ρ, σ, hinit, hrun, hS, hd⟩
    obtain ⟨γ₀, γ, π, hne, _, ha0, ha, hπ⟩ := sys_lemma_A2 hinit.1 (rlAbstract_finSupp σ₀) hrun
    have hinitC : RLConcreteInit P γ₀ :=
      ⟨(finSum_pos_iff γ₀.st).2 hne,
        fun q hq => hinit.2.1 q (ha0 ▸ (by simp [abstCfg, hq])),
        fun r => (congrArg (fun c => c.data r) ha0).trans (hinit.2.2 r)⟩
    refine ⟨γ₀, π, γ, hinitC, hπ, fun q => ?_, (congrArg AbstractCfg.data ha).trans hd⟩
    simpa [abstCfg, hS] using congrArg (fun c => c.st q) ha

/-- Atomic presence proposition for a roundless protocol (`Section 2.2`). -/
inductive RLAtom (numStates dim numData : Nat) where
  -- State `q` is populated.
  | populated (q : Fin numStates)
  -- Register `r` contains symbol `v`.
  | contains (r : Fin dim) (v : Fin numData)
  deriving DecidableEq, Repr

/-- Boolean presence constraint formula for a roundless protocol (`Section 2.2`). -/
inductive RLPresenceFormula (numStates dim numData : Nat) where
  -- Constant true.
  | tt
  -- Constant false.
  | ff
  -- Atomic proposition.
  | atom (a : RLAtom numStates dim numData)
  -- Negation.
  | neg (φ : RLPresenceFormula numStates dim numData)
  -- Conjunction.
  | conj (φ₁ φ₂ : RLPresenceFormula numStates dim numData)
  -- Disjunction.
  | disj (φ₁ φ₂ : RLPresenceFormula numStates dim numData)
  deriving DecidableEq, Repr

/-- Evaluate a roundless atomic proposition on an abstract configuration. -/
def evalRLAtom {n d m : Nat} (σ : RLAbstractCfg n d m) : RLAtom n d m → Bool
  | .populated q => σ.st q
  | .contains r v => decide (σ.data r = v)

/-- Evaluate a roundless presence constraint on an abstract configuration. -/
def evalRLFormula {n d m : Nat} (σ : RLAbstractCfg n d m) : RLPresenceFormula n d m → Bool
  | .tt => true
  | .ff => false
  | .atom a => evalRLAtom σ a
  | .neg φ => !(evalRLFormula σ φ)
  | .conj φ₁ φ₂ => evalRLFormula σ φ₁ && evalRLFormula σ φ₂
  | .disj φ₁ φ₂ => evalRLFormula σ φ₁ || evalRLFormula σ φ₂

/-- Evaluate a roundless presence constraint on a concrete configuration via `abstCfg`. -/
def evalRLFormulaConcrete {n d m : Nat} (γ : RLConcreteCfg n d m)
    (φ : RLPresenceFormula n d m) : Bool :=
  evalRLFormula (abstCfg γ) φ

/-- Concrete PRP reachability is equivalent to abstract PRP reachability (`Proposition 7`). -/
theorem rlFormula_concrete_iff_abstract (P : RLProtocol)
    (φ : RLPresenceFormula P.numStates P.dim P.numData) :
    (∃ γ₀ π γ, RLConcreteInit P γ₀ ∧ RLConcreteExec P γ₀ π γ ∧ evalRLFormulaConcrete γ φ = true) ↔
    (∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ evalRLFormula σ φ = true) := by
  constructor
  · rintro ⟨γ₀, π, γ, hinit, hrun, hsat⟩
    obtain ⟨σ₀, ρ, σ, hinitA, hrunA, hst, hdata⟩ :=
      (rl_proposition_7 P (abstCfg γ).st (abstCfg γ).data).1
        ⟨γ₀, π, γ, hinit, hrun, fun _ => rfl, rfl⟩
    exact ⟨σ₀, ρ, σ, hinitA, hrunA, (AbstractCfg.ext (congrFun hst) (congrFun hdata)) ▸ hsat⟩
  · rintro ⟨σ₀, ρ, σ, hinitA, hrunA, hsat⟩
    obtain ⟨γ₀, π, γ, hinitC, hrunC, hst, hdata⟩ :=
      (rl_proposition_7 P σ.st σ.data).2 ⟨σ₀, ρ, σ, hinitA, hrunA, rfl, rfl⟩
    have heq : abstCfg γ = σ := AbstractCfg.ext hst (congrFun hdata)
    exact ⟨γ₀, π, γ, hinitC, hrunC, by simpa [evalRLFormulaConcrete, heq] using hsat⟩

/-- **Repaired Roundless Normal-Form Length Bound (`Proposition 8` upper bound).**
Every normal-form roundless abstract execution has length at most `4 * |Q| + dim`. -/
theorem rl_normalForm_length_le {P : RLProtocol}
    {σ₀ : RLAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rlAllowed P) σ₀ ρ) (hnf : SysNormalForm σ₀ ρ) :
    ρ.length ≤ 4 * P.numStates + P.dim := by
  let isRead : Fin ρ.length → Bool := fun i =>
    match (ρ[i]).1.act with | .read _ _ => true | _ => false
  let Rread := (List.finRange ρ.length).filter isRead
  have hReadLe : Rread.length ≤ 2 * P.numStates := by
    have h1 := sys_normalForm_step_counts hv hnf isRead
      (List.finRange P.numStates) (fun _ _ _ => List.mem_finRange _)
      (List.finRange P.numStates) (fun _ _ _ => List.mem_finRange _)
      [] (fun i hi r v hwa => by dsimp only [isRead] at hi; rw [hwa] at hi; cases hi)
      [] (fun i hi r v _ hwa _ => by dsimp only [isRead] at hi; rw [hwa] at hi; cases hi)
    simp only [List.length_finRange, List.length_nil] at h1
    change ((List.finRange ρ.length).filter isRead).length ≤ 2 * P.numStates
    omega
  have hAll := sys_normalForm_step_counts hv hnf (fun _ => true)
    (List.finRange P.numStates) (fun _ _ _ => List.mem_finRange _)
    (List.finRange P.numStates) (fun _ _ _ => List.mem_finRange _)
    (List.finRange P.dim) (fun _ _ r _ _ => List.mem_finRange r)
    Rread
    (fun i _ r _ off _ hfr => by
      obtain ⟨hli, v', hri, _⟩ := sysFirstReadIndex_spec r _ hfr
      have hlt : i.val + 1 + off < ρ.length := by simp at hli; omega
      refine ⟨hlt, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩⟩
      have hri' : (ρ[i.val + 1 + off]'hlt).1.act = .read r v' := by
        simpa [List.getElem_drop] using hri
      simp [isRead, hri'])
  have hlenEq : ((List.finRange ρ.length).filter (fun _ => true)).length = ρ.length := by
    rw [length_filter_all (fun _ _ => rfl), List.length_finRange]
  simp only [hlenEq, List.length_finRange] at hAll
  omega

/-- **Repaired Proposition 8 Normal-Form Theorem.** Every roundless abstract execution has an
equivalent normal-form execution of length at most `4 * |Q| + dim`. -/
theorem rl_normalForm_exists {P : RLProtocol}
    {σ₀ σf : RLAbstractCfg P.numStates P.dim P.numData} {ρ}
    (h : RLAbstractExec P σ₀ ρ σf) :
    ∃ ρ', RLAbstractExec P σ₀ ρ' σf ∧ ρ'.length ≤ 4 * P.numStates + P.dim := by
  obtain ⟨ρ', hv', hr', hnf'⟩ := sys_to_normalForm h.1
  exact ⟨ρ', ⟨hv', hr'.trans h.2⟩, rl_normalForm_length_le hv' hnf'⟩

/-- `|Q| = 1, dim = d` protocol writing symbol `1` to all `d` registers via self-loops. -/
def rlDimWitnessProtocol (d : Nat) : RLProtocol where
  numStates := 1
  dim := d
  numData := 2
  d0 := ⟨0, by omega⟩
  initState := fun _ => true
  trans := (List.finRange d).map (fun r =>
    ⟨⟨0, by omega⟩, .write r ⟨1, by omega⟩, ⟨0, by omega⟩⟩)

/-- **Sharpness of `+ dim` in Roundless Normal Form.**
For `|Q| = 1, dim = 10`, reaching all-`1` registers requires at least `10 > 4 * |Q|` steps. -/
theorem rl_normalForm_dim_necessary :
    let P := rlDimWitnessProtocol 10
    let σf : RLAbstractCfg P.numStates P.dim P.numData :=
      ⟨fun _ => true, fun _ => ⟨1, by simp [P, rlDimWitnessProtocol]⟩⟩
    (∃ σ₀ ρ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σf) ∧
    (∀ σ₀ ρ, RLAbstractInit P σ₀ → RLAbstractExec P σ₀ ρ σf → 4 * P.numStates < ρ.length) := by
  intro P σf
  constructor
  · let σ₀ : RLAbstractCfg P.numStates P.dim P.numData := ⟨fun _ => true, fun _ => P.d0⟩
    let mkStep := fun r : Fin P.dim =>
      ((⟨⟨0, by simp [P, rlDimWitnessProtocol]⟩, RLAction.write r ⟨1, by simp [P, rlDimWitnessProtocol]⟩,
        ⟨0, by simp [P, rlDimWitnessProtocol]⟩⟩ :
        RLTransition P.numStates P.dim P.numData).toMove, false)
    have hstep : ∀ (l : List (Fin P.dim)) (σ : RLAbstractCfg P.numStates P.dim P.numData),
        (∀ q, σ.st q = true) →
        sysExecValid (rlAllowed P) σ (l.map mkStep) ∧
        (∀ q, (sysRunFrom σ (l.map mkStep)).st q = true) ∧
        (∀ r, (sysRunFrom σ (l.map mkStep)).data r =
          if r ∈ l then ⟨1, by simp [P, rlDimWitnessProtocol]⟩ else σ.data r) := by
      intro l
      induction l with
      | nil => intro σ hst; exact ⟨trivial, hst, fun _ => by simp [sysRunFrom]⟩
      | cons r rs ih =>
        intro σ hst
        let δ : RLTransition P.numStates P.dim P.numData :=
          ⟨⟨0, by simp [P, rlDimWitnessProtocol]⟩, .write r ⟨1, by simp [P, rlDimWitnessProtocol]⟩,
            ⟨0, by simp [P, rlDimWitnessProtocol]⟩⟩
        have hall : rlAllowed P δ.toMove :=
          ⟨δ, List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩, rfl⟩
        have hen : sysStepEnabled (rlAllowed P) σ δ.toMove := ⟨hall, hst _, trivial⟩
        have hst' : ∀ q, (sysApplyStep σ δ.toMove false).st q = true := fun q => by
          simp [sysApplyStep, hst q]
        obtain ⟨hvr, hstr, hdatar⟩ := ih (sysApplyStep σ δ.toMove false) hst'
        refine ⟨⟨hen, hvr⟩, hstr, fun r' => ?_⟩
        simp only [List.map_cons, sysRunFrom, mkStep]
        rw [hdatar r']
        by_cases hmem' : r' ∈ rs
        · simp [hmem']
        · by_cases heq : r' = r
          · subst heq; simp [hmem', sysApplyStep, δ, RLTransition.toMove]
          · simp [hmem', heq, sysApplyStep, δ, RLTransition.toMove, fnUpdate]
    obtain ⟨hv, hst, hdata⟩ := hstep (List.finRange P.dim) σ₀ (fun _ => rfl)
    refine ⟨σ₀, (List.finRange P.dim).map mkStep,
      ⟨⟨⟨0, by simp [P, rlDimWitnessProtocol]⟩, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩,
      hv, AbstractCfg.ext hst (fun r => by rw [hdata r]; simp [σf, List.mem_finRange r])⟩
  · intro σ₀ ρ hinit hrun
    have hle := sys_nonInitRegs_le_steps P.d0 (List.finRange P.dim) (List.nodup_finRange P.dim)
      σ₀ (fun r _ => hinit.2.2 r) ρ
    have hrunEq : sysRunFrom σ₀ ρ = σf := hrun.2
    rw [hrunEq] at hle
    have hall : ((List.finRange P.dim).filter (fun r => decide (σf.data r ≠ P.d0))).length = P.dim := by
      rw [length_filter_all (fun r _ => by simp [σf, P, rlDimWitnessProtocol]), List.length_finRange]
    change 4 * 1 < ρ.length
    have hdim : P.dim = 10 := rfl
    omega

end RoundlessProtocols

/-! ## Section 4: Round-Based Register Protocols (Def. 14, Prop. 16, Lemmas B.10–B.11) -/

section RoundBasedProtocols

/-- Action of a round-based register protocol with visibility range `v` (`Definition 14`). -/
inductive RBAction (dim numData v : Nat) where
  -- Read `val` from register `reg` of round `k - offset` (`0 ≤ offset ≤ v`).
  | read (offset : Fin (v + 1)) (reg : Fin dim) (val : Fin numData)
  -- Write `val` to register `reg` of the current round `k`.
  | write (reg : Fin dim) (val : Fin numData)
  -- Increment the process's round from `k` to `k + 1`.
  | inc
  deriving DecidableEq, Repr

/-- Transition `(src, act, dst)` of a round-based register protocol. -/
structure RBTransition (numStates dim numData v : Nat) where
  -- Source state `q ∈ Q`.
  src : Fin numStates
  -- Read, write, or round-increment action.
  act : RBAction dim numData v
  -- Destination state `q' ∈ Q`.
  dst : Fin numStates
  deriving DecidableEq, Repr

/-- Round-based register protocol `P = ⟨Q, Q_0, dim, D, d_0, v, Δ⟩` (`Definition 14`). -/
structure RBProtocol where
  -- Number of control states `|Q|`.
  numStates : Nat
  -- Number of shared registers per round `dim`.
  dim : Nat
  -- Size of the data alphabet `|D|`.
  numData : Nat
  -- Visibility range `v ∈ ℕ`.
  v : Nat
  -- Distinguished initial register symbol `d_0 ∈ D`.
  d0 : Fin numData
  -- Initial state membership predicate `Q_0 ⊆ Q`.
  initState : Fin numStates → Bool
  -- Finite list of transitions `Δ`.
  trans : List (RBTransition numStates dim numData v)

/-- Protocol size `|P| := |Q| + |D| + |Δ| + v + dim` (`Section 4.1`). -/
def RBProtocol.size (P : RBProtocol) : Nat :=
  P.numStates + P.numData + P.trans.length + P.v + P.dim

/-- Well-formedness: no transition writes `d_0`. -/
def RBProtocol.WellFormed (P : RBProtocol) : Prop :=
  ∀ δ ∈ P.trans, ∀ r d, δ.act = .write r d → d ≠ P.d0

/-- Uninitialized round-based protocol: no transition reads `d_0`. -/
def RBProtocol.Uninitialized (P : RBProtocol) : Prop :=
  ∀ δ ∈ P.trans, ∀ off r, δ.act ≠ .read off r P.d0

/-- Location `(q, k) ∈ Q × ℕ` of a process in a round-based protocol. -/
abbrev RBLoc (numStates : Nat) := Fin numStates × Nat

/-- Register identifier `(k, α) ∈ ℕ × [dim]` of register `rg_k[α]`. -/
abbrev RBReg (dim : Nat) := Nat × Fin dim

/-- Round-based concrete configuration `⟨loc, data⟩`. -/
abbrev RBConcreteCfg (n d m : Nat) := ConcreteCfg (RBLoc n) (RBReg d) (Fin m)

/-- Round-based abstract configuration `⟨loc, data⟩`. -/
abbrev RBAbstractCfg (n d m : Nat) := AbstractCfg (RBLoc n) (RBReg d) (Fin m)

/-- Convert a transition `δ` executed at round `k` to a generic register move. -/
def rbMoveOf {n d m v : Nat} (δ : RBTransition n d m v) (k : Nat) :
    RegMove (RBLoc n) (RBReg d) (Fin m) :=
  match δ.act with
  | .read off r val => ⟨(δ.src, k), .read (k - off.val, r) val, (δ.dst, k)⟩
  | .write r val => ⟨(δ.src, k), .write (k, r) val, (δ.dst, k)⟩
  | .inc => ⟨(δ.src, k), .silent, (δ.dst, k + 1)⟩

/-- Round-based move admissibility predicate: `(δ, k)` with `δ ∈ P.trans` and `off ≤ k` for reads. -/
def rbAllowed (P : RBProtocol)
    (mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)) : Prop :=
  ∃ δ ∈ P.trans, ∃ k : Nat, rbMoveOf δ k = mv ∧
    ∀ off r val, δ.act = .read off r val → off.val ≤ k

/-- Initial round-based concrete configuration (`Init_c`): non-empty, finite support in `Q_0 × {0}`,
all registers `d_0`. -/
def RBConcreteInit (P : RBProtocol)
    (γ : RBConcreteCfg P.numStates P.dim P.numData) : Prop :=
  γ.NonEmpty ∧
  (∀ q k, 0 < γ.st (q, k) → k = 0 ∧ P.initState q = true) ∧
  (∀ k r, γ.data (k, r) = P.d0)

/-- Initial round-based concrete configurations automatically have finite support (`Q × {0}`). -/
theorem rbConcrete_isInit_finSupp {P : RBProtocol}
    {γ : RBConcreteCfg P.numStates P.dim P.numData} (h : RBConcreteInit P γ) : γ.FinSupp := by
  refine ⟨(List.finRange P.numStates).map (fun q => (q, 0)), fun loc hloc => ?_⟩
  rcases loc with ⟨q, k⟩
  have hk0 : k = 0 := (h.2.1 q k hloc).1
  subst hk0
  exact List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩

/-- Initial round-based abstract configuration (`Init_a`), explicitly enforcing `I ≠ ∅`. -/
def RBAbstractInit (P : RBProtocol)
    (σ : RBAbstractCfg P.numStates P.dim P.numData) : Prop :=
  σ.NonEmpty ∧
  (∀ q k, σ.st (q, k) = true → k = 0 ∧ P.initState q = true) ∧
  (∀ k r, σ.data (k, r) = P.d0)

/-- Initial round-based abstract configurations automatically have finite support (`Q × {0}`). -/
theorem rbAbstract_isInit_finSupp {P : RBProtocol}
    {σ : RBAbstractCfg P.numStates P.dim P.numData} (h : RBAbstractInit P σ) : σ.FinSupp := by
  refine ⟨(List.finRange P.numStates).map (fun q => (q, 0)), fun loc hloc => ?_⟩
  rcases loc with ⟨q, k⟩
  have hk0 : k = 0 := (h.2.1 q k hloc).1
  subst hk0
  exact List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩

/-- Round-based concrete execution. -/
abbrev RBConcreteExec (P : RBProtocol) := ConcreteExec (rbAllowed P)

/-- Round-based abstract execution. -/
abbrev RBAbstractExec (P : RBProtocol) := AbstractExec (rbAllowed P)

/-- **Copycat Lemma (round-based).** -/
theorem rb_copycat {P : RBProtocol} {γ₁ γ₂ π}
    (hrun : RBConcreteExec P γ₁ π γ₂) {loc₂ : RBLoc P.numStates} (hloc₂ : 0 < γ₂.st loc₂) :
    ∃ loc₁ : RBLoc P.numStates, 0 < γ₁.st loc₁ ∧
      ∃ π', RBConcreteExec P ⟨msAdd γ₁.st loc₁, γ₁.data⟩ π' ⟨msAdd γ₂.st loc₂, γ₂.data⟩ :=
  sys_copycat hrun hloc₂

/-- **Proposition 16 (Soundness and completeness of the round-based abstraction).** -/
theorem rb_proposition_16 (P : RBProtocol) (L : RBLoc P.numStates → Bool)
    (d : RBReg P.dim → Fin P.numData) :
    (∃ γ₀ π γ, RBConcreteInit P γ₀ ∧ RBConcreteExec P γ₀ π γ ∧
        (∀ loc, decide (0 < γ.st loc) = L loc) ∧ γ.data = d) ↔
    (∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧ σ.st = L ∧ σ.data = d) := by
  constructor
  · rintro ⟨γ₀, π, γ, hinit, hrun, hL, hd⟩
    obtain ⟨ρ, hρ⟩ := sys_lemma_A1 hrun
    obtain ⟨loc0, hloc0⟩ := hinit.1
    have hinitA : RBAbstractInit P (abstCfg γ₀) :=
      ⟨⟨loc0, by simp [abstCfg, hloc0]⟩,
        fun q k hqk => hinit.2.1 q k (by simpa [abstCfg] using hqk),
        hinit.2.2⟩
    exact ⟨abstCfg γ₀, ρ, abstCfg γ, hinitA, hρ, funext hL, hd⟩
  · rintro ⟨σ₀, ρ, σ, hinit, hrun, hL, hd⟩
    obtain ⟨γ₀, γ, π, hne, _, ha0, ha, hπ⟩ :=
      sys_lemma_A2 hinit.1 (rbAbstract_isInit_finSupp hinit) hrun
    have hinitC : RBConcreteInit P γ₀ :=
      ⟨hne,
        fun q k hqk => hinit.2.1 q k (ha0 ▸ (by simp [abstCfg, hqk])),
        fun k r => (congrArg (fun c => c.data (k, r)) ha0).trans (hinit.2.2 k r)⟩
    refine ⟨γ₀, π, γ, hinitC, hπ, fun loc => ?_, (congrArg AbstractCfg.data ha).trans hd⟩
    simpa [abstCfg, hL] using congrArg (fun c => c.st loc) ha

/-- Count of steps in a round-based execution whose source location is at round `k`. -/
def rbRoundStepCount {n d m : Nat}
    (ρ : List (RegMove (RBLoc n) (RBReg d) (Fin m) × Bool)) (k : Nat) : Nat :=
  ((List.finRange ρ.length).filter (fun i => decide ((ρ[i]).1.src.2 = k))).length

private theorem rbAllowed_src_dst_act {P : RBProtocol}
    {mv : RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData)} (h : rbAllowed P mv) :
    (∀ r v, mv.act = .read r v → mv.dst.2 = mv.src.2 ∧ r.1 ≤ mv.src.2 ∧ mv.src.2 ≤ r.1 + P.v) ∧
    (∀ r v, mv.act = .write r v → mv.dst.2 = mv.src.2 ∧ r.1 = mv.src.2) ∧
    (mv.act = .silent → mv.dst.2 = mv.src.2 + 1) := by
  obtain ⟨δ, _, k, hmv, hoff⟩ := h
  cases hact : δ.act with
  | read off r val =>
    have hle : off.val ≤ k := hoff off r val hact
    have hmv' : mv = ⟨(δ.src, k), .read (k - off.val, r) val, (δ.dst, k)⟩ := by
      simpa [rbMoveOf, hact] using hmv.symm
    subst hmv'
    refine ⟨fun r' v' hr => ?_, (fun _ _ hw => by cases hw), (fun hs => by cases hs)⟩
    cases hr
    have hlt := off.isLt
    dsimp only
    exact ⟨rfl, by omega, by omega⟩
  | write r val =>
    have hmv' : mv = ⟨(δ.src, k), .write (k, r) val, (δ.dst, k)⟩ := by
      simpa [rbMoveOf, hact] using hmv.symm
    subst hmv'
    refine ⟨(fun _ _ hr => by cases hr), fun r' v' hw => ?_, (fun hs => by cases hs)⟩
    cases hw; exact ⟨rfl, rfl⟩
  | inc =>
    have hmv' : mv = ⟨(δ.src, k), .silent, (δ.dst, k + 1)⟩ := by
      simpa [rbMoveOf, hact] using hmv.symm
    subst hmv'
    exact ⟨(fun _ _ hr => by cases hr), (fun _ _ hw => by cases hw), (fun _ => rfl)⟩

private theorem rbExecValid_allowed {P : RBProtocol}
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) (i : Fin ρ.length) :
    rbAllowed P (ρ[i]).1 := by
  have hsplit : ρ = ρ.take i.val ++ ρ[i] :: ρ.drop (i.val + 1) := list_split_at ρ i
  rw [hsplit] at hv
  exact (sysExecValid_append.1 hv).2.1.1

/-- **Repaired Lemma B.11 (Per-Round Normal-Form Step Bound).**
In any valid normal-form round-based execution, the number of steps at any round `k` is at most
`|Q| * (2 * v + 5) + dim`. -/
theorem rb_normalForm_round_count_le {P : RBProtocol}
    {σ₀ : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (hv : sysExecValid (rbAllowed P) σ₀ ρ) (hnf : SysNormalForm σ₀ ρ) (k : Nat) :
    rbRoundStepCount ρ k ≤ P.numStates * (2 * P.v + 5) + P.dim := by
  let isReadWindow : Fin ρ.length → Bool := fun i =>
    match (ρ[i]).1.act with
    | .read _ _ => decide (k ≤ (ρ[i]).1.src.2 ∧ (ρ[i]).1.src.2 ≤ k + P.v)
    | _ => false
  let Rread := (List.finRange ρ.length).filter isReadWindow
  let windowLocs : List (RBLoc P.numStates) :=
    (finProdList P.numStates (P.v + 1)).map (fun p => (p.1, k + p.2.val))
  have hWinLen : windowLocs.length = P.numStates * (P.v + 1) := by
    simp [windowLocs, length_finProdList]
  have hReadWinLe : Rread.length ≤ 2 * (P.numStates * (P.v + 1)) := by
    have h1 := sys_normalForm_step_counts hv hnf isReadWindow
      windowLocs
      (fun i hi _ => by
        cases hact : (ρ[i]).1.act with
        | read r v =>
          dsimp only [isReadWindow] at hi
          rw [hact, decide_eq_true_eq] at hi
          rcases hi with ⟨hlo, hhi⟩
          refine List.mem_map.2 ⟨((ρ[i]).1.src.1, ⟨(ρ[i]).1.src.2 - k, by omega⟩),
            mem_finProdList _, Prod.ext rfl (by change k + ((ρ[i]).1.src.2 - k) = (ρ[i]).1.src.2; omega)⟩
        | write _ _ => dsimp only [isReadWindow] at hi; rw [hact] at hi; cases hi
        | silent => dsimp only [isReadWindow] at hi; rw [hact] at hi; cases hi)
      windowLocs
      (fun i hi _ => by
        cases hact : (ρ[i]).1.act with
        | read r v =>
          dsimp only [isReadWindow] at hi
          rw [hact, decide_eq_true_eq] at hi
          rcases hi with ⟨hlo, hhi⟩
          have hdstEq := ((rbAllowed_src_dst_act (rbExecValid_allowed hv i)).1 r v hact).1
          refine List.mem_map.2 ⟨((ρ[i]).1.dst.1, ⟨(ρ[i]).1.dst.2 - k, by omega⟩),
            mem_finProdList _, Prod.ext rfl (by change k + ((ρ[i]).1.dst.2 - k) = (ρ[i]).1.dst.2; omega)⟩
        | write _ _ => dsimp only [isReadWindow] at hi; rw [hact] at hi; cases hi
        | silent => dsimp only [isReadWindow] at hi; rw [hact] at hi; cases hi)
      [] (fun i hi r v hwa => by dsimp only [isReadWindow] at hi; rw [hwa] at hi; cases hi)
      [] (fun i hi r v _ hwa _ => by dsimp only [isReadWindow] at hi; rw [hwa] at hi; cases hi)
    simp only [hWinLen, List.length_nil] at h1
    change ((List.finRange ρ.length).filter isReadWindow).length ≤ 2 * (P.numStates * (P.v + 1))
    omega
  let roundLocs : List (RBLoc P.numStates) := (List.finRange P.numStates).map (fun q => (q, k))
  let dstLocs : List (RBLoc P.numStates) :=
    (finBoolList P.numStates).map (fun p => (p.1, if p.2 then k + 1 else k))
  let roundRegs : List (RBReg P.dim) := (List.finRange P.dim).map (fun r => (k, r))
  have hMain := sys_normalForm_step_counts hv hnf (fun i => decide ((ρ[i]).1.src.2 = k))
    roundLocs
    (fun i hi _ => by
      simp only [decide_eq_true_eq] at hi
      exact List.mem_map.2 ⟨(ρ[i]).1.src.1, List.mem_finRange _, Prod.ext rfl hi.symm⟩)
    dstLocs
    (fun i hi _ => by
      simp only [decide_eq_true_eq] at hi
      have hall := rbAllowed_src_dst_act (rbExecValid_allowed hv i)
      cases hact : (ρ[i]).1.act with
      | read r v =>
        have hd := (hall.1 r v hact).1
        exact List.mem_map.2 ⟨((ρ[i]).1.dst.1, false), mem_finBoolList _,
          Prod.ext rfl (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩
      | write r v =>
        have hd := (hall.2.1 r v hact).1
        exact List.mem_map.2 ⟨((ρ[i]).1.dst.1, false), mem_finBoolList _,
          Prod.ext rfl (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩
      | silent =>
        have hd := hall.2.2 hact
        exact List.mem_map.2 ⟨((ρ[i]).1.dst.1, true), mem_finBoolList _,
          Prod.ext rfl (by simp only [↓reduceIte]; omega)⟩)
    roundRegs
    (fun i hi r v hwa => by
      simp only [decide_eq_true_eq] at hi
      have hr1 := ((rbAllowed_src_dst_act (rbExecValid_allowed hv i)).2.1 r v hwa).2
      exact List.mem_map.2 ⟨r.2, List.mem_finRange _, Prod.ext (hr1.trans hi).symm rfl⟩)
    Rread
    (fun i hi r v off hwa hfr => by
      simp only [decide_eq_true_eq] at hi
      have hr1 : r.1 = k := ((rbAllowed_src_dst_act (rbExecValid_allowed hv i)).2.1 r v hwa).2.trans hi
      obtain ⟨hli, v', hri, _⟩ := sysFirstReadIndex_spec r _ hfr
      have hlt : i.val + 1 + off < ρ.length := by simp at hli; omega
      let j : Fin ρ.length := ⟨i.val + 1 + off, hlt⟩
      have hri' : (ρ[j]).1.act = .read r v' := by simpa [j, List.getElem_drop] using hri
      have hjBnd := (rbAllowed_src_dst_act (rbExecValid_allowed hv j)).1 r v' hri'
      refine ⟨hlt, List.mem_filter.2 ⟨List.mem_finRange j, ?_⟩⟩
      dsimp only [isReadWindow]
      rw [hri', decide_eq_true_eq]
      change k ≤ (ρ[j]).1.src.2 ∧ (ρ[j]).1.src.2 ≤ k + P.v
      exact ⟨by have := hjBnd.2.1; omega, by have := hjBnd.2.2; omega⟩)
  have h1 : roundLocs.length = P.numStates := by simp [roundLocs]
  have h2 : dstLocs.length = 2 * P.numStates := by simp [dstLocs, length_finBoolList]
  have h3 : roundRegs.length = P.dim := by simp [roundRegs]
  rw [h1, h2, h3] at hMain
  have hmul : P.numStates * (2 * P.v + 5) =
      P.numStates + 2 * P.numStates + 2 * (P.numStates * (P.v + 1)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hcomm : P.numStates * (2 * P.v) = 2 * (P.numStates * P.v) := by
      rw [← Nat.mul_assoc, Nat.mul_comm P.numStates 2, Nat.mul_assoc]
    omega
  change ((List.finRange ρ.length).filter (fun i => decide ((ρ[i]).1.src.2 = k))).length ≤ _
  omega

/-- **Repaired Lemmas B.10–B.11 Normal-Form Theorem.**
Every round-based abstract execution has an equivalent normal-form execution with at most
`|Q| * (2 * v + 5) + dim` steps at every round `k`. -/
theorem rb_normalForm_exists {P : RBProtocol}
    {σ₀ σf : RBAbstractCfg P.numStates P.dim P.numData} {ρ}
    (h : RBAbstractExec P σ₀ ρ σf) :
    ∃ ρ', RBAbstractExec P σ₀ ρ' σf ∧
      ∀ k : Nat, rbRoundStepCount ρ' k ≤ P.numStates * (2 * P.v + 5) + P.dim := by
  obtain ⟨ρ', hv', hr', hnf'⟩ := sys_to_normalForm h.1
  exact ⟨ρ', ⟨hv', hr'.trans h.2⟩, fun k => rb_normalForm_round_count_le hv' hnf' k⟩

/-- `|Q| = 1, v = 0, dim = d` round-based protocol writing symbol `1` to all `d` round-`0` registers. -/
def rbDimWitnessProtocol (d : Nat) : RBProtocol where
  numStates := 1
  dim := d
  numData := 2
  v := 0
  d0 := ⟨0, by omega⟩
  initState := fun _ => true
  trans := (List.finRange d).map (fun r =>
    ⟨⟨0, by omega⟩, .write r ⟨1, by omega⟩, ⟨0, by omega⟩⟩)

/-- **Sharpness of `+ dim` in Round-Based Normal Form (`Lemma B.11`).**
For `|Q| = 1, v = 0, dim = 10`, reaching all-`1` registers at round `0` requires at least
`10 > 5 = |Q| * (2 * v + 5)` steps at round `0`. -/
theorem rb_normalForm_dim_necessary :
    let P := rbDimWitnessProtocol 10
    let σf : RBAbstractCfg P.numStates P.dim P.numData :=
      ⟨fun loc => decide (loc.2 = 0),
        fun reg => if reg.1 = 0 then ⟨1, by simp [P, rbDimWitnessProtocol]⟩ else P.d0⟩
    (∃ σ₀ ρ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σf) ∧
    (∀ σ₀ ρ, RBAbstractInit P σ₀ → RBAbstractExec P σ₀ ρ σf →
      P.numStates * (2 * P.v + 5) < rbRoundStepCount ρ 0) := by
  intro P σf
  constructor
  · let σ₀ : RBAbstractCfg P.numStates P.dim P.numData :=
      ⟨fun loc => decide (loc.2 = 0), fun _ => P.d0⟩
    let q0 : Fin P.numStates := ⟨0, by simp [P, rbDimWitnessProtocol]⟩
    let d1 : Fin P.numData := ⟨1, by simp [P, rbDimWitnessProtocol]⟩
    let mkStep := fun r : Fin P.dim =>
      (rbMoveOf (⟨q0, RBAction.write r d1, q0⟩ :
        RBTransition P.numStates P.dim P.numData P.v) 0, false)
    have hstep : ∀ (l : List (Fin P.dim)) (σ : RBAbstractCfg P.numStates P.dim P.numData),
        (∀ loc, σ.st loc = decide (loc.2 = 0)) →
        (∀ k r, k ≠ 0 → σ.data (k, r) = P.d0) →
        sysExecValid (rbAllowed P) σ (l.map mkStep) ∧
        (∀ loc, (sysRunFrom σ (l.map mkStep)).st loc = decide (loc.2 = 0)) ∧
        (∀ k r, (sysRunFrom σ (l.map mkStep)).data (k, r) =
          if k = 0 ∧ r ∈ l then d1 else σ.data (k, r)) := by
      intro l
      induction l with
      | nil =>
        intro σ hst _
        exact ⟨trivial, hst, fun _ _ => by simp [sysRunFrom]⟩
      | cons r rs ih =>
        intro σ hst hnz
        let δ : RBTransition P.numStates P.dim P.numData P.v := ⟨q0, .write r d1, q0⟩
        have hall : rbAllowed P (rbMoveOf δ 0) :=
          ⟨δ, List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩, 0, rfl, fun _ _ _ h => by cases h⟩
        have hen : sysStepEnabled (rbAllowed P) σ (rbMoveOf δ 0) :=
          ⟨hall, by simpa [rbMoveOf, δ] using hst (q0, 0), trivial⟩
        have hst' : ∀ loc, (sysApplyStep σ (rbMoveOf δ 0) false).st loc = decide (loc.2 = 0) := by
          intro loc
          simp only [sysApplyStep, rbMoveOf, δ, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hloc : loc = (q0, 0)
          · subst hloc; simp
          · simp [hloc, hst loc]
        have hnz' : ∀ k r', k ≠ 0 → (sysApplyStep σ (rbMoveOf δ 0) false).data (k, r') = P.d0 := by
          intro k r' hk
          simp only [sysApplyStep, rbMoveOf, δ, fnUpdate]
          have hne : (k, r') ≠ (0, r) := fun h => hk (congrArg Prod.fst h)
          simp [hne, hnz k r' hk]
        obtain ⟨hvr, hstr, hdatar⟩ := ih (sysApplyStep σ (rbMoveOf δ 0) false) hst' hnz'
        refine ⟨⟨hen, hvr⟩, hstr, fun k r' => ?_⟩
        simp only [List.map_cons, sysRunFrom, mkStep]
        rw [hdatar k r']
        by_cases hk0 : k = 0
        · subst hk0
          by_cases hmem' : r' ∈ rs
          · simp [hmem']
          · by_cases heq : r' = r
            · subst heq; simp [hmem', sysApplyStep, rbMoveOf, δ]
            · have hne : ((0 : Nat), r') ≠ (0, r) := fun h => heq (congrArg Prod.snd h)
              simp [hmem', heq, hne, sysApplyStep, rbMoveOf, δ, fnUpdate]
        · have hne : (k, r') ≠ (0, r) := fun h => hk0 (congrArg Prod.fst h)
          simp [hk0, hne, sysApplyStep, rbMoveOf, δ, fnUpdate]
    obtain ⟨hv, hst, hdata⟩ := hstep (List.finRange P.dim) σ₀ (fun _ => rfl) (fun _ _ _ => rfl)
    have hinit : RBAbstractInit P σ₀ :=
      ⟨⟨(q0, 0), rfl⟩,
        fun q k h => ⟨by simpa [σ₀] using h, rfl⟩,
        fun _ _ => rfl⟩
    refine ⟨σ₀, (List.finRange P.dim).map mkStep, hinit, hv,
      AbstractCfg.ext hst (fun reg => ?_)⟩
    rcases reg with ⟨k, r⟩
    rw [hdata k r]
    by_cases hk0 : k = 0
    · subst hk0; simp [σf, d1, List.mem_finRange r]
    · simp [σf, hk0, σ₀]
  · intro σ₀ ρ hinit hrun
    let regs0 : List (RBReg P.dim) := (List.finRange P.dim).map (fun r => (0, r))
    have hn0 : regs0.Nodup :=
      nodup_map_on (List.nodup_finRange P.dim) (fun _ _ _ _ h => congrArg Prod.snd h)
    have hle := sys_nonInitRegs_le_steps P.d0 regs0 hn0 σ₀
      (fun reg hreg => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 hreg
        exact hinit.2.2 0 r) ρ
    have hrunEq : sysRunFrom σ₀ ρ = σf := hrun.2
    rw [hrunEq] at hle
    have hall : (regs0.filter (fun reg => decide (σf.data reg ≠ P.d0))).length = P.dim := by
      rw [length_filter_all (fun reg hreg => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 hreg
        simp [σf, P, rbDimWitnessProtocol]), List.length_map, List.length_finRange]
    have hall0 : ∀ i : Fin ρ.length, (ρ[i]).1.src.2 = 0 := by
      intro i
      have hsrc := sysExecValid_src_true hrun.1 i
      suffices ∀ (σ : RBAbstractCfg P.numStates P.dim P.numData)
          (ρ' : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool)),
          (∀ loc, σ.st loc = true → loc.2 = 0) →
          sysExecValid (rbAllowed P) σ ρ' →
          ∀ loc, (sysRunFrom σ ρ').st loc = true → loc.2 = 0 by
        have hvTake : sysExecValid (rbAllowed P) σ₀ (ρ.take i.val) := by
          have h1 := hrun.1
          rw [← List.take_append_drop i.val ρ] at h1
          exact (sysExecValid_append.1 h1).1
        exact this σ₀ (ρ.take i.val) (fun loc hloc => (hinit.2.1 loc.1 loc.2 hloc).1)
          hvTake (ρ[i]).1.src hsrc
      intro σ ρ'
      induction ρ' generalizing σ with
      | nil => intro h0 _ loc hloc; exact h0 loc hloc
      | cons e rest ih =>
        intro h0 hvr loc hloc
        rcases e with ⟨mv, b⟩
        have hmv0 : mv.src.2 = 0 := h0 mv.src hvr.1.2.1
        have hdst0 : mv.dst.2 = 0 := by
          obtain ⟨δ, hδ, k, hmv, _⟩ := hvr.1.1
          obtain ⟨r, _, rfl⟩ := List.mem_map.1 hδ
          simp only [rbMoveOf] at hmv
          have hk0 : k = 0 := by simpa [← hmv] using hmv0
          subst hk0; simp [← hmv]
        refine ih (sysApplyStep σ mv b) (fun loc' hloc' => ?_) hvr.2 loc hloc
        simp only [sysApplyStep] at hloc'
        by_cases hd : loc' = mv.dst
        · rw [hd]; exact hdst0
        · simp only [hd, ↓reduceIte] at hloc'
          cases hb : (b && decide (loc' = mv.src))
          · simp [hb] at hloc'; exact h0 loc' hloc'
          · simp [hb] at hloc'
    have hcnt : rbRoundStepCount ρ 0 = ρ.length := by
      unfold rbRoundStepCount
      rw [length_filter_all (fun i _ => by rw [decide_eq_true_eq]; exact hall0 i), List.length_finRange]
    change 1 * (2 * 0 + 5) < rbRoundStepCount ρ 0
    have hdim : P.dim = 10 := rfl
    omega

end RoundBasedProtocols

end PNP.Waldburger23SharedMemoryCore
