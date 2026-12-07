/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Blum & Impagliazzo (1987) and Fenner–Fortnow–Kurtz–Li (2003): Generic Forcing Core

This module develops the forcing foundation for 1-generic oracles following:

- Manuel Blum and Russell Impagliazzo (1987),
  *"Generic Oracles and Oracle Classes"*,
  *28th Annual IEEE Symposium on Foundations of Computer Science (FOCS '87)*,
  pp. 118–126 (`doi:10.1109/sfcs.1987.30`).
- Stephen A. Fenner, Lance J. Fortnow, Stuart A. Kurtz, and Lide Li (2003),
  *"An Oracle Builder's Toolkit"*,
  *Information and Computation* **182**(2):95–136 (`doi:10.1016/s0890-5401(03)00018-x`).

## Contents

1. **Binary Words, Oracles, and Finite Partial Conditions (`Section 1`):**
   - `Word := List Bool`, `Oracle := Word → Bool`, bijective encoding `wordToNat`/`natToWord`,
     and exact enumeration `allWordsLenList`/`allWordsLen` of `{0, 1}^n` with cardinality `2^n`.
   - `FinCond`: finite partial oracle conditions `(dom : Finset Word, val : Word → Bool)` with
     lookup, extension preorder `Extends`, oracle matching `MatchesOracle`, compatibility
     `Compatible`/`Incompatible`, merge `FinCond.union`, restriction `FinCond.restrict`, update
     `FinCond.update`, and fresh length bound `FinCond.freshLen`.
2. **Dense Sets, Baire Stage Construction, and Forcing Dichotomy (`Section 2`):**
   - `IsDense`, `IsDenseAbove`, `upClosure`, `denseClosure`, `IsGenericFor`.
   - Stage-by-stage Baire category existence `ffkl03_exists_generic_oracle_extending` and
     `ffkl03_exists_generic_oracle`, plus the forcing dichotomy lemmas
     `ffkl03_forcing_dichotomy`, `ffkl03_forcing_dichotomy_upClosure`, and
     `ffkl03_forced_of_holds`.
3. **Concrete Countable Clocked Oracle Machines (`Section 3`):**
   - Countable syntactic language `OracleTerm` with immutable context `ctx`, bounded two-accumulator
     iteration `iter2`, adaptive queries `query`, and fail-closed exceptions `fail`/`catchFail`.
   - Total fuel-threaded evaluator `evalTerm` via `bindEval`, with exact fuel bounds, query-count
     and query-length bounds, trace-agreement locality, oracle-free independence, fuel
     monotonicity, compositional `RunsWithin` calculus, and explicit Gödel codec
     `encodeTerm`/`decodeTerm`.
4. **Relativized and Unrelativized Complexity Classes (`Section 4`):**
   - Clocked classes `InPRel`, `InNPRel`, `InCoNPRel`, `InUPRel`, `InRPRel`, `InCoRPRel`,
     `InZPPRel`, `InBPPRel` and their oracle-free counterparts (`InPUnrel`, ..., `InBPPUnrel`)
     together with structural inclusions.
5. **Canonical 1-Generic Requirement Family (`Section 5`):**
   - Countable dense family `genericReqFamily`, `IsGenericOracle`,
     `ffkl03_exists_canonical_generic_oracle`, and forcing extraction lemmas for `NP`/`co-NP`
     disjointness, `UP` unambiguity, `BPP` validity, and oracle-free pullback.
6. **Unconditional Generic Separation (`Section 6`):**
   - `L_gen G`, `L_gen_in_NPRel G`, `bi87_generic_L_gen_not_in_CoNPRel`,
     `bi87_generic_L_gen_not_in_PRel`, and `bi87_generic_P_strict_subset_NP_and_NP_ne_coNP`.
-/

set_option autoImplicit false

namespace PNP.BI87FiniteConditionsAndGenericForcingCore

/-! ## Section 1: Binary Words, Oracles, and Finite Partial Conditions -/

/-- A binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- A total binary oracle `Word → Bool`. -/
abbrev Oracle := Word → Bool

/-- Canonical constant-false empty oracle used as a dummy oracle for oracle-free programs. -/
def emptyOracle : Oracle := fun _ => false

/-- Bijective base-2 encoding of binary words into `ℕ`:
`[] ↦ 0`, `false :: w ↦ 2 * wordToNat w + 1`, `true :: w ↦ 2 * wordToNat w + 2`. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * wordToNat w + 1
  | true :: w => 2 * wordToNat w + 2

/-- Inverse of `wordToNat`, decoding every natural number into its unique binary word. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToWord (n / 2)
termination_by n => n

/-- Decoding after encoding recovers the original binary word. -/
theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by simp [wordToNat, natToWord]
  | false :: w => by
    simp only [wordToNat, natToWord]
    have h1 : (2 * wordToNat w) % 2 = 0 := by omega
    have h2 : (2 * wordToNat w) / 2 = wordToNat w := by omega
    simp [h1, h2, natToWord_wordToNat w]
  | true :: w => by
    simp only [wordToNat, natToWord]
    have h1 : (2 * wordToNat w + 1) % 2 = 1 := by omega
    have h2 : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
    simp [h1, h2, natToWord_wordToNat w]

/-- Encoding after decoding recovers the original natural number. -/
theorem wordToNat_natToWord : ∀ n : Nat, wordToNat (natToWord n) = n
  | 0 => by simp [natToWord, wordToNat]
  | n + 1 => by
    unfold natToWord
    have ih := wordToNat_natToWord (n / 2)
    by_cases h : n % 2 = 1
    · simp only [h, beq_self_eq_true, wordToNat, ih]
      omega
    · have h0 : n % 2 = 0 := by omega
      have hbeq : (n % 2 == 1) = false := by simp [h0]
      simp only [hbeq, wordToNat, ih]
      omega
termination_by n => n

/-- Explicit bijection between `Word` and `ℕ`. -/
def wordEquivNat : Word ≃ Nat where
  toFun := wordToNat
  invFun := natToWord
  left_inv := natToWord_wordToNat
  right_inv := wordToNat_natToWord

/-- Stronger length bound: `wordToNat w + 2 ≤ 2^(w.length + 1)`. -/
theorem wordToNat_add_two_le_two_pow_succ : ∀ w : Word, wordToNat w + 2 ≤ 2 ^ (w.length + 1)
  | [] => by decide
  | false :: w => by
    have ih := wordToNat_add_two_le_two_pow_succ w
    rw [List.length_cons, pow_succ]
    simp only [wordToNat]
    omega
  | true :: w => by
    have ih := wordToNat_add_two_le_two_pow_succ w
    rw [List.length_cons, pow_succ]
    simp only [wordToNat]
    omega

/-- Length-monotone upper bound: every word of length `L` has `wordToNat w < 2^(L + 1)`. -/
theorem wordToNat_lt_two_pow_succ (w : Word) : wordToNat w < 2 ^ (w.length + 1) := by
  have := wordToNat_add_two_le_two_pow_succ w; omega

/-- Computable duplicate-free list of all `2^n` binary words of exact length `n`. -/
def allWordsLenList : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    (allWordsLenList n).map (false :: ·) ++ (allWordsLenList n).map (true :: ·)

/-- Membership in `allWordsLenList n` holds iff `w.length = n`. -/
theorem mem_allWordsLenList : ∀ (n : Nat) (w : Word), w ∈ allWordsLenList n ↔ w.length = n
  | 0, [] => by simp [allWordsLenList]
  | 0, _ :: _ => by simp [allWordsLenList]
  | n + 1, [] => by simp [allWordsLenList]
  | n + 1, b :: w => by
    simp only [allWordsLenList, List.mem_append, List.mem_map, List.length_cons]
    cases b <;> simp [mem_allWordsLenList n w]

/-- `allWordsLenList n` contains no duplicate words. -/
theorem nodup_allWordsLenList : ∀ n : Nat, (allWordsLenList n).Nodup
  | 0 => by simp [allWordsLenList]
  | n + 1 => by
    simp only [allWordsLenList, List.nodup_append]
    refine ⟨(nodup_allWordsLenList n).map (fun _ _ h => List.cons.inj h |>.2),
      (nodup_allWordsLenList n).map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro u hu v hv
    simp only [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩
    rcases hv with ⟨_, _, rfl⟩
    simp

/-- `allWordsLenList n` has exact length `2^n`. -/
theorem length_allWordsLenList : ∀ n : Nat, (allWordsLenList n).length = 2 ^ n
  | 0 => by simp [allWordsLenList]
  | n + 1 => by
    simp only [allWordsLenList, List.length_append, List.length_map, length_allWordsLenList n,
      pow_succ]
    omega

/-- Finite set of all `2^n` binary words of exact length `n`. -/
def allWordsLen (n : Nat) : Finset Word :=
  (allWordsLenList n).toFinset

/-- Membership characterization for `allWordsLen n`. -/
@[simp] theorem mem_allWordsLen (n : Nat) (w : Word) : w ∈ allWordsLen n ↔ w.length = n := by
  simp [allWordsLen, mem_allWordsLenList]

/-- Exact cardinality `(allWordsLen n).card = 2^n`. -/
theorem card_allWordsLen (n : Nat) : (allWordsLen n).card = 2 ^ n := by
  unfold allWordsLen
  rw [List.toFinset_card_of_nodup (nodup_allWordsLenList n), length_allWordsLenList n]

/-- A finite partial oracle condition specified by a finite domain `dom : Finset Word` and
a value assignment `val : Word → Bool` read only on `dom`. -/
structure FinCond where
  -- Finite set of oracle query strings fixed by this condition.
  dom : Finset Word
  -- Boolean oracle answers assigned on `dom` (values outside `dom` are ignored by `lookup`).
  val : Word → Bool

/-- Partial-function view `Word → Option Bool` of a finite condition `σ`. -/
def FinCond.lookup (σ : FinCond) (w : Word) : Option Bool :=
  if w ∈ σ.dom then some (σ.val w) else none

/-- Canonical empty finite condition imposing no constraints. -/
def FinCond.empty : FinCond := ⟨∅, fun _ => false⟩

/-- Cardinality of the domain of `σ`. -/
def FinCond.card (σ : FinCond) : Nat := σ.dom.card

/-- Extension preorder on finite conditions: `Extends τ σ` means `σ ⊆ τ` as partial maps. -/
def Extends (τ σ : FinCond) : Prop :=
  ∀ w : Word, ∀ b : Bool, σ.lookup w = some b → τ.lookup w = some b

/-- Compatibility of a total oracle `G` with a finite condition `σ` (`σ ⊂ G`). -/
def MatchesOracle (G : Oracle) (σ : FinCond) : Prop :=
  ∀ w ∈ σ.dom, G w = σ.val w

/-- Equivalent lookup characterization of `MatchesOracle`. -/
theorem matchesOracle_iff_lookup (G : Oracle) (σ : FinCond) :
    MatchesOracle G σ ↔ ∀ w b, σ.lookup w = some b → G w = b := by
  constructor
  · intro h w b hlu
    unfold FinCond.lookup at hlu
    split_ifs at hlu with hw
    · cases hlu; exact h w hw
  · intro h w hw
    exact h w (σ.val w) (by simp [FinCond.lookup, hw])

/-- Direct characterization of `Extends τ σ` via domain inclusion and value agreement. -/
theorem extends_iff (τ σ : FinCond) :
    Extends τ σ ↔ σ.dom ⊆ τ.dom ∧ ∀ w ∈ σ.dom, τ.val w = σ.val w := by
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have h1 := h w (σ.val w) (by simp [FinCond.lookup, hw])
      unfold FinCond.lookup at h1
      split_ifs at h1 with hτ; exact hτ
    · have h1 := h w (σ.val w) (by simp [FinCond.lookup, hw])
      unfold FinCond.lookup at h1
      split_ifs at h1 with hτ; exact Option.some.inj h1
  · rintro ⟨hsub, hag⟩ w b hlu
    unfold FinCond.lookup at hlu ⊢
    split_ifs at hlu with hw
    · cases hlu
      have hτ : w ∈ τ.dom := hsub hw
      simp [hτ, hag w hw]

/-- Reflexivity of `Extends`. -/
theorem extends_refl (σ : FinCond) : Extends σ σ := fun _ _ h => h

/-- Transitivity of `Extends`. -/
theorem extends_trans {ρ τ σ : FinCond} (h1 : Extends ρ τ) (h2 : Extends τ σ) :
    Extends ρ σ := fun w b h => h1 w b (h2 w b h)

/-- Every finite condition extends `FinCond.empty`. -/
theorem extends_empty (σ : FinCond) : Extends σ FinCond.empty := by
  intro w b h; simp [FinCond.empty, FinCond.lookup] at h

/-- Every total oracle matches `FinCond.empty`. -/
theorem matchesOracle_empty (G : Oracle) : MatchesOracle G FinCond.empty := by
  intro w hw; simp [FinCond.empty] at hw

/-- Oracle matching is downward closed under `Extends`. -/
theorem matchesOracle_of_extends {G : Oracle} {τ σ : FinCond}
    (hG : MatchesOracle G τ) (hExt : Extends τ σ) : MatchesOracle G σ := by
  rw [matchesOracle_iff_lookup] at hG ⊢
  intro w b h; exact hG w b (hExt w b h)

/-- Pairwise compatibility of two finite conditions: they agree on `σ.dom ∩ τ.dom`. -/
def Compatible (σ τ : FinCond) : Prop :=
  ∀ w ∈ σ.dom, w ∈ τ.dom → σ.val w = τ.val w

/-- Pairwise incompatibility of two finite conditions: there exists a query string where they
assign opposite bits. -/
def Incompatible (σ τ : FinCond) : Prop :=
  ∃ w : Word, w ∈ σ.dom ∧ w ∈ τ.dom ∧ σ.val w ≠ τ.val w

/-- Incompatibility is the exact negation of compatibility. -/
theorem incompatible_iff_not_compatible (σ τ : FinCond) :
    Incompatible σ τ ↔ ¬ Compatible σ τ := by
  constructor
  · rintro ⟨w, h1, h2, hne⟩ hcomp; exact hne (hcomp w h1 h2)
  · intro hnot
    unfold Compatible at hnot
    push Not at hnot
    exact hnot

/-- Symmetry of `Compatible`. -/
theorem compatible_symm {σ τ : FinCond} (h : Compatible σ τ) : Compatible τ σ :=
  fun w hτ hσ => (h w hσ hτ).symm

/-- Symmetry of `Incompatible`. -/
theorem incompatible_symm {σ τ : FinCond} (h : Incompatible σ τ) : Incompatible τ σ := by
  rcases h with ⟨w, hσ, hτ, hne⟩; exact ⟨w, hτ, hσ, hne.symm⟩

/-- Decidability of `Compatible σ τ`. -/
instance decidableCompatible (σ τ : FinCond) : Decidable (Compatible σ τ) := by
  unfold Compatible; infer_instance

/-- Decidability of `Incompatible σ τ`. -/
instance decidableIncompatible (σ τ : FinCond) : Decidable (Incompatible σ τ) :=
  decidable_of_iff (¬ Compatible σ τ) (incompatible_iff_not_compatible σ τ).symm

/-- Canonical default extension of a finite condition `σ` to a total oracle, setting every
unassigned word outside `σ.dom` to `false`. -/
def FinCond.toOracle (σ : FinCond) : Oracle :=
  fun w => if w ∈ σ.dom then σ.val w else false

/-- `σ.toOracle` always matches `σ`. -/
theorem matchesOracle_toOracle (σ : FinCond) : MatchesOracle σ.toOracle σ := by
  intro w hw; simp [FinCond.toOracle, hw]

/-- Left-biased union of two finite conditions (preferring `σ` on `σ.dom`). -/
def FinCond.union (σ τ : FinCond) : FinCond where
  dom := σ.dom ∪ τ.dom
  val := fun w => if w ∈ σ.dom then σ.val w else τ.val w

/-- `σ.union τ` always extends `σ`. -/
theorem extends_union_left (σ τ : FinCond) : Extends (σ.union τ) σ := by
  rw [extends_iff]
  exact ⟨Finset.subset_union_left, fun w hw => by simp [FinCond.union, hw]⟩

/-- When `σ` and `τ` are compatible, `σ.union τ` also extends `τ`. -/
theorem extends_union_right {σ τ : FinCond} (h : Compatible σ τ) : Extends (σ.union τ) τ := by
  rw [extends_iff]
  refine ⟨Finset.subset_union_right, fun w hw => ?_⟩
  dsimp only [FinCond.union]
  split_ifs with hσ
  · exact h w hσ hw
  · rfl

/-- Compatible conditions have a common finite extension and hence a common total oracle. -/
theorem compatible_iff_exists_common_oracle (σ τ : FinCond) :
    Compatible σ τ ↔ ∃ G : Oracle, MatchesOracle G σ ∧ MatchesOracle G τ := by
  constructor
  · intro h
    refine ⟨(σ.union τ).toOracle, ?_, ?_⟩
    · exact matchesOracle_of_extends (matchesOracle_toOracle _) (extends_union_left σ τ)
    · exact matchesOracle_of_extends (matchesOracle_toOracle _) (extends_union_right h)
  · rintro ⟨G, hσ, hτ⟩ w hwσ hwτ
    rw [← hσ w hwσ, ← hτ w hwτ]

/-- Incompatible conditions have no common total oracle extension. -/
theorem incompatible_iff_no_common_oracle (σ τ : FinCond) :
    Incompatible σ τ ↔ ∀ G : Oracle, ¬ (MatchesOracle G σ ∧ MatchesOracle G τ) := by
  rw [incompatible_iff_not_compatible, compatible_iff_exists_common_oracle]
  push Not; rfl

/-- Finite restriction `G|_S` of a total oracle `G` to a finite set of words `S`. -/
def FinCond.restrict (G : Oracle) (S : Finset Word) : FinCond := ⟨S, G⟩

/-- `G` always matches its own finite restriction `FinCond.restrict G S`. -/
theorem matchesOracle_restrict (G : Oracle) (S : Finset Word) :
    MatchesOracle G (FinCond.restrict G S) := fun _ _ => rfl

/-- Monotonicity of oracle restriction under finite set inclusion. -/
theorem extends_restrict_of_subset (G : Oracle) {S T : Finset Word} (h : S ⊆ T) :
    Extends (FinCond.restrict G T) (FinCond.restrict G S) := by
  rw [extends_iff]; exact ⟨h, fun _ _ => rfl⟩

/-- Updating a finite condition at a single word `w` with bit `b`. -/
def FinCond.update (σ : FinCond) (w : Word) (b : Bool) : FinCond where
  dom := insert w σ.dom
  val := fun u => if u = w then b else σ.val u

/-- Updating a finite condition at a fresh word `w ∉ σ.dom` yields an extension. -/
theorem extends_update_of_not_mem {σ : FinCond} {w : Word} (hw : w ∉ σ.dom) (b : Bool) :
    Extends (σ.update w b) σ := by
  rw [extends_iff]
  refine ⟨Finset.subset_insert w σ.dom, fun u hu => ?_⟩
  have hne : u ≠ w := fun heq => hw (heq ▸ hu)
  simp [FinCond.update, hne]

/-- Extending a finite condition `σ` by fixing all words in `S` to match `G` preserves matching. -/
theorem matchesOracle_union_restrict {G : Oracle} {σ : FinCond}
    (hG : MatchesOracle G σ) (S : Finset Word) :
    MatchesOracle G (σ.union (FinCond.restrict G S)) := by
  intro w hw
  rcases Finset.mem_union.mp hw with hσ | hS
  · simp [FinCond.union, hσ, hG w hσ]
  · dsimp only [FinCond.union, FinCond.restrict]
    split_ifs with hσ
    · exact hG w hσ
    · rfl

/-- Strict upper bound on lengths of all words in `σ.dom` (`0` if empty, else
`max_{w ∈ σ.dom} (w.length + 1)`). -/
def FinCond.freshLen (σ : FinCond) : Nat :=
  σ.dom.sup (fun w => w.length + 1)

/-- Every word `w` of length `≥ σ.freshLen` lies outside `σ.dom`. -/
theorem not_mem_dom_of_freshLen_le (σ : FinCond) {w : Word} (h : σ.freshLen ≤ w.length) :
    w ∉ σ.dom := by
  intro hw
  have hle : w.length + 1 ≤ σ.freshLen := Finset.le_sup (f := fun u : Word => u.length + 1) hw
  omega

/-- Updating `σ` on a finite set `S` (without modifying `σ.dom`) using `f`. -/
def FinCond.extendDisjoint (σ : FinCond) (S : Finset Word) (f : Word → Bool) : FinCond where
  dom := σ.dom ∪ S
  val := fun w => if w ∈ σ.dom then σ.val w else f w

/-- `extendDisjoint` always extends `σ`. -/
theorem extends_extendDisjoint (σ : FinCond) (S : Finset Word) (f : Word → Bool) :
    Extends (σ.extendDisjoint S f) σ := by
  rw [extends_iff]
  exact ⟨Finset.subset_union_left, fun w hw => by simp [FinCond.extendDisjoint, hw]⟩

/-- On words outside `σ.dom`, `extendDisjoint σ S f` takes the value `f w`. -/
theorem extendDisjoint_val_of_not_mem (σ : FinCond) (S : Finset Word) (f : Word → Bool)
    {w : Word} (hnot : w ∉ σ.dom) :
    (σ.extendDisjoint S f).val w = f w := by
  simp [FinCond.extendDisjoint, hnot]

/-! ## Section 2: Dense Sets, Baire Stage Construction, and Forcing Dichotomy -/

/-- A set `D : Set FinCond` of finite conditions is *dense* if every finite condition `σ` can be
extended to some `τ ∈ D`. -/
def IsDense (D : Set FinCond) : Prop :=
  ∀ σ : FinCond, ∃ τ : FinCond, Extends τ σ ∧ τ ∈ D

/-- A set `D : Set FinCond` is *dense above `σ`* if every extension `ρ` of `σ` can be further
extended to some `τ ∈ D`. -/
def IsDenseAbove (σ : FinCond) (D : Set FinCond) : Prop :=
  ∀ ρ : FinCond, Extends ρ σ → ∃ τ : FinCond, Extends τ ρ ∧ τ ∈ D

/-- A set `P : Set FinCond` is *upward closed* if every extension of a member belongs to `P`. -/
def IsUpwardClosed (P : Set FinCond) : Prop :=
  ∀ σ τ : FinCond, Extends τ σ → σ ∈ P → τ ∈ P

/-- Upward closure of a set of finite conditions `P`. -/
def upClosure (P : Set FinCond) : Set FinCond :=
  {ρ : FinCond | ∃ τ ∈ P, Extends ρ τ}

/-- `upClosure P` is always upward closed. -/
theorem isUpwardClosed_upClosure (P : Set FinCond) : IsUpwardClosed (upClosure P) := by
  rintro σ ρ hExt ⟨τ, hτP, hστ⟩
  exact ⟨τ, hτP, extends_trans hExt hστ⟩

/-- Matching an element of `upClosure P` is equivalent to matching an element of `P`. -/
theorem exists_matches_upClosure_iff (G : Oracle) (P : Set FinCond) :
    (∃ ρ ∈ upClosure P, MatchesOracle G ρ) ↔ ∃ τ ∈ P, MatchesOracle G τ := by
  constructor
  · rintro ⟨ρ, ⟨τ, hτP, hExt⟩, hGρ⟩
    exact ⟨τ, hτP, matchesOracle_of_extends hGρ hExt⟩
  · rintro ⟨τ, hτP, hGτ⟩
    exact ⟨τ, ⟨τ, hτP, extends_refl τ⟩, hGτ⟩

/-- Dense-or-avoided closure of `P`: `P ∪ {σ | ∀ τ, Extends τ σ → τ ∉ P}`. -/
def denseClosure (P : Set FinCond) : Set FinCond :=
  {σ : FinCond | σ ∈ P ∨ ∀ τ : FinCond, Extends τ σ → τ ∉ P}

/-- For every set `P : Set FinCond`, `denseClosure P` is unconditionally dense. -/
theorem isDense_denseClosure (P : Set FinCond) : IsDense (denseClosure P) := by
  intro σ
  by_cases h : ∃ τ : FinCond, Extends τ σ ∧ τ ∈ P
  · obtain ⟨τ, hExt, hP⟩ := h
    exact ⟨τ, hExt, Or.inl hP⟩
  · push Not at h
    exact ⟨σ, extends_refl σ, Or.inr h⟩

/-- A total oracle `G` is *generic for a countable requirement family* `𝒟 : Nat → Set FinCond`
if for every `n`, `G` matches some condition `σ ∈ 𝒟 n`. -/
def IsGenericFor (𝒟 : Nat → Set FinCond) (G : Oracle) : Prop :=
  ∀ n : Nat, ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ 𝒟 n

/-- **Constructive Stage-by-Stage Baire Category Existence**:
Given any countable sequence of dense sets `𝒟 : Nat → Set FinCond` and any base condition `σ₀`,
there exists a total oracle `G` matching `σ₀` that is generic for `𝒟`. -/
theorem ffkl03_exists_generic_oracle_extending (𝒟 : Nat → Set FinCond)
    (hD : ∀ n : Nat, IsDense (𝒟 n)) (σ₀ : FinCond) :
    ∃ G : Oracle, MatchesOracle G σ₀ ∧ IsGenericFor 𝒟 G := by
  have hstep : ∀ (s : Nat) (σ : FinCond),
      ∃ τ : FinCond, Extends τ σ ∧ (∃ ρ ∈ 𝒟 s, Extends τ ρ) ∧ natToWord s ∈ τ.dom := by
    intro s σ
    obtain ⟨ρ, hExt1, hMem⟩ := hD s σ
    by_cases hw : natToWord s ∈ ρ.dom
    · exact ⟨ρ, hExt1, ⟨ρ, hMem, extends_refl ρ⟩, hw⟩
    · refine ⟨ρ.update (natToWord s) false, ?_, ⟨ρ, hMem, extends_update_of_not_mem hw false⟩, ?_⟩
      · exact extends_trans (extends_update_of_not_mem hw false) hExt1
      · simp [FinCond.update]
  let nextCond : Nat → FinCond → FinCond := fun s σ => Classical.choose (hstep s σ)
  let chain : Nat → FinCond := Nat.rec σ₀ nextCond
  have hchain_spec : ∀ s : Nat,
      Extends (chain (s + 1)) (chain s) ∧
      (∃ ρ ∈ 𝒟 s, Extends (chain (s + 1)) ρ) ∧
      natToWord s ∈ (chain (s + 1)).dom := fun s => Classical.choose_spec (hstep s (chain s))
  have hchain_mono : ∀ {a b : Nat}, a ≤ b → Extends (chain b) (chain a) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact extends_refl _
    | succ k _ ih => exact extends_trans (hchain_spec k).1 ih
  let G : Oracle := fun w => (chain (wordToNat w + 1)).val w
  have hG_matches_chain : ∀ s : Nat, MatchesOracle G (chain s) := by
    intro s w hw
    let m := max s (wordToNat w + 1)
    have h1 : Extends (chain m) (chain s) := hchain_mono (le_max_left _ _)
    have h2 : Extends (chain m) (chain (wordToNat w + 1)) := hchain_mono (le_max_right _ _)
    have hmem_w : w ∈ (chain (wordToNat w + 1)).dom := by
      simpa [natToWord_wordToNat w] using (hchain_spec (wordToNat w)).2.2
    have hv1 : (chain m).val w = (chain s).val w := (extends_iff _ _).mp h1 |>.2 w hw
    have hv2 : (chain m).val w = (chain (wordToNat w + 1)).val w :=
      (extends_iff _ _).mp h2 |>.2 w hmem_w
    dsimp only [G]
    rw [← hv2, hv1]
  refine ⟨G, hG_matches_chain 0, ?_⟩
  intro n
  obtain ⟨ρ, hρMem, hρExt⟩ := (hchain_spec n).2.1
  exact ⟨ρ, matchesOracle_of_extends (hG_matches_chain (n + 1)) hρExt, hρMem⟩

/-- **Baire Category Existence of Generic Oracles**:
For every countable family `𝒟 : Nat → Set FinCond` of dense condition sets, there exists a total
oracle `G` generic for `𝒟`. -/
theorem ffkl03_exists_generic_oracle (𝒟 : Nat → Set FinCond) (hD : ∀ n : Nat, IsDense (𝒟 n)) :
    ∃ G : Oracle, IsGenericFor 𝒟 G := by
  obtain ⟨G, _, hGen⟩ := ffkl03_exists_generic_oracle_extending 𝒟 hD FinCond.empty
  exact ⟨G, hGen⟩

/-- **Forcing Truth / Dichotomy Lemma (upward-closed form)**:
If `P` is upward closed and characterizes the open failure set of `R`, and `G` meets
`denseClosure P`, then either `¬ R G` is witnessed by some `τ ∈ P` matched by `G`, or some `σ₀`
matched by `G` forces `R H` for every oracle `H` matching `σ₀`. -/
theorem ffkl03_forcing_dichotomy {R : Oracle → Prop} {P : Set FinCond}
    (hup : IsUpwardClosed P)
    (hchar : ∀ H : Oracle, ¬ R H ↔ ∃ τ ∈ P, MatchesOracle H τ)
    {G : Oracle} (hmeet : ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ denseClosure P) :
    (∃ τ ∈ P, MatchesOracle G τ ∧ ¬ R G) ∨
      (∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧ ∀ H : Oracle, MatchesOracle H σ₀ → R H) := by
  obtain ⟨σ, hGσ, hσ⟩ := hmeet
  rcases hσ with hP | hAvoid
  · exact Or.inl ⟨σ, hP, hGσ, (hchar G).mpr ⟨σ, hP, hGσ⟩⟩
  · refine Or.inr ⟨σ, hGσ, fun H hHσ => ?_⟩
    by_contra hnotR
    obtain ⟨τ, hτP, hHτ⟩ := (hchar H).mp hnotR
    have hcomp : Compatible σ τ :=
      (compatible_iff_exists_common_oracle σ τ).mpr ⟨H, hHσ, hHτ⟩
    have hmem : σ.union τ ∈ P := hup τ (σ.union τ) (extends_union_right hcomp) hτP
    exact hAvoid (σ.union τ) (extends_union_left σ τ) hmem

/-- **Forcing Truth / Dichotomy Lemma (arbitrary finitary refutation set via `upClosure`)**. -/
theorem ffkl03_forcing_dichotomy_upClosure {R : Oracle → Prop} {P : Set FinCond}
    (hchar : ∀ H : Oracle, ¬ R H ↔ ∃ τ ∈ P, MatchesOracle H τ)
    {G : Oracle} (hmeet : ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ denseClosure (upClosure P)) :
    (∃ τ ∈ P, MatchesOracle G τ ∧ ¬ R G) ∨
      (∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧ ∀ H : Oracle, MatchesOracle H σ₀ → R H) := by
  have hcharUp : ∀ H : Oracle, ¬ R H ↔ ∃ ρ ∈ upClosure P, MatchesOracle H ρ := fun H =>
    (hchar H).trans (exists_matches_upClosure_iff H P).symm
  rcases ffkl03_forcing_dichotomy (isUpwardClosed_upClosure P) hcharUp hmeet with hL | hR
  · rcases hL with ⟨ρ, ⟨τ, hτP, hExt⟩, hGρ, hnotR⟩
    exact Or.inl ⟨τ, hτP, matchesOracle_of_extends hGρ hExt, hnotR⟩
  · exact Or.inr hR

/-- Positive forcing extraction: if `R G` holds and `G` meets `denseClosure (upClosure P)` for an
open failure characterization `P` of `R`, then some finite condition `σ₀` matched by `G` forces
`R H` on every oracle `H` matching `σ₀`. -/
theorem ffkl03_forced_of_holds {R : Oracle → Prop} {P : Set FinCond}
    (hchar : ∀ H : Oracle, ¬ R H ↔ ∃ τ ∈ P, MatchesOracle H τ)
    {G : Oracle} (hmeet : ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ denseClosure (upClosure P))
    (hRG : R G) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧ ∀ H : Oracle, MatchesOracle H σ₀ → R H := by
  rcases ffkl03_forcing_dichotomy_upClosure hchar hmeet with ⟨_, _, _, hnotR⟩ | hForced
  · exact absurd hRG hnotR
  · exact hForced

/-! ## Section 3: Concrete Countable Clocked Oracle Machines -/

/-- Concrete countable syntax of clocked deterministic oracle programs operating over binary words,
with an immutable context register `ctx`, two-accumulator bounded iteration `iter2`, adaptive
oracle queries `query`, and a fail-closed abort channel `fail`/`catchFail`. -/
inductive OracleTerm : Type where
  -- Read local word register `i` from `env` (`[]` if out of bounds).
  | var (i : Nat)
  -- Read the immutable context register `ctx`.
  | ctx
  -- Emit a constant binary word literal `w`.
  | constWord (w : Word)
  -- Prepend bit `b` to the word returned by `e`.
  | consBit (b : Bool) (e : OracleTerm)
  -- Return `[true]` if `e` starts with `true`, `[false]` if `false`, `[]` if `[]`.
  | headBit (e : OracleTerm)
  -- Drop the leading bit of `e` (`[]` on `[]`).
  | tailWord (e : OracleTerm)
  -- Word equality test: `[true]` if `e₁ = e₂`, else `[]`.
  | eqWord (e₁ e₂ : OracleTerm)
  -- Conditional branch: evaluate `t` if `c ≠ []`, else `e`.
  | ite (c t e : OracleTerm)
  -- Local `let` binding pushing `e₁`'s value onto the front of `env` for `e₂`.
  | letIn (e₁ e₂ : OracleTerm)
  -- Context rebinding: evaluate `c`, then evaluate `e` with `ctx` set to `c`.
  | withCtx (c e : OracleTerm)
  -- Adaptive oracle query: evaluate `q`, return `[true]` iff `A q = true` else `[]`,
  -- recording `q` in the query trace.
  | query (q : OracleTerm)
  -- Two-argument subroutine call: evaluate `a₁`, `a₂`, then run `body` in `[a₁, a₂]`.
  | call2 (a₁ a₂ body : OracleTerm)
  -- Bounded two-accumulator loop iterating `cnt.length` times over `step1` and `step2`
  -- in environment `acc1 :: acc2 :: env`, returning the final `acc2`.
  | iter2 (cnt init1 init2 step1 step2 : OracleTerm)
  -- Explicit abort signal (used by strict table-lookup simulation on query misses).
  | fail
  -- Exception handler: evaluate `e`; if it aborts with `fail`, evaluate `h` instead.
  | catchFail (e h : OracleTerm)
  deriving DecidableEq, Repr

/-- Single-argument subroutine call macro built on `OracleTerm.call2`. -/
def OracleTerm.call1 (a body : OracleTerm) : OracleTerm :=
  .call2 a (.constWord []) body

/-- Evaluation outcome of an `OracleTerm`. -/
inductive EvalOutcome : Type where
  -- Normal completion producing a binary word `val`.
  | ok (val : Word)
  -- Explicit abort triggered by `OracleTerm.fail`.
  | failed
  -- Clock exhaustion (fuel reached `0`).
  | timeout
  deriving DecidableEq, Repr

/-- Any normal `.ok w` outcome is distinct from `.timeout`. -/
theorem ok_ne_timeout (w : Word) : EvalOutcome.ok w ≠ .timeout := fun h => by cases h

/-- Explicit `.failed` is distinct from `.timeout`. -/
theorem failed_ne_timeout : EvalOutcome.failed ≠ .timeout := fun h => by cases h

/-- Syntactic predicate testing whether an `OracleTerm` contains no `query` nodes. -/
def OracleTerm.isOracleFree : OracleTerm → Bool
  | .var _ => true
  | .ctx => true
  | .constWord _ => true
  | .consBit _ e => e.isOracleFree
  | .headBit e => e.isOracleFree
  | .tailWord e => e.isOracleFree
  | .eqWord e₁ e₂ => e₁.isOracleFree && e₂.isOracleFree
  | .ite c t e => c.isOracleFree && t.isOracleFree && e.isOracleFree
  | .letIn e₁ e₂ => e₁.isOracleFree && e₂.isOracleFree
  | .withCtx c e => c.isOracleFree && e.isOracleFree
  | .query _ => false
  | .call2 a₁ a₂ b => a₁.isOracleFree && a₂.isOracleFree && b.isOracleFree
  | .iter2 c i₁ i₂ s₁ s₂ =>
    c.isOracleFree && i₁.isOracleFree && i₂.isOracleFree && s₁.isOracleFree && s₂.isOracleFree
  | .fail => true
  | .catchFail e h => e.isOracleFree && h.isOracleFree

/-- Maximum word length occurring in an environment list. -/
def maxEnvLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnvLen ws)

/-- Every word indexed from `env` has length at most `maxEnvLen env`. -/
theorem getD_length_le_maxEnvLen : ∀ (env : List Word) (i : Nat),
    (env.getD i []).length ≤ maxEnvLen env
  | [], _ => by simp [maxEnvLen]
  | w :: ws, 0 => by simp [maxEnvLen]
  | w :: ws, i + 1 => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, maxEnvLen]
    exact le_trans (getD_length_le_maxEnvLen ws i) (le_max_right _ _)

/-- Maximum length of any constant literal appearing inside an `OracleTerm` (at least `1`). -/
def maxConstLen : OracleTerm → Nat
  | .var _ => 1
  | .ctx => 1
  | .constWord w => max 1 w.length
  | .consBit _ e => maxConstLen e
  | .headBit e => maxConstLen e
  | .tailWord e => maxConstLen e
  | .eqWord e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .ite c t e => max (maxConstLen c) (max (maxConstLen t) (maxConstLen e))
  | .letIn e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .withCtx c e => max (maxConstLen c) (maxConstLen e)
  | .query q => maxConstLen q
  | .call2 a₁ a₂ b => max (maxConstLen a₁) (max (maxConstLen a₂) (maxConstLen b))
  | .iter2 c i₁ i₂ s₁ s₂ =>
    max (maxConstLen c) (max (max (maxConstLen i₁) (maxConstLen i₂))
      (max (maxConstLen s₁) (maxConstLen s₂)))
  | .fail => 1
  | .catchFail e h => max (maxConstLen e) (maxConstLen h)

/-- `maxConstLen e` is always at least `1`. -/
theorem one_le_maxConstLen : ∀ e : OracleTerm, 1 ≤ maxConstLen e
  | .var _ => le_rfl
  | .ctx => le_rfl
  | .constWord _ => le_max_left _ _
  | .consBit _ e => one_le_maxConstLen e
  | .headBit e => one_le_maxConstLen e
  | .tailWord e => one_le_maxConstLen e
  | .eqWord e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .ite c _ _ => le_trans (one_le_maxConstLen c) (le_max_left _ _)
  | .letIn e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .withCtx c _ => le_trans (one_le_maxConstLen c) (le_max_left _ _)
  | .query q => one_le_maxConstLen q
  | .call2 a₁ _ _ => le_trans (one_le_maxConstLen a₁) (le_max_left _ _)
  | .iter2 c _ _ _ _ => le_trans (one_le_maxConstLen c) (le_max_left _ _)
  | .fail => le_rfl
  | .catchFail e _ => le_trans (one_le_maxConstLen e) (le_max_left _ _)

/-- Monadic fuel-threading helper: if `res` succeeds with `(.ok w, r, qs₁)`, invokes continuation
`k w (min r f) _` (passing the proof `min r f ≤ f` for well-founded termination) and concatenates
the query traces; otherwise propagates `.failed`/`.timeout`. -/
def bindEval (res : EvalOutcome × Nat × List Word) (f : Nat)
    (k : Word → (r : Nat) → r ≤ f → EvalOutcome × Nat × List Word) :
    EvalOutcome × Nat × List Word :=
  match res with
  | (.ok w, r, qs₁) =>
    let (st₂, r₂, qs₂) := k w (min r f) (Nat.min_le_right r f)
    (st₂, r₂, qs₁ ++ qs₂)
  | (.failed, r, qs₁) => (.failed, r, qs₁)
  | (.timeout, r, qs₁) => (.timeout, r, qs₁)

/-- Fuel/query bound propagation across `bindEval`. -/
private theorem bindEval_fuel_bounds {res : EvalOutcome × Nat × List Word} {f : Nat}
    {k : Word → (r : Nat) → r ≤ f → EvalOutcome × Nat × List Word}
    (h1 : res.2.1 ≤ f ∧ res.2.2.length ≤ f - res.2.1)
    (h2 : ∀ w, res.1 = .ok w →
      let r₂ := k w (min res.2.1 f) (Nat.min_le_right res.2.1 f)
      r₂.2.1 ≤ min res.2.1 f ∧ r₂.2.2.length ≤ min res.2.1 f - r₂.2.1) :
    (bindEval res f k).2.1 ≤ f + 1 ∧
      (bindEval res f k).2.2.length ≤ (f + 1) - (bindEval res f k).2.1 := by
  rcases res with ⟨st, r, qs₁⟩
  dsimp only at h1 h2
  cases st with
  | failed => simp only [bindEval]; omega
  | timeout => simp only [bindEval]; omega
  | ok w =>
    simp only [bindEval]
    have hk := h2 w rfl
    rcases hkeq : k w (min r f) (Nat.min_le_right r f) with ⟨st₂, r₂, qs₂⟩
    rw [hkeq] at hk; dsimp only at hk
    simp only [List.length_append]
    omega

/-- Tight fuel/query bound propagation across `bindEval` (without `+1`). -/
private theorem bindEval_fuel_bounds_tight {res : EvalOutcome × Nat × List Word} {m : Nat}
    {k : Word → (r : Nat) → r ≤ m → EvalOutcome × Nat × List Word}
    (h1 : res.2.1 ≤ m ∧ res.2.2.length ≤ m - res.2.1)
    (h2 : ∀ w, res.1 = .ok w →
      let r₂ := k w (min res.2.1 m) (Nat.min_le_right res.2.1 m)
      r₂.2.1 ≤ min res.2.1 m ∧ r₂.2.2.length ≤ min res.2.1 m - r₂.2.1) :
    (bindEval res m k).2.1 ≤ m ∧
      (bindEval res m k).2.2.length ≤ m - (bindEval res m k).2.1 := by
  rcases res with ⟨st, r, qs₁⟩
  dsimp only at h1 h2
  cases st with
  | failed => simp only [bindEval]; omega
  | timeout => simp only [bindEval]; omega
  | ok w =>
    simp only [bindEval]
    have hk := h2 w rfl
    rcases hkeq : k w (min r m) (Nat.min_le_right r m) with ⟨st₂, r₂, qs₂⟩
    rw [hkeq] at hk; dsimp only at hk
    simp only [List.length_append]
    omega

/-- Trace-agreement propagation across `bindEval`. -/
private theorem bindEval_agree {res₁ res₂ : EvalOutcome × Nat × List Word} {f : Nat}
    {k₁ k₂ : Word → (r : Nat) → r ≤ f → EvalOutcome × Nat × List Word}
    (h1 : (∀ q ∈ res₁.2.2, q ∈ (bindEval res₁ f k₁).2.2) → res₁ = res₂)
    (h2 : ∀ w r qs₁, res₁ = (.ok w, r, qs₁) →
      (∀ q ∈ (k₁ w (min r f) (Nat.min_le_right r f)).2.2, q ∈ (bindEval res₁ f k₁).2.2) →
      k₁ w (min r f) (Nat.min_le_right r f) = k₂ w (min r f) (Nat.min_le_right r f)) :
    bindEval res₁ f k₁ = bindEval res₂ f k₂ := by
  have hmem1 : ∀ q ∈ res₁.2.2, q ∈ (bindEval res₁ f k₁).2.2 := by
    rcases res₁ with ⟨st, r, qs₁⟩
    cases st <;> intro q hq
    · exact List.mem_append_left _ hq
    · exact hq
    · exact hq
  have heq := h1 hmem1
  rw [← heq]
  rcases hres : res₁ with ⟨st, r, qs₁⟩
  cases st with
  | failed => rfl
  | timeout => rfl
  | ok w =>
    simp only [bindEval]
    have hmem2 : ∀ q ∈ (k₁ w (min r f) (Nat.min_le_right r f)).2.2,
        q ∈ (bindEval res₁ f k₁).2.2 := by
      rw [hres]; intro q hq; exact List.mem_append_right _ hq
    rw [h2 w r qs₁ hres hmem2]

/-- Oracle-free empty-trace propagation across `bindEval`. -/
private theorem bindEval_nil {res : EvalOutcome × Nat × List Word} {f : Nat}
    {k : Word → (r : Nat) → r ≤ f → EvalOutcome × Nat × List Word}
    (h1 : res.2.2 = [])
    (h2 : ∀ w, res.1 = .ok w → (k w (min res.2.1 f) (Nat.min_le_right res.2.1 f)).2.2 = []) :
    (bindEval res f k).2.2 = [] := by
  rcases res with ⟨st, r, qs₁⟩
  dsimp only at h1 h2; subst h1
  cases st with
  | failed => rfl
  | timeout => rfl
  | ok w => simp [bindEval, h2 w rfl]

/-- Fuel-addition monotonicity propagation across `bindEval`. -/
private theorem bindEval_fuel_add {res res' : EvalOutcome × Nat × List Word} {f extra : Nat}
    {k : Word → (r : Nat) → r ≤ f → EvalOutcome × Nat × List Word}
    {k' : Word → (r : Nat) → r ≤ f + extra → EvalOutcome × Nat × List Word}
    {st : EvalOutcome} {r : Nat} {qs : List Word}
    (hne : st ≠ .timeout)
    (hrem : res.2.1 ≤ f)
    (h1 : res.1 ≠ .timeout → res' = (res.1, res.2.1 + extra, res.2.2))
    (h2 : ∀ w, res.1 = .ok w → ∀ (hr : res.2.1 ≤ f) (hr' : res.2.1 + extra ≤ f + extra)
      st₂ r₂ qs₂, st₂ ≠ .timeout →
      k w res.2.1 hr = (st₂, r₂, qs₂) → k' w (res.2.1 + extra) hr' = (st₂, r₂ + extra, qs₂))
    (heq : bindEval res f k = (st, r, qs)) :
    bindEval res' (f + extra) k' = (st, r + extra, qs) := by
  rcases res with ⟨st₁, r₁, qs₁⟩
  dsimp only at hrem h1 h2
  cases st₁ with
  | timeout =>
    simp only [bindEval] at heq; rcases heq with ⟨rfl, _, _⟩; exact absurd rfl hne
  | failed =>
    simp only [bindEval] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    rw [h1 (fun h => by cases h)]; rfl
  | ok w₁ =>
    rw [h1 (fun h => by cases h)]
    have hmin1 : min r₁ f = r₁ := Nat.min_eq_left hrem
    have hmin2 : min (r₁ + extra) (f + extra) = r₁ + extra :=
      Nat.min_eq_left (Nat.add_le_add_right hrem extra)
    simp only [bindEval, hmin1] at heq
    simp only [bindEval, hmin2]
    rcases hkeq : k w₁ r₁ hrem with ⟨st₂, r₂, qs₂⟩
    rw [hkeq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
    rw [h2 w₁ rfl hrem (Nat.add_le_add_right hrem extra) st₂ r₂ qs₂ hne hkeq]

/-- Word-length growth bound propagation across `bindEval`. -/
private theorem bindEval_word_len {res : EvalOutcome × Nat × List Word} {f B : Nat}
    {k : Word → (r : Nat) → r ≤ f → EvalOutcome × Nat × List Word}
    (hrem : res.2.1 ≤ f)
    (h1 : (∀ w, res.1 = .ok w → w.length ≤ B + (f - res.2.1)) ∧
          (∀ q ∈ res.2.2, q.length ≤ B + (f - res.2.1)))
    (h2 : ∀ w, res.1 = .ok w → ∀ (hr : min res.2.1 f ≤ f),
      let r₂ := k w (min res.2.1 f) hr
      r₂.2.1 ≤ min res.2.1 f ∧
      (∀ u, r₂.1 = .ok u → u.length ≤ (B + (f - res.2.1)) + (min res.2.1 f - r₂.2.1)) ∧
      (∀ q ∈ r₂.2.2, q.length ≤ (B + (f - res.2.1)) + (min res.2.1 f - r₂.2.1))) :
    (∀ u, (bindEval res f k).1 = .ok u → u.length ≤ B + ((f + 1) - (bindEval res f k).2.1)) ∧
    (∀ q ∈ (bindEval res f k).2.2, q.length ≤ B + ((f + 1) - (bindEval res f k).2.1)) := by
  rcases res with ⟨st₁, r₁, qs₁⟩
  dsimp only at hrem h1 h2
  cases st₁ with
  | failed =>
    simp only [bindEval]
    refine ⟨(fun _ h => by cases h), fun q hq => ?_⟩
    have := h1.2 q hq; omega
  | timeout =>
    simp only [bindEval]
    refine ⟨(fun _ h => by cases h), fun q hq => ?_⟩
    have := h1.2 q hq; omega
  | ok w₁ =>
    simp only [bindEval]
    have hk := h2 w₁ rfl (Nat.min_le_right r₁ f)
    have hmin : min r₁ f = r₁ := Nat.min_eq_left hrem
    rcases hkeq : k w₁ (min r₁ f) (Nat.min_le_right r₁ f) with ⟨st₂, r₂, qs₂⟩
    rw [hkeq] at hk; dsimp only at hk
    rw [hmin] at hk
    refine ⟨fun u hu => ?_, fun q hq => ?_⟩
    · dsimp only at hu ⊢; have := hk.2.1 u hu; omega
    · dsimp only at hq ⊢
      rcases List.mem_append.mp hq with hq1 | hq2
      · have := h1.2 q hq1; omega
      · have := hk.2.2 q hq2; omega

/-- Tight word-length growth bound propagation across `bindEval` (without `+1`). -/
private theorem bindEval_word_len_tight {res : EvalOutcome × Nat × List Word} {m B : Nat}
    {k : Word → (r : Nat) → r ≤ m → EvalOutcome × Nat × List Word}
    (hrem : res.2.1 ≤ m)
    (h1w : ∀ w, res.1 = .ok w → w.length ≤ B + (m - res.2.1))
    (h1q : ∀ q ∈ res.2.2, q.length ≤ B + (m - res.2.1))
    (hk : ∀ w, res.1 = .ok w → ∀ (hr : min res.2.1 m ≤ m),
      let r₂ := k w (min res.2.1 m) hr
      r₂.2.1 ≤ min res.2.1 m ∧
      (∀ u, r₂.1 = .ok u → u.length ≤ (B + (m - res.2.1)) + (min res.2.1 m - r₂.2.1)) ∧
      (∀ q ∈ r₂.2.2, q.length ≤ (B + (m - res.2.1)) + (min res.2.1 m - r₂.2.1))) :
    (bindEval res m k).2.1 ≤ m ∧
    (∀ u, (bindEval res m k).1 = .ok u → u.length ≤ B + (m - (bindEval res m k).2.1)) ∧
    (∀ q ∈ (bindEval res m k).2.2, q.length ≤ B + (m - (bindEval res m k).2.1)) := by
  rcases res with ⟨st₁, r₁, qs₁⟩
  dsimp only at hrem h1w h1q hk
  cases st₁ with
  | failed => simp only [bindEval]; exact ⟨hrem, (fun _ h => by cases h), h1q⟩
  | timeout => simp only [bindEval]; exact ⟨hrem, (fun _ h => by cases h), h1q⟩
  | ok w₁ =>
    simp only [bindEval]
    have hkw := hk w₁ rfl (Nat.min_le_right r₁ m)
    have hmin : min r₁ m = r₁ := Nat.min_eq_left hrem
    rcases hkeq : k w₁ (min r₁ m) (Nat.min_le_right r₁ m) with ⟨st₂, r₂, qs₂⟩
    rw [hkeq] at hkw; dsimp only at hkw
    rw [hmin] at hkw
    refine ⟨by dsimp only; omega, fun u hu => ?_, fun q hq => ?_⟩
    · dsimp only at hu ⊢; have := hkw.2.1 u hu; omega
    · dsimp only at hq ⊢
      rcases List.mem_append.mp hq with hq1 | hq2
      · have := h1q q hq1; omega
      · have := hkw.2.2 q hq2; omega

mutual
  /-- Total fuel-threaded evaluator for `OracleTerm`, returning `(outcome, remFuel, queryTrace)`. -/
  def evalTerm (A : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
      (e : OracleTerm) : EvalOutcome × Nat × List Word :=
    match fuel with
    | 0 => (.timeout, 0, [])
    | f + 1 =>
      match e with
      | .var i => (.ok (env.getD i []), f, [])
      | .ctx => (.ok ctx, f, [])
      | .constWord w => (.ok w, f, [])
      | .fail => (.failed, f, [])
      | .consBit b e₁ =>
        bindEval (evalTerm A f ctx env e₁) f (fun w r _ => (.ok (b :: w), r, []))
      | .headBit e₁ =>
        bindEval (evalTerm A f ctx env e₁) f
          (fun w r _ => (.ok (match w with | [] => [] | b :: _ => [b]), r, []))
      | .tailWord e₁ =>
        bindEval (evalTerm A f ctx env e₁) f (fun w r _ => (.ok w.tail, r, []))
      | .eqWord e₁ e₂ =>
        bindEval (evalTerm A f ctx env e₁) f fun w₁ r₁ _ =>
          bindEval (evalTerm A r₁ ctx env e₂) r₁ fun w₂ r₂ _ =>
            (.ok (if w₁ == w₂ then [true] else []), r₂, [])
      | .ite c t e' =>
        bindEval (evalTerm A f ctx env c) f fun wc rc _ =>
          if wc.isEmpty then evalTerm A rc ctx env e' else evalTerm A rc ctx env t
      | .letIn e₁ e₂ =>
        bindEval (evalTerm A f ctx env e₁) f fun w₁ r₁ _ =>
          evalTerm A r₁ ctx (w₁ :: env) e₂
      | .withCtx c e' =>
        bindEval (evalTerm A f ctx env c) f fun wc rc _ =>
          evalTerm A rc wc env e'
      | .query q =>
        bindEval (evalTerm A f ctx env q) f fun wq rq _ =>
          (.ok (if A wq then [true] else []), rq, [wq])
      | .call2 a₁ a₂ b =>
        bindEval (evalTerm A f ctx env a₁) f fun w₁ r₁ _ =>
          bindEval (evalTerm A r₁ ctx env a₂) r₁ fun w₂ r₂ _ =>
            evalTerm A r₂ ctx [w₁, w₂] b
      | .iter2 cnt i₁ i₂ s₁ s₂ =>
        bindEval (evalTerm A f ctx env cnt) f fun wc rc _ =>
          bindEval (evalTerm A rc ctx env i₁) rc fun w₁ r₁ _ =>
            bindEval (evalTerm A r₁ ctx env i₂) r₁ fun w₂ r₂ _ =>
              evalIter2 A r₂ ctx env s₁ s₂ wc.length w₁ w₂
      | .catchFail e₁ h =>
        match evalTerm A f ctx env e₁ with
        | (.ok w₁, r₁, qs₁) => (.ok w₁, r₁, qs₁)
        | (.timeout, r₁, qs₁) => (.timeout, r₁, qs₁)
        | (.failed, r₁, qs₁) =>
          let (sth, rh, qsh) := evalTerm A (min r₁ f) ctx env h
          (sth, rh, qs₁ ++ qsh)
  termination_by (fuel, 1)

  /-- Bounded two-accumulator iteration helper for `evalTerm`. -/
  def evalIter2 (A : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
      (s₁ s₂ : OracleTerm) (k : Nat) (acc1 acc2 : Word) : EvalOutcome × Nat × List Word :=
    match k with
    | 0 => (.ok acc2, fuel, [])
    | k' + 1 =>
      match fuel with
      | 0 => (.timeout, 0, [])
      | f + 1 =>
        bindEval (evalTerm A f ctx (acc1 :: acc2 :: env) s₁) f fun v₁ r₁ _ =>
          bindEval (evalTerm A r₁ ctx (acc1 :: acc2 :: env) s₂) r₁ fun v₂ r₂ _ =>
            evalIter2 A r₂ ctx env s₁ s₂ k' v₁ v₂
  termination_by (fuel, 0)
end

/-- Combined fuel invariant: remaining fuel never exceeds initial fuel, and query trace length
never exceeds consumed fuel (`fuel - rem`). -/
theorem evalTerm_and_iter_fuel_bounds (A : Oracle) :
    ∀ fuel : Nat,
      (∀ ctx env e,
        let res := evalTerm A fuel ctx env e
        res.2.1 ≤ fuel ∧ res.2.2.length ≤ fuel - res.2.1) ∧
      (∀ ctx env s₁ s₂ k acc1 acc2,
        let res := evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2
        res.2.1 ≤ fuel ∧ res.2.2.length ≤ fuel - res.2.1) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hT := fun m (hm : m < fuel) => (ih m hm).1
    have hL := fun m (hm : m < fuel) => (ih m hm).2
    have hIter : ∀ ctx env s₁ s₂ k acc1 acc2,
        let res := evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2
        res.2.1 ≤ fuel ∧ res.2.2.length ≤ fuel - res.2.1 := by
      intro ctx env s₁ s₂ k acc1 acc2
      cases k with
      | zero => simp [evalIter2]
      | succ k' =>
        cases fuel with
        | zero => simp [evalIter2]
        | succ f =>
          simp only [evalIter2]
          apply bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx _ s₁)
          intro v₁ _
          let m₁ := min (evalTerm A f ctx (acc1 :: acc2 :: env) s₁).2.1 f
          have hr₁ : m₁ ≤ f := Nat.min_le_right _ _
          apply bindEval_fuel_bounds_tight (hT m₁ (Nat.lt_succ_of_le hr₁) ctx _ s₂)
          intro v₂ _
          let m₂ := min (evalTerm A m₁ ctx (acc1 :: acc2 :: env) s₂).2.1 m₁
          have hr₂ : m₂ ≤ f := le_trans (Nat.min_le_right _ _) hr₁
          exact hL m₂ (Nat.lt_succ_of_le hr₂) ctx env s₁ s₂ k' v₁ v₂
    refine ⟨?_, hIter⟩
    intro ctx env e
    cases fuel with
    | zero => simp [evalTerm]
    | succ f =>
      cases e with
      | var i => simp [evalTerm]
      | ctx => simp [evalTerm]
      | constWord w => simp [evalTerm]
      | fail => simp [evalTerm]
      | consBit b e₁ =>
        simp only [evalTerm]
        exact bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env e₁) (fun _ _ => by simp)
      | headBit e₁ =>
        simp only [evalTerm]
        exact bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env e₁) (fun _ _ => by simp)
      | tailWord e₁ =>
        simp only [evalTerm]
        exact bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env e₁) (fun _ _ => by simp)
      | eqWord e₁ e₂ =>
        simp only [evalTerm]
        apply bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env e₁)
        intro w₁ _
        have hr₁ : min (evalTerm A f ctx env e₁).2.1 f ≤ f := Nat.min_le_right _ _
        exact bindEval_fuel_bounds_tight (hT _ (Nat.lt_succ_of_le hr₁) ctx env e₂)
          (fun _ _ => by simp)
      | ite c t e' =>
        simp only [evalTerm]
        apply bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env c)
        intro wc _
        have hrc : min (evalTerm A f ctx env c).2.1 f ≤ f := Nat.min_le_right _ _
        split_ifs
        · exact hT _ (Nat.lt_succ_of_le hrc) ctx env e'
        · exact hT _ (Nat.lt_succ_of_le hrc) ctx env t
      | letIn e₁ e₂ =>
        simp only [evalTerm]
        apply bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env e₁)
        intro w₁ _
        have hr₁ : min (evalTerm A f ctx env e₁).2.1 f ≤ f := Nat.min_le_right _ _
        exact hT _ (Nat.lt_succ_of_le hr₁) ctx (w₁ :: env) e₂
      | withCtx c e' =>
        simp only [evalTerm]
        apply bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env c)
        intro wc _
        have hrc : min (evalTerm A f ctx env c).2.1 f ≤ f := Nat.min_le_right _ _
        exact hT _ (Nat.lt_succ_of_le hrc) wc env e'
      | query q =>
        simp only [evalTerm]
        have h1 := hT f (Nat.lt_succ_self f) ctx env q
        rcases h1eq : evalTerm A f ctx env q with ⟨stq, rq, qsq⟩
        rw [h1eq] at h1; dsimp only at h1
        cases stq with
        | failed => simp only [bindEval]; omega
        | timeout => simp only [bindEval]; omega
        | ok wq => simp only [bindEval, List.length_append, List.length_singleton]; omega
      | call2 a₁ a₂ b =>
        simp only [evalTerm]
        apply bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env a₁)
        intro w₁ _
        let m₁ := min (evalTerm A f ctx env a₁).2.1 f
        have hr₁ : m₁ ≤ f := Nat.min_le_right _ _
        apply bindEval_fuel_bounds_tight (hT m₁ (Nat.lt_succ_of_le hr₁) ctx env a₂)
        intro w₂ _
        let m₂ := min (evalTerm A m₁ ctx env a₂).2.1 m₁
        have hr₂ : m₂ ≤ f := le_trans (Nat.min_le_right _ _) hr₁
        exact hT m₂ (Nat.lt_succ_of_le hr₂) ctx [w₁, w₂] b
      | iter2 cnt i₁ i₂ s₁ s₂ =>
        simp only [evalTerm]
        apply bindEval_fuel_bounds (hT f (Nat.lt_succ_self f) ctx env cnt)
        intro wc _
        let mc := min (evalTerm A f ctx env cnt).2.1 f
        have hrc : mc ≤ f := Nat.min_le_right _ _
        apply bindEval_fuel_bounds_tight (hT mc (Nat.lt_succ_of_le hrc) ctx env i₁)
        intro w₁ _
        let m₁ := min (evalTerm A mc ctx env i₁).2.1 mc
        have hr₁ : m₁ ≤ f := le_trans (Nat.min_le_right _ _) hrc
        apply bindEval_fuel_bounds_tight (hT m₁ (Nat.lt_succ_of_le hr₁) ctx env i₂)
        intro w₂ _
        let m₂ := min (evalTerm A m₁ ctx env i₂).2.1 m₁
        have hr₂ : m₂ ≤ f := le_trans (Nat.min_le_right _ _) hr₁
        exact hL m₂ (Nat.lt_succ_of_le hr₂) ctx env s₁ s₂ wc.length w₁ w₂
      | catchFail e₁ h =>
        simp only [evalTerm]
        have h1 := hT f (Nat.lt_succ_self f) ctx env e₁
        rcases h1eq : evalTerm A f ctx env e₁ with ⟨st₁, r₁, qs₁⟩
        rw [h1eq] at h1; dsimp only at h1
        cases st₁ with
        | ok w₁ => simp only; omega
        | timeout => simp only; omega
        | failed =>
          dsimp only
          rw [Nat.min_eq_left h1.1]
          have h2 := hT r₁ (Nat.lt_succ_of_le h1.1) ctx env h
          rcases h2eq : evalTerm A r₁ ctx env h with ⟨sth, rh, qsh⟩
          rw [h2eq] at h2; dsimp only at h2
          simp only [List.length_append]; omega

/-- Remaining fuel from `evalTerm` never exceeds initial fuel. -/
theorem evalTerm_rem_le (A : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
    (e : OracleTerm) : (evalTerm A fuel ctx env e).2.1 ≤ fuel :=
  (evalTerm_and_iter_fuel_bounds A fuel).1 ctx env e |>.1

/-- Number of oracle queries made by `evalTerm` never exceeds initial fuel. -/
theorem evalTerm_queries_length_le (A : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
    (e : OracleTerm) : (evalTerm A fuel ctx env e).2.2.length ≤ fuel := by
  have h := (evalTerm_and_iter_fuel_bounds A fuel).1 ctx env e; omega

/-- Remaining fuel from `evalIter2` never exceeds initial fuel. -/
theorem evalIter2_rem_le (A : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
    (s₁ s₂ : OracleTerm) (k : Nat) (acc1 acc2 : Word) :
    (evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2).2.1 ≤ fuel :=
  (evalTerm_and_iter_fuel_bounds A fuel).2 ctx env s₁ s₂ k acc1 acc2 |>.1

/-- **Trace-Agreement Locality**: if two oracles `A` and `B` agree on every word queried during
`evalTerm A fuel ctx env e`, then `evalTerm` produces the exact same outcome, remaining fuel, and
query trace under `B`. -/
theorem evalTerm_and_iter_agree_on_trace (A B : Oracle) :
    ∀ fuel : Nat,
      (∀ ctx env e,
        (∀ q ∈ (evalTerm A fuel ctx env e).2.2, A q = B q) →
        evalTerm A fuel ctx env e = evalTerm B fuel ctx env e) ∧
      (∀ ctx env s₁ s₂ k acc1 acc2,
        (∀ q ∈ (evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2).2.2, A q = B q) →
        evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2 =
          evalIter2 B fuel ctx env s₁ s₂ k acc1 acc2) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hT := fun m (hm : m < fuel) => (ih m hm).1
    have hL := fun m (hm : m < fuel) => (ih m hm).2
    have hIter : ∀ ctx env s₁ s₂ k acc1 acc2,
        (∀ q ∈ (evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2).2.2, A q = B q) →
        evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2 =
          evalIter2 B fuel ctx env s₁ s₂ k acc1 acc2 := by
      intro ctx env s₁ s₂ k acc1 acc2 hag
      cases k with
      | zero => simp [evalIter2]
      | succ k' =>
        cases fuel with
        | zero => simp [evalIter2]
        | succ f =>
          simp only [evalIter2] at hag ⊢
          apply bindEval_agree
          · intro hsub; exact hT f (Nat.lt_succ_self f) ctx _ s₁ (fun q hq => hag q (hsub q hq))
          · intro v₁ r₁ qs₁ h1eq hsub1
            have hr₁ : min r₁ f ≤ f := Nat.min_le_right _ _
            apply bindEval_agree
            · intro hsub2
              exact hT _ (Nat.lt_succ_of_le hr₁) ctx _ s₂ (fun q hq => hag q (hsub1 q (hsub2 q hq)))
            · intro v₂ r₂ qs₂ _ hsub2
              have hr₂ : min r₂ (min r₁ f) ≤ f := le_trans (Nat.min_le_right _ _) hr₁
              exact hL _ (Nat.lt_succ_of_le hr₂) ctx env s₁ s₂ k' v₁ v₂
                (fun q hq => hag q (hsub1 q (hsub2 q hq)))
    refine ⟨?_, hIter⟩
    intro ctx env e hag
    cases fuel with
    | zero => simp [evalTerm]
    | succ f =>
      cases e with
      | var i => simp [evalTerm]
      | ctx => simp [evalTerm]
      | constWord w => simp [evalTerm]
      | fail => simp [evalTerm]
      | consBit b e₁ =>
        simp only [evalTerm] at hag ⊢
        exact bindEval_agree
          (fun hsub => hT f (Nat.lt_succ_self f) ctx env e₁ (fun q hq => hag q (hsub q hq)))
          (fun _ _ _ _ _ => rfl)
      | headBit e₁ =>
        simp only [evalTerm] at hag ⊢
        exact bindEval_agree
          (fun hsub => hT f (Nat.lt_succ_self f) ctx env e₁ (fun q hq => hag q (hsub q hq)))
          (fun _ _ _ _ _ => rfl)
      | tailWord e₁ =>
        simp only [evalTerm] at hag ⊢
        exact bindEval_agree
          (fun hsub => hT f (Nat.lt_succ_self f) ctx env e₁ (fun q hq => hag q (hsub q hq)))
          (fun _ _ _ _ _ => rfl)
      | eqWord e₁ e₂ =>
        simp only [evalTerm] at hag ⊢
        apply bindEval_agree
        · intro hsub; exact hT f (Nat.lt_succ_self f) ctx env e₁ (fun q hq => hag q (hsub q hq))
        · intro w₁ r₁ _ _ hsub1
          have hr₁ : min r₁ f ≤ f := Nat.min_le_right _ _
          exact bindEval_agree
            (fun hsub2 =>
              hT _ (Nat.lt_succ_of_le hr₁) ctx env e₂ (fun q hq => hag q (hsub1 q (hsub2 q hq))))
            (fun _ _ _ _ _ => rfl)
      | ite c t e' =>
        simp only [evalTerm] at hag ⊢
        apply bindEval_agree
        · intro hsub; exact hT f (Nat.lt_succ_self f) ctx env c (fun q hq => hag q (hsub q hq))
        · intro wc rc _ _ hsub1
          have hrc : min rc f ≤ f := Nat.min_le_right _ _
          cases hE : wc.isEmpty
          · simp only [hE, Bool.false_eq_true, ite_false] at hsub1 ⊢
            exact hT _ (Nat.lt_succ_of_le hrc) ctx env t (fun q hq => hag q (hsub1 q hq))
          · simp only [hE, ite_true] at hsub1 ⊢
            exact hT _ (Nat.lt_succ_of_le hrc) ctx env e' (fun q hq => hag q (hsub1 q hq))
      | letIn e₁ e₂ =>
        simp only [evalTerm] at hag ⊢
        apply bindEval_agree
        · intro hsub; exact hT f (Nat.lt_succ_self f) ctx env e₁ (fun q hq => hag q (hsub q hq))
        · intro w₁ r₁ _ _ hsub1
          have hr₁ : min r₁ f ≤ f := Nat.min_le_right _ _
          exact hT _ (Nat.lt_succ_of_le hr₁) ctx (w₁ :: env) e₂ (fun q hq => hag q (hsub1 q hq))
      | withCtx c e' =>
        simp only [evalTerm] at hag ⊢
        apply bindEval_agree
        · intro hsub; exact hT f (Nat.lt_succ_self f) ctx env c (fun q hq => hag q (hsub q hq))
        · intro wc rc _ _ hsub1
          have hrc : min rc f ≤ f := Nat.min_le_right _ _
          exact hT _ (Nat.lt_succ_of_le hrc) wc env e' (fun q hq => hag q (hsub1 q hq))
      | query q =>
        simp only [evalTerm] at hag ⊢
        apply bindEval_agree
        · intro hsub; exact hT f (Nat.lt_succ_self f) ctx env q (fun u hu => hag u (hsub u hu))
        · intro wq rq _ _ hsub1
          have hq : A wq = B wq := hag wq (hsub1 wq (by simp))
          rw [hq]
      | call2 a₁ a₂ b =>
        simp only [evalTerm] at hag ⊢
        apply bindEval_agree
        · intro hsub; exact hT f (Nat.lt_succ_self f) ctx env a₁ (fun q hq => hag q (hsub q hq))
        · intro w₁ r₁ _ _ hsub1
          have hr₁ : min r₁ f ≤ f := Nat.min_le_right _ _
          apply bindEval_agree
          · intro hsub2
            exact hT _ (Nat.lt_succ_of_le hr₁) ctx env a₂
              (fun q hq => hag q (hsub1 q (hsub2 q hq)))
          · intro w₂ r₂ _ _ hsub2
            have hr₂ : min r₂ (min r₁ f) ≤ f := le_trans (Nat.min_le_right _ _) hr₁
            exact hT _ (Nat.lt_succ_of_le hr₂) ctx [w₁, w₂] b
              (fun q hq => hag q (hsub1 q (hsub2 q hq)))
      | iter2 cnt i₁ i₂ s₁ s₂ =>
        simp only [evalTerm] at hag ⊢
        apply bindEval_agree
        · intro hsub; exact hT f (Nat.lt_succ_self f) ctx env cnt (fun q hq => hag q (hsub q hq))
        · intro wc rc _ _ hsub1
          have hrc : min rc f ≤ f := Nat.min_le_right _ _
          apply bindEval_agree
          · intro hsub2
            exact hT _ (Nat.lt_succ_of_le hrc) ctx env i₁
              (fun q hq => hag q (hsub1 q (hsub2 q hq)))
          · intro w₁ r₁ _ _ hsub2
            have hr₁ : min r₁ (min rc f) ≤ f := le_trans (Nat.min_le_right _ _) hrc
            apply bindEval_agree
            · intro hsub3
              exact hT _ (Nat.lt_succ_of_le hr₁) ctx env i₂
                (fun q hq => hag q (hsub1 q (hsub2 q (hsub3 q hq))))
            · intro w₂ r₂ _ _ hsub3
              have hr₂ : min r₂ (min r₁ (min rc f)) ≤ f := le_trans (Nat.min_le_right _ _) hr₁
              exact hL _ (Nat.lt_succ_of_le hr₂) ctx env s₁ s₂ wc.length w₁ w₂
                (fun q hq => hag q (hsub1 q (hsub2 q (hsub3 q hq))))
      | catchFail e₁ h =>
        simp only [evalTerm] at hag ⊢
        have h1le := evalTerm_rem_le A f ctx env e₁
        rcases h1eq : evalTerm A f ctx env e₁ with ⟨st₁, r₁, qs₁⟩
        rw [h1eq] at hag h1le; dsimp only at h1le
        have h1 : evalTerm A f ctx env e₁ = evalTerm B f ctx env e₁ := by
          apply hT f (Nat.lt_succ_self f)
          rw [h1eq]; intro q hq
          cases st₁ with
          | ok _ => exact hag q hq
          | timeout => exact hag q hq
          | failed => exact hag q (List.mem_append_left _ hq)
        rw [← h1, h1eq]
        cases st₁ with
        | ok _ => rfl
        | timeout => rfl
        | failed =>
          dsimp only at hag ⊢
          rw [Nat.min_eq_left h1le] at hag ⊢
          have h2 : evalTerm A r₁ ctx env h = evalTerm B r₁ ctx env h :=
            hT r₁ (Nat.lt_succ_of_le h1le) ctx env h (fun q hq => hag q (List.mem_append_right _ hq))
          rw [← h2]

/-- Direct corollary of trace-agreement locality for `evalTerm`. -/
theorem evalTerm_agree_on_trace (A B : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
    (e : OracleTerm) (hag : ∀ q ∈ (evalTerm A fuel ctx env e).2.2, A q = B q) :
    evalTerm A fuel ctx env e = evalTerm B fuel ctx env e :=
  (evalTerm_and_iter_agree_on_trace A B fuel).1 ctx env e hag

/-- **Oracle-Free Independence**: an oracle-free `OracleTerm` makes zero oracle queries. -/
theorem evalTerm_and_iter_oracleFree (A : Oracle) :
    ∀ fuel : Nat,
      (∀ ctx env e, e.isOracleFree = true → (evalTerm A fuel ctx env e).2.2 = []) ∧
      (∀ ctx env s₁ s₂ k acc1 acc2,
        s₁.isOracleFree = true → s₂.isOracleFree = true →
        (evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2).2.2 = []) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hT := fun m (hm : m < fuel) => (ih m hm).1
    have hL := fun m (hm : m < fuel) => (ih m hm).2
    have hIter : ∀ ctx env s₁ s₂ k acc1 acc2,
        s₁.isOracleFree = true → s₂.isOracleFree = true →
        (evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2).2.2 = [] := by
      intro ctx env s₁ s₂ k acc1 acc2 hs₁ hs₂
      cases k with
      | zero => simp [evalIter2]
      | succ k' =>
        cases fuel with
        | zero => simp [evalIter2]
        | succ f =>
          simp only [evalIter2]
          apply bindEval_nil (hT f (Nat.lt_succ_self f) ctx _ s₁ hs₁)
          intro v₁ _
          let m₁ := min (evalTerm A f ctx (acc1 :: acc2 :: env) s₁).2.1 f
          have hr₁ : m₁ ≤ f := Nat.min_le_right _ _
          apply bindEval_nil (hT m₁ (Nat.lt_succ_of_le hr₁) ctx _ s₂ hs₂)
          intro v₂ _
          let m₂ := min (evalTerm A m₁ ctx (acc1 :: acc2 :: env) s₂).2.1 m₁
          have hr₂ : m₂ ≤ f := le_trans (Nat.min_le_right _ _) hr₁
          exact hL m₂ (Nat.lt_succ_of_le hr₂) ctx env s₁ s₂ k' v₁ v₂ hs₁ hs₂
    refine ⟨?_, hIter⟩
    intro ctx env e hof
    cases fuel with
    | zero => simp [evalTerm]
    | succ f =>
      cases e with
      | var _ => simp [evalTerm]
      | ctx => simp [evalTerm]
      | constWord _ => simp [evalTerm]
      | fail => simp [evalTerm]
      | query _ => simp [OracleTerm.isOracleFree] at hof
      | consBit _ e₁ =>
        simp only [evalTerm]
        exact bindEval_nil (hT f (Nat.lt_succ_self f) ctx env e₁ hof) (fun _ _ => rfl)
      | headBit e₁ =>
        simp only [evalTerm]
        exact bindEval_nil (hT f (Nat.lt_succ_self f) ctx env e₁ hof) (fun _ _ => rfl)
      | tailWord e₁ =>
        simp only [evalTerm]
        exact bindEval_nil (hT f (Nat.lt_succ_self f) ctx env e₁ hof) (fun _ _ => rfl)
      | eqWord e₁ e₂ =>
        simp only [OracleTerm.isOracleFree, Bool.and_eq_true] at hof
        simp only [evalTerm]
        apply bindEval_nil (hT f (Nat.lt_succ_self f) ctx env e₁ hof.1)
        intro _ _
        have hr₁ : min (evalTerm A f ctx env e₁).2.1 f ≤ f := Nat.min_le_right _ _
        exact bindEval_nil (hT _ (Nat.lt_succ_of_le hr₁) ctx env e₂ hof.2) (fun _ _ => rfl)
      | ite c t e' =>
        simp only [OracleTerm.isOracleFree, Bool.and_eq_true] at hof
        simp only [evalTerm]
        apply bindEval_nil (hT f (Nat.lt_succ_self f) ctx env c hof.1.1)
        intro wc _
        have hrc : min (evalTerm A f ctx env c).2.1 f ≤ f := Nat.min_le_right _ _
        split_ifs
        · exact hT _ (Nat.lt_succ_of_le hrc) ctx env e' hof.2
        · exact hT _ (Nat.lt_succ_of_le hrc) ctx env t hof.1.2
      | letIn e₁ e₂ =>
        simp only [OracleTerm.isOracleFree, Bool.and_eq_true] at hof
        simp only [evalTerm]
        apply bindEval_nil (hT f (Nat.lt_succ_self f) ctx env e₁ hof.1)
        intro w₁ _
        have hr₁ : min (evalTerm A f ctx env e₁).2.1 f ≤ f := Nat.min_le_right _ _
        exact hT _ (Nat.lt_succ_of_le hr₁) ctx (w₁ :: env) e₂ hof.2
      | withCtx c e' =>
        simp only [OracleTerm.isOracleFree, Bool.and_eq_true] at hof
        simp only [evalTerm]
        apply bindEval_nil (hT f (Nat.lt_succ_self f) ctx env c hof.1)
        intro wc _
        have hrc : min (evalTerm A f ctx env c).2.1 f ≤ f := Nat.min_le_right _ _
        exact hT _ (Nat.lt_succ_of_le hrc) wc env e' hof.2
      | call2 a₁ a₂ b =>
        simp only [OracleTerm.isOracleFree, Bool.and_eq_true] at hof
        simp only [evalTerm]
        apply bindEval_nil (hT f (Nat.lt_succ_self f) ctx env a₁ hof.1.1)
        intro w₁ _
        let m₁ := min (evalTerm A f ctx env a₁).2.1 f
        have hr₁ : m₁ ≤ f := Nat.min_le_right _ _
        apply bindEval_nil (hT m₁ (Nat.lt_succ_of_le hr₁) ctx env a₂ hof.1.2)
        intro w₂ _
        let m₂ := min (evalTerm A m₁ ctx env a₂).2.1 m₁
        have hr₂ : m₂ ≤ f := le_trans (Nat.min_le_right _ _) hr₁
        exact hT m₂ (Nat.lt_succ_of_le hr₂) ctx [w₁, w₂] b hof.2
      | iter2 cnt i₁ i₂ s₁ s₂ =>
        simp only [OracleTerm.isOracleFree, Bool.and_eq_true] at hof
        simp only [evalTerm]
        apply bindEval_nil (hT f (Nat.lt_succ_self f) ctx env cnt hof.1.1.1.1)
        intro wc _
        let mc := min (evalTerm A f ctx env cnt).2.1 f
        have hrc : mc ≤ f := Nat.min_le_right _ _
        apply bindEval_nil (hT mc (Nat.lt_succ_of_le hrc) ctx env i₁ hof.1.1.1.2)
        intro w₁ _
        let m₁ := min (evalTerm A mc ctx env i₁).2.1 mc
        have hr₁ : m₁ ≤ f := le_trans (Nat.min_le_right _ _) hrc
        apply bindEval_nil (hT m₁ (Nat.lt_succ_of_le hr₁) ctx env i₂ hof.1.1.2)
        intro w₂ _
        let m₂ := min (evalTerm A m₁ ctx env i₂).2.1 m₁
        have hr₂ : m₂ ≤ f := le_trans (Nat.min_le_right _ _) hr₁
        exact hL m₂ (Nat.lt_succ_of_le hr₂) ctx env s₁ s₂ wc.length w₁ w₂ hof.1.2 hof.2
      | catchFail e₁ h =>
        simp only [OracleTerm.isOracleFree, Bool.and_eq_true] at hof
        simp only [evalTerm]
        have h1le := evalTerm_rem_le A f ctx env e₁
        have h1q := hT f (Nat.lt_succ_self f) ctx env e₁ hof.1
        rcases h1eq : evalTerm A f ctx env e₁ with ⟨st₁, r₁, qs₁⟩
        rw [h1eq] at h1le h1q; dsimp only at h1le h1q; subst h1q
        cases st₁ with
        | ok _ => rfl
        | timeout => rfl
        | failed =>
          dsimp only
          rw [Nat.min_eq_left h1le]
          simpa using hT r₁ (Nat.lt_succ_of_le h1le) ctx env h hof.2

/-- An oracle-free `OracleTerm` evaluates identically under any two oracles `A` and `B`. -/
theorem evalTerm_oracleFree_indep (A B : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
    (e : OracleTerm) (hof : e.isOracleFree = true) :
    evalTerm A fuel ctx env e = evalTerm B fuel ctx env e := by
  apply evalTerm_agree_on_trace
  rw [(evalTerm_and_iter_oracleFree A fuel).1 ctx env e hof]
  intro q hq; cases hq

/-- **Fuel Monotonicity**: any non-timeout evaluation persists with `extra` added fuel. -/
theorem evalTerm_and_iter_fuel_add (A : Oracle) (extra : Nat) :
    ∀ fuel : Nat,
      (∀ ctx env e st r qs,
        st ≠ .timeout →
        evalTerm A fuel ctx env e = (st, r, qs) →
        evalTerm A (fuel + extra) ctx env e = (st, r + extra, qs)) ∧
      (∀ ctx env s₁ s₂ k acc1 acc2 st r qs,
        st ≠ .timeout →
        evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2 = (st, r, qs) →
        evalIter2 A (fuel + extra) ctx env s₁ s₂ k acc1 acc2 = (st, r + extra, qs)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hT := fun m (hm : m < fuel) => (ih m hm).1
    have hL := fun m (hm : m < fuel) => (ih m hm).2
    have hIter : ∀ ctx env s₁ s₂ k acc1 acc2 st r qs,
        st ≠ .timeout →
        evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2 = (st, r, qs) →
        evalIter2 A (fuel + extra) ctx env s₁ s₂ k acc1 acc2 = (st, r + extra, qs) := by
      intro ctx env s₁ s₂ k acc1 acc2 st r qs hne heq
      cases k with
      | zero =>
        simp only [evalIter2] at heq ⊢
        rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      | succ k' =>
        cases fuel with
        | zero =>
          simp only [evalIter2] at heq; rcases heq with ⟨rfl, _, _⟩; exact absurd rfl hne
        | succ f =>
          rw [Nat.succ_add]; simp only [evalIter2] at heq ⊢
          have h1le := evalTerm_rem_le A f ctx (acc1 :: acc2 :: env) s₁
          refine bindEval_fuel_add hne h1le
            (fun h1ne => hT f (Nat.lt_succ_self f) ctx _ s₁ _ _ _ h1ne rfl)
            (fun v₁ _ _ _ st₂ r₂ qs₂ h2ne h2eq => ?_) heq
          let r₁ := (evalTerm A f ctx (acc1 :: acc2 :: env) s₁).2.1
          have h2le := evalTerm_rem_le A r₁ ctx (acc1 :: acc2 :: env) s₂
          exact bindEval_fuel_add h2ne h2le
            (fun hne2 => hT r₁ (Nat.lt_succ_of_le h1le) ctx _ s₂ _ _ _ hne2 rfl)
            (fun v₂ _ _ _ st₃ r₃ qs₃ h3ne h3eq =>
              hL _ (Nat.lt_succ_of_le (le_trans h2le h1le)) ctx env s₁ s₂ k' v₁ v₂ _ _ _ h3ne h3eq)
            h2eq
    refine ⟨?_, hIter⟩
    intro ctx env e st r qs hne heq
    cases fuel with
    | zero =>
      simp only [evalTerm] at heq; rcases heq with ⟨rfl, _, _⟩; exact absurd rfl hne
    | succ f =>
      rw [Nat.succ_add]
      cases e with
      | var _ => simp only [evalTerm] at heq ⊢; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      | ctx => simp only [evalTerm] at heq ⊢; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      | constWord _ => simp only [evalTerm] at heq ⊢; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      | fail => simp only [evalTerm] at heq ⊢; rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      | consBit b e₁ =>
        simp only [evalTerm] at heq ⊢
        exact bindEval_fuel_add hne (evalTerm_rem_le A f ctx env e₁)
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env e₁ _ _ _ h1ne rfl)
          (fun _ _ _ _ _ _ _ _ h => by rcases h with ⟨rfl, rfl, rfl⟩; rfl) heq
      | headBit e₁ =>
        simp only [evalTerm] at heq ⊢
        exact bindEval_fuel_add hne (evalTerm_rem_le A f ctx env e₁)
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env e₁ _ _ _ h1ne rfl)
          (fun _ _ _ _ _ _ _ _ h => by rcases h with ⟨rfl, rfl, rfl⟩; rfl) heq
      | tailWord e₁ =>
        simp only [evalTerm] at heq ⊢
        exact bindEval_fuel_add hne (evalTerm_rem_le A f ctx env e₁)
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env e₁ _ _ _ h1ne rfl)
          (fun _ _ _ _ _ _ _ _ h => by rcases h with ⟨rfl, rfl, rfl⟩; rfl) heq
      | eqWord e₁ e₂ =>
        simp only [evalTerm] at heq ⊢
        have h1le := evalTerm_rem_le A f ctx env e₁
        refine bindEval_fuel_add hne h1le
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env e₁ _ _ _ h1ne rfl)
          (fun w₁ _ _ _ st₂ r₂ qs₂ h2ne h2eq => ?_) heq
        exact bindEval_fuel_add h2ne (evalTerm_rem_le A _ ctx env e₂)
          (fun hne2 => hT _ (Nat.lt_succ_of_le h1le) ctx env e₂ _ _ _ hne2 rfl)
          (fun _ _ _ _ _ _ _ _ h => by rcases h with ⟨rfl, rfl, rfl⟩; rfl) h2eq
      | ite c t e' =>
        simp only [evalTerm] at heq ⊢
        have h1le := evalTerm_rem_le A f ctx env c
        refine bindEval_fuel_add hne h1le
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env c _ _ _ h1ne rfl)
          (fun wc _ _ _ st₂ r₂ qs₂ h2ne h2eq => ?_) heq
        split_ifs at h2eq ⊢
        · exact hT _ (Nat.lt_succ_of_le h1le) ctx env e' _ _ _ h2ne h2eq
        · exact hT _ (Nat.lt_succ_of_le h1le) ctx env t _ _ _ h2ne h2eq
      | letIn e₁ e₂ =>
        simp only [evalTerm] at heq ⊢
        have h1le := evalTerm_rem_le A f ctx env e₁
        exact bindEval_fuel_add hne h1le
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env e₁ _ _ _ h1ne rfl)
          (fun w₁ _ _ _ st₂ r₂ qs₂ h2ne h2eq =>
            hT _ (Nat.lt_succ_of_le h1le) ctx (w₁ :: env) e₂ _ _ _ h2ne h2eq) heq
      | withCtx c e' =>
        simp only [evalTerm] at heq ⊢
        have h1le := evalTerm_rem_le A f ctx env c
        exact bindEval_fuel_add hne h1le
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env c _ _ _ h1ne rfl)
          (fun wc _ _ _ st₂ r₂ qs₂ h2ne h2eq =>
            hT _ (Nat.lt_succ_of_le h1le) wc env e' _ _ _ h2ne h2eq) heq
      | query q =>
        simp only [evalTerm] at heq ⊢
        exact bindEval_fuel_add hne (evalTerm_rem_le A f ctx env q)
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env q _ _ _ h1ne rfl)
          (fun _ _ _ _ _ _ _ _ h => by rcases h with ⟨rfl, rfl, rfl⟩; rfl) heq
      | call2 a₁ a₂ b =>
        simp only [evalTerm] at heq ⊢
        have h1le := evalTerm_rem_le A f ctx env a₁
        refine bindEval_fuel_add hne h1le
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env a₁ _ _ _ h1ne rfl)
          (fun w₁ _ _ _ st₂ r₂ qs₂ h2ne h2eq => ?_) heq
        let r₁ := (evalTerm A f ctx env a₁).2.1
        have h2le := evalTerm_rem_le A r₁ ctx env a₂
        exact bindEval_fuel_add h2ne h2le
          (fun hne2 => hT r₁ (Nat.lt_succ_of_le h1le) ctx env a₂ _ _ _ hne2 rfl)
          (fun w₂ _ _ _ st₃ r₃ qs₃ h3ne h3eq =>
            hT _ (Nat.lt_succ_of_le (le_trans h2le h1le)) ctx [w₁, w₂] b _ _ _ h3ne h3eq) h2eq
      | iter2 cnt i₁ i₂ s₁ s₂ =>
        simp only [evalTerm] at heq ⊢
        have h1le := evalTerm_rem_le A f ctx env cnt
        refine bindEval_fuel_add hne h1le
          (fun h1ne => hT f (Nat.lt_succ_self f) ctx env cnt _ _ _ h1ne rfl)
          (fun wc _ _ _ st₂ r₂ qs₂ h2ne h2eq => ?_) heq
        let rc := (evalTerm A f ctx env cnt).2.1
        have h2le := evalTerm_rem_le A rc ctx env i₁
        refine bindEval_fuel_add h2ne h2le
          (fun hne2 => hT rc (Nat.lt_succ_of_le h1le) ctx env i₁ _ _ _ hne2 rfl)
          (fun w₁ _ _ _ st₃ r₃ qs₃ h3ne h3eq => ?_) h2eq
        let r₁ := (evalTerm A rc ctx env i₁).2.1
        have h2f : r₁ ≤ f := le_trans h2le h1le
        have h3le := evalTerm_rem_le A r₁ ctx env i₂
        exact bindEval_fuel_add h3ne h3le
          (fun hne3 => hT r₁ (Nat.lt_succ_of_le h2f) ctx env i₂ _ _ _ hne3 rfl)
          (fun w₂ _ _ _ st₄ r₄ qs₄ h4ne h4eq =>
            hL _ (Nat.lt_succ_of_le (le_trans h3le h2f)) ctx env s₁ s₂ wc.length w₁ w₂
              _ _ _ h4ne h4eq) h3eq
      | catchFail e₁ h =>
        simp only [evalTerm] at heq ⊢
        have h1le := evalTerm_rem_le A f ctx env e₁
        rcases h1eq : evalTerm A f ctx env e₁ with ⟨st₁, r₁, qs₁⟩
        rw [h1eq] at heq h1le; dsimp only at h1le
        cases st₁ with
        | timeout => rcases heq with ⟨rfl, _, _⟩; exact absurd rfl hne
        | ok w₁ =>
          rw [hT f (Nat.lt_succ_self f) ctx env e₁ _ _ _ (fun h => by cases h) h1eq]
          rcases heq with ⟨rfl, rfl, rfl⟩; rfl
        | failed =>
          rw [hT f (Nat.lt_succ_self f) ctx env e₁ _ _ _ (fun h => by cases h) h1eq]
          dsimp only at heq ⊢
          rw [Nat.min_eq_left (Nat.add_le_add_right h1le extra)]
          rw [Nat.min_eq_left h1le] at heq
          rcases h2eq : evalTerm A r₁ ctx env h with ⟨sth, rh, qsh⟩
          rw [h2eq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
          rw [hT r₁ (Nat.lt_succ_of_le h1le) ctx env h _ _ _ hne h2eq]

/-- Fuel monotonicity for `evalTerm`: any non-timeout evaluation persists with any larger fuel. -/
theorem evalTerm_fuel_mono {A : Oracle} {fuel fuel' : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {st : EvalOutcome} {r : Nat} {qs : List Word}
    (hne : st ≠ .timeout) (hle : fuel ≤ fuel')
    (heq : evalTerm A fuel ctx env e = (st, r, qs)) :
    evalTerm A fuel' ctx env e = (st, r + (fuel' - fuel), qs) := by
  have h := (evalTerm_and_iter_fuel_add A (fuel' - fuel) fuel).1 ctx env e st r qs hne heq
  simpa [Nat.add_sub_of_le hle] using h

/-- **Word-Length Growth Bound**: given any uniform upper bound `B` on the input environment,
context, and term constants, every output word and queried word produced by `evalTerm` has length
at most `B + (fuel - rem)`. -/
theorem evalTerm_and_iter_word_len_bound (A : Oracle) :
    ∀ fuel : Nat,
      (∀ ctx env e B,
        maxEnvLen env ≤ B → ctx.length ≤ B → maxConstLen e ≤ B →
        let res := evalTerm A fuel ctx env e
        (∀ w, res.1 = .ok w → w.length ≤ B + (fuel - res.2.1)) ∧
        (∀ q ∈ res.2.2, q.length ≤ B + (fuel - res.2.1))) ∧
      (∀ ctx env s₁ s₂ k acc1 acc2 B,
        acc1.length ≤ B → acc2.length ≤ B → maxEnvLen env ≤ B →
        ctx.length ≤ B → maxConstLen s₁ ≤ B → maxConstLen s₂ ≤ B →
        let res := evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2
        (∀ w, res.1 = .ok w → w.length ≤ B + (fuel - res.2.1)) ∧
        (∀ q ∈ res.2.2, q.length ≤ B + (fuel - res.2.1))) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hT := fun m (hm : m < fuel) => (ih m hm).1
    have hL := fun m (hm : m < fuel) => (ih m hm).2
    have hIter : ∀ ctx env s₁ s₂ k acc1 acc2 B,
        acc1.length ≤ B → acc2.length ≤ B → maxEnvLen env ≤ B →
        ctx.length ≤ B → maxConstLen s₁ ≤ B → maxConstLen s₂ ≤ B →
        let res := evalIter2 A fuel ctx env s₁ s₂ k acc1 acc2
        (∀ w, res.1 = .ok w → w.length ≤ B + (fuel - res.2.1)) ∧
        (∀ q ∈ res.2.2, q.length ≤ B + (fuel - res.2.1)) := by
      intro ctx env s₁ s₂ k acc1 acc2 B ha1 ha2 henv hctx hs1 hs2
      cases k with
      | zero =>
        simp only [evalIter2, EvalOutcome.ok.injEq, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true]
        intro w hw; subst hw; omega
      | succ k' =>
        cases fuel with
        | zero => simp [evalIter2]
        | succ f =>
          simp only [evalIter2]
          have henv' : maxEnvLen (acc1 :: acc2 :: env) ≤ B := by
            simp only [maxEnvLen, Nat.max_le]; exact ⟨ha1, ha2, henv⟩
          have h1le := evalTerm_rem_le A f ctx (acc1 :: acc2 :: env) s₁
          have h1 := hT f (Nat.lt_succ_self f) ctx (acc1 :: acc2 :: env) s₁ B henv' hctx hs1
          apply bindEval_word_len h1le h1
          intro v₁ hv₁ hr₁
          let m₁ := min (evalTerm A f ctx (acc1 :: acc2 :: env) s₁).2.1 f
          have hm₁ : m₁ = (evalTerm A f ctx (acc1 :: acc2 :: env) s₁).2.1 := Nat.min_eq_left h1le
          let B₁ := B + (f - (evalTerm A f ctx (acc1 :: acc2 :: env) s₁).2.1)
          have hB₁ : B ≤ B₁ := Nat.le_add_right _ _
          have hv₁B : v₁.length ≤ B₁ := h1.1 v₁ hv₁
          have h2le := evalTerm_rem_le A m₁ ctx (acc1 :: acc2 :: env) s₂
          have h2 := hT m₁ (Nat.lt_succ_of_le hr₁) ctx (acc1 :: acc2 :: env) s₂ B₁
            (le_trans henv' hB₁) (le_trans hctx hB₁) (le_trans hs2 hB₁)
          exact bindEval_word_len_tight h2le h2.1 h2.2 (fun v₂ hv₂ hr₂ => by
            let m₂ := min (evalTerm A m₁ ctx (acc1 :: acc2 :: env) s₂).2.1 m₁
            let B₂ := B₁ + (m₁ - (evalTerm A m₁ ctx (acc1 :: acc2 :: env) s₂).2.1)
            have hB₂ : B₁ ≤ B₂ := Nat.le_add_right _ _
            have h3le := evalIter2_rem_le A m₂ ctx env s₁ s₂ k' v₁ v₂
            have h3 := hL m₂ (Nat.lt_succ_of_le (le_trans hr₂ hr₁)) ctx env s₁ s₂ k' v₁ v₂ B₂
              (le_trans hv₁B hB₂) (h2.1 v₂ hv₂) (le_trans henv (le_trans hB₁ hB₂))
              (le_trans hctx (le_trans hB₁ hB₂)) (le_trans hs1 (le_trans hB₁ hB₂))
              (le_trans hs2 (le_trans hB₁ hB₂))
            exact ⟨h3le, h3.1, h3.2⟩)
    refine ⟨?_, hIter⟩
    intro ctx env e B henv hctx hmc
    cases fuel with
    | zero => simp [evalTerm]
    | succ f =>
      have h1B : 1 ≤ B := le_trans (one_le_maxConstLen e) hmc
      cases e with
      | var i =>
        simp only [evalTerm, EvalOutcome.ok.injEq, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true]
        intro w hw; subst hw; exact le_trans (getD_length_le_maxEnvLen env i) (by omega)
      | ctx =>
        simp only [evalTerm, EvalOutcome.ok.injEq, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true]
        intro w hw; subst hw; omega
      | constWord u =>
        simp only [maxConstLen, Nat.max_le] at hmc
        simp only [evalTerm, EvalOutcome.ok.injEq, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true]
        intro w hw; subst hw; omega
      | fail => simp [evalTerm]
      | consBit b e₁ =>
        simp only [evalTerm]; simp only [maxConstLen] at hmc
        have h1le := evalTerm_rem_le A f ctx env e₁
        have h1 := hT f (Nat.lt_succ_self f) ctx env e₁ B henv hctx hmc
        rcases h1eq : evalTerm A f ctx env e₁ with ⟨st₁, r₁, qs₁⟩
        rw [h1eq] at h1 h1le; dsimp only at h1 h1le
        cases st₁ with
        | failed =>
          simp only [bindEval]
          exact ⟨(fun _ h => by cases h), fun q hq => by have := h1.2 q hq; omega⟩
        | timeout =>
          simp only [bindEval]
          exact ⟨(fun _ h => by cases h), fun q hq => by have := h1.2 q hq; omega⟩
        | ok w₁ =>
          simp only [bindEval, Nat.min_eq_left h1le, List.append_nil]
          refine ⟨fun w hw => ?_, fun q hq => by have := h1.2 q hq; omega⟩
          cases hw; have := h1.1 w₁ rfl; simp only [List.length_cons]; omega
      | headBit e₁ =>
        simp only [evalTerm]; simp only [maxConstLen] at hmc
        have h1le := evalTerm_rem_le A f ctx env e₁
        have h1 := hT f (Nat.lt_succ_self f) ctx env e₁ B henv hctx hmc
        exact bindEval_word_len h1le h1 (fun w _ _ =>
          ⟨le_rfl, fun u hu => by cases hu; cases w with | nil => simp | cons _ _ => simp; omega,
            fun _ h => by cases h⟩)
      | tailWord e₁ =>
        simp only [evalTerm]; simp only [maxConstLen] at hmc
        have h1le := evalTerm_rem_le A f ctx env e₁
        have h1 := hT f (Nat.lt_succ_self f) ctx env e₁ B henv hctx hmc
        exact bindEval_word_len h1le h1 (fun w hw _ =>
          ⟨le_rfl, fun u hu => by cases hu; have := h1.1 w hw; simp; omega, fun _ h => by cases h⟩)
      | eqWord e₁ e₂ =>
        simp only [evalTerm]; simp only [maxConstLen, Nat.max_le] at hmc
        have h1le := evalTerm_rem_le A f ctx env e₁
        have h1 := hT f (Nat.lt_succ_self f) ctx env e₁ B henv hctx hmc.1
        apply bindEval_word_len h1le h1
        intro w₁ _ hr₁
        let m₁ := min (evalTerm A f ctx env e₁).2.1 f
        let B₁ := B + (f - (evalTerm A f ctx env e₁).2.1)
        have hB₁ : B ≤ B₁ := Nat.le_add_right _ _
        have h2le := evalTerm_rem_le A m₁ ctx env e₂
        have h2 := hT m₁ (Nat.lt_succ_of_le hr₁) ctx env e₂ B₁
          (le_trans henv hB₁) (le_trans hctx hB₁) (le_trans hmc.2 hB₁)
        exact bindEval_word_len_tight h2le h2.1 h2.2 (fun w₂ _ _ =>
          ⟨le_rfl, fun u hu => by
            have hu' : u = (if w₁ == w₂ then [true] else []) := by cases hu; rfl
            rw [hu']; cases (w₁ == w₂) with | false => simp | true => simp; omega,
          fun _ h => by cases h⟩)
      | ite c t e' =>
        simp only [evalTerm]; simp only [maxConstLen, Nat.max_le] at hmc
        have h1le := evalTerm_rem_le A f ctx env c
        have h1 := hT f (Nat.lt_succ_self f) ctx env c B henv hctx hmc.1
        apply bindEval_word_len h1le h1
        intro wc _ hrc
        let mc := min (evalTerm A f ctx env c).2.1 f
        let B₁ := B + (f - (evalTerm A f ctx env c).2.1)
        have hB₁ : B ≤ B₁ := Nat.le_add_right _ _
        split_ifs
        · have h2le := evalTerm_rem_le A mc ctx env e'
          have h2 := hT mc (Nat.lt_succ_of_le hrc) ctx env e' B₁
            (le_trans henv hB₁) (le_trans hctx hB₁) (le_trans hmc.2.2 hB₁)
          exact ⟨h2le, h2.1, h2.2⟩
        · have h2le := evalTerm_rem_le A mc ctx env t
          have h2 := hT mc (Nat.lt_succ_of_le hrc) ctx env t B₁
            (le_trans henv hB₁) (le_trans hctx hB₁) (le_trans hmc.2.1 hB₁)
          exact ⟨h2le, h2.1, h2.2⟩
      | letIn e₁ e₂ =>
        simp only [evalTerm]; simp only [maxConstLen, Nat.max_le] at hmc
        have h1le := evalTerm_rem_le A f ctx env e₁
        have h1 := hT f (Nat.lt_succ_self f) ctx env e₁ B henv hctx hmc.1
        apply bindEval_word_len h1le h1
        intro w₁ hw₁ hr₁
        let m₁ := min (evalTerm A f ctx env e₁).2.1 f
        let B₁ := B + (f - (evalTerm A f ctx env e₁).2.1)
        have hB₁ : B ≤ B₁ := Nat.le_add_right _ _
        have henv₁ : maxEnvLen (w₁ :: env) ≤ B₁ := by
          simp only [maxEnvLen, Nat.max_le]; exact ⟨h1.1 w₁ hw₁, le_trans henv hB₁⟩
        have h2le := evalTerm_rem_le A m₁ ctx (w₁ :: env) e₂
        have h2 := hT m₁ (Nat.lt_succ_of_le hr₁) ctx (w₁ :: env) e₂ B₁
          henv₁ (le_trans hctx hB₁) (le_trans hmc.2 hB₁)
        exact ⟨h2le, h2.1, h2.2⟩
      | withCtx c e' =>
        simp only [evalTerm]; simp only [maxConstLen, Nat.max_le] at hmc
        have h1le := evalTerm_rem_le A f ctx env c
        have h1 := hT f (Nat.lt_succ_self f) ctx env c B henv hctx hmc.1
        apply bindEval_word_len h1le h1
        intro wc hwc hrc
        let mc := min (evalTerm A f ctx env c).2.1 f
        let B₁ := B + (f - (evalTerm A f ctx env c).2.1)
        have hB₁ : B ≤ B₁ := Nat.le_add_right _ _
        have h2le := evalTerm_rem_le A mc wc env e'
        have h2 := hT mc (Nat.lt_succ_of_le hrc) wc env e' B₁
          (le_trans henv hB₁) (h1.1 wc hwc) (le_trans hmc.2 hB₁)
        exact ⟨h2le, h2.1, h2.2⟩
      | query q =>
        simp only [evalTerm]; simp only [maxConstLen] at hmc
        have h1le := evalTerm_rem_le A f ctx env q
        have h1 := hT f (Nat.lt_succ_self f) ctx env q B henv hctx hmc
        exact bindEval_word_len h1le h1 (fun wq hwq _ =>
          ⟨le_rfl,
            fun u hu => by
              have hu' : u = (if A wq = true then [true] else []) := by cases hu; rfl
              rw [hu']; cases A wq with | false => simp | true => simp; omega,
            fun u hu => by
              simp only [List.mem_singleton] at hu; rw [hu]
              have := h1.1 wq hwq; omega⟩)
      | call2 a₁ a₂ b =>
        simp only [evalTerm]; simp only [maxConstLen, Nat.max_le] at hmc
        have h1le := evalTerm_rem_le A f ctx env a₁
        have h1 := hT f (Nat.lt_succ_self f) ctx env a₁ B henv hctx hmc.1
        apply bindEval_word_len h1le h1
        intro w₁ hw₁ hr₁
        let m₁ := min (evalTerm A f ctx env a₁).2.1 f
        let B₁ := B + (f - (evalTerm A f ctx env a₁).2.1)
        have hB₁ : B ≤ B₁ := Nat.le_add_right _ _
        have h2le := evalTerm_rem_le A m₁ ctx env a₂
        have h2 := hT m₁ (Nat.lt_succ_of_le hr₁) ctx env a₂ B₁
          (le_trans henv hB₁) (le_trans hctx hB₁) (le_trans hmc.2.1 hB₁)
        exact bindEval_word_len_tight h2le h2.1 h2.2 (fun w₂ hw₂ hr₂ => by
          let m₂ := min (evalTerm A m₁ ctx env a₂).2.1 m₁
          let B₂ := B₁ + (m₁ - (evalTerm A m₁ ctx env a₂).2.1)
          have hB₂ : B₁ ≤ B₂ := Nat.le_add_right _ _
          have henv₂ : maxEnvLen [w₁, w₂] ≤ B₂ := by
            simp only [maxEnvLen, Nat.max_le]; exact ⟨le_trans (h1.1 w₁ hw₁) hB₂, h2.1 w₂ hw₂, Nat.zero_le _⟩
          have h3le := evalTerm_rem_le A m₂ ctx [w₁, w₂] b
          have h3 := hT m₂ (Nat.lt_succ_of_le (le_trans hr₂ hr₁)) ctx [w₁, w₂] b B₂
            henv₂ (le_trans hctx (le_trans hB₁ hB₂)) (le_trans hmc.2.2 (le_trans hB₁ hB₂))
          exact ⟨h3le, h3.1, h3.2⟩)
      | iter2 cnt i₁ i₂ s₁ s₂ =>
        simp only [evalTerm]; simp only [maxConstLen, Nat.max_le] at hmc
        have h1le := evalTerm_rem_le A f ctx env cnt
        have h1 := hT f (Nat.lt_succ_self f) ctx env cnt B henv hctx hmc.1
        apply bindEval_word_len h1le h1
        intro wc _ hrc
        let mc := min (evalTerm A f ctx env cnt).2.1 f
        let B₁ := B + (f - (evalTerm A f ctx env cnt).2.1)
        have hB₁ : B ≤ B₁ := Nat.le_add_right _ _
        have h2le := evalTerm_rem_le A mc ctx env i₁
        have h2 := hT mc (Nat.lt_succ_of_le hrc) ctx env i₁ B₁
          (le_trans henv hB₁) (le_trans hctx hB₁) (le_trans hmc.2.1.1 hB₁)
        apply bindEval_word_len_tight h2le h2.1 h2.2
        intro w₁ hw₁ hr₁
        let m₁ := min (evalTerm A mc ctx env i₁).2.1 mc
        let B₂ := B₁ + (mc - (evalTerm A mc ctx env i₁).2.1)
        have hB₂ : B₁ ≤ B₂ := Nat.le_add_right _ _
        have h3le := evalTerm_rem_le A m₁ ctx env i₂
        have h3 := hT m₁ (Nat.lt_succ_of_le (le_trans hr₁ hrc)) ctx env i₂ B₂
          (le_trans henv (le_trans hB₁ hB₂)) (le_trans hctx (le_trans hB₁ hB₂))
          (le_trans hmc.2.1.2 (le_trans hB₁ hB₂))
        exact bindEval_word_len_tight h3le h3.1 h3.2 (fun w₂ hw₂ hr₂ => by
          let m₂ := min (evalTerm A m₁ ctx env i₂).2.1 m₁
          let B₃ := B₂ + (m₁ - (evalTerm A m₁ ctx env i₂).2.1)
          have hB₃ : B₂ ≤ B₃ := Nat.le_add_right _ _
          have hB03 : B ≤ B₃ := le_trans hB₁ (le_trans hB₂ hB₃)
          have h4le := evalIter2_rem_le A m₂ ctx env s₁ s₂ wc.length w₁ w₂
          have h4 := hL m₂ (Nat.lt_succ_of_le (le_trans hr₂ (le_trans hr₁ hrc)))
            ctx env s₁ s₂ wc.length w₁ w₂ B₃
            (le_trans (h2.1 w₁ hw₁) hB₃) (h3.1 w₂ hw₂) (le_trans henv hB03)
            (le_trans hctx hB03) (le_trans hmc.2.2.1 hB03) (le_trans hmc.2.2.2 hB03)
          exact ⟨h4le, h4.1, h4.2⟩)
      | catchFail e₁ h =>
        simp only [evalTerm]; simp only [maxConstLen, Nat.max_le] at hmc
        have h1le := evalTerm_rem_le A f ctx env e₁
        have h1 := hT f (Nat.lt_succ_self f) ctx env e₁ B henv hctx hmc.1
        rcases h1eq : evalTerm A f ctx env e₁ with ⟨st₁, r₁, qs₁⟩
        rw [h1eq] at h1 h1le; dsimp only at h1 h1le
        cases st₁ with
        | ok w₁ =>
          dsimp only
          exact ⟨fun w hw => by cases hw; have := h1.1 w₁ rfl; omega,
            fun q hq => by have := h1.2 q hq; omega⟩
        | timeout =>
          dsimp only
          exact ⟨(fun _ h => by cases h), fun q hq => by have := h1.2 q hq; omega⟩
        | failed =>
          dsimp only
          rw [Nat.min_eq_left h1le]
          have h2le := evalTerm_rem_le A r₁ ctx env h
          have h2 := hT r₁ (Nat.lt_succ_of_le h1le) ctx env h B henv hctx hmc.2
          rcases h2eq : evalTerm A r₁ ctx env h with ⟨sth, rh, qsh⟩
          rw [h2eq] at h2 h2le; dsimp only at h2 h2le
          refine ⟨fun w hw => ?_, fun q hq => ?_⟩
          · dsimp only at hw ⊢; have := h2.1 w hw; omega
          · dsimp only at hq ⊢
            rcases List.mem_append.mp hq with hq1 | hq2
            · have := h1.2 q hq1; omega
            · have := h2.2 q hq2; omega

/-- Every word queried during `evalTerm A fuel ctx env e` has length bounded linearly by `fuel`. -/
theorem evalTerm_query_word_length_le (A : Oracle) (fuel : Nat) (ctx : Word) (env : List Word)
    (e : OracleTerm) {q : Word} (hq : q ∈ (evalTerm A fuel ctx env e).2.2) :
    q.length ≤ max (maxEnvLen env) (max ctx.length (maxConstLen e)) + fuel := by
  have h := (evalTerm_and_iter_word_len_bound A fuel).1 ctx env e
    (max (maxEnvLen env) (max ctx.length (maxConstLen e)))
    (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _)) |>.2 q hq
  omega

/-- Compositional cost predicate: `RunsWithin A cost ctx env e st qs` means `e` evaluates to
non-timeout outcome `st` with query trace `qs` using at most `cost` units of fuel. -/
def RunsWithin (A : Oracle) (cost : Nat) (ctx : Word) (env : List Word)
    (e : OracleTerm) (st : EvalOutcome) (qs : List Word) : Prop :=
  st ≠ .timeout ∧ ∃ r : Nat, evalTerm A cost ctx env e = (st, r, qs)

/-- Monotonicity of `RunsWithin` in the cost upper bound. -/
theorem RunsWithin.mono {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {st : EvalOutcome} {qs : List Word}
    (h : RunsWithin A c₁ ctx env e st qs) (hle : c₁ ≤ c₂) :
    RunsWithin A c₂ ctx env e st qs := by
  rcases h with ⟨hne, r, heq⟩
  exact ⟨hne, r + (c₂ - c₁), evalTerm_fuel_mono hne hle heq⟩

/-- Exact evaluation witness extracted from `RunsWithin` at any `fuel ≥ cost`. -/
theorem RunsWithin.eval_ge {A : Oracle} {cost fuel : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {st : EvalOutcome} {qs : List Word}
    (h : RunsWithin A cost ctx env e st qs) (hle : cost ≤ fuel) :
    ∃ r : Nat, fuel - cost ≤ r ∧ r ≤ fuel ∧ evalTerm A fuel ctx env e = (st, r, qs) := by
  rcases h with ⟨hne, r₀, heq⟩
  refine ⟨r₀ + (fuel - cost), by omega, ?_, evalTerm_fuel_mono hne hle heq⟩
  have hr₀ := evalTerm_rem_le A cost ctx env e
  rw [heq] at hr₀; dsimp only at hr₀; omega

/-- `RunsWithin` rule for `OracleTerm.var`. -/
theorem runsWithin_var (A : Oracle) (ctx : Word) (env : List Word) (i : Nat) :
    RunsWithin A 1 ctx env (.var i) (.ok (env.getD i [])) [] :=
  ⟨ok_ne_timeout _, 0, by simp [evalTerm]⟩

/-- `RunsWithin` rule for `OracleTerm.ctx`. -/
theorem runsWithin_ctx (A : Oracle) (ctx : Word) (env : List Word) :
    RunsWithin A 1 ctx env .ctx (.ok ctx) [] :=
  ⟨ok_ne_timeout _, 0, by simp [evalTerm]⟩

/-- `RunsWithin` rule for `OracleTerm.constWord`. -/
theorem runsWithin_constWord (A : Oracle) (ctx : Word) (env : List Word) (w : Word) :
    RunsWithin A 1 ctx env (.constWord w) (.ok w) [] :=
  ⟨ok_ne_timeout _, 0, by simp [evalTerm]⟩

/-- `RunsWithin` rule for `OracleTerm.fail`. -/
theorem runsWithin_fail (A : Oracle) (ctx : Word) (env : List Word) :
    RunsWithin A 1 ctx env .fail .failed [] :=
  ⟨failed_ne_timeout, 0, by simp [evalTerm]⟩

/-- `RunsWithin` rule for `OracleTerm.consBit`. -/
theorem runsWithin_consBit {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {w : Word} {qs : List Word} (b : Bool)
    (h : RunsWithin A c ctx env e (.ok w) qs) :
    RunsWithin A (c + 1) ctx env (.consBit b e) (.ok (b :: w)) qs := by
  rcases h with ⟨_, r, heq⟩
  have hr := evalTerm_rem_le A c ctx env e; rw [heq] at hr; dsimp only at hr
  exact ⟨ok_ne_timeout _, r, by simp [evalTerm, bindEval, heq, Nat.min_eq_left hr]⟩

/-- `RunsWithin` rule for `OracleTerm.headBit`. -/
theorem runsWithin_headBit {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {w : Word} {qs : List Word}
    (h : RunsWithin A c ctx env e (.ok w) qs) :
    RunsWithin A (c + 1) ctx env (.headBit e)
      (.ok (match w with | [] => [] | b :: _ => [b])) qs := by
  rcases h with ⟨_, r, heq⟩
  have hr := evalTerm_rem_le A c ctx env e; rw [heq] at hr; dsimp only at hr
  cases w with
  | nil => exact ⟨ok_ne_timeout _, r, by simp [evalTerm, bindEval, heq, Nat.min_eq_left hr]⟩
  | cons b bs => exact ⟨ok_ne_timeout _, r, by simp [evalTerm, bindEval, heq, Nat.min_eq_left hr]⟩

/-- `RunsWithin` rule for `OracleTerm.tailWord`. -/
theorem runsWithin_tailWord {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e : OracleTerm} {w : Word} {qs : List Word}
    (h : RunsWithin A c ctx env e (.ok w) qs) :
    RunsWithin A (c + 1) ctx env (.tailWord e) (.ok w.tail) qs := by
  rcases h with ⟨_, r, heq⟩
  have hr := evalTerm_rem_le A c ctx env e; rw [heq] at hr; dsimp only at hr
  exact ⟨ok_ne_timeout _, r, by simp [evalTerm, bindEval, heq, Nat.min_eq_left hr]⟩

/-- `RunsWithin` rule for `OracleTerm.eqWord`. -/
theorem runsWithin_eqWord {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {e₁ e₂ : OracleTerm} {w₁ w₂ : Word} {qs₁ qs₂ : List Word}
    (h₁ : RunsWithin A c₁ ctx env e₁ (.ok w₁) qs₁)
    (h₂ : RunsWithin A c₂ ctx env e₂ (.ok w₂) qs₂) :
    RunsWithin A (c₁ + c₂ + 1) ctx env (.eqWord e₁ e₂)
      (.ok (if w₁ == w₂ then [true] else [])) (qs₁ ++ qs₂) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := h₁.eval_ge (Nat.le_add_right c₁ c₂)
  obtain ⟨r₂, _, hr₂le, heq₂⟩ := h₂.eval_ge (by omega : c₂ ≤ r₁)
  exact ⟨ok_ne_timeout _, r₂, by
    simp [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le]⟩

/-- `RunsWithin` rule for `OracleTerm.ite`. -/
theorem runsWithin_ite {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {c t e : OracleTerm} {wc : Word} {st : EvalOutcome} {qs₁ qs₂ : List Word}
    (hc : RunsWithin A c₁ ctx env c (.ok wc) qs₁)
    (hb : RunsWithin A c₂ ctx env (if wc.isEmpty then e else t) st qs₂) :
    RunsWithin A (c₁ + c₂ + 1) ctx env (.ite c t e) st (qs₁ ++ qs₂) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hc.eval_ge (Nat.le_add_right c₁ c₂)
  obtain ⟨r₂, _, _, heq₂⟩ := hb.eval_ge (by omega : c₂ ≤ r₁)
  refine ⟨hb.1, r₂, ?_⟩
  cases hE : wc.isEmpty
  · simp only [hE, Bool.false_eq_true, ite_false] at heq₂
    simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, hE, Bool.false_eq_true, ite_false,
      heq₂]
  · simp only [hE, ite_true] at heq₂
    simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, hE, ite_true, heq₂]

/-- `RunsWithin` rule for `OracleTerm.letIn`. -/
theorem runsWithin_letIn {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {e₁ e₂ : OracleTerm} {w₁ : Word} {st : EvalOutcome} {qs₁ qs₂ : List Word}
    (h₁ : RunsWithin A c₁ ctx env e₁ (.ok w₁) qs₁)
    (h₂ : RunsWithin A c₂ ctx (w₁ :: env) e₂ st qs₂) :
    RunsWithin A (c₁ + c₂ + 1) ctx env (.letIn e₁ e₂) st (qs₁ ++ qs₂) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := h₁.eval_ge (Nat.le_add_right c₁ c₂)
  obtain ⟨r₂, _, _, heq₂⟩ := h₂.eval_ge (by omega : c₂ ≤ r₁)
  exact ⟨h₂.1, r₂, by simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂]⟩

/-- `RunsWithin` rule for `OracleTerm.withCtx`. -/
theorem runsWithin_withCtx {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {c e : OracleTerm} {wc : Word} {st : EvalOutcome} {qs₁ qs₂ : List Word}
    (h₁ : RunsWithin A c₁ ctx env c (.ok wc) qs₁)
    (h₂ : RunsWithin A c₂ wc env e st qs₂) :
    RunsWithin A (c₁ + c₂ + 1) ctx env (.withCtx c e) st (qs₁ ++ qs₂) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := h₁.eval_ge (Nat.le_add_right c₁ c₂)
  obtain ⟨r₂, _, _, heq₂⟩ := h₂.eval_ge (by omega : c₂ ≤ r₁)
  exact ⟨h₂.1, r₂, by simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂]⟩

/-- `RunsWithin` rule for `OracleTerm.query`. -/
theorem runsWithin_query {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {q : OracleTerm} {wq : Word} {qs : List Word}
    (h : RunsWithin A c ctx env q (.ok wq) qs) :
    RunsWithin A (c + 1) ctx env (.query q) (.ok (if A wq then [true] else [])) (qs ++ [wq]) := by
  rcases h with ⟨_, r, heq⟩
  have hr := evalTerm_rem_le A c ctx env q; rw [heq] at hr; dsimp only at hr
  exact ⟨ok_ne_timeout _, r, by simp [evalTerm, bindEval, heq, Nat.min_eq_left hr]⟩

/-- `RunsWithin` rule for `OracleTerm.call2`. -/
theorem runsWithin_call2 {A : Oracle} {c₁ c₂ c₃ : Nat} {ctx : Word} {env : List Word}
    {a₁ a₂ b : OracleTerm} {w₁ w₂ : Word} {st : EvalOutcome} {qs₁ qs₂ qs₃ : List Word}
    (h₁ : RunsWithin A c₁ ctx env a₁ (.ok w₁) qs₁)
    (h₂ : RunsWithin A c₂ ctx env a₂ (.ok w₂) qs₂)
    (h₃ : RunsWithin A c₃ ctx [w₁, w₂] b st qs₃) :
    RunsWithin A (c₁ + c₂ + c₃ + 1) ctx env (.call2 a₁ a₂ b) st (qs₁ ++ (qs₂ ++ qs₃)) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := h₁.eval_ge (by omega : c₁ ≤ c₁ + c₂ + c₃)
  obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := h₂.eval_ge (by omega : c₂ ≤ r₁)
  obtain ⟨r₃, _, _, heq₃⟩ := h₃.eval_ge (by omega : c₃ ≤ r₂)
  exact ⟨h₃.1, r₃, by
    simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le, heq₃]⟩

/-- `RunsWithin` rule for `OracleTerm.call1`. -/
theorem runsWithin_call1 {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {a b : OracleTerm} {wa : Word} {st : EvalOutcome} {qs₁ qs₂ : List Word}
    (h₁ : RunsWithin A c₁ ctx env a (.ok wa) qs₁)
    (h₂ : RunsWithin A c₂ ctx [wa, []] b st qs₂) :
    RunsWithin A (c₁ + 1 + c₂ + 1) ctx env (.call1 a b) st (qs₁ ++ qs₂) := by
  simpa [OracleTerm.call1] using runsWithin_call2 h₁ (runsWithin_constWord A ctx env []) h₂

/-- `RunsWithin` rule for `OracleTerm.catchFail` on normal success. -/
theorem runsWithin_catchFail_ok {A : Oracle} {c : Nat} {ctx : Word} {env : List Word}
    {e h : OracleTerm} {w : Word} {qs : List Word}
    (he : RunsWithin A c ctx env e (.ok w) qs) :
    RunsWithin A (c + 1) ctx env (.catchFail e h) (.ok w) qs := by
  rcases he with ⟨_, r, heq⟩
  exact ⟨ok_ne_timeout _, r, by simp [evalTerm, heq]⟩

/-- `RunsWithin` rule for `OracleTerm.catchFail` on explicit abort. -/
theorem runsWithin_catchFail_failed {A : Oracle} {c₁ c₂ : Nat} {ctx : Word} {env : List Word}
    {e h : OracleTerm} {st : EvalOutcome} {qs₁ qs₂ : List Word}
    (he : RunsWithin A c₁ ctx env e .failed qs₁)
    (hh : RunsWithin A c₂ ctx env h st qs₂) :
    RunsWithin A (c₁ + c₂ + 1) ctx env (.catchFail e h) st (qs₁ ++ qs₂) := by
  obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := he.eval_ge (Nat.le_add_right c₁ c₂)
  obtain ⟨r₂, _, _, heq₂⟩ := hh.eval_ge (by omega : c₂ ≤ r₁)
  exact ⟨hh.1, r₂, by simp only [evalTerm, heq₁, Nat.min_eq_left hr₁le, heq₂]⟩

/-- Explicit Gödel encoding `OracleTerm → ℕ` proving countability of syntactic oracle terms. -/
def encodeTerm : OracleTerm → Nat
  | .ctx => 0
  | .fail => 1
  | .var i => 16 * i + 2
  | .constWord w => 16 * wordToNat w + 3
  | .consBit b e => 16 * Nat.pair (if b then 1 else 0) (encodeTerm e) + 4
  | .headBit e => 16 * encodeTerm e + 5
  | .tailWord e => 16 * encodeTerm e + 6
  | .eqWord e₁ e₂ => 16 * Nat.pair (encodeTerm e₁) (encodeTerm e₂) + 7
  | .ite c t e => 16 * Nat.pair (encodeTerm c) (Nat.pair (encodeTerm t) (encodeTerm e)) + 8
  | .letIn e₁ e₂ => 16 * Nat.pair (encodeTerm e₁) (encodeTerm e₂) + 9
  | .withCtx c e => 16 * Nat.pair (encodeTerm c) (encodeTerm e) + 10
  | .query q => 16 * encodeTerm q + 11
  | .call2 a₁ a₂ b =>
    16 * Nat.pair (encodeTerm a₁) (Nat.pair (encodeTerm a₂) (encodeTerm b)) + 12
  | .iter2 c i₁ i₂ s₁ s₂ =>
    16 * Nat.pair (encodeTerm c)
      (Nat.pair (Nat.pair (encodeTerm i₁) (encodeTerm i₂))
        (Nat.pair (encodeTerm s₁) (encodeTerm s₂))) + 13
  | .catchFail e h => 16 * Nat.pair (encodeTerm e) (encodeTerm h) + 14

/-- Structurally recursive fuel-bounded Gödel decoder helper for `encodeTerm`. -/
def decodeTermAux : Nat → Nat → OracleTerm
  | 0, _ => .fail
  | fuel + 1, n =>
    let p := n / 16
    match n % 16 with
    | 0 => .ctx
    | 1 => .fail
    | 2 => .var p
    | 3 => .constWord (natToWord p)
    | 4 => .consBit ((Nat.unpair p).1 == 1) (decodeTermAux fuel (Nat.unpair p).2)
    | 5 => .headBit (decodeTermAux fuel p)
    | 6 => .tailWord (decodeTermAux fuel p)
    | 7 => .eqWord (decodeTermAux fuel (Nat.unpair p).1) (decodeTermAux fuel (Nat.unpair p).2)
    | 8 =>
      let q := (Nat.unpair p).2
      .ite (decodeTermAux fuel (Nat.unpair p).1) (decodeTermAux fuel (Nat.unpair q).1)
        (decodeTermAux fuel (Nat.unpair q).2)
    | 9 => .letIn (decodeTermAux fuel (Nat.unpair p).1) (decodeTermAux fuel (Nat.unpair p).2)
    | 10 => .withCtx (decodeTermAux fuel (Nat.unpair p).1) (decodeTermAux fuel (Nat.unpair p).2)
    | 11 => .query (decodeTermAux fuel p)
    | 12 =>
      let q := (Nat.unpair p).2
      .call2 (decodeTermAux fuel (Nat.unpair p).1) (decodeTermAux fuel (Nat.unpair q).1)
        (decodeTermAux fuel (Nat.unpair q).2)
    | 13 =>
      let q := (Nat.unpair p).2
      let qa := (Nat.unpair q).1
      let qb := (Nat.unpair q).2
      .iter2 (decodeTermAux fuel (Nat.unpair p).1) (decodeTermAux fuel (Nat.unpair qa).1)
        (decodeTermAux fuel (Nat.unpair qa).2) (decodeTermAux fuel (Nat.unpair qb).1)
        (decodeTermAux fuel (Nat.unpair qb).2)
    | 14 => .catchFail (decodeTermAux fuel (Nat.unpair p).1) (decodeTermAux fuel (Nat.unpair p).2)
    | _ => .fail

/-- Left-inverse Gödel decoder `ℕ → OracleTerm` for `encodeTerm`. -/
def decodeTerm (n : Nat) : OracleTerm :=
  decodeTermAux (n + 1) n

/-- Structural fuel-sufficiency lemma: `decodeTermAux fuel (encodeTerm e) = e` whenever
`encodeTerm e < fuel`. -/
private theorem decodeTermAux_encodeTerm :
    ∀ (e : OracleTerm) (fuel : Nat), encodeTerm e < fuel → decodeTermAux fuel (encodeTerm e) = e := by
  intro e
  induction e with
  | ctx => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | fail => intro fuel hf; cases fuel with | zero => omega | succ f => rfl
  | var i =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm, decodeTermAux]
      have hm : (16 * i + 2) % 16 = 2 := by omega
      have hd : (16 * i + 2) / 16 = i := by omega
      simp [hm, hd]
  | constWord w =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm, decodeTermAux]
      have hm : (16 * wordToNat w + 3) % 16 = 3 := by omega
      have hd : (16 * wordToNat w + 3) / 16 = wordToNat w := by omega
      simp [hm, hd, natToWord_wordToNat]
  | consBit b e ih =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have hp := Nat.unpair_right_le (Nat.pair (if b then 1 else 0) (encodeTerm e))
      rw [Nat.unpair_pair] at hp
      have hm : (16 * Nat.pair (if b then 1 else 0) (encodeTerm e) + 4) % 16 = 4 := by omega
      have hd : (16 * Nat.pair (if b then 1 else 0) (encodeTerm e) + 4) / 16 =
          Nat.pair (if b then 1 else 0) (encodeTerm e) := by omega
      simp only [decodeTermAux, hm, hd, Nat.unpair_pair]
      rw [ih f (by omega)]
      cases b <;> rfl
  | headBit e ih =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have hm : (16 * encodeTerm e + 5) % 16 = 5 := by omega
      have hd : (16 * encodeTerm e + 5) / 16 = encodeTerm e := by omega
      simp only [decodeTermAux, hm, hd]; rw [ih f (by omega)]
  | tailWord e ih =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have hm : (16 * encodeTerm e + 6) % 16 = 6 := by omega
      have hd : (16 * encodeTerm e + 6) / 16 = encodeTerm e := by omega
      simp only [decodeTermAux, hm, hd]; rw [ih f (by omega)]
  | eqWord e₁ e₂ ih₁ ih₂ =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have h1 := Nat.unpair_left_le (Nat.pair (encodeTerm e₁) (encodeTerm e₂))
      have h2 := Nat.unpair_right_le (Nat.pair (encodeTerm e₁) (encodeTerm e₂))
      rw [Nat.unpair_pair] at h1 h2
      have hm : (16 * Nat.pair (encodeTerm e₁) (encodeTerm e₂) + 7) % 16 = 7 := by omega
      have hd : (16 * Nat.pair (encodeTerm e₁) (encodeTerm e₂) + 7) / 16 =
          Nat.pair (encodeTerm e₁) (encodeTerm e₂) := by omega
      simp only [decodeTermAux, hm, hd, Nat.unpair_pair]
      rw [ih₁ f (by omega), ih₂ f (by omega)]
  | ite c t e ihc iht ihe =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      set q := Nat.pair (encodeTerm t) (encodeTerm e)
      set p := Nat.pair (encodeTerm c) q
      have h1 : encodeTerm c ≤ p := by simpa [p] using Nat.unpair_left_le p
      have hq : q ≤ p := by simpa [p] using Nat.unpair_right_le p
      have h2 : encodeTerm t ≤ q := by simpa [q] using Nat.unpair_left_le q
      have h3 : encodeTerm e ≤ q := by simpa [q] using Nat.unpair_right_le q
      have hm : (16 * p + 8) % 16 = 8 := by omega
      have hd : (16 * p + 8) / 16 = p := by omega
      simp only [decodeTermAux, hm, hd, p, q, Nat.unpair_pair]
      rw [ihc f (by omega), iht f (by omega), ihe f (by omega)]
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have h1 := Nat.unpair_left_le (Nat.pair (encodeTerm e₁) (encodeTerm e₂))
      have h2 := Nat.unpair_right_le (Nat.pair (encodeTerm e₁) (encodeTerm e₂))
      rw [Nat.unpair_pair] at h1 h2
      have hm : (16 * Nat.pair (encodeTerm e₁) (encodeTerm e₂) + 9) % 16 = 9 := by omega
      have hd : (16 * Nat.pair (encodeTerm e₁) (encodeTerm e₂) + 9) / 16 =
          Nat.pair (encodeTerm e₁) (encodeTerm e₂) := by omega
      simp only [decodeTermAux, hm, hd, Nat.unpair_pair]
      rw [ih₁ f (by omega), ih₂ f (by omega)]
  | withCtx c e ihc ihe =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have h1 := Nat.unpair_left_le (Nat.pair (encodeTerm c) (encodeTerm e))
      have h2 := Nat.unpair_right_le (Nat.pair (encodeTerm c) (encodeTerm e))
      rw [Nat.unpair_pair] at h1 h2
      have hm : (16 * Nat.pair (encodeTerm c) (encodeTerm e) + 10) % 16 = 10 := by omega
      have hd : (16 * Nat.pair (encodeTerm c) (encodeTerm e) + 10) / 16 =
          Nat.pair (encodeTerm c) (encodeTerm e) := by omega
      simp only [decodeTermAux, hm, hd, Nat.unpair_pair]
      rw [ihc f (by omega), ihe f (by omega)]
  | query q ihq =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have hm : (16 * encodeTerm q + 11) % 16 = 11 := by omega
      have hd : (16 * encodeTerm q + 11) / 16 = encodeTerm q := by omega
      simp only [decodeTermAux, hm, hd]; rw [ihq f (by omega)]
  | call2 a₁ a₂ b ih₁ ih₂ ihb =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      set q := Nat.pair (encodeTerm a₂) (encodeTerm b)
      set p := Nat.pair (encodeTerm a₁) q
      have h1 : encodeTerm a₁ ≤ p := by simpa [p] using Nat.unpair_left_le p
      have hq : q ≤ p := by simpa [p] using Nat.unpair_right_le p
      have h2 : encodeTerm a₂ ≤ q := by simpa [q] using Nat.unpair_left_le q
      have h3 : encodeTerm b ≤ q := by simpa [q] using Nat.unpair_right_le q
      have hm : (16 * p + 12) % 16 = 12 := by omega
      have hd : (16 * p + 12) / 16 = p := by omega
      simp only [decodeTermAux, hm, hd, p, q, Nat.unpair_pair]
      rw [ih₁ f (by omega), ih₂ f (by omega), ihb f (by omega)]
  | iter2 c i₁ i₂ s₁ s₂ ihc ih₁ ih₂ ihs₁ ihs₂ =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      set qa := Nat.pair (encodeTerm i₁) (encodeTerm i₂)
      set qb := Nat.pair (encodeTerm s₁) (encodeTerm s₂)
      set q := Nat.pair qa qb
      set p := Nat.pair (encodeTerm c) q
      have h1 : encodeTerm c ≤ p := by simpa [p] using Nat.unpair_left_le p
      have hq : q ≤ p := by simpa [p] using Nat.unpair_right_le p
      have hqa : qa ≤ q := by simpa [q] using Nat.unpair_left_le q
      have hqb : qb ≤ q := by simpa [q] using Nat.unpair_right_le q
      have h2 : encodeTerm i₁ ≤ qa := by simpa [qa] using Nat.unpair_left_le qa
      have h3 : encodeTerm i₂ ≤ qa := by simpa [qa] using Nat.unpair_right_le qa
      have h4 : encodeTerm s₁ ≤ qb := by simpa [qb] using Nat.unpair_left_le qb
      have h5 : encodeTerm s₂ ≤ qb := by simpa [qb] using Nat.unpair_right_le qb
      have hm : (16 * p + 13) % 16 = 13 := by omega
      have hd : (16 * p + 13) / 16 = p := by omega
      simp only [decodeTermAux, hm, hd, p, q, qa, qb, Nat.unpair_pair]
      rw [ihc f (by omega), ih₁ f (by omega), ih₂ f (by omega), ihs₁ f (by omega), ihs₂ f (by omega)]
  | catchFail e h ihe ihh =>
    intro fuel hf; cases fuel with
    | zero => omega
    | succ f =>
      simp only [encodeTerm] at hf ⊢
      have h1 := Nat.unpair_left_le (Nat.pair (encodeTerm e) (encodeTerm h))
      have h2 := Nat.unpair_right_le (Nat.pair (encodeTerm e) (encodeTerm h))
      rw [Nat.unpair_pair] at h1 h2
      have hm : (16 * Nat.pair (encodeTerm e) (encodeTerm h) + 14) % 16 = 14 := by omega
      have hd : (16 * Nat.pair (encodeTerm e) (encodeTerm h) + 14) / 16 =
          Nat.pair (encodeTerm e) (encodeTerm h) := by omega
      simp only [decodeTermAux, hm, hd, Nat.unpair_pair]
      rw [ihe f (by omega), ihh f (by omega)]

/-- Decoding after encoding recovers every `OracleTerm` verbatim. -/
theorem decodeTerm_encodeTerm (e : OracleTerm) : decodeTerm (encodeTerm e) = e :=
  decodeTermAux_encodeTerm e (encodeTerm e + 1) (Nat.lt_succ_self _)

/-! ## Section 4: Clocked Relativized and Unrelativized Complexity Classes -/

/-- A clocked deterministic polynomial-time oracle machine with fuel clock `c * (|x| + 1)^d`. -/
structure DetOracleMach where
  -- Syntactic oracle program evaluated on environment `[x, []]` with empty context.
  term : OracleTerm
  -- Leading polynomial clock coefficient.
  c : Nat
  -- Polynomial clock degree.
  d : Nat
  deriving DecidableEq, Repr

/-- Polynomial fuel clock of `M : DetOracleMach` on inputs of length `n`. -/
def DetOracleMach.clock (M : DetOracleMach) (n : Nat) : Nat :=
  M.c * (n + 1) ^ M.d

/-- Run a deterministic oracle machine `M` on input `x` with oracle `A` in environment `[x, []]`. -/
def evalDet (M : DetOracleMach) (A : Oracle) (x : Word) : EvalOutcome × Nat × List Word :=
  evalTerm A (M.clock x.length) [] [x, []] M.term

/-- Boolean decision output of `M : DetOracleMach` on input `x` with oracle `A`. -/
def detAccepts (M : DetOracleMach) (A : Oracle) (x : Word) : Bool :=
  match (evalDet M A x).1 with
  | .ok (_ :: _) => true
  | _ => false

/-- Finite query trace of `M : DetOracleMach` on input `x` with oracle `A`. -/
def detTrace (M : DetOracleMach) (A : Oracle) (x : Word) : List Word :=
  (evalDet M A x).2.2

/-- Trace-agreement locality for deterministic oracle machines. -/
theorem detAccepts_agree_on_trace (M : DetOracleMach) (A B : Oracle) (x : Word)
    (hag : ∀ q ∈ detTrace M A x, A q = B q) :
    detAccepts M A x = detAccepts M B x := by
  unfold detAccepts evalDet
  rw [evalTerm_agree_on_trace A B (M.clock x.length) [] [x, []] M.term hag]

/-- Explicit Gödel encoding of `DetOracleMach` into `ℕ`. -/
def encodeDetMach (M : DetOracleMach) : Nat :=
  Nat.pair (encodeTerm M.term) (Nat.pair M.c M.d)

/-- Explicit left-inverse decoding of `ℕ` into `DetOracleMach`. -/
def decodeDetMach (n : Nat) : DetOracleMach :=
  let (t, cd) := Nat.unpair n
  let (c, d) := Nat.unpair cd
  ⟨decodeTerm t, c, d⟩

/-- Decoding after encoding recovers every `DetOracleMach`. -/
theorem decodeDetMach_encodeDetMach (M : DetOracleMach) :
    decodeDetMach (encodeDetMach M) = M := by
  cases M; simp [encodeDetMach, decodeDetMach, decodeTerm_encodeTerm]

/-- A clocked verifier oracle machine used for `NP`, `co-NP`, `UP`, `RP`, `ZPP`, and `BPP`,
with fuel clock `c * (|x| + 1)^d` and witness/coin length bound `wc * (|x| + 1)^wd`. -/
structure NPOracleMach where
  -- Syntactic verifier program evaluated on environment `[x, w]` with empty context.
  term : OracleTerm
  -- Leading polynomial fuel clock coefficient.
  c : Nat
  -- Polynomial fuel clock degree.
  d : Nat
  -- Leading polynomial witness/coin length coefficient.
  wc : Nat
  -- Polynomial witness/coin length degree.
  wd : Nat
  deriving DecidableEq, Repr

/-- Polynomial fuel clock of `M : NPOracleMach` on inputs of length `n`. -/
def NPOracleMach.clock (M : NPOracleMach) (n : Nat) : Nat :=
  M.c * (n + 1) ^ M.d

/-- Polynomial witness / coin-string length bound of `M : NPOracleMach` on inputs of length `n`. -/
def NPOracleMach.witBound (M : NPOracleMach) (n : Nat) : Nat :=
  M.wc * (n + 1) ^ M.wd

/-- Run an `NP` verifier machine `M` on `(x, w)` with oracle `A`. -/
def evalNP (M : NPOracleMach) (A : Oracle) (x w : Word) : EvalOutcome × Nat × List Word :=
  evalTerm A (M.clock x.length) [] [x, w] M.term

/-- Boolean verification output of `M : NPOracleMach` on `(x, w)` with oracle `A`. -/
def npVerifies (M : NPOracleMach) (A : Oracle) (x w : Word) : Bool :=
  match (evalNP M A x w).1 with
  | .ok (_ :: _) => true
  | _ => false

/-- Finite query trace of `M : NPOracleMach` on `(x, w)` with oracle `A`. -/
def npTrace (M : NPOracleMach) (A : Oracle) (x w : Word) : List Word :=
  (evalNP M A x w).2.2

/-- Trace-agreement locality for `NP` verifier machines. -/
theorem npVerifies_agree_on_trace (M : NPOracleMach) (A B : Oracle) (x w : Word)
    (hag : ∀ q ∈ npTrace M A x w, A q = B q) :
    npVerifies M A x w = npVerifies M B x w := by
  unfold npVerifies evalNP
  rw [evalTerm_agree_on_trace A B (M.clock x.length) [] [x, w] M.term hag]

/-- Query-count bound for `NP` verifier machines: `|npTrace M A x w| ≤ M.clock x.length`. -/
theorem npTrace_length_le (M : NPOracleMach) (A : Oracle) (x w : Word) :
    (npTrace M A x w).length ≤ M.clock x.length :=
  evalTerm_queries_length_le A (M.clock x.length) [] [x, w] M.term

/-- Nondeterministic acceptance predicate: exists `w` of length `≤ M.witBound x.length` accepted. -/
def npAccepts (M : NPOracleMach) (A : Oracle) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ M.witBound x.length ∧ npVerifies M A x w = true

/-- Explicit Gödel encoding of `NPOracleMach` into `ℕ`. -/
def encodeNPMach (M : NPOracleMach) : Nat :=
  Nat.pair (encodeTerm M.term) (Nat.pair (Nat.pair M.c M.d) (Nat.pair M.wc M.wd))

/-- Explicit left-inverse decoding of `ℕ` into `NPOracleMach`. -/
def decodeNPMach (n : Nat) : NPOracleMach :=
  let (t, rest) := Nat.unpair n
  let (cd, wcd) := Nat.unpair rest
  let (c, d) := Nat.unpair cd
  let (wc, wd) := Nat.unpair wcd
  ⟨decodeTerm t, c, d, wc, wd⟩

/-- Decoding after encoding recovers every `NPOracleMach`. -/
theorem decodeNPMach_encodeNPMach (M : NPOracleMach) :
    decodeNPMach (encodeNPMach M) = M := by
  cases M; simp [encodeNPMach, decodeNPMach, decodeTerm_encodeTerm]

/-- Unambiguity promise for `UP^A`: every input has at most one accepting witness of bounded
length. -/
def IsUnambiguous (M : NPOracleMach) (A : Oracle) : Prop :=
  ∀ x w₁ w₂ : Word,
    w₁.length ≤ M.witBound x.length →
    w₂.length ≤ M.witBound x.length →
    npVerifies M A x w₁ = true →
    npVerifies M A x w₂ = true →
    w₁ = w₂

/-- Number of exact-length coin strings `r ∈ {0, 1}^{M.witBound |x|}` accepted by `M` under `A`. -/
def bppAcceptCount (M : NPOracleMach) (A : Oracle) (x : Word) : Nat :=
  ((allWordsLen (M.witBound x.length)).filter (fun r => npVerifies M A x r = true)).card

/-- Bounded-error probabilistic promise for `BPP^A`: on every input `x`, acceptance fraction is
either `≥ 2/3` or `≤ 1/3`. -/
def IsBPPValid (M : NPOracleMach) (A : Oracle) : Prop :=
  ∀ x : Word,
    3 * bppAcceptCount M A x ≥ 2 * 2 ^ (M.witBound x.length) ∨
      3 * bppAcceptCount M A x ≤ 2 ^ (M.witBound x.length)

/-- `DetDecides M A L` holds iff on every input `x`, `M` halts cleanly (`.ok w`, neither timing
out nor aborting) within its polynomial fuel clock and returns a non-empty word iff `L x = true`. -/
def DetDecides (M : DetOracleMach) (A : Oracle) (L : Word → Bool) : Prop :=
  ∀ x : Word, ∃ w : Word, (evalDet M A x).1 = .ok w ∧ (!w.isEmpty) = L x

/-- `DetDecides M A L` implies `detAccepts M A x = L x` for every input `x`. -/
theorem detAccepts_eq_of_detDecides {M : DetOracleMach} {A : Oracle} {L : Word → Bool}
    (h : DetDecides M A L) (x : Word) : detAccepts M A x = L x := by
  obtain ⟨w, hw, hbool⟩ := h x
  unfold detAccepts; rw [hw]
  cases w <;> simpa using hbool

/-- Relativized deterministic polynomial time `P^A`. -/
def InPRel (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : DetOracleMach, DetDecides M A L

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNPRel (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, ∀ x : Word, npAccepts M A x ↔ L x = true

/-- Relativized co-nondeterministic polynomial time `co-NP^A`. -/
def InCoNPRel (A : Oracle) (L : Word → Bool) : Prop :=
  InNPRel A (fun x => !L x)

/-- Relativized unambiguous polynomial time `UP^A`. -/
def InUPRel (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, IsUnambiguous M A ∧ ∀ x : Word, npAccepts M A x ↔ L x = true

/-- Relativized one-sided error randomized polynomial time `RP^A`. -/
def InRPRel (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, ∀ x : Word,
    (L x = true → 2 * bppAcceptCount M A x ≥ 2 ^ (M.witBound x.length)) ∧
    (L x = false → ∀ w : Word, w.length ≤ M.witBound x.length → npVerifies M A x w = false)

/-- Relativized `co-RP^A`. -/
def InCoRPRel (A : Oracle) (L : Word → Bool) : Prop :=
  InRPRel A (fun x => !L x)

/-- Relativized zero-error probabilistic polynomial time `ZPP^A = RP^A ∩ co-RP^A`. -/
def InZPPRel (A : Oracle) (L : Word → Bool) : Prop :=
  InRPRel A L ∧ InCoRPRel A L

/-- Relativized bounded-error probabilistic polynomial time `BPP^A`. -/
def InBPPRel (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, IsBPPValid M A ∧ ∀ x : Word,
    (L x = true → 3 * bppAcceptCount M A x ≥ 2 * 2 ^ (M.witBound x.length)) ∧
    (L x = false → 3 * bppAcceptCount M A x ≤ 2 ^ (M.witBound x.length))

/-- Unrelativized `P` (oracle-free `DetOracleMach`). -/
def InPUnrel (L : Word → Bool) : Prop :=
  ∃ M : DetOracleMach, M.term.isOracleFree = true ∧ DetDecides M emptyOracle L

/-- Unrelativized `NP` (oracle-free `NPOracleMach`). -/
def InNPUnrel (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, M.term.isOracleFree = true ∧
    ∀ x : Word, npAccepts M emptyOracle x ↔ L x = true

/-- Unrelativized `co-NP`. -/
def InCoNPUnrel (L : Word → Bool) : Prop :=
  InNPUnrel (fun x => !L x)

/-- Unrelativized `UP`. -/
def InUPUnrel (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, M.term.isOracleFree = true ∧ IsUnambiguous M emptyOracle ∧
    ∀ x : Word, npAccepts M emptyOracle x ↔ L x = true

/-- Unrelativized `RP`. -/
def InRPUnrel (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, M.term.isOracleFree = true ∧ ∀ x : Word,
    (L x = true → 2 * bppAcceptCount M emptyOracle x ≥ 2 ^ (M.witBound x.length)) ∧
    (L x = false → ∀ w : Word, w.length ≤ M.witBound x.length →
      npVerifies M emptyOracle x w = false)

/-- Unrelativized `ZPP = RP ∩ co-RP`. -/
def InZPPUnrel (L : Word → Bool) : Prop :=
  InRPUnrel L ∧ InRPUnrel (fun x => !L x)

/-- Unrelativized `BPP`. -/
def InBPPUnrel (L : Word → Bool) : Prop :=
  ∃ M : NPOracleMach, M.term.isOracleFree = true ∧ IsBPPValid M emptyOracle ∧ ∀ x : Word,
    (L x = true → 3 * bppAcceptCount M emptyOracle x ≥ 2 * 2 ^ (M.witBound x.length)) ∧
    (L x = false → 3 * bppAcceptCount M emptyOracle x ≤ 2 ^ (M.witBound x.length))

/-- Unrelativized hypothesis `P = NP`. -/
def UnrelativizedPEqNP : Prop := ∀ L : Word → Bool, InNPUnrel L → InPUnrel L

/-- Unrelativized hypothesis `P = UP`. -/
def UnrelativizedPEqUP : Prop := ∀ L : Word → Bool, InUPUnrel L → InPUnrel L

/-- Unrelativized hypothesis `P = NP ∩ co-NP`. -/
def UnrelativizedPEqNPInterCoNP : Prop :=
  ∀ L : Word → Bool, InNPUnrel L → InCoNPUnrel L → InPUnrel L

/-- Unrelativized hypothesis `P = BPP`. -/
def UnrelativizedPEqBPP : Prop := ∀ L : Word → Bool, InBPPUnrel L → InPUnrel L

/-- Unrelativized hypothesis `P = ZPP`. -/
def UnrelativizedPEqZPP : Prop := ∀ L : Word → Bool, InZPPUnrel L → InPUnrel L

/-- Isolating wrapper from a deterministic term (expecting `[x, []]`) to an `NP` verifier term
(expecting `[x, w]`). -/
def isolateDetAsNP (t : OracleTerm) : OracleTerm :=
  OracleTerm.call1 (.var 0) t

/-- Negates the Boolean non-emptiness output of an `OracleTerm`. -/
def negateBoolTerm (t : OracleTerm) : OracleTerm :=
  .ite t (.constWord []) (.constWord [true])

/-- `InPRel A` is closed under Boolean complementation. -/
theorem inPRel_complement {A : Oracle} {L : Word → Bool} (h : InPRel A L) :
    InPRel A (fun x => !L x) := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨negateBoolTerm M.term, M.c + 3, M.d⟩, fun x => ?_⟩
  obtain ⟨w, hw, hbool⟩ := hM x
  rcases heq : evalDet M A x with ⟨st, r, qs⟩
  rw [heq] at hw; dsimp only at hw; subst hw
  have hrunM : RunsWithin A (M.clock x.length) [] [x, []] M.term (.ok w) qs :=
    ⟨ok_ne_timeout _, r, heq⟩
  have hneg : RunsWithin A (M.clock x.length + 2) [] [x, []] (negateBoolTerm M.term)
      (.ok (if w.isEmpty then [true] else [])) qs := by
    have hbr : RunsWithin A 1 [] [x, []]
        (if w.isEmpty then .constWord [true] else .constWord [])
        (.ok (if w.isEmpty then [true] else [])) [] := by
      split_ifs <;> exact runsWithin_constWord A [] [x, []] _
    simpa [negateBoolTerm, List.append_nil] using runsWithin_ite hrunM hbr
  have hpow : 1 ≤ (x.length + 1) ^ M.d := Nat.one_le_pow M.d (x.length + 1) (Nat.succ_pos _)
  have hclk : M.clock x.length + 2 ≤ (M.c + 3) * (x.length + 1) ^ M.d := by
    unfold DetOracleMach.clock; rw [Nat.add_mul]
    have : 3 ≤ 3 * (x.length + 1) ^ M.d := by omega
    omega
  obtain ⟨r', _, _, heq'⟩ := hneg.eval_ge hclk
  refine ⟨if w.isEmpty then [true] else [], ?_, ?_⟩
  · unfold evalDet DetOracleMach.clock; rw [heq']
  · cases w <;> simp [← hbool]

/-- Helper turning any `DetOracleMach` deciding `L` into an `NPOracleMach` verifying `L`
independently of the witness `w`. -/
private theorem detMach_to_npVerifies {A : Oracle} {L : Word → Bool} {M : DetOracleMach}
    (hM : DetDecides M A L) (x u : Word) :
    npVerifies ⟨isolateDetAsNP M.term, M.c + 4, M.d, 0, 0⟩ A x u = L x := by
  obtain ⟨w, hw, hbool⟩ := hM x
  rcases heq : evalDet M A x with ⟨st, r, qs⟩
  rw [heq] at hw; dsimp only at hw; subst hw
  have hrunM : RunsWithin A (M.clock x.length) [] [x, []] M.term (.ok w) qs :=
    ⟨ok_ne_timeout _, r, heq⟩
  have hwrun : RunsWithin A (1 + 1 + M.clock x.length + 1) [] [x, u]
      (isolateDetAsNP M.term) (.ok w) qs := by
    simpa [isolateDetAsNP] using runsWithin_call1 (runsWithin_var A [] [x, u] 0) hrunM
  have hpow : 1 ≤ (x.length + 1) ^ M.d := Nat.one_le_pow M.d (x.length + 1) (Nat.succ_pos _)
  have hclk : 1 + 1 + M.clock x.length + 1 ≤ (M.c + 4) * (x.length + 1) ^ M.d := by
    unfold DetOracleMach.clock; rw [Nat.add_mul]
    have : 4 ≤ 4 * (x.length + 1) ^ M.d := by omega
    omega
  obtain ⟨r', _, _, heq'⟩ := hwrun.eval_ge hclk
  unfold npVerifies evalNP NPOracleMach.clock
  rw [heq']
  cases w <;> simpa using hbool

/-- Every language in `P^A` belongs to `UP^A` (using the unique witness `w = []`). -/
theorem inPRel_subset_inUPRel {A : Oracle} {L : Word → Bool} (h : InPRel A L) :
    InUPRel A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨isolateDetAsNP M.term, M.c + 4, M.d, 0, 0⟩, ?_, fun x => ?_⟩
  · intro x w₁ w₂ hw₁ hw₂ _ _
    simp only [NPOracleMach.witBound, Nat.zero_mul, Nat.le_zero] at hw₁ hw₂
    rw [List.eq_nil_of_length_eq_zero hw₁, List.eq_nil_of_length_eq_zero hw₂]
  · constructor
    · rintro ⟨u, _, hu⟩; rwa [detMach_to_npVerifies hM x u] at hu
    · intro hL; exact ⟨[], by simp [NPOracleMach.witBound], by rw [detMach_to_npVerifies hM]; exact hL⟩

/-- Every language in `UP^A` belongs to `NP^A`. -/
theorem inUPRel_subset_inNPRel {A : Oracle} {L : Word → Bool} (h : InUPRel A L) :
    InNPRel A L := by
  rcases h with ⟨M, _, hM⟩; exact ⟨M, hM⟩

/-- Every language in `P^A` belongs to `NP^A`. -/
theorem inPRel_subset_inNPRel {A : Oracle} {L : Word → Bool} (h : InPRel A L) :
    InNPRel A L := inUPRel_subset_inNPRel (inPRel_subset_inUPRel h)

/-- Every language in `P^A` belongs to `co-NP^A`. -/
theorem inPRel_subset_inCoNPRel {A : Oracle} {L : Word → Bool} (h : InPRel A L) :
    InCoNPRel A L := inPRel_subset_inNPRel (inPRel_complement h)

/-- Every language in `RP^A` belongs to `NP^A`. -/
theorem inRPRel_subset_inNPRel {A : Oracle} {L : Word → Bool} (h : InRPRel A L) :
    InNPRel A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨M, fun x => ?_⟩
  constructor
  · rintro ⟨w, hwl, hwv⟩
    cases hLx : L x with
    | true => rfl
    | false => rw [(hM x).2 hLx w hwl] at hwv; cases hwv
  · intro hLx
    have hcnt := (hM x).1 hLx
    have hp : 0 < 2 ^ M.witBound x.length := Nat.two_pow_pos _
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < bppAcceptCount M A x)
    rw [Finset.mem_filter, mem_allWordsLen] at hw
    exact ⟨w, le_of_eq hw.1, hw.2⟩

/-- Every language in `ZPP^A` belongs to `NP^A ∩ co-NP^A`. -/
theorem inZPPRel_subset_inNPRel_inter_inCoNPRel {A : Oracle} {L : Word → Bool}
    (h : InZPPRel A L) : InNPRel A L ∧ InCoNPRel A L :=
  ⟨inRPRel_subset_inNPRel h.1, inRPRel_subset_inNPRel h.2⟩

/-- Every language in `P^A` belongs to `RP^A`. -/
theorem inPRel_subset_inRPRel {A : Oracle} {L : Word → Bool} (h : InPRel A L) :
    InRPRel A L := by
  rcases h with ⟨M, hM⟩
  refine ⟨⟨isolateDetAsNP M.term, M.c + 4, M.d, 0, 0⟩, fun x => ?_⟩
  refine ⟨fun hLx => ?_, fun hLx u _ => by rw [detMach_to_npVerifies hM]; exact hLx⟩
  unfold bppAcceptCount NPOracleMach.witBound
  have hfilt : (allWordsLen (0 * (x.length + 1) ^ 0)).filter
      (fun r => npVerifies ⟨isolateDetAsNP M.term, M.c + 4, M.d, 0, 0⟩ A x r = true) =
      allWordsLen 0 := by ext u; simp [detMach_to_npVerifies hM, hLx]
  rw [hfilt, card_allWordsLen]
  simp

/-- Every language in `P^A` belongs to `ZPP^A`. -/
theorem inPRel_subset_inZPPRel {A : Oracle} {L : Word → Bool} (h : InPRel A L) :
    InZPPRel A L := ⟨inPRel_subset_inRPRel h, inPRel_subset_inRPRel (inPRel_complement h)⟩

/-- Every language in `P^A` belongs to `BPP^A`. -/
theorem inPRel_subset_inBPPRel {A : Oracle} {L : Word → Bool} (h : InPRel A L) :
    InBPPRel A L := by
  rcases h with ⟨M, hM⟩
  let N : NPOracleMach := ⟨isolateDetAsNP M.term, M.c + 4, M.d, 0, 0⟩
  have hcnt : ∀ x, bppAcceptCount N A x = if L x then 1 else 0 := by
    intro x
    unfold bppAcceptCount N NPOracleMach.witBound
    cases hLx : L x with
    | true =>
      have hf : (allWordsLen (0 * (x.length + 1) ^ 0)).filter
          (fun r => npVerifies ⟨isolateDetAsNP M.term, M.c + 4, M.d, 0, 0⟩ A x r = true) =
          allWordsLen 0 := by ext u; simp [detMach_to_npVerifies hM, hLx]
      rw [hf, card_allWordsLen]; decide
    | false =>
      have hf : (allWordsLen (0 * (x.length + 1) ^ 0)).filter
          (fun r => npVerifies ⟨isolateDetAsNP M.term, M.c + 4, M.d, 0, 0⟩ A x r = true) = ∅ := by
        ext u; simp [detMach_to_npVerifies hM, hLx]
      rw [hf]; simp
  refine ⟨N, fun x => ?_, fun x => ?_⟩
  · rw [hcnt x]; cases L x <;> simp [N, NPOracleMach.witBound]
  · rw [hcnt x]; exact ⟨fun hLx => by simp [hLx, N, NPOracleMach.witBound],
      fun hLx => by simp [hLx, N, NPOracleMach.witBound]⟩

/-- Unrelativized `P` embeds into `P^A` for every oracle `A`. -/
theorem inPUnrel_subset_inPRel {L : Word → Bool} (h : InPUnrel L) (A : Oracle) :
    InPRel A L := by
  rcases h with ⟨M, hof, hM⟩
  refine ⟨M, fun x => ?_⟩
  obtain ⟨w, hw, hbool⟩ := hM x
  exact ⟨w, by unfold evalDet at hw ⊢; rwa [evalTerm_oracleFree_indep A emptyOracle _ _ _ _ hof], hbool⟩

/-- Unrelativized `NP` embeds into `NP^A` for every oracle `A`. -/
theorem inNPUnrel_subset_inNPRel {L : Word → Bool} (h : InNPUnrel L) (A : Oracle) :
    InNPRel A L := by
  rcases h with ⟨M, hof, hM⟩
  refine ⟨M, fun x => ?_⟩
  rw [← hM x]; unfold npAccepts npVerifies evalNP
  simp only [evalTerm_oracleFree_indep A emptyOracle _ _ _ _ hof]

/-- Unrelativized `co-NP` embeds into `co-NP^A` for every oracle `A`. -/
theorem inCoNPUnrel_subset_inCoNPRel {L : Word → Bool} (h : InCoNPUnrel L) (A : Oracle) :
    InCoNPRel A L := inNPUnrel_subset_inNPRel h A

/-- Unrelativized `UP` embeds into `UP^A` for every oracle `A`. -/
theorem inUPUnrel_subset_inUPRel {L : Word → Bool} (h : InUPUnrel L) (A : Oracle) :
    InUPRel A L := by
  rcases h with ⟨M, hof, hunamb, hM⟩
  refine ⟨M, ?_, fun x => ?_⟩
  · intro x w₁ w₂ hw₁ hw₂ hv₁ hv₂
    unfold npVerifies evalNP at hv₁ hv₂
    rw [evalTerm_oracleFree_indep A emptyOracle _ _ _ _ hof] at hv₁ hv₂
    exact hunamb x w₁ w₂ hw₁ hw₂ hv₁ hv₂
  · rw [← hM x]; unfold npAccepts npVerifies evalNP
    simp only [evalTerm_oracleFree_indep A emptyOracle _ _ _ _ hof]

/-- Unrelativized `RP` embeds into `RP^A` for every oracle `A`. -/
theorem inRPUnrel_subset_inRPRel {L : Word → Bool} (h : InRPUnrel L) (A : Oracle) :
    InRPRel A L := by
  rcases h with ⟨M, hof, hM⟩
  have heq : ∀ x r, npVerifies M A x r = npVerifies M emptyOracle x r := fun x r => by
    unfold npVerifies evalNP; rw [evalTerm_oracleFree_indep A emptyOracle _ _ _ _ hof]
  have hcnt : ∀ x, bppAcceptCount M A x = bppAcceptCount M emptyOracle x := fun x => by
    unfold bppAcceptCount; simp only [heq]
  exact ⟨M, fun x => ⟨by rw [hcnt x]; exact (hM x).1,
    fun hLx w hwl => by rw [heq x w]; exact (hM x).2 hLx w hwl⟩⟩

/-- Unrelativized `ZPP` embeds into `ZPP^A` for every oracle `A`. -/
theorem inZPPUnrel_subset_inZPPRel {L : Word → Bool} (h : InZPPUnrel L) (A : Oracle) :
    InZPPRel A L := ⟨inRPUnrel_subset_inRPRel h.1 A, inRPUnrel_subset_inRPRel h.2 A⟩

/-- Unrelativized `BPP` embeds into `BPP^A` for every oracle `A`. -/
theorem inBPPUnrel_subset_inBPPRel {L : Word → Bool} (h : InBPPUnrel L) (A : Oracle) :
    InBPPRel A L := by
  rcases h with ⟨M, hof, hval, hM⟩
  have heq : ∀ x r, npVerifies M A x r = npVerifies M emptyOracle x r := fun x r => by
    unfold npVerifies evalNP; rw [evalTerm_oracleFree_indep A emptyOracle _ _ _ _ hof]
  have hcnt : ∀ x, bppAcceptCount M A x = bppAcceptCount M emptyOracle x := fun x => by
    unfold bppAcceptCount; simp only [heq]
  exact ⟨M, fun x => by rw [hcnt x]; exact hval x, fun x => by rw [hcnt x]; exact hM x⟩

/-! ## Section 5: Canonical 1-Generic Requirement Family and Existence -/

/-- Computable list of all binary words of length at most `m`. -/
def allWordsUpToList : Nat → List Word
  | 0 => allWordsLenList 0
  | m + 1 => allWordsUpToList m ++ allWordsLenList (m + 1)

/-- Membership in `allWordsUpToList m` holds iff `w.length ≤ m`. -/
theorem mem_allWordsUpToList : ∀ (m : Nat) (w : Word), w ∈ allWordsUpToList m ↔ w.length ≤ m
  | 0, w => by simp [allWordsUpToList, mem_allWordsLenList]
  | m + 1, w => by
    simp only [allWordsUpToList, List.mem_append, mem_allWordsUpToList m w,
      mem_allWordsLenList (m + 1) w]
    omega

/-- The canonical Blum–Impagliazzo unary existential oracle language
`L_gen G x = true ↔ x = 1^n ∧ ∃ w ∈ {0, 1}^n, G w = true`. -/
def L_gen (G : Oracle) (x : Word) : Bool :=
  x.all (· == true) && (allWordsLenList x.length).any (fun w => G w)

/-- Exact logical characterization of `L_gen G x = true`. -/
theorem L_gen_eq_true_iff (G : Oracle) (x : Word) :
    L_gen G x = true ↔
      (x.all (· == true) = true ∧ ∃ w : Word, w.length = x.length ∧ G w = true) := by
  unfold L_gen
  simp only [Bool.and_eq_true, List.any_eq_true, mem_allWordsLenList]

/-- On unary input `1^n`, `L_gen G (List.replicate n true) = true` iff some length-`n` word is in
`G`. -/
theorem L_gen_replicate_true_iff (G : Oracle) (n : Nat) :
    L_gen G (List.replicate n true) = true ↔ ∃ w : Word, w.length = n ∧ G w = true := by
  rw [L_gen_eq_true_iff]
  simp

/-- Computable oracle-free `NP` language associated to an `NPOracleMach` `N`. -/
def npLangUnrel (N : NPOracleMach) (x : Word) : Bool :=
  (allWordsUpToList (N.witBound x.length)).any (fun w => npVerifies N emptyOracle x w)

/-- Exact equivalence between `npLangUnrel N x = true` and `npAccepts N emptyOracle x`. -/
theorem npLangUnrel_eq_true_iff (N : NPOracleMach) (x : Word) :
    npLangUnrel N x = true ↔ npAccepts N emptyOracle x := by
  unfold npLangUnrel npAccepts
  simp only [List.any_eq_true, mem_allWordsUpToList]

/-- Computable oracle-free `BPP` majority language associated to an `NPOracleMach` `N`. -/
def bppLangUnrel (N : NPOracleMach) (x : Word) : Bool :=
  decide (2 * 2 ^ (N.witBound x.length) ≤ 3 * bppAcceptCount N emptyOracle x)

/-- Elementary polynomial-vs-exponential threshold: for every `c, d : Nat`, there exists `N` such
that `c * (n + 1)^d < 2^n` for all `n ≥ N`. -/
theorem exists_poly_lt_two_pow (c d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → c * (n + 1) ^ d < 2 ^ n := by
  have hmul_lin : ∀ a q : Nat, 2 * a + 4 ≤ q → a * (q + 1) + 1 < 2 ^ q := by
    intro a
    induction a with
    | zero =>
      intro q hq
      have : 2 ^ 4 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
      simp; omega
    | succ a iha =>
      intro q hq
      have hprev := iha (q - 2) (by omega)
      have hsplit : q = (q - 2) + 2 := by omega
      rw [hsplit, pow_add]
      have hlin2 : ∀ m : Nat, 4 ≤ m → m + 4 < 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m hm ihm => rw [pow_succ]; omega
      have hq2 := hlin2 (q - 2) (by omega)
      have h22 : 2 ^ 2 = 4 := rfl
      rw [h22]; nlinarith
  have hpow_aux : ∀ k : Nat, ∃ M : Nat, ∀ n : Nat, M ≤ n → (n + 1) ^ k < 2 ^ n := by
    intro k
    cases k with
    | zero =>
      refine ⟨1, fun n hn => ?_⟩
      simp only [pow_zero]
      have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    | succ k' =>
      let D := k' + 2
      let Q := 2 * D + 4
      refine ⟨D * Q, fun n hn => ?_⟩
      let q := n / D
      have hDpos : 0 < D := by omega
      have hqge : Q ≤ q := (Nat.le_div_iff_mul_le hDpos).mpr (by rw [Nat.mul_comm]; exact hn)
      have hbase : n + 1 < 2 ^ q := by
        have hlt : n < D * (q + 1) := by simpa [q, D] using Nat.lt_mul_div_succ n hDpos
        have hml := hmul_lin D q (by omega)
        omega
      have hpow1 : (n + 1) ^ (k' + 1) < (2 ^ q) ^ (k' + 1) :=
        Nat.pow_lt_pow_left hbase (Nat.succ_ne_zero k')
      rw [← Nat.pow_mul] at hpow1
      have hexp : q * (k' + 1) ≤ n :=
        le_trans (Nat.mul_le_mul_left q (Nat.le_succ (k' + 1)))
          (by rw [Nat.mul_comm]; exact Nat.mul_div_le n D)
      exact lt_of_lt_of_le hpow1 (Nat.pow_le_pow_right (by decide) hexp)
  obtain ⟨M', hM'⟩ := hpow_aux (d + 1)
  refine ⟨max c M', fun n hn => ?_⟩
  have h2 : c * (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  exact lt_of_le_of_lt h2 (hM' n (le_trans (le_max_right _ _) hn))

/-- Separation condition set against a `co-NP` oracle machine `M` trying to decide `! L_gen H`. -/
def sepCoNPSet (M : NPOracleMach) : Set FinCond :=
  {τ : FinCond | ∀ H : Oracle, MatchesOracle H τ →
    ¬ (∀ x : Word, npAccepts M H x ↔ L_gen H x = false)}

/-- **Blum–Impagliazzo / Baker–Gill–Solovay Density Lemma**: for every `NP` oracle machine `M`,
`sepCoNPSet M` is dense in the forcing poset `FinCond`. -/
theorem isDense_sepCoNPSet (M : NPOracleMach) : IsDense (sepCoNPSet M) := by
  intro σ
  obtain ⟨N, hN⟩ := exists_poly_lt_two_pow M.c M.d
  let n := max σ.freshLen N
  have hfresh : σ.freshLen ≤ n := le_max_left _ _
  have hlt : M.clock n < 2 ^ n := hN n (le_max_right _ _)
  let x := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  by_cases hcase :
      ∃ H : Oracle, MatchesOracle H σ ∧
        (∀ u : Word, u.length = n → H u = false) ∧
        npAccepts M H x
  · obtain ⟨H, hHσ, _, w, hwl, hwv⟩ := hcase
    let Q : Finset Word := (npTrace M H x w).toFinset
    have hQcard : Q.card < (allWordsLen n).card := by
      rw [card_allWordsLen]
      have h1 : Q.card ≤ (npTrace M H x w).length := List.toFinset_card_le _
      have h2 : (npTrace M H x w).length ≤ M.clock n := by
        simpa [hxlen] using npTrace_length_le M H x w
      omega
    obtain ⟨u, hu⟩ := Finset.sdiff_nonempty.mpr (fun hsub =>
      not_lt_of_ge (Finset.card_le_card hsub) hQcard)
    rw [Finset.mem_sdiff, mem_allWordsLen] at hu
    rcases hu with ⟨hulen, huQ⟩
    let ρ := σ.union (FinCond.restrict H Q)
    have hu_not_ρ : u ∉ ρ.dom := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hσu | hQu
      · exact not_mem_dom_of_freshLen_le σ (by omega) hσu
      · exact huQ hQu
    let τ := ρ.update u true
    have hExt : Extends τ σ :=
      extends_trans (extends_update_of_not_mem hu_not_ρ true) (extends_union_left σ _)
    refine ⟨τ, hExt, fun G hGτ hdec => ?_⟩
    have hGρ : MatchesOracle G ρ :=
      matchesOracle_of_extends hGτ (extends_update_of_not_mem hu_not_ρ true)
    have hGQ : MatchesOracle G (FinCond.restrict H Q) :=
      matchesOracle_of_extends hGρ
        (extends_union_right ((compatible_iff_exists_common_oracle _ _).mpr
          ⟨H, hHσ, matchesOracle_restrict H Q⟩))
    have hag : ∀ q ∈ npTrace M H x w, H q = G q := fun q hq =>
      (hGQ q (List.mem_toFinset.mpr hq)).symm
    have hwvG : npVerifies M G x w = true := by
      rw [← npVerifies_agree_on_trace M H G x w hag]; exact hwv
    have hLfalse : L_gen G x = false := (hdec x).mp ⟨w, hwl, hwvG⟩
    have hGu : G u = true := by
      simpa [τ, FinCond.update] using hGτ u (by simp [τ, FinCond.update])
    have hLtrue : L_gen G x = true := (L_gen_replicate_true_iff G n).mpr ⟨u, hulen, hGu⟩
    rw [hLtrue] at hLfalse; cases hLfalse
  · push Not at hcase
    let τ := σ.extendDisjoint (allWordsLen n) (fun _ => false)
    refine ⟨τ, extends_extendDisjoint σ _ _, fun G hGτ hdec => ?_⟩
    have hGσ : MatchesOracle G σ := matchesOracle_of_extends hGτ (extends_extendDisjoint σ _ _)
    have hGzero : ∀ u : Word, u.length = n → G u = false := by
      intro u hulen
      have hu_not_σ : u ∉ σ.dom := not_mem_dom_of_freshLen_le σ (by omega)
      have hval := hGτ u (Finset.mem_union_right _ ((mem_allWordsLen n u).mpr hulen))
      rwa [extendDisjoint_val_of_not_mem σ _ _ hu_not_σ] at hval
    have hLfalse : L_gen G x = false := by
      cases hLx : L_gen G x with
      | false => rfl
      | true =>
        obtain ⟨u, hulen, hGu⟩ := (L_gen_replicate_true_iff G n).mp hLx
        rw [hGzero u hulen] at hGu; cases hGu
    exact hcase G hGσ hGzero ((hdec x).mpr hLfalse)

/-- Open refutation condition set for disjointness of two `NP` machines `(M₀, M₁)`. -/
def disjointRefuteSet (M₀ M₁ : NPOracleMach) : Set FinCond :=
  {τ : FinCond | ∃ x w₀ w₁ : Word,
    w₀.length ≤ M₀.witBound x.length ∧
    w₁.length ≤ M₁.witBound x.length ∧
    ∀ H : Oracle, MatchesOracle H τ →
      npVerifies M₀ H x w₀ = true ∧ npVerifies M₁ H x w₁ = true}

/-- Exact open-failure characterization of `NP`/`co-NP` disjointness. -/
theorem disjointRefuteSet_char (M₀ M₁ : NPOracleMach) (H : Oracle) :
    ¬ (∀ x : Word, ¬ (npAccepts M₀ H x ∧ npAccepts M₁ H x)) ↔
      ∃ τ ∈ disjointRefuteSet M₀ M₁, MatchesOracle H τ := by
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨x, ⟨w₀, hwl₀, hwv₀⟩, ⟨w₁, hwl₁, hwv₁⟩⟩ := hnot
    let S : Finset Word := (npTrace M₀ H x w₀).toFinset ∪ (npTrace M₁ H x w₁).toFinset
    refine ⟨FinCond.restrict H S, ⟨x, w₀, w₁, hwl₀, hwl₁, fun K hK => ?_⟩,
      matchesOracle_restrict H S⟩
    have hag₀ : ∀ q ∈ npTrace M₀ H x w₀, H q = K q := fun q hq =>
      (hK q (Finset.mem_union_left _ (List.mem_toFinset.mpr hq))).symm
    have hag₁ : ∀ q ∈ npTrace M₁ H x w₁, H q = K q := fun q hq =>
      (hK q (Finset.mem_union_right _ (List.mem_toFinset.mpr hq))).symm
    rw [← npVerifies_agree_on_trace M₀ H K x w₀ hag₀,
      ← npVerifies_agree_on_trace M₁ H K x w₁ hag₁]
    exact ⟨hwv₀, hwv₁⟩
  · rintro ⟨τ, ⟨x, w₀, w₁, hwl₀, hwl₁, hforce⟩, hHτ⟩ hall
    have ⟨hv₀, hv₁⟩ := hforce H hHτ
    exact hall x ⟨⟨w₀, hwl₀, hv₀⟩, ⟨w₁, hwl₁, hv₁⟩⟩

/-- Open refutation condition set for `IsUnambiguous M`. -/
def ambigRefuteSet (M : NPOracleMach) : Set FinCond :=
  {τ : FinCond | ∃ x w₁ w₂ : Word,
    w₁.length ≤ M.witBound x.length ∧
    w₂.length ≤ M.witBound x.length ∧
    w₁ ≠ w₂ ∧
    ∀ H : Oracle, MatchesOracle H τ →
      npVerifies M H x w₁ = true ∧ npVerifies M H x w₂ = true}

/-- Exact open-failure characterization of `IsUnambiguous M`. -/
theorem ambigRefuteSet_char (M : NPOracleMach) (H : Oracle) :
    ¬ IsUnambiguous M H ↔ ∃ τ ∈ ambigRefuteSet M, MatchesOracle H τ := by
  constructor
  · intro hnot
    unfold IsUnambiguous at hnot; push Not at hnot
    obtain ⟨x, w₁, w₂, hwl₁, hwl₂, hv₁, hv₂, hne⟩ := hnot
    let S : Finset Word := (npTrace M H x w₁).toFinset ∪ (npTrace M H x w₂).toFinset
    refine ⟨FinCond.restrict H S, ⟨x, w₁, w₂, hwl₁, hwl₂, hne, fun K hK => ?_⟩,
      matchesOracle_restrict H S⟩
    have hag₁ : ∀ q ∈ npTrace M H x w₁, H q = K q := fun q hq =>
      (hK q (Finset.mem_union_left _ (List.mem_toFinset.mpr hq))).symm
    have hag₂ : ∀ q ∈ npTrace M H x w₂, H q = K q := fun q hq =>
      (hK q (Finset.mem_union_right _ (List.mem_toFinset.mpr hq))).symm
    rw [← npVerifies_agree_on_trace M H K x w₁ hag₁,
      ← npVerifies_agree_on_trace M H K x w₂ hag₂]
    exact ⟨hv₁, hv₂⟩
  · rintro ⟨τ, ⟨x, w₁, w₂, hwl₁, hwl₂, hne, hforce⟩, hHτ⟩ hunamb
    have ⟨hv₁, hv₂⟩ := hforce H hHτ
    exact hne (hunamb x w₁ w₂ hwl₁ hwl₂ hv₁ hv₂)

/-- Open refutation condition set for `IsBPPValid M`. -/
def bppBadRefuteSet (M : NPOracleMach) : Set FinCond :=
  {τ : FinCond | ∃ x : Word, ∀ H : Oracle, MatchesOracle H τ →
    ¬ (3 * bppAcceptCount M H x ≥ 2 * 2 ^ (M.witBound x.length) ∨
        3 * bppAcceptCount M H x ≤ 2 ^ (M.witBound x.length))}

/-- Exact open-failure characterization of `IsBPPValid M`. -/
theorem bppBadRefuteSet_char (M : NPOracleMach) (H : Oracle) :
    ¬ IsBPPValid M H ↔ ∃ τ ∈ bppBadRefuteSet M, MatchesOracle H τ := by
  constructor
  · intro hnot
    unfold IsBPPValid at hnot; push Not at hnot
    obtain ⟨x, hlt1, hlt2⟩ := hnot
    let S : Finset Word :=
      (allWordsLen (M.witBound x.length)).biUnion (fun r => (npTrace M H x r).toFinset)
    refine ⟨FinCond.restrict H S, ⟨x, fun K hK => ?_⟩, matchesOracle_restrict H S⟩
    have hcnt : bppAcceptCount M K x = bppAcceptCount M H x := by
      unfold bppAcceptCount
      congr 1; apply Finset.filter_congr; intro r hr
      have hag : ∀ q ∈ npTrace M H x r, H q = K q := fun q hq =>
        (hK q (Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr hq⟩)).symm
      rw [npVerifies_agree_on_trace M H K x r hag]
    rw [hcnt]; omega
  · rintro ⟨τ, ⟨x, hforce⟩, hHτ⟩ hval; exact hforce H hHτ (hval x)

/-- Open refutation condition set for `DetDecides M · L`. -/
def detRefuteSet (M : DetOracleMach) (L : Word → Bool) : Set FinCond :=
  {τ : FinCond | ∃ x : Word, ∀ H : Oracle, MatchesOracle H τ →
    ¬ (∃ w : Word, (evalDet M H x).1 = .ok w ∧ (!w.isEmpty) = L x)}

/-- Exact open-failure characterization of `DetDecides M H L`. -/
theorem detRefuteSet_char (M : DetOracleMach) (L : Word → Bool) (H : Oracle) :
    ¬ DetDecides M H L ↔ ∃ τ ∈ detRefuteSet M L, MatchesOracle H τ := by
  constructor
  · intro hnot
    unfold DetDecides at hnot; push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    let S : Finset Word := (detTrace M H x).toFinset
    refine ⟨FinCond.restrict H S, ⟨x, fun K hK => ?_⟩, matchesOracle_restrict H S⟩
    have hag : ∀ q ∈ detTrace M H x, H q = K q := fun q hq =>
      (hK q (List.mem_toFinset.mpr hq)).symm
    have hev : evalDet M K x = evalDet M H x := by
      unfold evalDet
      exact (evalTerm_agree_on_trace H K (M.clock x.length) [] [x, []] M.term hag).symm
    rw [hev]; rintro ⟨w, hw, hbool⟩; exact hx w hw hbool
  · rintro ⟨τ, ⟨x, hforce⟩, hHτ⟩ hdec; exact hforce H hHτ (hdec x)

/-- Canonical countable 1-generic requirement family `genericReqFamily : ℕ → Set FinCond`,
interleaving seven countable dense families covering `L_gen` separation, `NP`/`co-NP`
disjointness, `UP` unambiguity, `BPP` validity, and oracle-free `NP`/`co-NP`/`BPP` pullback. -/
def genericReqFamily (n : Nat) : Set FinCond :=
  let k := n / 7
  match n % 7 with
  | 0 => sepCoNPSet (decodeNPMach k)
  | 1 =>
    let (a, b) := Nat.unpair k
    denseClosure (upClosure (disjointRefuteSet (decodeNPMach a) (decodeNPMach b)))
  | 2 => denseClosure (upClosure (ambigRefuteSet (decodeNPMach k)))
  | 3 => denseClosure (upClosure (bppBadRefuteSet (decodeNPMach k)))
  | 4 =>
    let (a, b) := Nat.unpair k
    denseClosure (upClosure (detRefuteSet (decodeDetMach a) (npLangUnrel (decodeNPMach b))))
  | 5 =>
    let (a, b) := Nat.unpair k
    denseClosure (upClosure
      (detRefuteSet (decodeDetMach a) (fun x => !(npLangUnrel (decodeNPMach b) x))))
  | _ =>
    let (a, b) := Nat.unpair k
    denseClosure (upClosure (detRefuteSet (decodeDetMach a) (bppLangUnrel (decodeNPMach b))))

/-- Every requirement set in `genericReqFamily` is dense in `FinCond`. -/
theorem isDense_genericReqFamily (n : Nat) : IsDense (genericReqFamily n) := by
  unfold genericReqFamily
  split
  · exact isDense_sepCoNPSet _
  · exact isDense_denseClosure _
  · exact isDense_denseClosure _
  · exact isDense_denseClosure _
  · exact isDense_denseClosure _
  · exact isDense_denseClosure _
  · exact isDense_denseClosure _

/-- Canonical 1-genericity predicate for a total oracle `G`: `G` meets every dense set in
`genericReqFamily`. -/
def IsGenericOracle (G : Oracle) : Prop := IsGenericFor genericReqFamily G

/-- **Existence of Canonical 1-Generic Oracles Extending Any Finite Condition**. -/
theorem ffkl03_exists_canonical_generic_oracle_extending (σ₀ : FinCond) :
    ∃ G : Oracle, MatchesOracle G σ₀ ∧ IsGenericOracle G :=
  ffkl03_exists_generic_oracle_extending genericReqFamily isDense_genericReqFamily σ₀

/-- **Baire Category Existence of a Canonical 1-Generic Oracle**. -/
theorem ffkl03_exists_canonical_generic_oracle : ∃ G : Oracle, IsGenericOracle G :=
  ffkl03_exists_generic_oracle genericReqFamily isDense_genericReqFamily

/-- Generic forcing of `NP`/`co-NP` disjointness. -/
theorem generic_forces_disjoint_NP {G : Oracle} (hG : IsGenericOracle G)
    (M₀ M₁ : NPOracleMach) (hdisj : ∀ x : Word, ¬ (npAccepts M₀ G x ∧ npAccepts M₁ G x)) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
      ∀ H : Oracle, MatchesOracle H σ₀ → ∀ x : Word, ¬ (npAccepts M₀ H x ∧ npAccepts M₁ H x) := by
  let k := Nat.pair (encodeNPMach M₀) (encodeNPMach M₁)
  have hmeet := hG (7 * k + 1)
  have hreq : genericReqFamily (7 * k + 1) =
      denseClosure (upClosure (disjointRefuteSet M₀ M₁)) := by
    unfold genericReqFamily
    have hm : (7 * k + 1) % 7 = 1 := by omega
    have hd : (7 * k + 1) / 7 = k := by omega
    simp [hm, hd, k, decodeNPMach_encodeNPMach]
  rw [hreq] at hmeet
  exact ffkl03_forced_of_holds (disjointRefuteSet_char M₀ M₁) hmeet hdisj

/-- Generic forcing of `UP` unambiguity. -/
theorem generic_forces_unambiguous {G : Oracle} (hG : IsGenericOracle G)
    (M : NPOracleMach) (hunamb : IsUnambiguous M G) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
      ∀ H : Oracle, MatchesOracle H σ₀ → IsUnambiguous M H := by
  let k := encodeNPMach M
  have hmeet := hG (7 * k + 2)
  have hreq : genericReqFamily (7 * k + 2) =
      denseClosure (upClosure (ambigRefuteSet M)) := by
    unfold genericReqFamily
    have hm : (7 * k + 2) % 7 = 2 := by omega
    have hd : (7 * k + 2) / 7 = k := by omega
    simp [hm, hd, k, decodeNPMach_encodeNPMach]
  rw [hreq] at hmeet
  exact ffkl03_forced_of_holds (ambigRefuteSet_char M) hmeet hunamb

/-- Generic forcing of the `BPP` promise. -/
theorem generic_forces_bppValid {G : Oracle} (hG : IsGenericOracle G)
    (M : NPOracleMach) (hval : IsBPPValid M G) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
      ∀ H : Oracle, MatchesOracle H σ₀ → IsBPPValid M H := by
  let k := encodeNPMach M
  have hmeet := hG (7 * k + 3)
  have hreq : genericReqFamily (7 * k + 3) =
      denseClosure (upClosure (bppBadRefuteSet M)) := by
    unfold genericReqFamily
    have hm : (7 * k + 3) % 7 = 3 := by omega
    have hd : (7 * k + 3) / 7 = k := by omega
    simp [hm, hd, k, decodeNPMach_encodeNPMach]
  rw [hreq] at hmeet
  exact ffkl03_forced_of_holds (bppBadRefuteSet_char M) hmeet hval

/-- General forcing of deterministic decision for any language `L`. -/
theorem generic_forces_detDecides_of_meets {G : Oracle} {M : DetOracleMach} {L : Word → Bool}
    (hmeet : ∃ σ : FinCond, MatchesOracle G σ ∧ σ ∈ denseClosure (upClosure (detRefuteSet M L)))
    (hdec : DetDecides M G L) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧ ∀ H : Oracle, MatchesOracle H σ₀ → DetDecides M H L :=
  ffkl03_forced_of_holds (detRefuteSet_char M L) hmeet hdec

/-- Canonical 1-generic forcing of `DetDecides M · (npLangUnrel N)`. -/
theorem generic_forces_detDecides_NPUnrel {G : Oracle} (hG : IsGenericOracle G)
    (M : DetOracleMach) (N : NPOracleMach) (hdec : DetDecides M G (npLangUnrel N)) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
      ∀ H : Oracle, MatchesOracle H σ₀ → DetDecides M H (npLangUnrel N) := by
  let k := Nat.pair (encodeDetMach M) (encodeNPMach N)
  have hmeet := hG (7 * k + 4)
  have hreq : genericReqFamily (7 * k + 4) =
      denseClosure (upClosure (detRefuteSet M (npLangUnrel N))) := by
    unfold genericReqFamily
    have hm : (7 * k + 4) % 7 = 4 := by omega
    have hd : (7 * k + 4) / 7 = k := by omega
    simp [hm, hd, k, decodeDetMach_encodeDetMach, decodeNPMach_encodeNPMach]
  rw [hreq] at hmeet
  exact generic_forces_detDecides_of_meets hmeet hdec

/-- Canonical 1-generic forcing of `DetDecides M · (fun x => !(npLangUnrel N x))`. -/
theorem generic_forces_detDecides_CoNPUnrel {G : Oracle} (hG : IsGenericOracle G)
    (M : DetOracleMach) (N : NPOracleMach)
    (hdec : DetDecides M G (fun x => !(npLangUnrel N x))) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
      ∀ H : Oracle, MatchesOracle H σ₀ → DetDecides M H (fun x => !(npLangUnrel N x)) := by
  let k := Nat.pair (encodeDetMach M) (encodeNPMach N)
  have hmeet := hG (7 * k + 5)
  have hreq : genericReqFamily (7 * k + 5) =
      denseClosure (upClosure (detRefuteSet M (fun x => !(npLangUnrel N x)))) := by
    unfold genericReqFamily
    have hm : (7 * k + 5) % 7 = 5 := by omega
    have hd : (7 * k + 5) / 7 = k := by omega
    simp [hm, hd, k, decodeDetMach_encodeDetMach, decodeNPMach_encodeNPMach]
  rw [hreq] at hmeet
  exact generic_forces_detDecides_of_meets hmeet hdec

/-- Canonical 1-generic forcing of `DetDecides M · (bppLangUnrel N)`. -/
theorem generic_forces_detDecides_BPPUnrel {G : Oracle} (hG : IsGenericOracle G)
    (M : DetOracleMach) (N : NPOracleMach) (hdec : DetDecides M G (bppLangUnrel N)) :
    ∃ σ₀ : FinCond, MatchesOracle G σ₀ ∧
      ∀ H : Oracle, MatchesOracle H σ₀ → DetDecides M H (bppLangUnrel N) := by
  let k := Nat.pair (encodeDetMach M) (encodeNPMach N)
  have hmeet := hG (7 * k + 6)
  have hreq : genericReqFamily (7 * k + 6) =
      denseClosure (upClosure (detRefuteSet M (bppLangUnrel N))) := by
    unfold genericReqFamily
    have hm : (7 * k + 6) % 7 = 6 := by omega
    have hd : (7 * k + 6) / 7 = k := by omega
    simp [hm, hd, k, decodeDetMach_encodeDetMach, decodeNPMach_encodeNPMach]
  rw [hreq] at hmeet
  exact generic_forces_detDecides_of_meets hmeet hdec

/-! ## Section 6: Unconditional Generic Separation `P^G ⊊ NP^G` and `NP^G ≠ co-NP^G` -/

/-- Step 2 body of the unary/same-length check loop. -/
private def checkUnaryStep2 : OracleTerm :=
  .ite (.var 1)
    (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
      (.ite (.tailWord (.var 1))
        (.consBit true (.tailWord (.tailWord (.var 1))))
        (.constWord []))
      (.constWord []))
    (.constWord [])

/-- `OracleTerm` checking that `var 0` consists exclusively of `true` bits and has the exact same
length as `var 1`. -/
def checkUnarySameLenTerm : OracleTerm :=
  .letIn
    (.iter2 (.var 0) (.var 0) (.consBit true (.var 1)) (.tailWord (.var 0)) checkUnaryStep2)
    (.eqWord (.var 0) (.constWord [true]))

/-- Exact invariant for `checkUnarySameLenTerm`'s loop. -/
private theorem evalIter2_checkUnarySameLen_spec (A : Oracle) (env : List Word) :
    ∀ (x w : Word) (fuel : Nat), 20 * x.length ≤ fuel →
      ∃ (v : Word) (r : Nat),
        evalIter2 A fuel [] env (.tailWord (.var 0)) checkUnaryStep2 x.length x (true :: w) =
          (.ok v, r, []) ∧
        (v = [true] ↔ x.all (· == true) = true ∧ x.length = w.length) := by
  have hnil_stay : ∀ (k : Nat) (u : Word) (fl : Nat), 20 * k ≤ fl →
      ∃ r : Nat,
        evalIter2 A fl [] env (.tailWord (.var 0)) checkUnaryStep2 k u [] = (.ok [], r, []) := by
    intro k
    induction k with
    | zero => intro u fl _; exact ⟨fl, by simp [evalIter2]⟩
    | succ k' ihk =>
      intro u fl hfl
      have hfl1 : fl = (fl - 1) + 1 := by omega
      rw [hfl1]
      have hs1 : RunsWithin A 2 [] (u :: [] :: env) (.tailWord (.var 0)) (.ok u.tail) [] :=
        runsWithin_tailWord (runsWithin_var A [] (u :: [] :: env) 0)
      have hs2 : RunsWithin A 3 [] (u :: [] :: env) checkUnaryStep2 (.ok []) [] := by
        simpa [checkUnaryStep2] using runsWithin_ite (runsWithin_var A [] (u :: [] :: env) 1)
          (runsWithin_constWord A [] (u :: [] :: env) [])
      obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hs1.eval_ge (by omega : 2 ≤ fl - 1)
      obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := hs2.eval_ge (by omega : 3 ≤ r₁)
      obtain ⟨r₃, heq₃⟩ := ihk u.tail r₂ (by omega)
      exact ⟨r₃, by
        simp only [evalIter2, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le,
          heq₃, List.append_nil]⟩
  intro x
  induction x with
  | nil =>
    intro w fuel _
    refine ⟨true :: w, fuel, by simp [evalIter2], ?_⟩
    cases w <;> simp
  | cons a xs ih =>
    intro w fuel hfuel
    have hfuel' : fuel = (fuel - 1) + 1 := by simp only [List.length_cons] at hfuel; omega
    rw [hfuel']
    have hstep1 : RunsWithin A 2 [] ((a :: xs) :: (true :: w) :: env)
        (.tailWord (.var 0)) (.ok xs) [] :=
      runsWithin_tailWord (runsWithin_var A [] ((a :: xs) :: (true :: w) :: env) 0)
    obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := hstep1.eval_ge (by simp at hfuel; omega : 2 ≤ fuel - 1)
    cases a with
    | false =>
      have hstep2 : RunsWithin A 10 [] ((false :: xs) :: (true :: w) :: env)
          checkUnaryStep2 (.ok []) [] := by
        have hv0 : RunsWithin A 1 [] ((false :: xs) :: (true :: w) :: env)
            (.var 0) (.ok (false :: xs)) [] := runsWithin_var A [] _ 0
        have hcond : RunsWithin A 4 [] ((false :: xs) :: (true :: w) :: env)
            (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok []) [] := by
          simpa using runsWithin_eqWord (runsWithin_headBit hv0)
            (runsWithin_constWord A [] ((false :: xs) :: (true :: w) :: env) [true])
        have hinner : RunsWithin A 6 [] ((false :: xs) :: (true :: w) :: env)
            (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
              (.ite (.tailWord (.var 1))
                (.consBit true (.tailWord (.tailWord (.var 1))))
                (.constWord []))
              (.constWord [])) (.ok []) [] := by
          simpa using runsWithin_ite
            (t := .ite (.tailWord (.var 1))
              (.consBit true (.tailWord (.tailWord (.var 1)))) (.constWord []))
            hcond (runsWithin_constWord A [] ((false :: xs) :: (true :: w) :: env) [])
        have houter : RunsWithin A 8 [] ((false :: xs) :: (true :: w) :: env)
            checkUnaryStep2 (.ok []) [] := by
          simpa [checkUnaryStep2] using runsWithin_ite (e := .constWord [])
            (runsWithin_var A [] ((false :: xs) :: (true :: w) :: env) 1) hinner
        exact houter.mono (by omega)
      obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := hstep2.eval_ge (by simp at hfuel; omega : 10 ≤ r₁)
      obtain ⟨r₃, heq₃⟩ := hnil_stay xs.length xs r₂ (by simp at hfuel; omega)
      refine ⟨[], r₃, ?_, by simp⟩
      simp only [List.length_cons, evalIter2, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂,
        Nat.min_eq_left hr₂le, heq₃, List.append_nil]
    | true =>
      cases w with
      | nil =>
        have hstep2 : RunsWithin A 12 [] ((true :: xs) :: [true] :: env)
            checkUnaryStep2 (.ok []) [] := by
          have hv0 : RunsWithin A 1 [] ((true :: xs) :: [true] :: env)
              (.var 0) (.ok (true :: xs)) [] := runsWithin_var A [] _ 0
          have hcond : RunsWithin A 4 [] ((true :: xs) :: [true] :: env)
              (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv0)
              (runsWithin_constWord A [] ((true :: xs) :: [true] :: env) [true])
          have htail := runsWithin_tailWord (runsWithin_var A [] ((true :: xs) :: [true] :: env) 1)
          have hin2 : RunsWithin A 4 [] ((true :: xs) :: [true] :: env)
              (.ite (.tailWord (.var 1))
                (.consBit true (.tailWord (.tailWord (.var 1))))
                (.constWord [])) (.ok []) [] := by
            simpa using runsWithin_ite
              (t := .consBit true (.tailWord (.tailWord (.var 1))))
              htail (runsWithin_constWord A [] ((true :: xs) :: [true] :: env) [])
          have hin1 : RunsWithin A 9 [] ((true :: xs) :: [true] :: env)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.ite (.tailWord (.var 1))
                  (.consBit true (.tailWord (.tailWord (.var 1))))
                  (.constWord []))
                (.constWord [])) (.ok []) [] := by
            simpa using runsWithin_ite (e := .constWord []) hcond hin2
          have hout : RunsWithin A 11 [] ((true :: xs) :: [true] :: env)
              checkUnaryStep2 (.ok []) [] := by
            simpa [checkUnaryStep2] using
              runsWithin_ite (e := .constWord [])
                (runsWithin_var A [] ((true :: xs) :: [true] :: env) 1) hin1
          exact hout.mono (by omega)
        obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := hstep2.eval_ge (by simp at hfuel; omega : 12 ≤ r₁)
        obtain ⟨r₃, heq₃⟩ := hnil_stay xs.length xs r₂ (by simp at hfuel; omega)
        refine ⟨[], r₃, ?_, by simp⟩
        simp only [List.length_cons, evalIter2, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂,
          Nat.min_eq_left hr₂le, heq₃, List.append_nil]
      | cons b ws =>
        have hstep2 : RunsWithin A 15 [] ((true :: xs) :: (true :: b :: ws) :: env)
            checkUnaryStep2 (.ok (true :: ws)) [] := by
          have hv0 : RunsWithin A 1 [] ((true :: xs) :: (true :: b :: ws) :: env)
              (.var 0) (.ok (true :: xs)) [] := runsWithin_var A [] _ 0
          have hcond : RunsWithin A 4 [] ((true :: xs) :: (true :: b :: ws) :: env)
              (.eqWord (.headBit (.var 0)) (.constWord [true])) (.ok [true]) [] := by
            simpa using runsWithin_eqWord (runsWithin_headBit hv0)
              (runsWithin_constWord A [] ((true :: xs) :: (true :: b :: ws) :: env) [true])
          have htail :=
            runsWithin_tailWord (runsWithin_var A [] ((true :: xs) :: (true :: b :: ws) :: env) 1)
          have hbody := runsWithin_consBit true (runsWithin_tailWord htail)
          have hin2 : RunsWithin A 7 [] ((true :: xs) :: (true :: b :: ws) :: env)
              (.ite (.tailWord (.var 1))
                (.consBit true (.tailWord (.tailWord (.var 1))))
                (.constWord [])) (.ok (true :: ws)) [] := by
            simpa using runsWithin_ite (e := .constWord []) htail hbody
          have hin1 : RunsWithin A 12 [] ((true :: xs) :: (true :: b :: ws) :: env)
              (.ite (.eqWord (.headBit (.var 0)) (.constWord [true]))
                (.ite (.tailWord (.var 1))
                  (.consBit true (.tailWord (.tailWord (.var 1))))
                  (.constWord []))
                (.constWord [])) (.ok (true :: ws)) [] := by
            simpa using runsWithin_ite (e := .constWord []) hcond hin2
          have hout : RunsWithin A 14 [] ((true :: xs) :: (true :: b :: ws) :: env)
              checkUnaryStep2 (.ok (true :: ws)) [] := by
            simpa [checkUnaryStep2] using
              runsWithin_ite (e := .constWord [])
                (runsWithin_var A [] ((true :: xs) :: (true :: b :: ws) :: env) 1) hin1
          exact hout.mono (by omega)
        obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := hstep2.eval_ge (by simp at hfuel; omega : 15 ≤ r₁)
        obtain ⟨v, r₃, heq₃, hspec⟩ := ih ws r₂ (by simp at hfuel; omega)
        refine ⟨v, r₃, ?_, by simpa using hspec⟩
        simp only [List.length_cons, evalIter2, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂,
          Nat.min_eq_left hr₂le, heq₃, List.append_nil]

/-- Concrete `NPOracleMach` verifier term for `L_gen G`: checks `x` is all `true` of the same
length as `w`, then queries `G w`. -/
def lgenVerifierTerm : OracleTerm :=
  .ite checkUnarySameLenTerm (.query (.var 1)) (.constWord [])

/-- Concrete `NPOracleMach` deciding `L_gen G` for every oracle `G`. -/
def lgenNPMach : NPOracleMach where
  term := lgenVerifierTerm
  c := 30
  d := 1
  wc := 1
  wd := 1

/-- Exact verification characterization for `lgenNPMach`. -/
theorem npVerifies_lgenNPMach (G : Oracle) (x w : Word) :
    npVerifies lgenNPMach G x w = true ↔
      x.all (· == true) = true ∧ x.length = w.length ∧ G w = true := by
  obtain ⟨v, r_it, hit_eq, hit_spec⟩ :=
    evalIter2_checkUnarySameLen_spec G [x, w] x w (20 * x.length) le_rfl
  have hiter_run : RunsWithin G (20 * x.length + 5) [] [x, w]
      (.iter2 (.var 0) (.var 0) (.consBit true (.var 1)) (.tailWord (.var 0)) checkUnaryStep2)
      (.ok v) [] := by
    have h1 : RunsWithin G 1 [] [x, w] (.var 0) (.ok x) [] := runsWithin_var G [] [x, w] 0
    have h2 : RunsWithin G 1 [] [x, w] (.var 0) (.ok x) [] := runsWithin_var G [] [x, w] 0
    have h3 : RunsWithin G 2 [] [x, w] (.consBit true (.var 1)) (.ok (true :: w)) [] :=
      runsWithin_consBit true (runsWithin_var G [] [x, w] 1)
    obtain ⟨r₁, hr₁ge, hr₁le, heq₁⟩ := h1.eval_ge (by omega : 1 ≤ 20 * x.length + 4)
    obtain ⟨r₂, hr₂ge, hr₂le, heq₂⟩ := h2.eval_ge (by omega : 1 ≤ r₁)
    obtain ⟨r₃, hr₃ge, hr₃le, heq₃⟩ := h3.eval_ge (by omega : 2 ≤ r₂)
    have hit' := (evalTerm_and_iter_fuel_add G (r₃ - 20 * x.length) (20 * x.length)).2
      [] [x, w] _ _ x.length x (true :: w) (.ok v) r_it [] (ok_ne_timeout _) hit_eq
    have hadd : 20 * x.length + (r₃ - 20 * x.length) = r₃ := by omega
    rw [hadd] at hit'
    refine ⟨ok_ne_timeout _, r_it + (r₃ - 20 * x.length), ?_⟩
    simp only [evalTerm, bindEval, heq₁, Nat.min_eq_left hr₁le, heq₂, Nat.min_eq_left hr₂le,
      heq₃, Nat.min_eq_left hr₃le, hit', List.nil_append]
  have hchk : RunsWithin G (20 * x.length + 9) [] [x, w] checkUnarySameLenTerm
      (.ok (if v == [true] then [true] else [])) [] := by
    have heq_w : RunsWithin G 3 [] (v :: [x, w]) (.eqWord (.var 0) (.constWord [true]))
        (.ok (if v == [true] then [true] else [])) [] := by
      simpa using runsWithin_eqWord (runsWithin_var G [] (v :: [x, w]) 0)
        (runsWithin_constWord G [] (v :: [x, w]) [true])
    have hlet := runsWithin_letIn hiter_run heq_w
    simpa [checkUnarySameLenTerm] using hlet.mono (by omega)
  have hclk : 20 * x.length + 13 ≤ lgenNPMach.clock x.length := by
    unfold lgenNPMach NPOracleMach.clock; simp; omega
  by_cases hv : v = [true]
  · have hchk_t : RunsWithin G (20 * x.length + 9) [] [x, w] checkUnarySameLenTerm
        (.ok [true]) [] := by simpa [hv] using hchk
    have hq : RunsWithin G 2 [] [x, w] (.query (.var 1))
        (.ok (if G w then [true] else [])) [w] := by
      simpa using runsWithin_query (runsWithin_var G [] [x, w] 1)
    have htot : RunsWithin G (20 * x.length + 12) [] [x, w] lgenVerifierTerm
        (.ok (if G w then [true] else [])) [w] := by
      simpa [lgenVerifierTerm] using runsWithin_ite (e := .constWord []) hchk_t hq
    obtain ⟨r', _, _, heq'⟩ := htot.eval_ge (by omega : 20 * x.length + 12 ≤ lgenNPMach.clock x.length)
    unfold npVerifies evalNP
    change (match (evalTerm G (lgenNPMach.clock x.length) [] [x, w] lgenVerifierTerm).1 with
      | .ok (_ :: _) => true | _ => false) = true ↔ _
    rw [heq']
    have hxy := hit_spec.mp hv
    cases hGw : G w with
    | true => simp only [ite_true, true_iff]; exact ⟨hxy.1, hxy.2, trivial⟩
    | false => simp only [Bool.false_eq_true, ite_false, false_iff, not_and]; intro _ _ h; cases h
  · have hbeq : (v == [true]) = false := beq_false_of_ne hv
    have hchk_f : RunsWithin G (20 * x.length + 9) [] [x, w] checkUnarySameLenTerm
        (.ok []) [] := by simpa [hbeq] using hchk
    have htot : RunsWithin G (20 * x.length + 11) [] [x, w] lgenVerifierTerm (.ok []) [] := by
      simpa [lgenVerifierTerm] using
        runsWithin_ite (t := .query (.var 1)) hchk_f (runsWithin_constWord G [] [x, w] [])
    obtain ⟨r', _, _, heq'⟩ := htot.eval_ge (by omega : 20 * x.length + 11 ≤ lgenNPMach.clock x.length)
    unfold npVerifies evalNP
    change (match (evalTerm G (lgenNPMach.clock x.length) [] [x, w] lgenVerifierTerm).1 with
      | .ok (_ :: _) => true | _ => false) = true ↔ _
    rw [heq']
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hall hlen _; exact hv (hit_spec.mpr ⟨hall, hlen⟩)

/-- For every oracle `G`, `L_gen G` belongs to `NP^G`. -/
theorem L_gen_in_NPRel (G : Oracle) : InNPRel G (L_gen G) := by
  refine ⟨lgenNPMach, fun x => ?_⟩
  rw [L_gen_eq_true_iff]; unfold npAccepts
  constructor
  · rintro ⟨w, _, hwv⟩
    obtain ⟨hall, hlen, hGw⟩ := (npVerifies_lgenNPMach G x w).mp hwv
    exact ⟨hall, w, hlen.symm, hGw⟩
  · rintro ⟨hall, w, hlen, hGw⟩
    refine ⟨w, ?_, (npVerifies_lgenNPMach G x w).mpr ⟨hall, hlen.symm, hGw⟩⟩
    unfold lgenNPMach NPOracleMach.witBound; simp; omega

/-- **Unconditional Generic Separation (`NP^G ≠ co-NP^G`)**: for every 1-generic oracle `G`,
`L_gen G ∉ co-NP^G`. -/
theorem bi87_generic_L_gen_not_in_CoNPRel {G : Oracle} (hG : IsGenericOracle G) :
    ¬ InCoNPRel G (L_gen G) := by
  rintro ⟨M, hM⟩
  let k := encodeNPMach M
  have hmeet := hG (7 * k)
  have hreq : genericReqFamily (7 * k) = sepCoNPSet M := by
    unfold genericReqFamily
    have hm : (7 * k) % 7 = 0 := by omega
    have hd : (7 * k) / 7 = k := by omega
    simp [hm, hd, k, decodeNPMach_encodeNPMach]
  rw [hreq] at hmeet
  obtain ⟨τ, hGτ, hforce⟩ := hmeet
  exact hforce G hGτ (fun x => by
    rw [hM x]
    cases hLx : L_gen G x <;> simp [hLx])

/-- **Unconditional Generic Separation (`P^G ≠ NP^G`)**: for every 1-generic oracle `G`,
`L_gen G ∉ P^G`. -/
theorem bi87_generic_L_gen_not_in_PRel {G : Oracle} (hG : IsGenericOracle G) :
    ¬ InPRel G (L_gen G) :=
  fun hP => bi87_generic_L_gen_not_in_CoNPRel hG (inPRel_subset_inCoNPRel hP)

/-- **Flagship Unconditional Blum–Impagliazzo Generic Separation**:
For every 1-generic oracle `G` (even if `P = NP` in the unrelativized world):
1. `P^G ⊆ NP^G`,
2. `P^G ⊊ NP^G` (witnessed by `L_gen G`), and
3. `NP^G ≠ co-NP^G` (witnessed by `L_gen G ∈ NP^G \ co-NP^G`). -/
theorem bi87_generic_P_strict_subset_NP_and_NP_ne_coNP {G : Oracle} (hG : IsGenericOracle G) :
    (∀ L : Word → Bool, InPRel G L → InNPRel G L) ∧
    (∃ L : Word → Bool, InNPRel G L ∧ ¬ InPRel G L) ∧
    (∃ L : Word → Bool, InNPRel G L ∧ ¬ InCoNPRel G L) :=
  ⟨fun _ h => inPRel_subset_inNPRel h,
    ⟨L_gen G, L_gen_in_NPRel G, bi87_generic_L_gen_not_in_PRel hG⟩,
    ⟨L_gen G, L_gen_in_NPRel G, bi87_generic_L_gen_not_in_CoNPRel hG⟩⟩

end PNP.BI87FiniteConditionsAndGenericForcingCore
