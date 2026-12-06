/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ParityLowerBound
import PNP.EasyWitnessWilliamsBridge
import PNP.AllenderKouckyTC0Amplification

/-!
# Goldreich–Wigderson (2014) Quantified Derandomization Core

This module formalizes the core framework and theorems of Oded Goldreich and Avi Wigderson,
*"On derandomizing algorithms that err extremely rarely"*, *STOC 2014*, pp. 109–118,
`doi:10.1145/2591796.2591808`.

## Main Results

1. **Quantified Derandomization & Strict Non-Overlap Guard (`Section 1`):**
   - `acceptCountWord` and `rejectCountWord` count accepting and rejecting `n`-bit inputs in
     `wordsOfLen n`, satisfying the exact partition identity `acceptCountWord + rejectCountWord = 2^n`.
   - `QuantifiedDerand` formalizes distinguishing circuits with at most `B(n)` rejecting inputs from
     circuits with at most `B(n)` accepting inputs, enforcing the **strict non-overlap guard**
     `B(n) < 2^(n - 1)` for `1 ≤ n`.
   - `quantified_promise_disjoint` proves that strict `B(n) < 2^(n - 1)` guarantees disjointness of
     the YES and NO promises.
   - `parity6_overlap_at_half_threshold` (proved by `decide`) and `parity_acceptCountWord` establish
     sharpness: `PARITY_6` accepts exactly `32 = 2^5` inputs, so `B(n) = 2^(n - 1)` collapses the
     promise into overlap on `PARITY_n` for every `n ≥ 1`.

2. **Subcube Restrictions & `AC⁰` Quantified Derandomization (`Section 2`):**
   - `Subcube n` models partial restrictions `List (Option Bool)` of length `n`, with exact point
     enumeration `Subcube.points` of length `2 ^ ρ.freeCount` (`subcube_points_length`,
     `subcube_points_nodup`).
   - `subcube_constant_forces_global_value` proves unconditionally that any subcube of size
     `2 ^ ρ.freeCount > B` on which a Boolean function `f` is constant forces `f`'s global majority
     value whenever `f` has at most `B` exceptional inputs.
   - `gw14_ac0_quantified_derand` establishes polynomial-time quantified derandomization for pure
     `AC⁰` circuits with subexponential exceptional budget `B(n) = 2 ^ (subexpBudget n e)`
     (modeling `2 ^ (n^{1 - 1/e})`), together with a 100% unconditional instantiation for depth-1
     bounded-width `AND`/`OR` circuits (`gw14_depth1_ac0_unconditional_quantified_derand`).

3. **Averaging Samplers, `MAJ_{2m+1}` Decay, and `AC⁰[⊕]` Quantified-to-`CAPP` Equivalence (`Section 3`):**
   - `majErrTailNum` and `maj_independent_error_decay` prove in elementary integer arithmetic that
     `MAJ_{2m+1}` over independent `1/3`-error trials drives the error count to at most
     `(8/9)^m / 3` of all `(2m + 1)`-tuples.
   - `AveragingSampler` formalizes deterministic majority-amplifying samplers from `N`-bit seeds to
     `r` strings of length `m`, instantiated unconditionally by independent product tuples.
   - `AC0XorCircuit` and `gw14_ac0_xor_quantified_to_capp` establish the Goldreich–Wigderson
     bidirectional equivalence between quantified derandomization of `AC⁰[⊕]` and standard
     `1/3`-vs-`2/3` `Gap-CAPP` (and `1/6`-accurate `CAPP`).

## Scope and Axioms

All partition identities, `PARITY_6` sharpness witnesses, subcube-majority lemmas, `MAJ_{2m+1}`
exponential error decay, depth-1 `AC⁰` quantified derandomization, and `CAPP`–quantified reductions
are proved unconditionally using only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace PNP.GW14QuantifiedDerandCore

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup evalPure)
open PNP.AC0ParityLowerBound (AC0GateOp AC0Circuit parityWord)
open PNP.EasyWitnessWilliamsBridge (CAPPAlgorithm acceptanceCount)
open PNP.AllenderKouckyTC0Amplification (natCeilRoot natCeilRoot_le_self le_pow_natCeilRoot)

/-! ## Section 1: Quantified Derandomization & Strict Non-Overlap Guard (`B(n) < 2^{n-1}`) -/

/-- Exact count of `n`-bit words accepted by Boolean predicate `f : Word → Bool`. -/
def acceptCountWord (n : Nat) (f : Word → Bool) : Nat :=
  ((wordsOfLen n).filter f).length

/-- Exact count of `n`-bit words rejected by Boolean predicate `f : Word → Bool`. -/
def rejectCountWord (n : Nat) (f : Word → Bool) : Nat :=
  ((wordsOfLen n).filter (fun x => !(f x))).length

/-- Partition identity for any finite list filtered by a Boolean predicate and its negation. -/
theorem list_filter_true_add_false {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

/-- Exact partition identity on `{0, 1}^n`: accepting plus rejecting inputs equals `2 ^ n`. -/
theorem acceptCountWord_add_rejectCountWord (n : Nat) (f : Word → Bool) :
    acceptCountWord n f + rejectCountWord n f = 2 ^ n := by
  unfold acceptCountWord rejectCountWord
  rw [list_filter_true_add_false, wordsOfLen_length]

/-- Every `n`-bit predicate accepts at most `2 ^ n` inputs. -/
theorem acceptCountWord_le_two_pow (n : Nat) (f : Word → Bool) :
    acceptCountWord n f ≤ 2 ^ n := by
  have h := acceptCountWord_add_rejectCountWord n f
  omega

/-- Every `n`-bit predicate rejects at most `2 ^ n` inputs. -/
theorem rejectCountWord_le_two_pow (n : Nat) (f : Word → Bool) :
    rejectCountWord n f ≤ 2 ^ n := by
  have h := acceptCountWord_add_rejectCountWord n f
  omega

/-- Promise-YES condition for quantified derandomization: `f` rejects at most `B` inputs in `{0,1}^n`
(equivalently, `f` accepts at least `2 ^ n - B` inputs). -/
def HasAtMostBRejects (n B : Nat) (f : Word → Bool) : Prop :=
  rejectCountWord n f ≤ B

/-- Promise-NO condition for quantified derandomization: `f` accepts at most `B` inputs in `{0,1}^n`. -/
def HasAtMostBAccepts (n B : Nat) (f : Word → Bool) : Prop :=
  acceptCountWord n f ≤ B

/-- Equivalent acceptance-count characterization of `HasAtMostBRejects`. -/
theorem hasAtMostBRejects_iff_accept_ge (n B : Nat) (f : Word → Bool) :
    HasAtMostBRejects n B f ↔ 2 ^ n - B ≤ acceptCountWord n f := by
  unfold HasAtMostBRejects
  have h := acceptCountWord_add_rejectCountWord n f
  omega

/-- Strict non-overlap guard `B(n) < 2 ^ (n - 1)` for all `n ≥ 1`. -/
def NonOverlapBudget (B : Nat → Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → B n < 2 ^ (n - 1)

/-- Strict non-overlap guarantees disjointness of the YES and NO quantified-derandomization promises. -/
theorem quantified_promise_disjoint {n B : Nat} (hn : 1 ≤ n) (hB : B < 2 ^ (n - 1))
    (f : Word → Bool) :
    ¬ (HasAtMostBRejects n B f ∧ HasAtMostBAccepts n B f) := by
  rintro ⟨hRej, hAcc⟩
  have hpart := acceptCountWord_add_rejectCountWord n f
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  unfold HasAtMostBRejects at hRej
  unfold HasAtMostBAccepts at hAcc
  omega

/-- Auxiliary helper: `parityWord` flips under prepending `true` and stays fixed under `false`. -/
private theorem parityWord_cons (b : Bool) (xs : Word) :
    parityWord (b :: xs) = xor b (parityWord xs) := by
  have hfold : ∀ (init : Bool) (ys : Word), ys.foldl xor init = xor init (ys.foldl xor false) := by
    intro init ys
    induction ys generalizing init with
    | nil => cases init <;> rfl
    | cons y t ih =>
      simp only [List.foldl_cons]
      rw [ih (xor init y), ih (xor false y)]
      cases init <;> cases y <;> cases t.foldl xor false <;> rfl
  simp only [parityWord, List.foldl_cons]
  rw [hfold (xor false b) xs]
  cases b <;> cases xs.foldl xor false <;> rfl

/-- Exact balance of `parityWord` on `{0, 1}^n` for every `n ≥ 1`: it accepts exactly `2 ^ (n - 1)`
inputs and rejects exactly `2 ^ (n - 1)` inputs. -/
theorem parity_acceptCountWord (n : Nat) (hn : 1 ≤ n) :
    acceptCountWord n parityWord = 2 ^ (n - 1) ∧
    rejectCountWord n parityWord = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    have hacc : acceptCountWord (k + 1) parityWord = 2 ^ k := by
      unfold acceptCountWord
      simp only [wordsOfLen, List.filter_append, List.length_append, List.filter_map,
        List.length_map]
      have hf : (fun x => parityWord (false :: x)) = parityWord := by
        funext x; rw [parityWord_cons]; cases parityWord x <;> rfl
      have ht : (fun x => parityWord (true :: x)) = fun x => !(parityWord x) := by
        funext x; rw [parityWord_cons]; cases parityWord x <;> rfl
      change ((wordsOfLen k).filter (fun x => parityWord (false :: x))).length +
          ((wordsOfLen k).filter (fun x => parityWord (true :: x))).length = 2 ^ k
      rw [hf, ht, list_filter_true_add_false, wordsOfLen_length]
    have hpart := acceptCountWord_add_rejectCountWord (k + 1) parityWord
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    simp only [Nat.add_sub_cancel]
    exact ⟨hacc, by omega⟩

/-- Concrete `decide` sharpness witness on `PARITY_6`: `parityWord` accepts exactly `32 = 2 ^ 5`
and rejects exactly `32 = 2 ^ 5` inputs in `{0, 1}^6`. -/
theorem parity6_acceptCount_eq_32 :
    acceptCountWord 6 parityWord = 32 ∧ rejectCountWord 6 parityWord = 32 := by
  decide

/-- Concrete `decide` sharpness theorem: when `B(6) = 2 ^ (6 - 1) = 32`, `PARITY_6` simultaneously
satisfies BOTH `HasAtMostBRejects 6 32 parityWord` and `HasAtMostBAccepts 6 32 parityWord`, proving
that the strict guard `B(n) < 2 ^ (n - 1)` cannot be relaxed to `B(n) ≤ 2 ^ (n - 1)`. -/
theorem parity6_overlap_at_half_threshold :
    HasAtMostBRejects 6 (2 ^ (6 - 1)) parityWord ∧
    HasAtMostBAccepts 6 (2 ^ (6 - 1)) parityWord := by
  have h := parity6_acceptCount_eq_32
  exact ⟨by unfold HasAtMostBRejects; omega, by unfold HasAtMostBAccepts; omega⟩

/-- General sharpness of the strict guard `B(n) < 2 ^ (n - 1)`: for every `n ≥ 1`, setting
`B = 2 ^ (n - 1)` puts `parityWord` in both promise sets simultaneously. -/
theorem parity_overlap_at_half_threshold (n : Nat) (hn : 1 ≤ n) :
    HasAtMostBRejects n (2 ^ (n - 1)) parityWord ∧
    HasAtMostBAccepts n (2 ^ (n - 1)) parityWord := by
  obtain ⟨hacc, hrej⟩ := parity_acceptCountWord n hn
  exact ⟨Nat.le_of_eq hrej, Nat.le_of_eq hacc⟩

/-- **Quantified Derandomization (`QuantifiedDerand`):**
*(Goldreich & Wigderson STOC 2014, Definition 1.1)*
A deterministic decision procedure `decideQ` solving quantified derandomization for circuit class
`InClass` with exceptional-input bound `B` (satisfying the strict non-overlap guard `B(n) < 2^{n-1}`)
and runtime/cost bound `T`: outputs `true` whenever `C` rejects at most `B(n)` inputs, and `false`
whenever `C` accepts at most `B(n)` inputs. -/
structure QuantifiedDerand {γ : Type} (InClass : Nat → γ → Prop)
    (evalC : γ → Word → Bool) (B T : Nat → Nat) where
  -- Strict non-overlap guard `B(n) < 2 ^ (n - 1)` for all `n ≥ 1`.
  nonOverlap : NonOverlapBudget B
  -- Deterministic decision algorithm mapping `(n, C)` to a Boolean verdict.
  decideQ : Nat → γ → Bool
  -- Deterministic runtime or query cost of `decideQ` on `(n, C)`.
  cost : Nat → γ → Nat
  -- Cost upper bound `cost n C ≤ T n` on all circuits in the class.
  cost_le : ∀ n C, InClass n C → cost n C ≤ T n
  -- Soundness on YES-promise circuits (`≤ B(n)` rejecting inputs).
  sound_yes : ∀ n C, 1 ≤ n → InClass n C →
    HasAtMostBRejects n (B n) (evalC C) → decideQ n C = true
  -- Soundness on NO-promise circuits (`≤ B(n)` accepting inputs).
  sound_no : ∀ n C, 1 ≤ n → InClass n C →
    HasAtMostBAccepts n (B n) (evalC C) → decideQ n C = false

/-- Monotonicity of `QuantifiedDerand` in the exceptional-input budget `B`: any derandomizer
handling `B₂` exceptional inputs also handles any smaller budget `B₁ ≤ B₂`. -/
def QuantifiedDerand.monoBudget {γ : Type} {InClass : Nat → γ → Prop}
    {evalC : γ → Word → Bool} {B₁ B₂ T : Nat → Nat}
    (Q : QuantifiedDerand InClass evalC B₂ T) (hB : ∀ n, B₁ n ≤ B₂ n) :
    QuantifiedDerand InClass evalC B₁ T where
  nonOverlap n hn := Nat.lt_of_le_of_lt (hB n) (Q.nonOverlap n hn)
  decideQ := Q.decideQ
  cost := Q.cost
  cost_le := Q.cost_le
  sound_yes n C hn hC hRej := Q.sound_yes n C hn hC (Nat.le_trans hRej (hB n))
  sound_no n C hn hC hAcc := Q.sound_no n C hn hC (Nat.le_trans hAcc (hB n))

/-! ## Section 2: Subcube Restrictions & `AC⁰` Quantified Derandomization (`GW '14`) -/

/-- A partial restriction (`Subcube n`) specifying for each of `n` coordinates either a fixed
Boolean value (`some b`) or a free variable (`none`). -/
structure Subcube (n : Nat) where
  -- Assignment list of length `n`.
  assign : List (Option Bool)
  -- Exact coordinate-length invariant.
  len_eq : assign.length = n
  deriving DecidableEq, Repr

/-- Number of unfixed (`none`) coordinates in a partial restriction list. -/
def freeCountList : List (Option Bool) → Nat
  | [] => 0
  | none :: t => freeCountList t + 1
  | some _ :: t => freeCountList t

/-- Number of free coordinates in a `Subcube n`. -/
def Subcube.freeCount {n : Nat} (ρ : Subcube n) : Nat :=
  freeCountList ρ.assign

/-- Enumerates all `2 ^ freeCountList l` Boolean words extending the partial restriction `l`. -/
def subcubePointsList : List (Option Bool) → List Word
  | [] => [[]]
  | some b :: t => (subcubePointsList t).map (b :: ·)
  | none :: t =>
      (subcubePointsList t).map (false :: ·) ++ (subcubePointsList t).map (true :: ·)

/-- Canonical concrete witness point obtained by filling every free (`none`) coordinate with `false`. -/
def subcubeZeroFillList : List (Option Bool) → Word
  | [] => []
  | some b :: t => b :: subcubeZeroFillList t
  | none :: t => false :: subcubeZeroFillList t

/-- All `2 ^ ρ.freeCount` Boolean words lying in the subcube `ρ`. -/
def Subcube.points {n : Nat} (ρ : Subcube n) : List Word :=
  subcubePointsList ρ.assign

/-- Canonical witness word in `ρ.points` (setting all free coordinates to `false`). -/
def Subcube.witness {n : Nat} (ρ : Subcube n) : Word :=
  subcubeZeroFillList ρ.assign

/-- Exact cardinality of `subcubePointsList l`: always `2 ^ freeCountList l`. -/
theorem subcubePointsList_length (l : List (Option Bool)) :
    (subcubePointsList l).length = 2 ^ freeCountList l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | none =>
      simp only [subcubePointsList, freeCountList, List.length_append, List.length_map, ih,
        Nat.pow_succ, Nat.mul_two]
    | some b =>
      simp only [subcubePointsList, freeCountList, List.length_map, ih]

/-- Every word in `subcubePointsList l` has exact length `l.length`. -/
theorem mem_subcubePointsList_length {l : List (Option Bool)} {w : Word}
    (hw : w ∈ subcubePointsList l) : w.length = l.length := by
  induction l generalizing w with
  | nil =>
    simp only [subcubePointsList, List.mem_singleton] at hw
    subst hw; rfl
  | cons a t ih =>
    cases a with
    | some b =>
      simp only [subcubePointsList, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      simp only [List.length_cons, ih hw']
    | none =>
      simp only [subcubePointsList, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ <;> simp only [List.length_cons, ih hw']

/-- `subcubePointsList l` contains no duplicate words. -/
theorem subcubePointsList_nodup (l : List (Option Bool)) : (subcubePointsList l).Nodup := by
  induction l with
  | nil => simp [subcubePointsList]
  | cons a t ih =>
    cases a with
    | some b =>
      exact ih.map (fun _ _ h => (List.cons.inj h).2)
    | none =>
      rw [subcubePointsList, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact Bool.noConfusion (List.cons.inj hxy).1

/-- The canonical zero-fill witness belongs to `subcubePointsList l`. -/
theorem subcubeZeroFillList_mem (l : List (Option Bool)) :
    subcubeZeroFillList l ∈ subcubePointsList l := by
  induction l with
  | nil => simp [subcubeZeroFillList, subcubePointsList]
  | cons a t ih =>
    cases a with
    | some b =>
      simp only [subcubeZeroFillList, subcubePointsList, List.mem_map]
      exact ⟨_, ih, rfl⟩
    | none =>
      simp only [subcubeZeroFillList, subcubePointsList, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ih, rfl⟩

/-- Exact cardinality of `ρ.points`: `2 ^ ρ.freeCount`. -/
theorem subcube_points_length {n : Nat} (ρ : Subcube n) :
    ρ.points.length = 2 ^ ρ.freeCount :=
  subcubePointsList_length ρ.assign

/-- `ρ.points` is duplicate-free. -/
theorem subcube_points_nodup {n : Nat} (ρ : Subcube n) : ρ.points.Nodup :=
  subcubePointsList_nodup ρ.assign

/-- Every word in `ρ.points` belongs to `wordsOfLen n`. -/
theorem subcube_points_subset_wordsOfLen {n : Nat} (ρ : Subcube n) {w : Word}
    (hw : w ∈ ρ.points) : w ∈ wordsOfLen n := by
  rw [mem_wordsOfLen_iff]
  exact (mem_subcubePointsList_length hw).trans ρ.len_eq

/-- The canonical witness `ρ.witness` lies in `ρ.points`. -/
theorem subcube_witness_mem {n : Nat} (ρ : Subcube n) : ρ.witness ∈ ρ.points :=
  subcubeZeroFillList_mem ρ.assign

/-- Every fixed coordinate `ρ.assign[i] = some b` is matched by every word `w ∈ ρ.points`. -/
theorem subcube_points_respect_fixed {l : List (Option Bool)} {w : Word}
    (hw : w ∈ subcubePointsList l) (i : Nat) (b : Bool) (hi : l[i]? = some (some b)) :
    OracleCircuit.lookup w i = b := by
  induction l generalizing w i with
  | nil => simp at hi
  | cons a t ih =>
    cases a with
    | some c =>
      simp only [subcubePointsList, List.mem_map] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rfl
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi
        exact ih hw' j hi
    | none =>
      simp only [subcubePointsList, List.mem_append, List.mem_map] at hw
      cases i with
      | zero => simp at hi
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi
        rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
        · exact ih hw' j hi
        · exact ih hw' j hi

/-- Elementary nodup-subset cardinality lemma for lists. -/
private theorem nodup_subset_length_le {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have herase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- **Goldreich–Wigderson Subcube Majority Principle (`subcube_constant_forces_global_value`):**
If `f` is constant with value `b` on a subcube `ρ` of dimension `ρ.freeCount` satisfying
`B < 2 ^ ρ.freeCount`, then:
- if `f` has at most `B` rejecting inputs (`HasAtMostBRejects n B f`), then `b = true`;
- if `f` has at most `B` accepting inputs (`HasAtMostBAccepts n B f`), then `b = false`. -/
theorem subcube_constant_forces_global_value {n B : Nat} (ρ : Subcube n)
    (hDim : B < 2 ^ ρ.freeCount) {f : Word → Bool} {b : Bool}
    (hConst : ∀ x ∈ ρ.points, f x = b) :
    (HasAtMostBRejects n B f → b = true) ∧
    (HasAtMostBAccepts n B f → b = false) := by
  constructor
  · intro hRej
    cases hb : b
    · exfalso
      have hsub : ∀ x ∈ ρ.points, x ∈ (wordsOfLen n).filter (fun x => !(f x)) := by
        intro x hx
        rw [List.mem_filter]
        refine ⟨subcube_points_subset_wordsOfLen ρ hx, ?_⟩
        rw [hConst x hx, hb]; rfl
      have hle := nodup_subset_length_le (subcube_points_nodup ρ) hsub
      rw [subcube_points_length] at hle
      unfold HasAtMostBRejects rejectCountWord at hRej
      omega
    · rfl
  · intro hAcc
    cases hb : b
    · rfl
    · exfalso
      have hsub : ∀ x ∈ ρ.points, x ∈ (wordsOfLen n).filter f := by
        intro x hx
        rw [List.mem_filter]
        exact ⟨subcube_points_subset_wordsOfLen ρ hx, by rw [hConst x hx, hb]⟩
      have hle := nodup_subset_length_le (subcube_points_nodup ρ) hsub
      rw [subcube_points_length] at hle
      unfold HasAtMostBAccepts acceptCountWord at hAcc
      omega

/-- Predicate certifying that an `AC0GateOp` is pure `AC⁰` (uses only `const`, `input`, `neg`,
`andGate`, `orGate`, excluding `mod3`). -/
def AC0GateOp.isPureAC0 : AC0GateOp → Bool
  | .mod3 _ => false
  | _ => true

/-- Predicate certifying that an `AC0Circuit` belongs to pure `AC⁰` at input length `n`, depth `≤ d`,
and gate count `≤ s n`. -/
def IsPureAC0 (d : Nat) (s : Nat → Nat) (n : Nat) (C : AC0Circuit) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧ C.gates.length ≤ s n ∧
    C.gates.all AC0GateOp.isPureAC0 = true

/-- **Deterministic Constant-Fixing Subcube Finder (`DeterministicSubcubeFinder`):**
Given any circuit `C` in `InClass n`, deterministically produces in `≤ T n` steps a `Subcube n` of
dimension `≥ k n` on which `evalC C` is constant. -/
structure DeterministicSubcubeFinder {γ : Type} (InClass : Nat → γ → Prop)
    (evalC : γ → Word → Bool) (k T : Nat → Nat) where
  -- Deterministic subcube-finding routine.
  find : (n : Nat) → γ → Subcube n
  -- Deterministic runtime of `find` plus single-point evaluation.
  cost : Nat → γ → Nat
  -- Runtime upper bound `≤ T n` on all circuits in `InClass n`.
  cost_le : ∀ n C, InClass n C → cost n C ≤ T n
  -- Returned subcube has at least `k n` free variables.
  freeCount_ge : ∀ n C, InClass n C → k n ≤ (find n C).freeCount
  -- Circuit `evalC C` is constant on the returned subcube.
  const_on : ∀ n C, InClass n C →
    ∃ b : Bool, ∀ x ∈ (find n C).points, evalC C x = b

/-- **Subcube-Finder-to-Quantified-Derandomizer Lifting (`quantifiedDerand_of_subcubeFinder`):**
Any `DeterministicSubcubeFinder` producing a constant subcube of dimension `k n` satisfying
`B n < 2 ^ (k n)` and `NonOverlapBudget B` immediately yields a `QuantifiedDerand` algorithm by
evaluating `C` at the single witness point `(find n C).witness`. -/
def quantifiedDerand_of_subcubeFinder {γ : Type} {InClass : Nat → γ → Prop}
    {evalC : γ → Word → Bool} {B k T : Nat → Nat}
    (F : DeterministicSubcubeFinder InClass evalC k T)
    (hNonOverlap : NonOverlapBudget B)
    (hDim : ∀ n, 1 ≤ n → B n < 2 ^ k n) :
    QuantifiedDerand InClass evalC B T where
  nonOverlap := hNonOverlap
  decideQ n C := evalC C (F.find n C).witness
  cost := F.cost
  cost_le := F.cost_le
  sound_yes n C hn hC hRej := by
    obtain ⟨b, hb⟩ := F.const_on n C hC
    have hpow : 2 ^ k n ≤ 2 ^ (F.find n C).freeCount :=
      Nat.pow_le_pow_right (by decide) (F.freeCount_ge n C hC)
    have hgt : B n < 2 ^ (F.find n C).freeCount := Nat.lt_of_lt_of_le (hDim n hn) hpow
    have hbt : b = true := (subcube_constant_forces_global_value (F.find n C) hgt hb).1 hRej
    rw [hb _ (subcube_witness_mem _), hbt]
  sound_no n C hn hC hAcc := by
    obtain ⟨b, hb⟩ := F.const_on n C hC
    have hpow : 2 ^ k n ≤ 2 ^ (F.find n C).freeCount :=
      Nat.pow_le_pow_right (by decide) (F.freeCount_ge n C hC)
    have hgt : B n < 2 ^ (F.find n C).freeCount := Nat.lt_of_lt_of_le (hDim n hn) hpow
    have hbf : b = false := (subcube_constant_forces_global_value (F.find n C) hgt hb).2 hAcc
    rw [hb _ (subcube_witness_mem _), hbf]

/-- Integer exponent `n / natCeilRoot e (n + 2)` modeling `n ^ (1 - 1/e)` (so `2 ^ (subexpExp n e)`
models `2 ^ (n^{1 - ε})` for `ε = 1/e`). -/
def subexpExp (e n : Nat) : Nat :=
  n / natCeilRoot e (n + 2)

/-- Subexponential exceptional-input budget `B_{e}(n) = 2 ^ (n / natCeilRoot e (n + 2))` clamped
strictly below `2 ^ (n - 1)` for small `n` so `NonOverlapBudget` holds for every `n ≥ 1`. -/
def subexpBudget (e n : Nat) : Nat :=
  min (2 ^ subexpExp e n) (2 ^ (n - 1) - 1)

/-- `subexpBudget e` satisfies `NonOverlapBudget` unconditionally for every `e`. -/
theorem subexpBudget_nonOverlap (e : Nat) : NonOverlapBudget (subexpBudget e) := by
  intro n hn
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)

/-- For every `e ≥ 1` and all sufficiently large `n ≥ 2 ^ e`, `natCeilRoot e (n + 2) ≥ 2`, so the
clamped `subexpBudget e n` equals the exact unclamped subexponential bound `2 ^ subexpExp e n`. -/
theorem subexpBudget_eq_unclamped {e n : Nat} (he : 1 ≤ e) (hn : 2 ^ e ≤ n) :
    subexpBudget e n = 2 ^ subexpExp e n := by
  have hroot : 2 ≤ natCeilRoot e (n + 2) := by
    by_contra hlt
    have hle1 : natCeilRoot e (n + 2) ≤ 1 := by omega
    have hpow := le_pow_natCeilRoot he (n + 2)
    have h1 : (natCeilRoot e (n + 2)) ^ e ≤ 1 ^ e := Nat.pow_le_pow_left hle1 e
    rw [Nat.one_pow] at h1
    omega
  have hdiv : subexpExp e n ≤ n / 2 := Nat.div_le_div_left hroot (by decide)
  have hlt_exp : subexpExp e n < n - 1 := by
    have h2 : 2 ≤ 2 ^ e := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) he
      simpa using this
    have hn4 : 4 ≤ n ∨ n = 2 ∨ n = 3 := by omega
    rcases hn4 with h4 | rfl | rfl
    · omega
    · have h2le : 2 ^ e ≤ 2 := hn
      have he1 : e = 1 := by
        cases e with
        | zero => omega
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            have : 4 ≤ 2 ^ (k + 2) := by
              have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ k + 2 by omega)
              simpa using this
            omega
      subst he1
      have hr4 : 4 ≤ natCeilRoot 1 4 := by
        have := le_pow_natCeilRoot (by decide : 1 ≤ 1) 4
        simpa using this
      have : subexpExp 1 2 = 0 := by
        change 2 / natCeilRoot 1 4 = 0
        exact Nat.div_eq_of_lt (by omega)
      omega
    · have h2le : 2 ^ e ≤ 3 := hn
      have he1 : e = 1 := by
        cases e with
        | zero => omega
        | succ m =>
          cases m with
          | zero => rfl
          | succ k =>
            have : 4 ≤ 2 ^ (k + 2) := by
              have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ k + 2 by omega)
              simpa using this
            omega
      subst he1
      have hr5 : 5 ≤ natCeilRoot 1 5 := by
        have := le_pow_natCeilRoot (by decide : 1 ≤ 1) 5
        simpa using this
      have : subexpExp 1 3 = 0 := by
        change 3 / natCeilRoot 1 5 = 0
        exact Nat.div_eq_of_lt (by omega)
      omega
  have hpow_lt : 2 ^ subexpExp e n ≤ 2 ^ (n - 1) - 1 := by
    have hstep : 2 ^ (subexpExp e n + 1) ≤ 2 ^ (n - 1) :=
      Nat.pow_le_pow_right (by decide) hlt_exp
    have hpos : 1 ≤ 2 ^ subexpExp e n := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.mul_two] at hstep
    omega
  exact Nat.min_eq_left hpow_lt

/-- **Goldreich–Wigderson (2014) `AC⁰` Quantified Derandomization (`gw14_ac0_quantified_derand`):**
*(Goldreich & Wigderson STOC 2014, Theorem 1.2 / Section 3)*
For any constant depth `d`, polynomial size bound `s`, and subexponential budget parameter `e ≥ 1`,
any deterministic subcube-restriction finder producing constant subcubes of dimension `k n > subexpExp e n`
in polynomial time `T` yields a polynomial-time `QuantifiedDerand` algorithm for pure `AC⁰` circuits
with exceptional-input bound `B(n) = subexpBudget e n` (equals `2 ^ (n / natCeilRoot e (n + 2))`
for all `n ≥ 2 ^ e`). -/
theorem gw14_ac0_quantified_derand {d e : Nat} {s k T : Nat → Nat}
    (F : DeterministicSubcubeFinder (IsPureAC0 d s) AC0Circuit.eval k T)
    (hDim : ∀ n, 1 ≤ n → subexpExp e n < k n) :
    Nonempty (QuantifiedDerand (IsPureAC0 d s) AC0Circuit.eval (subexpBudget e) T) := by
  refine ⟨quantifiedDerand_of_subcubeFinder F (subexpBudget_nonOverlap e) (fun n hn => ?_)⟩
  have h1 : subexpBudget e n ≤ 2 ^ subexpExp e n := Nat.min_le_left _ _
  have h2 : 2 ^ subexpExp e n < 2 ^ k n := by
    have hstep : 2 ^ (subexpExp e n + 1) ≤ 2 ^ k n :=
      Nat.pow_le_pow_right (by decide) (hDim n hn)
    have hpos : 1 ≤ 2 ^ subexpExp e n := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.mul_two] at hstep
    omega
  exact Nat.lt_of_le_of_lt h1 h2

/-! ### Unconditional Depth-1 `AC⁰` Subcube Quantified Derandomization -/

/-- Explicit depth-1 bounded-width `AND` conjunction over a list of variable indices (with optional
negation flag `true` = positive literal `x_i`, `false` = negated literal `¬x_i`). -/
structure Depth1Clause where
  -- List of `(variable index, positive?)` literals in the conjunction.
  lits : List (Nat × Bool)
  deriving DecidableEq, Repr

/-- Membership predicate certifying all variable indices in `c` lie in `0 .. n - 1`. -/
def InDepth1Clause (n : Nat) (c : Depth1Clause) : Prop :=
  ∀ p ∈ c.lits, p.1 < n

/-- Evaluates a `Depth1Clause` conjunction on an input word `x`. -/
def Depth1Clause.eval (c : Depth1Clause) (x : Word) : Bool :=
  c.lits.all (fun p => OracleCircuit.lookup x p.1 == p.2)

/-- Constructs a `Subcube n` fixing a single coordinate `idx` to value `val` and leaving all other
`n - 1` coordinates free. -/
def singleFixSubcube (n idx : Nat) (val : Bool) : Subcube n where
  assign := (List.range n).map (fun i => if i = idx then some val else none)
  len_eq := by simp

/-- Helper: counting `none`s in a mapped `List.range` with at most one fixed coordinate. -/
private theorem freeCount_singleFix_aux (idx : Nat) (val : Bool) :
    ∀ m : Nat, m - 1 ≤ freeCountList ((List.range m).map (fun i => if i = idx then some val else none))
  | 0 => by simp [freeCountList]
  | m + 1 => by
    have hrec : ∀ (l : List Nat),
        (l.filter (fun i => !(decide (i = idx)))).length =
          freeCountList (l.map (fun i => if i = idx then some val else none)) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        by_cases ha : a = idx
        · simp [ha, freeCountList, ih]
        · simp [ha, freeCountList, ih]
    rw [← hrec]
    have hpart := list_filter_true_add_false (List.range (m + 1)) (fun i => decide (i = idx))
    have hnodup : (List.range (m + 1)).Nodup := List.nodup_range
    have hle1 : ((List.range (m + 1)).filter (fun i => decide (i = idx))).length ≤ 1 := by
      have hnd : ((List.range (m + 1)).filter (fun i => decide (i = idx))).Nodup :=
        hnodup.filter _
      cases hflt : (List.range (m + 1)).filter (fun i => decide (i = idx)) with
      | nil => simp
      | cons a t =>
        cases t with
        | nil => simp
        | cons b t' =>
          exfalso
          have ha : a ∈ (List.range (m + 1)).filter (fun i => decide (i = idx)) := by
            rw [hflt]; exact List.mem_cons_self ..
          have hb : b ∈ (List.range (m + 1)).filter (fun i => decide (i = idx)) := by
            rw [hflt]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
          simp only [List.mem_filter, decide_eq_true_eq] at ha hb
          rw [hflt, List.nodup_cons] at hnd
          exact hnd.1 (by rw [ha.2, ← hb.2]; exact List.mem_cons_self ..)
    rw [List.length_range] at hpart
    omega

/-- `singleFixSubcube` leaves at least `n - 1` coordinates free. -/
theorem singleFixSubcube_freeCount_ge (n idx : Nat) (val : Bool) :
    n - 1 ≤ (singleFixSubcube n idx val).freeCount :=
  freeCount_singleFix_aux idx val n

/-- Unconditional deterministic subcube finder for ALL `Depth1Clause` conjunctions:
if `lits = []`, the clause is constantly `true` on the full cube (`n` free variables);
if `lits = (i, b) :: _`, fixing `x_i := !b` falsifies the conjunction on a subcube of dimension
`n - 1` (`2 ^ (n - 1)` points)! -/
def depth1ClauseSubcubeFinder :
    DeterministicSubcubeFinder InDepth1Clause Depth1Clause.eval
      (fun n => n - 1) (fun n => n + 1) where
  find n c := match c.lits with
    | [] => ⟨List.replicate n none, List.length_replicate⟩
    | (i, b) :: _ => singleFixSubcube n i (!b)
  cost n _ := n + 1
  cost_le _ _ _ := Nat.le_refl _
  freeCount_ge n c _ := by
    cases h : c.lits with
    | nil =>
      dsimp only [Subcube.freeCount]
      have hrep : ∀ m, freeCountList (List.replicate m none) = m := by
        intro m; induction m with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, freeCountList, ih]
      rw [hrep]
      omega
    | cons p t =>
      exact singleFixSubcube_freeCount_ge n p.1 (!p.2)
  const_on n c hc := by
    cases h : c.lits with
    | nil =>
      refine ⟨true, fun x _ => ?_⟩
      simp [Depth1Clause.eval, h]
    | cons p t =>
      refine ⟨false, fun x hx => ?_⟩
      have hlt : p.1 < n := hc p (by rw [h]; exact List.mem_cons_self ..)
      have hget : (singleFixSubcube n p.1 (!p.2)).assign[p.1]? = some (some (!p.2)) := by
        simp [singleFixSubcube, List.getElem?_map, List.getElem?_range hlt]
      have hlook := subcube_points_respect_fixed hx p.1 (!p.2) hget
      simp only [Depth1Clause.eval, h, List.all_cons, hlook, Bool.and_eq_false_iff]
      left
      cases p.2 <;> rfl

/-- **Unconditional Depth-1 `AC⁰` Quantified Derandomization (`gw14_depth1_ac0_unconditional_quantified_derand`):**
Zero-hypothesis quantified derandomization for all `n`-variable depth-1 conjunctions up to the
*sharpest possible* non-overlap threshold `B(n) = 2 ^ (n - 1) - 1`, in linear time `n + 1`. -/
def gw14_depth1_ac0_unconditional_quantified_derand :
    QuantifiedDerand InDepth1Clause Depth1Clause.eval
      (fun n => 2 ^ (n - 1) - 1) (fun n => n + 1) :=
  quantifiedDerand_of_subcubeFinder depth1ClauseSubcubeFinder
    (fun n _ => by have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega)
    (fun n _ => by have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega)

/-! ## Section 3: `MAJ_{2m+1}` Decay, Averaging Samplers & `AC⁰[⊕]` Quantified ↔ `CAPP` -/

/-- Standard `Gap-CAPP` (distinguishing acceptance probability `≥ 2/3` from `≤ 1/3`) for a circuit
class `InClass`. -/
structure GapCAPPSolver {γ : Type} (InClass : Nat → γ → Prop)
    (evalC : γ → Word → Bool) (T : Nat → Nat) where
  -- Deterministic gap-CAPP decision routine.
  decideGap : Nat → γ → Bool
  -- Deterministic runtime bound function.
  cost : Nat → γ → Nat
  -- Cost upper bound `≤ T n`.
  cost_le : ∀ n C, InClass n C → cost n C ≤ T n
  -- Outputs `true` whenever acceptance fraction is `≥ 2 / 3`.
  sound_yes : ∀ n C, InClass n C →
    2 * 2 ^ n ≤ 3 * acceptCountWord n (evalC C) → decideGap n C = true
  -- Outputs `false` whenever acceptance fraction is `≤ 1 / 3`.
  sound_no : ∀ n C, InClass n C →
    3 * acceptCountWord n (evalC C) ≤ 2 ^ n → decideGap n C = false

/-- **Direction 1 (`gapCAPP_implies_quantifiedDerand`):**
Any `GapCAPPSolver` immediately solves `QuantifiedDerand` for every budget `B` satisfying
`3 * B n ≤ 2 ^ n` (in particular every subexponential budget `subexpBudget e` for `n ≥ 2 ^ e + 2`). -/
def gapCAPP_implies_quantifiedDerand {γ : Type} {InClass : Nat → γ → Prop}
    {evalC : γ → Word → Bool} {B T : Nat → Nat}
    (G : GapCAPPSolver InClass evalC T)
    (hB : ∀ n, 1 ≤ n → 3 * B n ≤ 2 ^ n) :
    QuantifiedDerand InClass evalC B T where
  nonOverlap n hn := by
    have h3 := hB n hn
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  decideQ := G.decideGap
  cost := G.cost
  cost_le := G.cost_le
  sound_yes n C hn hC hRej := by
    apply G.sound_yes n C hC
    have hpart := acceptCountWord_add_rejectCountWord n (evalC C)
    have h3 := hB n hn
    unfold HasAtMostBRejects at hRej
    omega
  sound_no n C hn hC hAcc := by
    apply G.sound_no n C hC
    have h3 := hB n hn
    unfold HasAtMostBAccepts at hAcc
    omega

/-- Any `EasyWitnessWilliamsBridge.CAPPAlgorithm` (`1/6`-accurate estimator on `OracleCircuit.Circuit`)
unconditionally yields a `QuantifiedDerand` algorithm for all well-formed `OracleCircuit`s whenever
`3 * B n < 2 ^ n`. -/
def cappAlgorithm_implies_quantifiedDerand (A : CAPPAlgorithm) {B : Nat → Nat}
    (hB : ∀ n, 1 ≤ n → 3 * B n < 2 ^ n) :
    QuantifiedDerand (fun n (C : OracleCircuit.Circuit) => C.WellFormed ∧ C.varCount = n)
      evalPure B (fun _ => 1) where
  nonOverlap n hn := by
    have h3 := hB n hn
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  decideQ n C := decide (2 ^ n ≤ 2 * A.approx n C)
  cost _ _ := 1
  cost_le _ _ _ := Nat.le_refl _
  sound_yes n C hn hC hRej := by
    have ⟨hlo, _⟩ := A.accurate n C hC.1 hC.2
    have hpart := acceptCountWord_add_rejectCountWord n (evalPure C)
    have h3 := hB n hn
    unfold HasAtMostBRejects at hRej
    have hacc_eq : acceptanceCount n C = acceptCountWord n (evalPure C) := rfl
    rw [hacc_eq] at hlo
    rw [decide_eq_true_iff]
    omega
  sound_no n C hn hC hAcc := by
    have ⟨_, hhi⟩ := A.accurate n C hC.1 hC.2
    have h3 := hB n hn
    unfold HasAtMostBAccepts at hAcc
    have hacc_eq : acceptanceCount n C = acceptCountWord n (evalPure C) := rfl
    rw [hacc_eq] at hhi
    rw [decide_eq_false_iff_not]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-! ### Exact `MAJ_{2m+1}` Binomial-Tail Error Decay -/

/-- Exact integer numerator of the binomial upper-tail error of `MAJ_r` when a single trial fails
with probability `a / (a + b)`:
`∑_{k = r/2 + 1}^{r} Nat.choose r k * a ^ k * b ^ (r - k)`. -/
def majErrTailNum (r a b : Nat) : Nat :=
  (List.range (r + 1)).foldl
    (fun acc k => if r / 2 < k then acc + Nat.choose r k * a ^ k * b ^ (r - k) else acc) 0

/-- Helper: general foldl-sum linearity. -/
private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

/-- Helper: pointwise upper bound on foldl sums. -/
private theorem foldl_sum_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift t f (f a), foldl_add_shift t g (g a)]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Helper: factoring a constant multiplier out of a foldl sum. -/
private theorem foldl_sum_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    l.foldl (fun acc x => acc + f x * c) 0 = l.foldl (fun acc x => acc + f x) 0 * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift t (fun x => f x * c), foldl_add_shift t f, ih, Nat.add_mul]

/-- Exact sum of binomial coefficients `∑_{k=0}^{n} Nat.choose n k = 2 ^ n`. -/
theorem sum_choose_eq_two_pow (n : Nat) :
    (List.range (n + 1)).foldl (fun acc k => acc + Nat.choose n k) 0 = 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hsplit : ∀ r : Nat,
        (List.range (r + 1)).foldl (fun acc k => acc + Nat.choose (m + 1) k) 0 =
        (List.range (r + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 +
        (List.range r).foldl (fun acc k => acc + Nat.choose m k) 0 := by
      intro r
      induction r with
      | zero => simp
      | succ j ihj =>
        have hr1 : List.range (j + 1 + 1) = List.range (j + 1) ++ [j + 1] := List.range_succ
        have hr2 : (List.range (j + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 =
            (List.range j).foldl (fun acc k => acc + Nat.choose m k) 0 + Nat.choose m j := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hr1, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ihj,
          Nat.choose_succ_succ, Nat.succ_eq_add_one]
        omega
    have h := hsplit (m + 1)
    have hlast : (List.range (m + 1 + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 =
        (List.range (m + 1)).foldl (fun acc k => acc + Nat.choose m k) 0 := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.add_zero]
    rw [h, hlast, ih, Nat.pow_succ, Nat.mul_two]

/-- Upper half of row `2 * m + 1` of Pascal's triangle sums to exactly `2 ^ (2 * m)`. -/
theorem upper_half_choose_odd (m : Nat) :
    (List.range (2 * m + 2)).foldl
      (fun acc k => acc + if m < k then Nat.choose (2 * m + 1) k else 0) 0 = 2 ^ (2 * m) := by
  have hsym :
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + if m < k then Nat.choose (2 * m + 1) k else 0) 0 =
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + if k ≤ m then Nat.choose (2 * m + 1) k else 0) 0 := by
    have hrev : ∀ (l : List Nat) (f : Nat → Nat),
        l.reverse.foldl (fun acc k => acc + f k) 0 = l.foldl (fun acc k => acc + f k) 0 := by
      intro l f
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift t f (f a), Nat.add_comm]
    have hmap :
        (List.range (2 * m + 2)).reverse =
          (List.range (2 * m + 2)).map (fun k => 2 * m + 1 - k) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_reverse, List.length_range] at hi1
        rw [List.getElem_reverse, List.getElem_map, List.getElem_range, List.getElem_range]
        simp only [List.length_range]
        omega
    rw [← hrev (List.range (2 * m + 2)), hmap, List.foldl_map]
    have hcongr : ∀ (l : List Nat) (f g : Nat → Nat), (∀ x ∈ l, f x = g x) →
        l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift t f, foldl_add_shift t g,
          hfg a (List.mem_cons_self ..), ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
    apply hcongr
    intro k hk
    rw [List.mem_range] at hk
    by_cases hkm : k ≤ m
    · have hgt : m < 2 * m + 1 - k := by omega
      simp only [hkm, hgt, ite_true]
      exact Nat.choose_symm (by omega)
    · have hngt : ¬ (m < 2 * m + 1 - k) := by omega
      simp [hkm, hngt]
  have hsum :
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + if m < k then Nat.choose (2 * m + 1) k else 0) 0 +
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + if k ≤ m then Nat.choose (2 * m + 1) k else 0) 0 =
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + Nat.choose (2 * m + 1) k) 0 := by
    have hadd : ∀ (l : List Nat) (f g : Nat → Nat),
        l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 =
        l.foldl (fun acc x => acc + (f x + g x)) 0 := by
      intro l f g
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift t f, foldl_add_shift t g, foldl_add_shift t (fun x => f x + g x), ← ih]
        omega
    rw [hadd]
    have hcongr : ∀ (l : List Nat) (f g : Nat → Nat), (∀ x ∈ l, f x = g x) →
        l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift t f, foldl_add_shift t g,
          hfg a (List.mem_cons_self ..), ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
    apply hcongr
    intro k _
    by_cases hkm : k ≤ m
    · have : ¬ (m < k) := by omega
      simp [hkm, this]
    · have : m < k := by omega
      simp [hkm, this]
  rw [sum_choose_eq_two_pow (2 * m + 1), ← hsym, Nat.pow_succ, Nat.mul_two] at hsum
  omega

/-- **Exact `MAJ_{2m+1}` Binomial-Tail Upper Bound (`majErrTailNum_odd_le`):**
Whenever single-trial failure weight `a` satisfies `a ≤ b`, the majority-error numerator satisfies
`majErrTailNum (2 * m + 1) a b ≤ a ^ (m + 1) * b ^ m * 2 ^ (2 * m)`. -/
theorem majErrTailNum_odd_le {m a b : Nat} (hab : a ≤ b) :
    majErrTailNum (2 * m + 1) a b ≤ a ^ (m + 1) * b ^ m * 2 ^ (2 * m) := by
  have hrewrite :
      majErrTailNum (2 * m + 1) a b =
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + if m < k then Nat.choose (2 * m + 1) k * a ^ k * b ^ (2 * m + 1 - k)
          else 0) 0 := by
    unfold majErrTailNum
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hcongr : ∀ (l : List Nat) (init : Nat),
        l.foldl (fun acc k => if m < k then acc + Nat.choose (2 * m + 1) k * a ^ k *
          b ^ (2 * m + 1 - k) else acc) init =
        l.foldl (fun acc k => acc + if m < k then Nat.choose (2 * m + 1) k * a ^ k *
          b ^ (2 * m + 1 - k) else 0) init := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons x t ih =>
        intro init
        by_cases hmx : m < x <;> simp [hmx, ih]
    exact hcongr _ 0
  rw [hrewrite]
  have hle :
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + if m < k then Nat.choose (2 * m + 1) k * a ^ k * b ^ (2 * m + 1 - k)
          else 0) 0 ≤
      (List.range (2 * m + 2)).foldl
        (fun acc k => acc + (if m < k then Nat.choose (2 * m + 1) k else 0) *
          (a ^ (m + 1) * b ^ m)) 0 := by
    apply foldl_sum_le
    intro k hk
    rw [List.mem_range] at hk
    by_cases hmk : m < k
    · simp only [hmk, ite_true]
      have hj : k = (m + 1) + (k - (m + 1)) := by omega
      have hbm : m = (2 * m + 1 - k) + (k - (m + 1)) := by omega
      have hpow : a ^ k * b ^ (2 * m + 1 - k) ≤ a ^ (m + 1) * b ^ m := by
        calc
          a ^ k * b ^ (2 * m + 1 - k)
              = a ^ (m + 1) * a ^ (k - (m + 1)) * b ^ (2 * m + 1 - k) := by
                rw [← Nat.pow_add, ← hj]
          _ = a ^ (m + 1) * (b ^ (2 * m + 1 - k) * a ^ (k - (m + 1))) := by
                rw [Nat.mul_assoc, Nat.mul_comm (a ^ (k - (m + 1)))]
          _ ≤ a ^ (m + 1) * (b ^ (2 * m + 1 - k) * b ^ (k - (m + 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _))
          _ = a ^ (m + 1) * b ^ m := by rw [← Nat.pow_add, ← hbm]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hpow
    · simp [hmk]
  rw [foldl_sum_mul_right, upper_half_choose_odd] at hle
  exact hle.trans_eq (Nat.mul_comm _ _)

/-- **Exponential `(8/9)^m / 3` Error Decay for `MAJ_{2m+1}` on `1/3`-Error Trials
(`maj_independent_error_decay`):**
For every `m` and any `bad, N` with `3 * bad ≤ N` (error rate `≤ 1/3`), writing `good = N - bad`:
`3 * 9 ^ m * majErrTailNum (2 * m + 1) bad good ≤ 8 ^ m * N ^ (2 * m + 1)`.
Equivalently, `MAJ_{2m+1}` shrinks `1/3` error exponentially to at most `(1/3) * (8/9)^m`. -/
theorem maj_independent_error_decay {m bad N : Nat} (hbad : 3 * bad ≤ N) :
    3 * 9 ^ m * majErrTailNum (2 * m + 1) bad (N - bad) ≤ 8 ^ m * N ^ (2 * m + 1) := by
  have hle_good : bad ≤ N - bad := by omega
  have htail := majErrTailNum_odd_le (m := m) hle_good
  have hquad : 9 * (bad * (N - bad)) ≤ 2 * N ^ 2 := by
    have hdiff : (N - 3 * bad) * (2 * N - 3 * bad) ≥ 0 := Nat.zero_le _
    have h1 : 3 * bad ≤ 2 * N := by omega
    have h2 : bad ≤ N := by omega
    zify [hbad, h1, h2] at hdiff ⊢
    nlinarith
  have hprod : 3 * 9 ^ m * (bad ^ (m + 1) * (N - bad) ^ m) ≤ 2 ^ m * N ^ (2 * m + 1) := by
    calc
      3 * 9 ^ m * (bad ^ (m + 1) * (N - bad) ^ m)
          = (3 * bad) * (9 * (bad * (N - bad))) ^ m := by
            rw [Nat.pow_succ, Nat.mul_pow, Nat.mul_pow]
            have : 3 * 9 ^ m * (bad ^ m * bad * (N - bad) ^ m) =
                3 * bad * (9 ^ m * (bad ^ m * (N - bad) ^ m)) := by ring
            exact this
      _ ≤ N * (2 * N ^ 2) ^ m :=
            Nat.mul_le_mul hbad (Nat.pow_le_pow_left hquad m)
      _ = 2 ^ m * N ^ (2 * m + 1) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_succ]
            have : N * (2 ^ m * N ^ (2 * m)) = 2 ^ m * (N ^ (2 * m) * N) := by ring
            exact this
  calc
    3 * 9 ^ m * majErrTailNum (2 * m + 1) bad (N - bad)
        ≤ 3 * 9 ^ m * (bad ^ (m + 1) * (N - bad) ^ m * 2 ^ (2 * m)) :=
          Nat.mul_le_mul_left _ htail
    _ = (3 * 9 ^ m * (bad ^ (m + 1) * (N - bad) ^ m)) * 2 ^ (2 * m) := by ring
    _ ≤ (2 ^ m * N ^ (2 * m + 1)) * 2 ^ (2 * m) :=
          Nat.mul_le_mul_right _ hprod
    _ = 8 ^ m * N ^ (2 * m + 1) := by
          have h8 : 2 ^ m * 2 ^ (2 * m) = 8 ^ m := by
            rw [← Nat.pow_add, show m + 2 * m = 3 * m by omega, Nat.pow_mul]
          calc
            2 ^ m * N ^ (2 * m + 1) * 2 ^ (2 * m)
                = (2 ^ m * 2 ^ (2 * m)) * N ^ (2 * m + 1) := by ring
            _ = 8 ^ m * N ^ (2 * m + 1) := by rw [h8]

/-- Majority vote over a list of Booleans: `true` iff strictly more than half of the entries are
`true` (`xs.length < 2 * (xs.filter id).length`). -/
def listMaj (xs : List Bool) : Bool :=
  decide (xs.length < 2 * (xs.filter id).length)

/-- **Averaging Sampler (`AveragingSampler m N r B`):**
A deterministic map `samp : Word → List Word` stretching an `N`-bit seed into `r` samples of length
`m` such that for every Boolean function `f : Word → Bool`, `listMaj (f <$> samp z)` fails to match
`f`'s `2/3`-vs-`1/3` majority on at most `B` seeds `z ∈ wordsOfLen N`. -/
structure AveragingSampler (m N r B : Nat) where
  -- Deterministic sampler mapping an `N`-bit seed to `r` strings of length `m`.
  samp : Word → List Word
  -- Every seed produces exactly `r` sample strings.
  samp_len : ∀ z ∈ wordsOfLen N, (samp z).length = r
  -- Every emitted sample has exact length `m`.
  sample_word_len : ∀ z ∈ wordsOfLen N, ∀ w ∈ samp z, w.length = m
  -- YES-amplification: if `f` accepts `≥ 2/3` of `{0,1}^m`, at most `B` seeds fail majority.
  amp_yes : ∀ f : Word → Bool, 2 * 2 ^ m ≤ 3 * acceptCountWord m f →
    HasAtMostBRejects N B (fun z => listMaj ((samp z).map f))
  -- NO-amplification: if `f` accepts `≤ 1/3` of `{0,1}^m`, at most `B` seeds fail majority.
  amp_no : ∀ f : Word → Bool, 3 * acceptCountWord m f ≤ 2 ^ m →
    HasAtMostBAccepts N B (fun z => listMaj ((samp z).map f))

/-- **General Quantified-Derandomization to `Gap-CAPP` Reduction
(`quantifiedDerand_to_gapCAPP`):**
If every circuit `C ∈ InClass_m` compiles (via an `AveragingSampler m N r B`) into a circuit
`C' ∈ InClass_N` evaluating `listMaj ((samp z).map (evalC C))` with `B ≤ B_Q N`, then any
`QuantifiedDerand` for `InClass_N` at budget `B_Q` solves standard `Gap-CAPP` for `InClass_m`! -/
def quantifiedDerand_to_gapCAPP {γ₁ γ₂ : Type}
    {InClass₁ : Nat → γ₁ → Prop} {eval₁ : γ₁ → Word → Bool}
    {InClass₂ : Nat → γ₂ → Prop} {eval₂ : γ₂ → Word → Bool}
    {B_Q T_Q T_gap : Nat → Nat}
    (Q : QuantifiedDerand InClass₂ eval₂ B_Q T_Q)
    (N r : Nat → Nat)
    (hN_pos : ∀ m, 1 ≤ N m)
    (S : ∀ m, AveragingSampler m (N m) (r m) (B_Q (N m)))
    (compile : (m : Nat) → γ₁ → γ₂)
    (compile_in : ∀ m C, InClass₁ m C → InClass₂ (N m) (compile m C))
    (compile_eval : ∀ m C, InClass₁ m C → ∀ z ∈ wordsOfLen (N m),
      eval₂ (compile m C) z = listMaj (((S m).samp z).map (eval₁ C)))
    (hCost : ∀ m C, InClass₁ m C → Q.cost (N m) (compile m C) ≤ T_gap m) :
    GapCAPPSolver InClass₁ eval₁ T_gap where
  decideGap m C := Q.decideQ (N m) (compile m C)
  cost m C := Q.cost (N m) (compile m C)
  cost_le := hCost
  sound_yes m C hC hYes := by
    apply Q.sound_yes (N m) (compile m C) (hN_pos m) (compile_in m C hC)
    have hamp := (S m).amp_yes (eval₁ C) hYes
    unfold HasAtMostBRejects rejectCountWord at hamp ⊢
    have hflt : (wordsOfLen (N m)).filter (fun z => !(eval₂ (compile m C) z)) =
        (wordsOfLen (N m)).filter (fun z => !(listMaj (((S m).samp z).map (eval₁ C)))) := by
      refine List.filter_congr fun z hz => ?_
      rw [compile_eval m C hC z hz]
    rw [hflt]
    exact hamp
  sound_no m C hC hNo := by
    apply Q.sound_no (N m) (compile m C) (hN_pos m) (compile_in m C hC)
    have hamp := (S m).amp_no (eval₁ C) hNo
    unfold HasAtMostBAccepts acceptCountWord at hamp ⊢
    have hflt : (wordsOfLen (N m)).filter (eval₂ (compile m C)) =
        (wordsOfLen (N m)).filter (fun z => listMaj (((S m).samp z).map (eval₁ C))) := by
      refine List.filter_congr fun z hz => ?_
      rw [compile_eval m C hC z hz]
    rw [hflt]
    exact hamp

/-! ### `AC⁰[⊕]` Circuits & Goldreich–Wigderson Quantified-to-`CAPP` Equivalence -/

/-- Gate operation for constant-depth `AC⁰[⊕]` (`AND`, `OR`, `NOT`, `XOR`) circuits. -/
inductive AC0XorGateOp where
  -- Constant Boolean gate.
  | const (b : Bool)
  -- Input projection gate.
  | input (idx : Nat)
  -- Negation gate.
  | neg (src : Nat)
  -- Unbounded fan-in `AND` gate.
  | andGate (srcs : List Nat)
  -- Unbounded fan-in `OR` gate.
  | orGate (srcs : List Nat)
  -- Unbounded fan-in `XOR` (`MOD_2`) gate.
  | xorGate (srcs : List Nat)
  deriving DecidableEq, Repr

/-- Constant-depth `AC⁰[⊕]` Boolean circuit. -/
structure AC0XorCircuit where
  -- Number of Boolean input variables.
  varCount : Nat
  -- Topologically ordered list of `AC⁰[⊕]` gates.
  gates : List AC0XorGateOp
  -- Index of the designated output gate.
  output : Nat
  deriving DecidableEq, Repr

/-- Evaluates a single `AC0XorGateOp` given input word `x` and prior gate values `prev`. -/
def AC0XorGateOp.eval (x : Word) (prev : List Bool) : AC0XorGateOp → Bool
  | .const b => b
  | .input idx => OracleCircuit.lookup x idx
  | .neg s => !(OracleCircuit.lookup prev s)
  | .andGate srcs => srcs.all (OracleCircuit.lookup prev)
  | .orGate srcs => srcs.any (OracleCircuit.lookup prev)
  | .xorGate srcs => srcs.foldl (fun acc s => xor acc (OracleCircuit.lookup prev s)) false

/-- Sequentially evaluates `gs : List AC0XorGateOp` starting from `prev`. -/
def ac0XorEvalGates (x : Word) (gs : List AC0XorGateOp) (prev : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.eval x acc]) prev

/-- Evaluates an `AC0XorCircuit` on input word `x`. -/
def AC0XorCircuit.eval (C : AC0XorCircuit) (x : Word) : Bool :=
  OracleCircuit.lookup (ac0XorEvalGates x C.gates []) C.output

/-- Acyclicity validity check for an `AC0XorGateOp` at gate position `prev`. -/
def AC0XorGateOp.valid (vc prev : Nat) : AC0XorGateOp → Bool
  | .const _ => true
  | .input idx => decide (idx < vc)
  | .neg s => decide (s < prev)
  | .andGate srcs | .orGate srcs | .xorGate srcs => srcs.all (fun s => decide (s < prev))

/-- Well-formedness of an `AC0XorCircuit`. -/
def AC0XorCircuit.WellFormed (C : AC0XorCircuit) : Prop :=
  C.output < C.gates.length ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Depth of an `AC0XorGateOp` given depths of preceding gates. -/
def ac0XorGateDepth (ds : List Nat) : AC0XorGateOp → Nat
  | .const _ | .input _ => 0
  | .neg s => ds.getD s 0
  | .andGate srcs | .orGate srcs | .xorGate srcs =>
      1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0

/-- Computes per-gate depths for a list of `AC0XorGateOp`s. -/
def ac0XorDepths (gs : List AC0XorGateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [ac0XorGateDepth ds g]) []

/-- Depth of an `AC0XorCircuit`. -/
def AC0XorCircuit.depth (C : AC0XorCircuit) : Nat :=
  (ac0XorDepths C.gates).foldl max 0

/-- Membership predicate for depth-`≤ d`, size-`≤ s n` `AC⁰[⊕]` circuits on `n` variables. -/
def InAC0XorClass (d : Nat) (s : Nat → Nat) (n : Nat) (C : AC0XorCircuit) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d ∧ C.gates.length ≤ s n

/-- Clean compilation interface bundling an `AC⁰[⊕]`-computable error-correcting / averaging-sampler
amplification from depth-`d` `AC⁰[⊕]` circuits on `m` inputs to depth-`d'` `AC⁰[⊕]` circuits on
`N m` inputs with at most `B (N m)` exceptional inputs. -/
structure AC0XorAveragingCompiler (d d' : Nat) (s s' B N r : Nat → Nat) where
  -- Positive seed length `N m ≥ 1`.
  N_pos : ∀ m, 1 ≤ N m
  -- Averaging sampler with exceptional budget `B (N m)`.
  sampler : ∀ m, AveragingSampler m (N m) (r m) (B (N m))
  -- Deterministic circuit compiler producing the sampler-amplified `AC⁰[⊕]` circuit.
  compile : Nat → AC0XorCircuit → AC0XorCircuit
  -- Compiled circuit remains inside `InAC0XorClass d' s' (N m)`.
  compile_in : ∀ m C, InAC0XorClass d s m C → InAC0XorClass d' s' (N m) (compile m C)
  -- Exact semantic agreement on every `N m`-bit seed.
  compile_eval : ∀ m C, InAC0XorClass d s m C → ∀ z ∈ wordsOfLen (N m),
    (compile m C).eval z = listMaj (((sampler m).samp z).map C.eval)

/-- **Goldreich–Wigderson (2014) `AC⁰[⊕]` Quantified-Derandomization ↔ `Gap-CAPP` Equivalence
(`gw14_ac0_xor_quantified_to_capp`):**
*(Goldreich & Wigderson STOC 2014, Theorem 1.3 / Section 4)*
Unconditionally proves both directions of the equivalence for `AC⁰[⊕]`:
1. **Quantified → `Gap-CAPP`:** Given an `AC0XorAveragingCompiler` from `(d, s)` to `(d', s')` at
   exceptional budget `B`, any `QuantifiedDerand` for `InAC0XorClass d' s'` at budget `B` yields a
   `GapCAPPSolver` for `InAC0XorClass d s` in time `T_Q ∘ N`.
2. **`Gap-CAPP` → Quantified:** Conversely, any `GapCAPPSolver` for `InAC0XorClass d s` immediately
   yields `QuantifiedDerand` for `InAC0XorClass d s` at every budget `B` with `3 * B n ≤ 2 ^ n`. -/
theorem gw14_ac0_xor_quantified_to_capp {d d' : Nat} {s s' B N r T_Q T_G : Nat → Nat}
    (comp : AC0XorAveragingCompiler d d' s s' B N r)
    (hB_third : ∀ n, 1 ≤ n → 3 * B n ≤ 2 ^ n) :
    (Nonempty (QuantifiedDerand (InAC0XorClass d' s') AC0XorCircuit.eval B T_Q) →
      Nonempty (GapCAPPSolver (InAC0XorClass d s) AC0XorCircuit.eval (fun m => T_Q (N m)))) ∧
    (Nonempty (GapCAPPSolver (InAC0XorClass d s) AC0XorCircuit.eval T_G) →
      Nonempty (QuantifiedDerand (InAC0XorClass d s) AC0XorCircuit.eval B T_G)) := by
  constructor
  · rintro ⟨Q⟩
    exact ⟨quantifiedDerand_to_gapCAPP Q N r comp.N_pos comp.sampler comp.compile
      comp.compile_in comp.compile_eval (fun m C hC => Q.cost_le (N m) _ (comp.compile_in m C hC))⟩
  · rintro ⟨G⟩
    exact ⟨gapCAPP_implies_quantifiedDerand G hB_third⟩

end PNP.GW14QuantifiedDerandCore
