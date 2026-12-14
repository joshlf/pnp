/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.MF71AutomataSuccinctnessCore
import PNP.RS59FiniteAutomataCore

/-!
# Multiple Concatenation of Regular Languages: Upper Bounds and Recurrence Core (Jirásek–Jirásková)

This module formalizes the foundational state-complexity framework and upper bounds for the
multiple concatenation `L₁ L₂ ⋯ Lₖ` of `k` regular languages from Jozef Jirásek and Galina
Jirásková, *"State Complexity of Multiple Concatenation"* (`https://arxiv.org/abs/2511.03814v2`,
extending DCFS 2020 `https://doi.org/10.1007/978-3-030-62536-8_7`), Sections 2–3, anchored
directly onto `PNP.MF71AutomataSuccinctnessCore` (`dfaSize`, `myhill_nerode_dfa_card_lower_bound`)
and `PNP.RS59FiniteAutomataCore` (`RS59DFA`, `RS59NFA`, `RS59NFA.subsetDFA`).

## Main Results Formalized Here

1. **Language Bridges (`kConcat`, `rs59ToMathlibDFA`):** `k`-fold regular language concatenation
   with exact word-tuple decomposition and bi-directional bridges between `RS59DFA` and Mathlib
   `DFA α Q`.
2. **Co-Reachability Distinguishability (`Lemma 1`, `Corollary 2`):** General NFA reversal
   `reverseGenNFA`, singleton co-reachability distinguishability in `subsetDFA N`, and pairwise
   distinguishability lowering directly to `dfaSize D` via `myhill_nerode_dfa_card_lower_bound`.
3. **Valid-State Upper Bound (`Definition 3`, `Proposition 4`):** Exact subset-automaton
   simulation `concatSubsetDFA A` for arbitrary complete DFAs (including cascading ε-closure when
   `sᵢ ∈ Fᵢ`), proving every reachable state satisfies `IsValidTuple` and bounding `dsc` by
   `validTupleCard A`. Also defines `simpleConcatNFA A` (when `∀ i < k - 1, sᵢ ∉ Fᵢ`) and proves
   state-for-state equality with `concatSubsetDFA A`.
4. **Asymptotic Envelope (`Proposition 5`) & Exact Recurrence (`Theorem 6`):** Proves
   `(1 / 2^{k-1}) * n₁ * 2^{∑_{i≥2} nᵢ} ≤ #τₖ ≤ (3 / 4) * n₁ * 2^{∑_{i≥2} nᵢ}` for `k ≥ 3`
   with nonempty `F₂`, and proves the exact recurrence `Uₖ = 2^{nₖ}`, `Vₖ = 2^{nₖ-1}`,
   `Uᵢ = 1 + (2^{nᵢ-1} - 1) * Uᵢ₊₁ + 2^{nᵢ-1} * Vᵢ₊₁`, `Vᵢ = 2^{nᵢ-2} * (Uᵢ₊₁ + Vᵢ₊₁)`,
   `#τₖ = (n₁ - 1) * U₂ + V₂` when `k ≥ 2`, `nᵢ ≥ 2`, `Fᵢ = {fᵢ}`, and `sᵢ ≠ fᵢ`.
   Also includes the `k = 3` acceptance-shape necessity lemma used by `Theorem 19`.
5. **Binary & Ternary Pipeline Lower-Bound Core (`Theorems 23–24`):** Defines the `Bool` and
   `Fin 3` pipeline witness families (`pipeWitnessDFA`, `pipeWitnessFin3DFA`) and proves the
   Myhill–Nerode lower bound `n₁ * 2^{∑_{i ≥ 2} (nᵢ - 2)} ≤ dfaSize D` for all recognizing DFAs.
-/

namespace PNP.JJ25MultipleConcatUpperBoundCore

open scoped Computability
open PNP.MF71AutomataSuccinctnessCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: `k`-Fold Concatenation and `RS59DFA` ↔ Mathlib `DFA` Bridges -/

/-- `k`-fold concatenation `L₀ * L₁ * ⋯ * L_{k-1}` of a `Fin k`-indexed family of languages. -/
def kConcat {α : Type*} : {k : ℕ} → (Fin k → Language α) → Language α
  | 0, _ => 1
  | _ + 1, L => L 0 * kConcat (fun i => L i.succ)

/-- `kConcat` on `0` languages is the singleton `{[]}`. -/
@[simp] theorem kConcat_zero {α : Type*} (L : Fin 0 → Language α) :
    kConcat L = (1 : Language α) := rfl

/-- `kConcat` on `k + 1` languages splits off the head language `L 0`. -/
@[simp] theorem kConcat_succ {α : Type*} {k : ℕ} (L : Fin (k + 1) → Language α) :
    kConcat L = L 0 * kConcat (fun i => L i.succ) := rfl

/-- `kConcat` on two languages equals `L₀ * L₁`. -/
theorem kConcat_two {α : Type*} (L₀ L₁ : Language α) :
    kConcat ![L₀, L₁] = L₀ * L₁ := by
  have h1 : kConcat (fun i : Fin 1 => (![L₀, L₁] : Fin 2 → Language α) i.succ) = L₁ := by
    change (![L₀, L₁] : Fin 2 → Language α) (Fin.succ 0) * (1 : Language α) = L₁
    exact mul_one L₁
  change (![L₀, L₁] : Fin 2 → Language α) 0 *
    kConcat (fun i : Fin 1 => (![L₀, L₁] : Fin 2 → Language α) i.succ) = L₀ * L₁
  rw [h1]
  rfl

/-- `kConcat` on three languages equals `L₀ * (L₁ * L₂)`. -/
theorem kConcat_three {α : Type*} (L₀ L₁ L₂ : Language α) :
    kConcat ![L₀, L₁, L₂] = L₀ * (L₁ * L₂) := by
  have heq : (fun i : Fin 2 => (![L₀, L₁, L₂] : Fin 3 → Language α) i.succ) = ![L₁, L₂] := by
    funext i
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  change (![L₀, L₁, L₂] : Fin 3 → Language α) 0 *
    kConcat (fun i : Fin 2 => (![L₀, L₁, L₂] : Fin 3 → Language α) i.succ) = L₀ * (L₁ * L₂)
  rw [heq, kConcat_two]
  rfl

/-- Exact tuple characterization: `w ∈ kConcat L` iff `w` is the flattening of `u : Fin k → List α`
with `u i ∈ L i` for every `i`. -/
theorem kConcat_iff_exists_tuple {α : Type*} :
    ∀ {k : ℕ} (L : Fin k → Language α) (w : List α),
      w ∈ kConcat L ↔ ∃ u : Fin k → List α, (∀ i, u i ∈ L i) ∧ (List.ofFn u).flatten = w
  | 0, _, w => by
      simp only [kConcat_zero, Language.mem_one, List.ofFn_zero, List.flatten_nil]
      constructor
      · intro hw; exact ⟨Fin.elim0, fun i => Fin.elim0 i, hw.symm⟩
      · rintro ⟨_, _, h⟩; exact h.symm
  | k + 1, L, w => by
      simp only [kConcat_succ, Language.mem_mul]
      constructor
      · rintro ⟨u₀, hu₀, v, hv, rfl⟩
        obtain ⟨u', hu', hflat⟩ := (kConcat_iff_exists_tuple (fun i => L i.succ) v).mp hv
        refine ⟨Fin.cons u₀ u', ?_, ?_⟩
        · intro i
          refine Fin.cases hu₀ (fun j => hu' j) i
        · simp [List.ofFn_succ, hflat]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u 0, hu 0, (List.ofFn (fun j => u j.succ)).flatten, ?_, ?_⟩
        · exact (kConcat_iff_exists_tuple (fun j => L j.succ) _).mpr
            ⟨fun j => u j.succ, fun j => hu j.succ, rfl⟩
        · simp [List.ofFn_succ]

/-- Prefix concatenation of the first `m` languages (`m ≤ k`). -/
def prefixConcat {α : Type*} {k : ℕ} (L : Fin k → Language α) (m : ℕ) (hm : m ≤ k) :
    Language α :=
  kConcat (fun j : Fin m => L ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)

/-- `prefixConcat L 0 _ = 1`. -/
@[simp] theorem prefixConcat_zero {α : Type*} {k : ℕ} (L : Fin k → Language α)
    (hm : 0 ≤ k) : prefixConcat L 0 hm = 1 := rfl

/-- `prefixConcat L k (le_refl k) = kConcat L`. -/
theorem prefixConcat_full {α : Type*} {k : ℕ} (L : Fin k → Language α) :
    prefixConcat L k (le_refl k) = kConcat L := by
  unfold prefixConcat
  congr 1

/-- Stepping `prefixConcat` from `m` to `m + 1` appends `* L ⟨m, hm⟩`. -/
theorem prefixConcat_succ {α : Type*} {k : ℕ} (L : Fin k → Language α)
    {m : ℕ} (hm : m < k) :
    prefixConcat L (m + 1) hm = prefixConcat L m (Nat.le_of_lt hm) * L ⟨m, hm⟩ := by
  induction m generalizing k with
  | zero =>
      ext w
      simp only [one_mul, prefixConcat, kConcat_succ, kConcat_zero, mul_one]
      rfl
  | succ m ih =>
      cases k with
      | zero => omega
      | succ k' =>
          have hm' : m < k' := Nat.lt_of_succ_lt_succ hm
          let L' : Fin k' → Language α := fun j => L j.succ
          have h1 : prefixConcat L (m + 2) hm = L 0 * prefixConcat L' (m + 1) hm' := by
            unfold prefixConcat
            rw [kConcat_succ]
            rfl
          have h2 : prefixConcat L (m + 1) (Nat.le_of_lt hm) =
              L 0 * prefixConcat L' m (Nat.le_of_lt hm') := by
            unfold prefixConcat
            rw [kConcat_succ]
            rfl
          rw [h1, h2, ih L' hm', mul_assoc]
          rfl

/-- Convert an `RS59DFA Q α` to a Mathlib `DFA α Q`. -/
def rs59ToMathlibDFA {Q α : Type} (A : RS59DFA Q α) : DFA α Q where
  step := A.step
  start := A.start
  accept := {q | A.accept q = true}

/-- `evalFrom` on `rs59ToMathlibDFA A` agrees with `RS59DFA.evalFrom A`. -/
@[simp] theorem rs59ToMathlibDFA_evalFrom {Q α : Type} (A : RS59DFA Q α)
    (q : Q) (w : List α) :
    (rs59ToMathlibDFA A).evalFrom q w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (A.step q a)

/-- Acceptance of `rs59ToMathlibDFA A` agrees with `RS59DFA.accepts A`. -/
theorem rs59ToMathlibDFA_accepts {Q α : Type} (A : RS59DFA Q α) (w : List α) :
    w ∈ (rs59ToMathlibDFA A).accepts ↔ A.accepts w := by
  change (rs59ToMathlibDFA A).evalFrom A.start w ∈ {q | A.accept q = true} ↔
    A.accept (A.evalFrom A.start w) = true
  rw [rs59ToMathlibDFA_evalFrom]
  rfl

/-- `dfaSize` of `rs59ToMathlibDFA A` equals `Fintype.card Q`. -/
@[simp] theorem rs59ToMathlibDFA_size {Q α : Type} [Fintype Q] (A : RS59DFA Q α) :
    dfaSize (rs59ToMathlibDFA A) = Fintype.card Q := rfl

/-- Language recognized by an `RS59DFA` viewed as a Mathlib `Language α`. -/
def rs59Lang {Q α : Type} (A : RS59DFA Q α) : Language α :=
  (rs59ToMathlibDFA A).accepts

/-- Membership in `rs59Lang A` is `A.accepts w`. -/
@[simp] theorem mem_rs59Lang {Q α : Type} (A : RS59DFA Q α) (w : List α) :
    w ∈ rs59Lang A ↔ A.accepts w :=
  rs59ToMathlibDFA_accepts A w

/-- Convert a Mathlib `DFA α Q` to an `RS59DFA Q α` (using classical decidability if needed). -/
noncomputable def mathlibToRS59DFA {Q α : Type} (D : DFA α Q) : RS59DFA Q α where
  start := D.start
  step := D.step
  accept := fun q => @decide (q ∈ D.accept) (Classical.propDecidable _)

/-- `mathlibToRS59DFA D` preserves `evalFrom`. -/
@[simp] theorem mathlibToRS59DFA_evalFrom {Q α : Type} (D : DFA α Q) (q : Q) (w : List α) :
    (mathlibToRS59DFA D).evalFrom q w = D.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

/-- `rs59Lang (mathlibToRS59DFA D) = D.accepts`. -/
theorem rs59Lang_mathlibToRS59DFA {Q α : Type} (D : DFA α Q) :
    rs59Lang (mathlibToRS59DFA D) = D.accepts := by
  ext w
  rw [mem_rs59Lang]
  unfold RS59DFA.accepts RS59DFA.eval
  rw [mathlibToRS59DFA_evalFrom]
  change (@decide (D.eval w ∈ D.accept) (Classical.propDecidable _) = true) ↔ w ∈ D.accepts
  exact (@decide_eq_true_iff (D.eval w ∈ D.accept) (Classical.propDecidable _)).trans
    (DFA.mem_accepts _).symm

/-! ## Section 2: General NFA Reversal, Lemma 1, and Corollary 2 -/

/-- General NFA reversal `N^R` for any `RS59NFA Q α`, swapping `start` and `accept` and
reversing transitions. -/
def reverseGenNFA {Q α : Type} (N : RS59NFA Q α) : RS59NFA Q α where
  start := N.accept
  step := fun q a q' => N.step q' a q
  accept := N.start

/-- Reachability in `reverseGenNFA N` reverses reachability in `N`. -/
theorem reverseGenNFA_reaches {Q α : Type} (N : RS59NFA Q α)
    (q : Q) (w : List α) (q' : Q) :
    (reverseGenNFA N).reaches q w q' ↔ N.reaches q' w.reverse q := by
  induction w generalizing q with
  | nil => simp [eq_comm]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons, reverseGenNFA, List.reverse_cons]
      rw [N.reaches_snoc]
      constructor
      · rintro ⟨q₁, hstep, hreach⟩
        exact ⟨q₁, (ih q₁).mp hreach, hstep⟩
      · rintro ⟨q₁, hreach, hstep⟩
        exact ⟨q₁, hstep, (ih q₁).mpr hreach⟩

/-- A singleton `{q}` is co-reachable in `N` iff some word `w` drives `subsetDFA (reverseGenNFA N)`
from its initial subset to `{q}`. -/
def IsCoreachableSingleton {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (q : Q) : Prop :=
  ∃ w : List α, (RS59NFA.subsetDFA (reverseGenNFA N)).eval w = {q}

/-- **Lemma 1 (Distinguishability via Co-Reachable Singleton):** If `{q}` is co-reachable in `N`
(witnessed by `w` in `N^R`), and `q ∈ S \ T`, then `w.reverse` is accepted from `S` and rejected
from `T` in `subsetDFA N`. -/
theorem lemma1_coreachable_singleton_distinguishes {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) {q : Q} {w : List α}
    (hco : (RS59NFA.subsetDFA (reverseGenNFA N)).eval w = {q})
    {S T : Finset Q} (hqS : q ∈ S) (hqT : q ∉ T) :
    (RS59NFA.subsetDFA N).accept ((RS59NFA.subsetDFA N).evalFrom S w.reverse) = true ∧
    (RS59NFA.subsetDFA N).accept ((RS59NFA.subsetDFA N).evalFrom T w.reverse) = false := by
  have hmem : ∀ p : Q,
      (∃ f : Q, N.accept f = true ∧ N.reaches p w.reverse f) ↔ p = q := by
    intro p
    have hp : p ∈ (RS59NFA.subsetDFA (reverseGenNFA N)).eval w ↔ p = q := by
      rw [hco, Finset.mem_singleton]
    rw [← hp]
    unfold RS59DFA.eval
    rw [RS59NFA.subsetDFA_evalFrom_mem]
    constructor
    · rintro ⟨f, hf, hreach⟩
      refine ⟨f, ?_, (reverseGenNFA_reaches N f w p).mpr hreach⟩
      change f ∈ Finset.univ.filter (fun q => N.accept q = true)
      simp [hf]
    · rintro ⟨f, hf, hreach⟩
      change f ∈ Finset.univ.filter (fun q => N.accept q = true) at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact ⟨f, hf, (reverseGenNFA_reaches N f w p).mp hreach⟩
  constructor
  · change decide (∃ f ∈ (RS59NFA.subsetDFA N).evalFrom S w.reverse, N.accept f = true) = true
    rw [decide_eq_true_eq]
    obtain ⟨f, hf, hreach⟩ := (hmem q).mpr rfl
    refine ⟨f, ?_, hf⟩
    rw [RS59NFA.subsetDFA_evalFrom_mem]
    exact ⟨q, hqS, hreach⟩
  · change decide (∃ f ∈ (RS59NFA.subsetDFA N).evalFrom T w.reverse, N.accept f = true) = false
    rw [decide_eq_false_iff_not]
    rintro ⟨f, hf, hacc⟩
    rw [RS59NFA.subsetDFA_evalFrom_mem] at hf
    obtain ⟨p, hpT, hreach⟩ := hf
    have hpq : p = q := (hmem p).mp ⟨f, hacc, hreach⟩
    exact hqT (hpq ▸ hpT)

/-- **Corollary 2 (Pairwise Distinguishability & Lower Bound):** If every singleton `{q}` is
co-reachable in `N`, then any two distinct subsets `S ≠ T` are distinguishable in `subsetDFA N`,
and any finite DFA accepting `L(subsetDFA N)` has at least `|ι|` states for any family of words
reaching pairwise distinct subsets. -/
theorem corollary2_pairwise_distinguishable {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (hcoreach : ∀ q : Q, IsCoreachableSingleton N q)
    {S T : Finset Q} (hne : S ≠ T) :
    ∃ z : List α,
      ((RS59NFA.subsetDFA N).accept ((RS59NFA.subsetDFA N).evalFrom S z) = true) ↔
      ((RS59NFA.subsetDFA N).accept ((RS59NFA.subsetDFA N).evalFrom T z) = false) := by
  have hdiff : (∃ q ∈ S, q ∉ T) ∨ (∃ q ∈ T, q ∉ S) := by
    by_contra hnone
    push Not at hnone
    exact hne (Finset.ext fun x => ⟨fun hx => hnone.1 x hx, fun hx => hnone.2 x hx⟩)
  rcases hdiff with ⟨q, hqS, hqT⟩ | ⟨q, hqT, hqS⟩
  · obtain ⟨w, hw⟩ := hcoreach q
    have hd := lemma1_coreachable_singleton_distinguishes N hw hqS hqT
    exact ⟨w.reverse, by simp [hd.1, hd.2]⟩
  · obtain ⟨w, hw⟩ := hcoreach q
    have hd := lemma1_coreachable_singleton_distinguishes N hw hqT hqS
    exact ⟨w.reverse, by simp [hd.1, hd.2]⟩

/-- Myhill–Nerode DFA lower bound from pairwise distinguishability of subsets reached by
`w : ι → List α` in `subsetDFA N`. -/
theorem dfa_lower_bound_of_reachable_distinguishable {Q α ι Q' : Type}
    [Fintype Q] [DecidableEq Q] [Fintype ι] [Fintype Q']
    (N : RS59NFA Q α) (D : DFA α Q')
    (hD : D.accepts = rs59Lang (RS59NFA.subsetDFA N))
    (w : ι → List α)
    (hinj : ∀ i j : ι, i ≠ j →
      (RS59NFA.subsetDFA N).eval (w i) ≠ (RS59NFA.subsetDFA N).eval (w j))
    (hdist : ∀ S T : Finset Q,
      (∃ i, (RS59NFA.subsetDFA N).eval (w i) = S) →
      (∃ j, (RS59NFA.subsetDFA N).eval (w j) = T) →
      S ≠ T →
      ∃ z : List α,
        ((RS59NFA.subsetDFA N).accept ((RS59NFA.subsetDFA N).evalFrom S z) = true) ↔
        ((RS59NFA.subsetDFA N).accept ((RS59NFA.subsetDFA N).evalFrom T z) = false)) :
    Fintype.card ι ≤ dfaSize D := by
  refine myhill_nerode_dfa_card_lower_bound (rs59Lang (RS59NFA.subsetDFA N)) D hD w ?_
  intro i j hij
  obtain ⟨z, hz⟩ := hdist _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ (hinj i j hij)
  refine ⟨z, ?_⟩
  simp only [mem_rs59Lang, RS59DFA.accepts, RS59DFA.eval_append]
  constructor
  · intro hi hjm
    have hf := hz.mp hi
    rw [hjm] at hf
    exact Bool.false_ne_true hf.symm
  · intro hj
    have hfalse : (RS59NFA.subsetDFA N).accept
        ((RS59NFA.subsetDFA N).evalFrom ((RS59NFA.subsetDFA N).eval (w j)) z) = false := by
      cases hc : (RS59NFA.subsetDFA N).accept
          ((RS59NFA.subsetDFA N).evalFrom ((RS59NFA.subsetDFA N).eval (w j)) z)
      · rfl
      · exact False.elim (hj hc)
    exact hz.mpr hfalse

/-- Specialized lower bound when every singleton `{q}` is co-reachable in `N`. -/
theorem coreachable_singletons_dfa_lower_bound {Q α ι Q' : Type}
    [Fintype Q] [DecidableEq Q] [Fintype ι] [Fintype Q']
    (N : RS59NFA Q α) (D : DFA α Q')
    (hD : D.accepts = rs59Lang (RS59NFA.subsetDFA N))
    (hcoreach : ∀ q : Q, IsCoreachableSingleton N q)
    (w : ι → List α)
    (hinj : ∀ i j : ι, i ≠ j →
      (RS59NFA.subsetDFA N).eval (w i) ≠ (RS59NFA.subsetDFA N).eval (w j)) :
    Fintype.card ι ≤ dfaSize D :=
  dfa_lower_bound_of_reachable_distinguishable N D hD w hinj
    (fun _ _ _ _ hne => corollary2_pairwise_distinguishable N hcoreach hne)

/-! ## Section 3: General Multiple Concatenation Subset Automaton and Valid Tuples (`Prop 4`) -/

/-- State tuple type for the subset automaton of the `k`-fold concatenation of DFAs
`A : (i : Fin k) → RS59DFA (Q i) α`. -/
abbrev ConcatTuple {k : ℕ} (Q : Fin k → Type) :=
  (i : Fin k) → Finset (Q i)

/-- **Definition 3 (Valid Tuple):** A `k`-tuple `S : ConcatTuple Q` is valid for `A` iff:
1. `|S 0| = 1`,
2. for `i + 1 < k`, `S i = ∅ → S (i + 1) = ∅`, and
3. for `i + 1 < k`, `(∃ q ∈ S i, (A i).accept q = true) → (A (i + 1)).start ∈ S (i + 1)`. -/
structure IsValidTuple {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    (A : (i : Fin k) → RS59DFA (Q i) α) (S : ConcatTuple Q) : Prop where
  head_card : (S ⟨0, hk⟩).card = 1
  empty_next : ∀ {i : ℕ} (hi : i + 1 < k),
    S ⟨i, Nat.lt_of_succ_lt hi⟩ = ∅ → S ⟨i + 1, hi⟩ = ∅
  accept_next : ∀ {i : ℕ} (hi : i + 1 < k),
    (∃ q ∈ S ⟨i, Nat.lt_of_succ_lt hi⟩, (A ⟨i, Nat.lt_of_succ_lt hi⟩).accept q = true) →
    (A ⟨i + 1, hi⟩).start ∈ S ⟨i + 1, hi⟩

/-- Decidability of `IsValidTuple` for finite state sets. -/
instance decidableIsValidTuple {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (S : ConcatTuple Q) : Decidable (IsValidTuple hk A S) :=
  decidable_of_iff
    ((S ⟨0, hk⟩).card = 1 ∧
      (∀ i : Fin k, ∀ hi : i.val + 1 < k,
        (S i = ∅ → S ⟨i.val + 1, hi⟩ = ∅) ∧
        ((∃ q ∈ S i, (A i).accept q = true) → (A ⟨i.val + 1, hi⟩).start ∈ S ⟨i.val + 1, hi⟩)))
    ⟨fun ⟨h1, h2⟩ =>
      ⟨h1, fun hi => (h2 ⟨_, Nat.lt_of_succ_lt hi⟩ hi).1,
        fun hi => (h2 ⟨_, Nat.lt_of_succ_lt hi⟩ hi).2⟩,
     fun h => ⟨h.head_card, fun _ hi => ⟨h.empty_next hi, h.accept_next hi⟩⟩⟩

/-- Forward ε-closure propagation across `k` components from a raw subset tuple `T`. -/
def epsPropagateAux {k : ℕ} {Q : Fin k → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α) (T : ConcatTuple Q) :
    (m : ℕ) → (hm : m < k) → Finset (Q ⟨m, hm⟩)
  | 0, hm => T ⟨0, hm⟩
  | m + 1, hm =>
      let prev := epsPropagateAux A T m (Nat.lt_of_succ_lt hm)
      if ∃ q ∈ prev, (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true then
        insert (A ⟨m + 1, hm⟩).start (T ⟨m + 1, hm⟩)
      else
        T ⟨m + 1, hm⟩

/-- Full ε-closure propagation producing a `ConcatTuple Q`. -/
def epsPropagate {k : ℕ} {Q : Fin k → Type} {α : Type} [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α) (T : ConcatTuple Q) : ConcatTuple Q :=
  fun i => epsPropagateAux A T i.val i.isLt

/-- Exact characterization of `epsPropagate` at component `0`. -/
@[simp] theorem epsPropagate_zero {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) (T : ConcatTuple Q) :
    epsPropagate A T ⟨0, hk⟩ = T ⟨0, hk⟩ := rfl

/-- Exact characterization of `epsPropagate` at component `m + 1`. -/
theorem epsPropagate_succ {k : ℕ} {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) (T : ConcatTuple Q)
    {m : ℕ} (hm : m + 1 < k) :
    epsPropagate A T ⟨m + 1, hm⟩ =
      if ∃ q ∈ epsPropagate A T ⟨m, Nat.lt_of_succ_lt hm⟩,
          (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept q = true then
        insert (A ⟨m + 1, hm⟩).start (T ⟨m + 1, hm⟩)
      else
        T ⟨m + 1, hm⟩ := rfl

/-- Initial state of the general `k`-fold concatenation subset DFA. -/
def concatInitTuple {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) : ConcatTuple Q :=
  epsPropagate A (fun i => if h0 : i = ⟨0, hk⟩ then h0 ▸ {(A ⟨0, hk⟩).start} else ∅)

/-- One-step transition of the general `k`-fold concatenation subset DFA on symbol `a`. -/
def concatStepTuple {k : ℕ} {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (S : ConcatTuple Q) (a : α) : ConcatTuple Q :=
  epsPropagate A (fun i => (S i).image (fun q => (A i).step q a))

/-- General `k`-fold concatenation subset DFA (exact determinization of the `k`-fold ε-NFA). -/
def concatSubsetDFA {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) :
    RS59DFA (ConcatTuple Q) α where
  start := concatInitTuple hk A
  step := concatStepTuple A
  accept := fun S => decide (∃ q ∈ S ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
    (A ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).accept q = true)

/-- Helper: `epsPropagate` ensures condition (3) whenever `T` preserves emptiness or on valid
inputs. -/
theorem concatInitTuple_valid {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) :
    IsValidTuple hk A (concatInitTuple hk A) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [concatInitTuple]
  · intro i hi hzero
    have hne0 : (⟨i + 1, hi⟩ : Fin k) ≠ ⟨0, hk⟩ := fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [concatInitTuple, epsPropagate_succ A _ hi,
      dite_eq_right_of_eq_false (eq_false hne0)]
    split_ifs with hacc
    · exfalso
      obtain ⟨q, hq, _⟩ := hacc
      change q ∈ concatInitTuple hk A ⟨i, Nat.lt_of_succ_lt hi⟩ at hq
      rw [hzero] at hq
      exact Finset.notMem_empty q hq
    · rfl
  · intro i hi hacc
    have hne0 : (⟨i + 1, hi⟩ : Fin k) ≠ ⟨0, hk⟩ := fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [concatInitTuple, epsPropagate_succ A _ hi,
      dite_eq_right_of_eq_false (eq_false hne0)]
    split_ifs with hacc'
    · exact Finset.mem_insert_self _ _
    · exact absurd hacc hacc'

/-- `concatStepTuple` preserves `IsValidTuple`. -/
theorem concatStepTuple_valid {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    {S : ConcatTuple Q} (hS : IsValidTuple hk A S) (a : α) :
    IsValidTuple hk A (concatStepTuple A S a) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (S ⟨0, hk⟩).card = 1 := hS.head_card
    obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp h0
    simp [concatStepTuple, hq₀]
  · intro i hi hzero
    rw [concatStepTuple, epsPropagate_succ A _ hi]
    split_ifs with hacc
    · exfalso
      obtain ⟨q, hq, _⟩ := hacc
      change q ∈ concatStepTuple A S a ⟨i, Nat.lt_of_succ_lt hi⟩ at hq
      rw [hzero] at hq
      exact Finset.notMem_empty q hq
    · have hSi_empty : S ⟨i, Nat.lt_of_succ_lt hi⟩ = ∅ := by
        by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hmem : (A ⟨i, Nat.lt_of_succ_lt hi⟩).step q a ∈
            concatStepTuple A S a ⟨i, Nat.lt_of_succ_lt hi⟩ := by
          cases i with
          | zero =>
              simp only [concatStepTuple, epsPropagate_zero]
              exact Finset.mem_image_of_mem _ hq
          | succ m =>
              simp only [concatStepTuple, epsPropagate_succ A _ (Nat.lt_of_succ_lt hi)]
              split_ifs
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)
              · exact Finset.mem_image_of_mem _ hq
        rw [hzero] at hmem
        exact Finset.notMem_empty _ hmem
      have hSi1_empty : S ⟨i + 1, hi⟩ = ∅ := hS.empty_next hi hSi_empty
      simp [hSi1_empty]
  · intro i hi hacc
    rw [concatStepTuple, epsPropagate_succ A _ hi]
    split_ifs with hacc'
    · exact Finset.mem_insert_self _ _
    · exact absurd hacc hacc'

/-- Every reachable state of `concatSubsetDFA A` satisfies `IsValidTuple`. -/
theorem concatSubsetDFA_eval_valid {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) (w : List α) :
    IsValidTuple hk A ((concatSubsetDFA hk A).eval w) := by
  have hgen : ∀ (w : List α) (S : ConcatTuple Q), IsValidTuple hk A S →
      IsValidTuple hk A ((concatSubsetDFA hk A).evalFrom S w) := by
    intro w
    induction w with
    | nil => intro S hS; exact hS
    | cons a w ih =>
        intro S hS
        exact ih _ (concatStepTuple_valid hk A hS a)
  exact hgen w _ (concatInitTuple_valid hk A)

/-- Core state invariant of `concatSubsetDFA A`: `q ∈ (concatSubsetDFA hk A).eval w i` iff `w`
splits as `u ++ v` with `u ∈ prefixConcat (fun j => rs59Lang (A j)) i.val _` and
`(A i).eval v = q`. -/
theorem concatSubsetDFA_eval_mem_iff {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) (w : List α) :
    ∀ (m : ℕ) (hm : m < k) (q : Q ⟨m, hm⟩),
      q ∈ (concatSubsetDFA hk A).eval w ⟨m, hm⟩ ↔
        ∃ u v : List α, u ++ v = w ∧
          u ∈ prefixConcat (fun j => rs59Lang (A j)) m (Nat.le_of_lt hm) ∧
          (A ⟨m, hm⟩).eval v = q := by
  induction w using List.reverseRecOn with
  | nil =>
      intro m hm q
      induction m with
      | zero =>
          simp only [RS59DFA.eval, RS59DFA.evalFrom_nil, concatSubsetDFA, concatInitTuple,
            epsPropagate_zero, prefixConcat_zero, Language.mem_one]
          split_ifs with h0
          · rw [Finset.mem_singleton]
            constructor
            · rintro rfl
              exact ⟨[], [], rfl, rfl, rfl⟩
            · rintro ⟨u, v, huv, rfl, hq⟩
              simp only [List.nil_append] at huv
              subst huv
              exact hq.symm
          · exact absurd True.intro h0
      | succ m ihm =>
          have hne0 : (⟨m + 1, hm⟩ : Fin k) ≠ ⟨0, hk⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          simp only [RS59DFA.eval, RS59DFA.evalFrom_nil, concatSubsetDFA, concatInitTuple,
            epsPropagate_succ A _ hm, dite_eq_right_of_eq_false (eq_false hne0)]
          split_ifs with hacc
          · simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
            obtain ⟨q', hq', hq'acc⟩ := hacc
            have hq'_ev := (ihm (Nat.lt_of_succ_lt hm) q').mp hq'
            obtain ⟨u, v, huv, hu, hqv⟩ := hq'_ev
            constructor
            · rintro rfl
              refine ⟨[], [], rfl, ?_, rfl⟩
              rw [prefixConcat_succ _ (Nat.lt_of_succ_lt hm), Language.mem_mul]
              exact ⟨u, hu, v, by rw [mem_rs59Lang, RS59DFA.accepts, hqv]; exact hq'acc, huv⟩
            · rintro ⟨u', v', huv', _, hv'⟩
              have hv0 : v' = [] := (List.append_eq_nil_iff.mp huv').2
              subst hv0
              exact hv'.symm
          · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
            intro u v huv hu _
            rcases List.append_eq_nil_iff.mp huv with ⟨rfl, rfl⟩
            rw [prefixConcat_succ _ (Nat.lt_of_succ_lt hm), Language.mem_mul] at hu
            obtain ⟨u', hu', v', hv', hnil⟩ := hu
            rcases List.append_eq_nil_iff.mp hnil with ⟨rfl, rfl⟩
            apply hacc
            refine ⟨(A ⟨m, Nat.lt_of_succ_lt hm⟩).start,
              (ihm (Nat.lt_of_succ_lt hm) _).mpr ⟨[], [], rfl, hu', rfl⟩, ?_⟩
            rwa [mem_rs59Lang, RS59DFA.accepts] at hv'
  | append_singleton w a ih =>
      intro m hm q
      have heval : (concatSubsetDFA hk A).eval (w ++ [a]) =
          concatStepTuple A ((concatSubsetDFA hk A).eval w) a := by
        simp [RS59DFA.eval, concatSubsetDFA]
      rw [heval]
      induction m with
      | zero =>
          simp only [concatStepTuple, epsPropagate_zero, Finset.mem_image, prefixConcat_zero,
            Language.mem_one]
          constructor
          · rintro ⟨q', hq', rfl⟩
            obtain ⟨u, v, huv, hu, hqv⟩ := (ih 0 hm q').mp hq'
            have hu0 : u = [] := hu
            subst hu0
            simp only [List.nil_append] at huv
            refine ⟨[], w ++ [a], rfl, rfl, ?_⟩
            rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
              RS59DFA.evalFrom_nil]
            change (A ⟨0, hm⟩).step ((A ⟨0, hm⟩).eval w) a = (A ⟨0, hm⟩).step q' a
            rw [← huv, hqv]
          · rintro ⟨u, v, huv, hu, hqv⟩
            have hu0 : u = [] := hu
            subst hu0
            simp only [List.nil_append] at huv
            refine ⟨(A ⟨0, hm⟩).eval w, (ih 0 hm _).mpr ⟨[], w, rfl, rfl, rfl⟩, ?_⟩
            rw [← hqv, huv]
            simp only [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
              RS59DFA.evalFrom_nil]
      | succ m ihm =>
          simp only [concatStepTuple, epsPropagate_succ A _ hm]
          split_ifs with hacc
          · simp only [Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (rfl | ⟨q', hq', rfl⟩)
              · obtain ⟨r, hr, hracc⟩ := hacc
                obtain ⟨u, v, huv, hu, hrv⟩ := (ihm (Nat.lt_of_succ_lt hm) r).mp hr
                refine ⟨w ++ [a], [], List.append_nil _, ?_, rfl⟩
                rw [prefixConcat_succ _ (Nat.lt_of_succ_lt hm), Language.mem_mul]
                exact ⟨u, hu, v, by rw [mem_rs59Lang, RS59DFA.accepts, hrv]; exact hracc, huv⟩
              · obtain ⟨u, v, huv, hu, hqv⟩ := (ih (m + 1) hm q').mp hq'
                refine ⟨u, v ++ [a], by rw [← List.append_assoc, huv], hu, ?_⟩
                rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
                  RS59DFA.evalFrom_nil]
                exact congrArg (fun x => (A ⟨m + 1, hm⟩).step x a) hqv
            · rintro ⟨u, v, huv, hu, hqv⟩
              cases v using List.reverseRecOn with
              | nil =>
                  simp only [List.append_nil] at huv
                  subst huv
                  exact Or.inl hqv.symm
              | append_singleton v' b =>
                  have h1 : (u ++ v') ++ [b] = w ++ [a] := by simpa [List.append_assoc] using huv
                  have hb : b = a := (List.cons.inj (List.append_inj_right' h1 rfl)).1
                  have huv' : u ++ v' = w := List.append_inj_left' h1 rfl
                  subst hb
                  right
                  refine ⟨(A ⟨m + 1, hm⟩).eval v', (ih (m + 1) hm _).mpr ⟨u, v', huv', hu, rfl⟩, ?_⟩
                  rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
                    RS59DFA.evalFrom_nil] at hqv
                  exact hqv
          · simp only [Finset.mem_image]
            constructor
            · rintro ⟨q', hq', rfl⟩
              obtain ⟨u, v, huv, hu, hqv⟩ := (ih (m + 1) hm q').mp hq'
              refine ⟨u, v ++ [a], by rw [← List.append_assoc, huv], hu, ?_⟩
              rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
                RS59DFA.evalFrom_nil]
              exact congrArg (fun x => (A ⟨m + 1, hm⟩).step x a) hqv
            · rintro ⟨u, v, huv, hu, hqv⟩
              cases v using List.reverseRecOn with
              | nil =>
                  simp only [List.append_nil] at huv
                  subst huv
                  exfalso
                  rw [prefixConcat_succ _ (Nat.lt_of_succ_lt hm), Language.mem_mul] at hu
                  obtain ⟨u', hu', v', hv', huv'⟩ := hu
                  apply hacc
                  refine ⟨(A ⟨m, Nat.lt_of_succ_lt hm⟩).eval v', ?_, ?_⟩
                  · exact (ihm (Nat.lt_of_succ_lt hm) _).mpr ⟨u', v', huv', hu', rfl⟩
                  · rwa [mem_rs59Lang, RS59DFA.accepts] at hv'
              | append_singleton v' b =>
                  have h1 : (u ++ v') ++ [b] = w ++ [a] := by simpa [List.append_assoc] using huv
                  have hb : b = a := (List.cons.inj (List.append_inj_right' h1 rfl)).1
                  have huv' : u ++ v' = w := List.append_inj_left' h1 rfl
                  subst hb
                  refine ⟨(A ⟨m + 1, hm⟩).eval v', (ih (m + 1) hm _).mpr ⟨u, v', huv', hu, rfl⟩, ?_⟩
                  rw [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
                    RS59DFA.evalFrom_nil] at hqv
                  exact hqv

/-- Acceptance of `concatSubsetDFA hk A` equals `kConcat (fun i => rs59Lang (A i))`. -/
theorem concatSubsetDFA_accepts {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) (w : List α) :
    (concatSubsetDFA hk A).accepts w ↔ w ∈ kConcat (fun i => rs59Lang (A i)) := by
  have hk1 : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
  unfold RS59DFA.accepts
  simp only [concatSubsetDFA, decide_eq_true_eq]
  have hmem := concatSubsetDFA_eval_mem_iff hk A w (k - 1) hk1
  have hpref : prefixConcat (fun j => rs59Lang (A j)) k (le_refl k) =
      kConcat (fun j => rs59Lang (A j)) := prefixConcat_full _
  have heq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  constructor
  · rintro ⟨q, hq, hacc⟩
    obtain ⟨u, v, huv, hu, hqv⟩ := (hmem q).mp hq
    have hv_mem : v ∈ rs59Lang (A ⟨k - 1, hk1⟩) := by
      rw [mem_rs59Lang, RS59DFA.accepts, hqv]
      exact hacc
    have hmul : w ∈ prefixConcat (fun j => rs59Lang (A j)) (k - 1) (Nat.le_of_lt hk1) *
        rs59Lang (A ⟨k - 1, hk1⟩) :=
      Language.mem_mul.mpr ⟨u, hu, v, hv_mem, huv⟩
    rw [← prefixConcat_succ _ hk1] at hmul
    have hfull : prefixConcat (fun j => rs59Lang (A j)) (k - 1 + 1) hk1 =
        kConcat (fun i => rs59Lang (A i)) := by
      convert hpref using 2
    exact hfull ▸ hmul
  · intro hw
    rw [← hpref] at hw
    have hhw : w ∈ prefixConcat (fun j => rs59Lang (A j)) (k - 1 + 1) hk1 := by
      convert hw using 2
    rw [prefixConcat_succ _ hk1, Language.mem_mul] at hhw
    obtain ⟨u, hu, v, hv, huv⟩ := hhw
    refine ⟨(A ⟨k - 1, hk1⟩).eval v, (hmem _).mpr ⟨u, v, huv, hu, rfl⟩, ?_⟩
    rwa [mem_rs59Lang, RS59DFA.accepts] at hv

/-- Restricted DFA on `{S : ConcatTuple Q // IsValidTuple hk A S}` recognizing `kConcat`. -/
def validTupleDFA {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) :
    RS59DFA {S : ConcatTuple Q // IsValidTuple hk A S} α where
  start := ⟨concatInitTuple hk A, concatInitTuple_valid hk A⟩
  step := fun S a => ⟨concatStepTuple A S.1 a, concatStepTuple_valid hk A S.2 a⟩
  accept := fun S => (concatSubsetDFA hk A).accept S.1

/-- `validTupleDFA` tracks `concatSubsetDFA` in lockstep. -/
theorem validTupleDFA_evalFrom {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (S : {S : ConcatTuple Q // IsValidTuple hk A S}) (w : List α) :
    ((validTupleDFA hk A).evalFrom S w).1 = (concatSubsetDFA hk A).evalFrom S.1 w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih => exact ih ⟨concatStepTuple A S.1 a, concatStepTuple_valid hk A S.2 a⟩

/-- **Proposition 4 (`prop:valid`, Upper Bound by Valid States):**
The language `kConcat (fun i => rs59Lang (A i))` is recognized by the finite DFA
`validTupleDFA hk A` whose state count equals `Fintype.card {S : ConcatTuple Q // IsValidTuple hk A S}`. -/
theorem prop4_valid_state_upper_bound {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α) :
    ∃ (D : DFA α {S : ConcatTuple Q // IsValidTuple hk A S}),
      D.accepts = kConcat (fun i => rs59Lang (A i)) ∧
      dfaSize D = Fintype.card {S : ConcatTuple Q // IsValidTuple hk A S} := by
  refine ⟨rs59ToMathlibDFA (validTupleDFA hk A), ?_, rfl⟩
  ext w
  rw [rs59ToMathlibDFA_accepts]
  have hacc : (validTupleDFA hk A).accepts w ↔ (concatSubsetDFA hk A).accepts w := by
    change (concatSubsetDFA hk A).accept ((validTupleDFA hk A).evalFrom
        (validTupleDFA hk A).start w).1 = true ↔
      (concatSubsetDFA hk A).accept ((concatSubsetDFA hk A).evalFrom
        (concatSubsetDFA hk A).start w) = true
    rw [validTupleDFA_evalFrom]
    rfl
  exact hacc.trans (concatSubsetDFA_accepts hk A w)

/-- **Proposition 4 (Mathlib `DFA` Form):** For arbitrary Mathlib DFAs `D : (i : Fin k) → DFA α (Q i)`,
their `k`-fold concatenation is accepted by a finite DFA of size at most the number of valid
tuples of `mathlibToRS59DFA ∘ D`. -/
theorem prop4_mathlib_dfa_upper_bound {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] (D : (i : Fin k) → DFA α (Q i)) :
    ∃ (Q' : Type) (_ : Fintype Q') (M : DFA α Q'),
      M.accepts = kConcat (fun i => (D i).accepts) ∧
      dfaSize M = @Fintype.card {S : ConcatTuple Q //
        letI := Classical.decPred
        IsValidTuple hk (fun i => mathlibToRS59DFA (D i)) S}
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance) := by
  classical
  let A : (i : Fin k) → RS59DFA (Q i) α := fun i => mathlibToRS59DFA (D i)
  obtain ⟨M, hM, hsz⟩ := prop4_valid_state_upper_bound hk A
  have hlang : kConcat (fun i => rs59Lang (A i)) = kConcat (fun i => (D i).accepts) := by
    congr 1; funext i; exact rs59Lang_mathlibToRS59DFA (D i)
  refine ⟨_, inferInstance, M, hM.trans hlang, ?_⟩
  convert hsz

/-! ### Simple `RS59NFA` Construction (when `∀ i < k - 1, sᵢ ∉ Fᵢ`) -/

/-- Direct ε-free `RS59NFA` for `k`-fold concatenation of DFAs `Aᵢ` with `sᵢ ∉ Fᵢ` for `i < k - 1`. -/
def simpleConcatNFA {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α) :
    RS59NFA (Σ i : Fin k, Q i) α where
  start := fun x => decide (x = ⟨⟨0, hk⟩, (A ⟨0, hk⟩).start⟩)
  step := fun x a y =>
    (if h : x.1 = y.1 then decide (h ▸ (A x.1).step x.2 a = y.2) else false) ||
    (if hi : x.1.val + 1 < k then
      if h : (⟨x.1.val + 1, hi⟩ : Fin k) = y.1 then
        decide ((A x.1).accept ((A x.1).step x.2 a) = true ∧
          h ▸ (A ⟨x.1.val + 1, hi⟩).start = y.2)
      else false
    else false)
  accept := fun x => decide (x.1.val = k - 1 ∧ (A x.1).accept x.2 = true)

/-- Exact characterization of `(simpleConcatNFA hk A).step x a y = true`. -/
@[simp] theorem simpleConcatNFA_step_eq_true {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, DecidableEq (Q i)] (A : (i : Fin k) → RS59DFA (Q i) α)
    (x y : Σ i : Fin k, Q i) (a : α) :
    (simpleConcatNFA hk A).step x a y = true ↔
      (x.1 = y.1 ∧ HEq ((A x.1).step x.2 a) y.2) ∨
      (∃ (hi : x.1.val + 1 < k),
        y.1 = ⟨x.1.val + 1, hi⟩ ∧
        (A x.1).accept ((A x.1).step x.2 a) = true ∧
        HEq y.2 (A ⟨x.1.val + 1, hi⟩).start) := by
  rcases x with ⟨xi, xq⟩
  rcases y with ⟨yi, yq⟩
  simp only [simpleConcatNFA, Bool.or_eq_true]
  constructor
  · rintro (h1 | h2)
    · split_ifs at h1 with h
      simp only [decide_eq_true_eq] at h1
      cases h
      exact Or.inl ⟨rfl, heq_of_eq h1⟩
    · split_ifs at h2 with hi h
      simp only [decide_eq_true_eq] at h2
      cases h
      exact Or.inr ⟨hi, rfl, h2.1, heq_of_eq h2.2.symm⟩
  · rintro (⟨h, hheq⟩ | ⟨hi, h, hacc, hheq⟩)
    · left
      rw [dite_eq_left_of_eq_true (eq_true h), decide_eq_true_eq]
      cases h
      exact eq_of_heq hheq
    · right
      rw [dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true h.symm),
        decide_eq_true_eq]
      refine ⟨hacc, ?_⟩
      cases h
      exact (eq_of_heq hheq).symm

/-- Projection of a `Finset (Σ i : Fin k, Q i)` to a `ConcatTuple Q`. -/
def sigmaFinsetToTuple {k : ℕ} {Q : Fin k → Type} [∀ i, DecidableEq (Q i)]
    (S : Finset (Σ i : Fin k, Q i)) : ConcatTuple Q :=
  fun i => S.biUnion (fun x => if h : x.1 = i then {h ▸ x.2} else ∅)

/-- Clean membership characterization for `sigmaFinsetToTuple`. -/
@[simp] theorem mem_sigmaFinsetToTuple {k : ℕ} {Q : Fin k → Type} [∀ i, DecidableEq (Q i)]
    (S : Finset (Σ i : Fin k, Q i)) (i : Fin k) (q : Q i) :
    q ∈ sigmaFinsetToTuple S i ↔ ⟨i, q⟩ ∈ S := by
  simp only [sigmaFinsetToTuple, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j, r⟩, hmem, hr⟩
    split_ifs at hr with h
    · subst h
      simp only [Finset.mem_singleton] at hr
      rw [hr]
      exact hmem
    · exact False.elim (Finset.notMem_empty _ hr)
  · intro hmem
    exact ⟨⟨i, q⟩, hmem, by simp⟩

/-- Tuple to sigma-finset conversion (inverse of `sigmaFinsetToTuple` when `[∀ i, Fintype (Q i)]`). -/
def tupleToSigmaFinset {k : ℕ} {Q : Fin k → Type} [∀ i, DecidableEq (Q i)]
    (T : ConcatTuple Q) : Finset (Σ i : Fin k, Q i) :=
  Finset.univ.biUnion (fun i => (T i).map ⟨fun q => ⟨i, q⟩, fun _ _ h => eq_of_heq (Sigma.ext_iff.mp h).2⟩)

/-- Membership in `tupleToSigmaFinset T`. -/
@[simp] theorem mem_tupleToSigmaFinset {k : ℕ} {Q : Fin k → Type} [∀ i, DecidableEq (Q i)]
    (T : ConcatTuple Q) (x : Σ i : Fin k, Q i) :
    x ∈ tupleToSigmaFinset T ↔ x.2 ∈ T x.1 := by
  simp only [tupleToSigmaFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨i, q, hq, hEq⟩
    cases hEq
    exact hq
  · intro hx
    exact ⟨x.1, x.2, hx, rfl⟩

/-- `sigmaFinsetToTuple` and `tupleToSigmaFinset` are mutual inverses. -/
theorem sigmaFinsetToTuple_tupleToSigmaFinset {k : ℕ} {Q : Fin k → Type}
    [∀ i, DecidableEq (Q i)] (T : ConcatTuple Q) :
    sigmaFinsetToTuple (tupleToSigmaFinset T) = T := by
  funext i; ext q; simp

/-- `tupleToSigmaFinset` is left inverse to `sigmaFinsetToTuple`. -/
theorem tupleToSigmaFinset_sigmaFinsetToTuple {k : ℕ} {Q : Fin k → Type}
    [∀ i, DecidableEq (Q i)] (S : Finset (Σ i : Fin k, Q i)) :
    tupleToSigmaFinset (sigmaFinsetToTuple S) = S := by
  ext ⟨i, q⟩; simp

/-- When `∀ i, i.val + 1 < k → (A i).accept (A i).start = false`, `simpleConcatNFA` and
`concatSubsetDFA` agree state-for-state on every word `w`. -/
theorem simpleConcatNFA_subsetDFA_eval {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α)
    (hns : ∀ (i : Fin k), i.val + 1 < k → (A i).accept (A i).start = false)
    (w : List α) :
    sigmaFinsetToTuple ((RS59NFA.subsetDFA (simpleConcatNFA hk A)).eval w) =
      (concatSubsetDFA hk A).eval w := by
  have hstart_eq : sigmaFinsetToTuple (RS59NFA.subsetDFA (simpleConcatNFA hk A)).start =
      concatInitTuple hk A := by
    funext i
    have hinit : ∀ (m : ℕ) (hm : m < k) (q : Q ⟨m, hm⟩),
        (q ∈ sigmaFinsetToTuple (RS59NFA.subsetDFA (simpleConcatNFA hk A)).start ⟨m, hm⟩) ↔
        (q ∈ concatInitTuple hk A ⟨m, hm⟩) := by
      intro m hm
      induction m with
      | zero =>
          intro q
          simp only [RS59NFA.subsetDFA, simpleConcatNFA, concatInitTuple, epsPropagate_zero,
            mem_sigmaFinsetToTuple, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq]
          split_ifs with h0
          · simp only [Finset.mem_singleton, Sigma.ext_iff, heq_iff_eq, true_and]
          · exact absurd True.intro h0
      | succ m ihm =>
          intro q
          have hm0 : (⟨m + 1, hm⟩ : Fin k) ≠ ⟨0, hk⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          simp only [RS59NFA.subsetDFA, mem_sigmaFinsetToTuple, Finset.mem_filter,
            Finset.mem_univ, true_and, simpleConcatNFA, decide_eq_true_eq,
            concatInitTuple, epsPropagate_succ A _ hm,
            dite_eq_right_of_eq_false (eq_false hm0)]
          have hL : (⟨⟨m + 1, hm⟩, q⟩ : Σ i : Fin k, Q i) = ⟨⟨0, hk⟩, (A ⟨0, hk⟩).start⟩ ↔ False := by
            simp [Sigma.ext_iff, hm0]
          rw [hL, false_iff]
          split_ifs with hacc
          · exfalso
            obtain ⟨r, hr, hracc⟩ := hacc
            have hr' := (ihm (Nat.lt_of_succ_lt hm) r).mpr hr
            simp only [RS59NFA.subsetDFA, mem_sigmaFinsetToTuple, Finset.mem_filter,
              Finset.mem_univ, true_and, simpleConcatNFA, decide_eq_true_eq] at hr'
            have heq0 : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin k) = ⟨0, hk⟩ :=
              Sigma.ext_iff.mp hr' |>.1
            have hmzero : m = 0 := by
              have hv := congrArg Fin.val heq0
              dsimp only at hv
              exact hv
            subst hmzero
            have hr0 : r = (A ⟨0, hk⟩).start := eq_of_heq (Sigma.ext_iff.mp hr').2
            rw [hr0, hns ⟨0, hk⟩ hm] at hracc
            cases hracc
          · simp
    ext q; exact hinit i.val i.isLt q
  have hstep_eq : ∀ (S : Finset (Σ i : Fin k, Q i)) (a : α),
      IsValidTuple hk A (sigmaFinsetToTuple S) →
      sigmaFinsetToTuple ((RS59NFA.subsetDFA (simpleConcatNFA hk A)).step S a) =
        concatStepTuple A (sigmaFinsetToTuple S) a := by
    intro S a _hval
    funext i
    have hstep_m : ∀ (m : ℕ) (hm : m < k) (q : Q ⟨m, hm⟩),
        q ∈ sigmaFinsetToTuple ((RS59NFA.subsetDFA (simpleConcatNFA hk A)).step S a) ⟨m, hm⟩ ↔
        q ∈ concatStepTuple A (sigmaFinsetToTuple S) a ⟨m, hm⟩ := by
      intro m hm
      induction m with
      | zero =>
          intro q
          simp only [RS59NFA.subsetDFA, mem_sigmaFinsetToTuple, Finset.mem_filter,
            Finset.mem_univ, true_and, simpleConcatNFA_step_eq_true,
            concatStepTuple, epsPropagate_zero, Finset.mem_image]
          constructor
          · rintro ⟨⟨j, r⟩, hrS, (⟨hj, hstep⟩ | ⟨hi, hj, _⟩)⟩
            · subst hj
              exact ⟨r, hrS, eq_of_heq hstep⟩
            · have hv : (⟨0, hm⟩ : Fin k).val = j.val + 1 := congrArg Fin.val hj
              dsimp only at hv
              omega
          · rintro ⟨r, hrS, hstep⟩
            exact ⟨⟨⟨0, hm⟩, r⟩, hrS, Or.inl ⟨rfl, heq_of_eq hstep⟩⟩
      | succ m _ =>
          intro q
          simp only [RS59NFA.subsetDFA, mem_sigmaFinsetToTuple, Finset.mem_filter,
            Finset.mem_univ, true_and, simpleConcatNFA_step_eq_true,
            concatStepTuple, epsPropagate_succ A _ hm]
          have hcond : (∃ r ∈ epsPropagate A (fun i => (sigmaFinsetToTuple S i).image
              (fun q => (A i).step q a)) ⟨m, Nat.lt_of_succ_lt hm⟩,
              (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept r = true) ↔
              (∃ q₀ : Q ⟨m, Nat.lt_of_succ_lt hm⟩,
                ⟨⟨m, Nat.lt_of_succ_lt hm⟩, q₀⟩ ∈ S ∧
                (A ⟨m, Nat.lt_of_succ_lt hm⟩).accept ((A ⟨m, Nat.lt_of_succ_lt hm⟩).step q₀ a) = true) := by
            cases m with
            | zero =>
                simp only [epsPropagate_zero, Finset.mem_image, mem_sigmaFinsetToTuple]
                constructor
                · rintro ⟨r, ⟨q₀, hq₀, rfl⟩, hracc⟩
                  exact ⟨q₀, hq₀, hracc⟩
                · rintro ⟨q₀, hq₀, hracc⟩
                  exact ⟨_, ⟨q₀, hq₀, rfl⟩, hracc⟩
            | succ m' =>
                simp only [epsPropagate_succ A _ (Nat.lt_of_succ_lt hm)]
                split_ifs with hprev
                · simp only [Finset.mem_insert, Finset.mem_image, mem_sigmaFinsetToTuple]
                  constructor
                  · rintro ⟨r, rfl | ⟨q₀, hq₀, rfl⟩, hracc⟩
                    · exfalso
                      rw [hns ⟨m' + 1, Nat.lt_of_succ_lt hm⟩ hm] at hracc
                      cases hracc
                    · exact ⟨q₀, hq₀, hracc⟩
                  · rintro ⟨q₀, hq₀, hracc⟩
                    exact ⟨_, Or.inr ⟨q₀, hq₀, rfl⟩, hracc⟩
                · simp only [Finset.mem_image, mem_sigmaFinsetToTuple]
                  constructor
                  · rintro ⟨r, ⟨q₀, hq₀, rfl⟩, hracc⟩
                    exact ⟨q₀, hq₀, hracc⟩
                  · rintro ⟨q₀, hq₀, hracc⟩
                    exact ⟨_, ⟨q₀, hq₀, rfl⟩, hracc⟩
          split_ifs with hacc
          · obtain ⟨q₀, hq₀, hq₀acc⟩ := hcond.mp hacc
            simp only [Finset.mem_insert, Finset.mem_image, mem_sigmaFinsetToTuple]
            constructor
            · rintro ⟨⟨j, r⟩, hrS, (⟨hj, hstep⟩ | ⟨hi, hj, haccr, hq⟩)⟩
              · subst hj
                exact Or.inr ⟨r, hrS, eq_of_heq hstep⟩
              · have hjm : j = ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext (by
                  have hv := congrArg Fin.val hj
                  dsimp only at hv
                  exact Nat.succ.inj hv.symm)
                subst hjm
                dsimp only at hq
                have hq' : q = (A ⟨m + 1, hm⟩).start := eq_of_heq hq
                exact Or.inl hq'
            · rintro (rfl | ⟨r, hrS, rfl⟩)
              · exact ⟨⟨⟨m, Nat.lt_of_succ_lt hm⟩, q₀⟩, hq₀,
                  Or.inr ⟨hm, rfl, hq₀acc, HEq.rfl⟩⟩
              · exact ⟨⟨⟨m + 1, hm⟩, r⟩, hrS, Or.inl ⟨rfl, HEq.rfl⟩⟩
          · simp only [Finset.mem_image, mem_sigmaFinsetToTuple]
            constructor
            · rintro ⟨⟨j, r⟩, hrS, (⟨hj, hstep⟩ | ⟨hi, hj, haccr, hq⟩)⟩
              · subst hj
                exact ⟨r, hrS, eq_of_heq hstep⟩
              · exfalso
                apply hacc
                rw [hcond]
                have hjm : j = ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext (by
                  have hv := congrArg Fin.val hj
                  dsimp only at hv
                  exact Nat.succ.inj hv.symm)
                subst hjm
                exact ⟨r, hrS, haccr⟩
            · rintro ⟨r, hrS, rfl⟩
              exact ⟨⟨⟨m + 1, hm⟩, r⟩, hrS, Or.inl ⟨rfl, HEq.rfl⟩⟩
    ext q; exact hstep_m i.val i.isLt q
  induction w using List.reverseRecOn with
  | nil => exact hstart_eq
  | append_singleton w a ih =>
      simp only [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
        RS59DFA.evalFrom_nil] at ih ⊢
      have hval : IsValidTuple hk A
          (sigmaFinsetToTuple ((RS59NFA.subsetDFA (simpleConcatNFA hk A)).evalFrom
            (RS59NFA.subsetDFA (simpleConcatNFA hk A)).start w)) := by
        rw [ih]
        exact concatSubsetDFA_eval_valid hk A w
      rw [hstep_eq _ a hval, ih]
      rfl

/-- `simpleConcatNFA hk A` (via `subsetDFA`) accepts `kConcat (fun i => rs59Lang (A i))`
whenever `sᵢ ∉ Fᵢ` for `i < k - 1`. -/
theorem simpleConcatNFA_accepts {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α)
    (hns : ∀ (i : Fin k), i.val + 1 < k → (A i).accept (A i).start = false) :
    rs59Lang (RS59NFA.subsetDFA (simpleConcatNFA hk A)) =
      kConcat (fun i => rs59Lang (A i)) := by
  ext w
  rw [mem_rs59Lang, ← concatSubsetDFA_accepts hk A w]
  unfold RS59DFA.accepts
  have hev := simpleConcatNFA_subsetDFA_eval hk A hns w
  change decide (∃ x ∈ (RS59NFA.subsetDFA (simpleConcatNFA hk A)).eval w,
      (simpleConcatNFA hk A).accept x = true) = true ↔
    decide (∃ q ∈ (concatSubsetDFA hk A).eval w ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
      (A ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).accept q = true) = true
  have hacc_simp : ∀ x : Σ i : Fin k, Q i,
      (simpleConcatNFA hk A).accept x = true ↔
        (x.1.val = k - 1 ∧ (A x.1).accept x.2 = true) := fun x => by
    simp [simpleConcatNFA]
  simp only [decide_eq_true_eq, hacc_simp]
  constructor
  · rintro ⟨⟨j, q⟩, hmem, hj, hacc⟩
    have hj' : j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext hj
    subst hj'
    refine ⟨q, ?_, hacc⟩
    rw [← hev, mem_sigmaFinsetToTuple]
    exact hmem
  · rintro ⟨q, hmem, hacc⟩
    rw [← hev, mem_sigmaFinsetToTuple] at hmem
    exact ⟨⟨⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, q⟩, hmem, rfl, hacc⟩

/-- Convenience tightness bridge for `simpleConcatNFA`: if every valid tuple is reachable in
`concatSubsetDFA hk A` AND every singleton `{x}` is co-reachable in `simpleConcatNFA hk A`, then
every Mathlib DFA `D` accepting `kConcat (fun i => rs59Lang (A i))` requires at least
`Fintype.card {S : ConcatTuple Q // IsValidTuple hk A S}` states. -/
theorem dfa_lower_bound_of_all_valid_reachable_and_coreachable
    {k : ℕ} (hk : 0 < k) {Q : Fin k → Type} {α Q' : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [Fintype Q']
    (A : (i : Fin k) → RS59DFA (Q i) α)
    (hns : ∀ (i : Fin k), i.val + 1 < k → (A i).accept (A i).start = false)
    (hreach : ∀ S : {S : ConcatTuple Q // IsValidTuple hk A S},
      ∃ w : List α, (concatSubsetDFA hk A).eval w = S.1)
    (hcoreach : ∀ x : Σ i : Fin k, Q i,
      IsCoreachableSingleton (simpleConcatNFA hk A) x)
    (D : DFA α Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (A i))) :
    Fintype.card {S : ConcatTuple Q // IsValidTuple hk A S} ≤ dfaSize D := by
  classical
  choose w hw using hreach
  have hD' : D.accepts = rs59Lang (RS59NFA.subsetDFA (simpleConcatNFA hk A)) :=
    hD.trans (simpleConcatNFA_accepts hk A hns).symm
  refine coreachable_singletons_dfa_lower_bound (simpleConcatNFA hk A) D hD' hcoreach w ?_
  intro S T hne hEq
  have hS := simpleConcatNFA_subsetDFA_eval hk A hns (w S)
  have hT := simpleConcatNFA_subsetDFA_eval hk A hns (w T)
  rw [hEq] at hS
  rw [hS, hw S, hw T] at hT
  exact hne (Subtype.ext hT)

/-! ## Section 4: Proposition 5 (`prop:ineq`) and Theorem 6 (`thm:upper`) -/

/-- Exact `U_i` and `V_i` recurrence values from Theorem 6 (`thm:upper`), evaluated at 1-based
step `r = k - i` (`r = 0` corresponds to `i = k`, `r = k - 2` corresponds to `i = 2`).
More directly, we define `tailUV n m` for index `m : ℕ` (`1 ≤ m < k`, 0-indexed `m` corresponding
to 1-based `i = m + 1`) by downward recursion from `k - 1` down to `1`. -/
def tailUV {k : ℕ} (n : Fin k → ℕ) : (m : ℕ) → m < k → ℕ × ℕ
  | m, hm =>
      if hlast : m + 1 = k then
        (2 ^ n ⟨m, hm⟩, 2 ^ (n ⟨m, hm⟩ - 1))
      else
        have hm1 : m + 1 < k := Nat.lt_of_le_of_ne hm hlast
        let (uNext, vNext) := tailUV n (m + 1) hm1
        (1 + (2 ^ (n ⟨m, hm⟩ - 1) - 1) * uNext + 2 ^ (n ⟨m, hm⟩ - 1) * vNext,
         2 ^ (n ⟨m, hm⟩ - 2) * (uNext + vNext))
termination_by m _ => k - m

/-- Exact valid-state upper bound `#τₖ(n)` from Theorem 6 (`thm:upper`):
`#τₖ = (n₀ - 1) * U₁ + V₁` for `k ≥ 2`. -/
def tauBound {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) : ℕ :=
  let (u₁, v₁) := tailUV n 1 (by omega)
  (n ⟨0, by omega⟩ - 1) * u₁ + v₁

/-- Base equation `(1)` of Theorem 6 (`m = k - 1`, 1-based `i = k`):
`Uₖ = 2^{nₖ}` and `Vₖ = 2^{nₖ - 1}`. -/
theorem tailUV_last {k : ℕ} (hk : 1 ≤ k) (n : Fin k → ℕ) :
    tailUV n (k - 1) (Nat.sub_lt hk Nat.zero_lt_one) =
      (2 ^ n ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩,
       2 ^ (n ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - 1)) := by
  rw [tailUV]
  have h : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simp [h]

/-- Recursive step equations `(2)`–`(3)` of Theorem 6 (`m + 1 < k`):
`Uₘ = 1 + (2^{nₘ - 1} - 1) * Uₘ₊₁ + 2^{nₘ - 1} * Vₘ₊₁`,
`Vₘ = 2^{nₘ - 2} * (Uₘ₊₁ + Vₘ₊₁)`. -/
theorem tailUV_step {k : ℕ} (n : Fin k → ℕ) {m : ℕ} (hm : m + 1 < k) :
    tailUV n m (Nat.lt_of_succ_lt hm) =
      (1 + (2 ^ (n ⟨m, Nat.lt_of_succ_lt hm⟩ - 1) - 1) * (tailUV n (m + 1) hm).1 +
        2 ^ (n ⟨m, Nat.lt_of_succ_lt hm⟩ - 1) * (tailUV n (m + 1) hm).2,
       2 ^ (n ⟨m, Nat.lt_of_succ_lt hm⟩ - 2) *
        ((tailUV n (m + 1) hm).1 + (tailUV n (m + 1) hm).2)) := by
  conv_lhs => rw [tailUV]
  have hne : m + 1 ≠ k := Nat.ne_of_lt hm
  simp [hne]

/-- Helper: validity of a suffix tuple `(Sₘ, ..., S_{k-1})` given whether `f_{m-1} ∈ S'_{m-1}`. -/
def IsValidSuffix {k : ℕ} {Q : Fin k → Type} {α : Type}
    (A : (i : Fin k) → RS59DFA (Q i) α) (m : ℕ) (hm : m < k)
    (prevEmpty prevAcc : Bool) (S : (j : Fin k) → Finset (Q j)) : Prop :=
  (prevEmpty = true → S ⟨m, hm⟩ = ∅) ∧
  (prevAcc = true → (A ⟨m, hm⟩).start ∈ S ⟨m, hm⟩) ∧
  (∀ {i : ℕ} (hi : i + 1 < k), m ≤ i →
    (S ⟨i, Nat.lt_of_succ_lt hi⟩ = ∅ → S ⟨i + 1, hi⟩ = ∅) ∧
    ((∃ q ∈ S ⟨i, Nat.lt_of_succ_lt hi⟩, (A ⟨i, Nat.lt_of_succ_lt hi⟩).accept q = true) →
      (A ⟨i + 1, hi⟩).start ∈ S ⟨i + 1, hi⟩))

/-- Helper: count subsets of `Finset Q` containing `s` or avoiding `f`. -/
private theorem card_filter_mem_finset {Q : Type} [Fintype Q] [DecidableEq Q] (x : Q) :
    (Finset.univ.filter (fun S : Finset Q => x ∈ S)).card = 2 ^ (Fintype.card Q - 1) := by
  have hpart := Finset.card_filter_add_card_filter_not (fun S : Finset Q => x ∈ S)
    (s := Finset.univ)
  have hnot : (Finset.univ.filter (fun S : Finset Q => x ∉ S)).card =
      2 ^ (Fintype.card Q - 1) := by
    have heq : Finset.univ.filter (fun S : Finset Q => x ∉ S) =
        (Finset.univ.erase x).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff, Finset.mem_erase]
      constructor
      · intro hx y hy
        exact ⟨fun hEq => hx (hEq ▸ hy), trivial⟩
      · intro h hx
        exact (h hx).1 rfl
    rw [heq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
  have htot : (Finset.univ : Finset (Finset Q)).card = 2 ^ Fintype.card Q := by
    simp [Fintype.card_finset]
  have hpow : 2 ^ Fintype.card Q = 2 ^ (Fintype.card Q - 1) + 2 ^ (Fintype.card Q - 1) := by
    have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
    calc 2 ^ Fintype.card Q = 2 ^ ((Fintype.card Q - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
      _ = 2 ^ (Fintype.card Q - 1) * 2 := Nat.pow_succ _ _
      _ = 2 ^ (Fintype.card Q - 1) + 2 ^ (Fintype.card Q - 1) := by ring
  rw [hnot, htot] at hpart
  omega

/-- Helper: count subsets of `Finset Q` containing `s` and avoiding `f` (`s ≠ f`),
and subsets containing both `s` and `f`. -/
private theorem card_filter_mem_two {Q : Type} [Fintype Q] [DecidableEq Q]
    {s f : Q} (hsf : s ≠ f) :
    (Finset.univ.filter (fun S : Finset Q => s ∈ S ∧ f ∉ S)).card = 2 ^ (Fintype.card Q - 2) ∧
    (Finset.univ.filter (fun S : Finset Q => s ∈ S ∧ f ∈ S)).card = 2 ^ (Fintype.card Q - 2) := by
  have hge2 : 2 ≤ Fintype.card Q := by
    have hcard : ({s, f} : Finset Q).card = 2 := Finset.card_pair hsf
    rw [← hcard]
    exact Finset.card_le_univ _
  have h1 : (Finset.univ.filter (fun S : Finset Q => s ∈ S ∧ f ∉ S)).card =
      2 ^ (Fintype.card Q - 2) := by
    let base : Finset Q := (Finset.univ.erase s).erase f
    have hbase_card : base.card = Fintype.card Q - 2 := by
      have hfmem : f ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hsf.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hfmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
    have hbij : Finset.univ.filter (fun S : Finset Q => s ∈ S ∧ f ∉ S) =
        base.powerset.image (insert s) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset, base]
      constructor
      · rintro ⟨hsS, hfS⟩
        refine ⟨S.erase s, ?_, Finset.insert_erase hsS⟩
        intro y hy
        rw [Finset.mem_erase] at hy
        exact Finset.mem_erase.mpr ⟨fun hEq => hfS (hEq ▸ hy.2),
          Finset.mem_erase.mpr ⟨hy.1, Finset.mem_univ _⟩⟩
      · rintro ⟨T, hT, rfl⟩
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        rw [Finset.mem_insert]
        rintro (hEq | hfT)
        · exact hsf hEq.symm
        · have := hT hfT
          rw [Finset.mem_erase] at this
          exact this.1 rfl
    rw [hbij, Finset.card_image_of_injOn, Finset.card_powerset, hbase_card]
    intro T₁ hT₁ T₂ hT₂ hEq
    have h1n : s ∉ T₁ := by
      intro hs1
      have := (Finset.mem_powerset.mp hT₁) hs1
      simp only [base, Finset.mem_erase] at this
      exact this.2.1 rfl
    have h2n : s ∉ T₂ := by
      intro hs2
      have := (Finset.mem_powerset.mp hT₂) hs2
      simp only [base, Finset.mem_erase] at this
      exact this.2.1 rfl
    have := congrArg (fun S => Finset.erase S s) hEq
    simpa [Finset.erase_insert h1n, Finset.erase_insert h2n] using this
  have h2 : (Finset.univ.filter (fun S : Finset Q => s ∈ S ∧ f ∈ S)).card =
      2 ^ (Fintype.card Q - 2) := by
    have hsplit : (Finset.univ.filter (fun S : Finset Q => s ∈ S)).card =
        (Finset.univ.filter (fun S : Finset Q => s ∈ S ∧ f ∉ S)).card +
        (Finset.univ.filter (fun S : Finset Q => s ∈ S ∧ f ∈ S)).card := by
      rw [← Finset.card_filter_add_card_filter_not (fun S : Finset Q => f ∉ S)
        (s := Finset.univ.filter (fun S : Finset Q => s ∈ S))]
      simp only [Finset.filter_filter, not_not]
    rw [card_filter_mem_finset s, h1] at hsplit
    have hpow : 2 ^ (Fintype.card Q - 1) =
        2 ^ (Fintype.card Q - 2) + 2 ^ (Fintype.card Q - 2) := by
      calc 2 ^ (Fintype.card Q - 1) = 2 ^ ((Fintype.card Q - 2) + 1) := by
            congr 1; omega
        _ = 2 ^ (Fintype.card Q - 2) * 2 := Nat.pow_succ _ _
        _ = 2 ^ (Fintype.card Q - 2) + 2 ^ (Fintype.card Q - 2) := by ring
    omega
  exact ⟨h1, h2⟩

/-- Exact equivalence splitting `ConcatTuple Q` over `Fin (m + 1)` into head `Finset (Q 0)`
and tail `ConcatTuple (fun i : Fin m => Q i.succ)`. -/
private def concatHeadTailEquiv {m : ℕ} (Q : Fin (m + 1) → Type) :
    ConcatTuple Q ≃ Finset (Q 0) × ((i : Fin m) → Finset (Q i.succ)) where
  toFun S := (S 0, fun i => S i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv S := by
    ext j q
    cases j using Fin.cases <;> rfl
  right_inv p := by
    ext <;> rfl

/-- Helper: count of `Finset Q` subsets NOT containing `x`. -/
private theorem card_filter_not_mem_finset {Q : Type} [Fintype Q] [DecidableEq Q] (x : Q) :
    (Finset.univ.filter (fun S : Finset Q => x ∉ S)).card = 2 ^ (Fintype.card Q - 1) := by
  have hpart := Finset.card_filter_add_card_filter_not (fun S : Finset Q => x ∈ S)
    (s := Finset.univ)
  rw [card_filter_mem_finset x] at hpart
  have htot : (Finset.univ : Finset (Finset Q)).card = 2 ^ Fintype.card Q := by
    simp [Fintype.card_finset]
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  have hpow : 2 ^ Fintype.card Q = 2 ^ (Fintype.card Q - 1) + 2 ^ (Fintype.card Q - 1) := by
    calc 2 ^ Fintype.card Q = 2 ^ ((Fintype.card Q - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
      _ = 2 ^ (Fintype.card Q - 1) * 2 := Nat.pow_succ _ _
      _ = 2 ^ (Fintype.card Q - 1) + 2 ^ (Fintype.card Q - 1) := by ring
  omega

/-- Helper: product of `2 ^ (n i - 1)` times `2 ^ m` equals `2 ^ (∑ i, n i)` when `∀ i, 0 < n i`. -/
private theorem two_pow_mul_prod_two_pow_sub_one {m : ℕ} (n : Fin m → ℕ)
    (hn : ∀ i : Fin m, 0 < n i) :
    2 ^ m * (∏ i : Fin m, 2 ^ (n i - 1)) = 2 ^ (∑ i : Fin m, n i) := by
  have h2m : (2 : ℕ) ^ m = ∏ _i : Fin m, 2 := by simp
  rw [h2m, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin m, 2 * 2 ^ (n i - 1)) = ∏ i : Fin m, 2 ^ n i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    calc 2 * 2 ^ (n i - 1) = 2 ^ ((n i - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = 2 ^ n i := by rw [Nat.sub_add_cancel (hn i)]
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-- **Proposition 5 (`prop:ineq`, General Valid-State Envelope):**
For `k ≥ 3`, finite nonempty state sets `Qᵢ`, and nonempty `F₁` (`∃ f₁, (A 1).accept f₁ = true`),
the valid-tuple count `#τₖ` satisfies:
`n₀ * 2^{∑_{i ≥ 1} nᵢ} ≤ 2^{k - 1} * #τₖ` and `4 * #τₖ ≤ 3 * n₀ * 2^{∑_{i ≥ 1} nᵢ}`. -/
theorem prop5_valid_card_bounds {k : ℕ} (hk : 3 ≤ k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α)
    (hne : ∀ i : Fin k, Nonempty (Q i))
    (hf1 : ∃ f₁ : Q ⟨1, by omega⟩, (A ⟨1, by omega⟩).accept f₁ = true) :
    let validCard := Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega) A S}
    let tailExp := ∑ i : Fin (k - 1), Fintype.card (Q ⟨i.val + 1, by omega⟩)
    Fintype.card (Q ⟨0, by omega⟩) * 2 ^ tailExp ≤ 2 ^ (k - 1) * validCard ∧
    4 * validCard ≤ 3 * Fintype.card (Q ⟨0, by omega⟩) * 2 ^ tailExp := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm2 : 2 ≤ m := by omega
  obtain ⟨f₁, hf₁⟩ := hf1
  dsimp only
  change
    Fintype.card (Q 0) * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ)) ≤
      2 ^ m * Fintype.card {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S} ∧
    4 * Fintype.card {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S} ≤
      3 * Fintype.card (Q 0) * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ))
  have hnpos : ∀ i : Fin m, 0 < Fintype.card (Q i.succ) := fun i => Fintype.card_pos
  have hlower : Fintype.card (Q 0) * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ)) ≤
      2 ^ m * Fintype.card {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S} := by
    let StartPred : (i : Fin m) → Type := fun i =>
      {T : Finset (Q i.succ) // (A i.succ).start ∈ T}
    let φ : Q 0 × ((i : Fin m) → StartPred i) →
        {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S} := fun p =>
      ⟨(concatHeadTailEquiv Q).symm ({p.1}, fun i => (p.2 i).1), by
        refine ⟨?_, ?_, ?_⟩
        · change ({p.1} : Finset (Q 0)).card = 1
          exact Finset.card_singleton p.1
        · intro i hi hzero
          rcases i with _ | i
          · exfalso
            change ({p.1} : Finset (Q 0)) = ∅ at hzero
            exact Finset.singleton_ne_empty p.1 hzero
          · exfalso
            have hmem : (A ⟨i + 1, Nat.lt_of_succ_lt hi⟩).start ∈
                (p.2 ⟨i, by omega⟩).1 :=
              (p.2 ⟨i, by omega⟩).2
            change (p.2 ⟨i, by omega⟩).1 = ∅ at hzero
            rw [hzero] at hmem
            exact Finset.notMem_empty _ hmem
        · intro i hi _
          have hmem := (p.2 ⟨i, by omega⟩).2
          simpa [concatHeadTailEquiv] using hmem⟩
    have hinj : Function.Injective φ := by
      intro p₁ p₂ hEq
      have hval := congrArg Subtype.val hEq
      have h0 : ({p₁.1} : Finset (Q 0)) = {p₂.1} := by
        simpa [φ, concatHeadTailEquiv] using congrFun hval 0
      have hq0 : p₁.1 = p₂.1 := Finset.singleton_injective h0
      have htail : p₁.2 = p₂.2 := by
        funext i
        apply Subtype.ext
        simpa [φ, concatHeadTailEquiv] using congrFun hval i.succ
      exact Prod.ext hq0 htail
    have hcard_prod :
        Fintype.card (Q 0 × ((i : Fin m) → StartPred i)) =
          Fintype.card (Q 0) * ∏ i : Fin m, 2 ^ (Fintype.card (Q i.succ) - 1) := by
      rw [Fintype.card_prod, Fintype.card_pi]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.card_subtype]
      exact card_filter_mem_finset (A i.succ).start
    have hle := Fintype.card_le_of_injective φ hinj
    rw [hcard_prod] at hle
    have hmul := Nat.mul_le_mul_left (2 ^ m) hle
    calc
      Fintype.card (Q 0) * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ))
          = Fintype.card (Q 0) * (2 ^ m * ∏ i : Fin m, 2 ^ (Fintype.card (Q i.succ) - 1)) := by
            rw [two_pow_mul_prod_two_pow_sub_one (fun i => Fintype.card (Q i.succ)) hnpos]
      _ = 2 ^ m * (Fintype.card (Q 0) * ∏ i : Fin m, 2 ^ (Fintype.card (Q i.succ) - 1)) := by
            ring
      _ ≤ 2 ^ m * Fintype.card {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S} := hmul
  have hupper :
      4 * Fintype.card {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S} ≤
        3 * Fintype.card (Q 0) * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ)) := by
    let idx0 : Fin m := ⟨0, by omega⟩
    let idx1 : Fin m := ⟨1, by omega⟩
    have hidx_ne : idx0 ≠ idx1 := fun h => by
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      exact Nat.zero_ne_one hv
    let GoodTail := {T : (i : Fin m) → Finset (Q i.succ) //
      ¬ (f₁ ∈ T idx0 ∧ (A idx1.succ).start ∉ T idx1)}
    let ψ : {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S} → Q 0 × GoodTail := fun S =>
      let q0 : Q 0 := Classical.choose (Finset.card_eq_one.mp S.2.head_card)
      ⟨q0, ⟨fun i => S.1 i.succ, by
        rintro ⟨hfmem, hsnot⟩
        exact hsnot (S.2.accept_next (by omega : 1 + 1 < m + 1) ⟨f₁, hfmem, hf₁⟩)⟩⟩
    have hinj : Function.Injective ψ := by
      intro S₁ S₂ hEq
      have h0eq : (Classical.choose (Finset.card_eq_one.mp S₁.2.head_card)) =
          (Classical.choose (Finset.card_eq_one.mp S₂.2.head_card)) :=
        congrArg Prod.fst hEq
      have hS1_0 : S₁.1 0 = {Classical.choose (Finset.card_eq_one.mp S₁.2.head_card)} :=
        Classical.choose_spec (Finset.card_eq_one.mp S₁.2.head_card)
      have hS2_0 : S₂.1 0 = {Classical.choose (Finset.card_eq_one.mp S₂.2.head_card)} :=
        Classical.choose_spec (Finset.card_eq_one.mp S₂.2.head_card)
      have htaileq := congrArg (fun p => p.2.1) hEq
      apply Subtype.ext
      ext j q
      cases j using Fin.cases with
      | zero => rw [hS1_0, hS2_0, h0eq]
      | succ i =>
        have hi := congrFun htaileq i
        dsimp only [ψ] at hi
        rw [hi]
    have hle_psi := Fintype.card_le_of_injective ψ hinj
    let AllTail := (i : Fin m) → Finset (Q i.succ)
    let BadTail := {T : AllTail // f₁ ∈ T idx0 ∧ (A idx1.succ).start ∉ T idx1}
    have hgood_bad : Fintype.card GoodTail + Fintype.card BadTail = Fintype.card AllTail := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset AllTail))
        (fun T : AllTail => ¬ (f₁ ∈ T idx0 ∧ (A idx1.succ).start ∉ T idx1))
      simpa [GoodTail, BadTail, Fintype.card_subtype, not_not] using hpart
    have hall_card : Fintype.card AllTail = 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ)) := by
      rw [Fintype.card_pi]
      simp [Fintype.card_finset, Finset.prod_pow_eq_pow_sum]
    let RestIdx := {i : Fin m // i ≠ idx0 ∧ i ≠ idx1}
    let Bad0 := {S : Finset (Q idx0.succ) // f₁ ∈ S}
    let Bad1 := {S : Finset (Q idx1.succ) // (A idx1.succ).start ∉ S}
    let Rest := (i : RestIdx) → Finset (Q i.1.succ)
    let eBad : BadTail ≃ Bad0 × Bad1 × Rest :=
      { toFun := fun T => (⟨T.1 idx0, T.2.1⟩, ⟨T.1 idx1, T.2.2⟩, fun i => T.1 i.1)
        invFun := fun p =>
          ⟨fun i =>
            if h0 : i = idx0 then h0 ▸ p.1.1
            else if h1 : i = idx1 then h1 ▸ p.2.1.1
            else p.2.2 ⟨i, h0, h1⟩,
           by refine ⟨?_, ?_⟩
              · dsimp only
                rw [dite_eq_left_of_eq_true (eq_true rfl)]
                exact p.1.2
              · dsimp only
                rw [dite_eq_right_of_eq_false (eq_false hidx_ne.symm),
                  dite_eq_left_of_eq_true (eq_true rfl)]
                exact p.2.1.2⟩
        left_inv := fun T => by
          apply Subtype.ext
          funext i
          dsimp only
          by_cases h0 : i = idx0
          · rw [dite_eq_left_of_eq_true (eq_true h0)]
            cases h0
            rfl
          · rw [dite_eq_right_of_eq_false (eq_false h0)]
            by_cases h1 : i = idx1
            · rw [dite_eq_left_of_eq_true (eq_true h1)]
              cases h1
              rfl
            · rw [dite_eq_right_of_eq_false (eq_false h1)]
        right_inv := fun p => by
          rcases p with ⟨p0, p1, prest⟩
          refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
          · dsimp only
            rw [dite_eq_left_of_eq_true (eq_true rfl)]
          · dsimp only
            rw [dite_eq_right_of_eq_false (eq_false hidx_ne.symm),
              dite_eq_left_of_eq_true (eq_true rfl)]
          · funext i
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false i.2.1),
              dite_eq_right_of_eq_false (eq_false i.2.2)] }
    have hbad_card : Fintype.card BadTail =
        2 ^ (Fintype.card (Q idx0.succ) - 1) * 2 ^ (Fintype.card (Q idx1.succ) - 1) *
          ∏ i : RestIdx, 2 ^ Fintype.card (Q i.1.succ) := by
      rw [Fintype.card_congr eBad, Fintype.card_prod, Fintype.card_prod]
      have h0c : Fintype.card Bad0 = 2 ^ (Fintype.card (Q idx0.succ) - 1) := by
        rw [Fintype.card_subtype]; exact card_filter_mem_finset f₁
      have h1c : Fintype.card Bad1 = 2 ^ (Fintype.card (Q idx1.succ) - 1) := by
        rw [Fintype.card_subtype]; exact card_filter_not_mem_finset (A idx1.succ).start
      have hrc : Fintype.card Rest = ∏ i : RestIdx, 2 ^ Fintype.card (Q i.1.succ) := by
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Fintype.card_finset]
      rw [h0c, h1c, hrc, mul_assoc]
    have hrest_pow :
        ∏ i : RestIdx, 2 ^ Fintype.card (Q i.1.succ) =
          2 ^ (∑ i : RestIdx, Fintype.card (Q i.1.succ)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
    have hsum_split :
        (∑ i : Fin m, Fintype.card (Q i.succ)) =
          Fintype.card (Q idx0.succ) + Fintype.card (Q idx1.succ) +
            ∑ i : RestIdx, Fintype.card (Q i.1.succ) := by
      have hsub : (Finset.univ.filter (fun i : Fin m => i ≠ idx0 ∧ i ≠ idx1)).sum
          (fun i => Fintype.card (Q i.succ)) = ∑ i : RestIdx, Fintype.card (Q i.1.succ) :=
        Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
          (fun i _ => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [← hsub]
      have hall_split : (∑ i : Fin m, Fintype.card (Q i.succ)) =
          Fintype.card (Q idx0.succ) + Fintype.card (Q idx1.succ) +
            (Finset.univ.filter (fun i : Fin m => i ≠ idx0 ∧ i ≠ idx1)).sum
              (fun i => Fintype.card (Q i.succ)) := by
        have hp1 := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin m => i = idx0 ∨ i = idx1) (fun i => Fintype.card (Q i.succ))
        have h12 : (Finset.univ.filter (fun i : Fin m => i = idx0 ∨ i = idx1)) = {idx0, idx1} := by
          ext i; simp
        have hs12 : (∑ i ∈ ({idx0, idx1} : Finset (Fin m)), Fintype.card (Q i.succ)) =
            Fintype.card (Q idx0.succ) + Fintype.card (Q idx1.succ) :=
          Finset.sum_pair hidx_ne
        have hrest_eq : (Finset.univ.filter (fun i : Fin m => ¬ (i = idx0 ∨ i = idx1))) =
            Finset.univ.filter (fun i : Fin m => i ≠ idx0 ∧ i ≠ idx1) := by
          ext i; simp [not_or]
        rw [h12, hs12, hrest_eq] at hp1
        exact hp1.symm
      exact hall_split
    let a := Fintype.card (Q idx0.succ) - 1
    let b := Fintype.card (Q idx1.succ) - 1
    let r := ∑ i : RestIdx, Fintype.card (Q i.1.succ)
    have ha : a + 1 = Fintype.card (Q idx0.succ) := Nat.sub_add_cancel (hnpos idx0)
    have hb : b + 1 = Fintype.card (Q idx1.succ) := Nat.sub_add_cancel (hnpos idx1)
    have h4bad : 4 * Fintype.card BadTail = 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ)) := by
      rw [hbad_card, hrest_pow, hsum_split, ← ha, ← hb]
      calc 4 * (2 ^ a * 2 ^ b * 2 ^ r)
          = (2 ^ 2 * 2 ^ a * 2 ^ b) * 2 ^ r := by ring
        _ = 2 ^ ((a + 1) + (b + 1)) * 2 ^ r := by
            rw [Nat.pow_add, Nat.pow_add]; ring
        _ = 2 ^ ((a + 1) + (b + 1) + r) := by rw [← Nat.pow_add]
    have h4good : 4 * Fintype.card GoodTail = 3 * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ)) := by
      omega
    rw [Fintype.card_prod] at hle_psi
    have hmul := Nat.mul_le_mul_left 4 hle_psi
    calc 4 * Fintype.card {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos m) A S}
        ≤ 4 * (Fintype.card (Q 0) * Fintype.card GoodTail) := hmul
      _ = Fintype.card (Q 0) * (4 * Fintype.card GoodTail) := by ring
      _ = Fintype.card (Q 0) * (3 * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ))) := by rw [h4good]
      _ = 3 * Fintype.card (Q 0) * 2 ^ (∑ i : Fin m, Fintype.card (Q i.succ)) := by ring
  exact ⟨hlower, hupper⟩

/-- Tail validity predicate on suffix tuples `(T₀, ..., T_{r-1})` parameterized by `prevAcc : Bool`
(whether the predecessor component contained a final state). -/
def IsValidSubtuple {r : ℕ} {Q : Fin r → Type} {α : Type}
    (A : (i : Fin r) → RS59DFA (Q i) α) (prevAcc : Bool) (S : ConcatTuple Q) : Prop :=
  (∀ hr : 0 < r, prevAcc = true → (A ⟨0, hr⟩).start ∈ S ⟨0, hr⟩) ∧
  (∀ {i : ℕ} (hi : i + 1 < r),
    (S ⟨i, Nat.lt_of_succ_lt hi⟩ = ∅ → S ⟨i + 1, hi⟩ = ∅) ∧
    ((∃ q ∈ S ⟨i, Nat.lt_of_succ_lt hi⟩, (A ⟨i, Nat.lt_of_succ_lt hi⟩).accept q = true) →
      (A ⟨i + 1, hi⟩).start ∈ S ⟨i + 1, hi⟩))

/-- Recursive formula `(U, V)` corresponding to `IsValidSubtuple` on length `r > 0`. -/
def subtupleUV : {r : ℕ} → 0 < r → (Fin r → ℕ) → ℕ × ℕ
  | 0, hr, _ => False.elim (Nat.lt_irrefl 0 hr)
  | 1, _, n => (2 ^ n 0, 2 ^ (n 0 - 1))
  | r + 2, _, n =>
      let uv := subtupleUV (Nat.succ_pos r) (fun i => n i.succ)
      (1 + (2 ^ (n 0 - 1) - 1) * uv.1 + 2 ^ (n 0 - 1) * uv.2,
       2 ^ (n 0 - 2) * (uv.1 + uv.2))

/-- Base value of `subtupleUV` at length `1`. -/
theorem subtupleUV_one (n : Fin 1 → ℕ) :
    subtupleUV (Nat.zero_lt_one) n = (2 ^ n 0, 2 ^ (n 0 - 1)) := rfl

/-- Step equation of `subtupleUV` at length `r + 2`. -/
theorem subtupleUV_succ_succ {r : ℕ} (n : Fin (r + 2) → ℕ) :
    subtupleUV (Nat.succ_pos (r + 1)) n =
      let uv := subtupleUV (Nat.succ_pos r) (fun i => n i.succ)
      (1 + (2 ^ (n 0 - 1) - 1) * uv.1 + 2 ^ (n 0 - 1) * uv.2,
       2 ^ (n 0 - 2) * (uv.1 + uv.2)) := rfl

/-- Monotonicity `V ≤ U` in `subtupleUV` whenever `n i ≥ 2` for every index `i` (or `≥ 1` at the
last index). -/
theorem subtupleUV_snd_le_fst :
    ∀ (r : ℕ) (hr : 0 < r) (n : Fin r → ℕ),
      (∀ i : Fin r, 2 ≤ n i) →
      (subtupleUV hr n).2 ≤ (subtupleUV hr n).1
  | 0, hr, _, _ => False.elim (Nat.lt_irrefl 0 hr)
  | 1, _, n, hn => by
    simp only [subtupleUV]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ 1)
  | r + 2, _, n, hn => by
    rw [subtupleUV_succ_succ]
    dsimp only
    have ih := subtupleUV_snd_le_fst (r + 1) (Nat.succ_pos r) (fun i => n i.succ) (fun i => hn i.succ)
    have hn0 : 2 ≤ n 0 := hn 0
    have hpow : 2 ^ (n 0 - 1) = 2 * 2 ^ (n 0 - 2) := by
      calc 2 ^ (n 0 - 1) = 2 ^ ((n 0 - 2) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (n 0 - 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsub1 : 2 ^ (n 0 - 2) ≤ 2 ^ (n 0 - 1) - 1 := by
      have hpos : 1 ≤ 2 ^ (n 0 - 2) := Nat.one_le_pow _ 2 (by omega)
      omega
    have hsub2 : 2 ^ (n 0 - 2) ≤ 2 ^ (n 0 - 1) := by omega
    nlinarith

/-- Strict inequality `V < U` in `subtupleUV` whenever `n i ≥ 2` for every index `i`. -/
theorem subtupleUV_snd_lt_fst :
    ∀ (r : ℕ) (hr : 0 < r) (n : Fin r → ℕ),
      (∀ i : Fin r, 2 ≤ n i) →
      (subtupleUV hr n).2 < (subtupleUV hr n).1
  | 0, hr, _, _ => False.elim (Nat.lt_irrefl 0 hr)
  | 1, _, n, hn => by
    simp only [subtupleUV]
    have hn0 : 2 ≤ n 0 := hn 0
    have hpow : 2 ^ n 0 = 2 * 2 ^ (n 0 - 1) := by
      calc 2 ^ n 0 = 2 ^ ((n 0 - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (n 0 - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (n 0 - 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  | r + 2, _, n, hn => by
    rw [subtupleUV_succ_succ]
    dsimp only
    have ih := subtupleUV_snd_le_fst (r + 1) (Nat.succ_pos r) (fun i => n i.succ) (fun i => hn i.succ)
    have hn0 : 2 ≤ n 0 := hn 0
    have hpow : 2 ^ (n 0 - 1) = 2 * 2 ^ (n 0 - 2) := by
      calc 2 ^ (n 0 - 1) = 2 ^ ((n 0 - 2) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (n 0 - 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ (n 0 - 2) := Nat.one_le_pow _ 2 (by omega)
    have hsub1 : 2 ^ (n 0 - 2) ≤ 2 ^ (n 0 - 1) - 1 := by omega
    have hsub2 : 2 ^ (n 0 - 2) ≤ 2 ^ (n 0 - 1) := by omega
    nlinarith

/-- Bridge equating `tailUV` (defined by downward recursion on `m < k`) with `subtupleUV` on length
`d = k - m`. -/
private theorem tailUV_eq_subtupleUV {k : ℕ} (n : Fin k → ℕ) :
    ∀ (d : ℕ) (hd : 0 < d) (m : ℕ) (hmk : m + d = k),
      tailUV n m (by omega) = subtupleUV hd (fun i : Fin d => n ⟨m + i.val, by omega⟩)
  | 0, hd, _, _ => False.elim (Nat.lt_irrefl 0 hd)
  | 1, _, m, hmk => by
    rw [tailUV]
    have hlast : m + 1 = k := hmk
    simp [hlast, subtupleUV]
  | d + 2, _, m, hmk => by
    have hm1 : m + 1 < k := by omega
    rw [tailUV_step n hm1]
    have ih := tailUV_eq_subtupleUV n (d + 1) (Nat.succ_pos d) (m + 1) (by omega)
    have hfn : (fun i : Fin (d + 1) => n ⟨m + 1 + i.val, by omega⟩) =
        (fun i : Fin (d + 1) => n ⟨m + i.succ.val, by omega⟩) := by
      funext i
      congr 1
      apply Fin.ext
      simp [Fin.val_succ]
      omega
    rw [hfn] at ih
    rw [ih, subtupleUV_succ_succ]
    rfl

/-- Exact `subtupleUV` counts under Theorem 6 conditions: `Fᵢ = {fᵢ}` and `sᵢ ≠ fᵢ` for all
non-terminal indices (and `nᵢ ≥ 2`). -/
private theorem card_isValidSubtuple_eq :
    ∀ (r : ℕ) (hr : 0 < r) {Q : Fin r → Type} {α : Type}
      [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
      (A : (i : Fin r) → RS59DFA (Q i) α)
      (_hn2 : ∀ i : Fin r, 2 ≤ Fintype.card (Q i))
      (f : (i : Fin r) → Q i)
      (_ : ∀ i q, (A i).accept q = decide (q = f i))
      (_ : ∀ i, (A i).start ≠ f i),
      letI := Classical.decPred (IsValidSubtuple A false)
      letI := Classical.decPred (IsValidSubtuple A true)
      (Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S},
       Fintype.card {S : ConcatTuple Q // IsValidSubtuple A true S}) =
        subtupleUV hr (fun i => Fintype.card (Q i))
  | 0, hr, _, _, _, _, _, _, _, _, _ => False.elim (Nat.lt_irrefl 0 hr)
  | 1, _, Q, α, _, _, A, _hn2, _f, _hacc, _hsf => by
    classical
    rw [subtupleUV_one]
    have hfalse : Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S} =
        2 ^ Fintype.card (Q 0) := by
      let e : {S : ConcatTuple Q // IsValidSubtuple A false S} ≃ Finset (Q 0) :=
        { toFun := fun S => S.1 0
          invFun := fun S0 => ⟨fun i => Fin.cases S0 (fun j => Fin.elim0 j) i, by
            refine ⟨?_, ?_⟩
            · intro _ h; cases h
            · intro i hi; omega⟩
          left_inv := fun S => by
            apply Subtype.ext
            ext i q
            rcases i with ⟨i, hi⟩
            obtain rfl : i = 0 := by omega
            rfl
          right_inv := fun S0 => rfl }
      rw [Fintype.card_congr e, Fintype.card_finset]
    have htrue : Fintype.card {S : ConcatTuple Q // IsValidSubtuple A true S} =
        2 ^ (Fintype.card (Q 0) - 1) := by
      let e : {S : ConcatTuple Q // IsValidSubtuple A true S} ≃
          {S0 : Finset (Q 0) // (A 0).start ∈ S0} :=
        { toFun := fun S => ⟨S.1 0, S.2.1 Nat.zero_lt_one rfl⟩
          invFun := fun S0 => ⟨fun i => Fin.cases S0.1 (fun j => Fin.elim0 j) i, by
            refine ⟨?_, ?_⟩
            · intro _ _; exact S0.2
            · intro i hi; omega⟩
          left_inv := fun S => by
            apply Subtype.ext
            ext i q
            rcases i with ⟨i, hi⟩
            obtain rfl : i = 0 := by omega
            rfl
          right_inv := fun S0 => by apply Subtype.ext; rfl }
      rw [Fintype.card_congr e, Fintype.card_subtype]
      exact card_filter_mem_finset (A 0).start
    exact Prod.ext hfalse htrue
  | r + 2, _, Q, α, _, _, A, hn2, f, hacc, hsf => by
    let Q' : Fin (r + 1) → Type := fun i => Q i.succ
    let A' : (i : Fin (r + 1)) → RS59DFA (Q' i) α := fun i => A i.succ
    let _decF : DecidablePred (IsValidSubtuple A false) := Classical.decPred _
    let _decT : DecidablePred (IsValidSubtuple A true) := Classical.decPred _
    let _decF' : DecidablePred (IsValidSubtuple A' false) := Classical.decPred _
    let _decT' : DecidablePred (IsValidSubtuple A' true) := Classical.decPred _
    have ih := card_isValidSubtuple_eq (r + 1) (Nat.succ_pos r) A'
      (fun i => hn2 i.succ) (fun i => f i.succ) (fun i q => hacc i.succ q) (fun i => hsf i.succ)
    have hU' : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} =
        (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).1 :=
      congrArg Prod.fst ih
    have hV' : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' true T} =
        (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2 :=
      congrArg Prod.snd ih
    have hchar : ∀ (prevAcc : Bool) (S : ConcatTuple Q),
        IsValidSubtuple A prevAcc S ↔
          (prevAcc = true → (A 0).start ∈ S 0) ∧
          (S 0 = ∅ → (fun i : Fin (r + 1) => S i.succ) = (fun _ => ∅)) ∧
          (S 0 ≠ ∅ → IsValidSubtuple A' (decide (f 0 ∈ S 0)) (fun i : Fin (r + 1) => S i.succ)) := by
      intro prevAcc S
      constructor
      · intro hS
        refine ⟨fun hp => hS.1 (Nat.succ_pos _) hp, ?_, ?_⟩
        · intro h0
          funext i
          induction i using Fin.induction with
          | zero => exact (hS.2 (by omega : 0 + 1 < r + 2)).1 h0
          | succ j ihj =>
            exact (hS.2 (by omega : j.val + 1 + 1 < r + 2)).1 ihj
        · intro _
          refine ⟨?_, ?_⟩
          · intro _ hmem
            have hf : ∃ q ∈ S 0, (A 0).accept q = true := by
              have hmem' : f 0 ∈ S 0 := by simpa using hmem
              exact ⟨f 0, hmem', by rw [hacc]; simp⟩
            exact (hS.2 (by omega : 0 + 1 < r + 2)).2 hf
          · intro i hi
            exact hS.2 (by omega : (i + 1) + 1 < r + 2)
      · rintro ⟨hp, hempty, htail⟩
        refine ⟨fun _ h => hp h, ?_⟩
        intro i hi
        by_cases hS0 : S 0 = ∅
        · have hzero := hempty hS0
          have hsub : ∀ j : Fin (r + 1), S j.succ = ∅ := congrFun hzero
          rcases i with _ | i
          · refine ⟨fun _ => hsub 0, ?_⟩
            rintro ⟨q, hq, _⟩
            have hS0' : S ⟨0, Nat.succ_pos (r + 1)⟩ = ∅ := hS0
            rw [hS0'] at hq
            exact False.elim (Finset.notMem_empty q hq)
          · refine ⟨fun _ => hsub ⟨i + 1, by omega⟩, ?_⟩
            rintro ⟨q, hq, _⟩
            have := hsub ⟨i, by omega⟩
            change S ⟨i + 1, by omega⟩ = ∅ at this
            rw [this] at hq
            exact False.elim (Finset.notMem_empty q hq)
        · have ht := htail hS0
          rcases i with _ | i
          · refine ⟨fun h => absurd h hS0, ?_⟩
            rintro ⟨q, hq, hqacc⟩
            rw [hacc, decide_eq_true_iff] at hqacc
            subst hqacc
            exact ht.1 (Nat.succ_pos r) (decide_eq_true hq)
          · exact ht.2 (by omega : i + 1 < r + 1)
    let PartU1 := {S0 : Finset (Q 0) // S0 ≠ ∅ ∧ f 0 ∉ S0}
    let PartU2 := {S0 : Finset (Q 0) // f 0 ∈ S0}
    let SubFalse := {T : ConcatTuple Q' // IsValidSubtuple A' false T}
    let SubTrue := {T : ConcatTuple Q' // IsValidSubtuple A' true T}
    have hcard_PartU1 : Fintype.card PartU1 = 2 ^ (Fintype.card (Q 0) - 1) - 1 := by
      have hnot : (Finset.univ.filter (fun S0 : Finset (Q 0) => f 0 ∉ S0)).card =
          2 ^ (Fintype.card (Q 0) - 1) := card_filter_not_mem_finset (f 0)
      have heq : Finset.univ.filter (fun S0 : Finset (Q 0) => S0 ≠ ∅ ∧ f 0 ∉ S0) =
          (Finset.univ.filter (fun S0 : Finset (Q 0) => f 0 ∉ S0)).erase ∅ := by
        ext S0; simp [Finset.mem_erase]
      have h0mem : (∅ : Finset (Q 0)) ∈ Finset.univ.filter (fun S0 : Finset (Q 0) => f 0 ∉ S0) := by
        simp
      rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem h0mem, hnot]
    have hcard_PartU2 : Fintype.card PartU2 = 2 ^ (Fintype.card (Q 0) - 1) := by
      rw [Fintype.card_subtype]; exact card_filter_mem_finset (f 0)
    have hfalse : Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S} =
        1 + (2 ^ (Fintype.card (Q 0) - 1) - 1) * (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).1 +
          2 ^ (Fintype.card (Q 0) - 1) * (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2 := by
      let e : {S : ConcatTuple Q // IsValidSubtuple A false S} ≃
          Unit ⊕ (PartU1 × SubFalse) ⊕ (PartU2 × SubTrue) :=
        { toFun := fun S =>
            if h0 : S.1 0 = ∅ then Sum.inl ()
            else if hf : f 0 ∈ S.1 0 then
              Sum.inr (Sum.inr (⟨S.1 0, hf⟩, ⟨fun i => S.1 i.succ, by
                have ht := ((hchar false S.1).mp S.2).2.2 h0
                simpa [hf] using ht⟩))
            else
              Sum.inr (Sum.inl (⟨S.1 0, h0, hf⟩, ⟨fun i => S.1 i.succ, by
                have ht := ((hchar false S.1).mp S.2).2.2 h0
                simpa [hf] using ht⟩))
          invFun := fun x =>
            match x with
            | Sum.inl () => ⟨(concatHeadTailEquiv Q).symm (∅, fun _ => ∅), by
                rw [hchar]
                refine ⟨fun h => (by cases h), fun _ => (by simp [concatHeadTailEquiv]),
                  fun h => False.elim (h (by simp [concatHeadTailEquiv]))⟩⟩
            | Sum.inr (Sum.inl (s0, T)) => ⟨(concatHeadTailEquiv Q).symm (s0.1, T.1), by
                rw [hchar]
                refine ⟨fun h => (by cases h),
                  fun h0 => (by dsimp [concatHeadTailEquiv] at h0; exact False.elim (s0.2.1 h0)),
                  fun _ => ?_⟩
                dsimp [concatHeadTailEquiv]
                simpa [s0.2.2] using T.2⟩
            | Sum.inr (Sum.inr (s0, T)) => ⟨(concatHeadTailEquiv Q).symm (s0.1, T.1), by
                rw [hchar]
                have hne : s0.1 ≠ ∅ := Finset.ne_empty_of_mem s0.2
                refine ⟨fun h => (by cases h),
                  fun h0 => (by dsimp [concatHeadTailEquiv] at h0; exact False.elim (hne h0)),
                  fun _ => ?_⟩
                dsimp [concatHeadTailEquiv]
                simpa [s0.2] using T.2⟩
          left_inv := fun S => by
            apply Subtype.ext
            by_cases h0 : S.1 0 = ∅
            · have hz := ((hchar false S.1).mp S.2).2.1 h0
              ext j q
              cases j using Fin.cases with
              | zero => simp [h0, concatHeadTailEquiv]
              | succ i =>
                have hi := congrFun hz i
                simp [h0, concatHeadTailEquiv, hi]
            · by_cases hf : f 0 ∈ S.1 0 <;> simp [h0, hf, concatHeadTailEquiv]
              · ext j q; cases j using Fin.cases <;> rfl
              · ext j q; cases j using Fin.cases <;> rfl
          right_inv := fun x => by
            rcases x with ⟨⟩ | ⟨⟨s0, T⟩ | ⟨s0, T⟩⟩
            · simp [concatHeadTailEquiv]
            · simp [concatHeadTailEquiv, s0.2.1, s0.2.2]
            · have hne : s0.1 ≠ ∅ := Finset.ne_empty_of_mem s0.2
              simp [concatHeadTailEquiv, hne, s0.2] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
        Fintype.card_prod, Fintype.card_prod, hcard_PartU1, hcard_PartU2, hU', hV', Nat.add_assoc]
    let PartV1 := {S0 : Finset (Q 0) // (A 0).start ∈ S0 ∧ f 0 ∉ S0}
    let PartV2 := {S0 : Finset (Q 0) // (A 0).start ∈ S0 ∧ f 0 ∈ S0}
    have hVparts := card_filter_mem_two (hsf 0)
    have hcard_PartV1 : Fintype.card PartV1 = 2 ^ (Fintype.card (Q 0) - 2) := by
      rw [Fintype.card_subtype]; exact hVparts.1
    have hcard_PartV2 : Fintype.card PartV2 = 2 ^ (Fintype.card (Q 0) - 2) := by
      rw [Fintype.card_subtype]; exact hVparts.2
    have htrue : Fintype.card {S : ConcatTuple Q // IsValidSubtuple A true S} =
        2 ^ (Fintype.card (Q 0) - 2) *
          ((subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).1 +
           (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2) := by
      let e : {S : ConcatTuple Q // IsValidSubtuple A true S} ≃
          (PartV1 × SubFalse) ⊕ (PartV2 × SubTrue) :=
        { toFun := fun S =>
            have hs0 : (A 0).start ∈ S.1 0 := ((hchar true S.1).mp S.2).1 rfl
            have hne0 : S.1 0 ≠ ∅ := Finset.ne_empty_of_mem hs0
            if hf : f 0 ∈ S.1 0 then
              Sum.inr (⟨S.1 0, hs0, hf⟩, ⟨fun i => S.1 i.succ, by
                have ht := ((hchar true S.1).mp S.2).2.2 hne0
                simpa [hf] using ht⟩)
            else
              Sum.inl (⟨S.1 0, hs0, hf⟩, ⟨fun i => S.1 i.succ, by
                have ht := ((hchar true S.1).mp S.2).2.2 hne0
                simpa [hf] using ht⟩)
          invFun := fun x =>
            match x with
            | Sum.inl (s0, T) => ⟨(concatHeadTailEquiv Q).symm (s0.1, T.1), by
                rw [hchar]
                have hne : s0.1 ≠ ∅ := Finset.ne_empty_of_mem s0.2.1
                refine ⟨fun _ => (by simpa [concatHeadTailEquiv] using s0.2.1),
                  fun h0 => (by simp [concatHeadTailEquiv] at h0; exact False.elim (hne h0)), fun _ => ?_⟩
                dsimp [concatHeadTailEquiv]
                simpa [s0.2.2] using T.2⟩
            | Sum.inr (s0, T) => ⟨(concatHeadTailEquiv Q).symm (s0.1, T.1), by
                rw [hchar]
                have hne : s0.1 ≠ ∅ := Finset.ne_empty_of_mem s0.2.1
                refine ⟨fun _ => (by simpa [concatHeadTailEquiv] using s0.2.1),
                  fun h0 => (by simp [concatHeadTailEquiv] at h0; exact False.elim (hne h0)), fun _ => ?_⟩
                dsimp [concatHeadTailEquiv]
                simpa [s0.2.2] using T.2⟩
          left_inv := fun S => by
            apply Subtype.ext
            by_cases hf : f 0 ∈ S.1 0 <;> simp [hf, concatHeadTailEquiv]
            · ext j q; cases j using Fin.cases <;> rfl
            · ext j q; cases j using Fin.cases <;> rfl
          right_inv := fun x => by
            rcases x with ⟨s0, T⟩ | ⟨s0, T⟩
            · simp [concatHeadTailEquiv, s0.2.2]
            · simp [concatHeadTailEquiv, s0.2.2] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
        hcard_PartV1, hcard_PartV2, hU', hV', ← Nat.mul_add]
    rw [subtupleUV_succ_succ]
    exact Prod.ext hfalse htrue

-- Unique head element of a valid tuple `(S : ConcatTuple Q)` at index `0`.
private noncomputable def validHeadElem {r : ℕ} {Q : Fin (r + 1) → Type} {α : Type}
    (A : (i : Fin (r + 1)) → RS59DFA (Q i) α)
    (S : {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos r) A S}) : Q 0 :=
  Classical.choose (Finset.card_eq_one.mp S.2.head_card)
private theorem validHeadElem_spec {r : ℕ} {Q : Fin (r + 1) → Type} {α : Type}
    (A : (i : Fin (r + 1)) → RS59DFA (Q i) α)
    (S : {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos r) A S}) :
    S.1 0 = {validHeadElem A S} :=
  Classical.choose_spec (Finset.card_eq_one.mp S.2.head_card)

/-- **Theorem 6 (`thm:upper`, Exact Valid-State Count `#τₖ`):**
For `k ≥ 2`, `nᵢ ≥ 2`, and DFAs `Aᵢ` each having a single final state `fᵢ ≠ sᵢ`,
the number of valid tuples `#τₖ` equals `tauBound hk (fun i => Fintype.card (Q i))`. -/
theorem thm6_valid_card_eq_tauBound {k : ℕ} (hk : 2 ≤ k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α)
    (hn2 : ∀ i : Fin k, 2 ≤ Fintype.card (Q i))
    (f : (i : Fin k) → Q i)
    (hacc : ∀ i q, (A i).accept q = decide (q = f i))
    (hsf : ∀ i, (A i).start ≠ f i) :
    Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega) A S} =
      tauBound hk (fun i => Fintype.card (Q i)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 0 < m := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let Q' : Fin (r + 1) → Type := fun i => Q i.succ
  let A' : (i : Fin (r + 1)) → RS59DFA (Q' i) α := fun i => A i.succ
  have hsub := card_isValidSubtuple_eq (r + 1) (Nat.succ_pos r) A'
    (fun i => hn2 i.succ) (fun i => f i.succ) (fun i q => hacc i.succ q) (fun i => hsf i.succ)
  have htail := tailUV_eq_subtupleUV (fun i : Fin (r + 2) => Fintype.card (Q i))
    (r + 1) (Nat.succ_pos r) 1 (by omega)
  have hfn : (fun i : Fin (r + 1) => Fintype.card (Q ⟨1 + i.val, by omega⟩)) =
      (fun i : Fin (r + 1) => Fintype.card (Q' i)) := by
    funext i; exact congrArg (fun j => Fintype.card (Q j)) (Fin.ext (by simp [Fin.val_succ]; omega))
  rw [hfn] at htail
  have hU : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} =
      (tailUV (fun i => Fintype.card (Q i)) 1 (by omega)).1 := by
    rw [htail]; exact congrArg Prod.fst hsub
  have hV : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' true T} =
      (tailUV (fun i => Fintype.card (Q i)) 1 (by omega)).2 := by
    rw [htail]; exact congrArg Prod.snd hsub
  let NonF0 := {q : Q 0 // q ≠ f 0}
  let SubFalse := {T : ConcatTuple Q' // IsValidSubtuple A' false T}
  let SubTrue := {T : ConcatTuple Q' // IsValidSubtuple A' true T}
  have hNonF0 : Fintype.card NonF0 = Fintype.card (Q 0) - 1 := by
    have hcard : (Finset.univ.filter (fun q : Q 0 => q ≠ f 0)).card = Fintype.card (Q 0) - 1 := by
      have heq : Finset.univ.filter (fun q : Q 0 => q ≠ f 0) = Finset.univ.erase (f 0) := by
        ext q; simp [Finset.mem_erase]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [Fintype.card_subtype]
    exact hcard
  let mkInl : NonF0 × SubFalse →
      {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos (r + 1)) A S} := fun (q0, T) =>
    ⟨(concatHeadTailEquiv Q).symm ({q0.1}, T.1), by
      refine ⟨?_, ?_, ?_⟩
      · change ({q0.1} : Finset (Q 0)).card = 1; exact Finset.card_singleton _
      · intro i hi h0
        rcases i with _ | i
        · exfalso
          change ({q0.1} : Finset (Q 0)) = ∅ at h0
          exact Finset.singleton_ne_empty _ h0
        · exact (T.2.2 (by omega : i + 1 < r + 1)).1 h0
      · intro i hi hacc'
        rcases i with _ | i
        · exfalso
          obtain ⟨q, hq, hqa⟩ := hacc'
          have hmem : q ∈ ({q0.1} : Finset (Q 0)) := hq
          have hq0 : q = q0.1 := Finset.mem_singleton.mp hmem
          subst hq0
          change (A 0).accept q0.1 = true at hqa
          rw [hacc] at hqa
          exact q0.2 (decide_eq_true_eq.mp hqa)
        · exact (T.2.2 (by omega : i + 1 < r + 1)).2 hacc'⟩
  let mkInr : SubTrue →
      {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos (r + 1)) A S} := fun T =>
    ⟨(concatHeadTailEquiv Q).symm ({f 0}, T.1), by
      refine ⟨?_, ?_, ?_⟩
      · change ({f 0} : Finset (Q 0)).card = 1; exact Finset.card_singleton _
      · intro i hi h0
        rcases i with _ | i
        · exfalso
          change ({f 0} : Finset (Q 0)) = ∅ at h0
          exact Finset.singleton_ne_empty _ h0
        · exact (T.2.2 (by omega : i + 1 < r + 1)).1 h0
      · intro i hi hacc'
        rcases i with _ | i
        · exact T.2.1 (Nat.succ_pos r) rfl
        · exact (T.2.2 (by omega : i + 1 < r + 1)).2 hacc'⟩
  let e : {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos (r + 1)) A S} ≃
      (NonF0 × SubFalse) ⊕ SubTrue :=
    { toFun := fun S =>
        let q0 : Q 0 := validHeadElem A S
        have hS0 : S.1 0 = {q0} := validHeadElem_spec A S
        have hmem0 : q0 ∈ S.1 ⟨0, Nat.succ_pos (r + 1)⟩ := by
          change q0 ∈ S.1 0
          rw [hS0]
          exact Finset.mem_singleton_self q0
        if hqf : q0 = f 0 then
          Sum.inr ⟨fun i => S.1 i.succ, by
            refine ⟨?_, ?_⟩
            · intro _ _
              refine S.2.accept_next (by omega : 0 + 1 < r + 2) ⟨q0, hmem0, ?_⟩
              change (A 0).accept q0 = true
              rw [hacc, hqf]
              simp
            · intro i hi
              exact ⟨fun h0 => S.2.empty_next (by omega : i + 1 + 1 < r + 2) h0,
                fun h1 => S.2.accept_next (by omega : i + 1 + 1 < r + 2) h1⟩⟩
        else
          Sum.inl (⟨q0, hqf⟩, ⟨fun i => S.1 i.succ, by
            refine ⟨?_, ?_⟩
            · intro _ hfalse; cases hfalse
            · intro i hi
              exact ⟨fun h0 => S.2.empty_next (by omega : i + 1 + 1 < r + 2) h0,
                fun h1 => S.2.accept_next (by omega : i + 1 + 1 < r + 2) h1⟩⟩)
      invFun := fun x =>
        match x with
        | Sum.inl p => mkInl p
        | Sum.inr T => mkInr T
      left_inv := fun S => by
        apply Subtype.ext
        dsimp only
        have hS0 : S.1 0 = {validHeadElem A S} := validHeadElem_spec A S
        by_cases hqf : validHeadElem A S = f 0
        · rw [dite_eq_left_of_eq_true (eq_true hqf)]
          dsimp only [mkInr]
          ext j q
          cases j using Fin.cases with
          | zero => rw [hS0, hqf]; rfl
          | succ i => rfl
        · rw [dite_eq_right_of_eq_false (eq_false hqf)]
          dsimp only [mkInl]
          ext j q
          cases j using Fin.cases with
          | zero => rw [hS0]; rfl
          | succ i => rfl
      right_inv := fun x => by
        rcases x with ⟨q0, T⟩ | T
        · dsimp only [mkInl]
          have hpick : validHeadElem A (mkInl (q0, T)) = q0.1 := by
            have hs := validHeadElem_spec A (mkInl (q0, T))
            change ({q0.1} : Finset (Q 0)) = {_} at hs
            exact Finset.singleton_injective hs.symm
          have hnq : ¬ (validHeadElem A (mkInl (q0, T)) = f 0) := by rw [hpick]; exact q0.2
          rw [dite_eq_right_of_eq_false (eq_false hnq)]
          apply congrArg Sum.inl
          exact Prod.ext (Subtype.ext hpick) (Subtype.ext rfl)
        · dsimp only [mkInr]
          have hpick : validHeadElem A (mkInr T) = f 0 := by
            have hs := validHeadElem_spec A (mkInr T)
            change ({f 0} : Finset (Q 0)) = {_} at hs
            exact Finset.singleton_injective hs.symm
          rw [dite_eq_left_of_eq_true (eq_true hpick)]
          exact congrArg Sum.inr (Subtype.ext rfl) }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, hNonF0, hU, hV]
  rfl

/-- Explicit `k = 2` formula for `tauBound`: `(n₀ - 1) * 2^{n₁} + 2^{n₁ - 1}`. -/
theorem tauBound_two (n : Fin 2 → ℕ) :
    tauBound (le_refl 2) n = (n 0 - 1) * 2 ^ n 1 + 2 ^ (n 1 - 1) := by
  unfold tauBound
  have h1 : tailUV n 1 (by omega) = (2 ^ n 1, 2 ^ (n 1 - 1)) := tailUV_last (by omega : 1 ≤ 2) n
  rw [h1]
  rfl

/-- Explicit `k = 3` formula for `tauBound`. -/
theorem tauBound_three (n : Fin 3 → ℕ) :
    tauBound (by omega : 2 ≤ 3) n =
      (n 0 - 1) * (1 + (2 ^ (n 1 - 1) - 1) * 2 ^ n 2 + 2 ^ (n 1 - 1) * 2 ^ (n 2 - 1)) +
      2 ^ (n 1 - 2) * (2 ^ n 2 + 2 ^ (n 2 - 1)) := by
  unfold tauBound
  have h2 : tailUV n 2 (by omega) = (2 ^ n 2, 2 ^ (n 2 - 1)) := tailUV_last (by omega : 1 ≤ 3) n
  rw [tailUV_step n (by omega : 1 + 1 < 3), h2]
  rfl

/-- Weakening of `IsValidSubtuple` from `prevAcc = true` to `prevAcc = false`. -/
private theorem isValidSubtuple_of_true {r : ℕ} {Q : Fin r → Type} {α : Type}
    {A : (i : Fin r) → RS59DFA (Q i) α} {S : ConcatTuple Q}
    (h : IsValidSubtuple A true S) : IsValidSubtuple A false S :=
  ⟨fun _ hfalse => Bool.noConfusion hfalse, h.2⟩

/-- General upper bound for `IsValidSubtuple` counts when `nᵢ ≥ 2` and every `Fᵢ ≠ ∅`. -/
private theorem card_isValidSubtuple_le :
    ∀ (r : ℕ) (hr : 0 < r) {Q : Fin r → Type} {α : Type}
      [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
      (A : (i : Fin r) → RS59DFA (Q i) α)
      (_ : ∀ i : Fin r, 2 ≤ Fintype.card (Q i))
      (_ : ∀ i : Fin r, ∃ f : Q i, (A i).accept f = true),
      letI := Classical.decPred (IsValidSubtuple A false)
      letI := Classical.decPred (IsValidSubtuple A true)
      Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S} ≤
        (subtupleUV hr (fun i => Fintype.card (Q i))).1 ∧
      Fintype.card {S : ConcatTuple Q // IsValidSubtuple A true S} ≤
        (subtupleUV hr (fun i => Fintype.card (Q i))).2
  | 0, hr, _, _, _, _, _, _, _ => False.elim (Nat.lt_irrefl 0 hr)
  | 1, _, Q, α, _, _, A, _hn2, _hfne => by
    classical
    rw [subtupleUV_one]
    constructor
    · let φ : {S : ConcatTuple Q // IsValidSubtuple A false S} → Finset (Q 0) := fun S => S.1 0
      have hinj : Function.Injective φ := fun S₁ S₂ hEq => by
        apply Subtype.ext; ext i q
        rcases i with ⟨i, hi⟩; obtain rfl : i = 0 := by omega
        exact Finset.ext_iff.mp hEq q
      have hle := Fintype.card_le_of_injective φ hinj
      simpa [Fintype.card_finset] using hle
    · let φ : {S : ConcatTuple Q // IsValidSubtuple A true S} →
          {S0 : Finset (Q 0) // (A 0).start ∈ S0} :=
        fun S => ⟨S.1 0, S.2.1 Nat.zero_lt_one rfl⟩
      have hinj : Function.Injective φ := fun S₁ S₂ hEq => by
        apply Subtype.ext; ext i q
        rcases i with ⟨i, hi⟩; obtain rfl : i = 0 := by omega
        exact Finset.ext_iff.mp (congrArg Subtype.val hEq) q
      have hle := Fintype.card_le_of_injective φ hinj
      have hcs : Fintype.card {S0 : Finset (Q 0) // (A 0).start ∈ S0} =
          2 ^ (Fintype.card (Q 0) - 1) := by
        convert card_filter_mem_finset (A 0).start using 1
        rw [Fintype.card_subtype]
      exact le_trans hle (le_of_eq hcs)
  | r + 2, _, Q, α, _, _, A, hn2, hfne => by
    let Q' : Fin (r + 1) → Type := fun i => Q i.succ
    let A' : (i : Fin (r + 1)) → RS59DFA (Q' i) α := fun i => A i.succ
    let _decF : DecidablePred (IsValidSubtuple A false) := Classical.decPred _
    let _decT : DecidablePred (IsValidSubtuple A true) := Classical.decPred _
    let _decF' : DecidablePred (IsValidSubtuple A' false) := Classical.decPred _
    let _decT' : DecidablePred (IsValidSubtuple A' true) := Classical.decPred _
    have ih := card_isValidSubtuple_le (r + 1) (Nat.succ_pos r) A'
      (fun i => hn2 i.succ) (fun i => hfne i.succ)
    obtain ⟨f0, hf0⟩ := hfne 0
    let SubFalse := {T : ConcatTuple Q' // IsValidSubtuple A' false T}
    let SubTrue := {T : ConcatTuple Q' // IsValidSubtuple A' true T}
    have hsplit_zero : ∀ {prevAcc : Bool} (S : ConcatTuple Q),
        IsValidSubtuple A prevAcc S → S 0 = ∅ → (fun i : Fin (r + 1) => S i.succ) = fun _ => ∅ := by
      intro _ S hS h0
      funext i
      induction i using Fin.induction with
      | zero => exact (hS.2 (by omega : 0 + 1 < r + 2)).1 h0
      | succ j ihj => exact (hS.2 (by omega : j.val + 1 + 1 < r + 2)).1 ihj
    have htail_false : ∀ {prevAcc : Bool} (S : ConcatTuple Q),
        IsValidSubtuple A prevAcc S → IsValidSubtuple A' false (fun i : Fin (r + 1) => S i.succ) := by
      intro _ S hS
      refine ⟨fun _ h => Bool.noConfusion h, ?_⟩
      intro i hi
      exact hS.2 (by omega : (i + 1) + 1 < r + 2)
    have htail_true : ∀ {prevAcc : Bool} (S : ConcatTuple Q),
        IsValidSubtuple A prevAcc S → f0 ∈ S 0 →
          IsValidSubtuple A' true (fun i : Fin (r + 1) => S i.succ) := by
      intro _ S hS hfmem
      refine ⟨fun _ _ => (hS.2 (by omega : 0 + 1 < r + 2)).2 ⟨f0, hfmem, hf0⟩, ?_⟩
      intro i hi
      exact hS.2 (by omega : (i + 1) + 1 < r + 2)
    let PartU1 := {S0 : Finset (Q 0) // S0 ≠ ∅ ∧ f0 ∉ S0}
    let PartU2 := {S0 : Finset (Q 0) // f0 ∈ S0}
    have hcard_PartU1 : Fintype.card PartU1 = 2 ^ (Fintype.card (Q 0) - 1) - 1 := by
      have hnot : (Finset.univ.filter (fun S0 : Finset (Q 0) => f0 ∉ S0)).card =
          2 ^ (Fintype.card (Q 0) - 1) := card_filter_not_mem_finset f0
      have heq : Finset.univ.filter (fun S0 : Finset (Q 0) => S0 ≠ ∅ ∧ f0 ∉ S0) =
          (Finset.univ.filter (fun S0 : Finset (Q 0) => f0 ∉ S0)).erase ∅ := by
        ext S0; simp [Finset.mem_erase]
      have h0mem : (∅ : Finset (Q 0)) ∈ Finset.univ.filter (fun S0 : Finset (Q 0) => f0 ∉ S0) := by
        simp
      rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem h0mem, hnot]
    have hcard_PartU2 : Fintype.card PartU2 = 2 ^ (Fintype.card (Q 0) - 1) := by
      rw [Fintype.card_subtype]; exact card_filter_mem_finset f0
    have hfalse : Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S} ≤
        (subtupleUV (Nat.succ_pos (r + 1)) (fun i => Fintype.card (Q i))).1 := by
      let φ : {S : ConcatTuple Q // IsValidSubtuple A false S} →
          Unit ⊕ (PartU1 × SubFalse) ⊕ (PartU2 × SubTrue) := fun S =>
        if h0 : S.1 0 = ∅ then Sum.inl ()
        else if hf : f0 ∈ S.1 0 then
          Sum.inr (Sum.inr (⟨S.1 0, hf⟩, ⟨fun i => S.1 i.succ, htail_true S.1 S.2 hf⟩))
        else
          Sum.inr (Sum.inl (⟨S.1 0, h0, hf⟩, ⟨fun i => S.1 i.succ, htail_false S.1 S.2⟩))
      have hinj : Function.Injective φ := by
        intro S₁ S₂ hEq
        apply Subtype.ext
        by_cases h0₁ : S₁.1 0 = ∅ <;> by_cases h0₂ : S₂.1 0 = ∅
        · have hz1 := hsplit_zero S₁.1 S₁.2 h0₁
          have hz2 := hsplit_zero S₂.1 S₂.2 h0₂
          ext j q
          cases j using Fin.cases with
          | zero => rw [h0₁, h0₂]
          | succ i => rw [congrFun hz1 i, congrFun hz2 i]
        · exfalso
          dsimp only [φ] at hEq
          rw [dite_eq_left_of_eq_true (eq_true h0₁), dite_eq_right_of_eq_false (eq_false h0₂)] at hEq
          split_ifs at hEq
        · exfalso
          dsimp only [φ] at hEq
          rw [dite_eq_right_of_eq_false (eq_false h0₁), dite_eq_left_of_eq_true (eq_true h0₂)] at hEq
          split_ifs at hEq
        · dsimp only [φ] at hEq
          rw [dite_eq_right_of_eq_false (eq_false h0₁),
            dite_eq_right_of_eq_false (eq_false h0₂)] at hEq
          by_cases hf₁ : f0 ∈ S₁.1 0 <;> by_cases hf₂ : f0 ∈ S₂.1 0
          · rw [dite_eq_left_of_eq_true (eq_true hf₁),
              dite_eq_left_of_eq_true (eq_true hf₂)] at hEq
            have hp := Sum.inr.inj (Sum.inr.inj hEq)
            have h0eq : S₁.1 0 = S₂.1 0 := congrArg (fun p => p.1.1) hp
            have hteq : (fun i : Fin (r + 1) => S₁.1 i.succ) = fun i : Fin (r + 1) => S₂.1 i.succ :=
              congrArg (fun p => p.2.1) hp
            ext j q; cases j using Fin.cases with
            | zero => rw [h0eq]
            | succ i => rw [congrFun hteq i]
          · rw [dite_eq_left_of_eq_true (eq_true hf₁),
              dite_eq_right_of_eq_false (eq_false hf₂)] at hEq; cases hEq
          · rw [dite_eq_right_of_eq_false (eq_false hf₁),
              dite_eq_left_of_eq_true (eq_true hf₂)] at hEq; cases hEq
          · rw [dite_eq_right_of_eq_false (eq_false hf₁),
              dite_eq_right_of_eq_false (eq_false hf₂)] at hEq
            have hp := Sum.inl.inj (Sum.inr.inj hEq)
            have h0eq : S₁.1 0 = S₂.1 0 := congrArg (fun p => p.1.1) hp
            have hteq : (fun i : Fin (r + 1) => S₁.1 i.succ) = fun i : Fin (r + 1) => S₂.1 i.succ :=
              congrArg (fun p => p.2.1) hp
            ext j q; cases j using Fin.cases with
            | zero => rw [h0eq]
            | succ i => rw [congrFun hteq i]
      have hle := Fintype.card_le_of_injective φ hinj
      have hU' : Fintype.card SubFalse ≤
          (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).1 := by
        convert ih.1
      have hV' : Fintype.card SubTrue ≤
          (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2 := by
        convert ih.2
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
        Fintype.card_prod, hcard_PartU1, hcard_PartU2] at hle
      rw [subtupleUV_succ_succ]
      dsimp only
      have hm1 := Nat.mul_le_mul_left (2 ^ (Fintype.card (Q 0) - 1) - 1) hU'
      have hm2 := Nat.mul_le_mul_left (2 ^ (Fintype.card (Q 0) - 1)) hV'
      have hfin : Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S} =
          @Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S}
            (@Subtype.fintype _ _ (fun _ => _decF _) inferInstance) :=
        Fintype.card_congr (Equiv.refl _)
      calc Fintype.card {S : ConcatTuple Q // IsValidSubtuple A false S}
          ≤ 1 + (2 ^ (Fintype.card (Q 0) - 1) - 1) * Fintype.card SubFalse +
              2 ^ (Fintype.card (Q 0) - 1) * Fintype.card SubTrue := by omega
        _ ≤ 1 + (2 ^ (Fintype.card (Q 0) - 1) - 1) *
              (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).1 +
            2 ^ (Fintype.card (Q 0) - 1) *
              (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2 := by omega
    have htrue : Fintype.card {S : ConcatTuple Q // IsValidSubtuple A true S} ≤
        (subtupleUV (Nat.succ_pos (r + 1)) (fun i => Fintype.card (Q i))).2 := by
      rw [subtupleUV_succ_succ]
      dsimp only
      have hU' : Fintype.card SubFalse ≤
          (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).1 := by
        convert ih.1
      have hV' : Fintype.card SubTrue ≤
          (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2 := by
        convert ih.2
      by_cases hsf : (A 0).start = f0
      · have hsacc : (A 0).accept (A 0).start = true := hsf ▸ hf0
        let StartSet := {S0 : Finset (Q 0) // (A 0).start ∈ S0}
        let φ : {S : ConcatTuple Q // IsValidSubtuple A true S} → StartSet × SubTrue := fun S =>
          have hs0 : (A 0).start ∈ S.1 0 := S.2.1 (Nat.succ_pos _) rfl
          (⟨S.1 0, hs0⟩, ⟨fun i => S.1 i.succ, htail_true S.1 S.2 (hsf ▸ hs0)⟩)
        have hinj : Function.Injective φ := fun S₁ S₂ hEq => by
          apply Subtype.ext
          have h0eq : S₁.1 0 = S₂.1 0 := congrArg (fun p : StartSet × SubTrue => p.1.1) hEq
          have hteq : (fun i : Fin (r + 1) => S₁.1 i.succ) =
              fun i : Fin (r + 1) => S₂.1 i.succ :=
            congrArg (fun p : StartSet × SubTrue => p.2.1) hEq
          ext j q; cases j using Fin.cases with
          | zero => rw [h0eq]
          | succ i => rw [congrFun hteq i]
        have hle := Fintype.card_le_of_injective φ hinj
        have hcs : Fintype.card StartSet = 2 ^ (Fintype.card (Q 0) - 1) := by
          convert card_filter_mem_finset (A 0).start using 1
          rw [Fintype.card_subtype]
        rw [Fintype.card_prod, hcs] at hle
        have hvu := subtupleUV_snd_le_fst (r + 1) (Nat.succ_pos r) (fun i => Fintype.card (Q' i))
          (fun i => hn2 i.succ)
        have hpow : 2 ^ (Fintype.card (Q 0) - 1) = 2 * 2 ^ (Fintype.card (Q 0) - 2) := by
          have hn0 : 2 ≤ Fintype.card (Q 0) := hn2 0
          calc 2 ^ (Fintype.card (Q 0) - 1) = 2 ^ ((Fintype.card (Q 0) - 2) + 1) := by
                congr 1; omega
            _ = 2 * 2 ^ (Fintype.card (Q 0) - 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hmul := Nat.mul_le_mul_left (2 ^ (Fintype.card (Q 0) - 1)) hV'
        have hstep1 : 2 ^ (Fintype.card (Q 0) - 1) *
            (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2 ≤
            2 ^ (Fintype.card (Q 0) - 2) *
              ((subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).1 +
               (subtupleUV (Nat.succ_pos r) (fun i => Fintype.card (Q' i))).2) := by
          rw [hpow]
          nlinarith
        exact le_trans hle (le_trans hmul hstep1)
      · let PartV1 := {S0 : Finset (Q 0) // (A 0).start ∈ S0 ∧ f0 ∉ S0}
        let PartV2 := {S0 : Finset (Q 0) // (A 0).start ∈ S0 ∧ f0 ∈ S0}
        have hVparts := card_filter_mem_two hsf
        have hcard_PartV1 : Fintype.card PartV1 = 2 ^ (Fintype.card (Q 0) - 2) := by
          convert hVparts.1 using 1; rw [Fintype.card_subtype]
        have hcard_PartV2 : Fintype.card PartV2 = 2 ^ (Fintype.card (Q 0) - 2) := by
          convert hVparts.2 using 1; rw [Fintype.card_subtype]
        let φ : {S : ConcatTuple Q // IsValidSubtuple A true S} →
            (PartV1 × SubFalse) ⊕ (PartV2 × SubTrue) := fun S =>
          have hs0 : (A 0).start ∈ S.1 0 := S.2.1 (Nat.succ_pos _) rfl
          if hf : f0 ∈ S.1 0 then
            Sum.inr (⟨S.1 0, hs0, hf⟩, ⟨fun i => S.1 i.succ, htail_true S.1 S.2 hf⟩)
          else
            Sum.inl (⟨S.1 0, hs0, hf⟩, ⟨fun i => S.1 i.succ, htail_false S.1 S.2⟩)
        have hinj : Function.Injective φ := by
          intro S₁ S₂ hEq
          apply Subtype.ext
          dsimp only [φ] at hEq
          by_cases hf₁ : f0 ∈ S₁.1 0 <;> by_cases hf₂ : f0 ∈ S₂.1 0
          · rw [dite_eq_left_of_eq_true (eq_true hf₁),
              dite_eq_left_of_eq_true (eq_true hf₂)] at hEq
            have hp := Sum.inr.inj hEq
            have h0eq : S₁.1 0 = S₂.1 0 := congrArg (fun p : PartV2 × SubTrue => p.1.1) hp
            have hteq : (fun i : Fin (r + 1) => S₁.1 i.succ) =
                fun i : Fin (r + 1) => S₂.1 i.succ :=
              congrArg (fun p : PartV2 × SubTrue => p.2.1) hp
            ext j q; cases j using Fin.cases with
            | zero => rw [h0eq]
            | succ i => rw [congrFun hteq i]
          · rw [dite_eq_left_of_eq_true (eq_true hf₁),
              dite_eq_right_of_eq_false (eq_false hf₂)] at hEq; cases hEq
          · rw [dite_eq_right_of_eq_false (eq_false hf₁),
              dite_eq_left_of_eq_true (eq_true hf₂)] at hEq; cases hEq
          · rw [dite_eq_right_of_eq_false (eq_false hf₁),
              dite_eq_right_of_eq_false (eq_false hf₂)] at hEq
            have hp := Sum.inl.inj hEq
            have h0eq : S₁.1 0 = S₂.1 0 := congrArg (fun p : PartV1 × SubFalse => p.1.1) hp
            have hteq : (fun i : Fin (r + 1) => S₁.1 i.succ) =
                fun i : Fin (r + 1) => S₂.1 i.succ :=
              congrArg (fun p : PartV1 × SubFalse => p.2.1) hp
            ext j q; cases j using Fin.cases with
            | zero => rw [h0eq]
            | succ i => rw [congrFun hteq i]
        have hle := Fintype.card_le_of_injective φ hinj
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hcard_PartV1, hcard_PartV2] at hle
        have hm1 := Nat.mul_le_mul_left (2 ^ (Fintype.card (Q 0) - 2)) hU'
        have hm2 := Nat.mul_le_mul_left (2 ^ (Fintype.card (Q 0) - 2)) hV'
        dsimp only [Q'] at hm1 hm2
        rw [Nat.mul_add]
        omega
    exact ⟨hfalse, htrue⟩

/-- **Theorem 6 (General Valid-State Upper Bound):** For any `k ≥ 2` DFAs `Aᵢ` with `nᵢ ≥ 2` and
nonempty final state sets `Fᵢ ≠ ∅`, `#τₖ ≤ tauBound hk (fun i => Fintype.card (Q i))`. -/
theorem thm6_general_valid_card_le_tauBound {k : ℕ} (hk : 2 ≤ k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin k) → RS59DFA (Q i) α)
    (hn2 : ∀ i : Fin k, 2 ≤ Fintype.card (Q i))
    (hfne : ∀ i : Fin k, ∃ f : Q i, (A i).accept f = true) :
    Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega) A S} ≤
      tauBound hk (fun i => Fintype.card (Q i)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 0 < m := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let Q' : Fin (r + 1) → Type := fun i => Q i.succ
  let A' : (i : Fin (r + 1)) → RS59DFA (Q' i) α := fun i => A i.succ
  have hsub := card_isValidSubtuple_le (r + 1) (Nat.succ_pos r) A'
    (fun i => hn2 i.succ) (fun i => hfne i.succ)
  have htail := tailUV_eq_subtupleUV (fun i : Fin (r + 2) => Fintype.card (Q i))
    (r + 1) (Nat.succ_pos r) 1 (by omega)
  have hfn : (fun i : Fin (r + 1) => Fintype.card (Q ⟨1 + i.val, by omega⟩)) =
      (fun i : Fin (r + 1) => Fintype.card (Q' i)) := by
    funext i; exact congrArg (fun j => Fintype.card (Q j)) (Fin.ext (by simp [Fin.val_succ]; omega))
  rw [hfn] at htail
  let uv := tailUV (fun i => Fintype.card (Q i)) 1 (by omega)
  have hU : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} ≤ uv.1 := by
    dsimp only [uv]; rw [htail]; convert hsub.1
  have hV : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' true T} ≤ uv.2 := by
    dsimp only [uv]; rw [htail]; convert hsub.2
  obtain ⟨f0, hf0⟩ := hfne 0
  let NonF0 := {q : Q 0 // q ≠ f0}
  let SubFalse := {T : ConcatTuple Q' // IsValidSubtuple A' false T}
  let SubTrue := {T : ConcatTuple Q' // IsValidSubtuple A' true T}
  have hNonF0 : Fintype.card NonF0 = Fintype.card (Q 0) - 1 := by
    have heq : Finset.univ.filter (fun q : Q 0 => q ≠ f0) = Finset.univ.erase f0 := by
      ext q; simp [Finset.mem_erase]
    rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  let φ : {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos (r + 1)) A S} →
      (NonF0 × SubFalse) ⊕ SubTrue := fun S =>
    let q0 : Q 0 := validHeadElem A S
    have hS0 : S.1 0 = {q0} := validHeadElem_spec A S
    have hmem0 : q0 ∈ S.1 ⟨0, Nat.succ_pos (r + 1)⟩ := by
      change q0 ∈ S.1 0; rw [hS0]; exact Finset.mem_singleton_self q0
    if hqf : q0 = f0 then
      Sum.inr ⟨fun i => S.1 i.succ, by
        refine ⟨?_, ?_⟩
        · intro _ _; exact S.2.accept_next (by omega : 0 + 1 < r + 2) ⟨q0, hmem0, hqf ▸ hf0⟩
        · intro i hi
          exact ⟨fun h0 => S.2.empty_next (by omega : i + 1 + 1 < r + 2) h0,
            fun h1 => S.2.accept_next (by omega : i + 1 + 1 < r + 2) h1⟩⟩
    else
      Sum.inl (⟨q0, hqf⟩, ⟨fun i => S.1 i.succ, by
        refine ⟨fun _ h => Bool.noConfusion h, ?_⟩
        intro i hi
        exact ⟨fun h0 => S.2.empty_next (by omega : i + 1 + 1 < r + 2) h0,
          fun h1 => S.2.accept_next (by omega : i + 1 + 1 < r + 2) h1⟩⟩)
  have hinj : Function.Injective φ := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    have hS1_0 : S₁.1 0 = {validHeadElem A S₁} := validHeadElem_spec A S₁
    have hS2_0 : S₂.1 0 = {validHeadElem A S₂} := validHeadElem_spec A S₂
    dsimp only [φ] at hEq
    by_cases h1 : validHeadElem A S₁ = f0 <;> by_cases h2 : validHeadElem A S₂ = f0
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
      have hteq : (fun i : Fin (r + 1) => S₁.1 i.succ) = fun i : Fin (r + 1) => S₂.1 i.succ :=
        congrArg Subtype.val (Sum.inr.inj hEq)
      ext j q; cases j using Fin.cases with
      | zero => rw [hS1_0, hS2_0, h1, h2]
      | succ i => rw [congrFun hteq i]
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at hEq; cases hEq
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq; cases hEq
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)] at hEq
      have hp := Sum.inl.inj hEq
      have h0eq : validHeadElem A S₁ = validHeadElem A S₂ := congrArg (fun p => p.1.1) hp
      have hteq : (fun i : Fin (r + 1) => S₁.1 i.succ) = fun i : Fin (r + 1) => S₂.1 i.succ :=
        congrArg (fun p => p.2.1) hp
      ext j q; cases j using Fin.cases with
      | zero => rw [hS1_0, hS2_0, h0eq]
      | succ i => rw [congrFun hteq i]
  have hle := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_sum, Fintype.card_prod, hNonF0] at hle
  have hU' : Fintype.card SubFalse ≤ uv.1 := by convert hU
  have hV' : Fintype.card SubTrue ≤ uv.2 := by convert hV
  have hmul := Nat.mul_le_mul_left (Fintype.card (Q 0) - 1) hU'
  change Fintype.card {S : ConcatTuple Q // IsValidTuple (Nat.succ_pos (r + 1)) A S} ≤
    (Fintype.card (Q 0) - 1) * uv.1 + uv.2
  omega

/-- Auxiliary: `1 ≤ (subtupleUV hr n).1` and `1 ≤ (subtupleUV hr n).2` whenever `∀ i, 2 ≤ n i`. -/
theorem subtupleUV_pos :
    ∀ (r : ℕ) (hr : 0 < r) (n : Fin r → ℕ),
      (∀ i : Fin r, 2 ≤ n i) →
      1 ≤ (subtupleUV hr n).1 ∧ 1 ≤ (subtupleUV hr n).2
  | 0, hr, _, _ => False.elim (Nat.lt_irrefl 0 hr)
  | 1, _, n, _ => by
    simp only [subtupleUV]
    exact ⟨Nat.one_le_pow _ 2 (by omega), Nat.one_le_pow _ 2 (by omega)⟩
  | r + 2, _, n, hn => by
    rw [subtupleUV_succ_succ]
    dsimp only
    have ih := subtupleUV_pos (r + 1) (Nat.succ_pos r) (fun i => n i.succ) (fun i => hn i.succ)
    have hpow : 1 ≤ 2 ^ (n 0 - 2) := Nat.one_le_pow _ 2 (by omega)
    constructor
    · omega
    · exact Nat.mul_pos hpow (Nat.add_pos_left ih.1 _)

/-- Auxiliary: `1 ≤ tauBound hk n` whenever `∀ i, 2 ≤ n i`. -/
theorem one_le_tauBound {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn2 : ∀ i : Fin k, 2 ≤ n i) :
    1 ≤ tauBound hk n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 0 < m := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  unfold tauBound
  have htail := tailUV_eq_subtupleUV n (r + 1) (Nat.succ_pos r) 1 (by omega)
  rw [htail]
  have hpos := subtupleUV_pos (r + 1) (Nat.succ_pos r) (fun i => n ⟨1 + i.val, by omega⟩)
    (fun i => hn2 _)
  exact Nat.le_trans hpos.2 (Nat.le_add_left _ _)

/-- General Mathlib `DFA` upper bound matching `tauBound hk n` for all DFAs with `nᵢ ≥ 2`,
covering both empty-accepting (`L = ∅`, `dfaSize = 1`) and nonempty-accepting cases. -/
theorem thm6_mathlib_dfa_upper_bound {k : ℕ} (hk : 2 ≤ k) {Q : Fin k → Type} {α : Type}
    [∀ i, Fintype (Q i)] (D : (i : Fin k) → DFA α (Q i))
    (hn2 : ∀ i : Fin k, 2 ≤ Fintype.card (Q i)) :
    ∃ (Q' : Type) (_ : Fintype Q') (M : DFA α Q'),
      M.accepts = kConcat (fun i => (D i).accepts) ∧
      dfaSize M ≤ tauBound hk (fun i => Fintype.card (Q i)) := by
  classical
  by_cases hf : ∀ i : Fin k, ∃ q : Q i, q ∈ (D i).accept
  · let A : (i : Fin k) → RS59DFA (Q i) α := fun i => mathlibToRS59DFA (D i)
    have hlang : kConcat (fun i => rs59Lang (A i)) = kConcat (fun i => (D i).accepts) := by
      congr 1; funext i; exact rs59Lang_mathlibToRS59DFA (D i)
    obtain ⟨M, hM, hsz⟩ := prop4_valid_state_upper_bound (by omega : 0 < k) A
    have hne : ∀ i : Fin k, ∃ f : Q i, (A i).accept f = true := fun i => by
      obtain ⟨q, hq⟩ := hf i
      refine ⟨q, ?_⟩
      change (@decide (q ∈ (D i).accept) (Classical.propDecidable _)) = true
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hq
    have hle := thm6_general_valid_card_le_tauBound hk A hn2 hne
    refine ⟨_, inferInstance, M, hM.trans hlang, ?_⟩
    rw [hsz]
    exact hle
  · push Not at hf
    obtain ⟨i₀, hi₀⟩ := hf
    have hzero : ∀ w : List α, w ∉ (D i₀).accepts := by
      intro w hw
      rw [DFA.mem_accepts] at hw
      exact hi₀ _ hw
    have hkzero : kConcat (fun i => (D i).accepts) = 0 := by
      ext w
      constructor
      · intro hw
        obtain ⟨u, hu, _⟩ := (kConcat_iff_exists_tuple _ w).mp hw
        exact False.elim (hzero (u i₀) (hu i₀))
      · intro hw; exact False.elim hw
    let M : DFA α Unit := { start := (), step := fun _ _ => (), accept := ∅ }
    refine ⟨Unit, inferInstance, M, ?_, ?_⟩
    · rw [hkzero]
      ext w
      constructor
      · intro hw; exact False.elim (by simp [M, DFA.mem_accepts] at hw)
      · intro hw; exact False.elim hw
    · simp only [dfaSize, Fintype.card_unit]
      exact one_le_tauBound hk _ hn2

/-- Lower bound for `tauBound` at `k = 3` when `n₀, n₁, n₂ ≥ 2`: `tauBound 3 n ≥ 15`. -/
theorem fifteen_le_tauBound_three (n : Fin 3 → ℕ) (hn2 : ∀ i : Fin 3, 2 ≤ n i) :
    15 ≤ tauBound (by omega : 2 ≤ 3) n := by
  rw [tauBound_three]
  have hn0 : 2 ≤ n 0 := hn2 0
  have hn1 : 2 ≤ n 1 := hn2 1
  have hn2' : 2 ≤ n 2 := hn2 2
  have h0 : 1 ≤ n 0 - 1 := by omega
  have hp1 : 1 ≤ 2 ^ (n 1 - 2) := Nat.one_le_pow _ 2 (by omega)
  have hp1' : 2 ≤ 2 ^ (n 1 - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n 1 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ 2 ^ (n 1 - 1) - 1 := by omega
  have hp2 : 2 ≤ 2 ^ (n 2 - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2f : 4 ≤ 2 ^ n 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n 2 := Nat.pow_le_pow_right (by omega) hn2'
  have hU : 9 ≤ 1 + (2 ^ (n 1 - 1) - 1) * 2 ^ n 2 + 2 ^ (n 1 - 1) * 2 ^ (n 2 - 1) := by
    have ha : 4 ≤ (2 ^ (n 1 - 1) - 1) * 2 ^ n 2 := by nlinarith
    have hb : 4 ≤ 2 ^ (n 1 - 1) * 2 ^ (n 2 - 1) := by nlinarith
    omega
  have hV : 6 ≤ 2 ^ (n 1 - 2) * (2 ^ n 2 + 2 ^ (n 2 - 1)) := by nlinarith
  have hP : 9 ≤ (n 0 - 1) * (1 + (2 ^ (n 1 - 1) - 1) * 2 ^ n 2 +
      2 ^ (n 1 - 1) * 2 ^ (n 2 - 1)) := by nlinarith
  omega

/-- Helper for `k3_optimal_accept_shape`: once `F₀ = {f₀}` and `F₁, F₂ ≠ ∅`,
if every DFA recognizing `kConcat A` has size at least `tauBound 3 n`, then `(A 0).start ≠ f₀`. -/
private theorem k3_optimal_s0_ne_f0 {Q : Fin 3 → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α)
    (hn2 : ∀ i : Fin 3, 2 ≤ Fintype.card (Q i))
    (hfne : ∀ i : Fin 3, ∃ f : Q i, (A i).accept f = true)
    (hopt : ∀ (Q' : Type) [Fintype Q'] (D : DFA α Q'),
      D.accepts = kConcat (fun i => rs59Lang (A i)) →
      tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) ≤ dfaSize D)
    {f₀ : Q 0} (hf₀_uniq : ∀ q : Q 0, (A 0).accept q = decide (q = f₀)) :
    (A 0).start ≠ f₀ := by
  intro hs0
  have hn0 : 2 ≤ Fintype.card (Q 0) := hn2 0
  have hq0_ex : ∃ q₀ : Q 0, q₀ ≠ f₀ := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Q 0)) ⊆ {f₀} := fun q _ =>
      Finset.mem_singleton.mpr (hall q)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton, Finset.card_univ] at hcard
    omega
  obtain ⟨q₀, hq0_ne⟩ := hq0_ex
  let State := {S : {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S} //
    (S.1 ⟨1, by omega⟩).Nonempty}
  have hinit_ne : ((concatInitTuple (by omega : 0 < 3) A) ⟨1, by omega⟩).Nonempty := by
    refine ⟨(A 1).start, ?_⟩
    have hne0 : (⟨0 + 1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    rw [concatInitTuple, epsPropagate_succ A _ (by omega : 0 + 1 < 3),
      dite_eq_right_of_eq_false (eq_false hne0)]
    split_ifs with hacc
    · exact Finset.mem_insert_self _ _
    · exfalso
      apply hacc
      have h0 : (A ⟨0, Nat.zero_lt_succ 2⟩).start ∈ epsPropagate A
          (fun i => if h0 : i = ⟨0, Nat.zero_lt_succ 2⟩ then
            h0 ▸ {(A ⟨0, Nat.zero_lt_succ 2⟩).start} else ∅)
          ⟨0, Nat.zero_lt_succ 2⟩ := by
        rw [epsPropagate_zero (Nat.zero_lt_succ 2), dite_eq_left_of_eq_true (eq_true rfl)]
        exact Finset.mem_singleton_self _
      exact ⟨(A ⟨0, Nat.zero_lt_succ 2⟩).start, h0,
        by change (A 0).accept (A 0).start = true; rw [hf₀_uniq, hs0]; simp⟩
  have hstep_ne : ∀ (S : {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S})
      (_ : (S.1 ⟨1, by omega⟩).Nonempty) (a : α),
      ((concatStepTuple A S.1 a) ⟨1, by omega⟩).Nonempty := by
    intro S ⟨r, hr⟩ a
    refine ⟨(A 1).step r a, ?_⟩
    rw [concatStepTuple, epsPropagate_succ A _ (by omega : 0 + 1 < 3)]
    split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr)
    · exact Finset.mem_image_of_mem _ hr
  let M₁ : RS59DFA State α :=
    { start := ⟨⟨concatInitTuple (by omega : 0 < 3) A, concatInitTuple_valid _ A⟩, hinit_ne⟩
      step := fun S a => ⟨⟨concatStepTuple A S.1.1 a, concatStepTuple_valid _ A S.1.2 a⟩,
        hstep_ne S.1 S.2 a⟩
      accept := fun S => (concatSubsetDFA (by omega : 0 < 3) A).accept S.1.1 }
  have hM1_eval : ∀ w : List α, (M₁.eval w).1.1 = (concatSubsetDFA (by omega : 0 < 3) A).eval w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      simp only [RS59DFA.eval, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons,
        RS59DFA.evalFrom_nil] at ih ⊢
      change concatStepTuple A (M₁.eval w).1.1 a =
        concatStepTuple A ((concatSubsetDFA (by omega : 0 < 3) A).eval w) a
      unfold RS59DFA.eval
      rw [ih]
  have hM1_acc : (rs59ToMathlibDFA M₁).accepts = kConcat (fun i => rs59Lang (A i)) := by
    ext w
    rw [rs59ToMathlibDFA_accepts, ← concatSubsetDFA_accepts (by omega : 0 < 3) A w]
    unfold RS59DFA.accepts
    change (concatSubsetDFA (by omega : 0 < 3) A).accept (M₁.eval w).1.1 = true ↔ _
    rw [hM1_eval]
  have hsz_ge := hopt State (rs59ToMathlibDFA M₁) hM1_acc
  rw [rs59ToMathlibDFA_size] at hsz_ge
  let badTuple : ConcatTuple Q := Fin.cases ({q₀} : Finset (Q 0)) (fun _ => ∅)
  have hbad_valid : IsValidTuple (by omega : 0 < 3) A badTuple := by
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.card_singleton q₀
    · intro i hi hzero
      rcases i with _ | i
      · exfalso; exact Finset.singleton_ne_empty q₀ hzero
      · rfl
    · intro i hi hacc
      rcases i with _ | i
      · exfalso
        obtain ⟨q, hq, hqa⟩ := hacc
        change q ∈ ({q₀} : Finset (Q 0)) at hq
        rw [Finset.mem_singleton] at hq
        subst hq
        change (A 0).accept q = true at hqa
        rw [hf₀_uniq] at hqa
        exact hq0_ne (decide_eq_true_eq.mp hqa)
      · exfalso
        obtain ⟨q, hq, _⟩ := hacc
        change q ∈ (∅ : Finset _) at hq
        exact Finset.notMem_empty q hq
  let badValid : {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S} :=
    ⟨badTuple, hbad_valid⟩
  have hbad_not : ¬ (badValid.1 ⟨1, by omega⟩).Nonempty := by
    intro ⟨r, hr⟩
    change r ∈ (∅ : Finset _) at hr
    exact Finset.notMem_empty r hr
  have hlt_card : Fintype.card State + 1 ≤
      Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S} := by
    have hle : Fintype.card (State ⊕ Unit) ≤
        Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S} := by
      refine Fintype.card_le_of_injective (Sum.elim Subtype.val (fun _ => badValid)) ?_
      rintro (x | ⟨⟩) (y | ⟨⟩) hEq
      · exact congrArg Sum.inl (Subtype.ext hEq)
      · exfalso; dsimp only [Sum.elim] at hEq; rw [← hEq] at hbad_not; exact hbad_not x.2
      · exfalso; dsimp only [Sum.elim] at hEq; rw [hEq] at hbad_not; exact hbad_not y.2
      · rfl
    simpa [Fintype.card_sum, Fintype.card_unit] using hle
  have htau_le := thm6_general_valid_card_le_tauBound (by omega : 2 ≤ 3) A hn2 hfne
  have htau_le' :
      @Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S}
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance) ≤
      tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) := by
    convert htau_le
  have hsz_le_valid : tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) + 1 ≤
      @Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S}
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) inferInstance) := by
    convert Nat.le_trans (Nat.add_le_add_right hsz_ge 1) hlt_card
  exact absurd (Nat.le_trans hsz_le_valid htau_le') (by omega)

/-- **Optimality Shape Necessity for `k = 3` (`Theorem 19` helper):**
If `A : (i : Fin 3) → RS59DFA (Q i) α` (`nᵢ ≥ 2`) achieves state complexity at least `tauBound 3 n`,
then `A 0` and `A 1` must each have a unique final state distinct from their start state, and
`A 2` must have at least one final state. -/
theorem k3_optimal_accept_shape {Q : Fin 3 → Type} {α : Type}
    [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : (i : Fin 3) → RS59DFA (Q i) α)
    (hn2 : ∀ i : Fin 3, 2 ≤ Fintype.card (Q i))
    (hopt : ∀ (Q' : Type) [Fintype Q'] (D : DFA α Q'),
      D.accepts = kConcat (fun i => rs59Lang (A i)) →
      tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) ≤ dfaSize D) :
    (∃ f₀ : Q 0, (A 0).start ≠ f₀ ∧ ∀ q, (A 0).accept q = decide (q = f₀)) ∧
    (∃ f₁ : Q 1, (A 1).start ≠ f₁ ∧ ∀ q, (A 1).accept q = decide (q = f₁)) ∧
    (∃ f₂ : Q 2, (A 2).accept f₂ = true) := by
  classical
  have h15 : 15 ≤ tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) :=
    fifteen_le_tauBound_three _ hn2
  have hfne : ∀ i : Fin 3, ∃ f : Q i, (A i).accept f = true := by
    intro i
    by_contra hnone
    push Not at hnone
    have hzero : ∀ w : List α, w ∉ rs59Lang (A i) := by
      intro w hw
      rw [mem_rs59Lang, RS59DFA.accepts] at hw
      exact absurd hw (hnone _)
    have hkzero : kConcat (fun j => rs59Lang (A j)) = 0 := by
      ext w
      constructor
      · intro hw
        obtain ⟨u, hu, _⟩ := (kConcat_iff_exists_tuple _ w).mp hw
        exact False.elim (hzero (u i) (hu i))
      · intro hw; exact False.elim hw
    let M : DFA α Unit := { start := (), step := fun _ _ => (), accept := ∅ }
    have hM : M.accepts = kConcat (fun j => rs59Lang (A j)) := by
      rw [hkzero]; ext w; constructor
      · intro hw; exact False.elim (by simp [M, DFA.mem_accepts] at hw)
      · intro hw; exact False.elim hw
    have hle := hopt Unit M hM
    simp only [dfaSize, Fintype.card_unit] at hle
    omega
  obtain ⟨M₀, hM₀, hsz₀⟩ := prop4_valid_state_upper_bound (by omega : 0 < 3) A
  have hvalid_ge : tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) ≤
      Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S} := by
    convert hopt _ M₀ hM₀
    exact hsz₀.symm
  let Q' : Fin 2 → Type := fun i => Q i.succ
  let A' : (i : Fin 2) → RS59DFA (Q' i) α := fun i => A i.succ
  let uv := tailUV (fun i => Fintype.card (Q i)) 1 (by omega)
  have htail : uv = subtupleUV (by omega : 0 < 2) (fun i => Fintype.card (Q' i)) := by
    have ht := tailUV_eq_subtupleUV (fun i => Fintype.card (Q i)) 2 (by omega) 1 (by omega)
    have hfn : (fun i : Fin 2 => Fintype.card (Q ⟨1 + i.val, by omega⟩)) =
        (fun i : Fin 2 => Fintype.card (Q' i)) := by
      funext i; exact congrArg (fun j => Fintype.card (Q j)) (Fin.ext (by simp [Fin.val_succ]; omega))
    rw [← hfn]; exact ht
  have hsub := card_isValidSubtuple_le 2 (by omega) A' (fun i => hn2 i.succ) (fun i => hfne i.succ)
  have hU_le : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} ≤ uv.1 := by
    rw [htail]; exact hsub.1
  have hV_le : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' true T} ≤ uv.2 := by
    rw [htail]; exact hsub.2
  have huv_lt : uv.2 < uv.1 := by
    rw [htail]; exact subtupleUV_snd_lt_fst 2 (by omega) _ (fun i => hn2 i.succ)
  -- Helper: inject valid tuples into `(q₀ : Q 0) × Subtuple` yielding `(n₀ - |F₀|) * |SubFalse| + |F₀| * |SubTrue|`.
  let F₀ : Finset (Q 0) := Finset.univ.filter (fun q => (A 0).accept q = true)
  have hF0_pos : 1 ≤ F₀.card := by
    obtain ⟨f₀, hf₀⟩ := hfne 0
    exact Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  have hcard_split : Fintype.card {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S} ≤
      (Fintype.card (Q 0) - F₀.card) *
        Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} +
      F₀.card * Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' true T} := by
    let NonF0 := {q : Q 0 // (A 0).accept q = false}
    let Acc0 := {q : Q 0 // (A 0).accept q = true}
    let SubFalse := {T : ConcatTuple Q' // IsValidSubtuple A' false T}
    let SubTrue := {T : ConcatTuple Q' // IsValidSubtuple A' true T}
    let φ : {S : ConcatTuple Q // IsValidTuple (by omega : 0 < 3) A S} →
        (NonF0 × SubFalse) ⊕ (Acc0 × SubTrue) := fun S =>
      let q0 : Q 0 := validHeadElem A S
      have hS0 : S.1 0 = {q0} := validHeadElem_spec A S
      have hmem0 : q0 ∈ S.1 0 := by rw [hS0]; exact Finset.mem_singleton_self q0
      if hq : (A 0).accept q0 = true then
        Sum.inr (⟨q0, hq⟩, ⟨fun i => S.1 i.succ, by
          refine ⟨fun _ _ => S.2.accept_next (by omega : 0 + 1 < 3) ⟨q0, hmem0, hq⟩, ?_⟩
          intro i hi; exact ⟨fun h0 => S.2.empty_next (by omega : i + 1 + 1 < 3) h0,
            fun h1 => S.2.accept_next (by omega : i + 1 + 1 < 3) h1⟩⟩)
      else
        Sum.inl (⟨q0, Bool.eq_false_iff.mpr hq⟩, ⟨fun i => S.1 i.succ, by
          refine ⟨fun _ h => Bool.noConfusion h, ?_⟩
          intro i hi; exact ⟨fun h0 => S.2.empty_next (by omega : i + 1 + 1 < 3) h0,
            fun h1 => S.2.accept_next (by omega : i + 1 + 1 < 3) h1⟩⟩)
    have hinj : Function.Injective φ := fun S₁ S₂ hEq => by
      apply Subtype.ext
      have hS1_0 : S₁.1 0 = {validHeadElem A S₁} := validHeadElem_spec A S₁
      have hS2_0 : S₂.1 0 = {validHeadElem A S₂} := validHeadElem_spec A S₂
      dsimp only [φ] at hEq
      by_cases h1 : (A 0).accept (validHeadElem A S₁) = true <;>
        by_cases h2 : (A 0).accept (validHeadElem A S₂) = true
      · rw [dite_eq_left_of_eq_true (eq_true h1),
          dite_eq_left_of_eq_true (eq_true h2)] at hEq
        have hp := Sum.inr.inj hEq
        have h0eq : validHeadElem A S₁ = validHeadElem A S₂ := congrArg (fun p => p.1.1) hp
        have hteq : (fun i : Fin 2 => S₁.1 i.succ) = fun i : Fin 2 => S₂.1 i.succ :=
          congrArg (fun p => p.2.1) hp
        ext j q; cases j using Fin.cases with
        | zero => rw [hS1_0, hS2_0, h0eq]
        | succ i => rw [congrFun hteq i]
      · rw [dite_eq_left_of_eq_true (eq_true h1),
          dite_eq_right_of_eq_false (eq_false h2)] at hEq; cases hEq
      · rw [dite_eq_right_of_eq_false (eq_false h1),
          dite_eq_left_of_eq_true (eq_true h2)] at hEq; cases hEq
      · rw [dite_eq_right_of_eq_false (eq_false h1),
          dite_eq_right_of_eq_false (eq_false h2)] at hEq
        have hp := Sum.inl.inj hEq
        have h0eq : validHeadElem A S₁ = validHeadElem A S₂ := congrArg (fun p => p.1.1) hp
        have hteq : (fun i : Fin 2 => S₁.1 i.succ) = fun i : Fin 2 => S₂.1 i.succ :=
          congrArg (fun p => p.2.1) hp
        ext j q; cases j using Fin.cases with
        | zero => rw [hS1_0, hS2_0, h0eq]
        | succ i => rw [congrFun hteq i]
    have hle := Fintype.card_le_of_injective φ hinj
    have hAcc0 : Fintype.card Acc0 = F₀.card := by
      rw [Fintype.card_subtype]
    have hNonF0 : Fintype.card NonF0 = Fintype.card (Q 0) - F₀.card := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Q 0)))
        (fun q => (A 0).accept q = true)
      have hnot : (Finset.univ.filter (fun q : Q 0 => ¬ (A 0).accept q = true)).card =
          Fintype.card NonF0 := by
        rw [Fintype.card_subtype]; congr 1; ext q; simp [Bool.not_eq_true]
      rw [Finset.card_univ] at hpart
      change F₀.card + (Finset.univ.filter (fun q : Q 0 => ¬ (A 0).accept q = true)).card =
        Fintype.card (Q 0) at hpart
      rw [hnot] at hpart
      omega
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hNonF0, hAcc0] at hle
    exact hle
  -- Prove `F₀.card = 1`.
  have hF0_card : F₀.card = 1 := by
    by_contra hne1
    have hF0_ge2 : 2 ≤ F₀.card := by omega
    have hF0_le : F₀.card ≤ Fintype.card (Q 0) := by
      simpa [F₀] using Finset.card_filter_le Finset.univ (fun q : Q 0 => (A 0).accept q = true)
    have h1 : (Fintype.card (Q 0) - F₀.card) *
          Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} ≤
        (Fintype.card (Q 0) - F₀.card) * uv.1 := Nat.mul_le_mul_left _ hU_le
    have h2 : F₀.card * Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' true T} ≤
        F₀.card * uv.2 := Nat.mul_le_mul_left _ hV_le
    have htau : tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) =
        (Fintype.card (Q 0) - 1) * uv.1 + uv.2 := rfl
    have hlt : (Fintype.card (Q 0) - F₀.card) * uv.1 + F₀.card * uv.2 <
        (Fintype.card (Q 0) - 1) * uv.1 + uv.2 := by
      have heq1 : (Fintype.card (Q 0) - 1) * uv.1 =
          (Fintype.card (Q 0) - F₀.card) * uv.1 + (F₀.card - 1) * uv.1 := by
        rw [← add_mul]; congr 1; omega
      have heq2 : F₀.card * uv.2 = uv.2 + (F₀.card - 1) * uv.2 := by
        calc F₀.card * uv.2 = (1 + (F₀.card - 1)) * uv.2 := by congr 1; omega
          _ = uv.2 + (F₀.card - 1) * uv.2 := by ring
      have hstrict : (F₀.card - 1) * uv.2 < (F₀.card - 1) * uv.1 :=
        Nat.mul_lt_mul_of_pos_left huv_lt (by omega)
      linarith
    omega
  obtain ⟨f₀, hf₀_mem⟩ := Finset.card_eq_one.mp hF0_card
  have hf₀_uniq : ∀ q : Q 0, (A 0).accept q = decide (q = f₀) := by
    intro q
    have hmem : q ∈ F₀ ↔ q = f₀ := by rw [hf₀_mem, Finset.mem_singleton]
    have hacc_iff : (A 0).accept q = true ↔ q = f₀ := by
      simpa [F₀, Finset.mem_filter] using hmem
    cases hq : (A 0).accept q <;> simp_all
  -- Prove `(A 1).accept (A 1).start = false` and `F₁.card = 1`.
  have hn1 : 2 ≤ Fintype.card (Q 1) := hn2 1
  have hn2' : 2 ≤ Fintype.card (Q 2) := hn2 2
  have hns1 : (A 1).accept (A 1).start = false := by
    by_contra htrue
    have hs1 : (A 1).accept (A 1).start = true := Bool.eq_true_of_not_eq_false htrue
    let Start1 := {S0 : Finset (Q' 0) // (A' 0).start ∈ S0}
    let Start2 := {S1 : Finset (Q' 1) // (A' 1).start ∈ S1}
    let φ : {T : ConcatTuple Q' // IsValidSubtuple A' true T} → Start1 × Start2 := fun T =>
      have hs0 : (A' 0).start ∈ T.1 0 := T.2.1 (by omega) rfl
      have hs1' : (A' 1).start ∈ T.1 1 := (T.2.2 (by omega : 0 + 1 < 2)).2 ⟨(A 1).start, hs0, hs1⟩
      (⟨T.1 0, hs0⟩, ⟨T.1 1, hs1'⟩)
    have hinj : Function.Injective φ := fun T₁ T₂ hEq => by
      apply Subtype.ext
      have h0eq : T₁.1 0 = T₂.1 0 := congrArg (fun p => p.1.1) hEq
      have h1eq : T₁.1 1 = T₂.1 1 := congrArg (fun p => p.2.1) hEq
      ext j q
      rcases j with ⟨j, hj⟩
      match j with
      | 0 => simp [h0eq]
      | 1 => simp [h1eq]
    have hle := Fintype.card_le_of_injective φ hinj
    have hcs1 : Fintype.card Start1 = 2 ^ (Fintype.card (Q' 0) - 1) := by
      convert card_filter_mem_finset (A' 0).start using 1; rw [Fintype.card_subtype]
    have hcs2 : Fintype.card Start2 = 2 ^ (Fintype.card (Q' 1) - 1) := by
      convert card_filter_mem_finset (A' 1).start using 1; rw [Fintype.card_subtype]
    rw [Fintype.card_prod, hcs1, hcs2] at hle
    have huv2_eq : uv.2 = 2 ^ (Fintype.card (Q 1) - 2) *
        (2 ^ Fintype.card (Q 2) + 2 ^ (Fintype.card (Q 2) - 1)) := by
      have htail1 : uv = tailUV (fun i => Fintype.card (Q i)) 1 (by omega) := rfl
      have h2 : tailUV (fun i => Fintype.card (Q i)) 2 (by omega) =
          (2 ^ Fintype.card (Q 2), 2 ^ (Fintype.card (Q 2) - 1)) :=
        tailUV_last (by omega : 1 ≤ 3) _
      dsimp only [uv]; rw [tailUV_step _ (by omega : 1 + 1 < 3), h2]; rfl
    have hpow1 : 2 ^ (Fintype.card (Q 1) - 1) = 2 * 2 ^ (Fintype.card (Q 1) - 2) := by
      calc 2 ^ (Fintype.card (Q 1) - 1) = 2 ^ ((Fintype.card (Q 1) - 2) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (Fintype.card (Q 1) - 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ Fintype.card (Q 2) = 2 * 2 ^ (Fintype.card (Q 2) - 1) := by
      calc 2 ^ Fintype.card (Q 2) = 2 ^ ((Fintype.card (Q 2) - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (Fintype.card (Q 2) - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp1_pos : 1 ≤ 2 ^ (Fintype.card (Q 1) - 2) := Nat.one_le_pow _ 2 (by omega)
    have hp2_pos : 1 ≤ 2 ^ (Fintype.card (Q 2) - 1) := Nat.one_le_pow _ 2 (by omega)
    have hlt_uv2 : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' true T} < uv.2 := by
      have hcmp : 2 ^ (Fintype.card (Q 1) - 1) * 2 ^ (Fintype.card (Q 2) - 1) <
          2 ^ (Fintype.card (Q 1) - 2) * (2 ^ Fintype.card (Q 2) + 2 ^ (Fintype.card (Q 2) - 1)) := by
        rw [hpow1, hpow2]
        nlinarith
      exact lt_of_le_of_lt hle (huv2_eq ▸ hcmp)
    have htau : tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) =
        (Fintype.card (Q 0) - 1) * uv.1 + uv.2 := rfl
    have h1 : (Fintype.card (Q 0) - 1) *
          Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} ≤
        (Fintype.card (Q 0) - 1) * uv.1 := Nat.mul_le_mul_left _ hU_le
    rw [hF0_card] at hcard_split
    omega
  -- Prove `F₁.card = 1`.
  let F₁ : Finset (Q 1) := Finset.univ.filter (fun q => (A 1).accept q = true)
  have hF1_pos : 1 ≤ F₁.card := by
    obtain ⟨f₁, hf₁⟩ := hfne 1
    exact Finset.card_pos.mpr ⟨f₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁⟩⟩
  have hF1_card : F₁.card = 1 := by
    by_contra hne1
    have hF1_ge2 : 2 ≤ F₁.card := by omega
    obtain ⟨f₁, hf₁, f₁', hf₁', hff⟩ := Finset.one_lt_card.mp (by omega : 1 < F₁.card)
    have hf₁_acc : (A 1).accept f₁ = true := (Finset.mem_filter.mp hf₁).2
    have hf₁'_acc : (A 1).accept f₁' = true := (Finset.mem_filter.mp hf₁').2
    let Void1 := {S0 : Finset (Q' 0) // S0 ≠ ∅ ∧ f₁ ∉ S0 ∧ f₁' ∉ S0}
    let Hit1 := {S0 : Finset (Q' 0) // f₁ ∈ S0 ∨ f₁' ∈ S0}
    let All2 := Finset (Q' 1)
    let Start2 := {S1 : Finset (Q' 1) // (A' 1).start ∈ S1}
    let φ : {T : ConcatTuple Q' // IsValidSubtuple A' false T} →
        Unit ⊕ (Void1 × All2) ⊕ (Hit1 × Start2) := fun T =>
      if h0 : T.1 0 = ∅ then Sum.inl ()
      else if hhit : f₁ ∈ T.1 0 ∨ f₁' ∈ T.1 0 then
        have hs2 : (A' 1).start ∈ T.1 1 := by
          rcases hhit with hm | hm
          · exact (T.2.2 (by omega : 0 + 1 < 2)).2 ⟨f₁, hm, hf₁_acc⟩
          · exact (T.2.2 (by omega : 0 + 1 < 2)).2 ⟨f₁', hm, hf₁'_acc⟩
        Sum.inr (Sum.inr (⟨T.1 0, hhit⟩, ⟨T.1 1, hs2⟩))
      else
        have hnot : f₁ ∉ T.1 0 ∧ f₁' ∉ T.1 0 := not_or.mp hhit
        Sum.inr (Sum.inl (⟨T.1 0, h0, hnot⟩, T.1 1))
    have hinj : Function.Injective φ := fun T₁ T₂ hEq => by
      apply Subtype.ext
      by_cases h0₁ : T₁.1 0 = ∅ <;> by_cases h0₂ : T₂.1 0 = ∅
      · have h1₁ := (T₁.2.2 (by omega : 0 + 1 < 2)).1 h0₁
        have h1₂ := (T₂.2.2 (by omega : 0 + 1 < 2)).1 h0₂
        ext j q
        cases j using Fin.cases with
        | zero => rw [h0₁, h0₂]
        | succ k =>
          obtain rfl : k = 0 := Fin.eq_zero k
          exact Finset.ext_iff.mp (h1₁.trans h1₂.symm) q
      · exfalso; dsimp only [φ] at hEq
        rw [dite_eq_left_of_eq_true (eq_true h0₁), dite_eq_right_of_eq_false (eq_false h0₂)] at hEq
        split_ifs at hEq
      · exfalso; dsimp only [φ] at hEq
        rw [dite_eq_right_of_eq_false (eq_false h0₁), dite_eq_left_of_eq_true (eq_true h0₂)] at hEq
        split_ifs at hEq
      · dsimp only [φ] at hEq
        rw [dite_eq_right_of_eq_false (eq_false h0₁),
          dite_eq_right_of_eq_false (eq_false h0₂)] at hEq
        by_cases h1 : f₁ ∈ T₁.1 0 ∨ f₁' ∈ T₁.1 0 <;> by_cases h2 : f₁ ∈ T₂.1 0 ∨ f₁' ∈ T₂.1 0
        · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at hEq
          have hp := Sum.inr.inj (Sum.inr.inj hEq)
          have h0eq : T₁.1 0 = T₂.1 0 := congrArg (fun p => p.1.1) hp
          have h1eq : T₁.1 1 = T₂.1 1 := congrArg (fun p => p.2.1) hp
          ext j q; rcases j with ⟨j, hj⟩; match j with
          | 0 => simp [h0eq]
          | 1 => simp [h1eq]
        · rw [dite_eq_left_of_eq_true (eq_true h1),
            dite_eq_right_of_eq_false (eq_false h2)] at hEq; cases hEq
        · rw [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_left_of_eq_true (eq_true h2)] at hEq; cases hEq
        · rw [dite_eq_right_of_eq_false (eq_false h1),
            dite_eq_right_of_eq_false (eq_false h2)] at hEq
          have hp := Sum.inl.inj (Sum.inr.inj hEq)
          have h0eq : T₁.1 0 = T₂.1 0 := congrArg (fun p => p.1.1) hp
          have h1eq : T₁.1 1 = T₂.1 1 := congrArg Prod.snd hp
          ext j q; rcases j with ⟨j, hj⟩; match j with
          | 0 => simp [h0eq]
          | 1 => simp [h1eq]
    have hle := Fintype.card_le_of_injective φ hinj
    have havoid_card : (Finset.univ.filter (fun S0 : Finset (Q' 0) => f₁ ∉ S0 ∧ f₁' ∉ S0)).card =
        2 ^ (Fintype.card (Q 1) - 2) := by
      let base : Finset (Q' 0) := (Finset.univ.erase f₁).erase f₁'
      have hfmem : f₁' ∈ Finset.univ.erase f₁ := Finset.mem_erase.mpr ⟨hff.symm, Finset.mem_univ _⟩
      have hbc : base.card = Fintype.card (Q 1) - 2 := by
        rw [Finset.card_erase_of_mem hfmem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ]
        omega
      have heq : Finset.univ.filter (fun S0 : Finset (Q' 0) => f₁ ∉ S0 ∧ f₁' ∉ S0) =
          base.powerset := by
        ext S0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
          Finset.subset_iff, base, Finset.mem_erase]
        constructor
        · intro h y hy
          exact ⟨fun hEq => h.2 (hEq ▸ hy), fun hEq => h.1 (hEq ▸ hy), trivial⟩
        · intro h
          exact ⟨fun h1 => (h h1).2.1 rfl, fun h2 => (h h2).1 rfl⟩
      rw [heq, Finset.card_powerset, hbc]
    have hvoid_card : Fintype.card Void1 = 2 ^ (Fintype.card (Q 1) - 2) - 1 := by
      have heq : Finset.univ.filter (fun S0 : Finset (Q' 0) => S0 ≠ ∅ ∧ f₁ ∉ S0 ∧ f₁' ∉ S0) =
          (Finset.univ.filter (fun S0 : Finset (Q' 0) => f₁ ∉ S0 ∧ f₁' ∉ S0)).erase ∅ := by
        ext S0; simp [Finset.mem_erase]
      have h0mem : (∅ : Finset (Q' 0)) ∈
          Finset.univ.filter (fun S0 : Finset (Q' 0) => f₁ ∉ S0 ∧ f₁' ∉ S0) := by simp
      rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem h0mem, havoid_card]
    have hhit_card : Fintype.card Hit1 = 2 ^ Fintype.card (Q 1) - 2 ^ (Fintype.card (Q 1) - 2) := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Q' 0))))
        (fun S0 => f₁ ∈ S0 ∨ f₁' ∈ S0)
      have hnot : (Finset.univ.filter (fun S0 : Finset (Q' 0) => ¬ (f₁ ∈ S0 ∨ f₁' ∈ S0))).card =
          2 ^ (Fintype.card (Q 1) - 2) := by
        simpa [not_or] using havoid_card
      have htot : (Finset.univ : Finset (Finset (Q' 0))).card = 2 ^ Fintype.card (Q 1) := by
        change (Finset.univ : Finset (Finset (Q 1))).card = 2 ^ Fintype.card (Q 1)
        simp [Fintype.card_finset]
      rw [Fintype.card_subtype]
      omega
    have hall2 : Fintype.card All2 = 2 ^ Fintype.card (Q 2) := by
      change (Finset.univ : Finset (Finset (Q 2))).card = 2 ^ Fintype.card (Q 2)
      simp [Fintype.card_finset]
    have hstart2 : Fintype.card Start2 = 2 ^ (Fintype.card (Q 2) - 1) := by
      convert card_filter_mem_finset (A' 1).start using 1
      · rw [Fintype.card_subtype]
      · rfl
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
      Fintype.card_prod, hvoid_card, hhit_card, hall2, hstart2] at hle
    rw [← Nat.add_assoc] at hle
    have huv1_eq : uv.1 = 1 + (2 ^ (Fintype.card (Q 1) - 1) - 1) * 2 ^ Fintype.card (Q 2) +
        2 ^ (Fintype.card (Q 1) - 1) * 2 ^ (Fintype.card (Q 2) - 1) := by
      have h2 : tailUV (fun i => Fintype.card (Q i)) 2 (by omega) =
          (2 ^ Fintype.card (Q 2), 2 ^ (Fintype.card (Q 2) - 1)) :=
        tailUV_last (by omega : 1 ≤ 3) _
      dsimp only [uv]; rw [tailUV_step _ (by omega : 1 + 1 < 3), h2]; rfl
    have hpow1 : 2 ^ (Fintype.card (Q 1) - 1) = 2 * 2 ^ (Fintype.card (Q 1) - 2) := by
      calc 2 ^ (Fintype.card (Q 1) - 1) = 2 ^ ((Fintype.card (Q 1) - 2) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (Fintype.card (Q 1) - 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow1f : 2 ^ Fintype.card (Q 1) = 4 * 2 ^ (Fintype.card (Q 1) - 2) := by
      calc 2 ^ Fintype.card (Q 1) = 2 ^ ((Fintype.card (Q 1) - 2) + 2) := by congr 1; omega
        _ = 4 * 2 ^ (Fintype.card (Q 1) - 2) := by rw [Nat.pow_add]; ring
    have hpow2 : 2 ^ Fintype.card (Q 2) = 2 * 2 ^ (Fintype.card (Q 2) - 1) := by
      calc 2 ^ Fintype.card (Q 2) = 2 ^ ((Fintype.card (Q 2) - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (Fintype.card (Q 2) - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp1_pos : 1 ≤ 2 ^ (Fintype.card (Q 1) - 2) := Nat.one_le_pow _ 2 (by omega)
    have hp2_pos : 1 ≤ 2 ^ (Fintype.card (Q 2) - 1) := Nat.one_le_pow _ 2 (by omega)
    have hlt_uv1 : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} < uv.1 := by
      let x := 2 ^ (Fintype.card (Q 1) - 2)
      let y := 2 ^ (Fintype.card (Q 2) - 1)
      have hx : 1 ≤ x := hp1_pos
      have hy : 1 ≤ y := hp2_pos
      have hle' : Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} ≤
          1 + (x - 1) * (2 * y) + 3 * x * y := by
        have he2 : 4 * x - x = 3 * x := by omega
        calc Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T}
            ≤ 1 + (x - 1) * 2 ^ Fintype.card (Q 2) +
                (2 ^ Fintype.card (Q 1) - x) * y := hle
          _ = 1 + (x - 1) * (2 * y) + (4 * x - x) * y := by rw [hpow1f, hpow2]
          _ = 1 + (x - 1) * (2 * y) + 3 * x * y := by rw [he2, Nat.mul_assoc]
      have hcmp : 1 + (x - 1) * (2 * y) + 3 * x * y <
          1 + (2 ^ (Fintype.card (Q 1) - 1) - 1) * 2 ^ Fintype.card (Q 2) +
            2 ^ (Fintype.card (Q 1) - 1) * y := by
        have he3 : 2 * x - 1 = x + (x - 1) := by omega
        rw [hpow1, hpow2, he3]
        calc 1 + (x - 1) * (2 * y) + 3 * x * y
            < 1 + (x - 1) * (2 * y) + 3 * x * y + x * y :=
              Nat.lt_add_of_pos_right (Nat.mul_pos hx hy)
          _ = 1 + (x + (x - 1)) * (2 * y) + 2 * x * y := by ring
      exact lt_of_le_of_lt hle' (by rw [huv1_eq]; exact hcmp)
    have hn0 : 2 ≤ Fintype.card (Q 0) := hn2 0
    have h1 : (Fintype.card (Q 0) - 1) *
          Fintype.card {T : ConcatTuple Q' // IsValidSubtuple A' false T} <
        (Fintype.card (Q 0) - 1) * uv.1 :=
      Nat.mul_lt_mul_of_pos_left hlt_uv1 (by omega)
    have htau : tauBound (by omega : 2 ≤ 3) (fun i => Fintype.card (Q i)) =
        (Fintype.card (Q 0) - 1) * uv.1 + uv.2 := rfl
    rw [hF0_card] at hcard_split
    omega
  obtain ⟨f₁, hf₁_mem⟩ := Finset.card_eq_one.mp hF1_card
  have hf₁_uniq : ∀ q : Q 1, (A 1).accept q = decide (q = f₁) := by
    intro q
    have hmem : q ∈ F₁ ↔ q = f₁ := by rw [hf₁_mem, Finset.mem_singleton]
    have hacc_iff : (A 1).accept q = true ↔ q = f₁ := by
      simpa [F₁, Finset.mem_filter] using hmem
    cases hq : (A 1).accept q <;> simp_all
  have hs1_ne_f1 : (A 1).start ≠ f₁ := by
    intro heq
    have : (A 1).accept (A 1).start = true := by rw [hf₁_uniq, heq]; simp
    rw [hns1] at this
    cases this
  have hs0_ne_f0 : (A 0).start ≠ f₀ :=
    k3_optimal_s0_ne_f0 A hn2 hfne hopt hf₀_uniq
  exact ⟨⟨f₀, hs0_ne_f0, hf₀_uniq⟩, ⟨f₁, hs1_ne_f1, hf₁_uniq⟩, hfne 2⟩

/-! ## Section 8: Binary & Ternary Pipeline Lower-Bound Core (`Theorems 23–24`) -/

/-- Excess-state exponent `∑_{i=1}^{k-1} (nᵢ - 2)` governing the `1 / 2^{2k - 2}` lower bounds of
Theorems 23 and 24. -/
def pipeTailSum {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) : ℕ :=
  ∑ j : Fin (k - 1), (n ⟨j.val + 1, by omega⟩ - 2)

/-- Exact additive identity `pipeTailSum hk n + (2 * k - 2) = ∑_{i=1}^{k-1} nᵢ` when `2 ≤ nᵢ`
for all `0 < i`. -/
theorem pipeTailSum_add_eq {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i) :
    pipeTailSum hk n + (2 * k - 2) = ∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩ := by
  rw [show 2 * k - 2 = ∑ _j : Fin (k - 1), 2 by simp; omega, pipeTailSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hnTail ⟨j.val + 1, by omega⟩ (by dsimp; omega))

/-- Exact subtraction form `pipeTailSum hk n = (∑_{i=1}^{k-1} nᵢ) - (2 * k - 2)`. -/
theorem pipeTailSum_eq_sub {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i) :
    pipeTailSum hk n = (∑ j : Fin (k - 1), n ⟨j.val + 1, by omega⟩) - (2 * k - 2) := by
  have h := pipeTailSum_add_eq hk n hnTail; omega

/-- Binary (`Bool`) pipeline witness family `Aᵢ` (`0 ≤ i < k`) for Theorems 23 and 24:
`A₀` counts `false` modulo `n₀` (accepting `n₀ - 1`) while fixing on `true`; for `0 < i`, `Aᵢ`
counts `true` up to dead sink `nᵢ - 1` (accepting `nᵢ - 2`) while fixing on `false`. -/
def pipeWitnessDFA {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    (i : Fin k) : RS59DFA (Fin (n i)) Bool :=
  have hpos : 0 < n i := by
    by_cases h0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0]; omega
    · have := hnTail i (by omega); omega
  { start := ⟨0, hpos⟩
    step := fun q b =>
      if i.val = 0 then if b then q else ⟨(q.val + 1) % n i, Nat.mod_lt _ hpos⟩
      else if b then (if h : q.val + 1 < n i then ⟨q.val + 1, h⟩ else ⟨n i - 1, by omega⟩) else q
    accept := fun q => if i.val = 0 then decide (q.val = n i - 1) else decide (q.val = n i - 2) }
private lemma pipe_evalFrom_head {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    (q : Fin (n ⟨0, by omega⟩)) (u : List Bool) : ((pipeWitnessDFA hk n hn0 hnTail ⟨0, by omega⟩).evalFrom q u).val =
    (q.val + u.count false) % n ⟨0, by omega⟩ := by
  induction u generalizing q with
  | nil => simp [RS59DFA.evalFrom_nil, Nat.mod_eq_of_lt q.isLt]
  | cons b u ih =>
    cases b
    · rw [RS59DFA.evalFrom_cons, ih]
      simp only [pipeWitnessDFA, ↓reduceIte, Bool.false_eq_true, List.count_cons, beq_self_eq_true, Nat.mod_add_mod]
      congr 1; omega
    · rw [RS59DFA.evalFrom_cons, ih]; simp [pipeWitnessDFA]
private lemma pipe_mem_head {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i) (u : List Bool) :
    u ∈ rs59Lang (pipeWitnessDFA hk n hn0 hnTail ⟨0, by omega⟩) ↔
    u.count false % n ⟨0, by omega⟩ = n ⟨0, by omega⟩ - 1 := by
  rw [mem_rs59Lang]; unfold RS59DFA.accepts RS59DFA.eval
  have hev := pipe_evalFrom_head hk n hn0 hnTail (pipeWitnessDFA hk n hn0 hnTail ⟨0, by omega⟩).start u
  have hacc : ∀ q : Fin (n ⟨0, by omega⟩),
      (pipeWitnessDFA hk n hn0 hnTail ⟨0, by omega⟩).accept q = true ↔ q.val = n ⟨0, by omega⟩ - 1 :=
    fun q => by simp [pipeWitnessDFA]
  rw [hacc, hev]; change (0 + u.count false) % _ = _ ↔ _; simp
private lemma pipe_evalFrom_tail {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    (i : Fin k) (hi : 0 < i.val) (q : Fin (n i)) (v : List Bool) :
    ((pipeWitnessDFA hk n hn0 hnTail i).evalFrom q v).val = min (q.val + v.count true) (n i - 1) := by
  have hne0 : i.val ≠ 0 := by omega
  induction v generalizing q with
  | nil => simp [RS59DFA.evalFrom_nil, Nat.min_eq_left (Nat.le_sub_one_of_lt q.isLt)]
  | cons b v ih =>
    cases b
    · rw [RS59DFA.evalFrom_cons, ih]; simp [pipeWitnessDFA, hne0]
    · rw [RS59DFA.evalFrom_cons, ih]
      simp only [pipeWitnessDFA, hne0, ↓reduceIte, List.count_cons, beq_self_eq_true]; split_ifs <;> dsimp <;> omega
private lemma pipe_mem_tail {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    (i : Fin k) (hi : 0 < i.val) (v : List Bool) :
    v ∈ rs59Lang (pipeWitnessDFA hk n hn0 hnTail i) ↔ v.count true = n i - 2 := by
  have hni := hnTail i hi; have hne0 : i.val ≠ 0 := by omega
  rw [mem_rs59Lang]; unfold RS59DFA.accepts RS59DFA.eval
  have hev := pipe_evalFrom_tail hk n hn0 hnTail i hi (pipeWitnessDFA hk n hn0 hnTail i).start v
  have hacc : ∀ q : Fin (n i), (pipeWitnessDFA hk n hn0 hnTail i).accept q = true ↔ q.val = n i - 2 :=
    fun q => by simp [pipeWitnessDFA, hne0]
  rw [hacc, hev]; change min (0 + v.count true) (n i - 1) = n i - 2 ↔ _; omega
private lemma list_split_count_true_add (v : List Bool) (a b : ℕ) (h : v.count true = a + b) :
    ∃ v₁ v₂ : List Bool, v = v₁ ++ v₂ ∧ v₁.count true = a ∧ v₂.count true = b := by
  induction v generalizing a with
  | nil => simp at h; exact ⟨[], [], rfl, by simp; omega, by simp; omega⟩
  | cons x xs ih =>
    cases x
    · simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨v₁, v₂, hv, h1, h2⟩ := ih a h; exact ⟨false :: v₁, v₂, by simp [hv], by simp [h1], h2⟩
    · cases a with
      | zero => exact ⟨[], true :: xs, rfl, rfl, by simpa using h⟩
      | succ a' =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at h
        obtain ⟨v₁, v₂, hv, h1, h2⟩ := ih a' (by omega); exact ⟨true :: v₁, v₂, by simp [hv], by simp [h1], h2⟩
private lemma list_split_count_true_fin : ∀ (m : ℕ) (c : Fin (m + 1) → ℕ) (v : List Bool),
    v.count true = ∑ j : Fin (m + 1), c j →
    ∃ vs : Fin (m + 1) → List Bool, (List.ofFn vs).flatten = v ∧ ∀ j, (vs j).count true = c j
  | 0, c, v, hv => ⟨fun _ => v, by simp, fun j => by simpa [Fin.eq_zero j] using hv⟩
  | m + 1, c, v, hv => by
    rw [Fin.sum_univ_succ] at hv; obtain ⟨v₀, vR, hv_eq, h0, hR⟩ := list_split_count_true_add v (c 0) _ hv
    obtain ⟨vsR, hflatR, hcR⟩ := list_split_count_true_fin m (fun j => c j.succ) vR hR
    refine ⟨Fin.cons v₀ vsR, ?_, fun j => Fin.cases (by simpa using h0) (fun j' => by simpa using hcR j') j⟩
    rw [List.ofFn_succ, List.flatten_cons, Fin.cons_zero]; simp only [Fin.cons_succ, hflatR, hv_eq]
private lemma list_count_flatten_ofFn {m : ℕ} (vs : Fin m → List Bool) (b : Bool) :
    ((List.ofFn vs).flatten).count b = ∑ j : Fin m, (vs j).count b := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.flatten_cons, List.count_append, Fin.sum_univ_succ, ih]
private lemma list_ofFn_split_head {k : ℕ} (hk : 2 ≤ k) (ws : Fin k → List Bool) : (List.ofFn ws).flatten =
    ws ⟨0, by omega⟩ ++ (List.ofFn (fun j : Fin (k - 1) => ws ⟨j.val + 1, by omega⟩)).flatten := by
  rcases k with _ | k' <;> [omega; (rw [List.ofFn_succ, List.flatten_cons]; rfl)]

/-- Exact language characterization of the `k`-fold concatenation of `pipeWitnessDFA`. -/
theorem pipe_mem_kConcat {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i) (w : List Bool) :
    w ∈ kConcat (fun i => rs59Lang (pipeWitnessDFA hk n hn0 hnTail i)) ↔
      ∃ u v : List Bool, w = u ++ v ∧
        u.count false % n ⟨0, by omega⟩ = n ⟨0, by omega⟩ - 1 ∧ v.count true = pipeTailSum hk n := by
  rw [kConcat_iff_exists_tuple]; constructor
  · rintro ⟨ws, hmem, hw⟩
    refine ⟨ws ⟨0, by omega⟩, (List.ofFn (fun j : Fin (k - 1) => ws ⟨j.val + 1, by omega⟩)).flatten,
      hw.symm.trans (list_ofFn_split_head hk ws), (pipe_mem_head hk n hn0 hnTail _).mp (hmem ⟨0, by omega⟩), ?_⟩
    rw [list_count_flatten_ofFn]
    exact Finset.sum_congr rfl fun j _ =>
      (pipe_mem_tail hk n hn0 hnTail ⟨j.val + 1, by omega⟩ (by dsimp; omega) _).mp (hmem _)
  · rintro ⟨u, v, rfl, hu, hv⟩; let c : Fin ((k - 2) + 1) → ℕ := fun j => n ⟨j.val + 1, by omega⟩ - 2
    have hv' : v.count true = ∑ j : Fin ((k - 2) + 1), c j := by
      rw [hv, pipeTailSum]
      exact Finset.sum_equiv (finCongr (by omega : k - 1 = k - 2 + 1)) (fun _ => by simp) fun _ _ => rfl
    obtain ⟨vs, hflat, hc⟩ := list_split_count_true_fin (k - 2) c v hv'
    let ws : Fin k → List Bool := fun i => if h0 : i.val = 0 then u else vs ⟨i.val - 1, by omega⟩
    refine ⟨ws, fun i => ?_, ?_⟩
    · by_cases h0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, pipe_mem_head]; simpa [ws] using hu
      · rw [pipe_mem_tail hk n hn0 hnTail i (by omega)]
        simpa [ws, h0, c, Nat.sub_add_cancel (by omega : 1 ≤ i.val)] using hc ⟨i.val - 1, by omega⟩
    · rw [list_ofFn_split_head hk ws, show ws ⟨0, by omega⟩ = u by simp [ws]]; congr 1
      have htail : (List.ofFn (fun j : Fin (k - 1) => ws ⟨j.val + 1, by omega⟩)) = List.ofFn vs := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2; simp only [List.getElem_ofFn, ws, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [htail, hflat]
private def pipeBlock (n0 : ℕ) (b : Bool) : List Bool := if b then List.replicate n0 false ++ [true] else [true]
private def pipeBlocks (n0 : ℕ) : (m : ℕ) → (Fin m → Bool) → List Bool
  | 0, _ => []
  | m + 1, x => pipeBlock n0 (x ⟨m, Nat.lt_succ_self m⟩) ++
      pipeBlocks n0 m (fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
private def pipeWord (n0 M : ℕ) (r : Fin n0) (x : Fin M → Bool) : List Bool :=
  pipeBlocks n0 M x ++ List.replicate r.val false
private lemma pipeBlock_counts (n0 : ℕ) (b : Bool) :
    (pipeBlock n0 b).count true = 1 ∧ (pipeBlock n0 b).count false % n0 = 0 := by
  cases b <;> simp [pipeBlock, List.count_replicate]
private lemma pipeBlocks_counts (n0 : ℕ) : ∀ (m : ℕ) (x : Fin m → Bool),
    (pipeBlocks n0 m x).count true = m ∧ (pipeBlocks n0 m x).count false % n0 = 0
  | 0, _ => by simp [pipeBlocks]
  | m + 1, x => by
    obtain ⟨hbt, hbf⟩ := pipeBlock_counts n0 (x ⟨m, Nat.lt_succ_self m⟩)
    obtain ⟨hrt, hrf⟩ := pipeBlocks_counts n0 m (fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    simp only [pipeBlocks, List.count_append, hbt, hrt, Nat.add_mod, hbf, hrf, Nat.zero_add, Nat.zero_mod, and_true]
    omega
private lemma list_suffix_ends_true_nil {pre u s : List Bool}
    (h : pre ++ [true] = u ++ s) (hs : s.count true = 0) : s = [] := by
  cases s with
  | nil => rfl
  | cons a s' =>
    have hq := congrArg List.getLast? h
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a s'), List.getLast?_concat] at hq
    have hpos : 0 < (a :: s').count true := List.count_pos_iff.mpr (List.mem_of_getLast? hq.symm); omega
private lemma pipeBlock_ends_true (n0 : ℕ) (b : Bool) : ∃ pre, pipeBlock n0 b = pre ++ [true] := by
  cases b <;> [exact ⟨[], rfl⟩; exact ⟨List.replicate n0 false, rfl⟩]
private lemma pipeBlocks_suffix_zero_nil (n0 : ℕ) : ∀ (m : ℕ) (x : Fin m → Bool) (u v : List Bool),
    pipeBlocks n0 m x = u ++ v → v.count true = 0 → v = []
  | 0, _, _, v, h, _ => by simp [pipeBlocks] at h; exact h.2
  | m + 1, x, u, v, h, hv0 => by
    dsimp only [pipeBlocks] at h; rcases List.append_eq_append_iff.mp h with ⟨s, _, hR⟩ | ⟨s, hB, hv⟩
    · exact pipeBlocks_suffix_zero_nil n0 m _ s v hR hv0
    · rw [hv, List.count_append, (pipeBlocks_counts n0 m _).1] at hv0; have hm0 : m = 0 := by omega
      have hRnil : pipeBlocks n0 m (fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = [] := by subst hm0; rfl
      rw [hRnil, List.append_nil] at hv; rw [hv]
      obtain ⟨pre, hpre⟩ := pipeBlock_ends_true n0 (x ⟨m, Nat.lt_succ_self m⟩)
      exact list_suffix_ends_true_nil (hpre.symm.trans hB) (by omega)
private lemma pipeBlocks_split_iff {n0 : ℕ} (hn0 : 2 ≤ n0) :
    ∀ (m : ℕ) (x : Fin m → Bool) (t : ℕ) (_ : 1 ≤ t) (_ : t ≤ m), (∃ u v : List Bool, pipeBlocks n0 m x = u ++ v ∧
    u.count false % n0 = n0 - 1 ∧ v.count true = t) ↔ x ⟨t - 1, by omega⟩ = true
  | 0, _, _, ht1, htm => by omega
  | m + 1, x, t, ht1, htm => by
    let x' : Fin m → Bool := fun j => x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    obtain ⟨_, hbf⟩ := pipeBlock_counts n0 (x ⟨m, Nat.lt_succ_self m⟩)
    obtain ⟨hrt, _⟩ := pipeBlocks_counts n0 m x'
    by_cases htm_eq : t = m + 1
    · subst htm_eq
      rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp)]; constructor
      · rintro ⟨u, v, hsplit, hu, hv⟩; dsimp only [pipeBlocks] at hsplit
        rcases List.append_eq_append_iff.mp hsplit with ⟨s, _, hR⟩ | ⟨s, hB, hv_eq⟩
        · have : v.count true ≤ (pipeBlocks n0 m x').count true := by rw [hR, List.count_append]; omega
          omega
        · rw [hv_eq, List.count_append, hrt] at hv; cases hb : x ⟨m, Nat.lt_succ_self m⟩
          · simp only [pipeBlock, hb, Bool.false_eq_true, ↓reduceIte] at hB
            cases u with
            | nil => simp at hu; omega
            | cons a u' => cases u' with | nil => simp at hB; rw [hB.2] at hv; simp at hv | cons _ _ => simp at hB
          · rfl
      · intro hb
        refine ⟨List.replicate (n0 - 1) false, [false, true] ++ pipeBlocks n0 m x', ?_,
          by simp [Nat.mod_eq_of_lt (by omega : n0 - 1 < n0)], by simp [hrt]⟩
        dsimp only [pipeBlocks, pipeBlock]; rw [hb]; simp only [↓reduceIte]
        have hrep : List.replicate (n0 - 1) false ++ [false] = List.replicate n0 false := by
          conv_rhs => rw [show n0 = (n0 - 1) + 1 by omega, List.replicate_succ']
        rw [← List.append_assoc, show [false, true] = [false] ++ [true] from rfl, ← List.append_assoc, hrep]
    · have ih := pipeBlocks_split_iff hn0 m x' t ht1 (by omega)
      rw [show x ⟨t - 1, by omega⟩ = x' ⟨t - 1, by omega⟩ from rfl, ← ih]; constructor
      · rintro ⟨u, v, hsplit, hu, hv⟩; dsimp only [pipeBlocks] at hsplit
        rcases List.append_eq_append_iff.mp hsplit with ⟨s, hu_eq, hR⟩ | ⟨s, hB, hv_eq⟩
        · refine ⟨s, v, hR, ?_, hv⟩
          rw [hu_eq, List.count_append, Nat.add_mod, hbf, Nat.zero_add, Nat.mod_mod_of_dvd _ (dvd_refl _)] at hu
          exact hu
        · rw [hv_eq, List.count_append, hrt] at hv
          obtain ⟨pre, hpre⟩ := pipeBlock_ends_true n0 (x ⟨m, Nat.lt_succ_self m⟩)
          have hsnil := list_suffix_ends_true_nil (hpre.symm.trans hB) (by omega)
          rw [hsnil, List.append_nil] at hB; rw [← hB, hbf] at hu; omega
      · rintro ⟨u, v, hR, hu, hv⟩
        refine ⟨pipeBlock n0 (x ⟨m, Nat.lt_succ_self m⟩) ++ u, v,
          by dsimp only [pipeBlocks]; rw [hR, List.append_assoc], ?_, hv⟩
        rw [List.count_append, Nat.add_mod, hbf, Nat.zero_add, Nat.mod_mod_of_dvd _ (dvd_refl _)]; exact hu

/-- Core Myhill–Nerode lower bound `n₁ * 2^{∑_{i ≥ 2} (nᵢ - 2)} ≤ dfaSize D` for any binary DFA `D`
recognizing the `k`-fold concatenation of `pipeWitnessDFA`. -/
theorem pipeWitness_myhill_nerode_lb {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA Bool Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (pipeWitnessDFA hk n hn0 hnTail i))) :
    n ⟨0, by omega⟩ * 2 ^ pipeTailSum hk n ≤ dfaSize D := by
  let n0 := n ⟨0, by omega⟩; let M := pipeTailSum hk n
  let L := kConcat (fun i => rs59Lang (pipeWitnessDFA hk n hn0 hnTail i))
  have hcaseA : ∀ (r : Fin n0) (x : Fin M → Bool) (j : Fin M),
      pipeWord n0 M r x ++ List.replicate (M - 1 - j.val) true ∈ L ↔ x j = true := by
    intro r x j; rw [pipe_mem_kConcat hk n hn0 hnTail]
    have hsplit_eq : (∃ u v : List Bool,
          pipeWord n0 M r x ++ List.replicate (M - 1 - j.val) true = u ++ v ∧
          u.count false % n0 = n0 - 1 ∧ v.count true = M) ↔
        (∃ u v : List Bool, pipeBlocks n0 M x = u ++ v ∧
          u.count false % n0 = n0 - 1 ∧ v.count true = j.val + 1) := by
      constructor
      · rintro ⟨u, v, h, hu, hv⟩; dsimp only [pipeWord] at h; rw [List.append_assoc] at h
        rcases List.append_eq_append_iff.mp h with ⟨s, _, htail⟩ | ⟨s, hpb, hv_eq⟩
        · have hvle : v.count true ≤
              (List.replicate r.val false ++ List.replicate (M - 1 - j.val) true).count true := by
            rw [htail, List.count_append]; omega
          simp [List.count_replicate] at hvle; omega
        · refine ⟨u, s, hpb, hu, ?_⟩
          rw [hv_eq, List.count_append, List.count_append] at hv; simp [List.count_replicate] at hv; omega
      · rintro ⟨u, v, hpb, hu, hv⟩
        refine ⟨u, v ++ List.replicate r.val false ++ List.replicate (M - 1 - j.val) true,
          by dsimp only [pipeWord]; rw [hpb]; simp [List.append_assoc], hu,
          by simp [List.count_replicate, hv]; omega⟩
    rw [hsplit_eq, pipeBlocks_split_iff hn0 M x (j.val + 1) (by omega) (by omega),
      show (⟨j.val + 1 - 1, by omega⟩ : Fin M) = j from Fin.ext (by simp)]
  have hcaseB : ∀ (r₁ r₂ : Fin n0) (x : Fin M → Bool), r₁.val < r₂.val →
      let z := List.replicate (n0 - 1 - r₂.val) false ++ List.replicate M true
      (pipeWord n0 M r₂ x ++ z ∈ L) ∧ (pipeWord n0 M r₁ x ++ z ∉ L) := by
    intro r₁ r₂ x hlt; dsimp only; constructor
    · rw [pipe_mem_kConcat hk n hn0 hnTail]
      refine ⟨pipeWord n0 M r₂ x ++ List.replicate (n0 - 1 - r₂.val) false, List.replicate M true,
        by simp [List.append_assoc], ?_, by simp [M]⟩
      dsimp only [pipeWord]
      rw [List.count_append, List.count_append, Nat.add_assoc, Nat.add_mod, (pipeBlocks_counts n0 M x).2]
      simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte, Nat.zero_add,
        show r₂.val + (n0 - 1 - r₂.val) = n0 - 1 by omega, Nat.mod_mod_of_dvd _ (dvd_refl _)]
      exact Nat.mod_eq_of_lt (by dsimp [n0]; omega)
    · rw [pipe_mem_kConcat hk n hn0 hnTail]; rintro ⟨u, v, h, hu, hv⟩
      dsimp only [pipeWord] at h; rw [List.append_assoc] at h
      rcases List.append_eq_append_iff.mp h with ⟨s, hu_eq, htail⟩ | ⟨s, hpb, hv_eq⟩
      · have hs_le : s.count false ≤ r₁.val + (n0 - 1 - r₂.val) := by
          have hcf := congrArg (List.count false) htail; simp [List.count_replicate] at hcf; omega
        rw [hu_eq, List.count_append, Nat.add_mod, (pipeBlocks_counts n0 M x).2, Nat.zero_add,
          Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_eq_of_lt (by omega : s.count false < n0)] at hu; omega
      · rw [hv_eq, List.count_append, List.count_append, List.count_append] at hv
        simp [List.count_replicate] at hv
        have hsnil := pipeBlocks_suffix_zero_nil n0 M x u s hpb (by omega)
        rw [hsnil, List.append_nil] at hpb; rw [← hpb, (pipeBlocks_counts n0 M x).2] at hu; omega
  have hcard : Fintype.card (Fin n0 × (Fin M → Bool)) = n0 * 2 ^ M := by
    simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
  rw [← hcard]; refine myhill_nerode_dfa_card_lower_bound L D hD (fun p => pipeWord n0 M p.1 p.2) ?_
  rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ hne; by_cases hx : x₁ = x₂
  · subst hx
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Prod.ext (Fin.ext h) rfl)) with hlt | hgt
    · obtain ⟨h2, h1⟩ := hcaseB r₁ r₂ x₁ hlt; exact ⟨_, iff_of_false h1 (not_not.mpr h2)⟩
    · obtain ⟨h1, h2⟩ := hcaseB r₂ r₁ x₁ hgt; exact ⟨_, iff_of_true h1 h2⟩
  · have hex : ∃ j : Fin M, x₁ j ≠ x₂ j := by by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨j, hj⟩ := hex; refine ⟨List.replicate (M - 1 - j.val) true, ?_⟩
    rw [hcaseA r₁ x₁ j, hcaseA r₂ x₂ j]; cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all

/-- Ternary (`Fin 3`) pipeline witness family lifting `pipeWitnessDFA` (`0 ↦ false`, `1 ↦ true`,
`2 ↦ self-loop`) for Theorem 24. -/
def pipeWitnessFin3DFA {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    (i : Fin k) : RS59DFA (Fin (n i)) (Fin 3) where
  start := (pipeWitnessDFA hk n hn0 hnTail i).start
  step q a := match a.val with
    | 0 => (pipeWitnessDFA hk n hn0 hnTail i).step q false
    | 1 => (pipeWitnessDFA hk n hn0 hnTail i).step q true
    | _ => q
  accept := (pipeWitnessDFA hk n hn0 hnTail i).accept

/-- Core Myhill–Nerode lower bound `n₁ * 2^{∑_{i ≥ 2} (nᵢ - 2)} ≤ dfaSize D` for any ternary
(`Fin 3`) DFA `D` recognizing the `k`-fold concatenation of `pipeWitnessFin3DFA`. -/
theorem pipeWitnessFin3_myhill_nerode_lb {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn0 : 2 ≤ n ⟨0, by omega⟩) (hnTail : ∀ i : Fin k, 0 < i.val → 2 ≤ n i)
    {Q' : Type} [Fintype Q'] (D : DFA (Fin 3) Q')
    (hD : D.accepts = kConcat (fun i => rs59Lang (pipeWitnessFin3DFA hk n hn0 hnTail i))) :
    n ⟨0, by omega⟩ * 2 ^ pipeTailSum hk n ≤ dfaSize D := by
  let emb : Bool → Fin 3 := fun b => if b then 1 else 0
  let D' : DFA Bool Q' := ⟨fun q b => D.step q (emb b), D.start, D.accept⟩
  have hD'_eval : ∀ (q : Q') (w : List Bool), D'.evalFrom q w = D.evalFrom q (w.map emb) := by
    intro q w; induction w generalizing q with | nil => rfl | cons b w ih => exact ih _
  have hcomp_eval : ∀ (i : Fin k) (q : Fin (n i)) (w : List Bool),
      (pipeWitnessFin3DFA hk n hn0 hnTail i).evalFrom q (w.map emb) =
        (pipeWitnessDFA hk n hn0 hnTail i).evalFrom q w := by
    intro i q w; induction w generalizing q with | nil => rfl | cons b w ih => cases b <;> exact ih _
  have hD'_acc : D'.accepts = kConcat (fun i => rs59Lang (pipeWitnessDFA hk n hn0 hnTail i)) := by
    ext w
    have hmem : w ∈ D'.accepts ↔ w.map emb ∈ D.accepts := by
      change D'.evalFrom D'.start w ∈ D'.accept ↔ D.evalFrom D.start (w.map emb) ∈ D.accept; rw [hD'_eval]
    rw [hmem, hD, kConcat_iff_exists_tuple, kConcat_iff_exists_tuple]; constructor
    · rintro ⟨ws, hacc, hflat⟩; have hemb_inj : Function.Injective emb := by decide
      have hpre : ∀ (u : List (Fin 3)), (∀ a ∈ u, a = 0 ∨ a = 1) → ∃ u' : List Bool, u'.map emb = u := by
        intro u hu; induction u with
        | nil => exact ⟨[], rfl⟩
        | cons a u ih =>
          obtain ⟨u', hu'⟩ := ih (fun x hx => hu x (List.mem_cons_of_mem a hx))
          rcases hu a List.mem_cons_self with rfl | rfl
          · exact ⟨false :: u', by simp [emb, hu']⟩
          · exact ⟨true :: u', by simp [emb, hu']⟩
      have hall01 : ∀ (i : Fin k), ∀ a ∈ ws i, a = 0 ∨ a = 1 := by
        intro i a ha
        have hm : a ∈ w.map emb := by rw [← hflat, List.mem_flatten]; exact ⟨ws i, List.mem_ofFn.mpr ⟨i, rfl⟩, ha⟩
        rcases List.mem_map.mp hm with ⟨b, _, rfl⟩; cases b <;> [left; right] <;> rfl
      choose ws' hws' using fun i => hpre (ws i) (hall01 i); refine ⟨ws', fun i => ?_, ?_⟩
      · have hi := hacc i; rw [mem_rs59Lang] at hi ⊢; unfold RS59DFA.accepts RS59DFA.eval at hi ⊢
        rw [← hws' i, hcomp_eval] at hi; exact hi
      · apply List.map_injective_iff.mpr hemb_inj; rw [List.map_flatten, List.map_ofFn]
        have heq : (List.map emb ∘ ws') = ws := funext hws'; rw [heq]; exact hflat
    · rintro ⟨ws, hacc, hflat⟩
      refine ⟨fun i => (ws i).map emb, fun i => ?_, by rw [← hflat, List.map_flatten, List.map_ofFn]; rfl⟩
      have hi := hacc i; rw [mem_rs59Lang] at hi ⊢; unfold RS59DFA.accepts RS59DFA.eval at hi ⊢
      rw [hcomp_eval]; exact hi
  exact pipeWitness_myhill_nerode_lb hk n hn0 hnTail D' hD'_acc



