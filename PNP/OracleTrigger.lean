import Std

/-!
# Bounded Proof-Trigger Oracle and Finite Query-Tree Adversary (`PNP.OracleTrigger`)

This file contains two self-contained, extensional building blocks for
diagonalizing oracle constructions:

1. **`PNP.OracleTrigger` — Bounded least-trigger oracle switching:**
   - `firstTrigger test bound` performs an executable bounded search over
     `0 .. bound` returning the least `p` with `test p = true`.
   - `triggeredOracle length baseline family test y` evaluates `family p y`
     when `firstTrigger test (length y) = some p`, and falls back to
     `baseline y` otherwise.
   - `least_trigger_eq_family`: if `family p` agrees with `baseline` on all
     inputs with `length y < p`, then the global least trigger `p` makes
     `triggeredOracle` equal `family p` on *all* inputs (including inputs too
     short for the bounded search to see `p`).
   - `no_certificate_of_first_refutation`: isolates the abstract consistency
     step eliminating any trigger `p` whenever the least trigger implies both
     `claim p` and `neg (claim p)`.

2. **`PNP.OracleQueries` — Finite query-tree adversary:**
   - `QueryTree`, `answer`, `queries`, and `insertBit` model a finite
     deterministic oracle interaction and single-bit positive insertion.
   - `finite_oracle_adversary`: if all strings in a duplicate-free candidate
     list start `false` and `tree` makes fewer queries than `candidates.length`,
     then either `A` itself or a single insertion `insertBit A x` makes
     `answer tree` disagree with `candidates.any`.

**Scope boundary:** All theorems here are purely extensional. This file does
not prove a PA fixed-point theorem, internal representability, machine-to-tree
compilation, or any complexity-class collapse.
-/

namespace PNP.OracleTrigger

/-- Executable bounded search over `0, 1, ..., bound`, returning the least
`p ≤ bound` with `test p = true`, or `none` if all fail. -/
def firstTrigger (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | n + 1 =>
      match firstTrigger test n with
      | some p => some p
      | none => if test (n + 1) then some (n + 1) else none

/-- `firstTrigger test bound` returns `none` if and only if `test p = false`
for every `p ≤ bound`. -/
theorem firstTrigger_none_iff (test : Nat → Bool) (bound : Nat) :
    firstTrigger test bound = none ↔ ∀ p, p ≤ bound → test p = false := by
  induction bound with
  | zero =>
      cases h : test 0 <;> simp [firstTrigger, h]
  | succ n ih =>
      cases hs : firstTrigger test n with
      | none =>
          have hn := ih.mp hs
          cases ht : test (n + 1)
          · constructor
            · intro _ p hp
              by_cases hp' : p ≤ n
              · exact hn p hp'
              · have : p = n + 1 := by omega
                simpa [this] using ht
            · intro _
              simp [firstTrigger, hs, ht]
          · constructor
            · simp [firstTrigger, hs, ht]
            · intro hall
              have := hall (n + 1) (Nat.le_refl _)
              simp [ht] at this
      | some p =>
          constructor
          · simp [firstTrigger, hs]
          · intro hall
            have hn : firstTrigger test n = none :=
              ih.mpr (fun q hq => hall q (by omega))
            simp [hs] at hn

/-- Specification of a successful search: `firstTrigger test bound = some p`
implies `p ≤ bound`, `test p = true`, and `test q = false` for all `q < p`. -/
theorem firstTrigger_some_spec (test : Nat → Bool) (bound p : Nat)
    (h : firstTrigger test bound = some p) :
    p ≤ bound ∧ test p = true ∧ ∀ q, q < p → test q = false := by
  induction bound with
  | zero =>
      cases ht : test 0
      · simp [firstTrigger, ht] at h
      · have hp : p = 0 := by simpa [firstTrigger, ht] using h.symm
        subst p
        exact ⟨Nat.le_refl _, ht, by intro q hq; omega⟩
  | succ n ih =>
      cases hs : firstTrigger test n with
      | some q =>
          have hp : q = p := by simpa [firstTrigger, hs] using h
          subst q
          obtain ⟨hle, htrue, hbefore⟩ := ih hs
          exact ⟨by omega, htrue, hbefore⟩
      | none =>
          cases ht : test (n + 1)
          · simp [firstTrigger, hs, ht] at h
          · have hp : p = n + 1 := by simpa [firstTrigger, hs, ht] using h.symm
            subst p
            exact ⟨Nat.le_refl _, ht, fun q hq =>
              (firstTrigger_none_iff test n).mp hs q (by omega)⟩

/-- Completeness for a least match: if `p ≤ bound` is the least index where
`test` returns `true`, then `firstTrigger test bound = some p`. -/
theorem firstTrigger_eq_some (test : Nat → Bool) (bound p : Nat)
    (hle : p ≤ bound) (htrue : test p = true)
    (hbefore : ∀ q, q < p → test q = false) :
    firstTrigger test bound = some p := by
  cases hs : firstTrigger test bound with
  | none =>
      have := (firstTrigger_none_iff test bound).mp hs p hle
      simp [htrue] at this
  | some q =>
      obtain ⟨_, hq, hqbefore⟩ := firstTrigger_some_spec test bound q hs
      have hpq : p = q := by
        by_cases hpq : p < q
        · have := hqbefore p hpq
          simp [htrue] at this
        · by_cases hqp : q < p
          · have := hbefore q hqp
            simp [hq] at this
          · omega
      simp [hpq]

/-- Bounded-trigger oracle switching: searches `0 .. length y` for the least
index passing `test`, delegating to `family p y` on a hit and to `baseline y`
otherwise. -/
def triggeredOracle {α : Type} (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool) (y : α) : Bool :=
  match firstTrigger test (length y) with
  | none => baseline y
  | some p => family p y

/-- If `test` never returns `true`, then `triggeredOracle` equals `baseline`
everywhere. -/
theorem no_trigger_eq_baseline {α : Type}
    (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool)
    (h : ∀ p, test p = false) :
    triggeredOracle length baseline family test = baseline := by
  funext y
  have hs : firstTrigger test (length y) = none :=
    (firstTrigger_none_iff test (length y)).mpr (fun p _ => h p)
  simp [triggeredOracle, hs]

/-- Prefix-agreement gluing lemma: if `p` is the global least trigger and
`family p` agrees with `baseline` on all inputs with `length y < p`, then
`triggeredOracle` equals `family p` on every input `y`. -/
theorem least_trigger_eq_family {α : Type}
    (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool)
    (prefixAgreement : ∀ p y, length y < p → family p y = baseline y)
    (p : Nat) (htrue : test p = true)
    (hbefore : ∀ q, q < p → test q = false) :
    triggeredOracle length baseline family test = family p := by
  funext y
  by_cases hle : p ≤ length y
  · have hs := firstTrigger_eq_some test (length y) p hle htrue hbefore
    simp [triggeredOracle, hs]
  · have hshort : length y < p := by omega
    have hs : firstTrigger test (length y) = none :=
      (firstTrigger_none_iff test (length y)).mpr
        (fun q hq => hbefore q (by omega))
    simp [triggeredOracle, hs, prefixAgreement p y hshort]

/-- Least-counterexample principle for a decidable predicate `test : Nat → Bool`:
if no least trigger can exist, then `test p = false` for all `p`. -/
theorem no_trigger_of_first_impossible (test : Nat → Bool)
    (impossible : ∀ p, test p = true →
      (∀ q, q < p → test q = false) → False) :
    ∀ p, test p = false := by
  intro p
  cases ht : test p
  · rfl
  · cases hs : firstTrigger test p with
    | none =>
        have := (firstTrigger_none_iff test p).mp hs p (Nat.le_refl _)
        simp [ht] at this
    | some q =>
        obtain ⟨_, hq, hbefore⟩ := firstTrigger_some_spec test p q hs
        exact False.elim (impossible q hq hbefore)

/-- Abstract metatheoretic consistency step: if `Provable` is consistent,
every trigger `p` yields `Provable (claim p)` (`accepted`), and every *least*
trigger yields `Provable (neg (claim p))` (`defeated`), then no `p` triggers.
No inference from truth to provability is used; `defeated` is kept explicit. -/
theorem no_certificate_of_first_refutation
    {Sentence : Type} (Provable : Sentence → Prop) (neg : Sentence → Sentence)
    (test : Nat → Bool) (claim : Nat → Sentence)
    (consistent : ∀ s, Provable s → Provable (neg s) → False)
    (accepted : ∀ p, test p = true → Provable (claim p))
    (defeated : ∀ p, test p = true →
      (∀ q, q < p → test q = false) → Provable (neg (claim p))) :
    ∀ p, test p = false := by
  apply no_trigger_of_first_impossible test
  intro p hp hbefore
  exact consistent (claim p) (accepted p hp) (defeated p hp hbefore)

end PNP.OracleTrigger

namespace PNP.OracleQueries

/-- A finite deterministic oracle decision tree over query type `α`. Machine-
to-tree unrolling is supplied separately in `PNP.OracleFuel`. -/
inductive QueryTree (α : Type) where
  -- Terminate immediately with Boolean output.
  | halt : Bool → QueryTree α
  -- Query `q : α` and branch to the subtree selected by the oracle's reply.
  | query : α → (Bool → QueryTree α) → QueryTree α

/-- Evaluates a `QueryTree` along the path determined by `oracle`. -/
def answer {α : Type} : QueryTree α → (α → Bool) → Bool
  | .halt b, _ => b
  | .query q next, oracle => answer (next (oracle q)) oracle

/-- Lists the exact sequence of queries visited by `tree` when run with `oracle`. -/
def queries {α : Type} : QueryTree α → (α → Bool) → List α
  | .halt _, _ => []
  | .query q next, oracle => q :: queries (next (oracle q)) oracle

/-- If oracles `A` and `B` agree on every query visited by `tree` under `A`,
then `tree` returns the same Boolean answer under `B` and `A`. -/
theorem answer_eq_of_agree {α : Type} (tree : QueryTree α) (A B : α → Bool)
    (agree : ∀ q, q ∈ queries tree A → B q = A q) :
    answer tree B = answer tree A := by
  induction tree with
  | halt b => rfl
  | query q next ih =>
      have hq : B q = A q := agree q (by simp [queries])
      simp only [answer, hq]
      apply ih (A q)
      intro r hr
      exact agree r (by simp [queries, hr])

/-- Pointwise single-bit positive update setting `x` to `true` while leaving
all other oracle entries unchanged. -/
def insertBit {α : Type} [DecidableEq α] (A : α → Bool) (x : α) : α → Bool :=
  fun y => if y = x then true else A y

/-- Inserting a bit at an unqueried point `x ∉ queries tree A` does not change
`answer tree`. -/
theorem unqueried_insert_preserves_answer {α : Type} [DecidableEq α]
    (tree : QueryTree α) (A : α → Bool) (x : α)
    (unqueried : x ∉ queries tree A) :
    answer tree (insertBit A x) = answer tree A := by
  apply answer_eq_of_agree tree A (insertBit A x)
  intro q hq
  have hne : q ≠ x := by
    intro heq
    subst q
    exact unqueried hq
  simp [insertBit, hne]

/-- Pigeonhole lemma: if `candidates` is duplicate-free and strictly longer
than `asked`, then some element of `candidates` does not appear in `asked`. -/
theorem exists_unqueried {α : Type} (candidates asked : List α)
    (distinct : candidates.Nodup) (few : asked.length < candidates.length) :
    ∃ x, x ∈ candidates ∧ x ∉ asked := by
  classical
  apply Classical.byContradiction
  intro h
  have hsub : candidates ⊆ asked := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact h ⟨x, hx, hn⟩
  have := distinct.length_le_of_subset hsub
  omega

/-- Finite single-bit query-tree adversary: if `candidates` is duplicate-free,
initially all `false` under `A`, and strictly larger than `(queries tree A).length`,
then either `B = A` or `B = insertBit A x` for some `x ∈ candidates` makes
`answer tree B` disagree with `candidates.any B`.

Does not by itself establish uniformity, primitive recursiveness, or any
PA-internal formalization. -/
theorem finite_oracle_adversary {α : Type} [DecidableEq α]
    (tree : QueryTree α) (A : α → Bool) (candidates : List α)
    (distinct : candidates.Nodup)
    (empty : ∀ x, x ∈ candidates → A x = false)
    (few : (queries tree A).length < candidates.length) :
    ∃ B : α → Bool,
      (B = A ∨ ∃ x, x ∈ candidates ∧ B = insertBit A x) ∧
      answer tree B ≠ candidates.any B := by
  cases ha : answer tree A with
  | false =>
      obtain ⟨x, hx, hnot⟩ := exists_unqueried candidates (queries tree A) distinct few
      refine ⟨insertBit A x, Or.inr ⟨x, hx, rfl⟩, ?_⟩
      have hanswer := unqueried_insert_preserves_answer tree A x hnot
      have hany : candidates.any (insertBit A x) = true :=
        List.any_eq_true.mpr ⟨x, hx, by simp [insertBit]⟩
      simp [hanswer, ha, hany]
  | true =>
      refine ⟨A, Or.inl rfl, ?_⟩
      have hany : candidates.any A = false := by
        apply List.any_eq_false.mpr
        intro x hx
        simp [empty x hx]
      simp [ha, hany]

end PNP.OracleQueries
