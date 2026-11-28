import Std

/-!
# The bounded proof-trigger construction

This file proves the ordinary, extensional part of the oracle sketch.  The
search is actual executable bounded search.  No theorem here asserts a PA
fixed-point theorem, PA representability, or any complexity-class collapse.
-/

namespace PNP.OracleTrigger

/-- Search all codes from zero through `bound`, returning the least match. -/
def firstTrigger (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | n + 1 =>
      match firstTrigger test n with
      | some p => some p
      | none => if test (n + 1) then some (n + 1) else none

/-- The empty result certifies that every code inside the bound failed. -/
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

/-- A successful bounded search records a match and all earlier failures. -/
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

/-- A least match is found by every sufficiently large bound. -/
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

/-- The membership algorithm from the sketch, parameterized by its finite test. -/
def triggeredOracle {α : Type} (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool) (y : α) : Bool :=
  match firstTrigger test (length y) with
  | none => baseline y
  | some p => family p y

theorem no_trigger_eq_baseline {α : Type}
    (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool)
    (h : ∀ p, test p = false) :
    triggeredOracle length baseline family test = baseline := by
  funext y
  have hs : firstTrigger test (length y) = none :=
    (firstTrigger_none_iff test (length y)).mpr (fun p _ => h p)
  simp [triggeredOracle, hs]

/-- The key prefix argument: a global first trigger determines the whole oracle,
including inputs too short for the bounded search to see that trigger. -/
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

/-- Minimal-counterexample reasoning requires no unbounded search program. -/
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

/-- The metatheoretic consistency step, isolated from its missing PA-specific
implementation. `accepted` must say a successful syntactic proof check proves
the decoded claim. `defeated` is the substantial first-proof diagonalization
obligation; it is deliberately a visible hypothesis, not an asserted theorem.

No inference from standard truth to formal provability is used here. -/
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

/-- A finite deterministic oracle interaction. A machine's bounded run can be
unrolled into such a tree; that machine-to-tree compilation is not supplied here. -/
inductive QueryTree (α : Type) where
  | halt : Bool → QueryTree α
  | query : α → (Bool → QueryTree α) → QueryTree α

def answer {α : Type} : QueryTree α → (α → Bool) → Bool
  | .halt b, _ => b
  | .query q next, oracle => answer (next (oracle q)) oracle

def queries {α : Type} : QueryTree α → (α → Bool) → List α
  | .halt _, _ => []
  | .query q next, oracle => q :: queries (next (oracle q)) oracle

/-- Agreement on the queries actually asked suffices for identical answers. -/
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

def insertBit {α : Type} [DecidableEq α] (A : α → Bool) (x : α) : α → Bool :=
  fun y => if y = x then true else A y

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

/-- Fewer queries than distinct candidate strings leaves an unqueried string. -/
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

/-- The finite adversary at the center of the oracle construction. If all
candidate bits start false and fewer than all candidates are queried, either
the baseline oracle already causes an incorrect answer about existence of a
true candidate bit, or inserting one candidate bit does.

This is a real oracle-interaction theorem, but it does not assert the uniform
primitive-recursive family, exponential runtime bound, or PA-internal proof
needed by the full source claim. -/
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
