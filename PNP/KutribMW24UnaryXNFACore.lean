/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unary Exclusive Nondeterministic Finite Automata Core (Kutrib–Malcher–Wendlandt 2024)

This module develops the foundational model, path-counting semantics, Frobenius arithmetic
progression lemma, strongly connected component decomposition, and repaired Chrobak normal form
for unary exclusive nondeterministic finite automata (XNFA) from Sections 2–3 of:
- Martin Kutrib, Andreas Malcher, and Matthias Wendlandt,
  *Complexity of Unary Exclusive Nondeterministic Finite Automata*,
  NCMA 2024, EPTCS 407, pp. 136–149 (`doi:10.4204/EPTCS.407.10`, `arXiv:2409.06967`).

## Main Contents

1. **Unary Automata & Path Counting (`Section 1`):**
   Defines `UnaryXNFA Q`, exact path counts `pathCount` / `acceptPathCount`, XNFA acceptance
   (`acceptPathCount k = 1`), NFA acceptance (`0 < acceptPathCount k`), and `UnaryDFA Q`
   embedding into `UnaryXNFA Q`.
2. **Walk Lists, Edge Multisets, and Counting Bijection (`Section 2`):**
   Establishes the exact bijection between valid accepting walks of edge length `k` and
   `acceptPathCount k`, together with cycle-splicing edge-count additivity.
3. **Frobenius Arithmetic Progression Threshold (`Section 3`, Lemma 1):**
   Proves inline that for any nonempty finite set `S` of positive integers bounded by `n` with
   `d = S.gcd id`, every `z > (n - 1) * n` (hence every `z > n^2`) is a non-negative integer
   linear combination of `S` iff `d ∣ z`.
4. **SCC Decomposition, Cycle Peeling, and Inline Hamiltonian Walks (`Section 4`):**
   Formalizes SCC-sequence skeletons, cycle peeling to simple paths, and an inline proof of
   the `|S|^2` closed Hamiltonian walk bound inside any strongly connected component `S`.
5. **Chrobak Normal Form (`Section 5`, Repaired Lemma 2 & Unary NFA Normal Form):**
   Formalizes `ChrobakNormalFormXNFA` and constructs:
   - For any `n`-state unary XNFA (`n ≥ 1`), an equivalent XNFA in Chrobak normal form with
     tail length `n^3 + 1`, cycle-length sum at most `2 * n`, total states at most
     `n^3 + 2 * n + 2`, and cycle lengths given by per-SCC GCDs (`[KMW24-E1]`, avoiding
     predecessor-doubling failures, Case-2 multiplicity collisions, and subset-GCD blowups).
   - For any `k`-state unary NFA (`k ≥ 1`), an equivalent NFA in Chrobak normal form with tail
     length `2 * k^2` and cycle-length sum at most `k`.
-/

set_option autoImplicit false

namespace PNP.KutribMW24UnaryXNFACore

/-! ## Section 1: Unary Automata and Accepting Path Counts -/

/-- A unary exclusive nondeterministic finite automaton (XNFA) over state type `Q`.
On input `a^k`, acceptance holds iff `acceptPathCount k = 1`; interpreted as a unary NFA,
acceptance holds iff `0 < acceptPathCount k`. -/
structure UnaryXNFA (Q : Type) where
  -- Initial state.
  start : Q
  -- Nondeterministic unary transition predicate `q --a--> q'`.
  step : Q → Q → Bool
  -- Accepting-state predicate.
  accept : Q → Bool

namespace UnaryXNFA

variable {Q : Type}

/-- Number of complete `k`-step paths in `M` starting at `q` and ending at `q'`. -/
def pathCount [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q) : ℕ → Q → ℕ
  | 0, q' => if q = q' then 1 else 0
  | k + 1, q' => ∑ r : Q, if M.step q r then M.pathCount r k q' else 0

/-- Total number of accepting `k`-step paths in `M` starting at state `q`. -/
def acceptPathCountFrom [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q) (k : ℕ) : ℕ :=
  ∑ q' : Q, if M.accept q' then M.pathCount q k q' else 0

/-- Total number of accepting `k`-step paths in `M` from `M.start`. -/
def acceptPathCount [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) : ℕ :=
  M.acceptPathCountFrom M.start k

/-- Executable XNFA acceptance predicate on length `k`: exactly one accepting path. -/
def acceptsLen [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) : Bool :=
  decide (M.acceptPathCount k = 1)

/-- Executable NFA acceptance predicate on length `k`: at least one accepting path. -/
def nfaAcceptsLen [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) : Bool :=
  decide (0 < M.acceptPathCount k)

/-- `pathCount` at length `0` is the Kronecker delta `if q = q' then 1 else 0`. -/
@[simp] theorem pathCount_zero [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q q' : Q) :
    M.pathCount q 0 q' = if q = q' then 1 else 0 := rfl

/-- `pathCount` at length `k + 1` unfolds by summing over the first successor state. -/
@[simp] theorem pathCount_succ [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q)
    (k : ℕ) (q' : Q) :
    M.pathCount q (k + 1) q' = ∑ r : Q, if M.step q r then M.pathCount r k q' else 0 := rfl

/-- `pathCount` satisfies Chapman–Kolmogorov decomposition along `u + v`. -/
theorem pathCount_add [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q)
    (u v : ℕ) (q' : Q) :
    M.pathCount q (u + v) q' = ∑ r : Q, M.pathCount q u r * M.pathCount r v q' := by
  induction u generalizing q with
  | zero =>
      simp only [Nat.zero_add, pathCount_zero]
      rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hq
        exact False.elim (hq (Finset.mem_univ q))
  | succ u ih =>
      rw [Nat.succ_add, pathCount_succ]
      simp_rw [ih]
      calc
        ∑ r : Q, (if M.step q r = true then ∑ s : Q, M.pathCount r u s * M.pathCount s v q'
          else 0)
            = ∑ r : Q, ∑ s : Q,
                (if M.step q r = true then M.pathCount r u s else 0) * M.pathCount s v q' := by
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : M.step q r = true
              · simp [hr]
              · simp [hr]
        _ = ∑ s : Q, ∑ r : Q,
              (if M.step q r = true then M.pathCount r u s else 0) * M.pathCount s v q' :=
              Finset.sum_comm
        _ = ∑ s : Q, (∑ r : Q, if M.step q r = true then M.pathCount r u s else 0) *
              M.pathCount s v q' := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [← Finset.sum_mul]

/-- Right-stepping recurrence for `pathCount` at `k + 1` in terms of incoming transitions. -/
theorem pathCount_succ_right [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q)
    (k : ℕ) (q' : Q) :
    M.pathCount q (k + 1) q' =
      ∑ r : Q, if M.step r q' then M.pathCount q k r else 0 := by
  rw [pathCount_add M q k 1 q']
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : M.pathCount r 1 q' = if M.step r q' = true then 1 else 0 := by
    rw [pathCount_succ, Finset.sum_eq_single q']
    · by_cases hr : M.step r q' = true <;> simp [hr]
    · intro s _ hs
      by_cases hrs : M.step r s = true
      · simp [hrs]
        exact hs
      · simp [hrs]
    · intro hq
      exact False.elim (hq (Finset.mem_univ q'))
  rw [h1]
  by_cases hr : M.step r q' = true <;> simp [hr]

/-- One-step recurrence for `acceptPathCountFrom` at `k + 1`. -/
theorem acceptPathCountFrom_succ [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q)
    (k : ℕ) :
    M.acceptPathCountFrom q (k + 1) =
      ∑ r : Q, if M.step q r then M.acceptPathCountFrom r k else 0 := by
  unfold acceptPathCountFrom
  simp_rw [pathCount_succ]
  calc
    ∑ q' : Q, (if M.accept q' = true then
        ∑ r : Q, (if M.step q r = true then M.pathCount r k q' else 0) else 0)
        = ∑ q' : Q, ∑ r : Q,
            if M.step q r = true then (if M.accept q' = true then M.pathCount r k q' else 0)
            else 0 := by
          refine Finset.sum_congr rfl fun q' _ => ?_
          by_cases hacc : M.accept q' = true
          · simp [hacc]
          · simp [hacc]
    _ = ∑ r : Q, ∑ q' : Q,
          if M.step q r = true then (if M.accept q' = true then M.pathCount r k q' else 0)
          else 0 := Finset.sum_comm
    _ = ∑ r : Q, if M.step q r = true then
          ∑ q' : Q, (if M.accept q' = true then M.pathCount r k q' else 0) else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hr : M.step q r = true <;> simp [hr]

end UnaryXNFA

/-- A unary deterministic finite automaton (DFA) over state type `Q`. -/
structure UnaryDFA (Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → Q
  -- Accepting-state predicate.
  accept : Q → Bool

namespace UnaryDFA

variable {Q : Type}

/-- Runs deterministic automaton `D` for `k` steps starting from `q`. -/
def evalFrom (D : UnaryDFA Q) (q : Q) : ℕ → Q
  | 0 => q
  | k + 1 => D.evalFrom (D.step q) k

/-- Runs deterministic automaton `D` for `k` steps from `D.start`. -/
def eval (D : UnaryDFA Q) (k : ℕ) : Q :=
  D.evalFrom D.start k

/-- Executable acceptance decision of `D` on `a^k`. -/
def acceptsLen (D : UnaryDFA Q) (k : ℕ) : Bool :=
  D.accept (D.eval k)

/-- `evalFrom` distributes over addition of input lengths. -/
theorem evalFrom_add (D : UnaryDFA Q) (q : Q) (u v : ℕ) :
    D.evalFrom q (u + v) = D.evalFrom (D.evalFrom q u) v := by
  induction u generalizing q with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ u ih =>
      rw [Nat.succ_add]
      exact ih (D.step q)

/-- Embeds a `UnaryDFA Q` into an equivalent `UnaryXNFA Q`. -/
def toUnaryXNFA [DecidableEq Q] (D : UnaryDFA Q) : UnaryXNFA Q where
  start := D.start
  step := fun q q' => decide (D.step q = q')
  accept := D.accept

/-- `D.toUnaryXNFA` has a unique path from `q` of length `k`, ending at `D.evalFrom q k`. -/
theorem toUnaryXNFA_pathCount [Fintype Q] [DecidableEq Q] (D : UnaryDFA Q)
    (q : Q) (k : ℕ) (q' : Q) :
    D.toUnaryXNFA.pathCount q k q' = if D.evalFrom q k = q' then 1 else 0 := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      rw [UnaryXNFA.pathCount_succ, evalFrom]
      rw [Finset.sum_eq_single (D.step q)]
      · simp only [toUnaryXNFA, decide_true, ↓reduceIte]
        exact ih (D.step q)
      · intro r _ hr
        simp [toUnaryXNFA, Ne.symm hr]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))

/-- `D.toUnaryXNFA` has accepting path count `1` if `D` accepts `k`, and `0` otherwise. -/
theorem toUnaryXNFA_acceptPathCount [Fintype Q] [DecidableEq Q] (D : UnaryDFA Q) (k : ℕ) :
    D.toUnaryXNFA.acceptPathCount k = if D.accept (D.eval k) then 1 else 0 := by
  unfold UnaryXNFA.acceptPathCount UnaryXNFA.acceptPathCountFrom
  rw [Finset.sum_eq_single (D.eval k)]
  · change (if D.accept (D.eval k) = true then
      D.toUnaryXNFA.pathCount D.start k (D.eval k) else 0) = _
    rw [toUnaryXNFA_pathCount]
    simp [eval]
    rfl
  · intro q' _ hne
    change (if D.accept q' = true then
      D.toUnaryXNFA.pathCount D.start k q' else 0) = 0
    rw [toUnaryXNFA_pathCount]
    have hne' : D.evalFrom D.start k ≠ q' := fun h => hne h.symm
    simp [hne']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- `D.toUnaryXNFA` accepts `k` (both as XNFA and as NFA) iff `D.acceptsLen k = true`. -/
theorem toUnaryXNFA_acceptsLen [Fintype Q] [DecidableEq Q] (D : UnaryDFA Q) (k : ℕ) :
    D.toUnaryXNFA.acceptsLen k = D.acceptsLen k ∧
      D.toUnaryXNFA.nfaAcceptsLen k = D.acceptsLen k := by
  unfold UnaryXNFA.acceptsLen UnaryXNFA.nfaAcceptsLen acceptsLen
  rw [toUnaryXNFA_acceptPathCount]
  cases D.accept (D.eval k) <;> decide

end UnaryDFA

/-! ## Section 2: Walk Lists, Edge Multisets, and Counting Bijection -/

namespace UnaryXNFA

variable {Q : Type}

/-- A non-empty vertex list `p` is a valid walk in `M` iff consecutive vertices are joined by
transitions of `M`. -/
def IsWalkList (M : UnaryXNFA Q) : List Q → Prop
  | [] => False
  | [_] => True
  | q₁ :: q₂ :: rest => M.step q₁ q₂ = true ∧ M.IsWalkList (q₂ :: rest)

/-- `IsWalkList M p` is decidable. -/
instance decidableIsWalkList (M : UnaryXNFA Q) : DecidablePred M.IsWalkList
  | [] => isFalse id
  | [_] => isTrue trivial
  | q₁ :: q₂ :: rest =>
      @instDecidableAnd _ _ (inferInstanceAs (Decidable (M.step q₁ q₂ = true)))
        (M.decidableIsWalkList (q₂ :: rest))

/-- A list `p` is an accepting walk in `M` iff it is a valid walk starting at `M.start` and
ending at an accepting state. -/
def IsAcceptingWalkList (M : UnaryXNFA Q) (p : List Q) : Prop :=
  M.IsWalkList p ∧ p.head? = some M.start ∧ ∃ q', p.getLast? = some q' ∧ M.accept q' = true

/-- Edge length of a non-empty walk list (`p.length - 1`). -/
def edgeLen (p : List Q) : ℕ :=
  p.length - 1

/-- Directed edge list `(q_i, q_{i+1})` traversed along `p`. -/
def edgesOf : List Q → List (Q × Q)
  | [] => []
  | [_] => []
  | q₁ :: q₂ :: rest => (q₁, q₂) :: edgesOf (q₂ :: rest)

/-- Number of times directed edge `e` is traversed along `p`. -/
def edgeCount [DecidableEq Q] (p : List Q) (e : Q × Q) : ℕ :=
  (edgesOf p).count e

/-- Any valid walk is non-empty (`1 ≤ p.length`). -/
theorem IsWalkList.length_pos {M : UnaryXNFA Q} {p : List Q} (hp : M.IsWalkList p) :
    0 < p.length := by
  cases p with
  | nil => exact False.elim hp
  | cons _ _ => exact Nat.succ_pos _

/-- Concatenating two valid walks sharing a join vertex `v` yields a valid walk. -/
theorem IsWalkList.append_mid {M : UnaryXNFA Q} {p₁ p₂ : List Q} {v : Q}
    (h₁ : M.IsWalkList (p₁ ++ [v])) (h₂ : M.IsWalkList (v :: p₂)) :
    M.IsWalkList (p₁ ++ v :: p₂) := by
  induction p₁ with
  | nil => exact h₂
  | cons a p₁ ih =>
      cases p₁ with
      | nil =>
          simp only [List.singleton_append] at h₁ ⊢
          exact ⟨h₁.1, h₂⟩
      | cons b p₁' =>
          simp only [List.cons_append] at h₁ ⊢
          exact ⟨h₁.1, ih h₁.2⟩

/-- Splitting a valid walk at an interior join vertex yields valid prefix and suffix walks. -/
theorem IsWalkList.split_mid {M : UnaryXNFA Q} {p₁ p₂ : List Q} {v : Q}
    (h : M.IsWalkList (p₁ ++ v :: p₂)) :
    M.IsWalkList (p₁ ++ [v]) ∧ M.IsWalkList (v :: p₂) := by
  induction p₁ with
  | nil => exact ⟨trivial, h⟩
  | cons a p₁ ih =>
      cases p₁ with
      | nil =>
          simp only [List.singleton_append] at h ⊢
          exact ⟨⟨h.1, trivial⟩, h.2⟩
      | cons b p₁' =>
          simp only [List.cons_append] at h ⊢
          have hs := ih h.2
          exact ⟨⟨h.1, hs.1⟩, hs.2⟩

/-- `edgesOf` decomposes additively at a shared midpoint vertex `v`. -/
theorem edgesOf_append_mid {p₁ p₂ : List Q} {v : Q} :
    edgesOf (p₁ ++ v :: p₂) = edgesOf (p₁ ++ [v]) ++ edgesOf (v :: p₂) := by
  induction p₁ with
  | nil => rfl
  | cons a p₁ ih =>
      cases p₁ with
      | nil => rfl
      | cons b p₁' =>
          simp only [List.cons_append, edgesOf]
          rw [← List.cons_append, ih]
          rfl

/-- Directed edge count of splicing a closed walk `v :: mid ++ [v]` into `p₁ ++ v :: p₂`. -/
theorem edgeCount_splice [DecidableEq Q] {p₁ p₂ mid : List Q} {v : Q} (e : Q × Q) :
    edgeCount (p₁ ++ (v :: mid ++ [v]) ++ p₂) e =
      edgeCount (p₁ ++ v :: p₂) e + edgeCount (v :: mid ++ [v]) e := by
  unfold edgeCount
  have h1 : p₁ ++ (v :: mid ++ [v]) ++ p₂ = p₁ ++ v :: (mid ++ v :: p₂) := by
    simp [List.append_assoc]
  have h2 : v :: (mid ++ v :: p₂) = (v :: mid) ++ v :: p₂ := by
    simp [List.cons_append]
  have h3 : (v :: mid) ++ [v] = v :: mid ++ [v] := by
    simp [List.cons_append]
  rw [h1, edgesOf_append_mid (p₁ := p₁) (p₂ := mid ++ v :: p₂), h2,
    edgesOf_append_mid (p₁ := v :: mid) (p₂ := p₂), h3,
    edgesOf_append_mid (p₁ := p₁) (p₂ := p₂)]
  simp only [List.count_append]
  omega

/-- Finset of all valid `k`-step walks in `M` starting at `q` and ending at `q'`. -/
def walksFrom [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q) :
    (k : ℕ) → Q → Finset (List Q)
  | 0, q' => if q = q' then {[q]} else ∅
  | k + 1, q' =>
      (Finset.univ.filter (fun r => M.step q r = true)).biUnion
        (fun r => (M.walksFrom r k q').image (q :: ·))

/-- Characterization of membership in `M.walksFrom q k q'`. -/
theorem mem_walksFrom_iff [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (q : Q) (k : ℕ)
    (q' : Q) (p : List Q) :
    p ∈ M.walksFrom q k q' ↔
      M.IsWalkList p ∧ p.length = k + 1 ∧ p.head? = some q ∧ p.getLast? = some q' := by
  induction k generalizing q p with
  | zero =>
      simp only [walksFrom]
      by_cases hqq' : q = q'
      · subst hqq'
        simp only [↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨trivial, rfl, rfl, rfl⟩
        · rintro ⟨_, hlen, hhead, _⟩
          rcases p with _ | ⟨x, _ | ⟨y, _⟩⟩
          · simp at hlen
          · simp only [List.head?, Option.some.injEq] at hhead
            subst hhead
            rfl
          · simp at hlen
      · simp only [hqq', ↓reduceIte, Finset.notMem_empty, false_iff]
        rintro ⟨_, hlen, hhead, hlast⟩
        rcases p with _ | ⟨x, _ | ⟨y, _⟩⟩
        · simp at hlen
        · simp only [List.head?, Option.some.injEq] at hhead
          simp only [List.getLast?, Option.some.injEq] at hlast
          exact hqq' (hhead.symm.trans hlast)
        · simp at hlen
  | succ k ih =>
      simp only [walksFrom, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨r, hstep, p', hp', rfl⟩
        obtain ⟨hw', hlen', hhead', hlast'⟩ := (ih r p').mp hp'
        rcases p' with _ | ⟨x, rest⟩
        · simp at hlen'
        · simp only [List.head?, Option.some.injEq] at hhead'
          subst hhead'
          refine ⟨⟨hstep, hw'⟩, by simpa using congrArg Nat.succ hlen', rfl, ?_⟩
          simpa [List.getLast?] using hlast'
      · rintro ⟨hw, hlen, hhead, hlast⟩
        rcases p with _ | ⟨x, _ | ⟨r, rest⟩⟩
        · simp at hlen
        · simp at hlen
        · simp only [List.head?, Option.some.injEq] at hhead
          subst hhead
          refine ⟨r, hw.1, r :: rest, (ih r (r :: rest)).mpr ⟨hw.2, by simpa using hlen, rfl, ?_⟩,
            rfl⟩
          simpa [List.getLast?] using hlast

/-- The cardinality of `M.walksFrom q k q'` equals `M.pathCount q k q'`. -/
theorem walksFrom_card_eq_pathCount [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q)
    (q : Q) (k : ℕ) (q' : Q) :
    (M.walksFrom q k q').card = M.pathCount q k q' := by
  induction k generalizing q with
  | zero =>
      by_cases hqq' : q = q' <;> simp [walksFrom, pathCount, hqq']
  | succ k ih =>
      rw [walksFrom, pathCount_succ, Finset.card_biUnion]
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => List.cons.inj h |>.2)]
        exact ih r
      · intro r₁ _ r₂ _ hne
        change Disjoint ((M.walksFrom r₁ k q').image (q :: ·))
          ((M.walksFrom r₂ k q').image (q :: ·))
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨p₁, hp₁, rfl⟩
        rcases hp₂ with ⟨p₂, hp₂, heq⟩
        have hp' : p₂ = p₁ := (List.cons.inj heq).2
        subst hp'
        have h1 := ((M.mem_walksFrom_iff r₁ k q' p₂).mp hp₁).2.2.1
        have h2 := ((M.mem_walksFrom_iff r₂ k q' p₂).mp hp₂).2.2.1
        exact hne (Option.some.inj (h1.symm.trans h2))

/-- Finset of all accepting walks of edge length `k` in `M`. -/
def acceptingWalks [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) : Finset (List Q) :=
  (Finset.univ.filter (fun q' => M.accept q' = true)).biUnion (fun q' => M.walksFrom M.start k q')

/-- Membership in `M.acceptingWalks k` characterizes accepting walks of length `k + 1`. -/
theorem mem_acceptingWalks_iff [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ)
    (p : List Q) :
    p ∈ M.acceptingWalks k ↔ M.IsAcceptingWalkList p ∧ p.length = k + 1 := by
  simp only [acceptingWalks, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_walksFrom_iff, IsAcceptingWalkList]
  constructor
  · rintro ⟨q', hacc, hw, hlen, hhead, hlast⟩
    exact ⟨⟨hw, hhead, q', hlast, hacc⟩, hlen⟩
  · rintro ⟨⟨hw, hhead, q', hlast, hacc⟩, hlen⟩
    exact ⟨q', hacc, hw, hlen, hhead, hlast⟩

/-- Exact cardinality bijection: `M.acceptPathCount k = (M.acceptingWalks k).card`. -/
theorem acceptPathCount_eq_card [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) :
    M.acceptPathCount k = (M.acceptingWalks k).card := by
  unfold acceptPathCount acceptPathCountFrom acceptingWalks
  rw [Finset.card_biUnion]
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun q' _ => ?_
    exact (M.walksFrom_card_eq_pathCount M.start k q').symm
  · intro q₁ _ q₂ _ hne
    change Disjoint (M.walksFrom M.start k q₁) (M.walksFrom M.start k q₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := ((M.mem_walksFrom_iff M.start k q₁ p).mp hp₁).2.2.2
    have h2 := ((M.mem_walksFrom_iff M.start k q₂ p).mp hp₂).2.2.2
    exact hne (Option.some.inj (h1.symm.trans h2))

/-- `1 ≤ M.acceptPathCount k` iff there exists at least one accepting walk of length `k + 1`. -/
theorem one_le_acceptPathCount_iff [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) :
    1 ≤ M.acceptPathCount k ↔ ∃ p, M.IsAcceptingWalkList p ∧ p.length = k + 1 := by
  rw [acceptPathCount_eq_card, Nat.succ_le_iff, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, (M.mem_acceptingWalks_iff k p).mp hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, (M.mem_acceptingWalks_iff k p).mpr hp⟩

/-- `2 ≤ M.acceptPathCount k` iff there exist two distinct accepting walks of length `k + 1`. -/
theorem two_le_acceptPathCount_iff [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) :
    2 ≤ M.acceptPathCount k ↔
      ∃ p₁ p₂, p₁ ≠ p₂ ∧ M.IsAcceptingWalkList p₁ ∧ M.IsAcceptingWalkList p₂ ∧
        p₁.length = k + 1 ∧ p₂.length = k + 1 := by
  rw [acceptPathCount_eq_card, Nat.succ_le_iff, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, hne⟩
    exact ⟨p₁, p₂, hne, ((M.mem_acceptingWalks_iff k p₁).mp hp₁).1,
      ((M.mem_acceptingWalks_iff k p₂).mp hp₂).1,
      ((M.mem_acceptingWalks_iff k p₁).mp hp₁).2,
      ((M.mem_acceptingWalks_iff k p₂).mp hp₂).2⟩
  · rintro ⟨p₁, p₂, hne, h1, h2, hl1, hl2⟩
    exact ⟨p₁, p₂, (M.mem_acceptingWalks_iff k p₁).mpr ⟨h1, hl1⟩,
      (M.mem_acceptingWalks_iff k p₂).mpr ⟨h2, hl2⟩, hne⟩

/-- `M.acceptPathCount k = 1` iff there exists a unique accepting walk of length `k + 1`. -/
theorem acceptPathCount_eq_one_iff [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q) (k : ℕ) :
    M.acceptPathCount k = 1 ↔ ∃! p, M.IsAcceptingWalkList p ∧ p.length = k + 1 := by
  rw [acceptPathCount_eq_card, Finset.card_eq_one]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, (M.mem_acceptingWalks_iff k p).mp (hp ▸ Finset.mem_singleton_self p), ?_⟩
    intro q hq
    have hmem : q ∈ M.acceptingWalks k := (M.mem_acceptingWalks_iff k q).mpr hq
    rw [hp, Finset.mem_singleton] at hmem
    exact hmem
  · rintro ⟨p, hp, huniq⟩
    refine ⟨p, Finset.eq_singleton_iff_unique_mem.mpr ⟨(M.mem_acceptingWalks_iff k p).mpr hp, ?_⟩⟩
    intro q hq
    exact huniq q ((M.mem_acceptingWalks_iff k q).mp hq)

end UnaryXNFA

/-! ## Section 3: Frobenius Arithmetic Progression Threshold (Lemma 1) -/

/-- `IsNatLinearCombo S z` holds iff `z` is a non-negative integer linear combination of
elements in the finite set `S : Finset ℕ`. -/
def IsNatLinearCombo (S : Finset ℕ) (z : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, z = ∑ a ∈ S, c a * a

/-- Zero is always a non-negative linear combination of any `S`. -/
theorem isNatLinearCombo_zero (S : Finset ℕ) : IsNatLinearCombo S 0 :=
  ⟨fun _ => 0, by simp⟩

/-- Monotonicity of `IsNatLinearCombo` under subset inclusion. -/
theorem isNatLinearCombo_mono {S T : Finset ℕ} (hST : S ⊆ T) {z : ℕ}
    (hz : IsNatLinearCombo S z) : IsNatLinearCombo T z := by
  classical
  rcases hz with ⟨c, rfl⟩
  refine ⟨fun a => if a ∈ S then c a else 0, ?_⟩
  rw [← Finset.sum_subset hST]
  · refine Finset.sum_congr rfl fun a ha => ?_
    simp [ha]
  · intro a _ haS
    simp [haS]

/-- Every element of `S` is a non-negative linear combination of `S`. -/
theorem isNatLinearCombo_mem {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : IsNatLinearCombo S a := by
  classical
  refine ⟨fun x => if x = a then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact False.elim (h ha)

/-- Non-negative linear combinations are closed under addition. -/
theorem isNatLinearCombo_add {S : Finset ℕ} {x y : ℕ}
    (hx : IsNatLinearCombo S x) (hy : IsNatLinearCombo S y) :
    IsNatLinearCombo S (x + y) := by
  rcases hx with ⟨cx, rfl⟩
  rcases hy with ⟨cy, rfl⟩
  refine ⟨fun a => cx a + cy a, ?_⟩
  simp_rw [add_mul, Finset.sum_add_distrib]

/-- Non-negative linear combinations are closed under scalar multiplication by `k : ℕ`. -/
theorem isNatLinearCombo_mul {S : Finset ℕ} {x : ℕ} (k : ℕ)
    (hx : IsNatLinearCombo S x) : IsNatLinearCombo S (k * x) := by
  rcases hx with ⟨cx, rfl⟩
  refine ⟨fun a => k * cx a, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Every `ℕ`-linear combination of `S` is divisible by `S.gcd id`. -/
theorem gcd_dvd_of_isNatLinearCombo {S : Finset ℕ} {z : ℕ} (hz : IsNatLinearCombo S z) :
    S.gcd id ∣ z := by
  rcases hz with ⟨c, rfl⟩
  refine Finset.dvd_sum fun a ha => ?_
  exact dvd_mul_of_dvd_right (Finset.gcd_dvd ha) (c a)

/-- Any non-negative linear combination of `S` decomposes as the sum of a list of elements
drawn from `S`. -/
theorem exists_list_of_isNatLinearCombo {S : Finset ℕ} {z : ℕ} (hz : IsNatLinearCombo S z) :
    ∃ L : List ℕ, (∀ a ∈ L, a ∈ S) ∧ L.sum = z := by
  rcases hz with ⟨c, rfl⟩
  induction S using Finset.induction with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert a S ha ih =>
      obtain ⟨L, hLmem, hLsum⟩ := ih
      refine ⟨List.replicate (c a) a ++ L, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_replicate] at hx
        rcases hx with ⟨_, rfl⟩ | hx
        · exact Finset.mem_insert_self x S
        · exact Finset.mem_insert_of_mem (hLmem x hx)
      · rw [List.sum_append, List.sum_replicate, Nat.nsmul_eq_mul, hLsum,
          Finset.sum_insert ha]

/-- Sum of a list of elements in `S` is a non-negative linear combination of `S`. -/
theorem isNatLinearCombo_of_list {S : Finset ℕ} (L : List ℕ) (hL : ∀ a ∈ L, a ∈ S) :
    IsNatLinearCombo S L.sum := by
  induction L with
  | nil => exact isNatLinearCombo_zero S
  | cons a L ih =>
      exact isNatLinearCombo_add
        (isNatLinearCombo_mem (hL a List.mem_cons_self))
        (ih fun x hx => hL x (List.mem_cons_of_mem a hx))

-- For any `m ≥ 1` and multiple `z` of `S.gcd id`, some `ℕ`-linear combination of `S`
-- is congruent to `z` modulo `m`.
private theorem exists_natLinearCombo_modEq (S : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    ∀ z : ℕ, S.gcd id ∣ z → ∃ y : ℕ, IsNatLinearCombo S y ∧ y % m = z % m := by
  induction S using Finset.induction with
  | empty =>
      intro z hz
      simp only [Finset.gcd_empty, zero_dvd_iff] at hz
      subst hz
      exact ⟨0, isNatLinearCombo_zero ∅, rfl⟩
  | @insert a S ha ih =>
      intro z hz
      rw [Finset.gcd_insert] at hz
      set g := S.gcd id
      set d := Nat.gcd a g
      have hd_eq : (d : ℤ) = (a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g := by
        simpa [d] using Nat.gcd_eq_gcd_ab a g
      rcases hz with ⟨k, rfl⟩
      have hzk : (d * k : ℤ) = (a : ℤ) * (Nat.gcdA a g * k) + (g : ℤ) * (Nat.gcdB a g * k) := by
        calc
          (d * k : ℤ) = ((a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g) * k := by rw [hd_eq]
          _ = (a : ℤ) * (Nat.gcdA a g * k) + (g : ℤ) * (Nat.gcdB a g * k) := by ring
      set t : ℕ := (Nat.gcdA a g * k).natAbs + (Nat.gcdB a g * k).natAbs
      have hu_nonneg : 0 ≤ Nat.gcdA a g * k + (t * m : ℕ) := by
        have h1 : -((Nat.gcdA a g * k).natAbs : ℤ) ≤ Nat.gcdA a g * k := by
          rcases Int.natAbs_eq (Nat.gcdA a g * k) with h | h <;> omega
        have h2 : ((Nat.gcdA a g * k).natAbs : ℤ) ≤ (t * m : ℕ) := by
          have : (Nat.gcdA a g * k).natAbs ≤ t * m := by
            calc
              (Nat.gcdA a g * k).natAbs ≤ t := Nat.le_add_right _ _
              _ = t * 1 := (Nat.mul_one t).symm
              _ ≤ t * m := Nat.mul_le_mul_left t hm
          exact_mod_cast this
        linarith
      have hv_nonneg : 0 ≤ Nat.gcdB a g * k + (t * m : ℕ) := by
        have h1 : -((Nat.gcdB a g * k).natAbs : ℤ) ≤ Nat.gcdB a g * k := by
          rcases Int.natAbs_eq (Nat.gcdB a g * k) with h | h <;> omega
        have h2 : ((Nat.gcdB a g * k).natAbs : ℤ) ≤ (t * m : ℕ) := by
          have : (Nat.gcdB a g * k).natAbs ≤ t * m := by
            calc
              (Nat.gcdB a g * k).natAbs ≤ t := Nat.le_add_left _ _
              _ = t * 1 := (Nat.mul_one t).symm
              _ ≤ t * m := Nat.mul_le_mul_left t hm
          exact_mod_cast this
        linarith
      set x₁ : ℕ := (Nat.gcdA a g * k + (t * m : ℕ)).toNat
      set x₂ : ℕ := (Nat.gcdB a g * k + (t * m : ℕ)).toNat
      have hx₁ : (x₁ : ℤ) = Nat.gcdA a g * k + (t : ℤ) * (m : ℤ) := by
        have h := Int.toNat_of_nonneg hu_nonneg
        push_cast at h
        exact h
      have hx₂ : (x₂ : ℤ) = Nat.gcdB a g * k + (t : ℤ) * (m : ℤ) := by
        have h := Int.toNat_of_nonneg hv_nonneg
        push_cast at h
        exact h
      have hcomb_int : (a * x₁ + x₂ * g : ℤ) = (d * k : ℕ) + (t * (a + g) : ℕ) * m := by
        push_cast
        rw [hx₁, hx₂, hzk]
        ring
      have hcomb : a * x₁ + x₂ * g = d * k + t * (a + g) * m := by exact_mod_cast hcomb_int
      obtain ⟨y₂, hy₂_comb, hy₂_mod⟩ := ih (x₂ * g) (dvd_mul_left g x₂)
      refine ⟨x₁ * a + y₂, ?_, ?_⟩
      · exact isNatLinearCombo_add
          (isNatLinearCombo_mul x₁ (isNatLinearCombo_mem (Finset.mem_insert_self a S)))
          (isNatLinearCombo_mono (Finset.subset_insert a S) hy₂_comb)
      · calc
          (x₁ * a + y₂) % m = (x₁ * a % m + y₂ % m) % m := Nat.add_mod _ _ m
          _ = (x₁ * a % m + (x₂ * g) % m) % m := by rw [hy₂_mod]
          _ = (a * x₁ + x₂ * g) % m := by rw [← Nat.add_mod, mul_comm x₁ a]
          _ = (d * k + t * (a + g) * m) % m := by rw [hcomb]
          _ = (d * k) % m := by simp [Nat.add_mul_mod_self_right]

-- Minimal list length bound via prefix-sum pigeonhole modulo `a₀`.
private theorem exists_short_list_modEq {S : Finset ℕ} {a₀ z : ℕ}
    (ha₀ : a₀ ∈ S) (hpos : ∀ a ∈ S, 1 ≤ a) (hdvd : S.gcd id ∣ z) :
    ∃ L : List ℕ, (∀ a ∈ L, a ∈ S) ∧ L.length < a₀ ∧ L.sum % a₀ = z % a₀ := by
  have ha₀_pos : 0 < a₀ := hpos a₀ ha₀
  obtain ⟨y₀, hy₀_comb, hy₀_mod⟩ := exists_natLinearCombo_modEq S a₀ ha₀_pos z hdvd
  obtain ⟨L₀, hL₀_mem, hL₀_sum⟩ := exists_list_of_isNatLinearCombo hy₀_comb
  have hEx : ∃ k : ℕ, ∃ L : List ℕ, L.length = k ∧ (∀ a ∈ L, a ∈ S) ∧ L.sum % a₀ = z % a₀ :=
    ⟨L₀.length, L₀, rfl, hL₀_mem, hL₀_sum ▸ hy₀_mod⟩
  classical
  let kMin := Nat.find hEx
  obtain ⟨L, hLlen, hLmem, hLmod⟩ := Nat.find_spec hEx
  refine ⟨L, hLmem, ?_, hLmod⟩
  by_contra hge
  have hk_ge : a₀ ≤ L.length := Nat.le_of_not_lt hge
  let f : Fin (a₀ + 1) → Fin a₀ := fun i => ⟨(L.take i.val).sum % a₀, Nat.mod_lt _ ha₀_pos⟩
  have hcard : Fintype.card (Fin a₀) < Fintype.card (Fin (a₀ + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hij_lt : i.val < j.val generalizing i j
  · have hji_lt : j.val < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hij_lt)
      (fun h => hij (Fin.ext h.symm))
    exact this j i hij.symm hfeq.symm hji_lt
  have hj_le : j.val ≤ L.length := le_trans (Nat.le_of_lt_succ j.isLt) hk_ge
  let L₁ := L.take i.val
  let L₂ := (L.take j.val).drop i.val
  let L₃ := L.drop j.val
  have hsplit : L = L₁ ++ L₂ ++ L₃ := by
    have h1 : L.take j.val = L₁ ++ L₂ := by
      rw [← List.take_append_drop i.val (L.take j.val), List.take_take,
        Nat.min_eq_left (Nat.le_of_lt hij_lt)]
    rw [List.append_assoc, ← List.take_append_drop j.val L]
    simp only [L₁, L₂, L₃]
    rw [← List.append_assoc, ← h1]
  have hL₂_pos : 0 < L₂.sum := by
    have hlen2 : L₂.length = j.val - i.val := by
      simp [L₂, List.length_drop, List.length_take, Nat.min_eq_left hj_le]
    have hne2 : L₂ ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hlen2
      omega
    rcases List.exists_cons_of_ne_nil hne2 with ⟨x, xs, hx⟩
    have hx_mem : x ∈ L := by
      have : x ∈ L₂ := hx ▸ List.mem_cons_self
      exact List.mem_of_mem_take (List.mem_of_mem_drop this)
    have hx_pos : 1 ≤ x := hpos x (hLmem x hx_mem)
    rw [hx, List.sum_cons]
    omega
  let L' := L₁ ++ L₃
  have hL'_lt : L'.length < L.length := by
    have hlen_sum : L.length = L₁.length + L₂.length + L₃.length := by
      conv_lhs => rw [hsplit]
      simp [List.length_append, Nat.add_assoc]
    have hL₂_len : 0 < L₂.length := by
      simp [L₂, List.length_drop, List.length_take, Nat.min_eq_left hj_le]
      omega
    have hL'_len : L'.length = L₁.length + L₃.length := List.length_append
    omega
  have hL'_mem : ∀ a ∈ L', a ∈ S := by
    intro a ha
    apply hLmem
    rw [hsplit]
    simp only [L', List.mem_append] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (Or.inl ha)
    · exact Or.inr ha
  have hmod_take : (L.take i.val).sum % a₀ = (L.take j.val).sum % a₀ := by
    simpa [f] using congrArg Fin.val hfeq
  have htake_j_sum : (L.take j.val).sum = L₁.sum + L₂.sum := by
    have h1 : L.take j.val = L₁ ++ L₂ := by
      rw [← List.take_append_drop i.val (L.take j.val), List.take_take,
        Nat.min_eq_left (Nat.le_of_lt hij_lt)]
    rw [h1, List.sum_append]
  have hL_sum : L.sum = L'.sum + L₂.sum := by
    conv_lhs => rw [hsplit]
    simp only [L', List.sum_append]
    omega
  have hL₂_dvd : a₀ ∣ L₂.sum := by
    have h1 : (L₁.sum + L₂.sum) % a₀ = L₁.sum % a₀ := by
      simpa [L₁, htake_j_sum] using hmod_take.symm
    have h2 : (L₁.sum % a₀ + L₂.sum % a₀) % a₀ = L₁.sum % a₀ := by
      rwa [← Nat.add_mod]
    have h3 : L₂.sum % a₀ = 0 := by
      have hlt : L₁.sum % a₀ < a₀ := Nat.mod_lt _ ha₀_pos
      have hlt2 : L₂.sum % a₀ < a₀ := Nat.mod_lt _ ha₀_pos
      rcases Nat.lt_or_ge (L₁.sum % a₀ + L₂.sum % a₀) a₀ with hlt_sum | hge_sum
      · rw [Nat.mod_eq_of_lt hlt_sum] at h2
        omega
      · have hsub : L₁.sum % a₀ + L₂.sum % a₀ - a₀ < a₀ := by omega
        rw [Nat.mod_eq_sub_mod hge_sum, Nat.mod_eq_of_lt hsub] at h2
        omega
    exact Nat.dvd_of_mod_eq_zero h3
  have hL'_mod : L'.sum % a₀ = z % a₀ := by
    rcases hL₂_dvd with ⟨q, hq⟩
    rw [← hLmod, hL_sum, hq, Nat.add_mul_mod_self_left]
  have hk_min := Nat.find_min hEx (hLlen ▸ hL'_lt)
  exact hk_min ⟨L', rfl, hL'_mem, hL'_mod⟩

/-- **Kutrib–Malcher–Wendlandt Lemma 1 (Frobenius Arithmetic Progression Threshold):**
Let `S : Finset ℕ` be a nonempty set of positive integers bounded by `n`, with `d = S.gcd id`.
Then for every integer `z > (n - 1) * n` (and in particular every `z > n^2`), `z` is a
non-negative integer linear combination of `S` iff `d ∣ z`. -/
theorem kutribMW24_lemma1 {S : Finset ℕ} {n z : ℕ}
    (hne : S.Nonempty) (hpos : ∀ a ∈ S, 1 ≤ a) (hle : ∀ a ∈ S, a ≤ n)
    (hz : (n - 1) * n < z) :
    IsNatLinearCombo S z ↔ S.gcd id ∣ z := by
  constructor
  · exact gcd_dvd_of_isNatLinearCombo
  · intro hdvd
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨L, hLmem, hLlen, hLmod⟩ := exists_short_list_modEq ha₀ hpos hdvd
    have ha₀_le : a₀ ≤ n := hle a₀ ha₀
    have hLsum_le : L.sum ≤ (n - 1) * n := by
      have h1 : L.sum ≤ L.length * n := by
        clear hLlen hLmod
        induction L with
        | nil => simp
        | cons x xs ih =>
            have hx : x ≤ n := hle x (hLmem x List.mem_cons_self)
            have hxs : xs.sum ≤ xs.length * n :=
              ih (fun y hy => hLmem y (List.mem_cons_of_mem x hy))
            simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
            omega
      have h2 : L.length ≤ n - 1 := by omega
      exact le_trans h1 (Nat.mul_le_mul_right n h2)
    have hLsum_lt : L.sum < z := lt_of_le_of_lt hLsum_le hz
    have hdvd_diff : a₀ ∣ z - L.sum := by
      have ha₀_pos : 0 < a₀ := hpos a₀ ha₀
      have hdivL := Nat.div_add_mod L.sum a₀
      have hdivz := Nat.div_add_mod z a₀
      have hle_div : L.sum / a₀ ≤ z / a₀ := Nat.div_le_div_right (le_of_lt hLsum_lt)
      refine ⟨z / a₀ - L.sum / a₀, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases hdvd_diff with ⟨q, hq⟩
    have hz_eq : z = L.sum + q * a₀ := by
      have := Nat.add_sub_of_le (le_of_lt hLsum_lt)
      rw [Nat.mul_comm q a₀]
      omega
    rw [hz_eq]
    exact isNatLinearCombo_add (isNatLinearCombo_of_list L hLmem)
      (isNatLinearCombo_mul q (isNatLinearCombo_mem ha₀))

/-- Exact arithmetic-progression form of Lemma 1 for `z > n^2`: `{z > n^2 | IsNatLinearCombo S z}`
coincides with `{ t + x * d | x : ℕ }` where `t = (n^2 / d + 1) * d` is the least multiple of
`d = S.gcd id` strictly greater than `n^2`. -/
theorem kutribMW24_lemma1_exact {S : Finset ℕ} {n : ℕ}
    (hne : S.Nonempty) (hpos : ∀ a ∈ S, 1 ≤ a) (hle : ∀ a ∈ S, a ≤ n) :
    let d := S.gcd id
    let t := (n ^ 2 / d + 1) * d
    n ^ 2 < t ∧ d ∣ t ∧
      ∀ z : ℕ, (n ^ 2 < z ∧ IsNatLinearCombo S z) ↔ ∃ x : ℕ, z = t + x * d := by
  intro d t
  have hd_pos : 0 < d := by
    obtain ⟨a₀, ha₀⟩ := hne
    have h1 : 1 ≤ a₀ := hpos a₀ ha₀
    have ha₀_pos : 0 < a₀ := h1
    by_contra h0
    have hd0 : d = 0 := by omega
    have hdvd : d ∣ a₀ := Finset.gcd_dvd ha₀
    rw [hd0, zero_dvd_iff] at hdvd
    omega
  have ht_gt : n ^ 2 < t := by
    have := Nat.lt_div_mul_add hd_pos (a := n ^ 2)
    dsimp only [t]
    nlinarith [Nat.div_add_mod (n ^ 2) d, Nat.mod_lt (n ^ 2) hd_pos]
  have ht_dvd : d ∣ t := dvd_mul_left d _
  refine ⟨ht_gt, ht_dvd, fun z => ?_⟩
  have hthresh : (n - 1) * n ≤ n ^ 2 := by
    nlinarith [Nat.sub_le n 1]
  constructor
  · rintro ⟨hz_gt, hz_comb⟩
    have hdvd : d ∣ z := gcd_dvd_of_isNatLinearCombo hz_comb
    rcases hdvd with ⟨k, rfl⟩
    have hk_gt : n ^ 2 / d < k := by
      by_contra hle_k
      have hk_le : k ≤ n ^ 2 / d := Nat.le_of_not_lt hle_k
      have hmul : d * k ≤ d * (n ^ 2 / d) := Nat.mul_le_mul_left d hk_le
      have hle_n2 : d * (n ^ 2 / d) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) d
      omega
    refine ⟨k - (n ^ 2 / d + 1), ?_⟩
    have hk_ge : n ^ 2 / d + 1 ≤ k := hk_gt
    dsimp only [t]
    have hsub : k = (n ^ 2 / d + 1) + (k - (n ^ 2 / d + 1)) := by omega
    calc
      d * k = d * ((n ^ 2 / d + 1) + (k - (n ^ 2 / d + 1))) := by rw [← hsub]
      _ = (n ^ 2 / d + 1) * d + (k - (n ^ 2 / d + 1)) * d := by ring
  · rintro ⟨x, rfl⟩
    refine ⟨by omega, ?_⟩
    refine (kutribMW24_lemma1 hne hpos hle (lt_of_le_of_lt hthresh (by omega))).mpr ?_
    exact dvd_add ht_dvd (dvd_mul_left d x)

/-! ## Section 4: SCC Condensation, Cycle Peeling, and Inline Hamiltonian Walks -/

namespace UnaryXNFA

variable {Q : Type}

/-- Reachability relation: `M.Reach u v` holds iff there is a valid walk from `u` to `v`. -/
def Reach (M : UnaryXNFA Q) (u v : Q) : Prop :=
  ∃ p : List Q, M.IsWalkList p ∧ p.head? = some u ∧ p.getLast? = some v

/-- Reachability is reflexive (`[u]` is a valid zero-step walk). -/
theorem reach_refl (M : UnaryXNFA Q) (u : Q) : M.Reach u u :=
  ⟨[u], trivial, rfl, rfl⟩

/-- A single transition `M.step u v = true` witnesses reachability `u ⇝ v`. -/
theorem reach_of_step (M : UnaryXNFA Q) {u v : Q} (h : M.step u v = true) :
    M.Reach u v :=
  ⟨[u, v], ⟨h, trivial⟩, rfl, rfl⟩

/-- Helper: `getLast?` of `l₁ ++ x :: l₂` equals `(x :: l₂).getLast?`. -/
private theorem getLast?_append_cons_eq {α : Type*} (l₁ : List α) (x : α) (l₂ : List α) :
    (l₁ ++ x :: l₂).getLast? = (x :: l₂).getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil x l₂)]
  rfl

/-- Reachability is transitive via walk concatenation at the shared midpoint. -/
theorem reach_trans (M : UnaryXNFA Q) {u v w : Q}
    (h₁ : M.Reach u v) (h₂ : M.Reach v w) : M.Reach u w := by
  rcases h₁ with ⟨p₁, hw₁, hh₁, hl₁⟩
  rcases h₂ with ⟨p₂, hw₂, hh₂, hl₂⟩
  have hne₁ : p₁ ≠ [] := by intro h; simp [h] at hh₁
  have hne₂ : p₂ ≠ [] := by intro h; simp [h] at hh₂
  have hp₁ : p₁ = p₁.dropLast ++ [v] := by
    have hlast : p₁.getLast hne₁ = v := by
      rw [List.getLast?_eq_some_getLast hne₁] at hl₁
      exact Option.some.inj hl₁
    conv_lhs => rw [← List.dropLast_append_getLast hne₁, hlast]
  rcases List.exists_cons_of_ne_nil hne₂ with ⟨x, rest, rfl⟩
  simp only [List.head?, Option.some.injEq] at hh₂
  rw [hh₂] at hw₂ hl₂
  refine ⟨p₁.dropLast ++ v :: rest, IsWalkList.append_mid (hp₁ ▸ hw₁) hw₂, ?_, ?_⟩
  · cases hdl : p₁.dropLast with
    | nil =>
        rw [hdl, List.nil_append] at hp₁
        rw [hp₁] at hh₁
        simpa using hh₁
    | cons a as =>
        rw [hdl] at hp₁
        rw [hp₁] at hh₁
        simpa using hh₁
  · rw [getLast?_append_cons_eq]
    exact hl₂

/-- Every vertex appearing on a valid walk is reachable from the start vertex and reaches the
end vertex of the walk. -/
theorem reach_of_mem_walk (M : UnaryXNFA Q) {p : List Q} (hw : M.IsWalkList p)
    {u x v : Q} (hh : p.head? = some u) (hl : p.getLast? = some v) (hx : x ∈ p) :
    M.Reach u x ∧ M.Reach x v := by
  classical
  obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hx
  have hp' : p = p₁ ++ x :: p₂ := hp
  subst hp'
  have hsplit := IsWalkList.split_mid hw
  constructor
  · refine ⟨p₁ ++ [x], hsplit.1, ?_, by simp⟩
    cases p₁ with
    | nil => simpa using hh
    | cons a as => simpa using hh
  · refine ⟨x :: p₂, hsplit.2, rfl, ?_⟩
    rw [getLast?_append_cons_eq] at hl
    exact hl

/-- Two states belong to the same strongly connected component iff they are mutually
reachable. -/
def SameSCC (M : UnaryXNFA Q) (u v : Q) : Prop :=
  M.Reach u v ∧ M.Reach v u

/-- `SameSCC` is reflexive. -/
theorem sameSCC_refl (M : UnaryXNFA Q) (u : Q) : M.SameSCC u u :=
  ⟨M.reach_refl u, M.reach_refl u⟩

/-- `SameSCC` is symmetric. -/
theorem sameSCC_symm (M : UnaryXNFA Q) {u v : Q} (h : M.SameSCC u v) : M.SameSCC v u :=
  ⟨h.2, h.1⟩

/-- `SameSCC` is transitive. -/
theorem sameSCC_trans (M : UnaryXNFA Q) {u v w : Q}
    (h₁ : M.SameSCC u v) (h₂ : M.SameSCC v w) : M.SameSCC u w :=
  ⟨M.reach_trans h₁.1 h₂.1, M.reach_trans h₂.2 h₁.2⟩

/-- The strongly connected component of state `q` as a `Finset Q`. -/
noncomputable def sccFinset [Fintype Q] (M : UnaryXNFA Q) (q : Q) : Finset Q := by
  classical
  exact Finset.univ.filter (M.SameSCC q)

/-- Membership characterization for `sccFinset`. -/
theorem mem_sccFinset [Fintype Q] (M : UnaryXNFA Q) (q v : Q) :
    v ∈ M.sccFinset q ↔ M.SameSCC q v := by
  classical
  simp [sccFinset]

/-- `q` always lies in its own SCC `M.sccFinset q`. -/
theorem self_mem_sccFinset [Fintype Q] (M : UnaryXNFA Q) (q : Q) : q ∈ M.sccFinset q :=
  (M.mem_sccFinset q q).mpr (M.sameSCC_refl q)

/-- Two states share the same `sccFinset` iff they satisfy `SameSCC`. -/
theorem sccFinset_eq_iff [Fintype Q] (M : UnaryXNFA Q) (u v : Q) :
    M.sccFinset u = M.sccFinset v ↔ M.SameSCC u v := by
  classical
  constructor
  · intro h
    have hu : u ∈ M.sccFinset v := h ▸ M.self_mem_sccFinset u
    exact M.sameSCC_symm ((M.mem_sccFinset v u).mp hu)
  · intro h
    ext x
    simp only [mem_sccFinset]
    exact ⟨fun hx => M.sameSCC_trans (M.sameSCC_symm h) hx, fun hx => M.sameSCC_trans h hx⟩

/-- Distinct SCCs are disjoint. -/
theorem sccFinset_disjoint_of_ne [Fintype Q] (M : UnaryXNFA Q) {u v : Q}
    (hne : M.sccFinset u ≠ M.sccFinset v) : Disjoint (M.sccFinset u) (M.sccFinset v) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxu hxv
  have h1 : M.SameSCC u x := (M.mem_sccFinset u x).mp hxu
  have h2 : M.SameSCC v x := (M.mem_sccFinset v x).mp hxv
  exact hne ((M.sccFinset_eq_iff u v).mpr (M.sameSCC_trans h1 (M.sameSCC_symm h2)))

/-- Any walk starting and ending in the same SCC `S` stays entirely inside `S`. -/
theorem mem_scc_of_walk_endpoints [Fintype Q] (M : UnaryXNFA Q) {q u v : Q} {p : List Q}
    (hw : M.IsWalkList p) (hh : p.head? = some u) (hl : p.getLast? = some v)
    (hu : u ∈ M.sccFinset q) (hv : v ∈ M.sccFinset q) :
    ∀ x ∈ p, x ∈ M.sccFinset q := by
  intro x hx
  obtain ⟨hux, hxv⟩ := M.reach_of_mem_walk hw hh hl hx
  have hqu := (M.mem_sccFinset q u).mp hu
  have hqv := (M.mem_sccFinset q v).mp hv
  exact (M.mem_sccFinset q x).mpr
    ⟨M.reach_trans hqu.1 hux, M.reach_trans hxv hqv.2⟩

-- Removes a closed subwalk `[i .. j]` from `p` when `p[i] = p[j]` (`i < j < p.length`).
private theorem shortcutWalk_spec (M : UnaryXNFA Q) {p : List Q} (hw : M.IsWalkList p)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) (heq : p[i] = p[j]) :
    let p' := p.take (i + 1) ++ p.drop (j + 1)
    M.IsWalkList p' ∧ p'.head? = p.head? ∧ p'.getLast? = p.getLast? ∧
      (∀ x ∈ p', x ∈ p) ∧ p'.length < p.length ∧
      edgeLen p = edgeLen p' + (j - i) := by
  intro p'
  have hi : i < p.length := lt_trans hij hj
  have hp_eq1 : p = p.take i ++ p[i] :: p.drop (i + 1) := by
    have h1 := (List.take_append_drop (i + 1) p).symm
    rw [List.take_succ_eq_append_getElem hi, List.append_assoc] at h1
    exact h1
  have hp_eq2 : p = p.take j ++ p[j] :: p.drop (j + 1) := by
    have h2 := (List.take_append_drop (j + 1) p).symm
    rw [List.take_succ_eq_append_getElem hj, List.append_assoc] at h2
    exact h2
  have hp'_eq : p' = p.take i ++ p[i] :: p.drop (j + 1) := by
    have htk : p.take (i + 1) = p.take i ++ [p[i]] := List.take_succ_eq_append_getElem hi
    dsimp only [p']
    rw [htk, List.append_assoc]
    rfl
  have hw1 : M.IsWalkList (p.take i ++ [p[i]]) := (IsWalkList.split_mid (hp_eq1 ▸ hw)).1
  have hw2 : M.IsWalkList (p[i] :: p.drop (j + 1)) := by
    rw [heq]
    exact (IsWalkList.split_mid (hp_eq2 ▸ hw)).2
  have hw' : M.IsWalkList p' := hp'_eq ▸ IsWalkList.append_mid hw1 hw2
  have hh' : p'.head? = p.head? := by
    rw [hp'_eq]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · have h0 : p = p[0] :: p.tail := by
        cases p with
        | nil => simp at hi
        | cons a as => rfl
      conv_rhs => rw [h0]
      simp
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi_pos) with ⟨i', rfl⟩
      cases p with
      | nil => simp at hi
      | cons a as => simp
  have hl' : p'.getLast? = p.getLast? := by
    rw [hp'_eq]
    cases hdp : p.drop (j + 1) with
    | nil =>
        have hj_last : j = p.length - 1 := by
          have hd : (p.drop (j + 1)).length = 0 := by rw [hdp]; rfl
          rw [List.length_drop] at hd
          omega
        have hne : p ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hj)
        have hlast_p : p.getLast? = some p[j] := by
          rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
          congr 2
          exact hj_last.symm
        rw [getLast?_append_cons_eq, hlast_p, heq]
        rfl
    | cons z zs =>
        rw [getLast?_append_cons_eq]
        conv_rhs => rw [hp_eq2, hdp]
        rw [getLast?_append_cons_eq, heq]
  have hmem' : ∀ x ∈ p', x ∈ p := by
    intro x hx
    simp only [p', List.mem_append] at hx
    rcases hx with hx | hx
    · exact List.mem_of_mem_take hx
    · exact List.mem_of_mem_drop hx
  have ht : (p.take (i + 1)).length = i + 1 := List.length_take_of_le hi
  have hd : (p.drop (j + 1)).length = p.length - (j + 1) := List.length_drop
  have hlen' : p'.length = i + 1 + (p.length - (j + 1)) := by
    simp only [p', List.length_append, ht, hd]
  have hlt' : p'.length < p.length := by omega
  have hedge : edgeLen p = edgeLen p' + (j - i) := by
    unfold edgeLen
    omega
  exact ⟨hw', hh', hl', hmem', hlt', hedge⟩

/-- Any reachable pair `u ⇝ v` admits a duplicate-free walk (`p.Nodup`, `edgeLen p ≤ |Q| - 1`). -/
theorem exists_nodup_walk_of_reach [Fintype Q] (M : UnaryXNFA Q) {u v : Q}
    (h : M.Reach u v) :
    ∃ p : List Q, M.IsWalkList p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      p.Nodup ∧ p.length ≤ Fintype.card Q := by
  classical
  have hEx : ∃ k : ℕ, ∃ p : List Q, p.length = k ∧ M.IsWalkList p ∧
      p.head? = some u ∧ p.getLast? = some v := by
    rcases h with ⟨p, hw, hh, hl⟩
    exact ⟨p.length, p, rfl, hw, hh, hl⟩
  let kMin := Nat.find hEx
  obtain ⟨p, hplen, hw, hh, hl⟩ := Nat.find_spec hEx
  have hnodup : p.Nodup := by
    by_contra hdup
    rw [List.nodup_iff_getElem?_ne_getElem?] at hdup
    push Not at hdup
    rcases hdup with ⟨i, j, hij, hget⟩
    have hj_lt : j < p.length := by
      by_contra hge
      have hnone : p[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      have hsome : p[i]? = some p[i] := List.getElem?_eq_getElem (by omega)
      rw [hnone, hsome] at hget
      cases hget.2
    have hi_lt : i < p.length := lt_trans hij hj_lt
    have hxi : p[i]? = some p[i] := List.getElem?_eq_getElem hi_lt
    have hxj : p[j]? = some p[j] := List.getElem?_eq_getElem hj_lt
    have hpi_eq : p[i] = p[j] := Option.some.inj (hxi.symm.trans (hget.2.trans hxj))
    obtain ⟨hw', hh', hl', _, hlt', _⟩ := M.shortcutWalk_spec hw hij hj_lt hpi_eq
    exact Nat.find_min hEx (hplen ▸ hlt')
      ⟨p.take (i + 1) ++ p.drop (j + 1), rfl, hw', hh'.trans hh, hl'.trans hl⟩
  refine ⟨p, hw, hh, hl, hnodup, ?_⟩
  have hsub : p.toFinset.card = p.length := List.toFinset_card_of_nodup hnodup
  rw [← hsub]
  exact Finset.card_le_univ _

/-- A simple cycle in `M` is a valid closed walk `c` of length `≥ 2` whose tail is duplicate-free
(so `edgeLen c = c.length - 1 ≥ 1` and no intermediate vertex repeats). -/
def IsSimpleCycle (M : UnaryXNFA Q) (c : List Q) : Prop :=
  M.IsWalkList c ∧ 2 ≤ c.length ∧ c.head? = c.getLast? ∧ c.tail.Nodup

/-- A simple cycle `c` lies inside `S` iff `M.IsSimpleCycle c` and every vertex of `c` is in `S`. -/
def IsSimpleCycleIn (M : UnaryXNFA Q) (S : Finset Q) (c : List Q) : Prop :=
  M.IsSimpleCycle c ∧ ∀ x ∈ c, x ∈ S

/-- Every simple cycle `c` has positive edge length bounded by `Fintype.card Q` (and by `S.card`
when inside `S`). -/
theorem IsSimpleCycle.edgeLen_bounds [Fintype Q] {M : UnaryXNFA Q} {S : Finset Q} {c : List Q}
    (hc : M.IsSimpleCycleIn S c) :
    1 ≤ edgeLen c ∧ edgeLen c ≤ S.card ∧ edgeLen c ≤ Fintype.card Q := by
  classical
  rcases hc with ⟨⟨_, hlen, _, hnodup⟩, hmem⟩
  have htail_len : c.tail.length = edgeLen c := by
    simp [edgeLen, List.length_tail]
  have hsub : c.tail.toFinset ⊆ S := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact hmem x (List.mem_of_mem_tail hx)
  have hcard : c.tail.toFinset.card = c.tail.length := List.toFinset_card_of_nodup hnodup
  have h1 : edgeLen c ≤ S.card := by
    rw [← htail_len, ← hcard]
    exact Finset.card_le_card hsub
  have h2 : edgeLen c ≤ Fintype.card Q := le_trans h1 (Finset.card_le_univ S)
  exact ⟨by unfold edgeLen; omega, h1, h2⟩

/-- Set of edge lengths of all simple cycles inside `S`. -/
noncomputable def sccCycleLengths [Fintype Q] (M : UnaryXNFA Q) (S : Finset Q) : Finset ℕ := by
  classical
  exact (Finset.range (S.card + 1)).filter
    (fun l => 1 ≤ l ∧ ∃ c, M.IsSimpleCycleIn S c ∧ edgeLen c = l)

/-- Greatest common divisor of all simple cycle lengths in `S`. -/
noncomputable def sccGCD [Fintype Q] (M : UnaryXNFA Q) (S : Finset Q) : ℕ :=
  (M.sccCycleLengths S).gcd id

/-- Membership in `M.sccCycleLengths S`. -/
theorem mem_sccCycleLengths [Fintype Q] (M : UnaryXNFA Q) (S : Finset Q) (l : ℕ) :
    l ∈ M.sccCycleLengths S ↔ ∃ c, M.IsSimpleCycleIn S c ∧ edgeLen c = l := by
  classical
  simp only [sccCycleLengths, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · rintro ⟨c, hc, rfl⟩
    have hb := IsSimpleCycle.edgeLen_bounds hc
    exact ⟨Nat.lt_succ_of_le hb.2.1, hb.1, c, hc, rfl⟩

/-- If `S` contains a simple cycle, then `1 ≤ M.sccGCD S ≤ S.card`. -/
theorem sccGCD_bounds [Fintype Q] {M : UnaryXNFA Q} {S : Finset Q}
    (hne : (M.sccCycleLengths S).Nonempty) :
    1 ≤ M.sccGCD S ∧ M.sccGCD S ≤ S.card := by
  obtain ⟨l, hl⟩ := hne
  obtain ⟨c, hc, rfl⟩ := (M.mem_sccCycleLengths S l).mp hl
  have hb := IsSimpleCycle.edgeLen_bounds hc
  have hdvd : M.sccGCD S ∣ edgeLen c := Finset.gcd_dvd hl
  have hpos : 0 < M.sccGCD S := by
    by_contra h0
    have hz : M.sccGCD S = 0 := by omega
    rw [hz, zero_dvd_iff] at hdvd
    omega
  exact ⟨hpos, le_trans (Nat.le_of_dvd hb.1 hdvd) hb.2.1⟩

/-- Cycle-peeling decomposition: any walk `p` in `M` with all vertices in `S` decomposes into
a duplicate-free walk `σ` in `S` with the exact same endpoints plus a list of simple cycles
`cs` inside `S` whose edge lengths sum with `edgeLen σ` to `edgeLen p`. -/
theorem peel_walk_in_scc [Fintype Q] (M : UnaryXNFA Q) (S : Finset Q) :
    ∀ k : ℕ, ∀ p : List Q, p.length = k →
      M.IsWalkList p → (∀ x ∈ p, x ∈ S) →
      ∃ (σ : List Q) (cs : List (List Q)),
        M.IsWalkList σ ∧ σ.Nodup ∧ σ.head? = p.head? ∧ σ.getLast? = p.getLast? ∧
          (∀ x ∈ σ, x ∈ S) ∧ (∀ c ∈ cs, M.IsSimpleCycleIn S c) ∧
          edgeLen p = edgeLen σ + (cs.map edgeLen).sum := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro p hlen hw hmem
      by_cases hnd : p.Nodup
      · exact ⟨p, [], hw, hnd, rfl, rfl, hmem, by simp, by simp⟩
      · have hEx : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, ∃ hlt : i + d < p.length,
            p[i]'(by omega) = p[i + d]'hlt := by
          rw [List.nodup_iff_getElem?_ne_getElem?] at hnd
          push Not at hnd
          rcases hnd with ⟨i, j, hij, hget⟩
          have hj_lt : j < p.length := by
            by_contra hge
            have hnone : p[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
            have hsome : p[i]? = some p[i] := List.getElem?_eq_getElem (by omega)
            rw [hnone, hsome] at hget
            cases hget.2
          have hi_lt : i < p.length := lt_trans hij hj_lt
          refine ⟨j - i, by omega, i, ?_, ?_⟩
          · rw [Nat.add_sub_cancel' (le_of_lt hij)]
            exact hj_lt
          · have h1 : p[i]? = some p[i] := List.getElem?_eq_getElem hi_lt
            have h2 : p[j]? = some p[j] := List.getElem?_eq_getElem hj_lt
            have heq : p[i] = p[j] := Option.some.inj (h1.symm.trans (hget.2.trans h2))
            simpa [Nat.add_sub_cancel' (le_of_lt hij)] using heq
        classical
        let dMin := Nat.find hEx
        obtain ⟨hd_pos, i, hj_lt, hpi_eq⟩ := Nat.find_spec hEx
        set j := i + dMin
        have hi_lt : i < p.length := by omega
        let c := (p.take (j + 1)).drop i
        have hc_len : c.length = dMin + 1 := by
          simp [c, List.length_drop, List.length_take, Nat.min_eq_left (by omega : j + 1 ≤ p.length)]
          omega
        have hc_split : p = p.take i ++ c ++ p.drop (j + 1) := by
          have h1 : p.take (j + 1) = p.take i ++ c := by
            rw [← List.take_append_drop i (p.take (j + 1)), List.take_take,
              Nat.min_eq_left (by omega : i ≤ j + 1)]
          conv_lhs => rw [← List.take_append_drop (j + 1) p, h1, List.append_assoc]
          rw [← List.append_assoc]
        have hc_hw : M.IsWalkList c := by
          have hc_eq : c = p[i] :: c.tail := by
            have hc_ne : c ≠ [] := by intro h; rw [h, List.length_nil] at hc_len; omega
            rcases List.exists_cons_of_ne_nil hc_ne with ⟨x, xs, hcx⟩
            have hx : x = p[i] := by
              have h0 : c[0]'(by rw [hcx]; simp) = x := by simp [hcx]
              have h0' : c[0]'(by rw [hc_len]; omega) = p[i] := by
                simp [c, List.getElem_drop, List.getElem_take]
              exact h0.symm.trans h0'
            rw [hcx, hx]
            rfl
          have hp_mid : p = p.take i ++ p[i] :: (c.tail ++ p.drop (j + 1)) := by
            conv_lhs => rw [hc_split, hc_eq]
            simp [List.append_assoc]
          have hmid := (IsWalkList.split_mid (hp_mid ▸ hw)).2
          have hc_ne : c ≠ [] := by intro h; rw [h, List.length_nil] at hc_len; omega
          have hclast : c.getLast hc_ne = p[i] := by
            have hidx : i + (c.length - 1) = j := by rw [hc_len]; omega
            have hl_idx : c[c.length - 1]'(by omega) = p[j] := by
              simp only [c, List.getElem_drop, List.getElem_take]
              congr 1
            rw [← List.getLast_eq_getElem hc_ne] at hl_idx
            exact hl_idx.trans hpi_eq.symm
          have hc_last_eq : c = c.dropLast ++ [p[i]] := by
            conv_lhs => rw [← List.dropLast_append_getLast hc_ne, hclast]
          have hmid2 : M.IsWalkList (c.dropLast ++ p[i] :: p.drop (j + 1)) := by
            have h1 : c ++ p.drop (j + 1) = p[i] :: (c.tail ++ p.drop (j + 1)) := by
              conv_lhs => rw [hc_eq]
              rfl
            rw [← h1, hc_last_eq, List.append_assoc] at hmid
            exact hmid
          exact hc_last_eq ▸ (IsWalkList.split_mid hmid2).1
        have hc_head_last : c.head? = some p[i] ∧ c.getLast? = some p[i] := by
          have hc_ne : c ≠ [] := by intro h; rw [h, List.length_nil] at hc_len; omega
          have h0 : c[0]'(by rw [hc_len]; omega) = p[i] := by
            simp [c, List.getElem_drop, List.getElem_take]
          have h1 : c[c.length - 1]'(by rw [hc_len]; omega) = p[i] := by
            have hcl : (List.drop i (List.take (j + 1) p)).length = dMin + 1 := hc_len
            simp only [c, List.getElem_drop, List.getElem_take]
            have hidx2 : i + ((List.drop i (List.take (j + 1) p)).length - 1) = j := by omega
            have heq' :
                p[i + ((List.drop i (List.take (j + 1) p)).length - 1)]'(by omega) = p[j] := by
              congr 1
            exact heq'.trans hpi_eq.symm
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hc_len]; omega), h0]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hc_len]; omega), h1]
          exact ⟨rfl, rfl⟩
        have hc_nodup : c.tail.Nodup := by
          rw [List.nodup_iff_getElem?_ne_getElem?]
          intro a b hab hb_lt hget
          have ha_lt : a < c.tail.length := lt_trans hab hb_lt
          have ha1 : i + a + 1 < p.length := by rw [List.length_tail, hc_len] at ha_lt; omega
          have hb1 : i + b + 1 < p.length := by rw [List.length_tail, hc_len] at hb_lt; omega
          have heq_p : p[i + a + 1]'ha1 = p[i + b + 1]'hb1 := by
            have h1 : c.tail[a]? = some c.tail[a] := List.getElem?_eq_getElem ha_lt
            have h2 : c.tail[b]? = some c.tail[b] := List.getElem?_eq_getElem hb_lt
            have h12 : c.tail[a] = c.tail[b] := Option.some.inj (h1.symm.trans (hget.trans h2))
            simpa [c, List.getElem_tail, List.getElem_drop, List.getElem_take,
              Nat.add_right_comm] using h12
          have hd_lt : b - a < dMin := by rw [List.length_tail, hc_len] at hb_lt; omega
          have hbad := Nat.find_min hEx hd_lt
          refine hbad ⟨by omega, i + a + 1, by omega, ?_⟩
          have : i + a + 1 + (b - a) = i + b + 1 := by omega
          simpa [this] using heq_p
        have hc_cyc : M.IsSimpleCycleIn S c := by
          refine ⟨⟨hc_hw, by rw [hc_len]; omega, hc_head_last.1.trans hc_head_last.2.symm,
            hc_nodup⟩, fun x hx => hmem x ?_⟩
          rw [hc_split]
          simp [hx]
        let p' := p.take (i + 1) ++ p.drop (j + 1)
        obtain ⟨hw', hh', hl', hmem_p', hlt', hedge'⟩ :=
          M.shortcutWalk_spec hw (by omega : i < j) hj_lt hpi_eq
        have hmem' : ∀ x ∈ p', x ∈ S := fun x hx => hmem x (hmem_p' x hx)
        obtain ⟨σ, cs, hσ_hw, hσ_nd, hσ_hh, hσ_hl, hσ_mem, hcs, heq_len⟩ :=
          ih p'.length (hlen ▸ hlt') p' rfl hw' hmem'
        refine ⟨σ, c :: cs, hσ_hw, hσ_nd, hσ_hh.trans hh', hσ_hl.trans hl', hσ_mem, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc_cyc
          · exact hcs x hx
        · have hc_edge : edgeLen c = j - i := by
            unfold edgeLen
            rw [hc_len]
            omega
          simp only [List.map_cons, List.sum_cons]
          dsimp only [p'] at heq_len
          rw [hedge', heq_len, hc_edge]
          ring

/-- Every closed walk inside `S` has edge length divisible by `M.sccGCD S`. -/
theorem sccGCD_dvd_closed_walk [Fintype Q] (M : UnaryXNFA Q) {S : Finset Q} {p : List Q}
    (hw : M.IsWalkList p) (hclosed : p.head? = p.getLast?) (hmem : ∀ x ∈ p, x ∈ S) :
    M.sccGCD S ∣ edgeLen p := by
  obtain ⟨σ, cs, hσ_hw, hσ_nd, hσ_hh, hσ_hl, _, hcs, heq_len⟩ :=
    M.peel_walk_in_scc S p.length p rfl hw hmem
  have hσ_len1 : σ.length = 1 := by
    have hσ_ne : σ ≠ [] := List.ne_nil_of_length_pos hσ_hw.length_pos
    rcases List.exists_cons_of_ne_nil hσ_ne with ⟨a, as, rfl⟩
    cases as with
    | nil => rfl
    | cons b bs =>
        exfalso
        have hhead : (a :: b :: bs).head? = some a := rfl
        have hlast : (a :: b :: bs).getLast? = some ((b :: bs).getLast (by simp)) := by
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]
        have ha_eq : a = (b :: bs).getLast (by simp) :=
          Option.some.inj (hhead.symm.trans (hσ_hh.trans (hclosed.trans hσ_hl.symm) |>.trans hlast))
        have ha_mem : a ∈ b :: bs := ha_eq ▸ List.getLast_mem _
        exact (List.nodup_cons.mp hσ_nd).1 ha_mem
  have hσ_edge0 : edgeLen σ = 0 := by unfold edgeLen; omega
  rw [heq_len, hσ_edge0, Nat.zero_add]
  clear hσ_hw hσ_nd hσ_hh hσ_hl hσ_len1 hσ_edge0 heq_len
  induction cs with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons]
      refine dvd_add ?_ (ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)))
      have hc := hcs c List.mem_cons_self
      exact Finset.gcd_dvd ((M.mem_sccCycleLengths S (edgeLen c)).mpr ⟨c, hc, rfl⟩)

/-- **Inline Hamiltonian Closed Walk Bound (replacing external `[7]`):**
For any SCC `S = M.sccFinset q` and starting state `u ∈ S`, there exists a closed walk `H`
starting and ending at `u` inside `S` that visits every state in `S`, has edge length at most
`S.card * (S.card - 1) ≤ S.card ^ 2`, and satisfies `M.sccGCD S ∣ edgeLen H`. -/
theorem exists_hamiltonian_closed_walk [Fintype Q] (M : UnaryXNFA Q) {q u : Q}
    (hu : u ∈ M.sccFinset q) :
    ∃ H : List Q, M.IsWalkList H ∧ H.head? = some u ∧ H.getLast? = some u ∧
      (∀ x ∈ H, x ∈ M.sccFinset q) ∧ (∀ v ∈ M.sccFinset q, v ∈ H) ∧
      edgeLen H ≤ (M.sccFinset q).card * ((M.sccFinset q).card - 1) ∧
      edgeLen H ≤ (M.sccFinset q).card ^ 2 ∧
      M.sccGCD (M.sccFinset q) ∣ edgeLen H := by
  classical
  set S := M.sccFinset q
  have hseg : ∀ a b : Q, a ∈ S → b ∈ S →
      ∃ p : List Q, M.IsWalkList p ∧ p.head? = some a ∧ p.getLast? = some b ∧
        (∀ x ∈ p, x ∈ S) ∧ edgeLen p ≤ S.card - 1 := by
    intro a b ha hb
    have hreach : M.Reach a b :=
      M.reach_trans ((M.mem_sccFinset q a).mp ha).2 ((M.mem_sccFinset q b).mp hb).1
    obtain ⟨p, hw, hh, hl, hnd, _⟩ := M.exists_nodup_walk_of_reach hreach
    have hmem : ∀ x ∈ p, x ∈ S := M.mem_scc_of_walk_endpoints hw hh hl ha hb
    have hplen : p.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card fun x hx => hmem x (List.mem_toFinset.mp hx)
    exact ⟨p, hw, hh, hl, hmem, by unfold edgeLen; omega⟩
  let vs := (S.erase u).toList
  have hvs_len : vs.length = S.card - 1 := by
    simp [vs, Finset.card_erase_of_mem hu]
  have hvs_mem : ∀ v ∈ vs, v ∈ S := fun v hv =>
    Finset.mem_of_mem_erase (Finset.mem_toList.mp hv)
  have hchain : ∀ (l : List Q) (a : Q), a ∈ S → (∀ v ∈ l, v ∈ S) →
      ∃ p : List Q, M.IsWalkList p ∧ p.head? = some a ∧ p.getLast? = some u ∧
        (∀ x ∈ p, x ∈ S) ∧ (∀ v ∈ l, v ∈ p) ∧
        edgeLen p ≤ (l.length + 1) * (S.card - 1) := by
    intro l
    induction l with
    | nil =>
        intro a ha _
        obtain ⟨p, hw, hh, hl, hmem, hle⟩ := hseg a u ha hu
        refine ⟨p, hw, hh, hl, hmem, fun _ hv => False.elim (List.not_mem_nil hv), ?_⟩
        simpa using hle
    | cons v vs' ih =>
        intro a ha hmem_l
        have hv : v ∈ S := hmem_l v List.mem_cons_self
        obtain ⟨p₁, hw₁, hh₁, hl₁, hmem₁, hle₁⟩ := hseg a v ha hv
        obtain ⟨p₂, hw₂, hh₂, hl₂, hmem₂, hvis₂, hle₂⟩ :=
          ih v hv (fun w hw => hmem_l w (List.mem_cons_of_mem v hw))
        have hp₁_ne : p₁ ≠ [] := List.ne_nil_of_length_pos hw₁.length_pos
        have hp₁_eq : p₁ = p₁.dropLast ++ [v] := by
          have hlast : p₁.getLast hp₁_ne = v := by
            rw [List.getLast?_eq_some_getLast hp₁_ne] at hl₁
            exact Option.some.inj hl₁
          conv_lhs => rw [← List.dropLast_append_getLast hp₁_ne, hlast]
        have hp₂_ne : p₂ ≠ [] := List.ne_nil_of_length_pos hw₂.length_pos
        rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨v', p₂', hp₂_eq⟩
        rw [hp₂_eq] at hh₂ hl₂ hw₂ hmem₂ hvis₂ hle₂
        simp only [List.head?, Option.some.injEq] at hh₂
        rw [hh₂] at hw₂ hl₂ hmem₂ hvis₂ hle₂
        let p := p₁.dropLast ++ v :: p₂'
        have hw_p : M.IsWalkList p := IsWalkList.append_mid (hp₁_eq ▸ hw₁) hw₂
        have hh_p : p.head? = some a := by
          cases hdl : p₁.dropLast with
          | nil =>
              rw [hdl, List.nil_append] at hp₁_eq
              rw [hp₁_eq] at hh₁
              simpa [p, hdl] using hh₁
          | cons b bs =>
              rw [hdl] at hp₁_eq
              rw [hp₁_eq] at hh₁
              simpa [p, hdl] using hh₁
        have hl_p : p.getLast? = some u := by
          rw [getLast?_append_cons_eq]
          exact hl₂
        have hmem_p : ∀ x ∈ p, x ∈ S := by
          intro x hx
          simp only [p, List.mem_append, List.mem_cons] at hx
          rcases hx with hx | rfl | hx
          · exact hmem₁ x (hp₁_eq.symm ▸ List.mem_append_left [v] hx)
          · exact hv
          · exact hmem₂ x (List.mem_cons_of_mem v hx)
        have hvis_p : ∀ w ∈ v :: vs', w ∈ p := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · simp [p]
          · have hw2 := hvis₂ w hw
            simp only [p, List.mem_append, List.mem_cons]
            rcases List.mem_cons.mp hw2 with rfl | hw2
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hw2)
        have hlen_p : edgeLen p ≤ ((v :: vs').length + 1) * (S.card - 1) := by
          have hp₁_len : p₁.length = p₁.dropLast.length + 1 := by
            conv_lhs => rw [hp₁_eq]
            simp
          have hp_len : p.length = p₁.dropLast.length + (p₂'.length + 1) := by
            simp [p]
          have hedge : edgeLen p = edgeLen p₁ + edgeLen (v :: p₂') := by
            unfold edgeLen
            rw [hp_len, hp₁_len]
            simp only [List.length_cons]
            omega
          rw [hedge]
          calc
            edgeLen p₁ + edgeLen (v :: p₂')
                ≤ (S.card - 1) + (vs'.length + 1) * (S.card - 1) := Nat.add_le_add hle₁ hle₂
            _ = ((v :: vs').length + 1) * (S.card - 1) := by
                simp only [List.length_cons]
                ring
        exact ⟨p, hw_p, hh_p, hl_p, hmem_p, hvis_p, hlen_p⟩
  cases hvs_eq : vs with
  | nil =>
      have hcard1 : S.card = 1 := by
        have : vs.length = 0 := by rw [hvs_eq]; rfl
        rw [hvs_len] at this
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
        omega
      refine ⟨[u], trivial, rfl, rfl, fun x hx => ?_, fun v hv => ?_, ?_, ?_, ?_⟩
      · simp only [List.mem_singleton] at hx
        exact hx ▸ hu
      · have hS_eq : S = {u} := Finset.card_eq_one.mp hcard1 |>.elim fun y hy => by
          have hu_y : u ∈ ({y} : Finset Q) := hy ▸ hu
          rw [Finset.mem_singleton] at hu_y
          subst hu_y
          exact hy
        rw [hS_eq, Finset.mem_singleton] at hv
        simp [hv]
      · simp [edgeLen]
      · simp [edgeLen]
      · simp [edgeLen]
  | cons v₀ vs' =>
      obtain ⟨H, hwH, hhH, hlH, hmemH, hvisH, hleH⟩ := hchain vs u hu hvs_mem
      have hle_prod : edgeLen H ≤ S.card * (S.card - 1) := by
        have hlen_vs : vs.length + 1 = S.card := by
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
          omega
        rwa [hlen_vs] at hleH
      have hle_sq : edgeLen H ≤ S.card ^ 2 := by
        calc
          edgeLen H ≤ S.card * (S.card - 1) := hle_prod
          _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
          _ = S.card ^ 2 := (sq S.card).symm
      refine ⟨H, hwH, hhH, hlH, hmemH, fun v hv => ?_, hle_prod, hle_sq,
        M.sccGCD_dvd_closed_walk hwH (hhH.trans hlH.symm) hmemH⟩
      by_cases hvu : v = u
      · subst hvu
        have hneH : H ≠ [] := List.ne_nil_of_length_pos hwH.length_pos
        have hh_mem : H.head hneH ∈ H := List.head_mem hneH
        rw [List.head?_eq_some_head hneH] at hhH
        exact Option.some.inj hhH ▸ hh_mem
      · exact hvisH v (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hvu, hv⟩))

/-- Collapses consecutive duplicates in a list. -/
def dedupConsec {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupConsec (y :: rest) else x :: dedupConsec (y :: rest)

/-- `dedupConsec` preserves head (when nonempty). -/
theorem dedupConsec_head? {α : Type*} [DecidableEq α] (l : List α) :
    (dedupConsec l).head? = l.head? := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y rest' =>
          simp only [dedupConsec]
          split_ifs with h
          · simpa [h] using ih
          · rfl

/-- `dedupConsec` preserves last element. -/
theorem dedupConsec_getLast? {α : Type*} [DecidableEq α] (l : List α) :
    (dedupConsec l).getLast? = l.getLast? := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y rest' =>
          simp only [dedupConsec]
          split_ifs with h
          · simpa using ih
          · have hne : dedupConsec (y :: rest') ≠ [] := by
              intro hnil
              have hh := dedupConsec_head? (y :: rest')
              rw [hnil] at hh
              simp at hh
            rcases List.exists_cons_of_ne_nil hne with ⟨z, zs, hdz⟩
            rw [hdz, List.getLast?_cons_cons, ← hdz, ih, List.getLast?_cons_cons]

/-- Membership in `dedupConsec l` equals membership in `l`. -/
theorem mem_dedupConsec_iff {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    a ∈ dedupConsec l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupConsec]
  | cons x rest ih =>
      cases rest with
      | nil => simp [dedupConsec]
      | cons y rest' =>
          simp only [dedupConsec]
          split_ifs with h
          · rw [ih]
            simp [h, List.mem_cons]
          · simp only [List.mem_cons]
            rw [ih]
            simp [List.mem_cons]

/-- The SCC-sequence skeleton of a walk `p`, obtained by mapping each vertex to its `sccFinset`
and collapsing consecutive duplicates. -/
noncomputable def sccSeq [Fintype Q] (M : UnaryXNFA Q) (p : List Q) : List (Finset Q) := by
  classical
  exact dedupConsec (p.map M.sccFinset)

/-- In a walk, if the first and last vertices lie in the same SCC `S`, then all vertices lie in
`S`, so `dedupConsec (p.map M.sccFinset)` cannot revisit an SCC after leaving it. -/
theorem sccSeq_nodup [Fintype Q] (M : UnaryXNFA Q) {p : List Q} (hw : M.IsWalkList p) :
    (M.sccSeq p).Nodup := by
  classical
  unfold sccSeq
  have hgen : ∀ (l : List Q), M.IsWalkList l →
      (∀ (S : Finset Q), (∃ x ∈ l, M.sccFinset x = S) →
        ∀ y ∈ l, M.sccFinset y = S → True) → True := fun _ _ _ => trivial
  -- Prove the general property for `dedupConsec (l.map f)`: no duplicate if equal values
  -- only appear in a single contiguous block, using `mem_scc_of_walk_endpoints`.
  have hno_revisit : ∀ (l : List Q), M.IsWalkList l →
      ∀ (i j k : ℕ) (hi : i < l.length) (hj : j < l.length) (hk : k < l.length),
        i < j → j < k →
        M.sccFinset (l[i]'hi) = M.sccFinset (l[k]'hk) →
        M.sccFinset (l[j]'hj) = M.sccFinset (l[i]'hi) := by
    intro l hwl i j k hi hj hk hij hjk hsame
    have hsplit1 : l = l.take i ++ l[i] :: l.drop (i + 1) := by
      have h1 := (List.take_append_drop (i + 1) l).symm
      rw [List.take_succ_eq_append_getElem hi, List.append_assoc] at h1
      exact h1
    let seg := (l.take (k + 1)).drop i
    have hk1 : k + 1 ≤ l.length := hk
    have hseg_len : seg.length = k - i + 1 := by
      simp [seg, List.length_drop, List.length_take, Nat.min_eq_left hk1]
      omega
    have hseg_split : l = l.take i ++ seg ++ l.drop (k + 1) := by
      have h1 : l.take (k + 1) = l.take i ++ seg := by
        rw [← List.take_append_drop i (l.take (k + 1)), List.take_take,
          Nat.min_eq_left (by omega : i ≤ k + 1)]
      conv_lhs => rw [← List.take_append_drop (k + 1) l, h1, List.append_assoc]
      rw [← List.append_assoc]
    have hseg_ne : seg ≠ [] := by intro h; rw [h, List.length_nil] at hseg_len; omega
    have hseg_hw : M.IsWalkList seg := by
      rcases List.exists_cons_of_ne_nil hseg_ne with ⟨s0, srest, hseq⟩
      have h1 : l = l.take i ++ s0 :: (srest ++ l.drop (k + 1)) := by
        conv_lhs => rw [hseg_split, hseq]
        simp [List.append_assoc]
      have hmid := (IsWalkList.split_mid (h1 ▸ hwl)).2
      have hlast_seg : seg = seg.dropLast ++ [seg.getLast hseg_ne] :=
        (List.dropLast_append_getLast hseg_ne).symm
      have h2 : seg ++ l.drop (k + 1) = seg.dropLast ++ seg.getLast hseg_ne :: l.drop (k + 1) := by
        conv_lhs => rw [hlast_seg]
        simp [List.append_assoc]
      have hmid2 : M.IsWalkList (seg.dropLast ++ seg.getLast hseg_ne :: l.drop (k + 1)) := by
        rw [← h2, hseq]
        exact hmid
      exact hlast_seg ▸ (IsWalkList.split_mid hmid2).1
    have hseg_hh : seg.head? = some l[i] := by
      have h0 : seg[0]'(by rw [hseg_len]; omega) = l[i] := by
        simp [seg, List.getElem_drop, List.getElem_take]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hseg_len]; omega), h0]
    have hseg_hl : seg.getLast? = some l[k] := by
      have hcl : (List.drop i (List.take (k + 1) l)).length = k - i + 1 := hseg_len
      have h1 : seg[seg.length - 1]'(by omega) = l[k] := by
        simp only [seg, List.getElem_drop, List.getElem_take]
        congr 1
        omega
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), h1]
    have hli_mem : l[i] ∈ M.sccFinset l[i] := M.self_mem_sccFinset l[i]
    have hlk_mem : l[k] ∈ M.sccFinset l[i] := by
      rw [hsame]
      exact M.self_mem_sccFinset l[k]
    have hlj_seg : l[j] ∈ seg := by
      have hidx : j - i < seg.length := by rw [hseg_len]; omega
      have hj_eq : seg[j - i]'hidx = l[j] := by
        simp only [seg, List.getElem_drop, List.getElem_take]
        congr 1
        omega
      rw [← hj_eq]
      exact List.getElem_mem hidx
    have hlj_mem := M.mem_scc_of_walk_endpoints hseg_hw hseg_hh hseg_hl hli_mem hlk_mem l[j] hlj_seg
    exact (M.sccFinset_eq_iff l[j] l[i]).mpr (M.sameSCC_symm ((M.mem_sccFinset l[i] l[j]).mp hlj_mem))
  have hdedup_nd : ∀ (xs : List (Finset Q)),
      (∀ (i j k : ℕ) (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length),
        i < j → j < k → xs[i]'hi = xs[k]'hk → xs[j]'hj = xs[i]'hi) →
      (dedupConsec xs).Nodup := by
    intro xs
    induction xs with
    | nil => intro _; simp [dedupConsec]
    | cons x rest ih =>
        intro hprop
        cases rest with
        | nil => simp [dedupConsec]
        | cons y rest' =>
            simp only [dedupConsec]
            have hrest : ∀ (i j k : ℕ) (hi : i < (y :: rest').length)
                (hj : j < (y :: rest').length) (hk : k < (y :: rest').length),
                i < j → j < k →
                (y :: rest')[i]'hi = (y :: rest')[k]'hk →
                (y :: rest')[j]'hj = (y :: rest')[i]'hi := by
              intro i j k hi hj hk hij hjk heq
              exact hprop (i + 1) (j + 1) (k + 1) (by simpa using hi) (by simpa using hj)
                (by simpa using hk) (by omega) (by omega) heq
            split_ifs with hxy
            · exact ih hrest
            · rw [List.nodup_cons]
              refine ⟨fun hx_mem => ?_, ih hrest⟩
              rw [mem_dedupConsec_iff] at hx_mem
              obtain ⟨k', hk', hgetk⟩ := List.mem_iff_getElem.mp hx_mem
              have hk1 : k' + 1 < (x :: y :: rest').length := by
                change k' < (y :: rest').length at hk'
                rw [List.length_cons]
                omega
              rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
              · simp at hgetk
                exact hxy hgetk.symm
              · have hbad := hprop 0 1 (k' + 1) (Nat.zero_lt_succ _)
                  (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hk1
                  Nat.zero_lt_one (Nat.succ_lt_succ hk'_pos) (by simpa using hgetk.symm)
                exact hxy (by simpa using hbad.symm)
  refine hdedup_nd (p.map M.sccFinset) ?_
  intro i j k hi hj hk hij hjk heq
  simp only [List.length_map] at hi hj hk
  simp only [List.getElem_map] at heq ⊢
  exact hno_revisit p hw i j k hi hj hk hij hjk heq

end UnaryXNFA

/-! ## Section 5: Chrobak Normal Form and Repaired Lemma 2 -/

/-- A single deterministic cycle in Chrobak normal form of positive length `len`. -/
structure ChrobakCycle where
  -- Number of states in this cycle.
  len : ℕ
  -- Positivity witness `0 < len`.
  len_pos : 0 < len
  -- Accepting predicate indexed by residue `Fin len`.
  accept : Fin len → Bool

/-- A unary XNFA in Chrobak normal form: a deterministic tail `0 .. tailLen` together with a
list of disjoint cycles attached to state `tailLen`. -/
structure ChrobakNormalFormXNFA where
  -- Index of the final state of the deterministic tail (`tailLen + 1` tail states).
  tailLen : ℕ
  -- Accepting-state predicate on the deterministic tail.
  tailAccept : Fin (tailLen + 1) → Bool
  -- Disjoint deterministic cycles entered from the end of the tail.
  cycles : List ChrobakCycle

/-- State space of a `ChrobakNormalFormXNFA`: either a tail state `0 .. tailLen` or a state
`(idx, h)` on cycle `idx`. -/
inductive ChrobakState (tailLen : ℕ) (cycles : List ChrobakCycle) : Type where
  -- Tail state `0 ≤ i ≤ tailLen`.
  | tail : Fin (tailLen + 1) → ChrobakState tailLen cycles
  -- Cycle state `(idx, h)` in `cycles[idx]`.
  | cycle (idx : Fin cycles.length) : Fin (cycles[idx]).len → ChrobakState tailLen cycles
  deriving DecidableEq

-- Explicit `Equiv` between `ChrobakState` and a finite sum-sigma type, yielding `Fintype`.
private def chrobakStateEquiv (tailLen : ℕ) (cycles : List ChrobakCycle) :
    ChrobakState tailLen cycles ≃
      Fin (tailLen + 1) ⊕ Σ idx : Fin cycles.length, Fin (cycles[idx]).len where
  toFun
    | .tail i => Sum.inl i
    | .cycle idx h => Sum.inr ⟨idx, h⟩
  invFun
    | Sum.inl i => .tail i
    | Sum.inr ⟨idx, h⟩ => .cycle idx h
  left_inv
    | .tail _ => rfl
    | .cycle _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

instance (tailLen : ℕ) (cycles : List ChrobakCycle) :
    Fintype (ChrobakState tailLen cycles) :=
  Fintype.ofEquiv _ (chrobakStateEquiv tailLen cycles).symm

/-- Exact state count of `ChrobakState tailLen cycles`: `tailLen + 1 + ∑ c ∈ cycles, c.len`. -/
theorem chrobakState_card (tailLen : ℕ) (cycles : List ChrobakCycle) :
    Fintype.card (ChrobakState tailLen cycles) =
      tailLen + 1 + (cycles.map (·.len)).sum := by
  rw [Fintype.card_congr (chrobakStateEquiv tailLen cycles), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  congr 1
  clear tailLen
  let succEquiv : ∀ n : ℕ, Fin (n + 1) ≃ Unit ⊕ Fin n := fun n =>
    { toFun := fun i => if h : i.val = 0 then Sum.inl () else Sum.inr ⟨i.val - 1, by omega⟩
      invFun := fun
        | Sum.inl () => ⟨0, Nat.succ_pos _⟩
        | Sum.inr j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      left_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h]; ext; exact h.symm
        · simp [h]; ext; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
      right_inv := fun x => by rcases x with ⟨⟩ | j <;> simp }
  have hsum : ∀ (l : List ChrobakCycle),
      ∑ idx : Fin l.length, (l[idx]).len = (l.map (·.len)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons c cs ih =>
        refine (Fintype.sum_equiv (succEquiv cs.length)
          (fun idx : Fin (c :: cs).length => ((c :: cs)[idx]).len)
          (fun x => match x with
            | Sum.inl () => c.len
            | Sum.inr j => (cs[j]).len) (by
          intro i
          change ((c :: cs)[i]).len = match (if h : i.val = 0 then Sum.inl ()
            else Sum.inr ⟨i.val - 1, by omega⟩ : Unit ⊕ Fin cs.length) with
            | Sum.inl () => c.len
            | Sum.inr j => (cs[j]).len
          split_ifs with h
          · simp [h]
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
            simp [hm])).trans ?_
        rw [Fintype.sum_sum_type, Fintype.sum_unique, ih, List.map_cons, List.sum_cons]
  exact hsum cycles

namespace ChrobakNormalFormXNFA

/-- Converts a `ChrobakNormalFormXNFA` into a concrete `UnaryXNFA`. -/
def toUnaryXNFA (C : ChrobakNormalFormXNFA) : UnaryXNFA (ChrobakState C.tailLen C.cycles) where
  start := .tail ⟨0, Nat.succ_pos _⟩
  step q q' :=
    match q, q' with
    | .tail i, .tail j => decide (i.val < C.tailLen ∧ j.val = i.val + 1)
    | .tail i, .cycle _ h => decide (i.val = C.tailLen ∧ h.val = 0)
    | .cycle idx h, .cycle idx' h' =>
        if hidx : idx = idx' then
          decide (h'.val = (h.val + 1) % (C.cycles[idx]).len)
        else false
    | .cycle _ _, .tail _ => false
  accept q :=
    match q with
    | .tail i => C.tailAccept i
    | .cycle idx h => (C.cycles[idx]).accept h

/-- Stepping from a cycle state `(idx, h)` for `k` steps reaches `(idx, (h + k) % len)` with
multiplicity `1` and `0` elsewhere. -/
theorem pathCount_cycle (C : ChrobakNormalFormXNFA) (idx : Fin C.cycles.length)
    (h : Fin (C.cycles[idx]).len) (k : ℕ) (q' : ChrobakState C.tailLen C.cycles) :
    C.toUnaryXNFA.pathCount (.cycle idx h) k q' =
      if q' = .cycle idx ⟨(h.val + k) % (C.cycles[idx]).len,
          Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 := by
  induction k generalizing h with
  | zero =>
      simp only [UnaryXNFA.pathCount_zero, Nat.add_zero,
        Nat.mod_eq_of_lt h.isLt, Fin.eta, eq_comm]
  | succ k ih =>
      rw [UnaryXNFA.pathCount_succ]
      let h1 : Fin (C.cycles[idx]).len :=
        ⟨(h.val + 1) % (C.cycles[idx]).len, Nat.mod_lt _ (C.cycles[idx]).len_pos⟩
      rw [Finset.sum_eq_single (.cycle idx h1)]
      · have hstep : C.toUnaryXNFA.step (.cycle idx h) (.cycle idx h1) = true := by
          simp [toUnaryXNFA, h1]
        simp only [hstep, ↓reduceIte, ih h1]
        have hmod : (h1.val + k) % (C.cycles[idx]).len =
            (h.val + (k + 1)) % (C.cycles[idx]).len := by
          dsimp only [h1]
          rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
        simp_rw [hmod]
      · intro r _ hr
        cases r with
        | tail _ => simp [toUnaryXNFA]
        | cycle idx' h' =>
            by_cases hidx : idx = idx'
            · subst hidx
              have hne : h'.val ≠ h1.val := fun heq => hr (congrArg (ChrobakState.cycle idx)
                (Fin.ext heq))
              have hstep : C.toUnaryXNFA.step (.cycle idx h) (.cycle idx h') = false := by
                simp only [toUnaryXNFA, ↓reduceDIte, decide_eq_false_iff_not]
                exact hne
              simp [hstep]
            · simp [toUnaryXNFA, hidx]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))

/-- Stepping from tail state `i` for `k ≤ C.tailLen - i` steps lands deterministically on
`tail (i + k)` with multiplicity `1`. -/
theorem pathCount_tail_le (C : ChrobakNormalFormXNFA) (i : Fin (C.tailLen + 1)) (k : ℕ)
    (hk : i.val + k ≤ C.tailLen) (q' : ChrobakState C.tailLen C.cycles) :
    C.toUnaryXNFA.pathCount (.tail i) k q' =
      if q' = .tail ⟨i.val + k, by omega⟩ then 1 else 0 := by
  induction k generalizing i with
  | zero =>
      simp only [UnaryXNFA.pathCount_zero, Nat.add_zero, Fin.eta, eq_comm]
  | succ k ih =>
      rw [UnaryXNFA.pathCount_succ]
      let i1 : Fin (C.tailLen + 1) := ⟨i.val + 1, by omega⟩
      rw [Finset.sum_eq_single (.tail i1)]
      · have hstep : C.toUnaryXNFA.step (.tail i) (.tail i1) = true := by
          simp [toUnaryXNFA, i1]
          omega
        simp only [hstep, ↓reduceIte, ih i1 (by simp [i1]; omega)]
        congr 1
        congr 1
        exact congrArg ChrobakState.tail (Fin.ext (by simp [i1]; omega))
      · intro r _ hr
        cases r with
        | tail j =>
            have hne : j.val ≠ i.val + 1 := fun heq => hr (congrArg ChrobakState.tail
              (Fin.ext heq))
            have hstep : C.toUnaryXNFA.step (.tail i) (.tail j) = false := by
              simp only [toUnaryXNFA, decide_eq_false_iff_not]
              intro h
              exact hne h.2
            simp [hstep]
        | cycle idx h =>
            have hstep : C.toUnaryXNFA.step (.tail i) (.cycle idx h) = false := by
              simp only [toUnaryXNFA, decide_eq_false_iff_not]
              intro h1
              omega
            simp [hstep]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))

/-- Closed-form accepting path count of `C.toUnaryXNFA` on short inputs `z ≤ C.tailLen`. -/
theorem acceptPathCount_tail (C : ChrobakNormalFormXNFA) {z : ℕ} (hz : z ≤ C.tailLen) :
    C.toUnaryXNFA.acceptPathCount z = if C.tailAccept ⟨z, by omega⟩ then 1 else 0 := by
  unfold UnaryXNFA.acceptPathCount UnaryXNFA.acceptPathCountFrom
  rw [Finset.sum_eq_single (.tail ⟨z, by omega⟩)]
  · change (if C.toUnaryXNFA.accept (.tail ⟨z, by omega⟩) = true then
      C.toUnaryXNFA.pathCount (.tail ⟨0, Nat.succ_pos _⟩) z (.tail ⟨z, by omega⟩) else 0) = _
    rw [C.pathCount_tail_le ⟨0, Nat.succ_pos _⟩ z (by simp [hz])]
    simp [toUnaryXNFA]
  · intro r _ hr
    change (if C.toUnaryXNFA.accept r = true then
      C.toUnaryXNFA.pathCount (.tail ⟨0, Nat.succ_pos _⟩) z r else 0) = 0
    rw [C.pathCount_tail_le ⟨0, Nat.succ_pos _⟩ z (by simp [hz])]
    have hne : r ≠ .tail ⟨z, by omega⟩ := hr
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Closed-form accepting path count of `C.toUnaryXNFA` on long inputs `C.tailLen < z`:
each cycle `idx` contributes `1` iff `(z - (C.tailLen + 1)) % len` is accepting on cycle `idx`. -/
theorem acceptPathCount_cycle (C : ChrobakNormalFormXNFA) {z : ℕ} (hz : C.tailLen < z) :
    C.toUnaryXNFA.acceptPathCount z =
      ∑ idx : Fin C.cycles.length,
        if (C.cycles[idx]).accept
            ⟨(z - (C.tailLen + 1)) % (C.cycles[idx]).len,
              Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 := by
  simp only [Fin.getElem_fin]
  unfold UnaryXNFA.acceptPathCount UnaryXNFA.acceptPathCountFrom
  set off := z - (C.tailLen + 1)
  have hz_eq : z = C.tailLen + (1 + off) := by omega
  let endTail : ChrobakState C.tailLen C.cycles := .tail ⟨C.tailLen, Nat.lt_succ_self _⟩
  have hpath_tail : ∀ r : ChrobakState C.tailLen C.cycles,
      C.toUnaryXNFA.pathCount (.tail ⟨0, Nat.succ_pos _⟩) z r =
        C.toUnaryXNFA.pathCount endTail (1 + off) r := by
    intro r
    conv_lhs => rw [hz_eq, UnaryXNFA.pathCount_add]
    rw [Finset.sum_eq_single endTail]
    · have h1 : C.toUnaryXNFA.pathCount (.tail ⟨0, Nat.succ_pos _⟩) C.tailLen endTail = 1 := by
        rw [C.pathCount_tail_le ⟨0, Nat.succ_pos _⟩ C.tailLen (by simp)]
        simp [endTail]
      rw [h1, Nat.one_mul]
    · intro s _ hs
      rw [C.pathCount_tail_le ⟨0, Nat.succ_pos _⟩ C.tailLen (by simp)]
      have hne : s ≠ endTail := hs
      simp [endTail, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hpath_end : ∀ r : ChrobakState C.tailLen C.cycles,
      C.toUnaryXNFA.pathCount endTail (1 + off) r =
        ∑ idx : Fin C.cycles.length,
          if r = .cycle idx ⟨off % (C.cycles[idx]).len,
              Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 := by
    intro r
    have h1off : 1 + off = Nat.succ off := Nat.add_comm 1 off
    rw [h1off, UnaryXNFA.pathCount_succ]
    have hstep_only : ∀ s : ChrobakState C.tailLen C.cycles,
        (if C.toUnaryXNFA.step endTail s then C.toUnaryXNFA.pathCount s off r else 0) =
          match s with
          | .tail _ => 0
          | .cycle idx h =>
              if h.val = 0 then
                if r = .cycle idx ⟨off % (C.cycles[idx]).len,
                    Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0
              else 0 := by
      intro s
      cases s with
      | tail j =>
          have hst : C.toUnaryXNFA.step endTail (.tail j) = false := by
            simp [toUnaryXNFA, endTail]
          simp [hst]
      | cycle idx h =>
          by_cases h0 : h.val = 0
          · have hst : C.toUnaryXNFA.step endTail (.cycle idx h) = true := by
              simp [toUnaryXNFA, endTail, h0]
            simp [hst, h0, C.pathCount_cycle idx h off r]
          · have hst : C.toUnaryXNFA.step endTail (.cycle idx h) = false := by
              simp [toUnaryXNFA, endTail, h0]
            simp [hst, h0]
    simp_rw [hstep_only]
    have hsum_eq :
        (∑ q : ChrobakState C.tailLen C.cycles, match q with
          | ChrobakState.tail _ => 0
          | ChrobakState.cycle idx h =>
              if h.val = 0 then if r = ChrobakState.cycle idx ⟨off % (C.cycles[idx]).len,
                  Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 else 0) =
        ∑ x : Fin (C.tailLen + 1) ⊕ Σ idx : Fin C.cycles.length, Fin (C.cycles[idx]).len,
          Sum.elim (fun (_ : Fin (C.tailLen + 1)) => 0)
            (fun p : Σ idx : Fin C.cycles.length, Fin (C.cycles[idx]).len =>
              if p.2.val = 0 then if r = ChrobakState.cycle p.1 ⟨off % (C.cycles[p.1]).len,
                  Nat.mod_lt _ (C.cycles[p.1]).len_pos⟩ then 1 else 0 else 0) x :=
      Fintype.sum_equiv (chrobakStateEquiv C.tailLen C.cycles) _ _ (fun q => by cases q <;> rfl)
    rw [hsum_eq, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hzero : ∑ _x : Fin (C.tailLen + 1), (0 : ℕ) = 0 := Finset.sum_const_zero
    rw [hzero, Nat.zero_add, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single ⟨0, (C.cycles[idx]).len_pos⟩]
    · simp
    · intro h _ hne
      have hv : h.val ≠ 0 := fun h0 => hne (Fin.ext h0)
      simp [hv]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  calc
    ∑ q' : ChrobakState C.tailLen C.cycles,
        (if C.toUnaryXNFA.accept q' = true then
          C.toUnaryXNFA.pathCount (.tail ⟨0, Nat.succ_pos _⟩) z q' else 0)
        = ∑ q' : ChrobakState C.tailLen C.cycles,
            (if C.toUnaryXNFA.accept q' = true then
              ∑ idx : Fin C.cycles.length,
                if q' = .cycle idx ⟨off % (C.cycles[idx]).len,
                    Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0
            else 0) := by
          refine Finset.sum_congr rfl fun q' _ => ?_
          rw [hpath_tail, hpath_end]
    _ = ∑ q' : ChrobakState C.tailLen C.cycles, ∑ idx : Fin C.cycles.length,
          if q' = .cycle idx ⟨off % (C.cycles[idx]).len,
              Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then
            (if (C.cycles[idx]).accept ⟨off % (C.cycles[idx]).len,
                Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0)
          else 0 := by
          refine Finset.sum_congr rfl fun q' _ => ?_
          by_cases hacc : C.toUnaryXNFA.accept q' = true
          · rw [show (if C.toUnaryXNFA.accept q' = true then
                ∑ idx : Fin C.cycles.length,
                  if q' = .cycle idx ⟨off % (C.cycles[idx]).len,
                      Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 else 0) =
                ∑ idx : Fin C.cycles.length,
                  if q' = .cycle idx ⟨off % (C.cycles[idx]).len,
                      Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 by simp [hacc]]
            refine Finset.sum_congr rfl fun idx _ => ?_
            by_cases heq : q' = .cycle idx ⟨off % (C.cycles[idx]).len,
                Nat.mod_lt _ (C.cycles[idx]).len_pos⟩
            · subst heq
              simp only [toUnaryXNFA] at hacc
              simp [Fin.getElem_fin] at hacc ⊢
              simp [hacc]
            · simp [Fin.getElem_fin] at heq ⊢
              simp [heq]
          · rw [show (if C.toUnaryXNFA.accept q' = true then
                ∑ idx : Fin C.cycles.length,
                  if q' = .cycle idx ⟨off % (C.cycles[idx]).len,
                      Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 else 0) = 0 by
                simp [hacc]]
            symm
            refine Finset.sum_eq_zero fun idx _ => ?_
            by_cases heq : q' = .cycle idx ⟨off % (C.cycles[idx]).len,
                Nat.mod_lt _ (C.cycles[idx]).len_pos⟩
            · subst heq
              simp only [toUnaryXNFA] at hacc
              simp [Fin.getElem_fin] at hacc ⊢
              simp [hacc]
            · simp [Fin.getElem_fin] at heq ⊢
              simp [heq]
    _ = ∑ idx : Fin C.cycles.length, ∑ q' : ChrobakState C.tailLen C.cycles,
          if q' = .cycle idx ⟨off % (C.cycles[idx]).len,
              Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then
            (if (C.cycles[idx]).accept ⟨off % (C.cycles[idx]).len,
                Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0)
          else 0 := Finset.sum_comm
    _ = ∑ idx : Fin C.cycles.length,
          if (C.cycles[idx]).accept ⟨off % (C.cycles[idx]).len,
              Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          let target : ChrobakState C.tailLen C.cycles :=
            .cycle idx ⟨off % (C.cycles[idx]).len, Nat.mod_lt _ (C.cycles[idx]).len_pos⟩
          rw [Finset.sum_eq_single target]
          · simp [target]
          · intro q' _ hne
            simp [target] at hne ⊢
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))

end ChrobakNormalFormXNFA

/-! ## Section 5b: Block-Chain Decomposition, Periodicity, and Chrobak Reductions -/

namespace UnaryXNFA

variable {Q : Type}

/-- Concatenates two walks meeting at the same endpoint (`p₁.getLast? = p₂.head?`). -/
def joinWalk (p₁ p₂ : List Q) : List Q :=
  p₁.dropLast ++ p₂

/-- Specification of `joinWalk`: preserves walk validity, endpoints, edge sum, and vertices. -/
theorem joinWalk_spec {M : UnaryXNFA Q} {p₁ p₂ : List Q}
    (hw₁ : M.IsWalkList p₁) (hw₂ : M.IsWalkList p₂) (hjoin : p₁.getLast? = p₂.head?) :
    M.IsWalkList (joinWalk p₁ p₂) ∧
      (joinWalk p₁ p₂).head? = p₁.head? ∧
      (joinWalk p₁ p₂).getLast? = p₂.getLast? ∧
      edgeLen (joinWalk p₁ p₂) = edgeLen p₁ + edgeLen p₂ ∧
      (∀ x ∈ joinWalk p₁ p₂, x ∈ p₁ ∨ x ∈ p₂) := by
  have hne₁ : p₁ ≠ [] := List.ne_nil_of_length_pos hw₁.length_pos
  have hne₂ : p₂ ≠ [] := List.ne_nil_of_length_pos hw₂.length_pos
  rcases List.exists_cons_of_ne_nil hne₂ with ⟨v, vs, rfl⟩
  have hl₁ : p₁.getLast? = some v := hjoin
  have hp₁ : p₁ = p₁.dropLast ++ [v] := by
    have hlast : p₁.getLast hne₁ = v := by
      rw [List.getLast?_eq_some_getLast hne₁] at hl₁
      exact Option.some.inj hl₁
    conv_lhs => rw [← List.dropLast_append_getLast hne₁, hlast]
  have hjw : joinWalk p₁ (v :: vs) = p₁.dropLast ++ v :: vs := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact IsWalkList.append_mid (hp₁ ▸ hw₁) hw₂
  · cases hdl : p₁.dropLast with
    | nil =>
        rw [hdl, List.nil_append] at hp₁
        rw [hjw, hdl, List.nil_append, hp₁]
        rfl
    | cons a as =>
        rw [hdl] at hp₁
        conv_rhs => rw [hp₁]
        simp [hjw, hdl]
  · rw [hjw, getLast?_append_cons_eq]
  · simp only [joinWalk, edgeLen, List.length_append, List.length_dropLast]
    have h1 := hw₁.length_pos
    have h2 : 0 < (v :: vs).length := List.length_pos_of_ne_nil hne₂
    omega
  · intro x hx
    rw [hjw, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Or.inl (List.dropLast_subset _ hx)
    · exact Or.inr hx

/-- Boolean test whether SCC `S` contains at least one simple cycle. -/
noncomputable def isNonTrivialSCC [Fintype Q] (M : UnaryXNFA Q) (S : Finset Q) : Bool := by
  classical
  exact decide (M.sccCycleLengths S).Nonempty

/-- Any SCC of cardinality `≥ 2` contains a simple cycle. -/
theorem nonempty_sccCycleLengths_of_two_le_card [Fintype Q] (M : UnaryXNFA Q) {q : Q}
    (hcard : 2 ≤ (M.sccFinset q).card) :
    (M.sccCycleLengths (M.sccFinset q)).Nonempty := by
  classical
  set S := M.sccFinset q
  have hq : q ∈ S := M.self_mem_sccFinset q
  have herase : (S.erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hq]
    omega
  obtain ⟨v, hv⟩ := herase
  have hvS : v ∈ S := Finset.mem_of_mem_erase hv
  have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
  have h1 : M.Reach q v := ((M.mem_sccFinset q q).mp hq).2 |> fun h =>
    M.reach_trans h ((M.mem_sccFinset q v).mp hvS).1
  have h2 : M.Reach v q := ((M.mem_sccFinset q v).mp hvS).2
  obtain ⟨p₁, hw₁, hh₁, hl₁, _, _⟩ := M.exists_nodup_walk_of_reach h1
  obtain ⟨p₂, hw₂, hh₂, hl₂, _, _⟩ := M.exists_nodup_walk_of_reach h2
  have hmem₁ : ∀ x ∈ p₁, x ∈ S := M.mem_scc_of_walk_endpoints hw₁ hh₁ hl₁ hq hvS
  have hmem₂ : ∀ x ∈ p₂, x ∈ S := M.mem_scc_of_walk_endpoints hw₂ hh₂ hl₂ hvS hq
  have hp₁_len : 2 ≤ p₁.length := by
    by_contra hlt
    have h1 : p₁.length = 1 := by have := hw₁.length_pos; omega
    rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
    simp at hh₁ hl₁
    exact hvq (hl₁.symm.trans hh₁)
  have hp₂_len : 2 ≤ p₂.length := by
    by_contra hlt
    have h1 : p₂.length = 1 := by have := hw₂.length_pos; omega
    rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
    simp at hh₂ hl₂
    exact hvq (hh₂.symm.trans hl₂)
  let w := joinWalk p₁ p₂
  obtain ⟨hw_walk, hw_hh, hw_hl, hw_edge, hw_sub⟩ := joinWalk_spec hw₁ hw₂ (hl₁.trans hh₂.symm)
  have hw_mem : ∀ x ∈ w, x ∈ S := fun x hx => by
    rcases hw_sub x hx with hx | hx
    · exact hmem₁ x hx
    · exact hmem₂ x hx
  obtain ⟨σ, cs, hσ_hw, hσ_nd, hσ_hh, hσ_hl, _, hcs, heq_len⟩ :=
    M.peel_walk_in_scc S w.length w rfl hw_walk hw_mem
  have hσ_edge0 : edgeLen σ = 0 := by
    have hσ_ne : σ ≠ [] := List.ne_nil_of_length_pos hσ_hw.length_pos
    rcases List.exists_cons_of_ne_nil hσ_ne with ⟨a, as, rfl⟩
    cases as with
    | nil => simp [edgeLen]
    | cons b bs =>
        exfalso
        have hhead : (a :: b :: bs).head? = some a := rfl
        have hlast : (a :: b :: bs).getLast? = some ((b :: bs).getLast (by simp)) := by
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]
        have hclosed : w.head? = w.getLast? := (hw_hh.trans hh₁).trans (hw_hl.trans hl₂).symm
        have ha_eq : a = (b :: bs).getLast (by simp) :=
          Option.some.inj (hhead.symm.trans (hσ_hh.trans (hclosed.trans hσ_hl.symm) |>.trans hlast))
        exact (List.nodup_cons.mp hσ_nd).1 (ha_eq ▸ List.getLast_mem _)
  have hcs_ne : cs ≠ [] := by
    intro hnil
    rw [hnil, List.map_nil, List.sum_nil, hσ_edge0, Nat.zero_add, hw_edge] at heq_len
    have h1 : 1 ≤ edgeLen p₁ := by unfold edgeLen; omega
    have h2 : 1 ≤ edgeLen p₂ := by unfold edgeLen; omega
    omega
  rcases List.exists_cons_of_ne_nil hcs_ne with ⟨c, _, hce⟩
  have hc : M.IsSimpleCycleIn S c := hcs c (hce ▸ List.mem_cons_self)
  exact ⟨edgeLen c, (M.mem_sccCycleLengths S (edgeLen c)).mpr ⟨c, hc, rfl⟩⟩

/-- An SCC `M.sccFinset q` is non-trivial iff `S.card ≥ 2` or `q` has a self-loop. -/
theorem nonempty_sccCycleLengths_iff [Fintype Q] (M : UnaryXNFA Q) (q : Q) :
    (M.sccCycleLengths (M.sccFinset q)).Nonempty ↔
      2 ≤ (M.sccFinset q).card ∨ M.step q q = true := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨c, hc, _⟩ := (M.mem_sccCycleLengths (M.sccFinset q) l).mp hl
    by_cases h2 : 2 ≤ (M.sccFinset q).card
    · exact Or.inl h2
    · right
      have hpos : 1 ≤ (M.sccFinset q).card := Finset.card_pos.mpr ⟨q, M.self_mem_sccFinset q⟩
      have hcard1 : (M.sccFinset q).card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      have hqy : q ∈ ({y} : Finset Q) := hy ▸ M.self_mem_sccFinset q
      rw [Finset.mem_singleton] at hqy
      subst hqy
      rcases hc with ⟨⟨hwc, hlenc, _, _⟩, hmemc⟩
      have h0 : c[0]'(by omega) = q := by
        have hm : c[0]'(by omega) ∈ M.sccFinset q := hmemc _ (List.getElem_mem _)
        rw [hy, Finset.mem_singleton] at hm
        exact hm
      have h1 : c[1]'(by omega) = q := by
        have hm : c[1]'(by omega) ∈ M.sccFinset q := hmemc _ (List.getElem_mem _)
        rw [hy, Finset.mem_singleton] at hm
        exact hm
      have hstep : M.step (c[0]'(by omega)) (c[1]'(by omega)) = true := by
        rcases c with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at hlenc
        · simp at hlenc
        · exact hwc.1
      rwa [h0, h1] at hstep
  · rintro (h2 | hself)
    · exact M.nonempty_sccCycleLengths_of_two_le_card h2
    · refine ⟨1, (M.mem_sccCycleLengths (M.sccFinset q) 1).mpr ⟨[q, q], ?_, rfl⟩⟩
      refine ⟨⟨⟨hself, trivial⟩, by simp, rfl, by simp⟩, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact M.self_mem_sccFinset _
      · exact M.self_mem_sccFinset _

/-- Every walk inside a trivial SCC has length `1` (`edgeLen = 0`). -/
theorem walk_in_trivial_scc_eq [Fintype Q] (M : UnaryXNFA Q) {q u : Q}
    (htriv : ¬ (M.sccCycleLengths (M.sccFinset q)).Nonempty)
    {p : List Q} (hw : M.IsWalkList p) (hh : p.head? = some u)
    (hmem : ∀ x ∈ p, x ∈ M.sccFinset q) :
    p = [q] ∧ u = q := by
  have hiff := (M.nonempty_sccCycleLengths_iff q).not.mp htriv
  push Not at hiff
  have hpos : 1 ≤ (M.sccFinset q).card := Finset.card_pos.mpr ⟨q, M.self_mem_sccFinset q⟩
  have hcard1 : (M.sccFinset q).card = 1 := by omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
  have hqy : q ∈ ({y} : Finset Q) := hy ▸ M.self_mem_sccFinset q
  rw [Finset.mem_singleton] at hqy
  subst hqy
  have hlen1 : p.length = 1 := by
    by_contra hne
    have h2 : 2 ≤ p.length := by have := hw.length_pos; omega
    rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at h2
    · simp at h2
    · have ha : a = q := by
        have hm := hmem a List.mem_cons_self
        rw [hy, Finset.mem_singleton] at hm
        exact hm
      have hb : b = q := by
        have hm := hmem b (List.mem_cons_of_mem a List.mem_cons_self)
        rw [hy, Finset.mem_singleton] at hm
        exact hm
      have hst : M.step q q = true := by simpa [ha, hb] using hw.1
      exact hiff.2 hst
  rcases List.length_eq_one_iff.mp hlen1 with ⟨a, rfl⟩
  have ha : a = q := by
    have hm := hmem a List.mem_cons_self
    rw [hy, Finset.mem_singleton] at hm
    exact hm
  subst ha
  simp at hh
  exact ⟨rfl, hh.symm⟩

/-- Splits a walk into its maximal contiguous blocks of equal `M.sccFinset`. -/
noncomputable def sccBlocks [Fintype Q] (M : UnaryXNFA Q) : List Q → List (List Q)
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest => by
      classical
      exact if M.sccFinset x = M.sccFinset y then
        match M.sccBlocks (y :: rest) with
        | [] => [[x]]
        | b :: bs => (x :: b) :: bs
      else [x] :: M.sccBlocks (y :: rest)

/-- Head state of a nonempty walk block (safe helper for block-chain proofs). -/
def blockHead {α : Type*} (d : α) : List α → α
  | [] => d
  | x :: _ => x

/-- Last state of a nonempty walk block. -/
def blockLast {α : Type*} (d : α) : List α → α
  | [] => d
  | [x] => x
  | _ :: y :: xs => blockLast d (y :: xs)

/-- On a nonempty walk block, `b.head? = some (blockHead d b)`. -/
theorem blockHead_eq_head? {α : Type*} (d : α) {b : List α} (hb : b ≠ []) :
    b.head? = some (blockHead d b) := by
  cases b with
  | nil => exact absurd rfl hb
  | cons x xs => rfl

/-- On a nonempty walk block, `b.getLast? = some (blockLast d b)`. -/
theorem blockLast_eq_getLast? {α : Type*} (d : α) {b : List α} (hb : b ≠ []) :
    b.getLast? = some (blockLast d b) := by
  induction b with
  | nil => exact absurd rfl hb
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          rw [List.getLast?_cons_cons]
          exact ih (by simp)

/-- Valid block-chain decomposition of a walk into SCC segments. -/
structure IsBlockChain [Fintype Q] (M : UnaryXNFA Q) (B : List (List Q)) : Prop where
  nonempty : B ≠ []
  blocks_valid : ∀ b ∈ B, b ≠ [] ∧ M.IsWalkList b ∧
    ∀ x ∈ b, M.sccFinset x = M.sccFinset (blockHead M.start b)
  links : ∀ (i : ℕ) (hi : i + 1 < B.length),
    M.step (blockLast M.start (B[i]'(by omega))) (blockHead M.start (B[i + 1]'hi)) = true
  sccs_nodup : (B.map (fun b => M.sccFinset (blockHead M.start b))).Nodup

/-- Signature `(SCC, first state, last state)` of each block in a block chain. -/
noncomputable def blockSignature [Fintype Q] (M : UnaryXNFA Q) (B : List (List Q)) :
    List (Finset Q × Q × Q) :=
  B.map (fun b => (M.sccFinset (blockHead M.start b), blockHead M.start b, blockLast M.start b))

/-- Total edge length of `B.flatten` equals `(B.length - 1) + (B.map edgeLen).sum`. -/
theorem IsBlockChain.edgeLen_flatten [Fintype Q] {M : UnaryXNFA Q} {B : List (List Q)}
    (hB : M.IsBlockChain B) :
    edgeLen B.flatten = (B.length - 1) + (B.map edgeLen).sum := by
  have hne_all : ∀ l : List (List Q), (∀ b ∈ l, b ≠ []) → l ≠ [] →
      edgeLen l.flatten = (l.length - 1) + (l.map edgeLen).sum := by
    intro l hb hne
    induction l with
    | nil => exact absurd rfl hne
    | cons b bs ih =>
        cases bs with
        | nil => simp [edgeLen]
        | cons b2 bs2 =>
            have hb_ne := hb b List.mem_cons_self
            have hih := ih (fun x hx => hb x (List.mem_cons_of_mem b hx)) (by simp)
            have hflat_len : ((b2 :: bs2).flatten).length ≥ 1 := by
              have hb2_ne := hb b2 (List.mem_cons_of_mem b List.mem_cons_self)
              cases b2 with
              | nil => exact absurd rfl hb2_ne
              | cons z zs => simp
            have hflat_len : ((b2 :: bs2).flatten).length ≥ 1 := by
              have hb2_ne := hb b2 (List.mem_cons_of_mem b List.mem_cons_self)
              cases b2 with
              | nil => exact absurd rfl hb2_ne
              | cons z zs => simp
            have hb_len : b.length ≥ 1 := List.length_pos_of_ne_nil hb_ne
            unfold edgeLen at hih ⊢
            simp only [List.flatten_cons, List.length_append, List.length_cons,
              List.map_cons, List.sum_cons] at hflat_len hih ⊢
            omega
  exact hne_all B (fun b hb => (hB.blocks_valid b hb).1) hB.nonempty

private theorem isWalkList_append_of_step {M : UnaryXNFA Q} {a b : List Q}
    (ha : a ≠ []) (hb : b ≠ []) (hwa : M.IsWalkList a) (hwb : M.IsWalkList b)
    (hst : M.step (blockLast M.start a) (blockHead M.start b) = true) :
    M.IsWalkList (a ++ b) := by
  rcases List.exists_cons_of_ne_nil hb with ⟨y, ys, rfl⟩
  simp only [blockHead] at hst
  induction a with
  | nil => exact absurd rfl ha
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp only [blockLast] at hst
          exact ⟨hst, hwb⟩
      | cons x2 xs2 =>
          exact ⟨hwa.1, ih (by simp) hwa.2 (by simpa [blockLast] using hst)⟩

/-- Flattening a valid block chain yields a valid walk with matching endpoints and `sccSeq`. -/
theorem IsBlockChain.flatten_walk [Fintype Q] {M : UnaryXNFA Q} {B : List (List Q)}
    (hB : M.IsBlockChain B) :
    M.IsWalkList B.flatten ∧
      B.flatten.head? = some (blockHead M.start (B[0]'(List.length_pos_of_ne_nil hB.nonempty))) ∧
      B.flatten.getLast? =
        some (blockLast M.start (B[B.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hB.nonempty) Nat.one_pos))) ∧
      M.sccSeq B.flatten = B.map (fun b => M.sccFinset (blockHead M.start b)) := by
  classical
  have hgen : ∀ l : List (List Q), ∀ hne : l ≠ [],
      (∀ b ∈ l, b ≠ [] ∧ M.IsWalkList b ∧
        ∀ x ∈ b, M.sccFinset x = M.sccFinset (blockHead M.start b)) →
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        M.step (blockLast M.start (l[i]'(by omega))) (blockHead M.start (l[i + 1]'hi)) = true) →
      (l.map (fun b => M.sccFinset (blockHead M.start b))).Nodup →
      M.IsWalkList l.flatten ∧
        l.flatten.head? = some (blockHead M.start (l[0]'(List.length_pos_of_ne_nil hne))) ∧
        l.flatten.getLast? =
          some (blockLast M.start (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos))) ∧
        M.sccSeq l.flatten = l.map (fun b => M.sccFinset (blockHead M.start b)) := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons b bs ih =>
        intro _ hbv hlk hnd
        have hb_spec := hbv b List.mem_cons_self
        have hb_scc : dedupConsec (b.map M.sccFinset) = [M.sccFinset (blockHead M.start b)] := by
          have hmap : b.map M.sccFinset = List.replicate b.length (M.sccFinset (blockHead M.start b)) := by
            rw [List.eq_replicate_iff]
            refine ⟨List.length_map _, fun s hs => ?_⟩
            rw [List.mem_map] at hs
            rcases hs with ⟨x, hx, rfl⟩
            exact hb_spec.2.2 x hx
          have hrep : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset Q,
              dedupConsec (List.replicate k s) = [s] := by
            intro k hk s
            induction k with
            | zero => omega
            | succ k ihk =>
                cases k with
                | zero => simp [dedupConsec]
                | succ k' =>
                    simp only [List.replicate_succ, dedupConsec, ↓reduceIte]
                    exact ihk (by omega)
          rw [hmap]
          exact hrep b.length (List.length_pos_of_ne_nil hb_spec.1) _
        cases bs with
        | nil =>
            refine ⟨by simpa using hb_spec.2.1, ?_, ?_, ?_⟩
            · simpa using blockHead_eq_head? M.start hb_spec.1
            · simpa using blockLast_eq_getLast? M.start hb_spec.1
            · simpa [sccSeq] using hb_scc
        | cons b2 bs2 =>
            have hih := ih (by simp) (fun x hx => hbv x (List.mem_cons_of_mem b hx))
              (fun i hi => by
                have hi' : (i + 1) + 1 < (b :: b2 :: bs2).length := by simp at hi ⊢; omega
                exact hlk (i + 1) hi')
              (List.nodup_cons.mp hnd).2
            have hb2_spec := hbv b2 (List.mem_cons_of_mem b List.mem_cons_self)
            have hstep0 := hlk 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep0
            have hw_app : M.IsWalkList (b ++ (b2 :: bs2).flatten) := by
              refine isWalkList_append_of_step hb_spec.1 ?_ hb_spec.2.1 hih.1 ?_
              · exact List.ne_nil_of_length_pos hih.1.length_pos
              · have hhead_flat : blockHead M.start (b2 :: bs2).flatten = blockHead M.start b2 := by
                  have hne_f : (b2 :: bs2).flatten ≠ [] := List.ne_nil_of_length_pos hih.1.length_pos
                  have h1 := blockHead_eq_head? M.start hne_f
                  rw [hih.2.1] at h1
                  exact (Option.some.inj h1).symm
                rw [hhead_flat]
                exact hstep0
            refine ⟨by simpa using hw_app, ?_, ?_, ?_⟩
            · have hhead : (b ++ (b2 :: bs2).flatten).head? = b.head? :=
                List.head?_append_of_ne_nil _ hb_spec.1
              change (b ++ (b2 :: bs2).flatten).head? = some (blockHead M.start b)
              rw [hhead]
              exact blockHead_eq_head? M.start hb_spec.1
            · have hne_f : (b2 :: bs2).flatten ≠ [] := List.ne_nil_of_length_pos hih.1.length_pos
              have hlast : (b ++ (b2 :: bs2).flatten).getLast? = (b2 :: bs2).flatten.getLast? :=
                List.getLast?_append_of_ne_nil _ hne_f
              change (b ++ (b2 :: bs2).flatten).getLast? =
                some (blockLast M.start ((b :: b2 :: bs2)[(b :: b2 :: bs2).length - 1]'(by simp)))
              rw [hlast, hih.2.2.1]
              simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
            · -- Compute `dedupConsec ((b ++ (b2 :: bs2).flatten).map M.sccFinset)`
              have hdedup_app : ∀ (n : ℕ) (l : List (Finset Q)) (s : Finset Q),
                  1 ≤ n → l ≠ [] → l.head? ≠ some s →
                  dedupConsec (List.replicate n s ++ l) = s :: dedupConsec l := by
                intro n l s hn hl hhd
                induction n with
                | zero => omega
                | succ n ihn =>
                    cases n with
                    | zero =>
                        rcases List.exists_cons_of_ne_nil hl with ⟨y, ys, rfl⟩
                        have hne_sy : s ≠ y := by
                          intro h
                          apply hhd
                          simp [h]
                        change (if s = y then dedupConsec (y :: ys) else s :: dedupConsec (y :: ys)) =
                          s :: dedupConsec (y :: ys)
                        split_ifs with h
                        · exact absurd h hne_sy
                        · rfl
                    | succ n' =>
                        simp only [List.replicate_succ, List.cons_append, dedupConsec, ↓reduceIte]
                        exact ihn (by omega)
              have hmap_b : b.map M.sccFinset =
                  List.replicate b.length (M.sccFinset (blockHead M.start b)) := by
                rw [List.eq_replicate_iff]
                refine ⟨List.length_map _, fun s hs => ?_⟩
                rw [List.mem_map] at hs
                rcases hs with ⟨x, hx, rfl⟩
                exact hb_spec.2.2 x hx
              have hne_map : ((b2 :: bs2).flatten.map M.sccFinset) ≠ [] := by
                intro h
                have h1 : (b2 :: bs2).flatten = [] := by simpa using h
                exact List.ne_nil_of_length_pos hih.1.length_pos h1
              have hhd_map : ((b2 :: bs2).flatten.map M.sccFinset).head? =
                  some (M.sccFinset (blockHead M.start b2)) := by
                rw [List.head?_map, hih.2.1]
                rfl
              have hne_scc : M.sccFinset (blockHead M.start b2) ≠ M.sccFinset (blockHead M.start b) := by
                intro heq
                have hnd_cons := (List.nodup_cons.mp hnd).1
                exact hnd_cons (List.mem_map.mpr ⟨b2, List.mem_cons_self, heq⟩)
              have hhd_ne : ((b2 :: bs2).flatten.map M.sccFinset).head? ≠
                  some (M.sccFinset (blockHead M.start b)) := by
                rw [hhd_map]
                intro h
                exact hne_scc (Option.some.inj h)
              have hscc_rec : dedupConsec ((b2 :: bs2).flatten.map M.sccFinset) =
                  (b2 :: bs2).map (fun x => M.sccFinset (blockHead M.start x)) := hih.2.2.2
              simp only [sccSeq]
              have hfl_b : (b :: b2 :: bs2).flatten = b ++ (b2 :: bs2).flatten := rfl
              rw [hfl_b, List.map_append, hmap_b]
              rw [hdedup_app b.length _ _ (List.length_pos_of_ne_nil hb_spec.1) hne_map hhd_ne,
                hscc_rec]
              rfl
  exact hgen B hB.nonempty hB.blocks_valid hB.links hB.sccs_nodup

/-- Every valid nonempty walk produces a valid block chain whose flattening is `p`. -/
theorem sccBlocks_isBlockChain [Fintype Q] (M : UnaryXNFA Q) {p : List Q}
    (hw : M.IsWalkList p) :
    M.IsBlockChain (M.sccBlocks p) ∧ (M.sccBlocks p).flatten = p := by
  classical
  have hp_ne : p ≠ [] := List.ne_nil_of_length_pos hw.length_pos
  have hgen : ∀ l : List Q, l ≠ [] → M.IsWalkList l →
      (dedupConsec (l.map M.sccFinset)).Nodup →
      (M.sccBlocks l).flatten = l ∧
      ∃ B : List (List Q), B = M.sccBlocks l ∧ B ≠ [] ∧
        (∀ b ∈ B, b ≠ [] ∧ M.IsWalkList b ∧
          ∀ x ∈ b, M.sccFinset x = M.sccFinset (blockHead M.start b)) ∧
        (∀ (i : ℕ) (hi : i + 1 < B.length),
          M.step (blockLast M.start (B[i]'(by omega))) (blockHead M.start (B[i + 1]'hi)) = true) ∧
        B.map (fun b => M.sccFinset (blockHead M.start b)) = dedupConsec (l.map M.sccFinset) ∧
        (∀ b0 bs, B = b0 :: bs → blockHead M.start b0 = blockHead M.start l) := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x rest ih =>
        intro _ hwl hnd
        cases rest with
        | nil =>
            refine ⟨by simp [sccBlocks], [[x]], rfl, by simp, ?_, ?_, ?_, ?_⟩
            · intro b hb
              simp only [List.mem_singleton] at hb
              subst hb
              refine ⟨by simp, trivial, fun z hz => ?_⟩
              simp at hz
              subst hz
              rfl
            · intro i hi
              simp at hi
            · simp [dedupConsec, blockHead]
            · intro b0 bs heq
              cases heq
              rfl
        | cons y rest' =>
            have hwl' : M.IsWalkList (y :: rest') := hwl.2
            have hnd' : (dedupConsec ((y :: rest').map M.sccFinset)).Nodup := by
              simp only [List.map_cons, dedupConsec] at hnd
              split_ifs at hnd with hxy
              · exact hnd
              · exact (List.nodup_cons.mp hnd).2
            obtain ⟨hflat', B', hB'_eq, hB'_ne, hB'_bv, hB'_lk, hB'_mp, hB'_hd⟩ :=
              ih (by simp) hwl' hnd'
            rcases List.exists_cons_of_ne_nil hB'_ne with ⟨b0, bs, hB'_cons⟩
            have hhd0 : blockHead M.start b0 = y := hB'_hd b0 bs hB'_cons
            have hb0_spec := hB'_bv b0 (hB'_cons ▸ List.mem_cons_self)
            by_cases hxy : M.sccFinset x = M.sccFinset y
            · have hblk : M.sccBlocks (x :: y :: rest') = (x :: b0) :: bs := by
                simp only [sccBlocks, hxy, ↓reduceIte, ← hB'_eq, hB'_cons]
              have hflat_blk : ((x :: b0) :: bs).flatten = x :: y :: rest' := by
                have h1 : (b0 :: bs).flatten = b0 ++ bs.flatten := rfl
                rw [List.flatten_cons, List.cons_append, ← h1, ← hB'_cons, hB'_eq, hflat']
              refine ⟨by rw [hblk, hflat_blk], (x :: b0) :: bs, hblk.symm, by simp,
                ?_, ?_, ?_, ?_⟩
              · intro b hb
                rcases List.mem_cons.mp hb with rfl | hb
                · rcases List.exists_cons_of_ne_nil hb0_spec.1 with ⟨b0h, b0t, hb0e⟩
                  simp only [hb0e, blockHead] at hhd0
                  subst hhd0
                  refine ⟨by simp, ?_, fun z hz => ?_⟩
                  · rw [hb0e]
                    refine ⟨hwl.1, ?_⟩
                    exact hb0e ▸ hb0_spec.2.1
                  · rcases List.mem_cons.mp hz with rfl | hz
                    · rfl
                    · have := hb0_spec.2.2 z hz
                      rw [hb0e, blockHead] at this
                      exact this.trans hxy.symm
                · exact hB'_bv b (hB'_cons ▸ List.mem_cons_of_mem b0 hb)
              · intro i hi
                cases i with
                | zero =>
                    have h1_lt : 1 < B'.length := by rw [hB'_cons]; simpa using hi
                    have hlk0 := hB'_lk 0 h1_lt
                    have hlast_eq : blockLast M.start (x :: b0) = blockLast M.start b0 := by
                      cases b0 with
                      | nil => exact absurd rfl hb0_spec.1
                      | cons u us => simp [blockLast]
                    simpa [hB'_cons, hlast_eq] using hlk0
                | succ i' =>
                    have hi' : i' + 1 + 1 < B'.length := by rw [hB'_cons]; simpa using hi
                    simpa [hB'_cons] using hB'_lk (i' + 1) hi'
              · have hmap_eq : ((x :: b0) :: bs).map (fun b => M.sccFinset (blockHead M.start b)) =
                    B'.map (fun b => M.sccFinset (blockHead M.start b)) := by
                  rw [hB'_cons, List.map_cons, List.map_cons]
                  have h1 : blockHead M.start (x :: b0) = x := rfl
                  rw [h1, hhd0, hxy]
                rw [hmap_eq, hB'_mp, List.map_cons, List.map_cons]
                change dedupConsec (M.sccFinset y :: List.map M.sccFinset rest') =
                  if M.sccFinset x = M.sccFinset y then
                    dedupConsec (M.sccFinset y :: List.map M.sccFinset rest')
                  else M.sccFinset x :: dedupConsec (M.sccFinset y :: List.map M.sccFinset rest')
                simp [hxy]
              · intro b0' bs' heq
                cases heq
                rfl
            · have hblk : M.sccBlocks (x :: y :: rest') = [x] :: B' := by
                simp only [sccBlocks, hxy, ↓reduceIte, ← hB'_eq]
              have hflat_blk : ([x] :: B').flatten = x :: y :: rest' := by
                rw [List.flatten_cons, List.singleton_append, hB'_eq, hflat']
              refine ⟨by rw [hblk, hflat_blk], [x] :: B', hblk.symm, by simp, ?_, ?_, ?_, ?_⟩
              · intro b hb
                rcases List.mem_cons.mp hb with rfl | hb
                · refine ⟨by simp, trivial, fun z hz => ?_⟩
                  simp at hz
                  subst hz
                  rfl
                · exact hB'_bv b hb
              · intro i hi
                cases i with
                | zero =>
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, hB'_cons, blockLast, hhd0]
                    exact hwl.1
                | succ i' =>
                    exact hB'_lk i' (by simpa using hi)
              · simp only [List.map_cons, blockHead]
                change M.sccFinset x :: B'.map (fun b => M.sccFinset (blockHead M.start b)) =
                  if M.sccFinset x = M.sccFinset y then
                    dedupConsec (M.sccFinset y :: List.map M.sccFinset rest')
                  else M.sccFinset x :: dedupConsec (M.sccFinset y :: List.map M.sccFinset rest')
                simp [hxy, hB'_mp]
              · intro b0' bs' heq
                cases heq
                rfl
  obtain ⟨hflat, B, hBeq, hBne, hBbv, hBlk, hBmp, _⟩ :=
    hgen p hp_ne hw (M.sccSeq_nodup hw)
  have hndB : (B.map (fun b => M.sccFinset (blockHead M.start b))).Nodup := by
    rw [hBmp]
    exact M.sccSeq_nodup hw
  have hB_bc : M.IsBlockChain B := ⟨hBne, hBbv, hBlk, hndB⟩
  rw [hBeq] at hB_bc
  exact ⟨hB_bc, hflat⟩

/-- Replacing one block in a block chain with a walk inside the same SCC preserving endpoints
yields another valid block chain with identical signature. -/
theorem IsBlockChain.replaceBlock [Fintype Q] {M : UnaryXNFA Q} {B : List (List Q)}
    (hB : M.IsBlockChain B) (idx : Fin B.length) (b' : List Q)
    (hb'_ne : b' ≠ []) (hb'_hw : M.IsWalkList b')
    (hb'_hh : blockHead M.start b' = blockHead M.start (B[idx]))
    (hb'_hl : blockLast M.start b' = blockLast M.start (B[idx]))
    (hb'_mem : ∀ x ∈ b', M.sccFinset x = M.sccFinset (blockHead M.start (B[idx]))) :
    M.IsBlockChain (B.set idx.val b') ∧
      M.blockSignature (B.set idx.val b') = M.blockSignature B := by
  let B' := B.set idx.val b'
  have hlen : B'.length = B.length := List.length_set
  have hne' : B' ≠ [] := by
    intro hnil
    have h0 : 0 < B'.length := by rw [hlen]; exact List.length_pos_of_ne_nil hB.nonempty
    rw [hnil, List.length_nil] at h0
    omega
  have hget : ∀ (j : ℕ) (hj : j < B.length),
      (blockHead M.start (B'[j]'(by rw [hlen]; exact hj)) = blockHead M.start (B[j]'hj)) ∧
      (blockLast M.start (B'[j]'(by rw [hlen]; exact hj)) = blockLast M.start (B[j]'hj)) := by
    intro j hj
    by_cases hji : j = idx.val
    · subst hji
      simp [B', hb'_hh, hb'_hl]
    · have : B'[j]'(by rw [hlen]; exact hj) = B[j]'hj := List.getElem_set_ne (Ne.symm hji) _
      rw [this]
      exact ⟨rfl, rfl⟩
  have hsig : M.blockSignature B' = M.blockSignature B := by
    apply List.ext_getElem (by simp [blockSignature, hlen])
    intro j hj1 hj2
    have hj : j < B.length := by simpa [blockSignature, hlen] using hj1
    simp only [blockSignature, List.getElem_map]
    have hg := hget j hj
    rw [hg.1, hg.2]
  have hnd' : (B'.map (fun b => M.sccFinset (blockHead M.start b))).Nodup := by
    have hmeq : B'.map (fun b => M.sccFinset (blockHead M.start b)) =
        B.map (fun b => M.sccFinset (blockHead M.start b)) := by
      have := congrArg (List.map Prod.fst) hsig
      simpa [blockSignature, List.map_map, Function.comp_def] using this
    rw [hmeq]
    exact hB.sccs_nodup
  refine ⟨⟨hne', ?_, ?_, hnd'⟩, hsig⟩
  · intro b hb
    rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
    have hj' : j < B.length := by rw [← hlen]; exact hj
    by_cases hji : j = idx.val
    · subst hji
      simp only [List.getElem_set_self]
      refine ⟨hb'_ne, hb'_hw, fun x hx => ?_⟩
      rw [hb'_hh]
      exact hb'_mem x hx
    · have : B'[j]'hj = B[j]'hj' := List.getElem_set_ne (Ne.symm hji) _
      rw [this]
      exact hB.blocks_valid (B[j]'hj') (List.getElem_mem hj')
  · intro i hi
    have hi1 : i + 1 < B.length := by rw [← hlen]; exact hi
    have h0 := hget i (by omega)
    have h1 := hget (i + 1) hi1
    rw [h0.2, h1.1]
    exact hB.links i hi1

/-- Splices a closed walk `c` into a walk `W` inside `S` at `c`'s start vertex, preserving
endpoints and `S`-membership and adding `edgeLen c` to `edgeLen W`. -/
theorem splice_closed_walk_in_scc (M : UnaryXNFA Q) {S : Finset Q}
    {W c : List Q} {u₀ v₀ x₀ : Q}
    (hW : M.IsWalkList W) (hWh : W.head? = some u₀) (hWl : W.getLast? = some v₀)
    (hWmem : ∀ x ∈ W, x ∈ S) (hxW : x₀ ∈ W)
    (hc : M.IsWalkList c) (hch : c.head? = some x₀) (hcl : c.getLast? = some x₀)
    (hcmem : ∀ x ∈ c, x ∈ S) :
    ∃ W' : List Q, M.IsWalkList W' ∧ W'.head? = some u₀ ∧ W'.getLast? = some v₀ ∧
      (∀ x ∈ W', x ∈ S) ∧ (∀ x ∈ W, x ∈ W') ∧
      edgeLen W' = edgeLen W + edgeLen c := by
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hxW
  let W₁ := W.take (k + 1)
  let W₂ := W.drop k
  have hW_ne : W ≠ [] := List.ne_nil_of_length_pos hW.length_pos
  have hW₁_ne : W₁ ≠ [] := by simp [W₁, hW_ne]
  have hW₁_dl : W₁.dropLast = W.take k := by
    apply List.ext_getElem
    · simp [W₁, List.length_dropLast, List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ W.length),
        Nat.min_eq_left (by omega : k ≤ W.length)]
    · intro i hi1 _
      simp [W₁, List.getElem_dropLast, List.getElem_take]
  have hW_eq1 : W = W₁.dropLast ++ W₂ := by
    rw [hW₁_dl]
    exact (List.take_append_drop k W).symm
  have hW₁_hw : M.IsWalkList W₁ := by
    have hW₁_last : W₁.getLast? = some W[k] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [W₁]; omega)]
      simp [W₁, List.getElem_take, Nat.min_eq_left (by omega : k + 1 ≤ W.length)]
    have hW₁_dl_app : W₁ = W₁.dropLast ++ [W[k]] := by
      conv_lhs => rw [← List.dropLast_append_getLast hW₁_ne]
      rw [List.getLast?_eq_some_getLast hW₁_ne] at hW₁_last
      rw [Option.some.inj hW₁_last]
    have hW_eq2 : W = W₁.dropLast ++ W[k] :: W.drop (k + 1) := by
      have h1 : W = W₁ ++ W.drop (k + 1) := (List.take_append_drop (k + 1) W).symm
      rw [hW₁_dl_app] at h1
      simpa [List.append_assoc] using h1
    exact hW₁_dl_app ▸ (IsWalkList.split_mid (hW_eq2 ▸ hW)).1
  have hW₂_hw : M.IsWalkList W₂ := by
    have hW_eq2 : W = W.take k ++ W[k] :: W.drop (k + 1) := by
      have := (List.take_append_drop k W).symm
      have hdrop : W.drop k = W[k] :: W.drop (k + 1) := List.drop_eq_getElem_cons hk
      rwa [hdrop] at this
    have hdrop : W₂ = W[k] :: W.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop]
    exact (IsWalkList.split_mid (hW_eq2 ▸ hW)).2
  have hW₁_hl : W₁.getLast? = some x₀ := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [W₁]; omega)]
    simp [W₁, List.getElem_take, Nat.min_eq_left (by omega : k + 1 ≤ W.length), hgetk]
  have hW₂_hh : W₂.head? = some x₀ := by
    have hdrop : W₂ = W[k] :: W.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop]
    simp [hgetk]
  let W₁c := joinWalk W₁ c
  obtain ⟨hW₁c_hw, hW₁c_hh, hW₁c_hl, hW₁c_edge, hW₁c_sub⟩ :=
    joinWalk_spec hW₁_hw hc (hW₁_hl.trans hch.symm)
  let W' := joinWalk W₁c W₂
  obtain ⟨hW'_hw, hW'_hh, hW'_hl, hW'_edge, hW'_sub⟩ :=
    joinWalk_spec hW₁c_hw hW₂_hw ((hW₁c_hl.trans hcl).trans hW₂_hh.symm)
  have hW₁_hh : W₁.head? = some u₀ := by
    have h0 : W₁[0]'(by simp [W₁]; omega) = W[0]'(by omega) := by
      simp [W₁, List.getElem_take]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [W₁]; omega), h0]
    rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hWh
  have hW₂_hl : W₂.getLast? = some v₀ := by
    have hne_d : W.drop k ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_drop]
      omega
    have h1 : W.getLast? = (W.drop k).getLast? := by
      conv_lhs => rw [← List.take_append_drop k W]
      exact List.getLast?_append_of_ne_nil (W.take k) hne_d
    change (W.drop k).getLast? = some v₀
    exact h1.symm.trans hWl
  have hW_in_W' : ∀ x ∈ W, x ∈ W' := by
    intro x hx
    have hW₁c_dl : W₁c.dropLast = W₁.dropLast ++ c.dropLast := by
      have hc_ne : c ≠ [] := List.ne_nil_of_length_pos hc.length_pos
      exact List.dropLast_append_of_ne_nil hc_ne
    have hW'_eq : W' = W.take k ++ c.dropLast ++ W.drop k := by
      change joinWalk W₁c W₂ = _
      simp only [joinWalk, hW₁c_dl, hW₁_dl]
      rfl
    rw [hW_eq1, hW₁_dl] at hx
    rw [hW'_eq]
    simp only [List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  have hedge : edgeLen W' = edgeLen W + edgeLen c := by
    have hW12 : edgeLen W = edgeLen W₁ + edgeLen W₂ := by
      have hlen1 : W₁.length = k + 1 := List.length_take_of_le (by omega)
      have hlen2 : W₂.length = W.length - k := List.length_drop
      unfold edgeLen
      omega
    rw [hW'_edge, hW₁c_edge, hW12]
    ring
  refine ⟨W', hW'_hw, hW'_hh.trans (hW₁c_hh.trans hW₁_hh), hW'_hl.trans hW₂_hl,
    fun x hx => ?_, hW_in_W', hedge⟩
  rcases hW'_sub x hx with hx | hx
  · rcases hW₁c_sub x hx with hx | hx
    · exact hWmem x (List.mem_of_mem_take hx)
    · exact hcmem x hx
  · exact hWmem x (List.mem_of_mem_drop hx)

/-- Given a walk `H` visiting every state in `S` and any `Z` realized as a `Nat` linear
combination of simple cycle lengths in `S`, we can extend `H` by `Z` edges. -/
theorem walk_of_add_cycles_in_scc [Fintype Q] (M : UnaryXNFA Q) {S : Finset Q} {u₀ v₀ : Q}
    {H : List Q} (hH : M.IsWalkList H) (hHh : H.head? = some u₀) (hHl : H.getLast? = some v₀)
    (hHmem : ∀ x ∈ H, x ∈ S) (hHvis : ∀ x ∈ S, x ∈ H)
    {Z : ℕ} (hZ : IsNatLinearCombo (M.sccCycleLengths S) Z) :
    ∃ W : List Q, M.IsWalkList W ∧ W.head? = some u₀ ∧ W.getLast? = some v₀ ∧
      (∀ x ∈ W, x ∈ S) ∧ (∀ x ∈ H, x ∈ W) ∧ edgeLen W = edgeLen H + Z := by
  classical
  rcases hZ with ⟨coef, rfl⟩
  have hgen : ∀ T : Finset ℕ, (∀ a ∈ T, a ∈ M.sccCycleLengths S) →
      ∃ W : List Q, M.IsWalkList W ∧ W.head? = some u₀ ∧ W.getLast? = some v₀ ∧
        (∀ x ∈ W, x ∈ S) ∧ (∀ x ∈ H, x ∈ W) ∧ edgeLen W = edgeLen H + ∑ a ∈ T, coef a * a := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨H, hH, hHh, hHl, hHmem, fun _ hx => hx, by simp⟩
    | @insert a T ha ih =>
        intro hT
        obtain ⟨W, hW, hWh, hWl, hWmem, hWvis, hedge⟩ :=
          ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
        obtain ⟨c, hc, rfl⟩ := (M.mem_sccCycleLengths S a).mp (hT a (Finset.mem_insert_self a T))
        have hc_ne : c ≠ [] := List.ne_nil_of_length_pos hc.1.1.length_pos
        let x₀ := blockHead M.start c
        have hch : c.head? = some x₀ := blockHead_eq_head? M.start hc_ne
        have hcl : c.getLast? = some x₀ := hc.1.2.2.1.symm.trans hch
        have hx_mem : x₀ ∈ S := by
          apply hc.2
          have hmem_h : c.head hc_ne ∈ c := List.head_mem hc_ne
          rw [List.head?_eq_some_head hc_ne] at hch
          exact (Option.some.inj hch) ▸ hmem_h
        have hrep : ∀ k : ℕ, ∃ W' : List Q, M.IsWalkList W' ∧ W'.head? = some u₀ ∧
            W'.getLast? = some v₀ ∧ (∀ x ∈ W', x ∈ S) ∧ (∀ x ∈ W, x ∈ W') ∧
            edgeLen W' = edgeLen W + k * edgeLen c := by
          intro k
          induction k with
          | zero => exact ⟨W, hW, hWh, hWl, hWmem, fun _ hx => hx, by simp⟩
          | succ k ihk =>
              obtain ⟨Wk, hWk, hWkh, hWkl, hWkmem, hWkvis, hedgek⟩ := ihk
              obtain ⟨Wk', hWk', hWk'h, hWk'l, hWk'mem, hWk'vis, hedgek'⟩ :=
                M.splice_closed_walk_in_scc hWk hWkh hWkl hWkmem
                  (hWkvis x₀ (hWvis x₀ (hHvis x₀ hx_mem))) hc.1.1 hch hcl hc.2
              refine ⟨Wk', hWk', hWk'h, hWk'l, hWk'mem, fun x hx => hWk'vis x (hWkvis x hx), ?_⟩
              rw [hedgek', hedgek]
              ring
        obtain ⟨W', hW', hWh', hWl', hWmem', hW'vis, hedge'⟩ := hrep (coef (edgeLen c))
        refine ⟨W', hW', hWh', hWl', hWmem', fun x hx => hW'vis x (hWvis x hx), ?_⟩
        rw [Finset.sum_insert ha, hedge', hedge]
        ring
  exact hgen (M.sccCycleLengths S) (fun _ h => h)

private theorem list_sum_mod_eq {α : Type*} (l : List α) (f g : α → ℕ) (D : ℕ)
    (h : ∀ x ∈ l, f x % D = g x % D) :
    (l.map f).sum % D = (l.map g).sum % D := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, Nat.add_mod (g a), h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsq : (f a + ∑ i ∈ s, f i) ^ 2 =
          (f a) ^ 2 + (∑ i ∈ s, f i) ^ 2 + 2 * (f a * ∑ i ∈ s, f i) := by ring
      omega

private theorem sum_ofFn_eq {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ihk =>
      rw [List.ofFn_succ, List.sum_cons, ihk]
      let e : Fin (k + 1) ≃ Unit ⊕ Fin k :=
        { toFun := fun i => if h : i.val = 0 then Sum.inl () else Sum.inr ⟨i.val - 1, by omega⟩
          invFun := fun
            | Sum.inl () => ⟨0, Nat.succ_pos _⟩
            | Sum.inr j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          left_inv := fun i => by
            by_cases h : i.val = 0
            · simp [h]; ext; exact h.symm
            · simp [h]; ext; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
          right_inv := fun x => by rcases x with ⟨⟩ | j <;> simp }
      symm
      refine (Fintype.sum_equiv e f (fun x => match x with
          | Sum.inl () => f 0
          | Sum.inr j => f j.succ) (by
        intro i
        dsimp only [e, Equiv.coe_fn_mk]
        split_ifs with h
        · congr 1; ext; exact h
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
          congr 1; ext; simp [hm])).trans ?_
      rw [Fintype.sum_sum_type, Fintype.sum_unique]

private theorem finset_sum_le_of_le {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

-- Constructs the canonical Hamiltonian base block chain `B₀` for `B`.
private theorem exists_base_blockChain [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) :
    let D := ((Finset.univ : Finset (Fin B.length)).biUnion fun i =>
      M.sccCycleLengths (M.sccFinset (blockHead M.start (B[i])))).gcd id
    ∃ B₀ : List (List Q), M.IsBlockChain B₀ ∧
      M.blockSignature B₀ = M.blockSignature B ∧
      (∀ i : Fin B₀.length, ∀ x ∈ M.sccFinset (blockHead M.start B₀[i]),
        (M.sccCycleLengths (M.sccFinset (blockHead M.start B₀[i]))).Nonempty → x ∈ B₀[i]) ∧
      edgeLen B₀.flatten ≤ (Fintype.card Q) ^ 2 - 1 ∧
      edgeLen B₀.flatten % D = edgeLen B.flatten % D := by
  classical
  set n := Fintype.card Q
  set S_all := (Finset.univ : Finset (Fin B.length)).biUnion fun i =>
    M.sccCycleLengths (M.sccFinset (blockHead M.start (B[i])))
  set D := S_all.gcd id
  -- Canonical base walk inside block `i` (`H_i ++ σ_i.tail` if non-trivial, else `σ_i`).
  have hbase_block : ∀ i : Fin B.length,
      ∃ b₀ : List Q, b₀ ≠ [] ∧ M.IsWalkList b₀ ∧
        blockHead M.start b₀ = blockHead M.start (B[i]) ∧
        blockLast M.start b₀ = blockLast M.start (B[i]) ∧
        (∀ x ∈ b₀, M.sccFinset x = M.sccFinset (blockHead M.start (B[i]))) ∧
        (∀ x ∈ M.sccFinset (blockHead M.start (B[i])),
          (M.sccCycleLengths (M.sccFinset (blockHead M.start (B[i])))).Nonempty → x ∈ b₀) ∧
        edgeLen b₀ ≤ (M.sccFinset (blockHead M.start (B[i]))).card ^ 2 - 1 ∧
        edgeLen (B[i]) % D = edgeLen b₀ % D := by
    intro i
    set b := B[i]
    have hb_spec := hB.blocks_valid b (List.getElem_mem i.isLt)
    set u := blockHead M.start b
    set v := blockLast M.start b
    set S := M.sccFinset u
    have huS : u ∈ S := M.self_mem_sccFinset u
    have hb_memS : ∀ x ∈ b, x ∈ S := by
      intro x hx
      have := M.self_mem_sccFinset x
      rwa [hb_spec.2.2 x hx] at this
    obtain ⟨σ, cs, hσ_hw, hσ_nd, hσ_hh, hσ_hl, hσ_mem, hcs, heq_len⟩ :=
      M.peel_walk_in_scc S b.length b rfl hb_spec.2.1 hb_memS
    have hσ_ne : σ ≠ [] := List.ne_nil_of_length_pos hσ_hw.length_pos
    have hσ_len_le : σ.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup hσ_nd]
      exact Finset.card_le_card fun x hx => hσ_mem x (List.mem_toFinset.mp hx)
    have hσ_edge_le : edgeLen σ ≤ S.card - 1 := by unfold edgeLen; omega
    have hσ_hd : blockHead M.start σ = u := by
      have h1 := blockHead_eq_head? M.start hσ_ne
      rw [hσ_hh, blockHead_eq_head? M.start hb_spec.1] at h1
      exact (Option.some.inj h1).symm
    have hσ_lt : blockLast M.start σ = v := by
      have h1 := blockLast_eq_getLast? M.start hσ_ne
      rw [hσ_hl, blockLast_eq_getLast? M.start hb_spec.1] at h1
      exact (Option.some.inj h1).symm
    have hd_cs : M.sccGCD S ∣ (cs.map edgeLen).sum := by
      clear hσ_hw hσ_nd hσ_hh hσ_hl hσ_mem hσ_ne hσ_len_le hσ_edge_le hσ_hd hσ_lt heq_len
      induction cs with
      | nil => simp
      | cons c cs' ih =>
          simp only [List.map_cons, List.sum_cons]
          refine dvd_add ?_ (ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)))
          exact Finset.gcd_dvd ((M.mem_sccCycleLengths S (edgeLen c)).mpr
            ⟨c, hcs c List.mem_cons_self, rfl⟩)
    have hD_dvd_S : D ∣ M.sccGCD S := by
      apply Finset.gcd_mono
      intro l hl
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hl⟩
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
    have hS_sq : 1 ≤ S.card ^ 2 := Nat.one_le_pow 2 S.card hS_pos
    by_cases hnon : (M.sccCycleLengths S).Nonempty
    · obtain ⟨H, hH, hHh, hHl, hHmem, hHvis, hHprod, _, hHdvd⟩ :=
        M.exists_hamiltonian_closed_walk huS
      let b₀ := joinWalk H σ
      obtain ⟨hb₀_hw, hb₀_hh, hb₀_hl, hb₀_edge, hb₀_sub⟩ :=
        joinWalk_spec hH hσ_hw (hHl.trans (hσ_hh.trans (blockHead_eq_head? M.start hb_spec.1)).symm)
      have hb₀_ne : b₀ ≠ [] := List.ne_nil_of_length_pos hb₀_hw.length_pos
      have hb₀_hd : blockHead M.start b₀ = u := by
        have h1 := blockHead_eq_head? M.start hb₀_ne
        rw [hb₀_hh, hHh] at h1
        exact (Option.some.inj h1).symm
      have hb₀_lt : blockLast M.start b₀ = v := by
        have h1 := blockLast_eq_getLast? M.start hb₀_ne
        rw [hb₀_hl, hσ_hl, blockLast_eq_getLast? M.start hb_spec.1] at h1
        exact (Option.some.inj h1).symm
      have hb₀_mem : ∀ x ∈ b₀, M.sccFinset x = S := by
        intro x hx
        rcases hb₀_sub x hx with hx | hx
        · exact (M.sccFinset_eq_iff x u).mpr (M.sameSCC_symm ((M.mem_sccFinset u x).mp (hHmem x hx)))
        · exact (M.sccFinset_eq_iff x u).mpr (M.sameSCC_symm ((M.mem_sccFinset u x).mp (hσ_mem x hx)))
      have hb₀_vis : ∀ x ∈ S, (M.sccCycleLengths S).Nonempty → x ∈ b₀ := by
        intro x hx _
        have hH_ne : H ≠ [] := List.ne_nil_of_length_pos hH.length_pos
        have hH_split : H = H.dropLast ++ [u] := by
          conv_lhs => rw [← List.dropLast_append_getLast hH_ne]
          rw [List.getLast?_eq_some_getLast hH_ne] at hHl
          rw [Option.some.inj hHl]
        have hxH := hHvis x hx
        rw [hH_split, List.mem_append, List.mem_singleton] at hxH
        change x ∈ H.dropLast ++ σ
        rw [List.mem_append]
        rcases hxH with hxH | rfl
        · exact Or.inl hxH
        · right
          have hσ_h : σ.head hσ_ne ∈ σ := List.head_mem hσ_ne
          have h1 := blockHead_eq_head? M.start hσ_ne
          rw [List.head?_eq_some_head hσ_ne, hσ_hd] at h1
          exact (Option.some.inj h1) ▸ hσ_h
      have hb₀_le_sq : edgeLen b₀ ≤ S.card ^ 2 - 1 := by
        rw [hb₀_edge]
        calc
          edgeLen H + edgeLen σ ≤ S.card * (S.card - 1) + (S.card - 1) :=
            Nat.add_le_add hHprod hσ_edge_le
          _ = S.card ^ 2 - 1 := by
              zify [hS_pos, hS_sq]
              ring
      have hmod_eq : edgeLen b % D = edgeLen b₀ % D := by
        rcases dvd_trans hD_dvd_S hd_cs with ⟨k₁, hk₁⟩
        rcases dvd_trans hD_dvd_S hHdvd with ⟨k₂, hk₂⟩
        rw [heq_len, hb₀_edge, hk₁, hk₂, Nat.add_mul_mod_self_left, Nat.add_comm (D * k₂),
          Nat.add_mul_mod_self_left]
      exact ⟨b₀, hb₀_ne, hb₀_hw, hb₀_hd, hb₀_lt, hb₀_mem, hb₀_vis, hb₀_le_sq, hmod_eq⟩
    · have hσ_mem_scc : ∀ x ∈ σ, M.sccFinset x = S := fun x hx =>
        (M.sccFinset_eq_iff x u).mpr (M.sameSCC_symm ((M.mem_sccFinset u x).mp (hσ_mem x hx)))
      have hσ_le_sq : edgeLen σ ≤ S.card ^ 2 - 1 := by
        calc
          edgeLen σ ≤ S.card - 1 := hσ_edge_le
          _ ≤ S.card ^ 2 - 1 := Nat.sub_le_sub_right (by nlinarith) 1
      have hmod_eq : edgeLen b % D = edgeLen σ % D := by
        rcases dvd_trans hD_dvd_S hd_cs with ⟨k₁, hk₁⟩
        rw [heq_len, hk₁, Nat.add_mul_mod_self_left]
      exact ⟨σ, hσ_ne, hσ_hw, hσ_hd, hσ_lt, hσ_mem_scc, fun _ _ h => absurd h hnon,
        hσ_le_sq, hmod_eq⟩
  choose b₀ hb₀_ne hb₀_hw hb₀_hd hb₀_lt hb₀_mem hb₀_vis hb₀_sq hb₀_mod using hbase_block
  let B₀ : List (List Q) := List.ofFn b₀
  have hB₀_len : B₀.length = B.length := List.length_ofFn
  have hB₀_get : ∀ i : Fin B.length, B₀[i.val]'(by rw [hB₀_len]; exact i.isLt) = b₀ i :=
    fun i => by simp [B₀]
  have hB₀_sig : M.blockSignature B₀ = M.blockSignature B := by
    apply List.ext_getElem (by simp [blockSignature, hB₀_len])
    intro j hj1 _
    have hj : j < B.length := by simpa [blockSignature, hB₀_len] using hj1
    simp only [blockSignature, List.getElem_map]
    rw [hB₀_get ⟨j, hj⟩, hb₀_hd ⟨j, hj⟩, hb₀_lt ⟨j, hj⟩, Fin.getElem_fin]
  have hB₀_nd : (B₀.map (fun b => M.sccFinset (blockHead M.start b))).Nodup := by
    have h := congrArg (List.map Prod.fst) hB₀_sig
    simp only [blockSignature, List.map_map, Function.comp_def] at h
    rw [h]
    exact hB.sccs_nodup
  have hB₀_bc : M.IsBlockChain B₀ := by
    refine ⟨by
      intro h
      have hpos : 0 < B.length := List.length_pos_of_ne_nil hB.nonempty
      rw [← hB₀_len, h, List.length_nil] at hpos
      omega, ?_, ?_, hB₀_nd⟩
    · intro b hb
      rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
      have hj' : j < B.length := by rw [← hB₀_len]; exact hj
      rw [hB₀_get ⟨j, hj'⟩]
      refine ⟨hb₀_ne ⟨j, hj'⟩, hb₀_hw ⟨j, hj'⟩, fun x hx => ?_⟩
      rw [hb₀_hd ⟨j, hj'⟩]
      exact hb₀_mem ⟨j, hj'⟩ x hx
    · intro i hi
      have hi1 : i + 1 < B.length := by rw [← hB₀_len]; exact hi
      rw [hB₀_get ⟨i, by omega⟩, hB₀_get ⟨i + 1, hi1⟩, hb₀_lt ⟨i, by omega⟩, hb₀_hd ⟨i + 1, hi1⟩]
      exact hB.links i hi1
  -- Disjointness of distinct blocks' SCCs -> `edgeLen B₀.flatten ≤ n^2 - 1`.
  have hB₀_edge_bound : edgeLen B₀.flatten ≤ n ^ 2 - 1 := by
    rw [hB₀_bc.edgeLen_flatten, hB₀_len]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin B.length)) : Set (Fin B.length))
        (fun i => M.sccFinset (blockHead M.start B[i])) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hsi : M.sccFinset x = M.sccFinset (blockHead M.start B[i]) :=
        (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxi))
      have hsj : M.sccFinset x = M.sccFinset (blockHead M.start B[j]) :=
        (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxj))
      have heq_scc : M.sccFinset (blockHead M.start B[i]) = M.sccFinset (blockHead M.start B[j]) :=
        hsi.symm.trans hsj
      have hget_nd := List.nodup_iff_injective_getElem.mp hB.sccs_nodup
      have hij' : (⟨i.val, by simp [i.isLt]⟩ : Fin (B.map _).length) =
          ⟨j.val, by simp [j.isLt]⟩ := hget_nd (by simpa using heq_scc)
      exact hij (Fin.ext (Fin.mk.inj hij'))
    have hsum_cards : ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card ≤ n := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    have hmap_sum : (B₀.map edgeLen).sum = ∑ i : Fin B.length, edgeLen (b₀ i) := by
      rw [show B₀ = List.ofFn b₀ from rfl, List.map_ofFn]
      exact sum_ofFn_eq _
    have hB_pos : 1 ≤ B.length := List.length_pos_of_ne_nil hB.nonempty
    have hsum_le : (B₀.map edgeLen).sum + B.length ≤
        ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card ^ 2 := by
      rw [hmap_sum]
      have hcard_fin : B.length = ∑ _i : Fin B.length, 1 := by simp
      calc
        (∑ i : Fin B.length, edgeLen (b₀ i)) + B.length
            = (∑ i : Fin B.length, edgeLen (b₀ i)) + ∑ _i : Fin B.length, 1 := by
                conv_lhs => rhs; rw [hcard_fin]
        _ = ∑ i : Fin B.length, (edgeLen (b₀ i) + 1) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card ^ 2 := by
                refine finset_sum_le_of_le Finset.univ _ _ fun i _ => ?_
                have hpos_i : 1 ≤ (M.sccFinset (blockHead M.start B[i])).card :=
                  Finset.card_pos.mpr ⟨_, M.self_mem_sccFinset _⟩
                have hsq_i : 1 ≤ (M.sccFinset (blockHead M.start B[i])).card ^ 2 :=
                  Nat.one_le_pow 2 _ hpos_i
                have hb := hb₀_sq i
                omega
    have hsq_sum : ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card ^ 2 ≤ n ^ 2 := by
      calc
        ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card ^ 2
            ≤ (∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card) ^ 2 :=
              finset_sum_sq_le_sq_sum _ _
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hsum_cards 2
    omega
  have hflat_mod : edgeLen B₀.flatten % D = edgeLen B.flatten % D := by
    have hmap_mod : (B.map edgeLen).sum % D = (B₀.map edgeLen).sum % D := by
      have h1 : B.map edgeLen = List.ofFn (fun i : Fin B.length => edgeLen (B[i])) := by
        apply List.ext_getElem (by simp)
        intro j hj1 _
        simp [List.getElem_map]
      have h2 : B₀.map edgeLen = List.ofFn (fun i : Fin B.length => edgeLen (b₀ i)) := by
        simp [B₀, List.map_ofFn, Function.comp_def]
      rw [h1, h2, sum_ofFn_eq, sum_ofFn_eq]
      -- Prove via Finset induction using `Nat.add_mod`
      have hfin_mod : ∀ s : Finset (Fin B.length),
          (∑ i ∈ s, edgeLen B[i]) % D = (∑ i ∈ s, edgeLen (b₀ i)) % D := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.add_mod (edgeLen (b₀ a)),
              hb₀_mod a, ih]
      exact hfin_mod Finset.univ
    rw [hB₀_bc.edgeLen_flatten, hB₀_len, Nat.add_mod, ← hmap_mod, ← Nat.add_mod,
      ← hB.edgeLen_flatten]
  refine ⟨B₀, hB₀_bc, hB₀_sig, fun i x hx hnt_i => ?_, hB₀_edge_bound, hflat_mod⟩
  have hi' : i.val < B.length := by rw [← hB₀_len]; exact i.isLt
  have hi_eq : B₀[i] = b₀ ⟨i.val, hi'⟩ := hB₀_get ⟨i.val, hi'⟩
  rw [hi_eq, hb₀_hd ⟨i.val, hi'⟩] at hx hnt_i
  rw [hi_eq]
  exact hb₀_vis ⟨i.val, hi'⟩ x hx hnt_i

-- Splices a `Nat` linear combination of active cycle lengths into the base block chain `B₀`.
private theorem extend_blockChain_by_combo [Fintype Q] (M : UnaryXNFA Q)
    (B B₀ : List (List Q)) (hB₀_bc : M.IsBlockChain B₀)
    (hB₀_sig : M.blockSignature B₀ = M.blockSignature B)
    (hB₀_vis : ∀ i : Fin B₀.length, ∀ x ∈ M.sccFinset (blockHead M.start B₀[i]),
      (M.sccCycleLengths (M.sccFinset (blockHead M.start B₀[i]))).Nonempty → x ∈ B₀[i])
    (coef : ℕ → ℕ) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l ∈ (Finset.univ : Finset (Fin B.length)).biUnion fun i =>
      M.sccCycleLengths (M.sccFinset (blockHead M.start (B[i])))) :
    ∃ B' : List (List Q), M.IsBlockChain B' ∧ M.blockSignature B' = M.blockSignature B₀ ∧
      (∀ i : Fin B'.length, ∀ x ∈ M.sccFinset (blockHead M.start B'[i]),
        (M.sccCycleLengths (M.sccFinset (blockHead M.start B'[i]))).Nonempty → x ∈ B'[i]) ∧
      edgeLen B'.flatten = edgeLen B₀.flatten + ∑ l ∈ T, coef l * l := by
  classical
  set S_all := (Finset.univ : Finset (Fin B.length)).biUnion fun i =>
    M.sccCycleLengths (M.sccFinset (blockHead M.start (B[i])))
  revert hT
  induction T using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨B₀, hB₀_bc, rfl, hB₀_vis, by simp⟩
  | @insert l T hl ih =>
        intro hT
        obtain ⟨B', hB', hB'sig, hB'vis, hedge'⟩ :=
          ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
        have hlS : l ∈ S_all := hT l (Finset.mem_insert_self l T)
        rcases Finset.mem_biUnion.mp hlS with ⟨i₀, _, hi₀⟩
        have hlen_eq : B'.length = B.length := by
          have := congrArg List.length (hB'sig.trans hB₀_sig)
          simpa [blockSignature] using this
        let i' : Fin B'.length := ⟨i₀.val, by omega⟩
        have hscc_eq : M.sccFinset (blockHead M.start B'[i']) =
            M.sccFinset (blockHead M.start B[i₀]) := by
          have h1 := congrArg (fun xs => xs[i₀.val]?) (hB'sig.trans hB₀_sig)
          simp only [blockSignature, List.getElem?_map] at h1
          rw [List.getElem?_eq_getElem i'.isLt, List.getElem?_eq_getElem i₀.isLt] at h1
          exact (Prod.mk.inj (Option.some.inj h1)).1
        have hl_i' : l ∈ M.sccCycleLengths (M.sccFinset (blockHead M.start B'[i'])) := by
          rwa [hscc_eq]
        obtain ⟨c, hc, rfl⟩ := (M.mem_sccCycleLengths _ l).mp hl_i'
        have hc_ne : c ≠ [] := List.ne_nil_of_length_pos hc.1.1.length_pos
        let x₀ := blockHead M.start c
        have hch : c.head? = some x₀ := blockHead_eq_head? M.start hc_ne
        have hcl : c.getLast? = some x₀ := hc.1.2.2.1.symm.trans hch
        have hx₀_S : x₀ ∈ M.sccFinset (blockHead M.start B'[i']) := by
          apply hc.2
          have hm : c.head hc_ne ∈ c := List.head_mem hc_ne
          rw [List.head?_eq_some_head hc_ne] at hch
          exact (Option.some.inj hch) ▸ hm
        have hnt_i' : (M.sccCycleLengths (M.sccFinset (blockHead M.start B'[i']))).Nonempty :=
          ⟨edgeLen c, hl_i'⟩
        -- Repeat splicing `c` `coef (edgeLen c)` times into block `i'`.
        have hrep_block : ∀ k : ℕ, ∃ b' : List Q, b' ≠ [] ∧ M.IsWalkList b' ∧
            blockHead M.start b' = blockHead M.start B'[i'] ∧
            blockLast M.start b' = blockLast M.start B'[i'] ∧
            (∀ x ∈ b', M.sccFinset x = M.sccFinset (blockHead M.start B'[i'])) ∧
            (∀ x ∈ B'[i'], x ∈ b') ∧
            edgeLen b' = edgeLen B'[i'] + k * edgeLen c := by
          intro k
          induction k with
          | zero =>
              have hb_v := hB'.blocks_valid B'[i'] (List.getElem_mem i'.isLt)
              exact ⟨B'[i'], hb_v.1, hb_v.2.1, rfl, rfl, hb_v.2.2, fun _ hx => hx, by simp⟩
          | succ k ihk =>
              obtain ⟨bk, hbk_ne, hbk_hw, hbk_hd, hbk_lt, hbk_mem, hbk_vis, hedgek⟩ := ihk
              have hbk_memS : ∀ x ∈ bk, x ∈ M.sccFinset (blockHead M.start B'[i']) := by
                intro x hx
                have := M.self_mem_sccFinset x
                rwa [hbk_mem x hx] at this
              have hx₀_bk : x₀ ∈ bk := hbk_vis x₀ (hB'vis i' x₀ hx₀_S hnt_i')
              obtain ⟨bk', hbk'_hw, hbk'_hh, hbk'_hl, hbk'_memS, hbk'_vis, hedgek'⟩ :=
                M.splice_closed_walk_in_scc hbk_hw (blockHead_eq_head? M.start hbk_ne)
                  (blockLast_eq_getLast? M.start hbk_ne) hbk_memS hx₀_bk hc.1.1 hch hcl hc.2
              have hbk'_ne : bk' ≠ [] := List.ne_nil_of_length_pos hbk'_hw.length_pos
              have hbk'_hd : blockHead M.start bk' = blockHead M.start B'[i'] := by
                have h1 := blockHead_eq_head? M.start hbk'_ne
                rw [hbk'_hh] at h1
                exact (Option.some.inj h1).symm.trans hbk_hd
              have hbk'_lt : blockLast M.start bk' = blockLast M.start B'[i'] := by
                have h1 := blockLast_eq_getLast? M.start hbk'_ne
                rw [hbk'_hl] at h1
                exact (Option.some.inj h1).symm.trans hbk_lt
              have hbk'_mem : ∀ x ∈ bk', M.sccFinset x = M.sccFinset (blockHead M.start B'[i']) := by
                intro x hx
                exact (M.sccFinset_eq_iff x _).mpr
                  (M.sameSCC_symm ((M.mem_sccFinset _ x).mp (hbk'_memS x hx)))
              refine ⟨bk', hbk'_ne, hbk'_hw, hbk'_hd, hbk'_lt, hbk'_mem,
                fun x hx => hbk'_vis x (hbk_vis x hx), ?_⟩
              rw [hedgek', hedgek]
              ring
        obtain ⟨b', hb'_ne, hb'_hw, hb'_hd, hb'_lt, hb'_mem, hb'_vis, hb'_edge⟩ :=
          hrep_block (coef (edgeLen c))
        let B'' := B'.set i'.val b'
        have ⟨hB'', hB''_sig⟩ :=
          hB'.replaceBlock i' b' hb'_ne hb'_hw hb'_hd hb'_lt hb'_mem
        have hB''_edge : edgeLen B''.flatten = edgeLen B'.flatten + coef (edgeLen c) * edgeLen c := by
          have hset_sum : ((B'.set i'.val b').map edgeLen).sum + edgeLen B'[i'] =
              (B'.map edgeLen).sum + edgeLen b' := by
            have : ∀ (l : List (List Q)) (j : ℕ) (hj : j < l.length) (v : List Q),
                ((l.set j v).map edgeLen).sum + edgeLen (l[j]'hj) =
                  (l.map edgeLen).sum + edgeLen v := by
              intro l
              induction l with
              | nil => intro j hj; simp at hj
              | cons a t ihl =>
                  intro j hj v
                  cases j with
                  | zero =>
                      simp [List.set_cons_zero]
                      ring
                  | succ j' =>
                      simp only [List.set_cons_succ, List.map_cons, List.sum_cons,
                        List.getElem_cons_succ]
                      have := ihl j' (by simpa using hj) v
                      omega
            exact this B' i'.val i'.isLt b'
          rw [hB''.edgeLen_flatten, hB'.edgeLen_flatten]
          change ((B'.set i'.val b').length - 1) + ((B'.set i'.val b').map edgeLen).sum = _
          rw [List.length_set]
          omega
        refine ⟨B'', hB'', hB''_sig.trans hB'sig, fun j x hx hnt_j => ?_, ?_⟩
        · have hj' : j.val < B'.length := by simpa [B'', List.length_set] using j.isLt
          by_cases hji : j.val = i'.val
          · have hj_eq : B''[j] = b' := by
              change (B'.set i'.val b')[j.val]'j.isLt = b'
              simp [hji]
            have hhead_eq : blockHead M.start B''[j] = blockHead M.start B'[i'] := by
              rw [hj_eq, hb'_hd]
            rw [hj_eq]
            apply hb'_vis
            apply hB'vis i' x
            · rwa [← hhead_eq]
            · rwa [← hhead_eq]
          · have hj_eq : B''[j] = B'[j.val]'hj' := by
              change (B'.set i'.val b')[j.val]'j.isLt = _
              exact List.getElem_set_ne (Ne.symm hji) _
            rw [hj_eq] at hx hnt_j ⊢
            exact hB'vis ⟨j.val, hj'⟩ x hx hnt_j
        · rw [Finset.sum_insert hl, hB''_edge, hedge']
          ring

/-- Periodic skeleton preservation: if `B` is a block chain of `p` (`edgeLen p = z₁`) whose
active non-trivial SCCs have cycle-length GCD `D`, then any `z₂ > 2 * n^2 - n - 1` with
`z₁ ≡ z₂ [MOD D]` admits a block chain `B'` with the exact same `blockSignature` and
`edgeLen B'.flatten = z₂`. -/
theorem exists_blockChain_of_mod_eq [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B)
    (hnt : ∃ idx : Fin B.length,
      (M.sccCycleLengths (M.sccFinset (blockHead M.start (B[idx])))).Nonempty)
    (z₂ : ℕ) (hz₂ : 2 * (Fintype.card Q) ^ 2 < z₂ + Fintype.card Q + 1)
    (hmod : let D := ((Finset.univ : Finset (Fin B.length)).biUnion fun i =>
        M.sccCycleLengths (M.sccFinset (blockHead M.start (B[i])))).gcd id
      edgeLen B.flatten % D = z₂ % D) :
    ∃ B' : List (List Q), M.IsBlockChain B' ∧
      M.blockSignature B' = M.blockSignature B ∧
      edgeLen B'.flatten = z₂ := by
  classical
  set n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  set S_all := (Finset.univ : Finset (Fin B.length)).biUnion fun i =>
    M.sccCycleLengths (M.sccFinset (blockHead M.start (B[i])))
  set D := S_all.gcd id
  have hS_all_ne : S_all.Nonempty := by
    obtain ⟨idx, hidx⟩ := hnt
    obtain ⟨l, hl⟩ := hidx
    exact ⟨l, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hl⟩⟩
  have hS_all_bounds : ∀ l ∈ S_all, 1 ≤ l ∧ l ≤ n := by
    intro l hl
    rcases Finset.mem_biUnion.mp hl with ⟨i, _, hi⟩
    obtain ⟨c, hc, rfl⟩ := (M.mem_sccCycleLengths _ l).mp hi
    have hb := IsSimpleCycle.edgeLen_bounds hc
    exact ⟨hb.1, hb.2.2⟩
  obtain ⟨B₀, hB₀_bc, hB₀_sig, hB₀_vis, hB₀_edge_bound, hflat_mod⟩ :=
    exists_base_blockChain M B hB
  have hflat_mod' : edgeLen B₀.flatten % D = z₂ % D := hflat_mod.trans hmod
  have hz₂_gt : edgeLen B₀.flatten + (n - 1) * n < z₂ := by
    change edgeLen B₀.flatten ≤ n ^ 2 - 1 at hB₀_edge_bound
    change 2 * n ^ 2 < z₂ + n + 1 at hz₂
    have hn_sq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn_pos
    have h1 : edgeLen B₀.flatten + 1 ≤ n ^ 2 := by omega
    have h2 : (n - 1) * n + n = n ^ 2 := by
      calc
        (n - 1) * n + n = (n - 1 + 1) * n := by ring
        _ = n * n := by rw [Nat.sub_add_cancel hn_pos]
        _ = n ^ 2 := (sq n).symm
    have h3 : (edgeLen B₀.flatten + 1) + ((n - 1) * n + n) ≤ 2 * n ^ 2 := by omega
    omega
  set Z := z₂ - edgeLen B₀.flatten
  have hZ_gt : (n - 1) * n < Z := by omega
  have hD_dvd_Z : D ∣ Z := by
    have hle_b : edgeLen B₀.flatten ≤ z₂ := by omega
    have hq1 := Nat.div_add_mod (edgeLen B₀.flatten) D
    have hq2 := Nat.div_add_mod z₂ D
    rw [hflat_mod'] at hq1
    have hdiv_le : edgeLen B₀.flatten / D ≤ z₂ / D := Nat.div_le_div_right hle_b
    refine ⟨z₂ / D - edgeLen B₀.flatten / D, ?_⟩
    dsimp only [Z]
    zify [hdiv_le, hle_b]
    zify at hq1 hq2
    nlinarith [hq1, hq2]
  have hZ_comb : IsNatLinearCombo S_all Z :=
    (kutribMW24_lemma1 hS_all_ne (fun l hl => (hS_all_bounds l hl).1)
      (fun l hl => (hS_all_bounds l hl).2) hZ_gt).mpr hD_dvd_Z
  rcases hZ_comb with ⟨coef, hZ_eq⟩
  obtain ⟨B', hB', hB'_sig, _, hB'_edge⟩ :=
    extend_blockChain_by_combo M B B₀ hB₀_bc hB₀_sig hB₀_vis coef S_all (fun _ h => h)
  refine ⟨B', hB', hB'_sig.trans hB₀_sig, ?_⟩
  rw [hB'_edge, ← hZ_eq]
  omega

end UnaryXNFA

end PNP.KutribMW24UnaryXNFACore

