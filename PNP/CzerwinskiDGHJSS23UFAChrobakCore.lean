/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KutribMW24UnaryXNFACore

/-!
# Unambiguity-Preserving Chrobak Normal Form for Unary UFAs (Czerwiński et al. 2023)

This module formalizes the conversion of an `n`-state unary unambiguous finite automaton (UFA)
into an equivalent *unambiguous* automaton in Chrobak normal form, from Section 4.2 of:
- Wojciech Czerwiński, Maciej Dębski, Tomasz Gogacz, Gordon Hoi, Sanjay Jain,
  Michał Skrzypczak, Frank Stephan, and Christopher Tan,
  *Languages Given by Finite Automata over the Unary Alphabet*,
  FSTTCS 2023, LIPIcs 284, Art. 22, pp. 22:1–22:20 (`doi:10.4230/LIPIcs.FSTTCS.2023.22`;
  the FSTTCS PDF prints the third author's name as "Gogasz");
  journal version in J. Comput. Syst. Sci. (2025), `doi:10.1016/j.jcss.2025.103634`;
  preprint `arXiv:2302.06435` (v3).

The construction builds on the walk-list semantics of `PNP.KutribMW24UnaryXNFACore`
(accepting path counts are cardinalities of sets of accepting walks).

## Main Results

1. **First repetitions (`Section 1`):** every list that is not duplicate-free has a unique
   decomposition `u ++ x :: (v ++ x :: r)` whose prefix `u ++ x :: v` is duplicate-free (the
   first position at which some state repeats). Pumping the loop `x :: v` a positive number of
   times keeps this decomposition, and removing it keeps walk validity and acceptance.
2. **Loop-length invariance in a UFA (`Section 2`, our analogue of Proposition 7 and
   Corollary 8):** for an accepted length `z ≥ n` the unique accepting walk has a first
   repetition, whose loop length `j` satisfies `1 ≤ j ≤ n`. In a UFA this loop length is
   invariant under adding or removing one loop, i.e. for every `z ≥ n`, `z` has loop length
   `j` iff `z + j` has loop length `j`. The proof of the hard direction is the pumping
   argument of Proposition 7: if removing the loop changed the loop length from `j` to `j'`,
   then pumping the old loop `j'` times and the new loop `j` times would give two accepting
   walks of the same length with different first repetitions.
3. **Proposition 9 (`Section 3`):** `ufa_to_unambiguous_chrobak` — every `n`-state unary UFA
   is equivalent to a Chrobak-normal-form automaton with tail length `n` and one cycle of
   length `j` for each `j = 1, …, n` (so `n + 1 + n (n + 1) / 2` states, matching the
   paper's `O(n^2)` bound), which is again unambiguous. In fact the accepting path counts
   agree exactly on every length (`ufaChrobak_acceptPathCount`). The state at offset `i` of
   the cycle of length `j` accepts iff the length `n + 1 + i` has loop length `j`; loop-length
   invariance makes each such set of lengths periodic with period `j`, and uniqueness of the
   loop length makes the cycles' accepted residue classes pairwise disjoint.

## Relation to the Published Argument

The paper states Proposition 7 as "an accepting run contains no two distinct simple cycles"
and Corollary 8 as a decomposition of each accepting run as `R_{s,q} R_{q,q}^k R_{q,r}`. We do
not formalize these statements literally. Instead we use the canonical *first* repetition of
the unique accepting walk and prove directly the invariance property that Proposition 9 needs;
this avoids any reasoning about rotations of cycles. The NLOGSPACE complexity claim of
Proposition 9 is not formalized; only the existence and size bounds of the normal form are.

Everything stated here is kernel-checked; no result is assumed or cited without proof.
-/

set_option autoImplicit false

namespace PNP.CzerwinskiDGHJSS23UFAChrobakCore

open PNP.KutribMW24UnaryXNFACore
open PNP.KutribMW24UnaryXNFACore.UnaryXNFA

/-! ## Section 1: First Repetitions and Loop Pumping in Lists -/

section Lists

variable {Q : Type}

/-- `IsFirstRep p u x v r` says that `p = u ++ x :: (v ++ x :: r)` where `u ++ x :: v` is
duplicate-free, i.e. the second displayed `x` is the first position of `p` repeating an earlier
entry, and `x :: v` is the loop closed there. -/
def IsFirstRep (p u : List Q) (x : Q) (v r : List Q) : Prop :=
  p = u ++ x :: (v ++ x :: r) ∧ (u ++ x :: v).Nodup

/-- In a duplicate-free list, the position of an entry `x` is determined: if
`u₁ ++ x :: v₁ = u₂ ++ x :: v₂` is duplicate-free then `u₁ = u₂` and `v₁ = v₂`. -/
theorem eq_of_append_cons_nodup {u₁ u₂ v₁ v₂ : List Q} {x : Q}
    (hnd : (u₁ ++ x :: v₁).Nodup) (h : u₁ ++ x :: v₁ = u₂ ++ x :: v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
      cases u₂ with
      | nil => simpa using h
      | cons a u₂ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp at hnd
  | cons a u₁ ih =>
      cases u₂ with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp at hnd
      | cons b u₂ =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          have hu := ih (List.nodup_cons.mp hnd).2 h
          exact ⟨by rw [hu.1], hu.2⟩

/-- A list of the form `u ++ x :: v ++ [x]` is never duplicate-free. -/
theorem not_nodup_append_cons_append_singleton (u v : List Q) (x : Q) :
    ¬ (u ++ x :: v ++ [x]).Nodup := by
  simp [List.nodup_append]

/-- The first repetition of a list is unique: two first-repetition decompositions of the same
list have the same prefix, repeated entry, and loop. -/
theorem IsFirstRep.unique {p u₁ v₁ r₁ u₂ v₂ r₂ : List Q} {x₁ x₂ : Q}
    (h₁ : IsFirstRep p u₁ x₁ v₁ r₁) (h₂ : IsFirstRep p u₂ x₂ v₂ r₂) :
    u₁ = u₂ ∧ x₁ = x₂ ∧ v₁ = v₂ := by
  obtain ⟨hp₁, hn₁⟩ := h₁
  obtain ⟨hp₂, hn₂⟩ := h₂
  have hP₁ : u₁ ++ x₁ :: v₁ ++ [x₁] <+: p := ⟨r₁, by rw [hp₁]; simp⟩
  have hP₂ : u₂ ++ x₂ :: v₂ ++ [x₂] <+: p := ⟨r₂, by rw [hp₂]; simp⟩
  have hN₁ : u₁ ++ x₁ :: v₁ <+: p := ⟨x₁ :: r₁, by rw [hp₁]; simp⟩
  have hN₂ : u₂ ++ x₂ :: v₂ <+: p := ⟨x₂ :: r₂, by rw [hp₂]; simp⟩
  rcases Nat.lt_trichotomy (u₁ ++ x₁ :: v₁ ++ [x₁]).length (u₂ ++ x₂ :: v₂ ++ [x₂]).length
    with hlt | heq | hgt
  · have hpre := List.prefix_of_prefix_length_le hP₁ hN₂ (by simp at hlt ⊢; omega)
    exact absurd (hn₂.sublist hpre.sublist) (not_nodup_append_cons_append_singleton _ _ _)
  · have hP := (List.prefix_of_prefix_length_le hP₁ hP₂ heq.le).eq_of_length heq
    obtain ⟨hN, hx⟩ := List.append_inj' hP rfl
    simp only [List.cons.injEq, and_true] at hx
    subst hx
    obtain ⟨hu, hv⟩ := eq_of_append_cons_nodup hn₁ hN
    exact ⟨hu, rfl, hv⟩
  · have hpre := List.prefix_of_prefix_length_le hP₂ hN₁ (by simp at hgt ⊢; omega)
    exact absurd (hn₁.sublist hpre.sublist) (not_nodup_append_cons_append_singleton _ _ _)

/-- Every list is either duplicate-free or has a first-repetition decomposition. -/
theorem nodup_or_exists_isFirstRep (p : List Q) :
    p.Nodup ∨ ∃ u x v r, IsFirstRep p u x v r := by
  induction p using List.reverseRecOn with
  | nil => exact Or.inl List.nodup_nil
  | append_singleton p y ih =>
      rcases ih with hnd | ⟨u, x, v, r, hp, hn⟩
      · by_cases hy : y ∈ p
        · obtain ⟨u, v, rfl⟩ := List.append_of_mem hy
          exact Or.inr ⟨u, y, v, [], by simp, hnd⟩
        · left
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton y, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hb hab
          exact hy ha
      · exact Or.inr ⟨u, x, v, r ++ [y], by rw [hp]; simp, hn⟩

/-- `loopPow x v k` is the concatenation of `k` copies of the loop `x :: v`. -/
def loopPow (x : Q) (v : List Q) : ℕ → List Q
  | 0 => []
  | k + 1 => x :: (v ++ loopPow x v k)

/-- `loopPow x v k` has length `k * (v.length + 1)`. -/
theorem loopPow_length (x : Q) (v : List Q) (k : ℕ) :
    (loopPow x v k).length = k * (v.length + 1) := by
  induction k with
  | zero => simp [loopPow]
  | succ k ih =>
      simp only [loopPow, List.length_cons, List.length_append, ih]
      ring

/-- Following `loopPow x v k` by `x :: r` yields a list starting with `x`. -/
theorem loopPow_append_cons (x : Q) (v r : List Q) (k : ℕ) :
    ∃ t, loopPow x v k ++ x :: r = x :: t := by
  cases k with
  | zero => exact ⟨r, rfl⟩
  | succ k => exact ⟨v ++ (loopPow x v k ++ x :: r), by simp [loopPow]⟩

/-- `pump u x v r k = u ++ loopPow x v k ++ x :: r`: the list `u ++ x :: (v ++ x :: r)` with
its loop `x :: v` repeated `k` times (`k = 1` gives the original list, `k = 0` removes the
loop). -/
def pump (u : List Q) (x : Q) (v r : List Q) (k : ℕ) : List Q :=
  u ++ (loopPow x v k ++ x :: r)

/-- `pump u x v r 1` is the original list `u ++ x :: (v ++ x :: r)`. -/
theorem pump_one (u : List Q) (x : Q) (v r : List Q) :
    pump u x v r 1 = u ++ x :: (v ++ x :: r) := by
  simp [pump, loopPow]

/-- Length of a pumped list. -/
theorem pump_length (u : List Q) (x : Q) (v r : List Q) (k : ℕ) :
    (pump u x v r k).length = u.length + k * (v.length + 1) + r.length + 1 := by
  simp only [pump, List.length_append, loopPow_length, List.length_cons]
  omega

/-- Pumping the loop `k + 1 ≥ 1` times preserves the first repetition `(u, x, v)`. -/
theorem isFirstRep_pump {u : List Q} {x : Q} {v : List Q} (r : List Q) (k : ℕ)
    (hn : (u ++ x :: v).Nodup) :
    ∃ t, IsFirstRep (pump u x v r (k + 1)) u x v t := by
  obtain ⟨t, ht⟩ := loopPow_append_cons x v r k
  refine ⟨t, ?_, hn⟩
  simp only [pump, loopPow, List.cons_append, List.append_assoc, ht]

end Lists

/-! ## Section 2: Loop Lengths of Accepting Walks in a Unary UFA -/

section Walks

variable {Q : Type}

/-- Repeating a closed walk `x :: v ++ [x]` any number of times before a walk `x :: r` yields
a walk. -/
theorem isWalkList_loopPow {M : UnaryXNFA Q} {x : Q} {v r : List Q}
    (hc : M.IsWalkList (x :: v ++ [x])) (hr : M.IsWalkList (x :: r)) (k : ℕ) :
    M.IsWalkList (loopPow x v k ++ x :: r) := by
  induction k with
  | zero => exact hr
  | succ k ih =>
      obtain ⟨t, ht⟩ := loopPow_append_cons x v r k
      rw [ht] at ih
      have h := IsWalkList.append_mid (p₁ := x :: v) hc ih
      have heq : loopPow x v (k + 1) ++ x :: r = x :: v ++ x :: t := by
        simp only [loopPow, List.cons_append, List.append_assoc, ht]
      rw [heq]
      exact h

/-- Pumping (or removing) the loop of an accepting walk `u ++ x :: (v ++ x :: r)` yields an
accepting walk. -/
theorem isAcceptingWalkList_pump {M : UnaryXNFA Q} {u : List Q} {x : Q} {v r : List Q}
    (h : M.IsAcceptingWalkList (u ++ x :: (v ++ x :: r))) (k : ℕ) :
    M.IsAcceptingWalkList (pump u x v r k) := by
  obtain ⟨hw, hhead, q', hlast, hacc⟩ := h
  obtain ⟨hu, hrest⟩ := IsWalkList.split_mid (p₁ := u) (v := x) (p₂ := v ++ x :: r) hw
  have hrest' : M.IsWalkList ((x :: v) ++ x :: r) := by simpa using hrest
  obtain ⟨hc, hr⟩ := IsWalkList.split_mid (p₁ := x :: v) (v := x) (p₂ := r) hrest'
  obtain ⟨t, ht⟩ := loopPow_append_cons x v r k
  have hloop := isWalkList_loopPow hc hr k
  rw [ht] at hloop
  refine ⟨?_, ?_, q', ?_, hacc⟩
  · simp only [pump, ht]
    exact IsWalkList.append_mid hu hloop
  · rw [← hhead]
    simp only [pump, ht]
    cases u <;> rfl
  · rw [← hlast]
    rw [show u ++ x :: (v ++ x :: r) = (u ++ x :: v) ++ x :: r by simp,
      List.getLast?_append_cons, pump, ← List.append_assoc, List.getLast?_append_cons]

/-- In a UFA, two accepting walks of the same length are equal. -/
theorem acceptingWalk_eq [Fintype Q] [DecidableEq Q] {M : UnaryXNFA Q} (hM : ∀ z, M.acceptPathCount z ≤ 1)
    {p₁ p₂ : List Q} (h₁ : M.IsAcceptingWalkList p₁) (h₂ : M.IsAcceptingWalkList p₂)
    (hl : p₁.length = p₂.length) : p₁ = p₂ := by
  by_contra hne
  have hpos := h₁.1.length_pos
  have h2 := (M.two_le_acceptPathCount_iff (p₁.length - 1)).mpr
    ⟨p₁, p₂, hne, h₁, h₂, by omega, by omega⟩
  have := hM (p₁.length - 1)
  omega

/-- `HasLoopLen M z j`: some accepting walk of edge length `z` (in a UFA, the unique one) has
a first repetition whose loop has length `j`. -/
def HasLoopLen (M : UnaryXNFA Q) (z j : ℕ) : Prop :=
  ∃ p u x v r, M.IsAcceptingWalkList p ∧ p.length = z + 1 ∧ IsFirstRep p u x v r ∧
    v.length + 1 = j

/-- In a UFA, the loop length of an accepted length is unique. -/
theorem hasLoopLen_unique [Fintype Q] [DecidableEq Q] {M : UnaryXNFA Q}
    (hM : ∀ z, M.acceptPathCount z ≤ 1) {z j₁ j₂ : ℕ} (h₁ : HasLoopLen M z j₁) (h₂ : HasLoopLen M z j₂) : j₁ = j₂ := by
  obtain ⟨p₁, u₁, x₁, v₁, r₁, ha₁, hl₁, hf₁, rfl⟩ := h₁
  obtain ⟨p₂, u₂, x₂, v₂, r₂, ha₂, hl₂, hf₂, rfl⟩ := h₂
  have hp := acceptingWalk_eq hM ha₁ ha₂ (by omega)
  subst hp
  obtain ⟨_, _, hv⟩ := hf₁.unique hf₂
  rw [hv]

/-- A loop length `j` satisfies `1 ≤ j ≤ n`, where `n` is the number of states. -/
theorem hasLoopLen_le_card [Fintype Q] {M : UnaryXNFA Q} {z j : ℕ} (h : HasLoopLen M z j) :
    1 ≤ j ∧ j ≤ Fintype.card Q := by
  obtain ⟨_, u, x, v, _, _, _, ⟨_, hn⟩, rfl⟩ := h
  have hle := hn.length_le_card
  simp only [List.length_append, List.length_cons] at hle
  omega

/-- A length with a loop length is accepted. -/
theorem acceptPathCount_pos_of_hasLoopLen [Fintype Q] [DecidableEq Q] {M : UnaryXNFA Q} {z j : ℕ}
    (h : HasLoopLen M z j) : 0 < M.acceptPathCount z := by
  obtain ⟨p, _, _, _, _, ha, hl, _, _⟩ := h
  exact (M.one_le_acceptPathCount_iff z).mpr ⟨p, ha, hl⟩

/-- Every accepted length `z ≥ n` has a loop length (its accepting walk visits `z + 1 > n`
states, so some state repeats). -/
theorem exists_hasLoopLen [Fintype Q] [DecidableEq Q] {M : UnaryXNFA Q} {z : ℕ} (hz : Fintype.card Q ≤ z)
    (hacc : 0 < M.acceptPathCount z) : ∃ j, HasLoopLen M z j := by
  obtain ⟨p, ha, hl⟩ := (M.one_le_acceptPathCount_iff z).mp hacc
  rcases nodup_or_exists_isFirstRep p with hnd | ⟨u, x, v, r, hf⟩
  · have := hnd.length_le_card
    omega
  · exact ⟨v.length + 1, p, u, x, v, r, ha, hl, hf, rfl⟩

/-- Adding one loop preserves the loop length (no unambiguity needed). -/
theorem hasLoopLen_add {M : UnaryXNFA Q} {z j : ℕ} (h : HasLoopLen M z j) :
    HasLoopLen M (z + j) j := by
  obtain ⟨p, u, x, v, r, ha, hl, ⟨hp, hn⟩, rfl⟩ := h
  subst hp
  obtain ⟨t, ht⟩ := isFirstRep_pump r 1 hn
  refine ⟨pump u x v r 2, u, x, v, t, isAcceptingWalkList_pump ha 2, ?_, ht, rfl⟩
  rw [pump_length]
  simp only [List.length_append, List.length_cons] at hl
  linarith

/-- In a UFA, for lengths `z ≥ n`, removing one loop preserves the loop length (the pumping
argument of Proposition 7). -/
theorem hasLoopLen_of_add [Fintype Q] [DecidableEq Q] {M : UnaryXNFA Q}
    (hM : ∀ z, M.acceptPathCount z ≤ 1) {z j : ℕ} (hz : Fintype.card Q ≤ z)
    (h : HasLoopLen M (z + j) j) : HasLoopLen M z j := by
  obtain ⟨p, u, x, v, r, ha, hl, ⟨hp, hn⟩, rfl⟩ := h
  subst hp
  simp only [List.length_append, List.length_cons] at hl
  -- The walk with the loop removed.
  have ha₀ := isAcceptingWalkList_pump ha 0
  have hl₀ : (pump u x v r 0).length = z + 1 := by
    rw [pump_length]
    omega
  rcases nodup_or_exists_isFirstRep (pump u x v r 0) with hnd | ⟨u', x', v', r', hf'⟩
  · have := hnd.length_le_card
    omega
  refine ⟨pump u x v r 0, u', x', v', r', ha₀, hl₀, hf', ?_⟩
  obtain ⟨hp', hn'⟩ := hf'
  -- Pump the old loop `|v'| + 1` times and the new loop `|v| + 2` times.
  have haA := isAcceptingWalkList_pump ha (v'.length + 1)
  obtain ⟨tA, hfA⟩ := isFirstRep_pump r v'.length hn
  have haB := isAcceptingWalkList_pump (hp' ▸ ha₀) (v.length + 1 + 1)
  obtain ⟨tB, hfB⟩ := isFirstRep_pump r' (v.length + 1) hn'
  have hl₀' := hl₀
  rw [hp', List.length_append, List.length_cons, List.length_append, List.length_cons]
    at hl₀'
  have hlen : (pump u x v r (v'.length + 1)).length =
      (pump u' x' v' r' (v.length + 1 + 1)).length := by
    rw [pump_length, pump_length]
    rw [pump_length] at hl₀
    nlinarith
  have hAB := acceptingWalk_eq hM haA haB hlen
  rw [hAB] at hfA
  obtain ⟨_, _, hv⟩ := hfA.unique hfB
  rw [hv]

/-- In a UFA, for lengths `z ≥ n`: `z` has loop length `j` iff `z + m * j` does. -/
theorem hasLoopLen_add_mul_iff [Fintype Q] [DecidableEq Q] {M : UnaryXNFA Q}
    (hM : ∀ z, M.acceptPathCount z ≤ 1)
    {z j : ℕ} (hz : Fintype.card Q ≤ z) (m : ℕ) :
    HasLoopLen M z j ↔ HasLoopLen M (z + m * j) j := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [ih, show z + (m + 1) * j = z + m * j + j by ring]
      exact ⟨hasLoopLen_add, hasLoopLen_of_add hM (by nlinarith)⟩

/-- In a UFA, for lengths `z > n`, the loop-length-`j` property of `z` depends only on the
residue of `z - (n + 1)` modulo `j`. -/
theorem hasLoopLen_mod_iff [Fintype Q] [DecidableEq Q] {M : UnaryXNFA Q}
    (hM : ∀ z, M.acceptPathCount z ≤ 1)
    {z j : ℕ} (hz : Fintype.card Q < z) :
    HasLoopLen M (Fintype.card Q + 1 + (z - (Fintype.card Q + 1)) % j) j ↔
      HasLoopLen M z j := by
  have hz' : z = Fintype.card Q + 1 + (z - (Fintype.card Q + 1)) % j +
      ((z - (Fintype.card Q + 1)) / j) * j := by
    have := Nat.mod_add_div (z - (Fintype.card Q + 1)) j
    rw [Nat.mul_comm] at this
    omega
  conv_rhs => rw [hz']
  exact hasLoopLen_add_mul_iff hM (by omega) _

end Walks

/-! ## Section 3: Proposition 9 — the Unambiguous Chrobak Normal Form -/

section Chrobak

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open Classical in
/-- The cycle of length `i + 1` of `ufaChrobak M`: its state at offset `r` accepts iff the
length `n + 1 + r` has loop length `i + 1`. -/
noncomputable def ufaChrobakCycle (M : UnaryXNFA Q) (i : ℕ) : ChrobakCycle where
  len := i + 1
  len_pos := Nat.succ_pos i
  accept := fun r => decide (HasLoopLen M (Fintype.card Q + 1 + r.val) (i + 1))

/-- The Chrobak normal form of a unary automaton `M` with `n` states (Proposition 9): a tail
of length `n` copying the acceptance of `M` on lengths `≤ n`, followed by one cycle of each
length `1, …, n`. -/
noncomputable def ufaChrobak (M : UnaryXNFA Q) : ChrobakNormalFormXNFA where
  tailLen := Fintype.card Q
  tailAccept := fun i => decide (0 < M.acceptPathCount i.val)
  cycles := (List.range (Fintype.card Q)).map (ufaChrobakCycle M)

/-- `ufaChrobak M` has exactly `n` cycles. -/
theorem ufaChrobak_cycles_length (M : UnaryXNFA Q) :
    (ufaChrobak M).cycles.length = Fintype.card Q := by
  simp [ufaChrobak]

/-- The `i`-th cycle of `ufaChrobak M` is `ufaChrobakCycle M i`. -/
theorem ufaChrobak_cycles_getElem (M : UnaryXNFA Q) (i : ℕ)
    (hi : i < (ufaChrobak M).cycles.length) :
    (ufaChrobak M).cycles[i] = ufaChrobakCycle M i := by
  simp [ufaChrobak]

/-- Every cycle of `ufaChrobak M` has length at most `n`. -/
theorem ufaChrobak_len_le (M : UnaryXNFA Q) :
    ∀ c ∈ (ufaChrobak M).cycles, c.len ≤ Fintype.card Q := by
  intro c hc
  simp only [ufaChrobak, List.mem_map, List.mem_range] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  exact hi

open Classical in
/-- For a unary UFA `M`, `ufaChrobak M` has exactly the same accepting path count as `M` on
every input length. -/
theorem ufaChrobak_acceptPathCount (M : UnaryXNFA Q) (hM : ∀ z, M.acceptPathCount z ≤ 1)
    (z : ℕ) : (ufaChrobak M).toUnaryXNFA.acceptPathCount z = M.acceptPathCount z := by
  rcases Nat.lt_or_ge (Fintype.card Q) z with hz | hz
  · rw [(ufaChrobak M).acceptPathCount_cycle hz]
    have hterm : ∀ idx : Fin (ufaChrobak M).cycles.length,
        (if ((ufaChrobak M).cycles[idx]).accept
            ⟨(z - ((ufaChrobak M).tailLen + 1)) % ((ufaChrobak M).cycles[idx]).len,
              Nat.mod_lt _ ((ufaChrobak M).cycles[idx]).len_pos⟩ then 1 else 0) =
          if HasLoopLen M z (idx.val + 1) then 1 else 0 := by
      intro idx
      have hc : (ufaChrobak M).cycles[idx] = ufaChrobakCycle M idx.val :=
        ufaChrobak_cycles_getElem M idx.val idx.isLt
      rw [hc]
      simp only [ufaChrobakCycle, ufaChrobak, decide_eq_true_eq]
      rw [hasLoopLen_mod_iff hM hz]
    simp_rw [hterm]
    rcases Nat.eq_zero_or_pos (M.acceptPathCount z) with h0 | hpos
    · rw [h0]
      refine Finset.sum_eq_zero fun idx _ => ?_
      have : ¬ HasLoopLen M z (idx.val + 1) := fun h => by
        have := acceptPathCount_pos_of_hasLoopLen h
        omega
      simp [this]
    · obtain ⟨j, hj⟩ := exists_hasLoopLen hz.le hpos
      obtain ⟨hj1, hjn⟩ := hasLoopLen_le_card hj
      have hidx : j - 1 < (ufaChrobak M).cycles.length := by
        rw [ufaChrobak_cycles_length]
        omega
      have hone : M.acceptPathCount z = 1 := le_antisymm (hM z) hpos
      rw [hone, Finset.sum_eq_single ⟨j - 1, hidx⟩]
      · have : j - 1 + 1 = j := by omega
        simp [this, hj]
      · intro idx _ hne
        have : ¬ HasLoopLen M z (idx.val + 1) := fun h => by
          have := hasLoopLen_unique hM h hj
          exact hne (Fin.ext (by simp; omega))
        simp [this]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
  · rw [(ufaChrobak M).acceptPathCount_tail hz]
    simp only [ufaChrobak, decide_eq_true_eq]
    have := hM z
    rcases Nat.eq_zero_or_pos (M.acceptPathCount z) with h0 | hpos
    · simp [h0]
    · simp only [hpos, ↓reduceIte]
      omega

end Chrobak

/-- **Proposition 9 (Czerwiński et al. 2023).** Every unary UFA `M` with `n` states is
equivalent to an *unambiguous* automaton in Chrobak normal form with tail length at most `n`
and at most `n` cycles, each of length at most `n`. -/
theorem ufa_to_unambiguous_chrobak {Q : Type} [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q)
    (hM : ∀ z, M.acceptPathCount z ≤ 1) :
    ∃ C : ChrobakNormalFormXNFA,
      C.tailLen + 1 ≤ Fintype.card Q + 1 ∧
      (∀ c ∈ C.cycles, c.len ≤ Fintype.card Q) ∧
      C.cycles.length ≤ Fintype.card Q ∧
      (∀ z, C.toUnaryXNFA.acceptPathCount z ≤ 1) ∧
      (∀ z, 0 < C.toUnaryXNFA.acceptPathCount z ↔ 0 < M.acceptPathCount z) := by
  refine ⟨ufaChrobak M, le_refl _, ufaChrobak_len_le M, (ufaChrobak_cycles_length M).le,
    fun z => ?_, fun z => ?_⟩
  · rw [ufaChrobak_acceptPathCount M hM z]
    exact hM z
  · rw [ufaChrobak_acceptPathCount M hM z]

/-- **Proposition 9, exact form.** Every unary UFA `M` with `n` states has an equivalent
Chrobak normal form with tail length exactly `n`, exactly `n` cycles of lengths at most `n`,
and the same accepting path count as `M` on every input length. -/
theorem ufa_to_unambiguous_chrobak_exact {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) (hM : ∀ z, M.acceptPathCount z ≤ 1) :
    ∃ C : ChrobakNormalFormXNFA,
      C.tailLen = Fintype.card Q ∧
      (∀ c ∈ C.cycles, c.len ≤ Fintype.card Q) ∧
      C.cycles.length = Fintype.card Q ∧
      (∀ z, C.toUnaryXNFA.acceptPathCount z = M.acceptPathCount z) :=
  ⟨ufaChrobak M, rfl, ufaChrobak_len_le M, ufaChrobak_cycles_length M,
    ufaChrobak_acceptPathCount M hM⟩

end PNP.CzerwinskiDGHJSS23UFAChrobakCore
