/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.RS59FiniteAutomataCore
import PNP.PetrovOkhotin2NFAtoUFACore
import PNP.Raskin18TournamentAndChebyshevCore
import PNP.Raskin18UnaryUFAComplementTheorem

/-!
# Czerwiński et al. (2023): Unary UFA Concatenation Lower Bound

Kernel-checked formalization of the concatenation blow-up for unary unambiguous finite automata
(UFAs) from Wojciech Czerwiński, Maciej Dębski, Tomasz Gogasz, Gordon Hoi, Sanjay Jain, Michał
Skrzypczak, Frank Stephan, Christopher Tan, *"Languages Given by Finite Automata over the Unary
Alphabet"*, FSTTCS 2023, LIPIcs 284, Art. 22, pp. 22:1-22:20
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2023.22`); journal version J. Comput. Syst. Sci. 2025
(`https://doi.org/10.1016/j.jcss.2025.103634`); `https://arxiv.org/abs/2302.06435` (v3). The
FSTTCS PDF prints the third author as "Gogasz"; the arXiv metadata uses "Gogacz". The
concatenation theorem is Theorem 9 in FSTTCS and Theorem 13 in arXiv, with different
constructions.

## Main results (all kernel-checked; only `propext`, `Classical.choice`, `Quot.sound` are used)

1. **Cycle unions (Section 2):** `cycleNFA len acc` is the disjoint union of unary cycles with all
   states `(i, 0)` initial; `cycleNFA_accepts` gives its exact language
   (`∃ i, acc i (|w| mod len i)`), `cycleNFA_card` its size, and `cycleNFA_isUnambiguous` shows it
   is a UFA whenever no length is accepted by two cycles. `chainNFA k` is the `k`-state chain
   automaton for `H = {a^j | j < k}` (`chainNFA_accepts`, `chainNFA_isUnambiguous`).
2. **The FSTTCS Theorem 9 automaton (Section 5):** `thm9UFA k p` has cycles `C_l` of length
   `p_l * (k + 3)` accepting the states `l + 2 + h * (k + 3)` for `h ≤ p_l - 2`, exactly as
   printed, and a cycle `C'` of length `k + 3` accepting `0`, `1`, `k + 2`.
   `thm9UFA_isUnambiguous` holds for every `k` and every family `p` (no primality or
   coprimality assumption; `p_l` may divide `k + 3`), and `thm9UFA_card` gives its exact size.
3. **Exact complement (Section 6):** `concat_len_iff` / `thm9_concat_complement`: for `k ≥ 1` and
   positive `p_l`, with `D = lcm_l ((k + 3) * p_l)`, a word lies in `L(U) · H` iff
   `|w| mod D ≠ D - 2`. This confirms the printed claim that the complement consists of the
   lengths with remainder `k + 1 + (k + 3) * (p_l - 1)` modulo `(k + 3) * p_l` for every `l`; the
   claim holds for all lengths, including lengths below `k` (those lie in `L(U) · H` because the
   empty word is in `L(U)`), and needs no repair.
4. **Okhotin-type rank bound (Section 7):** `ufa_mod_ne_card_ge`: for `D ≥ 2` and `a < D`, every
   unary UFA for `{w | |w| mod D ≠ a}` has at least `D` states, via `schmidt_rank_lower_bound` on
   the matrix `J - 1` with the explicit rational inverse `J / (D - 1) - 1`.
5. **Main theorem (Section 8):** `theorem9_concat_lower_bound`: for every `k ≥ 1`, with
   `M = max (2^16) (k^2)` and `k` distinct primes `p_l ∈ [M, 8M]` (`exists_chebyshev_primes`),
   `|U| ≤ (k + 3) * (1 + 8kM)`, `|H| = k`, and every UFA for `L(U) · H` has at least
   `∏_l p_l ≥ M^k` states. `theorem9_asymptotic` packages this in pure `ℕ`: the larger input size
   `n` satisfies `n ≤ (32 * (k + 3))^4 ≤ (32 * (k + 3))^6`, while every UFA for the concatenation
   has at least `2^(16k)` and at least `k^(2k)` states.
6. **arXiv Theorem 13 erratum witness (Section 9):** `thm13Printed_not_unambiguous`: with the
   accepting states `l + 1 + h * m` as printed in arXiv Theorem 13, cycle `C_0` and cycle `C'`
   both accept the one-letter word, so the printed automaton is ambiguous whenever `k ≥ 1` and
   `p_0 ≥ 2`. The consistent reading is `l + 2 + h * m`; the rest of arXiv Theorem 13 is not
   formalized here.

## Relation to the published argument

The printed FSTTCS proof bounds the size of a UFA for the complement of `L · H` and then
transfers the bound to `L · H` through the `h^(log h + O(1))` UFA complementation upper bound,
which is where the exponent `1/6` in `2^Ω(n^(1/6))` comes from. Here the rank bound is applied
directly to `L · H` (whose complement is a single residue class), so no complementation step is
used; with the parameters above this yields the stronger `n ≤ (32 (k + 3))^4` versus
`k^(2k)` trade-off, i.e. a `2^Ω(n^(1/4) log n)` lower bound in the parameter form stated by
`theorem9_asymptotic`. The prime-number-theorem estimates of the paper are replaced by the
elementary Chebyshev-type interval `[M, 8M]`. No asymptotic statement beyond the explicit
pure-`ℕ` inequalities is claimed.
-/

set_option autoImplicit false

namespace PNP.CzerwinskiDGHJSS23ConcatenationLowerBound

open PNP.RS59FiniteAutomataCore
open PNP.PetrovOkhotin2NFAtoUFACore
open PNP.Raskin18TournamentAndChebyshevCore
open PNP.Raskin18UnaryUFAComplementTheorem

/-! ## Section 1: Arithmetic helpers -/

/-- Uniqueness of Euclidean division: if `x = m * q + r` with `r < m`, then `x / m = q` and
`x % m = r`. -/
theorem divmod_eq {m x q r : ℕ} (hr : r < m) (h : x = m * q + r) : x / m = q ∧ x % m = r := by
  subst h
  have hm : 0 < m := Nat.zero_lt_of_lt hr
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- For `0 < p`, the remainder of `q` modulo `p` is `p - 1` exactly when `p ∣ q + 1`. -/
theorem mod_eq_pred_iff {p q : ℕ} (hp : 0 < p) : q % p = p - 1 ↔ p ∣ q + 1 := by
  constructor
  · intro h
    have hdm := Nat.div_add_mod q p
    rw [h] at hdm
    refine ⟨q / p + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rintro ⟨c, hc⟩
    cases c with
    | zero => simp at hc
    | succ c =>
        rw [Nat.mul_add, Nat.mul_one] at hc
        exact (divmod_eq (by omega : p - 1 < p) (by omega : q = p * c + (p - 1))).2

/-- For `2 ≤ D`, the divisibility `D ∣ x + 2` holds exactly when `x % D = D - 2`. -/
theorem dvd_add_two_iff {D x : ℕ} (hD : 2 ≤ D) : D ∣ x + 2 ↔ x % D = D - 2 := by
  constructor
  · rintro ⟨c, hc⟩
    cases c with
    | zero => simp at hc
    | succ c =>
        rw [Nat.mul_add, Nat.mul_one] at hc
        exact (divmod_eq (by omega : D - 2 < D) (by omega : x = D * c + (D - 2))).2
  · intro h
    have hdm := Nat.div_add_mod x D
    rw [h] at hdm
    refine ⟨x / D + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A product of values of an injective family of primes divides every common multiple. -/
theorem prod_primes_dvd_of_dvd {ι : Type} [DecidableEq ι] (P : ι → ℕ)
    (hinj : Function.Injective P) (hprime : ∀ i, (P i).Prime) {n : ℕ} (hdvd : ∀ i, P i ∣ n)
    (s : Finset ι) : ∏ i ∈ s, P i ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (P a) (∏ i ∈ s, P i) := by
        refine Nat.Coprime.prod_right (fun i hi => ?_)
        refine (Nat.coprime_primes (hprime a) (hprime i)).mpr (fun e => ?_)
        exact ha (hinj e ▸ hi)
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a) ih

/-! ## Section 2: Unions of Unary Cycles -/

/-- State space of a disjoint union of unary cycles indexed by `ι`: cycle `i` has `len i`
states, numbered `0, ..., len i - 1`. -/
abbrev CycState {ι : Type} (len : ι → ℕ) : Type :=
  Σ i : ι, Fin (len i)

/-- Disjoint union of unary cycles as an `RS59NFA`: every state `(i, 0)` is initial, the single
letter moves `(i, r)` to `(i, (r + 1) mod len i)`, and `(i, r)` is accepting iff `acc i r`. -/
def cycleNFA {ι : Type} [DecidableEq ι] (len : ι → ℕ) (acc : ι → ℕ → Bool) :
    RS59NFA (CycState len) Unit where
  start q := decide (q.2.val = 0)
  step q _ q' := decide (q'.1 = q.1 ∧ q'.2.val = (q.2.val + 1) % len q.1)
  accept q := acc q.1 q.2.val

/-- Two states of a cycle union are equal when their cycle indices and residues agree. -/
theorem cycState_ext {ι : Type} {len : ι → ℕ} {q q' : CycState len} (h1 : q.1 = q'.1)
    (h2 : q.2.val = q'.2.val) : q = q' := by
  rcases q with ⟨i, a⟩
  rcases q' with ⟨i', a'⟩
  dsimp at h1 h2
  subst h1
  exact congrArg (Sigma.mk i) (Fin.ext h2)

/-- Exact state count of a cycle union: the sum of the cycle lengths. -/
theorem cycleNFA_card {ι : Type} [Fintype ι] (len : ι → ℕ) :
    Fintype.card (CycState len) = ∑ i, len i := by
  simp [CycState]

/-- Reachability in a cycle union: a word `w` moves `(i, r)` to `(i, (r + |w|) mod len i)` and
nowhere else. -/
theorem cycleNFA_reaches {ι : Type} [DecidableEq ι] (len : ι → ℕ) (acc : ι → ℕ → Bool) :
    ∀ (w : List Unit) (q q' : CycState len),
      (cycleNFA len acc).reaches q w q' ↔
        q'.1 = q.1 ∧ q'.2.val = (q.2.val + w.length) % len q.1
  | [], q, q' => by
      simp only [RS59NFA.reaches_nil, List.length_nil, add_zero, Nat.mod_eq_of_lt q.2.isLt]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        exact cycState_ext h1.symm h2.symm
  | _ :: v, q, q' => by
      rw [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨q₁, hstep, hrest⟩
        simp only [cycleNFA, decide_eq_true_eq] at hstep
        obtain ⟨h1, h2⟩ := (cycleNFA_reaches len acc v q₁ q').mp hrest
        rcases q with ⟨i, r⟩
        rcases q₁ with ⟨i₁, r₁⟩
        dsimp at hstep h1 h2
        rcases hstep with ⟨rfl, hr₁⟩
        refine ⟨h1, ?_⟩
        rw [h2, hr₁, List.length_cons, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 v.length]
      · rintro ⟨h1, h2⟩
        have hpos : 0 < len q.1 := Nat.zero_lt_of_lt q.2.isLt
        let q₁ : CycState len := ⟨q.1, ⟨(q.2.val + 1) % len q.1, Nat.mod_lt _ hpos⟩⟩
        refine ⟨q₁, by simp [cycleNFA, q₁], (cycleNFA_reaches len acc v q₁ q').mpr ⟨h1, ?_⟩⟩
        dsimp [q₁]
        rw [h2, List.length_cons, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 v.length]

/-- Language of a cycle union with positive cycle lengths: `w` is accepted iff some cycle `i`
accepts the residue `|w| mod len i`. -/
theorem cycleNFA_accepts {ι : Type} [DecidableEq ι] (len : ι → ℕ) (acc : ι → ℕ → Bool)
    (hlen : ∀ i, 0 < len i) (w : List Unit) :
    (cycleNFA len acc).accepts w ↔ ∃ i, acc i (w.length % len i) = true := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨⟨i₀, r₀⟩, ⟨i₁, r₁⟩, hstart, hreach, hacc⟩
    simp only [cycleNFA, decide_eq_true_eq] at hstart hacc
    obtain ⟨hi, hval⟩ := (cycleNFA_reaches len acc w ⟨i₀, r₀⟩ ⟨i₁, r₁⟩).mp hreach
    dsimp at hi hval hstart
    subst hi
    rw [hstart, zero_add] at hval
    rw [hval] at hacc
    exact ⟨i₁, hacc⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, ⟨0, hlen i⟩⟩, ⟨i, ⟨w.length % len i, Nat.mod_lt _ (hlen i)⟩⟩,
      by simp [cycleNFA], ?_, hi⟩
    exact (cycleNFA_reaches len acc w _ _).mpr ⟨rfl, by simp⟩

/-- Every accepting run of a cycle union stays in its initial cycle and is at residue
`t mod len i` after `t` letters. -/
theorem cycleNFA_run_state {ι : Type} [DecidableEq ι] (len : ι → ℕ) (acc : ι → ℕ → Bool)
    (w : List Unit) (r : AcceptingRun (cycleNFA len acc) w) :
    ∀ (t : ℕ) (ht : t < w.length + 1),
      (r.state ⟨t, ht⟩).1 = (r.state 0).1 ∧
        (r.state ⟨t, ht⟩).2.val = t % len (r.state 0).1
  | 0, ht => by
      have h0 := r.start_mem
      simp only [cycleNFA, decide_eq_true_eq] at h0
      have hfin : (⟨0, ht⟩ : Fin (w.length + 1)) = 0 := rfl
      rw [hfin, h0, Nat.zero_mod]
      exact ⟨rfl, rfl⟩
  | t + 1, ht => by
      have ht0 : t < w.length := by omega
      obtain ⟨ih1, ih2⟩ := cycleNFA_run_state len acc w r t (Nat.lt_succ_of_lt ht0)
      have hstep := r.step_mem ⟨t, ht0⟩
      simp only [cycleNFA, decide_eq_true_eq] at hstep
      have hcs : (⟨t, ht0⟩ : Fin w.length).castSucc = ⟨t, Nat.lt_succ_of_lt ht0⟩ := rfl
      have hsucc_eq : (⟨t, ht0⟩ : Fin w.length).succ = ⟨t + 1, ht⟩ := rfl
      rw [hcs, hsucc_eq] at hstep
      obtain ⟨hs1, hs2⟩ := hstep
      rw [ih2, ih1, Nat.mod_add_mod] at hs2
      exact ⟨hs1.trans ih1, hs2⟩

/-- Acceptance of a state `q` of a cycle union, transported along `q.1 = i` and `q.2 = v`. -/
theorem cycleNFA_accept_of {ι : Type} [DecidableEq ι] {len : ι → ℕ} {acc : ι → ℕ → Bool}
    {q : CycState len} {i : ι} {v : ℕ} (h1 : q.1 = i) (h2 : q.2.val = v)
    (h : (cycleNFA len acc).accept q = true) : acc i v = true := by
  subst h1
  subst h2
  exact h

/-- A cycle union is unambiguous whenever no length is accepted by two different cycles. -/
theorem cycleNFA_isUnambiguous {ι : Type} [DecidableEq ι] (len : ι → ℕ) (acc : ι → ℕ → Bool)
    (huniq : ∀ (x : ℕ) (i j : ι), acc i (x % len i) = true → acc j (x % len j) = true → i = j) :
    IsUnambiguousNFA (cycleNFA len acc) := by
  intro w
  refine ⟨fun r₁ r₂ => ?_⟩
  have hlast : Fin.last w.length = ⟨w.length, Nat.lt_succ_self w.length⟩ := rfl
  obtain ⟨h11, h12⟩ := cycleNFA_run_state len acc w r₁ w.length (Nat.lt_succ_self w.length)
  obtain ⟨h21, h22⟩ := cycleNFA_run_state len acc w r₂ w.length (Nat.lt_succ_self w.length)
  have hacc1 := r₁.accept_mem
  have hacc2 := r₂.accept_mem
  rw [hlast] at hacc1 hacc2
  have hi_eq : (r₁.state 0).1 = (r₂.state 0).1 :=
    huniq w.length _ _ (cycleNFA_accept_of h11 h12 hacc1) (cycleNFA_accept_of h21 h22 hacc2)
  apply AcceptingRun.ext
  funext t
  obtain ⟨a1, a2⟩ := cycleNFA_run_state len acc w r₁ t.val t.isLt
  obtain ⟨b1, b2⟩ := cycleNFA_run_state len acc w r₂ t.val t.isLt
  exact cycState_ext (a1.trans (hi_eq.trans b1.symm)) (by rw [a2, b2, hi_eq])

/-! ## Section 3: The Finite Language `H = {a^0, ..., a^(k-1)}` -/

/-- A `k`-state chain automaton: start state `0`, the letter moves `i` to `i + 1`, and every
state is accepting. It recognizes `H = { a^j | j < k }`. -/
def chainNFA (k : ℕ) : RS59NFA (Fin k) Unit where
  start q := decide (q.val = 0)
  step q _ q' := decide (q'.val = q.val + 1)
  accept _ := true

/-- Reachability in the chain automaton: `w` moves `i` exactly to `i + |w|`. -/
theorem chainNFA_reaches (k : ℕ) :
    ∀ (w : List Unit) (q q' : Fin k), (chainNFA k).reaches q w q' ↔ q'.val = q.val + w.length
  | [], q, q' => by
      simp only [RS59NFA.reaches_nil, List.length_nil, Nat.add_zero]
      exact ⟨fun h => h ▸ rfl, fun h => Fin.ext h.symm⟩
  | _ :: v, q, q' => by
      rw [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨q₁, hstep, hrest⟩
        simp only [chainNFA, decide_eq_true_eq] at hstep
        rw [(chainNFA_reaches k v q₁ q').mp hrest, hstep, List.length_cons]
        omega
      · intro h
        rw [List.length_cons] at h
        refine ⟨⟨q.val + 1, by omega⟩, by simp [chainNFA], ?_⟩
        rw [chainNFA_reaches k v]
        dsimp
        omega

/-- Language of the chain automaton: exactly the words of length `< k`. -/
theorem chainNFA_accepts (k : ℕ) (w : List Unit) : (chainNFA k).accepts w ↔ w.length < k := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, hstart, hreach, -⟩
    simp only [chainNFA, decide_eq_true_eq] at hstart
    have h := (chainNFA_reaches k w q₀ q₁).mp hreach
    have := q₁.isLt
    omega
  · intro h
    refine ⟨⟨0, by omega⟩, ⟨w.length, h⟩, by simp [chainNFA], ?_, rfl⟩
    rw [chainNFA_reaches]
    dsimp
    omega

/-- Every accepting run of the chain automaton visits state `t` after `t` letters. -/
theorem chainNFA_run_state (k : ℕ) (w : List Unit) (r : AcceptingRun (chainNFA k) w) :
    ∀ (t : ℕ) (ht : t < w.length + 1), (r.state ⟨t, ht⟩).val = t
  | 0, ht => by
      have h0 := r.start_mem
      simp only [chainNFA, decide_eq_true_eq] at h0
      exact h0
  | t + 1, ht => by
      have ht0 : t < w.length := by omega
      have ih := chainNFA_run_state k w r t (Nat.lt_succ_of_lt ht0)
      have hstep := r.step_mem ⟨t, ht0⟩
      simp only [chainNFA, decide_eq_true_eq] at hstep
      have hcs : (⟨t, ht0⟩ : Fin w.length).castSucc = ⟨t, Nat.lt_succ_of_lt ht0⟩ := rfl
      have hsucc_eq : (⟨t, ht0⟩ : Fin w.length).succ = ⟨t + 1, ht⟩ := rfl
      rw [hcs, hsucc_eq, ih] at hstep
      exact hstep

/-- The chain automaton is unambiguous (it is deterministic with one start state). -/
theorem chainNFA_isUnambiguous (k : ℕ) : IsUnambiguousNFA (chainNFA k) := by
  intro w
  refine ⟨fun r₁ r₂ => ?_⟩
  apply AcceptingRun.ext
  funext t
  exact Fin.ext ((chainNFA_run_state k w r₁ t.val t.isLt).trans
    (chainNFA_run_state k w r₂ t.val t.isLt).symm)

/-! ## Section 4: Concatenation of Unary Languages -/

/-- Concatenation `L(A) · L(B)` of the languages of two unary automata. -/
def unaryConcat {Q₁ Q₂ : Type} (A : RS59NFA Q₁ Unit) (B : RS59NFA Q₂ Unit) (w : List Unit) :
    Prop :=
  ∃ u v, w = u ++ v ∧ A.accepts u ∧ B.accepts v

/-- Over the unary alphabet, concatenation only depends on lengths: `w ∈ L(A) · L(B)` iff
`|w| = i + j` with `a^i ∈ L(A)` and `a^j ∈ L(B)`. -/
theorem unaryConcat_iff_lengths {Q₁ Q₂ : Type} (A : RS59NFA Q₁ Unit) (B : RS59NFA Q₂ Unit)
    (w : List Unit) :
    unaryConcat A B w ↔ ∃ i j, i + j = w.length ∧ A.accepts (List.replicate i ()) ∧
      B.accepts (List.replicate j ()) := by
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    refine ⟨u.length, v.length, List.length_append.symm, ?_, ?_⟩
    · rwa [← list_unit_eq_replicate u]
    · rwa [← list_unit_eq_replicate v]
  · rintro ⟨i, j, hij, hu, hv⟩
    refine ⟨_, _, ?_, hu, hv⟩
    exact (list_unit_eq_replicate w).trans (by rw [← hij, List.replicate_add])

/-! ## Section 5: The Automaton of FSTTCS Theorem 9 -/

/-- Cycle lengths of the FSTTCS Theorem 9 automaton: cycle `none` is `C'` of length `k + 3`,
and cycle `some l` is `C_l` of length `p_l * (k + 3)`. -/
def thm9Len (k : ℕ) (p : Fin k → ℕ) : Option (Fin k) → ℕ
  | none => k + 3
  | some l => p l * (k + 3)

/-- Accepting residues of the FSTTCS Theorem 9 automaton, exactly as printed: `C'` accepts its
states `0`, `1`, `k + 2`; `C_l` accepts its states `l + 2 + h * (k + 3)` for `h = 0, ..., p_l - 2`. -/
def thm9Acc (k : ℕ) (p : Fin k → ℕ) : Option (Fin k) → ℕ → Bool
  | none, r => decide (r = 0 ∨ r = 1 ∨ r = k + 2)
  | some l, r => decide (r ∈ (List.range (p l - 1)).map (fun h => l.val + 2 + h * (k + 3)))

/-- The UFA `U` of FSTTCS Theorem 9: `k` cycles `C_l` and one cycle `C'`. -/
def thm9UFA (k : ℕ) (p : Fin k → ℕ) : RS59NFA (CycState (thm9Len k p)) Unit :=
  cycleNFA (thm9Len k p) (thm9Acc k p)

/-- Length predicate of `L(U)`: residue `0`, `1`, or `k + 2` modulo `k + 3`, or residue
`l + 2` with block index `x / (k + 3)` not congruent to `-1` modulo `p_l`. -/
def inL9 (k : ℕ) (p : Fin k → ℕ) (x : ℕ) : Prop :=
  x % (k + 3) = 0 ∨ x % (k + 3) = 1 ∨ x % (k + 3) = k + 2 ∨
    ∃ l : Fin k, x % (k + 3) = l.val + 2 ∧ x / (k + 3) % p l ≠ p l - 1

/-- Uniqueness of the digit decomposition `a + m * c` with `a < m`. -/
theorem digit_unique {m a b c h : ℕ} (ha : a < m) (hb : b < m) (e : a + m * c = b + m * h) :
    a = b ∧ c = h := by
  have e' : m * c + a = m * h + b := by rw [Nat.add_comm, e, Nat.add_comm]
  obtain ⟨h1, h2⟩ := divmod_eq ha e'.symm
  obtain ⟨h3, h4⟩ := divmod_eq hb rfl
  exact ⟨h2.symm.trans h4, h1.symm.trans h3⟩

/-- Membership of a residue in the printed accepting list of `C_l`. -/
theorem thm9Acc_some_iff (k : ℕ) (p : Fin k → ℕ) (l : Fin k) (r : ℕ) :
    thm9Acc k p (some l) r = true ↔ ∃ h, h < p l - 1 ∧ l.val + 2 + h * (k + 3) = r := by
  simp [thm9Acc]

/-- `C_l` (with `0 < p_l`) accepts length `x` iff `x ≡ l + 2 (mod k + 3)` and
`x / (k + 3) ≢ -1 (mod p_l)`. -/
theorem thm9Acc_some_mod_iff (k : ℕ) (p : Fin k → ℕ) (l : Fin k) (hp : 0 < p l) (x : ℕ) :
    thm9Acc k p (some l) (x % thm9Len k p (some l)) = true ↔
      x % (k + 3) = l.val + 2 ∧ x / (k + 3) % p l ≠ p l - 1 := by
  rw [thm9Acc_some_iff]
  simp only [thm9Len]
  rw [Nat.mul_comm (p l), Nat.mod_mul]
  have hm : x % (k + 3) < k + 3 := Nat.mod_lt _ (by omega)
  have hl : l.val + 2 < k + 3 := by have := l.isLt; omega
  constructor
  · rintro ⟨h, hh, e⟩
    have e' : l.val + 2 + (k + 3) * h = x % (k + 3) + (k + 3) * (x / (k + 3) % p l) := by
      rw [← e, Nat.mul_comm h]
    obtain ⟨h1, h2⟩ := digit_unique hl hm e'
    exact ⟨h1.symm, fun hc => by rw [← h2] at hc; omega⟩
  · rintro ⟨h1, h2⟩
    have hlt : x / (k + 3) % p l < p l := Nat.mod_lt _ hp
    refine ⟨x / (k + 3) % p l, by omega, ?_⟩
    rw [h1, Nat.mul_comm (k + 3)]

/-- Every length accepted by `C_l` (for any `p_l`) is congruent to `l + 2` modulo `k + 3`. -/
theorem thm9Acc_some_mod_res (k : ℕ) (p : Fin k → ℕ) (l : Fin k) (x : ℕ)
    (h : thm9Acc k p (some l) (x % thm9Len k p (some l)) = true) : x % (k + 3) = l.val + 2 := by
  have hp : 0 < p l := by
    obtain ⟨c, hc, -⟩ := (thm9Acc_some_iff k p l _).mp h
    omega
  exact ((thm9Acc_some_mod_iff k p l hp x).mp h).1

/-- `C'` accepts length `x` iff `x mod (k + 3)` is `0`, `1`, or `k + 2`. -/
theorem thm9Acc_none_mod_iff (k : ℕ) (p : Fin k → ℕ) (x : ℕ) :
    thm9Acc k p none (x % thm9Len k p none) = true ↔
      x % (k + 3) = 0 ∨ x % (k + 3) = 1 ∨ x % (k + 3) = k + 2 := by
  simp only [thm9Acc, thm9Len]
  exact decide_eq_true_iff

/-- Language of `U` (for positive `p_l`): `U` accepts `w` iff `inL9 k p |w|`. -/
theorem thm9UFA_accepts {k : ℕ} {p : Fin k → ℕ} (hp : ∀ l, 0 < p l) (w : List Unit) :
    (thm9UFA k p).accepts w ↔ inL9 k p w.length := by
  have hlen : ∀ i, 0 < thm9Len k p i := by
    intro i
    cases i with
    | none => simp [thm9Len]
    | some l => exact Nat.mul_pos (hp l) (by omega)
  rw [thm9UFA, cycleNFA_accepts _ _ hlen]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | none =>
        rcases (thm9Acc_none_mod_iff k p _).mp hi with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    | some l => exact Or.inr (Or.inr (Or.inr ⟨l, (thm9Acc_some_mod_iff k p l (hp l) _).mp hi⟩))
  · rintro (h | h | h | ⟨l, hl⟩)
    · exact ⟨none, (thm9Acc_none_mod_iff k p _).mpr (Or.inl h)⟩
    · exact ⟨none, (thm9Acc_none_mod_iff k p _).mpr (Or.inr (Or.inl h))⟩
    · exact ⟨none, (thm9Acc_none_mod_iff k p _).mpr (Or.inr (Or.inr h))⟩
    · exact ⟨some l, (thm9Acc_some_mod_iff k p l (hp l) _).mpr hl⟩

/-- **FSTTCS Theorem 9, unambiguity of `U`:** for every `k` and every family `p` (no primality,
size, or coprimality assumption; in particular `p_l` may divide `k + 3`), `U` is a UFA. The
accepting residues modulo `k + 3` of the cycles are pairwise disjoint: `{0, 1, k + 2}` for `C'`
and `{l + 2}` for `C_l`. -/
theorem thm9UFA_isUnambiguous (k : ℕ) (p : Fin k → ℕ) : IsUnambiguousNFA (thm9UFA k p) := by
  refine cycleNFA_isUnambiguous _ _ (fun x i j hi hj => ?_)
  cases i with
  | none =>
      cases j with
      | none => rfl
      | some l' =>
          have h1 := (thm9Acc_none_mod_iff k p x).mp hi
          have h2 := thm9Acc_some_mod_res k p l' x hj
          have := l'.isLt
          omega
  | some l =>
      cases j with
      | none =>
          have h1 := thm9Acc_some_mod_res k p l x hi
          have h2 := (thm9Acc_none_mod_iff k p x).mp hj
          have := l.isLt
          omega
      | some l' =>
          have h1 := thm9Acc_some_mod_res k p l x hi
          have h2 := thm9Acc_some_mod_res k p l' x hj
          exact congrArg some (Fin.ext (by omega))

/-- Exact state count of `U`: `(k + 3) + ∑_l p_l * (k + 3)`. -/
theorem thm9UFA_card (k : ℕ) (p : Fin k → ℕ) :
    Fintype.card (CycState (thm9Len k p)) = (k + 3) + ∑ l, p l * (k + 3) := by
  rw [cycleNFA_card, Fintype.sum_option]
  rfl

/-! ## Section 6: The Exact Complement of `L · H` -/

/-- Membership of `(k + 3) * q + r` (with `r < k + 3`) in `L(U)`, in digit form. -/
theorem inL9_mul_add {k : ℕ} {p : Fin k → ℕ} {q r : ℕ} (hr : r < k + 3) :
    inL9 k p ((k + 3) * q + r) ↔
      r = 0 ∨ r = 1 ∨ r = k + 2 ∨ ∃ l : Fin k, r = l.val + 2 ∧ q % p l ≠ p l - 1 := by
  obtain ⟨h1, h2⟩ := divmod_eq hr (rfl : (k + 3) * q + r = (k + 3) * q + r)
  simp only [inL9, h1, h2]

/-- Length form of the complement of `L · H`: a length `x` is NOT of the form `i + j` with
`i ∈ L(U)` and `j < k` iff `(k + 3) * p_l ∣ x + 2` for every `l`, i.e. `x` has remainder
`k + 1 + (k + 3) * (p_l - 1)` modulo `(k + 3) * p_l` for every `l`. -/
theorem concat_len_iff {k : ℕ} {p : Fin k → ℕ} (hp : ∀ l, 0 < p l) (x : ℕ) :
    (∃ i j, i + j = x ∧ inL9 k p i ∧ j < k) ↔ ¬ ∀ l : Fin k, (k + 3) * p l ∣ x + 2 := by
  have hm : 0 < k + 3 := by omega
  have hx := Nat.div_add_mod x (k + 3)
  have hs := Nat.mod_lt x hm
  have hsx := Nat.mod_le x (k + 3)
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩ hall
    obtain ⟨c, hc⟩ := Nat.dvd_trans (Nat.dvd_mul_right (k + 3) (p ⟨0, by omega⟩))
      (hall ⟨0, by omega⟩)
    cases c with
    | zero => simp at hc
    | succ c =>
        have hc' := hc
        rw [Nat.mul_add, Nat.mul_one] at hc'
        have hie : i = (k + 3) * c + (k + 1 - j) := by omega
        rw [hie, inL9_mul_add (by omega)] at hi
        rcases hi with h | h | h | ⟨l, hl, hq⟩
        · omega
        · omega
        · omega
        · apply hq
          refine (mod_eq_pred_iff (hp l)).mpr ?_
          rw [hc] at hall
          exact Nat.dvd_of_mul_dvd_mul_left hm (hall l)
  · intro hnall
    by_contra hne
    apply hnall
    intro l
    have key : ∀ j, j < k → j ≤ x → ¬ inL9 k p (x - j) :=
      fun j hj _ hi => hne ⟨x - j, j, by omega, hi, hj⟩
    have hk : 0 < k := Nat.zero_lt_of_lt l.isLt
    have hsk : x % (k + 3) = k + 1 := by
      rcases (show x % (k + 3) < k ∨ x % (k + 3) = k ∨ x % (k + 3) = k + 1 ∨
          x % (k + 3) = k + 2 by omega) with h | h | h | h
      · exfalso
        apply key (x % (k + 3)) h hsx
        rw [show x - x % (k + 3) = (k + 3) * (x / (k + 3)) + 0 by omega, inL9_mul_add hm]
        exact Or.inl rfl
      · exfalso
        apply key (k - 1) (by omega) (by omega)
        rw [show x - (k - 1) = (k + 3) * (x / (k + 3)) + 1 by omega, inL9_mul_add (by omega)]
        exact Or.inr (Or.inl rfl)
      · exact h
      · exfalso
        apply key 0 hk (by omega)
        rw [show x - 0 = (k + 3) * (x / (k + 3)) + (k + 2) by omega, inL9_mul_add (by omega)]
        exact Or.inr (Or.inr (Or.inl rfl))
    have hq : x / (k + 3) % p l = p l - 1 := by
      by_contra hne'
      have hl := l.isLt
      apply key (k - 1 - l.val) (by omega) (by omega)
      rw [show x - (k - 1 - l.val) = (k + 3) * (x / (k + 3)) + (l.val + 2) by omega,
        inL9_mul_add (by omega)]
      exact Or.inr (Or.inr (Or.inr ⟨l, rfl, hne'⟩))
    have hd := (mod_eq_pred_iff (hp l)).mp hq
    rw [show x + 2 = (k + 3) * (x / (k + 3) + 1) by rw [Nat.mul_add]; omega]
    exact Nat.mul_dvd_mul_left (k + 3) hd

/-- `L(U) · H` membership in divisibility form: `w ∈ L(U) · H` iff some `(k + 3) * p_l` does
not divide `|w| + 2`. -/
theorem thm9_concat_iff {k : ℕ} {p : Fin k → ℕ} (hp : ∀ l, 0 < p l) (w : List Unit) :
    unaryConcat (thm9UFA k p) (chainNFA k) w ↔ ¬ ∀ l : Fin k, (k + 3) * p l ∣ w.length + 2 := by
  rw [unaryConcat_iff_lengths]
  simp only [thm9UFA_accepts hp, chainNFA_accepts, List.length_replicate]
  exact concat_len_iff hp _

/-- **FSTTCS Theorem 9, exact complement of `L · H`:** for `k ≥ 1` and positive `p_l`, put
`D = lcm_l ((k + 3) * p_l)`. Then `D ≥ 3` and `w ∈ L(U) · H` iff `|w| mod D ≠ D - 2`, i.e. the
complement of `L(U) · H` is the single residue class `-2` modulo `D`. -/
theorem thm9_concat_complement {k : ℕ} (hk : 1 ≤ k) {p : Fin k → ℕ} (hp : ∀ l, 0 < p l) :
    let D := Finset.univ.lcm (fun l : Fin k => (k + 3) * p l)
    3 ≤ D ∧ ∀ w : List Unit, unaryConcat (thm9UFA k p) (chainNFA k) w ↔ w.length % D ≠ D - 2 := by
  intro D
  have hDpos : 0 < D := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    obtain ⟨l, -, hl⟩ := Finset.lcm_eq_zero_iff.mp h0
    have := Nat.mul_pos (show 0 < k + 3 by omega) (hp l)
    omega
  have hdvd0 : (k + 3) * p ⟨0, by omega⟩ ∣ D := Finset.dvd_lcm (Finset.mem_univ _)
  have hD3 : 3 ≤ D := by
    have h1 := Nat.le_of_dvd hDpos hdvd0
    have h2 : k + 3 ≤ (k + 3) * p ⟨0, by omega⟩ := Nat.le_mul_of_pos_right _ (hp _)
    omega
  refine ⟨hD3, fun w => ?_⟩
  have hiff := dvd_add_two_iff (x := w.length) (by omega : 2 ≤ D)
  rw [thm9_concat_iff hp, Ne, ← hiff, Finset.lcm_dvd_iff]
  simp

/-! ## Section 7: Okhotin-Type Lower Bound for a Missing Residue Class -/

/-- The all-ones `D × D` rational matrix. -/
def onesMatrix (D : ℕ) : Matrix (Fin D) (Fin D) ℚ :=
  Matrix.of fun _ _ => 1

/-- `J * J = D • J` for the all-ones matrix `J`. -/
theorem onesMatrix_mul_self (D : ℕ) : onesMatrix D * onesMatrix D = (D : ℚ) • onesMatrix D := by
  ext i j
  simp [onesMatrix, Matrix.mul_apply]

/-- For `D ≥ 2`, the matrix `J - 1` has the explicit right inverse `J / (D - 1) - 1`. -/
theorem onesMatrix_sub_one_mul_inv {D : ℕ} (hD : 2 ≤ D) :
    (onesMatrix D - 1) * ((1 / ((D : ℚ) - 1)) • onesMatrix D - 1) = 1 := by
  have hD' : (2 : ℚ) ≤ D := by exact_mod_cast hD
  have hne : (D : ℚ) - 1 ≠ 0 := by linarith
  set c : ℚ := 1 / ((D : ℚ) - 1) with hc
  have hcD : c * D = c + 1 := by
    rw [hc]
    field_simp
    ring
  rw [sub_mul, mul_sub, mul_sub, Matrix.mul_smul, onesMatrix_mul_self, smul_smul, hcD, add_smul,
    one_smul, mul_one, one_mul, Matrix.one_mul]
  abel

/-- For residues `i, j, a < D`, `(i + (a + D - j)) mod D = a` iff `i = j`. -/
theorem shift_mod_eq_iff {D a i j : ℕ} (ha : a < D) (hi : i < D) (hj : j < D) :
    (i + (a + D - j)) % D = a ↔ i = j := by
  constructor
  · intro h
    have hdm := Nat.div_add_mod (i + (a + D - j)) D
    rw [h] at hdm
    set c := (i + (a + D - j)) / D
    rcases Nat.lt_or_ge c 2 with hc | hc
    · interval_cases c <;> omega
    · have : D * 2 ≤ D * c := Nat.mul_le_mul_left D hc
      omega
  · intro h
    subst h
    rw [show i + (a + D - i) = D * 1 + a by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

/-- **Okhotin-type lower bound:** for `D ≥ 2` and `a < D`, every UFA over the unary alphabet
recognizing `{ w | |w| mod D ≠ a }` has at least `D` states. The Schmidt matrix on the words
`a^i` (`i < D`) versus `a^(a + D - j)` (`j < D`) is `J - 1`, which is invertible over `ℚ`. -/
theorem ufa_mod_ne_card_ge {D a : ℕ} (hD : 2 ≤ D) (ha : a < D) {Q : Type} [Fintype Q]
    (B : RS59NFA Q Unit) (hB : IsUnambiguousNFA B)
    (hL : ∀ w, B.accepts w ↔ w.length % D ≠ a) : D ≤ Fintype.card Q := by
  classical
  let X : Fin D → List Unit := fun i => List.replicate i.val ()
  let Y : Fin D → List Unit := fun j => List.replicate (a + D - j.val) ()
  have hrank := schmidt_rank_lower_bound B hB (fun w => w.length % D ≠ a) hL X Y
  have hM : schmidtMatrix (fun w => w.length % D ≠ a) X Y = onesMatrix D - 1 := by
    ext i j
    rw [schmidtMatrix_apply]
    simp only [X, Y, List.length_append, List.length_replicate, Matrix.sub_apply, onesMatrix,
      Matrix.of_apply, Matrix.one_apply]
    simp only [ne_eq, shift_mod_eq_iff ha i.isLt j.isLt]
    by_cases h : i = j
    · simp [h]
    · simp [h, Fin.val_ne_of_ne h]
  have hle := Matrix.rank_mul_le_left (onesMatrix D - 1) ((1 / ((D : ℚ) - 1)) • onesMatrix D - 1)
  rw [onesMatrix_sub_one_mul_inv hD, Matrix.rank_one, Fintype.card_fin] at hle
  rw [hM] at hrank
  exact le_trans hle hrank

/-! ## Section 8: Main Theorem -/

/-- **FSTTCS Theorem 9 (concatenation blow-up), kernel-checked form.** For every `k ≥ 1`, with
`M = max (2^16) (k^2)`, there are `k` distinct primes `p_l ∈ [M, 8M]` such that the UFAs `U`
(cycles of `FSTTCS Theorem 9`) and `H` (`k`-state chain) satisfy `|U| ≤ (k + 3) * (1 + 8kM)`,
`|H| = k`, and every UFA recognizing `L(U) · L(H)` has at least `∏_l p_l ≥ M^k` states. -/
theorem theorem9_concat_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    let M := max (2 ^ 16) (k ^ 2)
    ∃ p : Fin k → ℕ,
      Function.Injective p ∧ (∀ l, (p l).Prime ∧ M ≤ p l ∧ p l ≤ 8 * M) ∧
      IsUnambiguousNFA (thm9UFA k p) ∧ IsUnambiguousNFA (chainNFA k) ∧
      Fintype.card (CycState (thm9Len k p)) ≤ (k + 3) * (1 + 8 * k * M) ∧
      Fintype.card (Fin k) = k ∧
      ∀ (Q : Type) [Fintype Q] (B : RS59NFA Q Unit), IsUnambiguousNFA B →
        (∀ w, B.accepts w ↔ unaryConcat (thm9UFA k p) (chainNFA k) w) →
          ∏ l, p l ≤ Fintype.card Q ∧ M ^ k ≤ Fintype.card Q := by
  intro M
  obtain ⟨P, hinj, hP⟩ := exists_chebyshev_primes hk
  have hP' : ∀ l, (P l).Prime ∧ M ≤ P l ∧ P l ≤ 8 * M := hP
  have hpos : ∀ l, 0 < P l := fun l => (hP' l).1.pos
  refine ⟨P, hinj, hP', thm9UFA_isUnambiguous k P, chainNFA_isUnambiguous k, ?_,
    Fintype.card_fin k, ?_⟩
  · rw [thm9UFA_card]
    have hsum : ∑ l, P l * (k + 3) ≤ ∑ _l : Fin k, 8 * M * (k + 3) :=
      Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_right _ (hP' l).2.2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have heq : (k + 3) + k * (8 * M * (k + 3)) = (k + 3) * (1 + 8 * k * M) := by ring
    omega
  · intro Q _ B hB hL
    obtain ⟨hD3, hcompl⟩ := thm9_concat_complement hk hpos
    set D := Finset.univ.lcm (fun l : Fin k => (k + 3) * P l) with hDdef
    have hlang : ∀ w, B.accepts w ↔ w.length % D ≠ D - 2 := fun w => (hL w).trans (hcompl w)
    have hcard : D ≤ Fintype.card Q := ufa_mod_ne_card_ge (by omega) (by omega) B hB hlang
    have hprod : ∏ l, P l ≤ D := by
      refine Nat.le_of_dvd (by omega) (prod_primes_dvd_of_dvd P hinj (fun l => (hP' l).1)
        (fun l => ?_) Finset.univ)
      exact Nat.dvd_trans (Nat.dvd_mul_left (P l) (k + 3)) (Finset.dvd_lcm (Finset.mem_univ l))
    have hpow : M ^ k ≤ ∏ l, P l := by
      have := Finset.pow_card_le_prod Finset.univ P M (fun l _ => (hP' l).2.1)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    exact ⟨le_trans hprod hcard, le_trans hpow (le_trans hprod hcard)⟩

/-- Polynomial size bound `(k + 3) * (1 + 8 * k * max (2^16) (k^2)) ≤ (32 * (k + 3))^4`. -/
theorem thm9_size_poly (k : ℕ) :
    (k + 3) * (1 + 8 * k * max (2 ^ 16) (k ^ 2)) ≤ (32 * (k + 3)) ^ 4 := by
  set t := k + 3 with ht
  have ht1 : 1 ≤ t := by omega
  have hkt : k ≤ t := by omega
  have hM : max (2 ^ 16) (k ^ 2) ≤ 2 ^ 16 * t ^ 2 := by
    have h1 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht1
    have h2 : k ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hkt 2
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  have h3 : 8 * k * max (2 ^ 16) (k ^ 2) ≤ 8 * t * (2 ^ 16 * t ^ 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 hkt) hM
  have h4 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ ht1
  have h5 : 1 + 8 * k * max (2 ^ 16) (k ^ 2) ≤ 2 ^ 20 * t ^ 3 := by nlinarith
  calc t * (1 + 8 * k * max (2 ^ 16) (k ^ 2)) ≤ t * (2 ^ 20 * t ^ 3) := Nat.mul_le_mul_left t h5
    _ = (32 * t) ^ 4 := by ring

/-- **FSTTCS Theorem 9, asymptotic packaging (pure `ℕ`).** For every `k ≥ 1` there are UFAs `U`
and `H` whose larger size `n` satisfies `n ≤ (32 * (k + 3))^4` (hence also the paper's form
`n ≤ (32 * (k + 3))^6`), while every UFA for `L(U) · L(H)` has at least `2^(16 k)` and at least
`k^(2 k)` states. Since `k + 3 ≥ n^(1/4) / 32`, this is a `2^Ω(n^(1/4) log n)` lower bound,
stronger than the printed `2^Ω(n^(1/6))`. -/
theorem theorem9_asymptotic {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : Fin k → ℕ,
      IsUnambiguousNFA (thm9UFA k p) ∧ IsUnambiguousNFA (chainNFA k) ∧
      max (Fintype.card (CycState (thm9Len k p))) (Fintype.card (Fin k)) ≤ (32 * (k + 3)) ^ 4 ∧
      max (Fintype.card (CycState (thm9Len k p))) (Fintype.card (Fin k)) ≤ (32 * (k + 3)) ^ 6 ∧
      ∀ (Q : Type) [Fintype Q] (B : RS59NFA Q Unit), IsUnambiguousNFA B →
        (∀ w, B.accepts w ↔ unaryConcat (thm9UFA k p) (chainNFA k) w) →
          2 ^ (16 * k) ≤ Fintype.card Q ∧ k ^ (2 * k) ≤ Fintype.card Q := by
  obtain ⟨p, -, -, hU, hH, hsz, hHc, hlb⟩ := theorem9_concat_lower_bound hk
  have h4 : max (Fintype.card (CycState (thm9Len k p))) (Fintype.card (Fin k)) ≤
      (32 * (k + 3)) ^ 4 := by
    refine max_le (le_trans hsz (thm9_size_poly k)) ?_
    rw [hHc]
    have : k ≤ 32 * (k + 3) := by omega
    calc k ≤ 32 * (k + 3) := this
      _ = (32 * (k + 3)) ^ 1 := (pow_one _).symm
      _ ≤ (32 * (k + 3)) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨p, hU, hH, h4, le_trans h4 (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
  intro Q _ B hB hL
  have hM := (hlb Q B hB hL).2
  refine ⟨?_, ?_⟩
  · calc 2 ^ (16 * k) = (2 ^ 16) ^ k := pow_mul 2 16 k
      _ ≤ (max (2 ^ 16) (k ^ 2)) ^ k := Nat.pow_le_pow_left (le_max_left _ _) k
      _ ≤ Fintype.card Q := hM
  · calc k ^ (2 * k) = (k ^ 2) ^ k := pow_mul k 2 k
      _ ≤ (max (2 ^ 16) (k ^ 2)) ^ k := Nat.pow_le_pow_left (le_max_right _ _) k
      _ ≤ Fintype.card Q := hM

/-! ## Section 9: The Printed arXiv Theorem 13 Automaton Is Ambiguous -/

/-- Cycle lengths of the arXiv Theorem 13 automaton with `m = k + 2`: `C'` has length `m` and
`C_l` has length `p_l * m`. -/
def thm13Len (k : ℕ) (p : Fin k → ℕ) : Option (Fin k) → ℕ
  | none => k + 2
  | some l => p l * (k + 2)

/-- Accepting residues of the arXiv Theorem 13 automaton exactly as printed: `C'` accepts state
`1`; `C_l` accepts states `l + 1 + h * m` for `h = 0, ..., p_l - 2`. -/
def thm13AccPrinted (k : ℕ) (p : Fin k → ℕ) : Option (Fin k) → ℕ → Bool
  | none, r => decide (r = 1)
  | some l, r => decide (r ∈ (List.range (p l - 1)).map (fun h => l.val + 1 + h * (k + 2)))

/-- **Erratum witness (arXiv Theorem 13):** with the printed accepting states `l + 1 + h * m`,
the automaton is NOT unambiguous as soon as `k ≥ 1` and `p_0 ≥ 2`: the one-letter word has an
accepting run through `C'` (state `1`) and another through `C_0` (state `0 + 1 + 0 * m`). -/
theorem thm13Printed_not_unambiguous {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℕ)
    (hp : 2 ≤ p ⟨0, by omega⟩) :
    ¬ IsUnambiguousNFA (cycleNFA (thm13Len k p) (thm13AccPrinted k p)) := by
  intro hU
  have hlen0 : 2 ≤ thm13Len k p (some ⟨0, by omega⟩) := by
    simp only [thm13Len]
    nlinarith
  let r₁ : AcceptingRun (cycleNFA (thm13Len k p) (thm13AccPrinted k p)) [()] :=
    { state := fun t => ⟨none, ⟨t.val, by
        have := t.isLt
        simp only [List.length_singleton] at this
        show t.val < k + 2
        omega⟩⟩
      start_mem := by simp [cycleNFA]
      step_mem := by
        intro i
        simp [cycleNFA, thm13Len]
      accept_mem := by simp [cycleNFA, thm13AccPrinted] }
  let r₂ : AcceptingRun (cycleNFA (thm13Len k p) (thm13AccPrinted k p)) [()] :=
    { state := fun t => ⟨some ⟨0, by omega⟩, ⟨t.val, by
        have := t.isLt
        simp only [List.length_singleton] at this
        omega⟩⟩
      start_mem := by simp [cycleNFA]
      step_mem := by
        intro i
        have hi : i.val = 0 := by
          have := i.isLt
          simp only [List.length_singleton] at this
          omega
        simp only [cycleNFA, decide_eq_true_eq, Fin.val_succ, Fin.val_castSucc, hi, true_and,
          Nat.zero_add]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      accept_mem := by
        simp only [cycleNFA, thm13AccPrinted, Fin.val_last, List.length_singleton,
          decide_eq_true_eq, List.mem_map, List.mem_range]
        exact ⟨0, by omega, by simp⟩ }
  have h := congrArg (fun r => (AcceptingRun.state r 0).1) ((hU [()]).elim r₁ r₂)
  simp [r₁, r₂] at h

end PNP.CzerwinskiDGHJSS23ConcatenationLowerBound
