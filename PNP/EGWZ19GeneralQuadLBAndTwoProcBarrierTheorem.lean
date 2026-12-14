/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import PNP.EGWZ19OneShotAndRestrictedBounds

/-!
# General Quadratic Lower Bound and Two-Process Barrier (Ellen–Gelashvili–Woelfel–Zhu, 2019/2021)

Formalizes Sections 6 and 7 of:
- Faith Ellen, Rati Gelashvili, Philipp Woelfel, and Leqi Zhu,
  *Space Lower Bounds for the Signal Detection Problem*,
  STACS 2019 (`doi:10.4230/LIPIcs.STACS.2019.26`) and
  *Theory of Computing Systems* 65:791–804, 2021 (`doi:10.1007/s00224-020-09993-6`).

## Contents

1. **General Finite-Blackboard Recurrence (Section 6, `Lemma 7`):**
   - `schedPrefixBound α`: numeric representation of `M(α)` ranging in `{0, ..., n}`.
   - `lemma7_general_recurrence`: from any configuration `C₀` over a finite blackboard domain `V`,
     one can reach a configuration `D` such that for any pair of schedules `(α, β)`, some
     `(M(α) ∪ M(β) ∪ {s})`-only schedule `γ` satisfies `v(D α γ) = v(D β)`.
2. **Distinguishing Schedules `δ(i, j)` and Sharpened `Theorem 1` (`m ≥ n(n+1)/2 + 1`):**
   - `deltaSched n i j`: the schedule `r_0 s r_1 s ... r_{i-1} s r_i ... r_{j-1}` for `0 ≤ i < j ≤ n`,
     extended inline with the extra schedule `δ(n, n) = r_0 s ... r_{n-1} s`.
   - `lemma8_sharpened_delta_distinct` & `lemma8_delta_distinct`: all `n(n+1)/2 + 1` blackboard
     values `v(D δ(i, j))` are pairwise distinct.
   - `theorem1_general_sharpened_lower_bound`: proves `n * (n + 1) / 2 + 1 ≤ m` for every `n : ℕ`
     (matching `2^n` tightly at `n = 0, 1, 2`), yielding the paper's `n * (n + 1) / 2 ≤ m`
     (`theorem1_general_lower_bound`) as an immediate corollary.
   - Concrete witnesses showing that starting directly from `C₀` fails `Lemma 8` on
     `bitvectorProtocol 2`, whereas the Lemma 7 recurrence configuration `D = C₀ s` achieves all
     `4 = 2 * 3 / 2 + 1` distinct values.
3. **Two-Process `m = 16` Proof-Technique Barrier (Section 7, `Algorithm 1`, `Lemmas 9–12`):**
   - `alg1Protocol`: exact formalization of `Algorithm 1` (including Line 9 resetting `position := 0`).
   - `Alg1Inv`: clean 3-clause structural inductive invariant holding on all reachable configurations.
   - `lemma9_alg1_pair_distinct` (Lemma 9, correcting the printed index typo in the prose proof),
     `lemma10_alg1_sig_readers_eq` (Lemma 10: `∀ C reachable, v(C s r_0) = v(C s r_1)`),
     `lemma11_alg1_readerOnly_card_le_three` (Lemma 11: at most `3` `{r_0, r_1}`-only blackboard
     values from any reachable `C`), and `lemma12_alg1_solves` (Lemma 12: universal correctness).
   - Explicit refutation witnesses: `alg1ProseCase4Buggy` (literal Prose Case 4 omitting
     `position := 0`) breaks both Lemma 10 and Lemma 11 (reaching `5 > 3` reader-only values
     from `[r_0, s, r_1, s]`), and `alg1BothFalseInit` (initializing `both = false`) breaks both
     Lemma 9 and Lemma 10 in a single step.
-/

namespace PNP.EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem

open PNP.EGWZ19SignalDetectionCore
open PNP.EGWZ19SignalDetectionCore.SignalDetectionSys
open PNP.EGWZ19OneShotAndRestrictedBounds

/-! ## Section 1: Schedule Prefix Bounds and Lemma 7 (Section 6) -/

/-- Numeric bound for `M(α)`: `0` if no reader takes a step in `α`, and `(max i) + 1` over all
readers `r_i` occurring in `α`. -/
def schedPrefixBound {n : Nat} : Schedule n → Nat
  | [] => 0
  | .sig :: α => schedPrefixBound α
  | .reader i :: α => max (i.1 + 1) (schedPrefixBound α)

/-- `schedPrefixBound α` always lies in `{0, ..., n}`. -/
theorem schedPrefixBound_le {n : Nat} (α : Schedule n) : schedPrefixBound α ≤ n := by
  induction α with
  | nil => exact Nat.zero_le n
  | cons p α ih =>
    cases p with
    | sig => exact ih
    | reader i => exact max_le i.2 ih

/-- `schedPrefixBound` distributes over schedule concatenation as `max`. -/
theorem schedPrefixBound_append {n : Nat} (α β : Schedule n) :
    schedPrefixBound (α ++ β) = max (schedPrefixBound α) (schedPrefixBound β) := by
  induction α with
  | nil => simp [schedPrefixBound]
  | cons p α ih =>
    cases p with
    | sig => exact ih
    | reader i =>
      simp only [List.cons_append, schedPrefixBound, ih, Nat.max_assoc]

/-- Any schedule with `schedPrefixBound α ≤ k` is `(M_k ∪ {s})`-only. -/
theorem onlyFrom_of_schedPrefixBound_le {n : Nat} {α : Schedule n} {k : Nat}
    (hle : schedPrefixBound α ≤ k) :
    OnlyFrom (fun p => p = Proc.sig ∨ prefixSet k p) α := by
  induction α with
  | nil => exact OnlyFrom_nil _
  | cons p α ih =>
    rw [OnlyFrom_cons]
    cases p with
    | sig => exact ⟨Or.inl rfl, ih hle⟩
    | reader i =>
      simp only [schedPrefixBound, max_le_iff] at hle
      exact ⟨Or.inr hle.1, ih hle.2⟩

/-- **Lemma 7 (Section 6):** Over a finite blackboard domain `V`, from any configuration `C₀`
it is possible to reach a configuration `D` such that for every pair of schedules `(α, β)`,
there exists an `(M(α) ∪ M(β) ∪ {s})`-only schedule `γ` with `v(D α γ) = v(D β)`. -/
theorem lemma7_general_recurrence {n : Nat} {V S_s S_r : Type} [Fintype V]
    (sys : SignalDetectionSys n V S_s S_r) (C₀ : Config n V S_s S_r) :
    ∃ αD : Schedule n,
      let D := sys.exec C₀ αD
      ∀ α β : Schedule n, ∃ γ : Schedule n,
        OnlyFrom (fun p => p = Proc.sig ∨
          prefixSet (max (schedPrefixBound α) (schedPrefixBound β)) p) γ ∧
        (sys.exec D (α ++ γ)).bb = (sys.exec D β).bb := by
  classical
  by_contra hno
  dsimp only at hno
  push Not at hno
  let ReachFrom := {C : Config n V S_s S_r // ∃ αD : Schedule n, sys.exec C₀ αD = C}
  have hbad : ∀ C : ReachFrom, ∃ α β : Schedule n,
      ∀ γ : Schedule n,
        OnlyFrom (fun p => p = Proc.sig ∨
          prefixSet (max (schedPrefixBound α) (schedPrefixBound β)) p) γ →
        (sys.exec C.1 (α ++ γ)).bb ≠ (sys.exec C.1 β).bb := by
    rintro ⟨C, αD, rfl⟩
    exact hno αD
  choose αOf βOf hpair using hbad
  let stepRec : ReachFrom → ReachFrom := fun C =>
    ⟨sys.exec C.1 (αOf C),
      let ⟨αD, hEq⟩ := C.2
      ⟨αD ++ αOf C, by rw [exec_append, hEq]⟩⟩
  let seq : Nat → ReachFrom :=
    Nat.rec ⟨C₀, ⟨[], rfl⟩⟩ (fun _ prev => stepRec prev)
  let f : Nat → Fin (n + 1) := fun j =>
    ⟨max (schedPrefixBound (αOf (seq j))) (schedPrefixBound (βOf (seq j))),
      Nat.lt_succ_of_le (max_le (schedPrefixBound_le _) (schedPrefixBound_le _))⟩
  obtain ⟨M, k₀, htail, hinf⟩ := exists_infinitely_many_max_tail f
  obtain ⟨idx, hstrict, hk₀_le, hidx_eq⟩ := exists_strictMono_of_frequently hinf k₀
  have hseg : ∀ a b : Nat, k₀ ≤ a → a ≤ b →
      ∃ δ : Schedule n,
        OnlyFrom (fun p => p = Proc.sig ∨ prefixSet M.1 p) δ ∧
        sys.exec (seq a).1 δ = (seq b).1 := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact ⟨[], OnlyFrom_nil _, rfl⟩
    | succ d ih =>
      obtain ⟨δ, hδ_only, hδ_eq⟩ := ih (by omega)
      refine ⟨δ ++ αOf (seq (a + d)), ?_, ?_⟩
      · rw [OnlyFrom_append]
        refine ⟨hδ_only, onlyFrom_of_schedPrefixBound_le ?_⟩
        have hle : (f (a + d)).1 ≤ M.1 := htail (a + d) (by omega)
        exact le_trans (le_max_left _ _) hle
      · rw [exec_append, hδ_eq]
        rfl
  let val : Nat → V := fun r => (sys.exec (seq (idx r)).1 (βOf (seq (idx r)))).bb
  have hinj : Function.Injective val := by
    intro r₁ r₂ heq
    by_contra hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this heq.symm (Ne.symm hne) (by omega)
    have hk_lt : idx r₁ < idx r₂ := hstrict hlt
    have hk_ge : k₀ ≤ idx r₁ := le_trans hk₀_le (hstrict.monotone (Nat.zero_le r₁))
    obtain ⟨δ, hδ_only, hδ_eq⟩ := hseg (idx r₁ + 1) (idx r₂) (by omega) hk_lt
    let γ : Schedule n := δ ++ βOf (seq (idx r₂))
    have hM_k : max (schedPrefixBound (αOf (seq (idx r₁))))
        (schedPrefixBound (βOf (seq (idx r₁)))) = M.1 := congrArg Fin.val (hidx_eq r₁)
    have hM_l : max (schedPrefixBound (αOf (seq (idx r₂))))
        (schedPrefixBound (βOf (seq (idx r₂)))) = M.1 := congrArg Fin.val (hidx_eq r₂)
    have hγ_only : OnlyFrom (fun p => p = Proc.sig ∨
        prefixSet (max (schedPrefixBound (αOf (seq (idx r₁))))
          (schedPrefixBound (βOf (seq (idx r₁))))) p) γ := by
      rw [hM_k, OnlyFrom_append]
      refine ⟨hδ_only, onlyFrom_of_schedPrefixBound_le ?_⟩
      rw [← hM_l]
      exact le_max_right _ _
    have hne_bb := hpair (seq (idx r₁)) γ hγ_only
    have hchain : sys.exec (seq (idx r₁)).1 (αOf (seq (idx r₁)) ++ γ) =
        sys.exec (seq (idx r₂)).1 (βOf (seq (idx r₂))) := by
      simp only [γ]
      rw [← List.append_assoc, exec_append, exec_append]
      change sys.exec (sys.exec (seq (idx r₁ + 1)).1 δ) (βOf (seq (idx r₂))) = _
      rw [hδ_eq]
    rw [hchain] at hne_bb
    exact hne_bb heq.symm
  have hinj_fin : Function.Injective (fun t : Fin (Fintype.card V + 1) => val t.1) :=
    fun a b h => Fin.ext (hinj h)
  have h := card_le_bb_via_succinctDS (fun t : Fin (Fintype.card V + 1) => val t.1) hinj_fin
  simp at h

/-! ## Section 2: Schedules `δ(i, j)`, Lemma 8, and Sharpened Theorem 1 (`m ≥ n(n+1)/2 + 1`) -/

/-- Alternating prefix schedule `r_0 s r_1 s ... r_{i-1} s`. -/
def sigPrefix (n : Nat) : (i : Nat) → i ≤ n → Schedule n
  | 0, _ => []
  | i + 1, hi => sigPrefix n i (Nat.le_of_succ_le hi) ++ [.reader ⟨i, hi⟩, .sig]

/-- Reader-only contiguous slice `r_i r_{i+1} ... r_{j-1}` (empty when `j ≤ i`). -/
def readerRange (n i : Nat) : (j : Nat) → j ≤ n → Schedule n
  | 0, _ => []
  | j + 1, hj =>
      if i ≤ j then readerRange n i j (Nat.le_of_succ_le hj) ++ [.reader ⟨j, hj⟩]
      else []

/-- The Section 6 schedule `δ(i, j) = r_0 s ... r_{i-1} s r_i ... r_{j-1}` for `0 ≤ i ≤ j ≤ n`.
When `0 ≤ i < j ≤ n`, this matches the paper's `δ(i, j)`; when `i = j = n`, it equals the
sharpening schedule `δ(n, n) = r_0 s ... r_{n-1} s`. -/
def deltaSched (n i j : Nat) (hi : i ≤ j) (hj : j ≤ n) : Schedule n :=
  sigPrefix n i (le_trans hi hj) ++ readerRange n i j hj

/-- `schedPrefixBound` of `sigPrefix n i` is at most `i`. -/
theorem schedPrefixBound_sigPrefix (n i : Nat) (hi : i ≤ n) :
    schedPrefixBound (sigPrefix n i hi) ≤ i := by
  induction i with
  | zero => exact le_refl 0
  | succ i ih =>
    simp only [sigPrefix, schedPrefixBound_append, schedPrefixBound, max_le_iff]
    exact ⟨le_trans (ih (Nat.le_of_succ_le hi)) (Nat.le_succ i), le_refl _, Nat.zero_le _⟩

/-- `schedPrefixBound` of `readerRange n i j` is at most `j`. -/
theorem schedPrefixBound_readerRange (n i j : Nat) (hj : j ≤ n) :
    schedPrefixBound (readerRange n i j hj) ≤ j := by
  induction j with
  | zero => exact le_refl 0
  | succ j ih =>
    unfold readerRange
    split_ifs with h
    · simp only [schedPrefixBound_append, schedPrefixBound, max_le_iff]
      exact ⟨le_trans (ih (Nat.le_of_succ_le hj)) (Nat.le_succ j), le_refl _, Nat.zero_le _⟩
    · exact Nat.zero_le _

/-- `schedPrefixBound` of `deltaSched n i j` is at most `j`. -/
theorem schedPrefixBound_deltaSched (n i j : Nat) (hi : i ≤ j) (hj : j ≤ n) :
    schedPrefixBound (deltaSched n i j hi hj) ≤ j := by
  rw [deltaSched, schedPrefixBound_append]
  exact max_le (le_trans (schedPrefixBound_sigPrefix n i _) hi) (schedPrefixBound_readerRange n i j hj)

/-- The signaller never appears in `readerRange n i j`. -/
theorem sig_not_mem_readerRange (n i j : Nat) (hj : j ≤ n) :
    Proc.sig ∉ readerRange n i j hj := by
  induction j with
  | zero => simp [readerRange]
  | succ j ih =>
    unfold readerRange
    split_ifs with h
    · intro hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact ih (Nat.le_of_succ_le hj) h1
      · cases h2
    · simp

/-- No reader with index `≥ i` appears in `sigPrefix n i`. -/
theorem reader_not_mem_sigPrefix_of_ge (n i : Nat) (hi : i ≤ n) {r : Fin n} (hr : i ≤ r.1) :
    Proc.reader r ∉ sigPrefix n i hi := by
  induction i with
  | zero => simp [sigPrefix]
  | succ i ih =>
    intro hmem
    simp only [sigPrefix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 | h3
    · exact ih (Nat.le_of_succ_le hi) (by omega) h1
    · have hval := congrArg Fin.val (Proc.reader.inj h2)
      dsimp only at hval
      omega
    · cases h3

/-- No reader with index `< i` appears in `readerRange n i j`. -/
theorem reader_not_mem_readerRange_of_lt (n i j : Nat) (hj : j ≤ n) {r : Fin n} (hr : r.1 < i) :
    Proc.reader r ∉ readerRange n i j hj := by
  induction j with
  | zero => simp [readerRange]
  | succ j ih =>
    unfold readerRange
    split_ifs with h
    · intro hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact ih (Nat.le_of_succ_le hj) h1
      · have hval := congrArg Fin.val (Proc.reader.inj h2)
        dsimp only at hval
        omega
    · simp

/-- No reader with index `≥ j` appears in `readerRange n i j`. -/
theorem reader_not_mem_readerRange_of_ge (n i j : Nat) (hj : j ≤ n) {r : Fin n} (hr : j ≤ r.1) :
    Proc.reader r ∉ readerRange n i j hj := by
  induction j with
  | zero => simp [readerRange]
  | succ j ih =>
    unfold readerRange
    split_ifs with h
    · intro hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact ih (Nat.le_of_succ_le hj) (by omega) h1
      · have hval := congrArg Fin.val (Proc.reader.inj h2)
        dsimp only at hval
        omega
    · simp

/-- Splitting `sigPrefix n k` at an earlier index `i < k`: exposes `[r_i, s]` with `r_i` absent
from the remaining suffix. -/
theorem sigPrefix_split (n : Nat) {i k : Nat} (hlt : i < k) (hk : k ≤ n) :
    ∃ tail : Schedule n,
      sigPrefix n k hk = sigPrefix n i (by omega) ++ [.reader ⟨i, by omega⟩, .sig] ++ tail ∧
      Proc.reader ⟨i, by omega⟩ ∉ tail := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : i = k
    · subst heq
      exact ⟨[], by simp [sigPrefix], by simp⟩
    · obtain ⟨tail, hEq, hnot⟩ := ih (by omega) (Nat.le_of_succ_le hk)
      refine ⟨tail ++ [.reader ⟨k, hk⟩, .sig], ?_, ?_⟩
      · simp [sigPrefix, hEq, List.append_assoc]
      · intro hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ht | hr | hs
        · exact hnot ht
        · have hval := congrArg Fin.val (Proc.reader.inj hr)
          dsimp only at hval
          omega
        · cases hs

/-- Peeling off the first reader `r_i` from a nonempty `readerRange n i j` (`i < j`). -/
theorem readerRange_split_head (n : Nat) {i j : Nat} (hlt : i < j) (hj : j ≤ n) :
    readerRange n i j hj = [.reader ⟨i, by omega⟩] ++ readerRange n (i + 1) j hj := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq
      have hnot : ¬ (i + 1 ≤ i) := by omega
      have hnot2 : ∀ m (hm : m ≤ n), m ≤ i → readerRange n i m hm = [] := by
        intro m hm hmi
        cases m with
        | zero => rfl
        | succ m =>
          unfold readerRange
          have : ¬ (i ≤ m) := by omega
          simp [this]
      unfold readerRange
      simp only [le_refl, ↓reduceIte, hnot]
      rw [hnot2 i (Nat.le_of_succ_le hj) (le_refl i)]
      simp
    · have hij : i < j := by omega
      have h1 : i ≤ j := by omega
      have h2 : i + 1 ≤ j := by omega
      conv_lhs => unfold readerRange
      conv_rhs => unfold readerRange
      simp only [h1, h2, ↓reduceIte]
      rw [ih hij (Nat.le_of_succ_le hj), List.append_assoc]

/-- Splitting `readerRange n i j'` at an intermediate index `i ≤ j ≤ j'`. -/
theorem readerRange_split_mid (n : Nat) {i j j' : Nat} (hij : i ≤ j) (hjj' : j ≤ j')
    (hj' : j' ≤ n) :
    readerRange n i j' hj' =
      readerRange n i j (le_trans hjj' hj') ++ readerRange n j j' hj' := by
  induction j' with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [readerRange]
  | succ j' ih =>
    by_cases heq : j = j' + 1
    · subst heq
      have hnot : ¬ (j' + 1 ≤ j') := by omega
      conv_rhs => rhs; unfold readerRange
      simp [hnot]
    · have hjle : j ≤ j' := by omega
      have hile : i ≤ j' := by omega
      conv_lhs => unfold readerRange
      conv_rhs => rhs; unfold readerRange
      simp only [hile, hjle, ↓reduceIte]
      rw [ih hjle (Nat.le_of_succ_le hj'), List.append_assoc]

/-- **Sharpened Lemma 8 (Section 6 + inline upgrade):** On any reachable recurrence configuration
`D` satisfying Lemma 7's property, all `n(n+1)/2 + 1` schedules `δ(i, j)` for `0 ≤ i < j ≤ n`
together with `δ(n, n) = r_0 s ... r_{n-1} s` yield pairwise distinct blackboard values. -/
theorem lemma8_sharpened_delta_distinct {n : Nat} {V S_s S_r : Type}
    {sys : SignalDetectionSys n V S_s S_r} (hsol : sys.SolvesSignalDetection)
    {αD : Schedule n}
    (hrec : ∀ α β : Schedule n, ∃ γ : Schedule n,
      OnlyFrom (fun p => p = Proc.sig ∨
        prefixSet (max (schedPrefixBound α) (schedPrefixBound β)) p) γ ∧
      (sys.exec (sys.exec sys.initConfig αD) (α ++ γ)).bb =
        (sys.exec (sys.exec sys.initConfig αD) β).bb)
    {i j i' j' : Nat}
    (hij : i ≤ j) (hj : j ≤ n) (hvalid : i < j ∨ (i = n ∧ j = n))
    (hij' : i' ≤ j') (hj' : j' ≤ n) (hvalid' : i' < j' ∨ (i' = n ∧ j' = n))
    (hne : i ≠ i' ∨ j ≠ j') :
    (sys.exec (sys.exec sys.initConfig αD) (deltaSched n i j hij hj)).bb ≠
      (sys.exec (sys.exec sys.initConfig αD) (deltaSched n i' j' hij' hj')).bb := by
  set D := sys.exec sys.initConfig αD
  by_cases hi_eq : i = i'
  · subst hi_eq
    have hj_ne : j ≠ j' := by
      rcases hne with h | h
      · exact False.elim (h rfl)
      · exact h
    have hcase : ∀ (a b : Nat) (hia : i ≤ a) (ha : a ≤ n) (hva : i < a ∨ (i = n ∧ a = n))
        (hib : i ≤ b) (hb : b ≤ n) (_hvb : i < b ∨ (i = n ∧ b = n)),
        a < b →
        (sys.exec D (deltaSched n i a hia ha)).bb ≠
          (sys.exec D (deltaSched n i b hib hb)).bb := by
      intro a b hia ha hva hib hb _hvb hab
      have hia_lt : i < a := by
        rcases hva with h | ⟨rfl, rfl⟩
        · exact h
        · omega
      have hsplit : deltaSched n i b hib hb =
          deltaSched n i a hia ha ++ readerRange n a b hb := by
        simp only [deltaSched, List.append_assoc]
        rw [readerRange_split_mid n hia (Nat.le_of_lt hab) hb]
      obtain ⟨γ, hγ_only, hγ_eq⟩ := hrec (deltaSched n i a hia ha ++ [.sig]) (deltaSched n i a hia ha)
      have hbound : max (schedPrefixBound (deltaSched n i a hia ha ++ [.sig]))
          (schedPrefixBound (deltaSched n i a hia ha)) ≤ a := by
        rw [schedPrefixBound_append]
        simp only [schedPrefixBound, max_le_iff]
        exact ⟨⟨schedPrefixBound_deltaSched n i a hia ha, Nat.zero_le _⟩,
          schedPrefixBound_deltaSched n i a hia ha⟩
      have hγ_le_a : OnlyFrom (fun p => p = Proc.sig ∨ prefixSet a p) γ :=
        OnlyFrom_mono (fun p hp => by
          rcases hp with rfl | hpref
          · exact Or.inl rfl
          · cases p with
            | sig => cases hpref
            | reader r => exact Or.inr (lt_of_lt_of_le hpref hbound)) hγ_only
      intro hbb_eq
      set Dia := sys.exec D (deltaSched n i a hia ha)
      set Dib := sys.exec D (deltaSched n i b hib hb)
      have hInd : Indist (fun p => p = Proc.sig ∨ prefixSet a p) Dib Dia := by
        refine ⟨hbb_eq.symm, ?_, ?_⟩
        · intro _
          change (sys.exec D (deltaSched n i b hib hb)).sigState = Dia.sigState
          rw [hsplit, exec_append]
          exact sigState_exec_of_not_mem sys Dia (sig_not_mem_readerRange n a b hb)
        · intro r hr
          rcases hr with hcontra | hlt_a
          · cases hcontra
          · change (sys.exec D (deltaSched n i b hib hb)).readerState r = Dia.readerState r
            rw [hsplit, exec_append]
            exact readerState_exec_of_not_mem sys Dia
              (reader_not_mem_readerRange_of_lt n a b hb hlt_a)
      have hsg_only : OnlyFrom (fun p => p = Proc.sig ∨ prefixSet a p) ([.sig] ++ γ) := by
        rw [OnlyFrom_append]
        exact ⟨fun p hp => by simp only [List.mem_singleton] at hp; exact Or.inl hp, hγ_le_a⟩
      have hInd_after := hInd.exec sys hsg_only
      have hbb_loop : (sys.exec Dib ([.sig] ++ γ)).bb = Dib.bb := by
        rw [hInd_after.1]
        change (sys.exec (sys.exec D (deltaSched n i a hia ha)) ([.sig] ++ γ)).bb = Dib.bb
        rw [← exec_append, ← List.append_assoc, hγ_eq]
        exact hbb_eq
      let ra : Fin n := ⟨a, by omega⟩
      have hnra_tail : Proc.reader ra ∉ readerRange n (a + 1) b hb :=
        reader_not_mem_readerRange_of_lt n (a + 1) b hb (by simp [ra])
      have hnra_γ : Proc.reader ra ∉ γ := by
        intro hmem
        rcases hγ_le_a (.reader ra) hmem with hcontra | hlt
        · cases hcontra
        · exact absurd hlt (by simp [prefixSet, ra])
      have hnra_sg : Proc.reader ra ∉ ([.sig] ++ γ) := by
        simp [hnra_γ]
      have hsplit_head : readerRange n a b hb = [.reader ra] ++ readerRange n (a + 1) b hb :=
        readerRange_split_head n hab hb
      let pref : Schedule n := αD ++ deltaSched n i a hia ha
      let tail : Schedule n := readerRange n (a + 1) b hb
      have hDib_eq : Dib = sys.exec sys.initConfig (pref ++ [.reader ra] ++ tail) := by
        simp [Dib, D, pref, tail, hsplit, hsplit_head, exec_append, List.append_assoc]
      have hDibsg_eq : sys.exec Dib ([.sig] ++ γ) =
          sys.exec sys.initConfig (pref ++ [.reader ra] ++ (tail ++ [.sig] ++ γ)) := by
        simp [hDib_eq, exec_append, List.append_assoc]
      have hst_ra : (sys.exec Dib ([.sig] ++ γ)).readerState ra = Dib.readerState ra :=
        readerState_exec_of_not_mem sys Dib hnra_sg
      have hout1 : sys.readerOut Dib ra = false := by
        rw [hDib_eq]
        have h := hsol pref tail ra hnra_tail trivial
        have hns : Proc.sig ∉ tail := sig_not_mem_readerRange n (a + 1) b hb
        rw [decide_eq_false hns] at h
        exact h
      have hnra_tail2 : Proc.reader ra ∉ tail ++ [.sig] ++ γ := by
        simp [tail, hnra_tail, hnra_γ]
      have hout2 : sys.readerOut (sys.exec Dib ([.sig] ++ γ)) ra = true := by
        rw [hDibsg_eq]
        have h := hsol pref (tail ++ [.sig] ++ γ) ra hnra_tail2 trivial
        have hsig : Proc.sig ∈ tail ++ [.sig] ++ γ := by simp
        rw [decide_eq_true hsig] at h
        exact h
      exact bb_ne_of_readerOut_ne sys hst_ra (by rw [hout2, hout1]; decide) hbb_loop
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · exact hcase j j' hij hj hvalid hij' hj' hvalid' hlt
    · exact Ne.symm (hcase j' j hij' hj' hvalid' hij hj hvalid hgt)
  · have hcase : ∀ (a b a' b' : Nat)
        (hab : a ≤ b) (hb : b ≤ n) (hv : a < b ∨ (a = n ∧ b = n))
        (hab' : a' ≤ b') (hb' : b' ≤ n) (_hv' : a' < b' ∨ (a' = n ∧ b' = n)),
        a < a' →
        (sys.exec D (deltaSched n a b hab hb)).bb ≠
          (sys.exec D (deltaSched n a' b' hab' hb')).bb := by
      intro a b a' b' hab hb hv hab' hb' _hv' ha_lt
      have hab_lt : a < b := by
        rcases hv with h | ⟨rfl, rfl⟩
        · exact h
        · omega
      let ra : Fin n := ⟨a, by omega⟩
      let pref : Schedule n := αD ++ sigPrefix n a (by omega)
      let tail1 : Schedule n := readerRange n (a + 1) b hb
      have hsplit1 : deltaSched n a b hab hb =
          sigPrefix n a (by omega) ++ [.reader ra] ++ tail1 := by
        simp only [deltaSched, tail1, List.append_assoc]
        rw [readerRange_split_head n hab_lt hb]
      obtain ⟨sigTail, hsigSplit, hnra_sigTail⟩ := sigPrefix_split n ha_lt (le_trans hab' hb')
      let tail2 : Schedule n := [.sig] ++ sigTail ++ readerRange n a' b' hb'
      have hsplit2 : deltaSched n a' b' hab' hb' =
          sigPrefix n a (by omega) ++ [.reader ra] ++ tail2 := by
        simp only [deltaSched, ra, tail2, hsigSplit, List.append_assoc, List.cons_append,
          List.nil_append]
      have hnra_tail1 : Proc.reader ra ∉ tail1 :=
        reader_not_mem_readerRange_of_lt n (a + 1) b hb (by simp [ra])
      have hnra_rr2 : Proc.reader ra ∉ readerRange n a' b' hb' :=
        reader_not_mem_readerRange_of_lt n a' b' hb' (by simp [ra, ha_lt])
      have hnra_tail2 : Proc.reader ra ∉ tail2 := by
        simp [tail2, ra, hnra_sigTail, hnra_rr2]
      set C1 := sys.exec D (deltaSched n a b hab hb)
      set C2 := sys.exec D (deltaSched n a' b' hab' hb')
      have hC1_eq : C1 = sys.exec sys.initConfig (pref ++ [.reader ra] ++ tail1) := by
        simp [C1, D, pref, hsplit1, exec_append, List.append_assoc]
      have hC2_eq : C2 = sys.exec sys.initConfig (pref ++ [.reader ra] ++ tail2) := by
        simp [C2, D, pref, hsplit2, exec_append, List.append_assoc]
      have hst_ra : C1.readerState ra = C2.readerState ra := by
        set Cra := sys.exec sys.initConfig (pref ++ [.reader ra])
        have h1 : C1 = sys.exec Cra tail1 := by
          simp [hC1_eq, Cra, exec_append, List.append_assoc]
        have h2 : C2 = sys.exec Cra tail2 := by
          simp [hC2_eq, Cra, exec_append, List.append_assoc]
        rw [h1, h2, readerState_exec_of_not_mem sys Cra hnra_tail1,
          readerState_exec_of_not_mem sys Cra hnra_tail2]
      have hout1 : sys.readerOut C1 ra = false := by
        rw [hC1_eq]
        have h := hsol pref tail1 ra hnra_tail1 trivial
        have hns : Proc.sig ∉ tail1 := sig_not_mem_readerRange n (a + 1) b hb
        rw [decide_eq_false hns] at h
        exact h
      have hout2 : sys.readerOut C2 ra = true := by
        rw [hC2_eq]
        have h := hsol pref tail2 ra hnra_tail2 trivial
        have hsig : Proc.sig ∈ tail2 := by simp [tail2]
        rw [decide_eq_true hsig] at h
        exact h
      exact bb_ne_of_readerOut_ne sys hst_ra (by rw [hout1, hout2]; decide)
    rcases lt_or_gt_of_ne hi_eq with hlt | hgt
    · exact hcase i j i' j' hij hj hvalid hij' hj' hvalid' hlt
    · exact Ne.symm (hcase i' j' i j hij' hj' hvalid' hij hj hvalid hgt)

/-- **Lemma 8 (Section 6):** For `0 ≤ i < j ≤ n` and `0 ≤ i' < j' ≤ n` with `(i, j) ≠ (i', j')`,
`v(D δ(i, j)) ≠ v(D δ(i', j'))`. -/
theorem lemma8_delta_distinct {n : Nat} {V S_s S_r : Type}
    {sys : SignalDetectionSys n V S_s S_r} (hsol : sys.SolvesSignalDetection)
    {αD : Schedule n}
    (hrec : ∀ α β : Schedule n, ∃ γ : Schedule n,
      OnlyFrom (fun p => p = Proc.sig ∨
        prefixSet (max (schedPrefixBound α) (schedPrefixBound β)) p) γ ∧
      (sys.exec (sys.exec sys.initConfig αD) (α ++ γ)).bb =
        (sys.exec (sys.exec sys.initConfig αD) β).bb)
    {i j i' j' : Nat}
    (hij : i < j) (hj : j ≤ n) (hij' : i' < j') (hj' : j' ≤ n)
    (hne : i ≠ i' ∨ j ≠ j') :
    (sys.exec (sys.exec sys.initConfig αD) (deltaSched n i j (Nat.le_of_lt hij) hj)).bb ≠
      (sys.exec (sys.exec sys.initConfig αD) (deltaSched n i' j' (Nat.le_of_lt hij') hj')).bb :=
  lemma8_sharpened_delta_distinct hsol hrec (Nat.le_of_lt hij) hj (Or.inl hij)
    (Nat.le_of_lt hij') hj' (Or.inl hij') hne

/-- The set of strict pairs `(i, j)` with `0 ≤ i < j ≤ n`. -/
abbrev StrictPair (n : Nat) := {p : Fin (n + 1) × Fin (n + 1) // p.1.1 < p.2.1}

/-- Exact triangular-number identity: `n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2`. -/
private theorem triangular_succ (n : Nat) :
    n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
  have hev : ∃ k, n * (n + 1) = 2 * k := by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + m + 1, ?_⟩
      have hstep : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
  obtain ⟨k, hk⟩ := hev
  have h2 : (n + 1) * (n + 2) = 2 * (k + (n + 1)) := by
    have : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    omega
  omega

/-- The cardinality of `StrictPair n` (`{(i, j) : 0 ≤ i < j ≤ n}`) is `n * (n + 1) / 2`. -/
theorem card_strictPair (n : Nat) :
    Fintype.card (StrictPair n) = n * (n + 1) / 2 := by
  induction n with
  | zero =>
    have hemp : IsEmpty (StrictPair 0) := ⟨fun ⟨⟨a, b⟩, h⟩ => by omega⟩
    simp
  | succ m ih =>
    let e : StrictPair (m + 1) ≃ StrictPair m ⊕ Fin (m + 1) :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ =>
          if hb : b.1 < m + 1 then
            Sum.inl ⟨(⟨a.1, Nat.lt_trans h hb⟩, ⟨b.1, hb⟩), h⟩
          else
            Sum.inr ⟨a.1, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ b.2)⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨⟨a, b⟩, h⟩ => ⟨(⟨a.1, by omega⟩, ⟨b.1, by omega⟩), h⟩
          | Sum.inr a => ⟨(⟨a.1, by omega⟩, ⟨m + 1, by omega⟩), a.2⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, h⟩
          by_cases hb : b.1 < m + 1
          · simp [hb]
          · have hbeq : b.1 = m + 1 := by omega
            simp only [hb, ↓reduceDIte]
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext rfl
            · exact Fin.ext hbeq.symm
        right_inv := by
          rintro (⟨⟨a, b⟩, h⟩ | a)
          · simp [b.2]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    exact triangular_succ m

/-- **Sharpened Theorem 1 (Section 6 + inline upgrade):** In any unrestricted signal detection
algorithm over a finite blackboard domain `V` for `n` readers (all `n : ℕ`), the blackboard stores
at least `n * (n + 1) / 2 + 1` distinct reachable values (tight with `2^n` at `n = 0, 1, 2`). -/
theorem theorem1_general_sharpened_lower_bound {n : Nat} {V S_s S_r : Type} [Fintype V]
    {sys : SignalDetectionSys n V S_s S_r} (hsol : sys.SolvesSignalDetection) :
    n * (n + 1) / 2 + 1 ≤ Fintype.card V := by
  obtain ⟨αD, hrec⟩ := lemma7_general_recurrence sys sys.initConfig
  let enc : Option (StrictPair n) → V := fun o =>
    match o with
    | none => (sys.exec (sys.exec sys.initConfig αD)
        (deltaSched n n n (le_refl n) (le_refl n))).bb
    | some ⟨⟨i, j⟩, hij⟩ => (sys.exec (sys.exec sys.initConfig αD)
        (deltaSched n i.1 j.1 (Nat.le_of_lt hij) (Nat.le_of_lt_succ j.2))).bb
  have hinj : Function.Injective enc := by
    intro a b heq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨i, j⟩, hij⟩
        have hilt : i.1 < j.1 := hij
        have hne : n ≠ i.1 ∨ n ≠ j.1 := Or.inl (by omega)
        exact False.elim (lemma8_sharpened_delta_distinct hsol hrec (le_refl n) (le_refl n)
          (Or.inr ⟨rfl, rfl⟩) (Nat.le_of_lt hij) (Nat.le_of_lt_succ j.2) (Or.inl hij) hne heq)
    | some p =>
      cases b with
      | none =>
        rcases p with ⟨⟨i, j⟩, hij⟩
        have hilt : i.1 < j.1 := hij
        have hne : i.1 ≠ n ∨ j.1 ≠ n := Or.inl (by omega)
        exact False.elim (lemma8_sharpened_delta_distinct hsol hrec (Nat.le_of_lt hij)
          (Nat.le_of_lt_succ j.2) (Or.inl hij) (le_refl n) (le_refl n) (Or.inr ⟨rfl, rfl⟩)
          hne heq)
      | some q =>
        rcases p with ⟨⟨i, j⟩, hij⟩
        rcases q with ⟨⟨i', j'⟩, hij'⟩
        by_contra hneq
        have hne : i.1 ≠ i'.1 ∨ j.1 ≠ j'.1 := by
          by_contra hall
          push Not at hall
          apply hneq
          apply congrArg some
          apply Subtype.ext
          exact Prod.ext (Fin.ext hall.1) (Fin.ext hall.2)
        exact lemma8_sharpened_delta_distinct hsol hrec (Nat.le_of_lt hij)
          (Nat.le_of_lt_succ j.2) (Or.inl hij) (Nat.le_of_lt hij') (Nat.le_of_lt_succ j'.2)
          (Or.inl hij') hne heq
  have hcard := card_le_bb_via_succinctDS enc hinj
  rw [Fintype.card_option, card_strictPair] at hcard
  exact hcard

/-- **Theorem 1 (Section 6):** In any unrestricted signal detection algorithm over a finite
blackboard domain `V`, `n * (n + 1) / 2 ≤ Fintype.card V`. -/
theorem theorem1_general_lower_bound {n : Nat} {V S_s S_r : Type} [Fintype V]
    {sys : SignalDetectionSys n V S_s S_r} (hsol : sys.SolvesSignalDetection) :
    n * (n + 1) / 2 ≤ Fintype.card V :=
  Nat.le_trans (Nat.le_succ _) (theorem1_general_sharpened_lower_bound hsol)

/-- Concrete necessity witness for Lemma 7 recurrence: on `bitvectorProtocol 2`, starting from
`C₀` (all-`false` blackboard) causes `δ(0, 1)` and `δ(0, 2)` to collide on the same blackboard
value `(false, false)`. -/
theorem bitvector2_init_collides_delta :
    ((bitvectorProtocol 2).exec (bitvectorProtocol 2).initConfig
      (deltaSched 2 0 1 (by omega) (by omega))).bb =
    ((bitvectorProtocol 2).exec (bitvectorProtocol 2).initConfig
      (deltaSched 2 0 2 (by omega) (by omega))).bb := by
  funext i
  fin_cases i <;> decide

/-- Starting from the Lemma 7 recurrence configuration `D = C₀ s` on `bitvectorProtocol 2`,
the four schedules `δ(0, 1)`, `δ(0, 2)`, `δ(1, 2)`, and `δ(2, 2)` yield all `4 = 2 * 3 / 2 + 1`
distinct blackboard values. -/
theorem bitvector2_after_sig_all_four_distinct :
    let D := (bitvectorProtocol 2).exec (bitvectorProtocol 2).initConfig [.sig]
    let v01 := ((bitvectorProtocol 2).exec D (deltaSched 2 0 1 (by omega) (by omega))).bb
    let v02 := ((bitvectorProtocol 2).exec D (deltaSched 2 0 2 (by omega) (by omega))).bb
    let v12 := ((bitvectorProtocol 2).exec D (deltaSched 2 1 2 (by omega) (by omega))).bb
    let v22 := ((bitvectorProtocol 2).exec D (deltaSched 2 2 2 (by omega) (by omega))).bb
    v01 ≠ v02 ∧ v01 ≠ v12 ∧ v01 ≠ v22 ∧ v02 ≠ v12 ∧ v02 ≠ v22 ∧ v12 ≠ v22 := by
  decide

/-! ## Section 3: Two-Process `m = 16` Barrier (`Algorithm 1`, `Lemmas 9–12`, Section 7) -/

/-- The 4-bit blackboard value `(track, position, both, flag) ∈ {0, 1}^4` of `Algorithm 1`. -/
structure TwoProcBB where
  -- Current track bit (`0` or `1`).
  track : Bool
  -- Current position bit (`0` or `1`).
  pos : Bool
  -- Whether both readers agree on `(track, pos)`.
  both : Bool
  -- Whether the last step was taken by the signaller (`true`) or a reader (`false`).
  flag : Bool
  deriving DecidableEq, Repr

/-- Explicit equivalence `TwoProcBB ≃ Bool × Bool × Bool × Bool`. -/
def twoProcBBEquiv : TwoProcBB ≃ Bool × Bool × Bool × Bool where
  toFun b := (b.track, b.pos, b.both, b.flag)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

/-- Finite type instance for `TwoProcBB` (cardinality `16`). -/
instance : Fintype TwoProcBB := Fintype.ofEquiv _ twoProcBBEquiv.symm

/-- `TwoProcBB` has cardinality `16`. -/
theorem twoProcBB_card : Fintype.card TwoProcBB = 16 := by
  rw [Fintype.card_congr twoProcBBEquiv]
  decide

/-- Local state `(t_i, p_i, jump_i)` of each reader `r_i` in `Algorithm 1`. -/
structure TwoProcReaderState where
  -- Last track value written by `r_i`.
  t : Bool
  -- Last position value written by `r_i`.
  p : Bool
  -- Jump flag indicating whether `r_i` should switch track on its next matching signal.
  jump : Bool
  deriving DecidableEq, Repr

/-- The partner reader `r_{3-i}` (in 0-indexed `Fin 2`, `1 - i`). -/
def otherReader (i : Fin 2) : Fin 2 := ⟨1 - i.1, by omega⟩

/-- `otherReader i` is always distinct from `i`. -/
theorem otherReader_ne (i : Fin 2) : otherReader i ≠ i := by
  fin_cases i <;> decide

/-- `otherReader` is an involution on `Fin 2`. -/
theorem otherReader_involutive (i : Fin 2) : otherReader (otherReader i) = i := by
  fin_cases i <;> decide

/-- Exact pseudocode of `Algorithm 1` (Lines 1–12, including Line 9 resetting `position := false`). -/
def alg1ReaderStep (_i : Fin 2) (st : TwoProcReaderState) (bb : TwoProcBB) :
    TwoProcReaderState × TwoProcBB × Bool :=
  if !bb.flag && (bb.track == st.t) && (bb.pos == st.p) then
    (st, bb, false)
  else
    let bb' : TwoProcBB :=
      if !bb.flag then
        ⟨bb.track, bb.pos, true, false⟩
      else if !bb.both && ((bb.track != st.t) || ((bb.pos == st.p) && !st.jump)) then
        ⟨bb.track, !bb.pos, false, false⟩
      else
        ⟨!bb.track, false, false, false⟩
    let jump' : Bool := bb.flag && !bb.both && (bb.track != st.t)
    (⟨bb'.track, bb'.pos, jump'⟩, bb', true)

/-- The two-process `m = 16` barrier protocol from Section 7 (`Algorithm 1`). -/
def alg1Protocol : SignalDetectionSys 2 TwoProcBB Unit TwoProcReaderState where
  initVal := ⟨false, false, true, true⟩
  initSig := ()
  initReader := fun _ => ⟨false, false, false⟩
  sigStep := fun _ bb => ((), ⟨bb.track, bb.pos, bb.both, true⟩)
  readerStep := alg1ReaderStep

/-- Exact 3-clause structural inductive invariant for `Algorithm 1`:
either `both = true` and both readers match `(track, pos)`; or `both = false`, one reader `i`
matches `(track, pos)`, and either the partner `3-i` is on the other track with `jump_i = false`
or on the same track at the opposite position with `jump_i = true`. -/
def Alg1Inv (C : Config 2 TwoProcBB Unit TwoProcReaderState) : Prop :=
  let bb := C.bb
  let s0 := C.readerState ⟨0, by omega⟩
  let s1 := C.readerState ⟨1, by omega⟩
  (bb.both = true ∧ (s0.t, s0.p) = (bb.track, bb.pos) ∧ (s1.t, s1.p) = (bb.track, bb.pos)) ∨
  (bb.both = false ∧ (s0.t, s0.p) = (bb.track, bb.pos) ∧
    ((s1.t ≠ bb.track ∧ s0.jump = false) ∨
      (s1.t = bb.track ∧ s1.p ≠ bb.pos ∧ s0.jump = true))) ∨
  (bb.both = false ∧ (s1.t, s1.p) = (bb.track, bb.pos) ∧
    ((s0.t ≠ bb.track ∧ s1.jump = false) ∨
      (s0.t = bb.track ∧ s0.p ≠ bb.pos ∧ s1.jump = true)))

/-- Decidable Boolean form of `Alg1Inv` on explicit `(bb, s0, s1)`. -/
def alg1InvBool (bb : TwoProcBB) (s0 s1 : TwoProcReaderState) : Bool :=
  (bb.both && (s0.t == bb.track) && (s0.p == bb.pos) &&
      (s1.t == bb.track) && (s1.p == bb.pos)) ||
  (!bb.both && (s0.t == bb.track) && (s0.p == bb.pos) &&
    (((s1.t != bb.track) && !s0.jump) ||
      ((s1.t == bb.track) && (s1.p != bb.pos) && s0.jump))) ||
  (!bb.both && (s1.t == bb.track) && (s1.p == bb.pos) &&
    (((s0.t != bb.track) && !s1.jump) ||
      ((s0.t == bb.track) && (s0.p != bb.pos) && s1.jump)))

/-- `Alg1Inv C` is equivalent to `alg1InvBool C.bb (C.readerState 0) (C.readerState 1) = true`. -/
theorem alg1Inv_iff_bool (C : Config 2 TwoProcBB Unit TwoProcReaderState) :
    Alg1Inv C ↔
      alg1InvBool C.bb (C.readerState ⟨0, by omega⟩) (C.readerState ⟨1, by omega⟩) = true := by
  rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
  simp only [Alg1Inv, alg1InvBool, Prod.mk.injEq]
  generalize rs ⟨0, by omega⟩ = s0
  generalize rs ⟨1, by omega⟩ = s1
  rcases s0 with ⟨t0, p0, j0⟩
  rcases s1 with ⟨t1, p1, j1⟩
  cases t <;> cases p <;> cases b <;> cases t0 <;> cases p0 <;> cases j0 <;>
    cases t1 <;> cases p1 <;> cases j1 <;> decide

/-- `Alg1Inv` holds on the initial configuration `C₀ = ((0, 0, 1, 1), (0, 0, F), (0, 0, F))`. -/
theorem alg1Inv_init : Alg1Inv alg1Protocol.initConfig := by
  left
  exact ⟨rfl, rfl, rfl⟩

/-- Boolean closure check for a single `r_0` step under `alg1InvBool`. -/
private theorem alg1InvBool_step0 (t p b f t0 p0 j0 t1 p1 j1 : Bool) :
    alg1InvBool ⟨t, p, b, f⟩ ⟨t0, p0, j0⟩ ⟨t1, p1, j1⟩ = true →
    let res := alg1ReaderStep ⟨0, by omega⟩ ⟨t0, p0, j0⟩ ⟨t, p, b, f⟩
    alg1InvBool res.2.1 res.1 ⟨t1, p1, j1⟩ = true := by
  cases t <;> cases p <;> cases b <;> cases f <;>
    cases t0 <;> cases p0 <;> cases j0 <;>
    cases t1 <;> cases p1 <;> cases j1 <;> decide

/-- Symmetry of `alg1InvBool` under swapping readers `r_0` and `r_1`. -/
private theorem alg1InvBool_swap (bb : TwoProcBB) (s0 s1 : TwoProcReaderState) :
    alg1InvBool bb s0 s1 = alg1InvBool bb s1 s0 := by
  rcases bb with ⟨t, p, b, f⟩
  rcases s0 with ⟨t0, p0, j0⟩
  rcases s1 with ⟨t1, p1, j1⟩
  cases t <;> cases p <;> cases b <;> cases f <;>
    cases t0 <;> cases p0 <;> cases j0 <;>
    cases t1 <;> cases p1 <;> cases j1 <;> rfl

/-- `Alg1Inv` is preserved by every atomic step (signaller, `r_0`, and `r_1`). -/
theorem alg1Inv_step {C : Config 2 TwoProcBB Unit TwoProcReaderState}
    (hC : Alg1Inv C) (p : Proc 2) :
    Alg1Inv (alg1Protocol.step C p) := by
  rw [alg1Inv_iff_bool] at hC ⊢
  cases p with
  | sig =>
    rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
    simpa [alg1Protocol, step, alg1InvBool] using hC
  | reader i =>
    rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
    fin_cases i
    · have hstep := alg1InvBool_step0 t p b f
        (rs ⟨0, by omega⟩).t (rs ⟨0, by omega⟩).p (rs ⟨0, by omega⟩).jump
        (rs ⟨1, by omega⟩).t (rs ⟨1, by omega⟩).p (rs ⟨1, by omega⟩).jump hC
      simpa [alg1Protocol, step, Function.update_self,
        Function.update_of_ne (show (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ by decide)] using hstep
    · rw [alg1InvBool_swap] at hC
      have hstep := alg1InvBool_step0 t p b f
        (rs ⟨1, by omega⟩).t (rs ⟨1, by omega⟩).p (rs ⟨1, by omega⟩).jump
        (rs ⟨0, by omega⟩).t (rs ⟨0, by omega⟩).p (rs ⟨0, by omega⟩).jump hC
      dsimp only at hstep
      rw [alg1InvBool_swap] at hstep
      simp only [alg1Protocol, step, Function.update_self,
        Function.update_of_ne (show (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ by decide)]
      exact hstep

/-- Every reachable configuration of `Algorithm 1` satisfies `Alg1Inv`. -/
theorem alg1Inv_of_reachable {C : Config 2 TwoProcBB Unit TwoProcReaderState}
    (hreach : alg1Protocol.Reachable C) : Alg1Inv C := by
  obtain ⟨α, rfl⟩ := hreach
  suffices ∀ (A : Config 2 TwoProcBB Unit TwoProcReaderState),
      Alg1Inv A → Alg1Inv (alg1Protocol.exec A α) from
    this alg1Protocol.initConfig alg1Inv_init
  induction α with
  | nil => intro A hA; exact hA
  | cons p α ih =>
    intro A hA
    exact ih (alg1Protocol.step A p) (alg1Inv_step hA p)

/-- Boolean kernel check of Lemma 9 and Lemma 10 for every state satisfying `alg1InvBool`. -/
private theorem alg1_lemma9_lemma10_bool (t p b f t0 p0 j0 t1 p1 j1 : Bool) :
    alg1InvBool ⟨t, p, b, f⟩ ⟨t0, p0, j0⟩ ⟨t1, p1, j1⟩ = true →
    let bbS : TwoProcBB := ⟨t, p, b, true⟩
    let bb0 := (alg1ReaderStep ⟨0, by omega⟩ ⟨t0, p0, j0⟩ bbS).2.1
    let bb1 := (alg1ReaderStep ⟨1, by omega⟩ ⟨t1, p1, j1⟩ bbS).2.1
    bb0 = bb1 ∧ (t0, p0) ≠ (bb1.track, bb1.pos) ∧ (t1, p1) ≠ (bb0.track, bb0.pos) := by
  cases t <;> cases p <;> cases b <;> cases f <;>
    cases t0 <;> cases p0 <;> cases j0 <;>
    cases t1 <;> cases p1 <;> cases j1 <;> decide

/-- **Lemma 9 (Section 7):** For every reachable configuration `C` of `Algorithm 1` and every
reader `i : Fin 2`, `(t_i(C), p_i(C)) ≠ (track(C s r_{3-i}), position(C s r_{3-i}))`. -/
theorem lemma9_alg1_pair_distinct {C : Config 2 TwoProcBB Unit TwoProcReaderState}
    (hreach : alg1Protocol.Reachable C) (i : Fin 2) :
    ((C.readerState i).t, (C.readerState i).p) ≠
      ((alg1Protocol.step (alg1Protocol.step C .sig) (.reader (otherReader i))).bb.track,
        (alg1Protocol.step (alg1Protocol.step C .sig) (.reader (otherReader i))).bb.pos) := by
  have hinv := (alg1Inv_iff_bool C).1 (alg1Inv_of_reachable hreach)
  rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
  have hcheck := alg1_lemma9_lemma10_bool t p b f
    (rs ⟨0, by omega⟩).t (rs ⟨0, by omega⟩).p (rs ⟨0, by omega⟩).jump
    (rs ⟨1, by omega⟩).t (rs ⟨1, by omega⟩).p (rs ⟨1, by omega⟩).jump hinv
  fin_cases i
  · exact hcheck.2.1
  · exact hcheck.2.2

/-- **Lemma 10 (Section 7):** For every reachable configuration `C` of `Algorithm 1`,
`v(C s r_0) = v(C s r_1)`. -/
theorem lemma10_alg1_sig_readers_eq {C : Config 2 TwoProcBB Unit TwoProcReaderState}
    (hreach : alg1Protocol.Reachable C) :
    (alg1Protocol.step (alg1Protocol.step C .sig) (.reader ⟨0, by omega⟩)).bb =
      (alg1Protocol.step (alg1Protocol.step C .sig) (.reader ⟨1, by omega⟩)).bb := by
  have hinv := (alg1Inv_iff_bool C).1 (alg1Inv_of_reachable hreach)
  rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
  have hcheck := alg1_lemma9_lemma10_bool t p b f
    (rs ⟨0, by omega⟩).t (rs ⟨0, by omega⟩).p (rs ⟨0, by omega⟩).jump
    (rs ⟨1, by omega⟩).t (rs ⟨1, by omega⟩).p (rs ⟨1, by omega⟩).jump hinv
  exact hcheck.1

/-- Persistence lemma when `flag = false`: in `Algorithm 1`, along any reader-only schedule `α`
starting from a configuration with `bb.flag = false`, `track`, `pos`, and `flag = false` remain
invariant, and `bb` is either unchanged or equals `{C.bb with both := true}`. -/
private theorem alg1_flag_false_readerOnly {C : Config 2 TwoProcBB Unit TwoProcReaderState}
    (hflag : C.bb.flag = false) {α : Schedule 2} (hro : ReaderOnly α) :
    (alg1Protocol.exec C α).bb.track = C.bb.track ∧
    (alg1Protocol.exec C α).bb.pos = C.bb.pos ∧
    (alg1Protocol.exec C α).bb.flag = false ∧
    ((alg1Protocol.exec C α).bb = C.bb ∨
      (alg1Protocol.exec C α).bb = ⟨C.bb.track, C.bb.pos, true, false⟩) := by
  induction α generalizing C with
  | nil => exact ⟨rfl, rfl, hflag, Or.inl rfl⟩
  | cons p α ih =>
    rw [ReaderOnly, OnlyFrom_cons] at hro
    cases p with
    | sig => exact False.elim (hro.1 rfl)
    | reader i =>
      have hstep_bb : (alg1Protocol.step C (.reader i)).bb = C.bb ∨
          (alg1Protocol.step C (.reader i)).bb = ⟨C.bb.track, C.bb.pos, true, false⟩ := by
        simp only [alg1Protocol, step, alg1ReaderStep, hflag, Bool.not_false, Bool.true_and]
        by_cases hm : (C.bb.track == (C.readerState i).t) && (C.bb.pos == (C.readerState i).p)
        · simp [hm]
        · simp [hm]
      have hstep_t : (alg1Protocol.step C (.reader i)).bb.track = C.bb.track := by
        rcases hstep_bb with h | h <;> simp [h]
      have hstep_p : (alg1Protocol.step C (.reader i)).bb.pos = C.bb.pos := by
        rcases hstep_bb with h | h <;> simp [h]
      have hstep_f : (alg1Protocol.step C (.reader i)).bb.flag = false := by
        rcases hstep_bb with h | h <;> simp [h, hflag]
      obtain ⟨ht, hp, hf, hbb⟩ := ih hstep_f hro.2
      refine ⟨ht.trans hstep_t, hp.trans hstep_p, hf, ?_⟩
      rcases hbb with h1 | h1
      · rw [exec_cons, h1]; exact hstep_bb
      · rw [exec_cons, h1, hstep_t, hstep_p]; exact Or.inr rfl

/-- When `flag = true`, a signaller step in `Algorithm 1` is a no-op (`step C .sig = C`). -/
private theorem alg1_step_sig_eq_self {C : Config 2 TwoProcBB Unit TwoProcReaderState}
    (hflag : C.bb.flag = true) :
    alg1Protocol.step C .sig = C := by
  rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
  cases hflag
  rfl

/-- Every reader step in `Algorithm 1` leaves `flag = false` whenever `flag` was `true` before
the step (or whenever any reader steps). -/
private theorem alg1_step_reader_flag_false (C : Config 2 TwoProcBB Unit TwoProcReaderState)
    (i : Fin 2) :
    (alg1Protocol.step C (.reader i)).bb.flag = false := by
  rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
  cases f <;> simp only [alg1Protocol, step, alg1ReaderStep] <;> split_ifs <;> simp_all

section ClassicalFilter

open Classical

/-- **Lemma 11 (Section 7):** From every reachable configuration `C` of `Algorithm 1`, the set of
all blackboard values reachable via `{r_0, r_1}`-only executions has cardinality at most `3`. -/
theorem lemma11_alg1_readerOnly_card_le_three {C : Config 2 TwoProcBB Unit TwoProcReaderState}
    (hreach : alg1Protocol.Reachable C) :
    (Finset.univ.filter (fun v : TwoProcBB =>
      ∃ α : Schedule 2, ReaderOnly α ∧ (alg1Protocol.exec C α).bb = v)).card ≤ 3 := by
  cases hflag : C.bb.flag
  · let S : Finset TwoProcBB := {C.bb, ⟨C.bb.track, C.bb.pos, true, false⟩}
    have hsub : Finset.univ.filter (fun v : TwoProcBB =>
        ∃ α : Schedule 2, ReaderOnly α ∧ (alg1Protocol.exec C α).bb = v) ⊆ S := by
      intro v hv
      obtain ⟨α, hro, rfl⟩ := (Finset.mem_filter.1 hv).2
      have hpers := (alg1_flag_false_readerOnly hflag hro).2.2.2
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      exact hpers
    have hcardS : S.card ≤ 2 := Finset.card_le_two
    exact le_trans (Finset.card_le_card hsub) (le_trans hcardS (by decide))
  · let v₁ : TwoProcBB := (alg1Protocol.step C (.reader ⟨0, by omega⟩)).bb
    let v₂ : TwoProcBB := ⟨v₁.track, v₁.pos, true, false⟩
    let S : Finset TwoProcBB := {C.bb, v₁, v₂}
    have hsub : Finset.univ.filter (fun v : TwoProcBB =>
        ∃ α : Schedule 2, ReaderOnly α ∧ (alg1Protocol.exec C α).bb = v) ⊆ S := by
      intro v hv
      obtain ⟨α, hro, rfl⟩ := (Finset.mem_filter.1 hv).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      cases α with
      | nil => exact Or.inl rfl
      | cons p α' =>
        rw [ReaderOnly, OnlyFrom_cons] at hro
        cases p with
        | sig => exact False.elim (hro.1 rfl)
        | reader i =>
          have hC_sig : alg1Protocol.step C .sig = C := alg1_step_sig_eq_self hflag
          have hv1_eq : (alg1Protocol.step C (.reader i)).bb = v₁ := by
            fin_cases i
            · rfl
            · have h10 := lemma10_alg1_sig_readers_eq hreach
              rw [hC_sig] at h10
              exact h10.symm
          have hflag1 : (alg1Protocol.step C (.reader i)).bb.flag = false :=
            alg1_step_reader_flag_false C i
          have hpers := (alg1_flag_false_readerOnly hflag1 hro.2).2.2.2
          rw [exec_cons]
          rcases hpers with h1 | h2
          · exact Or.inr (Or.inl (h1.trans hv1_eq))
          · right; right
            rw [h2, hv1_eq]
    have hcardS : S.card ≤ 3 := by
      calc S.card
          ≤ ({v₁, v₂} : Finset TwoProcBB).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        _ = 3 := rfl
    exact le_trans (Finset.card_le_card hsub) hcardS

/-- Immediately after reader `r_i` takes a step in `Algorithm 1`, its local `(t_i, p_i)` equals
`(bb.track, bb.pos)` and `bb.flag = false`. -/
private theorem alg1_after_reader_matches (C : Config 2 TwoProcBB Unit TwoProcReaderState)
    (i : Fin 2) :
    ((alg1Protocol.step C (.reader i)).readerState i).t =
      (alg1Protocol.step C (.reader i)).bb.track ∧
    ((alg1Protocol.step C (.reader i)).readerState i).p =
      (alg1Protocol.step C (.reader i)).bb.pos ∧
    (alg1Protocol.step C (.reader i)).bb.flag = false := by
  rcases C with ⟨⟨t, p, b, f⟩, ⟨⟩, rs⟩
  simp only [alg1Protocol, step, Function.update_self, alg1ReaderStep]
  cases hc : (!f && (t == (rs i).t) && (p == (rs i).p))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp
  · simp only [↓reduceIte]
    have h1 : f = false := by revert hc; cases f <;> simp
    have h2 : t = (rs i).t := by revert hc; cases f <;> cases t <;> cases (rs i).t <;> simp
    have h3 : p = (rs i).p := by
      revert hc; cases f <;> cases t <;> cases (rs i).t <;> cases p <;> cases (rs i).p <;> simp
    exact ⟨h2.symm, h3.symm, h1⟩

/-- **Lemma 12 (Section 7):** `Algorithm 1` solves unrestricted signal detection for `n = 2`
readers using `m = 16` blackboard values. -/
theorem lemma12_alg1_solves : alg1Protocol.SolvesSignalDetection := by
  intro α₁ α₂ i hnot _
  set C₁ := alg1Protocol.exec alg1Protocol.initConfig (α₁ ++ [.reader i])
  set C₂ := alg1Protocol.exec C₁ α₂
  have hexec₂ : alg1Protocol.exec alg1Protocol.initConfig (α₁ ++ [.reader i] ++ α₂) = C₂ := by
    rw [exec_append]
  rw [hexec₂]
  have hst₂ : C₂.readerState i = C₁.readerState i :=
    readerState_exec_of_not_mem alg1Protocol C₁ hnot
  by_cases hsig : Proc.sig ∈ α₂
  · rw [decide_eq_true hsig]
    obtain ⟨β₁, β₂, hsplit, hns₂⟩ := exists_last_mem_split hsig
    set C' := alg1Protocol.exec C₁ β₁
    have hC'_reach : alg1Protocol.Reachable C' :=
      ⟨α₁ ++ [.reader i] ++ β₁, by simp [C', C₁, exec_append]⟩
    have hC₂_eq : C₂ = alg1Protocol.exec (alg1Protocol.step C' .sig) β₂ := by
      simp [C₂, C', hsplit, exec_append]
    have hst_C' : C₂.readerState i = C'.readerState i := by
      have hni_β₁ : Proc.reader i ∉ β₁ := fun h => hnot (by rw [hsplit]; simp [h])
      rw [hst₂, readerState_exec_of_not_mem alg1Protocol C₁ hni_β₁]
    cases β₂ with
    | nil =>
      rw [exec_nil] at hC₂_eq
      rw [hC₂_eq]
      simp [readerOut, alg1Protocol, step, alg1ReaderStep]
    | cons p β₂' =>
      have hp_ne_sig : p ≠ Proc.sig := fun h => hns₂ (by subst h; exact List.mem_cons_self)
      have hp_ne_i : p ≠ .reader i := fun h => hnot (by rw [hsplit]; simp [h])
      have hp_eq : p = .reader (otherReader i) := by
        cases p with
        | sig => exact False.elim (hp_ne_sig rfl)
        | reader j =>
          congr 1
          fin_cases i <;> fin_cases j <;> simp_all [otherReader]
      have hro' : ReaderOnly β₂' := by
        rw [readerOnly_iff_sig_not_mem]
        intro hmem
        exact hns₂ (List.mem_cons_of_mem p hmem)
      set C₃ := alg1Protocol.step (alg1Protocol.step C' .sig) (.reader (otherReader i))
      have hC₂_exec : C₂ = alg1Protocol.exec C₃ β₂' := by
        rw [hC₂_eq, exec_cons, hp_eq]
      have hflag₃ : C₃.bb.flag = false := alg1_step_reader_flag_false _ _
      obtain ⟨ht, hp, _, _⟩ := alg1_flag_false_readerOnly hflag₃ hro'
      have hneq_pair := lemma9_alg1_pair_distinct hC'_reach i
      have hcond_false :
          (!C₂.bb.flag && (C₂.bb.track == (C₂.readerState i).t) &&
            (C₂.bb.pos == (C₂.readerState i).p)) = false := by
        rw [hC₂_exec, ht, hp, ← hC₂_exec, hst_C']
        cases h : (!C₂.bb.flag && (C₃.bb.track == (C'.readerState i).t) &&
            (C₃.bb.pos == (C'.readerState i).p))
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact False.elim (hneq_pair (Prod.ext h.1.2.symm h.2.symm))
      simp [readerOut, alg1Protocol, alg1ReaderStep, hcond_false]
  · rw [decide_eq_false hsig]
    have hro : ReaderOnly α₂ := (readerOnly_iff_sig_not_mem α₂).2 hsig
    have hC₁_step : C₁ = alg1Protocol.step (alg1Protocol.exec alg1Protocol.initConfig α₁) (.reader i) := by
      simp [C₁, exec_append]
    obtain ⟨hm_t, hm_p, hm_f⟩ := alg1_after_reader_matches
      (alg1Protocol.exec alg1Protocol.initConfig α₁) i
    rw [← hC₁_step] at hm_t hm_p hm_f
    obtain ⟨ht, hp, hf, _⟩ := alg1_flag_false_readerOnly hm_f hro
    have hcond_true :
        (!C₂.bb.flag && (C₂.bb.track == (C₂.readerState i).t) &&
          (C₂.bb.pos == (C₂.readerState i).p)) = true := by
      simp [C₂, ht, hp, hf, hst₂, hm_t, hm_p]
    simp [readerOut, alg1Protocol, alg1ReaderStep, hcond_true]

/-! ### Explicit Falsification Witnesses for Section 7 (`[EGWZ19-E3]` & `both = false`) -/

/-- Literal Prose Case 4 variant of `Algorithm 1` (Section 7 prose item 4): when
`flag = true ∧ both = false ∧ track = t_i ∧ position ≠ p_i`, it flips `track` while leaving
`position` unchanged instead of resetting `position := false` as in `Algorithm 1` Line 9. -/
def alg1ProseCase4Buggy : SignalDetectionSys 2 TwoProcBB Unit TwoProcReaderState where
  initVal := ⟨false, false, true, true⟩
  initSig := ()
  initReader := fun _ => ⟨false, false, false⟩
  sigStep := fun _ bb => ((), ⟨bb.track, bb.pos, bb.both, true⟩)
  readerStep := fun _i st bb =>
    if !bb.flag && (bb.track == st.t) && (bb.pos == st.p) then
      (st, bb, false)
    else
      let bb' : TwoProcBB :=
        if !bb.flag then
          ⟨bb.track, bb.pos, true, false⟩
        else if !bb.both && ((bb.track != st.t) || ((bb.pos == st.p) && !st.jump)) then
          ⟨bb.track, !bb.pos, false, false⟩
        else if bb.flag && !bb.both && (bb.track == st.t) && (bb.pos != st.p) then
          ⟨!bb.track, bb.pos, false, false⟩
        else
          ⟨!bb.track, false, false, false⟩
      let jump' : Bool := bb.flag && !bb.both && (bb.track != st.t)
      (⟨bb'.track, bb'.pos, jump'⟩, bb', true)

/-- **Explicit Prose Case 4 Refutation of Lemma 10:** In `alg1ProseCase4Buggy`, the 3-step
reachable configuration `C = C₀ r_0 s r_1` satisfies `v(C s r_0) ≠ v(C s r_1)`
(`(false, true, false, false) ≠ (false, false, false, false)`). -/
theorem alg1ProseCase4Buggy_refutes_lemma10 :
    let r0 : Proc 2 := .reader ⟨0, by omega⟩
    let r1 : Proc 2 := .reader ⟨1, by omega⟩
    let C := alg1ProseCase4Buggy.exec alg1ProseCase4Buggy.initConfig [r0, .sig, r1]
    alg1ProseCase4Buggy.Reachable C ∧
      (alg1ProseCase4Buggy.step (alg1ProseCase4Buggy.step C .sig) r0).bb ≠
        (alg1ProseCase4Buggy.step (alg1ProseCase4Buggy.step C .sig) r1).bb := by
  refine ⟨⟨[.reader ⟨0, by omega⟩, .sig, .reader ⟨1, by omega⟩], rfl⟩, ?_⟩
  decide

/-- **Explicit Prose Case 4 Refutation of Lemma 11:** From the 4-step reachable configuration
`Cs = C₀ r_0 s r_1 s` of `alg1ProseCase4Buggy`, the five `{r_0, r_1}`-only schedules
`[], [r_0], [r_1], [r_0, r_1], [r_1, r_0]` produce `5 > 3` distinct blackboard values. -/
theorem alg1ProseCase4Buggy_refutes_lemma11 :
    let r0 : Proc 2 := .reader ⟨0, by omega⟩
    let r1 : Proc 2 := .reader ⟨1, by omega⟩
    let Cs := alg1ProseCase4Buggy.exec alg1ProseCase4Buggy.initConfig [r0, .sig, r1, .sig]
    5 ≤ (Finset.univ.filter (fun v : TwoProcBB =>
      ∃ α : Schedule 2, ReaderOnly α ∧ (alg1ProseCase4Buggy.exec Cs α).bb = v)).card := by
  let r0 : Proc 2 := .reader ⟨0, by omega⟩
  let r1 : Proc 2 := .reader ⟨1, by omega⟩
  let Cs := alg1ProseCase4Buggy.exec alg1ProseCase4Buggy.initConfig [r0, .sig, r1, .sig]
  let v0 := (alg1ProseCase4Buggy.exec Cs []).bb
  let v1 := (alg1ProseCase4Buggy.exec Cs [r0]).bb
  let v2 := (alg1ProseCase4Buggy.exec Cs [r1]).bb
  let v3 := (alg1ProseCase4Buggy.exec Cs [r0, r1]).bb
  let v4 := (alg1ProseCase4Buggy.exec Cs [r1, r0]).bb
  let S : Finset TwoProcBB := {v0, v1, v2, v3, v4}
  have hcardS : S.card = 5 := by decide
  have hsub : S ⊆ Finset.univ.filter (fun v : TwoProcBB =>
      ∃ α : Schedule 2, ReaderOnly α ∧ (alg1ProseCase4Buggy.exec Cs α).bb = v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨[], OnlyFrom_nil _, rfl⟩
    · exact ⟨[r0], fun p hp => by simp only [List.mem_singleton] at hp; subst hp; decide, rfl⟩
    · exact ⟨[r1], fun p hp => by simp only [List.mem_singleton] at hp; subst hp; decide, rfl⟩
    · exact ⟨[r0, r1], fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide, rfl⟩
    · exact ⟨[r1, r0], fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide, rfl⟩
  rw [← hcardS]
  exact Finset.card_le_card hsub

/-- `Algorithm 1` modified only in its initial blackboard value by setting `both := false`
instead of `true`. -/
def alg1BothFalseInit : SignalDetectionSys 2 TwoProcBB Unit TwoProcReaderState :=
  { alg1Protocol with initVal := ⟨false, false, false, true⟩ }

/-- Initializing `Algorithm 1` with `both = false` immediately breaks both Lemma 9 (for `r_1`)
and Lemma 10 on the 1-step reachable configuration `C = C₀ r_0`. -/
theorem alg1BothFalseInit_refutes_lemma9_and_lemma10 :
    let r0 : Proc 2 := .reader ⟨0, by omega⟩
    let r1 : Proc 2 := .reader ⟨1, by omega⟩
    let C := alg1BothFalseInit.exec alg1BothFalseInit.initConfig [r0]
    alg1BothFalseInit.Reachable C ∧
      ((C.readerState ⟨1, by omega⟩).t, (C.readerState ⟨1, by omega⟩).p) =
        ((alg1BothFalseInit.step (alg1BothFalseInit.step C .sig) r0).bb.track,
          (alg1BothFalseInit.step (alg1BothFalseInit.step C .sig) r0).bb.pos) ∧
      (alg1BothFalseInit.step (alg1BothFalseInit.step C .sig) r0).bb ≠
        (alg1BothFalseInit.step (alg1BothFalseInit.step C .sig) r1).bb := by
  refine ⟨⟨[.reader ⟨0, by omega⟩], rfl⟩, ?_, ?_⟩ <;> decide

end ClassicalFilter

end PNP.EGWZ19GeneralQuadLBAndTwoProcBarrierTheorem
