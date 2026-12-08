/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import PNP.Buchi62OmegaAutomataCore

/-!
# Full Automata Reduction & Fixed Seven-Letter Alphabet Substitution (`YanFullAutomataReductionCore`)

This module formalizes Qiqi Yan's *full automata technique* and *fixed seven-letter alphabet
substitution* from:

- Qiqi Yan (2008), *Lower Bounds for Complementation of `ω`-Automata Via the Full Automata
  Technique*, *Logical Methods in Computer Science* **4**(1:5), `doi:10.2168/LMCS-4(1:5)2008`.

## Main Contents

1. **Full Automata & Complementation Reduction (Yan Lemma 3.4 & Theorem 3.5):**
   - `FullRel n := Fin n → Fin n → Bool`: the `2^(n²)`-letter alphabet of all binary transition
     relations on `Fin n`.
   - `fullNBW` and `pullbackNBW`: pulling back any complement of `fullNBW A.states A.start A.accept`
     along the transition-matrix map `relMap A` yields a complement of `A` with the exact same
     number of states (`fullNBW_complement_reduction`).
2. **Generalized Büchi Automata (`NGBW`) & Degeneralization:**
   - `NGBW α k`: finite-state nondeterministic generalized Büchi automata with `k` acceptance sets,
     their full-automaton pullback reduction (`fullNGBW_complement_reduction`), and round-robin
     degeneralization to an `A.states * k`-state `NBW` (`NGBW.toNBW`, `NGBW.toNBW_lang`).
3. **Word Equivalence & Infinite-Concatenation Semantics (`concatOmega`):**
   - `concatOmega`: concatenates an infinite sequence of nonempty finite words into an `ω`-word,
     with exact block boundary offsets `blockOffset` and slice identities.
4. **Yan's Fixed Seven-Letter Automaton `yanSevenNBW` (`Fin 7`) & Alphabet Substitution
   (Yan Lemma 4.8 & Theorem 4.9):**
   - Defines `yanFullNBW n hn` (the `n`-state full Büchi automaton with `n - 1` initial main states
     and one accepting state `s_f = n - 1`) and the seven-letter restriction `yanSevenNBW n hn`
     over `Fin 7` (`rotate`, `clear0`, `swap01`, `copy01`, `0toF`, `Fto0`, `clearF`).
   - Proves exact `FinRun` and `FinRunHit` equivalence over `Fin 7` for `TtoF(T)` (`wordTtoF`),
     `FtoT(T)` (`wordFtoT`), and every disjoint-block odd-rank transition relation `c(f, g)`
     (`exists_word_blockRel`), uniformly for all `n > 1`.
-/

set_option autoImplicit false

namespace PNP.YanFullAutomataReductionCore

open PNP.Buchi62OmegaAutomataCore

/-! ## Section 1: Relation Alphabet, Pullbacks, and Full `NBW` Reduction -/

/-- The full binary-relation alphabet on `n` states (`2^(n²)` letters). -/
abbrev FullRel (n : ℕ) : Type := Fin n → Fin n → Bool

/-- The full `NBW` on `n` states with given initial and accepting predicates, whose alphabet is
`FullRel n` and whose transition relation applies the letter directly. -/
abbrev fullNBW (n : ℕ) (start accept : Fin n → Bool) : NBW (FullRel n) where
  states := n
  start := start
  step := fun q R q' => R q q'
  accept := accept

/-- The transition-matrix homomorphism mapping each letter `a : α` of an `NBW` `A` to its binary
transition relation in `FullRel A.states`. -/
def relMap {α : Type} (A : NBW α) (a : α) : FullRel A.states :=
  fun q q' => A.step q a q'

/-- Pulls back an `NBW` `B` over alphabet `β` along a letter homomorphism `f : α → β`, preserving
the exact state count `B.states`. -/
abbrev pullbackNBW {α β : Type} (f : α → β) (B : NBW β) : NBW α where
  states := B.states
  start := B.start
  step := fun q a q' => B.step q (f a) q'
  accept := B.accept

/-- `pullbackNBW` preserves state count. -/
@[simp] theorem pullbackNBW_states {α β : Type} (f : α → β) (B : NBW β) :
    (pullbackNBW f B).states = B.states := rfl

/-- Runs of `pullbackNBW f B` on `w` coincide with runs of `B` on `f ∘ w`. -/
theorem pullbackNBW_isRun {α β : Type} (f : α → β) (B : NBW β) (w : OmegaWord α)
    (r : ℕ → Fin B.states) :
    (pullbackNBW f B).IsRun w r ↔ B.IsRun (f ∘ w) r := Iff.rfl

/-- Accepting runs of `pullbackNBW f B` on `w` coincide with accepting runs of `B` on `f ∘ w`. -/
theorem pullbackNBW_acceptsRun {α β : Type} (f : α → β) (B : NBW β) (w : OmegaWord α)
    (r : ℕ → Fin B.states) :
    (pullbackNBW f B).AcceptsRun w r ↔ B.AcceptsRun (f ∘ w) r := Iff.rfl

/-- `pullbackNBW f B` accepts `w` iff `B` accepts `f ∘ w`. -/
theorem pullbackNBW_accepts {α β : Type} (f : α → β) (B : NBW β) (w : OmegaWord α) :
    (pullbackNBW f B).Accepts w ↔ B.Accepts (f ∘ w) := Iff.rfl

/-- Finite runs of `pullbackNBW f B` on `u` coincide with finite runs of `B` on `u.map f`. -/
theorem pullbackNBW_finRun {α β : Type} (f : α → β) (B : NBW β) (u : List α)
    (q q' : Fin B.states) :
    (pullbackNBW f B).FinRun u q q' ↔ B.FinRun (u.map f) q q' := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change (∃ q₁, B.step q (f a) q₁ = true ∧ (pullbackNBW f B).FinRun u q₁ q') ↔
      ∃ q₁, B.step q (f a) q₁ = true ∧ B.FinRun (u.map f) q₁ q'
    simp only [ih]

/-- Accepting finite runs of `pullbackNBW f B` on `u` coincide with those of `B` on `u.map f`. -/
theorem pullbackNBW_finRunHit {α β : Type} (f : α → β) (B : NBW β) (u : List α)
    (q q' : Fin B.states) :
    (pullbackNBW f B).FinRunHit u q q' ↔ B.FinRunHit (u.map f) q q' := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change (∃ q₁, B.step q (f a) q₁ = true ∧
        ((B.accept q = true ∧ (pullbackNBW f B).FinRun u q₁ q') ∨
          (pullbackNBW f B).FinRunHit u q₁ q')) ↔
      ∃ q₁, B.step q (f a) q₁ = true ∧
        ((B.accept q = true ∧ B.FinRun (u.map f) q₁ q') ∨
          B.FinRunHit (u.map f) q₁ q')
    simp only [pullbackNBW_finRun, ih]

/-- Pulling back `fullNBW A.states A.start A.accept` along `relMap A` recovers `A` identically. -/
theorem fullNBW_pullback_eq {α : Type} (A : NBW α) :
    pullbackNBW (relMap A) (fullNBW A.states A.start A.accept) = A := by
  cases A
  rfl

/-- **Full-Automata Complementation Reduction (Yan 2008, Lemma 3.4 & Theorem 3.5):**
If `C` complements `fullNBW A.states A.start A.accept`, then `pullbackNBW (relMap A) C` complements
`A` with the exact same number of states `C.states`. -/
theorem fullNBW_complement_reduction {α : Type} (A : NBW α) (C : NBW (FullRel A.states))
    (hC : C.lang = (fullNBW A.states A.start A.accept).langᶜ) :
    (pullbackNBW (relMap A) C).lang = A.langᶜ ∧
      (pullbackNBW (relMap A) C).states = C.states := by
  refine ⟨?_, rfl⟩
  ext w
  simp only [NBW.mem_lang, Set.mem_compl_iff]
  rw [pullbackNBW_accepts]
  have hmem : (relMap A ∘ w) ∈ C.lang ↔ (relMap A ∘ w) ∉ (fullNBW A.states A.start A.accept).lang := by
    rw [hC]; rfl
  have hA : (relMap A ∘ w) ∈ (fullNBW A.states A.start A.accept).lang ↔ A.Accepts w := by
    have hpull := pullbackNBW_accepts (relMap A) (fullNBW A.states A.start A.accept) w
    rw [fullNBW_pullback_eq] at hpull
    exact hpull.symm
  exact hmem.trans (not_congr hA)

/-! ## Section 2: Generalized Büchi Automata (`NGBW`), Full Reduction, and Degeneralization -/

/-- A concrete finite-state nondeterministic generalized Büchi automaton (`NGBW`) over alphabet `α`
with `states` states and `k` Büchi acceptance sets. -/
structure NGBW (α : Type) (k : ℕ) where
  -- Number of states.
  states : ℕ
  -- Initial-state indicator.
  start : Fin states → Bool
  -- Transition relation `step q a q' = true` iff `q --a--> q'`.
  step : Fin states → α → Fin states → Bool
  -- Family of `k` accepting-state indicators.
  accept : Fin k → Fin states → Bool

/-- A valid run of an `NGBW` `A` on an `ω`-word `w`. -/
def NGBW.IsRun {α : Type} {k : ℕ} (A : NGBW α k) (w : OmegaWord α) (r : ℕ → Fin A.states) : Prop :=
  A.start (r 0) = true ∧ ∀ t : ℕ, A.step (r t) (w t) (r (t + 1)) = true

/-- An accepting run of an `NGBW` visits every acceptance set `A.accept j` infinitely often. -/
def NGBW.AcceptsRun {α : Type} {k : ℕ} (A : NGBW α k) (w : OmegaWord α)
    (r : ℕ → Fin A.states) : Prop :=
  A.IsRun w r ∧ ∀ j : Fin k, InfOften (fun t => A.accept j (r t) = true)

/-- `A` accepts `w` iff it admits an accepting run on `w`. -/
def NGBW.Accepts {α : Type} {k : ℕ} (A : NGBW α k) (w : OmegaWord α) : Prop :=
  ∃ r : ℕ → Fin A.states, A.AcceptsRun w r

/-- The `ω`-language recognized by an `NGBW`. -/
def NGBW.lang {α : Type} {k : ℕ} (A : NGBW α k) : OmegaLang α :=
  { w | A.Accepts w }

/-- Membership in `A.lang` unfolds to `A.Accepts w`. -/
@[simp] theorem NGBW.mem_lang {α : Type} {k : ℕ} (A : NGBW α k) (w : OmegaWord α) :
    w ∈ A.lang ↔ A.Accepts w := Iff.rfl

/-- Finite-word run of an `NGBW` `A` on `u` from `q` to `q'`. -/
def NGBW.FinRun {α : Type} {k : ℕ} (A : NGBW α k) : List α → Fin A.states → Fin A.states → Prop
  | [], q, q' => q = q'
  | a :: u, q, q' => ∃ q₁, A.step q a q₁ = true ∧ A.FinRun u q₁ q'

/-- Finite-word run of an `NGBW` `A` on `u` from `q` to `q'` that visits `A.accept j`. -/
def NGBW.FinRunHit {α : Type} {k : ℕ} (A : NGBW α k) (j : Fin k) :
    List α → Fin A.states → Fin A.states → Prop
  | [], q, q' => q = q' ∧ A.accept j q = true
  | a :: u, q, q' => ∃ q₁, A.step q a q₁ = true ∧
      ((A.accept j q = true ∧ A.FinRun u q₁ q') ∨ A.FinRunHit j u q₁ q')

/-- Pulls back an `NGBW` along a letter homomorphism `f : α → β`, preserving state count and index. -/
def pullbackNGBW {α β : Type} {k : ℕ} (f : α → β) (B : NGBW β k) : NGBW α k where
  states := B.states
  start := B.start
  step := fun q a q' => B.step q (f a) q'
  accept := B.accept

/-- Full `NGBW` on `n` states with `k` acceptance sets over `FullRel n`. -/
def fullNGBW (n k : ℕ) (start : Fin n → Bool) (accept : Fin k → Fin n → Bool) :
    NGBW (FullRel n) k where
  states := n
  start := start
  step := fun q R q' => R q q'
  accept := accept

/-- Transition-matrix map for an `NGBW`. -/
def ngbwRelMap {α : Type} {k : ℕ} (A : NGBW α k) (a : α) : FullRel A.states :=
  fun q q' => A.step q a q'

/-- **Full-`NGBW` Complementation Reduction:**
Any `NGBW` complementing `fullNGBW A.states k A.start A.accept` pulls back to an `NGBW`
complementing `A` with the same state count and index. -/
theorem fullNGBW_complement_reduction {α : Type} {k k' : ℕ} (A : NGBW α k)
    (C : NGBW (FullRel A.states) k')
    (hC : C.lang = (fullNGBW A.states k A.start A.accept).langᶜ) :
    (pullbackNGBW (ngbwRelMap A) C).lang = A.langᶜ ∧
      (pullbackNGBW (ngbwRelMap A) C).states = C.states := by
  refine ⟨?_, rfl⟩
  ext w
  simp only [NGBW.mem_lang, Set.mem_compl_iff]
  have hmem : (ngbwRelMap A ∘ w) ∈ C.lang ↔
      (ngbwRelMap A ∘ w) ∉ (fullNGBW A.states k A.start A.accept).lang := by
    rw [hC]; rfl
  exact hmem

/-- Encodes `(q, j) : Fin n × Fin k` into `Fin (n * k)` as `q.val * k + j.val`. -/
def pairToFin {n k : ℕ} (q : Fin n) (j : Fin k) : Fin (n * k) :=
  ⟨q.val * k + j.val, by
    calc q.val * k + j.val < q.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (q.val + 1) * k := by rw [Nat.succ_mul]
      _ ≤ n * k := Nat.mul_le_mul_right k q.isLt⟩

/-- Extracts the state component from `Fin (n * k)` (for `0 < k`). -/
def finToState {n k : ℕ} (_hk : 0 < k) (x : Fin (n * k)) : Fin n :=
  ⟨x.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm n k ▸ x.isLt)⟩

/-- Extracts the counter component from `Fin (n * k)` (for `0 < k`). -/
def finToIdx {n k : ℕ} (hk : 0 < k) (x : Fin (n * k)) : Fin k :=
  ⟨x.val % k, Nat.mod_lt _ hk⟩

/-- `finToState` recovers `q` from `pairToFin q j`. -/
@[simp] theorem finToState_pairToFin {n k : ℕ} (hk : 0 < k) (q : Fin n) (j : Fin k) :
    finToState hk (pairToFin q j) = q := by
  ext
  simp only [finToState, pairToFin]
  rw [Nat.mul_comm q.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `finToIdx` recovers `j` from `pairToFin q j`. -/
@[simp] theorem finToIdx_pairToFin {n k : ℕ} (hk : 0 < k) (q : Fin n) (j : Fin k) :
    finToIdx hk (pairToFin q j) = j := by
  ext
  simp [finToIdx, pairToFin, Nat.mod_eq_of_lt j.isLt]

/-- `pairToFin` is left-inverse to `(finToState, finToIdx)`. -/
@[simp] theorem pairToFin_finToState_finToIdx {n k : ℕ} (hk : 0 < k) (x : Fin (n * k)) :
    pairToFin (finToState hk x) (finToIdx hk x) = x := by
  ext
  simp only [pairToFin, finToState, finToIdx]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.val k

/-- Standard round-robin degeneralization of a `k`-set `NGBW` (`k > 0`) into an `A.states * k`-state
`NBW`: counter `j : Fin k` advances to `(j + 1) % k` whenever `A.accept j q = true`, and acceptance
fires whenever `j = 0 ∧ A.accept 0 q = true`. -/
def NGBW.toNBW {α : Type} {k : ℕ} (A : NGBW α k) (hk : 0 < k) : NBW α where
  states := A.states * k
  start := fun x => A.start (finToState hk x) && decide ((finToIdx hk x).val = 0)
  step := fun x a y =>
    let q := finToState hk x
    let j := finToIdx hk x
    let q' := finToState hk y
    let j' := finToIdx hk y
    let nextJ := if A.accept j q then (j.val + 1) % k else j.val
    A.step q a q' && decide (j'.val = nextJ)
  accept := fun x =>
    let q := finToState hk x
    let j := finToIdx hk x
    decide (j.val = 0) && A.accept ⟨0, hk⟩ q

/-- State count of `NGBW.toNBW`. -/
@[simp] theorem NGBW.toNBW_states {α : Type} {k : ℕ} (A : NGBW α k) (hk : 0 < k) :
    (A.toNBW hk).states = A.states * k := rfl

/-- Helper: cyclic counter trajectory driven by a run `r` of an `NGBW`. -/
def degeneralizeCounter {α : Type} {k : ℕ} (A : NGBW α k) (hk : 0 < k)
    (r : ℕ → Fin A.states) : ℕ → Fin k
  | 0 => ⟨0, hk⟩
  | t + 1 =>
    let j := degeneralizeCounter A hk r t
    if A.accept j (r t) then ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩ else j

/-- If a counter `c : ℕ → Fin k` follows the round-robin update rule along `r` and `A` visits every
acceptance set infinitely often, then `c` visits `0` at an `A.accept 0`-step infinitely often. -/
private theorem counter_infOften_zero_accept {α : Type} {k : ℕ} (A : NGBW α k) (hk : 0 < k)
    (r : ℕ → Fin A.states) (hacc : ∀ j : Fin k, InfOften (fun t => A.accept j (r t) = true)) :
    InfOften (fun t => (degeneralizeCounter A hk r t).val = 0 ∧
      A.accept ⟨0, hk⟩ (r t) = true) := by
  have hstep_hit : ∀ t : ℕ, ∃ t' ≥ t,
      degeneralizeCounter A hk r t' = degeneralizeCounter A hk r t ∧
      A.accept (degeneralizeCounter A hk r t) (r t') = true := by
    intro t
    let j := degeneralizeCounter A hk r t
    have hex : ∃ s, s ≥ t ∧ A.accept j (r s) = true := hacc j t
    let s₀ := @Nat.find (fun s => s ≥ t ∧ A.accept j (r s) = true) (Classical.decPred _) hex
    have hs₀ : s₀ ≥ t ∧ A.accept j (r s₀) = true :=
      @Nat.find_spec (fun s => s ≥ t ∧ A.accept j (r s) = true) (Classical.decPred _) hex
    have hconst : ∀ d, t + d ≤ s₀ → degeneralizeCounter A hk r (t + d) = j := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hus
        have hlt : t + d < s₀ := by omega
        have hprev : degeneralizeCounter A hk r (t + d) = j := ih (by omega)
        have hnot : ¬ (t + d ≥ t ∧ A.accept j (r (t + d)) = true) :=
          @Nat.find_min (fun s => s ≥ t ∧ A.accept j (r s) = true) (Classical.decPred _) hex _ hlt
        have hfalse : A.accept j (r (t + d)) = false := by
          cases hval : A.accept j (r (t + d))
          · rfl
          · exact False.elim (hnot ⟨by omega, hval⟩)
        change (if A.accept (degeneralizeCounter A hk r (t + d)) (r (t + d)) then _ else _) = j
        rw [hprev, hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hprev
    have hs0_eq : degeneralizeCounter A hk r s₀ = j := by
      have h := hconst (s₀ - t) (by omega)
      have heq : t + (s₀ - t) = s₀ := by omega
      rwa [heq] at h
    exact ⟨s₀, hs₀.1, hs0_eq, hs₀.2⟩
  have hadv : ∀ m : ℕ, ∀ t : ℕ, ∃ t' ≥ t,
      (degeneralizeCounter A hk r t').val = ((degeneralizeCounter A hk r t).val + m) % k := by
    intro m
    induction m with
    | zero =>
      intro t
      refine ⟨t, le_refl _, ?_⟩
      simp [Nat.mod_eq_of_lt (degeneralizeCounter A hk r t).isLt]
    | succ m ih =>
      intro t
      obtain ⟨t₁, ht₁, hcj, hhit⟩ := hstep_hit t
      have hnext : (degeneralizeCounter A hk r (t₁ + 1)).val =
          ((degeneralizeCounter A hk r t).val + 1) % k := by
        have hdef : degeneralizeCounter A hk r (t₁ + 1) =
            if A.accept (degeneralizeCounter A hk r t₁) (r t₁) then
              ⟨((degeneralizeCounter A hk r t₁).val + 1) % k, Nat.mod_lt _ hk⟩
            else degeneralizeCounter A hk r t₁ := rfl
        rw [hdef, hcj, hhit]
        simp
      obtain ⟨t₂, ht₂, hval⟩ := ih (t₁ + 1)
      refine ⟨t₂, by omega, ?_⟩
      rw [hval, hnext, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 m]
  intro N
  let jN := (degeneralizeCounter A hk r N).val
  have hjN : jN < k := (degeneralizeCounter A hk r N).isLt
  obtain ⟨t₁, ht₁, h0⟩ := hadv (k - jN) N
  have hzero : (degeneralizeCounter A hk r t₁).val = 0 := by
    rw [h0]
    have hsum : jN + (k - jN) = k := by omega
    rw [hsum, Nat.mod_self]
  obtain ⟨t₂, ht₂, hceq, hacc2⟩ := hstep_hit t₁
  have hz2 : (degeneralizeCounter A hk r t₂).val = 0 := by rw [hceq]; exact hzero
  have hfin : degeneralizeCounter A hk r t₁ = ⟨0, hk⟩ := Fin.ext hzero
  rw [hfin] at hacc2
  exact ⟨t₂, by omega, hz2, hacc2⟩

/-- Round-robin degeneralization preserves the recognized `ω`-language exactly. -/
theorem NGBW.toNBW_lang {α : Type} {k : ℕ} (A : NGBW α k) (hk : 0 < k) :
    (A.toNBW hk).lang = A.lang := by
  ext w
  simp only [NBW.mem_lang, NGBW.mem_lang]
  constructor
  · rintro ⟨R, ⟨hstart, hstep⟩, hinf⟩
    let r : ℕ → Fin A.states := fun t => finToState hk (R t)
    let c : ℕ → Fin k := fun t => finToIdx hk (R t)
    have hrun : A.IsRun w r := by
      refine ⟨?_, fun t => ?_⟩
      · have hs := hstart
        simp only [NGBW.toNBW, Bool.and_eq_true] at hs
        exact hs.1
      · have hs := hstep t
        simp only [NGBW.toNBW, Bool.and_eq_true] at hs
        exact hs.1
    have hc_step : ∀ t, (c (t + 1)).val =
        if A.accept (c t) (r t) then ((c t).val + 1) % k else (c t).val := by
      intro t
      have hs := hstep t
      simp only [NGBW.toNBW, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.2
    refine ⟨r, hrun, fun j => ?_⟩
    intro N
    -- Find two consecutive visits to `(0, accept 0)` after `N`; between them, `c` must hit `j`.
    obtain ⟨t₁, ht₁, hacc₁⟩ := hinf N
    simp only [NGBW.toNBW, Bool.and_eq_true, decide_eq_true_eq] at hacc₁
    obtain ⟨t₂, ht₂, hacc₂⟩ := hinf (t₁ + 1)
    simp only [NGBW.toNBW, Bool.and_eq_true, decide_eq_true_eq] at hacc₂
    -- Prove by induction on `m < k` that there is a step in `[t₁, t₂)` with `c = m` and `accept m`.
    have hhit_le : ∀ m : ℕ, (hm : m < k) → ∃ t, t₁ ≤ t ∧ t < t₂ ∧
        (c t).val = m ∧ A.accept ⟨m, hm⟩ (r t) = true := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨t₁, le_refl _, by omega, hacc₁.1, ?_⟩
        exact hacc₁.2
      | succ m ih =>
        intro hm
        obtain ⟨u, hu1, hu2, hcu, haccu⟩ := ih (by omega)
        have hc_next : (c (u + 1)).val = m + 1 := by
          rw [hc_step u]
          have hfin : c u = ⟨m, by omega⟩ := Fin.ext hcu
          rw [hfin, haccu]
          simp [Nat.mod_eq_of_lt hm]
        -- Since `(c (u+1)).val = m + 1 > 0` and `(c t₂).val = 0`, there is a first step in `[u+1, t₂)`
        -- where `c` changes from `m + 1`, which requires `A.accept ⟨m+1, hm⟩ (r s) = true`.
        have hex_chg : ∃ s, u + 1 ≤ s ∧ s < t₂ ∧ (c s).val = m + 1 ∧ (c (s + 1)).val ≠ m + 1 := by
          by_contra hno
          push Not at hno
          have hstay : ∀ d, u + 1 + d ≤ t₂ → (c (u + 1 + d)).val = m + 1 := by
            intro d
            induction d with
            | zero => intro _; simpa using hc_next
            | succ d ihd =>
              intro hle
              have hcur := ihd (by omega)
              exact hno (u + 1 + d) (by omega) (by omega) hcur
          have := hstay (t₂ - (u + 1)) (by omega)
          have heq : u + 1 + (t₂ - (u + 1)) = t₂ := by omega
          rw [heq, hacc₂.1] at this
          omega
        obtain ⟨s, hs1, hs2, hcs, hcs_ne⟩ := hex_chg
        have haccs : A.accept ⟨m + 1, hm⟩ (r s) = true := by
          have hstep_s := hc_step s
          have hfin : c s = ⟨m + 1, hm⟩ := Fin.ext hcs
          rw [hfin] at hstep_s
          cases hv : A.accept ⟨m + 1, hm⟩ (r s)
          · rw [hv] at hstep_s
            simp only [Bool.false_eq_true, ↓reduceIte] at hstep_s
            exact False.elim (hcs_ne hstep_s)
          · rfl
        exact ⟨s, by omega, hs2, hcs, haccs⟩
    obtain ⟨t, ht1, _, _, htacc⟩ := hhit_le j.val j.isLt
    exact ⟨t, by omega, htacc⟩
  · rintro ⟨r, ⟨hstart, hstep⟩, hacc⟩
    let R : ℕ → Fin (A.states * k) := fun t => pairToFin (r t) (degeneralizeCounter A hk r t)
    refine ⟨R, ⟨?_, fun t => ?_⟩, ?_⟩
    · simp [R, NGBW.toNBW, degeneralizeCounter, hstart]
    · simp only [R, NGBW.toNBW, finToState_pairToFin, finToIdx_pairToFin, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨hstep t, ?_⟩
      have hdef : degeneralizeCounter A hk r (t + 1) =
          if A.accept (degeneralizeCounter A hk r t) (r t) then
            ⟨((degeneralizeCounter A hk r t).val + 1) % k, Nat.mod_lt _ hk⟩
          else degeneralizeCounter A hk r t := rfl
      rw [hdef]
      split_ifs <;> rfl
    · intro N
      obtain ⟨t, ht, hz, ha⟩ := counter_infOften_zero_accept A hk r hacc N
      refine ⟨t, ht, ?_⟩
      simp [R, NGBW.toNBW, hz, ha]

/-! ## Section 3: Infinite Concatenation of Finite Words (`concatOmega`) -/

/-- Cumulative length prefix sum of a sequence of finite words `segs : ℕ → List α`. -/
def blockOffset {α : Type} (segs : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | i + 1 => blockOffset segs i + (segs i).length

/-- When every segment `segs i` is nonempty, `blockOffset segs` is strictly increasing. -/
theorem blockOffset_strictMono {α : Type} (segs : ℕ → List α) (hne : ∀ i, segs i ≠ []) :
    StrictMono (blockOffset segs) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hpos : 0 < (segs i).length := List.length_pos_of_ne_nil (hne i)
  simp only [blockOffset]
  omega

/-- Every index `t : ℕ` lies inside a unique block `[blockOffset segs i, blockOffset segs (i+1))`. -/
theorem exists_block_of_ne_nil {α : Type} (segs : ℕ → List α) (hne : ∀ i, segs i ≠ []) (t : ℕ) :
    ∃ i, blockOffset segs i ≤ t ∧ t < blockOffset segs (i + 1) := by
  have hmono := blockOffset_strictMono segs hne
  have hex : ∃ m, t < blockOffset segs m :=
    ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) (strictMono_id_le hmono (t + 1))⟩
  let m := Nat.find hex
  have hm_gt : t < blockOffset segs m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_gt
    simp [blockOffset] at hm_gt
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot := Nat.find_min hex (show m - 1 < m by omega)
    omega
  · have : m - 1 + 1 = m := by omega
    rwa [this]

/-- Infinite concatenation `segs 0 ++ segs 1 ++ ...` of nonempty finite words into an `ω`-word. -/
noncomputable def concatOmega {α : Type} (segs : ℕ → List α) (hne : ∀ i, segs i ≠ []) :
    OmegaWord α :=
  fun t =>
    let i := Nat.find (exists_block_of_ne_nil segs hne t)
    (segs i)[t - blockOffset segs i]'(by
      have hi : blockOffset segs i ≤ t ∧ t < blockOffset segs (i + 1) :=
        Nat.find_spec (exists_block_of_ne_nil segs hne t)
      have h1 : blockOffset segs i ≤ t := hi.1
      have h2 : t < blockOffset segs i + (segs i).length := hi.2
      omega)

/-- The slice of `concatOmega segs hne` across block `i` recovers `segs i` identically. -/
theorem sliceOmega_concatOmega {α : Type} (segs : ℕ → List α) (hne : ∀ i, segs i ≠ []) (i : ℕ) :
    sliceOmega (blockOffset segs i) (blockOffset segs (i + 1)) (concatOmega segs hne) = segs i := by
  have hmono := blockOffset_strictMono segs hne
  apply List.ext_getElem
  · simp [sliceOmega_length, blockOffset]
  · intro t h1 h2
    simp only [sliceOmega, List.getElem_ofFn, concatOmega]
    set pos := blockOffset segs i + t
    have huniq : Nat.find (exists_block_of_ne_nil segs hne pos) = i := by
      have hspec := Nat.find_spec (exists_block_of_ne_nil segs hne pos)
      set k := Nat.find (exists_block_of_ne_nil segs hne pos)
      by_contra hne_ki
      rcases lt_or_gt_of_ne hne_ki with hlt | hgt
      · have : blockOffset segs (k + 1) ≤ blockOffset segs i := hmono.monotone (by omega)
        omega
      · have : blockOffset segs (i + 1) ≤ blockOffset segs k := hmono.monotone (by omega)
        have hpos_lt : pos < blockOffset segs (i + 1) := by
          simp only [pos, blockOffset]; omega
        omega
    have hsub : pos - blockOffset segs i = t := Nat.add_sub_cancel_left _ _
    have hget : ∀ (k : ℕ) (hk : k = i) (hbound : pos - blockOffset segs k < (segs k).length),
        (segs k)[pos - blockOffset segs k]'hbound = (segs i)[t]'h2 := by
      intro k hk hbound
      subst hk
      simp only [hsub]
    exact hget _ huniq _

/-- Splitting a `sliceOmega` across an intermediate boundary `a ≤ b ≤ c`. -/
theorem sliceOmega_split {α : Type} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (w : OmegaWord α) :
    sliceOmega a b w ++ sliceOmega b c w = sliceOmega a c w := by
  apply List.ext_getElem
  · simp only [List.length_append, sliceOmega_length]; omega
  · intro t h1 h2
    simp only [sliceOmega_length] at h2
    by_cases ht : t < b - a
    · rw [List.getElem_append_left (by simp only [sliceOmega_length]; exact ht)]
      simp [sliceOmega]
    · rw [List.getElem_append_right (by simp only [sliceOmega_length]; omega)]
      simp only [sliceOmega, List.getElem_ofFn, List.length_ofFn]
      congr 1; omega

/-- Concatenating adjacent segments `segs i ++ ... ++ segs (j - 1)` equals the corresponding slice
of `concatOmega`. -/
def concatSegs {α : Type} (segs : ℕ → List α) : ℕ → ℕ → List α
  | _, 0 => []
  | i, d + 1 => segs i ++ concatSegs segs (i + 1) d

/-- `sliceOmega` across `d` consecutive blocks of `concatOmega` equals `concatSegs`. -/
theorem sliceOmega_concatOmega_add {α : Type} (segs : ℕ → List α) (hne : ∀ i, segs i ≠ [])
    (i d : ℕ) :
    sliceOmega (blockOffset segs i) (blockOffset segs (i + d)) (concatOmega segs hne) =
      concatSegs segs i d := by
  have hmono := blockOffset_strictMono segs hne
  induction d generalizing i with
  | zero => simp [concatSegs, sliceOmega]
  | succ d ih =>
    have h1 : blockOffset segs i ≤ blockOffset segs (i + 1) := hmono.monotone (by omega)
    have h2 : blockOffset segs (i + 1) ≤ blockOffset segs (i + (d + 1)) :=
      hmono.monotone (by omega)
    rw [← sliceOmega_split h1 h2 (concatOmega segs hne)]
    rw [sliceOmega_concatOmega segs hne i]
    have hidx : i + (d + 1) = (i + 1) + d := by omega
    rw [hidx, ih (i + 1)]
    rfl

/-- Length of `concatSegs segs i d` equals `blockOffset segs (i + d) - blockOffset segs i`. -/
theorem concatSegs_length {α : Type} (segs : ℕ → List α) (i d : ℕ) :
    (concatSegs segs i d).length = blockOffset segs (i + d) - blockOffset segs i := by
  induction d generalizing i with
  | zero => simp [concatSegs]
  | succ d ih =>
    simp only [concatSegs, List.length_append, ih (i + 1)]
    have hle : ∀ m : ℕ, blockOffset segs (i + 1) ≤ blockOffset segs ((i + 1) + m) := by
      intro m
      induction m with
      | zero => exact le_refl _
      | succ m ihm =>
        calc blockOffset segs (i + 1) ≤ blockOffset segs ((i + 1) + m) := ihm
          _ ≤ blockOffset segs ((i + 1) + m) + (segs ((i + 1) + m)).length := Nat.le_add_right _ _
    have hle_d := hle d
    have hidx : i + (d + 1) = (i + 1) + d := by omega
    rw [hidx]
    simp only [blockOffset] at hle_d ⊢
    omega

/-! ## Section 4: Yan's Canonical Full `NBW` and Fixed Seven-Letter Automaton (`Fin 7`) -/

/-- Canonical embedding of a main state `i : Fin (n - 1)` into `Fin n` (for `1 < n`). -/
def mainState {n : ℕ} (hn : 1 < n) (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

/-- The unique accepting state `s_f = ⟨n - 1, _⟩` of Yan's `n`-state automaton (for `1 < n`). -/
def accState {n : ℕ} (hn : 1 < n) : Fin n :=
  ⟨n - 1, by omega⟩

/-- `mainState` is never equal to `accState`. -/
theorem mainState_ne_accState {n : ℕ} (hn : 1 < n) (i : Fin (n - 1)) :
    mainState hn i ≠ accState hn := by
  intro h
  have := congrArg Fin.val h
  simp [mainState, accState] at this
  omega

/-- `mainState` is injective. -/
theorem mainState_injective {n : ℕ} (hn : 1 < n) : Function.Injective (mainState hn) := by
  intro i j h
  ext
  simpa [mainState] using congrArg Fin.val h

/-- Every state `q : Fin n` is either `accState hn` or `mainState hn i` for a unique `i`. -/
theorem fin_eq_accState_or_mainState {n : ℕ} (hn : 1 < n) (q : Fin n) :
    q = accState hn ∨ ∃ i : Fin (n - 1), q = mainState hn i := by
  by_cases h : q.val = n - 1
  · left; exact Fin.ext h
  · right; exact ⟨⟨q.val, by omega⟩, Fin.ext rfl⟩

/-- Yan's canonical `n`-state full Büchi automaton `FB_n` (`n > 1`), with initial states
`S'_n = {0, ..., n - 2}` and unique accepting state `s_f = n - 1` (Yan 2008, §4.2). -/
abbrev yanFullNBW (n : ℕ) (_hn : 1 < n) : NBW (FullRel n) :=
  fullNBW n (fun q => decide (q.val < n - 1)) (fun q => decide (q.val = n - 1))

/-- Yan's seven fixed transition-relation letters over `Fin n` (`n > 1`, Yan 2008 Lemma 4.8):
- `0`: `rotate` (`s_{i+1} ↦ s_i`, `s_0 ↦ s_{n-2}`, `s_f ↦ s_f`),
- `1`: `clear0` (`Id(S_n \ {s_0})`),
- `2`: `swap01` (swaps `s_0 ↔ s_1` when `n ≥ 3`, identity on `S'_n` when `n = 2`, kills `s_f`),
- `3`: `copy01` (`Id(S'_n) ∪ {(s_1, s_0)}` when `n ≥ 3`, `Id(S'_n)` when `n = 2`, kills `s_f`),
- `4`: `0toF` (`Id(S_n) ∪ {(s_0, s_f)}`),
- `5`: `Fto0` (`Id(S_n) ∪ {(s_f, s_0)}`),
- `6`: `clearF` (`Id(S'_n)`). -/
def yanLetter (n : ℕ) (_hn : 1 < n) : Fin 7 → FullRel n
  | ⟨0, _⟩ => fun p q =>
      if p.val = n - 1 then decide (q.val = n - 1)
      else if p.val = 0 then decide (q.val = n - 2)
      else decide (q.val + 1 = p.val)
  | ⟨1, _⟩ => fun p q => decide (p = q ∧ p.val ≠ 0)
  | ⟨2, _⟩ => fun p q =>
      if p.val = n - 1 ∨ q.val = n - 1 then false
      else if n = 2 then decide (p = q)
      else if p.val = 0 then decide (q.val = 1)
      else if p.val = 1 then decide (q.val = 0)
      else decide (p = q)
  | ⟨3, _⟩ => fun p q =>
      if p.val = n - 1 ∨ q.val = n - 1 then false
      else if n = 2 then decide (p = q)
      else decide (p = q ∨ (p.val = 1 ∧ q.val = 0))
  | ⟨4, _⟩ => fun p q => decide (p = q ∨ (p.val = 0 ∧ q.val = n - 1))
  | ⟨5, _⟩ => fun p q => decide (p = q ∨ (p.val = n - 1 ∧ q.val = 0))
  | ⟨6, _⟩ => fun p q => decide (p = q ∧ p.val < n - 1)

/-- Yan's `n`-state nondeterministic Büchi automaton `B_n` over the fixed seven-letter alphabet
`Fin 7` (Yan 2008, Theorem 4.9). -/
abbrev yanSevenNBW (n : ℕ) (hn : 1 < n) : NBW (Fin 7) :=
  pullbackNBW (yanLetter n hn) (yanFullNBW n hn)

/-- `yanSevenNBW n hn` has exactly `n` states. -/
@[simp] theorem yanSevenNBW_states (n : ℕ) (hn : 1 < n) :
    (yanSevenNBW n hn).states = n := rfl

/-- Acceptance predicate of `yanSevenNBW n hn`: only `accState hn` is accepting. -/
@[simp] theorem yanSevenNBW_accept_iff (n : ℕ) (hn : 1 < n) (q : Fin n) :
    (yanSevenNBW n hn).accept q = true ↔ q = accState hn := by
  simp [accState, Fin.ext_iff]

/-- Initial-state predicate of `yanSevenNBW n hn`: all main states `q ≠ accState hn`. -/
@[simp] theorem yanSevenNBW_start_iff (n : ℕ) (hn : 1 < n) (q : Fin n) :
    (yanSevenNBW n hn).start q = true ↔ q ≠ accState hn := by
  simp only [decide_eq_true_eq, ne_eq, Fin.ext_iff, accState]
  omega

/-- Specialization of `NBW.finRun_nil` to `yanSevenNBW` typed directly over `Fin n`. -/
@[simp] theorem yanSeven_finRun_nil (n : ℕ) (hn : 1 < n) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun [] p q ↔ p = q := Iff.rfl

/-- Specialization of `NBW.finRunHit_nil` to `yanSevenNBW` typed directly over `Fin n`. -/
@[simp] theorem yanSeven_finRunHit_nil (n : ℕ) (hn : 1 < n) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit [] p q ↔ p = q ∧ p = accState hn := by
  change (p = q ∧ (yanSevenNBW n hn).accept p = true) ↔ p = q ∧ p = accState hn
  rw [yanSevenNBW_accept_iff]

/-- Specialization of `NBW.finRun_singleton` to `yanSevenNBW` typed directly over `Fin n`. -/
@[simp] theorem yanSeven_finRun_singleton (n : ℕ) (hn : 1 < n) (a : Fin 7) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun [a] p q ↔ (yanSevenNBW n hn).step p a q = true :=
  NBW.finRun_singleton (yanSevenNBW n hn) a p q

/-- Specialization of `NBW.finRunHit_singleton` to `yanSevenNBW` typed directly over `Fin n`. -/
@[simp] theorem yanSeven_finRunHit_singleton (n : ℕ) (hn : 1 < n) (a : Fin 7) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit [a] p q ↔
      (yanSevenNBW n hn).step p a q = true ∧ (p = accState hn ∨ q = accState hn) := by
  rw [NBW.finRunHit_singleton]
  simp [accState, Fin.ext_iff]

/-- Specialization of `NBW.finRun_append` to `yanSevenNBW` typed directly over `Fin n`. -/
theorem yanSeven_finRun_append (n : ℕ) (hn : 1 < n) (u v : List (Fin 7)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (u ++ v) p q ↔
      ∃ q₁ : Fin n, (yanSevenNBW n hn).FinRun u p q₁ ∧ (yanSevenNBW n hn).FinRun v q₁ q :=
  NBW.finRun_append (yanSevenNBW n hn) u v p q

/-- Specialization of `NBW.finRunHit_append` to `yanSevenNBW` typed directly over `Fin n`. -/
theorem yanSeven_finRunHit_append (n : ℕ) (hn : 1 < n) (u v : List (Fin 7)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (u ++ v) p q ↔
      ∃ q₁ : Fin n,
        ((yanSevenNBW n hn).FinRunHit u p q₁ ∧ (yanSevenNBW n hn).FinRun v q₁ q) ∨
        ((yanSevenNBW n hn).FinRun u p q₁ ∧ (yanSevenNBW n hn).FinRunHit v q₁ q) :=
  NBW.finRunHit_append (yanSevenNBW n hn) u v p q

/-- Specialization of `NBW.FinRun` cons step to `yanSevenNBW` typed directly over `Fin n`. -/
theorem yanSeven_finRun_cons (n : ℕ) (hn : 1 < n) (a : Fin 7) (u : List (Fin 7)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (a :: u) p q ↔
      ∃ q₁ : Fin n, (yanSevenNBW n hn).step p a q₁ = true ∧ (yanSevenNBW n hn).FinRun u q₁ q :=
  Iff.rfl

/-- Specialization of `NBW.FinRunHit` cons step to `yanSevenNBW` typed directly over `Fin n`. -/
theorem yanSeven_finRunHit_cons (n : ℕ) (hn : 1 < n) (a : Fin 7) (u : List (Fin 7)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (a :: u) p q ↔
      ∃ q₁ : Fin n, (yanSevenNBW n hn).step p a q₁ = true ∧
        ((p = accState hn ∧ (yanSevenNBW n hn).FinRun u q₁ q) ∨
          (yanSevenNBW n hn).FinRunHit u q₁ q) := by
  simp [NBW.FinRunHit, accState, Fin.ext_iff]

/-! ## Section 5: Exact `Fin 7` Substitution for `TtoF(T)` and `FtoT(T)` -/

/-- Auxiliary: rotating `k` times shifts a main state `i : Fin (n - 1)` down by `k` mod `n - 1`
and fixes `accState hn`. -/
def rotDown {n : ℕ} (hn : 1 < n) (k : ℕ) (i : Fin (n - 1)) : Fin (n - 1) :=
  ⟨(i.val + (n - 1 - k % (n - 1))) % (n - 1), Nat.mod_lt _ (by omega)⟩

/-- One step of `rotDown` matches letter `0` (`rotate`). -/
private theorem yanSevenNBW_step_rotate (n : ℕ) (hn : 1 < n) (p q : Fin n) :
    (yanSevenNBW n hn).step p ⟨0, by decide⟩ q = true ↔
      (p = accState hn ∧ q = accState hn) ∨
      ∃ i : Fin (n - 1), p = mainState hn i ∧ q = mainState hn (rotDown hn 1 i) := by
  rcases fin_eq_accState_or_mainState hn p with rfl | ⟨i, rfl⟩
  · have hacc : (yanSevenNBW n hn).step (accState hn) ⟨0, by decide⟩ q = true ↔
        q = accState hn := by
      simp [yanLetter, accState, Fin.ext_iff]
    rw [hacc]
    constructor
    · intro hq; left; exact ⟨rfl, hq⟩
    · rintro (⟨_, hq⟩ | ⟨i, hi, _⟩)
      · exact hq
      · exact False.elim (mainState_ne_accState hn i hi.symm)
  · have hne : i.val ≠ n - 1 := by omega
    have hstep_main : (yanSevenNBW n hn).step (mainState hn i) ⟨0, by decide⟩ q = true ↔
        (if i.val = 0 then q.val = n - 2 else q.val + 1 = i.val) := by
      dsimp only [yanLetter, mainState]
      simp only [hne, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [hi0]
    rw [hstep_main]
    have hrot_val : (rotDown hn 1 i).val = if i.val = 0 then n - 2 else i.val - 1 := by
      simp only [rotDown]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        by_cases hn2 : n = 2
        · subst hn2; simp
        · rw [Nat.mod_eq_of_lt (show 1 < n - 1 by omega), Nat.zero_add,
            Nat.mod_eq_of_lt (show n - 1 - 1 < n - 1 by omega)]
          omega
      · simp only [hi0, ↓reduceIte]
        have hn3 : 1 < n - 1 := by omega
        rw [Nat.mod_eq_of_lt hn3]
        have hsum : i.val + (n - 1 - 1) = (i.val - 1) + (n - 1) := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro h
      right
      refine ⟨i, rfl, Fin.ext ?_⟩
      simp only [mainState, hrot_val]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte] at h ⊢; exact h
      · simp only [hi0, ↓reduceIte] at h ⊢; omega
    · rintro (⟨hacc, _⟩ | ⟨j, hj, hq⟩)
      · exact False.elim (mainState_ne_accState hn i hacc)
      · have hij := mainState_injective hn hj
        subst hij
        have hqv : q.val = (rotDown hn 1 i).val := congrArg Fin.val hq
        rw [hqv, hrot_val]
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · simp only [hi0, ↓reduceIte]; omega

/-- Composition law for `rotDown`. -/
private theorem rotDown_add {n : ℕ} (hn : 1 < n) (a b : ℕ) (i : Fin (n - 1)) :
    rotDown hn b (rotDown hn a i) = rotDown hn (a + b) i := by
  apply Fin.ext
  change ((i.val + (n - 1 - a % (n - 1))) % (n - 1) + (n - 1 - b % (n - 1))) % (n - 1) =
    (i.val + (n - 1 - (a + b) % (n - 1))) % (n - 1)
  let M := n - 1
  have hM : 0 < M := by omega
  change ((i.val + (M - a % M)) % M + (M - b % M)) % M = (i.val + (M - (a + b) % M)) % M
  rw [Nat.mod_add_mod]
  have hL : (i.val + (M - a % M) + (M - b % M) + (a + b)) % M = i.val % M := by
    have ha : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
    have hb : b = M * (b / M) + b % M := (Nat.div_add_mod b M).symm
    have ham : a % M < M := Nat.mod_lt _ hM
    have hbm : b % M < M := Nat.mod_lt _ hM
    have hrewrite : i.val + (M - a % M) + (M - b % M) + (a + b) =
        i.val + M * (a / M + b / M + 2) := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hrewrite, Nat.add_mul_mod_self_left]
  have hR : (i.val + (M - (a + b) % M) + (a + b)) % M = i.val % M := by
    have hab : a + b = M * ((a + b) / M) + (a + b) % M := (Nat.div_add_mod (a + b) M).symm
    have habm : (a + b) % M < M := Nat.mod_lt _ hM
    have hrewrite : i.val + (M - (a + b) % M) + (a + b) =
        i.val + M * ((a + b) / M + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hrewrite, Nat.add_mul_mod_self_left]
  have hmod_eq : ∀ x y z : ℕ, (x + z) % M = (y + z) % M → x % M = y % M := by
    intro x y z h
    have h1' : (x + z + (M - z % M)) % M = (y + z + (M - z % M)) % M := by
      rw [Nat.add_mod (x + z), h, ← Nat.add_mod (y + z)]
    have hz : z = M * (z / M) + z % M := (Nat.div_add_mod z M).symm
    have hzm : z % M < M := Nat.mod_lt _ hM
    have hx : x + z + (M - z % M) = x + M * (z / M + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hy : y + z + (M - z % M) = y + M * (z / M + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hx, hy, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h1'
    exact h1'
  exact hmod_eq (i.val + (M - a % M) + (M - b % M)) (i.val + (M - (a + b) % M)) (a + b)
    (hL.trans hR.symm)

/-- Rotating `0` or `n - 1` times is the identity on `Fin (n - 1)`. -/
private theorem rotDown_zero {n : ℕ} (hn : 1 < n) (i : Fin (n - 1)) :
    rotDown hn 0 i = i := by
  ext
  simp [rotDown, Nat.mod_eq_of_lt i.isLt]

private theorem rotDown_period {n : ℕ} (hn : 1 < n) (i : Fin (n - 1)) :
    rotDown hn (n - 1) i = i := by
  ext
  simp [rotDown, Nat.mod_eq_of_lt i.isLt]

/-- `rotDown hn i.val i = 0`. -/
private theorem rotDown_self {n : ℕ} (hn : 1 < n) (i : Fin (n - 1)) :
    (rotDown hn i.val i).val = 0 := by
  simp only [rotDown]
  rw [Nat.mod_eq_of_lt i.isLt]
  have h : i.val + (n - 1 - i.val) = n - 1 := by omega
  rw [h, Nat.mod_self]

/-- `rotDown hn i.val j = 0 ↔ j = i`. -/
private theorem rotDown_eq_zero_iff {n : ℕ} (hn : 1 < n) (i j : Fin (n - 1)) :
    (rotDown hn i.val j).val = 0 ↔ j = i := by
  constructor
  · intro h
    have h0 : rotDown hn i.val j = ⟨0, by omega⟩ := Fin.ext h
    have h1 := congrArg (rotDown hn (n - 1 - i.val)) h0
    rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period] at h1
    have h2 : rotDown hn i.val i = ⟨0, by omega⟩ := Fin.ext (rotDown_self hn i)
    have h3 := congrArg (rotDown hn (n - 1 - i.val)) h2
    rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period] at h3
    exact h1.trans h3.symm
  · rintro rfl
    exact rotDown_self hn j

/-- Exact `FinRun` characterization of `List.replicate k 0` (`rotate^k`). -/
theorem yanSevenNBW_finRun_rotate_pow (n : ℕ) (hn : 1 < n) (k : ℕ) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (List.replicate k ⟨0, by decide⟩) p q ↔
      (p = accState hn ∧ q = accState hn) ∨
      ∃ i : Fin (n - 1), p = mainState hn i ∧ q = mainState hn (rotDown hn k i) := by
  induction k generalizing p with
  | zero =>
    simp only [List.replicate_zero, yanSeven_finRun_nil]
    constructor
    · rintro rfl
      rcases fin_eq_accState_or_mainState hn p with rfl | ⟨i, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨i, rfl, by rw [rotDown_zero]⟩
    · rintro (⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · rfl
      · rw [rotDown_zero]
  | succ k ih =>
    rw [List.replicate_succ, yanSeven_finRun_cons]
    constructor
    · rintro ⟨q₁, hstep, hrun⟩
      rw [yanSevenNBW_step_rotate] at hstep
      rw [ih] at hrun
      rcases hstep with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · rcases hrun with ⟨_, rfl⟩ | ⟨j, h1, _⟩
        · left; exact ⟨rfl, rfl⟩
        · exact False.elim (mainState_ne_accState hn j h1.symm)
      · rcases hrun with ⟨h1, _⟩ | ⟨j, h1, rfl⟩
        · exact False.elim (mainState_ne_accState hn _ h1)
        · have hij := mainState_injective hn h1
          subst hij
          right
          refine ⟨i, rfl, ?_⟩
          rw [rotDown_add, Nat.add_comm]
    · rintro (⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact ⟨accState hn, (yanSevenNBW_step_rotate n hn _ _).mpr (Or.inl ⟨rfl, rfl⟩),
          (ih _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · refine ⟨mainState hn (rotDown hn 1 i),
          (yanSevenNBW_step_rotate n hn _ _).mpr (Or.inr ⟨i, rfl, rfl⟩),
          (ih _).mpr (Or.inr ⟨rotDown hn 1 i, rfl, ?_⟩)⟩
        rw [rotDown_add, Nat.add_comm]

/-- A run of `rotate^k` hits `accState` iff it starts (and stays) at `accState`. -/
theorem yanSevenNBW_finRunHit_rotate_pow (n : ℕ) (hn : 1 < n) (k : ℕ) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (List.replicate k ⟨0, by decide⟩) p q ↔
      p = accState hn ∧ q = accState hn := by
  induction k generalizing p with
  | zero =>
    simp only [List.replicate_zero, yanSeven_finRunHit_nil]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨h, h⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [List.replicate_succ, yanSeven_finRunHit_cons]
    constructor
    · rintro ⟨q₁, hstep, ⟨hacc, hrun⟩ | hhit⟩
      · rw [yanSevenNBW_step_rotate] at hstep
        rw [yanSevenNBW_finRun_rotate_pow] at hrun
        rcases hstep with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · rcases hrun with ⟨_, rfl⟩ | ⟨j, hj, _⟩
          · exact ⟨rfl, rfl⟩
          · exact False.elim (mainState_ne_accState hn j hj.symm)
        · exact False.elim (mainState_ne_accState hn i hacc)
      · rw [yanSevenNBW_step_rotate] at hstep
        rw [ih] at hhit
        rcases hstep with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · exact ⟨rfl, hhit.2⟩
        · exact False.elim (mainState_ne_accState hn _ hhit.1)
    · rintro ⟨rfl, rfl⟩
      exact ⟨accState hn, (yanSevenNBW_step_rotate n hn _ _).mpr (Or.inl ⟨rfl, rfl⟩),
        Or.inl ⟨rfl, (yanSevenNBW_finRun_rotate_pow n hn k _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩⟩

/-- Single-state gadget `rotate^i · 0toF · rotate^{n - 1 - i}` over `Fin 7`. -/
def wordSingleToF (n : ℕ) (i : Fin (n - 1)) : List (Fin 7) :=
  List.replicate i.val ⟨0, by decide⟩ ++ [⟨4, by decide⟩] ++
    List.replicate (n - 1 - i.val) ⟨0, by decide⟩

/-- Single-state gadget `rotate^i · Fto0 · rotate^{n - 1 - i}` over `Fin 7`. -/
def wordSingleFromF (n : ℕ) (i : Fin (n - 1)) : List (Fin 7) :=
  List.replicate i.val ⟨0, by decide⟩ ++ [⟨5, by decide⟩] ++
    List.replicate (n - 1 - i.val) ⟨0, by decide⟩

/-- Exact `FinRun` characterization of `wordSingleToF`. -/
theorem yanSevenNBW_finRun_wordSingleToF (n : ℕ) (hn : 1 < n) (i : Fin (n - 1)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordSingleToF n i) p q ↔
      p = q ∨ (p = mainState hn i ∧ q = accState hn) := by
  unfold wordSingleToF
  simp only [yanSeven_finRun_append, yanSevenNBW_finRun_rotate_pow, yanSeven_finRun_singleton]
  have hstep4 : ∀ a b, (yanSevenNBW n hn).step a ⟨4, by decide⟩ b = true ↔
      a = b ∨ (a.val = 0 ∧ b = accState hn) := by
    intro a b
    simp [yanLetter, accState, Fin.ext_iff]
  constructor
  · rintro ⟨q₂, ⟨q₁, h1, h4⟩, h2⟩
    rw [hstep4] at h4
    rcases h1 with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · rcases h4 with rfl | ⟨h0, rfl⟩
      · rcases h2 with ⟨_, rfl⟩ | ⟨k, hk, _⟩
        · left; rfl
        · exact False.elim (mainState_ne_accState hn k hk.symm)
      · have h0' : (accState hn).val = 0 := h0
        simp only [accState] at h0'
        omega
    · rcases h4 with rfl | ⟨h0, rfl⟩
      · rcases h2 with ⟨hacc, _⟩ | ⟨k, hk, rfl⟩
        · exact False.elim (mainState_ne_accState hn _ hacc)
        · have hkj := mainState_injective hn hk
          subst hkj
          left
          rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period]
      · rcases h2 with ⟨_, rfl⟩ | ⟨k, hk, _⟩
        · right
          refine ⟨?_, rfl⟩
          have hji : j = i := (rotDown_eq_zero_iff hn i j).mp (by simpa [mainState] using h0)
          subst hji; rfl
        · exact False.elim (mainState_ne_accState hn k hk.symm)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · rcases fin_eq_accState_or_mainState hn p with rfl | ⟨j, rfl⟩
      · exact ⟨accState hn, ⟨accState hn, Or.inl ⟨rfl, rfl⟩, (hstep4 _ _).mpr (Or.inl rfl)⟩,
          Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨mainState hn (rotDown hn i.val j),
          ⟨mainState hn (rotDown hn i.val j), Or.inr ⟨j, rfl, rfl⟩,
            (hstep4 _ _).mpr (Or.inl rfl)⟩,
          Or.inr ⟨rotDown hn i.val j, rfl, ?_⟩⟩
        rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period]
    · refine ⟨accState hn,
        ⟨mainState hn (rotDown hn i.val i), Or.inr ⟨i, rfl, rfl⟩,
          (hstep4 _ _).mpr (Or.inr ⟨by simpa [mainState] using rotDown_self hn i, rfl⟩)⟩,
        Or.inl ⟨rfl, rfl⟩⟩

/-- Exact `FinRunHit` characterization of `wordSingleToF`: hits `accState` iff `q = accState`
(and `p = accState` or `p = mainState i`). -/
theorem yanSevenNBW_finRunHit_wordSingleToF (n : ℕ) (hn : 1 < n) (i : Fin (n - 1)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordSingleToF n i) p q ↔
      (p = accState hn ∨ p = mainState hn i) ∧ q = accState hn := by
  constructor
  · intro h
    have hrun := h.toFinRun
    rw [yanSevenNBW_finRun_wordSingleToF] at hrun
    rcases hrun with rfl | ⟨rfl, rfl⟩
    · rcases fin_eq_accState_or_mainState hn p with rfl | ⟨j, rfl⟩
      · exact ⟨Or.inl rfl, rfl⟩
      · -- Show a run from `mainState j` to `mainState j` cannot visit `accState`.
        exfalso
        unfold wordSingleToF at h
        simp only [yanSeven_finRunHit_append, yanSeven_finRun_append, yanSevenNBW_finRun_rotate_pow,
          yanSevenNBW_finRunHit_rotate_pow, yanSeven_finRun_singleton,
          yanSeven_finRunHit_singleton] at h
        rcases h with ⟨q₂, ⟨hhit1, hrun2⟩ | ⟨hrun1, hhit2⟩⟩
        · rcases hhit1 with ⟨q₁, ⟨⟨hacc, _⟩, _⟩ | ⟨hrun0, h4, hacc1 | hacc2⟩⟩
          · exact mainState_ne_accState hn j hacc
          · rcases hrun0 with ⟨hacc, _⟩ | ⟨_, _, rfl⟩
            · exact mainState_ne_accState hn j hacc
            · exact mainState_ne_accState hn _ hacc1
          · subst hacc2
            rcases hrun2 with ⟨_, hmj⟩ | ⟨k, hk, _⟩
            · exact mainState_ne_accState hn j hmj
            · exact mainState_ne_accState hn k hk.symm
        · exact mainState_ne_accState hn j hhit2.2
    · exact ⟨Or.inr rfl, rfl⟩
  · rintro ⟨rfl | rfl, rfl⟩
    · exact ((yanSevenNBW_finRun_wordSingleToF n hn i _ _).mpr (Or.inl rfl)).toFinRunHit_of_accept_start
        ((yanSevenNBW_accept_iff n hn _).mpr rfl)
    · unfold wordSingleToF
      rw [yanSeven_finRunHit_append]
      refine ⟨accState hn, Or.inr ⟨?_, (yanSevenNBW_finRunHit_rotate_pow n hn _ _ _).mpr ⟨rfl, rfl⟩⟩⟩
      rw [yanSeven_finRun_append]
      refine ⟨mainState hn (rotDown hn i.val i),
        (yanSevenNBW_finRun_rotate_pow n hn _ _ _).mpr (Or.inr ⟨i, rfl, rfl⟩), ?_⟩
      simp [yanLetter, mainState, accState, rotDown_self]

/-- Exact `FinRun` characterization of `wordSingleFromF`. -/
theorem yanSevenNBW_finRun_wordSingleFromF (n : ℕ) (hn : 1 < n) (i : Fin (n - 1)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordSingleFromF n i) p q ↔
      p = q ∨ (p = accState hn ∧ q = mainState hn i) := by
  unfold wordSingleFromF
  simp only [yanSeven_finRun_append, yanSevenNBW_finRun_rotate_pow, yanSeven_finRun_singleton]
  have hstep5 : ∀ a b, (yanSevenNBW n hn).step a ⟨5, by decide⟩ b = true ↔
      a = b ∨ (a = accState hn ∧ b.val = 0) := by
    intro a b
    simp [yanLetter, accState, Fin.ext_iff]
  constructor
  · rintro ⟨q₂, ⟨q₁, h1, h5⟩, h2⟩
    rw [hstep5] at h5
    rcases h1 with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · rcases h5 with rfl | ⟨_, h0⟩
      · rcases h2 with ⟨_, rfl⟩ | ⟨k, hk, _⟩
        · left; rfl
        · exact False.elim (mainState_ne_accState hn k hk.symm)
      · rcases h2 with ⟨hacc, _⟩ | ⟨k, hk, rfl⟩
        · simp [accState] at hacc; omega
        · right
          refine ⟨rfl, ?_⟩
          have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by simpa [mainState, hk] using h0)
          rw [hk0]
          have hi0 : rotDown hn i.val i = ⟨0, by omega⟩ := Fin.ext (rotDown_self hn i)
          rw [← hi0, rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period]
    · rcases h5 with rfl | ⟨hacc, _⟩
      · rcases h2 with ⟨hacc, _⟩ | ⟨k, hk, rfl⟩
        · exact False.elim (mainState_ne_accState hn _ hacc)
        · have hkj := mainState_injective hn hk
          subst hkj
          left
          rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period]
      · exact False.elim (mainState_ne_accState hn _ hacc)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · rcases fin_eq_accState_or_mainState hn p with rfl | ⟨j, rfl⟩
      · exact ⟨accState hn, ⟨accState hn, Or.inl ⟨rfl, rfl⟩, (hstep5 _ _).mpr (Or.inl rfl)⟩,
          Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨mainState hn (rotDown hn i.val j),
          ⟨mainState hn (rotDown hn i.val j), Or.inr ⟨j, rfl, rfl⟩,
            (hstep5 _ _).mpr (Or.inl rfl)⟩,
          Or.inr ⟨rotDown hn i.val j, rfl, ?_⟩⟩
        rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period]
    · refine ⟨mainState hn (rotDown hn i.val i),
        ⟨accState hn, Or.inl ⟨rfl, rfl⟩,
          (hstep5 _ _).mpr (Or.inr ⟨rfl, by simpa [mainState] using rotDown_self hn i⟩)⟩,
        Or.inr ⟨rotDown hn i.val i, rfl, ?_⟩⟩
      rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period]

/-- Exact `FinRunHit` characterization of `wordSingleFromF`: hits `accState` iff `p = accState`
(and `q = accState` or `q = mainState i`). -/
theorem yanSevenNBW_finRunHit_wordSingleFromF (n : ℕ) (hn : 1 < n) (i : Fin (n - 1)) (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordSingleFromF n i) p q ↔
      p = accState hn ∧ (q = accState hn ∨ q = mainState hn i) := by
  constructor
  · intro h
    have hrun := h.toFinRun
    rw [yanSevenNBW_finRun_wordSingleFromF] at hrun
    rcases hrun with rfl | ⟨rfl, rfl⟩
    · rcases fin_eq_accState_or_mainState hn p with rfl | ⟨j, rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · exfalso
        unfold wordSingleFromF at h
        simp only [yanSeven_finRunHit_append, yanSeven_finRun_append, yanSevenNBW_finRun_rotate_pow,
          yanSevenNBW_finRunHit_rotate_pow, yanSeven_finRun_singleton,
          yanSeven_finRunHit_singleton] at h
        rcases h with ⟨q₂, ⟨hhit1, hrun2⟩ | ⟨_, hhit2⟩⟩
        · rcases hhit1 with ⟨q₁, ⟨⟨hacc, _⟩, _⟩ | ⟨hrun0, _, hacc1 | hacc2⟩⟩
          · exact mainState_ne_accState hn j hacc
          · rcases hrun0 with ⟨hacc, _⟩ | ⟨_, _, rfl⟩
            · exact mainState_ne_accState hn j hacc
            · exact mainState_ne_accState hn _ hacc1
          · subst hacc2
            rcases hrun2 with ⟨_, hmj⟩ | ⟨k, hk, _⟩
            · exact mainState_ne_accState hn j hmj
            · exact mainState_ne_accState hn k hk.symm
        · exact mainState_ne_accState hn j hhit2.2
    · exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ((yanSevenNBW_finRun_wordSingleFromF n hn i _ _).mpr (Or.inl rfl)).toFinRunHit_of_accept_start
        ((yanSevenNBW_accept_iff n hn _).mpr rfl)
    · exact ((yanSevenNBW_finRun_wordSingleFromF n hn i _ _).mpr (Or.inr ⟨rfl, rfl⟩)).toFinRunHit_of_accept_start
        ((yanSevenNBW_accept_iff n hn _).mpr rfl)

/-- Helper: concatenation of `wordSingleToF` over a list `L : List (Fin (n - 1))`. -/
def wordListToF (n : ℕ) : List (Fin (n - 1)) → List (Fin 7)
  | [] => []
  | i :: L => wordSingleToF n i ++ wordListToF n L

/-- Helper: concatenation of `wordSingleFromF` over a list `L : List (Fin (n - 1))`. -/
def wordListFromF (n : ℕ) : List (Fin (n - 1)) → List (Fin 7)
  | [] => []
  | i :: L => wordSingleFromF n i ++ wordListFromF n L

private theorem yanSevenNBW_finRun_wordListToF (n : ℕ) (hn : 1 < n) (L : List (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordListToF n L) p q ↔
      p = q ∨ (∃ i ∈ L, p = mainState hn i ∧ q = accState hn) := by
  induction L generalizing p with
  | nil => simp [wordListToF]
  | cons a L ih =>
    simp only [wordListToF, yanSeven_finRun_append, yanSevenNBW_finRun_wordSingleToF, ih,
      List.mem_cons]
    constructor
    · rintro ⟨q₁, rfl | ⟨rfl, rfl⟩, rfl | ⟨i, hi, h1, rfl⟩⟩
      · left; rfl
      · right; exact ⟨i, Or.inr hi, h1, rfl⟩
      · right; exact ⟨a, Or.inl rfl, rfl, rfl⟩
      · exact False.elim (mainState_ne_accState hn i h1.symm)
    · rintro (rfl | ⟨i, rfl | hi, rfl, rfl⟩)
      · exact ⟨p, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨accState hn, Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨mainState hn i, Or.inl rfl, Or.inr ⟨i, hi, rfl, rfl⟩⟩

private theorem yanSevenNBW_finRunHit_wordListToF (n : ℕ) (hn : 1 < n) (L : List (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordListToF n L) p q ↔
      (p = accState hn ∨ ∃ i ∈ L, p = mainState hn i) ∧ q = accState hn := by
  induction L generalizing p with
  | nil =>
    simp only [wordListToF, yanSeven_finRunHit_nil, List.not_mem_nil, false_and, exists_false,
      or_false]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨h, h⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons a L ih =>
    simp only [wordListToF, yanSeven_finRunHit_append, yanSevenNBW_finRun_wordSingleToF,
      yanSevenNBW_finRunHit_wordSingleToF, yanSevenNBW_finRun_wordListToF, ih, List.mem_cons]
    constructor
    · rintro ⟨q₁, ⟨⟨h1, rfl⟩, h2⟩ | ⟨h1, h2, rfl⟩⟩
      · rcases h2 with rfl | ⟨i, _, hi, _⟩
        · rcases h1 with rfl | rfl
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr ⟨a, Or.inl rfl, rfl⟩, rfl⟩
        · exact False.elim (mainState_ne_accState hn i hi.symm)
      · rcases h1 with rfl | ⟨rfl, rfl⟩
        · rcases h2 with rfl | ⟨i, hi, rfl⟩
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr ⟨i, Or.inr hi, rfl⟩, rfl⟩
        · exact ⟨Or.inr ⟨a, Or.inl rfl, rfl⟩, rfl⟩
    · rintro ⟨rfl | ⟨i, rfl | hi, rfl⟩, rfl⟩
      · exact ⟨accState hn, Or.inl ⟨⟨Or.inl rfl, rfl⟩, Or.inl rfl⟩⟩
      · exact ⟨accState hn, Or.inl ⟨⟨Or.inr rfl, rfl⟩, Or.inl rfl⟩⟩
      · exact ⟨mainState hn i, Or.inr ⟨Or.inl rfl, Or.inr ⟨i, hi, rfl⟩, rfl⟩⟩

private theorem yanSevenNBW_finRun_wordListFromF (n : ℕ) (hn : 1 < n) (L : List (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordListFromF n L) p q ↔
      p = q ∨ (∃ i ∈ L, p = accState hn ∧ q = mainState hn i) := by
  induction L generalizing p with
  | nil => simp [wordListFromF]
  | cons a L ih =>
    simp only [wordListFromF, yanSeven_finRun_append, yanSevenNBW_finRun_wordSingleFromF, ih,
      List.mem_cons]
    constructor
    · rintro ⟨q₁, rfl | ⟨rfl, rfl⟩, rfl | ⟨i, hi, h1, rfl⟩⟩
      · left; rfl
      · right; exact ⟨i, Or.inr hi, h1, rfl⟩
      · right; exact ⟨a, Or.inl rfl, rfl, rfl⟩
      · exact False.elim (mainState_ne_accState hn a h1)
    · rintro (rfl | ⟨i, rfl | hi, rfl, rfl⟩)
      · exact ⟨p, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨mainState hn i, Or.inr ⟨rfl, rfl⟩, Or.inl rfl⟩
      · exact ⟨accState hn, Or.inl rfl, Or.inr ⟨i, hi, rfl, rfl⟩⟩

private theorem yanSevenNBW_finRunHit_wordListFromF (n : ℕ) (hn : 1 < n) (L : List (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordListFromF n L) p q ↔
      p = accState hn ∧ (q = accState hn ∨ ∃ i ∈ L, q = mainState hn i) := by
  induction L generalizing p with
  | nil =>
    simp only [wordListFromF, yanSeven_finRunHit_nil, List.not_mem_nil, false_and, exists_false,
      or_false]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨h, h⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | cons a L ih =>
    simp only [wordListFromF, yanSeven_finRunHit_append, yanSevenNBW_finRun_wordSingleFromF,
      yanSevenNBW_finRunHit_wordSingleFromF, yanSevenNBW_finRun_wordListFromF, ih, List.mem_cons]
    constructor
    · rintro ⟨q₁, ⟨⟨rfl, rfl | rfl⟩, h2⟩ | ⟨h1, rfl, h2⟩⟩
      · rcases h2 with rfl | ⟨i, hi, _, rfl⟩
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr ⟨i, Or.inr hi, rfl⟩⟩
      · rcases h2 with rfl | ⟨i, _, hi, _⟩
        · exact ⟨rfl, Or.inr ⟨a, Or.inl rfl, rfl⟩⟩
        · exact False.elim (mainState_ne_accState hn a hi)
      · rcases h1 with rfl | ⟨_, hacc⟩
        · rcases h2 with rfl | ⟨i, hi, rfl⟩
          · exact ⟨rfl, Or.inl rfl⟩
          · exact ⟨rfl, Or.inr ⟨i, Or.inr hi, rfl⟩⟩
        · exact False.elim (mainState_ne_accState hn a hacc.symm)
    · rintro ⟨rfl, rfl | ⟨i, rfl | hi, rfl⟩⟩
      · exact ⟨accState hn, Or.inl ⟨⟨rfl, Or.inl rfl⟩, Or.inl rfl⟩⟩
      · exact ⟨mainState hn i, Or.inl ⟨⟨rfl, Or.inr rfl⟩, Or.inl rfl⟩⟩
      · exact ⟨accState hn, Or.inr ⟨Or.inl rfl, rfl, Or.inr ⟨i, hi, rfl⟩⟩⟩

/-- Seven-letter word realizing Yan's `TtoF(T)` transition relation for `T : Finset (Fin (n - 1))`. -/
noncomputable def wordTtoF (n : ℕ) (T : Finset (Fin (n - 1))) : List (Fin 7) :=
  [⟨6, by decide⟩] ++ wordListToF n T.toList

/-- Seven-letter word realizing Yan's `FtoT(T)` transition relation for `T : Finset (Fin (n - 1))`. -/
noncomputable def wordFtoT (n : ℕ) (T : Finset (Fin (n - 1))) : List (Fin 7) :=
  wordListFromF n T.toList ++ [⟨6, by decide⟩]

/-- Exact `FinRun` behavior of `wordTtoF n T` on `yanSevenNBW n hn`. -/
theorem yanSevenNBW_finRun_wordTtoF (n : ℕ) (hn : 1 < n) (T : Finset (Fin (n - 1))) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordTtoF n T) p q ↔
      (∃ i : Fin (n - 1), p = mainState hn i ∧ q = mainState hn i) ∨
      (∃ i ∈ T, p = mainState hn i ∧ q = accState hn) := by
  unfold wordTtoF
  rw [yanSeven_finRun_append]
  simp only [yanSeven_finRun_singleton, yanSevenNBW_finRun_wordListToF]
  have h6 : ∀ a b, (yanSevenNBW n hn).step a ⟨6, by decide⟩ b = true ↔
      ∃ i : Fin (n - 1), a = mainState hn i ∧ b = mainState hn i := by
    intro a b
    simp only [yanLetter, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hlt⟩
      exact ⟨⟨a.val, hlt⟩, rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨rfl, i.isLt⟩
  simp only [h6, Finset.mem_toList]
  constructor
  · rintro ⟨q₁, ⟨i, rfl, rfl⟩, rfl | ⟨j, hj, hmj, rfl⟩⟩
    · left; exact ⟨i, rfl, rfl⟩
    · have hij := mainState_injective hn hmj
      subst hij
      right; exact ⟨i, hj, rfl, rfl⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact ⟨mainState hn i, ⟨i, rfl, rfl⟩, Or.inl rfl⟩
    · exact ⟨mainState hn i, ⟨i, rfl, rfl⟩, Or.inr ⟨i, hi, rfl, rfl⟩⟩

/-- Exact `FinRunHit` behavior of `wordTtoF n T` on `yanSevenNBW n hn`. -/
theorem yanSevenNBW_finRunHit_wordTtoF (n : ℕ) (hn : 1 < n) (T : Finset (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordTtoF n T) p q ↔
      ∃ i ∈ T, p = mainState hn i ∧ q = accState hn := by
  unfold wordTtoF
  rw [yanSeven_finRunHit_append]
  simp only [yanSeven_finRun_singleton, yanSeven_finRunHit_singleton,
    yanSevenNBW_finRun_wordListToF, yanSevenNBW_finRunHit_wordListToF]
  have h6 : ∀ a b, (yanSevenNBW n hn).step a ⟨6, by decide⟩ b = true ↔
      ∃ i : Fin (n - 1), a = mainState hn i ∧ b = mainState hn i := by
    intro a b
    simp only [yanLetter, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hlt⟩; exact ⟨⟨a.val, hlt⟩, rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩; exact ⟨rfl, i.isLt⟩
  simp only [h6, Finset.mem_toList]
  constructor
  · rintro ⟨q₁, ⟨⟨⟨i, rfl, rfl⟩, hacc | hacc⟩, _⟩ | ⟨⟨i, rfl, rfl⟩, hacc | ⟨j, hj, hmj⟩, rfl⟩⟩
    · exact False.elim (mainState_ne_accState hn i hacc)
    · exact False.elim (mainState_ne_accState hn i hacc)
    · exact False.elim (mainState_ne_accState hn i hacc)
    · have hij := mainState_injective hn hmj
      subst hij
      exact ⟨i, hj, rfl, rfl⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨mainState hn i, Or.inr ⟨⟨i, rfl, rfl⟩, Or.inr ⟨i, hi, rfl⟩, rfl⟩⟩

/-- Exact `FinRun` behavior of `wordFtoT n T` on `yanSevenNBW n hn`. -/
theorem yanSevenNBW_finRun_wordFtoT (n : ℕ) (hn : 1 < n) (T : Finset (Fin (n - 1))) (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordFtoT n T) p q ↔
      (∃ i : Fin (n - 1), p = mainState hn i ∧ q = mainState hn i) ∨
      (∃ i ∈ T, p = accState hn ∧ q = mainState hn i) := by
  unfold wordFtoT
  rw [yanSeven_finRun_append]
  simp only [yanSeven_finRun_singleton, yanSevenNBW_finRun_wordListFromF]
  have h6 : ∀ a b, (yanSevenNBW n hn).step a ⟨6, by decide⟩ b = true ↔
      ∃ i : Fin (n - 1), a = mainState hn i ∧ b = mainState hn i := by
    intro a b
    simp only [yanLetter, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hlt⟩; exact ⟨⟨a.val, hlt⟩, rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩; exact ⟨rfl, i.isLt⟩
  simp only [h6, Finset.mem_toList]
  constructor
  · rintro ⟨q₁, rfl | ⟨i, hi, rfl, rfl⟩, ⟨j, hmj, rfl⟩⟩
    · left; exact ⟨j, hmj, rfl⟩
    · have hij := mainState_injective hn hmj
      subst hij
      right; exact ⟨i, hi, rfl, rfl⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact ⟨mainState hn i, Or.inl rfl, ⟨i, rfl, rfl⟩⟩
    · exact ⟨mainState hn i, Or.inr ⟨i, hi, rfl, rfl⟩, ⟨i, rfl, rfl⟩⟩

/-- Exact `FinRunHit` behavior of `wordFtoT n T` on `yanSevenNBW n hn`. -/
theorem yanSevenNBW_finRunHit_wordFtoT (n : ℕ) (hn : 1 < n) (T : Finset (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordFtoT n T) p q ↔
      ∃ i ∈ T, p = accState hn ∧ q = mainState hn i := by
  unfold wordFtoT
  rw [yanSeven_finRunHit_append]
  simp only [yanSeven_finRun_singleton, yanSeven_finRunHit_singleton,
    yanSevenNBW_finRun_wordListFromF, yanSevenNBW_finRunHit_wordListFromF]
  have h6 : ∀ a b, (yanSevenNBW n hn).step a ⟨6, by decide⟩ b = true ↔
      ∃ i : Fin (n - 1), a = mainState hn i ∧ b = mainState hn i := by
    intro a b
    simp only [yanLetter, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hlt⟩; exact ⟨⟨a.val, hlt⟩, rfl, rfl⟩
    · rintro ⟨i, rfl, rfl⟩; exact ⟨rfl, i.isLt⟩
  simp only [h6, Finset.mem_toList]
  constructor
  · rintro ⟨q₁, ⟨⟨rfl, rfl | ⟨i, hi, rfl⟩⟩, ⟨j, hmj, rfl⟩⟩ | ⟨_, ⟨j, rfl, rfl⟩, hacc | hacc⟩⟩
    · exact False.elim (mainState_ne_accState hn j hmj.symm)
    · have hij := mainState_injective hn hmj
      subst hij
      exact ⟨i, hi, rfl, rfl⟩
    · exact False.elim (mainState_ne_accState hn j hacc)
    · exact False.elim (mainState_ne_accState hn j hacc)
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨mainState hn i, Or.inl ⟨⟨rfl, Or.inr ⟨i, hi, rfl⟩⟩, ⟨i, rfl, rfl⟩⟩⟩

/-- Two-step drop gadget `wordTtoF n T₁ ++ wordFtoT n T₂` realizing Yan's `d(h, r, r')`:
stays on the diagonal without visiting `s_f`, and transitions `p ∈ T₁ → q ∈ T₂` via `s_f`. -/
noncomputable def wordDrop (n : ℕ) (T₁ T₂ : Finset (Fin (n - 1))) : List (Fin 7) :=
  wordTtoF n T₁ ++ wordFtoT n T₂

/-- Exact `FinRun` behavior of `wordDrop n T₁ T₂`. -/
theorem yanSevenNBW_finRun_wordDrop (n : ℕ) (hn : 1 < n) (T₁ T₂ : Finset (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRun (wordDrop n T₁ T₂) p q ↔
      (∃ i : Fin (n - 1), p = mainState hn i ∧ q = mainState hn i) ∨
      (∃ i ∈ T₁, ∃ j ∈ T₂, p = mainState hn i ∧ q = mainState hn j) := by
  unfold wordDrop
  rw [yanSeven_finRun_append]
  simp only [yanSevenNBW_finRun_wordTtoF, yanSevenNBW_finRun_wordFtoT]
  constructor
  · rintro ⟨q₁, ⟨i, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩, ⟨j, hmj, rfl⟩ | ⟨j, hj, hacc, rfl⟩⟩
    · have hij := mainState_injective hn hmj; subst hij
      left; exact ⟨i, rfl, rfl⟩
    · exact False.elim (mainState_ne_accState hn i hacc)
    · exact False.elim (mainState_ne_accState hn j hmj.symm)
    · right; exact ⟨i, hi, j, hj, rfl, rfl⟩
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩)
    · exact ⟨mainState hn i, Or.inl ⟨i, rfl, rfl⟩, Or.inl ⟨i, rfl, rfl⟩⟩
    · exact ⟨accState hn, Or.inr ⟨i, hi, rfl, rfl⟩, Or.inr ⟨j, hj, rfl, rfl⟩⟩

/-- Exact `FinRunHit` behavior of `wordDrop n T₁ T₂`. -/
theorem yanSevenNBW_finRunHit_wordDrop (n : ℕ) (hn : 1 < n) (T₁ T₂ : Finset (Fin (n - 1)))
    (p q : Fin n) :
    (yanSevenNBW n hn).FinRunHit (wordDrop n T₁ T₂) p q ↔
      ∃ i ∈ T₁, ∃ j ∈ T₂, p = mainState hn i ∧ q = mainState hn j := by
  unfold wordDrop
  rw [yanSeven_finRunHit_append]
  simp only [yanSevenNBW_finRun_wordTtoF, yanSevenNBW_finRunHit_wordTtoF,
    yanSevenNBW_finRun_wordFtoT, yanSevenNBW_finRunHit_wordFtoT]
  constructor
  · rintro ⟨q₁, ⟨⟨i, hi, rfl, rfl⟩, ⟨j, hmj, rfl⟩ | ⟨j, hj, _, rfl⟩⟩ |
      ⟨⟨i, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩, ⟨j, hj, hacc, rfl⟩⟩⟩
    · exact False.elim (mainState_ne_accState hn j hmj.symm)
    · exact ⟨i, hi, j, hj, rfl, rfl⟩
    · exact False.elim (mainState_ne_accState hn i hacc)
    · exact ⟨i, hi, j, hj, rfl, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩
    exact ⟨accState hn, Or.inl ⟨⟨i, hi, rfl, rfl⟩, Or.inr ⟨j, hj, rfl, rfl⟩⟩⟩

/-! ## Section 6: Exact `Fin 7` Substitution for Disjoint-Block Relations `c(f, g)` -/

/-- A word over `Fin 7` is *main-safe* if it avoids letters `4` (`0toF`) and `5` (`Fto0`). -/
def IsMainSafe (w : List (Fin 7)) : Prop :=
  ∀ a ∈ w, a ≠ ⟨4, by decide⟩ ∧ a ≠ ⟨5, by decide⟩

/-- Main-safe words are closed under concatenation. -/
theorem IsMainSafe.append {u v : List (Fin 7)} (hu : IsMainSafe u) (hv : IsMainSafe v) :
    IsMainSafe (u ++ v) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hu a h
  · exact hv a h

/-- No single main-safe letter can transition from a main state into `accState`. -/
private theorem yanSevenNBW_step_mainSafe_no_enter (n : ℕ) (hn : 1 < n) {a : Fin 7}
    (ha : a ≠ ⟨4, by decide⟩ ∧ a ≠ ⟨5, by decide⟩) {p q : Fin n}
    (hp : p ≠ accState hn) (hstep : (yanSevenNBW n hn).step p a q = true) :
    q ≠ accState hn := by
  intro hq
  subst hq
  fin_cases a
  · rw [yanSevenNBW_step_rotate] at hstep
    rcases hstep with ⟨h1, _⟩ | ⟨i, _, h2⟩
    · exact hp h1
    · exact mainState_ne_accState hn _ h2.symm
  · simp [yanLetter] at hstep
    exact hp hstep.1
  · simp [yanLetter, accState] at hstep
  · simp [yanLetter, accState] at hstep
  · exact ha.1 rfl
  · exact ha.2 rfl
  · have hstep' : p = accState hn ∧ p.val < n - 1 := of_decide_eq_true hstep
    exact hp hstep'.1

/-- Any finite run starting at a main state over a main-safe word stays strictly inside main states
and never visits `accState`. -/
theorem yanSevenNBW_mainSafe_no_hit (n : ℕ) (hn : 1 < n) {w : List (Fin 7)} (hw : IsMainSafe w)
    {p q : Fin n} (hp : p ≠ accState hn) :
    ¬ (yanSevenNBW n hn).FinRunHit w p q := by
  induction w generalizing p with
  | nil =>
    rw [yanSeven_finRunHit_nil]
    rintro ⟨_, hacc⟩
    exact hp hacc
  | cons a u ih =>
    rintro ⟨q₁, hstep, ⟨hacc, _⟩ | hhit⟩
    · exact hp ((yanSevenNBW_accept_iff n hn p).mp hacc)
    · have hq₁ : q₁ ≠ accState hn :=
        yanSevenNBW_step_mainSafe_no_enter n hn (hw a (List.mem_cons_self)) hp hstep
      exact ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) hq₁ hhit

/-- Prepending `clearF` (`⟨6, _⟩`) to a main-safe word kills `accState` at both endpoints and
forbids any accepting visit. -/
theorem yanSevenNBW_clearF_mainSafe_no_acc (n : ℕ) (hn : 1 < n) {w : List (Fin 7)}
    (hw : IsMainSafe w) (p q : Fin n) :
    ((yanSevenNBW n hn).FinRun (⟨6, by decide⟩ :: w) p q →
      p ≠ accState hn ∧ q ≠ accState hn) ∧
    ¬ (yanSevenNBW n hn).FinRunHit (⟨6, by decide⟩ :: w) p q := by
  have hstep6 : ∀ a b, (yanSevenNBW n hn).step a ⟨6, by decide⟩ b = true →
      a = b ∧ a ≠ accState hn := by
    intro a b h
    simp only [yanLetter, decide_eq_true_eq] at h
    refine ⟨h.1, ?_⟩
    intro heq
    have := congrArg Fin.val heq
    simp [accState] at this
    omega
  constructor
  · rintro ⟨q₁, h6, hrun⟩
    obtain ⟨rfl, hp⟩ := hstep6 p q₁ h6
    refine ⟨hp, ?_⟩
    clear h6
    induction w generalizing p with
    | nil => exact hrun ▸ hp
    | cons a u ih =>
      obtain ⟨q₂, hst, hr⟩ := hrun
      have hq₂ := yanSevenNBW_step_mainSafe_no_enter n hn (hw a List.mem_cons_self) hp hst
      exact ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) q₂ hq₂ hr
  · rintro ⟨q₁, h6, ⟨hacc, _⟩ | hhit⟩
    · obtain ⟨_, hp⟩ := hstep6 p q₁ h6
      exact hp ((yanSevenNBW_accept_iff n hn p).mp hacc)
    · obtain ⟨rfl, hp⟩ := hstep6 p q₁ h6
      exact yanSevenNBW_mainSafe_no_hit n hn hw hp hhit

/-- Column reachability map of a word `w` on the `n - 1` main states:
`colSet n hn w j` is the set of main states `i` that can reach `j` along `w`. -/
def colSet (n : ℕ) (hn : 1 < n) (w : List (Fin 7)) (j : Fin (n - 1)) : Set (Fin (n - 1)) :=
  { i | (yanSevenNBW n hn).FinRun w (mainState hn i) (mainState hn j) }

/-- Concatenating a main-safe word `u` updates `colSet` purely via `u`'s main-state relation. -/
theorem colSet_append_mainSafe (n : ℕ) (hn : 1 < n) (w u : List (Fin 7)) (hu : IsMainSafe u)
    (j : Fin (n - 1)) :
    colSet n hn (w ++ u) j =
      { i | ∃ k : Fin (n - 1), i ∈ colSet n hn w k ∧
        (yanSevenNBW n hn).FinRun u (mainState hn k) (mainState hn j) } := by
  ext i
  simp only [colSet, Set.mem_ofPred_eq, yanSeven_finRun_append]
  constructor
  · rintro ⟨q₁, h1, h2⟩
    rcases fin_eq_accState_or_mainState hn q₁ with rfl | ⟨k, rfl⟩
    · -- A main-safe word cannot leave `accState` to a main state!
      exfalso
      have hstay : ∀ (v : List (Fin 7)), IsMainSafe v → ∀ q,
          (yanSevenNBW n hn).FinRun v (accState hn) q → q = accState hn := by
        intro v hv
        induction v with
        | nil => intro q h; exact h.symm
        | cons a v ihv =>
          rintro q ⟨q₂, hst, hr⟩
          have hq₂ : q₂ = accState hn := by
            have ha := hv a List.mem_cons_self
            fin_cases a
            · rw [yanSevenNBW_step_rotate] at hst
              rcases hst with ⟨_, h⟩ | ⟨k, hk, _⟩
              · exact h
              · exact False.elim (mainState_ne_accState hn k hk.symm)
            · simp [yanLetter] at hst
              exact hst.1.symm
            · simp [yanLetter, accState] at hst
            · simp [yanLetter, accState] at hst
            · exact False.elim (ha.1 rfl)
            · exact False.elim (ha.2 rfl)
            · simp [yanLetter, accState] at hst
          subst hq₂
          exact ihv (fun b hb => hv b (List.mem_cons_of_mem a hb)) q hr
      exact mainState_ne_accState hn j (hstay u hu _ h2)
    · exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨mainState hn k, h1, h2⟩

/-- `colSet` of `[clearF]` is the singleton identity map `j ↦ {j}`. -/
theorem colSet_clearF (n : ℕ) (hn : 1 < n) (j : Fin (n - 1)) :
    colSet n hn [⟨6, by decide⟩] j = {j} := by
  ext i
  simp only [colSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, yanSeven_finRun_singleton,
    yanLetter, decide_eq_true_eq, mainState, Fin.ext_iff]
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, i.isLt⟩

/-- Adjacent transposition word `rotate^i · swap01 · rotate^{n - 1 - i}` for `n > 2`. -/
def wordSwapAdj (n : ℕ) (i : Fin (n - 1)) : List (Fin 7) :=
  List.replicate i.val ⟨0, by decide⟩ ++ [⟨2, by decide⟩] ++
    List.replicate (n - 1 - i.val) ⟨0, by decide⟩

private theorem isMainSafe_replicate_rotate (k : ℕ) :
    IsMainSafe (List.replicate k ⟨0, by decide⟩) := by
  intro a ha
  rw [List.mem_replicate] at ha
  rcases ha with ⟨_, rfl⟩
  decide

private theorem isMainSafe_wordSwapAdj (n : ℕ) (i : Fin (n - 1)) :
    IsMainSafe (wordSwapAdj n i) := by
  unfold wordSwapAdj
  refine (IsMainSafe.append (isMainSafe_replicate_rotate _) ?_).append
    (isMainSafe_replicate_rotate _)
  intro a ha
  simp only [List.mem_singleton] at ha
  subst ha; decide

/-- Effect of `wordSwapAdj n i` (for `i.val + 1 < n - 1`) on main states: swaps `i` and `i + 1`. -/
private theorem finRun_wordSwapAdj (n : ℕ) (hn : 2 < n) (i : Fin (n - 1))
    (hi : i.val + 1 < n - 1) (p q : Fin (n - 1)) :
    (yanSevenNBW n (Nat.lt_trans (by decide) hn)).FinRun (wordSwapAdj n i)
        (mainState (Nat.lt_trans (by decide) hn) p)
        (mainState (Nat.lt_trans (by decide) hn) q) ↔
      q = Equiv.swap i ⟨i.val + 1, hi⟩ p := by
  have hn1 : 1 < n := Nat.lt_trans (by decide) hn
  have hne2 : n ≠ 2 := by omega
  unfold wordSwapAdj
  simp only [yanSeven_finRun_append, yanSevenNBW_finRun_rotate_pow, yanSeven_finRun_singleton]
  have hstep2 : ∀ a b : Fin (n - 1),
      (yanSevenNBW n hn1).step (mainState hn1 a) ⟨2, by decide⟩ (mainState hn1 b) = true ↔
        b = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ a := by
    intro a b
    dsimp only [yanLetter, mainState]
    have ha : ¬ (a.val = n - 1 ∨ b.val = n - 1) := by omega
    simp only [ha, hne2, ↓reduceIte]
    by_cases ha0 : a.val = 0
    · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha', Equiv.swap_apply_left]
      simp [Fin.ext_iff]
    · by_cases ha1 : a.val = 1
      · have ha' : a = ⟨1, by omega⟩ := Fin.ext ha1
        rw [ha', Equiv.swap_apply_right]
        simp [Fin.ext_iff]
      · simp only [ha0, ha1, ↓reduceIte, decide_eq_true_eq, Fin.ext_iff]
        have hne0 : a ≠ ⟨0, by omega⟩ := fun h => ha0 (congrArg Fin.val h)
        have hne1 : a ≠ ⟨1, by omega⟩ := fun h => ha1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, eq_comm]
  -- Simplify the middle step cleanly.
  have hrot_i : rotDown hn1 i.val i = ⟨0, by omega⟩ := Fin.ext (rotDown_self hn1 i)
  have hrot_i1 : rotDown hn1 i.val ⟨i.val + 1, hi⟩ = ⟨1, by omega⟩ := by
    ext
    simp only [rotDown]
    rw [Nat.mod_eq_of_lt i.isLt]
    have hsum : i.val + 1 + (n - 1 - i.val) = 1 + (n - 1) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hrot_back : ∀ x : Fin (n - 1),
      rotDown hn1 (n - 1 - i.val) (rotDown hn1 i.val x) = x := by
    intro x
    rw [rotDown_add, show i.val + (n - 1 - i.val) = n - 1 by omega, rotDown_period]
  constructor
  · rintro ⟨q₂, ⟨q₁, h1, h2⟩, h3⟩
    rcases h1 with ⟨hacc, _⟩ | ⟨p', hp', rfl⟩
    · exact False.elim (mainState_ne_accState hn1 p hacc)
    · have hp_eq := mainState_injective hn1 hp'; subst hp_eq
      rcases h3 with ⟨_, hacc⟩ | ⟨k, hk, hq⟩
      · exact False.elim (mainState_ne_accState hn1 q hacc)
      · subst hk
        have hq_eq := mainState_injective hn1 hq; subst hq_eq
        have hk_eq := (hstep2 _ _).mp h2
        rw [hk_eq]
        by_cases hpi : p = i
        · subst hpi; rw [hrot_i, Equiv.swap_apply_left, Equiv.swap_apply_left, ← hrot_i1, hrot_back]
        · by_cases hpi1 : p = ⟨i.val + 1, hi⟩
          · subst hpi1; rw [hrot_i1, Equiv.swap_apply_right, Equiv.swap_apply_right, ← hrot_i, hrot_back]
          · have hne0 : rotDown hn1 i.val p ≠ ⟨0, by omega⟩ := by
              intro h; exact hpi ((rotDown_eq_zero_iff hn1 i p).mp (congrArg Fin.val h))
            have hne1 : rotDown hn1 i.val p ≠ ⟨1, by omega⟩ := by
              intro h
              have hback := congrArg (rotDown hn1 (n - 1 - i.val)) (h.trans hrot_i1.symm)
              rw [hrot_back, hrot_back] at hback
              exact hpi1 hback
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.swap_apply_of_ne_of_ne hpi hpi1, hrot_back]
  · intro hq
    subst hq
    let mid := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ (rotDown hn1 i.val p)
    refine ⟨mainState hn1 mid,
      ⟨mainState hn1 (rotDown hn1 i.val p), Or.inr ⟨p, rfl, rfl⟩, (hstep2 _ _).mpr rfl⟩,
      Or.inr ⟨mid, rfl, ?_⟩⟩
    congr 1
    dsimp only [mid]
    by_cases hpi : p = i
    · subst hpi; rw [hrot_i, Equiv.swap_apply_left, Equiv.swap_apply_left, ← hrot_i1, hrot_back]
    · by_cases hpi1 : p = ⟨i.val + 1, hi⟩
      · subst hpi1; rw [hrot_i1, Equiv.swap_apply_right, Equiv.swap_apply_right, ← hrot_i, hrot_back]
      · have hne0 : rotDown hn1 i.val p ≠ ⟨0, by omega⟩ := by
          intro h; exact hpi ((rotDown_eq_zero_iff hn1 i p).mp (congrArg Fin.val h))
        have hne1 : rotDown hn1 i.val p ≠ ⟨1, by omega⟩ := by
          intro h
          have hback := congrArg (rotDown hn1 (n - 1 - i.val)) (h.trans hrot_i1.symm)
          rw [hrot_back, hrot_back] at hback
          exact hpi1 hback
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.swap_apply_of_ne_of_ne hpi hpi1, hrot_back]

/-- Existence of a main-safe word over `Fin 7` realizing any transposition `Equiv.swap a b` on
`Fin (n - 1)` (for `n > 2`). -/
theorem exists_word_swap (n : ℕ) (hn : 2 < n) (a b : Fin (n - 1)) :
    ∃ w : List (Fin 7), IsMainSafe w ∧
      ∀ p q : Fin (n - 1),
        (yanSevenNBW n (Nat.lt_trans (by decide) hn)).FinRun w
          (mainState (Nat.lt_trans (by decide) hn) p)
          (mainState (Nat.lt_trans (by decide) hn) q) ↔ q = Equiv.swap a b p := by
  have hn1 : 1 < n := Nat.lt_trans (by decide) hn
  suffices hlt : ∀ d : ℕ, ∀ (a b : Fin (n - 1)), a.val + d = b.val →
      ∃ w : List (Fin 7), IsMainSafe w ∧
        ∀ p q : Fin (n - 1),
          (yanSevenNBW n hn1).FinRun w (mainState hn1 p) (mainState hn1 q) ↔
            q = Equiv.swap a b p by
    rcases le_total a.val b.val with hab | hba
    · exact hlt (b.val - a.val) a b (by omega)
    · obtain ⟨w, hw, hspec⟩ := hlt (a.val - b.val) b a (by omega)
      refine ⟨w, hw, fun p q => ?_⟩
      rw [hspec p q, Equiv.swap_comm]
  intro d
  induction d with
  | zero =>
    intro a b hab
    have heq : a = b := Fin.ext (by omega)
    subst heq
    refine ⟨[], fun _ h => by simp at h, fun p q => ?_⟩
    simp [(mainState_injective hn1).eq_iff, eq_comm]
  | succ d ih =>
    intro a b hab
    cases d with
    | zero =>
      have hi : a.val + 1 < n - 1 := by omega
      have hb : b = ⟨a.val + 1, hi⟩ := Fin.ext (by dsimp; omega)
      subst hb
      exact ⟨wordSwapAdj n a, isMainSafe_wordSwapAdj n a, finRun_wordSwapAdj n hn a hi⟩
    | succ d' =>
      have hi : a.val + 1 < n - 1 := by omega
      let a' : Fin (n - 1) := ⟨a.val + 1, hi⟩
      obtain ⟨w₁, hw₁, hspec₁⟩ := ih a' b (by simp [a']; omega)
      let wAdj := wordSwapAdj n a
      have hwAdj := isMainSafe_wordSwapAdj n a
      refine ⟨wAdj ++ w₁ ++ wAdj, (hwAdj.append hw₁).append hwAdj, fun p q => ?_⟩
      have hconj : Equiv.swap a b p =
          Equiv.swap a a' (Equiv.swap a' b (Equiv.swap a a' p)) := by
        have hne_ab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
        have hne_aa' : a ≠ a' := by intro h; have := congrArg Fin.val h; simp [a'] at this
        have hne_a'b : a' ≠ b := by intro h; have := congrArg Fin.val h; simp [a'] at this; omega
        by_cases hpa : p = a
        · subst hpa
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_a'b.symm]
        · by_cases hpb : p = b
          · subst hpb
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_a'b.symm,
              Equiv.swap_apply_right, Equiv.swap_apply_right]
          · by_cases hpa' : p = a'
            · subst hpa'
              rw [Equiv.swap_apply_of_ne_of_ne hne_aa'.symm hne_a'b, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne_aa' hne_ab, Equiv.swap_apply_left]
            · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_of_ne_of_ne hpa hpa',
                Equiv.swap_apply_of_ne_of_ne hpa' hpb, Equiv.swap_apply_of_ne_of_ne hpa hpa']
      rw [hconj]
      simp only [yanSeven_finRun_append]
      -- Main-safe words map main states only to main states.
      have hms : ∀ (u : List (Fin 7)), IsMainSafe u → ∀ (x : Fin (n - 1)) (y : Fin n),
          (yanSevenNBW n hn1).FinRun u (mainState hn1 x) y → ∃ y' : Fin (n - 1), y = mainState hn1 y' := by
        intro u hu x y hr
        rcases fin_eq_accState_or_mainState hn1 y with rfl | ⟨y', rfl⟩
        · exfalso
          have hhit : (yanSevenNBW n hn1).FinRunHit u (mainState hn1 x) (accState hn1) := by
            -- Reversing: any FinRun ending at accState is a FinRunHit.
            clear hconj
            induction u generalizing x with
            | nil => exact False.elim (mainState_ne_accState hn1 x hr)
            | cons c u' ihu =>
              obtain ⟨q₁, hst, hru⟩ := hr
              have hq₁ := yanSevenNBW_step_mainSafe_no_enter n hn1 (hu c List.mem_cons_self)
                (mainState_ne_accState hn1 x) hst
              rcases fin_eq_accState_or_mainState hn1 q₁ with hacc | ⟨x₁, rfl⟩
              · exact False.elim (hq₁ hacc)
              · exact ⟨mainState hn1 x₁, hst, Or.inr (ihu (fun c' hc' => hu c' (List.mem_cons_of_mem c hc')) x₁ hru)⟩
          exact yanSevenNBW_mainSafe_no_hit n hn1 hu (mainState_ne_accState hn1 x) hhit
        · exact ⟨y', rfl⟩
      constructor
      · rintro ⟨q₂, ⟨q₁, h1, h2⟩, h3⟩
        obtain ⟨k₁, rfl⟩ := hms wAdj hwAdj p q₁ h1
        obtain ⟨k₂, rfl⟩ := hms w₁ hw₁ k₁ q₂ h2
        have hk₁ := (finRun_wordSwapAdj n hn a hi p k₁).mp h1
        have hk₂ := (hspec₁ k₁ k₂).mp h2
        have hq := (finRun_wordSwapAdj n hn a hi k₂ q).mp h3
        rw [hq, hk₂, hk₁]
      · intro hq
        refine ⟨mainState hn1 (Equiv.swap a' b (Equiv.swap a a' p)),
          ⟨mainState hn1 (Equiv.swap a a' p),
            (finRun_wordSwapAdj n hn a hi _ _).mpr rfl,
            (hspec₁ _ _).mpr rfl⟩,
          (finRun_wordSwapAdj n hn a hi _ _).mpr hq⟩

/-- Existence of a main-safe word over `Fin 7` realizing any permutation `π : Equiv.Perm (Fin (n - 1))`
on the `n - 1` main states (for `n > 1`). -/
theorem exists_word_perm (n : ℕ) (hn : 1 < n) (π : Equiv.Perm (Fin (n - 1))) :
    ∃ w : List (Fin 7), IsMainSafe w ∧
      ∀ p q : Fin (n - 1),
        (yanSevenNBW n hn).FinRun w (mainState hn p) (mainState hn q) ↔ q = π p := by
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨[], fun _ h => by simp at h, fun p q => ?_⟩
    have hp : p = ⟨0, by decide⟩ := Fin.ext (by omega)
    have hq : q = ⟨0, by decide⟩ := Fin.ext (by omega)
    have hπ : π p = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [yanSeven_finRun_nil, hπ, hp, hq]
    simp
  · have hn3 : 2 < n := by omega
    induction π using Equiv.Perm.swap_induction_on with
    | one =>
      refine ⟨[], fun _ h => by simp at h, fun p q => ?_⟩
      simp [(mainState_injective hn).eq_iff, eq_comm]
    | swap_mul f x y hxy ih =>
      obtain ⟨wf, hwf, hsf⟩ := ih
      obtain ⟨ws, hws, hss⟩ := exists_word_swap n hn3 x y
      refine ⟨wf ++ ws, hwf.append hws, fun p q => ?_⟩
      rw [yanSeven_finRun_append]
      constructor
      · rintro ⟨q₁, h1, h2⟩
        rcases fin_eq_accState_or_mainState hn q₁ with rfl | ⟨k, rfl⟩
        · exfalso
          have hstay : ∀ (v : List (Fin 7)), IsMainSafe v → ∀ r,
              (yanSevenNBW n hn).FinRun v (accState hn) r → r = accState hn := by
            intro v hv
            induction v with
            | nil => intro r h; exact h.symm
            | cons a v ihv =>
              rintro r ⟨q₂, hst, hr⟩
              have hq₂ : q₂ = accState hn := by
                have ha := hv a List.mem_cons_self
                fin_cases a
                · rw [yanSevenNBW_step_rotate] at hst
                  rcases hst with ⟨_, h⟩ | ⟨k, hk, _⟩
                  · exact h
                  · exact False.elim (mainState_ne_accState hn k hk.symm)
                · simp [yanLetter] at hst
                  exact hst.1.symm
                · simp [yanLetter, accState] at hst
                · simp [yanLetter, accState] at hst
                · exact False.elim (ha.1 rfl)
                · exact False.elim (ha.2 rfl)
                · simp [yanLetter, accState] at hst
              subst hq₂
              exact ihv (fun b hb => hv b (List.mem_cons_of_mem a hb)) r hr
          exact mainState_ne_accState hn q (hstay ws hws _ h2)
        · have hk := (hsf p k).mp h1
          have hq := (hss k q).mp h2
          rw [hq, hk]
          rfl
      · intro hq
        refine ⟨mainState hn (f p), (hsf p (f p)).mpr rfl, (hss (f p) q).mpr ?_⟩
        exact hq

/-- Helper: applying a permutation word `w_π` permutes `colSet` by `π⁻¹`. -/
theorem colSet_append_perm (n : ℕ) (hn : 1 < n) (w u : List (Fin 7)) (hu : IsMainSafe u)
    (π : Equiv.Perm (Fin (n - 1)))
    (hπ : ∀ p q : Fin (n - 1),
      (yanSevenNBW n hn).FinRun u (mainState hn p) (mainState hn q) ↔ q = π p)
    (j : Fin (n - 1)) :
    colSet n hn (w ++ u) j = colSet n hn w (π.symm j) := by
  rw [colSet_append_mainSafe n hn w u hu j]
  ext i
  simp only [Set.mem_ofPred_eq, hπ]
  constructor
  · rintro ⟨k, hk, hj⟩
    have hkeq : k = π.symm j := by rw [hj, Equiv.symm_apply_apply]
    rwa [← hkeq]
  · intro h
    exact ⟨π.symm j, h, (Equiv.apply_symm_apply π j).symm⟩

/-- Existence of a main-safe word performing `r_dst := r_dst ∪ r_src` (for `dst ≠ src`, `n > 2`). -/
theorem exists_word_copy (n : ℕ) (hn : 2 < n) (dst src : Fin (n - 1)) (hne : dst ≠ src) :
    ∃ u : List (Fin 7), IsMainSafe u ∧
      ∀ (w : List (Fin 7)) (j : Fin (n - 1)),
        colSet n (Nat.lt_trans (by decide) hn) (w ++ u) j =
          if j = dst then colSet n (Nat.lt_trans (by decide) hn) w dst ∪
            colSet n (Nat.lt_trans (by decide) hn) w src
          else colSet n (Nat.lt_trans (by decide) hn) w j := by
  have hn1 : 1 < n := Nat.lt_trans (by decide) hn
  have hne2 : n ≠ 2 := by omega
  -- Find a permutation `π` sending `dst ↦ 0` and `src ↦ 1`.
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  let z1 : Fin (n - 1) := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := by intro h; have := congrArg Fin.val h; simp [z0, z1] at this
  have hex_perm : ∃ π : Equiv.Perm (Fin (n - 1)), π dst = z0 ∧ π src = z1 := by
    let π₁ := Equiv.swap dst z0
    let src' := π₁ src
    have hsrc'_ne : src' ≠ z0 := by
      intro h
      have := π₁.injective (h.trans (Equiv.swap_apply_left dst z0).symm)
      exact hne this.symm
    let π₂ := Equiv.swap src' z1
    refine ⟨π₂ * π₁, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply, π₁, Equiv.swap_apply_left, π₂]
      exact Equiv.swap_apply_of_ne_of_ne hsrc'_ne.symm hz01
    · simp only [Equiv.Perm.mul_apply, src', π₂, Equiv.swap_apply_left]
  obtain ⟨π, hπ_dst, hπ_src⟩ := hex_perm
  obtain ⟨w₁, hw₁, hs₁⟩ := exists_word_perm n hn1 π
  obtain ⟨w₂, hw₂, hs₂⟩ := exists_word_perm n hn1 π.symm
  have hcopy_safe : IsMainSafe [⟨3, by decide⟩] := by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha; decide
  refine ⟨w₁ ++ [⟨3, by decide⟩] ++ w₂, (hw₁.append hcopy_safe).append hw₂, fun w j => ?_⟩
  rw [← List.append_assoc, ← List.append_assoc]
  rw [colSet_append_perm n hn1 _ w₂ hw₂ π.symm hs₂ j]
  simp only [Equiv.symm_symm]
  rw [colSet_append_mainSafe n hn1 _ [⟨3, by decide⟩] hcopy_safe (π j)]
  have hstep3 : ∀ k l : Fin (n - 1),
      (yanSevenNBW n hn1).FinRun [⟨3, by decide⟩] (mainState hn1 k) (mainState hn1 l) ↔
        k = l ∨ (k = z1 ∧ l = z0) := by
    intro k l
    rw [yanSeven_finRun_singleton]
    dsimp only [yanLetter, mainState]
    have hkl : ¬ (k.val = n - 1 ∨ l.val = n - 1) := by omega
    simp only [hkl, hne2, ↓reduceIte, decide_eq_true_eq, Fin.ext_iff, z0, z1]
  ext i
  simp only [Set.mem_ofPred_eq, hstep3, colSet_append_perm n hn1 w w₁ hw₁ π hs₁]
  by_cases hjd : j = dst
  · subst hjd
    simp only [↓reduceIte, Set.mem_union, hπ_dst]
    constructor
    · rintro ⟨k, hk, rfl | ⟨rfl, _⟩⟩
      · left; rwa [← hπ_dst, Equiv.symm_apply_apply] at hk
      · right; rwa [← hπ_src, Equiv.symm_apply_apply] at hk
    · rintro (h | h)
      · exact ⟨z0, by rwa [← hπ_dst, Equiv.symm_apply_apply], Or.inl rfl⟩
      · exact ⟨z1, by rwa [← hπ_src, Equiv.symm_apply_apply], Or.inr ⟨rfl, trivial⟩⟩
  · simp only [hjd, ↓reduceIte]
    have hπj_ne : π j ≠ z0 := fun h => hjd (π.injective (h.trans hπ_dst.symm))
    constructor
    · rintro ⟨k, hk, rfl | ⟨_, hz⟩⟩
      · rwa [Equiv.symm_apply_apply] at hk
      · exact False.elim (hπj_ne hz)
    · intro h
      exact ⟨π j, by rwa [Equiv.symm_apply_apply], Or.inl rfl⟩

/-- Existence of a main-safe word clearing column `i` (`r_i := ∅`) while leaving all other columns
unchanged (for `n > 1`). -/
theorem exists_word_clear (n : ℕ) (hn : 1 < n) (idx : Fin (n - 1)) :
    ∃ u : List (Fin 7), IsMainSafe u ∧
      ∀ (w : List (Fin 7)) (j : Fin (n - 1)),
        colSet n hn (w ++ u) j = if j = idx then ∅ else colSet n hn w j := by
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  let π := Equiv.swap idx z0
  obtain ⟨w₁, hw₁, hs₁⟩ := exists_word_perm n hn π
  have hclear_safe : IsMainSafe [⟨1, by decide⟩] := by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha; decide
  refine ⟨w₁ ++ [⟨1, by decide⟩] ++ w₁, (hw₁.append hclear_safe).append hw₁, fun w j => ?_⟩
  rw [← List.append_assoc, ← List.append_assoc]
  rw [colSet_append_perm n hn _ w₁ hw₁ π hs₁ j]
  rw [colSet_append_mainSafe n hn _ [⟨1, by decide⟩] hclear_safe (π.symm j)]
  have hstep1 : ∀ k l : Fin (n - 1),
      (yanSevenNBW n hn).FinRun [⟨1, by decide⟩] (mainState hn k) (mainState hn l) ↔
        k = l ∧ k ≠ z0 := by
    intro k l
    rw [yanSeven_finRun_singleton]
    dsimp only [yanLetter, mainState]
    simp only [decide_eq_true_eq, Fin.ext_iff, ne_eq, z0]
  ext i
  simp only [Set.mem_ofPred_eq, hstep1, colSet_append_perm n hn w w₁ hw₁ π hs₁,
    Equiv.symm_swap, π]
  by_cases hji : j = idx
  · subst hji
    simp only [↓reduceIte, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k _ hkl hk0
    rw [Equiv.swap_apply_left] at hkl
    exact hk0 hkl
  · simp only [hji, ↓reduceIte]
    have hne0 : Equiv.swap idx z0 j ≠ z0 := by
      intro h
      exact hji ((Equiv.swap idx z0).injective (h.trans (Equiv.swap_apply_left idx z0).symm))
    constructor
    · rintro ⟨k, hk, rfl, _⟩
      rwa [Equiv.swap_apply_self] at hk
    · intro h
      exact ⟨Equiv.swap idx z0 j, by rwa [Equiv.swap_apply_self], rfl, hne0⟩

/-- **Key 7-Letter Alphabet Substitution Lemma for `c(f, g)` (Yan 2008, Lemma 4.8):**
Given any `m ≥ 1` and any two `Q(m)`-style rankings `f, g : Fin (n - 1) → Fin (2 * m)` that are
both surjective onto the odd ranks `{1, 3, ..., 2m - 1}`, there exists a nonempty word
`w : List (Fin 7)` such that on `yanSevenNBW n hn`:
1. `FinRun w p q ↔ ∃ i j, p = mainState hn i ∧ q = mainState hn j ∧ (f i).val = (g j).val ∧ (f i).val % 2 = 1`,
2. `¬ FinRunHit w p q` for all `p, q : Fin n`. -/
theorem exists_word_blockRel (n : ℕ) (hn : 1 < n) (m : ℕ)
    (f g : Fin (n - 1) → Fin (2 * m))
    (hf : ∀ j : Fin m, ∃ p : Fin (n - 1), (f p).val = 2 * j.val + 1)
    (hg : ∀ j : Fin m, ∃ q : Fin (n - 1), (g q).val = 2 * j.val + 1) :
    ∃ w : List (Fin 7), w ≠ [] ∧
      (∀ p q : Fin n, (yanSevenNBW n hn).FinRun w p q ↔
        ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
          (f i).val = (g j).val ∧ (f i).val % 2 = 1) ∧
      (∀ p q : Fin n, ¬ (yanSevenNBW n hn).FinRunHit w p q) := by
  classical
  -- Step 0: pick one representative `rep j` in `f⁻¹(2j+1)` and `tgt j` in `g⁻¹(2j+1)`.
  choose rep hrep using hf
  choose tgt htgt using hg
  have hrep_inj : Function.Injective rep := by
    intro j₁ j₂ heq
    have h1 := hrep j₁
    have h2 := hrep j₂
    rw [heq] at h1
    ext; omega
  have htgt_inj : Function.Injective tgt := by
    intro j₁ j₂ heq
    have h1 := htgt j₁
    have h2 := htgt j₂
    rw [heq] at h1
    ext; omega
  -- Helper: from a base word `[clearF]` + main-safe `u`, any `FinRun` matches `colSet`.
  have hfinish : ∀ (u : List (Fin 7)), IsMainSafe u →
      (∀ j : Fin (n - 1), colSet n hn (⟨6, by decide⟩ :: u) j =
        { i | (f i).val = (g j).val ∧ (f i).val % 2 = 1 }) →
      ∃ w : List (Fin 7), w ≠ [] ∧
        (∀ p q : Fin n, (yanSevenNBW n hn).FinRun w p q ↔
          ∃ i j : Fin (n - 1), p = mainState hn i ∧ q = mainState hn j ∧
            (f i).val = (g j).val ∧ (f i).val % 2 = 1) ∧
        (∀ p q : Fin n, ¬ (yanSevenNBW n hn).FinRunHit w p q) := by
    intro u hu hcol
    refine ⟨⟨6, by decide⟩ :: u, List.cons_ne_nil _ _, fun p q => ?_, fun p q =>
      (yanSevenNBW_clearF_mainSafe_no_acc n hn hu p q).2⟩
    constructor
    · intro hrun
      have ⟨hp, hq⟩ := (yanSevenNBW_clearF_mainSafe_no_acc n hn hu p q).1 hrun
      rcases fin_eq_accState_or_mainState hn p with rfl | ⟨i, rfl⟩
      · exact False.elim (hp rfl)
      · rcases fin_eq_accState_or_mainState hn q with rfl | ⟨j, rfl⟩
        · exact False.elim (hq rfl)
        · have himem : i ∈ colSet n hn (⟨6, by decide⟩ :: u) j := hrun
          rw [hcol j] at himem
          exact ⟨i, j, rfl, rfl, himem.1, himem.2⟩
    · rintro ⟨i, j, rfl, rfl, hfg, hodd⟩
      have himem : i ∈ colSet n hn (⟨6, by decide⟩ :: u) j := by
        rw [hcol j]; exact ⟨hfg, hodd⟩
      exact himem
  -- Handle `n = 2` directly (there is only 1 main state `0`; `f 0` and `g 0` are odd if `m ≥ 1`).
  by_cases hn2 : n = 2
  · subst hn2
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨u, hu, hcu⟩ := exists_word_clear 2 (by decide) ⟨0, by decide⟩
      refine hfinish u hu fun j => ?_
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hj
      have hclr := hcu [⟨6, by decide⟩] ⟨0, by decide⟩
      simp only [List.singleton_append, ↓reduceIte] at hclr
      rw [hclr]
      ext i
      exact (Fin.elim0 (f i))
    · have hm1 : 0 < m := by omega
      refine hfinish [] (fun _ h => by simp at h) fun j => ?_
      rw [colSet_clearF]
      ext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi; subst hj
      have h0 : rep ⟨0, hm1⟩ = ⟨0, by decide⟩ := Fin.ext (by omega)
      have h1 : tgt ⟨0, hm1⟩ = ⟨0, by decide⟩ := Fin.ext (by omega)
      have hf0 := hrep ⟨0, hm1⟩
      have hg0 := htgt ⟨0, hm1⟩
      rw [h0] at hf0; rw [h1] at hg0
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, hf0, hg0]
      simp
  · have hn3 : 2 < n := by omega
    -- Step 1: Merge every `p` with `(f p).val = 2*j + 1` and `p ≠ rep j` into `rep j`.
    have hstep1 : ∃ u₁ : List (Fin 7), IsMainSafe u₁ ∧
        (∀ j : Fin m, colSet n hn (⟨6, by decide⟩ :: u₁) (rep j) =
          { p | (f p).val = 2 * j.val + 1 }) ∧
        (∀ q : Fin (n - 1), (∀ j : Fin m, q ≠ rep j) →
          colSet n hn (⟨6, by decide⟩ :: u₁) q = {q}) := by
      -- Induct on the finset of all non-rep odd-ranked states `S`.
      let S : Finset (Fin (n - 1)) :=
        Finset.univ.filter fun p => (f p).val % 2 = 1 ∧ ∀ j : Fin m, p ≠ rep j
      suffices hfold : ∀ (T : Finset (Fin (n - 1))), T ⊆ S →
          ∃ u : List (Fin 7), IsMainSafe u ∧
            (∀ j : Fin m, colSet n hn (⟨6, by decide⟩ :: u) (rep j) =
              {rep j} ∪ { p | p ∈ T ∧ (f p).val = 2 * j.val + 1 }) ∧
            (∀ q : Fin (n - 1), (∀ j : Fin m, q ≠ rep j) →
              colSet n hn (⟨6, by decide⟩ :: u) q = {q}) by
        obtain ⟨u₁, hu₁, h1, h2⟩ := hfold S (Finset.Subset.refl S)
        refine ⟨u₁, hu₁, fun j => ?_, h2⟩
        rw [h1 j]
        ext p
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨_, hfp⟩)
          · exact hrep j
          · exact hfp
        · intro hfp
          by_cases hpr : p = rep j
          · left; exact hpr
          · right
            refine ⟨⟨by omega, fun j' heq => ?_⟩, hfp⟩
            have hjj : j' = j := by
              have := hrep j'; rw [← heq, hfp] at this; ext; omega
            exact hpr (heq.trans (congrArg rep hjj))
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨[], fun _ h => by simp at h, fun j => ?_, fun q _ => colSet_clearF n hn q⟩
        rw [colSet_clearF]
        simp
      | @insert a T ha ih =>
        intro hsub
        have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS
        obtain ⟨u, hu, h1, h2⟩ := ih (Finset.Subset.trans (Finset.subset_insert a T) hsub)
        have hja_lt : (f a).val / 2 < m := by
          have := (f a).isLt; omega
        let ja : Fin m := ⟨(f a).val / 2, hja_lt⟩
        have hfa : (f a).val = 2 * ja.val + 1 := by simp [ja]; omega
        have hne_ra : rep ja ≠ a := (haS.2 ja).symm
        obtain ⟨uc, huc, hcc⟩ := exists_word_copy n hn3 (rep ja) a hne_ra
        refine ⟨u ++ uc, hu.append huc, fun j => ?_, fun q hq => ?_⟩
        · have hcons : (⟨6, by decide⟩ :: (u ++ uc)) = (⟨6, by decide⟩ :: u) ++ uc := rfl
          rw [hcons, hcc]
          by_cases hjj : j = ja
          · subst hjj
            simp only [↓reduceIte]
            rw [h1 ja, h2 a haS.2]
            ext p
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_insert]
            constructor
            · rintro ((rfl | ⟨hpT, hfp⟩) | rfl)
              · left; rfl
              · right; exact ⟨Or.inr hpT, hfp⟩
              · right; exact ⟨Or.inl rfl, hfa⟩
            · rintro (rfl | ⟨rfl | hpT, hfp⟩)
              · left; left; rfl
              · right; rfl
              · left; right; exact ⟨hpT, hfp⟩
          · have hrep_ne : rep j ≠ rep ja := fun h => hjj (hrep_inj h)
            simp only [hrep_ne, ↓reduceIte, h1 j]
            ext p
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Finset.mem_insert]
            constructor
            · rintro (rfl | ⟨hpT, hfp⟩)
              · left; rfl
              · right; exact ⟨Or.inr hpT, hfp⟩
            · rintro (rfl | ⟨rfl | hpT, hfp⟩)
              · left; rfl
              · exfalso
                have : j = ja := by ext; omega
                exact hjj this
              · right; exact ⟨hpT, hfp⟩
        · have hcons : (⟨6, by decide⟩ :: (u ++ uc)) = (⟨6, by decide⟩ :: u) ++ uc := rfl
          rw [hcons, hcc]
          simp only [hq ja, ↓reduceIte]
          exact h2 q hq
    obtain ⟨u₁, hu₁, hcol₁_rep, hcol₁_other⟩ := hstep1
    -- Step 2: Clear every column not in `Set.range rep`.
    have hstep2 : ∃ u₂ : List (Fin 7), IsMainSafe u₂ ∧
        (∀ j : Fin m, colSet n hn (⟨6, by decide⟩ :: u₂) (rep j) =
          { p | (f p).val = 2 * j.val + 1 }) ∧
        (∀ q : Fin (n - 1), (∀ j : Fin m, q ≠ rep j) →
          colSet n hn (⟨6, by decide⟩ :: u₂) q = ∅) := by
      let C : Finset (Fin (n - 1)) := Finset.univ.filter fun q => ∀ j : Fin m, q ≠ rep j
      suffices hclr : ∀ (T : Finset (Fin (n - 1))), T ⊆ C →
          ∃ u : List (Fin 7), IsMainSafe u ∧
            (∀ j : Fin m, colSet n hn (⟨6, by decide⟩ :: u) (rep j) =
              { p | (f p).val = 2 * j.val + 1 }) ∧
            (∀ q ∈ T, colSet n hn (⟨6, by decide⟩ :: u) q = ∅) by
        obtain ⟨u₂, hu₂, hr, hc⟩ := hclr C (Finset.Subset.refl C)
        exact ⟨u₂, hu₂, hr, fun q hq => hc q (by simp [C, hq])⟩
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨u₁, hu₁, hcol₁_rep, fun _ h => by simp at h⟩
      | @insert a T ha ih =>
        intro hsub
        have haC : a ∈ C := hsub (Finset.mem_insert_self a T)
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at haC
        obtain ⟨u, hu, hr, hc⟩ := ih (Finset.Subset.trans (Finset.subset_insert a T) hsub)
        obtain ⟨ucl, hucl, hccl⟩ := exists_word_clear n hn a
        refine ⟨u ++ ucl, hu.append hucl, fun j => ?_, fun q hq => ?_⟩
        · have hcons : (⟨6, by decide⟩ :: (u ++ ucl)) = (⟨6, by decide⟩ :: u) ++ ucl := rfl
          rw [hcons, hccl]
          simp only [(haC j).symm, ↓reduceIte]
          exact hr j
        · have hcons : (⟨6, by decide⟩ :: (u ++ ucl)) = (⟨6, by decide⟩ :: u) ++ ucl := rfl
          rw [hcons, hccl]
          rcases Finset.mem_insert.mp hq with rfl | hqT
          · simp only [↓reduceIte]
          · by_cases hqa : q = a
            · simp only [hqa, ↓reduceIte]
            · simp only [hqa, ↓reduceIte]; exact hc q hqT
    obtain ⟨u₂, hu₂, hcol₂_rep, hcol₂_other⟩ := hstep2
    -- Step 3: Permute `rep j ↦ tgt j` for all `j : Fin m`.
    have hex_pi : ∃ π : Equiv.Perm (Fin (n - 1)), ∀ j : Fin m, π (rep j) = tgt j := by
      let S₁ : Finset (Fin (n - 1)) := Finset.univ.image rep
      let S₂ : Finset (Fin (n - 1)) := Finset.univ.image tgt
      have hcard : S₁.card = S₂.card := by
        rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_image_of_injective _ htgt_inj]
      have hcard_c : (S₁ᶜ : Finset (Fin (n - 1))).card = (S₂ᶜ : Finset (Fin (n - 1))).card := by
        rw [Finset.card_compl, Finset.card_compl, hcard]
      let e_c : { x // x ∈ (S₁ᶜ : Finset (Fin (n - 1))) } ≃
          { y // y ∈ (S₂ᶜ : Finset (Fin (n - 1))) } :=
        Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard_c])
      -- Build a bijection on `Fin (n - 1)` combining `rep j ↦ tgt j` and `e_c`.
      have hmap_in : ∀ x : Fin (n - 1), x ∈ S₁ → ∃! j : Fin m, rep j = x := by
        intro x hx
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
        exact ⟨j, hj, fun j' hj' => hrep_inj (hj'.trans hj.symm)⟩
      let φ : Fin (n - 1) → Fin (n - 1) := fun x =>
        if hx : x ∈ S₁ then tgt (Classical.choose (hmap_in x hx))
        else (e_c ⟨x, Finset.mem_compl.mpr hx⟩).val
      have hφ_rep : ∀ j : Fin m, φ (rep j) = tgt j := by
        intro j
        have hmem : rep j ∈ S₁ := Finset.mem_image_of_mem rep (Finset.mem_univ j)
        simp only [φ, hmem, ↓reduceDIte]
        have hspec := Classical.choose_spec (hmap_in (rep j) hmem)
        have heq : Classical.choose (hmap_in (rep j) hmem) = j := hrep_inj hspec.1
        rw [heq]
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
        · simp only [φ, hx, hy, ↓reduceDIte] at hxy
          have hjx := (Classical.choose_spec (hmap_in x hx)).1
          have hjy := (Classical.choose_spec (hmap_in y hy)).1
          have heq := htgt_inj hxy
          rw [← hjx, ← hjy, heq]
        · exfalso
          simp only [φ, hx, hy, ↓reduceDIte] at hxy
          have hmem2 : tgt (Classical.choose (hmap_in x hx)) ∈ S₂ :=
            Finset.mem_image_of_mem tgt (Finset.mem_univ _)
          have hnot2 : (e_c ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ S₂ :=
            Finset.mem_compl.mp (e_c ⟨y, Finset.mem_compl.mpr hy⟩).property
          exact hnot2 (hxy ▸ hmem2)
        · exfalso
          simp only [φ, hx, hy, ↓reduceDIte] at hxy
          have hmem2 : tgt (Classical.choose (hmap_in y hy)) ∈ S₂ :=
            Finset.mem_image_of_mem tgt (Finset.mem_univ _)
          have hnot2 : (e_c ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ S₂ :=
            Finset.mem_compl.mp (e_c ⟨x, Finset.mem_compl.mpr hx⟩).property
          exact hnot2 (hxy.symm ▸ hmem2)
        · simp only [φ, hx, hy, ↓reduceDIte] at hxy
          have heq : e_c ⟨x, Finset.mem_compl.mpr hx⟩ = e_c ⟨y, Finset.mem_compl.mpr hy⟩ :=
            Subtype.ext hxy
          exact congrArg Subtype.val (e_c.injective heq)
      exact ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj), hφ_rep⟩
    obtain ⟨π, hπ_spec⟩ := hex_pi
    obtain ⟨wπ, hwπ, hsπ⟩ := exists_word_perm n hn π
    let u₃ := u₂ ++ wπ
    have hu₃ : IsMainSafe u₃ := hu₂.append hwπ
    have hcol₃_tgt : ∀ j : Fin m, colSet n hn (⟨6, by decide⟩ :: u₃) (tgt j) =
        { p | (f p).val = 2 * j.val + 1 } := by
      intro j
      have hcons : (⟨6, by decide⟩ :: u₃) = (⟨6, by decide⟩ :: u₂) ++ wπ := rfl
      rw [hcons, colSet_append_perm n hn _ wπ hwπ π hsπ (tgt j)]
      have hsym : π.symm (tgt j) = rep j := by rw [← hπ_spec j, Equiv.symm_apply_apply]
      rw [hsym]
      exact hcol₂_rep j
    have hcol₃_other : ∀ q : Fin (n - 1), (∀ j : Fin m, q ≠ tgt j) →
        colSet n hn (⟨6, by decide⟩ :: u₃) q = ∅ := by
      intro q hq
      have hcons : (⟨6, by decide⟩ :: u₃) = (⟨6, by decide⟩ :: u₂) ++ wπ := rfl
      rw [hcons, colSet_append_perm n hn _ wπ hwπ π hsπ q]
      apply hcol₂_other
      intro j heq
      have hqj : q = tgt j := by rw [← hπ_spec j, ← heq, Equiv.apply_symm_apply]
      exact hq j hqj
    -- Step 4: Fan out each `tgt j` to every `q` with `(g q).val = 2 * j + 1` and `q ≠ tgt j`.
    let F : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun q => (g q).val % 2 = 1 ∧ ∀ j : Fin m, q ≠ tgt j
    suffices hfan : ∀ (T : Finset (Fin (n - 1))), T ⊆ F →
        ∃ u : List (Fin 7), IsMainSafe u ∧
          (∀ j : Fin m, colSet n hn (⟨6, by decide⟩ :: u) (tgt j) =
            { p | (f p).val = 2 * j.val + 1 }) ∧
          (∀ q ∈ T, colSet n hn (⟨6, by decide⟩ :: u) q =
            { p | (f p).val = (g q).val }) ∧
          (∀ q : Fin (n - 1), q ∉ T → (∀ j : Fin m, q ≠ tgt j) →
            colSet n hn (⟨6, by decide⟩ :: u) q = ∅) by
      obtain ⟨u₄, hu₄, h4_tgt, h4_fan, h4_rest⟩ := hfan F (Finset.Subset.refl F)
      refine hfinish u₄ hu₄ fun q => ?_
      by_cases hodd : (g q).val % 2 = 1
      · by_cases hqt : ∃ j : Fin m, q = tgt j
        · obtain ⟨j, rfl⟩ := hqt
          rw [h4_tgt j, htgt j]
          ext p
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hfp; exact ⟨hfp, by omega⟩
          · intro hfp; exact hfp.1
        · push Not at hqt
          have hqF : q ∈ F := by simp [F, hodd, hqt]
          rw [h4_fan q hqF]
          ext p
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hfp; exact ⟨hfp, by omega⟩
          · intro hfp; exact hfp.1
      · have hnotT : ∀ j : Fin m, q ≠ tgt j := by
          intro j heq
          have := htgt j; rw [← heq] at this; omega
        have hqF : q ∉ F := by simp [F, hodd]
        rw [h4_rest q hqF hnotT]
        ext p
        simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and]
        intro hfg; omega
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨u₃, hu₃, hcol₃_tgt, fun _ h => by simp at h, fun q _ hq => hcol₃_other q hq⟩
    | @insert a T ha ih =>
      intro hsub
      have haF : a ∈ F := hsub (Finset.mem_insert_self a T)
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at haF
      obtain ⟨u, hu, h_tgt, h_fan, h_rest⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert a T) hsub)
      have hja_lt : (g a).val / 2 < m := by have := (g a).isLt; omega
      let ja : Fin m := ⟨(g a).val / 2, hja_lt⟩
      have hga : (g a).val = 2 * ja.val + 1 := by simp [ja]; omega
      obtain ⟨uc, huc, hcc⟩ := exists_word_copy n hn3 a (tgt ja) (haF.2 ja)
      refine ⟨u ++ uc, hu.append huc, fun j => ?_, fun q hq => ?_, fun q hqT hq_tgt => ?_⟩
      · have hcons : (⟨6, by decide⟩ :: (u ++ uc)) = (⟨6, by decide⟩ :: u) ++ uc := rfl
        rw [hcons, hcc]
        simp only [(haF.2 j).symm, ↓reduceIte]
        exact h_tgt j
      · have hcons : (⟨6, by decide⟩ :: (u ++ uc)) = (⟨6, by decide⟩ :: u) ++ uc := rfl
        rw [hcons, hcc]
        rcases Finset.mem_insert.mp hq with rfl | hqT
        · simp only [↓reduceIte, h_rest q ha haF.2, Set.empty_union, h_tgt ja, hga]
        · have hqa : q ≠ a := fun h => ha (h ▸ hqT)
          simp only [hqa, ↓reduceIte]
          exact h_fan q hqT
      · have hcons : (⟨6, by decide⟩ :: (u ++ uc)) = (⟨6, by decide⟩ :: u) ++ uc := rfl
        rw [hcons, hcc]
        have hqa : q ≠ a := fun h => hqT (h ▸ Finset.mem_insert_self a T)
        have hqT' : q ∉ T := fun h => hqT (Finset.mem_insert_of_mem h)
        simp only [hqa, ↓reduceIte]
        exact h_rest q hqT' hq_tgt

end PNP.YanFullAutomataReductionCore
