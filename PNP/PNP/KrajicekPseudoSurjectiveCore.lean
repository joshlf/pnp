/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Krajíček's Pseudo-Surjective Generators: Student–Teacher Games and Counting Core

This module formalizes the finite combinatorial core of Jan Krajíček, *Dual weak pigeonhole
principle, pseudo-surjective functions, and provability of circuit lower bounds*, *J. Symbolic
Logic* 69(1):265–286 (2004), and of the companion paper *Dual weak pigeonhole principle, Boolean
complexity, and derandomization*, *Ann. Pure Appl. Logic* 126(1–3):13–23 (2004).

A *generator* is any map `g : α → β` between types; the interesting case is a stretching map
`g : {0,1}^n → {0,1}^m` with `n < m`, whose range misses at least `2^m - 2^n` strings.

## Contents

1. **Non-outputs and counting (`nonOutputs`, `card_compl_range_ge`, `card_compl_range_ge_half`):**
   every stretching bit generator misses at least `2^m - 2^n ≥ 2^{m-1}` strings.
2. **The `τ`-family (`TauTautology`, `tauTautology_iff`):** `τ(g)_b` evaluated at seed `a` is the
   Boolean `g(a) ≠ b`; it is a tautology exactly when `b` is a non-output.
3. **The `k`-round Student–Teacher game (`Student`, `WinsIn`):** a Student is a tree of candidate
   non-outputs indexed by the Teacher's counterexamples. `WinsIn g k S` says that against every
   Teacher strategy the Student proposes a non-output of `g` within `k` rounds. The history form
   (`ofHistory`, `winsIn_ofHistory_iff`) recovers the Herbrand/KPT condition "for every sequence
   of `k` answers some answer fails to be a preimage of the current candidate".
4. **Pseudo-surjectivity (`IsPseudoSurjective`):** no Student from class `C` wins `k` rounds. We
   prove monotonicity, the exact characterization for non-adaptive Students
   (`isPseudoSurjective_nonAdaptive_iff`: every `C`-computable query tuple hits the range), and
   the fact that a winning Student exhibits a teacher-consistent non-output query
   (`exists_nonOutput_consistentQuery`) and a `k`-tuple of explicit candidates at least one of
   which is a non-output (`winsIn_play_has_nonOutput`).
5. **Round amplification and composition:** breaking an outer generator breaks a composition with
   the same number of rounds (`winsIn_comp_of_outer`); breaking a truncation of `g` breaks `g`
   (`winsIn_of_projection`, `stGame_truncation_reduction`); a `k`-round Student against `g₂ ∘ g₁`
   becomes a `2k`-round Student against the joint generator `Sum.map g₁ g₂`
   (`stGame_composition`); a `k`-round Student against `g × g` becomes a `2k`-round Student
   against `g` (`stGame_product_rounds`).
6. **Distinguishers (`AdvantageAtLeast`, `prg_implies_pseudoSurjective`):** a winning Student yields
   the point test `y ≠ b` with advantage exactly `1/|β|`; hence any generator that is secure
   (advantage below `1/|β|`) against a test class containing these point tests is
   pseudo-surjective against the corresponding Students. The range test has advantage at least
   `1/2` whenever `2|α| ≤ |β|` (`rangeTest_advantage`).

Scope note: pseudo-surjectivity is a property relative to a class `C` of Students. If `C` contains
all constant Students then no stretching generator is pseudo-surjective
(`not_isPseudoSurjective_of_const`), and no stretching generator is secure at level `1/|β|`
against all point tests (`not_secure_of_avoidTests`); meaningful instances therefore restrict `C`
(uniformity, size, or proof-system witnessing), which is the setting of the companion modules.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekPseudoSurjectiveCore

open Finset

variable {α α' β β' γ : Type}

/-! ## Section 1: Ranges, Non-Outputs, and Counting -/

/-- `b` lies in the range of the generator `g`. -/
def InRange (g : α → β) (b : β) : Prop := ∃ a, g a = b

/-- Range membership is decidable over a finite seed space. -/
instance instDecidableInRange [Fintype α] [DecidableEq β] (g : α → β) (b : β) :
    Decidable (InRange g b) :=
  inferInstanceAs (Decidable (∃ a, g a = b))

/-- Every value `g a` lies in the range of `g`. -/
theorem inRange_apply (g : α → β) (a : α) : InRange g (g a) := ⟨a, rfl⟩

/-- The finite set of non-outputs of `g`: the strings `b` with `b ∉ range(g)`. -/
def nonOutputs [Fintype α] [Fintype β] [DecidableEq β] (g : α → β) : Finset β :=
  univ.filter (fun b => ¬ InRange g b)

/-- Membership in `nonOutputs g` is exactly avoidance of the range. -/
theorem mem_nonOutputs [Fintype α] [Fintype β] [DecidableEq β] {g : α → β} {b : β} :
    b ∈ nonOutputs g ↔ ¬ InRange g b := by
  simp [nonOutputs]

/-- The non-outputs are the complement of the image of `g`. -/
theorem nonOutputs_eq_compl_image [Fintype α] [Fintype β] [DecidableEq β] (g : α → β) :
    nonOutputs g = (univ.image g)ᶜ := by
  ext b
  simp [nonOutputs, InRange]

/-- The image of `g` has at most `|α|` elements. -/
theorem card_image_le_card [Fintype α] [DecidableEq β] (g : α → β) :
    (univ.image g).card ≤ Fintype.card α :=
  Finset.card_image_le.trans (le_of_eq (Finset.card_univ))

/-- Exact count: `|nonOutputs g| = |β| - |range(g)|`. -/
theorem card_nonOutputs [Fintype α] [Fintype β] [DecidableEq β] (g : α → β) :
    (nonOutputs g).card = Fintype.card β - (univ.image g).card := by
  rw [nonOutputs_eq_compl_image, Finset.card_compl]

/-- **Counting bound (`card_compl_range_ge`):** every generator misses at least `|β| - |α|`
values. -/
theorem card_compl_range_ge [Fintype α] [Fintype β] [DecidableEq β] (g : α → β) :
    Fintype.card β - Fintype.card α ≤ (nonOutputs g).card := by
  rw [card_nonOutputs]
  exact Nat.sub_le_sub_left (card_image_le_card g) _

/-- A strictly stretching generator has a non-output. -/
theorem exists_nonOutput [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (h : Fintype.card α < Fintype.card β) : ∃ b, ¬ InRange g b := by
  have hpos : 0 < (nonOutputs g).card := lt_of_lt_of_le (Nat.sub_pos_of_lt h)
    (card_compl_range_ge g)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  exact ⟨b, mem_nonOutputs.mp hb⟩

/-- The number of `n`-bit strings is `2 ^ n`. -/
theorem card_bits (n : Nat) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_fun]

/-- **Bit-string counting bound:** a generator `{0,1}^n → {0,1}^m` misses at least `2^m - 2^n`
strings. -/
theorem card_compl_range_ge_bits {n m : Nat} (g : (Fin n → Bool) → (Fin m → Bool)) :
    2 ^ m - 2 ^ n ≤ (nonOutputs g).card := by
  have h := card_compl_range_ge g
  rwa [card_bits, card_bits] at h

/-- **Half-density of non-outputs (`card_compl_range_ge_half`):** a stretching bit generator
(`n < m`) misses at least `2^{m-1}` of the `2^m` strings. -/
theorem card_compl_range_ge_half {n m : Nat} (hnm : n < m)
    (g : (Fin n → Bool) → (Fin m → Bool)) : 2 ^ (m - 1) ≤ (nonOutputs g).card := by
  have h := card_compl_range_ge_bits g
  have hm : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hn : 2 ^ n ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- A stretching bit generator has a non-output. -/
theorem exists_nonOutput_bits {n m : Nat} (hnm : n < m) (g : (Fin n → Bool) → (Fin m → Bool)) :
    ∃ b, ¬ InRange g b := by
  apply exists_nonOutput g
  rw [card_bits, card_bits]
  exact Nat.pow_lt_pow_right (by norm_num) hnm

/-! ## Section 2: The Dual Weak Pigeonhole Tautologies `τ(g)_b` -/

/-- Value of `τ(g)_b` at the seed assignment `a`: the Boolean `g(a) ≠ b`. -/
def tauHolds [DecidableEq β] (g : α → β) (b : β) (a : α) : Bool := decide (g a ≠ b)

/-- `τ(g)_b` is a tautology: it holds under every seed assignment. -/
def TauTautology [DecidableEq β] (g : α → β) (b : β) : Prop := ∀ a, tauHolds g b a = true

/-- Tautologyhood of `τ(g)_b` is decidable over a finite seed space. -/
instance instDecidableTauTautology [Fintype α] [DecidableEq β] (g : α → β) (b : β) :
    Decidable (TauTautology g b) :=
  inferInstanceAs (Decidable (∀ a, tauHolds g b a = true))

/-- **`τ(g)_b` is a tautology iff `b ∉ range(g)`.** -/
theorem tauTautology_iff [DecidableEq β] {g : α → β} {b : β} :
    TauTautology g b ↔ ¬ InRange g b := by
  simp [TauTautology, tauHolds, InRange]

/-- The tautologies of the `τ`-family are indexed exactly by `nonOutputs g`. -/
theorem tauTautology_iff_mem_nonOutputs [Fintype α] [Fintype β] [DecidableEq β] {g : α → β}
    {b : β} : TauTautology g b ↔ b ∈ nonOutputs g := by
  rw [tauTautology_iff, mem_nonOutputs]

/-- For a stretching bit generator at least `2^{m-1}` members of the family `τ(g)_b` are
tautologies. -/
theorem card_tauTautologies_ge_half {n m : Nat} (hnm : n < m)
    (g : (Fin n → Bool) → (Fin m → Bool)) :
    2 ^ (m - 1) ≤ (univ.filter (fun b => TauTautology g b)).card := by
  have h := card_compl_range_ge_half hnm g
  have heq : univ.filter (fun b => TauTautology g b) = nonOutputs g := by
    ext b
    simp only [mem_filter, mem_univ, true_and, tauTautology_iff_mem_nonOutputs]
  rwa [heq]

/-! ## Section 3: The `k`-Round Student–Teacher Game -/

/-- A Student strategy for the Student–Teacher game: either it gives up, or it proposes a
candidate non-output `b` and continues according to the Teacher's counterexample `a`. -/
inductive Student (α β : Type) : Type where
  | giveUp : Student α β
  | query : β → (α → Student α β) → Student α β

/-- **`WinsIn g k S`:** within `k` rounds the Student `S` proposes a non-output of `g` against
every Teacher. In each round the Student proposes `b`; it wins if `b ∉ range(g)`, and otherwise
must continue to win after every counterexample `a` with `g a = b`. -/
def WinsIn (g : α → β) : Nat → Student α β → Prop
  | 0, _ => False
  | _ + 1, .giveUp => False
  | k + 1, .query b next => ¬ InRange g b ∨ ∀ a, g a = b → WinsIn g k (next a)

/-- No Student wins in zero rounds. -/
@[simp] theorem winsIn_zero (g : α → β) (S : Student α β) : ¬ WinsIn g 0 S := fun h => h

/-- A Student who gives up never wins. -/
@[simp] theorem winsIn_giveUp (g : α → β) (k : Nat) : ¬ WinsIn g k (.giveUp : Student α β) := by
  cases k <;> exact fun h => h

/-- Unfolding of `WinsIn` on a query. -/
theorem winsIn_query (g : α → β) (k : Nat) (b : β) (next : α → Student α β) :
    WinsIn g (k + 1) (.query b next) ↔ ¬ InRange g b ∨ ∀ a, g a = b → WinsIn g k (next a) :=
  Iff.rfl

/-- One extra round never hurts the Student. -/
theorem winsIn_succ (g : α → β) : ∀ (k : Nat) (S : Student α β), WinsIn g k S → WinsIn g (k + 1) S
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query b next, h => by
      rcases h with hnr | hall
      · exact Or.inl hnr
      · exact Or.inr fun a ha => winsIn_succ g k (next a) (hall a ha)

/-- **Monotonicity in the number of rounds.** -/
theorem winsIn_mono (g : α → β) {k k' : Nat} (hk : k ≤ k') {S : Student α β}
    (h : WinsIn g k S) : WinsIn g k' S := by
  induction hk with
  | refl => exact h
  | step _ ih => exact winsIn_succ g _ _ ih

/-- A Student never wins against a surjective generator. -/
theorem not_winsIn_of_surjective (g : α → β) (hg : Function.Surjective g) :
    ∀ (k : Nat) (S : Student α β), ¬ WinsIn g k S
  | 0, _, h => h
  | _ + 1, .giveUp, h => h
  | k + 1, .query b next, h => by
      rcases h with hnr | hall
      · exact hnr (hg b)
      · obtain ⟨a, ha⟩ := hg b
        exact not_winsIn_of_surjective g hg k (next a) (hall a ha)

/-! ### History-function Students and the Herbrand form -/

/-- The Student tree induced by a history function `σ`: in each round it proposes `σ h`, where
`h` is the list of the Teacher's previous answers (appended to the initial history). -/
def ofHistory (σ : List α → β) : Nat → List α → Student α β
  | 0, _ => .giveUp
  | k + 1, h => .query (σ h) (fun a => ofHistory σ k (h ++ [a]))

/-- **Herbrand/KPT form of the Student–Teacher game (`winsIn_ofHistory_iff`):** the history
Student wins `k` rounds iff for every sequence `xs` of `k` Teacher answers, some answer `xs[i]`
fails to be a preimage of the candidate `σ (h ++ xs.take i)` proposed in round `i`. -/
theorem winsIn_ofHistory_iff (g : α → β) (σ : List α → β) :
    ∀ (k : Nat) (h : List α), WinsIn g k (ofHistory σ k h) ↔
      ∀ xs : List α, xs.length = k → ∃ i, ∃ hi : i < xs.length, g xs[i] ≠ σ (h ++ xs.take i)
  | 0, h => by
      constructor
      · intro hw
        exact (winsIn_zero g _ hw).elim
      · intro H
        obtain ⟨i, hi, _⟩ := H [] rfl
        simp at hi
  | k + 1, h => by
      have IH := winsIn_ofHistory_iff g σ k
      show (¬ InRange g (σ h) ∨ ∀ a, g a = σ h → WinsIn g k (ofHistory σ k (h ++ [a]))) ↔ _
      constructor
      · intro hw xs hlen
        match xs, hlen with
        | a :: xs', hlen =>
          by_cases hga : g a = σ h
          · rcases hw with hnr | hall
            · exact (hnr ⟨a, hga⟩).elim
            · have hlen' : xs'.length = k := by simpa using hlen
              obtain ⟨i, hi, hne⟩ := (IH (h ++ [a])).mp (hall a hga) xs' hlen'
              refine ⟨i + 1, by simp; omega, ?_⟩
              simpa [List.append_assoc] using hne
          · exact ⟨0, by simp, by simpa using hga⟩
      · intro H
        by_cases hr : InRange g (σ h)
        · refine Or.inr fun a ha => (IH (h ++ [a])).mpr fun xs' hlen' => ?_
          obtain ⟨i, hi, hne⟩ := H (a :: xs') (by simp [hlen'])
          cases i with
          | zero => exact absurd ha (by simpa using hne)
          | succ i =>
            refine ⟨i, by simp at hi; omega, ?_⟩
            simpa [List.append_assoc] using hne
        · exact Or.inl hr

/-! ### Non-adaptive and constant Students -/

/-- The non-adaptive Student proposing the candidates `bs` in order, ignoring all answers. -/
def nonAdaptive : List β → Student α β
  | [] => .giveUp
  | b :: bs => .query b (fun _ => nonAdaptive bs)

/-- **Non-adaptive Students:** the Student proposing the tuple `bs` wins in `|bs|` rounds iff
some candidate in `bs` is a non-output. -/
theorem winsIn_nonAdaptive_iff (g : α → β) :
    ∀ bs : List β, WinsIn g bs.length (nonAdaptive bs : Student α β) ↔ ∃ b ∈ bs, ¬ InRange g b
  | [] => by simp
  | b :: bs => by
      have IH := winsIn_nonAdaptive_iff g bs
      show (¬ InRange g b ∨ ∀ a, g a = b → WinsIn g bs.length (nonAdaptive bs)) ↔ _
      constructor
      · rintro (hnr | hall)
        · exact ⟨b, List.mem_cons_self, hnr⟩
        · by_cases hr : InRange g b
          · obtain ⟨a, ha⟩ := hr
            obtain ⟨c, hc, hnc⟩ := IH.mp (hall a ha)
            exact ⟨c, List.mem_cons_of_mem _ hc, hnc⟩
          · exact ⟨b, List.mem_cons_self, hr⟩
      · rintro ⟨c, hc, hnc⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inl hnc
        · by_cases hr : InRange g b
          · exact Or.inr fun _ _ => IH.mpr ⟨c, hc', hnc⟩
          · exact Or.inl hr

/-- The constant Student proposing `b` once. -/
def constStudent (b : β) : Student α β := .query b (fun _ => .giveUp)

/-- **The constant Student wins iff its candidate is a non-output**, for every positive number of
rounds. -/
theorem winsIn_const_iff (g : α → β) (k : Nat) (b : β) :
    WinsIn g (k + 1) (constStudent b : Student α β) ↔ ¬ InRange g b := by
  show (¬ InRange g b ∨ ∀ a, g a = b → WinsIn g k (Student.giveUp)) ↔ _
  constructor
  · rintro (hnr | hall)
    · exact hnr
    · rintro ⟨a, ha⟩
      exact winsIn_giveUp g k (hall a ha)
  · exact Or.inl

/-- The one-round game with the constant Student `b` is exactly the tautology `τ(g)_b`. -/
theorem winsIn_const_iff_tau [DecidableEq β] (g : α → β) (k : Nat) (b : β) :
    WinsIn g (k + 1) (constStudent b : Student α β) ↔ TauTautology g b := by
  rw [winsIn_const_iff, tauTautology_iff]

/-! ### Teacher-consistent queries and honest plays -/

/-- `ConsistentQuery g S c`: the Student `S` proposes `c` on some branch along which every
earlier candidate was answered by a genuine preimage. -/
inductive ConsistentQuery (g : α → β) : Student α β → β → Prop where
  | here (b : β) (next : α → Student α β) : ConsistentQuery g (.query b next) b
  | there {b c : β} {next : α → Student α β} (a : α) :
      g a = b → ConsistentQuery g (next a) c → ConsistentQuery g (.query b next) c

/-- **A winning Student exhibits a teacher-consistent non-output query.** -/
theorem exists_nonOutput_consistentQuery (g : α → β) :
    ∀ (k : Nat) (S : Student α β), WinsIn g k S → ∃ b, ConsistentQuery g S b ∧ ¬ InRange g b
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query b next, h => by
      rcases h with hnr | hall
      · exact ⟨b, .here b next, hnr⟩
      · by_cases hr : InRange g b
        · obtain ⟨a, ha⟩ := hr
          obtain ⟨c, hc, hnc⟩ := exists_nonOutput_consistentQuery g k (next a) (hall a ha)
          exact ⟨c, .there a ha hc, hnc⟩
        · exact ⟨b, .here b next, hr⟩

/-- The list of candidates proposed in `k` rounds against the memoryless Teacher `t`, who
answers each candidate `b` with `t b`. -/
def play (t : β → α) : Nat → Student α β → List β
  | 0, _ => []
  | _ + 1, .giveUp => []
  | k + 1, .query b next => b :: play t k (next (t b))

/-- A `k`-round play proposes at most `k` candidates. -/
theorem play_length_le (t : β → α) : ∀ (k : Nat) (S : Student α β), (play t k S).length ≤ k
  | 0, _ => by simp [play]
  | _ + 1, .giveUp => by simp [play]
  | k + 1, .query b next => by
      simp only [play, List.length_cons]
      have := play_length_le t k (next (t b))
      omega

/-- An honest Teacher answers every candidate in the range with a genuine preimage. -/
def HonestTeacher (g : α → β) (t : β → α) : Prop := ∀ b, InRange g b → g (t b) = b

/-- Every generator over a non-empty seed space has an honest Teacher. -/
theorem exists_honestTeacher [Nonempty α] (g : α → β) : ∃ t : β → α, HonestTeacher g t := by
  classical
  refine ⟨fun b => if h : InRange g b then h.choose else Classical.ofNonempty, fun b hb => ?_⟩
  simp only [hb, ↓reduceDIte]
  exact hb.choose_spec

/-- **A winning Student's play is a list of at most `k` explicit candidates, at least one of which
is a non-output**, against every honest Teacher. -/
theorem winsIn_play_has_nonOutput (g : α → β) (t : β → α) (ht : HonestTeacher g t) :
    ∀ (k : Nat) (S : Student α β), WinsIn g k S → ∃ b ∈ play t k S, ¬ InRange g b
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query b next, h => by
      rcases h with hnr | hall
      · exact ⟨b, List.mem_cons_self, hnr⟩
      · by_cases hr : InRange g b
        · obtain ⟨c, hc, hnc⟩ :=
            winsIn_play_has_nonOutput g t ht k (next (t b)) (hall (t b) (ht b hr))
          exact ⟨c, List.mem_cons_of_mem _ hc, hnc⟩
        · exact ⟨b, List.mem_cons_self, hr⟩

/-! ## Section 4: Pseudo-Surjective Generators -/

/-- **Pseudo-surjectivity (`IsPseudoSurjective g C k`):** no Student from the class `C` wins the
`k`-round Student–Teacher game for `g`. -/
def IsPseudoSurjective (g : α → β) (C : Student α β → Prop) (k : Nat) : Prop :=
  ∀ S, C S → ¬ WinsIn g k S

/-- Every generator is pseudo-surjective for zero rounds. -/
theorem isPseudoSurjective_zero (g : α → β) (C : Student α β → Prop) :
    IsPseudoSurjective g C 0 := fun S _ => winsIn_zero g S

/-- Pseudo-surjectivity for more rounds implies it for fewer rounds. -/
theorem isPseudoSurjective_mono_rounds {g : α → β} {C : Student α β → Prop} {k k' : Nat}
    (hk : k ≤ k') (h : IsPseudoSurjective g C k') : IsPseudoSurjective g C k :=
  fun S hS hw => h S hS (winsIn_mono g hk hw)

/-- Pseudo-surjectivity against a larger class implies it against a smaller class. -/
theorem isPseudoSurjective_mono_class {g : α → β} {C C' : Student α β → Prop} {k : Nat}
    (hCC' : ∀ S, C S → C' S) (h : IsPseudoSurjective g C' k) : IsPseudoSurjective g C k :=
  fun S hS => h S (hCC' S hS)

/-- A surjective map is pseudo-surjective against every class and every number of rounds. -/
theorem isPseudoSurjective_of_surjective {g : α → β} (hg : Function.Surjective g)
    (C : Student α β → Prop) (k : Nat) : IsPseudoSurjective g C k :=
  fun S _ => not_winsIn_of_surjective g hg k S

/-- **Nonuniformity defeats pseudo-surjectivity:** if `C` contains the constant Student of a
non-output, `g` is not pseudo-surjective against `C` for any positive number of rounds. -/
theorem not_isPseudoSurjective_of_const {g : α → β} {C : Student α β → Prop} {b : β}
    (hb : ¬ InRange g b) (hC : C (constStudent b)) (k : Nat) :
    ¬ IsPseudoSurjective g C (k + 1) :=
  fun h => h _ hC ((winsIn_const_iff g k b).mpr hb)

/-- The class of non-adaptive Students proposing `k` candidates, each satisfying `Q` (for
instance, each computable in a given class). -/
def NonAdaptiveFrom (Q : β → Prop) (k : Nat) (S : Student α β) : Prop :=
  ∃ bs : List β, bs.length = k ∧ (∀ b ∈ bs, Q b) ∧ S = nonAdaptive bs

/-- **Non-adaptive characterization (`isPseudoSurjective_nonAdaptive_iff`):** for `k ≥ 1`, `g`
is pseudo-surjective against non-adaptive `k`-query Students drawing candidates from `Q` iff every
`Q`-candidate lies in the range of `g` (every `k`-tuple of `Q`-queries hits the range on every
query). -/
theorem isPseudoSurjective_nonAdaptive_iff (g : α → β) (Q : β → Prop) {k : Nat} (hk : 1 ≤ k) :
    IsPseudoSurjective g (NonAdaptiveFrom Q k) k ↔ ∀ b, Q b → InRange g b := by
  constructor
  · intro h b hQ
    by_contra hb
    apply h (nonAdaptive (List.replicate k b))
      ⟨List.replicate k b, List.length_replicate, fun c hc => by
        rw [List.eq_of_mem_replicate hc]; exact hQ, rfl⟩
    have hw := (winsIn_nonAdaptive_iff g (List.replicate k b)).mpr
      ⟨b, List.mem_replicate.mpr ⟨by omega, rfl⟩, hb⟩
    rwa [List.length_replicate] at hw
  · rintro h S ⟨bs, hlen, hQ, rfl⟩ hw
    rw [← hlen] at hw
    obtain ⟨b, hb, hnb⟩ := (winsIn_nonAdaptive_iff g bs).mp hw
    exact hnb (h b (hQ b hb))

/-! ## Section 5: Round Amplification, Composition, and Products -/

/-- Translate a Student against `g₂ : α' → β` into a Student against `g₂ ∘ g₁` by pushing each
counterexample `a` forward to `g₁ a`. -/
def mapAnswers (f : α → α') : Student α' β → Student α β
  | .giveUp => .giveUp
  | .query b next => .query b (fun a => mapAnswers f (next (f a)))

/-- **Breaking the outer generator breaks the composition** in the same number of rounds. -/
theorem winsIn_comp_of_outer (g₁ : α → α') (g₂ : α' → β) :
    ∀ (k : Nat) (S : Student α' β), WinsIn g₂ k S → WinsIn (g₂ ∘ g₁) k (mapAnswers g₁ S)
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query b next, h => by
      rcases h with hnr | hall
      · exact Or.inl fun ⟨a, ha⟩ => hnr ⟨g₁ a, ha⟩
      · exact Or.inr fun a ha => winsIn_comp_of_outer g₁ g₂ k (next (g₁ a)) (hall (g₁ a) ha)

/-- Translate the candidates of a Student through `h : β → β'`. -/
def mapQueries (h : β → β') : Student α β → Student α β'
  | .giveUp => .giveUp
  | .query b next => .query (h b) (fun a => mapQueries h (next a))

/-- **Breaking the inner generator breaks a composition with an injective outer map.** -/
theorem winsIn_comp_of_inner (g₁ : α → β) (g₂ : β → β') (hinj : Function.Injective g₂) :
    ∀ (k : Nat) (S : Student α β), WinsIn g₁ k S → WinsIn (g₂ ∘ g₁) k (mapQueries g₂ S)
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query b next, h => by
      rcases h with hnr | hall
      · exact Or.inl fun ⟨a, ha⟩ => hnr ⟨a, hinj ha⟩
      · exact Or.inr fun a ha => winsIn_comp_of_inner g₁ g₂ hinj k (next a) (hall a (hinj ha))

/-- **Projection reduction (`winsIn_of_projection`):** if `p ∘ g` is a projection of `g` with a
section `e` (`p ∘ e = id`), every Student breaking `p ∘ g` yields one breaking `g` in the same
number of rounds by lifting candidates through `e`. -/
theorem winsIn_of_projection (g : α → β) (p : β → β') (e : β' → β) (hpe : ∀ c, p (e c) = c) :
    ∀ (k : Nat) (S : Student α β'), WinsIn (p ∘ g) k S → WinsIn g k (mapQueries e S)
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query c next, h => by
      rcases h with hnr | hall
      · refine Or.inl fun ⟨a, ha⟩ => hnr ⟨a, ?_⟩
        show p (g a) = c
        rw [ha, hpe]
      · refine Or.inr fun a ha => winsIn_of_projection g p e hpe k (next a) (hall a ?_)
        show p (g a) = c
        rw [ha, hpe]

/-- Truncate an `m`-bit string to its first `m'` bits. -/
def truncate {m' m : Nat} (h : m' ≤ m) (y : Fin m → Bool) : Fin m' → Bool :=
  fun i => y (Fin.castLE h i)

/-- Extend an `m'`-bit string by zeros to `m` bits. -/
def extendZero {m' m : Nat} (c : Fin m' → Bool) : Fin m → Bool :=
  fun j => if hj : j.val < m' then c ⟨j.val, hj⟩ else false

/-- Truncating a zero-extension returns the original string. -/
theorem truncate_extendZero {m' m : Nat} (h : m' ≤ m) (c : Fin m' → Bool) :
    truncate h (extendZero c : Fin m → Bool) = c := by
  funext i
  simp [truncate, extendZero, i.isLt]

/-- **Reduction between `dWPHP` generators (`stGame_truncation_reduction`):** a Student breaking
the truncation of `g : {0,1}^n → {0,1}^m` to its first `m'` output bits (for example the
one-bit-stretch instance `m' = n + 1`) yields a Student breaking `g` in the same number of
rounds. -/
theorem stGame_truncation_reduction {n m' m : Nat} (h : m' ≤ m)
    (g : (Fin n → Bool) → (Fin m → Bool)) (k : Nat) (S : Student (Fin n → Bool) (Fin m' → Bool))
    (hw : WinsIn (truncate h ∘ g) k S) : WinsIn g k (mapQueries extendZero S) :=
  winsIn_of_projection g (truncate h) extendZero (truncate_extendZero h) k S hw

/-- Translate a Student against `g₂ ∘ g₁` into a Student against the joint generator
`Sum.map g₁ g₂ : α ⊕ γ → γ ⊕ β`: each candidate `b` is first submitted to `g₂` (as `inr b`); the
answer `c` is then submitted to `g₁` (as `inl c`), whose answer `a` is fed back to the original
Student. -/
def decompose : Student α β → Student (α ⊕ γ) (γ ⊕ β)
  | .giveUp => .giveUp
  | .query b next => .query (.inr b) (Sum.elim (fun _ => .giveUp)
      (fun c => .query (.inl c) (Sum.elim (fun a => decompose (next a)) (fun _ => .giveUp))))

/-- **Composition lemma (`stGame_composition`):** a `k`-round Student against `g₂ ∘ g₁` yields a
`2k`-round Student against the joint generator `Sum.map g₁ g₂`, which answers queries to either
generator. -/
theorem stGame_composition (g₁ : α → γ) (g₂ : γ → β) :
    ∀ (k : Nat) (S : Student α β), WinsIn (g₂ ∘ g₁) k S →
      WinsIn (Sum.map g₁ g₂) (2 * k) (decompose S)
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query b next, h => by
      show ¬ InRange (Sum.map g₁ g₂) (.inr b) ∨ ∀ x, Sum.map g₁ g₂ x = .inr b →
        WinsIn (Sum.map g₁ g₂) (2 * k + 1) (Sum.elim (fun _ => .giveUp)
          (fun c => .query (.inl c) (Sum.elim (fun a => decompose (next a)) (fun _ => .giveUp)))
          x)
      by_cases hb : InRange g₂ b
      · refine Or.inr fun x hx => ?_
        cases x with
        | inl a => simp at hx
        | inr c =>
          simp only [Sum.map_inr, Sum.inr.injEq] at hx
          show ¬ InRange (Sum.map g₁ g₂) (.inl c) ∨ ∀ y, Sum.map g₁ g₂ y = .inl c →
            WinsIn (Sum.map g₁ g₂) (2 * k)
              (Sum.elim (fun a => decompose (next a)) (fun _ => .giveUp) y)
          by_cases hc : InRange g₁ c
          · refine Or.inr fun y hy => ?_
            cases y with
            | inl a =>
              simp only [Sum.map_inl, Sum.inl.injEq] at hy
              rcases h with hnr | hall
              · exact (hnr ⟨a, by simp [hy, hx]⟩).elim
              · exact stGame_composition g₁ g₂ k (next a) (hall a (by simp [hy, hx]))
            | inr _ => simp at hy
          · refine Or.inl fun ⟨y, hy⟩ => ?_
            cases y with
            | inl a => exact hc ⟨a, by simpa using hy⟩
            | inr _ => simp at hy
      · refine Or.inl fun ⟨x, hx⟩ => ?_
        cases x with
        | inl _ => simp at hx
        | inr c => exact hb ⟨c, by simpa using hx⟩

/-- Translate a Student against the square `g × g` into a Student against `g` that submits the two
coordinates of every candidate in two consecutive rounds. -/
def splitProd : Student (α × α) (β × β) → Student α β
  | .giveUp => .giveUp
  | .query b next => .query b.1 (fun a₁ => .query b.2 (fun a₂ => splitProd (next (a₁, a₂))))

/-- **Product rounds (`stGame_product_rounds`):** a `k`-round Student against `g × g` yields a
`2k`-round Student against `g`. -/
theorem stGame_product_rounds (g : α → β) :
    ∀ (k : Nat) (S : Student (α × α) (β × β)), WinsIn (Prod.map g g) k S →
      WinsIn g (2 * k) (splitProd S)
  | 0, _, h => h.elim
  | _ + 1, .giveUp, h => h.elim
  | k + 1, .query b next, h => by
      show ¬ InRange g b.1 ∨ ∀ a₁, g a₁ = b.1 →
        WinsIn g (2 * k + 1) (.query b.2 (fun a₂ => splitProd (next (a₁, a₂))))
      by_cases h₁ : InRange g b.1
      · refine Or.inr fun a₁ ha₁ => ?_
        show ¬ InRange g b.2 ∨ ∀ a₂, g a₂ = b.2 → WinsIn g (2 * k) (splitProd (next (a₁, a₂)))
        by_cases h₂ : InRange g b.2
        · refine Or.inr fun a₂ ha₂ => ?_
          have hpair : Prod.map g g (a₁, a₂) = b := Prod.ext ha₁ ha₂
          rcases h with hnr | hall
          · exact (hnr ⟨(a₁, a₂), hpair⟩).elim
          · exact stGame_product_rounds g k (next (a₁, a₂)) (hall (a₁, a₂) hpair)
        · exact Or.inl h₂
      · exact Or.inl h₁

/-- Embed a Student against `g` into the product `g × h`, pairing every candidate with the fixed
second coordinate `c`. -/
def liftLeft (c : β') : Student α β → Student (α × α') (β × β')
  | .giveUp => .giveUp
  | .query b next => .query (b, c) (fun p => liftLeft c (next p.1))

/-- **Breaking one factor breaks the product** in the same number of rounds. -/
theorem winsIn_prod_of_left (g : α → β) (h : α' → β') (c : β') :
    ∀ (k : Nat) (S : Student α β), WinsIn g k S → WinsIn (Prod.map g h) k (liftLeft c S)
  | 0, _, hw => hw.elim
  | _ + 1, .giveUp, hw => hw.elim
  | k + 1, .query b next, hw => by
      rcases hw with hnr | hall
      · exact Or.inl fun ⟨p, hp⟩ => hnr ⟨p.1, congrArg Prod.fst hp⟩
      · exact Or.inr fun p hp =>
          winsIn_prod_of_left g h c k (next p.1) (hall p.1 (congrArg Prod.fst hp))

/-! ## Section 6: Distinguishers, Security, and Pseudo-Surjectivity -/

/-- Number of seeds `a` whose output `g a` is accepted by the test `D`. -/
def genAccept [Fintype α] (g : α → β) (D : β → Bool) : Nat :=
  (univ.filter (fun a => D (g a) = true)).card

/-- Number of strings accepted by the test `D`. -/
def unifAccept [Fintype β] (D : β → Bool) : Nat :=
  (univ.filter (fun b => D b = true)).card

/-- **One-sided advantage at least `1 / inv` (`AdvantageAtLeast`):**
`Pr[D(g(U_α))] - Pr[D(U_β)] ≥ 1 / inv`, cross-multiplied over `|α| · |β|`. -/
def AdvantageAtLeast [Fintype α] [Fintype β] (g : α → β) (D : β → Bool) (inv : Nat) : Prop :=
  Fintype.card α * Fintype.card β ≤
    inv * (genAccept g D * Fintype.card β - unifAccept D * Fintype.card α)

/-- `g` is secure at level `1 / inv` against the test class `T`: no test in `T` has advantage at
least `1 / inv`. -/
def IsSecureAgainst [Fintype α] [Fintype β] (g : α → β) (T : (β → Bool) → Prop) (inv : Nat) :
    Prop :=
  ∀ D, T D → ¬ AdvantageAtLeast g D inv

/-- An advantage of at least `1 / inv` is also at least `1 / inv'` for `inv ≤ inv'`. -/
theorem advantageAtLeast_mono [Fintype α] [Fintype β] {g : α → β} {D : β → Bool}
    {inv inv' : Nat} (h : AdvantageAtLeast g D inv) (hle : inv ≤ inv') :
    AdvantageAtLeast g D inv' :=
  le_trans h (Nat.mul_le_mul_right _ hle)

/-- The point test accepting every string except `b`. -/
def avoidTest [DecidableEq β] (b : β) : β → Bool := fun y => decide (y ≠ b)

/-- If `b` is a non-output, the point test `avoidTest b` accepts every output of `g`. -/
theorem genAccept_avoidTest [Fintype α] [DecidableEq β] {g : α → β} {b : β}
    (hb : ¬ InRange g b) : genAccept g (avoidTest b) = Fintype.card α := by
  unfold genAccept avoidTest
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro a _
  simpa using fun h => hb ⟨a, h⟩

/-- The point test `avoidTest b` accepts all but one string. -/
theorem unifAccept_avoidTest [Fintype β] [DecidableEq β] (b : β) :
    unifAccept (avoidTest b) = Fintype.card β - 1 := by
  unfold unifAccept avoidTest
  simp only [decide_eq_true_eq]
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]

/-- **The point test of a non-output has advantage exactly `1 / |β|`:** it accepts all of
`g(U_α)` and a `1 - 1/|β|` fraction of `U_β`. -/
theorem avoidTest_advantage [Fintype α] [Fintype β] [DecidableEq β] {g : α → β} {b : β}
    (hb : ¬ InRange g b) : AdvantageAtLeast g (avoidTest b) (Fintype.card β) := by
  unfold AdvantageAtLeast
  rw [genAccept_avoidTest hb, unifAccept_avoidTest]
  obtain ⟨B, hB⟩ : ∃ B, Fintype.card β = B + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨b⟩))
  rw [hB, Nat.add_sub_cancel]
  have h1 : Fintype.card α * (B + 1) = B * Fintype.card α + Fintype.card α := by ring
  have h2 : Fintype.card α * (B + 1) - B * Fintype.card α = Fintype.card α := by
    rw [h1, Nat.add_sub_cancel_left]
  rw [h2]
  exact le_of_eq (Nat.mul_comm _ _)

/-- **A winning Student yields a distinguisher (`winsIn_gives_avoid_distinguisher`):** some
teacher-consistent candidate `b` of the Student has a point test with advantage `1 / |β|`. -/
theorem winsIn_gives_avoid_distinguisher [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    {k : Nat} {S : Student α β} (hw : WinsIn g k S) :
    ∃ b, ConsistentQuery g S b ∧ ¬ InRange g b ∧
      AdvantageAtLeast g (avoidTest b) (Fintype.card β) := by
  obtain ⟨b, hq, hb⟩ := exists_nonOutput_consistentQuery g k S hw
  exact ⟨b, hq, hb, avoidTest_advantage hb⟩

/-- **Security implies pseudo-surjectivity (`prg_implies_pseudoSurjective`):** if `g` is secure
at level `1 / |β|` against a test class `T` containing the point tests of all teacher-consistent
candidates of `C`-Students, then `g` is pseudo-surjective against `C` for every number of
rounds. -/
theorem prg_implies_pseudoSurjective [Fintype α] [Fintype β] [DecidableEq β] {g : α → β}
    {T : (β → Bool) → Prop} {C : Student α β → Prop}
    (hsec : IsSecureAgainst g T (Fintype.card β))
    (hT : ∀ S, C S → ∀ b, ConsistentQuery g S b → T (avoidTest b)) (k : Nat) :
    IsPseudoSurjective g C k := by
  intro S hS hw
  obtain ⟨b, hq, _, hadv⟩ := winsIn_gives_avoid_distinguisher g hw
  exact hsec _ (hT S hS b hq) hadv

/-- Quantitative form: security at any level `1 / inv` with `|β| ≤ inv` (a smaller advantage
threshold) suffices. -/
theorem prg_implies_pseudoSurjective_of_le [Fintype α] [Fintype β] [DecidableEq β] {g : α → β}
    {T : (β → Bool) → Prop} {C : Student α β → Prop} {inv : Nat}
    (hsec : IsSecureAgainst g T inv) (hinv : Fintype.card β ≤ inv)
    (hT : ∀ S, C S → ∀ b, ConsistentQuery g S b → T (avoidTest b)) (k : Nat) :
    IsPseudoSurjective g C k :=
  prg_implies_pseudoSurjective (fun D hD hadv => hsec D hD (advantageAtLeast_mono hadv hinv)) hT k

/-- **Honest vacuity check:** a stretching generator is never secure at level `1 / |β|` against a
test class containing all point tests. -/
theorem not_secure_of_avoidTests [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (hcard : Fintype.card α < Fintype.card β) {T : (β → Bool) → Prop}
    (hT : ∀ b, T (avoidTest b)) : ¬ IsSecureAgainst g T (Fintype.card β) := by
  intro hsec
  obtain ⟨b, hb⟩ := exists_nonOutput g hcard
  exact hsec _ (hT b) (avoidTest_advantage hb)

/-- The range test accepting exactly the outputs of `g`. -/
def rangeTest [Fintype α] [DecidableEq β] (g : α → β) : β → Bool := fun y => decide (InRange g y)

/-- **The range test has advantage at least `1/2` (`rangeTest_advantage`)** whenever
`2 |α| ≤ |β|`: it accepts every output of `g` but at most half of all strings. -/
theorem rangeTest_advantage [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (h : 2 * Fintype.card α ≤ Fintype.card β) : AdvantageAtLeast g (rangeTest g) 2 := by
  unfold AdvantageAtLeast
  have hgen : genAccept g (rangeTest g) = Fintype.card α := by
    unfold genAccept rangeTest
    rw [Finset.filter_true_of_mem, Finset.card_univ]
    intro a _
    simpa using inRange_apply g a
  have hunif : unifAccept (rangeTest g) = (univ.image g).card := by
    unfold unifAccept rangeTest
    congr 1
    ext b
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, rangeTest, InRange]
    exact decide_eq_true_iff
  rw [hgen, hunif]
  have hR := card_image_le_card g
  generalize (univ.image g).card = R at hR ⊢
  generalize Fintype.card α = A at hR h ⊢
  generalize Fintype.card β = B at h ⊢
  have h1 : R * A ≤ A * A := Nat.mul_le_mul_right A hR
  have h2 : A * (2 * A) ≤ A * B := Nat.mul_le_mul_left A h
  have h3 : A * (2 * A) = 2 * (A * A) := by ring
  have h4 : A * B = B * A := Nat.mul_comm A B
  omega

end PNP.KrajicekPseudoSurjectiveCore
