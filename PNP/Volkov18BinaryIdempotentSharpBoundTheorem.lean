/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GK12DigraphIntervalCore
import PNP.Volkov18HigginsIdempotentCore

/-!
# Sharp Linear Bound `n - 1` for Binary Idempotent Synchronizing Automata (Volkov 2019)

Complete formalization of Section 3 of Mikhail V. Volkov, *"Slowly Synchronizing Automata with
Idempotent Letters of Low Rank"*, *Journal of Automata, Languages and Combinatorics*
24(2–4):375–386 (2019) (`https://doi.org/10.25596/jalc-2019-375`,
`https://doi.org/10.48550/arXiv.1807.07048`):

1. **Unary Synchronizing DFAs, Sinks, and Inline `Lemma 4` (Rees-Quotient Reduction):**
   proves the folklore `rt ≤ n - 1` bound for unary synchronizing automata, characterizes unique
   sinks, proves closure of idempotency under subautomata and quotients, and proves `Lemma 4`
   100% inline via the minimal sink strongly connected component `S` (`restrictClosed`) and its
   Rees congruence quotient (`reesSetoid`), together with a 4-state boundary control explaining
   why `Lemma 4` requires the `≤ n` size hypothesis rather than `= n` alone.
2. **Strongly Connected Binary Idempotent Classification (`Proposition 5`, Part 1):**
   proves that every strongly connected synchronizing 2-idempotent automaton `F` has `|Q| ≤ 2`,
   is either a 1-state trivial automaton (`rt = 0`) or isomorphic to the 2-state flip-flop (`rt = 1`),
   and satisfies `rt(F) ≤ min 1 (|Q| - 1)` (correcting the published `max{1, n - 1}` typo at `n = 1`
   and establishing pairwise cycle-state distinctness explicitly from minimal return paths).
3. **Unique-Sink Predecessor-Free Induction and Full `Proposition 5` (`rt ≤ n - 1`):**
   proves every synchronizing 2-idempotent unique-sink automaton admits a predecessor-free state,
   concludes `rt ≤ n - 1` by subautomaton restriction induction, and combines both branches via
   `Lemma 4` to establish `rt(A) ≤ |Q| - 1` for every finite synchronizing 2-idempotent DFA.
4. **Sharpness Series `I_n` (`rt(I_n) = n - 1` for `n ≥ 1`) and Gusev `G_7` (`rt(G_7) = 16 > 6`):**
   proves exact tightness on `volkovI n` for all `n ≥ 1` and certifies via kernel `decide`
   that flipping one transition on `I_7` (`6.true = 0`) creates a single-non-fixed-image
   almost-idempotent automaton `gusevG7` whose reset threshold jumps from `6` to `16`.
-/

set_option autoImplicit false

namespace PNP.Volkov18BinaryIdempotentSharpBoundTheorem

open PNP.GK12DigraphIntervalCore
open PNP.GK12DigraphIntervalCore.DetAuto
open PNP.Volkov18HigginsIdempotentCore

/-! ## Section 1: Unary Bound, Sinks, Closure, and Inline `Lemma 4` (Rees Quotient) -/

section SinksAndReesQuotient

variable {Q α : Type*}

/-- A state `z` is a *sink* of `A` if every input letter fixes `z`. -/
def IsSink (A : DetAuto Q α) (z : Q) : Prop :=
  ∀ a : α, A.step z a = z

/-- `A` possesses a unique sink state. -/
def HasUniqueSink (A : DetAuto Q α) : Prop :=
  ∃! z : Q, IsSink A z

/-- Every word fixes a sink state. -/
theorem isSink_run {A : DetAuto Q α} {z : Q} (hz : IsSink A z) (w : List α) :
    A.run z w = z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DetAuto.run_cons, hz a, ih]

/-- In a synchronizing automaton, any sink `z` is the target of every reset word, is reachable
from every state, and is the unique sink. -/
theorem sync_sink_unique_and_reaches {A : DetAuto Q α} (hSync : A.IsSynchronizable)
    {z : Q} (hz : IsSink A z) :
    (∀ w : List α, A.IsSyncWord w → ∀ q : Q, A.run q w = z) ∧
      (∀ q : Q, A.Reaches q z) ∧ HasUniqueSink A := by
  have hall : ∀ w : List α, A.IsSyncWord w → ∀ q : Q, A.run q w = z := by
    intro w hw q
    rw [hw q z, isSink_run hz w]
  refine ⟨hall, fun q => ?_, ⟨z, hz, fun z' hz' => ?_⟩⟩
  · obtain ⟨w, hw⟩ := hSync
    exact ⟨w, hall w hw q⟩
  · obtain ⟨w, hw⟩ := hSync
    have h1 := hall w hw z'
    rw [isSink_run hz' w] at h1
    exact h1

/-- A strongly connected automaton with at least two states has no sink. -/
theorem stronglyConnected_no_sink [Fintype Q] (hQ : 2 ≤ Fintype.card Q) {A : DetAuto Q α}
    (hSC : A.StronglyConnected) : ∀ z : Q, ¬ IsSink A z := by
  intro z hz
  have hsub : Subsingleton Q := ⟨fun x y => by
    obtain ⟨wx, hwx⟩ := hSC z x
    obtain ⟨wy, hwy⟩ := hSC z y
    rw [isSink_run hz wx] at hwx
    rw [isSink_run hz wy] at hwy
    rw [← hwx, ← hwy]⟩
  have hle : Fintype.card Q ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- Subautomaton restriction preserves idempotency of all letters. -/
theorem allLettersIdempotent_restrictClosed (A : DetAuto Q α) (C : Finset Q)
    (hclosed : ∀ q ∈ C, ∀ a : α, A.step q a ∈ C) (hIdem : AllLettersIdempotent A) :
    AllLettersIdempotent (A.restrictClosed C hclosed) := by
  intro a q
  exact Subtype.ext (hIdem a q.val)

/-- Quotient automata preserve idempotency of all letters. -/
theorem allLettersIdempotent_quotient (A : DetAuto Q α) (s : Setoid Q) (hs : A.IsCongruence s)
    (hIdem : AllLettersIdempotent A) :
    AllLettersIdempotent (A.quotient s hs) := by
  intro a q
  refine Quotient.inductionOn q (fun x => ?_)
  change Quotient.mk s (A.step (A.step x a) a) = Quotient.mk s (A.step x a)
  rw [hIdem a x]

/-- **Unary Synchronizing Bound (Section 3):** every finite unary synchronizing automaton (`|α| ≤ 1`)
admits a reset word of length at most `|Q| - 1`. -/
theorem unary_sync_rt_le_pred [Fintype Q] [Nonempty Q] [Fintype α]
    (hAlpha : Fintype.card α ≤ 1) {A : DetAuto Q α} (hSync : A.IsSynchronizable) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ Fintype.card Q - 1 := by
  classical
  have hsubA : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hAlpha
  by_cases hE : IsEmpty α
  · obtain ⟨w₀, hw₀⟩ := hSync
    have hw_nil : w₀ = [] := by
      cases w₀ with
      | nil => rfl
      | cons a _ => exact hE.elim a
    subst hw_nil
    exact ⟨[], hw₀, Nat.zero_le _⟩
  · rw [not_isEmpty_iff] at hE
    obtain ⟨a₀⟩ := hE
    have hrep_cons : ∀ k : ℕ, [a₀] ++ List.replicate k a₀ = List.replicate k a₀ ++ [a₀] := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        calc [a₀] ++ List.replicate (k + 1) a₀
            = a₀ :: ([a₀] ++ List.replicate k a₀) := rfl
          _ = a₀ :: (List.replicate k a₀ ++ [a₀]) := by rw [ihk]
          _ = List.replicate (k + 1) a₀ ++ [a₀] := rfl
    have hrep : ∀ w : List α, w = List.replicate w.length a₀ := by
      intro w
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.length_cons, List.replicate_succ', Subsingleton.elim a a₀]
        calc a₀ :: w = a₀ :: List.replicate w.length a₀ := congrArg (a₀ :: ·) ih
          _ = [a₀] ++ List.replicate w.length a₀ := rfl
          _ = List.replicate w.length a₀ ++ [a₀] := hrep_cons w.length
    obtain ⟨w₀, hw₀⟩ := hSync
    obtain ⟨q_init⟩ := ‹Nonempty Q›
    let z : Q := A.run q_init w₀
    have hw_to_z : ∀ q : Q, A.run q w₀ = z := fun q => hw₀ q q_init
    have hz_sink : IsSink A z := by
      intro a
      rw [Subsingleton.elim a a₀]
      have hcomm : w₀ ++ [a₀] = a₀ :: w₀ := by
        rw [hrep w₀]
        exact (hrep_cons w₀.length).symm
      calc A.step z a₀ = A.run q_init (w₀ ++ [a₀]) := by simp [z, DetAuto.run_append]
        _ = A.run q_init (a₀ :: w₀) := by rw [hcomm]
        _ = A.run (A.step q_init a₀) w₀ := rfl
        _ = z := hw_to_z (A.step q_init a₀)
    have hreach_le : ∀ q : Q, A.run q (List.replicate (Fintype.card Q - 1) a₀) = z := by
      intro q
      have hex : ∃ t : ℕ, A.run q (List.replicate t a₀) = z :=
        ⟨w₀.length, by rw [← hrep w₀]; exact hw_to_z q⟩
      let t₀ := Nat.find hex
      have ht₀ : A.run q (List.replicate t₀ a₀) = z := Nat.find_spec hex
      have ht_lt : t₀ < Fintype.card Q := by
        by_contra hge
        have hle : Fintype.card Q ≤ t₀ := by omega
        let f : Fin (Fintype.card Q + 1) → Q := fun k => A.run q (List.replicate k.val a₀)
        have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
          rw [Fintype.card_fin]; omega
        have hnotinj : ¬ Function.Injective f := by
          intro hinj
          have hle_card := Fintype.card_le_of_injective f hinj
          omega
        obtain ⟨i₀, j₀, hij₀, hne₀⟩ := Function.not_injective_iff.mp hnotinj
        have hne_val : i₀.val ≠ j₀.val := fun h => hne₀ (Fin.ext h)
        have hordered : ∃ i j : Fin (Fintype.card Q + 1), i.val < j.val ∧ f i = f j := by
          rcases lt_or_gt_of_ne hne_val with hlt | hlt
          · exact ⟨i₀, j₀, hlt, hij₀⟩
          · exact ⟨j₀, i₀, hlt, hij₀.symm⟩
        obtain ⟨i, j, hlt_ij, hij⟩ := hordered
        have hj_lt_t0 : j.val < t₀ := by
          have hj_le : j.val ≤ t₀ := by omega
          by_cases hj_eq : j.val = t₀
          · have hi_lt : i.val < t₀ := by omega
            have hiz : A.run q (List.replicate i.val a₀) = z := by
              change f i = z
              rw [hij]
              change A.run q (List.replicate j.val a₀) = z
              rw [hj_eq, ht₀]
            exact False.elim (Nat.find_min hex hi_lt hiz)
          · omega
        let d := j.val - i.val
        have hd_pos : 0 < d := by omega
        have hper : ∀ m : ℕ, A.run q (List.replicate (i.val + m) a₀) =
            A.run q (List.replicate (i.val + m % d) a₀) := by
          have hstep_per : ∀ m : ℕ, A.run q (List.replicate (i.val + (m + d)) a₀) =
              A.run q (List.replicate (i.val + m) a₀) := by
            intro m
            have hadd1 : i.val + (m + d) = j.val + m := by omega
            have heq1 : List.replicate (j.val + m) a₀ =
                List.replicate j.val a₀ ++ List.replicate m a₀ := List.replicate_add ..
            have heq2 : List.replicate (i.val + m) a₀ =
                List.replicate i.val a₀ ++ List.replicate m a₀ := List.replicate_add ..
            rw [hadd1, heq1, heq2, DetAuto.run_append, DetAuto.run_append]
            change A.run (f j) (List.replicate m a₀) = A.run (f i) (List.replicate m a₀)
            rw [hij]
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ihm =>
            by_cases hm : m < d
            · rw [Nat.mod_eq_of_lt hm]
            · have hle_d : d ≤ m := by omega
              have hm_eq : i.val + m = i.val + ((m - d) + d) := by omega
              rw [hm_eq, hstep_per (m - d), ihm (m - d) (by omega)]
              have hmod : m % d = (m - d) % d := by
                have h1 : m = (m - d) + d := by omega
                conv_lhs => rw [h1, Nat.add_mod_right]
              rw [hmod]
        have hm0 : i.val + (t₀ - i.val) % d < t₀ := by
          have := Nat.mod_lt (t₀ - i.val) hd_pos
          omega
        have hz_small : A.run q (List.replicate (i.val + (t₀ - i.val) % d) a₀) = z := by
          rw [← hper (t₀ - i.val)]
          have hsum : i.val + (t₀ - i.val) = t₀ := by omega
          rw [hsum, ht₀]
        exact Nat.find_min hex hm0 hz_small
      have hsplit : Fintype.card Q - 1 = t₀ + (Fintype.card Q - 1 - t₀) := by omega
      rw [hsplit, List.replicate_add, DetAuto.run_append, ht₀, isSink_run hz_sink]
    refine ⟨List.replicate (Fintype.card Q - 1) a₀, fun s t => ?_, (List.length_replicate ..).le⟩
    rw [hreach_le s, hreach_le t]

/-- Rees equivalence relation identifying all states inside a transition-closed subset `S`. -/
def reesSetoid [DecidableEq Q] (S : Finset Q) : Setoid Q where
  r x y := x = y ∨ (x ∈ S ∧ y ∈ S)
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun he => Or.inl he.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨hx, hy⟩
       · exact h2
       · rcases h2 with rfl | ⟨_, hz⟩
         · exact Or.inr ⟨hx, hy⟩
         · exact Or.inr ⟨hx, hz⟩⟩

/-- `reesSetoid S` is a congruence on `A` whenever `S` is transition-closed. -/
theorem reesSetoid_isCongruence [DecidableEq Q] (A : DetAuto Q α) {S : Finset Q}
    (hclosed : ∀ q ∈ S, ∀ a : α, A.step q a ∈ S) :
    A.IsCongruence (reesSetoid S) := by
  intro x y a hxy
  rcases hxy with rfl | ⟨hx, hy⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hclosed x hx a, hclosed y hy a⟩

/-- Cardinality of the Rees quotient `Q / π_S`: `|Q / π_S| + |S| = |Q| + 1`. -/
theorem reesQuotient_card [Fintype Q] [DecidableEq Q] {S : Finset Q} (hSne : S.Nonempty)
    [Fintype (Quotient (reesSetoid S))] :
    Fintype.card (Quotient (reesSetoid S)) + S.card = Fintype.card Q + 1 := by
  obtain ⟨s₀, hs₀⟩ := hSne
  let e : {q : Q // q ∉ S} ⊕ Unit ≃ Quotient (reesSetoid S) :=
    { toFun := fun
        | Sum.inl ⟨q, _⟩ => Quotient.mk (reesSetoid S) q
        | Sum.inr () => Quotient.mk (reesSetoid S) s₀
      invFun := Quotient.lift
        (fun q => if h : q ∈ S then Sum.inr () else Sum.inl ⟨q, h⟩)
        (fun x y hxy => by
          rcases hxy with rfl | ⟨hx, hy⟩
          · rfl
          · simp [hx, hy])
      left_inv := fun x => by
        cases x with
        | inl q => simp [q.property]
        | inr u => cases u; simp [hs₀]
      right_inv := fun c => by
        refine Quotient.inductionOn c (fun q => ?_)
        dsimp
        split_ifs with hq
        · exact Quotient.sound (Or.inr ⟨hs₀, hq⟩)
        · rfl }
  have hcard_e := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_unit] at hcard_e
  have hcompl : Fintype.card {q : Q // q ∉ S} + S.card = Fintype.card Q := by
    have h1 : (Finset.univ.filter (fun q : Q => q ∉ S)) = Finset.univ \ S := by
      ext q; simp
    have h2 : Fintype.card {q : Q // q ∉ S} = (Finset.univ.filter (fun q : Q => q ∉ S)).card :=
      Fintype.card_subtype _
    rw [h2, h1]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  omega

/-- **Inline `Lemma 4` (Volkov Section 3, Rees-Quotient Reduction):** let `C` be any class of
finite nonempty automata over `α` closed under subautomata and quotients. If every strongly
connected or unique-sink synchronizing automaton in `C` of size `≤ |Q|` has a reset word of length
at most `|R| - 1`, then every synchronizing automaton `A ∈ C` has a reset word of length at most
`|Q| - 1`. -/
theorem volkov18_lemma4_rees_reduction {Q : Type*} [Fintype Q] [Nonempty Q]
    (A : DetAuto Q α)
    (C : ∀ {R : Type _} [Fintype R] [Nonempty R], DetAuto R α → Prop)
    (hSub : ∀ {R : Type _} [Fintype R] [Nonempty R] (B : DetAuto R α) (T : Finset R)
      (hT : ∀ q ∈ T, ∀ a : α, B.step q a ∈ T) [Nonempty {q // q ∈ T}],
      C B → C (B.restrictClosed T hT))
    (hQuot : ∀ {R : Type _} [Fintype R] [Nonempty R] (B : DetAuto R α) (s : Setoid R)
      (hs : B.IsCongruence s) [Fintype (Quotient s)] [Nonempty (Quotient s)],
      C B → C (B.quotient s hs))
    (hSC_bound : ∀ {R : Type _} [Fintype R] [Nonempty R] (B : DetAuto R α),
      Fintype.card R ≤ Fintype.card Q → C B → B.StronglyConnected → B.IsSynchronizable →
      ∃ w : List α, B.IsSyncWord w ∧ w.length ≤ Fintype.card R - 1)
    (hSink_bound : ∀ {R : Type _} [Fintype R] [Nonempty R] (B : DetAuto R α),
      Fintype.card R ≤ Fintype.card Q → C B → HasUniqueSink B → B.IsSynchronizable →
      ∃ w : List α, B.IsSyncWord w ∧ w.length ≤ Fintype.card R - 1)
    (hCA : C A) (hSync : A.IsSynchronizable) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ Fintype.card Q - 1 := by
  classical
  have hSync_orig := hSync
  obtain ⟨w₀, hw₀⟩ := hSync
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let s₀ : Q := A.run q₀ w₀
  let S : Finset Q := Finset.univ.filter (fun q => A.Reaches s₀ q)
  have hs₀S : s₀ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact A.reaches_refl s₀
  have hSne : S.Nonempty := ⟨s₀, hs₀S⟩
  have hclosed : ∀ q ∈ S, ∀ a : α, A.step q a ∈ S := by
    intro q hq a
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact A.reaches_trans hq ⟨[a], rfl⟩
  let _ : Nonempty {q : Q // q ∈ S} := ⟨⟨s₀, hs₀S⟩⟩
  let A_S := A.restrictClosed S hclosed
  have hSC_S : A_S.StronglyConnected := by
    intro x y
    have hy : y.val ∈ S := y.property
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hreach : A.Reaches x.val y.val :=
      A.reaches_trans ⟨w₀, hw₀ x.val q₀⟩ hy
    obtain ⟨u, hu⟩ := hreach
    exact ⟨u, Subtype.ext (by rw [DetAuto.restrictClosed_run_val]; exact hu)⟩
  have hSync_S : A_S.IsSynchronizable := by
    refine ⟨w₀, fun x y => Subtype.ext ?_⟩
    rw [DetAuto.restrictClosed_run_val, DetAuto.restrictClosed_run_val]
    exact hw₀ x.val y.val
  have hCard_S : Fintype.card {q : Q // q ∈ S} ≤ Fintype.card Q := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ S
  obtain ⟨w₂, hw₂_sync, hw₂_len⟩ :=
    hSC_bound A_S hCard_S (hSub A S hclosed hCA) hSC_S hSync_S
  have hcong := reesSetoid_isCongruence A hclosed
  let _ : Nonempty (Quotient (reesSetoid S)) := ⟨Quotient.mk (reesSetoid S) s₀⟩
  let A_bar := A.quotient (reesSetoid S) hcong
  have hSync_bar : A_bar.IsSynchronizable := A.isSynchronizable_quotient _ hcong hSync_orig
  have hz_bar : IsSink A_bar (Quotient.mk (reesSetoid S) s₀) := by
    intro a
    change Quotient.mk (reesSetoid S) (A.step s₀ a) = Quotient.mk (reesSetoid S) s₀
    exact Quotient.sound (Or.inr ⟨hclosed s₀ hs₀S a, hs₀S⟩)
  have hUnique_bar : HasUniqueSink A_bar :=
    (sync_sink_unique_and_reaches hSync_bar hz_bar).2.2
  have hCard_bar_eq := reesQuotient_card hSne
  have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
  have hCard_bar_le : Fintype.card (Quotient (reesSetoid S)) ≤ Fintype.card Q := by omega
  obtain ⟨w₁, hw₁_sync, hw₁_len⟩ :=
    hSink_bound A_bar hCard_bar_le (hQuot A _ hcong hCA) hUnique_bar hSync_bar
  have hw₁_to_S : ∀ q : Q, A.run q w₁ ∈ S := by
    intro q
    have hq := (sync_sink_unique_and_reaches hSync_bar hz_bar).1 w₁ hw₁_sync
      (Quotient.mk (reesSetoid S) q)
    rw [DetAuto.quotient_run] at hq
    have hr := Quotient.exact hq
    rcases hr with heq | ⟨hin, _⟩
    · rw [heq]; exact hs₀S
    · exact hin
  refine ⟨w₁ ++ w₂, fun x y => ?_, ?_⟩
  · rw [DetAuto.run_append, DetAuto.run_append]
    have hx : A.run x w₁ ∈ S := hw₁_to_S x
    have hy : A.run y w₁ ∈ S := hw₁_to_S y
    have hsub_eq := congrArg Subtype.val (hw₂_sync ⟨A.run x w₁, hx⟩ ⟨A.run y w₁, hy⟩)
    simpa [A_S, DetAuto.restrictClosed_run_val] using hsub_eq
  · rw [List.length_append]
    have hcardS_eq : Fintype.card {q : Q // q ∈ S} = S.card := by
      convert Fintype.card_coe S
    rw [hcardS_eq] at hw₂_len
    omega

/-- Concrete 4-state automaton (`C_3` on `{1, 2, 3}` plus transient state `0`) showing that
`Lemma 4` fails if the bound hypothesis is restricted only to size `= |Q|` (since `A` itself
is neither strongly connected nor has a unique sink, and every 4-state subautomaton or quotient
of `A` is isomorphic to `A`, while `rt(A) = 5 > 3`). -/
def lemma4ExactSizeCounterexample : DetAuto (Fin 4) Bool where
  step q a :=
    if a then
      match q with
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨1, by omega⟩
      | ⟨2, _⟩ => ⟨2, by omega⟩
      | ⟨3, _⟩ => ⟨1, by omega⟩
    else
      match q with
      | ⟨0, _⟩ => ⟨1, by omega⟩
      | ⟨1, _⟩ => ⟨2, by omega⟩
      | ⟨2, _⟩ => ⟨3, by omega⟩
      | ⟨3, _⟩ => ⟨1, by omega⟩

/-- Verification of `lemma4ExactSizeCounterexample`: synchronizing with `[false, true, false, false, true]`
of length `5`, zero words of length `≤ 3` synchronize it, not strongly connected, and zero sinks. -/
theorem lemma4_exact_size_boundary_witness :
    lemma4ExactSizeCounterexample.IsSyncWord [false, true, false, false, true] ∧
      (∀ w : List Bool, w.length ≤ 3 → ¬ lemma4ExactSizeCounterexample.IsSyncWord w) ∧
      ¬ lemma4ExactSizeCounterexample.StronglyConnected ∧
      ¬ HasUniqueSink lemma4ExactSizeCounterexample := by
  have hbfs : noSingletonWithin lemma4ExactSizeCounterexample.step [false, true] 3
      [fullBitmask 4] = true := by decide
  refine ⟨?_, noSingletonWithin_sound (by omega) lemma4ExactSizeCounterexample [false, true]
      (fun a => by cases a <;> simp) 3 hbfs, ?_, ?_⟩
  · intro s t
    fin_cases s <;> fin_cases t <;> rfl
  · intro hSC
    obtain ⟨w, hw⟩ := hSC ⟨1, by omega⟩ ⟨0, by omega⟩
    have hclosed : ∀ u : List Bool, ∀ q : Fin 4, 1 ≤ q.val →
        1 ≤ (lemma4ExactSizeCounterexample.run q u).val := by
      intro u
      induction u with
      | nil => intro q hq; exact hq
      | cons a u ih =>
        intro q hq
        rw [DetAuto.run_cons]
        apply ih
        fin_cases q <;> cases a <;> simp [lemma4ExactSizeCounterexample] at hq ⊢
    have hge1 := hclosed w ⟨1, by omega⟩ (by simp)
    rw [hw] at hge1
    simp at hge1
  · rintro ⟨z, hz, _⟩
    have h0 := hz false
    fin_cases z <;> simp [lemma4ExactSizeCounterexample] at h0

end SinksAndReesQuotient

/-! ## Section 2: Strongly Connected Binary Idempotent Classification (`Proposition 5`, Part 1) -/

section StronglyConnectedBinaryIdempotent

variable {Q α : Type*}

/-- The classic 2-state flip-flop automaton with two constant (idempotent) letters. -/
def flipFlopAuto : DetAuto (Fin 2) Bool where
  step _ a := if a then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Every letter of `flipFlopAuto` is idempotent. -/
theorem flipFlopAuto_allLettersIdempotent : AllLettersIdempotent flipFlopAuto := by
  intro a q
  fin_cases q <;> cases a <;> rfl

/-- `flipFlopAuto` is strongly connected. -/
theorem flipFlopAuto_stronglyConnected : flipFlopAuto.StronglyConnected := by
  intro x y
  fin_cases y
  · exact ⟨[false], by fin_cases x <;> rfl⟩
  · exact ⟨[true], by fin_cases x <;> rfl⟩

/-- `flipFlopAuto` has exact reset threshold `1`. -/
theorem flipFlopAuto_hasResetThreshold : HasResetThreshold flipFlopAuto 1 := by
  refine ⟨⟨[false], fun s t => ?_, rfl⟩, fun w hw =>
    one_le_length_of_isSyncWord_of_two_le (by rw [Fintype.card_fin]) hw⟩
  fin_cases s <;> fin_cases t <;> rfl

private def altBA {α : Type*} (a b : α) : ℕ → List α
  | 0 => [b]
  | m + 1 => b :: a :: altBA a b m

private def repAB {α : Type*} (a b : α) : ℕ → List α
  | 0 => []
  | k + 1 => repAB a b k ++ [a, b]

private theorem altBA_length {α : Type*} (a b : α) (m : ℕ) :
    (altBA a b m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [altBA, List.length_cons, ih]
    omega

private theorem repAB_length {α : Type*} (a b : α) (k : ℕ) :
    (repAB a b k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repAB, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem repAB_succ_front {α : Type*} (a b : α) (m : ℕ) :
    repAB a b (m + 1) = a :: altBA a b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc repAB a b (m + 2) = repAB a b (m + 1) ++ [a, b] := rfl
      _ = (a :: altBA a b m) ++ [a, b] := by rw [ih]
      _ = a :: (altBA a b m ++ [a, b]) := rfl
      _ = a :: altBA a b (m + 1) := by
        congr 1
        clear ih
        induction m with
        | zero => rfl
        | succ k ihk => simp only [altBA, List.cons_append] at ihk ⊢; rw [ihk]

private theorem altBA_getLast_eq {α : Type*} (a b : α) (m : ℕ) :
    ∃ u : List α, altBA a b m = u ++ [b] := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨b :: a :: u, by simp [altBA, hu]⟩

private theorem altBA_of_alternating {α : Type*} (a b : α) (hab : a ≠ b) :
    ∀ (n : ℕ) (u : List α), u.length ≤ n →
      (∀ c ∈ u, c = a ∨ c = b) →
      (∃ t, u = b :: t) →
      (∃ s, u = s ++ [b]) →
      (∀ p x y q, u ≠ p ++ x :: y :: q ∨ x ≠ y) →
      ∃ m : ℕ, u = altBA a b m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hlen hall ⟨t, hhead⟩ ⟨s, hlast⟩ hnoadj
    rw [hhead] at hlen hall hlast hnoadj
    cases t with
    | nil =>
      exact ⟨0, by rw [hhead]; rfl⟩
    | cons c rest =>
      have hc_ne_b : c ≠ b := by
        intro hcb
        rcases hnoadj [] b b rest with hne | hne
        · exact hne (by simp [hcb])
        · exact hne rfl
      have hc_eq_a : c = a := by
        rcases hall c (by simp) with hca | hcb
        · exact hca
        · exact absurd hcb hc_ne_b
      subst c
      cases rest with
      | nil =>
        have hlen_s : s.length + 1 = 2 := by
          have := congrArg List.length hlast
          simpa using this
        have hs1 : s.length = 1 := by omega
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hs1
        rw [hx] at hlast
        simp at hlast
        exact absurd hlast.2 hab
      | cons d rest' =>
        have hd_ne_a : d ≠ a := by
          intro hda
          rcases hnoadj [b] a a rest' with hne | hne
          · exact hne (by simp [hda])
          · exact hne rfl
        have hd_eq_b : d = b := by
          rcases hall d (by simp) with hda | hdb
          · exact absurd hda hd_ne_a
          · exact hdb
        subst d
        have hlast' : ∃ s', b :: rest' = s' ++ [b] := by
          have hs_ne : s ≠ [] := by
            intro hs0
            rw [hs0] at hlast
            simp at hlast
          obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hs_ne
          rw [hxs] at hlast
          simp only [List.cons_append, List.cons.injEq] at hlast
          have hxs_ne : xs ≠ [] := by
            intro h0
            rw [h0] at hlast
            simp at hlast
          obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hxs_ne
          rw [hys] at hlast
          simp only [List.cons_append, List.cons.injEq] at hlast
          exact ⟨ys, hlast.2.2⟩
        have hnoadj' : ∀ p x y q, b :: rest' ≠ p ++ x :: y :: q ∨ x ≠ y := by
          intro p x y q
          rcases hnoadj (b :: a :: p) x y q with hne | hne
          · left
            intro heq
            exact hne (by simp [heq])
          · right; exact hne
        obtain ⟨m, hm⟩ := ih (b :: rest').length (by simp only [List.length_cons] at hlen ⊢; omega)
          (b :: rest') le_rfl (fun z hz => hall z (by simp at hz ⊢; tauto))
          ⟨rest', rfl⟩ hlast' hnoadj'
        refine ⟨m + 1, ?_⟩
        rw [hhead, hm]
        rfl

/-- **Sharpened Strongly Connected 2-Idempotent Classification (`Proposition 5`, Part 1):**
every finite strongly connected synchronizing automaton `F` over at most 2 idempotent letters
satisfies `|Q| ≤ 2`, has a reset word of length `≤ min 1 (|Q| - 1) ≤ |Q| - 1`, and when
`|Q| = 2` has `|α| = 2`, is flip-flop isomorphic, and has exact `HasResetThreshold F 1`. -/
theorem sc_two_idempotent_classification [Fintype Q] [Nonempty Q] [Fintype α]
    (hAlpha : Fintype.card α ≤ 2) (F : DetAuto Q α) (hIdem : AllLettersIdempotent F)
    (hSC : F.StronglyConnected) (hSync : F.IsSynchronizable) :
    Fintype.card Q ≤ 2 ∧
      (∃ w : List α, F.IsSyncWord w ∧ w.length ≤ min 1 (Fintype.card Q - 1)) ∧
      (Fintype.card Q = 2 →
        Fintype.card α = 2 ∧
        ∃ (a b : α) (e : Q ≃ Fin 2), a ≠ b ∧
          (∀ q : Q, e (F.step q a) = ⟨1, by omega⟩) ∧
          (∀ q : Q, e (F.step q b) = ⟨0, by omega⟩) ∧
          HasResetThreshold F 1) := by
  classical
  by_cases hQ1 : Fintype.card Q ≤ 1
  · have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hQ1
    refine ⟨by omega, ⟨[], fun _ _ => Subsingleton.elim _ _, by simp⟩, fun hQ2 => by omega⟩
  · have hQ2 : 2 ≤ Fintype.card Q := by omega
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    have hnotSink : ¬ IsSink F q₀ := stronglyConnected_no_sink hQ2 hSC q₀
    have hex_a : ∃ a : α, F.step q₀ a ≠ q₀ := by
      by_contra hall
      push Not at hall
      exact hnotSink hall
    obtain ⟨a, ha_ne⟩ := hex_a
    let p₀ : Q := F.step q₀ a
    have hp₀_ne : p₀ ≠ q₀ := ha_ne
    have hex_w : ∃ len : ℕ, ∃ w : List α, w.length = len ∧ F.run p₀ w = q₀ := by
      obtain ⟨w, hw⟩ := hSync
      obtain ⟨u, hu⟩ := hSC p₀ q₀
      exact ⟨u.length, u, rfl, hu⟩
    let L := Nat.find hex_w
    obtain ⟨w, hw_len, hw_eq⟩ := Nat.find_spec hex_w
    have hw_ne_nil : w ≠ [] := by
      intro h0
      rw [h0, DetAuto.run_nil] at hw_eq
      exact hp₀_ne hw_eq
    have hex_b : ∃ b : α, b ≠ a := by
      by_contra hno
      push Not at hno
      have hfix_a : ∀ u : List α, F.run p₀ u = p₀ := by
        intro u
        induction u with
        | nil => rfl
        | cons c u ih =>
          rw [DetAuto.run_cons, hno c]
          have hid : F.step p₀ a = p₀ := hIdem a q₀
          rw [hid, ih]
      exact hp₀_ne ((hfix_a w).symm.trans hw_eq)
    obtain ⟨b, hba⟩ := hex_b
    have hAlpha_eq2 : Fintype.card α = 2 := by
      have hpair_le : ({a, b} : Finset α).card ≤ Fintype.card α := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_pair hba.symm] at hpair_le
      omega
    have hall_ab : ∀ c : α, c = a ∨ c = b := by
      have hsub_eq : ({a, b} : Finset α) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_pair hba.symm, Finset.card_univ]
        omega
      intro c
      have hc : c ∈ ({a, b} : Finset α) := by rw [hsub_eq]; exact Finset.mem_univ c
      simpa using hc
    have hnot_head_a : ∀ t : List α, w ≠ a :: t := by
      intro t hwat
      rw [hwat, DetAuto.run_cons] at hw_eq
      have hid : F.step p₀ a = p₀ := hIdem a q₀
      rw [hid] at hw_eq
      have hlt : t.length < L := by
        change t.length < Nat.find hex_w
        rw [← hw_len, hwat, List.length_cons]
        omega
      exact Nat.find_min hex_w hlt ⟨t, rfl, hw_eq⟩
    have hhead_b : ∃ t, w = b :: t := by
      obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hw_ne_nil
      rcases hall_ab c with rfl | rfl
      · exact absurd hct (hnot_head_a t)
      · exact ⟨t, hct⟩
    have hnoadj : ∀ p x y q, w ≠ p ++ x :: y :: q ∨ x ≠ y := by
      intro p x y q
      by_cases hxy : x = y
      · subst hxy
        left
        intro heq
        have hrun : F.run p₀ (p ++ x :: q) = q₀ := by
          rw [← hw_eq, heq, DetAuto.run_append, DetAuto.run_append]
          simp only [DetAuto.run_cons]
          rw [hIdem x]
        have hlt : (p ++ x :: q).length < L := by
          change (p ++ x :: q).length < Nat.find hex_w
          rw [← hw_len, heq, List.length_append, List.length_append]
          simp only [List.length_cons]
          omega
        exact Nat.find_min hex_w hlt ⟨p ++ x :: q, rfl, hrun⟩
      · exact Or.inr hxy
    have hnot_last_a : ∀ s, w ≠ s ++ [a] := by
      intro s hsa
      rw [hsa, DetAuto.run_append] at hw_eq
      simp only [DetAuto.run_cons, DetAuto.run_nil] at hw_eq
      have hstep : F.step q₀ a = q₀ := by
        rw [← hw_eq, hIdem a]
      exact ha_ne hstep
    have hlast_b : ∃ s, w = s ++ [b] := by
      have hdrop : w = w.dropLast ++ [w.getLast hw_ne_nil] :=
        (List.dropLast_append_getLast hw_ne_nil).symm
      rcases hall_ab (w.getLast hw_ne_nil) with hga | hgb
      · rw [hga] at hdrop
        exact absurd hdrop (hnot_last_a w.dropLast)
      · rw [hgb] at hdrop
        exact ⟨w.dropLast, hdrop⟩
    obtain ⟨m, hm_eq⟩ := altBA_of_alternating a b hba.symm w.length w le_rfl
      (fun c _ => hall_ab c) hhead_b hlast_b hnoadj
    let k := m + 1
    have hk_pos : 1 ≤ k := by omega
    have haw_eq : a :: w = repAB a b k := by
      rw [hm_eq, repAB_succ_front]
    let qSeq : ℕ → Q := fun i => F.run q₀ (repAB a b i)
    let pSeq : ℕ → Q := fun i => F.step (qSeq i) a
    have hq0 : qSeq 0 = q₀ := rfl
    have hp0 : pSeq 0 = p₀ := rfl
    have hqk : qSeq k = q₀ := by
      dsimp [qSeq]
      rw [← haw_eq, DetAuto.run_cons]
      exact hw_eq
    have hq_b : ∀ i : ℕ, F.step (qSeq i) b = qSeq i := by
      intro i
      cases i with
      | zero =>
        obtain ⟨u, hu⟩ := altBA_getLast_eq a b m
        have hq0_eq : q₀ = F.step (F.run p₀ u) b := by
          rw [← hw_eq, hm_eq, hu, DetAuto.run_append]
          rfl
        rw [hq0, hq0_eq, hIdem b]
      | succ i =>
        have hstep : qSeq (i + 1) = F.step (pSeq i) b := by
          dsimp [qSeq, pSeq, repAB]
          rw [DetAuto.run_append]
          rfl
        rw [hstep, hIdem b]
    have hp_a : ∀ i : ℕ, F.step (pSeq i) a = pSeq i := fun i => hIdem a (qSeq i)
    have hp_b : ∀ i : ℕ, F.step (pSeq i) b = qSeq (i + 1) := by
      intro i
      dsimp [qSeq, pSeq, repAB]
      rw [DetAuto.run_append]
      rfl
    have hq_per : ∀ i : ℕ, qSeq (i + k) = qSeq i := by
      intro i
      induction i with
      | zero => simp [hqk, hq0]
      | succ i ih =>
        calc qSeq (i + 1 + k) = qSeq (i + k + 1) := by rw [show i + 1 + k = i + k + 1 by omega]
          _ = F.step (F.step (qSeq (i + k)) a) b := (hp_b (i + k)).symm
          _ = F.step (F.step (qSeq i) a) b := by rw [ih]
          _ = qSeq (i + 1) := hp_b i
    have hq_mod : ∀ i : ℕ, qSeq i = qSeq (i % k) := by
      intro i
      have hdiv : i = i % k + k * (i / k) := (Nat.mod_add_div i k).symm
      conv_lhs => rw [hdiv]
      induction (i / k) with
      | zero => simp
      | succ t iht =>
        have hadd : i % k + k * (t + 1) = (i % k + k * t) + k := by ring
        rw [hadd, hq_per, iht]
    have hp_mod : ∀ i : ℕ, pSeq i = pSeq (i % k) := by
      intro i
      dsimp [pSeq]
      rw [hq_mod i]
    have hq_inj : ∀ i j : ℕ, i < j → j < k → qSeq i ≠ qSeq j := by
      intro i j hij hjk heq
      have hrep_add : ∀ x y : ℕ, repAB a b (x + y) = repAB a b x ++ repAB a b y := by
        intro x y
        induction y with
        | zero => simp [repAB]
        | succ y ihy =>
          calc repAB a b (x + (y + 1)) = repAB a b (x + y) ++ [a, b] := rfl
            _ = (repAB a b x ++ repAB a b y) ++ [a, b] := by rw [ihy]
            _ = repAB a b x ++ repAB a b (y + 1) := by simp [repAB, List.append_assoc]
      have htail : F.run (qSeq j) (repAB a b (k - j)) = q₀ := by
        dsimp [qSeq]
        rw [← DetAuto.run_append, ← hrep_add, show j + (k - j) = k by omega]
        exact hqk
      rw [← heq] at htail
      by_cases hi0 : i = 0
      · subst hi0
        have hj1 : 1 ≤ j := hij
        have hrun_j : F.run p₀ (altBA a b (j - 1)) = q₀ := by
          have h1 : a :: altBA a b (j - 1) = repAB a b j := by
            have hrec := (repAB_succ_front a b (j - 1)).symm
            rwa [show j - 1 + 1 = j by omega] at hrec
          rw [← hq0, heq]
          dsimp [qSeq]
          rw [← h1, DetAuto.run_cons]
        have hlen_j : (altBA a b (j - 1)).length < L := by
          change (altBA a b (j - 1)).length < Nat.find hex_w
          rw [altBA_length, ← hw_len, hm_eq, altBA_length]
          omega
        exact Nat.find_min hex_w hlen_j ⟨altBA a b (j - 1), rfl, hrun_j⟩
      · have hi1 : 1 ≤ i := by omega
        have h1 : a :: altBA a b (i - 1) = repAB a b i := by
          have hrec := (repAB_succ_front a b (i - 1)).symm
          rwa [show i - 1 + 1 = i by omega] at hrec
        have hrun_ij : F.run p₀ (altBA a b (i - 1) ++ repAB a b (k - j)) = q₀ := by
          rw [DetAuto.run_append]
          have hqi : F.run p₀ (altBA a b (i - 1)) = qSeq i := by
            dsimp [qSeq]
            rw [← h1, DetAuto.run_cons]
          rw [hqi]
          exact htail
        have hlen_ij : (altBA a b (i - 1) ++ repAB a b (k - j)).length < L := by
          change (altBA a b (i - 1) ++ repAB a b (k - j)).length < Nat.find hex_w
          rw [List.length_append, altBA_length, repAB_length, ← hw_len, hm_eq, altBA_length]
          omega
        exact Nat.find_min hex_w hlen_ij ⟨_, rfl, hrun_ij⟩
    have hp_inj : ∀ i j : ℕ, i < j → j < k → pSeq i ≠ pSeq j := by
      intro i j hij hjk heq
      have hrun_tail : F.run (pSeq j) (b :: repAB a b (k - j - 1)) = q₀ := by
        rw [DetAuto.run_cons, hp_b]
        dsimp [qSeq]
        rw [← DetAuto.run_append]
        have hrep_add : ∀ x y : ℕ, repAB a b (x + y) = repAB a b x ++ repAB a b y := by
          intro x y
          induction y with
          | zero => simp [repAB]
          | succ y ihy =>
            calc repAB a b (x + (y + 1)) = repAB a b (x + y) ++ [a, b] := rfl
              _ = (repAB a b x ++ repAB a b y) ++ [a, b] := by rw [ihy]
              _ = repAB a b x ++ repAB a b (y + 1) := by simp [repAB, List.append_assoc]
        rw [← hrep_add, show j + 1 + (k - j - 1) = k by omega]
        exact hqk
      rw [← heq] at hrun_tail
      let pref : List α := match i with | 0 => [] | i' + 1 => altBA a b i' ++ [a]
      have hpref_run : F.run p₀ pref = pSeq i := by
        cases i with
        | zero => exact hp0.symm
        | succ i' =>
          dsimp [pref, pSeq, qSeq]
          rw [DetAuto.run_append]
          have h1 : a :: altBA a b i' = repAB a b (i' + 1) := (repAB_succ_front a b i').symm
          rw [← h1, DetAuto.run_cons]
          rfl
      have hpref_len : pref.length = 2 * i := by
        cases i with
        | zero => rfl
        | succ i' =>
          simp only [pref, List.length_append, altBA_length, List.length_cons, List.length_nil]
          omega
      have hrun_ij : F.run p₀ (pref ++ (b :: repAB a b (k - j - 1))) = q₀ := by
        rw [DetAuto.run_append, hpref_run]
        exact hrun_tail
      have hlen_ij : (pref ++ (b :: repAB a b (k - j - 1))).length < L := by
        change (pref ++ (b :: repAB a b (k - j - 1))).length < Nat.find hex_w
        rw [List.length_append, hpref_len, List.length_cons, repAB_length, ← hw_len, hm_eq,
          altBA_length]
        omega
      exact Nat.find_min hex_w hlen_ij ⟨_, rfl, hrun_ij⟩
    have hk_eq1 : k = 1 := by
      by_contra hkne1
      have hk2 : 2 ≤ k := by omega
      have hswitch : ∀ v : List α, ∃ ℓ : ℕ,
          (F.run (qSeq 0) v = qSeq (ℓ % k) ∧ F.run (qSeq 1) v = qSeq ((ℓ + 1) % k)) ∨
          (F.run (qSeq 0) v = pSeq (ℓ % k) ∧ F.run (qSeq 1) v = pSeq ((ℓ + 1) % k)) := by
        intro v
        induction v using List.reverseRecOn with
        | nil =>
          refine ⟨0, Or.inl ⟨?_, ?_⟩⟩
          · simp [Nat.zero_mod]
          · simp [Nat.mod_eq_of_lt hk2]
        | append_singleton v c ih =>
          obtain ⟨ℓ, hℓ | hℓ⟩ := ih
          · rcases hall_ab c with rfl | rfl
            · refine ⟨ℓ, Or.inr ⟨?_, ?_⟩⟩
              · rw [DetAuto.run_append, hℓ.1]; rfl
              · rw [DetAuto.run_append, hℓ.2]; rfl
            · refine ⟨ℓ, Or.inl ⟨?_, ?_⟩⟩
              · rw [DetAuto.run_append, hℓ.1]; exact hq_b (ℓ % k)
              · rw [DetAuto.run_append, hℓ.2]; exact hq_b ((ℓ + 1) % k)
          · rcases hall_ab c with rfl | rfl
            · refine ⟨ℓ, Or.inr ⟨?_, ?_⟩⟩
              · rw [DetAuto.run_append, hℓ.1]; exact hp_a (ℓ % k)
              · rw [DetAuto.run_append, hℓ.2]; exact hp_a ((ℓ + 1) % k)
            · refine ⟨ℓ + 1, Or.inl ⟨?_, ?_⟩⟩
              · rw [DetAuto.run_append, hℓ.1]; exact (hp_b (ℓ % k)).trans (by
                  rw [hq_mod (ℓ % k + 1)]
                  congr 1
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
              · rw [DetAuto.run_append, hℓ.2]; exact (hp_b ((ℓ + 1) % k)).trans (by
                  rw [hq_mod ((ℓ + 1) % k + 1)]
                  congr 1
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
      obtain ⟨ws, hws⟩ := hSync
      obtain ⟨ℓ, hℓ | hℓ⟩ := hswitch ws
      · have heq := hℓ.1.symm.trans ((hws (qSeq 0) (qSeq 1)).trans hℓ.2)
        have hmod_ne : ℓ % k ≠ (ℓ + 1) % k := by
          intro hm
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)] at hm
          set r := ℓ % k
          have hr : r < k := Nat.mod_lt _ hk_pos
          by_cases hr1 : r + 1 < k
          · rw [Nat.mod_eq_of_lt hr1] at hm; omega
          · have hrk : r + 1 = k := by omega
            rw [hrk, Nat.mod_self] at hm; omega
        rcases lt_or_gt_of_ne hmod_ne with hlt | hlt
        · exact hq_inj _ _ hlt (Nat.mod_lt _ hk_pos) heq
        · exact hq_inj _ _ hlt (Nat.mod_lt _ hk_pos) heq.symm
      · have heq := hℓ.1.symm.trans ((hws (qSeq 0) (qSeq 1)).trans hℓ.2)
        have hmod_ne : ℓ % k ≠ (ℓ + 1) % k := by
          intro hm
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)] at hm
          set r := ℓ % k
          have hr : r < k := Nat.mod_lt _ hk_pos
          by_cases hr1 : r + 1 < k
          · rw [Nat.mod_eq_of_lt hr1] at hm; omega
          · have hrk : r + 1 = k := by omega
            rw [hrk, Nat.mod_self] at hm; omega
        rcases lt_or_gt_of_ne hmod_ne with hlt | hlt
        · exact hp_inj _ _ hlt (Nat.mod_lt _ hk_pos) heq
        · exact hp_inj _ _ hlt (Nat.mod_lt _ hk_pos) heq.symm
    have hq1_eq_q0 : qSeq 1 = q₀ := by rw [← hk_eq1]; exact hqk
    have hp₀_b : F.step p₀ b = q₀ := by rw [← hp0, hp_b 0, hq1_eq_q0]
    have hq₀_b : F.step q₀ b = q₀ := hq_b 0
    have hp₀_a : F.step p₀ a = p₀ := hp_a 0
    have hclosed : ∀ x : Q, x = q₀ ∨ x = p₀ := by
      intro x
      obtain ⟨ux, hux⟩ := hSC q₀ x
      suffices hmem : ∀ u : List α, ∀ s : Q, (s = q₀ ∨ s = p₀) → F.run s u = q₀ ∨ F.run s u = p₀ by
        rw [← hux]
        exact hmem ux q₀ (Or.inl rfl)
      intro u
      induction u with
      | nil => intro s hs; exact hs
      | cons c u ih =>
        intro s hs
        rw [DetAuto.run_cons]
        apply ih
        rcases hs with rfl | rfl <;> rcases hall_ab c with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl hq₀_b
        · exact Or.inr hp₀_a
        · exact Or.inl hp₀_b
    have hQ_le2 : Fintype.card Q ≤ 2 := by
      have hsub_univ : Finset.univ ⊆ ({q₀, p₀} : Finset Q) := by
        intro x _
        rcases hclosed x with rfl | rfl <;> simp
      calc Fintype.card Q = (Finset.univ : Finset Q).card := (Finset.card_univ).symm
        _ ≤ ({q₀, p₀} : Finset Q).card := Finset.card_le_card hsub_univ
        _ ≤ 2 := Finset.card_le_two
    have hQ_eq2 : Fintype.card Q = 2 := by omega
    have hsync_a : F.IsSyncWord [a] := fun s t => by
      rcases hclosed s with rfl | rfl <;> rcases hclosed t with rfl | rfl
      · rfl
      · exact hp₀_a.symm
      · exact hp₀_a
      · rfl
    refine ⟨hQ_le2, ⟨[a], hsync_a, by simp only [List.length_cons, List.length_nil]; omega⟩,
      fun _ => ?_⟩
    let e : Q ≃ Fin 2 :=
      { toFun := fun x => if x = q₀ then ⟨0, by omega⟩ else ⟨1, by omega⟩
        invFun := fun i => match i with | ⟨0, _⟩ => q₀ | ⟨1, _⟩ => p₀
        left_inv := fun x => by
          rcases hclosed x with rfl | rfl
          · simp
          · simp [hp₀_ne]
        right_inv := fun i => by
          fin_cases i
          · simp
          · simp [hp₀_ne] }
    refine ⟨hAlpha_eq2, a, b, e, hba.symm, ?_, ?_, ?_⟩
    · intro q
      rcases hclosed q with rfl | rfl
      · simp [e, ha_ne]
      · simp [e, hp₀_a, hp₀_ne]
    · intro q
      rcases hclosed q with rfl | rfl
      · simp [e, hq₀_b]
      · simp [e, hp₀_b]
    · exact ⟨⟨[a], hsync_a, rfl⟩, fun u hu => one_le_length_of_isSyncWord_of_two_le hQ2 hu⟩

end StronglyConnectedBinaryIdempotent

/-! ## Section 3: Unique-Sink Binary Idempotent Induction, Full Proposition 5, `I_n`, and `G_7` -/

section UniqueSinkAndSharpness

variable {Q α : Type*}

/-- State `q` has a strict predecessor `p ≠ q` mapping to `q` in one letter step. -/
def HasPredecessor (S : DetAuto Q α) (q : Q) : Prop :=
  ∃ p : Q, p ≠ q ∧ ∃ a : α, S.step p a = q

/-- **Predecessor-Free Existence Lemma (`Volkov Proposition 5`, Part 2):** every finite
synchronizing automaton over at most 2 idempotent letters with a sink `z` admits at least one
state with no strict predecessor. -/
theorem exists_predecessor_free_of_sink [Fintype Q] [Nonempty Q] [Fintype α]
    (hAlpha : Fintype.card α ≤ 2) (S : DetAuto Q α) (hIdem : AllLettersIdempotent S)
    (hSync : S.IsSynchronizable) {z : Q} (hz : IsSink S z) :
    ∃ q : Q, ¬ HasPredecessor S q := by
  classical
  by_contra hno
  push Not at hno
  choose pred hpred_ne predLet hpred_step using hno
  obtain ⟨x₀⟩ := ‹Nonempty Q›
  let f : Fin (Fintype.card Q + 1) → Q := fun k => pred^[k.val] x₀
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    rw [Fintype.card_fin]; omega
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle_card := Fintype.card_le_of_injective f hinj
    omega
  obtain ⟨i₀, j₀, hij₀, hne₀⟩ := Function.not_injective_iff.mp hnotinj
  have hne_val : i₀.val ≠ j₀.val := fun h => hne₀ (Fin.ext h)
  have hordered : ∃ i j : Fin (Fintype.card Q + 1), i.val < j.val ∧ f i = f j := by
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    · exact ⟨i₀, j₀, hlt, hij₀⟩
    · exact ⟨j₀, i₀, hlt, hij₀.symm⟩
  obtain ⟨i, j, hlt, hij⟩ := hordered
  let u : Q := pred^[i.val] x₀
  let d : ℕ := j.val - i.val
  have hd_pos : 0 < d := by omega
  have hu_cycle : pred^[d] u = u := by
    dsimp [u, d]
    rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega]
    exact hij.symm
  let cyc : Finset Q := Finset.univ.image (fun m : Fin d => pred^[m.val] u)
  have hu_mem : u ∈ cyc :=
    Finset.mem_image.mpr ⟨⟨0, hd_pos⟩, Finset.mem_univ _, rfl⟩
  have hcyc_closed : ∀ y ∈ cyc, ∀ e : α, S.step y e ∈ cyc := by
    intro y hy e
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
    let y_prev : Q := pred (pred^[m.val] u)
    have hy_prev_mem : y_prev ∈ cyc := by
      dsimp [y_prev]
      rw [← Function.iterate_succ_apply' pred m.val, Nat.succ_eq_add_one]
      by_cases hm : m.val + 1 < d
      · exact Finset.mem_image.mpr ⟨⟨m.val + 1, hm⟩, Finset.mem_univ _, rfl⟩
      · have hmd : m.val + 1 = d := by omega
        rw [hmd, hu_cycle]
        exact hu_mem
    let c₁ : α := predLet (pred^[m.val] u)
    have hstep_c1 : S.step (pred^[m.val] u) c₁ = pred^[m.val] u := by
      have h1 := hpred_step (pred^[m.val] u)
      calc S.step (pred^[m.val] u) c₁ = S.step (S.step (pred (pred^[m.val] u)) c₁) c₁ := by
            rw [h1]
        _ = S.step (pred (pred^[m.val] u)) c₁ := hIdem c₁ _
        _ = pred^[m.val] u := h1
    let m_next : Fin d := if hm0 : m.val = 0 then ⟨d - 1, by omega⟩ else ⟨m.val - 1, by omega⟩
    let y_next : Q := pred^[m_next.val] u
    have hy_next_mem : y_next ∈ cyc :=
      Finset.mem_image.mpr ⟨m_next, Finset.mem_univ _, rfl⟩
    have hpred_next : pred y_next = pred^[m.val] u := by
      dsimp [y_next, m_next]
      split_ifs with hm0
      · rw [← Function.iterate_succ_apply' pred (d - 1), Nat.succ_eq_add_one,
          show d - 1 + 1 = d by omega, hu_cycle, hm0, Function.iterate_zero_apply]
      · rw [← Function.iterate_succ_apply' pred (m.val - 1), Nat.succ_eq_add_one,
          show m.val - 1 + 1 = m.val by omega]
    let c₂ : α := predLet y_next
    have hstep_c2 : S.step (pred^[m.val] u) c₂ = y_next := by
      rw [← hpred_next]
      exact hpred_step y_next
    have hc1_ne_c2 : c₁ ≠ c₂ := by
      intro heq
      have hy_eq : pred^[m.val] u = y_next := by
        rw [← hstep_c1, heq, hstep_c2]
      exact (hpred_ne y_next) (hpred_next.trans hy_eq)
    have he_pair : e = c₁ ∨ e = c₂ := by
      have hsub_eq : ({c₁, c₂} : Finset α) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_pair hc1_ne_c2, Finset.card_univ]
        exact hAlpha
      have he : e ∈ ({c₁, c₂} : Finset α) := by rw [hsub_eq]; exact Finset.mem_univ e
      simpa using he
    rcases he_pair with rfl | rfl
    · rw [hstep_c1]
      exact hy
    · rw [hstep_c2]
      exact hy_next_mem
  have hz_not_mem : z ∉ cyc := by
    intro hz_cyc
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hz_cyc
    let m_next : Fin d := if hm0 : m.val = 0 then ⟨d - 1, by omega⟩ else ⟨m.val - 1, by omega⟩
    let y_next : Q := pred^[m_next.val] u
    have hpred_next : pred y_next = z := by
      dsimp [y_next, m_next]
      rw [← hm]
      split_ifs with hm0
      · rw [← Function.iterate_succ_apply' pred (d - 1), Nat.succ_eq_add_one,
          show d - 1 + 1 = d by omega, hu_cycle, hm0, Function.iterate_zero_apply]
      · rw [← Function.iterate_succ_apply' pred (m.val - 1), Nat.succ_eq_add_one,
          show m.val - 1 + 1 = m.val by omega]
    have hstep_z : S.step z (predLet y_next) = y_next := by
      rw [← hpred_next]
      exact hpred_step y_next
    rw [hz (predLet y_next)] at hstep_z
    exact hpred_ne y_next (hpred_next.trans hstep_z)
  obtain ⟨w, hw⟩ := (sync_sink_unique_and_reaches hSync hz).2.1 u
  exact hz_not_mem (hw ▸ DetAuto.mem_of_closed_run S hcyc_closed hu_mem w)

/-- **Unique-Sink Binary Idempotent Bound (`Proposition 5`, Part 2):** every finite synchronizing
automaton over at most 2 idempotent letters with a sink `z` has a reset word of length at most
`|Q| - 1`. -/
theorem unique_sink_two_idempotent_rt_le [Fintype α] (hAlpha : Fintype.card α ≤ 2) :
    ∀ (n : ℕ), 1 ≤ n → ∀ {Q : Type*} [Fintype Q] (S : DetAuto Q α),
      Fintype.card Q = n → AllLettersIdempotent S → S.IsSynchronizable →
      ∀ z : Q, IsSink S z → ∃ w : List α, S.IsSyncWord w ∧ w.length ≤ n - 1 := by
  classical
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ Q _ S hQ hIdem hSync z hz
    by_cases hn0 : n = 0
    · subst hn0
      have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨[], fun _ _ => Subsingleton.elim _ _, Nat.zero_le _⟩
    · have hn1 : 1 ≤ n := by omega
      have hQ2 : 2 ≤ Fintype.card Q := by omega
      let _ : Nonempty Q := ⟨z⟩
      obtain ⟨q, hq_nopred⟩ := exists_predecessor_free_of_sink hAlpha S hIdem hSync hz
      have hq_ne_z : q ≠ z := by
        intro hqz
        subst hqz
        have hex_other : ∃ y : Q, y ≠ q := by
          by_contra hall
          push Not at hall
          have hsub : Subsingleton Q := ⟨fun x y => (hall x).trans (hall y).symm⟩
          have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
          omega
        obtain ⟨y, hy⟩ := hex_other
        obtain ⟨u, hu⟩ := (sync_sink_unique_and_reaches hSync hz).2.1 y
        have hex_reach : ∃ k : ℕ, ∃ v : List α, v.length = k ∧ S.run y v = q :=
          ⟨u.length, u, rfl, hu⟩
        let k := Nat.find hex_reach
        obtain ⟨v, hv_len, hv_eq⟩ := Nat.find_spec hex_reach
        have hv_ne : v ≠ [] := by
          intro h0
          rw [h0, DetAuto.run_nil] at hv_eq
          exact hy hv_eq
        have hdrop : v = v.dropLast ++ [v.getLast hv_ne] :=
          (List.dropLast_append_getLast hv_ne).symm
        let p := S.run y v.dropLast
        have hp_ne : p ≠ q := by
          intro hpq
          have hlt : v.dropLast.length < k := by
            rw [List.length_dropLast, hv_len]
            have : 1 ≤ v.length := List.length_pos_of_ne_nil hv_ne
            omega
          exact Nat.find_min hex_reach hlt ⟨v.dropLast, rfl, hpq⟩
        have hp_step : S.step p (v.getLast hv_ne) = q := by
          rw [← hv_eq]
          conv_rhs => rw [hdrop, DetAuto.run_append]
          rfl
        exact hq_nopred ⟨p, hp_ne, v.getLast hv_ne, hp_step⟩
      classical
      let Q' : Finset Q := Finset.univ.erase q
      have hzQ' : z ∈ Q' := Finset.mem_erase.mpr ⟨hq_ne_z.symm, Finset.mem_univ z⟩
      have hclosed : ∀ x ∈ Q', ∀ a : α, S.step x a ∈ Q' := by
        intro x hx a
        rw [Finset.mem_erase] at hx ⊢
        refine ⟨?_, Finset.mem_univ _⟩
        intro hxq
        exact hq_nopred ⟨x, hx.1, a, hxq⟩
      let S' := S.restrictClosed Q' hclosed
      have hQ'_card : Fintype.card {x : Q // x ∈ Q'} = n := by
        rw [Fintype.card_coe]
        have h1 : Q'.card = (Finset.univ : Finset Q).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_univ q)
        rw [h1, Finset.card_univ, hQ]
        omega
      have hIdem' : AllLettersIdempotent S' := allLettersIdempotent_restrictClosed S Q' hclosed hIdem
      have hSync' : S'.IsSynchronizable := by
        obtain ⟨w₀, hw₀⟩ := hSync
        refine ⟨w₀, fun x y => Subtype.ext ?_⟩
        rw [DetAuto.restrictClosed_run_val, DetAuto.restrictClosed_run_val]
        exact hw₀ x.val y.val
      have hz' : IsSink S' ⟨z, hzQ'⟩ := fun a => Subtype.ext (hz a)
      obtain ⟨w, hw_sync, hw_len⟩ := ih hn1 S' hQ'_card hIdem' hSync' ⟨z, hzQ'⟩ hz'
      have hw_to_z : ∀ x : Q, x ∈ Q' → S.run x w = z := by
        intro x hx
        have h1 := (sync_sink_unique_and_reaches hSync' hz').1 w hw_sync ⟨x, hx⟩
        have hval := congrArg Subtype.val h1
        simpa [S', DetAuto.restrictClosed_run_val] using hval
      have hq_not_sink : ¬ IsSink S q := by
        intro hqs
        exact hq_ne_z ((sync_sink_unique_and_reaches hSync hz).2.2.unique hqs hz)
      have hex_a : ∃ a : α, S.step q a ≠ q := by
        by_contra hall
        push Not at hall
        exact hq_not_sink hall
      obtain ⟨a, ha_ne⟩ := hex_a
      refine ⟨a :: w, fun x y => ?_, ?_⟩
      · have hstep_in : ∀ t : Q, S.step t a ∈ Q' := by
          intro t
          by_cases htq : t = q
          · subst htq
            exact Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ _⟩
          · exact hclosed t (Finset.mem_erase.mpr ⟨htq, Finset.mem_univ _⟩) a
        rw [DetAuto.run_cons, DetAuto.run_cons, hw_to_z _ (hstep_in x), hw_to_z _ (hstep_in y)]
      · rw [List.length_cons]
        omega

/-- **Proposition 5 (Volkov Section 3):** every finite nonempty synchronizing automaton `A` with
at most two idempotent input letters has a reset word of length at most `|Q| - 1` (hence
`resetThreshold A ≤ |Q| - 1`). -/
theorem volkov18_prop5_binary_idempotent_rt_le [Fintype Q] [Nonempty Q] [Fintype α]
    (hAlpha : Fintype.card α ≤ 2) (A : DetAuto Q α) (hIdem : AllLettersIdempotent A)
    (hSync : A.IsSynchronizable) :
    ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ Fintype.card Q - 1 := by
  let C : ∀ {R : Type _} [Fintype R] [Nonempty R], DetAuto R α → Prop :=
    fun B => AllLettersIdempotent B
  refine volkov18_lemma4_rees_reduction A C
    (fun B T hT _ hIdemB => allLettersIdempotent_restrictClosed B T hT hIdemB)
    (fun B s hs _ _ hIdemB => allLettersIdempotent_quotient B s hs hIdemB)
    (fun B _ hIdemB hSCB hSyncB => by
      obtain ⟨_, ⟨w, hw, hwlen⟩, _⟩ := sc_two_idempotent_classification hAlpha B hIdemB hSCB hSyncB
      exact ⟨w, hw, le_trans hwlen (min_le_right _ _)⟩)
    (fun B _ hIdemB hUniqueB hSyncB => by
      obtain ⟨z, hz, _⟩ := hUniqueB
      have hpos : 1 ≤ Fintype.card _ := Fintype.card_pos_iff.mpr ⟨z⟩
      exact unique_sink_two_idempotent_rt_le hAlpha (Fintype.card _) hpos B rfl hIdemB hSyncB z hz)
    hIdem hSync

/-- `resetThreshold` inequality form of Volkov's `Proposition 5`. -/
theorem volkov18_prop5_resetThreshold_le [Fintype Q] [Nonempty Q] [Fintype α]
    (hAlpha : Fintype.card α ≤ 2) (A : DetAuto Q α) (hIdem : AllLettersIdempotent A)
    (hSync : A.IsSynchronizable) :
    resetThreshold A ≤ Fintype.card Q - 1 := by
  obtain ⟨w, hw, hwlen⟩ := volkov18_prop5_binary_idempotent_rt_le hAlpha A hIdem hSync
  exact le_trans (resetThreshold_le_of_isSyncWord hw) hwlen

/-- **Tightness Series `I_n` (Volkov Section 3, `n ≥ 1`):** binary `n`-state automaton on
`Fin n` with unique sink `n - 1` where `false` (`a`) advances odd `0`-indices (`i + 1` even in
`1..n`) and `true` (`b`) advances even `0`-indices (`i + 1` odd in `1..n`). -/
def volkovI (n : ℕ) (_hn : 1 ≤ n) : DetAuto (Fin n) Bool where
  step i a :=
    if a then
      if h : i.val % 2 = 0 ∧ i.val + 1 < n then ⟨i.val + 1, h.2⟩ else i
    else
      if h : i.val % 2 = 1 ∧ i.val + 1 < n then ⟨i.val + 1, h.2⟩ else i

/-- Every letter of `volkovI n` acts as an idempotent self-map. -/
theorem volkovI_allLettersIdempotent (n : ℕ) (_hn : 1 ≤ n) :
    AllLettersIdempotent (volkovI n _hn) := by
  intro a i
  cases a <;> dsimp [volkovI]
  · split_ifs with h1 h2
    · exfalso
      dsimp at h2
      omega
    · rfl
    · rfl
  · split_ifs with h1 h2
    · exfalso
      dsimp at h2
      omega
    · rfl
    · rfl

/-- `⟨n - 1, _⟩` is the unique sink of `volkovI n`. -/
theorem volkovI_isSink_last (n : ℕ) (hn : 1 ≤ n) :
    IsSink (volkovI n hn) ⟨n - 1, by omega⟩ := by
  intro a
  cases a <;> dsimp [volkovI] <;> split_ifs with h <;> first | exact False.elim (by omega) | rfl

private def altBool : ℕ → Bool → List Bool
  | 0, _ => []
  | k + 1, b => b :: altBool k (!b)

private theorem altBool_length (k : ℕ) (b : Bool) : (altBool k b).length = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [altBool, ih]

private theorem volkovI_step_le_succ (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (a : Bool) :
    ((volkovI n hn).step i a).val ≤ i.val + 1 := by
  cases a <;> dsimp [volkovI] <;> split_ifs <;> simp

private theorem volkovI_step_ge_self (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (a : Bool) :
    i.val ≤ ((volkovI n hn).step i a).val := by
  cases a <;> dsimp [volkovI] <;> split_ifs <;> simp

private theorem volkovI_step_mono (n : ℕ) (hn : 1 ≤ n) (a : Bool) {i j : Fin n}
    (hij : i.val ≤ j.val) : ((volkovI n hn).step i a).val ≤ ((volkovI n hn).step j a).val := by
  by_cases heq : i.val = j.val
  · rw [Fin.ext heq]
  · have hlt : i.val + 1 ≤ j.val := by omega
    have h1 := volkovI_step_le_succ n hn i a
    have h2 := volkovI_step_ge_self n hn j a
    omega

private theorem volkovI_run_mono (n : ℕ) (hn : 1 ≤ n) (w : List Bool) {i j : Fin n}
    (hij : i.val ≤ j.val) : ((volkovI n hn).run i w).val ≤ ((volkovI n hn).run j w).val := by
  induction w generalizing i j with
  | nil => exact hij
  | cons a w ih =>
    rw [DetAuto.run_cons, DetAuto.run_cons]
    exact ih (volkovI_step_mono n hn a hij)

private theorem volkovI_run_le_add_length (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (w : List Bool) :
    ((volkovI n hn).run i w).val ≤ i.val + w.length := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    rw [DetAuto.run_cons, List.length_cons]
    have h1 := volkovI_step_le_succ n hn i a
    have h2 := ih ((volkovI n hn).step i a)
    omega

/-- **Exact Reset Threshold of `I_n` (`n ≥ 1`):** `volkovI n` has `HasResetThreshold (volkovI n) (n - 1)`,
proving tightness of Proposition 5 for every `n ≥ 1`. -/
theorem volkovI_hasResetThreshold (n : ℕ) (hn : 1 ≤ n) :
    HasResetThreshold (volkovI n hn) (n - 1) := by
  have hchain : ∀ (k m : ℕ) (hm : m + k < n),
      ((volkovI n hn).run ⟨m, by omega⟩ (altBool k (decide (m % 2 = 0)))).val = m + k := by
    intro k
    induction k with
    | zero => intro m hm; rfl
    | succ k ih =>
      intro m hm
      rw [altBool, DetAuto.run_cons]
      have hstep : (volkovI n hn).step ⟨m, by omega⟩ (decide (m % 2 = 0)) =
          ⟨m + 1, by omega⟩ := by
        dsimp [volkovI]
        by_cases heven : m % 2 = 0
        · simp [heven, show m + 1 < n by omega]
        · have hodd : m % 2 = 1 := by omega
          simp [hodd, show m + 1 < n by omega]
      rw [hstep]
      have hpar : (!decide (m % 2 = 0)) = decide ((m + 1) % 2 = 0) := by
        by_cases heven : m % 2 = 0
        · simp [heven, show (m + 1) % 2 = 1 by omega]
        · have hodd : m % 2 = 1 := by omega
          simp [hodd, show (m + 1) % 2 = 0 by omega]
      rw [hpar, ih (m + 1) (by omega)]
      omega
  have h0_to_last : (volkovI n hn).run ⟨0, by omega⟩ (altBool (n - 1) true) =
      ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    have hc := hchain (n - 1) 0 (by omega)
    simpa using hc
  have hsync : (volkovI n hn).IsSyncWord (altBool (n - 1) true) := by
    intro s t
    have hmon_s : ((volkovI n hn).run ⟨0, by omega⟩ (altBool (n - 1) true)).val ≤
        ((volkovI n hn).run s (altBool (n - 1) true)).val :=
      volkovI_run_mono n hn (altBool (n - 1) true) (Nat.zero_le _)
    have hmon_t : ((volkovI n hn).run ⟨0, by omega⟩ (altBool (n - 1) true)).val ≤
        ((volkovI n hn).run t (altBool (n - 1) true)).val :=
      volkovI_run_mono n hn (altBool (n - 1) true) (Nat.zero_le _)
    rw [h0_to_last] at hmon_s hmon_t
    have hs_lt := ((volkovI n hn).run s (altBool (n - 1) true)).isLt
    have ht_lt := ((volkovI n hn).run t (altBool (n - 1) true)).isLt
    simp only at hmon_s hmon_t
    apply Fin.ext
    omega
  refine ⟨⟨altBool (n - 1) true, hsync, altBool_length (n - 1) true⟩, fun w hw => ?_⟩
  have hle := volkovI_run_le_add_length n hn ⟨0, by omega⟩ w
  have heq : (volkovI n hn).run ⟨0, by omega⟩ w = ⟨n - 1, by omega⟩ := by
    rw [hw ⟨0, by omega⟩ ⟨n - 1, by omega⟩, isSink_run (volkovI_isSink_last n hn) w]
  rw [heq] at hle
  simpa using hle

/-- **Gusev's 7-State Automaton `G_7` (Volkov Section 3, Fig. 5):** differs from `volkovI 7` at
the single transition `(6, true) ↦ 0`, making `false` idempotent and `true` almost idempotent
(failing to fix exactly one state in its image), while jumping `rt` from `6` to `16`. -/
def gusevG7 : DetAuto (Fin 7) Bool where
  step i a :=
    if a then
      match i with
      | ⟨0, _⟩ => ⟨1, by omega⟩
      | ⟨1, _⟩ => ⟨1, by omega⟩
      | ⟨2, _⟩ => ⟨3, by omega⟩
      | ⟨3, _⟩ => ⟨3, by omega⟩
      | ⟨4, _⟩ => ⟨5, by omega⟩
      | ⟨5, _⟩ => ⟨5, by omega⟩
      | ⟨6, _⟩ => ⟨0, by omega⟩
    else
      match i with
      | ⟨0, _⟩ => ⟨0, by omega⟩
      | ⟨1, _⟩ => ⟨2, by omega⟩
      | ⟨2, _⟩ => ⟨2, by omega⟩
      | ⟨3, _⟩ => ⟨4, by omega⟩
      | ⟨4, _⟩ => ⟨4, by omega⟩
      | ⟨5, _⟩ => ⟨6, by omega⟩
      | ⟨6, _⟩ => ⟨6, by omega⟩

/-- Explicit 16-letter shortest synchronizing word for `gusevG7`. -/
def gusevG7SyncWord : List Bool :=
  [true, true, false, true, false, true, false, true, true, false, true, false, true, false, true,
    true]

/-- Verification of all properties of `gusevG7`: single-transition perturbation of `I_7`,
idempotent `false`, non-idempotent `true` with exactly one non-fixed state in its image, and exact
reset threshold `16 = (7² - 3 * 7 + 4) / 2 > 6`. -/
theorem gusevG7_properties :
    IsIdempotentLetter gusevG7 false ∧
      ¬ IsIdempotentLetter gusevG7 true ∧
      (Finset.univ.filter (fun q : Fin 7 =>
        q ∈ letterImg gusevG7 true ∧ gusevG7.step q true ≠ q)).card = 1 ∧
      (Finset.univ.filter (fun p : Fin 7 × Bool =>
        gusevG7.step p.1 p.2 ≠ (volkovI 7 (by omega)).step p.1 p.2)).card = 1 ∧
      HasResetThreshold gusevG7 16 ∧
      16 = (7 ^ 2 - 3 * 7 + 4) / 2 ∧
      resetThreshold (volkovI 7 (by omega)) = 6 := by
  have hbfs : noSingletonWithinBfs gusevG7.step [false, true] 15 [] [fullBitmask 7] = true := by
    decide
  have h16 : HasResetThreshold gusevG7 16 := by
    refine ⟨⟨gusevG7SyncWord, fun s t => ?_, by decide⟩, fun w hw => ?_⟩
    · fin_cases s <;> fin_cases t <;> rfl
    · by_contra hlt
      exact noSingletonWithinBfs_sound (by omega) gusevG7 [false, true]
        (fun a => by cases a <;> simp) 15 hbfs w (by omega) hw
  have hI7 : resetThreshold (volkovI 7 (by omega)) = 6 :=
    (hasResetThreshold_iff_resetThreshold.mp (volkovI_hasResetThreshold 7 (by omega))).2
  refine ⟨?_, ?_, ?_, ?_, h16, by decide, hI7⟩
  · intro q
    fin_cases q <;> rfl
  · intro h
    have h0 := h ⟨6, by omega⟩
    simp [gusevG7] at h0
  · decide
  · have hstep_eq : ∀ p : Fin 7 × Bool,
        (gusevG7.step p.1 p.2 ≠ (volkovI 7 (by omega)).step p.1 p.2) ↔
          (p.1.val = 6 ∧ p.2 = true) := by
      rintro ⟨q, a⟩
      fin_cases q <;> cases a <;> decide
    have hfilt : Finset.univ.filter (fun p : Fin 7 × Bool =>
        gusevG7.step p.1 p.2 ≠ (volkovI 7 (by omega)).step p.1 p.2) =
        Finset.univ.filter (fun p : Fin 7 × Bool => p.1.val = 6 ∧ p.2 = true) := by
      ext p
      simp [hstep_eq p]
    rw [hfilt]
    decide

end UniqueSinkAndSharpness

end PNP.Volkov18BinaryIdempotentSharpBoundTheorem
