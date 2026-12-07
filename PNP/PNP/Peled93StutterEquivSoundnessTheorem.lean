/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Peled93AmpleSetConditionsCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases

/-!
# Peled (1993) Stuttering-Equivalence Soundness, Exponential `2^n` vs. `n + 1` Witness, and Sharpness

This module proves the three flagship theorem suites of Doron Peled, *"All from one, one for all:
on model checking using representatives"*, *Computer Aided Verification (CAV '93)*, LNCS 697,
pp. 409–423 (1993, `doi:10.1007/3-540-56922-7_34`), and Clarke–Grumberg–Peled (*Model Checking*,
1999, Chapter 10):

## Flagship Theorems

1. **Flagship Theorem 1 — Peled's Stuttering-Equivalence Preservation Theorem (`C0 + C1 + C2 + C3`):**
   - `peled93_full_path_has_stutter_equiv_reduced`: every maximal path in a finite-state `DetLTS`
     admits a stuttering-equivalent maximal path in the ample-set reduced transition system
     `af.reducedTS`.
   - `peled93_ltlx_model_checking_equiv`: `ts.Satisfies φ ↔ af.reducedTS.Satisfies φ` for EVERY
     next-free LTL formula `φ : LTLx AP`.
   - `peled93_observable_reachability_equiv` and `peled93_deadlock_preservation_c0_c1`: exact
     preservation of `L`-observable bad-state reachability and state-for-state deadlock reachability.
2. **Flagship Theorem 2 — Exponential `2^n` vs. `n + 1` State-Space Reduction Witness:**
   - `indepLocalTS n` (`Fin n → Bool`): `n` independent invisible local actions with exact
     `2^n` full reachable states vs. `n + 1` reduced reachable states (`indepLocalTS_full_card`,
     `indepLocalTS_red_card`), satisfying `PeledAmpleConditions` and identical `LTL₋ₓ` formulas.
   - `indepSyncTS n` (`Option (Fin n → Bool)`): `n` independent globally-invisible local steps
     plus a final observable synchronization step `sync`, with exact `2^n` full pre-sync states
     (`2^n + 1` total) vs. `n + 1` reduced pre-sync states (`n + 2` total), satisfying
     `PeledAmpleConditions` and exact `LTL₋ₓ` equivalence including `F synced`.
3. **Flagship Theorem 3 — Individual Necessity of `C1`, `C2`, `C3` & `LTL+X` Sharpness + Concrete
   `rfl`/`decide` Witnesses:**
   - Dropping `C3` (the ignoring problem): 2-state witness `ignoreC3TS` satisfying `C0 + C1 + C2`
     where `TS_red ⊨ G ¬p` yet `¬ (TS ⊨ G ¬p)` (`peled93_c3_necessary_ignoring_counterexample`).
   - Dropping `C2` (visible ample action): 4-state diamond `diamondC2TS` satisfying `C0 + C1 + C3`
     where `TS_red ⊨ G (p₁ → p₀)` yet `¬ (TS ⊨ G (p₁ → p₀))` (`peled93_c2_necessary_diamond_counterexample`).
   - Dropping `C1` (dependent action missed): 3-state witness `depC1TS` satisfying `C0 + C2 + C3`
     where `TS_red ⊨ G ¬p` yet `¬ (TS ⊨ G ¬p)` (`peled93_c1_necessary_counterexample`).
   - Adding Next-Time `X` (`LTLwithX`): breaks stuttering invariance on concrete traces AND breaks
     `TS ⊨ φ ↔ TS_red ⊨ φ` even on a valid `C0 + C1 + C2 + C3` 2-process diamond `diamondValidTS`
     (`peled93_next_breaks_stutter_and_por`).
   - Concrete `rfl`/`decide` witnesses for the 2-process diamond (`4` vs. `3` states) and `n = 4`
     (`16` vs. `5` local states; `17` vs. `6` with observable sync).

## Prior-Art Credit

Credits Doron Peled (1993, 1994, 1996), Valmari (1990), Godefroid (1996), Clarke–Grumberg–Peled
(1999), and prior Isabelle/HOL (`Partial_Order_Reduction` by Brunner and Lammich) and Coq/Lean
mechanizations of partial-order reduction.
-/

namespace PNP.Peled93StutterEquivSoundnessTheorem

open PNP.Peled93ConcurrentActionIndepCore
open PNP.Peled93AmpleSetConditionsCore

/-! ## Section 1: Flagship Theorem 1 — Peled's Stuttering-Equivalence Preservation Theorem -/

section Soundness

variable {S Act AP : Type} {ts : DetLTS S Act AP} {af : AmpleFn ts}

/-- Once a maximal path hits a deadlock state `d` at time `j`, it remains at `d` forever. -/
private theorem maximalPath_deadlock_forever (π : DetLTS.MaximalPath ts) {j : ℕ}
    (hd : ts.IsDeadlock (π.state j)) : ∀ m, j ≤ m → π.state m = π.state j := by
  intro m hm
  induction hm with
  | refl => rfl
  | step hle ih =>
      rcases π.step _ with ⟨α, hα, _⟩ | ⟨_, hst⟩
      · rw [ih, hd] at hα
        exact (Finset.notMem_empty α hα).elim
      · exact hst.trans ih

/-- Single-step constant-label peeling helper: given a constant-label maximal path `π` (all states
labeled `c`), advances one reduced step in `af.reducedTS` while preserving the constant-label
invariant. -/
private theorem peel_const_step (hP : PeledAmpleConditions af) (c : AP → Bool)
    (π : DetLTS.MaximalPath ts) (hconst : ∀ j, π.labelTrace j = c) :
    ∃ (π' : DetLTS.MaximalPath ts),
      (∀ j, π'.labelTrace j = c) ∧
      ((∃ α ∈ af.ample (π.state 0), π'.state 0 = ts.exec (π.state 0) α) ∨
       (af.ample (π.state 0) = ∅ ∧ π'.state 0 = π.state 0)) := by
  classical
  by_cases hd : ts.IsDeadlock (π.state 0)
  · exact ⟨π, hconst, Or.inr ⟨(hP.c0 _).mpr hd, rfl⟩⟩
  · by_cases hexp : af.IsFullyExpanded (π.state 0)
    · obtain ⟨α, hα⟩ := pathActOpt_isSome_of_not_deadlock π hd
      obtain ⟨hα_en, hα_step⟩ := pathActOpt_some_spec hα
      have hα_amp : α ∈ af.ample (π.state 0) := by rw [hexp]; exact hα_en
      refine ⟨π.shift 1, fun j => hconst (1 + j), Or.inl ⟨α, hα_amp, ?_⟩⟩
      simpa [DetLTS.MaximalPath.shift] using hα_step
    · have hsub : af.ample (π.state 0) ⊂ ts.enabled (π.state 0) :=
        af.ssubset_of_not_fullyExpanded hexp
      by_cases hhit : ∃ k, ∃ α, pathActOpt π k = some α ∧ α ∈ af.ample (π.state 0)
      · let k := Nat.find hhit
        obtain ⟨α, hk_act, hα_amp⟩ := Nat.find_spec hhit
        have hprev : ∀ j, j < k → ∃ b, pathActOpt π j = some b ∧ b ∉ af.ample (π.state 0) := by
          intro j hjk
          cases hj : pathActOpt π j with
          | none =>
              have hdj := (pathActOpt_none_spec hj).1
              have hst := maximalPath_deadlock_forever π hdj k (Nat.le_of_lt hjk)
              have hα_en := (pathActOpt_some_spec hk_act).1
              rw [hst, hdj] at hα_en
              exact (Finset.notMem_empty α hα_en).elim
          | some b =>
              refine ⟨b, rfl, fun hmem => ?_⟩
              exact Nat.not_lt_of_ge (Nat.find_min' hhit (m := j) ⟨b, hj, hmem⟩) hjk
        obtain ⟨π', h0, hen, hlt, hge⟩ := c1_pull_first_ample hP.c1 π hα_amp hk_act hprev
        have hinv : Invisible ts α := hP.c2 _ hsub α hα_amp
        refine ⟨π', fun j => ?_, Or.inl ⟨α, hα_amp, h0⟩⟩
        by_cases hjk : j < k
        · change ts.label (π'.state j) = c
          rw [hlt j hjk, hinv _ (hen j (Nat.le_of_lt hjk))]
          exact hconst j
        · change ts.label (π'.state j) = c
          rw [hge j (Nat.le_of_not_lt hjk)]
          exact hconst (j + 1)
      · have hne : (af.ample (π.state 0)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hd ((hP.c0 _).mp hemp)
        obtain ⟨α, hα_amp⟩ := hne
        have havoid : ∀ j a, pathActOpt π j = some a → a ∉ af.ample (π.state 0) :=
          fun j a hja hmem => hhit ⟨j, a, hja, hmem⟩
        obtain ⟨hen, π', hst⟩ := c1_infinite_delay hP.c1 π havoid hα_amp
        have hinv : Invisible ts α := hP.c2 _ hsub α hα_amp
        refine ⟨π', fun j => ?_, Or.inl ⟨α, hα_amp, hst 0⟩⟩
        change ts.label (π'.state j) = c
        rw [hst j, hinv _ (hen j)]
        exact hconst j

/-- Every constant-label maximal path in `ts` has a reduced maximal path in `af.reducedTS` with the
exact same starting state and exact same constant label trace. -/
theorem const_label_reduced_path (hP : PeledAmpleConditions af) (π : DetLTS.MaximalPath ts)
    (hconst : ∀ j, π.labelTrace j = π.labelTrace 0) :
    ∃ π_red : DetLTS.MaximalPath af.reducedTS,
      π_red.state 0 = π.state 0 ∧ ∀ i, π_red.labelTrace i = π.labelTrace 0 := by
  classical
  let c := π.labelTrace 0
  let Pack := { p : DetLTS.MaximalPath ts // ∀ j, p.labelTrace j = c }
  let stepPack : Pack → Pack := fun p =>
    let hex := peel_const_step hP c p.1 p.2
    ⟨hex.choose, hex.choose_spec.1⟩
  let seq : ℕ → Pack := fun i => Nat.iterate stepPack i ⟨π, hconst⟩
  refine ⟨{
    state := fun i => (seq i).1.state 0
    step := fun i => by
      have hspec := (peel_const_step hP c (seq i).1 (seq i).2).choose_spec.2
      simpa only [seq, Function.iterate_succ_apply', stepPack, AmpleFn.reducedTS] using hspec
  }, rfl, fun i => ?_⟩
  exact (seq i).2 0

/-- Non-fully-expanded single-step peeling lemma for a path whose first label change occurs at
`B > 0`: either `B` strictly decreases to `B - 1` (with identical tail after the first change), or
`B` stays equal and the tail after `B` remains stuttering equivalent! -/
private theorem peel_unexpanded_block_step (hP : PeledAmpleConditions af)
    (π : DetLTS.MaximalPath ts) {B : ℕ}
    (hBpos : 0 < B) (hconst : ∀ j, j < B → π.labelTrace j = π.labelTrace 0)
    (hchg : π.labelTrace B ≠ π.labelTrace 0)
    (hnotexp : ¬ af.IsFullyExpanded (π.state 0)) :
    ∃ (α : Act) (π' : DetLTS.MaximalPath ts) (B' : ℕ),
      α ∈ af.ample (π.state 0) ∧
      π'.state 0 = ts.exec (π.state 0) α ∧
      π'.labelTrace 0 = π.labelTrace 0 ∧
      0 < B' ∧ B' ≤ B ∧
      (∀ j, j < B' → π'.labelTrace j = π.labelTrace 0) ∧
      π'.labelTrace B' = π.labelTrace B ∧
      StutterEquiv π'.labelTrace π.labelTrace ∧
      StutterEquiv (π'.shift B').labelTrace (π.shift B).labelTrace := by
  classical
  have hsub : af.ample (π.state 0) ⊂ ts.enabled (π.state 0) :=
    af.ssubset_of_not_fullyExpanded hnotexp
  have hnd : ¬ ts.IsDeadlock (π.state 0) := by
    intro hd
    have hst := maximalPath_deadlock_forever π hd B (Nat.zero_le B)
    apply hchg
    change ts.label (π.state B) = ts.label (π.state 0)
    rw [hst]
  by_cases hhit : ∃ k, ∃ α, pathActOpt π k = some α ∧ α ∈ af.ample (π.state 0)
  · let k := Nat.find hhit
    obtain ⟨α, hk_act, hα_amp⟩ := Nat.find_spec hhit
    have hprev : ∀ j, j < k → ∃ b, pathActOpt π j = some b ∧ b ∉ af.ample (π.state 0) := by
      intro j hjk
      cases hj : pathActOpt π j with
      | none =>
          have hdj := (pathActOpt_none_spec hj).1
          have hst := maximalPath_deadlock_forever π hdj k (Nat.le_of_lt hjk)
          have hα_en := (pathActOpt_some_spec hk_act).1
          rw [hst, hdj] at hα_en
          exact (Finset.notMem_empty α hα_en).elim
      | some b =>
          refine ⟨b, rfl, fun hmem => ?_⟩
          exact Nat.not_lt_of_ge (Nat.find_min' hhit (m := j) ⟨b, hj, hmem⟩) hjk
    obtain ⟨π', h0, hen, hlt, hge⟩ := c1_pull_first_ample hP.c1 π hα_amp hk_act hprev
    have hinv : Invisible ts α := hP.c2 _ hsub α hα_amp
    have hk_dup : π.labelTrace (k + 1) = π.labelTrace k := by
      change ts.label (π.state (k + 1)) = ts.label (π.state k)
      rw [(pathActOpt_some_spec hk_act).2]
      exact hinv _ (hen k (le_refl k))
    have hπ'_lbl : ∀ j, π'.labelTrace j = if j ≤ k then π.labelTrace j else π.labelTrace (j + 1) := by
      intro j
      change ts.label (π'.state j) = _
      by_cases hjk : j < k
      · have hle : j ≤ k := Nat.le_of_lt hjk
        simp only [hle, ↓reduceIte]
        rw [hlt j hjk, hinv _ (hen j hle)]
        rfl
      · by_cases hjeq : j = k
        · subst hjeq
          simp only [le_refl, ↓reduceIte]
          rw [hge k (le_refl k)]
          exact hk_dup
        · have hnotle : ¬ j ≤ k := by omega
          simp only [hnotle, ↓reduceIte]
          rw [hge j (by omega)]
          rfl
    have hstut_all : StutterEquiv π'.labelTrace π.labelTrace := by
      have hfn : π'.labelTrace = fun j => if j ≤ k then π.labelTrace j else π.labelTrace (j + 1) :=
        funext hπ'_lbl
      rw [hfn]
      exact stutterEquiv_symm (stutterEquiv_delete_dup π.labelTrace k hk_dup)
    by_cases hkB : k < B
    · -- Note `k + 1 < B` because `π.labelTrace (k + 1) = π.labelTrace k = π.labelTrace 0 ≠ π.labelTrace B`.
      have hk1B : k + 1 < B := by
        by_contra hgeB
        have hEq : k + 1 = B := by omega
        have hc1 : π.labelTrace (k + 1) = π.labelTrace 0 := hk_dup.trans (hconst k hkB)
        rw [hEq] at hc1
        exact hchg hc1
      refine ⟨α, π', B - 1, hα_amp, h0, ?_, by omega, by omega, ?_, ?_, hstut_all, ?_⟩
      · rw [hπ'_lbl 0]
        simp
      · intro j hj
        rw [hπ'_lbl j]
        split_ifs with hjk
        · exact hconst j (by omega)
        · exact hconst (j + 1) (by omega)
      · rw [hπ'_lbl (B - 1)]
        have hnotle : ¬ (B - 1 ≤ k) := by omega
        simp only [hnotle, ↓reduceIte, Nat.sub_add_cancel hBpos]
      · have htail_eq : (π'.shift (B - 1)).labelTrace = (π.shift B).labelTrace := by
          funext i
          simp only [DetLTS.MaximalPath.labelTrace_shift]
          rw [hπ'_lbl (B - 1 + i)]
          have hnotle : ¬ (B - 1 + i ≤ k) := by omega
          simp only [hnotle, ↓reduceIte]
          congr 1
          omega
        rw [htail_eq]
        exact stutterEquiv_refl _
    · -- `k ≥ B`: `B` stays equal and the tail after `B` deletes duplicate at `k - B`.
      have hBk : B ≤ k := Nat.le_of_not_lt hkB
      refine ⟨α, π', B, hα_amp, h0, ?_, hBpos, le_refl B, ?_, ?_, hstut_all, ?_⟩
      · rw [hπ'_lbl 0]
        simp
      · intro j hj
        rw [hπ'_lbl j]
        have hjk : j ≤ k := by omega
        simp only [hjk, ↓reduceIte]
        exact hconst j hj
      · rw [hπ'_lbl B]
        simp only [hBk, ↓reduceIte]
      · have hdup_tail : (π.shift B).labelTrace (k - B + 1) = (π.shift B).labelTrace (k - B) := by
          simp only [DetLTS.MaximalPath.labelTrace_shift]
          have h1 : B + (k - B + 1) = k + 1 := by omega
          have h2 : B + (k - B) = k := by omega
          rw [h1, h2]
          exact hk_dup
        have htail_eq : (π'.shift B).labelTrace =
            fun i => if i ≤ k - B then (π.shift B).labelTrace i
                     else (π.shift B).labelTrace (i + 1) := by
          funext i
          simp only [DetLTS.MaximalPath.labelTrace_shift]
          rw [hπ'_lbl (B + i)]
          by_cases hi : i ≤ k - B
          · have hBi : B + i ≤ k := by omega
            simp only [hi, hBi, ↓reduceIte]
          · have hBi : ¬ (B + i ≤ k) := by omega
            simp only [hi, hBi, ↓reduceIte]
            congr 1
        rw [htail_eq]
        exact stutterEquiv_symm (stutterEquiv_delete_dup (π.shift B).labelTrace (k - B) hdup_tail)
  · -- Subcase 2b: no action of `af.ample (π.state 0)` occurs in `π`.
    have hne : (af.ample (π.state 0)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hnd ((hP.c0 _).mp hemp)
    obtain ⟨α, hα_amp⟩ := hne
    have havoid : ∀ j a, pathActOpt π j = some a → a ∉ af.ample (π.state 0) :=
      fun j a hja hmem => hhit ⟨j, a, hja, hmem⟩
    obtain ⟨hen, π', hst⟩ := c1_infinite_delay hP.c1 π havoid hα_amp
    have hinv : Invisible ts α := hP.c2 _ hsub α hα_amp
    have hlbl_eq : π'.labelTrace = π.labelTrace := by
      funext j
      change ts.label (π'.state j) = ts.label (π.state j)
      rw [hst j, hinv _ (hen j)]
    refine ⟨α, π', B, hα_amp, hst 0, by rw [hlbl_eq], hBpos, le_refl B,
      fun j hj => by rw [hlbl_eq]; exact hconst j hj, by rw [hlbl_eq],
      by rw [hlbl_eq]; exact stutterEquiv_refl _, ?_⟩
    have hsh : (π'.shift B).labelTrace = (π.shift B).labelTrace := by
      funext j
      simp only [DetLTS.MaximalPath.labelTrace_shift, hlbl_eq]
    rw [hsh]
    exact stutterEquiv_refl _

/-- **Finite Block-Completion Lemma (`finish_first_block`):**
In a finite state space under `PeledAmpleConditions af` (`C0 + C1 + C2 + C3`), if a maximal path `π`
of `ts` has a first label change at `B > 0`, then there exist a nonempty valid reduced action
sequence `w` from `π.state 0` and a maximal path `π_next` of `ts` such that:
- `w` stays inside the first label block `π.labelTrace 0` at every proper prefix,
- `af.reducedTS.execSeq (π.state 0) w = π_next.state 0`,
- `π_next.labelTrace 0 = π.labelTrace B ≠ π.labelTrace 0`,
- `StutterEquiv π_next.labelTrace (π.shift B).labelTrace`. -/
theorem finish_first_block [Fintype S] (hP : PeledAmpleConditions af) :
    ∀ (B : ℕ) (π : DetLTS.MaximalPath ts),
      0 < B →
      (∀ j, j < B → π.labelTrace j = π.labelTrace 0) →
      π.labelTrace B ≠ π.labelTrace 0 →
      ∃ (w : List Act) (π_next : DetLTS.MaximalPath ts),
        w ≠ [] ∧
        af.reducedTS.ValidActSeq (π.state 0) w ∧
        af.reducedTS.execSeq (π.state 0) w = π_next.state 0 ∧
        (∀ i, i < w.length → ts.label (af.reducedTS.execSeq (π.state 0) (w.take i)) = π.labelTrace 0) ∧
        π_next.labelTrace 0 = π.labelTrace B ∧
        StutterEquiv π_next.labelTrace (π.shift B).labelTrace := by
  intro B
  induction B using Nat.strong_induction_on with
  | h B ihB =>
      -- Inner induction on the remaining unexpanded-prefix budget `rem = Fintype.card S - u.length`.
      have hinner : ∀ (rem : ℕ) (s₀ : S) (u : List Act) (π : DetLTS.MaximalPath ts),
          Fintype.card S - u.length = rem →
          af.reducedTS.ValidActSeq s₀ u →
          (∀ i, i < u.length → ¬ af.IsFullyExpanded (af.reducedTS.execSeq s₀ (u.take i))) →
          af.reducedTS.execSeq s₀ u = π.state 0 →
          0 < B →
          (∀ j, j < B → π.labelTrace j = π.labelTrace 0) →
          π.labelTrace B ≠ π.labelTrace 0 →
          ∃ (w : List Act) (π_next : DetLTS.MaximalPath ts),
            w ≠ [] ∧
            af.reducedTS.ValidActSeq (π.state 0) w ∧
            af.reducedTS.execSeq (π.state 0) w = π_next.state 0 ∧
            (∀ i, i < w.length →
              ts.label (af.reducedTS.execSeq (π.state 0) (w.take i)) = π.labelTrace 0) ∧
            π_next.labelTrace 0 = π.labelTrace B ∧
            StutterEquiv π_next.labelTrace (π.shift B).labelTrace := by
        intro rem
        induction rem with
        | zero =>
            intro s₀ u _ hrem hu hunexp _ _ _ _
            have hlen : Fintype.card S ≤ u.length := by omega
            obtain ⟨i, hi_lt, hi_exp⟩ := finite_reduced_path_hits_expanded hP.c3 hu hlen
            exact (hunexp i (lt_of_lt_of_le hi_lt hlen) hi_exp).elim
        | succ rem ihRem =>
            intro s₀ u π hrem hu hunexp hu_end hBpos hconst hchg
            have hnd : ¬ ts.IsDeadlock (π.state 0) := by
              intro hd
              have hst := maximalPath_deadlock_forever π hd B (Nat.zero_le B)
              apply hchg
              change ts.label (π.state B) = ts.label (π.state 0)
              rw [hst]
            by_cases hexp : af.IsFullyExpanded (π.state 0)
            · obtain ⟨α, hα⟩ := pathActOpt_isSome_of_not_deadlock π hnd
              obtain ⟨hα_en, hα_step⟩ := pathActOpt_some_spec hα
              have hα_amp : α ∈ af.ample (π.state 0) := by rw [hexp]; exact hα_en
              by_cases hB1 : B = 1
              · subst hB1
                refine ⟨[α], π.shift 1, List.cons_ne_nil _ _, ⟨hα_amp, trivial⟩, ?_, ?_, ?_, ?_⟩
                · simp only [DetLTS.execSeq_cons, DetLTS.execSeq_nil, AmpleFn.reducedTS,
                    DetLTS.MaximalPath.shift, Nat.add_zero]
                  exact hα_step.symm
                · intro i hi
                  have hi0 : i = 0 := by simp at hi; omega
                  subst hi0
                  rfl
                · simp [DetLTS.MaximalPath.labelTrace_shift]
                · exact stutterEquiv_refl _
              · have hBgt1 : 1 < B := by omega
                let π1 := π.shift 1
                have hπ1_0 : π1.labelTrace 0 = π.labelTrace 0 := by
                  simpa [π1] using hconst 1 hBgt1
                have hπ1_c : ∀ j, j < B - 1 → π1.labelTrace j = π1.labelTrace 0 := by
                  intro j hj
                  rw [hπ1_0]
                  exact hconst (1 + j) (by omega)
                have hπ1_chg : π1.labelTrace (B - 1) ≠ π1.labelTrace 0 := by
                  rw [hπ1_0]
                  simpa [π1, show 1 + (B - 1) = B by omega] using hchg
                obtain ⟨w', π_next, _, hw'_val, hw'_end, hw'_c, hnext0, hnext_st⟩ :=
                  ihB (B - 1) (by omega) π1 (by omega) hπ1_c hπ1_chg
                have hπ1_st0 : π1.state 0 = ts.exec (π.state 0) α := by
                  simpa [π1, DetLTS.MaximalPath.shift] using hα_step
                refine ⟨α :: w', π_next, List.cons_ne_nil _ _,
                  ⟨hα_amp, by simpa only [AmpleFn.reducedTS, ← hπ1_st0] using hw'_val⟩, ?_, ?_, ?_, ?_⟩
                · simpa [DetLTS.execSeq_cons, AmpleFn.reducedTS, ← hπ1_st0] using hw'_end
                · intro i hi
                  cases i with
                  | zero => rfl
                  | succ i =>
                      simp only [List.take_succ_cons, DetLTS.execSeq_cons, AmpleFn.reducedTS,
                        ← hπ1_st0]
                      exact (hw'_c i (by simp at hi; omega)).trans hπ1_0
                · simpa [π1, show 1 + (B - 1) = B by omega] using hnext0
                · have hsh : (π1.shift (B - 1)).labelTrace = (π.shift B).labelTrace := by
                    funext i
                    simp only [π1, DetLTS.MaximalPath.labelTrace_shift]
                    congr 1; omega
                  rwa [hsh] at hnext_st
            · -- `π.state 0` is NOT fully expanded: peel one invisible ample step.
              obtain ⟨α, π', B', hα_amp, hπ'0, hπ'lbl0, hB'pos, hB'le, hπ'c, hπ'B', _, hst_tail⟩ :=
                peel_unexpanded_block_step hP π hBpos hconst hchg hexp
              rcases Nat.lt_or_eq_of_le hB'le with hB'lt | rfl
              · obtain ⟨w', π_next, _, hw'_val, hw'_end, hw'_c, hnext0, hnext_st⟩ :=
                  ihB B' hB'lt π' hB'pos
                    (fun j hj => (hπ'c j hj).trans hπ'lbl0.symm)
                    (by rw [hπ'B', hπ'lbl0]; exact hchg)
                refine ⟨α :: w', π_next, List.cons_ne_nil _ _,
                  ⟨hα_amp, by simpa only [AmpleFn.reducedTS, ← hπ'0] using hw'_val⟩, ?_, ?_, ?_, ?_⟩
                · simpa [DetLTS.execSeq_cons, AmpleFn.reducedTS, ← hπ'0] using hw'_end
                · intro i hi
                  cases i with
                  | zero => rfl
                  | succ i =>
                      simp only [List.take_succ_cons, DetLTS.execSeq_cons, AmpleFn.reducedTS,
                        ← hπ'0]
                      exact (hw'_c i (by simp at hi; omega)).trans hπ'lbl0
                · exact hnext0.trans hπ'B'
                · exact stutterEquiv_trans hnext_st hst_tail
              · -- `B' = B`: extend the unexpanded reduced prefix `u` to `u ++ [α]`.
                have hu'_val : af.reducedTS.ValidActSeq s₀ (u ++ [α]) := by
                  rw [af.reducedTS.validActSeq_append, hu_end]
                  exact ⟨hu, ⟨hα_amp, trivial⟩⟩
                have hu'_unexp : ∀ i, i < (u ++ [α]).length →
                    ¬ af.IsFullyExpanded (af.reducedTS.execSeq s₀ ((u ++ [α]).take i)) := by
                  intro i hi
                  simp only [List.length_append, List.length_singleton] at hi
                  by_cases hiu : i < u.length
                  · rw [List.take_append_of_le_length (Nat.le_of_lt hiu)]
                    exact hunexp i hiu
                  · have hieq : i = u.length := by omega
                    subst hieq
                    rw [List.take_append_of_le_length (le_refl _), List.take_length, hu_end]
                    exact hexp
                have hu'_end : af.reducedTS.execSeq s₀ (u ++ [α]) = π'.state 0 := by
                  rw [af.reducedTS.execSeq_append, hu_end]
                  exact hπ'0.symm
                have hu'_rem : Fintype.card S - (u ++ [α]).length = rem := by
                  simp only [List.length_append, List.length_singleton]
                  omega
                obtain ⟨w', π_next, _, hw'_val, hw'_end, hw'_c, hnext0, hnext_st⟩ :=
                  ihRem s₀ (u ++ [α]) π' hu'_rem hu'_val hu'_unexp hu'_end hBpos
                    (fun j hj => (hπ'c j hj).trans hπ'lbl0.symm)
                    (by rw [hπ'B', hπ'lbl0]; exact hchg)
                refine ⟨α :: w', π_next, List.cons_ne_nil _ _,
                  ⟨hα_amp, by simpa only [AmpleFn.reducedTS, ← hπ'0] using hw'_val⟩, ?_, ?_, ?_, ?_⟩
                · simpa [DetLTS.execSeq_cons, AmpleFn.reducedTS, ← hπ'0] using hw'_end
                · intro i hi
                  cases i with
                  | zero => rfl
                  | succ i =>
                      simp only [List.take_succ_cons, DetLTS.execSeq_cons, AmpleFn.reducedTS,
                        ← hπ'0]
                      exact (hw'_c i (by simp at hi; omega)).trans hπ'lbl0
                · exact hnext0.trans hπ'B'
                · exact stutterEquiv_trans hnext_st hst_tail
      intro π hBpos hconst hchg
      exact hinner (Fintype.card S) (π.state 0) [] π (by simp) trivial
        (fun i hi => (Nat.not_lt_zero i hi).elim) rfl hBpos hconst hchg

/-- Internal cursor state for constructing the stuttering-equivalent reduced maximal path from any
full maximal path block-by-block. -/
private inductive RedCursor (af : AmpleFn ts) where
  | seg (s : S) (w : List Act) (hw : af.reducedTS.ValidActSeq s w) (hne : w ≠ [])
        (π_next : DetLTS.MaximalPath ts) (hend : af.reducedTS.execSeq s w = π_next.state 0)
        (hconst : ∀ i, i < w.length →
          ts.label (af.reducedTS.execSeq s (w.take i)) = ts.label s)
        (hchg : π_next.labelTrace 0 ≠ ts.label s)
        (idx : ℕ) (hidx : idx < w.length)
  | tail (π_const : DetLTS.MaximalPath af.reducedTS) (c : AP → Bool)
         (hconst : ∀ i, π_const.labelTrace i = c) (idx : ℕ)

/-- Current state pointed to by a `RedCursor`. -/
private def RedCursor.curState : RedCursor af → S
  | .seg s w _ _ _ _ _ _ idx _ => af.reducedTS.execSeq s (w.take idx)
  | .tail π_const _ _ idx => π_const.state idx

-- Initializes a `RedCursor` for a maximal path `π` of `ts`.
private noncomputable def initCursor [Fintype S] (hP : PeledAmpleConditions af)
    (π : DetLTS.MaximalPath ts) : RedCursor af :=
  open Classical in
  if hchg : ∃ j, π.labelTrace j ≠ π.labelTrace 0 then
    let B := Nat.find hchg
    have hBchg : π.labelTrace B ≠ π.labelTrace 0 := Nat.find_spec hchg
    have hBpos : 0 < B := by
      by_contra h0
      have hz : B = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz] at hBchg
      exact hBchg rfl
    have hBconst : ∀ j, j < B → π.labelTrace j = π.labelTrace 0 := by
      classical
      intro j hj
      by_contra hne
      exact Nat.not_lt_of_ge (Nat.find_min' hchg hne) hj
    let hex := finish_first_block hP B π hBpos hBconst hBchg
    let w := hex.choose
    let hex2 := hex.choose_spec
    let π_next := hex2.choose
    let hspec := hex2.choose_spec
    have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hspec.1
    .seg (π.state 0) w hspec.2.1 hspec.1 π_next hspec.2.2.1 hspec.2.2.2.1
      (by rw [hspec.2.2.2.2.1]; exact hBchg) 0 hlen_pos
  else
    have hconst : ∀ j, π.labelTrace j = π.labelTrace 0 := by
      intro j; by_contra hne; exact hchg ⟨j, hne⟩
    let hex := const_label_reduced_path hP π hconst
    .tail hex.choose (π.labelTrace 0) hex.choose_spec.2 0

/-- The initial state of `initCursor hP π` equals `π.state 0`. -/
private theorem initCursor_curState [Fintype S] (hP : PeledAmpleConditions af)
    (π : DetLTS.MaximalPath ts) :
    (initCursor hP π).curState = π.state 0 := by
  classical
  unfold initCursor
  split_ifs with hchg
  · rfl
  · have hconst : ∀ j, π.labelTrace j = π.labelTrace 0 := by
      intro j; by_contra hne; exact hchg ⟨j, hne⟩
    exact (const_label_reduced_path hP π hconst).choose_spec.1

-- Advances a `RedCursor` by one step in `af.reducedTS`.
private noncomputable def stepCursor [Fintype S] (hP : PeledAmpleConditions af) :
    RedCursor af → RedCursor af
  | .tail π_const c hconst idx => .tail π_const c hconst (idx + 1)
  | .seg s w hw hne π_next hend hconst hchg idx _ =>
      if hlt : idx + 1 < w.length then
        .seg s w hw hne π_next hend hconst hchg (idx + 1) hlt
      else
        initCursor hP π_next

/-- Every `stepCursor` transition is a valid maximal-path step in `af.reducedTS`. -/
private theorem stepCursor_valid [Fintype S] (hP : PeledAmpleConditions af) (cur : RedCursor af) :
    (∃ α ∈ af.reducedTS.enabled cur.curState,
      (stepCursor hP cur).curState = af.reducedTS.exec cur.curState α) ∨
    (af.reducedTS.enabled cur.curState = ∅ ∧ (stepCursor hP cur).curState = cur.curState) := by
  cases cur with
  | tail π_const c hconst idx =>
      exact π_const.step idx
  | seg s w hw hne π_next hend hconst hchg idx hidx =>
      left
      let α := w[idx]
      have hsplit : w.take idx ++ α :: w.drop (idx + 1) = w := by
        have h1 := List.take_append_drop idx w
        have h2 : w.drop idx = α :: w.drop (idx + 1) := List.drop_eq_getElem_cons hidx
        rw [h2] at h1
        exact h1
      have hw_split := (af.reducedTS.validActSeq_append s (w.take idx) (α :: w.drop (idx + 1))).mp
        (by rwa [hsplit])
      have hα_en : α ∈ af.reducedTS.enabled (af.reducedTS.execSeq s (w.take idx)) := hw_split.2.1
      refine ⟨α, hα_en, ?_⟩
      simp only [stepCursor]
      split_ifs with hlt
      · change af.reducedTS.execSeq s (w.take (idx + 1)) = _
        have htake : w.take (idx + 1) = w.take idx ++ [α] := List.take_succ_eq_append_getElem hidx
        rw [htake, af.reducedTS.execSeq_append]
        rfl
      · rw [initCursor_curState, ← hend]
        have hlen : idx + 1 = w.length := by omega
        have htake : w = w.take idx ++ [α] := by
          have := List.take_succ_eq_append_getElem hidx
          rw [hlen, List.take_length] at this
          exact this
        change af.reducedTS.execSeq s w =
          af.reducedTS.exec (af.reducedTS.execSeq s (w.take idx)) α
        conv_lhs => rw [htake]
        rw [af.reducedTS.execSeq_append]
        rfl

/-- Iterating `stepCursor` produces a `MaximalPath af.reducedTS` starting at `π.state 0`. -/
noncomputable def buildReducedPath [Fintype S] (hP : PeledAmpleConditions af)
    (π : DetLTS.MaximalPath ts) : DetLTS.MaximalPath af.reducedTS where
  state i := (Nat.iterate (stepCursor hP) i (initCursor hP π)).curState
  step i := by
    simpa only [Function.iterate_succ_apply'] using
      stepCursor_valid hP (Nat.iterate (stepCursor hP) i (initCursor hP π))

/-- The initial state of `buildReducedPath hP π` equals `π.state 0`. -/
theorem buildReducedPath_state_zero [Fintype S] (hP : PeledAmpleConditions af)
    (π : DetLTS.MaximalPath ts) :
    (buildReducedPath hP π).state 0 = π.state 0 :=
  initCursor_curState hP π

/-- Helper: stepping a `.seg` cursor `r` times while `idx + r < w.length` stays in the same
segment at `idx + r`. -/
private theorem iterate_stepCursor_seg_lt [Fintype S] (hP : PeledAmpleConditions af)
    {s : S} {w : List Act} {hw : af.reducedTS.ValidActSeq s w} {hne : w ≠ []}
    {π_next : DetLTS.MaximalPath ts} {hend : af.reducedTS.execSeq s w = π_next.state 0}
    {hconst : ∀ i, i < w.length → ts.label (af.reducedTS.execSeq s (w.take i)) = ts.label s}
    {hchg : π_next.labelTrace 0 ≠ ts.label s} :
    ∀ (r idx : ℕ) (hidx : idx < w.length) (hr : idx + r < w.length),
      Nat.iterate (stepCursor hP) r (.seg s w hw hne π_next hend hconst hchg idx hidx) =
        .seg s w hw hne π_next hend hconst hchg (idx + r) hr := by
  intro r
  induction r with
  | zero => intro idx hidx _; rfl
  | succ r ih =>
      intro idx hidx hr
      rw [Function.iterate_succ_apply']
      rw [ih idx hidx (by omega)]
      simp only [stepCursor]
      have hlt : idx + r + 1 < w.length := by omega
      simp only [hlt, ↓reduceDIte]
      rfl

/-- Helper: stepping a `.seg` cursor from `idx = 0` by `w.length` steps lands exactly on
`initCursor hP π_next`. -/
private theorem iterate_stepCursor_seg_end [Fintype S] (hP : PeledAmpleConditions af)
    {s : S} {w : List Act} {hw : af.reducedTS.ValidActSeq s w} {hne : w ≠ []}
    {π_next : DetLTS.MaximalPath ts} {hend : af.reducedTS.execSeq s w = π_next.state 0}
    {hconst : ∀ i, i < w.length → ts.label (af.reducedTS.execSeq s (w.take i)) = ts.label s}
    {hchg : π_next.labelTrace 0 ≠ ts.label s} (h0 : 0 < w.length) :
    Nat.iterate (stepCursor hP) w.length (.seg s w hw hne π_next hend hconst hchg 0 h0) =
      initCursor hP π_next := by
  have h1 : w.length = (w.length - 1) + 1 := (Nat.sub_add_cancel h0).symm
  conv_lhs => rw [h1]
  rw [Function.iterate_succ_apply']
  rw [iterate_stepCursor_seg_lt hP (w.length - 1) 0 h0 (by omega)]
  simp only [stepCursor]
  have hnot : ¬ (0 + (w.length - 1) + 1 < w.length) := by omega
  simp only [hnot, ↓reduceDIte]

/-- Helper: stepping a `.tail` cursor `i` times advances `idx` by `i`. -/
private theorem iterate_stepCursor_tail [Fintype S] (hP : PeledAmpleConditions af)
    {π_const : DetLTS.MaximalPath af.reducedTS} {c : AP → Bool}
    {hconst : ∀ i, π_const.labelTrace i = c} (i idx : ℕ) :
    Nat.iterate (stepCursor hP) i (.tail π_const c hconst idx) =
      .tail π_const c hconst (idx + i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [stepCursor, Nat.add_assoc]

/-- **Flagship Theorem 1A (Peled 1993 Main Stuttering-Equivalence Theorem):**
Under finite state space `[Fintype S]` and Peled's four ample-set conditions `C0 + C1 + C2 + C3`,
for EVERY maximal path `π` of the full transition system `ts`, `buildReducedPath hP π` is a
maximal path of `af.reducedTS` with the same initial state and a stuttering-equivalent label trace! -/
theorem peled93_full_path_has_stutter_equiv_reduced [Fintype S] (hP : PeledAmpleConditions af)
    (π : DetLTS.MaximalPath ts) :
    ∃ π_red : DetLTS.MaximalPath af.reducedTS,
      π_red.state 0 = π.state 0 ∧ StutterEquiv π_red.labelTrace π.labelTrace := by
  refine ⟨buildReducedPath hP π, buildReducedPath_state_zero hP π, ?_⟩
  funext k
  induction k generalizing π with
  | zero =>
      simp only [compressedTrace, blockStart, Option.map_some, Option.some.injEq]
      change ts.label ((buildReducedPath hP π).state 0) = ts.label (π.state 0)
      rw [buildReducedPath_state_zero hP π]
  | succ k ih =>
      classical
      by_cases hchg : ∃ j, π.labelTrace j ≠ π.labelTrace 0
      · let B := Nat.find hchg
        have hBchg : π.labelTrace B ≠ π.labelTrace 0 := Nat.find_spec hchg
        have hBpos : 0 < B := by
          by_contra h0
          have hz : B = 0 := Nat.eq_zero_of_not_pos h0
          rw [hz] at hBchg
          exact hBchg rfl
        have hBconst : ∀ j, j < B → π.labelTrace j = π.labelTrace 0 := by
          intro j hj
          by_contra hne
          exact Nat.not_lt_of_ge (Nat.find_min' hchg hne) hj
        let hex := finish_first_block hP B π hBpos hBconst hBchg
        let w := hex.choose
        let hex2 := hex.choose_spec
        let π_next := hex2.choose
        let hspec := hex2.choose_spec
        have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hspec.1
        have hinit : initCursor hP π =
            .seg (π.state 0) w hspec.2.1 hspec.1 π_next hspec.2.2.1 hspec.2.2.2.1
              (by rw [hspec.2.2.2.2.1]; exact hBchg) 0 hlen_pos := by
          unfold initCursor
          simp only [hchg, ↓reduceDIte]
          rfl
        have hred_const : ∀ i, i < w.length →
            (buildReducedPath hP π).labelTrace i = (buildReducedPath hP π).labelTrace 0 := by
          intro i hi
          change ts.label ((Nat.iterate (stepCursor hP) i (initCursor hP π)).curState) =
            ts.label ((buildReducedPath hP π).state 0)
          rw [buildReducedPath_state_zero hP π, hinit]
          have hiter := iterate_stepCursor_seg_lt hP
            (s := π.state 0) (w := w) (hw := hspec.2.1) (hne := hspec.1) (π_next := π_next)
            (hend := hspec.2.2.1) (hconst := hspec.2.2.2.1)
            (hchg := by rw [hspec.2.2.2.2.1]; exact hBchg) i 0 hlen_pos (by omega)
          rw [hiter]
          simp only [RedCursor.curState, Nat.zero_add]
          exact hspec.2.2.2.1 i hi
        have hred_shift : (fun i => (buildReducedPath hP π).labelTrace (w.length + i)) =
            (buildReducedPath hP π_next).labelTrace := by
          funext i
          change ts.label ((Nat.iterate (stepCursor hP) (w.length + i) (initCursor hP π)).curState) =
            ts.label ((Nat.iterate (stepCursor hP) i (initCursor hP π_next)).curState)
          rw [Nat.add_comm, Function.iterate_add_apply, hinit]
          have hend_it := iterate_stepCursor_seg_end hP
            (s := π.state 0) (w := w) (hw := hspec.2.1) (hne := hspec.1) (π_next := π_next)
            (hend := hspec.2.2.1) (hconst := hspec.2.2.2.1)
            (hchg := by rw [hspec.2.2.2.2.1]; exact hBchg) hlen_pos
          rw [hend_it]
        have hred_chg : (buildReducedPath hP π).labelTrace w.length ≠
            (buildReducedPath hP π).labelTrace 0 := by
          have h0 : (buildReducedPath hP π).labelTrace w.length =
              (buildReducedPath hP π_next).labelTrace 0 := by
            have := congrFun hred_shift 0
            simpa using this
          rw [h0]
          change ts.label ((buildReducedPath hP π_next).state 0) ≠
            ts.label ((buildReducedPath hP π).state 0)
          rw [buildReducedPath_state_zero hP π_next, buildReducedPath_state_zero hP π]
          change π_next.labelTrace 0 ≠ π.labelTrace 0
          rw [hspec.2.2.2.2.1]
          exact hBchg
        have hπ_shift_eq : (π.shift B).labelTrace = fun i => π.labelTrace (B + i) := rfl
        rw [compressedTrace_shift_first_block (buildReducedPath hP π).labelTrace
              hlen_pos hred_const hred_chg k,
            hred_shift,
            ih π_next,
            congrFun hspec.2.2.2.2.2 k,
            hπ_shift_eq,
            ← compressedTrace_shift_first_block π.labelTrace hBpos hBconst hBchg k]
      · have hconst : ∀ j, π.labelTrace j = π.labelTrace 0 := by
          intro j; by_contra hne; exact hchg ⟨j, hne⟩
        have hinit : initCursor hP π =
            .tail (const_label_reduced_path hP π hconst).choose (π.labelTrace 0)
              (const_label_reduced_path hP π hconst).choose_spec.2 0 := by
          unfold initCursor
          simp only [hchg, ↓reduceDIte]
        have hred_all : ∀ i, (buildReducedPath hP π).labelTrace i = π.labelTrace 0 := by
          intro i
          change ts.label ((Nat.iterate (stepCursor hP) i (initCursor hP π)).curState) = _
          rw [hinit, iterate_stepCursor_tail hP i 0]
          simpa [RedCursor.curState, DetLTS.MaximalPath.labelTrace, AmpleFn.reducedTS] using
            (const_label_reduced_path hP π hconst).choose_spec.2 i
        have hst : StutterEquiv (buildReducedPath hP π).labelTrace π.labelTrace :=
          stutterEquiv_of_const hred_all hconst
        exact congrFun hst (k + 1)

/-- **Flagship Theorem 1B — Peled (1993) `LTL₋ₓ` Model-Checking Equivalence (`C0 + C1 + C2 + C3`):**
For every finite-state `DetLTS`, every ample-set selector satisfying `C0–C3`, and EVERY next-free
LTL formula `φ : LTLx AP`, the full system satisfies `φ` iff the reduced system satisfies `φ`. -/
theorem peled93_ltlx_model_checking_equiv [Fintype S] (hP : PeledAmpleConditions af)
    (φ : LTLx AP) :
    ts.Satisfies φ ↔ af.reducedTS.Satisfies φ := by
  constructor
  · intro hfull π_red h0
    exact hfull (reducedMaximalPathToFull hP.c0 π_red) h0
  · intro hred π h0
    obtain ⟨π_red, hred0, hst⟩ := peled93_full_path_has_stutter_equiv_reduced hP π
    exact (peled93_ltlx_stutter_invariant hst φ).mp (hred π_red (hred0.trans h0))

/-- **Flagship Theorem 1C — Exact Preservation of `L`-Observable Reachability:**
Under `[Fintype S]` and `PeledAmpleConditions af`, any label-observable state predicate
`P : (AP → Bool) → Prop` is reachable from `ts.init` in the full system iff it is reachable from
`ts.init` in `af.reducedTS`. -/
theorem peled93_observable_reachability_equiv [Fintype S] (hP : PeledAmpleConditions af)
    (P : (AP → Bool) → Prop) :
    (∃ u, ts.Reachable ts.init u ∧ P (ts.label u)) ↔
    (∃ u, af.reducedTS.Reachable ts.init u ∧ P (ts.label u)) := by
  constructor
  · rintro ⟨u, hreach, hPu⟩
    obtain ⟨π, k, h0, hk⟩ := ts.exists_maximalPath_visiting hreach
    obtain ⟨π_red, hred0, hst⟩ := peled93_full_path_has_stutter_equiv_reduced hP π
    obtain ⟨a', b', _, hb0', haM', hbM', hblk'⟩ :=
      (stutterEquiv_iff_stutterAlign π_red.labelTrace π.labelTrace).mp hst
    obtain ⟨q', hq'l, hq'u⟩ := exists_block_of_strictMono hb0' hbM' k
    have hlbl : π_red.labelTrace (a' q') = π.labelTrace k :=
      hblk' q' (a' q') k (le_refl _) (haM' (Nat.lt_succ_self q')) hq'l hq'u
    refine ⟨π_red.state (a' q'), ?_, ?_⟩
    · rw [← h0, ← hred0]
      exact π_red.reachable_state (a' q')
    · change P (π_red.labelTrace (a' q'))
      rw [hlbl]
      change P (ts.label (π.state k))
      rwa [hk]
  · rintro ⟨u, hreach, hPu⟩
    exact ⟨u, af.reduced_reachable_implies_full hreach, hPu⟩

end Soundness

/-! ## Section 2: Flagship Theorem 2 — Exponential `2^n` vs. `n + 1` Reduction Witness -/

/-- Computable finder returning the least index `i : Fin n` with `v i = false`, or `none` when
every entry of `v` is `true`. Structurally recursive via `List.finRange` so `decide` reduces it
directly in the kernel. -/
def firstFalse {n : ℕ} (v : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? fun i => !v i

/-- If `firstFalse v = some i`, then `v i = false`. -/
theorem firstFalse_some_val {n : ℕ} {v : Fin n → Bool} {i : Fin n}
    (h : firstFalse v = some i) : v i = false := by
  have hp := List.find?_some h
  simpa using hp

/-- `firstFalse v = none` iff every entry of `v` is `true`. -/
theorem firstFalse_eq_none_iff {n : ℕ} (v : Fin n → Bool) :
    firstFalse v = none ↔ ∀ i : Fin n, v i = true := by
  simp [firstFalse, List.find?_eq_none]

/-- The `k`-th prefix vector (`true` on indices `< k`, `false` on indices `≥ k`). -/
def prefixVec (n : ℕ) (k : ℕ) : Fin n → Bool :=
  fun i => decide (i.val < k)

/-- Updating coordinate `k` of `prefixVec n k` to `true` yields `prefixVec n (k + 1)`. -/
theorem update_prefixVec {n k : ℕ} (hk : k < n) :
    Function.update (prefixVec n k) ⟨k, hk⟩ true = prefixVec n (k + 1) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj; simp [prefixVec]
  · rw [Function.update_of_ne hj]
    have hne : j.val ≠ k := fun h => hj (Fin.ext h)
    simp only [prefixVec]
    by_cases hlt : j.val < k
    · simp [hlt, show j.val < k + 1 by omega]
    · simp [hlt, show ¬ (j.val < k + 1) by omega]

/-- `firstFalse (prefixVec n k)` returns `some ⟨k, hk⟩` whenever `k < n`. -/
theorem firstFalse_prefixVec_lt {n k : ℕ} (hk : k < n) :
    firstFalse (prefixVec n k) = some ⟨k, hk⟩ := by
  simp only [firstFalse]
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [prefixVec], k, by simpa using hk, by simp, ?_⟩
  intro j hj
  have hj_lt : j < n := lt_trans hj hk
  simp [prefixVec, hj]

/-- `firstFalse (prefixVec n k)` returns `none` whenever `n ≤ k`. -/
theorem firstFalse_prefixVec_ge {n k : ℕ} (hk : n ≤ k) :
    firstFalse (prefixVec n k) = none := by
  rw [firstFalse_eq_none_iff]
  intro i
  simp [prefixVec, lt_of_lt_of_le i.isLt hk]

/-- Pure `n`-process independent invisible local-step system on `Fin n → Bool`:
process `i` is enabled iff bit `i = false`, sets bit `i := true`, and all labels are constant
`false` (so every local action is globally invisible). Full reachable states = `2^n`; ample-set
reduced reachable states = `n + 1`. -/
def indepLocalTS (n : ℕ) : DetLTS (Fin n → Bool) (Fin n) Unit where
  init := fun _ => false
  enabled s := Finset.univ.filter fun i => s i = false
  exec s i := Function.update s i true
  label _ _ := false

/-- Canonical Peled ample-set selector for `indepLocalTS n`: at state `s`, selects the singleton
containing the least `i : Fin n` with `s i = false` (if any), and `∅` once all bits are `true`. -/
def indepLocalAmple (n : ℕ) : AmpleFn (indepLocalTS n) where
  ample s :=
    match firstFalse s with
    | some i => {i}
    | none => ∅
  subset s := by
    intro a ha
    cases hf : firstFalse s with
    | none => simp [hf] at ha
    | some i =>
        simp only [hf, Finset.mem_singleton] at ha
        subst ha
        simp only [indepLocalTS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact firstFalse_some_val hf

/-- Distinct local actions in `indepLocalTS n` are independent. -/
theorem indepLocalTS_indep (n : ℕ) {i j : Fin n} (hne : i ≠ j) :
    Indep (indepLocalTS n) i j where
  ne := hne
  en_left s _ hj := by
    simp only [indepLocalTS, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [Function.update_of_ne hne.symm]
    exact hj
  en_right s hi _ := by
    simp only [indepLocalTS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [Function.update_of_ne hne]
    exact hi
  comm s _ _ := by
    simp only [indepLocalTS]
    exact (Function.update_comm hne.symm true true s).symm

/-- Hamming weight (number of `true` bits) of a Boolean vector `s : Fin n → Bool`. -/
def trueCount {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => s i = true).card

/-- Setting a `false` bit to `true` strictly increases `trueCount` by `1`. -/
theorem trueCount_update_true {n : ℕ} (s : Fin n → Bool) {i : Fin n} (hi : s i = false) :
    trueCount (Function.update s i true) = trueCount s + 1 := by
  have hset : (Finset.univ.filter fun j : Fin n => Function.update s i true j = true) =
      insert i (Finset.univ.filter fun j : Fin n => s j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => s j = true) := by
    simp [hi]
  simp only [trueCount, hset, Finset.card_insert_of_notMem hnotmem]

/-- `indepLocalAmple n` satisfies all four Peled conditions `C0 + C1 + C2 + C3`. -/
theorem indepLocalAmple_peled_conditions (n : ℕ) :
    PeledAmpleConditions (indepLocalAmple n) where
  c0 s := by
    simp only [indepLocalAmple]
    cases hf : firstFalse s with
    | none =>
        simp only [true_iff]
        ext i
        simp only [indepLocalTS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have ht := (firstFalse_eq_none_iff s).mp hf i
        simp [ht]
    | some i =>
        simp only [Finset.singleton_ne_empty, false_iff]
        intro hemp
        have hi : s i = false := firstFalse_some_val hf
        have hmem : i ∈ (indepLocalTS n).enabled s := by simp [indepLocalTS, hi]
        rw [hemp] at hmem
        exact Finset.notMem_empty i hmem
  c1 s _ β _ _ _ hβnot α hα := by
    apply indepLocalTS_indep n
    intro heq
    subst heq
    exact hβnot hα
  c2 _ _ _ _ _ _ := rfl
  c3 := condC3_of_strict_increasing_rank trueCount fun s α hα => by
    have hα_en : α ∈ (indepLocalTS n).enabled s := (indepLocalAmple n).subset s hα
    simp only [indepLocalTS, Finset.mem_filter, Finset.mem_univ, true_and] at hα_en
    change trueCount s < trueCount (Function.update s α true)
    rw [trueCount_update_true s hα_en]
    exact Nat.lt_succ_self _

/-- Every state `s : Fin n → Bool` is reachable from `fun _ => false` in `indepLocalTS n`. -/
theorem indepLocalTS_all_reachable (n : ℕ) (s : Fin n → Bool) :
    (indepLocalTS n).Reachable (indepLocalTS n).init s := by
  have hgen : ∀ k : ℕ, ∀ s : Fin n → Bool, trueCount s = k →
      (indepLocalTS n).Reachable (indepLocalTS n).init s := by
    intro k
    induction k with
    | zero =>
        intro s hk
        have hs : s = fun _ => false := by
          funext i
          by_contra hne
          have ht : s i = true := by cases h : s i <;> simp_all
          have hpos : 0 < trueCount s :=
            Finset.card_pos.mpr ⟨i, by simp [ht]⟩
          omega
        subst hs
        exact (indepLocalTS n).reachable_refl _
    | succ k ih =>
        intro s hk
        have hne : (Finset.univ.filter fun i : Fin n => s i = true).Nonempty :=
          Finset.card_pos.mp (by rw [← trueCount, hk]; exact Nat.succ_pos k)
        obtain ⟨i, hi⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let s' := Function.update s i false
        have hs'_eq : Function.update s' i true = s := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hi]
          · simp [s', Function.update_of_ne hji]
        have hs'_cnt : trueCount s' = k := by
          have hup := trueCount_update_true s' (i := i) (by simp [s'])
          rw [hs'_eq, hk] at hup
          omega
        have hstep : (indepLocalTS n).Reachable s' s := by
          rw [← hs'_eq]
          exact (indepLocalTS n).reachable_step (by simp [indepLocalTS, s'])
        exact (indepLocalTS n).reachable_trans (ih s' hs'_cnt) hstep
  exact hgen (trueCount s) s rfl

/-- The states reachable in `(indepLocalAmple n).reducedTS` are EXACTLY the `n + 1` prefix vectors
`prefixVec n k` for `k ≤ n`. -/
theorem indepLocalAmple_reduced_reachable_iff (n : ℕ) (s : Fin n → Bool) :
    (indepLocalAmple n).reducedTS.Reachable (indepLocalTS n).init s ↔
      ∃ k : Fin (n + 1), s = prefixVec n k.val := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    suffices ∀ (k : ℕ) (hk : k ≤ n) (w : List (Fin n)),
        (indepLocalAmple n).reducedTS.ValidActSeq (prefixVec n k) w →
        ∃ m : Fin (n + 1),
          (indepLocalAmple n).reducedTS.execSeq (prefixVec n k) w = prefixVec n m.val by
      have h0 : (indepLocalTS n).init = prefixVec n 0 := by
        funext i; simp [indepLocalTS, prefixVec]
      rw [h0] at hw ⊢
      exact this 0 (Nat.zero_le n) w hw
    intro k hk w
    induction w generalizing k with
    | nil =>
        intro _
        exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
    | cons α w ih =>
        intro ⟨hα, hw'⟩
        change α ∈ (indepLocalAmple n).ample (prefixVec n k) at hα
        simp only [indepLocalAmple] at hα
        by_cases hkn : k < n
        · rw [firstFalse_prefixVec_lt hkn, Finset.mem_singleton] at hα
          subst hα
          have hupd : (indepLocalAmple n).reducedTS.exec (prefixVec n k) ⟨k, hkn⟩ =
              prefixVec n (k + 1) := update_prefixVec hkn
          simp only [DetLTS.execSeq_cons, hupd]
          rw [hupd] at hw'
          exact ih (k + 1) (Nat.succ_le_of_lt hkn) hw'
        · rw [firstFalse_prefixVec_ge (Nat.le_of_not_lt hkn)] at hα
          exact (Finset.notMem_empty α hα).elim
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hstep : ∀ m : ℕ, m ≤ n →
        (indepLocalAmple n).reducedTS.Reachable (prefixVec n 0) (prefixVec n m) := by
      intro m hm
      induction m with
      | zero => exact (indepLocalAmple n).reducedTS.reachable_refl _
      | succ m ih =>
          have hmn : m < n := Nat.lt_of_succ_le hm
          have hamp : (⟨m, hmn⟩ : Fin n) ∈ (indepLocalAmple n).ample (prefixVec n m) := by
            simp [indepLocalAmple, firstFalse_prefixVec_lt hmn]
          have hupd : (indepLocalAmple n).reducedTS.exec (prefixVec n m) ⟨m, hmn⟩ =
              prefixVec n (m + 1) := update_prefixVec hmn
          have h1 : (indepLocalAmple n).reducedTS.Reachable (prefixVec n m) (prefixVec n (m + 1)) := by
            rw [← hupd]
            exact (indepLocalAmple n).reducedTS.reachable_step hamp
          exact (indepLocalAmple n).reducedTS.reachable_trans (ih (Nat.le_of_lt hmn)) h1
    have h0 : (indepLocalTS n).init = prefixVec n 0 := by
      funext i; simp [indepLocalTS, prefixVec]
    rw [h0]
    exact hstep k (Nat.le_of_lt_succ hk)

/-- `prefixVec n` is injective on `Fin (n + 1)`. -/
theorem prefixVec_injective (n : ℕ) :
    Function.Injective (fun k : Fin (n + 1) => prefixVec n k.val) := by
  intro k₁ k₂ heq
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := congrFun heq ⟨k₁.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₂.isLt)⟩
    simp [prefixVec, hlt] at h
  · have h := congrFun heq ⟨k₂.val, lt_of_lt_of_le hgt (Nat.le_of_lt_succ k₁.isLt)⟩
    simp [prefixVec, hgt] at h

section
open Classical

/-- **Flagship Theorem 2A (Exact `2^n` vs. `n + 1` State-Space Reduction):**
For every `n : ℕ`, the full reachable state set of `indepLocalTS n` has cardinality `2 ^ n`,
the Peled-reduced reachable state set of `(indepLocalAmple n).reducedTS` has cardinality `n + 1`,
and both systems satisfy the exact same `LTL₋ₓ` formulas! -/
theorem peled93_exp_vs_linear_local_witness (n : ℕ) :
    (Finset.univ.filter fun s => (indepLocalTS n).Reachable (indepLocalTS n).init s).card = 2 ^ n ∧
    (Finset.univ.filter fun s =>
      (indepLocalAmple n).reducedTS.Reachable (indepLocalTS n).init s).card = n + 1 ∧
    PeledAmpleConditions (indepLocalAmple n) ∧
    ∀ φ : LTLx Unit, (indepLocalTS n).Satisfies φ ↔ (indepLocalAmple n).reducedTS.Satisfies φ := by
  have hfull : (Finset.univ.filter fun s =>
      (indepLocalTS n).Reachable (indepLocalTS n).init s) = Finset.univ := by
    ext s; simp [indepLocalTS_all_reachable n s]
  have hred : (Finset.univ.filter fun s =>
      (indepLocalAmple n).reducedTS.Reachable (indepLocalTS n).init s) =
      Finset.univ.image (fun k : Fin (n + 1) => prefixVec n k.val) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      indepLocalAmple_reduced_reachable_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  refine ⟨?_, ?_, indepLocalAmple_peled_conditions n,
    fun φ => peled93_ltlx_model_checking_equiv (indepLocalAmple_peled_conditions n) φ⟩
  · rw [hfull, Finset.card_univ, Fintype.card_fun]
    simp
  · rw [hred, Finset.card_image_of_injective _ (prefixVec_injective n), Finset.card_univ,
      Fintype.card_fin]

end

/-- `n` independent globally-invisible local steps (`some i`) plus a final observable
synchronization action (`none`) transitioning `some (fun _ => true)` to the synced state `none`
(where `label none () = true`). -/
def indepSyncTS (n : ℕ) : DetLTS (Option (Fin n → Bool)) (Option (Fin n)) Unit where
  init := some (fun _ => false)
  enabled
    | none => ∅
    | some v =>
        if ∀ i, v i = true then {none}
        else (Finset.univ.filter fun i : Fin n => v i = false).image some
  exec
    | none, _ => none
    | some _, none => none
    | some v, some i => some (Function.update v i true)
  label
    | none, _ => true
    | some _, _ => false

/-- Valid Peled ample-set selector for `indepSyncTS n`: picks the least unfinished local step
`some i` when any local bit is `false`, expands `{none}` (fully expanded!) when all bits are
`true`, and `∅` at `none`. -/
def indepSyncAmple (n : ℕ) : AmpleFn (indepSyncTS n) where
  ample
    | none => ∅
    | some v =>
        match firstFalse v with
        | some i => {some i}
        | none => {none}
  subset s := by
    cases s with
    | none => simp [indepSyncTS]
    | some v =>
        intro a ha
        cases hf : firstFalse v with
        | some i =>
            simp only [hf, Finset.mem_singleton] at ha
            subst ha
            have hi : v i = false := firstFalse_some_val hf
            have hnotall : ¬ (∀ j, v j = true) := fun hall => by
              have := hall i; rw [hi] at this; cases this
            simp only [indepSyncTS, hnotall, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            exact ⟨i, hi, rfl⟩
        | none =>
            simp only [hf, Finset.mem_singleton] at ha
            subst ha
            have hall : ∀ j, v j = true := (firstFalse_eq_none_iff v).mp hf
            simp [indepSyncTS, hall]

/-- Ranking function on `Option (Fin n → Bool)` proving `indepSyncTS n` is strictly acyclic. -/
def syncRank {n : ℕ} : Option (Fin n → Bool) → ℕ
  | some v => trueCount v
  | none => n + 1

/-- Every local action `some i` is globally invisible in `indepSyncTS n`. -/
theorem indepSyncTS_local_invisible (n : ℕ) (i : Fin n) :
    Invisible (indepSyncTS n) (some i) := by
  intro s hs
  cases s with
  | none => simp [indepSyncTS] at hs
  | some v => rfl

/-- Distinct local actions `some i` and `some j` are independent in `indepSyncTS n`, and `some i`
is vacuously independent of `none` (they are never simultaneously enabled). -/
theorem indepSyncTS_local_indep (n : ℕ) (i : Fin n) {β : Option (Fin n)} (hne : some i ≠ β) :
    Indep (indepSyncTS n) (some i) β where
  ne := hne
  en_left s hα hβ := by
    cases s with
    | none => simp [indepSyncTS] at hα
    | some v =>
        cases β with
        | none =>
            by_cases hall : ∀ k, v k = true
            · simp [indepSyncTS, hall] at hα
            · simp [indepSyncTS, hall] at hβ
        | some j =>
            have hij : i ≠ j := fun h => hne (congrArg some h)
            by_cases hall : ∀ k, v k = true
            · simp [indepSyncTS, hall] at hα
            · simp only [indepSyncTS, hall, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, Option.some.injEq, exists_eq_right] at hβ
              have hnotall' : ¬ (∀ k, Function.update v i true k = true) := fun h => by
                have := h j; rw [Function.update_of_ne hij.symm, hβ] at this; cases this
              simp only [indepSyncTS, hnotall', ↓reduceIte, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, Option.some.injEq, exists_eq_right]
              rw [Function.update_of_ne hij.symm]; exact hβ
  en_right s hα hβ := by
    cases s with
    | none => simp [indepSyncTS] at hα
    | some v =>
        cases β with
        | none =>
            by_cases hall : ∀ k, v k = true
            · simp [indepSyncTS, hall] at hα
            · simp [indepSyncTS, hall] at hβ
        | some j =>
            have hij : i ≠ j := fun h => hne (congrArg some h)
            by_cases hall : ∀ k, v k = true
            · simp [indepSyncTS, hall] at hα
            · simp only [indepSyncTS, hall, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, Option.some.injEq, exists_eq_right] at hα
              have hnotall' : ¬ (∀ k, Function.update v j true k = true) := fun h => by
                have := h i; rw [Function.update_of_ne hij, hα] at this; cases this
              simp only [indepSyncTS, hnotall', ↓reduceIte, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, Option.some.injEq, exists_eq_right]
              rw [Function.update_of_ne hij]; exact hα
  comm s hα hβ := by
    cases s with
    | none => simp [indepSyncTS] at hα
    | some v =>
        cases β with
        | none =>
            by_cases hall : ∀ k, v k = true
            · simp [indepSyncTS, hall] at hα
            · simp [indepSyncTS, hall] at hβ
        | some j =>
            have hij : i ≠ j := fun h => hne (congrArg some h)
            simp only [indepSyncTS, Option.some.injEq]
            exact (Function.update_comm hij.symm true true v).symm

/-- `indepSyncAmple n` satisfies all four Peled conditions `C0 + C1 + C2 + C3`. -/
theorem indepSyncAmple_peled_conditions (n : ℕ) :
    PeledAmpleConditions (indepSyncAmple n) where
  c0 s := by
    cases s with
    | none => simp [indepSyncAmple, indepSyncTS]
    | some v =>
        simp only [indepSyncAmple]
        cases hf : firstFalse v with
        | some i =>
            simp only [Finset.singleton_ne_empty, false_iff]
            have hi : v i = false := firstFalse_some_val hf
            have hnotall : ¬ (∀ k, v k = true) := fun h => by
              have := h i; rw [hi] at this; cases this
            intro hemp
            have hmem : some i ∈ (indepSyncTS n).enabled (some v) := by
              simp only [indepSyncTS, hnotall, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact ⟨i, hi, rfl⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty _ hmem
        | none =>
            have hall : ∀ k, v k = true := (firstFalse_eq_none_iff v).mp hf
            simp [indepSyncTS, hall]
  c1 s w β hw havoid hβen hβnot α hα := by
    cases s with
    | none => simp [indepSyncAmple] at hα
    | some v =>
        simp only [indepSyncAmple] at hα hβnot
        cases hf : firstFalse v with
        | some i =>
            rw [hf, Finset.mem_singleton] at hα
            subst hα
            apply indepSyncTS_local_indep n i
            intro heq
            subst heq
            exact hβnot (by simp [hf])
        | none =>
            rw [hf, Finset.mem_singleton] at hα
            subst hα
            exfalso
            have hall : ∀ k, v k = true := (firstFalse_eq_none_iff v).mp hf
            have hen0 : (indepSyncTS n).enabled (some v) = {none} := by
              simp [indepSyncTS, hall]
            cases w with
            | nil =>
                rw [DetLTS.execSeq_nil, hen0, Finset.mem_singleton] at hβen
                exact hβnot (by simp [hf, hβen])
            | cons a w' =>
                have ha : a ∈ (indepSyncTS n).enabled (some v) := hw.1
                rw [hen0, Finset.mem_singleton] at ha
                exact havoid a (List.mem_cons_self ..) (by simp [indepSyncAmple, hf, ha])
  c2 s hsub α hα := by
    cases s with
    | none =>
        have hne := (Finset.ssubset_iff_subset_ne.mp hsub).2
        simp [indepSyncAmple, indepSyncTS] at hne
    | some v =>
        simp only [indepSyncAmple] at hsub hα
        cases hf : firstFalse v with
        | some i =>
            rw [hf, Finset.mem_singleton] at hα
            subst hα
            exact indepSyncTS_local_invisible n i
        | none =>
            have hall : ∀ k, v k = true := (firstFalse_eq_none_iff v).mp hf
            have hne := (Finset.ssubset_iff_subset_ne.mp hsub).2
            simp [hf, indepSyncTS, hall] at hne
  c3 := condC3_of_strict_increasing_rank syncRank fun s α hα => by
    cases s with
    | none => simp [indepSyncAmple] at hα
    | some v =>
        simp only [indepSyncAmple] at hα
        cases hf : firstFalse v with
        | some i =>
            rw [hf, Finset.mem_singleton] at hα
            subst hα
            have hi : v i = false := firstFalse_some_val hf
            change trueCount v < trueCount (Function.update v i true)
            rw [trueCount_update_true v hi]
            exact Nat.lt_succ_self _
        | none =>
            rw [hf, Finset.mem_singleton] at hα
            subst hα
            change trueCount v < n + 1
            have hle : trueCount v ≤ n := by
              calc trueCount v ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
                _ = n := by simp
            omega

section
open Classical

/-- Every state of `indepSyncTS n` (`2^n` pre-sync states + `1` synced state) is reachable in the
full system, whereas `(indepSyncAmple n).reducedTS` visits only `n + 1` pre-sync states + `1`
synced state, and BOTH satisfy `F synced` (`LTLx.eventually (.ap ())`) and every `LTL₋ₓ` formula! -/
theorem peled93_exp_vs_linear_sync_witness (n : ℕ) :
    (Finset.univ.filter fun s => (indepSyncTS n).Reachable (indepSyncTS n).init s).card = 2 ^ n + 1 ∧
    (Finset.univ.filter fun s =>
      (indepSyncAmple n).reducedTS.Reachable (indepSyncTS n).init s).card = n + 2 ∧
    PeledAmpleConditions (indepSyncAmple n) ∧
    (indepSyncTS n).Satisfies (LTLx.eventually (.ap ())) ∧
    (indepSyncAmple n).reducedTS.Satisfies (LTLx.eventually (.ap ())) ∧
    ∀ φ : LTLx Unit, (indepSyncTS n).Satisfies φ ↔ (indepSyncAmple n).reducedTS.Satisfies φ := by
  -- Helper: lift any valid sequence of `indepLocalTS n` to `indepSyncTS n`.
  have hlift_full : ∀ (v : Fin n → Bool) (w : List (Fin n)),
      (indepLocalTS n).ValidActSeq v w →
      (indepSyncTS n).ValidActSeq (some v) (w.map some) ∧
      (indepSyncTS n).execSeq (some v) (w.map some) = some ((indepLocalTS n).execSeq v w) := by
    intro v w
    induction w generalizing v with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons i w ih =>
        intro ⟨hi, hw⟩
        simp only [indepLocalTS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hnotall : ¬ (∀ k, v k = true) := fun h => by have := h i; rw [hi] at this; cases this
        have hi' : some i ∈ (indepSyncTS n).enabled (some v) := by
          simp only [indepSyncTS, hnotall, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨i, hi, rfl⟩
        have ⟨h1, h2⟩ := ih (Function.update v i true) hw
        exact ⟨⟨hi', h1⟩, h2⟩
  have hfull_all : ∀ s : Option (Fin n → Bool),
      (indepSyncTS n).Reachable (indepSyncTS n).init s := by
    intro s
    cases s with
    | some v =>
        obtain ⟨w, hw, rfl⟩ := indepLocalTS_all_reachable n v
        obtain ⟨hw', hend⟩ := hlift_full _ w hw
        exact ⟨w.map some, hw', hend⟩
    | none =>
        obtain ⟨w, hw, hend⟩ := indepLocalTS_all_reachable n (fun _ => true)
        obtain ⟨hw', hend'⟩ := hlift_full _ w hw
        rw [hend] at hend'
        have hsync : (indepSyncTS n).Reachable (some (fun _ => true)) none :=
          (indepSyncTS n).reachable_step (α := none) (by simp [indepSyncTS])
        exact (indepSyncTS n).reachable_trans ⟨w.map some, hw', hend'⟩ hsync
  have hpref : ∀ m : ℕ, m ≤ n →
      (indepSyncAmple n).reducedTS.Reachable (some (prefixVec n 0))
        (some (prefixVec n m)) := by
    intro m hm
    induction m with
    | zero => exact (indepSyncAmple n).reducedTS.reachable_refl _
    | succ m ih =>
        have hmn : m < n := Nat.lt_of_succ_le hm
        have hamp : some ⟨m, hmn⟩ ∈ (indepSyncAmple n).ample (some (prefixVec n m)) := by
          simp [indepSyncAmple, firstFalse_prefixVec_lt hmn]
        have hupd : (indepSyncAmple n).reducedTS.exec (some (prefixVec n m)) (some ⟨m, hmn⟩) =
            some (prefixVec n (m + 1)) := congrArg some (update_prefixVec hmn)
        have h1 : (indepSyncAmple n).reducedTS.Reachable (some (prefixVec n m))
            (some (prefixVec n (m + 1))) := by
          rw [← hupd]; exact (indepSyncAmple n).reducedTS.reachable_step hamp
        exact (indepSyncAmple n).reducedTS.reachable_trans (ih (Nat.le_of_lt hmn)) h1
  have hred_iff : ∀ s : Option (Fin n → Bool),
      (indepSyncAmple n).reducedTS.Reachable (indepSyncTS n).init s ↔
        s = none ∨ ∃ k : Fin (n + 1), s = some (prefixVec n k.val) := by
    intro s
    constructor
    · rintro ⟨w, hw, rfl⟩
      suffices ∀ (k : ℕ) (hk : k ≤ n) (w : List (Option (Fin n))),
          (indepSyncAmple n).reducedTS.ValidActSeq (some (prefixVec n k)) w →
          (indepSyncAmple n).reducedTS.execSeq (some (prefixVec n k)) w = none ∨
          ∃ m : Fin (n + 1),
            (indepSyncAmple n).reducedTS.execSeq (some (prefixVec n k)) w =
              some (prefixVec n m.val) by
        have h0 : (indepSyncTS n).init = some (prefixVec n 0) :=
          congrArg some (funext fun _ => rfl)
        rw [h0] at hw ⊢
        exact this 0 (Nat.zero_le n) w hw
      intro k hk w
      induction w generalizing k with
      | nil => intro _; exact Or.inr ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
      | cons a w ih =>
          intro ⟨ha, hw'⟩
          change a ∈ (indepSyncAmple n).ample (some (prefixVec n k)) at ha
          simp only [indepSyncAmple] at ha
          by_cases hkn : k < n
          · rw [firstFalse_prefixVec_lt hkn, Finset.mem_singleton] at ha
            subst ha
            have hupd : (indepSyncAmple n).reducedTS.exec (some (prefixVec n k)) (some ⟨k, hkn⟩) =
                some (prefixVec n (k + 1)) := congrArg some (update_prefixVec hkn)
            simp only [DetLTS.execSeq_cons, hupd]
            rw [hupd] at hw'
            exact ih (k + 1) (Nat.succ_le_of_lt hkn) hw'
          · rw [firstFalse_prefixVec_ge (Nat.le_of_not_lt hkn), Finset.mem_singleton] at ha
            subst ha
            have hnext : (indepSyncAmple n).reducedTS.exec (some (prefixVec n k)) none = none := rfl
            rw [hnext] at hw'
            cases w with
            | nil => left; rfl
            | cons b w'' =>
                simp [AmpleFn.reducedTS, indepSyncAmple] at hw'
    · rintro (rfl | ⟨⟨k, hk⟩, rfl⟩)
      · have h0 : (indepSyncTS n).init = some (prefixVec n 0) :=
          congrArg some (funext fun _ => rfl)
        rw [h0]
        have hsync : (indepSyncAmple n).reducedTS.Reachable (some (prefixVec n n)) none :=
          (indepSyncAmple n).reducedTS.reachable_step (α := none)
            (by simp [AmpleFn.reducedTS, indepSyncAmple, firstFalse_prefixVec_ge (le_refl n)])
        exact (indepSyncAmple n).reducedTS.reachable_trans (hpref n (le_refl n)) hsync
      · have h0 : (indepSyncTS n).init = some (prefixVec n 0) :=
          congrArg some (funext fun _ => rfl)
        rw [h0]
        exact hpref k (Nat.le_of_lt_succ hk)
  have hfull_card : (Finset.univ.filter fun s =>
      (indepSyncTS n).Reachable (indepSyncTS n).init s).card = 2 ^ n + 1 := by
    have heq : (Finset.univ.filter fun s =>
        (indepSyncTS n).Reachable (indepSyncTS n).init s) = Finset.univ := by
      ext s; simp [hfull_all s]
    rw [heq, Finset.card_univ, Fintype.card_option, Fintype.card_fun]
    simp
  have hred_card : (Finset.univ.filter fun s =>
      (indepSyncAmple n).reducedTS.Reachable (indepSyncTS n).init s).card = n + 2 := by
    have heq : (Finset.univ.filter fun s =>
        (indepSyncAmple n).reducedTS.Reachable (indepSyncTS n).init s) =
        insert none (Finset.univ.image (fun k : Fin (n + 1) => some (prefixVec n k.val))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
        hred_iff]
      constructor
      · rintro (rfl | ⟨k, rfl⟩)
        · left; rfl
        · right; exact ⟨k, rfl⟩
      · rintro (rfl | ⟨k, hk⟩)
        · left; rfl
        · right; exact ⟨k, hk.symm⟩
    have hnotmem : (none : Option (Fin n → Bool)) ∉
        Finset.univ.image (fun k : Fin (n + 1) => some (prefixVec n k.val)) := by
      simp
    have hinj : Function.Injective (fun k : Fin (n + 1) => some (prefixVec n k.val)) :=
      fun _ _ h => prefixVec_injective n (Option.some.inj h)
    rw [heq, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
  have hred_sat_F : (indepSyncAmple n).reducedTS.Satisfies (LTLx.eventually (.ap ())) := by
    intro π _
    rw [LTLx.sat_eventually]
    have hrank_step : ∀ k, π.state k = none ∨ syncRank (π.state k) < syncRank (π.state (k + 1)) := by
      intro k
      cases hsk : π.state k with
      | none => left; rfl
      | some v =>
          right
          rcases π.step k with ⟨α, hα, hst⟩ | ⟨hd, _⟩
          · rw [hsk] at hα hst
            rw [hst]
            simp only [AmpleFn.reducedTS, indepSyncAmple] at hα
            cases hf : firstFalse v with
            | some i =>
                rw [hf, Finset.mem_singleton] at hα; subst hα
                have hi : v i = false := firstFalse_some_val hf
                change trueCount v < trueCount (Function.update v i true)
                rw [trueCount_update_true v hi]; exact Nat.lt_succ_self _
            | none =>
                rw [hf, Finset.mem_singleton] at hα; subst hα
                change trueCount v < n + 1
                have hle : trueCount v ≤ n := by
                  calc trueCount v ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
                    _ = n := by simp
                omega
          · rw [hsk] at hd
            have hne := ((indepSyncAmple_peled_conditions n).c0 (some v)).mp hd
            exfalso
            by_cases hall : ∀ j, v j = true
            · simp [indepSyncTS, hall] at hne
            · simp only [not_forall] at hall
              rcases hall with ⟨j, hj⟩
              have hjf : v j = false := by cases h : v j <;> simp_all
              have hnotall : ¬ (∀ k, v k = true) := fun h => by
                have := h j; rw [hjf] at this; cases this
              have hmem : some j ∈ (indepSyncTS n).enabled (some v) := by
                simp only [indepSyncTS, hnotall, ↓reduceIte, Finset.mem_image,
                  Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨j, hjf, rfl⟩
              rw [hne] at hmem
              exact Finset.notMem_empty _ hmem
    have hex : ∃ d, π.state d = none := by
      by_contra hall
      have hge : ∀ k, k ≤ syncRank (π.state k) := by
        intro k
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
            rcases hrank_step k with hnone | hlt
            · exact (hall ⟨k, hnone⟩).elim
            · omega
      have hbig := hge (n + 1)
      cases hsn : π.state (n + 1) with
      | none => exact hall ⟨n + 1, hsn⟩
      | some v =>
          rw [hsn] at hbig
          have hle : trueCount v ≤ n := by
            calc trueCount v ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := by simp
          change n + 1 ≤ trueCount v at hbig
          omega
    obtain ⟨d, hd⟩ := hex
    refine ⟨d, ?_⟩
    simp only [LTLx.Sat, LTLx.traceShift, Nat.add_zero, DetLTS.MaximalPath.labelTrace, hd,
      AmpleFn.reducedTS, indepSyncTS]
  have hequiv := fun φ => peled93_ltlx_model_checking_equiv (indepSyncAmple_peled_conditions n) φ
  exact ⟨hfull_card, hred_card, indepSyncAmple_peled_conditions n,
    (hequiv (LTLx.eventually (.ap ()))).mpr hred_sat_F, hred_sat_F, hequiv⟩

end

/-! ## Section 3: Flagship Theorem 3 — Necessity of `C1`, `C2`, `C3` & `LTL+X` Sharpness + Witnesses -/

/-! ### 3(a): Necessity of `C3` (The Ignoring Problem) -/

/-- 2-state ignoring-problem transition system (`ignoreC3TS`):
state `0` (`label = false`) has an invisible self-loop `0` and a visible transition `1` to state
`1` (`label = true`); state `1` also has the invisible self-loop `0`. Actions `0` and `1` are
completely independent! -/
def ignoreC3TS : DetLTS (Fin 2) (Fin 2) Unit where
  init := 0
  enabled
    | 0 => {0, 1}
    | 1 => {0}
  exec s a := if a = 0 then s else 1
  label s _ := decide (s = 1)

/-- Ample selector for `ignoreC3TS` that picks only the invisible loop `{0}` at both states,
satisfying `C0`, `C1`, and `C2` while violating `C3` (creating an unexpanded cycle at state `0`). -/
def ignoreC3Ample : AmpleFn ignoreC3TS where
  ample _ := {0}
  subset s := by
    fin_cases s <;> decide

/-- **Sharpness Theorem 3(a) — Necessity of `C3` (Ignoring Problem):**
`ignoreC3Ample` satisfies `CondC0`, `CondC1`, and `CondC2`, violates `CondC3`, and breaks both
`LTL₋ₓ` model checking (`TS_red ⊨ G ¬p` while `¬ (TS ⊨ G ¬p)`) and `L`-observable reachability. -/
theorem peled93_c3_necessary_ignoring_counterexample :
    CondC0 ignoreC3Ample ∧ CondC1 ignoreC3Ample ∧ CondC2 ignoreC3Ample ∧
    ¬ CondC3 ignoreC3Ample ∧
    ignoreC3Ample.reducedTS.Satisfies (LTLx.always (.not (.ap ()))) ∧
    ¬ ignoreC3TS.Satisfies (LTLx.always (.not (.ap ()))) := by
  have hc0 : CondC0 ignoreC3Ample := by
    intro s; fin_cases s <;> decide
  have hind01 : Indep ignoreC3TS 0 1 :=
    { ne := by decide
      en_left := fun s h0 h1 => by fin_cases s <;> simp_all [ignoreC3TS]
      en_right := fun s h0 h1 => by fin_cases s <;> simp_all [ignoreC3TS]
      comm := fun s _ _ => by fin_cases s <;> decide }
  have hc1 : CondC1 ignoreC3Ample := by
    intro s _ β _ _ _ hβnot α hα
    simp only [ignoreC3Ample, Finset.mem_singleton] at hα hβnot
    subst hα
    fin_cases β
    · exact (hβnot rfl).elim
    · exact hind01
  have hc2 : CondC2 ignoreC3Ample := by
    intro s _ α hα t _
    simp only [ignoreC3Ample, Finset.mem_singleton] at hα
    subst hα
    rfl
  have hnc3 : ¬ CondC3 ignoreC3Ample := by
    intro hc3
    obtain ⟨i, hi, hexp⟩ := hc3 0 [0] (List.cons_ne_nil _ _) (by simp [AmpleFn.reducedTS, ignoreC3Ample]) rfl
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have : ({0} : Finset (Fin 2)) = {0, 1} := hexp
    exact absurd this (by decide)
  have hred_sat : ignoreC3Ample.reducedTS.Satisfies (LTLx.always (.not (.ap ()))) := by
    intro π h0
    have hall0 : ∀ k, π.state k = 0 := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
          rcases π.step k with ⟨α, hα, hst⟩ | ⟨_, hst⟩
          · simp only [AmpleFn.reducedTS, ignoreC3Ample, Finset.mem_singleton] at hα
            subst hα
            simpa [AmpleFn.reducedTS, ignoreC3TS, ih] using hst
          · exact hst.trans ih
    rw [LTLx.sat_always]
    intro d
    simp [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, hall0 d,
      AmpleFn.reducedTS, ignoreC3TS]
  have hfull_unsat : ¬ ignoreC3TS.Satisfies (LTLx.always (.not (.ap ()))) := by
    intro hsat
    let π : DetLTS.MaximalPath ignoreC3TS :=
      { state := fun i => if i = 0 then 0 else 1
        step := fun i => by
          cases i with
          | zero => left; exact ⟨1, by decide, rfl⟩
          | succ _ => left; exact ⟨0, by simp [ignoreC3TS], rfl⟩ }
    have h1 := (LTLx.sat_always _ _).mp (hsat π rfl) 1
    simp [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, π, ignoreC3TS] at h1
  exact ⟨hc0, hc1, hc2, hnc3, hred_sat, hfull_unsat⟩

/-! ### 3(b): Necessity of `C2` (4-State Visible-Action Diamond) -/

/-- 4-state concurrent diamond (`diamondC2TS`) on `Bool × Bool`:
action `0` sets the first coordinate (`p₀`) to `true`, action `1` sets the second coordinate (`p₁`)
to `true`. Both actions are independent and BOTH are visible (`label (x, y) 0 = x`,
`label (x, y) 1 = y`). -/
def diamondC2TS : DetLTS (Bool × Bool) (Fin 2) (Fin 2) where
  init := (false, false)
  enabled s :=
    (if s.1 = false then {0} else ∅) ∪ (if s.2 = false then {1} else ∅)
  exec s a := if a = 0 then (true, s.2) else (s.1, true)
  label s p := if p = 0 then s.1 else s.2

/-- Ample selector for `diamondC2TS` choosing `{0}` at `(false, false)` and fully expanding all
other states: satisfies `C0`, `C1`, and `C3`, but violates `C2` because action `0` is visible! -/
def diamondC2Ample : AmpleFn diamondC2TS where
  ample
    | (false, false) => {0}
    | s => diamondC2TS.enabled s
  subset s := by
    rcases s with ⟨x, y⟩
    cases x <;> cases y <;> decide

/-- **Sharpness Theorem 3(b) — Necessity of `C2` (4-State Diamond):**
`diamondC2Ample` satisfies `CondC0`, `CondC1`, and `CondC3`, violates `CondC2`, and breaks
`LTL₋ₓ` equivalence on `φ := G (p₁ → p₀)`: `TS_red ⊨ G (p₁ → p₀)` while `¬ (TS ⊨ G (p₁ → p₀))`. -/
theorem peled93_c2_necessary_diamond_counterexample :
    CondC0 diamondC2Ample ∧ CondC1 diamondC2Ample ∧ CondC3 diamondC2Ample ∧
    ¬ CondC2 diamondC2Ample ∧
    diamondC2Ample.reducedTS.Satisfies (LTLx.always (LTLx.imp (.ap 1) (.ap 0))) ∧
    ¬ diamondC2TS.Satisfies (LTLx.always (LTLx.imp (.ap 1) (.ap 0))) := by
  have hc0 : CondC0 diamondC2Ample := by
    rintro ⟨x, y⟩; cases x <;> cases y <;> decide
  have hind01 : Indep diamondC2TS 0 1 :=
    { ne := by decide
      en_left := fun ⟨x, y⟩ h0 h1 => by cases x <;> cases y <;> simp_all [diamondC2TS]
      en_right := fun ⟨x, y⟩ h0 h1 => by cases x <;> cases y <;> simp_all [diamondC2TS]
      comm := fun ⟨x, y⟩ _ _ => by cases x <;> cases y <;> decide }
  have hc1 : CondC1 diamondC2Ample := by
    rintro ⟨x, y⟩ w β hw havoid hβen hβnot α hα
    cases x <;> cases y
    · simp only [diamondC2Ample, Finset.mem_singleton] at hα hβnot
      subst hα
      fin_cases β
      · exact (hβnot rfl).elim
      · exact hind01
    · exfalso
      cases w with
      | nil => exact hβnot hβen
      | cons a w' => exact havoid a (List.mem_cons_self ..) hw.1
    · exfalso
      cases w with
      | nil => exact hβnot hβen
      | cons a w' => exact havoid a (List.mem_cons_self ..) hw.1
    · simp [diamondC2Ample, diamondC2TS] at hα
  have hc3 : CondC3 diamondC2Ample :=
    condC3_of_strict_increasing_rank (fun s : Bool × Bool => (if s.1 then 1 else 0) + (if s.2 then 1 else 0))
      fun ⟨x, y⟩ a ha => by
        cases x <;> cases y <;> fin_cases a <;> simp_all [diamondC2Ample, diamondC2TS]
  have hnc2 : ¬ CondC2 diamondC2Ample := by
    intro hc2
    have hsub : diamondC2Ample.ample (false, false) ⊂ diamondC2TS.enabled (false, false) := by decide
    have hinv := hc2 (false, false) hsub 0 (by decide) (false, false) (by decide)
    have h0 := congrFun hinv 0
    simp [diamondC2TS] at h0
  have hred_sat : diamondC2Ample.reducedTS.Satisfies (LTLx.always (LTLx.imp (.ap 1) (.ap 0))) := by
    intro π h0
    have hinv : ∀ k, (π.state k).2 = true → (π.state k).1 = true := by
      intro k
      induction k with
      | zero =>
          rw [h0]
          simp [AmpleFn.reducedTS, diamondC2TS]
      | succ k ih =>
          rcases π.step k with ⟨α, hα, hst⟩ | ⟨_, hst⟩
          · rw [hst]
            rcases hsk : π.state k with ⟨x, y⟩
            rw [hsk] at hα ih
            cases x <;> cases y <;> fin_cases α <;>
              simp_all [AmpleFn.reducedTS, diamondC2Ample, diamondC2TS]
          · rw [hst]; exact ih
    rw [LTLx.sat_always]
    intro d
    simp only [LTLx.sat_imp, LTLx.Sat, LTLx.traceShift, Nat.add_zero,
      DetLTS.MaximalPath.labelTrace, AmpleFn.reducedTS, diamondC2TS]
    simpa using hinv d
  have hfull_unsat : ¬ diamondC2TS.Satisfies (LTLx.always (LTLx.imp (.ap 1) (.ap 0))) := by
    intro hsat
    let π : DetLTS.MaximalPath diamondC2TS :=
      { state
          | 0 => (false, false)
          | 1 => (false, true)
          | _ + 2 => (true, true)
        step
          | 0 => Or.inl ⟨1, by decide, rfl⟩
          | 1 => Or.inl ⟨0, by decide, rfl⟩
          | _ + 2 => Or.inr ⟨by simp [diamondC2TS], rfl⟩ }
    have h1 := (LTLx.sat_always _ _).mp (hsat π rfl) 1
    simp [LTLx.sat_imp, LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, π, diamondC2TS] at h1
  exact ⟨hc0, hc1, hc3, hnc2, hred_sat, hfull_unsat⟩

/-! ### 3(c): Necessity of `C1` (Dependent Action Violation) -/

/-- 3-state dependent-action witness (`depC1TS`): at state `0`, invisible action `0` moves to
deadlock `1` (`label = false`) and disables visible action `1` which moves to deadlock `2`
(`label = true`). -/
def depC1TS : DetLTS (Fin 3) (Fin 2) Unit where
  init := 0
  enabled
    | 0 => {0, 1}
    | 1 => ∅
    | 2 => ∅
  exec s a := if s = 0 then (if a = 0 then 1 else 2) else s
  label s _ := decide (s = 2)

/-- Ample selector for `depC1TS` picking `{0}` at state `0`: satisfies `C0`, `C2`, `C3` while
violating `C1` (ignoring dependent action `1`). -/
def depC1Ample : AmpleFn depC1TS where
  ample
    | 0 => {0}
    | 1 => ∅
    | 2 => ∅
  subset s := by fin_cases s <;> decide

/-- **Sharpness Theorem 3(c) — Necessity of `C1`:**
`depC1Ample` satisfies `CondC0`, `CondC2`, and `CondC3`, violates `CondC1`, and misses both the
`LTL₋ₓ` violation `G ¬p` and the reachable deadlock state `2`. -/
theorem peled93_c1_necessary_counterexample :
    CondC0 depC1Ample ∧ CondC2 depC1Ample ∧ CondC3 depC1Ample ∧
    ¬ CondC1 depC1Ample ∧
    depC1Ample.reducedTS.Satisfies (LTLx.always (.not (.ap ()))) ∧
    ¬ depC1TS.Satisfies (LTLx.always (.not (.ap ()))) := by
  have hc0 : CondC0 depC1Ample := by intro s; fin_cases s <;> decide
  have hc2 : CondC2 depC1Ample := by
    intro s _ α hα t ht
    fin_cases s <;> fin_cases α <;> fin_cases t <;> simp_all [depC1Ample, depC1TS]
  have hc3 : CondC3 depC1Ample :=
    condC3_of_strict_increasing_rank (fun s : Fin 3 => s.val) fun s α hα => by
      fin_cases s <;> fin_cases α <;> simp_all [depC1Ample, depC1TS]
  have hnc1 : ¬ CondC1 depC1Ample := by
    intro hc1
    have hind := hc1 0 [] 1 trivial (by simp) (by decide) (by decide) 0 (by decide)
    have h1 := hind.en_left 0 (by decide) (by decide)
    simp [depC1TS] at h1
  have hred_sat : depC1Ample.reducedTS.Satisfies (LTLx.always (.not (.ap ()))) := by
    intro π h0
    have hne2 : ∀ k, π.state k ≠ 2 := by
      intro k
      induction k with
      | zero => rw [h0]; decide
      | succ k ih =>
          rcases π.step k with ⟨α, hα, hst⟩ | ⟨_, hst⟩
          · rw [hst]
            generalize hsk : π.state k = s at hα ih ⊢
            fin_cases s <;> fin_cases α <;>
              simp_all [AmpleFn.reducedTS, depC1Ample, depC1TS]
          · rw [hst]; exact ih
    rw [LTLx.sat_always]
    intro d
    simp [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, AmpleFn.reducedTS, depC1TS,
      hne2 d]
  have hfull_unsat : ¬ depC1TS.Satisfies (LTLx.always (.not (.ap ()))) := by
    intro hsat
    let π : DetLTS.MaximalPath depC1TS :=
      { state
          | 0 => 0
          | _ + 1 => 2
        step
          | 0 => Or.inl ⟨1, by decide, rfl⟩
          | _ + 1 => Or.inr ⟨by simp [depC1TS], rfl⟩ }
    have h1 := (LTLx.sat_always _ _).mp (hsat π rfl) 1
    simp [LTLx.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, π, depC1TS] at h1
  exact ⟨hc0, hc2, hc3, hnc1, hred_sat, hfull_unsat⟩

/-! ### 3(d): Necessity of Next-Free `LTL₋ₓ` (Adding `X` Breaks Stuttering Invariance & POR) -/

/-- Full LTL with the Next-time operator `X` (`LTLwithX`), extending `LTLx`. -/
inductive LTLwithX (AP : Type) where
  -- Atomic proposition `p`.
  | ap (p : AP)
  -- Negation `¬ φ`.
  | not (φ : LTLwithX AP)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : LTLwithX AP)
  -- Next-time operator `X φ`.
  | next (φ : LTLwithX AP)
  -- Strong until `φ U ψ`.
  | until (φ ψ : LTLwithX AP)
  deriving DecidableEq

/-- Trace satisfaction for `LTLwithX` (including `X φ` shifted by 1 step). -/
def LTLwithX.Sat {AP : Type} (σ : ℕ → AP → Bool) : LTLwithX AP → Prop
  | .ap p => σ 0 p = true
  | .not φ => ¬ LTLwithX.Sat σ φ
  | .and φ ψ => LTLwithX.Sat σ φ ∧ LTLwithX.Sat σ ψ
  | .next φ => LTLwithX.Sat (LTLx.traceShift σ 1) φ
  | .until φ ψ =>
      ∃ d : ℕ, LTLwithX.Sat (LTLx.traceShift σ d) ψ ∧
        ∀ m : ℕ, m < d → LTLwithX.Sat (LTLx.traceShift σ m) φ

/-- Universal `LTLwithX` satisfaction on a `DetLTS`. -/
def SatisfiesWithX {S Act AP : Type} (ts : DetLTS S Act AP) (φ : LTLwithX AP) : Prop :=
  ∀ π : DetLTS.MaximalPath ts, π.state 0 = ts.init → LTLwithX.Sat π.labelTrace φ

/-- Valid 2-process diamond (`diamondValidTS`) where action `0` is invisible (`x` unobserved) and
action `1` is visible (`y` observed): satisfies ALL FOUR Peled conditions `C0 + C1 + C2 + C3`, yet
breaks `LTL+X` model checking! -/
def diamondValidTS : DetLTS (Bool × Bool) (Fin 2) Unit where
  init := (false, false)
  enabled s :=
    (if s.1 = false then {0} else ∅) ∪ (if s.2 = false then {1} else ∅)
  exec s a := if a = 0 then (true, s.2) else (s.1, true)
  label s _ := s.2

/-- Valid Peled ample-set selector for `diamondValidTS`: selects `{0}` at `(false, false)` and
fully expands all other states. -/
def diamondValidAmple : AmpleFn diamondValidTS where
  ample
    | (false, false) => {0}
    | s => diamondValidTS.enabled s
  subset s := by rcases s with ⟨x, y⟩; cases x <;> cases y <;> decide

/-- `diamondValidAmple` satisfies all four Peled conditions `C0 + C1 + C2 + C3`. -/
theorem diamondValidAmple_peled_conditions :
    PeledAmpleConditions diamondValidAmple where
  c0 := by rintro ⟨x, y⟩; cases x <;> cases y <;> decide
  c1 := by
    have hind01 : Indep diamondValidTS 0 1 :=
      { ne := by decide
        en_left := fun ⟨x, y⟩ h0 h1 => by cases x <;> cases y <;> simp_all [diamondValidTS]
        en_right := fun ⟨x, y⟩ h0 h1 => by cases x <;> cases y <;> simp_all [diamondValidTS]
        comm := fun ⟨x, y⟩ _ _ => by cases x <;> cases y <;> decide }
    rintro ⟨x, y⟩ w β hw havoid hβen hβnot α hα
    cases x <;> cases y
    · simp only [diamondValidAmple, Finset.mem_singleton] at hα hβnot
      subst hα
      fin_cases β
      · exact (hβnot rfl).elim
      · exact hind01
    · exfalso; cases w with
      | nil => exact hβnot hβen
      | cons a w' => exact havoid a (List.mem_cons_self ..) hw.1
    · exfalso; cases w with
      | nil => exact hβnot hβen
      | cons a w' => exact havoid a (List.mem_cons_self ..) hw.1
    · simp [diamondValidAmple, diamondValidTS] at hα
  c2 := by
    rintro ⟨x, y⟩ hsub α hα ⟨u, v⟩ _
    cases x <;> cases y
    · simp only [diamondValidAmple, Finset.mem_singleton] at hα
      subst hα; rfl
    · exact absurd hsub (by decide)
    · exact absurd hsub (by decide)
    · exact absurd hsub (by decide)
  c3 := condC3_of_strict_increasing_rank
    (fun s : Bool × Bool => (if s.1 then 1 else 0) + (if s.2 then 1 else 0))
    fun ⟨x, y⟩ a ha => by
      cases x <;> cases y <;> fin_cases a <;> simp_all [diamondValidAmple, diamondValidTS]

/-- **Sharpness Theorem 3(d) — Adding `X` (Next-Time) Breaks Stuttering Invariance & POR:**
1. Two concrete stuttering-equivalent traces `σ = [false, true, true, ...]` and
   `τ = [false, false, true, true, ...]` disagree on `X (ap ())`.
2. Even on the valid `C0 + C1 + C2 + C3` 2-process diamond `diamondValidTS`, the reduced system
   satisfies `¬ X (ap ())` while the full system does NOT! -/
theorem peled93_next_breaks_stutter_and_por :
    (∃ σ τ : ℕ → Unit → Bool,
      StutterEquiv σ τ ∧ LTLwithX.Sat σ (.next (.ap ())) ∧ ¬ LTLwithX.Sat τ (.next (.ap ()))) ∧
    PeledAmpleConditions diamondValidAmple ∧
    SatisfiesWithX diamondValidAmple.reducedTS (.not (.next (.ap ()))) ∧
    ¬ SatisfiesWithX diamondValidTS (.not (.next (.ap ()))) := by
  let σ : ℕ → Unit → Bool := fun i _ => decide (1 ≤ i)
  let τ : ℕ → Unit → Bool := fun i _ => decide (2 ≤ i)
  have hst : StutterEquiv σ τ := by
    have hdup : τ (0 + 1) = τ 0 := by funext _; rfl
    have hdel := stutterEquiv_delete_dup τ 0 hdup
    have heq : (fun j => if j ≤ 0 then τ j else τ (j + 1)) = σ := by
      funext j u
      cases j with
      | zero => rfl
      | succ j => simp [σ, τ]
    rw [heq] at hdel
    exact stutterEquiv_symm hdel
  have hσX : LTLwithX.Sat σ (.next (.ap ())) := rfl
  have hτX : ¬ LTLwithX.Sat τ (.next (.ap ())) := by
    simp [LTLwithX.Sat, LTLx.traceShift, τ]
  have hredX : SatisfiesWithX diamondValidAmple.reducedTS (.not (.next (.ap ()))) := by
    intro π h0
    rcases π.step 0 with ⟨α, hα, hst1⟩ | ⟨hd, _⟩
    · rw [h0] at hα hst1
      simp only [AmpleFn.reducedTS, diamondValidAmple, diamondValidTS, Finset.mem_singleton] at hα
      subst hα
      simp [LTLwithX.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, hst1,
        AmpleFn.reducedTS, diamondValidTS]
    · rw [h0] at hd
      simp [AmpleFn.reducedTS, diamondValidAmple, diamondValidTS] at hd
  have hfullX : ¬ SatisfiesWithX diamondValidTS (.not (.next (.ap ()))) := by
    intro hsat
    let π : DetLTS.MaximalPath diamondValidTS :=
      { state
          | 0 => (false, false)
          | 1 => (false, true)
          | _ + 2 => (true, true)
        step
          | 0 => Or.inl ⟨1, by decide, rfl⟩
          | 1 => Or.inl ⟨0, by decide, rfl⟩
          | _ + 2 => Or.inr ⟨by simp [diamondValidTS], rfl⟩ }
    have h := hsat π rfl
    simp [LTLwithX.Sat, LTLx.traceShift, DetLTS.MaximalPath.labelTrace, π, diamondValidTS] at h
  exact ⟨⟨σ, τ, hst, hσX, hτX⟩, diamondValidAmple_peled_conditions, hredX, hfullX⟩

/-! ### 3(e): Concrete Computable `rfl` / `decide` Reachability & Model-Checking Witnesses -/

/-- Computable `k`-step BFS reachable state `Finset` for any finite `DetLTS`. -/
def reachStepFinset {S Act AP : Type} [DecidableEq S] (ts : DetLTS S Act AP) (cur : Finset S) :
    Finset S :=
  cur ∪ cur.biUnion fun s => (ts.enabled s).image (ts.exec s)

/-- Iterated `k`-step computable reachable state set from `ts.init`. -/
def reachUpTo {S Act AP : Type} [DecidableEq S] (ts : DetLTS S Act AP) : ℕ → Finset S
  | 0 => {ts.init}
  | k + 1 => reachStepFinset ts (reachUpTo ts k)

/-- **Concrete `decide` Witness 1 (2-Process Valid Diamond):**
Full `diamondValidTS` reaches `4` states while `diamondValidAmple.reducedTS` reaches only `3`
states (and both agree on all `LTL₋ₓ` formulas). -/
theorem witness_diamond_4_vs_3 :
    (reachUpTo diamondValidTS 2).card = 4 ∧
    (reachUpTo diamondValidAmple.reducedTS 2).card = 3 := by
  decide

section
open Classical

/-- **Concrete `decide` Witness 2 (`n = 4` Pure Local System: `16` vs. `5` states):**
Verified both computationally via `reachUpTo` (`decide`) and symbolically via Flagship Theorem 2A. -/
theorem witness_n4_16_vs_5 :
    (Finset.univ.filter fun s => (indepLocalTS 4).Reachable (indepLocalTS 4).init s).card = 16 ∧
    (Finset.univ.filter fun s =>
      (indepLocalAmple 4).reducedTS.Reachable (indepLocalTS 4).init s).card = 5 ∧
    (reachUpTo (indepLocalTS 4) 4).card = 16 ∧
    (reachUpTo (indepLocalAmple 4).reducedTS 4).card = 5 := by
  have ⟨h1, h2, _, _⟩ := peled93_exp_vs_linear_local_witness 4
  exact ⟨h1, h2, by decide, by decide⟩

end

/-- **Concrete `decide` Witness 3 (`n = 4` with Observable Sync: `17` vs. `6` states):**
`16` full local states + `1` synced state (`17`) vs. `5` reduced local states + `1` synced state
(`6`), with `F synced` satisfied identically in both systems. -/
theorem witness_n4_sync_17_vs_6 :
    (reachUpTo (indepSyncTS 4) 5).card = 17 ∧
    (reachUpTo (indepSyncAmple 4).reducedTS 5).card = 6 ∧
    (indepSyncTS 4).Satisfies (LTLx.eventually (.ap ())) ∧
    (indepSyncAmple 4).reducedTS.Satisfies (LTLx.eventually (.ap ())) := by
  have ⟨_, _, _, hf, hr, _⟩ := peled93_exp_vs_linear_sync_witness 4
  exact ⟨by decide, by decide, hf, hr⟩

/-- **Concrete `rfl` Finite Stuttering Trace Witness:**
Collapsing consecutive identical labels along a 2-process diamond execution (`[false, false, true]`
vs. `[false, true]`) yields the exact same compressed finite trace `[false, true]`. -/
theorem witness_diamond_fin_stutter_rfl :
    compressFin [false, false, true] = compressFin [false, true] ∧
    compressFin [false, false, false, false, false, true] = [false, true] :=
  ⟨rfl, rfl⟩

end PNP.Peled93StutterEquivSoundnessTheorem
