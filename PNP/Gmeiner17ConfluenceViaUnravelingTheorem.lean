/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gmeiner17AlmostUEagerSoundnessCore

/-!
# Gmeiner (2017): Innermost Reordering, Confluence via Unraveling, and Example 23

Zero-Mathlib (`ml = 0`) formalization of Sections 4.2 and 5 of Karl Gmeiner, *"Confluence of
Conditional Term Rewrite Systems via Transformations"*, *WPTE 2016 / EPTCS* Vol. 235 (2017),
pp. 32–45 (`doi:10.4204/EPTCS.235.3`, `arXiv:1701.00638v1`), over
`PNP.Gmeiner17AlmostUEagerSoundnessCore` and `PNP.Huet80AbstractRewritingCore`.

1. **Innermost-to-Almost-`U`-Eager Reordering (`Lemma 12`, `Lemma 13`, `Theorem 14`):**
   Full commutation proof handling duplicating, non-left-linear, and nested-`U` derivations via
   deepest `U`-term selection.
2. **Innermost Normalization, Repaired `Proposition 16`, `Lemma 17`, and `Theorem 18`:**
   Existence of innermost normalizing derivations in terminating/convergent `U_seq(R)`, repaired
   completeness (`tb R v' = v`), and soundness for normalizing derivations.
3. **Soundness for Joinability and Confluence (`Def. 19`, `Lemmas 20–21`, `Theorem 22`):**
   For every right-stable DCTRS `R`, convergence of `U_seq(R)` implies confluence, Church-Rosser,
   and unique normal forms (`UN` / `UNR`) of `R`.
4. **End-to-End Confluence Instantiation on Example 23 (Gmeiner 2017, p. 43):**
   Formalizes the 13-rule right-stable DCTRS `ex23CTRS`, proves `IsDCTRS`, `IsRightStable`,
   termination via linear measure (`Noetherian (UStep ex23CTRS)`), local confluence
   (`WCR (UStep ex23CTRS)`), convergence via Newman's Lemma, and `Confluent (CStep ex23CTRS)`
   via `Theorem 22` (the companion unsoundness refutation lives in `PNP.Gmeiner17CTRSConfluenceAtlas`).
-/

namespace PNP.Gmeiner17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Innermost-to-Almost-`U`-Eager Reordering (`Lemma 12`, `Lemma 13`, `Theorem 14`) -/

/-- An innermost step `s` cannot lie strictly above, nor collapse at, a `U`-term `s.dst|_q` that
contains a reducible subterm at `pNext ≥ q`. -/
theorem innermost_not_above_reducible_uTerm {Sym : Type} {R : CTRS Sym} (hDCTRS : IsDCTRS R)
    {s : UStepRec R} (hinn : s.isInnermost) {q pNext : Pos} {uq uRed vRed : Term (USym Sym)}
    (hq : s.dst.subterm? q = some uq) (huq : uq.isUTerm) (hqp : Pos.Prefix q pNext)
    (hred : s.dst.subterm? pNext = some uRed) (hstep : UStep R uRed vRed) :
    ¬ Pos.StrictPrefix s.pos q ∧ (q = s.pos → s.rhs.isUTerm) := by
  have hnot_in_subst : ∀ {p₁ p₂ : Pos} {x : Nat},
      s.rhs.subterm? p₁ = some (.var x) → (s.subst x).subterm? p₂ = some uq → False := fun {p₁ p₂ x} hp₁ hp₂ => by
    have hx := inUseq_vars_subset hDCTRS s.rule_mem x (Term.mem_vars_of_subterm?_var hp₁)
    rcases Term.exists_pos_of_mem_vars hx with ⟨p₀, hp₀⟩
    cases p₀ with
    | nil =>
      simp only [Term.subterm?, Option.some.injEq] at hp₀
      have := inUseq_lhs_not_var hDCTRS s.rule_mem; rw [hp₀] at this; simp [Term.isVar] at this
    | cons idx p₀' =>
      rcases hqp with ⟨t, ht⟩
      exact hinn idx p₀' (s.subst x) (Term.subterm?_subst s.subst hp₀) _ (uStep_replace_ctx
        (by rw [Term.subterm?_append, hp₂]; have := hred; rw [ht, Term.subterm?_append, hq] at this; exact this) hstep)
  constructor
  · rintro ⟨k, r, hr⟩
    have hsubR : (s.rhs.subst s.subst).subterm? (k :: r) = some uq := by
      rw [hr, s.dst_eq, Term.subterm?_append, Term.subterm?_replace_same _ s.sub_eq] at hq; exact hq
    rcases Term.subterm?_subst_decompose s.subst s.rhs hsubR with ⟨t, ht, hnv, rfl⟩ | ⟨p₁, p₂, _, _, hp₁, hp₂⟩
    · have hnu := inUseq_rhs_no_strict_uTerm s.rule_mem ht
      cases t with
      | var _ => simp [Term.isVar] at hnv
      | app f _ => rw [Term.subst_app] at huq; cases f with | orig _ => exact huq | usym _ _ => exact hnu trivial
    · exact hnot_in_subst hp₁ hp₂
  · intro hqeq; subst hqeq; rw [s.dst_eq, Term.subterm?_replace_same _ s.sub_eq] at hq
    cases hrhs : s.rhs with
    | app f _ =>
      rw [hrhs, Term.subst_app] at hq; cases hq; cases f with | orig _ => exact huq | usym _ _ => exact trivial
    | var x =>
      rw [hrhs, Term.subst] at hq
      exact False.elim (hnot_in_subst (p₁ := []) (p₂ := []) (by rw [hrhs]; rfl) hq)

/-- Given any `U`-term above `p` in `u`, finds a deepest `U`-term `u|_q` with `q ≤ p`. -/
theorem exists_deepest_uTerm_prefix {Sym : Type} {u : Term (USym Sym)} {p : Pos}
    (hex : ∃ q uq, Pos.Prefix q p ∧ u.subterm? q = some uq ∧ uq.isUTerm) :
    ∃ q uq, Pos.Prefix q p ∧ u.subterm? q = some uq ∧ uq.isUTerm ∧
      ∀ q' uq', Pos.StrictPrefix q q' → Pos.Prefix q' p → u.subterm? q' = some uq' → ¬ uq'.isUTerm := by
  suffices ∀ (rem : Nat) (q : Pos) (uq : Term (USym Sym)),
      p.length - q.length ≤ rem → Pos.Prefix q p → u.subterm? q = some uq → uq.isUTerm →
      ∃ qMax uMax, Pos.Prefix qMax p ∧ u.subterm? qMax = some uMax ∧ uMax.isUTerm ∧
        ∀ q' uq', Pos.StrictPrefix qMax q' → Pos.Prefix q' p → u.subterm? q' = some uq' → ¬ uq'.isUTerm by
    rcases hex with ⟨q, uq, hpre, hq, huq⟩; exact this (p.length - q.length) q uq (Nat.le_refl _) hpre hq huq
  intro rem; induction rem with
  | zero =>
    intro q uq hrem hpre hq huq
    refine ⟨q, uq, hpre, hq, huq, fun _ _ hst hpre' _ _ => ?_⟩
    rcases hst with ⟨_, _, rfl⟩; rcases hpre' with ⟨_, rfl⟩; simp at hrem
  | succ rem' ih =>
    intro q uq hrem hpre hq huq
    by_cases hext : ∃ q' uq', Pos.StrictPrefix q q' ∧ Pos.Prefix q' p ∧ u.subterm? q' = some uq' ∧ uq'.isUTerm
    · rcases hext with ⟨q', uq', hst, hpre', hq', huq'⟩
      have hlt : q.length < q'.length := by rcases hst with ⟨_, _, rfl⟩; simp
      have hle : q'.length ≤ p.length := by rcases hpre' with ⟨_, rfl⟩; simp
      exact ih q' uq' (by omega) hpre' hq' huq'
    · exact ⟨q, uq, hpre, hq, huq, fun q' uq' hst hpre' hq' huq' => hext ⟨q', uq', hst, hpre', hq', huq'⟩⟩

/-- Replaces subterm `w` at position `pLast` across a list of steps all parallel to `pLast`. -/
def shiftParallelSteps {Sym : Type} {R : CTRS Sym} (pLast : Pos) (w : Term (USym Sym)) :
    (xs : List (UStepRec R)) → (∀ s ∈ xs, Pos.Parallel s.pos pLast) → List (UStepRec R)
  | [], _ => []
  | s :: rest, hpar =>
    let hp := hpar s (List.mem_cons_self ..)
    ⟨s.src.replace pLast w, s.dst.replace pLast w, s.pos, s.lhs, s.rhs, s.subst, s.rule_mem,
     by rw [Term.subterm?_replace_parallel _ _ (Pos.parallel_symm hp), s.sub_eq],
     by rw [s.dst_eq, Term.replace_comm_parallel _ _ _ hp]⟩ ::
      shiftParallelSteps pLast w rest fun t ht => hpar t (List.mem_cons_of_mem _ ht)

/-- Length of `shiftParallelSteps` equals the input length. -/
theorem shiftParallelSteps_length {Sym : Type} {R : CTRS Sym} (pLast : Pos) (w : Term (USym Sym)) :
    ∀ (xs : List (UStepRec R)) (hpar : ∀ s ∈ xs, Pos.Parallel s.pos pLast),
      (shiftParallelSteps pLast w xs hpar).length = xs.length
  | [], _ => rfl | _ :: rest, hpar => by simp [shiftParallelSteps, shiftParallelSteps_length pLast w rest]

/-- Element lookup in `shiftParallelSteps`. -/
theorem shiftParallelSteps_getElem {Sym : Type} {R : CTRS Sym} (pLast : Pos) (w : Term (USym Sym)) :
    ∀ (xs : List (UStepRec R)) (hpar : ∀ s ∈ xs, Pos.Parallel s.pos pLast) (i : Nat) (hi : i < xs.length),
      let s := (shiftParallelSteps pLast w xs hpar)[i]'(by rw [shiftParallelSteps_length]; exact hi)
      s.src = xs[i].src.replace pLast w ∧ s.dst = xs[i].dst.replace pLast w ∧
      s.pos = xs[i].pos ∧ s.lhs = xs[i].lhs ∧ s.rhs = xs[i].rhs ∧ s.subst = xs[i].subst
  | [], _, _, hi => by simp at hi | _ :: _, _, 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ :: rest, _, i + 1, hi => shiftParallelSteps_getElem pLast w rest _ i (by simp at hi; omega)

/-- `shiftParallelSteps` preserves `IsChain` with `replace pLast w` at both endpoints. -/
theorem shiftParallelSteps_isChain {Sym : Type} {R : CTRS Sym} (pLast : Pos) (w : Term (USym Sym)) :
    ∀ {u v : Term (USym Sym)} {xs : List (UStepRec R)}, IsChain u v xs →
      (hpar : ∀ s ∈ xs, Pos.Parallel s.pos pLast) →
      IsChain (u.replace pLast w) (v.replace pLast w) (shiftParallelSteps pLast w xs hpar)
  | _, _, [], hc, _ => by cases hc; rfl
  | _, _, _ :: _, ⟨hsrc, hrest⟩, _ => ⟨congrArg (·.replace pLast w) hsrc, shiftParallelSteps_isChain pLast w hrest _⟩

/-- `shiftParallelSteps` preserves `IsInnermostDeriv` identically. -/
theorem shiftParallelSteps_innermost {Sym : Type} {R : CTRS Sym} (pLast : Pos) (w : Term (USym Sym)) :
    ∀ {xs : List (UStepRec R)}, IsInnermostDeriv xs → (hpar : ∀ s ∈ xs, Pos.Parallel s.pos pLast) →
      IsInnermostDeriv (shiftParallelSteps pLast w xs hpar)
  | [], _, _ => fun _ hm => absurd hm List.not_mem_nil
  | s :: _, hinn, _ => fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ hinn s (List.mem_cons_self ..))
    (fun h => shiftParallelSteps_innermost pLast w (fun a ha => hinn a (List.mem_cons_of_mem _ ha)) _ t h)

/-- **Lemma 12 (Innermost to Almost-`U`-Eager Reordering, Gmeiner 2017 pp. 39–40):**
In any DCTRS `R`, every innermost derivation `u₀ →*_{U_seq(R)} uₙ` (`u₀` original) can be
reordered into an innermost, strict almost-`U`-eager derivation with identical endpoints. -/
theorem lemma12_innermost_to_almostUEager {Sym : Type} {R : CTRS Sym} (hDCTRS : IsDCTRS R)
    {u₀ : Term (USym Sym)} (horig : u₀.isOrig) :
    ∀ (steps : List (UStepRec R)) {uₙ : Term (USym Sym)},
      IsChain u₀ uₙ steps → IsInnermostDeriv steps →
      ∃ steps' : List (UStepRec R), IsChain u₀ uₙ steps' ∧ IsInnermostDeriv steps' ∧ IsAlmostUEager steps' :=
  list_snoc_ind
    (fun hc _ => ⟨[], hc, fun _ h => absurd h List.not_mem_nil, fun _ h => by simp at h⟩)
    (fun init last ih {_} hc hinn => by
      rcases isChain_append_iff.mp hc with ⟨uMid, hinitC, hsrcLast, hdstLast⟩; cases hdstLast
      have hinnLast : last.isInnermost := hinn last (List.mem_append_right _ (List.mem_cons_self ..))
      rcases ih hinitC (fun s hs => hinn s (List.mem_append_left _ hs)) with ⟨ds, hdsC, hdsInn, hdsEag⟩
      by_cases hU : ∃ q uq, Pos.Prefix q last.pos ∧ uMid.subterm? q = some uq ∧ uq.isUTerm
      · rcases exists_deepest_uTerm_prefix hU with ⟨q, uq, hqp, hqMid, huq, hdeep⟩
        have hfind : ∃ (k : Nat) (hkle : k ≤ ds.length),
            (∀ j (hj : j < ds.length), k ≤ j → Pos.Parallel ds[j].pos q) ∧
            (∀ (hk : 0 < k), ¬ Pos.Parallel (ds[k - 1]'(by omega)).pos q) := by
          suffices ∀ (k : Nat) (_hkle0 : k ≤ ds.length),
              (∀ j (hj : j < ds.length), k ≤ j → Pos.Parallel ds[j].pos q) →
              ∃ (k' : Nat) (hk'le : k' ≤ k), (∀ j (hj : j < ds.length), k' ≤ j → Pos.Parallel ds[j].pos q) ∧
                (∀ (hk' : 0 < k'), ¬ Pos.Parallel (ds[k' - 1]'(by omega)).pos q) from
            this ds.length (Nat.le_refl _) (fun _ hj hk => by omega)
          intro k; induction k with
          | zero => intro _ hall; exact ⟨0, Nat.le_refl 0, hall, fun h => by omega⟩
          | succ k' ihk =>
            intro hle hall; by_cases hparK : Pos.Parallel (ds[k']'(by omega)).pos q
            · rcases ihk (by omega) (fun j hj hkj =>
                if hjeq : j = k' then hjeq ▸ hparK else hall j hj (by omega)) with ⟨k'', hk'', h1, h2⟩
              exact ⟨k'', by omega, h1, h2⟩
            · exact ⟨k' + 1, Nat.le_refl _, hall, fun _ => hparK⟩
        rcases hfind with ⟨k, hkle, hallPar, hnotPar⟩
        have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
          subst hk0
          have heq0 := isChain_subterm?_of_all_parallel hdsC fun s hs => by
            rcases List.getElem_of_mem hs with ⟨j, hj, rfl⟩; exact hallPar j hj (Nat.zero_le j)
          rw [hqMid] at heq0; exact horig q uq heq0 huq
        have hk1lt : k - 1 < ds.length := by omega
        have hdrop_eq_q : (ds[k - 1].dst).subterm? q = uMid.subterm? q := by
          by_cases hkl : k < ds.length
          · have h1 := isChain_subterm?_of_all_parallel (isChain_drop hdsC hkl) fun s hs => by
              rcases List.getElem_of_mem hs with ⟨t, ht, rfl⟩; rw [List.getElem_drop]
              exact hallPar (k + t) (by simp at ht; omega) (Nat.le_add_right k t)
            rw [show ds[k - 1].dst = ds[k].src from by
              simpa [Nat.sub_add_cancel hkpos] using isChain_adj hdsC (i := k - 1) (by omega), h1]
          · have hdst : ds[k - 1].dst = uMid := by
              simpa [show k = ds.length by omega] using isChain_last_dst hdsC (by omega)
            rw [hdst]
        have hdrop_eq_last : (ds[k - 1].dst).subterm? last.pos = uMid.subterm? last.pos := by
          rcases hqp with ⟨r, hr⟩; rw [hr, Term.subterm?_append, hdrop_eq_q, ← Term.subterm?_append]
        have hna := innermost_not_above_reducible_uTerm hDCTRS (hdsInn ds[k - 1] (List.getElem_mem hk1lt))
          (hdrop_eq_q.trans hqMid) huq hqp (hdrop_eq_last.trans (hsrcLast ▸ last.sub_eq))
          ⟨[], last.lhs, last.rhs, last.subst, last.rule_mem, rfl, rfl⟩
        have hq_le_prev : Pos.Prefix q ds[k - 1].pos := by
          rcases Pos.trichotomy q ds[k - 1].pos with h1 | h2 | h3
          · exact h1
          · exact False.elim (hna.1 h2)
          · exact False.elim (hnotPar hkpos (Pos.parallel_symm h3))
        let w := last.rhs.subst last.subst; let uK := ds[k - 1].dst
        let moved : UStepRec R := ⟨uK, uK.replace last.pos w, last.pos, last.lhs, last.rhs, last.subst,
          last.rule_mem, hdrop_eq_last.trans (hsrcLast ▸ last.sub_eq), rfl⟩
        have hparDrop : ∀ s ∈ ds.drop k, Pos.Parallel s.pos last.pos := fun s hs => by
          rcases List.getElem_of_mem hs with ⟨t, ht, rfl⟩; rw [List.getElem_drop]
          exact Pos.parallel_symm (Pos.parallel_of_prefix_left (Pos.parallel_symm
            (hallPar (k + t) (by simp at ht; omega) (Nat.le_add_right k t))) hqp)
        let suf := shiftParallelSteps last.pos w (ds.drop k) hparDrop
        have hprefDrop : IsChain u₀ uK (ds.take k) ∧ IsChain uK uMid (ds.drop k) := by
          by_cases hkl : k < ds.length
          · have hadj : ds[k - 1].dst = ds[k].src := by
              simpa [Nat.sub_add_cancel hkpos] using isChain_adj hdsC (i := k - 1) (by omega)
            have htc := isChain_take hdsC hkl; have hdc := isChain_drop hdsC hkl
            rw [← hadj] at htc hdc; exact ⟨htc, hdc⟩
          · have hkeq : k = ds.length := by omega
            have hdst : uK = uMid := by simpa [uK, hkeq] using isChain_last_dst hdsC (by omega)
            rw [hkeq, List.take_length, List.drop_length, hdst]; exact ⟨hdsC, rfl⟩
        have hsufC : IsChain (uK.replace last.pos w) last.dst suf := by
          rw [show last.dst = uMid.replace last.pos w from by rw [last.dst_eq, hsrcLast]]
          exact shiftParallelSteps_isChain last.pos w hprefDrop.2 hparDrop
        let res := ds.take k ++ (moved :: suf)
        have htakeLen : (ds.take k).length = k := by simp [List.length_take, hkle]
        have hsufLen : suf.length = ds.length - k := by simp [suf, shiftParallelSteps_length]
        refine ⟨res, isChain_append hprefDrop.1 ⟨rfl, hsufC⟩, fun s hs => ?_, fun i h1 q' uq' hq' huq' hpre' => ?_⟩
        · rcases List.mem_append.mp hs with h1 | h2
          · exact hdsInn s (List.mem_of_mem_take h1)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hinnLast
            · exact shiftParallelSteps_innermost last.pos w
                (fun a ha => hdsInn a (List.mem_of_mem_drop ha)) hparDrop s h3
        · by_cases hi1 : i + 1 < k
          · have hget1 : res[i + 1] = ds[i + 1]'(by omega) := by
              simp only [res, List.getElem_append_left (by omega : i + 1 < (ds.take k).length), List.getElem_take]
            have hget0 : res[i]'(by omega) = ds[i]'(by omega) := by
              simp only [res, List.getElem_append_left (by omega : i < (ds.take k).length), List.getElem_take]
            rw [hget1] at hq' hpre'; rw [hget0]; exact hdsEag i (by omega) q' uq' hq' huq' hpre'
          · by_cases hi2 : i + 1 = k
            · have hget1 : res[i + 1] = moved := by
                simp only [res, List.getElem_append_right (by omega : (ds.take k).length ≤ i + 1)]; simp [htakeLen, hi2]
              have hget0 : res[i]'(by omega) = ds[k - 1] := by
                simp only [res, List.getElem_append_left (by omega : i < (ds.take k).length), List.getElem_take]
                congr 1; omega
              rw [hget1] at hq' hpre'; rw [hget0]
              have hq'le : Pos.Prefix q' q := by
                rcases Pos.comparable_of_common_ext hpre' hqp with hle | hge
                · exact hle
                · rcases Pos.prefix_iff_eq_or_strict.mp hge with rfl | hst
                  · exact Pos.prefix_refl _
                  · rcases Pos.strictPrefix_implies_prefix hst with ⟨r, rfl⟩
                    exact False.elim (hdeep _ uq' hst hpre'
                      (by rw [Term.subterm?_append, ← hdrop_eq_q, ← Term.subterm?_append]; exact hq') huq')
              exact ⟨Pos.prefix_trans hq'le hq_le_prev,
                fun heq => hna.2 ((Pos.prefix_antisymm hq'le (heq ▸ hq_le_prev)) ▸ heq)⟩
            · have hik : k ≤ i := by omega
              have hilt : i < ds.length := by simp [res, htakeLen, hsufLen] at h1; omega
              have hget1 : res[i + 1] = suf[i - k]'(by omega) := by
                simp only [res, List.getElem_append_right (by simp; omega : (ds.take k).length ≤ i + 1),
                  show i + 1 - (ds.take k).length = (i - k) + 1 by simp; omega]; rfl
              have hsuf1 := shiftParallelSteps_getElem last.pos w (ds.drop k) hparDrop (i - k) (by simp; omega)
              have hdsI : (ds.drop k)[i - k]'(by simp; omega) = ds[i] := by simp [Nat.add_sub_of_le hik]
              rw [hget1] at hq' hpre'
              rw [hsuf1.2.2.1.trans (congrArg UStepRec.pos hdsI)] at hpre'
              rw [hsuf1.1.trans (congrArg (fun x => x.src.replace last.pos w) hdsI)] at hq'
              have hparI : Pos.Parallel ds[i].pos last.pos :=
                Pos.parallel_symm (Pos.parallel_of_prefix_left (Pos.parallel_symm (hallPar i hilt hik)) hqp)
              have hnot_last_le : ¬ Pos.Prefix last.pos q' := fun hle => hparI.2 (Pos.prefix_trans hle hpre')
              have hds_u : ∃ uq0, ds[i].src.subterm? q' = some uq0 ∧ uq0.isUTerm := by
                rcases Pos.trichotomy q' last.pos with hpreL | hstL | hparL
                · rcases Pos.prefix_iff_eq_or_strict.mp hpreL with rfl | ⟨c, r, hr⟩
                  · exact False.elim (hnot_last_le (Pos.prefix_refl _))
                  · rw [hr, Term.subterm?_replace_above] at hq'
                    cases hd : ds[i].src.subterm? q' with
                    | none => rw [hd] at hq'; cases hq'
                    | some uq0 =>
                      rw [hd] at hq'; simp only [Option.map_some, Option.some.injEq] at hq'
                      cases uq0 with
                      | var _ => simp [Term.replace] at hq'; subst hq'; exact False.elim huq'
                      | app f args =>
                        simp only [Term.replace] at hq'; cases hc' : args[c]? with
                        | none => rw [hc'] at hq'; subst hq'; exact ⟨_, rfl, huq'⟩
                        | some _ =>
                          rw [hc'] at hq'; subst hq'
                          cases f with | orig _ => exact False.elim huq' | usym _ _ => exact ⟨_, rfl, trivial⟩
                · exact False.elim (hnot_last_le (Pos.strictPrefix_implies_prefix hstL))
                · rw [Term.subterm?_replace_parallel _ _ (Pos.parallel_symm hparL)] at hq'; exact ⟨uq', hq', huq'⟩
              rcases hds_u with ⟨uq0, hq0, huq0⟩
              have heagI := hdsEag (i - 1) (by omega) q' uq0
                (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hq0) huq0
                (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hpre')
              by_cases hieq : i = k
              · subst hieq
                have hget0 : res[i]'(by omega) = moved := by
                  simp only [res, List.getElem_append_right (by omega : (ds.take i).length ≤ i),
                    show i - (ds.take i).length = 0 by omega]; rfl
                rw [hget0]
                have hq'_lt_last : Pos.StrictPrefix q' last.pos := by
                  rcases Pos.trichotomy q' last.pos with h1 | h2 | h3
                  · rcases Pos.prefix_iff_eq_or_strict.mp h1 with rfl | hst
                    · exact False.elim (hnot_last_le (Pos.prefix_refl _))
                    · exact hst
                  · exact False.elim (hnot_last_le (Pos.strictPrefix_implies_prefix h2))
                  · rcases Pos.comparable_of_common_ext heagI.1 hq_le_prev with hle | hge
                    · exact False.elim (h3.1 (Pos.prefix_trans hle hqp))
                    · exact False.elim ((hallPar i hilt (Nat.le_refl i)).2 (Pos.prefix_trans hge hpre'))
                exact ⟨Pos.strictPrefix_implies_prefix hq'_lt_last,
                  fun heq => False.elim (Pos.not_prefix_of_strictPrefix hq'_lt_last (heq ▸ Pos.prefix_refl _))⟩
              · have hget0 : res[i]'(by omega) = suf[i - 1 - k]'(by omega) := by
                  simp only [res, List.getElem_append_right (by simp; omega : (ds.take k).length ≤ i),
                    show i - (ds.take k).length = (i - 1 - k) + 1 by simp; omega]; rfl
                have hsuf0 := shiftParallelSteps_getElem last.pos w (ds.drop k) hparDrop (i - 1 - k) (by simp; omega)
                have hdsPrev : (ds.drop k)[i - 1 - k]'(by simp; omega) = ds[i - 1]'(by omega) := by
                  simp only [List.getElem_drop]; congr 1; omega
                rw [hget0, hsuf0.2.2.1.trans (congrArg UStepRec.pos hdsPrev),
                    hsuf0.2.2.2.2.1.trans (congrArg UStepRec.rhs hdsPrev)]; exact heagI
      · refine ⟨ds ++ [last], isChain_append hdsC ⟨hsrcLast, rfl⟩, fun s hs => ?_, fun i h1 q' uq' hq' huq' hpre' => ?_⟩
        · rcases List.mem_append.mp hs with h1 | h2
          · exact hdsInn s h1
          · rcases List.mem_singleton.mp h2 with rfl; exact hinnLast
        · by_cases hilt : i + 1 < ds.length
          · rw [List.getElem_append_left hilt] at hq' hpre'
            rw [List.getElem_append_left (by omega : i < ds.length)]; exact hdsEag i hilt q' uq' hq' huq' hpre'
          · have heq : i + 1 = ds.length := by simp at h1; omega
            rw [List.getElem_append_right (by omega)] at hq' hpre'; simp [heq] at hq' hpre'
            exact False.elim (hU ⟨q', uq', hpre', hsrcLast ▸ hq', huq'⟩))

/-- **Lemma 13 (Soundness of Innermost Derivations, Gmeiner 2017 p. 40):**
For any right-stable DCTRS `R`, every innermost derivation `embed u₀ →*_{U_seq(R)} v` satisfies
`u₀ →*_R tb(v)`. -/
theorem lemma13_innermost_sound {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) {u₀ : Term Sym} {v : Term (USym Sym)}
    {steps : List (UStepRec R)} (hc : IsChain (embed u₀) v steps) (hinn : IsInnermostDeriv steps) :
    RedStar (CStep R) u₀ (tb R v) :=
  let ⟨_, hc', _, heag'⟩ := lemma12_innermost_to_almostUEager hDCTRS (isOrig_embed u₀) steps hc hinn
  lemma11_almostUEager_sound hDCTRS hRS hc' heag'

/-- **Theorem 14 (Soundness of `U_seq` for Innermost Derivations, Gmeiner 2017 p. 40):**
For every right-stable DCTRS `R`, `U_seq(R)` is sound for innermost derivations on both mixed
endpoints (`u₀ →*_R tb(v)`) and original endpoints (`u₀ →*_R v₀`). -/
theorem theorem14_innermost_soundness {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) :
    (∀ (u₀ : Term Sym) (v : Term (USym Sym)) (steps : List (UStepRec R)),
      IsChain (embed u₀) v steps → IsInnermostDeriv steps → RedStar (CStep R) u₀ (tb R v)) ∧
    (∀ (u₀ v₀ : Term Sym) (steps : List (UStepRec R)),
      IsChain (embed u₀) (embed v₀) steps → IsInnermostDeriv steps → RedStar (CStep R) u₀ v₀) :=
  ⟨fun _ _ _ hc hinn => lemma13_innermost_sound hDCTRS hRS hc hinn,
   fun _ v₀ _ hc hinn => tb_embed R v₀ ▸ lemma13_innermost_sound hDCTRS hRS hc hinn⟩

/-! ## Section 2: Innermost Normalization, Repaired `Proposition 16`, `Lemma 17`, and `Theorem 18` -/

/-- Every reducible term in `U_seq(R)` (for a DCTRS `R`) admits at least one innermost step. -/
theorem exists_innermost_step_of_reducible {Sym : Type} {R : CTRS Sym} (hDCTRS : IsDCTRS R) :
    ∀ (t : Term (USym Sym)), (∃ t', UStep R t t') → ∃ s : UStepRec R, s.src = t ∧ s.isInnermost := fun t =>
  Term.ind (P := fun u => (∃ u', UStep R u u') → ∃ s : UStepRec R, s.src = u ∧ s.isInnermost)
    (fun x ⟨_, p, l, _, _, hRule, hp, _⟩ => by
      cases p with
      | nil =>
        simp only [Term.subterm?, Option.some.injEq] at hp
        have hnv := inUseq_lhs_not_var hDCTRS hRule
        cases l with | var _ => simp [Term.isVar] at hnv | app _ _ => simp [Term.subst_app] at hp
      | cons _ _ => simp [Term.subterm?] at hp)
    (fun f args ih ⟨u', hstep⟩ => by
      by_cases hchild : ∃ (i : Nat) (hi : i < args.length) (w : Term (USym Sym)), UStep R args[i] w
      · rcases hchild with ⟨i, hi, w, hst⟩
        rcases ih args[i] (List.getElem_mem hi) ⟨w, hst⟩ with ⟨s, hsrc, hinn⟩
        refine ⟨⟨Term.app f args, (Term.app f args).replace (i :: s.pos) (s.rhs.subst s.subst), i :: s.pos,
          s.lhs, s.rhs, s.subst, s.rule_mem, ?_, rfl⟩, rfl, hinn⟩
        simp only [Term.subterm?, List.getElem?_eq_getElem hi]; rw [← hsrc]; exact s.sub_eq
      · rcases hstep with ⟨p, l, r, σ, hRule, hp, hv⟩
        cases p with
        | cons i p' =>
          simp only [Term.subterm?] at hp
          cases hi : args[i]? with
          | none => rw [hi] at hp; cases hp
          | some ai =>
            simp only [hi] at hp; have hlt := lt_of_getElem?_eq_some hi
            have heq : args[i] = ai := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hi)
            exact False.elim (hchild ⟨i, hlt, ai.replace p' (r.subst σ), heq.symm ▸ ⟨p', l, r, σ, hRule, hp, rfl⟩⟩)
        | nil =>
          simp only [Term.subterm?, Option.some.injEq] at hp
          refine ⟨⟨Term.app f args, u', [], l, r, σ, hRule, by simp [Term.subterm?, hp], hv⟩, rfl, ?_⟩
          intro i p' sub hsub w hw; rw [← hp] at hsub; simp only [Term.subterm?] at hsub
          cases hi : args[i]? with
          | none => rw [hi] at hsub; cases hsub
          | some ai =>
            simp only [hi] at hsub; have hlt := lt_of_getElem?_eq_some hi
            have heq : args[i] = ai := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hi)
            exact hchild ⟨i, hlt, ai.replace p' w, heq.symm ▸ uStep_replace_ctx hsub hw⟩) t

/-- In a terminating (`Noetherian`) `U_seq(R)`, every term admits an innermost normalizing chain. -/
theorem noetherian_exists_innermost_nf {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hSN : Noetherian (UStep R)) (u : Term (USym Sym)) :
    ∃ (v : Term (USym Sym)) (steps : List (UStepRec R)),
      IsChain u v steps ∧ IsInnermostDeriv steps ∧ IsNormalForm (UStep R) v := by
  refine WellFounded.induction
    (C := fun a => ∃ v steps, IsChain a v steps ∧ IsInnermostDeriv steps ∧ IsNormalForm (UStep R) v) hSN u ?_
  intro a ih; by_cases hred : ∃ b, UStep R a b
  · rcases exists_innermost_step_of_reducible hDCTRS a hred with ⟨s, hsrc, hinn⟩
    rcases ih s.dst (hsrc ▸ s.toUStep) with ⟨v, rest, hchain, hrest, hnf⟩
    exact ⟨v, s :: rest, ⟨hsrc, hchain⟩,
      fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ hinn) (fun h => hrest t h), hnf⟩
  · exact ⟨a, [], rfl, fun _ h => absurd h List.not_mem_nil, fun b hb => hred ⟨b, hb⟩⟩

/-- In a convergent `U_seq(R)`, any reduction to a normal form can be realized by an innermost chain. -/
theorem convergent_exists_innermost_to_nf {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hConv : Convergent (UStep R)) {u v : Term (USym Sym)}
    (hRed : RedStar (UStep R) u v) (hnf : IsNormalForm (UStep R) v) :
    ∃ steps : List (UStepRec R), IsChain u v steps ∧ IsInnermostDeriv steps := by
  rcases noetherian_exists_innermost_nf hDCTRS hConv.1 u with ⟨v', steps, hc, hinn, hnf'⟩
  have heq : v' = v := un_implies_unr (confluent_implies_un hConv.2) u v' v ⟨isChain_toRedStar hc, hnf'⟩ ⟨hRed, hnf⟩
  exact ⟨steps, heq ▸ hc, hinn⟩

/-- A normal form reduces via `RedStar` only to itself. -/
theorem redStar_eq_of_isNormalForm {α : Type} {R : ARS α} {u v : α}
    (hnf : IsNormalForm R u) (h : RedStar R u v) : u = v := by
  rcases h.cases_head with rfl | ⟨w, huw, _⟩
  · rfl
  · exact False.elim (hnf w huw)

/-- **Repaired Proposition 16 (Innermost Completeness up to `tb`, Gmeiner 2017 p. 41):**
For a right-stable DCTRS `R` with convergent `U_seq(R)`, whenever `u →*_R v` and `v` is an
`R`-normal form, there exists a `U_seq(R)`-normal form `v'` reachable from `embed u` via an
innermost derivation with `tb R v' = v` (whereas `v'` itself need not equal `embed v` when
failed conditional rules leave irreducible `U`-terms). -/
theorem prop16_innermost_completeness {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) (hConv : Convergent (UStep R))
    {u v : Term Sym} (hRed : RedStar (CStep R) u v) (hnf : IsNormalForm (CStep R) v) :
    ∃ (v' : Term (USym Sym)) (steps : List (UStepRec R)),
      IsChain (embed u) v' steps ∧ IsInnermostDeriv steps ∧ IsNormalForm (UStep R) v' ∧ tb R v' = v := by
  rcases noetherian_exists_innermost_nf hDCTRS hConv.1 (embed v) with ⟨v', sv, hcv, hinnv, hnfv'⟩
  have htb : tb R v' = v := (redStar_eq_of_isNormalForm hnf (lemma13_innermost_sound hDCTRS hRS hcv hinnv)).symm
  have htot : RedStar (UStep R) (embed u) v' :=
    RedStar.trans (lemma6_completeness_star hRed) (isChain_toRedStar hcv)
  rcases convergent_exists_innermost_to_nf hDCTRS hConv htot hnfv' with ⟨steps, hc, hinn⟩
  exact ⟨v', steps, hc, hinn, hnfv', htb⟩

/-- **Lemma 17 (Soundness of Normalizing Derivations, Gmeiner 2017 p. 41):**
For a right-stable DCTRS `R` with convergent `U_seq(R)`, every normalizing derivation
`embed u →*_{U_seq(R)} v` (`v` a `U_seq(R)`-normal form) satisfies `u →*_R tb(v)`. -/
theorem lemma17_normalizing_sound {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) (hConv : Convergent (UStep R))
    {u : Term Sym} {v : Term (USym Sym)}
    (hRed : RedStar (UStep R) (embed u) v) (hnf : IsNormalForm (UStep R) v) :
    RedStar (CStep R) u (tb R v) :=
  let ⟨_, hc, hinn⟩ := convergent_exists_innermost_to_nf hDCTRS hConv hRed hnf
  lemma13_innermost_sound hDCTRS hRS hc hinn

/-- **Theorem 18 (Soundness for Normalizing Derivations, Gmeiner 2017 p. 41):**
For every right-stable DCTRS `R` with convergent `U_seq(R)`, `U_seq(R)` is sound for normalizing
derivations on both mixed (`u →*_R tb(v)`) and original (`u →*_R v₀`) endpoints. -/
theorem theorem18_soundness_normalizing {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) (hConv : Convergent (UStep R)) :
    (∀ (u : Term Sym) (v : Term (USym Sym)),
      RedStar (UStep R) (embed u) v → IsNormalForm (UStep R) v → RedStar (CStep R) u (tb R v)) ∧
    (∀ (u v₀ : Term Sym),
      RedStar (UStep R) (embed u) (embed v₀) → IsNormalForm (UStep R) (embed v₀) → RedStar (CStep R) u v₀) :=
  ⟨fun _ _ h hnf => lemma17_normalizing_sound hDCTRS hRS hConv h hnf,
   fun _ v₀ h hnf => tb_embed R v₀ ▸ lemma17_normalizing_sound hDCTRS hRS hConv h hnf⟩

/-! ## Section 3: Soundness for Joinability and Confluence (`Def. 19`, `Lemmas 20–21`, `Theorem 22`) -/

/-- **Definition 19 (Soundness for Joinability, Gmeiner 2017 p. 42):**
`U_seq(R)` is sound for joinability iff whenever two original terms are joinable in `U_seq(R)`,
they are joinable in `R`. -/
def SoundForJoinability {Sym : Type} (R : CTRS Sym) : Prop :=
  ∀ u v : Term Sym, Joinable (UStep R) (embed u) (embed v) → Joinable (CStep R) u v

/-- **Lemma 20 (Confluence from Soundness for Joinability, Gmeiner 2017 p. 42):**
If `U_seq(R)` is sound for joinability and confluent, then `R` is confluent. -/
theorem lemma20_confluence_of_soundForJoinability {Sym : Type} {R : CTRS Sym}
    (hSJ : SoundForJoinability R) (hConfU : Confluent (UStep R)) :
    Confluent (CStep R) := fun s t₁ t₂ h₁ h₂ =>
  hSJ t₁ t₂ (hConfU (embed s) (embed t₁) (embed t₂)
    (lemma6_completeness_star h₁) (lemma6_completeness_star h₂))

/-- **Repaired Lemma 21 (Soundness for Joinability of Convergent Unravelings, Gmeiner 2017 p. 42):**
For a right-stable DCTRS `R` with convergent `U_seq(R)`, `embed u ↓_{U_seq(R)} embed v` implies
`u ↓_R v` (joined at `tb R w'` for the unique `U_seq(R)`-normal form `w'` of their common reduct). -/
theorem lemma21_soundForJoinability {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) (hConv : Convergent (UStep R)) :
    SoundForJoinability R := fun u v ⟨w, huw, hvw⟩ => by
  rcases noetherian_exists_innermost_nf hDCTRS hConv.1 w with ⟨w', _, hcw, _, hnfw'⟩
  have hww' := isChain_toRedStar hcw
  exact ⟨tb R w',
    lemma17_normalizing_sound hDCTRS hRS hConv (RedStar.trans huw hww') hnfw',
    lemma17_normalizing_sound hDCTRS hRS hConv (RedStar.trans hvw hww') hnfw'⟩

/-- **Theorem 22 (Soundness for Confluence of Right-Stable DCTRSs, Gmeiner 2017 p. 43):**
If `R` is a right-stable DCTRS whose sequential unraveling `U_seq(R)` is convergent (terminating
and confluent), then `R` is confluent. -/
theorem theorem22_soundness_for_confluence {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) (hConv : Convergent (UStep R)) :
    Confluent (CStep R) :=
  lemma20_confluence_of_soundForJoinability (lemma21_soundForJoinability hDCTRS hRS hConv) hConv.2

/-- Corollary of Theorem 22 via Huet (1980): a right-stable DCTRS with convergent `U_seq(R)`
satisfies the Church-Rosser property (`CR`), `UN`, and `UNR`. -/
theorem theorem22_churchRosser_and_un {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) (hConv : Convergent (UStep R)) :
    CR (CStep R) ∧ UN (CStep R) ∧ UNR (CStep R) :=
  have hConf := theorem22_soundness_for_confluence hDCTRS hRS hConv
  ⟨cr_iff_confluent.mpr hConf, confluent_implies_un hConf, un_implies_unr (confluent_implies_un hConf)⟩

/-! ## Section 4: End-to-End Instantiation on Example 23 (Gmeiner 2017, p. 43) -/

/-- Parallel one-step diamond for `UStep R`: any two steps at parallel positions close in one step. -/
theorem uStep_diamond_parallel {Sym : Type} {R : CTRS Sym} {u v₁ v₂ : Term (USym Sym)}
    {p₁ p₂ : Pos} {l₁ r₁ l₂ r₂ : Term (USym Sym)} {σ₁ σ₂ : Nat → Term (USym Sym)}
    (hR₁ : InUseq R l₁ r₁) (hsub₁ : u.subterm? p₁ = some (l₁.subst σ₁))
    (hv₁ : v₁ = u.replace p₁ (r₁.subst σ₁))
    (hR₂ : InUseq R l₂ r₂) (hsub₂ : u.subterm? p₂ = some (l₂.subst σ₂))
    (hv₂ : v₂ = u.replace p₂ (r₂.subst σ₂)) (hpar : Pos.Parallel p₁ p₂) :
    Joinable (UStep R) v₁ v₂ := by
  refine ⟨v₁.replace p₂ (r₂.subst σ₂), RedStar.single ⟨p₂, l₂, r₂, σ₂, hR₂, ?_, rfl⟩,
    RedStar.single ⟨p₁, l₁, r₁, σ₁, hR₁, ?_, ?_⟩⟩
  · rw [hv₁, Term.subterm?_replace_parallel _ _ hpar, hsub₂]
  · rw [hv₂, Term.subterm?_replace_parallel _ _ (Pos.parallel_symm hpar), hsub₁]
  · rw [hv₁, hv₂, Term.replace_comm_parallel _ _ _ hpar]

/-- Context lifting of `RedStar (UStep R)` inside a term at position `p`. -/
theorem uStep_redStar_ctx {Sym : Type} {R : CTRS Sym} {p : Pos} :
    ∀ {u v : Term (USym Sym)}, RedStar (UStep R) u v →
      ∀ (t : Term (USym Sym)), t.subterm? p = some u → RedStar (UStep R) t (t.replace p v) := by
  intro u v h; induction h with
  | refl => intro t ht; rw [Term.replace_self ht]; exact RedStar.refl _
  | @tail y z _ hyz ih =>
    intro t ht
    have h1 := ih t ht
    have hsub : (t.replace p y).subterm? p = some y := Term.subterm?_replace_same _ ht
    have hstep := uStep_replace_ctx hsub hyz
    rw [Term.replace_replace_same _ _ ht] at hstep
    exact RedStar.tail h1 hstep

/-- Context lifting of `Joinable (UStep R)` inside a term at position `p`. -/
theorem uStep_joinable_ctx {Sym : Type} {R : CTRS Sym} {p : Pos} {t u v₁ v₂ : Term (USym Sym)}
    (ht : t.subterm? p = some u) (hj : Joinable (UStep R) v₁ v₂) :
    Joinable (UStep R) (t.replace p v₁) (t.replace p v₂) := by
  rcases hj with ⟨w, h₁, h₂⟩
  have hsub₁ : (t.replace p v₁).subterm? p = some v₁ := Term.subterm?_replace_same _ ht
  have hsub₂ : (t.replace p v₂).subterm? p = some v₂ := Term.subterm?_replace_same _ ht
  exact ⟨t.replace p w,
    Term.replace_replace_same _ w ht ▸ uStep_redStar_ctx h₁ (t.replace p v₁) hsub₁,
    Term.replace_replace_same _ w ht ▸ uStep_redStar_ctx h₂ (t.replace p v₂) hsub₂⟩

/-- Signature for Example 23 (Gmeiner 2017, p. 43). -/
inductive Ex23Sym : Type
  | a | b | c | d | e | k | l | s | t | f | g | h | pair
  deriving DecidableEq

/-- Helper constructor for constants in `Term Ex23Sym`. -/
abbrev ex23C (sym : Ex23Sym) : Term Ex23Sym := .app sym []
/-- Helper constructor for unary terms in `Term Ex23Sym`. -/
abbrev ex23U (sym : Ex23Sym) (x : Term Ex23Sym) : Term Ex23Sym := .app sym [x]
/-- Helper constructor for binary terms in `Term Ex23Sym`. -/
abbrev ex23B (sym : Ex23Sym) (x y : Term Ex23Sym) : Term Ex23Sym := .app sym [x, y]

/-- The 13-rule right-stable DCTRS of Example 23 (Gmeiner 2017, p. 43). -/
def ex23CTRS : CTRS Ex23Sym :=
  [ ⟨ex23C .a, ex23C .c, []⟩,
    ⟨ex23C .a, ex23C .d, []⟩,
    ⟨ex23C .b, ex23C .c, []⟩,
    ⟨ex23C .b, ex23C .d, []⟩,
    ⟨ex23C .c, ex23C .e, []⟩,
    ⟨ex23C .d, ex23C .e, []⟩,
    ⟨ex23C .k, ex23C .e, []⟩,
    ⟨ex23C .l, ex23C .e, []⟩,
    ⟨ex23U .s (ex23C .c), ex23U .t (ex23C .k), []⟩,
    ⟨ex23U .s (ex23C .c), ex23U .t (ex23C .l), []⟩,
    ⟨ex23U .s (ex23C .e), ex23U .t (ex23C .e), []⟩,
    ⟨ex23B .g (.var 0) (.var 0), ex23B .h (.var 0) (.var 0), []⟩,
    ⟨ex23U .f (.var 0), ex23B .pair (.var 0) (.var 1), [(ex23U .s (.var 0), ex23U .t (.var 1))]⟩ ]

/-- `ex23CTRS` is a valid deterministic CTRS (`IsDCTRS`). -/
theorem ex23_isDCTRS : IsDCTRS ex23CTRS := by
  intro α hα
  simp only [ex23CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  · exact ⟨by decide, fun _ _ _ h => by simp at h,
      fun x hx => by simp [Term.vars, Term.varsList, CRule.varList, dedup] at hx ⊢; exact hx⟩
  · exact ⟨by decide,
      fun j sj tj h => by cases j with
        | zero =>
          simp at h; rcases h with ⟨rfl, rfl⟩; intro x hx
          simpa [Term.vars, Term.varsList, CRule.varList, dedup] using hx
        | succ _ => simp at h,
      fun x hx => by
        simp [Term.vars, Term.varsList, CRule.varList, dedup] at hx ⊢
        rcases hx with rfl | rfl <;> simp⟩

/-- `ex23CTRS` is right-stable (`IsRightStable`). -/
theorem ex23_isRightStable : IsRightStable ex23CTRS := by
  intro α hα
  simp only [ex23CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro j sj tj hCj
  any_goals simp at hCj
  cases j with
  | succ _ => simp at hCj
  | zero =>
    simp at hCj; rcases hCj with ⟨rfl, rfl⟩
    refine ⟨Or.inl ⟨NoDup.cons (by simp [Term.varsList]) NoDup.nil, ?_⟩, ?_⟩
    · intro p sym args hsub; cases p with
      | nil =>
        simp only [Term.subterm?, Option.some.injEq] at hsub
        injection hsub with hsym _; subst hsym
        rintro ⟨β, hβ, _, hEq⟩
        simp only [ex23CTRS, List.mem_cons, List.not_mem_nil, or_false] at hβ
        rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases hEq
      | cons i p' =>
        cases i with
        | zero => cases p' with
          | nil => simp [Term.subterm?] at hsub
          | cons _ _ => simp [Term.subterm?] at hsub
        | succ _ => simp [Term.subterm?] at hsub
    · intro x hx; simp [Term.vars, Term.varsList, CRule.varList, dedup] at hx ⊢; omega

mutual
  /-- Strictly monotone linear termination measure `μ` for `U_seq(ex23CTRS)`. -/
  def ex23Weight : Term (USym Ex23Sym) → Nat
    | .var _ => 1
    | .app (.orig .e) args => 1 + ex23WeightList args
    | .app (.orig .c) args => 2 + ex23WeightList args
    | .app (.orig .d) args => 2 + ex23WeightList args
    | .app (.orig .k) args => 2 + ex23WeightList args
    | .app (.orig .l) args => 2 + ex23WeightList args
    | .app (.orig .a) args => 3 + ex23WeightList args
    | .app (.orig .b) args => 3 + ex23WeightList args
    | .app (.orig .t) args => 1 + ex23WeightList args
    | .app (.orig .s) args => 5 + ex23WeightList args
    | .app (.orig .h) args => 1 + ex23WeightList args
    | .app (.orig .g) args => 2 + ex23WeightList args
    | .app (.orig .pair) args => 1 + ex23WeightList args
    | .app (.usym _ _) args => 1 + ex23WeightList args
    | .app (.orig .f) args => 7 + 2 * ex23WeightList args

  /-- Sum of `ex23Weight` over an argument list. -/
  def ex23WeightList : List (Term (USym Ex23Sym)) → Nat
    | [] => 0
    | x :: xs => ex23Weight x + ex23WeightList xs
end

/-- Replacing a list element by a strictly lighter term strictly decreases `ex23WeightList`. -/
theorem ex23WeightList_set_lt {args : List (Term (USym Ex23Sym))} {i : Nat} {a v : Term (USym Ex23Sym)}
    (hi : args[i]? = some a) (hlt : ex23Weight v < ex23Weight a) :
    ex23WeightList (args.set i v) < ex23WeightList args := by
  induction args generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp at hi; subst hi; simp only [List.set_cons_zero, ex23WeightList]; omega
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi; simp only [List.set_cons_succ, ex23WeightList]
      have := ih hi; omega

/-- Every `InUseq ex23CTRS` rule strictly decreases `ex23Weight` under any substitution. -/
theorem ex23Weight_rule_lt {l r : Term (USym Ex23Sym)} (hRule : InUseq ex23CTRS l r)
    (σ : Nat → Term (USym Ex23Sym)) : ex23Weight (r.subst σ) < ex23Weight (l.subst σ) := by
  cases hRule with
  | @orig rIdx α hR hEmpty =>
    match rIdx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp [ex23CTRS] at hR; subst hR
      simp [embed, Term.mapSym_app, Term.subst_app, ex23Weight, ex23WeightList]
    | 11 =>
      simp [ex23CTRS] at hR; subst hR
      simp [embed, Term.mapSym, Term.mapSymList, Term.subst, Term.substList, ex23Weight, ex23WeightList]
    | 12 => simp [ex23CTRS] at hR; subst hR; simp at hEmpty
    | rIdx + 13 => simp [ex23CTRS] at hR
  | @intro rIdx α s₀ t₀ hR hC =>
    match rIdx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp [ex23CTRS] at hR; subst hR; simp at hC
    | 12 =>
      simp [ex23CTRS] at hR; subst hR; simp at hC; rcases hC with ⟨rfl, rfl⟩
      simp [CRule.varList, dedup, Term.vars, Term.varsList, embed, Term.mapSym, Term.mapSymList,
        Term.subst, Term.substList, ex23Weight, ex23WeightList]; omega
    | rIdx + 13 => simp [ex23CTRS] at hR
  | @switch rIdx i α _ _ _ _ hR _ hCn =>
    match rIdx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [ex23CTRS] at hR; subst hR; simp at hCn
    | rIdx + 13 => simp [ex23CTRS] at hR
  | @elim rIdx i α si ti hR hCi hLast =>
    match rIdx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp [ex23CTRS] at hR; subst hR; simp at hCi
    | 12 =>
      simp [ex23CTRS] at hR; subst hR
      cases i with
      | succ _ => simp at hCi
      | zero =>
        simp at hCi; rcases hCi with ⟨rfl, rfl⟩
        simp [CRule.varList, dedup, Term.vars, Term.varsList, embed, Term.mapSym, Term.mapSymList,
          Term.subst, Term.substList, ex23Weight, ex23WeightList]; omega
    | rIdx + 13 => simp [ex23CTRS] at hR

/-- `ex23Weight` strictly decreases on every `UStep ex23CTRS` step. -/
theorem ex23Weight_step_lt {u v : Term (USym Ex23Sym)} (h : UStep ex23CTRS u v) :
    ex23Weight v < ex23Weight u := by
  rcases h with ⟨p, l, r, σ, hRule, hp, rfl⟩
  induction p generalizing u with
  | nil => simp [Term.subterm?] at hp; subst hp; exact ex23Weight_rule_lt hRule σ
  | cons i p' ih =>
    cases u with
    | var _ => simp [Term.subterm?] at hp
    | app f args =>
      simp only [Term.subterm?] at hp
      cases hi : args[i]? with
      | none => rw [hi] at hp; cases hp
      | some ai =>
        rw [hi] at hp; have hlt := ex23WeightList_set_lt hi (ih hp)
        simp only [Term.replace, hi]
        cases f with
        | usym _ _ => simp only [ex23Weight]; omega
        | orig sym => cases sym <;> (simp only [ex23Weight]; omega)

/-- `U_seq(ex23CTRS)` is terminating (`Noetherian`). -/
theorem ex23_noetherian : Noetherian (UStep ex23CTRS) :=
  noetherian_of_measure ex23Weight fun _ _ h => ex23Weight_step_lt h

/-- Helper constructor for constants in `Term (USym Ex23Sym)`. -/
abbrev ex23UC (sym : Ex23Sym) : Term (USym Ex23Sym) := .app (.orig sym) []
/-- Unary helper constructor for `Term (USym Ex23Sym)`. -/
abbrev ex23UU (sym : Ex23Sym) (x : Term (USym Ex23Sym)) : Term (USym Ex23Sym) := .app (.orig sym) [x]
/-- Binary helper constructor for `Term (USym Ex23Sym)`. -/
abbrev ex23UB (sym : Ex23Sym) (x y : Term (USym Ex23Sym)) : Term (USym Ex23Sym) := .app (.orig sym) [x, y]
/-- `U_1` helper constructor for rule 12 of `ex23CTRS`. -/
abbrev ex23U1 (w x : Term (USym Ex23Sym)) : Term (USym Ex23Sym) := .app (.usym 12 0) [w, x]

/-- Explicit inductive classification of the 14 root steps of `U_seq(ex23CTRS)`. -/
inductive Ex23RootStep : Term (USym Ex23Sym) → Term (USym Ex23Sym) → Prop
  | ac : Ex23RootStep (ex23UC .a) (ex23UC .c)
  | ad : Ex23RootStep (ex23UC .a) (ex23UC .d)
  | bc : Ex23RootStep (ex23UC .b) (ex23UC .c)
  | bd : Ex23RootStep (ex23UC .b) (ex23UC .d)
  | ce : Ex23RootStep (ex23UC .c) (ex23UC .e)
  | de : Ex23RootStep (ex23UC .d) (ex23UC .e)
  | ke : Ex23RootStep (ex23UC .k) (ex23UC .e)
  | le : Ex23RootStep (ex23UC .l) (ex23UC .e)
  | sck : Ex23RootStep (ex23UU .s (ex23UC .c)) (ex23UU .t (ex23UC .k))
  | scl : Ex23RootStep (ex23UU .s (ex23UC .c)) (ex23UU .t (ex23UC .l))
  | see : Ex23RootStep (ex23UU .s (ex23UC .e)) (ex23UU .t (ex23UC .e))
  | gh (x : Term (USym Ex23Sym)) : Ex23RootStep (ex23UB .g x x) (ex23UB .h x x)
  | fintro (x : Term (USym Ex23Sym)) : Ex23RootStep (ex23UU .f x) (ex23U1 (ex23UU .s x) x)
  | elim (x y : Term (USym Ex23Sym)) : Ex23RootStep (ex23U1 (ex23UU .t y) x) (ex23UB .pair x y)

/-- Every `InUseq ex23CTRS` rule instance matches one of the 14 `Ex23RootStep` constructors. -/
theorem ex23_inUseq_to_rootStep {l r u : Term (USym Ex23Sym)} {σ : Nat → Term (USym Ex23Sym)}
    (hRule : InUseq ex23CTRS l r) (hu : u = l.subst σ) : Ex23RootStep u (r.subst σ) := by
  subst hu; cases hRule with
  | @orig rIdx α hR hEmpty =>
    match rIdx with
    | 0 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.ac
    | 1 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.ad
    | 2 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.bc
    | 3 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.bd
    | 4 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.ce
    | 5 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.de
    | 6 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.ke
    | 7 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.le
    | 8 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.sck
    | 9 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.scl
    | 10 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.see
    | 11 => simp [ex23CTRS] at hR; subst hR; exact Ex23RootStep.gh (σ 0)
    | 12 => simp [ex23CTRS] at hR; subst hR; simp at hEmpty
    | rIdx + 13 => simp [ex23CTRS] at hR
  | @intro rIdx α s₀ t₀ hR hC =>
    match rIdx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp [ex23CTRS] at hR; subst hR; simp at hC
    | 12 =>
      simp [ex23CTRS] at hR; subst hR; simp at hC; rcases hC with ⟨rfl, rfl⟩
      exact Ex23RootStep.fintro (σ 0)
    | rIdx + 13 => simp [ex23CTRS] at hR
  | @switch rIdx _ _ _ _ _ _ hR _ hCn =>
    match rIdx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => simp [ex23CTRS] at hR; subst hR; simp at hCn
    | rIdx + 13 => simp [ex23CTRS] at hR
  | @elim rIdx i α _ _ hR hCi _ =>
    match rIdx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp [ex23CTRS] at hR; subst hR; simp at hCi
    | 12 =>
      simp [ex23CTRS] at hR; subst hR
      cases i with
      | succ _ => simp at hCi
      | zero => simp at hCi; rcases hCi with ⟨rfl, rfl⟩; exact Ex23RootStep.elim (σ 0) (σ 1)
    | rIdx + 13 => simp [ex23CTRS] at hR

/-- Direct one-step `c → e` in `UStep ex23CTRS`. -/
theorem ex23_uStep_c_e : UStep ex23CTRS (ex23UC .c) (ex23UC .e) :=
  ⟨[], _, _, Term.var, InUseq.orig (rIdx := 4) rfl rfl, rfl, rfl⟩
/-- Direct one-step `d → e` in `UStep ex23CTRS`. -/
theorem ex23_uStep_d_e : UStep ex23CTRS (ex23UC .d) (ex23UC .e) :=
  ⟨[], _, _, Term.var, InUseq.orig (rIdx := 5) rfl rfl, rfl, rfl⟩
/-- Direct one-step `k → e` in `UStep ex23CTRS`. -/
theorem ex23_uStep_k_e : UStep ex23CTRS (ex23UC .k) (ex23UC .e) :=
  ⟨[], _, _, Term.var, InUseq.orig (rIdx := 6) rfl rfl, rfl, rfl⟩
/-- Direct one-step `l → e` in `UStep ex23CTRS`. -/
theorem ex23_uStep_l_e : UStep ex23CTRS (ex23UC .l) (ex23UC .e) :=
  ⟨[], _, _, Term.var, InUseq.orig (rIdx := 7) rfl rfl, rfl, rfl⟩
/-- Direct one-step `s(e) → t(e)` in `UStep ex23CTRS`. -/
theorem ex23_uStep_se_te : UStep ex23CTRS (ex23UU .s (ex23UC .e)) (ex23UU .t (ex23UC .e)) :=
  ⟨[], _, _, Term.var, InUseq.orig (rIdx := 10) rfl rfl, rfl, rfl⟩
/-- Direct one-step `g(x, x) → h(x, x)` in `UStep ex23CTRS`. -/
theorem ex23_uStep_g_h (x : Term (USym Ex23Sym)) : UStep ex23CTRS (ex23UB .g x x) (ex23UB .h x x) :=
  ⟨[], _, _, fun _ => x, InUseq.orig (rIdx := 11) rfl rfl, rfl, rfl⟩
/-- Direct one-step `f(x) → U_1(s(x), x)` in `UStep ex23CTRS`. -/
theorem ex23_uStep_f_intro (x : Term (USym Ex23Sym)) : UStep ex23CTRS (ex23UU .f x) (ex23U1 (ex23UU .s x) x) :=
  ⟨[], _, _, fun _ => x, InUseq.intro (rIdx := 12) rfl rfl, rfl, rfl⟩
/-- Direct one-step `U_1(t(y), x) → pair(x, y)` in `UStep ex23CTRS`. -/
theorem ex23_uStep_elim (x y : Term (USym Ex23Sym)) : UStep ex23CTRS (ex23U1 (ex23UU .t y) x) (ex23UB .pair x y) :=
  ⟨[], _, _, fun n => if n = 0 then x else y, InUseq.elim (rIdx := 12) (i := 0) rfl rfl rfl, rfl, rfl⟩

/-- Every `UStep ex23CTRS` out of `c` lands at `e`. -/
theorem ex23_uStep_from_c {w : Term (USym Ex23Sym)} (h : UStep ex23CTRS (ex23UC .c) w) : w = ex23UC .e := by
  rcases h with ⟨p, l, r, σ, hRule, hp, rfl⟩
  cases p with
  | cons _ _ => simp [Term.subterm?] at hp
  | nil =>
    simp [Term.subterm?] at hp; have hst := ex23_inUseq_to_rootStep hRule hp
    generalize hv : r.subst σ = v at hst ⊢; cases hst; rfl

/-- `e` is a normal form in `U_seq(ex23CTRS)`. -/
theorem ex23_uStep_from_e_false {w : Term (USym Ex23Sym)} (h : UStep ex23CTRS (ex23UC .e) w) : False := by
  rcases h with ⟨p, l, r, σ, hRule, hp, _⟩
  cases p with
  | cons _ _ => simp [Term.subterm?] at hp
  | nil =>
    simp [Term.subterm?] at hp; have hst := ex23_inUseq_to_rootStep hRule hp
    generalize hv : r.subst σ = v at hst; cases hst

/-- Any `UStep ex23CTRS` out of `t(y)` must reduce `y`. -/
theorem ex23_uStep_from_t {y w : Term (USym Ex23Sym)} (h : UStep ex23CTRS (ex23UU .t y) w) :
    ∃ y', UStep ex23CTRS y y' ∧ w = ex23UU .t y' := by
  rcases h with ⟨p, l, r, σ, hRule, hp, rfl⟩
  cases p with
  | nil =>
    simp [Term.subterm?] at hp; have hst := ex23_inUseq_to_rootStep hRule hp
    generalize hv : r.subst σ = v at hst; cases hst
  | cons i p' =>
    cases i with
    | succ _ => simp [Term.subterm?] at hp
    | zero =>
      simp only [Term.subterm?, List.getElem?_cons_zero] at hp
      exact ⟨y.replace p' (r.subst σ), ⟨p', l, r, σ, hRule, hp, rfl⟩, rfl⟩

/-- Root-vs-root critical-pair joinability for `UStep ex23CTRS`. -/
theorem ex23_wcr_root_root {u l₁ r₁ l₂ r₂ : Term (USym Ex23Sym)} {σ₁ σ₂ : Nat → Term (USym Ex23Sym)}
    (hR₁ : InUseq ex23CTRS l₁ r₁) (hu₁ : u = l₁.subst σ₁)
    (hR₂ : InUseq ex23CTRS l₂ r₂) (hu₂ : u = l₂.subst σ₂) :
    Joinable (UStep ex23CTRS) (r₁.subst σ₁) (r₂.subst σ₂) := by
  have h1 := ex23_inUseq_to_rootStep hR₁ hu₁
  have h2 := ex23_inUseq_to_rootStep hR₂ hu₂
  generalize hv₁ : r₁.subst σ₁ = v₁ at h1 ⊢
  generalize hv₂ : r₂.subst σ₂ = v₂ at h2 ⊢
  cases h1 <;> cases h2
  all_goals first
    | exact ⟨_, RedStar.refl _, RedStar.refl _⟩
    | exact ⟨ex23UC .e, RedStar.single ex23_uStep_c_e, RedStar.single ex23_uStep_d_e⟩
    | exact ⟨ex23UC .e, RedStar.single ex23_uStep_d_e, RedStar.single ex23_uStep_c_e⟩
    | exact ⟨ex23UU .t (ex23UC .e),
        RedStar.single (uStep_replace_ctx (p := [0]) rfl ex23_uStep_k_e),
        RedStar.single (uStep_replace_ctx (p := [0]) rfl ex23_uStep_l_e)⟩
    | exact ⟨ex23UU .t (ex23UC .e),
        RedStar.single (uStep_replace_ctx (p := [0]) rfl ex23_uStep_l_e),
        RedStar.single (uStep_replace_ctx (p := [0]) rfl ex23_uStep_k_e)⟩

/-- Root-vs-strict-below peak joinability for `UStep ex23CTRS`. -/
theorem ex23_wcr_root_below {u l₁ r₁ l₂ r₂ : Term (USym Ex23Sym)} {σ₁ σ₂ : Nat → Term (USym Ex23Sym)}
    {k : Nat} {r : Pos}
    (hR₁ : InUseq ex23CTRS l₁ r₁) (hu₁ : u = l₁.subst σ₁)
    (hR₂ : InUseq ex23CTRS l₂ r₂) (hsub₂ : u.subterm? (k :: r) = some (l₂.subst σ₂)) :
    Joinable (UStep ex23CTRS) (r₁.subst σ₁) (u.replace (k :: r) (r₂.subst σ₂)) := by
  have h1 := ex23_inUseq_to_rootStep hR₁ hu₁
  generalize hv₁ : r₁.subst σ₁ = v₁ at h1 ⊢
  cases h1 with
  | ac | ad | bc | bd | ce | de | ke | le => simp [Term.subterm?] at hsub₂
  | sck =>
    cases k with
    | succ _ => simp [Term.subterm?] at hsub₂
    | zero =>
      simp only [Term.subterm?, List.getElem?_cons_zero] at hsub₂
      have hc : (ex23UC .c).replace r (r₂.subst σ₂) = ex23UC .e :=
        ex23_uStep_from_c ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩
      simp only [Term.replace, List.getElem?_cons_zero, List.set_cons_zero, hc]
      exact ⟨ex23UU .t (ex23UC .e), RedStar.single (uStep_replace_ctx (p := [0]) rfl ex23_uStep_k_e),
        RedStar.single ex23_uStep_se_te⟩
  | scl =>
    cases k with
    | succ _ => simp [Term.subterm?] at hsub₂
    | zero =>
      simp only [Term.subterm?, List.getElem?_cons_zero] at hsub₂
      have hc : (ex23UC .c).replace r (r₂.subst σ₂) = ex23UC .e :=
        ex23_uStep_from_c ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩
      simp only [Term.replace, List.getElem?_cons_zero, List.set_cons_zero, hc]
      exact ⟨ex23UU .t (ex23UC .e), RedStar.single (uStep_replace_ctx (p := [0]) rfl ex23_uStep_l_e),
        RedStar.single ex23_uStep_se_te⟩
  | see =>
    cases k with
    | succ _ => simp [Term.subterm?] at hsub₂
    | zero =>
      simp only [Term.subterm?, List.getElem?_cons_zero] at hsub₂
      exact False.elim (ex23_uStep_from_e_false ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩)
  | gh x =>
    match k with
    | 0 =>
      simp only [Term.subterm?, List.getElem?_cons_zero] at hsub₂
      let x' := x.replace r (r₂.subst σ₂)
      have hx : UStep ex23CTRS x x' := ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩
      simp only [Term.replace, List.getElem?_cons_zero, List.set_cons_zero]
      exact ⟨ex23UB .h x' x',
        RedStar.head (uStep_replace_ctx (p := [0]) rfl hx) (RedStar.single (uStep_replace_ctx (p := [1]) rfl hx)),
        RedStar.head (uStep_replace_ctx (p := [1]) rfl hx) (RedStar.single (ex23_uStep_g_h x'))⟩
    | 1 =>
      simp only [Term.subterm?, List.getElem?_cons_succ, List.getElem?_cons_zero] at hsub₂
      let x' := x.replace r (r₂.subst σ₂)
      have hx : UStep ex23CTRS x x' := ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩
      simp only [Term.replace, List.getElem?_cons_succ, List.getElem?_cons_zero,
        List.set_cons_succ, List.set_cons_zero]
      exact ⟨ex23UB .h x' x',
        RedStar.head (uStep_replace_ctx (p := [0]) rfl hx) (RedStar.single (uStep_replace_ctx (p := [1]) rfl hx)),
        RedStar.head (uStep_replace_ctx (p := [0]) rfl hx) (RedStar.single (ex23_uStep_g_h x'))⟩
    | k + 2 => simp [Term.subterm?] at hsub₂
  | fintro x =>
    cases k with
    | succ _ => simp [Term.subterm?] at hsub₂
    | zero =>
      simp only [Term.subterm?, List.getElem?_cons_zero] at hsub₂
      let x' := x.replace r (r₂.subst σ₂)
      have hx : UStep ex23CTRS x x' := ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩
      simp only [Term.replace, List.getElem?_cons_zero, List.set_cons_zero]
      exact ⟨ex23U1 (ex23UU .s x') x',
        RedStar.head (uStep_replace_ctx (p := [0, 0]) rfl hx) (RedStar.single (uStep_replace_ctx (p := [1]) rfl hx)),
        RedStar.single (ex23_uStep_f_intro x')⟩
  | elim x y =>
    match k with
    | 0 =>
      simp only [Term.subterm?, List.getElem?_cons_zero] at hsub₂
      rcases ex23_uStep_from_t ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩ with ⟨y', hy, hty⟩
      simp only [Term.replace, List.getElem?_cons_zero, List.set_cons_zero, hty]
      exact ⟨ex23UB .pair x y', RedStar.single (uStep_replace_ctx (p := [1]) rfl hy),
        RedStar.single (ex23_uStep_elim x y')⟩
    | 1 =>
      simp only [Term.subterm?, List.getElem?_cons_succ, List.getElem?_cons_zero] at hsub₂
      let x' := x.replace r (r₂.subst σ₂)
      have hx : UStep ex23CTRS x x' := ⟨r, l₂, r₂, σ₂, hR₂, hsub₂, rfl⟩
      simp only [Term.replace, List.getElem?_cons_succ, List.getElem?_cons_zero,
        List.set_cons_succ, List.set_cons_zero]
      exact ⟨ex23UB .pair x' y, RedStar.single (uStep_replace_ctx (p := [0]) rfl hx),
        RedStar.single (ex23_uStep_elim x' y)⟩
    | k + 2 => simp [Term.subterm?] at hsub₂

/-- `U_seq(ex23CTRS)` is locally confluent (`WCR`). -/
theorem ex23_wcr : WCR (UStep ex23CTRS) := by
  intro u v₁ v₂ ⟨p₁, l₁, r₁, σ₁, hR₁, hp₁, hv₁⟩ ⟨p₂, l₂, r₂, σ₂, hR₂, hp₂, hv₂⟩
  rcases Pos.trichotomy p₁ p₂ with hpre | hst | hpar
  · rcases Pos.prefix_iff_eq_or_strict.mp hpre with rfl | ⟨k, r, hr⟩
    · rw [hp₁] at hp₂; injection hp₂ with hEq; rw [hv₁, hv₂]
      exact uStep_joinable_ctx hp₁ (ex23_wcr_root_root hR₁ rfl hR₂ hEq)
    · rw [hr, Term.subterm?_append, hp₁] at hp₂
      have hj := uStep_joinable_ctx hp₁ (ex23_wcr_root_below hR₁ rfl hR₂ hp₂)
      have hv2' : v₂ = u.replace p₁ ((l₁.subst σ₁).replace (k :: r) (r₂.subst σ₂)) := by
        rw [hv₂, hr]
        have hrb := Term.replace_replace_below (t := u) (p := p₁) (r := k :: r) (l₁.subst σ₁) (r₂.subst σ₂) hp₁
        rw [Term.replace_self hp₁] at hrb; exact hrb
      rw [hv₁, hv2']; exact hj
  · rcases hst with ⟨k, r, hr⟩
    rw [hr, Term.subterm?_append, hp₂] at hp₁
    have hj := uStep_joinable_ctx hp₂ (ex23_wcr_root_below hR₂ rfl hR₁ hp₁)
    have hv1' : v₁ = u.replace p₂ ((l₂.subst σ₂).replace (k :: r) (r₁.subst σ₁)) := by
      rw [hv₁, hr]
      have hrb := Term.replace_replace_below (t := u) (p := p₂) (r := k :: r) (l₂.subst σ₂) (r₁.subst σ₁) hp₂
      rw [Term.replace_self hp₂] at hrb; exact hrb
    rcases hj with ⟨w, h₁, h₂⟩; exact ⟨w, hv1' ▸ h₂, hv₂ ▸ h₁⟩
  · exact uStep_diamond_parallel hR₁ hp₁ hv₁ hR₂ hp₂ hv₂ hpar

/-- `U_seq(ex23CTRS)` is convergent (terminating and confluent, via Newman's Lemma). -/
theorem ex23_convergent : Convergent (UStep ex23CTRS) :=
  ⟨ex23_noetherian, huet80_newman_lemma ex23_noetherian ex23_wcr⟩

/-- **End-to-End Instantiation of Theorem 22 on Example 23 (Gmeiner 2017, p. 43):**
`ex23CTRS` is confluent (`Confluent (CStep ex23CTRS)`). -/
theorem ex23_confluent : Confluent (CStep ex23CTRS) :=
  theorem22_soundness_for_confluence ex23_isDCTRS ex23_isRightStable ex23_convergent

end PNP.Gmeiner17
