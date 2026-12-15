/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import PNP.GantyGV19CongruenceAutomataCore

/-!
# Atomicity, Congruence Duality, and Determinization Minimality (Ganty–Gutiérrez–Valero 2019)

Formalization of Sections 3–5 (through Section 5.2) and Section 6 (`Corollaries 30–31`) of
Pierre Ganty, Elena Gutiérrez, and Pedro Valero, *"A Congruence-based Perspective on Automata
Minimization Algorithms"* (*MFCS 2019*, LIPIcs 138:77:1–77:14,
`doi:10.4230/LIPIcs.MFCS.2019.77`, `arXiv:1906.06194v2`):

1. **Left–Right Duality (`Lemma 8`) & Equivalence Condition (`Lemma 12`):**
   - Proves **Lemma 8**: when `u ~^r v ↔ u^R ~^l v^R`, `Hr(~^r, L)` is isomorphic to
     `(Hl(~^l, L^R))^R` (both as NFAs via `NFAIso` and as DFAs via `hlRevDFA`).
   - Proves **Lemma 12** (`~^r_L = ~^r_N` iff Equation `(6)` holds on right languages of reachable
     subsets).
   - **Co-DFA Non-Empty-State Justification (`Remark 6` / `Eq. (6)`):** resolves the unguarded
     claim in Section 4.1 and Section 5.1 that *"every co-DFA satisfies Eq. `(6)`"* by exhibiting
     a 2-state co-DFA `emptyStateCoDFA` with an empty state where Eq. `(6)` fails, and proving
     that every co-DFA with **no empty states** (`NoEmptyState N`, in particular `Det^l(M)` and
     `(Det^r(M^R))^R`) satisfies Eq. `(6)` and `~^r_L = ~^r_N`.
2. **Automata-Construction Equivalences (`Theorem 14(a)–(f)` and Figure 1):**
   - Proves all six parts `(a)`–`(f)` of **Theorem 14**: language preservation, minimal DFA
     isomorphism `Min^r(L) ≅ N^{DM}`, subset-determinization isomorphism `Det^r(N) ≅ N^D`,
     duality `Min^l(L) ≅ (Min^r(L^R))^R` and `Det^l(N) ≅ (Det^r(N^R))^R`, and double-congruence
     minimization `Det^r(Det^l(N)) ≅ Min^r(L)` (justified cleanly via `NoEmptyState (Det^l N)`).
   - Deduces the congruence double-reversal corollary `Det^r((Det^r(N^R))^R) ≅ Min^r(L)`.
3. **Atomicity & Minimization Equivalence (`Lemma 15`, `Theorem 16`, `Lemma 21`, `Corollary 22`):**
   - Proves **Lemma 15** (`~^r_L = ~^r_N → ∀ q, P_{~^r_L}(W_{I,q}^N) = W_{I,q}^N`) and
     **Theorem 16** (`Det^r(N)` is minimal iff every left language `W_{I,q}^N` is saturated by
     `P_{~^r_L}`).
   - Defines **Atoms** (**Definition 18**) and **Atomic NFAs** (**Definition 20**), proves
     **Lemma 19** (`P_{~^l_L}(u)` equals the atom intersection over left quotients), proves
     **Lemma 21** (`N^R` is atomic iff `Det^r(N)` is minimal), and unites all five equivalent
     conditions in **Corollary 22(a)–(e)**.
   - Relates `Det^l` and `Min^l` to the **átomaton** and **partial átomaton** (**Corollaries
     30–31**).
-/

set_option autoImplicit false

namespace PNP.GantyGV19AtomicityDualityTheorem

open PNP.RS59FiniteAutomataCore
open PNP.GantyGV19CongruenceAutomataCore

/-! ## Section 1: `Lemma 8`, `Lemma 12`, and Co-DFA Non-Empty-State Justification -/

section DualityAndEq6

variable {Q α : Type}

/-- Explicit deterministic automaton corresponding to `(Hl s hs L)^R`: initial state `⟦[]⟧`,
transitions `⟦v⟧ —a→ ⟦a :: v⟧`, and accepting states `{⟦u⟧ | u ∈ L}`. -/
noncomputable def hlRevDFA (s : Setoid (List α)) (hs : IsLeftCongruence s) (L : Set (List α)) :
    RS59DFA (Quotient s) α where
  start := Quotient.mk s []
  step q a := Quotient.liftOn q (fun v => Quotient.mk s (a :: v))
    (fun v₁ v₂ hv => Quotient.sound (hs v₁ v₂ hv a))
  accept q := (Hl s hs L).start q

/-- `(Hl s hs L)^R` is isomorphic as an NFA to `dfaToNFA (hlRevDFA s hs L)`. -/
noncomputable def nfaRev_Hl_iso_hlRevDFA (s : Setoid (List α)) (hs : IsLeftCongruence s)
    (L : Set (List α)) :
    NFAIso (nfaRev (Hl s hs L))
      (@RS59NFA.dfaToNFA (Quotient s) α (Classical.decEq _) (hlRevDFA s hs L)) where
  toEquiv := Equiv.refl (Quotient s)
  map_start q := by
    rw [Bool.eq_iff_iff]
    change (Hl s hs L).accept q = true ↔
      @decide (q = (hlRevDFA s hs L).start) ((Classical.decEq _) q _) = true
    simp only [Hl, hlRevDFA, propBool_eq_true]
    exact (iff_of_eq (@decide_eq_true_eq (q = Quotient.mk s [])
      ((Classical.decEq _) q (Quotient.mk s [])))).symm
  map_step q a q' := by
    rw [Bool.eq_iff_iff]
    change (Hl s hs L).step q' a q = true ↔
      @decide ((hlRevDFA s hs L).step q a = q') ((Classical.decEq _) _ _) = true
    simp only [Hl, hlRevDFA, propBool_eq_true]
    exact (iff_of_eq (@decide_eq_true_eq
      (Quotient.liftOn q (fun v => Quotient.mk s (a :: v)) _ = q')
      ((Classical.decEq _) _ q'))).symm
  map_accept _ := rfl

/-- Helper DFA isomorphism for **Lemma 8**: `Hr sr hsr L` is isomorphic to
`hlRevDFA sl hsl (revLang L)` whenever `u ~^r v ↔ u^R ~^l v^R`. -/
noncomputable def lemma8_Hr_dfaIso_hlRevDFA
    (sr : Setoid (List α)) (hsr : IsRightCongruence sr)
    (sl : Setoid (List α)) (hsl : IsLeftCongruence sl)
    (L : Set (List α))
    (hdual : ∀ u v : List α, sr.r u v ↔ sl.r u.reverse v.reverse) :
    DFAIso (Hr sr hsr L) (hlRevDFA sl hsl (revLang L)) where
  toEquiv :=
    { toFun := Quotient.lift (fun u => Quotient.mk sl u.reverse) (by
        intro u v huv
        exact Quotient.sound ((hdual u v).mp huv))
      invFun := Quotient.lift (fun w => Quotient.mk sr w.reverse) (by
        intro w₁ w₂ hw
        apply Quotient.sound
        have hw' : sl.r w₁ w₂ := hw
        rw [← List.reverse_reverse w₁, ← List.reverse_reverse w₂] at hw'
        exact (hdual w₁.reverse w₂.reverse).mpr hw')
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ u =>
          apply Quotient.sound
          simp [sr.refl]
      right_inv := fun q => by
        induction q using Quotient.ind with
        | _ w =>
          apply Quotient.sound
          simp [sl.refl] }
  map_start := rfl
  map_step q a := by
    induction q using Quotient.ind with
    | _ u =>
      apply Quotient.sound
      simp [List.reverse_append, sl.refl]
  map_accept q := by
    induction q using Quotient.ind with
    | _ u =>
      simp only [Equiv.coe_fn_mk, Quotient.lift_mk, hlRevDFA, Hl, Hr]
      rw [Bool.eq_iff_iff, propBool_eq_true, propBool_eq_true]
      constructor
      · rintro ⟨w, hwL, hwu⟩
        refine ⟨w.reverse, hwL, Quotient.sound ?_⟩
        have hrev : sl.r w u.reverse := Quotient.exact hwu
        rw [← List.reverse_reverse w] at hrev
        exact (hdual w.reverse u).mpr hrev
      · rintro ⟨v, hvL, hvu⟩
        refine ⟨v.reverse, by simpa [revLang] using hvL, Quotient.sound ?_⟩
        exact (hdual v u).mp (Quotient.exact hvu)

/-- **Lemma 8 (Ganty–Gutiérrez–Valero 2019):** If `sr` is a right congruence and `sl` is a left
congruence satisfying `u ~^r v ↔ u^R ~^l v^R`, then `Hr(sr, L)` is isomorphic (as an NFA) to
`(Hl(sl, L^R))^R`. -/
noncomputable def lemma8_Hr_iso_Hl_rev
    (sr : Setoid (List α)) (hsr : IsRightCongruence sr)
    (sl : Setoid (List α)) (hsl : IsLeftCongruence sl)
    (L : Set (List α))
    (hdual : ∀ u v : List α, sr.r u v ↔ sl.r u.reverse v.reverse) :
    NFAIso (@RS59NFA.dfaToNFA (Quotient sr) α (Classical.decEq _) (Hr sr hsr L))
      (nfaRev (Hl sl hsl (revLang L))) := by
  letI := Classical.decEq (Quotient sr)
  letI := Classical.decEq (Quotient sl)
  exact (lemma8_Hr_dfaIso_hlRevDFA sr hsr sl hsl L hdual).toNFA.trans
    (nfaRev_Hl_iso_hlRevDFA sl hsl (revLang L)).symm

/-- **Lemma 12 (Ganty–Gutiérrez–Valero 2019):** `~^r_L = ~^r_N` iff Equation `(6)` holds:
equal right languages of `post_u^N(I)` and `post_v^N(I)` imply `post_u^N(I) = post_v^N(I)`. -/
theorem lemma12_rightNerode_eq_rightAuto_iff [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    rightNerodeSetoid (nfaLang N) = rightAutoSetoid N ↔
      ∀ u v : List α,
        (nfaBetweenLang N (postStart N u : Set Q) {q | N.accept q = true} =
          nfaBetweenLang N (postStart N v : Set Q) {q | N.accept q = true} ↔
          postStart N u = postStart N v) := by
  constructor
  · intro heq u v
    have hmem : (rightNerodeSetoid (nfaLang N)).r u v ↔ (rightAutoSetoid N).r u v := by
      rw [heq]
    change leftQuot u (nfaLang N) = leftQuot v (nfaLang N) ↔ postStart N u = postStart N v
      at hmem
    have hu : leftQuot u (nfaLang N) =
        nfaBetweenLang N (postStart N u : Set Q) {q | N.accept q = true} := by
      ext x; exact mem_leftQuot_nfaLang_iff N u x
    have hv : leftQuot v (nfaLang N) =
        nfaBetweenLang N (postStart N v : Set Q) {q | N.accept q = true} := by
      ext x; exact mem_leftQuot_nfaLang_iff N v x
    rwa [← hu, ← hv]
  · intro h
    apply Setoid.ext
    intro u v
    change leftQuot u (nfaLang N) = leftQuot v (nfaLang N) ↔ postStart N u = postStart N v
    have hu : leftQuot u (nfaLang N) =
        nfaBetweenLang N (postStart N u : Set Q) {q | N.accept q = true} := by
      ext x; exact mem_leftQuot_nfaLang_iff N u x
    have hv : leftQuot v (nfaLang N) =
        nfaBetweenLang N (postStart N v : Set Q) {q | N.accept q = true} := by
      ext x; exact mem_leftQuot_nfaLang_iff N v x
    rw [hu, hv]
    exact h u v

/-- **Co-DFA Non-Empty-State Justification (Eq. `(6)`):** Every co-DFA `N` with **no empty states**
(`NoEmptyState N`, e.g. `Hl` by Remark 6 and `(Det^r(M^R))^R` by Remark 3) distinguishes all
subsets of states by their right languages, hence satisfies Equation `(6)` and `~^r_L = ~^r_N`. -/
theorem coDFA_noEmptyState_betweenLang_inj (N : RS59NFA Q α)
    (hco : IsCoDFA N) (hne : NoEmptyState N)
    {S₁ S₂ : Set Q}
    (heq : nfaBetweenLang N S₁ {q | N.accept q = true} =
      nfaBetweenLang N S₂ {q | N.accept q = true}) :
    S₁ = S₂ := by
  have hreach := (noEmptyState_iff_reachable_coDFARevDFA N hco).mp hne
  let D := coDFARevDFA N hco
  have h0 := Classical.choose_spec hco.1
  ext q
  obtain ⟨w, hw⟩ := hreach q
  have hmem : ∀ S : Set Q,
      w.reverse ∈ nfaBetweenLang N S {p | N.accept p = true} ↔ q ∈ S := by
    intro S
    simp only [nfaBetweenLang, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hpS, qf, hacc, hreach'⟩
      have hqf : qf = D.start := (h0 qf).mp hacc
      subst hqf
      have hrev : (nfaRev N).reaches D.start w p := by
        rw [nfaRev_reaches]
        exact hreach'
      have hp : D.eval w = p := (toDFAOfIsDet_evalFrom (nfaRev N) hco D.start w p).mpr hrev
      have hqp : q = p := hw.symm.trans hp
      rwa [hqp]
    · intro hqS
      refine ⟨q, hqS, D.start, (h0 D.start).mpr rfl, ?_⟩
      have hrev : (nfaRev N).reaches D.start w q :=
        (toDFAOfIsDet_evalFrom (nfaRev N) hco D.start w q).mp hw
      rw [nfaRev_reaches] at hrev
      exact hrev
  rw [← hmem S₁, heq, hmem S₂]

/-- Every finite co-DFA with no empty states satisfies `rightNerodeSetoid (nfaLang N) =
rightAutoSetoid N`. -/
theorem coDFA_noEmptyState_eq_congr [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α)
    (hco : IsCoDFA N) (hne : NoEmptyState N) :
    rightNerodeSetoid (nfaLang N) = rightAutoSetoid N := by
  rw [lemma12_rightNerode_eq_rightAuto_iff]
  intro u v
  exact ⟨fun h => Finset.coe_inj.mp (coDFA_noEmptyState_betweenLang_inj N hco hne h),
    fun h => by rw [h]⟩

/-- Concrete 2-state co-DFA with an empty state `1` (`start = {1}`, `accept = {0}`, `0 —_→ 0,1`),
refuting the paper's unguarded claim that *every* co-DFA satisfies Equation `(6)`. -/
def emptyStateCoDFA : RS59NFA (Fin 2) Bool where
  start q := decide (q = 1)
  step q _ _ := decide (q = 0)
  accept q := decide (q = 0)

/-- Refutation witness for unguarded Eq. `(6)` on co-DFAs: `emptyStateCoDFA` is a genuine co-DFA
(`IsCoDFA`), yet state `1` is empty, `postStart [] = {1} ≠ ∅ = postStart [true]`, while both have
empty right language, so `~^r_L ≠ ~^r_N` and Equation `(6)` fails. -/
theorem erratum_e3_coDFA_empty_state_eq6_counterexample :
    IsCoDFA emptyStateCoDFA ∧
    ¬ NoEmptyState emptyStateCoDFA ∧
    postStart emptyStateCoDFA [] ≠ postStart emptyStateCoDFA [true] ∧
    nfaBetweenLang emptyStateCoDFA (postStart emptyStateCoDFA [] : Set (Fin 2))
      {q | emptyStateCoDFA.accept q = true} =
      nfaBetweenLang emptyStateCoDFA (postStart emptyStateCoDFA [true] : Set (Fin 2))
        {q | emptyStateCoDFA.accept q = true} ∧
    rightNerodeSetoid (nfaLang emptyStateCoDFA) ≠ rightAutoSetoid emptyStateCoDFA := by
  have hco : IsCoDFA emptyStateCoDFA := by
    refine ⟨⟨0, fun q => ?_⟩, fun q a => ?_⟩
    · fin_cases q <;> simp [nfaRev, emptyStateCoDFA]
    · exact ⟨0, fun q'' => by fin_cases q'' <;> simp [nfaRev, emptyStateCoDFA]⟩
  have hnoEmpty : ¬ NoEmptyState emptyStateCoDFA := by
    intro h
    obtain ⟨w, qf, hreach, hacc⟩ := h 1
    cases w with
    | nil =>
        simp only [RS59NFA.reaches_nil] at hreach
        subst hreach
        simp [emptyStateCoDFA] at hacc
    | cons a w =>
        obtain ⟨q₁, hstep, _⟩ := hreach
        simp [emptyStateCoDFA] at hstep
  have hpost0 : postStart emptyStateCoDFA [] = {1} := by decide
  have hpost1 : postStart emptyStateCoDFA [true] = ∅ := by decide
  have hne : postStart emptyStateCoDFA [] ≠ postStart emptyStateCoDFA [true] := by
    rw [hpost0, hpost1]
    decide
  have hbetween :
      nfaBetweenLang emptyStateCoDFA (postStart emptyStateCoDFA [] : Set (Fin 2))
        {q | emptyStateCoDFA.accept q = true} =
        nfaBetweenLang emptyStateCoDFA (postStart emptyStateCoDFA [true] : Set (Fin 2))
          {q | emptyStateCoDFA.accept q = true} := by
    rw [hpost0, hpost1]
    ext w
    simp only [nfaBetweenLang, Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff,
      Finset.coe_empty, Set.mem_empty_iff_false, false_and, exists_false, iff_false]
    rintro ⟨q, rfl, qf, hacc, hreach⟩
    cases w with
    | nil =>
        simp only [RS59NFA.reaches_nil] at hreach
        subst hreach
        simp [emptyStateCoDFA] at hacc
    | cons a w =>
        obtain ⟨q₁, hstep, _⟩ := hreach
        simp [emptyStateCoDFA] at hstep
  have hneq : rightNerodeSetoid (nfaLang emptyStateCoDFA) ≠ rightAutoSetoid emptyStateCoDFA := by
    intro heq
    have h6 := (lemma12_rightNerode_eq_rightAuto_iff emptyStateCoDFA).mp heq [] [true]
    exact hne (h6.mp hbetween)
  exact ⟨hco, hnoEmpty, hne, hbetween, hneq⟩

end DualityAndEq6

/-! ## Section 2: `Theorem 14(a)–(f)` and Double-Reversal Congruence Corollary -/

section Theorem14

variable {Q α : Type}

/-- **Theorem 14(a):** All four constructions (`Min^r`, `Min^l`, `Det^r`, `Det^l`) recognize
exactly `L = L(N)`. -/
theorem theorem14a_languages [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    dfaLang (minR (nfaLang N)) = nfaLang N ∧
    nfaLang (minL (nfaLang N)) = nfaLang N ∧
    dfaLang (detR N) = nfaLang N ∧
    nfaLang (detL N) = nfaLang N := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w; exact lemma4_Hr_accepts _ _ _ (rightNerode_saturates _) w
  · ext w; exact lemma7_Hl_accepts _ _ _ (leftNerode_saturates _) w
  · ext w; exact lemma4_Hr_accepts _ _ _ (rightAuto_saturates N) w
  · ext w; exact lemma7_Hl_accepts _ _ _ (leftAuto_saturates N) w

/-- **Theorem 14(b):** `Min^r(L)` is a minimal DFA for `L`, isomorphic to `quotientDFA L` and to
every minimal DFA accepting `L`. -/
theorem theorem14b_minR_iso_minimal (L : Set (List α)) :
    IsMinimalDFA (minR L) ∧
    Nonempty (DFAIso (minR L) (quotientDFA L)) ∧
    (∀ (Q' : Type) (D : RS59DFA Q' α),
      IsMinimalDFA D → dfaLang D = L → Nonempty (DFAIso D (minR L))) :=
  ⟨minR_isMinimal L, ⟨minR_iso_quotientDFA L⟩,
    fun _ D hmin hD => ⟨minimalDFA_iso_minR D L hmin hD⟩⟩

/-- **Theorem 14(c):** `Det^r(N)` (`Ar N`) is isomorphic to the reachable powerset DFA
`reachSubsetDFA N` (`N^D`). -/
noncomputable def theorem14c_detR_iso_reachSubsetDFA [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    DFAIso (detR N) (reachSubsetDFA N) where
  toEquiv :=
    { toFun := Quotient.lift (fun u => ⟨postStart N u, u, rfl⟩) (fun _ _ huv => Subtype.ext huv)
      invFun := fun S => Quotient.mk (rightAutoSetoid N) (Classical.choose S.2)
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ u =>
          apply Quotient.sound
          change postStart N (Classical.choose _) = postStart N u
          exact Classical.choose_spec (⟨u, rfl⟩ : ∃ v, postStart N v = postStart N u)
      right_inv := fun S => by
        apply Subtype.ext
        exact Classical.choose_spec S.2 }
  map_start := rfl
  map_step q a := by
    induction q using Quotient.ind with
    | _ u =>
      apply Subtype.ext
      simp only [Equiv.coe_fn_mk, Quotient.lift_mk, detR, Hr, reachSubsetDFA]
      exact postStart_append N u [a]
  map_accept q := by
    induction q using Quotient.ind with
    | _ u =>
      simp only [Equiv.coe_fn_mk, Quotient.lift_mk, reachSubsetDFA, detR, Hr]
      rw [Bool.eq_iff_iff, propBool_eq_true]
      have hacc : (RS59NFA.subsetDFA N).accept (postStart N u) = true ↔ u ∈ nfaLang N := by
        simpa [RS59DFA.accepts, postStart] using RS59NFA.subsetDFA_accepts N u
      rw [hacc]
      constructor
      · intro hu; exact ⟨u, hu, rfl⟩
      · rintro ⟨v, hv, hvu⟩
        exact (SetPartition.saturates_iff _ _).mp (rightAuto_saturates N) v u
          ((SetPartition.ofSetoid_rel (rightAutoSetoid N) v u).mpr (Quotient.exact hvu)) hv

/-- Dual relation between `~^r_L` and `~^l_{L^R}`: `u ~^r_L v ↔ u^R ~^l_{L^R} v^R`. -/
theorem rightNerode_iff_leftNerode_revLang (L : Set (List α)) (u v : List α) :
    (rightNerodeSetoid L).r u v ↔ (leftNerodeSetoid (revLang L)).r u.reverse v.reverse := by
  change leftQuot u L = leftQuot v L ↔ rightQuot (revLang L) u.reverse =
    rightQuot (revLang L) v.reverse
  rw [← revLang_leftQuot u L, ← revLang_leftQuot v L, revLang_eq_iff]

/-- Dual relation between `~^l_L` and `~^r_{L^R}`: `u ~^l_L v ↔ u^R ~^r_{L^R} v^R`. -/
theorem leftNerode_iff_rightNerode_revLang (L : Set (List α)) (u v : List α) :
    (leftNerodeSetoid L).r u v ↔ (rightNerodeSetoid (revLang L)).r u.reverse v.reverse := by
  have h := rightNerode_iff_leftNerode_revLang (revLang L) u.reverse v.reverse
  rw [revLang_revLang, List.reverse_reverse, List.reverse_reverse] at h
  exact h.symm

/-- **Theorem 14(d):** `Min^l(L)` is isomorphic to `(Min^r(L^R))^R` (`(Hr(~^r_{L^R}, L^R))^R`). -/
noncomputable def theorem14d_minL_iso_minR_rev (L : Set (List α)) :
    NFAIso (minL L)
      (nfaRev (@RS59NFA.dfaToNFA (Quotient (rightNerodeSetoid (revLang L))) α
        (Classical.decEq _) (minR (revLang L)))) := by
  have hiso := lemma8_Hr_iso_Hl_rev (rightNerodeSetoid (revLang L))
    (rightNerode_isRightCongruence (revLang L))
    (leftNerodeSetoid L) (leftNerode_isLeftCongruence L) (revLang L)
    (fun u v => by
      have h := leftNerode_iff_rightNerode_revLang L u.reverse v.reverse
      rw [List.reverse_reverse, List.reverse_reverse] at h
      exact h.symm)
  have hrevL : revLang (revLang L) = L := revLang_revLang L
  rw [hrevL] at hiso
  exact hiso.rev.symm

/-- Dual relation between `~^r_{N^R}` and `~^l_N`: `u ~^r_{N^R} v ↔ u^R ~^l_N v^R`. -/
theorem rightAuto_nfaRev_iff_leftAuto [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (u v : List α) :
    (rightAutoSetoid (nfaRev N)).r u v ↔ (leftAutoSetoid N).r u.reverse v.reverse := by
  change postStart (nfaRev N) u = postStart (nfaRev N) v ↔
    preAccept N u.reverse = preAccept N v.reverse
  simp only [Finset.ext_iff, mem_postStart_iff, mem_preAccept_iff,
    ← revLang_nfaRev_leftLang N, mem_revLang, List.reverse_reverse]

/-- **Theorem 14(e):** `Det^l(N)` (`Al N`) is isomorphic to `(Det^r(N^R))^R`. -/
noncomputable def theorem14e_detL_iso_detR_rev [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    NFAIso (detL N)
      (nfaRev (@RS59NFA.dfaToNFA (Quotient (rightAutoSetoid (nfaRev N))) α
        (Classical.decEq _) (detR (nfaRev N)))) := by
  have hiso := lemma8_Hr_iso_Hl_rev (rightAutoSetoid (nfaRev N))
    (rightAuto_isRightCongruence (nfaRev N))
    (leftAutoSetoid N) (leftAuto_isLeftCongruence N) (nfaLang (nfaRev N))
    (fun u v => rightAuto_nfaRev_iff_leftAuto N u v)
  have hrevL : revLang (nfaLang (nfaRev N)) = nfaLang N := by simp
  rw [hrevL] at hiso
  exact hiso.rev.symm

/-- **Theorem 14(f):** `Det^r(Det^l(N))` is isomorphic to `Min^r(L(N))`. Proved cleanly using
Remark 6 (`remark6_Hl_coDFA_noEmptyState` ensuring `detL N` has no empty states) and
`coDFA_noEmptyState_eq_congr`. -/
noncomputable def theorem14f_detR_detL_iso_minR [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    DFAIso (@detR _ _ _ (Classical.decEq _) (detL N)) (minR (nfaLang N)) := by
  letI := Classical.decEq (Quotient (leftAutoSetoid N))
  have h6 := remark6_Hl_coDFA_noEmptyState (leftAutoSetoid N) (leftAuto_isLeftCongruence N)
    (nfaLang N)
  have heq : rightNerodeSetoid (nfaLang (detL N)) = rightAutoSetoid (detL N) :=
    coDFA_noEmptyState_eq_congr (detL N) h6.1 h6.2
  have hlang : nfaLang (detL N) = nfaLang N := (theorem14a_languages N).2.2.2
  have hmin : IsMinimalDFA (detR (detL N)) := by
    refine ⟨Hr_reachable _ _ _, fun q₁ q₂ h => ?_⟩
    induction q₁ using Quotient.ind with
    | _ u =>
      induction q₂ using Quotient.ind with
      | _ v =>
        apply Quotient.sound
        rw [← heq]
        change leftQuot u (nfaLang (detL N)) = leftQuot v (nfaLang (detL N))
        ext x
        have hmem : ∀ w : List α,
            x ∈ dfaRightLang (detR (detL N)) (Quotient.mk (rightAutoSetoid (detL N)) w) ↔
              x ∈ leftQuot w (nfaLang (detL N)) := by
          intro w
          simp only [dfaRightLang, detR, Set.mem_ofPred_eq, mem_leftQuot]
          rw [Hr_evalFrom]
          change propBool (∃ r ∈ nfaLang (detL N), Quotient.mk (rightAutoSetoid (detL N)) r =
            Quotient.mk (rightAutoSetoid (detL N)) (w ++ x)) = true ↔ w ++ x ∈ nfaLang (detL N)
          rw [propBool_eq_true]
          constructor
          · rintro ⟨r, hr, hrx⟩
            exact (SetPartition.saturates_iff _ _).mp (rightAuto_saturates (detL N)) r (w ++ x)
              ((SetPartition.ofSetoid_rel (rightAutoSetoid (detL N)) r (w ++ x)).mpr
                (Quotient.exact hrx)) hr
          · intro hx
            exact ⟨w ++ x, hx, rfl⟩
        rw [← hmem u, h, hmem v]
  exact minimalDFA_iso_minR (detR (detL N)) (nfaLang N) hmin
    (by rw [← hlang]; exact (theorem14a_languages (detL N)).2.2.1)

/-- **Figure 1 Bottom Arc:** `Det^l(Det^r(N^R))` is isomorphic to `Min^l(L(N^R))`. -/
noncomputable def figure1_detL_detR_rev_iso_minL_rev [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    NFAIso
      (@detL _ _ _ (Classical.decEq _)
        (@RS59NFA.dfaToNFA (Quotient (rightAutoSetoid (nfaRev N))) α
          (Classical.decEq _) (detR (nfaRev N))))
      (minL (nfaLang (nfaRev N))) := by
  letI := Classical.decEq (Quotient (rightAutoSetoid (nfaRev N)))
  let M := RS59NFA.dfaToNFA (detR (nfaRev N))
  have h1 := theorem14e_detL_iso_detR_rev M
  letI := Classical.decEq (Quotient (rightAutoSetoid (nfaRev M)))
  have h2 : NFAIso (nfaRev (@RS59NFA.dfaToNFA _ α (Classical.decEq _) (detR (nfaRev M))))
      (nfaRev (@RS59NFA.dfaToNFA _ α (Classical.decEq _) (minR (nfaLang (nfaRev M))))) := by
    have hlangM : nfaLang M = nfaLang (nfaRev N) := by
      ext w
      rw [mem_nfaLang, RS59NFA.dfaToNFA_accepts]
      exact (lemma4_Hr_accepts _ _ _ (rightAuto_saturates (nfaRev N)) w)
    have hco : IsCoDFA (nfaRev M) := by
      simpa [IsCoDFA, nfaRev_nfaRev] using isDetNFA_dfaToNFA (detR (nfaRev N))
    have hne : NoEmptyState (nfaRev M) := by
      rw [noEmptyState_iff_reachable_coDFARevDFA (nfaRev M) hco]
      intro q
      obtain ⟨w, hw⟩ := Hr_reachable (rightAutoSetoid (nfaRev N))
        (rightAuto_isRightCongruence (nfaRev N)) (nfaLang (nfaRev N)) q
      refine ⟨w, ?_⟩
      change (toDFAOfIsDet (nfaRev (nfaRev M)) hco).eval w = q
      have heq_eval : ∀ u : List α,
          (toDFAOfIsDet (nfaRev (nfaRev M)) hco).eval u = (detR (nfaRev N)).eval u := by
        intro u
        have hr1 : (nfaRev (nfaRev M)).reaches
            (toDFAOfIsDet (nfaRev (nfaRev M)) hco).start u
            ((toDFAOfIsDet (nfaRev (nfaRev M)) hco).eval u) :=
          (toDFAOfIsDet_evalFrom (nfaRev (nfaRev M)) hco _ u _).mp rfl
        have hstart : (toDFAOfIsDet (nfaRev (nfaRev M)) hco).start =
            (detR (nfaRev N)).start := by
          have hs := Classical.choose_spec hco.1
          have hm : (nfaRev (nfaRev M)).start (toDFAOfIsDet (nfaRev (nfaRev M)) hco).start =
              true := (hs _).mpr rfl
          simpa [nfaRev_nfaRev, M, RS59NFA.dfaToNFA] using hm
        rw [hstart] at hr1
        have hr2 : M.reaches (detR (nfaRev N)).start u
            ((toDFAOfIsDet (nfaRev (nfaRev M)) hco).eval u) := hr1
        exact ((RS59NFA.dfaToNFA_reaches (detR (nfaRev N)) _ u _).mp hr2).symm
      rw [heq_eval w]
      exact hw
    have heqCong : rightNerodeSetoid (nfaLang (nfaRev M)) = rightAutoSetoid (nfaRev M) :=
      coDFA_noEmptyState_eq_congr (nfaRev M) hco hne
    have hdetMin : IsMinimalDFA (detR (nfaRev M)) := by
      refine ⟨Hr_reachable _ _ _, fun q₁ q₂ h => ?_⟩
      induction q₁ using Quotient.ind with
      | _ u =>
        induction q₂ using Quotient.ind with
        | _ v =>
          apply Quotient.sound
          rw [← heqCong]
          change leftQuot u (nfaLang (nfaRev M)) = leftQuot v (nfaLang (nfaRev M))
          ext x
          have hmem : ∀ w : List α,
              x ∈ dfaRightLang (detR (nfaRev M))
                (Quotient.mk (rightAutoSetoid (nfaRev M)) w) ↔
                x ∈ leftQuot w (nfaLang (nfaRev M)) := by
            intro w
            simp only [dfaRightLang, detR, Set.mem_ofPred_eq, mem_leftQuot]
            rw [Hr_evalFrom]
            change propBool (∃ r ∈ nfaLang (nfaRev M),
              Quotient.mk (rightAutoSetoid (nfaRev M)) r =
              Quotient.mk (rightAutoSetoid (nfaRev M)) (w ++ x)) = true ↔
              w ++ x ∈ nfaLang (nfaRev M)
            rw [propBool_eq_true]
            constructor
            · rintro ⟨r, hr, hrx⟩
              exact (SetPartition.saturates_iff _ _).mp (rightAuto_saturates (nfaRev M)) r (w ++ x)
                ((SetPartition.ofSetoid_rel (rightAutoSetoid (nfaRev M)) r (w ++ x)).mpr
                  (Quotient.exact hrx)) hr
            · intro hx
              exact ⟨w ++ x, hx, rfl⟩
          rw [← hmem u, h, hmem v]
    have hisoDet := minimalDFA_iso_minR (detR (nfaRev M)) (nfaLang (nfaRev M)) hdetMin
      (by ext w; exact lemma4_Hr_accepts _ _ _ (rightAuto_saturates (nfaRev M)) w)
    letI := Classical.decEq (Quotient (rightNerodeSetoid (nfaLang (nfaRev M))))
    exact hisoDet.toNFA.rev
  have h3 := theorem14d_minL_iso_minR_rev (nfaLang (nfaRev N))
  have hminEq : NFAIso
      (nfaRev (@RS59NFA.dfaToNFA _ α (Classical.decEq _) (minR (nfaLang (nfaRev M)))))
      (nfaRev (@RS59NFA.dfaToNFA _ α (Classical.decEq _) (minR (revLang (nfaLang (nfaRev N)))))) := by
    have hlangM : nfaLang (nfaRev M) = revLang (nfaLang (nfaRev N)) := by
      rw [nfaLang_nfaRev, revLang_eq_iff]
      ext w
      rw [mem_nfaLang, RS59NFA.dfaToNFA_accepts]
      exact lemma4_Hr_accepts _ _ _ (rightAuto_saturates (nfaRev N)) w
    rw [hlangM]
    exact NFAIso.refl _
  exact (h1.trans h2).trans (hminEq.trans h3.symm)

/-- **Congruence Double-Reversal Corollary (`Theorem 17` in Ganty–Gutiérrez–Valero 2019):**
`Det^r((Det^r(N^R))^R)` is isomorphic to `Min^r(L(N))`. Proved directly via `Hr_reachable`
(so `(Det^r(N^R))^R` has no empty states) and `coDFA_noEmptyState_eq_congr`. -/
noncomputable def double_reversal_congruence_corollary [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    DFAIso
      (@detR _ _ _ (Classical.decEq _)
        (nfaRev (@RS59NFA.dfaToNFA (Quotient (rightAutoSetoid (nfaRev N))) α
          (Classical.decEq _) (detR (nfaRev N)))))
      (minR (nfaLang N)) := by
  letI := Classical.decEq (Quotient (rightAutoSetoid (nfaRev N)))
  let N' := nfaRev (RS59NFA.dfaToNFA (detR (nfaRev N)))
  have hco : IsCoDFA N' := by
    simpa [IsCoDFA, N', nfaRev_nfaRev] using isDetNFA_dfaToNFA (detR (nfaRev N))
  have hne : NoEmptyState N' := by
    rw [noEmptyState_iff_reachable_coDFARevDFA N' hco]
    intro q
    obtain ⟨w, hw⟩ := Hr_reachable (rightAutoSetoid (nfaRev N))
      (rightAuto_isRightCongruence (nfaRev N)) (nfaLang (nfaRev N)) q
    refine ⟨w, ?_⟩
    change (toDFAOfIsDet (nfaRev N') hco).eval w = q
    have hr1 : (nfaRev N').reaches (toDFAOfIsDet (nfaRev N') hco).start w
        ((toDFAOfIsDet (nfaRev N') hco).eval w) :=
      (toDFAOfIsDet_evalFrom (nfaRev N') hco _ w _).mp rfl
    have hstart : (toDFAOfIsDet (nfaRev N') hco).start = (detR (nfaRev N)).start := by
      have hs := Classical.choose_spec hco.1
      have hm : (nfaRev N').start (toDFAOfIsDet (nfaRev N') hco).start = true :=
        (hs _).mpr rfl
      simpa [N', nfaRev_nfaRev, RS59NFA.dfaToNFA] using hm
    rw [hstart] at hr1
    have hr2 : (RS59NFA.dfaToNFA (detR (nfaRev N))).reaches (detR (nfaRev N)).start w
        ((toDFAOfIsDet (nfaRev N') hco).eval w) := hr1
    rw [((RS59NFA.dfaToNFA_reaches (detR (nfaRev N)) _ w _).mp hr2).symm]
    exact hw
  have heq : rightNerodeSetoid (nfaLang N') = rightAutoSetoid N' :=
    coDFA_noEmptyState_eq_congr N' hco hne
  have hlangN' : nfaLang N' = nfaLang N := by
    ext w
    simp only [N', mem_nfaLang, nfaRev_accepts, RS59NFA.dfaToNFA_accepts]
    rw [detR, lemma4_Hr_accepts _ _ _ (rightAuto_saturates (nfaRev N)) w.reverse,
      nfaLang_nfaRev, mem_revLang, List.reverse_reverse, mem_nfaLang]
  have hmin : IsMinimalDFA (detR N') := by
    refine ⟨Hr_reachable _ _ _, fun q₁ q₂ h => ?_⟩
    induction q₁ using Quotient.ind with
    | _ u =>
      induction q₂ using Quotient.ind with
      | _ v =>
        apply Quotient.sound
        rw [← heq]
        change leftQuot u (nfaLang N') = leftQuot v (nfaLang N')
        ext x
        have hmem : ∀ w : List α,
            x ∈ dfaRightLang (detR N') (Quotient.mk (rightAutoSetoid N') w) ↔
              x ∈ leftQuot w (nfaLang N') := by
          intro w
          simp only [dfaRightLang, detR, Set.mem_ofPred_eq, mem_leftQuot]
          rw [Hr_evalFrom]
          change propBool (∃ r ∈ nfaLang N', Quotient.mk (rightAutoSetoid N') r =
            Quotient.mk (rightAutoSetoid N') (w ++ x)) = true ↔ w ++ x ∈ nfaLang N'
          rw [propBool_eq_true]
          constructor
          · rintro ⟨r, hr, hrx⟩
            exact (SetPartition.saturates_iff _ _).mp (rightAuto_saturates N') r (w ++ x)
              ((SetPartition.ofSetoid_rel (rightAutoSetoid N') r (w ++ x)).mpr
                (Quotient.exact hrx)) hr
          · intro hx
            exact ⟨w ++ x, hx, rfl⟩
        rw [← hmem u, h, hmem v]
  exact minimalDFA_iso_minR (detR N') (nfaLang N) hmin
    (by rw [← hlangN']; ext w; exact lemma4_Hr_accepts _ _ _ (rightAuto_saturates N') w)

end Theorem14

/-! ## Section 3: Atomicity, `Lemma 15`, `Theorem 16`, `Lemma 21`, `Corollary 22`, & Átomaton -/

section AtomicityAndMinimality

variable {Q α : Type}

/-- **Lemma 15 (Ganty–Gutiérrez–Valero 2019):** If `~^r_L = ~^r_N`, then every state's left
language `W_{I, q}^N` is saturated by `P_{~^r_L}`. -/
theorem lemma15_rightNerode_saturates_leftLang [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α)
    (heq : rightNerodeSetoid (nfaLang N) = rightAutoSetoid N) (q : Q) :
    (SetPartition.ofSetoid (rightNerodeSetoid (nfaLang N))).Saturates (nfaLeftLang N q) := by
  rw [SetPartition.saturates_iff]
  intro w u hwu hu
  rw [SetPartition.ofSetoid_rel] at hwu
  have hauto : (rightAutoSetoid N).r w u := by rw [← heq]; exact hwu
  change postStart N w = postStart N u at hauto
  rw [← mem_postStart_iff] at hu ⊢
  rwa [← hauto]

/-- Paper's intersection formula for `P_{~^r_N}(u)` (used in `Theorem 16`):
`P_{~^r_N}(u) = (⋂ q ∈ post_u(I), W_{I,q}^N) ∩ (⋂ q ∉ post_u(I), (W_{I,q}^N)ᶜ)`. -/
theorem rightAuto_block_eq_inter_leftLang [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (u : List α) :
    (SetPartition.ofSetoid (rightAutoSetoid N)).blockOf u =
      (⋂ q ∈ {q : Q | q ∈ postStart N u}, nfaLeftLang N q) ∩
        (⋂ q ∈ {q : Q | q ∉ postStart N u}, (nfaLeftLang N q)ᶜ) := by
  ext v
  simp only [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_compl_iff]
  change postStart N u = postStart N v ↔ _
  rw [Finset.ext_iff]
  constructor
  · intro h
    refine ⟨fun q hqu => ?_, fun q hqnu hqv => ?_⟩
    · rw [← mem_postStart_iff, ← h q]; exact hqu
    · rw [← mem_postStart_iff, ← h q] at hqv; exact hqnu hqv
  · rintro ⟨h1, h2⟩ q
    rw [mem_postStart_iff, mem_postStart_iff]
    constructor
    · intro hqu; exact h1 q ((mem_postStart_iff N u q).mpr hqu)
    · intro hqv
      by_contra hqu
      exact h2 q (fun h => hqu ((mem_postStart_iff N u q).mp h)) hqv

/-- **Theorem 16 (Ganty–Gutiérrez–Valero 2019):** `Det^r(N)` (`Ar N`) is minimal iff every
state's left language `W_{I, q}^N` is saturated by `P_{~^r_L}`. -/
theorem theorem16_detR_minimal_iff_saturated [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    IsMinimalDFA (detR N) ↔
      ∀ q : Q, (SetPartition.ofSetoid (rightNerodeSetoid (nfaLang N))).Saturates
        (nfaLeftLang N q) := by
  have hlang : dfaLang (detR N) = nfaLang N := (theorem14a_languages N).2.2.1
  constructor
  · intro hmin q
    apply lemma15_rightNerode_saturates_leftLang N
    apply Setoid.ext
    intro u v
    constructor
    · intro huv
      have hright : dfaRightLang (detR N) (Quotient.mk (rightAutoSetoid N) u) =
          dfaRightLang (detR N) (Quotient.mk (rightAutoSetoid N) v) := by
        ext x
        have hmem : ∀ w : List α,
            x ∈ dfaRightLang (detR N) (Quotient.mk (rightAutoSetoid N) w) ↔
              x ∈ leftQuot w (nfaLang N) := by
          intro w
          simp only [dfaRightLang, detR, Set.mem_ofPred_eq, mem_leftQuot]
          rw [Hr_evalFrom]
          change propBool (∃ r ∈ nfaLang N, Quotient.mk (rightAutoSetoid N) r =
            Quotient.mk (rightAutoSetoid N) (w ++ x)) = true ↔ w ++ x ∈ nfaLang N
          rw [propBool_eq_true]
          constructor
          · rintro ⟨r, hr, hrx⟩
            exact (SetPartition.saturates_iff _ _).mp (rightAuto_saturates N) r (w ++ x)
              ((SetPartition.ofSetoid_rel (rightAutoSetoid N) r (w ++ x)).mpr
                (Quotient.exact hrx)) hr
          · intro hx
            exact ⟨w ++ x, hx, rfl⟩
        rw [hmem u, hmem v]
        change x ∈ leftQuot u (nfaLang N) ↔ x ∈ leftQuot v (nfaLang N)
        rw [show leftQuot u (nfaLang N) = leftQuot v (nfaLang N) from huv]
      exact Quotient.exact (hmin.2 _ _ hright)
    · intro huv
      change leftQuot u (nfaLang N) = leftQuot v (nfaLang N)
      ext x
      rw [mem_leftQuot_nfaLang_iff, mem_leftQuot_nfaLang_iff]
      change postStart N u = postStart N v at huv
      rw [huv]
  · intro hsat
    have heq : rightAutoSetoid N = rightNerodeSetoid (nfaLang N) := by
      apply Setoid.ext
      intro u v
      constructor
      · intro huv
        change leftQuot u (nfaLang N) = leftQuot v (nfaLang N)
        ext x
        rw [mem_leftQuot_nfaLang_iff, mem_leftQuot_nfaLang_iff]
        change postStart N u = postStart N v at huv
        rw [huv]
      · intro huv
        change postStart N u = postStart N v
        ext q
        rw [mem_postStart_iff, mem_postStart_iff]
        have hq := (SetPartition.saturates_iff _ _).mp (hsat q)
        exact ⟨fun hu => hq u v ((SetPartition.ofSetoid_rel _ u v).mpr huv) hu,
          fun hv => hq v u ((SetPartition.ofSetoid_rel _ v u).mpr huv.symm) hv⟩
    refine ⟨Hr_reachable _ _ _, fun q₁ q₂ h => ?_⟩
    induction q₁ using Quotient.ind with
    | _ u =>
      induction q₂ using Quotient.ind with
      | _ v =>
        apply Quotient.sound
        rw [heq]
        change leftQuot u (nfaLang N) = leftQuot v (nfaLang N)
        have hmem : ∀ w : List α,
            (dfaRightLang (detR N) (Quotient.mk (rightAutoSetoid N) w)) =
              leftQuot w (nfaLang N) := by
          intro w
          ext x
          simp only [dfaRightLang, detR, Set.mem_ofPred_eq, mem_leftQuot]
          rw [Hr_evalFrom]
          change propBool (∃ r ∈ nfaLang N, Quotient.mk (rightAutoSetoid N) r =
            Quotient.mk (rightAutoSetoid N) (w ++ x)) = true ↔ w ++ x ∈ nfaLang N
          rw [propBool_eq_true]
          constructor
          · rintro ⟨r, hr, hrx⟩
            exact (SetPartition.saturates_iff _ _).mp (rightAuto_saturates N) r (w ++ x)
              ((SetPartition.ofSetoid_rel (rightAutoSetoid N) r (w ++ x)).mpr
                (Quotient.exact hrx)) hr
          · intro hx
            exact ⟨w ++ x, hx, rfl⟩
        rw [← hmem u, ← hmem v, h]

/-- **Definition 18 (Atom, Brzozowski–Tamm 2014):** A nonempty intersection of complemented or
uncomplemented left quotients `w⁻¹L` of `L`. -/
def IsAtom (L : Set (List α)) (A : Set (List α)) : Prop :=
  A.Nonempty ∧
    ∃ S : Set (List α),
      A = (⋂ w ∈ S, leftQuot w L) ∩ (⋂ w ∈ Sᶜ, (leftQuot w L)ᶜ)

/-- **Lemma 19 (Ganty–Gutiérrez–Valero 2019 / Iván 2016):** The left-Nerode equivalence class
`P_{~^l_L}(u)` equals the intersection of all left quotients containing `u` and complements of
left quotients not containing `u`. -/
theorem lemma19_leftNerode_block_eq_atom (L : Set (List α)) (u : List α) :
    (SetPartition.ofSetoid (leftNerodeSetoid L)).blockOf u =
      (⋂ w ∈ {w | u ∈ leftQuot w L}, leftQuot w L) ∩
        (⋂ w ∈ {w | u ∈ leftQuot w L}ᶜ, (leftQuot w L)ᶜ) := by
  ext v
  simp only [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_compl_iff]
  change rightQuot L u = rightQuot L v ↔ _
  constructor
  · intro huv
    refine ⟨fun w hw => ?_, fun w hnw hv => ?_⟩
    · have hmem : w ∈ rightQuot L u := hw
      rw [huv] at hmem
      exact hmem
    · have hmem : w ∈ rightQuot L v := hv
      rw [← huv] at hmem
      exact hnw hmem
  · rintro ⟨h1, h2⟩
    ext w
    simp only [mem_rightQuot]
    constructor
    · intro hwu
      exact h1 w hwu
    · intro hwv
      by_contra hwu
      exact h2 w hwu hwv

/-- The atoms of `L` coincide exactly with the blocks of `P_{~^l_L}`. -/
theorem isAtom_iff_mem_leftNerode_blocks (L : Set (List α)) (A : Set (List α)) :
    IsAtom L A ↔ A ∈ (SetPartition.ofSetoid (leftNerodeSetoid L)).blocks := by
  constructor
  · rintro ⟨⟨u, hu⟩, S, rfl⟩
    have hS : S = {w | u ∈ leftQuot w L} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hwS
        have := (Set.mem_inter_iff _ _ _).mp hu |>.1
        exact Set.mem_iInter₂.mp this w hwS
      · intro hwu
        by_contra hnw
        have := (Set.mem_inter_iff _ _ _).mp hu |>.2
        exact Set.mem_iInter₂.mp this w hnw hwu
    subst hS
    rw [← lemma19_leftNerode_block_eq_atom L u]
    exact (SetPartition.ofSetoid (leftNerodeSetoid L)).blockOf_mem u
  · intro hA
    obtain ⟨u, rfl⟩ := by
      simpa [SetPartition.ofSetoid] using hA
    refine ⟨⟨u, (leftNerodeSetoid L).refl u⟩, {w | u ∈ leftQuot w L}, ?_⟩
    have hb : {y | (leftNerodeSetoid L).r u y} =
        (SetPartition.ofSetoid (leftNerodeSetoid L)).blockOf u := by
      simp [SetPartition.blockOf_ofSetoid]
    rw [hb]
    exact lemma19_leftNerode_block_eq_atom L u

/-- **Definition 20 (Atomic NFA, Brzozowski–Tamm 2014):** `N` is atomic iff every state's right
language `W_{q, F}^N` is a union of atoms of `L(N)`. -/
def IsAtomicNFA (N : RS59NFA Q α) : Prop :=
  ∀ q : Q, ∃ As : Set (Set (List α)), (∀ A ∈ As, IsAtom (nfaLang N) A) ∧ nfaRightLang N q = ⋃₀ As

/-- Equation `(7)`: `N` is atomic iff every state's right language `W_{q, F}^N` is saturated by
`P_{~^l_L}`. -/
theorem isAtomicNFA_iff_saturated (N : RS59NFA Q α) :
    IsAtomicNFA N ↔
      ∀ q : Q, (SetPartition.ofSetoid (leftNerodeSetoid (nfaLang N))).Saturates
        (nfaRightLang N q) := by
  let P := SetPartition.ofSetoid (leftNerodeSetoid (nfaLang N))
  constructor
  · intro h q
    obtain ⟨As, hAs, hq⟩ := h q
    rw [SetPartition.saturates_iff, hq]
    intro u v huv hu
    rw [Set.mem_sUnion] at hu ⊢
    obtain ⟨A, hA, huA⟩ := hu
    have hAb : A ∈ P.blocks := (isAtom_iff_mem_leftNerode_blocks (nfaLang N) A).mp (hAs A hA)
    have hAeq : A = P.blockOf u := SetPartition.eq_blockOf_of_mem hAb huA
    refine ⟨A, hA, ?_⟩
    rw [hAeq]
    exact huv
  · intro h q
    refine ⟨{B ∈ P.blocks | B ⊆ nfaRightLang N q}, fun A hA =>
      (isAtom_iff_mem_leftNerode_blocks (nfaLang N) A).mpr hA.1, ?_⟩
    ext u
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
    constructor
    · intro hu
      refine ⟨P.blockOf u, ⟨P.blockOf_mem u, fun v hv => ?_⟩, P.self_mem_blockOf u⟩
      exact (SetPartition.saturates_iff _ _).mp (h q) u v hv hu
    · rintro ⟨B, ⟨_, hsub⟩, huB⟩
      exact hsub huB

/-- Saturation duality under language reversal: `P_{~^l_{L^R}}` saturates `S^R` iff `P_{~^r_L}`
saturates `S`. -/
theorem leftNerode_saturates_revLang_iff (L S : Set (List α)) :
    (SetPartition.ofSetoid (leftNerodeSetoid (revLang L))).Saturates (revLang S) ↔
      (SetPartition.ofSetoid (rightNerodeSetoid L)).Saturates S := by
  rw [SetPartition.saturates_iff, SetPartition.saturates_iff]
  constructor
  · intro h u v huv hu
    have hrev : (leftNerodeSetoid (revLang L)).r u.reverse v.reverse :=
      (rightNerode_iff_leftNerode_revLang L u v).mp ((SetPartition.ofSetoid_rel _ u v).mp huv)
    have hres := h u.reverse v.reverse
      ((SetPartition.ofSetoid_rel (leftNerodeSetoid (revLang L)) _ _).mpr hrev)
      (by simpa [revLang] using hu)
    simpa [revLang] using hres
  · intro h u v huv hu
    have hrev : (rightNerodeSetoid L).r u.reverse v.reverse := by
      rw [rightNerode_iff_leftNerode_revLang, List.reverse_reverse, List.reverse_reverse]
      exact (SetPartition.ofSetoid_rel _ u v).mp huv
    have hres := h u.reverse v.reverse
      ((SetPartition.ofSetoid_rel (rightNerodeSetoid L) _ _).mpr hrev)
      (by simpa [revLang] using hu)
    simpa [revLang] using hres

/-- **Lemma 21 (Ganty–Gutiérrez–Valero 2019):** `N^R` is atomic iff `Det^r(N)` is the minimal
DFA for `L(N)`. -/
theorem lemma21_rev_atomic_iff_detR_minimal [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    IsAtomicNFA (nfaRev N) ↔ IsMinimalDFA (detR N) := by
  rw [isAtomicNFA_iff_saturated, theorem16_detR_minimal_iff_saturated]
  simp only [nfaLang_nfaRev]
  constructor
  · intro h q
    have hq := h q
    have hrev : revLang (nfaLeftLang N q) = nfaRightLang (nfaRev N) q := by
      rw [← revLang_nfaRev_rightLang N q, revLang_revLang]
    rw [← revLang_nfaRev_rightLang N q]
    exact (leftNerode_saturates_revLang_iff (nfaLang N)
      (revLang (nfaRightLang (nfaRev N) q))).mp (by simpa [revLang_revLang] using hq)
  · intro h q
    have hq := (leftNerode_saturates_revLang_iff (nfaLang N) (nfaLeftLang N q)).mpr (h q)
    have hrev : revLang (nfaLeftLang N q) = nfaRightLang (nfaRev N) q := by
      rw [← revLang_nfaRev_rightLang N q, revLang_revLang]
    rwa [← hrev]

/-- **Corollary 22 (Ganty–Gutiérrez–Valero 2019):** Full 5-way equivalence for any finite NFA `N`:
`(a)` `Det^r(N)` is minimal (and isomorphic to `Min^r(L)`), `(b)` `~^r_N = ~^r_L`, `(c)` Equation
`(6)` holds on reachable post-sets, `(d)` every left language `W_{I,q}^N` is `P_{~^r_L}`-saturated,
and `(e)` `N^R` is atomic. -/
theorem corollary22_det_minimal_equiv [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    (IsMinimalDFA (detR N) ↔ rightAutoSetoid N = rightNerodeSetoid (nfaLang N)) ∧
    (rightAutoSetoid N = rightNerodeSetoid (nfaLang N) ↔
      ∀ u v : List α,
        (nfaBetweenLang N (postStart N u : Set Q) {q | N.accept q = true} =
          nfaBetweenLang N (postStart N v : Set Q) {q | N.accept q = true} ↔
          postStart N u = postStart N v)) ∧
    ((∀ u v : List α,
        (nfaBetweenLang N (postStart N u : Set Q) {q | N.accept q = true} =
          nfaBetweenLang N (postStart N v : Set Q) {q | N.accept q = true} ↔
          postStart N u = postStart N v)) ↔
      ∀ q : Q, (SetPartition.ofSetoid (rightNerodeSetoid (nfaLang N))).Saturates
        (nfaLeftLang N q)) ∧
    ((∀ q : Q, (SetPartition.ofSetoid (rightNerodeSetoid (nfaLang N))).Saturates
        (nfaLeftLang N q)) ↔ IsAtomicNFA (nfaRev N)) ∧
    (IsMinimalDFA (detR N) → Nonempty (DFAIso (detR N) (minR (nfaLang N)))) := by
  have h12 : rightAutoSetoid N = rightNerodeSetoid (nfaLang N) ↔
      ∀ u v : List α,
        (nfaBetweenLang N (postStart N u : Set Q) {q | N.accept q = true} =
          nfaBetweenLang N (postStart N v : Set Q) {q | N.accept q = true} ↔
          postStart N u = postStart N v) := by
    rw [eq_comm]
    exact lemma12_rightNerode_eq_rightAuto_iff N
  have h16 := theorem16_detR_minimal_iff_saturated N
  have h21 := lemma21_rev_atomic_iff_detR_minimal N
  have h15 : rightAutoSetoid N = rightNerodeSetoid (nfaLang N) →
      ∀ q : Q, (SetPartition.ofSetoid (rightNerodeSetoid (nfaLang N))).Saturates
        (nfaLeftLang N q) := fun heq => lemma15_rightNerode_saturates_leftLang N heq.symm
  have hsat_to_eq : (∀ q : Q, (SetPartition.ofSetoid (rightNerodeSetoid (nfaLang N))).Saturates
      (nfaLeftLang N q)) → rightAutoSetoid N = rightNerodeSetoid (nfaLang N) := by
    intro hsat
    apply Setoid.ext
    intro u v
    constructor
    · intro huv
      change leftQuot u (nfaLang N) = leftQuot v (nfaLang N)
      ext x
      rw [mem_leftQuot_nfaLang_iff, mem_leftQuot_nfaLang_iff]
      change postStart N u = postStart N v at huv
      rw [huv]
    · intro huv
      change postStart N u = postStart N v
      ext q
      rw [mem_postStart_iff, mem_postStart_iff]
      have hq := (SetPartition.saturates_iff _ _).mp (hsat q)
      exact ⟨fun hu => hq u v ((SetPartition.ofSetoid_rel _ u v).mpr huv) hu,
        fun hv => hq v u ((SetPartition.ofSetoid_rel _ v u).mpr huv.symm) hv⟩
  refine ⟨⟨fun hmin => hsat_to_eq (h16.mp hmin), fun heq => h16.mpr (h15 heq)⟩,
    h12, ⟨fun heq6 => h15 (h12.mpr heq6), fun hsat => h12.mp (hsat_to_eq hsat)⟩,
    ⟨fun hsat => h21.mpr (h16.mpr hsat), fun hat => h16.mp (h21.mp hat)⟩, ?_⟩
  intro hmin
  exact ⟨minimalDFA_iso_minR (detR N) (nfaLang N) hmin (theorem14a_languages N).2.2.1⟩

/-- **Partial Átomaton (`Corollary 31` construction):** NFA whose states are nonempty
intersections `(⋂ q ∈ T, W_{q, F}^N) ∩ (⋂ q ∉ T, (W_{q, F}^N)ᶜ)` indexed by reachable
`preAccept N u` sets, i.e., `P_{~^l_N}` blocks. -/
noncomputable def partialAtomaton [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59NFA {B : Set (List α) // ∃ u : List α,
      B = (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf u} α where
  start B := propBool (B.1 ⊆ nfaLang N ∧ (B.1 ∩ nfaLang N).Nonempty)
  step B a B' := propBool (mulWordLeft [a] B'.1 ⊆ B.1)
  accept B := propBool ([] ∈ B.1)

/-- **Corollary 31 (Ganty–Gutiérrez–Valero 2019):** `Det^l(N)` (`Al N`) is isomorphic to
`partialAtomaton N`. -/
noncomputable def corollary31_detL_iso_partialAtomaton [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    NFAIso (detL N) (partialAtomaton N) where
  toEquiv :=
    { toFun := Quotient.lift (fun u =>
        ⟨(SetPartition.ofSetoid (leftAutoSetoid N)).blockOf u, u, rfl⟩) (by
        intro u v huv
        apply Subtype.ext
        exact (SetPartition.eq_blockOf_of_mem
          ((SetPartition.ofSetoid (leftAutoSetoid N)).blockOf_mem v)
          ((SetPartition.ofSetoid_rel (leftAutoSetoid N) v u).mpr
            ((leftAutoSetoid N).symm huv))).symm)
      invFun := fun B => Quotient.mk (leftAutoSetoid N) (Classical.choose B.2)
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ u =>
          apply Quotient.sound
          have h := Classical.choose_spec
            (⟨u, rfl⟩ : ∃ v, (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf u =
              (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf v)
          have hmem : u ∈ (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf
              (Classical.choose (⟨u, rfl⟩ : ∃ v,
                (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf u =
                (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf v)) := by
            rw [← h]
            exact (SetPartition.ofSetoid (leftAutoSetoid N)).self_mem_blockOf u
          rw [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hmem
          exact hmem
      right_inv := fun B => by
        apply Subtype.ext
        exact (Classical.choose_spec B.2).symm }
  map_start q := by
    induction q using Quotient.ind with
    | _ u =>
        simp only [Equiv.coe_fn_mk, Quotient.lift_mk, partialAtomaton, detL, Hl]
        rw [Bool.eq_iff_iff, propBool_eq_true, propBool_eq_true]
        have hsat := leftAuto_saturates N
        constructor
        · rintro ⟨hsub, w, hwB, hwL⟩
          rw [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hwB
          exact ⟨w, hwL, Quotient.sound ((leftAutoSetoid N).symm hwB)⟩
        · rintro ⟨w, hw, hwu⟩
          have hmemwu : w ∈ (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf u := by
            rw [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq]
            exact Quotient.exact hwu.symm
          have hblock : (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf u =
              (SetPartition.ofSetoid (leftAutoSetoid N)).blockOf w :=
            SetPartition.eq_blockOf_of_mem
              ((SetPartition.ofSetoid (leftAutoSetoid N)).blockOf_mem u) hmemwu
          rw [hblock]
          refine ⟨fun x hx => ?_, w, (SetPartition.ofSetoid _).self_mem_blockOf w, hw⟩
          rw [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hx
          exact (SetPartition.saturates_iff _ _).mp hsat w x
            ((SetPartition.ofSetoid_rel (leftAutoSetoid N) w x).mpr hx) hw
  map_step q a q' := by
    induction q using Quotient.ind with
    | _ u =>
      induction q' using Quotient.ind with
      | _ v =>
        simp only [Equiv.coe_fn_mk, Quotient.lift_mk, partialAtomaton]
        rw [Bool.eq_iff_iff, propBool_eq_true]
        exact (Hl_step_iff_mul_subset (leftAutoSetoid N) (leftAuto_isLeftCongruence N)
          (nfaLang N) u v a).symm
  map_accept q := by
    induction q using Quotient.ind with
    | _ u =>
        simp only [Equiv.coe_fn_mk, Quotient.lift_mk, partialAtomaton, detL, Hl]
        rw [Bool.eq_iff_iff, propBool_eq_true, propBool_eq_true]
        simp only [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq, Quotient.eq]

/-- **Corollary 30 (Ganty–Gutiérrez–Valero 2019):** On any minimal DFA `N^{DM}` for `L`,
`Det^l(N^{DM})` is isomorphic to `Min^l(L)` (hence both coincide with the átomaton of `L`). -/
noncomputable def corollary30_detL_minimal_iso_minL [Fintype Q] [DecidableEq Q]
    (D : RS59DFA Q α) (hmin : IsMinimalDFA D) :
    NFAIso (detL (RS59NFA.dfaToNFA D)) (minL (dfaLang D)) := by
  have hL : nfaLang (RS59NFA.dfaToNFA D) = dfaLang D := by
    ext w; exact RS59NFA.dfaToNFA_accepts D w
  have heq : leftAutoSetoid (RS59NFA.dfaToNFA D) = leftNerodeSetoid (dfaLang D) := by
    apply Setoid.ext
    intro u v
    change preAccept (RS59NFA.dfaToNFA D) u = preAccept (RS59NFA.dfaToNFA D) v ↔
      rightQuot (dfaLang D) u = rightQuot (dfaLang D) v
    constructor
    · intro huv
      ext x
      have hxu : D.eval x ∈ preAccept (RS59NFA.dfaToNFA D) u ↔
          D.eval x ∈ preAccept (RS59NFA.dfaToNFA D) v := by rw [huv]
      rw [mem_preAccept_iff, mem_preAccept_iff, dfaToNFA_rightLang] at hxu
      simpa [mem_rightQuot, mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append,
        dfaRightLang] using hxu
    · intro huv
      ext q
      obtain ⟨x, hx⟩ := hmin.1 q
      rw [mem_preAccept_iff, mem_preAccept_iff, dfaToNFA_rightLang]
      change D.accept (D.evalFrom q u) = true ↔ D.accept (D.evalFrom q v) = true
      rw [← hx, ← RS59DFA.eval_append, ← RS59DFA.eval_append]
      have hx' : x ∈ rightQuot (dfaLang D) u ↔ x ∈ rightQuot (dfaLang D) v := by rw [huv]
      simpa [mem_rightQuot, mem_dfaLang, RS59DFA.accepts] using hx'
  refine
    { toEquiv :=
        { toFun := Quotient.lift (fun u => Quotient.mk (leftNerodeSetoid (dfaLang D)) u)
            (fun u v huv => Quotient.sound (by rw [← heq]; exact huv))
          invFun := Quotient.lift (fun u => Quotient.mk (leftAutoSetoid (RS59NFA.dfaToNFA D)) u)
            (fun u v huv => Quotient.sound (by rw [heq]; exact huv))
          left_inv := fun q => by induction q using Quotient.ind with | _ u => rfl
          right_inv := fun q => by induction q using Quotient.ind with | _ u => rfl }
      map_start := fun q => by
        induction q using Quotient.ind with
        | _ u =>
          simp only [Equiv.coe_fn_mk, Quotient.lift_mk, minL, detL, Hl]
          rw [Bool.eq_iff_iff, GantyGV19CongruenceAutomataCore.propBool_eq_true,
            GantyGV19CongruenceAutomataCore.propBool_eq_true]
          constructor
          · rintro ⟨w, hw, hwu⟩
            exact ⟨w, hL ▸ hw, Quotient.sound (heq ▸ Quotient.exact hwu)⟩
          · rintro ⟨w, hw, hwu⟩
            exact ⟨w, hL.symm ▸ hw, Quotient.sound (heq.symm ▸ Quotient.exact hwu)⟩
      map_step := fun q a q' => by
        induction q using Quotient.ind with
        | _ u =>
          induction q' using Quotient.ind with
          | _ v =>
            simp only [Equiv.coe_fn_mk, Quotient.lift_mk, minL, detL, Hl]
            rw [Bool.eq_iff_iff, GantyGV19CongruenceAutomataCore.propBool_eq_true,
              GantyGV19CongruenceAutomataCore.propBool_eq_true]
            simp only [Quotient.eq]
            rw [heq]
      map_accept := fun q => by
        induction q using Quotient.ind with
        | _ u =>
          simp only [Equiv.coe_fn_mk, Quotient.lift_mk, minL, detL, Hl]
          rw [Bool.eq_iff_iff, GantyGV19CongruenceAutomataCore.propBool_eq_true,
            GantyGV19CongruenceAutomataCore.propBool_eq_true]
          simp only [Quotient.eq]
          rw [heq] }

end AtomicityAndMinimality

end PNP.GantyGV19AtomicityDualityTheorem
