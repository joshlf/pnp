/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CarninoL14DetTwoWayTheorem
import PNP.PetrovOkhotin2NFAtoUFACore
import PNP.RS59TwoWayCrossingTableCore

/-!
# Weighted Two-Way Automata Atlas (Carnino & Lombardy 2014)

Summary of the formalization of Vincent Carnino and Sylvain Lombardy, *"On Determinism and
Unambiguity of Weighted Two-way Automata"*, *AFL 2014* / *EPTCS* 151, pp. 188–200
(`doi:10.4204/EPTCS.151.13`, `arXiv:1405.5602v1`; *IJFCS* 26(8):1127–1146, 2015,
`doi:10.1142/S0129054115400158`), and bridges to the unweighted automata libraries.

## Main Components

1. **Boolean one-way bridge (`nfaToWeighted`):** an `RS59NFA` read as a weighted one-way
   automaton over the Boolean semiring `BoolWeight`, with a bijection between its runs and
   `AcceptingRun`s, so that unambiguity (`IsUnambiguousNFA`) and acceptance transfer exactly.
2. **Unambiguous NFA to deterministic two-way automaton (`ufa_to_det2wa`):** the Boolean case of
   Theorem 1, the Hopcroft–Ullman simulation of an unambiguous one-way automaton by a
   deterministic two-way automaton.
3. **One-step `⊢`-shift bridge (`shiftedOfTwoWayNFA`):** a `TwoWayNFA` starts on cell `0` (`⊢`)
   while the weighted two-way automata of the paper start on cell `1`; a fresh pre-state that
   steps left once from cell `1` reconciles the conventions, and acceptance is preserved
   (`shiftedOfTwoWayNFA_run_iff`).
4. **Atlas theorem (`carninoL14_weighted_two_way_atlas`):** Lemma 1, Propositions 2 and 5,
   Theorem 1, Corollary 1, the exact `Q₂` count of Remark 1, the printed `⊣`-move counterexample,
   and the Section 3.2 separation over a non-commutative semiring.
-/

set_option autoImplicit false

namespace PNP.CarninoL14

open PNP.RS59FiniteAutomataCore
open PNP.RS59TwoWayCrossingTableCore
open PNP.PetrovOkhotin2NFAtoUFACore

/-! ## Section 1: Boolean One-Way Bridge -/

section OneWayBridge

variable {Q α : Type}

/-- An `RS59NFA` as a weighted one-way automaton over `BoolWeight` with unit weights. -/
def nfaToWeighted (N : RS59NFA Q α) : WeightedOneWayAuto BoolWeight Q α where
  init q := if N.start q = true then some 1 else none
  final q := if N.accept q = true then some 1 else none
  trans q a q' := if N.step q a q' = true then some 1 else none

/-- Initial support of `nfaToWeighted N`. -/
theorem nfaToWeighted_isInit (N : RS59NFA Q α) (q : Q) :
    (nfaToWeighted N).IsInit q ↔ N.start q = true := by
  unfold WeightedOneWayAuto.IsInit nfaToWeighted
  by_cases h : N.start q = true <;> simp [h]

/-- Final support of `nfaToWeighted N`. -/
theorem nfaToWeighted_isFinal (N : RS59NFA Q α) (q : Q) :
    (nfaToWeighted N).IsFinal q ↔ N.accept q = true := by
  unfold WeightedOneWayAuto.IsFinal nfaToWeighted
  by_cases h : N.accept q = true <;> simp [h]

/-- Transition support of `nfaToWeighted N`. -/
theorem nfaToWeighted_hasTrans (N : RS59NFA Q α) (q : Q) (a : α) (q' : Q) :
    (nfaToWeighted N).HasTrans q a q' ↔ N.step q a q' = true := by
  unfold WeightedOneWayAuto.HasTrans nfaToWeighted
  by_cases h : N.step q a q' = true <;> simp [h]

/-- Runs of `nfaToWeighted N` are exactly the accepting runs of `N`. -/
def nfaRunEquiv (N : RS59NFA Q α) (w : List α) :
    OneWayRun (nfaToWeighted N) w ≃ AcceptingRun N w where
  toFun ρ := ⟨ρ.states, (nfaToWeighted_isInit N _).mp ρ.init_mem,
    fun i => (nfaToWeighted_hasTrans N _ _ _).mp (ρ.step_mem i),
    (nfaToWeighted_isFinal N _).mp ρ.final_mem⟩
  invFun r := ⟨r.state, (nfaToWeighted_isInit N _).mpr r.start_mem,
    fun i => (nfaToWeighted_hasTrans N _ _ _).mpr (r.step_mem i),
    (nfaToWeighted_isFinal N _).mpr r.accept_mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `nfaToWeighted N` is unambiguous iff `N` is an unambiguous NFA. -/
theorem nfaToWeighted_unambiguous_iff (N : RS59NFA Q α) :
    IsUnambiguousOneWay (nfaToWeighted N) ↔ IsUnambiguousNFA N := by
  constructor
  · intro h w
    have := h w
    exact (nfaRunEquiv N w).symm.subsingleton
  · intro h w
    have := h w
    exact (nfaRunEquiv N w).subsingleton

/-- Every run of `nfaToWeighted N` has weight `1`. -/
theorem nfaToWeighted_run_weight (N : RS59NFA Q α) {w : List α}
    (ρ : OneWayRun (nfaToWeighted N) w) : ρ.weight = 1 := by
  have hI := (nfaToWeighted_isInit N _).mp ρ.init_mem
  have hF := (nfaToWeighted_isFinal N _).mp ρ.final_mem
  have hE : OneWayRun.edgeProd (nfaToWeighted N) w ρ.states = 1 := by
    unfold OneWayRun.edgeProd
    refine List.prod_eq_one (fun x hx => ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    have := (nfaToWeighted_hasTrans N _ _ _).mp (ρ.step_mem i)
    simp [nfaToWeighted, this]
  unfold OneWayRun.weight
  rw [hE]
  simp [nfaToWeighted, hI, hF]

/-- For an unambiguous NFA, the behavior of `nfaToWeighted N` is the indicator of acceptance. -/
theorem nfaToWeighted_behavior [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α)
    (hN : IsUnambiguousNFA N) (w : List α) :
    ((nfaToWeighted N).behavior w = 1 ↔ N.accepts w) := by
  rw [accepts_iff_nonempty_acceptingRun]
  constructor
  · intro h
    by_contra hne
    have he : IsEmpty (OneWayRun (nfaToWeighted N) w) :=
      ⟨fun ρ => hne ⟨nfaRunEquiv N w ρ⟩⟩
    rw [WeightedOneWayAuto.behavior_eq_zero _ he] at h
    exact absurd (congrArg BoolWeight.val h) (by decide)
  · rintro ⟨r⟩
    rw [WeightedOneWayAuto.behavior_eq_of_unambig_run ((nfaToWeighted_unambiguous_iff N).mpr hN)
      ((nfaRunEquiv N w).symm r), nfaToWeighted_run_weight]

end OneWayBridge

/-- **Boolean Theorem 1 (Hopcroft–Ullman):** every unambiguous NFA is recognized by a
deterministic finite two-way automaton over the Boolean semiring. -/
theorem ufa_to_det2wa {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] (N : RS59NFA Q α)
    (hN : IsUnambiguousNFA N) :
    ∃ (S : Type) (_ : Fintype S) (D : WeightedTwoWayAuto BoolWeight S α),
      IsDeterministic D ∧ ∀ w, (D.behaviorOfUnambig w = 1 ↔ N.accepts w) := by
  obtain ⟨S, hS, D, hD, hDB⟩ :=
    theorem1_u1wa_to_d2wa (nfaToWeighted N) ((nfaToWeighted_unambiguous_iff N).mpr hN)
  exact ⟨S, hS, D, hD, fun w => by rw [hDB w]; exact nfaToWeighted_behavior N hN w⟩

/-! ## Section 2: One-Step `⊢`-Shift Bridge for Two-Way NFAs -/

section ShiftBridge

variable {Q α : Type}

open Classical in
/-- A `TwoWayNFA` `M` as a weighted two-way automaton over `BoolWeight` in the convention of the
paper: the fresh state `none` starts on cell `1` and steps left onto `⊢` into a start state of
`M`; afterwards the automaton follows `M` (moves off the tape are discarded). -/
noncomputable def shiftedOfTwoWayNFA (M : TwoWayNFA Q α) :
    WeightedTwoWayAuto BoolWeight (Option Q) α where
  init p := if p = none then some 1 else none
  final p := match p with
    | some q => if M.accept q = true then some 1 else none
    | none => none
  trans p s d p' := match p, p' with
    | none, some q => if M.start q = true ∧ d = .L ∧ s ≠ .leftEnd then some 1 else none
    | some q, some q' =>
        if M.step q s q' d = true ∧ ¬ (s = .leftEnd ∧ d = .L) ∧ ¬ (s = .rightEnd ∧ d = .R) then
          some 1
        else none
    | _, _ => none
  endmark_left_wf p q := by
    cases p <;> cases q <;> simp
  endmark_right_wf p q := by
    cases p <;> cases q <;> simp

/-- Transitions of `shiftedOfTwoWayNFA M` out of the pre-state. -/
theorem shifted_hasTrans_none (M : TwoWayNFA Q α) {s : TapeSym α} {d : Dir} {p' : Option Q}
    (h : (shiftedOfTwoWayNFA M).HasTrans none s d p') :
    ∃ q, p' = some q ∧ M.start q = true ∧ d = .L := by
  cases p' with
  | none => simp [WeightedTwoWayAuto.HasTrans, shiftedOfTwoWayNFA] at h
  | some q =>
      simp only [WeightedTwoWayAuto.HasTrans, shiftedOfTwoWayNFA] at h
      split at h
      · rename_i hc
        exact ⟨q, rfl, hc.1, hc.2.1⟩
      · simp at h

/-- Transitions of `shiftedOfTwoWayNFA M` between states of `M`. -/
theorem shifted_hasTrans_some (M : TwoWayNFA Q α) {q : Q} {s : TapeSym α} {d : Dir}
    {p' : Option Q} (h : (shiftedOfTwoWayNFA M).HasTrans (some q) s d p') :
    ∃ q', p' = some q' ∧ M.step q s q' d = true := by
  cases p' with
  | none => simp [WeightedTwoWayAuto.HasTrans, shiftedOfTwoWayNFA] at h
  | some q' =>
      simp only [WeightedTwoWayAuto.HasTrans, shiftedOfTwoWayNFA] at h
      split at h
      · rename_i hc
        exact ⟨q', rfl, hc.1⟩
      · simp at h

/-- The tape cell `pos ≤ |w| + 1` of `fullTape w`, read through `tapeAt`. -/
theorem fullTape_getElem (w : List α) {pos : ℕ} (h : pos < (TwoWayDFA.fullTape w).length) :
    (TwoWayDFA.fullTape w)[pos] = tapeAt w pos :=
  (tapeAt_eq_fullTape w (by rw [TwoWayDFA.fullTape_length] at h; omega)).symm

/-- `tapeAt w pos = ⊢` only on cell `0`. -/
theorem tapeAt_eq_leftEnd (w : List α) {pos : ℕ} (h : tapeAt w pos = .leftEnd) : pos = 0 := by
  cases pos with
  | zero => rfl
  | succ i =>
      simp only [tapeAt] at h
      split at h <;> simp at h

/-- `tapeAt w pos = ⊣` only on cells `≥ |w| + 1`. -/
theorem tapeAt_eq_rightEnd (w : List α) {pos : ℕ} (h : tapeAt w pos = .rightEnd) :
    w.length + 1 ≤ pos := by
  cases pos with
  | zero => simp [tapeAt] at h
  | succ i =>
      simp only [tapeAt] at h
      split at h
      · simp at h
      · rename_i hn
        have := List.getElem?_eq_none_iff.mp hn
        omega

/-- A computation of `M` on `⊢ w ⊣` is a chain of `shiftedOfTwoWayNFA M`. -/
theorem tapeReach_to_reach (M : TwoWayNFA Q α) (w : List α) {t : ℕ} {q₁ q₂ : Q} {p₁ p₂ : ℕ}
    (h : M.TapeReach (TwoWayDFA.fullTape w) t q₁ p₁ q₂ p₂) :
    Reach (shiftedOfTwoWayNFA M) w (fun _ => True) (some q₁, p₁) (some q₂, p₂) 1 := by
  induction h with
  | zero _ => exact Reach.refl trivial
  | @step t q q₁' q₂' pos pos₁ pos₂ hst _ ih =>
      obtain ⟨hpos, hpos₁, hdir⟩ := hst
      rw [fullTape_getElem w hpos] at hdir
      have hlen := TwoWayDFA.fullTape_length w
      have hguard : ∀ d, M.step q (tapeAt w pos) q₁' d = true → stepRel pos d pos₁ →
          (shiftedOfTwoWayNFA M).trans (some q) (tapeAt w pos) d (some q₁') = some 1 := by
        intro d hs hr
        simp only [shiftedOfTwoWayNFA]
        rw [ite_eq_left]
        refine ⟨hs, fun ⟨hl, hd⟩ => ?_, fun ⟨hr', hd⟩ => ?_⟩
        · subst hd
          have := tapeAt_eq_leftEnd w hl
          exact absurd hr.1 (by omega)
        · subst hd
          have := tapeAt_eq_rightEnd w hr'
          simp only [stepRel] at hr
          omega
      rcases hdir with ⟨hs, hp⟩ | ⟨hs, hp0, hp⟩
      · have hr : stepRel pos .R pos₁ := hp
        exact (Reach.single (c := (some q, pos)) (c'' := (some q₁', pos₁)) .R trivial hr
          (hguard .R hs hr) trivial).trans' ih (one_mul 1)
      · have hr : stepRel pos .L pos₁ := ⟨hp0, by omega⟩
        exact (Reach.single (c := (some q, pos)) (c'' := (some q₁', pos₁)) .L trivial hr
          (hguard .L hs hr) trivial).trans' ih (one_mul 1)

/-- In a run of `shiftedOfTwoWayNFA M`, every configuration after the first is a configuration of
`M` reached from a start state on cell `0`. -/
theorem shifted_run_configs (M : TwoWayNFA Q α) {w : List α}
    (ρ : TwoWayRun (shiftedOfTwoWayNFA M) w) (hlen : 1 < ρ.configs.length) :
    ∃ q₀, M.start q₀ = true ∧ ∀ j (hj : j < ρ.configs.length), 1 ≤ j →
      ∃ q t, ρ.configs[j] = (some q, (ρ.configs[j]).2) ∧
        M.TapeReach (TwoWayDFA.fullTape w) t q₀ 0 q (ρ.configs[j]).2 := by
  have h0 : ρ.configs[0] = (none, 1) := by
    have hh := ρ.head_init
    have hp := ρ.head_pos
    rw [List.head_eq_getElem] at hh hp
    simp only [WeightedTwoWayAuto.IsInit, shiftedOfTwoWayNFA] at hh
    split at hh
    · rename_i hn
      exact Prod.ext hn hp
    · simp at hh
  obtain ⟨d₀, hr₀, ht₀⟩ := ρ.valid_steps 0 hlen
  rw [h0] at hr₀ ht₀
  obtain ⟨q₀, hq₀, hs₀, rfl⟩ := shifted_hasTrans_none M ht₀
  have hpos₀ : ρ.configs[1].2 = 0 := by
    have h : ρ.configs[1].2 + 1 = 1 := hr₀.2
    omega
  refine ⟨q₀, hs₀, fun j hj hj1 => ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · refine ⟨q₀, 0, Prod.ext hq₀ rfl, ?_⟩
        rw [hpos₀]
        exact TwoWayNFA.TapeReach.zero (by simp)
      · obtain ⟨q, t, hq, hreach⟩ := ih (by omega) hjpos
        obtain ⟨d, hr, ht⟩ := ρ.valid_steps j hj
        rw [hq] at ht hr
        obtain ⟨q', hq', hs'⟩ := shifted_hasTrans_some M ht
        refine ⟨q', t + 1, Prod.ext hq' rfl, hreach.trans ?_⟩
        have hle := ρ.pos_le_at (j + 1) hj
        have hle' := ρ.pos_le_at j (by omega)
        have hflen := TwoWayDFA.fullTape_length w
        refine TwoWayNFA.TapeReach.step ⟨by omega, by omega, ?_⟩ (TwoWayNFA.TapeReach.zero
          (by omega))
        rw [fullTape_getElem]
        cases d with
        | L => exact Or.inr ⟨hs', hr.1, by have := hr.2; omega⟩
        | R => exact Or.inl ⟨hs', hr⟩

/-- **`⊢`-shift bridge:** `shiftedOfTwoWayNFA M` has a run on `w` iff `M` accepts `w`. -/
theorem shiftedOfTwoWayNFA_run_iff (M : TwoWayNFA Q α) (w : List α) :
    Nonempty (TwoWayRun (shiftedOfTwoWayNFA M) w) ↔ M.accepts w := by
  constructor
  · rintro ⟨ρ⟩
    have hlen : 1 < ρ.configs.length := by
      by_contra hle
      have h1 : ρ.configs.length = 1 := by
        have := List.length_pos_of_ne_nil ρ.nonempty
        omega
      have hf := ρ.last_final
      have hh := ρ.head_init
      rw [List.getLast_eq_getElem] at hf
      rw [List.head_eq_getElem] at hh
      simp only [h1, Nat.sub_self] at hf
      simp only [WeightedTwoWayAuto.IsInit, WeightedTwoWayAuto.IsFinal,
        shiftedOfTwoWayNFA] at hh hf
      split at hh
      · rename_i hn
        rw [hn] at hf
        simp at hf
      · simp at hh
    obtain ⟨q₀, hs₀, hall⟩ := shifted_run_configs M ρ hlen
    have hl : ρ.configs.length - 1 < ρ.configs.length := by omega
    obtain ⟨qf, t, hq, hreach⟩ := hall _ hl (by omega)
    have hlast := ρ.last_pos
    have hfin := ρ.last_final
    rw [List.getLast_eq_getElem] at hlast hfin
    rw [hlast] at hreach
    rw [hq] at hfin
    simp only [WeightedTwoWayAuto.IsFinal, shiftedOfTwoWayNFA] at hfin
    split at hfin
    · rename_i hacc
      exact ⟨t, q₀, qf, hs₀, hreach, hacc⟩
    · simp at hfin
  · rintro ⟨t, q₀, qf, hs₀, hreach, hacc⟩
    have hpre : Reach (shiftedOfTwoWayNFA M) w (fun _ => True) (none, 1) (some q₀, 0) 1 := by
      refine Reach.single .L trivial ⟨Nat.one_pos, rfl⟩ ?_ trivial
      simp only [shiftedOfTwoWayNFA]
      rw [ite_eq_left]
      refine ⟨hs₀, rfl, fun h => ?_⟩
      exact absurd (tapeAt_eq_leftEnd w h) (by omega)
    obtain ⟨ρ, -⟩ := (hpre.trans (tapeReach_to_reach M w hreach)).toRun (i := 1) (f := 1)
      (by simp [shiftedOfTwoWayNFA]) (by simp [shiftedOfTwoWayNFA, hacc])
    exact ⟨ρ⟩

end ShiftBridge

/-! ## Section 3: Atlas -/

/-- **Carnino–Lombardy atlas.** Lemma 1 (reduced runs), Proposition 2 (`δ`-local in-coverings),
Proposition 5 (`U2WA → U1WA` over commutative semirings), Theorem 1 (`U1WA → D2WA` over every
semiring), Corollary 1 (`U2WA = D2WA = U1WA` over commutative semirings), the exact count
`|Q₂| = n · 3^{n-1}` of Remark 1, the printed `⊣`-move counterexample (NC7), the Section 3.2
separation over the non-commutative semiring of languages, and the Boolean bridges. -/
theorem carninoL14_weighted_two_way_atlas :
    (∀ {K Q α : Type} (A : WeightedTwoWayAuto K Q α) (w : List α) (ρ : TwoWayRun A w),
      ∃ ρ' : TwoWayRun A w, ρ'.IsReduced ∧ ρ'.configs.length ≤ ρ.configs.length) ∧
    (∀ {K R α : Type} (B : WeightedTwoWayAuto K R α),
      IsDeltaLocal (localInCovering B) ∧ IsInCovering (localInCovering B) B localProj) ∧
    (∀ {K Q α : Type} [CommSemiring K] [Fintype Q] [DecidableEq Q]
      (A : WeightedTwoWayAuto K Q α), IsUnambiguousTwoWay A →
      ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (B : WeightedOneWayAuto K R α),
        IsUnambiguousOneWay B ∧ ∀ w, B.behavior w = A.behaviorOfUnambig w) ∧
    (∀ {K Q α : Type} [Semiring K] [Fintype Q] [DecidableEq Q] [Fintype α]
      (B : WeightedOneWayAuto K Q α), IsUnambiguousOneWay B →
      ∃ (S : Type) (_ : Fintype S) (D : WeightedTwoWayAuto K S α),
        IsDeterministic D ∧ ∀ w, D.behaviorOfUnambig w = B.behavior w) ∧
    (∀ {K α : Type} [CommSemiring K] [Fintype α] (f : List α → K),
      (RealizedByU2WA K α f ↔ RealizedByD2WA K α f) ∧
        (RealizedByD2WA K α f ↔ RealizedByU1WA K α f)) ∧
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q],
      Fintype.card {XY : Finset Q × Finset Q // (XY.1 ∩ XY.2).card = 1} =
        Fintype.card Q * 3 ^ (Fintype.card Q - 1)) ∧
    IsEmpty (TwoWayRun (detTwoWayPrintedEndMove (chainAuto (3 : ℕ) 5)) [false, true]) ∧
    (detTwoWayOfUnambig (chainAuto (3 : ℕ) 5)).behaviorOfUnambig [false, true] = 15 ∧
    (IsDeterministic sepDet2WA ∧ ∀ w : List Unit, sepDet2WA.behaviorOfUnambig w = xnyn w.length) ∧
    (¬ ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R)
      (B : WeightedOneWayAuto LangSemiring R Unit), ∀ w : List Unit, B.behavior w = xnyn w.length) ∧
    (∀ {Q α : Type} (M : TwoWayNFA Q α) (w : List α),
      Nonempty (TwoWayRun (shiftedOfTwoWayNFA M) w) ↔ M.accepts w) ∧
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q],
      Fintype.card (CrossingTable Q) = (Fintype.card Q + 1) ^ (Fintype.card Q + 1)) :=
  ⟨fun _ _ ρ => ρ.exists_reduced_run,
    fun B => ⟨(prop2_localInCovering B).1, (prop2_localInCovering B).2.1⟩,
    fun A hU => prop5_u2wa_to_u1wa A hU,
    fun B hU => theorem1_u1wa_to_d2wa B hU,
    fun f => corollary1_u2wa_eq_d2wa f,
    remark1_card_Q2,
    (nc7_printed_end_move_rejects 3 5).1,
    (theorem1_six_semirings).1,
    sepDet2WA_realizes_xnyn,
    no_finite_1wa_xnyn,
    fun M w => shiftedOfTwoWayNFA_run_iff M w,
    fun {Q} => crossingTable_card Q⟩

end PNP.CarninoL14
