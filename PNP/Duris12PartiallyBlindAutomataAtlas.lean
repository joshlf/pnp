/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Duris12NLAndEndmarkerSepTheorem
import PNP.MF71AutomataSuccinctnessCore
import PNP.RS59DecisionAndSeparationTheorem
import PNP.RS59FiniteAutomataCore

/-!
# Partially Blind Automata Atlas (Ďuriš 2012)

Bridges and a master summary for the formalization of Pavol Ďuriš, *"On Computational Power of
Partially Blind Automata"* (ECCC TR11-107; *J. Appl. Math. Stat. Inform.* 8(1), 2012,
`doi:10.2478/v10294-012-0003-5`).

1. **Rabin–Scott bridges.** The saturating head movement of the partially blind model is the
   `TwoHeadDFA.advancePos` of the Rabin–Scott two-head automata; every `RS59DFA` language is
   accepted by a partially blind two-head automaton; and the Rabin–Scott separating language
   `langAnBn` is accepted by a *partially blind* two-head automaton, is not accepted by any
   finite automaton, and has a Kleene star outside every partially blind class (Theorem 7).
2. **Succinctness bridge.** A Mathlib `DFA` with `dfaSize` states is simulated by a partially
   blind two-head automaton with twice as many states.
3. **Two-head bridge.** Every nondeterministic partially blind two-head automaton is an ordinary
   two-head automaton (`TwoHeadNFA`), so Theorem 9 separates ordinary two-head automata from
   partially blind automata with any number of heads.
4. **Boundary witnesses.** The overflow word `a₁ a₁ a₂ a₂ #` is not in `J₂`; words of `J_k` have
   length `≡ 1 (mod 2k)`; the halting complement automaton accepts every input of an automaton
   that loops forever on its blind head, using exactly `|Q|² + 2` states.
5. **Master theorem** `duris12_partially_blind_automata_atlas` collecting Theorems 1–10.
-/

namespace PNP.Duris12PartiallyBlindAutomataAtlas

open PNP.Duris12PartiallyBlindModelCore
open PNP.Duris12HeadHierarchyAndClosureCore
open PNP.Duris12NLAndEndmarkerSepTheorem
open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem

/-! ## Section 1: Rabin–Scott Bridges -/

/-- On the tape `w$`, the head movement of the partially blind model is the saturating
`advancePos` of the Rabin–Scott two-head automata. -/
theorem advance_eq_advancePos {n p : ℕ} (hp : p ≤ n) (d : Bool) :
    advance n p d = TwoHeadDFA.advancePos n p d := by
  cases d with
  | false =>
    rw [advance_false]
    rfl
  | true =>
    rcases Nat.lt_or_eq_of_le hp with hlt | heq
    · rw [advance_true_lt hlt]
      show p + 1 = min (p + 1) n
      omega
    · rw [advance_of_le (Nat.le_of_eq heq.symm)]
      show p = min (p + 1) n
      omega

/-- `RS59DFA` evaluation is a left fold. -/
theorem rs59_evalFrom_eq_foldl {Q α : Type} (A : RS59DFA Q α) (q : Q) (w : List α) :
    A.evalFrom q w = w.foldl A.step q := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (A.step q a)

/-- With unit weights the weighted length is the length. -/
theorem wsum_one {α : Type} (w : List α) : wsum (fun _ : α => (1 : Fin 2)) w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : wsum (fun _ : α => (1 : Fin 2)) (a :: w) =
        1 + wsum (fun _ : α => (1 : Fin 2)) w := by
      simp [wsum]
    rw [h, ih, List.length_cons]
    omega

/-- **Finite automata are partially blind automata.** Every `RS59DFA` language is accepted by a
deterministic partially blind two-head automaton (the blind head simply follows the read
head). -/
theorem rs59DFA_inDPBFA {Q α : Type} [Fintype Q] (A : RS59DFA Q α) :
    InDPBFA 1 ({w | A.accepts w} : Language α) := by
  have h := (wlMachine A.step A.start {q | A.accept q = true} 1 (fun _ => 1) 0).inDPBFA
  have hL : (wlMachine A.step A.start {q | A.accept q = true} 1 (fun _ => 1) 0).toNPBFA.language =
      ({w | A.accepts w} : Language α) := by
    ext w
    rw [NPBFA.mem_language, wl_accepts_iff, wsum_one]
    show (w.foldl A.step A.start ∈ {q | A.accept q = true} ∧ 0 + w.length = w.length) ↔
      A.accept (A.evalFrom A.start w) = true
    rw [rs59_evalFrom_eq_foldl]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_add _⟩⟩
  rw [hL, Fintype.card_unit] at h
  exact h

/-- **The Rabin–Scott separating language is partially blind.** `langAnBn = {aⁿ bⁿ}` is accepted
by a deterministic partially blind two-head automaton, by no one-way finite automaton, and its
Kleene star is accepted by no nondeterministic partially blind multihead automaton. -/
theorem rs59_langAnBn_partially_blind :
    InDPBFA 1 ({w | langAnBn w} : Language Bool) ∧ ¬ RecognizedBy1DFA langAnBn ∧
      ∀ b, ¬ InNPBFA b (KStar.kstar ({w | langAnBn w} : Language Bool)) :=
  ⟨anbn_inDPBFA, rs59_two_head_separation.2.2.2.2.2, kstar_anbn_not_inNPBFA⟩

/-! ## Section 2: Succinctness Bridge -/

/-- A Mathlib `DFA` with `dfaSize D` states is simulated by a deterministic partially blind
two-head automaton with `2 · dfaSize D` states. -/
theorem mathlib_dfa_partially_blind {α σ : Type} [Fintype σ] (D : DFA α σ) :
    ∃ (Q : Type) (_ : Fintype Q) (M : DPBFA Q Unit α),
      Fintype.card Q = MF71AutomataSuccinctnessCore.dfaSize D * 2 ∧
      M.toNPBFA.language = D.accepts := by
  refine ⟨σ × Fin 2, inferInstance, wlMachine D.step D.start D.accept 1 (fun _ => 1) 0, ?_, ?_⟩
  · simp [MF71AutomataSuccinctnessCore.dfaSize]
  · ext w
    rw [NPBFA.mem_language, wl_accepts_iff, wsum_one]
    show (w.foldl D.step D.start ∈ D.accept ∧ 0 + w.length = w.length) ↔
      w.foldl D.step D.start ∈ D.accept
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.zero_add _⟩⟩

/-! ## Section 3: Two-Head Bridge -/

/-- A nondeterministic partially blind two-head automaton viewed as an ordinary two-head
automaton whose second head only tests for the endmarker. -/
def toTwoHeadNFA {Q α : Type} (M : NPBFA Q Unit α) : TwoHeadNFA Q α where
  start := M.start
  accept := M.accept
  step := fun q s₁ s₂ =>
    {x | ∃ y ∈ M.step q s₁ (fun _ => s₂.isNone), x = (y.1, y.2.1, y.2.2 ())}

/-- Dropping up to a moved head position is taking a tail. -/
theorem drop_advance {α : Type} (u : List α) (p : ℕ) (d : Bool) :
    u.drop (advance u.length p d) = if d = true then (u.drop p).tail else u.drop p := by
  cases d with
  | false =>
    rw [advance_false]
    rfl
  | true =>
    by_cases hp : p < u.length
    · rw [advance_true_lt hp, List.tail_drop]
      rfl
    · rw [advance_of_le (Nat.le_of_not_lt hp), List.drop_eq_nil_of_le (Nat.le_of_not_lt hp)]
      rfl

/-- The suffix configuration of a positional configuration. -/
def suffixCfg {Q α : Type} (u : List α) (c : Cfg Q Unit) : Q × List α × List α :=
  (c.state, u.drop c.read, u.drop (c.blind ()))

/-- The endmarker test of the blind head, in suffix form. -/
theorem atEnd_eq_isNone {Q α : Type} (u : List α) (c : Cfg Q Unit) :
    c.atEnd u.length = fun _ => (u.drop (c.blind ())).head?.isNone := by
  funext i
  show decide (u.length ≤ c.blind ()) = (u.drop (c.blind ())).head?.isNone
  rw [List.head?_drop]
  by_cases hb : u.length ≤ c.blind ()
  · rw [List.getElem?_eq_none_iff.mpr hb, decide_eq_true hb]
    rfl
  · rw [List.getElem?_eq_getElem (Nat.lt_of_not_le hb), decide_eq_false hb]
    rfl

/-- Steps of a partially blind two-head automaton are steps of its two-head view. -/
theorem toTwoHeadNFA_step {Q α : Type} (M : NPBFA Q Unit α) (u : List α) (c : Cfg Q Unit)
    (c' : Q × List α × List α) :
    (toTwoHeadNFA M).Step (suffixCfg u c) c' ↔ ∃ d, M.Step u c d ∧ c' = suffixCfg u d := by
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨c.move u.length y, ⟨y, ?_, rfl⟩, ?_⟩
    · rw [atEnd_eq_isNone, ← List.head?_drop]
      exact hy
    · show (y.1, _, _) = (y.1, u.drop (advance u.length c.read y.2.1),
        u.drop (advance u.length (c.blind ()) (y.2.2 ())))
      rw [drop_advance, drop_advance]
      rfl
  · rintro ⟨d, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(y.1, y.2.1, y.2.2 ()), ⟨y, ?_, rfl⟩, ?_⟩
    · have hy' := hy
      rw [atEnd_eq_isNone, ← List.head?_drop] at hy'
      exact hy'
    · show (y.1, u.drop (advance u.length c.read y.2.1),
        u.drop (advance u.length (c.blind ()) (y.2.2 ()))) = (y.1, _, _)
      rw [drop_advance, drop_advance]
      rfl

/-- **Partially blind two-head automata are two-head automata:** the two-head view accepts the
same language. -/
theorem toTwoHeadNFA_language {Q α : Type} (M : NPBFA Q Unit α) :
    (toTwoHeadNFA M).language = M.language := by
  ext u
  have hfin : ∀ c : Cfg Q Unit, M.Final u c ↔
      ((suffixCfg u c).1 ∈ (toTwoHeadNFA M).accept ∧ (suffixCfg u c).2.1 = [] ∧
        (suffixCfg u c).2.2 = []) := by
    intro c
    show (c.state ∈ M.accept ∧ u.length ≤ c.read ∧ ∀ i : Unit, u.length ≤ c.blind i) ↔
      (c.state ∈ M.accept ∧ u.drop c.read = [] ∧ u.drop (c.blind ()) = [])
    rw [List.drop_eq_nil_iff, List.drop_eq_nil_iff]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2 ()⟩, fun h => ⟨h.1, h.2.1, fun _ => h.2.2⟩⟩
  have hinit : suffixCfg u M.init = ((toTwoHeadNFA M).start, u, u) := rfl
  constructor
  · rintro ⟨c', hr, hf⟩
    have key : ∀ a b : Q × List α × List α, Relation.ReflTransGen (toTwoHeadNFA M).Step a b →
        ∀ c : Cfg Q Unit, a = suffixCfg u c → ∃ d, M.Reaches u c d ∧ b = suffixCfg u d := by
      intro a b hab
      induction hab with
      | refl => exact fun c hc => ⟨c, .refl, hc⟩
      | tail _ hs ih =>
        intro c hc
        obtain ⟨d, hd, rfl⟩ := ih c hc
        obtain ⟨d', hd', rfl⟩ := (toTwoHeadNFA_step M u d _).mp hs
        exact ⟨d', Relation.ReflTransGen.tail hd hd', rfl⟩
    obtain ⟨d, hd, rfl⟩ := key _ _ hr M.init hinit.symm
    exact ⟨d, hd, (hfin d).mpr hf⟩
  · rintro ⟨d, hr, hf⟩
    have key : ∀ c e : Cfg Q Unit, M.Reaches u c e →
        Relation.ReflTransGen (toTwoHeadNFA M).Step (suffixCfg u c) (suffixCfg u e) := by
      intro c e hce
      induction hce with
      | refl => exact .refl
      | tail _ hs ih =>
        exact Relation.ReflTransGen.tail ih ((toTwoHeadNFA_step M u _ _).mpr ⟨_, hs, rfl⟩)
    exact ⟨suffixCfg u d, hinit ▸ key _ _ hr, (hfin d).mp hf⟩

/-- **Theorem 9 as a separation of two-head automata from partially blind automata.** Every
nondeterministic partially blind two-head language is a two-head language, while `L₂` is a
two-head language outside every nondeterministic partially blind class. -/
theorem duris12_two_head_separation :
    (∀ {Q α : Type} (M : NPBFA Q Unit α), ∃ T : TwoHeadNFA Q α, T.language = M.language) ∧
    (∃ T : TwoHeadNFA L2State (Option Bool), T.language = L2) ∧ ∀ b, ¬ InNPBFA b L2 :=
  ⟨fun M => ⟨toTwoHeadNFA M, toTwoHeadNFA_language M⟩, ⟨l2NFA, l2NFA_language⟩, L2_not_inNPBFA⟩

/-! ## Section 4: Boundary Witnesses -/

/-- **Overflow witness.** The word `a₁ a₁ a₂ a₂ #` is not in `J₂` (`2k (l₁ + m₁) = 8 > |w| - 1`):
an automaton that lets a blind head saturate on the endmarker without the overflow guard would
accept it. -/
theorem duris12_overflow_word_not_mem :
    ([some 0, some 0, some 1, some 1, none] : List (JSym 2)) ∉ J 2 := by
  intro h
  have h0 := ((mem_J_iff 2 _).mp h).2 0 (by decide)
  exact absurd h0 (by decide)

/-- **Divisibility guard.** Every word of `J_k` (`k ≥ 1`) has length `2kM + 1` for some `M`, so
the length slices used in the lower bound of Theorem 1 must satisfy `2k ∣ n - 1`. -/
theorem duris12_J_length {k : ℕ} (hk : 1 ≤ k) {w : List (JSym k)} (h : w ∈ J k) :
    ∃ M, w.length = 2 * k * M + 1 := by
  obtain ⟨l, m, -, hlm⟩ := h
  exact ⟨l 0 + m 0, (hlm 0 hk).symm⟩

/-- A one-state automaton that commands its blind head to move forever and never accepts. -/
def loopMachine : DPBFA Unit Unit Bool :=
  ⟨(), ∅, fun _ _ _ => some ((), false, fun _ => true)⟩

/-- **Halting complementation witness.** The complement automaton of `loopMachine`, which keeps
commanding a blind head that sits on the endmarker, halts and accepts on every input, and has
`|Q|² + 2 = 3` states. -/
theorem duris12_compl_halts_on_loop :
    loopMachine.compl.toNPBFA.language = ⊤ ∧ Fintype.card (DPBFA.ComplState Unit) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [DPBFA.compl_language]
    ext w
    constructor
    · exact fun _ => trivial
    · rintro - ⟨c, -, hf⟩
      exact hf.1
  · rw [DPBFA.card_complState]
    rfl

/-! ## Section 5: Master Theorem -/

/-- **Master theorem (Ďuriš, *On Computational Power of Partially Blind Automata*).**
With `b` the number of blind heads (`k = b + 1` heads):

1. *Theorem 1:* `J_k` is accepted with `k + 1` heads deterministically but not with `k` heads
   nondeterministically, for all `k ≥ 1`;
2. *Theorem 2:* both head hierarchies are strict at every level;
3. *Theorem 3:* the nondeterministic multihead family is closed under union and intersection but
   not under complementation;
4. *Theorem 4:* the deterministic multihead family is closed under union, intersection and
   complementation (the complement automaton has `|Q|² + 2` states);
5. *Theorems 5 and 6:* for `b ≥ 1`, neither class is closed under intersection and the
   deterministic class is not closed under union;
6. *Theorem 7:* for `b ≥ 1`, the nondeterministic class is not closed under Kleene star;
7. *Theorem 8:* for `b ≥ 1`, the deterministic class is not closed under reversal;
8. *Theorem 9:* `L₂` is accepted by a two-head automaton but by no partially blind automaton;
9. *Theorem 10:* for `b ≥ 3`, the endmarker strictly increases the power of deterministic
   partially blind automata. -/
theorem duris12_partially_blind_automata_atlas :
    (∀ k, 1 ≤ k → InDPBFA k (J k) ∧ ¬ InNPBFA (k - 1) (J k)) ∧
    (∀ b, (InDPBFA (b + 1) (J (b + 1)) ∧ ¬ InDPBFA b (J (b + 1))) ∧
      (InNPBFA (b + 1) (J (b + 1)) ∧ ¬ InNPBFA b (J (b + 1)))) ∧
    (InNPBFAFamily nonPal ∧ ¬ InNPBFAFamily (nonPalᶜ : Language Bool)) ∧
    (∀ {α : Type} (L : Language α), InDPBFAFamily L → InDPBFAFamily Lᶜ) ∧
    (∀ (Q : Type) [Fintype Q], Fintype.card (DPBFA.ComplState Q) = Fintype.card Q ^ 2 + 2) ∧
    (∀ b, 1 ≤ b →
      ¬ (∀ L₁ L₂ : Language (JSym (b + 1)), InNPBFA b L₁ → InNPBFA b L₂ → InNPBFA b (L₁ ⊓ L₂)) ∧
      ¬ (∀ L₁ L₂ : Language (JSym (b + 1)), InDPBFA b L₁ → InDPBFA b L₂ → InDPBFA b (L₁ ⊓ L₂)) ∧
      ¬ (∀ L₁ L₂ : Language (JSym (b + 1)),
        InDPBFA b L₁ → InDPBFA b L₂ → InDPBFA b (L₁ ⊔ L₂))) ∧
    (∀ b, 1 ≤ b → InDPBFA b anbn ∧ ¬ InNPBFA b (KStar.kstar anbn)) ∧
    (∀ b, 1 ≤ b → InDPBFA b L1 ∧ ¬ InDPBFA b L1.reverse) ∧
    ((∃ T : TwoHeadNFA L2State (Option Bool), T.language = L2) ∧ ∀ b, ¬ InNPBFA b L2) ∧
    (∀ b, 3 ≤ b → InDPBFA b L3 ∧
      ∀ {Q ι : Type} [Fintype Q] [Fintype ι] (M : EFDPBFA Q ι (Option Bool)),
        M.sat.toNPBFA.language ≠ L3 ∧ M.strict.toNPBFA.language ≠ L3) :=
  ⟨duris_theorem1, fun b => (duris_theorem2 b).2.2, duris_theorem3.2.2, duris_theorem4.2.2,
    fun Q _ => DPBFA.card_complState Q,
    fun b hb => ⟨(duris_theorem5 b hb).1, (duris_theorem5 b hb).2, duris_theorem6 b hb⟩,
    fun b hb => ⟨(duris_theorem7 b hb).1, (duris_theorem7 b hb).2.1⟩,
    fun b hb => ⟨(duris_theorem8 b hb).1, (duris_theorem8 b hb).2.1⟩,
    duris_theorem9,
    fun b hb => ⟨(duris_theorem10 b hb).1, fun M =>
      ⟨((duris_theorem10 b hb).2 M).2.2.1, ((duris_theorem10 b hb).2 M).2.2.2⟩⟩⟩

end PNP.Duris12PartiallyBlindAutomataAtlas
