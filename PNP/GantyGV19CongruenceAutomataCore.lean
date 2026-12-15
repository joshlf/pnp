/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import PNP.RS59FiniteAutomataCore
import PNP.Moore56SequentialMachineCore
import PNP.GK12DigraphIntervalCore

/-!
# Congruence-Based Automata Constructions Core (Ganty–Gutiérrez–Valero 2019)

Foundational formalization of Sections 2–4 and Appendix A of Pierre Ganty, Elena Gutiérrez, and
Pedro Valero, *"A Congruence-based Perspective on Automata Minimization Algorithms"* (*MFCS 2019*,
LIPIcs 138:77:1–77:14, `doi:10.4230/LIPIcs.MFCS.2019.77`, `arXiv:1906.06194v2`):

1. **Languages, Quotients, Reversal, and NFA Reversal (`RS59NFA.rev`):**
   - Left/right quotients (`leftQuot`, `rightQuot`), language reversal (`revLang`), and full
     `RS59NFA` reversal (`nfaRev`) generalizing `RS59FiniteAutomataCore.reverseNFA` from `RS59DFA`
     to arbitrary `RS59NFA`, together with left/right state languages (`leftLang`, `rightLang`,
     `betweenLang`), `postStart`/`preAccept`, determinism/co-determinism predicates, DFA/NFA
     isomorphisms (`DFAIso`, `NFAIso`), and reachable subset determinization (`reachSubsetDFA`).
2. **Filtered Nonempty-Block Partitions (`SetPartition`) and Congruences (`Lemma 1`):**
   - Formalizes partitions on arbitrary (possibly infinite) sets via nonempty pairwise-disjoint
     covering blocks (`SetPartition`), resolving the empty-block defect in `{A, Aᶜ}` by filtering
     out `∅` (`binaryPartition`), together with the complete lattice of partitions (`refines`,
     `partInf`, `partSInf`, `partSup`, `partSSup`), `IsRightCongruence`, `IsLeftCongruence`, and
     the block-concatenation characterizations of **Lemma 1**.
3. **Congruence Automata `Hr` and `Hl` (`Definitions 2 & 5`, `Remarks 3 & 6`, `Lemmas 4 & 7`):**
   - Builds the DFA `Hr` from a right congruence and the co-DFA `Hl` from a left congruence,
     proving `L(Hr(~^r, L)) = L` (`Lemma 4`) and `L(Hl(~^l, L)) = L` (`Lemma 7`), reachability of
     `Hr` (`Remark 3`), and the co-DFA / non-empty-state property of `Hl` (`Remark 6`).
4. **Language & Automata Congruences, Inline `Lemma 10`, `Min`/`Det` (`Ar`/`Al`), and Minimal DFA:**
   - Defines right/left Nerode congruences (`rightNerodeSetoid`, `leftNerodeSetoid`, **Definition 9**)
     and NFA state congruences (`rightAutoSetoid`, `leftAutoSetoid`, **Definition 11**), proves
     congruence and saturation properties, gives an inline zero-black-box proof of **Lemma 10**
     (de Luca–Varricchio coarsest-right-congruence theorem), constructs `minR`, `minL`, `detR`
     (`Ar`), and `detL` (`Al`) (**Definition 13**), and gives an inline zero-black-box proof of
     quotient-DFA minimality and minimal-DFA uniqueness up to isomorphism.
-/

set_option autoImplicit false

namespace PNP.GantyGV19CongruenceAutomataCore

open PNP.RS59FiniteAutomataCore
open PNP.Moore56SequentialMachineCore
open PNP.GK12DigraphIntervalCore

/-! ## Section 1: Languages, Quotients, Reversal, and NFA Extensions -/

section Languages

variable {α : Type}

/-- Language reversal `L^R = {w^R | w ∈ L}`. -/
def revLang (L : Set (List α)) : Set (List α) :=
  {w | w.reverse ∈ L}

/-- Membership characterization of `revLang`. -/
@[simp] theorem mem_revLang (L : Set (List α)) (w : List α) :
    w ∈ revLang L ↔ w.reverse ∈ L := Iff.rfl

/-- Reversing a language twice returns the original language. -/
@[simp] theorem revLang_revLang (L : Set (List α)) : revLang (revLang L) = L := by
  ext w
  simp [revLang]

/-- Language reversal commutes with complementation. -/
@[simp] theorem revLang_compl (L : Set (List α)) : revLang Lᶜ = (revLang L)ᶜ := by
  ext w
  simp [revLang]

/-- Language reversal is injective and preserves equality. -/
theorem revLang_eq_iff (L₁ L₂ : Set (List α)) : revLang L₁ = revLang L₂ ↔ L₁ = L₂ := by
  constructor
  · intro h
    rw [← revLang_revLang L₁, ← revLang_revLang L₂, h]
  · intro h; rw [h]

/-- Left quotient `u⁻¹L = {x | u ++ x ∈ L}`. -/
def leftQuot (u : List α) (L : Set (List α)) : Set (List α) :=
  {x | u ++ x ∈ L}

/-- Membership characterization of `leftQuot`. -/
@[simp] theorem mem_leftQuot (u : List α) (L : Set (List α)) (x : List α) :
    x ∈ leftQuot u L ↔ u ++ x ∈ L := Iff.rfl

/-- Right quotient `Lu⁻¹ = {x | x ++ u ∈ L}`. -/
def rightQuot (L : Set (List α)) (u : List α) : Set (List α) :=
  {x | x ++ u ∈ L}

/-- Membership characterization of `rightQuot`. -/
@[simp] theorem mem_rightQuot (L : Set (List α)) (u : List α) (x : List α) :
    x ∈ rightQuot L u ↔ x ++ u ∈ L := Iff.rfl

/-- Left quotient by the empty word leaves `L` unchanged. -/
@[simp] theorem leftQuot_nil (L : Set (List α)) : leftQuot [] L = L := by
  ext x; simp

/-- Right quotient by the empty word leaves `L` unchanged. -/
@[simp] theorem rightQuot_nil (L : Set (List α)) : rightQuot L [] = L := by
  ext x; simp

/-- Left quotient over concatenation: `(u ++ x)⁻¹L = x⁻¹(u⁻¹L)`. -/
theorem leftQuot_append (u x : List α) (L : Set (List α)) :
    leftQuot (u ++ x) L = leftQuot x (leftQuot u L) := by
  ext y
  simp [List.append_assoc]

/-- Right quotient over concatenation: `L(x ++ u)⁻¹ = (Lu⁻¹)x⁻¹`. -/
theorem rightQuot_append (L : Set (List α)) (x u : List α) :
    rightQuot L (x ++ u) = rightQuot (rightQuot L u) x := by
  ext y
  simp [List.append_assoc]

/-- Right quotient commutes with complementation: `(L a⁻¹)ᶜ = Lᶜ a⁻¹`. -/
theorem rightQuot_compl (L : Set (List α)) (u : List α) :
    (rightQuot L u)ᶜ = rightQuot Lᶜ u := by
  ext x; simp

/-- Right quotient distributes over intersection. -/
theorem rightQuot_inter (B₁ B₂ : Set (List α)) (u : List α) :
    rightQuot (B₁ ∩ B₂) u = rightQuot B₁ u ∩ rightQuot B₂ u := by
  ext x; simp

/-- Reversal duality for quotients: `(u⁻¹L)^R = L^R (u^R)⁻¹`. -/
theorem revLang_leftQuot (u : List α) (L : Set (List α)) :
    revLang (leftQuot u L) = rightQuot (revLang L) u.reverse := by
  ext x
  simp [revLang, leftQuot, rightQuot]

/-- Reversal duality for quotients: `(Lu⁻¹)^R = (u^R)⁻¹ L^R`. -/
theorem revLang_rightQuot (L : Set (List α)) (u : List α) :
    revLang (rightQuot L u) = leftQuot u.reverse (revLang L) := by
  ext x
  simp [revLang, leftQuot, rightQuot]

/-- Right multiplication of a language by a word `u`: `S · u = {x ++ u | x ∈ S}`. -/
def mulWordRight (S : Set (List α)) (u : List α) : Set (List α) :=
  {y | ∃ x ∈ S, y = x ++ u}

/-- Left multiplication of a language by a word `u`: `u · S = {u ++ x | x ∈ S}`. -/
def mulWordLeft (u : List α) (S : Set (List α)) : Set (List α) :=
  {y | ∃ x ∈ S, y = u ++ x}

/-- Membership in `mulWordRight`. -/
@[simp] theorem mem_mulWordRight (S : Set (List α)) (u y : List α) :
    y ∈ mulWordRight S u ↔ ∃ x ∈ S, y = x ++ u := Iff.rfl

/-- Membership in `mulWordLeft`. -/
@[simp] theorem mem_mulWordLeft (u : List α) (S : Set (List α)) (y : List α) :
    y ∈ mulWordLeft u S ↔ ∃ x ∈ S, y = u ++ x := Iff.rfl

end Languages

section AutomataExtensions

variable {Q Q₁ Q₂ Q₃ α : Type}

/-- Set of words accepted by a `RS59DFA`. -/
def dfaLang (D : RS59DFA Q α) : Set (List α) :=
  {w | D.accepts w}

/-- Membership in `dfaLang D`. -/
@[simp] theorem mem_dfaLang (D : RS59DFA Q α) (w : List α) :
    w ∈ dfaLang D ↔ D.accepts w := Iff.rfl

/-- Right language of state `q` in a `RS59DFA`. -/
def dfaRightLang (D : RS59DFA Q α) (q : Q) : Set (List α) :=
  {w | D.accept (D.evalFrom q w) = true}

/-- Left language `W_{I,S}^D = {w | D.eval w ∈ S}` of a state subset `S` in a `RS59DFA`. -/
def dfaLeftLangSet (D : RS59DFA Q α) (S : Set Q) : Set (List α) :=
  {w | D.eval w ∈ S}

/-- Single-letter preimage `pre_a^D(S) = {q | D.step q a ∈ S}` in a `RS59DFA`. -/
def dfaPreLetter (D : RS59DFA Q α) (a : α) (S : Set Q) : Set Q :=
  {q | D.step q a ∈ S}

/-- Every state of `D` is reachable from `D.start`. -/
def ReachableDFA (D : RS59DFA Q α) : Prop :=
  ∀ q : Q, ∃ w : List α, D.eval w = q

/-- A `RS59DFA` is minimal when every state is reachable and distinct states have distinct right
languages. -/
def IsMinimalDFA (D : RS59DFA Q α) : Prop :=
  ReachableDFA D ∧ ∀ q₁ q₂ : Q, dfaRightLang D q₁ = dfaRightLang D q₂ → q₁ = q₂

/-- Set of words accepted by a `RS59NFA`. -/
def nfaLang (N : RS59NFA Q α) : Set (List α) :=
  {w | N.accepts w}

/-- Membership in `nfaLang N`. -/
@[simp] theorem mem_nfaLang (N : RS59NFA Q α) (w : List α) :
    w ∈ nfaLang N ↔ N.accepts w := Iff.rfl

/-- Language `W_{S,T}^N` of words driving `N` from some state in `S` to some state in `T`. -/
def nfaBetweenLang (N : RS59NFA Q α) (S T : Set Q) : Set (List α) :=
  {w | ∃ q ∈ S, ∃ q' ∈ T, N.reaches q w q'}

/-- Left language `W_{I,q}^N` of state `q` in `N`. -/
def nfaLeftLang (N : RS59NFA Q α) (q : Q) : Set (List α) :=
  {w | ∃ q₀, N.start q₀ = true ∧ N.reaches q₀ w q}

/-- Right language `W_{q,F}^N` of state `q` in `N`. -/
def nfaRightLang (N : RS59NFA Q α) (q : Q) : Set (List α) :=
  {w | ∃ qf, N.reaches q w qf ∧ N.accept qf = true}

/-- `N.nfaLang` equals `W_{I, F}^N`. -/
theorem nfaLang_eq_between (N : RS59NFA Q α) :
    nfaLang N = nfaBetweenLang N {q | N.start q = true} {q | N.accept q = true} := by
  ext w
  simp only [nfaLang, nfaBetweenLang, RS59NFA.accepts, Set.mem_ofPred_eq]
  exact ⟨fun ⟨q₀, q₁, h0, hr, ha⟩ => ⟨q₀, h0, q₁, ha, hr⟩,
    fun ⟨q₀, h0, q₁, ha, hr⟩ => ⟨q₀, q₁, h0, hr, ha⟩⟩

/-- `nfaLeftLang` for a `dfaToNFA D` coincides with `dfaLeftLangSet D {q}`. -/
theorem dfaToNFA_leftLang [DecidableEq Q] (D : RS59DFA Q α) (q : Q) :
    nfaLeftLang (RS59NFA.dfaToNFA D) q = dfaLeftLangSet D {q} := by
  ext w
  simp only [nfaLeftLang, dfaLeftLangSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q₀, h0, hreach⟩
    have hq0 : q₀ = D.start := by simpa [RS59NFA.dfaToNFA] using h0
    subst hq0
    exact (RS59NFA.dfaToNFA_reaches D D.start w q).mp hreach
  · intro hw
    exact ⟨D.start, by simp [RS59NFA.dfaToNFA],
      (RS59NFA.dfaToNFA_reaches D D.start w q).mpr hw⟩

/-- `nfaRightLang` for a `dfaToNFA D` coincides with `dfaRightLang D q`. -/
theorem dfaToNFA_rightLang [DecidableEq Q] (D : RS59DFA Q α) (q : Q) :
    nfaRightLang (RS59NFA.dfaToNFA D) q = dfaRightLang D q := by
  ext w
  simp only [nfaRightLang, dfaRightLang, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hreach, hacc⟩
    have hev : D.evalFrom q w = qf := (RS59NFA.dfaToNFA_reaches D q w qf).mp hreach
    simpa [RS59NFA.dfaToNFA, hev] using hacc
  · intro hacc
    exact ⟨D.evalFrom q w, (RS59NFA.dfaToNFA_reaches D q w _).mpr rfl, hacc⟩

/-- General NFA reversal `N^R` generalizing `RS59FiniteAutomataCore.reverseNFA` to arbitrary
`RS59NFA`: reverses every transition edge and swaps `start` and `accept`. -/
def nfaRev (N : RS59NFA Q α) : RS59NFA Q α where
  start := N.accept
  step := fun q a q' => N.step q' a q
  accept := N.start

/-- Reversing an NFA twice returns the original NFA. -/
@[simp] theorem nfaRev_nfaRev (N : RS59NFA Q α) : nfaRev (nfaRev N) = N := rfl

/-- On a deterministic automaton `A`, `nfaRev (dfaToNFA A)` coincides with `reverseNFA A`. -/
theorem nfaRev_dfaToNFA [DecidableEq Q] (A : RS59DFA Q α) :
    nfaRev (RS59NFA.dfaToNFA A) = RS59NFA.reverseNFA A := rfl

/-- Reversing a `RS59NFA` reverses reachability paths: `N^R` reaches `q'` from `q` on `w` iff
`N` reaches `q` from `q'` on `w.reverse`. -/
theorem nfaRev_reaches (N : RS59NFA Q α) (q : Q) (w : List α) (q' : Q) :
    (nfaRev N).reaches q w q' ↔ N.reaches q' w.reverse q := by
  induction w generalizing q with
  | nil => simp [eq_comm]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons, nfaRev, List.reverse_cons, RS59NFA.reaches_snoc]
      constructor
      · rintro ⟨q₁, hstep, hreach⟩
        exact ⟨q₁, (ih q₁).mp hreach, hstep⟩
      · rintro ⟨q₁, hreach, hstep⟩
        exact ⟨q₁, hstep, (ih q₁).mpr hreach⟩

/-- `N^R` accepts `w` iff `N` accepts `w.reverse`: `L(N^R) = L(N)^R`. -/
theorem nfaRev_accepts (N : RS59NFA Q α) (w : List α) :
    (nfaRev N).accepts w ↔ N.accepts w.reverse := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    exact ⟨q₁, q₀, hacc, (nfaRev_reaches N q₀ w q₁).mp hreach, h0⟩
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    exact ⟨q₁, q₀, hacc, (nfaRev_reaches N q₁ w q₀).mpr hreach, h0⟩

/-- `nfaLang (nfaRev N) = revLang (nfaLang N)`. -/
@[simp] theorem nfaLang_nfaRev (N : RS59NFA Q α) :
    nfaLang (nfaRev N) = revLang (nfaLang N) := by
  ext w
  exact nfaRev_accepts N w

/-- Reversal duality between right languages of `N^R` and left languages of `N`:
`(W_{q, I}^{N^R})^R = W_{I, q}^N`. -/
theorem revLang_nfaRev_rightLang (N : RS59NFA Q α) (q : Q) :
    revLang (nfaRightLang (nfaRev N) q) = nfaLeftLang N q := by
  ext w
  simp only [mem_revLang, nfaRightLang, nfaLeftLang, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hreach, hacc⟩
    rw [nfaRev_reaches, List.reverse_reverse] at hreach
    exact ⟨qf, hacc, hreach⟩
  · rintro ⟨q₀, h0, hreach⟩
    refine ⟨q₀, ?_, h0⟩
    rw [nfaRev_reaches, List.reverse_reverse]
    exact hreach

/-- Dual relation `(W_{I, q}^{N^R})^R = W_{q, F}^N`. -/
theorem revLang_nfaRev_leftLang (N : RS59NFA Q α) (q : Q) :
    revLang (nfaLeftLang (nfaRev N) q) = nfaRightLang N q := by
  have h := revLang_nfaRev_rightLang (nfaRev N) q
  simpa using (congrArg revLang h).symm

/-- Computable `post_w^N(I)` state subset using `RS59NFA.subsetDFA`. -/
def postStart [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (w : List α) : Finset Q :=
  (RS59NFA.subsetDFA N).eval w

/-- Membership in `postStart N w`: `q ∈ postStart N w ↔ w ∈ W_{I, q}^N`. -/
theorem mem_postStart_iff [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (w : List α) (q : Q) :
    q ∈ postStart N w ↔ w ∈ nfaLeftLang N q := by
  unfold postStart RS59DFA.eval nfaLeftLang
  rw [RS59NFA.subsetDFA_evalFrom_mem]
  simp [RS59NFA.subsetDFA]

/-- Concatenation law for `postStart`. -/
theorem postStart_append [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (u v : List α) :
    postStart N (u ++ v) = (RS59NFA.subsetDFA N).evalFrom (postStart N u) v :=
  (RS59NFA.subsetDFA N).eval_append u v

/-- `N` accepts `u ++ x` iff `x ∈ W_{post_u(I), F}^N`. -/
theorem mem_leftQuot_nfaLang_iff [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (u x : List α) :
    x ∈ leftQuot u (nfaLang N) ↔
      x ∈ nfaBetweenLang N (postStart N u : Set Q) {q | N.accept q = true} := by
  simp only [mem_leftQuot, mem_nfaLang, RS59NFA.accepts, nfaBetweenLang, Set.mem_ofPred_eq,
    Finset.mem_coe, mem_postStart_iff, nfaLeftLang]
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    obtain ⟨qm, hu, hx⟩ := (RS59NFA.reaches_append N q₀ u x q₁).mp hreach
    exact ⟨qm, ⟨q₀, h0, hu⟩, q₁, hacc, hx⟩
  · rintro ⟨qm, ⟨q₀, h0, hu⟩, q₁, hacc, hx⟩
    exact ⟨q₀, q₁, h0, (RS59NFA.reaches_append N q₀ u x q₁).mpr ⟨qm, hu, hx⟩, hacc⟩

/-- Computable `pre_w^N(F)` state subset using `subsetDFA (nfaRev N)` on `w.reverse`. -/
def preAccept [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (w : List α) : Finset Q :=
  (RS59NFA.subsetDFA (nfaRev N)).eval w.reverse

/-- Membership in `preAccept N w`: `q ∈ preAccept N w ↔ w ∈ W_{q, F}^N`. -/
theorem mem_preAccept_iff [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (w : List α) (q : Q) :
    q ∈ preAccept N w ↔ w ∈ nfaRightLang N q := by
  unfold preAccept RS59DFA.eval nfaRightLang
  rw [RS59NFA.subsetDFA_evalFrom_mem]
  simp only [RS59NFA.subsetDFA, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hacc, hreach⟩
    rw [nfaRev_reaches, List.reverse_reverse] at hreach
    exact ⟨qf, hreach, hacc⟩
  · rintro ⟨qf, hreach, hacc⟩
    refine ⟨qf, hacc, ?_⟩
    rw [nfaRev_reaches, List.reverse_reverse]
    exact hreach

/-- Left-concatenation law for `preAccept`. -/
theorem preAccept_cons [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (a : α) (u : List α) :
    preAccept N (a :: u) = (RS59NFA.subsetDFA (nfaRev N)).step (preAccept N u) a := by
  unfold preAccept
  rw [List.reverse_cons, RS59DFA.eval_append]
  rfl

/-- Duality between `preAccept` on `N^R` and `postStart` on `N`:
`preAccept (nfaRev N) u = postStart N u.reverse`. -/
theorem preAccept_nfaRev [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (u : List α) :
    preAccept (nfaRev N) u = postStart N u.reverse := by
  ext q
  rw [mem_preAccept_iff, mem_postStart_iff]
  have h := revLang_nfaRev_rightLang N q
  have hu : u ∈ nfaRightLang (nfaRev N) q ↔ u.reverse ∈ revLang (nfaRightLang (nfaRev N) q) := by
    simp [revLang]
  rw [hu, h]

/-- `N` is deterministic as a `RS59NFA`: unique start state and unique `a`-successor for every
state and symbol. -/
def IsDetNFA (N : RS59NFA Q α) : Prop :=
  (∃ q₀ : Q, ∀ q : Q, N.start q = true ↔ q = q₀) ∧
  (∀ (q : Q) (a : α), ∃ q' : Q, ∀ q'' : Q, N.step q a q'' = true ↔ q'' = q')

/-- `N` is a co-DFA iff its reversal `nfaRev N` is deterministic (`IsDetNFA`). -/
def IsCoDFA (N : RS59NFA Q α) : Prop :=
  IsDetNFA (nfaRev N)

/-- `N` has no empty states: every state `q` reaches some accepting state. -/
def NoEmptyState (N : RS59NFA Q α) : Prop :=
  ∀ q : Q, (nfaRightLang N q).Nonempty

/-- `dfaToNFA D` is always deterministic. -/
theorem isDetNFA_dfaToNFA [DecidableEq Q] (D : RS59DFA Q α) :
    IsDetNFA (RS59NFA.dfaToNFA D) := by
  refine ⟨⟨D.start, fun q => by simp [RS59NFA.dfaToNFA]⟩, fun q a => ?_⟩
  exact ⟨D.step q a, fun q'' => by simp [RS59NFA.dfaToNFA, eq_comm]⟩

/-- Extract a `RS59DFA` from a deterministic `RS59NFA`. -/
noncomputable def toDFAOfIsDet (N : RS59NFA Q α) (hN : IsDetNFA N) : RS59DFA Q α where
  start := Classical.choose hN.1
  step q a := Classical.choose (hN.2 q a)
  accept := N.accept

/-- Reachability in `toDFAOfIsDet N hN` matches `N.reaches`. -/
theorem toDFAOfIsDet_evalFrom (N : RS59NFA Q α) (hN : IsDetNFA N) (q : Q) (w : List α) (q' : Q) :
    (toDFAOfIsDet N hN).evalFrom q w = q' ↔ N.reaches q w q' := by
  induction w generalizing q with
  | nil => simp [RS59DFA.evalFrom_nil]
  | cons a w ih =>
      rw [RS59DFA.evalFrom_cons, ih, RS59NFA.reaches_cons]
      have hspec := Classical.choose_spec (hN.2 q a)
      constructor
      · intro h
        exact ⟨Classical.choose (hN.2 q a), (hspec _).mpr rfl, h⟩
      · rintro ⟨q₁, hstep, hrest⟩
        have hq1 : q₁ = (toDFAOfIsDet N hN).step q a := (hspec q₁).mp hstep
        rwa [← hq1]

/-- `toDFAOfIsDet N hN` accepts the same language as `N`. -/
theorem toDFAOfIsDet_accepts (N : RS59NFA Q α) (hN : IsDetNFA N) (w : List α) :
    (toDFAOfIsDet N hN).accepts w ↔ N.accepts w := by
  unfold RS59DFA.accepts RS59DFA.eval RS59NFA.accepts
  have h0 := Classical.choose_spec hN.1
  constructor
  · intro hacc
    exact ⟨Classical.choose hN.1, (toDFAOfIsDet N hN).evalFrom _ w, (h0 _).mpr rfl,
      (toDFAOfIsDet_evalFrom N hN _ w _).mp rfl, hacc⟩
  · rintro ⟨q₀, q₁, hq0, hreach, hacc⟩
    have hq0eq : q₀ = Classical.choose hN.1 := (h0 q₀).mp hq0
    subst hq0eq
    have hq1 : (toDFAOfIsDet N hN).evalFrom (Classical.choose hN.1) w = q₁ :=
      (toDFAOfIsDet_evalFrom N hN _ w q₁).mpr hreach
    change N.accept ((toDFAOfIsDet N hN).evalFrom (Classical.choose hN.1) w) = true
    rw [hq1]
    exact hacc

/-- For a co-DFA `N`, `nfaRev N` is deterministic and yields a `RS59DFA` `coDFARevDFA N hN`. -/
noncomputable def coDFARevDFA (N : RS59NFA Q α) (hN : IsCoDFA N) : RS59DFA Q α :=
  toDFAOfIsDet (nfaRev N) hN

/-- A co-DFA has no empty states iff its reverse DFA is reachable. -/
theorem noEmptyState_iff_reachable_coDFARevDFA (N : RS59NFA Q α) (hN : IsCoDFA N) :
    NoEmptyState N ↔ ReachableDFA (coDFARevDFA N hN) := by
  constructor
  · intro hne q
    obtain ⟨w, qf, hreach, hacc⟩ := hne q
    have h0 := Classical.choose_spec hN.1
    have hqf : qf = Classical.choose hN.1 := (h0 qf).mp hacc
    subst hqf
    refine ⟨w.reverse, ?_⟩
    have hr' : (nfaRev N).reaches (coDFARevDFA N hN).start w.reverse q := by
      change (nfaRev N).reaches (Classical.choose hN.1) w.reverse q
      rw [nfaRev_reaches, List.reverse_reverse]
      exact hreach
    exact (toDFAOfIsDet_evalFrom (nfaRev N) hN (coDFARevDFA N hN).start w.reverse q).mpr hr'
  · intro hreach q
    obtain ⟨w, hw⟩ := hreach q
    have h0 := Classical.choose_spec hN.1
    have hr := (toDFAOfIsDet_evalFrom (nfaRev N) hN (coDFARevDFA N hN).start w q).mp hw
    have hstart : (coDFARevDFA N hN).start = Classical.choose hN.1 := rfl
    rw [hstart, nfaRev_reaches] at hr
    exact ⟨w.reverse, Classical.choose hN.1, hr, (h0 _).mpr rfl⟩

/-- Isomorphism between two `RS59DFA`s. -/
structure DFAIso (A : RS59DFA Q₁ α) (B : RS59DFA Q₂ α) where
  -- State bijection.
  toEquiv : Q₁ ≃ Q₂
  -- Preservation of start state.
  map_start : toEquiv A.start = B.start
  -- Equivariance of transitions.
  map_step : ∀ (q : Q₁) (a : α), toEquiv (A.step q a) = B.step (toEquiv q) a
  -- Preservation of acceptance.
  map_accept : ∀ q : Q₁, B.accept (toEquiv q) = A.accept q

/-- Identity DFA isomorphism. -/
def DFAIso.refl (A : RS59DFA Q₁ α) : DFAIso A A where
  toEquiv := Equiv.refl Q₁
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := rfl

/-- Inverse of a DFA isomorphism. -/
def DFAIso.symm {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α} (φ : DFAIso A B) : DFAIso B A where
  toEquiv := φ.toEquiv.symm
  map_start := by
    apply φ.toEquiv.injective
    rw [φ.toEquiv.apply_symm_apply, φ.map_start]
  map_step q a := by
    apply φ.toEquiv.injective
    rw [φ.toEquiv.apply_symm_apply, φ.map_step, φ.toEquiv.apply_symm_apply]
  map_accept q := by
    have h := φ.map_accept (φ.toEquiv.symm q)
    rw [φ.toEquiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of two DFA isomorphisms. -/
def DFAIso.trans {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α} {C : RS59DFA Q₃ α}
    (φ : DFAIso A B) (ψ : DFAIso B C) : DFAIso A C where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_start := by simp [φ.map_start, ψ.map_start]
  map_step q a := by simp [φ.map_step, ψ.map_step]
  map_accept q := by simp [ψ.map_accept, φ.map_accept]

/-- A DFA isomorphism commutes with `evalFrom`. -/
theorem DFAIso.map_evalFrom {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α}
    (φ : DFAIso A B) (q : Q₁) (w : List α) :
    φ.toEquiv (A.evalFrom q w) = B.evalFrom (φ.toEquiv q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp only [RS59DFA.evalFrom_cons, ih, φ.map_step]

/-- A DFA isomorphism commutes with `eval`. -/
theorem DFAIso.map_eval {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α}
    (φ : DFAIso A B) (w : List α) :
    φ.toEquiv (A.eval w) = B.eval w := by
  unfold RS59DFA.eval
  rw [φ.map_evalFrom, φ.map_start]

/-- Isomorphic DFAs accept the exact same language. -/
theorem DFAIso.accepts_iff {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α}
    (φ : DFAIso A B) (w : List α) :
    A.accepts w ↔ B.accepts w := by
  unfold RS59DFA.accepts
  rw [← φ.map_eval w, φ.map_accept]

/-- Isomorphism preserves `ReachableDFA`. -/
theorem DFAIso.reachable_iff {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α}
    (φ : DFAIso A B) : ReachableDFA A ↔ ReachableDFA B := by
  constructor
  · intro hA q₂
    obtain ⟨w, hw⟩ := hA (φ.toEquiv.symm q₂)
    refine ⟨w, ?_⟩
    rw [← φ.map_eval, hw, φ.toEquiv.apply_symm_apply]
  · intro hB q₁
    obtain ⟨w, hw⟩ := hB (φ.toEquiv q₁)
    refine ⟨w, ?_⟩
    apply φ.toEquiv.injective
    rw [φ.map_eval, hw]

/-- Isomorphism between two `RS59NFA`s. -/
structure NFAIso (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α) where
  -- State bijection.
  toEquiv : Q₁ ≃ Q₂
  -- Preservation of initial states.
  map_start : ∀ q : Q₁, N₂.start (toEquiv q) = N₁.start q
  -- Preservation of transitions.
  map_step : ∀ (q : Q₁) (a : α) (q' : Q₁),
    N₂.step (toEquiv q) a (toEquiv q') = N₁.step q a q'
  -- Preservation of accepting states.
  map_accept : ∀ q : Q₁, N₂.accept (toEquiv q) = N₁.accept q

/-- Identity NFA isomorphism. -/
def NFAIso.refl (N : RS59NFA Q₁ α) : NFAIso N N where
  toEquiv := Equiv.refl Q₁
  map_start _ := rfl
  map_step _ _ _ := rfl
  map_accept _ := rfl

/-- Inverse of an NFA isomorphism. -/
def NFAIso.symm {N₁ : RS59NFA Q₁ α} {N₂ : RS59NFA Q₂ α} (φ : NFAIso N₁ N₂) : NFAIso N₂ N₁ where
  toEquiv := φ.toEquiv.symm
  map_start q := by
    have h := φ.map_start (φ.toEquiv.symm q)
    rw [φ.toEquiv.apply_symm_apply] at h
    exact h.symm
  map_step q a q' := by
    have h := φ.map_step (φ.toEquiv.symm q) a (φ.toEquiv.symm q')
    rw [φ.toEquiv.apply_symm_apply, φ.toEquiv.apply_symm_apply] at h
    exact h.symm
  map_accept q := by
    have h := φ.map_accept (φ.toEquiv.symm q)
    rw [φ.toEquiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of two NFA isomorphisms. -/
def NFAIso.trans {N₁ : RS59NFA Q₁ α} {N₂ : RS59NFA Q₂ α} {N₃ : RS59NFA Q₃ α}
    (φ : NFAIso N₁ N₂) (ψ : NFAIso N₂ N₃) : NFAIso N₁ N₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_start q := by simp [ψ.map_start, φ.map_start]
  map_step q a q' := by simp [ψ.map_step, φ.map_step]
  map_accept q := by simp [ψ.map_accept, φ.map_accept]

/-- NFA isomorphism commutes with reversal `nfaRev`. -/
def NFAIso.rev {N₁ : RS59NFA Q₁ α} {N₂ : RS59NFA Q₂ α} (φ : NFAIso N₁ N₂) :
    NFAIso (nfaRev N₁) (nfaRev N₂) where
  toEquiv := φ.toEquiv
  map_start := φ.map_accept
  map_step q a q' := φ.map_step q' a q
  map_accept := φ.map_start

/-- NFA isomorphism preserves reachability. -/
theorem NFAIso.reaches_iff {N₁ : RS59NFA Q₁ α} {N₂ : RS59NFA Q₂ α}
    (φ : NFAIso N₁ N₂) (q : Q₁) (w : List α) (q' : Q₁) :
    N₂.reaches (φ.toEquiv q) w (φ.toEquiv q') ↔ N₁.reaches q w q' := by
  induction w generalizing q with
  | nil => simp [φ.toEquiv.apply_eq_iff_eq]
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨r₂, hstep, hrest⟩
        refine ⟨φ.toEquiv.symm r₂, ?_, ?_⟩
        · have h := φ.map_step q a (φ.toEquiv.symm r₂)
          rw [φ.toEquiv.apply_symm_apply] at h
          exact h ▸ hstep
        · exact (ih _).mp (by simpa using hrest)
      · rintro ⟨r₁, hstep, hrest⟩
        exact ⟨φ.toEquiv r₁, (φ.map_step q a r₁).trans hstep, (ih r₁).mpr hrest⟩

/-- Isomorphic NFAs accept the exact same language. -/
theorem NFAIso.accepts_iff {N₁ : RS59NFA Q₁ α} {N₂ : RS59NFA Q₂ α}
    (φ : NFAIso N₁ N₂) (w : List α) :
    N₁.accepts w ↔ N₂.accepts w := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, h0, hr, ha⟩
    exact ⟨φ.toEquiv q₀, φ.toEquiv q₁, (φ.map_start q₀).trans h0,
      (φ.reaches_iff q₀ w q₁).mpr hr, (φ.map_accept q₁).trans ha⟩
  · rintro ⟨p₀, p₁, h0, hr, ha⟩
    refine ⟨φ.toEquiv.symm p₀, φ.toEquiv.symm p₁, ?_, ?_, ?_⟩
    · have h := φ.map_start (φ.toEquiv.symm p₀)
      rw [φ.toEquiv.apply_symm_apply] at h
      exact h.symm.trans h0
    · exact (φ.reaches_iff _ w _).mp (by simpa using hr)
    · have h := φ.map_accept (φ.toEquiv.symm p₁)
      rw [φ.toEquiv.apply_symm_apply] at h
      exact h.symm.trans ha

/-- Any DFA isomorphism lifts to an NFA isomorphism on `dfaToNFA`. -/
def DFAIso.toNFA [DecidableEq Q₁] [DecidableEq Q₂]
    {A : RS59DFA Q₁ α} {B : RS59DFA Q₂ α} (φ : DFAIso A B) :
    NFAIso (RS59NFA.dfaToNFA A) (RS59NFA.dfaToNFA B) where
  toEquiv := φ.toEquiv
  map_start q := by
    simp only [RS59NFA.dfaToNFA, ← φ.map_start, φ.toEquiv.apply_eq_iff_eq]
  map_step q a q' := by
    simp only [RS59NFA.dfaToNFA, ← φ.map_step, φ.toEquiv.apply_eq_iff_eq]
  map_accept := φ.map_accept

/-- Reachable subset construction `N^D` of Ganty–Gutiérrez–Valero (Section 2): keeps only
state subsets `S : Finset Q` reachable from `I` in `subsetDFA N`. -/
def reachSubsetDFA [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59DFA {S : Finset Q // ∃ w : List α, postStart N w = S} α where
  start := ⟨(RS59NFA.subsetDFA N).start, [], rfl⟩
  step S a :=
    ⟨(RS59NFA.subsetDFA N).step S.1 a,
      let ⟨w, hw⟩ := S.2
      ⟨w ++ [a], by rw [postStart_append, hw]; rfl⟩⟩
  accept S := (RS59NFA.subsetDFA N).accept S.1

/-- `eval` on `reachSubsetDFA N` agrees with `postStart N` on underlying subsets. -/
@[simp] theorem reachSubsetDFA_eval_val [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (w : List α) :
    ((reachSubsetDFA N).eval w).1 = postStart N w := by
  suffices ∀ (u : List α) (S : {S : Finset Q // ∃ v, postStart N v = S}),
      ((reachSubsetDFA N).evalFrom S u).1 = (RS59NFA.subsetDFA N).evalFrom S.1 u from
    this w (reachSubsetDFA N).start
  intro u
  induction u with
  | nil => intro S; rfl
  | cons a u ih => intro S; exact ih ((reachSubsetDFA N).step S a)

/-- `reachSubsetDFA N` is always reachable. -/
theorem reachSubsetDFA_reachable [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    ReachableDFA (reachSubsetDFA N) := by
  intro ⟨S, w, hw⟩
  exact ⟨w, Subtype.ext (by rw [reachSubsetDFA_eval_val, hw])⟩

/-- `reachSubsetDFA N` accepts the exact same language as `N`. -/
theorem reachSubsetDFA_accepts [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) (w : List α) :
    (reachSubsetDFA N).accepts w ↔ N.accepts w := by
  rw [← RS59NFA.subsetDFA_accepts N w]
  unfold RS59DFA.accepts
  have hev : ((reachSubsetDFA N).eval w).1 = (RS59NFA.subsetDFA N).eval w :=
    reachSubsetDFA_eval_val N w
  change (RS59NFA.subsetDFA N).accept ((reachSubsetDFA N).eval w).1 = true ↔ _
  rw [hev]

end AutomataExtensions

/-! ## Section 2: Filtered Nonempty-Block Partitions, Lattice, and Congruences (`Lemma 1`) -/

section Partitions

/-- A partition `P` of `X` in the sense of Ganty–Gutiérrez–Valero (Section 2): a family of
nonempty, pairwise disjoint subsets of `X` whose union is `X`. -/
structure SetPartition (X : Type*) where
  -- Family of partition blocks.
  blocks : Set (Set X)
  -- Every block is nonempty (`B ≠ ∅`).
  nonempty_mem : ∀ B ∈ blocks, B.Nonempty
  -- Distinct blocks are disjoint.
  pairwise_disjoint : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → Disjoint B₁ B₂
  -- Every element belongs to some block.
  covers : ∀ x : X, ∃ B ∈ blocks, x ∈ B

namespace SetPartition

variable {X Y : Type*}

/-- Extensionality for `SetPartition`: equal block families yield equal partitions. -/
@[ext] theorem ext {P₁ P₂ : SetPartition X} (h : P₁.blocks = P₂.blocks) : P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]; exact h

/-- Equivalence relation on `X` induced by a partition `P`: `x` and `y` lie in a common block. -/
def rel (P : SetPartition X) (x y : X) : Prop :=
  ∃ B ∈ P.blocks, x ∈ B ∧ y ∈ B

/-- `P.rel` is an equivalence relation on `X`. -/
theorem rel_equivalence (P : SetPartition X) : Equivalence P.rel where
  refl x := let ⟨B, hB, hx⟩ := P.covers x; ⟨B, hB, hx, hx⟩
  symm := fun ⟨B, hB, hx, hy⟩ => ⟨B, hB, hy, hx⟩
  trans := by
    rintro x y z ⟨B₁, hB₁, hx, hy₁⟩ ⟨B₂, hB₂, hy₂, hz⟩
    by_cases heq : B₁ = B₂
    · subst heq; exact ⟨B₁, hB₁, hx, hz⟩
    · exfalso
      exact (P.pairwise_disjoint B₁ hB₁ B₂ hB₂ heq).le_bot ⟨hy₁, hy₂⟩

/-- `Setoid X` induced by a `SetPartition X`. -/
def toSetoid (P : SetPartition X) : Setoid X where
  r := P.rel
  iseqv := P.rel_equivalence

/-- Block of `x` in `P`: `{y | P.rel x y}`. -/
def blockOf (P : SetPartition X) (x : X) : Set X :=
  {y | P.rel x y}

/-- Membership in `P.blockOf x`. -/
@[simp] theorem mem_blockOf (P : SetPartition X) (x y : X) :
    y ∈ P.blockOf x ↔ P.rel x y := Iff.rfl

/-- `x` belongs to `P.blockOf x`. -/
theorem self_mem_blockOf (P : SetPartition X) (x : X) : x ∈ P.blockOf x :=
  P.rel_equivalence.refl x

/-- If `x ∈ B` and `B ∈ P.blocks`, then `B = P.blockOf x`. -/
theorem eq_blockOf_of_mem {P : SetPartition X} {B : Set X} (hB : B ∈ P.blocks)
    {x : X} (hx : x ∈ B) : B = P.blockOf x := by
  ext y
  constructor
  · intro hy; exact ⟨B, hB, hx, hy⟩
  · rintro ⟨B', hB', hx', hy'⟩
    by_cases heq : B = B'
    · subst heq; exact hy'
    · exfalso; exact (P.pairwise_disjoint B hB B' hB' heq).le_bot ⟨hx, hx'⟩

/-- Every `P.blockOf x` belongs to `P.blocks`. -/
theorem blockOf_mem (P : SetPartition X) (x : X) : P.blockOf x ∈ P.blocks := by
  obtain ⟨B, hB, hx⟩ := P.covers x
  rwa [← eq_blockOf_of_mem hB hx]

/-- Partition induced by an equivalence relation `s : Setoid X`. -/
def ofSetoid (s : Setoid X) : SetPartition X where
  blocks := {B | ∃ x : X, B = {y | s.r x y}}
  nonempty_mem := by
    rintro B ⟨x, rfl⟩
    exact ⟨x, s.refl x⟩
  pairwise_disjoint := by
    rintro B₁ ⟨x, rfl⟩ B₂ ⟨y, rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hzx hzy
    apply hne
    ext w
    exact ⟨fun hxw => s.trans (s.trans hzy (s.symm hzx)) hxw,
      fun hyw => s.trans (s.trans hzx (s.symm hzy)) hyw⟩
  covers x := ⟨{y | s.r x y}, ⟨x, rfl⟩, s.refl x⟩

/-- Equivalence relation of `ofSetoid s` equals `s`. -/
@[simp] theorem toSetoid_ofSetoid (s : Setoid X) : (ofSetoid s).toSetoid = s := by
  apply Setoid.ext
  intro x y
  change (ofSetoid s).rel x y ↔ s.r x y
  constructor
  · rintro ⟨B, ⟨z, rfl⟩, hzx, hzy⟩
    exact s.trans (s.symm hzx) hzy
  · intro hxy
    exact ⟨{z | s.r x z}, ⟨x, rfl⟩, s.refl x, hxy⟩

/-- Membership relation of `ofSetoid s` equals `s.r`. -/
@[simp] theorem ofSetoid_rel (s : Setoid X) (x y : X) : (ofSetoid s).rel x y ↔ s.r x y := by
  change (ofSetoid s).toSetoid.r x y ↔ s.r x y
  rw [toSetoid_ofSetoid]

/-- Partition of `P.toSetoid` equals `P`. -/
@[simp] theorem ofSetoid_toSetoid (P : SetPartition X) : ofSetoid P.toSetoid = P := by
  ext B
  simp only [ofSetoid, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact P.blockOf_mem x
  · intro hB
    obtain ⟨x, hx⟩ := P.nonempty_mem B hB
    exact ⟨x, eq_blockOf_of_mem hB hx⟩

/-- Block of `x` under `ofSetoid s` is `{y | s.r x y}`. -/
@[simp] theorem blockOf_ofSetoid (s : Setoid X) (x : X) :
    (ofSetoid s).blockOf x = {y | s.r x y} := by
  ext y
  change (ofSetoid s).toSetoid.r x y ↔ s.r x y
  rw [toSetoid_ofSetoid]

/-- Image of a subset `S` under partition `P`: `P(S) = ⋃ x ∈ S, P(x)`. -/
def imageSet (P : SetPartition X) (S : Set X) : Set X :=
  {y | ∃ x ∈ S, P.rel x y}

/-- Membership in `P.imageSet S`. -/
@[simp] theorem mem_imageSet (P : SetPartition X) (S : Set X) (y : X) :
    y ∈ P.imageSet S ↔ ∃ x ∈ S, P.rel x y := Iff.rfl

/-- `P` represents `S` precisely (saturates `S`): `P(S) = S`. -/
def Saturates (P : SetPartition X) (S : Set X) : Prop :=
  P.imageSet S = S

/-- `P.Saturates S` holds iff `S` is closed under `P.rel`. -/
theorem saturates_iff (P : SetPartition X) (S : Set X) :
    P.Saturates S ↔ ∀ x y, P.rel x y → x ∈ S → y ∈ S := by
  constructor
  · intro h x y hxy hx
    rw [← h]
    exact ⟨x, hx, hxy⟩
  · intro h
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact h x y hxy hx
    · intro hy
      exact ⟨y, hy, P.rel_equivalence.refl y⟩

/-- Saturation is preserved under complementation. -/
theorem saturates_compl {P : SetPartition X} {S : Set X} (h : P.Saturates S) :
    P.Saturates Sᶜ := by
  rw [saturates_iff] at h ⊢
  intro x y hxy hx hy
  exact hx (h y x (P.rel_equivalence.symm hxy) hy)

/-- Saturation is preserved under arbitrary indexed intersections. -/
theorem saturates_iInter {ι : Type*} {P : SetPartition X} {f : ι → Set X}
    (hf : ∀ i, P.Saturates (f i)) : P.Saturates (⋂ i, f i) := by
  rw [saturates_iff]
  intro x y hxy hx
  rw [Set.mem_iInter] at hx ⊢
  intro i
  exact (saturates_iff P (f i)).mp (hf i) x y hxy (hx i)

/-- Raw (unfiltered) binary pair `{A, Aᶜ}` that violates the nonempty-block axiom whenever
`A = ∅` or `A = Set.univ`. -/
def rawBinaryBlocks (A : Set X) : Set (Set X) :=
  {A, Aᶜ}

/-- Filtered nonempty-block binary partition `{A, Aᶜ} \ {∅}`: eliminates illegal empty blocks
so `binaryPartition A` always satisfies all three `SetPartition` axioms. -/
def binaryPartition (A : Set X) : SetPartition X :=
  ofSetoid ⟨fun x y => x ∈ A ↔ y ∈ A,
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩

/-- Exact block-set description of `binaryPartition A`: `{B ∈ {A, Aᶜ} | B.Nonempty}`. -/
theorem binaryPartition_blocks (A : Set X) :
    (binaryPartition A).blocks = {B ∈ rawBinaryBlocks A | B.Nonempty} := by
  ext B
  simp only [binaryPartition, ofSetoid, rawBinaryBlocks, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · refine ⟨Or.inl ?_, x, by simp [hx]⟩
      ext y; simp [hx]
    · refine ⟨Or.inr ?_, x, by simp [hx]⟩
      ext y; simp [hx]
  · rintro ⟨rfl | rfl, x, hx⟩
    · refine ⟨x, ?_⟩; ext y; simp [hx]
    · have hnx : x ∉ A := hx
      refine ⟨x, ?_⟩; ext y; simp [hnx]

/-- Equivalence relation of `binaryPartition A` is membership equivalence `x ∈ A ↔ y ∈ A`. -/
@[simp] theorem binaryPartition_rel (A : Set X) (x y : X) :
    (binaryPartition A).rel x y ↔ (x ∈ A ↔ y ∈ A) := by
  change (ofSetoid _).rel x y ↔ _
  rw [ofSetoid_rel]
  rfl

/-- Refinement preorder `P₁ ≼ P₂` (`P₁` is finer than `P₂`). -/
def Refines (P₁ P₂ : SetPartition X) : Prop :=
  ∀ B₁ ∈ P₁.blocks, ∃ B₂ ∈ P₂.blocks, B₁ ⊆ B₂

/-- `Refines P₁ P₂` holds iff `P₁.rel` implies `P₂.rel`. -/
theorem refines_iff (P₁ P₂ : SetPartition X) :
    Refines P₁ P₂ ↔ ∀ x y : X, P₁.rel x y → P₂.rel x y := by
  constructor
  · intro h x y ⟨B₁, hB₁, hx, hy⟩
    obtain ⟨B₂, hB₂, hsub⟩ := h B₁ hB₁
    exact ⟨B₂, hB₂, hsub hx, hsub hy⟩
  · intro h B₁ hB₁
    obtain ⟨x, hx⟩ := P₁.nonempty_mem B₁ hB₁
    refine ⟨P₂.blockOf x, P₂.blockOf_mem x, fun y hy => ?_⟩
    exact h x y ⟨B₁, hB₁, hx, hy⟩

/-- Antisymmetry of `Refines`: mutual refinement yields equal partitions. -/
theorem refines_antisymm {P₁ P₂ : SetPartition X}
    (h12 : Refines P₁ P₂) (h21 : Refines P₂ P₁) : P₁ = P₂ := by
  rw [← ofSetoid_toSetoid P₁, ← ofSetoid_toSetoid P₂]
  congr 1
  apply Setoid.ext
  intro x y
  exact ⟨(refines_iff P₁ P₂).mp h12 x y, (refines_iff P₂ P₁).mp h21 x y⟩

/-- Coarsest (top) partition `{Set.univ}` of `X`. -/
def topPartition (X : Type*) : SetPartition X :=
  ofSetoid ⟨fun _ _ => True, ⟨fun _ => trivial, fun h => h, fun _ h => h⟩⟩

/-- Every partition refines `topPartition X`. -/
theorem refines_top (P : SetPartition X) : Refines P (topPartition X) := by
  rw [refines_iff]
  intro _ _ _
  change (ofSetoid _).rel _ _
  rw [ofSetoid_rel]
  trivial

/-- Coarsest common refinement `P₁ ⋏ P₂` (`partInf`). -/
def partInf (P₁ P₂ : SetPartition X) : SetPartition X :=
  ofSetoid ⟨fun x y => P₁.rel x y ∧ P₂.rel x y,
    ⟨fun x => ⟨P₁.rel_equivalence.refl x, P₂.rel_equivalence.refl x⟩,
     fun h => ⟨P₁.rel_equivalence.symm h.1, P₂.rel_equivalence.symm h.2⟩,
     fun h1 h2 => ⟨P₁.rel_equivalence.trans h1.1 h2.1,
       P₂.rel_equivalence.trans h1.2 h2.2⟩⟩⟩

/-- Characterization of `partInf.rel`. -/
@[simp] theorem partInf_rel (P₁ P₂ : SetPartition X) (x y : X) :
    (partInf P₁ P₂).rel x y ↔ P₁.rel x y ∧ P₂.rel x y := by
  change (ofSetoid _).rel x y ↔ _
  rw [ofSetoid_rel]
  rfl

/-- `partInf P₁ P₂` refines both `P₁` and `P₂` and is coarsest among common refinements. -/
theorem partInf_isGLB (P₁ P₂ : SetPartition X) :
    Refines (partInf P₁ P₂) P₁ ∧ Refines (partInf P₁ P₂) P₂ ∧
      ∀ P : SetPartition X, Refines P P₁ → Refines P P₂ → Refines P (partInf P₁ P₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [refines_iff]; intro x y h; exact (partInf_rel P₁ P₂ x y).mp h |>.1
  · rw [refines_iff]; intro x y h; exact (partInf_rel P₁ P₂ x y).mp h |>.2
  · intro P h1 h2
    rw [refines_iff] at h1 h2 ⊢
    intro x y h
    exact (partInf_rel P₁ P₂ x y).mpr ⟨h1 x y h, h2 x y h⟩

/-- Coarsest common refinement `⋀ Ps` of an arbitrary set of partitions. -/
def partSInf (Ps : Set (SetPartition X)) : SetPartition X :=
  ofSetoid ⟨fun x y => ∀ P ∈ Ps, P.rel x y,
    ⟨fun x P _ => P.rel_equivalence.refl x,
     fun h P hP => P.rel_equivalence.symm (h P hP),
     fun h1 h2 P hP => P.rel_equivalence.trans (h1 P hP) (h2 P hP)⟩⟩

/-- Characterization of `partSInf.rel`. -/
@[simp] theorem partSInf_rel (Ps : Set (SetPartition X)) (x y : X) :
    (partSInf Ps).rel x y ↔ ∀ P ∈ Ps, P.rel x y := by
  change (ofSetoid _).rel x y ↔ _
  rw [ofSetoid_rel]
  rfl

/-- Universal GLB property of `partSInf`. -/
theorem partSInf_isGLB (Ps : Set (SetPartition X)) :
    (∀ P ∈ Ps, Refines (partSInf Ps) P) ∧
      ∀ Q : SetPartition X, (∀ P ∈ Ps, Refines Q P) → Refines Q (partSInf Ps) := by
  refine ⟨fun P hP => ?_, fun Q hQ => ?_⟩
  · rw [refines_iff]; intro x y h; exact (partSInf_rel Ps x y).mp h P hP
  · rw [refines_iff]
    intro x y h
    exact (partSInf_rel Ps x y).mpr (fun P hP => (refines_iff Q P).mp (hQ P hP) x y h)

/-- Finest common coarsening `⋁ Ps` (`partSSup`) via equivalence closure. -/
def partSSup (Ps : Set (SetPartition X)) : SetPartition X :=
  ofSetoid ⟨Relation.EqvGen (fun x y => ∃ P ∈ Ps, P.rel x y),
    Relation.EqvGen.is_equivalence _⟩

/-- Characterization of `partSSup.rel`. -/
@[simp] theorem partSSup_rel (Ps : Set (SetPartition X)) (x y : X) :
    (partSSup Ps).rel x y ↔ Relation.EqvGen (fun a b => ∃ P ∈ Ps, P.rel a b) x y := by
  change (ofSetoid _).rel x y ↔ _
  rw [ofSetoid_rel]
  rfl

/-- Universal LUB property of `partSSup`. -/
theorem partSSup_isLUB (Ps : Set (SetPartition X)) :
    (∀ P ∈ Ps, Refines P (partSSup Ps)) ∧
      ∀ Q : SetPartition X, (∀ P ∈ Ps, Refines P Q) → Refines (partSSup Ps) Q := by
  refine ⟨fun P hP => ?_, fun Q hQ => ?_⟩
  · rw [refines_iff]
    intro x y h
    exact (partSSup_rel Ps x y).mpr (Relation.EqvGen.rel x y ⟨P, hP, h⟩)
  · rw [refines_iff]
    intro x y h
    rw [partSSup_rel] at h
    induction h with
    | rel a b hab =>
        obtain ⟨P, hP, hrel⟩ := hab
        exact (refines_iff P Q).mp (hQ P hP) a b hrel
    | refl a => exact Q.rel_equivalence.refl a
    | symm _ _ _ ih => exact Q.rel_equivalence.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact Q.rel_equivalence.trans ih1 ih2

/-- A partition isomorphism between `P₁ : SetPartition X` and `P₂ : SetPartition Y`: a map
`φ : Set X → Set Y` restricting to a bijection `P₁.blocks → P₂.blocks`. -/
structure PartIso (P₁ : SetPartition X) (P₂ : SetPartition Y) (φ : Set X → Set Y) : Prop where
  -- `φ` maps `P₁.blocks` into `P₂.blocks`.
  maps_to : ∀ B ∈ P₁.blocks, φ B ∈ P₂.blocks
  -- `φ` is injective on `P₁.blocks`.
  inj_on : ∀ B₁ ∈ P₁.blocks, ∀ B₂ ∈ P₁.blocks, φ B₁ = φ B₂ → B₁ = B₂
  -- `φ` is surjective onto `P₂.blocks`.
  surj_on : ∀ B' ∈ P₂.blocks, ∃ B ∈ P₁.blocks, φ B = B'

end SetPartition

end Partitions

section Congruences

variable {α : Type}

/-- A word equivalence relation `s : Setoid (List α)` is a right congruence iff
`u ~ v → u ++ [a] ~ v ++ [a]` for all `u, v, a`. -/
def IsRightCongruence (s : Setoid (List α)) : Prop :=
  ∀ u v : List α, s.r u v → ∀ a : α, s.r (u ++ [a]) (v ++ [a])

/-- Right congruences respect right concatenation by arbitrary words `x`. -/
theorem isRightCongruence_append {s : Setoid (List α)} (hs : IsRightCongruence s)
    {u v : List α} (huv : s.r u v) (x : List α) : s.r (u ++ x) (v ++ x) := by
  induction x generalizing u v with
  | nil => simpa using huv
  | cons a x ih =>
      have ha : s.r (u ++ [a]) (v ++ [a]) := hs u v huv a
      simpa [List.append_assoc] using ih ha

/-- A word equivalence relation `s : Setoid (List α)` is a left congruence iff
`u ~ v → a :: u ~ a :: v` for all `u, v, a`. -/
def IsLeftCongruence (s : Setoid (List α)) : Prop :=
  ∀ u v : List α, s.r u v → ∀ a : α, s.r (a :: u) (a :: v)

/-- Left congruences respect left concatenation by arbitrary words `x`. -/
theorem isLeftCongruence_append {s : Setoid (List α)} (hs : IsLeftCongruence s)
    {u v : List α} (huv : s.r u v) (x : List α) : s.r (x ++ u) (x ++ v) := by
  induction x with
  | nil => exact huv
  | cons a x ih => exact hs (x ++ u) (x ++ v) ih a

/-- **Lemma 1(1) (Ganty–Gutiérrez–Valero 2019):** `s` is a right congruence iff
`P_s(v) · u ⊆ P_s(v ++ u)` for all words `u, v`. -/
theorem lemma1_right_congruence_iff (s : Setoid (List α)) :
    IsRightCongruence s ↔
      ∀ u v : List α, mulWordRight ((SetPartition.ofSetoid s).blockOf v) u ⊆
        (SetPartition.ofSetoid s).blockOf (v ++ u) := by
  constructor
  · intro hs u v y hy
    simp only [mem_mulWordRight, SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨v', hv', rfl⟩ := hy
    exact isRightCongruence_append hs hv' u
  · intro hsub u v huv a
    have hmem : v ++ [a] ∈ mulWordRight ((SetPartition.ofSetoid s).blockOf u) [a] := by
      refine ⟨v, ?_, rfl⟩
      simp [huv]
    have hy := hsub [a] u hmem
    simpa using hy

/-- **Lemma 1(2) (Ganty–Gutiérrez–Valero 2019):** `s` is a left congruence iff
`u · P_s(v) ⊆ P_s(u ++ v)` for all words `u, v`. -/
theorem lemma1_left_congruence_iff (s : Setoid (List α)) :
    IsLeftCongruence s ↔
      ∀ u v : List α, mulWordLeft u ((SetPartition.ofSetoid s).blockOf v) ⊆
        (SetPartition.ofSetoid s).blockOf (u ++ v) := by
  constructor
  · intro hs u v y hy
    simp only [mem_mulWordLeft, SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨v', hv', rfl⟩ := hy
    exact isLeftCongruence_append hs hv' u
  · intro hsub u v huv a
    have hmem : a :: v ∈ mulWordLeft [a] ((SetPartition.ofSetoid s).blockOf u) := by
      refine ⟨v, ?_, rfl⟩
      simp [huv]
    have hy := hsub [a] u hmem
    simpa using hy

end Congruences

/-! ## Section 3: Congruence Automata `Hr` and `Hl` (`Definitions 2 & 5`, `Lemmas 4 & 7`) -/

section CongruenceAutomata

variable {α : Type}

/-- Classical Boolean reflection helper for membership and equality predicates. -/
noncomputable def propBool (p : Prop) : Bool :=
  @decide p (Classical.propDecidable p)

/-- `propBool p = true` holds iff `p`. -/
@[simp] theorem propBool_eq_true (p : Prop) : propBool p = true ↔ p :=
  iff_of_eq (@decide_eq_true_eq p (Classical.propDecidable p))

/-- **Definition 2 (`Hr(~^r, L)`):** DFA whose states are equivalence classes `Quotient s` of a
right congruence `s`, initial state `⟦[]⟧`, transitions `⟦u⟧ —a→ ⟦u ++ [a]⟧`, and final states
`{⟦u⟧ | u ∈ L}`. -/
noncomputable def Hr (s : Setoid (List α)) (hs : IsRightCongruence s) (L : Set (List α)) :
    RS59DFA (Quotient s) α where
  start := Quotient.mk s []
  step q a := Quotient.liftOn q (fun u => Quotient.mk s (u ++ [a]))
    (fun u v huv => Quotient.sound (hs u v huv a))
  accept q := propBool (∃ u ∈ L, Quotient.mk s u = q)

/-- Transition step of `Hr s hs L` on `⟦u⟧` and `a` is `⟦u ++ [a]⟧`. -/
@[simp] theorem Hr_step (s : Setoid (List α)) (hs : IsRightCongruence s) (L : Set (List α))
    (u : List α) (a : α) :
    (Hr s hs L).step (Quotient.mk s u) a = Quotient.mk s (u ++ [a]) := rfl

/-- Characterization matching Definition 2: `(Hr s hs L).step ⟦u⟧ a = ⟦v⟧ ↔ P_s(u) · [a] ⊆ P_s(v)`. -/
theorem Hr_step_iff_mul_subset (s : Setoid (List α)) (hs : IsRightCongruence s) (L : Set (List α))
    (u v : List α) (a : α) :
    (Hr s hs L).step (Quotient.mk s u) a = Quotient.mk s v ↔
      mulWordRight ((SetPartition.ofSetoid s).blockOf u) [a] ⊆
        (SetPartition.ofSetoid s).blockOf v := by
  rw [Hr_step, Quotient.eq]
  constructor
  · intro huv y hy
    simp only [mem_mulWordRight, SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact s.trans (s.symm huv) (hs u x hx a)
  · intro hsub
    have hmem : u ++ [a] ∈ mulWordRight ((SetPartition.ofSetoid s).blockOf u) [a] :=
      ⟨u, by simp [s.refl], rfl⟩
    have hy := hsub hmem
    simp only [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hy
    exact s.symm hy

/-- Multi-step evaluation of `Hr s hs L` from `⟦u⟧` on `w` equals `⟦u ++ w⟧`. -/
theorem Hr_evalFrom (s : Setoid (List α)) (hs : IsRightCongruence s) (L : Set (List α))
    (u w : List α) :
    (Hr s hs L).evalFrom (Quotient.mk s u) w = Quotient.mk s (u ++ w) := by
  induction w generalizing u with
  | nil => simp [Hr]
  | cons a w ih =>
      rw [RS59DFA.evalFrom_cons, Hr_step, ih]
      simp [List.append_assoc]

/-- Evaluation of `Hr s hs L` from start on `w` equals `⟦w⟧`. -/
@[simp] theorem Hr_eval (s : Setoid (List α)) (hs : IsRightCongruence s) (L : Set (List α))
    (w : List α) :
    (Hr s hs L).eval w = Quotient.mk s w := by
  change (Hr s hs L).evalFrom (Quotient.mk s []) w = Quotient.mk s w
  simpa using Hr_evalFrom s hs L [] w

/-- **Remark 3:** `Hr s hs L` has no unreachable states. -/
theorem Hr_reachable (s : Setoid (List α)) (hs : IsRightCongruence s) (L : Set (List α)) :
    ReachableDFA (Hr s hs L) := by
  intro q
  induction q using Quotient.ind with
  | _ w => exact ⟨w, Hr_eval s hs L w⟩

/-- Appendix A (`eq:right-langs`): left language of state `⟦u⟧` in `Hr s hs L` is `P_s(u)`. -/
theorem Hr_leftLang_eq_block (s : Setoid (List α)) (hs : IsRightCongruence s)
    (L : Set (List α)) (u : List α) :
    dfaLeftLangSet (Hr s hs L) {Quotient.mk s u} = (SetPartition.ofSetoid s).blockOf u := by
  ext w
  simp [dfaLeftLangSet, Hr_eval, Quotient.eq, eq_comm]

/-- **Lemma 4 (Ganty–Gutiérrez–Valero 2019):** If `P_s` saturates `L` (`P_s(L) = L`), then
`Hr s hs L` accepts `L`. -/
theorem lemma4_Hr_accepts (s : Setoid (List α)) (hs : IsRightCongruence s) (L : Set (List α))
    (hsat : (SetPartition.ofSetoid s).Saturates L) (w : List α) :
    (Hr s hs L).accepts w ↔ w ∈ L := by
  unfold RS59DFA.accepts
  rw [Hr_eval]
  change propBool (∃ u ∈ L, Quotient.mk s u = Quotient.mk s w) = true ↔ w ∈ L
  rw [propBool_eq_true]
  constructor
  · rintro ⟨u, huL, huw⟩
    exact (SetPartition.saturates_iff _ _).mp hsat u w
      ((SetPartition.ofSetoid_rel s u w).mpr (Quotient.exact huw)) huL
  · intro hwL
    exact ⟨w, hwL, rfl⟩

/-- **Definition 5 (`Hl(~^l, L)`):** co-DFA whose states are equivalence classes `Quotient s`
of a left congruence `s`, initial states `{⟦u⟧ | u ∈ L}`, final state `⟦[]⟧`, and transitions
`⟦v⟧ ∈ δ(⟦u⟧, a) ↔ a · P_s(v) ⊆ P_s(u)`. -/
noncomputable def Hl (s : Setoid (List α)) (hs : IsLeftCongruence s) (L : Set (List α)) :
    RS59NFA (Quotient s) α where
  start q := propBool (∃ u ∈ L, Quotient.mk s u = q)
  step q a q' := propBool (Quotient.liftOn q' (fun v => Quotient.mk s (a :: v))
    (fun v₁ v₂ hv => Quotient.sound (hs v₁ v₂ hv a)) = q)
  accept q := propBool (q = Quotient.mk s [])

/-- Characterization matching Definition 5: `(Hl s hs L).step ⟦u⟧ a ⟦v⟧ = true ↔ [a] · P_s(v) ⊆
P_s(u)`. -/
theorem Hl_step_iff_mul_subset (s : Setoid (List α)) (hs : IsLeftCongruence s) (L : Set (List α))
    (u v : List α) (a : α) :
    (Hl s hs L).step (Quotient.mk s u) a (Quotient.mk s v) = true ↔
      mulWordLeft [a] ((SetPartition.ofSetoid s).blockOf v) ⊆
        (SetPartition.ofSetoid s).blockOf u := by
  change propBool (Quotient.mk s (a :: v) = Quotient.mk s u) = true ↔ _
  rw [propBool_eq_true, Quotient.eq]
  constructor
  · intro huv y hy
    simp only [mem_mulWordLeft, SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact s.trans (s.symm huv) (hs v x hx a)
  · intro hsub
    have hmem : a :: v ∈ mulWordLeft [a] ((SetPartition.ofSetoid s).blockOf v) :=
      ⟨v, by simp [s.refl], rfl⟩
    have hy := hsub hmem
    simp only [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq] at hy
    exact s.symm hy

/-- Reachability in `Hl s hs L`: `⟦u⟧` reaches `⟦v⟧` on `w` iff `⟦w ++ v⟧ = ⟦u⟧`. -/
theorem Hl_reaches_iff (s : Setoid (List α)) (hs : IsLeftCongruence s) (L : Set (List α))
    (u v w : List α) :
    (Hl s hs L).reaches (Quotient.mk s u) w (Quotient.mk s v) ↔
      Quotient.mk s (w ++ v) = Quotient.mk s u := by
  induction w generalizing u with
  | nil => simp [eq_comm]
  | cons a w ih =>
      rw [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨q₁, hstep, hreach⟩
        induction q₁ using Quotient.ind with
        | _ x =>
          have hx : Quotient.mk s (a :: x) = Quotient.mk s u := by
            simpa [Hl, propBool_eq_true] using hstep
          have hwx : Quotient.mk s (w ++ v) = Quotient.mk s x := (ih x).mp hreach
          have haw : s.r (a :: (w ++ v)) (a :: x) := hs (w ++ v) x (Quotient.exact hwx) a
          exact (Quotient.sound haw).trans hx
      · intro h
        refine ⟨Quotient.mk s (w ++ v), ?_, (ih (w ++ v)).mpr rfl⟩
        simpa [Hl, propBool_eq_true] using h

/-- Appendix A (`eq:left-langs`): right language of state `⟦u⟧` in `Hl s hs L` is `P_s(u)`. -/
theorem Hl_rightLang_eq_block (s : Setoid (List α)) (hs : IsLeftCongruence s)
    (L : Set (List α)) (u : List α) :
    nfaRightLang (Hl s hs L) (Quotient.mk s u) = (SetPartition.ofSetoid s).blockOf u := by
  ext w
  simp only [nfaRightLang, Set.mem_ofPred_eq, SetPartition.blockOf_ofSetoid]
  constructor
  · rintro ⟨qf, hreach, hacc⟩
    have hqf : qf = Quotient.mk s [] := by simpa [Hl, propBool_eq_true] using hacc
    subst hqf
    have h := (Hl_reaches_iff s hs L u [] w).mp hreach
    simp only [List.append_nil] at h
    exact s.symm (Quotient.exact h)
  · intro hw
    refine ⟨Quotient.mk s [], ?_, by simp [Hl]⟩
    rw [Hl_reaches_iff, List.append_nil]
    exact Quotient.sound (s.symm hw)

/-- **Remark 6 (non-empty-state co-DFA justification):** `Hl s hs L` is a co-DFA
(`(Hl s hs L).IsCoDFA`) AND every state `q` of `Hl s hs L` is non-empty
(`(Hl s hs L).NoEmptyState`). -/
theorem remark6_Hl_coDFA_noEmptyState (s : Setoid (List α)) (hs : IsLeftCongruence s)
    (L : Set (List α)) :
    IsCoDFA (Hl s hs L) ∧ NoEmptyState (Hl s hs L) := by
  refine ⟨⟨⟨Quotient.mk s [], fun q => by simp only [nfaRev, Hl, propBool_eq_true]⟩, fun q a => ?_⟩,
    fun q => ?_⟩
  · induction q using Quotient.ind with
    | _ v =>
      refine ⟨Quotient.mk s (a :: v), fun q'' => ?_⟩
      change propBool (Quotient.mk s (a :: v) = q'') = true ↔ q'' = Quotient.mk s (a :: v)
      rw [propBool_eq_true, eq_comm]
  · induction q using Quotient.ind with
    | _ u =>
      refine ⟨u, ?_⟩
      rw [Hl_rightLang_eq_block]
      exact (SetPartition.ofSetoid s).self_mem_blockOf u

/-- **Lemma 7 (Ganty–Gutiérrez–Valero 2019):** If `P_s` saturates `L`, then `Hl s hs L` accepts
`L`. -/
theorem lemma7_Hl_accepts (s : Setoid (List α)) (hs : IsLeftCongruence s) (L : Set (List α))
    (hsat : (SetPartition.ofSetoid s).Saturates L) (w : List α) :
    (Hl s hs L).accepts w ↔ w ∈ L := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    induction q₀ using Quotient.ind with
    | _ u =>
      have hmem : w ∈ nfaRightLang (Hl s hs L) (Quotient.mk s u) := ⟨q₁, hreach, hacc⟩
      rw [Hl_rightLang_eq_block] at hmem
      have hu : ∃ v ∈ L, Quotient.mk s v = Quotient.mk s u := by
        simpa [Hl, propBool_eq_true] using h0
      obtain ⟨v, hvL, hvu⟩ := hu
      have hvw : s.r v w := s.trans (Quotient.exact hvu) (by simpa using hmem)
      exact (SetPartition.saturates_iff _ _).mp hsat v w
        ((SetPartition.ofSetoid_rel s v w).mpr hvw) hvL
  · intro hwL
    refine ⟨Quotient.mk s w, Quotient.mk s [], by simp [Hl]; exact ⟨w, hwL, rfl⟩,
      ?_, by simp [Hl]⟩
    rw [Hl_reaches_iff, List.append_nil]

end CongruenceAutomata

/-! ## Section 4: Language & Automata Congruences, Inline `Lemma 10`, `Min`/`Det`, & Minimality -/

section NerodeAndDet

variable {Q α : Type}

/-- **Definition 9 (Right Nerode Congruence `~^r_L`):** `u ~^r_L v ↔ u⁻¹L = v⁻¹L`. -/
def rightNerodeSetoid (L : Set (List α)) : Setoid (List α) where
  r u v := leftQuot u L = leftQuot v L
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- **Definition 9 (Left Nerode Congruence `~^l_L`):** `u ~^l_L v ↔ Lu⁻¹ = Lv⁻¹`. -/
def leftNerodeSetoid (L : Set (List α)) : Setoid (List α) where
  r u v := rightQuot L u = rightQuot L v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- **Appendix A (`lemma:lang-cong`):** `~^r_L` is a right congruence, `~^l_L` is a left
congruence, and both saturate `L`. -/
theorem rightNerode_isRightCongruence (L : Set (List α)) :
    IsRightCongruence (rightNerodeSetoid L) := by
  intro u v huv a
  change leftQuot (u ++ [a]) L = leftQuot (v ++ [a]) L
  rw [leftQuot_append, leftQuot_append, huv]

/-- `~^l_L` is a left congruence (`a :: u` and `a :: v` are related). -/
theorem leftNerode_isLeftCongruence (L : Set (List α)) :
    IsLeftCongruence (leftNerodeSetoid L) := by
  intro u v huv a
  change rightQuot L ([a] ++ u) = rightQuot L ([a] ++ v)
  rw [rightQuot_append, rightQuot_append, huv]

/-- `P_{~^r_L}` saturates `L`. -/
theorem rightNerode_saturates (L : Set (List α)) :
    (SetPartition.ofSetoid (rightNerodeSetoid L)).Saturates L := by
  rw [SetPartition.saturates_iff]
  intro u v huv hu
  rw [SetPartition.ofSetoid_rel] at huv
  change leftQuot u L = leftQuot v L at huv
  have hnil : [] ∈ leftQuot u L := by simpa using hu
  rw [huv] at hnil
  simpa using hnil

/-- `P_{~^l_L}` saturates `L`. -/
theorem leftNerode_saturates (L : Set (List α)) :
    (SetPartition.ofSetoid (leftNerodeSetoid L)).Saturates L := by
  rw [SetPartition.saturates_iff]
  intro u v huv hu
  rw [SetPartition.ofSetoid_rel] at huv
  change rightQuot L u = rightQuot L v at huv
  have hnil : [] ∈ rightQuot L u := by simpa using hu
  rw [huv] at hnil
  simpa using hnil

/-- **Inline `0`-BB Lemma 10 (de Luca–Varricchio 2011):** `P_{~^r_L}` is the coarsest
partition induced by a right congruence that saturates `L`. -/
theorem lemma10_rightNerode_coarsest (L : Set (List α)) :
    SetPartition.ofSetoid (rightNerodeSetoid L) =
      SetPartition.partSSup {P | ∃ (s : Setoid (List α)),
        IsRightCongruence s ∧ P = SetPartition.ofSetoid s ∧ P.Saturates L} := by
  let Ps : Set (SetPartition (List α)) :=
    {P | ∃ (s : Setoid (List α)), IsRightCongruence s ∧ P = SetPartition.ofSetoid s ∧
      P.Saturates L}
  apply SetPartition.refines_antisymm
  · exact (SetPartition.partSSup_isLUB Ps).1 _
      ⟨rightNerodeSetoid L, rightNerode_isRightCongruence L, rfl, rightNerode_saturates L⟩
  · apply (SetPartition.partSSup_isLUB Ps).2
    rintro P ⟨s, hs, rfl, hsat⟩
    rw [SetPartition.refines_iff]
    intro u v huv
    rw [SetPartition.ofSetoid_rel] at huv ⊢
    ext x
    simp only [mem_leftQuot]
    have hux : s.r (u ++ x) (v ++ x) := isRightCongruence_append hs huv x
    constructor
    · intro huxL
      exact (SetPartition.saturates_iff _ _).mp hsat (u ++ x) (v ++ x)
        ((SetPartition.ofSetoid_rel s _ _).mpr hux) huxL
    · intro hvxL
      exact (SetPartition.saturates_iff _ _).mp hsat (v ++ x) (u ++ x)
        ((SetPartition.ofSetoid_rel s _ _).mpr (s.symm hux)) hvxL

/-- Dual of Lemma 10: `P_{~^l_L}` is the coarsest partition induced by a left congruence that
saturates `L`. -/
theorem lemma10_leftNerode_coarsest (L : Set (List α)) :
    SetPartition.ofSetoid (leftNerodeSetoid L) =
      SetPartition.partSSup {P | ∃ (s : Setoid (List α)),
        IsLeftCongruence s ∧ P = SetPartition.ofSetoid s ∧ P.Saturates L} := by
  let Ps : Set (SetPartition (List α)) :=
    {P | ∃ (s : Setoid (List α)), IsLeftCongruence s ∧ P = SetPartition.ofSetoid s ∧
      P.Saturates L}
  apply SetPartition.refines_antisymm
  · exact (SetPartition.partSSup_isLUB Ps).1 _
      ⟨leftNerodeSetoid L, leftNerode_isLeftCongruence L, rfl, leftNerode_saturates L⟩
  · apply (SetPartition.partSSup_isLUB Ps).2
    rintro P ⟨s, hs, rfl, hsat⟩
    rw [SetPartition.refines_iff]
    intro u v huv
    rw [SetPartition.ofSetoid_rel] at huv ⊢
    ext x
    simp only [mem_rightQuot]
    have hxu : s.r (x ++ u) (x ++ v) := isLeftCongruence_append hs huv x
    constructor
    · intro hxuL
      exact (SetPartition.saturates_iff _ _).mp hsat (x ++ u) (x ++ v)
        ((SetPartition.ofSetoid_rel s _ _).mpr hxu) hxuL
    · intro hxvL
      exact (SetPartition.saturates_iff _ _).mp hsat (x ++ v) (x ++ u)
        ((SetPartition.ofSetoid_rel s _ _).mpr (s.symm hxu)) hxvL

/-- **Definition 11 (Right Automata Congruence `~^r_N`):** `u ~^r_N v ↔ post_u^N(I) = post_v^N(I)`. -/
def rightAutoSetoid [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) : Setoid (List α) where
  r u v := postStart N u = postStart N v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- **Definition 11 (Left Automata Congruence `~^l_N`):** `u ~^l_N v ↔ pre_u^N(F) = pre_v^N(F)`. -/
def leftAutoSetoid [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) : Setoid (List α) where
  r u v := preAccept N u = preAccept N v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- **Appendix A (`lemma:automata-cong`):** `~^r_N` is a right congruence. -/
theorem rightAuto_isRightCongruence [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    IsRightCongruence (rightAutoSetoid N) := by
  intro u v huv a
  change postStart N (u ++ [a]) = postStart N (v ++ [a])
  rw [postStart_append, postStart_append, huv]

/-- `~^l_N` is a left congruence. -/
theorem leftAuto_isLeftCongruence [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    IsLeftCongruence (leftAutoSetoid N) := by
  intro u v huv a
  change preAccept N (a :: u) = preAccept N (a :: v)
  rw [preAccept_cons, preAccept_cons, huv]

/-- `P_{~^r_N}` saturates `L(N)`. -/
theorem rightAuto_saturates [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    (SetPartition.ofSetoid (rightAutoSetoid N)).Saturates (nfaLang N) := by
  rw [SetPartition.saturates_iff]
  intro u v huv hu
  rw [SetPartition.ofSetoid_rel] at huv
  change postStart N u = postStart N v at huv
  change N.accepts u at hu
  change N.accepts v
  rw [← RS59NFA.subsetDFA_accepts N u] at hu
  rw [← RS59NFA.subsetDFA_accepts N v]
  unfold RS59DFA.accepts
  change (RS59NFA.subsetDFA N).accept (postStart N v) = true
  rw [← huv]
  exact hu

/-- `P_{~^l_N}` saturates `L(N)`. -/
theorem leftAuto_saturates [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    (SetPartition.ofSetoid (leftAutoSetoid N)).Saturates (nfaLang N) := by
  rw [SetPartition.saturates_iff]
  intro u v huv hu
  rw [SetPartition.ofSetoid_rel] at huv
  change preAccept N u = preAccept N v at huv
  change N.accepts u at hu
  change N.accepts v
  rw [← List.reverse_reverse u, ← nfaRev_accepts N,
    ← RS59NFA.subsetDFA_accepts (nfaRev N)] at hu
  rw [← List.reverse_reverse v, ← nfaRev_accepts N,
    ← RS59NFA.subsetDFA_accepts (nfaRev N)]
  unfold RS59DFA.accepts
  change (RS59NFA.subsetDFA (nfaRev N)).accept (preAccept N v) = true
  rw [← huv]
  exact hu

/-- **Definition 13 (`Min^r(L)`):** minimal congruence DFA `Hr(~^r_L, L)`. -/
noncomputable def minR (L : Set (List α)) :
    RS59DFA (Quotient (rightNerodeSetoid L)) α :=
  Hr (rightNerodeSetoid L) (rightNerode_isRightCongruence L) L

/-- **Definition 13 (`Min^l(L)`):** minimal congruence co-DFA `Hl(~^l_L, L)`. -/
noncomputable def minL (L : Set (List α)) :
    RS59NFA (Quotient (leftNerodeSetoid L)) α :=
  Hl (leftNerodeSetoid L) (leftNerode_isLeftCongruence L) L

/-- **Definition 13 (`Det^r(N)` / `Ar`):** automata-congruence DFA `Hr(~^r_N, L(N))`. -/
noncomputable def detR [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59DFA (Quotient (rightAutoSetoid N)) α :=
  Hr (rightAutoSetoid N) (rightAuto_isRightCongruence N) (nfaLang N)

/-- Alias `Ar` for `detR` (`Hr(~^r_N, L(N))`). -/
noncomputable abbrev Ar [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59DFA (Quotient (rightAutoSetoid N)) α :=
  detR N

/-- **Definition 13 (`Det^l(N)` / `Al`):** automata-congruence co-DFA `Hl(~^l_N, L(N))`. -/
noncomputable def detL [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59NFA (Quotient (leftAutoSetoid N)) α :=
  Hl (leftAutoSetoid N) (leftAuto_isLeftCongruence N) (nfaLang N)

/-- Alias `Al` for `detL` (`Hl(~^l_N, L(N))`). -/
noncomputable abbrev Al [Fintype Q] [DecidableEq Q] (N : RS59NFA Q α) :
    RS59NFA (Quotient (leftAutoSetoid N)) α :=
  detL N

-- Finite-state index of `Quotient (rightAutoSetoid N)` via surjection from reachable subsets.
noncomputable instance fintypeQuotientRightAuto [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : Fintype (Quotient (rightAutoSetoid N)) := by
  classical
  let toQuot : {S : Finset Q // ∃ u : List α, postStart N u = S} →
      Quotient (rightAutoSetoid N) :=
    fun S => Quotient.mk _ (Classical.choose S.2)
  refine Fintype.ofSurjective toQuot (fun q => ?_)
  induction q using Quotient.ind with
  | _ u =>
    refine ⟨⟨postStart N u, u, rfl⟩, ?_⟩
    exact Quotient.sound (Classical.choose_spec (⟨u, rfl⟩ : ∃ v, postStart N v = postStart N u))

-- Finite-state index of `Quotient (leftAutoSetoid N)` via surjection from co-reachable subsets.
noncomputable instance fintypeQuotientLeftAuto [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) : Fintype (Quotient (leftAutoSetoid N)) := by
  classical
  let toQuot : {S : Finset Q // ∃ u : List α, preAccept N u = S} →
      Quotient (leftAutoSetoid N) :=
    fun S => Quotient.mk _ (Classical.choose S.2)
  refine Fintype.ofSurjective toQuot (fun q => ?_)
  induction q using Quotient.ind with
  | _ u =>
    refine ⟨⟨preAccept N u, u, rfl⟩, ?_⟩
    exact Quotient.sound (Classical.choose_spec (⟨u, rfl⟩ : ∃ v, preAccept N v = preAccept N u))

/-- Every finite NFA `N` induces a finite-index `rightNerodeSetoid (nfaLang N)`. -/
@[instance_reducible] noncomputable def fintypeRightNerodeOfNFA [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) :
    Fintype (Quotient (rightNerodeSetoid (nfaLang N))) := by
  classical
  let proj : Quotient (rightAutoSetoid N) → Quotient (rightNerodeSetoid (nfaLang N)) :=
    Quotient.lift (fun u => Quotient.mk _ u) (by
      intro u v huv
      apply Quotient.sound
      change leftQuot u (nfaLang N) = leftQuot v (nfaLang N)
      ext x
      rw [mem_leftQuot_nfaLang_iff, mem_leftQuot_nfaLang_iff]
      change postStart N u = postStart N v at huv
      rw [huv])
  refine Fintype.ofSurjective proj (fun q => ?_)
  induction q using Quotient.ind with
  | _ u => exact ⟨Quotient.mk (rightAutoSetoid N) u, rfl⟩

/-- Every finite DFA `D` induces a finite-index `rightNerodeSetoid (dfaLang D)`. -/
@[instance_reducible] noncomputable def fintypeRightNerodeOfDFA [Fintype Q] (D : RS59DFA Q α) :
    Fintype (Quotient (rightNerodeSetoid (dfaLang D))) := by
  classical
  let proj : {q : Q // ∃ u : List α, D.eval u = q} →
      Quotient (rightNerodeSetoid (dfaLang D)) :=
    fun q => Quotient.mk _ (Classical.choose q.2)
  refine Fintype.ofSurjective proj (fun c => ?_)
  induction c using Quotient.ind with
  | _ u =>
    refine ⟨⟨D.eval u, u, rfl⟩, ?_⟩
    apply Quotient.sound
    ext x
    simp only [mem_leftQuot, mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append]
    rw [Classical.choose_spec (⟨u, rfl⟩ : ∃ v, D.eval v = D.eval u)]

/-- Right language of state `⟦u⟧` in `minR L` is `u⁻¹L`. -/
theorem minR_rightLang (L : Set (List α)) (u : List α) :
    dfaRightLang (minR L) (Quotient.mk (rightNerodeSetoid L) u) = leftQuot u L := by
  ext w
  simp only [dfaRightLang, minR, Set.mem_ofPred_eq, mem_leftQuot]
  rw [Hr_evalFrom]
  change propBool (∃ v ∈ L, Quotient.mk (rightNerodeSetoid L) v =
    Quotient.mk (rightNerodeSetoid L) (u ++ w)) = true ↔ u ++ w ∈ L
  rw [propBool_eq_true]
  constructor
  · rintro ⟨v, hvL, hvw⟩
    exact (SetPartition.saturates_iff _ _).mp (rightNerode_saturates L) v (u ++ w)
      ((SetPartition.ofSetoid_rel (rightNerodeSetoid L) _ _).mpr (Quotient.exact hvw)) hvL
  · intro h
    exact ⟨u ++ w, h, rfl⟩

/-- **Inline Quotient-DFA Minimality (0-BB):** `minR L` is always a minimal DFA (`IsMinimalDFA`). -/
theorem minR_isMinimal (L : Set (List α)) : IsMinimalDFA (minR L) := by
  refine ⟨Hr_reachable _ _ _, fun q₁ q₂ h => ?_⟩
  induction q₁ using Quotient.ind with
  | _ u =>
    induction q₂ using Quotient.ind with
    | _ v =>
      rw [minR_rightLang, minR_rightLang] at h
      exact Quotient.sound h

/-- **Quotient DFA construction (`Theorem 14(b)` anchor):** states are left quotients
`{u⁻¹L | u ∈ Σ*}`, transitions are `K ↦ a⁻¹K`, and accepting states satisfy `[] ∈ K`. -/
noncomputable def quotientDFA (L : Set (List α)) :
    RS59DFA {K : Set (List α) // ∃ u : List α, K = leftQuot u L} α where
  start := ⟨L, [], by simp⟩
  step K a := ⟨leftQuot [a] K.1,
    let ⟨u, hu⟩ := K.2
    ⟨u ++ [a], by rw [hu, leftQuot_append]⟩⟩
  accept K := propBool ([] ∈ K.1)

/-- `evalFrom` on `quotientDFA L` computes `x⁻¹ K.1`. -/
@[simp] theorem quotientDFA_evalFrom_val (L : Set (List α))
    (K : {K : Set (List α) // ∃ u : List α, K = leftQuot u L}) (x : List α) :
    ((quotientDFA L).evalFrom K x).1 = leftQuot x K.1 := by
  induction x generalizing K with
  | nil => simp [RS59DFA.evalFrom_nil]
  | cons a x ih =>
      rw [RS59DFA.evalFrom_cons, ih]
      change leftQuot x (leftQuot [a] K.1) = leftQuot (a :: x) K.1
      rw [← leftQuot_append]
      rfl

/-- Evaluation of `quotientDFA L` on `w` yields `w⁻¹L`. -/
@[simp] theorem quotientDFA_eval_val (L : Set (List α)) (w : List α) :
    ((quotientDFA L).eval w).1 = leftQuot w L :=
  quotientDFA_evalFrom_val L (quotientDFA L).start w

/-- `quotientDFA L` accepts `L`. -/
theorem quotientDFA_accepts (L : Set (List α)) (w : List α) :
    (quotientDFA L).accepts w ↔ w ∈ L := by
  unfold RS59DFA.accepts
  change propBool ([] ∈ ((quotientDFA L).eval w).1) = true ↔ w ∈ L
  rw [propBool_eq_true, quotientDFA_eval_val, mem_leftQuot, List.append_nil]

/-- `quotientDFA L` is minimal (`IsMinimalDFA`). -/
theorem quotientDFA_isMinimal (L : Set (List α)) : IsMinimalDFA (quotientDFA L) := by
  refine ⟨fun ⟨K, u, hu⟩ => ⟨u, Subtype.ext ((quotientDFA_eval_val L u).trans hu.symm)⟩, ?_⟩
  intro K₁ K₂ hright
  apply Subtype.ext
  ext x
  have hmem : ∀ (K : {K : Set (List α) // ∃ u : List α, K = leftQuot u L}),
      x ∈ dfaRightLang (quotientDFA L) K ↔ x ∈ K.1 := by
    intro K
    change propBool ([] ∈ ((quotientDFA L).evalFrom K x).1) = true ↔ x ∈ K.1
    rw [propBool_eq_true, quotientDFA_evalFrom_val, mem_leftQuot, List.append_nil]
  rw [← hmem K₁, hright, hmem K₂]

/-- `minR L` is isomorphic to `quotientDFA L`. -/
noncomputable def minR_iso_quotientDFA (L : Set (List α)) :
    DFAIso (minR L) (quotientDFA L) where
  toEquiv :=
    { toFun := Quotient.lift (fun u => ⟨leftQuot u L, u, rfl⟩) (by
        intro u v huv
        exact Subtype.ext huv)
      invFun := fun K => Quotient.mk (rightNerodeSetoid L) (Classical.choose K.2)
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ u =>
          apply Quotient.sound
          exact (Classical.choose_spec (⟨u, rfl⟩ : ∃ v, leftQuot u L = leftQuot v L)).symm
      right_inv := fun K => by
        apply Subtype.ext
        exact (Classical.choose_spec K.2).symm }
  map_start := rfl
  map_step q a := by
    induction q using Quotient.ind with
    | _ u =>
      apply Subtype.ext
      exact leftQuot_append u [a] L
  map_accept q := by
    induction q using Quotient.ind with
    | _ u =>
      change propBool ([] ∈ leftQuot u L) =
        propBool (∃ v ∈ L, Quotient.mk (rightNerodeSetoid L) v =
          Quotient.mk (rightNerodeSetoid L) u)
      simp only [mem_leftQuot, List.append_nil]
      congr 1
      apply propext
      constructor
      · intro huL; exact ⟨u, huL, rfl⟩
      · rintro ⟨v, hvL, huv⟩
        exact (SetPartition.saturates_iff _ _).mp (rightNerode_saturates L) v u
          ((SetPartition.ofSetoid_rel (rightNerodeSetoid L) _ _).mpr (Quotient.exact huv)) hvL

/-- **Inline Quotient-DFA Minimality (0-BB, Uniqueness):** Any minimal DFA `D` accepting `L` is
isomorphic to `minR L`. -/
noncomputable def minimalDFA_iso_minR (D : RS59DFA Q α) (L : Set (List α))
    (hmin : IsMinimalDFA D) (hlang : dfaLang D = L) :
    DFAIso D (minR L) := by
  classical
  let witness : Q → List α := fun q => Classical.choose (hmin.1 q)
  have hwSpec : ∀ q : Q, D.eval (witness q) = q := fun q => Classical.choose_spec (hmin.1 q)
  have hright : ∀ q : Q, dfaRightLang D q = leftQuot (witness q) L := by
    intro q
    ext x
    simp only [dfaRightLang, mem_leftQuot, Set.mem_ofPred_eq]
    rw [← hlang, mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append, hwSpec q]
  let f : Q → Quotient (rightNerodeSetoid L) := fun q => Quotient.mk _ (witness q)
  let g : Quotient (rightNerodeSetoid L) → Q :=
    Quotient.lift (fun u => D.eval u) (by
      intro u v huv
      apply hmin.2
      ext x
      simp only [dfaRightLang, Set.mem_ofPred_eq]
      have hx : x ∈ leftQuot u L ↔ x ∈ leftQuot v L := by rw [huv]
      simp only [mem_leftQuot, ← hlang, mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append] at hx
      exact hx)
  refine
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun q => by simp [f, g, hwSpec]
          right_inv := fun c => by
            induction c using Quotient.ind with
            | _ u =>
              apply Quotient.sound
              change leftQuot (witness (D.eval u)) L = leftQuot u L
              rw [← hright (D.eval u)]
              ext x
              simp only [dfaRightLang, mem_leftQuot, Set.mem_ofPred_eq, ← hlang, mem_dfaLang,
                RS59DFA.accepts, RS59DFA.eval_append] }
      map_start := by
        apply Quotient.sound
        change leftQuot (witness D.start) L = leftQuot [] L
        rw [← hright D.start]
        ext x
        simp only [dfaRightLang, mem_leftQuot, List.nil_append, Set.mem_ofPred_eq, ← hlang,
          mem_dfaLang, RS59DFA.accepts, RS59DFA.eval]
      map_step := fun q a => by
        apply Quotient.sound
        change leftQuot (witness (D.step q a)) L = leftQuot (witness q ++ [a]) L
        rw [← hright (D.step q a), leftQuot_append, ← hright q]
        ext x
        simp [dfaRightLang, leftQuot]
      map_accept := fun q => by
        change (minR L).accept (Quotient.mk _ (witness q)) = D.accept q
        by_cases hacc : D.accept q = true
        · have hmem : [] ∈ dfaRightLang D q := by simpa [dfaRightLang] using hacc
          rw [hright q, mem_leftQuot, List.append_nil] at hmem
          have hm : (minR L).accept (Quotient.mk _ (witness q)) = true := by
            change propBool (∃ v ∈ L, Quotient.mk (rightNerodeSetoid L) v =
              Quotient.mk (rightNerodeSetoid L) (witness q)) = true
            rw [propBool_eq_true]
            exact ⟨witness q, hmem, rfl⟩
          rw [hm, hacc]
        · have hnot : D.accept q = false := Bool.eq_false_iff.mpr hacc
          have hmem : witness q ∉ L := by
            intro hwL
            rw [← hlang, mem_dfaLang, RS59DFA.accepts, hwSpec q] at hwL
            exact hacc hwL
          have hm : (minR L).accept (Quotient.mk _ (witness q)) = false := by
            by_contra htrue
            have hbt : (minR L).accept (Quotient.mk _ (witness q)) = true := by
              cases h : (minR L).accept (Quotient.mk _ (witness q)) <;> simp_all
            change propBool (∃ v ∈ L, Quotient.mk (rightNerodeSetoid L) v =
              Quotient.mk (rightNerodeSetoid L) (witness q)) = true at hbt
            rw [propBool_eq_true] at hbt
            obtain ⟨v, hvL, hvq⟩ := hbt
            exact hmem ((SetPartition.saturates_iff _ _).mp (rightNerode_saturates L) v (witness q)
              ((SetPartition.ofSetoid_rel (rightNerodeSetoid L) _ _).mpr (Quotient.exact hvq))
              hvL)
          rw [hm, hnot] }

/-- **Inline Quotient-DFA Minimality (Cardinality Bound):** Any finite DFA `D'` accepting `L`
has at least as many states as `minR L`, and any minimal DFA `D` for `L` satisfies `|Q| ≤ |Q'|`. -/
theorem minR_card_le [Fintype Q] (D' : RS59DFA Q α) (L : Set (List α))
    (hlang : dfaLang D' = L)
    [Fintype (Quotient (rightNerodeSetoid L))] :
    Fintype.card (Quotient (rightNerodeSetoid L)) ≤ Fintype.card Q := by
  classical
  let f : Quotient (rightNerodeSetoid L) → Q :=
    fun c => D'.eval (Quotient.out c)
  have hinj : Function.Injective f := by
    intro c₁ c₂ hfc
    have h1 := Quotient.out_eq c₁
    have h2 := Quotient.out_eq c₂
    rw [← h1, ← h2]
    apply Quotient.sound
    ext x
    simp only [mem_leftQuot, ← hlang, mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append]
    change D'.accept (D'.evalFrom (f c₁) x) = true ↔ D'.accept (D'.evalFrom (f c₂) x) = true
    rw [hfc]
  exact Fintype.card_le_of_injective f hinj

/-- Any minimal DFA `D` for `L` has minimum state count among all finite DFAs accepting `L`. -/
theorem minimalDFA_card_le [Fintype Q] {Q' : Type} [Fintype Q']
    (D : RS59DFA Q α) (D' : RS59DFA Q' α) (L : Set (List α))
    (hmin : IsMinimalDFA D) (hD : dfaLang D = L) (hD' : dfaLang D' = L) :
    Fintype.card Q ≤ Fintype.card Q' := by
  subst hD
  have : Fintype (Quotient (rightNerodeSetoid (dfaLang D))) := fintypeRightNerodeOfDFA D
  have hiso := minimalDFA_iso_minR D (dfaLang D) hmin rfl
  rw [Fintype.card_congr hiso.toEquiv]
  exact minR_card_le D' (dfaLang D) hD'

/-- Any two minimal DFAs recognizing the same language `L` are isomorphic. -/
noncomputable def minimalDFA_unique_iso {Q₁ Q₂ : Type}
    (D₁ : RS59DFA Q₁ α) (D₂ : RS59DFA Q₂ α) (L : Set (List α))
    (h₁ : IsMinimalDFA D₁) (h₂ : IsMinimalDFA D₂)
    (hL₁ : dfaLang D₁ = L) (hL₂ : dfaLang D₂ = L) :
    DFAIso D₁ D₂ :=
  (minimalDFA_iso_minR D₁ L h₁ hL₁).trans (minimalDFA_iso_minR D₂ L h₂ hL₂).symm

end NerodeAndDet

end PNP.GantyGV19CongruenceAutomataCore
