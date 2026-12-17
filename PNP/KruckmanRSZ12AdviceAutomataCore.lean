/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.Ang87DFAMyhillNerodeCore
import PNP.RS59FiniteAutomataCore

/-!
# Automata with Advice and the String Myhill–Nerode Theorem (`PNP.KruckmanRSZ12AdviceAutomataCore`)

This module formalizes deterministic finite-state automata with infinite advice tapes and
the finite-string Myhill–Nerode characterization from Alex Kruckman, Sasha Rubin, John Sheridan,
and Ben Zax, *"A Myhill-Nerode theorem for automata with advice"* (GandALF 2012, EPTCS Vol. 96,
pp. 238–246, `doi:10.4204/EPTCS.96.18`, `arXiv:1210.2462v1`):

1. **Automata with Advice (`AdviceAutomaton`, `RegularWithAdvice`, `IsRegularWithAdvice`,
   `REGA`):**
   - Bridges `RS59FiniteAutomataCore.RS59DFA` and `Ang87DFAMyhillNerodeCore.AngDFA` with the
     advice-equipped deterministic model `AdviceAutomaton α Γ Q` reading an infinite advice
     stream `A : ℕ → Γ` in lockstep with the finite input word `w : List α`.
   - Proves `REGA 0` is empty (`rega_zero_empty`), `REGA 1` coincides with classical regular
     languages (`rega_one_iff_isRegularLang`), advice-alphabet monotonicity (`rega_mono`),
     invariance of classical regularity under arbitrary advice (`regular_implies_regularWithAdvice`),
     and that every unary language is regular with 2-letter advice (`unary_regularWithAdvice`).
2. **Length-Sliced Myhill–Nerode Congruence (`SliceNerode`, `sliceNerodeIndex`,
   `BoundedSliceNerode`) and Theorem 4:**
   - Restricts `Ang87DFAMyhillNerodeCore.NerodeEquiv L` to fixed-length slices `SliceWord α n`.
   - Proves **Theorem 4** (`theorem4_myhill_nerode_with_advice`): `L` is regular with advice iff
     `∃ k, ∀ n, sliceNerodeIndex L n ≤ k`, via a constructive `2 * k`-state advice automaton on
     `Fin k × Bool`.
3. **Separations & Bound Sharpness:**
   - Proves `{0^n 1^n | n ∈ ℕ}` (`zeroNOneNLang`) is not regular with advice
     (`not_isRegularWithAdvice_zeroN_oneN`).
   - Proves the `2 * k` state bound is sharp at `k = 1` using the even-length unary language
     (`evenLength_boundedSlice_one`, `evenLength_not_one_state_advice`).
-/

set_option autoImplicit false

namespace PNP.KruckmanRSZ12AdviceAutomataCore

open PNP.Ang87DFAMyhillNerodeCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Bridges and Automata with Advice -/

/-- Converts an `RS59DFA Q α` into an `AngDFA α Q` with identical semantics. -/
def angDFAOfRS59 {Q α : Type} (M : RS59DFA Q α) : AngDFA α Q where
  start := M.start
  step := M.step
  accept := M.accept

/-- Converts an `AngDFA α Q` into an `RS59DFA Q α` with identical semantics. -/
def rs59OfAngDFA {α Q : Type} (M : AngDFA α Q) : RS59DFA Q α where
  start := M.start
  step := M.step
  accept := M.accept

/-- `angDFAOfRS59` preserves `evalFrom` / `runFrom` from every state. -/
theorem angDFAOfRS59_runFrom {Q α : Type} (M : RS59DFA Q α) (q : Q) (w : List α) :
    (angDFAOfRS59 M).runFrom q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- `angDFAOfRS59` recognizes the same Boolean language as `M.acceptsBool`. -/
theorem angDFAOfRS59_lang {Q α : Type} (M : RS59DFA Q α) :
    (angDFAOfRS59 M).lang = M.acceptsBool := by
  funext w
  dsimp only [AngDFA.lang, AngDFA.eval, AngDFA.run, RS59DFA.acceptsBool, RS59DFA.eval]
  rw [angDFAOfRS59_runFrom]
  rfl

/-- `rs59OfAngDFA` preserves `runFrom` / `evalFrom` from every state. -/
theorem rs59OfAngDFA_evalFrom {α Q : Type} (M : AngDFA α Q) (q : Q) (w : List α) :
    (rs59OfAngDFA M).evalFrom q w = M.runFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- `rs59OfAngDFA` recognizes the exact same language as `M.lang`. -/
theorem rs59OfAngDFA_acceptsBool {α Q : Type} (M : AngDFA α Q) :
    (rs59OfAngDFA M).acceptsBool = M.lang := by
  funext w
  dsimp only [RS59DFA.acceptsBool, RS59DFA.eval, AngDFA.lang, AngDFA.eval, AngDFA.run]
  rw [rs59OfAngDFA_evalFrom]
  rfl

/-- A deterministic finite-state automaton equipped to read an advice symbol from `Γ`
at each input step alongside the input symbol from `Σ`. -/
structure AdviceAutomaton (α Γ Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition consuming current state, advice symbol, and input symbol.
  step : Q → Γ → α → Q
  -- Boolean acceptance predicate on states.
  accept : Q → Bool

namespace AdviceAutomaton

/-- Extended run of `M` under advice `A : ℕ → Γ` starting at advice index `i` and state `q`. -/
def runFrom {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) :
    ℕ → Q → List α → Q
  | _, q, [] => q
  | i, q, a :: w => M.runFrom A (i + 1) (M.step q (A i) a) w

/-- State reached from `M.start` at advice offset `0` after reading `w`. -/
def run {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) (w : List α) : Q :=
  M.runFrom A 0 M.start w

/-- Boolean decision of `M` with advice `A` on input `w`. -/
def eval {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) (w : List α) : Bool :=
  M.accept (M.run A w)

/-- Language accepted by `M` with advice `A` as a Boolean predicate `List α → Bool`. -/
def lang {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) : List α → Bool :=
  M.eval A

/-- Running on the empty input leaves the state unchanged. -/
@[simp] theorem runFrom_nil {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) : M.runFrom A i q [] = q := rfl

/-- Running on `a :: w` from advice position `i` advances to position `i + 1`. -/
@[simp] theorem runFrom_cons {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (a : α) (w : List α) :
    M.runFrom A i q (a :: w) = M.runFrom A (i + 1) (M.step q (A i) a) w := rfl

/-- Concatenating inputs shifts the advice offset by `u.length`. -/
theorem runFrom_append {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (u v : List α) :
    M.runFrom A i q (u ++ v) = M.runFrom A (i + u.length) (M.runFrom A i q u) v := by
  induction u generalizing i q with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, runFrom_cons, List.length_cons]
      rw [ih (i + 1) (M.step q (A i) a), show i + 1 + u.length = i + (u.length + 1) by omega]

/-- Running on `[]` returns `M.start`. -/
@[simp] theorem run_nil {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) :
    M.run A [] = M.start := rfl

/-- Running on `u ++ v` continues from `M.run A u` at advice position `u.length`. -/
theorem run_append {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) (u v : List α) :
    M.run A (u ++ v) = M.runFrom A u.length (M.run A u) v := by
  dsimp only [run]
  rw [M.runFrom_append A 0 M.start u v, Nat.zero_add]

/-- Appending one symbol `a` steps using `A u.length`. -/
@[simp] theorem run_snoc {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (u : List α) (a : α) :
    M.run A (u ++ [a]) = M.step (M.run A u) (A u.length) a := by
  rw [run_append]; rfl

/-- Evaluating `M` on `u ++ v` depends on `u` only via `M.run A u` and `u.length`. -/
theorem eval_append {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) (u v : List α) :
    M.eval A (u ++ v) = M.accept (M.runFrom A u.length (M.run A u) v) := by
  simp only [eval, run_append]

/-- Re-indexes the state space of an `AdviceAutomaton` along an equivalence `e : Q ≃ Q'`. -/
def mapEquiv {α Γ Q Q' : Type} (e : Q ≃ Q') (M : AdviceAutomaton α Γ Q) :
    AdviceAutomaton α Γ Q' where
  start := e M.start
  step q' b a := e (M.step (e.symm q') b a)
  accept q' := M.accept (e.symm q')

/-- `mapEquiv` commutes with `runFrom`. -/
theorem mapEquiv_runFrom {α Γ Q Q' : Type} (e : Q ≃ Q') (M : AdviceAutomaton α Γ Q)
    (A : ℕ → Γ) (i : ℕ) (q : Q) (w : List α) :
    (M.mapEquiv e).runFrom A i (e q) w = e (M.runFrom A i q w) := by
  induction w generalizing i q with
  | nil => rfl
  | cons a w ih =>
      simp only [runFrom_cons, mapEquiv]
      rw [Equiv.symm_apply_apply]
      exact ih (i + 1) (M.step q (A i) a)

/-- `mapEquiv` preserves the accepted language for every advice sequence `A`. -/
theorem mapEquiv_lang {α Γ Q Q' : Type} (e : Q ≃ Q') (M : AdviceAutomaton α Γ Q)
    (A : ℕ → Γ) : (M.mapEquiv e).lang A = M.lang A := by
  funext w
  dsimp only [lang, eval, run]
  change (M.mapEquiv e).accept ((M.mapEquiv e).runFrom A 0 (e M.start) w) =
    M.accept (M.runFrom A 0 M.start w)
  rw [mapEquiv_runFrom]
  simp only [mapEquiv, Equiv.symm_apply_apply]

/-- Pulls back an `AdviceAutomaton` along an advice-alphabet map `f : Γ → Γ'`. -/
def mapAdvice {α Γ Γ' Q : Type} (f : Γ → Γ') (M : AdviceAutomaton α Γ' Q) :
    AdviceAutomaton α Γ Q where
  start := M.start
  step q b a := M.step q (f b) a
  accept := M.accept

/-- `mapAdvice f` simulates `M` on the mapped advice sequence `f ∘ A`. -/
theorem mapAdvice_runFrom {α Γ Γ' Q : Type} (f : Γ → Γ') (M : AdviceAutomaton α Γ' Q)
    (A : ℕ → Γ) (i : ℕ) (q : Q) (w : List α) :
    (M.mapAdvice f).runFrom A i q w = M.runFrom (fun n => f (A n)) i q w := by
  induction w generalizing i q with
  | nil => rfl
  | cons a w ih => exact ih (i + 1) (M.step q (f (A i)) a)

/-- `mapAdvice f` recognizes the same language as `M` under `fun n => f (A n)`. -/
theorem mapAdvice_lang {α Γ Γ' Q : Type} (f : Γ → Γ') (M : AdviceAutomaton α Γ' Q)
    (A : ℕ → Γ) : (M.mapAdvice f).lang A = M.lang (fun n => f (A n)) := by
  funext w
  dsimp only [lang, eval, run]
  have hstart : (M.mapAdvice f).start = M.start := rfl
  have hacc : (M.mapAdvice f).accept = M.accept := rfl
  rw [hacc, hstart, mapAdvice_runFrom]

/-- Converts a classical `AngDFA` into an `AdviceAutomaton` ignoring the advice symbol. -/
def ofAngDFA {α Γ Q : Type} (M : AngDFA α Q) : AdviceAutomaton α Γ Q where
  start := M.start
  step q _ a := M.step q a
  accept := M.accept

/-- `ofAngDFA` matches `M.runFrom` for any advice stream `A`. -/
theorem ofAngDFA_runFrom {α Γ Q : Type} (M : AngDFA α Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (w : List α) :
    (ofAngDFA (Γ := Γ) M).runFrom A i q w = M.runFrom q w := by
  induction w generalizing i q with
  | nil => rfl
  | cons a w ih => exact ih (i + 1) (M.step q a)

/-- `ofAngDFA` accepts the exact same language as `M` regardless of advice `A`. -/
theorem ofAngDFA_lang {α Γ Q : Type} (M : AngDFA α Q) (A : ℕ → Γ) :
    (ofAngDFA (Γ := Γ) M).lang A = M.lang := by
  funext w
  dsimp only [lang, eval, run, AngDFA.lang, AngDFA.eval, AngDFA.run]
  have hstart : (ofAngDFA (Γ := Γ) M).start = M.start := rfl
  have hacc : (ofAngDFA (Γ := Γ) M).accept = M.accept := rfl
  rw [hacc, hstart, ofAngDFA_runFrom]

/-- Projects a singleton-advice automaton `AdviceAutomaton α (Fin 1) Q` to an `AngDFA`. -/
def toAngDFA {α Q : Type} (M : AdviceAutomaton α (Fin 1) Q) : AngDFA α Q where
  start := M.start
  step q a := M.step q 0 a
  accept := M.accept

/-- Any `AdviceAutomaton α (Fin 1) Q` agrees with `toAngDFA` for every `A : ℕ → Fin 1`. -/
theorem toAngDFA_runFrom {α Q : Type} (M : AdviceAutomaton α (Fin 1) Q)
    (A : ℕ → Fin 1) (i : ℕ) (q : Q) (w : List α) :
    M.toAngDFA.runFrom q w = M.runFrom A i q w := by
  induction w generalizing i q with
  | nil => rfl
  | cons a w ih =>
      simp only [AngDFA.runFrom_cons, runFrom_cons, toAngDFA]
      have hA : A i = 0 := Fin.eq_zero (A i)
      rw [hA]
      exact ih (i + 1) (M.step q 0 a)

/-- For any `A : ℕ → Fin 1`, `M.toAngDFA.lang = M.lang A`. -/
theorem toAngDFA_lang {α Q : Type} (M : AdviceAutomaton α (Fin 1) Q) (A : ℕ → Fin 1) :
    M.toAngDFA.lang = M.lang A := by
  funext w
  dsimp only [AngDFA.lang, AngDFA.eval, AngDFA.run, lang, eval, run]
  have hstart : M.toAngDFA.start = M.start := rfl
  have hacc : M.toAngDFA.accept = M.accept := rfl
  rw [hacc, hstart, toAngDFA_runFrom M A 0 M.start w]

end AdviceAutomaton

/-- Language `L` is regular with fixed advice `A : ℕ → Γ`. -/
def RegularWithAdvice {α Γ : Type} (A : ℕ → Γ) (L : List α → Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : AdviceAutomaton α Γ Q), M.lang A = L

/-- Language `L` is regular with advice if some finite advice alphabet `Γ` and advice
stream `A : ℕ → Γ` witness `RegularWithAdvice A L`. -/
def IsRegularWithAdvice {α : Type} (L : List α → Bool) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (A : ℕ → Γ), RegularWithAdvice A L

/-- Class `REGA k`: languages recognizable with an advice alphabet of size `k`. -/
def REGA {α : Type} (k : ℕ) (L : List α → Bool) : Prop :=
  ∃ A : ℕ → Fin k, RegularWithAdvice A L

/-- `REGA 0` is empty because `Fin 0` admits no infinite advice stream. -/
theorem rega_zero_empty {α : Type} (L : List α → Bool) : ¬ REGA 0 L := by
  rintro ⟨A, _⟩
  exact Fin.elim0 (A 0)

/-- `REGA` is monotone in the advice alphabet size `k`. -/
theorem rega_mono {α : Type} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {L : List α → Bool} :
    REGA k₁ L → REGA k₂ L := by
  rintro ⟨A, Q, hQ, M, hM⟩
  refine ⟨fun n => Fin.castLE hk (A n), Q, hQ, M.mapAdvice (fun x =>
    if h : x.val < k₁ then ⟨x.val, h⟩ else ⟨0, Fin.pos (A 0)⟩), ?_⟩
  rw [AdviceAutomaton.mapAdvice_lang]
  have hfun : (fun n => if h : (Fin.castLE hk (A n)).val < k₁ then ⟨(Fin.castLE hk (A n)).val, h⟩
      else ⟨0, Fin.pos (A 0)⟩) = A := by
    funext n
    simp
  rw [hfun, hM]

/-- Every classical regular language is regular with any advice stream `A`. -/
theorem regular_implies_regularWithAdvice {α Γ : Type} (A : ℕ → Γ) {L : List α → Bool}
    (hReg : AngDFA.IsRegularLang L) : RegularWithAdvice A L := by
  obtain ⟨Q, hQ, M, hM⟩ := hReg
  exact ⟨Q, hQ, AdviceAutomaton.ofAngDFA M, by rw [AdviceAutomaton.ofAngDFA_lang, hM]⟩

/-- Every classical regular language is regular with advice. -/
theorem regular_implies_isRegularWithAdvice {α : Type} {L : List α → Bool}
    (hReg : AngDFA.IsRegularLang L) : IsRegularWithAdvice L :=
  ⟨Fin 1, inferInstance, fun _ => 0, regular_implies_regularWithAdvice _ hReg⟩

/-- `REGA 1` coincides exactly with the classical regular languages. -/
theorem rega_one_iff_isRegularLang {α : Type} (L : List α → Bool) :
    REGA 1 L ↔ AngDFA.IsRegularLang L := by
  constructor
  · rintro ⟨A, Q, hQ, M, hM⟩
    exact ⟨Q, hQ, M.toAngDFA, by rw [M.toAngDFA_lang A, hM]⟩
  · intro hReg
    exact ⟨fun _ => 0, regular_implies_regularWithAdvice _ hReg⟩

/-- Every `IsRegularWithAdvice L` lies in `REGA (Fintype.card Γ)` for its witnessing `Γ`. -/
theorem isRegularWithAdvice_iff_exists_rega {α : Type} (L : List α → Bool) :
    IsRegularWithAdvice L ↔ ∃ k : ℕ, REGA k L := by
  constructor
  · rintro ⟨Γ, hΓ, A, Q, hQ, M, hM⟩
    let e := Fintype.equivFin Γ
    refine ⟨Fintype.card Γ, fun n => e (A n), Q, hQ, M.mapAdvice e.symm, ?_⟩
    rw [AdviceAutomaton.mapAdvice_lang]
    simpa [Function.comp] using hM
  · rintro ⟨k, A, hA⟩
    exact ⟨Fin k, inferInstance, A, hA⟩

/-- Every unary language `L : List (Fin 1) → Bool` is in `REGA 2` via its characteristic
sequence. -/
theorem unary_regularWithAdvice (L : List (Fin 1) → Bool) :
    REGA 2 L := by
  let A : ℕ → Fin 2 := fun n => if L (List.replicate (n + 1) 0) then 1 else 0
  let M : AdviceAutomaton (Fin 1) (Fin 2) Bool :=
    { start := L []
      step := fun _ b _ => decide (b = 1)
      accept := id }
  refine ⟨A, Bool, inferInstance, M, ?_⟩
  funext w
  dsimp only [AdviceAutomaton.lang, AdviceAutomaton.eval, AdviceAutomaton.run]
  have hrun : ∀ (i : ℕ) (q : Bool) (u : List (Fin 1)),
      M.runFrom A i q u = if u = [] then q else decide (A (i + u.length - 1) = 1) := by
    intro i q u
    induction u generalizing i q with
    | nil => simp
    | cons a u ih =>
        cases u with
        | nil =>
            simp [M]
        | cons b u' =>
            rw [AdviceAutomaton.runFrom_cons, ih (i + 1) (M.step q (A i) a)]
            simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons]
            exact congrArg (fun idx => decide (A idx = 1)) (by omega)
  rw [hrun 0 M.start w]
  cases w with
  | nil => simp [M]
  | cons a w' =>
      have hw_eq : List.replicate (w'.length + 1) 0 = a :: w' := by
        symm
        rw [List.eq_replicate_iff]
        exact ⟨rfl, fun x _ => Fin.eq_zero x⟩
      simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons, Nat.zero_add,
        Nat.add_sub_cancel]
      dsimp only [M, A]
      simp [hw_eq]

/-! ## Section 2: Slice Myhill–Nerode Congruence and Theorem 4 -/

/-- The finite type of length-`n` strings over alphabet `Σ`. -/
abbrev SliceWord (α : Type) (n : ℕ) : Type := { w : List α // w.length = n }

/-- Equivalence between `Fin n → Σ` and `SliceWord α n`. -/
def sliceWordEquiv (α : Type) (n : ℕ) : (Fin n → α) ≃ SliceWord α n where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1[i.val]'(lt_of_lt_of_eq i.isLt w.2.symm)
  left_inv f := by
    funext i
    simp
  right_inv w := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [w.2]
    · intro i h1 h2
      simp

instance instFintypeSliceWord (α : Type) [Fintype α] (n : ℕ) : Fintype (SliceWord α n) :=
  Fintype.ofEquiv (Fin n → α) (sliceWordEquiv α n)

/-- Length-`n` slice Myhill–Nerode congruence `≡_{L, n}`: two length-`n` strings are
equivalent iff they share all distinguishing suffixes in `List α`. -/
def SliceNerode {α : Type} (L : List α → Bool) (n : ℕ) (u v : SliceWord α n) : Prop :=
  NerodeEquiv L u.1 v.1

/-- `SliceNerode L n` is an equivalence relation on `SliceWord α n`. -/
theorem sliceNerode_equivalence {α : Type} (L : List α → Bool) (n : ℕ) :
    Equivalence (SliceNerode L n) where
  refl u := (nerodeEquiv_equivalence L).refl u.1
  symm h := (nerodeEquiv_equivalence L).symm h
  trans h₁ h₂ := (nerodeEquiv_equivalence L).trans h₁ h₂

/-- Setoid induced by `SliceNerode L n`. -/
def sliceNerodeSetoid {α : Type} (L : List α → Bool) (n : ℕ) : Setoid (SliceWord α n) where
  r := SliceNerode L n
  iseqv := sliceNerode_equivalence L n

/-- Quotient of length-`n` equivalence classes under `SliceNerode L n`. -/
abbrev SliceNerodeState {α : Type} (L : List α → Bool) (n : ℕ) : Type :=
  Quotient (sliceNerodeSetoid L n)

/-- Number of `≡_{L, n}` equivalence classes on length-`n` strings. -/
noncomputable def sliceNerodeIndex {α : Type} (L : List α → Bool) (n : ℕ) : ℕ :=
  Nat.card (SliceNerodeState L n)

/-- Uniform slice-index bound: for every length `n`, `SliceNerodeState L n` is finite and
has at most `k` classes. -/
def BoundedSliceNerode {α : Type} (L : List α → Bool) (k : ℕ) : Prop :=
  ∀ n : ℕ, Finite (SliceNerodeState L n) ∧ sliceNerodeIndex L n ≤ k

/-- Length-`0` slice always contains the empty string class `⟦⟨[], rfl⟩⟧`. -/
theorem sliceNerodeState_zero_nonempty {α : Type} (L : List α → Bool) :
    Nonempty (SliceNerodeState L 0) :=
  ⟨⟦⟨[], rfl⟩⟧⟩

/-- Any uniform slice-index bound `BoundedSliceNerode L k` forces `1 ≤ k`. -/
theorem boundedSliceNerode_pos {α : Type} {L : List α → Bool} {k : ℕ}
    (hk : BoundedSliceNerode L k) : 1 ≤ k := by
  obtain ⟨hfin0, hle0⟩ := hk 0
  have hne := sliceNerodeState_zero_nonempty L
  have hpos : 0 < sliceNerodeIndex L 0 :=
    Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨hne, hfin0⟩)
  exact Nat.le_trans hpos hle0

/-- Two length-`n` prefixes reaching the same state of `M` under advice `A` are
`SliceNerode`-equivalent. -/
theorem advice_run_eq_imp_sliceNerode {α Γ Q : Type} (M : AdviceAutomaton α Γ Q)
    (A : ℕ → Γ) {L : List α → Bool} (hL : M.lang A = L) {n : ℕ}
    {u v : SliceWord α n} (hrun : M.run A u.1 = M.run A v.1) :
    SliceNerode L n u v := by
  intro z
  rw [← hL]
  change M.eval A (u.1 ++ z) = M.eval A (v.1 ++ z)
  rw [M.eval_append, M.eval_append, u.2, v.2, hrun]

/-- **Forward Direction of Theorem 4:**
Any finite-state advice automaton recognizing `L` bounds `sliceNerodeIndex L n` at every
length `n` by `Fintype.card Q`. -/
theorem adviceAutomaton_boundedSliceNerode {α Γ Q : Type} [Fintype Q]
    (M : AdviceAutomaton α Γ Q) (A : ℕ → Γ) {L : List α → Bool} (hL : M.lang A = L) :
    BoundedSliceNerode L (Fintype.card Q) := by
  intro n
  let f : SliceNerodeState L n → Q := fun c => M.run A (Quotient.out c).1
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hner : SliceNerode L n (Quotient.out c₁) (Quotient.out c₂) :=
      advice_run_eq_imp_sliceNerode M A hL heq
    calc
      c₁ = ⟦Quotient.out c₁⟧ := (Quotient.out_eq c₁).symm
      _ = ⟦Quotient.out c₂⟧ := Quotient.sound hner
      _ = c₂ := Quotient.out_eq c₂
  have hfin : Finite (SliceNerodeState L n) := Finite.of_injective f hinj
  refine ⟨hfin, ?_⟩
  unfold sliceNerodeIndex
  rw [← Nat.card_eq_fintype_card (α := Q)]
  exact Nat.card_le_card_of_injective f hinj

/-- Any `k` pairwise-distinguishable length-`n` prefixes force `k ≤ sliceNerodeIndex L n`
and hence `k ≤ Fintype.card Q` in every advice automaton recognizing `L`. -/
theorem pairwiseDistinguishable_slice_le {α : Type} {L : List α → Bool} {n k : ℕ}
    [Finite (SliceNerodeState L n)] (p : Fin k → SliceWord α n)
    (hp : PairwiseDistinguishable L (fun i => (p i).1)) :
    k ≤ sliceNerodeIndex L n := by
  have hinj : Function.Injective (fun i : Fin k => (⟦p i⟧ : SliceNerodeState L n)) := by
    intro i j hij
    by_contra hne
    obtain ⟨z, hz⟩ := hp i j hne
    exact hz (Quotient.exact hij z)
  calc
    k = Nat.card (Fin k) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ Nat.card (SliceNerodeState L n) := Nat.card_le_card_of_injective _ hinj

private noncomputable def sliceClassAccept {α : Type} (L : List α → Bool) (n : ℕ) :
    SliceNerodeState L n → Bool :=
  Quotient.lift (fun w : SliceWord α n => L w.1)
    (fun _ _ h => nerodeEquiv_eval_nil h)

private def sliceClassAdvance {α : Type} (L : List α → Bool) (n : ℕ)
    (c : SliceNerodeState L n) (a : α) : SliceNerodeState L (n + 1) :=
  Quotient.lift (s := sliceNerodeSetoid L n)
    (fun w : SliceWord α n =>
      (⟦⟨w.1 ++ [a], by simp [w.2]⟩⟧ : SliceNerodeState L (n + 1)))
    (fun _ _ (h : SliceNerode L n _ _) => Quotient.sound (nerodeEquiv_snoc h a)) c

private theorem sliceClassAdvance_mk {α : Type} (L : List α → Bool) {n : ℕ}
    (w : SliceWord α n) (a : α) :
    sliceClassAdvance L n ⟦w⟧ a = ⟦⟨w.1 ++ [a], by simp [w.2]⟩⟧ := rfl

private noncomputable def sliceClassEmb {α : Type} (L : List α → Bool) (k : ℕ)
    (hk : BoundedSliceNerode L k) (n : ℕ) :
    { f : SliceNerodeState L n → Fin k // Function.Injective f } :=
  let _hfin : Finite (SliceNerodeState L n) := (hk n).1
  let _inst : Fintype (SliceNerodeState L n) := Fintype.ofFinite _
  let hle : Fintype.card (SliceNerodeState L n) ≤ k := by
    simpa only [sliceNerodeIndex, Nat.card_eq_fintype_card] using (hk n).2
  let e := Fintype.equivFin (SliceNerodeState L n)
  ⟨fun c => Fin.castLE hle (e c), fun _ _ h => by
    apply e.injective
    apply Fin.ext
    simpa using congrArg Fin.val h⟩

private noncomputable def sliceStateMap {α : Type} (L : List α → Bool) (k : ℕ)
    (hk : BoundedSliceNerode L k) (n : ℕ) (c : SliceNerodeState L n) : Fin k × Bool :=
  match n with
  | 0 => (⟨0, boundedSliceNerode_pos hk⟩, L [])
  | n' + 1 => ((sliceClassEmb L k hk (n' + 1)).1 c, sliceClassAccept L (n' + 1) c)

private theorem sliceStateMap_injective {α : Type} (L : List α → Bool) (k : ℕ)
    (hk : BoundedSliceNerode L k) (n : ℕ) :
    Function.Injective (sliceStateMap L k hk n) := by
  cases n with
  | zero =>
      intro c₁ c₂ _
      induction c₁ using Quotient.ind with
      | _ w₁ =>
          induction c₂ using Quotient.ind with
          | _ w₂ =>
              have h1 : w₁ = ⟨[], rfl⟩ := Subtype.ext (List.eq_nil_of_length_eq_zero w₁.2)
              have h2 : w₂ = ⟨[], rfl⟩ := Subtype.ext (List.eq_nil_of_length_eq_zero w₂.2)
              rw [h1, h2]
  | succ n' =>
      intro c₁ c₂ heq
      exact (sliceClassEmb L k hk (n' + 1)).2 (congrArg Prod.fst heq)

private theorem sliceStateMap_snd {α : Type} (L : List α → Bool) (k : ℕ)
    (hk : BoundedSliceNerode L k) (n : ℕ) (w : SliceWord α n) :
    (sliceStateMap L k hk n ⟦w⟧).2 = L w.1 := by
  cases n with
  | zero =>
      have hw : w.1 = [] := List.eq_nil_of_length_eq_zero w.2
      simp only [sliceStateMap, hw]
  | succ n' =>
      rfl

/-- **Converse Direction of Theorem 4 (`2 * k`-state Constructive Automaton):**
If `Σ` is finite and `L` has at most `k` `≡_{L, n}`-classes at every length `n`, then `L` is
recognized by an explicit `(2 * k)`-state `AdviceAutomaton` over `Fin k × Bool`. -/
theorem boundedSliceNerode_to_adviceAutomaton {α : Type} [Fintype α]
    {L : List α → Bool} {k : ℕ} (hk : BoundedSliceNerode L k) :
    ∃ (Γ : Type) (_ : Fintype Γ) (A : ℕ → Γ) (M : AdviceAutomaton α Γ (Fin k × Bool)),
      Fintype.card (Fin k × Bool) = 2 * k ∧ M.lang A = L := by
  classical
  let Q := Fin k × Bool
  let Γ := Q × α → Q
  let q₀ : Q := (⟨0, boundedSliceNerode_pos hk⟩, L [])
  let M : AdviceAutomaton α Γ Q :=
    { start := q₀
      step := fun q c a => c (q, a)
      accept := Prod.snd }
  let A : ℕ → Γ := fun n p =>
    if h : ∃ c : SliceNerodeState L n, sliceStateMap L k hk n c = p.1 then
      sliceStateMap L k hk (n + 1) (sliceClassAdvance L n (Classical.choose h) p.2)
    else q₀
  have hA_step : ∀ (n : ℕ) (c : SliceNerodeState L n) (a : α),
      A n (sliceStateMap L k hk n c, a) =
        sliceStateMap L k hk (n + 1) (sliceClassAdvance L n c a) := by
    intro n c a
    have hex : ∃ c' : SliceNerodeState L n, sliceStateMap L k hk n c' = sliceStateMap L k hk n c :=
      ⟨c, rfl⟩
    dsimp only [A]
    simp only [hex, ↓reduceDIte]
    have hchoose : Classical.choose hex = c :=
      sliceStateMap_injective L k hk n (Classical.choose_spec hex)
    rw [hchoose]
  have hrun : ∀ (n : ℕ) (w : SliceWord α n),
      M.run A w.1 = sliceStateMap L k hk n ⟦w⟧ := by
    intro n ⟨w, hw⟩
    induction w using List.reverseRecOn generalizing n with
    | nil =>
        subst hw
        rfl
    | append_singleton u a ih =>
        have hlen : u.length + 1 = n := by simpa using hw
        subst hlen
        rw [M.run_snoc, ih u.length rfl]
        change A u.length (sliceStateMap L k hk u.length ⟦⟨u, rfl⟩⟧, a) =
          sliceStateMap L k hk (u.length + 1) ⟦⟨u ++ [a], hw⟩⟧
        rw [hA_step u.length ⟦⟨u, rfl⟩⟧ a, sliceClassAdvance_mk]
  refine ⟨Γ, inferInstance, A, M, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  · funext w
    dsimp only [AdviceAutomaton.lang, AdviceAutomaton.eval]
    rw [hrun w.length ⟨w, rfl⟩]
    exact sliceStateMap_snd L k hk w.length ⟨w, rfl⟩

/-- **Theorem 4 (Kruckman–Rubin–Sheridan–Zax 2012, Myhill–Nerode for Automata with Advice):**
A language `L : List α → Bool` over a finite alphabet `Σ` is regular with advice if and only
if there is a uniform constant `k : ℕ` bounding the number of `≡_{L, n}`-classes at every
length `n`. -/
theorem theorem4_myhill_nerode_with_advice {α : Type} [Fintype α] (L : List α → Bool) :
    IsRegularWithAdvice L ↔ ∃ k : ℕ, BoundedSliceNerode L k := by
  constructor
  · rintro ⟨Γ, _hΓ, A, Q, hQ, M, hM⟩
    exact ⟨Fintype.card Q, adviceAutomaton_boundedSliceNerode M A hM⟩
  · rintro ⟨k, hk⟩
    obtain ⟨Γ, hΓ, A, M, _, hM⟩ := boundedSliceNerode_to_adviceAutomaton hk
    exact ⟨Γ, hΓ, A, Fin k × Bool, inferInstance, M, hM⟩

/-! ## Section 3: Non-Regularity Separation and Bound Sharpness -/

/-- The context-free language `{0^n 1^n | n ∈ ℕ}` encoded over `Bool` (`false` = `0`,
`true` = `1`). -/
def zeroNOneNLang (w : List Bool) : Bool :=
  decide (w = List.replicate (w.length / 2) false ++ List.replicate (w.length / 2) true ∧
    w.length % 2 = 0)

private theorem count_zero_one_of_mem {w : List Bool} (hw : zeroNOneNLang w = true) :
    w.count false = w.count true := by
  simp only [zeroNOneNLang, decide_eq_true_eq] at hw
  obtain ⟨heq, _⟩ := hw
  conv_lhs => rw [heq]
  conv_rhs => rw [heq]
  simp [List.count_append, List.count_replicate]

/-- **Non-Regularity with Advice of `{0^n 1^n | n ∈ ℕ}`:**
For any `k : ℕ`, the `k + 1` length-`2k` strings `0^a 1^{2k-a}` (`k ≤ a ≤ 2k`) are pairwise
`≡_{L, 2k}`-distinguishable, so `{0^n 1^n}` is not regular with advice. -/
theorem not_isRegularWithAdvice_zeroN_oneN : ¬ IsRegularWithAdvice zeroNOneNLang := by
  rw [theorem4_myhill_nerode_with_advice]
  rintro ⟨k, hk⟩
  obtain ⟨hfin, hle⟩ := hk (2 * k)
  let p : Fin (k + 1) → SliceWord Bool (2 * k) := fun i =>
    ⟨List.replicate (k + i.val) false ++ List.replicate (k - i.val) true, by
      simp only [List.length_append, List.length_replicate]
      omega⟩
  have hdist : PairwiseDistinguishable zeroNOneNLang (fun i => (p i).1) := by
    have hlt_dist : ∀ i j : Fin (k + 1), i.val < j.val →
        ∃ z : List Bool, zeroNOneNLang ((p i).1 ++ z) ≠ zeroNOneNLang ((p j).1 ++ z) := by
      intro i j hlt
      let z : List Bool := List.replicate (2 * i.val) true
      refine ⟨z, ?_⟩
      have h1 : zeroNOneNLang ((p i).1 ++ z) = true := by
        have heq : (p i).1 ++ z =
            List.replicate (k + i.val) false ++ List.replicate (k + i.val) true := by
          simp only [p, z, List.append_assoc, ← List.replicate_add]
          congr 2
          omega
        have hlen : ((p i).1 ++ z).length = 2 * (k + i.val) := by
          rw [heq, List.length_append, List.length_replicate, List.length_replicate]
          omega
        simp only [zeroNOneNLang, decide_eq_true_eq, hlen]
        refine ⟨?_, by omega⟩
        rw [heq, Nat.mul_div_right _ (by decide)]
      have h2 : zeroNOneNLang ((p j).1 ++ z) = false := by
        by_contra htrue
        have htrue' : zeroNOneNLang ((p j).1 ++ z) = true := by
          cases hval : zeroNOneNLang ((p j).1 ++ z)
          · exact absurd hval htrue
          · rfl
        have hc := count_zero_one_of_mem htrue'
        have hcf : ((p j).1 ++ z).count false = k + j.val := by
          simp [p, z, List.count_append, List.count_replicate]
        have hct : ((p j).1 ++ z).count true = (k - j.val) + 2 * i.val := by
          simp [p, z, List.count_append, List.count_replicate]
        rw [hcf, hct] at hc
        omega
      rw [h1, h2]
      decide
    intro i j hij
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hlt_dist i j hlt
    · exact absurd (Fin.ext heq) hij
    · obtain ⟨z, hz⟩ := hlt_dist j i hgt
      exact ⟨z, hz.symm⟩
  have hk_ge := pairwiseDistinguishable_slice_le p hdist
  omega

/-- Unary even-length language `L = {0^{2m} | m ∈ ℕ}` over `Fin 1`. -/
def evenLengthLang (w : List (Fin 1)) : Bool :=
  decide (w.length % 2 = 0)

/-- `evenLengthLang` has uniform slice Myhill–Nerode bound `k = 1`. -/
theorem evenLength_boundedSlice_one : BoundedSliceNerode evenLengthLang 1 := by
  intro n
  have hsub : Subsingleton (SliceNerodeState evenLengthLang n) := by
    refine ⟨fun c₁ c₂ => ?_⟩
    induction c₁ using Quotient.ind with
    | _ w₁ =>
        induction c₂ using Quotient.ind with
        | _ w₂ =>
            apply Quotient.sound
            intro z
            have hlen : (w₁.1 ++ z).length = (w₂.1 ++ z).length := by
              simp [w₁.2, w₂.2]
            simp only [evenLengthLang, hlen]
  let _instSub : Subsingleton (SliceNerodeState evenLengthLang n) := hsub
  have hfin : Finite (SliceNerodeState evenLengthLang n) := inferInstance
  let _instFin : Fintype (SliceNerodeState evenLengthLang n) := Fintype.ofFinite _
  have hcard : sliceNerodeIndex evenLengthLang n ≤ 1 := by
    unfold sliceNerodeIndex
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  exact ⟨hfin, hcard⟩

/-- **Sharpness of `2 * k` at `k = 1`:**
Although `evenLengthLang` has `sliceNerodeIndex evenLengthLang n = 1` at every length `n`, no
`1`-state `AdviceAutomaton` can recognize it, so `2 * 1 = 2` states is optimal. -/
theorem evenLength_not_one_state_advice :
    ¬ ∃ (Γ : Type) (A : ℕ → Γ) (Q : Type) (_ : Fintype Q)
        (M : AdviceAutomaton (Fin 1) Γ Q),
      Fintype.card Q ≤ 1 ∧ M.lang A = evenLengthLang := by
  rintro ⟨Γ, A, Q, _hQ, M, hcard, hlang⟩
  have hsub : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hcard
  have h0 := congrFun hlang []
  have h1 := congrFun hlang [0]
  have hrun : M.run A [] = M.run A [0] := Subsingleton.elim _ _
  have heval : M.eval A [] = M.eval A [0] := congrArg M.accept hrun
  change M.eval A [] = evenLengthLang [] at h0
  change M.eval A [0] = evenLengthLang [0] at h1
  rw [heval, h1] at h0
  have hdiff : evenLengthLang [] ≠ evenLengthLang [0] := by decide
  exact hdiff h0.symm

end PNP.KruckmanRSZ12AdviceAutomataCore
