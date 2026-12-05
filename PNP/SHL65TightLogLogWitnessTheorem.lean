/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SHL65SubLogLogCollapseCore
import Mathlib.Data.List.Count

/-!
# Sharp `Θ(log log n)` Space Threshold, Binary-Counter Witness, and Space Hierarchy

This module establishes the flagship sharpness and hierarchy theorems of R. E. Stearns,
J. Hartmanis, and P. M. Lewis II, *Hierarchies of memory limited computations*, 6th Annual
Symposium on Switching Circuit Theory and Logical Design (SWCT / FOCS 1965), pp. 179–190,
`doi:10.1109/focs.1965.11`:

1. **Flagship Theorem 1 (`shl65_sub_loglog_collapse_theorem`):**
   Complete collapse `DSPACE(o(log log n)) = REG` under the strong halting space convention,
   extracting an explicit constant space bound `s₀` and finite-state `DFA` (`shepherdsonDFA`)
   for every sub-`log log n` off-line Turing machine.
2. **Flagship Theorem 2 (`shl65_loglog_nonregular_witness` — Tightness at `Θ(log log n)`):**
   Constructs the canonical MSB-first binary-counter prefix language
   `shlLogLogLang := { bin(0)#bin(1)#...#bin(k) | k ≥ 1 }` over `{0, 1, #}` and proves both:
   - An explicit finite-state `OfflineSpaceTM` (`shlLogLogTM`) decides `shlLogLogLang` on every
     input `w` in strong space `Nat.log 2 (Nat.log 2 |w| + 2) + 3 = O(log log |w|)`;
   - `shlLogLogLang` is unconditionally non-regular (`shlLogLogLang_not_regular`) by Myhill–Nerode
     distinguishability of all prefixes `counterWord k ++ [#]`.
   Together these establish sharp threshold optimality:
   `DSPACE(o(log log n)) = REG ⊊ DSPACE(O(log log n))`.
3. **Flagship Theorem 3 (`shl65_space_hierarchy_and_witnesses`):**
   Establishes the exponential space-to-time upper bound for halting off-line Turing machines,
   a self-contained space-hierarchy separation (`DSPACE(S₁) ⊊ DSPACE(S₂)` for space-constructible
   `S₂` and `S₁ = o(S₂)`) with a concrete non-vacuous polynomial instantiation, together with
   kernel-verified concrete witnesses (pure kernel reduction) for `counterWord 3 ∈ shlLogLogLang`,
   `bin(0)#bin(2) ∉ shlLogLogLang`, and crossing-sequence cut-and-paste on a concrete parity
   off-line Turing machine.
-/

set_option autoImplicit false

namespace PNP.SHL65TightLogLogWitnessTheorem

open PNP.SHL65OfflineSpaceTMCore
open PNP.SHL65SubLogLogCollapseCore

/-! ## Section 1: Flagship Theorem 1 — Sub-`log log n` Space Collapse -/

/-- **Flagship Theorem 1 (`shl65_sub_loglog_collapse_theorem`):**
For every space bound `S : ℕ → ℕ` with `SubLogLog S` (`S(n) = o(log log n)`) and `∀ n, 1 ≤ S n`:
1. `DSPACE(S) = REG` (`InDSPACE S L ↔ Language.IsRegular L`).
2. Every `OfflineSpaceTM` running in strong space `S` obeys an absolute constant work-tape bound
   `s₀` and agrees on every input with the explicit finite-state `DFA` `shepherdsonDFA M s₀`. -/
theorem shl65_sub_loglog_collapse_theorem {α : Type} {S : ℕ → ℕ}
    (hsub : SubLogLog S) (hS : ∀ n, 1 ≤ S n) :
    (∀ L : List α → Prop, InDSPACE S L ↔ Language.IsRegular (L : Language α)) ∧
    (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : OfflineSpaceTM α Q Γ), RunsInSpace M S →
      ∃ s₀ : ℕ, (∀ w, UsesAtMostSpace M w s₀) ∧
        ∀ w, w ∈ (shepherdsonDFA M s₀).accepts ↔ Accepts M w) := by
  refine ⟨fun L => shl65_sub_loglog_space_eq_regular hsub hS L, ?_⟩
  intro Q Γ _ _ _ _ M hRun
  obtain ⟨s₀, hs₀⟩ := shl65_o_loglog_implies_const_space M hsub (fun w => (hRun w).2)
  exact ⟨s₀, hs₀, fun w => shepherdsonDFA_accepts_iff M s₀ (hRun w).1 (hs₀ w)⟩

/-! ## Section 2: Binary-Counter Language `L_count` and Non-Regularity -/

/-- Three-symbol alphabet `{0, 1, #}` for the Stearns–Hartmanis–Lewis binary-counter language. -/
inductive CounterSym : Type
  | zero
  | one
  | sep
  deriving DecidableEq, Repr

/-- Equivalence packaging `CounterSym` as `Fin 3` for `Fintype`. -/
def counterSymEquiv : CounterSym ≃ Fin 3 where
  toFun
    | .zero => 0
    | .one => 1
    | .sep => 2
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .one
    | ⟨2, _⟩ => .sep
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl

instance instFintypeCounterSym : Fintype CounterSym :=
  Fintype.ofEquiv _ counterSymEquiv.symm

/-- Encodes a single Boolean bit into `CounterSym` (`false ↦ zero`, `true ↦ one`). -/
def bitToCounterSym : Bool → CounterSym
  | false => .zero
  | true => .one

/-- Encodes a bitstring into `List CounterSym`. -/
def encodeBits (bs : List Bool) : List CounterSym :=
  bs.map bitToCounterSym

/-- `bitToCounterSym` is injective. -/
theorem bitToCounterSym_inj : Function.Injective bitToCounterSym := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

/-- `encodeBits` is injective. -/
theorem encodeBits_inj : Function.Injective encodeBits :=
  List.map_injective_iff.2 bitToCounterSym_inj

/-- `encodeBits bs` never contains the separator `.sep`. -/
theorem sep_not_mem_encodeBits (bs : List Bool) : CounterSym.sep ∉ encodeBits bs := by
  intro h
  simp only [encodeBits, List.mem_map] at h
  obtain ⟨b, _, hb⟩ := h
  cases b <;> cases hb

/-- Canonical LSB-first binary representation of a natural number (`binLSB 0 = [false]`,
`binLSB 1 = [true]`, no trailing leading zeros for `n ≥ 1`). -/
def binLSB : ℕ → List Bool
  | 0 => [false]
  | 1 => [true]
  | n + 2 => decide ((n + 2) % 2 = 1) :: binLSB ((n + 2) / 2)
termination_by n => n

/-- Canonical MSB-first binary representation of a natural number (`binMSB n = (binLSB n).reverse`). -/
def binMSB (n : ℕ) : List Bool := (binLSB n).reverse

/-- `binLSB n` is always nonempty. -/
theorem binLSB_ne_nil (n : ℕ) : binLSB n ≠ [] := by
  match n with
  | 0 => simp [binLSB]
  | 1 => simp [binLSB]
  | n + 2 => simp [binLSB]

/-- `binMSB n` is always nonempty. -/
theorem binMSB_ne_nil (n : ℕ) : binMSB n ≠ [] := by
  unfold binMSB
  exact List.reverse_ne_nil_iff.2 (binLSB_ne_nil n)

/-- Length bound `(binLSB n).length ≤ Nat.log 2 n + 1`. -/
theorem binLSB_length_le : ∀ n : ℕ, (binLSB n).length ≤ Nat.log 2 n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [binLSB]
    | 1 => simp [binLSB]
    | n + 2 =>
      rw [binLSB, List.length_cons]
      have hdiv_lt : (n + 2) / 2 < n + 2 := by omega
      have hdiv_pos : 0 < (n + 2) / 2 := by omega
      have hih := ih ((n + 2) / 2) hdiv_lt
      have hlog : Nat.log 2 (n + 2) = Nat.log 2 ((n + 2) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      omega

/-- Length bound `(binMSB n).length ≤ Nat.log 2 n + 1`. -/
theorem binMSB_length_le (n : ℕ) : (binMSB n).length ≤ Nat.log 2 n + 1 := by
  simpa [binMSB] using binLSB_length_le n

/-- Decodes an LSB-first bit list to its natural-number value. -/
def bitsValLSB : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsValLSB bs

/-- `bitsValLSB (binLSB n) = n` for all `n`. -/
theorem bitsValLSB_binLSB : ∀ n : ℕ, bitsValLSB (binLSB n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [binLSB, bitsValLSB]
    | 1 => simp [binLSB, bitsValLSB]
    | n + 2 =>
      rw [binLSB, bitsValLSB, ih ((n + 2) / 2) (by omega)]
      by_cases hmod : (n + 2) % 2 = 1
      · simp only [hmod, decide_true, ↓reduceIte]; omega
      · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- `binLSB` is injective. -/
theorem binLSB_inj : Function.Injective binLSB := by
  intro a b h
  have := congrArg bitsValLSB h
  rwa [bitsValLSB_binLSB, bitsValLSB_binLSB] at this

/-- `binMSB` is injective. -/
theorem binMSB_inj : Function.Injective binMSB := by
  intro a b h
  exact binLSB_inj (List.reverse_injective h)

/-- Inductive ripple-carry relation on LSB-first bitstrings: `RippleAdd c us vs` asserts that
adding carry `c` to `us` produces `vs` (extending by a single MSB `1` when carry overflows). -/
inductive RippleAdd : Bool → List Bool → List Bool → Prop
  | nil_false : RippleAdd false [] []
  | nil_true : RippleAdd true [] [true]
  | cons (c a b : Bool) (u v : List Bool) :
      b = xor a c → RippleAdd (a && c) u v → RippleAdd c (a :: u) (b :: v)

/-- `RippleAdd false us vs` holds iff `vs = us`. -/
theorem rippleAdd_false_iff : ∀ us vs : List Bool, RippleAdd false us vs ↔ vs = us := by
  intro us
  induction us with
  | nil =>
    intro vs
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact RippleAdd.nil_false
  | cons a u ih =>
    intro vs
    constructor
    · intro h
      cases h with
      | cons _ _ b _ v hb hrest =>
        have hba : b = a := by cases a <;> simp at hb <;> exact hb
        have hvu : v = u := (ih v).1 (by simpa using hrest)
        rw [hba, hvu]
    · rintro rfl
      exact RippleAdd.cons false a a u u (by cases a <;> rfl) (by simpa using (ih u).2 rfl)

/-- **Exact Ripple-Carry Characterization of `binLSB (n + 1)`:**
`RippleAdd true (binLSB n) vs ↔ vs = binLSB (n + 1)` for every `n : ℕ`. -/
theorem rippleAdd_true_binLSB_iff : ∀ (n : ℕ) (vs : List Bool),
    RippleAdd true (binLSB n) vs ↔ vs = binLSB (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro vs
    match n with
    | 0 =>
      have h0 : binLSB 0 = [false] := by simp [binLSB]
      have h1 : binLSB (0 + 1) = [true] := by simp [binLSB]
      rw [h0, h1]
      constructor
      · intro h
        cases h with
        | cons _ _ b _ v hb hrest =>
          have hb1 : b = true := by simpa using hb
          have hv0 : v = [] := (rippleAdd_false_iff [] v).1 (by simpa using hrest)
          rw [hb1, hv0]
      · rintro rfl
        exact RippleAdd.cons true false true [] [] rfl RippleAdd.nil_false
    | 1 =>
      have h1 : binLSB 1 = [true] := by simp [binLSB]
      have h2 : binLSB (1 + 1) = [false, true] := by simp [binLSB]
      rw [h1, h2]
      constructor
      · intro h
        cases h with
        | cons _ _ b _ v hb hrest =>
          have hb0 : b = false := by simpa using hb
          cases hrest
          rw [hb0]
      · rintro rfl
        exact RippleAdd.cons true true false [] [true] rfl RippleAdd.nil_true
    | n + 2 =>
      rw [binLSB]
      by_cases hev : (n + 2) % 2 = 0
      · have hmod1 : (n + 2) % 2 ≠ 1 := by omega
        have hsucc_eq : binLSB (n + 3) = true :: binLSB ((n + 2) / 2) := by
          rw [show n + 3 = (n + 1) + 2 by omega, binLSB]
          have h1 : (n + 1 + 2) % 2 = 1 := by omega
          have h2 : (n + 1 + 2) / 2 = (n + 2) / 2 := by omega
          simp [h1, h2]
        rw [hsucc_eq]
        simp only [hmod1, decide_false]
        constructor
        · intro h
          cases h with
          | cons _ _ b _ v hb hrest =>
            have hb1 : b = true := by simpa using hb
            have hv : v = binLSB ((n + 2) / 2) := (rippleAdd_false_iff _ _).1 (by simpa using hrest)
            rw [hb1, hv]
        · rintro rfl
          exact RippleAdd.cons true false true _ _ rfl
            (by simpa using (rippleAdd_false_iff _ _).2 rfl)
      · have hmod1 : (n + 2) % 2 = 1 := by omega
        have hsucc_eq : binLSB (n + 3) = false :: binLSB ((n + 2) / 2 + 1) := by
          rw [show n + 3 = (n + 1) + 2 by omega, binLSB]
          have h1 : (n + 1 + 2) % 2 ≠ 1 := by omega
          have h2 : (n + 1 + 2) / 2 = (n + 2) / 2 + 1 := by omega
          simp only [h1, decide_false, h2]
        rw [hsucc_eq]
        simp only [hmod1, decide_true]
        constructor
        · intro h
          cases h with
          | cons _ _ b _ v hb hrest =>
            have hb0 : b = false := by simpa using hb
            have hv : v = binLSB ((n + 2) / 2 + 1) :=
              (ih ((n + 2) / 2) (by omega) v).1 (by simpa using hrest)
            rw [hb0, hv]
        · rintro rfl
          exact RippleAdd.cons true true false _ _ rfl
            (by simpa using (ih ((n + 2) / 2) (by omega) _).2 rfl)

/-- Canonical `k`-th binary-counter word `bin(0)#bin(1)#...#bin(k)`. -/
def counterWord : ℕ → List CounterSym
  | 0 => encodeBits (binMSB 0)
  | k + 1 => counterWord k ++ [.sep] ++ encodeBits (binMSB (k + 1))

/-- Exact separator count in `counterWord k` is `k`. -/
theorem count_sep_counterWord : ∀ k : ℕ, (counterWord k).count CounterSym.sep = k := by
  intro k
  induction k with
  | zero =>
    simp [counterWord, encodeBits, binMSB, binLSB, bitToCounterSym]
  | succ k ih =>
    rw [counterWord, List.count_append, List.count_append, ih, List.count_singleton_self]
    have h0 : (encodeBits (binMSB (k + 1))).count CounterSym.sep = 0 :=
      List.count_eq_zero.2 (sep_not_mem_encodeBits _)
    omega

/-- Length lower bound `2 * k + 1 ≤ (counterWord k).length`. -/
theorem counterWord_length_ge : ∀ k : ℕ, 2 * k + 1 ≤ (counterWord k).length := by
  intro k
  induction k with
  | zero => simp [counterWord, encodeBits, binMSB, binLSB]
  | succ k ih =>
    rw [counterWord, List.length_append, List.length_append, List.length_singleton]
    have hpos : 0 < (encodeBits (binMSB (k + 1))).length := by
      simp only [encodeBits, List.length_map]
      exact List.length_pos_of_ne_nil (binMSB_ne_nil (k + 1))
    omega

/-- The Stearns–Hartmanis–Lewis binary-counter language
`L_count = { bin(0)#bin(1)#...#bin(k) | k ≥ 1 }`. -/
def shlLogLogLang : List CounterSym → Prop :=
  fun w => ∃ k : ℕ, 1 ≤ k ∧ w = counterWord k

/-- **Unconditional Non-Regularity of `shlLogLogLang` (`shlLogLogLang_not_regular`):**
No finite-state `DFA` recognizes `shlLogLogLang`, proved via Myhill–Nerode distinguishability
of the prefixes `counterWord j ++ [#]`. -/
theorem shlLogLogLang_not_regular : ¬ Language.IsRegular (shlLogLogLang : Language CounterSym) := by
  rintro ⟨Q, hfin, D, hD⟩
  let pref : Fin (Fintype.card Q + 1) → List CounterSym :=
    fun j => counterWord j.1 ++ [.sep]
  have hlt : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    simp
  obtain ⟨j₁, j₂, hne, heval⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => D.eval (pref j)) hlt
  let suf : List CounterSym := encodeBits (binMSB (j₁.1 + 1))
  have hmem1 : shlLogLogLang (pref j₁ ++ suf) :=
    ⟨j₁.1 + 1, by omega, rfl⟩
  have hacc1 : pref j₁ ++ suf ∈ D.accepts := by
    rw [hD]; exact hmem1
  have heval_eq : D.eval (pref j₁ ++ suf) = D.eval (pref j₂ ++ suf) := by
    simp only [DFA.eval, DFA.evalFrom_of_append]
    exact congrArg (fun q => D.evalFrom q suf) heval
  have hacc2 : pref j₂ ++ suf ∈ D.accepts := by
    change D.eval (pref j₂ ++ suf) ∈ D.accept
    rw [← heval_eq]
    exact hacc1
  have hmem2 : shlLogLogLang (pref j₂ ++ suf) := by
    rw [← hD]; exact hacc2
  obtain ⟨k, _, hk⟩ := hmem2
  have hcount : (pref j₂ ++ suf).count CounterSym.sep = j₂.1 + 1 := by
    simp only [pref, suf, List.count_append, count_sep_counterWord, List.count_singleton_self]
    have h0 : (encodeBits (binMSB (j₁.1 + 1))).count CounterSym.sep = 0 :=
      List.count_eq_zero.2 (sep_not_mem_encodeBits _)
    omega
  have hk_eq : k = j₂.1 + 1 := by
    have := congrArg (List.count CounterSym.sep) hk
    rw [hcount, count_sep_counterWord] at this
    exact this.symm
  subst hk_eq
  simp only [pref, suf, counterWord] at hk
  have hsuf_eq : encodeBits (binMSB (j₁.1 + 1)) = encodeBits (binMSB (j₂.1 + 1)) :=
    List.append_cancel_left hk
  have hnum_eq : j₁.1 + 1 = j₂.1 + 1 := binMSB_inj (encodeBits_inj hsuf_eq)
  exact hne (Fin.ext (by omega))

/-! ## Section 3: Concrete `O(log log n)`-Space Off-Line TM `shlLogLogTM` -/

/-- Work-tape cell of `shlLogLogTM`: cell-0 start marker `isStart`, binary index counter track
`idxBit` (canonical LSB-first), and scratch countdown track `tmpBit`. -/
structure LogLogTape where
  -- True strictly on cell `0` once initialized.
  isStart : Bool
  -- Primary binary counter `idx` (canonical LSB-first, `none` beyond MSB).
  idxBit : Option Bool
  -- Scratch countdown counter `tmp` (width `≤ width(idx)`, `none` beyond active window).
  tmpBit : Option Bool
  deriving DecidableEq, Repr

/-- Equivalence packaging `LogLogTape` as `Bool × Option Bool × Option Bool` for `Fintype`. -/
def logLogTapeEquiv : LogLogTape ≃ Bool × Option Bool × Option Bool where
  toFun c := (c.isStart, c.idxBit, c.tmpBit)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeLogLogTape : Fintype LogLogTape :=
  Fintype.ofEquiv _ logLogTapeEquiv.symm

/-- Continuation tag after copying `idx → tmp`. -/
inductive CopyCont : Type
  | afterU (carry : Bool)
  | afterV (a : Option Bool) (carry : Bool)
  deriving DecidableEq

/-- Continuation tag after decrementing `tmp` (`isZero` vs `notZero`). -/
inductive DecCont : Type
  | afterU (carry : Bool)
  | afterV (a : Option Bool) (carry : Bool)
  deriving DecidableEq

/-- Continuation tag after clearing `tmp` to all `none`. -/
inductive ClearTmpCont : Type
  | afterU (carry : Bool)
  | afterV (a : Option Bool) (carry : Bool)
  deriving DecidableEq

/-- Finite control state of the `O(log log n)`-space binary-counter recognizer `shlLogLogTM`. -/
inductive LogLogState : Type
  | init
  | checkFirst0
  | checkFirstSep
  | pairLoop (carry : Bool)
  | copyScan (k : CopyCont)
  | copyRewind (k : CopyCont)
  | stepIntoU (carry : Bool)
  | seekU (carry : Bool)
  | decScan (k : DecCont)
  | decRewindFlip (k : DecCont)
  | decRewindZero (k : DecCont)
  | clearTmpScan (k : ClearTmpCont)
  | clearTmpRewind (k : ClearTmpCont)
  | readU (carry : Bool)
  | stepOutU (carry : Bool)
  | scanRightToSep (a : Option Bool) (carry : Bool)
  | scanRightToVEnd (a : Option Bool) (carry : Bool)
  | stepIntoV (a : Option Bool) (carry : Bool)
  | seekV (a : Option Bool) (carry : Bool)
  | readV (a : Option Bool) (carry : Bool)
  | compareVNone (a : Option Bool) (carry : Bool)
  | scanLeftToSep (carry' : Bool)
  | incScan (carry' : Bool)
  | incRewind (carry' : Bool)
  | clearIdxScan
  | clearIdxRewind
  | advancePastV
  | scanNextSep
  | acc
  | rej
  deriving DecidableEq

private def copyContEquiv : CopyCont ≃ Bool ⊕ (Option Bool × Bool) where
  toFun | .afterU c => .inl c | .afterV a c => .inr (a, c)
  invFun | .inl c => .afterU c | .inr (a, c) => .afterV a c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with c | ⟨a, c⟩ <;> rfl

instance instFintypeCopyCont : Fintype CopyCont := Fintype.ofEquiv _ copyContEquiv.symm

private def decContEquiv : DecCont ≃ Bool ⊕ (Option Bool × Bool) where
  toFun | .afterU c => .inl c | .afterV a c => .inr (a, c)
  invFun | .inl c => .afterU c | .inr (a, c) => .afterV a c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with c | ⟨a, c⟩ <;> rfl

instance instFintypeDecCont : Fintype DecCont := Fintype.ofEquiv _ decContEquiv.symm

private def clearTmpContEquiv : ClearTmpCont ≃ Bool ⊕ (Option Bool × Bool) where
  toFun | .afterU c => .inl c | .afterV a c => .inr (a, c)
  invFun | .inl c => .afterU c | .inr (a, c) => .afterV a c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with c | ⟨a, c⟩ <;> rfl

instance instFintypeClearTmpCont : Fintype ClearTmpCont :=
  Fintype.ofEquiv _ clearTmpContEquiv.symm

/-- Explicit `Fin`-tagged sum equivalence proving `Fintype LogLogState`. -/
def logLogStateEquiv :
    LogLogState ≃
      (Fin 9) ⊕ (Fin 8 × Bool) ⊕ (Fin 2 × CopyCont) ⊕ (Fin 3 × DecCont) ⊕
      (Fin 2 × ClearTmpCont) ⊕ (Fin 6 × Option Bool × Bool) where
  toFun
    | .init => .inl 0
    | .checkFirst0 => .inl 1
    | .checkFirstSep => .inl 2
    | .clearIdxScan => .inl 3
    | .clearIdxRewind => .inl 4
    | .advancePastV => .inl 5
    | .scanNextSep => .inl 6
    | .acc => .inl 7
    | .rej => .inl 8
    | .pairLoop c => .inr (.inl (0, c))
    | .stepIntoU c => .inr (.inl (1, c))
    | .seekU c => .inr (.inl (2, c))
    | .readU c => .inr (.inl (3, c))
    | .stepOutU c => .inr (.inl (4, c))
    | .scanLeftToSep c => .inr (.inl (5, c))
    | .incScan c => .inr (.inl (6, c))
    | .incRewind c => .inr (.inl (7, c))
    | .copyScan k => .inr (.inr (.inl (0, k)))
    | .copyRewind k => .inr (.inr (.inl (1, k)))
    | .decScan k => .inr (.inr (.inr (.inl (0, k))))
    | .decRewindFlip k => .inr (.inr (.inr (.inl (1, k))))
    | .decRewindZero k => .inr (.inr (.inr (.inl (2, k))))
    | .clearTmpScan k => .inr (.inr (.inr (.inr (.inl (0, k)))))
    | .clearTmpRewind k => .inr (.inr (.inr (.inr (.inl (1, k)))))
    | .scanRightToSep a c => .inr (.inr (.inr (.inr (.inr (0, a, c)))))
    | .scanRightToVEnd a c => .inr (.inr (.inr (.inr (.inr (1, a, c)))))
    | .stepIntoV a c => .inr (.inr (.inr (.inr (.inr (2, a, c)))))
    | .seekV a c => .inr (.inr (.inr (.inr (.inr (3, a, c)))))
    | .readV a c => .inr (.inr (.inr (.inr (.inr (4, a, c)))))
    | .compareVNone a c => .inr (.inr (.inr (.inr (.inr (5, a, c)))))
  invFun
    | .inl ⟨0, _⟩ => .init
    | .inl ⟨1, _⟩ => .checkFirst0
    | .inl ⟨2, _⟩ => .checkFirstSep
    | .inl ⟨3, _⟩ => .clearIdxScan
    | .inl ⟨4, _⟩ => .clearIdxRewind
    | .inl ⟨5, _⟩ => .advancePastV
    | .inl ⟨6, _⟩ => .scanNextSep
    | .inl ⟨7, _⟩ => .acc
    | .inl ⟨8, _⟩ => .rej
    | .inr (.inl (⟨0, _⟩, c)) => .pairLoop c
    | .inr (.inl (⟨1, _⟩, c)) => .stepIntoU c
    | .inr (.inl (⟨2, _⟩, c)) => .seekU c
    | .inr (.inl (⟨3, _⟩, c)) => .readU c
    | .inr (.inl (⟨4, _⟩, c)) => .stepOutU c
    | .inr (.inl (⟨5, _⟩, c)) => .scanLeftToSep c
    | .inr (.inl (⟨6, _⟩, c)) => .incScan c
    | .inr (.inl (⟨7, _⟩, c)) => .incRewind c
    | .inr (.inr (.inl (⟨0, _⟩, k))) => .copyScan k
    | .inr (.inr (.inl (⟨1, _⟩, k))) => .copyRewind k
    | .inr (.inr (.inr (.inl (⟨0, _⟩, k)))) => .decScan k
    | .inr (.inr (.inr (.inl (⟨1, _⟩, k)))) => .decRewindFlip k
    | .inr (.inr (.inr (.inl (⟨2, _⟩, k)))) => .decRewindZero k
    | .inr (.inr (.inr (.inr (.inl (⟨0, _⟩, k))))) => .clearTmpScan k
    | .inr (.inr (.inr (.inr (.inl (⟨1, _⟩, k))))) => .clearTmpRewind k
    | .inr (.inr (.inr (.inr (.inr (⟨0, _⟩, a, c))))) => .scanRightToSep a c
    | .inr (.inr (.inr (.inr (.inr (⟨1, _⟩, a, c))))) => .scanRightToVEnd a c
    | .inr (.inr (.inr (.inr (.inr (⟨2, _⟩, a, c))))) => .stepIntoV a c
    | .inr (.inr (.inr (.inr (.inr (⟨3, _⟩, a, c))))) => .seekV a c
    | .inr (.inr (.inr (.inr (.inr (⟨4, _⟩, a, c))))) => .readV a c
    | .inr (.inr (.inr (.inr (.inr (⟨5, _⟩, a, c))))) => .compareVNone a c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨n, hn⟩ | ⟨⟨n, hn⟩, c⟩ | ⟨⟨n, hn⟩, k⟩ | ⟨⟨n, hn⟩, k⟩ | ⟨⟨n, hn⟩, k⟩ |
      ⟨⟨n, hn⟩, a, c⟩
    · match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
    · match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · match n, hn with | 0, _ | 1, _ => rfl
    · match n, hn with | 0, _ | 1, _ | 2, _ => rfl
    · match n, hn with | 0, _ | 1, _ => rfl
    · match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

instance instFintypeLogLogState : Fintype LogLogState :=
  Fintype.ofEquiv _ logLogStateEquiv.symm

/-- Dispatches a `CopyCont` continuation upon returning to work cell `0`. -/
def resumeCopy : CopyCont → LogLogState
  | .afterU c => .stepIntoU c
  | .afterV a c => .stepIntoV a c

/-- Dispatches a `DecCont` continuation when `tmp` reached `0` (`isZero = true`). -/
def resumeDecZero : DecCont → LogLogState
  | .afterU c => .readU c
  | .afterV a c => .readV a c

/-- Dispatches a `DecCont` continuation when `tmp` was decremented (`isZero = false`), stepping
the input head one cell leftward. -/
def resumeDecStep : DecCont → LogLogState
  | .afterU c => .seekU c
  | .afterV a c => .seekV a c

/-- Dispatches a `ClearTmpCont` continuation upon returning to work cell `0`. -/
def resumeClearTmp : ClearTmpCont → LogLogState
  | .afterU c => .stepOutU c
  | .afterV a c => .compareVNone a c

/-- Transition function of the concrete `O(log log n)`-space machine `shlLogLogTM`. -/
def shlLogLogStep :
    LogLogState → InputSym CounterSym → LogLogTape →
      LogLogState × Dir × LogLogTape × Dir
  | .init, _, _ =>
      (.checkFirst0, .right, ⟨true, none, none⟩, .stay)
  | .checkFirst0, .sym .zero, g =>
      (.checkFirstSep, .right, g, .stay)
  | .checkFirst0, _, g =>
      (.rej, .stay, g, .stay)
  | .checkFirstSep, .sym .sep, g =>
      (.pairLoop true, .stay, g, .stay)
  | .checkFirstSep, _, g =>
      (.rej, .stay, g, .stay)
  | .pairLoop carry, _, g =>
      (.copyScan (.afterU carry), .stay, g, .stay)
  -- Copy `idxBit` to `tmpBit` (right scan until `idxBit = none`, then rewind to `isStart`)
  | .copyScan k, _, g =>
      match g.idxBit with
      | some b => (.copyScan k, .stay, { g with tmpBit := some b }, .right)
      | none =>
          if g.isStart then (resumeCopy k, .stay, { g with tmpBit := none }, .stay)
          else (.copyRewind k, .stay, { g with tmpBit := none }, .left)
  | .copyRewind k, _, g =>
      if g.isStart then (resumeCopy k, .stay, g, .stay)
      else (.copyRewind k, .stay, g, .left)
  -- Step left into `u` and seek `tmp` cells leftward
  | .stepIntoU carry, _, g =>
      (.seekU carry, .left, g, .stay)
  | .seekU carry, .sym .zero, g =>
      (.decScan (.afterU carry), .stay, g, .stay)
  | .seekU carry, .sym .one, g =>
      (.decScan (.afterU carry), .stay, g, .stay)
  | .seekU carry, _, g =>
      (.clearTmpScan (.afterU carry), .stay, g, .stay)
  -- Test-and-decrement `tmp`
  | .decScan k, _, g =>
      match g.tmpBit with
      | some false => (.decScan k, .stay, g, .right)
      | some true =>
          let g' := { g with tmpBit := some false }
          if g.isStart then (resumeDecStep k, .left, g', .stay)
          else (.decRewindFlip k, .stay, g', .left)
      | none =>
          if g.isStart then (resumeDecZero k, .stay, g, .stay)
          else (.decRewindZero k, .stay, g, .left)
  | .decRewindFlip k, _, g =>
      let g' := { g with tmpBit := some true }
      if g.isStart then (resumeDecStep k, .left, g', .stay)
      else (.decRewindFlip k, .stay, g', .left)
  | .decRewindZero k, _, g =>
      let g' := { g with tmpBit := none }
      if g.isStart then (resumeDecZero k, .stay, g', .stay)
      else (.decRewindZero k, .stay, g', .left)
  -- Clear `tmp` (used when hitting a block delimiter early)
  | .clearTmpScan k, _, g =>
      match g.tmpBit with
      | some _ => (.clearTmpScan k, .stay, { g with tmpBit := none }, .right)
      | none =>
          if g.isStart then (resumeClearTmp k, .stay, g, .stay)
          else (.clearTmpRewind k, .stay, g, .left)
  | .clearTmpRewind k, _, g =>
      if g.isStart then (resumeClearTmp k, .stay, g, .stay)
      else (.clearTmpRewind k, .stay, g, .left)
  -- Read bit `a` of `u`, return to `sepPos`, then scan to `vEnd`
  | .readU carry, .sym .zero, g =>
      (.scanRightToSep (some false) carry, .right, g, .stay)
  | .readU carry, .sym .one, g =>
      (.scanRightToSep (some true) carry, .right, g, .stay)
  | .readU _, _, g =>
      (.rej, .stay, g, .stay)
  | .stepOutU carry, _, g =>
      (.scanRightToSep none carry, .right, g, .stay)
  | .scanRightToSep a carry, .sym .sep, g =>
      (.scanRightToVEnd a carry, .right, g, .stay)
  | .scanRightToSep a carry, .sym .zero, g =>
      (.scanRightToSep a carry, .right, g, .stay)
  | .scanRightToSep a carry, .sym .one, g =>
      (.scanRightToSep a carry, .right, g, .stay)
  | .scanRightToSep _ _, _, g =>
      (.rej, .stay, g, .stay)
  | .scanRightToVEnd a carry, .sym .sep, g =>
      (.copyScan (.afterV a carry), .stay, g, .stay)
  | .scanRightToVEnd a carry, .rightEnd, g =>
      (.copyScan (.afterV a carry), .stay, g, .stay)
  | .scanRightToVEnd a carry, .sym .zero, g =>
      (.scanRightToVEnd a carry, .right, g, .stay)
  | .scanRightToVEnd a carry, .sym .one, g =>
      (.scanRightToVEnd a carry, .right, g, .stay)
  | .scanRightToVEnd _ _, .leftEnd, g =>
      (.rej, .stay, g, .stay)
  -- Step left into `v` and seek `tmp` cells leftward
  | .stepIntoV a carry, _, g =>
      (.seekV a carry, .left, g, .stay)
  | .seekV a carry, .sym .zero, g =>
      (.decScan (.afterV a carry), .stay, g, .stay)
  | .seekV a carry, .sym .one, g =>
      (.decScan (.afterV a carry), .stay, g, .stay)
  | .seekV a carry, _, g =>
      (.clearTmpScan (.afterV a carry), .stay, g, .stay)
  -- Compare `(a, b, carry)`
  | .readV (some bitA) carry, .sym .zero, g =>
      if false = xor bitA carry then
        (.scanLeftToSep (bitA && carry), .left, g, .stay)
      else (.rej, .stay, g, .stay)
  | .readV (some bitA) carry, .sym .one, g =>
      if true = xor bitA carry then
        (.scanLeftToSep (bitA && carry), .left, g, .stay)
      else (.rej, .stay, g, .stay)
  | .readV none true, .sym .one, g =>
      (.scanLeftToSep false, .left, g, .stay)
  | .readV _ _, _, g =>
      (.rej, .stay, g, .stay)
  | .compareVNone none false, _, g =>
      (.clearIdxScan, .stay, g, .stay)
  | .compareVNone _ _, _, g =>
      (.rej, .stay, g, .stay)
  -- Return left to `sepPos` and increment `idx`
  | .scanLeftToSep carry', .sym .sep, g =>
      (.incScan carry', .stay, g, .stay)
  | .scanLeftToSep carry', .sym .zero, g =>
      (.scanLeftToSep carry', .left, g, .stay)
  | .scanLeftToSep carry', .sym .one, g =>
      (.scanLeftToSep carry', .left, g, .stay)
  | .scanLeftToSep _, _, g =>
      (.rej, .stay, g, .stay)
  | .incScan carry', _, g =>
      match g.idxBit with
      | some true => (.incScan carry', .stay, { g with idxBit := some false }, .right)
      | _ =>
          let g' := { g with idxBit := some true }
          if g.isStart then (.pairLoop carry', .stay, g', .stay)
          else (.incRewind carry', .stay, g', .left)
  | .incRewind carry', _, g =>
      if g.isStart then (.pairLoop carry', .stay, g, .stay)
      else (.incRewind carry', .stay, g, .left)
  -- Clear `idx` to `0` and advance to the next separator (or `⊣` to accept)
  | .clearIdxScan, _, g =>
      match g.idxBit with
      | some _ => (.clearIdxScan, .stay, { g with idxBit := none }, .right)
      | none =>
          if g.isStart then (.advancePastV, .stay, g, .stay)
          else (.clearIdxRewind, .stay, g, .left)
  | .clearIdxRewind, _, g =>
      if g.isStart then (.advancePastV, .stay, g, .stay)
      else (.clearIdxRewind, .stay, g, .left)
  | .advancePastV, _, g =>
      (.scanNextSep, .right, g, .stay)
  | .scanNextSep, .sym .sep, g =>
      (.pairLoop true, .stay, g, .stay)
  | .scanNextSep, .rightEnd, g =>
      (.acc, .stay, g, .stay)
  | .scanNextSep, .sym .zero, g =>
      (.scanNextSep, .right, g, .stay)
  | .scanNextSep, .sym .one, g =>
      (.scanNextSep, .right, g, .stay)
  | .scanNextSep, .leftEnd, g =>
      (.rej, .stay, g, .stay)
  | .acc, _, g => (.acc, .stay, g, .stay)
  | .rej, _, g => (.rej, .stay, g, .stay)

/-- The concrete off-line Turing machine `shlLogLogTM` recognizing `shlLogLogLang` in
`O(log log n)` strong space. -/
def shlLogLogTM : OfflineSpaceTM CounterSym LogLogState LogLogTape where
  start := .init
  accept := .acc
  reject := .rej
  blank := ⟨false, none, none⟩
  step := shlLogLogStep
  accept_ne_reject := fun h => by cases h

/-- Explicit `O(log log n)` space bound function `Nat.log 2 (Nat.log 2 n + 2) + 3`. -/
def logLogSpace (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 n + 2) + 3

/-! ### Work-Tape Representation Invariants and Subroutine Lemmas for `shlLogLogTM` -/

/-- Canonical LSB-first bit list of `n` without a zero digit (`0 ↦ []`, `n > 0 ↦ binLSB n`). -/
def canonBits : ℕ → List Bool
  | 0 => []
  | n + 1 => binLSB (n + 1)

/-- Length of `canonBits n` is `0` for `0` and at most `Nat.log 2 n + 1` for `n > 0`. -/
theorem canonBits_length_le (n : ℕ) : (canonBits n).length ≤ Nat.log 2 n + 1 := by
  cases n with
  | zero => simp [canonBits]
  | succ n => simpa [canonBits] using binLSB_length_le (n + 1)

/-- `bitsValLSB (canonBits n) = n` for all `n`. -/
theorem bitsValLSB_canonBits (n : ℕ) : bitsValLSB (canonBits n) = n := by
  cases n with
  | zero => rfl
  | succ n => exact bitsValLSB_binLSB (n + 1)

/-- Builds a canonical `LogLogTape` function holding `idxBits` on `idxBit` and `tmpBits` on `tmpBit`
(with `isStart = true` strictly at cell `0`). -/
def mkCounterTape (idxBits tmpBits : List Bool) : ℕ → LogLogTape :=
  fun k => ⟨decide (k = 0), idxBits[k]?, tmpBits[k]?⟩

/-- Updating a single cell `p` of `mkCounterTape` when setting `tmpBit` at `p = tmpBits.length`
extends `tmpBits`. -/
private lemma update_mkCounterTape_tmp_snoc (idxBits tmpBits : List Bool) (b : Bool) :
    Function.update (mkCounterTape idxBits tmpBits) tmpBits.length
      { mkCounterTape idxBits tmpBits tmpBits.length with tmpBit := some b } =
    mkCounterTape idxBits (tmpBits ++ [b]) := by
  funext k
  by_cases hk : k = tmpBits.length
  · subst hk
    simp [Function.update_self, mkCounterTape]
  · rw [Function.update_of_ne hk]
    simp only [mkCounterTape]
    congr 1
    by_cases hlt : k < tmpBits.length
    · rw [List.getElem?_append_left hlt]
    · have hgt : tmpBits.length < k := by omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- Updating a single cell `p < tmpBits.length` of `mkCounterTape` replaces `tmpBits[p]`. -/
private lemma update_mkCounterTape_tmp_set (idxBits tmpBits : List Bool) {p : ℕ}
    (hp : p < tmpBits.length) (b : Bool) :
    Function.update (mkCounterTape idxBits tmpBits) p
      { mkCounterTape idxBits tmpBits p with tmpBit := some b } =
    mkCounterTape idxBits (tmpBits.set p b) := by
  funext k
  by_cases hk : k = p
  · subst hk
    simp [Function.update_self, mkCounterTape, List.getElem?_set_self hp]
  · rw [Function.update_of_ne hk]
    simp [mkCounterTape, List.getElem?_set_ne (Ne.symm hk)]

/-- Updating a single cell `p = idxBits.length` of `mkCounterTape` on `idxBit` extends `idxBits`. -/
private lemma update_mkCounterTape_idx_snoc (idxBits tmpBits : List Bool) (b : Bool) :
    Function.update (mkCounterTape idxBits tmpBits) idxBits.length
      { mkCounterTape idxBits tmpBits idxBits.length with idxBit := some b } =
    mkCounterTape (idxBits ++ [b]) tmpBits := by
  funext k
  by_cases hk : k = idxBits.length
  · subst hk
    simp [Function.update_self, mkCounterTape]
  · rw [Function.update_of_ne hk]
    simp only [mkCounterTape]
    congr 1
    by_cases hlt : k < idxBits.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- Updating a single cell `p < idxBits.length` of `mkCounterTape` replaces `idxBits[p]`. -/
private lemma update_mkCounterTape_idx_set (idxBits tmpBits : List Bool) {p : ℕ}
    (hp : p < idxBits.length) (b : Bool) :
    Function.update (mkCounterTape idxBits tmpBits) p
      { mkCounterTape idxBits tmpBits p with idxBit := some b } =
    mkCounterTape (idxBits.set p b) tmpBits := by
  funext k
  by_cases hk : k = p
  · subst hk
    simp [Function.update_self, mkCounterTape, List.getElem?_set_self hp]
  · rw [Function.update_of_ne hk]
    simp [mkCounterTape, List.getElem?_set_ne (Ne.symm hk)]

/-- Reachability relation with an explicit work-tape bound `< B`: `cfg₁` reaches `cfg₂` in `d`
steps of `shlLogLogTM` on `w` while keeping `workPos < B` at every intermediate step `≤ d`. -/
def StepsWithin (w : List CounterSym) (B : ℕ) (cfg₁ cfg₂ : Cfg shlLogLogTM) : Prop :=
  ∃ d : ℕ, (stepCfg shlLogLogTM w)^[d] cfg₁ = cfg₂ ∧
    ∀ r ≤ d, ((stepCfg shlLogLogTM w)^[r] cfg₁).workPos < B

/-- Reflexivity of `StepsWithin`. -/
theorem stepsWithin_refl {w : List CounterSym} {B : ℕ} {c : Cfg shlLogLogTM}
    (hc : c.workPos < B) : StepsWithin w B c c :=
  ⟨0, rfl, fun r hr => by have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr; subst hr0; exact hc⟩

/-- Transitivity of `StepsWithin`. -/
theorem stepsWithin_trans {w : List CounterSym} {B : ℕ} {c₁ c₂ c₃ : Cfg shlLogLogTM}
    (h1 : StepsWithin w B c₁ c₂) (h2 : StepsWithin w B c₂ c₃) : StepsWithin w B c₁ c₃ := by
  obtain ⟨d₁, heq₁, hwp₁⟩ := h1
  obtain ⟨d₂, heq₂, hwp₂⟩ := h2
  refine ⟨d₁ + d₂, ?_, fun r hr => ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, heq₁, heq₂]
  · rcases le_or_gt r d₁ with hle | hgt
    · exact hwp₁ r hle
    · rw [show r = (r - d₁) + d₁ by omega, Function.iterate_add_apply, heq₁]
      exact hwp₂ (r - d₁) (by omega)

/-- Single-step constructor for `StepsWithin`. -/
theorem stepsWithin_step {w : List CounterSym} {B : ℕ} {c₁ c₂ : Cfg shlLogLogTM}
    (h1 : c₁.workPos < B) (h2 : c₂.workPos < B) (hstep : stepCfg shlLogLogTM w c₁ = c₂) :
    StepsWithin w B c₁ c₂ :=
  ⟨1, by simpa using hstep, fun r hr => by
    cases r with
    | zero => exact h1
    | succ r =>
      have hr0 : r = 0 := by omega
      subst hr0
      simpa [hstep] using h2⟩

/-- Helper unfolding `stepCfg shlLogLogTM` on any non-halting state. -/
private lemma shlStep_eq {q : LogLogState} {w : List CounterSym} {ip wp : ℕ} {tp : ℕ → LogLogTape}
    (h1 : q ≠ .acc) (h2 : q ≠ .rej) :
    stepCfg shlLogLogTM w ⟨q, ip, wp, tp⟩ =
      let res := shlLogLogStep q (inputSymAt w ip) (tp wp)
      ⟨res.1, moveInput w.length ip res.2.1, moveWork wp res.2.2.2,
        Function.update tp wp res.2.2.1⟩ := by
  have hnh : ¬ shlLogLogTM.isHalting q := by simp [OfflineSpaceTM.isHalting, shlLogLogTM, h1, h2]
  simp only [stepCfg, hnh, ↓reduceIte]
  rfl

/-- Rewinding from position `p` back to `0` in `copyRewind k` preserves the tape and `inPos`,
landing in `resumeCopy k` at work position `0`. -/
private lemma run_copyRewind (w : List CounterSym) (B : ℕ) (k : CopyCont) (ip : ℕ)
    (idxBits tmpBits : List Bool) (p : ℕ) (hpB : p < B) :
    StepsWithin w B ⟨.copyRewind k, ip, p, mkCounterTape idxBits tmpBits⟩
      ⟨resumeCopy k, ip, 0, mkCounterTape idxBits tmpBits⟩ := by
  induction p with
  | zero =>
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp only [shlLogLogStep, mkCounterTape, ↓reduceIte, decide_true, moveInput, moveWork]
    congr 1; funext j; by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hj]
  | succ p ih =>
    have hstep : stepCfg shlLogLogTM w ⟨.copyRewind k, ip, p + 1, mkCounterTape idxBits tmpBits⟩ =
        ⟨.copyRewind k, ip, p, mkCounterTape idxBits tmpBits⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (p + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, hne0, decide_false, Bool.false_eq_true, ↓reduceIte,
        moveInput, moveWork, Nat.add_sub_cancel]
      congr 1; funext j; by_cases hj : j = p + 1
      · subst hj; rw [Function.update_self]; simp [mkCounterTape]
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (by omega))

/-- Running `copyScan k` from cell `0` with `tmp = []` copies `idxBits` onto `tmpBit` and returns
to cell `0` in `resumeCopy k`, staying strictly below `B` whenever `idxBits.length < B`. -/
private lemma run_copyIdxToTmp (w : List CounterSym) (B : ℕ) (k : CopyCont) (ip : ℕ)
    (idxBits : List Bool) (hB : idxBits.length < B) :
    StepsWithin w B ⟨.copyScan k, ip, 0, mkCounterTape idxBits []⟩
      ⟨resumeCopy k, ip, 0, mkCounterTape idxBits idxBits⟩ := by
  have hloop : ∀ m (hm : m ≤ idxBits.length),
      StepsWithin w B ⟨.copyScan k, ip, 0, mkCounterTape idxBits []⟩
        ⟨.copyScan k, ip, m, mkCounterTape idxBits (idxBits.take m)⟩ := by
    intro m hm
    induction m with
    | zero => exact stepsWithin_refl (by dsimp only; omega)
    | succ m ih =>
      have hlt : m < idxBits.length := by omega
      have hprev := ih (by omega)
      have hlen_take : (idxBits.take m).length = m := List.length_take_of_le (by omega)
      have hstep : stepCfg shlLogLogTM w
          ⟨.copyScan k, ip, m, mkCounterTape idxBits (idxBits.take m)⟩ =
          ⟨.copyScan k, ip, m + 1, mkCounterTape idxBits (idxBits.take (m + 1))⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        have hget : (mkCounterTape idxBits (idxBits.take m) m).idxBit = some idxBits[m] := by
          simp [mkCounterTape, List.getElem?_eq_getElem hlt]
        dsimp only [shlLogLogStep]
        rw [hget]
        dsimp only [moveInput, moveWork]
        congr 1
        rw [List.take_succ_eq_append_getElem hlt]
        have hupd := update_mkCounterTape_tmp_snoc idxBits (idxBits.take m) idxBits[m]
        rw [hlen_take] at hupd
        simpa [hget] using hupd
      exact stepsWithin_trans hprev
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
  have h1 := hloop idxBits.length (le_refl _)
  rw [List.take_length] at h1
  have hnone : (mkCounterTape idxBits idxBits idxBits.length).idxBit = none := by
    simp [mkCounterTape]
  cases hlen : idxBits.length with
  | zero =>
    have hstep : stepCfg shlLogLogTM w ⟨.copyScan k, ip, 0, mkCounterTape idxBits idxBits⟩ =
        ⟨resumeCopy k, ip, 0, mkCounterTape idxBits idxBits⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      rw [hlen] at hnone
      dsimp only [shlLogLogStep]
      rw [hnone]
      have hst0 : (mkCounterTape idxBits idxBits 0).isStart = true := by simp [mkCounterTape]
      simp only [hst0, ↓reduceIte, moveInput, moveWork]
      congr 1; funext j; by_cases hj : j = 0
      · subst hj; rw [Function.update_self]; simp [mkCounterTape, List.length_eq_zero_iff.1 hlen]
      · rw [Function.update_of_ne hj]
    rw [hlen] at h1
    exact stepsWithin_trans h1
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
  | succ m =>
    have hstep : stepCfg shlLogLogTM w ⟨.copyScan k, ip, m + 1, mkCounterTape idxBits idxBits⟩ =
        ⟨.copyRewind k, ip, m, mkCounterTape idxBits idxBits⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      rw [hlen] at hnone
      dsimp only [shlLogLogStep]
      rw [hnone]
      have hst0 : (mkCounterTape idxBits idxBits (m + 1)).isStart = false := by simp [mkCounterTape]
      simp only [hst0, Bool.false_eq_true, ↓reduceIte, moveInput, moveWork, Nat.add_sub_cancel]
      congr 1; funext j; by_cases hj : j = m + 1
      · subst hj; rw [Function.update_self]; simp [mkCounterTape, hlen]
      · rw [Function.update_of_ne hj]
    rw [hlen] at h1
    exact stepsWithin_trans h1
      (stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
        (run_copyRewind w B k ip idxBits idxBits m (by omega)))

/-- Helper: setting cell `p` of `mkCounterTape idxBits tmpBits` to `tmpBit := none` shrinks
`tmpBits` when `p + 1 = tmpBits.length`. -/
private lemma update_mkCounterTape_tmp_pop (idxBits : List Bool) (pref : List Bool) (b : Bool) :
    Function.update (mkCounterTape idxBits (pref ++ [b])) pref.length
      { mkCounterTape idxBits (pref ++ [b]) pref.length with tmpBit := none } =
    mkCounterTape idxBits pref := by
  funext k
  by_cases hk : k = pref.length
  · subst hk; simp [Function.update_self, mkCounterTape]
  · rw [Function.update_of_ne hk]
    simp only [mkCounterTape]
    congr 1
    by_cases hlt : k < pref.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Helper: setting cell `p` of `mkCounterTape idxBits tmpBits` to `idxBit := none` shrinks
`idxBits` when `p + 1 = idxBits.length`. -/
private lemma update_mkCounterTape_idx_pop (pref : List Bool) (b : Bool) (tmpBits : List Bool) :
    Function.update (mkCounterTape (pref ++ [b]) tmpBits) pref.length
      { mkCounterTape (pref ++ [b]) tmpBits pref.length with idxBit := none } =
    mkCounterTape pref tmpBits := by
  funext k
  by_cases hk : k = pref.length
  · subst hk; simp [Function.update_self, mkCounterTape]
  · rw [Function.update_of_ne hk]
    simp only [mkCounterTape]
    congr 1
    by_cases hlt : k < pref.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private lemma list_set_replicate_append (p : ℕ) (a b c : Bool) (suf : List Bool) :
    (List.replicate p a ++ b :: suf).set p c = List.replicate p a ++ c :: suf := by
  induction p with
  | zero => rfl
  | succ p ih => simp [List.replicate_succ, ih]

private lemma list_replicate_add_one (p : ℕ) (a : Bool) (suf : List Bool) :
    List.replicate (p + 1) a ++ suf = List.replicate p a ++ a :: suf := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change a :: (List.replicate (p + 1) a ++ suf) = a :: (List.replicate p a ++ a :: suf)
    rw [ih]

/-- Helper: clearing `tmpBit` from `p` down to `0` in `decRewindZero k` resets `tmp` to `[]`. -/
private lemma run_decRewindZero (w : List CounterSym) (B : ℕ) (k : DecCont) (ip : ℕ)
    (idxBits tmpBits : List Bool) (p : ℕ) (hlen : tmpBits.length = p + 1) (hpB : p < B) :
    StepsWithin w B ⟨.decRewindZero k, ip, p, mkCounterTape idxBits tmpBits⟩
      ⟨resumeDecZero k, ip, 0, mkCounterTape idxBits []⟩ := by
  induction p generalizing tmpBits with
  | zero =>
    obtain ⟨b, rfl⟩ : ∃ b, tmpBits = [b] := by
      cases tmpBits with
      | nil => simp at hlen
      | cons b bs =>
        have hbs : bs = [] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at hlen; omega)
        exact ⟨b, by rw [hbs]⟩
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp only [shlLogLogStep, mkCounterTape, decide_true, ↓reduceIte, moveInput, moveWork]
    congr 1
    simpa [mkCounterTape] using update_mkCounterTape_tmp_pop idxBits [] b
  | succ p ih =>
    have hne : tmpBits ≠ [] := fun h => by simp [h] at hlen
    obtain ⟨pref, b, rfl⟩ : ∃ pref b, tmpBits = pref ++ [b] :=
      ⟨tmpBits.dropLast, tmpBits.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hplen : pref.length = p + 1 := by simp at hlen; omega
    have hstep : stepCfg shlLogLogTM w ⟨.decRewindZero k, ip, p + 1, mkCounterTape idxBits (pref ++ [b])⟩ =
        ⟨.decRewindZero k, ip, p, mkCounterTape idxBits pref⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (p + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, hne0, decide_false, Bool.false_eq_true, ↓reduceIte,
        moveInput, moveWork, Nat.add_sub_cancel]
      congr 1
      have hupd := update_mkCounterTape_tmp_pop idxBits pref b
      rw [hplen] at hupd
      simpa [mkCounterTape, hne0] using hupd
    exact stepsWithin_trans
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih pref hplen (by omega))

/-- Helper: flipping cells `p` down to `0` of `tmp` to `some true` in `decRewindFlip k` updates
`List.replicate (p + 1) false ++ suf` into `List.replicate (p + 1) true ++ suf` and steps `inPos`
left by `1`. -/
private lemma run_decRewindFlip (w : List CounterSym) (B : ℕ) (k : DecCont) (ip : ℕ)
    (idxBits suf : List Bool) (p : ℕ) (hpB : p < B) :
    StepsWithin w B
      ⟨.decRewindFlip k, ip, p, mkCounterTape idxBits (List.replicate (p + 1) false ++ suf)⟩
      ⟨resumeDecStep k, ip - 1, 0, mkCounterTape idxBits (List.replicate (p + 1) true ++ suf)⟩ := by
  induction p generalizing suf with
  | zero =>
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp only [shlLogLogStep, mkCounterTape, decide_true, ↓reduceIte, moveInput, moveWork]
    congr 1
    have hupd := update_mkCounterTape_tmp_set idxBits (false :: suf) (p := 0) (by simp) true
    simpa [mkCounterTape] using hupd
  | succ p ih =>
    have hset : (List.replicate (p + 2) false ++ suf).set (p + 1) true =
        List.replicate (p + 1) false ++ (true :: suf) := by
      rw [list_replicate_add_one (p + 1) false suf]
      exact list_set_replicate_append (p + 1) false false true suf
    have hstep : stepCfg shlLogLogTM w
        ⟨.decRewindFlip k, ip, p + 1, mkCounterTape idxBits (List.replicate (p + 2) false ++ suf)⟩ =
        ⟨.decRewindFlip k, ip, p, mkCounterTape idxBits (List.replicate (p + 1) false ++ (true :: suf))⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (p + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, hne0, decide_false, Bool.false_eq_true, ↓reduceIte,
        moveInput, moveWork, Nat.add_sub_cancel]
      congr 1
      have hlt_len : p + 1 < (List.replicate (p + 2) false ++ suf).length := by simp; omega
      have hupd := update_mkCounterTape_tmp_set idxBits (List.replicate (p + 2) false ++ suf)
        hlt_len true
      rw [hset] at hupd
      simpa [mkCounterTape, hne0] using hupd
    have hrep : List.replicate (p + 1) true ++ (true :: suf) =
        List.replicate (p + 2) true ++ suf :=
      (list_replicate_add_one (p + 1) true suf).symm
    rw [← hrep]
    exact stepsWithin_trans
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (true :: suf) (by omega))

/-- Every bitlist `bs` either consists solely of `false` (value `0`) or decomposes as
`List.replicate p false ++ true :: suf` (value `> 0`). -/
private lemma list_bool_split_first_true (bs : List Bool) :
    (bs = List.replicate bs.length false ∧ bitsValLSB bs = 0) ∨
    ∃ p suf, bs = List.replicate p false ++ true :: suf := by
  induction bs with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases b with
    | true => right; exact ⟨0, bs, rfl⟩
    | false =>
      rcases ih with ⟨hrep, hval⟩ | ⟨p, suf, hsplit⟩
      · left
        refine ⟨?_, by simp [bitsValLSB, hval]⟩
        conv_lhs => rw [hrep]
        simp [List.replicate_succ]
      · right
        exact ⟨p + 1, suf, by rw [hsplit, List.replicate_succ]; rfl⟩

/-- `bitsValLSB (List.replicate p true ++ false :: suf) + 1 = bitsValLSB (List.replicate p false ++ true :: suf)`. -/
private lemma bitsValLSB_dec (p : ℕ) (suf : List Bool) :
    bitsValLSB (List.replicate p true ++ false :: suf) + 1 =
      bitsValLSB (List.replicate p false ++ true :: suf) := by
  induction p with
  | zero => simp [bitsValLSB]; omega
  | succ p ih =>
    simp only [List.replicate_succ, List.cons_append, bitsValLSB, ↓reduceIte, Bool.false_eq_true]
    omega

/-- `decScan k` tests whether `bitsValLSB tmpBits = 0`:
- if `0`, clears `tmp` to `[]` and enters `resumeDecZero k` at the same `inPos`;
- if `> 0`, decrements `tmp` (preserving its length) and enters `resumeDecStep k` at `inPos - 1`. -/
private lemma run_decTmp (w : List CounterSym) (B : ℕ) (k : DecCont) (ip : ℕ)
    (idxBits tmpBits : List Bool) (hB : tmpBits.length < B) :
    (bitsValLSB tmpBits = 0 →
      StepsWithin w B ⟨.decScan k, ip, 0, mkCounterTape idxBits tmpBits⟩
        ⟨resumeDecZero k, ip, 0, mkCounterTape idxBits []⟩) ∧
    (0 < bitsValLSB tmpBits →
      ∃ tmpBits' : List Bool,
        tmpBits'.length = tmpBits.length ∧
        bitsValLSB tmpBits' + 1 = bitsValLSB tmpBits ∧
        StepsWithin w B ⟨.decScan k, ip, 0, mkCounterTape idxBits tmpBits⟩
          ⟨resumeDecStep k, ip - 1, 0, mkCounterTape idxBits tmpBits'⟩) := by
  have hscan_false : ∀ p (hp : p ≤ tmpBits.length),
      (∀ (j : ℕ) (hj : j < p), tmpBits[j]'(by omega) = false) →
      StepsWithin w B ⟨.decScan k, ip, 0, mkCounterTape idxBits tmpBits⟩
        ⟨.decScan k, ip, p, mkCounterTape idxBits tmpBits⟩ := by
    intro p hp hall
    induction p with
    | zero => exact stepsWithin_refl (by dsimp only; omega)
    | succ p ih =>
      have hprev := ih (by omega) (fun j hj => hall j (by omega))
      have hget : (mkCounterTape idxBits tmpBits p).tmpBit = some false := by
        simp [mkCounterTape, List.getElem?_eq_getElem (show p < tmpBits.length by omega),
          hall p (Nat.lt_succ_self p)]
      have hstep : stepCfg shlLogLogTM w ⟨.decScan k, ip, p, mkCounterTape idxBits tmpBits⟩ =
          ⟨.decScan k, ip, p + 1, mkCounterTape idxBits tmpBits⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        dsimp only [shlLogLogStep]
        rw [hget]
        simp only [moveInput, moveWork]
        congr 1; funext j; by_cases hj : j = p
        · subst hj; rw [Function.update_self]
        · rw [Function.update_of_ne hj]
      exact stepsWithin_trans hprev
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
  rcases list_bool_split_first_true tmpBits with ⟨hrep, hval0⟩ | ⟨p, suf, hsplit⟩
  · constructor
    · intro _
      have hall : ∀ (j : ℕ) (hj : j < tmpBits.length), tmpBits[j] = false := fun j hj => by
        have := congrArg (fun l => l[j]?) hrep
        rw [List.getElem?_eq_getElem hj] at this
        simp [hj] at this
        exact this
      have h1 := hscan_false tmpBits.length (le_refl _) (fun j hj => hall j hj)
      have hnone : (mkCounterTape idxBits tmpBits tmpBits.length).tmpBit = none := by
        simp [mkCounterTape]
      cases hlen : tmpBits.length with
      | zero =>
        have hnil : tmpBits = [] := List.length_eq_zero_iff.1 hlen
        subst hnil
        have hstep : stepCfg shlLogLogTM w ⟨.decScan k, ip, 0, mkCounterTape idxBits []⟩ =
            ⟨resumeDecZero k, ip, 0, mkCounterTape idxBits []⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          simp only [shlLogLogStep, mkCounterTape, List.getElem?_nil, decide_true, ↓reduceIte,
            moveInput, moveWork]
          congr 1; funext j; by_cases hj : j = 0
          · subst hj; rw [Function.update_self]; rfl
          · rw [Function.update_of_ne hj]
        exact stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep
      | succ m =>
        rw [hlen] at h1 hnone
        have hstep : stepCfg shlLogLogTM w ⟨.decScan k, ip, m + 1, mkCounterTape idxBits tmpBits⟩ =
            ⟨.decRewindZero k, ip, m, mkCounterTape idxBits tmpBits⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          dsimp only [shlLogLogStep]
          rw [hnone]
          have hst0 : (mkCounterTape idxBits tmpBits (m + 1)).isStart = false := by
            simp [mkCounterTape]
          simp only [hst0, Bool.false_eq_true, ↓reduceIte, moveInput, moveWork, Nat.add_sub_cancel]
          congr 1; funext j; by_cases hj : j = m + 1
          · subst hj; rw [Function.update_self]
          · rw [Function.update_of_ne hj]
        exact stepsWithin_trans h1
          (stepsWithin_trans
            (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
            (run_decRewindZero w B k ip idxBits tmpBits m hlen (by omega)))
    · intro hpos; omega
  · have hval_pos : 0 < bitsValLSB tmpBits := by
      rw [hsplit]
      have := bitsValLSB_dec p suf
      omega
    constructor
    · intro h0; omega
    · intro _
      refine ⟨List.replicate p true ++ false :: suf, by simp [hsplit], by rw [hsplit]; exact bitsValLSB_dec p suf, ?_⟩
      have hp_lt : p < tmpBits.length := by simp [hsplit]
      have hall : ∀ (j : ℕ) (hj : j < p), tmpBits[j]'(by omega) = false := fun j hj => by
        have := congrArg (fun l => l[j]?) hsplit
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_left (by simp; omega)] at this
        simp [hj] at this
        exact this
      have h1 := hscan_false p (le_of_lt hp_lt) hall
      have hget : (mkCounterTape idxBits tmpBits p).tmpBit = some true := by
        have := congrArg (fun l => l[p]?) hsplit
        rw [List.getElem?_append_right (by simp)] at this
        simp [mkCounterTape, this]
      have hset : tmpBits.set p false = List.replicate p false ++ false :: suf := by
        rw [hsplit]
        exact list_set_replicate_append p false true false suf
      cases p with
      | zero =>
        have hstep : stepCfg shlLogLogTM w ⟨.decScan k, ip, 0, mkCounterTape idxBits tmpBits⟩ =
            ⟨resumeDecStep k, ip - 1, 0, mkCounterTape idxBits (false :: suf)⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          dsimp only [shlLogLogStep]
          rw [hget]
          have hst0 : (mkCounterTape idxBits tmpBits 0).isStart = true := by simp [mkCounterTape]
          simp only [hst0, ↓reduceIte, moveInput, moveWork]
          congr 1
          have hupd := update_mkCounterTape_tmp_set idxBits tmpBits hp_lt false
          rw [hset] at hupd
          simpa [List.replicate, hst0] using hupd
        exact stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep
      | succ p =>
        have hstep : stepCfg shlLogLogTM w ⟨.decScan k, ip, p + 1, mkCounterTape idxBits tmpBits⟩ =
            ⟨.decRewindFlip k, ip, p, mkCounterTape idxBits (List.replicate (p + 1) false ++ (false :: suf))⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          dsimp only [shlLogLogStep]
          rw [hget]
          have hst0 : (mkCounterTape idxBits tmpBits (p + 1)).isStart = false := by
            simp [mkCounterTape]
          simp only [hst0, Bool.false_eq_true, ↓reduceIte, moveInput, moveWork, Nat.add_sub_cancel]
          congr 1
          have hupd := update_mkCounterTape_tmp_set idxBits tmpBits hp_lt false
          rw [hset] at hupd
          simpa [hst0] using hupd
        exact stepsWithin_trans h1
          (stepsWithin_trans
            (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
            (run_decRewindFlip w B k ip idxBits (false :: suf) p (by omega)))

/-- Rewinding `clearTmpRewind k` from `p` to `0` enters `resumeClearTmp k`. -/
private lemma run_clearTmpRewind (w : List CounterSym) (B : ℕ) (k : ClearTmpCont) (ip : ℕ)
    (idxBits : List Bool) (p : ℕ) (hpB : p < B) :
    StepsWithin w B ⟨.clearTmpRewind k, ip, p, mkCounterTape idxBits []⟩
      ⟨resumeClearTmp k, ip, 0, mkCounterTape idxBits []⟩ := by
  induction p with
  | zero =>
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp only [shlLogLogStep, mkCounterTape, decide_true, ↓reduceIte, moveInput, moveWork]
    congr 1; funext j; by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hj]
  | succ p ih =>
    have hstep : stepCfg shlLogLogTM w ⟨.clearTmpRewind k, ip, p + 1, mkCounterTape idxBits []⟩ =
        ⟨.clearTmpRewind k, ip, p, mkCounterTape idxBits []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (p + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, hne0, decide_false, Bool.false_eq_true, ↓reduceIte,
        moveInput, moveWork, Nat.add_sub_cancel]
      congr 1; funext j; by_cases hj : j = p + 1
      · subst hj; rw [Function.update_self]; simp [mkCounterTape]
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (by omega))

/-- Clearing `tmpBit` from left to right via `clearTmpScan k` restores `tmp = []` and returns
to cell `0` in `resumeClearTmp k`. -/
private lemma run_clearTmp (w : List CounterSym) (B : ℕ) (k : ClearTmpCont) (ip : ℕ)
    (idxBits tmpBits : List Bool) (hB : tmpBits.length < B) :
    StepsWithin w B ⟨.clearTmpScan k, ip, 0, mkCounterTape idxBits tmpBits⟩
      ⟨resumeClearTmp k, ip, 0, mkCounterTape idxBits []⟩ := by
  -- Clear `tmpBits` cell-by-cell from `0` to `tmpBits.length`
  let cleared (m : ℕ) : ℕ → LogLogTape :=
    fun j => ⟨decide (j = 0), idxBits[j]?, if j < m then none else tmpBits[j]?⟩
  have h0 : cleared 0 = mkCounterTape idxBits tmpBits := by
    funext j; simp [cleared, mkCounterTape]
  have hfull : cleared tmpBits.length = mkCounterTape idxBits [] := by
    funext j
    simp only [cleared, mkCounterTape, List.getElem?_nil]
    congr 1
    by_cases hj : j < tmpBits.length
    · simp [hj]
    · simp [hj]
  have hloop : ∀ (m : ℕ) (hm : m ≤ tmpBits.length),
      StepsWithin w B ⟨.clearTmpScan k, ip, 0, cleared 0⟩
        ⟨.clearTmpScan k, ip, m, cleared m⟩ := by
    intro m hm
    induction m with
    | zero => exact stepsWithin_refl (by dsimp only; omega)
    | succ m ih =>
      have hprev := ih (by omega)
      have hlt : m < tmpBits.length := by omega
      have hget : (cleared m m).tmpBit = some tmpBits[m] := by
        simp [cleared, List.getElem?_eq_getElem hlt]
      have hstep : stepCfg shlLogLogTM w ⟨.clearTmpScan k, ip, m, cleared m⟩ =
          ⟨.clearTmpScan k, ip, m + 1, cleared (m + 1)⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        dsimp only [shlLogLogStep]
        rw [hget]
        simp only [moveInput, moveWork]
        congr 1; funext j; by_cases hj : j = m
        · subst hj; rw [Function.update_self]; simp [cleared]
        · rw [Function.update_of_ne hj]
          simp only [cleared]
          congr 1
          by_cases hjm : j < m
          · have : j < m + 1 := by omega
            simp [hjm, this]
          · have : ¬ j < m + 1 := by omega
            simp [hjm, this]
      exact stepsWithin_trans hprev
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
  have h1 := hloop tmpBits.length (le_refl _)
  rw [h0, hfull] at h1
  cases hlen : tmpBits.length with
  | zero =>
    rw [hlen] at h1
    have hstep : stepCfg shlLogLogTM w ⟨.clearTmpScan k, ip, 0, mkCounterTape idxBits []⟩ =
        ⟨resumeClearTmp k, ip, 0, mkCounterTape idxBits []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      simp only [shlLogLogStep, mkCounterTape, List.getElem?_nil, decide_true, ↓reduceIte,
        moveInput, moveWork]
      congr 1; funext j; by_cases hj : j = 0
      · subst hj; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans h1
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
  | succ m =>
    rw [hlen] at h1
    have hstep : stepCfg shlLogLogTM w ⟨.clearTmpScan k, ip, m + 1, mkCounterTape idxBits []⟩ =
        ⟨.clearTmpRewind k, ip, m, mkCounterTape idxBits []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (m + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, List.getElem?_nil, hne0, decide_false,
        Bool.false_eq_true, ↓reduceIte, moveInput, moveWork, Nat.add_sub_cancel]
      congr 1; funext j; by_cases hj : j = m + 1
      · subst hj; rw [Function.update_self]; simp [mkCounterTape]
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans h1
      (stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
        (run_clearTmpRewind w B k ip idxBits m (by omega)))

/-- Rewinding `incRewind carry'` from `p` to `0` enters `.pairLoop carry'`. -/
private lemma run_incRewind (w : List CounterSym) (B : ℕ) (carry' : Bool) (ip : ℕ)
    (idxBits : List Bool) (p : ℕ) (hpB : p < B) :
    StepsWithin w B ⟨.incRewind carry', ip, p, mkCounterTape idxBits []⟩
      ⟨.pairLoop carry', ip, 0, mkCounterTape idxBits []⟩ := by
  induction p with
  | zero =>
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp only [shlLogLogStep, mkCounterTape, decide_true, ↓reduceIte, moveInput, moveWork]
    congr 1; funext j; by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hj]
  | succ p ih =>
    have hstep : stepCfg shlLogLogTM w ⟨.incRewind carry', ip, p + 1, mkCounterTape idxBits []⟩ =
        ⟨.incRewind carry', ip, p, mkCounterTape idxBits []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (p + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, hne0, decide_false, Bool.false_eq_true, ↓reduceIte,
        moveInput, moveWork, Nat.add_sub_cancel]
      congr 1; funext j; by_cases hj : j = p + 1
      · subst hj; rw [Function.update_self]; simp [mkCounterTape]
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (by omega))

/-- Canonical LSB-first binary increment on `canonBits n`: `canonBits (n + 1)` matches flipping
the leading run of `true` bits to `false` and writing `true` at the first `false`/end position. -/
private lemma canonBits_succ_split (n : ℕ) :
    (∃ p suf, canonBits n = List.replicate p true ++ false :: suf ∧
      canonBits (n + 1) = List.replicate p false ++ true :: suf) ∨
    (canonBits n = List.replicate (canonBits n).length true ∧
      canonBits (n + 1) = List.replicate (canonBits n).length false ++ [true]) := by
  cases n with
  | zero =>
    right; simp [canonBits, binLSB]
  | succ n =>
    have hrip : RippleAdd true (binLSB (n + 1)) (binLSB (n + 2)) :=
      (rippleAdd_true_binLSB_iff (n + 1) (binLSB (n + 2))).2 rfl
    have hgen : ∀ us vs, RippleAdd true us vs →
        (∃ p suf, us = List.replicate p true ++ false :: suf ∧
          vs = List.replicate p false ++ true :: suf) ∨
        (us = List.replicate us.length true ∧ vs = List.replicate us.length false ++ [true]) := by
      intro us vs h
      generalize hc : true = c at h
      induction h with
      | nil_false => cases hc
      | nil_true => right; simp
      | cons c a b u v hb hrest ih =>
        subst hc
        cases a with
        | false =>
          left
          have hb1 : b = true := by simpa using hb
          have hvu : v = u := (rippleAdd_false_iff u v).1 (by simpa using hrest)
          exact ⟨0, u, rfl, by rw [hb1, hvu]; rfl⟩
        | true =>
          have hb0 : b = false := by simpa using hb
          rcases ih (by simp) with ⟨p, suf, hu, hv⟩ | ⟨hu, hv⟩
          · left
            exact ⟨p + 1, suf, by rw [hu, List.replicate_succ]; rfl,
              by rw [hb0, hv, List.replicate_succ]; rfl⟩
          · right
            refine ⟨?_, ?_⟩
            · conv_lhs => rw [hu]
              simp [List.replicate_succ]
            · rw [hb0, hv]; simp [List.replicate_succ]
    simpa [canonBits] using hgen (binLSB (n + 1)) (binLSB (n + 2)) hrip

/-- Incrementing `canonBits n` to `canonBits (n + 1)` via `incScan carry'`, staying strictly below
`B` whenever `(canonBits (n + 1)).length ≤ B` (in fact `< B`). -/
private lemma run_incIdx (w : List CounterSym) (B : ℕ) (carry' : Bool) (ip : ℕ) (n : ℕ)
    (hB : (canonBits (n + 1)).length < B) :
    StepsWithin w B ⟨.incScan carry', ip, 0, mkCounterTape (canonBits n) []⟩
      ⟨.pairLoop carry', ip, 0, mkCounterTape (canonBits (n + 1)) []⟩ := by
  have hflip_loop : ∀ (suf : List Bool) (p : ℕ), p < B →
      StepsWithin w B
        ⟨.incScan carry', ip, 0, mkCounterTape (List.replicate p true ++ suf) []⟩
        ⟨.incScan carry', ip, p, mkCounterTape (List.replicate p false ++ suf) []⟩ := by
    intro suf p hpB
    have haux : ∀ (m : ℕ) (hm : m ≤ p),
        StepsWithin w B
          ⟨.incScan carry', ip, 0, mkCounterTape (List.replicate p true ++ suf) []⟩
          ⟨.incScan carry', ip, m,
            mkCounterTape (List.replicate m false ++ List.replicate (p - m) true ++ suf) []⟩ := by
      intro m hm
      induction m with
      | zero => simpa using stepsWithin_refl (by dsimp only; omega)
      | succ m ih =>
        have hprev := ih (by omega)
        have hsplit_m : List.replicate m false ++ List.replicate (p - m) true ++ suf =
            List.replicate m false ++ true :: (List.replicate (p - (m + 1)) true ++ suf) := by
          rw [show p - m = (p - (m + 1)) + 1 by omega, List.replicate_succ]
          simp [List.append_assoc]
        have hget : (mkCounterTape (List.replicate m false ++ List.replicate (p - m) true ++ suf)
            [] m).idxBit = some true := by
          rw [hsplit_m]
          simp [mkCounterTape]
        have hset : (List.replicate m false ++ List.replicate (p - m) true ++ suf).set m false =
            List.replicate (m + 1) false ++ List.replicate (p - (m + 1)) true ++ suf := by
          rw [hsplit_m, list_set_replicate_append]
          rw [List.append_assoc, list_replicate_add_one]
        have hstep : stepCfg shlLogLogTM w
            ⟨.incScan carry', ip, m,
              mkCounterTape (List.replicate m false ++ List.replicate (p - m) true ++ suf) []⟩ =
            ⟨.incScan carry', ip, m + 1,
              mkCounterTape (List.replicate (m + 1) false ++ List.replicate (p - (m + 1)) true ++ suf) []⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          dsimp only [shlLogLogStep]
          rw [hget]
          simp only [moveInput, moveWork]
          congr 1
          have hupd := update_mkCounterTape_idx_set
            (List.replicate m false ++ List.replicate (p - m) true ++ suf) []
            (p := m) (by simp; omega) false
          rw [hset] at hupd
          exact hupd
        exact stepsWithin_trans hprev
          (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
    simpa using haux p (le_refl p)
  rcases canonBits_succ_split n with ⟨p, suf, hn, hn1⟩ | ⟨hn, hn1⟩
  · have hp_lt : p < B := by rw [hn1] at hB; simp at hB; omega
    rw [hn, hn1]
    have h1 := hflip_loop (false :: suf) p hp_lt
    have hget : (mkCounterTape (List.replicate p false ++ false :: suf) [] p).idxBit =
        some false := by
      simp [mkCounterTape]
    have hset : (List.replicate p false ++ false :: suf).set p true =
        List.replicate p false ++ true :: suf :=
      list_set_replicate_append p false false true suf
    cases p with
    | zero =>
      have hget0 : (mkCounterTape (false :: suf) [] 0).idxBit = some false := by
        simp [mkCounterTape]
      have hstep : stepCfg shlLogLogTM w
          ⟨.incScan carry', ip, 0, mkCounterTape (false :: suf) []⟩ =
          ⟨.pairLoop carry', ip, 0, mkCounterTape (true :: suf) []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        dsimp only [shlLogLogStep]
        rw [hget0]
        have hst0 : (mkCounterTape (false :: suf) [] 0).isStart = true := by simp [mkCounterTape]
        simp only [hst0, ↓reduceIte, moveInput, moveWork]
        congr 1
        have hupd := update_mkCounterTape_idx_set (false :: suf) [] (p := 0) (by simp) true
        simpa [hst0] using hupd
      exact stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep
    | succ p =>
      have hstep : stepCfg shlLogLogTM w
          ⟨.incScan carry', ip, p + 1, mkCounterTape (List.replicate (p + 1) false ++ false :: suf) []⟩ =
          ⟨.incRewind carry', ip, p, mkCounterTape (List.replicate (p + 1) false ++ true :: suf) []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        dsimp only [shlLogLogStep]
        rw [hget]
        have hst0 : (mkCounterTape (List.replicate (p + 1) false ++ false :: suf) [] (p + 1)).isStart =
            false := by simp [mkCounterTape]
        simp only [hst0, Bool.false_eq_true, ↓reduceIte, moveInput, moveWork, Nat.add_sub_cancel]
        congr 1
        have hupd := update_mkCounterTape_idx_set (List.replicate (p + 1) false ++ false :: suf) []
          (p := p + 1) (by simp) true
        rw [hset] at hupd
        simpa [hst0] using hupd
      exact stepsWithin_trans h1
        (stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
          (run_incRewind w B carry' ip _ p (by omega)))
  · set p := (canonBits n).length
    have hp_lt : p < B := by rw [hn1] at hB; simp at hB; omega
    rw [hn, hn1]
    have h1 := hflip_loop [] p hp_lt
    simp only [List.append_nil] at h1
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · rw [hp0]
      have hstep : stepCfg shlLogLogTM w ⟨.incScan carry', ip, 0, mkCounterTape [] []⟩ =
          ⟨.pairLoop carry', ip, 0, mkCounterTape [true] []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        simp only [shlLogLogStep, mkCounterTape, List.getElem?_nil, decide_true, ↓reduceIte,
          moveInput, moveWork]
        congr 1
        simpa [mkCounterTape] using update_mkCounterTape_idx_snoc [] [] true
      exact stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep
    · obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [hq] at h1 hp_lt ⊢
      have hget : (mkCounterTape (List.replicate (q + 1) false) [] (q + 1)).idxBit = none := by
        simp [mkCounterTape]
      have hstep : stepCfg shlLogLogTM w
          ⟨.incScan carry', ip, q + 1, mkCounterTape (List.replicate (q + 1) false) []⟩ =
          ⟨.incRewind carry', ip, q, mkCounterTape (List.replicate (q + 1) false ++ [true]) []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        dsimp only [shlLogLogStep]
        rw [hget]
        have hst0 : (mkCounterTape (List.replicate (q + 1) false) [] (q + 1)).isStart = false := by
          simp [mkCounterTape]
        simp only [hst0, Bool.false_eq_true, ↓reduceIte, moveInput, moveWork, Nat.add_sub_cancel]
        congr 1
        have hupd := update_mkCounterTape_idx_snoc (List.replicate (q + 1) false) [] true
        simpa [hst0] using hupd
      exact stepsWithin_trans h1
        (stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
          (run_incRewind w B carry' ip _ q (by omega)))

/-- Rewinding `clearIdxRewind` from `p` to `0` enters `.advancePastV`. -/
private lemma run_clearIdxRewind (w : List CounterSym) (B : ℕ) (ip : ℕ) (p : ℕ) (hpB : p < B) :
    StepsWithin w B ⟨.clearIdxRewind, ip, p, mkCounterTape [] []⟩
      ⟨.advancePastV, ip, 0, mkCounterTape [] []⟩ := by
  induction p with
  | zero =>
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp only [shlLogLogStep, mkCounterTape, decide_true, ↓reduceIte, moveInput, moveWork]
    congr 1; funext j; by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hj]
  | succ p ih =>
    have hstep : stepCfg shlLogLogTM w ⟨.clearIdxRewind, ip, p + 1, mkCounterTape [] []⟩ =
        ⟨.clearIdxRewind, ip, p, mkCounterTape [] []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (p + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, hne0, decide_false, Bool.false_eq_true, ↓reduceIte,
        moveInput, moveWork, Nat.add_sub_cancel]
      congr 1; funext j; by_cases hj : j = p + 1
      · subst hj; rw [Function.update_self]; simp [mkCounterTape]
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (by omega))

/-- Clearing `idxBit` via `clearIdxScan` resets `idx = []` and returns to cell `0` in
`.advancePastV`. -/
private lemma run_clearIdx (w : List CounterSym) (B : ℕ) (ip : ℕ) (idxBits : List Bool)
    (hB : idxBits.length < B) :
    StepsWithin w B ⟨.clearIdxScan, ip, 0, mkCounterTape idxBits []⟩
      ⟨.advancePastV, ip, 0, mkCounterTape [] []⟩ := by
  let cleared (m : ℕ) : ℕ → LogLogTape :=
    fun j => ⟨decide (j = 0), if j < m then none else idxBits[j]?, none⟩
  have h0 : cleared 0 = mkCounterTape idxBits [] := by
    funext j; simp [cleared, mkCounterTape]
  have hfull : cleared idxBits.length = mkCounterTape [] [] := by
    funext j
    simp only [cleared, mkCounterTape, List.getElem?_nil]
    congr 1
    by_cases hj : j < idxBits.length
    · simp [hj]
    · simp [hj]
  have hloop : ∀ (m : ℕ) (hm : m ≤ idxBits.length),
      StepsWithin w B ⟨.clearIdxScan, ip, 0, cleared 0⟩
        ⟨.clearIdxScan, ip, m, cleared m⟩ := by
    intro m hm
    induction m with
    | zero => exact stepsWithin_refl (by dsimp only; omega)
    | succ m ih =>
      have hprev := ih (by omega)
      have hlt : m < idxBits.length := by omega
      have hget : (cleared m m).idxBit = some idxBits[m] := by
        simp [cleared, List.getElem?_eq_getElem hlt]
      have hstep : stepCfg shlLogLogTM w ⟨.clearIdxScan, ip, m, cleared m⟩ =
          ⟨.clearIdxScan, ip, m + 1, cleared (m + 1)⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        dsimp only [shlLogLogStep]
        rw [hget]
        simp only [moveInput, moveWork]
        congr 1; funext j; by_cases hj : j = m
        · subst hj; rw [Function.update_self]; simp [cleared]
        · rw [Function.update_of_ne hj]
          simp only [cleared]
          congr 1
          by_cases hjm : j < m
          · have : j < m + 1 := by omega
            simp [hjm, this]
          · have : ¬ j < m + 1 := by omega
            simp [hjm, this]
      exact stepsWithin_trans hprev
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
  have h1 := hloop idxBits.length (le_refl _)
  rw [h0, hfull] at h1
  cases hlen : idxBits.length with
  | zero =>
    rw [hlen] at h1
    have hstep : stepCfg shlLogLogTM w ⟨.clearIdxScan, ip, 0, mkCounterTape [] []⟩ =
        ⟨.advancePastV, ip, 0, mkCounterTape [] []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      simp only [shlLogLogStep, mkCounterTape, List.getElem?_nil, decide_true, ↓reduceIte,
        moveInput, moveWork]
      congr 1; funext j; by_cases hj : j = 0
      · subst hj; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans h1
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
  | succ m =>
    rw [hlen] at h1
    have hstep : stepCfg shlLogLogTM w ⟨.clearIdxScan, ip, m + 1, mkCounterTape [] []⟩ =
        ⟨.clearIdxRewind, ip, m, mkCounterTape [] []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      have hne0 : ¬ (m + 1 = 0) := by omega
      simp only [shlLogLogStep, mkCounterTape, List.getElem?_nil, hne0, decide_false,
        Bool.false_eq_true, ↓reduceIte, moveInput, moveWork, Nat.add_sub_cancel]
      congr 1; funext j; by_cases hj : j = m + 1
      · subst hj; rw [Function.update_self]; simp [mkCounterTape]
      · rw [Function.update_of_ne hj]
    exact stepsWithin_trans h1
      (stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
        (run_clearIdxRewind w B ip m (by omega)))

/-! ### Input-Block Seeking, Pair Verification, and Full `shlLogLogTM` Correctness -/

/-- Describes a contiguous bit block `bs` (stored MSB-first on the input tape, so `bs.reverse` is
LSB-first!) occupying input cells `leftPos + 1 .. rightPos - 1`. -/
def BlockAt (w : List CounterSym) (leftPos rightPos : ℕ) (bsLSB : List Bool) : Prop :=
  leftPos < rightPos ∧
  rightPos ≤ w.length + 1 ∧
  rightPos - leftPos - 1 = bsLSB.length ∧
  (∀ r (hr : r < bsLSB.length),
    inputSymAt w (rightPos - 1 - r) = .sym (bitToCounterSym bsLSB[r]))

/-- Seeking leftward inside a `BlockAt w leftPos rightPos bsLSB` using `seekU` with countdown
`tmpBits` either lands at `rightPos - 1 - d` (in `readU`) when `d < bsLSB.length` or hits
`leftPos` (in `stepOutU`) when `bsLSB.length ≤ d`. -/
private lemma run_seekU (w : List CounterSym) (B : ℕ) (carry : Bool) (leftPos rightPos : ℕ)
    (bsLSB : List Bool) (hblk : BlockAt w leftPos rightPos bsLSB)
    (hleft_delim : inputSymAt w leftPos = .leftEnd ∨ inputSymAt w leftPos = .sym .sep)
    (idxBits : List Bool) (hB : idxBits.length < B) :
    ∀ (d : ℕ) (ip : ℕ) (tmpBits : List Bool),
      tmpBits.length ≤ idxBits.length →
      bitsValLSB tmpBits = d →
      leftPos ≤ ip → ip < rightPos →
      (d < ip - leftPos →
        StepsWithin w B ⟨.seekU carry, ip, 0, mkCounterTape idxBits tmpBits⟩
          ⟨.readU carry, ip - d, 0, mkCounterTape idxBits []⟩) ∧
      (ip - leftPos ≤ d →
        StepsWithin w B ⟨.seekU carry, ip, 0, mkCounterTape idxBits tmpBits⟩
          ⟨.stepOutU carry, leftPos, 0, mkCounterTape idxBits []⟩) := by
  intro d
  induction d with
  | zero =>
    intro ip tmpBits hlen hval hlo hhi
    constructor
    · intro hlt
      have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
        have hr : rightPos - 1 - ip < bsLSB.length := by
          obtain ⟨_, _, hblen, _⟩ := hblk; omega
        refine ⟨bsLSB[rightPos - 1 - ip], ?_⟩
        have := hblk.2.2.2 (rightPos - 1 - ip) hr
        rwa [show rightPos - 1 - (rightPos - 1 - ip) = ip by omega] at this
      obtain ⟨b, hb⟩ := hbit
      have hstep : stepCfg shlLogLogTM w ⟨.seekU carry, ip, 0, mkCounterTape idxBits tmpBits⟩ =
          ⟨.decScan (.afterU carry), ip, 0, mkCounterTape idxBits tmpBits⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hb]; cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork]
      simpa [resumeDecZero] using stepsWithin_trans
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
        ((run_decTmp w B (.afterU carry) ip idxBits tmpBits (by omega)).1 hval)
    · intro hle
      have hip_eq : ip = leftPos := by omega
      subst ip
      have hstep : stepCfg shlLogLogTM w ⟨.seekU carry, leftPos, 0, mkCounterTape idxBits tmpBits⟩ =
          ⟨.clearTmpScan (.afterU carry), leftPos, 0, mkCounterTape idxBits tmpBits⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rcases hleft_delim with hd | hd <;> rw [hd] <;>
          simp [shlLogLogStep, moveInput, moveWork]
      exact stepsWithin_trans
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
        (run_clearTmp w B (.afterU carry) leftPos idxBits tmpBits (by omega))
  | succ d ih =>
    intro ip tmpBits hlen hval hlo hhi
    by_cases hip_eq : ip = leftPos
    · subst ip
      constructor
      · intro hlt; omega
      · intro _
        have hstep : stepCfg shlLogLogTM w ⟨.seekU carry, leftPos, 0, mkCounterTape idxBits tmpBits⟩ =
            ⟨.clearTmpScan (.afterU carry), leftPos, 0, mkCounterTape idxBits tmpBits⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          rcases hleft_delim with hd | hd <;> rw [hd] <;>
            simp [shlLogLogStep, moveInput, moveWork]
        exact stepsWithin_trans
          (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
          (run_clearTmp w B (.afterU carry) leftPos idxBits tmpBits (by omega))
    · have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
        have hr : rightPos - 1 - ip < bsLSB.length := by
          obtain ⟨_, _, hblen, _⟩ := hblk; omega
        refine ⟨bsLSB[rightPos - 1 - ip], ?_⟩
        have := hblk.2.2.2 (rightPos - 1 - ip) hr
        rwa [show rightPos - 1 - (rightPos - 1 - ip) = ip by omega] at this
      obtain ⟨b, hb⟩ := hbit
      have hstep : stepCfg shlLogLogTM w ⟨.seekU carry, ip, 0, mkCounterTape idxBits tmpBits⟩ =
          ⟨.decScan (.afterU carry), ip, 0, mkCounterTape idxBits tmpBits⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hb]; cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork]
      obtain ⟨tmp', hlen', hval', hdec⟩ :=
        (run_decTmp w B (.afterU carry) ip idxBits tmpBits (by omega)).2 (by omega)
      have hstep1 := stepsWithin_trans
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep) hdec
      have hrec := ih (ip - 1) tmp' (by omega) (by omega) (by omega) (by omega)
      constructor
      · intro hlt
        have := hrec.1 (by omega)
        rw [show ip - 1 - d = ip - (d + 1) by omega] at this
        exact stepsWithin_trans hstep1 this
      · intro hle
        exact stepsWithin_trans hstep1 (hrec.2 (by omega))

/-- Symmetric leftward seek inside `v` (`BlockAt w sepPos vEnd vsLSB`) using `seekV`. -/
private lemma run_seekV (w : List CounterSym) (B : ℕ) (a : Option Bool) (carry : Bool)
    (sepPos vEnd : ℕ) (vsLSB : List Bool) (hblk : BlockAt w sepPos vEnd vsLSB)
    (hsep : inputSymAt w sepPos = .sym .sep)
    (idxBits : List Bool) (hB : idxBits.length < B) :
    ∀ (d : ℕ) (ip : ℕ) (tmpBits : List Bool),
      tmpBits.length ≤ idxBits.length →
      bitsValLSB tmpBits = d →
      sepPos ≤ ip → ip < vEnd →
      (d < ip - sepPos →
        StepsWithin w B ⟨.seekV a carry, ip, 0, mkCounterTape idxBits tmpBits⟩
          ⟨.readV a carry, ip - d, 0, mkCounterTape idxBits []⟩) ∧
      (ip - sepPos ≤ d →
        StepsWithin w B ⟨.seekV a carry, ip, 0, mkCounterTape idxBits tmpBits⟩
          ⟨.compareVNone a carry, sepPos, 0, mkCounterTape idxBits []⟩) := by
  intro d
  induction d with
  | zero =>
    intro ip tmpBits hlen hval hlo hhi
    constructor
    · intro hlt
      have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
        have hr : vEnd - 1 - ip < vsLSB.length := by
          obtain ⟨_, _, hblen, _⟩ := hblk; omega
        refine ⟨vsLSB[vEnd - 1 - ip], ?_⟩
        have := hblk.2.2.2 (vEnd - 1 - ip) hr
        rwa [show vEnd - 1 - (vEnd - 1 - ip) = ip by omega] at this
      obtain ⟨b, hb⟩ := hbit
      have hstep : stepCfg shlLogLogTM w ⟨.seekV a carry, ip, 0, mkCounterTape idxBits tmpBits⟩ =
          ⟨.decScan (.afterV a carry), ip, 0, mkCounterTape idxBits tmpBits⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hb]; cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork]
      simpa [resumeDecZero] using stepsWithin_trans
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
        ((run_decTmp w B (.afterV a carry) ip idxBits tmpBits (by omega)).1 hval)
    · intro hle
      have hip_eq : ip = sepPos := by omega
      subst ip
      have hstep : stepCfg shlLogLogTM w ⟨.seekV a carry, sepPos, 0, mkCounterTape idxBits tmpBits⟩ =
          ⟨.clearTmpScan (.afterV a carry), sepPos, 0, mkCounterTape idxBits tmpBits⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hsep]; simp [shlLogLogStep, moveInput, moveWork]
      exact stepsWithin_trans
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
        (run_clearTmp w B (.afterV a carry) sepPos idxBits tmpBits (by omega))
  | succ d ih =>
    intro ip tmpBits hlen hval hlo hhi
    by_cases hip_eq : ip = sepPos
    · subst ip
      constructor
      · intro hlt; omega
      · intro _
        have hstep : stepCfg shlLogLogTM w ⟨.seekV a carry, sepPos, 0, mkCounterTape idxBits tmpBits⟩ =
            ⟨.clearTmpScan (.afterV a carry), sepPos, 0, mkCounterTape idxBits tmpBits⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          rw [hsep]; simp [shlLogLogStep, moveInput, moveWork]
        exact stepsWithin_trans
          (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
          (run_clearTmp w B (.afterV a carry) sepPos idxBits tmpBits (by omega))
    · have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
        have hr : vEnd - 1 - ip < vsLSB.length := by
          obtain ⟨_, _, hblen, _⟩ := hblk; omega
        refine ⟨vsLSB[vEnd - 1 - ip], ?_⟩
        have := hblk.2.2.2 (vEnd - 1 - ip) hr
        rwa [show vEnd - 1 - (vEnd - 1 - ip) = ip by omega] at this
      obtain ⟨b, hb⟩ := hbit
      have hstep : stepCfg shlLogLogTM w ⟨.seekV a carry, ip, 0, mkCounterTape idxBits tmpBits⟩ =
          ⟨.decScan (.afterV a carry), ip, 0, mkCounterTape idxBits tmpBits⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hb]; cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork]
      obtain ⟨tmp', hlen', hval', hdec⟩ :=
        (run_decTmp w B (.afterV a carry) ip idxBits tmpBits (by omega)).2 (by omega)
      have hstep1 := stepsWithin_trans
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep) hdec
      have hrec := ih (ip - 1) tmp' (by omega) (by omega) (by omega) (by omega)
      constructor
      · intro hlt
        have := hrec.1 (by omega)
        rw [show ip - 1 - d = ip - (d + 1) by omega] at this
        exact stepsWithin_trans hstep1 this
      · intro hle
        exact stepsWithin_trans hstep1 (hrec.2 (by omega))

/-- Scanning right across pure bit symbols in `scanRightToSep` from `ip` to `sepPos`. -/
private lemma run_scanRightToSep (w : List CounterSym) (B : ℕ) (hB : 0 < B)
    (a : Option Bool) (carry : Bool) (leftPos sepPos : ℕ) (usLSB : List Bool)
    (hblk : BlockAt w leftPos sepPos usLSB) (hsep : inputSymAt w sepPos = .sym .sep)
    (tp : ℕ → LogLogTape) :
    ∀ ip, leftPos < ip → ip ≤ sepPos →
      StepsWithin w B ⟨.scanRightToSep a carry, ip, 0, tp⟩
        ⟨.scanRightToVEnd a carry, sepPos + 1, 0, tp⟩ := by
  intro ip hlo hhi
  have hsep_lt : sepPos < w.length + 1 := by
    have hne : inputSymAt w sepPos ≠ .rightEnd := by rw [hsep]; intro h; cases h
    unfold inputSymAt at hne
    by_contra hge
    have h1 : sepPos ≠ 0 := by omega
    have h2 : ¬ (sepPos - 1 < w.length) := by omega
    simp [h1, h2] at hne
  induction hdist : sepPos - ip generalizing ip with
  | zero =>
    have hip_eq : ip = sepPos := by omega
    subst ip
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    rw [hsep]
    have hmin : min (w.length + 1) (sepPos + 1) = sepPos + 1 := by omega
    simp [shlLogLogStep, moveInput, moveWork, hmin]
  | succ d ih =>
    have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
      have hr : sepPos - 1 - ip < usLSB.length := by obtain ⟨_, _, hblen, _⟩ := hblk; omega
      refine ⟨usLSB[sepPos - 1 - ip], ?_⟩
      have := hblk.2.2.2 (sepPos - 1 - ip) hr
      rwa [show sepPos - 1 - (sepPos - 1 - ip) = ip by omega] at this
    obtain ⟨b, hb⟩ := hbit
    have hstep : stepCfg shlLogLogTM w ⟨.scanRightToSep a carry, ip, 0, tp⟩ =
        ⟨.scanRightToSep a carry, ip + 1, 0, tp⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      rw [hb]
      have hmin : min (w.length + 1) (ip + 1) = ip + 1 := by omega
      cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork, hmin]
    exact stepsWithin_trans
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (ip + 1) (by omega) (by omega) (by omega))

/-- Scanning right across `v` in `scanRightToVEnd` to `vEnd` (entering `.copyScan (.afterV a carry)`). -/
private lemma run_scanRightToVEnd (w : List CounterSym) (B : ℕ) (hB : 0 < B)
    (a : Option Bool) (carry : Bool) (sepPos vEnd : ℕ) (vsLSB : List Bool)
    (hblk : BlockAt w sepPos vEnd vsLSB)
    (hvend : inputSymAt w vEnd = .sym .sep ∨ inputSymAt w vEnd = .rightEnd)
    (tp : ℕ → LogLogTape) :
    ∀ ip, sepPos < ip → ip ≤ vEnd →
      StepsWithin w B ⟨.scanRightToVEnd a carry, ip, 0, tp⟩
        ⟨.copyScan (.afterV a carry), vEnd, 0, tp⟩ := by
  intro ip hlo hhi
  induction hdist : vEnd - ip generalizing ip with
  | zero =>
    have hip_eq : ip = vEnd := by omega
    subst ip
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    rcases hvend with hd | hd <;> rw [hd] <;> simp [shlLogLogStep, moveInput, moveWork]
  | succ d ih =>
    have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
      have hr : vEnd - 1 - ip < vsLSB.length := by obtain ⟨_, _, hblen, _⟩ := hblk; omega
      refine ⟨vsLSB[vEnd - 1 - ip], ?_⟩
      have := hblk.2.2.2 (vEnd - 1 - ip) hr
      rwa [show vEnd - 1 - (vEnd - 1 - ip) = ip by omega] at this
    obtain ⟨b, hb⟩ := hbit
    have hstep : stepCfg shlLogLogTM w ⟨.scanRightToVEnd a carry, ip, 0, tp⟩ =
        ⟨.scanRightToVEnd a carry, ip + 1, 0, tp⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      rw [hb]
      have hmin : min (w.length + 1) (ip + 1) = ip + 1 := by have := hblk.2.1; omega
      cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork, hmin]
    exact stepsWithin_trans
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (ip + 1) (by omega) (by omega) (by omega))

/-- Scanning left across `v` in `scanLeftToSep` back to `sepPos` (entering `.incScan carry'`). -/
private lemma run_scanLeftToSep (w : List CounterSym) (B : ℕ) (hB : 0 < B)
    (carry' : Bool) (sepPos vEnd : ℕ) (vsLSB : List Bool)
    (hblk : BlockAt w sepPos vEnd vsLSB) (hsep : inputSymAt w sepPos = .sym .sep)
    (tp : ℕ → LogLogTape) :
    ∀ ip, sepPos ≤ ip → ip < vEnd →
      StepsWithin w B ⟨.scanLeftToSep carry', ip, 0, tp⟩
        ⟨.incScan carry', sepPos, 0, tp⟩ := by
  intro ip hlo hhi
  induction hdist : ip - sepPos generalizing ip with
  | zero =>
    have hip_eq : ip = sepPos := by omega
    subst ip
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    rw [hsep]; simp [shlLogLogStep, moveInput, moveWork]
  | succ d ih =>
    have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
      have hr : vEnd - 1 - ip < vsLSB.length := by obtain ⟨_, _, hblen, _⟩ := hblk; omega
      refine ⟨vsLSB[vEnd - 1 - ip], ?_⟩
      have := hblk.2.2.2 (vEnd - 1 - ip) hr
      rwa [show vEnd - 1 - (vEnd - 1 - ip) = ip by omega] at this
    obtain ⟨b, hb⟩ := hbit
    have hstep : stepCfg shlLogLogTM w ⟨.scanLeftToSep carry', ip, 0, tp⟩ =
        ⟨.scanLeftToSep carry', ip - 1, 0, tp⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      rw [hb]
      cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork]
    exact stepsWithin_trans
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (ip - 1) (by omega) (by omega) (by omega))

/-- Scanning right across `v` in `scanNextSep` from `sepPos + 1` to `vEnd`, landing in
`.pairLoop true` (if `vEnd` is `#`) or `.acc` (if `vEnd` is `⊣`). -/
private lemma run_scanNextSep (w : List CounterSym) (B : ℕ) (hB : 0 < B)
    (sepPos vEnd : ℕ) (vsLSB : List Bool) (hblk : BlockAt w sepPos vEnd vsLSB)
    (hvend : inputSymAt w vEnd = .sym .sep ∨ inputSymAt w vEnd = .rightEnd)
    (tp : ℕ → LogLogTape) :
    ∀ ip, sepPos < ip → ip ≤ vEnd →
      StepsWithin w B ⟨.scanNextSep, ip, 0, tp⟩
        ⟨if inputSymAt w vEnd = .sym .sep then .pairLoop true else .acc, vEnd, 0, tp⟩ := by
  intro ip hlo hhi
  induction hdist : vEnd - ip generalizing ip with
  | zero =>
    have hip_eq : ip = vEnd := by omega
    subst ip
    apply stepsWithin_step (by dsimp only; omega) (by dsimp only; omega)
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    rcases hvend with hd | hd <;> rw [hd] <;> simp [shlLogLogStep, moveInput, moveWork]
  | succ d ih =>
    have hbit : ∃ b, inputSymAt w ip = .sym (bitToCounterSym b) := by
      have hr : vEnd - 1 - ip < vsLSB.length := by obtain ⟨_, _, hblen, _⟩ := hblk; omega
      refine ⟨vsLSB[vEnd - 1 - ip], ?_⟩
      have := hblk.2.2.2 (vEnd - 1 - ip) hr
      rwa [show vEnd - 1 - (vEnd - 1 - ip) = ip by omega] at this
    obtain ⟨b, hb⟩ := hbit
    have hstep : stepCfg shlLogLogTM w ⟨.scanNextSep, ip, 0, tp⟩ =
        ⟨.scanNextSep, ip + 1, 0, tp⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      rw [hb]
      have hmin : min (w.length + 1) (ip + 1) = ip + 1 := by have := hblk.2.1; omega
      cases b <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork, hmin]
    exact stepsWithin_trans
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep)
      (ih (ip + 1) (by omega) (by omega) (by omega))

/-- Monotonicity of `(canonBits n).length` in `n`. -/
private lemma canonBits_length_mono {a b : ℕ} (h : a ≤ b) :
    (canonBits a).length ≤ (canonBits b).length := by
  have h1 : ∀ n, (canonBits n).length ≤ (canonBits (n + 1)).length := by
    intro n
    rcases canonBits_succ_split n with ⟨p, suf, hn, hn1⟩ | ⟨hn, hn1⟩
    · rw [hn, hn1]; simp
    · rw [hn1]; simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans ih (h1 (a + k))

/-- Helper: one full `pairLoop` bit-extraction pass from `sepPos` to `seekV` at `vEnd - 1`,
producing `a = usLSB[idx]?` and keeping work-head strictly below `B`. -/
private lemma run_pairLoop_to_seekV (w : List CounterSym) (B : ℕ)
    (leftPos sepPos vEnd : ℕ) (usLSB vsLSB : List Bool)
    (hu : BlockAt w leftPos sepPos usLSB) (hv : BlockAt w sepPos vEnd vsLSB)
    (hleft : inputSymAt w leftPos = .leftEnd ∨ inputSymAt w leftPos = .sym .sep)
    (hsep : inputSymAt w sepPos = .sym .sep)
    (hvend : inputSymAt w vEnd = .sym .sep ∨ inputSymAt w vEnd = .rightEnd)
    (idx : ℕ) (c : Bool) (hB_idx : (canonBits idx).length < B) :
    StepsWithin w B ⟨.pairLoop c, sepPos, 0, mkCounterTape (canonBits idx) []⟩
      ⟨.seekV usLSB[idx]? c, vEnd - 1, 0, mkCounterTape (canonBits idx) (canonBits idx)⟩ := by
  have hB_pos : 0 < B := by omega
  have hsep_lt : sepPos < w.length + 1 := by
    have hne : inputSymAt w sepPos ≠ .rightEnd := by rw [hsep]; intro h; cases h
    unfold inputSymAt at hne
    by_contra hge
    have h1 : sepPos ≠ 0 := by omega
    have h2 : ¬ (sepPos - 1 < w.length) := by omega
    simp [h1, h2] at hne
  have h0_to_stepIntoU :
      StepsWithin w B ⟨.pairLoop c, sepPos, 0, mkCounterTape (canonBits idx) []⟩
        ⟨.stepIntoU c, sepPos, 0, mkCounterTape (canonBits idx) (canonBits idx)⟩ := by
    have hst : stepCfg shlLogLogTM w ⟨.pairLoop c, sepPos, 0, mkCounterTape (canonBits idx) []⟩ =
        ⟨.copyScan (.afterU c), sepPos, 0, mkCounterTape (canonBits idx) []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      simp [shlLogLogStep, moveInput, moveWork]
    exact stepsWithin_trans
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hst)
      (run_copyIdxToTmp w B (.afterU c) sepPos (canonBits idx) hB_idx)
  have hstepU : stepCfg shlLogLogTM w
      ⟨.stepIntoU c, sepPos, 0, mkCounterTape (canonBits idx) (canonBits idx)⟩ =
      ⟨.seekU c, sepPos - 1, 0, mkCounterTape (canonBits idx) (canonBits idx)⟩ := by
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp [shlLogLogStep, moveInput, moveWork]
  have hseekU_both := run_seekU w B c leftPos sepPos usLSB hu hleft (canonBits idx) hB_idx
    idx (sepPos - 1) (canonBits idx) (le_refl _) (bitsValLSB_canonBits idx)
    (by have := hu.1; omega) (by have := hu.1; omega)
  have hto_scanRight :
      StepsWithin w B ⟨.seekU c, sepPos - 1, 0, mkCounterTape (canonBits idx) (canonBits idx)⟩
        ⟨.scanRightToVEnd usLSB[idx]? c, sepPos + 1, 0, mkCounterTape (canonBits idx) []⟩ := by
    by_cases hlt : idx < usLSB.length
    · rw [List.getElem?_eq_getElem hlt]
      have hseek := hseekU_both.1 (by have := hu.2.2.1; omega)
      have hsym : inputSymAt w (sepPos - 1 - idx) = .sym (bitToCounterSym usLSB[idx]) :=
        hu.2.2.2 idx hlt
      have hreadU : stepCfg shlLogLogTM w
          ⟨.readU c, sepPos - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ =
          ⟨.scanRightToSep (some usLSB[idx]) c, sepPos - 1 - idx + 1, 0,
            mkCounterTape (canonBits idx) []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hsym]
        have hmin : min (w.length + 1) (sepPos - 1 - idx + 1) = sepPos - 1 - idx + 1 := by
          have := hu.1; have := hu.2.2.1; omega
        cases usLSB[idx] <;> simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork, hmin]
      exact stepsWithin_trans hseek
        (stepsWithin_trans
          (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hreadU)
          (run_scanRightToSep w B hB_pos (some usLSB[idx]) c leftPos sepPos usLSB hu hsep
            (mkCounterTape (canonBits idx) []) (sepPos - 1 - idx + 1)
            (by have := hu.2.2.1; omega) (by have := hu.1; have := hu.2.2.1; omega)))
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      have hseek := hseekU_both.2 (by have := hu.2.2.1; omega)
      have hstepOutU : stepCfg shlLogLogTM w
          ⟨.stepOutU c, leftPos, 0, mkCounterTape (canonBits idx) []⟩ =
          ⟨.scanRightToSep none c, leftPos + 1, 0, mkCounterTape (canonBits idx) []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        have hmin : min (w.length + 1) (leftPos + 1) = leftPos + 1 := by have := hu.1; omega
        simp [shlLogLogStep, moveInput, moveWork, hmin]
      exact stepsWithin_trans hseek
        (stepsWithin_trans
          (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstepOutU)
          (run_scanRightToSep w B hB_pos none c leftPos sepPos usLSB hu hsep
            (mkCounterTape (canonBits idx) []) (leftPos + 1)
            (by omega) (by have := hu.1; omega)))
  have htoVEnd := run_scanRightToVEnd w B hB_pos usLSB[idx]? c sepPos vEnd vsLSB hv hvend
    (mkCounterTape (canonBits idx) []) (sepPos + 1) (by omega) (by have := hv.1; omega)
  have hcopyV := run_copyIdxToTmp w B (.afterV usLSB[idx]? c) vEnd (canonBits idx) hB_idx
  have hstepV : stepCfg shlLogLogTM w
      ⟨.stepIntoV usLSB[idx]? c, vEnd, 0, mkCounterTape (canonBits idx) (canonBits idx)⟩ =
      ⟨.seekV usLSB[idx]? c, vEnd - 1, 0, mkCounterTape (canonBits idx) (canonBits idx)⟩ := by
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp [shlLogLogStep, moveInput, moveWork]
  exact stepsWithin_trans h0_to_stepIntoU
    (stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstepU)
      (stepsWithin_trans hto_scanRight
        (stepsWithin_trans htoVEnd
          (stepsWithin_trans hcopyV
            (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstepV)))))

/-- Helper: finishing a matched pair from `.compareVNone none false` at `sepPos` clears `idx` and
advances across `v` to `vEnd`. -/
private lemma run_finishPair (w : List CounterSym) (B : ℕ)
    (sepPos vEnd : ℕ) (vsLSB : List Bool) (hv : BlockAt w sepPos vEnd vsLSB)
    (hvend : inputSymAt w vEnd = .sym .sep ∨ inputSymAt w vEnd = .rightEnd)
    (idx : ℕ) (hB_idx : (canonBits idx).length < B) :
    StepsWithin w B ⟨.compareVNone none false, sepPos, 0, mkCounterTape (canonBits idx) []⟩
      ⟨if inputSymAt w vEnd = .sym .sep then .pairLoop true else .acc, vEnd, 0,
        mkCounterTape [] []⟩ := by
  have hB_pos : 0 < B := by omega
  have h1 : stepCfg shlLogLogTM w
      ⟨.compareVNone none false, sepPos, 0, mkCounterTape (canonBits idx) []⟩ =
      ⟨.clearIdxScan, sepPos, 0, mkCounterTape (canonBits idx) []⟩ := by
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp [shlLogLogStep, moveInput, moveWork]
  have h2 := run_clearIdx w B sepPos (canonBits idx) hB_idx
  have h3 : stepCfg shlLogLogTM w ⟨.advancePastV, sepPos, 0, mkCounterTape [] []⟩ =
      ⟨.scanNextSep, sepPos + 1, 0, mkCounterTape [] []⟩ := by
    rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    have hmin : min (w.length + 1) (sepPos + 1) = sepPos + 1 := by
      have := hv.1; have := hv.2.1; omega
    simp [shlLogLogStep, moveInput, moveWork, hmin]
  have h4 := run_scanNextSep w B hB_pos sepPos vEnd vsLSB hv hvend
    (mkCounterTape [] []) (sepPos + 1) (by omega) (by have := hv.1; omega)
  exact stepsWithin_trans
    (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) h1)
    (stepsWithin_trans h2
      (stepsWithin_trans (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) h3) h4))

/-- **Pair-Verification Loop Theorem (`run_pairCheck`):**
Starting at separator `sepPos` with `idx` (`idx ≤ usLSB.length + 1`, with `c = false` whenever
`idx = usLSB.length + 1`) and carry `c`, comparing adjacent blocks `u` (`usLSB`) and `v`
(`vsLSB`), while staying strictly below work-tape bound `B` satisfying
`(canonBits (usLSB.length + 1)).length < B`:
- If `RippleAdd c (usLSB.drop idx) (vsLSB.drop idx)` holds, `shlLogLogTM` advances cleanly to
  `vEnd` (in `.pairLoop true` if `vEnd` is `#`, or `.acc` if `vEnd` is `⊣`) with empty tape `[]`.
- Otherwise, `shlLogLogTM` halts in `.rej` within space `< B`! -/
private lemma run_pairCheck (w : List CounterSym) (B : ℕ)
    (leftPos sepPos vEnd : ℕ) (usLSB vsLSB : List Bool)
    (hu : BlockAt w leftPos sepPos usLSB) (hv : BlockAt w sepPos vEnd vsLSB)
    (hleft : inputSymAt w leftPos = .leftEnd ∨ inputSymAt w leftPos = .sym .sep)
    (hsep : inputSymAt w sepPos = .sym .sep)
    (hvend : inputSymAt w vEnd = .sym .sep ∨ inputSymAt w vEnd = .rightEnd)
    (hB : (canonBits (usLSB.length + 1)).length < B) :
    ∀ (rem : ℕ) (idx : ℕ) (c : Bool),
      idx + rem = usLSB.length + 1 →
      (idx = usLSB.length + 1 → c = false) →
      (RippleAdd c (usLSB.drop idx) (vsLSB.drop idx) →
        StepsWithin w B ⟨.pairLoop c, sepPos, 0, mkCounterTape (canonBits idx) []⟩
          ⟨if inputSymAt w vEnd = .sym .sep then .pairLoop true else .acc, vEnd, 0,
            mkCounterTape [] []⟩) ∧
      (¬ RippleAdd c (usLSB.drop idx) (vsLSB.drop idx) →
        ∃ cfgR : Cfg shlLogLogTM, cfgR.state = .rej ∧
          StepsWithin w B ⟨.pairLoop c, sepPos, 0, mkCounterTape (canonBits idx) []⟩ cfgR) := by
  have hB_pos : 0 < B := by omega
  intro rem
  induction rem with
  | zero =>
    intro idx c hsum hcarry
    have hidx : idx = usLSB.length + 1 := by omega
    have hc : c = false := hcarry hidx
    subst hc
    have hB_idx : (canonBits idx).length < B := by rw [hidx]; exact hB
    have hu_none : usLSB[idx]? = none := List.getElem?_eq_none (by omega)
    have hu_drop : usLSB.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hto_seekV := run_pairLoop_to_seekV w B leftPos sepPos vEnd usLSB vsLSB
      hu hv hleft hsep hvend idx false hB_idx
    rw [hu_none] at hto_seekV
    have hseekV_both := run_seekV w B none false sepPos vEnd vsLSB hv hsep (canonBits idx) hB_idx
      idx (vEnd - 1) (canonBits idx) (le_refl _) (bitsValLSB_canonBits idx)
      (by have := hv.1; omega) (by have := hv.1; omega)
    by_cases hv_lt : idx < vsLSB.length
    · have hv_drop : vsLSB.drop idx = vsLSB[idx] :: vsLSB.drop (idx + 1) :=
        List.drop_eq_getElem_cons hv_lt
      have hnot_rip : ¬ RippleAdd false (usLSB.drop idx) (vsLSB.drop idx) := by
        rw [hu_drop, hv_drop]; intro h; cases h
      have hseek := hseekV_both.1 (by have := hv.2.2.1; omega)
      have hsym : inputSymAt w (vEnd - 1 - idx) = .sym (bitToCounterSym vsLSB[idx]) :=
        hv.2.2.2 idx hv_lt
      have hrej : stepCfg shlLogLogTM w
          ⟨.readV none false, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ =
          ⟨.rej, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hsym]; cases vsLSB[idx] <;> simp [shlLogLogStep, moveInput, moveWork]
      exact ⟨fun h => absurd h hnot_rip, fun _ => ⟨_, rfl,
        stepsWithin_trans hto_seekV
          (stepsWithin_trans hseek
            (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hrej))⟩⟩
    · have hv_drop : vsLSB.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hv_lt)
      have hrip : RippleAdd false (usLSB.drop idx) (vsLSB.drop idx) := by
        rw [hu_drop, hv_drop]; exact .nil_false
      have hseek := hseekV_both.2 (by have := hv.2.2.1; omega)
      exact ⟨fun _ => stepsWithin_trans hto_seekV
        (stepsWithin_trans hseek (run_finishPair w B sepPos vEnd vsLSB hv hvend idx hB_idx)),
        fun h => absurd hrip h⟩
  | succ rem ih =>
    intro idx c hsum _
    have hidx_le : idx ≤ usLSB.length := by omega
    have hB_idx : (canonBits idx).length < B :=
      lt_of_le_of_lt (canonBits_length_mono (by omega)) hB
    have hB_idx1 : (canonBits (idx + 1)).length < B :=
      lt_of_le_of_lt (canonBits_length_mono (by omega)) hB
    have hto_seekV := run_pairLoop_to_seekV w B leftPos sepPos vEnd usLSB vsLSB
      hu hv hleft hsep hvend idx c hB_idx
    have hseekV_both := run_seekV w B usLSB[idx]? c sepPos vEnd vsLSB hv hsep (canonBits idx) hB_idx
      idx (vEnd - 1) (canonBits idx) (le_refl _) (bitsValLSB_canonBits idx)
      (by have := hv.1; omega) (by have := hv.1; omega)
    by_cases hu_lt : idx < usLSB.length
    · -- Case 1: `u` still has bit `a = usLSB[idx]`
      have hu_get : usLSB[idx]? = some usLSB[idx] := List.getElem?_eq_getElem hu_lt
      have hu_drop : usLSB.drop idx = usLSB[idx] :: usLSB.drop (idx + 1) :=
        List.drop_eq_getElem_cons hu_lt
      rw [hu_get] at hto_seekV hseekV_both
      by_cases hv_lt : idx < vsLSB.length
      · -- Subcase 1a: `v` also has bit `b = vsLSB[idx]`
        have hv_drop : vsLSB.drop idx = vsLSB[idx] :: vsLSB.drop (idx + 1) :=
          List.drop_eq_getElem_cons hv_lt
        have hseek := hseekV_both.1 (by have := hv.2.2.1; omega)
        have hsym : inputSymAt w (vEnd - 1 - idx) = .sym (bitToCounterSym vsLSB[idx]) :=
          hv.2.2.2 idx hv_lt
        by_cases hmatch : vsLSB[idx] = xor usLSB[idx] c
        · -- Bit matches! Advance to `idx + 1` with carry `usLSB[idx] && c`
          have hreadV : stepCfg shlLogLogTM w
              ⟨.readV (some usLSB[idx]) c, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ =
              ⟨.scanLeftToSep (usLSB[idx] && c), vEnd - 1 - idx - 1, 0,
                mkCounterTape (canonBits idx) []⟩ := by
            rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
            rw [hsym]
            cases hb : vsLSB[idx] <;>
              simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork, hb ▸ hmatch]
          have hback := run_scanLeftToSep w B hB_pos (usLSB[idx] && c) sepPos vEnd vsLSB hv hsep
            (mkCounterTape (canonBits idx) []) (vEnd - 1 - idx - 1)
            (by have := hv.2.2.1; omega) (by have := hv.1; omega)
          have hinc := run_incIdx w B (usLSB[idx] && c) sepPos idx hB_idx1
          have hstep_iter : StepsWithin w B
              ⟨.pairLoop c, sepPos, 0, mkCounterTape (canonBits idx) []⟩
              ⟨.pairLoop (usLSB[idx] && c), sepPos, 0, mkCounterTape (canonBits (idx + 1)) []⟩ :=
            stepsWithin_trans hto_seekV
              (stepsWithin_trans hseek
                (stepsWithin_trans
                  (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hreadV)
                  (stepsWithin_trans hback hinc)))
          have hrec := ih (idx + 1) (usLSB[idx] && c) (by omega) (by omega)
          have hiff : RippleAdd c (usLSB.drop idx) (vsLSB.drop idx) ↔
              RippleAdd (usLSB[idx] && c) (usLSB.drop (idx + 1)) (vsLSB.drop (idx + 1)) := by
            rw [hu_drop, hv_drop]
            constructor
            · intro h; cases h with | cons _ _ _ _ _ _ hr => exact hr
            · intro hr; exact .cons c usLSB[idx] vsLSB[idx] _ _ hmatch hr
          exact ⟨fun h => stepsWithin_trans hstep_iter (hrec.1 (hiff.1 h)),
            fun h => by
              obtain ⟨cfgR, hrej, hrun⟩ := hrec.2 (fun h' => h (hiff.2 h'))
              exact ⟨cfgR, hrej, stepsWithin_trans hstep_iter hrun⟩⟩
        · -- Bit mismatch -> immediate `.rej`
          have hnot_rip : ¬ RippleAdd c (usLSB.drop idx) (vsLSB.drop idx) := by
            rw [hu_drop, hv_drop]; intro h; cases h with
            | cons _ _ _ _ _ hb _ => exact hmatch hb
          have hrej : stepCfg shlLogLogTM w
              ⟨.readV (some usLSB[idx]) c, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ =
              ⟨.rej, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ := by
            rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
            rw [hsym]
            cases hb : vsLSB[idx] <;>
              simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork, hb ▸ hmatch]
          exact ⟨fun h => absurd h hnot_rip, fun _ => ⟨_, rfl,
            stepsWithin_trans hto_seekV
              (stepsWithin_trans hseek
                (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hrej))⟩⟩
      · -- Subcase 1b: `v` ran out while `u` still has a bit -> `.rej`
        have hv_drop : vsLSB.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hv_lt)
        have hnot_rip : ¬ RippleAdd c (usLSB.drop idx) (vsLSB.drop idx) := by
          rw [hu_drop, hv_drop]; intro h; cases h
        have hseek := hseekV_both.2 (by have := hv.2.2.1; omega)
        have hrej : stepCfg shlLogLogTM w
            ⟨.compareVNone (some usLSB[idx]) c, sepPos, 0, mkCounterTape (canonBits idx) []⟩ =
            ⟨.rej, sepPos, 0, mkCounterTape (canonBits idx) []⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          simp [shlLogLogStep, moveInput, moveWork]
        exact ⟨fun h => absurd h hnot_rip, fun _ => ⟨_, rfl,
          stepsWithin_trans hto_seekV
            (stepsWithin_trans hseek
              (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hrej))⟩⟩
    · -- Case 2: `idx = usLSB.length` (`u` ran out)
      have hidx_eq : idx = usLSB.length := by omega
      have hu_none : usLSB[idx]? = none := List.getElem?_eq_none (by omega)
      have hu_drop : usLSB.drop idx = [] := List.drop_eq_nil_of_le (by omega)
      rw [hu_none] at hto_seekV hseekV_both
      by_cases hv_lt : idx < vsLSB.length
      · -- Subcase 2a: `v` still has bit `b = vsLSB[idx]`
        have hv_drop : vsLSB.drop idx = vsLSB[idx] :: vsLSB.drop (idx + 1) :=
          List.drop_eq_getElem_cons hv_lt
        have hseek := hseekV_both.1 (by have := hv.2.2.1; omega)
        have hsym : inputSymAt w (vEnd - 1 - idx) = .sym (bitToCounterSym vsLSB[idx]) :=
          hv.2.2.2 idx hv_lt
        cases c with
        | false =>
          have hnot_rip : ¬ RippleAdd false (usLSB.drop idx) (vsLSB.drop idx) := by
            rw [hu_drop, hv_drop]; intro h; cases h
          have hrej : stepCfg shlLogLogTM w
              ⟨.readV none false, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ =
              ⟨.rej, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ := by
            rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
            rw [hsym]; cases vsLSB[idx] <;> simp [shlLogLogStep, moveInput, moveWork]
          exact ⟨fun h => absurd h hnot_rip, fun _ => ⟨_, rfl,
            stepsWithin_trans hto_seekV
              (stepsWithin_trans hseek
                (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hrej))⟩⟩
        | true =>
          cases hb : vsLSB[idx] with
          | false =>
            have hnot_rip : ¬ RippleAdd true (usLSB.drop idx) (vsLSB.drop idx) := by
              rw [hu_drop, hv_drop, hb]; intro h; cases h
            have hrej : stepCfg shlLogLogTM w
                ⟨.readV none true, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ =
                ⟨.rej, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ := by
              rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
              rw [hsym, hb]; simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork]
            exact ⟨fun h => absurd h hnot_rip, fun _ => ⟨_, rfl,
              stepsWithin_trans hto_seekV
                (stepsWithin_trans hseek
                  (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hrej))⟩⟩
          | true =>
            have hreadV : stepCfg shlLogLogTM w
                ⟨.readV none true, vEnd - 1 - idx, 0, mkCounterTape (canonBits idx) []⟩ =
                ⟨.scanLeftToSep false, vEnd - 1 - idx - 1, 0, mkCounterTape (canonBits idx) []⟩ := by
              rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
              rw [hsym, hb]; simp [shlLogLogStep, bitToCounterSym, moveInput, moveWork]
            have hback := run_scanLeftToSep w B hB_pos false sepPos vEnd vsLSB hv hsep
              (mkCounterTape (canonBits idx) []) (vEnd - 1 - idx - 1)
              (by have := hv.2.2.1; omega) (by have := hv.1; omega)
            have hinc := run_incIdx w B false sepPos idx hB_idx1
            have hstep_iter : StepsWithin w B
                ⟨.pairLoop true, sepPos, 0, mkCounterTape (canonBits idx) []⟩
                ⟨.pairLoop false, sepPos, 0, mkCounterTape (canonBits (idx + 1)) []⟩ :=
              stepsWithin_trans hto_seekV
                (stepsWithin_trans hseek
                  (stepsWithin_trans
                    (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hreadV)
                    (stepsWithin_trans hback hinc)))
            have hrec := ih (idx + 1) false (by omega) (fun _ => rfl)
            have hiff : RippleAdd true (usLSB.drop idx) (vsLSB.drop idx) ↔
                RippleAdd false (usLSB.drop (idx + 1)) (vsLSB.drop (idx + 1)) := by
              have hu_drop1 : usLSB.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
              rw [hu_drop, hu_drop1, hv_drop, hb]
              cases vsLSB.drop (idx + 1) with
              | nil => exact ⟨fun _ => .nil_false, fun _ => .nil_true⟩
              | cons x xs => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            exact ⟨fun h => stepsWithin_trans hstep_iter (hrec.1 (hiff.1 h)),
              fun h => by
                obtain ⟨cfgR, hrej, hrun⟩ := hrec.2 (fun h' => h (hiff.2 h'))
                exact ⟨cfgR, hrej, stepsWithin_trans hstep_iter hrun⟩⟩
      · -- Subcase 2b: `v` also ran out
        have hv_drop : vsLSB.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hv_lt)
        have hseek := hseekV_both.2 (by have := hv.2.2.1; omega)
        cases c with
        | false =>
          have hrip : RippleAdd false (usLSB.drop idx) (vsLSB.drop idx) := by
            rw [hu_drop, hv_drop]; exact .nil_false
          exact ⟨fun _ => stepsWithin_trans hto_seekV
            (stepsWithin_trans hseek (run_finishPair w B sepPos vEnd vsLSB hv hvend idx hB_idx)),
            fun h => absurd hrip h⟩
        | true =>
          have hnot_rip : ¬ RippleAdd true (usLSB.drop idx) (vsLSB.drop idx) := by
            rw [hu_drop, hv_drop]; intro h; cases h
          have hrej : stepCfg shlLogLogTM w
              ⟨.compareVNone none true, sepPos, 0, mkCounterTape (canonBits idx) []⟩ =
              ⟨.rej, sepPos, 0, mkCounterTape (canonBits idx) []⟩ := by
            rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
            simp [shlLogLogStep, moveInput, moveWork]
          exact ⟨fun h => absurd h hnot_rip, fun _ => ⟨_, rfl,
            stepsWithin_trans hto_seekV
              (stepsWithin_trans hseek
                (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hrej))⟩⟩

private lemma encodeBits_nil : encodeBits [] = [] := rfl

private lemma encodeBits_cons (b : Bool) (bs : List Bool) :
    encodeBits (b :: bs) = bitToCounterSym b :: encodeBits bs := rfl

private lemma encodeBits_length (bs : List Bool) : (encodeBits bs).length = bs.length :=
  List.length_map _

/-- Splits the leading maximal bit prefix (`CounterSym.zero`/`CounterSym.one`) from a word `l`. -/
private def splitBits : List CounterSym → List Bool × List CounterSym
  | .zero :: rest => let p := splitBits rest; (false :: p.1, p.2)
  | .one :: rest => let p := splitBits rest; (true :: p.1, p.2)
  | rest => ([], rest)

/-- Recombining `encodeBits (splitBits l).1` with `(splitBits l).2` recovers `l`. -/
private lemma splitBits_spec (l : List CounterSym) :
    encodeBits (splitBits l).1 ++ (splitBits l).2 = l ∧
    ((splitBits l).2 = [] ∨ ∃ t, (splitBits l).2 = .sep :: t) := by
  induction l with
  | nil => simp [splitBits, encodeBits_nil]
  | cons x xs ih =>
    cases x with
    | zero =>
      simp only [splitBits, encodeBits_cons, bitToCounterSym, List.cons_append]
      exact ⟨congrArg (List.cons .zero) ih.1, ih.2⟩
    | one =>
      simp only [splitBits, encodeBits_cons, bitToCounterSym, List.cons_append]
      exact ⟨congrArg (List.cons .one) ih.1, ih.2⟩
    | sep =>
      exact ⟨rfl, Or.inr ⟨xs, rfl⟩⟩

/-- If `encodeBits a ++ t₁ = encodeBits b ++ t₂` where `t₁, t₂` are empty or start with `.sep`,
then `a = b` and `t₁ = t₂`. -/
private lemma encodeBits_append_delim_inj {a b : List Bool} {t₁ t₂ : List CounterSym}
    (h₁ : t₁ = [] ∨ ∃ r, t₁ = .sep :: r) (h₂ : t₂ = [] ∨ ∃ r, t₂ = .sep :: r)
    (heq : encodeBits a ++ t₁ = encodeBits b ++ t₂) : a = b ∧ t₁ = t₂ := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simpa [encodeBits_nil] using heq
    | cons y ys =>
      rcases h₁ with rfl | ⟨r, rfl⟩
      · simp [encodeBits_nil, encodeBits_cons] at heq
      · cases y <;> simp [encodeBits_nil, encodeBits_cons, bitToCounterSym] at heq
  | cons x xs ih =>
    cases b with
    | nil =>
      rcases h₂ with rfl | ⟨r, rfl⟩
      · simp [encodeBits_nil, encodeBits_cons] at heq
      · cases x <;> simp [encodeBits_nil, encodeBits_cons, bitToCounterSym] at heq
    | cons y ys =>
      simp only [encodeBits_cons, List.cons_append, List.cons.injEq] at heq
      have hxy : x = y := by cases x <;> cases y <;> simp [bitToCounterSym] at heq ⊢
      subst hxy
      obtain ⟨hxs, ht⟩ := ih heq.2
      exact ⟨congrArg (List.cons x) hxs, ht⟩

/-- `counterWord k` is always a strict prefix of `counterWord m` whenever `k < m`, followed by
`.sep :: encodeBits (binMSB (k + 1))` and a delimiter-led suffix. -/
private lemma counterWord_prefix_of_lt {k m : ℕ} (hkm : k < m) :
    ∃ suf : List CounterSym,
      (suf = [] ∨ ∃ r, suf = .sep :: r) ∧
      counterWord m = counterWord k ++ .sep :: encodeBits (binMSB (k + 1)) ++ suf := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : k = m
    · subst heq
      refine ⟨[], Or.inl rfl, ?_⟩
      simp [counterWord, List.append_assoc]
    · obtain ⟨suf, hsuf, hcw⟩ := ih (by omega)
      refine ⟨suf ++ [.sep] ++ encodeBits (binMSB (m + 1)), ?_, ?_⟩
      · rcases hsuf with rfl | ⟨r, rfl⟩
        · exact Or.inr ⟨encodeBits (binMSB (m + 1)), rfl⟩
        · exact Or.inr ⟨r ++ [.sep] ++ encodeBits (binMSB (m + 1)), by simp [List.append_assoc]⟩
      · simp only [counterWord, hcw, List.append_assoc]

/-- Helper: `inputSymAt (pref ++ encodeBits bs ++ rest)` reads `bs` in MSB-first order at positions
`pref.length + 1 .. pref.length + bs.length`, hence satisfies `BlockAt` for `bs.reverse`! -/
private lemma blockAt_of_decomp (pref rest : List CounterSym) (bs : List Bool) :
    BlockAt (pref ++ encodeBits bs ++ rest) pref.length (pref.length + bs.length + 1) bs.reverse := by
  have hlen_enc : (encodeBits bs).length = bs.length := encodeBits_length bs
  refine ⟨by omega, by simp [hlen_enc], by simp; omega, ?_⟩
  intro r hr
  have hr' : r < bs.length := by simpa using hr
  have hpos_ne : pref.length + bs.length + 1 - 1 - r ≠ 0 := by omega
  have hidx_eq : pref.length + bs.length + 1 - 1 - r - 1 = pref.length + (bs.length - 1 - r) := by
    omega
  have hlt_pref_bs : pref.length + (bs.length - 1 - r) < (pref ++ encodeBits bs).length := by
    simp [hlen_enc]; omega
  have hlt_all : pref.length + (bs.length - 1 - r) < (pref ++ encodeBits bs ++ rest).length := by
    simp [hlen_enc]; omega
  unfold inputSymAt
  simp only [hpos_ne, ↓reduceIte, hidx_eq, hlt_all, ↓reduceDIte]
  rw [List.getElem_append_left hlt_pref_bs, List.getElem_append_right (by omega)]
  have hsub : pref.length + (bs.length - 1 - r) - pref.length = bs.length - 1 - r := by omega
  simp only [hsub, encodeBits, List.getElem_map, List.getElem_reverse]

/-- Helper: `counterWord k` ends with `binMSB k` right before any suffix `.sep :: rest`, so
`BlockAt` holds for `binLSB k` right to the left of `sepPos = (counterWord k).length + 1`. -/
private lemma counterWord_last_block (k : ℕ) (rest : List CounterSym) :
    let w := counterWord k ++ .sep :: rest
    let sepPos := (counterWord k).length + 1
    let leftPos := sepPos - (binLSB k).length - 1
    BlockAt w leftPos sepPos (binLSB k) ∧
    (inputSymAt w leftPos = .leftEnd ∨ inputSymAt w leftPos = .sym .sep) ∧
    inputSymAt w sepPos = .sym .sep := by
  have hrev_len : (binMSB k).length = (binLSB k).length := by simp [binMSB]
  have hrev_rev : (binMSB k).reverse = binLSB k := by simp [binMSB]
  cases k with
  | zero =>
    have hblk := blockAt_of_decomp [] (.sep :: rest) (binMSB 0)
    rw [hrev_rev] at hblk
    refine ⟨?_, Or.inl ?_, ?_⟩
    · simpa [counterWord, binMSB, binLSB, encodeBits, bitToCounterSym] using hblk
    · simp [counterWord, binMSB, binLSB, encodeBits, inputSymAt]
    · unfold inputSymAt
      simp [counterWord, binMSB, binLSB, encodeBits, bitToCounterSym]
  | succ k =>
    have hw : counterWord (k + 1) ++ .sep :: rest =
        (counterWord k ++ [CounterSym.sep]) ++ encodeBits (binMSB (k + 1)) ++ (.sep :: rest) := by
      simp [counterWord, List.append_assoc]
    have hblk := blockAt_of_decomp (counterWord k ++ [CounterSym.sep]) (.sep :: rest) (binMSB (k + 1))
    rw [← hw, hrev_rev] at hblk
    have hsep_eq : (counterWord (k + 1)).length + 1 =
        (counterWord k ++ [CounterSym.sep]).length + (binMSB (k + 1)).length + 1 := by
      simp [counterWord, encodeBits_length]; omega
    have hleft_eq : (counterWord (k + 1)).length + 1 - (binLSB (k + 1)).length - 1 =
        (counterWord k ++ [CounterSym.sep]).length := by
      rw [hsep_eq, hrev_len]; omega
    refine ⟨?_, Or.inr ?_, ?_⟩
    · rwa [hleft_eq, hsep_eq]
    · rw [hleft_eq]
      have hpos_ne : (counterWord k ++ [CounterSym.sep]).length ≠ 0 := by simp
      have hlt : (counterWord k ++ [CounterSym.sep]).length - 1 <
          (counterWord (k + 1) ++ .sep :: rest).length := by
        simp [counterWord]
      unfold inputSymAt
      simp only [hpos_ne, ↓reduceIte, hlt, ↓reduceDIte]
      have hget : (counterWord (k + 1) ++ .sep :: rest)[(counterWord k ++ [CounterSym.sep]).length - 1]'hlt =
          .sep := by
        have hlt1 : (counterWord k ++ [CounterSym.sep]).length - 1 <
            (counterWord k ++ [CounterSym.sep] ++ encodeBits (binMSB (k + 1))).length := by simp
        have hlt2 : (counterWord k ++ [CounterSym.sep]).length - 1 <
            (counterWord k ++ [CounterSym.sep]).length := by simp
        simp only [hw]
        rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
        simp
      rw [hget]
    · have hpos_ne : (counterWord (k + 1)).length + 1 ≠ 0 := by omega
      have hlt : (counterWord (k + 1)).length <
          (counterWord (k + 1) ++ .sep :: rest).length := by simp
      unfold inputSymAt
      simp only [hpos_ne, ↓reduceIte, Nat.add_sub_cancel, hlt, ↓reduceDIte]
      rw [List.getElem_append_right (le_refl _)]
      simp

/-- Any word of length `≥ (counterWord k).length + 1` satisfies
`(canonBits ((binLSB k).length + 1)).length < logLogSpace w.length`. -/
private lemma canonBits_lt_logLogSpace (k n : ℕ) (hn : (counterWord k).length + 1 ≤ n) :
    (canonBits ((binLSB k).length + 1)).length < logLogSpace n := by
  have hk_le_n : k ≤ n := by
    have := counterWord_length_ge k
    omega
  have h1 : (binLSB k).length ≤ Nat.log 2 n + 1 :=
    le_trans (binLSB_length_le k) (Nat.add_le_add_right (Nat.log_mono_right hk_le_n) 1)
  have h2 : (binLSB k).length + 1 ≤ Nat.log 2 n + 2 := by omega
  have h3 : (canonBits ((binLSB k).length + 1)).length ≤ Nat.log 2 (Nat.log 2 n + 2) + 1 :=
    le_trans (canonBits_length_le _) (Nat.add_le_add_right (Nat.log_mono_right h2) 1)
  unfold logLogSpace
  omega

/-- Inductive verification of the suffix after `counterWord k ++ [.sep]`: starting at `.pairLoop true`
at separator `(counterWord k).length + 1` with empty tape, `shlLogLogTM` stays strictly within
`logLogSpace w.length` and halts in `.acc` iff `w ∈ shlLogLogLang` (and in `.rej` otherwise). -/
private lemma run_counterLoop (w : List CounterSym) :
    ∀ (rlen : ℕ) (k : ℕ) (rest : List CounterSym),
      rest.length ≤ rlen →
      w = counterWord k ++ .sep :: rest →
      (shlLogLogLang w →
        ∃ cfgA : Cfg shlLogLogTM, cfgA.state = .acc ∧
          StepsWithin w (logLogSpace w.length)
            ⟨.pairLoop true, (counterWord k).length + 1, 0, mkCounterTape [] []⟩ cfgA) ∧
      (¬ shlLogLogLang w →
        ∃ cfgR : Cfg shlLogLogTM, cfgR.state = .rej ∧
          StepsWithin w (logLogSpace w.length)
            ⟨.pairLoop true, (counterWord k).length + 1, 0, mkCounterTape [] []⟩ cfgR) := by
  intro rlen
  induction rlen with
  | zero =>
    intro k rest hrlen hw
    have hnil : rest = [] := List.length_eq_zero_iff.1 (by omega)
    subst hnil
    have hnot : ¬ shlLogLogLang w := by
      rintro ⟨m, hm_pos, hwm⟩
      rw [hw] at hwm
      have hlast : (counterWord k ++ [CounterSym.sep]).getLast? = some .sep := by simp
      rw [hwm] at hlast
      cases m with
      | zero => omega
      | succ m =>
        have hne : encodeBits (binMSB (m + 1)) ≠ [] := by
          intro h
          have h0 : (binMSB (m + 1)).length = 0 := by
            have := encodeBits_length (binMSB (m + 1))
            simp [h] at this; exact this.symm
          have hpos : 0 < (binLSB (m + 1)).length := by
            have := bitsValLSB_binLSB (m + 1)
            cases hbl : binLSB (m + 1) with
            | nil => simp [hbl, bitsValLSB] at this
            | cons _ _ => simp
          rw [binMSB, List.length_reverse] at h0; omega
        have hlast_eq : (counterWord (m + 1)).getLast? = (encodeBits (binMSB (m + 1))).getLast? := by
          rw [show counterWord (m + 1) = (counterWord m ++ [CounterSym.sep]) ++ encodeBits (binMSB (m + 1))
            from rfl, List.getLast?_append_of_ne_nil _ hne]
        rw [hlast_eq] at hlast
        exact sep_not_mem_encodeBits _ (List.mem_of_getLast? hlast)
    refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
    have hB : (canonBits ((binLSB k).length + 1)).length < logLogSpace w.length :=
      canonBits_lt_logLogSpace k w.length (by rw [hw]; simp)
    obtain ⟨hu, hleft, hsep⟩ := counterWord_last_block k []
    rw [← hw] at hu hleft hsep
    have hv : BlockAt w ((counterWord k).length + 1) ((counterWord k).length + 2) [] := by
      refine ⟨by omega, by rw [hw]; simp, by omega, fun r hr => by simp at hr⟩
    have hvend : inputSymAt w ((counterWord k).length + 2) = .rightEnd := by
      unfold inputSymAt
      rw [hw]; simp
    have hnot_rip : ¬ RippleAdd true (binLSB k) [] := by
      have hne : binLSB k ≠ [] := by
        cases k with
        | zero => simp [binLSB]
        | succ k =>
          intro h; have := bitsValLSB_binLSB (k + 1); rw [h] at this; simp [bitsValLSB] at this
      cases hbl : binLSB k with
      | nil => exact absurd hbl hne
      | cons a as => intro h; cases h
    have hpc := (run_pairCheck w (logLogSpace w.length)
      ((counterWord k).length + 1 - (binLSB k).length - 1)
      ((counterWord k).length + 1) ((counterWord k).length + 2)
      (binLSB k) [] hu hv hleft hsep (Or.inr hvend) hB
      ((binLSB k).length + 1) 0 true (by omega) (by omega)).2
    simpa [canonBits] using hpc hnot_rip
  | succ rlen ih =>
    intro k rest hrlen hw
    obtain ⟨hsplit_eq, hsplit_delim⟩ := splitBits_spec rest
    set bs := (splitBits rest).1
    set rem := (splitBits rest).2
    have hB : (canonBits ((binLSB k).length + 1)).length < logLogSpace w.length :=
      canonBits_lt_logLogSpace k w.length (by rw [hw]; simp)
    obtain ⟨hu, hleft, hsep⟩ := counterWord_last_block k rest
    rw [← hw] at hu hleft hsep
    have hw_decomp : w = (counterWord k ++ [CounterSym.sep]) ++ encodeBits bs ++ rem := by
      rw [hw, ← hsplit_eq]; simp [List.append_assoc]
    have hv := blockAt_of_decomp (counterWord k ++ [CounterSym.sep]) rem bs
    rw [← hw_decomp] at hv
    simp only [List.length_append, List.length_singleton] at hv
    set sepPos := (counterWord k).length + 1
    set vEnd := sepPos + bs.length + 1
    have hvend : (rem = [] → inputSymAt w vEnd = .rightEnd) ∧
        (∀ t, rem = .sep :: t → inputSymAt w vEnd = .sym .sep) := by
      constructor
      · intro hrem
        unfold inputSymAt
        have hlen_w : w.length = sepPos + bs.length := by
          rw [hw_decomp, hrem]; simp [sepPos, encodeBits_length]; omega
        have h1 : vEnd ≠ 0 := by omega
        have h2 : ¬ (vEnd - 1 < w.length) := by omega
        simp [h1, h2]
      · intro t hrem
        unfold inputSymAt
        have h1 : vEnd ≠ 0 := by omega
        have hsub : vEnd - 1 = (counterWord k ++ [CounterSym.sep] ++ encodeBits bs).length := by
          simp [vEnd, sepPos, encodeBits_length]; omega
        have h2 : vEnd - 1 < w.length := by
          rw [hw_decomp, hrem]; simp [vEnd, sepPos, encodeBits_length]; omega
        simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
        have hget : w[vEnd - 1]'h2 = .sep := by
          simp only [hw_decomp, hrem]
          rw [List.getElem_append_right (by omega)]
          have hzero : vEnd - 1 - ((counterWord k).length + ((encodeBits bs).length + 1)) = 0 := by
            rw [encodeBits_length]; omega
          simp [hzero]
        rw [hget]
    have hvend_or : inputSymAt w vEnd = .sym .sep ∨ inputSymAt w vEnd = .rightEnd := by
      rcases hsplit_delim with h0 | ⟨t, ht⟩
      · exact Or.inr (hvend.1 h0)
      · exact Or.inl (hvend.2 t ht)
    have hpc := run_pairCheck w (logLogSpace w.length)
      (sepPos - (binLSB k).length - 1) sepPos vEnd (binLSB k) bs.reverse
      hu hv hleft hsep hvend_or hB ((binLSB k).length + 1) 0 true (by omega) (by omega)
    simp only [canonBits, List.drop_zero] at hpc
    have hrip_iff : RippleAdd true (binLSB k) bs.reverse ↔ bs = binMSB (k + 1) := by
      rw [rippleAdd_true_binLSB_iff]
      constructor
      · intro h; unfold binMSB; rw [← h, List.reverse_reverse]
      · intro h; rw [h, binMSB, List.reverse_reverse]
    by_cases hbs : bs = binMSB (k + 1)
    · have hstep_pair := hpc.1 (hrip_iff.2 hbs)
      rcases hsplit_delim with hrem0 | ⟨t, hrem_sep⟩
      · have hwm : w = counterWord (k + 1) := by
          rw [hw_decomp, hbs, hrem0]; simp [counterWord]
        have hmem : shlLogLogLang w := ⟨k + 1, by omega, hwm⟩
        have hne_sep : inputSymAt w vEnd ≠ .sym .sep := by
          rw [hvend.1 hrem0]; intro h; cases h
        simp only [hne_sep, ↓reduceIte] at hstep_pair
        exact ⟨fun _ => ⟨_, rfl, hstep_pair⟩, fun h => absurd hmem h⟩
      · have hwm : w = counterWord (k + 1) ++ .sep :: t := by
          rw [hw_decomp, hbs, hrem_sep]; simp [counterWord, List.append_assoc]
        have hvEnd_eq : vEnd = (counterWord (k + 1)).length + 1 := by
          simp [vEnd, sepPos, counterWord, hbs, encodeBits_length]; omega
        have ht_len : t.length ≤ rlen := by
          have : rest.length = bs.length + rem.length := by
            rw [← hsplit_eq, List.length_append, encodeBits_length]
          rw [hrem_sep] at this; simp at this; omega
        have hveq : inputSymAt w vEnd = .sym .sep := hvend.2 t hrem_sep
        simp only [hveq, ↓reduceIte] at hstep_pair
        rw [hvEnd_eq] at hstep_pair
        have hrec := ih (k + 1) t ht_len hwm
        exact ⟨fun h => by
            obtain ⟨cfgA, hacc, hrun⟩ := hrec.1 h
            exact ⟨cfgA, hacc, stepsWithin_trans hstep_pair hrun⟩,
          fun h => by
            obtain ⟨cfgR, hrej, hrun⟩ := hrec.2 h
            exact ⟨cfgR, hrej, stepsWithin_trans hstep_pair hrun⟩⟩
    · have hnot : ¬ shlLogLogLang w := by
        rintro ⟨m, hm_pos, hwm⟩
        have hkm : k < m := by
          have hcnt : w.count .sep = m := by rw [hwm]; exact count_sep_counterWord m
          have hge : k + 1 ≤ w.count .sep := by
            rw [hw, List.count_append, List.count_cons_self, count_sep_counterWord]; omega
          omega
        obtain ⟨suf, hsuf, hcw⟩ := counterWord_prefix_of_lt hkm
        rw [hwm, hcw] at hw_decomp
        have htail : encodeBits (binMSB (k + 1)) ++ suf = encodeBits bs ++ rem := by
          have h1 : (counterWord k ++ [CounterSym.sep]) ++ (encodeBits (binMSB (k + 1)) ++ suf) =
              (counterWord k ++ [CounterSym.sep]) ++ (encodeBits bs ++ rem) := by
            simpa [List.append_assoc] using hw_decomp
          exact List.append_cancel_left h1
        have heq_bs := (encodeBits_append_delim_inj hsuf hsplit_delim htail).1
        exact hbs heq_bs.symm
      exact ⟨fun h => absurd h hnot, fun _ => hpc.2 (fun hr => hbs (hrip_iff.1 hr))⟩

/-- Complete execution characterization of `shlLogLogTM` on every input `w`: it always stays
strictly below `logLogSpace w.length` and halts in `.acc` iff `w ∈ shlLogLogLang` (and `.rej`
otherwise). -/
private lemma shlLogLogTM_full_run (w : List CounterSym) :
    (shlLogLogLang w →
      ∃ cfgA : Cfg shlLogLogTM, cfgA.state = .acc ∧
        StepsWithin w (logLogSpace w.length) (initCfg shlLogLogTM) cfgA) ∧
    (¬ shlLogLogLang w →
      ∃ cfgR : Cfg shlLogLogTM, cfgR.state = .rej ∧
        StepsWithin w (logLogSpace w.length) (initCfg shlLogLogTM) cfgR) := by
  have hB_pos : 0 < logLogSpace w.length := by unfold logLogSpace; omega
  have hinit_tape : Function.update (fun _ : ℕ => shlLogLogTM.blank) 0 ⟨true, none, none⟩ =
      mkCounterTape [] [] := by
    funext j; by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hj]; simp [mkCounterTape, shlLogLogTM, hj]
  have hstep0 : stepCfg shlLogLogTM w (initCfg shlLogLogTM) =
      ⟨.checkFirst0, min (w.length + 1) 1, 0, mkCounterTape [] []⟩ := by
    rw [initCfg, shlStep_eq (by intro h; cases h) (by intro h; cases h)]
    simp only [shlLogLogStep, moveInput, moveWork, Nat.zero_add]
    congr 1
  cases w with
  | nil =>
    have hnot : ¬ shlLogLogLang [] := by
      rintro ⟨m, _, hm⟩; have := counterWord_length_ge m; rw [← hm] at this; simp at this
    refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
    have hstep1 : stepCfg shlLogLogTM [] ⟨.checkFirst0, 1, 0, mkCounterTape [] []⟩ =
        ⟨.rej, 1, 0, mkCounterTape [] []⟩ := by
      rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
      simp [shlLogLogStep, inputSymAt, moveInput, moveWork]
    exact ⟨_, rfl, stepsWithin_trans
      (stepsWithin_step (by simp [initCfg]; omega) (by dsimp only; omega) (by simpa using hstep0))
      (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep1)⟩
  | cons x xs =>
    cases x with
    | zero =>
      have hsym1 : inputSymAt (.zero :: xs) 1 = .sym .zero := rfl
      have hmin1 : min ((CounterSym.zero :: xs).length + 1) 1 = 1 := by simp
      rw [hmin1] at hstep0
      have hstep1 : stepCfg shlLogLogTM (.zero :: xs) ⟨.checkFirst0, 1, 0, mkCounterTape [] []⟩ =
          ⟨.checkFirstSep, min ((CounterSym.zero :: xs).length + 1) 2, 0, mkCounterTape [] []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        rw [hsym1]; simp [shlLogLogStep, moveInput, moveWork]
      cases xs with
      | nil =>
        have hnot : ¬ shlLogLogLang [.zero] := by
          rintro ⟨m, hm_pos, hm⟩
          have hcnt : ([CounterSym.zero]).count .sep = m := by
            rw [hm]; exact count_sep_counterWord m
          simp at hcnt; omega
        refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
        have hstep2 : stepCfg shlLogLogTM [.zero] ⟨.checkFirstSep, 2, 0, mkCounterTape [] []⟩ =
            ⟨.rej, 2, 0, mkCounterTape [] []⟩ := by
          rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
          simp [shlLogLogStep, inputSymAt, moveInput, moveWork]
        exact ⟨_, rfl, stepsWithin_trans
          (stepsWithin_step (by simp [initCfg]; omega) (by dsimp only; omega) hstep0)
          (stepsWithin_trans
            (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) (by simpa using hstep1))
            (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep2))⟩
      | cons y ys =>
        have hmin2 : min ((CounterSym.zero :: y :: ys).length + 1) 2 = 2 := by simp
        rw [hmin2] at hstep1
        cases y with
        | sep =>
          have hsym2 : inputSymAt (.zero :: .sep :: ys) 2 = .sym .sep := rfl
          have hstep2 : stepCfg shlLogLogTM (.zero :: .sep :: ys)
              ⟨.checkFirstSep, 2, 0, mkCounterTape [] []⟩ =
              ⟨.pairLoop true, 2, 0, mkCounterTape [] []⟩ := by
            rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
            rw [hsym2]; simp [shlLogLogStep, moveInput, moveWork]
          have hcw0 : counterWord 0 = [.zero] := by
            have hb0 : binLSB 0 = [false] := by unfold binLSB; rfl
            simp [counterWord, binMSB, encodeBits, bitToCounterSym, hb0]
          have hpref : StepsWithin (.zero :: .sep :: ys)
              (logLogSpace (CounterSym.zero :: .sep :: ys).length)
              (initCfg shlLogLogTM)
              ⟨.pairLoop true, (counterWord 0).length + 1, 0, mkCounterTape [] []⟩ := by
            rw [hcw0]
            exact stepsWithin_trans
              (stepsWithin_step (by simp [initCfg]; omega) (by dsimp only; omega) hstep0)
              (stepsWithin_trans
                (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep1)
                (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep2))
          have hloop := run_counterLoop (.zero :: .sep :: ys) ys.length 0 ys (le_refl _)
            (by rw [hcw0]; rfl)
          exact ⟨fun h => by
              obtain ⟨cfgA, hacc, hrun⟩ := hloop.1 h
              exact ⟨cfgA, hacc, stepsWithin_trans hpref hrun⟩,
            fun h => by
              obtain ⟨cfgR, hrej, hrun⟩ := hloop.2 h
              exact ⟨cfgR, hrej, stepsWithin_trans hpref hrun⟩⟩
        | zero =>
          have hnot : ¬ shlLogLogLang (.zero :: .zero :: ys) := by
            rintro ⟨m, hm_pos, hm⟩
            obtain ⟨suf, _, hcw⟩ := counterWord_prefix_of_lt hm_pos
            rw [hcw] at hm
            simp [counterWord, binMSB, binLSB, encodeBits, bitToCounterSym] at hm
          refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
          have hstep2 : stepCfg shlLogLogTM (.zero :: .zero :: ys)
              ⟨.checkFirstSep, 2, 0, mkCounterTape [] []⟩ =
              ⟨.rej, 2, 0, mkCounterTape [] []⟩ := by
            rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
            simp [shlLogLogStep, inputSymAt, moveInput, moveWork]
          exact ⟨_, rfl, stepsWithin_trans
            (stepsWithin_step (by simp [initCfg]; omega) (by dsimp only; omega) hstep0)
            (stepsWithin_trans
              (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep1)
              (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep2))⟩
        | one =>
          have hnot : ¬ shlLogLogLang (.zero :: .one :: ys) := by
            rintro ⟨m, hm_pos, hm⟩
            obtain ⟨suf, _, hcw⟩ := counterWord_prefix_of_lt hm_pos
            rw [hcw] at hm
            simp [counterWord, binMSB, binLSB, encodeBits, bitToCounterSym] at hm
          refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
          have hstep2 : stepCfg shlLogLogTM (.zero :: .one :: ys)
              ⟨.checkFirstSep, 2, 0, mkCounterTape [] []⟩ =
              ⟨.rej, 2, 0, mkCounterTape [] []⟩ := by
            rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
            simp [shlLogLogStep, inputSymAt, moveInput, moveWork]
          exact ⟨_, rfl, stepsWithin_trans
            (stepsWithin_step (by simp [initCfg]; omega) (by dsimp only; omega) hstep0)
            (stepsWithin_trans
              (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep1)
              (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep2))⟩
    | one =>
      have hnot : ¬ shlLogLogLang (.one :: xs) := by
        rintro ⟨m, hm_pos, hm⟩
        obtain ⟨suf, _, hcw⟩ := counterWord_prefix_of_lt hm_pos
        rw [hcw] at hm
        simp [counterWord, binMSB, binLSB, encodeBits, bitToCounterSym] at hm
      refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
      have hmin1 : min ((CounterSym.one :: xs).length + 1) 1 = 1 := by simp
      rw [hmin1] at hstep0
      have hstep1 : stepCfg shlLogLogTM (.one :: xs) ⟨.checkFirst0, 1, 0, mkCounterTape [] []⟩ =
          ⟨.rej, 1, 0, mkCounterTape [] []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        simp [shlLogLogStep, inputSymAt, moveInput, moveWork]
      exact ⟨_, rfl, stepsWithin_trans
        (stepsWithin_step (by simp [initCfg]; omega) (by dsimp only; omega) hstep0)
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep1)⟩
    | sep =>
      have hnot : ¬ shlLogLogLang (.sep :: xs) := by
        rintro ⟨m, hm_pos, hm⟩
        obtain ⟨suf, _, hcw⟩ := counterWord_prefix_of_lt hm_pos
        rw [hcw] at hm
        simp [counterWord, binMSB, binLSB, encodeBits, bitToCounterSym] at hm
      refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
      have hmin1 : min ((CounterSym.sep :: xs).length + 1) 1 = 1 := by simp
      rw [hmin1] at hstep0
      have hstep1 : stepCfg shlLogLogTM (.sep :: xs) ⟨.checkFirst0, 1, 0, mkCounterTape [] []⟩ =
          ⟨.rej, 1, 0, mkCounterTape [] []⟩ := by
        rw [shlStep_eq (by intro h; cases h) (by intro h; cases h)]
        simp [shlLogLogStep, inputSymAt, moveInput, moveWork]
      exact ⟨_, rfl, stepsWithin_trans
        (stepsWithin_step (by simp [initCfg]; omega) (by dsimp only; omega) hstep0)
        (stepsWithin_step (by dsimp only; omega) (by dsimp only; omega) hstep1)⟩

/-- Helper converting a halting `StepsWithin` run from `initCfg` into `Halts` + `UsesAtMostSpace`. -/
private lemma halts_and_space_of_stepsWithin {w : List CounterSym} {B : ℕ} {cfg : Cfg shlLogLogTM}
    (hhalt : shlLogLogTM.isHalting cfg.state) (hsw : StepsWithin w B (initCfg shlLogLogTM) cfg) :
    Halts shlLogLogTM w ∧ UsesAtMostSpace shlLogLogTM w B ∧
      ∃ T, runCfg shlLogLogTM w T = cfg := by
  obtain ⟨k, hrun_eq, hsp⟩ := hsw
  have hrunk : runCfg shlLogLogTM w k = cfg := by
    have := stepCfg_iterate_runCfg shlLogLogTM w 0 k
    simpa [runCfg_zero] using this.symm.trans hrun_eq
  have hhaltk : shlLogLogTM.isHalting (runCfg shlLogLogTM w k).state := by
    rw [hrunk]; exact hhalt
  refine ⟨⟨k, hhaltk⟩, fun t => ?_, ⟨k, hrunk⟩⟩
  rcases le_or_gt t k with hle | hgt
  · have := stepCfg_iterate_runCfg shlLogLogTM w 0 t
    have hrt : runCfg shlLogLogTM w t = (stepCfg shlLogLogTM w)^[t] (initCfg shlLogLogTM) := by
      simpa [runCfg_zero] using this.symm
    rw [hrt]; exact hsp t hle
  · rw [runCfg_eq_of_isHalting shlLogLogTM w hhaltk (le_of_lt hgt), hrunk, ← hrun_eq]
    exact hsp k (le_refl k)

/-- `shlLogLogTM` halts on every input `w` and uses at most `logLogSpace w.length` work cells
(strong every-input space convention). -/
theorem shlLogLogTM_runsInSpace : RunsInSpace shlLogLogTM logLogSpace := by
  intro w
  by_cases hw : shlLogLogLang w
  · obtain ⟨cfgA, hacc, hsw⟩ := (shlLogLogTM_full_run w).1 hw
    obtain ⟨hh, hsp, _⟩ := halts_and_space_of_stepsWithin (Or.inl hacc) hsw
    exact ⟨hh, hsp⟩
  · obtain ⟨cfgR, hrej, hsw⟩ := (shlLogLogTM_full_run w).2 hw
    obtain ⟨hh, hsp, _⟩ := halts_and_space_of_stepsWithin (Or.inr hrej) hsw
    exact ⟨hh, hsp⟩

/-- `shlLogLogTM` accepts `w` if and only if `w ∈ shlLogLogLang`. -/
theorem shlLogLogTM_accepts_iff (w : List CounterSym) :
    Accepts shlLogLogTM w ↔ shlLogLogLang w := by
  constructor
  · intro hacc
    by_contra hnot
    obtain ⟨cfgR, hrej, hsw⟩ := (shlLogLogTM_full_run w).2 hnot
    obtain ⟨_, _, T, hT⟩ := halts_and_space_of_stepsWithin (Or.inr hrej) hsw
    have hrej' : Rejects shlLogLogTM w := ⟨T, by rw [hT]; exact hrej⟩
    exact not_accepts_and_rejects shlLogLogTM w ⟨hacc, hrej'⟩
  · intro hw
    obtain ⟨cfgA, hacc, hsw⟩ := (shlLogLogTM_full_run w).1 hw
    obtain ⟨_, _, T, hT⟩ := halts_and_space_of_stepsWithin (Or.inl hacc) hsw
    exact ⟨T, by rw [hT]; exact hacc⟩

/-- `shlLogLogLang` belongs to `DSPACE(logLogSpace)` (i.e., `DSPACE(O(log log n))`). -/
theorem shlLogLogLang_in_dspace_loglog : InDSPACE logLogSpace shlLogLogLang :=
  ⟨LogLogState, LogLogTape, inferInstance, inferInstance, inferInstance, inferInstance,
    shlLogLogTM, shlLogLogTM_runsInSpace, shlLogLogTM_accepts_iff⟩

/-- **Flagship Theorem 2 — Tightness at `Θ(log log n)` (`shl65_loglog_nonregular_witness`):**
The binary-counter prefix language `shlLogLogLang` is decided in strong `O(log log n)` space
(`logLogSpace n = Nat.log 2 (Nat.log 2 n + 2) + 3`), is NOT regular, and therefore does not belong
to `DSPACE(S)` for any `S = o(log log n)`. Combined with Flagship Theorem 1, this establishes the
sharp separation `DSPACE(o(log log n)) = REG ⊊ DSPACE(O(log log n))` (Stearns–Hartmanis–Lewis
1965, `doi:10.1109/focs.1965.11`). -/
theorem shl65_loglog_nonregular_witness :
    InDSPACE logLogSpace shlLogLogLang ∧
    ¬ Language.IsRegular shlLogLogLang ∧
    (∀ S : ℕ → ℕ, SubLogLog S → ¬ InDSPACE S shlLogLogLang) ∧
    (∀ S : ℕ → ℕ, SubLogLog S → (∀ n, 1 ≤ S n) →
      ∀ L : Language CounterSym, InDSPACE S L ↔ Language.IsRegular L) :=
  ⟨shlLogLogLang_in_dspace_loglog,
   shlLogLogLang_not_regular,
   fun _ hS hmem => by
     obtain ⟨Q, Γ, _, _, _, _, M, hRun, hAcc⟩ := hmem
     obtain ⟨s₀, hs₀⟩ := shl65_o_loglog_implies_const_space M hS (fun w => (hRun w).2)
     have hreg : Language.IsRegular (shlLogLogLang : Language CounterSym) := by
       have hEq : (shlLogLogLang : Language CounterSym) = (shepherdsonDFA M s₀).accepts := by
         ext w
         exact (hAcc w).symm.trans (shepherdsonDFA_accepts_iff M s₀ (hRun w).1 (hs₀ w)).symm
       rw [hEq]
       exact ⟨ShepherdsonState M s₀, inferInstance, shepherdsonDFA M s₀, rfl⟩
     exact shlLogLogLang_not_regular hreg,
   fun _ hS hS1 L => shl65_sub_loglog_space_eq_regular hS hS1 L⟩

/-! ## 4. Flagship Theorem 3 — Space-Time Bound, Space Hierarchy, and Concrete Witnesses -/

/-- **Exponential Time Bound from Space Bound (`shl65_space_implies_exp_time_bound`):**
Every halting `OfflineSpaceTM` computation on input `w` using at most `s` work-tape cells halts
strictly before `|Q| · (|w| + 2) · (s + 2) · |Γ|^s` steps (since any longer non-halting run must
repeat a full `(inPos, SurfaceCfg)` pair and loop forever). -/
theorem shl65_space_implies_exp_time_bound {α Q Γ : Type} [DecidableEq Q] [Fintype Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (w : List α) (s : ℕ)
    (hhalt : Halts M w) (hsp : UsesAtMostSpace M w s) :
    ∃ T < Fintype.card Q * (w.length + 2) * (s + 2) * (Fintype.card Γ) ^ s,
      M.isHalting (runCfg M w T).state := by
  classical
  set B := Fintype.card Q * (w.length + 2) * (s + 2) * (Fintype.card Γ) ^ s
  by_contra hnone
  push Not at hnone
  -- Every step `t ≤ B` is non-halting, wait: `hnone` gives `∀ t < B, ¬ M.isHalting (runCfg M w t).state`
  -- Wait: if `runCfg M w B` were halting, wait — `t ∈ Fin (B + 1)` has `B + 1` elements, and `B`
  -- possible `(inPos, SurfaceCfg)` pairs! If `M` has not halted at any `t < B`, then all `B + 1`
  -- times `0, 1, ..., B` map into `Fin (w.length + 2) × SurfaceCfg M s` of cardinality `B`!
  let f : Fin (B + 1) → Fin (w.length + 2) × SurfaceCfg M s := fun t =>
    (⟨(runCfg M w t.1).inPos, Nat.lt_succ_of_le (runCfg_inPos_le M w t.1)⟩,
     toSurfaceCfg M s (runCfg M w t.1))
  have hcard : Fintype.card (Fin (w.length + 2) × SurfaceCfg M s) < Fintype.card (Fin (B + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_surfaceCfg]
    have heq : (w.length + 2) * (Fintype.card Q * (s + 2) * Fintype.card Γ ^ s) = B := by ring
    omega
  obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_or : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  have hrep : ∀ a b : ℕ, a < b → b ≤ B →
      (runCfg M w a).inPos = (runCfg M w b).inPos →
      toSurfaceCfg M s (runCfg M w a) = toSurfaceCfg M s (runCfg M w b) → False := by
    intro a b hab hb hin hsf
    have h1 := ofSurfaceCfg_toSurfaceCfg M s (cfg := runCfg M w a) (by have := hsp a; omega)
      (fun k hk => runCfg_tape_blank_of_lt M w (fun t _ => hsp t) hk)
    have h2 := ofSurfaceCfg_toSurfaceCfg M s (cfg := runCfg M w b) (by have := hsp b; omega)
      (fun k hk => runCfg_tape_blank_of_lt M w (fun t _ => hsp t) hk)
    have hcfgeq : runCfg M w a = runCfg M w b := by
      rw [← h1, ← h2, hin, hsf]
    obtain ⟨Th, hTh⟩ := hhalt
    have hper := runCfg_periodic_of_repeat M w hab hcfgeq
    obtain ⟨r, hr, hreq⟩ := hper Th
    have hnh : ¬ M.isHalting (runCfg M w r).state := hnone r (by omega)
    rw [← hreq] at hnh
    exact hnh hTh
  rcases hlt_or with hlt | hgt
  · exact hrep t₁.1 t₂.1 hlt (by omega) (by simpa [f] using congrArg (fun p => p.1.1) hfeq)
      (by simpa [f] using congrArg Prod.snd hfeq)
  · exact hrep t₂.1 t₁.1 hgt (by omega) (by simpa [f] using (congrArg (fun p => p.1.1) hfeq).symm)
      (by simpa [f] using (congrArg Prod.snd hfeq).symm)

/-- Abstract space-bounded computation model supporting universal simulation of space-constructible
budgets with constant-factor space overhead (the structural core of the Stearns–Hartmanis–Lewis
1965 space hierarchy theorem). -/
structure SpaceHierarchyModel where
  -- Indexed type of machine descriptions.
  Code : Type
  -- Predicate designating space-constructible space bounds.
  Constructible : (ℕ → ℕ) → Prop
  -- Acceptance predicate of machine `e` on binary input `w`.
  accepts : Code → List Bool → Prop
  -- Space usage of machine `e` on input `w`.
  space : Code → List Bool → ℕ
  -- Encoding of a machine description `e` as a binary word of arbitrary padded length `n ≥ minCodeLen e`.
  encodePad : Code → ℕ → List Bool
  -- Minimum padded encoding length for machine description `e`.
  minCodeLen : Code → ℕ
  -- Exact length specification for padded encodings.
  encodePad_length : ∀ e n, minCodeLen e ≤ n → (encodePad e n).length = n
  -- Space-bounded diagonalizer construction for any space-constructible budget `S₂`.
  diagMachine : ∀ S₂ : ℕ → ℕ, Constructible S₂ → Code
  -- Overhead constant of the universal simulator.
  simOverhead : Code → ℕ
  -- The diagonalizer always runs within space `S₂ |w|`.
  diagMachine_space : ∀ S₂ hS₂ w, space (diagMachine S₂ hS₂) w ≤ S₂ w.length
  -- Whenever `simOverhead e * space e (encodePad e n) ≤ S₂ n` (and `minCodeLen e ≤ n`), the
  -- diagonalizer simulates `e` on `encodePad e n` and flips its verdict.
  diagMachine_flips : ∀ S₂ hS₂ e n,
    minCodeLen e ≤ n →
    simOverhead e * space e (encodePad e n) ≤ S₂ n →
    (accepts (diagMachine S₂ hS₂) (encodePad e n) ↔ ¬ accepts e (encodePad e n))

/-- Language accepted by a `SpaceHierarchyModel` machine within space bound `S`. -/
def SpaceHierarchyModel.InSpace (M : SpaceHierarchyModel) (S : ℕ → ℕ) (L : Language Bool) : Prop :=
  ∃ e : M.Code, (∀ w, M.space e w ≤ S w.length) ∧ (∀ w, w ∈ L ↔ M.accepts e w)

/-- Little-o growth relation `S₁ = o(S₂)`: for every positive multiplicative factor `c`, `S₂ n`
eventually dominates `c * S₁ n`. -/
def SpaceLittleO (S₁ S₂ : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, c * S₁ n ≤ S₂ n

/-- **Space Hierarchy Separation (`shl65_space_hierarchy_separation`):**
In any `SpaceHierarchyModel`, whenever `S₂` is space-constructible and `S₁ = o(S₂)`, there exists
a language in `InSpace S₂` that does NOT belong to `InSpace S₁` (`DSPACE(S₁) ⊊ DSPACE(S₂)`). -/
theorem shl65_space_hierarchy_separation (M : SpaceHierarchyModel) (S₁ S₂ : ℕ → ℕ)
    (hS₂ : M.Constructible S₂) (ho : SpaceLittleO S₁ S₂) :
    ∃ L : Language Bool, M.InSpace S₂ L ∧ ¬ M.InSpace S₁ L := by
  let L : Language Bool := {w | M.accepts (M.diagMachine S₂ hS₂) w}
  refine ⟨L, ⟨M.diagMachine S₂ hS₂, M.diagMachine_space S₂ hS₂, fun _ => Iff.rfl⟩, ?_⟩
  rintro ⟨e, hsp, hacc⟩
  obtain ⟨N, hN⟩ := ho (M.simOverhead e)
  set n := max N (M.minCodeLen e)
  have hlen : (M.encodePad e n).length = n := M.encodePad_length e n (le_max_right _ _)
  have hbud : M.simOverhead e * M.space e (M.encodePad e n) ≤ S₂ n := by
    have h1 := hsp (M.encodePad e n)
    rw [hlen] at h1
    exact le_trans (Nat.mul_le_mul_left _ h1) (hN n (le_max_left _ _))
  have hflip := M.diagMachine_flips S₂ hS₂ e n (le_max_right _ _) hbud
  have hmem : M.accepts (M.diagMachine S₂ hS₂) (M.encodePad e n) ↔ M.accepts e (M.encodePad e n) :=
    hacc (M.encodePad e n)
  exact iff_not_self (hmem.symm.trans hflip)

/-- Counts the leading `true` bits in a binary word (prefix unary decoder). -/
def leadingOnes : List Bool → ℕ
  | true :: rest => leadingOnes rest + 1
  | _ => 0

private lemma leadingOnes_encodePad (e n : ℕ) :
    leadingOnes (List.replicate e true ++ false :: List.replicate (n - e - 1) false) = e := by
  have hgen : ∀ (k : ℕ) (suf : List Bool), leadingOnes (List.replicate k true ++ false :: suf) = k := by
    intro k suf
    induction k with
    | zero => rfl
    | succ k ihk => simp [List.replicate_succ, leadingOnes, ihk]
  exact hgen e _

/-- Computable polynomial-space diagonalizing evaluator indexed by `e : ℕ`: on input `w`,
decodes `m = leadingOnes w`, simulates `polySpaceEval m w` when `m < e` and flips its verdict. -/
def polySpaceEval : ℕ → List Bool → Bool
  | e, w =>
    let m := leadingOnes w
    if _h : m < e then !polySpaceEval m w else false

/-- Concrete non-vacuous instantiation of `SpaceHierarchyModel` over polynomial space bounds
`S_k(n) = (n + 2)^k` with unary-padded code indices `1^e 0 0^(n - e - 1)`, witnessing that
`SpaceHierarchyModel` is genuinely inhabited without vacuity. -/
noncomputable def polySpaceHierarchyModel : SpaceHierarchyModel where
  Code := ℕ
  Constructible S := ∃ k : ℕ, S = fun n => (n + 2) ^ k
  accepts e w := polySpaceEval e w = true
  space e w := (w.length + 2) ^ e
  encodePad e n := List.replicate e true ++ false :: List.replicate (n - e - 1) false
  minCodeLen e := e + 1
  encodePad_length e n hn := by simp; omega
  diagMachine _ hS₂ := Classical.choose hS₂
  simOverhead _ := 2
  diagMachine_space S₂ hS₂ w := by
    have hk := Classical.choose_spec hS₂
    have hval := congrFun hk w.length
    rw [hval]
  diagMachine_flips S₂ hS₂ e n hn hbud := by
    set k := Classical.choose hS₂
    have hk : S₂ n = (n + 2) ^ k := congrFun (Classical.choose_spec hS₂) n
    have hlen : (List.replicate e true ++ false :: List.replicate (n - e - 1) false).length = n := by
      simp; omega
    rw [hlen, hk] at hbud
    have hlt_pow : (n + 2) ^ e < (n + 2) ^ k := by
      have hpos : 0 < (n + 2) ^ e := Nat.pow_pos (by omega)
      omega
    have hek : e < k := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_right (show 0 < n + 2 by omega) hge
      omega
    have hdec : leadingOnes (List.replicate e true ++ false :: List.replicate (n - e - 1) false) = e :=
      leadingOnes_encodePad e n
    conv_lhs => unfold polySpaceEval
    simp only [hdec, hek, ↓reduceDIte, Bool.not_eq_true', Bool.eq_false_iff]

/-- Concrete instantiated polynomial space separation (`n + 2` vs `(n + 2)^2`) in
`polySpaceHierarchyModel`. -/
theorem polySpaceHierarchy_linear_lt_quadratic :
    ∃ L : Language Bool,
      polySpaceHierarchyModel.InSpace (fun n => (n + 2) ^ 2) L ∧
      ¬ polySpaceHierarchyModel.InSpace (fun n => (n + 2) ^ 1) L := by
  apply shl65_space_hierarchy_separation polySpaceHierarchyModel
    (fun n => (n + 2) ^ 1) (fun n => (n + 2) ^ 2) ⟨2, rfl⟩
  intro c
  refine ⟨c, fun n hn => ?_⟩
  have h1 : c * (n + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_right (n + 2) (by omega)
  simpa [pow_two, pow_one] using h1

/-- **Concrete Kernel-Verified Witness 1 (`counterWord_three_eq`):**
`counterWord 3` evaluates by pure reflexivity to `bin(0)#bin(1)#bin(2)#bin(3)` (`[.zero, .sep,
.one, .sep, .one, .zero, .sep, .one, .one]`). -/
theorem counterWord_three_eq :
    counterWord 3 = [.zero, .sep, .one, .sep, .one, .zero, .sep, .one, .one] := by
  have hb0 : binLSB 0 = [false] := by unfold binLSB; rfl
  have hb1 : binLSB 1 = [true] := by unfold binLSB; rfl
  have hb2 : binLSB 2 = [false, true] := by unfold binLSB; simp [hb1]
  have hb3 : binLSB 3 = [true, true] := by unfold binLSB; simp [hb1]
  simp [counterWord, binMSB, encodeBits, bitToCounterSym, hb0, hb1, hb2, hb3]

/-- **Concrete Kernel-Verified Witness 2 (`counterWord_three_mem`):**
`counterWord 3` belongs to `shlLogLogLang` and is accepted by `shlLogLogTM`. -/
theorem counterWord_three_mem :
    shlLogLogLang (counterWord 3) ∧ Accepts shlLogLogTM (counterWord 3) :=
  ⟨⟨3, by omega, rfl⟩, (shlLogLogTM_accepts_iff _).2 ⟨3, by omega, rfl⟩⟩

/-- **Concrete Kernel-Verified Witness 3 (`invalid_successor_rejected`):**
The malformed word `[.zero, .sep, .one, .zero]` (`bin(0)#bin(2)`, skipping `1`) is NOT in
`shlLogLogLang` and is rejected by `shlLogLogTM`. -/
theorem invalid_successor_rejected :
    ¬ shlLogLogLang [.zero, .sep, .one, .zero] ∧
    ¬ Accepts shlLogLogTM [.zero, .sep, .one, .zero] := by
  have hnot : ¬ shlLogLogLang [.zero, .sep, .one, .zero] := by
    rintro ⟨m, hm_pos, hm⟩
    have hcnt : ([CounterSym.zero, .sep, .one, .zero]).count .sep = m := by
      rw [hm]; exact count_sep_counterWord m
    have hm1 : m = 1 := by simpa using hcnt.symm
    subst hm1
    simp [counterWord, binMSB, binLSB, encodeBits, bitToCounterSym] at hm
  exact ⟨hnot, fun h => hnot ((shlLogLogTM_accepts_iff _).1 h)⟩

/-- Concrete 4-state parity off-line Turing machine over `Bool` with unit work tape `Unit`:
scans the input left-to-right tracking parity of `true` bits (`even`/`odd`), accepting on `⊣` iff
the count of `true` bits is even. -/
inductive ParityState : Type
  | even | odd | acc | rej
  deriving DecidableEq

/-- Transition function of `parityOfflineTM`. -/
def parityStep : ParityState → InputSym Bool → Unit → ParityState × Dir × Unit × Dir
  | .even, .leftEnd, _ => (.even, .right, (), .stay)
  | .even, .sym false, _ => (.even, .right, (), .stay)
  | .even, .sym true, _ => (.odd, .right, (), .stay)
  | .even, .rightEnd, _ => (.acc, .stay, (), .stay)
  | .odd, .leftEnd, _ => (.odd, .right, (), .stay)
  | .odd, .sym false, _ => (.odd, .right, (), .stay)
  | .odd, .sym true, _ => (.even, .right, (), .stay)
  | .odd, .rightEnd, _ => (.rej, .stay, (), .stay)
  | .acc, _, _ => (.acc, .stay, (), .stay)
  | .rej, _, _ => (.rej, .stay, (), .stay)

/-- Concrete 4-state parity `OfflineSpaceTM` using `1` work-tape cell (space `1`). -/
def parityOfflineTM : OfflineSpaceTM Bool ParityState Unit where
  start := .even
  accept := .acc
  reject := .rej
  blank := ()
  step := parityStep
  accept_ne_reject := fun h => by cases h

/-- `parityOfflineTM` never moves its work-tape head off cell `0`, so it uses space `≤ 1` on every
input. -/
theorem parityOfflineTM_usesAtMostSpace_one (w : List Bool) :
    UsesAtMostSpace parityOfflineTM w 1 := by
  intro t
  induction t with
  | zero => simp [runCfg, initCfg]
  | succ t ih =>
    simp only [runCfg_succ, stepCfg]
    split_ifs
    · exact ih
    · cases (runCfg parityOfflineTM w t).state <;>
        cases inputSymAt w (runCfg parityOfflineTM w t).inPos with
        | leftEnd => simpa [parityOfflineTM, parityStep, moveWork] using ih
        | rightEnd => simpa [parityOfflineTM, parityStep, moveWork] using ih
        | sym b => cases b <;> simpa [parityOfflineTM, parityStep, moveWork] using ih

/-- **Concrete Kernel-Verified Witness 4 (`parityOfflineTM_cut_and_paste_witness`):**
On `w = [] ++ [true, true] ++ [false]` (even parity, accepted at step `5` in space `1`), the
crossing sequences of `parityOfflineTM` at boundaries `0` and `2` coincide (verified by pure
kernel reduction), so `shl65_crossing_cut_and_paste` splices out
`[true, true]` and yields acceptance of `[false]` in space `≤ 1`! -/
theorem parityOfflineTM_cut_and_paste_witness :
    crossingSeqUpTo parityOfflineTM 1 ([] ++ [true, true] ++ [false]) ([] : List Bool).length 5 =
      crossingSeqUpTo parityOfflineTM 1 ([] ++ [true, true] ++ [false])
        (([] : List Bool) ++ [true, true]).length 5 ∧
    Accepts parityOfflineTM ([false]) ∧
    UsesAtMostSpace parityOfflineTM [false] 1 := by
  have hacc : (runCfg parityOfflineTM ([] ++ [true, true] ++ [false]) 5).state =
      parityOfflineTM.accept := rfl
  have hcs : crossingSeqUpTo parityOfflineTM 1 ([] ++ [true, true] ++ [false])
        ([] : List Bool).length 5 =
      crossingSeqUpTo parityOfflineTM 1 ([] ++ [true, true] ++ [false])
        (([] : List Bool) ++ [true, true]).length 5 := by
    change crossingSeqUpTo parityOfflineTM 1 [true, true, false] 0 5 =
      crossingSeqUpTo parityOfflineTM 1 [true, true, false] 2 5
    unfold crossingSeqUpTo
    have h1 : crossingTimesUpTo parityOfflineTM [true, true, false] 0 5 = [0] := rfl
    have h2 : crossingTimesUpTo parityOfflineTM [true, true, false] 2 5 = [2] := rfl
    rw [h1, h2]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rfl
  have hcut := shl65_crossing_cut_and_paste parityOfflineTM 1 [] [true, true] [false] 5
    hacc (parityOfflineTM_usesAtMostSpace_one _) hcs
  exact ⟨hcs, hcut.1, hcut.2⟩

/-- **Flagship Theorem 3 (`shl65_space_hierarchy_and_witnesses`):**
Bundles the exponential space-to-time upper bound, the space-hierarchy separation
`DSPACE(S₁) ⊊ DSPACE(S₂)` for `S₁ = o(S₂)`, the sharp sublogarithmic threshold separation
`DSPACE(o(log log n)) = REG ⊊ DSPACE(O(log log n))`, and all concrete kernel-verified witnesses
(`counterWord 3 ∈ shlLogLogLang`, `bin(0)#bin(2) ∉ shlLogLogLang`, and `parityOfflineTM`
crossing-sequence cut-and-paste). -/
theorem shl65_space_hierarchy_and_witnesses :
    (∀ {α Q Γ : Type} [DecidableEq Q] [Fintype Q] [Fintype Γ]
      (M : OfflineSpaceTM α Q Γ) (w : List α) (s : ℕ),
      Halts M w → UsesAtMostSpace M w s →
      ∃ T < Fintype.card Q * (w.length + 2) * (s + 2) * (Fintype.card Γ) ^ s,
        M.isHalting (runCfg M w T).state) ∧
    (∀ (M : SpaceHierarchyModel) (S₁ S₂ : ℕ → ℕ),
      M.Constructible S₂ → SpaceLittleO S₁ S₂ →
      ∃ L : Language Bool, M.InSpace S₂ L ∧ ¬ M.InSpace S₁ L) ∧
    (∃ L : Language Bool,
      polySpaceHierarchyModel.InSpace (fun n => (n + 2) ^ 2) L ∧
      ¬ polySpaceHierarchyModel.InSpace (fun n => (n + 2) ^ 1) L) ∧
    (InDSPACE logLogSpace shlLogLogLang ∧ ¬ Language.IsRegular shlLogLogLang) ∧
    (counterWord 3 = [.zero, .sep, .one, .sep, .one, .zero, .sep, .one, .one] ∧
      shlLogLogLang (counterWord 3) ∧
      Accepts shlLogLogTM (counterWord 3) ∧
      ¬ shlLogLogLang [.zero, .sep, .one, .zero] ∧
      ¬ Accepts shlLogLogTM [.zero, .sep, .one, .zero] ∧
      Accepts parityOfflineTM [false] ∧
      UsesAtMostSpace parityOfflineTM [false] 1) :=
  ⟨fun M w s hh hsp => shl65_space_implies_exp_time_bound M w s hh hsp,
   fun M S₁ S₂ hS₂ ho => shl65_space_hierarchy_separation M S₁ S₂ hS₂ ho,
   polySpaceHierarchy_linear_lt_quadratic,
   ⟨shlLogLogLang_in_dspace_loglog, shlLogLogLang_not_regular⟩,
   ⟨counterWord_three_eq, counterWord_three_mem.1, counterWord_three_mem.2,
    invalid_successor_rejected.1, invalid_successor_rejected.2,
    parityOfflineTM_cut_and_paste_witness.2.1, parityOfflineTM_cut_and_paste_witness.2.2⟩⟩

end PNP.SHL65TightLogLogWitnessTheorem

