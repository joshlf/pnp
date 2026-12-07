/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sipser83BPPInSigma2Core
import Mathlib.Data.Nat.Log

/-!
# Sipser (1983): Time-Bounded Distinguishing Complexity `CD^t` and Sharpness

This module formalizes the Kolmogorov-complexity half of Michael Sipser,
*"A complexity theoretic approach to randomness"*, *Proceedings of the Fifteenth Annual ACM
Symposium on Theory of Computing (STOC '83)*, pp. 330–335 (April 1983),
`doi:10.1145/800061.808762`, together with sharpness results for the Coding Lemma.

## Main Components

1. **Binary program encoding and the universal clocked evaluator (Section 1).** A prefix-free
   binary encoding `encodeProg` of word programs with a total decoder `decodeProg`
   (`decodeProg_encodeProg`, `decodeProg_sound`), and the universal evaluator `runUniv p y t`,
   which parses `p` as a program code followed by raw data bits and runs the program on
   `(data, y)` for at most `t` steps (`runUniv_eq_some_iff`).
2. **Time-bounded complexities (Section 2).** Generation complexity `CLe t x y s`
   (`C^t(x | y) ≤ s`) and Sipser's distinguishing complexity `CDLe t x y s` (`CD^t(x | y) ≤ s`):
   a description of length at most `s` that accepts exactly `x` within the time bound.
3. **`CD ≤ C + O(1)` (Section 3).** `sipser83_cd_le_c_plus_const`: every generator yields a
   distinguisher that is `52` bits longer and runs in time `t + O(n)`.
4. **Incompressibility (Section 4).** `sipser83_cd_incompressible_exists`: at every length `n`
   some word has `CD^t ≥ n`, because fewer than `2 ^ n` descriptions are shorter than `n` and
   each distinguishes at most one word; `sipser83_cd_counting_bound` is the general counting
   form.
5. **Coding Lemma upper bound (Sections 5–6).** `sipser83_coding_lemma_cd_upper_bound`: for a
   set recognized by a word program, with at most `2 ^ (k - 1)` elements of length `m`, there is
   a hash-family advice string relative to which every element has polynomial-time
   distinguishing complexity at most `k + ⌈log₂ k⌉ + O(1)`; `sipser83_cd_size_sandwich` pairs
   this with the converse counting bound.
6. **Sharpness and kernel-checked witnesses (Section 7).** Pigeonhole threshold sharpness
   (`single_hash_and_k_hash_sharpness`), failure of the zero matrix
   (`zeroMat_isolates_none`), and concrete `decide` witnesses.

## Scope Notes

- Programs are the clocked word programs of `PNP.Sipser83BPPInSigma2Core`; the universal
  evaluator is universal for this programming system. A description is a self-delimiting program
  code followed by raw data bits, so data contributes its exact length to the description length.
- The additive constants are explicit: `52` bits in `sipser83_cd_le_c_plus_const`, and the code
  length of the fixed distinguisher `cdProg R` in the Coding Lemma bound, which depends only on
  the recognizer `R` and not on `m`, `k`, or the distinguished word.
-/

set_option autoImplicit false

namespace PNP.Sipser83

/-! ## Section 1: Binary Program Encoding and the Universal Clocked Evaluator -/

/-- Prefix-free binary encoding of word programs in Polish notation: constructor number `i` is
written as the unary tag `1^i 0`, followed by the encodings of the arguments; a constant word `w`
is written as `1^{|w|} 0 w`. -/
def encodeProg : WordProg → Word
  | .id => unary 0 ++ false :: []
  | .const w => unary 1 ++ false :: (unary w.length ++ false :: w)
  | .comp p q => unary 2 ++ false :: (encodeProg p ++ encodeProg q)
  | .pair p q => unary 3 ++ false :: (encodeProg p ++ encodeProg q)
  | .fst => unary 4 ++ false :: []
  | .snd => unary 5 ++ false :: []
  | .ite c t e => unary 6 ++ false :: (encodeProg c ++ (encodeProg t ++ encodeProg e))
  | .app p q => unary 7 ++ false :: (encodeProg p ++ encodeProg q)
  | .takeLen p q => unary 8 ++ false :: (encodeProg p ++ encodeProg q)
  | .dropLen p q => unary 9 ++ false :: (encodeProg p ++ encodeProg q)
  | .eqW p q => unary 10 ++ false :: (encodeProg p ++ encodeProg q)
  | .xorW p q => unary 11 ++ false :: (encodeProg p ++ encodeProg q)
  | .dot p q => unary 12 ++ false :: (encodeProg p ++ encodeProg q)
  | .concatMap b f => unary 13 ++ false :: (encodeProg b ++ encodeProg f)
  | .iter b c i s =>
      unary 14 ++ false :: (encodeProg b ++ (encodeProg c ++ (encodeProg i ++ encodeProg s)))

/-- The number of constructors of a word program. -/
def progSize : WordProg → Nat
  | .id => 1
  | .const _ => 1
  | .comp p q => progSize p + progSize q + 1
  | .pair p q => progSize p + progSize q + 1
  | .fst => 1
  | .snd => 1
  | .ite c t e => progSize c + progSize t + progSize e + 1
  | .app p q => progSize p + progSize q + 1
  | .takeLen p q => progSize p + progSize q + 1
  | .dropLen p q => progSize p + progSize q + 1
  | .eqW p q => progSize p + progSize q + 1
  | .xorW p q => progSize p + progSize q + 1
  | .dot p q => progSize p + progSize q + 1
  | .concatMap b f => progSize b + progSize f + 1
  | .iter b c i s => progSize b + progSize c + progSize i + progSize s + 1

/-- Every program has at least one constructor. -/
theorem progSize_pos (P : WordProg) : 1 ≤ progSize P := by
  cases P <;> simp [progSize]

/-- The code of a program is at least as long as its number of constructors. -/
theorem progSize_le_encodeProg_length (P : WordProg) : progSize P ≤ (encodeProg P).length := by
  induction P with
  | id => simp [progSize, encodeProg]
  | const w => simp [progSize, encodeProg]
  | fst => simp [progSize, encodeProg]
  | snd => simp [progSize, encodeProg]
  | ite c t e ihc iht ihe =>
    simp only [progSize, encodeProg, List.length_append, List.length_cons, unary_length]
    omega
  | iter b c i s ihb ihc ihi ihs =>
    simp only [progSize, encodeProg, List.length_append, List.length_cons, unary_length]
    omega
  | _ p q ihp ihq =>
    simp only [progSize, encodeProg, List.length_append, List.length_cons, unary_length]
    omega

/-- Decodes two consecutive subprograms with the decoder `d` and combines them with `mk`. -/
def dec2 (mk : WordProg → WordProg → WordProg) (d : Word → Option (WordProg × Word))
    (r : Word) : Option (WordProg × Word) :=
  match d r with
  | none => none
  | some (a, r1) =>
    match d r1 with
    | none => none
    | some (b, r2) => some (mk a b, r2)

/-- Decodes three consecutive subprograms. -/
def dec3 (mk : WordProg → WordProg → WordProg → WordProg) (d : Word → Option (WordProg × Word))
    (r : Word) : Option (WordProg × Word) :=
  match d r with
  | none => none
  | some (a, r1) => dec2 (mk a) d r1

/-- Decodes four consecutive subprograms. -/
def dec4 (mk : WordProg → WordProg → WordProg → WordProg → WordProg)
    (d : Word → Option (WordProg × Word)) (r : Word) : Option (WordProg × Word) :=
  match d r with
  | none => none
  | some (a, r1) => dec3 (mk a) d r1

/-- Decodes a length-prefixed constant word `1^n 0 w` with `|w| = n`. -/
def decConst (r : Word) : Option (WordProg × Word) :=
  if leadOnes r < r.length ∧ leadOnes r ≤ (r.drop (leadOnes r + 1)).length then
    some (.const ((r.drop (leadOnes r + 1)).take (leadOnes r)),
      (r.drop (leadOnes r + 1)).drop (leadOnes r))
  else none

/-- Dispatches on the constructor number `i` read from the tag, decoding the arguments from `r`
with the recursive decoder `d`. -/
def decodeTag (d : Word → Option (WordProg × Word)) (i : Nat) (r : Word) :
    Option (WordProg × Word) :=
  match i with
  | 0 => some (.id, r)
  | 1 => decConst r
  | 2 => dec2 .comp d r
  | 3 => dec2 .pair d r
  | 4 => some (.fst, r)
  | 5 => some (.snd, r)
  | 6 => dec3 .ite d r
  | 7 => dec2 .app d r
  | 8 => dec2 .takeLen d r
  | 9 => dec2 .dropLen d r
  | 10 => dec2 .eqW d r
  | 11 => dec2 .xorW d r
  | 12 => dec2 .dot d r
  | 13 => dec2 .concatMap d r
  | 14 => dec4 .iter d r
  | _ => none

/-- Fuel-bounded recursive-descent decoder: returns the decoded program and the unread suffix. -/
def decodeFuel : Nat → Word → Option (WordProg × Word)
  | 0, _ => none
  | f + 1, w =>
    if leadOnes w < w.length then
      decodeTag (decodeFuel f) (leadOnes w) (w.drop (leadOnes w + 1))
    else none

/-- The program decoder: parses a program code from the front of a word and returns the program
together with the remaining data bits. -/
def decodeProg (w : Word) : Option (WordProg × Word) := decodeFuel w.length w

/-- `dec2` succeeds when both component decodings succeed. -/
theorem dec2_complete {mk : WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {r r1 r2 : Word} {a b : WordProg}
    (h1 : d r = some (a, r1)) (h2 : d r1 = some (b, r2)) : dec2 mk d r = some (mk a b, r2) := by
  simp [dec2, h1, h2]

/-- A successful `dec2` exposes its two component decodings. -/
theorem dec2_sound {mk : WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {r rest : Word} {P : WordProg}
    (h : dec2 mk d r = some (P, rest)) :
    ∃ a b r1, d r = some (a, r1) ∧ d r1 = some (b, rest) ∧ P = mk a b := by
  unfold dec2 at h
  cases h1 : d r with
  | none => simp [h1] at h
  | some ar =>
    obtain ⟨a, r1⟩ := ar
    cases h2 : d r1 with
    | none => simp [h1, h2] at h
    | some br =>
      obtain ⟨b, r2⟩ := br
      simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, b, r1, rfl, by rw [h2, h.2], h.1.symm⟩

/-- A successful `dec3` exposes its three component decodings. -/
theorem dec3_sound {mk : WordProg → WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {r rest : Word} {P : WordProg}
    (h : dec3 mk d r = some (P, rest)) :
    ∃ a b c r1 r2, d r = some (a, r1) ∧ d r1 = some (b, r2) ∧ d r2 = some (c, rest) ∧
      P = mk a b c := by
  unfold dec3 at h
  cases h1 : d r with
  | none => simp [h1] at h
  | some ar =>
    obtain ⟨a, r1⟩ := ar
    simp only [h1] at h
    obtain ⟨b, c, r2, h2, h3, hP⟩ := dec2_sound h
    exact ⟨a, b, c, r1, r2, rfl, h2, h3, hP⟩

/-- A successful `dec4` exposes its four component decodings. -/
theorem dec4_sound {mk : WordProg → WordProg → WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {r rest : Word} {P : WordProg}
    (h : dec4 mk d r = some (P, rest)) :
    ∃ a b c e r1 r2 r3, d r = some (a, r1) ∧ d r1 = some (b, r2) ∧ d r2 = some (c, r3) ∧
      d r3 = some (e, rest) ∧ P = mk a b c e := by
  unfold dec4 at h
  cases h1 : d r with
  | none => simp [h1] at h
  | some ar =>
    obtain ⟨a, r1⟩ := ar
    simp only [h1] at h
    obtain ⟨b, c, e, r2, r3, h2, h3, h4, hP⟩ := dec3_sound h
    exact ⟨a, b, c, e, r1, r2, r3, rfl, h2, h3, h4, hP⟩

/-- The empty word has no leading `true` bits. -/
@[simp] theorem leadOnes_nil : leadOnes [] = 0 := rfl

/-- A leading `true` bit adds one to the count of leading `true` bits. -/
@[simp] theorem leadOnes_cons_true (w : Word) : leadOnes (true :: w) = leadOnes w + 1 := by
  simp [leadOnes]

/-- A leading `false` bit means there are no leading `true` bits. -/
@[simp] theorem leadOnes_cons_false (w : Word) : leadOnes (false :: w) = 0 := by
  simp [leadOnes]

/-- The unary word `1^{n+1}` is `true` followed by `1^n`. -/
theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := by
  simp [unary, List.replicate_succ]

/-- A word that is not all `true` splits as a unary header, a `false` delimiter, and a payload. -/
theorem eq_header_of_leadOnes_lt :
    ∀ w : Word, leadOnes w < w.length → w = unary (leadOnes w) ++ false :: w.drop (leadOnes w + 1)
  | [], h => by simp at h
  | false :: w, _ => by simp [unary]
  | true :: w, h => by
    have h' : leadOnes w < w.length := by simpa using h
    have ih := eq_header_of_leadOnes_lt w h'
    rw [leadOnes_cons_true, unary_succ, List.cons_append, List.drop_succ_cons]
    exact congrArg (List.cons true) ih

/-- On a tagged word with positive fuel, the decoder dispatches on the tag. -/
theorem decodeFuel_header (f i : Nat) (r : Word) :
    decodeFuel (f + 1) (unary i ++ false :: r) = decodeTag (decodeFuel f) i r := by
  have hlt : leadOnes (unary i ++ false :: r) < (unary i ++ false :: r).length := by
    rw [leadOnes_header]
    simp
  rw [decodeFuel, ite_eq_left hlt, leadOnes_header, drop_header]

/-- The constant decoder inverts the constant encoding. -/
theorem decConst_encode (w rest : Word) :
    decConst (unary w.length ++ false :: (w ++ rest)) = some (.const w, rest) := by
  have hcond : leadOnes (unary w.length ++ false :: (w ++ rest)) <
      (unary w.length ++ false :: (w ++ rest)).length ∧
      leadOnes (unary w.length ++ false :: (w ++ rest)) ≤
        ((unary w.length ++ false :: (w ++ rest)).drop
          (leadOnes (unary w.length ++ false :: (w ++ rest)) + 1)).length := by
    rw [leadOnes_header, drop_header]
    simp
  rw [decConst, ite_eq_left hcond, leadOnes_header, drop_header]
  simp

/-- A successful constant decoding determines the decoded word exactly. -/
theorem decConst_sound {r rest : Word} {P : WordProg} (h : decConst r = some (P, rest)) :
    ∃ w : Word, P = .const w ∧ r = unary w.length ++ false :: (w ++ rest) := by
  unfold decConst at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨(r.drop (leadOnes r + 1)).take (leadOnes r), h.1.symm, ?_⟩
    have hlen : ((r.drop (leadOnes r + 1)).take (leadOnes r)).length = leadOnes r := by
      rw [List.length_take]
      exact Nat.min_eq_left hcond.2
    rw [hlen, ← h.2, List.take_append_drop]
    exact eq_header_of_leadOnes_lt r hcond.1
  · simp at h

/-- **Decoder completeness.** With fuel at least the program size, decoding the code of `P`
followed by any suffix returns `P` and that suffix: the encoding is prefix-free. -/
theorem decodeFuel_encodeProg (P : WordProg) :
    ∀ (rest : Word) (f : Nat), progSize P ≤ f →
      decodeFuel f (encodeProg P ++ rest) = some (P, rest) := by
  induction P with
  | id =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeFuel_header]
    rfl
  | fst =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeFuel_header]
    rfl
  | snd =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeFuel_header]
    rfl
  | const w =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    exact decConst_encode w rest
  | ite c t e ihc iht ihe =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    simp only [decodeTag, dec3, ihc _ f (by omega)]
    exact dec2_complete (iht _ f (by omega)) (ihe _ f (by omega))
  | iter b c i s ihb ihc ihi ihs =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    simp only [decodeTag, dec4, dec3, ihb _ f (by omega), ihc _ f (by omega)]
    exact dec2_complete (ihi _ f (by omega)) (ihs _ f (by omega))
  | _ p q ihp ihq =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    exact dec2_complete (ihp _ f (by omega)) (ihq _ f (by omega))

/-- The decoder inverts the encoder on any code followed by data bits. -/
theorem decodeProg_encodeProg (P : WordProg) (data : Word) :
    decodeProg (encodeProg P ++ data) = some (P, data) := by
  unfold decodeProg
  refine decodeFuel_encodeProg P data _ ?_
  have h := progSize_le_encodeProg_length P
  rw [List.length_append]
  omega

/-- **Tag dispatch soundness.** If the recursive decoder only returns genuine code prefixes, then
so does a successful tag dispatch. -/
theorem decodeTag_sound {d : Word → Option (WordProg × Word)}
    (hd : ∀ (w : Word) (P : WordProg) (r : Word), d w = some (P, r) → w = encodeProg P ++ r)
    {i : Nat} {r rest : Word} {P : WordProg} (h : decodeTag d i r = some (P, rest)) :
    unary i ++ false :: r = encodeProg P ++ rest := by
  unfold decodeTag at h
  split at h
  all_goals first
    | (obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
       rw [hd _ _ _ h1, hd _ _ _ h2]
       simp [encodeProg])
    | (obtain ⟨a, b, c, r1, r2, h1, h2, h3, rfl⟩ := dec3_sound h
       rw [hd _ _ _ h1, hd _ _ _ h2, hd _ _ _ h3]
       simp [encodeProg])
    | (obtain ⟨a, b, c, e, r1, r2, r3, h1, h2, h3, h4, rfl⟩ := dec4_sound h
       rw [hd _ _ _ h1, hd _ _ _ h2, hd _ _ _ h3, hd _ _ _ h4]
       simp [encodeProg])
    | (obtain ⟨w, rfl, rfl⟩ := decConst_sound h
       simp [encodeProg])
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       simp [encodeProg])
    | (simp at h)

/-- **Decoder soundness.** Whenever the decoder returns `(P, rest)`, the input is exactly the
code of `P` followed by `rest`. -/
theorem decodeFuel_sound :
    ∀ (f : Nat) (w : Word) (P : WordProg) (rest : Word),
      decodeFuel f w = some (P, rest) → w = encodeProg P ++ rest
  | 0, _, _, _, h => by simp [decodeFuel] at h
  | f + 1, w, P, rest, h => by
    rw [decodeFuel] at h
    split at h
    · rename_i hlt
      exact (eq_header_of_leadOnes_lt w hlt).trans (decodeTag_sound (decodeFuel_sound f) h)
    · simp at h

/-- Soundness of `decodeProg`. -/
theorem decodeProg_sound {w : Word} {P : WordProg} {data : Word}
    (h : decodeProg w = some (P, data)) : w = encodeProg P ++ data :=
  decodeFuel_sound _ _ _ _ h

/-- **The universal clocked evaluator.** Parses the description `p` as a program code followed by
raw data bits, and runs the program on `(data, inp)`; the result is defined exactly when the
description parses and the run halts within `t` steps. -/
def runUniv (p inp : Word) (t : Nat) : Option Word :=
  match decodeProg p with
  | some (P, data) =>
    if P.cost (pairWord data inp) ≤ t then some (P.eval (pairWord data inp)) else none
  | none => none

/-- Running an explicitly encoded program with enough time returns its output. -/
theorem runUniv_encode (P : WordProg) (data inp : Word) (t : Nat)
    (ht : P.cost (pairWord data inp) ≤ t) :
    runUniv (encodeProg P ++ data) inp t = some (P.eval (pairWord data inp)) := by
  simp [runUniv, decodeProg_encodeProg, ht]

/-- **Characterization of the universal evaluator.** `runUniv p inp t = some out` exactly when
`p` is the code of some program `P` followed by data, and `P` outputs `out` on `(data, inp)`
within `t` steps. -/
theorem runUniv_eq_some_iff (p inp : Word) (t : Nat) (out : Word) :
    runUniv p inp t = some out ↔
      ∃ (P : WordProg) (data : Word), p = encodeProg P ++ data ∧
        P.cost (pairWord data inp) ≤ t ∧ P.eval (pairWord data inp) = out := by
  constructor
  · intro h
    unfold runUniv at h
    cases hd : decodeProg p with
    | none => simp [hd] at h
    | some Pd =>
      obtain ⟨P, data⟩ := Pd
      simp only [hd] at h
      split at h
      · rename_i hc
        exact ⟨P, data, decodeProg_sound hd, hc, by simpa using h⟩
      · simp at h
  · rintro ⟨P, data, rfl, hc, rfl⟩
    exact runUniv_encode P data inp t hc

/-- More time never changes a defined result of the universal evaluator. -/
theorem runUniv_mono {p inp : Word} {t t' : Nat} {out : Word} (htt : t ≤ t')
    (h : runUniv p inp t = some out) : runUniv p inp t' = some out := by
  obtain ⟨P, data, hp, hc, ho⟩ := (runUniv_eq_some_iff p inp t out).mp h
  exact (runUniv_eq_some_iff p inp t' out).mpr ⟨P, data, hp, hc.trans htt, ho⟩

/-! ## Section 2: Time-Bounded Generation and Distinguishing Complexity -/

/-- **Time-bounded generation complexity.** `CLe t x y s` states `C^t(x | y) ≤ s`: some
description of length at most `s` makes the universal evaluator output `x` from the conditional
input `y` within `t` steps. -/
def CLe (t : Nat) (x y : Word) (s : Nat) : Prop :=
  ∃ p : Word, p.length ≤ s ∧ runUniv p y t = some x

/-- The description `p` distinguishes `x` given `y` within the time bound `t`: on every candidate
`z`, the universal evaluator halts on `(z, y)` within `t (|(z, y)|)` steps, accepting exactly when
`z = x`. -/
def Distinguishes (t : Nat → Nat) (p x y : Word) : Prop :=
  ∀ z : Word, ∃ out : Word,
    runUniv p (pairWord z y) (t (pairWord z y).length) = some out ∧ wordToBool out = decide (z = x)

/-- **Sipser's time-bounded distinguishing complexity.** `CDLe t x y s` states
`CD^t(x | y) ≤ s`: some description of length at most `s` distinguishes `x` given `y` within the
time bound `t`. -/
def CDLe (t : Nat → Nat) (x y : Word) (s : Nat) : Prop :=
  ∃ p : Word, p.length ≤ s ∧ Distinguishes t p x y

/-- Generation complexity bounds are monotone in the description length and the time bound. -/
theorem CLe.mono {t t' : Nat} {x y : Word} {s s' : Nat} (h : CLe t x y s) (hs : s ≤ s')
    (ht : t ≤ t') : CLe t' x y s' := by
  obtain ⟨p, hp, hrun⟩ := h
  exact ⟨p, hp.trans hs, runUniv_mono ht hrun⟩

/-- Distinguishing complexity bounds are monotone in the description length and the time bound. -/
theorem CDLe.mono {t t' : Nat → Nat} {x y : Word} {s s' : Nat} (h : CDLe t x y s) (hs : s ≤ s')
    (ht : ∀ l, t l ≤ t' l) : CDLe t' x y s' := by
  obtain ⟨p, hp, hd⟩ := h
  refine ⟨p, hp.trans hs, fun z => ?_⟩
  obtain ⟨out, hrun, hout⟩ := hd z
  exact ⟨out, runUniv_mono (ht _) hrun, hout⟩

/-- A description distinguishes at most one word. -/
theorem Distinguishes.unique {t : Nat → Nat} {p x x' y : Word} (h : Distinguishes t p x y)
    (h' : Distinguishes t p x' y) : x = x' := by
  obtain ⟨out, hrun, hout⟩ := h x
  obtain ⟨out', hrun', hout'⟩ := h' x
  rw [hrun] at hrun'
  have heq : out = out' := Option.some.inj hrun'
  rw [← heq, hout] at hout'
  simpa using hout'

/-- A description generates at most one word. -/
theorem runUniv_generates_unique {p y x x' : Word} {t : Nat} (h : runUniv p y t = some x)
    (h' : runUniv p y t = some x') : x = x' := by
  rw [h] at h'
  exact Option.some.inj h'

/-! ## Section 3: `CD^{t + O(n)}(x | y) ≤ C^t(x | y) + O(1)` -/

/-- The distinguisher obtained from a generator `P`: on input `(data, (z, y))`, runs `P` on
`(data, y)` and compares its output with the candidate `z`. -/
def distProg (P : WordProg) : WordProg :=
  .eqW (.comp .fst .snd) (.comp P (.pair .fst (.comp .snd .snd)))

/-- The distinguisher's code is exactly `52` bits longer than the generator's code. -/
theorem encodeProg_distProg_length (P : WordProg) :
    (encodeProg (distProg P)).length = (encodeProg P).length + 52 := by
  simp only [distProg, encodeProg, List.length_append, List.length_cons, List.length_nil,
    unary_length]
  omega

/-- The distinguisher outputs the truth value of `z = P (data, y)`. -/
theorem eval_distProg (P : WordProg) (data z y : Word) :
    (distProg P).eval (pairWord data (pairWord z y)) =
      [decide (z = P.eval (pairWord data y))] := by
  simp [distProg]

/-- The distinguisher's running time is the generator's running time plus a linear overhead. -/
theorem cost_distProg_le (P : WordProg) (data z y : Word) :
    (distProg P).cost (pairWord data (pairWord z y)) ≤
      P.cost (pairWord data y) + 8 * data.length + 6 * (pairWord z y).length + 16 := by
  simp only [distProg, WordProg.cost, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    pairWord_length]
  omega

/-- **`CD ≤ C + O(1)` (Sipser 1983).** Every generator yields a distinguisher: if
`C^t(x | y) ≤ s`, then `CD^{t'}(x | y) ≤ s + 52` for the time bound
`t' (l) = t + 6 * l + 8 * s + 16`, which exceeds `t` only by a term linear in the input length
and the description length. -/
theorem sipser83_cd_le_c_plus_const {t : Nat} {x y : Word} {s : Nat} (h : CLe t x y s) :
    CDLe (fun l => t + 6 * l + 8 * s + 16) x y (s + 52) := by
  obtain ⟨p, hp, hrun⟩ := h
  obtain ⟨P, data, rfl, hc, rfl⟩ := (runUniv_eq_some_iff p y t x).mp hrun
  rw [List.length_append] at hp
  refine ⟨encodeProg (distProg P) ++ data, ?_, fun z => ?_⟩
  · rw [List.length_append, encodeProg_distProg_length]
    omega
  · refine ⟨[decide (z = P.eval (pairWord data y))], ?_, by simp⟩
    rw [← eval_distProg]
    apply runUniv_encode
    have hcost := cost_distProg_le P data z y
    show (distProg P).cost (pairWord data (pairWord z y)) ≤
      t + 6 * (pairWord z y).length + 8 * s + 16
    omega

/-! ## Section 4: Incompressibility -/

/-- The finite set of all binary words of length less than `n`. -/
def wordsLt : Nat → Finset Word
  | 0 => ∅
  | n + 1 =>
    insert [] ((wordsLt n).image (List.cons false) ∪ (wordsLt n).image (List.cons true))

/-- Every word of length less than `n` belongs to `wordsLt n`. -/
theorem mem_wordsLt : ∀ (n : Nat) (w : Word), w.length < n → w ∈ wordsLt n
  | 0, _, h => by omega
  | n + 1, [], _ => by simp [wordsLt]
  | n + 1, b :: w, h => by
    have ih := mem_wordsLt n w (by simpa using h)
    cases b <;> simp [wordsLt, ih]

/-- There are fewer than `2 ^ n` binary words of length less than `n`. -/
theorem card_wordsLt_lt (n : Nat) : (wordsLt n).card < 2 ^ n := by
  induction n with
  | zero => simp [wordsLt]
  | succ n ih =>
    have h1 := Finset.card_insert_le ([] : Word)
      ((wordsLt n).image (List.cons false) ∪ (wordsLt n).image (List.cons true))
    have h2 := Finset.card_union_le ((wordsLt n).image (List.cons false))
      ((wordsLt n).image (List.cons true))
    have h3 := Finset.card_image_le (s := wordsLt n) (f := List.cons false)
    have h4 := Finset.card_image_le (s := wordsLt n) (f := List.cons true)
    rw [pow_succ]
    simp only [wordsLt]
    omega

/-- **Incompressibility for distinguishing complexity (Sipser 1983).** For every time bound `t`,
every conditional input `y`, and every length `n`, some word `x` of length `n` has
`CD^t(x | y) ≥ n`: no description shorter than `n` distinguishes it. The proof is the counting
argument: fewer than `2 ^ n` descriptions are shorter than `n`, and each distinguishes at most
one word. -/
theorem sipser83_cd_incompressible_exists (t : Nat → Nat) (y : Word) (n : Nat) :
    ∃ x : Word, x.length = n ∧ ∀ s : Nat, s < n → ¬ CDLe t x y s := by
  by_contra hno
  push Not at hno
  have hex : ∀ xf : BinVec n, ∃ p : Word, p.length < n ∧ Distinguishes t p (List.ofFn xf) y := by
    intro xf
    obtain ⟨s, hs, p, hp, hd⟩ := hno (List.ofFn xf) (by simp)
    exact ⟨p, by omega, hd⟩
  choose f hf using hex
  have hinj : Set.InjOn f ((Finset.univ : Finset (BinVec n)) : Set (BinVec n)) := by
    intro a _ b _ hab
    have hb := (hf b).2
    rw [← hab] at hb
    exact List.ofFn_injective ((hf a).2.unique hb)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) (t := wordsLt n) f
    (fun a _ => Finset.mem_coe.mpr (mem_wordsLt n _ (hf a).1)) hinj
  rw [Finset.card_univ, card_binVec] at hcard
  have hlt := card_wordsLt_lt n
  omega

/-- **Incompressibility for generation complexity.** For every time bound, conditional input, and
length `n`, some word of length `n` has `C^t(x | y) ≥ n`. -/
theorem sipser83_c_incompressible_exists (t : Nat) (y : Word) (n : Nat) :
    ∃ x : Word, x.length = n ∧ ∀ s : Nat, s < n → ¬ CLe t x y s := by
  by_contra hno
  push Not at hno
  have hex : ∀ xf : BinVec n, ∃ p : Word, p.length < n ∧ runUniv p y t = some (List.ofFn xf) := by
    intro xf
    obtain ⟨s, hs, p, hp, hrun⟩ := hno (List.ofFn xf) (by simp)
    exact ⟨p, by omega, hrun⟩
  choose f hf using hex
  have hinj : Set.InjOn f ((Finset.univ : Finset (BinVec n)) : Set (BinVec n)) := by
    intro a _ b _ hab
    have hb := (hf b).2
    rw [← hab] at hb
    exact List.ofFn_injective (runUniv_generates_unique (hf a).2 hb)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) (t := wordsLt n) f
    (fun a _ => Finset.mem_coe.mpr (mem_wordsLt n _ (hf a).1)) hinj
  rw [Finset.card_univ, card_binVec] at hcard
  have hlt := card_wordsLt_lt n
  omega

/-- **Counting bound for distinguishing complexity.** Any finite set of words all of whose
elements have `CD^t(x | y) ≤ s` has fewer than `2 ^ (s + 1)` elements, because distinct words need
distinct descriptions. This is the converse of the Coding Lemma bound: small distinguishing
complexity of all elements forces the set to be small. -/
theorem sipser83_cd_counting_bound (t : Nat → Nat) (y : Word) (s : Nat) (S : Finset Word)
    (hS : ∀ x ∈ S, CDLe t x y s) : S.card < 2 ^ (s + 1) := by
  classical
  have hex : ∀ x : Word, ∃ p : Word, x ∈ S → (p.length < s + 1 ∧ Distinguishes t p x y) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨p, hp, hd⟩ := hS x hx
      exact ⟨p, fun _ => ⟨by omega, hd⟩⟩
    · exact ⟨[], fun h => absurd h hx⟩
  choose f hf using hex
  have hinj : Set.InjOn f (S : Set Word) := by
    intro a ha b hb hab
    have hb' := (hf b (Finset.mem_coe.mp hb)).2
    rw [← hab] at hb'
    exact (hf a (Finset.mem_coe.mp ha)).2.unique hb'
  have hcard := Finset.card_le_card_of_injOn (s := S) (t := wordsLt (s + 1)) f
    (fun a ha => Finset.mem_coe.mpr (mem_wordsLt (s + 1) _ (hf a (Finset.mem_coe.mp ha)).1)) hinj
  exact lt_of_le_of_lt hcard (card_wordsLt_lt (s + 1))

/-! ## Section 5: Binary Indices via Bounded Iteration -/

/-- The value of a most-significant-bit-first binary numeral. -/
def binVal (bits : Word) : Nat := bits.foldl (fun a b => 2 * a + b.toNat) 0

/-- Appending a least significant bit doubles the value and adds the bit. -/
theorem binVal_append_singleton (l : Word) (b : Bool) :
    binVal (l ++ [b]) = 2 * binVal l + b.toNat := by
  simp [binVal, List.foldl_append]

/-- The fixed-width most-significant-bit-first binary numeral of `n` with `w` bits. -/
def natBits : Nat → Nat → Word
  | 0, _ => []
  | w + 1, n => natBits w (n / 2) ++ [decide (n % 2 = 1)]

/-- A `w`-bit numeral has length `w`. -/
@[simp] theorem natBits_length (w : Nat) : ∀ n : Nat, (natBits w n).length = w := by
  induction w with
  | zero => intro n; rfl
  | succ w ih => intro n; simp [natBits, ih]

/-- The value of the `w`-bit numeral of `n` is `n` modulo `2 ^ w`. -/
theorem binVal_natBits (w : Nat) : ∀ n : Nat, binVal (natBits w n) = n % 2 ^ w := by
  induction w with
  | zero => intro n; simp [natBits, binVal, Nat.mod_one]
  | succ w ih =>
    intro n
    rw [natBits, binVal_append_singleton, ih, pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]
    have hbit : (decide (n % 2 = 1)).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    omega

/-- Numerals wide enough for `n` have value exactly `n`. -/
theorem binVal_natBits_of_lt {w n : Nat} (h : n < 2 ^ w) : binVal (natBits w n) = n := by
  rw [binVal_natBits, Nat.mod_eq_of_lt h]

/-- Reading further bits never decreases the accumulated value. -/
theorem le_foldl_binStep :
    ∀ (l : Word) (a : Nat), a ≤ l.foldl (fun a b => 2 * a + b.toNat) a
  | [], a => by simp
  | b :: l, a => by
    have ih := le_foldl_binStep l (2 * a + b.toNat)
    simp only [List.foldl_cons]
    omega

/-- The value of a prefix of a numeral is at most the value of the whole numeral. -/
theorem binVal_take_le (l : Word) (j : Nat) : binVal (l.take j) ≤ binVal l := by
  have h := le_foldl_binStep (l.drop j) (binVal (l.take j))
  have heq : binVal l = (l.drop j).foldl (fun a b => 2 * a + b.toNat) (binVal (l.take j)) := by
    unfold binVal
    rw [← List.foldl_append, List.take_append_drop]
  omega

/-- The leading bit of a word is its head, read as `false` on the empty word. -/
theorem wordToBool_eq_head (l : Word) : wordToBool l = l.head?.getD false := by
  cases l with
  | nil => rfl
  | cons b t => cases b <;> rfl

/-- The leading bit of the suffix starting at `j` is bit `j`, read as `false` out of range. -/
theorem wordToBool_drop (l : Word) (j : Nat) : wordToBool (l.drop j) = l.getD j false := by
  rw [wordToBool_eq_head, List.head?_drop, List.getD_eq_getElem?_getD]

/-- Evaluation of bounded iteration. -/
theorem WordProg.eval_iter (b c i s : WordProg) (x : Word) :
    (WordProg.iter b c i s).eval x =
      loopVal (fun j st => s.eval (pairWord x (pairWord (unary j) st))) (c.eval x).length
        (b.eval x).length ((i.eval x).take (c.eval x).length) := rfl

/-- One round of binary-to-unary conversion: on input `(x, (1^j, st))`, doubles the unary state
`st` and appends one more `true` when bit `j` of `bits x` is set. -/
def binStepProg (bits : WordProg) : WordProg :=
  .app (.app (.comp .snd .snd) (.comp .snd .snd))
    (.ite (.dropLen (.comp .fst .snd) (.comp bits .fst)) (.const [true]) (.const []))

/-- Evaluation of one conversion round. -/
theorem eval_binStepProg (bits : WordProg) (x st : Word) (j : Nat) :
    (binStepProg bits).eval (pairWord x (pairWord (unary j) st)) =
      st ++ st ++ (if (bits.eval x).getD j false = true then [true] else []) := by
  simp [binStepProg, WordProg.accepts, wordToBool_drop]

/-- **Binary-to-unary conversion by bounded iteration.** Reads the bits of `bits x` from most to
least significant, maintaining the unary value of the prefix read so far; states are clamped to
`|cap x|` bits by the semantics of `iter`. -/
def binToUnary (bits cap : WordProg) : WordProg :=
  .iter bits cap (.const []) (binStepProg bits)

/-- Doubling a unary word and optionally appending one bit gives the unary word of the updated
binary value. -/
theorem unary_double_append (v : Nat) (b : Bool) :
    unary v ++ unary v ++ (if b = true then [true] else []) = unary (2 * v + b.toNat) := by
  cases b
  · simp [unary, two_mul]
  · simp only [unary, ite_true, Bool.toNat_true]
    rw [show ([true] : Word) = List.replicate 1 true from rfl, ← List.replicate_add,
      ← List.replicate_add]
    congr 1
    omega

/-- **Correctness of `binToUnary`.** Whenever the binary value fits within the clamp, the
iteration outputs exactly its unary representation. -/
theorem eval_binToUnary (bits cap : WordProg) (x : Word)
    (h : binVal (bits.eval x) ≤ (cap.eval x).length) :
    (binToUnary bits cap).eval x = unary (binVal (bits.eval x)) := by
  have key : ∀ j : Nat, j ≤ (bits.eval x).length →
      loopVal (fun j st => (binStepProg bits).eval (pairWord x (pairWord (unary j) st)))
        (cap.eval x).length j [] = unary (binVal ((bits.eval x).take j)) := by
    intro j
    induction j with
    | zero => intro _; simp [loopVal, binVal, unary]
    | succ j ih =>
      intro hj
      have hjlt : j < (bits.eval x).length := hj
      have htake : (bits.eval x).take (j + 1) =
          (bits.eval x).take j ++ [(bits.eval x).getD j false] := by
        rw [List.take_add_one]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
      have hle : 2 * binVal ((bits.eval x).take j) + ((bits.eval x).getD j false).toNat ≤
          (cap.eval x).length := by
        rw [← binVal_append_singleton, ← htake]
        exact (binVal_take_le _ _).trans h
      rw [loopVal, ih (Nat.le_of_lt hjlt), eval_binStepProg, unary_double_append, htake,
        binVal_append_singleton]
      exact List.take_of_length_le (by simpa using hle)
  have hk := key (bits.eval x).length (le_refl _)
  rw [List.take_length] at hk
  rw [binToUnary, WordProg.eval_iter]
  simpa using hk

/-! ## Section 6: The Coding Lemma Bound on Distinguishing Complexity -/

/-- The words of length `m` accepted by the recognizer `R`, as vectors. -/
def sliceSet (R : WordProg) (m : Nat) : Finset (BinVec m) :=
  Finset.univ.filter (fun x => R.accepts (List.ofFn x) = true)

/-- The advice string for `k` hash matrices of shape `k × m`: the unary parameters `k` and `m`
followed by the flat matrix encoding. It depends only on the set, not on the distinguished
word. -/
def adviceWord {k m : Nat} (Hs : Fin k → BinMat k m) : Word :=
  pairWord (unary k) (pairWord (unary m) (encHs Hs))

/-- The data part of the description of `x`: the `k`-bit hash value of `x` under the isolating
hash map `H_i`, followed by the index `i` as a `⌈log₂ k⌉`-bit binary numeral. -/
def cdDesc {k m : Nat} (Hs : Fin k → BinMat k m) (i : Fin k) (xf : BinVec m) : Word :=
  List.ofFn (applyBinMat (Hs i) xf) ++ natBits (Nat.clog 2 k) i.val

/-- The data part has length exactly `k + ⌈log₂ k⌉`. -/
@[simp] theorem cdDesc_length {k m : Nat} (Hs : Fin k → BinMat k m) (i : Fin k)
    (xf : BinVec m) : (cdDesc Hs i xf).length = k + Nat.clog 2 k := by
  simp [cdDesc]

/-- On input `(data, (z, y))`: the candidate `z`. -/
def cdZ : WordProg := .comp .fst .snd

/-- On input `(data, (z, (1^k, (1^m, hb))))`: the unary parameter `1^k`. -/
def cdK : WordProg := .comp .fst (.comp .snd .snd)

/-- On input `(data, (z, (1^k, (1^m, hb))))`: the unary parameter `1^m`. -/
def cdM : WordProg := .comp .fst (.comp .snd (.comp .snd .snd))

/-- On input `(data, (z, (1^k, (1^m, hb))))`: the flat hash matrix encoding `hb`. -/
def cdHB : WordProg := .comp .snd (.comp .snd (.comp .snd .snd))

/-- On input `(data, (z, y))`: the target hash value, i.e. the first `k` bits of `data`. -/
def cdA : WordProg := .takeLen cdK .fst

/-- On input `(data, (z, y))`: the unary hash index, converted from the binary numeral that
follows the first `k` bits of `data`. -/
def cdIdx : WordProg := binToUnary (.dropLen cdK .fst) cdK

/-- On input `((data, (z, y)), 1^r)`: row `r` of the selected hash matrix. -/
def cdRowProg : WordProg :=
  .takeLen (.comp cdM .fst)
    (.dropLen
      (.app (.mulLen (.comp cdIdx .fst) (.mulLen (.comp cdK .fst) (.comp cdM .fst)))
        (.mulLen .snd (.comp cdM .fst)))
      (.comp cdHB .fst))

/-- On input `((data, (z, y)), 1^r)`: accepts when output bit `r` of the selected hash map on `z`
differs from bit `r` of the target hash value. -/
def cdMismatch : WordProg :=
  .notB (.eqW (.dot cdRowProg (.comp cdZ .fst))
    (.takeLen (.const [true]) (.dropLen .snd (.comp cdA .fst))))

/-- **The fixed distinguisher for the recognizer `R`.** On input `(data, (z, y))` with advice
`y = (1^k, (1^m, hb))`, accepts exactly when `z` has length `m`, `R` accepts `z`, and the
selected hash map sends `z` to the target hash value stored in `data`. -/
def cdProg (R : WordProg) : WordProg :=
  .andB (.eqW (.ones cdZ) cdM) (.andB (.comp R cdZ) (.notB (.countIdx cdK cdMismatch)))

/-- Two unary words are equal exactly when their lengths are equal. -/
@[simp] theorem unary_eq_unary_iff (a b : Nat) : unary a = unary b ↔ a = b := by
  constructor
  · intro h
    have hl := congrArg List.length h
    simpa using hl
  · rintro rfl
    rfl

/-- Evaluation of `cdZ`. -/
@[simp] theorem eval_cdZ (data z y : Word) : cdZ.eval (pairWord data (pairWord z y)) = z := by
  simp [cdZ]

/-- Evaluation of `cdK`. -/
@[simp] theorem eval_cdK (data z a rest : Word) :
    cdK.eval (pairWord data (pairWord z (pairWord a rest))) = a := by
  simp [cdK]

/-- Evaluation of `cdM`. -/
@[simp] theorem eval_cdM (data z a b hb : Word) :
    cdM.eval (pairWord data (pairWord z (pairWord a (pairWord b hb)))) = b := by
  simp [cdM]

/-- Evaluation of `cdHB`. -/
@[simp] theorem eval_cdHB (data z a b hb : Word) :
    cdHB.eval (pairWord data (pairWord z (pairWord a (pairWord b hb)))) = hb := by
  simp [cdHB]

/-- Evaluation of `cdA`. -/
@[simp] theorem eval_cdA (data z a rest : Word) :
    cdA.eval (pairWord data (pairWord z (pairWord a rest))) = data.take a.length := by
  simp [cdA]

/-- Evaluation of `cdIdx`, provided the binary index fits within the clamp `k`. -/
theorem eval_cdIdx (data z a rest : Word) (h : binVal (data.drop a.length) ≤ a.length) :
    cdIdx.eval (pairWord data (pairWord z (pairWord a rest))) =
      unary (binVal (data.drop a.length)) := by
  have hb : (WordProg.dropLen cdK .fst).eval (pairWord data (pairWord z (pairWord a rest))) =
      data.drop a.length := by simp
  have hc : cdK.eval (pairWord data (pairWord z (pairWord a rest))) = a := by simp
  rw [cdIdx, eval_binToUnary _ _ _ (by rw [hb, hc]; exact h), hb]

/-- Exact acceptance behavior of the fixed distinguisher at the word level. -/
theorem accepts_cdProg (R : WordProg) (data z hb : Word) (k m : Nat)
    (h : binVal (data.drop k) ≤ k) :
    (cdProg R).accepts (pairWord data (pairWord z (pairWord (unary k) (pairWord (unary m) hb)))) =
      (decide (z.length = m) && (R.accepts z &&
        !(List.range k).any (fun r =>
          !decide ([wordDot (rowWord hb k m (binVal (data.drop k)) r) z] =
            ((data.take k).drop r).take 1)))) := by
  have hidx := eval_cdIdx data z (unary k) (pairWord (unary m) hb) (by simpa using h)
  simp only [unary_length] at hidx
  simp only [cdProg, cdMismatch, cdRowProg, rowWord, WordProg.accepts_andB, WordProg.accepts_eqW,
    WordProg.accepts_notB, WordProg.accepts_countIdx, WordProg.accepts_comp,
    WordProg.eval_ones, WordProg.eval_comp, WordProg.eval_fst, WordProg.eval_snd,
    WordProg.eval_takeLen, WordProg.eval_dropLen, WordProg.eval_app, WordProg.eval_mulLen,
    WordProg.eval_const, WordProg.eval_dot, fstWord_pairWord, sndWord_pairWord,
    eval_cdZ, eval_cdK, eval_cdM, eval_cdHB, eval_cdA, hidx, unary_length, unary_eq_unary_iff,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  rfl

/-- A word of exactly `n` bits is unchanged by normalization to `n` bits. -/
theorem fitWord_of_length_eq {n : Nat} {w : Word} (h : w.length = n) : fitWord n w = w := by
  unfold fitWord
  rw [← h]
  simp

/-- Every word of length `m` is the word encoding of a vector. -/
theorem exists_ofFn_of_length {m : Nat} {z : Word} (h : z.length = m) :
    ∃ zf : BinVec m, z = List.ofFn zf :=
  ⟨fun j => z.getD j.val false, by rw [← fitWord_eq_ofFn, fitWord_of_length_eq h]⟩

/-- Reading one bit of a word encoding at an in-range position. -/
theorem ofFn_drop_take_one {n : Nat} (f : Fin n → Bool) (r : Fin n) :
    ((List.ofFn f).drop r.val).take 1 = [f r] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, List.length_cons,
      List.length_nil]
    have := r.isLt
    omega
  · intro i h1 h2
    have hi : i = 0 := by
      simp only [List.length_cons, List.length_nil] at h2
      omega
    subst hi
    simp

/-- **The fixed distinguisher accepts exactly the described word.** If `H_i` isolates `x` within
the slice of `R` at length `m`, then on the description data `cdDesc Hs i x` and the advice
`adviceWord Hs`, the program `cdProg R` accepts a candidate `z` exactly when `z` is the word
encoding of `x`. -/
theorem cdProg_accepts_iff (R : WordProg) {k m : Nat} (Hs : Fin k → BinMat k m) (i : Fin k)
    (xf : BinVec m) (hx : xf ∈ sliceSet R m) (hiso : Isolates (Hs i) (sliceSet R m) xf)
    (z : Word) :
    (cdProg R).accepts (pairWord (cdDesc Hs i xf) (pairWord z (adviceWord Hs))) =
      decide (z = List.ofFn xf) := by
  have htake : (cdDesc Hs i xf).take k = List.ofFn (applyBinMat (Hs i) xf) := by
    simp [cdDesc]
  have hdrop : (cdDesc Hs i xf).drop k = natBits (Nat.clog 2 k) i.val := by
    simp [cdDesc]
  have hval : binVal ((cdDesc Hs i xf).drop k) = i.val := by
    rw [hdrop]
    exact binVal_natBits_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by norm_num) k))
  have hle : binVal ((cdDesc Hs i xf).drop k) ≤ k := by
    rw [hval]
    exact Nat.le_of_lt i.isLt
  rw [adviceWord, accepts_cdProg R _ z _ k m hle, hval, htake]
  by_cases hz : z.length = m
  · obtain ⟨zf, rfl⟩ := exists_ofFn_of_length hz
    have hrows : ∀ r : Fin k,
        wordDot (rowWord (encHs Hs) k m i.val r.val) (List.ofFn zf) =
          applyBinMat (Hs i) zf r := by
      intro r
      rw [wordDot_rowWord]
      have hdec := congrFun (congrFun (decHs_encHs Hs) i) r
      unfold decHs at hdec
      rw [hdec]
      rfl
    have hany : (List.range k).any (fun r =>
        !decide ([wordDot (rowWord (encHs Hs) k m i.val r) (List.ofFn zf)] =
          ((List.ofFn (applyBinMat (Hs i) xf)).drop r).take 1)) = true ↔
        applyBinMat (Hs i) zf ≠ applyBinMat (Hs i) xf := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨r, hr, hne⟩ heq
        have hrk : r < k := List.mem_range.mp hr
        have h1 := hrows ⟨r, hrk⟩
        have h2 := ofFn_drop_take_one (applyBinMat (Hs i) xf) ⟨r, hrk⟩
        simp only at h1 h2
        rw [h1, h2, heq] at hne
        simp at hne
      · intro hne
        obtain ⟨r, hr⟩ : ∃ r : Fin k, applyBinMat (Hs i) zf r ≠ applyBinMat (Hs i) xf r := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        refine ⟨r.val, List.mem_range.mpr r.isLt, ?_⟩
        rw [hrows r, ofFn_drop_take_one (applyBinMat (Hs i) xf) r]
        simpa using hr
    by_cases hzx : zf = xf
    · subst hzx
      have hR : R.accepts (List.ofFn zf) = true := by simpa [sliceSet] using hx
      have hnone : (List.range k).any (fun r =>
          !decide ([wordDot (rowWord (encHs Hs) k m i.val r) (List.ofFn zf)] =
            ((List.ofFn (applyBinMat (Hs i) zf)).drop r).take 1)) = false := by
        rw [Bool.eq_false_iff, Ne, hany]
        simp
      simp [hR, hnone]
    · have hne : List.ofFn zf ≠ List.ofFn xf := fun h => hzx (List.ofFn_injective h)
      by_cases hR : R.accepts (List.ofFn zf) = true
      · have hzS : zf ∈ sliceSet R m := by simpa [sliceSet] using hR
        have hcol : applyBinMat (Hs i) zf ≠ applyBinMat (Hs i) xf :=
          fun heq => hzx (hiso.eq_of_apply_eq hzS heq)
        have hsome := hany.mpr hcol
        simp [hR, hsome, hne]
      · have hR' : R.accepts (List.ofFn zf) = false := by simpa using hR
        simp [hR', hne]
  · have hne : z ≠ List.ofFn xf := by
      intro h
      apply hz
      rw [h]
      simp
    simp [hz, hne]

/-- **Flagship Theorem 2 (Sipser 1983, Coding Lemma bound on `CD`).** Let `R` be any word program
(a polynomial-time recognizer). There are a polynomial time bound `T` and a constant `c₀`,
depending only on `R`, such that for every length `m` and every `k` with
`|{x ∈ {0,1}^m | R accepts x}| ≤ 2 ^ (k - 1)`, some family `Hs` of `k` linear hash maps isolates
that set, and relative to the advice string encoding `Hs`, every accepted word `x` of length `m`
has `CD^T(x | advice) ≤ k + ⌈log₂ k⌉ + c₀`. -/
theorem sipser83_coding_lemma_cd_upper_bound (R : WordProg) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ m k : Nat, 2 * (sliceSet R m).card ≤ 2 ^ k →
      ∃ Hs : Fin k → BinMat k m, FamilyIsolates Hs (sliceSet R m) ∧
        ∀ xf ∈ sliceSet R m,
          CDLe (fun l => T.eval l) (List.ofFn xf) (adviceWord Hs) (k + Nat.clog 2 k + c₀) := by
  obtain ⟨Tc, hTc⟩ := (cdProg R).exists_clock
  refine ⟨Tc.comp ⟨6, 1⟩, (encodeProg (cdProg R)).length, fun m k hS => ?_⟩
  obtain ⟨Hs, hHs⟩ := sipser83_coding_lemma (sliceSet R m) hS
  refine ⟨Hs, hHs, fun xf hx => ?_⟩
  obtain ⟨i, hi⟩ := hHs xf hx
  refine ⟨encodeProg (cdProg R) ++ cdDesc Hs i xf, ?_, fun z => ?_⟩
  · rw [List.length_append, cdDesc_length]
    omega
  · refine ⟨(cdProg R).eval (pairWord (cdDesc Hs i xf) (pairWord z (adviceWord Hs))), ?_,
      cdProg_accepts_iff R Hs i xf hx hi z⟩
    apply runUniv_encode
    refine (hTc _).trans (PolyBound.comp_le ?_)
    have hclog : Nat.clog 2 k ≤ k := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
    simp only [PolyBound.eval, pairWord_length, cdDesc_length, adviceWord, unary_length, pow_one]
    omega

/-- **Distinguishing complexity measures set size.** For the slice of a recognizer `R` at length
`m`, relative to the hash-family advice: every element has distinguishing complexity at most
`k + ⌈log₂ k⌉ + c₀` whenever the slice has at most `2 ^ (k - 1)` elements (Coding Lemma), and
conversely any uniform bound `s` on the distinguishing complexity of all elements forces the
slice to have fewer than `2 ^ (s + 1)` elements (counting). -/
theorem sipser83_cd_size_sandwich (R : WordProg) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ m k : Nat, 2 * (sliceSet R m).card ≤ 2 ^ k →
      ∃ Hs : Fin k → BinMat k m,
        (∀ xf ∈ sliceSet R m,
          CDLe (fun l => T.eval l) (List.ofFn xf) (adviceWord Hs) (k + Nat.clog 2 k + c₀)) ∧
        (∀ s : Nat,
          (∀ xf ∈ sliceSet R m, CDLe (fun l => T.eval l) (List.ofFn xf) (adviceWord Hs) s) →
            (sliceSet R m).card < 2 ^ (s + 1)) := by
  obtain ⟨T, c₀, hT⟩ := sipser83_coding_lemma_cd_upper_bound R
  refine ⟨T, c₀, fun m k hS => ?_⟩
  obtain ⟨Hs, _, hHs⟩ := hT m k hS
  refine ⟨Hs, hHs, fun s hs => ?_⟩
  have hcount := sipser83_cd_counting_bound (fun l => T.eval l) (adviceWord Hs) s
    ((sliceSet R m).image List.ofFn) (by
      intro x hx
      obtain ⟨xf, hxf, rfl⟩ := Finset.mem_image.mp hx
      exact hs xf hxf)
  rwa [Finset.card_image_of_injective _ List.ofFn_injective] at hcount

/-! ## Section 7: Sharpness and Kernel-Checked Witnesses -/

/-- **Flagship Theorem 3 (pigeonhole threshold sharpness).** A single linear hash map with `k`
output bits never isolates all of a set of `2 ^ k + 1` vectors, and `k` such maps never isolate a
set of `k * 2 ^ k + 1` vectors. -/
theorem single_hash_and_k_hash_sharpness (m k : Nat) :
    (∀ S : Finset (BinVec m), S.card = 2 ^ k + 1 →
      ∀ H : BinMat k m, ¬ ∀ x ∈ S, Isolates H S x) ∧
    (∀ S : Finset (BinVec m), S.card = k * 2 ^ k + 1 →
      ∀ Hs : Fin k → BinMat k m, ¬ FamilyIsolates Hs S) := by
  refine ⟨fun S hS H hall => ?_, fun S hS Hs => sipser83_large_set_collision S (by omega) Hs⟩
  have hfilter : S.filter (fun x => Isolates H S x) = S := Finset.filter_true_of_mem hall
  have hle := card_isolated_le H S
  rw [hfilter] at hle
  omega

/-- The identity matrix of dimension `k`. -/
def idMat (k : Nat) : BinMat k k := fun r j => decide (j = r)

/-- The identity matrix acts as the identity map. -/
theorem applyBinMat_idMat {k : Nat} (x : BinVec k) : applyBinMat (idMat k) x = x := by
  funext r
  have hfun : (fun j : Fin k => idMat k r j && x j) = fun j => if j = r then x r else false := by
    funext j
    by_cases h : j = r
    · simp [idMat, h]
    · simp [idMat, h]
  unfold applyBinMat dotBit
  rw [hfun, xorSum_single]

/-- **The single-hash threshold is attained.** The identity matrix isolates every element of the
full cube of `2 ^ k` vectors, so the bound `2 ^ k` in `card_isolated_le` cannot be improved. -/
theorem single_hash_threshold_attained (k : Nat) :
    (Finset.univ : Finset (BinVec k)).card = 2 ^ k ∧
      ∀ x ∈ (Finset.univ : Finset (BinVec k)), Isolates (idMat k) Finset.univ x := by
  refine ⟨by rw [Finset.card_univ, card_binVec], fun x _ y _ hne heq => ?_⟩
  rw [applyBinMat_idMat, applyBinMat_idMat] at heq
  exact hne heq.symm

/-- **The zero matrix isolates nothing.** Whenever the set has at least two elements, the
all-`false` matrix fails to isolate every one of them: a degenerate hash map is useless. -/
theorem zeroMat_isolates_none {k m : Nat} (S : Finset (BinVec m)) (hS : 2 ≤ S.card) :
    ∀ x ∈ S, ¬ Isolates (zeroMat k m) S x := by
  intro x _ hiso
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
  exact hiso y hy hne (by simp)

/-- A family consisting only of zero matrices fails to isolate any set with at least two
elements. -/
theorem zero_family_not_isolates {l k m : Nat} (S : Finset (BinVec m)) (hS : 2 ≤ S.card) :
    ¬ FamilyIsolates (fun _ : Fin l => zeroMat k m) S := by
  intro h
  obtain ⟨x, hx⟩ : ∃ x, x ∈ S := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := h x hx
  exact zeroMat_isolates_none S hS x hx hi

/-- The vector of dimension `m` whose coordinates are the binary digits of `n`. -/
def vecOfNat (m n : Nat) : BinVec m := fun j => n.testBit j.val

/-- The `k × m` matrix whose entries, read row by row, are the binary digits of `n`. -/
def matOfNat (k m n : Nat) : BinMat k m := fun r j => n.testBit (r.val * m + j.val)

/-- **Kernel-checked collision count (`m = 3`, `k = 2`).** Evaluating the finite set of all
`2 × 3` matrices directly, exactly `16` of the `64` matrices collide the unit vectors `e_0` and
`e_1` of `GF(2)^3`: the exact ratio `1 / 4 = 2 ^ (-k)`. -/
theorem witness_collision_count :
    (collideSet 2 (vecOfNat 3 1) (vecOfNat 3 2)).card = 16 ∧ Fintype.card (BinMat 2 3) = 64 := by
  decide

/-- The kernel-checked count agrees with the general formula of `card_binMat_collide`:
`2 ^ (k * m - k)` at `k = 2`, `m = 3`. -/
theorem witness_collision_count_matches_formula :
    (collideSet 2 (vecOfNat 3 1) (vecOfNat 3 2)).card = 2 ^ (2 * 3 - 2) :=
  card_binMat_collide (by decide)

/-- The same count obtained by listing matrices through their `6`-bit patterns `matOfNat 2 3 n`
for `n < 64`. Exhaustiveness of this listing is not proved separately; it is covered by
`witness_collision_count`, which ranges over the full finite type of matrices. -/
theorem witness_collision_count_enumerated :
    ((List.range 64).filter (fun n =>
      decide (applyBinMat (matOfNat 2 3 n) (vecOfNat 3 1) =
        applyBinMat (matOfNat 2 3 n) (vecOfNat 3 2)))).length = 16 := by
  decide

/-- A concrete three-element set of vectors in `GF(2)^4`: the unit vectors `e_0`, `e_1`, `e_2`. -/
def witnessS3 : Finset (BinVec 4) := {vecOfNat 4 1, vecOfNat 4 2, vecOfNat 4 4}

/-- A concrete pair of `2 × 4` matrices: the first has rows `e_0` and `e_1`, the second is zero. -/
def witnessHs : Fin 2 → BinMat 2 4 := fun i => if i = 0 then matOfNat 2 4 33 else zeroMat 2 4

/-- **Kernel-checked isolation witness.** The explicit pair `witnessHs` isolates the explicit
three-element set `witnessS3` (here `|S| = 3 > 2 ^ (k - 1) = 2`, so isolation can succeed even
slightly beyond the guarantee of the Coding Lemma). -/
theorem witness_three_isolated : FamilyIsolates witnessHs witnessS3 := by
  decide

/-- A concrete nine-element set of vectors in `GF(2)^4`: the binary numerals of `0, …, 8`. -/
def witnessS9 : Finset (BinVec 4) := (Finset.range 9).image (vecOfNat 4)

/-- The set `witnessS9` has exactly nine elements. -/
theorem witnessS9_card : witnessS9.card = 9 := by
  decide

/-- **Kernel-checked large-set witness.** Since `9 > 2 * 2 ^ 2 = 8`, no pair of `2 × 4` matrices
isolates `witnessS9`; for the explicit pair `witnessHs` the failure is additionally confirmed by
direct evaluation. -/
theorem witness_nine_not_isolated :
    (∀ Hs : Fin 2 → BinMat 2 4, ¬ FamilyIsolates Hs witnessS9) ∧
      ¬ FamilyIsolates witnessHs witnessS9 := by
  refine ⟨fun Hs => sipser83_large_set_collision witnessS9 (by rw [witnessS9_card]; norm_num) Hs,
    by decide⟩

/-- **Kernel-checked universal evaluator run.** The `7`-bit description consisting of the code of
the constant program for `10` generates the word `10` from the empty conditional input within
`3` steps. -/
theorem witness_runUniv_const :
    (encodeProg (.const [true, false])).length = 7 ∧
      runUniv (encodeProg (.const [true, false])) [] 3 = some [true, false] := by
  decide

/-- A concrete generation-complexity bound and the distinguishing-complexity bound it implies
through `sipser83_cd_le_c_plus_const`. -/
theorem witness_c_and_cd_bounds :
    CLe 3 [true, false] [] 7 ∧ CDLe (fun l => 3 + 6 * l + 8 * 7 + 16) [true, false] [] (7 + 52) := by
  have hC : CLe 3 [true, false] [] 7 :=
    ⟨encodeProg (.const [true, false]), by decide, by decide⟩
  exact ⟨hC, sipser83_cd_le_c_plus_const hC⟩

/-- **Kernel-checked binary index conversion.** The `3`-bit numeral of `5` is `101`, and the
bounded-iteration program `binToUnary` converts it to the unary word `11111`. -/
theorem witness_binToUnary :
    natBits 3 5 = [true, false, true] ∧ binVal [true, false, true] = 5 ∧
      (binToUnary .id (.const (unary 8))).eval [true, false, true] = unary 5 := by
  decide

end PNP.Sipser83
