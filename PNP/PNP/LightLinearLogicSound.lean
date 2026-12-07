/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LightLinearLogicTokens
import PNP.HeytingFPBinaryBridge

/-!
# Soundness Primitives of Second-Order Light Linear Logic (`LLL2 → FP`, Part 1)

This module establishes the binary-word encoding of the 17-constructor `LLLTok` alphabet and
proves `CorePolyTimeFn` membership plus bit-length bounds for all primitive preorder Polish token
operations (`splitSubtreeW`, `splitManySubtreesW`, `pushChildDepthsW`, `mapVarTokW`, `shiftTokW`,
`substGenTokW`, `findParaBoxTokW`, `contractHead0TokW`) needed for `LLL2 ⊆ FP` (building on
Girard 1998, Asperti–Roversi 2002, Olivier Laurent's Coq `Yalla` style, and Yves Lafont 2004).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LightLinearLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Unary-Payload `Word` Encoding and `CorePolyTimeFn` Token Primitives -/

/-- Unary natural-number encoding `encNat n := List.replicate n true`. -/
def encNat (n : Nat) : Word := List.replicate n true

/-- 5-bit fixed tag encoding for the 17 `LLLTok` constructors (`0 .. 16`). -/
def encTag5 : Nat → Word
  | 0 => [false, false, false, false, false]
  | 1 => [false, false, false, false, true]
  | 2 => [false, false, false, true, false]
  | 3 => [false, false, false, true, true]
  | 4 => [false, false, true, false, false]
  | 5 => [false, false, true, false, true]
  | 6 => [false, false, true, true, false]
  | 7 => [false, false, true, true, true]
  | 8 => [false, true, false, false, false]
  | 9 => [false, true, false, false, true]
  | 10 => [false, true, false, true, false]
  | 11 => [false, true, false, true, true]
  | 12 => [false, true, true, false, false]
  | 13 => [false, true, true, false, true]
  | 14 => [false, true, true, true, false]
  | 15 => [false, true, true, true, true]
  | _ => [true, false, false, false, false]

/-- Tag code (`0 .. 16`) of an `LLLTok` constructor. -/
def LLLTok.tag : LLLTok → Nat
  | .var _ => 0
  | .unitVal => 1
  | .letUnit => 2
  | .lam => 3
  | .app => 4
  | .pair => 5
  | .letPair => 6
  | .inl => 7
  | .inr => 8
  | .caseSum _ => 9
  | .tLam => 10
  | .tApp => 11
  | .lightProm0 => 12
  | .lightProm1 => 13
  | .paraProm _ => 14
  | .weakenBang => 15
  | .contractBang => 16

/-- Unary-payload binary-word encoding of a single token: 5-bit tag followed by `encNat payload`. -/
def encTok (tok : LLLTok) : Word := encTag5 tok.tag ++ encNat tok.payload

/-- Right-nested `pairWord` list encoding for lists of `Word`s (`[]` encodes `[]`). -/
def encWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encWordList ws)

/-- Binary-word encoding of a preorder Polish `LLLTok` stream. -/
def encTokList (ts : List LLLTok) : Word := encWordList (ts.map encTok)

/-- Binary-word encoding of a list of preorder Polish token streams. -/
def encTokListList (tss : List (List LLLTok)) : Word := encWordList (tss.map encTokList)

/-- Binary-word encoding of an `Option Nat` depth-stack entry (`none => []`, `some n => true :: encNat n`). -/
def encOptNat : Option Nat → Word
  | none => []
  | some n => true :: encNat n

/-- Binary-word encoding of an `Option Bool` decoder tag (`none => []`, `some b => [b]`). -/
def encOptBool : Option Bool → Word
  | none => []
  | some b => [b]

/-- Bit-length bound `2 * |fstWord z| + |sndWord z| ≤ |z|` for unpairing a `Word`. -/
theorem pairWord_decomp_le (z : Word) :
    2 * (fstWord z).length + (sndWord z).length ≤ z.length := by
  unfold fstWord sndWord unpairWord
  rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
  · simp
  · have hz := SATCertificate.parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [Option.getD_some, List.length_take, List.length_drop]
      rw [hz, List.length_append, SATCertificate.unary_length]
      omega
    · simp

/-- Strict bit-length decrease on unpairing a non-empty `Word`. -/
theorem pairWord_decomp_lt {z : Word} (hz : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  unfold fstWord sndWord unpairWord
  rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
  · cases z with
    | nil => exact absurd rfl hz
    | cons _ _ => simp
  · have hz' := SATCertificate.parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [Option.getD_some, List.length_take, List.length_drop]
      rw [hz', List.length_append, SATCertificate.unary_length]
      omega
    · cases z with
      | nil => exact absurd rfl hz
      | cons _ _ => simp

/-- List length is bounded by bit-length of its `encWordList` encoding. -/
theorem encWordList_length_ge : ∀ ws : List Word, ws.length ≤ (encWordList ws).length
  | [] => Nat.le_refl 0
  | w :: ws => by
      have ih := encWordList_length_ge ws
      simp only [List.length_cons, encWordList, pairWord_length]
      omega

/-- Every `pairWord a b` encoding is non-empty. -/
theorem pairWord_isEmpty_eq_false (a b : Word) : (pairWord a b).isEmpty = false := by
  have hp : 0 < (pairWord a b).length := by
    rw [pairWord_length]
    omega
  cases h : pairWord a b with
  | nil =>
      rw [h] at hp
      cases hp
  | cons _ _ => rfl

/-- Cons decomposition equation `encTokList (tok :: ts) = pairWord (encTok tok) (encTokList ts)`. -/
theorem encTokList_cons_eq (tok : LLLTok) (ts : List LLLTok) :
    encTokList (tok :: ts) = pairWord (encTok tok) (encTokList ts) := rfl

/-- Bit-length of `encTok tok` equals `5 + tok.payload`. -/
theorem encTok_length (tok : LLLTok) : (encTok tok).length = 5 + tok.payload := by
  cases tok <;> simp [encTok, LLLTok.tag, LLLTok.payload, encTag5, encNat] <;> omega

private theorem encTokList_length_le_bound :
    ∀ (ts : List LLLTok) (M : Nat), (∀ tok ∈ ts, tok.payload ≤ M) →
      (encTokList ts).length ≤ ts.length * (11 + 2 * M)
  | [], _, _ => by simp [encTokList, encWordList]
  | tok :: ts, M, hM => by
      have h1 : tok.payload ≤ M := hM tok List.mem_cons_self
      have h2 := encTokList_length_le_bound ts M (fun t ht => hM t (List.mem_cons_of_mem tok ht))
      simp only [encTokList, List.map_cons, encWordList, pairWord_length, encTok_length,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      change 2 * (5 + tok.payload) + (encTokList ts).length + 1 ≤ _
      omega

/-- Bit-length of `encTokList (toToks t)` is bounded by `termSize t * (11 + 2 * maxNat t)`. -/
theorem encTokList_toToks_length_le (t : LLLTerm) :
    (encTokList (toToks t)).length ≤ termSize t * (11 + 2 * maxNat t) := by
  rw [← toToks_length_all.1 t]
  exact encTokList_length_le_bound (toToks t) (maxNat t) (toToks_payload_le_all.1 t)

/-- Token count is bounded by encoded word bit-length: `ts.length ≤ (encTokList ts).length`. -/
theorem toToks_len_le_encTokList (ts : List LLLTok) : ts.length ≤ (encTokList ts).length := by
  have h := encWordList_length_ge (ts.map encTok)
  simpa [encTokList] using h

private theorem foldl_const_eq_iterate {α β : Type} (f : α → α) (xs : List β) (a : α) :
    xs.foldl (fun acc _ => f acc) a = Nat.iterate f xs.length a := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ tl ih => rw [List.foldl_cons, List.length_cons, Function.iterate_succ_apply, ih]

/-- Environment-passing bounded iteration combinator in `CorePolyTimeFn`. -/
theorem core_iter_env {xsFn initFn : Word → Word} {step : Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)))
    (P : Word → Word → Prop) (cB kB : Nat)
    (hP0 : ∀ u, P u (initFn u))
    (hPstep : ∀ u acc, P u acc → acc.length ≤ cB * (u.length + 1) ^ kB ∧ P u (step acc u)) :
    CorePolyTimeFn (fun u => Nat.iterate (fun a => step a u) (xsFn u).length (initFn u)) :=
  (core_loopBits_bounded (stepFn := fun _ acc u => step acc u) hxs hinit
    (core_comp hstep core_snd) P cB kB hP0 (fun u _ acc h => hPstep u acc h)).of_eq
    fun u => foldl_const_eq_iterate (fun a => step a u) (xsFn u) (initFn u)

private theorem core_headBit_of' {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

/-- Boolean negation combinator in `CorePolyTimeFn`. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by cases p x <;> rfl

/-- Boolean conjunction combinator in `CorePolyTimeFn`. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

/-- Boolean disjunction combinator in `CorePolyTimeFn`. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by cases p x <;> rfl

/-- Non-emptiness test combinator `[!(f x).isEmpty]` in `CorePolyTimeFn`. -/
theorem core_isNonEmpty {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [!(f x).isEmpty]) :=
  core_notBool (core_isNil_of hf)

/-- Extract the leading 5 bits of `w` (defaulting missing bits to `false`) as a 5-bit `Word`. -/
def take5W (w : Word) : Word :=
  let b0 := w.headD false
  let w1 := w.tail
  let b1 := w1.headD false
  let w2 := w1.tail
  let b2 := w2.headD false
  let w3 := w2.tail
  let b3 := w3.headD false
  let b4 := w3.tail.headD false
  [b0, b1, b2, b3, b4]

/-- Head-bit default extraction combinator `[(f x).headD false]` in `CorePolyTimeFn`. -/
theorem core_headD_bit {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_ite (core_headBit_of' hf) (core_const [true]) (core_const [false])).of_eq fun x => by
    cases f x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- Leading 5-bit tag extraction combinator `take5W` in `CorePolyTimeFn`. -/
theorem core_take5_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => take5W (f x)) := by
  let f1 := fun x => (f x).tail
  let f2 := fun x => (f1 x).tail
  let f3 := fun x => (f2 x).tail
  let f4 := fun x => (f3 x).tail
  have h1 := core_tailW_of hf
  have h2 := core_tailW_of h1
  have h3 := core_tailW_of h2
  have h4 := core_tailW_of h3
  exact (core_append (core_headD_bit hf) (core_append (core_headD_bit h1)
    (core_append (core_headD_bit h2) (core_append (core_headD_bit h3) (core_headD_bit h4))))).of_eq fun x => by
      simp [take5W]

/-- `take5W (encTok tok) = encTag5 tok.tag`. -/
theorem take5W_encTok (tok : LLLTok) : take5W (encTok tok) = encTag5 tok.tag := by
  cases tok <;> rfl

/-- Drop the 5-bit tag prefix of an encoded token to obtain its unary payload `encNat payload`. -/
def drop5W (w : Word) : Word := w.tail.tail.tail.tail.tail

/-- Unary payload extraction combinator `drop5W` in `CorePolyTimeFn`. -/
theorem core_drop5_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => drop5W (f x)) :=
  core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of hf))))

/-- `drop5W (encTok tok) = encNat tok.payload`. -/
theorem drop5W_encTok (tok : LLLTok) : drop5W (encTok tok) = encNat tok.payload := by
  cases tok <;> rfl

/-- Bit-length bound `(drop5W w).length ≤ w.length`. -/
theorem drop5W_len_le (w : Word) : (drop5W w).length ≤ w.length := by
  have ht : ∀ u : Word, u.tail.length ≤ u.length := fun u => by cases u <;> simp
  unfold drop5W
  exact Nat.le_trans (ht _) (Nat.le_trans (ht _) (Nat.le_trans (ht _) (Nat.le_trans (ht _) (ht _))))

/-- Tag comparison combinator `[take5W (f x) == encTag5 k]` in `CorePolyTimeFn`. -/
theorem core_tagEq {f : Word → Word} (hf : CorePolyTimeFn f) (k : Nat) :
    CorePolyTimeFn (fun x => [take5W (f x) == encTag5 k]) :=
  core_eq (core_take5_of hf) (core_const (encTag5 k))

private def lenUnaryStepW (acc : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (true :: out)

/-- Convert bit-length of `w` into unary `encNat w.length`. -/
def lenUnaryW (w : Word) : Word :=
  sndWord (Nat.iterate lenUnaryStepW w.length (pairWord w []))

/-- `lenUnaryW w` equals `encNat w.length`. -/
theorem lenUnaryW_eq (w : Word) : lenUnaryW w = encNat w.length := by
  suffices ∀ (xs out : Word) (n : Nat), xs.length ≤ n →
      Nat.iterate lenUnaryStepW n (pairWord xs out) = pairWord [] (encNat xs.length ++ out) by
    simpa [lenUnaryW] using congrArg sndWord (this w [] w.length (Nat.le_refl _))
  intro xs; induction xs with
  | nil =>
      intro out n _
      induction n with
      | zero => simp [encNat]
      | succ n ih => rw [Function.iterate_succ_apply]; simpa [lenUnaryStepW] using ih
  | cons b bs ih =>
      intro out n hn
      cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          simp only [lenUnaryStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          rw [ih (true :: out) n' (by simp at hn; exact hn)]
          simp [encNat, List.replicate_succ', List.append_assoc]

/-- `lenUnaryW` combinator in `CorePolyTimeFn`. -/
theorem core_lenUnaryW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => lenUnaryW (f x)) := by
  have hstep : CorePolyTimeFn lenUnaryStepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_tailW_of core_fst) (core_consBit_of core_snd true))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn lenUnaryW :=
    core_snd_of (core_iter_env (step := fun a _ => lenUnaryStepW a) core_id
      (core_pair core_id (core_const [])) (core_comp hstep core_fst)
      (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length ≤ u.length) 3 1
      (fun u => ⟨u, [], rfl, by simp⟩)
      (fun u acc ⟨rm, out, hacc, hle⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold lenUnaryStepW
        dsimp only [fstWord_pairWord, sndWord_pairWord]
        cases rm with
        | nil => exact ⟨[], out, by simp, hle⟩
        | cons _ bs => exact ⟨bs, true :: out, by simp, by simp at hle ⊢; omega⟩))
  exact core_comp hbase hf

/-- Unary natural-number subtraction on `Word`s (`a.length - b.length`). -/
def subNatW (a b : Word) : Word := Nat.iterate List.tail b.length a

/-- `subNatW` realizes subtraction on unary `encNat`. -/
theorem subNatW_encNat (a b : Nat) : subNatW (encNat a) (encNat b) = encNat (a - b) := by
  unfold subNatW encNat
  rw [List.length_replicate]
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
      rw [Function.iterate_succ_apply]
      cases a with
      | zero => simpa using ih 0
      | succ a' => simpa [Nat.succ_sub_succ] using ih a'

/-- `subNatW` combinator in `CorePolyTimeFn`. -/
theorem core_subNat {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => subNatW (fa x) (fb x)) := by
  have hbase : CorePolyTimeFn (fun u => subNatW (fstWord u) (sndWord u)) :=
    core_iter_env core_snd core_fst (core_tailW_of core_fst)
      (fun u acc => acc.length ≤ (fstWord u).length) 1 1
      (fun _ => Nat.le_refl _)
      (fun u acc h => ⟨Nat.le_trans h (Nat.le_trans (fstWord_length_le u) (by simp)),
        Nat.le_trans (by cases acc <;> simp) h⟩)
  exact (core_comp hbase (core_pair ha hb)).of_eq fun x => by simp

/-- Unary natural-number `<` comparison on `Word`s (`a.length < b.length`). -/
def ltNatW (a b : Word) : Bool := !(subNatW b a).isEmpty

/-- `ltNatW` realizes `<` on unary `encNat`. -/
theorem ltNatW_encNat (a b : Nat) : ltNatW (encNat a) (encNat b) = decide (a < b) := by
  rw [ltNatW, subNatW_encNat]
  unfold encNat
  by_cases h : a < b
  · cases hsub : b - a with
    | zero => omega
    | succ k => simp [h]
  · have hz : b - a = 0 := by omega
    rw [hz]; simp [h]

/-- `ltNatW` combinator in `CorePolyTimeFn`. -/
theorem core_ltNat {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [ltNatW (fa x) (fb x)]) :=
  core_isNonEmpty (core_subNat hb ha)

private theorem subNatW_encNat_right (a : Nat) (b : Word) :
    subNatW (encNat a) b = encNat (a - b.length) := by
  unfold subNatW
  have h : subNatW (encNat a) (encNat b.length) = encNat (a - b.length) := subNatW_encNat a b.length
  simpa [subNatW, encNat] using h

private theorem ltNatW_lenUnary_left (a b : Word) :
    ltNatW a (lenUnaryW b) = decide (a.length < b.length) := by
  rw [ltNatW, lenUnaryW_eq, subNatW_encNat_right]
  unfold encNat
  by_cases h : a.length < b.length
  · cases hsub : b.length - a.length with
    | zero => omega
    | succ k => simp [h]
  · have hz : b.length - a.length = 0 := by omega
    rw [hz]; simp [h]

/-- Guarded step selector returning `fallback` whenever `next.length > capBits.length`. -/
def capGuardW (capBits next fallback : Word) : Word :=
  if ltNatW capBits (lenUnaryW next) then fallback else next

/-- Bit-length bound for `capGuardW`. -/
theorem capGuardW_len_le (capBits next fallback : Word) :
    (capGuardW capBits next fallback).length ≤ Nat.max capBits.length fallback.length := by
  unfold capGuardW
  rw [ltNatW_lenUnary_left]
  by_cases h : capBits.length < next.length
  · simp [h, Nat.le_max_right]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_max_left _ _)

/-- Under `next.length ≤ capBits.length`, `capGuardW capBits next fallback = next`. -/
theorem capGuardW_of_le {capBits next fallback : Word} (h : next.length ≤ capBits.length) :
    capGuardW capBits next fallback = next := by
  unfold capGuardW
  rw [ltNatW_lenUnary_left]
  have hnl : ¬ capBits.length < next.length := Nat.not_lt_of_ge h
  simp [hnl]

/-- `capGuardW` combinator in `CorePolyTimeFn`. -/
theorem core_capGuard {fcap fnext ffb : Word → Word}
    (hcap : CorePolyTimeFn fcap) (hnext : CorePolyTimeFn fnext) (hfb : CorePolyTimeFn ffb) :
    CorePolyTimeFn (fun x => capGuardW (fcap x) (fnext x) (ffb x)) :=
  (core_iteBool (core_ltNat hcap (core_lenUnaryW hnext)) hfb hnext).of_eq fun _ => rfl

private def revListStepW (acc : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)

private theorem core_revListStepW : CorePolyTimeFn revListStepW :=
  (core_iteBool (core_isNil_of core_fst) core_id
    (core_pair (core_snd_of core_fst) (core_pair (core_fst_of core_fst) core_snd))).of_eq fun _ => rfl

/-- Reverse-append two `encWordList`-encoded lists. -/
def revAppendW (xs ys : Word) : Word :=
  sndWord (Nat.iterate revListStepW xs.length (pairWord xs ys))

private theorem revListStepW_encWordList :
    ∀ (xs ys : List Word) (n : Nat), xs.length ≤ n →
      Nat.iterate revListStepW n (pairWord (encWordList xs) (encWordList ys)) =
        pairWord [] (encWordList (xs.reverse ++ ys))
  | [], ys, n, _ => by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply]
          simpa [revListStepW, encWordList] using ih
  | w :: ws, ys, n, hn => by
      cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          have hne : (pairWord w (encWordList ws)).isEmpty = false := pairWord_isEmpty_eq_false w _
          simp only [encWordList, revListStepW, fstWord_pairWord, sndWord_pairWord, hne,
            Bool.false_eq_true, ↓reduceIte]
          have ih := revListStepW_encWordList ws (w :: ys) n' (by simp at hn; exact hn)
          simpa [encWordList, List.reverse_cons, List.append_assoc] using ih

/-- `revAppendW` computes reverse-append on `encWordList`. -/
theorem revAppendW_encWordList (xs ys : List Word) :
    revAppendW (encWordList xs) (encWordList ys) = encWordList (xs.reverse ++ ys) := by
  unfold revAppendW
  rw [revListStepW_encWordList xs ys _ (encWordList_length_ge xs), sndWord_pairWord]

private theorem revListStepW_len_inv (acc : Word) :
    (fstWord (revListStepW acc)).length + (sndWord (revListStepW acc)).length ≤
      (fstWord acc).length + (sndWord acc).length := by
  unfold revListStepW; dsimp only
  cases hrem : fstWord acc with
  | nil => simp [hrem]
  | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        pairWord_length]
      have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
      simp only [List.length_cons] at hlt ⊢; omega

/-- Bit-length bound for `revAppendW`. -/
theorem revAppendW_len_le (xs ys : Word) : (revAppendW xs ys).length ≤ xs.length + ys.length := by
  have hinv : ∀ n acc,
      (fstWord (Nat.iterate revListStepW n acc)).length + (sndWord (Nat.iterate revListStepW n acc)).length ≤
        (fstWord acc).length + (sndWord acc).length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih => intro acc; rw [Function.iterate_succ_apply']; exact Nat.le_trans (revListStepW_len_inv _) (ih acc)
  have h := hinv xs.length (pairWord xs ys)
  simp only [fstWord_pairWord, sndWord_pairWord] at h
  unfold revAppendW; omega

/-- `revAppendW` combinator in `CorePolyTimeFn`. -/
theorem core_revAppend {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => revAppendW (f x) (g x)) := by
  have hbase : CorePolyTimeFn (fun u => revAppendW (fstWord u) (sndWord u)) :=
    core_snd_of (core_iter_env core_fst (core_pair core_fst core_snd) (core_comp core_revListStepW core_fst)
      (fun u acc => ∃ r o, acc = pairWord r o ∧ r.length + o.length ≤ (fstWord u).length + (sndWord u).length) 3 1
      (fun u => ⟨fstWord u, sndWord u, rfl, Nat.le_refl _⟩)
      (fun u acc ⟨r, o, hacc, hl⟩ => by
        subst hacc
        have hfs := pairWord_decomp_le u
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold revListStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
        cases hr : r with
        | nil => exact ⟨[], o, by simp, by simpa [hr] using hl⟩
        | cons b bs =>
            refine ⟨sndWord (b :: bs), pairWord (fstWord (b :: bs)) o, by simp, ?_⟩
            have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
            rw [pairWord_length]; rw [hr] at hl; omega))
  exact (core_comp hbase (core_pair hf hg)).of_eq fun x => by simp

/-- Reverse an `encWordList`-encoded list. -/
def revListW (xs : Word) : Word := revAppendW xs []

/-- `revListW` reverses `encWordList`. -/
theorem revListW_encWordList (xs : List Word) : revListW (encWordList xs) = encWordList xs.reverse := by
  simpa [revListW, encWordList] using revAppendW_encWordList xs []

/-- Bit-length bound `(revListW xs).length ≤ xs.length`. -/
theorem revListW_len_le (xs : Word) : (revListW xs).length ≤ xs.length := by
  simpa [revListW] using revAppendW_len_le xs []

/-- `revListW` combinator in `CorePolyTimeFn`. -/
theorem core_revList {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => revListW (f x)) := core_revAppend hf (core_const [])

/-- Concatenate two `encWordList`-encoded lists. -/
def appendListW (xs ys : Word) : Word := revAppendW (revListW xs) ys

/-- `appendListW` concatenates `encWordList`s. -/
theorem appendListW_encWordList (xs ys : List Word) :
    appendListW (encWordList xs) (encWordList ys) = encWordList (xs ++ ys) := by
  simp [appendListW, revListW_encWordList, revAppendW_encWordList]

/-- Bit-length bound `(appendListW xs ys).length ≤ xs.length + ys.length`. -/
theorem appendListW_len_le (xs ys : Word) : (appendListW xs ys).length ≤ xs.length + ys.length :=
  Nat.le_trans (revAppendW_len_le _ _) (Nat.add_le_add_right (revListW_len_le xs) _)

/-- `appendListW` combinator in `CorePolyTimeFn`. -/
theorem core_appendList {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => appendListW (f x) (g x)) :=
  core_revAppend (core_revList hf) hg

private def pushCopiesStepW (item a : Word) : Word :=
  if (fstWord a).isEmpty then a else pairWord (fstWord a).tail (pairWord item (sndWord a))

/-- Prepend `cnt.length` copies of `item` onto an `encWordList`-encoded list `xs`. -/
def pushCopiesW (cnt item xs : Word) : Word :=
  sndWord (Nat.iterate (pushCopiesStepW item) cnt.length (pairWord cnt xs))

/-- `pushCopiesW (encNat m) item (encWordList xs)` prepends `m` copies of `item`. -/
theorem pushCopiesW_encWordList (m : Nat) (item : Word) (xs : List Word) :
    pushCopiesW (encNat m) item (encWordList xs) = encWordList (List.replicate m item ++ xs) := by
  suffices ∀ (k : Nat) (ys : List Word),
      Nat.iterate (pushCopiesStepW item) k (pairWord (encNat k) (encWordList ys)) =
        pairWord [] (encWordList (List.replicate k item ++ ys)) by
    unfold pushCopiesW encNat; rw [List.length_replicate]; exact congrArg sndWord (this m xs)
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro ys
      rw [Function.iterate_succ_apply]
      have hst : pushCopiesStepW item (pairWord (encNat (k + 1)) (encWordList ys)) =
          pairWord (encNat k) (encWordList (item :: ys)) := by
        simp [pushCopiesStepW, encNat, List.replicate_succ, encWordList]
      rw [hst, ih (item :: ys)]
      simp [List.replicate_succ', List.append_assoc]

/-- Bit-length bound for `pushCopiesW`. -/
theorem pushCopiesW_len_le (cnt item xs : Word) :
    (pushCopiesW cnt item xs).length ≤ (2 * item.length + 1) * cnt.length + xs.length := by
  have hinv : ∀ n a,
      (sndWord (Nat.iterate (pushCopiesStepW item) n a)).length ≤
        (2 * item.length + 1) * n + (sndWord a).length := by
    intro n; induction n with
    | zero => intro a; simp
    | succ n ih =>
        intro a
        rw [Function.iterate_succ_apply']
        have hst : (sndWord (pushCopiesStepW item (Nat.iterate (pushCopiesStepW item) n a))).length ≤
            (sndWord (Nat.iterate (pushCopiesStepW item) n a)).length + (2 * item.length + 1) := by
          unfold pushCopiesStepW
          split_ifs
          · exact Nat.le_add_right _ _
          · simp [pairWord_length]; omega
        have hih := ih a
        rw [Nat.mul_succ]; omega
  unfold pushCopiesW
  simpa only [sndWord_pairWord] using hinv cnt.length (pairWord cnt xs)

/-- `pushCopiesW` combinator in `CorePolyTimeFn`. -/
theorem core_pushCopies {fcnt fitem fxs : Word → Word}
    (hc : CorePolyTimeFn fcnt) (hi : CorePolyTimeFn fitem) (hx : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun x => pushCopiesW (fcnt x) (fitem x) (fxs x)) := by
  have hit := core_fst_of (core_snd_of core_snd)
  have hst : CorePolyTimeFn (fun p => pushCopiesStepW (fstWord (sndWord (sndWord p))) (fstWord p)) :=
    (core_iteBool (core_isNil_of (core_fst_of core_fst)) core_fst
      (core_pair (core_tailW_of (core_fst_of core_fst)) (core_pair hit (core_snd_of core_fst)))).of_eq
      fun _ => rfl
  have hbase : CorePolyTimeFn (fun u => pushCopiesW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) :=
    core_snd_of (core_iter_env (step := fun a u => pushCopiesStepW (fstWord (sndWord u)) a)
      core_fst (core_pair core_fst (core_snd_of core_snd)) hst
      (fun u acc => ∃ rm out, acc = pairWord rm out ∧
        rm.length ≤ (fstWord u).length ∧
        out.length ≤ (2 * (fstWord (sndWord u)).length + 1) * ((fstWord u).length - rm.length) +
          (sndWord (sndWord u)).length)
      8 2
      (fun u => ⟨fstWord u, sndWord (sndWord u), rfl, Nat.le_refl _, by simp⟩)
      (fun u acc ⟨rm, out, hacc, hrm, hout⟩ => by
        subst hacc
        have h1 := pairWord_decomp_le u
        have h2 := pairWord_decomp_le (sndWord u)
        have hmul1 : 2 * (fstWord (sndWord u)).length + 1 ≤ u.length + 1 := by omega
        have hmul2 : (fstWord u).length - rm.length ≤ u.length + 1 := by omega
        have hprod := Nat.mul_le_mul hmul1 hmul2
        have h1p : 1 ≤ (u.length + 1) * (u.length + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hle_len : (pairWord rm out).length ≤ 8 * (u.length + 1) ^ 2 := by
          rw [pairWord_length, Nat.pow_two]
          have hrm_le : 2 * rm.length ≤ 2 * (u.length + 1) := by omega
          have h_ul : u.length + 1 ≤ (u.length + 1) * (u.length + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        refine ⟨hle_len, ?_⟩
        cases hrm0 : rm with
        | nil => exact ⟨[], out, by simp [pushCopiesStepW, hrm0], Nat.zero_le _, by simpa [hrm0] using hout⟩
        | cons b bs =>
            simp only [pushCopiesStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [hrm0] at hrm hout
            simp only [List.length_cons] at hrm hout ⊢
            refine ⟨bs, pairWord (fstWord (sndWord u)) out, rfl, by omega, ?_⟩
            have hsub : (fstWord u).length - bs.length = ((fstWord u).length - (bs.length + 1)) + 1 := by omega
            rw [hsub, Nat.mul_succ, pairWord_length]
            omega))
  exact (core_comp hbase (core_pair hc (core_pair hi hx))).of_eq fun x => by simp

private def pushFalseStepW (a : Word) : Word :=
  if (fstWord a).isEmpty then a else pairWord (fstWord a).tail (false :: sndWord a)

/-- Prepend `cnt.length` `false` bits onto `stk`. -/
def pushFalseW (cnt stk : Word) : Word :=
  sndWord (Nat.iterate pushFalseStepW cnt.length (pairWord cnt stk))

/-- `pushFalseW (encNat m) stk = List.replicate m false ++ stk`. -/
theorem pushFalseW_enc (m : Nat) (stk : List Bool) :
    pushFalseW (encNat m) stk = List.replicate m false ++ stk := by
  suffices ∀ (k : Nat) (ys : List Bool),
      Nat.iterate pushFalseStepW k (pairWord (encNat k) ys) = pairWord [] (List.replicate k false ++ ys) by
    unfold pushFalseW encNat; rw [List.length_replicate]; exact congrArg sndWord (this m stk)
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro ys
      rw [Function.iterate_succ_apply]
      have hst : pushFalseStepW (pairWord (encNat (k + 1)) ys) = pairWord (encNat k) (false :: ys) := by
        simp [pushFalseStepW, encNat, List.replicate_succ]
      rw [hst, ih (false :: ys)]
      simp [List.replicate_succ', List.append_assoc]

/-- Bit-length bound `(pushFalseW cnt stk).length ≤ cnt.length + stk.length`. -/
theorem pushFalseW_len_le (cnt stk : Word) :
    (pushFalseW cnt stk).length ≤ cnt.length + stk.length := by
  have hinv : ∀ n a, (sndWord (Nat.iterate pushFalseStepW n a)).length ≤ n + (sndWord a).length := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro a; rw [Function.iterate_succ_apply']
        have hst : (sndWord (pushFalseStepW (Nat.iterate pushFalseStepW n a))).length ≤
            (sndWord (Nat.iterate pushFalseStepW n a)).length + 1 := by
          unfold pushFalseStepW; split_ifs
          · exact Nat.le_succ _
          · simp
        have hih := ih a; omega
  unfold pushFalseW
  simpa only [sndWord_pairWord] using hinv cnt.length (pairWord cnt stk)

/-- `pushFalseW` combinator in `CorePolyTimeFn`. -/
theorem core_pushFalse {fcnt fstk : Word → Word}
    (hc : CorePolyTimeFn fcnt) (hs : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushFalseW (fcnt x) (fstk x)) := by
  have hst : CorePolyTimeFn pushFalseStepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_tailW_of core_fst) (core_consBit_of core_snd false))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn (fun u => pushFalseW (fstWord u) (sndWord u)) :=
    core_snd_of (core_iter_env (step := fun a _ => pushFalseStepW a)
      core_fst (core_pair core_fst core_snd) (core_comp hst core_fst)
      (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length ≤ (fstWord u).length +
        (sndWord u).length) 3 1
      (fun u => ⟨fstWord u, sndWord u, rfl, Nat.le_refl _⟩)
      (fun u acc ⟨rm, out, hacc, hle⟩ => by
        subst hacc
        have h1 := pairWord_decomp_le u
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rm with
        | nil => exact ⟨[], out, by simp [pushFalseStepW], hle⟩
        | cons _ bs => exact ⟨bs, false :: out, by simp [pushFalseStepW], by simp at hle ⊢; omega⟩))
  exact (core_comp hbase (core_pair hc hs)).of_eq fun x => by simp

private def listLenStepW (acc : Word) : Word :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc else pairWord (sndWord rem) (true :: out)

/-- Unary length of an `encWordList`-encoded list. -/
def listLenW (xs : Word) : Word :=
  sndWord (Nat.iterate listLenStepW xs.length (pairWord xs []))

/-- `listLenW (encWordList ws) = encNat ws.length`. -/
theorem listLenW_encWordList (ws : List Word) : listLenW (encWordList ws) = encNat ws.length := by
  suffices ∀ (xs out : List Word) (n : Nat), xs.length ≤ n →
      ∀ acc : Word,
        Nat.iterate listLenStepW n (pairWord (encWordList xs) acc) =
          pairWord [] (encNat xs.length ++ acc) by
    simpa [listLenW] using congrArg sndWord (this ws ws (encWordList ws).length (encWordList_length_ge ws) [])
  intro xs; induction xs with
  | nil =>
      intro _ n _ acc
      induction n with
      | zero => simp [encWordList, encNat]
      | succ n ih => rw [Function.iterate_succ_apply]; simpa [listLenStepW, encWordList] using ih
  | cons w ws ih =>
      intro _ n hn acc
      cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          have hne : (pairWord w (encWordList ws)).isEmpty = false := pairWord_isEmpty_eq_false w _
          simp only [encWordList, listLenStepW, fstWord_pairWord, sndWord_pairWord, hne,
            Bool.false_eq_true, ↓reduceIte]
          rw [ih ws n' (by simp at hn; exact hn) (true :: acc)]
          simp [encNat, List.replicate_succ', List.append_assoc]

/-- Bit-length bound `(listLenW xs).length ≤ xs.length`. -/
theorem listLenW_len_le (xs : Word) : (listLenW xs).length ≤ xs.length := by
  have hst : ∀ z, (fstWord (listLenStepW z)).length + (sndWord (listLenStepW z)).length ≤
      (fstWord z).length + (sndWord z).length := by
    intro z
    unfold listLenStepW; dsimp only
    cases hrm : fstWord z with
    | nil => simp [hrm]
    | cons b bs =>
        have hif : (if (b :: bs).isEmpty then z else pairWord (sndWord (b :: bs)) (true :: sndWord z)) =
            pairWord (sndWord (b :: bs)) (true :: sndWord z) := rfl
        have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
        rw [hif, fstWord_pairWord, sndWord_pairWord]
        simp only [List.length_cons] at hlt ⊢
        omega
  have hinv : ∀ n a,
      (fstWord (Nat.iterate listLenStepW n a)).length + (sndWord (Nat.iterate listLenStepW n a)).length ≤
        (fstWord a).length + (sndWord a).length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih => intro a; rw [Function.iterate_succ_apply']; exact Nat.le_trans (hst _) (ih a)
  have h := hinv xs.length (pairWord xs [])
  simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.add_zero] at h
  unfold listLenW; omega

/-- `listLenW` combinator in `CorePolyTimeFn`. -/
theorem core_listLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => listLenW (f x)) := by
  have hstep : CorePolyTimeFn listLenStepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_snd_of core_fst) (core_consBit_of core_snd true))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn listLenW :=
    core_snd_of (core_iter_env (step := fun a _ => listLenStepW a) core_id (core_pair core_id (core_const []))
      (core_comp hstep core_fst)
      (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length ≤ u.length) 3 1
      (fun u => ⟨u, [], rfl, by simp⟩)
      (fun u acc ⟨rm, out, hacc, hle⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rm with
        | nil => exact ⟨[], out, by simp [listLenStepW], hle⟩
        | cons b bs =>
            refine ⟨sndWord (b :: bs), true :: out, by
              simp [listLenStepW, pairWord_isEmpty_eq_false], ?_⟩
            have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
            simp only [List.length_cons] at hlt hle ⊢; omega))
  exact core_comp hbase hf

private theorem drop_head?_eq_getElem? : ∀ (xs : List Word) (i : Nat), (xs.drop i).head? = xs[i]?
  | [], _ => by simp
  | x :: _, 0 => rfl
  | _ :: xs, i + 1 => drop_head?_eq_getElem? xs i

private def nthListStepW (a : Word) : Word :=
  if (fstWord a).isEmpty then a else pairWord (fstWord a).tail (sndWord (sndWord a))

/-- Retrieve the `idx.length`-th element of an `encWordList`-encoded list, defaulting to `[]`. -/
def nthListW (idx xs : Word) : Word :=
  fstWord (sndWord (Nat.iterate nthListStepW idx.length (pairWord idx xs)))

/-- `nthListW` realizes list indexing on `encWordList`. -/
theorem nthListW_encWordList :
    ∀ (idx : Nat) (xs : List Word), nthListW (encNat idx) (encWordList xs) = xs[idx]?.getD [] := by
  suffices ∀ (k : Nat) (ys : List Word),
      Nat.iterate nthListStepW k (pairWord (encNat k) (encWordList ys)) =
        pairWord [] (encWordList (ys.drop k)) by
    intro idx xs
    have h := this idx xs
    have hlen : (encNat idx).length = idx := List.length_replicate
    unfold nthListW; rw [hlen, h, sndWord_pairWord]
    have hhd : (xs.drop idx).head? = xs[idx]? := drop_head?_eq_getElem? xs idx
    cases hd : xs.drop idx with
    | nil =>
        rw [hd] at hhd
        rw [← hhd]; rfl
    | cons y ys =>
        rw [hd] at hhd
        rw [← hhd]
        simp [encWordList]
  intro k; induction k with
  | zero => intro _; simp [encWordList, encNat]
  | succ k ih =>
      intro ys
      rw [Function.iterate_succ_apply]
      cases ys with
      | nil =>
          have hsn : sndWord ([] : Word) = [] := rfl
          have hst : nthListStepW (pairWord (encNat (k + 1)) (encWordList [])) =
              pairWord (encNat k) (encWordList []) := by
            simp [nthListStepW, encNat, List.replicate_succ, encWordList, hsn]
          rw [hst, ih []]; simp
      | cons y ys =>
          have hst : nthListStepW (pairWord (encNat (k + 1)) (encWordList (y :: ys))) =
              pairWord (encNat k) (encWordList ys) := by
            simp [nthListStepW, encNat, List.replicate_succ, encWordList]
          rw [hst, ih ys, List.drop_succ_cons]

/-- `nthListW` combinator in `CorePolyTimeFn`. -/
theorem core_nthList {fi fxs : Word → Word} (hi : CorePolyTimeFn fi) (hs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun x => nthListW (fi x) (fxs x)) := by
  have hst : CorePolyTimeFn nthListStepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_tailW_of core_fst) (core_snd_of core_snd))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn (fun u => nthListW (fstWord u) (sndWord u)) :=
    core_fst_of (core_snd_of (core_iter_env (step := fun a _ => nthListStepW a)
      core_fst (core_pair core_fst core_snd) (core_comp hst core_fst)
      (fun u acc => ∃ rm ys, acc = pairWord rm ys ∧ rm.length ≤ (fstWord u).length ∧
        ys.length ≤ (sndWord u).length) 3 1
      (fun u => ⟨fstWord u, sndWord u, rfl, Nat.le_refl _, Nat.le_refl _⟩)
      (fun u acc ⟨rm, ys, hacc, hrm, hys⟩ => by
        subst hacc
        have hfs := pairWord_decomp_le u
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rm with
        | nil => exact ⟨[], ys, by simp [nthListStepW], hrm, hys⟩
        | cons _ rs =>
            refine ⟨rs, sndWord ys, by simp [nthListStepW], by simp at hrm; omega,
              Nat.le_trans (sndWord_length_le ys) hys⟩)))
  exact (core_comp hbase (core_pair hi hs)).of_eq fun x => by simp

private def revBitsStepW (a : Word) : Word :=
  if (fstWord a).isEmpty then a else pairWord (fstWord a).tail ((fstWord a).headD false :: sndWord a)

/-- Reverse bit order of a `Word`. -/
def revBitsW (w : Word) : Word :=
  sndWord (Nat.iterate revBitsStepW w.length (pairWord w []))

/-- `revBitsW w = w.reverse`. -/
theorem revBitsW_eq (w : Word) : revBitsW w = w.reverse := by
  suffices ∀ (xs acc : Word) (n : Nat), xs.length ≤ n →
      Nat.iterate revBitsStepW n (pairWord xs acc) = pairWord [] (xs.reverse ++ acc) by
    unfold revBitsW
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (this w [] w.length (Nat.le_refl _))
  intro xs; induction xs with
  | nil =>
      intro acc n _
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply]; simpa [revBitsStepW] using ih
  | cons b bs ih =>
      intro acc n hn
      cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          have hst : revBitsStepW (pairWord (b :: bs) acc) = pairWord bs (b :: acc) := by
            simp [revBitsStepW]
          rw [hst, ih (b :: acc) n' (by simp at hn; exact hn)]
          simp [List.reverse_cons, List.append_assoc]

/-- `revBitsW` combinator in `CorePolyTimeFn`. -/
theorem core_revBits {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => revBitsW (f x)) := by
  have hst : CorePolyTimeFn revBitsStepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_tailW_of core_fst)
        (core_iteBool (core_headD_bit core_fst)
          (core_consBit_of core_snd true)
          (core_consBit_of core_snd false)))).of_eq fun p => by
      unfold revBitsStepW
      split_ifs with h1 h2
      · rfl
      · exact congrArg (fun b => pairWord (fstWord p).tail (b :: sndWord p)) h2.symm
      · exact congrArg (fun b => pairWord (fstWord p).tail (b :: sndWord p))
          (Bool.eq_false_iff.mpr h2).symm
  have hbase : CorePolyTimeFn revBitsW :=
    core_snd_of (core_iter_env (step := fun a _ => revBitsStepW a)
      core_id (core_pair core_id (core_const [])) (core_comp hst core_fst)
      (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length ≤ u.length) 3 1
      (fun u => ⟨u, [], rfl, by simp⟩)
      (fun u acc ⟨rm, out, hacc, hle⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rm with
        | nil => exact ⟨[], out, by simp [revBitsStepW], hle⟩
        | cons b bs => exact ⟨bs, b :: out, by simp [revBitsStepW], by simp at hle ⊢; omega⟩))
  exact core_comp hbase hf

private def tokArityW (tok : Word) : Word :=
  let tg := take5W tok
  if tg == encTag5 0 || tg == encTag5 1 then []
  else if tg == encTag5 3 || tg == encTag5 7 || tg == encTag5 8 ||
      tg == encTag5 10 || tg == encTag5 11 || tg == encTag5 12 then [true]
  else if tg == encTag5 9 then true :: true :: true :: drop5W tok
  else if tg == encTag5 14 then true :: drop5W tok
  else [true, true]

private theorem tokArityW_encTok (tok : LLLTok) : tokArityW (encTok tok) = encNat tok.arity := by
  cases tok <;> simp [tokArityW, take5W_encTok, drop5W_encTok, LLLTok.tag, LLLTok.payload, LLLTok.arity,
    encTag5, encNat, List.replicate_succ]

private theorem tokArityW_len_le (tok : Word) : (tokArityW tok).length ≤ tok.length + 3 := by
  have hd5 := drop5W_len_le tok
  unfold tokArityW; dsimp only; split_ifs <;> simp <;> omega

private theorem core_tokArity {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => tokArityW (f x)) := by
  have ht01 := core_orBool (core_tagEq hf 0) (core_tagEq hf 1)
  have ht1 := core_orBool (core_tagEq hf 3) (core_orBool (core_tagEq hf 7)
    (core_orBool (core_tagEq hf 8) (core_orBool (core_tagEq hf 10)
      (core_orBool (core_tagEq hf 11) (core_tagEq hf 12)))))
  exact (core_iteBool ht01 (core_const [])
    (core_iteBool ht1 (core_const [true])
      (core_iteBool (core_tagEq hf 9)
        (core_consBit_of (core_consBit_of (core_consBit_of (core_drop5_of hf) true) true) true)
        (core_iteBool (core_tagEq hf 14) (core_consBit_of (core_drop5_of hf) true)
          (core_const [true, true]))))).of_eq fun x => by
    unfold tokArityW; simp only [Bool.or_assoc]

private def splitTokStepW (acc : Word) : Word :=
  let need := fstWord acc
  let revAcc := fstWord (sndWord acc)
  let rem := sndWord (sndWord acc)
  if need.isEmpty || rem.isEmpty then acc
  else
    let tok := fstWord rem
    pairWord (need.tail ++ tokArityW tok) (pairWord (pairWord tok revAcc) (sndWord rem))

/-- Word-level `splitSubtree`: returns `pairWord (encTokList sub) (encTokList rest)`. -/
def splitSubtreeW (ts : Word) : Word :=
  let res := Nat.iterate splitTokStepW ts.length (pairWord [true] (pairWord [] ts))
  pairWord (revListW (fstWord (sndWord res))) (sndWord (sndWord res))

private theorem splitTokStepW_enc (need : Nat) (revAcc rem : List LLLTok) :
    splitTokStepW (pairWord (encNat need) (pairWord (encTokList revAcc) (encTokList rem))) =
      let st' := splitTokStep (need, revAcc, rem)
      pairWord (encNat st'.1) (pairWord (encTokList st'.2.1) (encTokList st'.2.2)) := by
  cases need with
  | zero => simp [splitTokStepW, splitTokStep, encNat]
  | succ need' =>
      cases rem with
      | nil => simp [splitTokStepW, splitTokStep, encNat, encTokList, encWordList]
      | cons tok rem' =>
          simp only [splitTokStepW, splitTokStep, encNat, encTokList, List.map_cons, encWordList,
            fstWord_pairWord, sndWord_pairWord, List.replicate_succ, List.isEmpty_cons, Bool.false_or,
            pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte, List.tail_cons, tokArityW_encTok,
            ← List.replicate_add]

private theorem splitTokStepW_len_inv (u acc : Word)
    (h : ∃ nd ra rm, acc = pairWord nd (pairWord ra rm) ∧
      nd.length + 3 * rm.length ≤ 1 + 3 * u.length ∧ ra.length + rm.length ≤ u.length) :
    ∃ nd' ra' rm', splitTokStepW acc = pairWord nd' (pairWord ra' rm') ∧
      nd'.length + 3 * rm'.length ≤ 1 + 3 * u.length ∧ ra'.length + rm'.length ≤ u.length := by
  rcases h with ⟨nd, ra, rm, rfl, hnd, hra⟩
  unfold splitTokStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
  cases hnd0 : nd with
  | nil => exact ⟨[], ra, rm, by simp, by simpa [hnd0] using hnd, hra⟩
  | cons b nds =>
      cases hrm0 : rm with
      | nil => exact ⟨b :: nds, ra, [], by simp, by simpa [hnd0, hrm0] using hnd, by simpa [hrm0] using hra⟩
      | cons r rs =>
          refine ⟨nds ++ tokArityW (fstWord (r :: rs)), pairWord (fstWord (r :: rs)) ra, sndWord (r :: rs),
            by simp, ?_, ?_⟩
          · have hlt := pairWord_decomp_lt (z := r :: rs) (by simp)
            have ha := tokArityW_len_le (fstWord (r :: rs))
            rw [hnd0, hrm0] at hnd
            simp only [List.length_append, List.length_cons] at hnd hlt ⊢; omega
          · have hlt := pairWord_decomp_lt (z := r :: rs) (by simp)
            rw [hrm0] at hra; rw [pairWord_length]; omega

/-- Bit-length bound for `splitSubtreeW`. -/
theorem splitSubtreeW_len_le (ts : Word) :
    (fstWord (splitSubtreeW ts)).length + (sndWord (splitSubtreeW ts)).length ≤ ts.length := by
  have hinv : ∀ n, ∃ nd ra rm, Nat.iterate splitTokStepW n (pairWord [true] (pairWord [] ts)) =
      pairWord nd (pairWord ra rm) ∧ nd.length + 3 * rm.length ≤ 1 + 3 * ts.length ∧
        ra.length + rm.length ≤ ts.length := by
    intro n; induction n with
    | zero => exact ⟨[true], [], ts, rfl, by simp, by simp⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact splitTokStepW_len_inv ts _ ih
  rcases hinv ts.length with ⟨nd, ra, rm, heq, _, hra⟩
  unfold splitSubtreeW; rw [heq]; simp only [fstWord_pairWord, sndWord_pairWord]
  exact Nat.le_trans (Nat.add_le_add_right (revListW_len_le ra) _) hra

/-- `splitSubtreeW` splits a serialized preorder subtree. -/
theorem splitSubtreeW_enc (t : LLLTerm) (suf : List LLLTok) :
    splitSubtreeW (encTokList (toToks t ++ suf)) =
      pairWord (encTokList (toToks t)) (encTokList suf) := by
  have hiter : ∀ n need revAcc rem,
      Nat.iterate splitTokStepW n (pairWord (encNat need) (pairWord (encTokList revAcc) (encTokList rem))) =
        let st' := Nat.iterate splitTokStep n (need, revAcc, rem)
        pairWord (encNat st'.1) (pairWord (encTokList st'.2.1) (encTokList st'.2.2)) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro need revAcc rem
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, splitTokStepW_enc]
        exact ih _ _ _
  unfold splitSubtreeW
  have hge : (toToks t).length ≤ (encTokList (toToks t ++ suf)).length := by
    have h1 := toToks_len_le_encTokList (toToks t ++ suf)
    simp only [List.length_append] at h1; omega
  have hiter0 := hiter (encTokList (toToks t ++ suf)).length 1 [] (toToks t ++ suf)
  have hsplit : (encTokList (toToks t ++ suf)).length =
      ((encTokList (toToks t ++ suf)).length - (toToks t).length) + (toToks t).length := by omega
  have hrhs : Nat.iterate splitTokStep (encTokList (toToks t ++ suf)).length (1, [], toToks t ++ suf) =
      (0, (toToks t).reverse, suf) := by
    rw [hsplit, Function.iterate_add_apply, splitTokStep_iter_toToks_all.1 t 0 [] suf, splitTokStep_zero]
    simp
  dsimp only at hiter0; rw [hrhs] at hiter0
  change pairWord (revListW (fstWord (sndWord (Nat.iterate splitTokStepW _
    (pairWord (encNat 1) (pairWord (encTokList []) (encTokList (toToks t ++ suf))))))))
    (sndWord (sndWord (Nat.iterate splitTokStepW _
    (pairWord (encNat 1) (pairWord (encTokList []) (encTokList (toToks t ++ suf))))))) = _
  rw [hiter0]
  simp only [fstWord_pairWord, sndWord_pairWord, encTokList, revListW_encWordList,
    ← List.map_reverse, List.reverse_reverse]

/-- `splitSubtreeW` combinator in `CorePolyTimeFn`. -/
theorem core_splitSubtree {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => splitSubtreeW (f x)) := by
  have hstep : CorePolyTimeFn splitTokStepW :=
    (core_iteBool (core_orBool (core_isNil_of core_fst) (core_isNil_of (core_snd_of core_snd))) core_id
      (core_pair (core_append (core_tailW_of core_fst) (core_tokArity (core_fst_of (core_snd_of core_snd))))
        (core_pair (core_pair (core_fst_of (core_snd_of core_snd)) (core_fst_of core_snd))
          (core_snd_of (core_snd_of core_snd))))).of_eq fun _ => rfl
  have hloop := core_iter_env core_id (core_pair (core_const [true]) (core_pair (core_const []) core_id))
    (core_comp hstep core_fst)
    (fun u acc => ∃ nd ra rm, acc = pairWord nd (pairWord ra rm) ∧
      nd.length + 3 * rm.length ≤ 1 + 3 * u.length ∧ ra.length + rm.length ≤ u.length) 10 1
    (fun u => ⟨[true], [], u, rfl, by simp, by simp⟩)
    (fun u acc h => by
      refine ⟨?_, splitTokStepW_len_inv u acc h⟩
      rcases h with ⟨nd, ra, rm, rfl, hnd, hra⟩
      rw [pairWord_length, pairWord_length, Nat.pow_one]; omega)
  have hbase : CorePolyTimeFn splitSubtreeW :=
    (core_pair (core_revList (core_fst_of (core_snd_of hloop))) (core_snd_of (core_snd_of hloop))).of_eq
      fun _ => rfl
  exact core_comp hbase hf

private def splitManyStepW (acc : Word) : Word :=
  let remM := fstWord acc; let revItems := fstWord (sndWord acc); let r := sndWord (sndWord acc)
  if remM.isEmpty then acc
  else
    let sp := splitSubtreeW r
    pairWord remM.tail (pairWord (pairWord (fstWord sp) revItems) (sndWord sp))

/-- Word-level `splitManySubtrees m rem`: returns `pairWord (encTokListList items) rest`. -/
def splitManySubtreesW (m rem : Word) : Word :=
  let res := Nat.iterate splitManyStepW m.length (pairWord m (pairWord [] rem))
  pairWord (revListW (fstWord (sndWord res))) (sndWord (sndWord res))

/-- `splitManySubtreesW` splits `m` consecutive serialized subtrees. -/
theorem splitManySubtreesW_enc (ts : List LLLTerm) (suf : List LLLTok) :
    splitManySubtreesW (encNat ts.length) (encTokList (toToksList ts ++ suf)) =
      pairWord (encTokListList (ts.map toToks)) (encTokList suf) := by
  suffices ∀ (xs : List LLLTerm) (revItems : List (List LLLTok)),
      Nat.iterate splitManyStepW xs.length (pairWord (encNat xs.length) (pairWord (encTokListList revItems)
        (encTokList (toToksList xs ++ suf)))) =
        pairWord [] (pairWord (encTokListList ((xs.map toToks).reverse ++ revItems)) (encTokList suf)) by
    unfold splitManySubtreesW; dsimp only
    have h := this ts []
    simp only [List.append_nil] at h
    have hlen : (encNat ts.length).length = ts.length := List.length_replicate
    rw [hlen]
    change pairWord (revListW (fstWord (sndWord (Nat.iterate splitManyStepW ts.length
      (pairWord (encNat ts.length) (pairWord (encTokListList []) (encTokList (toToksList ts ++ suf))))))))
      (sndWord (sndWord (Nat.iterate splitManyStepW ts.length
      (pairWord (encNat ts.length) (pairWord (encTokListList []) (encTokList (toToksList ts ++ suf))))))) = _
    rw [h]; simp only [fstWord_pairWord, sndWord_pairWord, encTokListList, revListW_encWordList,
      ← List.map_reverse, List.reverse_reverse]
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons t tl ih =>
      intro revItems
      rw [List.length_cons, Function.iterate_succ_apply]
      have hst : splitManyStepW (pairWord (encNat (tl.length + 1))
          (pairWord (encTokListList revItems) (encTokList (toToksList (t :: tl) ++ suf)))) =
          pairWord (encNat tl.length) (pairWord (encTokListList (toToks t :: revItems))
            (encTokList (toToksList tl ++ suf))) := by
        simp only [splitManyStepW, encNat, List.replicate_succ, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, toToksList,
          List.append_assoc, splitSubtreeW_enc]
        rfl
      rw [hst, ih (toToks t :: revItems)]
      simp [List.reverse_cons, List.append_assoc]

/-- Bit-length bound for `splitManySubtreesW`. -/
theorem splitManySubtreesW_len_le (m rem : Word) :
    (fstWord (splitManySubtreesW m rem)).length + (sndWord (splitManySubtreesW m rem)).length ≤
      2 * rem.length + m.length := by
  have hinv : ∀ n a,
      (∃ remM ri r, a = pairWord remM (pairWord ri r) ∧
        ri.length + 2 * r.length + remM.length ≤ 2 * rem.length + m.length) →
      (∃ remM ri r, Nat.iterate splitManyStepW n a = pairWord remM (pairWord ri r) ∧
        ri.length + 2 * r.length + remM.length ≤ 2 * rem.length + m.length) := by
    intro n; induction n with
    | zero => intro _ h; exact h
    | succ n ih =>
        intro a ha
        rw [Function.iterate_succ_apply']
        rcases ih a ha with ⟨remM, ri, r, heq, hle⟩
        rw [heq]; unfold splitManyStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
        cases hrm : remM with
        | nil => exact ⟨[], ri, r, by simp, by simpa [hrm] using hle⟩
        | cons _ rs =>
            refine ⟨rs, pairWord (fstWord (splitSubtreeW r)) ri, sndWord (splitSubtreeW r), by simp, ?_⟩
            have hsp := splitSubtreeW_len_le r
            rw [pairWord_length]; rw [hrm] at hle; simp only [List.length_cons] at hle; omega
  rcases hinv m.length (pairWord m (pairWord [] rem)) ⟨m, [], rem, rfl, by simp⟩ with
    ⟨remM, ri, r, heq, hle⟩
  unfold splitManySubtreesW; rw [heq]; simp only [fstWord_pairWord, sndWord_pairWord]
  exact Nat.le_trans (Nat.add_le_add_right (revListW_len_le ri) _) (by omega)

/-- `splitManySubtreesW` combinator in `CorePolyTimeFn`. -/
theorem core_splitManySubtrees {fm frem : Word → Word}
    (hm : CorePolyTimeFn fm) (hrem : CorePolyTimeFn frem) :
    CorePolyTimeFn (fun x => splitManySubtreesW (fm x) (frem x)) := by
  have hstep : CorePolyTimeFn splitManyStepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_tailW_of core_fst)
        (core_pair (core_pair (core_fst_of (core_splitSubtree (core_snd_of core_snd))) (core_fst_of core_snd))
          (core_snd_of (core_splitSubtree (core_snd_of core_snd)))))).of_eq fun _ => rfl
  have hloop := core_iter_env (step := fun a _ => splitManyStepW a) core_fst
    (core_pair core_fst (core_pair (core_const []) core_snd)) (core_comp hstep core_fst)
    (fun u acc => ∃ remM ri r, acc = pairWord remM (pairWord ri r) ∧
      ri.length + 2 * r.length + remM.length ≤ 2 * (sndWord u).length + (fstWord u).length) 8 1
    (fun u => ⟨fstWord u, [], sndWord u, rfl, by simp⟩)
    (fun u acc ⟨remM, ri, r, hacc, hl⟩ => by
      subst hacc
      have hfs := pairWord_decomp_le u
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      unfold splitManyStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
      cases hrm : remM with
      | nil => exact ⟨[], ri, r, by simp, by simpa [hrm] using hl⟩
      | cons _ rs =>
          refine ⟨rs, pairWord (fstWord (splitSubtreeW r)) ri, sndWord (splitSubtreeW r), by simp, ?_⟩
          have hsp := splitSubtreeW_len_le r
          rw [pairWord_length]; rw [hrm] at hl; simp only [List.length_cons] at hl; omega)
  have hbase : CorePolyTimeFn (fun u => splitManySubtreesW (fstWord u) (sndWord u)) :=
    (core_pair (core_revList (core_fst_of (core_snd_of hloop))) (core_snd_of (core_snd_of hloop))).of_eq
      fun _ => rfl
  exact (core_comp hbase (core_pair hm hrem)).of_eq fun x => by simp

private def pushChildDepthsW (d tok stk : Word) : Word :=
  let tg := take5W tok
  let dAdd1 := if d.isEmpty then [] else true :: d
  let dAdd2 := if d.isEmpty then [] else true :: true :: d
  if tg == encTag5 0 || tg == encTag5 1 then stk
  else if tg == encTag5 2 || tg == encTag5 4 || tg == encTag5 5 || tg == encTag5 15 then
    pairWord d (pairWord d stk)
  else if tg == encTag5 3 then pairWord dAdd1 stk
  else if tg == encTag5 6 || tg == encTag5 16 then pairWord d (pairWord dAdd2 stk)
  else if tg == encTag5 7 || tg == encTag5 8 || tg == encTag5 10 || tg == encTag5 11 then
    pairWord d stk
  else if tg == encTag5 9 then pairWord d (pushCopiesW (drop5W tok) d (pairWord [] (pairWord [] stk)))
  else if tg == encTag5 12 then pairWord [] stk
  else if tg == encTag5 13 then pairWord d (pairWord [] stk)
  else if tg == encTag5 14 then pushCopiesW (drop5W tok) d (pairWord [] stk)
  else stk

private theorem pushChildDepthsW_enc (d : Option Nat) (tok : LLLTok) (stk : List (Option Nat)) :
    pushChildDepthsW (encOptNat d) (encTok tok) (encWordList (stk.map encOptNat)) =
      encWordList ((pushChildDepths d tok stk).map encOptNat) := by
  cases tok with
  | caseSum m =>
      have h1 : pushChildDepthsW (encOptNat d) (encTok (.caseSum m)) (encWordList (stk.map encOptNat)) =
          pairWord (encOptNat d) (pushCopiesW (encNat m) (encOptNat d)
            (encWordList ((none :: none :: stk).map encOptNat))) := by
        unfold pushChildDepthsW; simp only [take5W_encTok, drop5W_encTok, LLLTok.tag, LLLTok.payload, encTag5]
        rfl
      rw [h1, pushCopiesW_encWordList]; simp [pushChildDepths, encWordList, List.map_append, List.map_replicate]
  | paraProm m =>
      have h1 : pushChildDepthsW (encOptNat d) (encTok (.paraProm m)) (encWordList (stk.map encOptNat)) =
          pushCopiesW (encNat m) (encOptNat d) (encWordList ((none :: stk).map encOptNat)) := by
        unfold pushChildDepthsW; simp only [take5W_encTok, drop5W_encTok, LLLTok.tag, LLLTok.payload, encTag5]
        rfl
      rw [h1, pushCopiesW_encWordList]; simp [pushChildDepths, List.map_append, List.map_replicate]
  | lam =>
      cases d <;> simp [pushChildDepthsW, pushChildDepths, take5W_encTok, LLLTok.tag, encTag5,
        encWordList, encOptNat, encNat, List.replicate_succ]
  | letPair =>
      cases d <;> simp [pushChildDepthsW, pushChildDepths, take5W_encTok, LLLTok.tag, encTag5,
        encWordList, encOptNat, encNat, List.replicate_succ]
  | contractBang =>
      cases d <;> simp [pushChildDepthsW, pushChildDepths, take5W_encTok, LLLTok.tag, encTag5,
        encWordList, encOptNat, encNat, List.replicate_succ]
  | _ =>
      simp [pushChildDepthsW, pushChildDepths, take5W_encTok, LLLTok.tag, encTag5, encWordList, encOptNat]

private theorem core_pushChildDepths {fd ftok fstk : Word → Word}
    (hd : CorePolyTimeFn fd) (htok : CorePolyTimeFn ftok) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushChildDepthsW (fd x) (ftok x) (fstk x)) := by
  have hd1 := core_iteBool (core_isNil_of hd) (core_const []) (core_consBit_of hd true)
  have hd2 := core_iteBool (core_isNil_of hd) (core_const []) (core_consBit_of (core_consBit_of hd true) true)
  have t01 := core_orBool (core_tagEq htok 0) (core_tagEq htok 1)
  have t24515 := core_orBool (core_tagEq htok 2) (core_orBool (core_tagEq htok 4)
    (core_orBool (core_tagEq htok 5) (core_tagEq htok 15)))
  have t616 := core_orBool (core_tagEq htok 6) (core_tagEq htok 16)
  have t78 := core_orBool (core_tagEq htok 7) (core_orBool (core_tagEq htok 8)
    (core_orBool (core_tagEq htok 10) (core_tagEq htok 11)))
  exact (core_iteBool t01 hstk
    (core_iteBool t24515 (core_pair hd (core_pair hd hstk))
      (core_iteBool (core_tagEq htok 3) (core_pair hd1 hstk)
        (core_iteBool t616 (core_pair hd (core_pair hd2 hstk))
          (core_iteBool t78 (core_pair hd hstk)
            (core_iteBool (core_tagEq htok 9)
              (core_pair hd (core_pushCopies (core_drop5_of htok) hd
                (core_pair (core_const []) (core_pair (core_const []) hstk))))
              (core_iteBool (core_tagEq htok 12) (core_pair (core_const []) hstk)
                (core_iteBool (core_tagEq htok 13) (core_pair hd (core_pair (core_const []) hstk))
                  (core_iteBool (core_tagEq htok 14)
                    (core_pushCopies (core_drop5_of htok) hd (core_pair (core_const []) hstk))
                    hstk))))))))).of_eq fun x => by
    unfold pushChildDepthsW; simp only [Bool.or_assoc]

private def ValidDepthStk (cnt maxD : Nat) (stk : Word) : Prop :=
  ∃ ds : List Word, stk = encWordList ds ∧ ds.length ≤ cnt ∧ ∀ d ∈ ds, d.length ≤ maxD

private theorem validDepthStk_len_le {cnt maxD : Nat} {stk : Word} (h : ValidDepthStk cnt maxD stk) :
    stk.length ≤ cnt * (2 * maxD + 1) := by
  rcases h with ⟨ds, rfl, hlen, hmax⟩
  suffices ∀ ws : List Word, (∀ d ∈ ws, d.length ≤ maxD) → (encWordList ws).length ≤ ws.length * (2 * maxD + 1) from
    Nat.le_trans (this ds hmax) (Nat.mul_le_mul_right _ hlen)
  intro ws; induction ws with
  | nil => intro _; simp [encWordList]
  | cons w ws ih =>
      intro hw
      have h1 : w.length ≤ maxD := hw w List.mem_cons_self
      have h2 := ih (fun d hd => hw d (List.mem_cons_of_mem w hd))
      simp only [encWordList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem pushCopiesW_encWordList_any :
    ∀ (w d : Word) (ws : List Word),
      pushCopiesW w d (encWordList ws) = encWordList (List.replicate w.length d ++ ws) := by
  suffices ∀ (w d : Word) (ws : List Word),
      Nat.iterate (pushCopiesStepW d) w.length (pairWord w (encWordList ws)) =
        pairWord [] (encWordList (List.replicate w.length d ++ ws)) by
    intro w d ws; exact congrArg sndWord (this w d ws)
  intro w; induction w with
  | nil => intro _ _; rfl
  | cons b bs ih =>
      intro d ws
      rw [List.length_cons, Function.iterate_succ_apply]
      have hst : pushCopiesStepW d (pairWord (b :: bs) (encWordList ws)) =
          pairWord bs (encWordList (d :: ws)) := by
        simp [pushCopiesStepW, encWordList]
      rw [hst, ih d (d :: ws)]
      simp [List.replicate_succ', List.append_assoc]

private theorem pushChildDepthsW_valid {cnt maxD : Nat} {d tok stk : Word}
    (hd : d.length ≤ maxD) (hstk : ValidDepthStk cnt maxD stk) :
    ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (pushChildDepthsW d tok stk) := by
  rcases hstk with ⟨ds, rfl, hlen, hmax⟩
  have hd5 := drop5W_len_le tok
  have hpc := pushCopiesW_encWordList_any
  unfold pushChildDepthsW; dsimp only
  have h1 : ∀ a, a.length ≤ maxD + tok.length + 2 →
      ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (pairWord a (encWordList ds)) :=
    fun a ha => ⟨a :: ds, rfl, by simp; omega, fun x hx => by
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx
      · exact ha
      · exact Nat.le_trans (hmax x hx) (by omega)⟩
  have h2 : ∀ a b, a.length ≤ maxD + tok.length + 2 → b.length ≤ maxD + tok.length + 2 →
      ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (pairWord a (pairWord b (encWordList ds))) :=
    fun a b ha hb => ⟨a :: b :: ds, rfl, by simp; omega, fun x hx => by
      simp only [List.mem_cons] at hx; rcases hx with rfl | rfl | hx
      · exact ha
      · exact hb
      · exact Nat.le_trans (hmax x hx) (by omega)⟩
  have h0 : ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (encWordList ds) :=
    ⟨ds, rfl, by omega, fun x hx => Nat.le_trans (hmax x hx) (by omega)⟩
  by_cases c1 : (take5W tok == encTag5 0 || take5W tok == encTag5 1) = true
  · simp only [c1, ite_true]; exact h0
  simp only [c1]
  by_cases c2 : (take5W tok == encTag5 2 || take5W tok == encTag5 4 ||
      take5W tok == encTag5 5 || take5W tok == encTag5 15) = true
  · simp only [c2, ite_true]; exact h2 d d (by omega) (by omega)
  simp only [c2]
  by_cases c3 : (take5W tok == encTag5 3) = true
  · simp only [c3, ite_true]
    refine h1 _ ?_
    by_cases hd0 : d.isEmpty = true
    · simp [hd0]
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
  simp only [c3]
  by_cases c4 : (take5W tok == encTag5 6 || take5W tok == encTag5 16) = true
  · simp only [c4, ite_true]
    refine h2 d _ (by omega) ?_
    by_cases hd0 : d.isEmpty = true
    · simp [hd0]
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
  simp only [c4]
  by_cases c5 : (take5W tok == encTag5 7 || take5W tok == encTag5 8 ||
      take5W tok == encTag5 10 || take5W tok == encTag5 11) = true
  · simp only [c5, ite_true]; exact h1 d (by omega)
  simp only [c5]
  by_cases c6 : (take5W tok == encTag5 9) = true
  · simp only [c6, ite_true]
    change ValidDepthStk _ _ (pairWord d (pushCopiesW (drop5W tok) d (encWordList ([] :: [] :: ds))))
    rw [hpc]
    refine ⟨d :: (List.replicate (drop5W tok).length d ++ [] :: [] :: ds), rfl, by simp; omega, fun x hx => ?_⟩
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl | rfl | hx <;> [omega; omega; simp; simp;
      exact Nat.le_trans (hmax x hx) (by omega)]
  simp only [c6]
  by_cases c7 : (take5W tok == encTag5 12) = true
  · simp only [c7, ite_true]; exact h1 [] (by simp)
  simp only [c7]
  by_cases c8 : (take5W tok == encTag5 13) = true
  · simp only [c8, ite_true]; exact h2 d [] (by omega) (by simp)
  simp only [c8]
  by_cases c9 : (take5W tok == encTag5 14) = true
  · simp only [c9, ite_true]
    change ValidDepthStk _ _ (pushCopiesW (drop5W tok) d (encWordList ([] :: ds)))
    rw [hpc]
    refine ⟨List.replicate (drop5W tok).length d ++ [] :: ds, rfl, by simp; omega, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hx
    rcases hx with ⟨_, rfl⟩ | rfl | hx <;> [omega; simp; exact Nat.le_trans (hmax x hx) (by omega)]
  simp only [c9]; exact h0

private def mapVarTokStepW (onVarW : Word → Word) (acc u : Word) : Word :=
  let env := fstWord (fstWord u)
  let stk := fstWord acc
  let revAcc := fstWord (sndWord acc)
  let rem := sndWord (sndWord acc)
  if stk.isEmpty || rem.isEmpty then acc
  else
    let d := fstWord stk
    let tok := fstWord rem
    let stk' := sndWord stk
    let rest := sndWord rem
    let stk'' := pushChildDepthsW d tok stk'
    if !d.isEmpty && take5W tok == encTag5 0 then
      let out := onVarW (pairWord (pairWord env d.tail) (drop5W tok))
      pairWord stk'' (pairWord (revAppendW out revAcc) rest)
    else
      pairWord stk'' (pairWord (pairWord tok revAcc) rest)

/-- Generic `CorePolyTimeFn` single-pass preorder variable-mapping engine realizing `mapVarToks`.
Input format: `u = pairWord (pairWord env d0) ts`. -/
private def mapVarTokW (onVarW : Word → Word) (u : Word) : Word :=
  let d0 := sndWord (fstWord u)
  let ts := sndWord u
  let res := Nat.iterate (fun a => mapVarTokStepW onVarW a u) (listLenW ts).length
    (pairWord (pairWord (true :: d0) []) (pairWord [] ts))
  revListW (fstWord (sndWord res))

private theorem mapVarTokStepW_enc (onVar : Nat → Nat → List LLLTok) (onVarW : Word → Word)
    (env : Word)
    (hon : ∀ d i, onVarW (pairWord (pairWord env (encNat d)) (encNat i)) = encTokList (onVar d i))
    (d0 : Nat) (ts₀ : List LLLTok) (stk : List (Option Nat)) (revAcc rem : List LLLTok) :
    let u := pairWord (pairWord env (encNat d0)) (encTokList ts₀)
    mapVarTokStepW onVarW (pairWord (encWordList (stk.map encOptNat))
      (pairWord (encTokList revAcc) (encTokList rem))) u =
      let st' := mapVarTokStep onVar (stk, revAcc, rem)
      pairWord (encWordList (st'.1.map encOptNat))
        (pairWord (encTokList st'.2.1) (encTokList st'.2.2)) := by
  cases stk with
  | nil => simp [mapVarTokStepW, mapVarTokStep, encWordList]
  | cons d stk' =>
      cases rem with
      | nil => simp [mapVarTokStepW, mapVarTokStep, encWordList, encTokList]
      | cons tok rest =>
          have hsne : (pairWord (encOptNat d) (encWordList (stk'.map encOptNat))).isEmpty = false :=
            pairWord_isEmpty_eq_false _ _
          have hrne : (pairWord (encTok tok) (encTokList rest)).isEmpty = false :=
            pairWord_isEmpty_eq_false _ _
          cases d with
          | none =>
              have ht0 : (!(encOptNat none).isEmpty && (take5W (encTok tok) == encTag5 0)) = false := by
                simp [encOptNat]
              simp only [mapVarTokStepW, mapVarTokStep, fstWord_pairWord, sndWord_pairWord, encWordList,
                List.map_cons, encTokList_cons_eq, hsne, hrne, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                ht0, pushChildDepthsW_enc]
              rfl
          | some b =>
              cases tok with
              | var i =>
                  simp only [mapVarTokStepW, mapVarTokStep, fstWord_pairWord, sndWord_pairWord, encWordList,
                    List.map_cons, encTokList_cons_eq, hsne, hrne, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                    encOptNat, List.isEmpty_cons, List.tail_cons, take5W_encTok, drop5W_encTok,
                    LLLTok.tag, LLLTok.payload, beq_self_eq_true, Bool.not_false, Bool.and_self,
                    pushChildDepthsW_enc, hon b i]
                  simp only [encTokList, revAppendW_encWordList, List.map_append, List.map_reverse]
                  rfl
              | unitVal | letUnit | lam | app | pair | letPair | inl | inr | caseSum _
              | tLam | tApp | lightProm0 | lightProm1 | paraProm _ | weakenBang | contractBang =>
                  simp only [mapVarTokStepW, mapVarTokStep, fstWord_pairWord, sndWord_pairWord, encWordList,
                    List.map_cons, encTokList_cons_eq, hsne, hrne, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                    take5W_encTok, LLLTok.tag, encTag5, Bool.and_false, pushChildDepthsW_enc]
                  rfl

private theorem mapVarTokW_enc (onVar : Nat → Nat → List LLLTok) (onVarW : Word → Word)
    (env : Word)
    (hon : ∀ d i, onVarW (pairWord (pairWord env (encNat d)) (encNat i)) = encTokList (onVar d i))
    (d0 : Nat) (t : LLLTerm) :
    mapVarTokW onVarW (pairWord (pairWord env (encNat d0)) (encTokList (toToks t))) =
      encTokList (mapVarToks onVar d0 (toToks t)) := by
  have hiter : ∀ n stk revAcc rem,
      Nat.iterate (fun a => mapVarTokStepW onVarW a (pairWord (pairWord env (encNat d0)) (encTokList (toToks t)))) n
        (pairWord (encWordList (stk.map encOptNat)) (pairWord (encTokList revAcc) (encTokList rem))) =
        let st' := Nat.iterate (mapVarTokStep onVar) n (stk, revAcc, rem)
        pairWord (encWordList (st'.1.map encOptNat)) (pairWord (encTokList st'.2.1) (encTokList st'.2.2)) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro stk revAcc rem
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mapVarTokStepW_enc onVar onVarW env hon]
        exact ih _ _ _
  unfold mapVarTokW mapVarToks
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hlen : (listLenW (encTokList (toToks t))).length = (toToks t).length := by
    rw [show encTokList (toToks t) = encWordList ((toToks t).map encTok) from rfl, listLenW_encWordList]
    simp [encNat]
  rw [hlen]
  have h0 := hiter (toToks t).length [some d0] [] (toToks t)
  simp only [List.map_cons, List.map_nil, encWordList, encOptNat, encTokList] at h0 ⊢
  rw [h0, sndWord_pairWord, fstWord_pairWord, revListW_encWordList, ← List.map_reverse]

private def mapVarTokInv (cV kV : Nat) (u acc : Word) : Prop :=
  let B := cV * 10 ^ kV + 2
  ∃ stk revAcc rem, acc = pairWord stk (pairWord revAcc rem) ∧
    rem.length ≤ (sndWord u).length ∧
    ValidDepthStk (1 + 3 * ((sndWord u).length - rem.length))
      ((sndWord (fstWord u)).length + 1 + 2 * ((sndWord u).length - rem.length)) stk ∧
    revAcc.length ≤ ((sndWord u).length - rem.length) * (B * (u.length + 1) ^ (kV + 1))

private theorem mapVarTokInv_init (cV kV : Nat) (u : Word) :
    mapVarTokInv cV kV u (pairWord (pairWord (true :: sndWord (fstWord u)) []) (pairWord [] (sndWord u))) :=
  ⟨pairWord (true :: sndWord (fstWord u)) [], [], sndWord u, rfl, Nat.le_refl _,
    ⟨[true :: sndWord (fstWord u)], rfl, by simp, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp⟩, by simp⟩

private theorem mapVarTokInv_step (onVarW : Word → Word) (cV kV : Nat)
    (hV : ∀ x, (onVarW x).length ≤ cV * (x.length + 1) ^ kV) (u acc : Word)
    (hacc : mapVarTokInv cV kV u acc) :
    acc.length ≤ (64 + 4 * (cV * 10 ^ kV + 2)) * (u.length + 1) ^ (kV + 2) ∧
      mapVarTokInv cV kV u (mapVarTokStepW onVarW acc u) := by
  let B := cV * 10 ^ kV + 2
  let cB := 64 + 4 * B
  rcases hacc with ⟨stk, revAcc, rem, rfl, hrem_le, hv, hrev_le⟩
  have h1 := pairWord_decomp_le u
  have h2 := pairWord_decomp_le (fstWord u)
  have hstk_len := validDepthStk_len_le hv
  have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have hle_u1 : (sndWord u).length - rem.length ≤ u.length + 1 := by omega
  have hcnt_le : 1 + 3 * ((sndWord u).length - rem.length) ≤ 4 * (u.length + 1) := by omega
  have hmax_le : 2 * ((sndWord (fstWord u)).length + 1 + 2 * ((sndWord u).length - rem.length)) + 1 ≤
      7 * (u.length + 1) := by omega
  have hstk_b : stk.length ≤ 28 * (u.length + 1) ^ 2 := by
    have hm := Nat.mul_le_mul hcnt_le hmax_le
    have h47 : 4 * (u.length + 1) * (7 * (u.length + 1)) = 28 * ((u.length + 1) * (u.length + 1)) := by
      rw [Nat.mul_assoc 4, Nat.mul_left_comm (u.length + 1) 7, ← Nat.mul_assoc 4 7]
    rw [h47] at hm
    rw [Nat.pow_two]; exact Nat.le_trans hstk_len hm
  have h2p : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ (kV + 2) := Nat.pow_le_pow_right hn1 (by omega)
  have h1p : 1 ≤ (u.length + 1) ^ (kV + 2) := Nat.one_le_pow _ _ hn1
  have hup1 : u.length + 1 ≤ (u.length + 1) ^ (kV + 2) := by
    have hu1 : u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
    conv_lhs => rw [hu1]
    exact Nat.pow_le_pow_right hn1 (Nat.le_add_left 1 (kV + 1))
  have hrev_b : revAcc.length ≤ B * (u.length + 1) ^ (kV + 2) := by
    have hm := Nat.mul_le_mul hle_u1 (Nat.le_refl (B * (u.length + 1) ^ (kV + 1)))
    have hmul : (u.length + 1) * (B * (u.length + 1) ^ (kV + 1)) = B * (u.length + 1) ^ (kV + 2) := by
      rw [Nat.pow_succ (u.length + 1) (kV + 1)]; ac_rfl
    exact Nat.le_trans hrev_le (hmul ▸ hm)
  have hlen_acc : (pairWord stk (pairWord revAcc rem)).length ≤ cB * (u.length + 1) ^ (kV + 2) := by
    rw [pairWord_length, pairWord_length]; dsimp only [cB]
    rw [Nat.add_mul, Nat.mul_assoc 4 B]
    have hrem_b : rem.length ≤ (u.length + 1) ^ (kV + 2) := by omega
    omega
  refine ⟨hlen_acc, ?_⟩
  unfold mapVarTokStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
  rcases hv with ⟨ds, rfl, hds_len, hds_max⟩
  cases hds0 : ds with
  | nil =>
      exact ⟨encWordList [], revAcc, rem, by simp [encWordList], hrem_le,
        ⟨[], rfl, Nat.zero_le _, by simp⟩, hrev_le⟩
  | cons d ds' =>
      cases hrm0 : rem with
      | nil =>
          rw [hds0, hrm0] at hds_len hds_max
          rw [hrm0] at hrev_le
          exact ⟨pairWord d (encWordList ds'), revAcc, [], by simp [encWordList], Nat.zero_le _,
            ⟨d :: ds', rfl, hds_len, hds_max⟩, hrev_le⟩
      | cons b bs =>
          rw [hrm0] at hrem_le
          simp only [encWordList, pairWord_isEmpty_eq_false, List.isEmpty_cons, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
          have hd_le : d.length ≤ (sndWord (fstWord u)).length + 1 + 2 * ((sndWord u).length - (b :: bs).length) := by
            simpa [hrm0] using hds_max d (by simp [hds0])
          have htok_le : (fstWord (b :: bs)).length ≤ (b :: bs).length := fstWord_length_le _
          have hrest_le : (sndWord (b :: bs)).length ≤ (sndWord u).length := by omega
          have hds'_len : ds'.length ≤ 1 + 3 * ((sndWord u).length - (b :: bs).length) := by
            have hds_c : (d :: ds').length = ds'.length + 1 := List.length_cons
            rw [hds0, hrm0, hds_c] at hds_len
            exact Nat.le_trans (Nat.le_succ ds'.length) hds_len
          have hv' := @pushChildDepthsW_valid _ _ d (fstWord (b :: bs)) (encWordList ds') hd_le
            (⟨ds', rfl, hds'_len, fun x hx => by
              simpa [hrm0] using hds_max x (by simp [hds0, hx])⟩ :
            ValidDepthStk (1 + 3 * ((sndWord u).length - (b :: bs).length))
              ((sndWord (fstWord u)).length + 1 + 2 * ((sndWord u).length - (b :: bs).length)) (encWordList ds'))
          have hv'' : ValidDepthStk (1 + 3 * ((sndWord u).length - (sndWord (b :: bs)).length))
              ((sndWord (fstWord u)).length + 1 + 2 * ((sndWord u).length - (sndWord (b :: bs)).length))
              (pushChildDepthsW d (fstWord (b :: bs)) (encWordList ds')) := by
            rcases hv' with ⟨ds2, h2eq, h2len, h2max⟩
            exact ⟨ds2, h2eq, by omega, fun x hx => Nat.le_trans (h2max x hx) (by omega)⟩
          have hd_tail : d.tail.length ≤ d.length := by cases d <;> simp
          have hdrop5 : (drop5W (fstWord (b :: bs))).length ≤ (fstWord (b :: bs)).length := drop5W_len_le _
          have hx_le : (pairWord (pairWord (fstWord (fstWord u)) d.tail) (drop5W (fstWord (b :: bs)))).length + 1 ≤
              10 * (u.length + 1) := by
            rw [pairWord_length, pairWord_length]; omega
          have hstep_b : (onVarW (pairWord (pairWord (fstWord (fstWord u)) d.tail)
                (drop5W (fstWord (b :: bs))))).length + 1 ≤ B * (u.length + 1) ^ (kV + 1) := by
            have ho := hV (pairWord (pairWord (fstWord (fstWord u)) d.tail) (drop5W (fstWord (b :: bs))))
            have hpow := Nat.pow_le_pow_left hx_le kV
            rw [Nat.mul_pow] at hpow
            have hpk : (u.length + 1) ^ kV ≤ (u.length + 1) ^ (kV + 1) := Nat.pow_le_pow_right hn1 (Nat.le_succ _)
            have hm := Nat.mul_le_mul_left cV (Nat.le_trans hpow (Nat.mul_le_mul_left (10 ^ kV) hpk))
            rw [← Nat.mul_assoc] at hm
            dsimp only [B]; rw [Nat.add_mul]
            have h2p' : 1 ≤ 2 * (u.length + 1) ^ (kV + 1) := by
              have := Nat.one_le_pow (kV + 1) (u.length + 1) hn1; omega
            omega
          by_cases hc : (!d.isEmpty && (take5W (fstWord (b :: bs)) == encTag5 0)) = true
          · simp only [hc, ite_true]
            refine ⟨pushChildDepthsW d (fstWord (b :: bs)) (encWordList ds'), _, sndWord (b :: bs), rfl,
              hrest_le, hv'', ?_⟩
            have hra := revAppendW_len_le
              (onVarW (pairWord (pairWord (fstWord (fstWord u)) d.tail) (drop5W (fstWord (b :: bs))))) revAcc
            rw [hrm0] at hrev_le
            have hsub1 : (sndWord u).length - (b :: bs).length + 1 ≤
                (sndWord u).length - (sndWord (b :: bs)).length := by omega
            have hm := Nat.mul_le_mul_right (B * (u.length + 1) ^ (kV + 1)) hsub1
            rw [Nat.add_mul, Nat.one_mul] at hm
            dsimp only [B] at hm hrev_le hstep_b ⊢
            omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            refine ⟨pushChildDepthsW d (fstWord (b :: bs)) (encWordList ds'), _, sndWord (b :: bs), rfl,
              hrest_le, hv'', ?_⟩
            rw [pairWord_length]; rw [hrm0] at hrev_le
            have hsub1 : (sndWord u).length - (b :: bs).length + 1 ≤
                (sndWord u).length - (sndWord (b :: bs)).length := by omega
            have htok_b : 2 * (fstWord (b :: bs)).length + 1 ≤ B * (u.length + 1) ^ (kV + 1) := by
              have h1k : 1 ≤ (u.length + 1) ^ (kV + 1) := Nat.one_le_pow _ _ hn1
              have huk : u.length + 1 ≤ (u.length + 1) ^ (kV + 1) := by
                have hu1 : u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
                conv_lhs => rw [hu1]
                exact Nat.pow_le_pow_right hn1 (Nat.le_add_left 1 kV)
              dsimp only [B]; rw [Nat.add_mul]; omega
            have hm := Nat.mul_le_mul_right (B * (u.length + 1) ^ (kV + 1)) hsub1
            rw [Nat.add_mul, Nat.one_mul] at hm
            dsimp only [B] at hm hrev_le htok_b ⊢
            omega

private theorem core_mapVarTokW {onVarW : Word → Word} (hon : CorePolyTimeFn onVarW)
    (cV kV : Nat) (hV : ∀ x, (onVarW x).length ≤ cV * (x.length + 1) ^ kV) :
    CorePolyTimeFn (mapVarTokW onVarW) := by
  have hstk := core_fst_of core_fst
  have hrev := core_fst_of (core_snd_of core_fst)
  have hrem := core_snd_of (core_snd_of core_fst)
  have henv := core_fst_of (core_fst_of core_snd)
  have hd := core_fst_of hstk
  have htok := core_fst_of hrem
  have hst : CorePolyTimeFn (fun p => mapVarTokStepW onVarW (fstWord p) (sndWord p)) :=
    (core_iteBool (core_orBool (core_isNil_of hstk) (core_isNil_of hrem)) core_fst
      (core_iteBool (core_andBool (core_isNonEmpty hd) (core_tagEq htok 0))
        (core_pair (core_pushChildDepths hd htok (core_snd_of hstk))
          (core_pair (core_revAppend (core_comp hon (core_pair (core_pair henv (core_tailW_of hd))
            (core_drop5_of htok))) hrev) (core_snd_of hrem)))
        (core_pair (core_pushChildDepths hd htok (core_snd_of hstk))
          (core_pair (core_pair htok hrev) (core_snd_of hrem))))).of_eq fun _ => rfl
  have hloop := core_iter_env (step := fun a u => mapVarTokStepW onVarW a u)
    (core_comp (core_listLen core_id) core_snd)
    (core_pair (core_pair (core_consBit_of (core_snd_of core_fst) true) (core_const []))
      (core_pair (core_const []) core_snd))
    hst (mapVarTokInv cV kV) (64 + 4 * (cV * 10 ^ kV + 2)) (kV + 2)
    (mapVarTokInv_init cV kV) (mapVarTokInv_step onVarW cV kV hV)
  exact core_revList (core_fst_of (core_snd_of hloop))

private theorem mapVarTokW_inv_bound (onVarW : Word → Word)
    (cV kV : Nat) (hV : ∀ x, (onVarW x).length ≤ cV * (x.length + 1) ^ kV) (u : Word) :
    (mapVarTokW onVarW u).length ≤ (64 + 4 * (cV * 10 ^ kV + 2)) * (u.length + 1) ^ (kV + 2) := by
  have hiter : ∀ n, mapVarTokInv cV kV u (Nat.iterate (fun a => mapVarTokStepW onVarW a u) n
      (pairWord (pairWord (true :: sndWord (fstWord u)) []) (pairWord [] (sndWord u)))) := by
    intro n; induction n with
    | zero => exact mapVarTokInv_init cV kV u
    | succ n ih => rw [Function.iterate_succ_apply']; exact (mapVarTokInv_step onVarW cV kV hV u _ ih).2
  have hfin := hiter (listLenW (sndWord u)).length
  have hfin_b := (mapVarTokInv_step onVarW cV kV hV u _ hfin).1
  unfold mapVarTokW
  exact Nat.le_trans (revListW_len_le _) (Nat.le_trans (fstWord_length_le _)
    (Nat.le_trans (sndWord_length_le _) hfin_b))

private def onVarShiftW (p : Word) : Word :=
  let off := fstWord (fstWord p)
  let d := sndWord (fstWord p)
  let i := sndWord p
  let i' := if ltNatW i d then i else i ++ off
  pairWord (encTag5 0 ++ i') []

private theorem core_onVarShift : CorePolyTimeFn onVarShiftW :=
  let hoff := core_fst_of core_fst
  let hd := core_snd_of core_fst
  let hi := core_snd
  (core_pair (core_append (core_const (encTag5 0))
    (core_iteBool (core_ltNat hi hd) hi (core_append hi hoff))) (core_const [])).of_eq fun _ => rfl

private theorem onVarShiftW_len_le (p : Word) : (onVarShiftW p).length ≤ 14 * (p.length + 1) ^ 1 := by
  have h1 := pairWord_decomp_le p
  have h2 := pairWord_decomp_le (fstWord p)
  unfold onVarShiftW
  rw [pairWord_length, List.length_nil, Nat.add_zero, Nat.pow_one]
  split_ifs <;> simp [encTag5] <;> omega

/-- Word-level `shiftToks` realizing `shiftToks d₀ off (toToks t)`. -/
def shiftTokW (d0 off ts : Word) : Word :=
  mapVarTokW onVarShiftW (pairWord (pairWord off d0) ts)

/-- `shiftTokW` simulates `shiftToks` on serialized terms. -/
theorem shiftTokW_enc (d0 off : Nat) (t : LLLTerm) :
    shiftTokW (encNat d0) (encNat off) (encTokList (toToks t)) =
      encTokList (shiftToks d0 off (toToks t)) := by
  refine mapVarTokW_enc _ onVarShiftW (encNat off) (fun d i => ?_) d0 t
  simp only [onVarShiftW, fstWord_pairWord, sndWord_pairWord, ltNatW_encNat, encTokList,
    encWordList, List.map_cons, List.map_nil]
  by_cases h : i < d
  · simp [h, encTok, LLLTok.tag, LLLTok.payload]
  · simp [h, encTok, LLLTok.tag, LLLTok.payload, encNat]

private theorem core_shiftTok {fd foff fts : Word → Word}
    (hd : CorePolyTimeFn fd) (hoff : CorePolyTimeFn foff) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => shiftTokW (fd x) (foff x) (fts x)) :=
  (core_comp (core_mapVarTokW core_onVarShift 14 1 onVarShiftW_len_le)
    (core_pair (core_pair hoff hd) hts)).of_eq fun _ => rfl

private theorem shiftTokW_len_le (d0 off ts : Word) :
    (shiftTokW d0 off ts).length ≤
      (64 + 4 * (14 * 10 ^ 1 + 2)) * (2 * (2 * off.length + d0.length + 1) + ts.length + 2) ^ 3 := by
  have h := mapVarTokW_inv_bound onVarShiftW 14 1 onVarShiftW_len_le (pairWord (pairWord off d0) ts)
  simpa [shiftTokW, pairWord_length] using h

private def onVarSubstW (p : Word) : Word :=
  let env := fstWord (fstWord p)
  let vals := fstWord env
  let drop := fstWord (sndWord env)
  let shiftOut := sndWord (sndWord env)
  let b := sndWord (fstWord p)
  let x := sndWord p
  let xb := subNatW x b
  if ltNatW x b then pairWord (encTag5 0 ++ x) []
  else if ltNatW xb drop then
    let item := nthListW xb vals
    let v := if item.isEmpty then pairWord (encTag5 0) [] else item
    shiftTokW [] b v
  else
    pairWord (encTag5 0 ++ (b ++ shiftOut ++ subNatW xb drop)) []

private theorem core_onVarSubst : CorePolyTimeFn onVarSubstW := by
  have henv := core_fst_of core_fst
  have hvals := core_fst_of henv
  have hdrop := core_fst_of (core_snd_of henv)
  have hsh := core_snd_of (core_snd_of henv)
  have hb := core_snd_of core_fst
  have hx := core_snd
  have hxb := core_subNat hx hb
  have hitem := core_nthList hxb hvals
  have hv := core_iteBool (core_isNil_of hitem) (core_const (pairWord (encTag5 0) [])) hitem
  exact (core_iteBool (core_ltNat hx hb)
    (core_pair (core_append (core_const (encTag5 0)) hx) (core_const []))
    (core_iteBool (core_ltNat hxb hdrop)
      (core_shiftTok (core_const []) hb hv)
      (core_pair (core_append (core_const (encTag5 0))
        (core_append hb (core_append hsh (core_subNat hxb hdrop)))) (core_const [])))).of_eq fun _ => by
    simp [onVarSubstW, List.append_assoc]

private theorem subNatW_len_le (a b : Word) : (subNatW a b).length ≤ a.length := by
  unfold subNatW
  have h : ∀ n (w : Word), (Nat.iterate List.tail n w).length ≤ w.length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih =>
        intro w; rw [Function.iterate_succ_apply']
        exact Nat.le_trans (by cases Nat.iterate List.tail n w <;> simp) (ih w)
  exact h b.length a

/-- Bit-length bound `(nthListW idx xs).length ≤ xs.length`. -/
theorem nthListW_len_le (idx xs : Word) : (nthListW idx xs).length ≤ xs.length := by
  unfold nthListW
  have hinv : ∀ n a, (sndWord (Nat.iterate nthListStepW n a)).length ≤ (sndWord a).length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih =>
        intro a; rw [Function.iterate_succ_apply']
        have hst : ∀ z, (sndWord (nthListStepW z)).length ≤ (sndWord z).length := by
          intro z; unfold nthListStepW; split_ifs
          · exact Nat.le_refl _
          · simp [sndWord_length_le]
        exact Nat.le_trans (hst _) (ih a)
  exact Nat.le_trans (fstWord_length_le _) (by simpa using hinv idx.length (pairWord idx xs))

private theorem shiftTokW_len_le_640 (d0 off ts : Word) :
    (shiftTokW d0 off ts).length ≤ 640 * (2 * (2 * off.length + d0.length + 1) + ts.length + 2) ^ 3 :=
  Nat.le_trans (shiftTokW_len_le d0 off ts)
    (Nat.mul_le_mul_right _ (by decide : 64 + 4 * (14 * 10 ^ 1 + 2) ≤ 640))

private theorem onVarSubst_const_le : 640 * 15 ^ 3 ≤ 2560000 := by decide

private theorem onVarSubstW_len_le (p : Word) :
    (onVarSubstW p).length ≤ 2560000 * (p.length + 1) ^ 3 := by
  have h1 := pairWord_decomp_le p
  have h2 := pairWord_decomp_le (fstWord p)
  have h3 := pairWord_decomp_le (fstWord (fstWord p))
  have h4 := pairWord_decomp_le (sndWord (fstWord (fstWord p)))
  have hn1 : 1 ≤ p.length + 1 := Nat.succ_pos _
  have hup3 : p.length + 1 ≤ (p.length + 1) ^ 3 := by
    have hu1 : p.length + 1 = (p.length + 1) ^ 1 := (Nat.pow_one _).symm
    conv_lhs => rw [hu1]
    exact Nat.pow_le_pow_right hn1 (by omega)
  have h1p : 1 ≤ (p.length + 1) ^ 3 := Nat.one_le_pow _ _ hn1
  unfold onVarSubstW
  dsimp only
  by_cases c1 : ltNatW (sndWord p) (sndWord (fstWord p)) = true
  · simp only [c1, ite_true, pairWord_length, List.length_nil, List.length_append]
    have htag : (encTag5 0).length = 5 := by decide
    omega
  simp only [c1, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : ltNatW (subNatW (sndWord p) (sndWord (fstWord p)))
      (fstWord (sndWord (fstWord (fstWord p)))) = true
  · simp only [c2, ite_true]
    have hv_le : (if (nthListW (subNatW (sndWord p) (sndWord (fstWord p)))
          (fstWord (fstWord (fstWord p)))).isEmpty then pairWord (encTag5 0) []
          else nthListW (subNatW (sndWord p) (sndWord (fstWord p))) (fstWord (fstWord (fstWord p)))).length ≤
        p.length + 11 := by
      have hnl := nthListW_len_le (subNatW (sndWord p) (sndWord (fstWord p))) (fstWord (fstWord (fstWord p)))
      have htag : (encTag5 0).length = 5 := by decide
      split_ifs
      · rw [pairWord_length, List.length_nil]; omega
      · omega
    generalize (if (nthListW (subNatW (sndWord p) (sndWord (fstWord p)))
          (fstWord (fstWord (fstWord p)))).isEmpty then pairWord (encTag5 0) []
          else nthListW (subNatW (sndWord p) (sndWord (fstWord p))) (fstWord (fstWord (fstWord p)))) = v at hv_le ⊢
    have hsh := shiftTokW_len_le_640 [] (sndWord (fstWord p)) v
    simp only [List.length_nil] at hsh
    have harg : 2 * (2 * (sndWord (fstWord p)).length + 0 + 1) + v.length + 2 ≤ 15 * (p.length + 1) := by
      omega
    have hpow := Nat.pow_le_pow_left harg 3
    have hm1 : 640 * (2 * (2 * (sndWord (fstWord p)).length + 0 + 1) + v.length + 2) ^ 3 ≤
        (640 * 15 ^ 3) * (p.length + 1) ^ 3 := by
      rw [Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.mul_le_mul_left 640 hpow
    have hstep1 : 640 * (2 * (2 * (sndWord (fstWord p)).length + 0 + 1) + v.length + 2) ^ 3 ≤
        2560000 * (p.length + 1) ^ 3 :=
      Nat.le_trans hm1 (Nat.mul_le_mul_right ((p.length + 1) ^ 3) onVarSubst_const_le)
    exact Nat.le_trans hsh hstep1
  · simp only [c2, Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_nil, List.length_append]
    have hsb := subNatW_len_le (subNatW (sndWord p) (sndWord (fstWord p)))
      (fstWord (sndWord (fstWord (fstWord p))))
    have hsb1 := subNatW_len_le (sndWord p) (sndWord (fstWord p))
    have htag : (encTag5 0).length = 5 := by decide
    omega

private theorem toToks_len_pos_sound : ∀ t : LLLTerm, 1 ≤ (toToks t).length
  | .contractBang scrut _ =>
      Nat.le_trans (toToks_len_pos_sound scrut) (by simp [toToks]; omega)
  | .var _ | .unitVal => by simp [toToks]
  | .letUnit _ _ | .lam _ _ | .app _ _ | .pair _ _ | .letPair _ _ | .inl _ _ | .inr _ _
  | .caseSum _ _ _ _ | .tLam _ | .tApp _ _ | .paraProm _ _ | .weakenBang _ _ => by
      simp only [toToks, List.length_append, List.length_cons, List.length_nil]
      omega
  | .lightProm arg? _ => by
      cases arg?
      · simp only [toToks, List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [toToks, List.length_append, List.length_cons, List.length_nil]
        omega

/-- Word-level `substGenToks` realizing generalized parallel substitution on serialized terms. -/
def substGenTokW (vals drop shiftOut ts : Word) : Word :=
  mapVarTokW onVarSubstW (pairWord (pairWord (pairWord vals (pairWord drop shiftOut)) []) ts)

/-- `substGenTokW` simulates `substGenToks` on serialized variable-substitution lists and terms. -/
theorem substGenTokW_enc (vs : List LLLTerm) (drop shiftOut : Nat) (u : LLLTerm) :
    substGenTokW (encTokListList (vs.map toToks)) (encNat drop) (encNat shiftOut) (encTokList (toToks u)) =
      encTokList (substGenToks (vs.map toToks) drop shiftOut (toToks u)) := by
  refine mapVarTokW_enc _ onVarSubstW (pairWord (encTokListList (vs.map toToks))
      (pairWord (encNat drop) (encNat shiftOut))) (fun d i => ?_) 0 u
  simp only [onVarSubstW, fstWord_pairWord, sndWord_pairWord, ltNatW_encNat, subNatW_encNat]
  by_cases hi : i < d
  · simp [hi, encTokList, encWordList, encTok, LLLTok.tag, LLLTok.payload]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : i - d < drop
    · simp only [hd, decide_true, ↓reduceIte, encTokListList, List.map_map]
      rw [nthListW_encWordList]
      let mapped := List.map (encTokList ∘ toToks) vs
      change shiftTokW [] (encNat d)
        (if (mapped[i - d]?.getD []).isEmpty then pairWord (encTag5 0) []
         else mapped[i - d]?.getD []) = _
      have hshift_eq : ∀ t : LLLTerm,
          shiftTokW (encNat 0) (encNat d) (encTokList (toToks t)) =
            encTokList (shiftToks 0 d (toToks t)) := fun t => shiftTokW_enc 0 d t
      let rawToks := vs.map toToks
      have hget_map : rawToks[i - d]?.getD [.var 0] =
          toToks (vs[i - d]?.getD (.var 0)) := by
        dsimp only [rawToks]
        rw [List.getElem?_map]
        cases vs[i - d]? with
        | none => rfl
        | some t => rfl
      rw [show List.map toToks vs = rawToks from rfl, hget_map, ← hshift_eq, show encNat 0 = [] from rfl]
      congr 1
      dsimp only [mapped]
      rw [List.getElem?_map]
      cases hvs : vs[i - d]? with
      | none => rfl
      | some t =>
          have hpos : 1 ≤ (toToks t).length := toToks_len_pos_sound t
          have hne : (encTokList (toToks t)).isEmpty = false := by
            have hle := toToks_len_le_encTokList (toToks t)
            cases htok : encTokList (toToks t) with
            | nil =>
                rw [htok] at hle
                simp only [List.length_nil] at hle
                exact absurd (Nat.le_trans hpos hle) (Nat.not_succ_le_zero 0)
            | cons _ _ => rfl
          simp [Function.comp_def, hne]
    · simp only [hd, ↓reduceIte, decide_false, Bool.false_eq_true, encTokList, encWordList,
        List.map_cons, List.map_nil]
      have htok : encTok (.var (d + shiftOut + (i - d - drop))) =
          encTag5 0 ++ encNat d ++ encNat shiftOut ++ encNat (i - d - drop) := by
        unfold encTok LLLTok.tag LLLTok.payload encNat
        rw [List.replicate_add, List.replicate_add]
        simp only [List.append_assoc]
      rw [htok]
      simp only [encNat, List.append_assoc]

private theorem core_substGenTok {fv fdr fsh fts : Word → Word}
    (hv : CorePolyTimeFn fv) (hdr : CorePolyTimeFn fdr)
    (hsh : CorePolyTimeFn fsh) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => substGenTokW (fv x) (fdr x) (fsh x) (fts x)) :=
  (core_comp (core_mapVarTokW core_onVarSubst 2560000 3 onVarSubstW_len_le)
    (core_pair (core_pair (core_pair hv (core_pair hdr hsh)) (core_const [])) hts)).of_eq fun _ => rfl

private def flattenStepW (acc : Word) : Word :=
  let rem := fstWord acc
  let revOut := sndWord acc
  if rem.isEmpty then acc else pairWord (sndWord rem) (revAppendW (fstWord rem) revOut)

/-- Flatten an `encWordList`-encoded list of `encWordList`s into one `encWordList`. -/
def flattenW (xss : Word) : Word :=
  revListW (sndWord (Nat.iterate flattenStepW xss.length (pairWord xss [])))

/-- `flattenW` realizes `List.flatten` on `encTokListList`. -/
theorem flattenW_encTokListList (xss : List (List LLLTok)) :
    flattenW (encTokListList xss) = encTokList xss.flatten := by
  suffices ∀ (xs : List (List LLLTok)) (revAcc : List LLLTok) (n : Nat), xs.length ≤ n →
      Nat.iterate flattenStepW n (pairWord (encTokListList xs) (encTokList revAcc)) =
        pairWord [] (encTokList (xs.flatten.reverse ++ revAcc)) by
    have hge := encWordList_length_ge (xss.map encTokList)
    have h := this xss [] (encTokListList xss).length (by simpa [encTokListList] using hge)
    unfold flattenW
    change revListW (sndWord (Nat.iterate flattenStepW (encTokListList xss).length
      (pairWord (encTokListList xss) (encTokList [])))) = _
    rw [h, sndWord_pairWord]
    simp only [List.append_nil, encTokList, revListW_encWordList, ← List.map_reverse, List.reverse_reverse]
  intro xs; induction xs with
  | nil =>
      intro revAcc n _
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply]
          simpa [flattenStepW, encTokListList, encWordList] using ih
  | cons x xs ih =>
      intro revAcc n hn
      cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          have hne : (encTokListList (x :: xs)).isEmpty = false := by
            simp [encTokListList, encWordList, pairWord_isEmpty_eq_false]
          have hst : flattenStepW (pairWord (encTokListList (x :: xs)) (encTokList revAcc)) =
              pairWord (encTokListList xs) (encTokList (x.reverse ++ revAcc)) := by
            simp only [flattenStepW, fstWord_pairWord, sndWord_pairWord, encTokListList, encWordList,
              List.map_cons, pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte,
              encTokList, revAppendW_encWordList, List.map_append, List.map_reverse]
          rw [hst, ih (x.reverse ++ revAcc) n' (by simp at hn; exact hn)]
          simp [List.flatten, List.reverse_append, List.append_assoc]

/-- Bit-length bound `(flattenW xss).length ≤ xss.length`. -/
theorem flattenW_len_le (xss : Word) : (flattenW xss).length ≤ xss.length := by
  have hst : ∀ z, (fstWord (flattenStepW z)).length + (sndWord (flattenStepW z)).length ≤
      (fstWord z).length + (sndWord z).length := by
    intro z; unfold flattenStepW; dsimp only
    cases hrm : fstWord z with
    | nil => simp [hrm]
    | cons b bs =>
        have hif : (if (b :: bs).isEmpty then z else pairWord (sndWord (b :: bs))
              (revAppendW (fstWord (b :: bs)) (sndWord z))) =
            pairWord (sndWord (b :: bs)) (revAppendW (fstWord (b :: bs)) (sndWord z)) := rfl
        have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
        have hra := revAppendW_len_le (fstWord (b :: bs)) (sndWord z)
        rw [hif, fstWord_pairWord, sndWord_pairWord]
        omega
  have hinv : ∀ n a,
      (fstWord (Nat.iterate flattenStepW n a)).length + (sndWord (Nat.iterate flattenStepW n a)).length ≤
        (fstWord a).length + (sndWord a).length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih => intro a; rw [Function.iterate_succ_apply']; exact Nat.le_trans (hst _) (ih a)
  have h := hinv xss.length (pairWord xss [])
  simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.add_zero] at h
  unfold flattenW
  exact Nat.le_trans (revListW_len_le _) (by omega)

/-- `flattenW` combinator in `CorePolyTimeFn`. -/
theorem core_flattenW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => flattenW (f x)) := by
  have hstep : CorePolyTimeFn flattenStepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_snd_of core_fst) (core_revAppend (core_fst_of core_fst) core_snd))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn flattenW :=
    core_revList (core_snd_of (core_iter_env (step := fun a _ => flattenStepW a)
      core_id (core_pair core_id (core_const [])) (core_comp hstep core_fst)
      (fun u acc => ∃ rm ro, acc = pairWord rm ro ∧ rm.length + ro.length ≤ u.length) 3 1
      (fun u => ⟨u, [], rfl, by simp⟩)
      (fun u acc ⟨rm, ro, hacc, hle⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rm with
        | nil => exact ⟨[], ro, by simp [flattenStepW], hle⟩
        | cons b bs =>
            refine ⟨sndWord (b :: bs), revAppendW (fstWord (b :: bs)) ro, by
              simp [flattenStepW, pairWord_isEmpty_eq_false], ?_⟩
            have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
            have hra := revAppendW_len_le (fstWord (b :: bs)) ro
            omega)))
  exact core_comp hbase hf

private def sgBoundC : Nat := (64 + 4 * (2560000 * 10 ^ 3 + 2)) * 32 ^ 5

private theorem substGenTokW_len_le (vals drop shiftOut ts : Word) :
    (substGenTokW vals drop shiftOut ts).length ≤
      (64 + 4 * (2560000 * 10 ^ 3 + 2)) *
        (2 * (2 * (2 * vals.length + (2 * drop.length + shiftOut.length + 1) + 1) + 0 + 1) + ts.length + 2) ^ 5 := by
  have h := mapVarTokW_inv_bound onVarSubstW 2560000 3 onVarSubstW_len_le
    (pairWord (pairWord (pairWord vals (pairWord drop shiftOut)) []) ts)
  simpa [substGenTokW, pairWord_length] using h

private theorem substGenTokW_len_le_sg (vals drop shiftOut ts : Word) {m : Nat}
    (hv : vals.length ≤ m) (hd : drop.length ≤ m) (hs : shiftOut.length ≤ m) (ht : ts.length ≤ m) :
    (substGenTokW vals drop shiftOut ts).length ≤ sgBoundC * (m + 1) ^ 5 := by
  have h := substGenTokW_len_le vals drop shiftOut ts
  have harg : 2 * (2 * (2 * vals.length + (2 * drop.length + shiftOut.length + 1) + 1) + 0 + 1) +
      ts.length + 2 ≤ 32 * (m + 1) := by omega
  have hpow := Nat.pow_le_pow_left harg 5
  have hm := Nat.mul_le_mul_left (64 + 4 * (2560000 * 10 ^ 3 + 2)) hpow
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hm
  exact Nat.le_trans h hm

/-- Binary-word encoding of an `Option Word` (`none => []`, `some w => pairWord [true] w`). -/
def encOptWord : Option Word → Word
  | none => []
  | some w => pairWord [true] w

/-- `encOptWord none` is empty. -/
theorem encOptWord_isEmpty_none : (encOptWord none).isEmpty = true := rfl

/-- `encOptWord (some w)` is non-empty. -/
theorem encOptWord_isEmpty_some (w : Word) : (encOptWord (some w)).isEmpty = false := by
  simp [encOptWord, pairWord_isEmpty_eq_false]

private def findStep12W (b k rpv rpf rest remA : Word) : Word :=
  let vals := revListW (pairWord (shiftTokW [] k remA) rpv)
  let body' := substGenTokW vals (true :: k) k b
  let hdr := encTag5 14 ++ k ++ listLenW rest
  let res := pairWord hdr (appendListW (revListW rpf) (appendListW (flattenW rest) body'))
  pairWord (pairWord [true] res) (pairWord (pairWord k rpv) (pairWord rpf rest))

private def findStep13W (b k rpv rpf rest remA : Word) : Word :=
  let sp := splitSubtreeW remA
  let s := fstWord sp
  let b0 := sndWord sp
  let vals := revListW (pairWord (shiftTokW [] k b0) rpv)
  let body' := substGenTokW vals (true :: k) (true :: k) b
  let hdr := encTag5 14 ++ (true :: k) ++ listLenW rest
  let res := pairWord hdr (appendListW (revListW rpf) (appendListW (appendListW s (flattenW rest)) body'))
  pairWord (pairWord [true] res) (pairWord (pairWord k rpv) (pairWord rpf rest))

private def findStep14W (b k rpv rpf rest tok remA : Word) : Word :=
  let mTok := drop5W tok
  let sp := splitManySubtreesW mTok remA
  let iargs := fstWord sp
  let b0 := sndWord sp
  let vals := revListW (pairWord (shiftTokW [] k b0) rpv)
  let body' := substGenTokW vals (true :: k) (k ++ mTok) b
  let hdr := encTag5 14 ++ k ++ mTok ++ listLenW rest
  let res := pairWord hdr
    (appendListW (revListW rpf) (appendListW (appendListW (flattenW iargs) (flattenW rest)) body'))
  pairWord (pairWord [true] res) (pairWord (pairWord k rpv) (pairWord rpf rest))

private def findStepOthW (k rpv rpf a rest : Word) : Word :=
  let varTok := pairWord (encTag5 0 ++ k) []
  pairWord [] (pairWord (pairWord (true :: k) (pairWord varTok rpv))
    (pairWord (revAppendW a rpf) rest))

private def findParaStepW (acc u : Word) : Word :=
  let b := fstWord u
  let out := fstWord acc
  let s1 := fstWord (sndWord acc)
  let s2 := sndWord (sndWord acc)
  let k := fstWord s1
  let revPfxVars := sndWord s1
  let revPfxFlat := fstWord s2
  let rem := sndWord s2
  if !(out.isEmpty) || rem.isEmpty then acc
  else
    let a := fstWord rem
    let rest := sndWord rem
    let tok := fstWord a
    let remA := sndWord a
    let tg := take5W tok
    if tg == encTag5 12 then findStep12W b k revPfxVars revPfxFlat rest remA
    else if tg == encTag5 13 then findStep13W b k revPfxVars revPfxFlat rest remA
    else if tg == encTag5 14 then findStep14W b k revPfxVars revPfxFlat rest tok remA
    else findStepOthW k revPfxVars revPfxFlat a rest

private def findParaBoxTokPairW (u : Word) : Word :=
  fstWord (Nat.iterate (fun st => findParaStepW st u) (sndWord u).length
    (pairWord [] (pairWord (pairWord [] []) (pairWord [] (sndWord u)))))

/-- Word-level `findParaBoxToks b [] args` returning `encOptWord (some res)` or `[]` (`none`). -/
def findParaBoxTokW (b args : Word) : Word :=
  findParaBoxTokPairW (pairWord b args)

private theorem list_range_reverse_succ (n : Nat) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append]; rfl

private theorem listLenW_encTokListList (xss : List (List LLLTok)) :
    listLenW (encTokListList xss) = encNat xss.length := by
  simp [encTokListList, listLenW_encWordList]

/-- `(xs.map toToks).flatten = toToksList xs`. -/
theorem flatten_map_toToks_sound (xs : List LLLTerm) :
    (xs.map toToks).flatten = toToksList xs := by
  induction xs with | nil => rfl | cons x xs ih => simp [toToksList, ih]

private theorem findParaStepW_nonbox (b tm : LLLTerm) (pfx rest : List LLLTerm) (uArgs : Word)
    (ht12 : take5W (fstWord (encTokList (toToks tm))) ≠ encTag5 12)
    (ht13 : take5W (fstWord (encTokList (toToks tm))) ≠ encTag5 13)
    (ht14 : take5W (fstWord (encTokList (toToks tm))) ≠ encTag5 14) :
    findParaStepW (pairWord [] (pairWord (pairWord (encNat pfx.length)
      (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
      (pairWord (encTokList (pfx.map toToks).flatten.reverse)
        (encTokListList ((tm :: rest).map toToks)))))
      (pairWord (encTokList (toToks b)) uArgs) =
    pairWord [] (pairWord (pairWord (encNat (pfx ++ [tm]).length)
      (encWordList ((List.range (pfx ++ [tm]).length).reverse.map fun j => encTokList [.var j])))
      (pairWord (encTokList ((pfx ++ [tm]).map toToks).flatten.reverse)
        (encTokListList (rest.map toToks)))) := by
  have hk_succ : true :: encNat pfx.length = encNat (pfx ++ [tm]).length := by
    simp [encNat, List.replicate_succ]
  have hrpv_eq : pairWord (pairWord (encTag5 0 ++ encNat pfx.length) [])
      (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])) =
      encWordList ((List.range (pfx ++ [tm]).length).reverse.map fun j => encTokList [.var j]) := by
    rw [List.length_append, List.length_singleton, list_range_reverse_succ, List.map_cons, encWordList]
    exact congrArg (fun x => pairWord x _)
      (by simp [encTokList, encWordList, encTok, LLLTok.tag, LLLTok.payload])
  have hrpf_eq : revAppendW (encTokList (toToks tm)) (encTokList (pfx.map toToks).flatten.reverse) =
      encTokList ((pfx ++ [tm]).map toToks).flatten.reverse := by
    simp only [encTokList, revAppendW_encWordList, ← List.map_append, List.map_append,
      List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.reverse_append, List.map_reverse]
  simp only [findParaStepW, findStepOthW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
    Bool.not_true, Bool.false_or, encTokListList, List.map_cons, encWordList,
    pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte]
  simp only [beq_iff_eq, ht12, ht13, ht14, ↓reduceIte]
  rw [hk_succ, hrpv_eq, hrpf_eq]

private theorem findParaStepW_enc (b : LLLTerm) :
    ∀ (rest pfx : List LLLTerm) (n : Nat), rest.length ≤ n →
      fstWord (Nat.iterate (fun a => findParaStepW a
        (pairWord (encTokList (toToks b)) (encTokListList (pfx.map toToks ++ rest.map toToks)))) n
        (pairWord [] (pairWord (pairWord (encNat pfx.length)
          (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
          (pairWord (encTokList (pfx.map toToks).flatten.reverse) (encTokListList (rest.map toToks)))))) =
      encOptWord ((findParaBoxToks (toToks b) (pfx.map toToks) (rest.map toToks)).map encTokList)
  | [], pfx, n, _ => by
      have h0 : ∀ m, fstWord (Nat.iterate (fun a => findParaStepW a (pairWord (encTokList (toToks b))
          (encTokListList (pfx.map toToks ++ ([] : List LLLTerm).map toToks)))) m
          (pairWord [] (pairWord (pairWord (encNat pfx.length)
            (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
            (pairWord (encTokList (pfx.map toToks).flatten.reverse) (encTokListList []))))) = [] := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
            rw [Function.iterate_succ_apply]
            have hst : findParaStepW (pairWord [] (pairWord (pairWord (encNat pfx.length)
                (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
                (pairWord (encTokList (pfx.map toToks).flatten.reverse) (encTokListList []))))
                (pairWord (encTokList (toToks b))
                  (encTokListList (pfx.map toToks ++ ([] : List LLLTerm).map toToks))) =
                pairWord [] (pairWord (pairWord (encNat pfx.length)
                  (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
                  (pairWord (encTokList (pfx.map toToks).flatten.reverse) (encTokListList []))) := by
              simp [findParaStepW, encTokListList, encWordList]
            rw [hst]; exact ih
      simpa [findParaBoxToks, encOptWord] using h0 n
  | a :: rest, pfx, n, hn => by
      cases n with
      | zero => simp at hn
      | succ n' =>
          have hiter_done : ∀ (uArgs : Word) w s1 s2 m,
              fstWord (Nat.iterate (fun st => findParaStepW st (pairWord (encTokList (toToks b)) uArgs)) m
                (pairWord (pairWord [true] w) (pairWord s1 s2))) = pairWord [true] w := by
            intro uArgs w s1 s2 m; induction m with
            | zero => simp [fstWord_pairWord]
            | succ m ih =>
                rw [Function.iterate_succ_apply]
                have hst : findParaStepW (pairWord (pairWord [true] w) (pairWord s1 s2))
                    (pairWord (encTokList (toToks b)) uArgs) =
                    pairWord (pairWord [true] w) (pairWord s1 s2) := by
                  simp [findParaStepW, pairWord_isEmpty_eq_false]
                rw [hst]; exact ih
          have hvals_fn : ∀ (b0 : LLLTerm),
              revListW (pairWord (shiftTokW [] (encNat pfx.length) (encTokList (toToks b0)))
                (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j]))) =
              encTokListList ((List.map (fun j => [.var j]) (List.range pfx.length)) ++
                [shiftToks 0 pfx.length (toToks b0)]) := by
            intro b0
            rw [show encNat pfx.length = encNat pfx.length from rfl,
              show ([] : Word) = encNat 0 from rfl, shiftTokW_enc]
            change revListW (encWordList (encTokList (shiftToks 0 pfx.length (toToks b0)) ::
              ((List.range pfx.length).reverse.map fun j => encTokList [.var j]))) = _
            rw [revListW_encWordList, List.reverse_cons, List.map_reverse, List.reverse_reverse]
            simp only [encTokListList, encWordList, List.map_append, List.map_cons, List.map_nil,
              List.map_map, Function.comp_def]
          have hvals_toks : ∀ (b0 : LLLTerm),
              (List.map (fun j => [.var j]) (List.range pfx.length) ++
                [shiftToks 0 pfx.length (toToks b0)]) =
              ((List.range pfx.length).map LLLTerm.var ++
                [rename (liftRen 0 (· + pfx.length)) b0]).map toToks := by
            intro b0
            rw [List.map_append, List.map_map, shiftToks_toToks]
            rfl
          rw [Function.iterate_succ_apply]
          have ha_nonempty : (encTokListList ((a :: rest).map toToks)).isEmpty = false := by
            simp [encTokListList, encWordList, pairWord_isEmpty_eq_false]
          have hpfx_len : (pfx.map toToks).length = pfx.length := List.length_map _
          cases ha : a with
          | lightProm arg? b0 =>
              cases arg? with
              | none =>
                  have hstep12 : ∀ uArgs : Word, findParaStepW
                      (pairWord [] (pairWord (pairWord (encNat pfx.length)
                        (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
                        (pairWord (encTokList (pfx.map toToks).flatten.reverse)
                          (encTokListList ((LLLTerm.lightProm none b0 :: rest).map toToks)))))
                      (pairWord (encTokList (toToks b)) uArgs) =
                      findStep12W (encTokList (toToks b)) (encNat pfx.length)
                        (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j]))
                        (encTokList (pfx.map toToks).flatten.reverse)
                        (encTokListList (rest.map toToks)) (encTokList (toToks b0)) := by
                    intro uArgs
                    simp only [findParaStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
                      Bool.not_true, Bool.false_or, encTokListList, List.map_cons, encWordList,
                      pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte, toToks,
                      encTokList_cons_eq, take5W_encTok, LLLTok.tag, beq_self_eq_true]
                  rw [hstep12]; unfold findStep12W; dsimp only; rw [hiter_done]
                  simp only [findParaBoxToks, encOptWord, Option.map_some, List.map_cons, toToks,
                    hpfx_len, List.length_map]
                  congr 1
                  have hb_sub := substGenTokW_enc
                    ((List.range pfx.length).map LLLTerm.var ++
                      [rename (liftRen 0 (· + pfx.length)) b0])
                    (pfx.length + 1) pfx.length b
                  rw [← hvals_toks b0] at hb_sub
                  rw [hvals_fn b0, show (true :: encNat pfx.length) = encNat (pfx.length + 1) from
                    List.replicate_succ.symm,
                    listLenW_encTokListList, List.length_map,
                    show encTag5 14 ++ encNat pfx.length ++ encNat rest.length =
                      encTag5 14 ++ encNat (pfx.length + rest.length) from by
                      simp only [encNat, List.replicate_add, List.append_assoc],
                    show encTokList (pfx.map toToks).flatten.reverse =
                      encWordList ((pfx.map toToks).flatten.reverse.map encTok) from rfl,
                    revListW_encWordList, ← List.map_reverse, List.reverse_reverse, flattenW_encTokListList,
                    hb_sub]
                  simp only [encTokList, appendListW_encWordList, List.map_cons, encWordList,
                    encTok, LLLTok.tag, LLLTok.payload]
                  simp [List.map_append, List.append_assoc]
              | some s =>
                  have hstep13 : ∀ uArgs : Word, findParaStepW
                      (pairWord [] (pairWord (pairWord (encNat pfx.length)
                        (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
                        (pairWord (encTokList (pfx.map toToks).flatten.reverse)
                          (encTokListList ((LLLTerm.lightProm (some s) b0 :: rest).map toToks)))))
                      (pairWord (encTokList (toToks b)) uArgs) =
                      findStep13W (encTokList (toToks b)) (encNat pfx.length)
                        (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j]))
                        (encTokList (pfx.map toToks).flatten.reverse)
                        (encTokListList (rest.map toToks)) (encTokList (toToks s ++ toToks b0)) := by
                    intro uArgs
                    simp only [findParaStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
                      Bool.not_true, Bool.false_or, encTokListList, List.map_cons, encWordList,
                      pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte, toToks,
                      encTokList_cons_eq, take5W_encTok, LLLTok.tag,
                      show (encTag5 13 == encTag5 12) = false by decide, beq_self_eq_true]
                  rw [hstep13]; unfold findStep13W; dsimp only; rw [hiter_done]
                  simp only [findParaBoxToks, encOptWord, Option.map_some, List.map_cons, toToks,
                    hpfx_len, List.length_map, splitSubtree_toToks]
                  congr 1
                  have hsp : splitSubtreeW (encTokList (toToks s ++ toToks b0)) =
                      pairWord (encTokList (toToks s)) (encTokList (toToks b0)) := splitSubtreeW_enc s (toToks b0)
                  rw [hsp, fstWord_pairWord, sndWord_pairWord]
                  have hb_sub := substGenTokW_enc
                    ((List.range pfx.length).map LLLTerm.var ++
                      [rename (liftRen 0 (· + pfx.length)) b0])
                    (pfx.length + 1) (pfx.length + 1) b
                  rw [← hvals_toks b0] at hb_sub
                  rw [hvals_fn b0, show (true :: encNat pfx.length) = encNat (pfx.length + 1) from
                    List.replicate_succ.symm,
                    listLenW_encTokListList, List.length_map,
                    show encTag5 14 ++ encNat (pfx.length + 1) ++ encNat rest.length =
                      encTag5 14 ++ encNat (pfx.length + 1 + rest.length) from by
                      simp only [encNat, List.replicate_add, List.append_assoc],
                    show encTokList (pfx.map toToks).flatten.reverse =
                      encWordList ((pfx.map toToks).flatten.reverse.map encTok) from rfl,
                    revListW_encWordList, ← List.map_reverse, List.reverse_reverse, flattenW_encTokListList,
                    hb_sub]
                  simp only [encTokList, appendListW_encWordList, List.map_cons, encWordList,
                    encTok, LLLTok.tag, LLLTok.payload]
                  simp [List.map_append, List.append_assoc]
          | paraProm iargs b0 =>
              have hstep14 : ∀ uArgs : Word, findParaStepW
                  (pairWord [] (pairWord (pairWord (encNat pfx.length)
                    (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j])))
                    (pairWord (encTokList (pfx.map toToks).flatten.reverse)
                      (encTokListList ((LLLTerm.paraProm iargs b0 :: rest).map toToks)))))
                  (pairWord (encTokList (toToks b)) uArgs) =
                  findStep14W (encTokList (toToks b)) (encNat pfx.length)
                    (encWordList ((List.range pfx.length).reverse.map fun j => encTokList [.var j]))
                    (encTokList (pfx.map toToks).flatten.reverse)
                    (encTokListList (rest.map toToks))
                    (encTok (.paraProm iargs.length))
                    (encTokList (toToksList iargs ++ toToks b0)) := by
                intro uArgs
                simp only [findParaStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
                  Bool.not_true, Bool.false_or, encTokListList, List.map_cons, encWordList,
                  pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte, toToks,
                  encTokList_cons_eq, take5W_encTok, LLLTok.tag,
                  show (encTag5 14 == encTag5 12) = false by decide,
                  show (encTag5 14 == encTag5 13) = false by decide, beq_self_eq_true]
              rw [hstep14]; unfold findStep14W; dsimp only; rw [hiter_done]
              simp only [findParaBoxToks, encOptWord, Option.map_some, List.map_cons, toToks,
                hpfx_len, List.length_map, splitManySubtrees_toToksList]
              congr 1
              have hsp := splitManySubtreesW_enc iargs (toToks b0)
              rw [drop5W_encTok, LLLTok.payload, hsp, fstWord_pairWord, sndWord_pairWord]
              have hb_sub := substGenTokW_enc
                ((List.range pfx.length).map LLLTerm.var ++
                  [rename (liftRen 0 (· + pfx.length)) b0])
                (pfx.length + 1) (pfx.length + iargs.length) b
              rw [← hvals_toks b0] at hb_sub
              rw [hvals_fn b0, show (true :: encNat pfx.length) = encNat (pfx.length + 1) from
                List.replicate_succ.symm,
                listLenW_encTokListList, List.length_map,
                show encNat pfx.length ++ encNat iargs.length = encNat (pfx.length + iargs.length) from
                  (List.replicate_add _ _ _).symm,
                show (encTag5 14 ++ encNat pfx.length) ++ encNat iargs.length ++ encNat rest.length =
                  encTag5 14 ++ encNat (pfx.length + iargs.length + rest.length) from by
                  simp only [encNat, List.replicate_add, List.append_assoc],
                show encTokList (pfx.map toToks).flatten.reverse =
                  encWordList ((pfx.map toToks).flatten.reverse.map encTok) from rfl,
                revListW_encWordList, ← List.map_reverse, List.reverse_reverse,
                flattenW_encTokListList, flattenW_encTokListList, hb_sub]
              simp only [encTokList, appendListW_encWordList, flatten_map_toToks_sound,
                List.map_cons, encWordList, encTok, LLLTok.tag, LLLTok.payload]
              simp [List.map_append, List.append_assoc]
          | var _ | unitVal | letUnit _ _ | lam _ _ | app _ _ | pair _ _ | letPair _ _
          | inl _ _ | inr _ _ | caseSum _ _ _ _ | tLam _ | tApp _ _ | weakenBang _ _ | contractBang _ _ =>
              have hso := findParaStepW_nonbox b a pfx rest
                (encTokListList (pfx.map toToks ++ (a :: rest).map toToks))
                (by rw [ha]; simp [toToks, encTokList, encWordList, take5W_encTok, LLLTok.tag, encTag5])
                (by rw [ha]; simp [toToks, encTokList, encWordList, take5W_encTok, LLLTok.tag, encTag5])
                (by rw [ha]; simp [toToks, encTokList, encWordList, take5W_encTok, LLLTok.tag, encTag5])
              have hnext := findParaStepW_enc b rest (pfx ++ [a]) n' (by simp at hn; exact hn)
              have hcat : (pfx ++ [a]).map toToks ++ rest.map toToks = pfx.map toToks ++ (a :: rest).map toToks := by
                simp [List.append_assoc]
              rw [hcat] at hnext
              rw [← ha, hso, hnext]
              have hfb : findParaBoxToks (toToks b) (pfx.map toToks) ((a :: rest).map toToks) =
                  findParaBoxToks (toToks b) ((pfx ++ [a]).map toToks) (rest.map toToks) := by
                rw [ha]; simp [toToks, findParaBoxToks]
              rw [hfb]

/-- `findParaBoxTokW` realizes `findParaBoxToks` on serialized paragraph box arguments. -/
theorem findParaBoxTokW_enc (b : LLLTerm) (args : List LLLTerm) :
    findParaBoxTokW (encTokList (toToks b)) (encTokListList (args.map toToks)) =
      encOptWord ((findParaBoxToks (toToks b) [] (args.map toToks)).map encTokList) := by
  have hge := encWordList_length_ge ((args.map toToks).map encTokList)
  have h0 := findParaStepW_enc b args [] (encTokListList (args.map toToks)).length
    (by simpa [encTokListList] using hge)
  simpa [findParaBoxTokW, findParaBoxTokPairW, sndWord_pairWord,
    encTokListList, encNat, encWordList, encTokList] using h0

private def fpShC : Nat := 2 * (640 * 7 ^ 3) + 128

private def fpOutC : Nat := 32 + sgBoundC * (fpShC + 1) ^ 5

private def FindParaInv (u acc : Word) : Prop :=
  ∃ out k rpv rpf rem,
    acc = pairWord out (pairWord (pairWord k rpv) (pairWord rpf rem)) ∧
    rem.length ≤ (sndWord u).length ∧
    k.length ≤ (sndWord u).length - rem.length ∧
    rpf.length ≤ (sndWord u).length - rem.length ∧
    rpv.length ≤ ((sndWord u).length - rem.length) * (8 * (sndWord u).length + 64) ∧
    out.length ≤ fpOutC * (u.length + 1) ^ 15

private theorem findParaStepW_inv (u acc : Word) (h : FindParaInv u acc) :
    acc.length ≤ (2 * fpOutC + 640) * (u.length + 1) ^ 15 ∧ FindParaInv u (findParaStepW acc u) := by
  rcases h with ⟨out, k, rpv, rpf, rem, rfl, hrem, hk, hrpf, hrpv, hout⟩
  have hu := pairWord_decomp_le u
  have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
  have h1_2 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ 15 := Nat.pow_le_pow_right hn1 (by decide)
  have h1_15 : 1 ≤ (u.length + 1) ^ 15 := Nat.one_le_pow _ _ hn1
  have hu15 : u.length + 1 ≤ (u.length + 1) ^ 15 := by
    have hpow1 : u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
    conv_lhs => rw [hpow1]
    exact Nat.pow_le_pow_right hn1 (by decide)
  have hrpv_u : rpv.length ≤ 72 * (u.length + 1) ^ 2 := by
    have hm := Nat.mul_le_mul (show (sndWord u).length - rem.length ≤ u.length + 1 by omega)
      (show 8 * (sndWord u).length + 64 ≤ 72 * (u.length + 1) by omega)
    rw [Nat.mul_left_comm (u.length + 1) 72, ← Nat.pow_two] at hm
    exact Nat.le_trans hrpv hm
  have hacc_b : (pairWord out (pairWord (pairWord k rpv) (pairWord rpf rem))).length ≤
      (2 * fpOutC + 640) * (u.length + 1) ^ 15 := by
    rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length]
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨hacc_b, ?_⟩
  unfold findParaStepW; simp only [fstWord_pairWord, sndWord_pairWord]
  by_cases hout_ne : (!out.isEmpty || rem.isEmpty) = true
  · simp only [hout_ne, ite_true]
    exact ⟨out, k, rpv, rpf, rem, rfl, hrem, hk, hrpf, hrpv, hout⟩
  simp only [hout_ne, Bool.false_eq_true, ↓reduceIte]
  cases hrm : rem with
  | nil => simp [hrm] at hout_ne
  | cons b bs =>
      rw [hrm] at hrem hk hrpf hrpv
      have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
      have ha_le : (fstWord (b :: bs)).length ≤ u.length := by omega
      have hrest_le : (sndWord (b :: bs)).length ≤ (sndWord u).length := by omega
      have htok_d := pairWord_decomp_le (fstWord (b :: bs))
      have hk_u : k.length ≤ u.length := by omega
      have hsub1 : (sndWord u).length - (b :: bs).length + 1 ≤
          (sndWord u).length - (sndWord (b :: bs)).length := by omega
      have mkOutBound : ∀ {vals drop shiftOut hdr extra : Word},
          vals.length ≤ fpShC * (u.length + 1) ^ 3 →
          drop.length ≤ fpShC * (u.length + 1) ^ 3 →
          shiftOut.length ≤ fpShC * (u.length + 1) ^ 3 →
          hdr.length ≤ 4 * (u.length + 1) →
          extra.length ≤ 6 * (u.length + 1) →
          (pairWord [true] (pairWord hdr (appendListW (revListW rpf)
            (appendListW extra (substGenTokW vals drop shiftOut (fstWord u)))))).length ≤
              fpOutC * (u.length + 1) ^ 15 := by
        intro vals drop shiftOut hdr extra hv hd hs hhdr hex
        have hfu : (fstWord u).length ≤ fpShC * (u.length + 1) ^ 3 := by
          have h13 : 1 ≤ (u.length + 1) ^ 3 := Nat.one_le_pow _ _ hn1
          have hfp : 1 ≤ fpShC := by decide
          have hu3 : u.length + 1 ≤ (u.length + 1) ^ 3 := by
            have hpow1 : u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
            conv_lhs => rw [hpow1]
            exact Nat.pow_le_pow_right hn1 (by decide)
          exact Nat.le_trans (by omega : (fstWord u).length ≤ u.length + 1)
            (Nat.le_trans hu3 (Nat.le_mul_of_pos_left _ hfp))
        have hsg := substGenTokW_len_le_sg vals drop shiftOut (fstWord u) hv hd hs hfu
        have hpow5 : (fpShC * (u.length + 1) ^ 3 + 1) ^ 5 ≤ (fpShC + 1) ^ 5 * (u.length + 1) ^ 15 := by
          have h13 : 1 ≤ (u.length + 1) ^ 3 := Nat.one_le_pow _ _ hn1
          have hle : fpShC * (u.length + 1) ^ 3 + 1 ≤ (fpShC + 1) * (u.length + 1) ^ 3 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hp := Nat.pow_le_pow_left hle 5
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp
          exact hp
        have hsg2 : (substGenTokW vals drop shiftOut (fstWord u)).length ≤
            (sgBoundC * (fpShC + 1) ^ 5) * (u.length + 1) ^ 15 := by
          have hm := Nat.mul_le_mul_left sgBoundC hpow5
          rw [← Nat.mul_assoc] at hm
          exact Nat.le_trans hsg hm
        have ha1 := appendListW_len_le extra (substGenTokW vals drop shiftOut (fstWord u))
        have ha2 := appendListW_len_le (revListW rpf)
          (appendListW extra (substGenTokW vals drop shiftOut (fstWord u)))
        have hrl := revListW_len_le rpf
        rw [pairWord_length, pairWord_length, List.length_singleton]
        have hsum : 2 * 1 + (2 * hdr.length + (appendListW (revListW rpf)
            (appendListW extra (substGenTokW vals drop shiftOut (fstWord u)))).length + 1) + 1 ≤
            (32 + sgBoundC * (fpShC + 1) ^ 5) * (u.length + 1) ^ 15 := by
          have hsmall : 2 * 1 + (2 * hdr.length + (rpf.length + extra.length) + 1) + 1 ≤
              32 * (u.length + 1) ^ 15 := by omega
          have hl1 : (appendListW (revListW rpf)
              (appendListW extra (substGenTokW vals drop shiftOut (fstWord u)))).length ≤
              rpf.length + extra.length + (substGenTokW vals drop shiftOut (fstWord u)).length := by omega
          have hl2 : 2 * 1 + (2 * hdr.length + (appendListW (revListW rpf)
              (appendListW extra (substGenTokW vals drop shiftOut (fstWord u)))).length + 1) + 1 ≤
              32 * (u.length + 1) ^ 15 + (sgBoundC * (fpShC + 1) ^ 5) * (u.length + 1) ^ 15 := by
            omega
          rw [← Nat.add_mul] at hl2
          exact hl2
        exact hsum
      have mkValsBound : ∀ b0 : Word, b0.length ≤ 3 * u.length →
          (revListW (pairWord (shiftTokW [] k b0) rpv)).length ≤ fpShC * (u.length + 1) ^ 3 := by
        intro b0 hb0
        have hrl := revListW_len_le (pairWord (shiftTokW [] k b0) rpv)
        have hsh := shiftTokW_len_le_640 [] k b0
        have harg : 2 * (2 * k.length + ([] : Word).length + 1) + b0.length + 2 ≤ 7 * (u.length + 1) := by
          simp only [List.length_nil]; omega
        have hpow := Nat.pow_le_pow_left harg 3
        have hm := Nat.mul_le_mul_left 640 hpow
        rw [Nat.mul_pow, ← Nat.mul_assoc] at hm
        have hsh2 : (shiftTokW [] k b0).length ≤ 640 * 7 ^ 3 * (u.length + 1) ^ 3 := Nat.le_trans hsh hm
        have h23 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ 3 := Nat.pow_le_pow_right hn1 (by decide)
        have h13 : 1 ≤ (u.length + 1) ^ 3 := Nat.one_le_pow _ _ hn1
        rw [pairWord_length] at hrl
        dsimp only [fpShC]; omega
      have hfl_rest := flattenW_len_le (sndWord (b :: bs))
      have hll_rest := listLenW_len_le (sndWord (b :: bs))
      have hd5 := drop5W_len_le (fstWord (fstWord (b :: bs)))
      have hsp1 := splitSubtreeW_len_le (sndWord (fstWord (b :: bs)))
      have hspm := splitManySubtreesW_len_le (drop5W (fstWord (fstWord (b :: bs)))) (sndWord (fstWord (b :: bs)))
      have hfl_ia := flattenW_len_le (fstWord (splitManySubtreesW
        (drop5W (fstWord (fstWord (b :: bs)))) (sndWord (fstWord (b :: bs)))))
      have htag14 : (encTag5 14).length = 5 := by decide
      have h13 : 1 ≤ (u.length + 1) ^ 3 := Nat.one_le_pow _ _ hn1
      have hu3 : u.length + 1 ≤ (u.length + 1) ^ 3 := by
        have hpow1 : u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
        conv_lhs => rw [hpow1]
        exact Nat.pow_le_pow_right hn1 (by decide)
      have hfp : 1 ≤ fpShC := by decide
      have hk1_b : (true :: k).length ≤ fpShC * (u.length + 1) ^ 3 := by
        simp only [List.length_cons]
        exact Nat.le_trans (by omega) (Nat.le_trans hu3 (Nat.le_mul_of_pos_left _ hfp))
      have hk0_b : k.length ≤ fpShC * (u.length + 1) ^ 3 :=
        Nat.le_trans (by omega) (Nat.le_trans hu3 (Nat.le_mul_of_pos_left _ hfp))
      split_ifs
      · simp only [findStep12W]
        refine ⟨_, k, rpv, rpf, sndWord (b :: bs), rfl, hrest_le,
          Nat.le_trans hk (by omega), Nat.le_trans hrpf (by omega),
          Nat.le_trans hrpv (Nat.mul_le_mul_right _ (by omega)), ?_⟩
        exact mkOutBound (mkValsBound _ (by omega)) hk1_b hk0_b
          (by simp only [List.length_append, htag14]; omega) (by omega)
      · simp only [findStep13W]
        refine ⟨_, k, rpv, rpf, sndWord (b :: bs), rfl, hrest_le,
          Nat.le_trans hk (by omega), Nat.le_trans hrpf (by omega),
          Nat.le_trans hrpv (Nat.mul_le_mul_right _ (by omega)), ?_⟩
        have ha_extra := appendListW_len_le (fstWord (splitSubtreeW (sndWord (fstWord (b :: bs)))))
          (flattenW (sndWord (b :: bs)))
        exact mkOutBound (mkValsBound _ (by omega)) hk1_b hk1_b
          (by simp only [List.length_append, List.length_cons, htag14]; omega) (by omega)
      · simp only [findStep14W]
        refine ⟨_, k, rpv, rpf, sndWord (b :: bs), rfl, hrest_le,
          Nat.le_trans hk (by omega), Nat.le_trans hrpf (by omega),
          Nat.le_trans hrpv (Nat.mul_le_mul_right _ (by omega)), ?_⟩
        have hkm_b : (k ++ drop5W (fstWord (fstWord (b :: bs)))).length ≤ fpShC * (u.length + 1) ^ 3 := by
          simp only [List.length_append]
          exact Nat.le_trans (by omega) (Nat.le_trans hu3 (Nat.le_mul_of_pos_left _ hfp))
        have hae := appendListW_len_le
          (flattenW (fstWord (splitManySubtreesW (drop5W (fstWord (fstWord (b :: bs))))
            (sndWord (fstWord (b :: bs))))))
          (flattenW (sndWord (b :: bs)))
        exact mkOutBound (mkValsBound _ (by omega)) hk1_b hkm_b
          (by simp only [List.length_append, htag14]; omega) (by omega)
      · simp only [findStepOthW]
        refine ⟨[], true :: k, _, revAppendW (fstWord (b :: bs)) rpf, sndWord (b :: bs), rfl,
          hrest_le, ?_, ?_, ?_, by simp⟩
        · simp only [List.length_cons]; omega
        · have hra := revAppendW_len_le (fstWord (b :: bs)) rpf; omega
        · have htag0 : (encTag5 0).length = 5 := by decide
          have hvt : (pairWord (encTag5 0 ++ k) []).length ≤ 4 * (sndWord u).length + 23 := by
            rw [pairWord_length, List.length_nil, List.length_append, htag0]; omega
          rw [pairWord_length]
          have hm := Nat.mul_le_mul_right (8 * (sndWord u).length + 64) hsub1
          rw [Nat.add_mul, Nat.one_mul] at hm
          omega

private theorem core_findStep12 {fb fk frpv frpf frest fremA : Word → Word}
    (hb : CorePolyTimeFn fb) (hk : CorePolyTimeFn fk) (hrpv : CorePolyTimeFn frpv)
    (hrpf : CorePolyTimeFn frpf) (hrest : CorePolyTimeFn frest) (hremA : CorePolyTimeFn fremA) :
    CorePolyTimeFn (fun p => findStep12W (fb p) (fk p) (frpv p) (frpf p) (frest p) (fremA p)) :=
  let hvals := core_revList (core_pair (core_shiftTok (core_const []) hk hremA) hrpv)
  let hbody := core_substGenTok hvals (core_consBit_of hk true) hk hb
  let hhdr := core_append (core_append (core_const (encTag5 14)) hk) (core_listLen hrest)
  let hres := core_pair hhdr (core_appendList (core_revList hrpf)
    (core_appendList (core_flattenW hrest) hbody))
  (core_pair (core_pair (core_const [true]) hres)
    (core_pair (core_pair hk hrpv) (core_pair hrpf hrest))).of_eq fun _ => rfl

private theorem core_findStep13 {fb fk frpv frpf frest fremA : Word → Word}
    (hb : CorePolyTimeFn fb) (hk : CorePolyTimeFn fk) (hrpv : CorePolyTimeFn frpv)
    (hrpf : CorePolyTimeFn frpf) (hrest : CorePolyTimeFn frest) (hremA : CorePolyTimeFn fremA) :
    CorePolyTimeFn (fun p => findStep13W (fb p) (fk p) (frpv p) (frpf p) (frest p) (fremA p)) :=
  let hsp := core_splitSubtree hremA
  let hs := core_fst_of hsp
  let hb0' := core_snd_of hsp
  let hvals := core_revList (core_pair (core_shiftTok (core_const []) hk hb0') hrpv)
  let hbody := core_substGenTok hvals (core_consBit_of hk true) (core_consBit_of hk true) hb
  let hhdr := core_append (core_append (core_const (encTag5 14)) (core_consBit_of hk true))
    (core_listLen hrest)
  let hres := core_pair hhdr (core_appendList (core_revList hrpf)
    (core_appendList (core_appendList hs (core_flattenW hrest)) hbody))
  (core_pair (core_pair (core_const [true]) hres)
    (core_pair (core_pair hk hrpv) (core_pair hrpf hrest))).of_eq fun _ => rfl

private theorem core_findStep14 {fb fk frpv frpf frest ftok fremA : Word → Word}
    (hb : CorePolyTimeFn fb) (hk : CorePolyTimeFn fk) (hrpv : CorePolyTimeFn frpv)
    (hrpf : CorePolyTimeFn frpf) (hrest : CorePolyTimeFn frest)
    (htok : CorePolyTimeFn ftok) (hremA : CorePolyTimeFn fremA) :
    CorePolyTimeFn (fun p => findStep14W (fb p) (fk p) (frpv p) (frpf p) (frest p) (ftok p) (fremA p)) :=
  let hmTok := core_drop5_of htok
  let hsp := core_splitManySubtrees hmTok hremA
  let hia := core_fst_of hsp
  let hb0' := core_snd_of hsp
  let hvals := core_revList (core_pair (core_shiftTok (core_const []) hk hb0') hrpv)
  let hbody := core_substGenTok hvals (core_consBit_of hk true) (core_append hk hmTok) hb
  let hhdr := core_append (core_append (core_append (core_const (encTag5 14)) hk) hmTok)
    (core_listLen hrest)
  let hres := core_pair hhdr (core_appendList (core_revList hrpf)
    (core_appendList (core_appendList (core_flattenW hia) (core_flattenW hrest)) hbody))
  (core_pair (core_pair (core_const [true]) hres)
    (core_pair (core_pair hk hrpv) (core_pair hrpf hrest))).of_eq fun _ => rfl

private theorem core_findStepOth {fk frpv frpf fa frest : Word → Word}
    (hk : CorePolyTimeFn fk) (hrpv : CorePolyTimeFn frpv)
    (hrpf : CorePolyTimeFn frpf) (ha : CorePolyTimeFn fa) (hrest : CorePolyTimeFn frest) :
    CorePolyTimeFn (fun p => findStepOthW (fk p) (frpv p) (frpf p) (fa p) (frest p)) :=
  let hvt := core_pair (core_append (core_const (encTag5 0)) hk) (core_const [])
  (core_pair (core_const []) (core_pair (core_pair (core_consBit_of hk true) (core_pair hvt hrpv))
    (core_pair (core_revAppend ha hrpf) hrest))).of_eq fun _ => rfl

/-- `findParaBoxTokW` combinator in `CorePolyTimeFn`. -/
theorem core_findParaBoxTok {fb fargs : Word → Word}
    (hb : CorePolyTimeFn fb) (hargs : CorePolyTimeFn fargs) :
    CorePolyTimeFn (fun x => findParaBoxTokW (fb x) (fargs x)) := by
  have hb0 := core_fst_of core_snd
  have hacc := core_fst
  have hout := core_fst_of hacc
  have hs1 := core_fst_of (core_snd_of hacc)
  have hs2 := core_snd_of (core_snd_of hacc)
  have hk := core_fst_of hs1
  have hrpv := core_snd_of hs1
  have hrpf := core_fst_of hs2
  have hrem := core_snd_of hs2
  have ha := core_fst_of hrem
  have hrest := core_snd_of hrem
  have htok := core_fst_of ha
  have hremA := core_snd_of ha
  have hst : CorePolyTimeFn (fun p => findParaStepW (fstWord p) (sndWord p)) :=
    (core_iteBool (core_orBool (core_isNonEmpty hout) (core_isNil_of hrem)) hacc
      (core_iteBool (core_tagEq htok 12) (core_findStep12 hb0 hk hrpv hrpf hrest hremA)
        (core_iteBool (core_tagEq htok 13) (core_findStep13 hb0 hk hrpv hrpf hrest hremA)
          (core_iteBool (core_tagEq htok 14) (core_findStep14 hb0 hk hrpv hrpf hrest htok hremA)
            (core_findStepOth hk hrpv hrpf ha hrest))))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn findParaBoxTokPairW :=
    core_fst_of (core_iter_env core_snd
      (core_pair (core_const []) (core_pair (core_pair (core_const []) (core_const []))
        (core_pair (core_const []) core_snd)))
      hst FindParaInv (2 * fpOutC + 640) 15
      (fun u => ⟨[], [], [], [], sndWord u, rfl, Nat.le_refl _, by simp, by simp, by simp, by simp⟩)
      findParaStepW_inv)
  exact (core_comp hbase (core_pair hb hargs)).of_eq fun _ => rfl

private def mapShift02StepW (acc : Word) : Word :=
  let rem := fstWord acc
  let revOut := sndWord acc
  if rem.isEmpty then acc
  else pairWord (sndWord rem) (pairWord (shiftTokW [] [true, true] (fstWord rem)) revOut)

/-- Map `shiftTokW [] [true, true]` across an `encWordList`-encoded list of token streams. -/
def mapShift02W (xss : Word) : Word :=
  revListW (sndWord (Nat.iterate mapShift02StepW xss.length (pairWord xss [])))

/-- `mapShift02W` realizes `(ts.map toToks).map (shiftToks 0 2)`. -/
theorem mapShift02W_enc (ts : List LLLTerm) :
    mapShift02W (encTokListList (ts.map toToks)) =
      encTokListList ((ts.map toToks).map (shiftToks 0 2)) := by
  suffices ∀ (xs : List LLLTerm) (revAcc : List (List LLLTok)) (n : Nat), xs.length ≤ n →
      Nat.iterate mapShift02StepW n (pairWord (encTokListList (xs.map toToks)) (encTokListList revAcc)) =
        pairWord (encTokListList [])
          (encTokListList (((xs.map toToks).map (shiftToks 0 2)).reverse ++ revAcc)) by
    have hge := encWordList_length_ge ((ts.map toToks).map encTokList)
    have h := this ts [] (encTokListList (ts.map toToks)).length (by simpa [encTokListList] using hge)
    unfold mapShift02W
    change revListW (sndWord (Nat.iterate mapShift02StepW (encTokListList (ts.map toToks)).length
      (pairWord (encTokListList (ts.map toToks)) (encTokListList [])))) = _
    rw [h, sndWord_pairWord]
    simp only [List.append_nil, encTokListList, revListW_encWordList, ← List.map_reverse,
      List.reverse_reverse]
  intro xs; induction xs with
  | nil =>
      intro revAcc n _
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply]
          simpa [mapShift02StepW, encTokListList, encWordList] using ih
  | cons x xs ih =>
      intro revAcc n hn
      cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          have hst : mapShift02StepW (pairWord (encTokListList ((x :: xs).map toToks))
              (encTokListList revAcc)) =
              pairWord (encTokListList (xs.map toToks))
                (encTokListList (shiftToks 0 2 (toToks x) :: revAcc)) := by
            simp only [mapShift02StepW, fstWord_pairWord, sndWord_pairWord, encTokListList,
              List.map_cons, encWordList, pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte]
            rw [show ([true, true] : Word) = encNat 2 from rfl,
              show ([] : Word) = encNat 0 from rfl, shiftTokW_enc]
          rw [hst, ih (shiftToks 0 2 (toToks x) :: revAcc) n' (by simp at hn; exact hn)]
          simp [List.reverse_cons, List.append_assoc]

/-- `mapShift02W` combinator in `CorePolyTimeFn`. -/
theorem core_mapShift02 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => mapShift02W (f x)) := by
  have hst : CorePolyTimeFn mapShift02StepW :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_snd_of core_fst)
        (core_pair (core_shiftTok (core_const []) (core_const [true, true]) (core_fst_of core_fst))
          core_snd))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn mapShift02W :=
    core_revList (core_snd_of (core_iter_env (step := fun a _ => mapShift02StepW a)
      core_id (core_pair core_id (core_const [])) (core_comp hst core_fst)
      (fun u acc => ∃ rm ro, acc = pairWord rm ro ∧ rm.length ≤ u.length ∧
        ro.length ≤ (u.length - rm.length) * (2 * (640 * 13 ^ 3 * (u.length + 1) ^ 3) + 1))
      (4 * 640 * 13 ^ 3 + 16) 4
      (fun u => ⟨u, [], rfl, Nat.le_refl _, by simp⟩)
      (fun u acc ⟨rm, ro, hacc, hrm, hro⟩ => by
        subst hacc
        have hn1 : 1 ≤ u.length + 1 := Nat.succ_pos _
        have h13 : 1 ≤ (u.length + 1) ^ 3 := Nat.one_le_pow _ _ hn1
        have hu4 : u.length + 1 ≤ (u.length + 1) ^ 4 := by
          have hpow1 : u.length + 1 = (u.length + 1) ^ 1 := (Nat.pow_one _).symm
          conv_lhs => rw [hpow1]
          exact Nat.pow_le_pow_right hn1 (by decide)
        have hro_u : ro.length ≤ (u.length + 1) * (2 * (640 * 13 ^ 3 * (u.length + 1) ^ 3) + 1) :=
          Nat.le_trans hro (Nat.mul_le_mul_right _ (by omega))
        have hm_pow : (u.length + 1) * (2 * (640 * 13 ^ 3 * (u.length + 1) ^ 3) + 1) ≤
            (2 * 640 * 13 ^ 3 + 1) * (u.length + 1) ^ 4 := by
          have h1 : 2 * (640 * 13 ^ 3 * (u.length + 1) ^ 3) + 1 ≤
              (2 * 640 * 13 ^ 3 + 1) * (u.length + 1) ^ 3 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2]; omega
          have h2 := Nat.mul_le_mul_left (u.length + 1) h1
          rw [Nat.mul_left_comm (u.length + 1), ← Nat.pow_succ'] at h2
          exact h2
        have hacc_b : (pairWord rm ro).length ≤ (4 * 640 * 13 ^ 3 + 16) * (u.length + 1) ^ 4 := by
          rw [pairWord_length]
          have h14 : 1 ≤ (u.length + 1) ^ 4 := Nat.one_le_pow _ _ hn1
          have hmul : 2 * 640 * 13 ^ 3 + 1 ≤ 4 * 640 * 13 ^ 3 + 16 := by decide
          have := Nat.le_trans hro_u hm_pow
          omega
        refine ⟨hacc_b, ?_⟩
        cases rm with
        | nil => exact ⟨[], ro, by simp [mapShift02StepW], Nat.zero_le _, by simpa using hro⟩
        | cons b bs =>
            refine ⟨sndWord (b :: bs),
              pairWord (shiftTokW [] [true, true] (fstWord (b :: bs))) ro,
              by simp [mapShift02StepW, pairWord_isEmpty_eq_false], ?_, ?_⟩
            · have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
              omega
            · have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
              have hsh := shiftTokW_len_le_640 [] [true, true] (fstWord (b :: bs))
              have harg : 2 * (2 * [true, true].length + ([] : Word).length + 1) +
                  (fstWord (b :: bs)).length + 2 ≤ 13 * (u.length + 1) := by
                simp only [List.length_cons, List.length_nil]; omega
              have hpow := Nat.pow_le_pow_left harg 3
              have hm := Nat.mul_le_mul_left 640 hpow
              rw [Nat.mul_pow, ← Nat.mul_assoc] at hm
              have hsh2 := Nat.le_trans hsh hm
              have hsub1 : u.length - (b :: bs).length + 1 ≤ u.length - (sndWord (b :: bs)).length := by
                omega
              have hm2 := Nat.mul_le_mul_right (2 * (640 * 13 ^ 3 * (u.length + 1) ^ 3) + 1) hsub1
              rw [Nat.add_mul, Nat.one_mul] at hm2
              rw [pairWord_length]; omega)))
  exact core_comp hbase hf

/-- Split two consecutive subtrees from a `Word`-encoded token stream. -/
def split2W (rem : Word) : Word × Word × Word :=
  let sp1 := splitSubtreeW rem
  let sp2 := splitSubtreeW (sndWord sp1)
  (fstWord sp1, fstWord sp2, sndWord sp2)

/-- Split three consecutive subtrees from a `Word`-encoded token stream. -/
def split3W (rem : Word) : Word × Word × Word × Word :=
  let sp1 := splitSubtreeW rem
  let sp2 := splitSubtreeW (sndWord sp1)
  let sp3 := splitSubtreeW (sndWord sp2)
  (fstWord sp1, fstWord sp2, fstWord sp3, sndWord sp3)

/-- Phase-0a root contraction on `Word`-encoded `letUnit`/`app`/`letPair` heads. -/
def contractUnitAppPairW (tok0 tok1 tg0 tg1 rest : Word) : Word :=
  if tg0 == encTag5 2 then
    if tg1 == encTag5 1 then encOptWord (some rest)
    else if tg1 == encTag5 15 then
      let (sc, a, b, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc (pairWord tok0 (appendListW a (appendListW b r3))))))
    else if tg1 == encTag5 16 then
      let (sc, a, b, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc
        (pairWord tok0 (appendListW a (appendListW (shiftTokW [] [true, true] b) r3))))))
    else []
  else if tg0 == encTag5 4 then
    if tg1 == encTag5 3 then
      let (b, a, r2) := split2W rest
      encOptWord (some (appendListW (substGenTokW (pairWord a []) [true] [] b) r2))
    else if tg1 == encTag5 15 then
      let (sc, fn, a, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc (pairWord tok0 (appendListW fn (appendListW a r3))))))
    else if tg1 == encTag5 16 then
      let (sc, fn, a, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc
        (pairWord tok0 (appendListW fn (appendListW (shiftTokW [] [true, true] a) r3))))))
    else []
  else if tg0 == encTag5 6 then
    if tg1 == encTag5 5 then
      let (x, y, b, r3) := split3W rest
      encOptWord (some (appendListW (substGenTokW (pairWord x (pairWord y [])) [true, true] [] b) r3))
    else if tg1 == encTag5 15 then
      let (sc, p, b, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc (pairWord tok0 (appendListW p (appendListW b r3))))))
    else if tg1 == encTag5 16 then
      let (sc, p, b, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc
        (pairWord tok0 (appendListW p (appendListW (shiftTokW [true, true] [true, true] b) r3))))))
    else []
  else []

/-- Phase-0a root contraction on `Word`-encoded `caseSum`/`tApp` heads. -/
def contractCaseTAppW (tok0 tok1 tg0 tg1 rest : Word) : Word :=
  if tg0 == encTag5 9 then
    let mTok := drop5W tok0
    if tg1 == encTag5 7 then
      let sp1 := splitSubtreeW rest
      let sp2 := splitManySubtreesW mTok (sndWord sp1)
      let (u1, _, r4) := split2W (sndWord sp2)
      encOptWord (some (appendListW (substGenTokW (pairWord (fstWord sp1) (fstWord sp2))
        (true :: mTok) [] u1) r4))
    else if tg1 == encTag5 8 then
      let sp1 := splitSubtreeW rest
      let sp2 := splitManySubtreesW mTok (sndWord sp1)
      let (_, u2, r4) := split2W (sndWord sp2)
      encOptWord (some (appendListW (substGenTokW (pairWord (fstWord sp1) (fstWord sp2))
        (true :: mTok) [] u2) r4))
    else if tg1 == encTag5 15 then
      let (sc, scr, r2) := split2W rest
      let sp3 := splitManySubtreesW mTok r2
      let (u1, u2, r5) := split2W (sndWord sp3)
      encOptWord (some (pairWord tok1 (appendListW sc (pairWord tok0
        (appendListW scr (appendListW (flattenW (fstWord sp3)) (appendListW u1 (appendListW u2 r5))))))))
    else if tg1 == encTag5 16 then
      let (sc, scr, r2) := split2W rest
      let sp3 := splitManySubtreesW mTok r2
      let (u1, u2, r5) := split2W (sndWord sp3)
      let env' := flattenW (mapShift02W (fstWord sp3))
      encOptWord (some (pairWord tok1 (appendListW sc (pairWord tok0
        (appendListW scr (appendListW env' (appendListW u1 (appendListW u2 r5))))))))
    else []
  else if tg0 == encTag5 11 then
    if tg1 == encTag5 10 then encOptWord (some rest)
    else if tg1 == encTag5 15 || tg1 == encTag5 16 then
      let (sc, fn, r2) := split2W rest
      encOptWord (some (pairWord tok1 (appendListW sc (pairWord tok0 (appendListW fn r2)))))
    else []
  else []

/-- Phase-0b and box/bang root contraction on `Word`-encoded `lightProm1`/`weakenBang`/`contractBang` heads. -/
def contractPhaseBW (hasB : Bool) (tok0 tok1 tg0 tg1 rest : Word) : Word :=
  if tg0 == encTag5 13 then
    if tg1 == encTag5 12 then
      let (b0, b, r2) := split2W rest
      encOptWord (some (pairWord tok1 (appendListW (substGenTokW (pairWord b0 []) [true] [] b) r2)))
    else if tg1 == encTag5 13 then
      let (s0, b0, b, r3) := split3W rest
      encOptWord (some (pairWord tok0 (appendListW
        (appendListW s0 (substGenTokW (pairWord b0 []) [true] [] b)) r3)))
    else []
  else if tg0 == encTag5 15 then
    if tg1 == encTag5 12 then
      encOptWord (some (sndWord (splitSubtreeW rest)))
    else if tg1 == encTag5 13 then
      let (s0, _, r2) := split2W rest
      encOptWord (some (pairWord tok0 (appendListW s0 r2)))
    else if tg1 == encTag5 15 then
      let (sc, s1, b, r3) := split3W rest
      encOptWord (some (pairWord tok0 (appendListW sc (pairWord tok1 (appendListW s1 (appendListW b r3))))))
    else if tg1 == encTag5 16 then
      let (sc, s1, b, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc
        (pairWord tok0 (appendListW s1 (appendListW (shiftTokW [] [true, true] b) r3))))))
    else []
  else if tg0 == encTag5 16 then
    if hasB && tg1 == encTag5 12 then
      let (b0, b, r2) := split2W rest
      let box := pairWord tok1 b0
      encOptWord (some (appendListW (substGenTokW (pairWord box (pairWord box [])) [true, true] [] b) r2))
    else if hasB && tg1 == encTag5 13 then
      let (s0, b0, b, r3) := split3W rest
      let v0 := pairWord tok1 (pairWord (encTag5 0) b0)
      let v1 := pairWord tok1 (pairWord (encTag5 0 ++ [true]) b0)
      encOptWord (some (pairWord tok0 (appendListW
        (appendListW s0 (substGenTokW (pairWord v0 (pairWord v1 [])) [true, true] [true, true] b)) r3)))
    else if tg1 == encTag5 15 then
      let (sc, s1, b, r3) := split3W rest
      encOptWord (some (pairWord tok1 (appendListW sc (pairWord tok0 (appendListW s1 (appendListW b r3))))))
    else if tg1 == encTag5 16 then
      let (sc, s1, b, r3) := split3W rest
      encOptWord (some (pairWord tok0 (appendListW sc (pairWord tok0
        (appendListW s1 (appendListW (shiftTokW [true, true] [true, true] b) r3))))))
    else []
  else []

/-- Word-level `contractHead0Toks hasA hasB`: returns `encOptWord (some res)` or `[]` (`none`). -/
def contractHead0TokW (hasA hasB : Bool) (rem : Word) : Word :=
  if rem.isEmpty then []
  else
    let tok0 := fstWord rem
    let tail1 := sndWord rem
    let tg0 := take5W tok0
    if tg0 == encTag5 14 then
      let sp1 := splitManySubtreesW (drop5W tok0) tail1
      let sp2 := splitSubtreeW (sndWord sp1)
      let opt := findParaBoxTokW (fstWord sp2) (fstWord sp1)
      if opt.isEmpty then [] else encOptWord (some (appendListW (sndWord opt) (sndWord sp2)))
    else if tail1.isEmpty then []
    else
      let tok1 := fstWord tail1
      let rest := sndWord tail1
      let tg1 := take5W tok1
      let pb := contractPhaseBW hasB tok0 tok1 tg0 tg1 rest
      if !pb.isEmpty then pb
      else if hasA then
        let pa1 := contractUnitAppPairW tok0 tok1 tg0 tg1 rest
        if !pa1.isEmpty then pa1 else contractCaseTAppW tok0 tok1 tg0 tg1 rest
      else []

private theorem core_encOptWord_some {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => encOptWord (some (f x))) :=
  (core_pair (core_const [true]) hf).of_eq fun _ => rfl

private theorem core_contractUnitAppPair {ft0 ft1 ftg0 ftg1 frem : Word → Word}
    (ht0 : CorePolyTimeFn ft0) (ht1 : CorePolyTimeFn ft1)
    (htg0 : CorePolyTimeFn ftg0) (htg1 : CorePolyTimeFn ftg1) (hrem : CorePolyTimeFn frem) :
    CorePolyTimeFn (fun x => contractUnitAppPairW (ft0 x) (ft1 x) (ftg0 x) (ftg1 x) (frem x)) := by
  have hsp1 := core_splitSubtree hrem
  have ha1 := core_fst_of hsp1
  have hsp2 := core_splitSubtree (core_snd_of hsp1)
  have ha2 := core_fst_of hsp2
  have hr2 := core_snd_of hsp2
  have hsp3 := core_splitSubtree hr2
  have ha3 := core_fst_of hsp3
  have hr3 := core_snd_of hsp3
  have hwb := fun {fmid : Word → Word} (hmid : CorePolyTimeFn fmid) =>
    core_encOptWord_some (core_pair ht1 (core_appendList ha1
      (core_pair ht0 (core_appendList ha2 (core_appendList hmid hr3)))))
  have heq : ∀ n {hf : Word → Word}, CorePolyTimeFn hf →
      CorePolyTimeFn (fun x => [hf x == encTag5 n]) :=
    fun n {_} hhf => core_eq hhf (core_const (encTag5 n))
  have hunit := core_iteBool (heq 1 htg1) (core_encOptWord_some hrem)
    (core_iteBool (heq 15 htg1) (hwb ha3)
      (core_iteBool (heq 16 htg1) (hwb (core_shiftTok (core_const []) (core_const [true, true]) ha3))
        (core_const [])))
  have happ := core_iteBool (heq 3 htg1)
    (core_encOptWord_some (core_appendList (core_substGenTok (core_pair ha2 (core_const []))
      (core_const [true]) (core_const []) ha1) hr2))
    (core_iteBool (heq 15 htg1) (hwb ha3)
      (core_iteBool (heq 16 htg1) (hwb (core_shiftTok (core_const []) (core_const [true, true]) ha3))
        (core_const [])))
  have hpair := core_iteBool (heq 5 htg1)
    (core_encOptWord_some (core_appendList (core_substGenTok (core_pair ha1 (core_pair ha2 (core_const [])))
      (core_const [true, true]) (core_const []) ha3) hr3))
    (core_iteBool (heq 15 htg1) (hwb ha3)
      (core_iteBool (heq 16 htg1) (hwb (core_shiftTok (core_const [true, true]) (core_const [true, true]) ha3))
        (core_const [])))
  exact (core_iteBool (heq 2 htg0) hunit
    (core_iteBool (heq 4 htg0) happ
      (core_iteBool (heq 6 htg0) hpair (core_const [])))).of_eq fun x => by
    unfold contractUnitAppPairW split2W split3W; rfl

private theorem core_contractCaseTApp {ft0 ft1 ftg0 ftg1 frem : Word → Word}
    (ht0 : CorePolyTimeFn ft0) (ht1 : CorePolyTimeFn ft1)
    (htg0 : CorePolyTimeFn ftg0) (htg1 : CorePolyTimeFn ftg1) (hrem : CorePolyTimeFn frem) :
    CorePolyTimeFn (fun x => contractCaseTAppW (ft0 x) (ft1 x) (ftg0 x) (ftg1 x) (frem x)) := by
  have hm := core_drop5_of ht0
  have hsp1 := core_splitSubtree hrem
  have ha1 := core_fst_of hsp1
  have hr1 := core_snd_of hsp1
  have hsp2 := core_splitManySubtrees hm hr1
  have henv := core_fst_of hsp2
  have hsp2a := core_splitSubtree (core_snd_of hsp2)
  have hu1 := core_fst_of hsp2a
  have hsp2b := core_splitSubtree (core_snd_of hsp2a)
  have hu2 := core_fst_of hsp2b
  have hr4 := core_snd_of hsp2b
  have hsp1b := core_splitSubtree hr1
  have hscr := core_fst_of hsp1b
  have hrb := core_snd_of hsp1b
  have hsp3 := core_splitManySubtrees hm hrb
  have henv3 := core_fst_of hsp3
  have hsp3a := core_splitSubtree (core_snd_of hsp3)
  have hbu1 := core_fst_of hsp3a
  have hsp3b := core_splitSubtree (core_snd_of hsp3a)
  have hbu2 := core_fst_of hsp3b
  have hr5 := core_snd_of hsp3b
  have heq : ∀ n {hf : Word → Word}, CorePolyTimeFn hf →
      CorePolyTimeFn (fun x => [hf x == encTag5 n]) :=
    fun n {_} hhf => core_eq hhf (core_const (encTag5 n))
  have hcb := fun {fenvW : Word → Word} (henvW : CorePolyTimeFn fenvW) =>
    core_encOptWord_some (core_pair ht1 (core_appendList ha1 (core_pair ht0
      (core_appendList hscr (core_appendList henvW (core_appendList hbu1 (core_appendList hbu2 hr5)))))))
  have h9 := core_iteBool (heq 7 htg1)
    (core_encOptWord_some (core_appendList (core_substGenTok (core_pair ha1 henv)
      (core_consBit_of hm true) (core_const []) hu1) hr4))
    (core_iteBool (heq 8 htg1)
      (core_encOptWord_some (core_appendList (core_substGenTok (core_pair ha1 henv)
        (core_consBit_of hm true) (core_const []) hu2) hr4))
      (core_iteBool (heq 15 htg1) (hcb (core_flattenW henv3))
        (core_iteBool (heq 16 htg1) (hcb (core_flattenW (core_mapShift02 henv3))) (core_const []))))
  have h11 := core_iteBool (heq 10 htg1) (core_encOptWord_some hrem)
    (core_iteBool (core_orBool (heq 15 htg1) (heq 16 htg1))
      (core_encOptWord_some (core_pair ht1 (core_appendList ha1 (core_pair ht0 (core_appendList hscr hrb)))))
      (core_const []))
  exact (core_iteBool (heq 9 htg0) h9 (core_iteBool (heq 11 htg0) h11 (core_const []))).of_eq fun x => by
    unfold contractCaseTAppW split2W; rfl

private theorem core_contractPhaseB (hasB : Bool) {ft0 ft1 ftg0 ftg1 frem : Word → Word}
    (ht0 : CorePolyTimeFn ft0) (ht1 : CorePolyTimeFn ft1)
    (htg0 : CorePolyTimeFn ftg0) (htg1 : CorePolyTimeFn ftg1) (hrem : CorePolyTimeFn frem) :
    CorePolyTimeFn (fun x => contractPhaseBW hasB (ft0 x) (ft1 x) (ftg0 x) (ftg1 x) (frem x)) := by
  have hsp1 := core_splitSubtree hrem
  have ha1 := core_fst_of hsp1
  have hr1 := core_snd_of hsp1
  have hsp2 := core_splitSubtree hr1
  have ha2 := core_fst_of hsp2
  have hr2 := core_snd_of hsp2
  have hsp3 := core_splitSubtree hr2
  have ha3 := core_fst_of hsp3
  have hr3 := core_snd_of hsp3
  have heq : ∀ n {hf : Word → Word}, CorePolyTimeFn hf →
      CorePolyTimeFn (fun x => [hf x == encTag5 n]) :=
    fun n {_} hhf => core_eq hhf (core_const (encTag5 n))
  have hhb : CorePolyTimeFn (fun _ => [hasB]) := core_const [hasB]
  have h13 := core_iteBool (heq 12 htg1)
    (core_encOptWord_some (core_pair ht1 (core_appendList
      (core_substGenTok (core_pair ha1 (core_const [])) (core_const [true]) (core_const []) ha2) hr2)))
    (core_iteBool (heq 13 htg1)
      (core_encOptWord_some (core_pair ht0 (core_appendList
        (core_appendList ha1 (core_substGenTok (core_pair ha2 (core_const []))
          (core_const [true]) (core_const []) ha3)) hr3)))
      (core_const []))
  have h15 := core_iteBool (heq 12 htg1) (core_encOptWord_some hr1)
    (core_iteBool (heq 13 htg1) (core_encOptWord_some (core_pair ht0 (core_appendList ha1 hr2)))
      (core_iteBool (heq 15 htg1)
        (core_encOptWord_some (core_pair ht0 (core_appendList ha1
          (core_pair ht1 (core_appendList ha2 (core_appendList ha3 hr3))))))
        (core_iteBool (heq 16 htg1)
          (core_encOptWord_some (core_pair ht1 (core_appendList ha1
            (core_pair ht0 (core_appendList ha2
              (core_appendList (core_shiftTok (core_const []) (core_const [true, true]) ha3) hr3))))))
          (core_const []))))
  have hv0 := core_pair ht1 (core_pair (core_const (encTag5 0)) ha2)
  have hv1 := core_pair ht1 (core_pair (core_const (encTag5 0 ++ [true])) ha2)
  have hbox := core_pair ht1 ha1
  have h16 := core_iteBool (core_andBool hhb (heq 12 htg1))
    (core_encOptWord_some (core_appendList (core_substGenTok (core_pair hbox (core_pair hbox (core_const [])))
      (core_const [true, true]) (core_const []) ha2) hr2))
    (core_iteBool (core_andBool hhb (heq 13 htg1))
      (core_encOptWord_some (core_pair ht0 (core_appendList
        (core_appendList ha1 (core_substGenTok (core_pair hv0 (core_pair hv1 (core_const [])))
          (core_const [true, true]) (core_const [true, true]) ha3)) hr3)))
      (core_iteBool (heq 15 htg1)
        (core_encOptWord_some (core_pair ht1 (core_appendList ha1
          (core_pair ht0 (core_appendList ha2 (core_appendList ha3 hr3))))))
        (core_iteBool (heq 16 htg1)
          (core_encOptWord_some (core_pair ht0 (core_appendList ha1
            (core_pair ht0 (core_appendList ha2
              (core_appendList (core_shiftTok (core_const [true, true]) (core_const [true, true]) ha3)
                hr3))))))
          (core_const []))))
  exact (core_iteBool (heq 13 htg0) h13
    (core_iteBool (heq 15 htg0) h15
      (core_iteBool (heq 16 htg0) h16 (core_const [])))).of_eq fun x => by
    unfold contractPhaseBW split2W split3W; rfl

/-- `contractHead0TokW hasA hasB` combinator in `CorePolyTimeFn`. -/
theorem core_contractHead0Tok (hasA hasB : Bool) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => contractHead0TokW hasA hasB (f x)) := by
  have htok0 := core_fst_of hf
  have htail1 := core_snd_of hf
  have htg0 := core_take5_of htok0
  have hpara : CorePolyTimeFn (fun x =>
      let sp1 := splitManySubtreesW (drop5W (fstWord (f x))) (sndWord (f x))
      let sp2 := splitSubtreeW (sndWord sp1)
      let opt := findParaBoxTokW (fstWord sp2) (fstWord sp1)
      if opt.isEmpty then [] else encOptWord (some (appendListW (sndWord opt) (sndWord sp2)))) :=
    let hsp1 := core_splitManySubtrees (core_drop5_of htok0) htail1
    let hsp2 := core_splitSubtree (core_snd_of hsp1)
    let hopt := core_findParaBoxTok (core_fst_of hsp2) (core_fst_of hsp1)
    core_iteBool (core_isNil_of hopt) (core_const [])
      (core_encOptWord_some (core_appendList (core_snd_of hopt) (core_snd_of hsp2)))
  have htok1 := core_fst_of htail1
  have hrest := core_snd_of htail1
  have htg1 := core_take5_of htok1
  have hpb := core_contractPhaseB hasB htok0 htok1 htg0 htg1 hrest
  have hpa1 := core_contractUnitAppPair htok0 htok1 htg0 htg1 hrest
  have hpa2 := core_contractCaseTApp htok0 htok1 htg0 htg1 hrest
  have hhasA : CorePolyTimeFn (fun x =>
      let pa1 := contractUnitAppPairW (fstWord (f x)) (fstWord (sndWord (f x)))
        (take5W (fstWord (f x))) (take5W (fstWord (sndWord (f x)))) (sndWord (sndWord (f x)))
      if !pa1.isEmpty then pa1
      else contractCaseTAppW (fstWord (f x)) (fstWord (sndWord (f x)))
        (take5W (fstWord (f x))) (take5W (fstWord (sndWord (f x)))) (sndWord (sndWord (f x)))) :=
    core_iteBool (core_isNonEmpty hpa1) hpa1 hpa2
  have hbody : CorePolyTimeFn (fun x =>
      let pb := contractPhaseBW hasB (fstWord (f x)) (fstWord (sndWord (f x)))
        (take5W (fstWord (f x))) (take5W (fstWord (sndWord (f x)))) (sndWord (sndWord (f x)))
      if !pb.isEmpty then pb
      else if hasA then
        let pa1 := contractUnitAppPairW (fstWord (f x)) (fstWord (sndWord (f x)))
          (take5W (fstWord (f x))) (take5W (fstWord (sndWord (f x)))) (sndWord (sndWord (f x)))
        if !pa1.isEmpty then pa1
        else contractCaseTAppW (fstWord (f x)) (fstWord (sndWord (f x)))
          (take5W (fstWord (f x))) (take5W (fstWord (sndWord (f x)))) (sndWord (sndWord (f x)))
      else []) := by
    cases hasA
    · exact (core_iteBool (core_isNonEmpty hpb) hpb (core_const [])).of_eq fun _ => rfl
    · exact (core_iteBool (core_isNonEmpty hpb) hpb hhasA).of_eq fun _ => rfl
  have hfull := core_iteBool (core_isNil_of hf) (core_const [])
    (core_iteBool (core_eq htg0 (core_const (encTag5 14))) hpara
      (core_iteBool (core_isNil_of htail1) (core_const []) hbody))
  exact hfull.of_eq fun _ => rfl

/-- Decode a 5-bit `encTag5` tag word to its `Nat` code. -/
def decTag5 : Word → Nat
  | [b4, b3, b2, b1, b0] =>
      (if b4 then 16 else 0) + (if b3 then 8 else 0) + (if b2 then 4 else 0) +
        (if b1 then 2 else 0) + (if b0 then 1 else 0)
  | _ => 99

/-- `decTag5 (encTag5 k) = k` for all `k ≤ 16`. -/
theorem decTag5_encTag5 : ∀ {k : Nat}, k ≤ 16 → decTag5 (encTag5 k) = k
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl
  | 15, _ => rfl | 16, _ => rfl
  | k + 17, h => absurd h (by omega)

/-- Distinct `encTag5` codes in `0 .. 16` are boolean-unequal. -/
theorem encTag5_beq_false {a b : Nat} (ha : a ≤ 16) (hb : b ≤ 16) (hab : a ≠ b) :
    (encTag5 a == encTag5 b) = false := by
  cases heq : (encTag5 a == encTag5 b) with
  | false => rfl
  | true =>
      have h := congrArg decTag5 (beq_iff_eq.mp heq)
      rw [decTag5_encTag5 ha, decTag5_encTag5 hb] at h
      exact absurd h hab

/-- Every `LLLTok` tag lies in `0 .. 16`. -/
theorem lllTok_tag_le (tok : LLLTok) : tok.tag ≤ 16 := by
  cases tok <;> simp [LLLTok.tag]

/-- `split2W` extracts two consecutive serialized subtrees. -/
theorem split2W_toToks (a b : LLLTerm) (suf : List LLLTok) :
    split2W (encTokList (toToks a ++ toToks b ++ suf)) =
      (encTokList (toToks a), encTokList (toToks b), encTokList suf) := by
  simp only [split2W, List.append_assoc, splitSubtreeW_enc, fstWord_pairWord, sndWord_pairWord]

/-- `split3W` extracts three consecutive serialized subtrees. -/
theorem split3W_toToks (a b c : LLLTerm) (suf : List LLLTok) :
    split3W (encTokList (toToks a ++ toToks b ++ toToks c ++ suf)) =
      (encTokList (toToks a), encTokList (toToks b), encTokList (toToks c), encTokList suf) := by
  simp only [split3W, List.append_assoc, splitSubtreeW_enc, fstWord_pairWord, sndWord_pairWord]

/-- Prepend an encoded token onto `encTokList ts`. -/
theorem encTokList_cons (tok : LLLTok) (ts : List LLLTok) :
    pairWord (encTok tok) (encTokList ts) = encTokList (tok :: ts) := rfl

/-- `appendListW` concatenates `encTokList`s. -/
theorem appendListW_encTokList (xs ys : List LLLTok) :
    appendListW (encTokList xs) (encTokList ys) = encTokList (xs ++ ys) := by
  simp only [encTokList, appendListW_encWordList, ← List.map_append]

/-- Prepend an encoded token list onto `encTokListList xss`. -/
theorem encTokListList_cons (xs : List LLLTok) (xss : List (List LLLTok)) :
    pairWord (encTokList xs) (encTokListList xss) = encTokListList (xs :: xss) := rfl

/-- Boolean equality on `encTag5` reduces to `decide (a = b)` for `a, b ≤ 16`. -/
theorem encTag5_beq_decide {a b : Nat} (ha : a ≤ 16) (hb : b ≤ 16) :
    (encTag5 a == encTag5 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp [encTag5_beq_false ha hb h, h]

/-- Permutation packaging lemma for `weakenBang` / `contractBang` commuting conversions. -/
theorem wrapBangPerm0 (tk0 tk1 : LLLTok) (sc a b suf : List LLLTok) :
    encOptWord (some (pairWord (encTok tk1) (appendListW (encTokList sc)
      (pairWord (encTok tk0) (appendListW (encTokList a) (appendListW (encTokList b) (encTokList suf))))))) =
    encOptWord (some (encTokList (tk1 :: (sc ++ (tk0 :: (a ++ b))) ++ suf))) := by
  simp only [appendListW_encTokList, encTokList_cons, List.cons_append, List.append_assoc]

end PNP.LightLinearLogic
