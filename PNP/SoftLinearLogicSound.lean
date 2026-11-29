/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SoftLinearLogicTokens
import PNP.HeytingFPBinaryBridge

/-!
# Soundness of Second-Order Soft Linear Logic (`SLL2 → FP`)

This module proves **Theorem 3 (Soundness, Lafont 2004)**: every function `F : SLLWord → SLLWord`
computable by a closed typed `SLL2` program (`InSLLComputable F`) is computable in deterministic
polynomial time by a physical `BinaryMachine` transducer (`BMPolyTimeFn F`).

1. **Unary-Payload `CorePolyTimeFn` Token Primitives (Section 1):** Realizes all preorder Polish
   token operations (`splitSubtreeW`, `splitManySubtreesW`, `shiftTokW`, `substGenTokW`,
   `makeBangValsW`, `wrapLetBangsTokW`, `contractHeadTokW`, `stepRawTokW`) in `CorePolyTimeFn`.
2. **Decoder, Initializer, and Soundness Theorem (Section 2):** Realizes `decodeWordTokW` and
   `encInitTermW` in `CorePolyTimeFn`, iterates `stepRawTokW` up to the polynomial Lafont potential
   bound `sllPotential_promoted_poly`, and lifts to `BMPolyTimeFn` via `corePolyTimeFn_iff_bmPolyTimeFn`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SoftLinearLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Unary-Payload `Word` Encoding and `CorePolyTimeFn` Token Primitives -/

/-- Unary natural-number encoding `encNat n := List.replicate n true`. -/
def encNat (n : Nat) : Word := List.replicate n true

/-- 4-bit fixed tag encoding for the 14 `SLLTok` constructors (`0 .. 13`). -/
def encTag4 : Nat → Word
  | 0 => [false, false, false, false]
  | 1 => [false, false, false, true]
  | 2 => [false, false, true, false]
  | 3 => [false, false, true, true]
  | 4 => [false, true, false, false]
  | 5 => [false, true, false, true]
  | 6 => [false, true, true, false]
  | 7 => [false, true, true, true]
  | 8 => [true, false, false, false]
  | 9 => [true, false, false, true]
  | 10 => [true, false, true, false]
  | 11 => [true, false, true, true]
  | 12 => [true, true, false, false]
  | _ => [true, true, false, true]

/-- Tag code (`0 .. 13`) of an `SLLTok` constructor. -/
def SLLTok.tag : SLLTok → Nat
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
  | .promote _ => 12
  | .letBang _ => 13

/-- Unary-payload binary-word encoding of a single token: 4-bit tag followed by `encNat payload`. -/
def encTok (tok : SLLTok) : Word := encTag4 tok.tag ++ encNat tok.payload

/-- Right-nested `pairWord` list encoding for lists of `Word`s (`[]` encodes `[]`). -/
def encWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encWordList ws)

/-- Binary-word encoding of a preorder Polish token stream. -/
def encTokList (ts : List SLLTok) : Word := encWordList (ts.map encTok)

/-- Binary-word encoding of a list of preorder Polish token streams. -/
def encTokListList (tss : List (List SLLTok)) : Word := encWordList (tss.map encTokList)

/-- Binary-word encoding of an `Option Nat` depth-stack entry (`none => []`, `some n => true :: encNat n`). -/
def encOptNat : Option Nat → Word
  | none => []
  | some n => true :: encNat n

/-- Binary-word encoding of an `Option Bool` decoder tag (`none => []`, `some b => [b]`). -/
def encOptBool : Option Bool → Word
  | none => []
  | some b => [b]

/-- Length bound `2 * |fstWord z| + |sndWord z| ≤ |z|`. -/
theorem pairWord_decomp_le (z : Word) :
    2 * (fstWord z).length + (sndWord z).length ≤ z.length := by
  unfold fstWord sndWord unpairWord
  rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
  · simp
  · have hz := SATCertificate.parseUnary_sound hp
    dsimp only; split_ifs with hle
    · simp only [Option.getD_some, List.length_take, List.length_drop]
      rw [hz, List.length_append, SATCertificate.unary_length]; omega
    · simp

/-- Strict length decrease on non-empty `Word` unpairing. -/
theorem pairWord_decomp_lt {z : Word} (hz : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  unfold fstWord sndWord unpairWord
  rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
  · cases z with | nil => exact absurd rfl hz | cons _ _ => simp
  · have hz' := SATCertificate.parseUnary_sound hp
    dsimp only; split_ifs with hle
    · simp only [Option.getD_some, List.length_take, List.length_drop]
      rw [hz', List.length_append, SATCertificate.unary_length]; omega
    · cases z with | nil => exact absurd rfl hz | cons _ _ => simp

/-- Bit-length of `encWordList ws` is at least `ws.length`. -/
theorem encWordList_length_ge : ∀ ws : List Word, ws.length ≤ (encWordList ws).length
  | [] => Nat.le_refl 0
  | w :: ws => by
      have ih := encWordList_length_ge ws
      simp only [List.length_cons, encWordList, pairWord_length]; omega

/-- Every `pairWord a b` is non-empty. -/
theorem pairWord_isEmpty_eq_false (a b : Word) : (pairWord a b).isEmpty = false := by
  have hp : 0 < (pairWord a b).length := by rw [pairWord_length]; omega
  cases h : pairWord a b with | nil => rw [h] at hp; cases hp | cons _ _ => rfl

private theorem encTok_length (tok : SLLTok) : (encTok tok).length = 4 + tok.payload := by
  cases tok <;> simp [encTok, SLLTok.tag, SLLTok.payload, encTag4, encNat] <;> omega

private theorem encTokList_length_le_bound :
    ∀ (ts : List SLLTok) (M : Nat), (∀ tok ∈ ts, tok.payload ≤ M) →
      (encTokList ts).length ≤ ts.length * (9 + 2 * M)
  | [], _, _ => by simp [encTokList, encWordList]
  | tok :: ts, M, hM => by
      have h1 : tok.payload ≤ M := hM tok (by simp)
      have h2 := encTokList_length_le_bound ts M (fun t ht => hM t (by simp [ht]))
      simp only [encTokList, List.map_cons, encWordList, pairWord_length, encTok_length,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      change 2 * (4 + tok.payload) + (encTokList ts).length + 1 ≤ _
      omega

/-- Bit-length of `encTokList (toToks t)` is bounded by `termSize t * (9 + 2 * maxNat t)`. -/
theorem encTokList_toToks_length_le (t : SLLTerm) :
    (encTokList (toToks t)).length ≤ termSize t * (9 + 2 * maxNat t) := by
  rw [← toToks_length_all.1 t]
  exact encTokList_length_le_bound (toToks t) (maxNat t) (toToks_payload_le_all.1 t)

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

/-- Boolean negation in `CorePolyTimeFn`. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by cases p x <;> rfl

/-- Boolean conjunction in `CorePolyTimeFn`. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

/-- Boolean disjunction in `CorePolyTimeFn`. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by cases p x <;> rfl

/-- Non-emptiness test in `CorePolyTimeFn`. -/
theorem core_isNonEmpty {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [!(f x).isEmpty]) :=
  core_notBool (core_isNil_of hf)

/-- Extract the leading 4 bits of `w` (defaulting missing bits to `false`) as a 4-bit `Word`. -/
def take4W (w : Word) : Word :=
  let b0 := w.headD false
  let w1 := w.tail
  let b1 := w1.headD false
  let w2 := w1.tail
  let b2 := w2.headD false
  let b3 := w2.tail.headD false
  [b0, b1, b2, b3]

/-- Head bit with `false` default in `CorePolyTimeFn`. -/
theorem core_headD_bit {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_ite (core_headBit_of' hf) (core_const [true]) (core_const [false])).of_eq fun x => by
    cases f x with | nil => rfl | cons b _ => cases b <;> rfl

/-- `take4W` composition in `CorePolyTimeFn`. -/
theorem core_take4_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => take4W (f x)) := by
  let f1 := fun x => (f x).tail
  let f2 := fun x => (f1 x).tail
  let f3 := fun x => (f2 x).tail
  have h1 := core_tailW_of hf
  have h2 := core_tailW_of h1
  have h3 := core_tailW_of h2
  exact (core_append (core_headD_bit hf) (core_append (core_headD_bit h1)
    (core_append (core_headD_bit h2) (core_headD_bit h3)))).of_eq fun x => by
      simp [take4W]

/-- `take4W (encTok tok) = encTag4 tok.tag`. -/
theorem take4W_encTok (tok : SLLTok) : take4W (encTok tok) = encTag4 tok.tag := by
  cases tok <;> rfl

/-- Drop the 4-bit tag prefix of an encoded token to obtain its unary payload `encNat payload`. -/
def drop4W (w : Word) : Word := w.tail.tail.tail.tail

/-- `drop4W` composition in `CorePolyTimeFn`. -/
theorem core_drop4_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => drop4W (f x)) :=
  core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of hf)))

/-- `drop4W (encTok tok) = encNat tok.payload`. -/
theorem drop4W_encTok (tok : SLLTok) : drop4W (encTok tok) = encNat tok.payload := by
  cases tok <;> rfl

/-- Fixed 4-bit token-tag equality test in `CorePolyTimeFn`. -/
theorem core_tagEq {f : Word → Word} (hf : CorePolyTimeFn f) (k : Nat) :
    CorePolyTimeFn (fun x => [take4W (f x) == encTag4 k]) :=
  core_eq (core_take4_of hf) (core_const (encTag4 k))

/-- Unary subtraction `a - b` on `Word`s (`List.tail` iterated `b.length` times). -/
private def subNatW (a b : Word) : Word := Nat.iterate List.tail b.length a

private theorem tail_iter_length_le (a : Word) : ∀ n, (Nat.iterate List.tail n a).length ≤ a.length
  | 0 => Nat.le_refl _
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact Nat.le_trans (by cases Nat.iterate List.tail n a <;> simp) (tail_iter_length_le a n)

private theorem subNatW_encNat (a b : Nat) : subNatW (encNat a) (encNat b) = encNat (a - b) := by
  unfold subNatW encNat; rw [List.length_replicate]
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
      rw [Function.iterate_succ_apply]
      cases a with
      | zero => simpa using ih 0
      | succ a' => simpa [Nat.succ_sub_succ] using ih a'

private theorem core_subNat {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => subNatW (fa x) (fb x)) := by
  have hbase : CorePolyTimeFn (fun u => subNatW (fstWord u) (sndWord u)) :=
    core_iter_env core_snd core_fst (core_tailW_of core_fst)
      (fun u acc => acc.length ≤ (fstWord u).length) 1 1
      (fun _ => Nat.le_refl _)
      (fun u acc h => ⟨Nat.le_trans h (Nat.le_trans (fstWord_length_le u) (by simp)),
        Nat.le_trans (by cases acc <;> simp) h⟩)
  exact (core_comp hbase (core_pair ha hb)).of_eq fun x => by simp

/-- Unary strict less-than `a < b` as a Bool. -/
private def ltNatW (a b : Word) : Bool := !(subNatW b a).isEmpty

private theorem ltNatW_encNat (a b : Nat) : ltNatW (encNat a) (encNat b) = decide (a < b) := by
  rw [ltNatW, subNatW_encNat]
  unfold encNat
  by_cases h : a < b
  · cases hsub : b - a with
    | zero => omega
    | succ k => simp [h]
  · have hz : b - a = 0 := by omega
    rw [hz]; simp [h]

private theorem core_ltNat {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [ltNatW (fa x) (fb x)]) :=
  core_isNonEmpty (core_subNat hb ha)

/-- Single-step reversal/rev-append transition on `pairWord rem out`. -/
private def revListStepW (acc : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)

/-- `revListW` is in `CorePolyTimeFn`. -/
theorem core_revListStepW : CorePolyTimeFn revListStepW :=
  (core_iteBool (core_isNil_of core_fst) core_id
    (core_pair (core_snd_of core_fst) (core_pair (core_fst_of core_fst) core_snd))).of_eq fun _ => rfl

/-- Reverse-append two `encWordList`-encoded lists. -/
def revAppendW (xs ys : Word) : Word :=
  sndWord (Nat.iterate revListStepW xs.length (pairWord xs ys))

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
          have hne : (pairWord w (encWordList ws)).isEmpty = false := by
            have hp : 0 < (pairWord w (encWordList ws)).length := by rw [pairWord_length]; omega
            cases h : pairWord w (encWordList ws) with | nil => rw [h] at hp; cases hp | cons _ _ => rfl
          simp only [encWordList, revListStepW, fstWord_pairWord, sndWord_pairWord, hne,
            Bool.false_eq_true, ↓reduceIte]
          have ih := revListStepW_encWordList ws (w :: ys) n' (by simp at hn; omega)
          simpa [encWordList, List.reverse_cons, List.append_assoc] using ih

/-- `revAppendW` computes reverse-append on `encWordList`. -/
theorem revAppendW_encWordList (xs ys : List Word) :
    revAppendW (encWordList xs) (encWordList ys) = encWordList (xs.reverse ++ ys) := by
  unfold revAppendW
  rw [revListStepW_encWordList xs ys _ (encWordList_length_ge xs), sndWord_pairWord]

/-- `revAppendW` is in `CorePolyTimeFn`. -/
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

/-- `revListW` preserves bit-length upper bound. -/
theorem revListW_len_le (xs : Word) : (revListW xs).length ≤ xs.length := by
  simpa [revListW] using revAppendW_len_le xs []

private theorem core_revList {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => revListW (f x)) := core_revAppend hf (core_const [])

/-- Concatenate two `encWordList`-encoded lists. -/
def appendListW (xs ys : Word) : Word := revAppendW (revListW xs) ys

/-- `appendListW` concatenates `encWordList`s. -/
theorem appendListW_encWordList (xs ys : List Word) :
    appendListW (encWordList xs) (encWordList ys) = encWordList (xs ++ ys) := by
  simp [appendListW, revListW_encWordList, revAppendW_encWordList]

/-- Bit-length bound for `appendListW`. -/
theorem appendListW_len_le (xs ys : Word) : (appendListW xs ys).length ≤ xs.length + ys.length :=
  Nat.le_trans (revAppendW_len_le _ _) (Nat.add_le_add_right (revListW_len_le xs) _)

/-- `appendListW` is in `CorePolyTimeFn`. -/
theorem core_appendList {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => appendListW (f x) (g x)) := core_revAppend (core_revList hf) hg

/-- Index into an `encWordList`-encoded list by unary `idx` (`xs[i]?.getD []`). -/
def nthListW (idx xs : Word) : Word := fstWord (Nat.iterate sndWord idx.length xs)

/-- `nthListW` indexes `encWordList` by unary natural number. -/
theorem nthListW_encWordList :
    ∀ (i : Nat) (xs : List Word), nthListW (encNat i) (encWordList xs) = xs[i]?.getD []
  | 0, [] => rfl
  | 0, w :: _ => by simp [nthListW, encNat, encWordList]
  | i + 1, [] => by
      unfold nthListW encNat; rw [List.length_replicate, Function.iterate_succ_apply]
      have hnil : sndWord (encWordList []) = [] := rfl
      rw [hnil]; simpa [nthListW, encNat, encWordList] using nthListW_encWordList i []
  | i + 1, w :: ws => by
      unfold nthListW encNat; rw [List.length_replicate, Function.iterate_succ_apply, encWordList, sndWord_pairWord]
      simpa [nthListW, encNat] using nthListW_encWordList i ws

/-- `nthListW` is in `CorePolyTimeFn`. -/
theorem core_nthList {fi fxs : Word → Word} (hi : CorePolyTimeFn fi) (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun x => nthListW (fi x) (fxs x)) := by
  have hbase : CorePolyTimeFn (fun u => nthListW (fstWord u) (sndWord u)) :=
    core_fst_of (core_iter_env core_fst core_snd (core_snd_of core_fst)
      (fun u acc => acc.length ≤ (sndWord u).length) 1 1
      (fun _ => Nat.le_refl _)
      (fun u acc h => ⟨Nat.le_trans h (Nat.le_trans (sndWord_length_le u) (by simp)),
        Nat.le_trans (sndWord_length_le acc) h⟩))
  exact (core_comp hbase (core_pair hi hxs)).of_eq fun x => by simp

/-- Prepend `m.length` copies of `elem` onto an `encWordList`-encoded list `stk`. -/
def pushCopiesW (m elem stk : Word) : Word :=
  Nat.iterate (fun s => pairWord elem s) m.length stk

/-- `pushCopiesW` prepends replicated entries to `encWordList`. -/
theorem pushCopiesW_encWordList (m : Nat) (elem : Word) (stk : List Word) :
    pushCopiesW (encNat m) elem (encWordList stk) = encWordList (List.replicate m elem ++ stk) := by
  unfold pushCopiesW encNat; rw [List.length_replicate]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ, List.cons_append, encWordList]

/-- `pushCopiesW` is in `CorePolyTimeFn`. -/
theorem core_pushCopies {fm fe fstk : Word → Word}
    (hm : CorePolyTimeFn fm) (he : CorePolyTimeFn fe) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushCopiesW (fm x) (fe x) (fstk x)) := by
  -- State `pairWord remM acc` with countdown `remM` for quadratic size invariant.
  let step : Word → Word → Word := fun acc u =>
    let remM := fstWord acc; let s := sndWord acc
    if remM.isEmpty then acc else pairWord remM.tail (pairWord (fstWord (sndWord u)) s)
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of (core_fst_of core_fst)) core_fst
      (core_pair (core_tailW_of (core_fst_of core_fst))
        (core_pair (core_fst_of (core_snd_of core_snd)) (core_snd_of core_fst)))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn (fun u => pushCopiesW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) := by
    have hloop := core_iter_env core_fst (core_pair core_fst (core_snd_of core_snd)) hstep
      (fun u acc => ∃ remM s, acc = pairWord remM s ∧ remM.length ≤ (fstWord u).length ∧
        s.length ≤ (sndWord (sndWord u)).length +
          ((fstWord u).length - remM.length) * (2 * (fstWord (sndWord u)).length + 1)) 6 2
      (fun u => ⟨fstWord u, sndWord (sndWord u), rfl, Nat.le_refl _, by simp⟩)
      (fun u acc ⟨remM, s, hacc, hr, hs⟩ => by
        subst hacc
        have hu1 := fstWord_length_le u; have hu2 := sndWord_length_le u
        have he1 := Nat.le_trans (fstWord_length_le _) hu2
        have hst1 := Nat.le_trans (sndWord_length_le _) hu2
        refine ⟨?_, ?_⟩
        · have hmul : ((fstWord u).length - remM.length) * (2 * (fstWord (sndWord u)).length + 1) ≤
              u.length * (2 * u.length + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          rw [pairWord_length, Nat.pow_succ, Nat.pow_one]
          nlinarith
        · unfold step; dsimp only [fstWord_pairWord, sndWord_pairWord]
          cases hrm : remM with
          | nil => exact ⟨[], s, by simp, by simp, by simpa [hrm] using hs⟩
          | cons _ rs =>
              refine ⟨rs, pairWord (fstWord (sndWord u)) s, by simp, by rw [hrm] at hr; simp at hr; omega, ?_⟩
              rw [pairWord_length]; rw [hrm] at hr hs; simp only [List.length_cons] at hr hs
              have hsub : (fstWord u).length - rs.length = ((fstWord u).length - (rs.length + 1)) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul]; omega)
    exact (core_snd_of hloop).of_eq fun u => by
      dsimp only [pushCopiesW]
      have hgen : ∀ (k : Nat) (rem acc : Word), rem.length = k →
          sndWord (Nat.iterate (fun a => step a u) k (pairWord rem acc)) =
            Nat.iterate (fun x => pairWord (fstWord (sndWord u)) x) k acc := by
        intro k; induction k with
        | zero => intro _ _ _; simp
        | succ k ih =>
            intro rem acc hr
            cases rem with
            | nil => simp at hr
            | cons _ rs =>
                rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
                simpa [step] using ih rs (pairWord (fstWord (sndWord u)) acc) (by simp at hr; exact hr)
      exact hgen _ (fstWord u) (sndWord (sndWord u)) rfl
  exact (core_comp hbase (core_pair hm (core_pair he hstk))).of_eq fun x => by simp

/-- Unary arity `encNat tok.arity` computed directly on an encoded token `Word`. -/
private def tokArityW (tok : Word) : Word :=
  let tg := take4W tok
  if tg == encTag4 0 || tg == encTag4 1 then []
  else if tg == encTag4 3 || tg == encTag4 7 || tg == encTag4 8 || tg == encTag4 10 || tg == encTag4 11 then [true]
  else if tg == encTag4 9 then true :: true :: true :: drop4W tok
  else if tg == encTag4 12 then true :: drop4W tok
  else [true, true]

private theorem tokArityW_encTok (tok : SLLTok) : tokArityW (encTok tok) = encNat tok.arity := by
  cases tok <;> simp [tokArityW, take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, SLLTok.arity,
    encTag4, encNat, List.replicate_succ]

private theorem tokArityW_len_le (tok : Word) : (tokArityW tok).length ≤ tok.length + 3 := by
  have hd4 : (drop4W tok).length ≤ tok.length := by
    unfold drop4W
    have h : ∀ w : Word, w.tail.length ≤ w.length := fun w => by cases w <;> simp
    exact Nat.le_trans (h _) (Nat.le_trans (h _) (Nat.le_trans (h _) (h _)))
  unfold tokArityW; dsimp only; split_ifs <;> simp <;> omega

private theorem core_tokArity {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => tokArityW (f x)) := by
  have ht01 := core_orBool (core_tagEq hf 0) (core_tagEq hf 1)
  have ht1 := core_orBool (core_tagEq hf 3) (core_orBool (core_tagEq hf 7)
    (core_orBool (core_tagEq hf 8) (core_orBool (core_tagEq hf 10) (core_tagEq hf 11))))
  exact (core_iteBool ht01 (core_const [])
    (core_iteBool ht1 (core_const [true])
      (core_iteBool (core_tagEq hf 9) (core_consBit_of (core_consBit_of (core_consBit_of (core_drop4_of hf) true) true)
        true)
        (core_iteBool (core_tagEq hf 12) (core_consBit_of (core_drop4_of hf) true)
          (core_const [true, true]))))).of_eq fun x => by
    unfold tokArityW; simp only [Bool.or_assoc]

/-- Word-level single-step transition for `splitSubtreeW` on `pairWord need (pairWord revAcc rem)`. -/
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

private theorem splitTokStepW_enc (need : Nat) (revAcc rem : List SLLTok) :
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
        ra.length + rm.length ≤ ts.length :=
        by
    intro n; induction n with
    | zero => exact ⟨[true], [], ts, rfl, by simp, by simp⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact splitTokStepW_len_inv ts _ ih
  rcases hinv ts.length with ⟨nd, ra, rm, heq, _, hra⟩
  unfold splitSubtreeW; rw [heq]; simp only [fstWord_pairWord, sndWord_pairWord]
  exact Nat.le_trans (Nat.add_le_add_right (revListW_len_le ra) _) hra

/-- `splitSubtreeW` splits a serialized preorder subtree. -/
theorem splitSubtreeW_enc (t : SLLTerm) (suf : List SLLTok) :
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
    have h1 := encWordList_length_ge ((toToks t ++ suf).map encTok)
    simp only [List.length_map, List.length_append] at h1
    change _ ≤ (encWordList ((toToks t ++ suf).map encTok)).length; omega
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

/-- `splitSubtreeW` is in `CorePolyTimeFn`. -/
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

/-- Word-level `splitManySubtrees m rem`: returns `pairWord (encTokListList items) rest`. -/
def splitManySubtreesW (m rem : Word) : Word :=
  let step : Word → Word := fun acc =>
    let remM := fstWord acc; let revItems := fstWord (sndWord acc); let r := sndWord (sndWord acc)
    if remM.isEmpty then acc
    else
      let sp := splitSubtreeW r
      pairWord remM.tail (pairWord (pairWord (fstWord sp) revItems) (sndWord sp))
  let res := Nat.iterate step m.length (pairWord m (pairWord [] rem))
  pairWord (revListW (fstWord (sndWord res))) (sndWord (sndWord res))

/-- `splitManySubtreesW` splits `m` consecutive serialized subtrees. -/
theorem splitManySubtreesW_enc (ts : List SLLTerm) (suf : List SLLTok) :
    splitManySubtreesW (encNat ts.length) (encTokList (toToksList ts ++ suf)) =
      pairWord (encTokListList (ts.map toToks)) (encTokList suf) := by
  let step : Word → Word := fun acc =>
    let remM := fstWord acc; let revItems := fstWord (sndWord acc); let r := sndWord (sndWord acc)
    if remM.isEmpty then acc
    else
      let sp := splitSubtreeW r
      pairWord remM.tail (pairWord (pairWord (fstWord sp) revItems) (sndWord sp))
  suffices ∀ (xs : List SLLTerm) (revItems : List (List SLLTok)),
      Nat.iterate step xs.length (pairWord (encNat xs.length) (pairWord (encTokListList revItems) (encTokList
        (toToksList xs ++ suf)))) =
        pairWord [] (pairWord (encTokListList ((xs.map toToks).reverse ++ revItems)) (encTokList suf)) by
    unfold splitManySubtreesW; dsimp only
    have h := this ts []
    simp only [List.append_nil] at h
    have hlen : (encNat ts.length).length = ts.length := List.length_replicate
    rw [hlen]
    change pairWord (revListW (fstWord (sndWord (Nat.iterate step ts.length
      (pairWord (encNat ts.length) (pairWord (encTokListList []) (encTokList (toToksList ts ++ suf))))))))
      (sndWord (sndWord (Nat.iterate step ts.length
      (pairWord (encNat ts.length) (pairWord (encTokListList []) (encTokList (toToksList ts ++ suf))))))) = _
    rw [h]; simp only [fstWord_pairWord, sndWord_pairWord, encTokListList, revListW_encWordList,
      ← List.map_reverse, List.reverse_reverse]
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons t tl ih =>
      intro revItems
      rw [List.length_cons, Function.iterate_succ_apply]
      have hst : step (pairWord (encNat (tl.length + 1))
          (pairWord (encTokListList revItems) (encTokList (toToksList (t :: tl) ++ suf)))) =
          pairWord (encNat tl.length) (pairWord (encTokListList (toToks t :: revItems)) (encTokList (toToksList tl ++
            suf))) := by
        simp only [step, encNat, List.replicate_succ, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, toToksList, List.append_assoc, splitSubtreeW_enc]
        rfl
      rw [hst, ih (toToks t :: revItems)]
      simp [List.reverse_cons, List.append_assoc]

/-- `splitManySubtreesW` is in `CorePolyTimeFn`. -/
theorem core_splitManySubtrees {fm frem : Word → Word}
    (hm : CorePolyTimeFn fm) (hrem : CorePolyTimeFn frem) :
    CorePolyTimeFn (fun x => splitManySubtreesW (fm x) (frem x)) := by
  let step : Word → Word := fun acc =>
    let remM := fstWord acc; let revItems := fstWord (sndWord acc); let r := sndWord (sndWord acc)
    if remM.isEmpty then acc
    else
      let sp := splitSubtreeW r
      pairWord remM.tail (pairWord (pairWord (fstWord sp) revItems) (sndWord sp))
  have hstep : CorePolyTimeFn step :=
    (core_iteBool (core_isNil_of core_fst) core_id
      (core_pair (core_tailW_of core_fst)
        (core_pair (core_pair (core_fst_of (core_splitSubtree (core_snd_of core_snd))) (core_fst_of core_snd))
          (core_snd_of (core_splitSubtree (core_snd_of core_snd)))))).of_eq fun _ => rfl
  have hloop := core_iter_env (step := fun a _ => step a) core_fst
    (core_pair core_fst (core_pair (core_const []) core_snd)) (core_comp hstep core_fst)
    (fun u acc => ∃ remM ri r, acc = pairWord remM (pairWord ri r) ∧
      ri.length + 2 * r.length + remM.length ≤ 2 * (sndWord u).length + (fstWord u).length) 8 1
    (fun u => ⟨fstWord u, [], sndWord u, rfl, by simp⟩)
    (fun u acc ⟨remM, ri, r, hacc, hl⟩ => by
      subst hacc
      have hfs := pairWord_decomp_le u
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      unfold step; dsimp only [fstWord_pairWord, sndWord_pairWord]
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

/-- Word-level `pushChildDepths d tok stk` on `encOptNat d`, `encTok tok`, `encWordList stk`. -/
private def pushChildDepthsW (d tok stk : Word) : Word :=
  let tg := take4W tok
  let dAdd1 := if d.isEmpty then [] else true :: d
  let dAdd2 := if d.isEmpty then [] else true :: true :: d
  let dAddR := if d.isEmpty then [] else d ++ drop4W tok
  if tg == encTag4 0 || tg == encTag4 1 then stk
  else if tg == encTag4 2 || tg == encTag4 4 || tg == encTag4 5 then pairWord d (pairWord d stk)
  else if tg == encTag4 3 then pairWord dAdd1 stk
  else if tg == encTag4 6 then pairWord d (pairWord dAdd2 stk)
  else if tg == encTag4 7 || tg == encTag4 8 || tg == encTag4 10 || tg == encTag4 11 then pairWord d stk
  else if tg == encTag4 9 then pairWord d (pushCopiesW (drop4W tok) d (pairWord [] (pairWord [] stk)))
  else if tg == encTag4 12 then pushCopiesW (drop4W tok) d (pairWord [] stk)
  else if tg == encTag4 13 then pairWord d (pairWord dAddR stk)
  else stk

private theorem pushChildDepthsW_enc (d : Option Nat) (tok : SLLTok) (stk : List (Option Nat)) :
    pushChildDepthsW (encOptNat d) (encTok tok) (encWordList (stk.map encOptNat)) =
      encWordList ((pushChildDepths d tok stk).map encOptNat) := by
  cases tok with
  | caseSum m =>
      have h1 : pushChildDepthsW (encOptNat d) (encTok (.caseSum m)) (encWordList (stk.map encOptNat)) =
          pairWord (encOptNat d) (pushCopiesW (encNat m) (encOptNat d) (encWordList ((none :: none :: stk).map
            encOptNat))) := by
        unfold pushChildDepthsW; simp only [take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4]; rfl
      rw [h1, pushCopiesW_encWordList]; simp [pushChildDepths, encWordList, List.map_append, List.map_replicate]
  | promote m =>
      have h1 : pushChildDepthsW (encOptNat d) (encTok (.promote m)) (encWordList (stk.map encOptNat)) =
          pushCopiesW (encNat m) (encOptNat d) (encWordList ((none :: stk).map encOptNat)) := by
        unfold pushChildDepthsW; simp only [take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4]; rfl
      rw [h1, pushCopiesW_encWordList]; simp [pushChildDepths, List.map_append, List.map_replicate]
  | letBang r =>
      cases d with
      | none => simp [pushChildDepthsW, pushChildDepths, take4W_encTok, SLLTok.tag, encTag4, encWordList, encOptNat]
      | some n =>
          simp [pushChildDepthsW, pushChildDepths, take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4,
            encWordList, encOptNat, encNat]
  | lam =>
      cases d <;> simp [pushChildDepthsW, pushChildDepths, take4W_encTok, SLLTok.tag, encTag4, encWordList, encOptNat,
        encNat, List.replicate_succ]
  | letPair =>
      cases d <;> simp [pushChildDepthsW, pushChildDepths, take4W_encTok, SLLTok.tag, encTag4, encWordList, encOptNat,
        encNat, List.replicate_succ]
  | _ =>
      simp [pushChildDepthsW, pushChildDepths, take4W_encTok, SLLTok.tag, encTag4, encWordList]

private theorem core_pushChildDepths {fd ftok fstk : Word → Word}
    (hd : CorePolyTimeFn fd) (htok : CorePolyTimeFn ftok) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushChildDepthsW (fd x) (ftok x) (fstk x)) := by
  have hd1 := core_iteBool (core_isNil_of hd) (core_const []) (core_consBit_of hd true)
  have hd2 := core_iteBool (core_isNil_of hd) (core_const []) (core_consBit_of (core_consBit_of hd true) true)
  have hdR := core_iteBool (core_isNil_of hd) (core_const []) (core_append hd (core_drop4_of htok))
  have t01 := core_orBool (core_tagEq htok 0) (core_tagEq htok 1)
  have t245 := core_orBool (core_tagEq htok 2) (core_orBool (core_tagEq htok 4) (core_tagEq htok 5))
  have t78 := core_orBool (core_tagEq htok 7) (core_orBool (core_tagEq htok 8)
    (core_orBool (core_tagEq htok 10) (core_tagEq htok 11)))
  exact (core_iteBool t01 hstk
    (core_iteBool t245 (core_pair hd (core_pair hd hstk))
      (core_iteBool (core_tagEq htok 3) (core_pair hd1 hstk)
        (core_iteBool (core_tagEq htok 6) (core_pair hd (core_pair hd2 hstk))
          (core_iteBool t78 (core_pair hd hstk)
            (core_iteBool (core_tagEq htok 9)
              (core_pair hd (core_pushCopies (core_drop4_of htok) hd (core_pair (core_const []) (core_pair (core_const
                []) hstk))))
              (core_iteBool (core_tagEq htok 12)
                (core_pushCopies (core_drop4_of htok) hd (core_pair (core_const []) hstk))
                (core_iteBool (core_tagEq htok 13) (core_pair hd (core_pair hdR hstk)) hstk)))))))).of_eq
    fun x => by unfold pushChildDepthsW; simp only [Bool.or_assoc]

/-- Stack-invariant helper: a `Word` encodes a list of `≤ cnt` depth entries each of length `≤ maxD`. -/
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
      have h1 : w.length ≤ maxD := hw w (by simp)
      have h2 := ih (fun d hd => hw d (by simp [hd]))
      simp only [encWordList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem pushChildDepthsW_valid {cnt maxD : Nat} {d tok stk : Word}
    (hd : d.length ≤ maxD) (hstk : ValidDepthStk cnt maxD stk) :
    ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (pushChildDepthsW d tok stk) := by
  rcases hstk with ⟨ds, rfl, hlen, hmax⟩
  have hd4 : (drop4W tok).length ≤ tok.length := by
    unfold drop4W
    have h : ∀ w : Word, w.tail.length ≤ w.length := fun w => by cases w <;> simp
    exact Nat.le_trans (h _) (Nat.le_trans (h _) (Nat.le_trans (h _) (h _)))
  have hpc : ∀ (w : Word) (ws : List Word),
      pushCopiesW w d (encWordList ws) = encWordList (List.replicate w.length d ++ ws) := by
    intro w ws
    have h := pushCopiesW_encWordList w.length d ws
    unfold pushCopiesW at h ⊢; unfold encNat at h; simpa [List.length_replicate] using h
  unfold pushChildDepthsW; dsimp only
  have h1 := fun (a : Word) (ha : a.length ≤ maxD + tok.length + 2) =>
    (⟨a :: ds, rfl, by simp; omega, fun x hx => by
      simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact ha; exact Nat.le_trans (hmax x hx) (by omega)⟩ :
      ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (pairWord a (encWordList ds)))
  have h2 := fun (a b : Word) (ha : a.length ≤ maxD + tok.length + 2) (hb : b.length ≤ maxD + tok.length + 2) =>
    (⟨a :: b :: ds, rfl, by simp; omega, fun x hx => by
      simp only [List.mem_cons] at hx; rcases hx with rfl | rfl | hx
      · exact ha
      · exact hb
      · exact Nat.le_trans (hmax x hx) (by omega)⟩ :
      ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (pairWord a (pairWord b (encWordList ds))))
  have h0 : ValidDepthStk (cnt + tok.length + 3) (maxD + tok.length + 2) (encWordList ds) :=
    ⟨ds, rfl, by omega, fun x hx => Nat.le_trans (hmax x hx) (by omega)⟩
  by_cases c1 : (take4W tok == encTag4 0 || take4W tok == encTag4 1) = true
  · simp only [c1, ite_true]; exact h0
  simp only [c1]
  by_cases c2 : (take4W tok == encTag4 2 || take4W tok == encTag4 4 || take4W tok == encTag4 5) = true
  · simp only [c2, ite_true]; exact h2 d d (by omega) (by omega)
  simp only [c2]
  by_cases c3 : (take4W tok == encTag4 3) = true
  · simp only [c3, ite_true]; exact h1 _ (by split_ifs <;> simp; omega)
  simp only [c3]
  by_cases c4 : (take4W tok == encTag4 6) = true
  · simp only [c4, ite_true]; exact h2 d _ (by omega) (by split_ifs <;> simp; omega)
  simp only [c4]
  by_cases c5 : (take4W tok == encTag4 7 || take4W tok == encTag4 8 ||
      take4W tok == encTag4 10 || take4W tok == encTag4 11) = true
  · simp only [c5, ite_true]; exact h1 d (by omega)
  simp only [c5]
  by_cases c6 : (take4W tok == encTag4 9) = true
  · simp only [c6, ite_true]
    change ValidDepthStk _ _ (pairWord d (pushCopiesW (drop4W tok) d (encWordList ([] :: [] :: ds))))
    rw [hpc]
    refine ⟨d :: (List.replicate (drop4W tok).length d ++ [] :: [] :: ds), rfl, by simp; omega, fun x hx => ?_⟩
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | rfl | rfl | hx <;> [omega; omega; simp; simp;
      exact Nat.le_trans (hmax x hx) (by omega)]
  simp only [c6]
  by_cases c7 : (take4W tok == encTag4 12) = true
  · simp only [c7, ite_true]
    change ValidDepthStk _ _ (pushCopiesW (drop4W tok) d (encWordList ([] :: ds)))
    rw [hpc]
    refine ⟨List.replicate (drop4W tok).length d ++ [] :: ds, rfl, by simp; omega, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hx
    rcases hx with ⟨_, rfl⟩ | rfl | hx <;> [omega; simp; exact Nat.le_trans (hmax x hx) (by omega)]
  simp only [c7]
  by_cases c8 : (take4W tok == encTag4 13) = true
  · simp only [c8, ite_true]; exact h2 d _ (by omega) (by split_ifs <;> simp; omega)
  simp only [c8]; exact h0

/-- Generic `CorePolyTimeFn` single-pass preorder variable-mapping engine realizing `mapVarToks`.
Input format: `u = pairWord (pairWord env d0) ts`. -/
private def mapVarTokW (onVarW : Word → Word) (u : Word) : Word :=
  let d0 := sndWord (fstWord u)
  let ts := sndWord u
  let step : Word → Word → Word := fun acc envAll =>
    let env := fstWord (fstWord envAll)
    let stk := fstWord acc; let revAcc := fstWord (sndWord acc); let rem := sndWord (sndWord acc)
    if stk.isEmpty || rem.isEmpty then acc
    else
      let d := fstWord stk; let stk' := sndWord stk
      let tok := fstWord rem; let rem' := sndWord rem
      let nextStk := pushChildDepthsW d tok stk'
      let outRev :=
        if !d.isEmpty && (take4W tok == encTag4 0) then
          revAppendW (onVarW (pairWord (pairWord d.tail (drop4W tok)) env)) revAcc
        else pairWord tok revAcc
      pairWord nextStk (pairWord outRev rem')
  revListW (fstWord (sndWord (Nat.iterate (fun a => step a u) ts.length
    (pairWord (pairWord (true :: d0) []) (pairWord [] ts)))))

private theorem core_mapVarTokW (onVarW : Word → Word) (hon : CorePolyTimeFn onVarW) :
    CorePolyTimeFn (mapVarTokW onVarW) := by
  rcases hon with ⟨won⟩
  let step : Word → Word → Word := fun acc envAll =>
    let env := fstWord (fstWord envAll)
    let stk := fstWord acc; let revAcc := fstWord (sndWord acc); let rem := sndWord (sndWord acc)
    if stk.isEmpty || rem.isEmpty then acc
    else
      let d := fstWord stk; let stk' := sndWord stk
      let tok := fstWord rem; let rem' := sndWord rem
      let nextStk := pushChildDepthsW d tok stk'
      let outRev :=
        if !d.isEmpty && (take4W tok == encTag4 0) then
          revAppendW (onVarW (pairWord (pairWord d.tail (drop4W tok)) env)) revAcc
        else pairWord tok revAcc
      pairWord nextStk (pairWord outRev rem')
  have hacc : CorePolyTimeFn (fun p : Word => fstWord p) := core_fst
  have henv : CorePolyTimeFn (fun p : Word => fstWord (fstWord (sndWord p))) := core_fst_of (core_fst_of core_snd)
  have hstk := core_fst_of hacc
  have hra := core_fst_of (core_snd_of hacc)
  have hrm := core_snd_of (core_snd_of hacc)
  have hd := core_fst_of hstk; have hstk' := core_snd_of hstk
  have htok := core_fst_of hrm; have hrm' := core_snd_of hrm
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_orBool (core_isNil_of hstk) (core_isNil_of hrm)) hacc
      (core_pair (core_pushChildDepths hd htok hstk')
        (core_pair
          (core_iteBool (core_andBool (core_isNonEmpty hd) (core_tagEq htok 0))
            (core_revAppend (core_comp ⟨won⟩ (core_pair (core_pair (core_tailW_of hd) (core_drop4_of htok)) henv)) hra)
            (core_pair htok hra))
          hrm'))).of_eq fun _ => rfl
  let M_c := won.coeff * 20 ^ won.deg + 3
  have hloop := core_iter_env core_snd
    (core_pair (core_pair (core_consBit_of (core_snd_of core_fst) true) (core_const []))
      (core_pair (core_const []) core_snd))
    hstep
    (fun u acc => ∃ stk ra rm, acc = pairWord stk (pairWord ra rm) ∧ rm.length ≤ (sndWord u).length ∧
      ValidDepthStk (1 + 4 * ((sndWord u).length - rm.length))
        ((sndWord (fstWord u)).length + 1 + 3 * ((sndWord u).length - rm.length)) stk ∧
      ra.length ≤ ((sndWord u).length - rm.length) * (M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2))
    (72 + 2 * M_c) (won.deg + 2)
    (fun u => ⟨pairWord (true :: sndWord (fstWord u)) [], [], sndWord u, rfl, Nat.le_refl _,
      ⟨[true :: sndWord (fstWord u)], rfl, by simp, fun d hd => by simp at hd; subst hd; simp⟩, by simp⟩)
    (fun u acc ⟨stk, ra, rm, hacc, hrm_le, hvs, hra_le⟩ => by
      subst hacc
      have hts_le := sndWord_length_le u
      have hd0_le := Nat.le_trans (sndWord_length_le (fstWord u)) (fstWord_length_le u)
      have henv_le := Nat.le_trans (fstWord_length_le (fstWord u)) (fstWord_length_le u)
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1d : 1 ≤ (u.length + 1) ^ won.deg := Nat.one_le_pow _ _ hn
      have hstk_len : stk.length ≤ (1 + 4 * u.length) * (2 * (u.length + 1 + 3 * u.length) + 1) := by
        have h1 := validDepthStk_len_le hvs
        exact Nat.le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
      refine ⟨?_, ?_⟩
      · have hsq : (1 + 4 * u.length) * (2 * (u.length + 1 + 3 * u.length) + 1) ≤ 32 * (u.length + 1) ^ 2 := by
          rw [Nat.pow_succ, Nat.pow_one]; nlinarith
        have hpw2 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ (won.deg + 2) :=
          Nat.pow_le_pow_right hn (by omega)
        have hpw_ge1 : u.length + 1 ≤ (u.length + 1) ^ (won.deg + 2) :=
          Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by omega))
        have hlin : ra.length ≤ (M_c + 2) * (u.length + 1) ^ (won.deg + 2) := by
          have h2a : 2 * u.length + 2 ≤ 2 * (u.length + 1) * (u.length + 1) ^ won.deg := by nlinarith [h1d]
          have h2b : M_c * (u.length + 1) ^ won.deg ≤ M_c * (u.length + 1) * (u.length + 1) ^ won.deg := by
            rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ hn
          have h2 : M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2 ≤
              (M_c + 2) * (u.length + 1) * (u.length + 1) ^ won.deg := by
            have heq : (M_c + 2) * (u.length + 1) * (u.length + 1) ^ won.deg =
                M_c * (u.length + 1) * (u.length + 1) ^ won.deg + 2 * (u.length + 1) * (u.length + 1) ^ won.deg :=
                  by ring
            omega
          have h3 := Nat.le_trans hra_le (Nat.mul_le_mul (show (sndWord u).length - rm.length ≤ u.length by omega) h2)
          have h4 : u.length * ((M_c + 2) * (u.length + 1) * (u.length + 1) ^ won.deg) ≤
              (M_c + 2) * ((u.length + 1) * (u.length + 1) * (u.length + 1) ^ won.deg) := by
            have hle : u.length ≤ u.length + 1 := Nat.le_succ _
            have h := Nat.mul_le_mul_right ((M_c + 2) * (u.length + 1) * (u.length + 1) ^ won.deg) hle
            have heq : (u.length + 1) * ((M_c + 2) * (u.length + 1) * (u.length + 1) ^ won.deg) =
                (M_c + 2) * ((u.length + 1) * (u.length + 1) * (u.length + 1) ^ won.deg) := by ring
            omega
          have h5 : (u.length + 1) * (u.length + 1) * (u.length + 1) ^ won.deg = (u.length + 1) ^ (won.deg + 2) := by
            simp [Nat.pow_succ]; ring
          rw [h5] at h4; exact Nat.le_trans h3 h4
        rw [pairWord_length, pairWord_length]
        have : 2 * (32 * (u.length + 1) ^ 2) + 2 * ((M_c + 2) * (u.length + 1) ^ (won.deg + 2)) + (u.length + 1) + 2 ≤
            (72 + 2 * M_c) * (u.length + 1) ^ (won.deg + 2) := by
          have h1p : 1 ≤ (u.length + 1) ^ (won.deg + 2) := Nat.one_le_pow _ _ hn
          nlinarith
        omega
      · unfold step; dsimp only [fstWord_pairWord, sndWord_pairWord]
        cases hstk0 : stk with
        | nil => exact ⟨[], ra, rm, by simp, hrm_le, by simpa [hstk0] using hvs, hra_le⟩
        | cons sb sbs =>
            cases hrm0 : rm with
            | nil => exact ⟨sb :: sbs, ra, [], by simp, by simp, by simpa [hstk0, hrm0] using hvs,
              by simpa [hrm0] using hra_le⟩
            | cons rb rbs =>
                rcases hvs with ⟨ds, hds_eq, hds_len, hds_max⟩
                cases ds with
                | nil => rw [hstk0] at hds_eq; simp [encWordList] at hds_eq
                | cons d ds' =>
                    have hpop : fstWord (sb :: sbs) = d ∧ sndWord (sb :: sbs) = encWordList ds' := by
                      rw [hstk0] at hds_eq; rw [hds_eq, encWordList]; simp
                    have hd_le : d.length ≤ (sndWord (fstWord u)).length + 1 + 3 * ((sndWord u).length - (rb ::
                      rbs).length) := by
                      rw [hrm0] at hds_max; exact hds_max d (by simp)
                    have hds'_valid : ValidDepthStk (1 + 4 * ((sndWord u).length - (rb :: rbs).length))
                        ((sndWord (fstWord u)).length + 1 + 3 * ((sndWord u).length - (rb :: rbs).length)) (encWordList
                        ds') := by
                      rw [hrm0] at hds_len hds_max
                      exact ⟨ds', rfl,
                        by simp only [List.length_cons] at hds_len ⊢; omega,
                        fun x hx => hds_max x (by simp [hx])⟩
                    have hrm_lt := pairWord_decomp_lt (z := rb :: rbs) (by simp)
                    let tok := fstWord (rb :: rbs); let rm' := sndWord (rb :: rbs)
                    have hsub_inc : (sndWord u).length - rm'.length ≥ ((sndWord u).length - (rb :: rbs).length) + 1 :=
                      by
                      rw [hrm0] at hrm_le; dsimp only [rm']; omega
                    have hsub_tok : (sndWord u).length - rm'.length ≥ ((sndWord u).length - (rb :: rbs).length) +
                      tok.length + 1 := by
                      rw [hrm0] at hrm_le; dsimp only [tok, rm']; omega
                    have hnext_v0 := pushChildDepthsW_valid (tok := tok) hd_le hds'_valid
                    have hnext_v : ValidDepthStk (1 + 4 * ((sndWord u).length - rm'.length))
                        ((sndWord (fstWord u)).length + 1 + 3 * ((sndWord u).length - rm'.length))
                        (pushChildDepthsW d tok (encWordList ds')) := by
                      rcases hnext_v0 with ⟨es, hes, hel, hem⟩
                      exact ⟨es, hes, by omega, fun x hx => Nat.le_trans (hem x hx) (by omega)⟩
                    refine ⟨pushChildDepthsW d tok (encWordList ds'), _, rm',
                      by simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.or_self,
                        Bool.false_eq_true, ↓reduceIte, hpop.1, hpop.2]; rfl,
                      by rw [hrm0] at hrm_le; omega, hnext_v, ?_⟩
                    split_ifs
                    · have htok_le : tok.length ≤ u.length := by dsimp only [tok]; rw [hrm0] at hrm_le; omega
                      have harg_len : (pairWord (pairWord d.tail (drop4W tok)) (fstWord (fstWord u))).length + 1 ≤
                          20 * (u.length + 1) := by
                        have hdt : d.tail.length ≤ d.length := by cases d <;> simp
                        have hd4 : (drop4W tok).length ≤ tok.length := by
                          unfold drop4W
                          have h : ∀ w : Word, w.tail.length ≤ w.length := fun w => by cases w <;> simp
                          exact Nat.le_trans (h _) (Nat.le_trans (h _) (Nat.le_trans (h _) (h _)))
                        rw [pairWord_length, pairWord_length]; omega
                      have hon_len : (onVarW (pairWord (pairWord d.tail (drop4W tok)) (fstWord (fstWord u)))).length ≤
                          M_c * (u.length + 1) ^ won.deg := by
                        have h1 := won.len_le (pairWord (pairWord d.tail (drop4W tok)) (fstWord (fstWord u)))
                        have h2 : (20 * (u.length + 1)) ^ won.deg = 20 ^ won.deg * (u.length + 1) ^ won.deg :=
                        Nat.mul_pow _ _ _
                        have h3 := Nat.mul_le_mul_left won.coeff (Nat.pow_le_pow_left harg_len won.deg)
                        rw [h2, ← Nat.mul_assoc] at h3
                        dsimp only [M_c]; rw [Nat.add_mul]; omega
                      have hrev := revAppendW_len_le (onVarW (pairWord (pairWord d.tail (drop4W tok)) (fstWord (fstWord
                        u)))) ra
                      have hinc : ((sndWord u).length - (rb :: rbs).length + 1) * (M_c * (u.length + 1) ^ won.deg + 2 *
                        u.length + 2) ≤
                          ((sndWord u).length - rm'.length) * (M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2) :=
                        Nat.mul_le_mul_right _ hsub_inc
                      dsimp only [tok] at hrev hon_len ⊢
                      rw [Nat.add_mul, Nat.one_mul] at hinc; rw [hrm0] at hra_le; omega
                    · rw [pairWord_length]
                      have htok_le : (fstWord (rb :: rbs)).length ≤ u.length := by rw [hrm0] at hrm_le; omega
                      have hinc : ((sndWord u).length - (rb :: rbs).length + 1) * (M_c * (u.length + 1) ^ won.deg + 2 *
                        u.length + 2) ≤
                          ((sndWord u).length - rm'.length) * (M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2) :=
                        Nat.mul_le_mul_right _ hsub_inc
                      rw [Nat.add_mul, Nat.one_mul] at hinc; rw [hrm0] at hra_le; omega)
  exact (core_revList (core_fst_of (core_snd_of hloop))).of_eq fun _ => rfl

private theorem mapVarTokW_enc (σ : Nat → SLLTerm) (onVar : Nat → Nat → List SLLTok)
    (onVarW : Word → Word) (env : Word)
    (hon : ∀ b x, onVar b x = toToks (liftSubst b σ x))
    (hmatch : ∀ b x, onVarW (pairWord (pairWord (encNat b) (encNat x)) env) = encTokList (onVar b x))
    (d₀ : Nat) (t : SLLTerm) :
    mapVarTokW onVarW (pairWord (pairWord env (encNat d₀)) (encTokList (toToks t))) =
      encTokList (mapVarToks onVar d₀ (toToks t)) := by
  let step : Word → Word := fun acc =>
    let stk := fstWord acc; let revAcc := fstWord (sndWord acc); let rem := sndWord (sndWord acc)
    if stk.isEmpty || rem.isEmpty then acc
    else
      let d := fstWord stk; let stk' := sndWord stk
      let tok := fstWord rem; let rem' := sndWord rem
      let nextStk := pushChildDepthsW d tok stk'
      let outRev :=
        if !d.isEmpty && (take4W tok == encTag4 0) then
          revAppendW (onVarW (pairWord (pairWord d.tail (drop4W tok)) env)) revAcc
        else pairWord tok revAcc
      pairWord nextStk (pairWord outRev rem')
  have hstep_enc : ∀ (stk : List (Option Nat)) (revAcc rem : List SLLTok),
      step (pairWord (encWordList (stk.map encOptNat)) (pairWord (encTokList revAcc) (encTokList rem))) =
        let st' := mapVarTokStep onVar (stk, revAcc, rem)
        pairWord (encWordList (st'.1.map encOptNat)) (pairWord (encTokList st'.2.1) (encTokList st'.2.2)) := by
    intro stk revAcc rem
    cases stk with
    | nil => simp [step, mapVarTokStep, encWordList]
    | cons d stk' =>
        cases rem with
        | nil => simp [step, mapVarTokStep, encWordList, encTokList]
        | cons tok rem' =>
            simp only [step, mapVarTokStep, List.map_cons, encWordList, encTokList, fstWord_pairWord,
              sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              pushChildDepthsW_enc]
            congr 1; congr 1
            cases d with
            | none => simp [encOptNat, encWordList]
            | some b =>
                cases tok with
                | var i =>
                    simp only [encOptNat, List.isEmpty_cons, Bool.not_false, take4W_encTok, SLLTok.tag,
                      beq_self_eq_true, Bool.and_self, ↓reduceIte, List.tail_cons, drop4W_encTok, SLLTok.payload,
                      hmatch b i, encTokList, revAppendW_encWordList, List.map_append, List.map_reverse]
                | _ =>
                    simp [encOptNat, take4W_encTok, SLLTok.tag, encTag4, encWordList]
  have hiter : ∀ n stk revAcc rem,
      Nat.iterate step n (pairWord (encWordList (stk.map encOptNat)) (pairWord (encTokList revAcc) (encTokList rem))) =
        let st' := Nat.iterate (mapVarTokStep onVar) n (stk, revAcc, rem)
        pairWord (encWordList (st'.1.map encOptNat)) (pairWord (encTokList st'.2.1) (encTokList st'.2.2)) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro stk revAcc rem
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep_enc]; exact ih _ _ _
  have hstop : ∀ n revAcc, Nat.iterate (mapVarTokStep onVar) n ([], revAcc, []) = ([], revAcc, []) := by
    intro n revAcc; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact ih
  unfold mapVarTokW mapVarToks
  simp only [fstWord_pairWord, sndWord_pairWord]
  change revListW (fstWord (sndWord (Nat.iterate step (encTokList (toToks t)).length
    (pairWord (encWordList ([some d₀].map encOptNat)) (pairWord (encTokList []) (encTokList (toToks t))))))) = _
  rw [hiter]
  have hge : (toToks t).length ≤ (encTokList (toToks t)).length := by
    simpa [encTokList] using encWordList_length_ge ((toToks t).map encTok)
  have hsplit : (encTokList (toToks t)).length =
      ((encTokList (toToks t)).length - (toToks t).length) + (toToks t).length := by omega
  have hbase := (mapVarTokStep_subst_all σ onVar hon).1 t d₀ [] [] []
  simp only [List.append_nil] at hbase
  rw [hsplit, Function.iterate_add_apply, hbase, hstop]
  simp only [fstWord_pairWord, sndWord_pairWord, encTokList, revListW_encWordList, ← List.map_reverse]

private def onVarShiftW (p : Word) : Word :=
  let b := fstWord (fstWord p); let x := sndWord (fstWord p); let s := sndWord p
  pairWord (encTag4 0 ++ if ltNatW x b then x else x ++ s) []

/-- Word-level `shiftToks d0 sh ts` via `mapVarTokW`. -/
def shiftTokW (d0 sh ts : Word) : Word :=
  mapVarTokW onVarShiftW (pairWord (pairWord sh d0) ts)

/-- `shiftTokW` is in `CorePolyTimeFn`. -/
theorem core_shiftTokW {fd0 fsh fts : Word → Word}
    (hd0 : CorePolyTimeFn fd0) (hsh : CorePolyTimeFn fsh) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => shiftTokW (fd0 x) (fsh x) (fts x)) := by
  have hon : CorePolyTimeFn onVarShiftW :=
    (core_pair (core_append (core_const (encTag4 0))
      (core_iteBool (core_ltNat (core_snd_of core_fst) (core_fst_of core_fst))
        (core_snd_of core_fst) (core_append (core_snd_of core_fst) core_snd))) (core_const [])).of_eq fun _ => rfl
  exact (core_comp (core_mapVarTokW onVarShiftW hon) (core_pair (core_pair hsh hd0) hts)).of_eq fun _ => rfl

/-- `shiftTokW` realizes `shiftToks` on encoded terms. -/
theorem shiftTokW_enc (d0 sh : Nat) (t : SLLTerm) :
    shiftTokW (encNat d0) (encNat sh) (encTokList (toToks t)) =
      encTokList (shiftToks d0 sh (toToks t)) := by
  refine mapVarTokW_enc (fun x => .var (x + sh))
    (fun b x => [.var (if x < b then x else x + sh)]) onVarShiftW (encNat sh)
    (fun b x => by
      simp only [liftSubst, rename]
      by_cases hx : x < b
      · simp [hx, toToks]
      · simp only [hx, ↓reduceIte, toToks]; congr 2; omega)
    (fun b x => by
      simp only [onVarShiftW, fstWord_pairWord, sndWord_pairWord, ltNatW_encNat, encTokList, List.map_singleton,
        encWordList, encTok, SLLTok.tag, SLLTok.payload]
      by_cases hx : x < b
      · simp [hx]
      · simp [hx, encNat])
    d0 t

private def onVarBangW (p : Word) : Word :=
  let b := fstWord (fstWord p); let x := sndWord (fstWord p)
  let env := sndWord p
  let rW := fstWord env; let mW := fstWord (sndWord env); let jW := sndWord (sndWord env)
  let xb := subNatW x b
  let outIdx :=
    if ltNatW x b then x
    else if ltNatW xb mW then b ++ List.replicate ((subNatW (subNatW mW [true]) xb).length * rW.length) true ++ jW
    else x
  pairWord (encTag4 0 ++ outIdx) []

/-- Word-level `bangCopyRenToks r m j ts` via `mapVarTokW`. -/
def bangCopyRenTokW (r m j ts : Word) : Word :=
  mapVarTokW onVarBangW (pairWord (pairWord (pairWord r (pairWord m j)) []) ts)

private theorem core_bangCopyRenTokW {fr fm fj fts : Word → Word}
    (hr : CorePolyTimeFn fr) (hm : CorePolyTimeFn fm) (hj : CorePolyTimeFn fj) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => bangCopyRenTokW (fr x) (fm x) (fj x) (fts x)) := by
  have hb := core_fst_of core_fst; have hx := core_snd_of core_fst
  have hrW := core_fst_of core_snd; have hmW := core_fst_of (core_snd_of core_snd)
  have hjW := core_snd_of (core_snd_of core_snd)
  have hxb := core_subNat hx hb
  have hmul := core_unaryLenMul (core_subNat (core_subNat hmW (core_const [true])) hxb) hrW
  have hon : CorePolyTimeFn onVarBangW :=
    (core_pair (core_append (core_const (encTag4 0))
      (core_iteBool (core_ltNat hx hb) hx
        (core_iteBool (core_ltNat hxb hmW) (core_append (core_append hb hmul) hjW) hx))) (core_const [])).of_eq
      fun _ => rfl
  exact (core_comp (core_mapVarTokW onVarBangW hon)
    (core_pair (core_pair (core_pair hr (core_pair hm hj)) (core_const [])) hts)).of_eq fun _ => rfl

private theorem bangCopyRenTokW_enc (r m j : Nat) (t : SLLTerm) :
    bangCopyRenTokW (encNat r) (encNat m) (encNat j) (encTokList (toToks t)) =
      encTokList (bangCopyRenToks r m j (toToks t)) := by
  refine mapVarTokW_enc (fun x => .var (bangCopyRen r m j x))
    (fun b x => [.var (if x < b then x else b + bangCopyRen r m j (x - b))]) onVarBangW
    (pairWord (encNat r) (pairWord (encNat m) (encNat j)))
    (fun b x => by
      simp only [liftSubst, rename]
      by_cases hx : x < b
      · simp [hx, toToks]
      · simp only [hx, ↓reduceIte, toToks]; congr 2; omega)
    (fun b x => by
      simp only [onVarBangW, fstWord_pairWord, sndWord_pairWord, ltNatW_encNat, subNatW_encNat, encTokList,
        List.map_singleton, encWordList, encTok, SLLTok.tag, SLLTok.payload, bangCopyRen]
      by_cases hx : x < b
      · simp [hx]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hm : x - b < m
        · have h1 : [true] = encNat 1 := rfl
          rw [h1, subNatW_encNat, subNatW_encNat]
          simp only [hm, decide_true, ↓reduceIte, encNat, List.length_replicate, ← List.replicate_add]
          congr 2; congr 1; omega
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, encNat]; congr 2; congr 1; omega)
    0 t

private def onVarSubstW (p : Word) : Word :=
  let b := fstWord (fstWord p); let x := sndWord (fstWord p)
  let env := sndWord p
  let vsW := fstWord env; let drW := fstWord (sndWord env)
  let shW := fstWord (sndWord (sndWord env)); let dzW := sndWord (sndWord (sndWord env))
  let xb := subNatW x b
  if ltNatW x b then pairWord (encTag4 0 ++ x) []
  else if ltNatW xb drW then
    let v := nthListW xb vsW
    shiftTokW [] b (if v.isEmpty then pairWord (encTag4 0) [] else v)
  else if dzW.headD false then pairWord (encTag4 0 ++ b) []
  else pairWord (encTag4 0 ++ b ++ shW ++ subNatW xb drW) []

/-- Word-level `substGenToks vals drop shOut defZero ts` via `mapVarTokW`. -/
def substGenTokW (vals drop shOut defZero ts : Word) : Word :=
  mapVarTokW onVarSubstW (pairWord (pairWord (pairWord vals (pairWord drop (pairWord shOut defZero))) []) ts)

/-- `substGenTokW` is in `CorePolyTimeFn`. -/
theorem core_substGenTokW {fvs fdr fsh fdz fts : Word → Word}
    (hvs : CorePolyTimeFn fvs) (hdr : CorePolyTimeFn fdr) (hsh : CorePolyTimeFn fsh)
    (hdz : CorePolyTimeFn fdz) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => substGenTokW (fvs x) (fdr x) (fsh x) (fdz x) (fts x)) := by
  have hb := core_fst_of core_fst; have hx := core_snd_of core_fst
  have hvsW := core_fst_of core_snd; have hdrW := core_fst_of (core_snd_of core_snd)
  have hshW := core_fst_of (core_snd_of (core_snd_of core_snd))
  have hdzW := core_snd_of (core_snd_of (core_snd_of core_snd))
  have hxb := core_subNat hx hb
  have hv := core_nthList hxb hvsW
  have hvDef := core_iteBool (core_isNil_of hv) (core_const (pairWord (encTag4 0) [])) hv
  have hon : CorePolyTimeFn onVarSubstW :=
    (core_iteBool (core_ltNat hx hb)
      (core_pair (core_append (core_const (encTag4 0)) hx) (core_const []))
      (core_iteBool (core_ltNat hxb hdrW) (core_shiftTokW (core_const []) hb hvDef)
        (core_iteBool (core_headD_bit hdzW)
          (core_pair (core_append (core_const (encTag4 0)) hb) (core_const []))
          (core_pair (core_append (core_append (core_append (core_const (encTag4 0)) hb) hshW)
            (core_subNat hxb hdrW)) (core_const []))))).of_eq fun _ => rfl
  exact (core_comp (core_mapVarTokW onVarSubstW hon)
    (core_pair (core_pair (core_pair hvs (core_pair hdr (core_pair hsh hdz))) (core_const [])) hts)).of_eq
    fun _ => rfl

/-- `substGenTokW` realizes `substGenToks` on encoded terms. -/
theorem substGenTokW_enc (vs : List SLLTerm) (shOut : Nat) (defZero : Bool) (u : SLLTerm) :
    substGenTokW (encTokListList (vs.map toToks)) (encNat vs.length) (encNat shOut) [defZero] (encTokList (toToks u)) =
      encTokList (substGenToks (vs.map toToks) vs.length shOut defZero (toToks u)) := by
  let σ : Nat → SLLTerm := fun x =>
    if x < vs.length then vs[x]?.getD (.var 0)
    else if defZero then .var 0 else .var (shOut + (x - vs.length))
  let vsT := vs.map toToks
  refine mapVarTokW_enc σ (fun b x =>
      if x < b then [.var x]
      else if x - b < vs.length then shiftToks 0 b (vsT[x - b]?.getD [.var 0])
      else if defZero then [.var b]
      else [.var (b + shOut + ((x - b) - vs.length))]) onVarSubstW
    (pairWord (encTokListList vsT) (pairWord (encNat vs.length) (pairWord (encNat shOut) [defZero])))
    (fun b x => by
      simp only [liftSubst, σ]
      by_cases hx : x < b
      · simp [hx, toToks]
      · simp only [hx, ↓reduceIte]
        by_cases hd : x - b < vs.length
        · simp only [hd, ↓reduceIte, vsT, List.getElem?_map, List.getElem?_eq_getElem hd,
            Option.map_some, Option.getD_some, shiftToks_toToks]
          congr 1; exact rename_congr.1 _ _ _ fun y => by
            simp only [liftRen, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
        · simp only [hd, ↓reduceIte]
          cases defZero with | true => simp [rename, toToks] | false => simp [rename, toToks]; omega)
    (fun b x => by
      simp only [onVarSubstW, fstWord_pairWord, sndWord_pairWord, ltNatW_encNat, subNatW_encNat]
      by_cases hx : x < b
      · simp [hx, encTokList, encWordList, encTok, SLLTok.tag, SLLTok.payload]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : x - b < vs.length
        · simp only [hd, decide_true, ↓reduceIte]
          have hget : nthListW (encNat (x - b)) (encTokListList vsT) = encTokList (toToks vs[x - b]) := by
            unfold encTokListList
            rw [nthListW_encWordList, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hd]
            rfl
          have hne : (encTokList (toToks vs[x - b])).isEmpty = false := by
            have hpos : 0 < (toToks vs[x - b]).length := by rw [toToks_length_all.1]; exact termSize_pos _
            cases ht : toToks vs[x - b] with
            | nil => rw [ht] at hpos; cases hpos
            | cons tk _ => simp [encTokList, encWordList, pairWord_isEmpty_eq_false]
          rw [hget, hne]
          simp only [Bool.false_eq_true, ↓reduceIte, vsT, List.getElem?_map, List.getElem?_eq_getElem hd,
            Option.map_some, Option.getD_some]
          exact shiftTokW_enc 0 b vs[x - b]
        · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
          cases defZero with
          | true => simp [encTokList, encWordList, encTok, SLLTok.tag, SLLTok.payload]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, encTokList, List.map_singleton, encWordList,
                encTok, SLLTok.tag, SLLTok.payload, encNat, List.append_assoc, ← List.replicate_add])
    0 u

private def makeBangValsStepW (acc env : Word) : Word :=
  let rW := fstWord env; let mW := fstWord (sndWord env); let vW := sndWord (sndWord env)
  let remR := fstWord acc; let jW := fstWord (sndWord acc); let revOut := sndWord (sndWord acc)
  if remR.isEmpty then acc
  else pairWord remR.tail (pairWord (true :: jW) (pairWord (bangCopyRenTokW rW mW jW vW) revOut))

/-- Word-level builder for `encTokListList ((List.range r).map (fun j => bangCopyRenToks r m j v))`. -/
def makeBangValsW (r m v : Word) : Word :=
  let env := pairWord r (pairWord m v)
  revListW (sndWord (sndWord (Nat.iterate (fun a => makeBangValsStepW a env) r.length (pairWord r (pairWord [] [])))))

/-- `makeBangValsW` is in `CorePolyTimeFn`. -/
theorem core_makeBangValsW {fr fm fv : Word → Word}
    (hr : CorePolyTimeFn fr) (hm : CorePolyTimeFn fm) (hv : CorePolyTimeFn fv) :
    CorePolyTimeFn (fun x => makeBangValsW (fr x) (fm x) (fv x)) := by
  have hbcr : CorePolyTimeFn (fun q => bangCopyRenTokW (fstWord q) (fstWord (sndWord q))
      (fstWord (sndWord (sndWord q))) (sndWord (sndWord (sndWord q)))) :=
    core_bangCopyRenTokW core_fst (core_fst_of core_snd) (core_fst_of (core_snd_of core_snd))
      (core_snd_of (core_snd_of core_snd))
  rcases hbcr with ⟨wb⟩
  have hacc := core_fst; have henv := core_snd
  have hremR := core_fst_of hacc; have hjW := core_fst_of (core_snd_of hacc); have hro := core_snd_of (core_snd_of hacc)
  have hrW := core_fst_of henv; have hmW := core_fst_of (core_snd_of henv); have hvW := core_snd_of (core_snd_of henv)
  have hstep : CorePolyTimeFn (fun p => makeBangValsStepW (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hremR) hacc
      (core_pair (core_tailW_of hremR) (core_pair (core_consBit_of hjW true)
        (core_pair (core_bangCopyRenTokW hrW hmW hjW hvW) hro)))).of_eq fun _ => rfl
  let M_b := wb.coeff * 12 ^ wb.deg + 2
  have hbase : CorePolyTimeFn (fun env =>
      revListW (sndWord (sndWord (Nat.iterate (fun a => makeBangValsStepW a env) (fstWord env).length
        (pairWord (fstWord env) (pairWord [] [])))))) :=
    core_revList (core_snd_of (core_snd_of (core_iter_env core_fst (core_pair core_fst (core_pair (core_const [])
      (core_const [])))
      hstep
      (fun env acc => ∃ remR jW ro, acc = pairWord remR (pairWord jW ro) ∧
        remR.length + jW.length = (fstWord env).length ∧
        ro.length ≤ jW.length * (2 * M_b * (env.length + 1) ^ wb.deg + 2))
      (10 + 2 * M_b) (wb.deg + 1)
      (fun env => ⟨fstWord env, [], [], rfl, by simp, by simp⟩)
      (fun env acc ⟨remR, jW, ro, hacc, hsum, hro⟩ => by
        subst hacc
        have hr_le := fstWord_length_le env
        have hm_le := Nat.le_trans (fstWord_length_le _) (sndWord_length_le env)
        have hv_le := Nat.le_trans (sndWord_length_le _) (sndWord_length_le env)
        have hn : 1 ≤ env.length + 1 := Nat.succ_pos _
        have h1d : 1 ≤ (env.length + 1) ^ wb.deg := Nat.one_le_pow _ _ hn
        refine ⟨?_, ?_⟩
        · have hmul : jW.length * (2 * M_b * (env.length + 1) ^ wb.deg + 2) ≤
              (2 * M_b + 2) * (env.length + 1) ^ (wb.deg + 1) := by
            have h1 : 2 * M_b * (env.length + 1) ^ wb.deg + 2 ≤ (2 * M_b + 2) * (env.length + 1) ^ wb.deg := by
              rw [Nat.add_mul]; omega
            have h2 := Nat.mul_le_mul (show jW.length ≤ env.length + 1 by omega) h1
            rw [Nat.pow_succ]; have : (env.length + 1) * ((2 * M_b + 2) * (env.length + 1) ^ wb.deg) =
                (2 * M_b + 2) * ((env.length + 1) ^ wb.deg * (env.length + 1)) := by ring
            omega
          have hlin : env.length + 1 ≤ (env.length + 1) ^ (wb.deg + 1) :=
            Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by omega))
          rw [pairWord_length, pairWord_length]; nlinarith
        · unfold makeBangValsStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
          cases hrm : remR with
          | nil => exact ⟨[], jW, ro, by simp, by simpa [hrm] using hsum, hro⟩
          | cons _ rs =>
              refine ⟨rs, true :: jW, pairWord (bangCopyRenTokW (fstWord env) (fstWord (sndWord env)) jW (sndWord
                (sndWord env))) ro,
                by simp, by rw [hrm] at hsum; simp at hsum ⊢; omega, ?_⟩
              let q := pairWord (fstWord env) (pairWord (fstWord (sndWord env)) (pairWord jW (sndWord (sndWord env))))
              have hq_len : q.length + 1 ≤ 12 * (env.length + 1) := by
                simp only [q, pairWord_length]; omega
              have hbl : (bangCopyRenTokW (fstWord env) (fstWord (sndWord env)) jW (sndWord (sndWord env))).length ≤
                  M_b * (env.length + 1) ^ wb.deg := by
                have h1 := wb.len_le q
                have h1' : (bangCopyRenTokW (fstWord env) (fstWord (sndWord env)) jW (sndWord (sndWord env))).length ≤
                    wb.coeff * (q.length + 1) ^ wb.deg := by
                  simpa only [q, fstWord_pairWord, sndWord_pairWord] using h1
                have h2 := Nat.mul_le_mul_left wb.coeff (Nat.pow_le_pow_left hq_len wb.deg)
                rw [Nat.mul_pow, ← Nat.mul_assoc] at h2
                dsimp only [M_b]; rw [Nat.add_mul]; omega
              rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
              rw [Nat.mul_assoc] at hro ⊢; omega))))
  exact (core_comp hbase (core_pair hr (core_pair hm hv))).of_eq fun x => by
    simp only [makeBangValsW, fstWord_pairWord]

/-- `makeBangValsW` builds the encoded bang-copy value list. -/
theorem makeBangValsW_enc (r m : Nat) (v : SLLTerm) :
    makeBangValsW (encNat r) (encNat m) (encTokList (toToks v)) =
      encTokListList ((List.range r).map (fun j => bangCopyRenToks r m j (toToks v))) := by
  let env := pairWord (encNat r) (pairWord (encNat m) (encTokList (toToks v)))
  suffices ∀ (k j : Nat) (revAcc : List (List SLLTok)),
      Nat.iterate (fun a => makeBangValsStepW a env) k (pairWord (encNat k) (pairWord (encNat j) (encTokListList
        revAcc))) =
        pairWord [] (pairWord (encNat (j + k))
          (encTokListList (((List.range k).map (fun t => bangCopyRenToks r m (j + t) (toToks v))).reverse ++
            revAcc))) by
    unfold makeBangValsW
    have hlen : (encNat r).length = r := List.length_replicate
    rw [hlen]
    have h := this r 0 []
    simp only [Nat.zero_add, List.append_nil] at h
    change revListW (sndWord (sndWord (Nat.iterate (fun a => makeBangValsStepW a env) r
      (pairWord (encNat r) (pairWord (encNat 0) (encTokListList [])))))) = _
    rw [h]; simp only [sndWord_pairWord, encTokListList, revListW_encWordList, ← List.map_reverse, List.reverse_reverse]
  intro k; induction k with
  | zero => intro j revAcc; simp [encNat]
  | succ k ih =>
      intro j revAcc
      rw [Function.iterate_succ_apply]
      have hst : makeBangValsStepW (pairWord (encNat (k + 1)) (pairWord (encNat j) (encTokListList revAcc))) env =
          pairWord (encNat k) (pairWord (encNat (j + 1))
            (encTokListList (bangCopyRenToks r m j (toToks v) :: revAcc))) :=
            by
        simp only [makeBangValsStepW, env, encNat, List.replicate_succ, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        change pairWord (encNat k) (pairWord (encNat (j + 1)) (pairWord (bangCopyRenTokW (encNat r) (encNat m) (encNat
          j) (encTokList (toToks v))) (encTokListList revAcc))) = _
        rw [bangCopyRenTokW_enc]; rfl
      rw [hst, ih (j + 1) (bangCopyRenToks r m j (toToks v) :: revAcc)]
      congr 1; congr 1
      · congr 1; omega
      · congr 1
        rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
          Nat.add_zero, List.map_map]
        congr 2; apply List.map_congr_left; intro t _; simp [Nat.add_assoc, Nat.add_comm 1 t]

private def wrapLetBangsStepW (acc env : Word) : Word :=
  let rW := fstWord env
  let dep := fstWord acc; let remA := fstWord (sndWord acc); let revPref := sndWord (sndWord acc)
  if remA.isEmpty then acc
  else
    let s := fstWord remA
    let shS := shiftTokW [] (List.replicate (dep.length * rW.length) true) s
    pairWord (true :: dep) (pairWord (sndWord remA) (revAppendW shS (pairWord (encTag4 13 ++ rW) revPref)))

/-- Word-level `wrapLetBangsToks r args core`. -/
def wrapLetBangsTokW (r args core : Word) : Word :=
  let env := pairWord r (pairWord args core)
  revAppendW (sndWord (sndWord (Nat.iterate (fun a => wrapLetBangsStepW a env) args.length
    (pairWord [] (pairWord args []))))) core

/-- `wrapLetBangsTokW` is in `CorePolyTimeFn`. -/
theorem core_wrapLetBangsTokW {fr fargs fcore : Word → Word}
    (hr : CorePolyTimeFn fr) (hargs : CorePolyTimeFn fargs) (hcore : CorePolyTimeFn fcore) :
    CorePolyTimeFn (fun x => wrapLetBangsTokW (fr x) (fargs x) (fcore x)) := by
  have hshFn : CorePolyTimeFn (fun q => shiftTokW [] (fstWord q) (sndWord q)) :=
    core_shiftTokW (core_const []) core_fst core_snd
  rcases hshFn with ⟨ws⟩
  have hacc := core_fst; have henv := core_snd
  have hdep := core_fst_of hacc; have hremA := core_fst_of (core_snd_of hacc)
  have hrp := core_snd_of (core_snd_of hacc)
  have hrW := core_fst_of henv
  have hshS := core_shiftTokW (core_const []) (core_unaryLenMul hdep hrW) (core_fst_of hremA)
  have hstep : CorePolyTimeFn (fun p => wrapLetBangsStepW (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hremA) hacc
      (core_pair (core_consBit_of hdep true) (core_pair (core_snd_of hremA)
        (core_revAppend hshS (core_pair (core_append (core_const (encTag4 13)) hrW) hrp))))).of_eq fun _ => rfl
  let M_s := ws.coeff * 4 ^ ws.deg + 3
  have hbase : CorePolyTimeFn (fun env =>
      revAppendW (sndWord (sndWord (Nat.iterate (fun a => wrapLetBangsStepW a env) (fstWord (sndWord env)).length
        (pairWord [] (pairWord (fstWord (sndWord env)) []))))) (sndWord (sndWord env))) :=
    core_revAppend (core_snd_of (core_snd_of (core_iter_env (core_fst_of core_snd)
      (core_pair (core_const []) (core_pair (core_fst_of core_snd) (core_const []))) hstep
      (fun env acc => ∃ dep remA rp, acc = pairWord dep (pairWord remA rp) ∧
        dep.length + remA.length ≤ (fstWord (sndWord env)).length ∧
        rp.length ≤ dep.length * (M_s * (env.length + 1) ^ (2 * ws.deg) + 2 * env.length + 10))
      (18 + M_s) (2 * ws.deg + 2)
      (fun env => ⟨[], fstWord (sndWord env), [], rfl, by simp, by simp⟩)
      (fun env acc ⟨dep, remA, rp, hacc, hsum, hrp_le⟩ => by
        subst hacc
        have hr_le := fstWord_length_le env
        have ha_le := Nat.le_trans (fstWord_length_le _) (sndWord_length_le env)
        have hn : 1 ≤ env.length + 1 := Nat.succ_pos _
        have h1d : 1 ≤ (env.length + 1) ^ (2 * ws.deg) := Nat.one_le_pow _ _ hn
        refine ⟨?_, ?_⟩
        · have h2a : 2 * env.length + 10 ≤ 10 * (env.length + 1) * (env.length + 1) ^ (2 * ws.deg) := by nlinarith [h1d]
          have h2b : M_s * (env.length + 1) ^ (2 * ws.deg) ≤ M_s * (env.length + 1) * (env.length + 1) ^ (2 * ws.deg) :=
            by
            rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ hn
          have h2 : M_s * (env.length + 1) ^ (2 * ws.deg) + 2 * env.length + 10 ≤
              (M_s + 10) * (env.length + 1) * (env.length + 1) ^ (2 * ws.deg) := by
            have heq : (M_s + 10) * (env.length + 1) * (env.length + 1) ^ (2 * ws.deg) =
                M_s * (env.length + 1) * (env.length + 1) ^ (2 * ws.deg) + 10 * (env.length + 1) * (env.length + 1) ^
                  (2 * ws.deg) := by ring
            omega
          have h3 : rp.length ≤ (M_s + 10) * (env.length + 1) ^ (2 * ws.deg + 2) := by
            have hmul := Nat.mul_le_mul (show dep.length ≤ env.length + 1 by omega) h2
            have heq : (env.length + 1) * ((M_s + 10) * (env.length + 1) * (env.length + 1) ^ (2 * ws.deg)) =
                (M_s + 10) * (env.length + 1) ^ (2 * ws.deg + 2) := by simp [Nat.pow_succ]; ring
            omega
          have hlin : env.length + 1 ≤ (env.length + 1) ^ (2 * ws.deg + 2) :=
            Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by omega))
          rw [pairWord_length, pairWord_length]; nlinarith
        · unfold wrapLetBangsStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
          cases hrm : remA with
          | nil => exact ⟨dep, [], rp, by simp, by simpa [hrm] using hsum, hrp_le⟩
          | cons b bs =>
              have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
              let q := pairWord (List.replicate (dep.length * (fstWord env).length) true) (fstWord (b :: bs))
              have hq_len : q.length + 1 ≤ 4 * (env.length + 1) ^ 2 := by
                simp only [q, pairWord_length, List.length_replicate, Nat.pow_succ]
                have hd_le : dep.length ≤ env.length := by rw [hrm] at hsum; omega
                have : dep.length * (fstWord env).length ≤ env.length * env.length := Nat.mul_le_mul hd_le hr_le
                rw [hrm] at hsum; nlinarith
              have hsl : (shiftTokW [] (List.replicate (dep.length * (fstWord env).length) true) (fstWord (b ::
                bs))).length ≤
                  M_s * (env.length + 1) ^ (2 * ws.deg) := by
                have h1 := ws.len_le q
                have h1' : (shiftTokW [] (List.replicate (dep.length * (fstWord env).length) true) (fstWord (b ::
                  bs))).length ≤
                    ws.coeff * (q.length + 1) ^ ws.deg := by
                  simpa only [q, fstWord_pairWord, sndWord_pairWord] using h1
                have h2 := Nat.mul_le_mul_left ws.coeff (Nat.pow_le_pow_left hq_len ws.deg)
                rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at h2
                dsimp only [M_s]; rw [Nat.add_mul]; omega
              refine ⟨true :: dep, sndWord (b :: bs),
                revAppendW (shiftTokW [] (List.replicate (dep.length * (fstWord env).length) true) (fstWord (b :: bs)))
                  (pairWord (encTag4 13 ++ fstWord env) rp),
                by simp,
                by rw [hrm] at hsum; simp only [List.length_cons] at hlt hsum ⊢; omega, ?_⟩
              have hra := revAppendW_len_le
                (shiftTokW [] (List.replicate (dep.length * (fstWord env).length) true) (fstWord (b :: bs)))
                (pairWord (encTag4 13 ++ fstWord env) rp)
              rw [pairWord_length, List.length_append] at hra
              have htag : (encTag4 13).length = 4 := rfl
              rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)))) (core_snd_of core_snd)
  exact (core_comp hbase (core_pair hr (core_pair hargs hcore))).of_eq fun x => by
    simp only [wrapLetBangsTokW, fstWord_pairWord, sndWord_pairWord]

/-- `wrapLetBangsTokW` realizes `wrapLetBangsToks` on encoded argument lists and core terms. -/
theorem wrapLetBangsTokW_enc (r : Nat) (args : List SLLTerm) (core : SLLTerm) :
    wrapLetBangsTokW (encNat r) (encTokListList (args.map toToks)) (encTokList (toToks core)) =
      encTokList (wrapLetBangsToks r (args.map toToks) (toToks core)) := by
  let env := pairWord (encNat r) (pairWord (encTokListList (args.map toToks)) (encTokList (toToks core)))
  have hstop : ∀ n dep rp, Nat.iterate (fun a => wrapLetBangsStepW a env) n (pairWord dep (pairWord [] rp)) =
      pairWord dep (pairWord [] rp) := by
    intro n dep rp; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; simpa [wrapLetBangsStepW] using ih
  have hgo : ∀ (xs : List SLLTerm) (depth n : Nat) (rp : List SLLTok), xs.length ≤ n →
      revAppendW (sndWord (sndWord (Nat.iterate (fun a => wrapLetBangsStepW a env) n (pairWord (encNat depth)
        (pairWord (encTokListList (xs.map toToks)) (encTokList rp)))))) (encTokList (toToks core)) =
        encTokList (rp.reverse ++ wrapLetBangsToks.go r (toToks core) depth (xs.map toToks)) := by
    intro xs; induction xs with
    | nil =>
        intro depth n rp _
        simp only [List.map_nil, encTokListList, encWordList, hstop, sndWord_pairWord, wrapLetBangsToks.go,
          encTokList, revAppendW_encWordList, List.map_append, List.map_reverse]
    | cons s rest ih =>
        intro depth n rp hn
        cases n with
        | zero => simp at hn
        | succ n' =>
            rw [Function.iterate_succ_apply]
            have hst : wrapLetBangsStepW (pairWord (encNat depth) (pairWord (encTokListList ((s :: rest).map toToks))
              (encTokList rp))) env =
                pairWord (encNat (depth + 1)) (pairWord (encTokListList (rest.map toToks))
                  (encTokList ((shiftToks 0 (depth * r) (toToks s)).reverse ++ .letBang r :: rp))) := by
              simp only [wrapLetBangsStepW, env, encTokListList, List.map_cons, encWordList, fstWord_pairWord,
                sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.false_eq_true, ↓reduceIte]
              have hlen : depth * (encNat r).length = depth * r := by simp [encNat]
              have hdep : (encNat depth).length = depth := List.length_replicate
              rw [hdep, hlen]
              change pairWord (encNat (depth + 1)) (pairWord (encTokListList (rest.map toToks))
                (revAppendW (shiftTokW (encNat 0) (encNat (depth * r)) (encTokList (toToks s)))
                  (encTokList (.letBang r :: rp)))) = _
              rw [shiftTokW_enc]
              simp only [encTokList, encTokListList, revAppendW_encWordList, List.map_append, List.map_reverse,
                List.map_cons]
            rw [hst, ih (depth + 1) n' _ (by simp at hn; omega)]
            simp [wrapLetBangsToks.go, List.reverse_cons, List.append_assoc]
  unfold wrapLetBangsTokW wrapLetBangsToks
  have hge : args.length ≤ (encTokListList (args.map toToks)).length := by
    simpa [encTokListList] using encWordList_length_ge ((args.map toToks).map encTokList)
  simpa [env, encNat, encTokList, encWordList] using hgo args 0 (encTokListList (args.map toToks)).length [] hge

private def contractAppW (rem : Word) : Word :=
  let tok0 := fstWord rem; let rest0 := sndWord rem; let tok1 := fstWord rest0; let rest := sndWord rest0
  let t1 := take4W tok1
  if t1 == encTag4 3 then
    let sp1 := splitSubtreeW rest; let sp2 := splitSubtreeW (sndWord sp1)
    pairWord [true] (appendListW (substGenTokW (pairWord (fstWord sp2) []) [true] [] [false] (fstWord sp1)) (sndWord
      sp2))
  else if t1 == encTag4 13 then
    let sp1 := splitSubtreeW rest; let sp2 := splitSubtreeW (sndWord sp1); let sp3 := splitSubtreeW (sndWord sp2)
    pairWord [true] (pairWord tok1 (appendListW (fstWord sp1)
      (appendListW (pairWord tok0 (appendListW (fstWord sp2) (shiftTokW [] (drop4W tok1) (fstWord sp3)))) (sndWord
        sp3))))
  else pairWord [false] []

private def contractLetPairW (rem : Word) : Word :=
  let tok0 := fstWord rem; let rest0 := sndWord rem; let tok1 := fstWord rest0; let rest := sndWord rest0
  let t1 := take4W tok1
  if t1 == encTag4 5 then
    let sp1 := splitSubtreeW rest; let sp2 := splitSubtreeW (sndWord sp1); let sp3 := splitSubtreeW (sndWord sp2)
    pairWord [true] (appendListW (substGenTokW (pairWord (fstWord sp1) (pairWord (fstWord sp2) []))
      [true, true] [] [false] (fstWord sp3)) (sndWord sp3))
  else if t1 == encTag4 13 then
    let sp1 := splitSubtreeW rest; let sp2 := splitSubtreeW (sndWord sp1); let sp3 := splitSubtreeW (sndWord sp2)
    pairWord [true] (pairWord tok1 (appendListW (fstWord sp1)
      (appendListW (pairWord tok0 (appendListW (fstWord sp2)
        (shiftTokW [true, true] (drop4W tok1) (fstWord sp3)))) (sndWord sp3))))
  else pairWord [false] []

private def contractCaseW (rem : Word) : Word :=
  let tok0 := fstWord rem; let rest0 := sndWord rem; let tok1 := fstWord rest0; let rest := sndWord rest0
  let t1 := take4W tok1; let p0 := drop4W tok0
  if (t1 == encTag4 7) || (t1 == encTag4 8) then
    let sp1 := splitSubtreeW rest; let sp2 := splitManySubtreesW p0 (sndWord sp1)
    let sp3 := splitSubtreeW (sndWord sp2); let sp4 := splitSubtreeW (sndWord sp3)
    let branch := if t1 == encTag4 7 then fstWord sp3 else fstWord sp4
    pairWord [true] (appendListW (substGenTokW (pairWord (fstWord sp1) (fstWord sp2))
      (true :: p0) [] [true] branch) (sndWord sp4))
  else pairWord [false] []

private def contractBangW (rem : Word) : Word :=
  let tok0 := fstWord rem; let rest0 := sndWord rem; let tok1 := fstWord rest0; let rest := sndWord rest0
  if take4W tok1 == encTag4 12 then
    let p0 := drop4W tok0; let p1 := drop4W tok1
    let sp1 := splitManySubtreesW p1 rest; let sp2 := splitSubtreeW (sndWord sp1)
    let sp3 := splitSubtreeW (sndWord sp2)
    let vals := makeBangValsW p0 p1 (fstWord sp2)
    let body := substGenTokW vals p0 (List.replicate (p1.length * p0.length) true) [false] (fstWord sp3)
    pairWord [true] (appendListW (wrapLetBangsTokW p0 (fstWord sp1) body) (sndWord sp3))
  else pairWord [false] []

/-- Word-level root redex contraction realizing `contractHeadToks`. Returns `pairWord [true] out`
on a match and `pairWord [false] []` otherwise. -/
def contractHeadTokW (rem : Word) : Word :=
  let tok0 := fstWord rem; let rest0 := sndWord rem
  if rem.isEmpty || rest0.isEmpty then pairWord [false] []
  else
    let t0 := take4W tok0; let tok1 := fstWord rest0; let rest := sndWord rest0
    if (t0 == encTag4 2) && (take4W tok1 == encTag4 1) then pairWord [true] rest
    else if (t0 == encTag4 11) && (take4W tok1 == encTag4 10) then pairWord [true] rest
    else if t0 == encTag4 4 then contractAppW rem
    else if t0 == encTag4 6 then contractLetPairW rem
    else if t0 == encTag4 9 then contractCaseW rem
    else if t0 == encTag4 13 then contractBangW rem
    else pairWord [false] []

private theorem core_contractAppW : CorePolyTimeFn contractAppW := by
  have ht0 := core_fst; have hr0 := core_snd; have ht1 := core_fst_of hr0; have hrest := core_snd_of hr0
  have hsp1 := core_splitSubtree hrest; have hsp2 := core_splitSubtree (core_snd_of hsp1)
  have hsp3 := core_splitSubtree (core_snd_of hsp2)
  exact (core_iteBool (core_tagEq ht1 3)
    (core_pair (core_const [true]) (core_appendList (core_substGenTokW
      (core_pair (core_fst_of hsp2) (core_const [])) (core_const [true]) (core_const []) (core_const [false])
      (core_fst_of hsp1)) (core_snd_of hsp2)))
    (core_iteBool (core_tagEq ht1 13)
      (core_pair (core_const [true]) (core_pair ht1 (core_appendList (core_fst_of hsp1)
        (core_appendList (core_pair ht0 (core_appendList (core_fst_of hsp2)
          (core_shiftTokW (core_const []) (core_drop4_of ht1) (core_fst_of hsp3)))) (core_snd_of hsp3)))))
      (core_const (pairWord [false] [])))).of_eq fun _ => rfl

private theorem core_contractLetPairW : CorePolyTimeFn contractLetPairW := by
  have ht0 := core_fst; have hr0 := core_snd; have ht1 := core_fst_of hr0; have hrest := core_snd_of hr0
  have hsp1 := core_splitSubtree hrest; have hsp2 := core_splitSubtree (core_snd_of hsp1)
  have hsp3 := core_splitSubtree (core_snd_of hsp2)
  exact (core_iteBool (core_tagEq ht1 5)
    (core_pair (core_const [true]) (core_appendList (core_substGenTokW
      (core_pair (core_fst_of hsp1) (core_pair (core_fst_of hsp2) (core_const [])))
      (core_const [true, true]) (core_const []) (core_const [false]) (core_fst_of hsp3)) (core_snd_of hsp3)))
    (core_iteBool (core_tagEq ht1 13)
      (core_pair (core_const [true]) (core_pair ht1 (core_appendList (core_fst_of hsp1)
        (core_appendList (core_pair ht0 (core_appendList (core_fst_of hsp2)
          (core_shiftTokW (core_const [true, true]) (core_drop4_of ht1) (core_fst_of hsp3)))) (core_snd_of hsp3)))))
      (core_const (pairWord [false] [])))).of_eq fun _ => rfl

private theorem core_contractCaseW : CorePolyTimeFn contractCaseW := by
  have ht0 := core_fst; have hr0 := core_snd; have ht1 := core_fst_of hr0; have hrest := core_snd_of hr0
  have hp0 := core_drop4_of ht0; have hsp1 := core_splitSubtree hrest
  have hsp2 := core_splitManySubtrees hp0 (core_snd_of hsp1)
  have hsp3 := core_splitSubtree (core_snd_of hsp2); have hsp4 := core_splitSubtree (core_snd_of hsp3)
  exact (core_iteBool (core_orBool (core_tagEq ht1 7) (core_tagEq ht1 8))
    (core_pair (core_const [true]) (core_appendList (core_substGenTokW
      (core_pair (core_fst_of hsp1) (core_fst_of hsp2)) (core_consBit_of hp0 true) (core_const []) (core_const [true])
      (core_iteBool (core_tagEq ht1 7) (core_fst_of hsp3) (core_fst_of hsp4))) (core_snd_of hsp4)))
    (core_const (pairWord [false] []))).of_eq fun _ => rfl

private theorem core_contractBangW : CorePolyTimeFn contractBangW := by
  have ht0 := core_fst; have hr0 := core_snd; have ht1 := core_fst_of hr0; have hrest := core_snd_of hr0
  have hp0 := core_drop4_of ht0; have hp1 := core_drop4_of ht1
  have hsp1 := core_splitManySubtrees hp1 hrest; have hsp2 := core_splitSubtree (core_snd_of hsp1)
  have hsp3 := core_splitSubtree (core_snd_of hsp2)
  have hvals := core_makeBangValsW hp0 hp1 (core_fst_of hsp2)
  have hbody := core_substGenTokW hvals hp0 (core_unaryLenMul hp1 hp0) (core_const [false]) (core_fst_of hsp3)
  exact (core_iteBool (core_tagEq ht1 12)
    (core_pair (core_const [true]) (core_appendList (core_wrapLetBangsTokW hp0 (core_fst_of hsp1) hbody) (core_snd_of
      hsp3)))
    (core_const (pairWord [false] []))).of_eq fun _ => rfl

/-- `contractHeadTokW` is in `CorePolyTimeFn`. -/
theorem core_contractHeadTokW : CorePolyTimeFn contractHeadTokW := by
  have ht0 := core_fst; have hr0 := core_snd; have ht1 := core_fst_of hr0; have hrest := core_snd_of hr0
  have hno := core_const (pairWord [false] [])
  exact (core_iteBool (core_orBool (core_isNil_of core_id) (core_isNil_of hr0)) hno
    (core_iteBool (core_andBool (core_tagEq ht0 2) (core_tagEq ht1 1)) (core_pair (core_const [true]) hrest)
    (core_iteBool (core_andBool (core_tagEq ht0 11) (core_tagEq ht1 10)) (core_pair (core_const [true]) hrest)
    (core_iteBool (core_tagEq ht0 4) core_contractAppW
    (core_iteBool (core_tagEq ht0 6) core_contractLetPairW
    (core_iteBool (core_tagEq ht0 9) core_contractCaseW
    (core_iteBool (core_tagEq ht0 13) core_contractBangW hno))))))).of_eq fun _ => rfl

private theorem encTokList_cons' (tok : SLLTok) (ts : List SLLTok) :
    encTokList (tok :: ts) = pairWord (encTok tok) (encTokList ts) := rfl

private theorem encTokList_append' (a b : List SLLTok) :
    appendListW (encTokList a) (encTokList b) = encTokList (a ++ b) := by
  simp only [encTokList, appendListW_encWordList, List.map_append]

private theorem contractHeadTokW_enc (t : SLLTerm) (suf : List SLLTok) :
    contractHeadTokW (encTokList (toToks t ++ suf)) =
      match contractHeadToks (toToks t ++ suf) with
      | some c => pairWord [true] (encTokList c)
      | none => pairWord [false] [] := by
  have hnone : ∀ (tok : SLLTok) (rest : List SLLTok), tok.tag ∉ ([2, 4, 6, 9, 11, 13] : List Nat) →
      contractHeadTokW (encTokList (tok :: rest)) = pairWord [false] [] := by
    intro tok rest hnt
    cases rest with
    | nil => simp [contractHeadTokW, encTokList, encWordList]
    | cons tok1 rest1 =>
        simp only [contractHeadTokW, encTokList_cons', fstWord_pairWord, sndWord_pairWord,
          pairWord_isEmpty_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, take4W_encTok]
        cases tok <;> simp_all [SLLTok.tag, encTag4]
  cases t with
  | var x => rw [toToks, List.singleton_append, hnone (.var x) suf (by simp [SLLTok.tag])]; rfl
  | unitVal => rw [toToks, List.singleton_append, hnone .unitVal suf (by simp [SLLTok.tag])]; rfl
  | lam u => rw [toToks, List.cons_append, hnone .lam _ (by simp [SLLTok.tag])]; rfl
  | pair u v => rw [toToks, List.cons_append, hnone .pair _ (by simp [SLLTok.tag])]; rfl
  | inl u => rw [toToks, List.cons_append, hnone .inl _ (by simp [SLLTok.tag])]; rfl
  | inr u => rw [toToks, List.cons_append, hnone .inr _ (by simp [SLLTok.tag])]; rfl
  | tLam u => rw [toToks, List.cons_append, hnone .tLam _ (by simp [SLLTok.tag])]; rfl
  | promote args v => rw [toToks, List.cons_append, hnone (.promote args.length) _ (by simp [SLLTok.tag])]; rfl
  | letUnit a b =>
      cases a <;> simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractHeadToks,
        encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4] <;> rfl
  | tApp u =>
      cases u <;> simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractHeadToks,
        encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4] <;> rfl
  | app u v =>
      cases u with
      | lam body =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractAppW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4, splitSubtreeW_enc, splitSubtree_toToks]
          change pairWord [true] (appendListW (substGenTokW (encTokListList ([v].map toToks))
            (encNat [v].length) (encNat 0) [false] (encTokList (toToks body))) (encTokList suf)) = _
          rw [substGenTokW_enc, encTokList_append']; rfl
      | letBang r z body =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractAppW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4,
            splitSubtreeW_enc, splitSubtree_toToks]
          change pairWord [true] (pairWord (encTok (.letBang r)) (appendListW (encTokList (toToks z))
            (appendListW (pairWord (encTok .app) (appendListW (encTokList (toToks body))
              (shiftTokW (encNat 0) (encNat r) (encTokList (toToks v))))) (encTokList suf)))) = _
          rw [shiftTokW_enc, encTokList_append', ← encTokList_cons', encTokList_append', encTokList_append',
            ← encTokList_cons']
          simp only [encTokList_cons', List.cons_append, List.append_assoc]
      | _ =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractAppW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4]; rfl
  | letPair a b =>
      cases a with
      | pair v₁ v₂ =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractLetPairW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4, splitSubtreeW_enc, splitSubtree_toToks]
          change pairWord [true] (appendListW (substGenTokW (encTokListList ([v₁, v₂].map toToks))
            (encNat [v₁, v₂].length) (encNat 0) [false] (encTokList (toToks b))) (encTokList suf)) = _
          rw [substGenTokW_enc, encTokList_append']; rfl
      | letBang r z body =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractLetPairW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4,
            splitSubtreeW_enc, splitSubtree_toToks]
          change pairWord [true] (pairWord (encTok (.letBang r)) (appendListW (encTokList (toToks z))
            (appendListW (pairWord (encTok .letPair) (appendListW (encTokList (toToks body))
              (shiftTokW (encNat 2) (encNat r) (encTokList (toToks b))))) (encTokList suf)))) = _
          rw [shiftTokW_enc, encTokList_append', ← encTokList_cons', encTokList_append', encTokList_append',
            ← encTokList_cons']
          simp only [encTokList_cons', List.cons_append, List.append_assoc]
      | _ =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractLetPairW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4]; rfl
  | caseSum env s u₁ u₂ =>
      cases s with
      | inl v =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractCaseW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4,
            splitSubtreeW_enc, splitManySubtreesW_enc, splitSubtree_toToks, splitManySubtrees_toToksList]
          change pairWord [true] (appendListW (substGenTokW (encTokListList ((v :: env).map toToks))
            (encNat (v :: env).length) (encNat 0) [true] (encTokList (toToks u₁))) (encTokList suf)) = _
          rw [substGenTokW_enc, encTokList_append']; rfl
      | inr v =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractCaseW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4,
            splitSubtreeW_enc, splitManySubtreesW_enc, splitSubtree_toToks, splitManySubtrees_toToksList]
          change pairWord [true] (appendListW (substGenTokW (encTokListList ((v :: env).map toToks))
            (encNat (v :: env).length) (encNat 0) [true] (encTokList (toToks u₂))) (encTokList suf)) = _
          rw [substGenTokW_enc, encTokList_append']; rfl
      | _ =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractCaseW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4]; rfl
  | letBang r z u =>
      cases z with
      | promote args v =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractBangW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, drop4W_encTok, SLLTok.tag, SLLTok.payload, encTag4,
            splitSubtreeW_enc, splitManySubtreesW_enc, splitSubtree_toToks, splitManySubtrees_toToksList,
              makeBangValsW_enc]
          let valsT : List SLLTerm := (List.range r).map (fun j => rename (bangCopyRen r args.length j) v)
          have hvals_eq : valsT.map toToks = (List.range r).map (fun j => bangCopyRenToks r args.length j (toToks v)) :=
            by
            simp only [valsT, List.map_map]; apply List.map_congr_left; intro j _
            exact (bangCopyRenToks_toToks r args.length j v).symm
          have hvals_len : valsT.length = r := by simp [valsT]
          have hmul_len : (encNat args.length).length * (encNat r).length = args.length * r := by simp [encNat]
          rw [hmul_len, ← hvals_eq]
          change pairWord [true] (appendListW (wrapLetBangsTokW (encNat r) (encTokListList (args.map toToks))
            (substGenTokW (encTokListList (valsT.map toToks)) (encNat r) (encNat (args.length * r)) [false]
              (encTokList (toToks u)))) (encTokList suf)) = _
          rw [← hvals_len, substGenTokW_enc, substGenToks_toToks, wrapLetBangsTokW_enc, ← substGenToks_toToks,
            encTokList_append', hvals_len, hvals_eq]
      | _ =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadTokW, contractBangW, contractHeadToks,
            encTokList_cons', fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, take4W_encTok, SLLTok.tag, encTag4]; rfl

private def scanTokStepW (acc : Word) : Word :=
  let dn := fstWord acc; let rp := fstWord (sndWord acc); let rm := sndWord (sndWord acc)
  if dn.headD false || rm.isEmpty then acc
  else
    let ch := contractHeadTokW rm
    if (fstWord ch).headD false then pairWord [true] (pairWord rp (sndWord ch))
    else pairWord [false] (pairWord (pairWord (fstWord rm) rp) (sndWord rm))

/-- Word-level leftmost-outermost single-step `SLL2` reducer realizing `stepRawToks`. -/
def stepRawTokW (ts : Word) : Word :=
  let res := Nat.iterate scanTokStepW ts.length (pairWord [false] (pairWord [] ts))
  revAppendW (fstWord (sndWord res)) (sndWord (sndWord res))

/-- `stepRawTokW` is in `CorePolyTimeFn`. -/
theorem core_stepRawTokW : CorePolyTimeFn stepRawTokW := by
  rcases core_contractHeadTokW with ⟨wch⟩
  have hacc := core_fst
  have hdn := core_fst_of hacc; have hrp := core_fst_of (core_snd_of hacc); have hrm := core_snd_of (core_snd_of hacc)
  have hch := core_comp ⟨wch⟩ hrm
  have hstep : CorePolyTimeFn (fun p => scanTokStepW (fstWord p)) :=
    (core_iteBool (core_orBool (core_headD_bit hdn) (core_isNil_of hrm)) hacc
      (core_iteBool (core_headD_bit (core_fst_of hch))
        (core_pair (core_const [true]) (core_pair hrp (core_snd_of hch)))
        (core_pair (core_const [false]) (core_pair (core_pair (core_fst_of hrm) hrp) (core_snd_of hrm))))).of_eq
      fun _ => rfl
  have hloop := core_iter_env (step := fun a _ => scanTokStepW a) core_id
    (core_pair (core_const [false]) (core_pair (core_const []) core_id)) hstep
    (fun u acc => ∃ (dn : Bool) (rp rm : Word), acc = pairWord [dn] (pairWord rp rm) ∧
      (dn = false → rp.length + rm.length ≤ u.length) ∧
      (dn = true → rp.length ≤ u.length ∧ rm.length ≤ wch.coeff * (u.length + 1) ^ wch.deg))
    (6 + wch.coeff) (wch.deg + 1)
    (fun u => ⟨false, [], u, rfl, by simp, by simp⟩)
    (fun u acc ⟨dn, rp, rm, hacc, hnf, htr⟩ => by
      subst hacc
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1d : 1 ≤ (u.length + 1) ^ wch.deg := Nat.one_le_pow _ _ hn
      have hlin : u.length + 1 ≤ (u.length + 1) ^ (wch.deg + 1) :=
        Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by omega))
      have hpow : (u.length + 1) ^ wch.deg ≤ (u.length + 1) ^ (wch.deg + 1) :=
        Nat.pow_le_pow_right hn (by omega)
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length]; simp only [List.length_singleton]
        cases dn
        · have := hnf rfl; rw [Nat.add_mul]; nlinarith
        · obtain ⟨h1, h2⟩ := htr rfl
          have h3 : wch.coeff * (u.length + 1) ^ wch.deg ≤ wch.coeff * (u.length + 1) ^ (wch.deg + 1) :=
            Nat.mul_le_mul_left _ hpow
          rw [Nat.add_mul]; nlinarith
      · unfold scanTokStepW
        cases dn
        · cases hrm0 : rm with
          | nil => exact ⟨false, rp, [], by simp, by simpa [hrm0] using hnf, by simp⟩
          | cons b bs =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.isEmpty_cons,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              have hle := hnf rfl; rw [hrm0] at hle
              split_ifs
              · refine ⟨true, rp, sndWord (contractHeadTokW (b :: bs)), rfl, by simp, fun _ => ⟨by omega, ?_⟩⟩
                have h1 := Nat.le_trans (sndWord_length_le _) (wch.len_le (b :: bs))
                exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
              · refine ⟨false, pairWord (fstWord (b :: bs)) rp, sndWord (b :: bs), rfl, fun _ => ?_, by simp⟩
                have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
                rw [pairWord_length]; omega
        · exact ⟨true, rp, rm, by simp, by simp, htr⟩)
  exact (core_revAppend (core_fst_of (core_snd_of hloop)) (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

private theorem scanTokStepW_done (rp rm : Word) :
    ∀ n, Nat.iterate scanTokStepW n (pairWord [true] (pairWord rp rm)) = pairWord [true] (pairWord rp rm)
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; simpa [scanTokStepW] using scanTokStepW_done rp rm n

private theorem scanTokStepW_nil (rp : Word) :
    ∀ n, Nat.iterate scanTokStepW n (pairWord [false] (pairWord rp [])) = pairWord [false] (pairWord rp [])
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; simpa [scanTokStepW] using scanTokStepW_nil rp n

private theorem scanTokStepW_enc_all :
    (∀ t rp suf, let res := Nat.iterate scanTokStep (toToks t).length (false, rp, toToks t ++ suf)
      Nat.iterate scanTokStepW (toToks t).length
        (pairWord [false] (pairWord (encTokList rp) (encTokList (toToks t ++ suf)))) =
        pairWord [res.1] (pairWord (encTokList res.2.1) (encTokList res.2.2))) ∧
    (∀ ts rp suf, let res := Nat.iterate scanTokStep (toToksList ts).length (false, rp, toToksList ts ++ suf)
      Nat.iterate scanTokStepW (toToksList ts).length
        (pairWord [false] (pairWord (encTokList rp) (encTokList (toToksList ts ++ suf)))) =
        pairWord [res.1] (pairWord (encTokList res.2.1) (encTokList res.2.2))) := by
  let encSt : Bool × List SLLTok × List SLLTok → Word := fun s =>
    pairWord [s.1] (pairWord (encTokList s.2.1) (encTokList s.2.2))
  have hdone : ∀ {n : Nat} {s : Bool × List SLLTok × List SLLTok}, s.1 = true →
      Nat.iterate scanTokStep n s = s ∧ Nat.iterate scanTokStepW n (encSt s) = encSt s := by
    intro n s hs; rcases s with ⟨d, rp, rm⟩; simp only at hs; subst hs
    exact ⟨scanTokStep_done rp rm n, scanTokStepW_done _ _ n⟩
  have hcat : ∀ {ta tb : List SLLTok},
      (∀ rp suf, Nat.iterate scanTokStepW ta.length (encSt (false, rp, ta ++ suf)) =
        encSt (Nat.iterate scanTokStep ta.length (false, rp, ta ++ suf))) →
      (∀ rp suf, (Nat.iterate scanTokStep ta.length (false, rp, ta ++ suf)).1 = false →
        ∃ rp', Nat.iterate scanTokStep ta.length (false, rp, ta ++ suf) = (false, rp', suf)) →
      (∀ rp suf, Nat.iterate scanTokStepW tb.length (encSt (false, rp, tb ++ suf)) =
        encSt (Nat.iterate scanTokStep tb.length (false, rp, tb ++ suf))) →
      ∀ rp suf, Nat.iterate scanTokStepW (ta ++ tb).length (encSt (false, rp, (ta ++ tb) ++ suf)) =
        encSt (Nat.iterate scanTokStep (ta ++ tb).length (false, rp, (ta ++ tb) ++ suf)) := by
    intro ta tb ha htail hb rp suf
    rw [List.length_append, Nat.add_comm ta.length, Function.iterate_add_apply, Function.iterate_add_apply,
      List.append_assoc, ha rp (tb ++ suf)]
    set s1 := Nat.iterate scanTokStep ta.length (false, rp, ta ++ (tb ++ suf))
    cases hs1 : s1.1 with
    | true => rw [(hdone hs1).1, (hdone hs1).2]
    | false =>
        obtain ⟨rp', hrp'⟩ := htail rp (tb ++ suf) hs1
        have hs1' : s1 = (false, rp', tb ++ suf) := hrp'
        rw [hs1']; exact hb rp' suf
  have htermTail : ∀ (t : SLLTerm) rp suf,
      (Nat.iterate scanTokStep (toToks t).length (false, rp, toToks t ++ suf)).1 = false →
      ∃ rp', Nat.iterate scanTokStep (toToks t).length (false, rp, toToks t ++ suf) = (false, rp', suf) := by
    intro t rp suf h; have hst := scanTokStep_toToks_all.1 t rp suf
    cases hn : rawNextStep t with
    | some _ => rw [hn] at hst; exact absurd h (by simp [hst.1])
    | none => rw [hn] at hst; exact ⟨(toToks t).reverse ++ rp, hst⟩
  have hlistTail : ∀ (ts : List SLLTok) (xs : List SLLTerm), ts = toToksList xs → ∀ rp suf,
      (Nat.iterate scanTokStep ts.length (false, rp, ts ++ suf)).1 = false →
      ∃ rp', Nat.iterate scanTokStep ts.length (false, rp, ts ++ suf) = (false, rp', suf) := by
    intro ts xs hts rp suf h; subst hts; have hst := scanTokStep_toToks_all.2 xs rp suf
    cases hn : rawNextStepList xs with
    | some _ => rw [hn] at hst; exact absurd h (by simp [hst.1])
    | none => rw [hn] at hst; exact ⟨(toToksList xs).reverse ++ rp, hst⟩
  have hroot : ∀ (t : SLLTerm) (tok : SLLTok) (body : List SLLTok), toToks t = tok :: body →
      (∀ rp suf, Nat.iterate scanTokStepW body.length (encSt (false, rp, body ++ suf)) =
        encSt (Nat.iterate scanTokStep body.length (false, rp, body ++ suf))) →
      ∀ rp suf, Nat.iterate scanTokStepW (toToks t).length (encSt (false, rp, toToks t ++ suf)) =
        encSt (Nat.iterate scanTokStep (toToks t).length (false, rp, toToks t ++ suf)) := by
    intro t tok body htok hbody rp suf
    have hch := contractHeadTokW_enc t suf
    rw [htok, List.length_cons, Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases hc : contractHeadToks (toToks t ++ suf) with
    | some out =>
        rw [hc] at hch; rw [htok, List.cons_append] at hc hch
        have hstepW : scanTokStepW (encSt (false, rp, tok :: (body ++ suf))) = encSt (true, rp, out) := by
          simp only [encSt, scanTokStepW, encTokList_cons', fstWord_pairWord,
            sndWord_pairWord, List.headD_cons, pairWord_isEmpty_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [← encTokList_cons', hch]; simp
        have hstepT : scanTokStep (false, rp, tok :: (body ++ suf)) = (true, rp, out) := by simp [scanTokStep, hc]
        rw [List.cons_append, hstepW, hstepT, scanTokStepW_done, scanTokStep_done]
    | none =>
        rw [hc] at hch; rw [htok, List.cons_append] at hc hch
        have hstepW : scanTokStepW (encSt (false, rp, tok :: (body ++ suf))) = encSt (false, tok :: rp, body ++ suf) :=
          by
          simp only [encSt, scanTokStepW, encTokList_cons', fstWord_pairWord,
            sndWord_pairWord, List.headD_cons, pairWord_isEmpty_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [← encTokList_cons', hch]; simp
        have hstepT : scanTokStep (false, rp, tok :: (body ++ suf)) = (false, tok :: rp, body ++ suf) := by
          simp [scanTokStep, hc]
        rw [List.cons_append, hstepW, hstepT]; exact hbody (tok :: rp) suf
  refine SLLTerm.inductWithList
    (P := fun t => ∀ rp suf, Nat.iterate scanTokStepW (toToks t).length (encSt (false, rp, toToks t ++ suf)) =
      encSt (Nat.iterate scanTokStep (toToks t).length (false, rp, toToks t ++ suf)))
    (Q := fun ts => ∀ rp suf, Nat.iterate scanTokStepW (toToksList ts).length (encSt (false, rp,
      toToksList ts ++ suf)) =
      encSt (Nat.iterate scanTokStep (toToksList ts).length (false, rp, toToksList ts ++ suf)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x => hroot (.var x) (.var x) [] rfl (fun _ _ => rfl)
  · exact hroot .unitVal .unitVal [] rfl (fun _ _ => rfl)
  · exact fun a b iha ihb => hroot (.letUnit a b) .letUnit _ rfl (hcat iha (htermTail a) ihb)
  · exact fun u ihu => hroot (.lam u) .lam _ rfl ihu
  · exact fun u v ihu ihv => hroot (.app u v) .app _ rfl (hcat ihu (htermTail u) ihv)
  · exact fun u v ihu ihv => hroot (.pair u v) .pair _ rfl (hcat ihu (htermTail u) ihv)
  · exact fun a b iha ihb => hroot (.letPair a b) .letPair _ rfl (hcat iha (htermTail a) ihb)
  · exact fun u ihu => hroot (.inl u) .inl _ rfl ihu
  · exact fun u ihu => hroot (.inr u) .inr _ rfl ihu
  · intro env s u₁ u₂ ihe ihs ih1 ih2
    exact hroot (.caseSum env s u₁ u₂) (.caseSum env.length) _ (by simp only [toToks, List.append_assoc])
      (hcat ihs (htermTail s) (hcat ihe (hlistTail _ env rfl) (hcat ih1 (htermTail u₁) ih2)))
  · exact fun u ihu => hroot (.tLam u) .tLam _ rfl ihu
  · exact fun u ihu => hroot (.tApp u) .tApp _ rfl ihu
  · exact fun args v iha ihv => hroot (.promote args v) (.promote args.length) _ rfl
      (hcat iha (hlistTail _ args rfl) ihv)
  · exact fun r z u ihz ihu => hroot (.letBang r z u) (.letBang r) _ rfl (hcat ihz (htermTail z) ihu)
  · intro _ _; rfl
  · exact fun t ts iht ihts => hcat iht (htermTail t) ihts

/-- `stepRawTokW` realizes `stepRawToks` on encoded serialized `SLL2` terms. -/
theorem stepRawTokW_enc (t : SLLTerm) :
    stepRawTokW (encTokList (toToks t)) = encTokList (stepRawToks (toToks t)) := by
  unfold stepRawTokW stepRawToks
  have hge : (toToks t).length ≤ (encTokList (toToks t)).length := by
    simpa [encTokList] using encWordList_length_ge ((toToks t).map encTok)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
  rw [hk, Nat.add_comm, Function.iterate_add_apply]
  have hsim := scanTokStepW_enc_all.1 t [] []; simp only [List.append_nil] at hsim
  have hnil : pairWord [false] (pairWord [] (encTokList (toToks t))) =
      pairWord [false] (pairWord (encTokList []) (encTokList (toToks t))) := rfl
  rw [hnil, hsim]
  have hst := scanTokStep_toToks_all.1 t [] []; simp only [List.append_nil] at hst
  cases hn : rawNextStep t with
  | some t' =>
      rw [hn] at hst; rw [hst.1, scanTokStepW_done]
      simp only [fstWord_pairWord, sndWord_pairWord, encTokList, revAppendW_encWordList,
        ← List.map_reverse, ← List.map_append]
  | none =>
      rw [hn] at hst; rw [hst]; simp only [encTokList, encWordList, List.map_nil]; rw [scanTokStepW_nil]
      simp only [fstWord_pairWord, sndWord_pairWord]
      have hnil2 : ([] : Word) = encWordList [] := rfl
      rw [hnil2, revAppendW_encWordList, ← List.map_reverse, List.append_nil, List.append_nil]

/-! ## Section 2: Soundness (`InSLLComputable → BMPolyTimeFn`) -/



private def revBitsStepW (acc : SLLWord) : SLLWord :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)

private def revBitsW (w : SLLWord) : SLLWord :=
  sndWord (Nat.iterate revBitsStepW w.length (pairWord w []))

private theorem revBitsW_eq_reverse (w : SLLWord) : revBitsW w = w.reverse := by
  suffices ∀ (xs acc : SLLWord) (n : Nat), xs.length ≤ n →
      Nat.iterate revBitsStepW n (pairWord xs acc) = pairWord [] (xs.reverse ++ acc) by
    simpa [revBitsW] using congrArg sndWord (this w [] w.length (Nat.le_refl _))
  intro xs; induction xs with
  | nil =>
      intro acc n _; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply]; simpa [revBitsStepW] using ih
  | cons b bs ih =>
      intro acc n hn; cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          simp only [revBitsStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          rw [ih (b :: acc) n' (by simp at hn; omega)]
          simp [List.reverse_cons, List.append_assoc]

private theorem core_revBitsW {f : SLLWord → SLLWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  have hrm := core_fst_of core_fst; have hout := core_snd_of core_fst
  have hstep : CorePolyTimeFn (fun p => revBitsStepW (fstWord p)) :=
    (core_iteBool (core_isNil_of hrm) core_fst
      (core_pair (core_tailW_of hrm)
        (core_iteBool (core_headD_bit hrm) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq
      fun p => by
        unfold revBitsStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
        by_cases h1 : (fstWord (fstWord p)).isEmpty = true
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          cases h2 : (fstWord (fstWord p)).headD false <;> simp [h2]
  have hbase : CorePolyTimeFn revBitsW :=
    core_snd_of (core_iter_env (step := fun a _ => revBitsStepW a) core_id (core_pair core_id (core_const [])) hstep
      (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length = u.length) 3 1
      (fun u => ⟨u, [], rfl, by simp⟩)
      (fun u acc ⟨rm, out, hacc, hsum⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold revBitsStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
        cases rm with
        | nil => exact ⟨[], out, by simp, hsum⟩
        | cons b bs => exact ⟨bs, b :: out, by simp, by simp at hsum ⊢; omega⟩))
  exact (core_comp hbase hf).of_eq fun x => revBitsW_eq_reverse (f x)

private def decodeTokStepW (acc : SLLWord) : SLLWord :=
  let dn := fstWord acc; let tags := fstWord (sndWord acc)
  let ro := fstWord (sndWord (sndWord acc)); let rm := sndWord (sndWord (sndWord acc))
  if dn.headD false then acc
  else if rm.isEmpty then pairWord [true] (pairWord tags (pairWord ro []))
  else
    let tok0 := fstWord rm; let rm1 := sndWord rm; let t0 := take4W tok0
    if t0 == encTag4 3 then
      pairWord [false] (pairWord (pairWord [] tags) (pairWord ro rm1))
    else if !rm1.isEmpty && (t0 == encTag4 13) && (take4W (fstWord rm1) == encTag4 0) then
      let tag := nthListW (drop4W (fstWord rm1)) tags
      pairWord [false] (pairWord (pushCopiesW (drop4W tok0) tag tags) (pairWord ro (sndWord rm1)))
    else if !rm1.isEmpty && (t0 == encTag4 4) && (take4W (fstWord rm1) == encTag4 0) then
      let tag := nthListW (drop4W (fstWord rm1)) tags
      if tag.isEmpty then pairWord [true] (pairWord tags (pairWord ro []))
      else pairWord [false] (pairWord tags (pairWord (tag.headD false :: ro) (sndWord rm1)))
    else pairWord [true] (pairWord tags (pairWord ro []))

/-- Word-level decoder realizing `decodeWordToks` (and hence `decodeWordSLL`). -/
def decodeWordTokW (ts : SLLWord) : SLLWord :=
  let r1 := sndWord ts; let r2 := sndWord r1; let body := sndWord r2
  if !ts.isEmpty && !r1.isEmpty && !r2.isEmpty &&
      (take4W (fstWord ts) == encTag4 10) && (take4W (fstWord r1) == encTag4 3) &&
      (take4W (fstWord r2) == encTag4 3) then
    let initTags := pairWord [true] (pairWord [false] [])
    let res := Nat.iterate decodeTokStepW body.length
      (pairWord [false] (pairWord initTags (pairWord [] body)))
    (fstWord (sndWord (sndWord res))).reverse
  else []

private def ValidTagList (maxCnt : Nat) (w : SLLWord) : Prop :=
  ∃ ts : List SLLWord, w = encWordList ts ∧ ts.length ≤ maxCnt ∧ ∀ t ∈ ts, t.length ≤ 1

private theorem validTagList_len_le {maxCnt : Nat} {w : SLLWord} (hv : ValidTagList maxCnt w) :
    w.length ≤ 3 * maxCnt := by
  rcases hv with ⟨ts, rfl, hlen, hmax⟩
  suffices ∀ (xs : List SLLWord), (∀ t ∈ xs, t.length ≤ 1) → (encWordList xs).length ≤ 3 * xs.length by
    have := this ts hmax; omega
  intro xs; induction xs with
  | nil => intro _; simp [encWordList]
  | cons x xs ih =>
      intro hx
      have h1 : x.length ≤ 1 := hx x (by simp)
      have h2 := ih (fun t ht => hx t (by simp [ht]))
      simp only [encWordList, pairWord_length, List.length_cons]; omega

private theorem nthListW_validTagList {maxCnt : Nat} {idx w : SLLWord} (hv : ValidTagList maxCnt w) :
    (nthListW idx w).length ≤ 1 := by
  rcases hv with ⟨ts, rfl, _, hmax⟩
  have h : nthListW idx (encWordList ts) = ts[idx.length]?.getD [] := by
    have h1 : nthListW idx (encWordList ts) = nthListW (encNat idx.length) (encWordList ts) := by
      simp [nthListW, encNat]
    rw [h1, nthListW_encWordList]
  rw [h]
  cases hg : ts[idx.length]? with
  | none => simp
  | some t => simp [hmax t (List.mem_of_getElem? hg)]

/-- `decodeWordTokW` is in `CorePolyTimeFn`. -/
theorem core_decodeWordTokW : CorePolyTimeFn decodeWordTokW := by
  have hacc := core_fst
  have hdn := core_fst_of hacc; have htg := core_fst_of (core_snd_of hacc)
  have hro := core_fst_of (core_snd_of (core_snd_of hacc))
  have hrm := core_snd_of (core_snd_of (core_snd_of hacc))
  have htok0 := core_fst_of hrm; have hrm1 := core_snd_of hrm
  have htag := core_nthList (core_drop4_of (core_fst_of hrm1)) htg
  have hstop := core_pair (core_const [true]) (core_pair htg (core_pair hro (core_const [])))
  have hstep : CorePolyTimeFn (fun p => decodeTokStepW (fstWord p)) :=
    (core_iteBool (core_headD_bit hdn) hacc
      (core_iteBool (core_isNil_of hrm) hstop
      (core_iteBool (core_tagEq htok0 3)
        (core_pair (core_const [false]) (core_pair (core_pair (core_const []) htg) (core_pair hro hrm1)))
      (core_iteBool (core_andBool (core_andBool (core_isNonEmpty hrm1) (core_tagEq htok0 13))
          (core_tagEq (core_fst_of hrm1) 0))
        (core_pair (core_const [false])
          (core_pair (core_pushCopies (core_drop4_of htok0) htag htg) (core_pair hro (core_snd_of hrm1))))
      (core_iteBool (core_andBool (core_andBool (core_isNonEmpty hrm1) (core_tagEq htok0 4))
          (core_tagEq (core_fst_of hrm1) 0))
        (core_iteBool (core_isNil_of htag) hstop
          (core_pair (core_const [false]) (core_pair htg
            (core_pair (core_iteBool (core_headD_bit htag) (core_consBit_of hro true)
              (core_consBit_of hro false)) (core_snd_of hrm1)))))
        hstop))))).of_eq fun p => by
          unfold decodeTokStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
          split_ifs with c0 c1 c2 c3 c4 c5 c6
          all_goals try rfl
          · exact congrArg (fun b => pairWord [false] (pairWord (fstWord (sndWord (fstWord p)))
              (pairWord (b :: fstWord (sndWord (sndWord (fstWord p))))
                (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord p))))))))) c6.symm
          · exact congrArg (fun b => pairWord [false] (pairWord (fstWord (sndWord (fstWord p)))
              (pairWord (b :: fstWord (sndWord (sndWord (fstWord p))))
                (sndWord (sndWord (sndWord (sndWord (sndWord (fstWord p)))))))))
              (Bool.eq_false_iff.mpr c6).symm
  let initTags := pairWord [true] (pairWord [false] [])
  have hloop : CorePolyTimeFn (fun body =>
      Nat.iterate decodeTokStepW body.length (pairWord [false] (pairWord initTags (pairWord [] body)))) :=
    core_iter_env (step := fun a _ => decodeTokStepW a) core_id
      (core_pair (core_const [false]) (core_pair (core_const initTags) (core_pair (core_const []) core_id)))
      hstep
      (fun u acc => ∃ (dn : Bool) (tg ro rm : SLLWord),
        acc = pairWord [dn] (pairWord tg (pairWord ro rm)) ∧ rm.length ≤ u.length ∧
        ValidTagList (2 + (u.length - rm.length)) tg ∧ ro.length ≤ u.length - rm.length)
      25 1
      (fun u => ⟨false, initTags, [], u, rfl, Nat.le_refl _,
        ⟨[[true], [false]], rfl, by simp, fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp⟩, by simp⟩)
      (fun u acc ⟨dn, tg, ro, rm, hacc, hrm_le, hvt, hro_le⟩ => by
        subst hacc
        have htg_len := validTagList_len_le hvt
        refine ⟨by rw [pairWord_length, pairWord_length, pairWord_length, Nat.pow_one]; simp; omega, ?_⟩
        unfold decodeTokStepW
        cases dn
        · cases hrm0 : rm with
          | nil =>
              exact ⟨true, tg, ro, [], by simp, by simp,
                by simpa [hrm0] using hvt, by simpa [hrm0] using hro_le⟩
          | cons b bs =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte]
              have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
              rw [hrm0] at hrm_le hvt hro_le
              split_ifs with c1 c2 c3 c4
              · rcases hvt with ⟨ts, rfl, htl, htm⟩
                refine ⟨false, pairWord [] (encWordList ts), ro, sndWord (b :: bs), rfl, by omega,
                  ⟨[] :: ts, rfl, by simp; omega, fun t ht => by
                    simp at ht; rcases ht with rfl | ht <;> [simp; exact htm t ht]⟩,
                  by omega⟩
              · have hne1 : sndWord (b :: bs) ≠ [] := by intro h; simp [h] at c2
                have hlt1 := pairWord_decomp_lt hne1
                have hd4 : (drop4W (fstWord (b :: bs))).length ≤ (fstWord (b :: bs)).length := by
                  unfold drop4W
                  have h : ∀ w : SLLWord, w.tail.length ≤ w.length := fun w => by cases w <;> simp
                  exact Nat.le_trans (h _) (Nat.le_trans (h _) (Nat.le_trans (h _) (h _)))
                have htag_le := nthListW_validTagList (idx := drop4W (fstWord (sndWord (b :: bs)))) hvt
                rcases hvt with ⟨ts, rfl, htl, htm⟩
                have hpc : pushCopiesW (drop4W (fstWord (b :: bs)))
                    (nthListW (drop4W (fstWord (sndWord (b :: bs)))) (encWordList ts)) (encWordList ts) =
                    encWordList (List.replicate (drop4W (fstWord (b :: bs))).length
                      (nthListW (drop4W (fstWord (sndWord (b :: bs)))) (encWordList ts)) ++ ts) := by
                  have h : pushCopiesW (drop4W (fstWord (b :: bs)))
                      (nthListW (drop4W (fstWord (sndWord (b :: bs)))) (encWordList ts)) (encWordList ts) =
                      pushCopiesW (encNat (drop4W (fstWord (b :: bs))).length)
                        (nthListW (drop4W (fstWord (sndWord (b :: bs)))) (encWordList ts)) (encWordList ts) := by
                    simp [pushCopiesW, encNat]
                  rw [h, pushCopiesW_encWordList]
                refine ⟨false, _, ro, sndWord (sndWord (b :: bs)), rfl, by omega, ?_, by omega⟩
                rw [hpc]
                refine ⟨_, rfl, by simp; omega, fun t ht => ?_⟩
                simp only [List.mem_append, List.mem_replicate] at ht
                rcases ht with ⟨_, rfl⟩ | ht <;> [exact htag_le; exact htm t ht]
              · exact ⟨true, tg, ro, [], rfl, by simp,
                  by rcases hvt with ⟨ts, rfl, htl, htm⟩; exact ⟨ts, rfl, by simp; omega, htm⟩, by simp; omega⟩
              · have hne1 : sndWord (b :: bs) ≠ [] := by intro h; simp [h] at c3
                have hlt1 := pairWord_decomp_lt hne1
                refine ⟨false, tg, _, sndWord (sndWord (b :: bs)), rfl, by omega,
                  by rcases hvt with ⟨ts, rfl, htl, htm⟩; exact ⟨ts, rfl, by omega, htm⟩,
                  by simp only [List.length_cons]; omega⟩
              · exact ⟨true, tg, ro, [], rfl, by simp,
                  by rcases hvt with ⟨ts, rfl, htl, htm⟩; exact ⟨ts, rfl, by simp; omega, htm⟩, by simp; omega⟩
        · exact ⟨true, tg, ro, rm, by simp, hrm_le, hvt, hro_le⟩)
  have hr1 := core_snd; have hr2 := core_snd_of hr1; have hbody := core_snd_of hr2
  have hcond := core_andBool (core_andBool (core_andBool (core_andBool (core_andBool
    (core_isNonEmpty core_id) (core_isNonEmpty hr1)) (core_isNonEmpty hr2))
    (core_tagEq core_fst 10)) (core_tagEq (core_fst_of hr1) 3)) (core_tagEq (core_fst_of hr2) 3)
  exact (core_iteBool hcond
    (core_revBitsW (core_fst_of (core_snd_of (core_snd_of (core_comp hloop hbody)))))
    (core_const [])).of_eq fun _ => rfl

private theorem encTokList_cons_eq (tok : SLLTok) (ts : List SLLTok) :
    encTokList (tok :: ts) = pairWord (encTok tok) (encTokList ts) := rfl

private theorem encTokList_append_eq (a b : List SLLTok) :
    appendListW (encTokList a) (encTokList b) = encTokList (a ++ b) := by
  simp only [encTokList, appendListW_encWordList, List.map_append]

private theorem decodeTokStepW_enc :
    ∀ (n : Nat) (dn : Bool) (tags : List (Option Bool)) (ro : SLLWord) (rm : List SLLTok),
      let res := Nat.iterate decodeTokStep n (dn, tags, ro, rm)
      Nat.iterate decodeTokStepW n
        (pairWord [dn] (pairWord (encWordList (tags.map encOptBool)) (pairWord ro (encTokList rm)))) =
        pairWord [res.1] (pairWord (encWordList (res.2.1.map encOptBool)) (pairWord res.2.2.1 (encTokList res.2.2.2)))
  | 0, _, _, _, _ => rfl
  | n + 1, dn, tags, ro, rm => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hnth : ∀ i, nthListW (encNat i) (encWordList (tags.map encOptBool)) = encOptBool (tags[i]?).join := by
        intro i; rw [nthListW_encWordList, List.getElem?_map]
        cases tags[i]? with | none => rfl | some o => cases o <;> rfl
      have h1 : decodeTokStepW
          (pairWord [dn] (pairWord (encWordList (tags.map encOptBool)) (pairWord ro (encTokList rm)))) =
          let s := decodeTokStep (dn, tags, ro, rm)
          pairWord [s.1] (pairWord (encWordList (s.2.1.map encOptBool)) (pairWord s.2.2.1 (encTokList s.2.2.2))) := by
        cases dn with
        | true => simp [decodeTokStepW, decodeTokStep]
        | false =>
            cases rm with
            | nil => simp [decodeTokStepW, decodeTokStep, encTokList, encWordList]
            | cons tok0 rm1 =>
                cases tok0 with
                | lam =>
                    simp [decodeTokStepW, decodeTokStep, encTokList_cons_eq, pairWord_isEmpty_eq_false,
                      take4W_encTok, SLLTok.tag, encTag4, encOptBool, encWordList]
                | letBang r =>
                    cases rm1 with
                    | nil =>
                        simp [decodeTokStepW, decodeTokStep, encTokList_cons_eq, encTokList, encWordList,
                          pairWord_isEmpty_eq_false, take4W_encTok, SLLTok.tag, encTag4]
                    | cons tok1 rm2 =>
                        cases tok1 with
                        | var i =>
                            simp only [decodeTokStepW, decodeTokStep, encTokList_cons_eq, fstWord_pairWord,
                              sndWord_pairWord, List.headD_cons, pairWord_isEmpty_eq_false, Bool.or_self,
                              Bool.false_eq_true, Bool.not_false, ↓reduceIte, take4W_encTok, drop4W_encTok,
                              SLLTok.tag, SLLTok.payload, encTag4, beq_self_eq_true, Bool.and_self, hnth,
                              pushCopiesW_encWordList, List.map_append, List.map_replicate]
                            rfl
                        | _ =>
                            simp [decodeTokStepW, decodeTokStep, encTokList_cons_eq, pairWord_isEmpty_eq_false,
                              take4W_encTok, SLLTok.tag, encTag4, encTokList, encWordList]
                | app =>
                    cases rm1 with
                    | nil =>
                        simp [decodeTokStepW, decodeTokStep, encTokList_cons_eq, encTokList, encWordList,
                          pairWord_isEmpty_eq_false, take4W_encTok, SLLTok.tag, encTag4]
                    | cons tok1 rm2 =>
                        cases tok1 with
                        | var i =>
                            simp only [decodeTokStepW, decodeTokStep, encTokList_cons_eq, fstWord_pairWord,
                              sndWord_pairWord, List.headD_cons, pairWord_isEmpty_eq_false, Bool.or_self,
                              Bool.false_eq_true, Bool.not_false, ↓reduceIte, take4W_encTok, drop4W_encTok,
                              SLLTok.tag, SLLTok.payload, encTag4, hnth]
                            cases (tags[i]?).join with
                            | none => simp [encOptBool, encTokList, encWordList]
                            | some b => simp [encOptBool]
                        | _ =>
                            simp [decodeTokStepW, decodeTokStep, encTokList_cons_eq, pairWord_isEmpty_eq_false,
                              take4W_encTok, SLLTok.tag, encTag4, encTokList, encWordList]
                | _ =>
                    simp [decodeTokStepW, decodeTokStep, encTokList_cons_eq, pairWord_isEmpty_eq_false,
                      take4W_encTok, SLLTok.tag, encTag4, encTokList, encWordList]
      rw [h1]; exact decodeTokStepW_enc n _ _ _ _

/-- `decodeWordTokW` realizes `decodeWordSLL` on encoded serialized `SLL2` terms. -/
theorem decodeWordTokW_enc (t : SLLTerm) :
    decodeWordTokW (encTokList (toToks t)) = decodeWordSLL t := by
  rw [← decodeWordToks_toToks t]
  cases t with
  | tLam u =>
      cases u with
      | lam v =>
          cases v with
          | lam body =>
              simp only [toToks, decodeWordTokW, decodeWordToks, encTokList_cons_eq, fstWord_pairWord,
                sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.not_false, take4W_encTok, SLLTok.tag,
                encTag4, beq_self_eq_true, Bool.and_self, ↓reduceIte]
              have hinit : pairWord [true] (pairWord [false] []) =
                  encWordList ([some true, some false].map encOptBool) := rfl
              rw [hinit, decodeTokStepW_enc]; simp only [fstWord_pairWord, sndWord_pairWord]
              have hge : (toToks body).length ≤ (encTokList (toToks body)).length := by
                simpa [encTokList] using encWordList_length_ge ((toToks body).map encTok)
              rw [decodeTokStep_toToks body _ _ _ hge, decodeTokStep_toToks body _ _ _ (Nat.le_refl _)]
          | _ =>
              simp [toToks, decodeWordTokW, decodeWordToks, encTokList_cons_eq, pairWord_isEmpty_eq_false,
                take4W_encTok, SLLTok.tag, encTag4]
      | _ =>
          simp [toToks, decodeWordTokW, decodeWordToks, encTokList_cons_eq, pairWord_isEmpty_eq_false,
            take4W_encTok, SLLTok.tag, encTag4]
  | var _ | unitVal | letUnit _ _ | lam _ | app _ _ | pair _ _ | letPair _ _
  | inl _ | inr _ | caseSum _ _ _ _ | tApp _ | promote _ _ | letBang _ _ _ =>
      simp [toToks, decodeWordTokW, decodeWordToks, encTokList_cons_eq, pairWord_isEmpty_eq_false,
        take4W_encTok, SLLTok.tag, encTag4]

private def countBitStepW (target : Bool) (acc : SLLWord) : SLLWord :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc
  else pairWord rem.tail (if rem.headD false == target then true :: out else out)

private def countBitW (target : Bool) (w : SLLWord) : SLLWord :=
  sndWord (Nat.iterate (countBitStepW target) w.length (pairWord w []))

private theorem countBitW_eq (target : Bool) (w : SLLWord) : countBitW target w = encNat (w.count target) := by
  suffices ∀ (xs acc : SLLWord) (n : Nat), xs.length ≤ n →
      Nat.iterate (countBitStepW target) n (pairWord xs acc) = pairWord [] (encNat (xs.count target) ++ acc) by
    simpa [countBitW] using congrArg sndWord (this w [] w.length (Nat.le_refl _))
  intro xs; induction xs with
  | nil =>
      intro acc n _; induction n with
      | zero => simp [encNat]
      | succ n ih => rw [Function.iterate_succ_apply]; simpa [countBitStepW] using ih
  | cons b bs ih =>
      intro acc n hn; cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          simp only [countBitStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
          rw [ih _ n' (by simp at hn; omega)]
          by_cases h : b = target
          · subst h; simp [encNat, List.count_cons, List.replicate_succ', List.append_assoc]
          · have hb : (b == target) = false := beq_false_of_ne h; simp [hb, List.count_cons]

private theorem core_countBitW (target : Bool) : CorePolyTimeFn (countBitW target) := by
  have hrm := core_fst_of core_fst; have hout := core_snd_of core_fst
  have hst : CorePolyTimeFn (fun p => countBitStepW target (fstWord p)) :=
    (core_iteBool (core_isNil_of hrm) core_fst
      (core_pair (core_tailW_of hrm)
        (core_iteBool (core_eq (core_headD_bit hrm) (core_const [target]))
          (core_consBit_of hout true) hout))).of_eq fun p => by
            unfold countBitStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
            by_cases h1 : (fstWord (fstWord p)).isEmpty = true
            · simp [h1]
            · simp only [h1, ↓reduceIte]
              cases h2 : (fstWord (fstWord p)).headD false <;> cases target <;> simp [h2]
  exact core_snd_of (core_iter_env (step := fun a _ => countBitStepW target a) core_id
    (core_pair core_id (core_const [])) hst
    (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length ≤ u.length) 3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u acc ⟨rm, out, hacc, hle⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      unfold countBitStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
      cases rm with
      | nil => exact ⟨[], out, by simp, hle⟩
      | cons b bs =>
          refine ⟨bs, if b == target then true :: out else out, by simp, ?_⟩
          split_ifs <;> simp at hle ⊢ <;> omega))

private def wordChainStepW (acc c1 : SLLWord) : SLLWord :=
  let rem := fstWord acc; let i0 := fstWord (sndWord acc)
  let i1 := fstWord (sndWord (sndWord acc)); let revT := sndWord (sndWord (sndWord acc))
  if rem.isEmpty then acc
  else if rem.headD false then
    pairWord rem.tail (pairWord i0 (pairWord (true :: i1)
      (pairWord (encTag4 0 ++ i1) (pairWord (encTag4 4) revT))))
  else
    pairWord rem.tail (pairWord (true :: i0) (pairWord i1
      (pairWord (encTag4 0 ++ c1 ++ i0) (pairWord (encTag4 4) revT))))

private def wordChainLoopW (p : SLLWord) : SLLWord :=
  Nat.iterate (fun a => wordChainStepW a (sndWord p)) (fstWord p).length
    (pairWord (fstWord p) (pairWord [] (pairWord [] [])))

/-- Build the encoded preorder Polish token list for `.app P (promoteWordSLL d_in w)` directly
from the input binary word `w`. -/
def encInitTermW (P : SLLTerm) (d_in : Nat) (w : SLLWord) : SLLWord :=
  let c0 := countBitW false w; let c1 := countBitW true w
  let res := wordChainLoopW (pairWord w c1)
  let chain := revAppendW (sndWord (sndWord (sndWord res))) (pairWord (encTag4 0 ++ c1 ++ c0) [])
  let header :=
    pairWord (encTag4 10) (pairWord (encTag4 3) (pairWord (encTag4 3) (pairWord (encTag4 3)
      (pairWord (encTag4 13 ++ c0) (pairWord (encTag4 0 ++ [true, true])
        (pairWord (encTag4 13 ++ c1) (pairWord (encTag4 0 ++ c0 ++ [true]) chain)))))))
  let promPref := encTokList (List.replicate d_in (.promote 0))
  pairWord (encTag4 4) (appendListW (encTokList (toToks P)) (appendListW promPref header))

private theorem core_wordChainLoopW : CorePolyTimeFn wordChainLoopW := by
  have hacc := core_fst; have hc1 := core_snd
  have hrm := core_fst_of hacc; have hi0 := core_fst_of (core_snd_of hacc)
  have hi1 := core_fst_of (core_snd_of (core_snd_of hacc))
  have hrt := core_snd_of (core_snd_of (core_snd_of hacc))
  have hstep : CorePolyTimeFn (fun p => wordChainStepW (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hrm) hacc
      (core_iteBool (core_headD_bit hrm)
        (core_pair (core_tailW_of hrm) (core_pair hi0 (core_pair (core_consBit_of hi1 true)
          (core_pair (core_append (core_const (encTag4 0)) hi1) (core_pair (core_const (encTag4 4)) hrt)))))
        (core_pair (core_tailW_of hrm) (core_pair (core_consBit_of hi0 true) (core_pair hi1
          (core_pair (core_append (core_append (core_const (encTag4 0)) hc1) hi0)
            (core_pair (core_const (encTag4 4)) hrt))))))).of_eq fun _ => rfl
  exact core_iter_env (step := fun a u => wordChainStepW a (sndWord u)) core_fst
    (core_pair core_fst (core_pair (core_const []) (core_pair (core_const []) (core_const []))))
    ((core_comp hstep (core_pair core_fst (core_snd_of core_snd))).of_eq fun _ => by simp)
    (fun u acc => ∃ rm i0 i1 rt, acc = pairWord rm (pairWord i0 (pairWord i1 rt)) ∧
      rm.length + i0.length + i1.length = (fstWord u).length ∧
      rt.length ≤ (i0.length + i1.length) * (4 * u.length + 20))
    30 2
    (fun u => ⟨fstWord u, [], [], [], rfl, by simp, by simp⟩)
    (fun u acc ⟨rm, i0, i1, rt, hacc, hsum, hrt_le⟩ => by
      subst hacc
      have hfu := fstWord_length_le u; have hsu := sndWord_length_le u
      refine ⟨by rw [pairWord_length, pairWord_length, pairWord_length, Nat.pow_succ, Nat.pow_one]; nlinarith, ?_⟩
      unfold wordChainStepW
      cases rm with
      | nil => exact ⟨[], i0, i1, rt, by simp, hsum, hrt_le⟩
      | cons b bs =>
          cases b
          · refine ⟨bs, true :: i0, i1, pairWord (encTag4 0 ++ sndWord u ++ i0) (pairWord (encTag4 4) rt),
              by simp [List.append_assoc], by simp at hsum ⊢; omega, ?_⟩
            rw [pairWord_length, pairWord_length, List.length_append, List.length_append]
            have h0 : (encTag4 0).length = 4 := rfl; have h4 : (encTag4 4).length = 4 := rfl
            simp only [List.length_cons] at hsum ⊢; nlinarith
          · refine ⟨bs, i0, true :: i1, pairWord (encTag4 0 ++ i1) (pairWord (encTag4 4) rt),
              by simp, by simp at hsum ⊢; omega, ?_⟩
            rw [pairWord_length, pairWord_length, List.length_append]
            have h0 : (encTag4 0).length = 4 := rfl; have h4 : (encTag4 4).length = 4 := rfl
            simp only [List.length_cons] at hsum ⊢; nlinarith)

/-- `encInitTermW P d_in` is in `CorePolyTimeFn`. -/
theorem core_encInitTermW (P : SLLTerm) (d_in : Nat) : CorePolyTimeFn (encInitTermW P d_in) := by
  have hc0W := core_countBitW false; have hc1W := core_countBitW true
  have hres := core_comp core_wordChainLoopW (core_pair core_id hc1W)
  have hchain := core_revAppend (core_snd_of (core_snd_of (core_snd_of hres)))
    (core_pair (core_append (core_append (core_const (encTag4 0)) hc1W) hc0W) (core_const []))
  have hhdr := core_pair (core_const (encTag4 10)) (core_pair (core_const (encTag4 3))
    (core_pair (core_const (encTag4 3)) (core_pair (core_const (encTag4 3))
      (core_pair (core_append (core_const (encTag4 13)) hc0W)
        (core_pair (core_const (encTag4 0 ++ [true, true]))
          (core_pair (core_append (core_const (encTag4 13)) hc1W)
            (core_pair (core_append (core_append (core_const (encTag4 0)) hc0W) (core_const [true])) hchain)))))))
  exact (core_pair (core_const (encTag4 4))
    (core_appendList (core_const (encTokList (toToks P)))
      (core_appendList (core_const (encTokList (List.replicate d_in (.promote 0)))) hhdr))).of_eq fun _ => rfl

private theorem encInitTermW_enc (P : SLLTerm) (d_in : Nat) (w : SLLWord) :
    encInitTermW P d_in w = encTokList (toToks (.app P (promoteWordSLL d_in w))) := by
  have hchain : ∀ (c0 c1 : Nat) (xs : SLLWord) (i0 i1 n : Nat) (rt : List SLLTok), xs.length ≤ n →
      revAppendW (sndWord (sndWord (sndWord (Nat.iterate (fun a => wordChainStepW a (encNat c1)) n
        (pairWord xs (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt))))))))
        (encTokList [.var (c1 + c0)]) =
        encTokList (rt.reverse ++ toToks (buildWordChain c0 c1 xs i0 i1)) := by
    intro c0 c1 xs; induction xs with
    | nil =>
        intro i0 i1 n rt _
        have hstop : ∀ k, Nat.iterate (fun a => wordChainStepW a (encNat c1)) k
            (pairWord [] (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt)))) =
            pairWord [] (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt))) := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply]; simpa [wordChainStepW] using ih
        rw [hstop, sndWord_pairWord, sndWord_pairWord, sndWord_pairWord]
        simp only [encTokList, revAppendW_encWordList, List.map_append, List.map_reverse, buildWordChain, toToks]
    | cons b bs ih =>
        intro i0 i1 n rt hn; cases n with
        | zero => simp at hn
        | succ n' =>
            rw [Function.iterate_succ_apply]
            cases b with
            | false =>
                have hst : wordChainStepW
                    (pairWord (false :: bs) (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt)))) (encNat c1) =
                    pairWord bs (pairWord (encNat (i0 + 1)) (pairWord (encNat i1)
                      (encTokList (.var (c1 + i0) :: .app :: rt)))) := by
                  simp only [wordChainStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, encTokList_cons_eq,
                    encTok, SLLTok.tag, SLLTok.payload, encNat, List.replicate_succ, List.replicate_zero,
                    List.append_assoc, List.append_nil, ← List.replicate_add]
                rw [hst, ih (i0 + 1) i1 n' _ (by simp at hn; omega)]
                simp [buildWordChain, toToks, List.reverse_cons, List.append_assoc]
            | true =>
                have hst : wordChainStepW
                    (pairWord (true :: bs) (pairWord (encNat i0) (pairWord (encNat i1) (encTokList rt)))) (encNat c1) =
                    pairWord bs (pairWord (encNat i0) (pairWord (encNat (i1 + 1))
                      (encTokList (.var i1 :: .app :: rt)))) := by
                  simp only [wordChainStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, encTokList_cons_eq,
                    encTok, SLLTok.tag, SLLTok.payload, encNat, List.replicate_succ, List.replicate_zero,
                    List.append_assoc, List.append_nil]
                rw [hst, ih i0 (i1 + 1) n' _ (by simp at hn; omega)]
                simp [buildWordChain, toToks, List.reverse_cons, List.append_assoc]
  have hprom : ∀ j, toToks (promoteWordSLL j w) = List.replicate j (.promote 0) ++ toToks (churchWordRaw w) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => simp [promoteWordSLL, toToks, toToksList, List.replicate_succ, ih]
  unfold encInitTermW wordChainLoopW
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [countBitW_eq false w, countBitW_eq true w]
  have hch := hchain (w.count false) (w.count true) w 0 0 w.length [] (Nat.le_refl _)
  simp only [List.reverse_nil, List.nil_append] at hch
  have hvar : pairWord (encTag4 0 ++ encNat (w.count true) ++ encNat (w.count false)) [] =
      encTokList [.var (w.count true + w.count false)] := by
    simp [encTokList, encWordList, encTok, SLLTok.tag, SLLTok.payload, encNat, List.append_assoc, ← List.replicate_add]
  have h0 : pairWord [] (pairWord [] []) = pairWord (encNat 0) (pairWord (encNat 0) (encTokList [])) := rfl
  rw [hvar, h0, hch]
  have hhdr : pairWord (encTag4 10) (pairWord (encTag4 3) (pairWord (encTag4 3) (pairWord (encTag4 3)
      (pairWord (encTag4 13 ++ encNat (w.count false)) (pairWord (encTag4 0 ++ [true, true])
        (pairWord (encTag4 13 ++ encNat (w.count true))
          (pairWord (encTag4 0 ++ encNat (w.count false) ++ [true])
            (encTokList (toToks (buildWordChain (w.count false) (w.count true) w 0 0)))))))))) =
      encTokList (toToks (churchWordRaw w)) := by
    simp only [churchWordRaw, toToks, List.cons_append, List.nil_append, encTokList_cons_eq, encTok,
      SLLTok.tag, SLLTok.payload, encNat, List.replicate_succ', List.replicate_zero, List.append_assoc,
      List.append_nil]
  rw [hhdr, encTokList_append_eq, ← hprom d_in, encTokList_append_eq]; rfl

private def rawIter (t : SLLTerm) : Nat → SLLTerm
  | 0 => t
  | n + 1 => match rawNextStep t with | some t' => rawIter t' n | none => t

private theorem stepRawTokW_iter_enc :
    ∀ (n : Nat) (t : SLLTerm),
      Nat.iterate stepRawTokW n (encTokList (toToks t)) = encTokList (toToks (rawIter t n))
  | 0, _ => rfl
  | n + 1, t => by
      rw [Function.iterate_succ_apply, stepRawTokW_enc, stepRawToks_toToks, rawIter]
      cases h : rawNextStep t with
      | some t' => exact stepRawTokW_iter_enc n t'
      | none =>
          have hfix : ∀ k, Nat.iterate stepRawTokW k (encTokList (toToks t)) = encTokList (toToks t) := by
            intro k; induction k with
            | zero => rfl
            | succ k ih => rw [Function.iterate_succ_apply, stepRawTokW_enc, stepRawToks_toToks, h]; exact ih
          exact hfix n

private theorem rawIter_terminates :
    ∀ (k : Nat) (t : SLLTerm) {A : SLLTy}, HasType [] t A → sllPotential t ≤ k →
      ∃ m, SLLSteps t m (rawIter t k) ∧ rawNextStep (rawIter t k) = none
  | 0, t, _, hht, hpot => by
      cases h : rawNextStep t with
      | none => exact ⟨0, .refl t, h⟩
      | some t' => have hlt := sllStep_potential_lt (rawNextStep_sound.1 t hht h); omega
  | k + 1, t, A, hht, hpot => by
      rw [rawIter]
      cases h : rawNextStep t with
      | none => exact ⟨0, .refl t, h⟩
      | some t' =>
          have hst : SLLStep t t' := rawNextStep_sound.1 t hht h
          have hht' : HasType [] t' A := sllStep_preserves_typing.1 hst hht
          have hlt := sllStep_potential_lt hst
          obtain ⟨m, hsm, hnf⟩ := rawIter_terminates k t' hht' (by omega)
          exact ⟨m + 1, .step hst hsm, hnf⟩

/-- **Theorem 3 (Soundness: `SLL2 → FP` — Lafont 2004 Theorem 1 + Polynomial Evaluation).**
Every function `F : SLLWord → SLLWord` computable by a closed `SLL2` proof term
`P : !^{d_in} WordSLL ⊸ WordSLLAt d_out` is computable in deterministic polynomial time by a
physical `BinaryMachine` (`BMPolyTimeFn F`). -/
theorem inSLLComputable_to_bmPolyTimeFn (F : SLLWord → SLLWord) (hF : InSLLComputable F) :
    BMPolyTimeFn F := by
  rcases hF with ⟨d_in, d_out, P, hP_ty, hP_eval⟩
  let D := Nat.max (boxDepth P) (d_in + 1)
  obtain ⟨C_pot, hC_pot⟩ := sllPotential_promoted_poly P d_in
  let Bfn : SLLWord → SLLWord := fun w => List.replicate ((C_pot + 1) * (w.length + 1) ^ (3 * D)) true
  have hB : CorePolyTimeFn Bfn := core_polyBudget (C_pot + 1) (3 * D)
  let C_ts := 3 * C_pot + 1
  let C_sz := C_ts * (9 + 2 * C_ts * (maxRank P + 3))
  have hpot_steps : ∀ {t t' : SLLTerm} {n : Nat}, SLLSteps t n t' → sllPotential t' ≤ sllPotential t := by
    intro t t' n hs; induction hs with
    | refl => exact Nat.le_refl _
    | step h _ ih => exact Nat.le_trans ih (Nat.le_of_lt (sllStep_potential_lt h))
  have hht0 : ∀ w : SLLWord, HasType [] (.app P (promoteWordSLL d_in w)) (WordSLLAt d_out) := fun w =>
    HasType.lolliE .nil hP_ty (promoteWordSLL_hasType d_in w)
  have heval : CorePolyTimeFn (fun w =>
      Nat.iterate (fun a => stepRawTokW a) (Bfn w).length (encInitTermW P d_in w)) :=
    core_iter_env (step := fun a _ => stepRawTokW a) hB (core_encInitTermW P d_in)
      (core_comp core_stepRawTokW core_fst)
      (fun w acc => ∃ (t : SLLTerm) (n : Nat), SLLSteps (.app P (promoteWordSLL d_in w)) n t ∧
        acc = encTokList (toToks t))
      C_sz (6 * D + 1)
      (fun w => ⟨.app P (promoteWordSLL d_in w), 0, .refl _, encInitTermW_enc P d_in w⟩)
      (fun w acc ⟨t, n, hs, hacc⟩ => by
        subst hacc
        have hht : HasType [] t (WordSLLAt d_out) := sllSteps_preserves_typing hs (hht0 w)
        have hcl : closedAt 0 t = true := (hasType_occCount_and_closed.1 hht).2
        have hts_le_wt : termSize t ≤ 3 * lafontWeight t + 1 := (termSize_le_lafontWeightAt (maxRank t)).1 t
        have hwt_le_pot : lafontWeight t ≤ sllPotential t := by
          unfold sllPotential
          exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
        let n1 := w.length + 1
        have hn1 : 1 ≤ n1 := Nat.succ_pos _
        have h1_3d : 1 ≤ n1 ^ (3 * D) := Nat.one_le_pow _ _ hn1
        have hpot_le : sllPotential t ≤ C_pot * n1 ^ (3 * D) :=
          Nat.le_trans (hpot_steps hs) (hC_pot w)
        have hts_le : termSize t ≤ C_ts * n1 ^ (3 * D) := by
          dsimp only [C_ts]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
        have hrk_prom : maxRank (promoteWordSLL d_in w) ≤ w.length := by
          have h : ∀ j, maxRank (promoteWordSLL j w) = maxRank (churchWordRaw w) := by
            intro j; induction j with
            | zero => rfl
            | succ j ih => simp [promoteWordSLL, maxRank, maxRankList, ih]
          rw [h d_in]; exact (churchWordRaw_metrics w 0).2.1
        have hrk_le : maxRank t + 2 ≤ (maxRank P + 3) * n1 := by
          have h1 := sllSteps_maxRank_le hs
          have h2 : maxRank (.app P (promoteWordSLL d_in w)) ≤ maxRank P + w.length := by
            simp only [maxRank]
            exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans hrk_prom (Nat.le_add_left _ _)⟩
          have h3 : w.length ≤ (maxRank P + 3) * w.length :=
            Nat.le_mul_of_pos_left w.length (Nat.succ_pos _)
          dsimp only [n1]; rw [Nat.mul_add, Nat.mul_one]; omega
        have hmn_le : maxNat t ≤ C_ts * (maxRank P + 3) * n1 ^ (3 * D + 1) := by
          have h1 := maxNat_le_of_closed hcl
          have h2 := Nat.mul_le_mul hts_le hrk_le
          have h3 : C_ts * n1 ^ (3 * D) * ((maxRank P + 3) * n1) =
              C_ts * (maxRank P + 3) * n1 ^ (3 * D + 1) := by
            rw [Nat.pow_succ]; ring
          omega
        have hlen_le : (encTokList (toToks t)).length ≤ C_sz * n1 ^ (6 * D + 1) := by
          have h1 := encTokList_toToks_length_le t
          have h1p : 1 ≤ n1 ^ (3 * D + 1) := Nat.one_le_pow _ _ hn1
          have h2 : 9 + 2 * maxNat t ≤ (9 + 2 * C_ts * (maxRank P + 3)) * n1 ^ (3 * D + 1) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; nlinarith
          have h3 := Nat.mul_le_mul hts_le h2
          have h4 : C_ts * n1 ^ (3 * D) * ((9 + 2 * C_ts * (maxRank P + 3)) * n1 ^ (3 * D + 1)) =
              C_sz * n1 ^ (6 * D + 1) := by
            dsimp only [C_sz]
            rw [show 6 * D + 1 = 3 * D + (3 * D + 1) by omega, Nat.pow_add]; ring
          omega
        refine ⟨hlen_le, ?_⟩
        rw [stepRawTokW_enc, stepRawToks_toToks]
        cases hstep : rawNextStep t with
        | some t' =>
            exact ⟨t', n + 1, sllSteps_trans hs (.step (rawNextStep_sound.1 t hht hstep) (.refl t')), rfl⟩
        | none => exact ⟨t, n, hs, rfl⟩)
  have hcoreF : CorePolyTimeFn F := by
    refine (core_comp core_decodeWordTokW heval).of_eq fun w => ?_
    simp only [Bfn, List.length_replicate, encInitTermW_enc, stepRawTokW_iter_enc, decodeWordTokW_enc]
    have hpotB : sllPotential (.app P (promoteWordSLL d_in w)) ≤ (C_pot + 1) * (w.length + 1) ^ (3 * D) :=
      Nat.le_trans (hC_pot w) (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨m, hsm, hnone⟩ := rawIter_terminates _ (.app P (promoteWordSLL d_in w)) (hht0 w) hpotB
    have hnf : IsNormal (rawIter (.app P (promoteWordSLL d_in w)) ((C_pot + 1) * (w.length + 1) ^ (3 * D))) :=
      fun t' hst => rawNextStep_none_isNormal.1 _ t' hst hnone
    rw [← sllNormalize_eq_of_steps (hht0 w) hsm hnf]
    exact hP_eval w
  exact (corePolyTimeFn_iff_bmPolyTimeFn F).mp hcoreF

end PNP.SoftLinearLogic
