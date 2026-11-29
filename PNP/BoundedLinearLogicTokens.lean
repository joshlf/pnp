/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedLinearLogicCore
import PNP.SoftLinearLogicSound

/-!
# Bounded Linear Logic Polish-Token Single-Step Reducer (`PNP.BoundedLinearLogicTokens`)

This module realizes one step of the deterministic `BLL2` cut-elimination strategy as a
polynomial-time function on binary words. Proof terms are serialized as preorder Polish token
streams (`toToks`, from `PNP.SoftLinearLogicTokens`) and encoded as binary words (`encTokList`,
from `PNP.SoftLinearLogicSound`).

## Main Components

1. **Combined Strategy (`bllRawNextStep`):**
   The unchecked single-step reducer that first looks for the leftmost-outermost structural
   redex (`bllStructNext`: contraction, digging, or head merging) and otherwise falls back to the
   leftmost-outermost soft redex (`rawNextStep`).
2. **Flat Subtree Splitting (`splitFlatW`):**
   Splitting a fixed number of consecutive serialized subtrees off a token stream as one flat
   token stream, obtained from the published single-subtree splitter by prepending a synthetic
   box header.
3. **Structural Root Contraction (`structHeadTokW`):**
   A `CorePolyTimeFn` word function that recognizes the adjacent-token pattern of the four
   structural root redexes at the head of a token stream and contracts it, with the exact
   simulation theorem `structHeadTokW_enc` against `bllStructContract?`.
4. **Leftmost-Outermost Scan (`structScanStepW`):**
   A word-level scan that contracts the first structural redex in preorder position, with the
   exact simulation theorem `structScanStepW_toToks_all` against `bllStructNext`.
5. **Single-Step Reducer (`bllStepTokW`):**
   The combined word-level step, with `core_bllStepTokW : CorePolyTimeFn bllStepTokW` and the
   exact simulation theorem `bllStepTokW_enc` against `bllRawNextStep`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic
open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Combined Structural-Then-Soft Reduction Strategy -/

/-- Unchecked deterministic single-step reducer for `BLL2` proof terms: contract the
leftmost-outermost structural redex if one exists, and otherwise the leftmost-outermost soft
redex. -/
def bllRawNextStep (t : BLLTerm) : Option BLLTerm :=
  match bllStructNext t with
  | some t' => some t'
  | none => rawNextStep t

/-! ## Section 2: Token-Level Serialization Lemmas -/

/-- Serialization of a list of proof terms distributes over list concatenation. -/
theorem toToksList_append (as bs : List SLLTerm) :
    toToksList (as ++ bs) = toToksList as ++ toToksList bs := by
  induction as with
  | nil =>
      rfl
  | cons a as ih =>
      simp only [List.cons_append, toToksList, ih, List.append_assoc]

/-- The head-merging substitution `mergeSubstMap k w` is the instance of the generalized
token-level parallel substitution with the single value `w` and outward shift `k`. -/
theorem substGenToks_mergeSubstMap (k : Nat) (w v : SLLTerm) :
    substGenToks [toToks w] 1 k false (toToks v) = toToks (subst (mergeSubstMap k w) v) := by
  have h := substGenToks_toToks [w] k false v
  simp only [List.map_cons, List.map_nil, List.length_singleton] at h
  rw [h]
  congr 1
  refine subst_congr.1 v _ _ fun x => ?_
  cases x with
  | zero =>
      simp [mergeSubstMap]
  | succ n =>
      simp [mergeSubstMap, Nat.add_comm]

/-- A box header of arity `bs.length + 1` followed by a unit token and the serializations of
`bs` is itself the serialization of a single proof term. -/
theorem exists_term_promote_unit (bs : List SLLTerm) :
    ∃ t : SLLTerm, toToks t = .promote bs.length :: .unitVal :: toToksList bs := by
  rcases List.eq_nil_or_concat bs with rfl | ⟨init, last, rfl⟩
  · exact ⟨.promote [] .unitVal, rfl⟩
  · refine ⟨.promote (.unitVal :: init) last, ?_⟩
    simp [toToks, toToksList, toToksList_append]

/-! ## Section 3: Word-Level Encoding Lemmas and Flat Subtree Splitting -/

/-- The encoding of a token stream with an explicit head token is a word pair. -/
theorem encTokList_cons (tok : SLLTok) (ts : List SLLTok) :
    encTokList (tok :: ts) = pairWord (encTok tok) (encTokList ts) :=
  rfl

/-- Word-level list concatenation realizes concatenation of encoded token streams. -/
theorem appendListW_encTokList (a b : List SLLTok) :
    appendListW (encTokList a) (encTokList b) = encTokList (a ++ b) := by
  simp only [encTokList, appendListW_encWordList, List.map_append]

/-- Concatenating unary payloads adds them. -/
theorem encNat_append (a b : Nat) : encNat a ++ encNat b = encNat (a + b) := by
  simp only [encNat, List.replicate_append_replicate]

/-- The encoding of a non-empty token stream is a non-empty word. -/
theorem encTokList_cons_isEmpty (tok : SLLTok) (ts : List SLLTok) :
    (encTokList (tok :: ts)).isEmpty = false :=
  pairWord_isEmpty_eq_false _ _

/-- Word-level flat split of `k.length` consecutive serialized subtrees off the token stream
`rem`. Returns `pairWord front rest`, where `front` is the concatenated token stream of the split
subtrees. The split reuses `splitSubtreeW` on `rem` extended by a synthetic box header of arity
`k.length + 1` and a unit token. -/
def splitFlatW (k rem : Word) : Word :=
  let sp := splitSubtreeW (pairWord (encTag4 12 ++ k) (pairWord (encTag4 1) rem))
  pairWord (sndWord (sndWord (fstWord sp))) (sndWord sp)

/-- `splitFlatW` is in `CorePolyTimeFn`. -/
theorem core_splitFlatW {fk frem : Word → Word}
    (hk : CorePolyTimeFn fk) (hrem : CorePolyTimeFn frem) :
    CorePolyTimeFn (fun x => splitFlatW (fk x) (frem x)) := by
  have hsp := core_splitSubtree
    (core_pair (core_append (core_const (encTag4 12)) hk) (core_pair (core_const (encTag4 1)) hrem))
  exact (core_pair (core_snd_of (core_snd_of (core_fst_of hsp))) (core_snd_of hsp)).of_eq
    fun _ => rfl

/-- `splitFlatW` splits the serializations of a list of proof terms off a token stream. -/
theorem splitFlatW_enc (bs : List SLLTerm) (suf : List SLLTok) :
    splitFlatW (encNat bs.length) (encTokList (toToksList bs ++ suf)) =
      pairWord (encTokList (toToksList bs)) (encTokList suf) := by
  obtain ⟨t, ht⟩ := exists_term_promote_unit bs
  have hin : pairWord (encTag4 12 ++ encNat bs.length)
      (pairWord (encTag4 1) (encTokList (toToksList bs ++ suf))) =
        encTokList (toToks t ++ suf) := by
    rw [ht]
    rfl
  unfold splitFlatW
  rw [hin, splitSubtreeW_enc, ht]
  simp only [fstWord_pairWord, sndWord_pairWord, encTokList_cons]

/-! ## Section 4: Structural Root Contraction on Encoded Token Streams -/

/-- Word-level contraction of a closed-box structural redex. On the encoding of
`tApp :: inl :: promote 0 :: v ++ rest` (digging) it returns the encoding of
`promote 0 :: promote 0 :: v ++ rest`, and on the encoding of
`tApp :: inr :: promote 0 :: v ++ rest` (contraction) it returns the encoding of
`pair :: promote 0 :: v ++ promote 0 :: v ++ rest`. -/
def structClosedW (rem : Word) : Word :=
  let tok1 := fstWord (sndWord rem)
  let box := sndWord (sndWord rem)
  if take4W tok1 == encTag4 7 then pairWord (fstWord box) box
  else
    let sp := splitSubtreeW box
    pairWord (encTag4 5) (appendListW (fstWord sp) (appendListW (fstWord sp) (sndWord sp)))

/-- `structClosedW` is in `CorePolyTimeFn`. -/
theorem core_structClosedW : CorePolyTimeFn structClosedW := by
  have ht1 := core_fst_of core_snd
  have hbox := core_snd_of core_snd
  have hsp := core_splitSubtree hbox
  exact (core_iteBool (core_tagEq ht1 7)
    (core_pair (core_fst_of hbox) hbox)
    (core_pair (core_const (encTag4 5))
      (core_appendList (core_fst_of hsp)
        (core_appendList (core_fst_of hsp) (core_snd_of hsp))))).of_eq fun _ => rfl

/-- `structClosedW` realizes closed-box digging. -/
theorem structClosedW_enc_dig (v : SLLTerm) (suf : List SLLTok) :
    structClosedW (encTokList (.tApp :: .inl :: (toToks (.promote [] v) ++ suf))) =
      encTokList (toToks (.promote [] (.promote [] v)) ++ suf) := by
  have htag : (take4W (encTok .inl) == encTag4 7) = true := rfl
  simp only [structClosedW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, htag, ↓reduceIte]
  rfl

/-- `structClosedW` realizes closed-box contraction. -/
theorem structClosedW_enc_contr (v : SLLTerm) (suf : List SLLTok) :
    structClosedW (encTokList (.tApp :: .inr :: (toToks (.promote [] v) ++ suf))) =
      encTokList (toToks (.pair (.promote [] v) (.promote [] v)) ++ suf) := by
  have htag : (take4W (encTok .inr) == encTag4 7) = false := rfl
  have hout : toToks (.pair (.promote [] v) (.promote [] v)) ++ suf =
      .pair :: (toToks (.promote [] v) ++ (toToks (.promote [] v) ++ suf)) := by
    simp only [toToks, List.cons_append, List.append_assoc]
  simp only [structClosedW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, htag,
    Bool.false_eq_true, ↓reduceIte, splitSubtreeW_enc, appendListW_encTokList]
  rw [hout]
  rfl

/-- Word-level head merging on the encoding of
`tok₀ :: tok₁ :: promote (m + 1) :: promote k :: bs ++ w ++ rest ++ v ++ suf`, where `bs` and
`rest` are `k` and `m` serialized subtrees. Returns the encoding of
`tok₀ :: tok₁ :: promote (k + m) :: bs ++ rest ++ v[w / 0] ++ suf`. -/
def structMergeW (rem : Word) : Word :=
  let tok0 := fstWord rem
  let rest0 := sndWord rem
  let tok1 := fstWord rest0
  let rest1 := sndWord rest0
  let tok2 := fstWord rest1
  let rest2 := sndWord rest1
  let tok3 := fstWord rest2
  let rest3 := sndWord rest2
  let kW := drop4W tok3
  let mW := (drop4W tok2).tail
  let spA := splitFlatW kW rest3
  let spW := splitSubtreeW (sndWord spA)
  let spB := splitFlatW mW (sndWord spW)
  let spV := splitSubtreeW (sndWord spB)
  let body := substGenTokW (pairWord (fstWord spW) []) [true] kW [false] (fstWord spV)
  pairWord tok0 (pairWord tok1 (pairWord (encTag4 12 ++ (kW ++ mW))
    (appendListW (fstWord spA) (appendListW (fstWord spB) (appendListW body (sndWord spV))))))

/-- `structMergeW` is in `CorePolyTimeFn`. -/
theorem core_structMergeW : CorePolyTimeFn structMergeW := by
  have ht0 := core_fst
  have hr0 := core_snd
  have ht1 := core_fst_of hr0
  have hr1 := core_snd_of hr0
  have ht2 := core_fst_of hr1
  have hr2 := core_snd_of hr1
  have ht3 := core_fst_of hr2
  have hr3 := core_snd_of hr2
  have hk := core_drop4_of ht3
  have hm := core_tailW_of (core_drop4_of ht2)
  have hspA := core_splitFlatW hk hr3
  have hspW := core_splitSubtree (core_snd_of hspA)
  have hspB := core_splitFlatW hm (core_snd_of hspW)
  have hspV := core_splitSubtree (core_snd_of hspB)
  have hbody := core_substGenTokW (core_pair (core_fst_of hspW) (core_const []))
    (core_const [true]) hk (core_const [false]) (core_fst_of hspV)
  exact (core_pair ht0 (core_pair ht1
    (core_pair (core_append (core_const (encTag4 12)) (core_append hk hm))
      (core_appendList (core_fst_of hspA)
        (core_appendList (core_fst_of hspB)
          (core_appendList hbody (core_snd_of hspV))))))).of_eq fun _ => rfl

/-- Word-level realization of the head-merging substitution `v[w / 0]`. -/
theorem substGenTokW_mergeSubstMap (k : Nat) (w v : SLLTerm) :
    substGenTokW (pairWord (encTokList (toToks w)) []) [true] (encNat k) [false]
        (encTokList (toToks v)) =
      encTokList (toToks (subst (mergeSubstMap k w) v)) := by
  rw [← substGenToks_mergeSubstMap]
  exact substGenTokW_enc [w] k false v

/-- `structMergeW` realizes head merging on encoded token streams. -/
theorem structMergeW_enc (tok1 : SLLTok) (bs rest : List SLLTerm) (w v : SLLTerm)
    (suf : List SLLTok) :
    structMergeW (encTokList (.tApp :: tok1 :: .promote (rest.length + 1) :: .promote bs.length ::
        (toToksList bs ++ (toToks w ++ (toToksList rest ++ (toToks v ++ suf)))))) =
      encTokList (.tApp :: tok1 :: .promote (bs.length + rest.length) ::
        (toToksList bs ++ (toToksList rest ++
          (toToks (subst (mergeSubstMap bs.length w) v) ++ suf)))) := by
  have hm : (encNat (rest.length + 1)).tail = encNat rest.length := rfl
  simp only [structMergeW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, drop4W_encTok,
    SLLTok.payload, hm, splitFlatW_enc, splitSubtreeW_enc, substGenTokW_mergeSubstMap,
    appendListW_encTokList, encNat_append]
  rfl

/-- Word-level structural root contraction. Returns `pairWord [true] out` when the leading
tokens of `rem` form one of the four structural root redexes (`tApp`, then `inl` or `inr`, then a
box header that is either closed or followed by a box header), and `pairWord [false] []`
otherwise. -/
def structHeadTokW (rem : Word) : Word :=
  let tok0 := fstWord rem
  let rest0 := sndWord rem
  let tok1 := fstWord rest0
  let rest1 := sndWord rest0
  let tok2 := fstWord rest1
  let tok3 := fstWord (sndWord rest1)
  if take4W tok0 == encTag4 11 &&
      ((take4W tok1 == encTag4 7 || take4W tok1 == encTag4 8) && take4W tok2 == encTag4 12) then
    if (drop4W tok2).isEmpty then pairWord [true] (structClosedW rem)
    else if take4W tok3 == encTag4 12 then pairWord [true] (structMergeW rem)
    else pairWord [false] []
  else pairWord [false] []

/-- `structHeadTokW` is in `CorePolyTimeFn`. -/
theorem core_structHeadTokW : CorePolyTimeFn structHeadTokW := by
  have ht0 := core_fst
  have hr0 := core_snd
  have ht1 := core_fst_of hr0
  have hr1 := core_snd_of hr0
  have ht2 := core_fst_of hr1
  have ht3 := core_fst_of (core_snd_of hr1)
  have hno := core_const (pairWord [false] [])
  have hguard := core_andBool (core_tagEq ht0 11)
    (core_andBool (core_orBool (core_tagEq ht1 7) (core_tagEq ht1 8)) (core_tagEq ht2 12))
  exact (core_iteBool hguard
    (core_iteBool (core_isNil_of (core_drop4_of ht2))
      (core_pair (core_const [true]) core_structClosedW)
      (core_iteBool (core_tagEq ht3 12)
        (core_pair (core_const [true]) core_structMergeW)
        hno))
    hno).of_eq fun _ => rfl

/-- A token whose tag differs from `k` fails the word-level tag test for each of the four tags
`k ∈ {7, 8, 11, 12}` inspected by `structHeadTokW`. -/
theorem take4W_encTok_beq_false (tok : SLLTok) (k : Nat)
    (hk : k = 7 ∨ k = 8 ∨ k = 11 ∨ k = 12) (h : tok.tag ≠ k) :
    (take4W (encTok tok) == encTag4 k) = false := by
  rw [take4W_encTok]
  rcases hk with rfl | rfl | rfl | rfl <;> cases tok <;> simp_all [SLLTok.tag, encTag4]

/-- `structHeadTokW` rejects every token stream whose head token is not `tApp`. -/
theorem structHeadTokW_none_head (tok : SLLTok) (rest : List SLLTok) (h : tok.tag ≠ 11) :
    structHeadTokW (encTokList (tok :: rest)) = pairWord [false] [] := by
  have htag := take4W_encTok_beq_false tok 11 (by simp) h
  simp only [structHeadTokW, encTokList_cons, fstWord_pairWord, htag, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- `structHeadTokW` rejects `tApp :: tok₁ :: rest` when `tok₁` is neither `inl` nor `inr`. -/
theorem structHeadTokW_none_sum (tok1 : SLLTok) (rest : List SLLTok)
    (h7 : tok1.tag ≠ 7) (h8 : tok1.tag ≠ 8) :
    structHeadTokW (encTokList (.tApp :: tok1 :: rest)) = pairWord [false] [] := by
  have htag7 := take4W_encTok_beq_false tok1 7 (by simp) h7
  have htag8 := take4W_encTok_beq_false tok1 8 (by simp) h8
  simp only [structHeadTokW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, htag7, htag8,
    Bool.or_self, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `structHeadTokW` rejects `tApp :: tok₁ :: tok₂ :: rest` when `tok₂` is not a box header. -/
theorem structHeadTokW_none_box (tok1 tok2 : SLLTok) (rest : List SLLTok) (h : tok2.tag ≠ 12) :
    structHeadTokW (encTokList (.tApp :: tok1 :: tok2 :: rest)) = pairWord [false] [] := by
  have htag := take4W_encTok_beq_false tok2 12 (by simp) h
  simp only [structHeadTokW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, htag,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `structHeadTokW` rejects `tApp :: tok₁ :: promote (m + 1) :: tok₃ :: rest` when the first
box argument does not start with a box header. -/
theorem structHeadTokW_none_arg (tok1 : SLLTok) (m : Nat) (tok3 : SLLTok) (rest : List SLLTok)
    (h : tok3.tag ≠ 12) :
    structHeadTokW (encTokList (.tApp :: tok1 :: .promote (m + 1) :: tok3 :: rest)) =
      pairWord [false] [] := by
  have htag := take4W_encTok_beq_false tok3 12 (by simp) h
  have hne : (encNat (m + 1)).isEmpty = false := rfl
  simp only [structHeadTokW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, drop4W_encTok,
    SLLTok.payload, hne, htag, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- The three-token guard of `structHeadTokW` succeeds on `tApp :: (inl | inr) :: promote m`. -/
theorem structHeadTokW_guard (tok1 : SLLTok) (h1 : tok1 = .inl ∨ tok1 = .inr) (m : Nat) :
    (take4W (encTok .tApp) == encTag4 11 &&
      ((take4W (encTok tok1) == encTag4 7 || take4W (encTok tok1) == encTag4 8) &&
        take4W (encTok (.promote m)) == encTag4 12)) = true := by
  rcases h1 with rfl | rfl <;> rfl

/-- `structHeadTokW` contracts a closed-box structural redex through `structClosedW`. -/
theorem structHeadTokW_closed (tok1 : SLLTok) (h1 : tok1 = .inl ∨ tok1 = .inr)
    (rest : List SLLTok) :
    structHeadTokW (encTokList (.tApp :: tok1 :: .promote 0 :: rest)) =
      pairWord [true] (structClosedW (encTokList (.tApp :: tok1 :: .promote 0 :: rest))) := by
  have hg := structHeadTokW_guard tok1 h1 0
  have he : (encNat 0).isEmpty = true := rfl
  simp only [structHeadTokW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, hg,
    drop4W_encTok, SLLTok.payload, he, ↓reduceIte]

/-- `structHeadTokW` contracts a head-merging structural redex through `structMergeW`. -/
theorem structHeadTokW_merge (tok1 : SLLTok) (h1 : tok1 = .inl ∨ tok1 = .inr) (m k : Nat)
    (rest : List SLLTok) :
    structHeadTokW (encTokList (.tApp :: tok1 :: .promote (m + 1) :: .promote k :: rest)) =
      pairWord [true]
        (structMergeW (encTokList (.tApp :: tok1 :: .promote (m + 1) :: .promote k :: rest))) := by
  have hg := structHeadTokW_guard tok1 h1 (m + 1)
  have hne : (encNat (m + 1)).isEmpty = false := rfl
  have htag : (take4W (encTok (.promote k)) == encTag4 12) = true := rfl
  simp only [structHeadTokW, encTokList_cons, fstWord_pairWord, sndWord_pairWord, hg,
    drop4W_encTok, SLLTok.payload, hne, htag, Bool.false_eq_true, ↓reduceIte]

/-- Exact behavior of `structHeadTokW` on `tApp :: (inl | inr) :: toToks z ++ suf`, by the shape
of the injected proof term `z`. -/
theorem structHeadTokW_enc_sum (tok1 : SLLTok) (h1 : tok1 = .inl ∨ tok1 = .inr) (z : SLLTerm)
    (suf : List SLLTok) :
    structHeadTokW (encTokList (.tApp :: tok1 :: (toToks z ++ suf))) =
      match z with
      | .promote [] v =>
          pairWord [true]
            (structClosedW (encTokList (.tApp :: tok1 :: (toToks (.promote [] v) ++ suf))))
      | .promote (.promote bs w :: rest) v =>
          pairWord [true]
            (encTokList (.tApp :: tok1 :: (toToks (mergeHead bs w rest v) ++ suf)))
      | _ => pairWord [false] [] := by
  cases z with
  | promote args v =>
      cases args with
      | nil =>
          exact structHeadTokW_closed tok1 h1 (toToks v ++ suf)
      | cons a rest =>
          cases a with
          | promote bs w =>
              have hin : SLLTok.tApp :: tok1 ::
                  (toToks (.promote (.promote bs w :: rest) v) ++ suf) =
                  .tApp :: tok1 :: .promote (rest.length + 1) :: .promote bs.length ::
                    (toToksList bs ++ (toToks w ++ (toToksList rest ++ (toToks v ++ suf)))) := by
                simp only [toToks, toToksList, List.length_cons, List.cons_append,
                  List.append_assoc]
              have hout : SLLTok.tApp :: tok1 :: (toToks (mergeHead bs w rest v) ++ suf) =
                  .tApp :: tok1 :: .promote (bs.length + rest.length) ::
                    (toToksList bs ++ (toToksList rest ++
                      (toToks (subst (mergeSubstMap bs.length w) v) ++ suf))) := by
                simp only [mergeHead, toToks, toToksList_append, List.length_append,
                  List.cons_append, List.append_assoc]
              show structHeadTokW _ = pairWord [true] (encTokList _)
              rw [hin, hout, structHeadTokW_merge tok1 h1, structMergeW_enc]
          | _ =>
              simp only [toToks, toToksList, List.length_cons, List.cons_append,
                List.nil_append, List.append_assoc]
              exact structHeadTokW_none_arg tok1 _ _ _ (by simp [SLLTok.tag])
  | _ =>
      simp only [toToks, List.cons_append, List.nil_append, List.append_assoc]
      exact structHeadTokW_none_box tok1 _ _ (by simp [SLLTok.tag])

/-- `structHeadTokW` realizes the unchecked structural root contraction `bllStructContract?` on
encoded serialized proof terms followed by an arbitrary token suffix. -/
theorem structHeadTokW_enc (t : SLLTerm) (suf : List SLLTok) :
    structHeadTokW (encTokList (toToks t ++ suf)) =
      match bllStructContract? t with
      | some t' => pairWord [true] (encTokList (toToks t' ++ suf))
      | none => pairWord [false] [] := by
  cases t with
  | tApp u =>
      cases u with
      | inl z =>
          have h := structHeadTokW_enc_sum .inl (Or.inl rfl) z suf
          have hdig := structClosedW_enc_dig
          show structHeadTokW (encTokList (.tApp :: .inl :: (toToks z ++ suf))) = _
          rw [h]
          cases z with
          | promote args v =>
              cases args with
              | nil =>
                  show pairWord [true] (structClosedW _) = pairWord [true] _
                  rw [hdig]
              | cons a rest =>
                  cases a <;> rfl
          | _ =>
              rfl
      | inr z =>
          have h := structHeadTokW_enc_sum .inr (Or.inr rfl) z suf
          have hcontr := structClosedW_enc_contr
          show structHeadTokW (encTokList (.tApp :: .inr :: (toToks z ++ suf))) = _
          rw [h]
          cases z with
          | promote args v =>
              cases args with
              | nil =>
                  show pairWord [true] (structClosedW _) = pairWord [true] _
                  rw [hcontr]
              | cons a rest =>
                  cases a <;> rfl
          | _ =>
              rfl
      | _ =>
          simp only [toToks, List.cons_append, List.nil_append, List.append_assoc]
          rw [structHeadTokW_none_sum _ _ (by simp [SLLTok.tag]) (by simp [SLLTok.tag])]
          rfl
  | _ =>
      simp only [toToks, List.cons_append, List.nil_append, List.append_assoc]
      rw [structHeadTokW_none_head _ _ (by simp [SLLTok.tag])]
      rfl

/-! ## Section 5: Leftmost-Outermost Structural Scan -/

/-- Word encoding of a scan state: a found flag `d`, the reversed stream `rp` of already
scanned tokens, and the stream `rm` of remaining tokens. -/
def encScanSt (d : Bool) (rp rm : List SLLTok) : Word :=
  pairWord [d] (pairWord (encTokList rp) (encTokList rm))

/-- Word-level scan transition on `pairWord done (pairWord revPref rem)`. Once a redex has been
contracted (`done = [true]`) or the remaining stream is empty, the state is left unchanged.
Otherwise the transition contracts a structural root redex at the head of `rem` if there is one,
and moves the head token of `rem` onto `revPref` if there is none. -/
def structScanStepW (acc : Word) : Word :=
  let dn := fstWord acc
  let rp := fstWord (sndWord acc)
  let rm := sndWord (sndWord acc)
  if dn.headD false || rm.isEmpty then acc
  else
    let ch := structHeadTokW rm
    if (fstWord ch).headD false then pairWord [true] (pairWord rp (sndWord ch))
    else pairWord [false] (pairWord (pairWord (fstWord rm) rp) (sndWord rm))

/-- `structScanStepW` leaves every found state unchanged. -/
theorem structScanStepW_done (rp rm : Word) :
    ∀ n : Nat, Nat.iterate structScanStepW n (pairWord [true] (pairWord rp rm)) =
      pairWord [true] (pairWord rp rm)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      simpa [structScanStepW] using structScanStepW_done rp rm n

/-- `structScanStepW` leaves every state with an empty remaining stream unchanged. -/
theorem structScanStepW_nil (rp : Word) :
    ∀ n : Nat, Nat.iterate structScanStepW n (pairWord [false] (pairWord rp [])) =
      pairWord [false] (pairWord rp [])
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      simpa [structScanStepW] using structScanStepW_nil rp n

/-- One scan transition at the root of a serialized proof term `t`: the transition contracts
`t` when `bllStructContract? t` succeeds and otherwise moves the head token of `t` onto the
scanned prefix. -/
theorem structScanStepW_root (t : SLLTerm) (tok : SLLTok) (body : List SLLTok)
    (htok : toToks t = tok :: body) (rp suf : List SLLTok) :
    structScanStepW (encScanSt false rp (toToks t ++ suf)) =
      match bllStructContract? t with
      | some t' => encScanSt true rp (toToks t' ++ suf)
      | none => encScanSt false (tok :: rp) (body ++ suf) := by
  have hch := structHeadTokW_enc t suf
  have hne : (encTokList (toToks t ++ suf)).isEmpty = false := by
    rw [htok, List.cons_append]
    exact encTokList_cons_isEmpty _ _
  unfold structScanStepW encScanSt
  simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, hne, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  cases hc : bllStructContract? t with
  | some t' =>
      rw [hc] at hch
      simp only [hch, fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte]
  | none =>
      rw [hc] at hch
      simp only [hch, fstWord_pairWord, sndWord_pairWord, List.headD_cons, Bool.false_eq_true,
        ↓reduceIte]
      rw [htok, List.cons_append, encTokList_cons, fstWord_pairWord, sndWord_pairWord]
      rfl

/-- A found scan state whose scanned prefix and remaining stream reassemble to `out`. -/
def ScanFound (st : Word) (out : List SLLTok) : Prop :=
  ∃ rp rm : List SLLTok, st = encScanSt true rp rm ∧ rp.reverse ++ rm = out

/-- Scan specification for a token segment `ts`. Starting from any scanned prefix `rp` and
followed by any suffix `suf`, running `ts.length` scan transitions either finds a redex inside
`ts` and rewrites the segment to `out` (`res = some out`), or moves all of `ts` onto the scanned
prefix without finding one (`res = none`). -/
def ScanSeg (ts : List SLLTok) (res : Option (List SLLTok)) : Prop :=
  ∀ rp suf : List SLLTok,
    match res with
    | some out =>
        ScanFound (Nat.iterate structScanStepW ts.length (encScanSt false rp (ts ++ suf)))
          (rp.reverse ++ (out ++ suf))
    | none =>
        Nat.iterate structScanStepW ts.length (encScanSt false rp (ts ++ suf)) =
          encScanSt false (ts.reverse ++ rp) suf

/-- Transport of a scan specification along an equality of results. -/
theorem ScanSeg.of_eq {ts : List SLLTok} {res res' : Option (List SLLTok)}
    (h : ScanSeg ts res) (he : res = res') : ScanSeg ts res' :=
  he ▸ h

/-- The empty segment contains no redex. -/
theorem ScanSeg.nil : ScanSeg [] none :=
  fun _ _ => rfl

/-- Combine the optional scan results of two consecutive token segments `a` and `b`, preferring
a redex found in the first segment `a`. -/
def scanSeqRes (a b : List SLLTok) (ra rb : Option (List SLLTok)) : Option (List SLLTok) :=
  match ra with
  | some oa => some (oa ++ b)
  | none => rb.map (a ++ ·)

/-- Scan specifications compose along concatenation of segments: a redex in the first segment
takes priority over a redex in the second one. -/
theorem ScanSeg.append {a b : List SLLTok} {ra rb : Option (List SLLTok)}
    (ha : ScanSeg a ra) (hb : ScanSeg b rb) :
    ScanSeg (a ++ b) (scanSeqRes a b ra rb) := by
  intro rp suf
  have hiter : Nat.iterate structScanStepW (a ++ b).length (encScanSt false rp ((a ++ b) ++ suf)) =
      Nat.iterate structScanStepW b.length
        (Nat.iterate structScanStepW a.length (encScanSt false rp (a ++ (b ++ suf)))) := by
    rw [List.length_append, Nat.add_comm, Function.iterate_add_apply, List.append_assoc]
  have ha' := ha rp (b ++ suf)
  cases ra with
  | some oa =>
      obtain ⟨rp', rm', hst, hout⟩ := ha'
      show ScanFound _ _
      rw [hiter, hst]
      refine ⟨rp', rm', structScanStepW_done _ _ _, ?_⟩
      rw [hout, List.append_assoc]
  | none =>
      have hb' := hb (a.reverse ++ rp) suf
      cases rb with
      | some ob =>
          obtain ⟨rp', rm', hst, hout⟩ := hb'
          show ScanFound _ _
          rw [hiter, ha', hst]
          refine ⟨rp', rm', rfl, ?_⟩
          rw [hout]
          simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
      | none =>
          show _ = _
          rw [hiter, ha', hb']
          simp only [List.reverse_append, List.append_assoc]

/-- Scan specification at the root of a serialized proof term `t` with head token `tok`: a root
contraction of `t` takes priority over a redex inside the remaining tokens `body` of `t`. -/
theorem ScanSeg.root (t : SLLTerm) (tok : SLLTok) (body : List SLLTok)
    (htok : toToks t = tok :: body) {rb : Option (List SLLTok)} (hbody : ScanSeg body rb) :
    ScanSeg (toToks t)
      (match bllStructContract? t with
       | some t' => some (toToks t')
       | none => rb.map (tok :: ·)) := by
  intro rp suf
  have hstep := structScanStepW_root t tok body htok rp suf
  have hiter : Nat.iterate structScanStepW (toToks t).length
      (encScanSt false rp (toToks t ++ suf)) =
      Nat.iterate structScanStepW body.length
        (structScanStepW (encScanSt false rp (toToks t ++ suf))) := by
    rw [htok, List.length_cons, Function.iterate_succ_apply]
  cases hc : bllStructContract? t with
  | some t' =>
      rw [hc] at hstep
      show ScanFound _ _
      rw [hiter, hstep]
      exact ⟨rp, toToks t' ++ suf, structScanStepW_done _ _ _, rfl⟩
  | none =>
      rw [hc] at hstep
      have hb := hbody (tok :: rp) suf
      cases rb with
      | some ob =>
          obtain ⟨rp', rm', hst, hout⟩ := hb
          show ScanFound _ _
          rw [hiter, hstep, hst]
          refine ⟨rp', rm', rfl, ?_⟩
          rw [hout]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
            List.cons_append, List.nil_append]
      | none =>
          show _ = _
          rw [hiter, hstep, hb, htok]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The unchecked structural list reducer preserves list length. -/
theorem bllStructNextList_length :
    ∀ (ts : List BLLTerm) {ts' : List BLLTerm},
      bllStructNextList ts = some ts' → ts'.length = ts.length
  | [], _, h => by
      rw [bllStructNextList] at h
      cases h
  | t :: ts, ts', h => by
      rw [bllStructNextList] at h
      cases ht : bllStructNext t with
      | some t' =>
          rw [ht] at h
          simp only [bllStepOr2, Option.some.injEq] at h
          subst h
          rfl
      | none =>
          rw [ht] at h
          simp only [bllStepOr2, Option.map_eq_some_iff] at h
          obtain ⟨ts'', hts'', rfl⟩ := h
          simp only [List.length_cons, bllStructNextList_length ts hts'']

/-- Exact leftmost-outermost scanning invariant: on the serialization of a proof term `t` (and
of a list of proof terms `ts`), the word-level scan finds and contracts exactly the redex
selected by `bllStructNext t` (respectively `bllStructNextList ts`). -/
theorem structScan_toToks_all :
    (∀ t : SLLTerm, ScanSeg (toToks t) ((bllStructNext t).map toToks)) ∧
    (∀ ts : List SLLTerm, ScanSeg (toToksList ts) ((bllStructNextList ts).map toToksList)) := by
  have hun : ∀ (tok : SLLTok) (mk : SLLTerm → SLLTerm) (u : SLLTerm),
      (∀ x, toToks (mk x) = tok :: toToks x) →
      bllStructNext (mk u) =
        (match bllStructContract? (mk u) with
         | some r => some r
         | none => (bllStructNext u).map mk) →
      ScanSeg (toToks u) ((bllStructNext u).map toToks) →
      ScanSeg (toToks (mk u)) ((bllStructNext (mk u)).map toToks) := by
    intro tok mk u hmk hrn ihu
    refine (ScanSeg.root (mk u) tok (toToks u) (hmk u) ihu).of_eq ?_
    clear ihu
    rw [hrn]
    cases bllStructContract? (mk u) with
    | some r =>
        rfl
    | none =>
        cases bllStructNext u with
        | some u' =>
            simp only [Option.map_some, hmk]
        | none =>
            rfl
  have hbin : ∀ (tok : SLLTok) (mk : SLLTerm → SLLTerm → SLLTerm) (a b : SLLTerm),
      (∀ x y, toToks (mk x y) = tok :: (toToks x ++ toToks y)) →
      bllStructNext (mk a b) =
        (match bllStructContract? (mk a b) with
         | some r => some r
         | none =>
             bllStepOr2 (fun a' => mk a' b) (fun b' => mk a b') (bllStructNext a)
               (bllStructNext b)) →
      ScanSeg (toToks a) ((bllStructNext a).map toToks) →
      ScanSeg (toToks b) ((bllStructNext b).map toToks) →
      ScanSeg (toToks (mk a b)) ((bllStructNext (mk a b)).map toToks) := by
    intro tok mk a b hmk hrn iha ihb
    refine (ScanSeg.root (mk a b) tok (toToks a ++ toToks b) (hmk a b)
      (iha.append ihb)).of_eq ?_
    clear iha ihb
    rw [hrn]
    cases bllStructContract? (mk a b) with
    | some r =>
        rfl
    | none =>
        cases bllStructNext a with
        | some a' =>
            simp only [scanSeqRes, bllStepOr2, Option.map_some, hmk]
        | none =>
            cases bllStructNext b with
            | some b' =>
                simp only [scanSeqRes, Option.map_none, bllStepOr2, Option.map_some, hmk]
            | none =>
                rfl
  refine SLLTerm.inductWithList
    (P := fun t => ScanSeg (toToks t) ((bllStructNext t).map toToks))
    (Q := fun ts => ScanSeg (toToksList ts) ((bllStructNextList ts).map toToksList))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    refine (ScanSeg.root (.var x) (.var x) [] rfl ScanSeg.nil).of_eq ?_
    rfl
  · refine (ScanSeg.root .unitVal .unitVal [] rfl ScanSeg.nil).of_eq ?_
    rfl
  · intro a b iha ihb
    exact hbin .letUnit .letUnit a b (fun _ _ => rfl) rfl iha ihb
  · intro u ihu
    exact hun .lam .lam u (fun _ => rfl) rfl ihu
  · intro u v ihu ihv
    exact hbin .app .app u v (fun _ _ => rfl) rfl ihu ihv
  · intro u v ihu ihv
    exact hbin .pair .pair u v (fun _ _ => rfl) rfl ihu ihv
  · intro a b iha ihb
    exact hbin .letPair .letPair a b (fun _ _ => rfl) rfl iha ihb
  · intro u ihu
    exact hun .inl .inl u (fun _ => rfl) rfl ihu
  · intro u ihu
    exact hun .inr .inr u (fun _ => rfl) rfl ihu
  · intro env s u₁ u₂ ihe ihs ih1 ih2
    have hrn : bllStructNext (.caseSum env s u₁ u₂) =
        (match bllStructNext s with
         | some s' => some (.caseSum env s' u₁ u₂)
         | none =>
             match bllStructNextList env with
             | some env' => some (.caseSum env' s u₁ u₂)
             | none =>
                 bllStepOr2 (fun u₁' => .caseSum env s u₁' u₂) (fun u₂' => .caseSum env s u₁ u₂')
                   (bllStructNext u₁) (bllStructNext u₂)) := rfl
    refine (ScanSeg.root (.caseSum env s u₁ u₂) (.caseSum env.length) _ rfl
      (((ihs.append ihe).append ih1).append ih2)).of_eq ?_
    clear ihe ihs ih1 ih2
    rw [hrn]
    cases bllStructNext s with
    | some s' =>
        rfl
    | none =>
        cases he : bllStructNextList env with
        | some env' =>
            rw [← bllStructNextList_length env he]
            rfl
        | none =>
            cases bllStructNext u₁ with
            | some u₁' =>
                rfl
            | none =>
                cases bllStructNext u₂ with
                | some u₂' =>
                    rfl
                | none =>
                    rfl
  · intro u ihu
    exact hun .tLam .tLam u (fun _ => rfl) rfl ihu
  · intro u ihu
    exact hun .tApp .tApp u (fun _ => rfl)
      (by rw [bllStructNext]; cases bllStructContract? (.tApp u) <;> rfl) ihu
  · intro args v iha ihv
    have hrn : bllStructNext (.promote args v) =
        bllStepOr2 (fun args' => .promote args' v) (fun v' => .promote args v')
          (bllStructNextList args) (bllStructNext v) := rfl
    refine (ScanSeg.root (.promote args v) (.promote args.length) _ rfl
      (iha.append ihv)).of_eq ?_
    clear iha ihv
    rw [hrn]
    cases ha : bllStructNextList args with
    | some args' =>
        rw [← bllStructNextList_length args ha]
        rfl
    | none =>
        cases bllStructNext v with
        | some v' =>
            rfl
        | none =>
            rfl
  · intro r z u ihz ihu
    exact hbin (.letBang r) (.letBang r) z u (fun _ _ => rfl) rfl ihz ihu
  · refine ScanSeg.nil.of_eq ?_
    rfl
  · intro t ts iht ihts
    refine (iht.append ihts).of_eq ?_
    clear iht ihts
    rw [bllStructNextList]
    cases bllStructNext t with
    | some t' =>
        rfl
    | none =>
        cases bllStructNextList ts with
        | some ts' =>
            rfl
        | none =>
            rfl

/-! ## Section 6: Combined Word-Level Step `bllStepTokW` -/

/-- Run the structural scan across an encoded token stream and return `pairWord [found] out`. -/
def stepStructTokResultW (ts : Word) : Word :=
  let res := Nat.iterate structScanStepW ts.length (pairWord [false] (pairWord [] ts))
  pairWord (fstWord res) (revAppendW (fstWord (sndWord res)) (sndWord (sndWord res)))

/-- `stepStructTokResultW` is in `CorePolyTimeFn`. -/
theorem core_stepStructTokResultW : CorePolyTimeFn stepStructTokResultW := by
  rcases core_structHeadTokW with ⟨wch⟩
  have hacc := core_fst
  have hdn := core_fst_of hacc
  have hrp := core_fst_of (core_snd_of hacc)
  have hrm := core_snd_of (core_snd_of hacc)
  have hch := core_comp ⟨wch⟩ hrm
  have hstep : CorePolyTimeFn (fun p => structScanStepW (fstWord p)) :=
    (core_iteBool (core_orBool (core_headD_bit hdn) (core_isNil_of hrm)) hacc
      (core_iteBool (core_headD_bit (core_fst_of hch))
        (core_pair (core_const [true]) (core_pair hrp (core_snd_of hch)))
        (core_pair (core_const [false]) (core_pair (core_pair (core_fst_of hrm) hrp)
          (core_snd_of hrm))))).of_eq fun _ => rfl
  have hloop := core_iter_env (step := fun a _ => structScanStepW a) core_id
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
      · rw [pairWord_length, pairWord_length]
        simp only [List.length_singleton]
        cases dn
        · have := hnf rfl
          rw [Nat.add_mul]
          nlinarith
        · obtain ⟨h1, h2⟩ := htr rfl
          have h3 : wch.coeff * (u.length + 1) ^ wch.deg ≤
              wch.coeff * (u.length + 1) ^ (wch.deg + 1) :=
            Nat.mul_le_mul_left _ hpow
          rw [Nat.add_mul]
          nlinarith
      · unfold structScanStepW
        cases dn
        · cases hrm0 : rm with
          | nil =>
              exact ⟨false, rp, [], by simp, by simpa [hrm0] using hnf, by simp⟩
          | cons b bs =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.isEmpty_cons,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              have hle := hnf rfl
              rw [hrm0] at hle
              split_ifs
              · refine ⟨true, rp, sndWord (structHeadTokW (b :: bs)), rfl, by simp,
                    fun _ => ⟨by omega, ?_⟩⟩
                have h1 := Nat.le_trans (sndWord_length_le _) (wch.toPolyWitness.len_le (b :: bs))
                exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
              · refine ⟨false, pairWord (fstWord (b :: bs)) rp, sndWord (b :: bs), rfl,
                    fun _ => ?_, by simp⟩
                have hlt := pairWord_decomp_lt (z := b :: bs) (by simp)
                rw [pairWord_length]
                omega
        · exact ⟨true, rp, rm, by simp, by simp, htr⟩)
  exact (core_pair (core_fst_of hloop)
    (core_revAppend (core_fst_of (core_snd_of hloop)) (core_snd_of (core_snd_of hloop)))).of_eq
    fun _ => rfl

/-- Word-level deterministic single-step `BLL2` reducer on encoded preorder Polish token
streams: contracts the leftmost-outermost structural redex via `stepStructTokResultW` if one is
found, and otherwise delegates to `stepRawTokW`. -/
def bllStepTokW (ts : Word) : Word :=
  let res := stepStructTokResultW ts
  if (fstWord res).headD false then sndWord res else stepRawTokW ts

/-- `bllStepTokW` is in `CorePolyTimeFn`. -/
theorem core_bllStepTokW : CorePolyTimeFn bllStepTokW :=
  core_iteBool (core_headD_bit (core_fst_of core_stepStructTokResultW))
    (core_snd_of core_stepStructTokResultW) core_stepRawTokW

/-- `bllStepTokW` realizes `bllRawNextStep` on encoded serialized `SLL2` terms. -/
theorem bllStepTokW_enc (t : SLLTerm) :
    bllStepTokW (encTokList (toToks t)) = encTokList (toToks ((bllRawNextStep t).getD t)) := by
  have hge : (toToks t).length ≤ (encTokList (toToks t)).length := by
    simpa [encTokList] using encWordList_length_ge ((toToks t).map encTok)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
  have hscan := structScan_toToks_all.1 t [] []
  have hinit : pairWord [false] (pairWord [] (encTokList (toToks t))) =
      encScanSt false [] (toToks t ++ []) := by
    simp only [encScanSt, List.append_nil]
    rfl
  unfold bllRawNextStep
  dsimp only [bllStepTokW]
  cases hst : bllStructNext t with
  | some t' =>
      rw [hst] at hscan
      obtain ⟨rp, rm, hiter, hre⟩ := hscan
      have hfull : Nat.iterate structScanStepW (encTokList (toToks t)).length
          (pairWord [false] (pairWord [] (encTokList (toToks t)))) =
          encScanSt true rp rm := by
        rw [hk, Nat.add_comm, Function.iterate_add_apply, hinit, hiter, encScanSt]
        exact structScanStepW_done _ _ _
      have hres : stepStructTokResultW (encTokList (toToks t)) =
          pairWord [true] (encTokList (toToks t')) := by
        unfold stepStructTokResultW
        rw [hfull]
        simp only [encScanSt, fstWord_pairWord, sndWord_pairWord, encTokList,
          revAppendW_encWordList, ← List.map_reverse, ← List.map_append]
        simp only [List.reverse_nil, List.nil_append, List.append_nil] at hre
        rw [hre]
      rw [hres]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte,
        Option.getD_some]
  | none =>
      rw [hst] at hscan
      have hfull : Nat.iterate structScanStepW (encTokList (toToks t)).length
          (pairWord [false] (pairWord [] (encTokList (toToks t)))) =
          encScanSt false ((toToks t).reverse ++ []) [] := by
        rw [hk, Nat.add_comm, Function.iterate_add_apply, hinit, hscan, encScanSt]
        exact structScanStepW_nil _ _
      have hres : fstWord (stepStructTokResultW (encTokList (toToks t))) = [false] := by
        unfold stepStructTokResultW
        rw [hfull]
        simp only [encScanSt, fstWord_pairWord]
      rw [hres]
      simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, stepRawTokW_enc,
        stepRawToks_toToks]
      cases rawNextStep t <;> rfl

end PNP.BoundedLinearLogic
