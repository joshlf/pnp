/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license.
See LICENSE for details.

Mitsunori Ogiwara & Antoni Lozano (1993),
"On sparse hard sets for counting classes",
Theoretical Computer Science 112(2):255–275 (doi:10.1016/0304-3975(93)90020-t).

Monotone bounded truth-table jump-pruning engine (`ol93_monotone_btt_prune`) and reusable
clocked polynomial-time word-list and MSB-first binary-search gadgets (`msbBinarySearch`).
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.OL93CountingClassesAndSelfReducibleCore

/-!
# Ogiwara–Lozano (1993): Word-List Gadgets, MSB Binary Search, and Monotone `k`-tt Jump-Pruning

This module constructs the clocked polynomial-time word-list manipulation library, zero-arithmetic
MSB-first binary search, and monotone bounded truth-table (`k`-tt) jump-pruning engine underlying
the Ogiwara–Lozano (1993) counting-class sparse-hardness collapses (*Theoretical Computer Science*
**112**(2):255–275, `doi:10.1016/0304-3975(93)90020-t`).

## Main Components

1. **Reusable Clocked Word-List & MSB Binary-Search Gadgets (Section 1):**
   Constructs `CorePolyTimeFn` implementations of head-bit extraction (`core_headBool`),
   all-`false` padding (`core_replicateFalse`), encoded word-list reversal, concatenation,
   filtering, counting, and indexing, plus the zero-arithmetic MSB-first binary search
   `msbBinarySearch` over `[0, 2^m - 1]`.
2. **Monotone `k`-tt Jump-Pruning Engine (Section 2):**
   Proves by induction on the unfixed-query budget `r ≤ k` (`ol93_monotone_btt_prune`) that any
   strictly sorted candidate list for a monotone non-increasing language `k`-tt reducible to a
   `B`-sparse oracle can be pruned in `CorePolyTimeFn` to a polynomial-size sublist preserving
   the lexicographically largest `true` candidate.
-/

set_option autoImplicit false

namespace PNP.OL93MonotoneErrorPruningAndCollapseCore

open PNP.HeytingRefutationLattice hiding encodeWordList
open PNP.HeytingFPBinaryBridge
open PNP.OL93CountingClassesAndSelfReducibleCore

/-! ## Section 1: Reusable `CorePolyTimeFn` Word-List and MSB Binary-Search Gadgets -/

/-- Extracting the head bit (`headD false`) of a `CorePolyTimeFn` word lies in `CorePolyTimeFn`. -/
theorem core_headBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun x => by
    cases f x with | nil => rfl | cons c _ => cases c <;> rfl

/-- Generating `List.replicate (bud x).length false` lies in `CorePolyTimeFn`. -/
theorem core_replicateFalse {bud : Word → Word} (hbud : CorePolyTimeFn bud) :
    CorePolyTimeFn (fun x => List.replicate (bud x).length false) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_consBit_of (core_snd_of hacc) false))).of_eq fun _ => rfl
  rcases hbud with ⟨wb⟩
  have hbud' : CorePolyTimeFn bud := ⟨wb⟩
  have hloop := core_loopBits_bounded hbud' (core_pair hbud' (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (bud u).length)
    (3 * wb.coeff + 2) wb.deg
    (fun u => ⟨bud u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hlen := wb.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wb.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length]
        have : (3 * wb.coeff + 2) * (u.length + 1) ^ wb.deg =
            3 * (wb.coeff * (u.length + 1) ^ wb.deg) + 2 * (u.length + 1) ^ wb.deg := by ring
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step, fstWord_pairWord], hl⟩
      | cons _ rs =>
          exact ⟨rs, false :: out, by simp [step, fstWord_pairWord, sndWord_pairWord],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (bs rem out u : Word), rem.length = bs.length →
      sndWord (bs.foldl (fun a b => step b a u) (pairWord rem out)) =
        List.replicate bs.length false ++ out := by
    intro bs
    induction bs with
    | nil =>
        intro rem out u h
        cases rem with | nil => simp [sndWord_pairWord] | cons _ _ => simp at h
    | cons _ bs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs (false :: out) u (Nat.succ.inj h)]
            simp [List.replicate_succ']
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [List.append_nil] using hfold (bud x) (bud x) [] x rfl

/-- Every word `List.replicate k true` has numeric value `2 ^ k - 1`. -/
theorem natOfWord_replicate_true (k : Nat) :
    natOfWord (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, natOfWord, List.length_replicate, ↓reduceIte, ih, Nat.pow_succ]
      have := Nat.two_pow_pos k
      omega

/-- Every word `List.replicate k false` has numeric value `0`. -/
theorem natOfWord_replicate_false (k : Nat) :
    natOfWord (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, natOfWord, ih]

/-- Incrementing `pref ++ [false] ++ List.replicate k true` yields `pref ++ [true] ++ List.replicate k false`. -/
theorem incFixedWord_mid (pref : Word) (k : Nat) :
    incFixedWord (pref ++ false :: List.replicate k true) =
      pref ++ true :: List.replicate k false := by
  have hlen1 : (pref ++ false :: List.replicate k true).length = pref.length + 1 + k := by
    simp; omega
  have hlen2 : (pref ++ true :: List.replicate k false).length = pref.length + 1 + k := by
    simp; omega
  have hinc_len : (incFixedWord (pref ++ false :: List.replicate k true)).length =
      pref.length + 1 + k := by
    rw [incFixedWord_length, hlen1]
  have hval1 : natOfWord (pref ++ false :: List.replicate k true) =
      natOfWord pref * 2 ^ (k + 1) + (2 ^ k - 1) := by
    rw [natOfWord_append, List.length_cons, List.length_replicate, natOfWord,
      List.length_replicate, natOfWord_replicate_true]
    simp
  have hval2 : natOfWord (pref ++ true :: List.replicate k false) =
      natOfWord pref * 2 ^ (k + 1) + 2 ^ k := by
    rw [natOfWord_append, List.length_cons, List.length_replicate, natOfWord,
      List.length_replicate, natOfWord_replicate_false]
    simp
  have hlt : natOfWord (pref ++ false :: List.replicate k true) + 1 <
      2 ^ (pref ++ false :: List.replicate k true).length := by
    rw [hval1, hlen1]
    have hp := natOfWord_lt pref
    have hk := Nat.two_pow_pos k
    have hpow : 2 ^ (pref.length + 1 + k) = 2 ^ pref.length * 2 ^ (k + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    have hmul : (natOfWord pref + 1) * 2 ^ (k + 1) ≤ 2 ^ pref.length * 2 ^ (k + 1) :=
      Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ] at hmul
    rw [Nat.pow_succ]
    omega
  have hnat : natOfWord (incFixedWord (pref ++ false :: List.replicate k true)) =
      natOfWord (pref ++ true :: List.replicate k false) := by
    rw [natOfWord_incFixedWord, Nat.mod_eq_of_lt hlt, hval1, hval2]
    have hk := Nat.two_pow_pos k
    omega
  have he1 := wordOfFin_finOfWord (pref.length + 1 + k)
    (incFixedWord (pref ++ false :: List.replicate k true)) hinc_len
  have he2 := wordOfFin_finOfWord (pref.length + 1 + k)
    (pref ++ true :: List.replicate k false) hlen2
  rw [← he1, ← he2]
  congr 1; exact Fin.ext hnat

private def msbSearchStep (pred : Word → Word → Bool) (_ : Bool) (acc ctx : Word) : Word :=
  let pref := fstWord acc
  let rem := sndWord acc
  if rem.isEmpty then acc
  else
    let mid := pref ++ true :: List.replicate rem.tail.length false
    if pred ctx mid then pairWord (pref ++ [true]) rem.tail
    else pairWord (pref ++ [false]) rem.tail

/-- Zero-arithmetic MSB-first binary search over `[0, 2^(m(|ctx|)) - 1]` for a threshold index `w`
where `pred ctx w = true` and `pred ctx (incFixedWord w) = false`. -/
def msbBinarySearch (m : PolyExpr) (pred : Word → Word → Bool) (ctx : Word) : Word :=
  let bud := List.replicate (m.eval ctx.length) true
  fstWord (bud.foldl (fun acc bit => msbSearchStep pred bit acc ctx) (pairWord [] bud))

/-- `msbBinarySearch m pred` is computable in `CorePolyTimeFn` whenever `pred` is in `InP`. -/
theorem core_msbBinarySearch (m : PolyExpr) {pred : Word → Word → Bool}
    (hpred : InP (fun p => pred (fstWord p) (sndWord p))) :
    CorePolyTimeFn (msbBinarySearch m pred) := by
  have hacc := core_fst_of core_snd
  have hctx := core_snd_of core_snd
  have hpref := core_fst_of hacc
  have hrem := core_snd_of hacc
  have hrtail := core_tailW_of hrem
  have hmid : CorePolyTimeFn (fun p =>
      fstWord (fstWord (sndWord p)) ++ true :: List.replicate (sndWord (fstWord (sndWord p))).tail.length false) :=
    core_append hpref (core_consBit_of (core_replicateFalse hrtail) true)
  have hcond : InP (fun p =>
      pred (sndWord (sndWord p))
        (fstWord (fstWord (sndWord p)) ++
          true :: List.replicate (sndWord (fstWord (sndWord p))).tail.length false)) :=
    (inP_comp hpred (core_pair hctx hmid)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p =>
      msbSearchStep pred ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool hcond
        (core_pair (core_append hpref (core_const [true])) hrtail)
        (core_pair (core_append hpref (core_const [false])) hrtail))).of_eq fun _ => rfl
  rcases m.exists_dom with ⟨cm, dm, hdm⟩
  have hbud := core_polyExpr m
  have hloop := core_loopBits_bounded hbud (core_pair (core_const []) hbud) hstep
    (fun ctx acc => ∃ pref rem, acc = pairWord pref rem ∧
      pref.length + rem.length = m.eval ctx.length) (3 * cm + 2) dm
    (fun ctx => ⟨[], List.replicate (m.eval ctx.length) true, rfl, by simp⟩)
    (fun ctx _ acc ⟨pref, rem, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hlen := hdm ctx.length
      have h1 : 1 ≤ (ctx.length + 1) ^ dm := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length]
        have : (3 * cm + 2) * (ctx.length + 1) ^ dm =
            3 * (cm * (ctx.length + 1) ^ dm) + 2 * (ctx.length + 1) ^ dm := by ring
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨pref, [], by simp [msbSearchStep, sndWord_pairWord], hl⟩
      | cons _ rs =>
          simp only [msbSearchStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          split_ifs
          · refine ⟨pref ++ [true], rs, rfl, ?_⟩
            simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega
          · refine ⟨pref ++ [false], rs, rfl, ?_⟩
            simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega)
  exact (core_fst_of hloop).of_eq fun _ => rfl

/-- Exact soundness and length specification of `msbBinarySearch`. -/
theorem msbBinarySearch_spec (m : PolyExpr) (pred : Word → Word → Bool) (ctx : Word)
    (h0 : pred ctx (List.replicate (m.eval ctx.length) false) = true)
    (h1 : pred ctx (List.replicate (m.eval ctx.length) true) = false) :
    let w := msbBinarySearch m pred ctx
    w.length = m.eval ctx.length ∧
    pred ctx w = true ∧
    natOfWord w + 1 < 2 ^ (m.eval ctx.length) ∧
    pred ctx (incFixedWord w) = false := by
  let len := m.eval ctx.length
  have hinv : ∀ (k : Nat) (pref : Word), pref.length + k = len →
      pred ctx (pref ++ List.replicate k false) = true →
      (pref.all id = true ∨ pred ctx (incFixedWord (pref ++ List.replicate k true)) = false) →
      let res := fstWord ((List.replicate k true).foldl
        (fun acc b => msbSearchStep pred b acc ctx)
        (pairWord pref (List.replicate k true)))
      res.length = len ∧ pred ctx res = true ∧
      (res.all id = true ∨ pred ctx (incFixedWord res) = false) := by
    intro k
    induction k with
    | zero =>
        intro pref hlen hp0 hright
        simp only [List.replicate_zero, List.foldl_nil, fstWord_pairWord, List.append_nil] at hp0 hright ⊢
        exact ⟨by omega, hp0, hright⟩
    | succ k ih =>
        intro pref hlen hp0 hright
        simp only [List.replicate_succ, List.foldl_cons, msbSearchStep, fstWord_pairWord,
          sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.length_replicate]
        by_cases hmid : pred ctx (pref ++ true :: List.replicate k false) = true
        · simp only [hmid, ↓reduceIte]
          apply ih (pref ++ [true]) (by simp; omega)
          · simpa only [List.append_assoc, List.singleton_append] using hmid
          · rcases hright with hall | hinc
            · left; simp [hall]
            · right; simpa only [List.append_assoc, List.singleton_append, List.replicate_succ] using hinc
        · have hmidf : pred ctx (pref ++ true :: List.replicate k false) = false :=
            Bool.eq_false_iff.mpr hmid
          simp only [hmidf, Bool.false_eq_true, ↓reduceIte]
          apply ih (pref ++ [false]) (by simp; omega)
          · simpa only [List.append_assoc, List.singleton_append, List.replicate_succ] using hp0
          · right
            rw [List.append_assoc, List.singleton_append, incFixedWord_mid]
            exact hmidf
  have hfin := hinv len [] (by simp) (by simpa using h0) (Or.inl rfl)
  change let w := fstWord ((List.replicate len true).foldl
      (fun acc b => msbSearchStep pred b acc ctx) (pairWord [] (List.replicate len true)))
    w.length = len ∧ pred ctx w = true ∧ natOfWord w + 1 < 2 ^ len ∧ pred ctx (incFixedWord w) = false
  set w := fstWord ((List.replicate len true).foldl
      (fun acc b => msbSearchStep pred b acc ctx) (pairWord [] (List.replicate len true)))
  rcases hfin with ⟨hwlen, hwt, hright⟩
  have hrep_all : ∀ u : Word, u.all id = true → u = List.replicate u.length true := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons b bs ih =>
        intro h
        simp only [List.all_cons, id_eq, Bool.and_eq_true] at h
        rw [h.1, List.length_cons, List.replicate_succ]
        congr 1; exact ih h.2
  have hnotall : w.all id ≠ true := by
    intro hall
    have heq := hrep_all w hall
    rw [hwlen] at heq
    rw [heq] at hwt
    rw [h1] at hwt; cases hwt
  refine ⟨hwlen, hwt, ?_, ?_⟩
  · have hlt := natOfWord_lt w
    rw [hwlen] at hlt
    have hlt_max : natOfWord w < 2 ^ len - 1 := by
      by_contra hge
      have heq_val : natOfWord w = 2 ^ len - 1 := by omega
      have hrep : w = List.replicate len true := by
        have e1 := wordOfFin_finOfWord len w hwlen
        have e2 := wordOfFin_finOfWord len (List.replicate len true) List.length_replicate
        rw [← e1, ← e2]
        congr 1; apply Fin.ext; simp [finOfWord, heq_val, natOfWord_replicate_true]
      rw [hrep] at hnotall; exact hnotall (by simp)
    omega
  · rcases hright with hall | hinc
    · exact absurd hall hnotall
    · exact hinc

/-- `encodeWordList` of a filtered list is no longer than the original encoded word list. -/
theorem encodeWordList_filter_length_le (p : Word → Bool) (ws : List Word) :
    (encodeWordList (ws.filter p)).length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [List.filter_cons, encodeWordList]
      cases p w
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [pairWord_length]; omega
      · simp only [↓reduceIte, encodeWordList, pairWord_length]; omega

/-- Reversing an encoded word list preserves its exact bit length. -/
theorem encodeWordList_reverse_length (ws : List Word) :
    (encodeWordList ws.reverse).length = (encodeWordList ws).length := by
  have happ : ∀ xs ys : List Word,
      (encodeWordList (xs ++ ys)).length =
        (encodeWordList xs).length + (encodeWordList ys).length := by
    intro xs ys
    induction xs with
    | nil => simp [encodeWordList]
    | cons w xs ih =>
        simp only [List.cons_append, encodeWordList, pairWord_length, ih]; omega
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      rw [List.reverse_cons, happ, ih]
      simp only [encodeWordList, pairWord_length, List.length_nil]; omega

/-- Length of `encodeWordList (xs ++ ys)` is the sum of the two encoded lengths. -/
theorem encodeWordList_append_length (xs ys : List Word) :
    (encodeWordList (xs ++ ys)).length =
      (encodeWordList xs).length + (encodeWordList ys).length := by
  induction xs with
  | nil => simp [encodeWordList]
  | cons w xs ih =>
      simp only [List.cons_append, encodeWordList, pairWord_length, ih]; omega

/-- Length of `encodeWordList ws` is at least `ws.length`. -/
theorem length_le_encodeWordList_length (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [List.length_cons, encodeWordList, pairWord_length]; omega

/-- Upper bound on the length of `encodeWordList ws` given per-element length bound `L`. -/
theorem encodeWordList_length_le_of_bound (ws : List Word) (L : Nat)
    (hL : ∀ w ∈ ws, w.length ≤ L) :
    (encodeWordList ws).length ≤ ws.length * (2 * L + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [encodeWordList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hw := hL w List.mem_cons_self
      have hws := ih (fun u hu => hL u (List.mem_cons_of_mem w hu))
      omega

/-- Every `decodeWordList z` has `encodeWordList (decodeWordList z)` of length `≤ z.length`. -/
theorem decodeWordListAux_encode_length_le (fuel : Nat) (z : Word) :
    (encodeWordList (decodeWordListAux fuel z)).length ≤ z.length := by
  induction fuel generalizing z with
  | zero => simp [decodeWordListAux, encodeWordList]
  | succ k ih =>
      unfold decodeWordListAux
      cases hup : unpairWord z with
      | none => simp [encodeWordList]
      | some pr =>
          rcases pr with ⟨w, rest⟩
          simp only [encodeWordList, pairWord_length]
          have hz_eq : z = pairWord w rest := by
            have hp : isPairWord z = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord z = w := by simp [fstWord, hup]
            have hsnd : sndWord z = rest := by simp [sndWord, hup]
            have hpeq : pairWord (fstWord z) (sndWord z) = z := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rw [hfst, hsnd] at hpeq; exact hpeq.symm
          have hlen_z : z.length = 2 * w.length + rest.length + 1 := by
            rw [hz_eq, pairWord_length]
          have hih := ih rest
          omega

/-- Reversing an encoded word list (`encodeWordList (decodeWordList z).reverse`) lies in `CorePolyTimeFn`. -/
theorem core_revWordList {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => encodeWordList (decodeWordList (f x)).reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if !isPairWord rem then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_notBool hisP) hacc
      (core_pair (core_snd_of hrem) (core_pair (core_fst_of hrem) hout))).of_eq fun _ => rfl
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hf' (core_pair hf' (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ (f u).length)
    (3 * wf.coeff + 2) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hlen := wf.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length]
        have : (3 * wf.coeff + 2) * (u.length + 1) ^ wf.deg =
            3 * (wf.coeff * (u.length + 1) ^ wf.deg) + 2 * (u.length + 1) ^ wf.deg := by ring
        omega, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          exact ⟨rem, out, by simp [step, fstWord_pairWord, hnp], hl⟩
      | some pr =>
          rcases pr with ⟨w, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
          have hfst : fstWord rem = w := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hpeq : pairWord w rest = rem := by
            have := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using this
            rwa [hfst, hsnd] at hq
          refine ⟨rest, pairWord w out,
            by simp [step, fstWord_pairWord, sndWord_pairWord, hp, hfst, hsnd], ?_⟩
          rw [← hpeq, pairWord_length] at hl
          rw [pairWord_length]; omega)
  have hfold : ∀ (bs rem accOut u : Word),
      sndWord (bs.foldl (fun a b => step b a u) (pairWord rem accOut)) =
        (decodeWordListAux bs.length rem).foldl (fun acc w => pairWord w acc) accOut := by
    intro bs
    induction bs with
    | nil => intro rem accOut u; simp [decodeWordListAux, sndWord_pairWord]
    | cons _ bs ih =>
        intro rem accOut u
        simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnp : isPairWord rem = false :=
              Bool.eq_false_iff.mpr fun hb => by
                obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
            have hstay : ∀ (cs : Word),
                sndWord (cs.foldl (fun a b => step b a u) (pairWord rem accOut)) = accOut := by
              intro cs
              induction cs with
              | nil => simp [sndWord_pairWord]
              | cons _ cs ihc =>
                  simp only [List.foldl_cons, step, fstWord_pairWord,
                    hnp, Bool.not_false, ↓reduceIte]
                  exact ihc
            simp only [step, fstWord_pairWord, hnp, Bool.not_false, ↓reduceIte]
            exact hstay bs
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord rem = w := by simp [fstWord, hup]
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            simp only [step, fstWord_pairWord, sndWord_pairWord, hp, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hfst, hsnd, List.foldl_cons]
            exact ih rest (pairWord w accOut) u
  have hfold_rev : ∀ (ws : List Word) (acc : Word),
      ws.foldl (fun a w => pairWord w a) acc =
        ws.reverse.foldr (fun w a => pairWord w a) acc := by
    intro ws
    induction ws with
    | nil => intro _; rfl
    | cons w ws ih =>
        intro acc
        simp only [List.foldl_cons, List.reverse_cons, List.foldr_append, List.foldr_cons,
          List.foldr_nil]
        exact ih (pairWord w acc)
  have hfoldr_enc : ∀ ws : List Word, ws.foldr (fun w a => pairWord w a) [] = encodeWordList ws := by
    intro ws; induction ws with | nil => rfl | cons w ws ih => simp [encodeWordList, ih]
  exact (core_snd_of hloop).of_eq fun x => by
    rw [hfold (f x) (f x) [] x, hfold_rev, hfoldr_enc]; rfl

/-- Appending two encoded word lists (`encodeWordList (decodeWordList (f x) ++ decodeWordList (g x))`)
lies in `CorePolyTimeFn`. -/
theorem core_appendWordList {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x =>
      encodeWordList (decodeWordList (f x) ++ decodeWordList (g x))) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if !isPairWord rem then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_notBool hisP) hacc
      (core_pair (core_snd_of hrem) (core_pair (core_fst_of hrem) hout))).of_eq fun _ => rfl
  have hrevF := core_revWordList hf
  have hnormG : CorePolyTimeFn (fun x => encodeWordList (decodeWordList (g x))) :=
    (core_revWordList (core_revWordList hg)).of_eq fun x => by
      rw [decodeWordList_encodeWordList, List.reverse_reverse]
  rcases hrevF with ⟨wf⟩
  rcases hnormG with ⟨wg⟩
  have hrevF' : CorePolyTimeFn (fun x => encodeWordList (decodeWordList (f x)).reverse) := ⟨wf⟩
  have hnormG' : CorePolyTimeFn (fun x => encodeWordList (decodeWordList (g x))) := ⟨wg⟩
  let cB := 3 * (wf.coeff + wg.coeff) + 2
  let kB := max wf.deg wg.deg
  have hloop := core_loopBits_bounded hrevF' (core_pair hrevF' hnormG') hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧
      rem.length + out.length ≤ (encodeWordList (decodeWordList (f u)).reverse).length +
        (encodeWordList (decodeWordList (g u))).length) cB kB
    (fun u => ⟨_, _, rfl, le_refl _⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfu : (encodeWordList (decodeWordList (f u)).reverse).length ≤ wf.coeff * (u.length + 1) ^ kB :=
        le_trans (wf.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hgu : (encodeWordList (decodeWordList (g u))).length ≤ wg.coeff * (u.length + 1) ^ kB :=
        le_trans (wg.len_le u) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      refine ⟨by
        rw [pairWord_length]
        dsimp only [cB]
        have : (3 * (wf.coeff + wg.coeff) + 2) * (u.length + 1) ^ kB =
            3 * (wf.coeff * (u.length + 1) ^ kB) + 3 * (wg.coeff * (u.length + 1) ^ kB) +
            2 * (u.length + 1) ^ kB := by ring
        omega, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          exact ⟨rem, out, by simp [step, fstWord_pairWord, hnp], hl⟩
      | some pr =>
          rcases pr with ⟨w, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
          have hfst : fstWord rem = w := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hpeq : pairWord w rest = rem := by
            have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rwa [hfst, hsnd] at hq
          refine ⟨rest, pairWord w out,
            by simp [step, fstWord_pairWord, sndWord_pairWord, hp, hfst, hsnd], ?_⟩
          rw [← hpeq, pairWord_length] at hl
          rw [pairWord_length]; omega)
  have hfold : ∀ (bs rem accOut u : Word),
      sndWord (bs.foldl (fun a b => step b a u) (pairWord rem accOut)) =
        (decodeWordListAux bs.length rem).foldl (fun acc w => pairWord w acc) accOut := by
    intro bs
    induction bs with
    | nil => intro rem accOut u; simp [decodeWordListAux, sndWord_pairWord]
    | cons _ bs ih =>
        intro rem accOut u
        simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnp : isPairWord rem = false :=
              Bool.eq_false_iff.mpr fun hb => by
                obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
            have hstay : ∀ (cs : Word),
                sndWord (cs.foldl (fun a b => step b a u) (pairWord rem accOut)) = accOut := by
              intro cs
              induction cs with
              | nil => simp [sndWord_pairWord]
              | cons _ cs ihc =>
                  simp only [List.foldl_cons, step, fstWord_pairWord,
                    hnp, Bool.not_false, ↓reduceIte]
                  exact ihc
            simp only [step, fstWord_pairWord, hnp, Bool.not_false, ↓reduceIte]
            exact hstay bs
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord rem = w := by simp [fstWord, hup]
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            simp only [step, fstWord_pairWord, sndWord_pairWord, hp, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hfst, hsnd, List.foldl_cons]
            exact ih rest (pairWord w accOut) u
  have hfold_app : ∀ (xs ys : List Word),
      xs.reverse.foldl (fun a w => pairWord w a) (encodeWordList ys) =
        encodeWordList (xs ++ ys) := by
    intro xs
    induction xs with
    | nil => intro ys; rfl
    | cons w xs ih =>
        intro ys
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih ys]; rfl
  exact (core_snd_of hloop).of_eq fun x => by
    rw [hfold _ _ _ x, show decodeWordListAux (encodeWordList (decodeWordList (f x)).reverse).length
        (encodeWordList (decodeWordList (f x)).reverse) = (decodeWordList (f x)).reverse from
      decodeWordList_encodeWordList _, hfold_app]

/-- Filtering an encoded word list by an `InP` predicate `P(x, w)` lies in `CorePolyTimeFn`. -/
theorem core_filterWordList {f : Word → Word} {P : Word → Word → Bool}
    (hf : CorePolyTimeFn f) (hP : InP (fun p => P (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun x => encodeWordList ((decodeWordList (f x)).filter (P x))) := by
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc
    let out := sndWord acc
    if !isPairWord rem then acc
    else
      let w := fstWord rem
      if P u w then pairWord (sndWord rem) (pairWord w out)
      else pairWord (sndWord rem) out
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hcond : InP (fun p => P (sndWord (sndWord p)) (fstWord (fstWord (fstWord (sndWord p))))) :=
    (inP_comp hP (core_pair hu (core_fst_of hrem))).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_notBool hisP) hacc
      (core_iteBool hcond
        (core_pair (core_snd_of hrem) (core_pair (core_fst_of hrem) hout))
        (core_pair (core_snd_of hrem) hout))).of_eq fun _ => rfl
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hf' (core_pair hf' (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ (f u).length)
    (3 * wf.coeff + 2) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hlen := wf.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length]
        have : (3 * wf.coeff + 2) * (u.length + 1) ^ wf.deg =
            3 * (wf.coeff * (u.length + 1) ^ wf.deg) + 2 * (u.length + 1) ^ wf.deg := by ring
        omega, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          exact ⟨rem, out, by simp [step, fstWord_pairWord, hnp], hl⟩
      | some pr =>
          rcases pr with ⟨w, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
          have hfst : fstWord rem = w := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hpeq : pairWord w rest = rem := by
            have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rwa [hfst, hsnd] at hq
          rw [← hpeq, pairWord_length] at hl
          simp only [step, fstWord_pairWord, sndWord_pairWord, hp, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hfst, hsnd]
          split_ifs
          · exact ⟨rest, pairWord w out, rfl, by rw [pairWord_length]; omega⟩
          · exact ⟨rest, out, rfl, by omega⟩)
  have hfold : ∀ (bs rem accOut u : Word),
      sndWord (bs.foldl (fun a b => step b a u) (pairWord rem accOut)) =
        ((decodeWordListAux bs.length rem).filter (P u)).foldl (fun acc w => pairWord w acc) accOut := by
    intro bs
    induction bs with
    | nil => intro rem accOut u; simp [decodeWordListAux, sndWord_pairWord]
    | cons _ bs ih =>
        intro rem accOut u
        simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnp : isPairWord rem = false :=
              Bool.eq_false_iff.mpr fun hb => by
                obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
            have hstay : ∀ (cs : Word),
                sndWord (cs.foldl (fun a b => step b a u) (pairWord rem accOut)) = accOut := by
              intro cs
              induction cs with
              | nil => simp [sndWord_pairWord]
              | cons _ cs ihc =>
                  simp only [List.foldl_cons, step, fstWord_pairWord,
                    hnp, Bool.not_false, ↓reduceIte]
                  exact ihc
            simp only [step, fstWord_pairWord, hnp, Bool.not_false, ↓reduceIte]
            exact hstay bs
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hfst : fstWord rem = w := by simp [fstWord, hup]
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            simp only [step, fstWord_pairWord, sndWord_pairWord, hp, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hfst, hsnd, List.filter_cons]
            cases hPw : P u w
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih rest accOut u
            · simp only [↓reduceIte, List.foldl_cons]; exact ih rest (pairWord w accOut) u
  have hrev_enc : ∀ (ws : List Word),
      ws.foldl (fun a w => pairWord w a) [] = encodeWordList ws.reverse := by
    intro ws
    have hgen : ∀ (xs ys : List Word),
        xs.foldl (fun a w => pairWord w a) (encodeWordList ys) =
          encodeWordList (xs.reverse ++ ys) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons w xs ih =>
          intro ys
          rw [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih (w :: ys)
    simpa [encodeWordList] using hgen ws []
  have hrevFilt : CorePolyTimeFn (fun x => encodeWordList ((decodeWordList (f x)).filter (P x)).reverse) :=
    (core_snd_of hloop).of_eq fun x => by
      rw [hfold (f x) (f x) [] x, hrev_enc]; rfl
  exact (core_revWordList hrevFilt).of_eq fun x => by
    rw [decodeWordList_encodeWordList, List.reverse_reverse]

/-- Computing the unary length `List.replicate (decodeWordList (f x)).length true` lies in
`CorePolyTimeFn`. -/
theorem core_lenWordList {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (decodeWordList (f x)).length true) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let cnt := sndWord acc
    if !isPairWord rem then acc else pairWord (sndWord rem) (true :: cnt)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hcnt := core_snd_of hacc
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_notBool hisP) hacc
      (core_pair (core_snd_of hrem) (core_consBit_of hcnt true))).of_eq fun _ => rfl
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hf' (core_pair hf' (core_const [])) hstep
    (fun u acc => ∃ rem cnt, acc = pairWord rem cnt ∧ rem.length + cnt.length ≤ (f u).length)
    (3 * wf.coeff + 2) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, cnt, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hlen := wf.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by
        rw [pairWord_length]
        have : (3 * wf.coeff + 2) * (u.length + 1) ^ wf.deg =
            3 * (wf.coeff * (u.length + 1) ^ wf.deg) + 2 * (u.length + 1) ^ wf.deg := by ring
        omega, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          exact ⟨rem, cnt, by simp [step, fstWord_pairWord, hnp], hl⟩
      | some pr =>
          rcases pr with ⟨w, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
          have hfst : fstWord rem = w := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hpeq : pairWord w rest = rem := by
            have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rwa [hfst, hsnd] at hq
          rw [← hpeq, pairWord_length] at hl
          exact ⟨rest, true :: cnt,
            by simp [step, fstWord_pairWord, sndWord_pairWord, hp, hsnd],
            by simp only [List.length_cons]; omega⟩)
  have hfold : ∀ (bs rem cnt u : Word),
      sndWord (bs.foldl (fun a b => step b a u) (pairWord rem cnt)) =
        List.replicate (decodeWordListAux bs.length rem).length true ++ cnt := by
    intro bs
    induction bs with
    | nil => intro rem cnt u; simp [decodeWordListAux, sndWord_pairWord]
    | cons _ bs ih =>
        intro rem cnt u
        simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnp : isPairWord rem = false :=
              Bool.eq_false_iff.mpr fun hb => by
                obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
            have hstay : ∀ (cs : Word),
                sndWord (cs.foldl (fun a b => step b a u) (pairWord rem cnt)) = cnt := by
              intro cs
              induction cs with
              | nil => simp [sndWord_pairWord]
              | cons _ cs ihc =>
                  simp only [List.foldl_cons, step, fstWord_pairWord,
                    hnp, Bool.not_false, ↓reduceIte]
                  exact ihc
            simp only [step, fstWord_pairWord, hnp, Bool.not_false, ↓reduceIte]
            exact hstay bs
        | some pr =>
            rcases pr with ⟨w, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            simp only [step, fstWord_pairWord, sndWord_pairWord, hp, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, hsnd, List.length_cons]
            rw [ih rest (true :: cnt) u]
            simp [List.replicate_succ']
  exact (core_snd_of hloop).of_eq fun x => by
    have h := hfold (f x) (f x) [] x
    rw [List.append_nil] at h
    exact h

/-- Extracting the `k`-th element `(decodeWordList (f x)).getD (idxBud x).length []` lies in
`CorePolyTimeFn`. -/
theorem core_getDWordList {f idxBud : Word → Word}
    (hf : CorePolyTimeFn f) (hidx : CorePolyTimeFn idxBud) :
    CorePolyTimeFn (fun x => (decodeWordList (f x)).getD (idxBud x).length []) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if !isPairWord acc then [] else sndWord acc
  have hacc := core_fst_of core_snd
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (sndWord p))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_notBool hisP) (core_const []) (core_snd_of hacc)).of_eq fun _ => rfl
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hidx hf' hstep
    (fun u acc => acc.length ≤ (f u).length) wf.coeff wf.deg
    (fun _ => le_refl _)
    (fun u _ acc hl => by
      refine ⟨le_trans hl (wf.len_le u), ?_⟩
      dsimp only [step]
      split_ifs
      · exact Nat.zero_le _
      · exact le_trans (sndWord_length_le acc) hl)
  have hfold : ∀ (bs rem u : Word) (fuel : Nat), rem.length ≤ fuel →
      (let tail := bs.foldl (fun a b => step b a u) rem
       if isPairWord tail then fstWord tail else []) =
        (decodeWordListAux fuel rem).getD bs.length [] := by
    intro bs
    induction bs with
    | nil =>
        intro rem u fuel hle
        simp only [List.foldl_nil, List.length_nil]
        cases fuel with
        | zero =>
            have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
            subst hrem
            have hnp : isPairWord [] = false := by
              rw [Bool.eq_false_iff]
              intro hb
              obtain ⟨a, b, hup⟩ := isPairWord_iff.mp hb
              have hpeq : pairWord a b = [] := by
                have hq : pairWord (fstWord []) (sndWord []) = [] := by
                  simpa only [isPairWord, beq_iff_eq] using hb
                have := pairWord_length (fstWord []) (sndWord [])
                rw [hq] at this; simp at this
              have := pairWord_length a b; rw [hpeq] at this; simp at this
            simp [decodeWordListAux, hnp]
        | succ k =>
            unfold decodeWordListAux
            cases hup : unpairWord rem with
            | none =>
                have hnp : isPairWord rem = false :=
                  Bool.eq_false_iff.mpr fun hb => by
                    obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
                simp [hnp]
            | some pr =>
                rcases pr with ⟨w, rest⟩
                have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
                have hfst : fstWord rem = w := by simp [fstWord, hup]
                simp [hp, hfst]
    | cons head bs ih =>
        intro rem u fuel hle
        simp only [List.foldl_cons, List.length_cons]
        cases fuel with
        | zero =>
            have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
            subst hrem
            have hnp : isPairWord [] = false := by
              rw [Bool.eq_false_iff]
              intro hb
              have hq : pairWord (fstWord []) (sndWord []) = [] := by
                simpa only [isPairWord, beq_iff_eq] using hb
              have := pairWord_length (fstWord []) (sndWord [])
              rw [hq] at this; simp at this
            have hstay : ∀ (cs : Word), cs.foldl (fun a b => step b a u) [] = [] := by
              intro cs; induction cs with
              | nil => rfl
              | cons c cs ihc =>
                  simp only [List.foldl_cons]
                  rw [show step c [] u = [] by simp [step, hnp]]
                  exact ihc
            have hfold_nil : (head :: bs).foldl (fun a b => step b a u) [] = [] := hstay (head :: bs)
            simp only [← List.foldl_cons, hfold_nil, hnp, Bool.false_eq_true, ↓reduceIte,
              decodeWordListAux, List.getD_nil]
        | succ k =>
            unfold decodeWordListAux
            cases hup : unpairWord rem with
            | none =>
                have hnp : isPairWord rem = false :=
                  Bool.eq_false_iff.mpr fun hb => by
                    obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
                have hnp0 : isPairWord [] = false := by
                  rw [Bool.eq_false_iff]
                  intro hb
                  have hq : pairWord (fstWord []) (sndWord []) = [] := by
                    simpa only [isPairWord, beq_iff_eq] using hb
                  have := pairWord_length (fstWord []) (sndWord [])
                  rw [hq] at this; simp at this
                have hstay : ∀ (cs : Word), cs.foldl (fun a b => step b a u) [] = [] := by
                  intro cs; induction cs with
                  | nil => rfl
                  | cons c cs ihc =>
                      simp only [List.foldl_cons]
                      rw [show step c [] u = [] by simp [step, hnp0]]
                      exact ihc
                have hfold_nil : bs.foldl (fun a b => step b a u) (step head rem u) = [] := by
                  rw [show step head rem u = [] by simp [step, hnp]]; exact hstay bs
                simp only [hfold_nil, hnp0, Bool.false_eq_true, ↓reduceIte, List.getD_nil]
            | some pr =>
                rcases pr with ⟨w, rest⟩
                have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨w, rest, hup⟩
                have hfst : fstWord rem = w := by simp [fstWord, hup]
                have hsnd : sndWord rem = rest := by simp [sndWord, hup]
                have hpeq : pairWord w rest = rem := by
                  have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
                    simpa only [isPairWord, beq_iff_eq] using hp
                  rwa [hfst, hsnd] at hq
                have hrest_le : rest.length ≤ k := by
                  rw [← hpeq, pairWord_length] at hle; omega
                simp only [step, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsnd,
                  List.getD_cons_succ]
                exact ih rest u k hrest_le
  have hisP_out : CorePolyTimeFn (fun x =>
      [isPairWord ((idxBud x).foldl (fun a b => step b a x) (f x))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hloop
  exact (core_iteBool hisP_out (core_fst_of hloop) (core_const [])).of_eq fun x =>
    hfold (idxBud x) (f x) x (f x).length (le_refl _)

/-- Checking whether `decodeWordList (f x)` is non-empty (`!(decodeWordList (f x)).isEmpty`)
lies in `InP`. -/
theorem inP_nonEmptyWordList {f : Word → Word} (hf : CorePolyTimeFn f) :
    InP (fun x => !(decodeWordList (f x)).isEmpty) := by
  have hlen := core_lenWordList hf
  exact (inP_not (core_isNil_of hlen)).of_eq fun x => by
    cases decodeWordList (f x) <;> simp

/-- Existential test `(decodeWordList (f x)).any (P x)` lies in `InP`. -/
theorem inP_anyWordList {f : Word → Word} {P : Word → Word → Bool}
    (hf : CorePolyTimeFn f) (hP : InP (fun p => P (fstWord p) (sndWord p))) :
    InP (fun x => (decodeWordList (f x)).any (P x)) :=
  (inP_nonEmptyWordList (core_filterWordList hf hP)).of_eq fun x => by
    rw [decodeWordList_encodeWordList]
    cases h : (decodeWordList (f x)).any (P x)
    · have hnil : (decodeWordList (f x)).filter (P x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw hPw
        have := List.any_eq_true.mpr ⟨w, hw, hPw⟩
        rw [h] at this; cases this
      simp [hnil]
    · rcases List.any_eq_true.mp h with ⟨w, hw, hPw⟩
      have hne : (decodeWordList (f x)).filter (P x) ≠ [] := by
        intro hnil
        have hmem : w ∈ (decodeWordList (f x)).filter (P x) := List.mem_filter.mpr ⟨hw, hPw⟩
        rw [hnil] at hmem; cases hmem
      cases hf : (decodeWordList (f x)).filter (P x) with
      | nil => exact absurd hf hne
      | cons _ _ => rfl

/-- Universal test `(decodeWordList (f x)).all (P x)` lies in `InP`. -/
theorem inP_allWordList {f : Word → Word} {P : Word → Word → Bool}
    (hf : CorePolyTimeFn f) (hP : InP (fun p => P (fstWord p) (sndWord p))) :
    InP (fun x => (decodeWordList (f x)).all (P x)) :=
  (inP_not (inP_anyWordList (P := fun x w => !P x w) hf (inP_not hP))).of_eq fun x => by
    cases h : (decodeWordList (f x)).all (P x)
    · simp only [Bool.not_eq_false', List.any_eq_true]
      by_contra hnone
      have hall : (decodeWordList (f x)).all (P x) = true := by
        rw [List.all_eq_true]
        intro w hw
        by_contra hnw
        exact hnone ⟨w, hw, by simp [Bool.eq_false_iff.mpr hnw]⟩
      rw [hall] at h; cases h
    · simp only [Bool.not_eq_true', Bool.eq_false_iff]
      intro hany
      rcases List.any_eq_true.mp hany with ⟨w, hw, hnw⟩
      have := (List.all_eq_true.mp h) w hw
      simp [this] at hnw

/-! ## Section 2: Monotone `k`-tt Jump-Pruning Engine (`ol93_monotone_btt_prune`) -/

/-- Evaluate a `k`-tt formula `(queries, ttGen)` on instance `z` under a partial oracle
`σ = pairWord posList negList` (queries in `posList` answer `true`, all others answer `false`). -/
def evalTTUnder (k : Nat) (queries : Fin k → Word → Word) (ttGen : Word → Word)
    (σ z : Word) : Bool :=
  evalTTWord k (ttGen z) (fun i => memWordList (queries i z) (fstWord σ))

/-- Helper: extracting bit `natOfBits bs` from `tt` is computable in `CorePolyTimeFn` by finite
branching on `k` bits. -/
theorem core_evalTTWord (k : Nat) {ftt : Word → Word} {fb : Fin k → Word → Bool}
    (htt : CorePolyTimeFn ftt) (hb : ∀ i : Fin k, InP (fb i)) :
    InP (fun x => evalTTWord k (ftt x) (fun i => fb i x)) := by
  have hbit : ∀ j : Nat, InP (fun x => (ftt x).getD j false) := by
    intro j
    have hdrop : CorePolyTimeFn (fun x => (ftt x).drop j) := by
      simpa only [List.length_replicate] using core_drop htt (core_const (List.replicate j true))
    exact (core_headBool hdrop).of_eq fun x => by
      dsimp only
      congr 1
      rw [List.getD_eq_getElem?_getD]
      cases h : (ftt x).drop j with
      | nil =>
          have hle : (ftt x).length ≤ j := List.drop_eq_nil_iff.mp h
          rw [List.getElem?_eq_none hle]; rfl
      | cons b _ =>
          have hhd : ((ftt x).drop j).head? = some b := by simp [h]
          rw [List.head?_drop] at hhd; rw [hhd]; rfl
  have hrec : ∀ (n : Nat) (offset : Nat) (gb : Fin n → Word → Bool),
      (∀ i : Fin n, InP (gb i)) →
      InP (fun x => (ftt x).getD (offset + natOfBits (fun i => gb i x)) false) := by
    intro n
    induction n with
    | zero =>
        intro offset _ _
        exact (hbit offset).of_eq fun x => by simp [natOfBits]
    | succ n ih =>
        intro offset gb hgb
        have h1 := ih (offset + 2 ^ n) (fun i => gb i.succ) (fun i => hgb i.succ)
        have h0 := ih offset (fun i => gb i.succ) (fun i => hgb i.succ)
        exact (inP_ite (hgb 0) h1 h0).of_eq fun x => by
          simp only [natOfBits]
          by_cases h0x : gb 0 x = true
          · simp [h0x, Nat.add_assoc]
          · simp [h0x]
  exact (hrec k 0 fb hb).of_eq fun x => by simp [evalTTWord]

/-- `evalTTUnder` is computable in `InP` on `(σ, z)`. -/
theorem inP_evalTTUnder (k : Nat) {queries : Fin k → Word → Word} {ttGen : Word → Word}
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i)) (htt : CorePolyTimeFn ttGen) :
    InP (fun p => evalTTUnder k queries ttGen (fstWord p) (sndWord p)) :=
  core_evalTTWord k (core_comp htt core_snd)
    (fun i => core_memWordList (core_comp (hq i) core_snd) (core_fst_of core_fst))

/-- List of queries of `(queries, z)` not yet assigned in `σ = pairWord posList negList`. -/
def unfixedQueries (k : Nat) (queries : Fin k → Word → Word) (σ z : Word) : List Word :=
  ((List.finRange k).map (fun i => queries i z)).filter (fun q =>
    !memWordList q (fstWord σ) && !memWordList q (sndWord σ))

/-- Encoded `unfixedQueries` is computable in `CorePolyTimeFn` on `(σ, z)`. -/
theorem core_unfixedQueries (k : Nat) {queries : Fin k → Word → Word}
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i)) :
    CorePolyTimeFn (fun p =>
      encodeWordList (unfixedQueries k queries (fstWord p) (sndWord p))) := by
  have hall : ∀ (n : Nat) (qs : Fin n → Word → Word), (∀ i, CorePolyTimeFn (qs i)) →
      CorePolyTimeFn (fun p =>
        encodeWordList (((List.finRange n).map (fun i => qs i (sndWord p))).filter
          (fun q => !memWordList q (fstWord (fstWord p)) && !memWordList q (sndWord (fstWord p))))) := by
    intro n
    induction n with
    | zero => intro _ _; exact core_const []
    | succ n ih =>
        intro qs hqs
        have htail := ih (fun i => qs i.succ) (fun i => hqs i.succ)
        have hq0 := core_comp (hqs 0) core_snd
        have hcond : InP (fun p =>
            !memWordList (qs 0 (sndWord p)) (fstWord (fstWord p)) &&
            !memWordList (qs 0 (sndWord p)) (sndWord (fstWord p))) :=
          inP_and (inP_not (core_memWordList hq0 (core_fst_of core_fst)))
            (inP_not (core_memWordList hq0 (core_snd_of core_fst)))
        exact (core_iteBool hcond (core_pair hq0 htail) htail).of_eq fun p => by
          simp only [List.finRange_succ, List.map_cons, List.map_map, List.filter_cons]
          cases (!memWordList (qs 0 (sndWord p)) (fstWord (fstWord p)) &&
              !memWordList (qs 0 (sndWord p)) (sndWord (fstWord p))) <;> rfl
  exact hall k queries hq

/-- Soundness of `evalTTUnder` when `σ` is consistent with `S` and no unfixed query of `z` lies in `S`. -/
theorem evalTTUnder_eq_true_oracle {k : Nat} {queries : Fin k → Word → Word} {ttGen : Word → Word}
    {S : Lang} {σ z : Word}
    (hPos : ∀ q ∈ decodeWordList (fstWord σ), S q = true)
    (hNeg : ∀ q ∈ decodeWordList (sndWord σ), S q = false)
    (hUnf : ∀ q ∈ unfixedQueries k queries σ z, S q = false) :
    evalTTUnder k queries ttGen σ z = evalTTWord k (ttGen z) (fun i => S (queries i z)) := by
  unfold evalTTUnder evalTTWord
  congr 2
  funext i
  by_cases hp : memWordList (queries i z) (fstWord σ) = true
  · rw [hp]
    exact (hPos _ (List.contains_iff_mem.mp hp)).symm
  · have hpf : memWordList (queries i z) (fstWord σ) = false := Bool.eq_false_iff.mpr hp
    rw [hpf]
    by_cases hn : memWordList (queries i z) (sndWord σ) = true
    · exact (hNeg _ (List.contains_iff_mem.mp hn)).symm
    · have hnf : memWordList (queries i z) (sndWord σ) = false := Bool.eq_false_iff.mpr hn
      have hmem : queries i z ∈ unfixedQueries k queries σ z := by
        simp only [unfixedQueries, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
          Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨i, rfl⟩, hpf, hnf⟩
      exact (hUnf _ hmem).symm

/-- Adding a new query `q` to either `posList` or `negList` strictly decreases the number of
unfixed queries whenever `q ∈ unfixedQueries k queries σ z`. -/
theorem unfixedQueries_card_lt_of_addPos {k : Nat} {queries : Fin k → Word → Word}
    {pos neg : List Word} {q z : Word}
    (hq : q ∈ unfixedQueries k queries (pairWord (encodeWordList pos) (encodeWordList neg)) z) :
    (unfixedQueries k queries (pairWord (encodeWordList (q :: pos)) (encodeWordList neg)) z).length <
      (unfixedQueries k queries (pairWord (encodeWordList pos) (encodeWordList neg)) z).length := by
  have hsub : ∀ l : List Word, (q ∈ l.filter (fun w =>
        !memWordList w (encodeWordList pos) && !memWordList w (encodeWordList neg))) →
      (l.filter (fun w =>
        !memWordList w (encodeWordList (q :: pos)) && !memWordList w (encodeWordList neg))).length <
      (l.filter (fun w =>
        !memWordList w (encodeWordList pos) && !memWordList w (encodeWordList neg))).length := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a as ih =>
        intro hmem
        have hle : ∀ bs : List Word,
            (bs.filter (fun w =>
              !memWordList w (encodeWordList (q :: pos)) && !memWordList w (encodeWordList neg))).length ≤
            (bs.filter (fun w =>
              !memWordList w (encodeWordList pos) && !memWordList w (encodeWordList neg))).length := by
          intro bs; induction bs with
          | nil => exact le_refl 0
          | cons b bs ihb =>
              simp only [List.filter_cons]
              have himp : (!memWordList b (encodeWordList (q :: pos)) &&
                  !memWordList b (encodeWordList neg)) = true →
                  (!memWordList b (encodeWordList pos) && !memWordList b (encodeWordList neg)) = true := by
                simp only [memWordList, decodeWordList_encodeWordList, List.contains_cons,
                  Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
                intro ⟨⟨_, h2⟩, h3⟩; exact ⟨h2, h3⟩
              cases h1 : (!memWordList b (encodeWordList (q :: pos)) && !memWordList b (encodeWordList neg))
              · cases (!memWordList b (encodeWordList pos) && !memWordList b (encodeWordList neg)) <;>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
              · have h2 := himp h1
                simp only [h2, ↓reduceIte, List.length_cons]; omega
        simp only [List.filter_cons]
        by_cases haq : a = q
        · subst haq
          have hp : (!memWordList a (encodeWordList pos) && !memWordList a (encodeWordList neg)) = true := by
            rcases List.mem_filter.mp hmem with ⟨_, hok⟩; exact hok
          have hq_in : (!memWordList a (encodeWordList (a :: pos)) && !memWordList a (encodeWordList neg)) = false := by
            simp [memWordList, decodeWordList_encodeWordList]
          simp only [hp, hq_in, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          have := hle as; omega
        · have hmem_as : q ∈ as.filter (fun w =>
              !memWordList w (encodeWordList pos) && !memWordList w (encodeWordList neg)) := by
            rcases List.mem_filter.mp hmem with ⟨hm, hok⟩
            rcases List.mem_cons.mp hm with rfl | hma
            · exact absurd rfl haq
            · exact List.mem_filter.mpr ⟨hma, hok⟩
          have hih := ih hmem_as
          have hsame : memWordList a (encodeWordList (q :: pos)) = memWordList a (encodeWordList pos) := by
            simp only [memWordList, decodeWordList_encodeWordList, List.contains_cons,
              beq_false_of_ne haq, Bool.false_or]
          rw [hsame]
          cases (!memWordList a (encodeWordList pos) && !memWordList a (encodeWordList neg))
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
          · simp only [↓reduceIte, List.length_cons]; omega
  simpa only [unfixedQueries, fstWord_pairWord, sndWord_pairWord] using
    hsub ((List.finRange k).map (fun i => queries i z))
      (by simpa only [unfixedQueries, fstWord_pairWord, sndWord_pairWord] using hq)

/-- Symmetric strict decrease of `unfixedQueries` count when adding `q` to `negList`. -/
theorem unfixedQueries_card_lt_of_addNeg {k : Nat} {queries : Fin k → Word → Word}
    {pos neg : List Word} {q z : Word}
    (hq : q ∈ unfixedQueries k queries (pairWord (encodeWordList pos) (encodeWordList neg)) z) :
    (unfixedQueries k queries (pairWord (encodeWordList pos) (encodeWordList (q :: neg))) z).length <
      (unfixedQueries k queries (pairWord (encodeWordList pos) (encodeWordList neg)) z).length := by
  have hswap : ∀ (a b : List Word),
      unfixedQueries k queries (pairWord (encodeWordList a) (encodeWordList b)) z =
        unfixedQueries k queries (pairWord (encodeWordList b) (encodeWordList a)) z := by
    intro a b
    unfold unfixedQueries
    simp only [fstWord_pairWord, sndWord_pairWord]
    congr 1; funext w; rw [Bool.and_comm]
  rw [hswap pos (q :: neg), hswap pos neg]
  exact unfixedQueries_card_lt_of_addPos (by rwa [← hswap pos neg])

/-- Pigeonhole on `B + 1` pairwise-disjoint query sets against a `B`-sparse oracle `S`:
at least one element has ALL of its queries outside `S`. -/
theorem exists_disjoint_all_not_in_S {α : Type} {S : Lang} {B : Nat}
    (Sfin : Finset Word) (hSfin : Sfin.card ≤ B)
    (hSmem : ∀ q : Word, S q = true → q.length ≤ B → q ∈ Sfin)
    {xs : List α} {Q : α → List Word}
    (hlen : B + 1 ≤ xs.length)
    (hQlen : ∀ a ∈ xs, ∀ q ∈ Q a, q.length ≤ B)
    (hdisj : xs.Pairwise (fun a b => ∀ q ∈ Q a, q ∉ Q b)) :
    ∃ a ∈ xs, ∀ q ∈ Q a, S q = false := by
  by_contra hall
  push Not at hall
  have heach : ∀ i : Fin xs.length, ∃ q ∈ Q (xs[i.val]'i.isLt), S q = true := by
    intro i
    have hmem : xs[i.val]'i.isLt ∈ xs := List.getElem_mem i.isLt
    rcases hall (xs[i.val]'i.isLt) hmem with ⟨q, hq, hSq⟩
    exact ⟨q, hq, Bool.eq_true_of_not_eq_false hSq⟩
  choose f hfQ hfS using heach
  have hfin_mem : ∀ i : Fin xs.length, f i ∈ Sfin := fun i =>
    hSmem (f i) (hfS i) (hQlen _ (List.getElem_mem i.isLt) _ (hfQ i))
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hpair := (List.pairwise_iff_getElem.mp hdisj) i.val j.val i.isLt j.isLt hlt
      exact hpair (f i) (hfQ i) (heq ▸ hfQ j)
    · have hpair := (List.pairwise_iff_getElem.mp hdisj) j.val i.val j.isLt i.isLt hgt
      exact hpair (f j) (hfQ j) (heq.symm ▸ hfQ i)
  have hcard : (Finset.univ.image f).card ≤ Sfin.card :=
    Finset.card_le_card fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩; exact hfin_mem i
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Strict lexicographic ordering is transitive on equal-length words. -/
theorem lexLtWord_trans {u v w : Word} (h1 : u.length = v.length) (h2 : v.length = w.length)
    (huv : lexLtWord u v = true) (hvw : lexLtWord v w = true) :
    lexLtWord u w = true := by
  rw [lexLtWord_iff_natOfWord_lt h1] at huv
  rw [lexLtWord_iff_natOfWord_lt h2] at hvw
  exact (lexLtWord_iff_natOfWord_lt (h1.trans h2)).mpr (lt_trans huv hvw)

/-- Strict lexicographic ordering is irreflexive on equal-length words. -/
theorem lexLtWord_irrefl (u : Word) : lexLtWord u u = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [lexLtWord_iff_natOfWord_lt rfl] at h
  exact Nat.lt_irrefl _ h

/-- Non-strict lexicographic ordering is reflexive on any word. -/
theorem lexLeWord_refl (u : Word) : lexLeWord u u = true := by
  simp [lexLeWord]

/-- For a strictly lex-sorted list `xs` of equal-length words, `xs.Nodup` holds. -/
theorem nodup_of_pairwise_lexLt {xs : List Word} (h : xs.Pairwise (fun u v => lexLtWord u v = true)) :
    xs.Nodup :=
  h.imp fun huv heq => by subst heq; rw [lexLtWord_irrefl] at huv; cases huv

/-- Greedy maximal pairwise-disjoint query pack capped at `cap` elements. -/
private def greedyPackStep (k : Nat) (queries : Fin k → Word → Word) (mkInst : Word → Word → Word)
    (capFn : Word → Nat) (_ : Bool) (acc ctx : Word) : Word :=
  let x := fstWord (fstWord ctx)
  let σ := sndWord (fstWord ctx)
  let rem := fstWord acc
  let pu := sndWord acc
  let pack := fstWord pu
  let used := sndWord pu
  if !isPairWord rem then acc
  else
    let u := fstWord rem
    let rest := sndWord rem
    let uq := unfixedQueries k queries σ (mkInst x u)
    let shares := uq.any (fun q => memWordList q used)
    if (decodeWordList pack).length < capFn x && !uq.isEmpty && !shares then
      pairWord rest (pairWord (pairWord u pack) (encodeWordList (uq ++ decodeWordList used)))
    else
      pairWord rest pu

/-- Run greedy maximal disjoint query pack on `ctx = pairWord (pairWord x σ) cands`, returning
`(pack, usedU)` where `pack` is in the original order of `cands`. -/
def greedyDisjointPack (k : Nat) (queries : Fin k → Word → Word) (mkInst : Word → Word → Word)
    (capFn : Word → Nat) (ctx : Word) : Word :=
  let cands := sndWord ctx
  let res := cands.foldl (fun acc b => greedyPackStep k queries mkInst capFn b acc ctx)
    (pairWord cands (pairWord [] []))
  let pu := sndWord res
  pairWord (encodeWordList (decodeWordList (fstWord pu)).reverse) (sndWord pu)

/-- `decodeWordListAux` is independent of fuel once `z.length ≤ fuel`. -/
theorem decodeWordListAux_eq_of_le {f1 f2 : Nat} {z : Word}
    (hz1 : z.length ≤ f1) (hz2 : z.length ≤ f2) :
    decodeWordListAux f1 z = decodeWordListAux f2 z := by
  induction f1 generalizing f2 z with
  | zero =>
      have hz : z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hz1)
      subst hz
      cases f2 with
      | zero => rfl
      | succ f2' =>
          unfold decodeWordListAux
          have hnone : unpairWord [] = none := by
            cases h : unpairWord [] with
            | none => rfl
            | some pr =>
                exfalso
                have hp := isPairWord_iff.mp (isPairWord_iff.mpr ⟨pr.1, pr.2, h⟩)
                have hq : pairWord (fstWord []) (sndWord []) = [] := by
                  simpa only [isPairWord, beq_iff_eq] using isPairWord_iff.mpr ⟨pr.1, pr.2, h⟩
                have := pairWord_length (fstWord []) (sndWord [])
                rw [hq] at this; simp at this
          simp [hnone]
  | succ f1' ih1 =>
      cases f2 with
      | zero =>
          have hz : z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hz2)
          subst hz
          unfold decodeWordListAux
          have hnone : unpairWord [] = none := by
            cases h : unpairWord [] with
            | none => rfl
            | some pr =>
                exfalso
                have hq : pairWord (fstWord []) (sndWord []) = [] := by
                  simpa only [isPairWord, beq_iff_eq] using isPairWord_iff.mpr ⟨pr.1, pr.2, h⟩
                have := pairWord_length (fstWord []) (sndWord [])
                rw [hq] at this; simp at this
          simp [hnone]
      | succ f2' =>
          unfold decodeWordListAux
          cases hupz : unpairWord z with
          | none => rfl
          | some prz =>
              have hpz := isPairWord_iff.mpr ⟨prz.1, prz.2, hupz⟩
              have hqz : pairWord prz.1 prz.2 = z := by
                have hfstz : fstWord z = prz.1 := by simp [fstWord, hupz]
                have hsndz : sndWord z = prz.2 := by simp [sndWord, hupz]
                have hq : pairWord (fstWord z) (sndWord z) = z := by
                  simpa only [isPairWord, beq_iff_eq] using hpz
                rwa [hfstz, hsndz] at hq
              rw [← hqz, pairWord_length] at hz1 hz2
              dsimp only
              congr 1; exact ih1 (by omega) (by omega)

/-- Decoding a cons cell `pairWord u pack` yields `u :: decodeWordList pack`. -/
theorem decodeWordList_pairWord (u pack : Word) :
    decodeWordList (pairWord u pack) = u :: decodeWordList pack := by
  unfold decodeWordList
  have hlen : (pairWord u pack).length = 2 * u.length + pack.length + 1 := pairWord_length u pack
  rw [hlen]
  simp only [decodeWordListAux, unpairWord_pairWord]
  congr 1
  exact decodeWordListAux_eq_of_le (by omega) (le_refl _)

/-- Uniform polynomial output-length bound across a finite family of `CorePolyTimeFn` functions. -/
theorem exists_poly_bound_fin {n : Nat} {qs : Fin n → Word → Word}
    (hqs : ∀ i : Fin n, CorePolyTimeFn (qs i)) :
    ∃ cq dq : Nat, ∀ (z : Word) (i : Fin n), (qs i z).length ≤ cq * (z.length + 1) ^ dq := by
  induction n with
  | zero => exact ⟨0, 0, fun _ i => Fin.elim0 i⟩
  | succ n ih =>
      rcases hqs 0 with ⟨w0⟩
      rcases ih (fun i => hqs i.succ) with ⟨c1, d1, h1⟩
      refine ⟨w0.coeff + c1, max w0.deg d1, fun z i => ?_⟩
      cases i using Fin.cases with
      | zero =>
          have h := w0.len_le z
          have hp := Nat.pow_le_pow_right (Nat.succ_pos z.length) (le_max_left w0.deg d1)
          have hm := Nat.mul_le_mul_left w0.coeff hp
          have hadd : w0.coeff * (z.length + 1) ^ max w0.deg d1 ≤
              (w0.coeff + c1) * (z.length + 1) ^ max w0.deg d1 :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          exact le_trans h (le_trans hm hadd)
      | succ j =>
          have h := h1 z j
          have hp := Nat.pow_le_pow_right (Nat.succ_pos z.length) (le_max_right w0.deg d1)
          have hm := Nat.mul_le_mul_left c1 hp
          have hadd : c1 * (z.length + 1) ^ max w0.deg d1 ≤
              (w0.coeff + c1) * (z.length + 1) ^ max w0.deg d1 :=
            Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          exact le_trans h (le_trans hm hadd)

private theorem core_greedyPackStep (k : Nat) {queries : Fin k → Word → Word}
    {mkInst : Word → Word → Word} (capP : PolyExpr)
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun p =>
      greedyPackStep k queries mkInst (fun x => capP.eval x.length)
        ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc := core_fst_of core_snd
  have hctx := core_snd_of core_snd
  have hx := core_fst_of (core_fst_of hctx)
  have hσ := core_snd_of (core_fst_of hctx)
  have hrem := core_fst_of hacc
  have hpu := core_snd_of hacc
  have hpack := core_fst_of hpu
  have hused := core_snd_of hpu
  have hisP : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrem
  have hu := core_fst_of hrem
  have hinst : CorePolyTimeFn (fun p =>
      mkInst (fstWord (fstWord (sndWord (sndWord p)))) (fstWord (fstWord (fstWord (sndWord p))))) :=
    (core_comp hmk (core_pair hx hu)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have huq : CorePolyTimeFn (fun p =>
      encodeWordList (unfixedQueries k queries (sndWord (fstWord (sndWord (sndWord p))))
        (mkInst (fstWord (fstWord (sndWord (sndWord p))))
          (fstWord (fstWord (fstWord (sndWord p))))))) :=
    (core_comp (core_unfixedQueries k hq) (core_pair hσ hinst)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have husedFst : CorePolyTimeFn (fun pq => sndWord (sndWord (fstWord (sndWord (fstWord pq))))) :=
    core_snd_of (core_snd_of (core_fst_of (core_snd_of core_fst)))
  have hshares : InP (fun p =>
      (unfixedQueries k queries (sndWord (fstWord (sndWord (sndWord p))))
        (mkInst (fstWord (fstWord (sndWord (sndWord p))))
          (fstWord (fstWord (fstWord (sndWord p)))))).any
        (fun q => memWordList q (sndWord (sndWord (fstWord (sndWord p)))))) :=
    (inP_anyWordList (P := fun p q => memWordList q (sndWord (sndWord (fstWord (sndWord p))))) huq
      (core_memWordList core_snd husedFst)).of_eq fun p => by
      simp only [decodeWordList_encodeWordList]
  have hpackLen := core_lenWordList hpack
  have hcapBud := core_polyExpr_of capP hx
  have hltCap : InP (fun p =>
      (decodeWordList (fstWord (sndWord (fstWord (sndWord p))))).length <
        capP.eval (fstWord (fstWord (sndWord (sndWord p)))).length) :=
    (inP_lenLe (core_consBit_of hpackLen true) hcapBud).of_eq fun p => by
      simp only [List.length_cons, List.length_replicate]
      apply Bool.eq_iff_iff.mpr; simp
  have hnonEmpty : InP (fun p =>
      !(unfixedQueries k queries (sndWord (fstWord (sndWord (sndWord p))))
        (mkInst (fstWord (fstWord (sndWord (sndWord p))))
          (fstWord (fstWord (fstWord (sndWord p)))))).isEmpty) :=
    (inP_nonEmptyWordList huq).of_eq fun p => by rw [decodeWordList_encodeWordList]
  have htakeCond := inP_and (inP_and hltCap hnonEmpty) (inP_not hshares)
  have hnewUsed := (core_appendWordList huq hused).of_eq fun p => by
    rw [decodeWordList_encodeWordList]
  exact (core_iteBool (core_notBool hisP) hacc
    (core_iteBool htakeCond
      (core_pair (core_snd_of hrem) (core_pair (core_pair hu hpack) hnewUsed))
      (core_pair (core_snd_of hrem) hpu))).of_eq fun p => by
    simp only [greedyPackStep, Bool.and_assoc]

/-- `greedyDisjointPack` lies in `CorePolyTimeFn` when `capFn` is given by a `PolyExpr`. -/
theorem core_greedyDisjointPack (k : Nat) {queries : Fin k → Word → Word}
    {mkInst : Word → Word → Word} (capP : PolyExpr)
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p))) :
    CorePolyTimeFn (greedyDisjointPack k queries mkInst (fun x => capP.eval x.length)) := by
  have hstep := core_greedyPackStep k capP hq hmk
  have hmaxQ : ∃ cq dq : Nat, ∀ (x u : Word), ∀ i : Fin k,
      (queries i (mkInst x u)).length ≤ cq * ((pairWord x u).length + 1) ^ dq := by
    rcases hmk with ⟨wmk⟩
    rcases exists_poly_bound_fin hq with ⟨cq0, dq0, hq0⟩
    refine ⟨cq0 * (wmk.coeff + 1) ^ dq0, wmk.deg * dq0, fun x u i => ?_⟩
    have h1 := hq0 (mkInst x u) i
    have h2 : (mkInst x u).length ≤ wmk.coeff * ((pairWord x u).length + 1) ^ wmk.deg := by
      simpa only [fstWord_pairWord, sndWord_pairWord] using wmk.len_le (pairWord x u)
    have h3 : (mkInst x u).length + 1 ≤ (wmk.coeff + 1) * ((pairWord x u).length + 1) ^ wmk.deg := by
      have hp : 1 ≤ ((pairWord x u).length + 1) ^ wmk.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc (queries i (mkInst x u)).length
        ≤ cq0 * ((mkInst x u).length + 1) ^ dq0 := h1
      _ ≤ cq0 * ((wmk.coeff + 1) * ((pairWord x u).length + 1) ^ wmk.deg) ^ dq0 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = cq0 * (wmk.coeff + 1) ^ dq0 * ((pairWord x u).length + 1) ^ (wmk.deg * dq0) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  rcases hmaxQ with ⟨cq, dq, hqLen⟩
  rcases capP.exists_dom with ⟨cc, dc, hcapDom⟩
  let dB := dc + dq + 1
  let cB := 10 + 4 * cc * k * (2 * cq * 4 ^ dq + 1)
  have hloop := core_loopBits_bounded core_snd (core_pair core_snd (core_pair (core_const []) (core_const [])))
    hstep
    (fun ctx acc => ∃ rem pack used, acc = pairWord rem (pairWord pack used) ∧
      rem.length + pack.length ≤ (sndWord ctx).length ∧
      (decodeWordList pack).length ≤ capP.eval (fstWord (fstWord ctx)).length ∧
      used.length ≤ (decodeWordList pack).length * k *
        (2 * (cq * (4 * (ctx.length + 1)) ^ dq) + 1)) cB dB
    (fun ctx => ⟨sndWord ctx, [], [], rfl, by simp, Nat.zero_le _, by simp [decodeWordList]⟩)
    (fun ctx _ acc ⟨rem, pack, used, hacc_eq, hrp, hplen, hulen⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (ctx.length + 1) ^ dB := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow1 : ctx.length + 1 ≤ (ctx.length + 1) ^ dB := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos ctx.length) (show 1 ≤ dB by omega)
      have hsnd_le : (sndWord ctx).length ≤ (ctx.length + 1) ^ dB :=
        le_trans (sndWord_length_le ctx) (by omega)
      have hx_le : (fstWord (fstWord ctx)).length ≤ ctx.length :=
        le_trans (fstWord_length_le _) (fstWord_length_le _)
      have hcap_le : capP.eval (fstWord (fstWord ctx)).length ≤ cc * (ctx.length + 1) ^ dc :=
        le_trans (capP.mono hx_le) (hcapDom ctx.length)
      have hused_b : used.length ≤
          cc * k * (2 * cq * 4 ^ dq + 1) * (ctx.length + 1) ^ dB := by
        have hqpow : (4 * (ctx.length + 1)) ^ dq = 4 ^ dq * (ctx.length + 1) ^ dq := Nat.mul_pow _ _ _
        have h1dq : 1 ≤ (ctx.length + 1) ^ dq := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hinner : 2 * (cq * (4 * (ctx.length + 1)) ^ dq) + 1 ≤
            (2 * cq * 4 ^ dq + 1) * (ctx.length + 1) ^ dq := by
          rw [hqpow]
          have heq : (2 * cq * 4 ^ dq + 1) * (ctx.length + 1) ^ dq =
              2 * (cq * (4 ^ dq * (ctx.length + 1) ^ dq)) + (ctx.length + 1) ^ dq := by ring
          omega
        have hpk : (decodeWordList pack).length * k ≤ cc * (ctx.length + 1) ^ dc * k :=
          Nat.mul_le_mul_right k (le_trans hplen hcap_le)
        calc used.length
            ≤ (decodeWordList pack).length * k * (2 * (cq * (4 * (ctx.length + 1)) ^ dq) + 1) := hulen
          _ ≤ (cc * (ctx.length + 1) ^ dc * k) * ((2 * cq * 4 ^ dq + 1) * (ctx.length + 1) ^ dq) :=
              Nat.mul_le_mul hpk hinner
          _ = cc * k * (2 * cq * 4 ^ dq + 1) * (ctx.length + 1) ^ (dc + dq) := by
              rw [Nat.pow_add]; ring
          _ ≤ cc * k * (2 * cq * 4 ^ dq + 1) * (ctx.length + 1) ^ dB :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      refine ⟨by
        rw [pairWord_length, pairWord_length]
        dsimp only [cB]
        have : (10 + 4 * cc * k * (2 * cq * 4 ^ dq + 1)) * (ctx.length + 1) ^ dB =
            10 * (ctx.length + 1) ^ dB +
            4 * (cc * k * (2 * cq * 4 ^ dq + 1) * (ctx.length + 1) ^ dB) := by ring
        omega, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          exact ⟨rem, pack, used,
            by simp [greedyPackStep, fstWord_pairWord, hnp], hrp, hplen, hulen⟩
      | some pr =>
          rcases pr with ⟨u, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨u, rest, hup⟩
          have hfst : fstWord rem = u := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hpeq : pairWord u rest = rem := by
            have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rwa [hfst, hsnd] at hq
          have hrem_len : rem.length = 2 * u.length + rest.length + 1 := by
            rw [← hpeq, pairWord_length]
          simp only [greedyPackStep, fstWord_pairWord, sndWord_pairWord, hp, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hfst, hsnd]
          split_ifs with hcond
          · have hlt : (decodeWordList pack).length < capP.eval (fstWord (fstWord ctx)).length := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.1
            have hpack_dec : (decodeWordList (pairWord u pack)).length = (decodeWordList pack).length + 1 := by
              rw [decodeWordList_pairWord, List.length_cons]
            refine ⟨rest, pairWord u pack, _, rfl,
              by rw [pairWord_length]; omega, by omega, ?_⟩
            rw [hpack_dec, encodeWordList_append_length]
            have hu_le : u.length ≤ ctx.length := by
              have := sndWord_length_le ctx; omega
            have hpu_len : (pairWord (fstWord (fstWord ctx)) u).length + 1 ≤ 4 * (ctx.length + 1) := by
              rw [pairWord_length]; omega
            have huq_len : (encodeWordList (unfixedQueries k queries (sndWord (fstWord ctx))
                (mkInst (fstWord (fstWord ctx)) u))).length ≤
                k * (2 * (cq * (4 * (ctx.length + 1)) ^ dq) + 1) := by
              have hle1 := encodeWordList_length_le_of_bound
                (unfixedQueries k queries (sndWord (fstWord ctx)) (mkInst (fstWord (fstWord ctx)) u))
                (cq * (4 * (ctx.length + 1)) ^ dq) (fun q hqm => by
                  simp only [unfixedQueries, List.mem_filter, List.mem_map, List.mem_finRange,
                    true_and] at hqm
                  rcases hqm.1 with ⟨i, rfl⟩
                  exact le_trans (hqLen (fstWord (fstWord ctx)) u i)
                    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpu_len _)))
              have hcnt : (unfixedQueries k queries (sndWord (fstWord ctx))
                  (mkInst (fstWord (fstWord ctx)) u)).length ≤ k := by
                calc (unfixedQueries k queries (sndWord (fstWord ctx))
                      (mkInst (fstWord (fstWord ctx)) u)).length
                    ≤ ((List.finRange k).map (fun i => queries i (mkInst (fstWord (fstWord ctx)) u))).length :=
                      List.length_filter_le _ _
                  _ = k := by simp
              exact le_trans hle1 (Nat.mul_le_mul_right _ hcnt)
            have hdec_le : (encodeWordList (decodeWordList used)).length ≤ used.length :=
              decodeWordListAux_encode_length_le used.length used
            have hadd_mul : ((decodeWordList pack).length + 1) * k *
                (2 * (cq * (4 * (ctx.length + 1)) ^ dq) + 1) =
                (decodeWordList pack).length * k * (2 * (cq * (4 * (ctx.length + 1)) ^ dq) + 1) +
                k * (2 * (cq * (4 * (ctx.length + 1)) ^ dq) + 1) := by ring
            omega
          · exact ⟨rest, pack, used, rfl, by omega, hplen, hulen⟩)
  exact (core_pair (core_revWordList (core_fst_of (core_snd_of hloop)))
    (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

/-- Helper: `lexLeWord` is transitive on equal-length words. -/
theorem lexLeWord_trans {u v w : Word} (h1 : u.length = v.length) (h2 : v.length = w.length)
    (huv : lexLeWord u v = true) (hvw : lexLeWord v w = true) :
    lexLeWord u w = true := by
  simp only [lexLeWord, Bool.or_eq_true, beq_iff_eq] at huv hvw ⊢
  rcases huv with hlt1 | rfl
  · rcases hvw with hlt2 | rfl
    · exact Or.inl (lexLtWord_trans h1 h2 hlt1 hlt2)
    · exact Or.inl hlt1
  · exact hvw

/-- Helper: `lexLtWord u v = true` implies `lexLeWord v u = false` on equal-length words. -/
theorem lexLeWord_false_of_lexLtWord {u v : Word} (h : u.length = v.length)
    (hlt : lexLtWord u v = true) : lexLeWord v u = false := by
  rw [Bool.eq_false_iff]
  intro hle
  simp only [lexLeWord, Bool.or_eq_true, beq_iff_eq] at hle
  rcases hle with hlt' | rfl
  · have := lexLtWord_trans h h.symm hlt hlt'
    rw [lexLtWord_irrefl] at this; cases this
  · rw [lexLtWord_irrefl] at hlt; cases hlt

/-- Helper: trichotomy on equal-length words for `lexLtWord` / `lexLeWord`. -/
theorem lexLtWord_or_lexLeWord {u v : Word} (h : u.length = v.length) :
    lexLtWord u v = true ∨ lexLeWord v u = true := by
  by_cases hlt : natOfWord u < natOfWord v
  · exact Or.inl ((lexLtWord_iff_natOfWord_lt h).mpr hlt)
  · right
    simp only [lexLeWord, Bool.or_eq_true, beq_iff_eq]
    by_cases heq : natOfWord v = natOfWord u
    · right
      calc v = wordOfFin u.length (finOfWord u.length v h.symm) := (wordOfFin_finOfWord _ _ _).symm
        _ = wordOfFin u.length (finOfWord u.length u rfl) := congrArg _ (Fin.ext heq)
        _ = u := wordOfFin_finOfWord _ _ _
    · left
      exact (lexLtWord_iff_natOfWord_lt h.symm).mpr (by omega)

/-- Helper: `List.Pairwise` with a symmetric relation is preserved by `List.reverse`. -/
theorem pairwise_reverse_of_symm {α : Type} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List α} (h : l.Pairwise R) :
    l.reverse.Pairwise R := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rcases List.pairwise_cons.mp h with ⟨ha, has⟩
      rw [List.reverse_cons, List.pairwise_append]
      refine ⟨ih has, List.pairwise_singleton _ _, fun b hb c hc => ?_⟩
      simp only [List.mem_singleton] at hc; subst hc
      exact hsym _ _ (ha b (List.mem_reverse.mp hb))

/-- Helper: `List.Nodup` list whose elements all appear in `ys` has length `≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  have hcard : xs.toFinset.card ≤ ys.toFinset.card :=
    Finset.card_le_card fun a ha =>
      List.mem_toFinset.mpr (hsub a (List.mem_toFinset.mp ha))
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact le_trans hcard (List.toFinset_card_le ys)

/-- Exact specification of `greedyDisjointPack`: returns `(packEnc, usedEnc)` where `pack` is a
sublist of `cands` of length `≤ capFn x` with nonempty pairwise-disjoint `unfixedQueries`,
`used` is their union of length `≤ pack.length * k`, and if `pack.length < capFn x` then every
element of `cands` with nonempty `unfixedQueries` shares a query with `used`. -/
theorem greedyDisjointPack_spec (k : Nat) (queries : Fin k → Word → Word)
    (mkInst : Word → Word → Word) (capFn : Word → Nat) (x σ cands : Word) :
    let ctx := pairWord (pairWord x σ) cands
    let res := greedyDisjointPack k queries mkInst capFn ctx
    let pack := decodeWordList (fstWord res)
    let used := decodeWordList (sndWord res)
    pack.Sublist (decodeWordList cands) ∧
    pack.length ≤ capFn x ∧
    (∀ u ∈ pack, (unfixedQueries k queries σ (mkInst x u)).isEmpty = false) ∧
    pack.Pairwise (fun u v =>
      ∀ q ∈ unfixedQueries k queries σ (mkInst x u),
        q ∉ unfixedQueries k queries σ (mkInst x v)) ∧
    (∀ q : Word, q ∈ used ↔ ∃ u ∈ pack, q ∈ unfixedQueries k queries σ (mkInst x u)) ∧
    used.length ≤ pack.length * k ∧
    (pack.length < capFn x → ∀ u ∈ decodeWordList cands,
      (unfixedQueries k queries σ (mkInst x u)).isEmpty = false →
      ∃ q ∈ unfixedQueries k queries σ (mkInst x u), q ∈ used) := by
  let ctx := pairWord (pairWord x σ) cands
  let uq : Word → List Word := fun u => unfixedQueries k queries σ (mkInst x u)
  have hfold : ∀ (bs rem packEnc usedEnc : Word),
      rem.length ≤ bs.length →
      (decodeWordList packEnc).length ≤ capFn x →
      (∀ u ∈ decodeWordList packEnc, (uq u).isEmpty = false) →
      (decodeWordList packEnc).Pairwise (fun u v => ∀ q ∈ uq u, q ∉ uq v) →
      (∀ q : Word, q ∈ decodeWordList usedEnc ↔ ∃ u ∈ decodeWordList packEnc, q ∈ uq u) →
      (decodeWordList usedEnc).length ≤ (decodeWordList packEnc).length * k →
      let out := bs.foldl (fun acc b => greedyPackStep k queries mkInst capFn b acc ctx)
        (pairWord rem (pairWord packEnc usedEnc))
      let finalPack := decodeWordList (fstWord (sndWord out))
      let finalUsed := decodeWordList (sndWord (sndWord out))
      (∃ added : List Word, finalPack = added.reverse ++ decodeWordList packEnc ∧
        added.Sublist (decodeWordListAux bs.length rem)) ∧
      finalPack.length ≤ capFn x ∧
      (∀ u ∈ finalPack, (uq u).isEmpty = false) ∧
      finalPack.Pairwise (fun u v => ∀ q ∈ uq u, q ∉ uq v) ∧
      (∀ q : Word, q ∈ finalUsed ↔ ∃ u ∈ finalPack, q ∈ uq u) ∧
      finalUsed.length ≤ finalPack.length * k ∧
      (finalPack.length < capFn x → ∀ u ∈ decodeWordListAux bs.length rem,
        (uq u).isEmpty = false → ∃ q ∈ uq u, q ∈ finalUsed) := by
    intro bs
    induction bs with
    | nil =>
        intro rem packEnc usedEnc hle hcap hne hdisj hused hulen
        have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
        subst hrem
        simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord, List.length_nil,
          decodeWordListAux]
        exact ⟨⟨[], by simp, List.Sublist.slnil⟩, hcap, hne, hdisj, hused, hulen,
          fun _ _ hu => by cases hu⟩
    | cons head bs ih =>
        intro rem packEnc usedEnc hle hcap hne hdisj hused hulen
        simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hup : unpairWord rem with
        | none =>
            have hnp : isPairWord rem = false :=
              Bool.eq_false_iff.mpr fun hb => by
                obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
            have hstay : ∀ cs : Word,
                cs.foldl (fun acc b => greedyPackStep k queries mkInst capFn b acc ctx)
                  (pairWord rem (pairWord packEnc usedEnc)) =
                pairWord rem (pairWord packEnc usedEnc) := by
              intro cs; induction cs with
              | nil => rfl
              | cons c cs ihc =>
                  simp only [List.foldl_cons]
                  rw [show greedyPackStep k queries mkInst capFn c
                      (pairWord rem (pairWord packEnc usedEnc)) ctx =
                      pairWord rem (pairWord packEnc usedEnc) by
                    simp [greedyPackStep, fstWord_pairWord, hnp]]
                  exact ihc
            have hstep0 : greedyPackStep k queries mkInst capFn head
                (pairWord rem (pairWord packEnc usedEnc)) ctx =
                pairWord rem (pairWord packEnc usedEnc) := by
              simp [greedyPackStep, fstWord_pairWord, hnp]
            rw [hstep0, hstay bs]
            simp only [fstWord_pairWord, sndWord_pairWord]
            exact ⟨⟨[], by simp, List.Sublist.slnil⟩, hcap, hne, hdisj, hused, hulen,
              fun _ _ hu => by cases hu⟩
        | some pr =>
            rcases pr with ⟨u, rest⟩
            have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨u, rest, hup⟩
            have hfst : fstWord rem = u := by simp [fstWord, hup]
            have hsnd : sndWord rem = rest := by simp [sndWord, hup]
            have hpeq : pairWord u rest = rem := by
              have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
                simpa only [isPairWord, beq_iff_eq] using hp
              rwa [hfst, hsnd] at hq
            have hrest_le : rest.length ≤ bs.length := by
              rw [← hpeq, pairWord_length, List.length_cons] at hle; omega
            have hstep_eq : greedyPackStep k queries mkInst capFn head
                (pairWord rem (pairWord packEnc usedEnc)) ctx =
              if (decodeWordList packEnc).length < capFn x && !(uq u).isEmpty &&
                  !(uq u).any (fun q => memWordList q usedEnc) then
                pairWord rest (pairWord (pairWord u packEnc)
                  (encodeWordList (uq u ++ decodeWordList usedEnc)))
              else pairWord rest (pairWord packEnc usedEnc) := by
              simp only [greedyPackStep, ctx, uq, fstWord_pairWord, sndWord_pairWord, hp,
                Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfst, hsnd]
            rw [hstep_eq]
            by_cases hcond : ((decodeWordList packEnc).length < capFn x && !(uq u).isEmpty &&
                !(uq u).any (fun q => memWordList q usedEnc)) = true
            · simp only [hcond, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
              rcases hcond with ⟨⟨hlt_cap, hu_ne⟩, hno_share⟩
              have hpack_dec : decodeWordList (pairWord u packEnc) = u :: decodeWordList packEnc :=
                decodeWordList_pairWord u packEnc
              have hused_dec : decodeWordList (encodeWordList (uq u ++ decodeWordList usedEnc)) =
                  uq u ++ decodeWordList usedEnc := decodeWordList_encodeWordList _
              have hdisj' : (decodeWordList (pairWord u packEnc)).Pairwise
                  (fun a b => ∀ q ∈ uq a, q ∉ uq b) := by
                rw [hpack_dec, List.pairwise_cons]
                refine ⟨fun v hv q hqu hqv => ?_, hdisj⟩
                have hq_used : q ∈ decodeWordList usedEnc := (hused q).mpr ⟨v, hv, hqv⟩
                have hmem_b : memWordList q usedEnc = true := List.contains_iff_mem.mpr hq_used
                have hany : (uq u).any (fun w => memWordList w usedEnc) = true :=
                  List.any_eq_true.mpr ⟨q, hqu, hmem_b⟩
                rw [hno_share] at hany; cases hany
              have hused' : ∀ q : Word,
                  q ∈ decodeWordList (encodeWordList (uq u ++ decodeWordList usedEnc)) ↔
                    ∃ v ∈ decodeWordList (pairWord u packEnc), q ∈ uq v := by
                intro q
                rw [hused_dec, hpack_dec, List.mem_append, hused q]
                constructor
                · rintro (h1 | ⟨v, hv, h2⟩)
                  · exact ⟨u, List.mem_cons_self, h1⟩
                  · exact ⟨v, List.mem_cons_of_mem u hv, h2⟩
                · rintro ⟨v, hv, hqv⟩
                  rcases List.mem_cons.mp hv with rfl | hv'
                  · exact Or.inl hqv
                  · exact Or.inr ⟨v, hv', hqv⟩
              have huq_len : (uq u).length ≤ k := by
                calc (uq u).length
                    ≤ ((List.finRange k).map (fun i => queries i (mkInst x u))).length :=
                      List.length_filter_le _ _
                  _ = k := by simp
              have hulen' : (decodeWordList (encodeWordList (uq u ++ decodeWordList usedEnc))).length ≤
                  (decodeWordList (pairWord u packEnc)).length * k := by
                rw [hused_dec, hpack_dec, List.length_append, List.length_cons, Nat.succ_mul]
                omega
              have hrec := ih rest (pairWord u packEnc)
                (encodeWordList (uq u ++ decodeWordList usedEnc)) hrest_le
                (by rw [hpack_dec, List.length_cons]; omega)
                (by rw [hpack_dec]; intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
                    · exact hu_ne
                    · exact hne v hv')
                hdisj' hused' hulen'
              rcases hrec with ⟨⟨added', hfp, hsub'⟩, h1, h2, h3, h4, h5, h6⟩
              refine ⟨⟨u :: added', ?_, List.Sublist.cons_cons u hsub'⟩, h1, h2, h3, h4, h5, ?_⟩
              · rw [hfp, hpack_dec, List.reverse_cons, List.append_assoc, List.singleton_append]
              · intro hlt_fin v hv hvne
                rcases List.mem_cons.mp hv with rfl | hv'
                · obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp hvne)
                  refine ⟨q0, hq0, (h4 q0).mpr ⟨v, ?_, hq0⟩⟩
                  rw [hfp, hpack_dec]; exact List.mem_append_right _ List.mem_cons_self
                · exact h6 hlt_fin v hv' hvne
            · have hcondf : ((decodeWordList packEnc).length < capFn x && !(uq u).isEmpty &&
                  !(uq u).any (fun q => memWordList q usedEnc)) = false :=
                Bool.eq_false_iff.mpr hcond
              simp only [hcondf, Bool.false_eq_true, ↓reduceIte]
              have hrec := ih rest packEnc usedEnc hrest_le hcap hne hdisj hused hulen
              rcases hrec with ⟨⟨added', hfp, hsub'⟩, h1, h2, h3, h4, h5, h6⟩
              refine ⟨⟨added', hfp, List.Sublist.cons u hsub'⟩, h1, h2, h3, h4, h5, ?_⟩
              intro hlt_fin v hv hvne
              rcases List.mem_cons.mp hv with rfl | hv'
              · have hlt_cur : (decodeWordList packEnc).length < capFn x := by
                  have hle_fp : (decodeWordList packEnc).length ≤
                      (decodeWordList (fstWord (sndWord (bs.foldl
                        (fun acc b => greedyPackStep k queries mkInst capFn b acc ctx)
                        (pairWord rest (pairWord packEnc usedEnc)))))).length := by
                    rw [hfp, List.length_append]; omega
                  omega
                have hshare_t : (uq v).any (fun q => memWordList q usedEnc) = true := by
                  by_contra hns
                  have hnsf : (uq v).any (fun q => memWordList q usedEnc) = false :=
                    Bool.eq_false_iff.mpr hns
                  have ht : ((decodeWordList packEnc).length < capFn x && !(uq v).isEmpty &&
                      !(uq v).any (fun q => memWordList q usedEnc)) = true := by
                    simp [hlt_cur, hvne, hnsf]
                  exact hcond ht
                rcases List.any_eq_true.mp hshare_t with ⟨q, hqu, hqmem⟩
                have hq_used : q ∈ decodeWordList usedEnc := List.contains_iff_mem.mp hqmem
                rcases (hused q).mp hq_used with ⟨w, hw, hqw⟩
                exact ⟨q, hqu, (h4 q).mpr ⟨w, by rw [hfp]; exact List.mem_append_right _ hw, hqw⟩⟩
              · exact h6 hlt_fin v hv' hvne
  have hdecNil : decodeWordList [] = [] := rfl
  have hmain := hfold cands cands [] [] (le_refl _) (by rw [hdecNil]; exact Nat.zero_le _)
    (fun _ hu => by rw [hdecNil] at hu; cases hu)
    (by rw [hdecNil]; exact List.Pairwise.nil)
    (fun q => by rw [hdecNil]; simp)
    (by rw [hdecNil]; simp)
  rcases hmain with ⟨⟨added, hfp, hsub⟩, hcap, hne, hdisj, hused, hulen, hmax⟩
  have hfp' : decodeWordList (fstWord (sndWord (cands.foldl
      (fun acc b => greedyPackStep k queries mkInst capFn b acc ctx)
      (pairWord cands (pairWord [] []))))) = added.reverse := by
    rw [hdecNil, List.append_nil] at hfp; exact hfp
  have hres_pack : decodeWordList (fstWord (greedyDisjointPack k queries mkInst capFn ctx)) = added := by
    simp only [greedyDisjointPack, ctx, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList, hfp', List.reverse_reverse]
  have hres_used : decodeWordList (sndWord (greedyDisjointPack k queries mkInst capFn ctx)) =
      decodeWordList (sndWord (sndWord (cands.foldl
        (fun acc b => greedyPackStep k queries mkInst capFn b acc ctx)
        (pairWord cands (pairWord [] []))))) := by
    simp only [greedyDisjointPack, ctx, sndWord_pairWord]
  dsimp only
  rw [show decodeWordList (fstWord (greedyDisjointPack k queries mkInst capFn (pairWord (pairWord x σ) cands))) =
      added from hres_pack,
      show decodeWordList (sndWord (greedyDisjointPack k queries mkInst capFn (pairWord (pairWord x σ) cands))) =
      decodeWordList (sndWord (sndWord (cands.foldl
        (fun acc b => greedyPackStep k queries mkInst capFn b acc ctx)
        (pairWord cands (pairWord [] []))))) from hres_used]
  refine ⟨hsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hfp'] using hcap
  · intro u hu; exact hne u (by rw [hfp']; exact List.mem_reverse.mpr hu)
  · have hsym : ∀ a b : Word, (∀ q ∈ uq a, q ∉ uq b) → (∀ q ∈ uq b, q ∉ uq a) :=
      fun a b h q hqb hqa => h q hqa hqb
    have hr := pairwise_reverse_of_symm hsym (hfp' ▸ hdisj)
    simpa [List.reverse_reverse] using hr
  · intro q
    rw [hused q, hfp']
    exact ⟨fun ⟨u, hu, hqu⟩ => ⟨u, List.mem_reverse.mp hu, hqu⟩,
      fun ⟨u, hu, hqu⟩ => ⟨u, List.mem_reverse.mpr hu, hqu⟩⟩
  · simpa [hfp'] using hulen
  · intro hlt u hu hne_u
    exact hmax (by simpa [hfp'] using hlt) u hu hne_u

/-- Pure cutting core of `shrinkOnce`, taking the precomputed `packEnc` as a separate argument so
`CorePolyTimeFn` composition avoids duplicating `greedyDisjointPack`. -/
private def shrinkOnceCore (k : Nat) (queries : Fin k → Word → Word) (ttGen : Word → Word)
    (mkInst : Word → Word → Word) (BFn : Word → Nat) (x σ cands packEnc : Word) : Word :=
  let B := BFn x
  let pack := decodeWordList packEnc
  if pack.length < 2 * B + 3 then cands
  else
    let packFalse := pack.filter (fun u => !evalTTUnder k queries ttGen σ (mkInst x u))
    let packTrue := pack.filter (fun u => evalTTUnder k queries ttGen σ (mkInst x u))
    if B + 2 ≤ packFalse.length then
      encodeWordList ((decodeWordList cands).filter (fun u => lexLtWord u (packFalse.getD B [])))
    else
      encodeWordList ((decodeWordList cands).filter (fun u => lexLeWord (packTrue.getD 1 []) u))

/-- Single shrink step of `ol93_monotone_btt_prune`: runs `greedyDisjointPack` capped at
`2 * B + 3`; if the pack reaches size `2 * B + 3`, cuts `cands` using `packFalse[B]` or
`packTrue[1]`. -/
private def shrinkOnce (k : Nat) (queries : Fin k → Word → Word) (ttGen : Word → Word)
    (mkInst : Word → Word → Word) (BFn : Word → Nat) (x σ cands : Word) : Word :=
  let ctx := pairWord (pairWord x σ) cands
  let packEnc := fstWord (greedyDisjointPack k queries mkInst (fun w => 2 * BFn w + 3) ctx)
  shrinkOnceCore k queries ttGen mkInst BFn x σ cands packEnc

private theorem core_shrinkOnceCore (k : Nat) {queries : Fin k → Word → Word}
    {ttGen : Word → Word} {mkInst : Word → Word → Word} (BP : PolyExpr)
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen)
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun p =>
      shrinkOnceCore k queries ttGen mkInst (fun x => BP.eval x.length)
        (fstWord (fstWord (fstWord p))) (sndWord (fstWord (fstWord p)))
        (sndWord (fstWord p)) (sndWord p)) := by
  let capP : PolyExpr := .add (.mul (.const 2) BP) (.const 3)
  let halfP : PolyExpr := .add BP (.const 2)
  have hctx := core_fst
  have hx := core_fst_of (core_fst_of hctx)
  have hσ := core_snd_of (core_fst_of hctx)
  have hcands := core_snd_of hctx
  have hpackEnc := core_snd
  have hpackLen := core_lenWordList hpackEnc
  have hcapBud := core_polyExpr_of capP hx
  have hltCap : InP (fun p =>
      (decodeWordList (sndWord p)).length < 2 * BP.eval (fstWord (fstWord (fstWord p))).length + 3) :=
    (inP_lenLe (core_consBit_of hpackLen true) hcapBud).of_eq fun p => by
      simp only [List.length_cons, List.length_replicate, capP, PolyExpr.eval]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  have hevalP : InP (fun pq =>
      evalTTUnder k queries ttGen (sndWord (fstWord (fstWord (fstWord pq))))
        (mkInst (fstWord (fstWord (fstWord (fstWord pq)))) (sndWord pq))) :=
    (inP_comp (inP_evalTTUnder k hq htt)
      (core_pair (core_snd_of (core_fst_of (core_fst_of core_fst)))
        (core_comp hmk (core_pair (core_fst_of (core_fst_of (core_fst_of core_fst))) core_snd)))).of_eq fun pq => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hpackFalse := core_filterWordList
    (P := fun p u => !evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
      (mkInst (fstWord (fstWord (fstWord p))) u))
    hpackEnc (inP_not hevalP)
  have hpackTrue := core_filterWordList
    (P := fun p u => evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
      (mkInst (fstWord (fstWord (fstWord p))) u))
    hpackEnc hevalP
  have hhalfBud := core_polyExpr_of halfP hx
  have hgeHalf : InP (fun p =>
      BP.eval (fstWord (fstWord (fstWord p))).length + 2 ≤
        ((decodeWordList (sndWord p)).filter (fun u =>
          !evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
            (mkInst (fstWord (fstWord (fstWord p))) u))).length) :=
    (inP_lenLe hhalfBud (core_lenWordList hpackFalse)).of_eq fun p => by
      simp only [List.length_replicate, decodeWordList_encodeWordList, halfP, PolyExpr.eval]
  have hBbud := core_polyExpr_of BP hx
  have huCutF : CorePolyTimeFn (fun p =>
      ((decodeWordList (sndWord p)).filter (fun u =>
        !evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
          (mkInst (fstWord (fstWord (fstWord p))) u))).getD
        (BP.eval (fstWord (fstWord (fstWord p))).length) []) :=
    (core_getDWordList hpackFalse hBbud).of_eq fun p => by
      simp only [decodeWordList_encodeWordList, List.length_replicate]
  have huCutT : CorePolyTimeFn (fun p =>
      ((decodeWordList (sndWord p)).filter (fun u =>
        evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
          (mkInst (fstWord (fstWord (fstWord p))) u))).getD 1 []) :=
    (core_getDWordList hpackTrue (core_const [true])).of_eq fun p => by
      simp only [decodeWordList_encodeWordList, List.length_singleton]
  have hfiltF := core_filterWordList
    (P := fun p u => lexLtWord u (((decodeWordList (sndWord p)).filter (fun w =>
      !evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
        (mkInst (fstWord (fstWord (fstWord p))) w))).getD
      (BP.eval (fstWord (fstWord (fstWord p))).length) []))
    hcands (core_lexLtWord core_snd (core_comp huCutF core_fst))
  have hfiltT := core_filterWordList
    (P := fun p u => lexLeWord (((decodeWordList (sndWord p)).filter (fun w =>
      evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
        (mkInst (fstWord (fstWord (fstWord p))) w))).getD 1 []) u)
    hcands (core_lexLeWord (core_comp huCutT core_fst) core_snd)
  exact (core_iteBool hltCap hcands (core_iteBool hgeHalf hfiltF hfiltT)).of_eq fun _ => by
    dsimp only [shrinkOnceCore]
    simp only [decide_eq_true_eq]

private theorem core_shrinkOnce (k : Nat) {queries : Fin k → Word → Word}
    {ttGen : Word → Word} {mkInst : Word → Word → Word} (BP : PolyExpr)
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen)
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun ctx =>
      shrinkOnce k queries ttGen mkInst (fun x => BP.eval x.length)
        (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx)) := by
  let capP : PolyExpr := .add (.mul (.const 2) BP) (.const 3)
  have hctxNorm := core_pair (core_pair (core_fst_of core_fst) (core_snd_of core_fst)) core_snd
  have hpackEnc := core_fst_of (core_comp (core_greedyDisjointPack k capP hq hmk) hctxNorm)
  have hcapFn : (fun x : Word => capP.eval x.length) = (fun x : Word => 2 * BP.eval x.length + 3) := by
    funext x; rfl
  exact (core_comp (core_shrinkOnceCore k BP hq htt hmk) (core_pair hctxNorm hpackEnc)).of_eq fun ctx => by
    simp only [shrinkOnce, fstWord_pairWord, sndWord_pairWord, hcapFn]

/-- Helper: filtering out at least one element strictly decreases list length. -/
private theorem list_filter_length_lt {α : Type} (l : List α) (p : α → Bool) (a : α)
    (ha : a ∈ l) (hpa : p a = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | hab
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · have := ih hab
        cases p b <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Exact soundness, sublist, and strict-shrinkage specification of `shrinkOnce`. -/
private theorem shrinkOnce_spec (k : Nat) (queries : Fin k → Word → Word)
    (ttGen : Word → Word) (mkInst : Word → Word → Word) (BFn : Word → Nat)
    (x σ : Word) (cs : List Word) :
    let out := decodeWordList (shrinkOnce k queries ttGen mkInst BFn x σ (encodeWordList cs))
    out.Sublist cs ∧
    (∀ (uLen : Nat), (∀ u ∈ cs, u.length = uLen) →
      cs.Pairwise (fun u v => lexLtWord u v = true) →
      let pack := decodeWordList (fstWord (greedyDisjointPack k queries mkInst
        (fun w => 2 * BFn w + 3) (pairWord (pairWord x σ) (encodeWordList cs))))
      (pack.length < 2 * BFn x + 3 → out = cs) ∧
      (¬ pack.length < 2 * BFn x + 3 → out.length < cs.length)) ∧
    (∀ (S : Lang) (L : Word → Word → Bool) (pos neg : List Word)
      (Sfin : Finset Word) (uStar : Word) (uLen : Nat),
      σ = pairWord (encodeWordList pos) (encodeWordList neg) →
      Sfin.card ≤ BFn x →
      (∀ q : Word, S q = true → q.length ≤ BFn x → q ∈ Sfin) →
      (∀ u ∈ cs, ∀ i : Fin k, (queries i (mkInst x u)).length ≤ BFn x) →
      (∀ q ∈ pos, S q = true) →
      (∀ q ∈ neg, S q = false) →
      (∀ u ∈ cs, u.length = uLen) →
      cs.Pairwise (fun u v => lexLtWord u v = true) →
      (∀ u ∈ cs, L x u = evalTTWord k (ttGen (mkInst x u)) (fun i => S (queries i (mkInst x u)))) →
      (∀ u ∈ cs, ∀ v ∈ cs, lexLeWord u v = true → L x v = true → L x u = true) →
      uStar ∈ cs → L x uStar = true →
      (∀ v ∈ cs, L x v = true → lexLeWord v uStar = true) →
      uStar ∈ out) := by
  have hgs := greedyDisjointPack_spec k queries mkInst (fun w => 2 * BFn w + 3) x σ (encodeWordList cs)
  rw [decodeWordList_encodeWordList] at hgs
  rcases hgs with ⟨hpack_sub, hpack_cap, _, hpack_disj, _, _, _⟩
  have hso_eq : decodeWordList (shrinkOnce k queries ttGen mkInst BFn x σ (encodeWordList cs)) =
      let pk := decodeWordList (fstWord (greedyDisjointPack k queries mkInst
        (fun w => 2 * BFn w + 3) (pairWord (pairWord x σ) (encodeWordList cs))))
      let pkF := pk.filter (fun u => !evalTTUnder k queries ttGen σ (mkInst x u))
      let pkT := pk.filter (fun u => evalTTUnder k queries ttGen σ (mkInst x u))
      if pk.length < 2 * BFn x + 3 then cs
      else if BFn x + 2 ≤ pkF.length then cs.filter (fun u => lexLtWord u (pkF.getD (BFn x) []))
      else cs.filter (fun u => lexLeWord (pkT.getD 1 []) u) := by
    dsimp only [shrinkOnce, shrinkOnceCore]
    split_ifs <;> rw [decodeWordList_encodeWordList] <;> try rw [decodeWordList_encodeWordList]
  dsimp only
  rw [hso_eq]
  generalize decodeWordList (fstWord (greedyDisjointPack k queries mkInst
      (fun w => 2 * BFn w + 3) (pairWord (pairWord x σ) (encodeWordList cs)))) = pack
    at hpack_sub hpack_cap hpack_disj ⊢
  dsimp only
  set packFalse := pack.filter (fun u => !evalTTUnder k queries ttGen σ (mkInst x u))
  set packTrue := pack.filter (fun u => evalTTUnder k queries ttGen σ (mkInst x u))
  have hsplit_len : packFalse.length + packTrue.length = pack.length := by
    have : ∀ (l : List Word) (p : Word → Bool),
        (l.filter (fun u => !p u)).length + (l.filter p).length = l.length := by
      intro l p; induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.filter_cons, List.length_cons]
          cases p a <;> simp <;> omega
    exact this pack _
  refine ⟨?_, ?_, ?_⟩
  · split_ifs
    · exact List.Sublist.refl _
    · exact List.filter_sublist
    · exact List.filter_sublist
  · intro uLen hlen hsort
    constructor
    · intro hlt; simp only [hlt, ↓reduceIte]
    · intro hnlt
      simp only [hnlt, ↓reduceIte]
      have hpeq : pack.length = 2 * BFn x + 3 := by omega
      split_ifs with hge
      · have hB_lt : BFn x < packFalse.length := by omega
        have huCut_mem : packFalse.getD (BFn x) [] ∈ cs := by
          rw [List.getD_eq_getElem _ _ hB_lt]
          exact hpack_sub.subset (List.filter_sublist.subset (List.getElem_mem hB_lt))
        exact list_filter_length_lt cs (fun u => lexLtWord u (packFalse.getD (BFn x) []))
          (packFalse.getD (BFn x) []) huCut_mem (lexLtWord_irrefl _)
      · have hT_ge : BFn x + 2 ≤ packTrue.length := by omega
        have h0_lt : 0 < packTrue.length := by omega
        have h1_lt : 1 < packTrue.length := by omega
        have hpT_sort : packTrue.Pairwise (fun u v => lexLtWord u v = true) :=
          (hsort.sublist hpack_sub).sublist List.filter_sublist
        have hlt01 : lexLtWord (packTrue[0]'h0_lt) (packTrue[1]'h1_lt) = true :=
          (List.pairwise_iff_getElem.mp hpT_sort) 0 1 h0_lt h1_lt (by omega)
        have h0_mem : packTrue[0]'h0_lt ∈ cs :=
          hpack_sub.subset (List.filter_sublist.subset (List.getElem_mem h0_lt))
        have h1_mem : packTrue[1]'h1_lt ∈ cs :=
          hpack_sub.subset (List.filter_sublist.subset (List.getElem_mem h1_lt))
        have hcut_eq : packTrue.getD 1 [] = packTrue[1]'h1_lt := List.getD_eq_getElem _ _ h1_lt
        have hfail : lexLeWord (packTrue.getD 1 []) (packTrue[0]'h0_lt) = false := by
          rw [hcut_eq]
          exact lexLeWord_false_of_lexLtWord ((hlen _ h0_mem).trans (hlen _ h1_mem).symm) hlt01
        exact list_filter_length_lt cs (fun u => lexLeWord (packTrue.getD 1 []) u)
          (packTrue[0]'h0_lt) h0_mem hfail
  · intro S L pos neg Sfin uStar uLen hσ hScard hSmem hQlen hPos hNeg hlen hsort hred hmono huStar hLuStar hmax
    split_ifs with hlt hge
    · exact huStar
    · rw [List.mem_filter]
      refine ⟨huStar, ?_⟩
      have hB_lt : BFn x < packFalse.length := by omega
      have hcut_eq : packFalse.getD (BFn x) [] = packFalse[BFn x]'hB_lt :=
        List.getD_eq_getElem _ _ hB_lt
      have hcut_mem : packFalse[BFn x]'hB_lt ∈ cs :=
        hpack_sub.subset (List.filter_sublist.subset (List.getElem_mem hB_lt))
      let pref := packFalse.take (BFn x + 1)
      have hpref_len : BFn x + 1 ≤ pref.length := by
        simp [pref, List.length_take]; omega
      have hpref_sub : pref.Sublist pack :=
        (List.take_sublist _ _).trans List.filter_sublist
      have hpref_Qlen : ∀ u ∈ pref, ∀ q ∈ unfixedQueries k queries σ (mkInst x u), q.length ≤ BFn x := by
        intro u hu q hq
        simp only [unfixedQueries, List.mem_filter, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq.1 with ⟨i, rfl⟩
        exact hQlen u (hpack_sub.subset (hpref_sub.subset hu)) i
      obtain ⟨vStar, hvStar_pref, hvStar_notS⟩ :=
        exists_disjoint_all_not_in_S Sfin hScard hSmem hpref_len hpref_Qlen
          (hpack_disj.sublist hpref_sub)
      have hvStar_pf : vStar ∈ packFalse := (List.take_sublist _ _).subset hvStar_pref
      have hvStar_cs : vStar ∈ cs := hpack_sub.subset (List.filter_sublist.subset hvStar_pf)
      have hEv : evalTTUnder k queries ttGen σ (mkInst x vStar) = false := by
        have := (List.mem_filter.mp hvStar_pf).2
        simpa using this
      have hLv_false : L x vStar = false := by
        rw [hred vStar hvStar_cs, ← evalTTUnder_eq_true_oracle
          (by subst hσ; simpa [fstWord_pairWord, decodeWordList_encodeWordList] using hPos)
          (by subst hσ; simpa [sndWord_pairWord, decodeWordList_encodeWordList] using hNeg)
          hvStar_notS, hEv]
      have hv_le_cut : lexLeWord vStar (packFalse[BFn x]'hB_lt) = true := by
        rcases List.mem_iff_getElem.mp hvStar_pref with ⟨j, hj, hvj⟩
        have hj_le : j ≤ BFn x := by simp only [pref, List.length_take] at hj; omega
        have hj_pf : j < packFalse.length := by omega
        have hvj' : packFalse[j]'hj_pf = vStar := by
          simpa [pref, List.getElem_take] using hvj
        by_cases hjeq : j = BFn x
        · subst hjeq; rw [← hvj']; exact lexLeWord_refl _
        · have hpF_sort : packFalse.Pairwise (fun u v => lexLtWord u v = true) :=
            (hsort.sublist hpack_sub).sublist List.filter_sublist
          have hlt' := (List.pairwise_iff_getElem.mp hpF_sort) j (BFn x) hj_pf hB_lt (by omega)
          rw [hvj'] at hlt'
          simp [lexLeWord, hlt']
      rw [hcut_eq]
      rcases lexLtWord_or_lexLeWord ((hlen uStar huStar).trans (hlen _ hcut_mem).symm) with hgood | hbad
      · exact hgood
      · exfalso
        have hv_le_uStar : lexLeWord vStar uStar = true :=
          lexLeWord_trans ((hlen vStar hvStar_cs).trans (hlen _ hcut_mem).symm)
            ((hlen _ hcut_mem).trans (hlen uStar huStar).symm) hv_le_cut hbad
        have hLv_true := hmono vStar hvStar_cs uStar huStar hv_le_uStar hLuStar
        rw [hLv_false] at hLv_true; cases hLv_true
    · rw [List.mem_filter]
      refine ⟨huStar, ?_⟩
      have hpeq : pack.length = 2 * BFn x + 3 := by omega
      have hT_ge : BFn x + 2 ≤ packTrue.length := by omega
      have h1_lt : 1 < packTrue.length := by omega
      have hcut_eq : packTrue.getD 1 [] = packTrue[1]'h1_lt := List.getD_eq_getElem _ _ h1_lt
      have hcut_mem : packTrue[1]'h1_lt ∈ cs :=
        hpack_sub.subset (List.filter_sublist.subset (List.getElem_mem h1_lt))
      let suff := packTrue.drop 1
      have hsuff_len : BFn x + 1 ≤ suff.length := by
        simp [suff]; omega
      have hsuff_sub : suff.Sublist pack :=
        (List.drop_sublist _ _).trans List.filter_sublist
      have hsuff_Qlen : ∀ u ∈ suff, ∀ q ∈ unfixedQueries k queries σ (mkInst x u), q.length ≤ BFn x := by
        intro u hu q hq
        simp only [unfixedQueries, List.mem_filter, List.mem_map, List.mem_finRange, true_and] at hq
        rcases hq.1 with ⟨i, rfl⟩
        exact hQlen u (hpack_sub.subset (hsuff_sub.subset hu)) i
      obtain ⟨vStar, hvStar_suff, hvStar_notS⟩ :=
        exists_disjoint_all_not_in_S Sfin hScard hSmem hsuff_len hsuff_Qlen
          (hpack_disj.sublist hsuff_sub)
      have hvStar_pt : vStar ∈ packTrue := (List.drop_sublist _ _).subset hvStar_suff
      have hvStar_cs : vStar ∈ cs := hpack_sub.subset (List.filter_sublist.subset hvStar_pt)
      have hEv : evalTTUnder k queries ttGen σ (mkInst x vStar) = true := (List.mem_filter.mp hvStar_pt).2
      have hLv_true : L x vStar = true := by
        rw [hred vStar hvStar_cs, ← evalTTUnder_eq_true_oracle
          (by subst hσ; simpa [fstWord_pairWord, decodeWordList_encodeWordList] using hPos)
          (by subst hσ; simpa [sndWord_pairWord, decodeWordList_encodeWordList] using hNeg)
          hvStar_notS, hEv]
      have hcut_le_v : lexLeWord (packTrue[1]'h1_lt) vStar = true := by
        rcases List.mem_iff_getElem.mp hvStar_suff with ⟨j, hj, hvj⟩
        have hj1_lt : j + 1 < packTrue.length := by simp only [suff, List.length_drop] at hj; omega
        have hvj' : packTrue[j + 1]'hj1_lt = vStar := by
          simpa [suff, List.getElem_drop, Nat.add_comm] using hvj
        by_cases hj0 : j = 0
        · subst hj0; rw [← hvj']; exact lexLeWord_refl _
        · have hpT_sort : packTrue.Pairwise (fun u v => lexLtWord u v = true) :=
            (hsort.sublist hpack_sub).sublist List.filter_sublist
          have hlt' := (List.pairwise_iff_getElem.mp hpT_sort) 1 (j + 1) h1_lt hj1_lt (by omega)
          rw [hvj'] at hlt'
          simp [lexLeWord, hlt']
      rw [hcut_eq]
      exact lexLeWord_trans ((hlen _ hcut_mem).trans (hlen vStar hvStar_cs).symm)
        ((hlen vStar hvStar_cs).trans (hlen uStar huStar).symm)
        hcut_le_v (hmax vStar hvStar_cs hLv_true)

/-- Iterated shrinking loop: runs `shrinkOnce` `cands.length` times so the final `greedyDisjointPack`
has size `< 2 * B + 3`. -/
private def shrinkLoop (k : Nat) (queries : Fin k → Word → Word) (ttGen : Word → Word)
    (mkInst : Word → Word → Word) (BFn : Word → Nat) (x σ cands : Word) : Word :=
  cands.foldl (fun acc _ => shrinkOnce k queries ttGen mkInst BFn x σ acc) cands

/-- Length of `shrinkOnce` never exceeds `cands.length`. -/
private theorem shrinkOnce_length_le (k : Nat) (queries : Fin k → Word → Word)
    (ttGen : Word → Word) (mkInst : Word → Word → Word) (BFn : Word → Nat)
    (x σ cands : Word) :
    (shrinkOnce k queries ttGen mkInst BFn x σ cands).length ≤ cands.length := by
  dsimp only [shrinkOnce, shrinkOnceCore]
  split_ifs
  · exact le_refl _
  · exact le_trans (encodeWordList_filter_length_le _ _)
      (decodeWordListAux_encode_length_le cands.length cands)
  · exact le_trans (encodeWordList_filter_length_le _ _)
      (decodeWordListAux_encode_length_le cands.length cands)

private theorem core_shrinkLoop (k : Nat) {queries : Fin k → Word → Word}
    {ttGen : Word → Word} {mkInst : Word → Word → Word} (BP : PolyExpr)
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen)
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun ctx =>
      shrinkLoop k queries ttGen mkInst (fun x => BP.eval x.length)
        (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx)) := by
  have hso := core_shrinkOnce k BP hq htt hmk
  let step : Bool → Word → Word → Word := fun _ acc ctx =>
    shrinkOnce k queries ttGen mkInst (fun x => BP.eval x.length)
      (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp hso (core_pair (core_fst_of (core_snd_of core_snd)) (core_fst_of core_snd))).of_eq fun p => by
      simp only [step, fstWord_pairWord, sndWord_pairWord]
  exact (core_loopBits_bounded core_snd core_snd hstep
    (fun ctx acc => acc.length ≤ (sndWord ctx).length) 1 1
    (fun _ => le_refl _)
    (fun ctx _ acc hl =>
      ⟨le_trans hl (le_trans (sndWord_length_le ctx) (by simp)),
       le_trans (shrinkOnce_length_le k queries ttGen mkInst _ _ _ acc) hl⟩)).of_eq fun _ => rfl

/-- Base `r = 0` pruner: keeps at most the single last candidate evaluating to `true`. -/
private def pruneZero (k : Nat) (queries : Fin k → Word → Word) (ttGen : Word → Word)
    (mkInst : Word → Word → Word) (x σ cands : Word) : Word :=
  let filt := (decodeWordList cands).filter (fun u => evalTTUnder k queries ttGen σ (mkInst x u))
  let rev := encodeWordList filt.reverse
  if isPairWord rev then pairWord (fstWord rev) [] else []

/-- Inductive step helper for `ol93_monotone_btt_prune`: collects recursive calls over all queries
in `usedU`, then filters `cands'` to elements appearing in `collected`. -/
private def branchCollectStep (k : Nat) (queries : Fin k → Word → Word)
    (mkInst : Word → Word → Word) (pruneR : Word → Word → Word → Word)
    (_ : Bool) (acc ctx : Word) : Word :=
  let x := fstWord (fstWord ctx)
  let σ := sndWord (fstWord ctx)
  let cands' := sndWord ctx
  let rem := fstWord acc
  let col := sndWord acc
  if !isPairWord rem then acc
  else
    let q := fstWord rem
    let rest := sndWord rem
    let candsQ := encodeWordList ((decodeWordList cands').filter (fun u =>
      memWordList q (encodeWordList (unfixedQueries k queries σ (mkInst x u)))))
    let σPos := pairWord (pairWord q (fstWord σ)) (sndWord σ)
    let σNeg := pairWord (fstWord σ) (pairWord q (sndWord σ))
    let rPos := pruneR x σPos candsQ
    let rNeg := pruneR x σNeg candsQ
    pairWord rest (encodeWordList (decodeWordList rPos ++ (decodeWordList rNeg ++ decodeWordList col)))

private def pruneStep (k : Nat) (queries : Fin k → Word → Word) (ttGen : Word → Word)
    (mkInst : Word → Word → Word) (BFn : Word → Nat) (pruneR : Word → Word → Word → Word)
    (x σ cands : Word) : Word :=
  let cands' := shrinkLoop k queries ttGen mkInst BFn x σ cands
  let packRes := greedyDisjointPack k queries mkInst (fun w => 2 * BFn w + 3)
    (pairWord (pairWord x σ) cands')
  let usedU := sndWord packRes
  let cands0 := encodeWordList ((decodeWordList cands').filter (fun u =>
    (unfixedQueries k queries σ (mkInst x u)).isEmpty))
  let col0 := pruneZero k queries ttGen mkInst x σ cands0
  let bctx := pairWord (pairWord x σ) cands'
  let colAll := sndWord (usedU.foldl
    (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
    (pairWord usedU col0))
  encodeWordList ((decodeWordList cands').filter (fun u => memWordList u colAll))

private theorem shrinkOnce_sublist (k : Nat) (queries : Fin k → Word → Word)
    (ttGen : Word → Word) (mkInst : Word → Word → Word) (BFn : Word → Nat)
    (x σ cands : Word) :
    (decodeWordList (shrinkOnce k queries ttGen mkInst BFn x σ cands)).Sublist (decodeWordList cands) := by
  dsimp only [shrinkOnce, shrinkOnceCore]
  split_ifs
  · exact List.Sublist.refl _
  · rw [decodeWordList_encodeWordList]; exact List.filter_sublist
  · rw [decodeWordList_encodeWordList]; exact List.filter_sublist

private theorem shrinkOnce_encode_idemp (k : Nat) (queries : Fin k → Word → Word)
    (ttGen : Word → Word) (mkInst : Word → Word → Word) (BFn : Word → Nat)
    (x σ : Word) (cur : List Word) :
    shrinkOnce k queries ttGen mkInst BFn x σ (encodeWordList cur) =
      encodeWordList (decodeWordList (shrinkOnce k queries ttGen mkInst BFn x σ (encodeWordList cur))) := by
  dsimp only [shrinkOnce, shrinkOnceCore]
  split_ifs <;> simp only [decodeWordList_encodeWordList]

private theorem core_pruneZero (k : Nat) {queries : Fin k → Word → Word}
    {ttGen : Word → Word} {mkInst : Word → Word → Word}
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen)
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p))) :
    CorePolyTimeFn (fun ctx =>
      pruneZero k queries ttGen mkInst (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx)) := by
  have hevalP : InP (fun p =>
      evalTTUnder k queries ttGen (sndWord (fstWord (fstWord p)))
        (mkInst (fstWord (fstWord (fstWord p))) (sndWord p))) :=
    (inP_comp (inP_evalTTUnder k hq htt)
      (core_pair (core_snd_of (core_fst_of core_fst))
        (core_comp hmk (core_pair (core_fst_of (core_fst_of core_fst)) core_snd)))).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hfilt := core_filterWordList
    (P := fun ctx u => evalTTUnder k queries ttGen (sndWord (fstWord ctx)) (mkInst (fstWord (fstWord ctx)) u))
    core_snd hevalP
  have hrev : CorePolyTimeFn (fun ctx =>
      encodeWordList ((decodeWordList (sndWord ctx)).filter (fun u =>
        evalTTUnder k queries ttGen (sndWord (fstWord ctx))
          (mkInst (fstWord (fstWord ctx)) u))).reverse) :=
    (core_revWordList hfilt).of_eq fun ctx => by rw [decodeWordList_encodeWordList]
  have hisP : CorePolyTimeFn (fun ctx => [isPairWord (encodeWordList ((decodeWordList (sndWord ctx)).filter
      (fun u => evalTTUnder k queries ttGen (sndWord (fstWord ctx))
        (mkInst (fstWord (fstWord ctx)) u))).reverse)]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrev
  exact (core_iteBool hisP (core_pair (core_fst_of hrev) (core_const [])) (core_const [])).of_eq fun _ => rfl

private theorem core_branchCollectStep (k : Nat) {queries : Fin k → Word → Word}
    {mkInst : Word → Word → Word} {pruneR : Word → Word → Word → Word}
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p)))
    (hcoreR : CorePolyTimeFn (fun ctx =>
      pruneR (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx))) :
    CorePolyTimeFn (fun p =>
      branchCollectStep k queries mkInst pruneR
        ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc := core_fst_of core_snd
  have hctxB := core_snd_of core_snd
  have hxB := core_fst_of (core_fst_of hctxB)
  have hσB := core_snd_of (core_fst_of hctxB)
  have hcandsB := core_snd_of hctxB
  have hremB := core_fst_of hacc
  have hcolB := core_snd_of hacc
  have hisPB : CorePolyTimeFn (fun p => [isPairWord (fstWord (fstWord (sndWord p)))]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hremB
  have hqB := core_fst_of hremB
  have huqP : CorePolyTimeFn (fun pq =>
      encodeWordList (unfixedQueries k queries
        (sndWord (fstWord (sndWord (sndWord (fstWord pq)))))
        (mkInst (fstWord (fstWord (sndWord (sndWord (fstWord pq))))) (sndWord pq)))) :=
    (core_comp (core_unfixedQueries k hq)
      (core_pair (core_snd_of (core_fst_of (core_snd_of (core_snd_of core_fst))))
        (core_comp hmk (core_pair
          (core_fst_of (core_fst_of (core_snd_of (core_snd_of core_fst))))
          core_snd)))).of_eq fun pq => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hmemQ : InP (fun pq =>
      memWordList (fstWord (fstWord (fstWord (sndWord (fstWord pq)))))
        (encodeWordList (unfixedQueries k queries
          (sndWord (fstWord (sndWord (sndWord (fstWord pq)))))
          (mkInst (fstWord (fstWord (sndWord (sndWord (fstWord pq))))) (sndWord pq))))) :=
    core_memWordList (core_fst_of (core_fst_of (core_fst_of (core_snd_of core_fst)))) huqP
  have hcandsQ := core_filterWordList
    (P := fun p u => memWordList (fstWord (fstWord (fstWord (sndWord p))))
      (encodeWordList (unfixedQueries k queries
        (sndWord (fstWord (sndWord (sndWord p))))
        (mkInst (fstWord (fstWord (sndWord (sndWord p)))) u))))
    hcandsB hmemQ
  have hσPos := core_pair (core_pair hqB (core_fst_of hσB)) (core_snd_of hσB)
  have hσNeg := core_pair (core_fst_of hσB) (core_pair hqB (core_snd_of hσB))
  have hrPos : CorePolyTimeFn (fun p =>
      pruneR (fstWord (fstWord (sndWord (sndWord p))))
        (pairWord (pairWord (fstWord (fstWord (fstWord (sndWord p))))
          (fstWord (sndWord (fstWord (sndWord (sndWord p))))))
          (sndWord (sndWord (fstWord (sndWord (sndWord p))))))
        (encodeWordList ((decodeWordList (sndWord (sndWord (sndWord p)))).filter (fun u =>
          memWordList (fstWord (fstWord (fstWord (sndWord p))))
            (encodeWordList (unfixedQueries k queries
              (sndWord (fstWord (sndWord (sndWord p))))
              (mkInst (fstWord (fstWord (sndWord (sndWord p)))) u))))))) :=
    (core_comp hcoreR (core_pair (core_pair hxB hσPos) hcandsQ)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hrNeg : CorePolyTimeFn (fun p =>
      pruneR (fstWord (fstWord (sndWord (sndWord p))))
        (pairWord (fstWord (sndWord (fstWord (sndWord (sndWord p)))))
          (pairWord (fstWord (fstWord (fstWord (sndWord p))))
            (sndWord (sndWord (fstWord (sndWord (sndWord p)))))))
        (encodeWordList ((decodeWordList (sndWord (sndWord (sndWord p)))).filter (fun u =>
          memWordList (fstWord (fstWord (fstWord (sndWord p))))
            (encodeWordList (unfixedQueries k queries
              (sndWord (fstWord (sndWord (sndWord p))))
              (mkInst (fstWord (fstWord (sndWord (sndWord p)))) u))))))) :=
    (core_comp hcoreR (core_pair (core_pair hxB hσNeg) hcandsQ)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hnewCol := (core_appendWordList hrPos (core_appendWordList hrNeg hcolB)).of_eq fun p => by
    rw [decodeWordList_encodeWordList]
  exact (core_iteBool (core_notBool hisPB) hacc
    (core_pair (core_snd_of hremB) hnewCol)).of_eq fun _ => rfl

private theorem core_branchCollectRun (k : Nat) {queries : Fin k → Word → Word}
    {mkInst : Word → Word → Word} {pruneR : Word → Word → Word → Word}
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p)))
    (hcoreR : CorePolyTimeFn (fun ctx =>
      pruneR (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx))) :
    CorePolyTimeFn (fun inp =>
      let bctx := fstWord inp
      let usedU := fstWord (sndWord inp)
      let col0 := sndWord (sndWord inp)
      sndWord (usedU.foldl
        (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
        (pairWord usedU col0))) := by
  have hstepB := core_branchCollectStep k hq hmk hcoreR
  let stepInp : Bool → Word → Word → Word := fun b acc inp =>
    branchCollectStep k queries mkInst pruneR b acc (fstWord inp)
  have hstepInp : CorePolyTimeFn (fun p =>
      stepInp ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp hstepB (core_pair core_fst (core_pair (core_fst_of core_snd)
      (core_fst_of (core_snd_of core_snd))))).of_eq fun p => by
      simp only [stepInp, fstWord_pairWord, sndWord_pairWord]
  rcases hcoreR with ⟨wR⟩
  let Cstep := wR.coeff * 40 ^ wR.deg
  let Dstep := wR.deg
  let Dtot := Dstep + 1
  let Ctot := 4 + 2 * Cstep
  have hloop := core_loopBits_bounded (core_fst_of core_snd)
    (core_pair (core_fst_of core_snd) (core_snd_of core_snd)) hstepInp
    (fun inp acc => ∃ rem col, acc = pairWord rem col ∧
      rem.length ≤ (fstWord (sndWord inp)).length ∧
      col.length ≤ (sndWord (sndWord inp)).length +
        ((fstWord (sndWord inp)).length - rem.length) * (2 * Cstep * (inp.length + 1) ^ Dstep))
    Ctot Dtot
    (fun inp => ⟨fstWord (sndWord inp), sndWord (sndWord inp), rfl, le_refl _, by simp⟩)
    (fun inp _ acc ⟨rem, col, hacc_eq, hrem_le, hcol_le⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (inp.length + 1) ^ Dtot := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow1 : inp.length + 1 ≤ (inp.length + 1) ^ Dtot := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos inp.length) (show 1 ≤ Dtot by omega)
      have hU_le : (fstWord (sndWord inp)).length ≤ inp.length :=
        le_trans (fstWord_length_le _) (sndWord_length_le _)
      have h0_le : (sndWord (sndWord inp)).length ≤ inp.length :=
        le_trans (sndWord_length_le _) (sndWord_length_le _)
      have hprod_b : ((fstWord (sndWord inp)).length - rem.length) * (2 * Cstep * (inp.length + 1) ^ Dstep) ≤
          2 * Cstep * (inp.length + 1) ^ Dtot := by
        calc ((fstWord (sndWord inp)).length - rem.length) * (2 * Cstep * (inp.length + 1) ^ Dstep)
            ≤ (inp.length + 1) * (2 * Cstep * (inp.length + 1) ^ Dstep) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 2 * Cstep * (inp.length + 1) ^ (Dstep + 1) := by
              rw [Nat.pow_succ]; ring
      refine ⟨by
        rw [pairWord_length]
        dsimp only [Ctot]
        have : (4 + 2 * Cstep) * (inp.length + 1) ^ Dtot =
            4 * (inp.length + 1) ^ Dtot + 2 * Cstep * (inp.length + 1) ^ Dtot := by ring
        omega, ?_⟩
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          exact ⟨rem, col, by simp [stepInp, branchCollectStep, fstWord_pairWord, hnp], hrem_le, hcol_le⟩
      | some pr =>
          rcases pr with ⟨q, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨q, rest, hup⟩
          have hfst : fstWord rem = q := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          have hpeq : pairWord q rest = rem := by
            have hq : pairWord (fstWord rem) (sndWord rem) = rem := by
              simpa only [isPairWord, beq_iff_eq] using hp
            rwa [hfst, hsnd] at hq
          have hrem_len : rem.length = 2 * q.length + rest.length + 1 := by
            rw [← hpeq, pairWord_length]
          have hq_le : q.length ≤ inp.length := by omega
          have hbctx_le : (fstWord inp).length ≤ inp.length := fstWord_length_le _
          have hx_le : (fstWord (fstWord (fstWord inp))).length ≤ inp.length :=
            le_trans (fstWord_length_le _) (le_trans (fstWord_length_le _) hbctx_le)
          have hσ_le : (sndWord (fstWord (fstWord inp))).length ≤ inp.length :=
            le_trans (sndWord_length_le _) (le_trans (fstWord_length_le _) hbctx_le)
          have hfσ_le : (fstWord (sndWord (fstWord (fstWord inp)))).length ≤ inp.length :=
            le_trans (fstWord_length_le _) hσ_le
          have hsσ_le : (sndWord (sndWord (fstWord (fstWord inp)))).length ≤ inp.length :=
            le_trans (sndWord_length_le _) hσ_le
          have hc_le : (sndWord (fstWord inp)).length ≤ inp.length :=
            le_trans (sndWord_length_le _) hbctx_le
          set candsQ := encodeWordList ((decodeWordList (sndWord (fstWord inp))).filter (fun u =>
            memWordList q (encodeWordList (unfixedQueries k queries
              (sndWord (fstWord (fstWord inp)))
              (mkInst (fstWord (fstWord (fstWord inp))) u)))))
          have hcQ_le : candsQ.length ≤ inp.length :=
            le_trans (encodeWordList_filter_length_le _ _)
              (le_trans (decodeWordListAux_encode_length_le _ _) hc_le)
          have hbPos : (pairWord (pairWord (fstWord (fstWord (fstWord inp)))
              (pairWord (pairWord q (fstWord (sndWord (fstWord (fstWord inp)))))
                (sndWord (sndWord (fstWord (fstWord inp)))))) candsQ).length + 1 ≤
              40 * (inp.length + 1) := by
            repeat rw [pairWord_length]
            omega
          have hbNeg : (pairWord (pairWord (fstWord (fstWord (fstWord inp)))
              (pairWord (fstWord (sndWord (fstWord (fstWord inp))))
                (pairWord q (sndWord (sndWord (fstWord (fstWord inp))))))) candsQ).length + 1 ≤
              40 * (inp.length + 1) := by
            repeat rw [pairWord_length]
            omega
          have hlenPos : (pruneR (fstWord (fstWord (fstWord inp)))
              (pairWord (pairWord q (fstWord (sndWord (fstWord (fstWord inp)))))
                (sndWord (sndWord (fstWord (fstWord inp))))) candsQ).length ≤
              Cstep * (inp.length + 1) ^ Dstep := by
            have h1 := wR.len_le (pairWord (pairWord (fstWord (fstWord (fstWord inp)))
              (pairWord (pairWord q (fstWord (sndWord (fstWord (fstWord inp)))))
                (sndWord (sndWord (fstWord (fstWord inp)))))) candsQ)
            simp only [fstWord_pairWord, sndWord_pairWord] at h1
            calc _ ≤ wR.coeff * (40 * (inp.length + 1)) ^ wR.deg :=
                  le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbPos _))
              _ = Cstep * (inp.length + 1) ^ Dstep := by
                  dsimp only [Cstep, Dstep]; rw [Nat.mul_pow, Nat.mul_assoc]
          have hlenNeg : (pruneR (fstWord (fstWord (fstWord inp)))
              (pairWord (fstWord (sndWord (fstWord (fstWord inp))))
                (pairWord q (sndWord (sndWord (fstWord (fstWord inp)))))) candsQ).length ≤
              Cstep * (inp.length + 1) ^ Dstep := by
            have h1 := wR.len_le (pairWord (pairWord (fstWord (fstWord (fstWord inp)))
              (pairWord (fstWord (sndWord (fstWord (fstWord inp))))
                (pairWord q (sndWord (sndWord (fstWord (fstWord inp))))))) candsQ)
            simp only [fstWord_pairWord, sndWord_pairWord] at h1
            calc _ ≤ wR.coeff * (40 * (inp.length + 1)) ^ wR.deg :=
                  le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbNeg _))
              _ = Cstep * (inp.length + 1) ^ Dstep := by
                  dsimp only [Cstep, Dstep]; rw [Nat.mul_pow, Nat.mul_assoc]
          let rPos := pruneR (fstWord (fstWord (fstWord inp)))
            (pairWord (pairWord q (fstWord (sndWord (fstWord (fstWord inp)))))
              (sndWord (sndWord (fstWord (fstWord inp))))) candsQ
          let rNeg := pruneR (fstWord (fstWord (fstWord inp)))
            (pairWord (fstWord (sndWord (fstWord (fstWord inp))))
              (pairWord q (sndWord (sndWord (fstWord (fstWord inp)))))) candsQ
          let col' := encodeWordList (decodeWordList rPos ++ (decodeWordList rNeg ++ decodeWordList col))
          refine ⟨rest, col', by
            simp only [stepInp, branchCollectStep, fstWord_pairWord, sndWord_pairWord, hp,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfst, hsnd, col', rPos, rNeg, candsQ],
            by omega, ?_⟩
          dsimp only [col']
          rw [encodeWordList_append_length, encodeWordList_append_length]
          have hd1 : (encodeWordList (decodeWordList rPos)).length ≤ Cstep * (inp.length + 1) ^ Dstep :=
            le_trans (decodeWordListAux_encode_length_le rPos.length rPos) hlenPos
          have hd2 : (encodeWordList (decodeWordList rNeg)).length ≤ Cstep * (inp.length + 1) ^ Dstep :=
            le_trans (decodeWordListAux_encode_length_le rNeg.length rNeg) hlenNeg
          have hd3 : (encodeWordList (decodeWordList col)).length ≤ col.length :=
            decodeWordListAux_encode_length_le col.length col
          have hsub_inc : (fstWord (sndWord inp)).length - rem.length + 1 ≤
              (fstWord (sndWord inp)).length - rest.length := by omega
          have hstep_mul : ((fstWord (sndWord inp)).length - rem.length) * (2 * Cstep * (inp.length + 1) ^ Dstep) +
              2 * Cstep * (inp.length + 1) ^ Dstep ≤
              ((fstWord (sndWord inp)).length - rest.length) * (2 * Cstep * (inp.length + 1) ^ Dstep) := by
            have := Nat.mul_le_mul_right (2 * Cstep * (inp.length + 1) ^ Dstep) hsub_inc
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          have h2c : 2 * (Cstep * (inp.length + 1) ^ Dstep) = 2 * Cstep * (inp.length + 1) ^ Dstep := by
            ring
          omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

private theorem core_pruneStep (k : Nat) {queries : Fin k → Word → Word}
    {ttGen : Word → Word} {mkInst : Word → Word → Word} (BP : PolyExpr)
    {pruneR : Word → Word → Word → Word}
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen)
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p)))
    (hcoreR : CorePolyTimeFn (fun ctx =>
      pruneR (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx))) :
    CorePolyTimeFn (fun ctx =>
      pruneStep k queries ttGen mkInst (fun x => BP.eval x.length) pruneR
        (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx)) := by
  let capP : PolyExpr := .add (.mul (.const 2) BP) (.const 3)
  have hshrink := core_shrinkLoop k BP hq htt hmk
  have hbctx := core_pair (core_pair (core_fst_of core_fst) (core_snd_of core_fst)) hshrink
  have husedU := core_snd_of (core_comp (core_greedyDisjointPack k capP hq hmk) hbctx)
  have hEmptyP : InP (fun p =>
      (unfixedQueries k queries (sndWord (fstWord (fstWord p)))
        (mkInst (fstWord (fstWord (fstWord p))) (sndWord p))).isEmpty) :=
    (inP_not (inP_nonEmptyWordList
      (core_comp (core_unfixedQueries k hq)
        (core_pair (core_snd_of (core_fst_of core_fst))
          (core_comp hmk (core_pair (core_fst_of (core_fst_of core_fst)) core_snd)))))).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList, Bool.not_not]
  have hcands0 := core_filterWordList
    (P := fun ctx u => (unfixedQueries k queries (sndWord (fstWord ctx))
      (mkInst (fstWord (fstWord ctx)) u)).isEmpty)
    hshrink hEmptyP
  have hcol0 : CorePolyTimeFn (fun ctx =>
      pruneZero k queries ttGen mkInst (fstWord (fstWord ctx)) (sndWord (fstWord ctx))
        (encodeWordList ((decodeWordList (shrinkLoop k queries ttGen mkInst
          (fun x => BP.eval x.length) (fstWord (fstWord ctx)) (sndWord (fstWord ctx))
          (sndWord ctx))).filter (fun u =>
          (unfixedQueries k queries (sndWord (fstWord ctx))
            (mkInst (fstWord (fstWord ctx)) u)).isEmpty)))) :=
    (core_comp (core_pruneZero k hq htt hmk)
      (core_pair (core_pair (core_fst_of core_fst) (core_snd_of core_fst)) hcands0)).of_eq fun ctx => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hrun := core_branchCollectRun k hq hmk hcoreR
  let colAllFn : Word → Word := fun ctx =>
    let bctx := pairWord (pairWord (fstWord (fstWord ctx)) (sndWord (fstWord ctx)))
      (shrinkLoop k queries ttGen mkInst (fun x => BP.eval x.length)
        (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx))
    let usedU := sndWord (greedyDisjointPack k queries mkInst (fun x => capP.eval x.length) bctx)
    let col0 := pruneZero k queries ttGen mkInst (fstWord (fstWord ctx)) (sndWord (fstWord ctx))
      (encodeWordList ((decodeWordList (shrinkLoop k queries ttGen mkInst
        (fun x => BP.eval x.length) (fstWord (fstWord ctx)) (sndWord (fstWord ctx))
        (sndWord ctx))).filter (fun u =>
        (unfixedQueries k queries (sndWord (fstWord ctx))
          (mkInst (fstWord (fstWord ctx)) u)).isEmpty)))
    sndWord (usedU.foldl
      (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
      (pairWord usedU col0))
  have hcolAll : CorePolyTimeFn colAllFn :=
    (core_comp hrun (core_pair hbctx (core_pair husedU hcol0))).of_eq fun ctx => by
      simp only [colAllFn, fstWord_pairWord, sndWord_pairWord]
  have hcapFn' : (fun x : Word => capP.eval x.length) = (fun x : Word => 2 * BP.eval x.length + 3) := by
    funext x; rfl
  exact (core_filterWordList (P := fun ctx u => memWordList u (colAllFn ctx))
    hshrink (core_memWordList core_snd (core_comp hcolAll core_fst))).of_eq fun ctx => by
    dsimp only [pruneStep, colAllFn]
    rw [hcapFn']

private theorem shrinkLoop_len_spec (k : Nat) (queries : Fin k → Word → Word)
    (ttGen : Word → Word) (mkInst : Word → Word → Word) (BFn : Word → Nat)
    (x σ : Word) (cs : List Word) (uLen : Nat)
    (hlen : ∀ u ∈ cs, u.length = uLen)
    (hsort : cs.Pairwise (fun u v => lexLtWord u v = true)) :
    ∃ cs' : List Word,
      shrinkLoop k queries ttGen mkInst BFn x σ (encodeWordList cs) = encodeWordList cs' ∧
      cs'.Sublist cs ∧
      (decodeWordList (fstWord (greedyDisjointPack k queries mkInst
        (fun w => 2 * BFn w + 3)
        (pairWord (pairWord x σ) (encodeWordList cs'))))).length < 2 * BFn x + 3 := by
  have hsh_inv : ∀ (bs : Word) (cur : List Word),
      cur.Sublist cs →
      ∃ cur' : List Word,
        bs.foldl (fun a _ => shrinkOnce k queries ttGen mkInst BFn x σ a)
          (encodeWordList cur) = encodeWordList cur' ∧
        cur'.Sublist cur ∧
        (cur.length ≤ bs.length →
          (decodeWordList (fstWord (greedyDisjointPack k queries mkInst
            (fun w => 2 * BFn w + 3)
            (pairWord (pairWord x σ) (encodeWordList cur'))))).length < 2 * BFn x + 3) := by
    intro bs; induction bs with
    | nil =>
        intro cur _
        refine ⟨cur, rfl, List.Sublist.refl _, fun h0 => ?_⟩
        have hcur : cur = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
        subst hcur
        have hgs := (greedyDisjointPack_spec k queries mkInst
          (fun w => 2 * BFn w + 3) x σ (encodeWordList [])).1
        rw [decodeWordList_encodeWordList] at hgs
        rw [List.sublist_nil.mp hgs]; simp
    | cons _ bs ihb =>
        intro cur hsub
        simp only [List.foldl_cons]
        have hsp := shrinkOnce_spec k queries ttGen mkInst BFn x σ cur
        have hcur_len : ∀ u ∈ cur, u.length = uLen := fun u hu => hlen u (hsub.subset hu)
        have hcur_sort : cur.Pairwise (fun u v => lexLtWord u v = true) := hsort.sublist hsub
        have hso_enc := shrinkOnce_encode_idemp k queries ttGen mkInst BFn x σ cur
        set next := decodeWordList (shrinkOnce k queries ttGen mkInst BFn x σ (encodeWordList cur))
        rw [hso_enc]
        obtain ⟨cur', hcur'_eq, hcur'_sub, hcur'_term⟩ := ihb next (hsp.1.trans hsub)
        refine ⟨cur', hcur'_eq, hcur'_sub.trans hsp.1, fun hle => ?_⟩
        by_cases hlt_p : (decodeWordList (fstWord (greedyDisjointPack k queries mkInst
            (fun w => 2 * BFn w + 3)
            (pairWord (pairWord x σ) (encodeWordList cur))))).length < 2 * BFn x + 3
        · have hfix : next = cur := (hsp.2.1 uLen hcur_len hcur_sort).1 hlt_p
          have hstay : ∀ ds : Word,
              ds.foldl (fun a _ => shrinkOnce k queries ttGen mkInst BFn x σ a)
                (encodeWordList cur) = encodeWordList cur := by
            intro ds; induction ds with
            | nil => rfl
            | cons _ ds ihd => simp only [List.foldl_cons]; rw [hso_enc, hfix]; exact ihd
          rw [hfix, hstay bs] at hcur'_eq
          have hce : cur' = cur := by
            have := congrArg decodeWordList hcur'_eq.symm
            simpa [decodeWordList_encodeWordList] using this
          rw [hce]; exact hlt_p
        · have hstrict : next.length < cur.length := (hsp.2.1 uLen hcur_len hcur_sort).2 hlt_p
          exact hcur'_term (by simp only [List.length_cons] at hle; omega)
  obtain ⟨cs', hcs'_eq, hcs'_sub, hcs'_pack⟩ := hsh_inv (encodeWordList cs) cs (List.Sublist.refl _)
  exact ⟨cs', hcs'_eq, hcs'_sub, hcs'_pack (length_le_encodeWordList_length cs)⟩

private theorem shrinkLoop_mem_spec (k : Nat) (queries : Fin k → Word → Word)
    (ttGen : Word → Word) (mkInst : Word → Word → Word) (BFn : Word → Nat)
    (S : Lang) (L : Word → Word → Bool) (x : Word) (pos neg : List Word)
    (cs : List Word) (Sfin : Finset Word) (uStar : Word) (uLen : Nat)
    (hScard : Sfin.card ≤ BFn x)
    (hSmem : ∀ q : Word, S q = true → q.length ≤ BFn x → q ∈ Sfin)
    (hQlen : ∀ u ∈ cs, ∀ i : Fin k, (queries i (mkInst x u)).length ≤ BFn x)
    (hPos : ∀ q ∈ pos, S q = true) (hNeg : ∀ q ∈ neg, S q = false)
    (hlen : ∀ u ∈ cs, u.length = uLen)
    (hsort : cs.Pairwise (fun u v => lexLtWord u v = true))
    (hred : ∀ u ∈ cs, L x u = evalTTWord k (ttGen (mkInst x u)) (fun i => S (queries i (mkInst x u))))
    (hmono : ∀ u ∈ cs, ∀ v ∈ cs, lexLeWord u v = true → L x v = true → L x u = true)
    (huStar : uStar ∈ cs) (hLuStar : L x uStar = true)
    (hmax : ∀ v ∈ cs, L x v = true → lexLeWord v uStar = true) :
    let σ := pairWord (encodeWordList pos) (encodeWordList neg)
    ∃ cs' : List Word,
      shrinkLoop k queries ttGen mkInst BFn x σ (encodeWordList cs) = encodeWordList cs' ∧
      cs'.Sublist cs ∧ uStar ∈ cs' ∧
      (decodeWordList (fstWord (greedyDisjointPack k queries mkInst
        (fun w => 2 * BFn w + 3)
        (pairWord (pairWord x σ) (encodeWordList cs'))))).length < 2 * BFn x + 3 := by
  let σ := pairWord (encodeWordList pos) (encodeWordList neg)
  have hsh_mem : ∀ (bs : Word) (cur : List Word),
      cur.Sublist cs → uStar ∈ cur →
      ∃ cur' : List Word,
        bs.foldl (fun a _ => shrinkOnce k queries ttGen mkInst BFn x σ a)
          (encodeWordList cur) = encodeWordList cur' ∧
        cur'.Sublist cur ∧ uStar ∈ cur' ∧
        (cur.length ≤ bs.length →
          (decodeWordList (fstWord (greedyDisjointPack k queries mkInst
            (fun w => 2 * BFn w + 3)
            (pairWord (pairWord x σ) (encodeWordList cur'))))).length < 2 * BFn x + 3) := by
    intro bs; induction bs with
    | nil =>
        intro cur _ hu
        refine ⟨cur, rfl, List.Sublist.refl _, hu, fun h0 => ?_⟩
        have hcur : cur = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
        subst hcur; cases hu
    | cons _ bs ihb =>
        intro cur hsub hu
        simp only [List.foldl_cons]
        have hsp := shrinkOnce_spec k queries ttGen mkInst BFn x σ cur
        have hcur_len : ∀ u ∈ cur, u.length = uLen := fun u h => hlen u (hsub.subset h)
        have hcur_sort : cur.Pairwise (fun u v => lexLtWord u v = true) := hsort.sublist hsub
        have hso_enc := shrinkOnce_encode_idemp k queries ttGen mkInst BFn x σ cur
        set next := decodeWordList (shrinkOnce k queries ttGen mkInst BFn x σ (encodeWordList cur))
        have hu_next : uStar ∈ next :=
          hsp.2.2 S L pos neg Sfin uStar uLen rfl hScard hSmem
            (fun u h => hQlen u (hsub.subset h)) hPos hNeg hcur_len hcur_sort
            (fun u h => hred u (hsub.subset h))
            (fun u hu' v hv' => hmono u (hsub.subset hu') v (hsub.subset hv'))
            hu hLuStar (fun v hv' => hmax v (hsub.subset hv'))
        rw [hso_enc]
        obtain ⟨cur', hcur'_eq, hcur'_sub, hu_cur', hcur'_term⟩ :=
          ihb next (hsp.1.trans hsub) hu_next
        refine ⟨cur', hcur'_eq, hcur'_sub.trans hsp.1, hu_cur', fun hle => ?_⟩
        by_cases hlt_p : (decodeWordList (fstWord (greedyDisjointPack k queries mkInst
            (fun w => 2 * BFn w + 3)
            (pairWord (pairWord x σ) (encodeWordList cur))))).length < 2 * BFn x + 3
        · have hfix : next = cur := (hsp.2.1 uLen hcur_len hcur_sort).1 hlt_p
          have hstay : ∀ ds : Word,
              ds.foldl (fun a _ => shrinkOnce k queries ttGen mkInst BFn x σ a)
                (encodeWordList cur) = encodeWordList cur := by
            intro ds; induction ds with
            | nil => rfl
            | cons _ ds ihd => simp only [List.foldl_cons]; rw [hso_enc, hfix]; exact ihd
          rw [hfix, hstay bs] at hcur'_eq
          have hce : cur' = cur := by
            have := congrArg decodeWordList hcur'_eq.symm
            simpa [decodeWordList_encodeWordList] using this
          rw [hce]; exact hlt_p
        · have hstrict : next.length < cur.length := (hsp.2.1 uLen hcur_len hcur_sort).2 hlt_p
          exact hcur'_term (by simp only [List.length_cons] at hle; omega)
  obtain ⟨cs', hcs'_eq, hcs'_sub, huStar_cs', hcs'_pack⟩ :=
    hsh_mem (encodeWordList cs) cs (List.Sublist.refl _) huStar
  exact ⟨cs', hcs'_eq, hcs'_sub, huStar_cs', hcs'_pack (length_le_encodeWordList_length cs)⟩

/-- Membership predicate `memWordList` coincides with `List.Mem` on `decodeWordList`. -/
theorem memWordList_iff_mem (u zs : Word) : memWordList u zs = true ↔ u ∈ decodeWordList zs :=
  List.contains_iff_mem

private theorem branchCollect_len_le (k : Nat) (queries : Fin k → Word → Word)
    (mkInst : Word → Word → Word) (pruneR : Word → Word → Word → Word)
    (x σ : Word) (cs' : List Word) (uLen M : Nat)
    (hcs'_len : ∀ u ∈ cs', u.length = uLen)
    (hcs'_sort : cs'.Pairwise (fun u v => lexLtWord u v = true))
    (hlenR : ∀ (σ' : Word) (ds : List Word),
      (∀ u ∈ ds, u.length = uLen) → ds.Pairwise (fun u v => lexLtWord u v = true) →
      (decodeWordList (pruneR x σ' (encodeWordList ds))).length ≤ M)
    (bs rem col : Word) :
    (decodeWordList (sndWord (bs.foldl
      (fun acc b => branchCollectStep k queries mkInst pruneR b acc
        (pairWord (pairWord x σ) (encodeWordList cs')))
      (pairWord rem col)))).length ≤
    (decodeWordList col).length + 2 * (decodeWordListAux bs.length rem).length * M := by
  let bctx := pairWord (pairWord x σ) (encodeWordList cs')
  change (decodeWordList (sndWord (bs.foldl
    (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
    (pairWord rem col)))).length ≤ _
  induction bs generalizing rem col with
  | nil => simp [sndWord_pairWord, decodeWordListAux]
  | cons head bs ihb =>
      simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          have hstay : ∀ ds : Word,
              ds.foldl (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
                (pairWord rem col) = pairWord rem col := by
            intro ds; induction ds with
            | nil => rfl
            | cons c ds ihd =>
                simp only [List.foldl_cons]
                rw [show branchCollectStep k queries mkInst pruneR c (pairWord rem col) bctx =
                    pairWord rem col by simp [branchCollectStep, fstWord_pairWord, hnp]]
                exact ihd
          rw [show branchCollectStep k queries mkInst pruneR head (pairWord rem col) bctx =
              pairWord rem col by simp [branchCollectStep, fstWord_pairWord, hnp],
            hstay bs, sndWord_pairWord]
          simp only [List.length_nil]; omega
      | some pr =>
          rcases pr with ⟨q, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨q, rest, hup⟩
          have hfst : fstWord rem = q := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          set csQ := cs'.filter (fun u =>
            memWordList q (encodeWordList (unfixedQueries k queries σ (mkInst x u))))
          let col' := encodeWordList
            (decodeWordList (pruneR x (pairWord (pairWord q (fstWord σ)) (sndWord σ)) (encodeWordList csQ)) ++
             (decodeWordList (pruneR x (pairWord (fstWord σ) (pairWord q (sndWord σ))) (encodeWordList csQ)) ++
              decodeWordList col))
          have hstep : branchCollectStep k queries mkInst pruneR head (pairWord rem col) bctx =
              pairWord rest col' := by
            simp only [branchCollectStep, bctx, fstWord_pairWord, sndWord_pairWord, hp,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfst, hsnd,
              decodeWordList_encodeWordList, col', csQ]
          rw [hstep, List.length_cons]
          have hrec := ihb rest col'
          rw [show (decodeWordList col').length =
              (decodeWordList (pruneR x (pairWord (pairWord q (fstWord σ)) (sndWord σ)) (encodeWordList csQ))).length +
              (decodeWordList (pruneR x (pairWord (fstWord σ) (pairWord q (sndWord σ))) (encodeWordList csQ))).length +
              (decodeWordList col).length by
            simp only [col', decodeWordList_encodeWordList, List.length_append]; omega] at hrec
          have hcsQ_len : ∀ u ∈ csQ, u.length = uLen := fun u hu =>
            hcs'_len u (List.filter_sublist.subset hu)
          have hcsQ_sort : csQ.Pairwise (fun u v => lexLtWord u v = true) :=
            hcs'_sort.sublist List.filter_sublist
          have h1 := hlenR (pairWord (pairWord q (fstWord σ)) (sndWord σ)) csQ hcsQ_len hcsQ_sort
          have h2 := hlenR (pairWord (fstWord σ) (pairWord q (sndWord σ))) csQ hcsQ_len hcsQ_sort
          have hmul : 2 * ((decodeWordListAux bs.length rest).length + 1) * M =
              2 * (decodeWordListAux bs.length rest).length * M + 2 * M := by ring
          omega

private theorem branchCollect_mem (k : Nat) (queries : Fin k → Word → Word)
    (mkInst : Word → Word → Word) (pruneR : Word → Word → Word → Word)
    (x σ : Word) (cs' : List Word) (bs rem col w : Word) :
    (w ∈ decodeWordList col ∨
      ∃ q ∈ decodeWordListAux bs.length rem,
        let csQ := cs'.filter (fun u =>
          memWordList q (encodeWordList (unfixedQueries k queries σ (mkInst x u))))
        w ∈ decodeWordList (pruneR x (pairWord (pairWord q (fstWord σ)) (sndWord σ))
            (encodeWordList csQ)) ∨
        w ∈ decodeWordList (pruneR x (pairWord (fstWord σ) (pairWord q (sndWord σ)))
            (encodeWordList csQ))) →
    w ∈ decodeWordList (sndWord (bs.foldl
      (fun acc b => branchCollectStep k queries mkInst pruneR b acc
        (pairWord (pairWord x σ) (encodeWordList cs')))
      (pairWord rem col))) := by
  let bctx := pairWord (pairWord x σ) (encodeWordList cs')
  change _ → w ∈ decodeWordList (sndWord (bs.foldl
    (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
    (pairWord rem col)))
  induction bs generalizing rem col with
  | nil =>
      intro h
      simp only [List.foldl_nil, sndWord_pairWord, List.length_nil, decodeWordListAux] at h ⊢
      rcases h with h1 | ⟨_, h2, _⟩
      · exact h1
      · cases h2
  | cons head bs ihb =>
      intro h
      simp only [List.foldl_cons, List.length_cons, decodeWordListAux] at h ⊢
      cases hup : unpairWord rem with
      | none =>
          have hnp : isPairWord rem = false :=
            Bool.eq_false_iff.mpr fun hb => by
              obtain ⟨_, _, hxy⟩ := isPairWord_iff.mp hb; simp [hup] at hxy
          have hstay : ∀ ds : Word,
              ds.foldl (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
                (pairWord rem col) = pairWord rem col := by
            intro ds; induction ds with
            | nil => rfl
            | cons c ds ihd =>
                simp only [List.foldl_cons]
                rw [show branchCollectStep k queries mkInst pruneR c (pairWord rem col) bctx =
                    pairWord rem col by simp [branchCollectStep, fstWord_pairWord, hnp]]
                exact ihd
          rw [show branchCollectStep k queries mkInst pruneR head (pairWord rem col) bctx =
              pairWord rem col by simp [branchCollectStep, fstWord_pairWord, hnp],
            hstay bs, sndWord_pairWord]
          rw [hup] at h
          rcases h with h1 | ⟨_, h2, _⟩
          · exact h1
          · cases h2
      | some pr =>
          rcases pr with ⟨q0, rest⟩
          have hp : isPairWord rem = true := isPairWord_iff.mpr ⟨q0, rest, hup⟩
          have hfst : fstWord rem = q0 := by simp [fstWord, hup]
          have hsnd : sndWord rem = rest := by simp [sndWord, hup]
          set csQ := cs'.filter (fun u =>
            memWordList q0 (encodeWordList (unfixedQueries k queries σ (mkInst x u))))
          let col' := encodeWordList
            (decodeWordList (pruneR x (pairWord (pairWord q0 (fstWord σ)) (sndWord σ)) (encodeWordList csQ)) ++
             (decodeWordList (pruneR x (pairWord (fstWord σ) (pairWord q0 (sndWord σ))) (encodeWordList csQ)) ++
              decodeWordList col))
          have hstep : branchCollectStep k queries mkInst pruneR head (pairWord rem col) bctx =
              pairWord rest col' := by
            simp only [branchCollectStep, bctx, fstWord_pairWord, sndWord_pairWord, hp,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfst, hsnd,
              decodeWordList_encodeWordList, col', csQ]
          rw [hstep]
          apply ihb rest col'
          rw [show w ∈ decodeWordList col' ↔
              w ∈ decodeWordList (pruneR x (pairWord (pairWord q0 (fstWord σ)) (sndWord σ)) (encodeWordList csQ)) ∨
              w ∈ decodeWordList (pruneR x (pairWord (fstWord σ) (pairWord q0 (sndWord σ))) (encodeWordList csQ)) ∨
              w ∈ decodeWordList col by
            simp only [col', decodeWordList_encodeWordList, List.mem_append]]
          rw [hup] at h
          rcases h with hcol | ⟨q, hqmem, hqres⟩
          · exact Or.inl (Or.inr (Or.inr hcol))
          · rcases List.mem_cons.mp hqmem with rfl | hqrest
            · rcases hqres with hpos | hneg
              · exact Or.inl (Or.inl hpos)
              · exact Or.inl (Or.inr (Or.inl hneg))
            · exact Or.inr ⟨q, hqrest, hqres⟩

/-- **Ogiwara–Watanabe / Ogiwara–Lozano Monotone `k`-tt Jump-Pruning Engine (`ol93_monotone_btt_prune`):**
For every constant query count `k : Nat`, sparsity polynomial `BP : PolyExpr`, and unfixed-query
budget `r : Nat`, there exist a `CorePolyTimeFn` pruner `prune(x, σ, cands)` and a polynomial
bound `MP : PolyExpr` such that:
1. `prune` unconditionally outputs a sublist of `decodeWordList cands`;
2. On any strictly lexicographically sorted equal-length candidate list `cands` whose query
   lengths are bounded by `BP.eval x.length`, `prune` outputs at most `MP.eval x.length`
   candidates;
3. If `L x` is monotone non-increasing on `cands`, `k`-tt reducible to a `BP`-sparse oracle `S`,
   `σ = (pos, neg)` is consistent with `S`, every `u ∈ cands` has at most `r` unfixed queries,
   and `uStar` is the lexicographically largest `true` candidate in `cands`, then `uStar`
   survives inside `decodeWordList (prune x σ (encodeWordList cands))`. -/
theorem ol93_monotone_btt_prune
    (k : Nat) {queries : Fin k → Word → Word} {ttGen : Word → Word}
    {mkInst : Word → Word → Word} (BP : PolyExpr)
    (hq : ∀ i : Fin k, CorePolyTimeFn (queries i))
    (htt : CorePolyTimeFn ttGen)
    (hmk : CorePolyTimeFn (fun p => mkInst (fstWord p) (sndWord p))) :
    ∀ r : Nat, ∃ (prune : Word → Word → Word → Word) (MP : PolyExpr),
      CorePolyTimeFn (fun ctx =>
        prune (fstWord (fstWord ctx)) (sndWord (fstWord ctx)) (sndWord ctx)) ∧
      (∀ x σ cands : Word, (decodeWordList (prune x σ cands)).Sublist (decodeWordList cands)) ∧
      (∀ (x σ : Word) (cs : List Word) (uLen : Nat),
        (∀ u ∈ cs, u.length = uLen) →
        cs.Pairwise (fun u v => lexLtWord u v = true) →
        (decodeWordList (prune x σ (encodeWordList cs))).length ≤ MP.eval x.length) ∧
      (∀ (S : Lang) (L : Word → Word → Bool) (x : Word) (pos neg : List Word)
        (cs : List Word) (Sfin : Finset Word) (uStar : Word) (uLen : Nat),
        let σ := pairWord (encodeWordList pos) (encodeWordList neg)
        Sfin.card ≤ BP.eval x.length →
        (∀ q : Word, S q = true → q.length ≤ BP.eval x.length → q ∈ Sfin) →
        (∀ u ∈ cs, ∀ i : Fin k, (queries i (mkInst x u)).length ≤ BP.eval x.length) →
        (∀ q ∈ pos, S q = true) →
        (∀ q ∈ neg, S q = false) →
        (∀ u ∈ cs, u.length = uLen) →
        cs.Pairwise (fun u v => lexLtWord u v = true) →
        (∀ u ∈ cs, L x u = evalTTWord k (ttGen (mkInst x u)) (fun i => S (queries i (mkInst x u)))) →
        (∀ u ∈ cs, ∀ v ∈ cs, lexLeWord u v = true → L x v = true → L x u = true) →
        (∀ u ∈ cs, (unfixedQueries k queries σ (mkInst x u)).length ≤ r) →
        uStar ∈ cs →
        L x uStar = true →
        (∀ v ∈ cs, L x v = true → lexLeWord v uStar = true) →
        uStar ∈ decodeWordList (prune x σ (encodeWordList cs))) := by
  have hprune0_sub : ∀ x σ cands : Word,
      (decodeWordList (pruneZero k queries ttGen mkInst x σ cands)).Sublist (decodeWordList cands) := by
    intro x σ cands
    dsimp only [pruneZero]
    set filt := (decodeWordList cands).filter (fun u => evalTTUnder k queries ttGen σ (mkInst x u))
    cases hrev : filt.reverse with
    | nil =>
        have hnp : isPairWord (encodeWordList []) = false := by
          rw [Bool.eq_false_iff]; intro hb
          have hq : pairWord (fstWord []) (sndWord []) = [] := by
            simpa only [encodeWordList, isPairWord, beq_iff_eq] using hb
          have := pairWord_length (fstWord []) (sndWord []); rw [hq] at this; simp at this
        simp only [hnp, Bool.false_eq_true, ↓reduceIte]
        exact List.nil_sublist _
    | cons a as =>
        have hp : isPairWord (pairWord a (encodeWordList as)) = true :=
          isPairWord_iff.mpr ⟨a, encodeWordList as, unpairWord_pairWord a _⟩
        simp only [encodeWordList, hp, ↓reduceIte, fstWord_pairWord, decodeWordList_pairWord]
        have ha_mem : a ∈ decodeWordList cands :=
          List.filter_sublist.subset (List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self))
        exact List.singleton_sublist.mpr ha_mem
  have hprune0_len : ∀ x σ cands : Word,
      (decodeWordList (pruneZero k queries ttGen mkInst x σ cands)).length ≤ 1 := by
    intro x σ cands
    dsimp only [pruneZero]
    split_ifs
    · rw [decodeWordList_pairWord]; exact le_refl 1
    · exact Nat.zero_le 1
  have hprune0_mem : ∀ (S : Lang) (L : Word → Word → Bool) (x : Word) (pos neg : List Word)
      (cs : List Word) (uStar : Word) (uLen : Nat),
      let σ := pairWord (encodeWordList pos) (encodeWordList neg)
      (∀ q ∈ pos, S q = true) → (∀ q ∈ neg, S q = false) →
      (∀ u ∈ cs, u.length = uLen) → cs.Pairwise (fun u v => lexLtWord u v = true) →
      (∀ u ∈ cs, L x u = evalTTWord k (ttGen (mkInst x u)) (fun i => S (queries i (mkInst x u)))) →
      (∀ u ∈ cs, (unfixedQueries k queries σ (mkInst x u)).length = 0) →
      uStar ∈ cs → L x uStar = true →
      (∀ v ∈ cs, L x v = true → lexLeWord v uStar = true) →
      uStar ∈ decodeWordList (pruneZero k queries ttGen mkInst x σ (encodeWordList cs)) := by
    intro S L x pos neg cs uStar uLen σ hPos hNeg hlen hsort hred hzero huStar hLuStar hmax
    dsimp only [pruneZero]
    rw [decodeWordList_encodeWordList]
    set filt := cs.filter (fun u => evalTTUnder k queries ttGen σ (mkInst x u))
    have heq_u : ∀ u ∈ cs, evalTTUnder k queries ttGen σ (mkInst x u) = L x u := by
      intro u hu
      rw [hred u hu]
      exact evalTTUnder_eq_true_oracle
        (by simpa [σ, fstWord_pairWord, decodeWordList_encodeWordList] using hPos)
        (by simpa [σ, sndWord_pairWord, decodeWordList_encodeWordList] using hNeg)
        (fun q hq => by
          have hnil : unfixedQueries k queries σ (mkInst x u) = [] :=
            List.eq_nil_of_length_eq_zero (hzero u hu)
          rw [hnil] at hq; cases hq)
    have huStar_filt : uStar ∈ filt :=
      List.mem_filter.mpr ⟨huStar, by rw [heq_u uStar huStar]; exact hLuStar⟩
    cases hrev : filt.reverse with
    | nil =>
        have hnil := List.reverse_eq_nil_iff.mp hrev
        rw [hnil] at huStar_filt; cases huStar_filt
    | cons a as =>
        have hp : isPairWord (pairWord a (encodeWordList as)) = true :=
          isPairWord_iff.mpr ⟨a, encodeWordList as, unpairWord_pairWord a _⟩
        simp only [encodeWordList, hp, ↓reduceIte, fstWord_pairWord, decodeWordList_pairWord]
        have ha_filt : a ∈ filt := List.mem_reverse.mp (by rw [hrev]; exact List.mem_cons_self)
        have ha_cs : a ∈ cs := (List.mem_filter.mp ha_filt).1
        have hLa : L x a = true := by rw [← heq_u a ha_cs]; exact (List.mem_filter.mp ha_filt).2
        have ha_le : lexLeWord a uStar = true := hmax a ha_cs hLa
        have hfilt_eq : filt = as.reverse ++ [a] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_reverse, List.reverse_cons] using this
        have hfilt_sort : filt.Pairwise (fun u v => lexLtWord u v = true) :=
          hsort.sublist List.filter_sublist
        rw [hfilt_eq, List.mem_append, List.mem_singleton] at huStar_filt
        rcases huStar_filt with hpre | rfl
        · rw [hfilt_eq, List.pairwise_append] at hfilt_sort
          have hlt := hfilt_sort.2.2 uStar hpre a List.mem_cons_self
          have hfalse := lexLeWord_false_of_lexLtWord ((hlen uStar huStar).trans (hlen a ha_cs).symm) hlt
          rw [hfalse] at ha_le; cases ha_le
        · exact List.mem_cons_self
  intro r
  induction r with
  | zero =>
      refine ⟨pruneZero k queries ttGen mkInst, .const 1, core_pruneZero k hq htt hmk, hprune0_sub,
        fun x σ cs _ _ _ => hprune0_len x σ (encodeWordList cs),
        fun S L x pos neg cs _ uStar uLen _ _ _ hPos hNeg hlen hsort hred _ hzero huStar hLuStar hmax =>
          hprune0_mem S L x pos neg cs uStar uLen hPos hNeg hlen hsort hred
            (fun u hu => Nat.eq_zero_of_le_zero (hzero u hu)) huStar hLuStar hmax⟩
  | succ r ih =>
      rcases ih with ⟨pruneR, MPR, hcoreR, hsubR, hlenR, hmemR⟩
      let MP : PolyExpr :=
        .add (.const 1) (.mul (.const (2 * k)) (.mul (.add (.mul (.const 2) BP) (.const 2)) MPR))
      refine ⟨pruneStep k queries ttGen mkInst (fun x => BP.eval x.length) pruneR, MP,
        core_pruneStep k BP hq htt hmk hcoreR, ?_, ?_, ?_⟩
      · -- Unconditional `Sublist` property of `pruneStep`.
        intro x σ cands
        unfold pruneStep
        rw [decodeWordList_encodeWordList]
        have hsh_sub : ∀ (bs acc : Word),
            (decodeWordList (bs.foldl (fun a _ => shrinkOnce k queries ttGen mkInst
              (fun w => BP.eval w.length) x σ a) acc)).Sublist (decodeWordList acc) := by
          intro bs; induction bs with
          | nil => intro _; exact List.Sublist.refl _
          | cons _ bs ihb =>
              intro acc
              simp only [List.foldl_cons]
              exact (ihb _).trans (shrinkOnce_sublist k queries ttGen mkInst _ x σ acc)
        exact List.filter_sublist.trans (hsh_sub cands cands)
      · -- Length bound `≤ MP.eval x.length` on strictly sorted equal-length `cs`.
        intro x σ cs uLen hlen hsort
        obtain ⟨cs', hcs'_eq, hcs'_sub, hcs'_pack_lt⟩ :=
          shrinkLoop_len_spec k queries ttGen mkInst (fun w => BP.eval w.length) x σ cs uLen hlen hsort
        dsimp only [pruneStep]
        rw [hcs'_eq, decodeWordList_encodeWordList, decodeWordList_encodeWordList]
        have hcs'_nd : cs'.Nodup := nodup_of_pairwise_lexLt (hsort.sublist hcs'_sub)
        have hcs'_len : ∀ u ∈ cs', u.length = uLen := fun u hu => hlen u (hcs'_sub.subset hu)
        have hcs'_sort : cs'.Pairwise (fun u v => lexLtWord u v = true) := hsort.sublist hcs'_sub
        set packRes := greedyDisjointPack k queries mkInst (fun w => 2 * BP.eval w.length + 3)
          (pairWord (pairWord x σ) (encodeWordList cs'))
        set usedU := sndWord packRes
        set cands0 := encodeWordList (cs'.filter (fun u =>
          (unfixedQueries k queries σ (mkInst x u)).isEmpty))
        set col0 := pruneZero k queries ttGen mkInst x σ cands0
        set bctx := pairWord (pairWord x σ) (encodeWordList cs')
        set colAll := sndWord (usedU.foldl
          (fun acc b => branchCollectStep k queries mkInst pruneR b acc bctx)
          (pairWord usedU col0))
        have hfilt_le : (cs'.filter (fun u => memWordList u colAll)).length ≤ (decodeWordList colAll).length :=
          nodup_length_le_of_subset (hcs'_nd.filter _) fun u hu =>
            (memWordList_iff_mem u colAll).mp (List.mem_filter.mp hu).2
        have hcol_b := branchCollect_len_le k queries mkInst pruneR x σ cs' uLen (MPR.eval x.length)
          hcs'_len hcs'_sort (fun σ' ds hd1 hd2 => hlenR x σ' ds uLen hd1 hd2) usedU usedU col0
        have hcol0_b : (decodeWordList col0).length ≤ 1 := hprune0_len x σ cands0
        have hgs := greedyDisjointPack_spec k queries mkInst (fun w => 2 * BP.eval w.length + 3)
          x σ (encodeWordList cs')
        have hused_len : (decodeWordList usedU).length ≤ (2 * BP.eval x.length + 2) * k := by
          have h1 := hgs.2.2.2.2.2.1
          have h2 : (decodeWordList (fstWord packRes)).length ≤ 2 * BP.eval x.length + 2 := by omega
          exact le_trans h1 (Nat.mul_le_mul_right k h2)
        have hcol_tot : (decodeWordList colAll).length ≤ MP.eval x.length := by
          dsimp only [MP, PolyExpr.eval]
          have hmul : 2 * (decodeWordList usedU).length * MPR.eval x.length ≤
              2 * k * ((2 * BP.eval x.length + 2) * MPR.eval x.length) := by
            have h1 : 2 * (decodeWordList usedU).length ≤ 2 * ((2 * BP.eval x.length + 2) * k) :=
              Nat.mul_le_mul_left 2 hused_len
            have h2 := Nat.mul_le_mul_right (MPR.eval x.length) h1
            have heq : 2 * ((2 * BP.eval x.length + 2) * k) * MPR.eval x.length =
                2 * k * ((2 * BP.eval x.length + 2) * MPR.eval x.length) := by ring
            rwa [heq] at h2
          have hcol_b' : (decodeWordList colAll).length ≤
              (decodeWordList col0).length + 2 * (decodeWordList usedU).length * MPR.eval x.length := hcol_b
          omega
        exact le_trans hfilt_le hcol_tot
      · -- Survival of `uStar` under `pruneStep`.
        intro S L x pos neg cs Sfin uStar uLen σ hScard hSmem hQlen hPos hNeg hlen hsort hred hmono
          hrBound huStar hLuStar hmax
        obtain ⟨cs', hcs'_eq, hcs'_sub, huStar_cs', hcs'_pack_lt⟩ :=
          shrinkLoop_mem_spec k queries ttGen mkInst (fun w => BP.eval w.length) S L x pos neg cs
            Sfin uStar uLen hScard hSmem hQlen hPos hNeg hlen hsort hred hmono huStar hLuStar hmax
        dsimp only [pruneStep]
        rw [hcs'_eq, decodeWordList_encodeWordList, decodeWordList_encodeWordList, List.mem_filter]
        refine ⟨huStar_cs', (memWordList_iff_mem uStar _).mpr ?_⟩
        set packRes := greedyDisjointPack k queries mkInst (fun w => 2 * BP.eval w.length + 3)
          (pairWord (pairWord x σ) (encodeWordList cs'))
        set usedU := sndWord packRes
        set cands0 := encodeWordList (cs'.filter (fun u =>
          (unfixedQueries k queries σ (mkInst x u)).isEmpty))
        set col0 := pruneZero k queries ttGen mkInst x σ cands0
        apply branchCollect_mem k queries mkInst pruneR x σ cs' usedU usedU col0 uStar
        by_cases hemp : (unfixedQueries k queries σ (mkInst x uStar)).isEmpty = true
        · left
          exact hprune0_mem S L x pos neg
            (cs'.filter (fun u => (unfixedQueries k queries σ (mkInst x u)).isEmpty)) uStar uLen
            hPos hNeg (fun u hu => hlen u (hcs'_sub.subset (List.filter_sublist.subset hu)))
            ((hsort.sublist hcs'_sub).sublist List.filter_sublist)
            (fun u hu => hred u (hcs'_sub.subset (List.filter_sublist.subset hu)))
            (fun u hu => List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp (List.mem_filter.mp hu).2))
            (List.mem_filter.mpr ⟨huStar_cs', hemp⟩) hLuStar
            (fun v hv => hmax v (hcs'_sub.subset (List.filter_sublist.subset hv)))
        · right
          have hne_uStar : (unfixedQueries k queries σ (mkInst x uStar)).isEmpty = false :=
            Bool.eq_false_iff.mpr hemp
          have hgs := greedyDisjointPack_spec k queries mkInst (fun w => 2 * BP.eval w.length + 3)
            x σ (encodeWordList cs')
          rw [decodeWordList_encodeWordList] at hgs
          obtain ⟨q, hq_uStar, hq_used⟩ := hgs.2.2.2.2.2.2 hcs'_pack_lt uStar huStar_cs' hne_uStar
          refine ⟨q, hq_used, ?_⟩
          set csQ := cs'.filter (fun u =>
            memWordList q (encodeWordList (unfixedQueries k queries σ (mkInst x u))))
          have huStar_csQ : uStar ∈ csQ :=
            List.mem_filter.mpr ⟨huStar_cs', List.contains_iff_mem.mpr (by
              rw [decodeWordList_encodeWordList]; exact hq_uStar)⟩
          have hcsQ_sub : csQ.Sublist cs := List.filter_sublist.trans hcs'_sub
          cases hSq : S q with
          | true =>
              left
              have hPos' : ∀ w ∈ q :: pos, S w = true := fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hSq
                · exact hPos w hw'
              have hσPos : pairWord (pairWord q (fstWord σ)) (sndWord σ) =
                  pairWord (encodeWordList (q :: pos)) (encodeWordList neg) := by
                simp only [σ, fstWord_pairWord, sndWord_pairWord, encodeWordList]
              rw [hσPos]
              exact hmemR S L x (q :: pos) neg csQ Sfin uStar uLen hScard hSmem
                (fun u hu => hQlen u (hcsQ_sub.subset hu)) hPos' hNeg
                (fun u hu => hlen u (hcsQ_sub.subset hu)) (hsort.sublist hcsQ_sub)
                (fun u hu => hred u (hcsQ_sub.subset hu))
                (fun u hu v hv => hmono u (hcsQ_sub.subset hu) v (hcsQ_sub.subset hv))
                (fun u hu => by
                  have hqu : q ∈ unfixedQueries k queries σ (mkInst x u) := by
                    have hm := List.contains_iff_mem.mp (List.mem_filter.mp hu).2
                    rwa [decodeWordList_encodeWordList] at hm
                  have hlt := unfixedQueries_card_lt_of_addPos hqu
                  have hle : (unfixedQueries k queries
                      (pairWord (encodeWordList pos) (encodeWordList neg)) (mkInst x u)).length ≤ r + 1 :=
                    hrBound u (hcsQ_sub.subset hu)
                  omega)
                huStar_csQ hLuStar (fun v hv => hmax v (hcsQ_sub.subset hv))
          | false =>
              right
              have hNeg' : ∀ w ∈ q :: neg, S w = false := fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hSq
                · exact hNeg w hw'
              have hσNeg : pairWord (fstWord σ) (pairWord q (sndWord σ)) =
                  pairWord (encodeWordList pos) (encodeWordList (q :: neg)) := by
                simp only [σ, fstWord_pairWord, sndWord_pairWord, encodeWordList]
              rw [hσNeg]
              exact hmemR S L x pos (q :: neg) csQ Sfin uStar uLen hScard hSmem
                (fun u hu => hQlen u (hcsQ_sub.subset hu)) hPos hNeg'
                (fun u hu => hlen u (hcsQ_sub.subset hu)) (hsort.sublist hcsQ_sub)
                (fun u hu => hred u (hcsQ_sub.subset hu))
                (fun u hu v hv => hmono u (hcsQ_sub.subset hu) v (hcsQ_sub.subset hv))
                (fun u hu => by
                  have hqu : q ∈ unfixedQueries k queries σ (mkInst x u) := by
                    have hm := List.contains_iff_mem.mp (List.mem_filter.mp hu).2
                    rwa [decodeWordList_encodeWordList] at hm
                  have hlt := unfixedQueries_card_lt_of_addNeg hqu
                  have hle : (unfixedQueries k queries
                      (pairWord (encodeWordList pos) (encodeWordList neg)) (mkInst x u)).length ≤ r + 1 :=
                    hrBound u (hcsQ_sub.subset hu)
                  omega)
                huStar_csQ hLuStar (fun v hv => hmax v (hcsQ_sub.subset hv))

end PNP.OL93MonotoneErrorPruningAndCollapseCore
