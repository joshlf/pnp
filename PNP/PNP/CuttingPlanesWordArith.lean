import PNP.DAGResolutionWordCore
import PNP.PudlakRealMonotoneCore

/-!
# Canonical Binary `Nat` and `Int` Word Codecs & `CorePolyTimeFn` Arithmetic

This module provides self-contained, little-endian canonical `BWord` codecs and
deterministic polynomial-time (`CorePolyTimeFn`) arithmetic primitives used to construct
clocked `BinaryMachine` proof verifiers for Cutting Planes (`cpVerifier`):

1. **Canonical Little-Endian Binary `Nat` Words & Arithmetic (`Section 1`):**
   `encodeNatB`, `decodeNatB`, `isCanonNatB`, `trimZerosW`, `addNatB`, `subNatB`, `ltNatB`,
   `mulNatB`, and exact `CorePolyTimeFn` proofs for each combinator.
2. **Canonical Signed Binary `Int` Words & Arithmetic (`Section 2`):**
   `encodeIntB`, `decodeIntB`, `isCanonIntB`, `mkIntB`, `negIntB`, `addIntB`, `subIntB`,
   `mulIntB`, `ltIntB`, `leIntB`, length bounds, and exact `CorePolyTimeFn` proofs.
-/

namespace PNP.CuttingPlanesWordArith

open PNP.SATCertificate
open PNP.ProofAutomatabilityCore
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord unpairWord pairWord_length
    fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
    core_headBit core_tailW core_isNil core_fst core_snd core_comp core_pair core_ite
    core_eq core_loopBits_bounded)

/-! ## Section 1: Canonical Little-Endian Binary `Nat` Words & Arithmetic -/

section BinaryNatWords

private theorem pow_pos_of_pos {b : Nat} (hb : 1 ≤ b) (k : Nat) : 1 ≤ b ^ k :=
  Nat.one_le_pow k b hb

private theorem headD_append_left {α : Type} {l r : List α} {d : α} (hl : l ≠ []) :
    (l ++ r).headD d = l.headD d := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs => rfl

private theorem singleton_head_beq (b : Bool) : ([b].head? == some true) = b := by
  cases b <;> rfl

/-- Core polynomial-time combinator extracting `fstWord` after `f`. -/
theorem core_fst_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => fstWord (f x)) :=
  core_comp core_fst hf

/-- Core polynomial-time combinator extracting `sndWord` after `f`. -/
theorem core_snd_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => sndWord (f x)) :=
  core_comp core_snd hf

/-- Core polynomial-time combinator extracting `tail` after `f`. -/
theorem core_tailW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).tail) :=
  core_comp core_tailW hf

/-- Core polynomial-time combinator testing emptiness `[(f x).isEmpty]`. -/
theorem core_isNil_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).isEmpty]) :=
  core_comp core_isNil hf

/-- Core polynomial-time combinator prepending bit `b` after `f`. -/
theorem core_consBit_of {f : BWord → BWord} (hf : CorePolyTimeFn f) (b : Bool) :
    CorePolyTimeFn (fun x => b :: f x) :=
  core_comp (core_consBit b) hf

/-- Core polynomial-time Boolean test returning `[(f x).headD false]`. -/
theorem core_headBool_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_eq (core_headBit_of hf) (core_const [true])).of_eq fun x => by
    cases f x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- Boolean negation in `CorePolyTimeFn`. -/
theorem core_notW {a : BWord → Bool} (ha : CorePolyTimeFn (fun x => [a x])) :
    CorePolyTimeFn (fun x => [!(a x)]) :=
  (core_ite ha (core_const [false]) (core_const [true])).of_eq fun x => by
    cases a x <;> rfl

/-- Boolean disjunction in `CorePolyTimeFn`. -/
theorem core_orW {a b : BWord → Bool} (ha : CorePolyTimeFn (fun x => [a x]))
    (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x || b x]) :=
  (core_ite ha (core_const [true]) hb).of_eq fun x => by
    cases a x <;> rfl

/-- Boolean XOR in `CorePolyTimeFn`. -/
theorem core_xorW {a b : BWord → Bool} (ha : CorePolyTimeFn (fun x => [a x]))
    (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x ^^ b x]) :=
  (core_ite ha (core_notW hb) hb).of_eq fun x => by
    cases a x <;> cases b x <;> rfl

/-- Output bit-length polynomial bound for any `CorePolyTimeFn`. -/
theorem core_out_bound {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    ∃ C D, 1 ≤ D ∧ ∀ x, (f x).length ≤ C * (x.length + 1) ^ D := by
  rcases hf with ⟨w⟩
  refine ⟨w.coeff + 1, max w.deg 1, le_max_right _ _, fun x => ?_⟩
  have h1 := w.len_le x
  have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hp : (x.length + 1) ^ w.deg ≤ (x.length + 1) ^ max w.deg 1 :=
    Nat.pow_le_pow_right hn (le_max_left _ _)
  have hc : w.coeff * (x.length + 1) ^ w.deg ≤ (w.coeff + 1) * (x.length + 1) ^ max w.deg 1 :=
    Nat.mul_le_mul (Nat.le_succ _) hp
  exact Nat.le_trans h1 hc

/-- Word reversal lies in `CorePolyTimeFn`. -/
theorem core_revW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : BWord => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBool_of hrem) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq
      fun p => by
        dsimp only [step]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (2 * Cf + 2) Df
    (fun u => ⟨f u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha
      have hfu := hCf u
      have h1 : 1 ≤ (u.length + 1) ^ Df := pow_pos_of_pos (Nat.succ_pos _) Df
      have hbd : 2 * rem.length + out.length + 1 ≤ (2 * Cf + 2) * (u.length + 1) ^ Df := by
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨by rw [pairWord_length]; exact hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs =>
          refine ⟨rs, b :: out, by simp [step], ?_⟩
          simp only [List.length_cons] at hl ⊢
          omega)
  have hfold : ∀ (xs rem out u : BWord), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa [sndWord_pairWord] using congrArg sndWord (hfold (f x) (f x) [] x rfl)

/-- Encode a natural number into its canonical little-endian bit string (no trailing `false`). -/
def encodeNatB : Nat → BWord
  | 0 => []
  | n + 1 => (decide ((n + 1) % 2 = 1)) :: encodeNatB ((n + 1) / 2)

/-- Decode a little-endian bit string to a natural number. -/
def decodeNatB (w : BWord) : Nat :=
  w.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0

/-- Simp equation for `decodeNatB` on the empty bit string. -/
@[simp] theorem decodeNatB_nil : decodeNatB [] = 0 := rfl

/-- Simp equation for `decodeNatB` on a `cons` bit string. -/
@[simp] theorem decodeNatB_cons (b : Bool) (w : BWord) :
    decodeNatB (b :: w) = 2 * decodeNatB w + (if b then 1 else 0) := rfl

private theorem decodeNatB_lt_two_pow : ∀ (w : BWord), decodeNatB w < 2 ^ w.length
  | [] => by simp
  | b :: ws => by
      have ih := decodeNatB_lt_two_pow ws
      simp only [decodeNatB_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

private theorem decodeNatB_append_singleton (xs : BWord) (b : Bool) :
    decodeNatB (xs ++ [b]) = decodeNatB xs + 2 ^ xs.length * (if b then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons y ys ihy =>
      simp only [List.cons_append, decodeNatB_cons, ihy, List.length_cons, Nat.pow_succ]
      ring

/-- Decodes `encodeNatB n` back to `n`. -/
theorem decodeNatB_encodeNatB (n : Nat) : decodeNatB (encodeNatB n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [encodeNatB]
      | succ m =>
          simp only [encodeNatB, decodeNatB_cons]
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
          rw [ih _ hlt]
          have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
          rcases hmod with h0 | h1
          · have hfalse : decide ((m + 1) % 2 = 1) = false := by simp [h0]
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            omega
          · have htrue : decide ((m + 1) % 2 = 1) = true := by simp [h1]
            simp only [htrue, ↓reduceIte]
            omega

/-- Length of `encodeNatB n` is at most `n`. -/
theorem encodeNatB_length_le (n : Nat) : (encodeNatB n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [encodeNatB]
      | succ m =>
          simp only [encodeNatB, List.length_cons]
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
          have hle := ih _ hlt
          omega

/-- Computable test checking whether `w : BWord` is canonical (`[]` or ends in `true`). -/
def isCanonNatB (w : BWord) : Bool :=
  w.isEmpty || w.reverse.headD false

private theorem isCanonNatB_cons_iff (b : Bool) (w : BWord) :
    isCanonNatB (b :: w) = true ↔ (b = true ∧ w = []) ∨ (w ≠ [] ∧ isCanonNatB w = true) := by
  dsimp only [isCanonNatB]
  cases w with
  | nil =>
      cases b <;> simp
  | cons x xs =>
      have hne : (x :: xs).reverse ≠ [] := by simp
      simp only [List.isEmpty_cons, Bool.false_or, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      have happ := headD_append_left (r := [b]) (d := false) hne
      simp only [List.reverse_cons] at happ ⊢
      rw [happ]
      constructor
      · intro hh; right; exact hh
      · rintro (⟨_, hc⟩ | hh)
        · cases hc
        · exact hh

/-- Every `encodeNatB n` satisfies `isCanonNatB`. -/
theorem isCanonNatB_encodeNatB (n : Nat) : isCanonNatB (encodeNatB n) = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [encodeNatB, isCanonNatB]
      | succ m =>
          simp only [encodeNatB]
          have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
          have hcan := ih _ hdiv
          rw [isCanonNatB_cons_iff]
          cases hq : (m + 1) / 2 with
          | zero =>
              have hm0 : m = 0 := by omega
              subst hm0
              left
              simp [encodeNatB]
          | succ k =>
              right
              have hne : encodeNatB (k + 1) ≠ [] := by simp [encodeNatB]
              exact ⟨hne, by rw [← hq]; exact hcan⟩

private theorem decodeNatB_pos_of_canon_ne {w : BWord} (hc : isCanonNatB w = true)
    (hne : w ≠ []) : 0 < decodeNatB w := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | cons b bs ih =>
      rw [isCanonNatB_cons_iff] at hc
      rcases hc with ⟨rfl, rfl⟩ | ⟨hnbs, hcbs⟩
      · simp
      · have hpos := ih hcbs hnbs
        simp only [decodeNatB_cons]
        omega

/-- Canonical binary words decode injectively. -/
theorem eq_of_isCanonNatB_decode_eq {a b : BWord}
    (ha : isCanonNatB a = true) (hb : isCanonNatB b = true)
    (heq : decodeNatB a = decodeNatB b) : a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons x xs =>
          have hpos := decodeNatB_pos_of_canon_ne hb (by simp)
          simp only [decodeNatB_nil] at heq
          omega
  | cons x xs ih =>
      cases b with
      | nil =>
          have hpos := decodeNatB_pos_of_canon_ne ha (by simp)
          simp only [decodeNatB_nil] at heq
          omega
      | cons y ys =>
          simp only [decodeNatB_cons] at heq
          have hbit : x = y := by cases x <;> cases y <;> simp_all <;> omega
          subst hbit
          have hdec : decodeNatB xs = decodeNatB ys := by cases x <;> simp_all
          rw [isCanonNatB_cons_iff] at ha hb
          rcases ha with ⟨rfl, rfl⟩ | ⟨hne1, hca⟩
          · rcases hb with ⟨_, rfl⟩ | ⟨hne2, hcb⟩
            · rfl
            · have hpos := decodeNatB_pos_of_canon_ne hcb hne2
              simp only [decodeNatB_nil] at hdec
              omega
          · rcases hb with ⟨rfl, rfl⟩ | ⟨hne2, hcb⟩
            · have hpos := decodeNatB_pos_of_canon_ne hca hne1
              simp only [decodeNatB_nil] at hdec
              omega
            · rw [ih hca hcb hdec]

/-- Every canonical binary word equals `encodeNatB (decodeNatB w)`. -/
theorem encodeNatB_decodeNatB {w : BWord} (hw : isCanonNatB w = true) :
    encodeNatB (decodeNatB w) = w :=
  eq_of_isCanonNatB_decode_eq (isCanonNatB_encodeNatB _) hw (decodeNatB_encodeNatB _)

/-- Canonicalize a little-endian binary word by removing trailing `false` bits. -/
def trimZerosW (w : BWord) : BWord :=
  w.reverse.foldl (fun acc b => if acc.isEmpty then (if b then [true] else []) else b :: acc) []

/-- `trimZerosW` produces a canonical word with identical `decodeNatB` value and `≤ w.length`. -/
theorem trimZerosW_spec (w : BWord) :
    isCanonNatB (trimZerosW w) = true ∧
      decodeNatB (trimZerosW w) = decodeNatB w ∧
      (trimZerosW w).length ≤ w.length := by
  dsimp only [trimZerosW]
  induction w with
  | nil => simp [isCanonNatB]
  | cons b bs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih with ⟨hc, hd, hlen⟩
      cases hacc : (bs.reverse.foldl (fun acc b =>
          if acc.isEmpty then if b then [true] else [] else b :: acc) []) with
      | nil =>
          rw [hacc] at hc hd hlen
          cases b
          · simp only [List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true, List.length_nil]
            refine ⟨rfl, ?_, Nat.zero_le _⟩
            simp only [decodeNatB_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have hz : decodeNatB bs = 0 := by simpa [decodeNatB_nil] using hd.symm
            simp [hz]
          · simp only [List.isEmpty_nil, ↓reduceIte, List.length_singleton]
            refine ⟨rfl, ?_, by simp⟩
            simp only [decodeNatB_cons, ↓reduceIte, decodeNatB_nil, Nat.mul_zero]
            have hz : decodeNatB bs = 0 := by simpa [decodeNatB_nil] using hd.symm
            simp [hz]
      | cons hdAcc tlAcc =>
          rw [hacc] at hc hd hlen
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen ⊢
          refine ⟨?_, ?_, by omega⟩
          · rw [isCanonNatB_cons_iff]
            exact Or.inr ⟨by simp, hc⟩
          · simp only [decodeNatB_cons, hd]

/-- Recognizing canonical binary `Nat` words lies in `CorePolyTimeFn`. -/
theorem core_isCanonNatB_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isCanonNatB (f x)]) := by
  have h1 := core_isNil_of hf
  have h2 := core_headBool_of (core_revW_of hf)
  refine (core_ite h1 (core_const [true]) (core_ite h2 (core_const [true]) (core_const [false]))).of_eq
    fun x => by
      dsimp only [isCanonNatB]
      cases List.isEmpty (f x) <;> cases List.headD (f x).reverse false <;> rfl

/-- Canonicalizing `trimZerosW` lies in `CorePolyTimeFn`. -/
theorem core_trimZerosW_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => trimZerosW (f x)) := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc
    else
      let b := rem.headD false
      let out := sndWord acc
      pairWord rem.tail (if out.isEmpty then (if b then [true] else []) else b :: out)
  have hacc : CorePolyTimeFn (fun p : BWord => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hb := core_headBool_of hrem
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_ite (core_isNil_of hout)
          (core_ite hb (core_const [true]) (core_const []))
          (core_ite hb (core_consBit_of hout true) (core_consBit_of hout false))))).of_eq
      fun p => by
        dsimp only [step]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons c _ =>
            cases List.isEmpty (sndWord (fstWord (sndWord p))) <;> cases c <;> rfl
  obtain ⟨Cf, Df, _, hCf⟩ := core_out_bound hf
  let hrev := core_revW_of hf
  have hloop := core_loopBits_bounded hrev (core_pair hrev (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ (f u).length)
    (2 * Cf + 2) Df
    (fun u => ⟨(f u).reverse, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha
      have hfu := hCf u
      have h1 : 1 ≤ (u.length + 1) ^ Df := pow_pos_of_pos (Nat.succ_pos _) Df
      have hbd : 2 * rem.length + out.length + 1 ≤ (2 * Cf + 2) * (u.length + 1) ^ Df := by
        rw [Nat.add_mul, Nat.mul_assoc]; omega
      refine ⟨by rw [pairWord_length]; exact hbd, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs =>
          refine ⟨rs, if out.isEmpty then (if b then [true] else []) else b :: out,
            by simp [step], ?_⟩
          cases out with
          | nil =>
              cases b <;> simp only [List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true,
                List.length_nil, List.length_cons] at hl ⊢ <;> omega
          | cons _ _ =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                at hl ⊢
              omega)
  have hfold : ∀ (xs rem out u : BWord), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (rem.foldl (fun a b =>
          if a.isEmpty then (if b then [true] else []) else b :: a) out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            exact ih rs _ u (Nat.succ.inj h)
  exact (core_snd_of hloop).of_eq fun x => by
    simpa [trimZerosW, sndWord_pairWord] using
      congrArg sndWord (hfold (f x).reverse (f x).reverse [] x rfl)

/-- Fold over a constant-bit step function equals `List.replicate` of the clock length. -/
theorem foldl_const_step {α β : Type} (step : α → α) (init : α) :
    ∀ (xs : List β), xs.foldl (fun a _ => step a) init =
      (List.replicate xs.length false).foldl (fun a _ => step a) init := by
  intro xs
  induction xs generalizing init with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.foldl_cons, List.length_cons, List.replicate_succ]
      exact ih (step init)

private def addNatStep (acc : BWord) : BWord :=
  let rems := fstWord acc
  let remA := fstWord rems
  let remB := sndWord rems
  let state := sndWord acc
  let carry := (fstWord state).headD false
  let revOut := sndWord state
  if remA.isEmpty && remB.isEmpty then
    if carry then pairWord (pairWord [] []) (pairWord [false] (true :: revOut)) else acc
  else
    let bA := remA.headD false
    let bB := remB.headD false
    let sumBit := (bA ^^ bB) ^^ carry
    let nextCarry := (bA && bB) || (carry && (bA ^^ bB))
    pairWord (pairWord remA.tail remB.tail) (pairWord [nextCarry] (sumBit :: revOut))

/-- Binary `Nat` addition returning canonical `isCanonNatB` result. -/
def addNatB (a b : BWord) : BWord :=
  let init := pairWord (pairWord a b) (pairWord [false] [])
  let res := (pairWord a b).foldl (fun acc _ => addNatStep acc) init
  trimZerosW (sndWord (sndWord res)).reverse

private theorem addNatStep_done (m : Nat) (ro : BWord) :
    (List.replicate m false).foldl (fun acc _ => addNatStep acc)
      (pairWord (pairWord [] []) (pairWord [false] ro)) =
      pairWord (pairWord [] []) (pairWord [false] ro) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
      simp only [List.replicate_succ, List.foldl_cons]
      have hs : addNatStep (pairWord (pairWord [] []) (pairWord [false] ro)) =
          pairWord (pairWord [] []) (pairWord [false] ro) := by
        simp [addNatStep]
      rw [hs]
      exact ihm

private theorem addNatStep_invariant : ∀ k (remA remB revOut : BWord) (carry : Bool),
    remA.length + remB.length + 1 ≤ k →
    let res := (List.replicate k false).foldl (fun acc _ => addNatStep acc)
      (pairWord (pairWord remA remB) (pairWord [carry] revOut))
    ∃ finalOut, res = pairWord (pairWord [] []) (pairWord [false] finalOut) ∧
      decodeNatB finalOut.reverse =
        decodeNatB revOut.reverse +
          2 ^ revOut.length * (decodeNatB remA + decodeNatB remB + if carry then 1 else 0) ∧
      finalOut.length ≤ revOut.length + max remA.length remB.length + 1 := by
  intro k
  induction k with
  | zero =>
      intro remA remB revOut carry hle
      omega
  | succ k ih =>
      intro remA remB revOut carry hle
      simp only [List.replicate_succ, List.foldl_cons]
      have stepEq : addNatStep (pairWord (pairWord remA remB) (pairWord [carry] revOut)) =
          if remA.isEmpty && remB.isEmpty then
            if carry then pairWord (pairWord [] []) (pairWord [false] (true :: revOut))
            else pairWord (pairWord remA remB) (pairWord [carry] revOut)
          else
            let bA := remA.headD false
            let bB := remB.headD false
            let sumBit := (bA ^^ bB) ^^ carry
            let nextCarry := (bA && bB) || (carry && (bA ^^ bB))
            pairWord (pairWord remA.tail remB.tail) (pairWord [nextCarry] (sumBit :: revOut)) := by
        simp only [addNatStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      rw [stepEq]
      cases remA with
      | nil =>
          cases remB with
          | nil =>
              cases carry
              · simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte, Bool.false_eq_true]
                exact ⟨revOut, addNatStep_done k revOut, by simp, by simp⟩
              · simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte]
                refine ⟨true :: revOut, addNatStep_done k (true :: revOut), ?_, by simp⟩
                simp only [List.reverse_cons, decodeNatB_append_singleton]
                simp
          | cons bB bsB =>
              simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, List.tail_nil, List.headD_nil, List.tail_cons, List.headD_cons]
              have hrem : ([] : BWord).length + bsB.length + 1 ≤ k := by
                simp only [List.length_nil, List.length_cons] at hle ⊢
                omega
              let sumBit := (false ^^ bB) ^^ carry
              let nextCarry := (false && bB) || (carry && (false ^^ bB))
              have hrec := ih [] bsB (sumBit :: revOut) nextCarry hrem
              rcases hrec with ⟨finalOut, heq, hdec, hlen⟩
              refine ⟨finalOut, heq, ?_, (by
                simp only [List.length_cons, List.length_nil, Nat.zero_max] at hlen ⊢
                omega)⟩
              have hbit : (if sumBit then 1 else 0) + 2 * (if nextCarry then 1 else 0) =
                  (if bB then 1 else 0) + (if carry then 1 else 0) := by
                cases bB <;> cases carry <;> decide
              have hpow : 2 ^ (sumBit :: revOut).length = 2 * 2 ^ revOut.length := by
                simp [Nat.pow_succ, Nat.mul_comm]
              rw [hdec]
              simp only [List.reverse_cons, decodeNatB_append_singleton, List.length_reverse,
                decodeNatB_nil, decodeNatB_cons, Nat.zero_add, hpow]
              calc
                decodeNatB revOut.reverse +
                    2 ^ revOut.length * (if sumBit then 1 else 0) +
                    2 * 2 ^ revOut.length * (decodeNatB bsB + if nextCarry then 1 else 0)
                  = decodeNatB revOut.reverse +
                      2 ^ revOut.length *
                        ((if sumBit then 1 else 0) + 2 * (if nextCarry then 1 else 0) +
                          2 * decodeNatB bsB) := by ring
                _ = decodeNatB revOut.reverse +
                      2 ^ revOut.length * (2 * decodeNatB bsB + (if bB then 1 else 0) +
                        if carry then 1 else 0) := by rw [hbit]; ring
      | cons bA bsA =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.headD_cons]
          have hltB : remB.tail.length ≤ remB.length := by cases remB <;> simp
          have hrem : bsA.length + remB.tail.length + 1 ≤ k := by
            simp only [List.length_cons] at hle
            omega
          let bB := remB.headD false
          let sumBit := (bA ^^ bB) ^^ carry
          let nextCarry := (bA && bB) || (carry && (bA ^^ bB))
          have hrec := ih bsA remB.tail (sumBit :: revOut) nextCarry hrem
          rcases hrec with ⟨finalOut, heq, hdec, hlen⟩
          refine ⟨finalOut, heq, ?_, (by
            have hmax : max bsA.length remB.tail.length + 1 ≤ max (bsA.length + 1) remB.length := by
              cases remB with
              | nil => simp
              | cons _ tb => simp only [List.tail_cons, List.length_cons]; omega
            simp only [List.length_cons] at hlen ⊢
            omega)⟩
          have hbit : (if sumBit then 1 else 0) + 2 * (if nextCarry then 1 else 0) =
              (if bA then 1 else 0) + (if bB then 1 else 0) + (if carry then 1 else 0) := by
            have h := fun (x y z : Bool) =>
              show (if (x ^^ y) ^^ z then 1 else 0) + 2 * (if (x && y) || (z && (x ^^ y)) then 1 else 0) =
                  (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) by
                cases x <;> cases y <;> cases z <;> decide
            exact h bA bB carry
          have hdecB : decodeNatB remB = 2 * decodeNatB remB.tail + (if bB then 1 else 0) := by
            cases remB with
            | nil => simp [bB]
            | cons x xs => simp [bB]
          have hpow : 2 ^ (sumBit :: revOut).length = 2 * 2 ^ revOut.length := by
            simp [Nat.pow_succ, Nat.mul_comm]
          rw [hdec]
          simp only [List.reverse_cons, decodeNatB_append_singleton, List.length_reverse,
            decodeNatB_cons, hdecB, hpow]
          calc
            decodeNatB revOut.reverse +
                2 ^ revOut.length * (if sumBit then 1 else 0) +
                2 * 2 ^ revOut.length * (decodeNatB bsA + decodeNatB remB.tail +
                  if nextCarry then 1 else 0)
              = decodeNatB revOut.reverse +
                  2 ^ revOut.length *
                    ((if sumBit then 1 else 0) + 2 * (if nextCarry then 1 else 0) +
                      2 * decodeNatB bsA + 2 * decodeNatB remB.tail) := by ring
            _ = decodeNatB revOut.reverse +
                  2 ^ revOut.length * ((2 * decodeNatB bsA + if bA then 1 else 0) +
                    (2 * decodeNatB remB.tail + if bB then 1 else 0) +
                    if carry then 1 else 0) := by rw [hbit]; ring

/-- Exact specification of `addNatB`: canonical result decoding to `decodeNatB a + decodeNatB b`. -/
theorem addNatB_spec (a b : BWord) :
    isCanonNatB (addNatB a b) = true ∧
      decodeNatB (addNatB a b) = decodeNatB a + decodeNatB b ∧
      (addNatB a b).length ≤ max a.length b.length + 1 := by
  dsimp only [addNatB]
  rw [foldl_const_step addNatStep]
  have hk : a.length + b.length + 1 ≤ (pairWord a b).length := by
    rw [pairWord_length]; omega
  obtain ⟨finalOut, heq, hdec, hlen⟩ := addNatStep_invariant (pairWord a b).length a b [] false hk
  simp only [List.reverse_nil, List.length_nil, Nat.pow_zero, Nat.one_mul,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, decodeNatB_nil, Nat.zero_add] at hdec hlen
  rw [heq]
  simp only [sndWord_pairWord]
  obtain ⟨hc, hd, hl⟩ := trimZerosW_spec finalOut.reverse
  refine ⟨hc, hd.trans hdec, ?_⟩
  simp only [List.length_reverse] at hl
  omega

/-- `addNatB` lifts through `CorePolyTimeFn`. -/
theorem core_addNatB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => addNatB (fa x) (fb x)) := by
  have hrems := core_fst_of (core_fst_of core_snd)
  have hremA := core_fst_of hrems
  have hremB := core_snd_of hrems
  have hst := core_snd_of (core_fst_of core_snd)
  have hcarry := core_headBool_of (core_fst_of hst)
  have hrevOut := core_snd_of hst
  have hbA := core_headBool_of hremA
  have hbB := core_headBool_of hremB
  have hxor1 := core_xorW hbA hbB
  have hsum := core_xorW hxor1 hcarry
  have hand1 := core_andW hbA hbB
  have hand2 := core_andW hcarry hxor1
  have hnc := core_orW hand1 hand2
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => addNatStep acc
  have hpairStep : CorePolyTimeFn (fun p : BWord =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_andW (core_isNil_of hremA) (core_isNil_of hremB))
      (core_ite hcarry
        (core_pair (core_const (pairWord [] []))
          (core_pair (core_const [false]) (core_consBit_of hrevOut true)))
        (core_fst_of core_snd))
      (core_pair (core_pair (core_tailW_of hremA) (core_tailW_of hremB))
        (core_pair (core_ite hnc (core_const [true]) (core_const [false]))
          (core_ite hsum (core_consBit_of hrevOut true) (core_consBit_of hrevOut false))))).of_eq
      fun p => by
        dsimp only [step, addNatStep]
        simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
        cases (fstWord (fstWord (fstWord (sndWord p)))).isEmpty &&
          (sndWord (fstWord (fstWord (sndWord p)))).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          congr 1
          · cases ((fstWord (fstWord (fstWord (sndWord p)))).headD false &&
              (sndWord (fstWord (fstWord (sndWord p)))).headD false ||
              (fstWord (sndWord (fstWord (sndWord p)))).headD false &&
              ((fstWord (fstWord (fstWord (sndWord p)))).headD false ^^
                (sndWord (fstWord (fstWord (sndWord p)))).headD false)) <;> rfl
          · cases (((fstWord (fstWord (fstWord (sndWord p)))).headD false ^^
              (sndWord (fstWord (fstWord (sndWord p)))).headD false) ^^
              (fstWord (sndWord (fstWord (sndWord p)))).headD false) <;> rfl
        · cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  obtain ⟨Ca, Da, _, hCa⟩ := core_out_bound hfa
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hfb
  let D := max Da Db
  let xsFn := fun x => pairWord (fa x) (fb x)
  have hxs : CorePolyTimeFn xsFn := core_pair hfa hfb
  have hinit : CorePolyTimeFn (fun x => pairWord (xsFn x) (pairWord [false] [])) :=
    core_pair hxs (core_const (pairWord [false] []))
  have hloop := core_loopBits_bounded hxs hinit hpairStep
    (fun u acc => ∃ rA rB rev c, acc = pairWord (pairWord rA rB) (pairWord [c] rev) ∧
      max rA.length rB.length + rev.length + (if rA.isEmpty && rB.isEmpty && !c then 0 else 1) ≤
        max (fa u).length (fb u).length + 1)
    (8 * (Ca + Cb) + 12) D
    (fun u => ⟨fa u, fb u, [], false, rfl, by cases (fa u).isEmpty && (fb u).isEmpty <;> simp⟩)
    (fun u _ acc ⟨rA, rB, rev, c, ha, hl⟩ => by
      subst ha
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := pow_pos_of_pos hn D
      have hA_le : (fa u).length ≤ Ca * (u.length + 1) ^ D :=
        le_trans (hCa u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hB_le : (fb u).length ≤ Cb * (u.length + 1) ^ D :=
        le_trans (hCb u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have hbd : 2 * (2 * rA.length + rB.length + 1) + (2 * 1 + rev.length + 1) + 1 ≤
          (8 * (Ca + Cb) + 12) * (u.length + 1) ^ D := by
        have hring : (8 * (Ca + Cb) + 12) * (u.length + 1) ^ D =
            8 * (Ca * (u.length + 1) ^ D) + 8 * (Cb * (u.length + 1) ^ D) + 12 * (u.length + 1) ^ D := by
          ring
        rw [hring]
        omega
      refine ⟨by simpa only [pairWord_length, List.length_singleton] using hbd, ?_⟩
      dsimp only [step, addNatStep]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      cases rA with
      | nil =>
          cases rB with
          | nil =>
              cases c
              · exact ⟨[], [], rev, false, rfl, hl⟩
              · exact ⟨[], [], true :: rev, false, rfl, by
                  simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
                    ↓reduceIte, List.length_nil, max_self, Nat.zero_add, Bool.not_false,
                    Bool.and_self, List.length_cons, Nat.add_zero] at hl ⊢
                  omega⟩
          | cons bB bsB =>
              simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, List.tail_nil, List.headD_nil, List.tail_cons, List.headD_cons]
              refine ⟨[], bsB, _, _, rfl, ?_⟩
              simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.true_and, Bool.and_false,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil,
                List.length_cons, Nat.zero_max] at hl ⊢
              split <;> omega
      | cons bA bsA =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.headD_cons]
          refine ⟨bsA, rB.tail, _, _, rfl, ?_⟩
          have hmax : max bsA.length rB.tail.length + 1 ≤ max (bsA.length + 1) rB.length := by
            cases rB with
            | nil => simp
            | cons _ tb => simp only [List.tail_cons, List.length_cons]; omega
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hl ⊢
          split <;> omega)
  exact (core_trimZerosW_of (core_revW_of (core_snd_of (core_snd_of hloop)))).of_eq fun _ => rfl

private def subNatStep (acc : BWord) : BWord :=
  let rems := fstWord acc
  let remA := fstWord rems
  let remB := sndWord rems
  let state := sndWord acc
  let borrow := (fstWord state).headD false
  let revOut := sndWord state
  if remA.isEmpty && remB.isEmpty then acc
  else
    let bA := remA.headD false
    let bB := remB.headD false
    let diffBit := (bA ^^ bB) ^^ borrow
    let nextBorrow := (!bA && (bB || borrow)) || (bB && borrow)
    pairWord (pairWord remA.tail remB.tail) (pairWord [nextBorrow] (diffBit :: revOut))

/-- Binary `Nat` subtraction (`decodeNatB b ≤ decodeNatB a`). -/
def subNatB (a b : BWord) : BWord :=
  let init := pairWord (pairWord a b) (pairWord [false] [])
  let res := (pairWord a b).foldl (fun acc _ => subNatStep acc) init
  trimZerosW (sndWord (sndWord res)).reverse

private theorem subNatStep_done (m : Nat) (fb : Bool) (ro : BWord) :
    (List.replicate m false).foldl (fun acc _ => subNatStep acc)
      (pairWord (pairWord [] []) (pairWord [fb] ro)) =
      pairWord (pairWord [] []) (pairWord [fb] ro) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
      simp only [List.replicate_succ, List.foldl_cons]
      have hs : subNatStep (pairWord (pairWord [] []) (pairWord [fb] ro)) =
          pairWord (pairWord [] []) (pairWord [fb] ro) := by
        simp [subNatStep]
      rw [hs]
      exact ihm

private theorem subNatStep_invariant : ∀ k (remA remB revOut : BWord) (borrow : Bool),
    remA.length + remB.length ≤ k →
    let res := (List.replicate k false).foldl (fun acc _ => subNatStep acc)
      (pairWord (pairWord remA remB) (pairWord [borrow] revOut))
    ∃ finalOut finalBorrow, res = pairWord (pairWord [] []) (pairWord [finalBorrow] finalOut) ∧
      decodeNatB finalOut.reverse +
          2 ^ revOut.length * (decodeNatB remB + if borrow then 1 else 0) =
        decodeNatB revOut.reverse + 2 ^ revOut.length * decodeNatB remA +
          (if finalBorrow then 2 ^ finalOut.length else 0) ∧
      finalOut.length ≤ revOut.length + max remA.length remB.length := by
  intro k
  induction k with
  | zero =>
      intro remA remB revOut borrow hle
      have ha : remA = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb : remB = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ha hb
      refine ⟨revOut, borrow, rfl, by cases borrow <;> simp, by simp⟩
  | succ k ih =>
      intro remA remB revOut borrow hle
      simp only [List.replicate_succ, List.foldl_cons]
      have stepEq : subNatStep (pairWord (pairWord remA remB) (pairWord [borrow] revOut)) =
          if remA.isEmpty && remB.isEmpty then
            pairWord (pairWord remA remB) (pairWord [borrow] revOut)
          else
            let bA := remA.headD false
            let bB := remB.headD false
            let diffBit := (bA ^^ bB) ^^ borrow
            let nextBorrow := (!bA && (bB || borrow)) || (bB && borrow)
            pairWord (pairWord remA.tail remB.tail) (pairWord [nextBorrow] (diffBit :: revOut)) := by
        simp only [subNatStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      rw [stepEq]
      cases remA with
      | nil =>
          cases remB with
          | nil =>
              simp only [List.isEmpty_nil, Bool.and_self, ↓reduceIte]
              refine ⟨revOut, borrow, subNatStep_done k borrow revOut, ?_, by simp⟩
              cases borrow <;> simp
          | cons bB bsB =>
              simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, List.tail_nil, List.headD_nil, List.tail_cons, List.headD_cons]
              have hrem : ([] : BWord).length + bsB.length ≤ k := by
                simp only [List.length_nil, List.length_cons] at hle ⊢; omega
              let diffBit := (false ^^ bB) ^^ borrow
              let nextBorrow := (!false && (bB || borrow)) || (bB && borrow)
              have hrec := ih [] bsB (diffBit :: revOut) nextBorrow hrem
              rcases hrec with ⟨finalOut, finalBorrow, heq, hdec, hlen⟩
              refine ⟨finalOut, finalBorrow, heq, ?_, (by
                simp only [List.length_cons, List.length_nil, Nat.zero_max] at hlen ⊢
                omega)⟩
              have hbit_lin : (if diffBit then 1 else 0) + (if bB then 1 else 0) +
                  (if borrow then 1 else 0) = 2 * (if nextBorrow then 1 else 0) := by
                cases bB <;> cases borrow <;> decide
              have hpow : 2 ^ (diffBit :: revOut).length = 2 * 2 ^ revOut.length := by
                simp [Nat.pow_succ, Nat.mul_comm]
              simp only [List.reverse_cons, decodeNatB_append_singleton, List.length_reverse,
                hpow, decodeNatB_nil, Nat.mul_zero, Nat.add_zero] at hdec ⊢
              simp only [decodeNatB_cons]
              have hmul : 2 ^ revOut.length * ((if diffBit then 1 else 0) + (if bB then 1 else 0) +
                  (if borrow then 1 else 0)) = 2 ^ revOut.length * (2 * (if nextBorrow then 1 else 0)) :=
                congrArg (2 ^ revOut.length * ·) hbit_lin
              ring_nf at hdec hmul ⊢
              linarith
      | cons bA bsA =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.headD_cons]
          have hltB : remB.tail.length ≤ remB.length := by cases remB <;> simp
          have hrem : bsA.length + remB.tail.length ≤ k := by
            simp only [List.length_cons] at hle; omega
          let bB := remB.headD false
          let diffBit := (bA ^^ bB) ^^ borrow
          let nextBorrow := (!bA && (bB || borrow)) || (bB && borrow)
          have hrec := ih bsA remB.tail (diffBit :: revOut) nextBorrow hrem
          rcases hrec with ⟨finalOut, finalBorrow, heq, hdec, hlen⟩
          refine ⟨finalOut, finalBorrow, heq, ?_, (by
            have hmax : max bsA.length remB.tail.length + 1 ≤ max (bsA.length + 1) remB.length := by
              cases remB with
              | nil => simp
              | cons _ tb => simp only [List.tail_cons, List.length_cons]; omega
            simp only [List.length_cons] at hlen ⊢
            omega)⟩
          have hdecB : decodeNatB remB = 2 * decodeNatB remB.tail + (if bB then 1 else 0) := by
            cases remB with
            | nil => simp [bB]
            | cons x xs => simp [bB]
          have hbit_lin : (if diffBit then 1 else 0) + (if bB then 1 else 0) +
              (if borrow then 1 else 0) =
              (if bA then 1 else 0) + 2 * (if nextBorrow then 1 else 0) := by
            have h := fun (x y z : Bool) =>
              show (if (x ^^ y) ^^ z then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) =
                  (if x then 1 else 0) + 2 * (if (!x && (y || z)) || (y && z) then 1 else 0) by
                cases x <;> cases y <;> cases z <;> decide
            exact h bA bB borrow
          have hpow : 2 ^ (diffBit :: revOut).length = 2 * 2 ^ revOut.length := by
            simp [Nat.pow_succ, Nat.mul_comm]
          simp only [List.reverse_cons, decodeNatB_append_singleton, List.length_reverse,
            hpow, decodeNatB_cons, hdecB] at hdec ⊢
          have hmul : 2 ^ revOut.length * ((if diffBit then 1 else 0) + (if bB then 1 else 0) +
              (if borrow then 1 else 0)) = 2 ^ revOut.length * ((if bA then 1 else 0) +
              2 * (if nextBorrow then 1 else 0)) := congrArg (2 ^ revOut.length * ·) hbit_lin
          ring_nf at hdec hmul ⊢
          linarith

/-- Exact specification of `subNatB` whenever `decodeNatB b ≤ decodeNatB a`. -/
theorem subNatB_spec {a b : BWord} (hle : decodeNatB b ≤ decodeNatB a) :
    isCanonNatB (subNatB a b) = true ∧
      decodeNatB (subNatB a b) = decodeNatB a - decodeNatB b ∧
      (subNatB a b).length ≤ max a.length b.length := by
  dsimp only [subNatB]
  rw [foldl_const_step subNatStep]
  have hk : a.length + b.length ≤ (pairWord a b).length := by
    rw [pairWord_length]; omega
  obtain ⟨finalOut, finalBorrow, heq, hdec, hlen⟩ :=
    subNatStep_invariant (pairWord a b).length a b [] false hk
  simp only [List.reverse_nil, List.length_nil, Nat.pow_zero, Nat.one_mul,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, decodeNatB_nil, Nat.zero_add] at hdec hlen
  have hfb : finalBorrow = false := by
    by_contra ht
    have hft : finalBorrow = true := by cases finalBorrow <;> simp_all
    rw [hft] at hdec
    simp only [↓reduceIte] at hdec
    have hlt := decodeNatB_lt_two_pow finalOut.reverse
    simp only [List.length_reverse] at hlt
    omega
  rw [hfb] at hdec
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hdec
  rw [heq]
  simp only [sndWord_pairWord]
  obtain ⟨hc, hd, hl⟩ := trimZerosW_spec finalOut.reverse
  refine ⟨hc, ?_, by simp only [List.length_reverse] at hl; omega⟩
  rw [hd]; omega

/-- `subNatB` lifts through `CorePolyTimeFn`. -/
theorem core_subNatB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => subNatB (fa x) (fb x)) := by
  have hrems := core_fst_of (core_fst_of core_snd)
  have hremA := core_fst_of hrems
  have hremB := core_snd_of hrems
  have hst := core_snd_of (core_fst_of core_snd)
  have hborrow := core_headBool_of (core_fst_of hst)
  have hrevOut := core_snd_of hst
  have hbA := core_headBool_of hremA
  have hbB := core_headBool_of hremB
  have hxor1 := core_xorW hbA hbB
  have hdiff := core_xorW hxor1 hborrow
  have hborOr := core_orW hbB hborrow
  have hnbA := core_notW hbA
  have hnb1 := core_andW hnbA hborOr
  have hnb2 := core_andW hbB hborrow
  have hnb := core_orW hnb1 hnb2
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => subNatStep acc
  have hpairStep : CorePolyTimeFn (fun p : BWord =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_andW (core_isNil_of hremA) (core_isNil_of hremB))
      (core_fst_of core_snd)
      (core_pair (core_pair (core_tailW_of hremA) (core_tailW_of hremB))
        (core_pair (core_ite hnb (core_const [true]) (core_const [false]))
          (core_ite hdiff (core_consBit_of hrevOut true) (core_consBit_of hrevOut false))))).of_eq
      fun p => by
        dsimp only [step, subNatStep]
        simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
        cases (fstWord (fstWord (fstWord (sndWord p)))).isEmpty &&
          (sndWord (fstWord (fstWord (sndWord p)))).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          congr 1
          · cases (!(fstWord (fstWord (fstWord (sndWord p)))).headD false &&
              ((sndWord (fstWord (fstWord (sndWord p)))).headD false ||
                (fstWord (sndWord (fstWord (sndWord p)))).headD false) ||
              (sndWord (fstWord (fstWord (sndWord p)))).headD false &&
                (fstWord (sndWord (fstWord (sndWord p)))).headD false) <;> rfl
          · cases (((fstWord (fstWord (fstWord (sndWord p)))).headD false ^^
              (sndWord (fstWord (fstWord (sndWord p)))).headD false) ^^
              (fstWord (sndWord (fstWord (sndWord p)))).headD false) <;> rfl
        · simp only [↓reduceIte]
  obtain ⟨Ca, Da, _, hCa⟩ := core_out_bound hfa
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hfb
  let D := max Da Db
  let xsFn := fun x => pairWord (fa x) (fb x)
  have hxs : CorePolyTimeFn xsFn := core_pair hfa hfb
  have hinit : CorePolyTimeFn (fun x => pairWord (xsFn x) (pairWord [false] [])) :=
    core_pair hxs (core_const (pairWord [false] []))
  have hloop := core_loopBits_bounded hxs hinit hpairStep
    (fun u acc => ∃ rA rB rev br, acc = pairWord (pairWord rA rB) (pairWord [br] rev) ∧
      max rA.length rB.length + rev.length ≤ max (fa u).length (fb u).length)
    (8 * (Ca + Cb) + 12) D
    (fun u => ⟨fa u, fb u, [], false, rfl, by simp⟩)
    (fun u _ acc ⟨rA, rB, rev, br, ha, hl⟩ => by
      subst ha
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := pow_pos_of_pos hn D
      have hA_le : (fa u).length ≤ Ca * (u.length + 1) ^ D :=
        le_trans (hCa u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hB_le : (fb u).length ≤ Cb * (u.length + 1) ^ D :=
        le_trans (hCb u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have hbd : 2 * (2 * rA.length + rB.length + 1) + (2 * 1 + rev.length + 1) + 1 ≤
          (8 * (Ca + Cb) + 12) * (u.length + 1) ^ D := by
        have hring : (8 * (Ca + Cb) + 12) * (u.length + 1) ^ D =
            8 * (Ca * (u.length + 1) ^ D) + 8 * (Cb * (u.length + 1) ^ D) + 12 * (u.length + 1) ^ D := by
          ring
        rw [hring]
        omega
      refine ⟨by simpa only [pairWord_length, List.length_singleton] using hbd, ?_⟩
      dsimp only [step, subNatStep]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      cases rA with
      | nil =>
          cases rB with
          | nil => exact ⟨[], [], rev, br, rfl, hl⟩
          | cons bB bsB =>
              simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, List.tail_nil, List.tail_cons, List.headD_nil, List.headD_cons]
              refine ⟨[], bsB, _, _, rfl, ?_⟩
              simp only [List.length_nil, List.length_cons, Nat.zero_max] at hl ⊢
              omega
      | cons bA bsA =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.headD_cons]
          refine ⟨bsA, rB.tail, _, _, rfl, ?_⟩
          cases rB <;> simp only [List.tail_nil, List.tail_cons, List.length_nil,
            List.length_cons] at hl ⊢ <;> omega)
  exact (core_trimZerosW_of (core_revW_of (core_snd_of (core_snd_of hloop)))).of_eq fun _ => rfl

private def ltNatStep (acc : BWord) : BWord :=
  let rems := fstWord acc
  let remA := fstWord rems
  let remB := sndWord rems
  let res := (sndWord acc).headD false
  if remA.isEmpty && remB.isEmpty then acc
  else
    let bA := remA.headD false
    let bB := remB.headD false
    let nextRes := if bA == bB then res else bB
    pairWord (pairWord remA.tail remB.tail) [nextRes]

/-- Strict less-than on little-endian binary `Nat` words. -/
def ltNatB (a b : BWord) : Bool :=
  let init := pairWord (pairWord a b) [false]
  (sndWord ((pairWord a b).foldl (fun acc _ => ltNatStep acc) init)).headD false

private theorem ltNatStep_done (m : Nat) (r : Bool) :
    (List.replicate m false).foldl (fun acc _ => ltNatStep acc) (pairWord (pairWord [] []) [r]) =
      pairWord (pairWord [] []) [r] := by
  induction m with
  | zero => rfl
  | succ m ihm =>
      simp only [List.replicate_succ, List.foldl_cons]
      have hs : ltNatStep (pairWord (pairWord [] []) [r]) = pairWord (pairWord [] []) [r] := by
        simp [ltNatStep]
      rw [hs]
      exact ihm

private theorem ltNatStep_invariant : ∀ k (remA remB : BWord) (res : Bool),
    max remA.length remB.length ≤ k →
    let out := sndWord ((List.replicate k false).foldl (fun acc _ => ltNatStep acc)
      (pairWord (pairWord remA remB) [res]))
    (out.headD false = true ↔
      (decodeNatB remA < decodeNatB remB ∨ (decodeNatB remA = decodeNatB remB ∧ res = true))) := by
  intro k
  induction k with
  | zero =>
      intro remA remB res hle
      have ha : remA = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hb : remB = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ha hb
      simp
    | succ k ih =>
      intro remA remB res hle
      simp only [List.replicate_succ, List.foldl_cons]
      cases remA with
      | nil =>
          cases remB with
          | nil =>
              have hs : ltNatStep (pairWord (pairWord [] []) [res]) = pairWord (pairWord [] []) [res] := by
                simp [ltNatStep]
              rw [hs, ltNatStep_done]
              simp
          | cons bB bsB =>
              have hs : ltNatStep (pairWord (pairWord [] (bB :: bsB)) [res]) =
                  pairWord (pairWord [] bsB) [if false == bB then res else bB] := by
                simp [ltNatStep]
              rw [hs]
              have hrec := ih [] bsB (if false == bB then res else bB)
                (by simp only [List.length_nil, List.length_cons, Nat.zero_max] at hle ⊢; omega)
              dsimp only at hrec
              rw [hrec]
              simp only [decodeNatB_nil, decodeNatB_cons]
              cases bB <;> cases res <;> simp <;> omega
      | cons bA bsA =>
          have hs : ltNatStep (pairWord (pairWord (bA :: bsA) remB) [res]) =
              pairWord (pairWord bsA remB.tail) [if bA == remB.headD false then res else remB.headD false] := by
            simp [ltNatStep]
          rw [hs]
          have hltB : remB.tail.length ≤ k := by
            cases remB with
            | nil => simp
            | cons _ tb => simp only [List.length_cons, List.tail_cons] at hle ⊢; omega
          have hrec := ih bsA remB.tail (if bA == remB.headD false then res else remB.headD false)
            (by simp only [List.length_cons] at hle; omega)
          dsimp only at hrec
          have hdecB : decodeNatB remB = 2 * decodeNatB remB.tail + (if remB.headD false then 1 else 0) := by
            cases remB <;> simp
          rw [hrec, decodeNatB_cons, hdecB]
          cases bA <;> cases remB.headD false <;> cases res <;> simp <;> omega

/-- Exact specification: `ltNatB a b = true ↔ decodeNatB a < decodeNatB b`. -/
theorem ltNatB_iff (a b : BWord) : ltNatB a b = true ↔ decodeNatB a < decodeNatB b := by
  dsimp only [ltNatB]
  rw [foldl_const_step ltNatStep]
  have hk : max a.length b.length ≤ (pairWord a b).length := by rw [pairWord_length]; omega
  simpa using ltNatStep_invariant (pairWord a b).length a b false hk

/-- `ltNatB` lifts through `CorePolyTimeFn`. -/
theorem core_ltNatB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [ltNatB (fa x) (fb x)]) := by
  have hrems := core_fst_of (core_fst_of core_snd)
  have hremA := core_fst_of hrems
  have hremB := core_snd_of hrems
  have hres := core_headBool_of (core_snd_of (core_fst_of core_snd))
  have hbA := core_headBool_of hremA
  have hbB := core_headBool_of hremB
  have hnext := core_ite (core_xorW hbA hbB) hbB hres
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => ltNatStep acc
  have hpairStep : CorePolyTimeFn (fun p : BWord =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_andW (core_isNil_of hremA) (core_isNil_of hremB))
      (core_fst_of core_snd)
      (core_pair (core_pair (core_tailW_of hremA) (core_tailW_of hremB)) hnext)).of_eq
      fun p => by
        dsimp only [step, ltNatStep]
        simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
        cases (fstWord (fstWord (fstWord (sndWord p)))).isEmpty &&
          (sndWord (fstWord (fstWord (sndWord p)))).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          cases (fstWord (fstWord (fstWord (sndWord p)))).headD false <;>
          cases (sndWord (fstWord (fstWord (sndWord p)))).headD false <;>
          cases (sndWord (fstWord (sndWord p))).headD false <;>
          rfl
        · simp only [↓reduceIte]
  obtain ⟨Ca, Da, _, hCa⟩ := core_out_bound hfa
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hfb
  let D := max Da Db
  let xsFn := fun x => pairWord (fa x) (fb x)
  have hxs : CorePolyTimeFn xsFn := core_pair hfa hfb
  have hinit : CorePolyTimeFn (fun x => pairWord (xsFn x) [false]) :=
    core_pair hxs (core_const [false])
  have hloop := core_loopBits_bounded hxs hinit hpairStep
    (fun u acc => ∃ rA rB r, acc = pairWord (pairWord rA rB) [r] ∧
      rA.length ≤ (fa u).length ∧ rB.length ≤ (fb u).length)
    (6 * (Ca + Cb) + 10) D
    (fun u => ⟨fa u, fb u, false, rfl, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨rA, rB, r, ha, hlA, hlB⟩ => by
      subst ha
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := pow_pos_of_pos hn D
      have hA_le : (fa u).length ≤ Ca * (u.length + 1) ^ D :=
        le_trans (hCa u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hB_le : (fb u).length ≤ Cb * (u.length + 1) ^ D :=
        le_trans (hCb u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have hbd : 2 * (2 * rA.length + rB.length + 1) + 1 + 1 ≤
          (6 * (Ca + Cb) + 10) * (u.length + 1) ^ D := by
        have hring : (6 * (Ca + Cb) + 10) * (u.length + 1) ^ D =
            6 * (Ca * (u.length + 1) ^ D) + 6 * (Cb * (u.length + 1) ^ D) + 10 * (u.length + 1) ^ D := by
          ring
        rw [hring]
        omega
      refine ⟨by simpa only [pairWord_length, List.length_singleton] using hbd, ?_⟩
      dsimp only [step, ltNatStep]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      cases rA with
      | nil =>
          cases rB with
          | nil => exact ⟨[], [], r, rfl, Nat.zero_le _, Nat.zero_le _⟩
          | cons bB bsB =>
              simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, List.tail_nil, List.tail_cons, List.headD_nil, List.headD_cons]
              exact ⟨[], bsB, _, rfl, Nat.zero_le _, by simp only [List.length_cons] at hlB; omega⟩
      | cons bA bsA =>
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.headD_cons]
          exact ⟨bsA, rB.tail, _, rfl, by simp only [List.length_cons] at hlA; omega, by
            have htl : rB.tail.length ≤ rB.length := by cases rB <;> simp
            omega⟩)
  exact (core_headBool_of (core_snd_of hloop)).of_eq fun x => rfl

private def mulNatStep (acc : BWord) : BWord :=
  let lhs := fstWord acc
  let remA := fstWord lhs
  let sumAcc := sndWord lhs
  let shiftedB := sndWord acc
  if remA.isEmpty then acc
  else
    let nextSum := if remA.headD false then addNatB sumAcc shiftedB else sumAcc
    let nextShift := if shiftedB.isEmpty then [] else false :: shiftedB
    pairWord (pairWord remA.tail nextSum) nextShift

/-- Binary `Nat` multiplication returning canonical `isCanonNatB` result. -/
def mulNatB (a b : BWord) : BWord :=
  let init := pairWord (pairWord a []) b
  let res := a.foldl (fun acc _ => mulNatStep acc) init
  trimZerosW (sndWord (fstWord res))

private theorem mulNatStep_foldl_eq :
    ∀ (xs remA sumAcc shiftedB : BWord),
      remA.length = xs.length →
      xs.foldl (fun acc _ => mulNatStep acc) (pairWord (pairWord remA sumAcc) shiftedB) =
        let fin := remA.foldl (fun p bit =>
          let s := p.1; let sh := p.2
          (if bit then addNatB s sh else s, if sh.isEmpty then [] else false :: sh)) (sumAcc, shiftedB)
        pairWord (pairWord [] fin.1) fin.2 := by
  intro xs
  induction xs with
  | nil =>
      intro remA sumAcc shiftedB h
      cases remA with
      | nil => rfl
      | cons _ _ => simp at h
  | cons _ xs ih =>
      intro remA sumAcc shiftedB h
      cases remA with
      | nil => simp at h
      | cons b rs =>
          simp only [List.foldl_cons, mulNatStep, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          exact ih rs _ _ (Nat.succ.inj h)

/-- Exact specification of `mulNatB`. -/
theorem mulNatB_spec (a b : BWord) :
    isCanonNatB (mulNatB a b) = true ∧
      decodeNatB (mulNatB a b) = decodeNatB a * decodeNatB b ∧
      (mulNatB a b).length ≤ max 0 b.length + a.length + a.length := by
  dsimp only [mulNatB]
  rw [mulNatStep_foldl_eq a a [] b rfl]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hgen : ∀ (remA sumAcc shiftedB : BWord),
      let fin := remA.foldl (fun p bit =>
        let s := p.1; let sh := p.2
        (if bit then addNatB s sh else s, if sh.isEmpty then [] else false :: sh)) (sumAcc, shiftedB)
      decodeNatB fin.1 = decodeNatB sumAcc + decodeNatB remA * decodeNatB shiftedB ∧
        fin.1.length ≤ max sumAcc.length shiftedB.length + remA.length := by
    intro remA
    induction remA with
    | nil =>
        intro sumAcc shiftedB
        simp only [List.foldl_nil, decodeNatB_nil, Nat.zero_mul, Nat.add_zero, List.length_nil]
        exact ⟨by simp, by simp⟩
    | cons bit rs ih =>
        intro sumAcc shiftedB
        simp only [List.foldl_cons]
        let s' := if bit then addNatB sumAcc shiftedB else sumAcc
        let sh' := if shiftedB.isEmpty then [] else false :: shiftedB
        obtain ⟨hdec, hlen⟩ := ih s' sh'
        have hdec_sh : decodeNatB sh' = 2 * decodeNatB shiftedB := by
          cases shiftedB with
          | nil => simp [sh']
          | cons _ _ => simp [sh']
        have hdec_s : decodeNatB s' = decodeNatB sumAcc + (if bit then 1 else 0) * decodeNatB shiftedB := by
          cases bit
          · simp [s']
          · simp [s', (addNatB_spec sumAcc shiftedB).2.1]
        have hs'len : s'.length ≤ max sumAcc.length shiftedB.length + 1 := by
          cases bit
          · simp [s']; exact le_trans (le_max_left _ _) (Nat.le_succ _)
          · simpa [s'] using (addNatB_spec sumAcc shiftedB).2.2
        have hsh'len : sh'.length ≤ shiftedB.length + 1 := by
          cases shiftedB <;> simp [sh']
        have hmax_le : max s'.length sh'.length ≤ max sumAcc.length shiftedB.length + 1 := by
          omega
        refine ⟨?_, ?_⟩
        · rw [hdec, hdec_s, hdec_sh, decodeNatB_cons]
          ring
        · exact le_trans hlen (by
            dsimp only [s', sh'] at hmax_le ⊢
            simp only [List.length_cons]
            omega)
  obtain ⟨hdec, hlen⟩ := hgen a [] b
  simp only [decodeNatB_nil, Nat.zero_add, List.length_nil, Nat.zero_max] at hdec hlen
  obtain ⟨hc, hd, hl⟩ := trimZerosW_spec _
  refine ⟨hc, hd.trans hdec, by omega⟩

/-- `mulNatB` lifts through `CorePolyTimeFn`. -/
theorem core_mulNatB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => mulNatB (fa x) (fb x)) := by
  have hacc := core_fst_of core_snd
  have hlhs := core_fst_of hacc
  have hrem := core_fst_of hlhs
  have hsum := core_snd_of hlhs
  have hsh := core_snd_of hacc
  have hnextSum := core_ite (core_headBool_of hrem) (core_addNatB_of hsum hsh) hsum
  have hnextShift := core_ite (core_isNil_of hsh) (core_const []) (core_consBit_of hsh false)
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => mulNatStep acc
  have hpairStep : CorePolyTimeFn (fun p : BWord =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_pair (core_tailW_of hrem) hnextSum) hnextShift)).of_eq fun p => by
      dsimp only [step, mulNatStep]
      simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
  obtain ⟨Ca, Da, _, hCa⟩ := core_out_bound hfa
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hfb
  let D := max Da Db
  have hinit := core_pair (core_pair hfa (core_const [])) hfb
  have hloop := core_loopBits_bounded hfa hinit hpairStep
    (fun u acc => ∃ rem s sh, acc = pairWord (pairWord rem s) sh ∧
      rem.length ≤ (fa u).length ∧
      sh.length + rem.length ≤ (fa u).length + (fb u).length ∧
      s.length ≤ (fb u).length + 2 * ((fa u).length - rem.length) + 1)
    (12 * (Ca + Cb) + 12) D
    (fun u => ⟨fa u, [], fb u, rfl, le_rfl, by omega, by simp⟩)
    (fun u _ acc ⟨rem, s, sh, ha, hrl, hshl, hsl⟩ => by
      subst ha
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := pow_pos_of_pos hn D
      have hA_le : (fa u).length ≤ Ca * (u.length + 1) ^ D :=
        le_trans (hCa u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hB_le : (fb u).length ≤ Cb * (u.length + 1) ^ D :=
        le_trans (hCb u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have hbd : 2 * (2 * rem.length + s.length + 1) + sh.length + 1 ≤
          (12 * (Ca + Cb) + 12) * (u.length + 1) ^ D := by
        have hring : (12 * (Ca + Cb) + 12) * (u.length + 1) ^ D =
            12 * (Ca * (u.length + 1) ^ D) + 12 * (Cb * (u.length + 1) ^ D) + 12 * (u.length + 1) ^ D := by
          ring
        rw [hring]
        omega
      refine ⟨by simpa only [pairWord_length] using hbd, ?_⟩
      dsimp only [step, mulNatStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], s, sh, rfl, Nat.zero_le _, hshl, hsl⟩
      | cons bit rs =>
          refine ⟨rs, _, _, rfl, by simp only [List.length_cons] at hrl; omega, ?_, ?_⟩
          · cases sh <;> simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.length_nil, List.length_cons] at hrl hshl ⊢ <;> omega
          · have had : (addNatB s sh).length ≤ max s.length sh.length + 1 :=
              (addNatB_spec s sh).2.2
            cases bit
            · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hsl ⊢
              omega
            · simp only [List.headD_cons, ↓reduceIte, List.length_cons] at hrl hshl hsl ⊢; omega)
  exact (core_trimZerosW_of (core_snd_of (core_fst_of hloop))).of_eq fun _ => rfl

end BinaryNatWords

/-! ## Section 2: Canonical Signed Binary `Int` Words & Arithmetic -/

section BinaryIntWords

/-- Any word with `(unpairWord w).isSome = true` decomposes into `pairWord (fstWord w) (sndWord w)`. -/
theorem pairWord_of_unpair_isSome {w : BWord} (hu : (unpairWord w).isSome = true) :
    w = pairWord (fstWord w) (sndWord w) := by
  dsimp only [unpairWord] at hu
  rcases hp : SATCertificate.parseUnary w with _ | ⟨n, r⟩
  · simp [hp] at hu
  · simp only [hp] at hu
    split at hu
    · rename_i hle
      have hf : fstWord w = r.take n := by dsimp only [fstWord, unpairWord]; rw [hp]; simp [hle]
      have hs : sndWord w = r.drop n := by dsimp only [sndWord, unpairWord]; rw [hp]; simp [hle]
      rw [hf, hs]
      dsimp only [pairWord]
      rw [List.length_take_of_le hle, SATCertificate.parseUnary_sound hp, List.append_assoc,
        List.take_append_drop]
    · simp at hu

/-- Encode any integer into canonical signed binary `BWord`: `pairWord [isNeg] (encodeNatB z.natAbs)`.
Zero is uniquely encoded as `pairWord [false] []`. -/
def encodeIntB (z : Int) : BWord :=
  pairWord [decide (z < 0)] (encodeNatB z.natAbs)

/-- Decode a canonical signed binary word to `Int`. -/
def decodeIntB (w : BWord) : Int :=
  if fstWord w == [true] then -((decodeNatB (sndWord w) : Nat) : Int)
  else ((decodeNatB (sndWord w) : Nat) : Int)

/-- Construct a canonical `BinInt` from sign bit `neg` and possibly non-canonical magnitude `mag`. -/
def mkIntB (neg : Bool) (mag : BWord) : BWord :=
  let m := trimZerosW mag
  if m.isEmpty then pairWord [false] [] else pairWord [neg] m

/-- Computable recognizer for canonical signed binary `Int` words. -/
def isCanonIntB (w : BWord) : Bool :=
  let s := fstWord w
  let m := sndWord w
  (unpairWord w).isSome && isCanonNatB m &&
    if m.isEmpty then s == [false] else (s == [false] || s == [true])

/-- Exact round-trip `decodeIntB (encodeIntB z) = z` and canonicity `isCanonIntB (encodeIntB z) = true`. -/
theorem encodeIntB_spec (z : Int) :
    isCanonIntB (encodeIntB z) = true ∧ decodeIntB (encodeIntB z) = z := by
  dsimp only [encodeIntB, isCanonIntB, decodeIntB]
  simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
    isCanonNatB_encodeNatB, decodeNatB_encodeNatB, Bool.true_and]
  by_cases hz0 : z = 0
  · subst hz0; simp [encodeNatB]
  · have hpos_abs : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
    obtain ⟨m, hm⟩ : ∃ m, z.natAbs = m + 1 := ⟨z.natAbs - 1, by omega⟩
    have hne : encodeNatB z.natAbs ≠ [] := by rw [hm]; simp [encodeNatB]
    have hne_e : (encodeNatB z.natAbs).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    rw [hne_e]
    have hff : ([false] == [false]) = true := rfl
    have htt : ([true] == [true]) = true := rfl
    have hft : ([false] == [true]) = false := rfl
    by_cases hneg : z < 0
    · have hdec : decide (z < 0) = true := decide_eq_true hneg
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, htt, Bool.or_true]
      exact ⟨trivial, by rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)]; ring⟩
    · have hdec : decide (z < 0) = false := decide_eq_false hneg
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hff, hft, Bool.or_false]
      exact ⟨trivial, Int.natAbs_of_nonneg (Int.not_lt.mp hneg)⟩

/-- Every canonical signed word equals `encodeIntB (decodeIntB w)`. -/
theorem encodeIntB_decodeIntB {w : BWord} (hw : isCanonIntB w = true) :
    encodeIntB (decodeIntB w) = w := by
  dsimp only [isCanonIntB] at hw
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨hu, hcm⟩, hsig⟩
  have hpw := pairWord_of_unpair_isSome hu
  cases hm : (sndWord w).isEmpty with
  | true =>
      rw [hm] at hsig
      simp only [↓reduceIte, beq_iff_eq] at hsig
      have hm_nil : sndWord w = [] := by
        cases hmw : sndWord w with
        | nil => rfl
        | cons _ _ => rw [hmw] at hm; cases hm
      have hdz : decodeIntB w = 0 := by
        dsimp only [decodeIntB]
        rw [hsig, hm_nil]; rfl
      rw [hdz]
      conv_rhs => rw [hpw, hsig, hm_nil]
      simp [encodeIntB, encodeNatB]
  | false =>
      rw [hm] at hsig
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hsig
      have hne : sndWord w ≠ [] := List.isEmpty_eq_false_iff.mp hm
      have hpos : 0 < decodeNatB (sndWord w) := decodeNatB_pos_of_canon_ne hcm hne
      rcases hsig with hs0 | hs1
      · have hd : decodeIntB w = (decodeNatB (sndWord w) : Int) := by
          dsimp only [decodeIntB]
          rw [hs0]; rfl
        rw [hd]
        have hlt : ¬ ((decodeNatB (sndWord w) : Int) < 0) := by omega
        simp only [encodeIntB, decide_eq_false hlt, Int.natAbs_natCast, encodeNatB_decodeNatB hcm]
        conv_rhs => rw [hpw, hs0]
      · have hd : decodeIntB w = -((decodeNatB (sndWord w) : Int)) := by
          dsimp only [decodeIntB]
          rw [hs1]; rfl
        rw [hd]
        have hlt : -((decodeNatB (sndWord w) : Int)) < 0 := by omega
        simp only [encodeIntB, decide_eq_true hlt, Int.natAbs_neg, Int.natAbs_natCast,
          encodeNatB_decodeNatB hcm]
        conv_rhs => rw [hpw, hs1]

/-- Canonical binary `Int` recognition lies in `CorePolyTimeFn`. -/
theorem core_isCanonIntB_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isCanonIntB (f x)]) := by
  have hs := core_fst_of hf
  have hm := core_snd_of hf
  have h1 := core_andW (core_unpair_isSome_of hf) (core_isCanonNatB_of hm)
  have hzero := core_eq hs (core_const [false])
  have hone := core_eq hs (core_const [true])
  have hsig : CorePolyTimeFn (fun x =>
      [if (sndWord (f x)).isEmpty then fstWord (f x) == [false]
       else fstWord (f x) == [false] || fstWord (f x) == [true]]) :=
    (core_ite (core_isNil_of hm) hzero (core_orW hzero hone)).of_eq fun x => by
      simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
      cases (sndWord (f x)).isEmpty <;> rfl
  exact (core_andW h1 hsig).of_eq fun x => rfl

/-- Exact specification of `mkIntB`: builds canonical `encodeIntB` of signed integer. -/
theorem mkIntB_spec (neg : Bool) (mag : BWord) :
    mkIntB neg mag = encodeIntB (if neg then -(decodeNatB mag : Int) else (decodeNatB mag : Int)) := by
  dsimp only [mkIntB, encodeIntB]
  obtain ⟨hc, hd, _⟩ := trimZerosW_spec mag
  cases hm : (trimZerosW mag).isEmpty with
  | true =>
      have hnil : trimZerosW mag = [] := by cases ht : trimZerosW mag <;> simp_all
      have hdz : decodeNatB mag = 0 := by rw [← hd, hnil]; rfl
      rw [hdz]
      cases neg <;> simp [encodeNatB]
  | false =>
      have hne : trimZerosW mag ≠ [] := List.isEmpty_eq_false_iff.mp hm
      have hpos : 0 < decodeNatB mag := by rw [← hd]; exact decodeNatB_pos_of_canon_ne hc hne
      have henc : encodeNatB (decodeNatB mag) = trimZerosW mag := by
        rw [← hd]; exact encodeNatB_decodeNatB hc
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast, henc]
        have hn : decide ((decodeNatB mag : Int) < 0) = false := decide_eq_false (by omega)
        simp only [hn]
      · simp only [↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, henc]
        have hn : decide (-(decodeNatB mag : Int) < 0) = true := decide_eq_true (by omega)
        simp only [hn, Bool.false_eq_true, ↓reduceIte]

/-- Negation on canonical `BinInt` words. -/
def negIntB (w : BWord) : BWord :=
  mkIntB (!(fstWord w == [true])) (sndWord w)

/-- Addition on canonical `BinInt` words. -/
def addIntB (a b : BWord) : BWord :=
  let sA := fstWord a == [true]
  let mA := sndWord a
  let sB := fstWord b == [true]
  let mB := sndWord b
  if sA == sB then mkIntB sA (addNatB mA mB)
  else if ltNatB mA mB then mkIntB sB (subNatB mB mA)
  else mkIntB sA (subNatB mA mB)

/-- Multiplication on canonical `BinInt` words. -/
def mulIntB (a b : BWord) : BWord :=
  let sA := fstWord a == [true]
  let sB := fstWord b == [true]
  mkIntB (sA ^^ sB) (mulNatB (sndWord a) (sndWord b))

/-- Strict less-than `<` on canonical `BinInt` words. -/
def ltIntB (a b : BWord) : Bool :=
  let sA := fstWord a == [true]
  let mA := sndWord a
  let sB := fstWord b == [true]
  let mB := sndWord b
  if sA != sB then sA
  else if sA then ltNatB mB mA
  else ltNatB mA mB

/-- Less-than-or-equal `≤` on canonical `BinInt` words. -/
def leIntB (a b : BWord) : Bool :=
  !(ltIntB b a)

/-- Negation spec on canonical `BinInt`. -/
theorem negIntB_eq (a : BWord) :
    negIntB a = encodeIntB (-(decodeIntB a)) := by
  dsimp only [negIntB, decodeIntB]
  rw [mkIntB_spec]
  cases fstWord a == [true] <;> simp

/-- Addition spec on canonical `BinInt`. -/
theorem addIntB_eq (a b : BWord) :
    addIntB a b = encodeIntB (decodeIntB a + decodeIntB b) := by
  have hff : (false == false) = true := rfl
  have hft : (false == true) = false := rfl
  have htf : (true == false) = false := rfl
  have htt : (true == true) = true := rfl
  dsimp only [addIntB, decodeIntB]
  cases hsa : (fstWord a == [true]) <;> cases hsb : (fstWord b == [true]) <;>
    simp only [hff, hft, htf, htt, Bool.false_eq_true, ↓reduceIte]
  · rw [mkIntB_spec, (addNatB_spec _ _).2.1]
    simp [Nat.cast_add]
  · by_cases hlt : ltNatB (sndWord a) (sndWord b) = true
    · have hlt' : decodeNatB (sndWord a) < decodeNatB (sndWord b) := (ltNatB_iff _ _).mp hlt
      simp only [hlt, ↓reduceIte]
      rw [mkIntB_spec, (subNatB_spec (Nat.le_of_lt hlt')).2.1]
      simp only [↓reduceIte, Int.ofNat_sub (Nat.le_of_lt hlt')]
      congr 1; omega
    · have hge' : decodeNatB (sndWord b) ≤ decodeNatB (sndWord a) := by
        by_contra h; exact hlt ((ltNatB_iff _ _).mpr (by omega))
      have hltf := Bool.eq_false_iff.mpr hlt
      simp only [hltf, Bool.false_eq_true, ↓reduceIte]
      rw [mkIntB_spec, (subNatB_spec hge').2.1]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_sub hge']
      congr 1
  · by_cases hlt : ltNatB (sndWord a) (sndWord b) = true
    · have hlt' : decodeNatB (sndWord a) < decodeNatB (sndWord b) := (ltNatB_iff _ _).mp hlt
      simp only [hlt, ↓reduceIte]
      rw [mkIntB_spec, (subNatB_spec (Nat.le_of_lt hlt')).2.1]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_sub (Nat.le_of_lt hlt')]
      congr 1; omega
    · have hge' : decodeNatB (sndWord b) ≤ decodeNatB (sndWord a) := by
        by_contra h; exact hlt ((ltNatB_iff _ _).mpr (by omega))
      have hltf := Bool.eq_false_iff.mpr hlt
      simp only [hltf, Bool.false_eq_true, ↓reduceIte]
      rw [mkIntB_spec, (subNatB_spec hge').2.1]
      simp only [↓reduceIte, Int.ofNat_sub hge']
      congr 1; omega
  · rw [mkIntB_spec, (addNatB_spec _ _).2.1]
    simp only [↓reduceIte, Int.natCast_add]
    congr 1; omega

/-- Multiplication spec on canonical `BinInt`. -/
theorem mulIntB_eq (a b : BWord) :
    mulIntB a b = encodeIntB (decodeIntB a * decodeIntB b) := by
  dsimp only [mulIntB, decodeIntB]
  rw [mkIntB_spec, (mulNatB_spec _ _).2.1]
  cases fstWord a == [true] <;> cases fstWord b == [true] <;> simp [Nat.cast_mul]

/-- Strict `<` spec on canonical `BinInt`. -/
theorem ltIntB_iff (a b : BWord) (ha : isCanonIntB a = true) (hb : isCanonIntB b = true) :
    ltIntB a b = true ↔ decodeIntB a < decodeIntB b := by
  have hneg_pos : ∀ w, isCanonIntB w = true → (fstWord w == [true]) = true →
      0 < decodeNatB (sndWord w) := by
    intro w hw hneg
    dsimp only [isCanonIntB] at hw
    simp only [Bool.and_eq_true] at hw
    cases hm : (sndWord w).isEmpty with
    | true =>
        rw [hm] at hw
        simp only [↓reduceIte, beq_iff_eq] at hw
        have hfalse : fstWord w = [false] := hw.2
        rw [hfalse] at hneg
        cases hneg
    | false =>
        exact decodeNatB_pos_of_canon_ne hw.1.2 (List.isEmpty_eq_false_iff.mp hm)
  dsimp only [ltIntB, decodeIntB]
  cases hsa : (fstWord a == [true]) <;> cases hsb : (fstWord b == [true]) <;>
    simp only [bne_self_eq_false, Bool.false_bne, Bool.true_bne, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [ltNatB_iff]; omega
  · have hposB := hneg_pos b hb hsb
    simp only [false_iff]; omega
  · have hposA := hneg_pos a ha hsa
    simp only [true_iff]; omega
  · simp only [ltNatB_iff]; omega

/-- `≤` spec on canonical `BinInt`. -/
theorem leIntB_iff (a b : BWord) (ha : isCanonIntB a = true) (hb : isCanonIntB b = true) :
    leIntB a b = true ↔ decodeIntB a ≤ decodeIntB b := by
  dsimp only [leIntB]
  have h := ltIntB_iff b a hb ha
  cases hlt : ltIntB b a with
  | false =>
      simp only [Bool.not_false, true_iff]
      by_contra hnot
      have ht : true = false := (h.mpr (by omega)).symm.trans hlt
      cases ht
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      have hgt := h.mp hlt
      omega

/-- Constructing a canonical signed `BinInt` lies in `CorePolyTimeFn`. -/
theorem core_mkIntB_of {negFn : BWord → Bool} (hneg : CorePolyTimeFn (fun x => [negFn x]))
    {fmag : BWord → BWord} (hfmag : CorePolyTimeFn fmag) :
    CorePolyTimeFn (fun x => mkIntB (negFn x) (fmag x)) := by
  have hm := core_trimZerosW_of hfmag
  refine (core_ite (core_isNil_of hm) (core_const (pairWord [false] []))
    (core_pair (core_ite hneg (core_const [true]) (core_const [false])) hm)).of_eq fun x => ?_
  dsimp only [mkIntB]
  simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
  cases (trimZerosW (fmag x)).isEmpty <;> cases negFn x <;> rfl

/-- Negation on `BinInt` lies in `CorePolyTimeFn`. -/
theorem core_negIntB_of {fa : BWord → BWord} (hfa : CorePolyTimeFn fa) :
    CorePolyTimeFn (fun x => negIntB (fa x)) :=
  (core_mkIntB_of (core_notW (core_eq (core_fst_of hfa) (core_const [true]))) (core_snd_of hfa)).of_eq
    fun _ => rfl

/-- Addition on `BinInt` lies in `CorePolyTimeFn`. -/
theorem core_addIntB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => addIntB (fa x) (fb x)) := by
  have hsA := core_eq (core_fst_of hfa) (core_const [true])
  have hmA := core_snd_of hfa
  have hsB := core_eq (core_fst_of hfb) (core_const [true])
  have hmB := core_snd_of hfb
  have hsame := core_notW (core_xorW hsA hsB)
  have hsum := core_mkIntB_of hsA (core_addNatB_of hmA hmB)
  have hlt := core_ltNatB_of hmA hmB
  have hsubBA := core_mkIntB_of hsB (core_subNatB_of hmB hmA)
  have hsubAB := core_mkIntB_of hsA (core_subNatB_of hmA hmB)
  refine (core_ite hsame hsum (core_ite hlt hsubBA hsubAB)).of_eq fun x => ?_
  dsimp only [addIntB]
  simp only [List.head?_cons, Option.some.injEq, beq_iff_eq]
  cases (fstWord (fa x) == [true]) <;> cases (fstWord (fb x) == [true]) <;> rfl

/-- Multiplication on `BinInt` lies in `CorePolyTimeFn`. -/
theorem core_mulIntB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => mulIntB (fa x) (fb x)) := by
  have hsA := core_eq (core_fst_of hfa) (core_const [true])
  have hsB := core_eq (core_fst_of hfb) (core_const [true])
  exact (core_mkIntB_of (core_xorW hsA hsB)
    (core_mulNatB_of (core_snd_of hfa) (core_snd_of hfb))).of_eq fun _ => rfl

/-- Strict `<` on `BinInt` lies in `CorePolyTimeFn`. -/
theorem core_ltIntB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [ltIntB (fa x) (fb x)]) := by
  have hsA := core_eq (core_fst_of hfa) (core_const [true])
  have hmA := core_snd_of hfa
  have hsB := core_eq (core_fst_of hfb) (core_const [true])
  have hmB := core_snd_of hfb
  have hdiff := core_xorW hsA hsB
  refine (core_ite hdiff hsA (core_ite hsA (core_ltNatB_of hmB hmA) (core_ltNatB_of hmA hmB))).of_eq
    fun x => ?_
  dsimp only [ltIntB]
  simp only [List.head?_cons]
  cases (fstWord (fa x) == [true]) <;> cases (fstWord (fb x) == [true]) <;> rfl

/-- Non-strict `≤` on `BinInt` lies in `CorePolyTimeFn`. -/
theorem core_leIntB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [leIntB (fa x) (fb x)]) :=
  (core_notW (core_ltIntB_of hfb hfa)).of_eq fun _ => rfl

/-- Subtraction on canonical signed binary `Int` words. -/
def subIntB (a b : BWord) : BWord :=
  addIntB a (negIntB b)

/-- Subtraction spec on canonical `BinInt`. -/
theorem subIntB_eq (a b : BWord) :
    subIntB a b = encodeIntB (decodeIntB a - decodeIntB b) := by
  dsimp only [subIntB]
  rw [negIntB_eq, addIntB_eq, (encodeIntB_spec (-(decodeIntB b))).2]
  rfl

/-- Subtraction on `BinInt` lies in `CorePolyTimeFn`. -/
theorem core_subIntB_of {fa fb : BWord → BWord} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => subIntB (fa x) (fb x)) :=
  core_addIntB_of hfa (core_negIntB_of hfb)

/-- Bit-length bound `(encodeIntB z).length ≤ z.natAbs + 3`. -/
theorem encodeIntB_length_le (z : Int) : (encodeIntB z).length ≤ z.natAbs + 3 := by
  dsimp only [encodeIntB]
  rw [pairWord_length, List.length_singleton]
  have hle := encodeNatB_length_le z.natAbs
  omega
/-- Injectivity of canonical binary `Int` encoding `encodeIntB`. -/
theorem encodeIntB_inj {a b : Int} (h : encodeIntB a = encodeIntB b) : a = b := by
  have ha := (encodeIntB_spec a).2
  have hb := (encodeIntB_spec b).2
  rw [h] at ha
  exact ha.symm.trans hb

end BinaryIntWords

section DAGResToBoundedCP

open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_add intSum_sub
  intSum_mul_left intSum_congr)
open PNP.PudlakRealMonotoneCore

/-- Any element `x` of a list `xs` has bit-length at most `(encodePairList xs).length`. -/
theorem encodePairList_mem_length_le :
    ∀ {xs : List BWord} {x : BWord}, x ∈ xs → x.length ≤ (encodePairList xs).length := by
  intro xs x hx
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
      simp only [encodePairList, pairWord_length]
      rcases List.mem_cons.mp hx with rfl | htl
      · omega
      · have := ih htl; omega

/-- A list's length is at most `(encodePairList xs).length`. -/
theorem list_length_le_encodePairList (xs : List BWord) :
    xs.length ≤ (encodePairList xs).length := by
  induction xs with
  | nil => simp [encodePairList]
  | cons a tl ih =>
      simp only [encodePairList, pairWord_length, List.length_cons]
      omega

/-- Each clause `c ∈ cnf` has `(encodeClauseW c).length ≤ (encodeCNFW cnf).length`. -/
theorem encodeClauseW_length_le_cnf {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    (encodeClauseW c).length ≤ (encodeCNFW cnf).length :=
  encodePairList_mem_length_le (List.mem_map_of_mem hc)

/-- Each clause `c ∈ cnf` has length at most `(encodeCNFW cnf).length`. -/
theorem clause_length_le_cnfW {n : Nat} {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) :
    c.length ≤ (encodeCNFW cnf).length := by
  have h1 : c.length = (c.map encodeLitW).length := (List.length_map _).symm
  have h2 := list_length_le_encodePairList (c.map encodeLitW)
  have h3 := encodeClauseW_length_le_cnf hc
  dsimp only [encodeClauseW] at h3
  omega

private theorem memBool_iff_dag {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
      simp only [memBool, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      exact or_congr Iff.rfl ih

private theorem clauseIsTaut_iff_dag {n : Nat} (c : Clause n) :
    clauseIsTaut c = true ↔ ∃ v : Fin n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c := by
  dsimp only [clauseIsTaut]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, _, hpn⟩
    simp only [Bool.and_eq_true, clauseHasPos, clauseHasNeg] at hpn
    exact ⟨v, memBool_iff_dag.mp hpn.1, memBool_iff_dag.mp hpn.2⟩
  · rintro ⟨v, hp, hn⟩
    refine ⟨v, List.mem_finRange v, ?_⟩
    simp only [Bool.and_eq_true, clauseHasPos, clauseHasNeg]
    exact ⟨memBool_iff_dag.mpr hp, memBool_iff_dag.mpr hn⟩

private def countEqD {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, a => (if x = a then 1 else 0) + countEqD xs a

private theorem countEqD_pos_iff_mem {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    0 < countEqD xs x ↔ x ∈ xs := by
  induction xs with
  | nil => simp [countEqD]
  | cons a ls ih =>
      dsimp only [countEqD, List.mem_cons]
      by_cases h : a = x
      · subst h; simp
      · have hne : x ≠ a := fun h' => h h'.symm
        simp [h, hne, ih]

private theorem countEqD_le_length {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    countEqD xs x ≤ xs.length := by
  induction xs with
  | nil => simp [countEqD]
  | cons a ls ih =>
      dsimp only [countEqD, List.length_cons]
      split_ifs <;> omega

private theorem intSum_single_finRange' {n : Nat} (a : Fin n) {f : Fin n → Int}
    (hf : ∀ v : Fin n, v ≠ a → f v = 0) :
    intSum (List.finRange n) f = f a := by
  have hmem : a ∈ List.finRange n := List.mem_finRange a
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices h : ∀ (l : List (Fin n)), l.Nodup →
      (∀ v ∈ l, v ≠ a → f v = 0) →
      intSum l f = if a ∈ l then f a else 0 by
    have := h (List.finRange n) hnd (fun v _ hv => hf v hv)
    simpa [hmem] using this
  intro l
  induction l with
  | nil => intro _ _; simp [intSum_nil]
  | cons x xs ih =>
      intro hnd' hz
      have ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd'
      rw [intSum_cons, ih hxs_nd (fun v hv => hz v (List.mem_cons_of_mem _ hv))]
      by_cases hxa : x = a
      · subst hxa; simp [hx_nin]
      · have hfx := hz x List.mem_cons_self hxa
        rw [hfx, Int.zero_add]
        by_cases ha : a ∈ xs
        · simp [ha, List.mem_cons_of_mem x ha]
        · have : a ∉ x :: xs := fun hm => by
            rcases List.mem_cons.mp hm with rfl | h'
            · exact hxa rfl
            · exact ha h'
          simp [ha, this]

private theorem countLit_clause_eq' {n : Nat} (c : Clause n) (v : Fin n) (b : Bool) :
    intSum c (fun l => if l.var == v then (if l.sign == b then (1 : Int) else 0) else 0) =
      (countEqD c ⟨v, b⟩ : Int) := by
  induction c with
  | nil => simp [intSum_nil, countEqD]
  | cons l ls ih =>
      rw [intSum_cons, ih]
      dsimp only [countEqD]
      rcases l with ⟨w, s⟩
      by_cases hw : w = v
      · subst hw
        by_cases hsb : s = b
        · subst hsb; simp
        · have hne : (⟨w, s⟩ : Lit n) ≠ ⟨w, b⟩ := fun h => hsb (congrArg Lit.sign h)
          simp [hne, hsb]
      · have hne : (⟨w, s⟩ : Lit n) ≠ ⟨v, b⟩ := fun h => hw (congrArg Lit.var h)
        simp [hw, hne]

private theorem clauseToCPLineq_coeffs_eq_counts' {n : Nat} (c : Clause n) (v : Fin n) :
    (clauseToCPLineq c).coeffs v = (countEqD c ⟨v, true⟩ : Int) - (countEqD c ⟨v, false⟩ : Int) := by
  dsimp only [clauseToCPLineq]
  rw [← countLit_clause_eq' c v true, ← countLit_clause_eq' c v false, ← intSum_sub]
  refine intSum_congr fun l _ => ?_
  cases h : l.var == v <;> cases l.sign <;> simp

private theorem clauseToCPLineq_rhs_eq_sum_countNeg' {n : Nat} (c : Clause n) :
    (clauseToCPLineq c).rhs =
      1 - intSum (List.finRange n) (fun v => (countEqD c ⟨v, false⟩ : Int)) := by
  dsimp only [clauseToCPLineq]
  congr 1
  have hswap :
      intSum (List.finRange n) (fun v => (countEqD c ⟨v, false⟩ : Int)) =
        intSum c (fun l => if l.sign then (0 : Int) else 1) := by
    calc
      intSum (List.finRange n) (fun v => (countEqD c ⟨v, false⟩ : Int))
          = intSum (List.finRange n) (fun v =>
              intSum c (fun l => if l.var == v then (if l.sign == false then (1 : Int) else 0) else 0)) :=
            intSum_congr fun v _ => (countLit_clause_eq' c v false).symm
      _ = intSum c (fun l =>
            intSum (List.finRange n) (fun v =>
              if l.var == v then (if l.sign == false then (1 : Int) else 0) else 0)) := by
            induction c with
            | nil =>
                suffices h0 : ∀ l : List (Fin n), intSum l (fun _ => (0 : Int)) = 0 by exact h0 _
                intro l; induction l with
                | nil => simp [intSum_nil]
                | cons _ _ ih0 => simp [intSum_cons, ih0]
            | cons l ls ih => rw [intSum_cons, ← ih]; simp only [intSum_cons]; rw [intSum_add]
      _ = intSum c (fun l => if l.sign then (0 : Int) else 1) := by
            refine intSum_congr fun l _ => ?_
            rw [intSum_single_finRange' l.var]
            · cases l.sign <;> simp
            · intro v hv; have hne : (l.var == v) = false := decide_eq_false (Ne.symm hv); simp [hne]
  rw [hswap]

private theorem ceilDiv_one_sub_mul' (K : Nat) {M : Nat} (hM : 1 ≤ M) :
    ceilDiv (1 - (M : Int) * (K : Int)) M = 1 - (K : Int) := by
  dsimp only [ceilDiv]
  have hnum : -(1 - (M : Int) * (K : Int)) = ((M - 1 : Nat) : Int) + (M : Int) * ((K : Int) - 1) := by
    have hM1 : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
    rw [hM1, Int.mul_sub, Int.mul_one]; omega
  have hne : (M : Int) ≠ 0 := by omega
  have h0 : (0 : Int) ≤ ((M - 1 : Nat) : Int) := Int.natCast_nonneg _
  have hlt : ((M - 1 : Nat) : Int) < (M : Int) := by omega
  rw [hnum, Int.add_mul_ediv_left _ _ hne, Int.ediv_eq_zero_of_lt h0 hlt]
  omega

private def natSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + natSum xs f

/-- Structural bit-magnitude and index bound on a single `CPStep n`. -/
def StepFits {n : Nat} (maxC maxK maxD idxB : Nat) : CPStep n → Prop
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomClause c => c.length ≤ maxC
  | .add i j => i < idxB ∧ j < idxB
  | .scale k i => k ≤ maxK ∧ i < idxB
  | .div d i => 1 ≤ d ∧ d ≤ maxD ∧ i < idxB

private theorem StepFits.mono_idx {n maxC maxK maxD idxB₁ idxB₂ : Nat} {s : CPStep n}
    (hle : idxB₁ ≤ idxB₂) (hs : StepFits maxC maxK maxD idxB₁ s) :
    StepFits maxC maxK maxD idxB₂ s := by
  cases s with
  | axiomNonneg _ | axiomUpper _ | axiomClause _ => exact hs
  | add i j => exact ⟨Nat.lt_of_lt_of_le hs.1 hle, Nat.lt_of_lt_of_le hs.2 hle⟩
  | scale k i => exact ⟨hs.1, Nat.lt_of_lt_of_le hs.2 hle⟩
  | div d i => exact ⟨hs.1, hs.2.1, Nat.lt_of_lt_of_le hs.2.2 hle⟩

/-- Coefficient and RHS magnitude bound on a `CPLineq n`. -/
def LineFits {n : Nat} (maxCoeff maxRhs : Nat) (l : CPLineq n) : Prop :=
  (∀ v : Fin n, (l.coeffs v).natAbs ≤ maxCoeff) ∧ l.rhs.natAbs ≤ maxRhs

private structure BoundedSimTrace {n : Nat} (cnf : CNF n)
    (maxC maxK maxD maxCoeff maxRhs : Nat) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf [] steps = true
  steps_bd : ∀ s ∈ steps, StepFits maxC maxK maxD steps.length s
  lines_bd : ∀ l ∈ cpRun [] steps, LineFits maxCoeff maxRhs l

private def BSimExtends {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (t₁ t₂ : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs) : Prop :=
  t₁.steps.length ≤ t₂.steps.length ∧
  ∀ k < t₁.steps.length,
    (cpRun [] t₂.steps).getD k (.zero n) = (cpRun [] t₁.steps).getD k (.zero n)

private theorem BSimExtends.refl {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (t : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs) : BSimExtends t t :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem BSimExtends.trans {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    {t₁ t₂ t₃ : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs}
    (h12 : BSimExtends t₁ t₂) (h23 : BSimExtends t₂ t₃) : BSimExtends t₁ t₃ :=
  ⟨Nat.le_trans h12.1 h23.1, fun k hk =>
    Eq.trans (h23.2 k (Nat.lt_of_lt_of_le hk h12.1)) (h12.2 k hk)⟩

private def BoundedSimTrace.push {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (t : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true)
    (hstep : StepFits maxC maxK maxD t.steps.length s)
    (hline : LineFits maxCoeff maxRhs (s.ineq (cpRun [] t.steps))) :
    BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs :=
  { steps := t.steps ++ [s]
    valid := by rw [cpStepsValid_append, t.valid, Bool.true_and]; simp [cpStepsValid, hs]
    steps_bd := by
      intro s' hs'
      rw [List.length_append, List.length_singleton]
      rcases List.mem_append.mp hs' with h1 | h2
      · exact (t.steps_bd s' h1).mono_idx (Nat.le_succ _)
      · rw [List.mem_singleton.mp h2]; exact hstep.mono_idx (Nat.le_succ _)
    lines_bd := by
      intro l hl
      rw [cpRun_append] at hl; dsimp only [cpRun] at hl
      rcases List.mem_append.mp hl with h1 | h2
      · exact t.lines_bd l h1
      · rw [List.mem_singleton.mp h2]; exact hline }

private theorem BoundedSimTrace.push_len {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (t : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true)
    (hstep : StepFits maxC maxK maxD t.steps.length s)
    (hline : LineFits maxCoeff maxRhs (s.ineq (cpRun [] t.steps))) :
    (t.push s hs hstep hline).steps.length = t.steps.length + 1 := by
  simp only [BoundedSimTrace.push, List.length_append, List.length_singleton]

private theorem BoundedSimTrace.push_extends {n : Nat} {cnf : CNF n}
    {maxC maxK maxD maxCoeff maxRhs : Nat}
    (t : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true)
    (hstep : StepFits maxC maxK maxD t.steps.length s)
    (hline : LineFits maxCoeff maxRhs (s.ineq (cpRun [] t.steps))) :
    BSimExtends t (t.push s hs hstep hline) := by
  refine ⟨by rw [t.push_len]; exact Nat.le_succ _, fun k hk => ?_⟩
  dsimp only [BoundedSimTrace.push]; rw [cpRun_append]
  have hk' : k < (cpRun [] t.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hk
  exact cpRun_prefix_getD (cpRun [] t.steps) [s] hk'

private theorem BoundedSimTrace.push_getD {n : Nat} {cnf : CNF n}
    {maxC maxK maxD maxCoeff maxRhs : Nat}
    (t : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs) (s : CPStep n)
    (hs : s.isValid cnf (cpRun [] t.steps) = true)
    (hstep : StepFits maxC maxK maxD t.steps.length s)
    (hline : LineFits maxCoeff maxRhs (s.ineq (cpRun [] t.steps))) :
    (cpRun [] (t.push s hs hstep hline).steps).getD t.steps.length (.zero n) =
      s.ineq (cpRun [] t.steps) := by
  dsimp only [BoundedSimTrace.push]; rw [cpRun_append]; dsimp only [cpRun]
  have hlen : (cpRun [] t.steps).length = t.steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  simp only [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem BoundedSimTrace.getD_fits {n : Nat} {cnf : CNF n}
    {maxC maxK maxD maxCoeff maxRhs : Nat}
    (t : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    {idx : Nat} (hidx : idx < t.steps.length) :
    LineFits maxCoeff maxRhs ((cpRun [] t.steps).getD idx (.zero n)) := by
  have hlen : idx < (cpRun [] t.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hidx
  have hmem : (cpRun [] t.steps).getD idx (.zero n) ∈ cpRun [] t.steps := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_mem hlen
  exact t.lines_bd _ hmem

private structure BSimOut {n : Nat} (cnf : CNF n) {maxC maxK maxD maxCoeff maxRhs : Nat}
    (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    (P : CPLineq n → Prop) (budget : Nat) where
  trace : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs
  idx : Nat
  idx_lt : idx < trace.steps.length
  ext : BSimExtends base trace
  len_le : trace.steps.length ≤ base.steps.length + budget
  spec : P ((cpRun [] trace.steps).getD idx (.zero n))

private theorem bsim_add_bound {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    (curIdx : Nat) (hcur : curIdx < base.steps.length)
    (v : Fin n) (isUpper : Bool) (k : Nat)
    (h1c : 1 ≤ maxCoeff) (h1r : 1 ≤ maxRhs) (hk : k ≤ maxK)
    (hkc : k ≤ maxCoeff) (hkr : k ≤ maxRhs)
    (hcv : (((cpRun [] base.steps).getD curIdx (.zero n)).coeffs v).natAbs + k ≤ maxCoeff)
    (hcr : ((cpRun [] base.steps).getD curIdx (.zero n)).rhs.natAbs +
      (if isUpper then k else 0) ≤ maxRhs) :
    Nonempty (BSimOut cnf base
      (fun l =>
        (∀ w : Fin n, l.coeffs w =
          ((cpRun [] base.steps).getD curIdx (.zero n)).coeffs w +
            (if w == v then (if isUpper then -(k : Int) else (k : Int)) else 0)) ∧
        l.rhs = ((cpRun [] base.steps).getD curIdx (.zero n)).rhs +
          (if isUpper then -(k : Int) else 0))
      3) := by
  let ax : CPStep n := if isUpper then .axiomUpper v else .axiomNonneg v
  have hax : ax.isValid cnf (cpRun [] base.steps) = true := by cases isUpper <;> rfl
  have hax_sf : StepFits maxC maxK maxD base.steps.length ax := by cases isUpper <;> trivial
  have hax_lf : LineFits maxCoeff maxRhs (ax.ineq (cpRun [] base.steps)) :=
    ⟨fun w => by
        cases hiu : isUpper
        · dsimp only [ax, CPStep.ineq]; simp only [hiu]
          by_cases h : w = v
          · simp [h]; omega
          · simp [h]
        · dsimp only [ax, CPStep.ineq]; simp only [hiu]
          by_cases h : w = v
          · simp [h]; omega
          · simp [h],
     by cases hiu : isUpper <;> dsimp only [ax, CPStep.ineq] <;> simp [hiu]; omega⟩
  let t1 := base.push ax hax hax_sf hax_lf
  let axIdx := base.steps.length
  have hax_lt : axIdx < (cpRun [] t1.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; dsimp only [t1]; rw [base.push_len]; exact Nat.lt_succ_self _
  have hsc : (CPStep.scale (n := n) k axIdx).isValid cnf (cpRun [] t1.steps) = true :=
    decide_eq_true hax_lt
  have hsc_sf : StepFits maxC maxK maxD t1.steps.length (CPStep.scale (n := n) k axIdx) :=
    ⟨hk, by dsimp only [t1]; rw [base.push_len]; exact Nat.lt_succ_self _⟩
  have hsc_lf : LineFits maxCoeff maxRhs
      ((CPStep.scale (n := n) k axIdx).ineq (cpRun [] t1.steps)) := by
    dsimp only [CPStep.ineq, CPLineq.scale, t1, axIdx]; rw [base.push_getD ax hax hax_sf hax_lf]
    exact ⟨fun w => by
        cases hiu : isUpper
        · dsimp only [ax, CPStep.ineq]; simp only [hiu]
          by_cases h : w = v
          · simp [h]; omega
          · simp [h]
        · dsimp only [ax, CPStep.ineq]; simp only [hiu]
          by_cases h : w = v
          · simp [h]; omega
          · simp [h],
      by cases hiu : isUpper <;> dsimp only [ax, CPStep.ineq] <;> simp [hiu]; exact hkr⟩
  let t2 := t1.push (CPStep.scale (n := n) k axIdx) hsc hsc_sf hsc_lf
  let scIdx := t1.steps.length
  have hcur2 : curIdx < (cpRun [] t2.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; dsimp only [t2, t1]
    rw [BoundedSimTrace.push_len, BoundedSimTrace.push_len]; omega
  have hsc2 : scIdx < (cpRun [] t2.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; dsimp only [t2]
    rw [BoundedSimTrace.push_len]; exact Nat.lt_succ_self _
  have hadd : (CPStep.add (n := n) curIdx scIdx).isValid cnf (cpRun [] t2.steps) = true := by
    dsimp only [CPStep.isValid]; rw [decide_eq_true hcur2, decide_eq_true hsc2]; rfl
  have hadd_sf : StepFits maxC maxK maxD t2.steps.length (CPStep.add (n := n) curIdx scIdx) :=
    ⟨by rw [t1.push_len, base.push_len]; omega, by rw [t1.push_len]; exact Nat.lt_succ_self _⟩
  have hcur_eq : (cpRun [] t2.steps).getD curIdx (.zero n) =
      (cpRun [] base.steps).getD curIdx (.zero n) := by
    rw [(t1.push_extends _ _ _ _).2 curIdx (by rw [base.push_len]; omega),
      (base.push_extends _ _ _ _).2 curIdx hcur]
  have hsc_eq : (cpRun [] t2.steps).getD scIdx (.zero n) = (ax.ineq (cpRun [] base.steps)).scale k := by
    rw [t1.push_getD _ hsc hsc_sf hsc_lf]
    change CPLineq.scale k ((cpRun [] t1.steps).getD axIdx (.zero n)) = _
    rw [base.push_getD ax hax hax_sf hax_lf]
  have hadd_lf : LineFits maxCoeff maxRhs
      ((CPStep.add (n := n) curIdx scIdx).ineq (cpRun [] t2.steps)) := by
    change LineFits maxCoeff maxRhs
      (((cpRun [] t2.steps).getD curIdx (.zero n)).add ((cpRun [] t2.steps).getD scIdx (.zero n)))
    rw [hcur_eq, hsc_eq]
    have hbase_lf := base.getD_fits hcur
    constructor
    · intro w
      change (((cpRun [] base.steps).getD curIdx (.zero n)).coeffs w +
        ((ax.ineq (cpRun [] base.steps)).scale k).coeffs w).natAbs ≤ maxCoeff
      by_cases hwv : w = v
      · subst hwv
        have hstep1 := Int.natAbs_add_le (((cpRun [] base.steps).getD curIdx (.zero n)).coeffs w)
          (((ax.ineq (cpRun [] base.steps)).scale k).coeffs w)
        have hsc_w : (((ax.ineq (cpRun [] base.steps)).scale k).coeffs w).natAbs = k := by
          cases hiu : isUpper <;> simp [ax, hiu, CPStep.ineq, CPLineq.scale]
        omega
      · have hsc_w : ((ax.ineq (cpRun [] base.steps)).scale k).coeffs w = 0 := by
          cases hiu : isUpper <;> simp [ax, hiu, CPStep.ineq, CPLineq.scale, hwv]
        rw [hsc_w, Int.add_zero]; exact hbase_lf.1 w
    · change (((cpRun [] base.steps).getD curIdx (.zero n)).rhs +
        ((ax.ineq (cpRun [] base.steps)).scale k).rhs).natAbs ≤ maxRhs
      have hstep1 := Int.natAbs_add_le (((cpRun [] base.steps).getD curIdx (.zero n)).rhs)
        (((ax.ineq (cpRun [] base.steps)).scale k).rhs)
      have hsc_r : (((ax.ineq (cpRun [] base.steps)).scale k).rhs).natAbs =
          (if isUpper then k else 0) := by
        cases hiu : isUpper <;> simp [ax, hiu, CPStep.ineq, CPLineq.scale]
      omega
  let t3 := t2.push (CPStep.add (n := n) curIdx scIdx) hadd hadd_sf hadd_lf
  refine ⟨{
    trace := t3, idx := t2.steps.length,
    idx_lt := by rw [t2.push_len]; exact Nat.lt_succ_self _,
    ext := BSimExtends.trans (base.push_extends _ _ _ _)
      (BSimExtends.trans (t1.push_extends _ _ _ _) (t2.push_extends _ _ _ _)),
    len_le := by rw [t2.push_len, t1.push_len, base.push_len],
    spec := by
      rw [t2.push_getD _ hadd hadd_sf hadd_lf]; dsimp only [CPStep.ineq, CPLineq.add]
      rw [hcur_eq, hsc_eq]
      cases isUpper <;> refine ⟨fun w => ?_, ?_⟩
      · dsimp only [ax, CPStep.ineq, CPLineq.scale]
        by_cases hwv : w = v <;> simp [hwv]
      · dsimp only [ax, CPStep.ineq, CPLineq.scale]; simp
      · dsimp only [ax, CPStep.ineq, CPLineq.scale]
        by_cases hwv : w = v <;> simp [hwv]
      · dsimp only [ax, CPStep.ineq, CPLineq.scale]; simp }⟩

private theorem bsim_adjust_vars {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (vs : List (Fin n)) (hnd : vs.Nodup) (deltaPos deltaNeg : Fin n → Nat)
    (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    (startIdx : Nat) (hstart : startIdx < base.steps.length)
    (h1c : 1 ≤ maxCoeff) (h1r : 1 ≤ maxRhs)
    (hdk : ∀ v ∈ vs, deltaPos v ≤ maxK ∧ deltaNeg v ≤ maxK)
    (hdc : ∀ v ∈ vs, deltaPos v ≤ maxCoeff ∧ deltaNeg v ≤ maxCoeff)
    (hdr : ∀ v ∈ vs, deltaPos v ≤ maxRhs ∧ deltaNeg v ≤ maxRhs)
    (hcoeffs : ∀ w ∈ vs,
      (((cpRun [] base.steps).getD startIdx (.zero n)).coeffs w).natAbs +
        deltaPos w + deltaNeg w ≤ maxCoeff)
    (hrhs : ((cpRun [] base.steps).getD startIdx (.zero n)).rhs.natAbs +
      natSum vs deltaNeg ≤ maxRhs) :
    Nonempty (BSimOut cnf base
      (fun l =>
        (∀ w : Fin n, l.coeffs w =
          ((cpRun [] base.steps).getD startIdx (.zero n)).coeffs w +
            (if w ∈ vs then (deltaPos w : Int) - (deltaNeg w : Int) else 0)) ∧
        l.rhs = ((cpRun [] base.steps).getD startIdx (.zero n)).rhs -
          intSum vs (fun v => (deltaNeg v : Int)))
      (6 * vs.length)) := by
  induction vs generalizing base startIdx with
  | nil =>
      refine ⟨{
        trace := base, idx := startIdx, idx_lt := hstart, ext := BSimExtends.refl base,
        len_le := by simp, spec := ⟨fun w => by simp, by simp [intSum_nil]⟩ }⟩
  | cons v vs ih =>
      have ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hv_mem : v ∈ v :: vs := List.mem_cons_self
      have hcv1 : (((cpRun [] base.steps).getD startIdx (.zero n)).coeffs v).natAbs +
          deltaPos v ≤ maxCoeff := by have := hcoeffs v hv_mem; omega
      have hcr1 : ((cpRun [] base.steps).getD startIdx (.zero n)).rhs.natAbs +
          (if false then deltaPos v else 0) ≤ maxRhs := by
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      obtain ⟨out1⟩ := bsim_add_bound base startIdx hstart v false (deltaPos v)
        h1c h1r (hdk v hv_mem).1 (hdc v hv_mem).1 (hdr v hv_mem).1 hcv1 hcr1
      have hcv2 : (((cpRun [] out1.trace.steps).getD out1.idx (.zero n)).coeffs v).natAbs +
          deltaNeg v ≤ maxCoeff := by
        rw [out1.spec.1 v]; simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        have hstep1 := Int.natAbs_add_le
          (((cpRun [] base.steps).getD startIdx (.zero n)).coeffs v) (deltaPos v : Int)
        have hna : ((deltaPos v : Int)).natAbs = deltaPos v := Int.natAbs_natCast _
        have := hcoeffs v hv_mem; omega
      have hcr2 : ((cpRun [] out1.trace.steps).getD out1.idx (.zero n)).rhs.natAbs +
          (if true then deltaNeg v else 0) ≤ maxRhs := by
        rw [out1.spec.2]; simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        dsimp only [natSum] at hrhs; omega
      obtain ⟨out2⟩ := bsim_add_bound out1.trace out1.idx out1.idx_lt v true (deltaNeg v)
        h1c h1r (hdk v hv_mem).2 (hdc v hv_mem).2 (hdr v hv_mem).2 hcv2 hcr2
      have hcoeffs_ih : ∀ w ∈ vs,
          (((cpRun [] out2.trace.steps).getD out2.idx (.zero n)).coeffs w).natAbs +
            deltaPos w + deltaNeg w ≤ maxCoeff := by
        intro w hw
        have hbf : (w == v) = false := decide_eq_false (fun h => hv_nin (h ▸ hw))
        rw [out2.spec.1 w, out1.spec.1 w, hbf]
        simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        exact hcoeffs w (List.mem_cons_of_mem _ hw)
      have hrhs_ih : ((cpRun [] out2.trace.steps).getD out2.idx (.zero n)).rhs.natAbs +
          natSum vs deltaNeg ≤ maxRhs := by
        rw [out2.spec.2, out1.spec.2]; simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        have hstep1 := Int.natAbs_add_le
          (((cpRun [] base.steps).getD startIdx (.zero n)).rhs) (-(deltaNeg v : Int))
        have hna : (-(deltaNeg v : Int)).natAbs = deltaNeg v := by
          rw [Int.natAbs_neg, Int.natAbs_natCast]
        dsimp only [natSum] at hrhs; omega
      obtain ⟨out3⟩ := ih hvs_nd out2.trace out2.idx out2.idx_lt
        (fun w hw => hdk w (List.mem_cons_of_mem _ hw))
        (fun w hw => hdc w (List.mem_cons_of_mem _ hw))
        (fun w hw => hdr w (List.mem_cons_of_mem _ hw))
        hcoeffs_ih hrhs_ih
      refine ⟨{
        trace := out3.trace, idx := out3.idx, idx_lt := out3.idx_lt,
        ext := BSimExtends.trans out1.ext (BSimExtends.trans out2.ext out3.ext),
        len_le := by
          have h1 := out1.len_le; have h2 := out2.len_le; have h3 := out3.len_le
          rw [List.length_cons]; omega,
        spec := by
          refine ⟨fun w => ?_, ?_⟩
          · rw [out3.spec.1 w, out2.spec.1 w, out1.spec.1 w]
            by_cases hwv : w = v
            · subst hwv
              simp only [hv_nin, List.mem_cons_self, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
              omega
            · have hbf : (w == v) = false := decide_eq_false hwv
              simp only [List.mem_cons, hwv, false_or, hbf, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> omega
          · rw [out3.spec.2, out2.spec.2, out1.spec.2, intSum_cons]
            simp only [Bool.false_eq_true, ↓reduceIte]; omega }⟩

private theorem bsim_div_step {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    (curIdx : Nat) (hcur : curIdx < base.steps.length)
    (d : Nat) (hd : 0 < d) (hdM : d ≤ maxD)
    (hdiv : ∀ v : Fin n, ((cpRun [] base.steps).getD curIdx (.zero n)).coeffs v % (d : Int) = 0)
    (hfit : LineFits maxCoeff maxRhs (((cpRun [] base.steps).getD curIdx (.zero n)).div d)) :
    Nonempty (BSimOut cnf base
      (fun l => l = ((cpRun [] base.steps).getD curIdx (.zero n)).div d)
      1) := by
  have hcur' : curIdx < (cpRun [] base.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hcur
  have hval : (CPStep.div (n := n) d curIdx).isValid cnf (cpRun [] base.steps) = true := by
    dsimp only [CPStep.isValid]
    rw [decide_eq_true hd, decide_eq_true hcur']
    simp only [Bool.true_and, List.all_eq_true]
    exact fun v _ => decide_eq_true (hdiv v)
  have hsf : StepFits maxC maxK maxD base.steps.length (CPStep.div (n := n) d curIdx) := ⟨hd, hdM, hcur⟩
  have hfit' : LineFits maxCoeff maxRhs ((CPStep.div (n := n) d curIdx).ineq (cpRun [] base.steps)) := hfit
  let t1 := base.push (CPStep.div (n := n) d curIdx) hval hsf hfit'
  refine ⟨{
    trace := t1, idx := base.steps.length,
    idx_lt := by dsimp only [t1]; rw [base.push_len]; exact Nat.lt_succ_self _,
    ext := base.push_extends _ _ _ _,
    len_le := by dsimp only [t1]; rw [base.push_len],
    spec := by dsimp only [t1]; rw [base.push_getD _ hval hsf hfit']; rfl }⟩

private theorem canonClauseIneq_fits {n maxCoeff maxRhs : Nat}
    (h1c : 1 ≤ maxCoeff) (hnr : n + 1 ≤ maxRhs) (c : Clause n) :
    LineFits maxCoeff maxRhs (canonClauseIneq c) := by
  dsimp only [canonClauseIneq]
  split_ifs with htaut
  · exact ⟨fun _ => by dsimp [CPLineq.zero]; simp, by dsimp [CPLineq.zero]; simp⟩
  · constructor
    · intro v; dsimp only; split_ifs <;> simp <;> omega
    · dsimp only
      have hsum_le : (intSum (List.finRange n)
          (fun v => if clauseHasNeg c v then (1 : Int) else 0)).natAbs ≤ n := by
        suffices h : ∀ (l : List (Fin n)),
            0 ≤ intSum l (fun v => if clauseHasNeg c v then (1 : Int) else 0) ∧
            intSum l (fun v => if clauseHasNeg c v then (1 : Int) else 0) ≤ l.length by
          have := h (List.finRange n); rw [List.length_finRange] at this; omega
        intro l; induction l with
        | nil => simp [intSum_nil]
        | cons a ls ih =>
            rw [intSum_cons, List.length_cons]
            cases clauseHasNeg c a <;> simp <;> omega
      omega

private theorem natSum_finRange_le {n B : Nat} (f : Fin n → Nat) (hf : ∀ v, f v ≤ B) :
    natSum (List.finRange n) f ≤ n * B := by
  suffices h : ∀ l : List (Fin n), natSum l f ≤ l.length * B by
    simpa [List.length_finRange] using h (List.finRange n)
  intro l; induction l with
  | nil => simp [natSum]
  | cons a ls ih => dsimp only [natSum, List.length_cons]; have := hf a; nlinarith

private theorem bsim_axiomClause {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (hmaxC : ∀ c ∈ cnf, c.length ≤ maxC)
    (hK : maxC + 1 ≤ maxK) (hD : maxC + 1 ≤ maxD)
    (hC : 3 * (maxC + 1) ≤ maxCoeff) (hR : (n + 1) * (maxC + 1) ≤ maxRhs)
    (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n)
    (c : Clause n) (hc : c ∈ cnf) :
    Nonempty (BSimOut cnf base (fun l => l = canonClauseIneq c) (6 * n + 2)) := by
  have h1c : 1 ≤ maxCoeff := by omega
  have h1r : 1 ≤ maxRhs := by
    have : 1 ≤ (n + 1) * (maxC + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
  have hnr : n + 1 ≤ maxRhs := by
    have : n + 1 ≤ (n + 1) * (maxC + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      trace := base, idx := zeroIdx, idx_lt := hzero_lt, ext := BSimExtends.refl base,
      len_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have hnotBoth : ∀ v : Fin n, ¬ (clauseHasPos c v = true ∧ clauseHasNeg c v = true) :=
      fun v ⟨hp, hn⟩ => htaut ((clauseIsTaut_iff_dag c).mpr ⟨v, memBool_iff_dag.mp hp, memBool_iff_dag.mp hn⟩)
    have hax_val : (CPStep.axiomClause c).isValid cnf (cpRun [] base.steps) = true := decide_eq_true hc
    have hcl_len : c.length ≤ maxC := hmaxC c hc
    have hl0_coeff : ∀ v : Fin n, ((clauseToCPLineq c).coeffs v).natAbs ≤ c.length := by
      intro v; rw [clauseToCPLineq_coeffs_eq_counts' c v]
      have h1 := countEqD_le_length c ⟨v, true⟩; have h2 := countEqD_le_length c ⟨v, false⟩; omega
    have hl0_rhs : (clauseToCPLineq c).rhs.natAbs ≤ c.length + 1 := by
      dsimp only [clauseToCPLineq]
      suffices h : ∀ cs : Clause n, 0 ≤ intSum cs (fun l => if l.sign then (0 : Int) else 1) ∧
          intSum cs (fun l => if l.sign then (0 : Int) else 1) ≤ cs.length by
        have := h c; omega
      intro cs; induction cs with
      | nil => simp [intSum_nil]
      | cons a ls ih => rw [intSum_cons, List.length_cons]; cases a.sign <;> simp <;> omega
    have hax_lf : LineFits maxCoeff maxRhs ((CPStep.axiomClause c).ineq (cpRun [] base.steps)) := by
      have h2 : maxC + 1 ≤ (n + 1) * (maxC + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      dsimp only [CPStep.ineq]; exact ⟨fun v => by have := hl0_coeff v; omega, by omega⟩
    have hcl_sf : StepFits maxC maxK maxD base.steps.length (.axiomClause c) := hcl_len
    let t1 := base.push (.axiomClause c) hax_val hcl_sf hax_lf
    let cIdx := base.steps.length
    have hcIdx_lt : cIdx < t1.steps.length := by
      dsimp only [t1, cIdx]; rw [base.push_len]; exact Nat.lt_succ_self _
    let M : Nat := c.length + 1
    have hMpos : 0 < M := Nat.succ_pos _
    have hMle : M ≤ maxC + 1 := Nat.succ_le_succ hcl_len
    let dPos : Fin n → Nat := fun v => if clauseHasPos c v then M - countEqD c ⟨v, true⟩ else 0
    let dNeg : Fin n → Nat := fun v => if clauseHasNeg c v then M - countEqD c ⟨v, false⟩ else 0
    have hd_bd : ∀ v : Fin n, dPos v ≤ M ∧ dNeg v ≤ M := by
      intro v; dsimp only [dPos, dNeg]; constructor <;> split_ifs <;> omega
    have hm_le_R : M ≤ maxRhs := by
      have h2 : maxC + 1 ≤ (n + 1) * (maxC + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _); omega
    obtain ⟨adj⟩ := bsim_adjust_vars (List.finRange n) (List.nodup_finRange n) dPos dNeg t1 cIdx hcIdx_lt
      h1c h1r (fun v _ => ⟨by have := (hd_bd v).1; omega, by have := (hd_bd v).2; omega⟩)
      (fun v _ => ⟨by have := (hd_bd v).1; omega, by have := (hd_bd v).2; omega⟩)
      (fun v _ => ⟨Nat.le_trans (hd_bd v).1 hm_le_R, Nat.le_trans (hd_bd v).2 hm_le_R⟩)
      (fun w _ => by
        dsimp only [t1, cIdx]; rw [base.push_getD _ hax_val hcl_sf hax_lf]; dsimp only [CPStep.ineq]
        have := hl0_coeff w; have := (hd_bd w).1; have := (hd_bd w).2; omega)
      (by
        dsimp only [t1, cIdx]; rw [base.push_getD _ hax_val hcl_sf hax_lf]; dsimp only [CPStep.ineq]
        have hs := natSum_finRange_le dNeg (fun v => (hd_bd v).2)
        have hmul : M + n * M ≤ (n + 1) * (maxC + 1) := by nlinarith
        omega)
    have hcoeff_adj : ∀ v : Fin n,
        ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs v =
          (M : Int) * (if clauseHasPos c v then 1 else if clauseHasNeg c v then -1 else 0) := by
      intro v; rw [adj.spec.1 v, base.push_getD _ hax_val hcl_sf hax_lf]
      dsimp only [CPStep.ineq]; rw [clauseToCPLineq_coeffs_eq_counts' c v]
      simp only [List.mem_finRange, ↓reduceIte, dPos, dNeg]
      by_cases hp : clauseHasPos c v = true
      · have hn : clauseHasNeg c v = false := Bool.eq_false_iff.mpr (fun h => hnotBoth v ⟨hp, h⟩)
        have hcn0 : countEqD c ⟨v, false⟩ = 0 := by
          cases hc0 : countEqD c ⟨v, false⟩ with
          | zero => rfl
          | succ m =>
              exfalso
              have hnt : clauseHasNeg c v = true :=
                memBool_iff_dag.mpr ((countEqD_pos_iff_mem c ⟨v, false⟩).mp (by omega))
              rw [hn] at hnt; cases hnt
        have hle : countEqD c ⟨v, true⟩ ≤ M := Nat.le_trans (countEqD_le_length c _) (Nat.le_succ _)
        simp only [hp, hn, Bool.false_eq_true, ↓reduceIte, hcn0]; omega
      · have hpF : clauseHasPos c v = false := Bool.eq_false_iff.mpr hp
        have hcp0 : countEqD c ⟨v, true⟩ = 0 := by
          cases hc0 : countEqD c ⟨v, true⟩ with
          | zero => rfl
          | succ m =>
              exfalso
              have hpt : clauseHasPos c v = true :=
                memBool_iff_dag.mpr ((countEqD_pos_iff_mem c ⟨v, true⟩).mp (by omega))
              rw [hpF] at hpt; cases hpt
        by_cases hn : clauseHasNeg c v = true
        · have hle : countEqD c ⟨v, false⟩ ≤ M := Nat.le_trans (countEqD_le_length c _) (Nat.le_succ _)
          simp only [hpF, hn, Bool.false_eq_true, ↓reduceIte, hcp0]; omega
        · have hnF : clauseHasNeg c v = false := Bool.eq_false_iff.mpr hn
          have hcn0 : countEqD c ⟨v, false⟩ = 0 := by
            cases hc0 : countEqD c ⟨v, false⟩ with
            | zero => rfl
            | succ m =>
                exfalso
                have hnt : clauseHasNeg c v = true :=
                  memBool_iff_dag.mpr ((countEqD_pos_iff_mem c ⟨v, false⟩).mp (by omega))
                rw [hnF] at hnt; cases hnt
          simp only [hpF, hnF, Bool.false_eq_true, ↓reduceIte, hcp0, hcn0]; omega
    have hrhs_adj : ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).rhs =
        1 - (M : Int) * intSum (List.finRange n) (fun v => if clauseHasNeg c v then 1 else 0) := by
      rw [adj.spec.2, base.push_getD _ hax_val hcl_sf hax_lf]; dsimp only [CPStep.ineq]
      rw [clauseToCPLineq_rhs_eq_sum_countNeg' c, intSum_mul_left]
      have hsum : intSum (List.finRange n) (fun v => (countEqD c ⟨v, false⟩ : Int)) +
          intSum (List.finRange n) (fun v => (dNeg v : Int)) =
          intSum (List.finRange n) (fun v => (M : Int) * (if clauseHasNeg c v then 1 else 0)) := by
        rw [← intSum_add]; refine intSum_congr fun v _ => ?_; dsimp only [dNeg]
        by_cases hn : clauseHasNeg c v = true
        · have hle : countEqD c ⟨v, false⟩ ≤ M := Nat.le_trans (countEqD_le_length c _) (Nat.le_succ _)
          simp only [hn, ↓reduceIte]; omega
        · have hnF : clauseHasNeg c v = false := Bool.eq_false_iff.mpr hn
          have hcn0 : countEqD c ⟨v, false⟩ = 0 := by
            cases hc0 : countEqD c ⟨v, false⟩ with
            | zero => rfl
            | succ m =>
                exfalso
                have hnt : clauseHasNeg c v = true :=
                  memBool_iff_dag.mpr ((countEqD_pos_iff_mem c ⟨v, false⟩).mp (by omega))
                rw [hnF] at hnt; cases hnt
          simp only [hnF, Bool.false_eq_true, ↓reduceIte, hcn0]; omega
      omega
    have hdiv_all : ∀ v : Fin n,
        ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs v % (M : Int) = 0 :=
      fun v => by rw [hcoeff_adj v, Int.mul_emod_right]
    have hdiv_eq : ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).div M = canonClauseIneq c := by
      dsimp only [CPLineq.div, canonClauseIneq]; rw [htautF]; simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      · funext v; rw [hcoeff_adj v]; exact Int.mul_ediv_cancel_left _ (by omega)
      · rw [hrhs_adj]
        let K : Nat := ((List.finRange n).filter (fun v => clauseHasNeg c v)).length
        have hK_eq : intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) =
            (K : Int) := by
          suffices h : ∀ (l : List (Fin n)),
              intSum l (fun v => if clauseHasNeg c v then (1 : Int) else 0) =
                ((l.filter (fun v => clauseHasNeg c v)).length : Int) from h (List.finRange n)
          intro l; induction l with
          | nil => simp [intSum_nil]
          | cons a ls ih => rw [intSum_cons, ih, List.filter_cons]; cases clauseHasNeg c a <;> simp [Int.add_comm]
        rw [hK_eq, ceilDiv_one_sub_mul' K (by omega)]
    have hdiv_fit : LineFits maxCoeff maxRhs (((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).div M) := by
      rw [hdiv_eq]; exact canonClauseIneq_fits h1c hnr c
    obtain ⟨divOut⟩ := bsim_div_step adj.trace adj.idx adj.idx_lt M hMpos (by omega) hdiv_all hdiv_fit
    refine ⟨{
      trace := divOut.trace, idx := divOut.idx, idx_lt := divOut.idx_lt,
      ext := BSimExtends.trans (base.push_extends _ _ _ _) (BSimExtends.trans adj.ext divOut.ext),
      len_le := by
        have h1 : t1.steps.length = base.steps.length + 1 := by
          dsimp only [t1]; exact base.push_len _ _ _ _
        have h2 : adj.trace.steps.length ≤ t1.steps.length + 6 * n :=
          calc adj.trace.steps.length ≤ t1.steps.length + 6 * (List.finRange n).length := adj.len_le
            _ = t1.steps.length + 6 * n := by rw [List.length_finRange]
        have h3 := divOut.len_le; omega,
      spec := by rw [divOut.spec, hdiv_eq] }⟩

private theorem bsim_weaken {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (h1K : 1 ≤ maxK) (h3C : 3 ≤ maxCoeff) (hR : 2 * n + 1 ≤ maxRhs)
    (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n)
    (c₀ c : Clause n) (hsub : ∀ l ∈ c₀, l ∈ c)
    (idx₀ : Nat) (hidx₀ : idx₀ < base.steps.length)
    (hspec₀ : (cpRun [] base.steps).getD idx₀ (.zero n) = canonClauseIneq c₀) :
    Nonempty (BSimOut cnf base (fun l => l = canonClauseIneq c) (6 * n)) := by
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      trace := base, idx := zeroIdx, idx_lt := hzero_lt, ext := BSimExtends.refl base,
      len_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have htaut₀F : clauseIsTaut c₀ = false := by
      cases h : clauseIsTaut c₀ with
      | false => rfl
      | true =>
          exfalso; obtain ⟨v, hp, hn⟩ := (clauseIsTaut_iff_dag c₀).mp h
          exact htaut ((clauseIsTaut_iff_dag c).mpr ⟨v, hsub _ hp, hsub _ hn⟩)
    have hnotBoth : ∀ v : Fin n, ¬ (clauseHasPos c v = true ∧ clauseHasNeg c v = true) :=
      fun v ⟨hp, hn⟩ => htaut ((clauseIsTaut_iff_dag c).mpr ⟨v, memBool_iff_dag.mp hp, memBool_iff_dag.mp hn⟩)
    let dPos : Fin n → Nat := fun v => if clauseHasPos c v && !clauseHasPos c₀ v then 1 else 0
    let dNeg : Fin n → Nat := fun v => if clauseHasNeg c v && !clauseHasNeg c₀ v then 1 else 0
    have hd1 : ∀ v : Fin n, dPos v ≤ 1 ∧ dNeg v ≤ 1 := by
      intro v; dsimp only [dPos, dNeg]; constructor <;> split_ifs <;> omega
    have h1c : 1 ≤ maxCoeff := by omega
    have h1r : 1 ≤ maxRhs := by omega
    obtain ⟨adj⟩ := bsim_adjust_vars (List.finRange n) (List.nodup_finRange n) dPos dNeg base idx₀ hidx₀
      h1c h1r (fun v _ => ⟨by have := (hd1 v).1; omega, by have := (hd1 v).2; omega⟩)
      (fun v _ => ⟨by have := (hd1 v).1; omega, by have := (hd1 v).2; omega⟩)
      (fun v _ => ⟨by have := (hd1 v).1; omega, by have := (hd1 v).2; omega⟩)
      (fun w _ => by
        rw [hspec₀]
        have hlf := (canonClauseIneq_fits (n := n) (maxCoeff := 1) (maxRhs := n + 1) (le_refl 1) (le_refl _) c₀).1 w
        have := (hd1 w).1; have := (hd1 w).2; omega)
      (by
        rw [hspec₀]
        have hlf := (canonClauseIneq_fits (n := n) (maxCoeff := 1) (maxRhs := n + 1) (le_refl 1) (le_refl _) c₀).2
        have hs := natSum_finRange_le dNeg (fun v => (hd1 v).2)
        omega)
    refine ⟨{
      trace := adj.trace, idx := adj.idx, idx_lt := adj.idx_lt, ext := adj.ext,
      len_le := calc adj.trace.steps.length ≤ base.steps.length + 6 * (List.finRange n).length := adj.len_le
        _ = base.steps.length + 6 * n := by rw [List.length_finRange],
      spec := by
        cases hl : (cpRun [] adj.trace.steps).getD adj.idx (.zero n) with
        | mk coeffs rhs =>
            dsimp only [canonClauseIneq]; rw [htautF]; simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 := adj.spec.1; have h2 := adj.spec.2
            rw [hl, hspec₀] at h1 h2; dsimp only [canonClauseIneq] at h1 h2
            rw [htaut₀F] at h1 h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
            congr 1
            · funext v
              have hv := h1 v; simp only [List.mem_finRange, ↓reduceIte, dPos, dNeg] at hv
              have hpos_imp : clauseHasPos c₀ v = true → clauseHasPos c v = true :=
                fun h => memBool_iff_dag.mpr (hsub _ (memBool_iff_dag.mp h))
              have hneg_imp : clauseHasNeg c₀ v = true → clauseHasNeg c v = true :=
                fun h => memBool_iff_dag.mpr (hsub _ (memBool_iff_dag.mp h))
              cases hp₀ : clauseHasPos c₀ v <;> cases hn₀ : clauseHasNeg c₀ v <;>
                cases hp : clauseHasPos c v <;> cases hn : clauseHasNeg c v <;>
                simp only [hp₀, hn₀, hp, hn, Bool.not_true, Bool.not_false, Bool.and_true,
                  Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              all_goals first | exact hv | exact False.elim (hnotBoth v ⟨hp, hn⟩) |
                (have := hpos_imp hp₀; rw [hp] at this; cases this) |
                (have := hneg_imp hn₀; rw [hn] at this; cases this)
            · rw [h2]
              have hsum : intSum (List.finRange n) (fun v => if clauseHasNeg c₀ v then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun v => (dNeg v : Int)) =
                  intSum (List.finRange n) (fun v => if clauseHasNeg c v then (1 : Int) else 0) := by
                rw [← intSum_add]; refine intSum_congr fun v _ => ?_; dsimp only [dNeg]
                have hneg_imp : clauseHasNeg c₀ v = true → clauseHasNeg c v = true :=
                  fun h => memBool_iff_dag.mpr (hsub _ (memBool_iff_dag.mp h))
                cases hn₀ : clauseHasNeg c₀ v <;> cases hn : clauseHasNeg c v <;> simp
                have := hneg_imp hn₀; rw [hn] at this; cases this
              omega }⟩

private theorem bsim_resolve {n : Nat} {cnf : CNF n} {maxC maxK maxD maxCoeff maxRhs : Nat}
    (h1K : 2 ≤ maxK) (h2D : 2 ≤ maxD) (h6C : 6 ≤ maxCoeff) (hR : 4 * n + 2 ≤ maxRhs)
    (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
    (zeroIdx : Nat) (hzero_lt : zeroIdx < base.steps.length)
    (hzero_eq : (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n)
    (v : Fin n) (cL cR c : Clause n)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (idxL idxR : Nat) (hidxL : idxL < base.steps.length) (hidxR : idxR < base.steps.length)
    (hspecL : (cpRun [] base.steps).getD idxL (.zero n) = canonClauseIneq cL)
    (hspecR : (cpRun [] base.steps).getD idxR (.zero n) = canonClauseIneq cR) :
    Nonempty (BSimOut cnf base (fun l => l = canonClauseIneq c) (6 * n + 2)) := by
  have h1c : 1 ≤ maxCoeff := by omega
  have h1r : 1 ≤ maxRhs := by omega
  by_cases htaut : clauseIsTaut c = true
  · refine ⟨{
      trace := base, idx := zeroIdx, idx_lt := hzero_lt, ext := BSimExtends.refl base,
      len_le := Nat.le_add_right _ _,
      spec := by rw [hzero_eq]; dsimp only [canonClauseIneq]; rw [htaut]; rfl }⟩
  · have htautF : clauseIsTaut c = false := Bool.eq_false_iff.mpr htaut
    have hnotBoth : ∀ w : Fin n, ¬ (clauseHasPos c w = true ∧ clauseHasNeg c w = true) :=
      fun w ⟨hp, hn⟩ => htaut ((clauseIsTaut_iff_dag c).mpr ⟨w, memBool_iff_dag.mp hp, memBool_iff_dag.mp hn⟩)
    by_cases htL : clauseIsTaut cL = true
    · obtain ⟨u, hup, hun⟩ := (clauseIsTaut_iff_dag cL).mp htL
      by_cases huv : u = v
      · subst huv
        have hsubRc : ∀ l ∈ cR, l ∈ c := fun l hl => (hsubR l hl).elim
          (fun h => by subst h; rcases hsubL ⟨u, false⟩ hun with hcon | huc <;> [cases hcon; exact huc]) id
        obtain ⟨wOut⟩ := bsim_weaken (by omega) (by omega) (by omega) base zeroIdx hzero_lt hzero_eq
          cR c hsubRc idxR hidxR hspecR
        exact ⟨{ wOut with len_le := Nat.le_trans wOut.len_le (Nat.le_add_right _ 2) }⟩
      · exfalso
        exact htaut ((clauseIsTaut_iff_dag c).mpr
          ⟨u, (hsubL _ hup).elim (fun h => absurd (congrArg Lit.var h) huv) id,
              (hsubL _ hun).elim (fun h => by cases h) id⟩)
    · by_cases htR : clauseIsTaut cR = true
      · obtain ⟨u, hup, hun⟩ := (clauseIsTaut_iff_dag cR).mp htR
        by_cases huv : u = v
        · subst huv
          have hsubLc : ∀ l ∈ cL, l ∈ c := fun l hl => (hsubL l hl).elim
            (fun h => by subst h; rcases hsubR ⟨u, true⟩ hup with hcon | huc <;> [cases hcon; exact huc]) id
          obtain ⟨wOut⟩ := bsim_weaken (by omega) (by omega) (by omega) base zeroIdx hzero_lt hzero_eq
            cL c hsubLc idxL hidxL hspecL
          exact ⟨{ wOut with len_le := Nat.le_trans wOut.len_le (Nat.le_add_right _ 2) }⟩
        · exfalso
          exact htaut ((clauseIsTaut_iff_dag c).mpr
            ⟨u, (hsubR _ hup).elim (fun h => by cases h) id,
                (hsubR _ hun).elim (fun h => absurd (congrArg Lit.var h) huv) id⟩)
      · have htLF : clauseIsTaut cL = false := Bool.eq_false_iff.mpr htL
        have htRF : clauseIsTaut cR = false := Bool.eq_false_iff.mpr htR
        have hidxL' : idxL < (cpRun [] base.steps).length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hidxL
        have hidxR' : idxR < (cpRun [] base.steps).length := by
          rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hidxR
        have hadd_val : (CPStep.add idxL idxR).isValid cnf (cpRun [] base.steps) = true := by
          dsimp only [CPStep.isValid]; rw [decide_eq_true hidxL', decide_eq_true hidxR']; rfl
        have hL_fit := canonClauseIneq_fits (n := n) (maxCoeff := 1) (maxRhs := n + 1) (le_refl 1) (le_refl _) cL
        have hR_fit := canonClauseIneq_fits (n := n) (maxCoeff := 1) (maxRhs := n + 1) (le_refl 1) (le_refl _) cR
        have hsum_fit : LineFits maxCoeff maxRhs
            ((CPStep.add (n := n) idxL idxR).ineq (cpRun [] base.steps)) := by
          change LineFits maxCoeff maxRhs
            (((cpRun [] base.steps).getD idxL (.zero n)).add
              ((cpRun [] base.steps).getD idxR (.zero n)))
          rw [hspecL, hspecR]
          exact ⟨fun w => by
            change ((canonClauseIneq cL).coeffs w + (canonClauseIneq cR).coeffs w).natAbs ≤ maxCoeff
            have := Int.natAbs_add_le ((canonClauseIneq cL).coeffs w) ((canonClauseIneq cR).coeffs w)
            have := hL_fit.1 w; have := hR_fit.1 w; omega,
            by
              change ((canonClauseIneq cL).rhs + (canonClauseIneq cR).rhs).natAbs ≤ maxRhs
              have := Int.natAbs_add_le (canonClauseIneq cL).rhs (canonClauseIneq cR).rhs
              have := hL_fit.2; have := hR_fit.2; omega⟩
        have hadd_sf : StepFits maxC maxK maxD base.steps.length (CPStep.add (n := n) idxL idxR) :=
          ⟨hidxL, hidxR⟩
        let t1 := base.push (CPStep.add (n := n) idxL idxR) hadd_val hadd_sf hsum_fit
        let sumIdx := base.steps.length
        have hsum_lt : sumIdx < t1.steps.length := by
          dsimp only [t1, sumIdx]; rw [base.push_len]; exact Nat.lt_succ_self _
        have hsum_eq : (cpRun [] t1.steps).getD sumIdx (.zero n) =
            (canonClauseIneq cL).add (canonClauseIneq cR) := by
          dsimp only [t1, sumIdx]; rw [base.push_getD _ hadd_val hadd_sf hsum_fit]
          dsimp only [CPStep.ineq]; rw [hspecL, hspecR]
        let cntPos : Fin n → Nat := fun w =>
          (if w ≠ v ∧ clauseHasPos cL w then 1 else 0) + (if clauseHasPos cR w then 1 else 0)
        let cntNeg : Fin n → Nat := fun w =>
          (if clauseHasNeg cL w then 1 else 0) + (if w ≠ v ∧ clauseHasNeg cR w then 1 else 0)
        let dPos : Fin n → Nat := fun w => if clauseHasPos c w then 2 - cntPos w else 0
        let dNeg : Fin n → Nat := fun w => if clauseHasNeg c w then 2 - cntNeg w else 0
        have hd2 : ∀ w : Fin n, dPos w ≤ 2 ∧ dNeg w ≤ 2 := by
          intro w; dsimp only [dPos, dNeg]; constructor <;> split_ifs <;> omega
        obtain ⟨adj⟩ := bsim_adjust_vars (List.finRange n) (List.nodup_finRange n) dPos dNeg
          t1 sumIdx hsum_lt h1c h1r
          (fun w _ => ⟨by have := (hd2 w).1; omega, by have := (hd2 w).2; omega⟩)
          (fun w _ => ⟨by have := (hd2 w).1; omega, by have := (hd2 w).2; omega⟩)
          (fun w _ => ⟨by have := (hd2 w).1; omega, by have := (hd2 w).2; omega⟩)
          (fun w _ => by
            rw [hsum_eq]
            change ((canonClauseIneq cL).coeffs w + (canonClauseIneq cR).coeffs w).natAbs +
              dPos w + dNeg w ≤ maxCoeff
            have := Int.natAbs_add_le ((canonClauseIneq cL).coeffs w) ((canonClauseIneq cR).coeffs w)
            have := hL_fit.1 w; have := hR_fit.1 w; have := (hd2 w).1; have := (hd2 w).2; omega)
          (by
            rw [hsum_eq]
            change ((canonClauseIneq cL).rhs + (canonClauseIneq cR).rhs).natAbs +
              natSum (List.finRange n) dNeg ≤ maxRhs
            have := Int.natAbs_add_le (canonClauseIneq cL).rhs (canonClauseIneq cR).rhs
            have := hL_fit.2; have := hR_fit.2
            have hs := natSum_finRange_le dNeg (fun w => (hd2 w).2)
            omega)
        have hpvL : clauseHasPos cL v = true := memBool_iff_dag.mpr hvL
        have hnvR : clauseHasNeg cR v = true := memBool_iff_dag.mpr hvR
        have hnvL : clauseHasNeg cL v = false := by
          cases h : clauseHasNeg cL v with
          | false => rfl
          | true => exact False.elim (htL ((clauseIsTaut_iff_dag cL).mpr ⟨v, hvL, memBool_iff_dag.mp h⟩))
        have hpvR : clauseHasPos cR v = false := by
          cases h : clauseHasPos cR v with
          | false => rfl
          | true => exact False.elim (htR ((clauseIsTaut_iff_dag cR).mpr ⟨v, memBool_iff_dag.mp h, hvR⟩))
        have hnotBothL : ∀ w, ¬ (clauseHasPos cL w = true ∧ clauseHasNeg cL w = true) :=
          fun w ⟨hp, hn⟩ => htL ((clauseIsTaut_iff_dag cL).mpr ⟨w, memBool_iff_dag.mp hp, memBool_iff_dag.mp hn⟩)
        have hnotBothR : ∀ w, ¬ (clauseHasPos cR w = true ∧ clauseHasNeg cR w = true) :=
          fun w ⟨hp, hn⟩ => htR ((clauseIsTaut_iff_dag cR).mpr ⟨w, memBool_iff_dag.mp hp, memBool_iff_dag.mp hn⟩)
        have hcoeff_adj : ∀ w : Fin n,
            ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs w =
              2 * (if clauseHasPos c w then 1 else if clauseHasNeg c w then -1 else 0) := by
          intro w; rw [adj.spec.1 w, hsum_eq]; dsimp only [CPLineq.add, canonClauseIneq]
          rw [htLF, htRF]; simp only [List.mem_finRange, Bool.false_eq_true, ↓reduceIte, dPos, dNeg, cntPos, cntNeg]
          by_cases hwv : w = v
          · subst hwv
            simp only [hpvL, hnvL, hpvR, hnvR, ne_eq, not_true_eq_false, false_and, Bool.false_eq_true, ↓reduceIte]
            cases hp : clauseHasPos c w <;> cases hn : clauseHasNeg c w <;> simp
            exact False.elim (hnotBoth w ⟨hp, hn⟩)
          · have hpL_imp : clauseHasPos cL w = true → clauseHasPos c w = true := fun h =>
              memBool_iff_dag.mpr ((hsubL _ (memBool_iff_dag.mp h)).elim (fun e => absurd (congrArg Lit.var e) hwv) id)
            have hnL_imp : clauseHasNeg cL w = true → clauseHasNeg c w = true := fun h =>
              memBool_iff_dag.mpr ((hsubL _ (memBool_iff_dag.mp h)).elim (fun e => by cases e) id)
            have hpR_imp : clauseHasPos cR w = true → clauseHasPos c w = true := fun h =>
              memBool_iff_dag.mpr ((hsubR _ (memBool_iff_dag.mp h)).elim (fun e => by cases e) id)
            have hnR_imp : clauseHasNeg cR w = true → clauseHasNeg c w = true := fun h =>
              memBool_iff_dag.mpr ((hsubR _ (memBool_iff_dag.mp h)).elim (fun e => absurd (congrArg Lit.var e) hwv) id)
            simp only [hwv, ne_eq, not_false_eq_true, true_and]
            cases hpL : clauseHasPos cL w <;> cases hnL : clauseHasNeg cL w <;>
              cases hpR : clauseHasPos cR w <;> cases hnR : clauseHasNeg cR w <;>
              cases hp : clauseHasPos c w <;> cases hn : clauseHasNeg c w
            all_goals first | exact False.elim (hnotBoth w ⟨hp, hn⟩) |
              exact False.elim (hnotBothL w ⟨hpL, hnL⟩) | exact False.elim (hnotBothR w ⟨hpR, hnR⟩) |
              (have := hpL_imp hpL; rw [hp] at this; exact absurd this Bool.false_ne_true) |
              (have := hnL_imp hnL; rw [hn] at this; exact absurd this Bool.false_ne_true) |
              (have := hpR_imp hpR; rw [hp] at this; exact absurd this Bool.false_ne_true) |
              (have := hnR_imp hnR; rw [hn] at this; exact absurd this Bool.false_ne_true) | rfl
        have hrhs_adj : ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).rhs =
            2 - 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then 1 else 0) - 1 := by
          rw [adj.spec.2, hsum_eq]; dsimp only [CPLineq.add, canonClauseIneq]
          rw [htLF, htRF]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hsum_neg : intSum (List.finRange n) (fun w => if clauseHasNeg cL w then (1 : Int) else 0) +
              intSum (List.finRange n) (fun w => if clauseHasNeg cR w then (1 : Int) else 0) +
              intSum (List.finRange n) (fun w => (dNeg w : Int)) =
              1 + 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
            have hv1 : intSum (List.finRange n) (fun w => if w == v then (1 : Int) else 0) = 1 := by
              rw [intSum_single_finRange' v]
              · simp
              · intro w hne; have hbf : (w == v) = false := decide_eq_false hne; simp [hbf]
            calc
              intSum (List.finRange n) (fun w => if clauseHasNeg cL w then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun w => if clauseHasNeg cR w then (1 : Int) else 0) +
                  intSum (List.finRange n) (fun w => (dNeg w : Int))
                  = intSum (List.finRange n) (fun w =>
                      (if clauseHasNeg cL w then (1 : Int) else 0) +
                      (if clauseHasNeg cR w then (1 : Int) else 0) + (dNeg w : Int)) := by
                    rw [← intSum_add, ← intSum_add]
              _ = intSum (List.finRange n) (fun w => (if w == v then (1 : Int) else 0) +
                    2 * (if clauseHasNeg c w then (1 : Int) else 0)) := by
                  refine intSum_congr fun w _ => ?_; dsimp only [dNeg, cntNeg]
                  by_cases hwv : w = v
                  · subst hwv
                    simp only [hnvL, hnvR, beq_self_eq_true, ne_eq, not_true_eq_false, false_and,
                      Bool.false_eq_true, ↓reduceIte]
                    cases clauseHasNeg c w <;> simp
                  · have hbf : (w == v) = false := decide_eq_false hwv
                    have hnL_imp : clauseHasNeg cL w = true → clauseHasNeg c w = true := fun h =>
                      memBool_iff_dag.mpr ((hsubL _ (memBool_iff_dag.mp h)).elim (fun e => by cases e) id)
                    have hnR_imp : clauseHasNeg cR w = true → clauseHasNeg c w = true := fun h =>
                      memBool_iff_dag.mpr ((hsubR _ (memBool_iff_dag.mp h)).elim
                        (fun e => absurd (congrArg Lit.var e) hwv) id)
                    simp only [hwv, hbf, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true, ↓reduceIte]
                    cases hnL : clauseHasNeg cL w <;> cases hnR : clauseHasNeg cR w <;>
                      cases hn : clauseHasNeg c w
                    all_goals first |
                      (have := hnL_imp hnL; rw [hn] at this; exact absurd this Bool.false_ne_true) |
                      (have := hnR_imp hnR; rw [hn] at this; exact absurd this Bool.false_ne_true) | rfl
              _ = intSum (List.finRange n) (fun w => if w == v then (1 : Int) else 0) +
                    2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
                  rw [intSum_add, intSum_mul_left]
              _ = 1 + 2 * intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) := by
                  rw [hv1]
          omega
        have hdiv_all : ∀ w : Fin n,
            ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).coeffs w % (2 : Int) = 0 :=
          fun w => by rw [hcoeff_adj w, Int.mul_emod_right]
        have hdiv_eq : ((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).div 2 = canonClauseIneq c := by
          dsimp only [CPLineq.div, canonClauseIneq]; rw [htautF]; simp only [Bool.false_eq_true, ↓reduceIte]
          congr 1
          · funext w; rw [hcoeff_adj w]; exact Int.mul_ediv_cancel_left _ (by decide)
          · rw [hrhs_adj]
            let K : Nat := ((List.finRange n).filter (fun w => clauseHasNeg c w)).length
            have hK_eq : intSum (List.finRange n) (fun w => if clauseHasNeg c w then (1 : Int) else 0) =
                (K : Int) := by
              suffices h : ∀ (l : List (Fin n)),
                  intSum l (fun w => if clauseHasNeg c w then (1 : Int) else 0) =
                    ((l.filter (fun w => clauseHasNeg c w)).length : Int) from h (List.finRange n)
              intro l; induction l with
              | nil => simp [intSum_nil]
              | cons a ls ih => rw [intSum_cons, ih, List.filter_cons]; cases clauseHasNeg c a <;> simp [Int.add_comm]
            rw [hK_eq]
            have h1 : 2 - 2 * (K : Int) - 1 = 1 - ((2 : Nat) : Int) * (K : Int) := by omega
            rw [h1]; exact ceilDiv_one_sub_mul' K (M := 2) (by decide)
        have hdiv_fit : LineFits maxCoeff maxRhs (((cpRun [] adj.trace.steps).getD adj.idx (.zero n)).div 2) := by
          rw [hdiv_eq]; exact canonClauseIneq_fits h1c (by omega) c
        obtain ⟨divOut⟩ := bsim_div_step adj.trace adj.idx adj.idx_lt 2 (by decide) h2D hdiv_all hdiv_fit
        refine ⟨{
          trace := divOut.trace, idx := divOut.idx, idx_lt := divOut.idx_lt,
          ext := BSimExtends.trans (base.push_extends _ _ _ _) (BSimExtends.trans adj.ext divOut.ext),
          len_le := by
            have h1 : t1.steps.length = base.steps.length + 1 := by
              dsimp only [t1]; exact base.push_len _ _ _ _
            have h2 : adj.trace.steps.length ≤ t1.steps.length + 6 * n :=
              calc adj.trace.steps.length ≤ t1.steps.length + 6 * (List.finRange n).length := adj.len_le
                _ = t1.steps.length + 6 * n := by rw [List.length_finRange]
            have h3 := divOut.len_le; omega,
          spec := by rw [divOut.spec, hdiv_eq] }⟩

private theorem bsim_dagSteps {n : Nat} (cnf : CNF n) (ss : List (DAGResStep n))
    (maxC maxK maxD maxCoeff maxRhs : Nat)
    (hmaxC : ∀ c ∈ cnf, c.length ≤ maxC)
    (hK : maxC + 2 ≤ maxK) (hD : maxC + 2 ≤ maxD)
    (hC : 3 * (maxC + 2) + 3 ≤ maxCoeff) (hR : (n + 2) * (maxC + 4) + 2 ≤ maxRhs) :
    ∀ (prevC : List (Clause n)) (base : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs)
      (zeroIdx : Nat), zeroIdx < base.steps.length →
      (cpRun [] base.steps).getD zeroIdx (.zero n) = .zero n →
      ∀ (idxMap : List Nat), idxMap.length = prevC.length →
      (∀ (i : Nat), i < prevC.length →
        idxMap.getD i 0 < base.steps.length ∧
        (cpRun [] base.steps).getD (idxMap.getD i 0) (.zero n) =
          canonClauseIneq (prevC.getD i [])) →
      dagStepsValid cnf prevC ss = true →
      ∃ (tr : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs) (idxMap' : List Nat),
        tr.steps.length ≤ base.steps.length + (6 * n + 2) * ss.length ∧
        idxMap'.length = prevC.length + ss.length ∧
        (∀ (i : Nat), i < (prevC ++ ss.map DAGResStep.clause).length →
          idxMap'.getD i 0 < tr.steps.length ∧
          (cpRun [] tr.steps).getD (idxMap'.getD i 0) (.zero n) =
            canonClauseIneq ((prevC ++ ss.map DAGResStep.clause).getD i [])) := by
  induction ss with
  | nil =>
      intro prevC base _ _ _ idxMap hlen hinv _
      refine ⟨base, idxMap, by simp, by simp [hlen], fun i hi => ?_⟩
      simp only [List.map_nil, List.append_nil] at hi ⊢; exact hinv i hi
  | cons s ss ih =>
      intro prevC base zeroIdx hzero_lt hzero_eq idxMap hlen hinv hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs_val, hss_val⟩ := hval
      have h1K : 2 ≤ maxK := by omega
      have h2D : 2 ≤ maxD := by omega
      have hC3 : 3 * (maxC + 1) ≤ maxCoeff := by omega
      have h6C : 6 ≤ maxCoeff := by omega
      have hR1 : (n + 1) * (maxC + 1) ≤ maxRhs := by nlinarith
      have hR2 : 2 * n + 1 ≤ maxRhs := by nlinarith
      have hR4 : 4 * n + 2 ≤ maxRhs := by nlinarith
      have hstep : Nonempty (BSimOut cnf base (fun l => l = canonClauseIneq s.clause) (6 * n + 2)) := by
        cases s with
        | axiomClause c =>
            exact bsim_axiomClause hmaxC (by omega) (by omega) hC3 hR1
              base zeroIdx hzero_lt hzero_eq c (of_decide_eq_true hs_val)
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hget : prevC[idx]? with
            | none => rw [hget] at hs_val; cases hs_val
            | some c₀ =>
                rw [hget] at hs_val
                have hidx_lt : idx < prevC.length := by
                  by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                have hc₀_eq : prevC.getD idx [] = c₀ := by
                  simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
                have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                  of_decide_eq_true (List.all_eq_true.mp hs_val l hl)
                have ⟨hi_lt, hi_eq⟩ := hinv idx hidx_lt; rw [hc₀_eq] at hi_eq
                obtain ⟨out⟩ := bsim_weaken (by omega) (by omega) hR2 base zeroIdx hzero_lt hzero_eq
                  c₀ c hsub (idxMap.getD idx 0) hi_lt hi_eq
                exact ⟨{ out with len_le := Nat.le_trans out.len_le (Nat.le_add_right _ 2) }⟩
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hs_val
            cases hL : prevC[iL]? with
            | none => rw [hL] at hs_val; cases hs_val
            | some cL =>
                cases hR' : prevC[iR]? with
                | none => rw [hL, hR'] at hs_val; cases hs_val
                | some cR =>
                    rw [hL, hR'] at hs_val
                    simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hs_val
                    have hiL_lt : iL < prevC.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR_lt : iR < prevC.length := by
                      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR'; cases hR'
                    have hcL_eq : prevC.getD iL [] = cL := by
                      simp only [List.getD_eq_getElem?_getD, hL, Option.getD_some]
                    have hcR_eq : prevC.getD iR [] = cR := by
                      simp only [List.getD_eq_getElem?_getD, hR', Option.getD_some]
                    have ⟨hL_lt, hL_eq⟩ := hinv iL hiL_lt; have ⟨hR_lt, hR_eq⟩ := hinv iR hiR_lt
                    rw [hcL_eq] at hL_eq; rw [hcR_eq] at hR_eq
                    exact bsim_resolve h1K h2D h6C hR4 base zeroIdx hzero_lt hzero_eq v cL cR c
                      hs_val.1 hs_val.2.1 hs_val.2.2.1 hs_val.2.2.2
                      (idxMap.getD iL 0) (idxMap.getD iR 0) hL_lt hR_lt hL_eq hR_eq
      obtain ⟨out⟩ := hstep
      have hzero_lt' : zeroIdx < out.trace.steps.length := Nat.lt_of_lt_of_le hzero_lt out.ext.1
      have hzero_eq' : (cpRun [] out.trace.steps).getD zeroIdx (.zero n) = .zero n := by
        rw [out.ext.2 zeroIdx hzero_lt, hzero_eq]
      have hinv1 : ∀ (i : Nat), i < (prevC ++ [s.clause]).length →
          (idxMap ++ [out.idx]).getD i 0 < out.trace.steps.length ∧
          (cpRun [] out.trace.steps).getD ((idxMap ++ [out.idx]).getD i 0) (.zero n) =
            canonClauseIneq ((prevC ++ [s.clause]).getD i []) := by
        intro i hi; rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prevC.length
        · have hlt' : i < idxMap.length := hlen ▸ hlt
          have hidx_eq : (idxMap ++ [out.idx]).getD i 0 = idxMap.getD i 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
          have hc_eq : (prevC ++ [s.clause]).getD i [] = prevC.getD i [] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have ⟨h1, h2⟩ := hinv i hlt
          rw [hidx_eq, hc_eq]
          exact ⟨Nat.lt_of_lt_of_le h1 out.ext.1, by rw [out.ext.2 _ h1, h2]⟩
        · have heq : i = prevC.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact ⟨out.idx_lt, out.spec⟩
      obtain ⟨tr, idxMap', htr_len, hmap_len, htr_inv⟩ :=
        ih (prevC ++ [s.clause]) out.trace zeroIdx hzero_lt' hzero_eq'
          (idxMap ++ [out.idx]) (by simp [hlen]) hinv1 hss_val
      refine ⟨tr, idxMap', ?_, ?_, ?_⟩
      · have h1 := out.len_le; rw [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
      · rw [hmap_len, List.length_append, List.length_singleton, List.length_cons]; omega
      · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using htr_inv

/-- Bounded-magnitude polynomial Cutting Planes simulation of a general `DAGResProof`: produces
a valid `CPProof cnf` whose steps, scalar multipliers, divisors, and intermediate inequality
coefficients/RHS stay uniformly bounded by polynomials in `n` and `(encodeCNFW cnf).length`,
with size `≤ (6 * n + 2) * π.size + 3`. -/
theorem boundedCPProof_of_dagResProof {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ ρ : CPProof cnf,
      ρ.size ≤ (6 * n + 2) * π.size + 3 ∧
      (∀ s ∈ ρ.steps, StepFits (encodeCNFW cnf).length ((encodeCNFW cnf).length + 2)
        ((encodeCNFW cnf).length + 2) ρ.steps.length s) ∧
      (∀ l ∈ cpRun [] ρ.steps, LineFits (3 * ((encodeCNFW cnf).length + 2) + 3)
        ((n + 2) * ((encodeCNFW cnf).length + 4) + 2) l) := by
  let maxC := (encodeCNFW cnf).length
  let maxK := maxC + 2
  let maxD := maxC + 2
  let maxCoeff := 3 * (maxC + 2) + 3
  let maxRhs := (n + 2) * (maxC + 4) + 2
  have h1c : 1 ≤ maxCoeff := by omega
  have h1r : 1 ≤ maxRhs := by
    have : 1 ≤ (n + 2) * (maxC + 4) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
  by_cases hn0 : n = 0
  · subst hn0
    have hnil : ([] : Clause 0) ∈ cnf := by
      have hunsat : cnf.Unsatisfiable := dagRes_sound π
      have hf : cnf.eval (fun v => Fin.elim0 v) = false := hunsat _
      by_contra hnot
      have ht : cnf.eval (fun v => Fin.elim0 v) = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc; cases c with | nil => exact False.elim (hnot hc) | cons l _ => exact Fin.elim0 l.var
      rw [ht] at hf; cases hf
    have hval : cpStepsValid cnf [] [.axiomClause []] = true := by
      simp only [cpStepsValid, CPStep.isValid, decide_eq_true hnil, Bool.and_self]
    refine ⟨{
      steps := [.axiomClause []]
      valid := hval
      nonempty := by simp
      last_contra := by
        simp only [cpRun, List.nil_append, List.length_singleton, Nat.sub_self,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
          CPStep.ineq, clauseToCPLineq, CPLineq.isContradiction, intSum_nil,
          List.finRange_zero, List.all_nil]
        decide },
      by simp [CPProof.size], ?_, ?_⟩
    · intro s hs; rw [List.mem_singleton.mp hs]; simp [StepFits]
    · intro l hl
      simp only [cpRun, CPStep.ineq, List.nil_append, List.mem_singleton] at hl
      rw [hl]; dsimp only [clauseToCPLineq]
      exact ⟨fun v => Fin.elim0 v, by simp [intSum_nil]⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let v0 : Fin n := ⟨0, hn_pos⟩
    let t0 : BoundedSimTrace cnf maxC maxK maxD maxCoeff maxRhs :=
      { steps := [], valid := rfl,
        steps_bd := (fun _ h => by cases h),
        lines_bd := (fun _ h => by cases h) }
    have hax0 : (CPStep.axiomNonneg v0).isValid cnf (cpRun [] t0.steps) = true := rfl
    have hax0_sf : StepFits maxC maxK maxD t0.steps.length (.axiomNonneg v0) := trivial
    have hax0_lf : LineFits maxCoeff maxRhs ((CPStep.axiomNonneg v0).ineq (cpRun [] t0.steps)) :=
      ⟨fun w => by
          dsimp only [CPStep.ineq]
          by_cases h : w = v0
          · simp [h]; omega
          · simp [h],
       by dsimp only [CPStep.ineq]; simp⟩
    let t1 := t0.push (.axiomNonneg v0) hax0 hax0_sf hax0_lf
    have ht0_getD : (cpRun [] t1.steps).getD 0 (.zero n) =
        (CPStep.axiomNonneg v0).ineq (cpRun [] t0.steps) :=
      t0.push_getD _ hax0 hax0_sf hax0_lf
    have hsc0 : (CPStep.scale (n := n) 0 0).isValid cnf (cpRun [] t1.steps) = true := rfl
    have hsc0_sf : StepFits maxC maxK maxD t1.steps.length (CPStep.scale (n := n) 0 0) :=
      ⟨Nat.zero_le _, by
        simp only [t1, BoundedSimTrace.push, List.length_append, List.length_singleton]; exact Nat.lt_succ_self _⟩
    have hsc0_lf : LineFits maxCoeff maxRhs ((CPStep.scale (n := n) 0 0).ineq (cpRun [] t1.steps)) := by
      dsimp only [CPStep.ineq, CPLineq.scale]; rw [ht0_getD]
      exact ⟨fun w => by simp, by simp⟩
    let t2 := t1.push (CPStep.scale (n := n) 0 0) hsc0 hsc0_sf hsc0_lf
    have hzero_lt : 1 < t2.steps.length := by
      simp only [t2, t1, t0, BoundedSimTrace.push, List.length_append, List.length_singleton,
        List.length_nil]
      decide
    have hzero_eq : (cpRun [] t2.steps).getD 1 (.zero n) = .zero n := by
      have ht1l : t1.steps.length = 1 := by
        simp only [t1, t0, BoundedSimTrace.push, List.length_append, List.length_singleton,
          List.length_nil]
      have ht1_getD : (cpRun [] t2.steps).getD 1 (.zero n) =
          (CPStep.scale (n := n) 0 0).ineq (cpRun [] t1.steps) := by
        dsimp only [t2]; rw [← ht1l]; exact t1.push_getD _ hsc0 hsc0_sf hsc0_lf
      rw [ht1_getD]; dsimp only [CPStep.ineq, CPLineq.scale]; rw [ht0_getD]
      dsimp only [CPStep.ineq, CPLineq.zero]; congr 1; funext w; simp
    obtain ⟨tr, idxMap, htr_len, hmap_len, htr_inv⟩ := bsim_dagSteps cnf π.steps
      maxC maxK maxD maxCoeff maxRhs (fun _ hc => clause_length_le_cnfW hc)
      (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      [] t2 1 hzero_lt hzero_eq [] rfl (fun i hi => by simp at hi) π.valid
    have hlen_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    let kLast := π.steps.length - 1
    have hkLast : kLast < (π.steps.map DAGResStep.clause).length := by
      rw [List.length_map]; omega
    have ⟨hlast_lt, hlast_eq⟩ := htr_inv kLast (by simpa using hkLast)
    have hclause_nil : ((π.steps.map DAGResStep.clause).getD kLast []) = [] := by
      have h1 : (π.steps.map DAGResStep.clause).getD kLast [] =
          (π.steps.getD kLast (.axiomClause [])).clause := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (show kLast < π.steps.length by omega), Option.map_some,
          Option.getD_some]
      have h2 : π.steps.getD kLast (.axiomClause []) = π.steps.getLast π.nonempty := by
        dsimp only [kLast]
        simp only [List.getD_eq_getElem?_getD, List.getLast_eq_getElem,
          List.getElem?_eq_getElem (show π.steps.length - 1 < π.steps.length by omega),
          Option.getD_some]
      rw [h1, h2, π.last_nil]
    simp only [List.nil_append] at hlast_eq
    rw [hclause_nil] at hlast_eq
    have hcontra : (canonClauseIneq ([] : Clause n)).isContradiction = true :=
      canonClauseIneq_nil_isContradiction n
    let idx := idxMap.getD kLast 0
    have hidx' : idx < (cpRun [] tr.steps).length := by
      rw [cpRun_length, List.length_nil, Nat.zero_add]; exact hlast_lt
    have hsc_val : (CPStep.scale (n := n) 1 idx).isValid cnf (cpRun [] tr.steps) = true :=
      decide_eq_true hidx'
    have hsc_sf : StepFits maxC maxK maxD tr.steps.length (CPStep.scale (n := n) 1 idx) :=
      ⟨by omega, hlast_lt⟩
    have hsc_lf : LineFits maxCoeff maxRhs
        ((CPStep.scale (n := n) 1 idx).ineq (cpRun [] tr.steps)) := by
      dsimp only [CPStep.ineq, CPLineq.scale]; rw [hlast_eq]
      have hnr : n + 1 ≤ maxRhs := by
        have hmul : n + 2 ≤ (n + 2) * (maxC + 4) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      have hfit := canonClauseIneq_fits (n := n) (maxCoeff := maxCoeff) (maxRhs := maxRhs) h1c hnr []
      exact ⟨fun w => by simpa [Int.one_mul] using hfit.1 w, by simpa [Int.one_mul] using hfit.2⟩
    let tf := tr.push (CPStep.scale (n := n) 1 idx) hsc_val hsc_sf hsc_lf
    refine ⟨{
      steps := tf.steps
      valid := tf.valid
      nonempty := by rw [← List.length_pos_iff_ne_nil, tr.push_len]; exact Nat.succ_pos _
      last_contra := by
        rw [tr.push_len, Nat.add_sub_cancel, tr.push_getD _ hsc_val hsc_sf hsc_lf]
        dsimp only [CPStep.ineq]; rw [hlast_eq]
        simpa [CPLineq.scale, CPLineq.isContradiction] using hcontra },
      ?_, tf.steps_bd, tf.lines_bd⟩
    dsimp only [CPProof.size, tf]
    rw [tr.push_len]
    simp only [t2, t1, t0, BoundedSimTrace.push, List.length_append, List.length_singleton,
      List.length_nil] at htr_len
    dsimp only [DAGResProof.size]; omega

end DAGResToBoundedCP

end PNP.CuttingPlanesWordArith
