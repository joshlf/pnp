import PNP.KabanetsImpagliazzoWitnessIsolation
import PNP.UniformEPrMANearMaxCheck
import PNP.WilliamsBinaryInstantiationDiag

/-!
# RPN Tree Deserialization, Field Polynomial Arithmetic, and QBF Witness Verification

This module supplies the `ValPolyComp` building blocks for `tvQBF ∈ InBM_NEXP`:
1. `valWordToVal` / `valToRPNWord` 2-bit RPN binary-tree serialization.
2. Bounded field-vector validators (`valIsUnaryVal`, `valIsCanonNat`, `valIsNatVec`),
   `valNatListEq`, `GF(2^q)[T]` polynomial arithmetic (`valGFPolyXor`, `valGFPolyScale`,
   `valGFPolyMul`), and `valArithPoly`.
3. Bottom-up balanced QBF tree verification (`qbfWitnessTree`, `valQBFVerify`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoShamirQBF

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.KabanetsImpagliazzoWitnessIsolation

private theorem valFst_cons (x y : Val) : valFst (.cons x y) = x := rfl
private theorem valSnd_cons (x y : Val) : valSnd (.cons x y) = y := rfl

private theorem boolToVal_eq_valTrue (b : Bool) : boolToVal b = valTrue ↔ b = true := by
  cases b <;> simp [boolToVal, valTrue]

private theorem wordToVal_inj : Function.Injective wordToVal := by
  intro w1 w2 h
  induction w1 generalizing w2 with
  | nil => cases w2 with | nil => rfl | cons _ _ => cases h
  | cons b bs ih =>
      cases w2 with
      | nil => cases h
      | cons c cs =>
          injection h with hbc hrest
          have h1 : b = c := by cases b <;> cases c <;> simp [boolToVal, valTrue] at hbc ⊢
          subst h1
          exact congrArg _ (ih hrest)

/-! ## Section 1: RPN Binary Word-to-`Val` Tree Deserializer -/

section RPNTree

private def rpnBitStep (a : Val) : Val :=
  let b := valFst a
  let st := valFst (valSnd a)
  let mode := valFst st
  let stk := valSnd st
  match mode with
  | .nil =>
      match b with
      | .nil => .cons valTrue stk
      | .cons _ _ => .cons .nil .nil
  | .cons _ _ =>
      match b with
      | .nil => .cons .nil (.cons .nil stk)
      | .cons _ _ =>
          match stk with
          | .cons r (.cons l rest) => .cons .nil (.cons (.cons l r) rest)
          | _ => .cons .nil .nil

private theorem vp_rpnBitStep : ValPolyComp rpnBitStep := by
  have hStep := vp_ite (vp_fstOf vp_p2)
    (vp_ite vp_fst
      (valPolyComp_match (vp_sndOf vp_p2) (vp_const (.cons .nil .nil))
        (valPolyComp_match (vp_fstOf vp_snd) (vp_const (.cons .nil .nil))
          (vp_pair (vp_const .nil)
            (vp_pair (vp_pair vp_fst (vp_fstOf (vp_sndOf vp_snd)))
              (vp_fstOf vp_snd)))))
      (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) (vp_sndOf vp_p2))))
    (vp_ite vp_fst (vp_const (.cons .nil .nil)) (vp_pair (vp_const valTrue) (vp_sndOf vp_p2)))
  refine valPolyComp_congr (fun a => ?_) hStep
  dsimp only [rpnBitStep, valFst, valSnd]
  cases a with
  | nil => rfl
  | cons b r =>
      cases r with
      | nil => cases b <;> rfl
      | cons st _ =>
          cases st with
          | nil => cases b <;> rfl
          | cons m stk =>
              cases m with
              | nil => cases b <;> rfl
              | cons _ _ =>
                  cases b with
                  | nil => rfl
                  | cons _ _ =>
                      cases stk with
                      | nil => rfl
                      | cons _ tl => cases tl <;> rfl

private theorem rpnBitStep_encSize (h ac ct : Val) :
    encSize (rpnBitStep (.cons h (.cons ac ct))) ≤ encSize ac + 4 := by
  dsimp only [rpnBitStep, valFst_cons, valSnd_cons]
  cases ac with
  | nil =>
      have hvt : encSize valTrue = 3 := rfl
      have hnil : encSize (Val.nil) = 1 := rfl
      cases h <;> simp only [valFst, valSnd, encSize, hvt, hnil] <;> omega
  | cons m stk =>
      simp only [valFst_cons, valSnd_cons]
      have hstk := encSize_pos stk
      cases m with
      | nil =>
          have hvt : encSize valTrue = 3 := rfl
          have hnil : encSize (Val.nil) = 1 := rfl
          cases h <;> simp only [encSize, hvt, hnil] <;> omega
      | cons m1 m2 =>
          have hm1 := encSize_pos m1; have hm2 := encSize_pos m2
          have hnil : encSize (Val.nil) = 1 := rfl
          cases h with
          | nil => simp only [encSize, hnil]; omega
          | cons _ _ =>
              cases stk with
              | nil => simp only [encSize, hnil]; omega
              | cons r tl =>
                  cases tl with
                  | nil => simp only [encSize, hnil]; omega
                  | cons l rest => simp only [encSize, hnil]; omega

/-- Deserialize a 2-bit RPN word back into a binary `Val` tree. -/
def valWordToVal (w : Val) : Val :=
  valFst (valSnd (valFoldAux rpnBitStep w (.cons .nil .nil) .nil))

/-- `valWordToVal` is `ValPolyComp`. -/
theorem vp_valWordToVal : ValPolyComp valWordToVal :=
  vp_fstOf (vp_sndOf (vp_fold_add vp_rpnBitStep 4 0 (fun h ac ct => by
    simp only [Nat.pow_zero, Nat.mul_one]
    exact rpnBitStep_encSize h ac ct) vp_id (vp_const (.cons .nil .nil)) (vp_const .nil)))

/-- Canonical 2-bit RPN binary encoding of any `Val` binary tree. -/
def valToRPNWord : Val → List Bool
  | .nil => [false, false]
  | .cons l r => valToRPNWord l ++ valToRPNWord r ++ [false, true]

/-- Bit-length bound `(valToRPNWord t).length ≤ 2 * encSize t`. -/
theorem valToRPNWord_length_le (t : Val) : (valToRPNWord t).length ≤ 2 * encSize t := by
  induction t with
  | nil => simp [valToRPNWord, encSize]
  | cons l r ihl ihr =>
      simp only [valToRPNWord, List.length_append, List.length_cons, List.length_nil, encSize]
      omega

/-- Exact RPN round-trip identity `valWordToVal (wordToVal (valToRPNWord t)) = t`. -/
theorem valWordToVal_rpn (t : Val) : valWordToVal (wordToVal (valToRPNWord t)) = t := by
  have hgen : ∀ (v stk : Val) (rest : List Bool),
      valFoldAux rpnBitStep (wordToVal (valToRPNWord v ++ rest)) (.cons .nil stk) .nil =
        valFoldAux rpnBitStep (wordToVal rest) (.cons .nil (.cons v stk)) .nil := by
    intro v; induction v with
    | nil =>
        intro stk rest
        simp only [valToRPNWord, List.cons_append, List.nil_append, wordToVal, valFoldAux]
        rfl
    | cons l r ihl ihr =>
        intro stk rest
        simp only [valToRPNWord, List.append_assoc]
        rw [ihl stk (valToRPNWord r ++ ([false, true] ++ rest)),
          ihr (.cons l stk) ([false, true] ++ rest)]
        rfl
  dsimp only [valWordToVal]
  have h0 := hgen t .nil []
  simp only [List.append_nil] at h0
  rw [h0]
  rfl

end RPNTree

/-! ## Section 2: Validators, NatVec Equality, and `GF(2^q)[T]` Polynomial Operations -/

section Helpers

/-- Normalize any `Val` truth value to `valTrue` or `.nil`. -/
def valBool (v : Val) : Val :=
  match v with
  | .nil => .nil
  | .cons _ _ => valTrue

/-- `valBool` is `ValPolyComp`. -/
theorem vp_valBool : ValPolyComp valBool :=
  valPolyComp_congr (fun a => by cases a <;> rfl) (vp_ite vp_id (vp_const valTrue) (vp_const .nil))

/-- `valBool` preserves `boolToVal`. -/
theorem valBool_boolToVal (b : Bool) : valBool (boolToVal b) = boolToVal b := by
  cases b <;> rfl

private theorem valBool_is_bool (v : Val) : ∃ b : Bool, valBool v = boolToVal b := by
  cases v with
  | nil => exact ⟨false, rfl⟩
  | cons _ _ => exact ⟨true, rfl⟩

/-- Validate that `h` encodes a Boolean `boolToVal b`. -/
def valIsWordBit (h : Val) : Val :=
  match h with
  | .nil => valTrue
  | .cons x y =>
      match x with
      | .nil => match y with | .nil => valTrue | .cons _ _ => .nil
      | .cons _ _ => .nil

/-- `valIsWordBit` is `ValPolyComp`. -/
theorem vp_valIsWordBit : ValPolyComp valIsWordBit :=
  valPolyComp_congr (fun a => by
    cases a with
    | nil => rfl
    | cons x y => cases x <;> cases y <;> rfl)
    (vp_ite vp_id (vp_ite vp_fst (vp_const .nil) (vp_ite vp_snd (vp_const .nil) (vp_const valTrue)))
      (vp_const valTrue))

/-- Characterization of `valIsWordBit h = valTrue`. -/
theorem valIsWordBit_iff (h : Val) :
    valIsWordBit h = valTrue ↔ ∃ b : Bool, h = boolToVal b := by
  cases h with
  | nil => exact ⟨fun _ => ⟨false, rfl⟩, fun _ => rfl⟩
  | cons x y =>
      cases x with
      | nil =>
          cases y with
          | nil => exact ⟨fun _ => ⟨true, rfl⟩, fun _ => rfl⟩
          | cons _ _ =>
              constructor
              · intro hh; cases hh
              · rintro ⟨_ | _, he⟩
                · cases he
                · injection he with _ h2; cases h2
      | cons _ _ =>
          constructor
          · intro hh; cases hh
          · rintro ⟨_ | _, he⟩
            · cases he
            · injection he with h1 _; cases h1

/-- `valIsWordBit h` always returns a `boolToVal`. -/
theorem valIsWordBit_eq_bool (h : Val) : ∃ b : Bool, valIsWordBit h = boolToVal b := by
  cases h with
  | nil => exact ⟨true, rfl⟩
  | cons x y =>
      cases x with
      | nil => cases y with | nil => exact ⟨true, rfl⟩ | cons _ _ => exact ⟨false, rfl⟩
      | cons _ _ => exact ⟨false, rfl⟩

/-- Validate that `xs` is a binary word `wordToVal w`. -/
def valIsWordVal (xs : Val) : Val :=
  valAll (fun a => valIsWordBit (valFst a)) xs .nil

/-- `valIsWordVal` is `ValPolyComp`. -/
theorem vp_valIsWordVal : ValPolyComp valIsWordVal :=
  vp_valAll (vp_comp vp_valIsWordBit vp_fst) vp_id (vp_const .nil)

private theorem valAll_eq_valTrue_iff (pred : Val → Val)
    (hbool : ∀ h, ∃ b : Bool, pred (.cons h .nil) = boolToVal b) :
    ∀ xs : Val,
      (valAll pred xs .nil = valTrue ↔
        ∃ ys : List Val, xs = listToVal id ys ∧ ∀ y ∈ ys, pred (.cons y .nil) = valTrue) := by
  have hgen : ∀ (xs : Val) (acc : Bool),
      valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (pred (.cons (valFst a) (valSnd (valSnd a))))))
        xs (boolToVal acc) .nil = valTrue ↔
      acc = true ∧ ∃ ys : List Val, xs = listToVal id ys ∧ ∀ y ∈ ys, pred (.cons y .nil) = valTrue := by
    intro xs; induction xs with
    | nil =>
        intro acc; cases acc <;> simp [valFoldAux, boolToVal, valTrue]
        exact ⟨[], rfl, fun _ hy => nomatch hy⟩
    | cons h t _ iht =>
        intro acc
        obtain ⟨bh, hbh⟩ := hbool h
        change valFoldAux _ t (valAnd (.cons (boolToVal acc) (pred (.cons h .nil)))) .nil = valTrue ↔ _
        rw [hbh, valAnd_bool, iht (acc && bh)]
        constructor
        · rintro ⟨hand, ys, rfl, hys⟩
          simp only [Bool.and_eq_true] at hand
          refine ⟨hand.1, h :: ys, rfl, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hbh.trans (congrArg boolToVal hand.2)
          · exact hys y hy'
        · rintro ⟨rfl, ys, hxs, hys⟩
          cases ys with
          | nil => cases hxs
          | cons y ys' =>
              simp only [listToVal, id_eq] at hxs
              cases hxs
              have hy0 := hys h List.mem_cons_self
              rw [hbh] at hy0
              have hbh_t : bh = true := by cases bh <;> simp [boolToVal, valTrue] at hy0 ⊢
              exact ⟨by simp [hbh_t], ys', rfl, fun z hz => hys z (List.mem_cons_of_mem _ hz)⟩
  intro xs
  simpa [valAll, valTrue] using hgen xs true

/-- Characterization of `valIsWordVal xs = valTrue`. -/
theorem valIsWordVal_iff (xs : Val) :
    valIsWordVal xs = valTrue ↔ ∃ w : List Bool, xs = wordToVal w := by
  rw [valIsWordVal, valAll_eq_valTrue_iff _ (fun h => valIsWordBit_eq_bool h)]
  constructor
  · rintro ⟨ys, rfl, hys⟩
    induction ys with
    | nil => exact ⟨[], rfl⟩
    | cons y yt ih =>
        obtain ⟨b, rfl⟩ := (valIsWordBit_iff y).mp (hys y List.mem_cons_self)
        obtain ⟨w, hw⟩ := ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        exact ⟨b :: w, by dsimp only [listToVal, id_eq] at hw ⊢; rw [hw]; rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨w.map boolToVal, ?_, fun y hy => ?_⟩
    · induction w with
      | nil => rfl
      | cons b ws ih => simp only [wordToVal, List.map_cons, listToVal, id_eq, ih]
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact (valIsWordBit_iff _).mpr ⟨b, rfl⟩

/-- `valIsWordVal` accepts every `wordToVal w`. -/
theorem valIsWordVal_word (w : List Bool) : valIsWordVal (wordToVal w) = valTrue :=
  (valIsWordVal_iff (wordToVal w)).mpr ⟨w, rfl⟩

private theorem valIsWordVal_eq_bool (xs : Val) : ∃ b : Bool, valIsWordVal xs = boolToVal b := by
  have hgen : ∀ (ys : Val) (acc : Bool), ∃ b : Bool,
      valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (valIsWordBit (valFst a))))
        ys (boolToVal acc) .nil = boolToVal b := by
    intro ys; induction ys with
    | nil => intro acc; exact ⟨acc, rfl⟩
    | cons h t _ iht =>
        intro acc
        obtain ⟨bh, hbh⟩ := valIsWordBit_eq_bool h
        change ∃ b, valFoldAux _ t (valAnd (.cons (boolToVal acc) (valIsWordBit h))) .nil = boolToVal b
        rw [hbh, valAnd_bool]
        exact iht (acc && bh)
  exact hgen xs true

/-- Validate that `xs` is canonical unary `.nil` spine `unaryVal n`. -/
def valIsUnaryVal (xs : Val) : Val :=
  valAll (fun a => valNot (valFst a)) xs .nil

/-- `valIsUnaryVal` is `ValPolyComp`. -/
theorem vp_valIsUnaryVal : ValPolyComp valIsUnaryVal :=
  vp_valAll (vp_comp vp_valNot vp_fst) vp_id (vp_const .nil)

/-- Characterization of `valIsUnaryVal xs = valTrue`. -/
theorem valIsUnaryVal_iff (xs : Val) :
    valIsUnaryVal xs = valTrue ↔ xs = unaryVal (valSpineLen xs) := by
  rw [valIsUnaryVal, valAll_eq_valTrue_iff _
    (fun h => by cases h with | nil => exact ⟨true, rfl⟩ | cons _ _ => exact ⟨false, rfl⟩)]
  constructor
  · rintro ⟨ys, rfl, hys⟩
    induction ys with
    | nil => rfl
    | cons y yt ih =>
        have hy0 := hys y List.mem_cons_self
        have hy_nil : y = .nil := by cases y with | nil => rfl | cons _ _ => cases hy0
        subst hy_nil
        have hih := ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        simp only [listToVal, id_eq, valSpineLen, unaryVal, Nat.add_comm 1] at hih ⊢
        exact congrArg (Val.cons .nil) hih
  · intro h
    rw [h]
    refine ⟨List.replicate (valSpineLen xs) .nil, ?_, fun y hy => ?_⟩
    · induction (valSpineLen xs) with
      | zero => rfl
      | succ k ih => simp [unaryVal, List.replicate_succ, listToVal, id_eq, ih]
    · simp only [List.mem_replicate] at hy; rw [hy.2]; rfl

/-- `valIsUnaryVal` accepts every `unaryVal n`. -/
theorem valIsUnaryVal_unary (n : Nat) : valIsUnaryVal (unaryVal n) = valTrue := by
  rw [valIsUnaryVal_iff, valSpineLen_unaryVal]

/-- `valIsUnaryVal xs` always returns a `boolToVal`. -/
theorem valIsUnaryVal_eq_bool (xs : Val) : ∃ b : Bool, valIsUnaryVal xs = boolToVal b := by
  have hgen : ∀ (ys : Val) (acc : Bool), ∃ b : Bool,
      valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (valNot (valFst a))))
        ys (boolToVal acc) .nil = boolToVal b := by
    intro ys; induction ys with
    | nil => intro acc; exact ⟨acc, rfl⟩
    | cons h t _ iht =>
        intro acc
        have hbh : ∃ bh : Bool, valNot h = boolToVal bh := by
          cases h with | nil => exact ⟨true, rfl⟩ | cons _ _ => exact ⟨false, rfl⟩
        obtain ⟨bh, hbh⟩ := hbh
        change ∃ b, valFoldAux _ t (valAnd (.cons (boolToVal acc) (valNot h))) .nil = boolToVal b
        rw [hbh, valAnd_bool]
        exact iht (acc && bh)
  exact hgen xs true

/-- Validate canonical `natToVal k` strictly below `2 ^ valSpineLen wLenU`. -/
def valIsCanonNat (wLenU n : Val) : Val :=
  valAnd (.cons (valIsWordVal n)
    (valAnd (.cons (valWordEq (.cons n (valWordToNat n))) (valNot (valDropBy wLenU n)))))

/-- `valIsCanonNat` is `ValPolyComp`. -/
theorem vp_valIsCanonNat {wLenU n : Val → Val}
    (hw : ValPolyComp wLenU) (hn : ValPolyComp n) :
    ValPolyComp (fun a => valIsCanonNat (wLenU a) (n a)) :=
  vp_comp vp_valAnd
    (vp_pair (vp_comp vp_valIsWordVal hn)
      (vp_comp vp_valAnd (vp_pair (vp_comp vp_valWordEq (vp_pair hn (vp_comp vp_valWordToNat hn)))
        (vp_comp vp_valNot (vp_map2 vp_valDropBy hw hn)))))

/-- Characterization of `valIsCanonNat (unaryVal wLen) n = valTrue`. -/
theorem valIsCanonNat_iff (wLen : Nat) (n : Val) :
    valIsCanonNat (unaryVal wLen) n = valTrue ↔ ∃ k : Nat, k < 2 ^ wLen ∧ n = natToVal k := by
  dsimp only [valIsCanonNat]
  obtain ⟨bw, hbw⟩ := valIsWordVal_eq_bool n
  rw [hbw]
  cases bw with
  | false =>
      simp only [boolToVal, valAnd, valFst_cons, valSnd_cons]
      constructor
      · intro h; cases h
      · rintro ⟨k, _, rfl⟩
        have ht : valIsWordVal (natToVal k) = valTrue := valIsWordVal_word (natBits k)
        rw [ht] at hbw; cases hbw
  | true =>
      obtain ⟨w, rfl⟩ := (valIsWordVal_iff n).mp hbw
      rw [valWordToNat_word, natToVal, valWordEq_word]
      have hdrop : valNot (valDropBy (unaryVal wLen) (wordToVal w)) =
          boolToVal (decide (w.length ≤ wLen)) := by
        rw [valDropBy_word, valSpineLen_unaryVal]
        cases hrem : w.drop wLen with
        | nil =>
            have hle : w.length ≤ wLen := List.drop_eq_nil_iff.mp hrem
            simp [wordToVal, valNot, valTrue, hle]
        | cons _ _ =>
            have hgt : ¬ w.length ≤ wLen := fun hle => by
              rw [List.drop_eq_nil_of_le hle] at hrem; cases hrem
            simp [wordToVal, valNot, boolToVal, hgt]
      rw [hdrop, valAnd_bool, valAnd_bool]
      simp only [boolToVal_eq_valTrue, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hweq, hlen⟩
        refine ⟨SanthanamMA1LowerBound.wordToNat w, ?_, ?_⟩
        · exact Nat.lt_of_lt_of_le (SanthanamMA1LowerBound.wordToNat_lt w)
            (Nat.pow_le_pow_right (by decide) hlen)
        · rw [natToVal, ← hweq]
      · rintro ⟨k, hk, heq⟩
        have hw_eq : w = natBits k := wordToVal_inj heq
        subst hw_eq
        refine ⟨by rw [wordToNat_natBits], ?_⟩
        rw [natBits_length]
        exact SanthanamMA1LowerBound.bitLen_le_of_lt_pow hk

/-- `valIsCanonNat wLenU n` always returns a `boolToVal`. -/
theorem valIsCanonNat_eq_bool (wLenU n : Val) :
    ∃ b : Bool, valIsCanonNat wLenU n = boolToVal b := by
  dsimp only [valIsCanonNat]
  obtain ⟨b1, h1⟩ := valIsWordVal_eq_bool n
  rw [h1]
  cases b1 with
  | false => exact ⟨false, rfl⟩
  | true =>
      obtain ⟨w, rfl⟩ := (valIsWordVal_iff n).mp h1
      rw [valWordToNat_word, natToVal, valWordEq_word]
      have hnt : ∃ b3 : Bool, valNot (valDropBy wLenU (wordToVal w)) = boolToVal b3 := by
        cases valDropBy wLenU (wordToVal w) with
        | nil => exact ⟨true, rfl⟩
        | cons _ _ => exact ⟨false, rfl⟩
      obtain ⟨b3, h3⟩ := hnt
      rw [h3, valAnd_bool, valAnd_bool]
      exact ⟨_, rfl⟩

/-- Encoding size bound for `wordToVal w`. -/
theorem encSize_word_le (w : List Bool) : encSize (wordToVal w) ≤ 4 * w.length + 1 := by
  induction w with
  | nil => simp [wordToVal, encSize]
  | cons b bs ih =>
      have hb : encSize (boolToVal b) ≤ 3 := by cases b <;> simp [boolToVal, valTrue, encSize]
      simp only [wordToVal, encSize, List.length_cons]
      omega

/-- Encoding size bound for `natToVal k` when `k < 2 ^ wLen`. -/
theorem encSize_natToVal_lt_pow (k wLen : Nat) (hk : k < 2 ^ wLen) :
    encSize (natToVal k) ≤ 4 * wLen + 1 := by
  have hbl := SanthanamMA1LowerBound.bitLen_le_of_lt_pow hk
  have hsz := encSize_word_le (natBits k)
  rw [natBits_length] at hsz
  rw [natToVal]; omega

/-- Validate that `xs` is a list of canonical `natToVal` elements `< 2 ^ wLen`. -/
def valIsNatVec (wLenU xs : Val) : Val :=
  valAll (fun a => valIsCanonNat (valSnd a) (valFst a)) xs wLenU

/-- `valIsNatVec` is `ValPolyComp`. -/
theorem vp_valIsNatVec {wLenU xs : Val → Val}
    (hw : ValPolyComp wLenU) (hxs : ValPolyComp xs) :
    ValPolyComp (fun a => valIsNatVec (wLenU a) (xs a)) :=
  vp_valAll (vp_valIsCanonNat vp_snd vp_fst) hxs hw

/-- Characterization of `valIsNatVec (unaryVal wLen) xs = valTrue`. -/
theorem valIsNatVec_iff (wLen : Nat) (xs : Val) :
    valIsNatVec (unaryVal wLen) xs = valTrue ↔
      ∃ ns : List Nat, (∀ x ∈ ns, x < 2 ^ wLen) ∧ xs = listToVal natToVal ns := by
  have hgen : ∀ (v : Val) (acc : Bool),
      valFoldAux (fun a => valAnd (.cons (valFst (valSnd a))
        (valIsCanonNat (valSnd (valSnd a)) (valFst a)))) v (boolToVal acc) (unaryVal wLen) = valTrue ↔
      acc = true ∧ ∃ ns : List Nat, (∀ x ∈ ns, x < 2 ^ wLen) ∧ v = listToVal natToVal ns := by
    intro v; induction v with
    | nil =>
        intro acc; cases acc <;> simp [valFoldAux, boolToVal, valTrue]
        exact ⟨[], (fun _ h => nomatch h), rfl⟩
    | cons h t _ iht =>
        intro acc
        obtain ⟨bh, hbh⟩ := valIsCanonNat_eq_bool (unaryVal wLen) h
        change valFoldAux _ t (valAnd (.cons (boolToVal acc) (valIsCanonNat (unaryVal wLen) h)))
          (unaryVal wLen) = valTrue ↔ _
        rw [hbh, valAnd_bool, iht (acc && bh)]
        constructor
        · rintro ⟨hand, ns, hns, rfl⟩
          simp only [Bool.and_eq_true] at hand
          obtain ⟨k, hk, hk_eq⟩ := (valIsCanonNat_iff wLen h).mp (hbh.trans (congrArg boolToVal hand.2))
          exact ⟨hand.1, k :: ns, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'; exacts [hk, hns x hx'],
            by simp only [listToVal, hk_eq]⟩
        · rintro ⟨rfl, ns, hns, heq⟩
          cases ns with
          | nil => cases heq
          | cons k ks =>
              simp only [listToVal] at heq
              injection heq with hk1 hk2
              have ht := (valIsCanonNat_iff wLen (natToVal k)).mpr ⟨k, hns k List.mem_cons_self, rfl⟩
              rw [← hk1, hbh] at ht
              have hbt : bh = true := by cases bh <;> simp [boolToVal, valTrue] at ht ⊢
              exact ⟨by simp [hbt], ks, fun x hx => hns x (List.mem_cons_of_mem _ hx), hk2⟩
  simpa [valIsNatVec, valAll, valTrue, valFst_cons, valSnd_cons] using hgen xs true

/-- `valIsNatVec wLenU xs` always returns a `boolToVal`. -/
theorem valIsNatVec_eq_bool (wLenU xs : Val) :
    ∃ b : Bool, valIsNatVec wLenU xs = boolToVal b := by
  have hgen : ∀ (v : Val) (acc : Bool), ∃ b : Bool,
      valFoldAux (fun a => valAnd (.cons (valFst (valSnd a))
        (valIsCanonNat (valSnd (valSnd a)) (valFst a)))) v (boolToVal acc) wLenU = boolToVal b := by
    intro v; induction v with
    | nil => intro acc; exact ⟨acc, rfl⟩
    | cons h t _ iht =>
        intro acc
        obtain ⟨bh, hbh⟩ := valIsCanonNat_eq_bool wLenU h
        change ∃ b, valFoldAux _ t (valAnd (.cons (boolToVal acc) (valIsCanonNat wLenU h))) wLenU =
          boolToVal b
        rw [hbh, valAnd_bool]
        exact iht (acc && bh)
  exact hgen xs true

/-- Encoding size bound for `listToVal natToVal ns` under `< 2 ^ wLen`. -/
theorem encSize_listToVal_natToVal_le (ns : List Nat) (wLen : Nat)
    (h : ∀ x ∈ ns, x < 2 ^ wLen) :
    encSize (listToVal natToVal ns) ≤ (4 * wLen + 2) * ns.length + 1 := by
  induction ns with
  | nil => simp [listToVal, encSize]
  | cons x xs ih =>
      have hx := encSize_natToVal_lt_pow x wLen (h x List.mem_cons_self)
      have hxs := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      simp only [listToVal, encSize, List.length_cons]
      nlinarith

private def valNatListEqStep (a : Val) : Val :=
  let b1 := valFst a
  let ac := valFst (valSnd a)
  let ok := valFst ac
  let vr := valSnd ac
  match vr with
  | .nil => .cons .nil .nil
  | .cons h2 t2 => .cons (valAnd (.cons ok (valNatEq (.cons b1 h2)))) t2

private theorem vp_valNatListEqStep : ValPolyComp valNatListEqStep :=
  valPolyComp_congr (fun a => by
    dsimp only [valNatListEqStep]
    cases valSnd (valFst (valSnd a)) <;> rfl)
    (vp_ite (vp_sndOf vp_p2)
      (vp_pair (vp_map2 vp_valAnd (vp_fstOf vp_p2) (vp_map2 vp_valNatEq vp_fst (vp_fstOf (vp_sndOf vp_p2))))
        (vp_sndOf (vp_sndOf vp_p2)))
      (vp_const (.cons .nil .nil)))

/-- Test equality of two `listToVal natToVal` lists. -/
def valNatListEq (xs ys : Val) : Val :=
  let st := valFoldAux valNatListEqStep xs (.cons valTrue ys) .nil
  valAnd (.cons (valFst st) (valNot (valSnd st)))

/-- `valNatListEq` is `ValPolyComp`. -/
theorem vp_valNatListEq {xs ys : Val → Val}
    (hx : ValPolyComp xs) (hy : ValPolyComp ys) :
    ValPolyComp (fun a => valNatListEq (xs a) (ys a)) := by
  have hfold : ValPolyComp (fun a => valFoldAux valNatListEqStep (xs a) (.cons valTrue (ys a)) .nil) :=
    vp_fold_add vp_valNatListEqStep 16 1 (fun h ac ct => by
      dsimp only [valNatListEqStep, valFst_cons, valSnd_cons]
      have hc := encSize_pos ct; have hh := encSize_pos h
      have h16 : 16 ≤ 16 * (encSize h + encSize ct) ^ 1 := by
        rw [Nat.pow_one]; exact Nat.le_mul_of_pos_right 16 (by omega)
      cases hvr : valSnd ac with
      | nil =>
          simp only [hvr]
          have hac := encSize_pos ac
          have h3 : encSize (Val.cons .nil .nil) = 3 := rfl
          omega
      | cons h2 t2 =>
          simp only [hvr]
          have hac : encSize t2 + 2 ≤ encSize ac := by
            cases ac with
            | nil => simp [valSnd] at hvr
            | cons u v =>
                simp only [valSnd_cons] at hvr; rw [hvr]
                have := encSize_pos u; have := encSize_pos h2
                simp only [encSize]; omega
          have hand : ∀ p, encSize (valAnd p) ≤ 3 := fun p => by
            dsimp only [valAnd]
            cases valFst p <;> cases valSnd p <;> simp [valTrue, boolToVal, encSize]
          have h3 := hand (.cons (valFst ac) (valNatEq (.cons h h2)))
          simp only [encSize]; omega)
      hx (vp_pair (vp_const valTrue) hy) (vp_const .nil)
  exact vp_comp vp_valAnd (vp_pair (vp_fstOf hfold) (vp_comp vp_valNot (vp_sndOf hfold)))

/-- `valNatListEq` computes `decide (xs = ys)` on `listToVal natToVal`. -/
theorem valNatListEq_list (xs ys : List Nat) :
    valNatListEq (listToVal natToVal xs) (listToVal natToVal ys) = boolToVal (decide (xs = ys)) := by
  have hgen : ∀ (us vs : List Nat) (ok : Bool),
      let st := valFoldAux valNatListEqStep (listToVal natToVal us)
        (.cons (boolToVal ok) (listToVal natToVal vs)) .nil
      valAnd (.cons (valFst st) (valNot (valSnd st))) = boolToVal (ok && decide (us = vs)) := by
    intro us; induction us with
    | nil =>
        intro vs ok; cases vs with
        | nil =>
            change valAnd (.cons (boolToVal ok) (valNot .nil)) = _
            have hn : valNot .nil = boolToVal true := rfl
            rw [hn, valAnd_bool]; simp
        | cons v vs =>
            change valAnd (.cons (boolToVal ok) (valNot (.cons (natToVal v) (listToVal natToVal vs)))) = _
            have hn : valNot (.cons (natToVal v) (listToVal natToVal vs)) = boolToVal false := rfl
            rw [hn, valAnd_bool]; simp
    | cons u us ih =>
        intro vs ok; cases vs with
        | nil =>
            have h0 := ih [] false
            simp only [boolToVal, Bool.false_and, listToVal] at h0
            have hst : valFoldAux valNatListEqStep (listToVal natToVal (u :: us))
                (.cons (boolToVal ok) (listToVal natToVal [])) .nil =
                valFoldAux valNatListEqStep (listToVal natToVal us) (.cons .nil .nil) .nil := rfl
            dsimp only; rw [hst, h0]; cases ok <;> simp [boolToVal]
        | cons v vs =>
            let ok' := valAnd (.cons (boolToVal ok) (valNatEq (.cons (natToVal u) (natToVal v))))
            have hst : valFoldAux valNatListEqStep (listToVal natToVal (u :: us))
                (.cons (boolToVal ok) (listToVal natToVal (v :: vs))) .nil =
                valFoldAux valNatListEqStep (listToVal natToVal us)
                  (.cons ok' (listToVal natToVal vs)) .nil := rfl
            dsimp only; rw [hst]
            have hok : ok' = boolToVal (ok && decide (u = v)) := by
              dsimp only [ok']; rw [valNatEq_nat, valAnd_bool]
            rw [hok, ih vs (ok && decide (u = v))]
            congr 1; by_cases huv : u = v <;> by_cases hus : us = vs <;> cases ok <;> simp [huv, hus]
  simpa only [valNatListEq, valFst, valSnd, valTrue, Bool.true_and] using hgen xs ys true

private def valMaxSpine (p q : Val) : Val :=
  match valDropBy p q with
  | .nil => p
  | .cons _ _ => q

private theorem vp_valMaxSpine {p q : Val → Val} (hp : ValPolyComp p) (hq : ValPolyComp q) :
    ValPolyComp (fun a => valMaxSpine (p a) (q a)) :=
  vp_ite (vp_map2 vp_valDropBy hp hq) hq hp

private theorem valMaxSpine_len (p q : Val) :
    valSpineLen (valMaxSpine p q) = max (valSpineLen p) (valSpineLen q) := by
  dsimp only [valMaxSpine]
  cases h : valDropBy p q with
  | nil =>
      have hle := (valDropBy_eq_nil_iff p q).mp h
      dsimp only; omega
  | cons _ _ =>
      have hgt : ¬ valSpineLen q ≤ valSpineLen p := fun hle => by
        rw [(valDropBy_eq_nil_iff p q).mpr hle] at h; cases h
      dsimp only; omega

private def valGFPolyXorStep (a : Val) : Val :=
  let ac := valFst (valSnd a)
  let m := valSnd (valSnd a)
  let pt := valFst ac
  let qt := valFst (valSnd ac)
  let rev := valSnd (valSnd ac)
  let c := valF2Mod (.cons (valNatXor (.cons (valFst pt) (valFst qt))) m)
  .cons (valSnd pt) (.cons (valSnd qt) (.cons c rev))

private theorem vp_valGFPolyXorStep : ValPolyComp valGFPolyXorStep :=
  vp_pair (vp_sndOf (vp_fstOf vp_p2))
    (vp_pair (vp_sndOf (vp_fstOf (vp_sndOf vp_p2)))
      (vp_pair (vp_map2 vp_valF2Mod
          (vp_map2 vp_valNatXor (vp_fstOf (vp_fstOf vp_p2)) (vp_fstOf (vp_fstOf (vp_sndOf vp_p2)))) vp_t2)
        (vp_sndOf (vp_sndOf vp_p2))))

/-- Field polynomial XOR (`gfPolyXor`) in `Val`. -/
def valGFPolyXor (m p q : Val) : Val :=
  valRev (valSnd (valSnd (valFoldAux valGFPolyXorStep (valMaxSpine p q) (.cons p (.cons q .nil)) m)))

/-- `valGFPolyXor` is `ValPolyComp`. -/
theorem vp_valGFPolyXor {m p q : Val → Val}
    (hm : ValPolyComp m) (hp : ValPolyComp p) (hq : ValPolyComp q) :
    ValPolyComp (fun a => valGFPolyXor (m a) (p a) (q a)) := by
  have hfold : ValPolyComp (fun a => valFoldAux valGFPolyXorStep (valMaxSpine (p a) (q a))
      (.cons (p a) (.cons (q a) .nil)) (m a)) :=
    vp_fold_add vp_valGFPolyXorStep 6 1 (fun h ac ct => by
      dsimp only [valGFPolyXorStep, valFst_cons, valSnd_cons]
      have hmod := valF2Mod_bits_and_len (valNatXor (.cons (valFst (valFst ac)) (valFst (valFst (valSnd ac))))) ct
      have hcsz := encSize_of_valIsBits hmod.1
      have hsp := valSpineLen_le_encSize ct
      have hps : encSize (valSnd (valFst ac)) ≤ encSize (valFst ac) := by
        cases valFst ac with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
      have hqs : encSize (valSnd (valFst (valSnd ac))) ≤ encSize (valFst (valSnd ac)) := by
        cases valFst (valSnd ac) with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
      have hfa : encSize (valFst ac) + encSize (valFst (valSnd ac)) + encSize (valSnd (valSnd ac)) ≤
          encSize ac + 2 := by
        cases ac with
        | nil => simp [valFst, valSnd, encSize]
        | cons u v => cases v with
            | nil => simp [valFst, valSnd, encSize]; omega
            | cons _ _ => simp [valFst, valSnd, encSize]; omega
      have hh := encSize_pos h; have hct := encSize_pos ct
      have hmul : 6 * encSize ct + 6 ≤ 6 * (encSize h + encSize ct) ^ 1 := by
        rw [Nat.pow_one]; nlinarith
      simp only [encSize] at hcsz hsp hps hqs hfa ⊢
      omega)
      (vp_valMaxSpine hp hq) (vp_pair hp (vp_pair hq (vp_const .nil))) hm
  exact vp_comp vp_valRev (vp_sndOf (vp_sndOf hfold))

/-- `valGFPolyXor` agrees with `gfPolyXor` on canonical field coefficient lists. -/
theorem valGFPolyXor_nat (e : Nat) (p q : List Nat)
    (hp : ∀ c ∈ p, c < 2 ^ SanthanamMA1LowerBound.serretDeg e)
    (hq : ∀ c ∈ q, c < 2 ^ SanthanamMA1LowerBound.serretDeg e) :
    valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
        (listToVal natToVal p) (listToVal natToVal q) =
      listToVal natToVal (SanthanamMA1LowerBound.gfPolyXor p q) := by
  have hgen : ∀ (cnt : Val) (pt qt rev : List Nat),
      (∀ c ∈ pt, c < 2 ^ SanthanamMA1LowerBound.serretDeg e) →
      (∀ c ∈ qt, c < 2 ^ SanthanamMA1LowerBound.serretDeg e) →
      max pt.length qt.length ≤ valSpineLen cnt →
      valSpineLen cnt = max pt.length qt.length →
      valRev (valSnd (valSnd (valFoldAux valGFPolyXorStep cnt
        (.cons (listToVal natToVal pt) (.cons (listToVal natToVal qt) (listToVal natToVal rev)))
        (natToVal (SanthanamMA1LowerBound.serretPoly e))))) =
      listToVal natToVal (rev.reverse ++ SanthanamMA1LowerBound.gfPolyXor pt qt) := by
    intro cnt; induction cnt with
    | nil =>
        intro pt qt rev _ _ _ hlen
        have hp0 : pt = [] := List.eq_nil_of_length_eq_zero (by simp [valSpineLen] at hlen; omega)
        have hq0 : qt = [] := List.eq_nil_of_length_eq_zero (by simp [valSpineLen] at hlen; omega)
        subst hp0; subst hq0
        simp [valFoldAux, valSnd, valRev_list, SanthanamMA1LowerBound.gfPolyXor]
    | cons _ t _ iht =>
        intro pt qt rev hpt hqt _ hlen
        have h0lt : 0 < 2 ^ SanthanamMA1LowerBound.serretDeg e := Nat.pow_pos (by decide)
        cases pt with
        | nil =>
            cases qt with
            | nil => simp [valSpineLen] at hlen
            | cons y ys =>
                have hy := hqt y List.mem_cons_self
                have hred : SanthanamMA1LowerBound.f2Mod (0 ^^^ y) (SanthanamMA1LowerBound.serretPoly e) = y := by
                  rw [Nat.zero_xor]; exact SanthanamMA1LowerBound.gfReduce_of_lt e y hy
                change valRev (valSnd (valSnd (valFoldAux valGFPolyXorStep t
                  (.cons .nil (.cons (listToVal natToVal ys)
                    (.cons (valF2Mod (.cons (valNatXor (.cons .nil (natToVal y)))
                      (natToVal (SanthanamMA1LowerBound.serretPoly e)))) (listToVal natToVal rev))))
                  (natToVal (SanthanamMA1LowerBound.serretPoly e))))) = _
                rw [← natToVal_zero, valNatXor_nat, valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e), hred]
                have hih := iht [] ys (y :: rev) (fun _ h => nomatch h)
                  (fun z hz => hqt z (List.mem_cons_of_mem _ hz))
                  (by simp only [valSpineLen, List.length_nil, List.length_cons] at hlen ⊢; omega)
                  (by simp only [valSpineLen, List.length_nil, List.length_cons] at hlen ⊢; omega)
                rw [natToVal_zero]
                dsimp only [listToVal] at hih ⊢
                rw [hih]
                simp [SanthanamMA1LowerBound.gfPolyXor]
        | cons x xs =>
            cases qt with
            | nil =>
                have hx := hpt x List.mem_cons_self
                have hred : SanthanamMA1LowerBound.f2Mod (x ^^^ 0) (SanthanamMA1LowerBound.serretPoly e) = x := by
                  rw [Nat.xor_zero]; exact SanthanamMA1LowerBound.gfReduce_of_lt e x hx
                change valRev (valSnd (valSnd (valFoldAux valGFPolyXorStep t
                  (.cons (listToVal natToVal xs) (.cons .nil
                    (.cons (valF2Mod (.cons (valNatXor (.cons (natToVal x) .nil))
                      (natToVal (SanthanamMA1LowerBound.serretPoly e)))) (listToVal natToVal rev))))
                  (natToVal (SanthanamMA1LowerBound.serretPoly e))))) = _
                rw [← natToVal_zero, valNatXor_nat, valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e), hred]
                have hih := iht xs [] (x :: rev)
                  (fun z hz => hpt z (List.mem_cons_of_mem _ hz)) (fun _ h => nomatch h)
                  (by simp only [valSpineLen, List.length_nil, List.length_cons] at hlen ⊢; omega)
                  (by simp only [valSpineLen, List.length_nil, List.length_cons] at hlen ⊢; omega)
                rw [natToVal_zero]
                dsimp only [listToVal] at hih ⊢
                rw [hih]
                have hgf_r : SanthanamMA1LowerBound.gfPolyXor xs [] = xs := by cases xs <;> rfl
                rw [hgf_r]
                simp [SanthanamMA1LowerBound.gfPolyXor]
            | cons y ys =>
                have hx := hpt x List.mem_cons_self
                have hy := hqt y List.mem_cons_self
                have hred : SanthanamMA1LowerBound.f2Mod (x ^^^ y) (SanthanamMA1LowerBound.serretPoly e) =
                    x ^^^ y := by
                  change SanthanamMA1LowerBound.gfReduce e (x ^^^ y) = x ^^^ y
                  exact SanthanamMA1LowerBound.gfReduce_of_lt e (x ^^^ y) (Nat.xor_lt_two_pow hx hy)
                change valRev (valSnd (valSnd (valFoldAux valGFPolyXorStep t
                  (.cons (listToVal natToVal xs) (.cons (listToVal natToVal ys)
                    (.cons (valF2Mod (.cons (valNatXor (.cons (natToVal x) (natToVal y)))
                      (natToVal (SanthanamMA1LowerBound.serretPoly e)))) (listToVal natToVal rev))))
                  (natToVal (SanthanamMA1LowerBound.serretPoly e))))) = _
                rw [valNatXor_nat, valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e), hred]
                have hih := iht xs ys ((x ^^^ y) :: rev)
                  (fun z hz => hpt z (List.mem_cons_of_mem _ hz))
                  (fun z hz => hqt z (List.mem_cons_of_mem _ hz))
                  (by simp only [valSpineLen, List.length_cons] at hlen ⊢; omega)
                  (by simp only [valSpineLen, List.length_cons] at hlen ⊢; omega)
                dsimp only [listToVal] at hih ⊢
                rw [hih]
                simp [SanthanamMA1LowerBound.gfPolyXor]
  have hsp : valSpineLen (valMaxSpine (listToVal natToVal p) (listToVal natToVal q)) =
      max p.length q.length := by
    rw [valMaxSpine_len, valSpineLen_listToVal, valSpineLen_listToVal]
  have h0 := hgen (valMaxSpine (listToVal natToVal p) (listToVal natToVal q)) p q [] hp hq
    (le_of_eq hsp.symm) hsp
  simpa only [valGFPolyXor, listToVal, List.reverse_nil, List.nil_append] using h0

private theorem valGFPolyXor_props (m p q : Val) :
    valSpineLen (valGFPolyXor m p q) = max (valSpineLen p) (valSpineLen q) ∧ True := by
  have hsp_rev : ∀ v : Val, valSpineLen (valRev v) = valSpineLen v := by
    have hg : ∀ u r : Val, valSpineLen (valRevAppend u r) = valSpineLen u + valSpineLen r := by
      intro u; induction u with
      | nil => intro r; change valSpineLen r = 0 + valSpineLen r; omega
      | cons h t _ ih =>
          intro r; change valSpineLen (valRevAppend t (.cons h r)) = (1 + valSpineLen t) + valSpineLen r
          rw [ih (.cons h r)]; change valSpineLen t + (1 + valSpineLen r) = _; omega
    intro v; dsimp only [valRev]; rw [hg v .nil]; change valSpineLen v + 0 = _; omega
  have hfold : ∀ cnt pt qt rev : Val,
      valSpineLen (valSnd (valSnd (valFoldAux valGFPolyXorStep cnt (.cons pt (.cons qt rev)) m))) =
        valSpineLen cnt + valSpineLen rev := by
    intro cnt; induction cnt with
    | nil => intro _ _ rev; simp [valFoldAux, valSnd, valSpineLen]
    | cons _ t _ iht =>
        intro pt qt rev
        have h1 := iht (valSnd pt) (valSnd qt)
          (.cons (valF2Mod (.cons (valNatXor (.cons (valFst pt) (valFst qt))) m)) rev)
        dsimp only [valFoldAux, valGFPolyXorStep, valFst_cons, valSnd_cons] at h1 ⊢
        rw [h1]
        simp only [valSpineLen]
        omega
  refine ⟨?_, trivial⟩
  dsimp only [valGFPolyXor]
  rw [hsp_rev, hfold, valMaxSpine_len]
  change max (valSpineLen p) (valSpineLen q) + 0 = _
  omega

private def valAllBitsLe (m v : Val) : Prop :=
  match v with
  | .nil => True
  | .cons h t => valIsBits h ∧ valSpineLen h ≤ valSpineLen m ∧ valAllBitsLe m t

private theorem encSize_of_valAllBitsLe {m v : Val} (h : valAllBitsLe m v) :
    encSize v ≤ (4 * valSpineLen m + 2) * valSpineLen v + 1 := by
  induction v with
  | nil => simp [encSize, valSpineLen]
  | cons a t _ ih =>
      have ha := encSize_of_valIsBits h.1
      have hsp := h.2.1
      have ht := ih h.2.2
      simp only [encSize, valSpineLen]
      nlinarith

private theorem valAllBitsLe_valRevAppend {m u r : Val}
    (hu : valAllBitsLe m u) (hr : valAllBitsLe m r) :
    valAllBitsLe m (valRevAppend u r) := by
  induction u generalizing r with
  | nil => exact hr
  | cons h t _ ih => exact ih hu.2.2 ⟨hu.1, hu.2.1, hr⟩

private theorem valAllBitsLe_valRev {m u : Val} (hu : valAllBitsLe m u) :
    valAllBitsLe m (valRev u) :=
  valAllBitsLe_valRevAppend hu trivial

private theorem valGFPolyXor_allBitsLe (m p q : Val) :
    valAllBitsLe m (valGFPolyXor m p q) := by
  have hgen : ∀ cnt pt qt rev : Val, valAllBitsLe m rev →
      valAllBitsLe m (valSnd (valSnd (valFoldAux valGFPolyXorStep cnt (.cons pt (.cons qt rev)) m))) := by
    intro cnt; induction cnt with
    | nil => intro _ _ rev hr; exact hr
    | cons _ t _ iht =>
        intro pt qt rev hr
        have hmod := valF2Mod_bits_and_len (valNatXor (.cons (valFst pt) (valFst qt))) m
        exact iht (valSnd pt) (valSnd qt) _ ⟨hmod.1, hmod.2, hr⟩
  exact valAllBitsLe_valRev (hgen (valMaxSpine p q) p q .nil trivial)

/-- Field polynomial scalar multiplication (`gfPolyScale`) in `Val`. -/
def valGFPolyScale (m s cs : Val) : Val :=
  valRev (valFoldAux (fun a =>
      .cons (valGFMulM (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a))) (valFst a))
        (valFst (valSnd a)))
    cs .nil (.cons m s))

/-- `valGFPolyScale` is `ValPolyComp`. -/
theorem vp_valGFPolyScale {m s cs : Val → Val}
    (hm : ValPolyComp m) (hs : ValPolyComp s) (hcs : ValPolyComp cs) :
    ValPolyComp (fun a => valGFPolyScale (m a) (s a) (cs a)) := by
  let step : Val → Val := fun a =>
    .cons (valGFMulM (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a))) (valFst a))
      (valFst (valSnd a))
  have hstep : ValPolyComp step :=
    vp_pair (vp_map3 vp_valGFMulM (vp_fstOf vp_t2) (vp_sndOf vp_t2) vp_fst) vp_p2
  have hfold : ValPolyComp (fun a => valFoldAux step (cs a) .nil (.cons (m a) (s a))) :=
    vp_fold_add hstep 5 1 (fun h ac ct => by
      dsimp only [step]
      have hmod := valF2Mod_bits_and_len (valF2Mul (.cons (valSnd ct) h)) (valFst ct)
      have hcsz := encSize_of_valIsBits hmod.1
      have hsp := valSpineLen_le_encSize (valFst ct)
      have hfc : encSize (valFst ct) ≤ encSize ct := by
        cases ct with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
      have hh := encSize_pos h; have hct := encSize_pos ct
      have hmul : 5 * encSize ct + 5 ≤ 5 * (encSize h + encSize ct) ^ 1 := by
        rw [Nat.pow_one]; nlinarith
      change encSize (.cons (valGFMulM (valFst ct) (valSnd ct) h) ac) ≤ _
      dsimp only [valGFMulM, encSize] at hcsz hsp hfc ⊢
      omega) hcs (vp_const .nil) (vp_pair hm hs)
  exact vp_comp vp_valRev hfold

/-- `valGFPolyScale` agrees with `gfPolyScale` on canonical coefficient lists. -/
theorem valGFPolyScale_nat (e s : Nat) (cs : List Nat) :
    valGFPolyScale (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal s)
        (listToVal natToVal cs) =
      listToVal natToVal (SanthanamMA1LowerBound.gfPolyScale e s cs) := by
  have hgen : ∀ (xs rev : List Nat),
      valRev (valFoldAux (fun a =>
          .cons (valGFMulM (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a))) (valFst a))
            (valFst (valSnd a)))
        (listToVal natToVal xs) (listToVal natToVal rev)
        (.cons (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal s))) =
      listToVal natToVal (rev.reverse ++ SanthanamMA1LowerBound.gfPolyScale e s xs) := by
    intro xs; induction xs with
    | nil => intro rev; simp [listToVal, valFoldAux, valRev_list, SanthanamMA1LowerBound.gfPolyScale]
    | cons c cs ih =>
        intro rev
        change valRev (valFoldAux _ (listToVal natToVal cs)
          (.cons (valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal s) (natToVal c))
            (listToVal natToVal rev))
          (.cons (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal s))) = _
        rw [valGFMulM_nat]
        have hih := ih (SanthanamMA1LowerBound.gfMul e s c :: rev)
        dsimp only [listToVal] at hih ⊢
        rw [hih]
        simp [SanthanamMA1LowerBound.gfPolyScale]
  simpa only [valGFPolyScale, listToVal, List.reverse_nil, List.nil_append] using hgen cs []

private theorem valGFPolyScale_props (m s cs : Val) :
    valSpineLen (valGFPolyScale m s cs) = valSpineLen cs ∧ valAllBitsLe m (valGFPolyScale m s cs) := by
  have hsp_rev : ∀ v : Val, valSpineLen (valRev v) = valSpineLen v := by
    have hg : ∀ u r : Val, valSpineLen (valRevAppend u r) = valSpineLen u + valSpineLen r := by
      intro u; induction u with
      | nil => intro r; change valSpineLen r = 0 + valSpineLen r; omega
      | cons h t _ ih =>
          intro r; change valSpineLen (valRevAppend t (.cons h r)) = (1 + valSpineLen t) + valSpineLen r
          rw [ih (.cons h r)]; change valSpineLen t + (1 + valSpineLen r) = _; omega
    intro v; dsimp only [valRev]; rw [hg v .nil]; change valSpineLen v + 0 = _; omega
  have hgen : ∀ u acc : Val, valAllBitsLe m acc →
      let out := valFoldAux (fun a =>
          .cons (valGFMulM (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a))) (valFst a))
            (valFst (valSnd a))) u acc (.cons m s)
      valSpineLen out = valSpineLen u + valSpineLen acc ∧ valAllBitsLe m out := by
    intro u; induction u with
    | nil => intro acc ha; exact ⟨by simp [valFoldAux, valSpineLen], ha⟩
    | cons h t _ iht =>
        intro acc ha
        have hmod := valF2Mod_bits_and_len (valF2Mul (.cons s h)) m
        have h1 := iht (.cons (valGFMulM m s h) acc) ⟨hmod.1, hmod.2, ha⟩
        dsimp only [valFoldAux, valFst_cons, valSnd_cons] at h1 ⊢
        rw [h1.1]
        exact ⟨by simp [valSpineLen]; omega, h1.2⟩
  have h0 := hgen cs .nil trivial
  dsimp only [valGFPolyScale]
  rw [hsp_rev]
  exact ⟨by simpa [valSpineLen] using h0.1, valAllBitsLe_valRev h0.2⟩

private def valGFPolyMulStep (a : Val) : Val :=
  let c := valFst a
  let acc := valFst (valSnd a)
  let ctx := valSnd (valSnd a)
  let m := valFst ctx
  let q := valSnd ctx
  match q with
  | .nil => .nil
  | .cons _ _ => valGFPolyXor m (valGFPolyScale m c q) (.cons .nil acc)

private theorem vp_valGFPolyMulStep : ValPolyComp valGFPolyMulStep :=
  valPolyComp_congr (fun a => by
    dsimp only [valGFPolyMulStep]
    cases valSnd (valSnd (valSnd a)) <;> rfl)
    (vp_ite (vp_sndOf vp_t2)
      (vp_valGFPolyXor (vp_fstOf vp_t2)
        (vp_valGFPolyScale (vp_fstOf vp_t2) vp_fst (vp_sndOf vp_t2))
        (vp_pair (vp_const .nil) vp_p2))
      (vp_const .nil))

/-- Field polynomial multiplication (`gfPolyMul`) in `Val`. -/
def valGFPolyMul (m p q : Val) : Val :=
  valFoldAux valGFPolyMulStep (valRev p) .nil (.cons m q)

/-- `valGFPolyMul` is `ValPolyComp`. -/
theorem vp_valGFPolyMul {m p q : Val → Val}
    (hm : ValPolyComp m) (hp : ValPolyComp p) (hq : ValPolyComp q) :
    ValPolyComp (fun a => valGFPolyMul (m a) (p a) (q a)) := by
  have hbd : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound valGFPolyMulStep x ac ct (cM * encSize (.cons x (.cons ac ct)) ^ kM) := by
    refine ⟨16, 2, by decide, fun x ac ct => ?_⟩
    set S := encSize (.cons x (.cons ac ct))
    have hSpos : 1 ≤ S := encSize_pos _
    have hgen : ∀ (ys acc : Val) (M : Nat), encSize acc ≤ M →
        (4 * valSpineLen (valFst ct) + 2) *
            (valSpineLen ys + max (valSpineLen acc) (valSpineLen (valSnd ct)) + 1) + 1 ≤ M →
        valAllBitsLe (valFst ct) acc →
        valFoldBound valGFPolyMulStep ys acc ct M := by
      intro ys; induction ys with
      | nil => intro acc M ha _ _; exact ha
      | cons ch t _ iht =>
          intro acc M ha hM hacc
          refine ⟨ha, ?_⟩
          cases hq : valSnd ct with
          | nil =>
              have hst : valGFPolyMulStep (.cons ch (.cons acc ct)) = .nil := by
                dsimp only [valGFPolyMulStep, valFst_cons, valSnd_cons]; rw [hq]
              rw [hst]
              have hm0 := Nat.mul_le_mul_left (4 * valSpineLen (valFst ct) + 2)
                (by simp only [valSpineLen]; omega :
                  valSpineLen t + max (valSpineLen (Val.nil)) (valSpineLen (valSnd ct)) + 1 ≤
                  valSpineLen (Val.cons ch t) + max (valSpineLen acc) (valSpineLen (valSnd ct)) + 1)
              exact iht .nil M (by simp only [encSize]; omega) (by omega) trivial
          | cons q0 q1 =>
              have hst : valGFPolyMulStep (.cons ch (.cons acc ct)) =
                  valGFPolyXor (valFst ct) (valGFPolyScale (valFst ct) ch (valSnd ct))
                    (.cons .nil acc) := by
                dsimp only [valGFPolyMulStep, valFst_cons, valSnd_cons]; rw [hq]
              rw [hst]
              set nxt := valGFPolyXor (valFst ct)
                (valGFPolyScale (valFst ct) ch (valSnd ct)) (.cons .nil acc)
              have hsp_x := (valGFPolyXor_props (valFst ct)
                (valGFPolyScale (valFst ct) ch (valSnd ct)) (.cons .nil acc)).1
              have hsp_s := (valGFPolyScale_props (valFst ct) ch (valSnd ct)).1
              have hbits_x := valGFPolyXor_allBitsLe (valFst ct)
                (valGFPolyScale (valFst ct) ch (valSnd ct)) (.cons .nil acc)
              have hsz_x : encSize nxt ≤ (4 * valSpineLen (valFst ct) + 2) * valSpineLen nxt + 1 :=
                encSize_of_valAllBitsLe hbits_x
              have hlen_bound : valSpineLen nxt = max (valSpineLen (valSnd ct)) (1 + valSpineLen acc) := by
                dsimp only [nxt]; rw [hsp_x, hsp_s]; simp only [valSpineLen]
              have hsz_next : encSize nxt ≤ M := by
                have hm := Nat.mul_le_mul_left (4 * valSpineLen (valFst ct) + 2)
                  (by simp only [valSpineLen]; omega :
                    valSpineLen nxt ≤
                    valSpineLen (Val.cons ch t) + max (valSpineLen acc) (valSpineLen (valSnd ct)) + 1)
                omega
              refine iht nxt M hsz_next ?_ hbits_x
              have hm2 := Nat.mul_le_mul_left (4 * valSpineLen (valFst ct) + 2)
                (by simp only [valSpineLen]; omega :
                  valSpineLen t + max (valSpineLen nxt) (valSpineLen (valSnd ct)) + 1 ≤
                  valSpineLen (Val.cons ch t) + max (valSpineLen acc) (valSpineLen (valSnd ct)) + 1)
              omega
    have hsp_ct1 : valSpineLen (valFst ct) ≤ S := by
      have := valSpineLen_le_encSize (valFst ct)
      have hfc : encSize (valFst ct) ≤ encSize ct := by
        cases ct with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
      dsimp only [S, encSize]; omega
    have hsp_ct2 : valSpineLen (valSnd ct) ≤ S := by
      have := valSpineLen_le_encSize (valSnd ct)
      have hsc : encSize (valSnd ct) ≤ encSize ct := by
        cases ct with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
      dsimp only [S, encSize]; omega
    have hsp_x := valSpineLen_le_encSize x
    have hsp_ac := valSpineLen_le_encSize ac
    have hac_le : encSize ac ≤ S := by dsimp only [S, encSize]; omega
    have h5S : 5 ≤ S := by
      have := encSize_pos x; have := encSize_pos ac; have := encSize_pos ct
      dsimp only [S, encSize]; omega
    have hac_sq : encSize ac ≤ 16 * S ^ 2 := by nlinarith
    have hbound1 : (4 * valSpineLen (valFst ct) + 2) *
        (valSpineLen x + max (valSpineLen ac) (valSpineLen (valSnd ct)) + 1) + 1 ≤
        16 * S ^ 2 := by
      have hA : 4 * valSpineLen (valFst ct) + 2 ≤ 4 * S + 2 := by omega
      have hB : valSpineLen x + max (valSpineLen ac) (valSpineLen (valSnd ct)) + 1 ≤ 3 * S := by
        dsimp only [S, encSize] at hsp_x hsp_ac hsp_ct2 ⊢; omega
      have hAB := Nat.mul_le_mul hA hB
      nlinarith
    cases hx : x with
    | nil => exact hac_sq
    | cons hd tl =>
        cases hq : valSnd ct with
        | nil =>
            refine ⟨hac_sq, ?_⟩
            have hst : valGFPolyMulStep (.cons hd (.cons ac ct)) = .nil := by
              dsimp only [valGFPolyMulStep, valFst_cons, valSnd_cons]; rw [hq]
            rw [hst]
            have hf' := hgen tl .nil (16 * S ^ 2) (by simp only [encSize]; nlinarith)
              (by
                have hm := Nat.mul_le_mul_left (4 * valSpineLen (valFst ct) + 2)
                  (by rw [hx]; simp only [valSpineLen]; omega :
                    valSpineLen tl + max (valSpineLen (Val.nil)) (valSpineLen (valSnd ct)) + 1 ≤
                    valSpineLen x + max (valSpineLen ac) (valSpineLen (valSnd ct)) + 1)
                omega)
              trivial
            exact hf'
        | cons q0 q1 =>
            refine ⟨hac_sq, ?_⟩
            have hst : valGFPolyMulStep (.cons hd (.cons ac ct)) =
                valGFPolyXor (valFst ct) (valGFPolyScale (valFst ct) hd (valSnd ct))
                  (.cons .nil ac) := by
              dsimp only [valGFPolyMulStep, valFst_cons, valSnd_cons]; rw [hq]
            rw [hst]
            set nxt0 := valGFPolyXor (valFst ct)
              (valGFPolyScale (valFst ct) hd (valSnd ct)) (.cons .nil ac)
            have hsp_x0 := (valGFPolyXor_props (valFst ct)
              (valGFPolyScale (valFst ct) hd (valSnd ct)) (.cons .nil ac)).1
            have hsp_s0 := (valGFPolyScale_props (valFst ct) hd (valSnd ct)).1
            have hbits_x0 := valGFPolyXor_allBitsLe (valFst ct)
              (valGFPolyScale (valFst ct) hd (valSnd ct)) (.cons .nil ac)
            have hsz_x0 : encSize nxt0 ≤ (4 * valSpineLen (valFst ct) + 2) * valSpineLen nxt0 + 1 :=
              encSize_of_valAllBitsLe hbits_x0
            have hx_len_le : valSpineLen nxt0 = max (valSpineLen (valSnd ct)) (1 + valSpineLen ac) := by
              dsimp only [nxt0]; rw [hsp_x0, hsp_s0]; simp only [valSpineLen]
            have hnext_sz : encSize nxt0 ≤ 16 * S ^ 2 := by
              have hm1 := Nat.mul_le_mul_left (4 * valSpineLen (valFst ct) + 2)
                (by rw [hx]; simp only [valSpineLen]; omega :
                  valSpineLen nxt0 ≤ valSpineLen x + max (valSpineLen ac) (valSpineLen (valSnd ct)) + 1)
              omega
            refine hgen tl nxt0 (16 * S ^ 2) hnext_sz ?_ hbits_x0
            have hm2 := Nat.mul_le_mul_left (4 * valSpineLen (valFst ct) + 2)
              (by rw [hx]; simp only [valSpineLen]; omega :
                valSpineLen tl + max (valSpineLen nxt0) (valSpineLen (valSnd ct)) + 1 ≤
                valSpineLen x + max (valSpineLen ac) (valSpineLen (valSnd ct)) + 1)
            omega
  exact vp_fold vp_valGFPolyMulStep hbd (vp_comp vp_valRev hp) (vp_const .nil) (vp_pair hm hq)

/-- `valGFPolyMul` agrees with `gfPolyMul` on canonical coefficient lists. -/
theorem valGFPolyMul_nat (e : Nat) (p q : List Nat)
    (hq : ∀ c ∈ q, c < 2 ^ SanthanamMA1LowerBound.serretDeg e) :
    valGFPolyMul (natToVal (SanthanamMA1LowerBound.serretPoly e))
        (listToVal natToVal p) (listToVal natToVal q) =
      listToVal natToVal (SanthanamMA1LowerBound.gfPolyMul e p q) := by
  have happ : ∀ (step : Val → Val) (xs ys : List Nat) (acc ctx : Val),
      valFoldAux step (listToVal natToVal (xs ++ ys)) acc ctx =
        valFoldAux step (listToVal natToVal ys) (valFoldAux step (listToVal natToVal xs) acc ctx) ctx := by
    intro step xs; induction xs with
    | nil => intro ys acc ctx; rfl
    | cons a as ih => intro ys acc ctx; exact ih ys _ ctx
  dsimp only [valGFPolyMul]
  rw [valRev_list]
  induction p with
  | nil => simp [listToVal, valFoldAux, SanthanamMA1LowerBound.gfPolyMul]
  | cons a as ih =>
      rw [List.reverse_cons, happ, ih]
      cases q with
      | nil =>
          simp only [SanthanamMA1LowerBound.gfPolyMul, listToVal, valFoldAux, valGFPolyMulStep,
            valFst_cons, valSnd_cons]
      | cons b bs =>
          have hsc : ∀ c ∈ SanthanamMA1LowerBound.gfPolyScale e a (b :: bs),
              c < 2 ^ SanthanamMA1LowerBound.serretDeg e := fun c hc => by
            simp only [SanthanamMA1LowerBound.gfPolyScale, List.mem_map] at hc
            obtain ⟨t, _, rfl⟩ := hc
            exact SanthanamMA1LowerBound.gfMul_lt e a t
          have hmul : ∀ c ∈ 0 :: SanthanamMA1LowerBound.gfPolyMul e as (b :: bs),
              c < 2 ^ SanthanamMA1LowerBound.serretDeg e := fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact Nat.pow_pos (by decide)
            · exact SanthanamMA1LowerBound.gfPolyMul_mem_lt e as (b :: bs) c hc'
          change valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
            (valGFPolyScale (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal a)
              (listToVal natToVal (b :: bs)))
            (.cons .nil (listToVal natToVal (SanthanamMA1LowerBound.gfPolyMul e as (b :: bs)))) = _
          rw [valGFPolyScale_nat, ← natToVal_zero]
          change valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
            (listToVal natToVal (SanthanamMA1LowerBound.gfPolyScale e a (b :: bs)))
            (listToVal natToVal (0 :: SanthanamMA1LowerBound.gfPolyMul e as (b :: bs))) = _
          rw [valGFPolyXor_nat e _ _ hsc hmul]
          rfl

private theorem valGFPolyMul_props (m p q : Val) :
    valSpineLen (valGFPolyMul m p q) ≤ valSpineLen p + valSpineLen q ∧
    valAllBitsLe m (valGFPolyMul m p q) := by
  have hsp_rev : ∀ v : Val, valSpineLen (valRev v) = valSpineLen v := by
    have hg : ∀ u r : Val, valSpineLen (valRevAppend u r) = valSpineLen u + valSpineLen r := by
      intro u; induction u with
      | nil => intro r; change valSpineLen r = 0 + valSpineLen r; omega
      | cons h t _ ih =>
          intro r; change valSpineLen (valRevAppend t (.cons h r)) = (1 + valSpineLen t) + valSpineLen r
          rw [ih (.cons h r)]; change valSpineLen t + (1 + valSpineLen r) = _; omega
    intro v; dsimp only [valRev]; rw [hg v .nil]; change valSpineLen v + 0 = _; omega
  have hgen : ∀ u acc : Val, valAllBitsLe m acc →
      ∀ k, valSpineLen acc ≤ k →
        let out := valFoldAux valGFPolyMulStep u acc (.cons m q)
        valSpineLen out ≤ valSpineLen u + max k (valSpineLen q) ∧ valAllBitsLe m out := by
    intro u; induction u with
    | nil =>
        intro acc ha k hk
        simp only [valFoldAux, valSpineLen]
        exact ⟨by omega, ha⟩
    | cons ch t _ iht =>
        intro acc ha k hk
        cases hq : q with
        | nil =>
            subst hq
            have hst : valFoldAux valGFPolyMulStep (.cons ch t) acc (.cons m .nil) =
                valFoldAux valGFPolyMulStep t .nil (.cons m .nil) := rfl
            rw [hst]
            have h1 := iht .nil trivial 0 (Nat.zero_le _)
            simp only [valSpineLen] at h1 ⊢
            exact ⟨by omega, h1.2⟩
        | cons q0 q1 =>
            subst hq
            have hst : valGFPolyMulStep (.cons ch (.cons acc (.cons m (.cons q0 q1)))) =
                valGFPolyXor m (valGFPolyScale m ch (.cons q0 q1)) (.cons .nil acc) := rfl
            dsimp only [valFoldAux]
            rw [hst]
            have hsp_x := (valGFPolyXor_props m (valGFPolyScale m ch (.cons q0 q1)) (.cons .nil acc)).1
            have hsp_s := (valGFPolyScale_props m ch (.cons q0 q1)).1
            have hbits := valGFPolyXor_allBitsLe m (valGFPolyScale m ch (.cons q0 q1)) (.cons .nil acc)
            have hk1 : valSpineLen (valGFPolyXor m (valGFPolyScale m ch (.cons q0 q1)) (.cons .nil acc)) ≤
                max (k + 1) (valSpineLen (.cons q0 q1)) := by
              rw [hsp_x, hsp_s]; simp only [valSpineLen]; omega
            have h1 := iht _ hbits (max (k + 1) (valSpineLen (.cons q0 q1))) hk1
            simp only [valSpineLen] at h1 ⊢
            exact ⟨by omega, h1.2⟩
  dsimp only [valGFPolyMul]
  have h0 := hgen (valRev p) .nil trivial 0 (Nat.zero_le _)
  rw [hsp_rev] at h0
  simpa only [Nat.zero_max] using h0

private def arithPolyLeaf (a : Val) : Val :=
  let idx := valFst a
  let ctx := valSnd a
  let m := valFst ctx
  let xs := valFst (valSnd ctx)
  let v := valSnd (valSnd ctx)
  match valNatEq (.cons idx v) with
  | .nil => .cons (valF2Mod (.cons (valListGetDN xs idx .nil) m)) .nil
  | .cons _ _ => .cons .nil (.cons (valF2Mod (.cons (natToVal 1) m)) .nil)

private theorem vp_arithPolyLeaf : ValPolyComp arithPolyLeaf :=
  valPolyComp_congr (fun _ => rfl)
    (vp_ite (vp_map2 vp_valNatEq vp_fst (vp_sndOf (vp_sndOf vp_snd)))
      (vp_pair (vp_const .nil)
        (vp_pair (vp_map2 vp_valF2Mod (vp_const (natToVal 1)) (vp_fstOf vp_snd)) (vp_const .nil)))
      (vp_pair (vp_map2 vp_valF2Mod
          (vp_map3 vp_valListGetDN (vp_fstOf (vp_sndOf vp_snd)) vp_fst (vp_const .nil))
          (vp_fstOf vp_snd))
        (vp_const .nil)))

private def arithPolyBranch (a : Val) : Val :=
  let tag := valFst a
  let resL := valFst (valSnd a)
  let resR := valFst (valSnd (valSnd a))
  let ctx := valSnd (valSnd (valSnd a))
  let m := valFst ctx
  match tag with
  | .nil => valGFPolyXor m (.cons (valF2Mod (.cons (natToVal 1) m)) .nil) resR
  | .cons _ _ => valGFPolyMul m resL resR

private theorem vp_arithPolyBranch : ValPolyComp arithPolyBranch :=
  valPolyComp_congr (fun _ => rfl)
    (vp_ite vp_fst
      (vp_valGFPolyMul (vp_fstOf (vp_sndOf (vp_sndOf vp_snd))) vp_p2 vp_p3)
      (vp_valGFPolyXor (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))
        (vp_pair (vp_map2 vp_valF2Mod (vp_const (natToVal 1)) (vp_fstOf (vp_sndOf (vp_sndOf vp_snd))))
          (vp_const .nil))
        vp_p3))

/-- Polynomial arithmetization `SanthanamMA1LowerBound.arithPoly e f (listToFinFun xs) v` in `Val`. -/
def valArithPoly (m xs f v : Val) : Val :=
  valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch f (.cons m (.cons xs v))

private theorem valArithPoly_nodes (t ctx : Val) :
    let res := valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch t ctx
    valSpineLen res ≤ 2 * encSize t ∧ valAllBitsLe (valFst ctx) res := by
  match t with
  | .nil => simp [valTreeRec, valSpineLen, encSize, valAllBitsLe]
  | .cons .nil p =>
      have hp := encSize_pos p
      dsimp only [valTreeRec, arithPolyLeaf, valFst_cons, valSnd_cons]
      cases valNatEq (.cons p (valSnd (valSnd ctx))) with
      | nil =>
          have hm := valF2Mod_bits_and_len (valListGetDN (valFst (valSnd ctx)) p .nil) (valFst ctx)
          exact ⟨by simp [valSpineLen, encSize]; omega, ⟨hm.1, hm.2, trivial⟩⟩
      | cons _ _ =>
          have hm := valF2Mod_bits_and_len (natToVal 1) (valFst ctx)
          exact ⟨by simp [valSpineLen, encSize]; omega, ⟨trivial, by simp [valSpineLen], hm.1, hm.2, trivial⟩⟩
  | .cons (.cons tag l) r =>
      have ihl := valArithPoly_nodes l ctx
      have ihr := valArithPoly_nodes r ctx
      dsimp only [valTreeRec, arithPolyBranch, valFst_cons, valSnd_cons]
      cases tag with
      | nil =>
          have hx := valGFPolyXor_props (valFst ctx)
            (.cons (valF2Mod (.cons (natToVal 1) (valFst ctx))) .nil)
            (valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch r ctx)
          have hbx := valGFPolyXor_allBitsLe (valFst ctx)
            (.cons (valF2Mod (.cons (natToVal 1) (valFst ctx))) .nil)
            (valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch r ctx)
          have h1 : valSpineLen (.cons (valF2Mod (.cons (natToVal 1) (valFst ctx))) .nil) = 1 := rfl
          have hpos := encSize_pos l
          refine ⟨?_, hbx⟩
          rw [hx.1, h1]
          simp only [encSize]
          omega
      | cons _ _ =>
          have hm := valGFPolyMul_props (valFst ctx)
            (valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch l ctx)
            (valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch r ctx)
          refine ⟨?_, hm.2⟩
          simp only [encSize]
          omega

/-- `valArithPoly` computes `SanthanamMA1LowerBound.arithPoly e f (listToFinFun xs) v`. -/
theorem valArithPoly_formula (e : Nat) {n : Nat} (xs : List Nat) (f : FiniteSearch.Formula n)
    (v : Nat) :
    valArithPoly (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs)
        (formulaToVal f) (natToVal v) =
      listToVal natToVal (SanthanamMA1LowerBound.arithPoly e f (SanthanamMA1LowerBound.listToFinFun xs) v) := by
  have h1lt := SanthanamMA1LowerBound.one_lt_serretPow e
  have h1red : valF2Mod (.cons (natToVal 1) (natToVal (SanthanamMA1LowerBound.serretPoly e))) =
      natToVal 1 := by
    rw [valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e)]
    change natToVal (SanthanamMA1LowerBound.gfReduce e 1) = natToVal 1
    rw [SanthanamMA1LowerBound.gfReduce_of_lt e 1 h1lt]
  induction f with
  | falsum => rfl
  | var i =>
      dsimp only [valArithPoly, formulaToVal, valTreeRec, arithPolyLeaf, valFst_cons, valSnd_cons,
        SanthanamMA1LowerBound.arithPoly]
      rw [valNatEq_nat]
      by_cases heq : i.val = v
      · simp only [heq, decide_true, boolToVal, valTrue, h1red, ↓reduceIte, listToVal, natToVal_zero]
      · have hget : valListGetDN (listToVal natToVal xs) (natToVal i.val) .nil =
            natToVal (xs.getD i.val 0) := by
          rw [← natToVal_zero, valListGetDN_list]
        simp only [heq, decide_false, boolToVal, ↓reduceIte]
        rw [hget, valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e)]
        rfl
  | neg a ih =>
      dsimp only [valArithPoly, formulaToVal, valTreeRec, arithPolyBranch, valFst_cons, valSnd_cons,
        SanthanamMA1LowerBound.arithPoly]
      change valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
          (.cons (valF2Mod (.cons (natToVal 1) (natToVal (SanthanamMA1LowerBound.serretPoly e)))) .nil)
          (valArithPoly (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs)
            (formulaToVal a) (natToVal v)) = _
      rw [h1red, ih]
      exact valGFPolyXor_nat e [1] _ (fun _ hc => by
        rcases List.mem_singleton.mp hc with rfl; exact h1lt)
        (SanthanamMA1LowerBound.arithPoly_mem_lt e a _ v)
  | conj a b iha ihb =>
      dsimp only [valArithPoly, formulaToVal, valTreeRec, arithPolyBranch, valFst_cons, valSnd_cons,
        SanthanamMA1LowerBound.arithPoly]
      change valGFPolyMul (natToVal (SanthanamMA1LowerBound.serretPoly e))
          (valArithPoly (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs)
            (formulaToVal a) (natToVal v))
          (valArithPoly (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs)
            (formulaToVal b) (natToVal v)) = _
      rw [iha, ihb]
      exact valGFPolyMul_nat e _ _ (SanthanamMA1LowerBound.arithPoly_mem_lt e b _ v)

private theorem valArithPoly_treeBound (tv cv sub : Val) (hle : encSize sub ≤ encSize tv) :
    valTreeBound (fun _ => .nil) arithPolyLeaf arithPolyBranch sub cv (18 * encSize (.cons tv cv) ^ 2) := by
  set S := encSize (.cons tv cv)
  have hSpos : 1 ≤ S := encSize_pos _
  have hsp_m : valSpineLen (valFst cv) ≤ S := by
    have := valSpineLen_le_encSize (valFst cv)
    have hfc : encSize (valFst cv) ≤ encSize cv := by
      cases cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    dsimp only [S, encSize]; omega
  have hnode := valArithPoly_nodes sub cv
  have hsz := encSize_of_valAllBitsLe hnode.2
  have hsub_len : valSpineLen (valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch sub cv) ≤ 2 * S := by
    have := hnode.1; dsimp only [S, encSize] at hle ⊢; omega
  have hmul : (4 * valSpineLen (valFst cv) + 2) *
      valSpineLen (valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch sub cv) + 1 ≤ 18 * S ^ 2 := by
    have hm1 := Nat.mul_le_mul (by omega : 4 * valSpineLen (valFst cv) + 2 ≤ 6 * S) hsub_len
    have h1 : 1 ≤ S ^ 2 := by nlinarith
    nlinarith
  have htop : encSize (valTreeRec (fun _ => .nil) arithPolyLeaf arithPolyBranch sub cv) ≤ 18 * S ^ 2 :=
    le_trans hsz hmul
  match sub with
  | .nil => exact htop
  | .cons .nil _ => exact htop
  | .cons (.cons tag l) r =>
      have hpos_tag := encSize_pos tag
      exact ⟨htop,
        valArithPoly_treeBound tv cv l (by simp only [encSize] at hle ⊢; omega),
        valArithPoly_treeBound tv cv r (by simp only [encSize] at hle ⊢; omega)⟩

/-- `valArithPoly` is `ValPolyComp`. -/
theorem vp_valArithPoly {m xs f v : Val → Val}
    (hm : ValPolyComp m) (hxs : ValPolyComp xs) (hf : ValPolyComp f) (hv : ValPolyComp v) :
    ValPolyComp (fun a => valArithPoly (m a) (xs a) (f a) (v a)) := by
  have hbd : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ tv cv : Val,
      valTreeBound (fun _ => .nil) arithPolyLeaf arithPolyBranch tv cv
        (cM * encSize (.cons tv cv) ^ kM) :=
    ⟨18, 2, by decide, fun tv cv => valArithPoly_treeBound tv cv tv (Nat.le_refl _)⟩
  exact vp_tree (vp_const .nil) vp_arithPolyLeaf vp_arithPolyBranch hbd hf
    (vp_pair hm (vp_pair hxs hv))

end Helpers

/-! ## Section 3: Balanced QBF Evaluation Witness Tree Verifier -/

section QBFWitnessTree

private def evalQBFPredFrom (qs : List Bool) {n : Nat} (f : FiniteSearch.Formula n)
    (pref : List Bool) : Bool :=
  match qs with
  | [] => f.eval (fun j => pref.getD j.1 false)
  | q :: rest =>
      let bF := evalQBFPredFrom rest f (pref ++ [false])
      let bT := evalQBFPredFrom rest f (pref ++ [true])
      if q then bF || bT else bF && bT

private theorem evalQBFPredFrom_eq_evalQBFPred :
    ∀ (qs : List Bool) {k n : Nat} (hk : k + qs.length = n)
      (f : FiniteSearch.Formula n) (pref : List Bool),
      pref.length = k →
      evalQBFPredFrom qs f pref =
        SanthanamMA1LowerBound.evalQBFPred qs
          (fun α => f.eval (fun j => if hj : j.1 < k then pref.getD j.1 false
            else α ⟨j.1 - k, by omega⟩)) := by
  intro qs
  induction qs with
  | nil =>
      intro k n hk f pref hplen
      subst hk
      simp only [evalQBFPredFrom, SanthanamMA1LowerBound.evalQBFPred]
      congr 1; funext j
      have hj : j.1 < k := by
        have := j.isLt; simp only [List.length_nil, Nat.add_zero] at this; exact this
      simp [hj]
  | cons q rest ih =>
      intro k n hk f pref hplen
      have hk1 : (k + 1) + rest.length = n := by simp only [List.length_cons] at hk; omega
      have hb_fn : ∀ (b : Bool) (α : Fin rest.length → Bool) (j : Fin n),
          (if hj : j.1 < k + 1 then (pref ++ [b]).getD j.1 false else α ⟨j.1 - (k + 1), by omega⟩) =
          (if hj : j.1 < k then pref.getD j.1 false
            else FiniteSearch.extend b α ⟨j.1 - k, by omega⟩) := by
        intro b α j
        split_ifs with h1 h2
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hplen ▸ h2)]
        · have hje : j.1 = k := by omega
          simp only [List.getD_eq_getElem?_getD, hje, ← hplen,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          have h0 : j.1 - k = 0 := by omega
          have hf0 : (⟨j.1 - k, by omega⟩ : Fin (rest.length + 1)) = 0 := Fin.ext h0
          rfl
        · exfalso; omega
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : j.1 - k ≠ 0) with ⟨s, hs⟩
          have hs2 : s = j.1 - (k + 1) := by omega
          rw [show (⟨j.1 - k, by omega⟩ : Fin (rest.length + 1)) = Fin.succ ⟨s, by omega⟩ from Fin.ext hs]
          simp [FiniteSearch.extend, hs2]
      have hF := ih (k := k + 1) hk1 f (pref ++ [false]) (by simp [hplen])
      have hT := ih (k := k + 1) hk1 f (pref ++ [true]) (by simp [hplen])
      have hFc : evalQBFPredFrom rest f (pref ++ [false]) =
          SanthanamMA1LowerBound.evalQBFPred rest (fun α => f.eval (fun j =>
            if hj : j.1 < k then pref.getD j.1 false
            else FiniteSearch.extend false α ⟨j.1 - k, by omega⟩)) := by
        rw [hF]; exact SanthanamMA1LowerBound.evalQBFPred_congr fun α => congrArg f.eval (funext (hb_fn false α))
      have hTc : evalQBFPredFrom rest f (pref ++ [true]) =
          SanthanamMA1LowerBound.evalQBFPred rest (fun α => f.eval (fun j =>
            if hj : j.1 < k then pref.getD j.1 false
            else FiniteSearch.extend true α ⟨j.1 - k, by omega⟩)) := by
        rw [hT]; exact SanthanamMA1LowerBound.evalQBFPred_congr fun α => congrArg f.eval (funext (hb_fn true α))
      cases q <;> simp only [evalQBFPredFrom, SanthanamMA1LowerBound.evalQBFPred, hFc, hTc] <;>
        simp [↓reduceIte]

private theorem evalQBFPredFrom_nil (qs : List Bool) (f : FiniteSearch.Formula qs.length) :
    evalQBFPredFrom qs f [] = SelfReduciblePSPACE.evalQBF qs f := by
  rw [SanthanamMA1LowerBound.evalQBF_eq_evalQBFPred,
    evalQBFPredFrom_eq_evalQBFPred qs (by simp) f [] rfl]
  exact SanthanamMA1LowerBound.evalQBFPred_congr fun α => congrArg f.eval (funext fun j => by simp)

/-- Canonical balanced witness tree for `evalQBFPred qs f`. -/
def qbfWitnessTree (qsRest : List Bool) (revPref : List Bool) : Val :=
  match qsRest with
  | [] => .cons .nil (wordToVal revPref)
  | _ :: rest =>
      .cons (.cons (wordToVal revPref) (qbfWitnessTree rest (false :: revPref)))
        (qbfWitnessTree rest (true :: revPref))

/-- Encoding size bound on `qbfWitnessTree`. -/
theorem qbfWitnessTree_encSize_le :
    ∀ (qsRest revPref : List Bool),
      encSize (qbfWitnessTree qsRest revPref) ≤
        2 ^ (qsRest.length + 1) * (4 * (qsRest.length + revPref.length) + 8) := by
  have hsub : ∀ (qsRest revPref : List Bool),
      encSize (qbfWitnessTree qsRest revPref) ≤
        (2 ^ (qsRest.length + 1) - 1) * (4 * (qsRest.length + revPref.length) + 8) := by
    intro qsRest
    induction qsRest with
    | nil =>
        intro revPref
        dsimp only [qbfWitnessTree]
        have hsz := encSize_word_le revPref
        have hnil : encSize (Val.nil) = 1 := rfl
        simp only [List.length_nil, Nat.zero_add, Nat.pow_one, encSize]
        omega
    | cons q rest ih =>
        intro revPref
        have ht : qbfWitnessTree (q :: rest) revPref =
            .cons (.cons (wordToVal revPref) (qbfWitnessTree rest (false :: revPref)))
              (qbfWitnessTree rest (true :: revPref)) := rfl
        rw [ht]
        have hl := ih (false :: revPref)
        have hr := ih (true :: revPref)
        have hw := encSize_word_le revPref
        simp only [List.length_cons] at hl hr ⊢
        have hl' : encSize (qbfWitnessTree rest (false :: revPref)) ≤
            (2 ^ (rest.length + 1) - 1) * (4 * (rest.length + 1 + revPref.length) + 8) := by
          rwa [show rest.length + (revPref.length + 1) = rest.length + 1 + revPref.length from by omega] at hl
        have hr' : encSize (qbfWitnessTree rest (true :: revPref)) ≤
            (2 ^ (rest.length + 1) - 1) * (4 * (rest.length + 1 + revPref.length) + 8) := by
          rwa [show rest.length + (revPref.length + 1) = rest.length + 1 + revPref.length from by omega] at hr
        have h21 : 1 ≤ 2 ^ (rest.length + 1) := Nat.one_le_pow _ 2 (by decide)
        have hpow : 2 ^ (rest.length + 1 + 1) - 1 = 2 * (2 ^ (rest.length + 1) - 1) + 1 := by
          rw [Nat.pow_succ]; omega
        simp only [encSize]
        rw [hpow, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
  intro qsRest revPref
  exact le_trans (hsub qsRest revPref) (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))

private def valBoolListTo01 (xs : Val) : Val :=
  valRev (valFoldAux (fun a =>
      .cons (match valFst a with | .nil => .nil | .cons _ _ => natToVal 1) (valFst (valSnd a)))
    xs .nil .nil)

private theorem vp_valBoolListTo01 : ValPolyComp valBoolListTo01 := by
  let step : Val → Val := fun a =>
    .cons (match valFst a with | .nil => .nil | .cons _ _ => natToVal 1) (valFst (valSnd a))
  have hstep : ValPolyComp step :=
    vp_pair (vp_ite vp_fst (vp_const (natToVal 1)) (vp_const .nil)) vp_p2
  have hfold : ValPolyComp (fun xs => valFoldAux step xs .nil .nil) :=
    vp_fold_add hstep 6 0 (fun h ac ct => by
      simp only [Nat.pow_zero, Nat.mul_one]
      have h1 : natToVal 1 = .cons valTrue .nil := by
        rw [natToVal, natBits_pos (by decide)]; simp [natBits_zero, wordToVal, boolToVal]; rfl
      have hvt : encSize valTrue = 3 := rfl
      have hnil : encSize (Val.nil) = 1 := rfl
      have he : encSize (match h with | .nil => .nil | .cons _ _ => natToVal 1) ≤ 5 := by
        cases h <;> simp [h1, hvt, hnil, encSize]
      dsimp only [step, valFst_cons, valSnd_cons, encSize]; omega)
      vp_id (vp_const .nil) (vp_const .nil)
  have hres : ValPolyComp (fun xs => valRev (valFoldAux step xs .nil .nil)) := vp_comp vp_valRev hfold
  exact valPolyComp_congr (fun _ => rfl) hres

private theorem valBoolListTo01_word (w : List Bool) :
    valBoolListTo01 (wordToVal w) = listToVal natToVal (w.map fun b => if b then 1 else 0) := by
  have hgen : ∀ (xs : List Bool) (rev : List Nat),
      valRev (valFoldAux (fun a =>
          .cons (match valFst a with | .nil => .nil | .cons _ _ => natToVal 1) (valFst (valSnd a)))
        (wordToVal xs) (listToVal natToVal rev) .nil) =
      listToVal natToVal (rev.reverse ++ xs.map fun b => if b then 1 else 0) := by
    intro xs; induction xs with
    | nil => intro rev; simp [wordToVal, valFoldAux, valRev_list]
    | cons b bs ih =>
        intro rev
        have hstep : (match boolToVal b with | .nil => .nil | .cons _ _ => natToVal 1) =
            natToVal (if b then 1 else 0) := by
          cases b
          · exact natToVal_zero.symm
          · rfl
        change valRev (valFoldAux _ (wordToVal bs)
          (.cons (match boolToVal b with | .nil => .nil | .cons _ _ => natToVal 1)
            (listToVal natToVal rev)) .nil) = _
        rw [hstep]
        have hih := ih ((if b then 1 else 0) :: rev)
        dsimp only [listToVal] at hih ⊢
        rw [hih]
        simp
  simpa only [valBoolListTo01, listToVal, List.reverse_nil, List.nil_append] using hgen w []

private def qbfLeaf (a : Val) : Val :=
  let revPref := valFst a
  let ctx := valSnd a
  let qs := valFst ctx
  let f := valSnd ctx
  let okLen := valAnd (.cons (valIsWordVal revPref)
    (valNatEq (.cons (valListLen revPref) (valListLen qs))))
  match okLen with
  | .nil => .nil
  | .cons _ _ =>
      let b := valBool (valNatEq (.cons (valArithEval (natToVal 7)
        (valBoolListTo01 (valRev revPref)) f) (natToVal 1)))
      .cons revPref b

private theorem vp_qbfLeaf : ValPolyComp qbfLeaf := by
  have hbool01 : ValPolyComp (fun a => valBoolListTo01 (valRev (valFst a))) :=
    vp_comp vp_valBoolListTo01 (vp_comp vp_valRev vp_fst)
  have hLeaf : ValPolyComp (fun a =>
      match valAnd (.cons (valIsWordVal (valFst a))
        (valNatEq (.cons (valListLen (valFst a)) (valListLen (valFst (valSnd a)))))) with
      | .nil => .nil
      | .cons _ _ =>
          .cons (valFst a) (valBool (valNatEq (.cons (valArithEval (natToVal 7)
            (valBoolListTo01 (valRev (valFst a))) (valSnd (valSnd a))) (natToVal 1))))) :=
    vp_ite (vp_map2 vp_valAnd (vp_comp vp_valIsWordVal vp_fst)
        (vp_map2 vp_valNatEq (vp_comp vp_valListLen vp_fst) (vp_comp vp_valListLen (vp_fstOf vp_snd))))
      (vp_pair vp_fst
        (vp_comp vp_valBool (vp_map2 vp_valNatEq
          (vp_map3 vp_valArithEval (vp_const (natToVal 7)) hbool01 (vp_sndOf vp_snd))
          (vp_const (natToVal 1)))))
      (vp_const .nil)
  exact valPolyComp_congr (fun _ => rfl) hLeaf

private def qbfBranch (a : Val) : Val :=
  let vl := valFst (valSnd a)
  let vr := valFst (valSnd (valSnd a))
  let ctx := valSnd (valSnd (valSnd a))
  let qs := valFst ctx
  match vl, vr with
  | .cons rpL bL, .cons rpR bR =>
      let rp := valSnd rpL
      let okPrefix := valAnd (.cons rpL (valAnd (.cons (valNot (valFst rpL))
        (valAnd (.cons (valFst rpR)
          (valAnd (.cons (valWordEq (.cons rp (valSnd rpR)))
            (valIsWordBit (valFst rpR)))))))))
      let qHead := valDropBy rp qs
      match okPrefix, qHead with
      | .cons _ _, .cons qBit _ =>
          let b := match qBit with
            | .nil => valAnd (.cons bL bR)
            | .cons _ _ => valOr (.cons bL bR)
          .cons rp b
      | _, _ => .nil
  | _, _ => .nil

private theorem vp_qbfBranch : ValPolyComp qbfBranch := by
  have hvl := vp_fstOf vp_snd
  have hvr := vp_fstOf (vp_sndOf vp_snd)
  have hqs := vp_fstOf (vp_sndOf (vp_sndOf vp_snd))
  have hrpL := vp_fstOf hvl
  have hbL := vp_sndOf hvl
  have hrpR := vp_fstOf hvr
  have hbR := vp_sndOf hvr
  have hrp := vp_sndOf hrpL
  have hok := vp_map2 vp_valAnd hrpL
    (vp_map2 vp_valAnd (vp_comp vp_valNot (vp_fstOf hrpL))
      (vp_map2 vp_valAnd (vp_fstOf hrpR)
        (vp_map2 vp_valAnd (vp_comp vp_valWordEq (vp_pair hrp (vp_sndOf hrpR)))
          (vp_comp vp_valIsWordBit (vp_fstOf hrpR)))))
  have hqh := vp_map2 vp_valDropBy hrp hqs
  have hcomb := vp_ite (vp_fstOf hqh) (vp_map2 vp_valOr hbL hbR) (vp_map2 vp_valAnd hbL hbR)
  have hBr : ValPolyComp (fun a =>
      let vl := valFst (valSnd a)
      let vr := valFst (valSnd (valSnd a))
      let qs := valFst (valSnd (valSnd (valSnd a)))
      let rpL := valFst vl; let bL := valSnd vl
      let rpR := valFst vr; let bR := valSnd vr
      let rp := valSnd rpL
      let ok := valAnd (.cons rpL (valAnd (.cons (valNot (valFst rpL))
        (valAnd (.cons (valFst rpR)
          (valAnd (.cons (valWordEq (.cons rp (valSnd rpR)))
            (valIsWordBit (valFst rpR)))))))))
      let qh := valDropBy rp qs
      match vl with
      | .nil => .nil
      | .cons _ _ =>
          match vr with
          | .nil => .nil
          | .cons _ _ =>
              match ok with
              | .nil => .nil
              | .cons _ _ =>
                  match qh with
                  | .nil => .nil
                  | .cons _ _ =>
                      .cons rp (match valFst qh with
                        | .nil => valAnd (.cons bL bR)
                        | .cons _ _ => valOr (.cons bL bR))) :=
    vp_ite hvl (vp_ite hvr (vp_ite hok (vp_ite hqh (vp_pair hrp hcomb) (vp_const .nil))
      (vp_const .nil)) (vp_const .nil)) (vp_const .nil)
  refine valPolyComp_congr (fun a => ?_) hBr
  dsimp only [qbfBranch]
  cases valFst (valSnd a) with
  | nil => rfl
  | cons rpL bL =>
      cases valFst (valSnd (valSnd a)) with
      | nil => rfl
      | cons rpR bR =>
          dsimp only [valFst_cons, valSnd_cons]
          cases valAnd (.cons rpL (valAnd (.cons (valNot (valFst rpL)) (valAnd (.cons (valFst rpR)
              (valAnd (.cons (valWordEq (.cons (valSnd rpL) (valSnd rpR)))
                (valIsWordBit (valFst rpR))))))))) <;>
            cases valDropBy (valSnd rpL) (valFst (valSnd (valSnd (valSnd a)))) <;> rfl

private theorem qbfTreeRec_spec (qs : List Bool) (f : FiniteSearch.Formula qs.length) (t : Val) :
    let out := valTreeRec (fun _ => .nil) qbfLeaf qbfBranch t (.cons (wordToVal qs) (formulaToVal f))
    out = .nil ∨
    ∃ revPref : List Bool,
      revPref.length ≤ qs.length ∧
      out = .cons (wordToVal revPref)
        (boolToVal (evalQBFPredFrom (qs.drop revPref.length) f revPref.reverse)) := by
  have hserret : SanthanamMA1LowerBound.serretPoly 0 = 7 := by
    simp [SanthanamMA1LowerBound.serretPoly]
  match t with
  | .nil => exact Or.inl rfl
  | .cons .nil p =>
      dsimp only [valTreeRec, qbfLeaf, valFst_cons, valSnd_cons]
      obtain ⟨bw, hbw⟩ := valIsWordVal_eq_bool p
      cases bw with
      | false =>
          rw [hbw]; exact Or.inl rfl
      | true =>
          obtain ⟨w, rfl⟩ := (valIsWordVal_iff p).mp hbw
          rw [hbw, valListLen_word, valListLen_word, valNatEq_nat, valAnd_bool]
          by_cases hlen : w.length = qs.length
          · simp only [hlen, decide_true, Bool.true_and, boolToVal, valTrue]
            have harith : valBool (valNatEq (.cons (valArithEval (natToVal 7)
                (valBoolListTo01 (valRev (wordToVal w))) (formulaToVal f)) (natToVal 1))) =
                boolToVal (evalQBFPredFrom (qs.drop w.length) f w.reverse) := by
              rw [valRev_word, valBoolListTo01_word, ← hserret, valArithEval_formula 0, valNatEq_nat,
                valBool_boolToVal]
              rw [show qs.drop w.length = [] from List.drop_eq_nil_of_le (le_of_eq hlen.symm)]
              simp only [evalQBFPredFrom]
              have hbool := SanthanamMA1LowerBound.arithEval_bool 0 f
                (fun j : Fin qs.length => w.reverse.getD j.1 false)
              have hfin : SanthanamMA1LowerBound.listToFinFun
                  (w.reverse.map fun b => if b then 1 else 0) =
                  fun j : Fin qs.length => if w.reverse.getD j.1 false then 1 else 0 := by
                funext j
                simp only [SanthanamMA1LowerBound.listToFinFun, List.getD_eq_getElem?_getD,
                  List.getElem?_map]
                cases hge : w.reverse[j.1]? <;> simp
              rw [hfin, hbool]
              cases f.eval (fun j => w.reverse.getD j.1 false) <;> decide
            refine Or.inr ⟨w, le_of_eq hlen, ?_⟩
            rw [harith]
            cases evalQBFPredFrom (List.drop w.length qs) f w.reverse <;> rfl
          · simp only [hlen, decide_false, Bool.true_and, boolToVal]
            exact Or.inl trivial
  | .cons (.cons tag l) r =>
      have ihl := qbfTreeRec_spec qs f l
      have ihr := qbfTreeRec_spec qs f r
      dsimp only [valTreeRec, qbfBranch, valFst_cons, valSnd_cons]
      rcases ihl with hl | ⟨wL, hwL_le, hl_eq⟩
      · rw [hl]; exact Or.inl rfl
      · rcases ihr with hr | ⟨wR, hwR_le, hr_eq⟩
        · rw [hl_eq, hr]; exact Or.inl rfl
        · rw [hl_eq, hr_eq]
          dsimp only [valFst_cons, valSnd_cons]
          cases wL with
          | nil =>
              cases wR with
              | nil => simp [wordToVal, valAnd]; exact Or.inl rfl
              | cons bR tR => simp [wordToVal, valAnd]; exact Or.inl rfl
          | cons bL tL =>
              cases bL with
              | true =>
                  simp only [wordToVal, boolToVal, valNot]
                  cases wR with
                  | nil => simp [wordToVal, valAnd]; exact Or.inl rfl
                  | cons bR tR => cases bR <;> simp [wordToVal, boolToVal, valAnd] <;> exact Or.inl rfl
              | false =>
                  cases wR with
                  | nil => simp [wordToVal, boolToVal, valAnd]; exact Or.inl rfl
                  | cons bR tR =>
                      cases bR with
                      | false => simp [wordToVal, boolToVal, valAnd]; exact Or.inl rfl
                      | true =>
                          have h1 : valFst (wordToVal (false :: tL)) = .nil := rfl
                          have h2 : valSnd (wordToVal (false :: tL)) = wordToVal tL := rfl
                          have h3 : valFst (wordToVal (true :: tR)) = valTrue := rfl
                          have h4 : valSnd (wordToVal (true :: tR)) = wordToVal tR := rfl
                          have h5 : wordToVal (false :: tL) = .cons .nil (wordToVal tL) := rfl
                          rw [h1, h2, h3, h4, valWordEq_word]
                          have hn : valNot (Val.nil) = valTrue := rfl
                          have hb : valIsWordBit valTrue = valTrue := rfl
                          rw [hn, hb, h5]
                          have hhead : valAnd (.cons (.cons (Val.nil) (wordToVal tL))
                              (valAnd (.cons valTrue (valAnd (.cons valTrue
                                (valAnd (.cons (boolToVal (decide (tL = tR))) valTrue))))))) =
                              boolToVal (decide (tL = tR)) := by
                            change valAnd (.cons (.cons Val.nil (wordToVal tL))
                              (valAnd (.cons (boolToVal true) (valAnd (.cons (boolToVal true)
                                (valAnd (.cons (boolToVal (decide (tL = tR))) (boolToVal true)))))))) = _
                            rw [valAnd_bool, valAnd_bool, valAnd_bool]
                            have ha1 : ∀ (u v : Val) (b : Bool),
                                valAnd (.cons (.cons u v) (boolToVal b)) = boolToVal b :=
                              fun _ _ b => by cases b <;> rfl
                            rw [ha1]
                            simp only [Bool.true_and, Bool.and_true]
                          rw [hhead]
                          by_cases hteq : tL = tR
                          · subst hteq
                            simp only [decide_true, boolToVal, valTrue]
                            rw [valDropBy_word, valSpineLen_wordToVal]
                            have hlt_len : tL.length < qs.length := by
                              simp only [List.length_cons] at hwL_le; omega
                            cases hq : qs.drop tL.length with
                            | nil =>
                                exfalso
                                have := List.drop_eq_nil_iff.mp hq
                                omega
                            | cons qBit qTail =>
                                dsimp only [wordToVal, boolToVal]
                                refine Or.inr ⟨tL, Nat.le_of_lt hlt_len, ?_⟩
                                rw [hq]
                                have hf_rev : (false :: tL).reverse = tL.reverse ++ [false] :=
                                  List.reverse_cons
                                have ht_rev : (true :: tL).reverse = tL.reverse ++ [true] :=
                                  List.reverse_cons
                                have hL_drop : qs.drop (false :: tL).length = qTail := by
                                  simp only [List.length_cons, ← List.drop_drop, hq, List.drop_succ_cons,
                                    List.drop_zero]
                                have hR_drop : qs.drop (true :: tL).length = qTail := by
                                  simp only [List.length_cons, ← List.drop_drop, hq, List.drop_succ_cons,
                                    List.drop_zero]
                                rw [hf_rev, ht_rev, hL_drop, hR_drop]
                                cases qBit <;> dsimp only [wordToVal, boolToVal, evalQBFPredFrom] <;>
                                  cases evalQBFPredFrom qTail f (tL.reverse ++ [false]) <;>
                                  cases evalQBFPredFrom qTail f (tL.reverse ++ [true]) <;> rfl
                          · simp only [hteq, decide_false, boolToVal]
                            exact Or.inl trivial

private theorem qbfTreeRec_shape (cv sub0 : Val) :
    let out := valTreeRec (fun _ => .nil) qbfLeaf qbfBranch sub0 cv
    out = .nil ∨
    (∃ revPref : List Bool, revPref.length ≤ valSpineLen (valFst cv) ∧
      out = .cons (wordToVal revPref) (valSnd out) ∧ encSize (valSnd out) ≤ 3) := by
  match sub0 with
  | .nil => exact Or.inl rfl
  | .cons .nil p =>
      dsimp only [valTreeRec, qbfLeaf, valFst_cons, valSnd_cons]
      obtain ⟨bw, hbw⟩ := valIsWordVal_eq_bool p
      cases bw with
      | false => rw [hbw]; exact Or.inl rfl
      | true =>
          obtain ⟨w, rfl⟩ := (valIsWordVal_iff p).mp hbw
          rw [hbw, valListLen_word, valListLen_eq, valNatEq_nat, valAnd_bool]
          by_cases hlen : w.length = valSpineLen (valFst cv)
          · simp only [hlen, decide_true, Bool.true_and, boolToVal, valTrue]
            refine Or.inr ⟨w, le_of_eq hlen, rfl, ?_⟩
            dsimp only [valSnd_cons]
            cases valNatEq (.cons (valArithEval (natToVal 7) (valBoolListTo01 (valRev (wordToVal w)))
                (valSnd cv)) (natToVal 1)) <;> simp [valBool, boolToVal, valTrue, encSize]
          · simp only [hlen, decide_false, Bool.true_and, boolToVal]; exact Or.inl trivial
  | .cons (.cons tag l) r =>
      have ihl := qbfTreeRec_shape cv l
      dsimp only [valTreeRec, qbfBranch, valFst_cons, valSnd_cons]
      rcases ihl with hl | ⟨wL, hwL_le, hl_eq, _⟩
      · rw [hl]; exact Or.inl rfl
      · cases hr : valTreeRec (fun _ => .nil) qbfLeaf qbfBranch r cv with
        | nil => rw [hl_eq]; exact Or.inl rfl
        | cons rpR bR =>
            rw [hl_eq]
            dsimp only [valFst_cons, valSnd_cons]
            cases wL with
            | nil =>
                simp [wordToVal, valAnd]; exact Or.inl rfl
            | cons bL tL =>
                cases bL with
                | true => simp [wordToVal, valTrue, valNot, valAnd]; exact Or.inl rfl
                | false =>
                    have htail : valSnd (wordToVal (false :: tL)) = wordToVal tL := rfl
                    have hf0 : valFst (wordToVal (false :: tL)) = .nil := rfl
                    have hdrop : valDropBy (wordToVal tL) (valFst cv) = .nil ∨
                        ∃ q0 q1, valDropBy (wordToVal tL) (valFst cv) = .cons q0 q1 := by
                      cases valDropBy (wordToVal tL) (valFst cv) with
                      | nil => exact Or.inl rfl
                      | cons q0 q1 => exact Or.inr ⟨q0, q1, rfl⟩
                    rcases hdrop with hd | ⟨q0, q1, hd⟩
                    · rw [htail, hd]; cases valAnd _ <;> exact Or.inl rfl
                    · rw [htail, hd, hf0]
                      cases hok : valAnd (.cons (wordToVal (false :: tL)) (valAnd (.cons (valNot (Val.nil))
                          (valAnd (.cons (valFst rpR)
                            (valAnd (.cons (valWordEq (.cons (wordToVal tL) (valSnd rpR)))
                              (valIsWordBit (valFst rpR))))))))) with
                      | nil => exact Or.inl rfl
                      | cons _ _ =>
                          refine Or.inr ⟨tL, by simp only [List.length_cons] at hwL_le; omega, rfl, ?_⟩
                          dsimp only [valSnd_cons]
                          cases q0 with
                          | nil =>
                              dsimp only [valAnd, valFst_cons, valSnd_cons]
                              cases valSnd (valTreeRec (fun _ => .nil) qbfLeaf qbfBranch l cv) <;>
                                cases bR <;> simp [valTrue, boolToVal, encSize]
                          | cons _ _ =>
                              dsimp only [valOr, valFst_cons, valSnd_cons]
                              cases valSnd (valTreeRec (fun _ => .nil) qbfLeaf qbfBranch l cv) <;>
                                cases bR <;> simp [valTrue, boolToVal, encSize]

private theorem qbfTreeRec_nodeBound (tv cv sub : Val) :
    valTreeBound (fun _ => .nil) qbfLeaf qbfBranch sub cv (8 * encSize (.cons tv cv)) := by
  set S := encSize (.cons tv cv)
  have hS : 2 ≤ S := by
    have := encSize_pos tv; have := encSize_pos cv; dsimp only [S, encSize]; omega
  have hqs_sz : encSize (valFst cv) ≤ S := by
    have hfc : encSize (valFst cv) ≤ encSize cv := by
      cases cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    dsimp only [S, encSize]; omega
  have hqs_len : valSpineLen (valFst cv) ≤ S :=
    le_trans (valSpineLen_le_encSize (valFst cv)) hqs_sz
  have hout : encSize (valTreeRec (fun _ => .nil) qbfLeaf qbfBranch sub cv) ≤ 8 * S := by
    rcases qbfTreeRec_shape cv sub with h0 | ⟨rp, hrp, heq, hbs⟩
    · rw [h0]; simp only [encSize]; omega
    · have hwsz := encSize_word_le rp
      rw [heq]; simp only [encSize]
      omega
  match sub with
  | .nil => exact hout
  | .cons .nil _ => exact hout
  | .cons (.cons _ l) r =>
      exact ⟨hout, qbfTreeRec_nodeBound tv cv l, qbfTreeRec_nodeBound tv cv r⟩

private theorem qbfTreeRec_bound (tv cv : Val) :
    valTreeBound (fun _ => .nil) qbfLeaf qbfBranch tv cv (8 * encSize (.cons tv cv) ^ 1) := by
  rw [Nat.pow_one]
  exact qbfTreeRec_nodeBound tv cv tv

/-- Verify a balanced QBF evaluation tree against `(qs, f)`. -/
def valQBFVerify (qs f tree : Val) : Val :=
  let res := valTreeRec (fun _ => .nil) qbfLeaf qbfBranch tree (.cons qs f)
  match res with
  | .nil => .nil
  | .cons rp b => valAnd (.cons (valNot rp) (valBool b))

/-- `valQBFVerify` is `ValPolyComp`. -/
theorem vp_valQBFVerify {qs f tree : Val → Val}
    (hq : ValPolyComp qs) (hf : ValPolyComp f) (ht : ValPolyComp tree) :
    ValPolyComp (fun a => valQBFVerify (qs a) (f a) (tree a)) := by
  have hrec : ValPolyComp (fun a => valTreeRec (fun _ => .nil) qbfLeaf qbfBranch (tree a) (.cons (qs a) (f a))) :=
    vp_tree (vp_const .nil) vp_qbfLeaf vp_qbfBranch ⟨8, 1, by decide, qbfTreeRec_bound⟩ ht (vp_pair hq hf)
  exact valPolyComp_match hrec (vp_const .nil)
    (vp_comp vp_valAnd (vp_pair (vp_comp vp_valNot vp_fst) (vp_comp vp_valBool (vp_fstOf vp_snd))))

/-- `valQBFVerify` always returns a Boolean `boolToVal`. -/
theorem valQBFVerify_eq_bool (qs f tree : Val) :
    ∃ b : Bool, valQBFVerify qs f tree = boolToVal b := by
  dsimp only [valQBFVerify]
  cases hres : valTreeRec (fun _ => .nil) qbfLeaf qbfBranch tree (.cons qs f) with
  | nil => exact ⟨false, rfl⟩
  | cons rp b =>
      obtain ⟨bb, hb⟩ := valBool_is_bool b
      dsimp only
      rw [hb]
      cases rp with
      | nil =>
          have hn : valNot .nil = boolToVal true := rfl
          rw [hn, valAnd_bool]; exact ⟨true && bb, rfl⟩
      | cons _ _ =>
          have hn : ∀ u v : Val, valNot (.cons u v) = boolToVal false := fun _ _ => rfl
          rw [hn, valAnd_bool]; exact ⟨false && bb, rfl⟩

/-- Completeness of `valQBFVerify` for true QBF instances. -/
theorem valQBFVerify_complete (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (hq : SelfReduciblePSPACE.evalQBF qs f = true) :
    valQBFVerify (wordToVal qs) (formulaToVal f) (qbfWitnessTree qs []) = valTrue := by
  have hgen : ∀ (qsRest revPref : List Bool),
      qsRest = qs.drop revPref.length → qsRest.length + revPref.length = qs.length →
      valTreeRec (fun _ => .nil) qbfLeaf qbfBranch (qbfWitnessTree qsRest revPref)
        (.cons (wordToVal qs) (formulaToVal f)) =
      .cons (wordToVal revPref) (boolToVal (evalQBFPredFrom qsRest f revPref.reverse)) := by
    intro qsRest; induction qsRest with
    | nil =>
        intro revPref _ hlen_add
        have hlen : revPref.length = qs.length := by
          simp only [List.length_nil, Nat.zero_add] at hlen_add; exact hlen_add
        change valTreeRec (fun _ => .nil) qbfLeaf qbfBranch (.cons .nil (wordToVal revPref))
          (.cons (wordToVal qs) (formulaToVal f)) = _
        dsimp only [qbfWitnessTree, valTreeRec, qbfLeaf, valFst_cons, valSnd_cons]
        rw [valIsWordVal_word, valListLen_word, valListLen_word, valNatEq_nat, hlen,
          decide_eq_true rfl]
        have htrue : valAnd (.cons valTrue (boolToVal true)) = valTrue := rfl
        rw [htrue]
        dsimp only [valTrue]
        have hser : SanthanamMA1LowerBound.serretPoly 0 = 7 := by simp [SanthanamMA1LowerBound.serretPoly]
        rw [valRev_word, valBoolListTo01_word, ← hser, valArithEval_formula 0, valNatEq_nat,
          valBool_boolToVal]
        have hbool := SanthanamMA1LowerBound.arithEval_bool 0 f
          (fun j : Fin qs.length => revPref.reverse.getD j.1 false)
        have hfin : SanthanamMA1LowerBound.listToFinFun
            (revPref.reverse.map fun b => if b then 1 else 0) =
            fun j : Fin qs.length => if revPref.reverse.getD j.1 false then 1 else 0 := by
          funext j
          simp only [SanthanamMA1LowerBound.listToFinFun, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases revPref.reverse[j.1]? <;> simp
        rw [hfin, hbool]
        dsimp only [evalQBFPredFrom]
        cases f.eval (fun j => revPref.reverse.getD j.1 false) <;> rfl
    | cons q rest ih =>
        intro revPref hdrop hlen_add
        have ht : qbfWitnessTree (q :: rest) revPref =
            .cons (.cons (wordToVal revPref) (qbfWitnessTree rest (false :: revPref)))
              (qbfWitnessTree rest (true :: revPref)) := rfl
        rw [ht]
        have hdF : rest = qs.drop (false :: revPref).length := by
          simp only [List.length_cons, ← List.drop_drop, ← hdrop, List.drop_succ_cons, List.drop_zero]
        have hdT : rest = qs.drop (true :: revPref).length := by
          simp only [List.length_cons, ← List.drop_drop, ← hdrop, List.drop_succ_cons, List.drop_zero]
        have hlF : rest.length + (false :: revPref).length = qs.length := by
          simp only [List.length_cons] at hlen_add ⊢; omega
        have hlT : rest.length + (true :: revPref).length = qs.length := by
          simp only [List.length_cons] at hlen_add ⊢; omega
        have hL := ih (false :: revPref) hdF hlF
        have hR := ih (true :: revPref) hdT hlT
        dsimp only [valTreeRec]
        rw [hL, hR]
        dsimp only [qbfBranch, valFst_cons, valSnd_cons, wordToVal, boolToVal]
        have hok : valAnd (.cons (Val.cons .nil (wordToVal revPref)) (valAnd (.cons (valNot .nil)
            (valAnd (.cons valTrue
              (valAnd (.cons (valWordEq (.cons (wordToVal revPref) (wordToVal revPref)))
                (valIsWordBit valTrue)))))))) = valTrue := by
          rw [valWordEq_word, decide_eq_true rfl]; rfl
        rw [valDropBy_word, valSpineLen_wordToVal, ← hdrop]
        have hok' : valAnd (.cons (Val.cons .nil (wordToVal revPref)) (valAnd (.cons (valNot .nil)
            (valAnd (.cons (.cons .nil .nil)
              (valAnd (.cons (valWordEq (.cons (wordToVal revPref) (wordToVal revPref)))
                (valIsWordBit (.cons .nil .nil))))))))) = valTrue := hok
        rw [hok']
        dsimp only [valTrue]
        have hf_rev : (false :: revPref).reverse = revPref.reverse ++ [false] := List.reverse_cons
        have ht_rev : (true :: revPref).reverse = revPref.reverse ++ [true] := List.reverse_cons
        rw [hf_rev, ht_rev]
        cases q <;> dsimp only [wordToVal, boolToVal, evalQBFPredFrom] <;>
          cases evalQBFPredFrom rest f (revPref.reverse ++ [false]) <;>
          cases evalQBFPredFrom rest f (revPref.reverse ++ [true]) <;> rfl
  have h0 := hgen qs [] rfl (by simp)
  rw [List.reverse_nil, evalQBFPredFrom_nil, hq] at h0
  dsimp only [valQBFVerify]
  rw [h0]
  rfl

/-- Soundness of `valQBFVerify`: acceptance implies `evalQBF qs f = true`. -/
theorem valQBFVerify_sound (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (tree : Val) (h : valQBFVerify (wordToVal qs) (formulaToVal f) tree = valTrue) :
    SelfReduciblePSPACE.evalQBF qs f = true := by
  dsimp only [valQBFVerify] at h
  rcases qbfTreeRec_spec qs f tree with hnil | ⟨rp, _, heq⟩
  · rw [hnil] at h; cases h
  · rw [heq] at h
    cases rp with
    | nil =>
        have heval : evalQBFPredFrom qs f [] = true := by
          have hb : valBool (boolToVal (evalQBFPredFrom qs f [])) = boolToVal (evalQBFPredFrom qs f []) :=
            valBool_boolToVal _
          simp only [wordToVal, List.length_nil, List.drop_zero, List.reverse_nil] at h
          rw [hb] at h
          cases hc : evalQBFPredFrom qs f [] with
          | true => rfl
          | false => rw [hc] at h; cases h
        rwa [evalQBFPredFrom_nil] at heval
    | cons _ _ => cases h

end QBFWitnessTree

end PNP.KabanetsImpagliazzoShamirQBF
