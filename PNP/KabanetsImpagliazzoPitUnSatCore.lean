import PNP.ValiantPermanentAssembly
import PNP.KabanetsImpagliazzoBmEvalCore
import PNP.UniformEPrMANearMaxBounds

/-!
# White-Box `PIT` & Permanent `VP` to `unSatWord ∈ NP` (`ValPolyComp` Compiler)

This module compiles every polynomial-time verification ingredient needed by the Kabanets–Impagliazzo
NP verifier for `unSatWord` cleanly inside `ValPolyComp`:

1. **Bitwise `Nat` / `ℤ` and `AlgCircuit ℤ` Codecs (`encodeNatBin`, `decodeAlgCircuitInt`):**
   Embeds `SchwartzZippelPIT.{encodeNatBin, decodeNatBin, encodeIntBin, decodeIntBin,
   encodeAlgGateInt, encodeAlgCircuitInt, decodeAlgCircuitInt}` into `ValPolyComp`.
2. **Formula-to-Valiant Matrix Compiler (`decodeFormula`, `formulaTo3CNF`, `valiantMatrix`):**
   Decodes `SATCertificate.decodeFormula x`, compiles `compileFormulaDAG` and `dagTo3CNF`, and
   computes `valiantMatrix Φ` modulo `2 ^ (N^2 + 2N + 1)` inside `ValPolyComp`.
3. **Permanent Self-Reducibility Checks & Bounded Modular Circuit Evaluation:**
   Compiles `permBaseDiff`, `permStepDiff`, `valRunBM p_pit`, and `evalCircuitModNat (2^B)`
   modulo `2 ^ (N^2 + 2N + 1)` inside `ValPolyComp`, yielding `valUnSatPitVerifier`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoPitUnSatCore

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.UniformEPrMANearMaxBounds
open PNP.KabanetsImpagliazzoBmEvalCore

/-! ## Section 1: Binary `Nat` / `ℤ` and `AlgCircuit ℤ` Codecs in `ValPolyComp` -/

section BitCodecs

private theorem natToBits_eq_natBits :
    ∀ k : Nat, SchwartzZippelPIT.natToBits k = natBits k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
      rcases n with _ | m
      · have h1 : SchwartzZippelPIT.natToBits 0 = [] := by
          unfold SchwartzZippelPIT.natToBits; simp
        have h2 : natBits 0 = [] := by rw [natBits]; rfl
        rw [h1, h2]
      · have h1 : SchwartzZippelPIT.natToBits (m + 1) =
            ((m + 1) % 2 == 1) :: SchwartzZippelPIT.natToBits ((m + 1) / 2) := by
          rw [SchwartzZippelPIT.natToBits]
        have h2 : natBits (m + 1) =
            decide ((m + 1) % 2 = 1) :: natBits ((m + 1) / 2) := by
          simpa using natBits_pos (Nat.succ_pos m)
        have hb : ((m + 1) % 2 == 1) = decide ((m + 1) % 2 = 1) := by
          cases hmod : (m + 1) % 2 with
          | zero => rfl
          | succ r => cases r <;> simp [BEq.beq]
        rw [h1, h2, hb, ih ((m + 1) / 2) (by omega)]

/-- Canonical signed-magnitude encoding of `ℤ` in `Val`: `.cons (boolToVal (z < 0)) (natToVal z.natAbs)`. -/
def intToVal (z : ℤ) : Val :=
  .cons (boolToVal (decide (z < 0))) (natToVal z.natAbs)

/-- Canonical `Val` encoding of `AlgGate ℤ n` (tag `0..3`: `const`, `var`, `add`, `mul`). -/
def algGateToVal {n : Nat} : IdealProofSystem.AlgGate ℤ n → Val
  | .const c => .cons .nil (intToVal c)
  | .var v => .cons (.cons .nil .nil) (natToVal v.val)
  | .add i j => .cons (.cons .nil (.cons .nil .nil)) (.cons (natToVal i) (natToVal j))
  | .mul i j => .cons (.cons .nil (.cons .nil (.cons .nil .nil))) (.cons (natToVal i) (natToVal j))

/-- Canonical `Val` encoding of `AlgCircuit ℤ n`:
`.cons (natToVal n) (.cons (listToVal algGateToVal C.gates) (natToVal C.out))`. -/
def algCircuitToVal {n : Nat} (C : IdealProofSystem.AlgCircuit ℤ n) : Val :=
  .cons (natToVal n) (.cons (listToVal algGateToVal C.gates) (natToVal C.out))

/-- Convert canonical `natToVal k` to `wordToVal (SchwartzZippelPIT.encodeNatBin k)`. -/
def valEncodeNatBin (nVal : Val) : Val :=
  valFrameWord nVal

/-- `valEncodeNatBin (natToVal k) = wordToVal (SchwartzZippelPIT.encodeNatBin k)`. -/
theorem valEncodeNatBin_nat (k : Nat) :
    valEncodeNatBin (natToVal k) = wordToVal (SchwartzZippelPIT.encodeNatBin k) := by
  dsimp only [valEncodeNatBin, SchwartzZippelPIT.encodeNatBin]
  rw [natToBits_eq_natBits k]
  exact valFrameWord_word (natBits k)

/-- `valEncodeNatBin` is `ValPolyComp`. -/
theorem vp_valEncodeNatBin : ValPolyComp valEncodeNatBin :=
  vp_valFrameWord

/-- Convert `intToVal z` to `wordToVal (SchwartzZippelPIT.encodeIntBin z)`. -/
def valEncodeIntBin (zVal : Val) : Val :=
  .cons (valFst zVal) (valEncodeNatBin (valSnd zVal))

/-- `valEncodeIntBin (intToVal z) = wordToVal (SchwartzZippelPIT.encodeIntBin z)`. -/
theorem valEncodeIntBin_int (z : ℤ) :
    valEncodeIntBin (intToVal z) = wordToVal (SchwartzZippelPIT.encodeIntBin z) := by
  dsimp only [valEncodeIntBin, intToVal, valFst, valSnd, SchwartzZippelPIT.encodeIntBin]
  rw [valEncodeNatBin_nat z.natAbs]; rfl

/-- `valEncodeIntBin` is `ValPolyComp`. -/
theorem vp_valEncodeIntBin : ValPolyComp valEncodeIntBin :=
  vp_pair vp_fst (vp_comp vp_valEncodeNatBin vp_snd)

private def bitsToNatStep (a : Val) : Val :=
  let b := valFst a; let acc := valFst (valSnd a)
  let doubled := valNatAdd (.cons acc acc)
  match b with
  | .nil => doubled
  | .cons _ _ => valNatAdd (.cons doubled (natToVal 1))

private theorem vp_bitsToNatStep : ValPolyComp bitsToNatStep :=
  vp_let (vp_map2 vp_valNatAdd (vp_fstOf vp_snd) (vp_fstOf vp_snd))
    (vp_ite (vp_fstOf vp_snd) (vp_map2 vp_valNatAdd vp_fst (vp_const (natToVal 1))) vp_fst)

private theorem valSpineLen_natToVal_one : valSpineLen (natToVal 1) = 1 := by
  have h1bits : natBits 1 = [true] := by
    rw [natBits_pos (by decide)]; simp [natBits_zero]
  simp [natToVal, h1bits, wordToVal, valSpineLen]

private theorem valFoldBound_of_natAddStep (xs acc0 ctx : Val) (ha0 : valIsBits acc0) :
    valFoldBound bitsToNatStep xs acc0 ctx
      (4 * (2 * valSpineLen xs + valSpineLen acc0) + 16) := by
  have hgen : ∀ (ys acc : Val), valIsBits acc →
      ∀ M : Nat, 4 * (2 * valSpineLen ys + valSpineLen acc) + 16 ≤ M →
      valFoldBound bitsToNatStep ys acc ctx M := by
    intro ys; induction ys with
    | nil =>
        intro acc hacc M hM
        have hlen := encSize_of_valIsBits hacc
        simp only [valFoldBound]; omega
    | cons h t _ iht =>
        intro acc hacc M hM
        have haccsz := encSize_of_valIsBits hacc
        refine ⟨by simp only [valSpineLen] at hM; omega, ?_⟩
        have hdoub := valNatAdd_bits_and_len acc acc
        simp only [max_self] at hdoub
        have hnext : valIsBits (bitsToNatStep (.cons h (.cons acc ctx))) ∧
            valSpineLen (bitsToNatStep (.cons h (.cons acc ctx))) ≤ valSpineLen acc + 2 := by
          cases h with
          | nil =>
              dsimp only [bitsToNatStep, valFst, valSnd]
              exact ⟨hdoub.1, by omega⟩
          | cons _ _ =>
              dsimp only [bitsToNatStep, valFst, valSnd]
              have hinc := valNatAdd_bits_and_len (valNatAdd (.cons acc acc)) (natToVal 1)
              have h1 := hinc.2
              rw [valSpineLen_natToVal_one] at h1
              have hmx : max (valSpineLen (valNatAdd (.cons acc acc))) 1 ≤ valSpineLen acc + 1 :=
                Nat.max_le.mpr ⟨by omega, by omega⟩
              exact ⟨hinc.1, by omega⟩
        apply iht _ hnext.1
        simp only [valSpineLen] at hM
        omega
  exact hgen xs acc0 ha0 _ le_rfl

/-- Decode an LSB bit list `wordToVal bs` to `natToVal (SchwartzZippelPIT.bitsToNatLSB bs)`. -/
def valBitsToNatLSB (bs : Val) : Val :=
  valFoldAux bitsToNatStep (valRev bs) .nil .nil

/-- `valBitsToNatLSB (wordToVal bs) = natToVal (SchwartzZippelPIT.bitsToNatLSB bs)`. -/
theorem valBitsToNatLSB_word (bs : List Bool) :
    valBitsToNatLSB (wordToVal bs) = natToVal (SchwartzZippelPIT.bitsToNatLSB bs) := by
  have hgen : ∀ (xs : List Bool) (acc : Nat),
      valFoldAux bitsToNatStep (wordToVal xs) (natToVal acc) .nil =
        natToVal (xs.foldl (fun r b => 2 * r + if b then 1 else 0) acc) := by
    intro xs
    induction xs with
    | nil => intro acc; simp [wordToVal, valFoldAux]
    | cons b ys ih =>
        intro acc
        dsimp only [wordToVal, valFoldAux, List.foldl_cons]
        have hst : bitsToNatStep (.cons (boolToVal b) (.cons (natToVal acc) .nil)) =
            natToVal (2 * acc + if b then 1 else 0) := by
          cases b
          · dsimp only [bitsToNatStep, boolToVal, valFst, valSnd]
            rw [valNatAdd_nat]; congr 1; simp; omega
          · dsimp only [bitsToNatStep, boolToVal, valFst, valSnd]
            rw [valNatAdd_nat, valNatAdd_nat]; congr 1; simp; omega
        rw [hst, ih]
  have hrev : bs.reverse.foldl (fun r b => 2 * r + if b then 1 else 0) 0 =
      SchwartzZippelPIT.bitsToNatLSB bs := by
    induction bs with
    | nil => rfl
    | cons b tl ih =>
        dsimp only [SchwartzZippelPIT.bitsToNatLSB]
        rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        omega
  dsimp only [valBitsToNatLSB]
  rw [valRev_word]
  have hacc0 : valFoldAux bitsToNatStep (wordToVal bs.reverse) .nil .nil =
      valFoldAux bitsToNatStep (wordToVal bs.reverse) (natToVal 0) .nil := by
    rw [natToVal_zero]
  rw [hacc0, hgen, hrev]

/-- `valBitsToNatLSB` is `ValPolyComp`. -/
theorem vp_valBitsToNatLSB : ValPolyComp valBitsToNatLSB := by
  have hbd : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound bitsToNatStep x ac ct (cM * (encSize (.cons x (.cons ac ct))) ^ kM) := by
    refine ⟨16, 1, by decide, fun x ac ct => ?_⟩
    cases x with
    | nil =>
        simp only [valFoldBound, encSize, Nat.pow_one]
        omega
    | cons h t =>
        have hdoub := valNatAdd_bits_and_len ac ac
        simp only [max_self] at hdoub
        have hnext : valIsBits (bitsToNatStep (.cons h (.cons ac ct))) ∧
            valSpineLen (bitsToNatStep (.cons h (.cons ac ct))) ≤ valSpineLen ac + 2 := by
          cases h with
          | nil =>
              dsimp only [bitsToNatStep, valFst, valSnd]
              exact ⟨hdoub.1, by omega⟩
          | cons _ _ =>
              dsimp only [bitsToNatStep, valFst, valSnd]
              have hinc := valNatAdd_bits_and_len (valNatAdd (.cons ac ac)) (natToVal 1)
              have h1 := hinc.2
              rw [valSpineLen_natToVal_one] at h1
              have hmx : max (valSpineLen (valNatAdd (.cons ac ac))) 1 ≤ valSpineLen ac + 1 :=
                Nat.max_le.mpr ⟨by omega, by omega⟩
              exact ⟨hinc.1, by omega⟩
        refine ⟨by simp only [encSize, Nat.pow_one]; omega, ?_⟩
        refine valFoldBound_mono ?_ (valFoldBound_of_natAddStep t _ ct hnext.1)
        have ht := valSpineLen_le_encSize t
        have hac := valSpineLen_le_encSize ac
        simp only [encSize, Nat.pow_one]
        omega
  let fn : Val → Val := fun a => match a with
    | .cons xs (.cons acc ctx) => valFoldAux bitsToNatStep xs acc ctx
    | _ => .nil
  have hfn : ValPolyComp fn := valPolyComp_fold vp_bitsToNatStep hbd
  have hcomp := vp_comp hfn (vp_pair vp_valRev (vp_pair (vp_const .nil) (vp_const .nil)))
  unfold valBitsToNatLSB
  exact hcomp

/-- Decode `SchwartzZippelPIT.decodeNatBin`: returns `optToVal (fun p => .cons (natToVal p.1) (wordToVal p.2))`. -/
def valDecodeNatBin (xs : Val) : Val :=
  match valUnframeWord xs with
  | .nil => .nil
  | .cons _ p => .cons .nil (.cons (valBitsToNatLSB (valFst p)) (valSnd p))

/-- `valDecodeNatBin (wordToVal xs)` agrees with `SchwartzZippelPIT.decodeNatBin xs`. -/
theorem valDecodeNatBin_word (xs : List Bool) :
    valDecodeNatBin (wordToVal xs) =
      optToVal (fun p : Nat × List Bool => .cons (natToVal p.1) (wordToVal p.2))
        (SchwartzZippelPIT.decodeNatBin xs) := by
  have hun : SanthanamMA1LowerBound.unframeWord xs =
      match SATCertificate.parseUnary xs with
      | none => none
      | some (len, rest) => if len ≤ rest.length then some (rest.take len, rest.drop len) else none := rfl
  dsimp only [valDecodeNatBin, SchwartzZippelPIT.decodeNatBin]
  rw [valUnframeWord_word, hun]
  cases SATCertificate.parseUnary xs with
  | none => rfl
  | some p =>
      rcases p with ⟨len, rest⟩
      by_cases h : len ≤ rest.length
      · simp only [h, ↓reduceIte, optToVal, valFst, valSnd, valBitsToNatLSB_word]
      · simp [h, optToVal]

/-- `valDecodeNatBin` is `ValPolyComp`. -/
theorem vp_valDecodeNatBin : ValPolyComp valDecodeNatBin :=
  vp_opt_bind vp_valUnframeWord
    (vp_pair (vp_const .nil) (vp_pair (vp_comp vp_valBitsToNatLSB (vp_fstOf vp_fst)) (vp_sndOf vp_fst)))

/-- Decode `SchwartzZippelPIT.decodeIntBin` (`optToVal` of `.cons (intToVal z) (wordToVal rest)`). -/
def valDecodeIntBin (xs : Val) : Val :=
  match xs with
  | .nil => .nil
  | .cons _ _ =>
      match valDecodeNatBin (valSnd xs) with
      | .nil => .nil
      | .cons _ p =>
          let nAbs := valFst p
          .cons .nil
            (.cons (match nAbs with
              | .nil => .cons .nil .nil
              | .cons _ _ => .cons (valFst xs) nAbs)
              (valSnd p))

/-- `valDecodeIntBin (wordToVal xs)` agrees with `SchwartzZippelPIT.decodeIntBin xs`. -/
theorem valDecodeIntBin_word (xs : List Bool) :
    valDecodeIntBin (wordToVal xs) =
      optToVal (fun p : ℤ × List Bool => .cons (intToVal p.1) (wordToVal p.2))
        (SchwartzZippelPIT.decodeIntBin xs) := by
  cases xs with
  | nil => rfl
  | cons isNeg rest =>
      dsimp only [valDecodeIntBin, wordToVal, valSnd, valFst, SchwartzZippelPIT.decodeIntBin]
      rw [valDecodeNatBin_word]
      cases SchwartzZippelPIT.decodeNatBin rest with
      | none => rfl
      | some p =>
          rcases p with ⟨k, tl⟩
          dsimp only [optToVal, Option.map, valFst, valSnd]
          cases k with
          | zero =>
              have hz : natToVal 0 = .nil := natToVal_zero
              cases isNeg <;> simp [hz, intToVal, boolToVal]
          | succ k' =>
              have hpos : ∃ a b, natToVal (k' + 1) = .cons a b := by
                have hb := natBits_pos (Nat.succ_pos k')
                simp only [natToVal, hb, wordToVal]; exact ⟨_, _, rfl⟩
              rcases hpos with ⟨a, b, hab⟩
              rw [hab]
              cases isNeg
              · have hlt : decide (((k' : ℤ) + 1) < 0) = false := by simp; omega
                have hna : ((k' : ℤ) + 1).natAbs = k' + 1 := by omega
                simp [intToVal, boolToVal, hlt, hna, ← hab]
              · have hlt : decide (-1 < (k' : ℤ)) = true := by simp; omega
                have hna : (-1 + -(k' : ℤ)).natAbs = k' + 1 := by omega
                simp [intToVal, boolToVal, hlt, hna, ← hab]

/-- `valDecodeIntBin` is `ValPolyComp`. -/
theorem vp_valDecodeIntBin : ValPolyComp valDecodeIntBin :=
  vp_ite vp_id
    (vp_opt_bind (vp_comp vp_valDecodeNatBin vp_snd)
      (vp_let (vp_fstOf vp_fst)
        (vp_pair (vp_const .nil)
          (vp_pair (vp_ite vp_fst (vp_pair (vp_fstOf (vp_sndOf vp_snd)) vp_fst) (vp_const (.cons .nil .nil)))
            (vp_sndOf (vp_fstOf vp_snd))))))
    (vp_const .nil)

end BitCodecs

/-! ## Section 2: Unconditional Mod-`2^B` and Euclidean `div`/`mod` in `ValPolyComp` -/

section NatDivModAndPow2

private theorem valIsBits_valStripHeadFalse_and_len (v : Val) (hv : valIsBits v) :
    valIsBits (valStripHeadFalse v) ∧ valSpineLen (valStripHeadFalse v) ≤ valSpineLen v := by
  have hgen : ∀ (xs out seen : Val), valIsBits xs → valIsBits out →
      let res := valFoldAux
        (fun a =>
          let h := valFst a; let acc := valFst (valSnd a)
          let revOut := valFst acc; let started := valSnd acc
          match started with
          | .nil => match h with | .nil => .cons .nil .nil | .cons _ _ => .cons (.cons h .nil) valTrue
          | .cons _ _ => .cons (.cons h revOut) valTrue)
        xs (.cons out seen) .nil
      valIsBits (valFst res) ∧ valSpineLen (valFst res) ≤ valSpineLen xs + valSpineLen out := by
    intro xs; induction xs with
    | nil =>
        intro out seen _ ho
        simp only [valFoldAux, valFst, valSpineLen, Nat.zero_add]
        exact ⟨ho, le_refl _⟩
    | cons h t _ iht =>
        intro out seen hxs ho
        cases seen with
        | nil =>
            cases h with
            | nil =>
                dsimp only [valFoldAux, valFst, valSnd]
                have ih := iht .nil .nil hxs.2 trivial
                exact ⟨ih.1, le_trans ih.2 (by simp [valSpineLen]; omega)⟩
            | cons a b =>
                dsimp only [valFoldAux, valFst, valSnd]
                have ih := iht (.cons (.cons a b) .nil) valTrue hxs.2 ⟨hxs.1, trivial⟩
                refine ⟨ih.1, le_trans ih.2 ?_⟩
                simp [valSpineLen]; omega
        | cons _ _ =>
            dsimp only [valFoldAux, valFst, valSnd]
            have ih := iht (.cons h out) valTrue hxs.2 ⟨hxs.1, ho⟩
            exact ⟨ih.1, le_trans ih.2 (by simp [valSpineLen]; omega)⟩
  have hr := hgen v .nil .nil hv trivial
  exact hr

private theorem valIsBits_valStripHeadFalse (v : Val) (hv : valIsBits v) :
    valIsBits (valStripHeadFalse v) := (valIsBits_valStripHeadFalse_and_len v hv).1

private theorem valSpineLen_valRev (v : Val) : valSpineLen (valRev v) = valSpineLen v := by
  have h : ∀ u acc : Val, valSpineLen (valRevAppend u acc) = valSpineLen u + valSpineLen acc := by
    intro u; induction u with
    | nil => intro acc; simp [valRevAppend, valFoldAux, valSpineLen]
    | cons x t _ iht =>
        intro acc
        have ih := iht (.cons x acc)
        have hstep : valRevAppend (.cons x t) acc = valRevAppend t (.cons x acc) := rfl
        rw [hstep, ih]
        simp only [valSpineLen]; omega
  dsimp only [valRev]; rw [h]; simp [valSpineLen]

private theorem valIsBits_valRevAppend {u acc : Val} (hu : valIsBits u) (ha : valIsBits acc) :
    valIsBits (valRevAppend u acc) := by
  induction u generalizing acc with
  | nil => exact ha
  | cons h t _ iht => exact iht hu.2 ⟨hu.1, ha⟩

private theorem valIsBits_valRev {v : Val} (hv : valIsBits v) : valIsBits (valRev v) :=
  valIsBits_valRevAppend hv trivial

/-- Normalize any `Val` to a canonical bit-vector (`natToVal n` unchanged) via `valNatAdd (.cons x .nil)`. -/
def valToBits (x : Val) : Val := valNatAdd (.cons x .nil)

/-- `valToBits (natToVal n) = natToVal n`. -/
theorem valToBits_nat (n : Nat) : valToBits (natToVal n) = natToVal n := by
  dsimp only [valToBits]; rw [← natToVal_zero, valNatAdd_nat, Nat.add_zero]

/-- `valToBits x` unconditionally satisfies `valIsBits` and `valSpineLen ≤ valSpineLen x + 1`. -/
theorem valToBits_bits_and_len (x : Val) :
    valIsBits (valToBits x) ∧ valSpineLen (valToBits x) ≤ valSpineLen x + 1 := by
  have h := valNatAdd_bits_and_len x .nil
  simpa [valToBits, valSpineLen] using h

/-- `valToBits` is `ValPolyComp`. -/
theorem vp_valToBits : ValPolyComp valToBits :=
  vp_map2 vp_valNatAdd vp_id (vp_const .nil)

/-- Reduce `a` modulo `2 ^ B` using unary `B` (`valTakeBy u` + `valWordToNat`). -/
def valNatModPow2 (u a : Val) : Val :=
  valWordToNat (valTakeBy u (valToBits a))

/-- `valNatModPow2 (unaryVal B) (natToVal a) = natToVal (a % 2 ^ B)`. -/
theorem valNatModPow2_nat (B a : Nat) :
    valNatModPow2 (unaryVal B) (natToVal a) = natToVal (a % 2 ^ B) := by
  have hword : ∀ (u v : Word),
      SanthanamMA1LowerBound.wordToNat (u ++ v) =
        SanthanamMA1LowerBound.wordToNat u + 2 ^ u.length * SanthanamMA1LowerBound.wordToNat v := by
    intro u v; induction u with
    | nil => simp [SanthanamMA1LowerBound.wordToNat]
    | cons b bs ih =>
        simp only [List.cons_append, SanthanamMA1LowerBound.wordToNat, List.length_cons, Nat.pow_succ, ih]
        cases b <;> simp <;> ring
  have hlt : ∀ w : Word, SanthanamMA1LowerBound.wordToNat w < 2 ^ w.length := by
    intro w; induction w with
    | nil => decide
    | cons b bs ih =>
        simp only [SanthanamMA1LowerBound.wordToNat, List.length_cons, Nat.pow_succ]
        cases b <;> simp <;> omega
  dsimp only [valNatModPow2]
  rw [valToBits_nat]
  have htk := valTakeBy_word (unaryVal B) (natBits a)
  rw [valSpineLen_unaryVal] at htk
  dsimp only [natToVal]; rw [htk, valWordToNat_word]
  congr 1
  have hspl := congrArg SanthanamMA1LowerBound.wordToNat (List.take_append_drop B (natBits a)).symm
  rw [wordToNat_natBits, hword] at hspl
  have hrem := hlt ((natBits a).take B)
  by_cases hlen : (natBits a).length ≤ B
  · rw [List.take_of_length_le hlen, List.drop_of_length_le hlen, SanthanamMA1LowerBound.wordToNat] at hspl
    have hltB : a < 2 ^ B := by
      rw [← wordToNat_natBits a]
      exact lt_of_lt_of_le (hlt (natBits a)) (Nat.pow_le_pow_right (by decide) hlen)
    rw [List.take_of_length_le hlen, wordToNat_natBits, Nat.mod_eq_of_lt hltB]
  · have hBk : ((natBits a).take B).length = B := List.length_take_of_le (Nat.le_of_not_ge hlen)
    rw [hBk] at hspl hrem
    conv_rhs => rw [hspl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]

/-- `valNatModPow2 u a` unconditionally satisfies `valIsBits` and `valSpineLen ≤ valSpineLen u`. -/
theorem valNatModPow2_bits_and_len (u a : Val) :
    valIsBits (valNatModPow2 u a) ∧ valSpineLen (valNatModPow2 u a) ≤ valSpineLen u := by
  have hb := valTakeBy_bits_and_len u (valToBits a) (valToBits_bits_and_len a).1
  dsimp only [valNatModPow2, valWordToNat]
  have hs := valIsBits_valStripHeadFalse_and_len _ (valIsBits_valRev hb.1)
  rw [valSpineLen_valRev] at hs
  exact ⟨hs.1, le_trans hs.2 hb.2⟩

/-- `valNatModPow2` is `ValPolyComp` on pairs `.cons u a`. -/
theorem vp_valNatModPow2 : ValPolyComp (fun p => valNatModPow2 (valFst p) (valSnd p)) := by
  have h1 : ValPolyComp (fun p => valToBits (valSnd p)) := vp_comp vp_valToBits vp_snd
  have h2 : ValPolyComp (fun p => valTakeBy (valFst p) (valToBits (valSnd p))) :=
    vp_map2 vp_valTakeBy vp_fst h1
  exact vp_comp vp_valWordToNat h2

/-- Compute `natToVal (2 ^ B)` from unary `B` (`unaryVal B`). -/
def valPow2Nat (u : Val) : Val :=
  valAppend (valReplicateBy u .nil) (.cons valTrue .nil)

/-- `valPow2Nat (unaryVal B) = natToVal (2 ^ B)`. -/
theorem valPow2Nat_unary (B : Nat) : valPow2Nat (unaryVal B) = natToVal (2 ^ B) := by
  have hbits : ∀ k : Nat, natBits (2 ^ k) = List.replicate k false ++ [true] := by
    intro k; induction k with
    | zero => rw [Nat.pow_zero, natBits_pos (by decide)]; simp [natBits_zero]
    | succ k ih =>
        rw [Nat.pow_succ]
        rw [natBits_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))]
        have hm : (2 ^ k * 2) % 2 = 0 := by omega
        have hd : (2 ^ k * 2) / 2 = 2 ^ k := by omega
        rw [hm, hd, ih, List.replicate_succ]
        simp
  dsimp only [valPow2Nat]
  rw [valReplicateBy_nil (unaryVal B), valSpineLen_unaryVal]
  have hu : unaryVal B = wordToVal (List.replicate B false) := by
    induction B with
    | zero => rfl
    | succ k ih =>
        simp only [unaryVal, List.replicate_succ, wordToVal, boolToVal, ih]
  have htrue : (.cons valTrue .nil : Val) = wordToVal [true] := by
    simp [valTrue, wordToVal]
  rw [hu, htrue, valAppend_word]
  simp only [natToVal, hbits]

/-- `valPow2Nat u` unconditionally satisfies `valIsBits` and `valSpineLen ≤ valSpineLen u + 1`. -/
theorem valPow2Nat_bits_and_len (u : Val) :
    valIsBits (valPow2Nat u) ∧ valSpineLen (valPow2Nat u) ≤ valSpineLen u + 1 := by
  dsimp only [valPow2Nat]
  rw [valReplicateBy_nil u]
  have hu : ∀ k : Nat, unaryVal k = wordToVal (List.replicate k false) := by
    intro k; induction k with
    | zero => rfl
    | succ m ihm => simp only [unaryVal, List.replicate_succ, wordToVal, boolToVal, ihm]
  have htrue : (.cons valTrue .nil : Val) = wordToVal [true] := by
    simp [valTrue, wordToVal]
  rw [hu (valSpineLen u), htrue, valAppend_word]
  have hbits : ∀ w : Word, valIsBits (wordToVal w) := by
    intro w; induction w with
    | nil => trivial
    | cons b bs ih =>
        refine ⟨?_, ih⟩
        cases b <;> decide
  refine ⟨hbits _, ?_⟩
  rw [valSpineLen_wordToVal, List.length_append, List.length_replicate]
  simp

/-- `valPow2Nat` is `ValPolyComp`. -/
theorem vp_valPow2Nat : ValPolyComp valPow2Nat :=
  vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy vp_id (vp_const .nil)) (vp_const (.cons valTrue .nil))

private def natSubBStep (a : Val) : Val :=
  let b1 := valFst a; let b2 := valFst (valSnd a); let st := valSnd (valSnd a)
  let out := valFst st; let br := valSnd st
  .cons (.cons (valXorB (.cons (valXorB (.cons b1 b2)) br)) out)
    (valOr (.cons (valAnd (.cons (valNot b1) (valOr (.cons b2 br)))) (valAnd (.cons b2 br))))

private theorem vp_natSubBStep : ValPolyComp natSubBStep :=
  vp_pair
    (vp_pair (vp_map2 vp_valXorB (vp_map2 vp_valXorB vp_fst vp_p2) (vp_sndOf vp_t2)) (vp_fstOf vp_t2))
    (vp_map2 vp_valOr
      (vp_map2 vp_valAnd (vp_comp vp_valNot vp_fst) (vp_map2 vp_valOr vp_p2 (vp_sndOf vp_t2)))
      (vp_map2 vp_valAnd vp_p2 (vp_sndOf vp_t2)))

private def valNatSubB (a b : Val) : Val :=
  let st := valBitZipFold natSubBStep a b (.cons .nil .nil)
  match valSnd st with | .nil => valStripHeadFalse (valFst st) | .cons _ _ => .nil

private theorem vp_valNatSubB : ValPolyComp (fun p => valNatSubB (valFst p) (valSnd p)) := by
  have hcur_sz : ∀ b1 b2 cur : Val,
      encSize (natSubBStep (.cons b1 (.cons b2 cur))) ≤ encSize cur + 10 := by
    intro b1 b2 cur
    have h1 := encSize_valXorB_le (.cons (valXorB (.cons b1 b2)) (valSnd cur))
    have h2 := encSize_valOr_le (.cons (valAnd (.cons (valNot b1) (valOr (.cons b2 (valSnd cur)))))
      (valAnd (.cons b2 (valSnd cur))))
    dsimp only [natSubBStep, valFst, valSnd]
    cases cur with
    | nil => dsimp only [valFst, valSnd, encSize] at h1 h2 ⊢; omega
    | cons o c => dsimp only [valFst, valSnd, encSize] at h1 h2 ⊢; omega
  have hz := vp_map3 (vp_valBitZipFold vp_natSubBStep 10 hcur_sz) vp_fst vp_snd (vp_const (.cons .nil .nil))
  exact vp_let hz (vp_ite (vp_sndOf vp_fst) (vp_const .nil) (vp_comp vp_valStripHeadFalse (vp_fstOf vp_fst)))

private theorem valNatSubB_nat (a b : Nat) :
    valNatSubB (natToVal a) (natToVal b) = natToVal (a - b) := by
  have hspec : ∀ (u v out : Word) (br : Bool),
      let st := wordBitZipFold (fun b1 b2 st => (xor (xor b1 b2) st.2 :: st.1,
        (!b1 && (b2 || st.2)) || (b2 && st.2))) u v (out, br)
      (st.2 = false ↔ SanthanamMA1LowerBound.wordToNat v + (if br then 1 else 0) ≤
        SanthanamMA1LowerBound.wordToNat u) ∧
      (st.2 = false → SanthanamMA1LowerBound.wordToNat st.1.reverse =
        SanthanamMA1LowerBound.wordToNat out.reverse +
          2 ^ out.length * (SanthanamMA1LowerBound.wordToNat u -
            (SanthanamMA1LowerBound.wordToNat v + if br then 1 else 0))) := by
    have hcat : ∀ (u w : Word),
        SanthanamMA1LowerBound.wordToNat (u ++ w) =
          SanthanamMA1LowerBound.wordToNat u + 2 ^ u.length * SanthanamMA1LowerBound.wordToNat w := by
      intro u w; induction u with
      | nil => simp [SanthanamMA1LowerBound.wordToNat]
      | cons x xs ihu =>
          simp only [List.cons_append, SanthanamMA1LowerBound.wordToNat, List.length_cons, Nat.pow_succ, ihu]
          cases x <;> simp <;> ring
    intro u; induction u with
    | nil =>
        intro v; induction v with
        | nil =>
            intro out br
            cases br <;> simp [wordBitZipFold, SanthanamMA1LowerBound.wordToNat]
        | cons b2 vs ihv =>
            intro out br
            simp only [wordBitZipFold]
            have h := ihv (xor (xor false b2) br :: out) ((!false && (b2 || br)) || (b2 && br))
            dsimp only at h
            simp only [List.reverse_cons, List.length_cons, hcat, List.length_reverse, Nat.pow_succ,
              SanthanamMA1LowerBound.wordToNat] at h ⊢
            refine ⟨?_, ?_⟩
            · rw [h.1]; cases b2 <;> cases br <;> simp
            · intro hf; have hle := h.1.mp hf; rw [h.2 hf]
              cases b2 <;> cases br <;> simp [SanthanamMA1LowerBound.wordToNat] at hle ⊢
    | cons b1 us ihu =>
        intro v out br; cases v with
        | nil =>
            simp only [wordBitZipFold]
            have h := ihu [] (xor (xor b1 false) br :: out) ((!b1 && (false || br)) || (false && br))
            dsimp only at h
            simp only [List.reverse_cons, List.length_cons, hcat, List.length_reverse, Nat.pow_succ,
              SanthanamMA1LowerBound.wordToNat] at h ⊢
            refine ⟨?_, ?_⟩
            · rw [h.1]; cases b1 <;> cases br <;> simp; omega
            · intro hf; have hle := h.1.mp hf; rw [h.2 hf]
              set P := 2 ^ out.length; set U := SanthanamMA1LowerBound.wordToNat us
              cases b1 <;> cases br <;> simp [SanthanamMA1LowerBound.wordToNat] at hle ⊢
              · ring
              · rw [show 2 * U - 1 = 1 + 2 * (U - 1) by omega]; ring
              · ring
              · ring
        | cons b2 vs =>
            simp only [wordBitZipFold]
            have h := ihu vs (xor (xor b1 b2) br :: out) ((!b1 && (b2 || br)) || (b2 && br))
            dsimp only at h
            simp only [List.reverse_cons, List.length_cons, hcat, List.length_reverse, Nat.pow_succ,
              SanthanamMA1LowerBound.wordToNat] at h ⊢
            refine ⟨?_, ?_⟩
            · rw [h.1]; cases b1 <;> cases b2 <;> cases br <;> simp <;> omega
            · intro hf; have hle := h.1.mp hf; rw [h.2 hf]
              set P := 2 ^ out.length; set U := SanthanamMA1LowerBound.wordToNat us
              set V := SanthanamMA1LowerBound.wordToNat vs
              cases b1 <;> cases b2 <;> cases br <;> simp [SanthanamMA1LowerBound.wordToNat] at hle ⊢
              · rw [show 2 * U - 2 * V = 2 * (U - V) by omega]; ring
              · rw [show 2 * U - (2 * V + 1) = 1 + 2 * (U - (V + 1)) by omega]; ring
              · rw [show 2 * U - (1 + 2 * V) = 1 + 2 * (U - (V + 1)) by omega]; ring
              · rw [show 2 * U - (1 + 2 * V + 1) = 2 * (U - (V + 1)) by omega]; ring
              · rw [show 1 + 2 * U - 2 * V = 1 + 2 * (U - V) by omega]; ring
              · rw [show 1 + 2 * U - (2 * V + 1) = 2 * (U - V) by omega]; ring
              · rw [show 1 + 2 * U - (1 + 2 * V) = 2 * (U - V) by omega]; ring
              · rw [show 1 + 2 * U - (1 + 2 * V + 1) = 1 + 2 * (U - (V + 1)) by omega]; ring
  let stepW : Bool → Bool → Word × Bool → Word × Bool :=
    fun b1 b2 st => (xor (xor b1 b2) st.2 :: st.1, (!b1 && (b2 || st.2)) || (b2 && st.2))
  let encSt : Word × Bool → Val := fun st => .cons (wordToVal st.1) (boolToVal st.2)
  have hst : ∀ b1 b2 st,
      natSubBStep (.cons (boolToVal b1) (.cons (boolToVal b2) (encSt st))) = encSt (stepW b1 b2 st) := by
    intro b1 b2 ⟨out, br⟩
    cases b1 <;> cases b2 <;> cases br <;> rfl
  dsimp only [valNatSubB, natToVal, encSt, valFst, valSnd, boolToVal]
  have hinit : (Val.nil.cons Val.nil) = .cons (wordToVal []) (boolToVal false) := rfl
  have hinit2 : (Val.cons (wordToVal []) (boolToVal false)) = encSt ([], false) := rfl
  have hz := valBitZipFold_word encSt stepW natSubBStep hst (natBits a) (natBits b) ([], false)
  rw [hinit, hinit2, hz]
  dsimp only [encSt, valFst, valSnd, boolToVal]
  have hs := hspec (natBits a) (natBits b) [] false
  simp only [SanthanamMA1LowerBound.wordToNat, wordToNat_natBits, List.length_nil, Nat.pow_zero,
    Nat.one_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hs
  cases hbr : (wordBitZipFold stepW (natBits a) (natBits b) ([], false)).2 with
  | false =>
      dsimp only
      have hsr : valStripHeadFalse (wordToVal (wordBitZipFold stepW (natBits a) (natBits b) ([], false)).1) =
          valWordToNat (valRev (wordToVal (wordBitZipFold stepW (natBits a) (natBits b) ([], false)).1)) := by
        dsimp only [valWordToNat]
        rw [valRev_word, valRev_word, List.reverse_reverse]
      rw [hsr, valRev_word, valWordToNat_word, hs.2 hbr]
      simp [SanthanamMA1LowerBound.wordToNat]
      rfl
  | true =>
      dsimp only
      have hge : ¬ (b ≤ a) := by
        intro hle
        have hfalse := hs.1.mpr hle
        rw [hbr] at hfalse; cases hfalse
      have hsub : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hge)
      change Val.nil = wordToVal (natBits (a - b))
      rw [hsub]
      exact natToVal_zero.symm

private theorem valXorB_bool_shape (q : Val) : valXorB q = .nil ∨ valXorB q = valTrue := by
  dsimp only [valXorB]
  cases valFst q <;> cases valSnd q <;> simp [valTrue, boolToVal]

private theorem natSubBStep_bits_and_len (a : Val) :
    let out := valFst (natSubBStep a)
    (valIsBits (valFst (valSnd (valSnd a))) → valIsBits out) ∧
      valSpineLen out ≤ valSpineLen (valFst (valSnd (valSnd a))) + 1 := by
  have hshape := valXorB_bool_shape (.cons (valXorB (.cons (valFst a) (valFst (valSnd a))))
    (valSnd (valSnd (valSnd a))))
  dsimp only [natSubBStep, valFst, valSnd] at hshape ⊢
  refine ⟨fun h => ⟨?_, h⟩, by simp [valSpineLen]; omega⟩
  rcases hshape with hb | hb <;> rw [hb] <;> simp [valIsBits, valTrue, boolToVal, encSize]

private theorem valNatSub_bits_and_len (a b : Val) :
    valIsBits (valNatSubB a b) ∧ valSpineLen (valNatSubB a b) ≤ max (valSpineLen a) (valSpineLen b) := by
  have h1 : ∀ (u v cur : Val), valIsBits (valFst cur) →
      let st := valFoldAux
        (fun x => let ac := valFst (valSnd x); .cons (valSnd (valFst ac))
          (natSubBStep (.cons (valFst x) (.cons (valFst (valFst ac)) (valSnd ac)))))
        u (.cons v cur) .nil
      valIsBits (valFst (valSnd st)) ∧
        valSpineLen (valFst (valSnd st)) ≤ valSpineLen u + valSpineLen (valFst cur) := by
    intro u; induction u with
    | nil => intro v cur hc; simp [valFoldAux, valFst, valSnd, valSpineLen]; exact hc
    | cons h t _ iht =>
        intro v cur hc
        have hs := natSubBStep_bits_and_len (.cons h (.cons (valFst v) cur))
        have hs2 : valSpineLen (valFst (natSubBStep (.cons h (.cons (valFst v) cur)))) ≤
            valSpineLen (valFst cur) + 1 := hs.2
        have hstep : valFoldAux
            (fun x => let ac := valFst (valSnd x); .cons (valSnd (valFst ac))
              (natSubBStep (.cons (valFst x) (.cons (valFst (valFst ac)) (valSnd ac)))))
            (.cons h t) (.cons v cur) .nil =
          valFoldAux
            (fun x => let ac := valFst (valSnd x); .cons (valSnd (valFst ac))
              (natSubBStep (.cons (valFst x) (.cons (valFst (valFst ac)) (valSnd ac)))))
            t (.cons (valSnd v) (natSubBStep (.cons h (.cons (valFst v) cur)))) .nil := rfl
        rw [hstep]
        have ih := iht (valSnd v) (natSubBStep (.cons h (.cons (valFst v) cur))) (hs.1 hc)
        refine ⟨ih.1, le_trans ih.2 ?_⟩
        simp only [valSpineLen]
        omega
  have h2 : ∀ (v cur : Val), valIsBits (valFst cur) →
      let res := valFoldAux (fun x => natSubBStep (.cons .nil (.cons (valFst x) (valFst (valSnd x)))))
        v cur .nil
      valIsBits (valFst res) ∧ valSpineLen (valFst res) ≤ valSpineLen v + valSpineLen (valFst cur) := by
    intro v; induction v with
    | nil => intro cur hc; simp [valFoldAux, valSpineLen]; exact hc
    | cons h t _ iht =>
        intro cur hc
        have hs := natSubBStep_bits_and_len (.cons .nil (.cons h cur))
        have hs2 : valSpineLen (valFst (natSubBStep (.cons .nil (.cons h cur)))) ≤
            valSpineLen (valFst cur) + 1 := hs.2
        have hstep : valFoldAux (fun x => natSubBStep (.cons .nil (.cons (valFst x) (valFst (valSnd x)))))
            (.cons h t) cur .nil =
          valFoldAux (fun x => natSubBStep (.cons .nil (.cons (valFst x) (valFst (valSnd x)))))
            t (natSubBStep (.cons .nil (.cons h cur))) .nil := rfl
        rw [hstep]
        have ih := iht (natSubBStep (.cons .nil (.cons h cur))) (hs.1 hc)
        refine ⟨ih.1, le_trans ih.2 ?_⟩
        simp only [valSpineLen]
        omega
  have hzip : ∀ (u v cur : Val), valIsBits (valFst cur) →
      valIsBits (valFst (valBitZipFold natSubBStep u v cur)) ∧
        valSpineLen (valFst (valBitZipFold natSubBStep u v cur)) ≤
          max (valSpineLen u) (valSpineLen v) + valSpineLen (valFst cur) := by
    intro u; induction u with
    | nil =>
        intro v cur hc
        have hr := h2 v cur hc
        have hzip_nil : valBitZipFold natSubBStep .nil v cur =
            valFoldAux (fun x => natSubBStep (.cons .nil (.cons (valFst x) (valFst (valSnd x))))) v cur .nil := rfl
        rw [hzip_nil]
        exact ⟨hr.1, le_trans hr.2 (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
    | cons h t _ iht =>
        intro v cur hc
        have hs := natSubBStep_bits_and_len (.cons h (.cons (valFst v) cur))
        have hs2 : valSpineLen (valFst (natSubBStep (.cons h (.cons (valFst v) cur)))) ≤
            valSpineLen (valFst cur) + 1 := hs.2
        have hzip_eq : valBitZipFold natSubBStep (.cons h t) v cur =
            valBitZipFold natSubBStep t (valSnd v) (natSubBStep (.cons h (.cons (valFst v) cur))) := rfl
        rw [hzip_eq]
        have ih := iht (valSnd v) (natSubBStep (.cons h (.cons (valFst v) cur))) (hs.1 hc)
        refine ⟨ih.1, le_trans ih.2 ?_⟩
        have hvs : valSpineLen (valSnd v) ≤ valSpineLen v - 1 := by
          cases v with | nil => simp [valSnd, valSpineLen] | cons _ _ => simp [valSnd, valSpineLen]
        simp only [valSpineLen, Nat.max_def]
        split <;> split <;> omega
  have hz := hzip a b (.cons .nil .nil) trivial
  dsimp only [valNatSubB]
  cases hst : valSnd (valBitZipFold natSubBStep a b (.cons .nil .nil)) with
  | nil =>
      dsimp only
      have hs := valIsBits_valStripHeadFalse_and_len _ hz.1
      refine ⟨hs.1, le_trans hs.2 ?_⟩
      simpa [valFst, valSpineLen] using hz.2
  | cons _ _ =>
      dsimp only
      exact ⟨trivial, by simp [valSpineLen]⟩

/-- Compute `natToVal (ValiantPermanentSelfReduce.intToModNat (2 ^ B) z)` from `u = unaryVal B`,
`twoPow = valPow2Nat u`, and `zVal = intToVal z`. -/
def valIntToModPow2 (u twoPow zVal : Val) : Val :=
  let r := valNatModPow2 u (valSnd zVal)
  match valFst zVal with
  | .nil => r
  | .cons _ _ =>
      match r with
      | .nil => .nil
      | .cons _ _ => valNatSubB twoPow r

/-- `valIntToModPow2 (unaryVal B) (natToVal (2 ^ B)) (intToVal z)` equals `intToModNat (2 ^ B) z`. -/
theorem valIntToModPow2_spec (B : Nat) (z : ℤ) :
    valIntToModPow2 (unaryVal B) (natToVal (2 ^ B)) (intToVal z) =
      natToVal (ValiantPermanentSelfReduce.intToModNat (2 ^ B) z) := by
  have h2B : 0 < 2 ^ B := Nat.pow_pos (by decide)
  dsimp only [valIntToModPow2, intToVal, valFst, valSnd, ValiantPermanentSelfReduce.intToModNat]
  rw [valNatModPow2_nat]
  by_cases hz : z < 0
  · simp only [hz, decide_true, boolToVal]
    have hnonneg : 0 ≤ z % ((2 ^ B : Nat) : ℤ) := Int.emod_nonneg z (by exact_mod_cast h2B.ne')
    have habs : z = -(z.natAbs : ℤ) := by omega
    have hmod_lt : z.natAbs % 2 ^ B < 2 ^ B := Nat.mod_lt _ h2B
    cases hrem : z.natAbs % 2 ^ B with
    | zero =>
        rw [natToVal_zero]
        have hdvd : ((2 ^ B : Nat) : ℤ) ∣ z := by
          rw [habs, Int.dvd_neg]
          exact_mod_cast Nat.dvd_of_mod_eq_zero hrem
        have hz0 : z % ((2 ^ B : Nat) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
        dsimp only
        rw [hz0, Int.toNat_zero, natToVal_zero]
    | succ r' =>
        have hne : natToVal (r' + 1) ≠ .nil := by
          have hb := natBits_pos (Nat.succ_pos r')
          simp [natToVal, hb, wordToVal]
        cases hval : natToVal (r' + 1) with
        | nil => exact absurd hval hne
        | cons _ _ =>
            dsimp only
            rw [← hval, valNatSubB_nat]
            congr 1
            have hzmod : z % ((2 ^ B : Nat) : ℤ) = ((2 ^ B - (r' + 1) : Nat) : ℤ) := by
              set M := 2 ^ B
              set n := z.natAbs
              set q := n / M
              have hdiv : M * q + n % M = n := Nat.div_add_mod n M
              have hq : n = M * q + (r' + 1) := by omega
              have hle : r' + 1 ≤ M := by omega
              have hz_eq : z = (M : ℤ) * (-(q : ℤ) - 1) + ((M - (r' + 1) : Nat) : ℤ) := by
                have hcast : ((M - (r' + 1) : Nat) : ℤ) = (M : ℤ) - ((r' + 1 : Nat) : ℤ) := by omega
                have hn : (n : ℤ) = (M : ℤ) * (q : ℤ) + ((r' + 1 : Nat) : ℤ) := by exact_mod_cast hq
                have habs' : z = -(n : ℤ) := habs
                rw [hcast, habs', hn]; ring
              rw [hz_eq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hzmod, Int.toNat_natCast]
  · simp only [hz, decide_false, boolToVal]
    have hz0 : 0 ≤ z := by omega
    have hzn : z = (z.natAbs : ℤ) := by omega
    have hzmod : z % ((2 ^ B : Nat) : ℤ) = ((z.natAbs % 2 ^ B : Nat) : ℤ) := by
      have hlt : z.natAbs % 2 ^ B < 2 ^ B := Nat.mod_lt _ h2B
      set q := z.natAbs / 2 ^ B
      set rem := z.natAbs % 2 ^ B
      have hdiv : z.natAbs = 2 ^ B * q + rem := (Nat.div_add_mod z.natAbs (2 ^ B)).symm
      have heq : z = ((2 ^ B : Nat) : ℤ) * (q : ℤ) + (rem : ℤ) := by
        calc z = (z.natAbs : ℤ) := hzn
          _ = ((2 ^ B * q + rem : Nat) : ℤ) := by rw [hdiv]
          _ = ((2 ^ B : Nat) : ℤ) * (q : ℤ) + (rem : ℤ) := by push_cast; ring
      rw [heq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hzmod, Int.toNat_natCast]

/-- `valIntToModPow2` satisfies `valIsBits` and bounded spine length whenever
`valSpineLen twoPow ≤ valSpineLen u + 1`. -/
theorem valIntToModPow2_bits_and_len (u twoPow zVal : Val)
    (htp : valSpineLen twoPow ≤ valSpineLen u + 1) :
    valIsBits (valIntToModPow2 u twoPow zVal) ∧
      valSpineLen (valIntToModPow2 u twoPow zVal) ≤ valSpineLen u + 1 := by
  have hm := valNatModPow2_bits_and_len u (valSnd zVal)
  dsimp only [valIntToModPow2]
  cases hfz : valFst zVal with
  | nil => dsimp only; exact ⟨hm.1, by omega⟩
  | cons _ _ =>
      dsimp only
      cases hmv : valNatModPow2 u (valSnd zVal) with
      | nil => exact ⟨trivial, by simp [valSpineLen]⟩
      | cons _ _ =>
          have hs := valNatSub_bits_and_len twoPow (valNatModPow2 u (valSnd zVal))
          rw [hmv] at hs hm
          exact ⟨hs.1, le_trans hs.2 (Nat.max_le.mpr ⟨htp, by omega⟩)⟩

/-- `valIntToModPow2` is `ValPolyComp` on triples `.cons u (.cons twoPow zVal)`. -/
theorem vp_valIntToModPow2 :
    ValPolyComp (fun a => valIntToModPow2 (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have h1 : ValPolyComp (fun a => valNatModPow2 (valFst a) (valSnd (valSnd (valSnd a)))) :=
    vp_map2 vp_valNatModPow2 vp_fst (vp_sndOf vp_t2)
  unfold valIntToModPow2
  exact vp_let h1
    (vp_ite (vp_fstOf vp_t3)
      (vp_ite vp_fst (vp_map2 vp_valNatSubB (vp_fstOf vp_t2) vp_fst) (vp_const .nil))
      vp_fst)

private def divModStep (a : Val) : Val :=
  let bit := valFst a
  let acc := valFst (valSnd a)
  let d := valSnd (valSnd a)
  let qRev := valFst acc
  let rem := valSnd acc
  let doubled := valNatAdd (.cons rem rem)
  let rem2 := match bit with | .nil => doubled | .cons _ _ => valNatAdd (.cons doubled (natToVal 1))
  match valNatLe (.cons d rem2) with
  | .nil => .cons (.cons .nil qRev) rem2
  | .cons _ _ => .cons (.cons valTrue qRev) (valNatSubB rem2 d)

private theorem vp_divModStep : ValPolyComp divModStep :=
  vp_let (vp_map2 vp_valNatAdd (vp_sndOf vp_p2) (vp_sndOf vp_p2))
    (vp_let (vp_ite (vp_fstOf vp_snd) (vp_map2 vp_valNatAdd vp_fst (vp_const (natToVal 1))) vp_fst)
      (vp_let (vp_map2 vp_valNatLe (vp_sndOf vp_t3) vp_fst)
        (vp_ite vp_fst
          (vp_pair (vp_pair (vp_const valTrue) (vp_fstOf (vp_fstOf vp_t4)))
            (vp_map2 vp_valNatSubB (vp_fstOf vp_snd) (vp_sndOf vp_t4)))
          (vp_pair (vp_pair (vp_const .nil) (vp_fstOf (vp_fstOf vp_t4))) (vp_fstOf vp_snd)))))

/-- Binary Euclidean division & remainder: returns `.cons (natToVal (a / d)) (natToVal (a % d))` when `d > 0`. -/
def valNatDivMod (a d : Val) : Val :=
  let st := valFoldAux divModStep (valRev a) (.cons .nil .nil) d
  .cons (valWordToNat (valFst st)) (valSnd st)

/-- `valNatDivMod (natToVal a) (natToVal d) = .cons (natToVal (a / d)) (natToVal (a % d))` for `0 < d`. -/
theorem valNatDivMod_nat (a : Nat) {d : Nat} (hd : 0 < d) :
    valNatDivMod (natToVal a) (natToVal d) = .cons (natToVal (a / d)) (natToVal (a % d)) := by
  have hgen : ∀ (ws : Word) (qBits : Word) (r : Nat), r < d →
      ∃ qOut rOut,
        valFoldAux divModStep (wordToVal ws) (.cons (wordToVal qBits) (natToVal r)) (natToVal d) =
          .cons (wordToVal qOut) (natToVal rOut) ∧
        rOut < d ∧
        SanthanamMA1LowerBound.wordToNat qOut * d + rOut =
          SanthanamMA1LowerBound.wordToNat qBits * (2 ^ ws.length * d) +
            (2 ^ ws.length * r + SanthanamMA1LowerBound.wordToNat ws.reverse) := by
    intro ws; induction ws with
    | nil =>
        intro qBits r hr
        refine ⟨qBits, r, by simp [wordToVal, valFoldAux], hr, ?_⟩
        simp [SanthanamMA1LowerBound.wordToNat]
    | cons b bs ih =>
        intro qBits r hr
        dsimp only [wordToVal, valFoldAux]
        let r2 := 2 * r + if b then 1 else 0
        have hr2_eq : (match boolToVal b with
            | .nil => valNatAdd (.cons (natToVal r) (natToVal r))
            | .cons _ _ => valNatAdd (.cons (valNatAdd (.cons (natToVal r) (natToVal r))) (natToVal 1))) =
              natToVal r2 := by
          cases b
          · dsimp only [boolToVal, r2]
            rw [valNatAdd_nat]; congr 1; simp; omega
          · dsimp only [boolToVal, r2]
            rw [valNatAdd_nat, valNatAdd_nat]; congr 1; simp; omega
        have hstep : divModStep (.cons (boolToVal b) (.cons (.cons (wordToVal qBits) (natToVal r)) (natToVal d))) =
            if d ≤ r2 then .cons (wordToVal (true :: qBits)) (natToVal (r2 - d))
            else .cons (wordToVal (false :: qBits)) (natToVal r2) := by
          dsimp only [divModStep, valFst, valSnd]
          rw [hr2_eq, valNatLe_nat]
          by_cases hle : d ≤ r2
          · simp only [hle, decide_true, boolToVal, valTrue]
            rw [valNatSubB_nat]; rfl
          · simp only [hle, decide_false, boolToVal]
            rfl
        rw [hstep]
        have hword_rev : SanthanamMA1LowerBound.wordToNat (bs.reverse ++ [b]) =
            SanthanamMA1LowerBound.wordToNat bs.reverse + 2 ^ bs.length * (if b then 1 else 0) := by
          have hcat : ∀ (u v : Word),
              SanthanamMA1LowerBound.wordToNat (u ++ v) =
                SanthanamMA1LowerBound.wordToNat u + 2 ^ u.length * SanthanamMA1LowerBound.wordToNat v := by
            intro u v; induction u with
            | nil => simp [SanthanamMA1LowerBound.wordToNat]
            | cons x xs ihu =>
                simp only [List.cons_append, SanthanamMA1LowerBound.wordToNat, List.length_cons, Nat.pow_succ, ihu]
                cases x <;> simp <;> ring
          rw [hcat, List.length_reverse]
          cases b <;> simp [SanthanamMA1LowerBound.wordToNat]
        by_cases hle : d ≤ r2
        · simp only [hle, ↓reduceIte]
          have hlt2 : r2 - d < d := by
            dsimp only [r2] at hle ⊢
            cases b <;> simp at hle ⊢ <;> omega
          obtain ⟨qOut, rOut, hst, hrlt, heq⟩ := ih (true :: qBits) (r2 - d) hlt2
          refine ⟨qOut, rOut, hst, hrlt, ?_⟩
          rw [heq]
          have hqb : SanthanamMA1LowerBound.wordToNat (true :: qBits) =
              1 + 2 * SanthanamMA1LowerBound.wordToNat qBits := by
            simp [SanthanamMA1LowerBound.wordToNat]
          rw [hqb, List.length_cons, List.reverse_cons, hword_rev, Nat.pow_succ]
          have hdiff : r2 - d + d = r2 := Nat.sub_add_cancel hle
          have hmul : 2 ^ bs.length * (r2 - d) + 2 ^ bs.length * d = 2 ^ bs.length * r2 := by
            rw [← Nat.mul_add, hdiff]
          set P := 2 ^ bs.length
          set Q := SanthanamMA1LowerBound.wordToNat qBits
          set W := SanthanamMA1LowerBound.wordToNat bs.reverse
          dsimp only [r2] at hmul
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero] at hmul ⊢
              calc (1 + 2 * Q) * (P * d) + (P * (2 * r - d) + W)
                  = 2 * Q * (P * d) + ((P * (2 * r - d) + P * d) + W) := by ring
                _ = 2 * Q * (P * d) + (P * (2 * r) + W) := by rw [hmul]
                _ = Q * (P * 2 * d) + (P * 2 * r + (W + 0)) := by ring
          | true =>
              simp only [↓reduceIte, Nat.mul_one] at hmul ⊢
              calc (1 + 2 * Q) * (P * d) + (P * (2 * r + 1 - d) + W)
                  = 2 * Q * (P * d) + ((P * (2 * r + 1 - d) + P * d) + W) := by ring
                _ = 2 * Q * (P * d) + (P * (2 * r + 1) + W) := by rw [hmul]
                _ = Q * (P * 2 * d) + (P * 2 * r + (W + P)) := by ring
        · simp only [hle, ↓reduceIte]
          obtain ⟨qOut, rOut, hst, hrlt, heq⟩ := ih (false :: qBits) r2 (by dsimp [r2]; omega)
          refine ⟨qOut, rOut, hst, hrlt, ?_⟩
          rw [heq]
          have hqb : SanthanamMA1LowerBound.wordToNat (false :: qBits) =
              2 * SanthanamMA1LowerBound.wordToNat qBits := by
            simp [SanthanamMA1LowerBound.wordToNat]
          rw [hqb, List.length_cons, List.reverse_cons, hword_rev, Nat.pow_succ]
          dsimp only [r2]
          cases b <;> simp <;> ring
  have hz := hgen (natBits a).reverse [] 0 hd
  obtain ⟨qOut, rOut, hst, hrlt, heq⟩ := hz
  simp only [SanthanamMA1LowerBound.wordToNat, Nat.zero_mul, Nat.mul_zero, Nat.zero_add,
    List.reverse_reverse, wordToNat_natBits] at heq
  have hdiv : SanthanamMA1LowerBound.wordToNat qOut = a / d ∧ rOut = a % d := by
    have hdm : (a / d) * d + a % d = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a d
    have hmod_lt : a % d < d := Nat.mod_lt a hd
    have hq_eq : SanthanamMA1LowerBound.wordToNat qOut = a / d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (SanthanamMA1LowerBound.wordToNat qOut + 1) * d ≤ (a / d) * d :=
          Nat.mul_le_mul_right d hlt
        have hex : (SanthanamMA1LowerBound.wordToNat qOut + 1) * d =
            SanthanamMA1LowerBound.wordToNat qOut * d + d := by ring
        omega
      · have hmul : (a / d + 1) * d ≤ SanthanamMA1LowerBound.wordToNat qOut * d :=
          Nat.mul_le_mul_right d hgt
        have hex : (a / d + 1) * d = (a / d) * d + d := by ring
        omega
    rw [hq_eq] at heq
    exact ⟨hq_eq, by omega⟩
  dsimp only [valNatDivMod]
  rw [show valRev (natToVal a) = wordToVal (natBits a).reverse from valRev_word _]
  have h0 : valFoldAux divModStep (wordToVal (natBits a).reverse) (.cons .nil .nil) (natToVal d) =
      valFoldAux divModStep (wordToVal (natBits a).reverse) (.cons (wordToVal []) (natToVal 0)) (natToVal d) := by
    rw [natToVal_zero]; rfl
  rw [h0, hst]
  dsimp only [valFst, valSnd]
  rw [valWordToNat_word, hdiv.1, hdiv.2]

private theorem valNatAdd_bits_and_len_one (x : Val) :
    valIsBits (valNatAdd (.cons x (natToVal 1))) ∧
      valSpineLen (valNatAdd (.cons x (natToVal 1))) ≤ valSpineLen x + 2 := by
  have h := valNatAdd_bits_and_len x (natToVal 1)
  rw [valSpineLen_natToVal_one] at h
  have hmx : max (valSpineLen x) 1 ≤ valSpineLen x + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
  exact ⟨h.1, by omega⟩

private theorem valNatDivMod_rem2_step (h rem : Val) :
    let doubled := valNatAdd (.cons rem rem)
    let rem2 := match h with | .nil => doubled | .cons _ _ => valNatAdd (.cons doubled (natToVal 1))
    valIsBits rem2 ∧ valSpineLen rem2 ≤ valSpineLen rem + 3 := by
  have hdoub := valNatAdd_bits_and_len rem rem
  simp only [max_self] at hdoub
  cases h with
  | nil => dsimp only; exact ⟨hdoub.1, by omega⟩
  | cons _ _ =>
      dsimp only
      have h1 := valNatAdd_bits_and_len_one (valNatAdd (.cons rem rem))
      exact ⟨h1.1, by omega⟩

/-- `valNatDivMod` is `ValPolyComp` on pairs `.cons a d`. -/
theorem vp_valNatDivMod : ValPolyComp (fun p => valNatDivMod (valFst p) (valSnd p)) := by
  have hbd_step : ∀ (ys qRev rem d : Val), valIsBits rem → ∀ (M : Nat),
      encSize qRev + 4 * valSpineLen ys +
        4 * (max (valSpineLen rem) (valSpineLen d) + 3 * valSpineLen ys) + 16 ≤ M →
      valFoldBound divModStep ys (.cons qRev rem) d M := by
    intro ys; induction ys with
    | nil =>
        intro qRev rem d hr M hM
        have hrsz := encSize_of_valIsBits hr
        simp only [valFoldBound, encSize] at hM ⊢; omega
    | cons h t _ iht =>
        intro qRev rem d hr M hM
        have hrsz := encSize_of_valIsBits hr
        refine ⟨by simp only [encSize]; omega, ?_⟩
        cases h with
        | nil =>
            have hrem2 := valNatDivMod_rem2_step .nil rem
            dsimp only at hrem2
            set rem2 := valNatAdd (.cons rem rem)
            dsimp only [divModStep, valFst, valSnd]
            cases valNatLe (.cons d rem2) with
            | nil =>
                apply iht (.cons .nil qRev) rem2 d hrem2.1
                have hmx : max (valSpineLen rem2) (valSpineLen d) ≤
                    max (valSpineLen rem) (valSpineLen d) + 3 :=
                  Nat.max_le.mpr ⟨by have := Nat.le_max_left (valSpineLen rem) (valSpineLen d); omega,
                    by have := Nat.le_max_right (valSpineLen rem) (valSpineLen d); omega⟩
                simp only [valSpineLen, encSize, valTrue, boolToVal] at hM ⊢; omega
            | cons _ _ =>
                have hsub := valNatSub_bits_and_len rem2 d
                apply iht (.cons valTrue qRev) (valNatSubB rem2 d) d hsub.1
                have hmx : max (valSpineLen (valNatSubB rem2 d)) (valSpineLen d) ≤
                    max (valSpineLen rem) (valSpineLen d) + 3 := by
                  have hle1 : valSpineLen (valNatSubB rem2 d) ≤
                      max (valSpineLen rem) (valSpineLen d) + 3 := by
                    refine le_trans hsub.2 (Nat.max_le.mpr ⟨?_, ?_⟩)
                    · have := Nat.le_max_left (valSpineLen rem) (valSpineLen d); omega
                    · have := Nat.le_max_right (valSpineLen rem) (valSpineLen d); omega
                  exact Nat.max_le.mpr ⟨hle1,
                    by have := Nat.le_max_right (valSpineLen rem) (valSpineLen d); omega⟩
                simp only [valSpineLen, encSize, valTrue, boolToVal] at hM ⊢; omega
        | cons a b =>
            have hrem2 := valNatDivMod_rem2_step (.cons a b) rem
            dsimp only at hrem2
            set rem2 := valNatAdd (.cons (valNatAdd (.cons rem rem)) (natToVal 1))
            dsimp only [divModStep, valFst, valSnd]
            cases valNatLe (.cons d rem2) with
            | nil =>
                apply iht (.cons .nil qRev) rem2 d hrem2.1
                have hmx : max (valSpineLen rem2) (valSpineLen d) ≤
                    max (valSpineLen rem) (valSpineLen d) + 3 :=
                  Nat.max_le.mpr ⟨by have := Nat.le_max_left (valSpineLen rem) (valSpineLen d); omega,
                    by have := Nat.le_max_right (valSpineLen rem) (valSpineLen d); omega⟩
                simp only [valSpineLen, encSize, valTrue, boolToVal] at hM ⊢; omega
            | cons _ _ =>
                have hsub := valNatSub_bits_and_len rem2 d
                apply iht (.cons valTrue qRev) (valNatSubB rem2 d) d hsub.1
                have hmx : max (valSpineLen (valNatSubB rem2 d)) (valSpineLen d) ≤
                    max (valSpineLen rem) (valSpineLen d) + 3 := by
                  have hle1 : valSpineLen (valNatSubB rem2 d) ≤
                      max (valSpineLen rem) (valSpineLen d) + 3 := by
                    refine le_trans hsub.2 (Nat.max_le.mpr ⟨?_, ?_⟩)
                    · have := Nat.le_max_left (valSpineLen rem) (valSpineLen d); omega
                    · have := Nat.le_max_right (valSpineLen rem) (valSpineLen d); omega
                  exact Nat.max_le.mpr ⟨hle1,
                    by have := Nat.le_max_right (valSpineLen rem) (valSpineLen d); omega⟩
                simp only [valSpineLen, encSize, valTrue, boolToVal] at hM ⊢; omega
  have hbd : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound divModStep x ac ct (cM * (encSize (.cons x (.cons ac ct))) ^ kM) := by
    refine ⟨64, 1, by decide, fun x ac ct => ?_⟩
    cases x with
    | nil => simp only [valFoldBound, encSize, Nat.pow_one]; omega
    | cons h t =>
        refine ⟨by simp only [encSize, Nat.pow_one]; omega, ?_⟩
        cases ac with
        | nil =>
            have htlen := valSpineLen_le_encSize t
            have hdlen := valSpineLen_le_encSize ct
            have h0 : valSpineLen (Val.nil) = 0 := rfl
            cases h with
            | nil =>
                have hrem2 := valNatDivMod_rem2_step .nil .nil
                dsimp only at hrem2
                set rem2 := valNatAdd (.cons .nil .nil)
                dsimp only [divModStep, valFst, valSnd]
                cases valNatLe (.cons ct rem2) with
                | nil =>
                    apply hbd_step t (.cons .nil .nil) rem2 ct hrem2.1
                    have hmx : max (valSpineLen rem2) (valSpineLen ct) ≤ valSpineLen ct + 3 :=
                      Nat.max_le.mpr ⟨by omega, by omega⟩
                    simp only [encSize, Nat.pow_one] at htlen hdlen hmx ⊢; omega
                | cons _ _ =>
                    have hsub := valNatSub_bits_and_len rem2 ct
                    apply hbd_step t (.cons valTrue .nil) (valNatSubB rem2 ct) ct hsub.1
                    have hmx : max (valSpineLen (valNatSubB rem2 ct)) (valSpineLen ct) ≤ valSpineLen ct + 3 :=
                      Nat.max_le.mpr ⟨le_trans hsub.2 (Nat.max_le.mpr ⟨by omega, by omega⟩), by omega⟩
                    simp only [encSize, valTrue, boolToVal, Nat.pow_one] at htlen hdlen hmx ⊢; omega
            | cons a b =>
                have hrem2 := valNatDivMod_rem2_step (.cons a b) .nil
                dsimp only at hrem2
                set rem2 := valNatAdd (.cons (valNatAdd (.cons .nil .nil)) (natToVal 1))
                dsimp only [divModStep, valFst, valSnd]
                cases valNatLe (.cons ct rem2) with
                | nil =>
                    apply hbd_step t (.cons .nil .nil) rem2 ct hrem2.1
                    have hmx : max (valSpineLen rem2) (valSpineLen ct) ≤ valSpineLen ct + 3 :=
                      Nat.max_le.mpr ⟨by omega, by omega⟩
                    simp only [encSize, Nat.pow_one] at htlen hdlen hmx ⊢; omega
                | cons _ _ =>
                    have hsub := valNatSub_bits_and_len rem2 ct
                    apply hbd_step t (.cons valTrue .nil) (valNatSubB rem2 ct) ct hsub.1
                    have hmx : max (valSpineLen (valNatSubB rem2 ct)) (valSpineLen ct) ≤ valSpineLen ct + 3 :=
                      Nat.max_le.mpr ⟨le_trans hsub.2 (Nat.max_le.mpr ⟨by omega, by omega⟩), by omega⟩
                    simp only [encSize, valTrue, boolToVal, Nat.pow_one] at htlen hdlen hmx ⊢; omega
        | cons q0 r0 =>
            have hr0 := valSpineLen_le_encSize r0
            have htlen := valSpineLen_le_encSize t
            have hdlen := valSpineLen_le_encSize ct
            have hmax0 : max (valSpineLen r0) (valSpineLen ct) ≤ encSize r0 + encSize ct :=
              Nat.max_le.mpr ⟨by omega, by omega⟩
            cases h with
            | nil =>
                have hrem2 := valNatDivMod_rem2_step .nil r0
                dsimp only at hrem2
                set rem2 := valNatAdd (.cons r0 r0)
                dsimp only [divModStep, valFst, valSnd]
                cases valNatLe (.cons ct rem2) with
                | nil =>
                    apply hbd_step t (.cons .nil q0) rem2 ct hrem2.1
                    have hmx : max (valSpineLen rem2) (valSpineLen ct) ≤
                        max (valSpineLen r0) (valSpineLen ct) + 3 :=
                      Nat.max_le.mpr ⟨by have := Nat.le_max_left (valSpineLen r0) (valSpineLen ct); omega,
                        by have := Nat.le_max_right (valSpineLen r0) (valSpineLen ct); omega⟩
                    simp only [encSize, Nat.pow_one] at hr0 htlen hdlen hmax0 hmx ⊢; omega
                | cons _ _ =>
                    have hsub := valNatSub_bits_and_len rem2 ct
                    apply hbd_step t (.cons valTrue q0) (valNatSubB rem2 ct) ct hsub.1
                    have hmx : max (valSpineLen (valNatSubB rem2 ct)) (valSpineLen ct) ≤
                        max (valSpineLen r0) (valSpineLen ct) + 3 :=
                      Nat.max_le.mpr ⟨le_trans hsub.2 (Nat.max_le.mpr ⟨
                        by have := Nat.le_max_left (valSpineLen r0) (valSpineLen ct); omega,
                        by have := Nat.le_max_right (valSpineLen r0) (valSpineLen ct); omega⟩),
                        by have := Nat.le_max_right (valSpineLen r0) (valSpineLen ct); omega⟩
                    simp only [encSize, valTrue, boolToVal, Nat.pow_one] at hr0 htlen hdlen hmax0 hmx ⊢; omega
            | cons a b =>
                have hrem2 := valNatDivMod_rem2_step (.cons a b) r0
                dsimp only at hrem2
                set rem2 := valNatAdd (.cons (valNatAdd (.cons r0 r0)) (natToVal 1))
                dsimp only [divModStep, valFst, valSnd]
                cases valNatLe (.cons ct rem2) with
                | nil =>
                    apply hbd_step t (.cons .nil q0) rem2 ct hrem2.1
                    have hmx : max (valSpineLen rem2) (valSpineLen ct) ≤
                        max (valSpineLen r0) (valSpineLen ct) + 3 :=
                      Nat.max_le.mpr ⟨by have := Nat.le_max_left (valSpineLen r0) (valSpineLen ct); omega,
                        by have := Nat.le_max_right (valSpineLen r0) (valSpineLen ct); omega⟩
                    simp only [encSize, Nat.pow_one] at hr0 htlen hdlen hmax0 hmx ⊢; omega
                | cons _ _ =>
                    have hsub := valNatSub_bits_and_len rem2 ct
                    apply hbd_step t (.cons valTrue q0) (valNatSubB rem2 ct) ct hsub.1
                    have hmx : max (valSpineLen (valNatSubB rem2 ct)) (valSpineLen ct) ≤
                        max (valSpineLen r0) (valSpineLen ct) + 3 :=
                      Nat.max_le.mpr ⟨le_trans hsub.2 (Nat.max_le.mpr ⟨
                        by have := Nat.le_max_left (valSpineLen r0) (valSpineLen ct); omega,
                        by have := Nat.le_max_right (valSpineLen r0) (valSpineLen ct); omega⟩),
                        by have := Nat.le_max_right (valSpineLen r0) (valSpineLen ct); omega⟩
                    simp only [encSize, valTrue, boolToVal, Nat.pow_one] at hr0 htlen hdlen hmax0 hmx ⊢; omega
  let fn : Val → Val := fun a => match a with
    | .cons xs (.cons acc ctx) => valFoldAux divModStep xs acc ctx
    | _ => .nil
  have hfn : ValPolyComp fn := valPolyComp_fold vp_divModStep hbd
  have hcomp := vp_comp (vp_pair (vp_comp vp_valWordToNat vp_fst) vp_snd)
    (vp_comp hfn (vp_pair (vp_comp vp_valRev vp_fst) (vp_pair (vp_const (.cons .nil .nil)) vp_snd)))
  unfold valNatDivMod
  exact hcomp

end NatDivModAndPow2

/-! ## Section 3: Integer Algebraic Gate and Circuit Codecs in `ValPolyComp` -/

section CircuitCodecs

private theorem encSize_valEncodeNatBin_le (v : Val) :
    encSize (valEncodeNatBin v) ≤ 4 * valSpineLen v + encSize v + 4 := by
  dsimp only [valEncodeNatBin, valFrameWord]
  have hrep : valReplicateBy v valTrue = wordToVal (List.replicate (valSpineLen v) true) :=
    valReplicateBy_bool v true
  rw [hrep]
  have ha := encSize_valAppend_le (wordToVal (List.replicate (valSpineLen v) true)) (.cons .nil v)
  have hlen : encSize (wordToVal (List.replicate (valSpineLen v) true)) ≤ 4 * valSpineLen v + 1 :=
    le_trans (encSize_wordToVal _) (by simp)
  simp only [encSize] at ha hlen ⊢
  omega

private theorem encSize_valEncodeIntBin_le (v : Val) :
    encSize (valEncodeIntBin v) ≤ 6 * encSize v + 6 := by
  dsimp only [valEncodeIntBin]
  have hn := encSize_valEncodeNatBin_le (valSnd v)
  have hsp := valSpineLen_le_encSize (valSnd v)
  have hf : encSize (valFst v) ≤ encSize v := by
    cases v with | nil => simp [valFst, encSize] | cons a b => simp only [valFst, encSize]; omega
  have hs : encSize (valSnd v) ≤ encSize v := by
    cases v with | nil => simp [valSnd, encSize] | cons a b => simp only [valSnd, encSize]; omega
  simp only [encSize] at hn hsp hf hs ⊢
  omega

/-- Encode an `algGateToVal g` value to `wordToVal (SchwartzZippelPIT.encodeAlgGateInt g)`. -/
def valEncodeAlgGateInt (g : Val) : Val :=
  match valFst g with
  | .nil => valAppend (wordToVal [false, false]) (valEncodeIntBin (valSnd g))
  | .cons _ _ =>
      match valSnd (valFst g) with
      | .nil => valAppend (wordToVal [false, true]) (valEncodeNatBin (valSnd g))
      | .cons _ _ =>
          match valSnd (valSnd (valFst g)) with
          | .nil => valAppend (wordToVal [true, false])
              (valAppend (valEncodeNatBin (valFst (valSnd g))) (valEncodeNatBin (valSnd (valSnd g))))
          | .cons _ _ => valAppend (wordToVal [true, true])
              (valAppend (valEncodeNatBin (valFst (valSnd g))) (valEncodeNatBin (valSnd (valSnd g))))

/-- `valEncodeAlgGateInt (algGateToVal g) = wordToVal (SchwartzZippelPIT.encodeAlgGateInt g)`. -/
theorem valEncodeAlgGateInt_eq {n : Nat} (g : IdealProofSystem.AlgGate ℤ n) :
    valEncodeAlgGateInt (algGateToVal g) = wordToVal (SchwartzZippelPIT.encodeAlgGateInt g) := by
  cases g with
  | const c =>
      dsimp only [valEncodeAlgGateInt, algGateToVal, valFst, valSnd,
        SchwartzZippelPIT.encodeAlgGateInt]
      rw [valEncodeIntBin_int, valAppend_word]
  | var v =>
      dsimp only [valEncodeAlgGateInt, algGateToVal, valFst, valSnd,
        SchwartzZippelPIT.encodeAlgGateInt]
      rw [valEncodeNatBin_nat, valAppend_word]
  | add i j =>
      dsimp only [valEncodeAlgGateInt, algGateToVal, valFst, valSnd,
        SchwartzZippelPIT.encodeAlgGateInt]
      rw [valEncodeNatBin_nat, valEncodeNatBin_nat, valAppend_word, valAppend_word,
        List.append_assoc]
  | mul i j =>
      dsimp only [valEncodeAlgGateInt, algGateToVal, valFst, valSnd,
        SchwartzZippelPIT.encodeAlgGateInt]
      rw [valEncodeNatBin_nat, valEncodeNatBin_nat, valAppend_word, valAppend_word,
        List.append_assoc]

private theorem encSize_valEncodeAlgGateInt_le (g : Val) :
    encSize (valEncodeAlgGateInt g) ≤ 12 * encSize g + 24 := by
  have hp : encSize (valSnd g) ≤ encSize g := by
    cases g with | nil => simp [valSnd, encSize] | cons a b => simp only [valSnd, encSize]; omega
  have hfp : encSize (valFst (valSnd g)) ≤ encSize (valSnd g) := by
    cases valSnd g with | nil => simp [valFst, encSize] | cons a b => simp only [valFst, encSize]; omega
  have hsp : encSize (valSnd (valSnd g)) ≤ encSize (valSnd g) := by
    cases valSnd g with | nil => simp [valSnd, encSize] | cons a b => simp only [valSnd, encSize]; omega
  have hw00 : encSize (wordToVal [false, false]) ≤ 9 := le_trans (encSize_wordToVal _) (by decide)
  have hw01 : encSize (wordToVal [false, true]) ≤ 9 := le_trans (encSize_wordToVal _) (by decide)
  have hw10 : encSize (wordToVal [true, false]) ≤ 9 := le_trans (encSize_wordToVal _) (by decide)
  have hw11 : encSize (wordToVal [true, true]) ≤ 9 := le_trans (encSize_wordToVal _) (by decide)
  dsimp only [valEncodeAlgGateInt]
  cases hf : valFst g with
  | nil =>
      dsimp only
      have ha := encSize_valAppend_le (wordToVal [false, false]) (valEncodeIntBin (valSnd g))
      have hi := encSize_valEncodeIntBin_le (valSnd g)
      omega
  | cons a b =>
      dsimp only
      rw [show valSnd (a.cons b) = b from rfl]
      cases b with
      | nil =>
          dsimp only
          have hn := encSize_valEncodeNatBin_le (valSnd g)
          have hl := valSpineLen_le_encSize (valSnd g)
          have ha := encSize_valAppend_le (wordToVal [false, true]) (valEncodeNatBin (valSnd g))
          omega
      | cons c d =>
          dsimp only
          rw [show valSnd (c.cons d) = d from rfl]
          have h1 := encSize_valEncodeNatBin_le (valFst (valSnd g))
          have hl1 := valSpineLen_le_encSize (valFst (valSnd g))
          have h2 := encSize_valEncodeNatBin_le (valSnd (valSnd g))
          have hl2 := valSpineLen_le_encSize (valSnd (valSnd g))
          have hargs := encSize_valAppend_le (valEncodeNatBin (valFst (valSnd g)))
            (valEncodeNatBin (valSnd (valSnd g)))
          cases d with
          | nil =>
              dsimp only
              have ha := encSize_valAppend_le (wordToVal [true, false])
                (valAppend (valEncodeNatBin (valFst (valSnd g))) (valEncodeNatBin (valSnd (valSnd g))))
              omega
          | cons e f =>
              dsimp only
              have ha := encSize_valAppend_le (wordToVal [true, true])
                (valAppend (valEncodeNatBin (valFst (valSnd g))) (valEncodeNatBin (valSnd (valSnd g))))
              omega

/-- `valEncodeAlgGateInt` is `ValPolyComp`. -/
theorem vp_valEncodeAlgGateInt : ValPolyComp valEncodeAlgGateInt := by
  have hAddMul : ValPolyComp (fun g =>
      valAppend (valEncodeNatBin (valFst (valSnd g))) (valEncodeNatBin (valSnd (valSnd g)))) :=
    vp_map2 vp_valAppend (vp_comp vp_valEncodeNatBin (vp_fstOf vp_snd))
      (vp_comp vp_valEncodeNatBin (vp_sndOf vp_snd))
  have hMul := vp_map2 vp_valAppend (vp_const (wordToVal [true, true])) hAddMul
  have hAdd := vp_map2 vp_valAppend (vp_const (wordToVal [true, false])) hAddMul
  have hBranch2 := vp_ite (vp_sndOf (vp_sndOf vp_fst)) hMul hAdd
  have hVar := vp_map2 vp_valAppend (vp_const (wordToVal [false, true])) (vp_comp vp_valEncodeNatBin vp_snd)
  have hBranch1 := vp_ite (vp_sndOf vp_fst) hBranch2 hVar
  have hConst := vp_map2 vp_valAppend (vp_const (wordToVal [false, false])) (vp_comp vp_valEncodeIntBin vp_snd)
  have hall := vp_ite vp_fst hBranch1 hConst
  exact (hall : ValPolyComp valEncodeAlgGateInt)

private def encGatesRevStep (a : Val) : Val :=
  valRevAppend (valRev (valEncodeAlgGateInt (valFst a))) (valFst (valSnd a))

private theorem vp_encGatesRevStep : ValPolyComp encGatesRevStep :=
  vp_map2 vp_valRevAppend (vp_comp vp_valRev (vp_comp vp_valEncodeAlgGateInt vp_fst)) vp_p2

/-- Encode `listToVal algGateToVal gs` to `wordToVal (gs.flatMap SchwartzZippelPIT.encodeAlgGateInt)`. -/
def valEncodeAlgGateList (gs : Val) : Val :=
  valFoldAux encGatesRevStep (valRev gs) .nil .nil

/-- `valEncodeAlgGateList (listToVal algGateToVal gs) = wordToVal (gs.flatMap encodeAlgGateInt)`. -/
theorem valEncodeAlgGateList_eq {n : Nat} (gs : List (IdealProofSystem.AlgGate ℤ n)) :
    valEncodeAlgGateList (listToVal algGateToVal gs) =
      wordToVal (gs.flatMap SchwartzZippelPIT.encodeAlgGateInt) := by
  have hgen : ∀ (ys : List (IdealProofSystem.AlgGate ℤ n)) (acc : List Bool),
      valFoldAux encGatesRevStep (listToVal algGateToVal ys) (wordToVal acc) .nil =
        wordToVal (ys.reverse.flatMap SchwartzZippelPIT.encodeAlgGateInt ++ acc) := by
    intro ys; induction ys with
    | nil => intro acc; simp [listToVal, valFoldAux]
    | cons g tl ih =>
        intro acc
        dsimp only [listToVal, valFoldAux]
        have hstep : encGatesRevStep (.cons (algGateToVal g) (.cons (wordToVal acc) .nil)) =
            wordToVal (SchwartzZippelPIT.encodeAlgGateInt g ++ acc) := by
          dsimp only [encGatesRevStep, valFst, valSnd]
          rw [valEncodeAlgGateInt_eq]
          exact valAppend_word _ _
        rw [hstep, ih]
        simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
  dsimp only [valEncodeAlgGateList]
  rw [valRev_list]
  have h0 := hgen gs.reverse []
  rw [List.reverse_reverse, List.append_nil] at h0
  exact h0

/-- `valEncodeAlgGateList` is `ValPolyComp`. -/
theorem vp_valEncodeAlgGateList : ValPolyComp valEncodeAlgGateList := by
  have hsz : ∀ h acc ctx : Val,
      encSize (encGatesRevStep (.cons h (.cons acc ctx))) ≤
        encSize acc + 36 * (encSize h + encSize ctx) ^ 1 := by
    intro h acc ctx
    dsimp only [encGatesRevStep, valFst, valSnd]
    have hr := encSize_valRevAppend (valRev (valEncodeAlgGateInt h)) acc
    rw [encSize_valRev] at hr
    have hg := encSize_valEncodeAlgGateInt_le h
    have := encSize_pos ctx
    rw [Nat.pow_one]
    omega
  unfold valEncodeAlgGateList
  exact vp_fold_add vp_encGatesRevStep 36 1 hsz vp_valRev (vp_const .nil) (vp_const .nil)

/-- Encode `algCircuitToVal C` to `wordToVal (SchwartzZippelPIT.encodeAlgCircuitInt C)`. -/
def valEncodeAlgCircuitInt (c : Val) : Val :=
  let nVal := valFst c
  let gs := valFst (valSnd c)
  let outVal := valSnd (valSnd c)
  valAppend (valEncodeNatBin nVal)
    (valAppend (valEncodeNatBin (valListLen gs))
      (valAppend (valEncodeAlgGateList gs) (valEncodeNatBin outVal)))

/-- `valEncodeAlgCircuitInt (algCircuitToVal C) = wordToVal (SchwartzZippelPIT.encodeAlgCircuitInt C)`. -/
theorem valEncodeAlgCircuitInt_eq {n : Nat} (C : IdealProofSystem.AlgCircuit ℤ n) :
    valEncodeAlgCircuitInt (algCircuitToVal C) =
      wordToVal (SchwartzZippelPIT.encodeAlgCircuitInt C) := by
  dsimp only [valEncodeAlgCircuitInt, algCircuitToVal, valFst, valSnd,
    SchwartzZippelPIT.encodeAlgCircuitInt]
  rw [valListLen_list, valEncodeNatBin_nat, valEncodeNatBin_nat, valEncodeNatBin_nat,
    valEncodeAlgGateList_eq]
  rw [valAppend_word, valAppend_word, valAppend_word]
  simp [List.append_assoc]

/-- `valEncodeAlgCircuitInt` is `ValPolyComp`. -/
theorem vp_valEncodeAlgCircuitInt : ValPolyComp valEncodeAlgCircuitInt := by
  unfold valEncodeAlgCircuitInt
  exact vp_map2 vp_valAppend (vp_comp vp_valEncodeNatBin vp_fst)
    (vp_map2 vp_valAppend (vp_comp vp_valEncodeNatBin (vp_comp vp_valListLen vp_p2))
      (vp_map2 vp_valAppend (vp_comp vp_valEncodeAlgGateList vp_p2)
        (vp_comp vp_valEncodeNatBin vp_t2)))

private def valSpineList : Val → List Val
  | .nil => []
  | .cons h t => h :: valSpineList t

private theorem listToVal_id_valSpineList (xs : Val) : listToVal id (valSpineList xs) = xs := by
  induction xs with
  | nil => rfl
  | cons h t _ iht => simp [valSpineList, listToVal, iht]

private theorem encSize_listToVal_take_le : ∀ (n : Nat) (ys : List Val),
    encSize (listToVal id (ys.take n)) ≤ encSize (listToVal id ys)
  | 0, ys => by simp only [List.take_zero, listToVal, encSize]; exact encSize_pos _
  | n + 1, [] => by simp
  | n + 1, h :: t => by
      simp only [List.take_succ_cons, listToVal, id_eq, encSize]
      have ih := encSize_listToVal_take_le n t
      omega

private theorem encSize_valTakeBy_le (u xs : Val) :
    encSize (valTakeBy u xs) ≤ encSize xs := by
  rw [← listToVal_id_valSpineList xs, valTakeBy_list id u (valSpineList xs)]
  exact le_trans (encSize_listToVal_take_le (valSpineLen u) (valSpineList xs))
    (by rw [listToVal_id_valSpineList])

private theorem two_mul_valSpineLen_le_encSize (v : Val) : 2 * valSpineLen v + 1 ≤ encSize v := by
  induction v with
  | nil => decide
  | cons h t _ iht =>
      simp only [valSpineLen, encSize]
      have := encSize_pos h
      omega

private theorem valBitsToNatLSB_bits_and_len (bs : Val) :
    valIsBits (valBitsToNatLSB bs) ∧ valSpineLen (valBitsToNatLSB bs) ≤ 3 * valSpineLen bs := by
  have hgen : ∀ (ys acc : Val), valIsBits acc →
      valIsBits (valFoldAux bitsToNatStep ys acc .nil) ∧
        valSpineLen (valFoldAux bitsToNatStep ys acc .nil) ≤ 3 * valSpineLen ys + valSpineLen acc := by
    intro ys; induction ys with
    | nil => intro acc ha; simp [valFoldAux, valSpineLen]; exact ha
    | cons h t _ iht =>
        intro acc ha
        have hdoub := valNatAdd_bits_and_len acc acc
        simp only [max_self] at hdoub
        cases h with
        | nil =>
            have hs : bitsToNatStep (.cons .nil (.cons acc .nil)) = valNatAdd (.cons acc acc) := rfl
            dsimp only [valFoldAux]; rw [hs]
            have ih := iht (valNatAdd (.cons acc acc)) hdoub.1
            refine ⟨ih.1, le_trans ih.2 ?_⟩
            simp only [valSpineLen]; omega
        | cons a b =>
            have hs : bitsToNatStep (.cons (.cons a b) (.cons acc .nil)) =
                valNatAdd (.cons (valNatAdd (.cons acc acc)) (natToVal 1)) := rfl
            dsimp only [valFoldAux]; rw [hs]
            have h1 := valNatAdd_bits_and_len_one (valNatAdd (.cons acc acc))
            have ih := iht (valNatAdd (.cons (valNatAdd (.cons acc acc)) (natToVal 1))) h1.1
            refine ⟨ih.1, le_trans ih.2 ?_⟩
            simp only [valSpineLen]; omega
  have hr := hgen (valRev bs) .nil trivial
  rw [valSpineLen_valRev, show valSpineLen .nil = 0 from rfl, Nat.add_zero] at hr
  exact hr

private theorem valDecodeNatBin_size (xs : Val) :
    match valDecodeNatBin xs with
    | .nil => True
    | .cons _ p => encSize (valFst p) ≤ 8 * encSize xs + 5 ∧ encSize (valSnd p) ≤ encSize xs := by
  have hpu := valParseUnary_size xs
  dsimp only [valDecodeNatBin, valUnframeWord]
  cases hp : valParseUnary xs with
  | nil => trivial
  | cons _ q =>
      rw [hp] at hpu
      dsimp only
      cases valNatLe (.cons (valListLen (valFst q)) (valListLen (valSnd q))) with
      | nil => trivial
      | cons _ _ =>
          change encSize (valBitsToNatLSB (valTakeBy (valFst q) (valSnd q))) ≤ 8 * encSize xs + 5 ∧
            encSize (valDropBy (valFst q) (valSnd q)) ≤ encSize xs
          have htk := encSize_valTakeBy_le (valFst q) (valSnd q)
          have hdp := encSize_valDropBy_le (valFst q) (valSnd q)
          have hbits := valBitsToNatLSB_bits_and_len (valTakeBy (valFst q) (valSnd q))
          have hsz := encSize_of_valIsBits hbits.1
          have hsp2 := two_mul_valSpineLen_le_encSize (valTakeBy (valFst q) (valSnd q))
          omega

private theorem valDecodeIntBin_size (xs : Val) :
    match valDecodeIntBin xs with
    | .nil => True
    | .cons _ p => encSize (valFst p) ≤ 8 * encSize xs + 10 ∧ encSize (valSnd p) ≤ encSize xs := by
  cases xs with
  | nil => trivial
  | cons hd tl =>
      have hdn := valDecodeNatBin_size tl
      dsimp only [valDecodeIntBin]
      rw [show valSnd (Val.cons hd tl) = tl from rfl,
        show valFst (Val.cons hd tl) = hd from rfl]
      cases hres : valDecodeNatBin tl with
      | nil => trivial
      | cons _ p =>
          rw [hres] at hdn
          dsimp only
          have hrest : encSize (valSnd p) ≤ encSize (.cons hd tl) := by
            have := hdn.2; simp only [encSize]; omega
          have hp1_sz : encSize (valFst p) ≤ 8 * encSize tl + 5 := hdn.1
          cases hp1 : valFst p with
          | nil =>
              dsimp only [valFst, valSnd]
              exact ⟨by simp [encSize], hrest⟩
          | cons a b =>
              rw [hp1] at hp1_sz
              dsimp only [valFst, valSnd]
              simp only [encSize] at hp1_sz ⊢
              exact ⟨by omega, hrest⟩

/-- Decode a leading `AlgGate ℤ n` prefix matching `SchwartzZippelPIT.decodeAlgGateInt`. -/
def valDecodeAlgGatePrefix (nVal xs : Val) : Val :=
  match xs with
  | .nil => .nil
  | .cons _ _ =>
      match valSnd xs with
      | .nil => .nil
      | .cons _ _ =>
          match valFst xs with
          | .nil =>
              match valFst (valSnd xs) with
              | .nil =>
                  match valDecodeIntBin (valSnd (valSnd xs)) with
                  | .nil => .nil
                  | .cons _ p => .cons .nil (.cons (.cons .nil (valFst p)) (valSnd p))
              | .cons _ _ =>
                  match valDecodeNatBin (valSnd (valSnd xs)) with
                  | .nil => .nil
                  | .cons _ p =>
                      match valNatLt (.cons (valFst p) nVal) with
                      | .nil => .nil
                      | .cons _ _ => .cons .nil (.cons (.cons valTrue (valFst p)) (valSnd p))
          | .cons _ _ =>
              match valDecodeNatBin (valSnd (valSnd xs)) with
              | .nil => .nil
              | .cons _ p1 =>
                  match valDecodeNatBin (valSnd p1) with
                  | .nil => .nil
                  | .cons _ p2 =>
                      .cons .nil (.cons (.cons
                        (match valFst (valSnd xs) with
                          | .nil => .cons .nil (.cons .nil .nil)
                          | .cons _ _ => .cons .nil (.cons .nil (.cons .nil .nil)))
                        (.cons (valFst p1) (valFst p2))) (valSnd p2))

/-- `valDecodeAlgGatePrefix (natToVal n) (wordToVal xs)` agrees with `decodeAlgGateInt n xs`. -/
theorem valDecodeAlgGatePrefix_word (n : Nat) (xs : List Bool) :
    valDecodeAlgGatePrefix (natToVal n) (wordToVal xs) =
      optToVal (fun p : IdealProofSystem.AlgGate ℤ n × List Bool =>
        .cons (algGateToVal p.1) (wordToVal p.2)) (SchwartzZippelPIT.decodeAlgGateInt n xs) := by
  cases xs with
  | nil => rfl
  | cons b0 t0 =>
      cases t0 with
      | nil => cases b0 <;> rfl
      | cons b1 rest =>
          cases b0 <;> cases b1
          · dsimp only [valDecodeAlgGatePrefix, wordToVal, boolToVal, valFst, valSnd,
              SchwartzZippelPIT.decodeAlgGateInt]
            rw [valDecodeIntBin_word]
            cases SchwartzZippelPIT.decodeIntBin rest with
            | none => rfl
            | some p => rfl
          · dsimp only [valDecodeAlgGatePrefix, wordToVal, boolToVal, valFst, valSnd,
              SchwartzZippelPIT.decodeAlgGateInt]
            rw [valDecodeNatBin_word]
            cases SchwartzZippelPIT.decodeNatBin rest with
            | none => rfl
            | some p =>
                dsimp only [optToVal, Option.bind, valFst, valSnd]
                rw [valNatLt_nat]
                by_cases hlt : p.1 < n
                · simp [hlt, optToVal, algGateToVal, valTrue, boolToVal]
                · simp [hlt, optToVal, boolToVal]
          · dsimp only [valDecodeAlgGatePrefix, wordToVal, boolToVal, valFst, valSnd,
              SchwartzZippelPIT.decodeAlgGateInt]
            rw [valDecodeNatBin_word]
            cases SchwartzZippelPIT.decodeNatBin rest with
            | none => rfl
            | some p1 =>
                dsimp only [optToVal, Option.bind, valFst, valSnd]
                rw [valDecodeNatBin_word]
                cases SchwartzZippelPIT.decodeNatBin p1.2 with
                | none => rfl
                | some p2 => rfl
          · dsimp only [valDecodeAlgGatePrefix, wordToVal, boolToVal, valFst, valSnd,
              SchwartzZippelPIT.decodeAlgGateInt]
            rw [valDecodeNatBin_word]
            cases SchwartzZippelPIT.decodeNatBin rest with
            | none => rfl
            | some p1 =>
                dsimp only [optToVal, Option.bind, valFst, valSnd]
                rw [valDecodeNatBin_word]
                cases SchwartzZippelPIT.decodeNatBin p1.2 with
                | none => rfl
                | some p2 => rfl

/-- `valDecodeAlgGatePrefix` is `ValPolyComp` on pairs `.cons nVal xs`. -/
theorem vp_valDecodeAlgGatePrefix :
    ValPolyComp (fun a => valDecodeAlgGatePrefix (valFst a) (valSnd a)) := by
  let rest := vp_sndOf (vp_sndOf vp_snd)
  let h00 := vp_opt_bind (vp_comp vp_valDecodeIntBin rest)
    (vp_pair (vp_const .nil) (vp_pair (vp_pair (vp_const .nil) (vp_fstOf vp_fst)) (vp_sndOf vp_fst)))
  let h01 := vp_opt_bind (vp_comp vp_valDecodeNatBin rest)
    (vp_ite (vp_map2 vp_valNatLt (vp_fstOf vp_fst) (vp_fstOf vp_snd))
      (vp_pair (vp_const .nil) (vp_pair (vp_pair (vp_const valTrue) (vp_fstOf vp_fst)) (vp_sndOf vp_fst)))
      (vp_const .nil))
  let h1x := vp_opt_bind (vp_comp vp_valDecodeNatBin rest)
    (vp_opt_bind (vp_comp vp_valDecodeNatBin (vp_sndOf vp_fst))
      (let tagE := vp_ite (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))))
          (vp_const (.cons .nil (.cons .nil (.cons .nil .nil))))
          (vp_const (.cons .nil (.cons .nil .nil)));
        vp_pair (vp_const .nil)
          (vp_pair (vp_pair tagE (vp_pair (vp_fstOf (vp_fstOf vp_snd)) (vp_fstOf vp_fst)))
            (vp_sndOf vp_fst))))
  let h0 := vp_ite (vp_fstOf vp_t2) h01 h00
  let hb0 := vp_ite (vp_fstOf vp_snd) h1x h0
  unfold valDecodeAlgGatePrefix
  exact vp_ite vp_snd (vp_ite vp_t2 hb0 (vp_const .nil)) (vp_const .nil)

private theorem valDecodeAlgGatePrefix_size (nVal xs : Val) :
    match valDecodeAlgGatePrefix nVal xs with
    | .nil => True
    | .cons _ p => encSize (valFst p) ≤ 16 * encSize xs + 20 ∧ encSize (valSnd p) ≤ encSize xs := by
  have hxsSnd : encSize (valSnd (valSnd xs)) ≤ encSize xs := by
    cases xs with
    | nil => simp [valSnd, encSize]
    | cons _ tl => cases tl with
      | nil => simp [valSnd, encSize]
      | cons _ tl2 => simp only [valSnd, encSize]; omega
  dsimp only [valDecodeAlgGatePrefix]
  cases xs with
  | nil => trivial
  | cons a1 tl1 =>
      dsimp only
      rw [show valSnd (a1.cons tl1) = tl1 from rfl, show valFst (a1.cons tl1) = a1 from rfl]
      cases tl1 with
      | nil => trivial
      | cons a2 tl2 =>
          dsimp only
          rw [show valSnd (a2.cons tl2) = tl2 from rfl, show valFst (a2.cons tl2) = a2 from rfl]
          cases a1 with
          | nil =>
              cases a2 with
              | nil =>
                  have hi := valDecodeIntBin_size tl2
                  cases hdec : valDecodeIntBin tl2 with
                  | nil => simp
                  | cons _ p =>
                      rw [hdec] at hi
                      dsimp only [valFst, valSnd, encSize] at hi ⊢
                      exact ⟨by omega, by have := hi.2; simp only [encSize] at hxsSnd ⊢; omega⟩
              | cons _ _ =>
                  have hn := valDecodeNatBin_size tl2
                  cases hdec : valDecodeNatBin tl2 with
                  | nil => simp
                  | cons _ p =>
                      rw [hdec] at hn
                      dsimp only
                      cases valNatLt (.cons (valFst p) nVal) with
                      | nil => trivial
                      | cons _ _ =>
                          dsimp only [valFst, valSnd, valTrue, boolToVal, encSize] at hn ⊢
                          exact ⟨by omega, by have := hn.2; simp only [encSize] at hxsSnd ⊢; omega⟩
          | cons _ _ =>
              have hn1 := valDecodeNatBin_size tl2
              cases hdec1 : valDecodeNatBin tl2 with
              | nil => simp
              | cons _ p1 =>
                  rw [hdec1] at hn1
                  dsimp only
                  have hn2 := valDecodeNatBin_size (valSnd p1)
                  cases hdec2 : valDecodeNatBin (valSnd p1) with
                  | nil => simp
                  | cons _ p2 =>
                      rw [hdec2] at hn2
                      have hf1 := hn1.1; have hs1 := hn1.2
                      have hf2 := hn2.1; have hs2 := hn2.2
                      have hfst_c : ∀ x y : Val, valFst (.cons x y) = x := fun _ _ => rfl
                      have hsnd_c : ∀ x y : Val, valSnd (.cons x y) = y := fun _ _ => rfl
                      simp only [hfst_c, hsnd_c]
                      cases a2 <;> simp only [encSize] at hf1 hs1 hf2 hs2 ⊢ <;> exact ⟨by omega, by omega⟩

private def unaryClamp (u boundU : Val) : Val :=
  valTakeBy boundU (valReplicateBy u .nil)

private theorem encSize_unaryClamp_le (u boundU : Val) :
    encSize (unaryClamp u boundU) ≤ encSize boundU := by
  have hun : ∀ k : Nat, unaryVal k = listToVal (fun _ : Unit => .nil) (List.replicate k ()) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [unaryVal, List.replicate_succ, listToVal, ih]
  dsimp only [unaryClamp]
  rw [valReplicateBy_eq, valTakeBy_list, List.take_replicate, Nat.min_comm, ← hun, encSize_unaryVal]
  have h2 := two_mul_valSpineLen_le_encSize boundU
  omega

private theorem vp_unaryClamp : ValPolyComp (fun p => unaryClamp (valFst p) (valSnd p)) :=
  vp_map2 vp_valTakeBy vp_snd (vp_map2 vp_valReplicateBy vp_fst (vp_const .nil))

private def unaryDoubleStep (a : Val) : Val :=
  let bit := valFst a
  let acc := valFst (valSnd a)
  let boundU := valSnd (valSnd a)
  let doubled := valAppend acc acc
  unaryClamp (match bit with | .nil => doubled | .cons _ _ => .cons .nil doubled) boundU

private theorem vp_unaryDoubleStep : ValPolyComp unaryDoubleStep :=
  vp_map2 vp_unaryClamp
    (vp_let (vp_map2 vp_valAppend vp_p2 vp_p2)
      (vp_ite (vp_fstOf vp_snd) (vp_pair (vp_const .nil) vp_fst) vp_fst))
    vp_t2

/-- Bounded binary-to-unary conversion: returns `.cons .nil (unaryVal n)` when
`n ≤ valSpineLen boundU`, and `.nil` otherwise, unconditionally in polynomial time. -/
def valUnaryFromNatBounded (boundU nVal : Val) : Val :=
  let uOut := valFoldAux unaryDoubleStep (valRev nVal) .nil boundU
  match valNatEq (.cons (valListLen uOut) nVal) with
  | .nil => .nil
  | .cons _ _ => .cons .nil uOut

/-- `valUnaryFromNatBounded boundU (natToVal n)` equals
`optToVal unaryVal (if n ≤ valSpineLen boundU then some n else none)`. -/
theorem valUnaryFromNatBounded_nat (boundU : Val) (n : Nat) :
    valUnaryFromNatBounded boundU (natToVal n) =
      optToVal unaryVal (if n ≤ valSpineLen boundU then some n else none) := by
  have hun : ∀ k : Nat, unaryVal k = listToVal (fun _ : Unit => .nil) (List.replicate k ()) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [unaryVal, List.replicate_succ, listToVal, ih]
  have hclamp_nat : ∀ k : Nat,
      unaryClamp (unaryVal k) boundU = unaryVal (min k (valSpineLen boundU)) := by
    intro k
    dsimp only [unaryClamp]
    rw [valReplicateBy_eq, valSpineLen_unaryVal, valTakeBy_list, List.take_replicate, Nat.min_comm, ← hun]
  have hclamp_cons : ∀ k : Nat,
      unaryClamp (.cons .nil (unaryVal k)) boundU = unaryVal (min (k + 1) (valSpineLen boundU)) := by
    intro k
    dsimp only [unaryClamp]
    rw [valReplicateBy_eq, show valSpineLen (.cons .nil (unaryVal k)) = k + 1 by
      simp [valSpineLen, valSpineLen_unaryVal, Nat.add_comm],
      valTakeBy_list, List.take_replicate, Nat.min_comm, ← hun]
  have hfold_ub : ∀ (ws : List Bool) (r : Nat), r ≤ valSpineLen boundU →
      ∃ rOut, rOut ≤ valSpineLen boundU ∧
        valFoldAux unaryDoubleStep (wordToVal ws) (unaryVal r) boundU = unaryVal rOut ∧
        (ws.foldl (fun acc b => 2 * acc + if b then 1 else 0) r ≤ valSpineLen boundU →
          rOut = ws.foldl (fun acc b => 2 * acc + if b then 1 else 0) r) := by
    intro ws; induction ws with
    | nil =>
        intro r hr
        exact ⟨r, hr, rfl, fun _ => rfl⟩
    | cons b tl ih =>
        intro r _
        have hstep_val : unaryDoubleStep (.cons (boolToVal b) (.cons (unaryVal r) boundU)) =
            unaryVal (min (2 * r + if b then 1 else 0) (valSpineLen boundU)) := by
          dsimp only [unaryDoubleStep, valFst, valSnd]
          have hadd : valAppend (unaryVal r) (unaryVal r) = unaryVal (2 * r) := by
            rw [hun r, valAppend_list, ← List.replicate_add, ← Nat.two_mul, ← hun]
          cases b <;> simp only [boolToVal, hadd, hclamp_nat, hclamp_cons]
          · simp
          · simp [Nat.add_comm]
        have hfold_le : ∀ (ys : List Bool) (a : Nat),
            a ≤ ys.foldl (fun acc x => 2 * acc + if x then 1 else 0) a := by
          intro ys; induction ys with
          | nil => intro a; exact le_rfl
          | cons y yt iht =>
              intro a
              simp only [List.foldl_cons]
              exact le_trans (by omega) (iht _)
        rcases ih (min (2 * r + if b then 1 else 0) (valSpineLen boundU)) (Nat.min_le_right _ _) with
          ⟨rOut, hle, hval, hok⟩
        refine ⟨rOut, hle, ?_, ?_⟩
        · dsimp only [wordToVal, valFoldAux]
          rw [hstep_val, hval]
        · intro hfin
          simp only [List.foldl_cons] at hfin ⊢
          have h1 : 2 * r + (if b then 1 else 0) ≤ valSpineLen boundU :=
            le_trans (hfold_le tl _) hfin
          rw [Nat.min_eq_left h1] at hok
          exact hok hfin
  have hrev_eq : (natBits n).reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 = n := by
    have heq := valBitsToNatLSB_word (natBits n)
    have hlsb : SchwartzZippelPIT.bitsToNatLSB (natBits n) = n := by
      rw [← natToBits_eq_natBits n, SchwartzZippelPIT.bitsToNatLSB_natToBits]
    have hfold : ∀ (ws : List Bool) (a : Nat),
        ws.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) a =
          2 ^ ws.length * a + SanthanamMA1LowerBound.wordToNat ws := by
      intro ws; induction ws with
      | nil => intro a; simp [SanthanamMA1LowerBound.wordToNat]
      | cons b ys ih =>
          intro a
          simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.length_cons, SanthanamMA1LowerBound.wordToNat, ih]
          cases b <;> simp <;> ring
    have h0 := hfold (natBits n) 0
    rw [Nat.mul_zero, Nat.zero_add, wordToNat_natBits] at h0
    exact h0
  have hfold := hfold_ub (natBits n).reverse 0 (Nat.zero_le _)
  rcases hfold with ⟨rOut, hle, hval, hok⟩
  have hrev_u : valFoldAux unaryDoubleStep (valRev (natToVal n)) .nil boundU = unaryVal rOut := by
    rw [show natToVal n = wordToVal (natBits n) from rfl, valRev_word]
    exact hval
  dsimp only [valUnaryFromNatBounded]
  rw [hrev_u, valListLen_eq, valSpineLen_unaryVal, valNatEq_nat]
  by_cases hle_n : n ≤ valSpineLen boundU
  · have hr : rOut = n := by rw [← hrev_eq]; exact hok (by simpa [hrev_eq] using hle_n)
    simp only [hr, decide_true, hle_n, ↓reduceIte, boolToVal, optToVal]
  · have hne : rOut ≠ n := by omega
    simp only [hne, decide_false, hle_n, ↓reduceIte, boolToVal, optToVal]

private theorem unaryDoubleStep_size (a : Val) :
    encSize (unaryDoubleStep a) ≤ encSize (valSnd (valSnd a)) :=
  encSize_unaryClamp_le _ _

private theorem valUnaryFromNatBounded_size (boundU nVal : Val) :
    match valUnaryFromNatBounded boundU nVal with
    | .nil => True
    | .cons _ u => encSize u ≤ encSize boundU ∧ valSpineLen u ≤ encSize boundU := by
  dsimp only [valUnaryFromNatBounded]
  have hu_le : encSize (valFoldAux unaryDoubleStep (valRev nVal) .nil boundU) ≤ encSize boundU := by
    have hstep_le : ∀ x acc : Val,
        encSize (valFoldAux unaryDoubleStep x acc boundU) ≤ max (encSize acc) (encSize boundU) := by
      intro x; induction x with
      | nil => intro acc; simp [valFoldAux]
      | cons hd tl _ iht =>
          intro acc
          dsimp only [valFoldAux]
          have hc := unaryDoubleStep_size (.cons hd (.cons acc boundU))
          dsimp only [valSnd] at hc
          exact le_trans (iht _) (Nat.max_le.mpr ⟨le_trans hc (le_max_right _ _), le_max_right _ _⟩)
    cases hv : valRev nVal with
    | nil => simp only [valFoldAux]; exact encSize_pos boundU
    | cons h t =>
        dsimp only [valFoldAux]
        have hc := unaryDoubleStep_size (.cons h (.cons .nil boundU))
        dsimp only [valSnd] at hc
        have hmx := hstep_le t (unaryDoubleStep (.cons h (.cons .nil boundU)))
        omega
  cases valNatEq (.cons (valListLen (valFoldAux unaryDoubleStep (valRev nVal) .nil boundU)) nVal) with
  | nil => trivial
  | cons _ _ =>
      dsimp only [valFst, valSnd]
      have hsp := valSpineLen_le_encSize (valFoldAux unaryDoubleStep (valRev nVal) .nil boundU)
      exact ⟨hu_le, le_trans hsp hu_le⟩

/-- `valUnaryFromNatBounded` is `ValPolyComp` on pairs `.cons boundU nVal`. -/
theorem vp_valUnaryFromNatBounded :
    ValPolyComp (fun p => valUnaryFromNatBounded (valFst p) (valSnd p)) := by
  have hfold : ValPolyComp (fun p => valFoldAux unaryDoubleStep (valRev (valSnd p)) .nil (valFst p)) :=
    vp_fold_add vp_unaryDoubleStep 1 1
      (fun h ac ct => by
        dsimp only [unaryDoubleStep, valFst, valSnd]
        have hc := encSize_unaryClamp_le
          (match h with | .nil => valAppend ac ac | .cons _ _ => .cons .nil (valAppend ac ac)) ct
        have hpos := encSize_pos ac
        have hpos2 := encSize_pos h
        rw [Nat.pow_one]
        omega)
      (vp_comp vp_valRev vp_snd) (vp_const .nil) vp_fst
  unfold valUnaryFromNatBounded
  exact vp_let hfold
    (vp_ite (vp_map2 vp_valNatEq (vp_comp vp_valListLen vp_fst) (vp_sndOf vp_snd))
      (vp_pair (vp_const .nil) vp_fst) (vp_const .nil))

private theorem valFoldAux_encSize_le {step : Val → Val} {xs acc ctx : Val} {M : Nat}
    (hb : valFoldBound step xs acc ctx M) : encSize (valFoldAux step xs acc ctx) ≤ M := by
  induction xs generalizing acc with
  | nil => exact hb
  | cons h t _ iht => exact iht hb.2

private def decodeGateListStep (a : Val) : Val :=
  let st := valFst (valSnd a)
  let nVal := valSnd (valSnd a)
  match st with
  | .nil => .nil
  | .cons _ p =>
      let gatesRev := valFst p
      let rem := valSnd p
      match valDecodeAlgGatePrefix nVal rem with
      | .nil => .nil
      | .cons _ g => .cons .nil (.cons (.cons (valFst g) gatesRev) (valSnd g))

private theorem vp_decodeGateListStep : ValPolyComp decodeGateListStep := by
  have hbranch : ValPolyComp (fun q =>
      match valDecodeAlgGatePrefix (valSnd (valSnd (valSnd q))) (valSnd (valFst q)) with
      | .nil => .nil
      | .cons _ g => .cons .nil (.cons (.cons (valFst g) (valFst (valFst q))) (valSnd g))) :=
    vp_opt_bind
      (vp_map2 vp_valDecodeAlgGatePrefix (vp_sndOf (vp_sndOf vp_snd)) (vp_sndOf vp_fst))
      (vp_pair (vp_const .nil)
        (vp_pair (vp_pair (vp_fstOf vp_fst) (vp_fstOf (vp_fstOf vp_snd))) (vp_sndOf vp_fst)))
  have hopt := vp_opt_bind vp_p2 hbranch
  exact (hopt : ValPolyComp decodeGateListStep)

/-- Decode `valSpineLen cntU` consecutive `AlgGate ℤ n` entries starting at `xs`. -/
def valDecodeAlgGateListPrefix (nVal cntU xs : Val) : Val :=
  match valFoldAux decodeGateListStep cntU (.cons .nil (.cons .nil xs)) nVal with
  | .nil => .nil
  | .cons _ p => .cons .nil (.cons (valRev (valFst p)) (valSnd p))

/-- `valDecodeAlgGateListPrefix` on canonical `(natToVal n, unaryVal k, wordToVal xs)` agrees with
`SchwartzZippelPIT.decodeAlgGateListInt n k xs`. -/
theorem valDecodeAlgGateListPrefix_word (n k : Nat) (xs : List Bool) :
    valDecodeAlgGateListPrefix (natToVal n) (unaryVal k) (wordToVal xs) =
      optToVal (fun p : List (IdealProofSystem.AlgGate ℤ n) × List Bool =>
        .cons (listToVal algGateToVal p.1) (wordToVal p.2))
        (SchwartzZippelPIT.decodeAlgGateListInt n k xs) := by
  have hgen : ∀ (m : Nat) (accRev : List (IdealProofSystem.AlgGate ℤ n)) (w : List Bool),
      valFoldAux decodeGateListStep (unaryVal m)
          (.cons .nil (.cons (listToVal algGateToVal accRev) (wordToVal w))) (natToVal n) =
        optToVal (fun p : List (IdealProofSystem.AlgGate ℤ n) × List Bool =>
          .cons (listToVal algGateToVal (p.1.reverseAux accRev)) (wordToVal p.2))
          (SchwartzZippelPIT.decodeAlgGateListInt n m w) := by
    intro m; induction m with
    | zero =>
        intro accRev w
        rfl
    | succ m ih =>
        intro accRev w
        dsimp only [unaryVal, valFoldAux, SchwartzZippelPIT.decodeAlgGateListInt]
        have hstep : decodeGateListStep (.cons .nil (.cons (.cons .nil
            (.cons (listToVal algGateToVal accRev) (wordToVal w))) (natToVal n))) =
            match SchwartzZippelPIT.decodeAlgGateInt n w with
            | none => .nil
            | some p => .cons .nil (.cons (listToVal algGateToVal (p.1 :: accRev)) (wordToVal p.2)) := by
          dsimp only [decodeGateListStep, valFst, valSnd]
          rw [valDecodeAlgGatePrefix_word]
          cases SchwartzZippelPIT.decodeAlgGateInt n w with
          | none => rfl
          | some p => rfl
        rw [hstep]
        cases h0 : SchwartzZippelPIT.decodeAlgGateInt n w with
        | none =>
            have hnil : ∀ u : Val, valFoldAux decodeGateListStep u .nil (natToVal n) = .nil := by
              intro u; induction u with | nil => rfl | cons _ t _ iht => exact iht
            exact hnil (unaryVal m)
        | some p =>
            dsimp only [Option.bind]
            rw [ih (p.1 :: accRev) p.2]
            cases SchwartzZippelPIT.decodeAlgGateListInt n m p.2 with
            | none => rfl
            | some q =>
                dsimp only [Option.map, optToVal, List.reverseAux_cons]
  have h0 := hgen k [] xs
  dsimp only [listToVal] at h0
  dsimp only [valDecodeAlgGateListPrefix]
  rw [h0]
  cases SchwartzZippelPIT.decodeAlgGateListInt n k xs with
  | none => rfl
  | some p =>
      dsimp only [optToVal, valFst, valSnd]
      have hrev : p.1.reverseAux [] = p.1.reverse := rfl
      rw [hrev, valRev_list, List.reverse_reverse]

private theorem valFoldBound_decodeGateList (nVal cntU : Val) :
    ∀ (st : Val) (M : Nat),
      (match st with
        | .nil => 1 ≤ M
        | .cons hd p =>
            encSize hd + encSize (valFst p) +
              (16 * encSize (valSnd p) + 28) * (valSpineLen cntU + 1) +
              encSize (valSnd p) + 8 ≤ M) →
      valFoldBound decodeGateListStep cntU st nVal M := by
  induction cntU with
  | nil =>
      intro st M hM
      cases st with
      | nil => simp only [valFoldBound]; exact hM
      | cons hd tl =>
          simp only [valFoldBound]
          cases tl with
          | nil => simp only [valFst, valSnd, encSize] at hM ⊢; omega
          | cons a b => simp only [valFst, valSnd, encSize] at hM ⊢; omega
  | cons u tl _ iht =>
      intro st M hM
      cases st with
      | nil =>
          simp only [valFoldBound]
          exact ⟨hM, iht .nil M hM⟩
      | cons hd p =>
          have hsp : encSize p ≤ encSize (valFst p) + encSize (valSnd p) + 1 := by
            cases p with
            | nil => simp [valFst, valSnd, encSize]
            | cons a b => simp [valFst, valSnd, encSize]; omega
          have hcur : encSize (Val.cons hd p) ≤ M := by simp only [encSize] at hM ⊢; omega
          refine ⟨hcur, ?_⟩
          have hdg := valDecodeAlgGatePrefix_size nVal (valSnd p)
          have hfst_c : ∀ x y : Val, valFst (.cons x y) = x := fun _ _ => rfl
          have hsnd_c : ∀ x y : Val, valSnd (.cons x y) = y := fun _ _ => rfl
          dsimp only [decodeGateListStep]
          simp only [hfst_c, hsnd_c]
          cases hres : valDecodeAlgGatePrefix nVal (valSnd p) with
          | nil =>
              dsimp only
              apply iht .nil M
              have := encSize_pos hd
              omega
          | cons _ g =>
              rw [hres] at hdg
              dsimp only
              apply iht (.cons .nil (.cons (.cons (valFst g) (valFst p)) (valSnd g))) M
              simp only [hfst_c, hsnd_c]
              have h1 := hdg.1
              have h2 := hdg.2
              have hmul : (16 * encSize (valSnd g) + 28) * (valSpineLen tl + 1) ≤
                  (16 * encSize (valSnd p) + 28) * (valSpineLen tl + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have hsp_u : valSpineLen (Val.cons u tl) = 1 + valSpineLen tl := rfl
              rw [hsp_u] at hM
              have hstep_mul : (16 * encSize (valSnd p) + 28) * ((1 + valSpineLen tl) + 1) =
                  (16 * encSize (valSnd p) + 28) * (valSpineLen tl + 1) + (16 * encSize (valSnd p) + 28) := by
                ring
              have he1 : encSize (Val.cons (valFst g) (valFst p)) = 1 + encSize (valFst g) + encSize (valFst p) := rfl
              have hnil_sz : encSize .nil = 1 := rfl
              have hhd_pos := encSize_pos hd
              omega

private theorem valDecodeAlgGateListPrefix_size (nVal cntU xs : Val) :
    match valDecodeAlgGateListPrefix nVal cntU xs with
    | .nil => True
    | .cons _ p =>
        encSize (valFst p) ≤ 32 * (encSize xs + 2) * (valSpineLen cntU + 2) + 8 ∧
          encSize (valSnd p) ≤ encSize xs := by
  let M := (16 * encSize xs + 28) * (valSpineLen cntU + 1) + encSize xs + 10
  have hb := valFoldAux_encSize_le (valFoldBound_decodeGateList nVal cntU (.cons .nil (.cons .nil xs)) M (by
    dsimp only [valFst, valSnd, M, encSize]; omega))
  dsimp only [valDecodeAlgGateListPrefix]
  cases hfold : valFoldAux decodeGateListStep cntU (.cons .nil (.cons .nil xs)) nVal with
  | nil => trivial
  | cons _ p =>
      rw [hfold] at hb
      have hpf : encSize (valFst p) ≤ encSize p := by
        cases p with | nil => simp [valFst, encSize] | cons a b => simp [valFst, encSize]; omega
      have hfst_c : ∀ x y : Val, valFst (.cons x y) = x := fun _ _ => rfl
      have hsnd_c : ∀ x y : Val, valSnd (.cons x y) = y := fun _ _ => rfl
      simp only [hfst_c, hsnd_c]
      rw [encSize_valRev]
      simp only [encSize] at hb
      have hle1 : encSize (valFst p) ≤ M := by omega
      have hrem : ∀ u st : Val,
          (match st with | .nil => True | .cons _ q => encSize (valSnd q) ≤ encSize xs) →
          match valFoldAux decodeGateListStep u st nVal with
          | .nil => True
          | .cons _ q => encSize (valSnd q) ≤ encSize xs := by
        intro u; induction u with
        | nil => intro st hst; exact hst
        | cons _ t _ iht =>
            intro st hst
            cases st with
            | nil => exact iht .nil trivial
            | cons _ q =>
                dsimp only [valFoldAux, decodeGateListStep] at hst ⊢
                simp only [hfst_c, hsnd_c] at hst ⊢
                have hdg := valDecodeAlgGatePrefix_size nVal (valSnd q)
                cases hres : valDecodeAlgGatePrefix nVal (valSnd q) with
                | nil => dsimp only; exact iht .nil trivial
                | cons _ g =>
                    rw [hres] at hdg
                    dsimp only
                    exact iht _ (by simp only [hsnd_c]; omega)
      have hr0 := hrem cntU (.cons .nil (.cons .nil xs)) (by simp [valSnd])
      rw [hfold] at hr0
      refine ⟨?_, hr0⟩
      have hpos := encSize_pos xs
      have : M ≤ 32 * (encSize xs + 2) * (valSpineLen cntU + 2) + 8 := by
        dsimp only [M]; nlinarith
      omega

/-- `valDecodeAlgGateListPrefix` is `ValPolyComp` on triples `.cons nVal (.cons cntU xs)`. -/
theorem vp_valDecodeAlgGateListPrefix :
    ValPolyComp (fun a => valDecodeAlgGateListPrefix (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hfold : ValPolyComp (fun a =>
      valFoldAux decodeGateListStep (valFst (valSnd a)) (.cons .nil (.cons .nil (valSnd (valSnd a)))) (valFst a)) :=
    vp_fold vp_decodeGateListStep
      ⟨48, 2, by decide, fun x ac ct => by
        apply valFoldBound_decodeGateList ct x _ _
        cases ac with
        | nil =>
            have hpow : 1 ≤ encSize (Val.cons x (Val.cons .nil ct)) ^ 2 :=
              Nat.one_le_pow 2 _ (encSize_pos _)
            omega
        | cons hd p =>
            dsimp only [valFst, valSnd]
            let N := encSize (Val.cons x (Val.cons (Val.cons hd p) ct))
            have hp1 : encSize (valFst p) ≤ encSize p := by
              cases p with | nil => simp [valFst, encSize] | cons a b => simp [valFst, encSize]; omega
            have hp2 : encSize (valSnd p) ≤ encSize p := by
              cases p with | nil => simp [valSnd, encSize] | cons a b => simp [valSnd, encSize]
            have h1 : encSize hd ≤ N := by dsimp only [N, encSize]; omega
            have h2 : encSize (valFst p) ≤ N := by dsimp only [N, encSize]; omega
            have h3 : encSize (valSnd p) ≤ N := by dsimp only [N, encSize]; omega
            have h4 : valSpineLen x + 1 ≤ N := by
              have := valSpineLen_le_encSize x; dsimp only [N, encSize]; omega
            have hN7 : 7 ≤ N := by
              dsimp only [N, encSize]
              have := encSize_pos x; have := encSize_pos hd; have := encSize_pos p; have := encSize_pos ct
              omega
            change encSize hd + encSize (valFst p) +
                (16 * encSize (valSnd p) + 28) * (valSpineLen x + 1) + encSize (valSnd p) + 8 ≤
              48 * N ^ 2
            nlinarith⟩
      vp_p2 (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) vp_t2)) vp_fst
  unfold valDecodeAlgGateListPrefix
  exact vp_opt_bind hfold
    (vp_pair (vp_const .nil) (vp_pair (vp_comp vp_valRev (vp_fstOf vp_fst)) (vp_sndOf vp_fst)))

private theorem decodeAlgGateListInt_len_le {n : Nat} :
    ∀ (k : Nat) (w : Word) {gs : List (IdealProofSystem.AlgGate ℤ n)} {rest : Word},
      SchwartzZippelPIT.decodeAlgGateListInt n k w = some (gs, rest) → k ≤ w.length := by
  intro k; induction k with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
      intro w gs rest hdec
      dsimp only [SchwartzZippelPIT.decodeAlgGateListInt] at hdec
      cases hg : SchwartzZippelPIT.decodeAlgGateInt n w with
      | none => rw [hg] at hdec; simp at hdec
      | some p =>
          rw [hg] at hdec
          dsimp only [Option.bind] at hdec
          cases htl : SchwartzZippelPIT.decodeAlgGateListInt n k p.2 with
          | none => rw [htl] at hdec; simp at hdec
          | some q =>
              have hlen : p.2.length + 2 ≤ w.length := by
                cases w with
                | nil => simp [SchwartzZippelPIT.decodeAlgGateInt] at hg
                | cons b0 t0 =>
                    cases t0 with
                    | nil => cases b0 <;> simp [SchwartzZippelPIT.decodeAlgGateInt] at hg
                    | cons b1 r =>
                        have hnat_le : ∀ (u : Word) {x : Nat} {s : Word},
                            SchwartzZippelPIT.decodeNatBin u = some (x, s) → s.length ≤ u.length := by
                          intro u x s hn
                          unfold SchwartzZippelPIT.decodeNatBin at hn
                          cases hp : SATCertificate.parseUnary u with
                          | none => rw [hp] at hn; simp at hn
                          | some pu =>
                              rw [hp] at hn
                              dsimp only at hn
                              split_ifs at hn with hle
                              · simp only [Option.some.injEq, Prod.mk.injEq] at hn
                                rcases hn with ⟨_, rfl⟩
                                have hsuf : ∀ (w : Word) (p : Nat × Word),
                                    SATCertificate.parseUnary w = some p → ∃ pre, pre ++ p.2 = w := by
                                  intro w; induction w with
                                  | nil => intro p hp0; simp [SATCertificate.parseUnary] at hp0
                                  | cons b tl ihu =>
                                      intro p hp0
                                      cases b
                                      · simp only [SATCertificate.parseUnary, Option.some.injEq] at hp0
                                        exact ⟨[false], by rw [← congrArg Prod.snd hp0]; rfl⟩
                                      · dsimp only [SATCertificate.parseUnary] at hp0
                                        cases hp' : SATCertificate.parseUnary tl with
                                        | none => rw [hp'] at hp0; simp at hp0
                                        | some p' =>
                                            rw [hp'] at hp0
                                            simp only [Option.map_some, Option.some.injEq] at hp0
                                            rcases ihu p' hp' with ⟨pre, hpre⟩
                                            exact ⟨true :: pre, by simp [← congrArg Prod.snd hp0, hpre]⟩
                                rcases hsuf u pu hp with ⟨pre, hpre⟩
                                rw [List.length_drop, ← hpre, List.length_append]
                                omega
                        cases b0 <;> cases b1 <;> dsimp only [SchwartzZippelPIT.decodeAlgGateInt] at hg
                        · cases hi : SchwartzZippelPIT.decodeIntBin r with
                          | none => rw [hi] at hg; simp at hg
                          | some pi =>
                              rw [hi] at hg
                              simp only [Option.map_some, Option.some.injEq] at hg
                              cases r with
                              | nil => simp [SchwartzZippelPIT.decodeIntBin] at hi
                              | cons isNeg tl =>
                                  dsimp only [SchwartzZippelPIT.decodeIntBin] at hi
                                  cases hdn : SchwartzZippelPIT.decodeNatBin tl with
                                  | none => rw [hdn] at hi; simp at hi
                                  | some pn =>
                                      rw [hdn] at hi
                                      simp only [Option.map_some, Option.some.injEq] at hi
                                      have h1 := hnat_le _ hdn
                                      rw [← hg, ← hi]; simp only [List.length_cons]; omega
                        · cases hn : SchwartzZippelPIT.decodeNatBin r with
                          | none => rw [hn] at hg; simp at hg
                          | some pn =>
                              rw [hn] at hg
                              dsimp only [Option.bind] at hg
                              split_ifs at hg
                              simp only [Option.some.injEq] at hg
                              have h1 := hnat_le _ hn
                              rw [← hg]; simp only [List.length_cons]; omega
                        · cases hn1 : SchwartzZippelPIT.decodeNatBin r with
                          | none => rw [hn1] at hg; simp at hg
                          | some pn1 =>
                              rw [hn1] at hg
                              dsimp only [Option.bind] at hg
                              cases hn2 : SchwartzZippelPIT.decodeNatBin pn1.2 with
                              | none => rw [hn2] at hg; simp at hg
                              | some pn2 =>
                                  rw [hn2] at hg
                                  simp only [Option.map_some, Option.some.injEq] at hg
                                  have h1 := hnat_le _ hn1
                                  have h2 := hnat_le _ hn2
                                  rw [← hg]; simp only [List.length_cons]; omega
                        · cases hn1 : SchwartzZippelPIT.decodeNatBin r with
                          | none => rw [hn1] at hg; simp at hg
                          | some pn1 =>
                              rw [hn1] at hg
                              dsimp only [Option.bind] at hg
                              cases hn2 : SchwartzZippelPIT.decodeNatBin pn1.2 with
                              | none => rw [hn2] at hg; simp at hg
                              | some pn2 =>
                                  rw [hn2] at hg
                                  simp only [Option.map_some, Option.some.injEq] at hg
                                  have h1 := hnat_le _ hn1
                                  have h2 := hnat_le _ hn2
                                  rw [← hg]; simp only [List.length_cons]; omega
              have hrec := ih p.2 htl
              omega

/-- Self-delimiting word-level prefix decoder matching `SchwartzZippelPIT.decodeAlgCircuitInt`
without requiring an empty suffix. -/
def decodeAlgCircuitPrefix (w : SATCertificate.Word) :
    Option ((n : Nat) × IdealProofSystem.AlgCircuit ℤ n × SATCertificate.Word) :=
  (SchwartzZippelPIT.decodeNatBin w).bind fun pn =>
    (SchwartzZippelPIT.decodeNatBin pn.2).bind fun pg =>
      (SchwartzZippelPIT.decodeAlgGateListInt pn.1 pg.1 pg.2).bind fun pgl =>
        (SchwartzZippelPIT.decodeNatBin pgl.2).map fun po =>
          ⟨pn.1, { gates := pgl.1, out := po.1 }, po.2⟩

/-- `decodeAlgCircuitPrefix (encodeAlgCircuitInt C ++ rest) = some ⟨n, C, rest⟩`. -/
theorem decodeAlgCircuitPrefix_encodeAlgCircuitInt {n : Nat} (C : IdealProofSystem.AlgCircuit ℤ n)
    (rest : SATCertificate.Word) :
    decodeAlgCircuitPrefix (SchwartzZippelPIT.encodeAlgCircuitInt C ++ rest) = some ⟨n, C, rest⟩ := by
  unfold SchwartzZippelPIT.encodeAlgCircuitInt decodeAlgCircuitPrefix
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    SchwartzZippelPIT.decodeNatBin_encodeNatBin]
  simp only [Option.bind_some, SchwartzZippelPIT.decodeNatBin_encodeNatBin,
    SchwartzZippelPIT.decodeAlgGateListInt_flatMap, Option.map_some]

/-- `Val`-level prefix decoder matching `decodeAlgCircuitPrefix`. -/
def valDecodeAlgCircuitPrefix (xs : Val) : Val :=
  match valDecodeNatBin xs with
  | .nil => .nil
  | .cons _ pn =>
      match valDecodeNatBin (valSnd pn) with
      | .nil => .nil
      | .cons _ pg =>
          let cnt := valFst pg
          let r1 := valSnd pg
          match valNatLe (.cons cnt (valListLen r1)) with
          | .nil => .nil
          | .cons _ _ =>
              match valUnaryFromNatBounded r1 cnt with
              | .nil => .nil
              | .cons _ cntU =>
                  match valDecodeAlgGateListPrefix (valFst pn) cntU r1 with
                  | .nil => .nil
                  | .cons _ pgl =>
                      match valDecodeNatBin (valSnd pgl) with
                      | .nil => .nil
                      | .cons _ po =>
                          .cons .nil (.cons (.cons (valFst pn) (.cons (valFst pgl) (valFst po))) (valSnd po))

/-- `valDecodeAlgCircuitPrefix (wordToVal w)` agrees with `decodeAlgCircuitPrefix w`. -/
theorem valDecodeAlgCircuitPrefix_word (w : SATCertificate.Word) :
    valDecodeAlgCircuitPrefix (wordToVal w) =
      optToVal (fun p : (n : Nat) × IdealProofSystem.AlgCircuit ℤ n × SATCertificate.Word =>
        .cons (algCircuitToVal p.2.1) (wordToVal p.2.2)) (decodeAlgCircuitPrefix w) := by
  dsimp only [valDecodeAlgCircuitPrefix, decodeAlgCircuitPrefix]
  rw [valDecodeNatBin_word]
  cases SchwartzZippelPIT.decodeNatBin w with
  | none => rfl
  | some pn =>
      dsimp only [Option.bind, optToVal, valFst, valSnd]
      rw [valDecodeNatBin_word]
      cases SchwartzZippelPIT.decodeNatBin pn.2 with
      | none => rfl
      | some pg =>
          dsimp only [Option.bind, optToVal, valFst, valSnd]
          rw [valListLen_word, valNatLe_nat]
          by_cases hle : pg.1 ≤ pg.2.length
          · simp only [hle, decide_true, boolToVal]
            rw [valUnaryFromNatBounded_nat, valSpineLen_wordToVal]
            simp only [hle, ↓reduceIte, optToVal, valFst, valSnd]
            rw [valDecodeAlgGateListPrefix_word]
            cases SchwartzZippelPIT.decodeAlgGateListInt pn.1 pg.1 pg.2 with
            | none => rfl
            | some pgl =>
                dsimp only [Option.bind, optToVal, valFst, valSnd]
                rw [valDecodeNatBin_word]
                cases SchwartzZippelPIT.decodeNatBin pgl.2 with
                | none => rfl
                | some po => rfl
          · simp only [hle, decide_false, boolToVal]
            cases hgl : SchwartzZippelPIT.decodeAlgGateListInt pn.1 pg.1 pg.2 with
            | none => rfl
            | some pgl =>
                exact absurd (decodeAlgGateListInt_len_le pg.1 pg.2 hgl) hle

private theorem valDecodeAlgCircuitPrefix_size (xs : Val) :
    match valDecodeAlgCircuitPrefix xs with
    | .nil => True
    | .cons _ q =>
        encSize (valFst q) ≤ 64 * (encSize xs + 2) ^ 2 + 16 * encSize xs + 32 ∧
          encSize (valSnd q) ≤ encSize xs := by
  dsimp only [valDecodeAlgCircuitPrefix]
  have h1 := valDecodeNatBin_size xs
  cases hd1 : valDecodeNatBin xs with
  | nil => trivial
  | cons _ pn =>
      rw [hd1] at h1
      dsimp only
      have h2 := valDecodeNatBin_size (valSnd pn)
      cases hd2 : valDecodeNatBin (valSnd pn) with
      | nil => trivial
      | cons _ pg =>
          rw [hd2] at h2
          dsimp only
          cases valNatLe (.cons (valFst pg) (valListLen (valSnd pg))) with
          | nil => trivial
          | cons _ _ =>
              have hu := valUnaryFromNatBounded_size (valSnd pg) (valFst pg)
              cases hdu : valUnaryFromNatBounded (valSnd pg) (valFst pg) with
              | nil => trivial
              | cons _ cntU =>
                  rw [hdu] at hu
                  dsimp only
                  have hgl := valDecodeAlgGateListPrefix_size (valFst pn) cntU (valSnd pg)
                  cases hdgl : valDecodeAlgGateListPrefix (valFst pn) cntU (valSnd pg) with
                  | nil => trivial
                  | cons _ pgl =>
                      rw [hdgl] at hgl
                      dsimp only
                      have ho := valDecodeNatBin_size (valSnd pgl)
                      cases hdo : valDecodeNatBin (valSnd pgl) with
                      | nil => trivial
                      | cons _ po =>
                          rw [hdo] at ho
                          have hf1 := h1.1; have hs1 := h1.2
                          have hs2 := h2.2
                          have huc : valSpineLen cntU ≤ encSize xs := le_trans hu.2 (le_trans hs2 hs1)
                          have hr1 : encSize (valSnd pg) ≤ encSize xs := le_trans hs2 hs1
                          have hr2 : encSize (valSnd pgl) ≤ encSize xs := le_trans hgl.2 hr1
                          have hsp1 : (encSize (valSnd pg) + 2) * (valSpineLen cntU + 2) ≤ (encSize xs + 2) ^ 2 := by
                            nlinarith
                          have hgl1 : encSize (valFst pgl) ≤ 32 * (encSize xs + 2) ^ 2 + 8 := by
                            have := hgl.1; nlinarith
                          have ho1 : encSize (valFst po) ≤ 8 * encSize xs + 5 :=
                            le_trans ho.1 (by omega)
                          have hfst_c : ∀ x y : Val, valFst (.cons x y) = x := fun _ _ => rfl
                          have hsnd_c : ∀ x y : Val, valSnd (.cons x y) = y := fun _ _ => rfl
                          simp only [hfst_c, hsnd_c]
                          simp only [encSize]
                          exact ⟨by omega, le_trans ho.2 hr2⟩

/-- `valDecodeAlgCircuitPrefix` is `ValPolyComp`. -/
theorem vp_valDecodeAlgCircuitPrefix : ValPolyComp valDecodeAlgCircuitPrefix := by
  -- Stack at `hTail` (`vp_opt_bind` after `pg`): `a = .cons pg (.cons pn origXs)`.
  have hTail : ValPolyComp (fun a =>
      match valUnaryFromNatBounded (valSnd (valFst a)) (valFst (valFst a)) with
      | .nil => .nil
      | .cons _ cntU =>
          match valDecodeAlgGateListPrefix (valFst (valFst (valSnd a))) cntU (valSnd (valFst a)) with
          | .nil => .nil
          | .cons _ pgl =>
              match valDecodeNatBin (valSnd pgl) with
              | .nil => .nil
              | .cons _ po =>
                  .cons .nil (.cons (.cons (valFst (valFst (valSnd a)))
                    (.cons (valFst pgl) (valFst po))) (valSnd po))) :=
    vp_opt_bind
      (vp_map2 vp_valUnaryFromNatBounded (vp_sndOf vp_fst) (vp_fstOf vp_fst))
      (vp_opt_bind
        (vp_map2 vp_valDecodeAlgGateListPrefix
          (vp_fstOf (vp_fstOf vp_t2))
          (vp_pair vp_fst (vp_sndOf vp_p2)))
        (vp_opt_bind (vp_comp vp_valDecodeNatBin (vp_sndOf vp_fst))
          (vp_pair (vp_const .nil)
            (vp_pair (vp_pair (vp_fstOf (vp_fstOf (vp_sndOf (vp_sndOf vp_t2))))
              (vp_pair (vp_fstOf vp_p2) (vp_fstOf vp_fst))) (vp_sndOf vp_fst)))))
  have hPg : ValPolyComp (fun b =>
      match valDecodeNatBin (valSnd (valFst b)) with
      | .nil => .nil
      | .cons _ pg =>
          match valNatLe (.cons (valFst pg) (valListLen (valSnd pg))) with
          | .nil => .nil
          | .cons _ _ =>
              match valUnaryFromNatBounded (valSnd pg) (valFst pg) with
              | .nil => .nil
              | .cons _ cntU =>
                  match valDecodeAlgGateListPrefix (valFst (valFst b)) cntU (valSnd pg) with
                  | .nil => .nil
                  | .cons _ pgl =>
                      match valDecodeNatBin (valSnd pgl) with
                      | .nil => .nil
                      | .cons _ po =>
                          .cons .nil (.cons (.cons (valFst (valFst b))
                            (.cons (valFst pgl) (valFst po))) (valSnd po))) :=
    vp_opt_bind (vp_comp vp_valDecodeNatBin (vp_sndOf vp_fst))
      (vp_ite (vp_map2 vp_valNatLe (vp_fstOf vp_fst) (vp_comp vp_valListLen (vp_sndOf vp_fst))) hTail (vp_const .nil))
  exact (vp_opt_bind vp_valDecodeNatBin hPg : ValPolyComp valDecodeAlgCircuitPrefix)

private def decodeCircSeqStep (a : Val) : Val :=
  let st := valFst (valSnd a)
  match st with
  | .nil => .nil
  | .cons _ p =>
      let kU := valFst p
      let revCs := valFst (valSnd p)
      let rem := valSnd (valSnd p)
      let kU' := .cons .nil kU
      let k2 := let kv := valListLen kU'; valNatMul (.cons kv kv)
      match valDecodeAlgCircuitPrefix rem with
      | .nil => .nil
      | .cons _ q =>
          let c := valFst q
          let rem' := valSnd q
          match valNatEq (.cons (valFst c) k2) with
          | .nil => .nil
          | .cons _ _ => .cons .nil (.cons kU' (.cons (.cons c revCs) rem'))

private theorem vp_decodeCircSeqStep : ValPolyComp decodeCircSeqStep := by
  have hk2 : ValPolyComp (fun b =>
      let kv := valListLen (.cons .nil (valFst (valFst b)))
      valNatMul (.cons kv kv)) :=
    vp_let (vp_comp vp_valListLen (vp_pair (vp_const .nil) (vp_fstOf vp_fst)))
      (vp_map2 vp_valNatMul vp_fst vp_fst)
  have hbody : ValPolyComp (fun b =>
      match valDecodeAlgCircuitPrefix (valSnd (valSnd (valFst b))) with
      | .nil => .nil
      | .cons _ q =>
          match valNatEq (.cons (valFst (valFst q))
              (let kv := valListLen (.cons .nil (valFst (valFst b)));
               valNatMul (.cons kv kv))) with
          | .nil => .nil
          | .cons _ _ =>
              .cons .nil (.cons (.cons .nil (valFst (valFst b)))
                (.cons (.cons (valFst q) (valFst (valSnd (valFst b)))) (valSnd q)))) :=
    vp_opt_bind (vp_comp vp_valDecodeAlgCircuitPrefix (vp_sndOf (vp_sndOf vp_fst)))
      (vp_ite (vp_map2 vp_valNatEq (vp_fstOf (vp_fstOf vp_fst)) (vp_comp hk2 vp_snd))
        (vp_pair (vp_const .nil)
          (vp_pair (vp_pair (vp_const .nil) (vp_fstOf vp_p2))
            (vp_pair (vp_pair (vp_fstOf vp_fst) (vp_fstOf (vp_sndOf vp_p2))) (vp_sndOf vp_fst))))
        (vp_const .nil))
  exact (vp_opt_bind vp_p2 hbody : ValPolyComp decodeCircSeqStep)

/-- Decode a sequence of `N = valSpineLen nUnary` self-delimiting circuits `[C₁, ..., C_N]`
where each `C_k : AlgCircuit ℤ (k * k)` and nothing remains at the end. Returns `.cons .nil cs`. -/
def valDecodeAlgCircuitsSeq (nUnary xs : Val) : Val :=
  match valFoldAux decodeCircSeqStep nUnary (.cons .nil (.cons .nil (.cons .nil xs))) .nil with
  | .nil => .nil
  | .cons _ p =>
      let revCs := valFst (valSnd p)
      let rem := valSnd (valSnd p)
      match rem with
      | .nil => .cons .nil (valRev revCs)
      | .cons _ _ => .nil

/-- Word-level circuit-sequence decoder matching `valDecodeAlgCircuitsSeq`: decodes `remN` circuits
starting at index `k`, requiring arity `k * k` and empty remainder at the end. -/
def decodeAlgCircuitsWord : Nat → Nat → SATCertificate.Word →
    Option (List ((m : Nat) × IdealProofSystem.AlgCircuit ℤ m))
  | _, 0, w => if w.isEmpty then some [] else none
  | k, r + 1, w =>
      (decodeAlgCircuitPrefix w).bind fun p =>
        if p.1 = k * k then
          (decodeAlgCircuitsWord (k + 1) r p.2.2).map fun rest => ⟨p.1, p.2.1⟩ :: rest
        else none

/-- `decodeAlgCircuitsWord 1 N (cs.flatMap encodeAlgCircuitInt)` recovers `[C₁, ..., C_N]`. -/
theorem decodeAlgCircuitsWord_complete (C : (k : Nat) → IdealProofSystem.AlgCircuit ℤ (k * k)) :
    ∀ (k r : Nat),
      decodeAlgCircuitsWord k r
        ((List.range r).flatMap fun i => SchwartzZippelPIT.encodeAlgCircuitInt (C (k + i))) =
        some ((List.range r).map fun i => ⟨(k + i) * (k + i), C (k + i)⟩) := by
  have hC : ∀ a b : Nat, a = b →
      SchwartzZippelPIT.encodeAlgCircuitInt (C a) = SchwartzZippelPIT.encodeAlgCircuitInt (C b) := by
    intro a b hab; subst hab; rfl
  have hS : ∀ a b : Nat, a = b →
      (⟨a * a, C a⟩ : (m : Nat) × IdealProofSystem.AlgCircuit ℤ m) = ⟨b * b, C b⟩ := by
    intro a b hab; subst hab; rfl
  intro k r
  induction r generalizing k with
  | zero => simp [decodeAlgCircuitsWord]
  | succ r ih =>
      simp only [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.flatMap_cons,
        List.map_map, Function.comp_def, decodeAlgCircuitsWord]
      rw [decodeAlgCircuitPrefix_encodeAlgCircuitInt]
      dsimp only [Option.bind]
      simp only [↓reduceIte]
      have hsub : ((List.range r).map (fun x => x + 1)).flatMap
          (fun x => SchwartzZippelPIT.encodeAlgCircuitInt (C (k + x))) =
          (List.range r).flatMap fun i => SchwartzZippelPIT.encodeAlgCircuitInt (C (k + 1 + i)) := by
        simp only [List.flatMap_map]
        apply List.flatMap_congr
        intro i _
        exact hC _ _ (by omega)
      rw [hsub, ih (k + 1)]
      simp only [Option.map_some, Option.some.injEq, List.cons.injEq, true_and, List.map_map]
      apply List.map_congr_left
      intro i _
      exact hS _ _ (by omega)

/-- `valDecodeAlgCircuitsSeq (unaryVal N) (wordToVal w)` agrees with `decodeAlgCircuitsWord 1 N w`. -/
theorem valDecodeAlgCircuitsSeq_word (N : Nat) (w : SATCertificate.Word) :
    valDecodeAlgCircuitsSeq (unaryVal N) (wordToVal w) =
      optToVal (listToVal (fun p : (m : Nat) × IdealProofSystem.AlgCircuit ℤ m => algCircuitToVal p.2))
        (decodeAlgCircuitsWord 1 N w) := by
  have hgen : ∀ (r k : Nat) (accRev : List ((m : Nat) × IdealProofSystem.AlgCircuit ℤ m))
      (rem : SATCertificate.Word),
      match decodeAlgCircuitsWord (k + 1) r rem with
      | some p =>
          valFoldAux decodeCircSeqStep (unaryVal r)
              (.cons .nil (.cons (unaryVal k)
                (.cons (listToVal (fun q => algCircuitToVal q.2) accRev) (wordToVal rem)))) .nil =
            .cons .nil (.cons (unaryVal (k + r))
              (.cons (listToVal (fun q => algCircuitToVal q.2) (p.reverseAux accRev)) .nil))
      | none =>
          match valFoldAux decodeCircSeqStep (unaryVal r)
              (.cons .nil (.cons (unaryVal k)
                (.cons (listToVal (fun q => algCircuitToVal q.2) accRev) (wordToVal rem)))) .nil with
          | .nil => True
          | .cons _ p => ∃ a b, valSnd (valSnd p) = .cons a b := by
    have hfst_c : ∀ x y : Val, valFst (.cons x y) = x := fun _ _ => rfl
    have hsnd_c : ∀ x y : Val, valSnd (.cons x y) = y := fun _ _ => rfl
    have hnil_fold : ∀ u : Val, valFoldAux decodeCircSeqStep u .nil .nil = .nil := by
      intro u; induction u with | nil => rfl | cons _ t _ iht => exact iht
    intro r; induction r with
    | zero =>
        intro k accRev rem
        dsimp only [unaryVal, valFoldAux, decodeAlgCircuitsWord]
        cases rem with
        | nil => simp [wordToVal]
        | cons b bs =>
            dsimp only [List.isEmpty, ite_false]
            exact ⟨boolToVal b, wordToVal bs, rfl⟩
    | succ r ih =>
        intro k accRev rem
        have hstep_base : valFoldAux decodeCircSeqStep (unaryVal (r + 1))
            (.cons .nil (.cons (unaryVal k)
              (.cons (listToVal (fun q => algCircuitToVal q.2) accRev) (wordToVal rem)))) .nil =
            valFoldAux decodeCircSeqStep (unaryVal r)
              (decodeCircSeqStep (.cons .nil (.cons (.cons .nil (.cons (unaryVal k)
                (.cons (listToVal (fun q => algCircuitToVal q.2) accRev) (wordToVal rem)))) .nil)))
              .nil := rfl
        have hdec_step : decodeCircSeqStep (.cons .nil (.cons (.cons .nil (.cons (unaryVal k)
              (.cons (listToVal (fun q => algCircuitToVal q.2) accRev) (wordToVal rem)))) .nil)) =
            match decodeAlgCircuitPrefix rem with
            | none => .nil
            | some p =>
                if p.1 = (k + 1) * (k + 1) then
                  .cons .nil (.cons (unaryVal (k + 1))
                    (.cons (listToVal (fun q => algCircuitToVal q.2) (⟨p.1, p.2.1⟩ :: accRev))
                      (wordToVal p.2.2)))
                else .nil := by
          dsimp only [decodeCircSeqStep]
          simp only [hfst_c, hsnd_c]
          have hsucc : Val.cons .nil (unaryVal k) = unaryVal (k + 1) := rfl
          rw [hsucc, valListLen_eq, valSpineLen_unaryVal, valNatMul_nat, valDecodeAlgCircuitPrefix_word]
          cases decodeAlgCircuitPrefix rem with
          | none => rfl
          | some p =>
              dsimp only [optToVal]
              simp only [hfst_c, hsnd_c]
              have hf : valFst (algCircuitToVal p.2.1) = natToVal p.1 := rfl
              rw [hf, valNatEq_nat]
              by_cases heq : p.1 = (k + 1) * (k + 1)
              · simp [heq, boolToVal, listToVal]
              · simp [heq, boolToVal]
        dsimp only [decodeAlgCircuitsWord]
        rw [hstep_base, hdec_step]
        cases hdec : decodeAlgCircuitPrefix rem with
        | none =>
            dsimp only [Option.bind]
            rw [hnil_fold]
            trivial
        | some p =>
            dsimp only [Option.bind]
            by_cases heq : p.1 = (k + 1) * (k + 1)
            · simp only [heq, ↓reduceIte]
              have hrec := ih (k + 1) (⟨p.1, p.2.1⟩ :: accRev) p.2.2
              cases hrest : decodeAlgCircuitsWord (k + 2) r p.2.2 with
              | none =>
                  rw [hrest] at hrec
                  dsimp only [Option.map]
                  exact hrec
              | some rest =>
                  rw [hrest] at hrec
                  simp only [Option.map_some, List.reverseAux_cons]
                  rw [show k + (r + 1) = k + 1 + r from by omega]
                  exact hrec
            · simp only [heq, ↓reduceIte]
              rw [hnil_fold]
              trivial
  have h0 := hgen N 0 [] w
  dsimp only [unaryVal, listToVal] at h0
  dsimp only [valDecodeAlgCircuitsSeq]
  cases hres : decodeAlgCircuitsWord 1 N w with
  | none =>
      rw [show (0 + 1 : Nat) = 1 from rfl, hres] at h0
      cases hval : valFoldAux decodeCircSeqStep (unaryVal N)
          (.cons .nil (.cons .nil (.cons .nil (wordToVal w)))) .nil with
      | nil => rfl
      | cons _ p =>
          rw [hval] at h0
          rcases h0 with ⟨a, b, hab⟩
          dsimp only [optToVal]
          rw [hab]
  | some cs =>
      rw [show (0 + 1 : Nat) = 1 from rfl, hres] at h0
      rw [h0]
      dsimp only [optToVal, valFst, valSnd]
      have hrev : cs.reverseAux [] = cs.reverse := rfl
      rw [hrev, valRev_list, List.reverse_reverse]

/-- From `decodeAlgCircuitsWord k r w = some cs`, extract the exact indexwise family and length. -/
theorem decodeAlgCircuitsWord_spec :
    ∀ (k r : Nat) (w : SATCertificate.Word)
      {cs : List ((m : Nat) × IdealProofSystem.AlgCircuit ℤ m)},
      decodeAlgCircuitsWord k r w = some cs →
      cs.length = r ∧ ∀ i (hi : i < cs.length), cs[i].1 = (k + i) * (k + i) := by
  intro k r; induction r generalizing k with
  | zero =>
      intro w cs h
      dsimp only [decodeAlgCircuitsWord] at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst cs
      exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
      intro w cs h
      dsimp only [decodeAlgCircuitsWord] at h
      cases hdec : decodeAlgCircuitPrefix w with
      | none => rw [hdec] at h; simp at h
      | some p =>
          rw [hdec] at h
          dsimp only [Option.bind] at h
          by_cases heq : p.1 = k * k
          · simp only [heq, ↓reduceIte] at h
            cases htl : decodeAlgCircuitsWord (k + 1) r p.2.2 with
            | none => rw [htl] at h; simp at h
            | some rest =>
                rw [htl] at h
                simp only [Option.map_some, Option.some.injEq] at h
                subst cs
                obtain ⟨hlen, hget⟩ := ih (k + 1) p.2.2 htl
                refine ⟨by simp [hlen], fun i hi => ?_⟩
                cases i with
                | zero => simp [heq]
                | succ i' =>
                    have h1 := hget i' (by simp at hi; omega)
                    simp only [List.getElem_cons_succ] at h1 ⊢
                    rw [h1]; ring_nf
          · simp only [heq, ↓reduceIte] at h
            simp at h

private theorem valFoldBound_decodeCircSeq :
    ∀ (u st ctx : Val) (M : Nat),
      (match st with
        | .nil => 1 ≤ M
        | .cons hd p =>
            let kU := valFst p
            let revCs := valFst (valSnd p)
            let rem := valSnd (valSnd p)
            encSize hd + encSize kU + encSize revCs +
              (64 * (encSize rem + 2) ^ 2 + 16 * encSize rem + 40) * (valSpineLen u + 1) +
              encSize rem + 8 ≤ M) →
      valFoldBound decodeCircSeqStep u st ctx M := by
  intro u; induction u with
  | nil =>
      intro st ctx M hM
      cases st with
      | nil => simp only [valFoldBound]; exact hM
      | cons hd tl =>
          simp only [valFoldBound]
          have h1 : encSize tl ≤ encSize (valFst tl) + encSize (valFst (valSnd tl)) +
              encSize (valSnd (valSnd tl)) + 2 := by
            cases tl with
            | nil => simp [valFst, valSnd, encSize]
            | cons a b =>
                cases b with
                | nil => simp [valFst, valSnd, encSize]; omega
                | cons c d => simp [valFst, valSnd, encSize]; omega
          simp only [encSize] at hM ⊢
          omega
  | cons hd tl _ iht =>
      intro st ctx M hM
      cases st with
      | nil =>
          simp only [valFoldBound]
          exact ⟨hM, iht .nil ctx M hM⟩
      | cons a p =>
          have hsz_p : encSize p ≤ encSize (valFst p) + encSize (valFst (valSnd p)) +
              encSize (valSnd (valSnd p)) + 2 := by
            cases p with
            | nil => simp [valFst, valSnd, encSize]
            | cons u v =>
                cases v with
                | nil => simp [valFst, valSnd, encSize]; omega
                | cons x y => simp [valFst, valSnd, encSize]; omega
          have hcur : encSize (Val.cons a p) ≤ M := by simp only [encSize] at hM ⊢; omega
          refine ⟨hcur, ?_⟩
          have hdc := valDecodeAlgCircuitPrefix_size (valSnd (valSnd p))
          have hfst_c : ∀ x y : Val, valFst (.cons x y) = x := fun _ _ => rfl
          have hsnd_c : ∀ x y : Val, valSnd (.cons x y) = y := fun _ _ => rfl
          dsimp only [decodeCircSeqStep]
          simp only [hfst_c, hsnd_c]
          cases hres : valDecodeAlgCircuitPrefix (valSnd (valSnd p)) with
          | nil =>
              dsimp only
              apply iht .nil ctx M
              have := encSize_pos a
              omega
          | cons _ q =>
              rw [hres] at hdc
              dsimp only
              cases valNatEq (.cons (valFst (valFst q))
                  (let kv := valListLen (.cons .nil (valFst p)); valNatMul (.cons kv kv))) with
              | nil =>
                  dsimp only
                  apply iht .nil ctx M
                  have := encSize_pos a
                  omega
              | cons _ _ =>
                  dsimp only
                  apply iht (.cons .nil (.cons (.cons .nil (valFst p))
                    (.cons (.cons (valFst q) (valFst (valSnd p))) (valSnd q)))) ctx M
                  simp only [hfst_c, hsnd_c]
                  have ha_pos := encSize_pos a
                  have hnil_sz : encSize .nil = 1 := rfl
                  have h1 := hdc.1
                  have h2 := hdc.2
                  have hpoly : 64 * (encSize (valSnd q) + 2) ^ 2 + 16 * encSize (valSnd q) + 40 ≤
                      64 * (encSize (valSnd (valSnd p)) + 2) ^ 2 + 16 * encSize (valSnd (valSnd p)) + 40 := by
                    nlinarith
                  have hmul : (64 * (encSize (valSnd q) + 2) ^ 2 + 16 * encSize (valSnd q) + 40) *
                        (valSpineLen tl + 1) ≤
                      (64 * (encSize (valSnd (valSnd p)) + 2) ^ 2 + 16 * encSize (valSnd (valSnd p)) + 40) *
                        (valSpineLen tl + 1) :=
                    Nat.mul_le_mul_right _ hpoly
                  have hsp : valSpineLen (Val.cons hd tl) = 1 + valSpineLen tl := rfl
                  rw [hsp] at hM
                  have hsq : (64 * (encSize (valSnd (valSnd p)) + 2) ^ 2 + 16 * encSize (valSnd (valSnd p)) + 40) *
                        (1 + valSpineLen tl + 1) =
                      (64 * (encSize (valSnd (valSnd p)) + 2) ^ 2 + 16 * encSize (valSnd (valSnd p)) + 40) *
                        (valSpineLen tl + 1) +
                      (64 * (encSize (valSnd (valSnd p)) + 2) ^ 2 + 16 * encSize (valSnd (valSnd p)) + 40) := by
                    ring
                  have hk : encSize (Val.cons .nil (valFst p)) = 2 + encSize (valFst p) := rfl
                  have hr : encSize (Val.cons (valFst q) (valFst (valSnd p))) =
                      1 + encSize (valFst q) + encSize (valFst (valSnd p)) := rfl
                  omega

/-- `valDecodeAlgCircuitsSeq` is `ValPolyComp` on pairs `.cons nUnary xs`. -/
theorem vp_valDecodeAlgCircuitsSeq :
    ValPolyComp (fun p => valDecodeAlgCircuitsSeq (valFst p) (valSnd p)) := by
  have hfold : ValPolyComp (fun p =>
      valFoldAux decodeCircSeqStep (valFst p) (.cons .nil (.cons .nil (.cons .nil (valSnd p)))) .nil) :=
    vp_fold vp_decodeCircSeqStep
      ⟨128, 3, by decide, fun x ac ct => by
        apply valFoldBound_decodeCircSeq x ac ct
        cases ac with
        | nil =>
            have hpow : 1 ≤ encSize (Val.cons x (Val.cons .nil ct)) ^ 3 :=
              Nat.one_le_pow 3 _ (encSize_pos _)
            omega
        | cons hd p =>
            dsimp only [valFst, valSnd]
            have hp1 : encSize (valFst p) ≤ encSize p := by
              cases p with | nil => simp [valFst, encSize] | cons a b => simp [valFst, encSize]; omega
            have hp2 : encSize (valSnd p) ≤ encSize p := by
              cases p with | nil => simp [valSnd, encSize] | cons a b => simp [valSnd, encSize]
            have hp3 : encSize (valFst (valSnd p)) ≤ encSize (valSnd p) := by
              cases valSnd p with | nil => simp [valFst, encSize] | cons a b => simp [valFst, encSize]; omega
            have hp4 : encSize (valSnd (valSnd p)) ≤ encSize (valSnd p) := by
              cases valSnd p with | nil => simp [valSnd, encSize] | cons a b => simp [valSnd, encSize]
            let N := encSize (Val.cons x (Val.cons (Val.cons hd p) ct))
            have hxh : encSize hd ≤ N := by dsimp only [N, encSize]; omega
            have hxk : encSize (valFst p) ≤ N := by dsimp only [N, encSize]; omega
            have hxr : encSize (valFst (valSnd p)) ≤ N := by dsimp only [N, encSize]; omega
            have hxm : encSize (valSnd (valSnd p)) ≤ N := by dsimp only [N, encSize]; omega
            have hsp : valSpineLen x + 1 ≤ N := by
              have := valSpineLen_le_encSize x; dsimp only [N, encSize]; omega
            have hN7 : 7 ≤ N := by
              dsimp only [N, encSize]
              have := encSize_pos x; have := encSize_pos hd; have := encSize_pos p; have := encSize_pos ct
              omega
            have hpoly1 : (64 * (encSize (valSnd (valSnd p)) + 2) ^ 2 + 16 * encSize (valSnd (valSnd p)) + 40) ≤
                64 * (N + 2) ^ 2 + 16 * N + 40 := by nlinarith
            have hpoly2 : (64 * (N + 2) ^ 2 + 16 * N + 40) * (valSpineLen x + 1) ≤
                (64 * (N + 2) ^ 2 + 16 * N + 40) * N := Nat.mul_le_mul_left _ hsp
            have hpoly3 : (64 * (N + 2) ^ 2 + 16 * N + 40) * N ≤ 125 * N ^ 3 := by
              have hquad : 64 * (N + 2) ^ 2 + 16 * N + 40 ≤ 125 * N ^ 2 := by nlinarith
              calc (64 * (N + 2) ^ 2 + 16 * N + 40) * N ≤ (125 * N ^ 2) * N :=
                    Nat.mul_le_mul_right N hquad
                _ = 125 * N ^ 3 := by ring
            change encSize hd + encSize (valFst p) + encSize (valFst (valSnd p)) +
                (64 * (encSize (valSnd (valSnd p)) + 2) ^ 2 + 16 * encSize (valSnd (valSnd p)) + 40) *
                  (valSpineLen x + 1) +
                encSize (valSnd (valSnd p)) + 8 ≤ 128 * N ^ 3
            nlinarith⟩
      vp_fst (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) vp_snd)))
      (vp_const .nil)
  unfold valDecodeAlgCircuitsSeq
  exact vp_opt_bind hfold
    (vp_ite (vp_sndOf (vp_sndOf vp_fst)) (vp_const .nil)
      (vp_pair (vp_const .nil) (vp_comp vp_valRev (vp_fstOf (vp_sndOf vp_fst)))))

/-- Extract a dependent sequence `(k : Nat) → AlgCircuit ℤ (k * k)` from a successful
`decodeAlgCircuitsWord 1 N w = some cs` result, preserving circuit encodings up to `k ∈ 1..N`. -/
def extractCircuitsFamily (N : Nat) (cs : List ((m : Nat) × IdealProofSystem.AlgCircuit ℤ m))
    (hspec : cs.length = N ∧ ∀ i (hi : i < cs.length), cs[i].1 = (i + 1) * (i + 1)) :
    (k : Nat) → IdealProofSystem.AlgCircuit ℤ (k * k)
  | 0 => { gates := [], out := 0 }
  | i + 1 =>
      if hi : i < N then
        (hspec.2 i (by omega)) ▸ cs[i].2
      else { gates := [], out := 0 }

/-- Every decoded `i < N` component in `cs` equals `extractCircuitsFamily N cs hspec (i + 1)`. -/
theorem extractCircuitsFamily_eq (N : Nat)
    (cs : List ((m : Nat) × IdealProofSystem.AlgCircuit ℤ m))
    (hspec : cs.length = N ∧ ∀ i (hi : i < cs.length), cs[i].1 = (i + 1) * (i + 1)) :
    listToVal (fun p : (m : Nat) × IdealProofSystem.AlgCircuit ℤ m => algCircuitToVal p.2) cs =
      listToVal (fun i => algCircuitToVal (extractCircuitsFamily N cs hspec (i + 1)))
        (List.range N) := by
  have hmap_val : ∀ {α β : Type} (f : α → β) (enc : β → Val) (xs : List α),
      listToVal enc (xs.map f) = listToVal (fun x => enc (f x)) xs := by
    intro α β f enc xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp [listToVal, ih]
  have hmap : cs = (List.range N).map fun i =>
      ⟨(i + 1) * (i + 1), extractCircuitsFamily N cs hspec (i + 1)⟩ := by
    apply List.ext_getElem
    · simp [hspec.1]
    · intro i h1 _
      have hi : i < N := by rw [← hspec.1]; exact h1
      simp only [List.getElem_map]
      rw [List.getElem_range]
      dsimp only [extractCircuitsFamily]
      simp only [hi, ↓reduceDIte]
      rw [Sigma.ext_iff]
      exact ⟨hspec.2 i h1, (eqRec_heq _ _).symm⟩
  calc listToVal (fun p : (m : Nat) × IdealProofSystem.AlgCircuit ℤ m => algCircuitToVal p.2) cs
      = listToVal (fun p : (m : Nat) × IdealProofSystem.AlgCircuit ℤ m => algCircuitToVal p.2)
          ((List.range N).map fun i => ⟨(i + 1) * (i + 1), extractCircuitsFamily N cs hspec (i + 1)⟩) :=
        congrArg _ hmap
    _ = listToVal (fun i => algCircuitToVal (extractCircuitsFamily N cs hspec (i + 1))) (List.range N) :=
        hmap_val _ _ _

end CircuitCodecs

end PNP.KabanetsImpagliazzoPitUnSatCore
