import PNP.UniformEPrMANearMaxShamir
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Verified Polynomial-Time Compilation of `OracleCircuit`, `QBF`, and `shamirSelfCheck`

This module builds verified polynomial-time (`ValPolyComp`) compilers for the three verifier
subsystems required to discharge `KannanShamirBMRealizable.tvQBF_in_prMA_of_inPPoly`:

- **Section 1 (`OracleCircuit` Parsing and Pure Evaluation):** Canonical `Val` representations
  `gateToVal` and `circuitToVal`, verified polynomial-time compilation of `OracleCircuit.parse`
  (`valParseCircuit`) and `ConstructiveKarpLipton.evalPure` (`valEvalPure`).
- **Section 2 (`QBF` Codec, `Formula.mass`, and `arithEval`):** Tree-structured `Val` encoding
  `formulaToVal` supporting direct `vp_tree` compilation of `Formula.mass` (in unary,
  `valFormulaMassU`) and `SanthanamMA1LowerBound.arithEval` (`valArithEval`), together with a
  two-pass tokenizer/RPN compiler `valDecodeQBF` provably equivalent to
  `SelfReduciblePSPACE.decodeQBF`.
- **Section 3 (Shamir/Shen Self-Checker Compilation):** Verified polynomial-time compilation of
  `shamirOps`, `decodeShamirQuery`, `encodeShamirQuery`, `readPolyFromOracle`, `shamirOpStepOk`,
  `shamirLoopCheck`, `shamirSelfCheck`, and the paired `BinaryMachine` circuit verifier
  `shamirCircuitVerifier`, culminating in `shamirCircuitVerifier_valPolyComp`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformEPrMANearMaxCheck

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir

/-! ## Section 1: `OracleCircuit` Parsing and Pure Evaluation -/

section OracleCircuitComp

private theorem encSize_natToVal_le_of_lt_pow {k b : Nat} (h : k < 2 ^ b) :
    encSize (natToVal k) ≤ 4 * b + 1 := by
  have h1 := encSize_natToVal k
  have h2 := SanthanamMA1LowerBound.bitLen_le_of_lt_pow h
  omega

private theorem bitLen_le_self (n : Nat) : SanthanamMA1LowerBound.bitLen n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [SanthanamMA1LowerBound.bitLen_zero]
      | succ m =>
          rw [SanthanamMA1LowerBound.bitLen_div_two (Nat.succ_pos m)]
          by_cases hm0 : m = 0
          · subst hm0; simp [SanthanamMA1LowerBound.bitLen_zero]
          · exact Nat.succ_le_succ (Nat.le_trans
              (ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))) (by omega))

/-- Canonical `Val` encoding of an `OracleCircuit.Gate` using tags `0..5`. -/
def gateToVal : OracleCircuit.Gate → Val
  | .falsum => .cons .nil .nil
  | .verum => .cons (natToVal 1) .nil
  | .input i => .cons (natToVal 2) (natToVal i)
  | .neg i => .cons (natToVal 3) (natToVal i)
  | .conj i j => .cons (natToVal 4) (.cons (natToVal i) (natToVal j))
  | .oracle is => .cons (natToVal 5) (listToVal natToVal is)

/-- Canonical `Val` encoding of an `OracleCircuit.Circuit` as `(varCount, (gates, output))`. -/
def circuitToVal (C : OracleCircuit.Circuit) : Val :=
  .cons (natToVal C.varCount) (.cons (listToVal gateToVal C.gates) (natToVal C.output))

private def parseFieldStep (a : Val) : Val :=
  match valFst (valSnd a) with
  | .nil => .nil
  | .cons _ p =>
      match valParseUnary (valSnd p) with
      | .nil => .nil
      | .cons _ q => .cons .nil (.cons (.cons (valListLen (valFst q)) (valFst p)) (valSnd q))

/-- Parse `valSpineLen cntU` consecutive unary fields into `optToVal` of `(listToVal natToVal, rest)`. -/
def valParseFieldsBy (cntU xs : Val) : Val :=
  match valFoldAux parseFieldStep cntU (.cons .nil (.cons .nil xs)) .nil with
  | .nil => .nil
  | .cons _ p => .cons .nil (.cons (valRev (valFst p)) (valSnd p))

/-- `valParseFieldsBy` computes `OracleCircuit.parseFields (valSpineLen cntU) xs`. -/
theorem valParseFieldsBy_word (cntU : Val) (xs : Word) :
    valParseFieldsBy cntU (wordToVal xs) =
      optToVal (fun p : List Nat × Word => .cons (listToVal natToVal p.1) (wordToVal p.2))
        (OracleCircuit.parseFields (valSpineLen cntU) xs) := by
  have hnil : ∀ u : Val, valFoldAux parseFieldStep u .nil .nil = .nil := by
    intro u; induction u with | nil => rfl | cons _ _ _ iht => exact iht
  have hgen : ∀ (u : Val) (rev : List Nat) (rem : Word),
      (match valFoldAux parseFieldStep u (.cons .nil (.cons (listToVal natToVal rev) (wordToVal rem))) .nil with
      | Val.nil => Val.nil
      | Val.cons _ p => Val.cons Val.nil (Val.cons (valRev (valFst p)) (valSnd p))) =
      match OracleCircuit.parseFields (valSpineLen u) rem with
      | none => Val.nil
      | some (ys, tail) =>
          Val.cons Val.nil (Val.cons (listToVal natToVal (ys.reverseAux rev).reverse) (wordToVal tail)) := by
    intro u; induction u with
    | nil =>
        intro rev rem
        simp only [valFoldAux, valSpineLen, OracleCircuit.parseFields, valFst, valSnd,
          valRev_list, List.reverseAux_nil]
    | cons h t _ iht =>
        intro rev rem
        simp only [valSpineLen, Nat.add_comm 1, OracleCircuit.parseFields]
        let nxt := match valParseUnary (wordToVal rem) with
          | Val.nil => Val.nil
          | Val.cons _ q => Val.cons Val.nil (Val.cons (Val.cons (valListLen (valFst q))
              (listToVal natToVal rev)) (valSnd q))
        have hstep : valFoldAux parseFieldStep (.cons h t)
            (.cons .nil (.cons (listToVal natToVal rev) (wordToVal rem))) .nil =
            valFoldAux parseFieldStep t nxt .nil := rfl
        rw [hstep]; dsimp only [nxt]; rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
        cases OracleCircuit.parseUnary rem with
        | none => dsimp only [optToVal]; rw [hnil]; rfl
        | some q =>
            rcases q with ⟨v, tail⟩
            dsimp only [optToVal]
            have hvl : valListLen (valFst (.cons (unaryVal v) (wordToVal tail))) = natToVal v := by
              dsimp only [valFst]; rw [valListLen_eq, valSpineLen_unaryVal]
            change (match valFoldAux parseFieldStep t
              (Val.cons Val.nil (Val.cons (Val.cons (valListLen (valFst (.cons (unaryVal v) (wordToVal tail))))
                (listToVal natToVal rev)) (wordToVal tail))) .nil with
              | Val.nil => Val.nil
              | Val.cons _ p => Val.cons Val.nil (Val.cons (valRev (valFst p)) (valSnd p))) = _
            rw [hvl]
            have h1 := iht (v :: rev) tail
            dsimp only [listToVal] at h1; rw [h1]
            simp only [Bind.bind, Option.bind, pure]
            cases OracleCircuit.parseFields (valSpineLen t) tail with
            | none => rfl | some r => rfl
  have h0 := hgen cntU [] xs
  dsimp only [listToVal] at h0; dsimp only [valParseFieldsBy]; rw [h0]
  cases OracleCircuit.parseFields (valSpineLen cntU) xs with
  | none => rfl
  | some p =>
      dsimp only [optToVal]
      change Val.cons Val.nil (Val.cons (listToVal natToVal p.1.reverse.reverse) _) = _
      rw [List.reverse_reverse]

/-- Size bound for `valParseFieldsBy` on arbitrary `Val`. -/
theorem valParseFieldsBy_size (cntU xs : Val) :
    match valParseFieldsBy cntU xs with
    | .nil => True
    | .cons _ p =>
        encSize (valFst p) ≤ valSpineLen cntU * (4 * encSize xs + 6) + 1 ∧
        encSize (valSnd p) ≤ encSize xs := by
  have hg : ∀ (u ac : Val),
      (match ac with
        | .nil => True
        | .cons _ p => encSize (valSnd p) ≤ encSize xs) →
      match valFoldAux parseFieldStep u ac .nil with
      | .nil => True
      | .cons _ q =>
          encSize (valFst q) ≤ encSize (valFst (valSnd ac)) + valSpineLen u * (4 * encSize xs + 6) ∧
          encSize (valSnd q) ≤ encSize xs := by
    intro u; induction u with
    | nil =>
        intro ac hac
        cases ac with
        | nil => trivial
        | cons _ p => dsimp only [valFoldAux, valFst, valSnd, valSpineLen]; exact ⟨by omega, hac⟩
    | cons h t _ iht =>
        intro ac hac
        cases ac with
        | nil =>
            have hnil : ∀ v : Val, valFoldAux parseFieldStep v .nil .nil = .nil := by
              intro v; induction v with | nil => rfl | cons _ _ _ ihv => exact ihv
            rw [hnil]; trivial
        | cons a1 p =>
            have hpu := valParseUnary_size (valSnd p)
            cases hq : valParseUnary (valSnd p) with
            | nil =>
                have hst : valFoldAux parseFieldStep (.cons h t) (.cons a1 p) .nil =
                    valFoldAux parseFieldStep t .nil .nil := by
                  change valFoldAux parseFieldStep t (match valParseUnary (valSnd p) with
                    | .nil => .nil | .cons _ _ => _) .nil = _
                  rw [hq]
                have hnil : ∀ v : Val, valFoldAux parseFieldStep v .nil .nil = .nil := by
                  intro v; induction v with | nil => rfl | cons _ _ _ ihv => exact ihv
                rw [hst, hnil]; trivial
            | cons _ q =>
                rw [hq] at hpu
                have hst : valFoldAux parseFieldStep (.cons h t) (.cons a1 p) .nil =
                    valFoldAux parseFieldStep t
                      (.cons .nil (.cons (.cons (valListLen (valFst q)) (valFst p)) (valSnd q))) .nil := by
                  change valFoldAux parseFieldStep t (match valParseUnary (valSnd p) with
                    | .nil => .nil
                    | .cons _ q' => .cons .nil (.cons (.cons (valListLen (valFst q')) (valFst p)) (valSnd q'))) .nil = _
                  rw [hq]
                rw [hst]
                have hlen : encSize (valListLen (valFst q)) ≤ 4 * encSize xs + 5 := by
                  rw [valListLen_eq]
                  have h1 := encSize_natToVal (valSpineLen (valFst q))
                  have hbl := bitLen_le_self (valSpineLen (valFst q))
                  have hsp := valSpineLen_le_encSize (valSnd p)
                  omega
                have hres := iht (.cons .nil (.cons (.cons (valListLen (valFst q)) (valFst p)) (valSnd q)))
                  (Nat.le_trans hpu.2 hac)
                cases hfinal : valFoldAux parseFieldStep t
                    (.cons .nil (.cons (.cons (valListLen (valFst q)) (valFst p)) (valSnd q))) .nil with
                | nil => trivial
                | cons _ r =>
                    rw [hfinal] at hres
                    have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
                    have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
                    simp only [hf, hs, encSize, valSpineLen] at hres ⊢
                    rw [Nat.add_comm 1 (valSpineLen t), Nat.succ_mul]
                    exact ⟨by omega, hres.2⟩
  have h0 := hg cntU (.cons .nil (.cons .nil xs)) (Nat.le_refl _)
  dsimp only [valParseFieldsBy]
  cases hres : valFoldAux parseFieldStep cntU (.cons .nil (.cons .nil xs)) .nil with
  | nil => trivial
  | cons _ p =>
      rw [hres] at h0; dsimp only [valFst, valSnd, encSize] at h0 ⊢
      rw [encSize_valRev]; exact ⟨by omega, h0.2⟩

/-- `valParseFieldsBy` is `ValPolyComp` on pairs `.cons cntU xs`. -/
theorem vp_valParseFieldsBy : ValPolyComp (fun p => valParseFieldsBy (valFst p) (valSnd p)) := by
  have hstep : ValPolyComp parseFieldStep :=
    valPolyComp_congr (fun _ => rfl)
      (vp_opt_bind vp_p2
        (vp_opt_bind (vp_comp vp_valParseUnary (vp_sndOf vp_fst))
          (vp_pair (vp_const .nil)
            (vp_pair (vp_pair (vp_comp vp_valListLen (vp_fstOf vp_fst)) (vp_fstOf vp_p2)) (vp_sndOf vp_fst)))))
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound parseFieldStep xs acc ctx (16 * encSize (.cons xs (.cons acc ctx)) ^ 2 + 32) := by
    intro xs acc ctx
    set B := encSize acc
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        (match ac with
          | .nil => True
          | .cons _ p => encSize (valSnd p) ≤ B ∧
              encSize (valFst p) + encSize (valSnd p) + valSpineLen ys * (4 * B + 6) + 4 ≤ M) →
        valFoldBound parseFieldStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hinv
          refine ⟨hac, ?_⟩
          cases ac with
          | nil =>
              have : parseFieldStep (.cons h (.cons .nil ctx)) = .nil := rfl
              rw [this]; exact iht .nil M (by dsimp only [encSize] at hac ⊢; omega) trivial
          | cons a1 p =>
              have hpu := valParseUnary_size (valSnd p)
              cases hq : valParseUnary (valSnd p) with
              | nil =>
                  have hst : parseFieldStep (.cons h (.cons (.cons a1 p) ctx)) = .nil := by
                    change (match valParseUnary (valSnd p) with
                      | Val.nil => Val.nil | Val.cons _ _ => _) = Val.nil; rw [hq]
                  rw [hst]; exact iht .nil M (by dsimp only [encSize] at hac ⊢; omega) trivial
              | cons _ q =>
                  rw [hq] at hpu
                  have hst : parseFieldStep (.cons h (.cons (.cons a1 p) ctx)) =
                      .cons .nil (.cons (.cons (valListLen (valFst q)) (valFst p)) (valSnd q)) := by
                    change (match valParseUnary (valSnd p) with
                      | Val.nil => Val.nil
                      | Val.cons _ q' =>
                          Val.cons Val.nil (Val.cons (Val.cons (valListLen (valFst q')) (valFst p)) (valSnd q'))) = _
                    rw [hq]
                  rw [hst]
                  have hlen : encSize (valListLen (valFst q)) ≤ 4 * B + 5 := by
                    rw [valListLen_eq]
                    have h1 := encSize_natToVal (valSpineLen (valFst q))
                    have hbl := bitLen_le_self (valSpineLen (valFst q))
                    have hsp := valSpineLen_le_encSize (valSnd p)
                    omega
                  simp only [valSpineLen] at hinv
                  rw [Nat.add_comm 1 (valSpineLen t), Nat.succ_mul (valSpineLen t)] at hinv
                  rcases hinv with ⟨hinv1, hinv2⟩
                  have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
                  have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
                  exact iht _ M (by simp only [encSize]; omega)
                    ⟨Nat.le_trans hpu.2 hinv1, by simp only [hf, hs, encSize]; omega⟩
    refine hgen xs acc _ (by
      have := encSize_pos (.cons xs (.cons acc ctx))
      have hsq : encSize (.cons xs (.cons acc ctx)) ≤ encSize (.cons xs (.cons acc ctx)) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ this
      simp only [encSize] at hsq ⊢; omega) ?_
    cases acc with
    | nil => trivial
    | cons a1 p =>
        have hsp := valSpineLen_le_encSize xs
        have hp : encSize (valFst p) + encSize (valSnd p) ≤ encSize p + 1 := by
          cases p with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
        have hsq : encSize xs * B ≤ (encSize (.cons xs (.cons (.cons a1 p) ctx))) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by simp [encSize]; omega) (by dsimp only [B]; simp [encSize]; omega)
        have hlin : encSize xs ≤ (encSize (.cons xs (.cons (.cons a1 p) ctx))) ^ 2 := by
          have := encSize_pos (.cons xs (.cons (.cons a1 p) ctx))
          calc encSize xs ≤ encSize (.cons xs (.cons (.cons a1 p) ctx)) := by simp [encSize]; omega
            _ ≤ _ := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ this
        have hlin2 : encSize p ≤ (encSize (.cons xs (.cons (.cons a1 p) ctx))) ^ 2 := by
          have := encSize_pos (.cons xs (.cons (.cons a1 p) ctx))
          calc encSize p ≤ encSize (.cons xs (.cons (.cons a1 p) ctx)) := by simp [encSize]; omega
            _ ≤ _ := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ this
        refine ⟨by dsimp only [B, encSize]; omega, ?_⟩
        have hmul : valSpineLen xs * (4 * B + 6) ≤ 4 * (encSize xs * B) + 6 * encSize xs := by
          rw [Nat.mul_add]
          have h1 : valSpineLen xs * (4 * B) ≤ 4 * (encSize xs * B) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (valSpineLen xs) 4, Nat.mul_assoc]
            exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right B hsp)
          have h2 : valSpineLen xs * 6 ≤ 6 * encSize xs := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 6 hsp
          omega
        omega
  exact valPolyComp_congr (fun _ => rfl)
    (vp_opt_bind
      (vp_fold hstep ⟨48, 2, by decide, fun xs acc ctx => by
        have hpos := encSize_pos (.cons xs (.cons acc ctx))
        have h1 : 1 ≤ encSize (.cons xs (.cons acc ctx)) ^ 2 := by rw [Nat.pow_two]; nlinarith
        exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
        vp_fst (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) vp_snd)) (vp_const .nil))
      (vp_pair (vp_const .nil) (vp_pair (vp_comp vp_valRev (vp_fstOf vp_fst)) (vp_sndOf vp_fst))))

/-- Parse a single leading `OracleCircuit.Gate` from a binary `Val` word. -/
def valParseGate (xs : Val) : Val :=
  match xs with
  | .nil => .nil
  | .cons b0 t1 =>
      match t1 with
      | .nil => .nil
      | .cons b1 t2 =>
          match t2 with
          | .nil => .nil
          | .cons b2 tail =>
              match b0 with
              | .nil =>
                  match b1 with
                  | .nil =>
                      match b2 with
                      | .nil => .cons .nil (.cons (.cons .nil .nil) tail)
                      | .cons _ _ => .cons .nil (.cons (.cons (natToVal 1) .nil) tail)
                  | .cons _ _ =>
                      match valParseUnary tail with
                      | .nil => .nil
                      | .cons _ p =>
                          let tag := match b2 with | .nil => natToVal 2 | .cons _ _ => natToVal 3
                          .cons .nil (.cons (.cons tag (valListLen (valFst p))) (valSnd p))
              | .cons _ _ =>
                  match b1 with
                  | .cons _ _ => .nil
                  | .nil =>
                      match b2 with
                      | .nil =>
                          match valParseUnary tail with
                          | .nil => .nil
                          | .cons _ p1 =>
                              match valParseUnary (valSnd p1) with
                              | .nil => .nil
                              | .cons _ p2 =>
                                  .cons .nil (.cons (.cons (natToVal 4)
                                    (.cons (valListLen (valFst p1)) (valListLen (valFst p2)))) (valSnd p2))
                      | .cons _ _ =>
                          match valParseUnary tail with
                          | .nil => .nil
                          | .cons _ p1 =>
                              match valParseFieldsBy (valFst p1) (valSnd p1) with
                              | .nil => .nil
                              | .cons _ p2 =>
                                  .cons .nil (.cons (.cons (natToVal 5) (valFst p2)) (valSnd p2))

/-- `valParseGate` computes `OracleCircuit.parseGate` on `wordToVal`. -/
theorem valParseGate_word (xs : Word) :
    valParseGate (wordToVal xs) =
      optToVal (fun p : OracleCircuit.Gate × Word => .cons (gateToVal p.1) (wordToVal p.2))
        (OracleCircuit.parseGate xs) := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, tail⟩⟩⟩
  · rfl
  · cases b0 <;> rfl
  · cases b0 <;> cases b1 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2
    · rfl
    · rfl
    · simp only [wordToVal, boolToVal, valParseGate, OracleCircuit.parseGate]
      rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
      cases OracleCircuit.parseUnary tail with
      | none => rfl
      | some p =>
          simp only [optToVal, Option.map_some, valFst, valSnd, valListLen_eq, valSpineLen_unaryVal, gateToVal]
    · simp only [wordToVal, boolToVal, valParseGate, OracleCircuit.parseGate]
      rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
      cases OracleCircuit.parseUnary tail with
      | none => rfl
      | some p =>
          simp only [optToVal, Option.map_some, valFst, valSnd, valListLen_eq, valSpineLen_unaryVal, gateToVal]
    · simp only [wordToVal, boolToVal, valParseGate, OracleCircuit.parseGate, Bind.bind, Option.bind]
      rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
      cases OracleCircuit.parseUnary tail with
      | none => rfl
      | some p1 =>
          simp only [optToVal, valFst, valSnd, valListLen_eq, valSpineLen_unaryVal]
          rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
          cases OracleCircuit.parseUnary p1.2 with
          | none => rfl
          | some p2 =>
              simp only [optToVal, pure, valFst, valSnd, valListLen_eq, valSpineLen_unaryVal, gateToVal]
    · simp only [wordToVal, boolToVal, valParseGate, OracleCircuit.parseGate, Bind.bind, Option.bind]
      rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
      cases OracleCircuit.parseUnary tail with
      | none => rfl
      | some p1 =>
          simp only [optToVal, valFst, valSnd]
          rw [valParseFieldsBy_word, valSpineLen_unaryVal]
          cases OracleCircuit.parseFields p1.1 p1.2 with
          | none => rfl
          | some p2 => simp only [optToVal, pure, valFst, valSnd, gateToVal]
    · rfl
    · rfl

/-- Size bound for `valParseGate` on arbitrary `Val`. -/
theorem valParseGate_size (xs : Val) :
    match valParseGate xs with
    | .nil => True
    | .cons _ p =>
        encSize (valFst p) ≤ 10 * encSize xs ^ 2 + 32 ∧ encSize (valSnd p) ≤ encSize xs := by
  have hlen_le : ∀ v : Val, encSize (valListLen v) ≤ 4 * valSpineLen v + 5 := by
    intro v; rw [valListLen_eq]
    have h1 := encSize_natToVal (valSpineLen v)
    have hbl := bitLen_le_self (valSpineLen v); omega
  have h1s : encSize (natToVal 1) ≤ 8 := Nat.le_trans (encSize_natToVal_le_of_lt_pow (b := 1) (by decide)) (by decide)
  have h2s : encSize (natToVal 2) ≤ 12 := Nat.le_trans (encSize_natToVal_le_of_lt_pow (b := 2) (by decide)) (by decide)
  have h3s : encSize (natToVal 3) ≤ 12 := Nat.le_trans (encSize_natToVal_le_of_lt_pow (b := 2) (by decide)) (by decide)
  have h4s : encSize (natToVal 4) ≤ 16 := Nat.le_trans (encSize_natToVal_le_of_lt_pow (b := 3) (by decide)) (by decide)
  have h5s : encSize (natToVal 5) ≤ 16 := Nat.le_trans (encSize_natToVal_le_of_lt_pow (b := 3) (by decide)) (by decide)
  cases xs with
  | nil => trivial
  | cons b0 t1 =>
      cases t1 with
      | nil => trivial
      | cons b1 t2 =>
          cases t2 with
          | nil => trivial
          | cons b2 tail =>
              have htail : encSize tail ≤ encSize (.cons b0 (.cons b1 (.cons b2 tail))) := by
                simp only [encSize]; omega
              have hsp_t := valSpineLen_le_encSize tail
              have hsq_t : encSize tail ≤ encSize (.cons b0 (.cons b1 (.cons b2 tail))) ^ 2 := by
                have := encSize_pos (.cons b0 (.cons b1 (.cons b2 tail)))
                calc encSize tail ≤ encSize (.cons b0 (.cons b1 (.cons b2 tail))) := htail
                  _ ≤ _ := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ this
              cases b0 with
              | nil =>
                  cases b1 with
                  | nil =>
                      cases b2 with
                      | nil => dsimp only [valParseGate, valFst, valSnd, encSize]; exact ⟨by omega, htail⟩
                      | cons _ _ => dsimp only [valParseGate, valFst, valSnd, encSize]; exact ⟨by omega, htail⟩
                  | cons _ _ =>
                      have hpu := valParseUnary_size tail
                      cases hp : valParseUnary tail with
                      | nil => simp [valParseGate, hp]
                      | cons _ p =>
                          rw [hp] at hpu; have hl := hlen_le (valFst p)
                          simp only [valParseGate, hp]
                          have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
                          have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
                          cases b2 with
                          | nil =>
                              simp only [hf, hs]
                              have hsz1 : encSize (.cons (natToVal 2) (valListLen (valFst p))) =
                                  1 + encSize (natToVal 2) + encSize (valListLen (valFst p)) := rfl
                              rw [hsz1]; exact ⟨by omega, Nat.le_trans hpu.2 htail⟩
                          | cons _ _ =>
                              simp only [hf, hs]
                              have hsz1 : encSize (.cons (natToVal 3) (valListLen (valFst p))) =
                                  1 + encSize (natToVal 3) + encSize (valListLen (valFst p)) := rfl
                              rw [hsz1]; exact ⟨by omega, Nat.le_trans hpu.2 htail⟩
              | cons b0a b0b =>
                  cases b1 with
                  | cons _ _ => trivial
                  | nil =>
                      cases b2 with
                      | nil =>
                          have hpu1 := valParseUnary_size tail
                          cases hp1 : valParseUnary tail with
                          | nil => simp [valParseGate, hp1]
                          | cons _ p1 =>
                              rw [hp1] at hpu1
                              have hpu2 := valParseUnary_size (valSnd p1)
                              cases hp2 : valParseUnary (valSnd p1) with
                              | nil => simp [valParseGate, hp1, hp2]
                              | cons _ p2 =>
                                  rw [hp2] at hpu2
                                  have hl1 := hlen_le (valFst p1); have hl2 := hlen_le (valFst p2)
                                  have hsp2 := valSpineLen_le_encSize (valSnd p1)
                                  simp only [valParseGate, hp1, hp2]
                                  have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
                                  have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
                                  simp only [hf, hs]
                                  have hsz1 : encSize (.cons (natToVal 4)
                                      (.cons (valListLen (valFst p1)) (valListLen (valFst p2)))) =
                                      2 + encSize (natToVal 4) + encSize (valListLen (valFst p1)) +
                                        encSize (valListLen (valFst p2)) := by simp [encSize]; omega
                                  rw [hsz1]
                                  exact ⟨by omega, Nat.le_trans hpu2.2 (Nat.le_trans hpu1.2 htail)⟩
                      | cons b2a b2b =>
                          have hpu1 := valParseUnary_size tail
                          cases hp1 : valParseUnary tail with
                          | nil => simp [valParseGate, hp1]
                          | cons _ p1 =>
                              rw [hp1] at hpu1
                              have hpf := valParseFieldsBy_size (valFst p1) (valSnd p1)
                              cases hp2 : valParseFieldsBy (valFst p1) (valSnd p1) with
                              | nil => simp [valParseGate, hp1, hp2]
                              | cons _ p2 =>
                                  rw [hp2] at hpf
                                  have hmul : valSpineLen (valFst p1) * (4 * encSize (valSnd p1) + 6) ≤
                                      4 * encSize tail ^ 2 + 6 * encSize tail := by
                                    rw [Nat.mul_add]
                                    have hle1 : valSpineLen (valFst p1) ≤ encSize tail := Nat.le_trans hpu1.1 hsp_t
                                    have h1 : valSpineLen (valFst p1) * (4 * encSize (valSnd p1)) ≤
                                        4 * encSize tail ^ 2 := by
                                      rw [Nat.pow_two, ← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_assoc]
                                      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hle1 hpu1.2)
                                    have h2 : valSpineLen (valFst p1) * 6 ≤ 6 * encSize tail := by
                                      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 6 hle1
                                    omega
                                  have hsq_le : encSize tail ^ 2 ≤
                                      encSize (.cons (.cons b0a b0b) (.cons .nil (.cons (.cons b2a b2b) tail))) ^ 2 :=
                                    Nat.pow_le_pow_left htail 2
                                  simp only [valParseGate, hp1, hp2]
                                  have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
                                  have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
                                  simp only [hf, hs]
                                  have hsz1 : encSize (.cons (natToVal 5) (valFst p2)) =
                                      1 + encSize (natToVal 5) + encSize (valFst p2) := rfl
                                  rw [hsz1]
                                  exact ⟨by omega, Nat.le_trans hpf.2 (Nat.le_trans hpu1.2 htail)⟩

/-- `valParseGate` is `ValPolyComp`. -/
theorem vp_valParseGate : ValPolyComp valParseGate := by
  have hcomp :=
    vp_opt_bind vp_id
      (vp_opt_bind vp_fst
        (vp_opt_bind vp_fst
          (vp_ite (vp_fstOf vp_t3)
            (vp_ite (vp_fstOf vp_p3) (vp_const .nil)
              (vp_ite (vp_fstOf vp_p2)
                (vp_opt_bind (vp_comp vp_valParseUnary vp_fst)
                  (vp_opt_bind (vp_map2 vp_valParseFieldsBy (vp_fstOf vp_fst) (vp_sndOf vp_fst))
                    (vp_pair (vp_const .nil)
                      (vp_pair (vp_pair (vp_const (natToVal 5)) (vp_fstOf vp_fst)) (vp_sndOf vp_fst)))))
                (vp_opt_bind (vp_comp vp_valParseUnary vp_fst)
                  (vp_opt_bind (vp_comp vp_valParseUnary (vp_sndOf vp_fst))
                    (vp_pair (vp_const .nil)
                      (vp_pair (vp_pair (vp_const (natToVal 4))
                        (vp_pair (vp_comp vp_valListLen (vp_fstOf vp_p2)) (vp_comp vp_valListLen (vp_fstOf vp_fst))))
                        (vp_sndOf vp_fst)))))))
            (vp_ite (vp_fstOf vp_p3)
              (vp_opt_bind (vp_comp vp_valParseUnary vp_fst)
                (vp_pair (vp_const .nil)
                  (vp_pair (vp_pair (vp_ite (vp_fstOf vp_p3) (vp_const (natToVal 3)) (vp_const (natToVal 2)))
                    (vp_comp vp_valListLen (vp_fstOf vp_fst))) (vp_sndOf vp_fst))))
              (vp_ite (vp_fstOf vp_p2)
                (vp_pair (vp_const .nil) (vp_pair (vp_const (.cons (natToVal 1) .nil)) vp_fst))
                (vp_pair (vp_const .nil) (vp_pair (vp_const (.cons .nil .nil)) vp_fst)))))))
  exact valPolyComp_congr (fun xs => by
    cases xs with
    | nil => rfl
    | cons b0 t1 =>
        cases t1 with
        | nil => rfl
        | cons b1 t2 =>
            cases t2 with
            | nil => rfl
            | cons b2 tail =>
                have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
                have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
                simp only [valParseGate, hf, hs]
                cases b0 with
                | nil =>
                    cases b1 with
                    | nil => cases b2 <;> rfl
                    | cons _ _ =>
                        cases valParseUnary tail with
                        | nil => rfl
                        | cons _ _ => simp only [hf, hs]; cases b2 <;> rfl
                | cons _ _ =>
                    cases b1 with
                    | cons _ _ => rfl
                    | nil =>
                        cases b2 with
                        | nil =>
                            cases valParseUnary tail with
                            | nil => rfl
                            | cons _ p1 =>
                                simp only [hf, hs]
                                cases valParseUnary (valSnd p1) with
                                | nil => rfl
                                | cons _ _ => simp only [hf, hs]
                        | cons _ _ =>
                            cases valParseUnary tail with
                            | nil => rfl
                            | cons _ p1 =>
                                simp only [hf, hs]
                                cases valParseFieldsBy (valFst p1) (valSnd p1) with
                                | nil => rfl
                                | cons _ _ => simp only [hf, hs]) hcomp

private def parseGatesStep (a : Val) : Val :=
  match valFst (valSnd a) with
  | .nil => .nil
  | .cons _ p =>
      match valParseGate (valSnd p) with
      | .nil => .nil
      | .cons _ q => .cons .nil (.cons (.cons (valFst q) (valFst p)) (valSnd q))

/-- Parse `valSpineLen cntU` consecutive gates into `optToVal` of `(listToVal gateToVal, rest)`. -/
def valParseGatesBy (cntU xs : Val) : Val :=
  match valFoldAux parseGatesStep cntU (.cons .nil (.cons .nil xs)) .nil with
  | .nil => .nil
  | .cons _ p => .cons .nil (.cons (valRev (valFst p)) (valSnd p))

/-- `valParseGatesBy` computes `OracleCircuit.parseGates (valSpineLen cntU) xs`. -/
theorem valParseGatesBy_word (cntU : Val) (xs : Word) :
    valParseGatesBy cntU (wordToVal xs) =
      optToVal (fun p : List OracleCircuit.Gate × Word => .cons (listToVal gateToVal p.1) (wordToVal p.2))
        (OracleCircuit.parseGates (valSpineLen cntU) xs) := by
  have hnil : ∀ u : Val, valFoldAux parseGatesStep u .nil .nil = .nil := by
    intro u; induction u with | nil => rfl | cons _ _ _ iht => exact iht
  have hgen : ∀ (u : Val) (rev : List OracleCircuit.Gate) (rem : Word),
      (match valFoldAux parseGatesStep u (.cons .nil (.cons (listToVal gateToVal rev) (wordToVal rem))) .nil with
      | Val.nil => Val.nil
      | Val.cons _ p => Val.cons Val.nil (Val.cons (valRev (valFst p)) (valSnd p))) =
      match OracleCircuit.parseGates (valSpineLen u) rem with
      | none => Val.nil
      | some (gs, tail) =>
          Val.cons Val.nil (Val.cons (listToVal gateToVal (gs.reverseAux rev).reverse) (wordToVal tail)) := by
    intro u; induction u with
    | nil =>
        intro rev rem
        simp only [valFoldAux, valSpineLen, OracleCircuit.parseGates, valFst, valSnd,
          valRev_list, List.reverseAux_nil]
    | cons h t _ iht =>
        intro rev rem
        simp only [valSpineLen, Nat.add_comm 1, OracleCircuit.parseGates]
        let nxt := match valParseGate (wordToVal rem) with
          | Val.nil => Val.nil
          | Val.cons _ q => Val.cons Val.nil (Val.cons (Val.cons (valFst q)
              (listToVal gateToVal rev)) (valSnd q))
        have hstep : valFoldAux parseGatesStep (.cons h t)
            (.cons .nil (.cons (listToVal gateToVal rev) (wordToVal rem))) .nil =
            valFoldAux parseGatesStep t nxt .nil := rfl
        rw [hstep]; dsimp only [nxt]; rw [valParseGate_word]
        cases OracleCircuit.parseGate rem with
        | none => dsimp only [optToVal]; rw [hnil]; rfl
        | some q =>
            rcases q with ⟨g, tail⟩
            dsimp only [optToVal]
            change (match valFoldAux parseGatesStep t
              (Val.cons Val.nil
                (Val.cons (Val.cons (gateToVal g) (listToVal gateToVal rev)) (wordToVal tail))) .nil with
              | Val.nil => Val.nil
              | Val.cons _ p => Val.cons Val.nil (Val.cons (valRev (valFst p)) (valSnd p))) = _
            have h1 := iht (g :: rev) tail
            dsimp only [listToVal] at h1; rw [h1]
            simp only [Bind.bind, Option.bind, pure]
            cases OracleCircuit.parseGates (valSpineLen t) tail with
            | none => rfl | some r => rfl
  have h0 := hgen cntU [] xs
  dsimp only [listToVal] at h0; dsimp only [valParseGatesBy]; rw [h0]
  cases OracleCircuit.parseGates (valSpineLen cntU) xs with
  | none => rfl
  | some p =>
      dsimp only [optToVal]
      change Val.cons Val.nil (Val.cons (listToVal gateToVal p.1.reverse.reverse) _) = _
      rw [List.reverse_reverse]

/-- `valParseGatesBy` is `ValPolyComp` on pairs `.cons cntU xs`. -/
theorem vp_valParseGatesBy : ValPolyComp (fun p => valParseGatesBy (valFst p) (valSnd p)) := by
  have hstep : ValPolyComp parseGatesStep :=
    valPolyComp_congr (fun _ => rfl)
      (vp_opt_bind vp_p2
        (vp_opt_bind (vp_comp vp_valParseGate (vp_sndOf vp_fst))
          (vp_pair (vp_const .nil)
            (vp_pair (vp_pair (vp_fstOf vp_fst) (vp_fstOf vp_p2)) (vp_sndOf vp_fst)))))
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound parseGatesStep xs acc ctx (48 * encSize (.cons xs (.cons acc ctx)) ^ 3 + 48) := by
    intro xs acc ctx
    set B := encSize acc
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        (match ac with
          | .nil => True
          | .cons _ p => encSize (valSnd p) ≤ B ∧
              encSize (valFst p) + encSize (valSnd p) + valSpineLen ys * (10 * B ^ 2 + 34) + 4 ≤ M) →
        valFoldBound parseGatesStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hinv
          refine ⟨hac, ?_⟩
          cases ac with
          | nil =>
              have : parseGatesStep (.cons h (.cons .nil ctx)) = .nil := rfl
              rw [this]; exact iht .nil M (by dsimp only [encSize] at hac ⊢; omega) trivial
          | cons a1 p =>
              have hpg := valParseGate_size (valSnd p)
              cases hq : valParseGate (valSnd p) with
              | nil =>
                  have hst : parseGatesStep (.cons h (.cons (.cons a1 p) ctx)) = .nil := by
                    change (match valParseGate (valSnd p) with
                      | Val.nil => Val.nil | Val.cons _ _ => _) = Val.nil; rw [hq]
                  rw [hst]; exact iht .nil M (by dsimp only [encSize] at hac ⊢; omega) trivial
              | cons _ q =>
                  rw [hq] at hpg
                  have hst : parseGatesStep (.cons h (.cons (.cons a1 p) ctx)) =
                      .cons .nil (.cons (.cons (valFst q) (valFst p)) (valSnd q)) := by
                    change (match valParseGate (valSnd p) with
                      | Val.nil => Val.nil
                      | Val.cons _ q' => Val.cons Val.nil (Val.cons (Val.cons (valFst q') (valFst p)) (valSnd q'))) = _
                    rw [hq]
                  rw [hst]
                  have hsq : encSize (valSnd p) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hinv.1 2
                  simp only [valSpineLen] at hinv
                  rw [Nat.add_comm 1 (valSpineLen t), Nat.succ_mul (valSpineLen t)] at hinv
                  rcases hinv with ⟨hinv1, hinv2⟩
                  have hmul_le : 10 * encSize (valSnd p) ^ 2 ≤ 10 * B ^ 2 := Nat.mul_le_mul_left 10 hsq
                  have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
                  have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
                  exact iht _ M (by simp only [encSize]; omega)
                    ⟨Nat.le_trans hpg.2 hinv1, by simp only [hf, hs, encSize]; omega⟩
    set S := encSize (.cons xs (.cons acc ctx))
    have hSpos : 1 ≤ S := encSize_pos _
    have hS13 : S ≤ S ^ 3 := by
      calc S ≤ S * S := Nat.le_mul_of_pos_right S hSpos
        _ ≤ S * S * S := Nat.le_mul_of_pos_right (S * S) hSpos
        _ = S ^ 3 := by ring
    refine hgen xs acc _ (by
      have : encSize acc ≤ S := by dsimp only [S, encSize]; omega
      omega) ?_
    cases acc with
    | nil => trivial
    | cons _ p =>
        have hsp := valSpineLen_le_encSize xs
        have hp : encSize (valFst p) + encSize (valSnd p) ≤ encSize p + 1 := by
          cases p with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
        have hxsS : encSize xs ≤ S := by dsimp only [S, encSize]; omega
        have hBS : B ≤ S := by dsimp only [B, S, encSize]; omega
        have hpS : encSize p ≤ S := by dsimp only [S, encSize]; omega
        have hmul : valSpineLen xs * (10 * B ^ 2 + 34) ≤ 10 * S ^ 3 + 34 * S := by
          rw [Nat.mul_add]
          have h1 : valSpineLen xs * (10 * B ^ 2) ≤ 10 * S ^ 3 := by
            have hle : valSpineLen xs * B ^ 2 ≤ S * S ^ 2 :=
              Nat.mul_le_mul (Nat.le_trans hsp hxsS) (Nat.pow_le_pow_left hBS 2)
            have : S * S ^ 2 = S ^ 3 := by ring
            rw [← Nat.mul_assoc, Nat.mul_comm (valSpineLen xs) 10, Nat.mul_assoc]
            omega
          have h2 : valSpineLen xs * 34 ≤ 34 * S := by
            have := Nat.le_trans hsp hxsS; omega
          omega
        refine ⟨by dsimp only [B, encSize]; omega, by omega⟩
  exact valPolyComp_congr (fun _ => rfl)
    (vp_opt_bind
      (vp_fold hstep ⟨96, 3, by decide, fun xs acc ctx => by
        have hpos := encSize_pos (.cons xs (.cons acc ctx))
        have h1 : 1 ≤ encSize (.cons xs (.cons acc ctx)) ^ 3 := by
          have : 1 * 1 * 1 ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hpos hpos) hpos
          simpa [Nat.pow_succ] using this
        exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
        vp_fst (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) vp_snd)) (vp_const .nil))
      (vp_pair (vp_const .nil) (vp_pair (vp_comp vp_valRev (vp_fstOf vp_fst)) (vp_sndOf vp_fst))))

private def oracleArgsValidStep (a : Val) : Val :=
  valAnd (.cons (valFst (valSnd a)) (valNatLt (.cons (valFst a) (valSnd (valSnd a)))))

/-- Check `OracleCircuit.Gate.valid vc pred g` on canonical `Val` encodings. -/
def valGateValid (vc pred g : Val) : Val :=
  let tag := valFst g; let pay := valSnd g
  match valNatEq (.cons tag .nil) with
  | .cons _ _ => valTrue
  | .nil =>
      match valNatEq (.cons tag (natToVal 1)) with
      | .cons _ _ => valTrue
      | .nil =>
          match valNatEq (.cons tag (natToVal 2)) with
          | .cons _ _ => valNatLt (.cons pay vc)
          | .nil =>
              match valNatEq (.cons tag (natToVal 3)) with
              | .cons _ _ => valNatLt (.cons pay pred)
              | .nil =>
                  match valNatEq (.cons tag (natToVal 4)) with
                  | .cons _ _ =>
                      valAnd (.cons (valNatLt (.cons (valFst pay) pred)) (valNatLt (.cons (valSnd pay) pred)))
                  | .nil => valFoldAux oracleArgsValidStep pay valTrue pred

/-- `valGateValid` agrees with `OracleCircuit.Gate.valid` on canonical encodings. -/
theorem valGateValid_gate (vc pred : Nat) (g : OracleCircuit.Gate) :
    valGateValid (natToVal vc) (natToVal pred) (gateToVal g) = boolToVal (g.valid vc pred) := by
  have hall : ∀ (is : List Nat) (ok : Bool),
      valFoldAux oracleArgsValidStep (listToVal natToVal is) (boolToVal ok) (natToVal pred) =
      boolToVal (ok && is.all fun i => decide (i < pred)) := by
    intro is; induction is with
    | nil => intro ok; simp [listToVal, valFoldAux]
    | cons i tl ih =>
        intro ok
        change valFoldAux oracleArgsValidStep (listToVal natToVal tl)
          (valAnd (.cons (boolToVal ok) (valNatLt (.cons (natToVal i) (natToVal pred))))) (natToVal pred) = _
        rw [valNatLt_nat, valAnd_bool, ih]
        simp [Bool.and_assoc]
  cases g with
  | falsum =>
      dsimp only [valGateValid, gateToVal, valFst, valSnd, OracleCircuit.Gate.valid]
      rw [← natToVal_zero, valNatEq_nat]; rfl
  | verum =>
      dsimp only [valGateValid, gateToVal, valFst, valSnd, OracleCircuit.Gate.valid]
      rw [← natToVal_zero, valNatEq_nat, valNatEq_nat]; rfl
  | input i =>
      dsimp only [valGateValid, gateToVal, valFst, valSnd, OracleCircuit.Gate.valid]
      rw [← natToVal_zero, valNatEq_nat, valNatEq_nat, valNatEq_nat]; dsimp only [boolToVal]
      exact valNatLt_nat i vc
  | neg i =>
      dsimp only [valGateValid, gateToVal, valFst, valSnd, OracleCircuit.Gate.valid]
      rw [← natToVal_zero, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]; dsimp only [boolToVal]
      exact valNatLt_nat i pred
  | conj i j =>
      dsimp only [valGateValid, gateToVal, valFst, valSnd, OracleCircuit.Gate.valid]
      rw [← natToVal_zero, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
      simp only [show ¬(4 = 0) by decide, show ¬(4 = 1) by decide, show ¬(4 = 2) by decide,
        show ¬(4 = 3) by decide, decide_false, decide_true, boolToVal]
      rw [valNatLt_nat, valNatLt_nat, valAnd_bool]; congr 1
      by_cases h1 : i < pred <;> by_cases h2 : j < pred <;> simp [h1, h2]
  | oracle is =>
      dsimp only [valGateValid, gateToVal, valFst, valSnd, OracleCircuit.Gate.valid]
      rw [← natToVal_zero, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
      simp only [show ¬(5 = 0) by decide, show ¬(5 = 1) by decide, show ¬(5 = 2) by decide,
        show ¬(5 = 3) by decide, show ¬(5 = 4) by decide, decide_false, boolToVal]
      have h0 := hall is true; simpa [boolToVal, valTrue] using h0

/-- `valGateValid` is `ValPolyComp` on triples `.cons vc (.cons pred g)`. -/
theorem vp_valGateValid :
    ValPolyComp (fun a => valGateValid (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hor : ValPolyComp oracleArgsValidStep :=
    vp_map2 vp_valAnd vp_p2 (vp_map2 vp_valNatLt vp_fst vp_t2)
  have hfold : ValPolyComp (fun a =>
      valFoldAux oracleArgsValidStep (valSnd (valSnd (valSnd a))) valTrue (valFst (valSnd a))) :=
    vp_fold hor ⟨4, 1, by decide, fun xs acc ctx => by
      have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M → 3 ≤ M →
          valFoldBound oracleArgsValidStep ys ac ctx M := by
        intro ys; induction ys with
        | nil => intro ac M ha _; exact ha
        | cons h t _ iht => intro ac M ha hM; exact ⟨ha, iht _ M (Nat.le_trans (encSize_valAnd_le _) hM) hM⟩
      have := encSize_pos (.cons xs (.cons acc ctx))
      exact hgen xs acc _ (by simp [encSize]; omega) (by simp [encSize]; omega)⟩
      (vp_sndOf vp_t2) (vp_const valTrue) vp_p2
  have hcomp :=
    vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const .nil)) (vp_const valTrue)
      (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 1))) (vp_const valTrue)
        (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 2)))
          (vp_map2 vp_valNatLt (vp_sndOf vp_t2) vp_fst)
          (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 3)))
            (vp_map2 vp_valNatLt (vp_sndOf vp_t2) vp_p2)
            (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 4)))
              (vp_map2 vp_valAnd
                (vp_map2 vp_valNatLt (vp_fstOf (vp_sndOf vp_t2)) vp_p2)
                (vp_map2 vp_valNatLt (vp_sndOf (vp_sndOf vp_t2)) vp_p2))
              hfold))))
  exact valPolyComp_congr (fun a => by
    have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    simp only [valGateValid, hf, hs]
    cases valNatEq (.cons (valFst (valSnd (valSnd a))) .nil) with
    | cons _ _ => rfl
    | nil =>
        cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 1)) with
        | cons _ _ => rfl
        | nil =>
            cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 2)) with
            | cons _ _ => rfl
            | nil =>
                cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 3)) with
                | cons _ _ => rfl
                | nil => cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 4)) <;> rfl) hcomp

private def wfGateStep (a : Val) : Val :=
  let g := valFst a; let ac := valFst (valSnd a); let vc := valSnd (valSnd a)
  .cons (valAnd (.cons (valFst ac) (valGateValid vc (valSnd ac) g))) (valNatSucc (valSnd ac))

/-- Check `OracleCircuit.Circuit.WellFormed` on a `circuitToVal`-encoded circuit. -/
def valCircuitWF (c : Val) : Val :=
  let vc := valFst c; let gs := valFst (valSnd c); let out := valSnd (valSnd c)
  valAnd (.cons (valNatLt (.cons out (valListLen gs)))
    (valFst (valFoldAux wfGateStep gs (.cons valTrue .nil) vc)))

/-- `valCircuitWF` decides `OracleCircuit.Circuit.WellFormed` on `circuitToVal C`. -/
theorem valCircuitWF_circuit (C : OracleCircuit.Circuit) :
    valCircuitWF (circuitToVal C) = boolToVal (decide C.WellFormed) := by
  have hgen : ∀ (gs : List OracleCircuit.Gate) (ok : Bool) (k : Nat),
      valFst (valFoldAux wfGateStep (listToVal gateToVal gs) (.cons (boolToVal ok) (natToVal k))
        (natToVal C.varCount)) =
      boolToVal (ok && decide (∀ i : Fin gs.length, (gs[i.val]).valid C.varCount (k + i.val) = true)) := by
    intro gs; induction gs with
    | nil =>
        intro ok k
        simp [listToVal, valFoldAux, valFst]
    | cons g rest ih =>
        intro ok k
        change valFst (valFoldAux wfGateStep (listToVal gateToVal rest)
          (.cons (valAnd (.cons (boolToVal ok) (valGateValid (natToVal C.varCount) (natToVal k) (gateToVal g))))
            (valNatSucc (natToVal k))) (natToVal C.varCount)) = _
        rw [valGateValid_gate, valAnd_bool, valNatSucc_nat, ih]
        congr 1; rw [Bool.and_assoc]; congr 1
        refine Bool.eq_iff_iff.mpr ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hg, hrest⟩ ⟨i, hi⟩
          cases i with
          | zero => simpa using hg
          | succ j =>
              have := hrest ⟨j, Nat.lt_of_succ_lt_succ hi⟩
              simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · intro hall
          refine ⟨by simpa using hall ⟨0, Nat.succ_pos _⟩, fun ⟨j, hj⟩ => ?_⟩
          have := hall ⟨j + 1, Nat.succ_lt_succ hj⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  have h0 := hgen C.gates true 0
  simp only [Nat.zero_add, Bool.true_and, natToVal_zero] at h0
  dsimp only [valCircuitWF, circuitToVal, valFst, valSnd]
  rw [valListLen_list, valNatLt_nat]
  change valAnd (.cons (boolToVal (decide (C.output < C.gates.length)))
    (valFst (valFoldAux wfGateStep (listToVal gateToVal C.gates)
      (Val.cons (boolToVal true) Val.nil) (natToVal C.varCount)))) = _
  rw [h0, valAnd_bool]
  congr 1
  by_cases h1 : C.output < C.gates.length <;>
    by_cases h2 : ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true <;>
    simp [OracleCircuit.Circuit.WellFormed, h1, h2]

/-- `valCircuitWF` is `ValPolyComp`. -/
theorem vp_valCircuitWF : ValPolyComp valCircuitWF := by
  have hstep : ValPolyComp wfGateStep :=
    vp_pair (vp_map2 vp_valAnd (vp_fstOf vp_p2) (vp_map3 vp_valGateValid vp_t2 (vp_sndOf vp_p2) vp_fst))
      (vp_comp vp_valNatSucc (vp_sndOf vp_p2))
  have hlen1 : valSpineLen (natToVal 1) = 1 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length,
      SanthanamMA1LowerBound.bitLen_div_two (by decide)]
    simp [SanthanamMA1LowerBound.bitLen]
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound wfGateStep xs acc ctx (16 * encSize (.cons xs (.cons acc ctx)) + 16) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M →
        4 * (valSpineLen (valSnd ac) + 2 * valSpineLen ys + 1) + 6 ≤ M →
        valFoldBound wfGateStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M ha _; exact ha
      | cons h t _ iht =>
          intro ac M ha hM
          refine ⟨ha, ?_⟩
          have hadd := valNatAdd_bits_and_len (valSnd ac) (natToVal 1)
          have hsz := encSize_of_valIsBits hadd.1
          have hsp := hadd.2
          have hok := encSize_valAnd_le (.cons (valFst ac) (valGateValid ctx (valSnd ac) h))
          simp only [valSpineLen] at hM
          have hns : encSize (wfGateStep (.cons h (.cons ac ctx))) ≤ M := by
            change 1 + encSize (valAnd (.cons (valFst ac) (valGateValid ctx (valSnd ac) h))) +
              encSize (valNatAdd (.cons (valSnd ac) (natToVal 1))) ≤ M
            omega
          have hsp2 : valSpineLen (valSnd (wfGateStep (.cons h (.cons ac ctx)))) ≤
              max (valSpineLen (valSnd ac)) 1 + 1 := by
            change valSpineLen (valNatAdd (.cons (valSnd ac) (natToVal 1))) ≤ _; omega
          exact iht _ M hns (by omega)
    have h1 := valSpineLen_le_encSize (valSnd acc)
    have h2 := valSpineLen_le_encSize xs
    have h3 : encSize (valSnd acc) ≤ encSize acc := by
      cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    exact hgen xs acc _ (by simp [encSize]; omega) (by simp [encSize]; omega)
  exact vp_map2 vp_valAnd
    (vp_map2 vp_valNatLt vp_t2 (vp_comp vp_valListLen vp_p2))
    (vp_fstOf (vp_fold hstep ⟨32, 1, by decide, fun xs acc ctx => by
      have := encSize_pos (.cons xs (.cons acc ctx))
      simp only [Nat.pow_one]; exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
      vp_p2 (vp_const (.cons valTrue .nil)) vp_fst))

/-- Validating `OracleCircuit.parse` compiler in `Val`. -/
def valParseCircuit (xs : Val) : Val :=
  match valParseUnary xs with
  | .nil => .nil
  | .cons _ p1 =>
      match valParseUnary (valSnd p1) with
      | .nil => .nil
      | .cons _ p2 =>
          match valParseUnary (valSnd p2) with
          | .nil => .nil
          | .cons _ p3 =>
              match valParseGatesBy (valFst p2) (valSnd p3) with
              | .nil => .nil
              | .cons _ p4 =>
                  match valSnd p4 with
                  | .cons _ _ => .nil
                  | .nil =>
                      let c := .cons (valListLen (valFst p1))
                        (.cons (valFst p4) (valListLen (valFst p3)))
                      match valCircuitWF c with
                      | .nil => .nil
                      | .cons _ _ => .cons .nil c

/-- `valParseCircuit` computes `OracleCircuit.parse` on `wordToVal`. -/
theorem valParseCircuit_word (xs : Word) :
    valParseCircuit (wordToVal xs) = optToVal circuitToVal (OracleCircuit.parse xs) := by
  dsimp only [valParseCircuit, OracleCircuit.parse, OracleCircuit.parseRaw, Bind.bind, Option.bind]
  rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
  cases OracleCircuit.parseUnary xs with
  | none => rfl
  | some p1 =>
      dsimp only [optToVal, valFst, valSnd]
      rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
      cases OracleCircuit.parseUnary p1.2 with
      | none => rfl
      | some p2 =>
          dsimp only [optToVal, valFst, valSnd]
          rw [valParseUnary_word, ← oracleParseUnary_eq_satParseUnary]
          cases OracleCircuit.parseUnary p2.2 with
          | none => rfl
          | some p3 =>
              dsimp only [optToVal, valFst, valSnd]
              rw [valParseGatesBy_word, valSpineLen_unaryVal]
              cases OracleCircuit.parseGates p2.1 p3.2 with
              | none => rfl
              | some p4 =>
                  dsimp only [optToVal, valFst, valSnd]
                  cases hr : p4.2 with
                  | cons _ _ => rfl
                  | nil =>
                      dsimp only [wordToVal, ↓reduceIte]
                      have hvc : valListLen (unaryVal p1.1) = natToVal p1.1 := by
                        rw [valListLen_eq, valSpineLen_unaryVal]
                      have hout : valListLen (unaryVal p3.1) = natToVal p3.1 := by
                        rw [valListLen_eq, valSpineLen_unaryVal]
                      rw [hvc, hout]
                      let C : OracleCircuit.Circuit := ⟨p1.1, p4.1, p3.1⟩
                      change (match valCircuitWF (circuitToVal C) with
                        | Val.nil => Val.nil | Val.cons _ _ => Val.cons Val.nil (circuitToVal C)) = _
                      rw [valCircuitWF_circuit]
                      by_cases hwf : C.WellFormed
                      · simp [C, hwf, boolToVal, optToVal]
                      · simp [C, hwf, boolToVal, optToVal]

/-- `valParseCircuit` is `ValPolyComp`. -/
theorem vp_valParseCircuit : ValPolyComp valParseCircuit :=
  valPolyComp_congr (fun a => by
    have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    dsimp only [valParseCircuit]
    cases valParseUnary a with
    | nil => rfl
    | cons _ p1 =>
        simp only [hf, hs]
        cases valParseUnary (valSnd p1) with
        | nil => rfl
        | cons _ p2 =>
            simp only [hf, hs]
            cases valParseUnary (valSnd p2) with
            | nil => rfl
            | cons _ p3 =>
                simp only [hf, hs]
                cases valParseGatesBy (valFst p2) (valSnd p3) with
                | nil => rfl
                | cons _ p4 =>
                    simp only [hf, hs]
                    cases valSnd p4 with
                    | cons _ _ => rfl
                    | nil =>
                        simp only [hf, hs]
                        cases valCircuitWF (.cons (valListLen (valFst p1))
                          (.cons (valFst p4) (valListLen (valFst p3)))) <;> rfl)
  (vp_opt_bind vp_valParseUnary
    (vp_opt_bind (vp_comp vp_valParseUnary (vp_sndOf vp_fst))
      (vp_opt_bind (vp_comp vp_valParseUnary (vp_sndOf vp_fst))
        (vp_opt_bind (vp_map2 vp_valParseGatesBy (vp_fstOf vp_p2) (vp_sndOf vp_fst))
          (vp_ite (vp_sndOf vp_fst) (vp_const .nil)
            (vp_let (vp_pair (vp_comp vp_valListLen (vp_fstOf vp_p4))
              (vp_pair (vp_fstOf vp_fst) (vp_comp vp_valListLen (vp_fstOf vp_p2))))
              (vp_ite (vp_comp vp_valCircuitWF vp_fst) (vp_pair (vp_const .nil) vp_fst) (vp_const .nil))))))))

/-- Pure (oracle-free) evaluation of a single `gateToVal`-encoded gate. -/
def valEvalGatePure (z prev g : Val) : Val :=
  let tag := valFst g; let pay := valSnd g
  match valNatEq (.cons tag (natToVal 1)) with
  | .cons _ _ => valTrue
  | .nil =>
      match valNatEq (.cons tag (natToVal 2)) with
      | .cons _ _ => valListGetDN z pay .nil
      | .nil =>
          match valNatEq (.cons tag (natToVal 3)) with
          | .cons _ _ => valNot (valListGetDN prev pay .nil)
          | .nil =>
              match valNatEq (.cons tag (natToVal 4)) with
              | .cons _ _ =>
                  valAnd (.cons (valListGetDN prev (valFst pay) .nil) (valListGetDN prev (valSnd pay) .nil))
              | .nil => .nil

/-- `valEvalGatePure` agrees with `OracleCircuit.Gate.eval emptyOracle`. -/
theorem valEvalGatePure_gate (z prev : Word) (g : OracleCircuit.Gate) :
    valEvalGatePure (wordToVal z) (wordToVal prev) (gateToVal g) =
      boolToVal (g.eval ConstructiveKarpLipton.emptyOracle z prev) := by
  have hget : ∀ (w : Word) (i : Nat),
      valListGetDN (wordToVal w) (natToVal i) .nil = boolToVal (OracleCircuit.lookup w i) := by
    intro w i
    have h1 := valListGetDN_list boolToVal w i false
    simpa [wordToVal_eq_listToVal, boolToVal, OracleCircuit.lookup, List.getD] using h1
  cases g with
  | falsum =>
      dsimp only [valEvalGatePure, gateToVal, valFst, valSnd, OracleCircuit.Gate.eval]
      have h0 : Val.nil = natToVal 0 := natToVal_zero.symm
      rw [h0, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
      simp only [show ¬(0 = 1) by decide, show ¬(0 = 2) by decide, show ¬(0 = 3) by decide,
        show ¬(0 = 4) by decide, decide_false, boolToVal, natToVal_zero]
  | verum =>
      dsimp only [valEvalGatePure, gateToVal, valFst, valSnd, OracleCircuit.Gate.eval]
      rw [valNatEq_nat]; rfl
  | input i =>
      dsimp only [valEvalGatePure, gateToVal, valFst, valSnd, OracleCircuit.Gate.eval]
      rw [valNatEq_nat, valNatEq_nat]
      simp only [show ¬(2 = 1) by decide, decide_false, decide_true, boolToVal]
      exact hget z i
  | neg i =>
      dsimp only [valEvalGatePure, gateToVal, valFst, valSnd, OracleCircuit.Gate.eval]
      rw [valNatEq_nat, valNatEq_nat, valNatEq_nat]
      simp only [show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, decide_false, decide_true, boolToVal]
      change valNot (valListGetDN (wordToVal prev) (natToVal i) .nil) = _
      rw [hget prev i, valNot_bool]; rfl
  | conj i j =>
      dsimp only [valEvalGatePure, gateToVal, valFst, valSnd, OracleCircuit.Gate.eval]
      rw [valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
      simp only [show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, show ¬(4 = 3) by decide,
        decide_false, decide_true, boolToVal]
      change valAnd (.cons (valListGetDN (wordToVal prev) (natToVal i) .nil)
        (valListGetDN (wordToVal prev) (natToVal j) .nil)) = _
      rw [hget prev i, hget prev j, valAnd_bool]; rfl
  | oracle is =>
      dsimp only [valEvalGatePure, gateToVal, valFst, valSnd, OracleCircuit.Gate.eval,
        ConstructiveKarpLipton.emptyOracle]
      rw [valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
      simp only [show ¬(5 = 1) by decide, show ¬(5 = 2) by decide, show ¬(5 = 3) by decide,
        show ¬(5 = 4) by decide, decide_false, boolToVal]

/-- `valEvalGatePure` is `ValPolyComp` on triples `.cons z (.cons prev g)`. -/
theorem vp_valEvalGatePure :
    ValPolyComp (fun a => valEvalGatePure (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) :=
  valPolyComp_congr (fun a => by
    dsimp only [valEvalGatePure]
    cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 1)) <;>
    cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 2)) <;>
    cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 3)) <;>
    cases valNatEq (.cons (valFst (valSnd (valSnd a))) (natToVal 4)) <;> rfl)
  (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 1))) (vp_const valTrue)
    (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 2)))
      (vp_map3 vp_valListGetDN vp_fst (vp_sndOf vp_t2) (vp_const .nil))
      (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 3)))
        (vp_comp vp_valNot (vp_map3 vp_valListGetDN vp_p2 (vp_sndOf vp_t2) (vp_const .nil)))
        (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_t2) (vp_const (natToVal 4)))
          (vp_map2 vp_valAnd
            (vp_map3 vp_valListGetDN vp_p2 (vp_fstOf (vp_sndOf vp_t2)) (vp_const .nil))
            (vp_map3 vp_valListGetDN vp_p2 (vp_sndOf (vp_sndOf vp_t2)) (vp_const .nil)))
          (vp_const .nil)))))

private def evalGatePureStep (a : Val) : Val :=
  let g := valFst a; let prev := valFst (valSnd a); let z := valSnd (valSnd a)
  valAppend prev (.cons (valEvalGatePure z prev g) .nil)

/-- Pure Boolean evaluation `ConstructiveKarpLipton.evalPure C z` on `circuitToVal C` and `wordToVal z`. -/
def valEvalPure (c z : Val) : Val :=
  valListGetDN (valFoldAux evalGatePureStep (valFst (valSnd c)) .nil z) (valSnd (valSnd c)) .nil

/-- `valEvalPure` agrees with `ConstructiveKarpLipton.evalPure`. -/
theorem valEvalPure_circuit (C : OracleCircuit.Circuit) (z : Word) :
    valEvalPure (circuitToVal C) (wordToVal z) = boolToVal (ConstructiveKarpLipton.evalPure C z) := by
  have hgen : ∀ (gs : List OracleCircuit.Gate) (prev : Word),
      valFoldAux evalGatePureStep (listToVal gateToVal gs) (wordToVal prev) (wordToVal z) =
      wordToVal (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z gs prev) := by
    intro gs; induction gs with
    | nil => intro prev; rfl
    | cons g rest ih =>
        intro prev
        change valFoldAux evalGatePureStep (listToVal gateToVal rest)
          (valAppend (wordToVal prev) (.cons (valEvalGatePure (wordToVal z) (wordToVal prev) (gateToVal g)) .nil))
          (wordToVal z) = _
        rw [valEvalGatePure_gate]
        have h1 : Val.cons (boolToVal (g.eval ConstructiveKarpLipton.emptyOracle z prev)) .nil =
            wordToVal [g.eval ConstructiveKarpLipton.emptyOracle z prev] := rfl
        rw [h1, valAppend_word, ih]; rfl
  dsimp only [valEvalPure, circuitToVal, valFst, valSnd, ConstructiveKarpLipton.evalPure,
    OracleCircuit.evaluate]
  have h0 := hgen C.gates []
  dsimp only [wordToVal] at h0
  rw [h0]
  have hg := valListGetDN_list boolToVal
    (OracleCircuit.evalGates ConstructiveKarpLipton.emptyOracle z C.gates []) C.output false
  simpa [wordToVal_eq_listToVal, boolToVal, OracleCircuit.lookup, List.getD] using hg

/-- `valEvalPure` is `ValPolyComp` on pairs `.cons c z`. -/
theorem vp_valEvalPure : ValPolyComp (fun p => valEvalPure (valFst p) (valSnd p)) := by
  have hstep : ValPolyComp evalGatePureStep :=
    vp_map2 vp_valAppend vp_p2 (vp_pair (vp_map3 vp_valEvalGatePure vp_t2 vp_p2 vp_fst) (vp_const .nil))
  have hget_le : ∀ (u i : Val), encSize (valListGetDN u i .nil) ≤ encSize u + 1 := by
    intro u i
    let gStep : Val → Val := fun a =>
      let h := valFst a; let ac := valFst (valSnd a); let idx := valSnd (valSnd a)
      .cons (valNatSucc (valFst ac))
        (match valNatEq (.cons (valFst ac) idx) with | .nil => valSnd ac | .cons _ _ => h)
    have hgen : ∀ (xs c res : Val), encSize (valSnd (valFoldAux gStep xs (.cons c res) i)) ≤
        encSize xs + encSize res := by
      intro xs; induction xs with
      | nil => intro c res; simp [valFoldAux, valSnd]
      | cons h t _ iht =>
          intro c res
          have hst : valFoldAux gStep (.cons h t) (.cons c res) i =
              valFoldAux gStep t (.cons (valNatSucc c)
                (match valNatEq (.cons c i) with | .nil => res | .cons _ _ => h)) i := rfl
          rw [hst]
          cases valNatEq (.cons c i) with
          | nil => have h1 := iht (valNatSucc c) res; simp only [encSize] at h1 ⊢; omega
          | cons _ _ => have h1 := iht (valNatSucc c) h; simp only [encSize] at h1 ⊢; omega
    have h0 := hgen u .nil .nil
    have heq : valListGetDN u i .nil = valSnd (valFoldAux gStep u (.cons .nil .nil) i) := rfl
    rw [heq]; dsimp only [encSize] at h0; omega
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound evalGatePureStep xs acc ctx (6 * encSize (.cons xs (.cons acc ctx)) ^ 2 + 8) := by
    intro xs acc ctx
    have hgen2 : ∀ (ys ac : Val) (B M : Nat), encSize ac ≤ M →
        valAllBound B ac → max (encSize ctx + 1) 3 ≤ B →
        (B + 1) * (valSpineLen ac + valSpineLen ys) + 1 ≤ M →
        valFoldBound evalGatePureStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac B M ha _ _ _; exact ha
      | cons h t _ iht =>
          intro ac B M ha hall hB hM
          refine ⟨ha, ?_⟩
          have hbit : encSize (valEvalGatePure ctx ac h) ≤ B := by
            have h3 : 3 ≤ B := Nat.le_trans (Nat.le_max_right _ _) hB
            have hcx : encSize ctx + 1 ≤ B := Nat.le_trans (Nat.le_max_left _ _) hB
            dsimp only [valEvalGatePure]
            cases valNatEq (.cons (valFst h) (natToVal 1))
            · cases valNatEq (.cons (valFst h) (natToVal 2))
              · cases valNatEq (.cons (valFst h) (natToVal 3))
                · cases valNatEq (.cons (valFst h) (natToVal 4))
                  · exact Nat.le_trans (by decide : encSize .nil ≤ 3) h3
                  · exact Nat.le_trans (encSize_valAnd_le _) h3
                · exact Nat.le_trans (encSize_valNot_le _) h3
              · exact Nat.le_trans (hget_le ctx (valSnd h)) hcx
            · exact Nat.le_trans (by decide : encSize valTrue ≤ 3) h3
          have happ_ab : ∀ u v : Val, valAllBound B u → valAllBound B v →
              valAllBound B (valAppend u v) ∧ valSpineLen (valAppend u v) = valSpineLen u + valSpineLen v := by
            intro u v hu hv
            have hr := valAllBound_valRev hu
            have hga : ∀ a b : Val, valAllBound B a → valAllBound B b →
                valAllBound B (valRevAppend a b) ∧ valSpineLen (valRevAppend a b) = valSpineLen a + valSpineLen b := by
              intro a; induction a with
              | nil => intro b _ hb; exact ⟨hb, by simp [valRevAppend, valFoldAux, valSpineLen]⟩
              | cons x xt _ iha =>
                  intro b ha' hb'
                  have := iha (.cons x b) ha'.2 ⟨ha'.1, hb'⟩
                  simp only [valRevAppend, valFoldAux, valFst, valSnd, valSpineLen] at this ⊢
                  exact ⟨this.1, by omega⟩
            have h0 := hga (valRev u) v hr.1 hv
            dsimp only [valAppend]; rw [hr.2] at h0; exact h0
          have hnext := happ_ab ac (.cons (valEvalGatePure ctx ac h) .nil) hall ⟨hbit, trivial⟩
          have hsz := encSize_of_valAllBound hnext.1
          simp only [valSpineLen] at hnext hM
          have hst_eq : evalGatePureStep (.cons h (.cons ac ctx)) =
              valAppend ac (.cons (valEvalGatePure ctx ac h) .nil) := rfl
          rw [hst_eq]
          have hlen_next : valSpineLen (valAppend ac (.cons (valEvalGatePure ctx ac h) .nil)) =
              valSpineLen ac + 1 := by omega
          exact iht _ B M (by
            rw [hlen_next] at hsz
            have := Nat.mul_le_mul_left (B + 1)
              (show valSpineLen ac + 1 ≤ valSpineLen ac + (1 + valSpineLen t) by omega)
            omega) hnext.1 hB (by
              have : valSpineLen (valAppend ac (.cons (valEvalGatePure ctx ac h) .nil)) + valSpineLen t =
                  valSpineLen ac + (1 + valSpineLen t) := by omega
              rw [this]; exact hM)
    have hall_acc : valAllBound (max (encSize acc) (max (encSize ctx + 1) 3)) acc := by
      have hself : ∀ B : Nat, ∀ u : Val, encSize u ≤ B → valAllBound B u := by
        intro B u; induction u with
        | nil => intro _; trivial
        | cons x t _ iht => intro hu; simp only [encSize] at hu; exact ⟨by omega, iht (by omega)⟩
      exact hself _ acc (Nat.le_max_left _ _)
    set S := encSize (.cons xs (.cons acc ctx))
    have hSpos : 1 ≤ S := encSize_pos _
    have h1 := valSpineLen_le_encSize acc; have h2 := valSpineLen_le_encSize xs
    have hB_le : max (encSize acc) (max (encSize ctx + 1) 3) + 1 ≤ 2 * S + 3 := by
      dsimp only [S, encSize]; omega
    have hsp_le : valSpineLen acc + valSpineLen xs ≤ S := by dsimp only [S, encSize]; omega
    have hmul : (max (encSize acc) (max (encSize ctx + 1) 3) + 1) * (valSpineLen acc + valSpineLen xs) ≤
        2 * S ^ 2 + 3 * S := by
      have := Nat.mul_le_mul hB_le hsp_le
      have : (2 * S + 3) * S = 2 * S ^ 2 + 3 * S := by ring
      omega
    have hS12 : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hSpos
    have hacc_S : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    exact hgen2 xs acc (max (encSize acc) (max (encSize ctx + 1) 3))
      (6 * S ^ 2 + 8) (by omega) hall_acc (Nat.le_max_right _ _) (by omega)
  exact vp_map3 vp_valListGetDN
    (vp_fold hstep ⟨16, 2, by decide, fun xs acc ctx => by
      have hpos := encSize_pos (.cons xs (.cons acc ctx))
      have h1 : 1 ≤ encSize (.cons xs (.cons acc ctx)) ^ 2 := by rw [Nat.pow_two]; nlinarith
      exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
      (vp_fstOf (vp_sndOf vp_fst)) (vp_const .nil) vp_snd)
    (vp_sndOf (vp_sndOf vp_fst)) (vp_const .nil)

end OracleCircuitComp

/-! ## Section 2: `QBF` Formula Codec, `Formula.mass`, and `arithEval` -/

section QBFComp

/-- Tree-structured `Val` encoding of `FiniteSearch.Formula n` matching `valTreeRec` directly:
`.falsum ↦ .nil`, `.var i ↦ .cons .nil (natToVal i)`, `.neg g ↦ .cons (.cons .nil .nil) (formulaToVal g)`,
and `.conj g₁ g₂ ↦ .cons (.cons valTrue (formulaToVal g₁)) (formulaToVal g₂)`. -/
def formulaToVal {n : Nat} : FiniteSearch.Formula n → Val
  | .falsum => .nil
  | .var i => .cons .nil (natToVal i.val)
  | .neg g => .cons (.cons .nil .nil) (formulaToVal g)
  | .conj g₁ g₂ => .cons (.cons valTrue (formulaToVal g₁)) (formulaToVal g₂)

private theorem valTreeBound_mono {onNil onLeaf onBranch : Val → Val} {t ctx : Val} {M₁ M₂ : Nat}
    (hM : M₁ ≤ M₂) (hb : valTreeBound onNil onLeaf onBranch t ctx M₁) :
    valTreeBound onNil onLeaf onBranch t ctx M₂ := by
  match t with
  | .nil => exact Nat.le_trans hb hM
  | .cons .nil _ => exact Nat.le_trans hb hM
  | .cons (.cons _ _) _ =>
      exact ⟨Nat.le_trans hb.1 hM, valTreeBound_mono hM hb.2.1, valTreeBound_mono hM hb.2.2⟩

private def massBranch (a : Val) : Val :=
  let tag := valFst a; let resL := valFst (valSnd a); let resR := valFst (valSnd (valSnd a))
  match tag with
  | .nil => .cons .nil resR
  | .cons _ _ => .cons .nil (valAppend resL resR)

/-- Unary structural mass `unaryVal f.mass` computed directly via `valTreeRec`. -/
def valFormulaMassU (f : Val) : Val :=
  valTreeRec (fun _ => unaryVal 1) (fun _ => unaryVal 2) massBranch f .nil

/-- `valFormulaMassU (formulaToVal f) = unaryVal f.mass`. -/
theorem valFormulaMassU_formula {n : Nat} (f : FiniteSearch.Formula n) :
    valFormulaMassU (formulaToVal f) = unaryVal f.mass := by
  induction f with
  | falsum => rfl
  | var i => rfl
  | neg g ih =>
      change Val.cons Val.nil (valFormulaMassU (formulaToVal g)) = unaryVal (1 + g.mass)
      rw [ih, Nat.add_comm]; rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      change Val.cons Val.nil (valAppend (valFormulaMassU (formulaToVal g₁)) (valFormulaMassU (formulaToVal g₂))) =
        unaryVal (1 + g₁.mass + g₂.mass)
      rw [ih₁, ih₂, valAppend_unary]
      rw [show 1 + g₁.mass + g₂.mass = (g₁.mass + g₂.mass) + 1 by omega]; rfl

private theorem massTreeRec_bound (v ctx : Val) :
    encSize (valTreeRec (fun _ => unaryVal 1) (fun _ => unaryVal 2) massBranch v ctx) ≤ 4 * encSize v ∧
    valTreeBound (fun _ => unaryVal 1) (fun _ => unaryVal 2) massBranch v ctx (4 * encSize v) := by
  match v with
  | .nil => exact ⟨by simp [valTreeRec, unaryVal, encSize], by simp [valTreeBound, unaryVal, encSize]⟩
  | .cons .nil p =>
      have := encSize_pos p
      exact ⟨by simp [valTreeRec, unaryVal, encSize]; omega,
        by simp [valTreeBound, unaryVal, encSize]; omega⟩
  | .cons (.cons tag l) r =>
      have ihl := massTreeRec_bound l ctx
      have ihr := massTreeRec_bound r ctx
      have hsz : encSize (valTreeRec (fun _ => unaryVal 1) (fun _ => unaryVal 2) massBranch
          (.cons (.cons tag l) r) ctx) ≤
          4 * encSize (.cons (.cons tag l) r) := by
        dsimp only [valTreeRec, massBranch, valFst, valSnd]
        cases tag with
        | nil => simp only [encSize] at ihr ⊢; omega
        | cons _ _ =>
            have happ := encSize_valAppend_le
              (valTreeRec (fun _ => unaryVal 1) (fun _ => unaryVal 2) massBranch l ctx)
              (valTreeRec (fun _ => unaryVal 1) (fun _ => unaryVal 2) massBranch r ctx)
            simp only [encSize] at ihl ihr ⊢; omega
      exact ⟨hsz, ⟨hsz,
        valTreeBound_mono (by simp [encSize]; omega) ihl.2,
        valTreeBound_mono (by simp [encSize]) ihr.2⟩⟩

/-- `valFormulaMassU` is `ValPolyComp`. -/
theorem vp_valFormulaMassU : ValPolyComp valFormulaMassU := by
  have hbr : ValPolyComp massBranch :=
    vp_ite vp_fst (vp_pair (vp_const .nil) (vp_map2 vp_valAppend vp_p2 vp_p3)) (vp_pair (vp_const .nil) vp_p3)
  exact vp_tree (vp_const (unaryVal 1)) (vp_const (unaryVal 2)) hbr
    ⟨4, 1, by decide, fun v ctx => by
      simp only [Nat.pow_one]
      exact valTreeBound_mono (by simp [encSize]; omega) (massTreeRec_bound v ctx).2⟩
    vp_id (vp_const .nil)

private def arithLeaf (a : Val) : Val :=
  let idx := valFst a; let ctx := valSnd a
  valF2Mod (.cons (valListGetDN (valSnd ctx) idx .nil) (valFst ctx))

private def arithBranch (a : Val) : Val :=
  let tag := valFst a; let resL := valFst (valSnd a)
  let resR := valFst (valSnd (valSnd a)); let ctx := valSnd (valSnd (valSnd a))
  match tag with
  | .nil => valNatXor (.cons (natToVal 1) resR)
  | .cons _ _ => valGFMulM (valFst ctx) resL resR

/-- Arithmetized formula evaluation `SanthanamMA1LowerBound.arithEval` via `valTreeRec`. -/
def valArithEval (m xs f : Val) : Val :=
  valTreeRec (fun _ => .nil) arithLeaf arithBranch f (.cons m xs)

/-- `valArithEval` computes `SanthanamMA1LowerBound.arithEval e f (listToFinFun xs)`. -/
theorem valArithEval_formula (e : Nat) {n : Nat} (xs : List Nat) (f : FiniteSearch.Formula n) :
    valArithEval (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs) (formulaToVal f) =
      natToVal (SanthanamMA1LowerBound.arithEval e f (SanthanamMA1LowerBound.listToFinFun xs)) := by
  induction f with
  | falsum => exact natToVal_zero.symm
  | var i =>
      change valF2Mod (.cons (valListGetDN (listToVal natToVal xs) (natToVal i.val) .nil)
        (natToVal (SanthanamMA1LowerBound.serretPoly e))) = _
      rw [← natToVal_zero, valListGetDN_list, valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e)]
      rfl
  | neg g ih =>
      change valNatXor (.cons (natToVal 1)
        (valArithEval (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs) (formulaToVal g))) = _
      rw [ih, valNatXor_nat]; rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      change valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e))
        (valArithEval (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs) (formulaToVal g₁))
        (valArithEval (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal xs) (formulaToVal g₂)) = _
      rw [ih₁, ih₂, valGFMulM_nat]; rfl

private theorem arithTreeRec_bound (v ctx : Val) :
    valIsBits (valTreeRec (fun _ => .nil) arithLeaf arithBranch v ctx) ∧
    valSpineLen (valTreeRec (fun _ => .nil) arithLeaf arithBranch v ctx) ≤ max 1 (valSpineLen (valFst ctx)) ∧
    valTreeBound (fun _ => .nil) arithLeaf arithBranch v ctx (4 * max 1 (valSpineLen (valFst ctx)) + 1) := by
  have hlen1 : valSpineLen (natToVal 1) = 1 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length,
      SanthanamMA1LowerBound.bitLen_div_two (by decide)]
    simp [SanthanamMA1LowerBound.bitLen]
  match v with
  | .nil => exact ⟨trivial, by simp [valTreeRec, valSpineLen], by simp [valTreeBound, encSize]⟩
  | .cons .nil p =>
      have hm := valF2Mod_bits_and_len (valListGetDN (valSnd ctx) p .nil) (valFst ctx)
      have h1 := encSize_of_valIsBits hm.1
      have hsp := hm.2
      refine ⟨hm.1, ?_, ?_⟩
      · change valSpineLen (valF2Mod (.cons (valListGetDN (valSnd ctx) p .nil) (valFst ctx))) ≤ _; omega
      · change encSize (valF2Mod (.cons (valListGetDN (valSnd ctx) p .nil) (valFst ctx))) ≤ _; omega
  | .cons (.cons tag l) r =>
      have ihl := arithTreeRec_bound l ctx
      have ihr := arithTreeRec_bound r ctx
      have hres : valIsBits (valTreeRec (fun _ => .nil) arithLeaf arithBranch (.cons (.cons tag l) r) ctx) ∧
          valSpineLen (valTreeRec (fun _ => .nil) arithLeaf arithBranch (.cons (.cons tag l) r) ctx) ≤
            max 1 (valSpineLen (valFst ctx)) := by
        have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
        have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
        simp only [valTreeRec, arithBranch, hf, hs]
        cases tag with
        | nil =>
            have hx := valNatXor_bits_and_len (natToVal 1)
              (valTreeRec (fun _ => .nil) arithLeaf arithBranch r ctx)
            have h1 := hx.2; rw [hlen1] at h1; have h2 := ihr.2.1
            exact ⟨hx.1, Nat.le_trans h1 (max_le (Nat.le_max_left _ _) h2)⟩
        | cons _ _ =>
            have hm := valF2Mod_bits_and_len
              (valF2Mul (.cons (valTreeRec (fun _ => .nil) arithLeaf arithBranch l ctx)
                (valTreeRec (fun _ => .nil) arithLeaf arithBranch r ctx))) (valFst ctx)
            have h1 := hm.2
            exact ⟨hm.1, Nat.le_trans h1 (Nat.le_max_right _ _)⟩
      have hsz := encSize_of_valIsBits hres.1
      have hsp := hres.2
      have hsz2 : encSize (valTreeRec (fun _ => .nil) arithLeaf arithBranch (.cons (.cons tag l) r) ctx) ≤
          4 * max 1 (valSpineLen (valFst ctx)) + 1 :=
        Nat.le_trans hsz (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hsp) 1)
      exact ⟨hres.1, hres.2, ⟨hsz2, ihl.2.2, ihr.2.2⟩⟩

/-- `valArithEval` is `ValPolyComp` on triples `.cons m (.cons xs f)`. -/
theorem vp_valArithEval :
    ValPolyComp (fun a => valArithEval (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hleaf : ValPolyComp arithLeaf :=
    vp_map2 vp_valF2Mod (vp_map3 vp_valListGetDN (vp_sndOf vp_snd) vp_fst (vp_const .nil)) (vp_fstOf vp_snd)
  have hbr : ValPolyComp arithBranch :=
    vp_ite vp_fst (vp_map3 vp_valGFMulM (vp_fstOf vp_t3) vp_p2 vp_p3)
      (vp_map2 vp_valNatXor (vp_const (natToVal 1)) vp_p3)
  exact vp_tree (vp_const .nil) hleaf hbr
    ⟨8, 1, by decide, fun v ctx => by
      have hsp := valSpineLen_le_encSize (valFst ctx)
      have hfc : encSize (valFst ctx) ≤ encSize ctx := by
        cases ctx with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
      have hpos := encSize_pos (.cons v ctx)
      simp only [Nat.pow_one]
      exact valTreeBound_mono (by simp only [encSize]; omega) (arithTreeRec_bound v ctx).2.2⟩
    vp_t2 (vp_pair vp_fst vp_p2)

/-- Pure Polish-body token: `0 = falsum`, `1 = neg`, `2 = conj`, `3 + i = var i`. -/
def encodeBodyTok : Nat → Word
  | 0 => [false, false]
  | 1 => [false, true]
  | 2 => [true, false]
  | k + 3 => [true, true, true] ++ SATCertificate.unary k

/-- Pure single-pass body tokenizer state `(phase, curVar, revToks)` starting at `phase = 1`. -/
def bodyTokStep (n : Nat) (st : Nat × Nat × List Nat) (b : Bool) : Nat × Nat × List Nat :=
  let ph := st.1; let cur := st.2.1; let rev := st.2.2
  match ph with
  | 1 => if b then (3, 0, rev) else (2, 0, rev)
  | 2 => if b then (1, 0, 1 :: rev) else (1, 0, 0 :: rev)
  | 3 => if b then (4, 0, rev) else (1, 0, 2 :: rev)
  | 4 => if b then (5, 0, rev) else (6, 0, [])
  | 5 =>
      if b then (5, cur + 1, rev)
      else if cur < n then (1, 0, (cur + 3) :: rev)
      else (6, 0, [])
  | _ => (6, 0, [])

/-- Pure RPN AST reconstruction step for `FiniteSearch.Formula n`. -/
def rpnBuildStep {n : Nat} (st : Option (List (FiniteSearch.Formula n))) (tok : Nat) :
    Option (List (FiniteSearch.Formula n)) :=
  match st with
  | none => none
  | some stk =>
      match tok with
      | 0 => some (.falsum :: stk)
      | 1 => match stk with | g :: tl => some (.neg g :: tl) | [] => none
      | 2 => match stk with | g₁ :: g₂ :: tl => some (.conj g₁ g₂ :: tl) | _ => none
      | k + 3 => if h : k < n then some (.var ⟨k, h⟩ :: stk) else none

/-- Pure two-pass formula body decoder equivalent to `decodeBody n body.length body` with empty rest. -/
def rpnDecodeBody (n : Nat) (body : Word) : Option (FiniteSearch.Formula n) :=
  let st := body.foldl (bodyTokStep n) (1, 0, [])
  if st.1 = 1 then
    match st.2.2.foldl (rpnBuildStep (n := n)) (some []) with
    | some [f] => some f
    | _ => none
  else none

/-- Equivalence of `rpnDecodeBody n body` with full-consumption `SATCertificate.decodeBody`. -/
theorem rpnDecodeBody_eq_decodeBody (n : Nat) (body : Word) :
    rpnDecodeBody n body =
      match SATCertificate.decodeBody n body.length body with
      | some (f, []) => some f
      | _ => none := by
  have htok_enc : ∀ (f : FiniteSearch.Formula n) (rev : List Nat),
      ∃ toks : List Nat,
        (SATCertificate.encodeBody f).foldl (bodyTokStep n) (1, 0, rev) = (1, 0, toks ++ rev) ∧
        ∀ stk : List (FiniteSearch.Formula n),
          toks.foldl (rpnBuildStep (n := n)) (some stk) = some (f :: stk) := by
    intro f; induction f with
    | falsum => intro rev; exact ⟨[0], rfl, fun _ => rfl⟩
    | neg g ih =>
        intro rev
        obtain ⟨ts, hts, hrpn⟩ := ih (1 :: rev)
        refine ⟨ts ++ [1], ?_, fun stk => ?_⟩
        · simp only [SATCertificate.encodeBody, List.foldl_append]
          change (SATCertificate.encodeBody g).foldl (bodyTokStep n) (1, 0, 1 :: rev) = _
          rw [hts]; simp [List.append_assoc]
        · rw [List.foldl_append, hrpn]; rfl
    | conj g₁ g₂ ih₁ ih₂ =>
        intro rev
        obtain ⟨t1, h1, hr1⟩ := ih₁ (2 :: rev)
        obtain ⟨t2, h2, hr2⟩ := ih₂ (t1 ++ 2 :: rev)
        refine ⟨t2 ++ t1 ++ [2], ?_, fun stk => ?_⟩
        · simp only [SATCertificate.encodeBody, List.foldl_append, List.append_assoc]
          change ((SATCertificate.encodeBody g₂).foldl (bodyTokStep n)
            ((SATCertificate.encodeBody g₁).foldl (bodyTokStep n) (1, 0, 2 :: rev))) = _
          rw [h1, h2]; simp [List.append_assoc]
        · rw [List.foldl_append, List.foldl_append, hr2, hr1]; rfl
    | var i =>
        intro rev
        refine ⟨[i.val + 3], ?_, fun stk => ?_⟩
        · have hun : ∀ k cur : Nat,
              (SATCertificate.unary k).foldl (bodyTokStep n) (5, cur, rev) =
              if cur + k < n then (1, 0, (cur + k + 3) :: rev) else (6, 0, []) := by
            intro k; induction k with
            | zero => intro cur; simp [SATCertificate.unary, bodyTokStep]
            | succ k ihk =>
                intro cur
                simp only [SATCertificate.unary, List.replicate_succ, List.cons_append, List.foldl_cons,
                  bodyTokStep, ↓reduceIte]
                have := ihk (cur + 1)
                simpa [SATCertificate.unary, Nat.add_assoc, Nat.add_comm 1 k] using this
          simp only [SATCertificate.encodeBody, List.foldl_append]
          change (SATCertificate.unary i.val).foldl (bodyTokStep n) (5, 0, rev) = _
          rw [hun i.val 0]; simp [i.isLt]
        · simp [rpnBuildStep, i.isLt]
  have htok_sound : ∀ (w : Word) (ph cur : Nat) (rev : List Nat),
      (w.foldl (bodyTokStep n) (ph, cur, rev)).1 = 1 →
      (match ph with
        | 1 => rev.reverse.flatMap encodeBodyTok
        | 2 => rev.reverse.flatMap encodeBodyTok ++ [false]
        | 3 => rev.reverse.flatMap encodeBodyTok ++ [true]
        | 4 => rev.reverse.flatMap encodeBodyTok ++ [true, true]
        | 5 => rev.reverse.flatMap encodeBodyTok ++ [true, true, true] ++ List.replicate cur true
        | _ => []) ++ w = (w.foldl (bodyTokStep n) (ph, cur, rev)).2.2.reverse.flatMap encodeBodyTok := by
    intro w; induction w with
    | nil =>
        intro ph cur rev hst
        simp only [List.foldl_nil] at hst ⊢; subst hst; simp
    | cons b ws ih =>
        intro ph cur rev hst
        have h6 : ∀ v : Word, (v.foldl (bodyTokStep n) (6, 0, [])).1 = 6 := by
          intro v; induction v with | nil => rfl | cons _ _ ihv => exact ihv
        rcases ph with _ | _ | _ | _ | _ | _ | ph6
        · simp only [List.foldl_cons, bodyTokStep] at hst; rw [h6] at hst; cases hst
        · cases b
          · simp only [List.foldl_cons, bodyTokStep] at hst ⊢
            simpa [List.append_assoc] using ih 2 0 rev hst
          · simp only [List.foldl_cons, bodyTokStep] at hst ⊢
            simpa [List.append_assoc] using ih 3 0 rev hst
        · cases b
          · simp only [List.foldl_cons, bodyTokStep] at hst ⊢
            have := ih 1 0 (0 :: rev) hst
            simpa [encodeBodyTok, List.reverse_cons, List.flatMap_append, List.append_assoc] using this
          · simp only [List.foldl_cons, bodyTokStep] at hst ⊢
            have := ih 1 0 (1 :: rev) hst
            simpa [encodeBodyTok, List.reverse_cons, List.flatMap_append, List.append_assoc] using this
        · cases b
          · simp only [List.foldl_cons, bodyTokStep] at hst ⊢
            have := ih 1 0 (2 :: rev) hst
            simpa [encodeBodyTok, List.reverse_cons, List.flatMap_append, List.append_assoc] using this
          · simp only [List.foldl_cons, bodyTokStep] at hst ⊢
            simpa [List.append_assoc] using ih 4 0 rev hst
        · cases b
          · simp only [List.foldl_cons, bodyTokStep, Bool.false_eq_true, ↓reduceIte] at hst
            rw [h6] at hst; cases hst
          · simp only [List.foldl_cons, bodyTokStep, ↓reduceIte] at hst ⊢
            simpa [List.append_assoc] using ih 5 0 rev hst
        · cases b
          · by_cases hlt : cur < n
            · simp only [List.foldl_cons, bodyTokStep, Bool.false_eq_true, hlt, ↓reduceIte] at hst ⊢
              have := ih 1 0 ((cur + 3) :: rev) hst
              simpa [encodeBodyTok, SATCertificate.unary, List.reverse_cons,
                List.flatMap_append, List.append_assoc] using this
            · simp only [List.foldl_cons, bodyTokStep, Bool.false_eq_true, hlt, ↓reduceIte] at hst
              rw [h6] at hst; cases hst
          · simp only [List.foldl_cons, bodyTokStep, ↓reduceIte] at hst ⊢
            have := ih 5 (cur + 1) rev hst
            have hrep : List.replicate (cur + 1) true = List.replicate cur true ++ [true] := by
              rw [List.replicate_succ']
            simpa [hrep, List.append_assoc] using this
        · simp only [List.foldl_cons, bodyTokStep] at hst; rw [h6] at hst; cases hst
  have hrpn_sound : ∀ (ts : List Nat) (stk res : List (FiniteSearch.Formula n)),
      ts.foldl (rpnBuildStep (n := n)) (some stk) = some res →
      ts.reverse.flatMap encodeBodyTok ++ stk.flatMap SATCertificate.encodeBody =
        res.flatMap SATCertificate.encodeBody := by
    intro ts; induction ts with
    | nil => intro stk res h; cases h; simp
    | cons tok rest ih =>
        intro stk res h
        simp only [List.foldl_cons] at h
        rcases tok with _ | _ | _ | k
        · have := ih (.falsum :: stk) res h
          simpa [encodeBodyTok, SATCertificate.encodeBody, List.reverse_cons,
            List.flatMap_append, List.append_assoc] using this
        · cases stk with
          | nil =>
              have hn : ∀ l : List Nat, l.foldl (rpnBuildStep (n := n)) none = none := by
                intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
              simp only [rpnBuildStep] at h; rw [hn] at h; cases h
          | cons g tl =>
              have := ih (.neg g :: tl) res h
              simpa [encodeBodyTok, SATCertificate.encodeBody, List.reverse_cons,
                List.flatMap_append, List.append_assoc] using this
        · rcases stk with _ | ⟨g₁, _ | ⟨g₂, tl⟩⟩
          · have hn : ∀ l : List Nat, l.foldl (rpnBuildStep (n := n)) none = none := by
              intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
            simp only [rpnBuildStep] at h; rw [hn] at h; cases h
          · have hn : ∀ l : List Nat, l.foldl (rpnBuildStep (n := n)) none = none := by
              intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
            simp only [rpnBuildStep] at h; rw [hn] at h; cases h
          · have := ih (.conj g₁ g₂ :: tl) res h
            simpa [encodeBodyTok, SATCertificate.encodeBody, List.reverse_cons,
              List.flatMap_append, List.append_assoc] using this
        · by_cases hk : k < n
          · simp only [rpnBuildStep, hk, ↓reduceDIte] at h
            have := ih (.var ⟨k, hk⟩ :: stk) res h
            simpa [encodeBodyTok, SATCertificate.encodeBody, List.reverse_cons,
              List.flatMap_append, List.append_assoc] using this
          · have hn : ∀ l : List Nat, l.foldl (rpnBuildStep (n := n)) none = none := by
              intro l; induction l with | nil => rfl | cons _ _ ihl => exact ihl
            simp only [rpnBuildStep, hk, ↓reduceDIte] at h; rw [hn] at h; cases h
  cases hdec : SATCertificate.decodeBody n body.length body with
  | some p =>
      rcases p with ⟨f, rest⟩
      cases rest with
      | nil =>
          have hbe : body = SATCertificate.encodeBody f := by
            simpa using SATCertificate.decodeBody_sound hdec
          subst hbe
          obtain ⟨ts, hts, hrpn⟩ := htok_enc f []
          simp only [List.append_nil] at hts
          dsimp only [rpnDecodeBody]; rw [hts]; simp only [↓reduceIte, hrpn]
      | cons b bs =>
          dsimp only [rpnDecodeBody]
          split_ifs with h1
          · cases hr : (body.foldl (bodyTokStep n) (1, 0, [])).2.2.foldl (rpnBuildStep (n := n)) (some []) with
            | none => rfl
            | some stk =>
                cases stk with
                | nil => rfl
                | cons f tl =>
                    cases tl with
                    | cons _ _ => rfl
                    | nil =>
                        have hwb := htok_sound body 1 0 [] h1
                        have hrb := hrpn_sound _ [] [f] hr
                        simp only [List.reverse_nil, List.flatMap_nil, List.nil_append,
                          List.append_nil, List.flatMap_cons] at hwb hrb
                        have hbody : body = SATCertificate.encodeBody f := hwb.trans hrb
                        rw [hbody] at hdec
                        have := SATCertificate.decodeBody_encodeBody f [] (Nat.le_refl _)
                        rw [List.append_nil] at this
                        rw [this] at hdec; cases hdec
          · rfl
  | none =>
      dsimp only [rpnDecodeBody]
      split_ifs with h1
      · cases hr : (body.foldl (bodyTokStep n) (1, 0, [])).2.2.foldl (rpnBuildStep (n := n)) (some []) with
        | none => rfl
        | some stk =>
            cases stk with
            | nil => rfl
            | cons f tl =>
                cases tl with
                | cons _ _ => rfl
                | nil =>
                    have hwb := htok_sound body 1 0 [] h1
                    have hrb := hrpn_sound _ [] [f] hr
                    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append,
                      List.append_nil, List.flatMap_cons] at hwb hrb
                    have hbody : body = SATCertificate.encodeBody f := hwb.trans hrb
                    rw [hbody] at hdec
                    have := SATCertificate.decodeBody_encodeBody f [] (Nat.le_refl _)
                    rw [List.append_nil] at this
                    rw [this] at hdec; cases hdec
      · rfl

private def valBodyTokStep (a : Val) : Val :=
  let b := valFst a; let ac := valFst (valSnd a); let n := valSnd (valSnd a)
  let ph := valFst ac; let cur := valFst (valSnd ac); let rev := valSnd (valSnd ac)
  match valNatEq (.cons ph (natToVal 1)) with
  | .cons _ _ =>
      match b with
      | .nil => .cons (natToVal 2) (.cons .nil rev)
      | .cons _ _ => .cons (natToVal 3) (.cons .nil rev)
  | .nil =>
      match valNatEq (.cons ph (natToVal 2)) with
      | .cons _ _ =>
          match b with
          | .nil => .cons (natToVal 1) (.cons .nil (.cons .nil rev))
          | .cons _ _ => .cons (natToVal 1) (.cons .nil (.cons (natToVal 1) rev))
      | .nil =>
          match valNatEq (.cons ph (natToVal 3)) with
          | .cons _ _ =>
              match b with
              | .nil => .cons (natToVal 1) (.cons .nil (.cons (natToVal 2) rev))
              | .cons _ _ => .cons (natToVal 4) (.cons .nil rev)
          | .nil =>
              match valNatEq (.cons ph (natToVal 4)) with
              | .cons _ _ =>
                  match b with
                  | .nil => .cons (natToVal 6) (.cons .nil .nil)
                  | .cons _ _ => .cons (natToVal 5) (.cons .nil rev)
              | .nil =>
                  match valNatEq (.cons ph (natToVal 5)) with
                  | .cons _ _ =>
                      match b with
                      | .cons _ _ => .cons (natToVal 5) (.cons (valNatSucc cur) rev)
                      | .nil =>
                          match valNatLt (.cons cur n) with
                          | .cons _ _ =>
                              .cons (natToVal 1) (.cons .nil (.cons (valNatAdd (.cons cur (natToVal 3))) rev))
                          | .nil => .cons (natToVal 6) (.cons .nil .nil)
                  | .nil => .cons (natToVal 6) (.cons .nil .nil)

private def valRpnBuildStep (a : Val) : Val :=
  let tok := valFst a; let ac := valFst (valSnd a)
  match ac with
  | .nil => .nil
  | .cons _ stk =>
      match valNatEq (.cons tok .nil) with
      | .cons _ _ => .cons .nil (.cons .nil stk)
      | .nil =>
          match valNatEq (.cons tok (natToVal 1)) with
          | .cons _ _ =>
              match stk with
              | .nil => .nil
              | .cons g tl => .cons .nil (.cons (.cons (.cons .nil .nil) g) tl)
          | .nil =>
              match valNatEq (.cons tok (natToVal 2)) with
              | .cons _ _ =>
                  match stk with
                  | .nil => .nil
                  | .cons g1 t1 =>
                      match t1 with
                      | .nil => .nil
                      | .cons g2 tl => .cons .nil (.cons (.cons (.cons valTrue g1) g2) tl)
              | .nil =>
                  .cons .nil (.cons (.cons .nil (valNatSub (.cons tok (natToVal 3)))) stk)

/-- Two-pass `Val` formula body decoder matching `rpnDecodeBody`. -/
def valDecodeBody (nVal body : Val) : Val :=
  let st := valFoldAux valBodyTokStep body (.cons (natToVal 1) (.cons .nil .nil)) nVal
  match valNatEq (.cons (valFst st) (natToVal 1)) with
  | .nil => .nil
  | .cons _ _ =>
      match valFoldAux valRpnBuildStep (valSnd (valSnd st)) (.cons .nil .nil) .nil with
      | .nil => .nil
      | .cons _ stk =>
          match stk with
          | .nil => .nil
          | .cons f tl => match tl with | .nil => .cons .nil f | .cons _ _ => .nil

/-- `valDecodeBody` agrees with `rpnDecodeBody` (and thus `SATCertificate.decodeBody`) on `wordToVal`. -/
theorem valDecodeBody_word (n : Nat) (body : Word) :
    valDecodeBody (natToVal n) (wordToVal body) =
      optToVal (formulaToVal (n := n)) (rpnDecodeBody n body) := by
  have htok : ∀ (w : Word) (ph cur : Nat) (rev : List Nat),
      valFoldAux valBodyTokStep (wordToVal w)
        (.cons (natToVal ph) (.cons (natToVal cur) (listToVal natToVal rev))) (natToVal n) =
      let r := w.foldl (bodyTokStep n) (ph, cur, rev)
      .cons (natToVal r.1) (.cons (natToVal r.2.1) (listToVal natToVal r.2.2)) := by
    intro w; induction w with
    | nil => intro ph cur rev; rfl
    | cons b ws ih =>
        intro ph cur rev
        have hstep : valBodyTokStep (.cons (boolToVal b)
            (.cons (.cons (natToVal ph) (.cons (natToVal cur) (listToVal natToVal rev))) (natToVal n))) =
            let r := bodyTokStep n (ph, cur, rev) b
            .cons (natToVal r.1) (.cons (natToVal r.2.1) (listToVal natToVal r.2.2)) := by
          dsimp only [valBodyTokStep, bodyTokStep, valFst, valSnd]
          rcases ph with _ | _ | _ | _ | _ | _ | ph6
          · rw [valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
            simp only [show ¬(0 = 1) by decide, show ¬(0 = 2) by decide, show ¬(0 = 3) by decide,
              show ¬(0 = 4) by decide, show ¬(0 = 5) by decide, decide_false, boolToVal, natToVal_zero, listToVal]
          · rw [valNatEq_nat]; simp only [decide_true, boolToVal]
            cases b <;> simp [boolToVal, natToVal_zero]
          · rw [valNatEq_nat, valNatEq_nat]
            simp only [show ¬(2 = 1) by decide, decide_false, decide_true, boolToVal]
            cases b <;> simp [boolToVal, natToVal_zero, listToVal]
          · rw [valNatEq_nat, valNatEq_nat, valNatEq_nat]
            simp only [show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, decide_false, decide_true, boolToVal]
            cases b <;> simp [boolToVal, natToVal_zero, listToVal]
          · rw [valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
            simp only [show ¬(4 = 1) by decide, show ¬(4 = 2) by decide, show ¬(4 = 3) by decide,
              decide_false, decide_true, boolToVal]
            cases b <;> simp [boolToVal, natToVal_zero, listToVal]
          · rw [valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
            simp only [show ¬(5 = 1) by decide, show ¬(5 = 2) by decide, show ¬(5 = 3) by decide,
              show ¬(5 = 4) by decide, decide_false, decide_true, boolToVal]
            cases b with
            | true => simp only [boolToVal, ↓reduceIte]; rw [valNatSucc_nat]
            | false =>
                simp only [boolToVal, Bool.false_eq_true, ↓reduceIte]
                rw [valNatLt_nat]
                by_cases hlt : cur < n
                · rw [decide_eq_true hlt]; simp only [hlt, boolToVal, ↓reduceIte]
                  rw [valNatAdd_nat]; simp [natToVal_zero, listToVal]
                · rw [decide_eq_false hlt]; simp [hlt, boolToVal, natToVal_zero, listToVal]
          · rw [valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat, valNatEq_nat]
            simp only [show ¬(ph6 + 6 = 1) by omega, show ¬(ph6 + 6 = 2) by omega,
              show ¬(ph6 + 6 = 3) by omega, show ¬(ph6 + 6 = 4) by omega, show ¬(ph6 + 6 = 5) by omega,
              decide_false, boolToVal, natToVal_zero, listToVal]
        change valFoldAux valBodyTokStep (wordToVal ws) (valBodyTokStep _) (natToVal n) = _
        rw [hstep, ih]; rfl
  have htok_lt : ∀ (w : Word) (ph cur : Nat) (rev : List Nat),
      (∀ t ∈ rev, t < 3 ∨ t - 3 < n) →
      ∀ t ∈ (w.foldl (bodyTokStep n) (ph, cur, rev)).2.2, t < 3 ∨ t - 3 < n := by
    intro w; induction w with
    | nil => intro _ _ _ hr t ht; exact hr t ht
    | cons b ws ih =>
        intro ph cur rev hr t ht
        rcases ph with _ | _ | _ | _ | _ | _ | ph6
        · exact ih 6 0 [] (fun _ h => nomatch h) t ht
        · cases b <;> exact ih _ 0 rev hr t ht
        · cases b
          · exact ih 1 0 (0 :: rev)
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact Or.inl (by decide); exact hr x h) t ht
          · exact ih 1 0 (1 :: rev)
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact Or.inl (by decide); exact hr x h) t ht
        · cases b
          · exact ih 1 0 (2 :: rev)
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact Or.inl (by decide); exact hr x h) t ht
          · exact ih 4 0 rev hr t ht
        · cases b
          · exact ih 6 0 [] (fun _ h => nomatch h) t ht
          · exact ih 5 0 rev hr t ht
        · cases b
          · by_cases hlt : cur < n
            · simp only [List.foldl_cons, bodyTokStep, hlt, ↓reduceIte] at ht
              exact ih 1 0 ((cur + 3) :: rev) (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h
                · exact Or.inr (by omega)
                · exact hr x h) t ht
            · simp only [List.foldl_cons, bodyTokStep, hlt, ↓reduceIte] at ht
              exact ih 6 0 [] (fun _ h => nomatch h) t ht
          · exact ih 5 (cur + 1) rev hr t ht
        · exact ih 6 0 [] (fun _ h => nomatch h) t ht
  have hrpn : ∀ (ts : List Nat) (st : Option (List (FiniteSearch.Formula n))),
      (∀ t ∈ ts, t < 3 ∨ t - 3 < n) →
      valFoldAux valRpnBuildStep (listToVal natToVal ts) (optToVal (listToVal formulaToVal) st) .nil =
      optToVal (listToVal formulaToVal) (ts.foldl (rpnBuildStep (n := n)) st) := by
    intro ts; induction ts with
    | nil => intro st _; rfl
    | cons tok rest ih =>
        intro st hall
        have h1 := hall tok List.mem_cons_self
        have hrest : ∀ t ∈ rest, t < 3 ∨ t - 3 < n := fun t ht => hall t (List.mem_cons_of_mem tok ht)
        have hstep : valRpnBuildStep (.cons (natToVal tok) (.cons (optToVal (listToVal formulaToVal) st) .nil)) =
            optToVal (listToVal formulaToVal) (rpnBuildStep st tok) := by
          cases st with
          | none => rfl
          | some stk =>
              dsimp only [valRpnBuildStep, rpnBuildStep, optToVal, valFst, valSnd]
              rcases tok with _ | _ | _ | k
              · rw [← natToVal_zero, valNatEq_nat]; simp [boolToVal, formulaToVal, listToVal, optToVal]
              · rw [← natToVal_zero, valNatEq_nat, valNatEq_nat]
                simp only [show ¬(1 = 0) by decide, decide_false, decide_true, boolToVal]
                cases stk <;> simp [formulaToVal, listToVal, optToVal, natToVal_zero]
              · rw [← natToVal_zero, valNatEq_nat, valNatEq_nat, valNatEq_nat]
                simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, decide_false, decide_true, boolToVal]
                rcases stk with _ | ⟨g1, _ | ⟨g2, tl⟩⟩ <;> simp [formulaToVal, listToVal, optToVal, natToVal_zero]
              · have hk : k < n := by omega
                rw [← natToVal_zero, valNatEq_nat, valNatEq_nat, valNatEq_nat]
                simp only [show ¬(k + 3 = 0) by omega, show ¬(k + 3 = 1) by omega,
                  show ¬(k + 3 = 2) by omega, decide_false, boolToVal]
                rw [valNatSub_nat]; simp [hk, formulaToVal, listToVal, optToVal]
        change valFoldAux valRpnBuildStep (listToVal natToVal rest) (valRpnBuildStep _) .nil = _
        rw [hstep, ih _ hrest]; rfl
  have h0 := htok body 1 0 []
  simp only [natToVal_zero, listToVal] at h0
  dsimp only [valDecodeBody, rpnDecodeBody]
  rw [h0]; dsimp only [valFst, valSnd]; rw [valNatEq_nat]
  by_cases h1 : (body.foldl (bodyTokStep n) (1, 0, [])).1 = 1
  · rw [decide_eq_true h1]; simp only [h1, ↓reduceIte, boolToVal]
    have hlt := htok_lt body 1 0 [] (fun _ h => nomatch h)
    have hr := hrpn _ (some []) hlt
    dsimp only [optToVal, listToVal] at hr
    rw [hr]
    cases (body.foldl (bodyTokStep n) (1, 0, [])).2.2.foldl (rpnBuildStep (n := n)) (some []) with
    | none => rfl
    | some stk =>
        rcases stk with _ | ⟨f, _ | ⟨g, tl⟩⟩ <;> rfl
  · rw [decide_eq_false h1]; simp [h1, boolToVal, optToVal]

/-- `valDecodeBody` is `ValPolyComp` on pairs `.cons nVal body`. -/
theorem vp_valDecodeBody : ValPolyComp (fun p => valDecodeBody (valFst p) (valSnd p)) := by
  have htok_step : ValPolyComp valBodyTokStep :=
    valPolyComp_congr (fun a => by
      have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
      have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
      simp only [valBodyTokStep, hf, hs]
      cases valNatEq (.cons (valFst (valFst (valSnd a))) (natToVal 1)) with
      | cons _ _ => cases valFst a <;> rfl
      | nil =>
          cases valNatEq (.cons (valFst (valFst (valSnd a))) (natToVal 2)) with
          | cons _ _ => cases valFst a <;> rfl
          | nil =>
              cases valNatEq (.cons (valFst (valFst (valSnd a))) (natToVal 3)) with
              | cons _ _ => cases valFst a <;> rfl
              | nil =>
                  cases valNatEq (.cons (valFst (valFst (valSnd a))) (natToVal 4)) with
                  | cons _ _ => cases valFst a <;> rfl
                  | nil =>
                      cases valNatEq (.cons (valFst (valFst (valSnd a))) (natToVal 5)) with
                      | nil => rfl
                      | cons _ _ =>
                          cases valFst a with
                          | cons _ _ => rfl
                          | nil =>
                              cases valNatLt (.cons (valFst (valSnd (valFst (valSnd a)))) (valSnd (valSnd a))) <;> rfl)
    (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_p2) (vp_const (natToVal 1)))
      (vp_ite vp_fst
        (vp_pair (vp_const (natToVal 3)) (vp_pair (vp_const .nil) (vp_sndOf (vp_sndOf vp_p2))))
        (vp_pair (vp_const (natToVal 2)) (vp_pair (vp_const .nil) (vp_sndOf (vp_sndOf vp_p2)))))
      (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_p2) (vp_const (natToVal 2)))
        (vp_ite vp_fst
          (vp_pair (vp_const (natToVal 1))
            (vp_pair (vp_const .nil) (vp_pair (vp_const (natToVal 1)) (vp_sndOf (vp_sndOf vp_p2)))))
          (vp_pair (vp_const (natToVal 1))
            (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) (vp_sndOf (vp_sndOf vp_p2))))))
        (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_p2) (vp_const (natToVal 3)))
          (vp_ite vp_fst
            (vp_pair (vp_const (natToVal 4)) (vp_pair (vp_const .nil) (vp_sndOf (vp_sndOf vp_p2))))
            (vp_pair (vp_const (natToVal 1))
              (vp_pair (vp_const .nil) (vp_pair (vp_const (natToVal 2)) (vp_sndOf (vp_sndOf vp_p2))))))
          (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_p2) (vp_const (natToVal 4)))
            (vp_ite vp_fst
              (vp_pair (vp_const (natToVal 5)) (vp_pair (vp_const .nil) (vp_sndOf (vp_sndOf vp_p2))))
              (vp_const (.cons (natToVal 6) (.cons .nil .nil))))
            (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_p2) (vp_const (natToVal 5)))
              (vp_ite vp_fst
                (vp_pair (vp_const (natToVal 5))
                  (vp_pair (vp_comp vp_valNatSucc (vp_fstOf (vp_sndOf vp_p2))) (vp_sndOf (vp_sndOf vp_p2))))
                (vp_ite (vp_map2 vp_valNatLt (vp_fstOf (vp_sndOf vp_p2)) vp_t2)
                  (vp_pair (vp_const (natToVal 1))
                    (vp_pair (vp_const .nil)
                      (vp_pair (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf vp_p2)) (vp_const (natToVal 3)))
                        (vp_sndOf (vp_sndOf vp_p2)))))
                  (vp_const (.cons (natToVal 6) (.cons .nil .nil)))))
              (vp_const (.cons (natToVal 6) (.cons .nil .nil))))))))
  have hlen1 : valSpineLen (natToVal 1) = 1 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length,
      SanthanamMA1LowerBound.bitLen_div_two (by decide)]
    simp [SanthanamMA1LowerBound.bitLen]
  have hlen3 : valSpineLen (natToVal 3) ≤ 2 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length]
    exact SanthanamMA1LowerBound.bitLen_le_of_lt_pow (by decide : 3 < 2 ^ 2)
  have hph_sz : ∀ k : Nat, k ≤ 6 → encSize (natToVal k) ≤ 20 := by
    intro k hk
    have hlt : k < 2 ^ 3 := by omega
    have := encSize_natToVal_le_of_lt_pow hlt; omega
  have htok_bd : ∀ xs acc ctx : Val,
      valFoldBound valBodyTokStep xs acc ctx (64 * encSize (.cons xs (.cons acc ctx)) ^ 2 + 64) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (B M : Nat),
        encSize ac ≤ M →
        valSpineLen (valFst (valSnd ac)) + 2 * valSpineLen ys + 2 ≤ B →
        encSize (valSnd (valSnd ac)) + valSpineLen ys * (4 * B + 20) + 4 * B + 32 ≤ M →
        valFoldBound valBodyTokStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac B M ha _ _; exact ha
      | cons ch t ihch iht =>
          clear ihch
          intro ac B M ha hB hM
          refine ⟨ha, ?_⟩
          set cur := valFst (valSnd ac); set rev := valSnd (valSnd ac)
          have h1 := hph_sz 1 (by decide); have h2 := hph_sz 2 (by decide)
          have h3 := hph_sz 3 (by decide); have h4 := hph_sz 4 (by decide)
          have h5 := hph_sz 5 (by decide); have h6 := hph_sz 6 (by decide)
          have hsucc := valNatAdd_bits_and_len cur (natToVal 1)
          have hadd3 := valNatAdd_bits_and_len cur (natToVal 3)
          have hs1 := encSize_of_valIsBits hsucc.1
          have hs3 := encSize_of_valIsBits hadd3.1
          simp only [valSpineLen] at hB hM
          rw [Nat.add_comm 1 (valSpineLen t), Nat.succ_mul (valSpineLen t)] at hM
          have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          change valFoldBound valBodyTokStep t
            (match valNatEq (.cons (valFst ac) (natToVal 1)) with
              | .cons _ _ => match ch with
                  | .nil => .cons (natToVal 2) (.cons .nil rev)
                  | .cons _ _ => .cons (natToVal 3) (.cons .nil rev)
              | .nil =>
                  match valNatEq (.cons (valFst ac) (natToVal 2)) with
                  | .cons _ _ => match ch with
                      | .nil => .cons (natToVal 1) (.cons .nil (.cons .nil rev))
                      | .cons _ _ => .cons (natToVal 1) (.cons .nil (.cons (natToVal 1) rev))
                  | .nil =>
                      match valNatEq (.cons (valFst ac) (natToVal 3)) with
                      | .cons _ _ => match ch with
                          | .nil => .cons (natToVal 1) (.cons .nil (.cons (natToVal 2) rev))
                          | .cons _ _ => .cons (natToVal 4) (.cons .nil rev)
                      | .nil =>
                          match valNatEq (.cons (valFst ac) (natToVal 4)) with
                          | .cons _ _ => match ch with
                              | .nil => .cons (natToVal 6) (.cons .nil .nil)
                              | .cons _ _ => .cons (natToVal 5) (.cons .nil rev)
                          | .nil =>
                              match valNatEq (.cons (valFst ac) (natToVal 5)) with
                              | .cons _ _ =>
                                  match ch with
                                  | .cons _ _ => .cons (natToVal 5) (.cons (valNatSucc cur) rev)
                                  | .nil => match valNatLt (.cons cur ctx) with
                                    | .cons _ _ =>
                                        .cons (natToVal 1) (.cons .nil (.cons (valNatAdd (.cons cur (natToVal 3))) rev))
                                    | .nil => .cons (natToVal 6) (.cons .nil .nil)
                              | .nil => .cons (natToVal 6) (.cons .nil .nil)) ctx M
          cases valNatEq (.cons (valFst ac) (natToVal 1))
          · cases valNatEq (.cons (valFst ac) (natToVal 2))
            · cases valNatEq (.cons (valFst ac) (natToVal 3))
              · cases valNatEq (.cons (valFst ac) (natToVal 4))
                · cases valNatEq (.cons (valFst ac) (natToVal 5))
                  · exact iht _ B M (by simp only [encSize]; omega) (by simp only [hf, hs, valSpineLen]; omega)
                      (by simp only [hf, hs, encSize]; omega)
                  · cases ch
                    · cases valNatLt (.cons cur ctx)
                      · exact iht _ B M (by simp only [encSize]; omega) (by simp only [hf, hs, valSpineLen]; omega)
                          (by simp only [hf, hs, encSize]; omega)
                      · exact iht _ B M (by simp only [encSize]; omega) (by simp only [hf, hs, valSpineLen]; omega)
                          (by simp only [hf, hs, encSize]; omega)
                    · exact iht _ B M (by simp only [valNatSucc, encSize]; omega)
                        (by simp only [valNatSucc, hf, hs]; omega)
                        (by simp only [hf, hs, encSize]; omega)
                · cases ch <;> exact iht _ B M (by simp only [encSize]; omega)
                    (by simp only [hf, hs, valSpineLen]; omega) (by simp only [hf, hs, encSize]; omega)
              · cases ch <;> exact iht _ B M (by simp only [encSize]; omega)
                  (by simp only [hf, hs, valSpineLen]; omega) (by simp only [hf, hs, encSize]; omega)
            · cases ch <;> exact iht _ B M (by simp only [encSize]; omega)
                (by simp only [hf, hs, valSpineLen]; omega) (by simp only [hf, hs, encSize]; omega)
          · cases ch <;> exact iht _ B M (by simp only [encSize]; omega)
              (by simp only [hf, hs, valSpineLen]; omega) (by simp only [hf, hs, encSize]; omega)
    set S := encSize (.cons xs (.cons acc ctx))
    have hSpos : 1 ≤ S := encSize_pos _
    have hS12 : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hSpos
    have hsp1 := valSpineLen_le_encSize (valFst (valSnd acc))
    have hsp2 := valSpineLen_le_encSize xs
    have hfc : encSize (valFst (valSnd acc)) ≤ encSize acc ∧ encSize (valSnd (valSnd acc)) ≤ encSize acc := by
      cases acc with
      | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons _ p => cases p with
          | nil => simp [valFst, valSnd, encSize]
          | cons _ _ => simp [valFst, valSnd, encSize]; omega
    set B := 3 * S + 2
    have hB : valSpineLen (valFst (valSnd acc)) + 2 * valSpineLen xs + 2 ≤ B := by
      dsimp only [B, S, encSize]; omega
    have hmul : valSpineLen xs * (4 * B + 20) ≤ 12 * S ^ 2 + 28 * S := by
      have hxS : valSpineLen xs ≤ S := by dsimp only [S, encSize]; omega
      have h1 : valSpineLen xs * (4 * B + 20) ≤ S * (12 * S + 28) :=
        Nat.mul_le_mul hxS (by dsimp only [B]; omega)
      have h2 : S * (12 * S + 28) = 12 * S ^ 2 + 28 * S := by ring
      omega
    have hacc_S : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    have hrev_S : encSize (valSnd (valSnd acc)) ≤ S := by omega
    have hB4 : 4 * B + 32 = 12 * S + 40 := by dsimp only [B]; omega
    exact hgen xs acc B (64 * S ^ 2 + 64) (by omega) hB (by omega)
  have hrpn_step : ValPolyComp valRpnBuildStep := by
    have hcomp :=
      vp_opt_bind vp_p2
        (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_snd) (vp_const .nil))
          (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) vp_fst))
          (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_snd) (vp_const (natToVal 1)))
            (vp_ite vp_fst
              (vp_pair (vp_const .nil)
                (vp_pair (vp_pair (vp_const (.cons .nil .nil)) (vp_fstOf vp_fst)) (vp_sndOf vp_fst)))
              (vp_const .nil))
            (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_snd) (vp_const (natToVal 2)))
              (vp_ite vp_fst
                (vp_ite (vp_sndOf vp_fst)
                  (vp_pair (vp_const .nil)
                    (vp_pair (vp_pair (vp_pair (vp_const valTrue) (vp_fstOf vp_fst)) (vp_fstOf (vp_sndOf vp_fst)))
                      (vp_sndOf (vp_sndOf vp_fst))))
                  (vp_const .nil))
                (vp_const .nil))
              (vp_pair (vp_const .nil)
                (vp_pair (vp_pair (vp_const .nil)
                  (vp_map2 vp_valNatSub (vp_fstOf vp_snd) (vp_const (natToVal 3)))) vp_fst)))))
    exact valPolyComp_congr (fun a => by
      have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
      have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
      dsimp only [valRpnBuildStep]
      cases valFst (valSnd a) with
      | nil => rfl
      | cons _ stk =>
          simp only [hf, hs]
          cases valNatEq (.cons (valFst a) .nil) with
          | cons _ _ => rfl
          | nil =>
              cases valNatEq (.cons (valFst a) (natToVal 1)) with
              | cons _ _ => cases stk <;> rfl
              | nil =>
                  cases valNatEq (.cons (valFst a) (natToVal 2)) with
                  | nil => rfl
                  | cons _ _ =>
                      cases stk with
                      | nil => rfl
                      | cons g1 t1 => cases t1 <;> rfl) hcomp
  obtain ⟨cS, kS, hcS, hsub3⟩ := valPolyComp_size_le (vp_map2 vp_valNatSub vp_id (vp_const (natToVal 3)))
  have hrpn_fold : ValPolyComp (fun st => valFoldAux valRpnBuildStep (valSnd (valSnd st)) (.cons .nil .nil) .nil) :=
    vp_fold_add hrpn_step (cS + 16) (max 1 kS) (fun h acc ctx => by
      have hpos_h := encSize_pos h; have hpos_c := encSize_pos ctx
      have hs := hsub3 h
      have hpow1 : encSize h ^ kS ≤ (encSize h + encSize ctx) ^ max 1 kS :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) kS)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 kS))
      have hpow2 : 1 ≤ (encSize h + encSize ctx) ^ max 1 kS := Nat.one_le_pow _ _ (by omega)
      have hcs_le : cS * encSize h ^ kS ≤ cS * (encSize h + encSize ctx) ^ max 1 kS :=
        Nat.mul_le_mul_left cS hpow1
      have hmul_add : (cS + 16) * (encSize h + encSize ctx) ^ max 1 kS =
          cS * (encSize h + encSize ctx) ^ max 1 kS + 16 * (encSize h + encSize ctx) ^ max 1 kS :=
        Nat.add_mul cS 16 _
      cases acc with
      | nil => simp [valRpnBuildStep, valFst, valSnd, encSize]
      | cons a1 stk =>
          have ha1 := encSize_pos a1
          have htr : encSize valTrue = 3 := rfl
          dsimp only [valRpnBuildStep, valFst, valSnd]
          cases valNatEq (.cons h .nil)
          · cases valNatEq (.cons h (natToVal 1))
            · cases valNatEq (.cons h (natToVal 2))
              · simp only [encSize]; omega
              · cases stk with
                | nil => simp only [encSize]; omega
                | cons g1 t1 =>
                    cases t1 with
                    | nil => simp only [encSize]; omega
                    | cons g2 tl => simp only [encSize]; omega
            · cases stk with
              | nil => simp only [encSize]; omega
              | cons g tl => simp only [encSize]; omega
          · simp only [encSize]; omega)
      (vp_sndOf vp_snd) (vp_const (.cons .nil .nil)) (vp_const .nil)
  have hfinal :=
    vp_let
      (vp_fold htok_step ⟨128, 2, by decide, fun xs acc ctx => by
        have hpos := encSize_pos (.cons xs (.cons acc ctx))
        have h1 : 1 ≤ encSize (.cons xs (.cons acc ctx)) ^ 2 := by rw [Nat.pow_two]; nlinarith
        exact valFoldBound_mono (by omega) (htok_bd xs acc ctx)⟩
        vp_snd (vp_const (.cons (natToVal 1) (.cons .nil .nil))) vp_fst)
      (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_fst) (vp_const (natToVal 1)))
        (vp_opt_bind (vp_comp hrpn_fold vp_fst)
          (vp_ite vp_fst
            (vp_ite (vp_sndOf vp_fst) (vp_const .nil) (vp_pair (vp_const .nil) (vp_fstOf vp_fst)))
            (vp_const .nil)))
        (vp_const .nil))
  exact valPolyComp_congr (fun a => by
    have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    dsimp only [valDecodeBody]
    simp only [hf, hs]
    cases valNatEq (.cons (valFst (valFoldAux valBodyTokStep (valSnd a)
        (.cons (natToVal 1) (.cons .nil .nil)) (valFst a)))
      (natToVal 1)) with
    | nil => rfl
    | cons _ _ =>
        cases valFoldAux valRpnBuildStep (valSnd (valSnd (valFoldAux valBodyTokStep (valSnd a)
          (.cons (natToVal 1) (.cons .nil .nil)) (valFst a)))) (.cons .nil .nil) .nil with
        | nil => rfl
        | cons _ stk =>
            simp only [hf, hs]
            cases stk with
            | nil => rfl
            | cons f tl => cases tl <;> rfl) hfinal

/-- Full `QBF` decoder matching `SelfReduciblePSPACE.decodeQBF` in `Val`. -/
def valDecodeQBF (xs : Val) : Val :=
  match valParseUnary xs with
  | .nil => .nil
  | .cons _ p =>
      let nU := valFst p; let tail := valSnd p
      match valNatLe (.cons (valListLen nU) (valListLen tail)) with
      | .nil => .nil
      | .cons _ _ =>
          let qs := valTakeBy nU tail
          let body := valDropBy nU tail
          match valDecodeBody (valListLen nU) body with
          | .nil => .nil
          | .cons _ f => .cons .nil (.cons qs f)

/-- `valDecodeQBF` agrees with `SelfReduciblePSPACE.decodeQBF` on `wordToVal`. -/
theorem valDecodeQBF_word (xs : Word) :
    valDecodeQBF (wordToVal xs) =
      optToVal (fun p : (qs : List Bool) × FiniteSearch.Formula qs.length =>
        .cons (wordToVal p.1) (formulaToVal p.2)) (SelfReduciblePSPACE.decodeQBF xs) := by
  cases hd : SelfReduciblePSPACE.decodeQBF xs with
  | some p =>
      rcases p with ⟨qs, f⟩
      have hxs : xs = SelfReduciblePSPACE.encodeQBF qs f := SelfReduciblePSPACE.decodeQBF_sound hd
      subst hxs
      dsimp only [valDecodeQBF, optToVal]
      rw [valParseUnary_word]
      have hp : SATCertificate.parseUnary (SelfReduciblePSPACE.encodeQBF qs f) =
          some (qs.length, qs ++ SATCertificate.encodeBody f) := by
        simp [SelfReduciblePSPACE.encodeQBF, List.append_assoc]
      rw [hp]; dsimp only [optToVal, valFst, valSnd]
      rw [valListLen_eq, valSpineLen_unaryVal, valListLen_word, valNatLe_nat]
      have hle : qs.length ≤ (qs ++ SATCertificate.encodeBody f).length := by simp
      rw [decide_eq_true hle]; dsimp only [boolToVal]
      rw [valTakeBy_word, valDropBy_word, valSpineLen_unaryVal, List.take_left, List.drop_left,
        valDecodeBody_word, rpnDecodeBody_eq_decodeBody]
      have hdb := SATCertificate.decodeBody_encodeBody f [] (Nat.le_refl _)
      rw [List.append_nil] at hdb
      rw [hdb]; rfl
  | none =>
      dsimp only [valDecodeQBF, optToVal]
      rw [valParseUnary_word]
      cases hp : SATCertificate.parseUnary xs with
      | none => rfl
      | some p =>
          dsimp only [optToVal, valFst, valSnd]
          rw [valListLen_eq, valSpineLen_unaryVal, valListLen_word, valNatLe_nat]
          by_cases hle : p.1 ≤ p.2.length
          · rw [decide_eq_true hle]; dsimp only [boolToVal]
            rw [valTakeBy_word, valDropBy_word, valSpineLen_unaryVal, valDecodeBody_word,
              rpnDecodeBody_eq_decodeBody]
            cases hdb : SATCertificate.decodeBody p.1 (p.2.drop p.1).length (p.2.drop p.1) with
            | none => rfl
            | some r =>
                rcases r with ⟨f, rest⟩
                cases rest with
                | cons _ _ => rfl
                | nil =>
                    exfalso
                    have htk : (p.2.take p.1).length = p.1 := by simp [List.length_take, Nat.min_eq_left hle]
                    have hbody := SATCertificate.decodeBody_sound hdb
                    rw [List.append_nil] at hbody
                    have hxs : xs = SelfReduciblePSPACE.encodeQBF (p.2.take p.1) (htk.symm ▸ f) := by
                      have h1 := SATCertificate.parseUnary_sound hp
                      have hcast : ∀ (m : Nat) (qs : List Bool) (hm : qs.length = m) (g : FiniteSearch.Formula m),
                          SelfReduciblePSPACE.encodeQBF qs (hm.symm ▸ g) =
                            SATCertificate.unary m ++ qs ++ SATCertificate.encodeBody g := by
                        intro m qs hm g; subst hm; rfl
                      rw [hcast p.1 (p.2.take p.1) htk f, ← hbody, List.append_assoc,
                        List.take_append_drop, ← h1]
                    rw [hxs, SelfReduciblePSPACE.decodeQBF_encodeQBF] at hd
                    cases hd
          · rw [decide_eq_false hle]; rfl

/-- `valDecodeQBF` is `ValPolyComp`. -/
theorem vp_valDecodeQBF : ValPolyComp valDecodeQBF :=
  valPolyComp_congr (fun a => by
    have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    dsimp only [valDecodeQBF]
    cases valParseUnary a with
    | nil => rfl
    | cons _ p =>
        simp only [hf, hs]
        cases valNatLe (.cons (valListLen (valFst p)) (valListLen (valSnd p))) with
        | nil => rfl
        | cons _ _ =>
            simp only [hf, hs]
            cases valDecodeBody (valListLen (valFst p)) (valDropBy (valFst p) (valSnd p)) <;> rfl)
  (vp_opt_bind vp_valParseUnary
    (vp_ite (vp_map2 vp_valNatLe (vp_comp vp_valListLen (vp_fstOf vp_fst)) (vp_comp vp_valListLen (vp_sndOf vp_fst)))
      (vp_opt_bind (vp_map2 vp_valDecodeBody (vp_comp vp_valListLen (vp_fstOf vp_fst))
        (vp_map2 vp_valDropBy (vp_fstOf vp_fst) (vp_sndOf vp_fst)))
        (vp_pair (vp_const .nil) (vp_pair (vp_map2 vp_valTakeBy (vp_fstOf vp_p2) (vp_sndOf vp_p2)) vp_fst)))
      (vp_const .nil)))

end QBFComp

/-! ## Section 3: Shamir/Shen Self-Checker Compilation -/

section ShamirCheckComp

/-- Canonical `Val` encoding of `SanthanamMA1LowerBound.ShamirOp`:
`.quant q v ↦ .cons valTrue (.cons (boolToVal q) (natToVal v))` and `.lin v ↦ .cons .nil (natToVal v)`. -/
def shamirOpToVal : SanthanamMA1LowerBound.ShamirOp → Val
  | .quant q v => .cons valTrue (.cons (boolToVal q) (natToVal v))
  | .lin v => .cons .nil (natToVal v)

private def linRangeStep (a : Val) : Val :=
  let ac := valFst (valSnd a)
  let iU := valFst ac; let rev := valSnd ac
  .cons (.cons .nil iU) (.cons (.cons .nil (valListLen iU)) rev)

/-- Build `listToVal shamirOpToVal ((List.range (valSpineLen u)).map .lin)` in reversed order. -/
def valLinRangeRev (u : Val) : Val :=
  valSnd (valFoldAux linRangeStep u (.cons .nil .nil) .nil)

private theorem valLinRangeRev_eq (u : Val) :
    valLinRangeRev u = listToVal shamirOpToVal ((List.range (valSpineLen u)).map .lin).reverse := by
  have hgen : ∀ (v : Val) (k : Nat) (acc : List SanthanamMA1LowerBound.ShamirOp),
      valSnd (valFoldAux linRangeStep v (.cons (unaryVal k) (listToVal shamirOpToVal acc)) .nil) =
      listToVal shamirOpToVal ((((List.range (valSpineLen v)).map (fun j => .lin (k + j))).reverse) ++ acc) := by
    intro v; induction v with
    | nil => intro k acc; simp [valFoldAux, valSnd, valSpineLen]
    | cons _ t _ iht =>
        intro k acc
        change valSnd (valFoldAux linRangeStep t
          (.cons (unaryVal (k + 1))
            (.cons (.cons .nil (valListLen (unaryVal k))) (listToVal shamirOpToVal acc))) .nil) = _
        rw [valListLen_eq, valSpineLen_unaryVal]
        have h1 := iht (k + 1) (.lin k :: acc)
        dsimp only [listToVal, shamirOpToVal] at h1
        rw [h1]; congr 1
        simp only [valSpineLen, Nat.add_comm 1 (valSpineLen t), List.range_succ_eq_map,
          List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_zero]
        have hfun : (fun j => SanthanamMA1LowerBound.ShamirOp.lin (k + 1 + j)) =
            (fun j => SanthanamMA1LowerBound.ShamirOp.lin (k + j)) ∘ Nat.succ := by
          ext j; simp only [Function.comp_def]; congr 1; omega
        rw [hfun]
  have h0 := hgen u 0 []
  simp only [unaryVal, listToVal, Nat.zero_add, List.append_nil] at h0
  exact h0

private theorem vp_valLinRangeRev : ValPolyComp valLinRangeRev := by
  have hstep : ValPolyComp linRangeStep :=
    vp_pair (vp_pair (vp_const .nil) (vp_fstOf vp_p2))
      (vp_pair (vp_pair (vp_const .nil) (vp_comp vp_valListLen (vp_fstOf vp_p2))) (vp_sndOf vp_p2))
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound linRangeStep xs acc ctx (20 * encSize (.cons xs (.cons acc ctx)) ^ 2 + 24) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (B M : Nat), encSize ac ≤ M →
        valSpineLen (valFst ac) + valSpineLen ys ≤ B →
        encSize (valFst ac) + encSize (valSnd ac) + valSpineLen ys * (4 * B + 12) + 4 ≤ M →
        valFoldBound linRangeStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac B M ha _ _; exact ha
      | cons ch t ihch iht =>
          clear ihch; intro ac B M ha hB hM
          refine ⟨ha, ?_⟩
          have hll : encSize (valListLen (valFst ac)) ≤ 4 * B + 5 := by
            rw [valListLen_eq]
            have h1 := encSize_natToVal (valSpineLen (valFst ac))
            have h2 := bitLen_le_self (valSpineLen (valFst ac)); omega
          simp only [valSpineLen] at hB hM
          rw [Nat.add_comm 1 (valSpineLen t), Nat.succ_mul (valSpineLen t)] at hM
          have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          change valFoldBound linRangeStep t
            (.cons (.cons .nil (valFst ac)) (.cons (.cons .nil (valListLen (valFst ac))) (valSnd ac))) ctx M
          exact iht _ B M (by simp only [encSize]; omega) (by simp only [hf, valSpineLen]; omega)
            (by simp only [hf, hs, encSize]; omega)
    set S := encSize (.cons xs (.cons acc ctx))
    have hSpos : 1 ≤ S := encSize_pos _
    have hS12 : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hSpos
    have hsp1 := valSpineLen_le_encSize (valFst acc); have hsp2 := valSpineLen_le_encSize xs
    have hfc : encSize (valFst acc) + encSize (valSnd acc) ≤ encSize acc + 1 := by
      cases acc with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    have hmul : valSpineLen xs * (4 * S + 12) ≤ 4 * S ^ 2 + 12 * S := by
      have hx : valSpineLen xs ≤ S := by dsimp only [S, encSize]; omega
      have h1 := Nat.mul_le_mul_right (4 * S + 12) hx
      have : S * (4 * S + 12) = 4 * S ^ 2 + 12 * S := by ring
      omega
    have hacc : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    exact hgen xs acc S (20 * S ^ 2 + 24) (by omega) (by dsimp only [S, encSize]; omega) (by omega)
  exact vp_sndOf (vp_fold hstep ⟨44, 2, by decide, fun xs acc ctx => by
    have hpos := encSize_pos (.cons xs (.cons acc ctx))
    have h1 : 1 ≤ encSize (.cons xs (.cons acc ctx)) ^ 2 := by rw [Nat.pow_two]; nlinarith
    exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
    vp_id (vp_const (.cons .nil .nil)) (vp_const .nil))

private def shamirOpsStep (a : Val) : Val :=
  let q := valFst a; let ac := valFst (valSnd a)
  let iU := valFst ac; let rev := valSnd ac
  let iU' := .cons .nil iU
  let rev1 := .cons (.cons valTrue (.cons q (valListLen iU))) rev
  .cons iU' (valAppend (valLinRangeRev iU') rev1)

/-- Compile `SanthanamMA1LowerBound.shamirOps qs` in `Val`. -/
def valShamirOps (qs : Val) : Val :=
  valRev (valSnd (valFoldAux shamirOpsStep qs (.cons .nil .nil) .nil))

/-- `valShamirOps` agrees with `SanthanamMA1LowerBound.shamirOps` on `wordToVal`. -/
theorem valShamirOps_word (qs : Word) :
    valShamirOps (wordToVal qs) = listToVal shamirOpToVal (SanthanamMA1LowerBound.shamirOps qs) := by
  have hgen : ∀ (w : Word) (i : Nat) (acc : List SanthanamMA1LowerBound.ShamirOp),
      valSnd (valFoldAux shamirOpsStep (wordToVal w) (.cons (unaryVal i) (listToVal shamirOpToVal acc)) .nil) =
      listToVal shamirOpToVal ((SanthanamMA1LowerBound.shamirOpsFrom i w).reverse ++ acc) := by
    intro w; induction w with
    | nil => intro i acc; simp [wordToVal, valFoldAux, valSnd, SanthanamMA1LowerBound.shamirOpsFrom]
    | cons q rest ih =>
        intro i acc
        change valSnd (valFoldAux shamirOpsStep (wordToVal rest)
          (.cons (unaryVal (i + 1))
            (valAppend (valLinRangeRev (unaryVal (i + 1)))
              (.cons (.cons valTrue (.cons (boolToVal q) (valListLen (unaryVal i))))
                (listToVal shamirOpToVal acc)))) .nil) = _
        rw [valListLen_eq, valSpineLen_unaryVal, valLinRangeRev_eq, valSpineLen_unaryVal]
        have hrev1 : Val.cons (.cons valTrue (.cons (boolToVal q) (natToVal i))) (listToVal shamirOpToVal acc) =
            listToVal shamirOpToVal (.quant q i :: acc) := rfl
        rw [hrev1, valAppend_list, ih (i + 1)]
        congr 1
        simp only [SanthanamMA1LowerBound.shamirOpsFrom, List.reverse_cons, List.reverse_append,
          List.append_assoc, List.singleton_append]
  have h0 := hgen qs 0 []
  simp only [unaryVal, listToVal, List.append_nil] at h0
  dsimp only [valShamirOps, SanthanamMA1LowerBound.shamirOps]
  rw [h0, valRev_list, List.reverse_reverse]

/-- `valShamirOps` is `ValPolyComp`. -/
theorem vp_valShamirOps : ValPolyComp valShamirOps := by
  have hstep : ValPolyComp shamirOpsStep :=
    vp_let (vp_pair (vp_const .nil) (vp_fstOf vp_p2))
      (vp_pair vp_fst
        (vp_map2 vp_valAppend (vp_comp vp_valLinRangeRev vp_fst)
          (vp_pair (vp_pair (vp_const valTrue)
            (vp_pair (vp_fstOf vp_snd) (vp_comp vp_valListLen (vp_fstOf (vp_fstOf (vp_sndOf vp_snd))))))
            (vp_sndOf (vp_fstOf (vp_sndOf vp_snd))))))
  obtain ⟨cL, kL, hcL, hlin⟩ := valPolyComp_size_le vp_valLinRangeRev
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound shamirOpsStep xs acc ctx
        ((cL + 16) * (3 * encSize (.cons xs (.cons acc ctx)) + 4) ^ (kL + 2)) := by
    intro xs acc ctx
    set S := encSize (.cons xs (.cons acc ctx))
    set B := 3 * S + 4
    have hSpos : 1 ≤ S := encSize_pos _
    have hB1 : 1 ≤ B := by dsimp only [B]; omega
    have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M → encSize ys ≤ S →
        encSize (valFst ac) + 2 * valSpineLen ys + 2 ≤ B →
        encSize (valFst ac) + encSize (valSnd ac) +
          valSpineLen ys * (cL * B ^ kL + 5 * B + 16) + 2 * valSpineLen ys + 4 ≤ M →
        valFoldBound shamirOpsStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M ha _ _ _; exact ha
      | cons ch t ihch iht =>
          clear ihch; intro ac M ha hys hB hM
          refine ⟨ha, ?_⟩
          have hch_sz : encSize ch ≤ S := by simp only [encSize] at hys; omega
          have ht_sz : encSize t ≤ S := by simp only [encSize] at hys; omega
          have hiU'_sz : encSize (.cons .nil (valFst ac)) ≤ B := by
            simp only [encSize, valSpineLen] at hB ⊢; omega
          have hlr : encSize (valLinRangeRev (.cons .nil (valFst ac))) ≤ cL * B ^ kL :=
            Nat.le_trans (hlin _) (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left hiU'_sz kL))
          have hll : encSize (valListLen (valFst ac)) ≤ 4 * B + 5 := by
            rw [valListLen_eq]
            have h1 := encSize_natToVal (valSpineLen (valFst ac))
            have h2 := bitLen_le_self (valSpineLen (valFst ac))
            have h3 := valSpineLen_le_encSize (valFst ac); omega
          have happ := encSize_valAppend_le (valLinRangeRev (.cons .nil (valFst ac)))
            (.cons (.cons valTrue (.cons ch (valListLen (valFst ac)))) (valSnd ac))
          simp only [valSpineLen] at hB hM
          rw [Nat.add_comm 1 (valSpineLen t), Nat.succ_mul (valSpineLen t)] at hM
          have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          have hsz_t : encSize valTrue = 3 := rfl
          change valFoldBound shamirOpsStep t
            (.cons (.cons .nil (valFst ac))
              (valAppend (valLinRangeRev (.cons .nil (valFst ac)))
                (.cons (.cons valTrue (.cons ch (valListLen (valFst ac)))) (valSnd ac)))) ctx M
          exact iht _ M (by simp only [encSize] at happ ⊢; omega) ht_sz
            (by simp only [hf, encSize]; omega)
            (by simp only [hf, hs, encSize] at happ ⊢; omega)
    have hsp := valSpineLen_le_encSize xs
    have hfc : encSize (valFst acc) + encSize (valSnd acc) ≤ encSize acc + 1 := by
      cases acc with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    have hacc_le : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    have hxs_le : encSize xs ≤ S := by dsimp only [S, encSize]; omega
    have hfa_le : encSize (valFst acc) ≤ S := by
      have : encSize (valFst acc) ≤ encSize acc := by
        cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
      omega
    have hBk : 1 ≤ B ^ kL := Nat.one_le_pow kL B hB1
    have hB1k : B ≤ B ^ (kL + 1) := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left B hBk
    have hB2k : B ^ 2 ≤ B ^ (kL + 2) := by
      rw [Nat.pow_add]; exact Nat.le_mul_of_pos_left (B ^ 2) hBk
    have hBk1 : B ^ (kL + 1) ≤ B ^ (kL + 2) :=
      Nat.pow_le_pow_right hB1 (by omega)
    have hB_le_pow : B ≤ B ^ (kL + 2) := Nat.le_trans hB1k hBk1
    have hstep_le : valSpineLen xs * (cL * B ^ kL + 5 * B + 16) ≤
        (cL + 10) * B ^ (kL + 2) := by
      have h1 : valSpineLen xs ≤ B := by dsimp only [B]; omega
      have h2 := Nat.mul_le_mul_right (cL * B ^ kL + 5 * B + 16) h1
      have h3 : B * (cL * B ^ kL + 5 * B + 16) =
          cL * B ^ (kL + 1) + 5 * B ^ 2 + 16 * B := by
        rw [Nat.pow_succ, Nat.pow_two]; ring
      have h4 : 16 * B ≤ 5 * B ^ 2 := by dsimp only [B]; nlinarith
      nlinarith
    have hM_le : encSize (valFst acc) + encSize (valSnd acc) +
        valSpineLen xs * (cL * B ^ kL + 5 * B + 16) + 2 * valSpineLen xs + 4 ≤
        (cL + 16) * B ^ (kL + 2) := by
      have h5 : S + 2 * S + 5 ≤ 6 * B ^ (kL + 2) := by
        have hBeq : B = 3 * S + 4 := rfl; omega
      have h6 : (cL + 10) * B ^ (kL + 2) + 6 * B ^ (kL + 2) = (cL + 16) * B ^ (kL + 2) := by ring
      omega
    have hacc_M : encSize acc ≤ (cL + 16) * B ^ (kL + 2) := by
      have hBeq : B = 3 * S + 4 := rfl
      have : 1 * B ^ (kL + 2) ≤ (cL + 16) * B ^ (kL + 2) :=
        Nat.mul_le_mul_right (B ^ (kL + 2)) (by omega)
      omega
    exact hgen xs acc ((cL + 16) * B ^ (kL + 2)) hacc_M hxs_le (by dsimp only [B]; omega) hM_le
  have hpoly : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound shamirOpsStep x ac ct (cM * encSize (.cons x (.cons ac ct)) ^ kM) := by
    refine ⟨(cL + 16) * 7 ^ (kL + 2), kL + 2, by
      have := Nat.one_le_pow (kL + 2) 7 (by decide); nlinarith, fun x ac ct => ?_⟩
    have hpos := encSize_pos (.cons x (.cons ac ct))
    have hle : 3 * encSize (.cons x (.cons ac ct)) + 4 ≤ 7 * encSize (.cons x (.cons ac ct)) := by omega
    have hp := Nat.pow_le_pow_left hle (kL + 2)
    rw [Nat.mul_pow] at hp
    exact valFoldBound_mono (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (cL + 16) hp) (hbd x ac ct)
  unfold valShamirOps
  exact vp_comp vp_valRev (vp_sndOf (vp_fold hstep hpoly vp_id (vp_const (.cons .nil .nil)) (vp_const .nil)))

/-- Unary `max 2 (valSpineLen u)`. -/
def valMaxUnary2 (u : Val) : Val :=
  match u with
  | .nil => unaryVal 2
  | .cons _ .nil => unaryVal 2
  | .cons a (.cons b t) => .cons a (.cons b t)

/-- `valMaxUnary2 (unaryVal k)` has spine length `max 2 k`. -/
theorem valMaxUnary2_unary (k : Nat) : valMaxUnary2 (unaryVal k) = unaryVal (max 2 k) := by
  rcases k with _ | _ | k <;> rfl

/-- `valMaxUnary2` is `ValPolyComp`. -/
theorem vp_valMaxUnary2 : ValPolyComp valMaxUnary2 :=
  valPolyComp_congr (fun a => by cases a with | nil => rfl | cons _ t => cases t <;> rfl)
    (vp_ite vp_id (vp_ite vp_snd vp_id (vp_const (unaryVal 2))) (vp_const (unaryVal 2)))

/-- Compute Shamir parameters `(ops, (dU, (wLenU, m)))` from `(qs, f)`. -/
def valShamirParams (qs f : Val) : Val :=
  let ops := valShamirOps qs
  let dU := valMaxUnary2 (valFormulaMassU f)
  let B := valNatMul (.cons (natToVal 3) (valNatSucc (valNatMul (.cons (valListLen ops) (valListLen dU)))))
  let sInfo := valSerretInfo B
  let u3 := valSnd sInfo
  .cons ops (.cons dU (.cons (valAppend u3 u3) (valSerretPolyFromU3 u3)))

/-- `valShamirParams` matches `shamirOps`, `max 2 f.mass`, `shamirWordBits`, and `serretPoly (shamirExp f)`. -/
theorem valShamirParams_eq (qs : List Bool) (f : FiniteSearch.Formula qs.length) :
    valShamirParams (wordToVal qs) (formulaToVal f) =
      .cons (listToVal shamirOpToVal (SanthanamMA1LowerBound.shamirOps qs))
        (.cons (unaryVal (max 2 f.mass))
          (.cons (unaryVal (SanthanamMA1LowerBound.shamirWordBits f))
            (natToVal (SanthanamMA1LowerBound.serretPoly (SanthanamMA1LowerBound.shamirExp f))))) := by
  dsimp only [valShamirParams]
  rw [valShamirOps_word, valFormulaMassU_formula, valMaxUnary2_unary, valListLen_list,
    valListLen_eq, valSpineLen_unaryVal, valNatMul_nat, valNatSucc_nat, valNatMul_nat,
    valSerretInfo_nat]
  dsimp only [valSnd]
  rw [valAppend_unary, valSerretPolyFromU3_eq]
  simp only [SanthanamMA1LowerBound.shamirWordBits, SanthanamMA1LowerBound.shamirExp,
    SanthanamMA1LowerBound.serretDeg, Nat.two_mul]

/-- `valShamirParams` is `ValPolyComp` on pairs `.cons qs f`. -/
theorem vp_valShamirParams : ValPolyComp (fun p => valShamirParams (valFst p) (valSnd p)) :=
  vp_let (vp_comp vp_valShamirOps vp_fst)
    (vp_let (vp_comp vp_valMaxUnary2 (vp_comp vp_valFormulaMassU (vp_sndOf vp_snd)))
      (vp_let (vp_comp vp_valSerretInfo
        (vp_map2 vp_valNatMul (vp_const (natToVal 3))
          (vp_comp vp_valNatSucc (vp_map2 vp_valNatMul
            (vp_comp vp_valListLen vp_p2) (vp_comp vp_valListLen vp_fst)))))
        (vp_pair vp_p3 (vp_pair vp_p2
          (vp_pair (vp_map2 vp_valAppend (vp_sndOf vp_fst) (vp_sndOf vp_fst))
            (vp_comp vp_valSerretPolyFromU3 (vp_sndOf vp_fst)))))))

/-- `natBits n` stores `n.testBit i` at index `i`. -/
theorem natBits_getD_eq_testBit (n i : Nat) :
    (natBits n).getD i false = n.testBit i := by
  induction i generalizing n with
  | zero =>
      by_cases h0 : n = 0
      · subst h0; simp [natBits_zero]
      · have hp : 0 < n := Nat.pos_of_ne_zero h0
        rw [natBits_pos hp]; simp [Nat.testBit_zero]
  | succ i ih =>
      by_cases h0 : n = 0
      · subst h0; simp [natBits_zero]
      · have hp : 0 < n := Nat.pos_of_ne_zero h0
        rw [natBits_pos hp]
        change (natBits (n / 2)).getD i false = n.testBit (i + 1)
        rw [ih (n / 2), Nat.testBit_div_two]

/-- `valListGetDN` on `natToVal n` and `natToVal i` extracts `boolToVal (n.testBit i)`. -/
theorem valListGetDN_natToVal_testBit (n i : Nat) :
    valListGetDN (natToVal n) (natToVal i) .nil = boolToVal (n.testBit i) := by
  have h1 := valListGetDN_list boolToVal (natBits n) i false
  rw [← wordToVal_eq_listToVal, ← natToVal, natBits_getD_eq_testBit] at h1
  exact h1

/-- Universal Boolean fold over a right-spine list: returns `valTrue` iff `pred (.cons elem ctx)`
is truthy for every element. -/
def valAll (pred : Val → Val) (xs ctx : Val) : Val :=
  valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (pred (.cons (valFst a) (valSnd (valSnd a))))))
    xs valTrue ctx

/-- `valAll` agrees with `List.all` on `listToVal`. -/
theorem valAll_list {α : Type} (enc : α → Val) (pred : Val → Val) (p : α → Bool) (ctx : Val)
    (hpred : ∀ x : α, pred (.cons (enc x) ctx) = boolToVal (p x)) (xs : List α) :
    valAll pred (listToVal enc xs) ctx = boolToVal (xs.all p) := by
  have hgen : ∀ (ys : List α) (acc : Bool),
      valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (pred (.cons (valFst a) (valSnd (valSnd a))))))
        (listToVal enc ys) (boolToVal acc) ctx = boolToVal (acc && ys.all p) := by
    intro ys; induction ys with
    | nil => intro acc; simp [listToVal, valFoldAux]
    | cons y yt ih =>
        intro acc
        change valFoldAux _ (listToVal enc yt)
          (valAnd (.cons (boolToVal acc) (pred (.cons (enc y) ctx)))) ctx = _
        rw [hpred y, valAnd_bool, ih, List.all_cons, Bool.and_assoc]
  have h0 := hgen xs true
  simpa only [valAll, valTrue, Bool.true_and] using h0

/-- `valAll pred` is `ValPolyComp` whenever `pred` is `ValPolyComp`. -/
theorem vp_valAll {pred xs ctx : Val → Val}
    (hp : ValPolyComp pred) (hxs : ValPolyComp xs) (hctx : ValPolyComp ctx) :
    ValPolyComp (fun a => valAll pred (xs a) (ctx a)) := by
  have hstep : ValPolyComp (fun a =>
      valAnd (.cons (valFst (valSnd a)) (pred (.cons (valFst a) (valSnd (valSnd a)))))) :=
    vp_map2 vp_valAnd vp_p2 (vp_comp hp (vp_pair vp_fst vp_t2))
  exact vp_fold_add hstep 3 0 (fun h ac ct => by
    have hsz : ∀ u, encSize (valAnd u) ≤ 3 := fun u => by
      dsimp only [valAnd]
      cases h1 : valFst u <;> cases h2 : valSnd u <;> simp [encSize, valTrue, boolToVal]
    have h0 := hsz (.cons (valFst (valSnd (.cons h (.cons ac ct))))
      (pred (.cons (valFst (.cons h (.cons ac ct))) (valSnd (valSnd (.cons h (.cons ac ct)))))))
    have : 3 * (encSize h + encSize ct) ^ 0 = 3 := by simp
    omega) hxs (vp_const valTrue) hctx

private theorem list_eq_replicate_zero_iff (xs : List Nat) (n : Nat) (hlen : xs.length = n) :
    decide (xs = List.replicate n 0) = xs.all (fun x => decide (x = 0)) := by
  induction xs generalizing n with
  | nil => subst hlen; rfl
  | cons x xt ih =>
      cases n with
      | zero => simp at hlen
      | succ n =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.replicate_succ, List.all_cons, ← ih n hlen]
          by_cases hx : x = 0 <;> by_cases ht : xt = List.replicate n 0 <;> simp [hx, ht]

private theorem nat_lt_two_pow_iff_drop_nil (x : Nat) (wU : Val) :
    valNot (valDropBy wU (natToVal x)) = boolToVal (decide (x < 2 ^ valSpineLen wU)) := by
  have hnil := valDropBy_eq_nil_iff wU (natToVal x)
  have hsp : valSpineLen (natToVal x) = SanthanamMA1LowerBound.bitLen x := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]
  rw [hsp] at hnil
  have hiff : SanthanamMA1LowerBound.bitLen x ≤ valSpineLen wU ↔ x < 2 ^ valSpineLen wU :=
    ⟨fun h => Nat.lt_of_lt_of_le (SanthanamMA1LowerBound.lt_two_pow_bitLen x)
        (Nat.pow_le_pow_right (by decide) h),
     fun h => SanthanamMA1LowerBound.bitLen_le_of_lt_pow h⟩
  cases h : valDropBy wU (natToVal x) with
  | nil =>
      have hlt : x < 2 ^ valSpineLen wU := hiff.mp (hnil.mp h)
      simp [valNot, valTrue, hlt]
  | cons _ _ =>
      have hnot : ¬ x < 2 ^ valSpineLen wU := fun hlt => by
        have := hnil.mpr (hiff.mpr hlt); rw [this] at h; cases h
      simp [valNot, boolToVal, hnot]

/-- Canonical `Val` encoding of a decoded `ShamirQuery` together with its `qbfBytes` and `valShamirParams`. -/
def shamirDecodedToVal (Q : SanthanamMA1LowerBound.ShamirQuery) : Val :=
  let qbfBytes := SelfReduciblePSPACE.encodeQBF Q.qs Q.f
  let hdr := .cons (wordToVal qbfBytes)
    (.cons (wordToVal Q.qs) (.cons (formulaToVal Q.f) (valShamirParams (wordToVal Q.qs) (formulaToVal Q.f))))
  let fields := .cons (boolToVal Q.isPoly)
    (.cons (natToVal Q.stepIdx) (.cons (listToVal natToVal Q.xs)
      (.cons (natToVal Q.coeffIdx) (natToVal Q.bitIdx))))
  .cons hdr fields

/-- Decode a Shamir query word into `optToVal shamirDecodedToVal (decodeShamirQuery y)`. -/
def valDecodeShamirQuery (y : Val) : Val :=
  match valUnframeWord y with
  | .nil => .nil
  | .cons _ p0 =>
      let qbfBytes := valFst p0; let rest0 := valSnd p0
      match valDecodeQBF qbfBytes with
      | .nil => .nil
      | .cons _ qf =>
          let qs := valFst qf; let f := valSnd qf
          match rest0 with
          | .nil => .nil
          | .cons isPoly rest1 =>
              let params := valShamirParams qs f
              let ops := valFst params; let dU := valFst (valSnd params)
              let wLenU := valFst (valSnd (valSnd params))
              let stepW := valListLen ops; let coeffW := valListLen dU; let bitW := valListLen wLenU
              match valTakeNatFieldBy stepW rest1 with
              | .nil => .nil
              | .cons _ p2 =>
                  let stepIdx := valFst p2; let rest2 := valSnd p2
                  match valDecodeNatVecBy qs wLenU rest2 with
                  | .nil => .nil
                  | .cons _ p3 =>
                      let xs := valFst p3; let rest3 := valSnd p3
                      match valTakeNatFieldBy coeffW rest3 with
                      | .nil => .nil
                      | .cons _ p4 =>
                          let coeffIdx := valFst p4; let rest4 := valSnd p4
                          match valTakeNatFieldBy bitW rest4 with
                          | .nil => .nil
                          | .cons _ p5 =>
                              let bitIdx := valFst p5; let pad := valSnd p5
                              let padOk := valAll (fun a => valNot (valFst a)) pad .nil
                              let lenOk := valNatEq (.cons (valListLen xs) (valListLen qs))
                              let rangeOk := valAll (fun a => valNot (valDropBy (valSnd a) (valFst a))) xs wLenU
                              let restOk :=
                                match isPoly with
                                | .nil =>
                                    valAnd (.cons (valNot stepIdx)
                                      (valAnd (.cons (valAll (fun a => valNot (valFst a)) xs .nil)
                                        (valAnd (.cons (valNot coeffIdx) (valNot bitIdx))))))
                                | .cons _ _ =>
                                    valAnd (.cons (valNatLt (.cons stepIdx stepW))
                                      (valAnd (.cons (valNatLe (.cons coeffIdx coeffW))
                                        (valNatLt (.cons bitIdx bitW)))))
                              let ok := valAnd (.cons padOk (valAnd (.cons lenOk (valAnd (.cons rangeOk restOk)))))
                              match ok with
                              | .nil => .nil
                              | .cons _ _ =>
                                  .cons .nil (.cons (.cons qbfBytes (.cons qs (.cons f params)))
                                    (.cons isPoly (.cons stepIdx (.cons xs (.cons coeffIdx bitIdx)))))

/-- `valDecodeShamirQuery` agrees with `SanthanamMA1LowerBound.decodeShamirQuery`. -/
theorem valDecodeShamirQuery_word (y : Word) :
    valDecodeShamirQuery (wordToVal y) =
      optToVal shamirDecodedToVal (SanthanamMA1LowerBound.decodeShamirQuery y) := by
  have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
  have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
  dsimp only [valDecodeShamirQuery, SanthanamMA1LowerBound.decodeShamirQuery]
  rw [valUnframeWord_word]
  cases hu : SanthanamMA1LowerBound.unframeWord y with
  | none => rfl
  | some p0 =>
      rcases p0 with ⟨qbfBytes, rest0⟩
      simp only [optToVal, hF, hS]
      rw [valDecodeQBF_word]
      cases hq : SelfReduciblePSPACE.decodeQBF qbfBytes with
      | none => rfl
      | some qf =>
          rcases qf with ⟨qs, f⟩
          have hqbf_eq : qbfBytes = SelfReduciblePSPACE.encodeQBF qs f :=
            SelfReduciblePSPACE.decodeQBF_sound hq
          simp only [optToVal, hF, hS]
          cases rest0 with
          | nil => rfl
          | cons isPoly rest1 =>
              dsimp only [wordToVal]
              rw [valShamirParams_eq]
              simp only [hF, hS]
              rw [valListLen_list, valListLen_eq, valListLen_eq, valSpineLen_unaryVal, valSpineLen_unaryVal]
              have hsW : valSpineLen (natToVal (SanthanamMA1LowerBound.shamirOps qs).length) =
                  SanthanamMA1LowerBound.shamirStepBits qs := by
                rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
              have hcW : valSpineLen (natToVal (max 2 f.mass)) =
                  SanthanamMA1LowerBound.shamirCoeffBits f := by
                rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
              have hbW : valSpineLen (natToVal (SanthanamMA1LowerBound.shamirWordBits f)) =
                  SanthanamMA1LowerBound.shamirBitIdxBits f := by
                rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
              rw [valTakeNatFieldBy_word, hsW]
              cases hs : SanthanamMA1LowerBound.takeNatField (SanthanamMA1LowerBound.shamirStepBits qs) rest1 with
              | none => rfl
              | some p2 =>
                  rcases p2 with ⟨stepIdx, rest2⟩
                  simp only [optToVal, hF, hS]
                  rw [valDecodeNatVecBy_word, valSpineLen_wordToVal, valSpineLen_unaryVal]
                  cases hv : SanthanamMA1LowerBound.decodeNatVec qs.length
                      (SanthanamMA1LowerBound.shamirWordBits f) rest2 with
                  | none => rfl
                  | some p3 =>
                      rcases p3 with ⟨xs, rest3⟩
                      have hxs_len : xs.length = qs.length :=
                        (SanthanamMA1LowerBound.decodeNatVec_sound qs.length _ rest2 xs rest3 hv).2.1
                      simp only [optToVal, hF, hS]
                      rw [valTakeNatFieldBy_word, hcW]
                      cases hc : SanthanamMA1LowerBound.takeNatField
                          (SanthanamMA1LowerBound.shamirCoeffBits f) rest3 with
                      | none => rfl
                      | some p4 =>
                          rcases p4 with ⟨coeffIdx, rest4⟩
                          simp only [optToVal, hF, hS]
                          rw [valTakeNatFieldBy_word, hbW]
                          cases hb : SanthanamMA1LowerBound.takeNatField
                              (SanthanamMA1LowerBound.shamirBitIdxBits f) rest4 with
                          | none => rfl
                          | some p5 =>
                              rcases p5 with ⟨bitIdx, pad⟩
                              simp only [optToVal, hF, hS]
                              have hpad : valAll (fun a => valNot (valFst a)) (wordToVal pad) .nil =
                                  boolToVal (pad.all (· == false)) := by
                                rw [wordToVal_eq_listToVal]
                                exact valAll_list boolToVal _ (· == false) .nil
                                  (fun b => by cases b <;> rfl) pad
                              have hlen : valNatEq (.cons (valListLen (listToVal natToVal xs))
                                  (valListLen (wordToVal qs))) = boolToVal (decide (xs.length = qs.length)) := by
                                rw [valListLen_list, valListLen_word, valNatEq_nat]
                              have hrange : valAll (fun a => valNot (valDropBy (valSnd a) (valFst a)))
                                  (listToVal natToVal xs) (unaryVal (SanthanamMA1LowerBound.shamirWordBits f)) =
                                  boolToVal (xs.all fun x =>
                                    decide (x < 2 ^ SanthanamMA1LowerBound.shamirWordBits f)) :=
                                valAll_list natToVal _ _ _ (fun x => by
                                  dsimp only [valFst, valSnd]
                                  rw [nat_lt_two_pow_iff_drop_nil, valSpineLen_unaryVal]) xs
                              have hnot_nat : ∀ k : Nat, valNot (natToVal k) = boolToVal (decide (k = 0)) := fun k => by
                                cases k with
                                | zero => simp [natToVal_zero, valNot, valTrue, boolToVal]
                                | succ k =>
                                    rw [natToVal, natBits_pos (Nat.succ_pos k)]
                                    simp [wordToVal, valNot, boolToVal]
                              have hrest : (match boolToVal isPoly with
                                | .nil => valAnd (.cons (valNot (natToVal stepIdx))
                                    (valAnd (.cons (valAll (fun a => valNot (valFst a)) (listToVal natToVal xs) .nil)
                                      (valAnd (.cons (valNot (natToVal coeffIdx)) (valNot (natToVal bitIdx)))))))
                                | .cons _ _ => valAnd (.cons (valNatLt (.cons (natToVal stepIdx)
                                    (natToVal (SanthanamMA1LowerBound.shamirOps qs).length)))
                                    (valAnd (.cons (valNatLe (.cons (natToVal coeffIdx) (natToVal (max 2 f.mass))))
                                      (valNatLt (.cons (natToVal bitIdx)
                                        (natToVal (SanthanamMA1LowerBound.shamirWordBits f)))))))) =
                                boolToVal (if isPoly then
                                  decide (stepIdx < (SanthanamMA1LowerBound.shamirOps qs).length) &&
                                    decide (coeffIdx ≤ max 2 f.mass) &&
                                    decide (bitIdx < SanthanamMA1LowerBound.shamirWordBits f)
                                  else decide (stepIdx = 0) && decide (xs = List.replicate qs.length 0) &&
                                    decide (coeffIdx = 0) && decide (bitIdx = 0)) := by
                                cases isPoly with
                                | false =>
                                    change valAnd (.cons (valNot (natToVal stepIdx))
                                      (valAnd (.cons (valAll (fun a => valNot (valFst a)) (listToVal natToVal xs) .nil)
                                        (valAnd (.cons (valNot (natToVal coeffIdx)) (valNot (natToVal bitIdx))))))) = _
                                    rw [hnot_nat, hnot_nat, hnot_nat,
                                      valAll_list natToVal _ (fun x => decide (x = 0)) .nil
                                        (fun x => hnot_nat x) xs,
                                      ← list_eq_replicate_zero_iff xs qs.length hxs_len,
                                      valAnd_bool, valAnd_bool, valAnd_bool]
                                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_assoc]
                                | true =>
                                    change valAnd (.cons (valNatLt (.cons (natToVal stepIdx)
                                      (natToVal (SanthanamMA1LowerBound.shamirOps qs).length)))
                                      (valAnd (.cons (valNatLe (.cons (natToVal coeffIdx) (natToVal (max 2 f.mass))))
                                        (valNatLt (.cons (natToVal bitIdx)
                                          (natToVal (SanthanamMA1LowerBound.shamirWordBits f))))))) = _
                                    rw [valNatLt_nat, valNatLe_nat, valNatLt_nat, valAnd_bool, valAnd_bool]
                                    simp only [↓reduceIte, Bool.and_assoc]
                              rw [hpad, hlen, hrange, hrest, valAnd_bool, valAnd_bool, valAnd_bool]
                              have hbool_eq : (pad.all (· == false) && (decide (xs.length = qs.length) &&
                                  ((xs.all fun x => decide (x < 2 ^ SanthanamMA1LowerBound.shamirWordBits f)) &&
                                    if isPoly then
                                      decide (stepIdx < (SanthanamMA1LowerBound.shamirOps qs).length) &&
                                      decide (coeffIdx ≤ max 2 f.mass) &&
                                      decide (bitIdx < SanthanamMA1LowerBound.shamirWordBits f)
                                    else
                                      decide (stepIdx = 0) && decide (xs = List.replicate qs.length 0) &&
                                      decide (coeffIdx = 0) && decide (bitIdx = 0)))) =
                                  (pad.all (· == false) &&
                                    (SanthanamMA1LowerBound.ShamirQuery.mk
                                      qs f isPoly stepIdx xs coeffIdx bitIdx).validBool) := by
                                dsimp only [SanthanamMA1LowerBound.ShamirQuery.validBool]
                                simp only [Bool.and_assoc]
                              rw [hbool_eq]
                              cases hok : pad.all (· == false) &&
                                  (SanthanamMA1LowerBound.ShamirQuery.mk
                                    qs f isPoly stepIdx xs coeffIdx bitIdx).validBool with
                              | false => rfl
                              | true =>
                                  simp only [↓reduceIte, boolToVal, optToVal, shamirDecodedToVal, hqbf_eq,
                                    valShamirParams_eq]

/-- `valDecodeShamirQuery` is `ValPolyComp`. -/
theorem vp_valDecodeShamirQuery : ValPolyComp valDecodeShamirQuery := by
  have hfin : ValPolyComp (fun a =>
      let p5 := valFst a; let r4 := valSnd a
      let p4 := valFst r4; let r3 := valSnd r4
      let p3 := valFst r3; let r2 := valSnd r3
      let p2 := valFst r2; let r1 := valSnd r2
      let params := valFst r1; let r0 := valSnd r1
      let isPoly := valFst r0; let rA := valSnd r0
      let qf := valFst rA; let p0 := valSnd rA
      let ops := valFst params; let dU := valFst (valSnd params); let wLenU := valFst (valSnd (valSnd params))
      let stepW := valListLen ops; let coeffW := valListLen dU; let bitW := valListLen wLenU
      let stepIdx := valFst p2; let xs := valFst p3; let coeffIdx := valFst p4
      let bitIdx := valFst p5; let pad := valSnd p5
      let qs := valFst qf; let f := valSnd qf; let qbfBytes := valFst p0
      let padOk := valAll (fun z => valNot (valFst z)) pad .nil
      let lenOk := valNatEq (.cons (valListLen xs) (valListLen qs))
      let rangeOk := valAll (fun z => valNot (valDropBy (valSnd z) (valFst z))) xs wLenU
      let restOk := match isPoly with
        | .nil => valAnd (.cons (valNot stepIdx)
            (valAnd (.cons (valAll (fun z => valNot (valFst z)) xs .nil)
              (valAnd (.cons (valNot coeffIdx) (valNot bitIdx))))))
        | .cons _ _ => valAnd (.cons (valNatLt (.cons stepIdx stepW))
            (valAnd (.cons (valNatLe (.cons coeffIdx coeffW)) (valNatLt (.cons bitIdx bitW)))))
      match valAnd (.cons padOk (valAnd (.cons lenOk (valAnd (.cons rangeOk restOk))))) with
      | .nil => .nil
      | .cons _ _ =>
          .cons .nil (.cons (.cons qbfBytes (.cons qs (.cons f params)))
            (.cons isPoly (.cons stepIdx (.cons xs (.cons coeffIdx bitIdx)))))) := by
    let gP5 : Val → Val := fun a => valFst a
    let gP4 : Val → Val := fun a => valFst (valSnd a)
    let gP3 : Val → Val := fun a => valFst (valSnd (valSnd a))
    let gP2 : Val → Val := fun a => valFst (valSnd (valSnd (valSnd a)))
    let gPar : Val → Val := fun a => valFst (valSnd (valSnd (valSnd (valSnd a))))
    let gIsP : Val → Val := fun a => valFst (valSnd (valSnd (valSnd (valSnd (valSnd a)))))
    let gQF : Val → Val := fun a => valFst (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd a))))))
    let gP0 : Val → Val := fun a => valSnd (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd a))))))
    have hp5 : ValPolyComp gP5 := vp_fst
    have hp4 : ValPolyComp gP4 := vp_p2
    have hp3 : ValPolyComp gP3 := vp_p3
    have hp2 : ValPolyComp gP2 := vp_p4
    have hpar : ValPolyComp gPar := vp_fstOf vp_t4
    have hisp : ValPolyComp gIsP := vp_fstOf (vp_sndOf vp_t4)
    have hqf : ValPolyComp gQF := vp_fstOf (vp_sndOf (vp_sndOf vp_t4))
    have hp0 : ValPolyComp gP0 := vp_sndOf (vp_sndOf (vp_sndOf vp_t4))
    have hstepW : ValPolyComp (fun a => valListLen (valFst (gPar a))) := vp_comp vp_valListLen (vp_fstOf hpar)
    have hcoeffW : ValPolyComp (fun a => valListLen (valFst (valSnd (gPar a)))) :=
      vp_comp vp_valListLen (vp_fstOf (vp_sndOf hpar))
    have hwLenU : ValPolyComp (fun a => valFst (valSnd (valSnd (gPar a)))) :=
      vp_fstOf (vp_sndOf (vp_sndOf hpar))
    have hbitW : ValPolyComp (fun a => valListLen (valFst (valSnd (valSnd (gPar a))))) :=
      vp_comp vp_valListLen hwLenU
    have hpadOk : ValPolyComp (fun a => valAll (fun z => valNot (valFst z)) (valSnd (gP5 a)) .nil) :=
      vp_valAll (vp_comp vp_valNot vp_fst) (vp_sndOf hp5) (vp_const .nil)
    have hlenOk : ValPolyComp (fun a => valNatEq (.cons (valListLen (valFst (gP3 a))) (valListLen (valFst (gQF a))))) :=
      vp_map2 vp_valNatEq (vp_comp vp_valListLen (vp_fstOf hp3)) (vp_comp vp_valListLen (vp_fstOf hqf))
    have hrangeOk : ValPolyComp (fun a =>
        valAll (fun z => valNot (valDropBy (valSnd z) (valFst z)))
          (valFst (gP3 a)) (valFst (valSnd (valSnd (gPar a))))) :=
      vp_valAll (vp_comp vp_valNot (vp_map2 vp_valDropBy vp_snd vp_fst)) (vp_fstOf hp3) hwLenU
    have hrestOk : ValPolyComp (fun a => match gIsP a with
        | .nil => valAnd (.cons (valNot (valFst (gP2 a)))
            (valAnd (.cons (valAll (fun z => valNot (valFst z)) (valFst (gP3 a)) .nil)
              (valAnd (.cons (valNot (valFst (gP4 a))) (valNot (valFst (gP5 a))))))))
        | .cons _ _ => valAnd (.cons (valNatLt (.cons (valFst (gP2 a)) (valListLen (valFst (gPar a)))))
            (valAnd (.cons (valNatLe (.cons (valFst (gP4 a)) (valListLen (valFst (valSnd (gPar a))))))
              (valNatLt (.cons (valFst (gP5 a)) (valListLen (valFst (valSnd (valSnd (gPar a))))))))))) :=
      vp_ite hisp
        (vp_map2 vp_valAnd (vp_map2 vp_valNatLt (vp_fstOf hp2) hstepW)
          (vp_map2 vp_valAnd (vp_map2 vp_valNatLe (vp_fstOf hp4) hcoeffW) (vp_map2 vp_valNatLt (vp_fstOf hp5) hbitW)))
        (vp_map2 vp_valAnd (vp_comp vp_valNot (vp_fstOf hp2))
          (vp_map2 vp_valAnd (vp_valAll (vp_comp vp_valNot vp_fst) (vp_fstOf hp3) (vp_const .nil))
            (vp_map2 vp_valAnd (vp_comp vp_valNot (vp_fstOf hp4)) (vp_comp vp_valNot (vp_fstOf hp5)))))
    exact vp_ite (vp_map2 vp_valAnd hpadOk (vp_map2 vp_valAnd hlenOk (vp_map2 vp_valAnd hrangeOk hrestOk)))
      (vp_pair (vp_const .nil)
        (vp_pair (vp_pair (vp_fstOf hp0) (vp_pair (vp_fstOf hqf) (vp_pair (vp_sndOf hqf) hpar)))
          (vp_pair hisp (vp_pair (vp_fstOf hp2) (vp_pair (vp_fstOf hp3) (vp_pair (vp_fstOf hp4) (vp_fstOf hp5)))))))
      (vp_const .nil)
  have hcomp :=
    vp_opt_bind vp_valUnframeWord
      (vp_opt_bind (vp_comp vp_valDecodeQBF (vp_fstOf vp_fst))
        (valPolyComp_match (vp_sndOf vp_p2) (vp_const .nil)
          (vp_let (vp_map2 vp_valShamirParams (vp_fstOf vp_p3) (vp_sndOf vp_p3))
            (vp_opt_bind (vp_map2 vp_valTakeNatFieldBy (vp_comp vp_valListLen (vp_fstOf vp_fst)) vp_p3)
              (vp_opt_bind (vp_map3 vp_valDecodeNatVecBy (vp_fstOf (vp_fstOf vp_t4))
                (vp_fstOf (vp_sndOf (vp_sndOf vp_p2))) (vp_sndOf vp_fst))
                (vp_opt_bind (vp_map2 vp_valTakeNatFieldBy
                  (vp_comp vp_valListLen (vp_fstOf (vp_sndOf vp_p3))) (vp_sndOf vp_fst))
                  (vp_opt_bind (vp_map2 vp_valTakeNatFieldBy
                    (vp_comp vp_valListLen (vp_fstOf (vp_sndOf (vp_sndOf vp_p4)))) (vp_sndOf vp_fst))
                    (vp_comp hfin
                      (vp_pair vp_fst (vp_pair vp_p2 (vp_pair vp_p3 (vp_pair vp_p4
                        (vp_pair (vp_fstOf vp_t4) (vp_pair (vp_fstOf (vp_sndOf vp_t4))
                          (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t4))))
                            (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t4))))))))))))))))))))
  exact valPolyComp_congr (fun a => by
    have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    dsimp only [valDecodeShamirQuery]
    cases valUnframeWord a with
    | nil => rfl
    | cons _ p0 =>
        simp only [hf, hs]
        cases valDecodeQBF (valFst p0) with
        | nil => rfl
        | cons _ qf =>
            simp only [hf, hs]
            cases valSnd p0 with
            | nil => rfl
            | cons isPoly rest1 =>
                simp only [hf, hs]
                cases valTakeNatFieldBy (valListLen (valFst (valShamirParams (valFst qf) (valSnd qf)))) rest1 with
                | nil => rfl
                | cons _ p2 =>
                    simp only [hf, hs]
                    cases valDecodeNatVecBy (valFst qf)
                        (valFst (valSnd (valSnd (valShamirParams (valFst qf) (valSnd qf))))) (valSnd p2) with
                    | nil => rfl
                    | cons _ p3 =>
                        simp only [hf, hs]
                        cases valTakeNatFieldBy (valListLen (valFst (valSnd (valShamirParams (valFst qf) (valSnd qf)))))
                            (valSnd p3) with
                        | nil => rfl
                        | cons _ p4 =>
                            simp only [hf, hs]
                            cases valTakeNatFieldBy
                                (valListLen (valFst (valSnd (valSnd (valShamirParams (valFst qf) (valSnd qf))))))
                                (valSnd p4) with
                            | nil => rfl
                            | cons _ p5 => simp only [hf, hs]) hcomp

/-- Encode a polynomial-bit Shamir query (`isPoly = true`) from precomputed header parameters
`env = (frameQbf, (padLenU, (stepW, (wLenU, (coeffW, bitW)))))` and `(stepIdx, (xs, (coeffIdx, bitIdx)))`. -/
def valEncodeShamirPolyQuery (env qf : Val) : Val :=
  let frameQbf := valFst env; let r1 := valSnd env
  let padLenU := valFst r1; let r2 := valSnd r1
  let stepW := valFst r2; let r3 := valSnd r2
  let wLenU := valFst r3; let r4 := valSnd r3
  let coeffW := valFst r4; let bitW := valSnd r4
  let stepIdx := valFst qf; let q1 := valSnd qf
  let xs := valFst q1; let q2 := valSnd q1
  let coeffIdx := valFst q2; let bitIdx := valSnd q2
  let hdr := valAppend frameQbf
    (.cons valTrue (valAppend (valNatToWordBy stepW stepIdx)
      (valAppend (valEncodeNatVecBy wLenU xs)
        (valAppend (valNatToWordBy coeffW coeffIdx) (valNatToWordBy bitW bitIdx)))))
  valAppend hdr (valReplicateBy (valDropBy hdr padLenU) .nil)

/-- `valEncodeShamirPolyQuery` matches `SanthanamMA1LowerBound.encodeShamirQuery` for `isPoly = true`. -/
theorem valEncodeShamirPolyQuery_word (padLen : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (stepIdx : Nat) (xs : List Nat) (coeffIdx bitIdx : Nat) (padLenU : Val) (hpadU : valSpineLen padLenU = padLen) :
    valEncodeShamirPolyQuery
        (.cons (wordToVal (SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f)))
          (.cons padLenU
            (.cons (natToVal (SanthanamMA1LowerBound.shamirOps qs).length)
              (.cons (unaryVal (SanthanamMA1LowerBound.shamirWordBits f))
                (.cons (natToVal (max 2 f.mass))
                  (natToVal (SanthanamMA1LowerBound.shamirWordBits f)))))))
        (.cons (natToVal stepIdx) (.cons (listToVal natToVal xs) (.cons (natToVal coeffIdx) (natToVal bitIdx)))) =
      wordToVal (SanthanamMA1LowerBound.encodeShamirQuery padLen qs f true stepIdx xs coeffIdx bitIdx) := by
  have hsW : valSpineLen (natToVal (SanthanamMA1LowerBound.shamirOps qs).length) =
      SanthanamMA1LowerBound.shamirStepBits qs := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
  have hcW : valSpineLen (natToVal (max 2 f.mass)) = SanthanamMA1LowerBound.shamirCoeffBits f := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
  have hbW : valSpineLen (natToVal (SanthanamMA1LowerBound.shamirWordBits f)) =
      SanthanamMA1LowerBound.shamirBitIdxBits f := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
  have hsp_drop : ∀ u v : Val, valSpineLen (valDropBy u v) = valSpineLen v - valSpineLen u := by
    intro u; induction u with
    | nil => intro v; simp [valDropBy, valFoldAux, valSpineLen]
    | cons _ t _ iht =>
        intro v; cases v with
        | nil =>
            change valSpineLen (valDropBy t .nil) = 0 - (1 + valSpineLen t)
            rw [iht .nil]; simp [valSpineLen]
        | cons _ vt =>
            change valSpineLen (valDropBy t vt) = (1 + valSpineLen vt) - (1 + valSpineLen t)
            rw [iht vt]; omega
  dsimp only [valEncodeShamirPolyQuery, valFst, valSnd, SanthanamMA1LowerBound.encodeShamirQuery,
    SanthanamMA1LowerBound.encodeShamirHdr]
  rw [valNatToWordBy_nat, hsW, valEncodeNatVecBy_list, valSpineLen_unaryVal,
    valNatToWordBy_nat, hcW, valNatToWordBy_nat, hbW,
    valAppend_word, valAppend_word, valAppend_word]
  have hcons : Val.cons valTrue
      (wordToVal (SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirStepBits qs) stepIdx ++
        (SanthanamMA1LowerBound.encodeNatVec (SanthanamMA1LowerBound.shamirWordBits f) xs ++
          (SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirCoeffBits f) coeffIdx ++
            SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirBitIdxBits f) bitIdx)))) =
      wordToVal (true :: (SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirStepBits qs) stepIdx ++
        (SanthanamMA1LowerBound.encodeNatVec (SanthanamMA1LowerBound.shamirWordBits f) xs ++
          (SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirCoeffBits f) coeffIdx ++
            SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirBitIdxBits f) bitIdx)))) := rfl
  rw [hcons, valAppend_word]
  set hdrW := SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f) ++
    true :: (SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirStepBits qs) stepIdx ++
      (SanthanamMA1LowerBound.encodeNatVec (SanthanamMA1LowerBound.shamirWordBits f) xs ++
        (SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirCoeffBits f) coeffIdx ++
          SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirBitIdxBits f) bitIdx)))
  have hhdr_eq : hdrW =
      SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f) ++ [true] ++
        SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirStepBits qs) stepIdx ++
        SanthanamMA1LowerBound.encodeNatVec (SanthanamMA1LowerBound.shamirWordBits f) xs ++
        SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirCoeffBits f) coeffIdx ++
        SanthanamMA1LowerBound.natToWord (SanthanamMA1LowerBound.shamirBitIdxBits f) bitIdx := by
    simp only [hdrW, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  rw [show valReplicateBy (valDropBy (wordToVal hdrW) padLenU) .nil =
      wordToVal (List.replicate (padLen - hdrW.length) false) from by
    have := valReplicateBy_bool (valDropBy (wordToVal hdrW) padLenU) false
    rw [hsp_drop, hpadU, valSpineLen_wordToVal] at this
    exact this, valAppend_word, hhdr_eq]

/-- `valEncodeShamirPolyQuery` is `ValPolyComp` on pairs `.cons env qf`. -/
theorem vp_valEncodeShamirPolyQuery :
    ValPolyComp (fun a => valEncodeShamirPolyQuery (valFst a) (valSnd a)) :=
  vp_let
    (vp_map2 vp_valAppend (vp_fstOf vp_fst)
      (vp_pair (vp_const valTrue)
        (vp_map2 vp_valAppend
          (vp_map2 vp_valNatToWordBy (vp_fstOf (vp_sndOf (vp_sndOf vp_fst))) (vp_fstOf vp_snd))
          (vp_map2 vp_valAppend
            (vp_map2 vp_valEncodeNatVecBy
              (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_fst)))) (vp_fstOf (vp_sndOf vp_snd)))
            (vp_map2 vp_valAppend
              (vp_map2 vp_valNatToWordBy
                (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_fst))))) (vp_fstOf (vp_sndOf (vp_sndOf vp_snd))))
              (vp_map2 vp_valNatToWordBy
                (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_fst)))))
                (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))))))))
    (vp_map2 vp_valAppend vp_fst
      (vp_map2 vp_valReplicateBy
        (vp_map2 vp_valDropBy vp_fst (vp_fstOf (vp_sndOf (vp_fstOf vp_snd)))) (vp_const .nil)))

/-- Single-round Shamir identity equation check in `Val`. -/
def valShamirOpStepOk (m op xs claim p : Val) : Val :=
  let p0 := valEvalGFPolyM m p .nil
  let p1 := valEvalGFPolyM m p (natToVal 1)
  match valFst op with
  | .nil =>
      let xv := valF2Mod (.cons (valListGetDN xs (valSnd op) .nil) m)
      let lhs := valNatXor (.cons (valGFMulM m (valNatXor (.cons (natToVal 1) xv)) p0) (valGFMulM m xv p1))
      valNatEq (.cons lhs claim)
  | .cons _ _ =>
      match valFst (valSnd op) with
      | .nil => valNatEq (.cons (valGFMulM m p0 p1) claim)
      | .cons _ _ =>
          let lhs := valNatXor (.cons (natToVal 1)
            (valGFMulM m (valNatXor (.cons (natToVal 1) p0)) (valNatXor (.cons (natToVal 1) p1))))
          valNatEq (.cons lhs claim)

/-- `valShamirOpStepOk` agrees with `SanthanamMA1LowerBound.shamirOpStepOk`. -/
theorem valShamirOpStepOk_eq (e : Nat) (op : SanthanamMA1LowerBound.ShamirOp)
    (xs : List Nat) (claim : Nat) (p : List Nat) :
    valShamirOpStepOk (natToVal (SanthanamMA1LowerBound.serretPoly e)) (shamirOpToVal op)
        (listToVal natToVal xs) (natToVal claim) (listToVal natToVal p) =
      boolToVal (SanthanamMA1LowerBound.shamirOpStepOk e op xs claim p) := by
  dsimp only [valShamirOpStepOk, SanthanamMA1LowerBound.shamirOpStepOk]
  rw [← natToVal_zero, valEvalGFPolyM_nat, valEvalGFPolyM_nat]
  cases op with
  | lin v =>
      dsimp only [shamirOpToVal, valFst, valSnd]
      rw [valListGetDN_list natToVal xs v 0, valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e),
        valNatXor_nat, valGFMulM_nat, valGFMulM_nat, valNatXor_nat, valNatEq_nat]; rfl
  | quant isEx v =>
      cases isEx
      · change valNatEq (.cons (valGFMulM _ _ _) _) = _
        rw [valGFMulM_nat, valNatEq_nat]
      · change valNatEq (.cons (valNatXor (.cons (natToVal 1) (valGFMulM _ (valNatXor _) (valNatXor _)))) _) = _
        rw [valNatXor_nat, valNatXor_nat, valGFMulM_nat, valNatXor_nat, valNatEq_nat]

/-- `valShamirOpStepOk` is `ValPolyComp`. -/
theorem vp_valShamirOpStepOk :
    ValPolyComp (fun a => valShamirOpStepOk (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
      (valFst (valSnd (valSnd (valSnd a)))) (valSnd (valSnd (valSnd (valSnd a))))) :=
  vp_let (vp_map3 vp_valEvalGFPolyM vp_fst vp_t4 (vp_const .nil))
    (vp_let (vp_map3 vp_valEvalGFPolyM vp_p2 (vp_sndOf vp_t4) (vp_const (natToVal 1)))
      (vp_ite (vp_fstOf (vp_fstOf (vp_sndOf vp_t2)))
        (vp_ite (vp_fstOf (vp_sndOf (vp_fstOf (vp_sndOf vp_t2))))
          (vp_map2 vp_valNatEq
            (vp_map2 vp_valNatXor (vp_const (natToVal 1))
              (vp_map3 vp_valGFMulM vp_p3
                (vp_map2 vp_valNatXor (vp_const (natToVal 1)) vp_p2)
                (vp_map2 vp_valNatXor (vp_const (natToVal 1)) vp_fst)))
            (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t2)))))
          (vp_map2 vp_valNatEq (vp_map3 vp_valGFMulM vp_p3 vp_p2 vp_fst)
            (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t2))))))
        (vp_let (vp_map2 vp_valF2Mod
            (vp_map3 vp_valListGetDN (vp_fstOf (vp_sndOf (vp_sndOf vp_t2)))
              (vp_sndOf (vp_fstOf (vp_sndOf vp_t2))) (vp_const .nil)) vp_p3)
          (vp_map2 vp_valNatEq
            (vp_map2 vp_valNatXor
              (vp_map3 vp_valGFMulM vp_p4 (vp_map2 vp_valNatXor (vp_const (natToVal 1)) vp_fst) vp_p3)
              (vp_map3 vp_valGFMulM vp_p4 vp_fst vp_p2))
            (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t3))))))))

end ShamirCheckComp

end PNP.UniformEPrMANearMaxCheck
