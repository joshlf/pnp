/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKM09AdviceAndSparseOracleProofCore
import PNP.Book74TallyNPvsEAndSharpnessTheorem
import PNP.BFL01AdviceFreeCDAndSymmetryCore
/-!
# Optimal Advice Proof Systems, Repaired `Thm 10` (`[BKM09-E3]`), and `NIC` Characterization (`BKM09` Core 2)
Formalizes Sections 5–7 of Beyersdorff, Köbler, & Müller, *"Proof Systems that Take Advice"*, *Inf. Comput.*
**209**(3):320–336, 2011 (`doi:10.1016/j.ic.2010.11.006`; *TAMC/LATA '09* `doi:10.1007/978-3-642-00982-2_14`;
*CSR/SAT '09* `doi:10.1007/978-3-642-02777-2_8`; *ECCC* `TR09-092`):
1. Bijective `Word ≃ Nat` codec, 4-way `sqPair4` tupling, `runTransU4`, `Thm 17`, & `ClockedVerifierFor` bridge.
2. Optimal `PS/1` (`Thm 8`), optimal sparse-`NP` oracle PS (`Cor 9`), and `p`-optimal `p-PS/poly` (`Thm 9`).
3. Repaired `Thm 10` (`[BKM09-E3]`): `Book74` `NE = coNE ↔ Tally ∩ coNP ⊆ NP`, `kpTallySoundLang`, & KP89 optimal PS.
4. `NIC` (`Defs 11–12`), `[BKM09-E4b]` threshold `N₀(c, d)`, separations `Thms 15–16`, and `Thms 18–19`.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PNP.BKM09OptimalAdviceAndNICCharTheorem
open PNP.BKM09AdviceAndSparseOracleProofCore hiding Word
open PNP.OptimalProofSystems PNP.HeytingFPBinaryBridge PNP.BogdanovTrevisanAMDerandCore
open PNP.SecondOrderBoundedArith PNP.SecondOrderPHHierarchy PNP.ClockedAlternationCookLevin
open PNP.ProofSystemsWithAdvice hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.FK96InstanceAndKolmogorovModelCore hiding Word
/-- Binary word type (`List Bool`), shared across `BinaryMachine` and `CorePolyTimeFn`. -/
abbrev Word := List Bool
/-! ## Section 1: Bijective Codec, 4-Way Pairing, Universal Slice Runner, and Bridges -/
/-- Bijective encoding `Word → Nat` given by `wordToNat (w ++ [true]) - 1`. -/
def wordToBijNat (w : Word) : Nat := wordToNat (w ++ [true]) - 1
/-- Inverse bijection `Nat → Word` via `decodeIdxWord (1^{n + 1})`. -/
def bijNatToWord (n : Nat) : Word := decodeIdxWord (List.replicate (n + 1) true)
private theorem one_le_wordToNat_append_true : ∀ w : Word, 1 ≤ wordToNat (w ++ [true])
  | [] => by decide | b :: tl => by have := one_le_wordToNat_append_true tl; cases b <;> simp [wordToNat]; omega
/-- `bijNatToWord` is a left inverse to `wordToBijNat`. -/
@[simp] theorem bijNatToWord_wordToBijNat (w : Word) : bijNatToWord (wordToBijNat w) = w := by
  have h1 := one_le_wordToNat_append_true w; have hbin : natToBinMin (wordToBijNat w + 1) = w ++ [true] := by
    rw [show wordToBijNat w + 1 = wordToNat (w ++ [true]) by dsimp only [wordToBijNat]; omega]
    exact ((stripTrailingFalse_eq_natToBinMin_iff _ _).mpr rfl).symm.trans
      (by simp [stripTrailingFalse, dropLeadingFalse])
  simp [bijNatToWord, decodeIdxWord, hbin]
private theorem decodeIdxWord_cons_rep (k : Nat) :
    decodeIdxWord (true :: List.replicate k true) = bijNatToWord k := by simp [bijNatToWord, List.replicate_succ]
private theorem of_ite_classicalDecide {P : Prop} (h : (if classicalDecide P then [true] else []) = [true]) : P := by
  by_cases hp : P
  · exact hp
  · simp [hp] at h
/-- Exponential upper bound `wordToBijNat w < 2 ^ (|w| + 1)`. -/
theorem wordToBijNat_lt_two_pow (w : Word) : wordToBijNat w < 2 ^ (w.length + 1) := by
  have h := wordToNat_lt_two_pow (w ++ [true]); simp at h; dsimp only [wordToBijNat]; omega
/-- Linear upper bound `kLogBound c n ≤ 3 * c * (n + 1) ^ 1`. -/
theorem kLogBound_le_lin (c n : Nat) : kLogBound c n ≤ 3 * c * (n + 1) ^ 1 := by
  dsimp only [kLogBound]; have := log2_le_self (n + 2); rw [Nat.pow_one]
  have := Nat.mul_le_mul_left c (show Nat.log2 (n + 2) + 1 ≤ 3 * (n + 1) by omega); linarith
/-- Polynomial upper bound `2 ^ (kLogBound k n + 1) ≤ 2 * 4 ^ k * (n + 1) ^ k`. -/
theorem two_pow_kLogBound_succ_le (k n : Nat) : 2 ^ (kLogBound k n + 1) ≤ 2 * 4 ^ k * (n + 1) ^ k := by
  dsimp only [kLogBound]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_comm k _, Nat.pow_mul]
  have h1 : 2 ^ (Nat.log2 (n + 2) + 1) ≤ 4 * (n + 1) := by
    have := two_pow_log2_le (m := n + 2) (by omega); rw [Nat.pow_succ]; omega
  have hpow := Nat.pow_le_pow_left h1 k; rw [Nat.mul_pow] at hpow; nlinarith
/-- Logarithmic composition bound `Nat.log2 (C * (n + 1) ^ D + 2) + 1 ≤ (log2(C + 2) + D + 4) * (log2(n + 2) + 1)`. -/
theorem log2_poly_plus_two_le (C D n : Nat) :
    Nat.log2 (C * (n + 1) ^ D + 2) + 1 ≤ (Nat.log2 (C + 2) + D + 4) * (Nat.log2 (n + 2) + 1) := by
  have h1 : C * (n + 1) ^ D + 2 ≤ (C + 2) * (n + 1) ^ D := by
    have := Nat.one_le_pow D (n + 1) (Nat.succ_pos _); rw [Nat.add_mul]; nlinarith
  have hB : (n + 1) ^ D ≤ 2 ^ (D * (Nat.log2 (n + 2) + 1)) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (lt_two_pow_log2_succ (n + 2)))) D
  have hlt : (C + 2) * (n + 1) ^ D < 2 ^ ((Nat.log2 (C + 2) + 1) + D * (Nat.log2 (n + 2) + 1)) := by
    rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hB)
      ((Nat.mul_lt_mul_right (Nat.pow_pos (by omega))).mpr (lt_two_pow_log2_succ (C + 2)))
  have hexp : Nat.log2 ((C + 2) * (n + 1) ^ D) < (Nat.log2 (C + 2) + 1) + D * (Nat.log2 (n + 2) + 1) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt
      (two_pow_log2_le (by have := Nat.one_le_pow D (n + 1) (Nat.succ_pos _); nlinarith)) hlt)
  have := log2_mono h1; have := Nat.succ_pos (Nat.log2 (n + 2)); nlinarith
/-- Logarithmic upper bound `(natToBinMin m).length ≤ kLogBound c n` from `m ≤ C * (n + 1) ^ D`. -/
theorem natToBinMin_len_le_kLogBound {m C D n : Nat} (hm : m ≤ C * (n + 1) ^ D) :
    (natToBinMin m).length ≤ kLogBound (Nat.log2 (C + 2) + D + 4) n :=
  Nat.le_trans (natToBinMin_length_le_log2 m) (Nat.le_trans (Nat.add_le_add_right
    (log2_mono (by omega : m + 1 ≤ C * (n + 1) ^ D + 2)) 1) (log2_poly_plus_two_le C D n))
private theorem poly_plus_two_pow {x c d k n : Nat} (hx : x ≤ c * (n + 1) ^ d) :
    (x + 2) ^ k ≤ (c + 3) ^ k * (n + 1) ^ ((d + 1) * k) := by
  have hx' := poly_dom hx (Nat.le_refl _) (by omega : d ≤ d + 1); have := Nat.one_le_pow (d + 1) (n + 1) (by omega)
  have hp := Nat.pow_le_pow_left (show x + 2 ≤ (c + 3) * (n + 1) ^ (d + 1) by rw [Nat.add_mul]; nlinarith) k
  rwa [Nat.mul_pow, ← Nat.pow_mul] at hp
/-- Length-injective 4-way pairing on `Nat`. -/
def sqPair4 (a b c d : Nat) : Nat := sqPair a (sqPair b (sqPair c d))
/-- Left inverse to `sqPair4`. -/
def sqUnpair4 (n : Nat) : Nat × Nat × Nat × Nat :=
  let (a, r₁) := sqUnpair n; let (b, r₂) := sqUnpair r₁; let (c, d) := sqUnpair r₂; (a, b, c, d)
/-- Exact round-trip `sqUnpair4 (sqPair4 a b c d) = (a, b, c, d)`. -/
@[simp] theorem sqUnpair4_sqPair4 (a b c d : Nat) :
    sqUnpair4 (sqPair4 a b c d) = (a, b, c, d) := by simp [sqPair4, sqUnpair4]
/-- Component lower bound `a ≤ sqPair4 a b c d`. -/
theorem fst_le_sqPair4 (a b c d : Nat) : a ≤ sqPair4 a b c d := Nat.le_trans (Nat.le_add_right a _) (add_le_sqPair a _)
/-- Component lower bound `d ≤ sqPair4 a b c d`. -/
theorem fourth_le_sqPair4 (a b c d : Nat) : d ≤ sqPair4 a b c d :=
  Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left d c) (add_le_sqPair c d))
    (Nat.le_trans (Nat.le_add_left _ b) (add_le_sqPair b _))) (Nat.le_trans (Nat.le_add_left _ a) (add_le_sqPair a _))
/-- Pad a word `π` with trailing `true` bits to length `sqPair4 |π| b c d`. -/
def padToSq4 (π : Word) (b c d : Nat) : Word := π ++ (List.replicate (sqPair4 π.length b c d) true).drop π.length
/-- Exact length of `padToSq4 π b c d`. -/
@[simp] theorem padToSq4_length (π : Word) (b c d : Nat) : (padToSq4 π b c d).length = sqPair4 π.length b c d := by
  have := fst_le_sqPair4 π.length b c d
  simp only [padToSq4, List.length_append, List.length_drop, List.length_replicate]; omega
/-- Prefix recovery `(padToSq4 π b c d).take π.length = π`. -/
@[simp] theorem padToSq4_take (π : Word) (b c d : Nat) : (padToSq4 π b c d).take π.length = π := by simp [padToSq4]
/-- Polynomial upper bound on `sqPair` given polynomial bounds on both arguments. -/
theorem sqPair_poly_bound {a b c₁ d₁ c₂ d₂ n : Nat} (ha : a ≤ c₁ * (n + 1) ^ d₁) (hb : b ≤ c₂ * (n + 1) ^ d₂) :
    sqPair a b ≤ 4 * (c₁ + c₂ + 1) ^ 2 * (n + 1) ^ (2 * max d₁ d₂) := by
  let D := max d₁ d₂; have ha' := poly_dom ha (Nat.le_refl _) (le_max_left d₁ d₂)
  have hb' := poly_dom hb (Nat.le_refl _) (le_max_right d₁ d₂); have := Nat.one_le_pow D (n + 1) (Nat.succ_pos n)
  have hsum : a + b + 1 ≤ (c₁ + c₂ + 1) * (n + 1) ^ D := by rw [Nat.add_mul, Nat.add_mul]; nlinarith
  have hsq := Nat.pow_le_pow_left hsum 2; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm D 2] at hsq
  have h4 : sqPair a b ≤ 4 * (a + b + 1) ^ 2 := by dsimp only [sqPair]; rw [Nat.pow_two]; nlinarith
  exact Nat.le_trans h4 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hsq)
/-- Unary `sqUnpair4` returning `pairWord 1^a (pairWord 1^b (pairWord 1^c 1^d))`. -/
def sqUnpair4Unary (w : Word) : Word :=
  let u₁ := sqUnpairUnary w; let u₂ := sqUnpairUnary (sndWord u₁)
  pairWord (fstWord u₁) (pairWord (fstWord u₂) (sqUnpairUnary (sndWord u₂)))
/-- Exact specification of `sqUnpair4Unary`. -/
theorem sqUnpair4Unary_eq (w : Word) :
    sqUnpair4Unary w = pairWord (List.replicate (sqUnpair4 w.length).1 true)
      (pairWord (List.replicate (sqUnpair4 w.length).2.1 true)
        (pairWord (List.replicate (sqUnpair4 w.length).2.2.1 true)
          (List.replicate (sqUnpair4 w.length).2.2.2 true))) := by simp [sqUnpair4Unary, sqUnpair4, sqUnpairUnary_eq]
/-- `sqUnpair4Unary` lies in `CorePolyTimeFn`. -/
theorem core_sqUnpair4Unary : CorePolyTimeFn sqUnpair4Unary := by
  have hu₂ := core_comp core_sqUnpairUnary (core_snd_of core_sqUnpairUnary)
  exact (core_pair (core_fst_of core_sqUnpairUnary)
    (core_pair (core_fst_of hu₂) (core_comp core_sqUnpairUnary (core_snd_of hu₂)))).of_eq fun _ => rfl
/-- Unary `sqPair4` mapping `pairWord u₁ (pairWord u₂ (pairWord u₃ u₄))` to `1^{sqPair4 |u₁| |u₂| |u₃| |u₄|}`. -/
def sqPair4Unary (z : Word) : Word :=
  sqPairUnary (pairWord (fstWord z) (sqPairUnary (pairWord (fstWord (sndWord z)) (sqPairUnary (sndWord (sndWord z))))))
/-- Exact specification of `sqPair4Unary`. -/
theorem sqPair4Unary_eq (z : Word) :
    sqPair4Unary z = List.replicate (sqPair4 (fstWord z).length (fstWord (sndWord z)).length
      (fstWord (sndWord (sndWord z))).length (sndWord (sndWord (sndWord z))).length) true := by
  simp [sqPair4Unary, sqPair4, sqPairUnary_eq]
/-- `sqPair4Unary` lies in `CorePolyTimeFn`. -/
theorem core_sqPair4Unary : CorePolyTimeFn sqPair4Unary :=
  (core_comp core_sqPairUnary (core_pair core_fst (core_comp core_sqPairUnary
    (core_pair (core_fst_of core_snd) (core_comp core_sqPairUnary (core_snd_of core_snd)))))).of_eq fun _ => rfl
/-- Decode a `true`-tagged encoded `Option Word` transducer output `true :: true :: x ↦ some x`. -/
def decodeTransOut (outW : Word) : Option Word :=
  if !outW.isEmpty && !outW.tail.isEmpty && outW.tail.headD false then some outW.tail.tail else none
private theorem decodeTransOut_encodeOptWord (opt : Option Word) (x : Word) :
    decodeTransOut (encodeOptWord opt) = some x ↔ opt = some (true :: x) := by
  cases opt with | none => simp [decodeTransOut, encodeOptWord] | some w => cases w with
    | nil => simp [decodeTransOut, encodeOptWord] | cons b tl => cases b <;> simp [decodeTransOut, encodeOptWord]
private theorem core_decodeTransOut {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => encodeOptWord (decodeTransOut (f z))) :=
  let hcond := core_andBool (core_andBool (core_notBool (core_isNil_of hf))
    (core_notBool (core_isNil_of (core_tailW_of hf)))) (core_headBool (core_tailW_of hf))
  (core_iteBool hcond (core_consBit_of (core_tailW_of (core_tailW_of hf)) true) (core_const [])).of_eq fun _ => by
    dsimp only [decodeTransOut]; split_ifs <;> simp [encodeOptWord]
/-- Universal 4-way transducer slice evaluator unpacking `(m, cI, aI, t) = sqUnpair4 |π'|`. -/
def runTransU4 (π' : Word) : Option Word :=
  let u := sqUnpair4Unary π'
  decodeTransOut (encodeOptWord (evalBMCodeOutput (decodeIdxWord (true :: fstWord (sndWord u)))
    (pairWord (π'.take (fstWord u).length) (decodeIdxWord (true :: fstWord (sndWord (sndWord u)))))
    (sndWord (sndWord (sndWord u))).length))
private theorem core_runTransU4 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun z => encodeOptWord (runTransU4 (f z))) := by
  have hu := core_comp core_sqUnpair4Unary hf; exact core_decodeTransOut (core_evalBMCodeOutput_of_budget
    (core_comp core_decodeIdxWord (core_consBit_of (core_fst_of (core_snd_of hu)) true))
    (core_pair (core_take hf (core_fst_of hu))
      (core_comp core_decodeIdxWord (core_consBit_of (core_fst_of (core_snd_of (core_snd_of hu))) true)))
    (core_snd_of (core_snd_of (core_snd_of hu))))
private theorem runTransU4_eq (π' : Word) :
    runTransU4 π' = decodeTransOut (encodeOptWord (evalBMCodeOutput (bijNatToWord (sqUnpair4 π'.length).2.1)
      (pairWord (π'.take (sqUnpair4 π'.length).1) (bijNatToWord (sqUnpair4 π'.length).2.2.1))
      (sqUnpair4 π'.length).2.2.2)) := by
  simp only [runTransU4, sqUnpair4Unary_eq, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
    decodeIdxWord_cons_rep]
private theorem runTransU4_padToSq4 (π code a : Word) (t : Nat) :
    runTransU4 (padToSq4 π (wordToBijNat code) (wordToBijNat a) t) =
      decodeTransOut (encodeOptWord (evalBMCodeOutput code (pairWord π a) t)) := by
  rw [runTransU4_eq, padToSq4_length, sqUnpair4_sqPair4, padToSq4_take, bijNatToWord_wordToBijNat,
    bijNatToWord_wordToBijNat]
/-- Embed an output-advice `AdviceProofSystemFor L k` into `SelectorAdvicePS L k` (`sel ⟨x, pf⟩ = 1^{|x|}`). -/
def selectorAdvicePSOfOutput {L : Word → Bool} {k : Nat → Nat} (S : AdviceProofSystemFor L k) :
    SelectorAdvicePS L k where
  trans := fun z => if S.verify (pairWord (pairWord (fstWord (fstWord z)) (sndWord z)) (sndWord (fstWord z)))
    then some (fstWord (fstWord z)) else none
  trans_fp := bmPartialPolyTimeFn_guard ((inBM_P_iff_corePolyTimeFn _).mpr (core_comp_pred
    ((inBM_P_iff_corePolyTimeFn S.verify).mp S.verify_inP)
    (core_pair (core_pair (core_fst_of core_fst) core_snd) (core_snd_of core_fst))))
    (bmPartialPolyTimeFn_some (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst))
  sel := fun p => List.replicate (fstWord p).length true
  sel_fp := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_toUnary core_fst)
  sel_unary := fun p => BBS86.all_true_replicate (fstWord p).length; adv := S.adv; adv_len := S.adv_len
  sound := fun p x h => by
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate] at h
    split_ifs at h with hv; cases h; exact S.sound (fstWord p) (sndWord p) hv
  complete := fun x hx => let ⟨pf, hpf⟩ := S.complete x hx
    ⟨pairWord x pf, by simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, hpf, ↓reduceIte]⟩
/-- Polynomial-boundedness transfer for `selectorAdvicePSOfOutput`. -/
theorem selectorAdvicePSOfOutput_polyBounded {L : Word → Bool} {k : Nat → Nat} {S : AdviceProofSystemFor L k}
    (hSpb : S.PolyBounded) : (selectorAdvicePSOfOutput S).toSemantic.IsPolyBounded := by
  rcases hSpb with ⟨cp, dp, hpb⟩; exact ⟨2 * 1 + cp + 1, Nat.max 1 dp, fun x hx => let ⟨pf, hl, ha⟩ := hpb x hx
    ⟨pairWord x pf, pairWord_poly_bound (by simp : x.length ≤ 1 * (x.length + 1) ^ 1) hl, by
      simp only [SelectorAdvicePS.toSemantic, SelectorAdvicePS.eval, selectorAdvicePSOfOutput,
        fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      change (if S.accepts x pf then some x else none) = some x; simp [ha]⟩⟩
/-- **BKM09 Theorem 17 (`Output Advice ↔ NP / k`):** Direct bridge to `ProofSystemsWithAdvice`. -/
theorem bkm09_thm17_output_advice_iff_inNPWithAdvice (L : Word → Bool) (k : Nat → Nat) :
    InNPWithAdvice k L ↔ ∃ S : AdviceProofSystemFor L k, S.PolyBounded :=
  inNPWithAdvice_iff_exists_polyBounded_adviceProofSystemFor L k
/-- Convert any physical `OptimalProofSystems.ClockedVerifierFor L` into an `AdviceFreePS L`. -/
def adviceFreePSOfClockedVerifier {L : Word → Bool} (V : ClockedVerifierFor L) : AdviceFreePS L where
  trans := fun z =>
    let p := fstWord z; let x := fstWord p; let pf := sndWord p
    if evalBMCodeDecision (encBMProg V.prog) (pairProof x pf) (V.c * ((pairProof x pf).length + 1) ^ V.k) == some true
    then some x else none
  trans_fp := by
    have hx := core_fst_of core_fst
    have hpp : CorePolyTimeFn (fun z => pairProof (fstWord (fstWord z)) (sndWord (fstWord z))) :=
      (core_append (core_append (core_append (core_toUnary hx) (core_const [false])) hx) (core_snd_of core_fst)).of_eq
        fun _ => by simp [pairProof, SATCertificate.unary, List.append_assoc]
    have hev := core_evalBMCodeDecision_of_budget (core_const (encBMProg V.prog)) hpp
      (BogdanovTrevisanAMDerandCore.core_polyUnary V.c V.k hpp)
    exact bmPartialPolyTimeFn_guard ((inBM_P_iff_corePolyTimeFn _).mpr ((core_eq hev (core_const [true])).of_eq fun z =>
      by simp only [List.length_replicate, beq_iff_eq]
         cases evalBMCodeDecision (encBMProg V.prog) _ _ with | none => rfl | some b => cases b <;> rfl))
      (bmPartialPolyTimeFn_some (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst))
  adv := fun _ => []; adv_len := fun _ => Nat.le_refl 0; sound := fun p x h => by
    simp only [fstWord_pairWord, evalBMCodeDecision_encBMProg, beq_iff_eq] at h
    split_ifs at h with hv; cases h; exact V.sound (fstWord p) (sndWord p) hv
  complete := fun x hx => let ⟨pf, hpf⟩ := V.complete x hx
    ⟨pairWord x pf, by
      simp only [fstWord_pairWord, sndWord_pairWord, evalBMCodeDecision_encBMProg, hpf, beq_self_eq_true, ↓reduceIte]⟩
/-! ## Section 2: Unconditional Optimal `PS/1` (`Thm 8`), `Cor 9`, and `p`-Optimal `p-PS/poly` (`Thm 9`) -/
private theorem poly1 (n : Nat) : n ≤ 1 * (n + 1) ^ 1 := by simp
private theorem poly0 (c n : Nat) : c ≤ c * (n + 1) ^ 0 := by simp
/-- Slice-level soundness: transducer `code` with advice `a` and budget `t` outputs only members of `L` on `{0,1}^m`. -/
def IsSoundSlice (L : Word → Bool) (m : Nat) (code a : Word) (t : Nat) : Prop :=
  ∀ w : Word, w.length = m → ∀ x : Word, evalBMCodeOutput code (pairWord w a) t = some (true :: x) → L x = true
private theorem eval_eq_trans {L : Word → Bool} {k : Nat → Nat} (S : InputAdvicePS L k) (p : Word) :
    S.eval p = S.trans (pairWord p (S.adv p.length)) := rfl
private theorem adviceFree_slice_sound_and_eval {L : Word → Bool} (f : AdviceFreePS L)
    (wf : BMTransducerWitness (fun z => encodeOptWord (f.trans z))) (π x : Word) (hev : f.eval π = some x) :
    IsSoundSlice L π.length (encBMProg wf.prog) [] (wf.coeff * ((pairWord π []).length + 1) ^ wf.deg) ∧
    evalBMCodeOutput (encBMProg wf.prog) (pairWord π [])
      (wf.coeff * ((pairWord π []).length + 1) ^ wf.deg) = some (true :: x) := by
  refine ⟨fun w hw y hy => ?_, ?_⟩
  · have hs := wf.spec (pairWord w []); rw [show (pairWord w []).length = (pairWord π []).length by
      simp [pairWord_length, hw]] at hs; rw [evalBMCodeOutput_encBMProg, hs, Option.some.injEq] at hy
    exact f.sound w y (encodeOptWord_inj (by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (f.adv_len w.length))]; exact hy))
  · rw [evalBMCodeOutput_encBMProg, wf.spec]; rw [eval_eq_trans] at hev
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (f.adv_len π.length))] at hev
    exact congrArg some (congrArg encodeOptWord hev)
private theorem core_padToSq4_free (cCode coeff deg : Nat) :
    CorePolyTimeFn (fun π => padToSq4 π cCode (wordToBijNat []) (coeff * ((pairWord π []).length + 1) ^ deg)) :=
  (core_append core_id (core_drop (core_comp core_sqPair4Unary (core_pair (core_toUnary core_id)
    (core_pair (core_const (List.replicate cCode true)) (core_pair (core_const [])
      (BogdanovTrevisanAMDerandCore.core_polyUnary coeff deg (core_pair core_id (core_const []))))))) core_id)).of_eq
    fun _ => by simp [padToSq4, sqPair4Unary_eq, wordToBijNat, wordToNat]
private def mkSel1 {L : Word → Bool} (U : InputAdvicePS L (fun _ => 1)) : SelectorAdvicePS L (kLogBound 1) :=
  { trans := U.trans, trans_fp := U.trans_fp, sel := fun π => List.replicate π.length true
    sel_fp := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_toUnary core_id)
    sel_unary := fun π => BBS86.all_true_replicate π.length, adv := U.adv
    adv_len := fun n => Nat.le_trans (U.adv_len n) (by simp [kLogBound])
    sound := fun π x h => U.sound π x (by simpa [List.length_replicate] using h)
    complete := fun x hx => let ⟨π, hπ⟩ := U.complete x hx; ⟨π, by simpa [List.length_replicate] using hπ⟩ }
/-- **BKM09 Theorem 8 (`bkm09_thm8_optimal_ps1`):** Unconditional `1`-bit proof-length-advice system
`U : InputAdvicePS L (fun _ => 1)` simulating all `PS/log` and `p`-simulating all `PS/0`. -/
theorem bkm09_thm8_optimal_ps1 (L : Word → Bool) :
    ∃ U : InputAdvicePS L (fun _ => 1),
      (∀ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), psSimulates U.toSemantic f.toSemantic) ∧
      (∀ (f : AdviceFreePS L), psPSimulates U.toSemantic f.toSemantic) := by
  let transU : Word → Option Word := fun z =>
    if (sndWord z == [true]) && decide ((fstWord (sqUnpair4Unary (fstWord z))).length ≤ (fstWord z).length) then
      runTransU4 (fstWord z) else none
  have htransU_fp : BMPartialPolyTimeFn transU := (bmPartialPolyTimeFn_iff_core _).mpr ((core_iteBool
    (core_andBool (core_eq core_snd (core_const [true]))
      (core_lenLe (core_fst_of (core_comp core_sqUnpair4Unary core_fst)) core_fst))
    (core_runTransU4 core_fst) (core_const [])).of_eq fun _ => by dsimp only [transU]; split_ifs <;> rfl)
  let advU : Nat → Word := fun n =>
    if classicalDecide (IsSoundSlice L (sqUnpair4 n).1 (bijNatToWord (sqUnpair4 n).2.1)
      (bijNatToWord (sqUnpair4 n).2.2.1) (sqUnpair4 n).2.2.2) then [true] else []
  have htransU_run : ∀ (π code a : Word) (t : Nat), IsSoundSlice L π.length code a t → ∀ x : Word,
      evalBMCodeOutput code (pairWord π a) t = some (true :: x) →
      let π' := padToSq4 π (wordToBijNat code) (wordToBijNat a) t; transU (pairWord π' (advU π'.length)) = some x := by
    intro π code a t hS x hev; let π' := padToSq4 π (wordToBijNat code) (wordToBijNat a) t
    have hadv : advU π'.length = [true] := by
      dsimp only [advU, π']; rw [padToSq4_length, sqUnpair4_sqPair4, bijNatToWord_wordToBijNat,
        bijNatToWord_wordToBijNat]; simp [hS]
    change transU (pairWord π' (advU π'.length)) = some x; rw [hadv]; dsimp only [transU]
    simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, sqUnpair4Unary_eq, π', padToSq4_length,
      sqUnpair4_sqPair4, List.length_replicate, fst_le_sqPair4, decide_true, Bool.and_true, ↓reduceIte,
      runTransU4_padToSq4]; exact (decodeTransOut_encodeOptWord _ x).mpr hev
  rcases ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_iteBool (core_eq core_fst core_snd) (core_consBit_of core_fst true) (core_const []))) with ⟨weq⟩
  let U : InputAdvicePS L (fun _ => 1) :=
    { trans := transU, trans_fp := htransU_fp, adv := advU, adv_len := fun _ => by dsimp only [advU]; split_ifs <;> simp
      sound := fun π' x h => by
        dsimp only [transU] at h; simp only [fstWord_pairWord, sndWord_pairWord, sqUnpair4Unary_eq,
          List.length_replicate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        by_cases h1 : advU π'.length = [true] ∧ (sqUnpair4 π'.length).1 ≤ π'.length
        · simp only [h1.1, h1.2, and_self, ↓reduceIte, runTransU4_eq] at h
          exact (of_ite_classicalDecide h1.1) _ (by simp [List.length_take, h1.2]) x
            ((decodeTransOut_encodeOptWord _ x).mp h)
        · simp [h1] at h
      complete := fun x hx => by
        let t := weq.coeff * ((pairWord x x).length + 1) ^ weq.deg
        have hS : IsSoundSlice L x.length (encBMProg weq.prog) x t := fun w hw y hy => by
          have hs := weq.spec (pairWord w x); rw [show (pairWord w x).length = (pairWord x x).length by
            simp [pairWord_length, hw]] at hs; rw [evalBMCodeOutput_encBMProg, hs, Option.some.injEq] at hy
          simp only [fstWord_pairWord, sndWord_pairWord] at hy; by_cases hwx : w = x
          · simp only [hwx, beq_self_eq_true, ↓reduceIte, List.cons.injEq] at hy; rw [← hy.2]; exact hx
          · simp [hwx] at hy
        exact ⟨_, htransU_run x (encBMProg weq.prog) x t hS x (by rw [evalBMCodeOutput_encBMProg, weq.spec]; simp)⟩ }
  refine ⟨U, fun c f => ?_, fun f => ?_⟩
  · obtain ⟨f', hf_peq⟩ := bkm09_prop3_selector_to_input_advice_pequiv (fun h => kLogBound_mono c h) f
    rcases f'.trans_fp with ⟨wf⟩; let cCode := wordToBijNat (encBMProg wf.prog)
    have hsim_f' : psSimulates U.toSemantic f'.toSemantic := by
      let ca := 2 * 4 ^ c; let ct := wf.coeff * (2 * 1 + 3 * c + 1 + 2) ^ wf.deg; let dt := (1 + 1) * wf.deg
      let c3 := 4 * (ca + ct + 1) ^ 2; let c2 := 4 * (cCode + c3 + 1) ^ 2
      refine ⟨4 * (1 + c2 + 1) ^ 2, 2 * max 1 (2 * max 0 (2 * max c dt)), fun π x hev => ?_⟩
      let a := f'.adv π.length; let t := wf.coeff * ((pairWord π a).length + 1) ^ wf.deg
      have hS : IsSoundSlice L π.length (encBMProg wf.prog) a t := fun w hw y hy => by
        have hs := wf.spec (pairWord w a); rw [show (pairWord w a).length = (pairWord π a).length by
          simp [pairWord_length, hw]] at hs; rw [evalBMCodeOutput_encBMProg, hs, Option.some.injEq] at hy
        exact f'.sound w y (encodeOptWord_inj (by rw [hw]; exact hy))
      have ha_bij : wordToBijNat a ≤ ca * (π.length + 1) ^ c := Nat.le_trans (Nat.le_of_lt (wordToBijNat_lt_two_pow a))
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (f'.adv_len π.length) 1))
          (two_pow_kLogBound_succ_le c π.length))
      have ht_le : t ≤ ct * (π.length + 1) ^ dt := poly_comp_bound (pairWord_poly_bound (poly1 _)
        (Nat.le_trans (f'.adv_len π.length) (kLogBound_le_lin c π.length))) (Nat.le_refl _)
      have hev' : f'.trans (pairWord π a) = some x := hev; refine ⟨_, ?_, htransU_run π (encBMProg wf.prog) a t hS x (by
        rw [evalBMCodeOutput_encBMProg, wf.spec]; exact congrArg some (congrArg encodeOptWord hev'))⟩
      rw [padToSq4_length]
      exact sqPair_poly_bound (poly1 _) (sqPair_poly_bound (poly0 _ _) (sqPair_poly_bound ha_bij ht_le))
    exact psSimulates_trans (psPSimulates_imp_psSimulates hf_peq.1) hsim_f'
  · rcases f.trans_fp with ⟨wf⟩
    refine ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (core_padToSq4_free (wordToBijNat (encBMProg wf.prog)) wf.coeff wf.deg), fun π x hev => ?_⟩
    obtain ⟨hS, hev'⟩ := adviceFree_slice_sound_and_eval f wf π x hev; exact htransU_run _ _ [] _ hS x hev'
/-- **BKM09 Corollary 9 (`bkm09_cor9_optimal_sparse_np_oracle_ps`):** For every `L ∈ coNP`, there exists an
`OracleProofSystem A L` (`A ∈ SPARSE ∩ NP`) simulating every `PS/log` and every `PS^B` (`B ∈ SPARSE ∩ NP`). -/
theorem bkm09_cor9_optimal_sparse_np_oracle_ps {L : Word → Bool} (hcoNP : InBM_PiP 1 L) :
    ∃ (A : Word → Bool) (G : OracleProofSystem A L), BBS86.IsSparse A ∧ InBM_SigmaP 1 A ∧
      (∀ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), psSimulates G.toSemantic f.toSemantic) ∧
      (∀ (B : Word → Bool) (H : OracleProofSystem B L), BBS86.IsSparse B → InBM_SigmaP 1 B →
        psSimulates G.toSemantic H.toSemantic) := by
  obtain ⟨U, hU_log, _⟩ := bkm09_thm8_optimal_ps1 L
  obtain ⟨A, G, hS, hN, _, hG_U1⟩ := bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle hcoNP (mkSel1 U)
  have hG_U : psSimulates G.toSemantic U.toSemantic := psSimulates_trans ⟨1, 1, fun π x h => ⟨π, by simp, by
      dsimp only [InputAdvicePS.toSemantic, InputAdvicePS.eval] at h
      simpa [SelectorAdvicePS.toSemantic, SelectorAdvicePS.eval, mkSel1, List.length_replicate] using h⟩⟩ hG_U1
  refine ⟨A, G, hS, hN, fun c f => psSimulates_trans (hU_log c f) hG_U, fun B H hBS hBN => ?_⟩
  obtain ⟨c, f, hfH⟩ := bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log hBS hBN H
  have hfsel : psSimulates f.toSelector.toSemantic H.toSemantic := by
    rcases hfH with ⟨cf, df, h⟩; exact ⟨cf, df, fun π x hx => let ⟨π', hl, he⟩ := h π x hx
      ⟨π', hl, by change f.toSelector.eval π' = some x; rwa [InputAdvicePS.toSelector_eval]⟩⟩
  exact psSimulates_trans hfsel (psSimulates_trans (hU_log c f.toSelector) hG_U)
/-- **BKM09 Theorem 9 (`bkm09_thm9_p_optimal_in_ps_poly`):** Unconditional `p-PS/poly` system
`p`-simulating every `AdviceFreePS L` / `ClockedVerifierFor L` and simulating every `PS/log`. -/
theorem bkm09_thm9_p_optimal_in_ps_poly (L : Word → Bool) :
    ∃ U : InputAdvicePS L (fun n => n + 1), (∀ f : AdviceFreePS L, psPSimulates U.toSemantic f.toSemantic) ∧
      (∀ V : ClockedVerifierFor L, psPSimulates U.toSemantic (adviceFreePSOfClockedVerifier V).toSemantic) ∧
      (∀ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), psSimulates U.toSemantic f.toSemantic) := by
  obtain ⟨U1, hlog, hps⟩ := bkm09_thm8_optimal_ps1 L
  exact ⟨⟨U1.trans, U1.trans_fp, U1.adv, fun n => Nat.le_trans (U1.adv_len n) (by omega), U1.sound, U1.complete⟩,
    hps, fun V => hps (adviceFreePSOfClockedVerifier V), hlog⟩
/-! ## Section 3: Repaired `Theorem 10` (`[BKM09-E3]`) — `Book74` `NE = coNE` & Krajíček–Pudlák Optimal `PS/0` -/
/-- Complement exponential time class `coNE` in `Book74`. -/
def Book74InCoNE (L : Book74.Language) : Prop := Book74.InNE (fun w => !L w)
/-- Tally-restricted complement `1^m ↦ !T(1^m)` inside `1*` (`Book74`). -/
def Book74TallyCompl (T : Book74.Language) : Book74.Language := fun w => Book74.isUnaryWord w && !T w
/-- **`[BKM09-E3]` Repaired Book (1974) Tally Equivalence (`NE = coNE ↔ Tally ∩ coNP ⊆ NP`):**
Juxtaposes `NE = coNE ↔ Tally ∩ coNP ⊆ NP` with `Book74.book74_E_eq_NE_iff_no_tally_in_NP_diff_P`. -/
theorem bkm09_e3_NE_eq_coNE_iff_tally_coNP_subset_NP :
    ((∀ L : Book74.Language, Book74.InNE L ↔ Book74InCoNE L) ↔
     (∀ T : Book74.Language, Book74.IsTally T → Book74.InNP (Book74TallyCompl T) → Book74.InNP T)) ∧
    ((∀ L : Book74.Language, Book74.InE L ↔ Book74.InNE L) ↔
     (∀ T : Book74.Language, Book74.IsTally T → Book74.InNP T → Book74.InP T)) := by
  refine ⟨⟨fun hNE T hT hco => ?_, fun hTally L => ?_⟩, Book74.book74_E_eq_NE_iff_no_tally_in_NP_diff_P⟩
  · have hEq : Book74.toTally (fun w => !Book74.fromTally T w) = Book74TallyCompl T := funext fun u => by
      cases hu : Book74.isUnaryWord u with
      | false => simp [Book74TallyCompl, Book74.toTally, hu]
      | true => rw [Book74.eq_unary_length_of_isUnaryWord hu]
                simp [Book74TallyCompl, Book74.toTally, Book74.fromTally, Book74.binToNat_natToBin]
    have hT' := (Book74.inNE_iff_toTally_inNP _).mp ((hNE _).mpr ((Book74.inNE_iff_toTally_inNP _).mpr (by rwa [hEq])))
    rwa [Book74.toTally_fromTally hT] at hT'
  · have htc : ∀ M : Book74.Language, Book74TallyCompl (Book74.toTally M) = Book74.toTally (fun w => !M w) := fun M =>
      funext fun u => by cases hu : Book74.isUnaryWord u with
      | false => simp [Book74TallyCompl, Book74.toTally, hu]
      | true => rw [Book74.eq_unary_length_of_isUnaryWord hu]; simp [Book74TallyCompl, Book74.toTally]
    exact ⟨fun hL => (Book74.inNE_iff_toTally_inNP _).mpr (hTally _ (Book74.isTally_toTally _) (by
        rw [htc]; simpa [show (fun w => !(!L w)) = L from funext fun w => Bool.not_not (L w)] using
          (Book74.inNE_iff_toTally_inNP L).mp hL)),
      fun hco => (Book74.inNE_iff_toTally_inNP L).mpr
        (hTally _ (Book74.isTally_toTally L) (by rw [htc]; exact (Book74.inNE_iff_toTally_inNP _).mp hco))⟩
/-- Krajíček–Pudlák universal tally soundness language `T_KP` over `sqUnpair4 u.length`. -/
noncomputable def kpTallySoundLang (u : Word) : Bool :=
  classicalDecide (u.all (· == true) = true ∧
    ((sqUnpair4 u.length).1 ≤ u.length →
      IsSoundSlice coSatWord (sqUnpair4 u.length).1 (bijNatToWord (sqUnpair4 u.length).2.1)
        (bijNatToWord (sqUnpair4 u.length).2.2.1) (sqUnpair4 u.length).2.2.2))
/-- `kpTallySoundLang` is unconditionally a tally language (`BBS86.IsTally`). -/
theorem kpTallySoundLang_isTally : BBS86.IsTally kpTallySoundLang :=
  fun _ hu => ((classicalDecide_eq_true_iff _).mp hu).1
/-- `kpTallySoundLang` unconditionally belongs to `coNP` (`InBM_PiP 1`). -/
theorem kpTallySoundLang_inCoNP : InBM_PiP 1 kpTallySoundLang := by
  rw [← show (fun x => !(!kpTallySoundLang x)) = kpTallySoundLang from funext fun x => Bool.not_not _]
  apply (inBM_PiP_compl_iff_inBM_SigmaP 1 _).mpr
  rcases (inBM_SigmaP1_iff_inNP _).mpr OptimalProofSystems.inNP_satWord with ⟨degsS, RS, hRS, hspecS⟩; let dS := degsS 0
  rcases core_runTransU4 (core_append (core_fst_of core_snd) (core_drop core_fst (core_fst_of core_snd))) with ⟨wev⟩
  let co := wev.coeff * 8 ^ wev.deg; let do_ := 2 * wev.deg; let dW := (2 + (co + 3) ^ dS + 1) + ((do_ + 1) * dS + 1)
  let Rnot : Word → Bool := fun q =>
    let u := fstWord q; let w := sndWord q; let π := fstWord w; let α := sndWord w
    let outW := encodeOptWord (runTransU4 (π ++ u.drop π.length))
    !(u.all (· == true)) || (decide ((fstWord (sqUnpair4Unary u)).length ≤ u.length) &&
      decide (π.length = (fstWord (sqUnpair4Unary u)).length) &&
      !outW.isEmpty && decide (α.length ≤ (outW.tail.length + 2) ^ dS) && RS (pairWord outW.tail α))
  have hRnot : InBM_P Rnot := (inBM_P_iff_corePolyTimeFn _).mpr (by
    have hmU := core_fst_of (core_comp core_sqUnpair4Unary core_fst)
    have hout : CorePolyTimeFn _ := ⟨wev⟩; have hx := core_tailW_of hout
    have hun : CorePolyTimeFn (fun q => [!(fstWord q).all (· == true)]) :=
      (core_notBool (core_eq core_fst (core_toUnary core_fst))).of_eq fun q => by
        simp only [List.cons.injEq, and_true]; congr 1; apply Bool.eq_iff_iff.mpr
        exact ⟨fun h => by rw [beq_iff_eq.mp h]; exact BBS86.all_true_replicate _,
          fun h => beq_iff_eq.mpr (BBS86.eq_replicate_true_of_all_true h)⟩
    exact (core_orBool hun (core_andBool (core_andBool (core_andBool (core_andBool
      (core_lenLe hmU core_fst) (core_lenEq (core_fst_of core_snd) hmU)) (core_notBool (core_isNil_of hout)))
      (core_lenLe (core_snd_of core_snd) (core_polyPlusTwoUnary hx dS)))
      (core_comp_pred ((inBM_P_iff_corePolyTimeFn RS).mp hRS) (core_pair hx (core_snd_of core_snd))))).of_eq fun _ => by
        simp only [Rnot, Bool.and_assoc, List.length_replicate])
  have hrun_pad : ∀ (u π : Word), π.length ≤ u.length → π.length = (sqUnpair4 u.length).1 →
      runTransU4 (π ++ u.drop π.length) = decodeTransOut (encodeOptWord (evalBMCodeOutput
        (bijNatToWord (sqUnpair4 u.length).2.1) (pairWord π (bijNatToWord (sqUnpair4 u.length).2.2.1))
        (sqUnpair4 u.length).2.2.2)) := fun u π hle heq => by
    rw [runTransU4_eq, show (π ++ u.drop π.length).length = u.length by simp [hle], ← heq, List.take_left]
  refine ⟨fun _ => dW, Rnot, hRnot, fun u => ?_⟩
  show (!kpTallySoundLang u) = true ↔ ∃ w : Word, w.length ≤ (u.length + 2) ^ dW ∧ Rnot (pairWord u w) = true
  refine ⟨fun hnot => ?_, fun ⟨w, _, hRw⟩ => ?_⟩
  · by_cases hun : u.all (· == true) = true
    · have hns : ¬((sqUnpair4 u.length).1 ≤ u.length →
          IsSoundSlice coSatWord (sqUnpair4 u.length).1 (bijNatToWord (sqUnpair4 u.length).2.1)
            (bijNatToWord (sqUnpair4 u.length).2.2.1) (sqUnpair4 u.length).2.2.2) := fun hs => by
        rw [show kpTallySoundLang u = true from (classicalDecide_eq_true_iff _).mpr ⟨hun, hs⟩] at hnot; cases hnot
      push Not at hns; rcases hns with ⟨hm_le, hns'⟩; simp only [IsSoundSlice, Classical.not_forall] at hns'
      rcases hns' with ⟨π, hπl, x, hev, hco_f⟩; have hsat : SATCertificate.satWord x = true := by
        cases hs : SATCertificate.satWord x <;> [exact absurd (by simp [coSatWord, hs]) hco_f; rfl]
      obtain ⟨α, hαl, hRα⟩ := (hspecS x).mp hsat; dsimp only [altQuantSat] at hRα
      have hout_eq : encodeOptWord (runTransU4 (π ++ u.drop π.length)) = true :: x := by
        rw [hrun_pad u π (by omega) hπl, (decodeTransOut_encodeOptWord _ x).mpr hev]; rfl
      have hx_le : x.length ≤ co * (u.length + 1) ^ do_ := by
        have h1 := wev.toPolyWitness.len_le (pairWord u (pairWord π []))
        simp only [fstWord_pairWord, sndWord_pairWord, hout_eq, List.length_cons] at h1
        exact poly_comp_bound (show (pairWord u (pairWord π [])).length ≤ 6 * (u.length + 1) ^ 1 by
          rw [pairWord_length, pairWord_length]; simp; omega) (show x.length ≤ wev.coeff * _ ^ wev.deg by omega)
      have hpw := poly_dom (pairWord_poly_bound (show π.length ≤ 1 * (u.length + 1) ^ 1 by simp; omega)
        (Nat.le_trans hαl (poly_plus_two_pow hx_le))) (Nat.le_refl _) (Nat.max_le.mpr ⟨Nat.succ_pos _, Nat.le_succ _⟩)
      refine ⟨pairWord π α, Nat.le_trans hpw (coeff_pow_le_plus_two _ _ _), ?_⟩
      dsimp only [Rnot]; simp only [fstWord_pairWord, sndWord_pairWord]; rw [hout_eq]
      simp only [sqUnpair4Unary_eq, fstWord_pairWord, List.length_replicate, List.isEmpty_cons, List.tail_cons,
        hm_le, hπl, dS, hαl, hRα, decide_true, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_true]
    · have huf : (!(u.all (· == true))) = true := by rw [Bool.eq_false_iff.mpr hun]; rfl
      exact ⟨[], by simp, by dsimp only [Rnot]; rw [fstWord_pairWord, huf]; rfl⟩
  · simp only [Rnot, fstWord_pairWord, sndWord_pairWord, sqUnpair4Unary_eq, List.length_replicate,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hRw
    apply Bool.eq_true_of_not_eq_false; intro hnot
    have ht : kpTallySoundLang u = true := by cases h : kpTallySoundLang u <;> [simp [h] at hnot; rfl]
    rcases (classicalDecide_eq_true_iff _).mp ht with ⟨hun, hS⟩; rcases hRw with hnu | ⟨⟨⟨⟨hmle, hπl⟩, hne⟩, hαl⟩, hRα⟩
    · rw [hun] at hnu; cases hnu
    · rw [hrun_pad u (fstWord w) (by omega) hπl] at hne hαl hRα
      cases hd : decodeTransOut (encodeOptWord (evalBMCodeOutput (bijNatToWord (sqUnpair4 u.length).2.1)
          (pairWord (fstWord w) (bijNatToWord (sqUnpair4 u.length).2.2.1)) (sqUnpair4 u.length).2.2.2)) with
      | none => rw [hd] at hne; simp [encodeOptWord] at hne
      | some x =>
        rw [hd] at hαl hRα; simp only [encodeOptWord, List.tail_cons] at hαl hRα
        have hco := hS hmle (fstWord w) hπl x ((decodeTransOut_encodeOptWord _ x).mp hd)
        have hsat : SATCertificate.satWord x = true :=
          (hspecS x).mpr (by dsimp only [altQuantSat]; exact ⟨sndWord w, hαl, hRα⟩)
        rw [coSatWord_eq_true_iff, hsat] at hco; cases hco
private theorem exists_adviceFreePS_coSatWord : Nonempty (AdviceFreePS coSatWord) :=
  ⟨adviceFreePSOfClockedVerifier truthTableVerifier⟩
private def mkKPCond (dK : Nat) (RK : Word → Bool) (z : Word) : Bool :=
  let π' := fstWord (fstWord z); let w := sndWord (fstWord z)
  decide ((fstWord (sqUnpair4Unary π')).length ≤ π'.length) && decide (w.length ≤ (π'.length + 2) ^ dK) &&
    RK (pairWord (List.replicate π'.length true) w)
private def mkKPTransU (dK : Nat) (RK : Word → Bool) (z : Word) : Option Word :=
  if mkKPCond dK RK z then runTransU4 (fstWord (fstWord z)) else none
private theorem mkKPTransU_fp (dK : Nat) (RK : Word → Bool) (hRK : InBM_P RK) :
    BMPartialPolyTimeFn (mkKPTransU dK RK) := by
  have hπ' := core_fst_of core_fst; have hw := core_snd_of core_fst
  have hcond : CorePolyTimeFn (fun z => [mkKPCond dK RK z]) :=
    (core_andBool (core_andBool (core_lenLe (core_fst_of (core_comp core_sqUnpair4Unary hπ')) hπ')
      (core_lenLe hw (core_polyPlusTwoUnary hπ' dK)))
      (core_comp_pred ((inBM_P_iff_corePolyTimeFn RK).mp hRK) (core_pair (core_toUnary hπ') hw))).of_eq fun _ => by
        simp only [mkKPCond, List.length_replicate, Bool.and_assoc]
  exact (bmPartialPolyTimeFn_iff_core _).mpr ((core_iteBool hcond (core_runTransU4 hπ') (core_const [])).of_eq fun z =>
    by dsimp only [mkKPTransU]; by_cases hcz : mkKPCond dK RK z = true <;> simp [hcz, encodeOptWord])
private theorem mkKP_run (dK : Nat) (RK : Word → Bool) (V : AdviceFreePS coSatWord)
    (wv : BMTransducerWitness (fun z => encodeOptWord (V.trans z))) (π x : Word) (hev : V.eval π = some x) :
    let t := wv.coeff * ((pairWord π []).length + 1) ^ wv.deg
    let n := sqPair4 π.length (wordToBijNat (encBMProg wv.prog)) (wordToBijNat []) t
    kpTallySoundLang (List.replicate n true) = true ∧
    ∀ w : Word, w.length ≤ (n + 2) ^ dK → RK (pairWord (List.replicate n true) w) = true →
      mkKPTransU dK RK (pairWord (pairWord (padToSq4 π (wordToBijNat (encBMProg wv.prog)) (wordToBijNat []) t) w) []) =
        some x := by
  obtain ⟨hS, hev'⟩ := adviceFree_slice_sound_and_eval V wv π x hev
  let t := wv.coeff * ((pairWord π []).length + 1) ^ wv.deg
  let n := sqPair4 π.length (wordToBijNat (encBMProg wv.prog)) (wordToBijNat []) t
  have hkp : kpTallySoundLang (List.replicate n true) = true := by
    rw [kpTallySoundLang, classicalDecide_eq_true_iff]; refine ⟨BBS86.all_true_replicate n, fun _ => ?_⟩
    rw [List.length_replicate]; dsimp only [n]
    rw [sqUnpair4_sqPair4, bijNatToWord_wordToBijNat, bijNatToWord_wordToBijNat]; exact hS
  refine ⟨hkp, fun w hwl hRw => ?_⟩
  have hc : mkKPCond dK RK (pairWord (pairWord (padToSq4 π (wordToBijNat (encBMProg wv.prog))
      (wordToBijNat []) t) w) []) = true := by
    dsimp only [mkKPCond]; simp only [fstWord_pairWord, sndWord_pairWord, sqUnpair4Unary_eq, padToSq4_length,
      sqUnpair4_sqPair4, List.length_replicate, fst_le_sqPair4, decide_true, Bool.true_and]
    have hwl' : w.length ≤ (n + 2) ^ dK := hwl; have hRw' : RK (pairWord (List.replicate n true) w) = true := hRw
    dsimp only [n] at hwl' hRw'; simp [hwl', hRw']
  dsimp only [mkKPTransU]; rw [hc]; simp only [↓reduceIte, fstWord_pairWord, runTransU4_padToSq4]
  exact (decodeTransOut_encodeOptWord _ x).mpr hev'
private theorem mkKP_sound (dK : Nat) (RK : Word → Bool)
    (hspecK : ∀ u, kpTallySoundLang u = true ↔ ∃ w, w.length ≤ (u.length + 2) ^ dK ∧ RK (pairWord u w) = true)
    (p x : Word) (h : mkKPTransU dK RK (pairWord p []) = some x) : coSatWord x = true := by
  dsimp only [mkKPTransU] at h; by_cases hc : mkKPCond dK RK (pairWord p []) = true
  · rw [hc] at h; simp only [↓reduceIte, fstWord_pairWord, runTransU4_eq] at h
    simp only [mkKPCond, fstWord_pairWord, sndWord_pairWord, sqUnpair4Unary_eq, List.length_replicate,
      Bool.and_eq_true, decide_eq_true_eq] at hc
    have hkp := (hspecK (List.replicate (fstWord p).length true)).mpr
      ⟨sndWord p, by rw [List.length_replicate]; exact hc.1.2, hc.2⟩
    rw [kpTallySoundLang, classicalDecide_eq_true_iff] at hkp; have hS := hkp.2; simp only [List.length_replicate] at hS
    exact hS hc.1.1 _ (by simp [List.length_take, hc.1.1]) x ((decodeTransOut_encodeOptWord _ x).mp h)
  · simp [hc] at h
private theorem mkKP_complete (dK : Nat) (RK : Word → Bool)
    (hspecK : ∀ u, kpTallySoundLang u = true ↔ ∃ w, w.length ≤ (u.length + 2) ^ dK ∧ RK (pairWord u w) = true)
    (x : Word) (hx : coSatWord x = true) : ∃ p : Word, mkKPTransU dK RK (pairWord p []) = some x := by
  rcases exists_adviceFreePS_coSatWord with ⟨V0⟩; rcases V0.trans_fp with ⟨wv0⟩
  obtain ⟨pf, hpf⟩ := V0.complete x hx; obtain ⟨hkp, he⟩ := mkKP_run dK RK V0 wv0 pf x hpf
  obtain ⟨w, hwl, hRw⟩ := (hspecK _).mp hkp; rw [List.length_replicate] at hwl; exact ⟨pairWord _ w, he w hwl hRw⟩
private theorem eval_mk_adviceFree (tFn : Word → Option Word) (htfp : BMPartialPolyTimeFn tFn)
    (hs : ∀ π x, tFn (pairWord π []) = some x → coSatWord x = true)
    (hc : ∀ x, coSatWord x = true → ∃ π, tFn (pairWord π []) = some x) :
    ∃ U : AdviceFreePS coSatWord, ∀ p : Word, U.eval p = tFn (pairWord p []) :=
  ⟨{ trans := tFn, trans_fp := htfp, adv := fun _ => [], adv_len := fun _ => Nat.le_refl 0
     sound := hs, complete := hc }, fun _ => rfl⟩
/-- **Krajíček–Pudlák (1989) Optimal `PS/0` (`bkm09_kp89_tally_coNP_in_NP_implies_optimal_ps0`):**
`kpTallySoundLang ∈ NP` yields an optimal `AdviceFreePS coSatWord`; `∈ P` yields a `p`-optimal one. -/
theorem bkm09_kp89_tally_coNP_in_NP_implies_optimal_ps0 :
    (InBM_SigmaP 1 kpTallySoundLang →
      ∃ U : AdviceFreePS coSatWord,
        (∀ V : AdviceFreePS coSatWord, psSimulates U.toSemantic V.toSemantic) ∧
        (∀ V : CookReckhowVerifier, psSimulates U.toSemantic (adviceFreePSOfClockedVerifier V).toSemantic)) ∧
    (InBM_P kpTallySoundLang →
      ∃ U : AdviceFreePS coSatWord,
        (∀ V : AdviceFreePS coSatWord, psPSimulates U.toSemantic V.toSemantic) ∧
        (∀ V : CookReckhowVerifier, psPSimulates U.toSemantic (adviceFreePSOfClockedVerifier V).toSemantic)) := by
  constructor
  · rintro ⟨degsK, RK, hRK, hspecK⟩
    obtain ⟨U, hUeval⟩ := eval_mk_adviceFree (mkKPTransU (degsK 0) RK) (mkKPTransU_fp (degsK 0) RK hRK)
      (mkKP_sound (degsK 0) RK fun u => hspecK u) (mkKP_complete (degsK 0) RK fun u => hspecK u)
    have hsim : ∀ V : AdviceFreePS coSatWord, psSimulates U.toSemantic V.toSemantic := fun V => by
      rcases V.trans_fp with ⟨wv⟩; let cCode := wordToBijNat (encBMProg wv.prog)
      let ct := wv.coeff * (2 * 1 + 0 + 1 + 2) ^ wv.deg; let dt := (1 + 1) * wv.deg
      let c3 := 4 * (0 + ct + 1) ^ 2; let c2 := 4 * (cCode + c3 + 1) ^ 2; let cw := 4 * (1 + c2 + 1) ^ 2
      let dw := 2 * max 1 (2 * max 0 (2 * max 0 dt))
      refine ⟨2 * cw + (cw + 3) ^ (degsK 0) + 1, Nat.max dw ((dw + 1) * degsK 0), fun π x hev => ?_⟩
      obtain ⟨hkp, he⟩ := mkKP_run (degsK 0) RK V wv π x hev; obtain ⟨w, hwl, hRw⟩ := (hspecK _).mp hkp
      let n := sqPair4 π.length cCode (wordToBijNat []) (wv.coeff * ((pairWord π []).length + 1) ^ wv.deg)
      have ht_le : wv.coeff * ((pairWord π []).length + 1) ^ wv.deg ≤ ct * (π.length + 1) ^ dt := poly_comp_bound
        (pairWord_poly_bound (poly1 _) (by simp : ([] : Word).length ≤ 0 * _ ^ 0)) (Nat.le_refl _)
      have hn_le : n ≤ cw * (π.length + 1) ^ dw := sqPair_poly_bound (poly1 _) (sqPair_poly_bound (poly0 _ _)
          (sqPair_poly_bound (by simp [wordToBijNat, wordToNat] : wordToBijNat [] ≤ 0 * (π.length + 1) ^ 0) ht_le))
      rw [List.length_replicate] at hwl
      refine ⟨pairWord _ w, pairWord_poly_bound (by rw [padToSq4_length]; exact hn_le)
        (Nat.le_trans hwl (poly_plus_two_pow hn_le)), ?_⟩
      change U.eval _ = some x; rw [hUeval]; exact he w hwl hRw
    exact ⟨U, hsim, fun V => hsim (adviceFreePSOfClockedVerifier V)⟩
  · intro hP; have hRK : InBM_P (fun z => kpTallySoundLang (fstWord z)) :=
      (inBM_P_iff_corePolyTimeFn _).mpr (core_comp_pred ((inBM_P_iff_corePolyTimeFn _).mp hP) core_fst)
    have hsp0 : ∀ u, kpTallySoundLang u = true ↔ ∃ w, w.length ≤ (u.length + 2) ^ 0 ∧
        kpTallySoundLang (fstWord (pairWord u w)) = true := fun u =>
      ⟨fun h => ⟨[], by simp, by simpa using h⟩, fun ⟨_, _, h⟩ => by simpa using h⟩
    obtain ⟨U, hUeval⟩ := eval_mk_adviceFree (mkKPTransU 0 (fun z => kpTallySoundLang (fstWord z)))
      (mkKPTransU_fp 0 _ hRK) (mkKP_sound 0 _ hsp0) (mkKP_complete 0 _ hsp0)
    have hps : ∀ V : AdviceFreePS coSatWord, psPSimulates U.toSemantic V.toSemantic := fun V => by
      rcases V.trans_fp with ⟨wv⟩; refine ⟨fun π => pairWord (padToSq4 π (wordToBijNat (encBMProg wv.prog))
          (wordToBijNat []) (wv.coeff * ((pairWord π []).length + 1) ^ wv.deg)) [],
        (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pair (core_padToSq4_free _ wv.coeff wv.deg) (core_const [])),
        fun π x hev => ?_⟩
      obtain ⟨hkp, he⟩ := mkKP_run 0 (fun z => kpTallySoundLang (fstWord z)) V wv π x hev
      change U.eval _ = some x; rw [hUeval]; exact he [] (by simp) (by simpa using hkp)
    exact ⟨U, hps, fun V => hps (adviceFreePSOfClockedVerifier V)⟩
/-- **Repaired BKM09 Theorem 10 (`bkm09_thm10_repaired_advice_elim_implies_optimal_ps0`, `[BKM09-E3]`):**
Eliminating `1`-bit output or input advice on poly-bounded `coNP` proof systems yields an optimal `PS/0` for `TAUT`. -/
theorem bkm09_thm10_repaired_advice_elim_implies_optimal_ps0 :
    ((∀ {L : Word → Bool}, InBM_PiP 1 L → ∀ S : AdviceProofSystemFor L (fun _ => 1), S.PolyBounded →
        ∃ g : AdviceFreePS L, psSimulates g.toSemantic (selectorAdvicePSOfOutput S).toSemantic) →
      ∃ U : AdviceFreePS coSatWord, (∀ V : AdviceFreePS coSatWord, psSimulates U.toSemantic V.toSemantic) ∧
        (∀ V : CookReckhowVerifier, psSimulates U.toSemantic (adviceFreePSOfClockedVerifier V).toSemantic)) ∧
    ((∀ {L : Word → Bool}, InBM_PiP 1 L → ∀ f : InputAdvicePS L (fun _ => 1), f.toSemantic.IsPolyBounded →
        ∃ g : AdviceFreePS L, psSimulates g.toSemantic f.toSemantic) →
      ∃ U : AdviceFreePS coSatWord, (∀ V : AdviceFreePS coSatWord, psSimulates U.toSemantic V.toSemantic) ∧
        (∀ V : CookReckhowVerifier, psSimulates U.toSemantic (adviceFreePSOfClockedVerifier V).toSemantic)) := by
  have hps0_to_np : ∀ {L : Word → Bool} (g : AdviceFreePS L), g.toSemantic.IsPolyBounded → InBM_SigmaP 1 L := by
    rintro L g ⟨cg, dg, hgb⟩; have hV : InBM_P (fun z => encodeOptWord (g.trans (pairWord (sndWord z) [])) ==
        encodeOptWord (some (fstWord (fstWord z)))) := (inBM_P_iff_corePolyTimeFn _).mpr
      (core_eq (core_comp ((bmPartialPolyTimeFn_iff_core g.trans).mp g.trans_fp) (core_pair core_snd (core_const [])))
        (core_consBit_of (core_fst_of core_fst) true))
    exact (inNPWithAdvice_zero_iff_inBM_SigmaP1 L).mp ⟨_, cg, dg, fun _ => [], hV, fun _ => Nat.le_refl 0, fun x => by
      simp only [fstWord_pairWord, sndWord_pairWord, beq_iff_eq]
      exact ⟨fun hx => let ⟨π, hl, he⟩ := hgb x hx; ⟨π, hl, by
          change g.eval π = some x at he
          rw [eval_eq_trans, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (g.adv_len π.length))] at he
          exact congrArg encodeOptWord he⟩,
        fun ⟨π, _, he⟩ => g.sound π x (by
          rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (g.adv_len π.length))]
          exact encodeOptWord_inj he)⟩⟩
  refine ⟨fun helim => ?_, fun helim => ?_⟩
  · have hP1 : InPWithAdvice (fun _ => 1) kpTallySoundLang :=
      ⟨fun z => (fstWord z == List.replicate (fstWord z).length true) && (sndWord z == [true]),
       fun n => if kpTallySoundLang (List.replicate n true) then [true] else [],
       (inBM_P_iff_corePolyTimeFn _).mpr (core_andBool (core_eq core_fst (core_toUnary core_fst))
         (core_eq core_snd (core_const [true]))), fun _ => by dsimp only; split_ifs <;> simp, fun x => by
           simp only [fstWord_pairWord, sndWord_pairWord]; apply Bool.eq_iff_iff.mpr; refine ⟨fun hx => by
             have hun := BBS86.eq_replicate_true_of_all_true (kpTallySoundLang_isTally x hx); simp [← hun, hx],
             fun h => by
               simp only [Bool.and_eq_true, beq_iff_eq] at h
               by_cases hT : kpTallySoundLang (List.replicate x.length true) = true
               · rwa [h.1]
               · simp [hT] at h⟩⟩
    obtain ⟨S, hSpb⟩ := (bkm09_thm17_output_advice_iff_inNPWithAdvice _ _).mp (inPWithAdvice_implies_inNPWithAdvice hP1)
    obtain ⟨g, hsim⟩ := helim kpTallySoundLang_inCoNP S hSpb; exact bkm09_kp89_tally_coNP_in_NP_implies_optimal_ps0.1
      (hps0_to_np g (psSimulates_preserves_polyBounded hsim (selectorAdvicePSOfOutput_polyBounded hSpb)))
  · obtain ⟨f, hflin⟩ := bkm09_prop5_and_cors6_7_conp_ps1_and_pslog.2 kpTallySoundLang_isTally
    have hfpb : f.toSemantic.IsPolyBounded := ⟨1, 1, fun x hx => let ⟨π, hl, he⟩ := hflin x hx
      ⟨π, by simp only [Nat.one_mul, Nat.pow_one]; exact Nat.le_trans hl (Nat.le_succ _), he⟩⟩
    obtain ⟨g, hsim⟩ := helim kpTallySoundLang_inCoNP f hfpb
    exact bkm09_kp89_tally_coNP_in_NP_implies_optimal_ps0.1
      (hps0_to_np g (psSimulates_preserves_polyBounded hsim hfpb))
/-! ## Section 4: `NIC` (`Defs 11–12`), `[BKM09-E4b]`, and `Thms 15–19` -/
/-- Universal clocked nondeterministic program evaluator on descriptions `d = pairWord code param`. -/
def evalNICDesc (d inp : Word) (t : Nat) : Option Bool := evalBMCodeDecision (fstWord d) (pairWord (sndWord d) inp) t
/-- Empty description `[]` never halts with `some b` in `evalBMCodeDecision`. -/
theorem evalBMCodeDecision_nil (arg : Word) (t : Nat) : evalBMCodeDecision [] arg t = none := by
  have hrow : ∀ u : Word, lookupBMRowW u [] = [] := fun u => by
    dsimp only [lookupBMRowW]; have hfold : ∀ l : Word, l.foldl (fun rem _ => sndWord rem) [] = [] := fun l => by
      induction l with | nil => rfl | cons _ tl ih => simpa [show sndWord ([] : Word) = [] from rfl] using ih
    rw [hfold]; rfl
  have hcell : ∀ c : Word, lookupBMCellW c [] = [] := fun c => by
    dsimp only [lookupBMCellW]; rw [hrow]; split_ifs <;> rfl
  unfold evalBMCodeDecision; dsimp only; rw [hcell]; rfl
/-- Nondeterministic acceptance of `x` by description `d` within witness/step bound `t(|x|)`. -/
def NondetAccepts (d : Word) (t : Nat → Nat) (x : Word) : Prop :=
  ∃ w : Word, w.length ≤ t x.length ∧ evalNICDesc d (pairWord x w) (t x.length) = some true
/-- `L`-consistency of nondeterministic description `d` at time bound `t` (`Definition 11`). -/
def IsLConsistent (d : Word) (t : Nat → Nat) (L : Word → Bool) : Prop := ∀ y : Word, NondetAccepts d t y → L y = true
/-- **BKM09 Definition 11 (`nicLe`):** `nic^t(x : L) ≤ s` via `FK96.evalBMCodeDecision`. -/
def nicLe (L : Word → Bool) (t : Nat → Nat) (x : Word) (s : Nat) : Prop :=
  ∃ d : Word, d.length ≤ s ∧ IsLConsistent d t L ∧ (L x = true → NondetAccepts d t x)
/-- **BKM09 Definition 12 (`InNIC`):** `L ∈ NIC[s, t]`. -/
def InNIC (s t : Nat → Nat) (L : Word → Bool) : Prop := ∀ x : Word, nicLe L t x (s x.length)
/-- Logarithmic-size polynomial-time nondeterministic instance complexity `NIC[log, poly]`. -/
def InNICLogPoly (L : Word → Bool) : Prop := ∃ c ct dt : Nat, InNIC (kLogBound c) (fun n => ct * (n + 1) ^ dt) L
private theorem nic_false_witness (L : Word → Bool) (t : Nat → Nat) {x : Word} {s : Nat} (hx : L x ≠ true) :
    nicLe L t x s := ⟨[], Nat.zero_le _, (fun _ ⟨_, _, hev⟩ => by
  dsimp only [evalNICDesc] at hev
  rw [show fstWord ([] : Word) = [] from rfl, evalBMCodeDecision_nil] at hev; cases hev), fun h => absurd h hx⟩
/-- **`[BKM09-E4b]` Concrete Cubic-vs-Exponential Dominance Witness (`n^3 > 2^n` on `2..9`, `N₀(1,3) = 10`).** -/
theorem bkm09_e4b_cubic_dominance_witness :
    (List.range 8).all (fun i => decide ((i + 2) ^ 3 > 2 ^ (i + 2))) = true ∧ 10 ^ 3 ≤ 2 ^ 10 := by decide
/-- **`[BKM09-E4b]` General Exponential-over-Polynomial Threshold `N₀(c, d)`:**
For all `c, d : Nat`, there exists `N₀` such that `∀ n ≥ N₀, c * (n + 1) ^ d + 1 ≤ 2 ^ n`. -/
theorem bkm09_e4b_exists_pow_le_two_pow (c d : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → c * (n + 1) ^ d + 1 ≤ 2 ^ n := by
  have hstep : ∀ m : Nat, 4 * d ≤ m → (m + 2) ^ d ≤ 2 * m ^ d := fun m hm => by
    cases d with
    | zero => simp
    | succ d' =>
      have hinv : ∀ k ≤ d' + 1, (m + 2) ^ k * (2 * (d' + 1) - k) ≤ 2 * (d' + 1) * m ^ k := fun k => by
        induction k with | zero => intro _; simp | succ k ih =>
          intro hk; have h1 := ih (by omega)
          have h2 : (m + 2) * (2 * (d' + 1) - (k + 1)) ≤ (2 * (d' + 1) - k) * m := by
            have : 2 * (2 * (d' + 1) - (k + 1)) ≤ m := by omega
            rw [show 2 * (d' + 1) - k = (2 * (d' + 1) - (k + 1)) + 1 by omega]; nlinarith
          have h3 := Nat.mul_le_mul_left ((m + 2) ^ k) h2; have h4 := Nat.mul_le_mul_right m h1
          rw [Nat.pow_succ, Nat.pow_succ] at *; nlinarith
      have hfin := hinv (d' + 1) (Nat.le_refl _); rw [show 2 * (d' + 1) - (d' + 1) = d' + 1 by omega] at hfin; nlinarith
  let m₀ := 4 * d + 2; have h2k : ∀ k : Nat, (m₀ + 2 * k) ^ d ≤ 2 ^ k * m₀ ^ d := fun k => by
    induction k with | zero => simp | succ k ih =>
      have h1 : (m₀ + 2 * (k + 1)) ^ d ≤ 2 * (m₀ + 2 * k) ^ d := by
        rw [show m₀ + 2 * (k + 1) = (m₀ + 2 * k) + 2 by omega]; exact hstep _ (by dsimp only [m₀]; omega)
      rw [Nat.pow_succ]; nlinarith
  have hlin : ∀ k : Nat, k ≤ 2 ^ k := fun k => by
    induction k with | zero => simp | succ k ih => rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
  let K := 2 * (c * m₀ ^ d + 1); refine ⟨m₀ + 2 * K, fun n hn => ?_⟩; let k := (n - m₀) / 2
  have h1 := Nat.mul_le_mul_left c (Nat.le_trans (Nat.pow_le_pow_left
    (by dsimp only [k]; omega : n + 1 ≤ m₀ + 2 * (k + 1)) d) (h2k (k + 1)))
  have h2 := Nat.one_le_pow k 2 (by omega)
  have h3 := Nat.mul_le_mul_left (2 ^ k) (Nat.le_trans (show K ≤ k by dsimp only [k]; omega) (hlin k))
  have h4 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 2 * k ≤ n by dsimp only [k]; omega)
  rw [Nat.pow_succ] at h1; rw [← Nat.pow_add, ← two_mul] at h3; dsimp only [K] at h3; nlinarith
/-- Self-delimiting padded word `wordAtLen n i := 1^{n - 1 - |bin i|} ++ false :: bin i` (`parseUnary`-injective). -/
def wordAtLen (n i : Nat) : Word := List.replicate (n - (natToBinMin i).length - 1) true ++ false :: natToBinMin i
private theorem wordAtLen_inj {n i₁ i₂ : Nat} (h : wordAtLen n i₁ = wordAtLen n i₂) : i₁ = i₂ := by
  have hp := congrArg SATCertificate.parseUnary h; dsimp only [wordAtLen] at hp
  have h1 : ∀ a b, SATCertificate.parseUnary (List.replicate a true ++ false :: b) = some (a, b) := fun a b => by
    simpa [SATCertificate.unary, List.append_assoc] using SATCertificate.parseUnary_append a b
  rw [h1, h1, Option.some.injEq, Prod.mk.injEq] at hp; simpa using congrArg wordToNat hp.2
private theorem two_pow_pred_le_wordToNat :
    ∀ w : Word, w ≠ [] → w.getLast? = some true → 2 ^ (w.length - 1) ≤ wordToNat w
  | [], h, _ => absurd rfl h | [b], _, hl => by simp at hl; subst hl; decide
  | b :: b' :: tl, _, hl => by
    have ih := two_pow_pred_le_wordToNat (b' :: tl) (List.cons_ne_nil _ _) (by simpa using hl)
    rw [show (b' :: tl).length - 1 = tl.length from rfl] at ih
    change 2 ^ (tl.length + 1) ≤ (if b = true then 1 else 0) + 2 * wordToNat (b' :: tl)
    rw [Nat.pow_succ]; cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
/-- Minimal binary length `(natToBinMin i).length ≤ n` whenever `i < 2 ^ n`. -/
theorem natToBinMin_length_le_of_lt_two_pow {i n : Nat} (hi : i < 2 ^ n) : (natToBinMin i).length ≤ n := by
  have hd_le : ∀ l : Word, (dropLeadingFalse l).length ≤ l.length := fun l => by
    induction l with | nil => simp [dropLeadingFalse] | cons x xs ih => cases x <;> simp [dropLeadingFalse]; omega
  cases hw : natToBinMin i with
  | nil => simp
  | cons b tl =>
    have hrev : dropLeadingFalse (b :: tl).reverse = (b :: tl).reverse := by
      simpa [stripTrailingFalse] using congrArg List.reverse (show stripTrailingFalse (b :: tl) = b :: tl by
        rw [← hw]; exact (stripTrailingFalse_eq_natToBinMin_iff _ i).mpr (wordToNat_natToBinMin i).symm)
    have hlast : (b :: tl).getLast? = some true := by
      cases hr : (b :: tl).reverse with
      | nil => exact absurd (congrArg List.length hr) (by simp)
      | cons c cs => cases c with
        | false => rw [hr] at hrev; simp only [dropLeadingFalse] at hrev
                   have h1 := congrArg List.length hrev; have h2 := hd_le cs; simp only [List.length_cons] at h1; omega
        | true => rw [List.getLast?_eq_head?_reverse, hr]; rfl
    have h2 : 2 ^ ((b :: tl).length - 1) ≤ i := by
      have := two_pow_pred_le_wordToNat (b :: tl) (List.cons_ne_nil _ _) hlast
      rwa [show wordToNat (b :: tl) = i by rw [← hw, wordToNat_natToBinMin]] at this
    have hlt := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt h2 hi)
    simp only [List.length_cons] at hlt ⊢; omega
/-- **BKM09 Theorem 15(1) (`bkm09_thm15_1_not_nic_log_subset_np_poly_fixed`):**
For every constant `c : Nat`, there exists a language `A ∈ NIC[log, poly] \ NP / n^c`. -/
theorem bkm09_thm15_1_not_nic_log_subset_np_poly_fixed (c : Nat) :
    ∃ A : Word → Bool, InNICLogPoly A ∧ ¬InNPWithAdvice (fun n => n ^ c) A := by
  let chi (n : Nat) (a : Word) : Fin (n ^ c + 1) → Bool := fun j =>
    classicalDecide (∃ w : Word, w.length ≤ (sqUnpair4 n).2.1 * (n + 1) ^ (sqUnpair4 n).2.2.1 ∧
      evalBMCodeDecision (bijNatToWord (sqUnpair4 n).1) (pairWord (pairWord (wordAtLen n j.val) a) w)
        ((sqUnpair4 n).2.1 * ((pairWord (pairWord (wordAtLen n j.val) a) w).length + 1) ^ (sqUnpair4 n).2.2.1) =
          some true)
  have hex_diag : ∀ n : Nat, ∃ f : Fin (n ^ c + 1) → Bool,
      ∀ a ∈ ConstructiveKarpLipton.wordsUpTo (n ^ c), chi n a ≠ f := fun n => by
    let img : Finset (Fin (n ^ c + 1) → Bool) := ((ConstructiveKarpLipton.wordsUpTo (n ^ c)).map (chi n)).toFinset
    have hcard : img.card < Fintype.card (Fin (n ^ c + 1) → Bool) := by
      have h1 : img.card ≤ 2 ^ (n ^ c + 1) - 1 :=
        Nat.le_trans (List.toFinset_card_le _) (by rw [List.length_map, wordsUpTo_length_eq])
      have := Nat.one_le_pow (n ^ c + 1) 2 (by omega); rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; omega
    obtain ⟨f, hf⟩ : ∃ f, f ∉ img := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (s := (Finset.univ : Finset (Fin (n ^ c + 1) → Bool))) (fun x _ => hall x)
      rw [Finset.card_univ] at hle; omega
    exact ⟨f, fun a ha heq => hf (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, heq⟩))⟩
  choose fDiag hfDiag using hex_diag; let A : Word → Bool := fun x =>
    classicalDecide (∃ j : Fin (x.length ^ c + 1), x = wordAtLen x.length j.val ∧ fDiag x.length j = true)
  refine ⟨A, ?_, ?_⟩
  · let Pmatch : Word → Bool := fun u =>
      let par := fstWord u; let y := fstWord (sndWord u); let k := false :: sndWord par
      decide (y.length = wordToNat (fstWord par)) && decide (k.length ≤ y.length) &&
        (y == (List.replicate y.length true).drop k.length ++ k)
    have hPmatch : InBM_P Pmatch := (inBM_P_iff_corePolyTimeFn _).mpr (by
      have hy := core_fst_of core_snd; have hk := core_consBit_of (core_snd_of core_fst) false
      exact (core_andBool (core_andBool (core_comp_pred core_lenEqWordToNat (core_pair hy (core_fst_of core_fst)))
        (core_lenLe hk hy)) (core_eq hy (core_append (core_drop (core_toUnary hy) hk) hk))).of_eq fun _ => by
          simp only [Pmatch, fstWord_pairWord, sndWord_pairWord])
    rcases hPmatch with ⟨p, cp, kp, hp_spec⟩
    let Ck := 2 * (encBMProg p).length + 2 * (Nat.log2 3 + 1 + 4) + (Nat.log2 4 + c + 4) + 4
    let ct := cp * (2 * (3 * Ck) + (2 * 1 + 0 + 1) + 1 + 2) ^ kp; refine ⟨Ck, ct, kp, fun x => ?_⟩
    by_cases hx : A x = true
    · obtain ⟨j, hxj, hfj⟩ := (classicalDecide_eq_true_iff _).mp hx
      have hkl : (false :: natToBinMin j.val).length ≤ x.length := by
        have hlen := congrArg List.length hxj
        simp only [wordAtLen, List.length_append, List.length_replicate, List.length_cons] at hlen ⊢; omega
      let par := pairWord (natToBinMin x.length) (natToBinMin j.val); let d := pairWord (encBMProg p) par
      have hnb := natToBinMin_len_le_kLogBound (poly1 x.length)
      have hib := natToBinMin_len_le_kLogBound (show j.val ≤ 2 * (x.length + 1) ^ c by
        have := Nat.pow_le_pow_left (Nat.le_succ x.length) c; have := Nat.one_le_pow c (x.length + 1) (Nat.succ_pos _)
        linarith [j.2])
      have hd_len : d.length ≤ kLogBound Ck x.length := by
        dsimp only [d, par, kLogBound, Ck]; rw [pairWord_length, pairWord_length]
        dsimp only [kLogBound] at hnb hib; have := Nat.succ_pos (Nat.log2 (x.length + 2)); nlinarith
      have hcons : IsLConsistent d (fun n => ct * (n + 1) ^ kp) A := fun y ⟨w, _, hev⟩ => by
        dsimp only [evalNICDesc, d] at hev; rw [fstWord_pairWord, sndWord_pairWord] at hev
        have hpt : Pmatch (pairWord par (pairWord y w)) = true :=
          (evalBMCodeDecision_det hev (by rw [evalBMCodeDecision_encBMProg]; exact hp_spec _)).symm
        simp only [Pmatch, par, fstWord_pairWord, sndWord_pairWord, wordToNat_natToBinMin, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq, List.drop_replicate, List.length_cons] at hpt
        rwa [show y = x by rw [hpt.2, hpt.1.1, Nat.sub_add_eq]; exact hxj.symm]
      refine ⟨d, hd_len, hcons, fun _ => ⟨[], Nat.zero_le _, ?_⟩⟩
      have hpar_le := Nat.le_trans (show par.length ≤ d.length by simp [d, pairWord_length]; omega)
        (Nat.le_trans hd_len (kLogBound_le_lin Ck x.length))
      have hinp : (pairWord par (pairWord x [])).length + 1 ≤
          (2 * (3 * Ck) + (2 * 1 + 0 + 1) + 1 + 2) * (x.length + 1) ^ 1 := by
        have h0 : ([] : Word).length ≤ 0 * (x.length + 1) ^ 0 := by simp
        have hp2 := pairWord_poly_bound hpar_le (pairWord_poly_bound (poly1 _) h0)
        rw [show Nat.max 1 (Nat.max 1 0) = 1 by decide, Nat.pow_one] at hp2; rw [Nat.pow_one]; nlinarith
      have hfl : cp * ((pairWord par (pairWord x [])).length + 1) ^ kp ≤ ct * (x.length + 1) ^ kp := by
        have hp1 := Nat.pow_le_pow_left hinp kp; rw [Nat.mul_pow, Nat.pow_one] at hp1
        simpa [ct, Nat.mul_assoc] using Nat.mul_le_mul_left cp hp1
      have hpt : Pmatch (pairWord par (pairWord x [])) = true := by
        simp only [Pmatch, par, fstWord_pairWord, sndWord_pairWord, wordToNat_natToBinMin, decide_true, Bool.true_and,
          List.drop_replicate, List.length_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨by simpa using hkl, by rw [Nat.sub_add_eq]; exact hxj⟩
      dsimp only [evalNICDesc, d]; rw [fstWord_pairWord, sndWord_pairWord]
      exact evalBMCodeDecision_mono (by rw [evalBMCodeDecision_encBMProg, hp_spec, hpt]) hfl
    · exact nic_false_witness A _ hx
  · rintro ⟨V, cw, kw, adv, hV, hadv, hspec⟩
    let V' : Word → Bool := fun z => decide ((sndWord z).length ≤ cw * ((fstWord (fstWord z)).length + 1) ^ kw) && V z
    have hV' : InBM_P V' := (inBM_P_iff_corePolyTimeFn _).mpr ((core_andBool
      (core_lenLe core_snd (BogdanovTrevisanAMDerandCore.core_polyUnary cw kw (core_fst_of core_fst)))
      ((inBM_P_iff_corePolyTimeFn V).mp hV)).of_eq fun _ => by simp only [V', List.length_replicate])
    rcases hV' with ⟨p, cp, kp, hp_spec⟩; obtain ⟨N₀, hN₀⟩ := bkm09_e4b_exists_pow_le_two_pow 2 c
    let C := max cw cp; let K := max kw kp; let n := sqPair4 (wordToBijNat (encBMProg p)) C K (N₀ + 1)
    have hn_ge : N₀ + 1 ≤ n := fourth_le_sqPair4 ..; have hpow : n ^ c + 1 ≤ 2 ^ (n - 1) := by
      have h1 := hN₀ n (by omega); have h2 : n ^ c ≤ (n + 1) ^ c := Nat.pow_le_pow_left (Nat.le_succ n) c
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [show n = (n - 1) + 1 by omega]
                                           rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hne : chi n (adv n) ≠ fDiag n := hfDiag n (adv n) ((ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr (hadv n))
    obtain ⟨j, hj⟩ : ∃ j, chi n (adv n) j ≠ fDiag n j := by by_contra hall; push Not at hall; exact hne (funext hall)
    let x := wordAtLen n j.val; have hxl : x.length = n := by
      dsimp only [x, wordAtLen]; rw [List.length_append, List.length_replicate, List.length_cons]
      have := natToBinMin_length_le_of_lt_two_pow (Nat.lt_of_lt_of_le j.2 hpow); omega
    have hAx : A x = true ↔ fDiag n j = true := by
      rw [show A x = true ↔ ∃ j' : Fin (x.length ^ c + 1), x = wordAtLen x.length j'.val ∧ fDiag x.length j' = true from
        classicalDecide_eq_true_iff _]
      have hsub : ∀ (m : Nat) (hm : m = n),
          (∃ j' : Fin (m ^ c + 1), wordAtLen n j.val = wordAtLen m j'.val ∧ fDiag m j' = true) ↔
            fDiag n j = true := fun m hm => by
        subst hm; exact ⟨fun ⟨j', heq, hf⟩ => by rw [Fin.ext (wordAtLen_inj heq)]; exact hf, fun hf => ⟨j, rfl, hf⟩⟩
      exact hsub x.length hxl
    have hchi_iff : chi n (adv n) j = true ↔ A x = true := by
      dsimp only [chi]; rw [sqUnpair4_sqPair4, bijNatToWord_wordToBijNat, classicalDecide_eq_true_iff, hspec x, hxl]
      exact ⟨fun ⟨w, _, hev⟩ => by
          have hVt : V' (pairWord (pairWord x (adv n)) w) = true :=
            (evalBMCodeDecision_det hev (by rw [evalBMCodeDecision_encBMProg]; exact hp_spec _)).symm
          simp only [V', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq, hxl] at hVt
          exact ⟨w, hVt.1, hVt.2⟩,
        fun ⟨w, hwl, hVw⟩ => ⟨w, poly_dom hwl (le_max_left _ _) (le_max_left _ _), evalBMCodeDecision_mono (by
          rw [evalBMCodeDecision_encBMProg, hp_spec]; dsimp only [x] at hxl hVw
          simp only [V', fstWord_pairWord, sndWord_pairWord, hxl, hwl, decide_true, Bool.true_and, hVw])
          (poly_dom (Nat.le_refl _) (le_max_right _ _) (le_max_right _ _))⟩⟩
    exact hj (Bool.eq_iff_iff.mpr (hchi_iff.trans hAx))
/-- Unbounded singleton nondeterministic distinguishing predicate (`CND` anchor for `Theorem 15(2)`). -/
def IsSingletonDesc (d x : Word) : Prop :=
  ∀ y : Word, (∃ t : Nat, ∃ w : Word, evalNICDesc d (pairWord y w) t = some true) ↔ y = x
/-- **BKM09 Theorem 15(2) (`bkm09_thm15_2_not_p_lin_subset_nic_log`):**
There exists a language `A ∈ P / lin \ NIC[log, poly]`. -/
theorem bkm09_thm15_2_not_p_lin_subset_nic_log :
    ∃ A : Word → Bool, InPWithAdvice (fun n => n) A ∧ ¬InNICLogPoly A := by
  classical
  have hex_hard : ∀ n : Nat, 1 ≤ n → ∃ x : Word, x.length = n ∧
      ∀ d : Word, d.length < n → ¬IsSingletonDesc d x := fun n hn => by
    let ds := ConstructiveKarpLipton.wordsUpTo (n - 1)
    let pick (d : Word) : Word := if h : ∃ x : Word, IsSingletonDesc d x then Classical.choose h else []
    have hcard : (ds.map pick).length < (ConstructiveKarpLipton.wordsOfLen n).length := by
      rw [List.length_map, wordsUpTo_length_eq, ConstructiveKarpLipton.wordsOfLen_length, show n - 1 + 1 = n by omega]
      have := Nat.one_le_pow n 2 (by omega); omega
    obtain ⟨x, hxm, hxnot⟩ : ∃ x ∈ ConstructiveKarpLipton.wordsOfLen n, x ∉ ds.map pick := by
      by_contra hall; push Not at hall
      have := list_nodup_length_le_of_subset (ConstructiveKarpLipton.wordsOfLen_nodup n) hall; omega
    refine ⟨x, (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hxm, fun d hdl hs => ?_⟩; have hpk : pick d = x := by
      have hex : ∃ y, IsSingletonDesc d y := ⟨x, hs⟩
      dsimp only [pick]; simp only [hex, ↓reduceDIte]; exact (hs _).mp ((Classical.choose_spec hex _).mpr rfl)
    exact hxnot (List.mem_map.mpr ⟨d, (ConstructiveKarpLipton.mem_wordsUpTo_iff (n - 1) d).mpr (by omega), hpk⟩)
  let xStar (n : Nat) : Word := if h : 1 ≤ n then Classical.choose (hex_hard n h) else []
  have hxStar_spec : ∀ n, 1 ≤ n → (xStar n).length = n ∧ ∀ d, d.length < n → ¬IsSingletonDesc d (xStar n) :=
    fun n hn => by dsimp only [xStar]; simp only [hn, ↓reduceDIte]; exact Classical.choose_spec (hex_hard n hn)
  let A : Word → Bool := fun x => decide (1 ≤ x.length) && (x == xStar x.length)
  refine ⟨A, ⟨fun z => decide (1 ≤ (fstWord z).length) && (fstWord z == sndWord z), xStar,
      (inBM_P_iff_corePolyTimeFn _).mpr
        (core_andBool (core_lenLe (core_const [true]) core_fst) (core_eq core_fst core_snd)),
      fun n => by dsimp only [xStar]; split_ifs with h; exact le_of_eq (Classical.choose_spec (hex_hard n h)).1; simp,
      fun x => by simp [A, fstWord_pairWord, sndWord_pairWord]⟩, ?_⟩
  rintro ⟨c, ct, dt, hnic⟩; let Pwrap : Word → Bool := fun u =>
    let par := fstWord u; let y := fstWord (sndWord u); let w := sndWord (sndWord u)
    decide (y.length = wordToNat (fstWord par)) && decide ((fstWord w).length = wordToNat (fstWord (sndWord par))) &&
      decide ((sndWord w).length ≤ (fstWord w).length) &&
      (encodeOptBool (evalNICDesc (sndWord (sndWord par)) (pairWord y (sndWord w)) (fstWord w).length) == [true])
  have hPwrap : InBM_P Pwrap := (inBM_P_iff_corePolyTimeFn _).mpr (by
    have hd := core_snd_of (core_snd_of core_fst); have hy := core_fst_of core_snd
    have htU := core_fst_of (core_snd_of core_snd); have hw0 := core_snd_of (core_snd_of core_snd)
    have hev := core_evalBMCodeDecision_of_budget (core_fst_of hd) (core_pair (core_snd_of hd) (core_pair hy hw0)) htU
    exact (core_andBool (core_andBool (core_andBool
      (core_comp_pred core_lenEqWordToNat (core_pair hy (core_fst_of core_fst)))
      (core_comp_pred core_lenEqWordToNat (core_pair htU (core_fst_of (core_snd_of core_fst))))) (core_lenLe hw0 htU))
      (core_eq hev (core_const [true]))).of_eq fun _ => by
        simp only [Pwrap, evalNICDesc, fstWord_pairWord, sndWord_pairWord])
  rcases hPwrap with ⟨p, cp, kp, hp_spec⟩
  let K := 2 * (encBMProg p).length + 2 * (Nat.log2 3 + 1 + 4) + 2 * (Nat.log2 (ct + 2) + dt + 4) + c + 4
  obtain ⟨N₁, hN₁⟩ := bkm09_e4b_exists_pow_le_two_pow (4 ^ K) K; let m := max 1 N₁
  have hlog_m : kLogBound K m < m := by
    have hm := hN₁ m (le_max_right ..); have h2 : 2 ^ (kLogBound K m) ≤ 4 ^ K * (m + 1) ^ K := by
      dsimp only [kLogBound]; rw [Nat.mul_comm, Nat.pow_mul, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by have := two_pow_log2_le (m := m + 2) (by omega); rw [Nat.pow_succ]; omega) K
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt h2 (by omega))
  have hxm := hxStar_spec m (le_max_left 1 N₁); obtain ⟨d, hdl, hcons, hacc⟩ := hnic (xStar m)
  obtain ⟨w0, hw0l, hev0⟩ := hacc (by simp [A, hxm.1, show 1 ≤ m from le_max_left 1 N₁])
  let tVal := ct * (m + 1) ^ dt; let par := pairWord (natToBinMin m) (pairWord (natToBinMin tVal) d)
  let d' := pairWord (encBMProg p) par; have hd'_lt : d'.length < m := by
    have hmb := natToBinMin_len_le_kLogBound (poly1 m); have htb := natToBinMin_len_le_kLogBound (Nat.le_refl tVal)
    have hdl' : d.length ≤ kLogBound c m := by simpa [hxm.1] using hdl
    refine Nat.lt_of_le_of_lt (show d'.length ≤ kLogBound K m by
      dsimp only [d', par, kLogBound, K]; rw [pairWord_length, pairWord_length, pairWord_length]
      dsimp only [kLogBound] at hmb htb hdl'; have := Nat.succ_pos (Nat.log2 (m + 2)); nlinarith) hlog_m
  refine hxm.2 d' hd'_lt fun y => ⟨fun ⟨t, w, hev⟩ => ?_, fun hy => ?_⟩
  · dsimp only [evalNICDesc, d'] at hev; rw [fstWord_pairWord, sndWord_pairWord] at hev
    have hpt : Pwrap (pairWord par (pairWord y w)) = true :=
      (evalBMCodeDecision_det hev (by rw [evalBMCodeDecision_encBMProg]; exact hp_spec _)).symm
    simp only [Pwrap, par, fstWord_pairWord, sndWord_pairWord, wordToNat_natToBinMin,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpt
    have hAy := hcons y ⟨sndWord w, by simpa [hpt.1.1.1, tVal, ← hpt.1.1.2] using hpt.1.2,
      by simpa [hpt.1.1.1, tVal, ← hpt.1.1.2] using encodeOptBool_inj hpt.2⟩
    simp only [A, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hAy; rw [hAy.2, hpt.1.1.1]
  · subst hy; let w := pairWord (List.replicate tVal true) w0
    refine ⟨cp * ((pairWord par (pairWord (xStar m) w)).length + 1) ^ kp, w, ?_⟩
    dsimp only [evalNICDesc, d']; rw [fstWord_pairWord, sndWord_pairWord, evalBMCodeDecision_encBMProg, hp_spec]
    simp only [Pwrap, par, w, fstWord_pairWord, sndWord_pairWord, wordToNat_natToBinMin, List.length_replicate,
      hxm.1, decide_true, Bool.true_and, show w0.length ≤ tVal by simpa [hxm.1, tVal] using hw0l,
      show evalNICDesc d (pairWord (xStar m) w0) tVal = some true by simpa [hxm.1, tVal] using hev0,
      encodeOptBool, beq_self_eq_true]
/-- **BKM09 Theorem 18 (`bkm09_thm18_ps_poly_input_iff_output`):** Poly-bounded `PS/poly` with proof-length
advice ↔ poly-bounded `PS/poly` with output advice ↔ `L ∈ NP/poly`. -/
theorem bkm09_thm18_ps_poly_input_iff_output (L : Word → Bool) :
    (∃ ca da : Nat, ∃ f : InputAdvicePS L (fun n => ca * (n + 1) ^ da), f.toSemantic.IsPolyBounded) ↔
    InNPWithPolyAdvice L := by
  refine ⟨fun ⟨ca, da, f, cp, dp, hfpb⟩ => ?_, fun ⟨ca, da, hnp⟩ => ?_⟩
  · let adv (n : Nat) : Word := encodeWordList ((List.range (cp * (n + 1) ^ dp + 1)).map f.adv)
    let V : Word → Bool := fun z => decide ((sndWord z).length ≤ cp * ((fstWord (fstWord z)).length + 1) ^ dp) &&
      (encodeOptWord (f.trans (pairWord (sndWord z) (lookupBMRowW (List.replicate (sndWord z).length true)
        (sndWord (fstWord z))))) == encodeOptWord (some (fstWord (fstWord z))))
    have hV : InBM_P V := (inBM_P_iff_corePolyTimeFn _).mpr ((core_andBool
      (core_lenLe core_snd (BogdanovTrevisanAMDerandCore.core_polyUnary cp dp (core_fst_of core_fst)))
      (core_eq (core_comp ((bmPartialPolyTimeFn_iff_core f.trans).mp f.trans_fp) (core_pair core_snd
        (core_comp core_lookupBMRowW_pub (core_pair (core_toUnary core_snd) (core_snd_of core_fst)))))
        (core_consBit_of (core_fst_of core_fst) true))).of_eq fun _ => by
          simp only [V, List.length_replicate, encodeOptWord, fstWord_pairWord, sndWord_pairWord])
    have hadv_len : ∀ n, (adv n).length ≤ (cp + 1) * (2 * (ca * (cp + 2) ^ da) + 2) * (n + 1) ^ (dp + (dp + 1) * da) :=
      fun n => encodeWordList_poly_bound (hm := by
        simp only [List.length_map, List.length_range]; have := Nat.one_le_pow dp (n + 1) (Nat.succ_pos _)
        rw [Nat.add_mul]; nlinarith) fun u hu => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hm
          exact poly_comp_bound (show m ≤ cp * (n + 1) ^ dp by omega) (f.adv_len m)
    refine ⟨_, _, V, cp, dp, adv, hV, hadv_len, fun x => ?_⟩
    simp only [V, adv, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨fun hx => let ⟨π, hπl, hev⟩ := hfpb x hx; ⟨π, hπl, hπl, ?_⟩, fun ⟨π, _, hπl, heq⟩ => ?_⟩
    · rw [lookupBMRowW_encodeWordList (by simp; omega)]; simp only [List.getElem_map, List.getElem_range]
      exact congrArg encodeOptWord hev
    · rw [lookupBMRowW_encodeWordList (by simp; omega)] at heq; simp only [List.getElem_map, List.getElem_range] at heq
      exact f.sound π x (encodeOptWord_inj heq)
  · obtain ⟨S, hSpb⟩ := (bkm09_thm17_output_advice_iff_inNPWithAdvice L _).mp hnp
    obtain ⟨f', hf_peq⟩ := bkm09_prop3_selector_to_input_advice_pequiv
      (fun h => Nat.mul_le_mul_left ca (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) da)) (selectorAdvicePSOfOutput S)
    exact ⟨ca, da, f', psSimulates_preserves_polyBounded
      (psPSimulates_imp_psSimulates hf_peq.1) (selectorAdvicePSOfOutput_polyBounded hSpb)⟩
/-- **BKM09 Theorem 19 (`bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly`) & General `PS/k → NIC`:**
Poly-bounded `PS/1` ↔ poly-bounded `PS/log` ↔ `NIC[log, poly]`, plus general `PS/k → NIC[O(log n) + k(p(n)), poly]`. -/
theorem bkm09_thm19_ps1_iff_pslog_iff_nic_log_poly (L : Word → Bool) :
    ((∃ f : InputAdvicePS L (fun _ => 1), f.toSemantic.IsPolyBounded) ↔
     (∃ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), f.toSemantic.IsPolyBounded)) ∧
    ((∃ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), f.toSemantic.IsPolyBounded) ↔ InNICLogPoly L) ∧
    (∀ {k : Nat → Nat}, (∀ {m n}, m ≤ n → k m ≤ k n) → (∃ ck dk, ∀ n, k n ≤ ck * (n + 1) ^ dk) →
      ∀ (f : InputAdvicePS L k), f.toSemantic.IsPolyBounded → ∃ (C cp dp ct dt : Nat),
        InNIC (fun n => kLogBound C n + k (cp * (n + 1) ^ dp)) (fun n => ct * (n + 1) ^ dt) L) := by
  have hgen : ∀ {k : Nat → Nat}, (∀ {m n}, m ≤ n → k m ≤ k n) → (∃ ck dk, ∀ n, k n ≤ ck * (n + 1) ^ dk) →
      ∀ (f : InputAdvicePS L k), f.toSemantic.IsPolyBounded → ∃ (C cp dp ct dt : Nat),
        InNIC (fun n => kLogBound C n + k (cp * (n + 1) ^ dp)) (fun n => ct * (n + 1) ^ dt) L := by
    rintro k hmono ⟨ck, dk, hkpoly⟩ f ⟨cp, dp, hfpb⟩; let Psim : Word → Bool := fun u =>
      decide ((fstWord (sndWord u)).length = wordToNat (fstWord (fstWord u))) &&
        decide ((sndWord (sndWord u)).length = wordToNat (fstWord (sndWord (fstWord u)))) &&
        (encodeOptWord (f.trans (pairWord (sndWord (sndWord u)) (sndWord (sndWord (fstWord u))))) ==
          encodeOptWord (some (fstWord (sndWord u))))
    have hPsim : InBM_P Psim := (inBM_P_iff_corePolyTimeFn _).mpr ((core_andBool (core_andBool
      (core_comp_pred core_lenEqWordToNat (core_pair (core_fst_of core_snd) (core_fst_of core_fst)))
      (core_comp_pred core_lenEqWordToNat (core_pair (core_snd_of core_snd) (core_fst_of (core_snd_of core_fst)))))
      (core_eq (core_comp ((bmPartialPolyTimeFn_iff_core f.trans).mp f.trans_fp)
        (core_pair (core_snd_of core_snd) (core_snd_of (core_snd_of core_fst))))
        (core_consBit_of (core_fst_of core_snd) true))).of_eq fun _ => by
          simp only [Psim, fstWord_pairWord, sndWord_pairWord, encodeOptWord])
    rcases hPsim with ⟨p, cP, kP, hp_spec⟩
    let C := 2 * (encBMProg p).length + 2 * (Nat.log2 3 + 1 + 4) + 2 * (Nat.log2 (cp + 2) + dp + 4) + 4
    let ca := ck * (cp + 2) ^ dk; let da := (dp + 1) * dk; let cpar := 3 * C + ca; let dpar := max 1 da
    let cu := 2 * cpar + (2 * 1 + cp + 1) + 1; let du := Nat.max dpar (Nat.max 1 dp)
    let ct := max cp (cP * (cu + 1) ^ kP); let dt := max dp (du * kP); refine ⟨C, cp, dp, ct, dt, fun x => ?_⟩
    by_cases hx : L x = true
    · obtain ⟨π, hπl, hev⟩ := hfpb x hx
      let par := pairWord (natToBinMin x.length) (pairWord (natToBinMin π.length) (f.adv π.length))
      let d := pairWord (encBMProg p) par; have hnb := natToBinMin_len_le_kLogBound (poly1 x.length)
      have hmb := natToBinMin_len_le_kLogBound hπl
      have hal : (f.adv π.length).length ≤ k (cp * (x.length + 1) ^ dp) := Nat.le_trans (f.adv_len π.length) (hmono hπl)
      have hd_len : d.length ≤ kLogBound C x.length + k (cp * (x.length + 1) ^ dp) := by
        dsimp only [d, par, kLogBound, C]; rw [pairWord_length, pairWord_length, pairWord_length]
        dsimp only [kLogBound] at hnb hmb; have := Nat.succ_pos (Nat.log2 (x.length + 2)); nlinarith
      have hcons : IsLConsistent d (fun n => ct * (n + 1) ^ dt) L := fun y ⟨π', _, hev'⟩ => by
        dsimp only [evalNICDesc, d] at hev'; rw [fstWord_pairWord, sndWord_pairWord] at hev'
        have hpt : Psim (pairWord par (pairWord y π')) = true :=
          (evalBMCodeDecision_det hev' (by rw [evalBMCodeDecision_encBMProg]; exact hp_spec _)).symm
        simp only [Psim, par, fstWord_pairWord, sndWord_pairWord, wordToNat_natToBinMin,
          Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpt
        exact f.sound π' y (by rw [hpt.1.2]; exact encodeOptWord_inj hpt.2)
      refine ⟨d, hd_len, hcons, fun _ => ?_⟩; have hpar_le : par.length ≤ cpar * (x.length + 1) ^ dpar := by
        have hA := poly_dom (kLogBound_le_lin C x.length) (Nat.le_refl _) (le_max_left 1 da)
        have hB := poly_dom (poly_comp_bound (Nat.le_refl _) (hkpoly (cp * (x.length + 1) ^ dp)))
          (Nat.le_refl _) (le_max_right 1 da)
        have h1 : par.length ≤ kLogBound C x.length + k (cp * (x.length + 1) ^ dp) :=
          Nat.le_trans (by simp [d, pairWord_length]; omega) hd_len
        dsimp only [cpar, ca, dpar]; rw [Nat.add_mul]; omega
      have hinp_le : (pairWord par (pairWord x π)).length + 1 ≤ (cu + 1) * (x.length + 1) ^ du := by
        have hp2 := pairWord_poly_bound hpar_le (pairWord_poly_bound (poly1 x.length) hπl)
        have := Nat.one_le_pow du (x.length + 1) (Nat.succ_pos _); dsimp only [cu, du]; rw [Nat.add_mul]; nlinarith
      have hfl : cP * ((pairWord par (pairWord x π)).length + 1) ^ kP ≤ ct * (x.length + 1) ^ dt := by
        have hp1 := Nat.pow_le_pow_left hinp_le kP; rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
        exact poly_dom (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left cP hp1) (le_max_right _ _) (le_max_right _ _)
      have hev' : f.trans (pairWord π (f.adv π.length)) = some x := hev
      refine ⟨π, poly_dom hπl (le_max_left _ _) (le_max_left _ _), ?_⟩
      dsimp only [evalNICDesc, d]; rw [fstWord_pairWord, sndWord_pairWord]; exact evalBMCodeDecision_mono (by
        rw [evalBMCodeDecision_encBMProg, hp_spec]; simp [Psim, par, wordToNat_natToBinMin, hev']) hfl
    · exact nic_false_witness L _ hx
  have h1_to_2 : (∃ f : InputAdvicePS L (fun _ => 1), f.toSemantic.IsPolyBounded) →
      (∃ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), f.toSemantic.IsPolyBounded) := fun ⟨f, cf, df, hpb⟩ =>
    ⟨1, mkSel1 f, cf, df, fun x hx => let ⟨π, hl, he⟩ := hpb x hx; ⟨π, hl, by
      have he' : f.trans (pairWord π (f.adv π.length)) = some x := he
      simpa [SelectorAdvicePS.toSemantic, SelectorAdvicePS.eval, mkSel1, List.length_replicate] using he'⟩⟩
  have h3_to_1 : InNICLogPoly L → ∃ f : InputAdvicePS L (fun _ => 1), f.toSemantic.IsPolyBounded := by
    rintro ⟨c, ct, dt, hnic⟩; let IsNICSlice (d : Word) (xLen tVal : Nat) : Prop :=
      ∀ y w : Word, y.length = xLen → w.length ≤ tVal → evalNICDesc d (pairWord y w) tVal = some true → L y = true
    let adv (n : Nat) : Word :=
      if classicalDecide (IsNICSlice (bijNatToWord (sqUnpair4 n).2.1) (sqUnpair4 n).2.2.1 (sqUnpair4 n).2.2.2)
      then [true] else []
    let trans : Word → Option Word := fun z =>
      let π' := fstWord z; let u := sqUnpair4Unary π'; let xw := π'.take (fstWord u).length
      if (sndWord z == [true]) && decide ((fstWord u).length ≤ π'.length) &&
          decide ((fstWord xw).length = (fstWord (sndWord (sndWord u))).length) &&
          decide ((sndWord xw).length ≤ (sndWord (sndWord (sndWord u))).length) &&
          (encodeOptBool (evalNICDesc (decodeIdxWord (true :: fstWord (sndWord u))) (pairWord (fstWord xw) (sndWord xw))
            (sndWord (sndWord (sndWord u))).length) == [true])
      then some (fstWord xw) else none
    have htrans_fp : BMPartialPolyTimeFn trans := by
      have hu := core_comp core_sqUnpair4Unary core_fst; have hxw := core_take core_fst (core_fst_of hu)
      have hx := core_fst_of hxw; have hw := core_snd_of hxw
      have hd := core_comp core_decodeIdxWord (core_consBit_of (core_fst_of (core_snd_of hu)) true)
      have htU := core_snd_of (core_snd_of (core_snd_of hu))
      have hev := core_evalBMCodeDecision_of_budget (core_fst_of hd) (core_pair (core_snd_of hd) (core_pair hx hw)) htU
      exact bmPartialPolyTimeFn_guard ((inBM_P_iff_corePolyTimeFn _).mpr ((core_andBool (core_andBool (core_andBool
        (core_andBool (core_eq core_snd (core_const [true])) (core_lenLe (core_fst_of hu) core_fst))
        (core_lenEq hx (core_fst_of (core_snd_of (core_snd_of hu))))) (core_lenLe hw htU))
        (core_eq hev (core_const [true]))).of_eq fun _ => by simp only [evalNICDesc]))
        (bmPartialPolyTimeFn_some ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hx))
    let c1 := 2 * 1 + ct + 1; let d1 := Nat.max 1 dt; let c3 := 4 * (1 + ct + 1) ^ 2; let d3 := 2 * max 1 dt
    let c4 := 4 * (2 * 4 ^ c + c3 + 1) ^ 2; let d4 := 2 * max c d3; have hrun : ∀ x : Word, L x = true → ∃ π' : Word,
        π'.length ≤ 4 * (c1 + c4 + 1) ^ 2 * (x.length + 1) ^ (2 * max d1 d4) ∧
          trans (pairWord π' (adv π'.length)) = some x := fun x hx => by
      obtain ⟨d, hdl, hcons, hacc⟩ := hnic x; obtain ⟨w, hwl, hev⟩ := hacc hx
      let xw := pairWord x w; let tVal := ct * (x.length + 1) ^ dt; let π' := padToSq4 xw (wordToBijNat d) x.length tVal
      have hS : IsNICSlice d x.length tVal := fun y w' hyl hw'l hev' =>
        hcons y ⟨w', by simpa [hyl, tVal] using hw'l, by simpa [hyl, tVal] using hev'⟩
      have hadv : adv π'.length = [true] := by
        dsimp only [adv, π']; rw [padToSq4_length, sqUnpair4_sqPair4, bijNatToWord_wordToBijNat]; simp [hS]
      have hdb : wordToBijNat d ≤ (2 * 4 ^ c) * (x.length + 1) ^ c := Nat.le_trans
        (Nat.le_of_lt (wordToBijNat_lt_two_pow d)) (Nat.le_trans (Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add_right hdl 1)) (two_pow_kLogBound_succ_le c x.length))
      refine ⟨π', ?_, ?_⟩
      · rw [padToSq4_length]; exact sqPair_poly_bound (pairWord_poly_bound (poly1 _) hwl)
          (sqPair_poly_bound hdb (sqPair_poly_bound (poly1 _) (Nat.le_refl tVal)))
      · rw [hadv]; dsimp only [trans]
        simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, sqUnpair4Unary_eq, π', padToSq4_length,
          sqUnpair4_sqPair4, List.length_replicate, fst_le_sqPair4, decide_true, Bool.and_true, padToSq4_take,
          decodeIdxWord_cons_rep, bijNatToWord_wordToBijNat, xw, Bool.true_and]
        have hwl' : w.length ≤ tVal := hwl; have hev' : evalNICDesc d (pairWord x w) tVal = some true := hev
        simp only [hwl', hev', encodeOptBool, decide_true, Bool.true_and, beq_self_eq_true, ↓reduceIte]
    exact ⟨{ trans := trans, trans_fp := htrans_fp, adv := adv,
             adv_len := fun _ => by dsimp only [adv]; split_ifs <;> simp
             sound := fun π' x h => by
               dsimp only [trans] at h; simp only [fstWord_pairWord, sndWord_pairWord, sqUnpair4Unary_eq,
                 List.length_replicate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, decodeIdxWord_cons_rep] at h
               split_ifs at h with hc
               · cases h; exact (of_ite_classicalDecide hc.1.1.1.1) _ _ hc.1.1.2 hc.1.2 (encodeOptBool_inj hc.2)
             complete := fun x hx => let ⟨π', _, he⟩ := hrun x hx; ⟨π', he⟩ }, _, _, fun x hx => hrun x hx⟩
  have h2_to_3 : (∃ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), f.toSemantic.IsPolyBounded) → InNICLogPoly L := by
    rintro ⟨c, f, hpb⟩
    obtain ⟨f', hf_peq⟩ := bkm09_prop3_selector_to_input_advice_pequiv (fun h => kLogBound_mono c h) f
    obtain ⟨C, cp, dp, ct, dt, hnic⟩ := hgen (fun h => kLogBound_mono c h) ⟨3 * c, 1, kLogBound_le_lin c⟩ f'
      (psSimulates_preserves_polyBounded (psPSimulates_imp_psSimulates hf_peq.1) hpb)
    refine ⟨C + c * (Nat.log2 (cp + 2) + dp + 4), ct, dt, fun x => ?_⟩; obtain ⟨d, hdl, hcons, hacc⟩ := hnic x
    have hk_le : kLogBound c (cp * (x.length + 1) ^ dp) ≤ kLogBound (c * (Nat.log2 (cp + 2) + dp + 4)) x.length := by
      dsimp only [kLogBound]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c (log2_poly_plus_two_le cp dp x.length)
    exact ⟨d, Nat.le_trans hdl (by dsimp only [kLogBound] at hk_le ⊢; linarith), hcons, hacc⟩
  exact ⟨⟨h1_to_2, fun h2 => h3_to_1 (h2_to_3 h2)⟩, ⟨h2_to_3, fun h3 => h1_to_2 (h3_to_1 h3)⟩, hgen⟩
end PNP.BKM09OptimalAdviceAndNICCharTheorem
