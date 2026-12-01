import PNP.BogdanovTrevisanAMDerandCore
import PNP.PolyTimeTransducerBridge

/-!
# Yap (1983) Third-Level Polynomial Hierarchy Collapse under `SAT ∈ coNP/poly`

This module formalizes Yap's (1983) theorem that if `SAT` (`SATCertificate.satWord`) belongs to
`coNP/poly` (`InCoNPPoly`), then the clocked third level of the polynomial hierarchy collapses:
`InBM_Pi3 L → InBM_Sigma3 L` (and symmetrically `InBM_Sigma3 = InBM_Pi3`):

1. **Clocked `Π₃^p` Complexity Class (`InBM_Pi3`):**
   - Defines `InBM_Pi3` as the exact dual `∀ u ∃ v ∀ w` alternation class over `bmTuple4 x u v w`
     matching `ClockedAlternationCore.InBM_Sigma3`, together with its total `InBM_P` quantifier
     normal form `InBM_Pi3_quant` and complement dualities with `InBM_Sigma3`.
2. **`CorePolyTimeFn` Formula Evaluator (`evalFormulaWord`):**
   - Implements single-pass tokenization (`tokenizeW`) and RPN evaluation (`rpnLoopW`) over
     `Word` assignments `w`, proving `evalFormulaWord xs w` agrees unconditionally with
     `SATCertificate.evalFormulaNat xs (wordToNat w)`.
3. **Exact-Length `satWord`-Preserving Padding (`padSatFormula`):**
   - Lifts free variable indices (`liftVars`) and prepends `M - φ.length` unary `true` bits via
     `dropUnary`, hitting exact bit-length `M` on any `encodeFormula f` of length `≤ M` while
     preserving `SATCertificate.satWord`.
4. **Yap Collapse Theorem (`satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3`):**
   - Compiles the inner `coNP` witness condition `∀ w ≤ W(|x|), p(x, u, v, w) = some true`
     into fixed polynomial-size Cook–Levin formulas `bmTableauWord`, pads them to uniform length
     `M(|x|)`, guesses `a' = adv (M(|x|))` in `∃ u'`, merges both the bounded-formula soundness
     gate `∀ (φ, y, w)` and the simulation check `∀ u` into the universal quantifier `∀ v'`,
     and verifies `∃ w'` in `CorePolyTimeFn` / `ClockedAlternationCore.InBM_P`.
-/

set_option autoImplicit false

namespace PNP.YapThirdLevelCollapseCore

open PNP.SATCertificate hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinaryBlock
open PNP.OptimalProofSystems
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationCookLevin
open PNP.ClockedAlternationSelfReduce
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.BogdanovTrevisanAMDerandCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList length_le_encodeWordList)
open PNP.ImpagliazzoFiveWorldsCore (dropUnary dropUnary_eq core_dropUnary
  unaryLe unaryLe_eq core_unaryLe core_unaryId)

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Clocked `Π₃^p` (`InBM_Pi3`), Normal Forms, and `CorePolyTimeFn` Combinators -/

/-- Genuine clocked `BinaryMachine` third-level co-alternation class `Π₃^p` (`∀ u ∃ v ∀ w`) on
`bmTuple4 x u v w` packets clocked in `ct * (|pkt| + 2) ^ kt`. -/
def InBM_Pi3 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c₁ k₁ c₂ k₂ c₃ k₃ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ w : Word, w.length ≤ c₃ * (x.length + 1) ^ k₃ →
            let pkt := bmTuple4 x u v w
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true

/-- Total polynomial-time verifier formulation of `InBM_Pi3`: existential predicate `V` in
`ClockedAlternationCore.InBM_P` evaluated directly on `bmTuple4 x u v w`. -/
def InBM_Pi3_quant (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (c₁ k₁ c₂ k₂ c₃ k₃ : Nat),
    ClockedAlternationCore.InBM_P V ∧
      ∀ x : Word, L x = true ↔
        ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
          ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
            ∀ w : Word, w.length ≤ c₃ * (x.length + 1) ^ k₃ →
              V (bmTuple4 x u v w) = true

/-- Total polynomial-time verifier formulation of `InBM_Sigma3`. -/
def InBM_Sigma3_quant (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (c₁ k₁ c₂ k₂ c₃ k₃ : Nat),
    ClockedAlternationCore.InBM_P V ∧
      ∀ x : Word, L x = true ↔
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
            ∃ w : Word, w.length ≤ c₃ * (x.length + 1) ^ k₃ ∧
              V (bmTuple4 x u v w) = true

/-- Head bit defaulting to `false`, closed under `CorePolyTimeFn`. -/
theorem core_headD_false {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_iteBool (core_isNil_of hf) (core_const [false]) (core_comp core_headBit hf)).of_eq
    fun u => by
      cases f u <;> rfl

/-- `isPairWord` is closed under `CorePolyTimeFn`. -/
theorem core_isPairWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isPairWord (f u)]) :=
  (core_eq (core_pair (core_fst_of hf) (core_snd_of hf)) hf).of_eq fun u => by
    simp [isPairWord]

/-- `bmTuple3` is closed under `CorePolyTimeFn`. -/
theorem core_bmTuple3 {f g h : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) (hh : CorePolyTimeFn h) :
    CorePolyTimeFn (fun z => bmTuple3 (f z) (g z) (h z)) :=
  core_pair hf (core_pair hg hh)

/-- `bmTuple4` is closed under `CorePolyTimeFn`. -/
theorem core_bmTuple4 {f g h k : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) (hh : CorePolyTimeFn h)
    (hk : CorePolyTimeFn k) :
    CorePolyTimeFn (fun z => bmTuple4 (f z) (g z) (h z) (k z)) :=
  core_pair hf (core_bmTuple3 hg hh hk)

/-- Equivalence between `InBM_Pi3 L` and `InBM_Pi3_quant L`. -/
theorem inBM_Pi3_iff_quant (L : Word → Bool) :
    InBM_Pi3 L ↔ InBM_Pi3_quant L := by
  constructor
  · rintro ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, hspec⟩
    refine ⟨fun pkt => bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true,
      c₁, k₁, c₂, k₂, c₃, k₃, bmEvaluate_eq_true_inP p ct kt, fun x => ?_⟩
    rw [hspec x]
    simp only [beq_iff_eq]
  · rintro ⟨V, c₁, k₁, c₂, k₂, c₃, k₃, ⟨p, ct, kt, hp⟩, hspec⟩
    refine ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, fun x => ?_⟩
    rw [hspec x]
    simp only [hp, Option.some.injEq]

/-- Equivalence between `ClockedAlternationCore.InBM_Sigma3 L` and `InBM_Sigma3_quant L`. -/
theorem inBM_Sigma3_iff_quant (L : Word → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ InBM_Sigma3_quant L := by
  constructor
  · rintro ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, hspec⟩
    refine ⟨fun pkt => bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true,
      c₁, k₁, c₂, k₂, c₃, k₃, bmEvaluate_eq_true_inP p ct kt, fun x => ?_⟩
    rw [hspec x]
    simp only [beq_iff_eq]
  · rintro ⟨V, c₁, k₁, c₂, k₂, c₃, k₃, ⟨p, ct, kt, hp⟩, hspec⟩
    refine ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, fun x => ?_⟩
    rw [hspec x]
    simp only [hp, Option.some.injEq]

/-- Complement duality: `InBM_Pi3 (fun x => !L x) ↔ InBM_Sigma3 L`. -/
theorem inBM_Pi3_comp_iff_inBM_Sigma3 (L : Word → Bool) :
    InBM_Pi3 (fun x => !L x) ↔ ClockedAlternationCore.InBM_Sigma3 L := by
  rw [inBM_Pi3_iff_quant, inBM_Sigma3_iff_quant]
  constructor
  · rintro ⟨V, c₁, k₁, c₂, k₂, c₃, k₃, hV, hspec⟩
    have hc : CorePolyTimeFn (fun pkt => [V pkt]) :=
      (inBM_P_iff_corePolyTimeFn_singleton V).mp
        ((inBM_P_iff_clockedInBM_P V).mpr hV)
    have hVc : ClockedAlternationCore.InBM_P (fun pkt => !V pkt) :=
      (inBM_P_iff_clockedInBM_P _).mp
        ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_notBit hc))
    refine ⟨fun pkt => !V pkt, c₁, k₁, c₂, k₂, c₃, k₃, hVc, fun x => ?_⟩
    have hnot : L x = true ↔ ¬ ((!L x) = true) := by cases L x <;> decide
    rw [hnot, hspec x]
    constructor
    · intro h
      by_contra hcon
      apply h
      intro u hu
      by_contra hv
      apply hcon
      refine ⟨u, hu, fun v hvb => ?_⟩
      by_contra hw
      apply hv
      refine ⟨v, hvb, fun w hwb => ?_⟩
      by_contra hVfalse
      apply hw
      refine ⟨w, hwb, ?_⟩
      cases hval : V (bmTuple4 x u v w) <;> simp_all
    · rintro ⟨u, hu, hv⟩ hfa
      obtain ⟨v, hvb, hw⟩ := hfa u hu
      obtain ⟨w, hwb, hVf⟩ := hv v hvb
      have hVt := hw w hwb
      dsimp only at hVf hVt
      rw [hVt] at hVf
      cases hVf
  · rintro ⟨V, c₁, k₁, c₂, k₂, c₃, k₃, hV, hspec⟩
    have hc : CorePolyTimeFn (fun pkt => [V pkt]) :=
      (inBM_P_iff_corePolyTimeFn_singleton V).mp
        ((inBM_P_iff_clockedInBM_P V).mpr hV)
    have hVc : ClockedAlternationCore.InBM_P (fun pkt => !V pkt) :=
      (inBM_P_iff_clockedInBM_P _).mp
        ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_notBit hc))
    refine ⟨fun pkt => !V pkt, c₁, k₁, c₂, k₂, c₃, k₃, hVc, fun x => ?_⟩
    have hnot : (!L x) = true ↔ ¬ (L x = true) := by cases L x <;> decide
    rw [hnot, hspec x]
    constructor
    · intro h u hu
      by_contra hv
      apply h
      refine ⟨u, hu, fun v hvb => ?_⟩
      by_contra hw
      apply hv
      refine ⟨v, hvb, fun w hwb => ?_⟩
      by_contra hVf
      apply hw
      refine ⟨w, hwb, ?_⟩
      cases hval : V (bmTuple4 x u v w) <;> simp_all
    · intro hfa ⟨u, hu, hv⟩
      obtain ⟨v, hvb, hw⟩ := hfa u hu
      obtain ⟨w, hwb, hVf⟩ := hv v hvb
      have hVt := hw w hwb
      dsimp only at hVf hVt
      rw [hVf] at hVt
      cases hVt

/-- Complement duality: `InBM_Sigma3 (fun x => !L x) ↔ InBM_Pi3 L`. -/
theorem inBM_Sigma3_comp_iff_inBM_Pi3 (L : Word → Bool) :
    ClockedAlternationCore.InBM_Sigma3 (fun x => !L x) ↔ InBM_Pi3 L := by
  have h := inBM_Pi3_comp_iff_inBM_Sigma3 (fun x => !L x)
  have hnn : (fun x => !(!L x)) = L := funext fun x => Bool.not_not (L x)
  rw [hnn] at h
  exact h.symm

/-! ## Section 2: `CorePolyTimeFn` SAT Formula Evaluator (`evalFormulaWord`) -/

/-- Interpret a finite bit list `w : Word` (LSB first) as a bitmask `Nat`. -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

/-- Bit `k` of `wordToNat w` matches `w.getD k false`. -/
theorem wordToNat_testBit (w : Word) (k : Nat) :
    (wordToNat w).testBit k = w.getD k false := by
  induction w generalizing k with
  | nil => simp [wordToNat]
  | cons b bs ih =>
      cases k with
      | zero =>
          simp only [wordToNat, List.getD_cons_zero, Nat.testBit_zero]
          cases b <;> simp [Nat.add_mod]
      | succ k' =>
          simp only [wordToNat, List.getD_cons_succ, ← ih k']
          cases b with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_succ]
              rw [Nat.mul_comm 2, Nat.mul_div_left _ (by decide)]
          | true =>
              simp only [↓reduceIte, Nat.testBit_succ]
              rw [show (1 + 2 * wordToNat bs) / 2 = wordToNat bs by omega]

private theorem getD_eq_drop_headD (w : Word) (k : Nat) :
    (w.drop k).headD false = w.getD k false := by
  induction w generalizing k with
  | nil => simp
  | cons b bs ih =>
      cases k with
      | zero => simp
      | succ k' => simpa only [List.drop_succ_cons, List.getD_cons_succ] using ih k'

private def mkTokAcc (phU nU curU revW remU : Word) : Word :=
  pairWord phU (pairWord nU (pairWord curU (pairWord revW remU)))

private def tokPhase (acc : Word) : Word := fstWord acc
private def tokN (acc : Word) : Word := fstWord (sndWord acc)
private def tokCur (acc : Word) : Word := fstWord (sndWord (sndWord acc))
private def tokRev (acc : Word) : Word := fstWord (sndWord (sndWord (sndWord acc)))
private def tokRem (acc : Word) : Word := sndWord (sndWord (sndWord (sndWord acc)))

@[simp]
private theorem tok_acc_extract (phU nU curU revW remU : Word) :
    tokPhase (mkTokAcc phU nU curU revW remU) = phU ∧
    tokN (mkTokAcc phU nU curU revW remU) = nU ∧
    tokCur (mkTokAcc phU nU curU revW remU) = curU ∧
    tokRev (mkTokAcc phU nU curU revW remU) = revW ∧
    tokRem (mkTokAcc phU nU curU revW remU) = remU := by
  simp only [mkTokAcc, tokPhase, tokN, tokCur, tokRev, tokRem,
    fstWord_pairWord, sndWord_pairWord, and_self]

private def tokStepW (b : Bool) (acc _u : Word) : Word :=
  let rem := tokRem acc
  if rem.isEmpty then acc
  else
    let rem' := rem.tail
    let ph := tokPhase acc
    let nU := tokN acc
    let curU := tokCur acc
    let revW := tokRev acc
    if ph == [] then
      if b then mkTokAcc [] (true :: nU) [] [] rem'
      else mkTokAcc [true] nU [] [] rem'
    else if ph == [true] then
      if b then mkTokAcc [true, true, true] nU [] revW rem'
      else mkTokAcc [true, true] nU [] revW rem'
    else if ph == [true, true] then
      if b then mkTokAcc [true] nU [] (pairWord [true] revW) rem'
      else mkTokAcc [true] nU [] (pairWord [] revW) rem'
    else if ph == [true, true, true] then
      if b then mkTokAcc [true, true, true, true] nU [] revW rem'
      else mkTokAcc [true] nU [] (pairWord [true, true] revW) rem'
    else if ph == [true, true, true, true] then
      if b then mkTokAcc [true, true, true, true, true] nU [] revW rem'
      else mkTokAcc (List.replicate 6 true) [] [] [] rem'
    else if ph == [true, true, true, true, true] then
      if b then mkTokAcc ph nU (true :: curU) revW rem'
      else if !(unaryLe nU curU) then
        mkTokAcc [true] nU [] (pairWord (true :: true :: true :: curU) revW) rem'
      else mkTokAcc (List.replicate 6 true) [] [] [] rem'
    else
      mkTokAcc (List.replicate 6 true) [] [] [] rem'

private theorem core_mkTokAcc {f0 f1 f2 f3 f4 : Word → Word}
    (h0 : CorePolyTimeFn f0) (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2)
    (h3 : CorePolyTimeFn f3) (h4 : CorePolyTimeFn f4) :
    CorePolyTimeFn (fun u => mkTokAcc (f0 u) (f1 u) (f2 u) (f3 u) (f4 u)) :=
  core_pair h0 (core_pair h1 (core_pair h2 (core_pair h3 h4)))

private theorem core_tokStepW :
    CorePolyTimeFn (fun p =>
      tokStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  let bFn : Word → Bool := fun p => (fstWord p).headD false
  have hb : CorePolyTimeFn (fun p => [bFn p]) := core_headD_false core_fst
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem : CorePolyTimeFn (fun p => tokRem (fstWord (sndWord p))) :=
    core_snd_of (core_snd_of (core_snd_of (core_snd_of hacc)))
  have hrem' : CorePolyTimeFn (fun p => (tokRem (fstWord (sndWord p))).tail) :=
    core_tailW_of hrem
  have hph : CorePolyTimeFn (fun p => tokPhase (fstWord (sndWord p))) := core_fst_of hacc
  have hnU : CorePolyTimeFn (fun p => tokN (fstWord (sndWord p))) := core_fst_of (core_snd_of hacc)
  have hcurU : CorePolyTimeFn (fun p => tokCur (fstWord (sndWord p))) :=
    core_fst_of (core_snd_of (core_snd_of hacc))
  have hrevW : CorePolyTimeFn (fun p => tokRev (fstWord (sndWord p))) :=
    core_fst_of (core_snd_of (core_snd_of (core_snd_of hacc)))
  have hc0 : CorePolyTimeFn (fun _ => ([] : Word)) := core_const []
  have hc1 : CorePolyTimeFn (fun _ => [true]) := core_const [true]
  have hc2 : CorePolyTimeFn (fun _ => [true, true]) := core_const [true, true]
  have hc3 : CorePolyTimeFn (fun _ => [true, true, true]) := core_const [true, true, true]
  have hc4 : CorePolyTimeFn (fun _ => [true, true, true, true]) := core_const [true, true, true, true]
  have hc5 : CorePolyTimeFn (fun _ => [true, true, true, true, true]) :=
    core_const [true, true, true, true, true]
  have hc6 : CorePolyTimeFn (fun _ => List.replicate 6 true) := core_const (List.replicate 6 true)
  have herr := core_mkTokAcc hc6 hc0 hc0 hc0 hrem'
  have hp0 := core_iteBool hb
    (core_mkTokAcc hc0 (core_consBit_of hnU true) hc0 hc0 hrem')
    (core_mkTokAcc hc1 hnU hc0 hc0 hrem')
  have hp1 := core_iteBool hb
    (core_mkTokAcc hc3 hnU hc0 hrevW hrem')
    (core_mkTokAcc hc2 hnU hc0 hrevW hrem')
  have hp2 := core_iteBool hb
    (core_mkTokAcc hc1 hnU hc0 (core_pair hc1 hrevW) hrem')
    (core_mkTokAcc hc1 hnU hc0 (core_pair hc0 hrevW) hrem')
  have hp3 := core_iteBool hb
    (core_mkTokAcc hc4 hnU hc0 hrevW hrem')
    (core_mkTokAcc hc1 hnU hc0 (core_pair hc2 hrevW) hrem')
  have hp4 := core_iteBool hb (core_mkTokAcc hc5 hnU hc0 hrevW hrem') herr
  have hcurLt : CorePolyTimeFn (fun p => [!unaryLe (tokN (fstWord (sndWord p)))
      (tokCur (fstWord (sndWord p)))]) :=
    core_notBit (core_unaryLe hnU hcurU)
  have hp5 := core_iteBool hb
    (core_mkTokAcc hph hnU (core_consBit_of hcurU true) hrevW hrem')
    (core_iteBool hcurLt
      (core_mkTokAcc hc1 hnU hc0
        (core_pair (core_consBit_of (core_consBit_of (core_consBit_of hcurU true) true) true) hrevW)
        hrem')
      herr)
  have hinner :=
    core_iteBool (core_eq hph hc0) hp0
      (core_iteBool (core_eq hph hc1) hp1
        (core_iteBool (core_eq hph hc2) hp2
          (core_iteBool (core_eq hph hc3) hp3
            (core_iteBool (core_eq hph hc4) hp4
              (core_iteBool (core_eq hph hc5) hp5 herr)))))
  exact (core_iteBool (core_isNil_of hrem) hacc hinner).of_eq fun _ => rfl

/-- Word-level tokenizer corresponding to `SATCertificate.tokenize xs`. -/
def tokenizeW (xs : Word) : Word :=
  xs.foldl (fun acc b => tokStepW b acc xs)
    (mkTokAcc [] [] [] [] (List.replicate (xs.length + 1) true))

private def TokInv (u acc : Word) : Prop :=
  ∃ (ph n cur rem : Nat) (revW : Word),
    acc = mkTokAcc (List.replicate ph true) (List.replicate n true)
      (List.replicate cur true) revW (List.replicate rem true) ∧
    ph ≤ 6 ∧
    n + rem ≤ u.length + 1 ∧
    cur + rem ≤ u.length + 1 ∧
    revW.length + rem * (2 * u.length + 5) ≤ (u.length + 1) * (2 * u.length + 5)

private theorem tokInv_len (u acc : Word) (h : TokInv u acc) :
    acc.length ≤ 36 * (u.length + 1) ^ 2 := by
  rcases h with ⟨ph, n, cur, rem, revW, rfl, hph, hn, hcur, hrev⟩
  let N := u.length + 1
  have h1 : 1 ≤ N := Nat.succ_pos _
  have hN : N ≤ N ^ 2 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ 2)
  have h1sq : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N h1
  have hrev1 : revW.length ≤ 7 * N ^ 2 := by
    have hmul : (u.length + 1) * (2 * u.length + 5) ≤ 7 * N ^ 2 := by
      have : 2 * u.length + 5 ≤ 7 * N := by dsimp [N]; omega
      calc (u.length + 1) * (2 * u.length + 5) ≤ N * (7 * N) := Nat.mul_le_mul_left N this
        _ = 7 * N ^ 2 := by ring
    omega
  dsimp only [N] at hrev1 hN h1sq
  have h1N : N ≤ N ^ 2 := hN
  have : 2 * ph + (2 * n + (2 * cur + (2 * revW.length + rem + 1) + 1) + 1) + 1 ≤
      36 * (u.length + 1) ^ 2 := by
    omega
  simpa only [mkTokAcc, pairWord_length, List.length_replicate] using this

private theorem tokInv_step (u : Word) (b : Bool) (acc : Word) (h : TokInv u acc) :
    TokInv u (tokStepW b acc u) := by
  rcases h with ⟨ph, n, cur, rem, revW, rfl, hph, hn, hcur, hrev⟩
  cases rem with
  | zero =>
      simp only [tokStepW, tok_acc_extract, List.replicate_zero, List.isEmpty_nil, ↓reduceIte]
      exact ⟨ph, n, cur, 0, revW, rfl, hph, hn, hcur, hrev⟩
  | succ r =>
      have hrem_ne : (List.replicate (r + 1) true).isEmpty = false := by
        rw [List.replicate_succ]; rfl
      have hrem_tail : (List.replicate (r + 1) true).tail = List.replicate r true := by
        rw [List.replicate_succ]; rfl
      have hpush_base : ∀ (k : Nat), k ≤ u.length + 2 →
          (pairWord (List.replicate k true) revW).length + r * (2 * u.length + 5) ≤
            (u.length + 1) * (2 * u.length + 5) := by
        intro k hk
        simp only [pairWord_length, List.length_replicate]
        have hstep : r * (2 * u.length + 5) + (2 * u.length + 5) =
            (r + 1) * (2 * u.length + 5) := by ring
        omega
      have hnil_rev : ([]:Word).length + r * (2 * u.length + 5) ≤
          (u.length + 1) * (2 * u.length + 5) := by
        simpa only [List.length_nil, Nat.zero_add] using
          Nat.mul_le_mul_right (2 * u.length + 5) (by omega : r ≤ u.length + 1)
      have hkeep_rev : revW.length + r * (2 * u.length + 5) ≤
          (u.length + 1) * (2 * u.length + 5) := by
        have : r * (2 * u.length + 5) ≤ (r + 1) * (2 * u.length + 5) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
      dsimp only [tokStepW]
      simp only [tok_acc_extract, hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_tail]
      rcases ph with _ | _ | _ | _ | _ | _ | ph'
      · simp only [List.replicate_zero, beq_self_eq_true, ↓reduceIte]
        cases b
        · exact ⟨1, n, 0, r, [], rfl, by omega, by omega, by omega, hnil_rev⟩
        · exact ⟨0, n + 1, 0, r, [], rfl, by omega, by omega, by omega, hnil_rev⟩
      · have heq0 : ([true] == ([] : Word)) = false := rfl
        simp only [List.replicate_succ, List.replicate_zero, heq0, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true]
        cases b
        · exact ⟨2, n, 0, r, revW, rfl, by omega, by omega, by omega, hkeep_rev⟩
        · exact ⟨3, n, 0, r, revW, rfl, by omega, by omega, by omega, hkeep_rev⟩
      · have heq0 : (List.replicate 2 true == ([] : Word)) = false := rfl
        have heq1 : (List.replicate 2 true == [true]) = false := rfl
        have heq2 : (List.replicate 2 true == [true, true]) = true := rfl
        simp only [heq0, heq1, heq2, Bool.false_eq_true, ↓reduceIte]
        cases b
        · exact ⟨1, n, 0, r, pairWord [] revW, rfl, by omega, by omega, by omega,
            hpush_base 0 (by omega)⟩
        · exact ⟨1, n, 0, r, pairWord [true] revW, rfl, by omega, by omega, by omega,
            hpush_base 1 (by omega)⟩
      · have heq0 : (List.replicate 3 true == ([] : Word)) = false := rfl
        have heq1 : (List.replicate 3 true == [true]) = false := rfl
        have heq2 : (List.replicate 3 true == [true, true]) = false := rfl
        have heq3 : (List.replicate 3 true == [true, true, true]) = true := rfl
        simp only [heq0, heq1, heq2, heq3, Bool.false_eq_true, ↓reduceIte]
        cases b
        · exact ⟨1, n, 0, r, pairWord [true, true] revW, rfl, by omega, by omega, by omega,
            hpush_base 2 (by omega)⟩
        · exact ⟨4, n, 0, r, revW, rfl, by omega, by omega, by omega, hkeep_rev⟩
      · have heq0 : (List.replicate 4 true == ([] : Word)) = false := rfl
        have heq1 : (List.replicate 4 true == [true]) = false := rfl
        have heq2 : (List.replicate 4 true == [true, true]) = false := rfl
        have heq3 : (List.replicate 4 true == [true, true, true]) = false := rfl
        have heq4 : (List.replicate 4 true == [true, true, true, true]) = true := rfl
        simp only [heq0, heq1, heq2, heq3, heq4, Bool.false_eq_true, ↓reduceIte]
        cases b
        · exact ⟨6, 0, 0, r, [], rfl, by omega, by omega, by omega, hnil_rev⟩
        · exact ⟨5, n, 0, r, revW, rfl, by omega, by omega, by omega, hkeep_rev⟩
      · have heq0 : (List.replicate 5 true == ([] : Word)) = false := rfl
        have heq1 : (List.replicate 5 true == [true]) = false := rfl
        have heq2 : (List.replicate 5 true == [true, true]) = false := rfl
        have heq3 : (List.replicate 5 true == [true, true, true]) = false := rfl
        have heq4 : (List.replicate 5 true == [true, true, true, true]) = false := rfl
        have heq5 : (List.replicate 5 true == [true, true, true, true, true]) = true := rfl
        simp only [heq0, heq1, heq2, heq3, heq4, heq5, Bool.false_eq_true, ↓reduceIte]
        cases b
        · simp only [unaryLe_eq, List.length_replicate, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : cur < n
          · have hdec : (!decide (n ≤ cur)) = true := by simp [show ¬ (n ≤ cur) by omega]
            simp only [hdec, ↓reduceIte]
            have hcur3 : cur + 3 ≤ u.length + 2 := by omega
            refine ⟨1, n, 0, r, pairWord (true :: true :: true :: List.replicate cur true) revW,
              rfl, by omega, by omega, by omega, ?_⟩
            have hrep : (true :: true :: true :: List.replicate cur true) =
                List.replicate (cur + 3) true := by
              simp [List.replicate_succ]
            rw [hrep]
            exact hpush_base (cur + 3) hcur3
          · have hdec : (!decide (n ≤ cur)) = false := by simp [show n ≤ cur by omega]
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            exact ⟨6, 0, 0, r, [], rfl, by omega, by omega, by omega, hnil_rev⟩
        · exact ⟨5, n, cur + 1, r, revW, rfl, by omega, by omega, by omega, hkeep_rev⟩
      · have hph0 : ph' = 0 := by omega
        subst hph0
        have heq0 : (List.replicate 6 true == ([] : Word)) = false := rfl
        have heq1 : (List.replicate 6 true == [true]) = false := rfl
        have heq2 : (List.replicate 6 true == [true, true]) = false := rfl
        have heq3 : (List.replicate 6 true == [true, true, true]) = false := rfl
        have heq4 : (List.replicate 6 true == [true, true, true, true]) = false := rfl
        have heq5 : (List.replicate 6 true == [true, true, true, true, true]) = false := rfl
        simp only [heq0, heq1, heq2, heq3, heq4, heq5, Bool.false_eq_true, ↓reduceIte]
        exact ⟨6, 0, 0, r, [], rfl, by omega, by omega, by omega, hnil_rev⟩

/-- `tokenizeW` lies in `CorePolyTimeFn`. -/
theorem core_tokenizeW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => tokenizeW (f x)) := by
  have hbase : CorePolyTimeFn tokenizeW := by
    have hinit : CorePolyTimeFn (fun u : Word =>
        mkTokAcc [] [] [] [] (List.replicate (u.length + 1) true)) :=
      core_mkTokAcc (core_const []) (core_const []) (core_const []) (core_const [])
        (core_consBit_of (core_unaryId core_id) true)
    have hinit' : CorePolyTimeFn (fun u : Word =>
        mkTokAcc [] [] [] [] (List.replicate (u.length + 1) true)) :=
      hinit.of_eq fun u => by simp [List.replicate_succ]
    refine core_loopBits_bounded core_id hinit' core_tokStepW TokInv 36 2
      (fun u => ⟨0, 0, 0, u.length + 1, [], rfl, by omega, by omega, by omega,
        by simp only [List.length_nil, Nat.zero_add]; exact Nat.le_refl _⟩)
      (fun u b acc hinv => ⟨tokInv_len u acc hinv, tokInv_step u b acc hinv⟩)
  exact core_comp hbase hf

private def tokStateWOf (st : TokState) (rem : Nat) : Word :=
  mkTokAcc (List.replicate st.1 true) (List.replicate st.2.1 true)
    (List.replicate st.2.2.1 true)
    (encodeWordList (st.2.2.2.map fun t => List.replicate t true))
    (List.replicate rem true)

private theorem tokStepW_sim (st : TokState) (hst : st.1 ≤ 6) (rem : Nat) (hrem : 0 < rem)
    (b : Bool) (u : Word) :
    tokStepW b (tokStateWOf st rem) u = tokStateWOf (tokStep st b) (rem - 1) := by
  obtain ⟨ph, n, cur, rev⟩ := st
  cases rem with
  | zero => omega
  | succ r =>
      have hrem_ne : (List.replicate (r + 1) true).isEmpty = false := by
        rw [List.replicate_succ]; rfl
      have hrem_tail : (List.replicate (r + 1) true).tail = List.replicate r true := by
        rw [List.replicate_succ]; rfl
      dsimp only [tokStepW, tokStateWOf]
      simp only [tok_acc_extract, hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_tail,
        Nat.add_sub_cancel]
      rcases ph with _ | _ | _ | _ | _ | _ | ph'
      · cases b <;> rfl
      · cases b <;> rfl
      · cases b <;> rfl
      · cases b <;> rfl
      · cases b <;> rfl
      · have heq0 : (List.replicate 5 true == ([] : Word)) = false := rfl
        have heq1 : (List.replicate 5 true == [true]) = false := rfl
        have heq2 : (List.replicate 5 true == [true, true]) = false := rfl
        have heq3 : (List.replicate 5 true == [true, true, true]) = false := rfl
        have heq4 : (List.replicate 5 true == [true, true, true, true]) = false := rfl
        have heq5 : (List.replicate 5 true == [true, true, true, true, true]) = true := rfl
        simp only [heq0, heq1, heq2, heq3, heq4, heq5, Bool.false_eq_true, ↓reduceIte]
        cases b
        · simp only [tokStep, Bool.false_eq_true, ↓reduceIte, unaryLe_eq, List.length_replicate]
          by_cases hlt : cur < n
          · have hdec : (!decide (n ≤ cur)) = true := by simp [show ¬ (n ≤ cur) by omega]
            simp only [hlt, hdec, ↓reduceIte]
            dsimp only [mkTokAcc]
            simp [encodeWordList, List.replicate_succ]
          · have hdec : (!decide (n ≤ cur)) = false := by simp [show n ≤ cur by omega]
            simp only [hlt, hdec, Bool.false_eq_true, ↓reduceIte]
            rfl
        · rfl
      · have hph0 : ph' = 0 := by omega
        subst hph0
        rfl

private theorem tokStep_phase_le (st : TokState) (b : Bool) : (tokStep st b).1 ≤ 6 := by
  rcases st with ⟨ph, n, cur, rev⟩
  dsimp only [tokStep]
  split <;> cases b <;> (try dsimp only) <;> (try split_ifs) <;> omega

private theorem foldl_tokStepW_sim (ys : Word) (st : TokState) (hst : st.1 ≤ 6)
    (rem : Nat) (hrem : ys.length < rem) (u : Word) :
    ys.foldl (fun acc b => tokStepW b acc u) (tokStateWOf st rem) =
      tokStateWOf (ys.foldl tokStep st) (rem - ys.length) := by
  induction ys generalizing st rem with
  | nil => simp
  | cons b bs ih =>
      simp only [List.foldl_cons, List.length_cons] at hrem ⊢
      rw [tokStepW_sim st hst rem (by omega) b u]
      rw [ih (tokStep st b) (tokStep_phase_le st b) (rem - 1) (by omega)]
      congr 1; omega

/-- `tokenizeW xs` encodes `SATCertificate.tokenize xs` componentwise. -/
theorem tokenizeW_spec (xs : Word) :
    tokenizeW xs = tokStateWOf (tokenize xs) 1 := by
  have h := foldl_tokStepW_sim xs (0, (0, (0, []))) (by omega) (xs.length + 1) (by omega) xs
  simpa [tokenizeW, tokenize, tokStateWOf, mkTokAcc, encodeWordList] using h

private def mkRpnAcc (remW okW stkW : Word) : Word :=
  pairWord remW (pairWord okW stkW)

private def rpnRem (acc : Word) : Word := fstWord acc
private def rpnOk (acc : Word) : Word := fstWord (sndWord acc)
private def rpnStk (acc : Word) : Word := sndWord (sndWord acc)

@[simp]
private theorem rpn_acc_extract (remW okW stkW : Word) :
    rpnRem (mkRpnAcc remW okW stkW) = remW ∧
    rpnOk (mkRpnAcc remW okW stkW) = okW ∧
    rpnStk (mkRpnAcc remW okW stkW) = stkW := by
  simp only [mkRpnAcc, rpnRem, rpnOk, rpnStk, fstWord_pairWord, sndWord_pairWord, and_self]

private def rpnStepW (_b : Bool) (acc u : Word) : Word :=
  let remW := rpnRem acc
  if remW.isEmpty then acc
  else
    let tokU := fstWord remW
    let rem' := sndWord remW
    let okW := rpnOk acc
    let stk := rpnStk acc
    let w := sndWord u
    if !(okW.headD false) then mkRpnAcc rem' [false] []
    else if tokU == [] then mkRpnAcc rem' [true] (false :: stk)
    else if tokU == [true] then
      if stk.isEmpty then mkRpnAcc rem' [false] []
      else mkRpnAcc rem' [true] ((!(stk.headD false)) :: stk.tail)
    else if tokU == [true, true] then
      if stk.isEmpty || stk.tail.isEmpty then mkRpnAcc rem' [false] []
      else mkRpnAcc rem' [true] ((stk.headD false && stk.tail.headD false) :: stk.tail.tail)
    else
      let kU := tokU.tail.tail.tail
      let bit := (dropUnary kU w).headD false
      mkRpnAcc rem' [true] (bit :: stk)

private theorem core_mkRpnAcc {f0 f1 f2 : Word → Word}
    (h0 : CorePolyTimeFn f0) (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2) :
    CorePolyTimeFn (fun u => mkRpnAcc (f0 u) (f1 u) (f2 u)) :=
  core_pair h0 (core_pair h1 h2)

private theorem core_rpnStepW :
    CorePolyTimeFn (fun p =>
      rpnStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem : CorePolyTimeFn (fun p => rpnRem (fstWord (sndWord p))) := core_fst_of hacc
  have htok : CorePolyTimeFn (fun p => fstWord (rpnRem (fstWord (sndWord p)))) := core_fst_of hrem
  have hrem' : CorePolyTimeFn (fun p => sndWord (rpnRem (fstWord (sndWord p)))) := core_snd_of hrem
  have hok : CorePolyTimeFn (fun p => rpnOk (fstWord (sndWord p))) :=
    core_fst_of (core_snd_of hacc)
  have hstk : CorePolyTimeFn (fun p => rpnStk (fstWord (sndWord p))) :=
    core_snd_of (core_snd_of hacc)
  have hw : CorePolyTimeFn (fun p => sndWord (sndWord (sndWord p))) := core_snd_of hu
  have hc0 : CorePolyTimeFn (fun _ => ([] : Word)) := core_const []
  have hcT : CorePolyTimeFn (fun _ => [true]) := core_const [true]
  have hcF : CorePolyTimeFn (fun _ => [false]) := core_const [false]
  have hc2 : CorePolyTimeFn (fun _ => [true, true]) := core_const [true, true]
  have hfail := core_mkRpnAcc hrem' hcF hc0
  have hokB := core_headD_false hok
  have hstkHead := core_headD_false hstk
  have hstkTailHead := core_headD_false (core_tailW_of hstk)
  have hbit := core_headD_false (core_dropUnary (core_tailW_of (core_tailW_of (core_tailW_of htok))) hw)
  have hb0 := core_mkRpnAcc hrem' hcT (core_consBit_of hstk false)
  have hb1 := core_iteBool (core_isNil_of hstk) hfail
    (core_mkRpnAcc hrem' hcT
      (core_iteBool hstkHead (core_consBit_of (core_tailW_of hstk) false)
        (core_consBit_of (core_tailW_of hstk) true)))
  have hstk2Bad := core_orBit (core_isNil_of hstk) (core_isNil_of (core_tailW_of hstk))
  have hboth := core_andBit hstkHead hstkTailHead
  have hb2 := core_iteBool hstk2Bad hfail
    (core_mkRpnAcc hrem' hcT
      (core_iteBool hboth (core_consBit_of (core_tailW_of (core_tailW_of hstk)) true)
        (core_consBit_of (core_tailW_of (core_tailW_of hstk)) false)))
  have hbK := core_mkRpnAcc hrem' hcT
    (core_iteBool hbit (core_consBit_of hstk true) (core_consBit_of hstk false))
  have htokBranch :=
    core_iteBool (core_eq htok hc0) hb0
      (core_iteBool (core_eq htok hcT) hb1
        (core_iteBool (core_eq htok hc2) hb2 hbK))
  have hokBranch := core_iteBool (core_notBit hokB) hfail htokBranch
  exact (core_iteBool (core_isNil_of hrem) hacc hokBranch).of_eq fun p => by
    dsimp only [rpnStepW]
    cases (rpnRem (fstWord (sndWord p))).isEmpty <;>
      cases (rpnOk (fstWord (sndWord p))).headD false <;>
      cases (fstWord (rpnRem (fstWord (sndWord p))) == []) <;>
      cases (fstWord (rpnRem (fstWord (sndWord p))) == [true]) <;>
      cases (fstWord (rpnRem (fstWord (sndWord p))) == [true, true]) <;>
      cases (rpnStk (fstWord (sndWord p))).isEmpty <;>
      cases (rpnStk (fstWord (sndWord p))).tail.isEmpty <;>
      cases (rpnStk (fstWord (sndWord p))).headD false <;>
      cases (rpnStk (fstWord (sndWord p))).tail.headD false <;>
      cases (dropUnary (fstWord (rpnRem (fstWord (sndWord p)))).tail.tail.tail
        (sndWord (sndWord (sndWord p)))).headD false <;>
      rfl

private theorem sndWord_length_lt {w : Word} (hw : w.isEmpty = false) :
    (sndWord w).length + 1 ≤ w.length := by
  have hlen : 0 < w.length := by cases w <;> simp at hw ⊢
  dsimp only [sndWord, unpairWord]
  cases hp : parseUnary w with
  | none => simp only [Option.getD_none, List.length_nil]; omega
  | some p =>
      rcases p with ⟨n, rest⟩
      have hdrop := SATCertificate.parseUnary_sound hp
      have hlenW := congrArg List.length hdrop
      simp only [List.length_append, SATCertificate.unary_length] at hlenW
      by_cases hnr : n ≤ rest.length
      · simp only [hnr, ↓reduceIte, Option.getD_some, List.length_drop]; omega
      · simp only [hnr, ↓reduceIte, Option.getD_none, List.length_nil]; omega

private def rpnLoopW (revW w : Word) : Word :=
  revW.foldl (fun acc b => rpnStepW b acc (pairWord revW w))
    (mkRpnAcc revW [true] [])

private theorem core_rpnLoopW {revFn wFn : Word → Word}
    (hrev : CorePolyTimeFn revFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun z => rpnLoopW (revFn z) (wFn z)) := by
  have hbase : CorePolyTimeFn (fun u =>
      (fstWord u).foldl (fun acc b => rpnStepW b acc u) (mkRpnAcc (fstWord u) [true] [])) := by
    let P : Word → Word → Prop := fun u acc =>
      acc.length ≤ 2 * (fstWord u).length + 4 ∧
        (rpnRem acc).length + (rpnStk acc).length ≤ (fstWord u).length
    refine core_loopBits_bounded core_fst
      (core_mkRpnAcc core_fst (core_const [true]) (core_const []))
      core_rpnStepW P 4 1
      (fun u => by
        simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
          pairWord_length, List.length_cons, List.length_nil]
        omega)
      (fun u _b acc hacc => ?_)
    rcases hacc with ⟨hlen, hsum⟩
    refine ⟨?_, ?_⟩
    · have := fstWord_length_le u
      simp only [Nat.pow_one]
      omega
    · dsimp only [rpnStepW]
      cases hrem : (rpnRem acc).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt := sndWord_length_lt hrem
        dsimp only [rpnRem, rpnStk] at hlt hsum
        split_ifs
        · simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_cons, List.length_nil]
          omega
        · simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_cons, List.length_nil]
          omega
        · simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_cons, List.length_nil]
          omega
        · simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_cons, List.length_nil, List.length_tail]
          omega
        · simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_cons, List.length_nil]
          omega
        · simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_cons, List.length_nil, List.length_tail]
          omega
        · simp only [P, rpnRem, rpnStk, mkRpnAcc, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_cons, List.length_nil]
          omega
      · simpa only [↓reduceIte] using And.intro hlen hsum
  refine (core_comp hbase (core_pair hrev hw)).of_eq fun z => ?_
  dsimp only [rpnLoopW]
  simp only [fstWord_pairWord]

private theorem pairWord_isEmpty_false (a b : Word) : (pairWord a b).isEmpty = false := by
  cases h : pairWord a b with
  | nil =>
      have hlen := congrArg List.length h
      simp only [pairWord_length, List.length_nil] at hlen
      omega
  | cons _ _ => rfl

private theorem rpnStepW_sim (t : Nat) (ts : List Nat) (st : Bool × List Bool)
    (w u : Word) (hu : sndWord u = w) (b : Bool) :
    rpnStepW b (mkRpnAcc (encodeWordList ((t :: ts).map fun k => List.replicate k true))
        [st.1] st.2) u =
      mkRpnAcc (encodeWordList (ts.map fun k => List.replicate k true))
        [(rpnStep (wordToNat w) st t).1] (rpnStep (wordToNat w) st t).2 := by
  have hmap : encodeWordList ((t :: ts).map fun k => List.replicate k true) =
      pairWord (List.replicate t true) (encodeWordList (ts.map fun k => List.replicate k true)) :=
    rfl
  dsimp only [rpnStepW]
  simp only [rpn_acc_extract, hmap, pairWord_isEmpty_false,
    Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, hu, List.headD_cons]
  cases hok : st.1
  · simp [rpnStep, hok]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases t with _ | _ | _ | k
    · simp [rpnStep, hok]
    · cases hst : st.2 with
      | nil => simp [rpnStep, hok, hst]
      | cons b0 tl => simp [rpnStep, hok, hst]
    · have h0 : (List.replicate (0 + 1 + 1) true == ([] : Word)) = false := rfl
      have h1 : (List.replicate (0 + 1 + 1) true == [true]) = false := rfl
      have h2 : (List.replicate (0 + 1 + 1) true == [true, true]) = true := rfl
      simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
      rcases hst : st.2 with _ | ⟨b1, _ | ⟨b2, tl⟩⟩
      · simp [rpnStep, hok, hst]
      · simp [rpnStep, hok, hst]
      · simp [rpnStep, hok, hst]
    · have hrep3 : List.replicate (k + 1 + 1 + 1) true =
          true :: true :: true :: List.replicate k true := by
        simp [List.replicate_succ]
      rw [hrep3]
      have h0 : ((true :: true :: true :: List.replicate k true) == ([] : Word)) = false := rfl
      have h1 : ((true :: true :: true :: List.replicate k true) == [true]) = false := rfl
      have h2 : ((true :: true :: true :: List.replicate k true) == [true, true]) = false := rfl
      simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, List.tail_cons, dropUnary_eq,
        List.length_replicate, getD_eq_drop_headD, ← wordToNat_testBit]
      change mkRpnAcc _ [true] ((wordToNat w).testBit k :: st.2) =
        mkRpnAcc _ [(rpnStep (wordToNat w) st (k + 3)).1] (rpnStep (wordToNat w) st (k + 3)).2
      simp only [rpnStep, hok]
      rfl

private theorem foldl_rpnStepW_sim (extra : Word) (ts : List Nat) (st : Bool × List Bool)
    (w u : Word) (hu : sndWord u = w) (hlen : ts.length ≤ extra.length) :
    extra.foldl (fun acc b => rpnStepW b acc u)
        (mkRpnAcc (encodeWordList (ts.map fun k => List.replicate k true)) [st.1] st.2) =
      mkRpnAcc [] [(ts.foldl (rpnStep (wordToNat w)) st).1]
        (ts.foldl (rpnStep (wordToNat w)) st).2 := by
  induction extra generalizing ts st with
  | nil =>
      obtain rfl : ts = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rfl
  | cons b bs ih =>
      cases ts with
      | nil =>
          simp only [List.map_nil, encodeWordList, List.foldl_nil, List.foldl_cons]
          have hnoop : rpnStepW b (mkRpnAcc [] [st.1] st.2) u = mkRpnAcc [] [st.1] st.2 := by
            simp [rpnStepW]
          rw [hnoop]
          exact ih [] st (Nat.zero_le _)
      | cons t ts' =>
          simp only [List.foldl_cons]
          rw [rpnStepW_sim t ts' st w u hu b]
          exact ih ts' (rpnStep (wordToNat w) st t) (by simp at hlen; omega)

/-- Word-level SAT formula evaluator mirroring `SATCertificate.evalFormulaNat`. -/
def evalFormulaWord (xs w : Word) : Word :=
  let tok := tokenizeW xs
  if tokPhase tok == [true] then
    let r := rpnLoopW (tokRev tok) w
    let ok := rpnOk r
    let stk := rpnStk r
    if (ok == [true]) && (!(stk.isEmpty) && stk.tail.isEmpty) then stk else [false]
  else [false]

/-- `evalFormulaWord` lies in `CorePolyTimeFn`. -/
theorem core_evalFormulaWord {xsFn wFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => evalFormulaWord (xsFn u) (wFn u)) := by
  have htok := core_tokenizeW hxs
  have hph : CorePolyTimeFn (fun u => tokPhase (tokenizeW (xsFn u))) := core_fst_of htok
  have hrev : CorePolyTimeFn (fun u => tokRev (tokenizeW (xsFn u))) :=
    core_fst_of (core_snd_of (core_snd_of (core_snd_of htok)))
  have hrpn := core_rpnLoopW hrev hw
  have hok : CorePolyTimeFn (fun u => rpnOk (rpnLoopW (tokRev (tokenizeW (xsFn u))) (wFn u))) :=
    core_fst_of (core_snd_of hrpn)
  have hstk : CorePolyTimeFn (fun u => rpnStk (rpnLoopW (tokRev (tokenizeW (xsFn u))) (wFn u))) :=
    core_snd_of (core_snd_of hrpn)
  have hlen1 := core_andBit (core_notBit (core_isNil_of hstk))
    (core_isNil_of (core_tailW_of hstk))
  have hcond := core_andBit (core_eq hok (core_const [true])) hlen1
  have hinner := core_iteBool hcond hstk (core_const [false])
  exact (core_iteBool (core_eq hph (core_const [true])) hinner (core_const [false])).of_eq
    fun _ => rfl

/-- Unconditional equivalence of `evalFormulaWord xs w` and `SATCertificate.evalFormulaNat`. -/
theorem evalFormulaWord_eq (xs w : Word) :
    evalFormulaWord xs w =
      [match evalFormulaNat xs (wordToNat w) with | some b => b | none => false] := by
  dsimp only [evalFormulaWord, evalFormulaNat]
  rw [tokenizeW_spec]
  dsimp only [tokStateWOf]
  simp only [tok_acc_extract]
  have hph : (List.replicate (tokenize xs).1 true == [true]) = decide ((tokenize xs).1 = 1) := by
    cases (tokenize xs).1 with
    | zero => decide
    | succ k => cases k <;> simp [List.replicate_succ]
  rw [hph]
  by_cases h1 : (tokenize xs).1 = 1
  · simp only [h1, decide_true, ↓reduceIte]
    have hlen : (tokenize xs).2.2.2.length ≤
        (encodeWordList ((tokenize xs).2.2.2.map fun k => List.replicate k true)).length := by
      have := length_le_encodeWordList ((tokenize xs).2.2.2.map fun k => List.replicate k true)
      simpa using this
    set revW := encodeWordList ((tokenize xs).2.2.2.map fun k => List.replicate k true)
    have hrpn : rpnLoopW revW w =
        mkRpnAcc [] [((tokenize xs).2.2.2.foldl (rpnStep (wordToNat w)) (true, [])).1]
          ((tokenize xs).2.2.2.foldl (rpnStep (wordToNat w)) (true, [])).2 := by
      dsimp only [rpnLoopW]
      exact foldl_rpnStepW_sim revW (tokenize xs).2.2.2 (true, []) w (pairWord revW w)
        (sndWord_pairWord _ _) hlen
    rw [hrpn]
    simp only [rpn_acc_extract]
    set r := (tokenize xs).2.2.2.foldl (rpnStep (wordToNat w)) (true, [])
    cases hr1 : r.1
    · simp
    · simp only [↓reduceIte, beq_self_eq_true, Bool.true_and]
      rcases hr2 : r.2 with _ | ⟨b, _ | ⟨b', tl⟩⟩ <;> simp
  · simp [h1]

/-- Soundness/completeness of `evalFormulaWord` on `encodeFormula f` matching assignment `α`. -/
theorem evalFormulaWord_encodeFormula {n : Nat} (f : Formula n) (w : Word)
    (α : Fin n → Bool) (hα : ∀ i : Fin n, w.getD i.val false = α i) :
    evalFormulaWord (encodeFormula f) w = [f.eval α] := by
  rw [evalFormulaWord_eq, SATCertificate.evalFormulaNat_eq]
  have hdec : decodeFormula (encodeFormula f) = some ⟨n, f⟩ :=
    SATCertificate.decodeFormula_encodeFormula f
  rw [hdec]
  have heq : (fun i : Fin n => (wordToNat w).testBit i.val) = α := by
    funext i; rw [wordToNat_testBit, hα i]
  dsimp only
  rw [heq]

/-- Whenever `SATCertificate.satWord φ = false`, `evalFormulaWord φ w = [false]` for every `w`. -/
theorem evalFormulaWord_of_satWord_false {φ : Word} (hs : SATCertificate.satWord φ = false)
    (w : Word) :
    evalFormulaWord φ w = [false] := by
  rw [evalFormulaWord_eq, SATCertificate.evalFormulaNat_eq]
  cases hdec : decodeFormula φ with
  | none => rfl
  | some p =>
      rcases p with ⟨n, f⟩
      have hsat : SATCertificate.satWord (encodeFormula f) = false := by
        simpa only [SATCertificate.decodeFormula_sound hdec] using hs
      have hfalse : f.eval (fun i => (wordToNat w).testBit i.val) = false := by
        by_contra hne
        have htrue : f.eval (fun i => (wordToNat w).testBit i.val) = true := by
          cases hfe : f.eval (fun i => (wordToNat w).testBit i.val)
          · contradiction
          · rfl
        have hsatT : SATCertificate.satWord (encodeFormula f) = true :=
          (SATCertificate.satWord_encodeFormula_iff f).mpr ⟨_, htrue⟩
        rw [hsat] at hsatT
        cases hsatT
      simp [hfalse]

/-! ## Section 3: Exact-Length `satWord`-Preserving Formula Padding (`padSatFormula`) -/

/-- Lift every variable of `Formula n` into `Formula (n + k)` while preserving `encodeBody`
verbatim. -/
def liftVars (k : Nat) {n : Nat} : Formula n → Formula (n + k)
  | .falsum => .falsum
  | .neg g => .neg (liftVars k g)
  | .conj g₁ g₂ => .conj (liftVars k g₁) (liftVars k g₂)
  | .var i => .var ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩

/-- `encodeBody (liftVars k f) = encodeBody f`. -/
theorem encodeBody_liftVars (k : Nat) {n : Nat} (f : Formula n) :
    encodeBody (liftVars k f) = encodeBody f := by
  induction f with
  | falsum => rfl
  | neg g ih => simp only [liftVars, encodeBody, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp only [liftVars, encodeBody, ih₁, ih₂]
  | var i => rfl

/-- Evaluation invariance under variable lifting. -/
theorem eval_liftVars (k : Nat) {n : Nat} (f : Formula n) (α : Fin (n + k) → Bool) :
    (liftVars k f).eval α = f.eval (fun i => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩) := by
  induction f with
  | falsum => rfl
  | neg g ih => simp only [liftVars, Formula.eval, ih]
  | conj g₁ g₂ ih₁ ih₂ => simp only [liftVars, Formula.eval, ih₁, ih₂]
  | var i => rfl

/-- Exact-length `satWord`-preserving formula padding by prepending `targetU.length - φ.length`
unary `true` arity bits via `dropUnary`. -/
def padSatFormula (φ targetU : Word) : Word :=
  dropUnary φ targetU ++ φ

/-- `padSatFormula` lies in `CorePolyTimeFn`. -/
theorem core_padSatFormula {φFn tgtFn : Word → Word}
    (hφ : CorePolyTimeFn φFn) (htgt : CorePolyTimeFn tgtFn) :
    CorePolyTimeFn (fun u => padSatFormula (φFn u) (tgtFn u)) :=
  core_append (core_dropUnary hφ htgt) hφ

/-- On `φ = encodeFormula f` with `φ.length ≤ M`, `padSatFormula φ (List.replicate M true)` equals
`encodeFormula (liftVars (M - φ.length) f)`, has exact length `M`, and preserves `satWord`. -/
theorem padSatFormula_encodeFormula_spec {n : Nat} (f : Formula n) (M : Nat)
    (hM : (encodeFormula f).length ≤ M) :
    let φ := encodeFormula f
    padSatFormula φ (List.replicate M true) = encodeFormula (liftVars (M - φ.length) f) ∧
    (padSatFormula φ (List.replicate M true)).length = M ∧
    SATCertificate.satWord (padSatFormula φ (List.replicate M true)) = SATCertificate.satWord φ := by
  dsimp only
  set k := M - (encodeFormula f).length
  have hpad : padSatFormula (encodeFormula f) (List.replicate M true) =
      encodeFormula (liftVars k f) := by
    dsimp only [padSatFormula]
    rw [dropUnary_eq, List.drop_replicate, show M - (encodeFormula f).length = k from rfl]
    dsimp only [encodeFormula]
    simp only [encodeBody_liftVars, SATCertificate.unary]
    rw [Nat.add_comm n k, List.replicate_add]
    simp only [List.append_assoc]
  have hlen : (padSatFormula (encodeFormula f) (List.replicate M true)).length = M := by
    dsimp only [padSatFormula]
    rw [dropUnary_eq, List.drop_replicate, List.length_append, List.length_replicate]
    omega
  refine ⟨hpad, hlen, ?_⟩
  rw [hpad]
  apply Bool.eq_iff_iff.mpr
  rw [SATCertificate.satWord_encodeFormula_iff, SATCertificate.satWord_encodeFormula_iff]
  constructor
  · rintro ⟨α, hα⟩
    rw [eval_liftVars] at hα
    exact ⟨_, hα⟩
  · rintro ⟨β, hβ⟩
    let α : Fin (n + k) → Bool := fun j => if hj : j.val < n then β ⟨j.val, hj⟩ else false
    refine ⟨α, ?_⟩
    rw [eval_liftVars]
    have hfun : (fun i : Fin n => α ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩) = β := by
      funext i
      dsimp only [α]
      simp [i.isLt]
    simpa only [hfun] using hβ

/-! ## Section 4: Yap (1983) Third-Level Polynomial Hierarchy Collapse -/

/-- Monomial-parameterized `bmTableauWord p x (cw * (|x|+1)^kw) (ct * (|x|+1)^kt)` lies in
`CorePolyTimeFn` for every `BinaryMachine` program `p` and degree/coefficient parameters. -/
theorem core_bmTableauWord_monomial (V : Program) (cw kw ct kt : Nat) :
    CorePolyTimeFn (fun x : Word =>
      bmTableauWord V x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)) := by
  let f : Word → Word := fun x =>
    bmTableauWord V x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)
  refine (corePolyTimeFn_iff_polyTimeBlockMap f).mpr ?_
  let compSB : StackBlock 24 1 :=
    sbSeq1 (sbPushMonomial cw kw false 0 1)
      (sbSeq1 (sbPushMonomial ct kt false 0 2)
        (ClockedAlternationCookLevinCompiler.sbShiftBlock 0 (by decide : 0 + 16 ≤ 24)
          (sbCompileTableau V)))
  obtain ⟨cTab, hcTab⟩ := bmTableauCompileBound_poly V
  let D := max (max kw kt) 1
  let cOut := 15000 * (bmTabQ V + 4) ^ 2 * (ct + cw + 3) ^ 4
  let Btot := 20 * (kw + 2) + 20 * (cw + 1) + 60 + (20 * (kt + 2) + 20 * (ct + 1) + 60) +
    cTab * (ct + cw + 3) ^ 5
  have hD_pos : 1 ≤ D := le_max_right _ _
  have hkw_D : kw ≤ D := le_trans (le_max_left kw kt) (le_max_left _ _)
  have hkt_D : kt ≤ D := le_trans (le_max_right kw kt) (le_max_left _ _)
  have hflen : ∀ x : Word, (f x).length ≤ cOut * (x.length + 1) ^ (4 * D) := by
    intro x
    have hlen0 := bmTableauWord_length_le V x (cw * (x.length + 1) ^ kw) (ct * (x.length + 1) ^ kt)
    have hN1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1D : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D (x.length + 1) hN1
    have hxD : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 hD_pos
    have hkwD : (x.length + 1) ^ kw ≤ (x.length + 1) ^ D := Nat.pow_le_pow_right hN1 hkw_D
    have hktD : (x.length + 1) ^ kt ≤ (x.length + 1) ^ D := Nat.pow_le_pow_right hN1 hkt_D
    have hsum : ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2 ≤
        (ct + cw + 3) * (x.length + 1) ^ D := by
      have hct : ct * (x.length + 1) ^ kt ≤ ct * (x.length + 1) ^ D := Nat.mul_le_mul_left ct hktD
      have hcw : cw * (x.length + 1) ^ kw ≤ cw * (x.length + 1) ^ D := Nat.mul_le_mul_left cw hkwD
      calc ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2
          ≤ ct * (x.length + 1) ^ D + (x.length + 1) ^ D + cw * (x.length + 1) ^ D +
              2 * (x.length + 1) ^ D := by clear * - hct hcw hxD h1D; omega
        _ = (ct + cw + 3) * (x.length + 1) ^ D := by ring
    have hpow4 : (ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2) ^ 4 ≤
        (ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D) := by
      calc _ ≤ ((ct + cw + 3) * (x.length + 1) ^ D) ^ 4 := Nat.pow_le_pow_left hsum 4
        _ = (ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    calc (f x).length ≤ 15000 * (bmTabQ V + 4) ^ 2 *
            (ct * (x.length + 1) ^ kt + x.length + cw * (x.length + 1) ^ kw + 2) ^ 4 := hlen0
      _ ≤ 15000 * (bmTabQ V + 4) ^ 2 * ((ct + cw + 3) ^ 4 * (x.length + 1) ^ (4 * D)) :=
          Nat.mul_le_mul_left _ hpow4
      _ = cOut * (x.length + 1) ^ (4 * D) := by dsimp [cOut]; ring
  apply stackBlock_to_polyTimeBlockMap (k := 24) (by decide) compSB f Btot (5 * D + 1) cOut (4 * D) hflen
  intro x
  let m := cw * (x.length + 1) ^ kw
  let T := ct * (x.length + 1) ^ kt
  let st0 : SBState 24 := fun i => if i.val = 0 then x else []
  have e0 := sb_pushMonomial cw kw false (rY := 0) (rOut := 1) (by decide) (by decide) (by decide)
    st0 rfl rfl rfl rfl rfl
  let st1 := sbUpd st0 1 (List.replicate m true)
  have e1 := sb_pushMonomial ct kt false (rY := 0) (rOut := 2) (by decide) (by decide) (by decide)
    st1 (by simp [st1, st0]) (by simp [st1, st0]) (by simp [st1, st0])
    (by simp [st1, st0]) (by simp [st1, st0])
  rw [show st1 0 = x by simp [st1, st0]] at e1
  let st2 := sbUpd st1 2 (List.replicate T true)
  have hk16 : 0 + 16 ≤ 24 := by decide
  have eTab0 := sb_compileTableau V x m T
    (ClockedAlternationCookLevinCompiler.sbWindowState 0 hk16 st2)
    (by simp [ClockedAlternationCookLevinCompiler.sbWindowState, st2, st1, st0, sbUpd])
    (by simp [ClockedAlternationCookLevinCompiler.sbWindowState, st2, st1, sbUpd])
    (by simp [ClockedAlternationCookLevinCompiler.sbWindowState, st2])
    (by intro r hr0 hr1 hr2
        rcases r with ⟨v, hv⟩
        have hv0 : v ≠ 0 := fun h => hr0 (Fin.ext h)
        have hv1 : v ≠ 1 := fun h => hr1 (Fin.ext h)
        have hv2 : v ≠ 2 := fun h => hr2 (Fin.ext h)
        have hne0 : (⟨v, by omega⟩ : Fin 24) ≠ (0 : Fin 24) := fun h => hv0 (congrArg Fin.val h)
        have hne1 : (⟨v, by omega⟩ : Fin 24) ≠ (1 : Fin 24) := fun h => hv1 (congrArg Fin.val h)
        have hne2 : (⟨v, by omega⟩ : Fin 24) ≠ (2 : Fin 24) := fun h => hv2 (congrArg Fin.val h)
        dsimp only [ClockedAlternationCookLevinCompiler.sbWindowState, Fin.val_zero]
        simp only [st2, st1, st0, Nat.zero_add]
        rw [sbUpd_ne _ hne2, sbUpd_ne _ hne1]
        simp [hv0])
  have eTab := ClockedAlternationCookLevinCompiler.sb_shift 0 hk16 eTab0
  have hpatch : ClockedAlternationCookLevinCompiler.sbPatchState 0 hk16 st2
      (sbUpd (fun _ => []) ⟨0, by decide⟩ (bmTableauWord V x m T)) =
      sbUpd (fun _ : Fin 24 => ([] : Word)) (0 : Fin 24) (f x) := by
    funext i; rcases i with ⟨v, hv⟩
    by_cases hv16 : v < 16
    · by_cases hv0 : v = 0
      · subst hv0; simp [ClockedAlternationCookLevinCompiler.sbPatchState, sbUpd, f, m, T]
      · simp [ClockedAlternationCookLevinCompiler.sbPatchState, hv16, sbUpd, hv0,
          show ¬ (⟨v, hv⟩ : Fin 24) = 0 from fun h => hv0 (congrArg Fin.val h)]
    · have hne0 : (⟨v, hv⟩ : Fin 24) ≠ (0 : Fin 24) := by
        intro h; have h1 := congrArg Fin.val h; change v = 0 at h1; omega
      have hne1 : (⟨v, hv⟩ : Fin 24) ≠ (1 : Fin 24) := by
        intro h; have h1 := congrArg Fin.val h; change v = 1 at h1; omega
      have hne2 : (⟨v, hv⟩ : Fin 24) ≠ (2 : Fin 24) := by
        intro h; have h1 := congrArg Fin.val h; change v = 2 at h1; omega
      simp [ClockedAlternationCookLevinCompiler.sbPatchState, hv16, st2, st1, st0, sbUpd,
        hne0, hne1, hne2]
  rw [hpatch] at eTab
  obtain ⟨s, pk, hs, hexSB⟩ := sb_seq1 e0 (sb_seq1 e1 eTab)
  have hof1 : List.ofFn st0 = x :: List.replicate 23 [] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; cases i with | zero => simp [st0] | succ _ => simp [st0]
  have hof2 : List.ofFn (sbUpd (fun _ : Fin 24 => ([] : Word)) (0 : Fin 24) (f x)) =
      f x :: List.replicate 23 [] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    cases i with
    | zero => simp [sbUpd]
    | succ i' =>
        have hlt : i' + 1 < 24 := by simpa using hi1
        have hne : (⟨i' + 1, hlt⟩ : Fin 24) ≠ (0 : Fin 24) := fun h => by cases h
        simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_replicate]
        exact sbUpd_ne _ hne _
  rw [hof1, hof2] at hexSB
  refine ⟨s, pk, ?_, hexSB⟩
  let M := x.length + 2
  have hM1 : 1 ≤ M := by omega
  have hNM : x.length + 1 ≤ M := by omega
  have hMD : M ≤ M ^ D := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hM1 hD_pos
  have hMD1 : M ^ D ≤ M ^ (5 * D + 1) := Nat.pow_le_pow_right hM1 (by omega)
  have h1_big : 1 ≤ M ^ (5 * D + 1) := Nat.one_le_pow (5 * D + 1) M hM1
  have hkw_big : (x.length + 1) ^ kw ≤ M ^ D :=
    Nat.le_trans (Nat.pow_le_pow_left hNM kw) (Nat.pow_le_pow_right hM1 hkw_D)
  have hkt_big : (x.length + 1) ^ kt ≤ M ^ D :=
    Nat.le_trans (Nat.pow_le_pow_left hNM kt) (Nat.pow_le_pow_right hM1 hkt_D)
  have hpush_bd : ∀ cP kP, kP ≤ D →
      (kP + 1) * ((x.length + 1) ^ kP * (7 * (x.length + 1) + 14) + 5) +
        cP * (7 * (x.length + 1) ^ kP + 7) + 6 * (x.length + 1) ^ kP + 10 * x.length + 30 ≤
        (20 * (kP + 2) + 20 * (cP + 1) + 60) * M ^ (5 * D + 1) := by
    intro cP kP hkP
    have hkM : (x.length + 1) ^ kP ≤ M ^ D :=
      Nat.le_trans (Nat.pow_le_pow_left hNM kP) (Nat.pow_le_pow_right hM1 hkP)
    have hkM' : (x.length + 1) ^ kP ≤ M ^ (5 * D + 1) := le_trans hkM hMD1
    have hMD5 : M ^ D * M = M ^ (D + 1) := by ring
    have hD1_5 : M ^ (D + 1) ≤ M ^ (5 * D + 1) := Nat.pow_le_pow_right hM1 (by omega)
    have hmul : (x.length + 1) ^ kP * (7 * (x.length + 1) + 14) ≤ 14 * M ^ (5 * D + 1) := by
      have ha : 7 * (x.length + 1) + 14 ≤ 14 * M := by clear * -; dsimp [M]; omega
      calc (x.length + 1) ^ kP * (7 * (x.length + 1) + 14) ≤ M ^ D * (14 * M) :=
            Nat.mul_le_mul hkM ha
        _ = 14 * (M ^ D * M) := by ring
        _ = 14 * M ^ (D + 1) := by rw [hMD5]
        _ ≤ 14 * M ^ (5 * D + 1) := Nat.mul_le_mul_left 14 hD1_5
    have h5 : 5 ≤ 5 * M ^ (5 * D + 1) := Nat.le_mul_of_pos_right 5 h1_big
    have h14 : (x.length + 1) ^ kP * (7 * (x.length + 1) + 14) + 5 ≤ 19 * M ^ (5 * D + 1) := by
      omega
    have hm1 : (kP + 1) * ((x.length + 1) ^ kP * (7 * (x.length + 1) + 14) + 5) ≤
        (kP + 1) * 19 * M ^ (5 * D + 1) := by
      calc _ ≤ (kP + 1) * (19 * M ^ (5 * D + 1)) := Nat.mul_le_mul_left _ h14
        _ = _ := by ring
    have h7c : 7 * (x.length + 1) ^ kP + 7 ≤ 14 * M ^ (5 * D + 1) := by
      have h7 : 7 ≤ 7 * M ^ (5 * D + 1) := Nat.le_mul_of_pos_right 7 h1_big
      omega
    have hm2 : cP * (7 * (x.length + 1) ^ kP + 7) ≤ cP * 14 * M ^ (5 * D + 1) := by
      calc _ ≤ cP * (14 * M ^ (5 * D + 1)) := Nat.mul_le_mul_left _ h7c
        _ = _ := by ring
    have h6 : 6 * (x.length + 1) ^ kP ≤ 6 * M ^ (5 * D + 1) := Nat.mul_le_mul_left 6 hkM'
    have h10 : 10 * x.length + 30 ≤ 30 * M ^ (5 * D + 1) := by
      have hM_5 : M ≤ M ^ (5 * D + 1) := le_trans hMD hMD1
      clear * - hM_5 h1_big; dsimp [M] at *; omega
    have hcoef : (kP + 1) * 19 + cP * 14 + 6 + 30 ≤ 20 * (kP + 2) + 20 * (cP + 1) + 60 := by
      omega
    calc _ ≤ (kP + 1) * 19 * M ^ (5 * D + 1) + cP * 14 * M ^ (5 * D + 1) +
            6 * M ^ (5 * D + 1) + 30 * M ^ (5 * D + 1) := by
          clear * - hm1 hm2 h6 h10; omega
      _ = ((kP + 1) * 19 + cP * 14 + 6 + 30) * M ^ (5 * D + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hcoef
  have hp0 := hpush_bd cw kw hkw_D
  have hp1 := hpush_bd ct kt hkt_D
  have htab_bd : bmTableauCompileBound V x.length m T ≤
      cTab * (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := by
    have hsum : x.length + m + T + 2 ≤ (ct + cw + 3) * M ^ D := by
      have hct : T ≤ ct * M ^ D := Nat.mul_le_mul_left ct hkt_big
      have hcw : m ≤ cw * M ^ D := Nat.mul_le_mul_left cw hkw_big
      have hx2 : x.length + 2 ≤ M ^ D := hMD
      calc x.length + m + T + 2 ≤ M ^ D + cw * M ^ D + ct * M ^ D := by
            clear * - hct hcw hx2; omega
        _ = (1 + cw + ct) * M ^ D := by ring
        _ ≤ (ct + cw + 3) * M ^ D := Nat.mul_le_mul_right _ (by omega)
    have hpow5 : (x.length + m + T + 2) ^ 5 ≤ (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := by
      have h5 : (M ^ D) ^ 5 ≤ M ^ (5 * D + 1) := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hM1 (by omega)
      calc _ ≤ ((ct + cw + 3) * M ^ D) ^ 5 := Nat.pow_le_pow_left hsum 5
        _ = (ct + cw + 3) ^ 5 * (M ^ D) ^ 5 := Nat.mul_pow _ _ 5
        _ ≤ (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := Nat.mul_le_mul_left _ h5
    calc bmTableauCompileBound V x.length m T
        ≤ cTab * (x.length + m + T + 2) ^ 5 := hcTab x.length m T
      _ ≤ cTab * ((ct + cw + 3) ^ 5 * M ^ (5 * D + 1)) := Nat.mul_le_mul_left _ hpow5
      _ = cTab * (ct + cw + 3) ^ 5 * M ^ (5 * D + 1) := by ring
  calc s ≤ _ := hs
    _ ≤ (20 * (kw + 2) + 20 * (cw + 1) + 60) * M ^ (5 * D + 1) +
          ((20 * (kt + 2) + 20 * (ct + 1) + 60) * M ^ (5 * D + 1) +
            cTab * (ct + cw + 3) ^ 5 * M ^ (5 * D + 1)) :=
        Nat.add_le_add hp0 (Nat.add_le_add hp1 htab_bd)
    _ = Btot * M ^ (5 * D + 1) := by dsimp [Btot]; ring

private theorem pairWord_nil_append (x w : Word) : pairWord x [] ++ w = pairWord x w := by
  simp [pairWord, List.append_assoc]

private theorem poly_scale_add1_bound (c k C K n : Nat) :
    c * (C * (n + 1) ^ K + 1) ^ k ≤ c * (C + 1) ^ k * (n + 1) ^ (K * k) := by
  have hn : 1 ≤ n + 1 := Nat.succ_pos _
  have h1 : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) hn
  have hsum : C * (n + 1) ^ K + 1 ≤ (C + 1) * (n + 1) ^ K := by
    calc C * (n + 1) ^ K + 1 ≤ C * (n + 1) ^ K + 1 * (n + 1) ^ K := by omega
      _ = (C + 1) * (n + 1) ^ K := by ring
  calc c * (C * (n + 1) ^ K + 1) ^ k
      ≤ c * ((C + 1) * (n + 1) ^ K) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum k)
    _ = c * ((C + 1) ^ k * ((n + 1) ^ K) ^ k) := by rw [Nat.mul_pow]
    _ = c * (C + 1) ^ k * (n + 1) ^ (K * k) := by rw [← Nat.pow_mul, Nat.mul_assoc]

private def yapVaux (p : Program) (c₃ k₃ ct kt : Nat) (z : Word) : Bool :=
  let inp := fstWord z
  let wReal := fstWord (sndWord z)
  let x := fstWord inp
  let uv := sndWord inp
  let u := fstWord uv
  let v := sndWord uv
  let pkt := bmTuple4 x u v wReal
  isPairWord z && isPairWord inp && isPairWord uv &&
    unaryLe wReal (List.replicate (c₃ * (x.length + 1) ^ k₃) true) &&
    !(bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true)

private theorem core_yapVaux (p : Program) (c₃ k₃ ct kt : Nat) :
    CorePolyTimeFn (fun z => [yapVaux p c₃ k₃ ct kt z]) := by
  have hEval : CorePolyTimeFn
      (fun pkt => [bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true]) :=
    (inBM_P_iff_corePolyTimeFn_singleton _).mp
      ((inBM_P_iff_clockedInBM_P _).mpr (bmEvaluate_eq_true_inP p ct kt))
  have hinp : CorePolyTimeFn fstWord := core_fst
  have hwR : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
  have hx : CorePolyTimeFn (fun z => fstWord (fstWord z)) := core_fst_of hinp
  have huv : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of hinp
  have hu : CorePolyTimeFn (fun z => fstWord (sndWord (fstWord z))) := core_fst_of huv
  have hv : CorePolyTimeFn (fun z => sndWord (sndWord (fstWord z))) := core_snd_of huv
  have hpkt := core_bmTuple4 hx hu hv hwR
  have hbm0 : CorePolyTimeFn (fun z =>
      [bmEvaluate p (bmTuple4 (fstWord (fstWord z)) (fstWord (sndWord (fstWord z)))
        (sndWord (sndWord (fstWord z))) (fstWord (sndWord z)))
        (ct * ((bmTuple4 (fstWord (fstWord z)) (fstWord (sndWord (fstWord z)))
          (sndWord (sndWord (fstWord z))) (fstWord (sndWord z))).length + 2) ^ kt) == some true]) :=
    core_comp hEval hpkt
  have hbm := core_notBit hbm0
  have hwBd := core_unaryLe (core_unaryId hwR) (core_polyUnary c₃ k₃ hx)
  have hp1 := core_andBit (core_isPairWord core_id) (core_isPairWord hinp)
  have hp2 := core_andBit hp1 (core_isPairWord huv)
  have hp3 := core_andBit hp2 hwBd
  exact (core_andBit hp3 hbm).of_eq fun z => by
    simp only [yapVaux, unaryLe_eq, List.length_replicate]

private def yapFTab (p_aux : Program) (cm km cT kT : Nat) (inp : Word) : Word :=
  bmTableauWord p_aux (pairWord inp [])
    (cm * ((pairWord inp []).length + 1) ^ km)
    (cT * ((pairWord inp []).length + 1) ^ kT)

private theorem core_yapFTab (p_aux : Program) (cm km cT kT : Nat) :
    CorePolyTimeFn (yapFTab p_aux cm km cT kT) :=
  (core_comp (core_bmTableauWord_monomial p_aux cm km cT kT)
    (core_pair core_id (core_const []))).of_eq fun _ => rfl

private theorem yapFTab_sat_iff (p p_aux : Program) (c₃ k₃ ct kt ct_aux kt_aux : Nat)
    (hp_aux : ∀ z, bmEvaluate p_aux z (ct_aux * (z.length + 2) ^ kt_aux) =
      some (yapVaux p c₃ k₃ ct kt z))
    (x u v : Word) :
    let cm := 2 * c₃ + 1
    let km := max k₃ 1
    let cT := ct_aux * (cm + 3) ^ kt_aux + 1
    let kT := km * kt_aux
    SATCertificate.satWord (yapFTab p_aux cm km cT kT (bmTuple3 x u v)) = true ↔
      ∃ w_real : Word, w_real.length ≤ c₃ * (x.length + 1) ^ k₃ ∧
        bmEvaluate p (bmTuple4 x u v w_real)
          (ct * ((bmTuple4 x u v w_real).length + 2) ^ kt) ≠ some true := by
  dsimp only
  set cm := 2 * c₃ + 1
  set km := max k₃ 1
  set cT := ct_aux * (cm + 3) ^ kt_aux + 1
  set kT := km * kt_aux
  let inp := bmTuple3 x u v
  let x0 := pairWord inp []
  let m0 := cm * (x0.length + 1) ^ km
  let T0 := cT * (x0.length + 1) ^ kT
  dsimp only [yapFTab]
  change SATCertificate.satWord (bmTableauWord p_aux x0 m0 T0) = true ↔ _
  rw [bmTableauWord_eq, SATCertificate.satWord_encodeFormula_iff,
    satisfiable_bmTableauFormula_iff]
  have hkm_pos : 1 ≤ km := le_max_right k₃ 1
  have hk₃_km : k₃ ≤ km := le_max_left k₃ 1
  have hx0_len : x0.length = 2 * inp.length + 1 := by
    dsimp only [x0]; rw [pairWord_length, List.length_nil]
  have hm0_lb : 2 * (c₃ * (inp.length + 1) ^ k₃) + 1 ≤ m0 := by
    have h1 : 1 ≤ (x0.length + 1) ^ km := Nat.one_le_pow km (x0.length + 1) (Nat.succ_pos _)
    have hpow : (inp.length + 1) ^ k₃ ≤ (x0.length + 1) ^ km :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) k₃)
        (Nat.pow_le_pow_right (Nat.succ_pos _) hk₃_km)
    have hmul : 2 * (c₃ * (inp.length + 1) ^ k₃) ≤ 2 * c₃ * (x0.length + 1) ^ km := by
      calc 2 * (c₃ * (inp.length + 1) ^ k₃) = (2 * c₃) * (inp.length + 1) ^ k₃ := by ring
        _ ≤ (2 * c₃) * (x0.length + 1) ^ km := Nat.mul_le_mul_left _ hpow
    dsimp only [m0, cm]
    calc 2 * (c₃ * (inp.length + 1) ^ k₃) + 1
        ≤ 2 * c₃ * (x0.length + 1) ^ km + 1 * (x0.length + 1) ^ km := by omega
      _ = (2 * c₃ + 1) * (x0.length + 1) ^ km := by ring
  have hEvalW : ∀ w : Word, w.length = m0 →
      BinaryMachine.evaluate p_aux (x0 ++ w) T0 = some (yapVaux p c₃ k₃ ct kt (pairWord inp w)) := by
    intro w hw
    have hz : x0 ++ w = pairWord inp w := pairWord_nil_append inp w
    have hT_le : ct_aux * ((pairWord inp w).length + 2) ^ kt_aux ≤ T0 := by
      have hx1 : x0.length + 2 ≤ 2 * (x0.length + 1) ^ km := by
        have h1x : x0.length + 1 ≤ (x0.length + 1) ^ km := by
          simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) hkm_pos
        omega
      have hz_len : (pairWord inp w).length + 2 ≤ (cm + 3) * (x0.length + 1) ^ km := by
        rw [← hz, List.length_append, hw]
        have : (cm + 3) * (x0.length + 1) ^ km =
            2 * (x0.length + 1) ^ km + cm * (x0.length + 1) ^ km + 1 * (x0.length + 1) ^ km := by
          ring
        omega
      have hpow_le : ((pairWord inp w).length + 2) ^ kt_aux ≤
          ((cm + 3) * (x0.length + 1) ^ km) ^ kt_aux :=
        Nat.pow_le_pow_left hz_len kt_aux
      calc ct_aux * ((pairWord inp w).length + 2) ^ kt_aux
          ≤ ct_aux * ((cm + 3) * (x0.length + 1) ^ km) ^ kt_aux :=
            Nat.mul_le_mul_left _ hpow_le
        _ = ct_aux * (cm + 3) ^ kt_aux * (x0.length + 1) ^ kT := by
            rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [kT]; ring
        _ ≤ T0 := Nat.mul_le_mul_right _ (by dsimp only [cT]; omega)
    have hbase := hp_aux (pairWord inp w)
    rw [bmEvaluate_eq_evaluate] at hbase
    rw [hz]
    exact evaluate_mono_fuel hT_le hbase
  have hinp_eq : inp = pairWord x (pairWord u v) := rfl
  have hinp_x : fstWord inp = x := by rw [hinp_eq, fstWord_pairWord]
  have hinp_u : fstWord (sndWord inp) = u := by
    rw [hinp_eq, sndWord_pairWord, fstWord_pairWord]
  have hinp_v : sndWord (sndWord inp) = v := by
    rw [hinp_eq, sndWord_pairWord, sndWord_pairWord]
  have hpair1 : isPairWord inp = true := by rw [hinp_eq]; exact isPairWord_pairWord _ _
  have hpair2 : isPairWord (sndWord inp) = true := by
    rw [hinp_eq, sndWord_pairWord]; exact isPairWord_pairWord _ _
  constructor
  · rintro ⟨w, hw, hev⟩
    rw [hEvalW w hw, Option.some.injEq] at hev
    dsimp only [yapVaux] at hev
    rw [fstWord_pairWord, sndWord_pairWord, hinp_x, hinp_u, hinp_v,
      isPairWord_pairWord, hpair1, hpair2] at hev
    simp only [Bool.true_and, Bool.and_eq_true, unaryLe_eq, List.length_replicate,
      decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hev
    exact ⟨fstWord w, hev.1, hev.2⟩
  · rintro ⟨wReal, hwReal, hne⟩
    have hx_le : x.length ≤ inp.length := by
      rw [← hinp_x]; exact fstWord_length_le inp
    have hpow_inp : c₃ * (x.length + 1) ^ k₃ ≤ c₃ * (inp.length + 1) ^ k₃ :=
      Nat.mul_le_mul_left c₃ (Nat.pow_le_pow_left (by omega) k₃)
    have hfit : 2 * wReal.length + 1 ≤ m0 := by omega
    let pad := List.replicate (m0 - (2 * wReal.length + 1)) false
    let w := pairWord wReal pad
    have hw_len : w.length = m0 := by
      dsimp only [w, pad]; rw [pairWord_length, List.length_replicate]; omega
    refine ⟨w, hw_len, ?_⟩
    rw [hEvalW w hw_len, Option.some.injEq]
    dsimp only [yapVaux]
    rw [fstWord_pairWord, sndWord_pairWord, show fstWord w = wReal from fstWord_pairWord _ _,
      hinp_x, hinp_u, hinp_v, isPairWord_pairWord, hpair1, hpair2]
    simp only [Bool.true_and, Bool.and_eq_true, unaryLe_eq, List.length_replicate,
      decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    exact ⟨hwReal, hne⟩

private theorem yapFTab_len_bound (f_tab : Word → Word) (C_f K_f c₁ k₁ c₂ k₂ : Nat)
    (hf : ∀ inp, (f_tab inp).length ≤ C_f * (inp.length + 1) ^ K_f)
    (x u v : Word) (hu : u.length ≤ c₁ * (x.length + 1) ^ k₁)
    (hv : v.length ≤ c₂ * (x.length + 1) ^ k₂) :
    let K_uv := max (max k₁ k₂) 1
    let C_uv := 2 * c₁ + c₂ + 5
    let C_M := C_f * C_uv ^ K_f + 1
    let K_M := max (K_f * K_uv) 1
    (f_tab (bmTuple3 x u v)).length ≤ C_M * (x.length + 1) ^ K_M := by
  dsimp only
  set K_uv := max (max k₁ k₂) 1
  set C_uv := 2 * c₁ + c₂ + 5
  set C_M := C_f * C_uv ^ K_f + 1
  set K_M := max (K_f * K_uv) 1
  have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hKuv1 : 1 ≤ K_uv := le_max_right _ _
  have hx_uv : x.length + 1 ≤ (x.length + 1) ^ K_uv := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hn1 hKuv1
  have hu_uv : u.length ≤ c₁ * (x.length + 1) ^ K_uv :=
    hu.trans (Nat.mul_le_mul_left c₁
      (Nat.pow_le_pow_right hn1 (le_trans (le_max_left k₁ k₂) (le_max_left _ _))))
  have hv_uv : v.length ≤ c₂ * (x.length + 1) ^ K_uv :=
    hv.trans (Nat.mul_le_mul_left c₂
      (Nat.pow_le_pow_right hn1 (le_trans (le_max_right k₁ k₂) (le_max_left _ _))))
  have hinp_bd : (bmTuple3 x u v).length + 1 ≤ C_uv * (x.length + 1) ^ K_uv := by
    have hlen3 : (bmTuple3 x u v).length = 2 * x.length + 1 + (2 * u.length + 1 + v.length) := by
      dsimp only [bmTuple3]; simp only [← pairWord_eq_pairProof, pairWord_length]; omega
    have h1uv : 1 ≤ (x.length + 1) ^ K_uv := Nat.one_le_pow K_uv (x.length + 1) hn1
    dsimp only [C_uv]
    calc (bmTuple3 x u v).length + 1
        = 2 * x.length + 2 + 2 * u.length + v.length + 1 := by omega
      _ ≤ 2 * (x.length + 1) ^ K_uv + 2 * c₁ * (x.length + 1) ^ K_uv +
            c₂ * (x.length + 1) ^ K_uv + 1 * (x.length + 1) ^ K_uv := by
          have : 2 * (x.length + 1) ≤ 2 * (x.length + 1) ^ K_uv := Nat.mul_le_mul_left 2 hx_uv
          have : 2 * u.length ≤ 2 * c₁ * (x.length + 1) ^ K_uv := by
            calc 2 * u.length ≤ 2 * (c₁ * (x.length + 1) ^ K_uv) := Nat.mul_le_mul_left 2 hu_uv
              _ = 2 * c₁ * (x.length + 1) ^ K_uv := by ring
          omega
      _ = (2 * c₁ + c₂ + 3) * (x.length + 1) ^ K_uv := by ring
      _ ≤ (2 * c₁ + c₂ + 5) * (x.length + 1) ^ K_uv := Nat.mul_le_mul_right _ (by omega)
  have hft := hf (bmTuple3 x u v)
  calc (f_tab (bmTuple3 x u v)).length
      ≤ C_f * ((bmTuple3 x u v).length + 1) ^ K_f := hft
    _ ≤ C_f * (C_uv * (x.length + 1) ^ K_uv) ^ K_f :=
        Nat.mul_le_mul_left C_f (Nat.pow_le_pow_left hinp_bd K_f)
    _ = C_f * C_uv ^ K_f * (x.length + 1) ^ (K_f * K_uv) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    _ ≤ C_M * (x.length + 1) ^ K_M := by
        have hpow : (x.length + 1) ^ (K_f * K_uv) ≤ (x.length + 1) ^ K_M :=
          Nat.pow_le_pow_right hn1 (le_max_left _ _)
        calc C_f * C_uv ^ K_f * (x.length + 1) ^ (K_f * K_uv)
            ≤ C_f * C_uv ^ K_f * (x.length + 1) ^ K_M := Nat.mul_le_mul_left _ hpow
          _ ≤ C_M * (x.length + 1) ^ K_M :=
              Nat.mul_le_mul_right _ (by dsimp only [C_M]; omega)

private def yapVerifyBr0 (Vu : Word → Word) (MU YU a' qBody : Word) : Bool :=
  let φ := fstWord qBody
  let yw := sndWord qBody
  let y := fstWord yw
  let w := sndWord yw
  if isPairWord qBody && isPairWord yw &&
      (List.replicate φ.length true == MU) && unaryLe y YU &&
      (List.replicate w.length true == MU) then
    if Vu (pairWord (pairWord φ a') y) == [true] then
      evalFormulaWord φ w == [false]
    else true
  else true

private theorem core_yapVerifyBr0 {Vu : Word → Word} (hVu : CorePolyTimeFn Vu)
    {MUfn YUfn a'Fn qBodyFn : Word → Word}
    (hMU : CorePolyTimeFn MUfn) (hYU : CorePolyTimeFn YUfn)
    (ha' : CorePolyTimeFn a'Fn) (hqB : CorePolyTimeFn qBodyFn) :
    CorePolyTimeFn (fun pkt => [yapVerifyBr0 Vu (MUfn pkt) (YUfn pkt) (a'Fn pkt) (qBodyFn pkt)]) := by
  have hφ := core_fst_of hqB
  have hyw := core_snd_of hqB
  have hy := core_fst_of hyw
  have hw := core_snd_of hyw
  have hVuEq := core_eq (core_comp hVu (core_pair (core_pair hφ ha') hy)) (core_const [true])
  have hEvEq := core_eq (core_evalFormulaWord hφ hw) (core_const [false])
  have hEval := core_orBit (core_notBit hVuEq) hEvEq
  have hOk := core_andBit
    (core_andBit
      (core_andBit (core_andBit (core_isPairWord hqB) (core_isPairWord hyw))
        (core_eq (core_unaryId hφ) hMU))
      (core_unaryLe hy hYU))
    (core_eq (core_unaryId hw) hMU)
  exact (core_orBit (core_notBit hOk) hEval).of_eq fun z => by
    dsimp only [yapVerifyBr0]
    cases (isPairWord (qBodyFn z) && isPairWord (sndWord (qBodyFn z)) &&
        (List.replicate (fstWord (qBodyFn z)).length true == MUfn z) &&
        unaryLe (fstWord (sndWord (qBodyFn z))) (YUfn z) &&
        (List.replicate (sndWord (sndWord (qBodyFn z))).length true == MUfn z)) <;>
      cases Vu (pairWord (pairWord (fstWord (qBodyFn z)) (a'Fn z))
        (fstWord (sndWord (qBodyFn z)))) == [true] <;>
      cases evalFormulaWord (fstWord (qBodyFn z)) (sndWord (sndWord (qBodyFn z))) == [false] <;>
      rfl

private def yapVerifyBr1 (Vu : Word → Word) (p_aux : Program)
    (cm km cT kT : Nat) (MU YU UU VU x a' u z : Word) : Bool :=
  if unaryLe u UU then
    let v := fstWord z
    let y := sndWord z
    let φ := padSatFormula (yapFTab p_aux cm km cT kT (bmTuple3 x u v)) MU
    isPairWord z && unaryLe v VU && unaryLe y YU &&
      (Vu (pairWord (pairWord φ a') y) == [true])
  else true

private theorem core_yapVerifyBr1 {Vu : Word → Word} (hVu : CorePolyTimeFn Vu)
    (p_aux : Program) (cm km cT kT : Nat)
    {MUfn YUfn UUfn VUfn xFn a'Fn uFn zFn : Word → Word}
    (hMU : CorePolyTimeFn MUfn) (hYU : CorePolyTimeFn YUfn)
    (hUU : CorePolyTimeFn UUfn) (hVU : CorePolyTimeFn VUfn)
    (hx : CorePolyTimeFn xFn) (ha' : CorePolyTimeFn a'Fn)
    (hu : CorePolyTimeFn uFn) (hz : CorePolyTimeFn zFn) :
    CorePolyTimeFn (fun pkt =>
      [yapVerifyBr1 Vu p_aux cm km cT kT (MUfn pkt) (YUfn pkt) (UUfn pkt) (VUfn pkt)
        (xFn pkt) (a'Fn pkt) (uFn pkt) (zFn pkt)]) := by
  have hv := core_fst_of hz
  have hy := core_snd_of hz
  have hφ := core_padSatFormula
    (core_comp (core_yapFTab p_aux cm km cT kT) (core_bmTuple3 hx hu hv)) hMU
  have hInner := core_andBit
    (core_andBit (core_isPairWord hz) (core_unaryLe hv hVU))
    (core_andBit (core_unaryLe hy hYU)
      (core_eq (core_comp hVu (core_pair (core_pair hφ ha') hy)) (core_const [true])))
  exact (core_orBit (core_notBit (core_unaryLe hu hUU)) hInner).of_eq fun _ => by
    dsimp only [yapVerifyBr1]
    cases unaryLe _ _ <;> cases isPairWord _ <;> cases unaryLe _ _ <;>
      cases unaryLe _ _ <;> cases Vu _ == [true] <;> rfl

private def yapVerifyFn (Vu : Word → Word) (p_aux : Program)
    (cm km cT kT C_M K_M cw kw c₁ k₁ c₂ k₂ : Nat) (pkt : Word) : Bool :=
  let x := fstWord pkt
  let a' := fstWord (sndWord pkt)
  let q := fstWord (sndWord (sndWord pkt))
  let z := sndWord (sndWord (sndWord pkt))
  let MU := List.replicate (C_M * (x.length + 1) ^ K_M) true
  let YU := List.replicate (cw * (MU.length + 1) ^ kw) true
  let UU := List.replicate (c₁ * (x.length + 1) ^ k₁) true
  let VU := List.replicate (c₂ * (x.length + 1) ^ k₂) true
  let qTag := fstWord q
  let qBody := sndWord q
  if !(isPairWord q) then true
  else if qTag == [false] then yapVerifyBr0 Vu MU YU a' qBody
  else if qTag == [true] then yapVerifyBr1 Vu p_aux cm km cT kT MU YU UU VU x a' qBody z
  else true

private theorem core_yapVerifyFn {Vu : Word → Word} (hVu : CorePolyTimeFn Vu)
    (p_aux : Program) (cm km cT kT C_M K_M cw kw c₁ k₁ c₂ k₂ : Nat) :
    CorePolyTimeFn (fun pkt => [yapVerifyFn Vu p_aux cm km cT kT C_M K_M cw kw c₁ k₁ c₂ k₂ pkt]) := by
  have hx : CorePolyTimeFn fstWord := core_fst
  have ha' : CorePolyTimeFn (fun pkt => fstWord (sndWord pkt)) := core_fst_of core_snd
  have hq : CorePolyTimeFn (fun pkt => fstWord (sndWord (sndWord pkt))) :=
    core_fst_of (core_snd_of core_snd)
  have hz : CorePolyTimeFn (fun pkt => sndWord (sndWord (sndWord pkt))) :=
    core_snd_of (core_snd_of core_snd)
  have hMU : CorePolyTimeFn (fun pkt =>
      List.replicate (C_M * ((fstWord pkt).length + 1) ^ K_M) true) :=
    core_polyUnary C_M K_M hx
  have hYU : CorePolyTimeFn (fun pkt =>
      List.replicate
        (cw * ((List.replicate (C_M * ((fstWord pkt).length + 1) ^ K_M) true).length + 1) ^ kw)
        true) :=
    core_polyUnary cw kw hMU
  have hUU : CorePolyTimeFn (fun pkt =>
      List.replicate (c₁ * ((fstWord pkt).length + 1) ^ k₁) true) :=
    core_polyUnary c₁ k₁ hx
  have hVU : CorePolyTimeFn (fun pkt =>
      List.replicate (c₂ * ((fstWord pkt).length + 1) ^ k₂) true) :=
    core_polyUnary c₂ k₂ hx
  have hqTag := core_fst_of hq
  have hqBody := core_snd_of hq
  have hBr0 := core_yapVerifyBr0 hVu hMU hYU ha' hqBody
  have hBr1 := core_yapVerifyBr1 hVu p_aux cm km cT kT hMU hYU hUU hVU hx ha' hqBody hz
  have hNotT := core_iteBool (core_eq hqTag (core_const [true])) hBr1 (core_const [true])
  have hNotF := core_iteBool (core_eq hqTag (core_const [false])) hBr0 hNotT
  exact (core_iteBool (core_notBit (core_isPairWord hq)) (core_const [true]) hNotF).of_eq
    fun pkt => by
      dsimp only [yapVerifyFn]
      cases isPairWord (fstWord (sndWord (sndWord pkt))) <;>
        cases (fstWord (fstWord (sndWord (sndWord pkt))) == [false]) <;>
        cases (fstWord (fstWord (sndWord (sndWord pkt))) == [true]) <;>
        rfl

/-- **Yap (1983) Third-Level Polynomial Hierarchy Collapse**: if `SAT` (`SATCertificate.satWord`)
lies in `coNP/poly` (`InCoNPPoly`), then `InBM_Pi3 L → ClockedAlternationCore.InBM_Sigma3 L`
for every language `L : Word → Bool`. -/
theorem satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3
    (hsat : InCoNPPoly SATCertificate.satWord) {L : Word → Bool}
    (hL : InBM_Pi3 L) :
    ClockedAlternationCore.InBM_Sigma3 L := by
  obtain ⟨Vu, ca, ka, cw, kw, adv, hVu, hadv, hunsat⟩ :=
    (satWord_in_coNPPoly_iff_unsat_in_npPoly).mp hsat
  have hVuCore : CorePolyTimeFn Vu := (corePolyTimeFn_iff_bmPolyTimeFn Vu).mpr hVu
  obtain ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, hLspec⟩ := hL
  obtain ⟨p_aux, ct_aux, kt_aux, hp_aux⟩ :=
    (inBM_P_iff_clockedInBM_P (yapVaux p c₃ k₃ ct kt)).mp
      ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_yapVaux p c₃ k₃ ct kt))
  let cm := 2 * c₃ + 1
  let km := max k₃ 1
  let cT := ct_aux * (cm + 3) ^ kt_aux + 1
  let kT := km * kt_aux
  rcases core_yapFTab p_aux cm km cT kT with ⟨wft⟩
  let C_f := wft.coeff
  let K_f := wft.deg
  let K_uv := max (max k₁ k₂) 1
  let C_uv := 2 * c₁ + c₂ + 5
  let C_M := C_f * C_uv ^ K_f + 1
  let K_M := max (K_f * K_uv) 1
  let M : Nat → Nat := fun n => C_M * (n + 1) ^ K_M
  let c₁' := ca * (C_M + 1) ^ ka
  let k₁' := K_M * ka
  let cwM := cw * (C_M + 1) ^ kw
  let kwM := K_M * kw
  let c₂' := 3 * C_M + 2 * cwM + c₁ + 8
  let k₂' := max (max K_M kwM) k₁
  let c₃' := 2 * c₂ + cwM + 1
  let k₃' := max k₂ kwM
  let yapVerify := yapVerifyFn Vu p_aux cm km cT kT C_M K_M cw kw c₁ k₁ c₂ k₂
  have hYapInP : ClockedAlternationCore.InBM_P yapVerify :=
    (inBM_P_iff_clockedInBM_P yapVerify).mp
      ((inBM_P_iff_corePolyTimeFn_singleton yapVerify).mpr
        (core_yapVerifyFn hVuCore p_aux cm km cT kT C_M K_M cw kw c₁ k₁ c₂ k₂))
  refine (inBM_Sigma3_iff_quant L).mpr ⟨yapVerify, c₁', k₁', c₂', k₂', c₃', k₃', hYapInP, fun x => ?_⟩
  have hy_bd_fn : ∀ n, cw * (M n + 1) ^ kw ≤ cwM * (n + 1) ^ kwM := fun n =>
    poly_scale_add1_bound cw kw C_M K_M n
  have ha_bd_fn : ∀ n, ca * (M n + 1) ^ ka ≤ c₁' * (n + 1) ^ k₁' := fun n =>
    poly_scale_add1_bound ca ka C_M K_M n
  have hTabEq : ∀ (x₀ u v : Word),
      SATCertificate.satWord (yapFTab p_aux cm km cT kT (bmTuple3 x₀ u v)) = true ↔
        ∃ w_real : Word, w_real.length ≤ c₃ * (x₀.length + 1) ^ k₃ ∧
          bmEvaluate p (bmTuple4 x₀ u v w_real)
            (ct * ((bmTuple4 x₀ u v w_real).length + 2) ^ kt) ≠ some true :=
    fun x₀ u v => yapFTab_sat_iff p p_aux c₃ k₃ ct kt ct_aux kt_aux hp_aux x₀ u v
  have hM_bound : ∀ x₀ u v : Word,
      u.length ≤ c₁ * (x₀.length + 1) ^ k₁ →
      v.length ≤ c₂ * (x₀.length + 1) ^ k₂ →
      (yapFTab p_aux cm km cT kT (bmTuple3 x₀ u v)).length ≤ M x₀.length :=
    fun x₀ u v hu hv =>
      yapFTab_len_bound (yapFTab p_aux cm km cT kT) C_f K_f c₁ k₁ c₂ k₂ wft.len_le x₀ u v hu hv
  have hbm4 : ∀ a b c d : Word,
      bmTuple4 a b c d = pairWord a (pairWord b (pairWord c d)) := fun _ _ _ _ => rfl
  constructor
  · intro hLx
    have hAll := (hLspec x).mp hLx
    let a' := adv (M x.length)
    have ha'len : a'.length ≤ c₁' * (x.length + 1) ^ k₁' :=
      (hadv (M x.length)).trans (ha_bd_fn x.length)
    refine ⟨a', ha'len, fun q _hqlen => ?_⟩
    by_cases hqp : isPairWord q = false
    · refine ⟨[], Nat.zero_le _, ?_⟩
      dsimp only [yapVerify, yapVerifyFn]
      rw [hbm4, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        fstWord_pairWord, sndWord_pairWord]
      simp [hqp]
    · have hqpT : isPairWord q = true := Bool.eq_true_of_not_eq_false hqp
      by_cases htagF : fstWord q = [false]
      · refine ⟨[], Nat.zero_le _, ?_⟩
        dsimp only [yapVerify, yapVerifyFn, yapVerifyBr0]
        rw [hbm4, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          fstWord_pairWord, sndWord_pairWord, hqpT, Bool.not_true, htagF]
        simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        split_ifs with hcond hVuEq
        · simp only [Bool.and_eq_true, beq_iff_eq, unaryLe_eq, List.length_replicate,
            decide_eq_true_eq] at hcond
          have hφlen : (fstWord (sndWord q)).length = M x.length := by
            have := congrArg List.length hcond.1.1.2
            simpa [List.length_replicate, M] using this
          have hyLen : (fstWord (sndWord (sndWord q))).length ≤
              cw * ((fstWord (sndWord q)).length + 1) ^ kw := by
            rw [hφlen]; simpa [List.length_replicate, M] using hcond.1.2
          have hUnsatφ : unsatWord (fstWord (sndWord q)) = true := by
            refine (hunsat (fstWord (sndWord q))).mpr ⟨fstWord (sndWord (sndWord q)), hyLen, ?_⟩
            rw [beq_iff_eq] at hVuEq
            rw [hφlen]
            exact hVuEq
          have hSatF : SATCertificate.satWord (fstWord (sndWord q)) = false := by
            dsimp only [unsatWord] at hUnsatφ
            cases hsw : SATCertificate.satWord (fstWord (sndWord q)) <;> simp_all
          rw [beq_iff_eq]
          exact evalFormulaWord_of_satWord_false hSatF _
        · rfl
        · rfl
      · by_cases htagT : fstWord q = [true]
        · have hft : ([true] == [false]) = false := rfl
          by_cases huBd : (sndWord q).length ≤ c₁ * (x.length + 1) ^ k₁
          · obtain ⟨v, hvlen, hvw⟩ := hAll (sndWord q) huBd
            have hAuxF : SATCertificate.satWord
                (yapFTab p_aux cm km cT kT (bmTuple3 x (sndWord q) v)) = false := by
              by_contra hne
              have htrue : SATCertificate.satWord
                  (yapFTab p_aux cm km cT kT (bmTuple3 x (sndWord q) v)) = true :=
                Bool.eq_true_of_not_eq_false hne
              obtain ⟨wR, hwR, hwBad⟩ := (hTabEq x (sndWord q) v).mp htrue
              exact hwBad (hvw wR hwR)
            let φ := padSatFormula (yapFTab p_aux cm km cT kT (bmTuple3 x (sndWord q) v))
              (List.replicate (M x.length) true)
            have hMle := hM_bound x (sndWord q) v huBd hvlen
            have hφspec : φ.length = M x.length ∧ SATCertificate.satWord φ = false := by
              dsimp only [yapFTab] at hMle
              rw [bmTableauWord_eq] at hMle
              have hsp := padSatFormula_encodeFormula_spec _ (M x.length) hMle
              dsimp only [φ, yapFTab]
              rw [bmTableauWord_eq, hsp.2.1, hsp.2.2, ← bmTableauWord_eq]
              exact ⟨rfl, hAuxF⟩
            have hUnsatφ : unsatWord φ = true := by simp [unsatWord, hφspec.2]
            obtain ⟨y, hylen, hyVu⟩ := (hunsat φ).mp hUnsatφ
            rw [hφspec.1] at hylen
            have hy_poly : y.length ≤ cwM * (x.length + 1) ^ kwM := hylen.trans (hy_bd_fn x.length)
            have hzlen : (pairWord v y).length ≤ c₃' * (x.length + 1) ^ k₃' := by
              have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
              have hv' : v.length ≤ c₂ * (x.length + 1) ^ k₃' :=
                hvlen.trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
              have hy' : y.length ≤ cwM * (x.length + 1) ^ k₃' :=
                hy_poly.trans (Nat.mul_le_mul_left cwM (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
              have h1k : 1 ≤ (x.length + 1) ^ k₃' := Nat.one_le_pow k₃' (x.length + 1) hn1
              calc (pairWord v y).length = 2 * v.length + 1 + y.length := by
                    rw [pairWord_length]; omega
                _ ≤ 2 * (c₂ * (x.length + 1) ^ k₃') + 1 * (x.length + 1) ^ k₃' +
                      cwM * (x.length + 1) ^ k₃' := by omega
                _ = (2 * c₂ + cwM + 1) * (x.length + 1) ^ k₃' := by ring
            refine ⟨pairWord v y, hzlen, ?_⟩
            dsimp only [yapVerify, yapVerifyFn, yapVerifyBr1]
            rw [hbm4, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
              fstWord_pairWord, sndWord_pairWord, hqpT, Bool.not_true, htagT, hft]
            simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, unaryLe_eq,
              List.length_replicate, decide_eq_true_eq, huBd, fstWord_pairWord, sndWord_pairWord,
              isPairWord_pairWord, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
            refine ⟨⟨hvlen, hylen⟩, ?_⟩
            rw [show padSatFormula (yapFTab p_aux cm km cT kT (bmTuple3 x (sndWord q) v))
                (List.replicate (C_M * (x.length + 1) ^ K_M) true) = φ from rfl]
            simpa only [hφspec.1, a'] using hyVu
          · refine ⟨[], Nat.zero_le _, ?_⟩
            dsimp only [yapVerify, yapVerifyFn, yapVerifyBr1]
            rw [hbm4, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
              fstWord_pairWord, sndWord_pairWord, hqpT, Bool.not_true, htagT, hft]
            simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, unaryLe_eq,
              List.length_replicate]
            simp [huBd]
        · refine ⟨[], Nat.zero_le _, ?_⟩
          have hnf : (fstWord q == [false]) = false := beq_false_of_ne htagF
          have hnt : (fstWord q == [true]) = false := beq_false_of_ne htagT
          dsimp only [yapVerify, yapVerifyFn]
          rw [hbm4, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            fstWord_pairWord, sndWord_pairWord, hqpT, Bool.not_true, hnf, hnt]
          rfl
  · rintro ⟨a', _ha'len, hq⟩
    refine (hLspec x).mpr fun u huBd => ?_
    have hq1_len : (pairWord [true] u).length ≤ c₂' * (x.length + 1) ^ k₂' := by
      have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
      have h1k : 1 ≤ (x.length + 1) ^ k₂' := Nat.one_le_pow k₂' (x.length + 1) hn1
      have hu' : u.length ≤ c₁ * (x.length + 1) ^ k₂' :=
        huBd.trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
      calc (pairWord [true] u).length
          = 3 + u.length := by rw [pairWord_length, List.length_singleton]; omega
        _ ≤ 3 * (x.length + 1) ^ k₂' + c₁ * (x.length + 1) ^ k₂' := by omega
        _ = (3 + c₁) * (x.length + 1) ^ k₂' := by ring
        _ ≤ c₂' * (x.length + 1) ^ k₂' := Nat.mul_le_mul_right _ (by dsimp only [c₂']; omega)
    obtain ⟨z, _hzlen, hzOk⟩ := hq (pairWord [true] u) hq1_len
    dsimp only [yapVerify, yapVerifyFn, yapVerifyBr1] at hzOk
    rw [hbm4, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
      fstWord_pairWord, sndWord_pairWord, isPairWord_pairWord, Bool.not_true,
      fstWord_pairWord, sndWord_pairWord] at hzOk
    have htf : ([true] == [false]) = false := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, htf, beq_self_eq_true, unaryLe_eq,
      List.length_replicate, decide_eq_true_eq, huBd, Bool.and_eq_true, beq_iff_eq] at hzOk
    rcases hzOk with ⟨⟨⟨_hzp, hvBd⟩, hyBd⟩, hVuT⟩
    let v := fstWord z
    let y := sndWord z
    let φ := padSatFormula (yapFTab p_aux cm km cT kT (bmTuple3 x u v))
      (List.replicate (M x.length) true)
    refine ⟨v, hvBd, fun wR hwR => ?_⟩
    by_contra hBad
    have hTabSat : SATCertificate.satWord (yapFTab p_aux cm km cT kT (bmTuple3 x u v)) = true :=
      (hTabEq x u v).mpr ⟨wR, hwR, hBad⟩
    have hMle := hM_bound x u v huBd hvBd
    have hφspec : φ.length = M x.length ∧ SATCertificate.satWord φ = true := by
      dsimp only [yapFTab] at hMle
      rw [bmTableauWord_eq] at hMle
      have hsp := padSatFormula_encodeFormula_spec _ (M x.length) hMle
      dsimp only [φ, yapFTab]
      rw [bmTableauWord_eq, hsp.2.1, hsp.2.2, ← bmTableauWord_eq]
      exact ⟨rfl, hTabSat⟩
    rcases hdec : decodeFormula φ with _ | ⟨nv, f⟩
    · have := SATCertificate.satWord_malformed hdec
      rw [hφspec.2] at this; cases this
    · have hφEnc := SATCertificate.decodeFormula_sound hdec
      have hsatF : SATCertificate.satWord (encodeFormula f) = true := by
        simpa [hφEnc] using hφspec.2
      obtain ⟨α, hα⟩ := (SATCertificate.satWord_encodeFormula_iff f).mp hsatF
      have hnv_le : nv ≤ M x.length := by
        have hlen := congrArg List.length hφEnc
        simp only [encodeFormula, List.length_append, SATCertificate.unary_length, hφspec.1] at hlen
        omega
      let wChk : Word := List.ofFn fun i : Fin (M x.length) =>
        if h : i.val < nv then α ⟨i.val, h⟩ else false
      have hwChk_len : wChk.length = M x.length := List.length_ofFn
      have hevChk : evalFormulaWord φ wChk = [true] := by
        rw [hφEnc]
        rw [evalFormulaWord_encodeFormula f wChk α fun i => ?_]
        · simp [hα]
        · have hiM : i.val < M x.length := Nat.lt_of_lt_of_le i.isLt hnv_le
          dsimp only [wChk]
          rw [← List.getElem_eq_getD (h := by simp [hiM])]
          simp [List.getElem_ofFn, i.isLt]
      let q0 := pairWord [false] (pairWord φ (pairWord y wChk))
      have hq0_len : q0.length ≤ c₂' * (x.length + 1) ^ k₂' := by
        have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
        have hM' : M x.length ≤ C_M * (x.length + 1) ^ k₂' :=
          Nat.mul_le_mul_left C_M
            (Nat.pow_le_pow_right hn1 (le_trans (le_max_left K_M kwM) (le_max_left _ _)))
        have hy_poly : y.length ≤ cwM * (x.length + 1) ^ k₂' :=
          (hyBd.trans (hy_bd_fn x.length)).trans
            (Nat.mul_le_mul_left cwM
              (Nat.pow_le_pow_right hn1 (le_trans (le_max_right K_M kwM) (le_max_left _ _))))
        have h1k : 1 ≤ (x.length + 1) ^ k₂' := Nat.one_le_pow k₂' (x.length + 1) hn1
        calc q0.length = 2 * (M x.length) + 2 * y.length + M x.length + 5 := by
              dsimp only [q0]
              simp only [pairWord_length, List.length_singleton, hφspec.1, hwChk_len]
              omega
          _ ≤ 3 * (C_M * (x.length + 1) ^ k₂') + 2 * (cwM * (x.length + 1) ^ k₂') +
                5 * (x.length + 1) ^ k₂' := by omega
          _ = (3 * C_M + 2 * cwM + 5) * (x.length + 1) ^ k₂' := by ring
          _ ≤ c₂' * (x.length + 1) ^ k₂' := Nat.mul_le_mul_right _ (by dsimp only [c₂']; omega)
      obtain ⟨z0, _hz0len, hz0Ok⟩ := hq q0 hq0_len
      dsimp only [yapVerify, yapVerifyFn, yapVerifyBr0] at hz0Ok
      rw [hbm4, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        fstWord_pairWord, sndWord_pairWord] at hz0Ok
      dsimp only [q0] at hz0Ok
      rw [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
        sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, isPairWord_pairWord,
        isPairWord_pairWord] at hz0Ok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
        unaryLe_eq, List.length_replicate, decide_eq_true_eq, hφspec.1, hwChk_len,
        show (List.replicate (M x.length) true == List.replicate (C_M * (x.length + 1) ^ K_M) true) =
          true from beq_self_eq_true _, Bool.and_true, beq_iff_eq] at hz0Ok
      have hVuT0 : Vu (pairWord (pairWord φ a') y) = [true] := by
        simpa only [φ, M] using hVuT
      rw [hVuT0] at hz0Ok
      simp only [↓reduceIte, hevChk] at hz0Ok
      split_ifs at hz0Ok with hcond0
      · cases hz0Ok
      · exfalso; apply hcond0; simpa only [M] using hyBd

/-- Symmetric corollary under `SAT ∈ coNP/poly`: `ClockedAlternationCore.InBM_Sigma3` and
`InBM_Pi3` coincide (`InBM_Sigma3 L ↔ InBM_Pi3 L`) for every language `L`. -/
theorem satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3
    (hsat : InCoNPPoly SATCertificate.satWord) (L : Word → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ InBM_Pi3 L := by
  constructor
  · intro hS
    have hPiComp : InBM_Pi3 (fun x => !L x) := (inBM_Pi3_comp_iff_inBM_Sigma3 L).mpr hS
    have hSiComp := satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3 hsat hPiComp
    exact (inBM_Sigma3_comp_iff_inBM_Pi3 L).mp hSiComp
  · exact satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3 hsat

end PNP.YapThirdLevelCollapseCore

