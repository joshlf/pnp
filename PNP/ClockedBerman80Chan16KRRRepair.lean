/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ClockedStage2eRefutationsAndCatalyticCore

/-!
# Clocked Repairs for Berman '80 (`STA`), Chan '16 (`Max-CSP`), and KRR '14 (`MIP^{NS}`)

This module provides the clocked, finite-state, polynomial-time repairs and unconditional
anti-collapse theorems for the remaining three complexity models analyzed in Stage 2e:

1. **Berman '80 (`Section 1`, *TCS* 11(1):71–77, 1980, `doi:10.1016/0304-3975(80)90037-7`):**
   - Re-exports `refute_berman80_inSTA_Pres_collapse` (`InSTA_Pres (fun _ => 0) (fun _ => 0)`).
   - Defines prefix-free binary serialization `encodePresForm` / `decodePresForm` with exact
     round-trip `decodePresForm_encodePresForm`.
   - **Layer A (`UniformHoistedSTA_Pres`):** Hoists configuration type `PresForm ⊕ Aux` with fixed
     root `Sum.inl φ` and `φ`-independent start mode `.exist`. Proves depth-`0` blindness
     (`¬ UniformHoistedSTA_Pres (fun _ => 0) (fun _ => 0)`), explicitly proves that depth-`1`
     collapses via `Aux := Bool` (`uniformHoistedSTA_d1_collapse`), and embeds Berman's
     doubly-exponential `presburgerATM` upper bound into `UniformHoistedSTA_Pres`.
   - **Layer B (`ClockedTapeSTA_Pres` / `ClockedTapeSTA`):** Replaces abstract configuration-graph
     roots with physical `Type 0` finite-state `CanonicalTapeATM`s (`TapeATM (Fin q) (Fin γ)`)
     reading `encodePresForm φ`, bounded simultaneously in tree depth `T` and active mode
     alternations `A` (`traceAlts`). Proves both `t = 0` and `t = 1` input-head blindness,
     unconditional Cantor anti-collapse across **all** clock pairs `(T, A)` (both on `Word → Bool`
     and on `PresForm → Bool`), and constructive non-vacuity via finite-state `TapeATM` witnesses.
2. **Chan '16 (`Section 2`, *J. ACM* 63(3):27, 2016, `doi:10.1145/2873054`):**
   - Re-exports `refute_chan16_gapReduction_collapse` and `refute_chan16_and2_falsely_approx_resistant`.
   - Defines prefix-free binary serialization `encodeBInstance` / `decodeBInstance` with exact
     round-trip `decodeBInstance_encodeBInstance`.
   - Defines `ClockedGapReduction` and `ClockedChan16Statement`, adding uniform clocked
     `BMPolyTimeFn` generation of `(nvars x, inst x)` to the live `GapReduction` interface.
   - Proves unconditional Cantor anti-collapse whenever `s < c` (`clocked_chan16_anti_collapse`),
     explicit non-trivial inhabitedness (`clocked_chan16_head_lang_inhabited`), and re-anchors
     `clocked_chan16_hadamard_two_k`, `clocked_gap_soundness_ge_density`, and
     `clocked_c1_collapse`.
3. **Kalai–Raz–Rothblum '14 (`Section 3`, *STOC 2014*, `doi:10.1145/2591796.2591809`):**
   - Re-exports `refute_krr_inMIPNS_collapse`.
   - Defines `ClockedMIPNSFamily` and `ClockedInMIPNS` with explicit `BMPolyTimeFn` protocol
     parameters `(k, Q, A, rLen)`, uniform-coin query sampling (`BMPolyTimeFn`), polynomial-time
     verifier predicate (`BMDecidableInP`), and polynomial bit budget `k * (bQ + bA) + rLen`.
   - Proves unconditional Cantor anti-collapse whenever `s < c` (`clocked_krr_anti_collapse`),
     `BMDecidableInP ⊆ ClockedInMIPNS ... 1 0` (`clocked_krr_bmP_in_mipns`), and embeds the exact
     `2 × 2` CHSH game (`3/4 < 17/20 < 1`) into `ClockedMIPNSFamily` (`clocked_krr_chsh_family`).

## Scope

All repairs formalize the finite clocked semantics faithfully without modifying tracked baseline
files; unrelativized separations such as `P ≠ NP` or `MIP^{NS} = EXP` remain neutral/open unless
explicitly hypothesis-gated as in `ClockedChan16Statement`.
-/

set_option autoImplicit false

namespace PNP.ClockedBerman80Chan16KRRRepair

open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord
  fstWord_pairWord sndWord_pairWord unpairWord_pairWord)
open PNP.Berman80LinearFormulaCore
open PNP.Berman80AlternatingComplexityTheorem
open PNP.CKSAlternatingTMCore
open PNP.Chan16UnconditionalApproxResistanceCore
open PNP.ClockedClassRefutationAndKernelCore (CanonicalTapeATM constCanonicalTapeATM
  exists_not_in_countable_class)
open PNP.ClockedStage2eRefutationsAndCatalyticCore (refute_berman80_inSTA_Pres_collapse
  refute_chan16_gapReduction_collapse refute_chan16_and2_falsely_approx_resistant
  refute_krr_inMIPNS_collapse)
open PNP.FL93PublicCoinInteractiveCore (BoolLang)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn BMDecidableInP evalTransducer
  bmDecider_to_coreWordExpr_polyTimeFn corePolyTimeFn_iff_bmPolyTimeFn CorePolyTimeFn
  evalTransducer_spec
  core_const core_headBit core_tailW core_tailW_of core_ite core_iteBool
  core_fst core_fst_of core_snd core_snd_of core_eq core_comp)
open PNP.KRRNoSignalingPolytopeDelegationCore
open PNP.PairwiseIndependentSubgroupCodeCore (hadamardPred)
open PNP.ResXorLinearAlgebraCore (LinLit)

/-- Binary word over `{false, true}` used consistently across Stage 2e encodings. -/
abbrev Word := List Bool

/-! ## Shared Self-Delimiting Binary Codecs (`pairWord` / `unpairWord`) -/

section SharedCodecs

/-- Canonical LSB-first binary word of `n : ℕ` (`0 ↦ []`). -/
def natToWord (n : ℕ) : Word :=
  if _ : n = 0 then [] else decide (n % 2 = 1) :: natToWord (n / 2)
termination_by n
decreasing_by omega

@[simp] private theorem natToWord_zero : natToWord 0 = [] := by
  rw [natToWord]; rfl

@[simp] private theorem natToWord_one : natToWord 1 = [true] := by
  rw [natToWord]; simp [natToWord_zero]

/-- Canonical little-endian natural value of a binary word (`[] ↦ 0`). -/
def wordToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

/-- Round-trip: `wordToNat (natToWord n) = n` for all `n : ℕ`. -/
@[simp] theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold natToWord
      split_ifs with h0
      · subst h0; rfl
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
        simp only [wordToNat, ih (n / 2) hlt]
        have hm : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        rcases hm with hmod | hmod <;> simp [hmod] <;> omega

/-- Fixed-length `w`-bit LSB-first representation of `n : ℕ`. -/
def natToWordLen : ℕ → ℕ → Word
  | 0, _ => []
  | w + 1, n => decide (n % 2 = 1) :: natToWordLen w (n / 2)

/-- Exact length of `natToWordLen w n`. -/
@[simp] theorem natToWordLen_length (w n : ℕ) : (natToWordLen w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [natToWordLen, ih]

/-- Truncating `wordToNat` over `w`-bit fixed-length words recovers `n` whenever `n < 2 ^ w`. -/
theorem wordToNat_natToWordLen (w n : ℕ) (hn : n < 2 ^ w) :
    wordToNat (natToWordLen w n) = n := by
  induction w generalizing n with
  | zero => simp at hn; subst hn; rfl
  | succ w ih =>
      simp only [natToWordLen, wordToNat]
      have hdiv : n / 2 < 2 ^ w := by rw [Nat.pow_succ] at hn; omega
      rw [ih (n / 2) hdiv]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega

/-- Self-delimiting prefix-free encoding of `n : ℕ` before `rest`. -/
def encNat (n : ℕ) (rest : Word) : Word :=
  pairWord (natToWord n) rest

/-- Self-delimiting decoder matching `encNat`. -/
def decNat (w : Word) : Option (ℕ × Word) :=
  (unpairWord w).map fun p => (wordToNat p.1, p.2)

/-- Exact round-trip for `encNat` / `decNat`. -/
@[simp] theorem decNat_encNat (n : ℕ) (rest : Word) :
    decNat (encNat n rest) = some (n, rest) := by
  simp [decNat, encNat]

/-- Self-delimiting prefix-free encoding of `z : ℤ` before `rest`. -/
def encInt (z : ℤ) (rest : Word) : Word :=
  decide (z < 0) :: encNat z.natAbs rest

/-- Self-delimiting decoder matching `encInt`. -/
def decInt : Word → Option (ℤ × Word)
  | [] => none
  | isNeg :: rest =>
      (decNat rest).map fun p => (if isNeg then -(p.1 : ℤ) else (p.1 : ℤ), p.2)

/-- Exact round-trip for `encInt` / `decInt`. -/
@[simp] theorem decInt_encInt (z : ℤ) (rest : Word) :
    decInt (encInt z rest) = some (z, rest) := by
  simp only [encInt, decInt, decNat_encNat, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    and_true]
  cases z with
  | ofNat m => simp
  | negSucc m =>
      have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      simp [hneg]
      omega

/-- Fixed-arity prefix-free encoding of `s : Fin k → Fin n` before `rest`. -/
def encFinNatVec {n : ℕ} : ∀ {k : ℕ}, (Fin k → Fin n) → Word → Word
  | 0, _, rest => rest
  | _ + 1, s, rest => encNat (s 0).val (encFinNatVec (fun i => s i.succ) rest)

/-- Fixed-arity decoder matching `encFinNatVec`, checking `< n` at each coordinate. -/
def decFinNatVec (n : ℕ) : ∀ (k : ℕ), Word → Option ((Fin k → Fin n) × Word)
  | 0, w => some (Fin.elim0, w)
  | k + 1, w =>
      match decNat w with
      | none => none
      | some (v, w₁) =>
          if hv : v < n then
            (decFinNatVec n k w₁).map fun p => (Fin.cons ⟨v, hv⟩ p.1, p.2)
          else none

/-- Exact round-trip for `encFinNatVec` / `decFinNatVec`. -/
@[simp] theorem decFinNatVec_encFinNatVec {n : ℕ} :
    ∀ {k : ℕ} (s : Fin k → Fin n) (rest : Word),
      decFinNatVec n k (encFinNatVec s rest) = some (s, rest)
  | 0, s, rest => by
      simp only [encFinNatVec, decFinNatVec, Option.some.injEq, Prod.mk.injEq, and_true]
      exact funext fun i => Fin.elim0 i
  | k + 1, s, rest => by
      simp only [encFinNatVec, decFinNatVec, decNat_encNat, (s 0).isLt, ↓reduceDIte,
        decFinNatVec_encFinNatVec, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Fixed-arity encoding of `b : Fin k → Bool` before `rest`. -/
def encBoolVec : ∀ {k : ℕ}, (Fin k → Bool) → Word → Word
  | 0, _, rest => rest
  | _ + 1, b, rest => b 0 :: encBoolVec (fun i => b i.succ) rest

/-- Fixed-arity decoder matching `encBoolVec`. -/
def decBoolVec : ∀ (k : ℕ), Word → Option ((Fin k → Bool) × Word)
  | 0, w => some (Fin.elim0, w)
  | _ + 1, [] => none
  | k + 1, b0 :: w₁ =>
      (decBoolVec k w₁).map fun p => (Fin.cons b0 p.1, p.2)

/-- Exact round-trip for `encBoolVec` / `decBoolVec`. -/
@[simp] theorem decBoolVec_encBoolVec :
    ∀ {k : ℕ} (b : Fin k → Bool) (rest : Word),
      decBoolVec k (encBoolVec b rest) = some (b, rest)
  | 0, b, rest => by
      simp only [encBoolVec, decBoolVec, Option.some.injEq, Prod.mk.injEq, and_true]
      exact funext fun i => Fin.elim0 i
  | k + 1, b, rest => by
      simp only [encBoolVec, decBoolVec, decBoolVec_encBoolVec, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, and_true]
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

end SharedCodecs

/-! ## Section 1: Berman '80 (`InSTA_Pres`) Refutation & Two-Layer Clocked Repair -/

section ClockedBerman80

/-- Re-export of the unconditional `Berman80.InSTA_Pres` collapse refutation. -/
theorem berman80_legacy_inSTA_Pres_refuted :
    InSTA_Pres (fun _ => 0) (fun _ => 0) :=
  refute_berman80_inSTA_Pres_collapse

/-- Total AST node count of a `PresForm`, used as structural decoding fuel. -/
def presAstNodes : PresForm → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .and φ ψ => 1 + presAstNodes φ + presAstNodes ψ
  | .or φ ψ => 1 + presAstNodes φ + presAstNodes ψ
  | .neg φ => 1 + presAstNodes φ
  | .ex _ φ => 1 + presAstNodes φ
  | .all _ φ => 1 + presAstNodes φ

/-- Every `PresForm` has at least `1` AST node. -/
theorem presAstNodes_pos (φ : PresForm) : 1 ≤ presAstNodes φ := by
  cases φ <;> simp [presAstNodes] <;> omega

private def encCoeffBody : List (ℕ × ℤ) → Word → Word
  | [], rest => rest
  | (v, a) :: xs, rest => encNat v (encInt a (encCoeffBody xs rest))

private def decCoeffBody : ℕ → Word → Option (List (ℕ × ℤ) × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      match decNat w with
      | none => none
      | some (v, w₁) =>
          match decInt w₁ with
          | none => none
          | some (a, w₂) =>
              (decCoeffBody k w₂).map fun p => ((v, a) :: p.1, p.2)

private theorem decCoeffBody_encCoeffBody (cs : List (ℕ × ℤ)) (rest : Word) :
    decCoeffBody cs.length (encCoeffBody cs rest) = some (cs, rest) := by
  induction cs generalizing rest with
  | nil => rfl
  | cons p xs ih =>
      rcases p with ⟨v, a⟩
      simp [encCoeffBody, decCoeffBody, ih]

/-- Prefix-free binary encoding of a `LinTerm` before `rest`. -/
def encLinTerm (t : LinTerm) (rest : Word) : Word :=
  encInt t.const (encNat t.coeffs.length (encCoeffBody t.coeffs rest))

/-- Decoder for `LinTerm` matching `encLinTerm`. -/
def decLinTerm (w : Word) : Option (LinTerm × Word) :=
  match decInt w with
  | none => none
  | some (c, w₁) =>
      match decNat w₁ with
      | none => none
      | some (len, w₂) =>
          (decCoeffBody len w₂).map fun p => (⟨c, p.1⟩, p.2)

/-- Exact round-trip for `encLinTerm` / `decLinTerm`. -/
@[simp] theorem decLinTerm_encLinTerm (t : LinTerm) (rest : Word) :
    decLinTerm (encLinTerm t rest) = some (t, rest) := by
  rcases t with ⟨c, cs⟩
  simp [encLinTerm, decLinTerm, decCoeffBody_encCoeffBody]

/-- Prefix-free binary encoding of a `LinAtom` before `rest`. -/
def encLinAtom : LinAtom → Word → Word
  | .ltZero t, rest => encNat 0 (encLinTerm t rest)
  | .dvd d t, rest => encNat 1 (encNat d (encLinTerm t rest))
  | .ndvd d t, rest => encNat 2 (encNat d (encLinTerm t rest))

/-- Decoder for `LinAtom` matching `encLinAtom`. -/
def decLinAtom (w : Word) : Option (LinAtom × Word) :=
  match decNat w with
  | some (0, w₁) => (decLinTerm w₁).map fun p => (.ltZero p.1, p.2)
  | some (1, w₁) =>
      match decNat w₁ with
      | some (d, w₂) => (decLinTerm w₂).map fun p => (.dvd d p.1, p.2)
      | none => none
  | some (2, w₁) =>
      match decNat w₁ with
      | some (d, w₂) => (decLinTerm w₂).map fun p => (.ndvd d p.1, p.2)
      | none => none
  | _ => none

/-- Exact round-trip for `encLinAtom` / `decLinAtom`. -/
@[simp] theorem decLinAtom_encLinAtom (a : LinAtom) (rest : Word) :
    decLinAtom (encLinAtom a rest) = some (a, rest) := by
  cases a <;> simp [encLinAtom, decLinAtom]

private def encPresBody : PresForm → Word → Word
  | .top, rest => encNat 0 rest
  | .bot, rest => encNat 1 rest
  | .atom a, rest => encNat 2 (encLinAtom a rest)
  | .and φ ψ, rest => encNat 3 (encPresBody φ (encPresBody ψ rest))
  | .or φ ψ, rest => encNat 4 (encPresBody φ (encPresBody ψ rest))
  | .neg φ, rest => encNat 5 (encPresBody φ rest)
  | .ex v φ, rest => encNat 6 (encNat v (encPresBody φ rest))
  | .all v φ, rest => encNat 7 (encNat v (encPresBody φ rest))

private def decPresAux : ℕ → Word → Option (PresForm × Word)
  | 0, _ => none
  | fuel + 1, w =>
      match decNat w with
      | some (0, w₁) => some (.top, w₁)
      | some (1, w₁) => some (.bot, w₁)
      | some (2, w₁) => (decLinAtom w₁).map fun p => (.atom p.1, p.2)
      | some (3, w₁) =>
          match decPresAux fuel w₁ with
          | some (φ, w₂) => (decPresAux fuel w₂).map fun p => (.and φ p.1, p.2)
          | none => none
      | some (4, w₁) =>
          match decPresAux fuel w₁ with
          | some (φ, w₂) => (decPresAux fuel w₂).map fun p => (.or φ p.1, p.2)
          | none => none
      | some (5, w₁) => (decPresAux fuel w₁).map fun p => (.neg p.1, p.2)
      | some (6, w₁) =>
          match decNat w₁ with
          | some (v, w₂) => (decPresAux fuel w₂).map fun p => (.ex v p.1, p.2)
          | none => none
      | some (7, w₁) =>
          match decNat w₁ with
          | some (v, w₂) => (decPresAux fuel w₂).map fun p => (.all v p.1, p.2)
          | none => none
      | _ => none

private theorem decPresAux_encPresBody (φ : PresForm) :
    ∀ (fuel : ℕ) (rest : Word), presAstNodes φ ≤ fuel →
      decPresAux fuel (encPresBody φ rest) = some (φ, rest) := by
  induction φ with
  | top =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ _ => simp [encPresBody, decPresAux]
  | bot =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ _ => simp [encPresBody, decPresAux]
  | atom a =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ _ => simp [encPresBody, decPresAux]
  | and φ ψ ih₁ ih₂ =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ f' =>
          simp only [presAstNodes] at hf
          have h1 : presAstNodes φ ≤ f' := by omega
          have h2 : presAstNodes ψ ≤ f' := by omega
          simp [encPresBody, decPresAux, ih₁ f' _ h1, ih₂ f' _ h2]
  | or φ ψ ih₁ ih₂ =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ f' =>
          simp only [presAstNodes] at hf
          have h1 : presAstNodes φ ≤ f' := by omega
          have h2 : presAstNodes ψ ≤ f' := by omega
          simp [encPresBody, decPresAux, ih₁ f' _ h1, ih₂ f' _ h2]
  | neg φ ih =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ f' =>
          simp only [presAstNodes] at hf
          have h1 : presAstNodes φ ≤ f' := by omega
          simp [encPresBody, decPresAux, ih f' _ h1]
  | ex v φ ih =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ f' =>
          simp only [presAstNodes] at hf
          have h1 : presAstNodes φ ≤ f' := by omega
          simp [encPresBody, decPresAux, ih f' _ h1]
  | all v φ ih =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [presAstNodes] at hf
      | succ f' =>
          simp only [presAstNodes] at hf
          have h1 : presAstNodes φ ≤ f' := by omega
          simp [encPresBody, decPresAux, ih f' _ h1]

/-- Canonical prefix-free binary encoding of a `PresForm` (first prefix encodes `presAstNodes φ`
cleanly so small syntactic formulas `.top` / `.bot` agree on their initial bit). -/
def encodePresForm (φ : PresForm) : Word :=
  encNat (presAstNodes φ) (encPresBody φ [])

/-- Total decoder inverting `encodePresForm` iff trailing bits are empty. -/
def decodePresForm (w : Word) : Option PresForm :=
  match decNat w with
  | none => none
  | some (fuel, w₁) =>
      match decPresAux fuel w₁ with
      | some (φ, []) => some φ
      | _ => none

/-- Exact round-trip: `decodePresForm (encodePresForm φ) = some φ`. -/
@[simp] theorem decodePresForm_encodePresForm (φ : PresForm) :
    decodePresForm (encodePresForm φ) = some φ := by
  simp only [encodePresForm, decodePresForm, decNat_encNat,
    decPresAux_encPresBody φ (presAstNodes φ) [] (le_refl _)]

/-- Injectivity of `encodePresForm`. -/
theorem encodePresForm_injective : Function.Injective encodePresForm := by
  intro φ₁ φ₂ h
  have hdec := congrArg decodePresForm h
  simp only [decodePresForm_encodePresForm, Option.some.injEq] at hdec
  exact hdec

/-- Both `encodePresForm .top` and `encodePresForm .bot` begin with `true` (because
`presAstNodes .top = 1 = presAstNodes .bot`). -/
theorem encodePresForm_top_bot_head_eq :
    (encodePresForm .top).head? = some true ∧ (encodePresForm .bot).head? = some true := by
  simp [encodePresForm, presAstNodes, encNat, pairWord, natToWord_one, PNP.SATCertificate.unary]

/-- **Layer A Intermediate Class (`UniformHoistedSTA_Pres T A`):**
Hoists configuration space `PresForm ⊕ Aux` and fixes the `φ`-independent root `Sum.inl φ` and
start mode `.exist`. As documented in `[P2-STAGE2E-BERMAN80]`, this blocks `d = 0` blindness yet
still collapses at `d = 1` via `Aux := Bool`. -/
def UniformHoistedSTA_Pres (T A : ℕ → ℕ) : Prop :=
  ∃ (Aux : Type) (M : ATM (PresForm ⊕ Aux)),
    (∀ φ : PresForm, M.mode (.inl φ) = .exist) ∧
    (∀ c, (M.next c).length ≤ 2) ∧
    ∀ φ : PresForm, ∃ d : ℕ,
      M.HaltsIn d (.inl φ) ∧
      d ≤ T φ.bitSize ∧
      (∀ path : List ℕ, traceAlts M (.inl φ) path ≤ A φ.bitSize) ∧
      (M.eval d (.inl φ) = true ↔ φ.eval (fun _ => 0))

/-- Layer A blocks depth-`0` cheating (`UniformHoistedSTA_Pres` cannot collapse at `d = 0`). -/
theorem uniformHoistedSTA_d0_blind :
    ¬ UniformHoistedSTA_Pres (fun _ => 0) (fun _ => 0) := by
  rintro ⟨Aux, M, hmode, -, hspec⟩
  obtain ⟨d, _, hd0, -, hev⟩ := hspec .top
  have hd : d = 0 := Nat.eq_zero_of_le_zero hd0
  subst hd
  have hm := hmode .top
  have hfalse : M.eval 0 (.inl .top) = false := by
    simp [ATM.eval, hm]
  have htr : (PresForm.top).eval (fun _ => 0) := trivial
  have hacc := hev.mpr htr
  rw [hfalse] at hacc
  cases hacc

/-- **`[P2-STAGE2E-BERMAN80]` Exact Depth-`1` Structural Collapse of Layer A:**
Using `Aux := Bool` and one pre-halted step `next (.inl φ) := [.inr (decidePresburger φ)]`,
`UniformHoistedSTA_Pres (fun _ => 1) (fun _ => 0)` holds unconditionally despite `d = 0`
rejection. Hence non-collapse must be anchored on Layer B (`ClockedTapeSTA_Pres`). -/
theorem uniformHoistedSTA_d1_collapse :
    UniformHoistedSTA_Pres (fun _ => 1) (fun _ => 0) := by
  let M : ATM (PresForm ⊕ Bool) :=
    { mode
        | .inl _ => .exist
        | .inr true => .acc
        | .inr false => .rej
      next
        | .inl φ => [.inr (decidePresburger φ)]
        | .inr _ => [] }
  refine ⟨Bool, M, fun _ => rfl, fun c => ?_, fun φ => ⟨1, ?_, le_refl 1, fun p => ?_, ?_⟩⟩
  · cases c with
    | inl _ => simp [M]
    | inr b => cases b <;> simp [M]
  · refine Or.inr (Or.inr fun c hc => ?_)
    simp only [M, List.mem_singleton] at hc
    subst hc
    cases decidePresburger φ <;> simp [ATM.HaltsIn, M]
  · cases p with
    | nil => simp [traceAlts]
    | cons i is =>
        cases i with
        | zero =>
            let nxt := M.next (.inl φ)
            have hstep : nxt[0]? = some (.inr (decidePresburger φ)) := rfl
            simp only [traceAlts]
            change (match nxt[0]? with
              | none => 0
              | some d => (if (M.mode (.inl φ)).IsActive ∧ (M.mode d).IsActive ∧
                    M.mode (.inl φ) ≠ M.mode d then 1 else 0) + traceAlts M d is) ≤ 0
            rw [hstep]
            have hinact : ¬ (M.mode (.inr (decidePresburger φ))).IsActive := by
              cases decidePresburger φ <;> simp [M, Mode.IsActive]
            have htail : traceAlts M (.inr (decidePresburger φ)) is = 0 := by
              cases is with
              | nil => rfl
              | cons _ _ => simp [traceAlts, M]
            simp [hinact, htail]
        | succ _ => simp [traceAlts, M]
  · rw [← decidePresburger_iff_evalPres φ]
    simp only [ATM.eval, M, List.any_cons, List.any_nil, Bool.or_false]
    cases decidePresburger φ <;> simp

/-- **Berman '80 Upper Bound Embedded in Layer A:**
Every Presburger sentence `φ` is decided inside `UniformHoistedSTA_Pres` at depth
`2 ^ (2 ^ (4 * n + 5))` and alternation count `n + 1` via `presburgerATM` (`Aux := QFForm × PresCfg`
with `PresCfg` evaluated at `presSchedule φ`). -/
theorem uniformHoistedSTA_presburger_2exp :
    UniformHoistedSTA_Pres (fun n => 2 ^ (2 ^ (4 * n + 5))) (fun n => n + 1) := by
  let M : ATM (PresForm ⊕ (QFForm × PresCfg)) :=
    { mode
        | .inl _ => .exist
        | .inr ⟨m, cfg⟩ => (presburgerATM m).mode cfg
      next
        | .inl φ => [.inr ((toPrenexClosed φ).matrix, ⟨presSchedule φ, fun _ => 0, none, []⟩)]
        | .inr ⟨m, cfg⟩ => ((presburgerATM m).next cfg).map (fun cfg' => .inr (m, cfg')) }
  have hEvalLift : ∀ (m : QFForm) (t : ℕ) (cfg : PresCfg),
      M.eval t (.inr (m, cfg)) = (presburgerATM m).eval t cfg := by
    intro m t
    induction t with
    | zero => intro cfg; simp [ATM.eval, M]
    | succ t ih =>
        intro cfg
        simp only [ATM.eval, M]
        cases (presburgerATM m).mode cfg
        · simp [List.any_map]; congr 1; funext cfg'; exact ih cfg'
        · simp [List.all_map]; congr 1; funext cfg'; exact ih cfg'
        · rfl
        · rfl
  have hHaltLift : ∀ (m : QFForm) (t : ℕ) (cfg : PresCfg),
      (presburgerATM m).HaltsIn t cfg → M.HaltsIn t (.inr (m, cfg)) := by
    intro m t
    induction t with
    | zero => intro cfg h; simpa [ATM.HaltsIn, M] using h
    | succ t ih =>
        intro cfg h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun c' hc' => by
            simp only [M, List.mem_map] at hc'
            rcases hc' with ⟨cfg', hcfg', rfl⟩
            exact ih cfg' (h cfg' hcfg'))
  have hAltLift : ∀ (m : QFForm) (path : List ℕ) (cfg : PresCfg),
      traceAlts M (.inr (m, cfg)) path = traceAlts (presburgerATM m) cfg path := by
    intro m path
    induction path with
    | nil => intro cfg; simp [traceAlts]
    | cons i is ih =>
        intro cfg
        have hnth : GetElem?.getElem? (M.next (.inr (m, cfg))) i =
            Option.map (fun cfg' => Sum.inr (m, cfg'))
              (GetElem?.getElem? ((presburgerATM m).next cfg) i) :=
          List.getElem?_map
        cases hget : GetElem?.getElem? ((presburgerATM m).next cfg) i with
        | none =>
            have h1 : GetElem?.getElem? (M.next (.inr (m, cfg))) i = none := by
              rw [hnth, hget]; rfl
            simp only [traceAlts, h1, hget]
        | some cfg' =>
            have h1 : GetElem?.getElem? (M.next (.inr (m, cfg))) i = some (.inr (m, cfg')) := by
              rw [hnth, hget]; rfl
            simp only [traceAlts, h1, hget]
            rw [ih cfg']
  refine ⟨QFForm × PresCfg, M, fun _ => rfl, fun c => ?_, fun φ => ?_⟩
  · cases c with
    | inl _ => simp [M]
    | inr p => simp only [M, List.length_map]; exact presburgerATM_branching p.1 p.2
  · let m := (toPrenexClosed φ).matrix
    let rootCfg : PresCfg := ⟨presSchedule φ, fun _ => 0, none, []⟩
    let D := schedDepth (presSchedule φ)
    refine ⟨D + 1, ?_, ?_, fun path => ?_, ?_⟩
    · refine Or.inr (Or.inr fun c hc => ?_)
      simp only [M, List.mem_singleton] at hc
      subst hc
      exact hHaltLift m D rootCfg (presburgerATM_halts m _ _)
    · have hD := schedDepth_presSchedule_le φ
      have hp1 : 1 ≤ 2 ^ (2 ^ (4 * φ.bitSize + 4)) := Nat.one_le_two_pow
      have hp2 : 2 ^ (2 ^ (4 * φ.bitSize + 4)) + 1 ≤
          2 ^ (2 ^ (4 * φ.bitSize + 4) + 1) := by
        rw [Nat.pow_succ 2 (2 ^ (4 * φ.bitSize + 4))]
        omega
      have hhexp : 2 ^ (4 * φ.bitSize + 4) + 1 ≤ 2 ^ (4 * φ.bitSize + 5) := by
        have hgt1 : 1 ≤ 2 ^ (4 * φ.bitSize + 4) := Nat.one_le_two_pow
        have hpow : 2 ^ (4 * φ.bitSize + 5) = 2 ^ (4 * φ.bitSize + 4) * 2 := by
          rw [show 4 * φ.bitSize + 5 = (4 * φ.bitSize + 4) + 1 by omega]
          exact Nat.pow_succ 2 (4 * φ.bitSize + 4)
        omega
      exact Nat.le_trans (Nat.add_le_add_right hD 1)
        (Nat.le_trans hp2 (Nat.pow_le_pow_right (by decide) hhexp))
    · cases path with
      | nil => simp [traceAlts]
      | cons i is =>
          cases i with
          | zero =>
              have hstep : GetElem?.getElem? (M.next (.inl φ)) 0 = some (.inr (m, rootCfg)) := rfl
              simp only [traceAlts, hstep]
              rw [hAltLift]
              have h1 := presburgerATM_traceAlts_le m is rootCfg
              have h2 : cfgRemAlts rootCfg ≤ (presSchedule φ).length := by
                have hle := PrenexForm.altCount_le_length ((presSchedule φ).map Prod.fst)
                simpa [cfgRemAlts, rootCfg, List.length_map] using hle
              have hlen : (presSchedule φ).length = φ.qCount := by
                suffices ∀ (stepW idx : ℕ) (qs : List Quant),
                    (PNP.Berman80SmallWitnessElimCore.mkWidthSchedule stepW idx qs).length =
                      qs.length by
                  rw [presSchedule, this, (toPrenexClosed_spec φ).1]
                intro stepW idx qs
                induction qs generalizing idx with
                | nil => rfl
                | cons _ _ ih => simp [PNP.Berman80SmallWitnessElimCore.mkWidthSchedule, ih]
              have hqn : φ.qCount ≤ φ.bitSize := φ.qCount_le_bitSize
              split_ifs <;> omega
          | succ _ => simp [traceAlts, M]
    · simp only [ATM.eval, M, List.any_cons, List.any_nil, Bool.or_false, hEvalLift]
      exact presburgerATM_presForm_iff φ

/-- **Layer B Clocked Word Class (`ClockedTapeWordDecidesTA`):**
A physical finite-state `CanonicalTapeATM` decides `L : Word → Bool` on input `x` within depth
`t ≤ T x.length` and at most `A x.length` active mode alternations (`traceAlts`). -/
def ClockedTapeWordDecidesTA (M : CanonicalTapeATM) (T A : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∀ x : Word,
    ∃ t : ℕ,
      (M.machine.toATM x).HaltsIn t M.machine.init ∧
      t ≤ T x.length ∧
      (∀ path : List ℕ, traceAlts (M.machine.toATM x) M.machine.init path ≤ A x.length) ∧
      ((M.machine.toATM x).eval t M.machine.init = L x)

/-- **Layer B Clocked Word Complexity Class (`ClockedTapeSTA T A L`):**
`L : Word → Bool` is decided by a physical finite-state `CanonicalTapeATM` within depth `T` and
active alternations `A`. -/
def ClockedTapeSTA (T A : ℕ → ℕ) (L : Word → Bool) : Prop :=
  ∃ M : CanonicalTapeATM, ClockedTapeWordDecidesTA M T A L

/-- **Layer B Clocked Presburger Decision Predicate (`ClockedTapeDecidesTA`):**
A finite-state `CanonicalTapeATM` operates solely on `encodePresForm φ : Word` within depth
`t ≤ T (encodePresForm φ).length` and active alternations `traceAlts ≤ A (encodePresForm φ).length`. -/
def ClockedTapeDecidesTA (M : CanonicalTapeATM) (T A : ℕ → ℕ) (L : PresForm → Bool) : Prop :=
  ∀ φ : PresForm,
    let x := encodePresForm φ
    ∃ t : ℕ,
      (M.machine.toATM x).HaltsIn t M.machine.init ∧
      t ≤ T x.length ∧
      (∀ path : List ℕ, traceAlts (M.machine.toATM x) M.machine.init path ≤ A x.length) ∧
      ((M.machine.toATM x).eval t M.machine.init = L φ)

/-- **Layer B Presburger Class (`ClockedTapeSTA_Pres T A`):**
`Th(ℤ, +)` truth (`decidePresburger φ`, equivalent to `φ.eval (fun _ => 0)`) is decided by a
finite-state `CanonicalTapeATM` on `encodePresForm φ` within depth `T` and active alternations `A`. -/
def ClockedTapeSTA_Pres (T A : ℕ → ℕ) : Prop :=
  ∃ M : CanonicalTapeATM, ClockedTapeDecidesTA M T A decidePresburger

private theorem tapeATM_eval_zero_indep (M : CanonicalTapeATM) (x₁ x₂ : Word) :
    (M.machine.toATM x₁).eval 0 M.machine.init =
      (M.machine.toATM x₂).eval 0 M.machine.init := rfl

private theorem tapeATM_eval_one_congr_head (M : CanonicalTapeATM) (x₁ x₂ : Word)
    (h0 : x₁[0]? = x₂[0]?) :
    (M.machine.toATM x₁).eval 1 M.machine.init =
      (M.machine.toATM x₂).eval 1 M.machine.init := by
  have hm : (M.machine.toATM x₁).mode M.machine.init = M.machine.mode M.machine.start := rfl
  have hm2 : (M.machine.toATM x₂).mode M.machine.init = M.machine.mode M.machine.start := rfl
  simp only [ATM.eval, hm, hm2]
  cases M.machine.mode M.machine.start with
  | acc => rfl
  | rej => rfl
  | exist =>
      simp only [TapeATM.toATM, TapeATM.init, List.getD_nil, h0, List.any_map]
      congr 1
  | univ =>
      simp only [TapeATM.toATM, TapeATM.init, List.getD_nil, h0, List.all_map]
      congr 1

private theorem tapeATM_eval_le_one_eq (M : CanonicalTapeATM) (x₁ x₂ : Word)
    (h0 : x₁[0]? = x₂[0]?) {t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ 1) (hH₁ : (M.machine.toATM x₁).HaltsIn t₁ M.machine.init)
    (ht₂ : t₂ ≤ 1) (hH₂ : (M.machine.toATM x₂).HaltsIn t₂ M.machine.init) :
    (M.machine.toATM x₁).eval t₁ M.machine.init =
      (M.machine.toATM x₂).eval t₂ M.machine.init := by
  have hev1 : (M.machine.toATM x₁).eval t₁ M.machine.init =
      (M.machine.toATM x₁).eval 1 M.machine.init := by
    have ht1 : t₁ = 0 ∨ t₁ = 1 := by omega
    rcases ht1 with rfl | rfl
    · cases hc : (M.machine.toATM x₁).eval 0 M.machine.init
      · have hm : (M.machine.toATM x₁).mode M.machine.init = .rej := by
          rcases hH₁ with hacc | hrej
          · simp [ATM.eval, hacc] at hc
          · exact hrej
        simp [ATM.eval, hm] at hc ⊢
      · exact (ATM.eval_mono _ hc).symm
    · rfl
  have hev2 : (M.machine.toATM x₂).eval t₂ M.machine.init =
      (M.machine.toATM x₂).eval 1 M.machine.init := by
    have ht2 : t₂ = 0 ∨ t₂ = 1 := by omega
    rcases ht2 with rfl | rfl
    · cases hc : (M.machine.toATM x₂).eval 0 M.machine.init
      · have hm : (M.machine.toATM x₂).mode M.machine.init = .rej := by
          rcases hH₂ with hacc | hrej
          · simp [ATM.eval, hacc] at hc
          · exact hrej
        simp [ATM.eval, hm] at hc ⊢
      · exact (ATM.eval_mono _ hc).symm
    · rfl
  rw [hev1, hev2]
  exact tapeATM_eval_one_congr_head M x₁ x₂ h0

/-- **Layer B Input-Head Blindness at Both `t = 0` and `t = 1`:**
Unlike Layer A (`uniformHoistedSTA_d1_collapse`), `ClockedTapeSTA_Pres` cannot collapse at
`T = 0` **or** `T = 1`, because `encodePresForm .top` and `encodePresForm .bot` share bit `0` and
every depth-`≤ 1` halted computation depends only on `(M.start, x[0]?)`. -/
theorem clockedTapeSTA_pres_t0_and_t1_blind :
    ¬ ClockedTapeSTA_Pres (fun _ => 0) (fun _ => 0) ∧
    ¬ ClockedTapeSTA_Pres (fun _ => 1) (fun _ => 0) := by
  have hblind : ∀ T' : ℕ → ℕ, (∀ n, T' n ≤ 1) → ¬ ClockedTapeSTA_Pres T' (fun _ => 0) := by
    intro T' hT ⟨M, hM⟩
    obtain ⟨t₁, hH₁, ht₁, -, hev₁⟩ := hM .top
    obtain ⟨t₂, hH₂, ht₂, -, hev₂⟩ := hM .bot
    let wt := encodePresForm .top
    let wb := encodePresForm .bot
    have hhead : wt[0]? = wb[0]? := by
      have ht0 := encodePresForm_top_bot_head_eq.1
      have hb0 := encodePresForm_top_bot_head_eq.2
      change wt.head? = some true at ht0
      change wb.head? = some true at hb0
      cases hwt : wt with
      | nil => simp [hwt] at ht0
      | cons bt _ =>
          cases hwb : wb with
          | nil => simp [hwb] at hb0
          | cons bb _ =>
              simp only [hwt, List.head?_cons, Option.some.injEq] at ht0
              simp only [hwb, List.head?_cons, Option.some.injEq] at hb0
              rw [ht0, hb0]
              rfl
    have heq := tapeATM_eval_le_one_eq M wt wb hhead
      (le_trans ht₁ (hT _)) hH₁ (le_trans ht₂ (hT _)) hH₂
    change (M.machine.toATM wt).eval t₁ M.machine.init = decidePresburger .top at hev₁
    change (M.machine.toATM wb).eval t₂ M.machine.init = decidePresburger .bot at hev₂
    rw [hev₁, hev₂] at heq
    have ht : decidePresburger .top = true := (decidePresburger_iff_evalPres .top).mpr trivial
    have hf : decidePresburger .bot = false := by
      rw [← Bool.not_eq_true, decidePresburger_iff_evalPres]
      simp [PresForm.eval]
    rw [ht, hf] at heq
    cases heq
  exact ⟨hblind (fun _ => 0) (fun _ => Nat.zero_le 1), hblind (fun _ => 1) (fun _ => le_refl 1)⟩

/-- **Universal Layer B Anti-Collapse (Words):**
For EVERY pair of bounds `(T, A)`, `ClockedTapeSTA T A` is countable (`CanonicalTapeATM` is
countable), hence omits an explicit diagonal language `L : Word → Bool`. -/
theorem clockedTapeSTA_anti_collapse (T A : ℕ → ℕ) :
    ∃ L : Word → Bool, ¬ ClockedTapeSTA T A L := by
  have : Nonempty CanonicalTapeATM := ⟨constCanonicalTapeATM false⟩
  obtain ⟨enumM, hsurjM⟩ := exists_surjective_nat CanonicalTapeATM
  let enum : ℕ → Word → Bool := fun e x =>
    ((enumM e).machine.toATM x).eval (T x.length) (enumM e).machine.init
  refine exists_not_in_countable_class ⟨enum, fun L ⟨M, hM⟩ => ?_⟩
  obtain ⟨e, he⟩ := hsurjM M
  refine ⟨e, fun x => ?_⟩
  obtain ⟨t, hH, ht, -, hev⟩ := hM x
  have hHaltsT : (M.machine.toATM x).HaltsIn (T x.length) M.machine.init :=
    ATM.haltsIn_mono_le _ ht hH
  have heq : (M.machine.toATM x).eval (T x.length) M.machine.init =
      (M.machine.toATM x).eval t M.machine.init := by
    cases hbt : (M.machine.toATM x).eval t M.machine.init
    · by_contra hne
      have hT : (M.machine.toATM x).eval (T x.length) M.machine.init = true := by
        cases hval : (M.machine.toATM x).eval (T x.length) M.machine.init <;> simp_all
      have htAcc := ((M.machine.toATM x).accepts_iff_eval_of_haltsIn hH).mp
        (((M.machine.toATM x).accepts_iff_eval_of_haltsIn hHaltsT).mpr hT)
      rw [htAcc] at hbt
      cases hbt
    · exact ATM.eval_mono_le _ ht hbt
  dsimp only [enum]
  rw [he, heq, hev]

/-- **Universal Layer B Anti-Collapse (`PresForm`):**
For EVERY pair of bounds `(T, A)`, `ClockedTapeDecidesTA` cannot decide arbitrary `PresForm → Bool`
predicates. -/
theorem clockedTapeSTA_pres_anti_collapse (T A : ℕ → ℕ) :
    ∃ L : PresForm → Bool, ¬ ∃ M : CanonicalTapeATM, ClockedTapeDecidesTA M T A L := by
  have : Nonempty CanonicalTapeATM := ⟨constCanonicalTapeATM false⟩
  obtain ⟨enumM, hsurjM⟩ := exists_surjective_nat CanonicalTapeATM
  let diagForm (e : ℕ) : PresForm := .ex e .top
  let L : PresForm → Bool := fun φ =>
    match φ with
    | .ex e .top =>
        !((enumM e).machine.toATM (encodePresForm (diagForm e))).eval
          (T (encodePresForm (diagForm e)).length) (enumM e).machine.init
    | _ => false
  refine ⟨L, fun ⟨M, hM⟩ => ?_⟩
  obtain ⟨e, he⟩ := hsurjM M
  obtain ⟨t, hH, ht, -, hev⟩ := hM (diagForm e)
  have heq : (M.machine.toATM (encodePresForm (diagForm e))).eval
      (T (encodePresForm (diagForm e)).length) M.machine.init =
      (M.machine.toATM (encodePresForm (diagForm e))).eval t M.machine.init := by
    cases hbt : (M.machine.toATM (encodePresForm (diagForm e))).eval t M.machine.init
    · by_contra hne
      have hT : (M.machine.toATM (encodePresForm (diagForm e))).eval
          (T (encodePresForm (diagForm e)).length) M.machine.init = true := by
        cases hval : (M.machine.toATM (encodePresForm (diagForm e))).eval
            (T (encodePresForm (diagForm e)).length) M.machine.init <;> simp_all
      have htAcc := ((M.machine.toATM (encodePresForm (diagForm e))).accepts_iff_eval_of_haltsIn hH).mp
        (((M.machine.toATM (encodePresForm (diagForm e))).accepts_iff_eval_of_haltsIn
          (ATM.haltsIn_mono_le _ ht hH)).mpr hT)
      rw [htAcc] at hbt
      cases hbt
    · exact ATM.eval_mono_le _ ht hbt
  rw [hev] at heq
  dsimp only [L, diagForm] at heq
  rw [he] at heq
  cases hval : ((M.machine.toATM (encodePresForm (.ex e .top))).eval
      (T (encodePresForm (.ex e .top)).length) M.machine.init) <;> simp_all

/-- Constructive non-vacuity: every constant language lies in `ClockedTapeSTA (fun _ => 0) (fun _ => 0)`. -/
theorem clockedTapeSTA_const (b : Bool) :
    ClockedTapeSTA (fun _ => 0) (fun _ => 0) (fun _ => b) := by
  refine ⟨constCanonicalTapeATM b, fun x => ⟨0, ?_, le_refl 0, fun p => ?_, ?_⟩⟩
  · cases b <;> simp [ATM.HaltsIn, TapeATM.toATM, constCanonicalTapeATM]
  · cases p with
    | nil => simp [traceAlts]
    | cons i _ =>
        dsimp only [traceAlts, TapeATM.toATM, constCanonicalTapeATM]
        cases i <;> rfl
  · cases b <;> simp [ATM.eval, TapeATM.toATM, constCanonicalTapeATM]

end ClockedBerman80

/-! ## Section 2: Chan '16 (`GapReduction`) Refutation & Uniform Clocked Repair -/

section ClockedChan16

/-- Re-export of the unconditional `Chan16` collapse refutations (including non-AR `AND_2`). -/
theorem chan16_legacy_gapReduction_refuted :
    (∀ (L : Word → Bool) {k : ℕ} (P : (Fin k → Bool) → Bool) (w : Fin k → Bool), P w = true →
      Nonempty (GapReduction L k P 1 (predDensity P))) ∧
    (∀ (L : Word → Bool),
      let and2 : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
      predDensity and2 = (1 : ℚ) / 4 ∧
      Nonempty (GapReduction L 2 and2 1 (predDensity and2))) :=
  ⟨fun L _ P w hw => refute_chan16_gapReduction_collapse L P w hw,
   refute_chan16_and2_falsely_approx_resistant⟩

private def encBConstraintList {k n : ℕ} : List (BConstraint k n) → Word → Word
  | [], rest => rest
  | C :: cs, rest =>
      encFinNatVec C.scope (encBoolVec C.shift (encBConstraintList cs rest))

private def decBConstraintList (k n : ℕ) :
    ℕ → Word → Option (List (BConstraint k n) × Word)
  | 0, w => some ([], w)
  | m + 1, w =>
      match decFinNatVec n k w with
      | none => none
      | some (sc, w₁) =>
          match decBoolVec k w₁ with
          | none => none
          | some (sh, w₂) =>
              (decBConstraintList k n m w₂).map fun p => (⟨sc, sh⟩ :: p.1, p.2)

private theorem decBConstraintList_encBConstraintList {k n : ℕ}
    (cs : List (BConstraint k n)) (rest : Word) :
    decBConstraintList k n cs.length (encBConstraintList cs rest) = some (cs, rest) := by
  induction cs generalizing rest with
  | nil => rfl
  | cons C cs ih =>
      simp [encBConstraintList, decBConstraintList, ih]

/-- Canonical self-delimiting binary encoding of `(n, I : BInstance k n)`. -/
def encodeBInstance {k : ℕ} (n : ℕ) (I : BInstance k n) : Word :=
  encNat n (encNat I.cons.length (encBConstraintList I.cons []))

/-- Decoder inverting `encodeBInstance`. -/
def decodeBInstance (k : ℕ) (w : Word) : Option (Σ n : ℕ, BInstance k n) :=
  match decNat w with
  | none => none
  | some (n, w₁) =>
      match decNat w₁ with
      | none => none
      | some (m, w₂) =>
          match decBConstraintList k n m w₂ with
          | some (cs, []) => some ⟨n, ⟨cs⟩⟩
          | _ => none

/-- Exact round-trip: `decodeBInstance k (encodeBInstance n I) = some ⟨n, I⟩`. -/
@[simp] theorem decodeBInstance_encodeBInstance {k n : ℕ} (I : BInstance k n) :
    decodeBInstance k (encodeBInstance n I) = some ⟨n, I⟩ := by
  simp [encodeBInstance, decodeBInstance, decBConstraintList_encBConstraintList]

/-- **Clocked Polynomial-Time Gap Reduction (`ClockedGapReduction L k P c s`):**
Adds uniform clocked `BinaryMachine` transducer generation (`BMPolyTimeFn`) of the encoded
instance `encodeBInstance (nvars x) (inst x)` to live `Chan16.GapReduction`. -/
structure ClockedGapReduction (L : Word → Bool) (k : ℕ)
    (P : (Fin k → Bool) → Bool) (c s : ℚ) where
  -- Number of variables of the produced `Max-CSP(P)` instance.
  nvars : Word → ℕ
  -- The produced `Max-CSP(P)` instance.
  inst : (x : Word) → BInstance k (nvars x)
  -- Every constraint reads `k` distinct variables.
  scope_inj : ∀ x, ∀ C ∈ (inst x).cons, Function.Injective C.scope
  -- Instances are nonempty.
  nonempty : ∀ x, 0 < (inst x).cons.length
  -- Completeness: yes-instances map to instances of value at least `c`.
  complete : ∀ x, L x = true → OptAtLeast P (inst x) c
  -- Soundness: no-instances map to instances of value at most `s`.
  sound : ∀ x, L x = false → OptAtMost P (inst x) s
  -- Explicit polynomial size bound on variables + constraints.
  sizeBound : ∃ C d : ℕ, ∀ x, nvars x + (inst x).cons.length ≤ C * (x.length + 1) ^ d
  -- Uniform polynomial-time `BinaryMachine` transducer computing `encodeBInstance (nvars x) (inst x)`.
  computable : BMPolyTimeFn (fun x => encodeBInstance (nvars x) (inst x))

/-- Every `ClockedGapReduction` forgets cleanly to a legacy `GapReduction`. -/
def ClockedGapReduction.toGapReduction {L : Word → Bool} {k : ℕ}
    {P : (Fin k → Bool) → Bool} {c s : ℚ} (red : ClockedGapReduction L k P c s) :
    GapReduction L k P c s where
  nvars := red.nvars
  inst := red.inst
  scope_inj := red.scope_inj
  nonempty := red.nonempty
  complete := red.complete
  sound := red.sound
  sizeBound := red.sizeBound

/-- Weakening completeness and relaxing soundness preserves `ClockedGapReduction`. -/
def ClockedGapReduction.weaken {L : Word → Bool} {k : ℕ} {P : (Fin k → Bool) → Bool}
    {c s c' s' : ℚ} (red : ClockedGapReduction L k P c s) (hc : c' ≤ c) (hs : s ≤ s') :
    ClockedGapReduction L k P c' s' where
  nvars := red.nvars
  inst := red.inst
  scope_inj := red.scope_inj
  nonempty := red.nonempty
  complete x hx := by
    obtain ⟨a, ha⟩ := red.complete x hx
    exact ⟨a, le_trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) ha⟩
  sound x hx a := le_trans (red.sound x hx a) (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  sizeBound := red.sizeBound
  computable := red.computable

/-- **Clocked Chan '16 Hardness Interface (`ClockedChan16Statement`):**
Every `ε > 0` yields a clocked polynomial-time `BinaryMachine` gap reduction from `L` to
`Max-CSP(P)` with gap `(1 - ε, |P| / 2^k + ε)`. -/
def ClockedChan16Statement (L : Word → Bool) (k : ℕ) (P : (Fin k → Bool) → Bool) : Prop :=
  ∀ ε : ℚ, 0 < ε → Nonempty (ClockedGapReduction L k P (1 - ε) (predDensity P + ε))

/-- **Unconditional `ClockedGapReduction` Anti-Collapse:**
Whenever `s < c`, Cantor diagonalization over `BinaryMachine.Program` produces a language `L`
admitting NO `ClockedGapReduction L k P c s`. -/
theorem clocked_chan16_anti_collapse (k : ℕ) (P : (Fin k → Bool) → Bool)
    {c s : ℚ} (hsc : s < c) :
    ∃ L : Word → Bool, ¬ Nonempty (ClockedGapReduction L k P c s) := by
  classical
  have : Nonempty BinaryMachine.Program := ⟨[]⟩
  obtain ⟨enumP, hsurjP⟩ := exists_surjective_nat BinaryMachine.Program
  let enum : ℕ → Word → Bool := fun e x =>
    let p1 := Nat.unpair e
    let p2 := Nat.unpair p1.2
    let prog := enumP p1.1
    let coeff := p2.1
    let deg := p2.2
    match evalTransducer prog x (coeff * (x.length + 1) ^ deg) with
    | none => false
    | some outW =>
        match decodeBInstance k outW with
        | none => false
        | some ⟨_, I⟩ => decide (0 < I.cons.length ∧ OptAtLeast P I c)
  refine exists_not_in_countable_class ⟨enum, fun L ⟨red⟩ => ?_⟩
  rcases red.computable with ⟨w⟩
  obtain ⟨ep, hep⟩ := hsurjP w.prog
  refine ⟨Nat.pair ep (Nat.pair w.coeff w.deg), fun x => ?_⟩
  dsimp only [enum]
  simp only [Nat.unpair_pair, hep, w.spec x, decodeBInstance_encodeBInstance]
  cases hLx : L x with
  | true =>
      exact (decide_eq_true ⟨red.nonempty x, red.complete x hLx⟩).symm
  | false =>
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨hlen, ⟨a, ha⟩⟩
      have hs := red.sound x hLx a
      have hlenQ : (0 : ℚ) < (red.inst x).cons.length := by exact_mod_cast hlen
      nlinarith

/-- **Re-Anchored Chan '16 Hadamard `2k / 2^k + ε` Theorem:**
Preserves the exact Hadamard gap reduction of `chan16_hadamard_two_k` under clocked
`BMPolyTimeFn` instance generation. -/
theorem clocked_chan16_hadamard_two_k {L : Word → Bool} (k : ℕ) (hk : 3 ≤ k)
    (hChan : ClockedChan16Statement L k (hadamardPred k)) (ε : ℚ) (hε : 0 < ε) :
    Nonempty (ClockedGapReduction L k (hadamardPred k) (1 - ε) ((2 * k : ℚ) / 2 ^ k + ε)) := by
  obtain ⟨red⟩ := hChan ε hε
  exact ⟨red.weaken le_rfl (by linarith [predDensity_hadamardPred_le k (by omega)])⟩

/-- **Re-Anchored Soundness Threshold Lower Bound (`clocked_gap_soundness_ge_density`):**
No clocked gap reduction with a false instance can push soundness below `|P| / 2^k`. -/
theorem clocked_gap_soundness_ge_density {L : Word → Bool} {k : ℕ}
    {P : (Fin k → Bool) → Bool} {c s : ℚ} (red : ClockedGapReduction L k P c s)
    {x : Word} (hx : L x = false) :
    predDensity P ≤ s :=
  gap_soundness_ge_density red.toGapReduction hx

/-- **Re-Anchored `c = 1` Linear Collapse Guard (`clocked_c1_collapse`):**
Any clocked gap reduction with `P = linPred rows`, completeness `1`, and soundness `s < 1`
makes `L` decidable by Gaussian elimination on the generated instance. -/
theorem clocked_c1_collapse {L : Word → Bool} {k : ℕ} {rows : List (LinLit k)} {s : ℚ}
    (red : ClockedGapReduction L k (linPred rows) 1 s) (hs : s < 1) (x : Word) :
    L x = exactSatDecide rows (red.inst x) :=
  c1_collapse red.toGapReduction hs x

private def allVecsK : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (allVecsK k).map (Fin.cons false) ++ (allVecsK k).map (Fin.cons true)

private theorem cons_bool_inj {k : ℕ} (b : Bool) :
    Function.Injective (fun v : Fin k → Bool => (Fin.cons b v : Fin (k + 1) → Bool)) := by
  intro u v h
  funext i
  have hi := congrFun h i.succ
  simpa using hi

private theorem allVecsK_length : ∀ k : ℕ, (allVecsK k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp [allVecsK, allVecsK_length k, pow_succ]; ring

private theorem mem_allVecsK : ∀ (k : ℕ) (v : Fin k → Bool), v ∈ allVecsK k
  | 0, v => by
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      simp [allVecsK, hv]
  | k + 1, v => by
      have hv : v = Fin.cons (v 0) (fun i : Fin k => v i.succ) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [hv]
      simp only [allVecsK, List.mem_append, List.mem_map]
      cases h0 : v 0 with
      | false => left; exact ⟨_, mem_allVecsK k _, rfl⟩
      | true => right; exact ⟨_, mem_allVecsK k _, rfl⟩

private theorem nodup_allVecsK : ∀ k : ℕ, (allVecsK k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
      simp only [allVecsK]
      rw [List.nodup_append]
      refine ⟨(nodup_allVecsK k).map (cons_bool_inj false),
        (nodup_allVecsK k).map (cons_bool_inj true), ?_⟩
      intro x hx1 y hx2 heq
      simp only [List.mem_map] at hx1 hx2
      obtain ⟨u, _, rfl⟩ := hx1
      obtain ⟨v, _, rfl⟩ := hx2
      have h0 := congrFun heq 0
      simp at h0

private theorem countP_allVecsK (k : ℕ) (p : (Fin k → Bool) → Bool) :
    (allVecsK k).countP p = (Finset.univ.filter fun v : Fin k → Bool => p v = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((allVecsK k).filter p).Nodup := (nodup_allVecsK k).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp [mem_allVecsK k v]

/-- Constructive non-vacuity: the prefix language `x ↦ x.head? == some true` admits a
genuine `ClockedGapReduction` for any satisfiable predicate `P : (Fin k → Bool) → Bool` with
completeness `1` and soundness `predDensity P`. -/
theorem clocked_chan16_head_lang_inhabited {k : ℕ} (P : (Fin k → Bool) → Bool)
    (w : Fin k → Bool) (hw : P w = true) :
    Nonempty (ClockedGapReduction (fun x => x.head? == some true) k P 1 (predDensity P)) := by
  let yesInst : BInstance k k := { cons := [{ scope := id, shift := w }] }
  let noInst : BInstance k k :=
    { cons := (allVecsK k).map fun s => { scope := id, shift := s } }
  let wYes : Word := encodeBInstance k yesInst
  let wNo : Word := encodeBInstance k noInst
  have hPoly : BMPolyTimeFn (fun x : Word =>
      encodeBInstance k (if (x.head? == some true) then yesInst else noInst)) := by
    apply (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    exact (core_ite core_headBit (core_const wYes) (core_const wNo)).of_eq fun x => by
      cases x with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  refine ⟨{
    nvars := fun _ => k
    inst := fun x => if (x.head? == some true) then yesInst else noInst
    scope_inj := fun x C hC => by
      by_cases hx : (x.head? == some true) = true
      · simp only [hx, ↓reduceIte, yesInst, List.mem_singleton] at hC
        subst hC; exact Function.injective_id
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, noInst, List.mem_map] at hC
        rcases hC with ⟨s, _, rfl⟩
        exact Function.injective_id
    nonempty := fun x => by
      by_cases hx : (x.head? == some true) = true
      · simp [hx, yesInst]
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, noInst, List.length_map, allVecsK_length]
        exact Nat.two_pow_pos k
    complete := fun x hx => by
      simp only [hx, ↓reduceIte, yesInst]
      refine ⟨fun _ => false, ?_⟩
      have hlv : ({ scope := id, shift := w } : BConstraint k k).localView (fun _ => false) = w :=
        funext fun i => by simp [BConstraint.localView]
      have hsat : ({ scope := id, shift := w } : BConstraint k k).sat P (fun _ => false) = true := by
        simpa only [BConstraint.sat, hlv] using hw
      simp [satCount, hsat]
    sound := fun x hx a => by
      simp only [hx, Bool.false_eq_true, ↓reduceIte, noInst]
      have hsat_count : satCount P noInst a = predCard P := by
        unfold satCount predCard
        simp only [noInst, List.countP_map]
        have hcomp :
            ((fun C : BConstraint k k => C.sat P a) ∘
              fun s => ({ scope := id, shift := s } : BConstraint k k)) =
              fun s => P (fun i => xor (a i) (s i)) := by
          funext s; rfl
        rw [hcomp, countP_allVecsK]
        refine Finset.card_bij (fun s _ => fun i => xor (a i) (s i)) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs
        · intro s₁ _ s₂ _ heq
          funext i
          have hi := congrFun heq i
          cases ha : a i <;> cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp [ha, hs1, hs2] at hi ⊢
        · intro v hv
          have heq : (fun i => xor (a i) (xor (a i) (v i))) = v := by
            funext i; cases a i <;> cases v i <;> rfl
          refine ⟨fun i => xor (a i) (v i), ?_, heq⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rwa [heq]
      rw [hsat_count]
      simp only [List.length_map, allVecsK_length, predDensity]
      have h2k : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      have hne : (2 : ℚ) ^ k ≠ 0 := ne_of_gt h2k
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [div_mul_cancel₀ _ hne]
    sizeBound := ⟨k + 2 ^ k + 1, 0, fun x => by
      by_cases hx : (x.head? == some true) = true
      · simp [hx, yesInst]
      · simp [hx, noInst, allVecsK_length]⟩
    computable := hPoly
  }⟩

end ClockedChan16

/-! ## Section 3: KRR '14 (`MIP^{NS}`) Refutation & Uniform Clocked Repair -/

section ClockedKRR

/-- Re-export of the unconditional `KRR.InMIPNS` collapse refutation. -/
theorem krr_legacy_inMIPNS_refuted (L : BoolLang) :
    InMIPNS L (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 0 :=
  refute_krr_inMIPNS_collapse L

/-- **Clocked No-Signaling Multi-Prover Protocol Family (`ClockedMIPNSFamily`):**
Augments `KRR.MIPNSFamily` with polynomial parameter bounds `k * (bQ + bA) + rLen ≤ poly(n)`,
uniform `BMPolyTimeFn` parameter generation and coin-to-query sampling, and a uniform
`BMDecidableInP` verifier predicate on encoded `(x, q, a)` transcripts. -/
structure ClockedMIPNSFamily where
  -- Number of provers as a function of input length `n`.
  k : ℕ → ℕ
  -- Query alphabet size per prover.
  Q : ℕ → ℕ
  -- Answer alphabet size per prover.
  A : ℕ → ℕ
  -- Query bit-width parameter (`Q n ≤ 2 ^ bQ n`).
  bQ : ℕ → ℕ
  -- Answer bit-width parameter (`A n ≤ 2 ^ bA n`).
  bA : ℕ → ℕ
  -- Random coin-bit count used by the sampler.
  rLen : ℕ → ℕ
  -- Polynomial coefficient bounding `k n * (bQ n + bA n) + rLen n`.
  cBound : ℕ
  -- Polynomial degree bounding `k n * (bQ n + bA n) + rLen n`.
  dBound : ℕ
  -- Well-formedness and polynomial bit-budget bounds.
  paramBounds : ∀ n,
    1 ≤ k n ∧ 1 ≤ Q n ∧ 1 ≤ A n ∧ Q n ≤ 2 ^ bQ n ∧ A n ≤ 2 ^ bA n ∧
    k n * (bQ n + bA n) + rLen n ≤ cBound * (n + 2) ^ dBound
  -- Uniform `BMPolyTimeFn` computation of protocol parameters `(k, Q, A, rLen)` from `x`.
  paramComputable : BMPolyTimeFn (fun x =>
    encNat (k x.length) (encNat (Q x.length) (encNat (A x.length) (encNat (rLen x.length) []))))
  -- Coin-to-query sampler map induced by `r : Fin (2 ^ rLen n)`.
  sampleMap : (n : ℕ) → (Fin n → Bool) → Fin (2 ^ rLen n) → (Fin (k n) → Fin (Q n))
  -- Underlying uniform `BinaryMachine` query-sampler transducer.
  sampleTrans : Word → Word
  -- Polynomial-time computability witness for `sampleTrans`.
  sampleComputable : BMPolyTimeFn sampleTrans
  -- Agreement between `sampleTrans` and `encFinNatVec (sampleMap n x r) []`.
  sampleAgree : ∀ {n : ℕ} (x : Fin n → Bool) (r : Fin (2 ^ rLen n)),
    sampleTrans (pairWord (List.ofFn x) (natToWordLen (rLen n) r.val)) =
      encFinNatVec (sampleMap n x r) []
  -- Uniform verifier predicate evaluated on `pairWord (List.ofFn x) (encFinNatVec q (encFinNatVec a []))`.
  verPred : Word → Bool
  -- Uniform polynomial-time `BinaryMachine` decider witness for `verPred`.
  verComputable : BMDecidableInP verPred

/-- Induced legacy `MIPGame` on `(n, x)` extracted from a `ClockedMIPNSFamily`. -/
def ClockedMIPNSFamily.gameOf (F : ClockedMIPNSFamily) (n : ℕ) (x : Fin n → Bool) :
    MIPGame (F.k n) (F.Q n) (F.A n) where
  prior q :=
    ((Finset.univ.filter fun r : Fin (2 ^ F.rLen n) => F.sampleMap n x r = q).card : ℚ) /
      (2 ^ F.rLen n : ℚ)
  prior_nonneg q := by positivity
  prior_sum_one := by
    have h2 : (0 : ℚ) < (2 : ℚ) ^ F.rLen n := by positivity
    rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt h2)]
    norm_cast
    rw [← Finset.card_eq_sum_card_fiberwise (f := F.sampleMap n x)
      (s := (Finset.univ : Finset (Fin (2 ^ F.rLen n)))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp
  pred q a := F.verPred (pairWord (List.ofFn x) (encFinNatVec q (encFinNatVec a [])))

/-- Converts a `ClockedMIPNSFamily` into a live `MIPNSFamily`. -/
def ClockedMIPNSFamily.toMIPNSFamily (F : ClockedMIPNSFamily) :
    MIPNSFamily F.k F.Q F.A where
  game := F.gameOf

/-- Explicit `nsLPVariables (F.k n) (F.Q n) (F.A n) ≤ 2 ^ (cBound * (n + 2) ^ dBound)` bound for
every `ClockedMIPNSFamily`, grounding `ClockedInMIPNS ⊆ EXP`. -/
theorem clocked_krr_lp_variables_le_exp (F : ClockedMIPNSFamily) (n : ℕ) :
    nsLPVariables (F.k n) (F.Q n) (F.A n) ≤ 2 ^ (F.cBound * (n + 2) ^ F.dBound) := by
  have hb := F.paramBounds n
  exact le_trans (nsLPVariables_le_two_pow hb.2.2.2.1 hb.2.2.2.2.1)
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- **Clocked No-Signaling MIP Class (`ClockedInMIPNS L c s`):**
`L : BoolLang` has a `ClockedMIPNSFamily` achieving classical-mixture completeness `≥ c` on
yes-instances and no-signaling soundness `≤ s` on no-instances. -/
def ClockedInMIPNS (L : BoolLang) (c s : ℚ) : Prop :=
  ∃ F : ClockedMIPNSFamily,
    (∀ n x, L n x → ∃ M : ClassicalMixture (F.k n) (F.Q n) (F.A n),
      c ≤ gameValue (F.toMIPNSFamily.game n x) M.toStrategy) ∧
    (∀ n x, ¬ L n x → ∀ ν : NonLocalStrategy (F.k n) (F.Q n) (F.A n),
      IsNoSignaling ν → gameValue (F.toMIPNSFamily.game n x) ν ≤ s)

private def evalTransGame (ws wv : BinaryMachine.Program) (cs ds cv dv rLen k Q A : ℕ)
    (hQpos : 0 < Q) (xw : Word) : MIPGame k Q A :=
  let sampleAt (r : Fin (2 ^ rLen)) : Fin k → Fin Q :=
    let inp := pairWord xw (natToWordLen rLen r.val)
    match evalTransducer ws inp (cs * (inp.length + 1) ^ ds) with
    | some sw =>
        match decFinNatVec Q k sw with
        | some (qs, []) => qs
        | _ => fun _ => ⟨0, hQpos⟩
    | none => fun _ => ⟨0, hQpos⟩
  { prior := fun q =>
      ((Finset.univ.filter fun r : Fin (2 ^ rLen) => sampleAt r = q).card : ℚ) /
        (2 ^ rLen : ℚ)
    prior_nonneg := fun _ => by positivity
    prior_sum_one := by
      have h2 : (0 : ℚ) < (2 : ℚ) ^ rLen := by positivity
      rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt h2)]
      norm_cast
      rw [← Finset.card_eq_sum_card_fiberwise (f := sampleAt)
        (s := (Finset.univ : Finset (Fin (2 ^ rLen)))) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      simp
    pred := fun q a =>
      let z := pairWord xw (encFinNatVec q (encFinNatVec a []))
      BinaryMachine.evaluate wv z (cv * (z.length + 1) ^ dv) == some true }

private theorem gameOf_eq_trans_params (F : ClockedMIPNSFamily) (n : ℕ) (x : Fin n → Bool)
    (xw : Word) (hxw : xw = List.ofFn x)
    {k0 Q0 A0 rLen0 : ℕ} (hk0 : k0 = F.k n) (hQ0 : Q0 = F.Q n)
    (hA0 : A0 = F.A n) (hr0 : rLen0 = F.rLen n)
    (hQpos : 0 < Q0)
    (_wp ws wv : BinaryMachine.Program)
    (_cp _dp cs ds cv dv : ℕ)
    (hsample : ∀ r : Fin (2 ^ rLen0),
      let inp := pairWord xw (natToWordLen rLen0 r.val)
      evalTransducer ws inp (cs * (inp.length + 1) ^ ds) =
        some (F.sampleTrans inp))
    (hver : ∀ (q : Fin k0 → Fin Q0) (a : Fin k0 → Fin A0),
      let z := pairWord xw (encFinNatVec q (encFinNatVec a []))
      BinaryMachine.evaluate wv z (cv * (z.length + 1) ^ dv) = some (F.verPred z))
    (c : ℚ) :
    (∃ f : Fin k0 → Fin Q0 → Fin A0,
      c ≤ gameValue (evalTransGame ws wv cs ds cv dv rLen0 k0 Q0 A0 hQpos xw) (detStrategy f)) ↔
      (∃ f : Fin (F.k n) → Fin (F.Q n) → Fin (F.A n),
        c ≤ gameValue (F.gameOf n x) (detStrategy f)) := by
  subst hk0; subst hQ0; subst hA0; subst hr0; subst hxw
  have hGeq : evalTransGame ws wv cs ds cv dv (F.rLen n) (F.k n) (F.Q n) (F.A n) hQpos
      (List.ofFn x) = F.gameOf n x := by
    cases hG : F.gameOf n x with
    | mk pri priNn priSum prd =>
        have hmk : ∀ (p₁ p₂ : (Fin (F.k n) → Fin (F.Q n)) → ℚ)
            (h1a h1b h2a h2b)
            (q₁ q₂ : (Fin (F.k n) → Fin (F.Q n)) → (Fin (F.k n) → Fin (F.A n)) → Bool),
            p₁ = p₂ → q₁ = q₂ →
            (⟨p₁, h1a, h1b, q₁⟩ : MIPGame (F.k n) (F.Q n) (F.A n)) = ⟨p₂, h2a, h2b, q₂⟩ := by
          rintro p₁ _ h1a h1b h2a h2b q₁ _ rfl rfl; rfl
        dsimp only [evalTransGame]
        refine hmk _ _ _ _ _ _ _ _ ?_ ?_
        · have hmf := congrArg MIPGame.prior hG
          dsimp only [ClockedMIPNSFamily.gameOf] at hmf
          rw [← hmf]
          funext q
          apply congrArg (fun s : Finset (Fin (2 ^ F.rLen n)) =>
            (s.card : ℚ) / (2 ^ F.rLen n : ℚ))
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hr := hsample r
          dsimp only at hr ⊢
          rw [hr, F.sampleAgree x r]
          dsimp only
          rw [decFinNatVec_encFinNatVec]
        · funext q a
          have hmf := congrArg MIPGame.pred hG
          dsimp only [ClockedMIPNSFamily.gameOf] at hmf
          rw [← hmf, hver q a]
          dsimp only
          cases F.verPred (pairWord (List.ofFn x) (encFinNatVec q (encFinNatVec a []))) <;> rfl
  rw [hGeq]

private theorem list_ofFn_get_eq (xw : Word) :
    List.ofFn (fun i : Fin xw.length => xw[i.val]) = xw := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

private theorem exists_det_ge_of_mixture {k Q A : ℕ} (hA : 0 < A)
    (G : MIPGame k Q A) (c : ℚ) (M : ClassicalMixture k Q A)
    (hM : c ≤ gameValue G M.toStrategy) :
    ∃ f : Fin k → Fin Q → Fin A, c ≤ gameValue G (detStrategy f) := by
  by_contra hnone
  push Not at hnone
  have : Nonempty (Fin k → Fin Q → Fin A) := ⟨fun _ _ => ⟨0, hA⟩⟩
  let vals := Finset.univ.image (fun f : Fin k → Fin Q → Fin A => gameValue G (detStrategy f))
  have hne : vals.Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (fun _ _ => ⟨0, hA⟩))⟩
  let m := vals.max' hne
  have hm_lt : m < c := by
    obtain ⟨f₀, _, hf₀⟩ := Finset.mem_image.mp (Finset.max'_mem vals hne)
    dsimp only [m]
    rw [← hf₀]
    exact hnone f₀
  have hle : gameValue G M.toStrategy ≤ m :=
    classicalMixture_value_le_maxDet G m
      (fun f => Finset.le_max' vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))) M
  exact not_lt_of_ge hM (lt_of_le_of_lt hle hm_lt)

/-- **Unconditional `ClockedInMIPNS` Anti-Collapse (`clocked_krr_anti_collapse`):**
Whenever `s < c`, Cantor diagonalization over the finite triple of clocked `BinaryMachine`
programs `(paramProg, sampleProg, verProg)` constructs a `BoolLang` outside `ClockedInMIPNS L c s`. -/
theorem clocked_krr_anti_collapse {c s : ℚ} (hsc : s < c) :
    ∃ L : BoolLang, ¬ ClockedInMIPNS L c s := by
  classical
  have : Nonempty BinaryMachine.Program := ⟨[]⟩
  obtain ⟨enumP, hsurjP⟩ := exists_surjective_nat BinaryMachine.Program
  let unpack3 (m : ℕ) : ℕ × ℕ × ℕ :=
    let p1 := Nat.unpair m
    let p2 := Nat.unpair p1.2
    (p1.1, p2.1, p2.2)
  let enum : ℕ → Word → Bool := fun e xw =>
    let q0 := Nat.unpair e
    let q1 := Nat.unpair q0.2
    let tp := unpack3 q0.1
    let ts := unpack3 q1.1
    let tv := unpack3 q1.2
    let wp := enumP tp.1; let cp := tp.2.1; let dp := tp.2.2
    let ws := enumP ts.1; let cs := ts.2.1; let ds := ts.2.2
    let wv := enumP tv.1; let cv := tv.2.1; let dv := tv.2.2
    match evalTransducer wp xw (cp * (xw.length + 1) ^ dp) with
    | none => false
    | some pw =>
        match decNat pw with
        | none => false
        | some (k0, pw1) =>
            match decNat pw1 with
            | none => false
            | some (Q0, pw2) =>
                match decNat pw2 with
                | none => false
                | some (A0, pw3) =>
                    match decNat pw3 with
                    | none => false
                    | some (rLen0, _) =>
                        if hQpos : 0 < Q0 then
                          decide (∃ f : Fin k0 → Fin Q0 → Fin A0,
                            c ≤ gameValue (evalTransGame ws wv cs ds cv dv rLen0 k0 Q0 A0 hQpos xw)
                              (detStrategy f))
                        else false
  let cls : (Word → Bool) → Prop :=
    fun Lw => ClockedInMIPNS (fun n v => Lw (List.ofFn v) = true) c s
  obtain ⟨Lw, hLw⟩ := exists_not_in_countable_class (𝒞 := cls) ⟨enum, fun Lw ⟨F, hComp, hSound⟩ => by
    rcases F.paramComputable with ⟨wp⟩
    rcases F.sampleComputable with ⟨ws⟩
    rcases F.verComputable with ⟨wv⟩
    obtain ⟨ep, hep⟩ := hsurjP wp.prog
    obtain ⟨es, hes⟩ := hsurjP ws.prog
    obtain ⟨ev, hev⟩ := hsurjP wv.prog
    let code := Nat.pair (Nat.pair ep (Nat.pair wp.coeff wp.deg))
      (Nat.pair (Nat.pair es (Nat.pair ws.coeff ws.deg))
        (Nat.pair ev (Nat.pair wv.coeff wv.deg)))
    refine ⟨code, fun xw => ?_⟩
    let n := xw.length
    let x : Fin n → Bool := fun i => xw[i.val]
    have hxEq : List.ofFn x = xw := list_ofFn_get_eq xw
    have hQpos : 0 < F.Q n := (F.paramBounds n).2.1
    have hApos : 0 < F.A n := (F.paramBounds n).2.2.1
    have hPspec := wp.spec xw
    have hunp : unpack3 (Nat.unpair code).1 = (ep, wp.coeff, wp.deg) ∧
        unpack3 (Nat.unpair (Nat.unpair code).2).1 = (es, ws.coeff, ws.deg) ∧
        unpack3 (Nat.unpair (Nat.unpair code).2).2 = (ev, wv.coeff, wv.deg) := by
      simp [code, unpack3]
    simp only [enum, hunp.1, hunp.2.1, hunp.2.2, hep, hes, hev, hPspec, decNat_encNat]
    split_ifs with hQ
    · have hEqv := gameOf_eq_trans_params F xw.length x xw hxEq.symm rfl rfl rfl rfl hQ
        wp.prog ws.prog wv.prog wp.coeff wp.deg ws.coeff ws.deg wv.coeff wv.deg
        (fun r => ws.spec (pairWord xw (natToWordLen (F.rLen xw.length) r.val)))
        (fun q a => wv.spec (pairWord xw (encFinNatVec q (encFinNatVec a [])))) c
      cases hL : Lw xw with
      | true =>
          symm
          rw [decide_eq_true_iff, hEqv]
          have hLb : Lw (List.ofFn x) = true := hxEq ▸ hL
          obtain ⟨M, hM⟩ := hComp n x hLb
          exact exists_det_ge_of_mixture hApos (F.gameOf n x) c M hM
      | false =>
          symm
          rw [decide_eq_false_iff_not, hEqv]
          intro ⟨f, hf⟩
          have hnl : ¬ (Lw (List.ofFn x) = true) := by simp [hxEq, hL]
          have hs := hSound n x hnl (detStrategy f) (detStrategy_isNoSignaling f)
          dsimp only [ClockedMIPNSFamily.toMIPNSFamily] at hs
          linarith
    · exact absurd hQpos hQ⟩
  exact ⟨fun n v => Lw (List.ofFn v) = true, hLw⟩

private theorem bmDecidableInP_of_bmPolyTimeBool (L : Word → Bool)
    (hL : BMPolyTimeFn (fun x => [L x])) : BMDecidableInP L := by
  rcases hL with ⟨w⟩
  refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
  have hs := w.spec x
  dsimp only [evalTransducer, PNP.HeytingFPBinaryBridge.haltWordOutput,
    PNP.HeytingFPBinaryBridge.isHaltConfig] at hs
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
  set c := (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
    (BinaryMachine.initial x)).1
  cases hl : BinaryMachine.lookup w.prog c.1 c.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
      simp only [hl, Option.bind_some] at hs ⊢
      by_cases ho : ins.2 = 0
      · simp only [ho, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs ⊢
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hs
        cases hh : c.2.2.1 with
        | none => rw [hh] at hs; simp [PNP.HeytingFPBinaryBridge.readTapePrefix] at hs
        | some b =>
            rw [hh] at hs
            simp only [PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hs
            exact congrArg some hs.1
      · simp [ho] at hs

/-- **Constructive Non-Vacuity (`BMDecidableInP ⊆ ClockedInMIPNS ... 1 0`):**
Every deterministic polynomial-time language `L : Word → Bool` (`BMDecidableInP L`) lies in
`ClockedInMIPNS` with `k = Q = A = 1`, `rLen = 0`, completeness `1`, and soundness `0`. -/
theorem clocked_krr_bmP_in_mipns (L : Word → Bool) (hL : BMDecidableInP L) :
    ClockedInMIPNS (fun _ v => L (List.ofFn v) = true) 1 0 := by
  have hVerCore : CorePolyTimeFn (fun z : Word => [L (fstWord z)]) :=
    core_comp (bmDecider_to_coreWordExpr_polyTimeFn hL) core_fst
  have hVerP : BMDecidableInP (fun z : Word => L (fstWord z)) :=
    bmDecidableInP_of_bmPolyTimeBool _ ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hVerCore)
  let q0 : Fin 1 → Fin 1 := fun _ => 0
  let pWord := encNat 1 (encNat 1 (encNat 1 (encNat 0 [])))
  let F : ClockedMIPNSFamily :=
    { k := fun _ => 1
      Q := fun _ => 1
      A := fun _ => 1
      bQ := fun _ => 1
      bA := fun _ => 1
      rLen := fun _ => 0
      cBound := 3
      dBound := 0
      paramBounds := fun _ => ⟨le_rfl, le_rfl, le_rfl, by decide, by decide, by simp⟩
      paramComputable := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const pWord)
      sampleMap := fun _ _ _ => q0
      sampleTrans := fun _ => encFinNatVec q0 []
      sampleComputable := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (encFinNatVec q0 []))
      sampleAgree := fun _ _ => rfl
      verPred := fun z => L (fstWord z)
      verComputable := hVerP }
  refine ⟨F, fun n x hx => ?_, fun n x hnx ν _ => ?_⟩
  · refine ⟨⟨[(1, fun _ _ => 0)], fun p hp => by simp at hp; rcases hp with rfl; norm_num,
      by simp⟩, ?_⟩
    unfold gameValue ClassicalMixture.toStrategy detStrategy
    simp only [ClockedMIPNSFamily.toMIPNSFamily, ClockedMIPNSFamily.gameOf, F]
    have hq : q0 = (0 : Fin 1 → Fin 1) := funext fun i => Subsingleton.elim _ _
    have hz : ((0 : Fin 1 → Fin 1) = fun _ : Fin 1 => (0 : Fin 1)) := rfl
    have hne : (Finset.univ : Finset (Fin (2 ^ 0))).Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    simp [hq, hx, hz, hne]
  · unfold gameValue
    simp only [ClockedMIPNSFamily.toMIPNSFamily, ClockedMIPNSFamily.gameOf, F]
    have hLf : L (List.ofFn x) = false := by
      cases hLx : L (List.ofFn x) <;> simp_all
    simp [hLf]

private theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> cases q x <;> rfl

private theorem core_xorBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [xor (p x) (q x)]) :=
  (core_iteBool hp (core_iteBool hq (core_const [false]) (core_const [true])) hq).of_eq fun x => by
    cases p x <;> cases q x <;> rfl

private theorem core_beqBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x == q x]) :=
  (core_iteBool hp hq (core_iteBool hq (core_const [false]) (core_const [true]))).of_eq fun x => by
    cases p x <;> cases q x <;> rfl

private def chshSampleWord (b0 b1 : Bool) : Word :=
  encFinNatVec (fun i : Fin 2 =>
    if i = 0 then (if b0 then (1 : Fin 2) else 0) else (if b1 then 1 else 0)) []

private def chshSampleTrans (z : Word) : Word :=
  let coins := sndWord z
  chshSampleWord (coins.head? == some true) (coins.tail.head? == some true)

private def chshVerPred (z : Word) : Bool :=
  let qa := sndWord z
  let wQ0 := fstWord qa
  let wQ1 := fstWord (sndWord qa)
  let wA0 := fstWord (sndWord (sndWord qa))
  let wA1 := fstWord (sndWord (sndWord (sndWord qa)))
  (xor (wA0 == [true]) (wA1 == [true])) == ((wQ0 == [true]) && (wQ1 == [true]))

/-- **Concrete `2 × 2` CHSH Clocked `MIP^{NS}` Family (`chshClockedFamily`):**
Realizes `chshGame` inside `ClockedMIPNSFamily` with explicit uniform `BMPolyTimeFn` parameter
and 2-coin query sampling plus `BMDecidableInP` verification. -/
def chshClockedFamily : ClockedMIPNSFamily where
  k := fun _ => 2
  Q := fun _ => 2
  A := fun _ => 2
  bQ := fun _ => 1
  bA := fun _ => 1
  rLen := fun _ => 2
  cBound := 6
  dBound := 0
  paramBounds := fun _ => ⟨by omega, by omega, by omega, by decide, by decide, by simp⟩
  paramComputable := (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_const (encNat 2 (encNat 2 (encNat 2 (encNat 2 [])))))
  sampleMap := fun _ _ r i =>
    if i = 0 then (if r.val % 2 = 1 then 1 else 0)
    else (if (r.val / 2) % 2 = 1 then 1 else 0)
  sampleTrans := chshSampleTrans
  sampleComputable := by
    apply (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    have hc0 : CorePolyTimeFn (fun z => match (sndWord z) with | [] => [] | b :: _ => [b]) :=
      core_comp core_headBit core_snd
    have hc1 : CorePolyTimeFn (fun z => match (sndWord z).tail with | [] => [] | b :: _ => [b]) :=
      core_comp core_headBit (core_tailW_of core_snd)
    exact (core_ite hc0
      (core_ite hc1 (core_const (chshSampleWord true true)) (core_const (chshSampleWord true false)))
      (core_ite hc1 (core_const (chshSampleWord false true)) (core_const (chshSampleWord false false)))).of_eq
      fun z => by
        dsimp only [chshSampleTrans]
        cases h0 : (sndWord z) with
        | nil => rfl
        | cons b0 t0 =>
            cases b0 <;> cases t0 with
            | nil => rfl
            | cons b1 _ => cases b1 <;> rfl
  sampleAgree := fun x r => by
    dsimp only [chshSampleTrans]
    rw [sndWord_pairWord]
    fin_cases r <;> rfl
  verPred := chshVerPred
  verComputable := by
    apply bmDecidableInP_of_bmPolyTimeBool
    apply (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    let cqa := core_snd
    have hq0 := core_eq (core_fst_of cqa) (core_const [true])
    have hq1 := core_eq (core_fst_of (core_snd_of cqa)) (core_const [true])
    have ha0 := core_eq (core_fst_of (core_snd_of (core_snd_of cqa))) (core_const [true])
    have ha1 := core_eq (core_fst_of (core_snd_of (core_snd_of (core_snd_of cqa)))) (core_const [true])
    exact core_beqBool (core_xorBool ha0 ha1) (core_andBool hq0 hq1)

private theorem fin2_cases_local (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem chshVerPred_eq (x : Word) (q a : Fin 2 → Fin 2) :
    chshVerPred (pairWord x (encFinNatVec q (encFinNatVec a []))) =
      chshGame.pred q a := by
  dsimp only [chshVerPred, encFinNatVec, encNat, chshGame]
  rw [sndWord_pairWord]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hq0 : ((natToWord (q 0).val) == [true]) = decide (q 0 = 1) := by
    rcases fin2_cases_local (q 0) with h | h <;> rw [h] <;> simp [natToWord_zero, natToWord_one]
  have hq1 : ((natToWord (q ((0 : Fin 1).succ)).val) == [true]) = decide (q 1 = 1) := by
    have hsucc : ((0 : Fin 1).succ : Fin 2) = 1 := rfl
    rw [hsucc]
    rcases fin2_cases_local (q 1) with h | h <;> rw [h] <;> simp [natToWord_zero, natToWord_one]
  have ha0 : ((natToWord (a 0).val) == [true]) = decide (a 0 = 1) := by
    rcases fin2_cases_local (a 0) with h | h <;> rw [h] <;> simp [natToWord_zero, natToWord_one]
  have ha1 : ((natToWord (a ((0 : Fin 1).succ)).val) == [true]) = decide (a 1 = 1) := by
    have hsucc : ((0 : Fin 1).succ : Fin 2) = 1 := rfl
    rw [hsucc]
    rcases fin2_cases_local (a 1) with h | h <;> rw [h] <;> simp [natToWord_zero, natToWord_one]
  rw [ha0, ha1, hq0, hq1]

private theorem chshSample_unique_aux (q0 q1 : Fin 2) (r : Fin 4) :
    (∀ i : Fin 2,
      (if i = 0 then (if r.val % 2 = 1 then (1 : Fin 2) else 0)
        else (if (r.val / 2) % 2 = 1 then (1 : Fin 2) else 0)) =
      if i = 0 then q0 else q1) ↔ r.val = q0.val + 2 * q1.val := by
  fin_cases r <;> fin_cases q0 <;> fin_cases q1 <;> decide

/-- Every `(n, x)` game produced by `chshClockedFamily` equals `chshGame` identically. -/
theorem chshClockedFamily_game_eq (n : ℕ) (x : Fin n → Bool) :
    chshClockedFamily.toMIPNSFamily.game n x = chshGame := by
  cases hG : chshGame with
  | mk pri priNn priSum prd =>
      have hmk : ∀ (p₁ p₂ : (Fin 2 → Fin 2) → ℚ)
          (h1a h1b h2a h2b)
          (q₁ q₂ : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → Bool),
          p₁ = p₂ → q₁ = q₂ →
          (⟨p₁, h1a, h1b, q₁⟩ : MIPGame 2 2 2) = ⟨p₂, h2a, h2b, q₂⟩ := by
        rintro p₁ _ h1a h1b h2a h2b q₁ _ rfl rfl; rfl
      dsimp only [ClockedMIPNSFamily.toMIPNSFamily, ClockedMIPNSFamily.gameOf]
      refine hmk _ _ _ _ _ _ _ _ ?_
        (funext fun q => funext fun a => by
          let q2 : Fin 2 → Fin 2 := q
          let a2 : Fin 2 → Fin 2 := a
          have hvp := chshVerPred_eq (List.ofFn x) q2 a2
          rw [hG] at hvp
          exact hvp)
      funext q
      have hpriG : chshGame.prior q = 1 / 4 := rfl
      rw [hG] at hpriG
      dsimp only at hpriG
      rw [hpriG]
      have hdiv : ∀ c : ℕ, c = 1 → (c : ℚ) / (2 ^ chshClockedFamily.rLen n : ℚ) = 1 / 4 := by
        rintro c rfl; simp [chshClockedFamily]; norm_num
      apply hdiv
      rw [Finset.card_eq_one]
      let q0 : Fin 2 := q ⟨0, by dsimp [chshClockedFamily]; decide⟩
      let q1 : Fin 2 := q ⟨1, by dsimp [chshClockedFamily]; decide⟩
      have hq0lt : q0.val < 2 := q0.isLt
      have hq1lt : q1.val < 2 := q1.isLt
      have hbound : q0.val + 2 * q1.val < 2 ^ chshClockedFamily.rLen n := by
        dsimp only [chshClockedFamily]
        omega
      refine ⟨⟨q0.val + 2 * q1.val, hbound⟩, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hrl : 2 ^ chshClockedFamily.rLen n = 4 := rfl
      constructor
      · intro h
        have hval : (⟨r.val, hrl ▸ r.isLt⟩ : Fin 4).val = q0.val + 2 * q1.val := by
          apply (chshSample_unique_aux q0 q1 ⟨r.val, hrl ▸ r.isLt⟩).mp
          intro i
          rcases fin2_cases_local i with rfl | rfl
          · exact congrFun h (⟨0, by dsimp [chshClockedFamily]; decide⟩ : Fin _)
          · exact congrFun h (⟨1, by dsimp [chshClockedFamily]; decide⟩ : Fin _)
        exact Fin.ext hval
      · intro hr
        subst hr
        have hm := (chshSample_unique_aux q0 q1 ⟨q0.val + 2 * q1.val, hrl ▸ hbound⟩).mpr rfl
        funext i
        let i2 : Fin 2 := i
        rcases fin2_cases_local i2 with hi | hi
        · have hi0 : i = ⟨0, by dsimp [chshClockedFamily]; decide⟩ :=
            Fin.ext (congrArg Fin.val hi)
          rw [hi0]
          exact Fin.ext (congrArg Fin.val (hm 0))
        · have hi1 : i = ⟨1, by dsimp [chshClockedFamily]; decide⟩ :=
            Fin.ext (congrArg Fin.val hi)
          rw [hi1]
          exact Fin.ext (congrArg Fin.val (hm 1))

/-- **Re-Anchored CHSH `3/4 < 17/20 < 1` Polytope Separation on `chshClockedFamily`:**
Transfers the classical mixture ceiling `3/4`, quantum separation `17/20`, PR-box no-signaling
optimum `1`, Tsirelson's `S^2 ≤ 8`, LP variable bound `16`, and the 1-round PIR guard directly
to `chshClockedFamily`. -/
theorem clocked_krr_chsh_polytope_separation (n : ℕ) (x : Fin n → Bool) :
    let G := chshClockedFamily.toMIPNSFamily.game n x
    (∀ M : ClassicalMixture 2 2 2, gameValue G M.toStrategy ≤ 3 / 4) ∧
    (IsNoSignaling chshQuantumApprox ∧ gameValue G chshQuantumApprox = 17 / 20) ∧
    (IsNoSignaling chshPRBox ∧ gameValue G chshPRBox = 1) ∧
    ((3 / 4 : ℚ) < gameValue G chshQuantumApprox ∧
      gameValue G chshQuantumApprox < gameValue G chshPRBox) ∧
    nsLPVariables (chshClockedFamily.k n) (chshClockedFamily.Q n) (chshClockedFamily.A n) ≤ 16 := by
  intro G
  have hG : G = chshGame := chshClockedFamily_game_eq n x
  rw [hG]
  refine ⟨chsh_classical_opt_eq_three_quarters.2.2, chsh_quantum_approx_value,
    ⟨chsh_polytope_strict_hierarchy.1, chsh_polytope_strict_hierarchy.2.1⟩,
    chsh_polytope_strict_hierarchy.2.2.1, ?_⟩
  dsimp only [chshClockedFamily, nsLPVariables]
  decide

/-- Re-export of `KRR '14` 1-round PIR computational guard paired with `ClockedInMIPNS`. -/
theorem clocked_krr_one_round_requires_subexp_pir {L : BoolLang} {T : ℕ → ℕ}
    (P : KRR1RoundPIRProtocol L T) :
    (∀ d c : ℕ, ∃ sec₀ : ℕ, ∀ sec ≥ sec₀, c * (sec + 2) ^ d < P.pir.advDenom sec) ∧
    (∀ (Q A : ℕ) (ν : NonLocalStrategy 1 Q A), IsNoSignaling ν →
      ∀ q₁ q₂ : Fin 1 → Fin Q, q₁ 0 = q₂ 0 → ∀ a : Fin 1 → Fin A,
        ν.probs q₁ a = ν.probs q₂ a) :=
  krr_one_round_requires_subexp_pir P

end ClockedKRR

end PNP.ClockedBerman80Chan16KRRRepair

