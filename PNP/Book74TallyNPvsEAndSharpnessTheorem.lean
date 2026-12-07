/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.Book74TranslationalHierarchyCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Book (1974): Tally Languages, `NP \ P` vs. `E ≠ NE`, Sparse Census, and Sharpness

This module proves Ronald V. Book's main tally-language equivalence theorems from
*"Tally languages and complexity classes"* (*Information and Control* **26**(2):186–193, 1974),
together with their direct `P vs. NP` and `L vs. NL` contrapositives, their sparse-set
consequences and Hartmanis–Immerman–Sewelson (1985) census/bit-extraction encoding structure,
and sharp non-tally counterexamples with kernel-checked execution witnesses.

## Main Results

1. **Book (1974) Main Tally Equivalences (`Section 1`):**
   - `book74_E_eq_NE_iff_no_tally_in_NP_diff_P`:
     `E = NE ↔ (∀ T, IsTally T → InNP T → InP T)`.
   - `book74_E_ne_NE_iff_exists_tally_in_NP_diff_P`:
     `(∃ L, InNE L ∧ ¬ InE L) ↔ (∃ T, IsTally T ∧ InNP T ∧ ¬ InP T)`.
   - `book74_EXP_eq_NEXP_iff_no_tally_in_NQP_diff_QP`:
     `EXP = NEXP ↔ (∀ T, IsTally T → InNQP T → InQP T)`.
   - `book74_linSpace_eq_nLinSpace_iff_no_tally_in_NL_diff_L`:
     `LINSPACE = NLINSPACE ↔ (∀ T, IsTally T → InNL T → InLOGSPACE T)`.
   - Direct contrapositives (`E ≠ NE → P ≠ NP`, `EXP ≠ NEXP → P ≠ NP`,
     `(∃ T tally ∈ NP \ P) → P ≠ NP`, `LINSPACE ≠ NLINSPACE → L ≠ NL`,
     `PSPACE ≠ NPSPACE → L ≠ NL`) and upward tally collapse
     (`(∀ T tally, T ∈ NP → T ∈ P) → EXP = NEXP`).

2. **Sparse Languages & Census Encoding (`Section 2`):**
   - `book74_no_sparse_in_NP_diff_P_implies_E_eq_NE` and
     `book74_no_sparse_in_NP_diff_P_implies_EXP_eq_NEXP`: if no sparse language lies in `NP \ P`,
     then `E = NE` and `EXP = NEXP`.
   - `his85_censusLang` and `his85_rankBitLang` over a prefix-free binary tuple encoding
     `encodeQuadNat`: exact census uniqueness (`his85_census_determines_sliceCount`), exact
     membership reconstruction (`his85_sparse_membership_iff_rankBit`), and logarithmic query
     length (`his85_encodeQuadNat_log_bound`).

3. **Sharpness Counterexamples & Kernel-Checked Witnesses (`Section 3`):**
   - `toTally_exp_length_lower_bound` and `toTally_not_poly_length_bounded`: `toTally` incurs an
     unavoidable exponential length blowup (`≥ 2^|w| - 1`), so no polynomial-length map realizes
     binary-to-tally translation, contrasting with `natToBinTM_spec` (`8 * |u| + 12` steps).
   - `fullBinaryLang_inP`, `sliceCount_fullBinaryLang`, `not_isTally_fullBinaryLang`, and
     `not_isSparse_fullBinaryLang`: `fullBinaryLang ∈ P` has `2^n` words of length `n` and is
     neither tally nor sparse, whereas `toTally fullBinaryLang` is tally with slice count `≤ 1`.
   - Kernel-checked `decide`/`rfl` witnesses for the `binToNat`/`natToBin` bijection across all
     `31` binary words of lengths `0..4`, `toTally` membership, `quadPad`/`stripPad` traces, and
     concrete multi-step runs of `natToBinTM`, `quadPadTM`, and `quadUnpadTM`.
-/

namespace PNP.Book74

/-! ## Section 1: Book (1974) Main Tally Equivalence Theorems & Collapse Contrapositives -/

/-- **Flagship Theorem 3a (Book 1974 Main Equivalence — Exponential Time vs. Tally `NP \ P`):**
`E = NE` if and only if every tally language in `NP` already lies in `P`. -/
theorem book74_E_eq_NE_iff_no_tally_in_NP_diff_P :
    (∀ L : Language, InE L ↔ InNE L) ↔
    (∀ T : Language, IsTally T → InNP T → InP T) := by
  constructor
  · intro hE T hT hNP
    have hEq : toTally (fromTally T) = T := toTally_fromTally hT
    rw [← hEq] at hNP ⊢
    exact (inE_iff_toTally_inP (fromTally T)).mp
      ((hE (fromTally T)).mpr ((inNE_iff_toTally_inNP (fromTally T)).mpr hNP))
  · intro hTally L
    refine ⟨inE_subset_inNE, fun hNE => ?_⟩
    exact (inE_iff_toTally_inP L).mpr
      (hTally (toTally L) (isTally_toTally L) ((inNE_iff_toTally_inNP L).mp hNE))

/-- **Contrapositive Existential Form (Book 1974):**
`NE ≠ E` if and only if there exists a tally language in `NP \ P`. -/
theorem book74_E_ne_NE_iff_exists_tally_in_NP_diff_P :
    (∃ L : Language, InNE L ∧ ¬ InE L) ↔
    (∃ T : Language, IsTally T ∧ InNP T ∧ ¬ InP T) := by
  constructor
  · rintro ⟨L, hNE, hnotE⟩
    refine ⟨toTally L, isTally_toTally L, (inNE_iff_toTally_inNP L).mp hNE, fun hP => ?_⟩
    exact hnotE ((inE_iff_toTally_inP L).mpr hP)
  · rintro ⟨T, hT, hNP, hnotP⟩
    refine ⟨fromTally T, ?_, ?_⟩
    · rw [inNE_iff_toTally_inNP, toTally_fromTally hT]
      exact hNP
    · intro hE
      have hP : InP (toTally (fromTally T)) := (inE_iff_toTally_inP (fromTally T)).mp hE
      rw [toTally_fromTally hT] at hP
      exact hnotP hP

/-- **Flagship Theorem 3b (Book 1974 Exponential-Polynomial vs. Quasipolynomial Tally):**
`EXP = NEXP` if and only if every tally language in `NQP` already lies in `QP`. -/
theorem book74_EXP_eq_NEXP_iff_no_tally_in_NQP_diff_QP :
    (∀ L : Language, InEXP L ↔ InNEXP L) ↔
    (∀ T : Language, IsTally T → InNQP T → InQP T) := by
  constructor
  · intro hEXP T hT hNQP
    have hEq : toTally (fromTally T) = T := toTally_fromTally hT
    rw [← hEq] at hNQP ⊢
    exact (inEXP_iff_toTally_inQP (fromTally T)).mp
      ((hEXP (fromTally T)).mpr ((inNEXP_iff_toTally_inNQP (fromTally T)).mpr hNQP))
  · intro hTally L
    refine ⟨fun ⟨k, hk⟩ => ⟨k, detTimeClass_subset_nDetTimeClass hk⟩, fun hNEXP => ?_⟩
    exact (inEXP_iff_toTally_inQP L).mpr
      (hTally (toTally L) (isTally_toTally L) ((inNEXP_iff_toTally_inNQP L).mp hNEXP))

/-- **Contrapositive Existential Form (`EXP` vs. Quasipolynomial Tally):**
`NEXP ≠ EXP` if and only if there exists a tally language in `NQP \ QP`. -/
theorem book74_EXP_ne_NEXP_iff_exists_tally_in_NQP_diff_QP :
    (∃ L : Language, InNEXP L ∧ ¬ InEXP L) ↔
    (∃ T : Language, IsTally T ∧ InNQP T ∧ ¬ InQP T) := by
  constructor
  · rintro ⟨L, hNEXP, hnotEXP⟩
    refine ⟨toTally L, isTally_toTally L, (inNEXP_iff_toTally_inNQP L).mp hNEXP, fun hQP => ?_⟩
    exact hnotEXP ((inEXP_iff_toTally_inQP L).mpr hQP)
  · rintro ⟨T, hT, hNQP, hnotQP⟩
    refine ⟨fromTally T, ?_, ?_⟩
    · rw [inNEXP_iff_toTally_inNQP, toTally_fromTally hT]
      exact hNQP
    · intro hEXP
      have hQP : InQP (toTally (fromTally T)) := (inEXP_iff_toTally_inQP (fromTally T)).mp hEXP
      rw [toTally_fromTally hT] at hQP
      exact hnotQP hQP

/-- **Flagship Theorem 3c (Book 1974 Space Analogue — Linear Space vs. Tally `NL \ L`):**
`LINSPACE = NLINSPACE` if and only if every tally language in `NL` already lies in `L`. -/
theorem book74_linSpace_eq_nLinSpace_iff_no_tally_in_NL_diff_L :
    (∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) ↔
    (∀ T : Language, IsTally T → InNL T → InLOGSPACE T) := by
  constructor
  · intro hLin T hT hNL
    have hEq : toTally (fromTally T) = T := toTally_fromTally hT
    rw [← hEq] at hNL ⊢
    exact (inLinSpace_iff_toTally_inLogSpace (fromTally T)).mp
      ((hLin (fromTally T)).mpr ((inNLinSpace_iff_toTally_inNL (fromTally T)).mpr hNL))
  · intro hTally L
    refine ⟨detSpaceClass_subset_nDetSpaceClass, fun hNLin => ?_⟩
    exact (inLinSpace_iff_toTally_inLogSpace L).mpr
      (hTally (toTally L) (isTally_toTally L) ((inNLinSpace_iff_toTally_inNL L).mp hNLin))

/-- **Contrapositive Existential Form (Linear Space vs. Tally `NL \ L`):**
`NLINSPACE ≠ LINSPACE` if and only if there exists a tally language in `NL \ L`. -/
theorem book74_linSpace_ne_nLinSpace_iff_exists_tally_in_NL_diff_L :
    (∃ L : Language, InNLINSPACE L ∧ ¬ InLINSPACE L) ↔
    (∃ T : Language, IsTally T ∧ InNL T ∧ ¬ InLOGSPACE T) := by
  constructor
  · rintro ⟨L, hNLin, hnotLin⟩
    refine ⟨toTally L, isTally_toTally L, (inNLinSpace_iff_toTally_inNL L).mp hNLin, fun hL => ?_⟩
    exact hnotLin ((inLinSpace_iff_toTally_inLogSpace L).mpr hL)
  · rintro ⟨T, hT, hNL, hnotL⟩
    refine ⟨fromTally T, ?_, ?_⟩
    · rw [inNLinSpace_iff_toTally_inNL, toTally_fromTally hT]
      exact hNL
    · intro hLin
      have hL : InLOGSPACE (toTally (fromTally T)) :=
        (inLinSpace_iff_toTally_inLogSpace (fromTally T)).mp hLin
      rw [toTally_fromTally hT] at hL
      exact hnotL hL

/-- If `P = NP`, then no tally language lies in `NP \ P`. -/
theorem book74_P_eq_NP_implies_no_tally_in_NP_diff_P
    (hPNP : ∀ L : Language, InP L ↔ InNP L) :
    ∀ T : Language, IsTally T → InNP T → InP T :=
  fun T _ hNP => (hPNP T).mpr hNP

/-- **Direct `P vs. NP` Contrapositive (`E ≠ NE → P ≠ NP`):**
Any language in `NE \ E` witnesses a language in `NP \ P` (in fact, a tally language). -/
theorem book74_E_ne_NE_implies_P_ne_NP
    (h : ∃ L : Language, InNE L ∧ ¬ InE L) :
    ∃ L : Language, InNP L ∧ ¬ InP L := by
  obtain ⟨T, _, hNP, hnotP⟩ := book74_E_ne_NE_iff_exists_tally_in_NP_diff_P.mp h
  exact ⟨T, hNP, hnotP⟩

/-- **Direct `P vs. NP` Contrapositive (`EXP ≠ NEXP → P ≠ NP`):**
Separating `EXP` from `NEXP` separates `P` from `NP`. -/
theorem book74_EXP_ne_NEXP_implies_P_ne_NP
    (h : ∃ L : Language, InNEXP L ∧ ¬ InEXP L) :
    ¬ (∀ L : Language, InP L ↔ InNP L) := by
  intro hPNP
  obtain ⟨L, hNEXP, hnotEXP⟩ := h
  exact hnotEXP (((book74_P_eq_NP_implies_E_eq_NE_and_EXP_eq_NEXP hPNP).2 L).mpr hNEXP)

/-- **Direct Tally Separation Witness (`(∃ T tally ∈ NP \ P) → P ≠ NP`):**
Any tally language in `NP \ P` immediately separates `P` from `NP` and `E` from `NE`. -/
theorem book74_tally_in_NP_diff_P_implies_P_ne_NP
    (h : ∃ T : Language, IsTally T ∧ InNP T ∧ ¬ InP T) :
    (∃ L : Language, InNP L ∧ ¬ InP L) ∧ (∃ L : Language, InNE L ∧ ¬ InE L) := by
  obtain ⟨T, hT, hNP, hnotP⟩ := h
  exact ⟨⟨T, hNP, hnotP⟩,
    book74_E_ne_NE_iff_exists_tally_in_NP_diff_P.mpr ⟨T, hT, hNP, hnotP⟩⟩

/-- **Upward Collapse from Tally `NP = P` to `EXP = NEXP`:**
If every tally language in `NP` lies in `P`, then `E = NE` and `EXP = NEXP`. -/
theorem book74_no_tally_in_NP_diff_P_implies_EXP_eq_NEXP
    (h : ∀ T : Language, IsTally T → InNP T → InP T) :
    (∀ L : Language, InE L ↔ InNE L) ∧ (∀ L : Language, InEXP L ↔ InNEXP L) := by
  have hE := book74_E_eq_NE_iff_no_tally_in_NP_diff_P.mpr h
  exact ⟨hE, book74_E_eq_NE_implies_EXP_eq_NEXP hE⟩

/-- **Upward Tally Collapse (`NP \ P` has no tally sets → `NQP \ QP` has no tally sets):**
Combining Book's tally equivalence with iterated quadratic padding transfers tally collapse
from polynomial time to quasipolynomial time. -/
theorem book74_no_tally_in_NP_diff_P_implies_no_tally_in_NQP_diff_QP
    (h : ∀ T : Language, IsTally T → InNP T → InP T) :
    ∀ T : Language, IsTally T → InNQP T → InQP T :=
  book74_EXP_eq_NEXP_iff_no_tally_in_NQP_diff_QP.mp
    (book74_no_tally_in_NP_diff_P_implies_EXP_eq_NEXP h).2

/-- **Direct `L vs. NL` Contrapositive (`LINSPACE ≠ NLINSPACE → L ≠ NL`):**
Any language in `NLINSPACE \ LINSPACE` yields a tally language in `NL \ L`. -/
theorem book74_linSpace_ne_nLinSpace_implies_L_ne_NL
    (h : ∃ L : Language, InNLINSPACE L ∧ ¬ InLINSPACE L) :
    ∃ L : Language, InNL L ∧ ¬ InLOGSPACE L := by
  obtain ⟨T, _, hNL, hnotL⟩ := book74_linSpace_ne_nLinSpace_iff_exists_tally_in_NL_diff_L.mp h
  exact ⟨T, hNL, hnotL⟩

/-- **Direct `L vs. NL` Contrapositive (`PSPACE ≠ NPSPACE → L ≠ NL`):**
Separating `PSPACE` from `NPSPACE` would separate `L` from `NL`. -/
theorem book74_PSPACE_ne_NPSPACE_implies_L_ne_NL
    (h : ∃ L : Language, InNPSPACE L ∧ ¬ InPSPACE L) :
    ¬ (∀ L : Language, InLOGSPACE L ↔ InNL L) := by
  intro hLNL
  obtain ⟨L, hNPS, hnotPS⟩ := h
  exact hnotPS (((book74_L_eq_NL_implies_LinSpace_and_PSPACE hLNL).2 L).mpr hNPS)

/-- **Direct Tally Space Witness (`(∃ T tally ∈ NL \ L) → L ≠ NL ∧ LINSPACE ≠ NLINSPACE`):**
Any tally language in `NL \ L` separates both `L` from `NL` and `LINSPACE` from `NLINSPACE`. -/
theorem book74_tally_in_NL_diff_L_implies_L_ne_NL
    (h : ∃ T : Language, IsTally T ∧ InNL T ∧ ¬ InLOGSPACE T) :
    (∃ L : Language, InNL L ∧ ¬ InLOGSPACE L) ∧
    (∃ L : Language, InNLINSPACE L ∧ ¬ InLINSPACE L) := by
  obtain ⟨T, hT, hNL, hnotL⟩ := h
  exact ⟨⟨T, hNL, hnotL⟩,
    book74_linSpace_ne_nLinSpace_iff_exists_tally_in_NL_diff_L.mpr ⟨T, hT, hNL, hnotL⟩⟩

/-- **Upward Collapse from Tally `NL = L` to `PSPACE = NPSPACE`:**
If every tally language in `NL` lies in `L`, then `LINSPACE = NLINSPACE` and `PSPACE = NPSPACE`. -/
theorem book74_no_tally_in_NL_diff_L_implies_PSPACE_eq_NPSPACE
    (h : ∀ T : Language, IsTally T → InNL T → InLOGSPACE T) :
    (∀ L : Language, InLINSPACE L ↔ InNLINSPACE L) ∧
    (∀ L : Language, InPSPACE L ↔ InNPSPACE L) := by
  have hLin := book74_linSpace_eq_nLinSpace_iff_no_tally_in_NL_diff_L.mpr h
  exact ⟨hLin, book74_linSpace_eq_nLinSpace_implies_PSPACE_eq_NPSPACE hLin⟩

/-! ## Section 2: Sparse Languages & Hartmanis–Immerman–Sewelson (1985) Census Structure -/

/-- If no sparse language lies in `NP \ P`, then `E = NE`. -/
theorem book74_no_sparse_in_NP_diff_P_implies_E_eq_NE
    (h : ∀ S : Language, IsSparse S → InNP S → InP S) :
    ∀ L : Language, InE L ↔ InNE L :=
  book74_E_eq_NE_iff_no_tally_in_NP_diff_P.mpr
    (fun T hT hNP => h T (isTally_isSparse hT) hNP)

/-- If no sparse language lies in `NP \ P`, then `E = NE` and `EXP = NEXP`. -/
theorem book74_no_sparse_in_NP_diff_P_implies_EXP_eq_NEXP
    (h : ∀ S : Language, IsSparse S → InNP S → InP S) :
    (∀ L : Language, InE L ↔ InNE L) ∧ (∀ L : Language, InEXP L ↔ InNEXP L) := by
  have hE := book74_no_sparse_in_NP_diff_P_implies_E_eq_NE h
  exact ⟨hE, book74_E_eq_NE_implies_EXP_eq_NEXP hE⟩

/-- Separating `E` from `NE` produces a sparse (in fact tally) language in `NP \ P`. -/
theorem book74_E_ne_NE_implies_exists_sparse_in_NP_diff_P
    (h : ∃ L : Language, InNE L ∧ ¬ InE L) :
    ∃ S : Language, IsSparse S ∧ InNP S ∧ ¬ InP S := by
  obtain ⟨T, hT, hNP, hnotP⟩ := book74_E_ne_NE_iff_exists_tally_in_NP_diff_P.mp h
  exact ⟨T, isTally_isSparse hT, hNP, hnotP⟩

/-- Separating `EXP` from `NEXP` implies that some sparse language lies in `NP \ P`
(equivalently, `¬ ∀ S sparse, S ∈ NP → S ∈ P`). -/
theorem book74_EXP_ne_NEXP_implies_not_all_sparse_in_P
    (h : ∃ L : Language, InNEXP L ∧ ¬ InEXP L) :
    ¬ (∀ S : Language, IsSparse S → InNP S → InP S) := by
  intro hSparse
  obtain ⟨L, hNEXP, hnotEXP⟩ := h
  exact hnotEXP (((book74_no_sparse_in_NP_diff_P_implies_EXP_eq_NEXP hSparse).2 L).mpr hNEXP)

/-- Canonical ordered list of all words of exact length `n` accepted by `S`. -/
def sliceWords (S : Language) (n : ℕ) : List Word :=
  (wordsOfLen n).filter (fun w => S w)

/-- The length of `sliceWords S n` equals `sliceCount S n`. -/
@[simp] theorem sliceWords_length (S : Language) (n : ℕ) :
    (sliceWords S n).length = sliceCount S n := rfl

/-- Membership characterization of `sliceWords S n`. -/
theorem mem_sliceWords_iff (S : Language) (n : ℕ) (w : Word) :
    w ∈ sliceWords S n ↔ w.length = n ∧ S w = true := by
  simp [sliceWords, mem_wordsOfLen_iff]

/-- `sliceWords S n` contains no duplicates. -/
theorem sliceWords_nodup (S : Language) (n : ℕ) : (sliceWords S n).Nodup :=
  (wordsOfLen_nodup n).filter _

/-- Every word in `sliceWords S n` has exact length `n`. -/
theorem length_eq_of_mem_sliceWords {S : Language} {n : ℕ} {w : Word}
    (hw : w ∈ sliceWords S n) : w.length = n :=
  ((mem_sliceWords_iff S n w).mp hw).1

/-- Prefix-free bit-doubling encoding of a binary word (`0 ↦ 00`, `1 ↦ 11`, terminated by `01`),
used to concatenate multiple natural numbers into one self-delimiting binary word. -/
def selfDelimBits : Word → Word
  | [] => [false, true]
  | false :: ws => false :: false :: selfDelimBits ws
  | true :: ws => true :: true :: selfDelimBits ws

/-- Exact length of `selfDelimBits w`: `2 * |w| + 2`. -/
@[simp] theorem selfDelimBits_length (w : Word) :
    (selfDelimBits w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [selfDelimBits, ih] <;> omega

/-- Prefix decoder for `selfDelimBits`: returns `(decodedWord, remainder)` on a valid prefix. -/
def decodeSelfDelim : Word → Option (Word × Word)
  | false :: false :: rest =>
    match decodeSelfDelim rest with
    | some (w, rem) => some (false :: w, rem)
    | none => none
  | true :: true :: rest =>
    match decodeSelfDelim rest with
    | some (w, rem) => some (true :: w, rem)
    | none => none
  | false :: true :: rest => some ([], rest)
  | _ => none

/-- Exact round-trip decoding for `selfDelimBits` followed by any suffix `rest`. -/
theorem decodeSelfDelim_append (w rest : Word) :
    decodeSelfDelim (selfDelimBits w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [selfDelimBits, decodeSelfDelim, ih]

/-- Self-delimiting binary encoding of a pair of natural numbers `(n, k)`. -/
def encodePairNat (n k : ℕ) : Word :=
  selfDelimBits (natToBin n) ++ natToBin k

/-- Decoder for `encodePairNat`. -/
def decodePairNat (u : Word) : Option (ℕ × ℕ) :=
  match decodeSelfDelim u with
  | some (w1, w2) => some (binToNat w1, binToNat w2)
  | none => none

/-- Exact round-trip decoding for `encodePairNat`. -/
@[simp] theorem decodePairNat_encodePairNat (n k : ℕ) :
    decodePairNat (encodePairNat n k) = some (n, k) := by
  simp [decodePairNat, encodePairNat, decodeSelfDelim_append, binToNat_natToBin]

/-- `encodePairNat` is injective. -/
theorem encodePairNat_injective : Function.Injective (fun p : ℕ × ℕ => encodePairNat p.1 p.2) := by
  intro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h
  have hd := congrArg decodePairNat h
  simp only [decodePairNat_encodePairNat, Option.some.injEq, Prod.mk.injEq] at hd
  exact Prod.ext hd.1 hd.2

/-- Exact length of `encodePairNat n k`. -/
theorem encodePairNat_length (n k : ℕ) :
    (encodePairNat n k).length = 2 * Nat.log 2 (n + 1) + 2 + Nat.log 2 (k + 1) := by
  simp [encodePairNat, natToBin_length]

/-- Self-delimiting binary encoding of a 4-tuple of natural numbers `(n, c, i, j)`. -/
def encodeQuadNat (n c i j : ℕ) : Word :=
  selfDelimBits (natToBin n) ++ selfDelimBits (natToBin c) ++
    selfDelimBits (natToBin i) ++ natToBin j

/-- Decoder for `encodeQuadNat`. -/
def decodeQuadNat (u : Word) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match decodeSelfDelim u with
  | some (wn, r1) =>
    match decodeSelfDelim r1 with
    | some (wc, r2) =>
      match decodeSelfDelim r2 with
      | some (wi, wj) => some (binToNat wn, binToNat wc, binToNat wi, binToNat wj)
      | none => none
    | none => none
  | none => none

/-- Exact round-trip decoding for `encodeQuadNat`. -/
@[simp] theorem decodeQuadNat_encodeQuadNat (n c i j : ℕ) :
    decodeQuadNat (encodeQuadNat n c i j) = some (n, c, i, j) := by
  simp [decodeQuadNat, encodeQuadNat, List.append_assoc, decodeSelfDelim_append, binToNat_natToBin]

/-- `encodeQuadNat` is injective. -/
theorem encodeQuadNat_injective :
    Function.Injective (fun t : ℕ × ℕ × ℕ × ℕ => encodeQuadNat t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  intro ⟨n₁, c₁, i₁, j₁⟩ ⟨n₂, c₂, i₂, j₂⟩ h
  have hd := congrArg decodeQuadNat h
  simp only [decodeQuadNat_encodeQuadNat, Option.some.injEq, Prod.mk.injEq] at hd
  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Exact length of `encodeQuadNat n c i j`. -/
theorem encodeQuadNat_length (n c i j : ℕ) :
    (encodeQuadNat n c i j).length =
      2 * Nat.log 2 (n + 1) + 2 * Nat.log 2 (c + 1) + 2 * Nat.log 2 (i + 1) +
        Nat.log 2 (j + 1) + 6 := by
  simp [encodeQuadNat, natToBin_length]
  omega

/-- **Hartmanis–Immerman–Sewelson (1985) Census Language (`his85_censusLang S`):**
accepts `encodePairNat n k` iff `S` contains at least `k` words of length `n`. -/
def his85_censusLang (S : Language) : Language :=
  fun u =>
    match decodePairNat u with
    | some (n, k) => decide (k ≤ sliceCount S n)
    | none => false

/-- **Hartmanis–Immerman–Sewelson (1985) Ranked-Bit Language (`his85_rankBitLang S`):**
accepts `encodeQuadNat n c i j` iff `c = sliceCount S n`, `i < c`, `j < n`, and the `j`-th bit
of the `i`-th word of `sliceWords S n` is `true`. -/
def his85_rankBitLang (S : Language) : Language :=
  fun u =>
    match decodeQuadNat u with
    | some (n, c, i, j) =>
      if h : c = sliceCount S n ∧ i < (sliceWords S n).length then
        ((sliceWords S n)[i]'h.2).getD j false
      else false
    | none => false

/-- **Exact Census Uniqueness:** `c = sliceCount S n` if and only if `(n, c)` is accepted by
`his85_censusLang S` while `(n, c + 1)` is rejected. -/
theorem his85_census_determines_sliceCount (S : Language) (n c : ℕ) :
    c = sliceCount S n ↔
      (his85_censusLang S (encodePairNat n c) = true ∧
       his85_censusLang S (encodePairNat n (c + 1)) = false) := by
  simp only [his85_censusLang, decodePairNat_encodePairNat, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- **Exact Sparse-Membership Reconstruction from Census and Ranked Bits:**
A word `w` lies in `S` if and only if there is an index `i < sliceCount S w.length` whose
bit-by-bit query answers from `his85_rankBitLang S` at `(w.length, sliceCount S w.length, i, j)`
match every bit `w[j]` of `w`. -/
theorem his85_sparse_membership_iff_rankBit (S : Language) (w : Word) :
    S w = true ↔
      ∃ i : ℕ, i < sliceCount S w.length ∧
        ∀ (j : ℕ) (hj : j < w.length),
          his85_rankBitLang S (encodeQuadNat w.length (sliceCount S w.length) i j) = w[j]'hj := by
  constructor
  · intro hw
    have hmem : w ∈ sliceWords S w.length := (mem_sliceWords_iff S w.length w).mpr ⟨rfl, hw⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, by simpa [sliceWords_length] using hi, fun j hj => ?_⟩
    simp only [his85_rankBitLang, decodeQuadNat_encodeQuadNat, hi, and_self, ↓reduceDIte, hget]
    exact List.getD_eq_getElem w false hj
  · rintro ⟨i, hi, hbits⟩
    have hi' : i < (sliceWords S w.length).length := by simpa [sliceWords_length] using hi
    set v := (sliceWords S w.length)[i]'hi'
    have hv_mem : v ∈ sliceWords S w.length := List.getElem_mem hi'
    have hv_len : v.length = w.length := length_eq_of_mem_sliceWords hv_mem
    have hvw : v = w := by
      apply List.ext_getElem hv_len
      intro j hj1 hj2
      have hq := hbits j hj2
      simp only [his85_rankBitLang, decodeQuadNat_encodeQuadNat, hi', and_self, ↓reduceDIte] at hq
      change v.getD j false = w[j]'hj2 at hq
      rwa [List.getD_eq_getElem v false hj1] at hq
    rw [← hvw]
    exact ((mem_sliceWords_iff S w.length v).mp hv_mem).2

/-- Helper logarithmic bound: for any `c, d, n : ℕ`, `Nat.log 2 (c * (n + 1) ^ d + 1)` is bounded
by `(d + 1) * Nat.log 2 (n + 1) + (c + d + 1)`. -/
theorem nat_log_poly_le (c d n : ℕ) :
    Nat.log 2 (c * (n + 1) ^ d + 1) ≤ (d + 1) * Nat.log 2 (n + 1) + (c + d + 1) := by
  have h1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (n + 1)
  have hpow : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d :=
            Nat.pow_le_pow_left (le_of_lt h1) d
      _ = 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hc : c + 1 ≤ 2 ^ (c + 1) := Nat.le_of_lt (Nat.lt_two_pow_self (n := c + 1))
  have hprod : c * (n + 1) ^ d + 1 <
      2 ^ ((d + 1) * Nat.log 2 (n + 1) + (c + d + 1) + 1) := by
    have hexp_le : c + 1 + d * (Nat.log 2 (n + 1) + 1) ≤
        (d + 1) * Nat.log 2 (n + 1) + (c + d + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    have hpos : 1 ≤ 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := Nat.one_le_pow _ _ (by omega)
    have hle1 : c * (n + 1) ^ d + 1 ≤ (c + 1) * 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by
      calc c * (n + 1) ^ d + 1 ≤ c * 2 ^ (d * (Nat.log 2 (n + 1) + 1)) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) 1
        _ ≤ c * 2 ^ (d * (Nat.log 2 (n + 1) + 1)) + 2 ^ (d * (Nat.log 2 (n + 1) + 1)) :=
              Nat.add_le_add_left hpos _
        _ = (c + 1) * 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := by rw [Nat.add_mul, Nat.one_mul]
    have hle2 : (c + 1) * 2 ^ (d * (Nat.log 2 (n + 1) + 1)) ≤
        2 ^ ((d + 1) * Nat.log 2 (n + 1) + (c + d + 1)) := by
      calc (c + 1) * 2 ^ (d * (Nat.log 2 (n + 1) + 1))
          ≤ 2 ^ (c + 1) * 2 ^ (d * (Nat.log 2 (n + 1) + 1)) := Nat.mul_le_mul_right _ hc
        _ = 2 ^ (c + 1 + d * (Nat.log 2 (n + 1) + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ ((d + 1) * Nat.log 2 (n + 1) + (c + d + 1)) :=
              Nat.pow_le_pow_right (by omega) hexp_le
    have hlt_pow : 2 ^ ((d + 1) * Nat.log 2 (n + 1) + (c + d + 1)) <
        2 ^ ((d + 1) * Nat.log 2 (n + 1) + (c + d + 1) + 1) := by
      rw [pow_succ]; have := Nat.one_le_pow ((d + 1) * Nat.log 2 (n + 1) + (c + d + 1)) 2 (by omega); omega
    exact lt_of_le_of_lt (le_trans hle1 hle2) hlt_pow
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hprod)

/-- **Logarithmic Query-Length Bound for Sparse Languages (`HIS 1985`):**
For any sparse language `S` with `sliceCount S n ≤ c * (n + 1) ^ d`, every census query
`encodePairNat n k` and ranked-bit query `encodeQuadNat n k i j` (`k, i ≤ c * (n + 1) ^ d`,
`j ≤ n`) has binary length `O(log (n + 1))`, so any `2^{O(m)}` (`E`) decider answers every
query in polynomial time in `n`. -/
theorem his85_encodeQuadNat_log_bound (c d n k i j : ℕ)
    (hk : k ≤ c * (n + 1) ^ d) (hi : i ≤ c * (n + 1) ^ d) (hj : j ≤ n) :
    (encodePairNat n k).length ≤ (d + 3) * Nat.log 2 (n + 1) + (c + d + 3) ∧
    (encodeQuadNat n k i j).length ≤ (4 * d + 7) * Nat.log 2 (n + 1) + (4 * c + 4 * d + 10) := by
  have hlk : Nat.log 2 (k + 1) ≤ (d + 1) * Nat.log 2 (n + 1) + (c + d + 1) :=
    le_trans (Nat.log_mono_right (by omega)) (nat_log_poly_le c d n)
  have hli : Nat.log 2 (i + 1) ≤ (d + 1) * Nat.log 2 (n + 1) + (c + d + 1) :=
    le_trans (Nat.log_mono_right (by omega)) (nat_log_poly_le c d n)
  have hlj : Nat.log 2 (j + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  constructor
  · rw [encodePairNat_length]
    linarith
  · rw [encodeQuadNat_length]
    linarith

/-! ## Section 3: Sharpness Counterexamples & Kernel-Checked `rfl`/`decide` Witnesses -/

/-- **Flagship Theorem 4a (Exponential Length Lower Bound of `toTally`):**
Every binary word `w` maps under `toTally` to a unary word of length at least `2 ^ |w| - 1`. -/
theorem toTally_exp_length_lower_bound (w : Word) :
    2 ^ w.length - 1 ≤ (unary (binToNat w)).length := by
  rw [unary_length]
  have h := two_pow_le_binToNat_succ w
  omega

/-- **Exact Exponential Length Sandwich for `toTally`:**
`2 ^ |w| ≤ |unary (binToNat w)| + 1 < 2 ^ (|w| + 1)`. -/
theorem toTally_exact_exp_sandwich (w : Word) :
    2 ^ w.length ≤ (unary (binToNat w)).length + 1 ∧
    (unary (binToNat w)).length + 1 < 2 ^ (w.length + 1) := by
  rw [unary_length]
  exact ⟨two_pow_le_binToNat_succ w, binToNat_succ_lt_two_pow w⟩

/-- Elementary exponential-beats-polynomial helper: for every `c, d : ℕ`, there exists `n` such
that `c * (n + 1) ^ d < 2 ^ n - 1`. -/
theorem exists_two_pow_sub_one_gt_poly (c d : ℕ) :
    ∃ n : ℕ, c * (n + 1) ^ d < 2 ^ n - 1 := by
  -- Choose `n = 2 ^ m` with `m` large enough so `(n + 1)^d ≤ 2^(d * (m + 1))` and `c + 1 < 2^m`.
  set m := c + d + 4
  set n := 2 ^ m
  refine ⟨n, ?_⟩
  have hnm : n + 1 ≤ 2 ^ (m + 1) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    dsimp only [n]
    omega
  have hnd : (n + 1) ^ d ≤ 2 ^ (d * (m + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (m + 1)) ^ d := Nat.pow_le_pow_left hnm d
      _ = 2 ^ (d * (m + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hc : c ≤ 2 ^ m := le_trans (by omega : c ≤ m) (Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))
  have hexp : m + d * (m + 1) + 2 ≤ 2 ^ m := by
    -- Show `2 ^ k ≥ k * k` for `k ≥ 4`, hence `2 ^ m ≥ m^2 ≥ m + d * (m + 1) + 2`.
    have hsq : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk4 : k < 4
        · have hk3 : k = 3 := by omega
          subst hk3; decide
        · have hih := ih (by omega)
          have hlin : 2 * k + 1 ≤ k * k := by
            have := Nat.mul_le_mul_right k (show 4 ≤ k by omega); omega
          have hex : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          rw [hex, pow_succ]
          omega
    have hm4 : 4 ≤ m := by omega
    have hmsq : m * m ≤ 2 ^ m := hsq m hm4
    have hdm : m + d * (m + 1) + 2 ≤ m * m := by
      set r := m - 3
      have hm3 : m = r + 3 := by omega
      have h1 : d * (r + 3 + 1) ≤ r * (r + 3 + 1) := Nat.mul_le_mul_right (r + 3 + 1) (by omega)
      have hcalc : (r + 3) * (r + 3) = r * (r + 3 + 1) + 2 * (r + 3) + 3 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      rw [hm3]
      omega
    exact le_trans hdm hmsq
  have hmul : c * (n + 1) ^ d ≤ 2 ^ (m + d * (m + 1)) := by
    calc c * (n + 1) ^ d ≤ 2 ^ m * 2 ^ (d * (m + 1)) := Nat.mul_le_mul hc hnd
      _ = 2 ^ (m + d * (m + 1)) := (pow_add 2 m (d * (m + 1))).symm
  have h2n : 2 ^ (m + d * (m + 1) + 2) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by omega) hexp
  have h4 : 2 ^ (m + d * (m + 1) + 2) = 4 * 2 ^ (m + d * (m + 1)) := by
    rw [pow_succ, pow_succ]; omega
  have hpos : 1 ≤ 2 ^ (m + d * (m + 1)) := Nat.one_le_pow _ 2 (by omega)
  omega

/-- **Non-Tally Exponential Blowup Sharpness:**
No polynomial bound `c * (|w| + 1)^d` can upper-bound the tally encoding length
`|unary (binToNat w)|`. Hence `toTally` is not polynomial-length (nor polynomial-time
computable in general), whereas the inverse `natToBin (|u|)` has logarithmic length
`Nat.log 2 (|u| + 1)` and is computed deterministically by `natToBinTM` in `8 * |u| + 12` steps. -/
theorem toTally_not_poly_length_bounded (c d : ℕ) :
    ∃ w : Word, c * (w.length + 1) ^ d < (unary (binToNat w)).length := by
  obtain ⟨n, hn⟩ := exists_two_pow_sub_one_gt_poly c d
  refine ⟨List.replicate n false, ?_⟩
  have hlb := toTally_exp_length_lower_bound (List.replicate n false)
  simp only [List.length_replicate] at hlb ⊢
  omega

/-- **Sharp Exponential/Logarithmic Asymmetry Between `toTally` and `natToBinTM`:**
Bundles the exponential forward blowup against the linear-time, logarithmic-space deterministic
transducer `natToBinTM` computing the logarithmic-length inverse `natToBin |u|`. -/
theorem toTally_vs_natToBin_length_asymmetry :
    (∀ c d : ℕ, ∃ w : Word, c * (w.length + 1) ^ d < (unary (binToNat w)).length) ∧
    (∀ u : Word, (natToBin u.length).length = Nat.log 2 (u.length + 1) ∧
      TransducerOutput natToBinTM u (8 * u.length + 12) (Nat.log 2 (u.length + 1) + 2)
        (if isUnaryWord u then some (natToBin u.length) else none)) :=
  ⟨toTally_not_poly_length_bounded, fun u => ⟨natToBin_length u.length, natToBinTM_spec u⟩⟩

/-- The full binary language `Σ* = {0, 1}*`, which accepts every binary word. -/
def fullBinaryLang : Language := fun _ => true

/-- Control states for a 3-state deterministic `StepMachine` deciding `fullBinaryLang`. -/
inductive AcceptAllState : Type
  -- Initial non-halting state.
  | init
  -- Halting accept state.
  | accept
  -- Halting reject state.
  | reject
  deriving DecidableEq

instance : Fintype AcceptAllState :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .init | 1 => .accept | _ => .reject
      invFun := fun | .init => ⟨0, by decide⟩ | .accept => ⟨1, by decide⟩ | .reject => ⟨2, by decide⟩
      left_inv := fun ⟨i, hi⟩ => match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

/-- Clean 3-state deterministic machine deciding `fullBinaryLang` in `1` step and `0` space. -/
def fullBinaryTM : StepMachine AcceptAllState BitSym 0 where
  start := .init
  accept := .accept
  reject := .reject
  blank := .blank
  accept_ne_reject := by decide
  delta := fun q _ _ =>
    match q with
    | .init => [(.accept, .stay, fun i => Fin.elim0 i)]
    | .accept => []
    | .reject => []

/-- `fullBinaryTM` is deterministic. -/
theorem fullBinaryTM_isDet : fullBinaryTM.IsDet := by
  intro q _ _
  cases q <;> simp [fullBinaryTM]

/-- `fullBinaryLang` belongs to `P` (decided in `1` step and `0` space by `fullBinaryTM`). -/
theorem fullBinaryLang_inP : InP fullBinaryLang := by
  refine ⟨0, 1, le_refl _, AcceptAllState, BitSym, inferInstance, inferInstance, inferInstance,
    inferInstance, 0, fullBinaryTM, fullBinaryTM_isDet, ?_⟩
  have h1 : fullBinaryTM.DecidesInTime (fun _ => 1) fullBinaryLang := fun w => by
    have hrun : fullBinaryTM.detRun w 1 fullBinaryTM.init = some true := by
      simp [StepMachine.detRun, StepMachine.detRunCfg, StepMachine.detStep,
        StepMachine.nextCfgs, StepMachine.init, StepMachine.applyTr, fullBinaryTM]
    exact StepMachine.detRun_eq_some_spec fullBinaryTM_isDet w 1 fullBinaryTM.init true hrun
  exact h1.mono (fun n => by simp)

/-- Every slice of `fullBinaryLang` has exact size `2 ^ n`. -/
theorem sliceCount_fullBinaryLang (n : ℕ) : sliceCount fullBinaryLang n = 2 ^ n := by
  simp [sliceCount, fullBinaryLang, wordsOfLen_length]

/-- `fullBinaryLang` is NOT a tally language (witnessed by `[false]`). -/
theorem not_isTally_fullBinaryLang : ¬ IsTally fullBinaryLang := by
  intro hT
  have hfalse : false = true := hT [false] rfl false (by simp)
  cases hfalse

/-- `fullBinaryLang` is NOT sparse (`2 ^ n` outgrows every polynomial `c * (n + 1) ^ d`). -/
theorem not_isSparse_fullBinaryLang : ¬ IsSparse fullBinaryLang := by
  rintro ⟨c, d, hbound⟩
  obtain ⟨n, hn⟩ := exists_two_pow_sub_one_gt_poly c d
  have hle := hbound n
  rw [sliceCount_fullBinaryLang] at hle
  omega

/-- **Flagship Theorem 4b (Density & Non-Converse Separation):**
`fullBinaryLang` lies in `P` yet has slice density `2^n` (neither tally nor sparse), whereas its
tally encoding `toTally fullBinaryLang` is tally (hence sparse, with slice density `≤ 1`). -/
theorem nonTally_vs_tally_density_separation :
    InP fullBinaryLang ∧
    ¬ IsTally fullBinaryLang ∧
    ¬ IsSparse fullBinaryLang ∧
    (∀ n : ℕ, sliceCount fullBinaryLang n = 2 ^ n) ∧
    IsTally (toTally fullBinaryLang) ∧
    IsSparse (toTally fullBinaryLang) ∧
    (∀ n : ℕ, sliceCount (toTally fullBinaryLang) n ≤ 1) :=
  ⟨fullBinaryLang_inP, not_isTally_fullBinaryLang, not_isSparse_fullBinaryLang,
    sliceCount_fullBinaryLang, isTally_toTally fullBinaryLang,
    isTally_isSparse (isTally_toTally fullBinaryLang),
    sliceCount_tally_le_one (isTally_toTally fullBinaryLang)⟩

/-! ### Kernel-Checked `rfl` / `decide` Witnesses -/

/-- All 31 binary words of lengths `0` through `4`. -/
def allWordsUpTo4 : List Word :=
  wordsOfLen 0 ++ wordsOfLen 1 ++ wordsOfLen 2 ++ wordsOfLen 3 ++ wordsOfLen 4

/-- `allWordsUpTo4` has exact size `1 + 2 + 4 + 8 + 16 = 31` (verified by `rfl`). -/
theorem witness_allWordsUpTo4_length : allWordsUpTo4.length = 31 := rfl

/-- Kernel-checked `binToNat` exact bijection (`allWordsUpTo4.map binToNat = List.range 31`) and
exponential sandwich across all 31 binary words of lengths `0..4` (verified by `decide`). -/
theorem witness_binToNat_exact_bijection_len0_to_4 :
    (allWordsUpTo4.map binToNat).Nodup ∧
    allWordsUpTo4.all (fun w =>
      decide (binToNat w < 31 ∧
        2 ^ w.length ≤ binToNat w + 1 ∧ binToNat w + 1 < 2 ^ (w.length + 1))) = true := by
  decide

/-- Kernel-checked `natToBin` / `binToNat` round-trip across all 31 binary words of lengths `0..4`
and integers `0..30`. -/
theorem witness_natToBin_binToNat_0_to_30 :
    (∀ w ∈ allWordsUpTo4, natToBin (binToNat w) = w) ∧
    (∀ n < 31, binToNat (natToBin n) = n ∧ (natToBin n).length = Nat.log 2 (n + 1)) :=
  ⟨fun w _ => natToBin_binToNat w, fun n _ => ⟨binToNat_natToBin n, natToBin_length n⟩⟩

/-- Kernel-checked concrete `toTally` membership, non-unary rejection, and exact dyadic indices
for lengths `0..2`. -/
theorem witness_toTally_membership_checks :
    toTally (fun w => decide (w = [false, true])) (unary (binToNat [false, true])) = true ∧
    toTally (fun w => decide (w = [false, true])) [false, true] = false ∧
    binToNat [] = 0 ∧ binToNat [false] = 1 ∧ binToNat [true] = 2 ∧
    binToNat [false, false] = 3 ∧ binToNat [true, false] = 4 ∧
    binToNat [false, true] = 5 ∧ binToNat [true, true] = 6 := by
  refine ⟨by rw [toTally_unary_binToNat]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel-checked `quadPad` / `stripPad` prefix-padding round-trip and length traces on sample
words `[]`, `[false]`, `[true]`, `[false, true]`, and `[true, false, true]` (verified by
`decide`). -/
theorem witness_quadPad_stripPad_traces :
    ([[], [false], [true], [false, true], [true, false, true]] : List Word).all (fun w =>
      decide (stripPad (padWord quadPad w) = some w ∧
        (padWord quadPad w).length = quadPad w.length)) = true := by
  decide

/-- Deterministic multi-step execution helper for concrete kernel-checked machine traces. -/
def runDetSteps {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) : ℕ → Cfg Q Γ k → Cfg Q Γ k
  | 0, c => c
  | t + 1, c =>
    match M.nextCfgs w c with
    | c' :: _ => runDetSteps M w t c'
    | [] => c

/-- Kernel-checked execution trace of `natToBinTM` on `unary 0 = []` (accepts with all-blank tape
encoding `natToBin 0 = []`). -/
theorem witness_natToBinTM_exec_len0 :
    let c := runDetSteps natToBinTM [] 12 natToBinTM.init
    c.state = .accept ∧ (c.tapes 0).head = 0 ∧
      (c.tapes 0).cells.all (· == .blank) = true := by
  decide

/-- Kernel-checked execution trace of `natToBinTM` on `unary 1 = [true]` (accepts with tape
encoding `natToBin 1 = [false]`). -/
theorem witness_natToBinTM_exec_len1 :
    let c := runDetSteps natToBinTM [true] 20 natToBinTM.init
    c.state = .accept ∧ (c.tapes 0).head = 0 ∧
      (c.tapes 0).cells.getD 0 .blank = .bit0 ∧
      (c.tapes 0).cells.getD 1 .blank = .blank := by
  decide

/-- Kernel-checked execution trace of `natToBinTM` on non-unary `[false]` (rejects). -/
theorem witness_natToBinTM_rejects_nonunary :
    (runDetSteps natToBinTM [false] 10 natToBinTM.init).state = .reject := by
  decide

/-- Kernel-checked execution trace of `quadPadTM` on `[]` (emits `padWord quadPad [] = [true, false]`
and accepts). -/
theorem witness_quadPadTM_exec_empty :
    let c := runDetSteps quadPadTM [] 18 quadPadTM.init
    c.state = .accept ∧ (c.tapes 0).head = 0 ∧
      (c.tapes 0).cells.getD 0 .blank = .bit1 ∧
      (c.tapes 0).cells.getD 1 .blank = .bit0 ∧
      (c.tapes 0).cells.getD 2 .blank = .blank := by
  decide

/-- Kernel-checked execution trace of `quadUnpadTM` on `padWord quadPad [] = [true, false]`
(accepts with all-blank tape encoding `[]`) and on malformed `[true, true]` (rejects). -/
theorem witness_quadUnpadTM_exec_traces :
    let cAcc := runDetSteps quadUnpadTM (padWord quadPad []) 18 quadUnpadTM.init
    let cRej := runDetSteps quadUnpadTM [true, true] 18 quadUnpadTM.init
    cAcc.state = .accept ∧ (cAcc.tapes 0).head = 0 ∧
      (cAcc.tapes 0).cells.all (· == .blank) = true ∧
    cRej.state = .reject := by
  decide

end PNP.Book74
