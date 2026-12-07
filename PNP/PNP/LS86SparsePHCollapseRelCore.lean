/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LS86SparseTableOraclePHCore

/-!
# Sparse-Oracle Positive Relativization of the Polynomial Hierarchy (Long–Selman 1986 Core)

This module proves the flagship sparse-oracle positive relativization theorems of Timothy J. Long
and Alan L. Selman, *"Relativizing complexity classes with sparse oracles"*, *Journal of the ACM*
**33**(3):618–627 (July 1986), `doi:10.1145/5925.5938` (Theorems 3.2 and 3.6):

1. **Unrelativized Table-Evaluation Compilation (`evalTable_mem_unrel_SigmaP`,
   `evalTable_mem_unrel_PiP`):** For every alternation level `k`, oracle `S`, and language
   `L ∈ Σ_k^P(S)` (respectively `L ∈ Π_k^P(S)`), constructs a polynomial query-length bound `qb`
   and an **unrelativized** language `E ∈ Σ_k^P(∅)` (respectively `E ∈ Π_k^P(∅)`) such that
   `E (pairWord x (encodeWordList T)) = L x` whenever `tableExact S (qb.eval x.length) T`.
2. **Computable Sparse-Table Verification (`goodTableBool`, `goodTableBool_inPiP1`):** Decides
   soundness (`∀ w ∈ T, S w = true`, in `P(S)`) together with completeness up to `qb(|x|)`
   (`∀ w, |w| ≤ qb(|x|) → S w = true → w ∈ T`, in `Π_1^P(S)`), placing exact sparse-table
   verification inside `Π_1^P(S) ⊆ Π_{k-1}^P(S) ⊆ Σ_k^P(S)` for every `k ≥ 2`.
3. **Relativized Upward PH Collapse (`ph_upward_collapse`, `ph_collapse_iff_sigma_eq_pi`):**
   For every oracle `A` and every `k ≥ 1`, `Σ_k^P(A) = Π_k^P(A)` collapses `PH(A)` to `Σ_k^P(A)`.
4. **Long–Selman 1986 Main Theorems (Theorems 3.2 & 3.6):**
   - `long_selman_sparse_sigma_eq_pi_iff`: for every `k ≥ 2`,
     `Σ_k^P = Π_k^P ↔ ∀ S, IsSparse S → Σ_k^P(S) = Π_k^P(S)`.
   - `long_selman_sparse_ph_collapse_iff`: for every `k ≥ 2`,
     `PH = Σ_k^P ↔ ∀ S, IsSparse S → PH(S) = Σ_k^P(S)`.
   - `long_selman_sparse_sigma_subset_pi_rel` and the `k = 2` specialization
     `long_selman_sparse_sigma2_eq_pi2_iff`.
-/

set_option autoImplicit false

namespace PNP.LS86SparsePHCollapseRelCore

open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound)
open PNP.ConstructiveKarpLipton (emptyOracle wordsUpTo mem_wordsUpTo_iff)
open PNP.LS86SparseTableOraclePHCore

/-! ## Section 1: Unrelativized Table-Evaluation Languages (`EvalTable`) -/

/-- Exact table-evaluation specification for a language `L` relative to oracle `S`: on every
encoded exact table `T` up to `qb.eval x.length`, `E (pairWord x (encodeWordList T)) = L x`. -/
def IsEvalTable (S : Oracle) (L : Word → Bool) (qb : PolyBound) (E : Word → Bool) : Prop :=
  ∀ (x : Word) (T : List Word),
    tableExact S (qb.eval x.length) T → E (pairWord x (encodeWordList T)) = L x

/-- Unrelativized table-evaluation compilation for `Σ_k^P(S)` and `Π_k^P(S)` simultaneously:
every `L ∈ Σ_k^P(S)` (respectively `Π_k^P(S)`) compiles to an unrelativized `E ∈ Σ_k^P(∅)`
(respectively `Π_k^P(∅)`) satisfying `IsEvalTable S L qb E`. -/
theorem evalTable_mem_unrel_SigmaP_and_PiP :
    ∀ (k : Nat) (S : Oracle),
      (∀ L : Word → Bool, InSigmaP k S L →
        ∃ (qb : PolyBound) (E : Word → Bool),
          InSigmaP k emptyOracle E ∧ IsEvalTable S L qb E) ∧
      (∀ L : Word → Bool, InPiP k S L →
        ∃ (qb : PolyBound) (E : Word → Bool),
          InPiP k emptyOracle E ∧ IsEvalTable S L qb E)
  | 0, S => by
      have h0 : ∀ L : Word → Bool, InP S L →
          ∃ (qb : PolyBound) (E : Word → Bool),
            InP emptyOracle E ∧ IsEvalTable S L qb E := by
        intro L ⟨p, hp⟩
        refine ⟨qBoundB p, fun u => evalB (substTableB p) emptyOracle u,
          ⟨substTableB p, fun _ => rfl⟩, fun x T hT => ?_⟩
        exact (eval_substTable_eq p S x T hT).trans (hp x)
      exact ⟨h0, h0⟩
  | k + 1, S => by
      rcases evalTable_mem_unrel_SigmaP_and_PiP k S with ⟨_, ihPi⟩
      have hSig : ∀ L : Word → Bool, InSigmaP (k + 1) S L →
          ∃ (qb : PolyBound) (E : Word → Bool),
            InSigmaP (k + 1) emptyOracle E ∧ IsEvalTable S L qb E := by
        intro L ⟨pb, M, hM, hspec⟩
        rcases ihPi M hM with ⟨qbM, EM, hEM, hEMspec⟩
        let pairBound : PolyBound :=
          ((PolyBound.const 2).mul (PolyBound.linear 1 0)).add (pb.add (PolyBound.const 1))
        let qb : PolyBound := qbM.comp pairBound
        let gLen : OracleBoolProg := .bLenLe (.snd .id) pb (.fst (.fst .id))
        let gArg : OracleWordProg :=
          .pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id))
        let EBody : Word → Bool := fun v => evalB gLen emptyOracle v && EM (evalW gArg emptyOracle v)
        have hEBody : InPiP k emptyOracle EBody :=
          inPiP_and (inP_subset_inPiP ⟨gLen, fun _ => rfl⟩) (inPiP_precomp hEM gArg)
        let E : Word → Bool := fun u =>
          (wordsUpTo (pb.eval u.length)).any (fun y => EBody (pairWord u y))
        have hE_in : InSigmaP (k + 1) emptyOracle E := by
          refine ⟨pb, EBody, hEBody, fun u => ?_⟩
          simp only [E, List.any_eq_true, mem_wordsUpTo_iff]
        refine ⟨qb, E, hE_in, fun x T hT => ?_⟩
        apply Bool.eq_iff_iff.mpr
        have hE_iff : E (pairWord x (encodeWordList T)) = true ↔
            ∃ y : Word, y.length ≤ pb.eval (pairWord x (encodeWordList T)).length ∧
              EBody (pairWord (pairWord x (encodeWordList T)) y) = true := by
          simp only [E, List.any_eq_true, mem_wordsUpTo_iff]
        rw [hE_iff, hspec x]
        constructor
        · rintro ⟨y, _, hBy⟩
          simp only [EBody, gLen, gArg, evalB, evalW, unpairWord_pairWord, Option.map_some,
            Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hBy
          rcases hBy with ⟨hy, hEMy⟩
          have hplen : (pairWord x y).length ≤ pairBound.eval x.length := by
            have ha := PolyBound.eval_add_ge ((PolyBound.const 2).mul (PolyBound.linear 1 0))
              (pb.add (PolyBound.const 1)) x.length
            have hb := PolyBound.eval_add_ge pb (PolyBound.const 1) x.length
            have hc := PolyBound.eval_mul_eq (PolyBound.const 2) (PolyBound.linear 1 0) x.length
            have hd := PolyBound.linear_ge 1 0 x.length
            simp only [pairWord_length, pairBound, PolyBound.eval_const] at ha hb hc hd ⊢
            omega
          have hqle : qbM.eval (pairWord x y).length ≤ qb.eval x.length :=
            le_trans (qbM.mono hplen) (PolyBound.eval_comp_ge qbM pairBound x.length)
          have hTM := hEMspec (pairWord x y) T (tableExact_of_le hqle hT)
          exact ⟨y, hy, hTM.symm.trans hEMy⟩
        · rintro ⟨y, hy, hMy⟩
          have hplen : (pairWord x y).length ≤ pairBound.eval x.length := by
            have ha := PolyBound.eval_add_ge ((PolyBound.const 2).mul (PolyBound.linear 1 0))
              (pb.add (PolyBound.const 1)) x.length
            have hb := PolyBound.eval_add_ge pb (PolyBound.const 1) x.length
            have hc := PolyBound.eval_mul_eq (PolyBound.const 2) (PolyBound.linear 1 0) x.length
            have hd := PolyBound.linear_ge 1 0 x.length
            simp only [pairWord_length, pairBound, PolyBound.eval_const] at ha hb hc hd ⊢
            omega
          have hqle : qbM.eval (pairWord x y).length ≤ qb.eval x.length :=
            le_trans (qbM.mono hplen) (PolyBound.eval_comp_ge qbM pairBound x.length)
          have hTM := hEMspec (pairWord x y) T (tableExact_of_le hqle hT)
          have hxle : x.length ≤ (pairWord x (encodeWordList T)).length := by
            simp only [pairWord_length]; omega
          refine ⟨y, le_trans hy (pb.mono hxle), ?_⟩
          simp [EBody, gLen, gArg, evalB, evalW, unpairWord_pairWord, hy, hTM, hMy]
      have hPi : ∀ L : Word → Bool, InPiP (k + 1) S L →
          ∃ (qb : PolyBound) (E : Word → Bool),
            InPiP (k + 1) emptyOracle E ∧ IsEvalTable S L qb E := by
        intro L hL
        rcases hSig (compLang L) ((inPiP_iff_compLang_inSigmaP (k + 1) S L).mp hL) with
          ⟨qb, E, hE, hEspec⟩
        refine ⟨qb, compLang E, ?_, fun x T hT => ?_⟩
        · exact (inPiP_iff_compLang_inSigmaP (k + 1) emptyOracle (compLang E)).mpr
            (by simpa [compLang_compLang] using hE)
        · have heq := hEspec x T hT
          simp only [compLang] at heq ⊢
          rw [heq, Bool.not_not]
      exact ⟨hSig, hPi⟩

/-- Unrelativized table-evaluation theorem for `Σ_k^P(S)`. -/
theorem evalTable_mem_unrel_SigmaP {k : Nat} {S : Oracle} {L : Word → Bool}
    (h : InSigmaP k S L) :
    ∃ (qb : PolyBound) (E : Word → Bool),
      InSigmaP k emptyOracle E ∧ IsEvalTable S L qb E :=
  (evalTable_mem_unrel_SigmaP_and_PiP k S).1 L h

/-- Unrelativized table-evaluation theorem for `Π_k^P(S)`: every `L ∈ Π_k^P(S)` compiles to an
unrelativized `EvalTable` language in `Π_k^P(∅)`. -/
theorem evalTable_mem_unrel_PiP {k : Nat} {S : Oracle} {L : Word → Bool}
    (h : InPiP k S L) :
    ∃ (qb : PolyBound) (E : Word → Bool),
      InPiP k emptyOracle E ∧ IsEvalTable S L qb E :=
  (evalTable_mem_unrel_SigmaP_and_PiP k S).2 L h

/-! ## Section 2: Computable Sparse-Table Verification in `Π_1^P(S)` -/

/-- Decidable check that `t` decodes to a list `T` all of whose entries are accepted by `S`. -/
def tableSoundBool (S : Oracle) (t : Word) : Bool :=
  match decodeWordList t with
  | some ws => ws.all S
  | none => false

/-- Decidable check that the table `snd u` contains every word of length `≤ qb(|fst u|)` accepted
by oracle `S`. -/
def tableCompleteBool (S : Oracle) (qb : PolyBound) (u : Word) : Bool :=
  let x := ((unpairWord u).map Prod.fst).getD []
  let t := ((unpairWord u).map Prod.snd).getD []
  (wordsUpTo (qb.eval x.length)).all fun w => !S w || memTableFn t w

/-- Combined exact-table predicate on `pairWord x t`: `t` is a valid encoding of a list `T` that
is both sound for `S` and complete up to `qb.eval x.length`. -/
def goodTableBool (S : Oracle) (qb : PolyBound) (u : Word) : Bool :=
  tableSoundBool S (((unpairWord u).map Prod.snd).getD []) && tableCompleteBool S qb u

/-- Exact characterization of `goodTableBool S qb` on paired inputs `pairWord x t`. -/
theorem goodTableBool_pairWord_iff (S : Oracle) (qb : PolyBound) (x t : Word) :
    goodTableBool S qb (pairWord x t) = true ↔
      ∃ T : List Word, t = encodeWordList T ∧ tableExact S (qb.eval x.length) T := by
  simp only [goodTableBool, tableSoundBool, tableCompleteBool, unpairWord_pairWord,
    Option.map_some, Option.getD_some, Bool.and_eq_true, List.all_eq_true, mem_wordsUpTo_iff,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hsound, hcomp⟩
    cases hdec : decodeWordList t with
    | none => simp [hdec] at hsound
    | some T =>
        have ht : t = encodeWordList T := decodeWordList_sound t T hdec
        refine ⟨T, ht, ?_, ?_⟩
        · intro w hw
          simp only [hdec, List.all_eq_true] at hsound
          exact hsound w hw
        · intro w hlen hSw
          rcases hcomp w hlen with hfalse | hmem
          · rw [hSw] at hfalse; cases hfalse
          · rw [ht, memTableFn_encodeWordList, decide_eq_true_eq] at hmem
            exact hmem
  · rintro ⟨T, rfl, hsound, hcomp⟩
    refine ⟨?_, fun w hlen => ?_⟩
    · simp only [decodeWordList_encodeWordList, List.all_eq_true]
      exact fun w hw => hsound w hw
    · cases hSw : S w with
      | false => exact Or.inl rfl
      | true =>
          right
          rw [memTableFn_encodeWordList, decide_eq_true_eq]
          exact hcomp w hlen hSw

/-- `tableSoundBool S (snd u)` belongs to `P(S)`. -/
theorem tableSoundBool_inP (S : Oracle) :
    InP S (fun u => tableSoundBool S (((unpairWord u).map Prod.snd).getD [])) :=
  ⟨.bTableSound (.snd .id), fun _ => rfl⟩

/-- `tableCompleteBool S qb` belongs to `Π_1^P(S)` via a single universal query check over all
words of length `≤ qb(|fst u|)`. -/
theorem tableCompleteBool_inPiP1 (S : Oracle) (qb : PolyBound) :
    InPiP 1 S (tableCompleteBool S qb) := by
  let bodyProg : OracleBoolProg :=
    .bOr (.bNot (.bLenLe (.snd .id) qb (.fst (.fst .id))))
      (.bOr (.bNot (.bQuery (.snd .id))) (.bMemTable (.snd .id) (.snd (.fst .id))))
  refine ⟨qb, fun z => evalB bodyProg S z, ⟨bodyProg, fun _ => rfl⟩, fun u => ?_⟩
  simp only [tableCompleteBool, List.all_eq_true, mem_wordsUpTo_iff, Bool.or_eq_true,
    Bool.not_eq_true', bodyProg, evalB, evalW, unpairWord_pairWord, Option.map_some,
    Option.getD_some]
  have hfst : (((unpairWord u).map Prod.fst).getD []).length ≤ u.length := by
    cases hu : unpairWord u with
    | none => simp
    | some p =>
        have hlen := congrArg List.length (unpairWord_sound hu)
        simp only [pairWord_length] at hlen
        simp only [Option.map_some, Option.getD_some]
        omega
  constructor
  · intro hall w _
    by_cases hle : w.length ≤ qb.eval (((unpairWord u).map Prod.fst).getD []).length
    · exact Or.inr (hall w hle)
    · exact Or.inl (by simp [hle])
  · intro hall w hle
    have hw' : w.length ≤ qb.eval u.length := le_trans hle (qb.mono hfst)
    rcases hall w hw' with hnot | hok
    · exfalso
      simp [hle] at hnot
    · exact hok

/-- Combined exact-table verification `goodTableBool S qb` lies in `Π_1^P(S)`. -/
theorem goodTableBool_inPiP1 (S : Oracle) (qb : PolyBound) :
    InPiP 1 S (goodTableBool S qb) :=
  inPiP_and (inP_subset_inPiP (tableSoundBool_inP S)) (tableCompleteBool_inPiP1 S qb)

/-! ## Section 3: Relativized Upward Polynomial-Hierarchy Collapse -/

/-- Auxiliary upward-collapse induction: for every oracle `A` and `k ≥ 1`, if `Π_k^P(A) ⊆ Σ_k^P(A)`
then every higher level `Σ_{k+d}^P(A)` and `Π_{k+d}^P(A)` collapses into `Σ_k^P(A)` and `Π_k^P(A)`. -/
theorem ph_upward_collapse_step (k : Nat) (hk : 1 ≤ k) (A : Oracle)
    (hcol : ∀ L : Word → Bool, InPiP k A L → InSigmaP k A L) :
    ∀ d : Nat,
      (∀ L : Word → Bool, InSigmaP (k + d) A L → InSigmaP k A L) ∧
      (∀ L : Word → Bool, InPiP (k + d) A L → InPiP k A L) := by
  have hcolS : ∀ L : Word → Bool, InSigmaP k A L → InPiP k A L := fun L hL =>
    (inPiP_iff_compLang_inSigmaP k A L).mpr (hcol (compLang L)
      ((inSigmaP_iff_compLang_inPiP k A L).mp hL))
  intro d
  induction d with
  | zero =>
      exact ⟨fun _ h => h, fun _ h => h⟩
  | succ d ih =>
      rcases ih with ⟨ihS, ihP⟩
      have hSig : ∀ L : Word → Bool, InSigmaP (k + (d + 1)) A L → InSigmaP k A L := by
        intro L hL
        have hL' : InSigmaP ((k + d) + 1) A L := by simpa [Nat.add_assoc] using hL
        rcases hL' with ⟨pb, M, hM, hspec⟩
        have hMk : InSigmaP k A M := hcol M (ihP M hM)
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact inSigmaP_exists_merge pb hMk hspec
      have hPi : ∀ L : Word → Bool, InPiP (k + (d + 1)) A L → InPiP k A L := by
        intro L hL
        have hcomp : InSigmaP (k + (d + 1)) A (compLang L) :=
          (inPiP_iff_compLang_inSigmaP (k + (d + 1)) A L).mp hL
        exact (inPiP_iff_compLang_inSigmaP k A L).mpr (hSig (compLang L) hcomp)
      exact ⟨hSig, hPi⟩

/-- Relativized upward PH collapse: for any oracle `A` and any `k ≥ 1`, `Π_k^P(A) ⊆ Σ_k^P(A)`
collapses the entire relativized hierarchy `PH(A)` to `Σ_k^P(A)`. -/
theorem ph_upward_collapse {k : Nat} (hk : 1 ≤ k) {A : Oracle}
    (hcol : ∀ L : Word → Bool, InPiP k A L → InSigmaP k A L) :
    ∀ L : Word → Bool, InPH A L → InSigmaP k A L := by
  intro L ⟨j, hLj⟩
  by_cases hj : j ≤ k
  · exact inSigmaP_mono hj hLj
  · have hadd : k + (j - k) = j := by omega
    exact (ph_upward_collapse_step k hk A hcol (j - k)).1 L (hadd.symm ▸ hLj)

/-- Equivalence between `PH(A) = Σ_k^P(A)` and `Σ_k^P(A) = Π_k^P(A)` for every `k ≥ 1` and every
oracle `A`. -/
theorem ph_collapse_iff_sigma_eq_pi {k : Nat} (hk : 1 ≤ k) (A : Oracle) :
    (∀ L : Word → Bool, InPH A L → InSigmaP k A L) ↔
      (∀ L : Word → Bool, InSigmaP k A L ↔ InPiP k A L) := by
  constructor
  · intro hPH L
    have hPiToSig : ∀ M : Word → Bool, InPiP k A M → InSigmaP k A M := fun M hM =>
      hPH M ⟨k + 1, inPiP_subset_inSigmaP_succ hM⟩
    refine ⟨fun hS => ?_, hPiToSig L⟩
    exact (inPiP_iff_compLang_inSigmaP k A L).mpr
      (hPiToSig (compLang L) ((inSigmaP_iff_compLang_inPiP k A L).mp hS))
  · intro hEq
    exact ph_upward_collapse hk (fun L hL => (hEq L).mpr hL)

/-! ## Section 4: Long–Selman (1986) Sparse-Oracle Positive Relativization Theorems -/

/-- Core backward transfer (Long–Selman 1986, Theorem 3.2): for every `k ≥ 2`, if unrelativized
`Π_k^P ⊆ Σ_k^P`, then `Π_k^P(S) ⊆ Σ_k^P(S)` for EVERY sparse oracle `S`. -/
theorem long_selman_sparse_pi_subset_sigma_rel {k : Nat} (hk : 2 ≤ k)
    (hcol : ∀ L : Word → Bool, InPiP k emptyOracle L → InSigmaP k emptyOracle L)
    (S : Oracle) (hS : IsSparse S) :
    ∀ L : Word → Bool, InPiP k S L → InSigmaP k S L := by
  intro L hL
  rcases evalTable_mem_unrel_PiP hL with ⟨qb, E, hEPi, hEspec⟩
  have hESigEmpty : InSigmaP k emptyOracle E := hcol E hEPi
  have hESigS : InSigmaP k S E := inSigmaP_empty_to_oracle hESigEmpty S
  have hGoodPi1 : InPiP 1 S (goodTableBool S qb) := goodTableBool_inPiP1 S qb
  have hGoodSig : InSigmaP k S (goodTableBool S qb) :=
    inPiP_subset_inSigmaP_of_lt (by omega : 1 < k) hGoodPi1
  have hBodySig : InSigmaP k S (fun u => goodTableBool S qb u && E u) :=
    inSigmaP_and hGoodSig hESigS
  rcases encodeWordList_oracleTable_poly_of_sparse hS with ⟨tb, htb⟩
  let tBound : PolyBound := tb.comp qb
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine inSigmaP_exists_merge tBound hBodySig (fun x => ?_)
  constructor
  · intro hLx
    let T := oracleTable S (qb.eval x.length)
    refine ⟨encodeWordList T, ?_, ?_⟩
    · exact le_trans (htb (qb.eval x.length)) (PolyBound.eval_comp_ge tb qb x.length)
    · simp only [Bool.and_eq_true]
      refine ⟨(goodTableBool_pairWord_iff S qb x (encodeWordList T)).mpr
        ⟨T, rfl, tableExact_oracleTable S (qb.eval x.length)⟩, ?_⟩
      exact (hEspec x T (tableExact_oracleTable S (qb.eval x.length))).trans hLx
  · rintro ⟨t, _, hAnd⟩
    simp only [Bool.and_eq_true] at hAnd
    rcases hAnd with ⟨hGood, hEt⟩
    rcases (goodTableBool_pairWord_iff S qb x t).mp hGood with ⟨T, rfl, hExact⟩
    exact (hEspec x T hExact).symm.trans hEt

/-- Dual inclusion transfer: for every `k ≥ 2`, `Σ_k^P ⊆ Π_k^P` transfers to `Σ_k^P(S) ⊆ Π_k^P(S)`
for every sparse oracle `S`. -/
theorem long_selman_sparse_sigma_subset_pi_rel {k : Nat} (hk : 2 ≤ k)
    (hcol : ∀ L : Word → Bool, InSigmaP k emptyOracle L → InPiP k emptyOracle L)
    (S : Oracle) (hS : IsSparse S) :
    ∀ L : Word → Bool, InSigmaP k S L → InPiP k S L := by
  have hPiToSig : ∀ L : Word → Bool, InPiP k emptyOracle L → InSigmaP k emptyOracle L := by
    intro L hL
    have hcomp := hcol (compLang L) ((inPiP_iff_compLang_inSigmaP k emptyOracle L).mp hL)
    exact (inSigmaP_iff_compLang_inPiP k emptyOracle L).mpr hcomp
  intro L hL
  have hSrel := long_selman_sparse_pi_subset_sigma_rel hk hPiToSig S hS (compLang L)
    ((inSigmaP_iff_compLang_inPiP k S L).mp hL)
  exact (inPiP_iff_compLang_inSigmaP k S L).mpr hSrel

/-- **Flagship Theorem 1 (Long–Selman 1986, Theorem 3.2):** For every `k ≥ 2`,
`Σ_k^P = Π_k^P` holds unrelativized if and only if `Σ_k^P(S) = Π_k^P(S)` holds relative to every
sparse oracle `S`. -/
theorem long_selman_sparse_sigma_eq_pi_iff {k : Nat} (hk : 2 ≤ k) :
    (∀ L : Word → Bool, InSigmaP k emptyOracle L ↔ InPiP k emptyOracle L) ↔
      (∀ S : Oracle, IsSparse S →
        ∀ L : Word → Bool, InSigmaP k S L ↔ InPiP k S L) := by
  constructor
  · intro hEq S hS L
    exact ⟨long_selman_sparse_sigma_subset_pi_rel hk (fun M hM => (hEq M).mp hM) S hS L,
      long_selman_sparse_pi_subset_sigma_rel hk (fun M hM => (hEq M).mpr hM) S hS L⟩
  · intro hAll
    exact hAll emptyOracle isSparse_emptyOracle

/-- Level-2 specialization of Long–Selman Theorem 3.2:
`Σ_2^P = Π_2^P ↔ ∀ S sparse, Σ_2^P(S) = Π_2^P(S)`. -/
theorem long_selman_sparse_sigma2_eq_pi2_iff :
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ↔
      (∀ S : Oracle, IsSparse S →
        ∀ L : Word → Bool, InSigmaP 2 S L ↔ InPiP 2 S L) :=
  long_selman_sparse_sigma_eq_pi_iff (k := 2) (Nat.le_refl 2)

/-- **Flagship Theorem 1b (Long–Selman 1986, Theorem 3.6):** For every `k ≥ 2`, the Polynomial
Hierarchy collapses to `Σ_k^P` unrelativized if and only if `PH(S) = Σ_k^P(S)` relative to every
sparse oracle `S`. -/
theorem long_selman_sparse_ph_collapse_iff {k : Nat} (hk : 2 ≤ k) :
    (∀ L : Word → Bool, InPH emptyOracle L → InSigmaP k emptyOracle L) ↔
      (∀ S : Oracle, IsSparse S →
        ∀ L : Word → Bool, InPH S L → InSigmaP k S L) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk
  constructor
  · intro hPH S hS
    have hEqEmpty := (ph_collapse_iff_sigma_eq_pi hk1 emptyOracle).mp hPH
    have hEqS := (long_selman_sparse_sigma_eq_pi_iff hk).mp hEqEmpty S hS
    exact (ph_collapse_iff_sigma_eq_pi hk1 S).mpr hEqS
  · intro hAll
    exact hAll emptyOracle isSparse_emptyOracle

/-- Adjacent-level collapse corollary: for every `k ≥ 2`,
`Σ_{k+1}^P = Σ_k^P ↔ ∀ S sparse, Σ_{k+1}^P(S) = Σ_k^P(S)`. -/
theorem long_selman_sparse_sigma_succ_collapse_iff {k : Nat} (hk : 2 ≤ k) :
    (∀ L : Word → Bool, InSigmaP (k + 1) emptyOracle L → InSigmaP k emptyOracle L) ↔
      (∀ S : Oracle, IsSparse S →
        ∀ L : Word → Bool, InSigmaP (k + 1) S L → InSigmaP k S L) := by
  constructor
  · intro hCol S hS L hL
    have hPiEmpty : ∀ M : Word → Bool, InPiP k emptyOracle M → InSigmaP k emptyOracle M :=
      fun M hM => hCol M (inPiP_subset_inSigmaP_succ hM)
    have hPH : ∀ M : Word → Bool, InPH emptyOracle M → InSigmaP k emptyOracle M :=
      ph_upward_collapse (le_trans (by decide : 1 ≤ 2) hk) hPiEmpty
    exact (long_selman_sparse_ph_collapse_iff hk).mp hPH S hS L ⟨k + 1, hL⟩
  · intro hAll
    exact hAll emptyOracle isSparse_emptyOracle

end PNP.LS86SparsePHCollapseRelCore
