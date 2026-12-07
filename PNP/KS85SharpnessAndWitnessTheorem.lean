/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KS85CircuitSizeLownessCore

/-!
# Ko–Schöning (1985): Sharpness Contrasts and Executable `decide` Witnesses

This module establishes the structural sharpness boundaries and executable finite witnesses for
Ko and Schöning (1985), *"On Circuit-Size Complexity and the Low Hierarchy in NP"*,
*SIAM Journal on Computing* **14**(1):41–51 (`doi:10.1137/0214003`):

1. **Sharpness Contrast 1 (`ks85_non_np_tally_escapes_all_low_levels`):**
   Constructs an explicit non-`NP` tally language `tallyDiag ∈ TALLY ⊆ SPARSE ⊆ P/poly`
   diagonalizing against every syntactic `Σ_k^P` predicate in `PH`, proving `tallyDiag ∉ PH`
   while `tallyDiag ∈ P^{tallyDiag} ⊆ Σ_k^{P, tallyDiag}` for every `k : Nat`. Thus
   `Σ_k^{P, tallyDiag} ≠ Σ_k^P` and `tallyDiag ∉ L_k` for all `k` (in particular `k = 2, 3`),
   showing that the `A ∈ NP` hypothesis is strictly essential in every Ko–Schöning lowness theorem.
2. **Sharpness Contrast 2 (`ks85_circuit_check_quantifier_gap`):**
   Proves that verifying a candidate circuit for an arbitrary `NP` language decomposes into a
   `Π_2` soundness condition (`∀ z, C(z) = true → ∃ w, V(z, w)`) and a `Π_1` completeness condition
   (`∀ z w, C(z) = false → ¬ V(z, w)`), and exhibits a concrete 3-bit `NP` verifier with a
   false-positive circuit passing `Π_1` completeness while flipping a `Σ_2^{P, A}` query.
3. **Sharpness Contrast 3 (`ks85_low2_high0_collapses_ph`, `ks85_low3_high0_collapses_ph`,
   `ks85_low_high_disjoint_of_ph_infinite`):**
   Proves that `L_2 ∩ H_0` collapses `PH` to `Σ_2^P`, `L_3 ∩ H_0` collapses `PH` to `Σ_3^P`, and
   `L_k ∩ H_0 = ∅` whenever `Σ_{k+1}^P ≠ Σ_k^P`.
4. **Executable `decide` Witnesses (4 kernel-checked finite witnesses):**
   - `ks85_witness1_sigma3_circuit_sim` (`Σ_3^{P, A} → Σ_3^P` 3-alternation circuit simulation),
   - `ks85_witness2_sparse_census_exhaustiveness` (sparse `NP` witness list + `∀`-exhaustiveness),
   - `ks85_witness3_cnf_self_red_consistency` (`CNF-SAT` 2-variable downward self-reduction check),
   - `ks85_witness4_apt_exception_decision` (`APT` partial decider + sparse exception witness list).
-/

namespace PNP.KS85

/-! ## Section 1: Injective Syntactic Encoding of `PH` Descriptions and Tally Diagonalization -/

/-- Positive-integer binary encoding of a binary word (bijection `Word → {n : Nat // 0 < n}`). -/
def wordToNat : Word → Nat
  | [] => 1
  | false :: bs => 2 * wordToNat bs
  | true :: bs => 2 * wordToNat bs + 1

/-- `wordToNat w` is always strictly positive. -/
theorem wordToNat_pos (w : Word) : 0 < wordToNat w := by
  induction w with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [wordToNat] <;> omega

/-- `wordToNat` is injective on `Word`. -/
theorem wordToNat_inj {w₁ w₂ : Word} (h : wordToNat w₁ = wordToNat w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b bs =>
      have hp := wordToNat_pos bs
      cases b <;> simp only [wordToNat] at h <;> omega
  | cons b₁ t₁ ih =>
    cases w₂ with
    | nil =>
      have hp := wordToNat_pos t₁
      cases b₁ <;> simp only [wordToNat] at h <;> omega
    | cons b₂ t₂ =>
      cases b₁ <;> cases b₂ <;> simp only [wordToNat] at h
      · exact congrArg (List.cons false) (ih (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih (by omega))

/-- Unary length encoding of a natural number as a word (`List.replicate n true`). -/
def natTag (n : Nat) : Word := List.replicate n true

/-- Length of `natTag n` is `n`. -/
@[simp] theorem natTag_length (n : Nat) : (natTag n).length = n := List.length_replicate

/-- Encodes a `PolyBound` into a binary word. -/
def encodePolyBound (p : PolyBound) : Word := pairWord (natTag p.coeff) (natTag p.deg)

/-- Decodes a `PolyBound` from its word encoding. -/
def decodePolyBound (w : Word) : PolyBound := ⟨(fstWord w).length, (sndWord w).length⟩

/-- `decodePolyBound` is a left inverse to `encodePolyBound`. -/
@[simp] theorem decodePolyBound_encodePolyBound (p : PolyBound) :
    decodePolyBound (encodePolyBound p) = p := by
  cases p; simp [decodePolyBound, encodePolyBound]

/-- Encodes a `List Nat` into a binary word via `packList`. -/
def encodeNatList (ns : List Nat) : Word := packList (ns.map natTag)

/-- Decodes a `List Nat` from its word encoding. -/
def decodeNatList (w : Word) : List Nat := (unpackList w).map List.length

/-- `decodeNatList` is a left inverse to `encodeNatList`. -/
@[simp] theorem decodeNatList_encodeNatList (ns : List Nat) :
    decodeNatList (encodeNatList ns) = ns := by
  simp [decodeNatList, encodeNatList, Function.comp_def]

/-- Encodes a `Bool` as a 1-bit word. -/
def encodeBool (b : Bool) : Word := [b]

/-- `wordToBool` is a left inverse to `encodeBool`. -/
@[simp] theorem wordToBool_encodeBool (b : Bool) : wordToBool (encodeBool b) = b := by
  cases b <;> rfl

/-- Tagged word constructor `pairWord (natTag tag) payload`. -/
def tagWord (tag : Nat) (payload : Word) : Word := pairWord (natTag tag) payload

/-- Length of `tagWord tag payload` strictly exceeds `payload.length`. -/
theorem payload_lt_tagWord (tag : Nat) (payload : Word) :
    payload.length < (tagWord tag payload).length := by
  simp only [tagWord, pairWord_length, natTag_length]; omega

/-- First component of `pairWord a b` is strictly shorter than `pairWord a b`. -/
theorem fst_lt_pairWord (a b : Word) : a.length < (pairWord a b).length := by
  rw [pairWord_length]; omega

/-- Second component of `pairWord a b` is strictly shorter than `pairWord a b`. -/
theorem snd_lt_pairWord (a b : Word) : b.length < (pairWord a b).length := by
  rw [pairWord_length]; omega

/-- Complete self-delimiting binary encoding of `OracleWordProg`. -/
def encodeProg : OracleWordProg → Word
  | .constWord w => tagWord 0 w
  | .input => tagWord 1 []
  | .var i => tagWord 2 (natTag i)
  | .ctxAt i => tagWord 3 (natTag i)
  | .letIn e₁ e₂ => tagWord 4 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .withInput e₁ e₂ => tagWord 5 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .withCtx e₁ e₂ => tagWord 6 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .isEmpty e => tagWord 7 (encodeProg e)
  | .eqWord e₁ e₂ => tagWord 8 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .notBool e => tagWord 9 (encodeProg e)
  | .andBool e₁ e₂ => tagWord 10 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .orBool e₁ e₂ => tagWord 11 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .ite c t f => tagWord 12 (pair3 (encodeProg c) (encodeProg t) (encodeProg f))
  | .pair e₁ e₂ => tagWord 13 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .fst e => tagWord 14 (encodeProg e)
  | .snd e => tagWord 15 (encodeProg e)
  | .lenLePoly p e₁ e₂ => tagWord 16 (pair3 (encodePolyBound p) (encodeProg e₁) (encodeProg e₂))
  | .query e => tagWord 17 (encodeProg e)
  | .evalCircTbl e₁ e₂ => tagWord 18 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .listAll e₁ e₂ => tagWord 19 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .listAny e₁ e₂ => tagWord 20 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .listGet e₁ e₂ => tagWord 21 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .wordsUpToLog c e => tagWord 22 (pairWord (natTag c) (encodeProg e))
  | .runDFA st acc sF sT e =>
      tagWord 23 (pair3 (pairWord (natTag st) acc) (pairWord (encodeNatList sF) (encodeNatList sT))
        (encodeProg e))
  | .cnfIsZeroVar e => tagWord 24 (encodeProg e)
  | .cnfEvalZero e => tagWord 25 (encodeProg e)
  | .cnfRestrict b e => tagWord 26 (pairWord (encodeBool b) (encodeProg e))
  | .cnfEvalAssign e₁ e₂ => tagWord 27 (pairWord (encodeProg e₁) (encodeProg e₂))
  | .cnfSearchWitness e₁ e₂ => tagWord 28 (pairWord (encodeProg e₁) (encodeProg e₂))

/-- Fuel-bounded decoder for `OracleWordProg`. -/
def decodeProgFuel : Nat → Word → Option OracleWordProg
  | 0, _ => none
  | fuel + 1, w =>
    let tag := (fstWord w).length
    let p := sndWord w
    match tag with
    | 0 => some (.constWord p)
    | 1 => some .input
    | 2 => some (.var p.length)
    | 3 => some (.ctxAt p.length)
    | 4 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.letIn e₁ e₂)
    | 5 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.withInput e₁ e₂)
    | 6 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.withCtx e₁ e₂)
    | 7 => (decodeProgFuel fuel p).map .isEmpty
    | 8 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.eqWord e₁ e₂)
    | 9 => (decodeProgFuel fuel p).map .notBool
    | 10 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.andBool e₁ e₂)
    | 11 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.orBool e₁ e₂)
    | 12 => do
        let c ← decodeProgFuel fuel (fstWord p)
        let t ← decodeProgFuel fuel (fstWord (sndWord p))
        let f ← decodeProgFuel fuel (sndWord (sndWord p))
        pure (.ite c t f)
    | 13 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.pair e₁ e₂)
    | 14 => (decodeProgFuel fuel p).map .fst
    | 15 => (decodeProgFuel fuel p).map .snd
    | 16 => do
        let e₁ ← decodeProgFuel fuel (fstWord (sndWord p))
        let e₂ ← decodeProgFuel fuel (sndWord (sndWord p))
        pure (.lenLePoly (decodePolyBound (fstWord p)) e₁ e₂)
    | 17 => (decodeProgFuel fuel p).map .query
    | 18 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.evalCircTbl e₁ e₂)
    | 19 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.listAll e₁ e₂)
    | 20 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.listAny e₁ e₂)
    | 21 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.listGet e₁ e₂)
    | 22 => (decodeProgFuel fuel (sndWord p)).map (.wordsUpToLog (fstWord p).length)
    | 23 =>
        let hd := fstWord p
        let sPair := fstWord (sndWord p)
        let eW := sndWord (sndWord p)
        (decodeProgFuel fuel eW).map
          (.runDFA (fstWord hd).length (sndWord hd)
            (decodeNatList (fstWord sPair)) (decodeNatList (sndWord sPair)))
    | 24 => (decodeProgFuel fuel p).map .cnfIsZeroVar
    | 25 => (decodeProgFuel fuel p).map .cnfEvalZero
    | 26 => (decodeProgFuel fuel (sndWord p)).map (.cnfRestrict (wordToBool (fstWord p)))
    | 27 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.cnfEvalAssign e₁ e₂)
    | 28 => do
        let e₁ ← decodeProgFuel fuel (fstWord p)
        let e₂ ← decodeProgFuel fuel (sndWord p)
        pure (.cnfSearchWitness e₁ e₂)
    | _ => none

/-- `decodeProgFuel` recovers `p` whenever `fuel ≥ (encodeProg p).length`. -/
theorem decodeProgFuel_encodeProg (p : OracleWordProg) :
    ∀ fuel : Nat, (encodeProg p).length ≤ fuel → decodeProgFuel fuel (encodeProg p) = some p := by
  induction p with
  | constWord w =>
    intro fuel hf
    cases fuel with
    | zero => have := payload_lt_tagWord 0 w; simp only [encodeProg] at hf; omega
    | succ fuel => simp [encodeProg, tagWord, decodeProgFuel]
  | input =>
    intro fuel hf
    cases fuel with
    | zero => have := payload_lt_tagWord 1 []; simp only [encodeProg] at hf; omega
    | succ fuel => simp [encodeProg, tagWord, decodeProgFuel]
  | var i =>
    intro fuel hf
    cases fuel with
    | zero => have := payload_lt_tagWord 2 (natTag i); simp only [encodeProg] at hf; omega
    | succ fuel => simp [encodeProg, tagWord, decodeProgFuel]
  | ctxAt i =>
    intro fuel hf
    cases fuel with
    | zero => have := payload_lt_tagWord 3 (natTag i); simp only [encodeProg] at hf; omega
    | succ fuel => simp [encodeProg, tagWord, decodeProgFuel]
  | isEmpty e ih | notBool e ih | fst e ih | snd e ih | query e ih
  | cnfIsZeroVar e ih | cnfEvalZero e ih =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodeProg, tagWord, pairWord_length] at hf; omega
    | succ fuel =>
      have hsub : (encodeProg e).length ≤ fuel := by
        simp only [encodeProg, tagWord, pairWord_length] at hf; omega
      simp [encodeProg, tagWord, decodeProgFuel, ih fuel hsub]
  | wordsUpToLog c e ih =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodeProg, tagWord, pairWord_length] at hf; omega
    | succ fuel =>
      have hsub : (encodeProg e).length ≤ fuel := by
        simp only [encodeProg, tagWord, pairWord_length] at hf; omega
      simp [encodeProg, tagWord, decodeProgFuel, ih fuel hsub]
  | cnfRestrict b e ih =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodeProg, tagWord, pairWord_length] at hf; omega
    | succ fuel =>
      have hsub : (encodeProg e).length ≤ fuel := by
        simp only [encodeProg, tagWord, pairWord_length] at hf; omega
      simp [encodeProg, tagWord, decodeProgFuel, ih fuel hsub]
  | runDFA st acc sF sT e ih =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
    | succ fuel =>
      have hsub : (encodeProg e).length ≤ fuel := by
        simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
      simp [encodeProg, tagWord, pair3, decodeProgFuel, ih fuel hsub]
  | letIn e₁ e₂ ih₁ ih₂ | withInput e₁ e₂ ih₁ ih₂ | withCtx e₁ e₂ ih₁ ih₂
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂
  | pair e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | listAll e₁ e₂ ih₁ ih₂
  | listAny e₁ e₂ ih₁ ih₂ | listGet e₁ e₂ ih₁ ih₂ | cnfEvalAssign e₁ e₂ ih₁ ih₂
  | cnfSearchWitness e₁ e₂ ih₁ ih₂ =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodeProg, tagWord, pairWord_length] at hf; omega
    | succ fuel =>
      have h1 : (encodeProg e₁).length ≤ fuel := by
        simp only [encodeProg, tagWord, pairWord_length] at hf; omega
      have h2 : (encodeProg e₂).length ≤ fuel := by
        simp only [encodeProg, tagWord, pairWord_length] at hf; omega
      simp [encodeProg, tagWord, decodeProgFuel, ih₁ fuel h1, ih₂ fuel h2]
  | lenLePoly pb e₁ e₂ ih₁ ih₂ =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
    | succ fuel =>
      have h1 : (encodeProg e₁).length ≤ fuel := by
        simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
      have h2 : (encodeProg e₂).length ≤ fuel := by
        simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
      simp [encodeProg, tagWord, pair3, decodeProgFuel, ih₁ fuel h1, ih₂ fuel h2]
  | ite c t f ihc iht ihf =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
    | succ fuel =>
      have hc : (encodeProg c).length ≤ fuel := by
        simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
      have ht : (encodeProg t).length ≤ fuel := by
        simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
      have hf' : (encodeProg f).length ≤ fuel := by
        simp only [encodeProg, tagWord, pair3, pairWord_length] at hf; omega
      simp [encodeProg, tagWord, pair3, decodeProgFuel, ihc fuel hc, iht fuel ht, ihf fuel hf']

/-- Top-level decoder for `OracleWordProg`. -/
def decodeProg (w : Word) : Option OracleWordProg := decodeProgFuel w.length w

/-- `decodeProg` is a left inverse to `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleWordProg) :
    decodeProg (encodeProg p) = some p :=
  decodeProgFuel_encodeProg p (encodeProg p).length (Nat.le_refl _)

/-- Finite syntactic description of an arbitrary `Σ_k^P` predicate in `PH`. -/
inductive PHDesc where
  -- Base `P` level (`k = 0`) given by an `OracleWordProg` evaluated with `emptyOracle`.
  | base (p : OracleWordProg)
  -- Existential-complement quantifier alternation step (`Σ_{k+1}^P` from `Σ_k^P`).
  | existsStep (bound : PolyBound) (sub : PHDesc)
  deriving DecidableEq, Repr

/-- Exact Boolean language semantics of a `PHDesc` descriptor. -/
noncomputable def evalPHDesc : PHDesc → Lang
  | .base p => fun x => wordToBool (evalProg emptyOracle [] [] x p).val
  | .existsStep bound sub => fun x =>
      letI := Classical.dec
      decide (∃ y : Word, y.length ≤ bound.eval x.length ∧ evalPHDesc sub (pairWord x y) = false)

/-- Every language in `Σ_k^P` is realized by a finite `PHDesc` descriptor. -/
theorem exists_phDesc_of_inSigmaP : ∀ (k : Nat) {L : Lang},
    InSigmaP k emptyOracle L → ∃ d : PHDesc, ∀ x : Word, evalPHDesc d x = L x
  | 0, _, ⟨p, _, _, hdec⟩ => ⟨.base p, hdec⟩
  | k + 1, L, ⟨bound, R, hR, hLeq⟩ => by
    obtain ⟨dsub, hdsub⟩ := exists_phDesc_of_inSigmaP k hR
    refine ⟨.existsStep bound dsub, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hLeq x]
    classical
    simp only [evalPHDesc, decide_eq_true_eq]
    constructor <;> rintro ⟨y, hy, h⟩ <;> refine ⟨y, hy, ?_⟩
    · have h1 := hdsub (pairWord x y)
      rw [h] at h1
      cases hR : R (pairWord x y) with
      | false => simp [compLang, hR] at h1
      | true => rfl
    · rw [hdsub (pairWord x y)]; simp [compLang, h]

/-- Every language in `PH` (`InPH emptyOracle L`) is realized by a `PHDesc` descriptor. -/
theorem exists_phDesc_of_inPH {L : Lang} (h : InPH emptyOracle L) :
    ∃ d : PHDesc, ∀ x : Word, evalPHDesc d x = L x :=
  let ⟨k, hk⟩ := h; exists_phDesc_of_inSigmaP k hk

/-- Self-delimiting binary encoding of `PHDesc`. -/
def encodePHDesc : PHDesc → Word
  | .base p => tagWord 0 (encodeProg p)
  | .existsStep b sub => tagWord 1 (pairWord (encodePolyBound b) (encodePHDesc sub))

/-- Fuel-bounded decoder for `PHDesc`. -/
def decodePHDescFuel : Nat → Word → Option PHDesc
  | 0, _ => none
  | fuel + 1, w =>
    match (fstWord w).length with
    | 0 => (decodeProg (sndWord w)).map .base
    | 1 =>
        let p := sndWord w
        (decodePHDescFuel fuel (sndWord p)).map (.existsStep (decodePolyBound (fstWord p)))
    | _ => none

/-- `decodePHDescFuel` recovers `d` whenever `fuel ≥ (encodePHDesc d).length`. -/
theorem decodePHDescFuel_encodePHDesc (d : PHDesc) :
    ∀ fuel : Nat, (encodePHDesc d).length ≤ fuel → decodePHDescFuel fuel (encodePHDesc d) = some d := by
  induction d with
  | base p =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodePHDesc, tagWord, pairWord_length] at hf; omega
    | succ fuel => simp [encodePHDesc, tagWord, decodePHDescFuel]
  | existsStep b sub ih =>
    intro fuel hf
    cases fuel with
    | zero => simp only [encodePHDesc, tagWord, pairWord_length] at hf; omega
    | succ fuel =>
      have hsub : (encodePHDesc sub).length ≤ fuel := by
        simp only [encodePHDesc, tagWord, pairWord_length] at hf; omega
      simp [encodePHDesc, tagWord, decodePHDescFuel, ih fuel hsub]

/-- Top-level decoder for `PHDesc`. -/
def decodePHDesc (w : Word) : Option PHDesc := decodePHDescFuel w.length w

/-- `decodePHDesc` is a left inverse to `encodePHDesc`. -/
@[simp] theorem decodePHDesc_encodePHDesc (d : PHDesc) :
    decodePHDesc (encodePHDesc d) = some d :=
  decodePHDescFuel_encodePHDesc d (encodePHDesc d).length (Nat.le_refl _)

/-- Injective natural-number Gödel code for `PHDesc`. -/
def encodePHDescNat (d : PHDesc) : Nat := wordToNat (encodePHDesc d)

/-- `encodePHDescNat` is injective. -/
theorem encodePHDescNat_inj {d₁ d₂ : PHDesc} (h : encodePHDescNat d₁ = encodePHDescNat d₂) :
    d₁ = d₂ := by
  have hw := wordToNat_inj h
  have hd := congrArg decodePHDesc hw
  simp only [decodePHDesc_encodePHDesc, Option.some.injEq] at hd
  exact hd

/-- Explicit non-`NP` tally language `tallyDiag ∈ TALLY ⊆ SPARSE ⊆ P/poly` diagonalizing against
every language in the entire Polynomial Hierarchy `PH`. -/
noncomputable def tallyDiag (z : Word) : Bool :=
  letI := Classical.dec
  if ∀ b ∈ z, b = true then
    if h : ∃ d : PHDesc, encodePHDescNat d = z.length then
      !(evalPHDesc (Classical.choose h) z)
    else false
  else false

/-- `tallyDiag` is a tally language (`⊆ 1^*`). -/
theorem tallyDiag_isTally : IsTally tallyDiag := by
  intro z hTz
  classical
  unfold tallyDiag at hTz
  split at hTz
  · assumption
  · cases hTz

/-- `tallyDiag` is sparse. -/
theorem tallyDiag_isSparse : IsSparse tallyDiag :=
  isTally_implies_isSparse tallyDiag_isTally

/-- `tallyDiag` has polynomial-size Boolean circuits (`tallyDiag ∈ P/poly`). -/
theorem tallyDiag_inPPoly : InPPoly tallyDiag :=
  isTally_implies_inPPoly tallyDiag_isTally

/-- `tallyDiag` escapes the entire Polynomial Hierarchy `PH`. -/
theorem tallyDiag_not_inPH : ¬ InPH emptyOracle tallyDiag := by
  intro hPH
  obtain ⟨d, hd⟩ := exists_phDesc_of_inPH hPH
  let n := encodePHDescNat d
  let z : Word := List.replicate n true
  have hall : ∀ b ∈ z, b = true := fun b hb => List.eq_of_mem_replicate hb
  have hex : ∃ d' : PHDesc, encodePHDescNat d' = z.length := ⟨d, by simp [z, n]⟩
  have hch : Classical.choose hex = d :=
    encodePHDescNat_inj ((Classical.choose_spec hex).trans (by simp [z, n]))
  have hdiag : tallyDiag z = !(evalPHDesc d z) := by
    classical
    unfold tallyDiag
    simp only [hex, ↓reduceDIte, hch]
    split
    · rfl
    · contradiction
  rw [hd z] at hdiag
  cases hval : tallyDiag z <;> simp [hval] at hdiag

/-- **Sharpness Contrast 1 (`ks85_non_np_tally_escapes_all_low_levels`):**
Without the `A ∈ NP` hypothesis, `TALLY ⊆ SPARSE ⊆ P/poly` does NOT lie in `L_k` for ANY level
`k : Nat` (in particular `L_2` or `L_3`): `tallyDiag ∈ TALLY ∩ SPARSE ∩ P/poly` satisfies
`tallyDiag ∈ Σ_k^{P, tallyDiag} \ Σ_k^P` and `Σ_k^{P, tallyDiag} ≠ Σ_k^P` for every `k`. -/
theorem ks85_non_np_tally_escapes_all_low_levels :
    IsTally tallyDiag ∧
    IsSparse tallyDiag ∧
    InPPoly tallyDiag ∧
    ¬ InPH emptyOracle tallyDiag ∧
    (∀ k : Nat, InSigmaP k tallyDiag tallyDiag) ∧
    (∀ k : Nat, ¬ InSigmaP k emptyOracle tallyDiag) ∧
    (∀ k : Nat, ¬ (∀ L : Lang, InSigmaP k tallyDiag L → InSigmaP k emptyOracle L)) ∧
    (∀ k : Nat, ¬ InLow k tallyDiag) := by
  have hIn : ∀ k : Nat, InSigmaP k tallyDiag tallyDiag := fun k =>
    inSigmaP_mono_le (Nat.zero_le k) (oracle_inPOracle tallyDiag)
  have hNot : ∀ k : Nat, ¬ InSigmaP k emptyOracle tallyDiag := fun k hk =>
    tallyDiag_not_inPH ⟨k, hk⟩
  refine ⟨tallyDiag_isTally, tallyDiag_isSparse, tallyDiag_inPPoly, tallyDiag_not_inPH,
    hIn, hNot, fun k hcol => hNot k (hcol tallyDiag (hIn k)),
    fun k hlow => hNot k (hlow.2 tallyDiag (hIn k))⟩

/-! ## Section 2: Sharpness Contrast 2 — `L_3` vs. `L_2` Circuit-Verification Quantifier Gap -/

/-- Exact quantifier decomposition of circuit-table correctness for an `NP` language:
`C = A` on length `≤ m` iff BOTH `Π_2` soundness (`∀ z, C(z) = true → ∃ w, V(z, w)`) AND
`Π_1` completeness (`∀ z w, C(z) = false → V(z, w) = false`) hold. -/
theorem circuit_correctness_iff_pi2_sound_and_pi1_complete {A V : Lang} {pV : PolyBound}
    (hAiff : ∀ z : Word, A z = true ↔ ∃ w : Word, w.length ≤ pV.eval z.length ∧ V (pairWord z w) = true)
    (C : Oracle) (m : Nat) :
    (∀ z : Word, z.length ≤ m → C z = A z) ↔
    ((∀ z : Word, z.length ≤ m → C z = true →
        ∃ w : Word, w.length ≤ pV.eval z.length ∧ V (pairWord z w) = true) ∧
     (∀ z w : Word, z.length ≤ m → w.length ≤ pV.eval z.length →
        C z = false → V (pairWord z w) = false)) := by
  constructor
  · intro hEq
    refine ⟨fun z hz hCz => (hAiff z).mp (by rw [← hEq z hz, hCz]),
      fun z w hz hw hCz => ?_⟩
    cases hV : V (pairWord z w) with
    | false => rfl
    | true =>
      have hAz : A z = true := (hAiff z).mpr ⟨w, hw, hV⟩
      rw [← hEq z hz, hCz] at hAz; cases hAz
  · rintro ⟨hSound, hComp⟩ z hz
    cases hCz : C z with
    | true => exact ((hAiff z).mpr (hSound z hz hCz)).symm
    | false =>
      cases hAz : A z with
      | false => rfl
      | true =>
        obtain ⟨w, hw, hV⟩ := (hAiff z).mp hAz
        have hVf := hComp z w hz hw hCz
        rw [hV] at hVf; cases hVf

/-- Concrete 3-bit `NP` verifier accepting `z = [true, true, true]` with witness `w = [true]`. -/
def finNPVer (z w : Word) : Bool :=
  decide (z = [true, true, true]) && decide (w = [true])

/-- Concrete 3-bit `NP` language decided by `finNPVer` over 1-bit witnesses. -/
def finNPLang (z : Word) : Bool :=
  (allWordsOfLen 1).any (fun w => finNPVer z w)

/-- Constant-`true` false-positive 3-input Boolean circuit. -/
def fpCircuit3 : PolyCircuit := ⟨3, [.const true], 0⟩

/-- Constant-`false` false-negative 3-input Boolean circuit. -/
def fnCircuit3 : PolyCircuit := ⟨3, [.const false], 0⟩

/-- **Sharpness Contrast 2 (`ks85_circuit_check_quantifier_gap`):**
Without downward self-reducibility or sparsity, circuit correctness for a general `NP` verifier
splits into `Π_2` soundness (`∀ z ∃ w`) + `Π_1` completeness (`∀ z ∀ w`). The concrete 3-bit
false-positive circuit `fpCircuit3` passes `Π_1` completeness on every 3-bit input and 1-bit
witness yet fails `Π_2` soundness on `[false, false, false]`, flipping the single-query oracle
predicate `O [false, false, false]` from `false` to `true`. -/
theorem ks85_circuit_check_quantifier_gap :
    (∀ (A V : Lang) (pV : PolyBound),
      (∀ z : Word, A z = true ↔ ∃ w : Word, w.length ≤ pV.eval z.length ∧ V (pairWord z w) = true) →
      ∀ (C : Oracle) (m : Nat),
        (∀ z : Word, z.length ≤ m → C z = A z) ↔
        ((∀ z : Word, z.length ≤ m → C z = true →
            ∃ w : Word, w.length ≤ pV.eval z.length ∧ V (pairWord z w) = true) ∧
         (∀ z w : Word, z.length ≤ m → w.length ≤ pV.eval z.length →
            C z = false → V (pairWord z w) = false))) ∧
    ((allWordsOfLen 3).all (fun z =>
        (allWordsOfLen 1).all (fun w =>
          (!decide (evalCircuit fpCircuit3 z = false)) || decide (finNPVer z w = false))) = true) ∧
    (evalCircuit fpCircuit3 [false, false, false] = true ∧
      (allWordsOfLen 1).all (fun w => decide (finNPVer [false, false, false] w = false)) = true) ∧
    (finNPLang [false, false, false] = false ∧
      evalCircuit fpCircuit3 [false, false, false] = true) := by
  refine ⟨fun _ _ _ hAiff C m => circuit_correctness_iff_pi2_sound_and_pi1_complete hAiff C m,
    by decide, by decide, by decide⟩

/-! ## Section 3: Sharpness Contrast 3 — Low–High Collapse & Disjointness -/

/-- **Sharpness Contrast 3A (`ks85_low2_high0_collapses_ph`):**
If `A ∈ L_2 ∩ H_0` (for example an `NP`-complete sparse, `APT`, or downward self-reducible
`P/poly` set), then `PH` collapses to `Σ_2^P = Π_2^P`. -/
theorem ks85_low2_high0_collapses_ph {A : Lang} (hLow2 : InLow 2 A) (hHigh0 : InHigh 0 A) :
    (∀ L : Lang, InSigmaP 3 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
    (∀ L : Lang, InPiP 2 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
    (∀ L : Lang, InPH emptyOracle L → InSigmaP 2 emptyOracle L) :=
  inHigh_zero_inLow_implies_ph_collapse hLow2 hHigh0

/-- **Sharpness Contrast 3B (`ks85_low3_high0_collapses_ph`):**
If `A ∈ L_3 ∩ H_0` (for example an `NP`-complete `P/poly` set), then `PH` collapses to
`Σ_3^P = Π_3^P`. -/
theorem ks85_low3_high0_collapses_ph {A : Lang} (hLow3 : InLow 3 A) (hHigh0 : InHigh 0 A) :
    (∀ L : Lang, InSigmaP 4 emptyOracle L → InSigmaP 3 emptyOracle L) ∧
    (∀ L : Lang, InPiP 3 emptyOracle L → InSigmaP 3 emptyOracle L) ∧
    (∀ L : Lang, InPH emptyOracle L → InSigmaP 3 emptyOracle L) :=
  inHigh_zero_inLow_implies_ph_collapse hLow3 hHigh0

/-- **Sharpness Contrast 3C (`ks85_low_high_disjoint_of_ph_infinite`):**
Whenever `Σ_{k+1}^P ≠ Σ_k^P`, Schöning's `L_k` and `H_0` are strictly disjoint (`L_k ∩ H_0 = ∅`). -/
theorem ks85_low_high_disjoint_of_ph_infinite {k : Nat}
    (hSep : ∃ L : Lang, InSigmaP (k + 1) emptyOracle L ∧ ¬ InSigmaP k emptyOracle L)
    (A : Lang) : ¬ (InLow k A ∧ InHigh 0 A) := by
  rintro ⟨hLow, hHigh⟩
  obtain ⟨L, hL1, hLnot⟩ := hSep
  exact hLnot ((inHigh_zero_inLow_implies_ph_collapse hLow hHigh).1 L hL1)

/-! ## Section 4: Four Kernel-Checked Executable `decide` Witnesses -/

/-- Exact finite `Σ_3` 3-alternation circuit-verification checker (`∀ (z, w_neg) ∃ w_pos`) on
3-bit inputs and 1-bit witnesses for `finNPVer`. -/
def finSigma3CircCheck (C : PolyCircuit) : Bool :=
  (allWordsOfLen 3).all (fun z =>
    (allWordsOfLen 1).all (fun wNeg =>
      (if evalCircuit C z then
        (allWordsOfLen 1).any (fun wPos => finNPVer z wPos)
      else !finNPVer z wNeg)))

/-- **Executable `decide` Witness 1 (`ks85_witness1_sigma3_circuit_sim`):**
Over 3-bit inputs and 1-bit witnesses, the true circuit `allTrueCircuit 3` passes the exact
3-alternation `Σ_3` circuit check and agrees with `finNPLang` on all 8 inputs, while both the
false-positive circuit `fpCircuit3` and the false-negative circuit `fnCircuit3` are rejected. -/
theorem ks85_witness1_sigma3_circuit_sim :
    finSigma3CircCheck (allTrueCircuit 3) = true ∧
    (allWordsOfLen 3).all (fun z => decide (evalCircuit (allTrueCircuit 3) z = finNPLang z)) = true ∧
    finSigma3CircCheck fpCircuit3 = false ∧
    finSigma3CircCheck fnCircuit3 = false := by
  decide

/-- Concrete 3-bit sparse `NP` verifier accepting `{[true, false, true], [true, true, true]}` with
1-bit witnesses `[false]` and `[true]`, respectively. -/
def finSparseVer (z w : Word) : Bool :=
  (decide (z = [true, false, true]) && decide (w = [false])) ||
  (decide (z = [true, true, true]) && decide (w = [true]))

/-- Concrete 3-bit sparse `NP` language (`census = 2` out of `8` words). -/
def finSparseLang (z : Word) : Bool :=
  (allWordsOfLen 1).any (fun w => finSparseVer z w)

/-- Finite `Σ_2` sparse witness-list + `∀`-exhaustiveness checker (`∃ witList ∀ (z, w)`). -/
def finSparseCheck (witList : List (Word × Word)) : Bool :=
  witList.all (fun e => finSparseVer e.1 e.2) &&
  (allWordsOfLen 3).all (fun z =>
    (allWordsOfLen 1).all (fun w =>
      witList.any (fun e => decide (e.1 = z)) || !finSparseVer z w))

/-- Exact certified census list for `finSparseLang`. -/
def exactSparseList : List (Word × Word) :=
  [([true, false, true], [false]), ([true, true, true], [true])]

/-- Incomplete census list omitting `[true, false, true]`. -/
def incompleteSparseList : List (Word × Word) :=
  [([true, true, true], [true])]

/-- Forged census list containing a non-member `[false, false, false]`. -/
def forgedSparseList : List (Word × Word) :=
  [([false, false, false], [false]), ([true, false, true], [false]), ([true, true, true], [true])]

/-- **Executable `decide` Witness 2 (`ks85_witness2_sparse_census_exhaustiveness`):**
The exact census list passes witness validity and `∀`-exhaustiveness and matches `finSparseLang`
on all 8 inputs; the incomplete list fails `∀`-exhaustiveness; the forged list fails validity. -/
theorem ks85_witness2_sparse_census_exhaustiveness :
    ((allWordsOfLen 3).filter finSparseLang).length = 2 ∧
    finSparseCheck exactSparseList = true ∧
    (allWordsOfLen 3).all (fun z =>
      decide (exactSparseList.any (fun e => decide (e.1 = z)) = finSparseLang z)) = true ∧
    finSparseCheck incompleteSparseList = false ∧
    finSparseCheck forgedSparseList = false := by
  decide

/-- Representative 2-variable satisfiable CNF formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)`. -/
def sampleCnf2 : CnfInst := ⟨2, [[(0, true), (1, true)], [(0, false), (1, true)]]⟩

/-- Representative 2-variable unsatisfiable CNF formula `(x₀) ∧ (¬x₀)`. -/
def sampleUnsat2 : CnfInst := ⟨2, [[(0, true)], [(0, false)]]⟩

/-- Downward-closed finite list of encoded CNF instances under `restrictCnf`. -/
def sampleCnfClosure : List Word :=
  let f2a := sampleCnf2
  let f2b := sampleUnsat2
  let f1s := [restrictCnf f2a false, restrictCnf f2a true,
              restrictCnf f2b false, restrictCnf f2b true]
  let f0s := f1s.flatMap (fun f => [restrictCnf f false, restrictCnf f true])
  ([f2a, f2b] ++ f1s ++ f0s).map encodeCnf

/-- Checks local downward self-reduction consistency `O(z) = D^O(z)` across `sampleCnfClosure`. -/
def finCnfSelfRedConsistent (O : Oracle) : Bool :=
  sampleCnfClosure.all (fun z => decide (O z = wordToBool (evalProg O [] [] z cnfSelfRedProg).val))

/-- Corrupted candidate oracle flipping `sampleCnf2` from `true` to `false`. -/
def corruptedCnfOracle (z : Word) : Bool :=
  if z = encodeCnf sampleCnf2 then false else cnfSat z

/-- **Executable `decide` Witness 3 (`ks85_witness3_cnf_self_red_consistency`):**
Over the downward-closed 2-variable CNF family `sampleCnfClosure`, `cnfSat` satisfies local
downward self-reduction consistency (`evalProg cnfSat [] [] z cnfSelfRedProg`) on every instance,
whereas `corruptedCnfOracle` is immediately rejected by the `Π_1` local consistency check. -/
theorem ks85_witness3_cnf_self_red_consistency :
    cnfSat (encodeCnf sampleCnf2) = true ∧
    cnfSat (encodeCnf sampleUnsat2) = false ∧
    finCnfSelfRedConsistent cnfSat = true ∧
    finCnfSelfRedConsistent corruptedCnfOracle = false := by
  decide

/-- Concrete 3-bit `APT` partial decider returning `none` (`⊥`) only on `{[true, false, true],
[true, true, true]}` and deciding the remaining 6 words directly. -/
def finAPTDec (z : Word) : Option Bool :=
  if z = [true, false, true] || z = [true, true, true] then none
  else some (decide (z = [false, false, true]))

/-- Concrete 3-bit `NP` verifier for the `APT` target language
`{[false, false, true], [true, true, true]}`. -/
def finAPTVer (z w : Word) : Bool :=
  (decide (z = [false, false, true]) && decide (w = [false])) ||
  (decide (z = [true, true, true]) && decide (w = [true]))

/-- Target `NP ∩ APT` language over 3-bit words. -/
def finAPTLang (z : Word) : Bool :=
  (allWordsOfLen 1).any (fun w => finAPTVer z w)

/-- Evaluates the `APT` partial decider patched by a positive-exception witness list. -/
def evalFinAPT (excList : List (Word × Word)) (z : Word) : Bool :=
  match finAPTDec z with
  | some b => b
  | none => excList.any (fun e => decide (e.1 = z))

/-- Finite `Σ_2` `APT` checker verifying witnesses in `excList` and `∀`-exhaustiveness on `⊥`. -/
def finAPTCheck (excList : List (Word × Word)) : Bool :=
  excList.all (fun e => finAPTVer e.1 e.2) &&
  (allWordsOfLen 3).all (fun z =>
    (allWordsOfLen 1).all (fun w =>
      match finAPTDec z with
      | some _ => true
      | none => excList.any (fun e => decide (e.1 = z)) || !finAPTVer z w))

/-- Exact positive-exception table for `finAPTLang`. -/
def exactAPTExcList : List (Word × Word) := [([true, true, true], [true])]

/-- Forged exception table claiming `[true, false, true] ∈ finAPTLang`. -/
def forgedAPTExcList : List (Word × Word) := [([true, false, true], [false])]

/-- **Executable `decide` Witness 4 (`ks85_witness4_apt_exception_decision`):**
The partial decider `finAPTDec` leaves only 2 exceptions on length 3; `exactAPTExcList` passes
the `Σ_2` `APT` checker and matches `finAPTLang` on all 8 inputs, while the empty table `[]`
fails `∀`-exhaustiveness and `forgedAPTExcList` fails witness validity. -/
theorem ks85_witness4_apt_exception_decision :
    ((allWordsOfLen 3).filter (fun z => (finAPTDec z).isNone)).length = 2 ∧
    finAPTCheck exactAPTExcList = true ∧
    (allWordsOfLen 3).all (fun z => decide (evalFinAPT exactAPTExcList z = finAPTLang z)) = true ∧
    finAPTCheck [] = false ∧
    finAPTCheck forgedAPTExcList = false := by
  decide

/-! ## Section 5: Combined Sharpness and Witness Bundle -/

/-- Combined bundle theorem packaging all three Ko–Schöning (1985) sharpness contrasts and all
four kernel-checked executable `decide` witnesses. -/
theorem ks85_sharpness_and_witnesses_bundle :
    (IsTally tallyDiag ∧ IsSparse tallyDiag ∧ InPPoly tallyDiag ∧
      ¬ InPH emptyOracle tallyDiag ∧
      (∀ k : Nat, InSigmaP k tallyDiag tallyDiag) ∧
      (∀ k : Nat, ¬ InSigmaP k emptyOracle tallyDiag) ∧
      (∀ k : Nat, ¬ (∀ L : Lang, InSigmaP k tallyDiag L → InSigmaP k emptyOracle L)) ∧
      (∀ k : Nat, ¬ InLow k tallyDiag)) ∧
    ((∀ (A : Lang), InLow 2 A → InHigh 0 A →
        (∀ L, InSigmaP 3 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
        (∀ L, InPiP 2 emptyOracle L → InSigmaP 2 emptyOracle L) ∧
        (∀ L, InPH emptyOracle L → InSigmaP 2 emptyOracle L)) ∧
     (∀ (A : Lang), InLow 3 A → InHigh 0 A →
        (∀ L, InSigmaP 4 emptyOracle L → InSigmaP 3 emptyOracle L) ∧
        (∀ L, InPiP 3 emptyOracle L → InSigmaP 3 emptyOracle L) ∧
        (∀ L, InPH emptyOracle L → InSigmaP 3 emptyOracle L))) ∧
    (finSigma3CircCheck (allTrueCircuit 3) = true ∧
      finSigma3CircCheck fpCircuit3 = false ∧
      finSigma3CircCheck fnCircuit3 = false) ∧
    (finSparseCheck exactSparseList = true ∧
      finSparseCheck incompleteSparseList = false ∧
      finSparseCheck forgedSparseList = false) ∧
    (finCnfSelfRedConsistent cnfSat = true ∧
      finCnfSelfRedConsistent corruptedCnfOracle = false) ∧
    (finAPTCheck exactAPTExcList = true ∧
      finAPTCheck [] = false ∧
      finAPTCheck forgedAPTExcList = false) :=
  ⟨ks85_non_np_tally_escapes_all_low_levels,
   ⟨fun _ h2 h0 => ks85_low2_high0_collapses_ph h2 h0,
    fun _ h3 h0 => ks85_low3_high0_collapses_ph h3 h0⟩,
   ⟨ks85_witness1_sigma3_circuit_sim.1,
    ks85_witness1_sigma3_circuit_sim.2.2.1,
    ks85_witness1_sigma3_circuit_sim.2.2.2⟩,
   ⟨ks85_witness2_sparse_census_exhaustiveness.2.1,
    ks85_witness2_sparse_census_exhaustiveness.2.2.2.1,
    ks85_witness2_sparse_census_exhaustiveness.2.2.2.2⟩,
   ⟨ks85_witness3_cnf_self_red_consistency.2.2.1,
    ks85_witness3_cnf_self_red_consistency.2.2.2⟩,
   ⟨ks85_witness4_apt_exception_decision.2.1,
    ks85_witness4_apt_exception_decision.2.2.2.1,
    ks85_witness4_apt_exception_decision.2.2.2.2⟩⟩

end PNP.KS85
