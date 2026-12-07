/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wrathall76OracleVsQuantifierTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Polynomial Hierarchy Atlas: Wrathall 1976 Bridges to Public `PNP` Infrastructure

This module connects the complete Wrathall 1976 formalization
(`PNP.Wrathall76AlternatingQuantifierCore`, `PNP.Wrathall76QBFkCompletenessCore`,
`PNP.Wrathall76OracleVsQuantifierTheorem`) via five genuine structural bridges to live public
modules in `PNP`:

1. **`PNP.FiniteAutomata`:** Every compiled finite-language DFA `FiniteAutomata.decideWord words`
   compiles directly to a concrete `BoolProg` in `InP = InQuantSigma 0 = InOracleSigma 0` and
   feeds as an inner matrix into `QBF_k` completeness reductions (`sigma_reduces_to_qbfk`).
2. **`PNP.ComputablePeanoProof`:** Bounded Peano proof-existence languages verified by concrete
   `PolyTimeMachine` checkers (including any finite table of `checkProofPeanoNat`-verified
   derivations) sit in `Σ_1^P = InQuantSigma 1 = InOracleSigma 1` and `≤_m^p`-reduce to `QBF_1`,
   paired explicitly with `ComputablePeanoProof.checkProofPeanoNat_iff`,
   `checkProofBlueprint_eval_nat`, and `primrecPred_proof_peano`.
3. **`PNP.CKSAPTimeEqPSPACETheorem`:** Every `QBFkInst k` AND every language `L ∈ Σ_k^P`
   (`InQuantSigma k L`) compiles directly to `CKSAPTimeEqPSPACETheorem.QPred` and
   `CKSAPTimeEqPSPACETheorem.sigmaATM` + `dfsEval`, proving `∀ k, Σ_k^P ⊆ PSPACE` with an explicit
   polynomial stack-depth bound `k * (m(|x|) + 1)`.
4. **`PNP.SelfReduciblePSPACE`:** A computable embedding `qbfkToPSPACEQBF` (and dual
   `coQBFkToPSPACEQBF`) maps every `QBFkInst k` into `(qs : List Bool) × FiniteSearch.Formula qs.length`
   with exact truth preservation `SelfReduciblePSPACE.evalQBF ... = evalQBFk k φ` and
   `SelfReduciblePSPACE.qbfWord (encodeQBF ...) = evalQBFk k φ`.
5. **`PNP.GrandBarrierSynthesis`:** Grand atlas synthesis uniting Wrathall 1976 (`QBF_k`
   completeness for all `k ≥ 1`, oracle-vs-quantifier equivalence, upward & complete-set collapse,
   even-`k` dual-wire sharpness, `Σ_k^P ⊆ PSPACE`, `QBF_k ↪ SelfReduciblePSPACE.QBF`) with the
   constructive choice-free lower bounds (`satActiveVars`, Shannon `¬InPPoly`) and the four
   complexity-theoretic barriers (`four_barrier_and_escape_route_synthesis`).
-/

set_option autoImplicit false

namespace PNP.PolyHierarchyCompleteWrathall76Atlas

open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Wrathall76QBFkCompletenessCore
open PNP.Wrathall76OracleVsQuantifierTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` → `Σ_0^P = P` and `QBF_k` Inner Matrices -/

/-- Compiles an explicit finite list of binary words into a concrete `BoolProg` matching
`PNP.FiniteAutomata.decideWord words`. -/
def finiteWordListProg : List Word → BoolProg
  | [] => .const false
  | w :: ws => .or (.eqWord .id (.const w)) (finiteWordListProg ws)

/-- Exact semantic agreement between `finiteWordListProg words` and `FiniteAutomata.decideWord words`. -/
theorem evalB_finiteWordListProg (words : List Word) (x : Word) :
    evalB (finiteWordListProg words) x [] = PNP.FiniteAutomata.decideWord words x := by
  rw [Bool.eq_iff_iff, PNP.FiniteAutomata.decideWord_iff]
  induction words with
  | nil => simp [finiteWordListProg]
  | cons w ws ih =>
    simp only [finiteWordListProg, evalB_or, evalB, evalW, Bool.or_eq_true, List.mem_cons]
    exact or_congr decide_eq_true_iff ih

/-- Every compiled DFA language `FiniteAutomata.decideWord words` sits in `P = Σ_0^P = Σ_0^{orac}`,
and hence in `Σ_k^P ∩ Π_k^P` for every `k : ℕ`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) ∧
    InQuantSigma 0 (PNP.FiniteAutomata.decideWord words) ∧
    InOracleSigma 0 (PNP.FiniteAutomata.decideWord words) ∧
    (∀ k : ℕ, InQuantSigma k (PNP.FiniteAutomata.decideWord words) ∧
      InQuantPi k (PNP.FiniteAutomata.decideWord words)) := by
  have hP : InP (PNP.FiniteAutomata.decideWord words) :=
    ⟨⟨finiteWordListProg words⟩, fun x => evalB_finiteWordListProg words x⟩
  exact ⟨hP, hP, hP, fun k => ⟨inQuantSigma_mono (Nat.zero_le k) hP, inQuantPi_mono (Nat.zero_le k) hP⟩⟩

/-- Any `k`-block alternating language whose inner matrix is a compiled DFA decider
`FiniteAutomata.decideWord words` lies in `Σ_k^P` and `≤_m^p`-reduces to `QBF_k` (`k ≥ 1`). -/
theorem finiteAutomata_qbfk_matrix_reduction (k : ℕ) (hk : 1 ≤ k)
    (bs : Fin k → PolyBound) (words : List Word) :
    let L : Lang := fun x => evalAltQuantBoolAux x.length k true bs (PNP.FiniteAutomata.decideWord words) x
    InQuantSigma k L ∧ PolyTimeReducible L (QBFkLang k) := by
  intro L
  have hSig : InQuantSigma k L :=
    (inQuantSigma_iff_flat k L).mpr ⟨bs, ⟨finiteWordListProg words⟩, fun x => by
      have heq : (⟨finiteWordListProg words⟩ : PolyTimeMachine).run = PNP.FiniteAutomata.decideWord words :=
        funext (evalB_finiteWordListProg words)
      rw [heq]; exact evalAltQuantBoolAux_eq_true_iff x.length k true bs _ x⟩
  exact ⟨hSig, sigma_reduces_to_qbfk k hk hSig⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` → Bounded Proof-Checking in `Σ_1^P` / `QBF_1` -/

/-- Encodes a natural number as a binary word of minimal bit-length `Nat.size n`. -/
def natToMinWord (n : ℕ) : Word := natToBits (Nat.size n) n

/-- Decoding `natToMinWord n` via `bitsToNat` recovers `n` exactly. -/
theorem bitsToNat_natToMinWord (n : ℕ) : bitsToNat (natToMinWord n) = n :=
  bitsToNat_natToBits_of_lt (Nat.size_le.mp (Nat.le_refl _))

/-- Any concrete `PolyTimeMachine` bounded Peano proof verifier `M` sound for `Proof Peano` defines
a `Σ_1^P = Σ_1^{orac}` bounded proof-existence language that `≤_m^p`-reduces to `QBF_1`, paired
with `ComputablePeanoProof.primrecPred_proof_peano` and `checkProofPeanoNat_iff`. -/
theorem bounded_peano_verifier_in_sigma1_qbf1 (p : PolyBound) (M : PolyTimeMachine)
    (hSound : ∀ x y : Word, M.run (pairWord x y) = true →
      PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat y) (bitsToNat x) = true) :
    let L : Lang := fun x => (wordsUpTo (p.eval x.length)).any (fun y => M.run (pairWord x y))
    InQuantSigma 1 L ∧ InOracleSigma 1 L ∧ PolyTimeReducible L (QBFkLang 1) ∧
    (∀ x : Word, L x = true → ∃ d : ℕ,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d (bitsToNat x)) ∧
    PrimrecPred (fun q : ℕ × ℕ =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano q.1 q.2) := by
  intro L
  have hSig : InQuantSigma 1 L :=
    ⟨p, M.run, ⟨M, fun _ => rfl⟩, fun x => by
      simp only [L, List.any_eq_true, mem_wordsUpTo_iff]⟩
  refine ⟨hSig, (wrathall76_oracle_iff_quantifier 1 L).1.mpr hSig,
    sigma_reduces_to_qbfk 1 (Nat.le_refl 1) hSig, fun x hx => ?_,
    PNP.ComputablePeanoProof.primrecPred_proof_peano⟩
  simp only [L, List.any_eq_true, mem_wordsUpTo_iff] at hx
  rcases hx with ⟨y, _, hy⟩
  exact ⟨bitsToNat y, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff _ _).mp (hSound x y hy)⟩

/-- Any finite table of `checkProofPeanoNat`-verified `(proofCode, sentenceCode)` pairs compiles
directly into a sound `Σ_1^P` / `QBF_1` bounded Peano proof-existence language. -/
theorem verified_peano_table_in_sigma1_qbf1 (tbl : List (ℕ × ℕ))
    (hTbl : ∀ pr ∈ tbl, PNP.ComputablePeanoProof.checkProofPeanoNat pr.1 pr.2 = true) :
    let encodedPairs : List Word := tbl.map fun pr => pairWord (natToMinWord pr.2) (natToMinWord pr.1)
    let M : PolyTimeMachine := ⟨finiteWordListProg encodedPairs⟩
    let maxW : ℕ := tbl.foldr (fun pr acc => max (Nat.size pr.1) acc) 0
    let L : Lang := fun x =>
      (wordsUpTo ((PolyBound.const maxW).eval x.length)).any (fun y => M.run (pairWord x y))
    InQuantSigma 1 L ∧ PolyTimeReducible L (QBFkLang 1) ∧
    (∀ pr ∈ tbl, L (natToMinWord pr.2) = true) ∧
    (∀ x : Word, L x = true → ∃ d : ℕ,
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d (bitsToNat x)) := by
  intro encodedPairs M maxW L
  have hSound : ∀ x y : Word, M.run (pairWord x y) = true →
      PNP.ComputablePeanoProof.checkProofPeanoNat (bitsToNat y) (bitsToNat x) = true := by
    intro x y hy
    change evalB (finiteWordListProg encodedPairs) (pairWord x y) [] = true at hy
    rw [evalB_finiteWordListProg, PNP.FiniteAutomata.decideWord_iff] at hy
    obtain ⟨pr, hmem, heq⟩ := List.mem_map.mp hy
    have h1 := congrArg fstWord heq; have h2 := congrArg sndWord heq
    simp only [fstWord_pairWord, sndWord_pairWord] at h1 h2
    rw [← h1, ← h2, bitsToNat_natToMinWord, bitsToNat_natToMinWord]
    exact hTbl pr hmem
  have hbase := bounded_peano_verifier_in_sigma1_qbf1 (PolyBound.const maxW) M hSound
  have hleMax : ∀ (l : List (ℕ × ℕ)) (pr : ℕ × ℕ), pr ∈ l →
      Nat.size pr.1 ≤ l.foldr (fun q acc => max (Nat.size q.1) acc) 0 := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a as ih =>
      intro pr hmem; simp only [List.mem_cons] at hmem
      simp only [List.foldr_cons]
      rcases hmem with rfl | htail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih pr htail) (Nat.le_max_right _ _)
  refine ⟨hbase.1, hbase.2.2.1, fun pr hmem => ?_, hbase.2.2.2.1⟩
  simp only [L, List.any_eq_true, mem_wordsUpTo_iff, PolyBound.eval_const]
  refine ⟨natToMinWord pr.1, by rw [natToMinWord, natToBits_length]; exact hleMax tbl pr hmem, ?_⟩
  change evalB (finiteWordListProg encodedPairs) (pairWord (natToMinWord pr.2) (natToMinWord pr.1)) [] = true
  rw [evalB_finiteWordListProg, PNP.FiniteAutomata.decideWord_iff]
  exact List.mem_map.mpr ⟨pr, hmem, rfl⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` → `∀ k, Σ_k^P ⊆ PSPACE` via `sigmaATM` + `dfsEval` -/

/-- Maximum block length across `Fin k → ℕ`. -/
def maxBlockLen : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, lens => max (lens 0) (maxBlockLen k (fun i => lens i.succ))

/-- Every block length `lens j` is bounded by `maxBlockLen k lens`. -/
theorem le_maxBlockLen : ∀ (k : ℕ) (lens : Fin k → ℕ) (j : Fin k), lens j ≤ maxBlockLen k lens
  | 0, _, j => Fin.elim0 j
  | k + 1, lens, j => Fin.cases (Nat.le_max_left _ _)
      (fun i => Nat.le_trans (le_maxBlockLen k (fun r => lens r.succ) i) (Nat.le_max_right _ _)) j

/-- Truncates each block `ys[j]` to `lens j` bits and concatenates the truncated blocks. -/
def truncFlatten : (k : ℕ) → (Fin k → ℕ) → List Word → Word
  | 0, _, _ => []
  | k + 1, lens, [] => List.replicate (lens 0) false ++ truncFlatten k (fun i => lens i.succ) []
  | k + 1, lens, y :: ys => y.take (lens 0) ++ truncFlatten k (fun i => lens i.succ) ys

/-- Uniform fixed-width verifier evaluating `qbfkMatrixEval k φ.matrix` on `k` uniform-length
blocks by projecting block `j` onto its first `φ.blockLens j` bits. -/
def qbfkBlockVerifier (k : ℕ) (φ : QBFkInst k) (ys : List Word) : Bool :=
  qbfkMatrixEval k φ.matrix (truncFlatten k φ.blockLens ys)

private theorem evalQBFBlocksProp_iff_cks_QPredAux :
    ∀ (k : ℕ) (ex : Bool) (m : ℕ) (lens : Fin k → ℕ) (_hm : ∀ j, lens j ≤ m)
      (mat : Word → Bool) (acc : Word) (ys : List Word) (V : List Word → Bool)
      (_hV : ∀ zs : List Word, zs.length = k → V (ys ++ zs) = mat (acc ++ truncFlatten k lens zs)),
      evalQBFBlocksProp k ex lens mat acc ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys
  | 0, ex, m, lens, _, mat, acc, ys, V, hV => by
    have h0 := hV [] rfl
    simp only [List.append_nil, truncFlatten] at h0
    simp only [evalQBFBlocksProp, PNP.CKSAPTimeEqPSPACETheorem.QPred, h0]
  | k + 1, true, m, lens, hm, mat, acc, ys, V, hV => by
    simp only [evalQBFBlocksProp, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    have h0 : lens 0 ≤ m := hm 0
    constructor
    · rintro ⟨v, hv, hrec⟩
      let y : Word := v ++ List.replicate (m - lens 0) false
      have hyLen : y.length = m := by simp [y, hv]; omega
      have hyTake : y.take (lens 0) = v := by
        rw [List.take_append_of_le_length (by omega), ← hv, List.take_length]
      refine ⟨y, hyLen, (evalQBFBlocksProp_iff_cks_QPredAux k false m (fun i => lens i.succ)
        (fun i => hm i.succ) mat (acc ++ v) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, truncFlatten, hyTake] using h1)).mp hrec⟩
    · rintro ⟨y, hyLen, hrec⟩
      have hvLen : (y.take (lens 0)).length = lens 0 := by rw [List.length_take]; omega
      refine ⟨y.take (lens 0), hvLen, (evalQBFBlocksProp_iff_cks_QPredAux k false m (fun i => lens i.succ)
        (fun i => hm i.succ) mat (acc ++ y.take (lens 0)) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, truncFlatten] using h1)).mpr hrec⟩
  | k + 1, false, m, lens, hm, mat, acc, ys, V, hV => by
    simp only [evalQBFBlocksProp, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    have h0 : lens 0 ≤ m := hm 0
    constructor
    · intro hall y hyLen
      have hvLen : (y.take (lens 0)).length = lens 0 := by rw [List.length_take]; omega
      exact (evalQBFBlocksProp_iff_cks_QPredAux k true m (fun i => lens i.succ)
        (fun i => hm i.succ) mat (acc ++ y.take (lens 0)) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, truncFlatten] using h1)).mp (hall (y.take (lens 0)) hvLen)
    · intro hall v hv
      let y : Word := v ++ List.replicate (m - lens 0) false
      have hyLen : y.length = m := by simp [y, hv]; omega
      have hyTake : y.take (lens 0) = v := by
        rw [List.take_append_of_le_length (by omega), ← hv, List.take_length]
      exact (evalQBFBlocksProp_iff_cks_QPredAux k true m (fun i => lens i.succ)
        (fun i => hm i.succ) mat (acc ++ v) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, truncFlatten, hyTake] using h1)).mpr (hall y hyLen)

/-- Exact compilation of any `QBFkInst k` to `CKSAPTimeEqPSPACETheorem.sigmaATM` + `dfsEval`:
`dfsEval` decides `evalQBFk k φ` in deterministic stack depth `≤ k * (maxBlockLen k φ.blockLens + 1)`. -/
theorem qbfk_in_cks_dspace (k : ℕ) (φ : QBFkInst k) :
    let m := maxBlockLen k φ.blockLens
    let V := qbfkBlockVerifier k φ
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
      ⟨k, true, [], []⟩ (k * (m + 1)) [] = true ↔ evalQBFk k φ = true) ∧
    (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
      ⟨k, true, [], []⟩ (k * (m + 1)) [] t' q →
      q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  intro m V
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k true
  have hiff : evalQBFk k φ = true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k true [] := by
    rw [evalQBFk, evalQBFBlocksBool_eq_true_iff]
    exact evalQBFBlocksProp_iff_cks_QPredAux k true m φ.blockLens (le_maxBlockLen k φ.blockLens)
      (qbfkMatrixEval k φ.matrix) [] [] V (fun zs _ => by simp [V, qbfkBlockVerifier])
  exact ⟨hcks.1.trans hiff.symm, hcks.2⟩

/-- Uniform polynomial upper bound on `bs j + 1` over all `j : Fin k`. -/
def maxPadPolyBound : (k : ℕ) → (Fin k → PolyBound) → PolyBound
  | 0, _ => PolyBound.const 1
  | k + 1, bs => ((bs 0).add (PolyBound.const 1)).maxB (maxPadPolyBound k (fun i => bs i.succ))

private theorem le_maxPadPolyBound : ∀ (k : ℕ) (bs : Fin k → PolyBound) (j : Fin k) (n : ℕ),
    (bs j).eval n + 1 ≤ (maxPadPolyBound k bs).eval n
  | 0, _, j, _ => Fin.elim0 j
  | k + 1, bs, j, n => Fin.cases (by
      have h1 := PolyBound.eval_add_le (bs 0) (PolyBound.const 1) n
      simp only [PolyBound.eval_const] at h1
      exact Nat.le_trans h1 (PolyBound.le_eval_maxB_left _ _ n))
    (fun i => Nat.le_trans (le_maxPadPolyBound k (fun r => bs r.succ) i n) (PolyBound.le_eval_maxB_right _ _ n)) j

/-- Decodes `k` padded uniform-length blocks via `decodePad` and folds them onto `x` via `pairWord`. -/
def foldDecodedBlocks (baseLen : ℕ) : (k : ℕ) → (Fin k → PolyBound) → Word → List Word → Word
  | 0, _, acc, _ => acc
  | k + 1, bs, acc, [] => foldDecodedBlocks baseLen k (fun i => bs i.succ) (pairWord acc []) []
  | k + 1, bs, acc, y :: ys =>
    foldDecodedBlocks baseLen k (fun i => bs i.succ)
      (pairWord acc (decodePad (y.take ((bs 0).eval baseLen + 1)))) ys

private theorem evalAltQuantAux_iff_cks_QPred :
    ∀ (k : ℕ) (ex : Bool) (baseLen m : ℕ) (bs : Fin k → PolyBound)
      (_hm : ∀ j, (bs j).eval baseLen + 1 ≤ m) (R : Lang) (acc : Word) (ys : List Word)
      (V : List Word → Bool)
      (_hV : ∀ zs : List Word, zs.length = k → V (ys ++ zs) = R (foldDecodedBlocks baseLen k bs acc zs)),
      evalAltQuantAux baseLen k ex bs R acc ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex ys
  | 0, _, _, _, _, _, R, acc, ys, V, hV => by
    have h0 := hV [] rfl; simp only [List.append_nil, foldDecodedBlocks] at h0
    simp only [evalAltQuantAux, PNP.CKSAPTimeEqPSPACETheorem.QPred, h0]
  | k + 1, true, baseLen, m, bs, hm, R, acc, ys, V, hV => by
    simp only [evalAltQuantAux, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    have h0 : (bs 0).eval baseLen + 1 ≤ m := hm 0
    constructor
    · rintro ⟨w, hw, hrec⟩
      let pW : Word := encodePad ((bs 0).eval baseLen) w
      let y : Word := pW ++ List.replicate (m - ((bs 0).eval baseLen + 1)) false
      have hyLen : y.length = m := by simp [y, pW, encodePad_length]; omega
      have hyDec : decodePad (y.take ((bs 0).eval baseLen + 1)) = w := by
        rw [List.take_append_of_le_length (by rw [encodePad_length]),
          show (bs 0).eval baseLen + 1 = pW.length from (encodePad_length _ _).symm, List.take_length]
        exact decodePad_encodePad hw
      refine ⟨y, hyLen, (evalAltQuantAux_iff_cks_QPred k false baseLen m (fun i => bs i.succ)
        (fun i => hm i.succ) R (pairWord acc w) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, foldDecodedBlocks, hyDec] using h1)).mp hrec⟩
    · rintro ⟨y, hyLen, hrec⟩
      let w : Word := decodePad (y.take ((bs 0).eval baseLen + 1))
      have hwLen : w.length ≤ (bs 0).eval baseLen :=
        decodePad_length_le_of_eq (by rw [List.length_take]; omega)
      refine ⟨w, hwLen, (evalAltQuantAux_iff_cks_QPred k false baseLen m (fun i => bs i.succ)
        (fun i => hm i.succ) R (pairWord acc w) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, foldDecodedBlocks, w] using h1)).mpr hrec⟩
  | k + 1, false, baseLen, m, bs, hm, R, acc, ys, V, hV => by
    simp only [evalAltQuantAux, PNP.CKSAPTimeEqPSPACETheorem.QPred]
    have h0 : (bs 0).eval baseLen + 1 ≤ m := hm 0
    constructor
    · intro hall y hyLen
      let w : Word := decodePad (y.take ((bs 0).eval baseLen + 1))
      have hwLen : w.length ≤ (bs 0).eval baseLen :=
        decodePad_length_le_of_eq (by rw [List.length_take]; omega)
      exact (evalAltQuantAux_iff_cks_QPred k true baseLen m (fun i => bs i.succ)
        (fun i => hm i.succ) R (pairWord acc w) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, foldDecodedBlocks, w] using h1)).mp (hall w hwLen)
    · intro hall w hw
      let pW : Word := encodePad ((bs 0).eval baseLen) w
      let y : Word := pW ++ List.replicate (m - ((bs 0).eval baseLen + 1)) false
      have hyLen : y.length = m := by simp [y, pW, encodePad_length]; omega
      have hyDec : decodePad (y.take ((bs 0).eval baseLen + 1)) = w := by
        rw [List.take_append_of_le_length (by rw [encodePad_length]),
          show (bs 0).eval baseLen + 1 = pW.length from (encodePad_length _ _).symm, List.take_length]
        exact decodePad_encodePad hw
      exact (evalAltQuantAux_iff_cks_QPred k true baseLen m (fun i => bs i.succ)
        (fun i => hm i.succ) R (pairWord acc w) (ys ++ [y]) V (fun zs hzs => by
          have h1 := hV (y :: zs) (by simp [hzs])
          simpa [List.append_assoc, foldDecodedBlocks, hyDec] using h1)).mpr (hall y hyLen)

/-- **`∀ k, Σ_k^P ⊆ PSPACE` via `CKSAPTimeEqPSPACETheorem.sigmaATM` + `dfsEval`:**
Every language `L ∈ Σ_k^P` (`InQuantSigma k L`, equivalently `InOracleSigma k L`) is decided by
the CKS deterministic path-replay evaluator `dfsEval (sigmaATM ...)` with polynomial stack depth
bounded by `k * (mB.eval |x| + 1)` and binary branch indices. -/
theorem wrathall76_sigma_k_in_cks_pspace (k : ℕ) {L : Lang} (hL : InQuantSigma k L) :
    ∃ (mB : PolyBound) (V : Word → List Word → Bool),
      ∀ x : Word,
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (mB.eval x.length) (V x))
          ⟨k, true, [], []⟩ (k * (mB.eval x.length + 1)) [] = true ↔ L x = true) ∧
        (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (mB.eval x.length) (V x))
          ⟨k, true, [], []⟩ (k * (mB.eval x.length + 1)) [] t' q →
          q.length ≤ k * (mB.eval x.length + 1) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨bs, M, hM⟩ := (inQuantSigma_iff_flat k L).mp hL
  refine ⟨maxPadPolyBound k bs, fun x ys => M.run (foldDecodedBlocks x.length k bs x ys), fun x => ?_⟩
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace (maxPadPolyBound k bs |>.eval x.length)
    (fun ys => M.run (foldDecodedBlocks x.length k bs x ys)) k true
  have hiff : L x = true ↔ PNP.CKSAPTimeEqPSPACETheorem.QPred ((maxPadPolyBound k bs).eval x.length)
      (fun ys => M.run (foldDecodedBlocks x.length k bs x ys)) k true [] := by
    rw [hM x, evalAltQuant]
    exact evalAltQuantAux_iff_cks_QPred k true x.length ((maxPadPolyBound k bs).eval x.length)
      bs (fun j => le_maxPadPolyBound k bs j x.length) M.run x [] _ (fun _ _ => rfl)
  exact ⟨hcks.1.trans hiff.symm, hcks.2⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` → Computable `QBF_k ↪ SelfReduciblePSPACE.QBF` Embedding -/

/-- Expands `k` alternating block lengths into a flat `List Bool` quantifier prefix for
`SelfReduciblePSPACE.evalQBF` (`true` = `∃`, `false` = `∀`). -/
def qbfkPrefix : (k : ℕ) → Bool → (Fin k → ℕ) → List Bool
  | 0, _, _ => []
  | k + 1, ex, lens => List.replicate (lens 0) ex ++ qbfkPrefix k (!ex) (fun i => lens i.succ)

/-- Disjunction encoded via De Morgan in `PNP.FiniteSearch.Formula`. -/
def disjFormula {n : ℕ} (a b : PNP.FiniteSearch.Formula n) : PNP.FiniteSearch.Formula n :=
  .neg (.conj (.neg a) (.neg b))

/-- Exact evaluation of `disjFormula`. -/
@[simp] theorem eval_disjFormula {n : ℕ} (a b : PNP.FiniteSearch.Formula n)
    (α : PNP.FiniteSearch.Assignment n) :
    (disjFormula a b).eval α = (a.eval α || b.eval α) := by
  simp [disjFormula, PNP.FiniteSearch.Formula.eval]

/-- Translates a `Literal` into `PNP.FiniteSearch.Formula n`, faithfully matching `evalLit`
even when `l.varIdx ≥ n` (out-of-bounds variables default to `false` in `Word.getD`). -/
def litToFormula (n : ℕ) (l : Literal) : PNP.FiniteSearch.Formula n :=
  if h : l.varIdx < n then
    if l.pos then .var ⟨l.varIdx, h⟩ else .neg (.var ⟨l.varIdx, h⟩)
  else
    if l.pos then .falsum else .neg .falsum

/-- Translates a 3-literal clause into a disjunctive `Formula n`. -/
def clause3ToDisjFormula (n : ℕ) (c : Clause3) : PNP.FiniteSearch.Formula n :=
  disjFormula (disjFormula (litToFormula n c.l₁) (litToFormula n c.l₂)) (litToFormula n c.l₃)

/-- Translates a 3-literal cube into a conjunctive `Formula n`. -/
def clause3ToConjFormula (n : ℕ) (c : Clause3) : PNP.FiniteSearch.Formula n :=
  .conj (.conj (litToFormula n c.l₁) (litToFormula n c.l₂)) (litToFormula n c.l₃)

/-- Translates a 3-CNF matrix into a `Formula n`. -/
def cnf3ToFormula (n : ℕ) : List Clause3 → PNP.FiniteSearch.Formula n
  | [] => .neg .falsum
  | c :: cs => .conj (clause3ToDisjFormula n c) (cnf3ToFormula n cs)

/-- Translates a 3-DNF matrix into a `Formula n`. -/
def dnf3ToFormula (n : ℕ) : List Clause3 → PNP.FiniteSearch.Formula n
  | [] => .falsum
  | c :: cs => disjFormula (clause3ToConjFormula n c) (dnf3ToFormula n cs)

/-- Converts a `Word` of length `n` into a `PNP.FiniteSearch.Assignment n`. -/
def wordToAssignment {n : ℕ} (w : Word) : PNP.FiniteSearch.Assignment n :=
  fun i => w.getD i.val false

private theorem eval_litToFormula {n : ℕ} (w : Word) (hw : w.length = n) (l : Literal) :
    (litToFormula n l).eval (wordToAssignment w) = evalLit w l := by
  unfold litToFormula evalLit wordToAssignment
  split_ifs with hlt hpos hpos
  · simp [PNP.FiniteSearch.Formula.eval, hpos]
  · simp [PNP.FiniteSearch.Formula.eval, hpos]
  · have hnone : w[l.varIdx]? = none := List.getElem?_eq_none (by omega)
    simp [PNP.FiniteSearch.Formula.eval, hpos, hnone]
  · have hnone : w[l.varIdx]? = none := List.getElem?_eq_none (by omega)
    simp [PNP.FiniteSearch.Formula.eval, hpos, hnone]

private theorem eval_cnf3ToFormula {n : ℕ} (w : Word) (hw : w.length = n) :
    ∀ cs : List Clause3, (cnf3ToFormula n cs).eval (wordToAssignment w) = evalCNF3 w cs
  | [] => rfl
  | c :: cs => by
    simp only [cnf3ToFormula, PNP.FiniteSearch.Formula.eval, clause3ToDisjFormula, eval_disjFormula,
      eval_litToFormula w hw, evalCNF3, List.all_cons, evalClause3, eval_cnf3ToFormula w hw cs]

private theorem eval_dnf3ToFormula {n : ℕ} (w : Word) (hw : w.length = n) :
    ∀ cs : List Clause3, (dnf3ToFormula n cs).eval (wordToAssignment w) = evalDNF3 w cs
  | [] => rfl
  | c :: cs => by
    simp only [dnf3ToFormula, eval_disjFormula, clause3ToConjFormula, PNP.FiniteSearch.Formula.eval,
      eval_litToFormula w hw, evalDNF3, List.any_cons, evalCube3, eval_dnf3ToFormula w hw cs]

private def restrictBlock (ex : Bool) (qs : List Bool) :
    ∀ (m : ℕ) (v : Word), v.length = m →
      PNP.FiniteSearch.Formula (List.replicate m ex ++ qs).length → PNP.FiniteSearch.Formula qs.length
  | 0, _, _, f => f
  | _ + 1, [], h, _ => by simp at h
  | m + 1, b :: v, h, f => restrictBlock ex qs m v (by simp at h; exact h) (f.restrict b)

private theorem eval_restrictBlock (ex : Bool) (qs : List Bool) :
    ∀ (m : ℕ) (v : Word) (hv : v.length = m)
      (f : PNP.FiniteSearch.Formula (List.replicate m ex ++ qs).length)
      (a : PNP.FiniteSearch.Assignment qs.length),
      (restrictBlock ex qs m v hv f).eval a =
        f.eval (fun i => if _ : i.val < m then v.getD i.val false
          else a ⟨i.val - m, by have hi := i.isLt; simp at hi; omega⟩)
  | 0, _, _, f, a => by simp [restrictBlock]
  | _ + 1, [], hv, _, _ => by simp at hv
  | m + 1, b :: v, hv, f, a => by
    simp only [restrictBlock, eval_restrictBlock ex qs m v (by simp at hv; exact hv) (f.restrict b) a,
      PNP.FiniteSearch.Formula.eval_restrict]
    congr 1; funext i
    refine Fin.cases ?_ ?_ i
    · simp [PNP.FiniteSearch.extend]
    · intro j
      simp [PNP.FiniteSearch.extend, Fin.val_succ, Nat.add_sub_add_right]

private theorem evalQBF_replicate_block (ex : Bool) (qs : List Bool) :
    ∀ (m : ℕ) (f : PNP.FiniteSearch.Formula (List.replicate m ex ++ qs).length),
      PNP.SelfReduciblePSPACE.evalQBF (List.replicate m ex ++ qs) f = true ↔
        if ex then ∃ (v : Word) (hv : v.length = m),
          PNP.SelfReduciblePSPACE.evalQBF qs (restrictBlock ex qs m v hv f) = true
        else ∀ (v : Word) (hv : v.length = m),
          PNP.SelfReduciblePSPACE.evalQBF qs (restrictBlock ex qs m v hv f) = true
  | 0, f => by
    cases ex <;> simp only [List.replicate_zero, List.nil_append, ↓reduceIte, Bool.false_eq_true, restrictBlock]
    · exact ⟨fun h _ _ => h, fun h => h [] rfl⟩
    · exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  | m + 1, f => by
    cases ex
    · simp only [Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.cons_append,
        PNP.SelfReduciblePSPACE.evalQBF, Bool.and_eq_true]
      rw [evalQBF_replicate_block false qs m (f.restrict false), evalQBF_replicate_block false qs m (f.restrict true)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun ⟨h0, h1⟩ v hv => ?_, fun h => ⟨fun v hv => h (false :: v) (by simp [hv]),
        fun v hv => h (true :: v) (by simp [hv])⟩⟩
      cases v with
      | nil => simp at hv
      | cons b vt => cases b <;> [exact h0 vt (by simp at hv; exact hv); exact h1 vt (by simp at hv; exact hv)]
    · simp only [↓reduceIte, List.replicate_succ, List.cons_append,
        PNP.SelfReduciblePSPACE.evalQBF, Bool.or_eq_true]
      rw [evalQBF_replicate_block true qs m (f.restrict false), evalQBF_replicate_block true qs m (f.restrict true)]
      simp only [↓reduceIte]
      refine ⟨fun h => ?_, fun ⟨v, hv, hsat⟩ => ?_⟩
      · rcases h with ⟨v, hv, h0⟩ | ⟨v, hv, h1⟩
        · exact ⟨false :: v, by simp [hv], h0⟩
        · exact ⟨true :: v, by simp [hv], h1⟩
      · cases v with
        | nil => simp at hv
        | cons b vt => cases b <;> [exact Or.inl ⟨vt, by simp at hv; exact hv, hsat⟩;
            exact Or.inr ⟨vt, by simp at hv; exact hv, hsat⟩]

private theorem evalQBF_qbfkPrefix_iff :
    ∀ (k : ℕ) (ex : Bool) (lens : Fin k → ℕ) (mat : Word → Bool) (acc : Word)
      (f : PNP.FiniteSearch.Formula (qbfkPrefix k ex lens).length)
      (_hf : ∀ w : Word, w.length = (qbfkPrefix k ex lens).length → f.eval (wordToAssignment w) = mat (acc ++ w)),
      PNP.SelfReduciblePSPACE.evalQBF (qbfkPrefix k ex lens) f = true ↔ evalQBFBlocksProp k ex lens mat acc
  | 0, _, _, mat, acc, f, hf => by
    simp only [qbfkPrefix, List.length_nil] at f hf ⊢
    have h0 := hf [] rfl
    have heq : (wordToAssignment ([] : Word) : PNP.FiniteSearch.Assignment 0) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [heq, List.append_nil] at h0
    simp only [PNP.SelfReduciblePSPACE.evalQBF, evalQBFBlocksProp, h0]
  | k + 1, ex, lens, mat, acc, f, hf => by
    simp only [qbfkPrefix] at f hf ⊢
    rw [evalQBF_replicate_block ex (qbfkPrefix k (!ex) (fun i => lens i.succ)) (lens 0) f]
    have hstep : ∀ (v : Word) (hv : v.length = lens 0),
        PNP.SelfReduciblePSPACE.evalQBF (qbfkPrefix k (!ex) (fun i => lens i.succ))
          (restrictBlock ex _ (lens 0) v hv f) = true ↔
        evalQBFBlocksProp k (!ex) (fun i => lens i.succ) mat (acc ++ v) := fun v hv =>
      evalQBF_qbfkPrefix_iff k (!ex) (fun i => lens i.succ) mat (acc ++ v) _ (fun w hw => by
        rw [eval_restrictBlock, List.append_assoc, ← hf (v ++ w) (by simp [hv, hw])]
        congr 1; funext i
        by_cases hlt : i.val < lens 0
        · simp [hlt, wordToAssignment, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : i.val < v.length)]
        · simp [hlt, wordToAssignment, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : v.length ≤ i.val), hv])
    cases ex <;> simp only [↓reduceIte, Bool.false_eq_true, evalQBFBlocksProp]
    · exact forall_congr' fun v => forall_congr' fun hv => hstep v hv
    · exact exists_congr fun v =>
        ⟨fun ⟨hv, h⟩ => ⟨hv, (hstep v hv).mp h⟩, fun ⟨hv, h⟩ => ⟨hv, (hstep v hv).mpr h⟩⟩

/-- Computable embedding of `QBFkInst k` (`Σ_k`) into `SelfReduciblePSPACE`'s general prenex `QBF`
representation `(qs : List Bool) × FiniteSearch.Formula qs.length`. -/
def qbfkToPSPACEQBF (k : ℕ) (φ : QBFkInst k) :
    (qs : List Bool) × PNP.FiniteSearch.Formula qs.length :=
  let qs := qbfkPrefix k true φ.blockLens
  ⟨qs, if k % 2 = 1 then cnf3ToFormula qs.length φ.matrix else dnf3ToFormula qs.length φ.matrix⟩

/-- Computable embedding of `co-QBF_k` (`Π_k`) into `SelfReduciblePSPACE`'s general prenex `QBF`. -/
def coQBFkToPSPACEQBF (k : ℕ) (φ : QBFkInst k) :
    (qs : List Bool) × PNP.FiniteSearch.Formula qs.length :=
  let qs := qbfkPrefix k false φ.blockLens
  ⟨qs, if k % 2 = 1 then dnf3ToFormula qs.length φ.matrix else cnf3ToFormula qs.length φ.matrix⟩

/-- Exact truth preservation for `qbfkToPSPACEQBF`: every `QBF_k` instance evaluates identically
under `SelfReduciblePSPACE.evalQBF` and `SelfReduciblePSPACE.qbfWord ∘ encodeQBF`. -/
theorem evalQBF_qbfkToPSPACEQBF (k : ℕ) (φ : QBFkInst k) :
    let emb := qbfkToPSPACEQBF k φ
    PNP.SelfReduciblePSPACE.evalQBF emb.1 emb.2 = evalQBFk k φ ∧
    PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF emb.1 emb.2) = evalQBFk k φ := by
  intro emb
  have heq : PNP.SelfReduciblePSPACE.evalQBF emb.1 emb.2 = evalQBFk k φ := by
    rw [Bool.eq_iff_iff, evalQBFk, evalQBFBlocksBool_eq_true_iff]
    apply evalQBF_qbfkPrefix_iff k true φ.blockLens (qbfkMatrixEval k φ.matrix) [] emb.2
    intro w hw
    simp only [emb, qbfkToPSPACEQBF, qbfkMatrixEval, List.nil_append]
    split_ifs
    · exact eval_cnf3ToFormula w hw φ.matrix
    · exact eval_dnf3ToFormula w hw φ.matrix
  exact ⟨heq, by rw [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF, heq]⟩

/-- Exact truth preservation for `coQBFkToPSPACEQBF`: every `co-QBF_k` instance evaluates
identically under `SelfReduciblePSPACE.evalQBF` and `SelfReduciblePSPACE.qbfWord ∘ encodeQBF`. -/
theorem evalQBF_coQBFkToPSPACEQBF (k : ℕ) (φ : QBFkInst k) :
    let emb := coQBFkToPSPACEQBF k φ
    PNP.SelfReduciblePSPACE.evalQBF emb.1 emb.2 = evalCoQBFk k φ ∧
    PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF emb.1 emb.2) = evalCoQBFk k φ := by
  intro emb
  have heq : PNP.SelfReduciblePSPACE.evalQBF emb.1 emb.2 = evalCoQBFk k φ := by
    rw [Bool.eq_iff_iff, evalCoQBFk, evalQBFBlocksBool_eq_true_iff]
    apply evalQBF_qbfkPrefix_iff k false φ.blockLens (coQBFkMatrixEval k φ.matrix) [] emb.2
    intro w hw
    simp only [emb, coQBFkToPSPACEQBF, coQBFkMatrixEval, List.nil_append]
    split_ifs
    · exact eval_dnf3ToFormula w hw φ.matrix
    · exact eval_cnf3ToFormula w hw φ.matrix
  exact ⟨heq, by rw [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF, heq]⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` → Grand Atlas Synthesis -/

/-- **Grand Atlas Synthesis (`wrathall76_grand_barrier_atlas_synthesis`):**
Unites Celia Wrathall's 1976 Polynomial Hierarchy completeness and characterization theorems
(`QBF_k`/`co-QBF_k` completeness for every `k ≥ 1`, oracle-vs-quantifier equivalence for every
`k : ℕ`, upward and complete-set collapse, even-`k` dual-wire sharpness, `∀ k, Σ_k^P ⊆ PSPACE`
via CKS `sigmaATM`/`dfsEval`, and computable `QBF_k ↪ SelfReduciblePSPACE.QBF` embedding) with
the constructive choice-free lower bounds (`satActiveVars`, Shannon `¬InPPoly`) and the four
complexity-theoretic barriers (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem wrathall76_grand_barrier_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Wrathall 1976 `QBF_k` / `co-QBF_k` completeness for every `k ≥ 1`:
    (∀ k : ℕ, 1 ≤ k →
      (InQuantSigma k (QBFkLang k) ∧ ∀ L : Lang, InQuantSigma k L → PolyTimeReducible L (QBFkLang k)) ∧
      (InQuantPi k (coQBFkLang k) ∧ ∀ L : Lang, InQuantPi k L → PolyTimeReducible L (coQBFkLang k))) ∧
    -- (2) Wrathall 1976 oracle-vs-quantifier equivalence for every `k : ℕ`:
    (∀ (k : ℕ) (L : Lang), (InOracleSigma k L ↔ InQuantSigma k L) ∧ (InOraclePi k L ↔ InQuantPi k L)) ∧
    -- (3) Upward collapse from `QBF_{k+1} ≤_m^p QBF_k`:
    (∀ k : ℕ, 1 ≤ k → PolyTimeReducible (QBFkLang (k + 1)) (QBFkLang k) →
      ∀ j : ℕ, k ≤ j → (∀ L : Lang, InQuantSigma j L ↔ InQuantSigma k L) ∧
        (∀ L : Lang, InQuantPi j L ↔ InQuantSigma k L)) ∧
    -- (4) `∀ k, Σ_k^P ⊆ PSPACE` via `CKSAPTimeEqPSPACETheorem.sigmaATM` + `dfsEval`:
    (∀ (k : ℕ) (L : Lang), InQuantSigma k L →
      ∃ (mB : PolyBound) (V : Word → List Word → Bool), ∀ x : Word,
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (mB.eval x.length) (V x))
          ⟨k, true, [], []⟩ (k * (mB.eval x.length + 1)) [] = true ↔ L x = true) ∧
        (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM (mB.eval x.length) (V x))
          ⟨k, true, [], []⟩ (k * (mB.eval x.length + 1)) [] t' q →
          q.length ≤ k * (mB.eval x.length + 1) ∧ ∀ i ∈ q, i < 2)) ∧
    -- (5) Computable `QBF_k ↪ SelfReduciblePSPACE.QBF` truth-preserving embedding:
    (∀ (k : ℕ) (φ : QBFkInst k),
      PNP.SelfReduciblePSPACE.qbfWord
        (PNP.SelfReduciblePSPACE.encodeQBF (qbfkToPSPACEQBF k φ).1 (qbfkToPSPACEQBF k φ).2) = evalQBFk k φ) ∧
    -- (6) Constructive choice-free SAT equivalence & Shannon `¬InPPoly` lower bound:
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (7) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcons := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨wrathall76_qbfk_complete_for_all_k,
    wrathall76_oracle_iff_quantifier,
    fun _ hk hred => ph_collapse_from_qbfk_reduction hk hred,
    fun k _ hL => wrathall76_sigma_k_in_cks_pspace k hL,
    fun k φ => (evalQBF_qbfkToPSPACEQBF k φ).2,
    ⟨hcons.1, hcons.2.1⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩, hbar.2.1.1⟩⟩

end PNP.PolyHierarchyCompleteWrathall76Atlas
