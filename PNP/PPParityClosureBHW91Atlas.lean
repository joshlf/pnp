/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BHW91ClosureLatticeAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import Mathlib.Tactic.Linarith

/-!
# Atlas of Bridges from BHW (1991) `PP` Parity Closure & `Θ₂^P ⊆ PP` to Public `PNP` Modules

Reference:
  Richard Beigel, Lane A. Hemachandra, and Gerd Wechsung,
  *"Probabilistic polynomial time is closed under parity reductions"*,
  *Information Processing Letters* **37**(2):91–94 (January 1991),
  `doi:10.1016/0020-0190(91)90140-d`.

This module connects `PNP.BHW91ClosureLatticeAndSharpnessTheorem` to five live public `PNP`
modules with concrete, non-vacuous constructions:
1. `PNP.FiniteAutomata`: explicit 2-state parity DFA recognizing odd-Hamming-weight query answer
   vectors (matching `ParityReduces` directly), plus `InP ⊆ Θ₂^P ⊆ PP` embedding of compiled
   finite-word DFAs (`PNP.FiniteAutomata.decideWord`).
2. `PNP.ComputablePeanoProof`: bounded Peano proof-existence parity-product evaluation paired with
   `checkProofPeanoNat_iff` and `checkProofPeanoNat_thirteen_iff` (`badCode`).
3. `PNP.CKSAPTimeEqPSPACETheorem`: explicit 2-block `Σ₂` alternating-machine compilation of every
   `Θ₂^P` (`InPParNP`) language into `CKSAPTimeEqPSPACETheorem.sigmaATM` and `sigma_in_dspace`,
   placing `Θ₂^P ⊆ Σ₂^P ∩ PP ⊆ PSPACE` with polynomial DFS stack bounds.
4. `PNP.SelfReduciblePSPACE`: downward self-reducibility of `TQBF` (`passesQBFLocalTests_iff_correct`)
   paired with zero-free parity-product evaluation over QBF batches and
   `no_uniform_qbf_collapsing_solver`.
5. `PNP.GrandBarrierSynthesis`: grand synthesis uniting BHW (1991) `PP` parity closure,
   `Θ₂^P = P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP`, `BH_k ⊆ PP`, full relativization, sharpness,
   and `Θ₂^P ⊆ Σ₂^P ∩ PP` with the choice-free constructive separations and
   `four_barrier_and_escape_route_synthesis`.

## Scope and Relativization Boundary Note
All complexity classes in the BHW (1991) stack are grounded over the concrete step-counted
`ClockedProg` / `PolyClocked` transducer model (with explicit `isPure` syntactic oracle-freedom
for unrelativized classes and arbitrary `O : Val → Bool` for relativized classes). As proved in
`bhw91_relativized_closure_and_theta2`, the entire BHW (1991) proof relativizes, yielding
`P^{NP^O[O(log n)]} = P_{||}^{NP^O} ⊆ PP^O` for every oracle `O`. By contrast, Beigel (1994)
constructed an oracle `A` relative to which `P^{NP^A} ⊄ PP^A` when `ω(log n)` adaptive queries
are allowed, marking the exact relativized boundary of the BHW (1991) theorem.
-/

namespace PNP.PPParityClosureBHW91Atlas

open PNP.BHW91GapPAndParityClosureCore
open PNP.BHW91ParityReductionAndTheta2Core
open PNP.BHW91ClosureLatticeAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.FiniteAutomata` — Parity DFA and Regular Languages Inside `P ⊆ Θ₂^P ⊆ PP` -/

/-- Explicit 2-state deterministic finite automaton over `Bool` recognizing binary answer vectors
of odd Hamming weight. -/
def parityDFA : DFA Bool Bool where
  step s b := xor s b
  start := false
  accept := {true}

/-- Exact state transition formula for `parityDFA.evalFrom`. -/
theorem parityDFA_evalFrom (s : Bool) (bs : List Bool) :
    parityDFA.evalFrom s bs = xor s (decide (bs.count true % 2 = 1)) := by
  induction bs generalizing s with
  | nil => simp [DFA.evalFrom, parityDFA]
  | cons b t ih =>
    simp only [DFA.evalFrom, List.foldl_cons, List.count_cons, beq_iff_eq]
    have hstep := ih (xor s b)
    simp only [DFA.evalFrom] at hstep
    change List.foldl parityDFA.step (xor s b) t = _
    rw [hstep]
    rcases Nat.mod_two_eq_zero_or_one (t.count true) with hev | hodd
    · cases s <;> cases b <;> simp [hev, Nat.add_mod]
    · cases s <;> cases b <;> simp [hodd, Nat.add_mod]

/-- `parityDFA` accepts an answer vector `bs` iff its Hamming weight is odd. -/
theorem parityDFA_accepts_iff (bs : List Bool) :
    bs ∈ parityDFA.accepts ↔ Odd (bs.count true) := by
  change parityDFA.evalFrom false bs ∈ ({true} : Set Bool) ↔ _
  rw [parityDFA_evalFrom, Nat.odd_iff]
  simp

/-- For every polynomial-time parity reduction `L ≤_{⊕}^p A` witnessed by `Q`, `L x = true` iff
`parityDFA` accepts the answer vector `(valToList (Q.eval x)).map A`. -/
theorem parityDFA_matches_parityReduces {po : Bool} {O : Val → Bool} {L A : Val → Bool}
    {Q : PolyClocked po O}
    (hQ : ∀ x : Val, L x = true ↔ Odd ((valToList (Q.eval x)).countP A)) (x : Val) :
    L x = true ↔ ((valToList (Q.eval x)).map A ∈ parityDFA.accepts) := by
  rw [hQ x, parityDFA_accepts_iff]
  have hcnt : ∀ (qs : List Val), (qs.map A).count true = qs.countP A := by
    intro qs; induction qs with
    | nil => simp
    | cons q rest ih =>
      simp only [List.map_cons, List.count_cons, List.countP_cons, beq_iff_eq]
      cases A q <;> simp [ih]
  rw [hcnt]

/-- `PurePoly` normalizer mapping `x ↦ wordToVal (valToWord x)`. -/
def normalizeWordProg : PurePoly :=
  mapListProg (PolyClocked.cond PolyClocked.id
    (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false)))

/-- Exact evaluation law for `normalizeWordProg`. -/
theorem normalizeWordProg_eval (x : Val) :
    normalizeWordProg.eval x = wordToVal (valToWord x) := by
  unfold normalizeWordProg
  rw [mapListProg_eval]
  simp only [wordToVal, valToWord, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.id_eval,
    PolyClocked.const_eval]
  cases e.toBool <;> rfl

/-- `PurePoly` membership checker for any fixed finite list of Boolean words `words`:
decides `fun x => PNP.FiniteAutomata.decideWord words (valToWord x)`. -/
def finiteWordListProg (words : List (List Bool)) : PurePoly :=
  match words with
  | [] => PolyClocked.const (.bit false)
  | w :: rest =>
    PolyClocked.orB
      (PolyClocked.eqVal normalizeWordProg (PolyClocked.const (wordToVal w)))
      (finiteWordListProg rest)

/-- Exact evaluation lemma for `finiteWordListProg` against `PNP.FiniteAutomata.decideWord`. -/
theorem finiteWordListProg_evalBool (words : List (List Bool)) (x : Val) :
    (finiteWordListProg words).evalBool x = PNP.FiniteAutomata.decideWord words (valToWord x) := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  induction words with
  | nil =>
    simp [finiteWordListProg, PolyClocked.evalBool]
  | cons w rest ih =>
    simp only [finiteWordListProg, PolyClocked.evalBool, PolyClocked.orB_eval,
      PolyClocked.eqVal_eval, normalizeWordProg_eval, PolyClocked.const_eval, Val.toBool_bit,
      Bool.or_eq_true, List.mem_cons]
    have hEq : decide (wordToVal (valToWord x) = wordToVal w) = true ↔ valToWord x = w :=
      ⟨fun h => by simpa [valToWord_wordToVal] using congrArg valToWord (of_decide_eq_true h),
       fun h => decide_eq_true (congrArg wordToVal h)⟩
    constructor
    · rintro (h1 | h2)
      · exact Or.inl (hEq.mp h1)
      · exact Or.inr (ih.mp h2)
    · rintro (h1 | h2)
      · exact Or.inl (hEq.mpr h1)
      · exact Or.inr (ih.mpr h2)

/-- **Bridge 1 Theorem (`compiled_dfa_inP_theta2_and_pp`):**
Every finite-word language compiled by `PNP.FiniteAutomata.compile words` lies in `InP` and hence
unconditionally in `InNP`, `InPParNP`, `InPLogNP`, and `InPP`, while `parityDFA` recognizes
odd-Hamming-weight parity-reduction answer vectors. -/
theorem compiled_dfa_inP_theta2_and_pp (words : List (List Bool)) :
    let L : Val → Bool := fun x => PNP.FiniteAutomata.decideWord words (valToWord x)
    InP L ∧ InNP L ∧ InPParNP L ∧ InPLogNP L ∧ InPP L := by
  intro L
  have hP : InP L := ⟨finiteWordListProg words, fun x => finiteWordListProg_evalBool words x⟩
  have hNP : InNP L := inP_subset_inNP hP
  have hPar : InPParNP L := inNPRel_subset_inPParNPRel hNP
  have hLog : InPLogNP L := (inPParNP_iff_inPLogNP L).mp hPar
  have hPP : InPP L := inPParNPRel_subset_inPPRel hPar
  exact ⟨hP, hNP, hPar, hLog, hPP⟩

/-- Concrete kernel-checked witness pairing `PNP.FiniteAutomata.decideWord` with `parityDFA`. -/
theorem witness_finiteAutomata_parityDFA :
    PNP.FiniteAutomata.decideWord [[true], [true, false, true]] [true] = true ∧
    parityDFA.eval [true, false, true, true] = true ∧
    parityDFA.eval [true, false, true] = false := by
  decide

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Bounded PA Proof-Existence Parity Products -/

/-- Computable bounded Peano proof existence test: `true` iff there is a Peano proof code `d ≤ B`
of sentence code `φ`, using `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoHasProofLe (B φ : ℕ) : Bool :=
  (List.range (B + 1)).any (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ)

/-- Exact semantic equivalence between `peanoHasProofLe B φ = true` and existence of a Peano proof
with code `≤ B`. -/
theorem peanoHasProofLe_iff (B φ : ℕ) :
    peanoHasProofLe B φ = true ↔ ∃ d : ℕ, d ≤ B ∧ Proof Peano d φ := by
  unfold peanoHasProofLe
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, hd, hchk⟩
    rw [List.mem_range] at hd
    exact ⟨d, by omega, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp hchk⟩
  · rintro ⟨d, hd, hpf⟩
    exact ⟨d, List.mem_range.mpr (by omega),
      (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hpf⟩

/-- Specialization to falsum code `13` (`PNP.FiniteObstruction.badCode`):
`peanoHasProofLe B 13 = true ↔ ∃ d ≤ B, PNP.FiniteObstruction.badCode d`. -/
theorem peanoHasProofLe_falsum_iff (B : ℕ) :
    peanoHasProofLe B 13 = true ↔ ∃ d : ℕ, d ≤ B ∧ PNP.FiniteObstruction.badCode d := by
  unfold peanoHasProofLe
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, hd, hchk⟩
    rw [List.mem_range] at hd
    exact ⟨d, by omega, (PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff d).mp hchk⟩
  · rintro ⟨d, hd, hbad⟩
    exact ⟨d, List.mem_range.mpr (by omega),
      (PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff d).mpr hbad⟩

/-- Zero-free inverted sign gap for bounded Peano provability: `-1` if `φ` has a Peano proof
with code `≤ B`, and `+1` otherwise. -/
def peanoProofGap (B φ : ℕ) : ℤ :=
  if peanoHasProofLe B φ then -1 else 1

/-- **Bridge 2 Theorem (`peano_proof_parity_product_exact`):**
For any batch of Peano sentences `φs` and proof-code bound `B`:
1. The BHW negated zero-free gap product `-(φs.map (peanoProofGap B)).prod` is strictly positive
   iff an odd number of sentences in `φs` have Peano proof codes `≤ B` (matching `parityDFA`).
2. `peanoHasProofLe B 13 = true` holds iff `∃ d ≤ B, PNP.FiniteObstruction.badCode d`. -/
theorem peano_proof_parity_product_exact (B : ℕ) (φs : List ℕ) :
    (-(φs.map (peanoProofGap B)).prod > 0 ↔
      Odd (φs.countP (peanoHasProofLe B))) ∧
    ((φs.map (peanoHasProofLe B) ∈ parityDFA.accepts) ↔
      Odd (φs.countP (peanoHasProofLe B))) ∧
    (peanoHasProofLe B 13 = true ↔ ∃ d : ℕ, d ≤ B ∧ PNP.FiniteObstruction.badCode d) := by
  have hne : ∀ z ∈ φs.map (peanoProofGap B), z ≠ 0 := by
    intro z hz
    obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hz
    unfold peanoProofGap
    cases peanoHasProofLe B φ <;> decide
  have hcntNeg : ∀ l : List ℕ, (l.map (peanoProofGap B)).countP (fun z => decide (z < 0)) =
      l.countP (peanoHasProofLe B) := by
    intro l; induction l with
    | nil => rfl
    | cons φ rest ih =>
      simp only [List.map_cons, List.countP_cons, peanoProofGap]
      cases peanoHasProofLe B φ <;> simp [ih]
  have hcntTrue : ∀ l : List ℕ, (l.map (peanoHasProofLe B)).count true =
      l.countP (peanoHasProofLe B) := by
    intro l; induction l with
    | nil => rfl
    | cons φ rest ih =>
      simp only [List.map_cons, List.count_cons, List.countP_cons, beq_iff_eq]
      cases peanoHasProofLe B φ <;> simp [ih]
  refine ⟨?_, ?_, peanoHasProofLe_falsum_iff B⟩
  · change 0 < -(φs.map (peanoProofGap B)).prod ↔ _
    rw [neg_prod_pos_iff_odd_neg (φs.map (peanoProofGap B)) hne, hcntNeg φs]
  · rw [parityDFA_accepts_iff, hcntTrue φs]

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — `Θ₂^P ⊆ Σ₂^P ∩ PP ⊆ PSPACE`

Given any `L ∈ Θ₂^P` (`InPParNP L`) witnessed by `M : ParallelQueryMachine true (fun _ => false)`
and `A ∈ InNP` with `NPVerifier true (fun _ => false) V`, and any input `x : Val`, we compile
`M.eval A x` into a concrete 2-block `Σ₂` quantified predicate
`CKSAPTimeEqPSPACETheorem.QPred blockLen ver2 2 true []`:
- Block 1 (`∃ y₁` of length `blockLen`): encodes `(wordToVal a, listToVal wList)` verifying that
  `a.length = m`, `M.post(x, wordToVal a) = true`, and every `true` query `qs[i]` has a valid
  length-`V.witLen qs[i]` `V`-witness in `wList[i]`.
- Block 2 (`∀ y₂` of length `blockLen`): checks that no `(natToVal i, wordToVal w)` with
  `a[i] = false` is a valid length-`V.witLen qs[i]` `V`-witness for `qs[i]`.

Applying `CKSAPTimeEqPSPACETheorem.sigma_in_dspace` alongside BHW (1991) `inPParNPRel_subset_inPPRel`
places every `Θ₂^P` language simultaneously inside `PP` and inside `Σ₂^P ⊆ APTIME ⊆ PSPACE`.
-/

/-- Prefix-free decoder from a padded bit-block `y` using `decodeValAux y.length y`. -/
def decodeValBlock (y : List Bool) : Option (Val × List Bool) :=
  decodeValAux y.length y

/-- Helper: `decodeValBlock` inverts `encodeVal` with any right-padding `pad`. -/
theorem decodeValBlock_encodeVal_pad (v : Val) (pad : List Bool) :
    decodeValBlock (encodeVal v ++ pad) = some (v, pad) := by
  unfold decodeValBlock
  apply decodeValAux_encodeVal
  have h1 : v.size ≤ (encodeVal v).length := size_le_encodeVal_length v
  simp only [List.length_append]
  omega

/-- Pad a bit list `bs` on the right with `false` to exact length `L` (when `bs.length ≤ L`). -/
def padBits (L : ℕ) (bs : List Bool) : List Bool :=
  bs ++ List.replicate (L - bs.length) false

/-- Exact length of `padBits L bs` when `bs.length ≤ L`. -/
theorem padBits_length {L : ℕ} {bs : List Bool} (hle : bs.length ≤ L) :
    (padBits L bs).length = L := by
  simp [padBits]; omega

/-- 2-block `Σ₂` verifier for a pure `ParallelQueryMachine` `M` with pure `NPVerifier` `V` on
input `x`. -/
noncomputable def parallelSigma2Verifier (M : ParallelQueryMachine true (fun _ => false))
    (V : NPVerifier true (fun _ => false)) (x : Val) (ys : List (List Bool)) : Bool :=
  match ys with
  | [y₁, y₂] =>
    match decodeValBlock y₁ with
    | some (.pair aVal wListVal, _) =>
      let qs := valToList (M.queries.eval x)
      let a := valToWord aVal
      let ws := valToList wListVal
      let block1Ok :=
        decide (a.length = qs.length) &&
        M.post.evalBool (.pair x (wordToVal a)) &&
        ((List.range qs.length).all fun i =>
          if a.getD i false then
            let q := qs.getD i .nil
            let w := valToWord (ws.getD i .nil)
            decide (w.length = V.witLen q) &&
            V.ver.evalBool (.pair q (wordToVal w))
          else true)
      let block2Ok :=
        match decodeValBlock y₂ with
        | some (.pair idxVal wVal, _) =>
          let i := valToNat idxVal
          if decide (i < qs.length) && !(a.getD i false) then
            let q := qs.getD i .nil
            let w := valToWord wVal
            !(decide (w.length = V.witLen q) &&
              V.ver.evalBool (.pair q (wordToVal w)))
          else true
        | _ => true
      block1Ok && block2Ok
    | _ => false
  | _ => false

/-- Polynomial block bit-length sufficient to encode both Block 1 `(aVal, wListVal)` and Block 2
`(idxVal, wVal)` for `M` and `V` on input `x`. -/
noncomputable def parallelSigma2BlockLen (M : ParallelQueryMachine true (fun _ => false))
    (V : NPVerifier true (fun _ => false)) (x : Val) : ℕ :=
  let Q := M.queries.eval x
  let m := (valToList Q).length
  let W := 2 * (V.cr * (Q.size + 1) ^ V.dr) + 1
  3 * (2 * m + 1 + m * (W + 1) + 2 + 2 * Q.size + W + 4)

/-- `parallelSigma2BlockLen` is bounded by an explicit polynomial in `x.size + 1`. -/
theorem parallelSigma2BlockLen_poly_bound (M : ParallelQueryMachine true (fun _ => false))
    (V : NPVerifier true (fun _ => false)) :
    ∃ c d : ℕ, ∀ x : Val, parallelSigma2BlockLen M V x ≤ c * (x.size + 1) ^ d := by
  obtain ⟨cQ, dQ, hQsz⟩ := M.queries.eval_size_le
  let cW := 2 * V.cr * (cQ + 1) ^ V.dr + 1
  let dW := dQ * V.dr
  let cB := 3 * (2 * cQ + cQ * (cW + 1) + 2 * cQ + cW + 10)
  refine ⟨cB, dQ + dW, fun x => ?_⟩
  let N := x.size + 1
  have hN : 1 ≤ N := by omega
  have hQ : (M.queries.eval x).size ≤ cQ * N ^ dQ := hQsz x
  have hm : (valToList (M.queries.eval x)).length ≤ cQ * N ^ dQ :=
    le_trans (Nat.le_of_lt (valToList_length_lt_size (M.queries.eval x))) hQ
  have hQpow : ((M.queries.eval x).size + 1) ^ V.dr ≤ (cQ + 1) ^ V.dr * N ^ dW := by
    calc ((M.queries.eval x).size + 1) ^ V.dr
        ≤ (cQ * N ^ dQ + 1) ^ V.dr := Nat.pow_le_pow_left (by omega) V.dr
      _ ≤ (cQ + 1) ^ V.dr * N ^ (dQ * V.dr) := poly_comp_pow_le hN
      _ = (cQ + 1) ^ V.dr * N ^ dW := rfl
  have h1dW : 1 ≤ N ^ dW := Nat.one_le_pow dW N hN
  have h1dQW : 1 ≤ N ^ (dQ + dW) := Nat.one_le_pow (dQ + dW) N hN
  have hdQ_le : N ^ dQ ≤ N ^ (dQ + dW) := pow_le_pow_of_le hN (by omega)
  have hdW_le : N ^ dW ≤ N ^ (dQ + dW) := pow_le_pow_of_le hN (by omega)
  have hW : 2 * (V.cr * ((M.queries.eval x).size + 1) ^ V.dr) + 1 ≤ cW * N ^ dW := by
    have h1 := Nat.mul_le_mul_left (2 * V.cr) hQpow
    have hexp : cW * N ^ dW = 2 * V.cr * (cQ + 1) ^ V.dr * N ^ dW + N ^ dW := by
      dsimp only [cW]; ring
    have h2 : 2 * (V.cr * ((M.queries.eval x).size + 1) ^ V.dr) =
        2 * V.cr * ((M.queries.eval x).size + 1) ^ V.dr := by ring
    have h3 : 2 * V.cr * ((cQ + 1) ^ V.dr * N ^ dW) =
        2 * V.cr * (cQ + 1) ^ V.dr * N ^ dW := by ring
    omega
  have hW1 : 2 * (V.cr * ((M.queries.eval x).size + 1) ^ V.dr) + 1 + 1 ≤ (cW + 1) * N ^ dW := by
    have hexp : (cW + 1) * N ^ dW = cW * N ^ dW + N ^ dW := by ring
    omega
  have hprod : (valToList (M.queries.eval x)).length *
      (2 * (V.cr * ((M.queries.eval x).size + 1) ^ V.dr) + 1 + 1) ≤
      cQ * (cW + 1) * N ^ (dQ + dW) := by
    calc _ ≤ (cQ * N ^ dQ) * ((cW + 1) * N ^ dW) := Nat.mul_le_mul hm hW1
      _ = cQ * (cW + 1) * N ^ (dQ + dW) := by rw [pow_add]; ring
  have h2m : 2 * (valToList (M.queries.eval x)).length ≤ 2 * cQ * N ^ (dQ + dW) := by
    have h1 := Nat.mul_le_mul_left 2 hm
    have h2 := Nat.mul_le_mul_left (2 * cQ) hdQ_le
    linarith
  have h2Q : 2 * (M.queries.eval x).size ≤ 2 * cQ * N ^ (dQ + dW) := by
    have h1 := Nat.mul_le_mul_left 2 hQ
    have h2 := Nat.mul_le_mul_left (2 * cQ) hdQ_le
    linarith
  have hW_big : 2 * (V.cr * ((M.queries.eval x).size + 1) ^ V.dr) + 1 ≤ cW * N ^ (dQ + dW) :=
    le_trans hW (Nat.mul_le_mul_left cW hdW_le)
  have hexp : cB * N ^ (dQ + dW) =
      3 * (2 * cQ * N ^ (dQ + dW) + cQ * (cW + 1) * N ^ (dQ + dW) +
        2 * cQ * N ^ (dQ + dW) + cW * N ^ (dQ + dW) + 10 * N ^ (dQ + dW)) := by
    dsimp only [cB]; ring
  dsimp only [parallelSigma2BlockLen]
  dsimp only [N] at h1dQW hprod h2m h2Q hW_big hexp
  omega

/-- Exact equivalence between `M.eval A x = true` and the 2-block `Σ₂` quantified predicate
`CKSAPTimeEqPSPACETheorem.QPred (parallelSigma2BlockLen M V x) (parallelSigma2Verifier M V x) 2 true []`. -/
theorem parallel_eval_iff_sigma2_qpred (M : ParallelQueryMachine true (fun _ => false))
    {A : Val → Bool} {V : NPVerifier true (fun _ => false)}
    (hV : ∀ z : Val, A z = true ↔
      ∃ w : Word, w.length = V.witLen z ∧ V.ver.evalBool (.pair z (wordToVal w)) = true)
    (x : Val) :
    M.eval A x = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (parallelSigma2BlockLen M V x)
        (parallelSigma2Verifier M V x) 2 true [] := by
  let L := parallelSigma2BlockLen M V x
  let Q := M.queries.eval x
  let qs := valToList Q
  let W := 2 * (V.cr * (Q.size + 1) ^ V.dr) + 1
  have hqSz : ∀ i : ℕ, i < qs.length → (qs.getD i .nil).size ≤ Q.size := by
    intro i hi
    have hmem : qs.getD i .nil ∈ valToList Q := by
      simp only [qs, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    exact Nat.le_of_lt (mem_valToList_size_lt hmem)
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.singleton_append]
  constructor
  · intro hEval
    let a : Word := qs.map A
    have hexWit : ∀ i : ℕ, ∃ wv : Val,
        wv.size ≤ W ∧
        (i < qs.length → a.getD i false = true →
          let w := valToWord wv
          w.length = V.witLen (qs.getD i .nil) ∧
          V.ver.evalBool (.pair (qs.getD i .nil) (wordToVal w)) = true) := by
      intro i
      by_cases hcond : i < qs.length ∧ a.getD i false = true
      · have hAi : A (qs.getD i .nil) = true := by
          have hlt := hcond.1
          have h1 := hcond.2
          simp only [a, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
            Option.map_some, Option.getD_some] at h1
          simpa [List.getD, List.getElem?_eq_getElem hlt] using h1
        obtain ⟨w, hwLen, hwAcc⟩ := (hV (qs.getD i .nil)).mp hAi
        have hq := hqSz i hcond.1
        have hwSz : (wordToVal w).size ≤ W := by
          rw [wordToVal_size, hwLen]
          have h1 := Nat.mul_le_mul_left V.cr (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) V.dr)
          dsimp only [W, NPVerifier.witLen]
          omega
        refine ⟨wordToVal w, hwSz, fun _ _ => ?_⟩
        simpa [valToWord_wordToVal] using And.intro hwLen hwAcc
      · exact ⟨.nil, by simp [Val.size, W], fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
    choose witOf hwitSz hwitSpec using hexWit
    let wList : List Val := (List.range qs.length).map witOf
    let v1 : Val := .pair (wordToVal a) (listToVal wList)
    have hv1EncLen : (encodeVal v1).length ≤ L := by
      have h1 := encodeVal_length_le v1
      have hwListSz : (listToVal wList).size ≤ qs.length * (W + 1) + 1 := by
        have hall : ∀ u ∈ wList, u.size ≤ W := by
          intro u hu
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          exact hwitSz i
        have hls := listToVal_size_le_of_all hall
        simpa [wList] using hls
      have haSz : (wordToVal a).size = 2 * qs.length + 1 := by
        rw [wordToVal_size]; simp [a]
      have hv1Sz : v1.size = (wordToVal a).size + (listToVal wList).size + 1 := rfl
      rw [hv1Sz, haSz] at h1
      dsimp only [L, parallelSigma2BlockLen, Q, qs, W] at h1 hwListSz ⊢
      omega
    let y₁ := padBits L (encodeVal v1)
    refine ⟨y₁, padBits_length hv1EncLen, fun y₂ _ => ?_⟩
    have hdec1 : decodeValBlock y₁ = some (v1, List.replicate (L - (encodeVal v1).length) false) :=
      decodeValBlock_encodeVal_pad v1 _
    simp only [parallelSigma2Verifier, hdec1, v1, valToWord_wordToVal, valToList_listToVal,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by simp [a, qs, Q], hEval⟩, fun i hi => ?_⟩, ?_⟩
    · have hiq : i < qs.length := List.mem_range.mp hi
      cases hai : a.getD i false with
      | true =>
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        have hget : wList.getD i .nil = witOf i := by simp [wList, List.getD, hiq]
        rw [hget]
        exact hwitSpec i hiq hai
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
    · cases hdec2 : decodeValBlock y₂ with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨v2, rem2⟩
        cases v2 with
        | nil => rfl
        | bit b => rfl
        | pair idxVal wVal =>
          dsimp only
          by_cases hcond : valToNat idxVal < qs.length ∧ a.getD (valToNat idxVal) false = false
          · have hlt : valToNat idxVal < qs.length := hcond.1
            have haf : a.getD (valToNat idxVal) false = false := hcond.2
            have hAfalse : A (qs.getD (valToNat idxVal) .nil) = false := by
              simp only [a, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
                Option.map_some, Option.getD_some] at haf
              simpa [List.getD, List.getElem?_eq_getElem hlt] using haf
            have _hP : valToNat idxVal < (valToList (M.queries.eval x)).length ∧
                (!a.getD (valToNat idxVal) false) = true :=
              ⟨hlt, by rw [haf]; rfl⟩
            split_ifs
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases hlen : (valToWord wVal).length =
                V.witLen ((valToList (M.queries.eval x)).getD (valToNat idxVal) .nil)
            · right
              cases hacc : V.ver.evalBool
                  (.pair ((valToList (M.queries.eval x)).getD (valToNat idxVal) .nil)
                    (wordToVal (valToWord wVal))) with
              | false => rfl
              | true =>
                exfalso
                have hAtrue : A (qs.getD (valToNat idxVal) .nil) = true :=
                  (hV _).mpr ⟨valToWord wVal, hlen, hacc⟩
                rw [hAtrue] at hAfalse; exact Bool.noConfusion hAfalse
            · left; exact hlen
          · split_ifs with hif
            · exfalso
              have hfa : a.getD (valToNat idxVal) false = false := by
                cases ha : a.getD (valToNat idxVal) false
                · rfl
                · rw [ha] at hif; exact Bool.noConfusion hif.2
              exact hcond ⟨hif.1, hfa⟩
            · rfl
  · rintro ⟨y₁, _, hall⟩
    have h0 := hall (List.replicate L false) (by simp [L])
    simp only [parallelSigma2Verifier] at h0
    cases hdec : decodeValBlock y₁ with
    | none => simp [hdec] at h0
    | some p1 =>
      rcases p1 with ⟨v1, rem1⟩
      cases v1 with
      | nil => simp [hdec] at h0
      | bit b => simp [hdec] at h0
      | pair aVal wListVal =>
        simp only [hdec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0
        rcases h0 with ⟨⟨⟨haLen, hPost⟩, hPosWit⟩, _⟩
        let a := valToWord aVal
        have haEq : a = qs.map A := by
          apply List.ext_getElem (by simpa [a, qs, Q] using haLen)
          intro i hi1 hi2
          have hiq : i < qs.length := by simpa [qs] using hi2
          rw [List.getElem_map]
          have hqGet : qs[i]'hiq = qs.getD i .nil := by
            simp [List.getD, List.getElem?_eq_getElem hiq]
          rw [hqGet]
          cases hai : a[i] with
          | true =>
            have hgetD : a.getD i false = true := by simp [List.getD, hi1, hai]
            have hwi := hPosWit i (List.mem_range.mpr hiq)
            simp only [a, hgetD, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hwi
            exact ((hV _).mpr ⟨valToWord ((valToList wListVal).getD i .nil), hwi.1, hwi.2⟩).symm
          | false =>
            symm
            cases hAtrue : A (qs.getD i .nil) with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨w, hwLen, hwAcc⟩ := (hV _).mp hAtrue
              let enc2 := encodeVal (.pair (natToVal i) (wordToVal w))
              have henc2Len : enc2.length ≤ L := by
                have h1 := encodeVal_length_le (.pair (natToVal i) (wordToVal w))
                have hiQ : i ≤ Q.size :=
                  le_trans (Nat.le_of_lt hiq) (Nat.le_of_lt (valToList_length_lt_size Q))
                have hq := hqSz i hiq
                have hwQ : (wordToVal w).size ≤ W := by
                  rw [wordToVal_size, hwLen]
                  have := Nat.mul_le_mul_left V.cr
                    (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) V.dr)
                  dsimp only [W, NPVerifier.witLen]
                  omega
                change enc2.length ≤ 3 * ((natToVal i).size + (wordToVal w).size + 1) at h1
                rw [natToVal_size] at h1
                dsimp only [L, parallelSigma2BlockLen, Q, qs, W] at h1 hiQ hwQ ⊢
                omega
              let y₂ := padBits L enc2
              have h2 := hall y₂ (padBits_length henc2Len)
              simp only [parallelSigma2Verifier, hdec, Bool.and_eq_true] at h2
              have hdec2 : decodeValBlock y₂ = some (.pair (natToVal i) (wordToVal w),
                  List.replicate (L - enc2.length) false) :=
                decodeValBlock_encodeVal_pad (.pair (natToVal i) (wordToVal w)) _
              have hb2 := h2.2
              rw [hdec2] at hb2
              dsimp only at hb2
              rw [valToNat_natToVal, valToWord_wordToVal] at hb2
              have hgetDf : (valToWord aVal).getD i false = false := by
                simpa [a] using (show a.getD i false = false by simp [List.getD, hi1, hai])
              have _hP : decide (i < (valToList (M.queries.eval x)).length) = true ∧
                  (!(valToWord aVal).getD i false) = true :=
                ⟨decide_eq_true hiq, by rw [hgetDf]; rfl⟩
              split_ifs at hb2
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
                decide_eq_false_iff_not] at hb2
              rcases hb2 with hbadLen | hbadAcc
              · exact hbadLen hwLen
              · rw [hwAcc] at hbadAcc; exact Bool.noConfusion hbadAcc
        rw [ParallelQueryMachine.eval, ← haEq]
        exact hPost

/-- **Bridge 3 Theorem (`theta2_in_sigma2_pspace_and_pp_via_cks`):**
Every language `L ∈ Θ₂^P` (`InPParNP L`) lies simultaneously in `InPP` (by BHW 1991) AND
compiles to a polynomial-block 2-block `Σ₂` alternating machine `CKSAPTimeEqPSPACETheorem.sigmaATM`
whose path-replay DFS evaluator `dfsEval` decides `L x` with stack depth `≤ 2 * (poly(|x|) + 1)`
and binary branching (`< 2`). -/
theorem theta2_in_sigma2_pspace_and_pp_via_cks {L : Val → Bool} (hL : InPParNP L) :
    InPP L ∧
    ∃ (M : ParallelQueryMachine true (fun _ => false))
      (V : NPVerifier true (fun _ => false)) (c d : ℕ),
      (∀ x : Val, parallelSigma2BlockLen M V x ≤ c * (x.size + 1) ^ d) ∧
      (∀ x : Val,
        let B := parallelSigma2BlockLen M V x
        let ver := parallelSigma2Verifier M V x
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨2, true, [], []⟩ (2 * (B + 1)) [] = true ↔
          L x = true) ∧
        (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨2, true, [], []⟩ (2 * (B + 1)) [] t' q →
          q.length ≤ 2 * (B + 1) ∧ ∀ i ∈ q, i < 2)) := by
  refine ⟨inPParNPRel_subset_inPPRel hL, ?_⟩
  rcases hL with ⟨A, ⟨V, hV⟩, M, hM⟩
  obtain ⟨c, d, hPoly⟩ := parallelSigma2BlockLen_poly_bound M V
  refine ⟨M, V, c, d, hPoly, fun x => ?_⟩
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace
    (parallelSigma2BlockLen M V x) (parallelSigma2Verifier M V x) 2 true
  refine ⟨?_, hcks.2⟩
  rw [hcks.1, ← parallel_eval_iff_sigma2_qpred M hV x, hM x]

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — QBF Downward Self-Reducibility & Parity Products -/

/-- Zero-free inverted sign gap for a QBF candidate solver on a single QBF instance. -/
def qbfCandidateGap (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (inst : (qs : List Bool) × PNP.FiniteSearch.Formula qs.length) : ℤ :=
  if (run inst.1 inst.2).getD false then -1 else 1

/-- **Bridge 4 Theorem (`selfReducibleQBF_parity_product_and_nonuniformity`):**
1. For any QBF solver `run` passing `PNP.SelfReduciblePSPACE.qbfLocalTest` on all instances,
   the BHW negated zero-free gap product over any batch `insts` is strictly positive iff an odd
   number of instances in `insts` are true QBFs (`evalQBF`), matching `parityDFA`
   (via `passesQBFLocalTests_iff_correct` and `neg_prod_pos_iff_odd_neg`).
2. Alongside BHW's relativizing `Θ₂^P ⊆ PP` theorem,
   `PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver` rules out any uniform
   oracle-collapsing polynomial-time solver for `TQBF^A`. -/
theorem selfReducibleQBF_parity_product_and_nonuniformity
    (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (hLocal : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true)
    (insts : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length)) :
    (-(insts.map (qbfCandidateGap run)).prod > 0 ↔
      Odd (insts.countP (fun inst => PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2))) ∧
    ((insts.map (fun inst => (run inst.1 inst.2).getD false) ∈ parityDFA.accepts) ↔
      Odd (insts.countP (fun inst => PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2))) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  have hCorr := (PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run).mp hLocal
  have hne : ∀ z ∈ insts.map (qbfCandidateGap run), z ≠ 0 := by
    intro z hz
    obtain ⟨inst, _, rfl⟩ := List.mem_map.mp hz
    unfold qbfCandidateGap
    cases (run inst.1 inst.2).getD false <;> decide
  have hcntNeg : ∀ l : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length),
      (l.map (qbfCandidateGap run)).countP (fun z => decide (z < 0)) =
      l.countP (fun inst => PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2) := by
    intro l; induction l with
    | nil => rfl
    | cons inst rest ih =>
      simp only [List.map_cons, List.countP_cons, qbfCandidateGap, hCorr inst.1 inst.2,
        Option.getD_some]
      cases PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2 <;> simp [ih]
  have hcntTrue : ∀ l : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length),
      (l.map (fun inst => (run inst.1 inst.2).getD false)).count true =
      l.countP (fun inst => PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2) := by
    intro l; induction l with
    | nil => rfl
    | cons inst rest ih =>
      simp only [List.map_cons, List.count_cons, List.countP_cons, beq_iff_eq,
        hCorr inst.1 inst.2, Option.getD_some]
      cases PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2 <;> simp [ih]
  refine ⟨?_, ?_, PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  · change 0 < -(insts.map (qbfCandidateGap run)).prod ↔ _
    rw [neg_prod_pos_iff_odd_neg (insts.map (qbfCandidateGap run)) hne, hcntNeg insts]
  · rw [parityDFA_accepts_iff, hcntTrue insts]

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand BHW (1991) `PP` Parity-Closure Atlas -/

/-- **Bridge 5 (Grand Atlas Theorem, `bhw91_grand_pp_parity_atlas`):**
Unites every flagship Beigel–Hemachandra–Wechsung (1991) theorem with the `CKS` `Σ₂^P ⊆ PSPACE`
bridge and the clean non-wrapper constructive separations and four-barrier synthesis from
`PNP.GrandBarrierSynthesis`:
1. `PP` is closed under polynomial-time parity reductions `≤_{⊕}^p`, parity-truth-table reductions
   `≤_{ptt}^p`, many-one reductions `≤_m^p`, complement, and symmetric difference;
2. `Θ₂^P = P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP` and `∀ k, BH_k ⊆ PP`;
3. All closure and inclusion theorems relativize over every oracle `O : Val → Bool`;
4. All three structural sharpness theorems (zero-gap collapse, dropped-`U_{k+1}` monotonicity and
   parity failure, and `O(log n)` vs linear adaptive-tree leaf blowup);
5. Every `Θ₂^P` language simultaneously lies in `PP` and compiles into a polynomial-depth binary
   `Σ₂` alternating DFS machine (`Θ₂^P ⊆ Σ₂^P ∩ PP ⊆ PSPACE`);
6. Clean constructive separations (active-variable SAT equivalence and `¬InPPoly diagonalHardLang`)
   and four-barrier oracle synthesis from `PNP.GrandBarrierSynthesis`. -/
theorem bhw91_grand_pp_parity_atlas [Entailment.Consistent Peano] :
    -- (1) Flagship Theorem 1 (`PP` closures):
    ((∀ L A, ParityReduces L A → InPP A → InPP L) ∧
      (∀ L A, ParityTTReduces L A → InPP A → InPP L) ∧
      (∀ A B, InPP A → InPP B → InPP (fun x => xor (A x) (B x)))) ∧
    -- (2) Flagship Theorem 2 (`Θ₂^P = P_{||}^{NP} = P^{NP[O(log n)]} ⊆ PP` & `BH ⊆ PP`):
    ((∀ L, InPParNP L ↔ InPLogNP L) ∧
      (∀ L, InPParNP L → InPP L) ∧
      (∀ L, InPLogNP L → InPP L) ∧
      (∀ k L, InBH k L → InPP L)) ∧
    -- (3) Full relativization over arbitrary oracles `O`:
    (∀ O : Val → Bool,
      (∀ L A, ParityReducesRel false O L A → InPPRel false O A → InPPRel false O L) ∧
      (∀ L, InPParNPRel false O L ↔ InPLogNPRel false O L) ∧
      (∀ L, InPParNPRel false O L → InPPRel false O L) ∧
      (∀ k L, InBHRel false O k L → InPPRel false O L)) ∧
    -- (4) Three structural sharpness theorems:
    ((∀ hs : List ℤ, (0 : ℤ) ∈ hs → -hs.prod = 0) ∧
      (exampleNonMonotoneE (false, true, true) = false ∧
        Odd ((List.range 7).countP (brokenZ3 (false, true, true)))) ∧
      (∀ C D : ℕ, ∃ n : ℕ, C * (n + 1) ^ D < (DecisionTree.fullTree n).leaves)) ∧
    -- (5) `Θ₂^P ⊆ Σ₂^P ∩ PP ⊆ PSPACE` via `CKSAPTimeEqPSPACETheorem`:
    (∀ L : Val → Bool, InPParNP L →
      InPP L ∧
      ∃ (M : ParallelQueryMachine true (fun _ => false))
        (V : NPVerifier true (fun _ => false)) (c d : ℕ),
        (∀ x : Val, parallelSigma2BlockLen M V x ≤ c * (x.size + 1) ^ d) ∧
        (∀ x : Val,
          let B := parallelSigma2BlockLen M V x
          let ver := parallelSigma2Verifier M V x
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨2, true, [], []⟩ (2 * (B + 1)) [] = true ↔
            L x = true) ∧
          (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨2, true, [], []⟩ (2 * (B + 1)) [] t' q →
            q.length ≤ 2 * (B + 1) ∧ ∀ i ∈ q, i < 2))) ∧
    -- (6) Clean constructive separations & four-barrier synthesis from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun _ _ hRed hA => bhw91_pp_closed_under_parity_red hRed hA,
      fun _ _ hRed hA => inPP_of_parityTTReduces hRed hA,
      fun _ _ hA hB => inPP_symmDiff hA hB⟩,
    bhw91_theta2_and_bh_subset_pp,
    fun O =>
      let hRel := bhw91_relativized_closure_and_theta2 O
      ⟨hRel.1, hRel.2.2.2.2.2.1, hRel.2.2.2.2.2.2.1, hRel.2.2.2.2.2.2.2.2⟩,
    ⟨zero_gap_collapses_parity_product.1,
      ⟨dropping_uk1_breaks_monotonicity_and_parity.1,
       dropping_uk1_breaks_monotonicity_and_parity.2.2.2.2⟩,
      adaptive_tree_leaf_blowup_sharpness.2.2⟩,
    fun _ hL => theta2_in_sigma2_pspace_and_pp_via_cks hL,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩⟩

end PNP.PPParityClosureBHW91Atlas
