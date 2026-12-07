/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the MIT license.

Atlas of Bridges from Wagner (1987) `Θ₂^P` Characterizations to Public `PNP` Complexity Modules.

Reference:
  Klaus W. Wagner, "More complicated questions about maxima and minima, and some closures of NP",
  Theoretical Computer Science 51(1-2):53-80 (1987), doi:10.1016/0304-3975(87)90049-1.

This module connects `PNP.Wagner87CompletenessAndSharpnessTheorem` to five live public `PNP`
modules with concrete, non-vacuous constructions:
1. `PNP.FiniteAutomata`: explicit 2-state parity DFA recognizing odd-Hamming-weight parallel answer
   vectors, plus `InP ⊆ Θ₂^P` embedding of compiled finite-word DFAs (`FiniteAutomata.compile`).
2. `PNP.ComputablePeanoProof`: bounded Peano proof-length threshold oracle paired with
   `censusBinarySearch` and `checkProofPeanoNat_iff` / `checkProofPeanoNat_thirteen_iff`.
3. `PNP.CKSAPTimeEqPSPACETheorem`: explicit 2-block `Σ₂` alternating-machine compilation of every
   `P^{NP_{||}}` computation into `CKSAPTimeEqPSPACETheorem.sigmaATM` and `sigma_in_dspace`,
   establishing `Θ₂^P ⊆ Σ₂^P ⊆ APTIME ⊆ PSPACE` with polynomial DFS stack bounds.
4. `PNP.SelfReduciblePSPACE`: downward self-reducibility of `TQBF` (`passesQBFLocalTests_iff_correct`)
   paired with `censusBinarySearch` over QBF lists and `no_uniform_qbf_collapsing_solver`.
5. `PNP.GrandBarrierSynthesis`: grand synthesis uniting Wagner (1987) `Θ₂^P` collapse, completeness,
   and exact `2^k - 1` query sharpness with the choice-free constructive separations and
   `four_barrier_and_escape_route_synthesis`.
-/

import PNP.Wagner87CompletenessAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import Mathlib.Tactic.Linarith

namespace PNP.Theta2PClosuresWagner87Atlas

open PNP.Wagner87ParallelQueryAndTheta2Core
open PNP.Wagner87BinarySearchAndLogQueriesCore
open PNP.Wagner87CompletenessAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.FiniteAutomata` — Parity DFA and Regular Languages Inside `P ⊆ Θ₂^P` -/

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
    bs ∈ parityDFA.accepts ↔ bs.count true % 2 = 1 := by
  change parityDFA.evalFrom false bs ∈ ({true} : Set Bool) ↔ _
  rw [parityDFA_evalFrom]
  simp

/-- On any downward-monotone chain `xs` for `A`, `parityDFA` accepts `xs.map A` iff Wagner's
`oddMax` predicate holds. -/
theorem parityDFA_matches_oddMax_monotoneChain {A : Val → Bool} {xs : List Val}
    (hMono : IsMonotoneChain A xs) :
    (xs.map A ∈ parityDFA.accepts) ↔
      oddMax (fun j => A (xs.getD (j - 1) .nil)) xs.length = true := by
  rw [parityDFA_accepts_iff, count_true_eq_maxTrue_of_monotoneChain hMono]
  simp [oddMax]

/-- `PolyClocked` membership checker for any fixed finite list of Boolean words `words`:
decides `fun x => PNP.FiniteAutomata.decideWord words (valToWord x)`. -/
def finiteWordListProg (words : List (List Bool)) : PolyClocked :=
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

/-- **Bridge 1 Theorem (`compiled_dfa_inP_and_theta2`):**
every finite-word language compiled by `PNP.FiniteAutomata.compile words` lies in `InP` and hence
unconditionally in all four Wagner (1987) `Θ₂^P` classes, while `parityDFA` recognizes odd-count
parallel oracle answer vectors. -/
theorem compiled_dfa_inP_and_theta2 (words : List (List Bool)) :
    let L : Val → Bool := fun x => PNP.FiniteAutomata.decideWord words (valToWord x)
    InP L ∧ InPParallelNP L ∧ InPLogNP L ∧ InMindChangePolyNP L ∧ InOddMaxNP L := by
  intro L
  have hP : InP L := ⟨finiteWordListProg words, fun x => finiteWordListProg_evalBool words x⟩
  have hPar : InPParallelNP L := inP_subset_inPParallelNP hP
  have h4 := theta2_four_way_characterization L
  exact ⟨hP, hPar, h4.1.mp hPar, h4.2.1.mp hPar, h4.2.2.mp hPar⟩

/-- Concrete kernel-checked witness pairing `PNP.FiniteAutomata.decideWord` with `parityDFA`. -/
theorem witness_finiteAutomata_parityDFA :
    PNP.FiniteAutomata.decideWord [[true], [true, false, true]] [true] = true ∧
    parityDFA.eval [true, false, true, true] = true ∧
    parityDFA.eval [true, false, true] = false := by
  decide

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Bounded PA Proof-Length Census Search -/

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

/-- Threshold census oracle over a batch of Peano sentences `φs` with proof-code bound `B`:
returns `true` iff at least `t` sentences in `φs` have Peano proof codes `≤ B`. -/
def peanoProofCensusOracle (B : ℕ) (φs : List ℕ) (t : ℕ) : Bool :=
  decide (t ≤ (φs.map (peanoHasProofLe B)).count true)

/-- **Bridge 2 Theorem (`peano_proof_census_binary_search_exact`):**
`censusBinarySearch` recovers the exact number of `B`-boundedly PA-provable sentences in `φs`
(and its parity) in `Nat.clog 2 (φs.length + 1)` adaptive queries, and pairs directly with
`checkProofPeanoNat_iff` and `checkProofPeanoNat_thirteen_iff`. -/
theorem peano_proof_census_binary_search_exact (B : ℕ) (φs : List ℕ) :
    censusBinarySearch (peanoProofCensusOracle B φs) 0 (φs.length + 1)
        (Nat.clog 2 (φs.length + 1)) =
      (φs.map (peanoHasProofLe B)).count true ∧
    (peanoHasProofLe B 13 = true ↔ ∃ d : ℕ, d ≤ B ∧ PNP.FiniteObstruction.badCode d) := by
  refine ⟨?_, peanoHasProofLe_falsum_iff B⟩
  have hle : (φs.map (peanoHasProofLe B)).count true ≤ φs.length := by
    simpa using List.count_le_length (a := true) (l := φs.map (peanoHasProofLe B))
  exact censusBinarySearch_exact_count hle

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — `Θ₂^P ⊆ Σ₂^P ⊆ APTIME ⊆ PSPACE`

Given any `L ∈ P^{NP_{||}}` witnessed by `M : ParallelQueryMachine` and `A ∈ InNP` with
`NPVerifier V`, and any input `x : Val`, we compile `M.eval A x` into a concrete 2-block `Σ₂`
quantified predicate `CKSAPTimeEqPSPACETheorem.QPred blockLen ver2 2 true []`:
- Block 1 (`∃ y₁` of length `blockLen`): encodes the pair `(answerVec, posWitnessList)` verifying
  that `M.post(x, answerVec) = true` and every `true` query `qs[i]` has a valid `V`-witness.
- Block 2 (`∀ y₂` of length `blockLen`): checks that no `(i, w)` with `answerVec[i] = false` is a
  valid `V`-witness for `qs[i]`.

Applying `CKSAPTimeEqPSPACETheorem.sigma_in_dspace` yields an explicit DFS path-replay evaluator on
`sigmaATM blockLen ver2` with binary stack depth `≤ 2 * (blockLen + 1)`, where `blockLen` is
polynomially bounded in `x.size`.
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

/-- 2-block `Σ₂` verifier for a parallel `NP` computation `M` with `NPVerifier V` on input `x`:
given `[y₁, y₂]`, decodes `y₁` as `(aVal, wListVal)` and checks:
1. `a = valToWord aVal` has length `m = (M.queries x).length` and `M.post.evalBool (x, wordToVal a) = true`;
2. for every `i < m` with `a[i] = true`, `wList[i]` is a valid size-bounded `V`-witness for `qs[i]`;
3. `y₂` does NOT decode to `(idxVal, w)` with `idx < m`, `a[idx] = false`, and `w` a valid
   size-bounded `V`-witness for `qs[idx]`. -/
def parallelSigma2Verifier (M : ParallelQueryMachine) (V : NPVerifier) (x : Val)
    (ys : List (List Bool)) : Bool :=
  match ys with
  | [y₁, y₂] =>
    match decodeValBlock y₁ with
    | some (.pair aVal wListVal, _) =>
      let qs := M.queries x
      let a := valToWord aVal
      let ws := valToList wListVal
      let block1Ok :=
        decide (a.length = qs.length) &&
        M.post.evalBool (.pair x (wordToVal a)) &&
        ((List.range qs.length).all fun i =>
          if a.getD i false then
            let q := qs.getD i .nil
            let w := ws.getD i .nil
            decide (w.size ≤ V.cw * (q.size + 1) ^ V.dw) &&
            V.verify.evalBool (.pair q w)
          else true)
      let block2Ok :=
        match decodeValBlock y₂ with
        | some (.pair idxVal w, _) =>
          let i := valToNat idxVal
          if decide (i < qs.length) && !(a.getD i false) then
            let q := qs.getD i .nil
            !(decide (w.size ≤ V.cw * (q.size + 1) ^ V.dw) &&
              V.verify.evalBool (.pair q w))
          else true
        | _ => true
      block1Ok && block2Ok
    | _ => false
  | _ => false

/-- Polynomial block bit-length sufficient to encode both Block 1 `(aVal, wListVal)` and Block 2
`(idxVal, w)` for `M` and `V` on input `x`. -/
def parallelSigma2BlockLen (M : ParallelQueryMachine) (V : NPVerifier) (x : Val) : ℕ :=
  let Q := M.genQueries.eval x
  let m := (M.queries x).length
  3 * (2 * m + 1 + m * (V.cw * (Q.size + 1) ^ V.dw + 2) + 2 + 2 * Q.size +
    V.cw * (Q.size + 1) ^ V.dw + 4)

/-- Helper: `parallelSigma2BlockLen` is bounded by an explicit polynomial in `x.size + 1`. -/
theorem parallelSigma2BlockLen_poly_bound (M : ParallelQueryMachine) (V : NPVerifier) :
    ∃ c d : ℕ, ∀ x : Val,
      parallelSigma2BlockLen M V x ≤ c * (x.size + 1) ^ d := by
  let cQ := M.genQueries.c + 1
  let dQ := max M.genQueries.d 1
  let dV := dQ * max V.dw 1
  let cB := 3 * (2 * cQ + cQ * (V.cw * (cQ + 1) ^ V.dw + 2) + 2 * cQ +
    V.cw * (cQ + 1) ^ V.dw + 8)
  refine ⟨cB, dQ + dV, fun x => ?_⟩
  let N := x.size + 1
  have hN : 1 ≤ N := by omega
  have hQ : (M.genQueries.eval x).size ≤ cQ * N ^ dQ := M.genQueries.eval_size_le x
  have hm : (M.queries x).length ≤ cQ * N ^ dQ := M.queries_length_le x
  have hQpow : ((M.genQueries.eval x).size + 1) ^ V.dw ≤ (cQ + 1) ^ V.dw * N ^ dV := by
    calc
      ((M.genQueries.eval x).size + 1) ^ V.dw
          ≤ (cQ * N ^ dQ + 1) ^ V.dw := Nat.pow_le_pow_left (by omega) V.dw
      _ ≤ (cQ + 1) ^ V.dw * N ^ (dQ * V.dw) := poly_comp_pow_le hN
      _ ≤ (cQ + 1) ^ V.dw * N ^ dV :=
          Nat.mul_le_mul_left _ (pow_le_pow_of_le hN
            (Nat.mul_le_mul_left dQ (le_max_left _ _)))
  have h1dQ : 1 ≤ N ^ dQ := Nat.one_le_pow dQ N hN
  have h1dV : 1 ≤ N ^ dV := Nat.one_le_pow dV N hN
  have h1dQV : 1 ≤ N ^ (dQ + dV) := Nat.one_le_pow (dQ + dV) N hN
  have hdQ_le : N ^ dQ ≤ N ^ (dQ + dV) := pow_le_pow_of_le hN (by omega)
  have hdV_le : N ^ dV ≤ N ^ (dQ + dV) := pow_le_pow_of_le hN (by omega)
  have hprod : (M.queries x).length * (V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 2) ≤
      cQ * (V.cw * (cQ + 1) ^ V.dw + 2) * N ^ (dQ + dV) := by
    have hR : V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 2 ≤
        (V.cw * (cQ + 1) ^ V.dw + 2) * N ^ dV := by
      have h1 := Nat.mul_le_mul_left V.cw hQpow
      rw [← Nat.mul_assoc] at h1
      have hexp : (V.cw * (cQ + 1) ^ V.dw + 2) * N ^ dV =
          V.cw * (cQ + 1) ^ V.dw * N ^ dV + 2 * N ^ dV := by ring
      omega
    calc
      (M.queries x).length * (V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw + 2)
          ≤ (cQ * N ^ dQ) * ((V.cw * (cQ + 1) ^ V.dw + 2) * N ^ dV) := Nat.mul_le_mul hm hR
      _ = cQ * (V.cw * (cQ + 1) ^ V.dw + 2) * N ^ (dQ + dV) := by rw [pow_add]; ring
  have h2m : 2 * (M.queries x).length ≤ 2 * cQ * N ^ (dQ + dV) := by
    have h1 := Nat.mul_le_mul_left 2 hm
    have h2 := Nat.mul_le_mul_left (2 * cQ) hdQ_le
    linarith
  have h2Q : 2 * (M.genQueries.eval x).size ≤ 2 * cQ * N ^ (dQ + dV) := by
    have h1 := Nat.mul_le_mul_left 2 hQ
    have h2 := Nat.mul_le_mul_left (2 * cQ) hdQ_le
    linarith
  have hVterm : V.cw * ((M.genQueries.eval x).size + 1) ^ V.dw ≤
      V.cw * (cQ + 1) ^ V.dw * N ^ (dQ + dV) := by
    have h1 := Nat.mul_le_mul_left V.cw hQpow
    have h2 := Nat.mul_le_mul_left (V.cw * (cQ + 1) ^ V.dw) hdV_le
    linarith
  have hexp : cB * N ^ (dQ + dV) =
      3 * (2 * cQ * N ^ (dQ + dV) +
        cQ * (V.cw * (cQ + 1) ^ V.dw + 2) * N ^ (dQ + dV) +
        2 * cQ * N ^ (dQ + dV) +
        V.cw * (cQ + 1) ^ V.dw * N ^ (dQ + dV) +
        8 * N ^ (dQ + dV)) := by
    dsimp only [cB]; ring
  dsimp only [parallelSigma2BlockLen]
  dsimp only [N] at h1dQV hprod h2m h2Q hVterm hexp
  omega

/-- Exact equivalence between `M.eval A x = true` and the 2-block `Σ₂` quantified predicate
`CKSAPTimeEqPSPACETheorem.QPred (parallelSigma2BlockLen M V x) (parallelSigma2Verifier M V x) 2 true []`. -/
theorem parallel_eval_iff_sigma2_qpred (M : ParallelQueryMachine) {A : Val → Bool} {V : NPVerifier}
    (hV : ∀ z : Val, A z = true ↔ V.accepts z) (x : Val) :
    M.eval A x = true ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (parallelSigma2BlockLen M V x)
        (parallelSigma2Verifier M V x) 2 true [] := by
  let L := parallelSigma2BlockLen M V x
  let qs := M.queries x
  let Q := M.genQueries.eval x
  have hqSz : ∀ i : ℕ, i < qs.length → (qs.getD i .nil).size ≤ Q.size := by
    intro i hi
    have hiq : i < (valToList Q).length := hi
    have hmem : qs.getD i .nil ∈ valToList Q := by
      simp only [qs, Q, ParallelQueryMachine.queries, List.getD, List.getElem?_eq_getElem hiq,
        Option.getD_some]
      exact List.getElem_mem hiq
    exact Nat.le_of_lt (size_lt_of_mem_valToList hmem)
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.singleton_append]
  constructor
  · intro hEval
    let a : Word := qs.map A
    have hexWit : ∀ i : ℕ, ∃ w : Val,
        w.size ≤ V.cw * (Q.size + 1) ^ V.dw + 1 ∧
        (i < qs.length → a.getD i false = true →
          w.size ≤ V.cw * ((qs.getD i .nil).size + 1) ^ V.dw ∧
          V.verify.evalBool (.pair (qs.getD i .nil) w) = true) := by
      intro i
      by_cases hcond : i < qs.length ∧ a.getD i false = true
      · have hAi : A (qs.getD i .nil) = true := by
          have hlt := hcond.1
          have h1 := hcond.2
          simp only [a, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
            Option.map_some, Option.getD_some] at h1
          simpa [List.getD, List.getElem?_eq_getElem hlt] using h1
        obtain ⟨w, hwSz, hwAcc⟩ := (hV (qs.getD i .nil)).mp hAi
        have hq := hqSz i hcond.1
        have hwQ : w.size ≤ V.cw * (Q.size + 1) ^ V.dw + 1 :=
          le_trans hwSz (by
            have := Nat.mul_le_mul_left V.cw (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) V.dw)
            omega)
        exact ⟨w, hwQ, fun _ _ => ⟨hwSz, hwAcc⟩⟩
      · exact ⟨.nil, by simp [Val.size], fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
    choose witOf hwitSz hwitSpec using hexWit
    let wList : List Val := (List.range qs.length).map witOf
    let v1 : Val := .pair (wordToVal a) (listToVal wList)
    have hv1EncLen : (encodeVal v1).length ≤ L := by
      have h1 := encodeVal_length_le v1
      have hwListSz : (listToVal wList).size ≤
          qs.length * (V.cw * (Q.size + 1) ^ V.dw + 2) + 1 := by
        have hall : ∀ u ∈ wList, u.size ≤ V.cw * (Q.size + 1) ^ V.dw + 1 := by
          intro u hu
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          exact hwitSz i
        have hls := listToVal_size_le_of_all hall
        simpa [wList] using hls
      have haSz : (wordToVal a).size = 2 * qs.length + 1 := by
        rw [Wagner87ParallelQueryAndTheta2Core.wordToVal_size]; simp [a]
      have hv1Sz : v1.size = (wordToVal a).size + (listToVal wList).size + 1 := rfl
      rw [hv1Sz, haSz] at h1
      dsimp only [L, parallelSigma2BlockLen, Q, qs] at h1 hwListSz ⊢
      omega
    let y₁ := padBits L (encodeVal v1)
    refine ⟨y₁, padBits_length hv1EncLen, fun y₂ _ => ?_⟩
    have hdec1 : decodeValBlock y₁ = some (v1, List.replicate (L - (encodeVal v1).length) false) :=
      decodeValBlock_encodeVal_pad v1 _
    simp only [parallelSigma2Verifier, hdec1, v1, valToWord_wordToVal, valToList_listToVal,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨by simp [a, qs], hEval⟩, fun i hi => ?_⟩, ?_⟩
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
        | pair idxVal w =>
          dsimp only
          by_cases hcond : valToNat idxVal < qs.length ∧ a.getD (valToNat idxVal) false = false
          · have hlt : valToNat idxVal < (M.queries x).length := hcond.1
            have haf : a.getD (valToNat idxVal) false = false := hcond.2
            have hAfalse : A (qs.getD (valToNat idxVal) .nil) = false := by
              have hlt' : valToNat idxVal < qs.length := hlt
              simp only [a, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt',
                Option.map_some, Option.getD_some] at haf
              simpa [List.getD, List.getElem?_eq_getElem hlt'] using haf
            have _hP : valToNat idxVal < (M.queries x).length ∧
                (!a.getD (valToNat idxVal) false) = true :=
              ⟨hlt, by rw [haf]; rfl⟩
            split_ifs
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases hsz : w.size ≤ V.cw * (((M.queries x).getD (valToNat idxVal) .nil).size + 1) ^ V.dw
            · right
              cases hacc : V.verify.evalBool (.pair ((M.queries x).getD (valToNat idxVal) .nil) w) with
              | false => rfl
              | true =>
                exfalso
                have hAtrue : A (qs.getD (valToNat idxVal) .nil) = true :=
                  (hV _).mpr ⟨w, hsz, hacc⟩
                rw [hAtrue] at hAfalse; exact Bool.noConfusion hAfalse
            · left; exact hsz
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
          apply List.ext_getElem (by simpa [a, qs] using haLen)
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
            exact ((hV _).mpr ⟨(valToList wListVal).getD i .nil, hwi.1, hwi.2⟩).symm
          | false =>
            symm
            cases hAtrue : A (qs.getD i .nil) with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨w, hwSz, hwAcc⟩ := (hV _).mp hAtrue
              let enc2 := encodeVal (.pair (natToVal i) w)
              have henc2Len : enc2.length ≤ L := by
                have h1 := encodeVal_length_le (.pair (natToVal i) w)
                have hiQ : i ≤ Q.size := by
                  have hlt : i < (valToList Q).length := hiq
                  rw [valToList_length] at hlt
                  have := valToNat_lt_size Q; omega
                have hq := hqSz i hiq
                have hwQ : w.size ≤ V.cw * (Q.size + 1) ^ V.dw :=
                  le_trans hwSz (Nat.mul_le_mul_left V.cw
                    (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) V.dw))
                change enc2.length ≤ 3 * ((natToVal i).size + w.size + 1) at h1
                rw [natToVal_size] at h1
                dsimp only [L, parallelSigma2BlockLen, Q, qs] at h1 hiQ hwQ ⊢
                omega
              let y₂ := padBits L enc2
              have h2 := hall y₂ (padBits_length henc2Len)
              simp only [parallelSigma2Verifier, hdec, Bool.and_eq_true] at h2
              have hdec2 : decodeValBlock y₂ = some (.pair (natToVal i) w,
                  List.replicate (L - enc2.length) false) :=
                decodeValBlock_encodeVal_pad (.pair (natToVal i) w) _
              have hb2 := h2.2
              rw [hdec2] at hb2
              dsimp only at hb2
              rw [valToNat_natToVal] at hb2
              have hgetDf : (valToWord aVal).getD i false = false := by
                simpa [a] using (show a.getD i false = false by simp [List.getD, hi1, hai])
              have _hP : decide (i < (M.queries x).length) = true ∧
                  (!(valToWord aVal).getD i false) = true :=
                ⟨decide_eq_true hiq, by rw [hgetDf]; rfl⟩
              split_ifs at hb2
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
                decide_eq_false_iff_not] at hb2
              rcases hb2 with hbadSz | hbadAcc
              · exact hbadSz hwSz
              · rw [hwAcc] at hbadAcc; exact Bool.noConfusion hbadAcc
        rw [ParallelQueryMachine.eval, ← haEq]
        exact hPost

/-- **Bridge 3 Theorem (`theta2_in_sigma2_and_pspace_via_cks`):**
every language `L ∈ Θ₂^P` (`InPParallelNP L`) compiles to a polynomial-block 2-block `Σ₂`
alternating machine `CKSAPTimeEqPSPACETheorem.sigmaATM`, and its path-replay DFS evaluator
`CKSAPTimeEqPSPACETheorem.dfsEval` decides `L x` with stack depth `≤ 2 * (poly(|x|) + 1)` and
binary branching (`< 2`). -/
theorem theta2_in_sigma2_and_pspace_via_cks {L : Val → Bool} (hL : InPParallelNP L) :
    ∃ (M : ParallelQueryMachine) (V : NPVerifier) (c d : ℕ),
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
  rcases hL with ⟨A, ⟨V, hV⟩, M, hM⟩
  obtain ⟨c, d, hPoly⟩ := parallelSigma2BlockLen_poly_bound M V
  refine ⟨M, V, c, d, hPoly, fun x => ?_⟩
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace
    (parallelSigma2BlockLen M V x) (parallelSigma2Verifier M V x) 2 true
  refine ⟨?_, hcks.2⟩
  rw [hcks.1, ← parallel_eval_iff_sigma2_qpred M hV x, hM x]

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — QBF Downward Self-Reducibility & Census Search -/

/-- Threshold census oracle over a batch of quantified Boolean formulas using any candidate QBF
evaluator `run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate`. -/
def qbfCandidateCensus (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (insts : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length)) (t : ℕ) : Bool :=
  decide (t ≤ (insts.map (fun inst => (run inst.1 inst.2).getD false)).count true)

/-- **Bridge 4 Theorem (`selfReducibleQBF_census_and_nonuniformity`):**
1. For any QBF solver `run` passing the downward self-reducibility local test
   `PNP.SelfReduciblePSPACE.qbfLocalTest` on all instances, `censusBinarySearch` recovers the exact
   count of true QBF instances in `insts` in `Nat.clog 2 (insts.length + 1)` adaptive queries
   (using `passesQBFLocalTests_iff_correct`).
2. Alongside Wagner's `Θ₂^P` collapse, `PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver`
   rules out any uniform oracle-collapsing polynomial-time solver for `TQBF^A`. -/
theorem selfReducibleQBF_census_and_nonuniformity
    (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (hLocal : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true)
    (insts : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length)) :
    censusBinarySearch (qbfCandidateCensus run insts) 0 (insts.length + 1)
        (Nat.clog 2 (insts.length + 1)) =
      (insts.map (fun inst => PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2)).count true ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  have hCorr := (PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run).mp hLocal
  have hMapEq : insts.map (fun inst => (run inst.1 inst.2).getD false) =
      insts.map (fun inst => PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2) := by
    apply List.map_congr_left
    intro inst _
    rw [hCorr inst.1 inst.2]
    rfl
  refine ⟨?_, PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  have hle : (insts.map (fun inst => (run inst.1 inst.2).getD false)).count true ≤ insts.length := by
    simpa using List.count_le_length (a := true)
      (l := insts.map (fun inst => (run inst.1 inst.2).getD false))
  rw [← hMapEq]
  exact censusBinarySearch_exact_count hle

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Wagner (1987) `Θ₂^P` & Barrier Atlas -/

/-- **Bridge 5 (Grand Atlas Synthesis, `wagner87_grand_barrier_atlas`):**
unites all core Wagner (1987) `Θ₂^P` theorems with the clean choice-free constructive separations
(`.1` active-variable SAT equivalence and `.2.1` `¬InPPoly diagonalHardLang`) and the four-barrier
escape-route synthesis from `PNP.GrandBarrierSynthesis`. -/
theorem wagner87_grand_barrier_atlas [Entailment.Consistent Peano] :
    -- (1) Wagner (1987) four-way `Θ₂^P` collapse:
    (∀ L : Val → Bool,
      (InPParallelNP L ↔ InPLogNP L) ∧
      (InPParallelNP L ↔ InMindChangePolyNP L) ∧
      (InPParallelNP L ↔ InOddMaxNP L)) ∧
    -- (2) Concrete `ODD-MAX-SAT` and `MAX-WEIGHT-ODD-SAT` `Θ₂^P` membership & reductions:
    (InPParallelNP oddMaxSatLang ∧
      PolyParityCountReduces cnfSatLang oddMaxSatLang ∧
      (IsNPHard cnfSatLang → IsTheta2Complete oddMaxSatLang) ∧
      InPParallelNP maxWeightOddSatLang ∧
      (IsNPHard cnfSatLang → IsTheta2Complete maxWeightOddSatLang)) ∧
    -- (3) Exact `2^k - 1` adaptive-vs-parallel equivalence & unconditional `2^k`-bit lower bound:
    ((∀ k : ℕ, ∀ L : Val → Bool,
        InPAdaptiveNP (fun _ => k) L ↔ InPParallelNPBounded (fun _ => 2 ^ k - 1) L) ∧
      (∀ k : ℕ, ∀ T : MonotoneQueryTree (2 ^ k) k,
        ¬ ∀ x : Fin (2 ^ k) → Bool, T.eval x = bitParity x)) ∧
    -- (4) `Θ₂^P ⊆ Σ₂^P ⊆ PSPACE` via `CKSAPTimeEqPSPACETheorem`:
    (∀ L : Val → Bool, InPParallelNP L →
      ∃ (M : ParallelQueryMachine) (V : NPVerifier) (c d : ℕ),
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
    -- (5) Clean constructive separations & four-barrier synthesis from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨theta2_four_way_characterization,
    ⟨inPParallelNP_oddMaxSatLang, oddMaxSat_parityCountReduces,
      oddMaxSAT_theta2_complete.2.2.2.2.1, inPParallelNP_maxWeightOddSatLang,
      maxWeightOddSAT_theta2_complete.2.2.2⟩,
    ⟨exact_adaptive_parallel_equivalence, adaptive_k_cannot_decide_pow2_parity⟩,
    fun _ hL => theta2_in_sigma2_and_pspace_via_cks hL,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩⟩

end PNP.Theta2PClosuresWagner87Atlas
