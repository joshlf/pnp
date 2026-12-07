/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BCP83MarkovLogSpaceCore
import PNP.BCP83ParallelMatrixPowerNC2Core
import PNP.BCP83RLBPLInNC2AndWellEndowedTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Borodin–Cook–Pippenger (1983) Cross-Module Atlas

This module integrates our formalization of Allan Borodin, Stephen Cook, and Nicholas Pippenger,
*Parallel computation for well-endowed rings and space-bounded probabilistic machines*
(*Information and Control* 58(1–3):113–136, 1983, `doi:10.1016/s0019-9958(83)80060-6`), with five
core public modules of the repository:

1. **Finite Automata (`PNP.FiniteAutomata`):** Any finite-state `DFA Bool Q` with a Boolean
   acceptance predicate compiles constructively into a deterministic `LogSpaceProbFamily` (`InL`),
   hence into an `O(log² n)`-depth, `poly(n)`-size fan-in-2 Boolean circuit family (`InNC2`).
   Instantiating this compiler on `PNP.FiniteAutomata.compile` proves
   `InL (PNP.FiniteAutomata.decideWord words)` and `InNC2 (PNP.FiniteAutomata.decideWord words)`
   for every explicit word list `words`.
2. **Computable Peano Proof (`PNP.ComputablePeanoProof`):** Connects the primitive-recursive Peano
   proof checker `checkProofPeanoNat` (`primrecPred_proof_peano`, `checkProofPeanoNat_thirteen_iff`)
   with bounded-prefix `InNC2` compilation via `finiteAutomata_decideWord_inNC2`.
3. **CKS Alternating PTime = PSPACE (`PNP.CKSAPTimeEqPSPACETheorem`):** Establishes an exact
   bit-encoding correspondence between CKS's least-significant-first `bitsOf`/`bitsVal` and BCP83's
   `natToBits`/`bitsToNat`, and pairs CKS's `O(W²)`-depth Savitch alternating reachability
   (`accepts_iff_savitch`, `aptime_pspace_simulations`, `sigma_in_dspace`) with BCP83's
   `O(log² n)`-depth Boolean matrix powering (`bcp83_rl_bpl_pl_in_nc2`) and `O(log² m)`-depth
   well-endowed linear algebra (`depth_parCharPoly_det_adjugate_le`).
4. **Self-Reducible PSPACE (`PNP.SelfReduciblePSPACE`):** Pairs `QBF` local Bellman
   self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`) with finite-prefix
   `InNC2` compilation and BCP83's exponential-horizon integer bit-length blowup sharpness
   (`exp_horizon_bit_length_blowup`).
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):** Unifies the non-wrapper constructive
   separations (`satActiveVars = sat`, `¬InPPoly diagonalHardLang`) and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`) with all three BCP83 flagship theorems in
   `bcp83_grand_atlas`.

## Scope and Modeling Notes

- **Finite-horizon halting (`InPL ⊆ InNC2`) vs. infinite-horizon absorbing chains:**
  `inPL_subset_inNC2` covers polynomial-time bounded space-bounded probabilistic machines (`InL`,
  `InRL`, `InBPL`, `InPL`) by exact integer repeated squaring of `(2P)^(2^k)` in `O(log² n)`
  Boolean depth. For unbounded / exponential-horizon absorbing Markov chains where naive integer
  powers suffer `Ω(2^n)` bit-length blowup (`exp_horizon_bit_length_blowup`), we formalize the
  exact stationary linear system `(absorbingSystemMat M) *ᵥ p = absorbingRhs M`, the Hadamard
  denominator bound `|det (intAbsorbingSystemMat M)| ≤ 4^m`, the Cramer inverse formula
  `absorbingProb_eq_inv_mulVec`, and the `O(log² m)`-depth arithmetic parallel determinant /
  adjugate circuits (`parDetCirc`, `parAdjugateCirc`) over any characteristic-zero
  `WellEndowedRing` (e.g., `ℚ`).
- **Circuit uniformity:** `BoolCirc` and `ArithCirc` model explicit, constructive families of
  fan-in-2 DAG circuits with proved `O(log² n)` depth and `poly(n)` gate counts; formal
  log-space circuit-uniformity encoding of gate descriptions is left outside the present scope.
- **Well-endowed ring setting:** `parCharPolyCirc`, `parDetCirc`, and `parAdjugateCirc` implement
  Csanky's Leverrier–Newton reduction via division-free parallel unit-lower-triangular inversion
  (`parUnitLowerTriInv`) over any `WellEndowedRing R` (rings with multiplicative inverses for
  positive integers, including `ℚ` and all characteristic-zero fields). Characteristic-`p`
  division-free determinant algorithms (e.g. Berkowitz) are outside the characteristic-zero
  `WellEndowedRing` setting of Csanky and BCP83.
-/

set_option autoImplicit false

namespace PNP.ParallelProbLogSpaceBCP83Atlas

open Finset BigOperators Matrix
open PNP.BCP83MarkovLogSpaceCore
open PNP.BCP83ParallelMatrixPowerNC2Core
open PNP.BCP83RLBPLInNC2AndWellEndowedTheorem

/-! ## Section 1: Finite Automata (`PNP.FiniteAutomata`) → `InL` → `InNC2` Bridge -/

private def dfaPosStateIdx {Q : Type} [Fintype Q] (eQ : Q ≃ Fin (Fintype.card Q))
    (n : ℕ) (pos : Fin (n + 1)) (q : Q) : Fin ((n + 1) * Fintype.card Q + 2) :=
  ⟨pos.1 * Fintype.card Q + (eQ q).1, by
    have h1 := pos.2
    have h2 := (eQ q).2
    have hmul : pos.1 * Fintype.card Q + (eQ q).1 < (n + 1) * Fintype.card Q := by nlinarith
    omega⟩

private def dfaAccIdx (c n : ℕ) : Fin ((n + 1) * c + 2) :=
  ⟨(n + 1) * c, by omega⟩

private def dfaRejIdx (c n : ℕ) : Fin ((n + 1) * c + 2) :=
  ⟨(n + 1) * c + 1, by omega⟩

/-- Compiles any finite-state `DFA Bool Q` (`[Fintype Q]`) with acceptance predicate `acc : Q → Bool`
into a deterministic read-only-input log-space probabilistic machine on `n`-bit inputs.
Its state space has size `(n + 1) * |Q| + 2`: configurations `(pos, q)` advance the input head
from `0` to `n` and then enter absorbing `accept` or `reject` on step `n + 1`. -/
noncomputable def dfaToInputMachine {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) (n : ℕ) : InputProbLogSpaceMachine n ((n + 1) * Fintype.card Q + 2) :=
  let c := Fintype.card Q
  let eQ : Q ≃ Fin c := Fintype.equivFin Q
  have hc : 0 < c := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let stepFn : Fin ((n + 1) * c + 2) → Bool → Fin ((n + 1) * c + 2) := fun s b =>
    if hlt : s.1 < (n + 1) * c then
      let pos := s.1 / c
      let q := eQ.symm ⟨s.1 % c, Nat.mod_lt _ hc⟩
      if hp : pos < n then
        dfaPosStateIdx eQ n ⟨pos + 1, by omega⟩ (M.step q b)
      else
        if acc q then dfaAccIdx c n else dfaRejIdx c n
    else
      s
  { start := dfaPosStateIdx eQ n ⟨0, Nat.zero_lt_succ n⟩ M.start
    accept := dfaAccIdx c n
    reject := dfaRejIdx c n
    accept_ne_reject := by
      intro h
      have := congrArg Fin.val h
      dsimp only [dfaAccIdx, dfaRejIdx] at this
      omega
    headPos := fun s =>
      if hlt : s.1 < (n + 1) * c then
        if hp : s.1 / c < n then some ⟨s.1 / c, hp⟩ else none
      else
        none
    step0 := stepFn
    step1 := stepFn
    step0_none := by
      intro s hs
      dsimp only [stepFn]
      by_cases hlt : s.1 < (n + 1) * c
      · simp only [hlt, ↓reduceDIte] at hs ⊢
        by_cases hp : s.1 / c < n
        · simp only [hp, ↓reduceDIte] at hs; cases hs
        · simp only [hp, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte]
    step1_none := by
      intro s hs
      dsimp only [stepFn]
      by_cases hlt : s.1 < (n + 1) * c
      · simp only [hlt, ↓reduceDIte] at hs ⊢
        by_cases hp : s.1 / c < n
        · simp only [hp, ↓reduceDIte] at hs; cases hs
        · simp only [hp, ↓reduceDIte]
      · simp only [hlt, ↓reduceDIte]
    accept_absorbing0 := by
      intro b; dsimp only [stepFn, dfaAccIdx]; simp
    accept_absorbing1 := by
      intro b; dsimp only [stepFn, dfaAccIdx]; simp
    reject_absorbing0 := by
      intro b; dsimp only [stepFn, dfaRejIdx]; simp
    reject_absorbing1 := by
      intro b; dsimp only [stepFn, dfaRejIdx]; simp }

/-- `dfaToInputMachine M acc n` is strictly deterministic (`step0 = step1`). -/
theorem dfaToInputMachine_isDeterministic {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) (n : ℕ) : (dfaToInputMachine M acc n).IsDeterministic := by
  intro _ _; rfl

private theorem dfaToInputMachine_step_pos {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) (x : List Bool) (pos : ℕ) (hpos : pos < x.length) (q : Q) :
    ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).next0
        (dfaPosStateIdx (Fintype.equivFin Q) x.length ⟨pos, by omega⟩ q) =
      dfaPosStateIdx (Fintype.equivFin Q) x.length ⟨pos + 1, by omega⟩
        (M.step q (x[pos]'hpos)) := by
  have hc : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hlt : pos * Fintype.card Q + (Fintype.equivFin Q q).1 <
      (x.length + 1) * Fintype.card Q := by
    have hq := (Fintype.equivFin Q q).2; nlinarith
  have hdiv : (pos * Fintype.card Q + (Fintype.equivFin Q q).1) / Fintype.card Q = pos := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt (Fintype.equivFin Q q).2, Nat.add_zero]
  have hmod : (pos * Fintype.card Q + (Fintype.equivFin Q q).1) % Fintype.card Q =
      (Fintype.equivFin Q q).1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Fintype.equivFin Q q).2]
  have hqeq : (Fintype.equivFin Q).symm
      ⟨(pos * Fintype.card Q + (Fintype.equivFin Q q).1) % Fintype.card Q, Nat.mod_lt _ hc⟩ = q := by
    have hfin : (⟨(pos * Fintype.card Q + (Fintype.equivFin Q q).1) % Fintype.card Q,
        Nat.mod_lt _ hc⟩ : Fin (Fintype.card Q)) = Fintype.equivFin Q q := Fin.ext hmod
    rw [hfin, Equiv.symm_apply_apply]
  dsimp only [InputProbLogSpaceMachine.instantiate, InputProbLogSpaceMachine.readBit,
    dfaToInputMachine, dfaPosStateIdx]
  simp only [hlt, ↓reduceDIte, hdiv, hpos, wordToVec]
  rw [hqeq]

private theorem dfaToInputMachine_step_end {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) (x : List Bool) (q : Q) :
    ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).next0
        (dfaPosStateIdx (Fintype.equivFin Q) x.length ⟨x.length, Nat.lt_succ_self _⟩ q) =
      if acc q then dfaAccIdx (Fintype.card Q) x.length else dfaRejIdx (Fintype.card Q) x.length := by
  have hc : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  have hlt : x.length * Fintype.card Q + (Fintype.equivFin Q q).1 <
      (x.length + 1) * Fintype.card Q := by
    have hq := (Fintype.equivFin Q q).2; nlinarith
  have hdiv : (x.length * Fintype.card Q + (Fintype.equivFin Q q).1) / Fintype.card Q = x.length := by
    rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt (Fintype.equivFin Q q).2, Nat.add_zero]
  have hmod : (x.length * Fintype.card Q + (Fintype.equivFin Q q).1) % Fintype.card Q =
      (Fintype.equivFin Q q).1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Fintype.equivFin Q q).2]
  have hqeq : (Fintype.equivFin Q).symm
      ⟨(x.length * Fintype.card Q + (Fintype.equivFin Q q).1) % Fintype.card Q, Nat.mod_lt _ hc⟩ = q := by
    have hfin : (⟨(x.length * Fintype.card Q + (Fintype.equivFin Q q).1) % Fintype.card Q,
        Nat.mod_lt _ hc⟩ : Fin (Fintype.card Q)) = Fintype.equivFin Q q := Fin.ext hmod
    rw [hfin, Equiv.symm_apply_apply]
  dsimp only [InputProbLogSpaceMachine.instantiate, InputProbLogSpaceMachine.readBit,
    dfaToInputMachine, dfaPosStateIdx]
  simp only [hlt, ↓reduceDIte, hdiv, lt_self_iff_false]
  rw [hqeq]

private theorem dfaToInputMachine_acceptCount_from {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) (x : List Bool) :
    ∀ (rem : ℕ) (_hrem : rem ≤ x.length) (q : Q),
      acceptCount ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)) (rem + 1)
          (dfaPosStateIdx (Fintype.equivFin Q) x.length ⟨x.length - rem, by omega⟩ q) =
        if acc (M.evalFrom q (x.drop (x.length - rem))) then 2 ^ (rem + 1) else 0 := by
  intro rem
  induction rem with
  | zero =>
      intro _ q
      simp only [Nat.sub_zero, List.drop_length, DFA.evalFrom_nil, Nat.zero_add, pow_one]
      have hdet : ∀ s, ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).next1 s =
          ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).next0 s := fun _ => rfl
      have hstep := dfaToInputMachine_step_end M acc x q
      rw [acceptCount, reachCount, hdet, hstep]
      cases hacc : acc q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : dfaRejIdx (Fintype.card Q) x.length ≠
            ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).accept := by
          intro h
          have := congrArg Fin.val h
          dsimp only [InputProbLogSpaceMachine.instantiate, dfaToInputMachine,
            dfaAccIdx, dfaRejIdx] at this
          omega
        simp [reachCount, hne]
      · simp only [↓reduceIte]
        have heq : dfaAccIdx (Fintype.card Q) x.length =
            ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).accept := rfl
        simp [reachCount, heq]
  | succ rem ih =>
      intro hrem q
      have hpos : x.length - (rem + 1) < x.length := by omega
      have hdet : ∀ s, ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).next1 s =
          ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).next0 s := fun _ => rfl
      have hstep := dfaToInputMachine_step_pos M acc x (x.length - (rem + 1)) hpos q
      have hidx : x.length - (rem + 1) + 1 = x.length - rem := by omega
      have hdrop : x.drop (x.length - (rem + 1)) =
          (x[x.length - (rem + 1)]'hpos) :: x.drop (x.length - rem) := by
        rw [List.drop_eq_getElem_cons hpos, hidx]
      rw [acceptCount, reachCount, hdet, hstep]
      have hfin : (⟨x.length - (rem + 1) + 1, by omega⟩ : Fin (x.length + 1)) =
          ⟨x.length - rem, by omega⟩ := Fin.ext hidx
      rw [hfin]
      change acceptCount _ (rem + 1) _ + acceptCount _ (rem + 1) _ = _
      rw [ih (by omega), hdrop, DFA.evalFrom_cons]
      cases acc (M.evalFrom (M.step q x[x.length - (rem + 1)]) (x.drop (x.length - rem)))
      · simp
      · simp [pow_succ]; ring

/-- Exact probability semantics of `dfaToInputMachine`: after `x.length + 1` steps, the
acceptance probability is `1` when `acc (M.eval x) = true` and `0` otherwise. -/
theorem acceptProb_dfaToInputMachine {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (acc : Q → Bool) (x : List Bool) :
    acceptProb ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)) (x.length + 1) =
      if acc (M.eval x) then 1 else 0 := by
  unfold acceptProb acceptProbFrom
  have h := dfaToInputMachine_acceptCount_from M acc x x.length (le_refl _) M.start
  have hsub : x.length - x.length = 0 := Nat.sub_self _
  have hstart : ((dfaToInputMachine M acc x.length).instantiate (wordToVec x)).start =
      dfaPosStateIdx (Fintype.equivFin Q) x.length ⟨x.length - x.length, by omega⟩ M.start := by
    simp only [hsub]; rfl
  rw [hstart, h, hsub, List.drop_zero]
  have heval : M.evalFrom M.start x = M.eval x := rfl
  rw [heval]
  cases acc (M.eval x) <;> simp

/-- **Bridge 1a (`dfa_inL`):** Every finite-state `DFA Bool Q` (`[Fintype Q]`) with an acceptance
predicate `acc : Q → Bool` defines a language in deterministic log-space (`InL`). -/
theorem dfa_inL {Q : Type} [Fintype Q] (M : DFA Bool Q) (acc : Q → Bool) :
    InL (fun x => acc (M.eval x)) := by
  let F : LogSpaceProbFamily :=
    { numStates := fun n => (n + 1) * Fintype.card Q + 2
      numStates_pos := fun _ => by omega
      poly_states := ⟨Fintype.card Q + 2, 1, fun n => by rw [pow_one]; nlinarith⟩
      timeBound := fun n => n + 1
      poly_time := ⟨1, 1, fun n => by simp⟩
      machine := fun n => dfaToInputMachine M acc n }
  refine ⟨F, fun n => dfaToInputMachine_isDeterministic M acc n, fun x => ?_⟩
  have hp := acceptProb_dfaToInputMachine M acc x
  dsimp only [F]
  rw [hp]
  cases acc (M.eval x) <;> simp

/-- **Bridge 1b (`dfa_inNC2`):** Every finite-state `DFA Bool Q` (`[Fintype Q]`) compiles via
`InL ⊆ InNC2` into an explicit `O(log² n)`-depth, `poly(n)`-size fan-in-2 Boolean circuit family. -/
theorem dfa_inNC2 {Q : Type} [Fintype Q] (M : DFA Bool Q) (acc : Q → Bool) :
    InNC2 (fun x => acc (M.eval x)) :=
  inL_subset_inNC2 (dfa_inL M acc)

/-- **Bridge 1c (`finiteAutomata_decideWord_inL`):** For every finite list of bitstrings `words`,
the compiled automaton decider `PNP.FiniteAutomata.decideWord words` belongs to `InL`. -/
theorem finiteAutomata_decideWord_inL (words : List (List Bool)) :
    InL (PNP.FiniteAutomata.decideWord words) :=
  dfa_inL (PNP.FiniteAutomata.compile words) (PNP.FiniteAutomata.acceptState words)

/-- **Bridge 1d (`finiteAutomata_decideWord_inNC2`):** For every finite list of bitstrings `words`,
`PNP.FiniteAutomata.decideWord words` is decided by an explicit `O(log² n)`-depth Boolean `NC²`
circuit family, agreeing with membership `x ∈ words`. -/
theorem finiteAutomata_decideWord_inNC2 (words : List (List Bool)) :
    InNC2 (PNP.FiniteAutomata.decideWord words) ∧
    (∀ x : List Bool, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) :=
  ⟨inL_subset_inNC2 (finiteAutomata_decideWord_inL words),
   PNP.FiniteAutomata.decideWord_iff words⟩

/-! ## Section 2: Computable Peano Proof (`PNP.ComputablePeanoProof`) Bridge -/

/-- Finite list of least-significant-first `W`-bit encodings of natural numbers `< N` satisfying
a computable Boolean predicate `P : ℕ → Bool`. -/
def boundedBitWords (W N : ℕ) (P : ℕ → Bool) : List (List Bool) :=
  ((List.range N).filter P).map (PNP.CKSAPTimeEqPSPACETheorem.bitsOf W)

/-- **Bridge 2 (`computablePeanoProof_bcp83_bridge`):** Connects the primitive-recursive Peano
proof verifier (`PNP.ComputablePeanoProof.checkProofPeanoNat`, `primrecPred_proof_peano`) with
`InNC2` finite-prefix compilation: for every finite code bound `N` and bit-width `W`, the bounded
language of valid Peano falsum-proof encodings (`checkProofPeanoNat m 13`) compiles directly to an
explicit Boolean `NC²` circuit family via `finiteAutomata_decideWord_inNC2`. -/
theorem computablePeanoProof_bcp83_bridge (W N : ℕ) :
    PrimrecPred (fun p : ℕ × ℕ =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ m : ℕ, PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
      PNP.FiniteObstruction.badCode m) ∧
    InNC2 (PNP.FiniteAutomata.decideWord
      (boundedBitWords W N fun m => PNP.ComputablePeanoProof.checkProofPeanoNat m 13)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
   (finiteAutomata_decideWord_inNC2 _).1⟩

/-! ## Section 3: CKS Alternating PTime = PSPACE (`PNP.CKSAPTimeEqPSPACETheorem`) Bridge -/

/-- Exact bit-vector equivalence between CKS's `bitsOf W i` and BCP83's `natToBits W i`. -/
theorem bitsOf_eq_listOfFn_natToBits :
    ∀ (W i : ℕ), PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i = List.ofFn (natToBits W i)
  | 0, _ => rfl
  | W + 1, i => by
      rw [PNP.CKSAPTimeEqPSPACETheorem.bitsOf, List.ofFn_succ, bitsOf_eq_listOfFn_natToBits W (i / 2)]
      congr 1
      · simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
      · congr 1; ext j
        simp only [natToBits, Fin.val_succ, Nat.testBit_succ]

/-- Exact integer decoding equivalence between CKS's `bitsVal` and BCP83's `bitsToNat`. -/
theorem bitsVal_listOfFn_eq_bitsToNat :
    ∀ {W : ℕ} (v : Fin W → Bool),
      PNP.CKSAPTimeEqPSPACETheorem.bitsVal (List.ofFn v) = bitsToNat v
  | 0, _ => rfl
  | W + 1, v => by
      rw [List.ofFn_succ, PNP.CKSAPTimeEqPSPACETheorem.bitsVal,
        bitsVal_listOfFn_eq_bitsToNat (fun j : Fin W => v j.succ)]
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      have hsum : ∑ i : Fin W, (v i.succ).toNat * (2 * 2 ^ i.1) =
          2 * ∑ i : Fin W, (v i.succ).toNat * 2 ^ i.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      cases v 0 <;> simp

/-- **Bridge 3 (`bcp83_cks_parallel_depth_bridge`):** Pairs the exact CKS/BCP83 binary-encoding
isomorphism with CKS's `O(W²)`-depth Savitch alternating reachability and `APTIME`/`PSPACE`
simulation chain alongside BCP83's `O(log² n)`-depth `RL ⊆ BPL ⊆ PL ⊆ NC²` theorem and
`O(log² m)`-depth well-endowed characteristic-polynomial / determinant / adjugate circuits. -/
theorem bcp83_cks_parallel_depth_bridge :
    (∀ W i, PNP.CKSAPTimeEqPSPACETheorem.bitsOf W i = List.ofFn (natToBits W i)) ∧
    (∀ {W : ℕ} (v : Fin W → Bool),
      PNP.CKSAPTimeEqPSPACETheorem.bitsVal (List.ofFn v) = bitsToNat v) ∧
    (∀ L, InL L → InRL L) ∧
    (∀ L, InRL L → InBPL L) ∧
    (∀ L, InBPL L → InPL L) ∧
    (∀ L, InPL L → InNC2 L) ∧
    (∀ (m : ℕ),
      (parCharPolyCirc ℚ m).depth ≤
        (2 ^ Nat.clog 2 (Nat.log 2 m + 1) + Nat.clog 2 (Nat.log 2 m + 1)) * (Nat.clog 2 m + 1) +
          Nat.clog 2 m + 2 +
          (Nat.clog 2 (m + 1) + Nat.clog 2 (Nat.clog 2 (m + 1))) * (Nat.clog 2 (m + 1) + 1)) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) :=
  ⟨bitsOf_eq_listOfFn_natToBits,
   fun v => bitsVal_listOfFn_eq_bitsToNat v,
   bcp83_rl_bpl_pl_in_nc2.1,
   bcp83_rl_bpl_pl_in_nc2.2.1,
   bcp83_rl_bpl_pl_in_nc2.2.2.1,
   bcp83_rl_bpl_pl_in_nc2.2.2.2,
   fun m => (depth_parCharPoly_det_adjugate_le ℚ m).1,
   fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩

/-! ## Section 4: Self-Reducible PSPACE (`PNP.SelfReduciblePSPACE`) Bridge -/

/-- **Bridge 4 (`bcp83_selfReduciblePSPACE_bridge`):** Pairs `QBF` local Bellman self-reducibility
and canonical encoding (`PNP.SelfReduciblePSPACE`) with BCP83's `RL ⊆ BPL ⊆ PL ⊆ NC²` inclusion,
finite-word `QBF` prefix compilation into `InNC2`, and the exponential-horizon integer bit-length
blowup sharpness witness (`exp_horizon_bit_length_blowup`). -/
theorem bcp83_selfReduciblePSPACE_bridge (sampleQBFs : List (List Bool)) :
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    InNC2 (PNP.FiniteAutomata.decideWord
      (sampleQBFs.filter PNP.SelfReduciblePSPACE.qbfWord)) ∧
    (∀ n : ℕ,
      Nat.log 2 ((natTransMat alwaysAcceptMachine ^ (2 ^ n))
        alwaysAcceptMachine.start alwaysAcceptMachine.accept) = 2 ^ n ∧
      |(intAbsorbingSystemMat alwaysAcceptMachine).det| ≤ 4 ^ 2) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
   (finiteAutomata_decideWord_inNC2 _).1,
   fun n => ⟨(exp_horizon_bit_length_blowup n).2.1, (exp_horizon_bit_length_blowup n).2.2⟩⟩

/-! ## Section 5: Grand Barrier Synthesis & Master BCP83 Atlas -/

/-- **Master BCP83 Grand Atlas (`bcp83_grand_atlas`):**
Unites all three Borodin–Cook–Pippenger (1983) flagship theorems with the five repository
bridges (`FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`,
`SelfReduciblePSPACE`, and the non-wrapper constructive separations and four-barrier synthesis of
`GrandBarrierSynthesis`):
1. `InL ⊆ InRL ⊆ InBPL ⊆ InPL ⊆ InNC2` (`bcp83_rl_bpl_pl_in_nc2`) and `FiniteAutomata → InNC2`;
2. Characteristic-zero `WellEndowedRing` `O(log² m)`-depth parallel `CharPoly`, `Det`, `Adjugate`,
   and exact linear-system inversion (`wellEndowed_matInv_linSolve`);
3. Exponential-horizon bit-length blowup sharpness (`exp_horizon_bit_length_blowup`) and
   kernel-checked 3-state and 4-state gambler's ruin witnesses (`threeStateCoin_witness`,
   `gamblerRuin4_witness`);
4. Constructive active-variable SAT equivalence, Shannon non-uniform lower bound
   `¬InPPoly diagonalHardLang`, and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`). -/
theorem bcp83_grand_atlas [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) BCP83 Flagship Theorem 1 (`InL ⊆ InRL ⊆ InBPL ⊆ InPL ⊆ InNC2`) + FiniteAutomata bridge:
    ((∀ L, InL L → InRL L) ∧
      (∀ L, InRL L → InBPL L) ∧
      (∀ L, InBPL L → InPL L) ∧
      (∀ L, InPL L → InNC2 L) ∧
      (∀ words : List (List Bool), InNC2 (PNP.FiniteAutomata.decideWord words))) ∧
    -- (2) BCP83 Flagship Theorem 2 (Well-Endowed `ℚ` `O(log² m)`-depth `CharPoly`/`Det`/`Adjugate`/inv):
    ((∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ),
        (parDetCirc ℚ m).eval (matToVec A) 0 = A.det) ∧
      (∀ {m : ℕ} (_hm : 1 ≤ m) (A : Matrix (Fin m) (Fin m) ℚ) (b : Fin m → ℚ), A.det ≠ 0 →
        A⁻¹ = ((parDetCirc ℚ m).eval (matToVec A) 0)⁻¹ •
          vecToMat ((parAdjugateCirc ℚ m).eval (matToVec A)) ∧
        A *ᵥ ((((parDetCirc ℚ m).eval (matToVec A) 0)⁻¹ •
          vecToMat ((parAdjugateCirc ℚ m).eval (matToVec A))) *ᵥ b) = b) ∧
      (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ),
        ((Aᵀ * A) ^ 2) *ᵥ v = 0 ↔ A *ᵥ v = 0)) ∧
    -- (3) BCP83 Flagship Theorem 3 (Sharpness + 3-state & 4-state kernel-checked witnesses):
    ((∀ n : ℕ,
        Nat.log 2 ((natTransMat alwaysAcceptMachine ^ (2 ^ n))
          alwaysAcceptMachine.start alwaysAcceptMachine.accept) = 2 ^ n ∧
        |(intAbsorbingSystemMat alwaysAcceptMachine).det| ≤ 4 ^ 2) ∧
      (compileProbMachineCirc threeStateInputMachine 2).evalFast (fun _ => false) 0 = true ∧
      (absorbingSystemMat gamblerRuin4Machine).det = 3 / 4 ∧
      (absorbingSystemMat gamblerRuin4Machine)⁻¹ *ᵥ absorbingRhs gamblerRuin4Machine =
        ![1 / 3, 2 / 3, 1, 0]) ∧
    -- (4) Repository-wide constructive separations & four-barrier synthesis (strictly non-wrapper):
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ (S : ℕ → ℕ), (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hcon := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨bcp83_rl_bpl_pl_in_nc2.1, bcp83_rl_bpl_pl_in_nc2.2.1,
      bcp83_rl_bpl_pl_in_nc2.2.2.1, bcp83_rl_bpl_pl_in_nc2.2.2.2,
      fun words => (finiteAutomata_decideWord_inNC2 words).1⟩,
    ⟨fun A => eval_parDetCirc A,
      fun hm A b hdet => wellEndowed_matInv_linSolve hm A b hdet,
      fun A v => gram_sq_ker_eq_ker A v⟩,
    ⟨fun n => ⟨(exp_horizon_bit_length_blowup n).2.1, (exp_horizon_bit_length_blowup n).2.2⟩,
      threeStateCoin_witness.2.2.2,
      gamblerRuin4_witness.2.2.2.2.1,
      gamblerRuin4_witness.2.2.2.2.2⟩,
    ⟨hcon.1, hcon.2.1, fun S hS => (hbar.2.1.2 S hS).1⟩⟩

end PNP.ParallelProbLogSpaceBCP83Atlas
