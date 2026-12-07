/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Computability.DFA
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.ZMod.Basic
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SelfReduciblePSPACE
import PNP.SS11IdealMatchingCore
import PNP.SS11PolynomialTimePITAndSharpnessTheorem
import PNP.SS11SpanningProcedureCore

/-!
# Saxena–Seshadhri (2011) Ideal-Matching & Depth-3 Rank-Bound Atlas
(`IdealRankBoundSaxenaSeshadhri11Atlas`)

This atlas module unifies the complete Lean 4 formalization of Nitin Saxena and C. Seshadhri,
*"An Almost Optimal Rank Bound for Depth-3 Identities"*, *SIAM Journal on Computing*,
Vol. 40, Issue 1, pp. 200–224 (2011), `doi:10.1137/090770679` (*CCC '09*, pp. 137–148,
`doi:10.1109/ccc.2009.20`), and bridges it to five live public modules of the `PNP` library:

1. **Finite-Automata Compilation (`PNP.FiniteAutomata`):** Compiles the finite non-vanishing
   boolean evaluation slice of any `ΣΠΣ(k, d)` circuit over `ZMod 2` into an explicit DFA via
   `PNP.FiniteAutomata.compile`, proving exact acceptance equivalence, decidability via
   `decideWord`, regularity via `list_language_regular`, and emptiness on the sharp `Ω(log d)`
   zero-circuit family `f2LowerBoundCircuit`.
2. **Computable Peano Proof Verification (`PNP.ComputablePeanoProof`):** Connects computable
   `ZMod 2` depth-3 circuit evaluation (`evalCircuitF2`) and the sharp rank bounds with primitive-
   recursive Peano proof checking (`checkProofPeanoNat`, `primrecPred_proof_peano`).
3. **Alternation & Bounded-Space Verification (`PNP.CKSAPTimeEqPSPACETheorem`):** Instantiates
   the quantifier-block alternating machine `sigmaATM` and bounded-stack evaluator `sigma_in_dspace`
   on depth-3 non-vanishing over `(ZMod 2)^n`, proving exact equivalence at stack depth `≤ n + 1`.
4. **Oracle Self-Reducibility Contrast (`PNP.SelfReduciblePSPACE`):** Pairs the uniform,
   field-independent `O(k³ log d)` algebraic rank collapse and explicit black-box hitting sets with
   the unconditional non-existence of uniform `QBF`-collapsing oracle solvers
   (`no_uniform_qbf_collapsing_solver`).
5. **Grand Barrier & Escape-Route Placement (`PNP.GrandBarrierSynthesis`):** Unites all three
   Saxena–Seshadhri (2011) flagship theorems and the exact `k = 3` sharp bound with the constructive
   active-variable SAT / Shannon non-uniform core and the four-barrier synthesis
   (`four_barrier_and_escape_route_synthesis`).

## Honest Scope Notes

- **Rank Bound & Hitting-Set Exponent:** The main theorem proved in `PNP.SS11SpanningProcedureCore`
  and `PNP.SS11PolynomialTimePITAndSharpnessTheorem` establishes
  `circuitRank C ≤ (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2) ≤ k ^ 3 * (Nat.log 2 d + 1)`
  over every field `𝔽`, together with the sharp `k = 3` bound `circuitRank C ≤ Nat.log 2 d + 2`
  and matching `Ω(log d)` lower bound over `ZMod 2`. Combining the `O(k³ log d)` rank bound with
  rank-preserving projection yields deterministic black-box hitting sets of cardinality at most
  `(d * m * n + 1) * (d + 1) ^ m` with `m = k ^ 3 * (Nat.log 2 d + 1) + 1`, i.e.,
  quasipolynomial `(n · d) · (d + 1) ^ (O(k³ log d))` for constant `k` — exponentially tighter in
  both `k` and `log d` than Dvir–Shpilka's `(d + 1) ^ (2 ^ (O(k²)) · (log d) ^ (k - 2))`.
- **Subsequent `d ^ (O(k²))` Refinement:** Removing the final `log d` factor from the hitting-set
  exponent (and tightening the rank bound to `O(k² log d)` over arbitrary fields, yielding
  `d ^ (O(k²))` black-box PIT) uses the separate Chinese-remaindering ideal construction of Saxena
  and Seshadhri (2012, *SIAM J. Comput.* 41(5):1285–1298, `doi:10.1137/10848232`), which is
  outside the scope of the 2011 paper formalized here.
- **Finite-Field Size Requirement for Black-Box Evaluation:** As in all Schwarz–Zippel / grid
  black-box PIT reductions, the evaluation grids `S_t, S_y ⊆ 𝔽` require `d * m * n < S_t.card` and
  `d < S_y.card`, which holds directly over infinite fields or sufficiently large extension fields
  `𝔽_{q^s}` (small base fields such as `ZMod 2` are handled via extension fields when evaluating
  black-box hitting sets, while the algebraic rank bound itself holds unconditionally over every
  field including `ZMod 2`).
-/

set_option autoImplicit false

namespace PNP.SS11.Atlas

open scoped BigOperators
open MvPolynomial
open PNP.SS11

/-! ## Section 1: Computable `ZMod 2` Evaluation & `PNP.FiniteAutomata` Compilation Bridge -/

section FiniteAutomataBridge

/-- Convert a Boolean word `w : List Bool` into a vector in `Fin n → ZMod 2` by reading each
coordinate `i < n` as `1` for `true` and `0` for `false` (defaulting to `0` out of bounds). -/
def bitVecOfWord (n : Nat) (w : List Bool) : Fin n → ZMod 2 :=
  fun i => if w.getD i.1 false then 1 else 0

/-- Convert a vector `x : Fin n → ZMod 2` into its canonical length-`n` Boolean word. -/
def wordOfBitVec {n : Nat} (x : Fin n → ZMod 2) : List Bool :=
  (List.finRange n).map (fun i => decide (x i = 1))

/-- Length of `wordOfBitVec x` is `n`. -/
theorem wordOfBitVec_length {n : Nat} (x : Fin n → ZMod 2) :
    (wordOfBitVec x).length = n := by
  simp [wordOfBitVec]

/-- Round-trip identity: `bitVecOfWord n (wordOfBitVec x) = x`. -/
theorem bitVecOfWord_wordOfBitVec {n : Nat} (x : Fin n → ZMod 2) :
    bitVecOfWord n (wordOfBitVec x) = x := by
  funext i
  have hlt : i.1 < (wordOfBitVec x).length := by simp [wordOfBitVec]
  have hget : (wordOfBitVec x).getD i.1 false = decide (x i = 1) := by
    rw [List.getD_eq_getElem _ _ hlt]
    simp [wordOfBitVec]
  simp only [bitVecOfWord, hget]
  have h01 : ∀ a : ZMod 2, (if decide (a = 1) = true then (1 : ZMod 2) else 0) = a := by decide
  exact h01 (x i)

/-- Round-trip identity on length-`n` words: `wordOfBitVec (bitVecOfWord n w) = w`. -/
theorem wordOfBitVec_bitVecOfWord {n : Nat} (w : List Bool) (hw : w.length = n) :
    wordOfBitVec (bitVecOfWord n w) = w := by
  apply List.ext_getElem
  · simp [wordOfBitVec, hw]
  · intro i h1 h2
    have hget : w.getD i false = w[i] := List.getD_eq_getElem w false h2
    simp only [wordOfBitVec, bitVecOfWord, List.getElem_map, List.getElem_finRange, Fin.val_cast,
      hget]
    cases w[i] <;> decide

/-- Explicit list of all `2 ^ n` Boolean words of length `n`. -/
def allBitWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allBitWords n
    prev.map (fun w => false :: w) ++ prev.map (fun w => true :: w)

/-- Membership characterization: `w ∈ allBitWords n ↔ w.length = n`. -/
theorem mem_allBitWords_iff (n : Nat) (w : List Bool) :
    w ∈ allBitWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allBitWords, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allBitWords, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp [(ih u).mp hu]
      · simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b rest =>
        have hrest : rest ∈ allBitWords n := (ih rest).mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨rest, hrest, rfl⟩
        · exact Or.inr ⟨rest, hrest, rfl⟩

/-- Direct computable evaluation of a linear form `v : Fin n → ZMod 2` at `x : Fin n → ZMod 2`. -/
def evalLinF2 {n : Nat} (v x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, v i * x i

/-- Direct computable evaluation of a `ProdGate (ZMod 2) n d` at `x : Fin n → ZMod 2`. -/
def evalGateF2 {n d : Nat} (T : ProdGate (ZMod 2) n d) (x : Fin n → ZMod 2) : ZMod 2 :=
  T.coeff * (T.factors.map (fun v => evalLinF2 v x)).prod

/-- Direct computable evaluation of an `SPSCircuit (ZMod 2) n k d` at `x : Fin n → ZMod 2`. -/
def evalCircuitF2 {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, evalGateF2 (C i) x

/-- `evalLinF2 v x` agrees with algebraic evaluation `MvPolynomial.eval x (linForm v)`. -/
theorem evalLinF2_eq_eval {n : Nat} (v x : Fin n → ZMod 2) :
    evalLinF2 v x = MvPolynomial.eval x (linForm v) := by
  simp [evalLinF2, linForm, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- `evalGateF2 T x` agrees with algebraic evaluation `MvPolynomial.eval x (evalGate T)`. -/
theorem evalGateF2_eq_eval {n d : Nat} (T : ProdGate (ZMod 2) n d) (x : Fin n → ZMod 2) :
    evalGateF2 T x = MvPolynomial.eval x (evalGate T) := by
  simp only [evalGateF2, evalGate, map_mul, MvPolynomial.eval_C]
  congr 1
  generalize T.factors = L
  induction L with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [evalLinF2_eq_eval, ih]

/-- `evalCircuitF2 C x` agrees with algebraic evaluation `MvPolynomial.eval x (evalPoly C)`. -/
theorem evalCircuitF2_eq_eval {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d)
    (x : Fin n → ZMod 2) :
    evalCircuitF2 C x = MvPolynomial.eval x (evalPoly C) := by
  simp only [evalCircuitF2, evalPoly, map_sum]
  exact Finset.sum_congr rfl fun i _ => evalGateF2_eq_eval (C i) x

/-- Finite list of all length-`n` Boolean words on which `C` evaluates to a nonzero value in
`ZMod 2`. -/
def nonzeroSliceWords {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d) : List (List Bool) :=
  (allBitWords n).filter (fun w => decide (evalCircuitF2 C (bitVecOfWord n w) ≠ 0))

/-- Membership characterization of `nonzeroSliceWords C`. -/
theorem mem_nonzeroSliceWords_iff {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d)
    (w : List Bool) :
    w ∈ nonzeroSliceWords C ↔
      w.length = n ∧ MvPolynomial.eval (bitVecOfWord n w) (evalPoly C) ≠ 0 := by
  simp only [nonzeroSliceWords, List.mem_filter, mem_allBitWords_iff, decide_eq_true_eq,
    evalCircuitF2_eq_eval]

/-- The explicit finite-state automaton recognizing the non-vanishing Boolean slice of `C`,
compiled via `PNP.FiniteAutomata.compile`. -/
def nonzeroSliceDFA {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d) :
    DFA Bool (PNP.FiniteAutomata.ListState (nonzeroSliceWords C)) :=
  PNP.FiniteAutomata.compile (nonzeroSliceWords C)

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Exact acceptance equivalence, executable DFA decision
soundness, and `Language.IsRegular` certificate for the non-vanishing Boolean slice of any
`ΣΠΣ(k, d)` circuit `C` over `ZMod 2`. -/
theorem ss11_finiteAutomata_bridge {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d) :
    (∀ w : List Bool,
      w ∈ (nonzeroSliceDFA C).accepts ↔
        w.length = n ∧ MvPolynomial.eval (bitVecOfWord n w) (evalPoly C) ≠ 0) ∧
    (∀ w : List Bool,
      PNP.FiniteAutomata.decideWord (nonzeroSliceWords C) w = true ↔
        w.length = n ∧ MvPolynomial.eval (bitVecOfWord n w) (evalPoly C) ≠ 0) ∧
    Language.IsRegular
      ({w : List Bool | w.length = n ∧
        MvPolynomial.eval (bitVecOfWord n w) (evalPoly C) ≠ 0} : Language Bool) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    exact (PNP.FiniteAutomata.compile_accepts (nonzeroSliceWords C) w).trans
      (mem_nonzeroSliceWords_iff C w)
  · intro w
    exact (PNP.FiniteAutomata.decideWord_iff (nonzeroSliceWords C) w).trans
      (mem_nonzeroSliceWords_iff C w)
  · have hset :
        ({w : List Bool | w.length = n ∧
          MvPolynomial.eval (bitVecOfWord n w) (evalPoly C) ≠ 0} : Language Bool) =
        ({w : List Bool | w ∈ nonzeroSliceWords C} : Language Bool) := by
      ext w
      exact (mem_nonzeroSliceWords_iff C w).symm
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular (nonzeroSliceWords C)

/-- For every `r ≥ 2`, the compiled DFA for the sharp `Ω(log d)` zero-circuit family
`f2LowerBoundCircuit r hr` has empty support list and accepts no word. -/
theorem f2LowerBoundCircuit_nonzeroSliceDFA_empty (r : Nat) (hr : 2 ≤ r) :
    nonzeroSliceWords (f2LowerBoundCircuit r hr) = [] ∧
    ∀ w : List Bool, w ∉ (nonzeroSliceDFA (f2LowerBoundCircuit r hr)).accepts := by
  have hzero : evalPoly (f2LowerBoundCircuit r hr) = 0 :=
    (ss11_rank_omega_log_d_lower_bound r hr).1
  have hnil : nonzeroSliceWords (f2LowerBoundCircuit r hr) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro w hw
    have h := ((mem_nonzeroSliceWords_iff _ w).mp hw).2
    rw [hzero, map_zero] at h
    exact h rfl
  refine ⟨hnil, fun w hw => ?_⟩
  have h := ((ss11_finiteAutomata_bridge (f2LowerBoundCircuit r hr)).1 w).mp hw
  rw [hzero, map_zero] at h
  exact h.2 rfl

/-- Concrete nonzero `ΣΠΣ(2, 2)` circuit over `ZMod 2` computing `x₀ * x₁ + x₀ * (x₀ + x₁) = x₀²`. -/
def concreteNonzeroF2Circuit : SPSCircuit (ZMod 2) 2 2 2 :=
  fun i =>
    match i with
    | ⟨0, _⟩ =>
      { coeff := 1
        factors := [![1, 0], ![0, 1]]
        factors_len_le := by decide
        factors_ne_zero := by
          intro v hv h0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact absurd (congrFun h0 0) (by decide)
          · exact absurd (congrFun h0 1) (by decide) }
    | ⟨1, _⟩ =>
      { coeff := 1
        factors := [![1, 0], ![1, 1]]
        factors_len_le := by decide
        factors_ne_zero := by
          intro v hv h0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact absurd (congrFun h0 0) (by decide)
          · exact absurd (congrFun h0 0) (by decide) }

/-- **Kernel-Checked DFA Witness (`decide`):** The compiled DFA decider `decideWord` for
`concreteNonzeroF2Circuit` accepts `[true, false]` and `[true, true]`, and rejects
`[false, false]` and `[false, true]`. -/
theorem witness_compiled_dfa_decides_concrete_f2_circuit :
    PNP.FiniteAutomata.decideWord (nonzeroSliceWords concreteNonzeroF2Circuit) [true, false] = true ∧
    PNP.FiniteAutomata.decideWord (nonzeroSliceWords concreteNonzeroF2Circuit) [true, true] = true ∧
    PNP.FiniteAutomata.decideWord (nonzeroSliceWords concreteNonzeroF2Circuit) [false, false] = false ∧
    PNP.FiniteAutomata.decideWord (nonzeroSliceWords concreteNonzeroF2Circuit) [false, true] = false := by
  decide

end FiniteAutomataBridge

/-! ## Section 2: `PNP.ComputablePeanoProof` Bridge -/

section ComputablePeanoBridge

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):** Connects computable `ZMod 2` evaluation of
depth-3 circuits and the Saxena–Seshadhri rank bounds with the primitive-recursive Peano proof
checker `checkProofPeanoNat` and `primrecPred_proof_peano`. -/
theorem ss11_computablePeanoProof_bridge :
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
          (V := Nat) FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        (V := Nat) FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    (∀ {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d),
      IsZero C → ∀ x : Fin n → ZMod 2, evalCircuitF2 C x = 0) ∧
    (∀ (r : Nat) (hr : 2 ≤ r),
      circuitRank (f2LowerBoundCircuit r hr) = Nat.log 2 (2 ^ (r - 2)) + 2 ∧
      ∀ x : Fin r → ZMod 2, evalCircuitF2 (f2LowerBoundCircuit r hr) x = 0) := by
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.primrecPred_proof_peano, ?_, ?_⟩
  · intro n k d C hzero x
    rw [evalCircuitF2_eq_eval, hzero, map_zero]
  · intro r hr
    have hlb := ss11_rank_omega_log_d_lower_bound r hr
    refine ⟨hlb.2.2.2.2, fun x => ?_⟩
    rw [evalCircuitF2_eq_eval, hlb.1, map_zero]

end ComputablePeanoBridge

/-! ## Section 3: `PNP.CKSAPTimeEqPSPACETheorem` Alternation / `DSPACE` Bridge -/

section CKSBridge

/-- Single-block existential verifier for `PNP.CKSAPTimeEqPSPACETheorem.sigmaATM`: checks whether
the guessed `n`-bit assignment `ys.headD []` causes `C` to evaluate to a nonzero value in `ZMod 2`. -/
def ss11ExistVerifier {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d) : List (List Bool) → Bool
  | [x] => decide (evalCircuitF2 C (bitVecOfWord n x) ≠ 0)
  | _ => false

/-- Exact characterization of the 1-block existential `QPred` predicate for `ss11ExistVerifier C`. -/
theorem ss11_qpred_iff_exists_nonvanishing {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d) :
    PNP.CKSAPTimeEqPSPACETheorem.QPred n (ss11ExistVerifier C) 1 true [] ↔
      ∃ x : Fin n → ZMod 2, MvPolynomial.eval x (evalPoly C) ≠ 0 := by
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, ss11ExistVerifier,
    decide_eq_true_eq, evalCircuitF2_eq_eval]
  constructor
  · rintro ⟨w, _, hne⟩
    exact ⟨bitVecOfWord n w, hne⟩
  · rintro ⟨x, hne⟩
    refine ⟨wordOfBitVec x, wordOfBitVec_length x, ?_⟩
    rwa [bitVecOfWord_wordOfBitVec]

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** The 1-block existential alternating machine
`sigmaATM n (ss11ExistVerifier C)` and its bounded-stack DFS evaluator (`sigma_in_dspace`) decide
whether `C` is non-vanishing on `(ZMod 2)^n` using stack depth at most `n + 1` and binary branch
indices `< 2`; in particular, every sharp lower-bound circuit `f2LowerBoundCircuit r hr` is
rejected by `dfsEval`. -/
theorem ss11_cks_dspace_bridge {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d) :
    ((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM n (ss11ExistVerifier C)).eval (1 * (n + 1))
        ⟨1, true, [], []⟩ = true ↔
      ∃ x : Fin n → ZMod 2, MvPolynomial.eval x (evalPoly C) ≠ 0) ∧
    (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM n (ss11ExistVerifier C))
        ⟨1, true, [], []⟩ (1 * (n + 1)) [] = true ↔
      ∃ x : Fin n → ZMod 2, MvPolynomial.eval x (evalPoly C) ≠ 0) ∧
    (∀ t' q,
      PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM n (ss11ExistVerifier C))
        ⟨1, true, [], []⟩ (1 * (n + 1)) [] t' q →
      q.length ≤ 1 * (n + 1) ∧ ∀ i ∈ q, i < 2) := by
  have h1 := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval n (ss11ExistVerifier C) 1 true []
  have h2 := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace n (ss11ExistVerifier C) 1 true
  have hq := ss11_qpred_iff_exists_nonvanishing C
  exact ⟨h1.trans hq, h2.1.trans hq, h2.2⟩

/-- Corollary: `dfsEval` rejects every sharp `Ω(log d)` zero circuit `f2LowerBoundCircuit r hr`. -/
theorem f2LowerBoundCircuit_cks_dfsEval_false (r : Nat) (hr : 2 ≤ r) :
    PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM r (ss11ExistVerifier (f2LowerBoundCircuit r hr)))
      ⟨1, true, [], []⟩ (1 * (r + 1)) [] = false := by
  have hiff := (ss11_cks_dspace_bridge (f2LowerBoundCircuit r hr)).2.1
  have hzero := (ss11_rank_omega_log_d_lower_bound r hr).1
  cases h : PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
      (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM r (ss11ExistVerifier (f2LowerBoundCircuit r hr)))
      ⟨1, true, [], []⟩ (1 * (r + 1)) [] with
  | false => rfl
  | true =>
    obtain ⟨x, hx⟩ := hiff.mp h
    rw [hzero, map_zero] at hx
    exact absurd rfl hx

end CKSBridge

/-! ## Section 4: `PNP.SelfReduciblePSPACE` Uniform-Collapse Contrast Bridge -/

section SelfReduciblePSPACEBridge

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts the uniform, field-independent algebraic
rank collapse of bounded-top-fanin depth-3 identities (`ss11_depth3_almost_optimal_rank_bound`)
with the unconditional non-existence of uniform `QBF`-collapsing oracle solvers
(`no_uniform_qbf_collapsing_solver`), pairing `testOracleQBF_wellFormed` and `testOracleQBF_sat`. -/
theorem ss11_selfReduciblePSPACE_bridge :
    -- (1) Uniform field-independent depth-3 rank collapse:
    (∀ {𝔽 : Type} [Field 𝔽] {n k d : Nat} (C : SPSCircuit 𝔽 n k d),
      2 ≤ k → IsZero C → IsSimple C → IsMinimal C →
        circuitRank C ≤ ss11RankBound k d) ∧
    -- (2) Well-formedness and oracle-block satisfaction of `testOracleQBF`:
    (∀ n : Nat, (PNP.SelfReduciblePSPACE.testOracleQBF n).WellFormed) ∧
    (∀ (A : PNP.SATCertificate.Word → Bool) (n : Nat),
      PNP.SelfReduciblePSPACE.OracleQBF.Sat A
        (PNP.SelfReduciblePSPACE.encodeOracleQBF (PNP.SelfReduciblePSPACE.testOracleQBF n)) ↔
      PNP.FreshBlock.BlockTrue A n) ∧
    -- (3) Unconditional refutation of uniform `QBF`-collapsing oracle solvers:
    ¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x) :=
  ⟨fun C hk hz hs hm => (ss11_depth3_almost_optimal_rank_bound C hk hz hs hm).2,
   PNP.SelfReduciblePSPACE.testOracleQBF_wellFormed,
   PNP.SelfReduciblePSPACE.testOracleQBF_sat,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

end SelfReduciblePSPACEBridge

/-! ## Section 5: Grand Atlas Synthesis (`PNP.GrandBarrierSynthesis`) -/

section GrandAtlas

/-- **Grand Atlas Synthesis (`ss11_grand_atlas_synthesis`):**
Unites the complete Saxena–Seshadhri (2011) formalization with the live `PNP` architecture:
1. Flagship Theorem 1 (`O(k³ log d)` rank bound + exact `k = 3` sharp bound + quantitative
   separation over Dvir–Shpilka 2007);
2. Flagship Theorem 2 (explicit rank-preserving projection and black-box hitting set of size
   `≤ S_t.card * S_y.card ^ (ss11RankBound k d + 1)` over arbitrary fields);
3. Flagship Theorem 3 (sharp `Ω(log d)` lower bound over `ZMod 2` matching the `k = 3` upper bound
   to the exact additive constant `+ 2`);
4. All four structural bridges (`PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`,
   `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`);
5. Constructive choice-free SAT & Shannon non-uniform separation plus the four-barrier synthesis
   from `PNP.GrandBarrierSynthesis`. -/
theorem ss11_grand_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 + sharp `k = 3` bound + quantitative separation over Dvir–Shpilka:
    ((∀ {𝔽 : Type} [Field 𝔽] {n k d : Nat} (C : SPSCircuit 𝔽 n k d),
        2 ≤ k → IsZero C → IsSimple C → IsMinimal C →
          circuitRank C ≤ (k - 2) * (k * (k - 1) / 2) * (Nat.log 2 d + 2) ∧
          circuitRank C ≤ ss11RankBound k d) ∧
     (∀ {𝔽 : Type} [Field 𝔽] {n d : Nat} (C : SPSCircuit 𝔽 n 3 d),
        IsZero C → IsSimple C → IsMinimal C →
          circuitRank C ≤ Nat.log 2 d + 2) ∧
     (∀ k d : Nat, 4 ≤ k → 1 ≤ d → ss11RankBound k d < ds07RankBound k d)) ∧
    -- (2) Flagship Theorem 2 (explicit black-box hitting set & cardinality bound):
    (∀ {𝔽 : Type} [Field 𝔽] {n k d : Nat} (C : SPSCircuit 𝔽 n k d),
      2 ≤ k → evalPoly C ≠ 0 →
      ∀ S_t S_y : Finset 𝔽,
        d * (ss11RankBound k d + 1) * n < S_t.card →
        d < S_y.card →
        (ss11HittingSet (ss11RankBound k d + 1) n S_t S_y).card ≤
          S_t.card * S_y.card ^ (ss11RankBound k d + 1) ∧
        ∃ x ∈ ss11HittingSet (ss11RankBound k d + 1) n S_t S_y,
          MvPolynomial.eval x (evalPoly C) ≠ 0) ∧
    -- (3) Flagship Theorem 3 (sharp `Ω(log d)` lower bound over `ZMod 2`):
    (∀ (r : Nat) (hr : 2 ≤ r),
      let C := f2LowerBoundCircuit r hr
      IsZero C ∧ IsSimple C ∧ IsMinimal C ∧
      circuitRank C = r ∧ circuitRank C = Nat.log 2 (2 ^ (r - 2)) + 2) ∧
    -- (4) Live `PNP` bridges (DFA compilation, Peano proof checking, CKS `DSPACE`, QBF contrast):
    ((∀ {n k d : Nat} (C : SPSCircuit (ZMod 2) n k d),
        Language.IsRegular
          ({w : List Bool | w.length = n ∧
            MvPolynomial.eval (bitVecOfWord n w) (evalPoly C) ≠ 0} : Language Bool)) ∧
     PrimrecPred (fun p : Nat × Nat =>
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
          (V := Nat) FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
     (∀ (r : Nat) (hr : 2 ≤ r),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM r (ss11ExistVerifier (f2LowerBoundCircuit r hr)))
          ⟨1, true, [], []⟩ (1 * (r + 1)) [] = false) ∧
     (¬ ∃ e : Nat, ∀ A : PNP.SATCertificate.Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : PNP.SATCertificate.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) ∧
    -- (5) Constructive SAT/Shannon separations & Razborov–Rudich natural-proofs barrier:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun C hk hz hs hm => ss11_depth3_almost_optimal_rank_bound C hk hz hs hm,
      fun C hz hs hm => ss11_rank_bound_k3_sharp C hz hs hm,
      ss11_exponentially_improves_ds07_in_k_and_logd.2.1⟩,
    fun C hk hnz S_t S_y hSt hSy =>
      ⟨ss11HittingSet_card_le _ _ S_t S_y,
       ss11_blackbox_quasipoly_depth3_pit C hk hnz S_t S_y hSt hSy⟩,
    fun r hr => ss11_rank_omega_log_d_lower_bound r hr,
    ⟨fun C => (ss11_finiteAutomata_bridge C).2.2,
     ss11_computablePeanoProof_bridge.2.1,
     f2LowerBoundCircuit_cks_dfsEval_false,
     ss11_selfReduciblePSPACE_bridge.2.2.2⟩,
    ⟨hcf.1, hcf.2.1, h4b.2.1.1⟩⟩

end GrandAtlas

end PNP.SS11.Atlas
