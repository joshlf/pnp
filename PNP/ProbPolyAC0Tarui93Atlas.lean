/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tarui93PHInBPCeqPAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Probabilistic Integer Polynomials, `AC⁰`, and `PH ⊆ BP·C=P` Atlas (Jun Tarui 1993)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Jun Tarui,
*"Probabilistic polynomials, `AC⁰` functions, and the polynomial-time hierarchy"*, *Theoretical
Computer Science* **113**(1):167–183 (May 1993), `doi:10.1016/0304-3975(93)90214-e`, together with
five genuine structural bridges to live public automata, computability, alternation,
self-reducibility, and barrier-synthesis modules:

1. **Valiant–Vazirani Scale Isolation & Exact `{0, 1}` Gadgets (`PNP.Tarui93ProbIntPolyCore`):**
   - Formal integer polynomials (`IntPolyExpr`, `ProbIntPoly`), exact coin-word counting
     (`allWords`, `wcount`), pure-counting pairwise-independent isolation (`isolation_card_bound`),
     concrete `GF(2)`-affine hash rows (`rowBit`, `hitRows`, `tarui93_vv_isolation_prob`,
     `tarui93_vv_amplified`), and Tarui's modular-free `{0, 1}`-valued probabilistic integer
     polynomials `taruiOrPoly` and `taruiAndPoly` (`tarui93_or_poly`, `tarui93_and_poly`).
2. **Depth-`d` `AC⁰` Composition, Sum-of-Squares Exact-Zero, & Multilinear Expansion
   (`PNP.Tarui93AC0CompositionAndExactZeroCore`):**
   - Concrete layered unbounded-fan-in `AC⁰` DAGs (`AC0Gate`, `AC0Layers`, `AC0Circuit`).
   - **Flagship Theorem 1 (`tarui93_ac0_prob_int_poly`):** exact `{0, 1}` probabilistic integer
     polynomials over `ℤ` for every depth-`d`, size-`s` `AC⁰` circuit at polylogarithmic degree
     `(6 * (Nat.log 2 (max n s) + 2) * (Nat.log 2 (s * E) + 1)) ^ d` and error `≤ 1 / E`.
   - **Flagship Theorem 2 (`tarui93_sum_of_squares_exact_zero`,
     `tarui93_onesided_sumSq_characterization`, `tarui93_or_sumSq_exact_zero`):** nonnegative
     sum-of-squares exact zero-testing over `ℤ`, plus multilinear expansion (`≤ (n + 1) ^ D`
     monomials, `tarui93_poly_monomial_expansion`) and exact Möbius inversion (`mobius_top_coeff`).
3. **`PH ⊆ BP·C=P`, `PH ⊆ BP·PP`, & Sharpness Witnesses
   (`PNP.Tarui93PHInBPCeqPAndSharpnessTheorem`):**
   - Purely syntactic, fuel-clocked two-tape bit-program model (`ClockedProg`, `runProg`,
     `runProg_eq_some_of_le`) defining concrete clocked complexity classes `InP`, `InNP`,
     `InSigmaP k`, `InGapP`, `InCeqP`, `InPP`, and `InBP`.
   - **Flagship Theorem 3 (`tarui93_ph_subset_bp_ceqp`, `ceqp_subset_pp`,
     `tarui93_ph_subset_bp_pp`):** `PH ⊆ BP·C=P` and `PH ⊆ BP·PP` via clocked `GapP` compilation
     of Tarui's depth-`k` integer polynomials (`compileQuantGap`).
   - **Flagship Theorem 4 (`det_int_poly_or_degree_ge_m`, `non_isolation_collapse_sharpness`,
     `tarui93_vv_m4_M8_decide`, `tarui93_or_m3_decide`):** exact `≥ m` deterministic degree lower
     bound for `OR_m` over `ℤ`, collision collapse sharpness (`1 - 2 = -1 ≠ 0`), and kernel-checked
     `decide` witnesses for `m = 4, M = 8` (all 15 nonempty subsets) and `m = 3, r = 2`.
4. **Five Live Cross-Module Structural Bridges (this module):**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles any finite list of fixed-length binary words
     into a concrete depth-`2` DNF `AC0Circuit n` (`dnfAC0OfWords`) agreeing identically with
     `PNP.FiniteAutomata.decideWord`, transferring Tarui's `{0, 1}` probabilistic integer
     polynomial representation directly to compiled finite-word DFAs.
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano proof checking
     (`primrecRel_proof_peano`, `primrecPred_badCode`) with effective Tarui `OR` polynomials,
     `AC⁰` compilation, sum-of-squares exact-zero characterization, and `PH ⊆ BP·C=P`.
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Direct `QPred ↔ taruiQuantPoly` Unification):**
     Proves exact logical equivalence between CKS's `k`-block alternating predicate
     `QPred m V k ex []` and `evalQuant ex k m` (`qPred_iff_evalQuant`), directly uniting
     `dfsEval (sigmaATM m V)` with `taruiQuantPoly_quarter_err` and `tarui93_ph_subset_bp_ceqp`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `passesQBFLocalTests_iff_correct` and
     `qbfWord_primrec` with `PH ⊆ BP·C=P ⊆ BP·PP` and `C=P ⊆ PP`.
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Tarui (1993) theory and live
     bridges with `unconditional_constructive_separations_choice_free` and the
     consistency-conditional `four_barrier_and_escape_route_synthesis`.

## Honest Scope Notes & Comparison with Toda (1991) and Beigel–Tarui (1994)

- **Concrete clocked model:** `InP`, `InNP`, `InSigmaP k`, `InGapP`, `InCeqP`, and `InPP` are
  formalized over the concrete, purely syntactic, fuel-decrementing two-tape bit-program model
  `ClockedProg` rather than single-tape Turing-machine transition tables; every polynomial time and
  nondeterministic path-length bound is verified explicitly by `costProg` and `runProg_eq_some_of_le`.
- **Tarui (1993) vs. Toda (1991) vs. Beigel–Tarui (1994):**
  - *Toda (1991)* proves `PH ⊆ BP·⊕P` (using Valiant–Vazirani isolation modulo `2`) and then
    amplifies the modulus `2 ↦ 2^k` via `3x^2 - 2x^3` to reach `PH ⊆ P^#P`.
  - *Tarui (1993)* (formalized here) eliminates modular arithmetic completely by taking the exact
    integer product `1 - ∏ (1 - L)` over `ℤ`: unique isolation (`L = 1`) annihilates the product
    identically to `0`, yielding exact `{0, 1}` values over `ℤ` for `AC⁰`, a nonnegative
    sum-of-squares zero test, and the direct structural collapse `PH ⊆ BP·C=P` (hence `PH ⊆ BP·PP`)
    without modulus-amplifying polynomials.
  - *Beigel–Tarui (1994)* extends Toda's modulus-amplifying polynomials (at sharp linear degree
    `2k - 1`) together with prime-power Lucas representations to collapse `ACC⁰[m] ⊆ SYM⁺` for
    arbitrary composite moduli `m`.
- **Open separations:** Unrelativized separations such as `P ≠ NP`, `PH ≠ PSPACE`, and
  `PP ⊄ AC⁰` remain open and are not claimed here.
-/

set_option autoImplicit false

namespace PNP.ProbPolyAC0Tarui93Atlas

open PNP.Tarui93ProbIntPolyCore
open PNP.Tarui93AC0CompositionAndExactZeroCore
open PNP.Tarui93PHInBPCeqPAndSharpnessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.SelfReduciblePSPACE (evalQBF qbfWord BoundedQBFCandidate qbfLocalTest)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: `PNP.FiniteAutomata` — Finite-Word DFAs as Depth-2 DNF `AC⁰` & Tarui Polynomials -/

section FiniteAutomataBridge

/-- Conjunction gate matching a single fixed-length binary word `u` on `n` input bits. -/
def wordCubeGate (n : ℕ) (u : List Bool) : AC0Gate n where
  kind := .andGate
  inMask := fun _ => true
  negMask := fun i => !u.getD i.val false

/-- Concrete depth-`2` DNF `AC0Circuit n` recognizing a finite list `words` of length-`n` binary
words (`size = words.length + 1`, `depth = 2`). -/
def dnfAC0OfWords (n : ℕ) (words : List (List Bool)) : AC0Circuit n where
  depth := 2
  layers :=
    let layer1 : AC0Layers n 1 words.length :=
      AC0Layers.step AC0Layers.base fun j => wordCubeGate n (words.get j)
    AC0Layers.step layer1 fun _ =>
      { kind := .orGate, inMask := fun _ => true, negMask := fun _ => false }

/-- `wordCubeGate n u` evaluates to `true` on `x` iff `List.ofFn x = u` (when `u.length = n`). -/
theorem evalGate_wordCubeGate_iff {n : ℕ} (u : List Bool) (hu : u.length = n) (x : Fin n → Bool) :
    evalGate (wordCubeGate n u) x = true ↔ List.ofFn x = u := by
  rw [evalGate_and_iff (wordCubeGate n u) rfl x]
  constructor
  · intro hall
    apply List.ext_getElem (by simp [hu])
    intro i hi1 hi2
    have h := hall ⟨i, by simpa using hi1⟩
    simp only [gateLitVal, wordCubeGate, Bool.not_true, Bool.false_or] at h
    have hget : u.getD i false = u[i] := by
      simp [List.getD, List.getElem?_eq_getElem hi2]
    rw [hget] at h
    simp only [List.getElem_ofFn]
    cases hx : x ⟨i, by simpa using hi1⟩ <;> cases hui : u[i] <;> simp_all
  · intro heq i
    simp only [gateLitVal, wordCubeGate, Bool.not_true, Bool.false_or]
    have hget : u.getD i.val false = x i := by
      rw [← heq]
      simp [List.getD]
    rw [hget]
    cases x i <;> rfl

/-- **Exact DFA-to-`AC⁰` Compilation (`eval_dnfAC0OfWords_eq_decideWord`):**
For any finite list `words` of length-`n` binary words, `(dnfAC0OfWords n words).eval x` agrees
pointwise with `PNP.FiniteAutomata.decideWord words (List.ofFn x)`. -/
theorem eval_dnfAC0OfWords_eq_decideWord (n : ℕ) (words : List (List Bool))
    (hlen : ∀ u ∈ words, u.length = n) (x : Fin n → Bool) :
    (dnfAC0OfWords n words).eval x = PNP.FiniteAutomata.decideWord words (List.ofFn x) := by
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  unfold AC0Circuit.eval dnfAC0OfWords AC0Layers.eval
  rw [evalGate_or_iff _ rfl]
  simp only [gateLitVal, Bool.true_and, Bool.false_xor]
  constructor
  · rintro ⟨j, hj⟩
    have hcube := (evalGate_wordCubeGate_iff (words.get j) (hlen _ (List.get_mem _ _)) x).mp hj
    rw [hcube]
    exact List.get_mem words j
  · intro hmem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    refine ⟨j, (evalGate_wordCubeGate_iff (words.get j) (hlen _ (List.get_mem _ _)) x).mpr ?_⟩
    exact hj.symm

/-- **Bridge 1 (`PNP.FiniteAutomata` — Compiled Finite-Word DFAs ↔ Depth-2 `AC⁰` & Tarui
Probabilistic Integer Polynomials):**
Every finite list of length-`n` binary words compiles both to a regular DFA
(`PNP.FiniteAutomata.decideWord`) and to a depth-`2` `AC0Circuit n` (`dnfAC0OfWords`), hence
admits a Tarui `{0, 1}`-valued probabilistic integer polynomial over `ℤ` at quadratic-polylog
degree and error `≤ 1 / E`, paired with `diagonal_language_regular`. -/
theorem tarui93_bridge_finite_automata :
    (∀ (n : ℕ) (words : List (List Bool)) (_hlen : ∀ u ∈ words, u.length = n)
      (E : ℕ) (_hE : 1 ≤ E),
      let C := dnfAC0OfWords n words
      let P := ac0ProbPoly C E
      Language.IsRegular ({ w : List Bool | w ∈ words } : Language Bool) ∧
      (∀ w, (P.poly w).totalDeg ≤
        (6 * (Nat.log 2 (max n C.size) + 2) * (Nat.log 2 (C.size * E) + 1)) ^ 2) ∧
      ∀ x : Fin n → Bool,
        E * wcount P.coinLen
          (fun w => decide ((P.poly w).eval (boolPt x) ≠
            boolToInt (PNP.FiniteAutomata.decideWord words (List.ofFn x)))) ≤
          2 ^ P.coinLen) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({ input | PNP.FiniteDiagonal.language run p input = true } :
        Language Bool)) := by
  refine ⟨fun n words hlen E hE => ?_, PNP.FiniteAutomata.diagonal_language_regular⟩
  have htar := tarui93_ac0_prob_int_poly (dnfAC0OfWords n words) E hE
  refine ⟨PNP.FiniteAutomata.list_language_regular words, htar.1, fun x => ?_⟩
  rw [← eval_dnfAC0OfWords_eq_decideWord n words hlen x]
  exact htar.2.1 x

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Proof Checking & Tarui Polynomials -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive PA Proof Checking Paired with
Effective Tarui Polynomials, Sum-of-Squares Zero-Testing, & `PH ⊆ BP·C=P`):**
Pairs `primrecRel_proof_peano` and `primrecPred_badCode` with Tarui's constructive `OR_m`
polynomials (`tarui93_or_poly`), `AC⁰` compilation (`tarui93_ac0_prob_int_poly`), nonnegative
sum-of-squares exact zero-testing (`tarui93_or_sumSq_exact_zero`), and `PH ⊆ BP·C=P`
(`tarui93_ph_subset_bp_ceqp`). -/
theorem tarui93_bridge_peano_effective_probpoly :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    (∀ (m t : ℕ) (x : Fin m → Bool),
      8 ^ t * wcount (taruiOrPoly m t).coinLen
        (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠
          if ∃ i, x i = true then (1 : ℤ) else 0)) ≤
        7 ^ t * 2 ^ (taruiOrPoly m t).coinLen) ∧
    (∀ (m : ℕ) (x : Fin m → Bool),
      (∀ i, x i = false) ↔
        sumSq (taruiOrPoly m 6).coinLen
          (fun w => ((taruiOrPoly m 6).poly w).eval (boolPt x)) = 0) ∧
    (∀ (k : ℕ) (L : List Bool → Bool), InSigmaP k L → InBP InCeqP L) :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   fun m t => (tarui93_or_poly m t).2.2.2,
   fun m x => (tarui93_or_sumSq_exact_zero m x).1,
   fun k _ hL => tarui93_ph_subset_bp_ceqp k hL⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Direct `QPred ↔ taruiQuantPoly` Unification -/

section CKSAlternationBridge

/-- Split a flat `k * m`-bit word into `k` consecutive `m`-bit blocks for CKS's `QPred`. -/
def splitBlocks : ℕ → ℕ → List Bool → List (List Bool)
  | 0, _, _ => []
  | k + 1, m, flat => flat.take m :: splitBlocks k m (flat.drop m)

/-- Splitting a concatenated block `y ++ rest` (with `y.length = m`) recovers `y :: splitBlocks`. -/
theorem splitBlocks_append (k m : ℕ) (y rest : List Bool) (hy : y.length = m) :
    splitBlocks (k + 1) m (y ++ rest) = y :: splitBlocks k m rest := by
  simp [splitBlocks, List.take_left' hy, List.drop_left' hy]

/-- **Exact Quantifier Unification (`qPred_iff_evalQuant`):**
CKS's `k`-block alternating predicate `QPred m V k ex pref` is logically equivalent to
`evalQuant ex k m (fun flat => V (pref ++ splitBlocks k m flat)) = true`. -/
theorem qPred_iff_evalQuant (m : ℕ) (V : List (List Bool) → Bool) :
    ∀ (k : ℕ) (ex : Bool) (pref : List (List Bool)),
      QPred m V k ex pref ↔
        evalQuant ex k m (fun flat => V (pref ++ splitBlocks k m flat)) = true := by
  intro k
  induction k with
  | zero =>
    intro ex pref
    simp [QPred, evalQuant, splitBlocks]
  | succ k ih =>
    intro ex pref
    cases ex
    · simp only [QPred, evalQuant, List.all_eq_true, mem_allWords]
      constructor
      · intro hall y hy
        have hsub := (ih true (pref ++ [y])).mp (hall y hy)
        have hfun : (fun rest => V (pref ++ splitBlocks (k + 1) m (y ++ rest))) =
            (fun rest => V ((pref ++ [y]) ++ splitBlocks k m rest)) := by
          funext rest
          rw [splitBlocks_append k m y rest hy, List.append_assoc, List.singleton_append]
        rw [hfun]; exact hsub
      · intro hall y hy
        have hsub := hall y hy
        have hfun : (fun rest => V (pref ++ splitBlocks (k + 1) m (y ++ rest))) =
            (fun rest => V ((pref ++ [y]) ++ splitBlocks k m rest)) := by
          funext rest
          rw [splitBlocks_append k m y rest hy, List.append_assoc, List.singleton_append]
        rw [hfun] at hsub
        exact (ih true (pref ++ [y])).mpr hsub
    · simp only [QPred, evalQuant, List.any_eq_true, mem_allWords]
      constructor
      · rintro ⟨y, hy, hq⟩
        refine ⟨y, hy, ?_⟩
        have hsub := (ih false (pref ++ [y])).mp hq
        have hfun : (fun rest => V (pref ++ splitBlocks (k + 1) m (y ++ rest))) =
            (fun rest => V ((pref ++ [y]) ++ splitBlocks k m rest)) := by
          funext rest
          rw [splitBlocks_append k m y rest hy, List.append_assoc, List.singleton_append]
        rw [hfun]; exact hsub
      · rintro ⟨y, hy, hq⟩
        refine ⟨y, hy, ?_⟩
        have hfun : (fun rest => V (pref ++ splitBlocks (k + 1) m (y ++ rest))) =
            (fun rest => V ((pref ++ [y]) ++ splitBlocks k m rest)) := by
          funext rest
          rw [splitBlocks_append k m y rest hy, List.append_assoc, List.singleton_append]
        rw [hfun] at hq
        exact (ih false (pref ++ [y])).mpr hq

/-- **Direct Unification of CKS `sigmaATM` / `QPred` with Tarui's Probabilistic Integer Polynomial
(`cks_qPred_tarui_prob_poly`):**
For every `k`-block alternating predicate `QPred m V k true []` over `m`-bit witnesses:
1. CKS's space-bounded path-replay evaluator `dfsEval (sigmaATM m V)` decides `QPred m V k true []`
   in stack depth `k * (m + 1)`.
2. Tarui's integer polynomial `taruiQuantPoly true k m (6 * (k * m + k + 2)) r` agrees identically
   with `boolToInt (dfsEval (sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) [])` on at least `3 / 4`
   of all seeds `r`. -/
theorem cks_qPred_tarui_prob_poly (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) :
    let t := 6 * (k * m + k + 2)
    let f : List Bool → Bool := fun flat => V (splitBlocks k m flat)
    (dfsEval (sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k true []) ∧
    4 * wcount (t * wordTrialCoins m)
      (fun r => decide (taruiQuantPoly true k m t r f ≠
        boolToInt (dfsEval (sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) []))) ≤
      2 ^ (t * wordTrialCoins m) := by
  intro t f
  have hcks := (sigma_in_dspace m V k true).1
  have heq : dfsEval (sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) [] =
      evalQuant true k m f := by
    apply Bool.eq_iff_iff.mpr
    rw [hcks, qPred_iff_evalQuant m V k true []]
    rfl
  refine ⟨hcks, ?_⟩
  rw [heq]
  exact taruiQuantPoly_quarter_err k m f

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Bounded Alternation ↔ Tarui Integer Polynomials
& `PH ⊆ BP·C=P`):**
Unites `cks_qPred_tarui_prob_poly`, `tarui93_ph_subset_bp_ceqp`, `pspace_subset_npspace`, and
`aptime_compl`. -/
theorem tarui93_bridge_cks_aptime_pspace :
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ),
      let t := 6 * (k * m + k + 2)
      let f : List Bool → Bool := fun flat => V (splitBlocks k m flat)
      (dfsEval (sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k true []) ∧
      4 * wcount (t * wordTrialCoins m)
        (fun r => decide (taruiQuantPoly true k m t r f ≠
          boolToInt (dfsEval (sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) []))) ≤
        2 ^ (t * wordTrialCoins m)) ∧
    (∀ (k : ℕ) (L : List Bool → Bool), InSigmaP k L → InBP InCeqP L) ∧
    (∀ {L : List Bool → Bool},
      PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ {L : List Bool → Bool},
      PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨cks_qPred_tarui_prob_poly,
   fun k _ hL => tarui93_ph_subset_bp_ceqp k hL,
   fun h => pspace_subset_npspace h,
   fun h => aptime_compl h⟩

end CKSAlternationBridge

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — QBF Self-Checking & `PH ⊆ BP·C=P ⊆ BP·PP` -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Self-Reducible `TQBF` Paired with `PH ⊆ BP·C=P ⊆ BP·PP`):**
Unites `passesQBFLocalTests_iff_correct` and `qbfWord_primrec` with `ceqp_subset_pp`,
`tarui93_ph_subset_bp_ceqp`, and `tarui93_ph_subset_bp_pp`. -/
theorem tarui93_bridge_self_reducible_pspace :
    (∀ run : BoundedQBFCandidate,
      (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    Primrec qbfWord ∧
    (∀ L : List Bool → Bool, InCeqP L → InPP L) ∧
    (∀ (k : ℕ) (L : List Bool → Bool), InSigmaP k L → InBP InCeqP L ∧ InBP InPP L) :=
  ⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.qbfWord_primrec,
   fun _ h => ceqp_subset_pp h,
   fun k _ hL => ⟨tarui93_ph_subset_bp_ceqp k hL, tarui93_ph_subset_bp_pp k hL⟩⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Atlas & Barrier Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `probPolyAC0_tarui93_grand_atlas`):**
Unites all four Tarui (1993) flagship theorems (Valiant–Vazirani isolation + exact `{0, 1}` `OR`/`AND`
polynomials over `ℤ`; depth-`d` `AC⁰` probabilistic integer polynomials + nonnegative sum-of-squares
exact zero-testing + `≤ (n + 1)^D` multilinear expansion; `PH ⊆ BP·C=P` and `PH ⊆ BP·PP`; `≥ m`
deterministic `OR_m` degree lower bound + non-isolation collapse sharpness + `m = 4, M = 8` and
`m = 3` `decide` witnesses), the live DFA-to-`AC⁰` and CKS `QPred ↔ taruiQuantPoly` bridges, and
the repository's unconditional constructive separations (`satActiveVars`, `¬ InPPoly diagonalHardLang`,
explicit circuit-size lower bounds). -/
theorem probPolyAC0_tarui93_grand_atlas :
    -- 1. Core Valiant–Vazirani Isolation & Exact `{0, 1}` Probabilistic `OR` / `AND` Over `ℤ`
    ((∀ (m t : ℕ) (x : Fin m → Bool),
        (∀ i, x i = false) → ∀ w, ((taruiOrPoly m t).poly w).eval (boolPt x) = 0) ∧
     (∀ (m t : ℕ) (x : Fin m → Bool),
        8 ^ t * wcount (taruiOrPoly m t).coinLen
          (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠
            if ∃ i, x i = true then (1 : ℤ) else 0)) ≤
          7 ^ t * 2 ^ (taruiOrPoly m t).coinLen) ∧
     (∀ (m t : ℕ) (x : Fin m → Bool),
        8 ^ t * wcount (taruiAndPoly m t).coinLen
          (fun w => decide (((taruiAndPoly m t).poly w).eval (boolPt x) ≠
            if ∀ i, x i = true then (1 : ℤ) else 0)) ≤
          7 ^ t * 2 ^ (taruiAndPoly m t).coinLen)) ∧
    -- 2. Flagship Theorems 1 & 2: Depth-`d` `AC⁰` Composition, Sum-of-Squares Exact-Zero, & Monomials
    ((∀ (n : ℕ) (C : AC0Circuit n) (E : ℕ), 1 ≤ E →
        let P := ac0ProbPoly C E
        (∀ w, (P.poly w).totalDeg ≤
          (6 * (Nat.log 2 (max n C.size) + 2) * (Nat.log 2 (C.size * E) + 1)) ^ C.depth) ∧
        ∀ x : Fin n → Bool,
          E * wcount P.coinLen
            (fun w => decide ((P.poly w).eval (boolPt x) ≠ boolToInt (C.eval x))) ≤
            2 ^ P.coinLen) ∧
     (∀ (coins : ℕ) (Q : List Bool → ℤ),
        0 ≤ sumSq coins Q ∧ (sumSq coins Q = 0 ↔ ∀ w, w.length = coins → Q w = 0)) ∧
     (∀ (n D : ℕ) (p : IntPolyExpr n), p.totalDeg ≤ D →
        ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ D).card ≤ (n + 1) ^ D)) ∧
    -- 3. Flagship Theorem 3: `PH ⊆ BP·C=P`, `C=P ⊆ PP`, & `PH ⊆ BP·PP`
    ((∀ (k : ℕ) (L : List Bool → Bool), InSigmaP k L → InBP InCeqP L) ∧
     (∀ L : List Bool → Bool, InCeqP L → InPP L) ∧
     (∀ (k : ℕ) (L : List Bool → Bool), InSigmaP k L → InBP InPP L)) ∧
    -- 4. Flagship Theorem 4 & Live DFA / CKS Unifications
    ((∀ (m : ℕ), 1 ≤ m → ∀ p : IntPolyExpr m,
        (∀ x : Fin m → Bool, p.eval (boolPt x) = if ∃ i, x i = true then 1 else 0) →
          m ≤ p.totalDeg) ∧
     ((hashedSumPoly 2 0 []).oneMinus.oneMinus.eval (boolPt fun _ : Fin 2 => true) = 2) ∧
     ((List.range' 1 15).all (fun mask => decide (512 ≤ 8 * m4M8IsoCount mask)) = true) ∧
     ((List.range 64).all (fun s => decide (m3R2OrVal s 0 = 0)) = true) ∧
     (∀ (n : ℕ) (words : List (List Bool)), (∀ u ∈ words, u.length = n) →
        ∀ x : Fin n → Bool,
          (dnfAC0OfWords n words).eval x = PNP.FiniteAutomata.decideWord words (List.ofFn x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ),
        let t := 6 * (k * m + k + 2)
        let f : List Bool → Bool := fun flat => V (splitBlocks k m flat)
        4 * wcount (t * wordTrialCoins m)
          (fun r => decide (taruiQuantPoly true k m t r f ≠
            boolToInt (dfsEval (sigmaATM m V) ⟨k, true, [], []⟩ (k * (m + 1)) []))) ≤
          2 ^ (t * wordTrialCoins m))) ∧
    -- 5. Live `GrandBarrierSynthesis` Unconditional Constructive Separations
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨fun m t => (tarui93_or_poly m t).2.1,
      fun m t => (tarui93_or_poly m t).2.2.2,
      fun m t => (tarui93_and_poly m t).2.2.2⟩,
    ⟨fun _ C E hE => let h := tarui93_ac0_prob_int_poly C E hE; ⟨h.1, h.2.1⟩,
      fun coins Q => let h := tarui93_sum_of_squares_exact_zero coins Q; ⟨h.2.1, h.2.2.1⟩,
      fun _ _ p hp => (tarui93_poly_monomial_expansion p hp).1⟩,
    ⟨fun k _ hL => tarui93_ph_subset_bp_ceqp k hL,
      fun _ h => ceqp_subset_pp h,
      fun k _ hL => tarui93_ph_subset_bp_pp k hL⟩,
    ⟨fun _ hm p hor => det_int_poly_or_degree_ge_m hm p hor,
      non_isolation_collapse_sharpness.2.2.1,
      tarui93_vv_m4_M8_decide.1,
      tarui93_or_m3_decide.1,
      fun n words hlen x => eval_dnfAC0OfWords_eq_decideWord n words hlen x,
      fun m V k => (cks_qPred_tarui_prob_poly m V k).2⟩,
    ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `probPolyAC0_tarui93_with_barriers`):**
Pairs Tarui (1993)'s `PH ⊆ BP·C=P`, `PH ⊆ BP·PP`, and exponential deterministic-vs-probabilistic
`OR_m` degree gap with the consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem probPolyAC0_tarui93_with_barriers [Entailment.Consistent Peano] :
    ((∀ (k : ℕ) (L : List Bool → Bool), InSigmaP k L → InBP InCeqP L ∧ InBP InPP L) ∧
     (∀ (m : ℕ), 1 ≤ m → ∀ p : IntPolyExpr m,
        (∀ x : Fin m → Bool, p.eval (boolPt x) = if ∃ i, x i = true then 1 else 0) →
          m ≤ p.totalDeg)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun k _ hL => ⟨tarui93_ph_subset_bp_ceqp k hL, tarui93_ph_subset_bp_pp k hL⟩,
      fun _ hm p hor => det_int_poly_or_degree_ge_m hm p hor⟩,
    ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.ProbPolyAC0Tarui93Atlas
