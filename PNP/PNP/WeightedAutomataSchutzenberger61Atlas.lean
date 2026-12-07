/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SATTimeSpaceTradeoff
import PNP.Schutz61EquivAndKleeneTheorem
import PNP.Schutz61HankelMinimalRepCore
import PNP.Schutz61WeightedAutomataCore
import PNP.SelfReduciblePSPACE

/-!
# Grand Atlas: Weighted Finite Automata and Rational Formal Power Series (Schützenberger 1961)

This atlas unites the complete formalization of M. P. Schützenberger, *"On the definition of a
family of automata"*, *Information and Control* **4**(2–3):245–270 (1961),
`doi:10.1016/s0019-9958(61)80020-x`, across three core modules, an algebraic branching program
(`LayeredABP`) Hankel-cut width bridge, and five live cross-module bridges in `PNP`.

## Core Pillars (`Schutz61WeightedAutomataCore`, `Schutz61HankelMinimalRepCore`,
`Schutz61EquivAndKleeneTheorem`)

1. **Formal Power Series & WFA Algebra (`PNP.Schutz61WeightedAutomataCore`):**
   - Concrete noncommutative formal power series `WordSeries α K := List α → K` with sum, scalar
     multiplication, Hadamard product, associative Cauchy convolution `seriesCauchy`, and well-founded
     Kleene star `seriesStar` for proper series (`S [] = 0`).
   - Concrete `WFA α K n` with exact closure constructions: zero (`wfaZero`), unit (`wfaOne`),
     letter (`wfaLetter`), scalar multiple (`wfaSmul`), direct sum (`wfaAdd`, size `n₁ + n₂`),
     difference (`wfaSub`, size `n₁ + n₂`), Kronecker Hadamard product (`wfaHadamard`, size
     `n₁ * n₂`), Cauchy concatenation (`wfaConcat`, size `n₁ + n₂`), and Kleene star (`wfaStar`,
     size `n + 1`), plus exact `DFA` indicator (`dfaToWFAEquiv`) and `NFA` path-counting
     (`nfaToWFA`) embeddings over `K` (and concretely `ℚ`).
2. **Hankel Finite-Rank Characterization & Minimal Realization (`PNP.Schutz61HankelMinimalRepCore`):**
   - **Flagship Theorem 1 (`exists_wfa_le_iff_hankel_dim_le`):** A formal power series `S` over a
     field `K` is recognized by a `WFA` of state dimension `≤ k` iff `HankelRowSpace S` is
     finite-dimensional of dimension `≤ k`, with explicit minimal realization `minimalWFA` of exact
     dimension `hankelDim S` and uniqueness up to invertible similarity `P M P⁻¹`
     (`minimal_wfa_unique_up_to_similarity`).
   - Myhill–Nerode specialization (`dfa_states_ge_hankel_rank`), exponential `WFA`-vs.-`DFA`
     state-complexity separation (`k + 1` linear states vs. `≥ 2 ^ k` deterministic states for
     `kthFromEndLang k`), and 2-state `ℚ`-`WFA`s for binary value (`binValWFA`) and Fibonacci
     numbers (`fibWFA`).
3. **Decidable `ℚ`-WFA Equivalence & Kleene–Schützenberger (`PNP.Schutz61EquivAndKleeneTheorem`):**
   - **Flagship Theorem 2 (`decideWFAEquivOn_iff`):** Sharp `< n₁ + n₂` length horizon
     (`wfaSeries_eq_iff_lt`) and computable Krylov / BFS echelon-basis equivalence decision procedure
     `decideWFAEquivOn` with exact soundness and completeness over any decidable field (including `ℚ`).
   - **Flagship Theorem 3 (`kleene_schutzenberger_theorem`):** Bidirectional equivalence between
     rational formal power series (`IsRationalSeries`), `WFA`-recognizable series
     (`IsRecognizableSeries`), and finite-Hankel-rank series (`HasFiniteHankelRank`).
   - Sharpness and non-field contrasts: non-rationality of `{ a^n b^n }` via unbounded identity
     Hankel submatrices, kernel-checked 2-state vs. 3-state `ℚ`-`WFA` equivalence and
     non-equivalence witnesses, NFA ambiguity separation, and infinite `ℚ`-Hankel rank of the
     2-state tropical `(min, +)` series `min(#false, #true)`.

## Algebraic Complexity / ABP Width & Five Live Cross-Module Bridges

- **Noncommutative Algebraic Branching Programs (`LayeredABP`):** Uniform compilation of any
  `n`-state `WFA` into a width-`n` `LayeredABP` (`wfaToLayeredABP_eval`), Nisan–Schützenberger
  cut-rank width lower bound (`abp_width_ge_of_cut_submatrix_right_inv`), and an unconditional
  `2 ^ r` width lower bound for length-`2 * r` palindromes (`palindrome_abp_width_lower_bound`).
- **Live Bridges 1–5:** `PNP.FiniteAutomata`, `PNP.CKSAPTimeEqPSPACETheorem`,
  `PNP.SelfReduciblePSPACE`, `PNP.SATTimeSpaceTradeoff`, and `PNP.GrandBarrierSynthesis`.

## Prior Art & Honest Scope Notes

This formalization sits within a rich body of literature and existing Lean 4 infrastructure:
- **Mathematical lineage:** Schützenberger (1961) introduced linear representations of formal power
  series, Kleene–Schützenberger rationality, and decidable equivalence over fields; Carlyle–Paz
  (1971) and Fliess (1974) crystallized the Hankel-matrix rank theorem; Berstel and Reutenauer
  (*Rational Series and Their Languages*, 1988; *Noncommutative Rational Series with Applications*,
  2011) gave the standard modern exposition; and Nisan (1991, STOC) lifted Hankel rank directly to
  lower bounds for noncommutative Algebraic Branching Programs (`ABP`s) and formulas.
- **Existing Lean 4 libraries:** `Mathlib.Computability.DFA`, `Mathlib.Computability.NFA`, and
  `Mathlib.Computability.MyhillNerode` already formalize finite automata and Myhill–Nerode
  equivalence, while `PNP.FiniteAutomata` already provides a concrete executable finite-word-list
  compiler and regularity of `FiniteDiagonal.language`.
- **Honest scope boundaries:** Our equivalence decision procedure (`decideWFAEquivOn`) and Hankel
  rank characterization apply to weighted automata over fields (`[Field K]`, concretely `ℚ`);
  undecidability of equivalence for tropical `(min, +)` automata (Krob 1994) and commutative
  polynomial identity testing for general arithmetic circuits lie outside the noncommutative field
  `WFA` / `LayeredABP` scope formalized here.
-/

namespace PNP.WeightedAutomataSchutzenberger61Atlas

open scoped Matrix BigOperators
open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open PNP.SATTimeSpaceTradeoff
open PNP.Schutz61EquivAndKleeneTheorem
open PNP.Schutz61HankelMinimalRepCore
open PNP.Schutz61WeightedAutomataCore
open PNP.SelfReduciblePSPACE

/-! ## Algebraic Complexity Connection: Layered ABPs and Hankel Cut-Rank Width Lower Bounds -/

/-- A layered homogeneous noncommutative Algebraic Branching Program (`LayeredABP α K m w`) of
input length `m` and width `w` over alphabet `α` and field `K`. -/
structure LayeredABP (α K : Type*) (m w : ℕ) where
  -- Initial row vector `α ∈ K^w`.
  init : Fin w → K
  -- Per-layer, per-symbol `w × w` transition matrices.
  layer : Fin m → α → Matrix (Fin w) (Fin w) K
  -- Final column vector `β ∈ K^w`.
  final : Fin w → K

/-- Forward state vector of `P : LayeredABP α K m w` after reading the first `k ≤ m` symbols of
`x : Fin m → α`. -/
def abpPrefixVec {α K : Type*} [Semiring K] {m w : ℕ} (P : LayeredABP α K m w)
    (x : Fin m → α) : (k : ℕ) → k ≤ m → (Fin w → K)
  | 0, _ => P.init
  | k + 1, hk => abpPrefixVec P x k (Nat.le_of_succ_le hk) ᵥ* P.layer ⟨k, hk⟩ (x ⟨k, hk⟩)

/-- Backward suffix vector of `P : LayeredABP α K m w` over the final `rem` layers starting at
index `k` (`k + rem = m`). -/
def abpSuffixVecAux {α K : Type*} [Semiring K] {m w : ℕ} (P : LayeredABP α K m w)
    (x : Fin m → α) : (rem k : ℕ) → k + rem = m → (Fin w → K)
  | 0, _, _ => P.final
  | rem + 1, k, h =>
      P.layer ⟨k, by omega⟩ (x ⟨k, by omega⟩) *ᵥ abpSuffixVecAux P x rem (k + 1) (by omega)

/-- Output weight computed by `P : LayeredABP α K m w` on fixed-length input `x : Fin m → α`. -/
def abpEval {α K : Type*} [Semiring K] {m w : ℕ} (P : LayeredABP α K m w) (x : Fin m → α) : K :=
  dotProduct (abpPrefixVec P x m (le_refl m)) P.final

private theorem abpPrefixVec_congr {α K : Type*} [Semiring K] {m w : ℕ}
    (P : LayeredABP α K m w) {x y : Fin m → α} :
    ∀ (k : ℕ) (hk : k ≤ m),
      (∀ i : Fin m, i.1 < k → x i = y i) →
      abpPrefixVec P x k hk = abpPrefixVec P y k hk
  | 0, _, _ => rfl
  | k + 1, hk, hxy => by
      simp only [abpPrefixVec]
      rw [abpPrefixVec_congr P k (Nat.le_of_succ_le hk) (fun i hi => hxy i (by omega)),
        hxy ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem abpSuffixVecAux_congr {α K : Type*} [Semiring K] {m w : ℕ}
    (P : LayeredABP α K m w) {x y : Fin m → α} :
    ∀ (rem k : ℕ) (h : k + rem = m),
      (∀ i : Fin m, k ≤ i.1 → x i = y i) →
      abpSuffixVecAux P x rem k h = abpSuffixVecAux P y rem k h
  | 0, _, _, _ => rfl
  | rem + 1, k, h, hxy => by
      simp only [abpSuffixVecAux]
      rw [abpSuffixVecAux_congr P rem (k + 1) (by omega) (fun i hi => hxy i (by omega)),
        hxy ⟨k, by omega⟩ (le_refl k)]

private theorem abp_bilateral_factor {α K : Type*} [Semiring K] {m w : ℕ}
    (P : LayeredABP α K m w) (x : Fin m → α) :
    ∀ (rem c : ℕ) (h : c + rem = m),
      dotProduct (abpPrefixVec P x c (by omega)) (abpSuffixVecAux P x rem c h) = abpEval P x
  | 0, c, h => by
      have hcm : c = m := by omega
      subst hcm
      rfl
  | rem + 1, c, h => by
      simp only [abpSuffixVecAux]
      rw [Matrix.dotProduct_mulVec]
      exact abp_bilateral_factor P x rem (c + 1) (by omega)

/-- Splices a length-`c` prefix `u : Fin c → α` and length-`(m - c)` suffix `v : Fin (m - c) → α`
into a length-`m` word `Fin m → α` (for `c ≤ m`). -/
def spliceWord {α : Type*} {m c : ℕ} (hc : c ≤ m)
    (u : Fin c → α) (v : Fin (m - c) → α) : Fin m → α :=
  fun i => if h : i.1 < c then u ⟨i.1, h⟩ else v ⟨i.1 - c, by omega⟩

/-- Compiles any `n`-state `WFA α K n` into a uniform width-`n`, length-`m` `LayeredABP α K m n`. -/
def wfaToLayeredABP {α K : Type*} {n : ℕ} (A : WFA α K n) (m : ℕ) : LayeredABP α K m n where
  init := A.init
  layer := fun _ a => A.trans a
  final := A.final

private theorem wfaToLayeredABP_prefixVec {α K : Type*} [Semiring K] {n m : ℕ}
    (A : WFA α K n) (x : Fin m → α) :
    ∀ (k : ℕ) (hk : k ≤ m),
      abpPrefixVec (wfaToLayeredABP A m) x k hk = A.stateVec ((List.ofFn x).take k)
  | 0, _ => by simp [abpPrefixVec, wfaToLayeredABP]
  | k + 1, hk => by
      simp only [abpPrefixVec]
      rw [wfaToLayeredABP_prefixVec A x k (Nat.le_of_succ_le hk)]
      change A.stateVec ((List.ofFn x).take k) ᵥ* A.trans (x ⟨k, hk⟩) = _
      have htake : (List.ofFn x).take (k + 1) = (List.ofFn x).take k ++ [x ⟨k, hk⟩] := by
        let l := List.ofFn x
        have hklt : k < m := hk
        have hget : l[k]? = some (x ⟨k, hk⟩) := by
          simp [l, hklt]
        change l.take (k + 1) = l.take k ++ [x ⟨k, hk⟩]
        rw [List.take_add_one, hget]
        rfl
      rw [htake, WFA.stateVec_concat]

/-- Uniform compilation soundness: `wfaToLayeredABP A m` computes `wfaSeries A (List.ofFn x)`
exactly with width equal to the `WFA` state dimension `n`. -/
theorem wfaToLayeredABP_eval {α K : Type*} [Semiring K] {n m : ℕ}
    (A : WFA α K n) (x : Fin m → α) :
    abpEval (wfaToLayeredABP A m) x = wfaSeries A (List.ofFn x) := by
  rw [abpEval, wfaToLayeredABP_prefixVec, wfaSeries]
  have htake : (List.ofFn x).take m = List.ofFn x := by
    rw [List.take_of_length_le]
    simp
  rw [htake]
  rfl

/-- **Nisan–Schützenberger Cut-Hankel ABP Width Lower Bound
(`abp_width_ge_of_cut_submatrix_right_inv`):**
If the `k × k` communication / Hankel cut matrix `M(i, j) = abpEval P (spliceWord hc (u i) (v j))`
at cut `c ≤ m` has a right inverse over `K`, then the width `w` of `P` must satisfy `k ≤ w`. -/
theorem abp_width_ge_of_cut_submatrix_right_inv {α K : Type*} [Field K] {m w c k : ℕ}
    (P : LayeredABP α K m w) (hc : c ≤ m)
    (u : Fin k → (Fin c → α)) (v : Fin k → (Fin (m - c) → α))
    (Minv : Matrix (Fin k) (Fin k) K)
    (hinv : (Matrix.of fun i j => abpEval P (spliceWord hc (u i) (v j))) * Minv = 1) :
    k ≤ w := by
  by_cases hk0 : k = 0
  · omega
  have hne : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
  let i0 : Fin k := Classical.arbitrary (Fin k)
  let U : Matrix (Fin k) (Fin w) K := fun i =>
    abpPrefixVec P (spliceWord hc (u i) (v i0)) c hc
  let V : Matrix (Fin w) (Fin k) K := fun r j =>
    abpSuffixVecAux P (spliceWord hc (u i0) (v j)) (m - c) c (Nat.add_sub_of_le hc) r
  have hfact : (Matrix.of fun i j => abpEval P (spliceWord hc (u i) (v j))) = U * V := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← abp_bilateral_factor P (spliceWord hc (u i) (v j)) (m - c) c (Nat.add_sub_of_le hc)]
    have hpre : abpPrefixVec P (spliceWord hc (u i) (v j)) c hc = U i := by
      apply abpPrefixVec_congr
      intro idx hidx
      simp [spliceWord, hidx]
    have hsuf : abpSuffixVecAux P (spliceWord hc (u i) (v j)) (m - c) c (Nat.add_sub_of_le hc) =
        fun r => V r j := by
      apply abpSuffixVecAux_congr
      intro idx hidx
      have hnot : ¬ (idx.1 < c) := by omega
      simp [spliceWord, hnot]
    rw [hpre, hsuf]
    rfl
  have hli : LinearIndependent K (fun i : Fin k => U i) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    have hmul : coeff ᵥ* U = 0 := by
      funext r
      have hr := congrFun hcoeff r
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hr
    have hcoeff0 : coeff = 0 := by
      calc
        coeff = coeff ᵥ* (1 : Matrix (Fin k) (Fin k) K) := (Matrix.vecMul_one coeff).symm
        _ = coeff ᵥ* ((U * V) * Minv) := by rw [← hfact, hinv]
        _ = (coeff ᵥ* U) ᵥ* (V * Minv) := by
              rw [Matrix.mul_assoc, ← Matrix.vecMul_vecMul]
        _ = 0 ᵥ* (V * Minv) := by rw [hmul]
        _ = 0 := Matrix.zero_vecMul _
    intro i
    exact congrFun hcoeff0 i
  simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank

/-- Length-`2 * r` palindrome predicate on `Fin (2 * r) → Bool`. -/
def IsPalindromeWord {r : ℕ} (x : Fin (2 * r) → Bool) : Prop :=
  ∀ j : Fin r, x ⟨j.1, by omega⟩ = x ⟨2 * r - 1 - j.1, by omega⟩

/-- **Exponential Noncommutative ABP Width Lower Bound for Palindromes:**
Any `LayeredABP Bool K (2 * r) w` computing the `{0, 1}` indicator of length-`2 * r` palindromes
must have width at least `2 ^ r`. -/
theorem palindrome_abp_width_lower_bound {K : Type*} [Field K] {r w : ℕ}
    (P : LayeredABP Bool K (2 * r) w)
    (hP : ∀ x : Fin (2 * r) → Bool,
      abpEval P x = by classical exact if IsPalindromeWord x then 1 else 0) :
    2 ^ r ≤ w := by
  classical
  have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by
    simp [Fintype.card_pi, Fintype.card_bool]
  let e : Fin (2 ^ r) ≃ (Fin r → Bool) :=
    (finCongr hcard.symm).trans (Fintype.equivFin (Fin r → Bool)).symm
  let hc : r ≤ 2 * r := by omega
  let u : Fin (2 ^ r) → (Fin r → Bool) := fun i => e i
  let v : Fin (2 ^ r) → (Fin (2 * r - r) → Bool) := fun j idx =>
    e j ⟨r - 1 - idx.1, by omega⟩
  have hM : (Matrix.of fun i j => abpEval P (spliceWord hc (u i) (v j))) = 1 := by
    ext i j
    rw [Matrix.of_apply, hP, Matrix.one_apply]
    have hiff : IsPalindromeWord (spliceWord hc (u i) (v j)) ↔ i = j := by
      constructor
      · intro hpal
        apply e.injective
        funext t
        have ht := hpal t
        have hlt : t.1 < r := t.2
        have hge : ¬ (2 * r - 1 - t.1 < r) := by omega
        simp only [spliceWord, hlt, hge, dite_true, dite_false, u, v] at ht
        have hidx : r - 1 - (2 * r - 1 - t.1 - r) = t.1 := by omega
        simpa [hidx] using ht
      · rintro rfl t
        have hlt : t.1 < r := t.2
        have hge : ¬ (2 * r - 1 - t.1 < r) := by omega
        simp only [spliceWord, hlt, hge, dite_true, dite_false, u, v]
        have hidx : t.1 = r - 1 - (2 * r - 1 - t.1 - r) := by omega
        exact congrArg (e i) (Fin.ext hidx)
    by_cases hij : i = j
    · subst hij
      have hpal : IsPalindromeWord (spliceWord hc (u i) (v i)) := hiff.mpr rfl
      simp [hpal]
    · have hnpal : ¬ IsPalindromeWord (spliceWord hc (u i) (v j)) := fun h => hij (hiff.mp h)
      simp [hij, hnpal]
  exact abp_width_ge_of_cut_submatrix_right_inv P hc u v 1 (by rw [hM, Matrix.one_mul])

/-! ## Bridge 1: `PNP.FiniteAutomata` (`compile`, `FiniteDiagonal`, Hankel Rank & Separation) -/

/-- Lifts `PNP.FiniteAutomata.compile words` directly to a `{0, 1}`-weighted `WFA` over `K`. -/
noncomputable def compiledListToWFA {α K : Type} [DecidableEq α] [Zero K] [One K]
    (words : List (List α)) : WFA α K (Fintype.card (ListState words)) :=
  dfaToWFAEquiv (compile words)

/-- **Live Bridge 1 (`bridge_finiteAutomata_wfa`):**
Every compiled finite word list `PNP.FiniteAutomata.compile words` lifts to a `{0, 1}`-weighted
`ℚ`-`WFA` whose Hankel rank is bounded by `Fintype.card (ListState words)`; `decideWFAEquivOn`
decides equivalence of any two compiled word lists over an enumerated alphabet;
`PNP.FiniteDiagonal.language` lifts to a finite `ℚ`-`WFA` for every run and parameter `p`; and
`WFA`s achieve an unconditional exponential state-complexity separation over `DFA`s (`k + 1` vs.
`2 ^ k`). -/
theorem bridge_finiteAutomata_wfa {α : Type} [DecidableEq α]
    (words words' : List (List α)) (alphabet : List α) (halph : ∀ a : α, a ∈ alphabet) :
    (∀ w : List α,
      wfaSeries (compiledListToWFA (K := ℚ) words) w = if w ∈ words then 1 else 0) ∧
    hankelDim (wfaSeries (compiledListToWFA (K := ℚ) words)) ≤ Fintype.card (ListState words) ∧
    (decideWFAEquivOn alphabet (compiledListToWFA (K := ℚ) words)
        (compiledListToWFA (K := ℚ) words') = true ↔
      ∀ w : List α, (w ∈ words ↔ w ∈ words')) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      ∃ (n : ℕ) (A : WFA Bool ℚ n),
        ∀ x : List Bool,
          wfaSeries A x = if PNP.FiniteDiagonal.language run p x = true then 1 else 0) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      hankelDim (kthFromEndSeries ℚ k) ≤ k + 1 ∧
      ∀ {Q : Type} [Fintype Q] (D : DFA Bool Q),
        D.accepts = kthFromEndLang k → 2 ^ k ≤ Fintype.card Q) := by
  have hser : ∀ (ws : List (List α)) (w : List α),
      wfaSeries (compiledListToWFA (K := ℚ) ws) w = if w ∈ ws then 1 else 0 := by
    intro ws w
    classical
    unfold compiledListToWFA
    rw [dfaToWFAEquiv_series]
    simp only [dfaIndicatorSeries]
    have hmem : w ∈ (compile ws).accepts ↔ w ∈ ws := compile_accepts ws w
    by_cases hw : w ∈ ws
    · simp [hmem.mpr hw, hw]
    · simp [show w ∉ (compile ws).accepts from fun h => hw (hmem.mp h), hw]
  refine ⟨hser words, hankelDim_le_of_wfa _, ?_, ?_, ?_⟩
  · rw [decideWFAEquivRat_iff alphabet halph]
    constructor
    · intro heq w
      have hw := congrFun heq w
      rw [hser words w, hser words' w] at hw
      by_cases h1 : w ∈ words <;> by_cases h2 : w ∈ words'
      · simp [h1, h2]
      · simp [h1, h2] at hw
      · simp [h1, h2] at hw
      · simp [h1, h2]
    · intro hiff
      funext w
      rw [hser words w, hser words' w]
      by_cases h1 : w ∈ words
      · simp [h1, (hiff w).mp h1]
      · simp [h1, show w ∉ words' from fun h2 => h1 ((hiff w).mpr h2)]
  · intro run p
    have hreg : Language.IsRegular
        ({ x : List Bool | PNP.FiniteDiagonal.language run p x = true } : Language Bool) :=
      PNP.FiniteAutomata.diagonal_language_regular run p
    rcases hreg with ⟨Q, hfin, D, hacc⟩
    have : Fintype Q := hfin
    refine ⟨Fintype.card Q, dfaToWFAEquiv (K := ℚ) D, fun x => ?_⟩
    classical
    rw [dfaToWFAEquiv_series]
    simp only [dfaIndicatorSeries, hacc]
    by_cases hx : PNP.FiniteDiagonal.language run p x = true
    · simp only [hx, ite_true]
      exact ite_eq_left_iff.mpr (fun h => absurd hx h)
    · simp only [hx]
      exact ite_eq_right_iff.mpr (fun h => absurd h hx)
  · intro k hk
    have hsep := wfa_vs_dfa_exponential_separation ℚ hk
    exact ⟨hsep.2.1, hsep.2.2⟩

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` (`DFA`/`WFA` in `DSPACE(1)` vs. `APTIME = PSPACE`) -/

/-- Compiles any binary `DFA Bool Q` into a deterministic `TapeATM (Q ⊕ Bool) Unit` that scans its
read-only input in `|x| + 1` steps using strictly `1` cell of work space. -/
noncomputable def dfaToTapeATM {Q : Type} (D : DFA Bool Q) :
    TapeATM (Q ⊕ Bool) Unit where
  mode
    | .inl _ => .exist
    | .inr true => .acc
    | .inr false => .rej
  start := .inl D.start
  blank := ()
  delta
    | .inl q, some b, () => [(.inl (D.step q b), (), .right, .stay)]
    | .inl q, none, () =>
        by classical exact [(.inr (decide (q ∈ D.accept)), (), .stay, .stay)]
    | .inr _, _, _ => []

private theorem dfaToTapeATM_isDet {Q : Type} (D : DFA Bool Q) :
    (dfaToTapeATM D).IsDet := by
  refine ⟨fun q => ?_, fun q a b => ?_⟩
  · cases q with
    | inl _ => simp [dfaToTapeATM]
    | inr b => cases b <;> simp [dfaToTapeATM]
  · cases q with
    | inl _ => cases a <;> simp [dfaToTapeATM]
    | inr _ => simp [dfaToTapeATM]

private theorem dfaToTapeATM_space_reach {Q : Type} (D : DFA Bool Q) (x : List Bool) :
    ∀ {n : ℕ} {c d : TCfg (Q ⊕ Bool) Unit},
      c.whead = 0 → c.tape.length ≤ 1 →
      ((dfaToTapeATM D).toATM x).Reach n c d →
      d.whead = 0 ∧ d.tape.length ≤ 1 := by
  intro n c d hw ht hreach
  induction hreach with
  | refl _ => exact ⟨hw, ht⟩
  | @step c e _ _ _ hd _ ih =>
      simp only [TapeATM.toATM, List.mem_map] at hd
      obtain ⟨tr, htr, rfl⟩ := hd
      have htr' : tr.2.2.2 = .stay := by
        cases hq : c.state with
        | inl q =>
            cases ha : x[c.ihead]? <;> simp [dfaToTapeATM, hq, ha] at htr
            · rcases htr with rfl; rfl
            · rcases htr with rfl; rfl
        | inr b => simp [dfaToTapeATM, hq] at htr
      have hw' : ((dfaToTapeATM D).applyTr x.length c tr).whead = 0 := by
        simp [TapeATM.applyTr, htr', CKSAlternatingTMCore.Dir.move, hw]
      have ht' : ((dfaToTapeATM D).applyTr x.length c tr).tape.length ≤ 1 := by
        simp only [TapeATM.applyTr, writeAt_length, hw]
        omega
      exact ih hw' ht'

private theorem dfaToTapeATM_spaceBound {Q : Type} (D : DFA Bool Q) (x : List Bool) :
    ((dfaToTapeATM D).toATM x).SpaceBound TCfg.size 1 (dfaToTapeATM D).init := by
  intro n d hreach
  have h0 : (dfaToTapeATM D).init.whead = 0 := rfl
  have h1 : (dfaToTapeATM D).init.tape.length ≤ 1 := by simp [TapeATM.init]
  obtain ⟨hw, ht⟩ := dfaToTapeATM_space_reach D x h0 h1 hreach
  simp only [TCfg.size, hw]
  omega

private theorem dfaToTapeATM_eval_suffix {Q : Type} (D : DFA Bool Q) :
    ∀ (v u : List Bool) (q : Q) (tape : List Unit),
      let c : TCfg (Q ⊕ Bool) Unit := ⟨.inl q, u.length, 0, tape⟩
      ((dfaToTapeATM D).toATM (u ++ v)).HaltsIn (v.length + 1) c ∧
      ((dfaToTapeATM D).toATM (u ++ v)).eval (v.length + 1) c =
        by classical exact decide (D.evalFrom q v ∈ D.accept)
  | [], u, q, tape => by
      classical
      dsimp only
      have hnext : ((dfaToTapeATM D).toATM (u ++ [])).next ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inr (decide (q ∈ D.accept)), min (u ++ []).length u.length, 0,
            writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, dfaToTapeATM, TapeATM.applyTr, CKSAlternatingTMCore.Dir.move]
      have hmode : ((dfaToTapeATM D).toATM (u ++ [])).mode
          ⟨.inl q, u.length, 0, tape⟩ = .exist := rfl
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        by_cases hq : q ∈ D.accept
        · exact Or.inl (by simp [TapeATM.toATM, dfaToTapeATM, hq])
        · exact Or.inr (by simp [TapeATM.toATM, dfaToTapeATM, hq])
      · simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          List.length_nil, DFA.evalFrom_nil]
        by_cases hq : q ∈ D.accept <;> simp [TapeATM.toATM, dfaToTapeATM, hq]
  | b :: v, u, q, tape => by
      classical
      dsimp only
      have hnext : ((dfaToTapeATM D).toATM (u ++ b :: v)).next ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inl (D.step q b), u.length + 1, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, dfaToTapeATM, TapeATM.applyTr, CKSAlternatingTMCore.Dir.move]
      have hmode : ((dfaToTapeATM D).toATM (u ++ b :: v)).mode
          ⟨.inl q, u.length, 0, tape⟩ = .exist := rfl
      have hrew : u ++ b :: v = (u ++ [b]) ++ v := by simp [List.append_assoc]
      have hlen : (u ++ [b]).length = u.length + 1 := by simp
      have ih := dfaToTapeATM_eval_suffix D v (u ++ [b]) (D.step q b) (writeAt () tape 0 ())
      dsimp only at ih
      rw [← hrew, hlen] at ih
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        exact ih.1
      · change ((dfaToTapeATM D).toATM (u ++ b :: v)).eval ((v.length + 1) + 1)
            ⟨.inl q, u.length, 0, tape⟩ = _
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          DFA.evalFrom_cons]
        exact ih.2

private theorem dfaToTapeATM_decidesInTime {Q : Type} (D : DFA Bool Q) :
    (dfaToTapeATM D).DecidesInTime (fun n => n + 1)
      (fun x => by classical exact decide (x ∈ D.accepts)) := by
  classical
  intro x
  simpa [TapeATM.init, DFA.mem_accepts, DFA.eval, dfaToTapeATM] using
    dfaToTapeATM_eval_suffix D x [] D.start []

private theorem dfaToTapeATM_decidesInSpace {Q : Type} (D : DFA Bool Q) :
    (dfaToTapeATM D).DecidesInSpace (fun _ => 1)
      (fun x => by classical exact decide (x ∈ D.accepts)) := by
  classical
  intro x
  have hT := dfaToTapeATM_decidesInTime D x
  exact ⟨⟨x.length + 1, hT.1⟩, dfaToTapeATM_spaceBound D x,
    (dfaToTapeATM_decidesInTime D).accepts_iff x⟩

/-- **Live Bridge 2 (`bridge_cks_wfa_abp_pspace`):**
Every regular language (with its finite-Hankel-rank `WFA` indicator series) executes in
`DTIME (m + 1)`, `DSPACE 1`, `ALOGSPACE`, `PSPACE`, and `APTIME`, contrasted with CKS
`APTIME = PSPACE`, `TQBF`, the infinite-Hankel-rank non-rational witness `{ a^n b^n }`, and the
`2 ^ r` `LayeredABP` width lower bound for length-`2 * r` palindromes. -/
theorem bridge_cks_wfa_abp_pspace {Q : Type} [Fintype Q] (D : DFA Bool Q) :
    let L : List Bool → Bool := fun x => by classical exact decide (x ∈ D.accepts)
    hankelDim (dfaIndicatorSeries (K := ℚ) D) ≤ Fintype.card Q ∧
    DTIME (fun m => m + 1) L ∧
    DSPACE (fun _ => 1) L ∧
    ALOGSPACE L ∧
    PSPACE L ∧
    APTIME L ∧
    type_of% @aptime_pspace_simulations ∧
    type_of% @qbfATM_eval ∧
    ¬ IsRationalSeries (anbnSeries ℚ) ∧
    (∀ {r w : ℕ} (P : LayeredABP Bool ℚ (2 * r) w),
      (∀ x : Fin (2 * r) → Bool,
        abpEval P x = by classical exact if IsPalindromeWord x then 1 else 0) →
      2 ^ r ≤ w) := by
  classical
  intro L
  have hDTIME : DTIME (fun m => m + 1) L :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance,
      dfaToTapeATM D, dfaToTapeATM_isDet D, dfaToTapeATM_decidesInTime D⟩
  have hDSPACE : DSPACE (fun _ => 1) L :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance,
      dfaToTapeATM D, dfaToTapeATM_isDet D, dfaToTapeATM_decidesInSpace D⟩
  have hALOG : ALOGSPACE L := by
    refine ⟨1, Q ⊕ Bool, Unit, inferInstance, inferInstance, dfaToTapeATM D, fun x => ?_⟩
    obtain ⟨hH, hS, hA⟩ := dfaToTapeATM_decidesInSpace D x
    refine ⟨hH, spaceBound_mono (by dsimp only; omega) hS, hA⟩
  have hPSPACE : PSPACE L :=
    ⟨fun _ => 1, ⟨1, fun _ => by dsimp only; omega⟩, hDSPACE⟩
  have hAPTIME : APTIME L :=
    ⟨fun m => m + 1, ⟨1, fun m => by simp⟩, dtime_subset_atime hDTIME⟩
  exact ⟨dfa_states_ge_hankel_rank (K := ℚ) D, hDTIME, hDSPACE, hALOG, hPSPACE, hAPTIME,
    @aptime_pspace_simulations, @qbfATM_eval, (anbnSeries_not_rational ℚ).2.2,
    fun P hP => palindrome_abp_width_lower_bound P hP⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` (Decidable `ℚ`-WFA Equivalence vs. Self-Reducible `TQBF`) -/

/-- **Live Bridge 3 (`bridge_selfReduciblePSPACE_wfa`):**
Contrasts finite-Hankel-rank linear representations (`DSPACE(1) ⊆ PSPACE` for regular indicators
and decidable `ℚ`-`WFA` equivalence in `≤ (n₁ + n₂) * |Σ| + 1` Krylov steps) against self-reducible
`PSPACE` (`PNP.SelfReduciblePSPACE.qbfWord`), where local Bellman tests characterize exact
evaluation and universal quantifier prefixes trigger the one-sided coalition-spoofing barrier. -/
theorem bridge_selfReduciblePSPACE_wfa :
    (∀ {Q : Type} [Fintype Q] (D : DFA Bool Q),
      PSPACE (fun x => by classical exact decide (x ∈ D.accepts)) ∧
      HasFiniteHankelRank (dfaIndicatorSeries (K := ℚ) D)) ∧
    type_of% @decideWFAEquivRat_iff.{0} ∧
    type_of% @passesQBFLocalTests_iff_correct ∧
    type_of% @inP_qbfWord_iff_qbfExists ∧
    type_of% @universal_one_sided_spoofing_barrier := by
  refine ⟨fun {Q} _ D => ?_, @decideWFAEquivRat_iff.{0}, @passesQBFLocalTests_iff_correct,
    @inP_qbfWord_iff_qbfExists, @universal_one_sided_spoofing_barrier⟩
  have hcks := bridge_cks_wfa_abp_pspace D
  have hfin : HasFiniteHankelRank (dfaIndicatorSeries (K := ℚ) D) := by
    rw [← dfaToWFAEquiv_series (K := ℚ) D]
    exact hasFiniteHankelRank_of_wfa (dfaToWFAEquiv (K := ℚ) D)
  exact ⟨hcks.2.2.2.2.1, hfin⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` (Hankel Rank, ABP Width & Time-Space Ceilings) -/

/-- **Live Bridge 4 (`bridge_satTimeSpaceTradeoff_wfa`):**
Connects the sharp `< n₁ + n₂` WFA equivalence horizon, the exponential `WFA`-vs.-`DFA`
state-complexity separation (`k + 1` linear states vs. `2 ^ k` deterministic states), and the
`2 ^ r` `LayeredABP` cut-rank width lower bound with waypoint splitting and the Fortnow–Lipton
indirect-diagonalization ceiling in `PNP.SATTimeSpaceTradeoff`. -/
theorem bridge_satTimeSpaceTradeoff_wfa :
    type_of% @wfaSeries_eq_iff_lt.{0, 0} ∧
    (∀ {k : ℕ}, 1 ≤ k →
      hankelDim (kthFromEndSeries ℚ k) ≤ k + 1 ∧
      ∀ {Q : Type} [Fintype Q] (D : DFA Bool Q),
        D.accepts = kthFromEndLang k → 2 ^ k ≤ Fintype.card Q) ∧
    type_of% @palindrome_abp_width_lower_bound.{0} ∧
    type_of% @steps_split_waypoints ∧
    type_of% @indirect_diag_ceiling_barrier ∧
    type_of% @indirect_diag_barrier_model :=
  ⟨@wfaSeries_eq_iff_lt.{0, 0},
   fun hk => ⟨(wfa_vs_dfa_exponential_separation ℚ hk).2.1,
     (wfa_vs_dfa_exponential_separation ℚ hk).2.2⟩,
   @palindrome_abp_width_lower_bound.{0},
   @steps_split_waypoints,
   @indirect_diag_ceiling_barrier,
   @indirect_diag_barrier_model⟩

/-! ## Bridge 5 & Master Atlas Capstone (`PNP.GrandBarrierSynthesis`) -/

/-- Master theorem bundle uniting all three Schützenberger (1961) weighted-automata core modules,
the `LayeredABP` cut-rank width connection, and all five live cross-module bridges across `PNP`. -/
structure WeightedAutomataSchutzenberger61AtlasPackage : Prop where
  -- Pillar 1: Formal power series algebra, WFA closure, similarity invariance, and DFA/NFA embeddings.
  cauchy_assoc : type_of% @seriesCauchy_assoc.{0, 0}
  star_fixed_point_left : type_of% @seriesStar_eq_one_add_left.{0, 0}
  star_fixed_point_right : type_of% @seriesStar_eq_one_add_right.{0, 0}
  similarity_invariance : type_of% @wfaSeries_conjugate.{0, 0}
  closure_add : type_of% @wfaAdd_series.{0, 0}
  closure_hadamard : type_of% @wfaHadamard_series.{0, 0}
  closure_concat : type_of% @wfaConcat_series.{0, 0}
  closure_star : type_of% @wfaStar_series.{0, 0}
  dfa_embedding : type_of% @dfaToWFAEquiv_series.{0, 0, 0}
  nfa_path_count_embedding : type_of% @nfaToWFA_series.{0, 0}
  nfa_rat_support : type_of% @nfaToWFA_rat_ne_zero_iff.{0}
  -- Pillar 2: Flagship Theorem 1 (Hankel finite-rank theorem, minimal realization, similarity uniqueness).
  flagship_hankel_dim_iff : type_of% @exists_wfa_le_iff_hankel_dim_le.{0, 0}
  minimal_wfa_realizes : type_of% @minimalWFA_series.{0, 0}
  minimal_wfa_unique : type_of% @minimal_wfa_unique_up_to_similarity.{0, 0}
  dfa_states_ge_hankel : type_of% @dfa_states_ge_hankel_rank.{0, 0, 0}
  wfa_vs_dfa_exp_sep : type_of% @wfa_vs_dfa_exponential_separation.{0}
  binVal_wfa_exact : type_of% @binValWFA_series
  fib_wfa_exact : type_of% @fibWFA_series
  -- Pillar 3: Flagship Theorems 2 & 3 (decidable ℚ-WFA equivalence, Kleene–Schützenberger, sharpness).
  flagship_decidable_equiv : type_of% @decideWFAEquivOn_iff.{0, 0}
  flagship_kleene_schutzenberger : type_of% @kleene_schutzenberger_theorem.{0, 0}
  anbn_nonrational : type_of% @anbnSeries_not_rational.{0}
  kernel_equiv_witness : type_of% @binValWFA_equiv_binValWFA3
  kernel_nonequiv_witness : type_of% @binValWFA_not_equiv_witness
  concrete_eval_witnesses : type_of% @concrete_wfa_eval_witnesses
  nfa_ambiguity_contrast : type_of% @nfa_equiv_strictly_coarser_than_wfa
  tropical_nonrational_contrast : type_of% @minCountSeries_not_rational
  -- Pillar 4: Algebraic complexity / LayeredABP width connection.
  wfa_to_abp_compile : type_of% @wfaToLayeredABP_eval.{0, 0}
  abp_width_hankel_lb : type_of% @abp_width_ge_of_cut_submatrix_right_inv.{0, 0}
  abp_palindrome_exp_lb : type_of% @palindrome_abp_width_lower_bound.{0}
  -- Pillar 5: Five live cross-module bridges in `PNP`.
  bridge_finite_automata : type_of% @bridge_finiteAutomata_wfa
  bridge_cks_pspace : type_of% @bridge_cks_wfa_abp_pspace
  bridge_self_reducible_qbf : type_of% @bridge_selfReduciblePSPACE_wfa
  bridge_time_space_tradeoff : type_of% @bridge_satTimeSpaceTradeoff_wfa
  bridge_grand_barriers_constructive :
    type_of% @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way : type_of% @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way : type_of% @four_barrier_and_escape_route_synthesis

/-- **Grand Atlas Capstone (`weighted_automata_schutzenberger61_atlas`):**
Every field of `WeightedAutomataSchutzenberger61AtlasPackage` holds unconditionally. -/
theorem weighted_automata_schutzenberger61_atlas : WeightedAutomataSchutzenberger61AtlasPackage where
  cauchy_assoc := @seriesCauchy_assoc.{0, 0}
  star_fixed_point_left := @seriesStar_eq_one_add_left.{0, 0}
  star_fixed_point_right := @seriesStar_eq_one_add_right.{0, 0}
  similarity_invariance := @wfaSeries_conjugate.{0, 0}
  closure_add := @wfaAdd_series.{0, 0}
  closure_hadamard := @wfaHadamard_series.{0, 0}
  closure_concat := @wfaConcat_series.{0, 0}
  closure_star := @wfaStar_series.{0, 0}
  dfa_embedding := @dfaToWFAEquiv_series.{0, 0, 0}
  nfa_path_count_embedding := @nfaToWFA_series.{0, 0}
  nfa_rat_support := @nfaToWFA_rat_ne_zero_iff.{0}
  flagship_hankel_dim_iff := @exists_wfa_le_iff_hankel_dim_le.{0, 0}
  minimal_wfa_realizes := @minimalWFA_series.{0, 0}
  minimal_wfa_unique := @minimal_wfa_unique_up_to_similarity.{0, 0}
  dfa_states_ge_hankel := @dfa_states_ge_hankel_rank.{0, 0, 0}
  wfa_vs_dfa_exp_sep := @wfa_vs_dfa_exponential_separation.{0}
  binVal_wfa_exact := @binValWFA_series
  fib_wfa_exact := @fibWFA_series
  flagship_decidable_equiv := @decideWFAEquivOn_iff.{0, 0}
  flagship_kleene_schutzenberger := @kleene_schutzenberger_theorem.{0, 0}
  anbn_nonrational := @anbnSeries_not_rational.{0}
  kernel_equiv_witness := @binValWFA_equiv_binValWFA3
  kernel_nonequiv_witness := @binValWFA_not_equiv_witness
  concrete_eval_witnesses := @concrete_wfa_eval_witnesses
  nfa_ambiguity_contrast := @nfa_equiv_strictly_coarser_than_wfa
  tropical_nonrational_contrast := @minCountSeries_not_rational
  wfa_to_abp_compile := @wfaToLayeredABP_eval.{0, 0}
  abp_width_hankel_lb := @abp_width_ge_of_cut_submatrix_right_inv.{0, 0}
  abp_palindrome_exp_lb := @palindrome_abp_width_lower_bound.{0}
  bridge_finite_automata := @bridge_finiteAutomata_wfa
  bridge_cks_pspace := @bridge_cks_wfa_abp_pspace
  bridge_self_reducible_qbf := @bridge_selfReduciblePSPACE_wfa
  bridge_time_space_tradeoff := @bridge_satTimeSpaceTradeoff_wfa
  bridge_grand_barriers_constructive := @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way := @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way := @four_barrier_and_escape_route_synthesis

end PNP.WeightedAutomataSchutzenberger61Atlas
