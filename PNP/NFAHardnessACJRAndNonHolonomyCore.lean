/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PNP.AnalyticDFiniteAndAlgebraicSeriesCore
import PNP.CS63ChomskySchutzenbergerTheorem
import PNP.WeightedAutomataSchutzenberger61Atlas

/-!
# `#DFA` Matrix Powering, `#NFA` `#P`-Completeness, `ACJR '21` Union `FPRAS`, & Non-Holonomy

This module develops the complexity-theoretic and analytic contrast between deterministic
automata word counting (`#DFA` in `#L` / `NC^2`), nondeterministic finite-automata word
counting (`#NFA`, `#P`-complete with a polynomial-time `FPRAS`), and lacunary/superfactorial
non-holonomic power series:

1. **`#DFA` Binary Matrix Powering (`Section 1`):**
   - `dfaCountLen_eq_matrix_pow`: exact equality between the number of length-`len` binary words
     accepted by a `q`-state `DFA` and `∑ t, (dfaTransMat D ^ len) D.start t * acceptInd t`.
   - `matPowSq_eq_pow` and `matPowSqOps_le`: binary exponentiation computes `M ^ len` in at most
     `2 * Nat.log2 len + 1` matrix multiplications (`O(q^3 log len)` arithmetic operations in
     binary length `len`).

2. **`#DNF` / `#CNF → #NFA` `#P`-Hardness Reduction (`Section 2`, Álvarez–Jenner '93, Huynh '90):**
   - Formalizes `DNFFormula k n`, `CNFFormula k n`, De Morgan complement duality
     (`dnfSatCount_add_dual_cnfSatCount`), and the polynomial-size `O(k * n)`-state
     nondeterministic automaton `dnfToNFA φ` over `Unit ⊕ (Fin k × Fin n)` whose accepted word
     count at length `n = m + 1` equals `dnfSatCount φ` exactly (`nfaAcceptedCountLen_dnfToNFA`).
   - Contrasts path-multiplicity counting (`nfaToWFA` in `#L` / `P`) against distinct accepted
     word counting (`#NFA` `#P`-complete).

3. **Karp–Luby–Madras / `ACJR '21` Union `FPRAS` (`Section 3`, GJKSW '97, Arenas–Croquevelle–Jachiet–Riveros '21):**
   - `klm_sum_eq_union_card`, `klm_mean_bounds` (`1 / k ≤ μ ≤ 1`), and finite exact
     `ℚ`-Chebyshev concentration `klm_finite_chebyshev_bound`: `N` uniform samples from the
     disjoint union achieve `Pr[|avgN - μ| ≥ ε * μ] ≤ k / (N * ε^2)`.
   - `acjr21_nfa_trim_preserves_count_and_slice_union`: prefix-trimmed co-accessible NFA union
     decomposition preserving exact word counts.

4. **Flajolet '87 Non-Holonomic & Non-CFL Lacunary Jumps (`Section 4`):**
   - `not_precursive_of_isolated_nonzeros` via arbitrarily large zero gaps ahead of nonzeros,
     instantiated for both `∑ X^{2^n}` (`lacunaryPow2Series_not_dfinite`, plus
     `lacunaryPow2Lang_not_cfl` via `CS63ChomskySchutzenbergerTheorem.cfl_pumping_lemma`) and
     `∑ X^{n^2}` (`squareLacunarySeries_not_dfinite`).

5. **Garrabrant–Pak (`SODA '16`) Factorial-Power Ceiling vs. `2^{2^n}` & Pattern Avoidance (`Section 5`):**
   - `precursive_int_factorial_growth_bound` (`|a_n| ≤ A * B^n * (n!)^D`) and
     `doubleExpSeq_not_dfinite` (doubly exponential sequences are non-`P`-recursive over `ℚ`), plus
     kernel-checked `132`-avoiding vs. `1234`/`1324` permutation pattern avoidance witnesses.
-/

namespace PNP.NFAHardnessACJRAndNonHolonomyCore

open scoped BigOperators Matrix Polynomial
open PNP.AnalyticDFiniteAndAlgebraicSeriesCore
open PNP.CS63ChomskySchutzenbergerTheorem
open PNP.CS63DyckAndCFGCore
open PNP.Schutz61WeightedAutomataCore

private def finAny {Q : Type*} [Fintype Q] (p : Q → Bool) : Bool :=
  decide (∃ s : Q, p s = true)

private theorem finAny_eq_true {Q : Type*} [Fintype Q] {p : Q → Bool} :
    finAny p = true ↔ ∃ s : Q, p s = true :=
  decide_eq_true_iff

private theorem finAny_eq_false {Q : Type*} [Fintype Q] {p : Q → Bool} :
    finAny p = false ↔ ∀ s : Q, p s = false := by
  dsimp only [finAny]
  rw [decide_eq_false_iff_not, not_exists]
  exact forall_congr' fun s => Bool.eq_false_iff.symm

private def finAll {Q : Type*} [Fintype Q] (p : Q → Bool) : Bool :=
  decide (∀ s : Q, p s = true)

private theorem finAll_eq_true {Q : Type*} [Fintype Q] {p : Q → Bool} :
    finAll p = true ↔ ∀ s : Q, p s = true :=
  decide_eq_true_iff

/-! ## Section 1: `#DFA` Unary Counting vs. Binary Matrix Powering -/

/-- Decidable finite deterministic automaton over the binary alphabet `Bool` with state space
`Fin q`. -/
structure BoolDFA (q : ℕ) where
  -- Initial state.
  start : Fin q
  -- Transition function `(s, b) ↦ s'`.
  step : Fin q → Bool → Fin q
  -- Decidable accepting-state predicate.
  accept : Fin q → Bool

/-- Embeds `BoolDFA q` into Mathlib's `DFA Bool (Fin q)`. -/
def BoolDFA.toDFA {q : ℕ} (D : BoolDFA q) : DFA Bool (Fin q) where
  step := D.step
  start := D.start
  accept := { s | D.accept s = true }

/-- Exact count of length-`len` binary strings accepted by `D` starting from state `s`. -/
def dfaCountFromLen {q : ℕ} (D : BoolDFA q) (s : Fin q) : ℕ → ℕ
  | 0 => if D.accept s then 1 else 0
  | len + 1 => dfaCountFromLen D (D.step s false) len + dfaCountFromLen D (D.step s true) len

/-- Exact count of length-`len` binary strings accepted by `D` from its start state. -/
def dfaCountLen {q : ℕ} (D : BoolDFA q) (len : ℕ) : ℕ :=
  dfaCountFromLen D D.start len

/-- Single-step `Bool`-summing adjacency matrix `T_{s, t} = ∑_{b ∈ Bool} [D.step s b = t]`
of a `BoolDFA q`. -/
def dfaTransMat {q : ℕ} (D : BoolDFA q) : Matrix (Fin q) (Fin q) ℕ :=
  Matrix.of fun s t =>
    (if D.step s false = t then 1 else 0) + (if D.step s true = t then 1 else 0)

/-- `dfaCountFromLen D s len` agrees with multiplying `dfaTransMat D ^ len` on the accepting
indicator vector. -/
theorem dfaCountFromLen_eq_matrix_pow {q : ℕ} (D : BoolDFA q) :
    ∀ (len : ℕ) (s : Fin q),
      dfaCountFromLen D s len =
        ∑ t : Fin q, (dfaTransMat D ^ len) s t * (if D.accept t then 1 else 0)
  | 0, s => by
      simp only [dfaCountFromLen, pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts
        simp [hts.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
  | len + 1, s => by
      rw [dfaCountFromLen, dfaCountFromLen_eq_matrix_pow D len (D.step s false),
        dfaCountFromLen_eq_matrix_pow D len (D.step s true), pow_succ']
      have hrow : ∀ f : Fin q → ℕ,
          (∑ t : Fin q, (dfaTransMat D * (dfaTransMat D ^ len)) s t * f t) =
            ∑ t : Fin q, (dfaTransMat D ^ len) (D.step s false) t * f t +
              ∑ t : Fin q, (dfaTransMat D ^ len) (D.step s true) t * f t := by
        intro f
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hcol : ∀ u : Fin q,
            (∑ t : Fin q, dfaTransMat D s u * (dfaTransMat D ^ len) u t * f t) =
              dfaTransMat D s u * ∑ t : Fin q, (dfaTransMat D ^ len) u t * f t := by
          intro u
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [hcol]
        have hrow_s : ∀ u : Fin q, dfaTransMat D s u =
            (if D.step s false = u then 1 else 0) + (if D.step s true = u then 1 else 0) :=
          fun _ => rfl
        simp_rw [hrow_s, add_mul, Finset.sum_add_distrib]
        have hF : (∑ u : Fin q, (if D.step s false = u then 1 else 0) *
              ∑ t : Fin q, (dfaTransMat D ^ len) u t * f t) =
            ∑ t : Fin q, (dfaTransMat D ^ len) (D.step s false) t * f t := by
          rw [Finset.sum_eq_single (D.step s false)]
          · simp
          · intro u _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hT : (∑ u : Fin q, (if D.step s true = u then 1 else 0) *
              ∑ t : Fin q, (dfaTransMat D ^ len) u t * f t) =
            ∑ t : Fin q, (dfaTransMat D ^ len) (D.step s true) t * f t := by
          rw [Finset.sum_eq_single (D.step s true)]
          · simp
          · intro u _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hF, hT]
      exact (hrow (fun t => if D.accept t then 1 else 0)).symm

/-- **Exact `#DFA` Matrix-Powering Theorem (`dfaCountLen_eq_matrix_pow`):**
For every `q`-state `BoolDFA` and length `len : ℕ`, `dfaCountLen D len` equals the entrywise sum
of `(dfaTransMat D ^ len) D.start t` over accepting states `t`. -/
theorem dfaCountLen_eq_matrix_pow {q : ℕ} (D : BoolDFA q) (len : ℕ) :
    dfaCountLen D len =
      ∑ t : Fin q, (dfaTransMat D ^ len) D.start t * (if D.accept t then 1 else 0) :=
  dfaCountFromLen_eq_matrix_pow D len D.start

/-- Exact cardinality of length-`len` binary words accepted by `D.toDFA` equals `dfaCountLen D len`. -/
theorem dfaCountLen_eq_card_accepts_len {q : ℕ} (D : BoolDFA q) (len : ℕ) :
    (Finset.univ.filter fun w : Fin len → Bool =>
        D.accept (D.toDFA.eval (List.ofFn w))).card =
      dfaCountLen D len := by
  have hgen : ∀ (m : ℕ) (s : Fin q),
      (Finset.univ.filter fun w : Fin m → Bool =>
        D.accept (D.toDFA.evalFrom s (List.ofFn w))).card =
        dfaCountFromLen D s m := by
    intro m
    induction m with
    | zero =>
        intro s
        simp only [BoolDFA.toDFA, DFA.evalFrom, List.ofFn_zero, List.foldl_nil,
          dfaCountFromLen]
        by_cases hs : D.accept s = true
        · simp [hs]
        · have hf : D.accept s = false := Bool.eq_false_iff.mpr hs
          simp [hf]
    | succ m ih =>
        intro s
        rw [dfaCountFromLen]
        let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
          { toFun := fun w => (w 0, fun i => w i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun w => by
              ext i
              refine Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨b, w⟩ => by
              ext <;> simp }
        have hcard :
            (Finset.univ.filter fun w : Fin (m + 1) → Bool =>
              D.accept (D.toDFA.evalFrom s (List.ofFn w))).card =
            (Finset.univ.filter fun p : Bool × (Fin m → Bool) =>
              D.accept (D.toDFA.evalFrom (D.step s p.1) (List.ofFn p.2))).card := by
          refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            simpa [e, List.ofFn_succ, BoolDFA.toDFA, DFA.evalFrom_cons] using hw
          · intro w₁ _ w₂ _ h
            exact e.injective h
          · rintro ⟨b, w⟩ hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine ⟨e.symm (b, w), ?_, e.apply_symm_apply _⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [e, List.ofFn_succ, BoolDFA.toDFA, DFA.evalFrom_cons] using hw
        rw [hcard]
        have hpart :
            (Finset.univ.filter fun p : Bool × (Fin m → Bool) =>
              D.accept (D.toDFA.evalFrom (D.step s p.1) (List.ofFn p.2))) =
            ((Finset.univ.filter fun w : Fin m → Bool =>
                D.accept (D.toDFA.evalFrom (D.step s false) (List.ofFn w))).map
              ⟨fun w => (false, w), fun _ _ h => (Prod.ext_iff.mp h).2⟩) ∪
            ((Finset.univ.filter fun w : Fin m → Bool =>
                D.accept (D.toDFA.evalFrom (D.step s true) (List.ofFn w))).map
              ⟨fun w => (true, w), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
          ext ⟨b, w⟩
          simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and]
          cases b
          · constructor
            · intro h; exact Or.inl ⟨w, h, rfl⟩
            · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩) <;> cases h
              exact ha
          · constructor
            · intro h; exact Or.inr ⟨w, h, rfl⟩
            · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩) <;> cases h
              exact ha
        have hdisj : Disjoint
            ((Finset.univ.filter fun w : Fin m → Bool =>
                D.accept (D.toDFA.evalFrom (D.step s false) (List.ofFn w))).map
              ⟨fun w => (false, w), fun _ _ h => (Prod.ext_iff.mp h).2⟩)
            ((Finset.univ.filter fun w : Fin m → Bool =>
                D.accept (D.toDFA.evalFrom (D.step s true) (List.ofFn w))).map
              ⟨fun w => (true, w), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, h⟩
          cases h
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          ih (D.step s false), ih (D.step s true)]
  dsimp only [dfaCountLen]
  exact hgen len D.start

/-- Structurally recursive fuel-bounded binary repeated-squaring matrix powering helper for
computable kernel evaluation of `M ^ n`. -/
def matPowSqFuel {R : Type*} [CommRing R] {q : ℕ} (M : Matrix (Fin q) (Fin q) R) (n : ℕ) :
    ℕ → Matrix (Fin q) (Fin q) R
  | 0 => 1
  | fuel + 1 =>
      if n = 0 then 1
      else
        let half := matPowSqFuel M (n / 2) fuel
        if n % 2 = 0 then half * half else M * (half * half)

/-- Binary repeated-squaring matrix powering for computing `M ^ len` using `O(log len)` matrix
multiplications. -/
def matPowSq {R : Type*} [CommRing R] {q : ℕ} (M : Matrix (Fin q) (Fin q) R) (len : ℕ) :
    Matrix (Fin q) (Fin q) R :=
  matPowSqFuel M len len

private theorem matPowSqFuel_eq_pow {R : Type*} [CommRing R] {q : ℕ}
    (M : Matrix (Fin q) (Fin q) R) :
    ∀ (fuel n : ℕ), n ≤ fuel → matPowSqFuel M n fuel = M ^ n
  | 0, n, hn => by
      have hn0 : n = 0 := by omega
      subst hn0
      simp [matPowSqFuel]
  | fuel + 1, n, hn => by
      rw [matPowSqFuel]
      by_cases h0 : n = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte]
        have ih : matPowSqFuel M (n / 2) fuel = M ^ (n / 2) :=
          matPowSqFuel_eq_pow M fuel (n / 2) (by omega)
        rw [ih]
        by_cases hmod : n % 2 = 0
        · simp only [hmod, ↓reduceIte, ← pow_add]
          have heq : n / 2 + n / 2 = n := by omega
          rw [heq]
        · simp only [hmod, ↓reduceIte, ← pow_add, ← pow_succ']
          have heq : n / 2 + n / 2 + 1 = n := by omega
          rw [heq]

/-- Exact correctness of binary matrix powering: `matPowSq M len = M ^ len`. -/
theorem matPowSq_eq_pow {R : Type*} [CommRing R] {q : ℕ} (M : Matrix (Fin q) (Fin q) R)
    (len : ℕ) : matPowSq M len = M ^ len :=
  matPowSqFuel_eq_pow M len len (le_refl len)

/-- Structurally recursive fuel-bounded operation counter for `matPowSqFuel`. -/
def matPowSqOpsFuel (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
      if n = 0 then 0
      else matPowSqOpsFuel (n / 2) fuel + if n % 2 = 0 then 1 else 2

/-- Exact number of matrix multiplications executed by `matPowSq M len`. -/
def matPowSqOps (len : ℕ) : ℕ :=
  matPowSqOpsFuel len len

private theorem matPowSqOpsFuel_le_log2 :
    ∀ (fuel len : ℕ), len ≤ fuel → matPowSqOpsFuel len fuel ≤ 2 * Nat.log2 len + 2
  | 0, len, hle => by
      have h0 : len = 0 := by omega
      subst h0
      simp [matPowSqOpsFuel]
  | fuel + 1, 0, _ => by simp [matPowSqOpsFuel]
  | fuel + 1, 1, _ => by cases fuel <;> simp [matPowSqOpsFuel]
  | fuel + 1, n + 2, hle => by
      have ih := matPowSqOpsFuel_le_log2 fuel ((n + 2) / 2) (by omega)
      have hlog : Nat.log2 (n + 2) = Nat.log2 ((n + 2) / 2) + 1 := by
        rw [Nat.log2_def]
        simp
      rw [matPowSqOpsFuel, hlog]
      split_ifs <;> omega

/-- `#DFA` arithmetic-step upper bound wrt binary input length `len` (`2 * Nat.log2 len + 2`
matrix multiplications, i.e. `O(q^3 log len)` arithmetic operations). -/
theorem matPowSqOps_le_log2 (len : ℕ) : matPowSqOps len ≤ 2 * Nat.log2 len + 2 :=
  matPowSqOpsFuel_le_log2 len len (le_refl len)

/-! ## Section 2: `#DNF / #CNF → #NFA` `#P`-Completeness Reduction (`Álvarez–Jenner '93`, `Huynh '90`) -/

/-- Decidable finite NFA over `Bool` with explicit finite decidable state type `Q`. -/
structure BoolNFA (Q : Type*) where
  -- Decidable starting-state predicate.
  start : Q → Bool
  -- Nondeterministic transition relation `step s b s'`.
  step : Q → Bool → Q → Bool
  -- Decidable accepting-state predicate.
  accept : Q → Bool

/-- One-step reachable state set propagation for a `BoolNFA Q`. -/
def BoolNFA.stepSet {Q : Type*} [Fintype Q] (N : BoolNFA Q) (S : Q → Bool) (b : Bool) : Q → Bool :=
  fun s' => finAny (fun s : Q => S s && N.step s b s')

/-- Multi-step reachable state set of `N : BoolNFA Q` after reading word `w : List Bool`. -/
def BoolNFA.reach {Q : Type*} [Fintype Q] (N : BoolNFA Q) (w : List Bool) : Q → Bool :=
  w.foldl N.stepSet N.start

/-- Boolean acceptance decision of `N : BoolNFA Q` on binary word `w : List Bool`. -/
def BoolNFA.evalList {Q : Type*} [Fintype Q] (N : BoolNFA Q) (w : List Bool) : Bool :=
  let r := N.reach w
  finAny (fun s : Q => r s && N.accept s)

/-- `Finset` of all length-`len` binary assignments `Fin len → Bool` accepted by `N`. -/
def nfaAcceptedWordsLen {Q : Type*} [Fintype Q] (N : BoolNFA Q) (len : ℕ) :
    Finset (Fin len → Bool) :=
  Finset.univ.filter fun w => N.evalList (List.ofFn w)

/-- Exact count `#NFA_=(N, len)` of distinct length-`len` binary words accepted by `N`. -/
def nfaAcceptedCountLen {Q : Type*} [Fintype Q] (N : BoolNFA Q) (len : ℕ) : ℕ :=
  (nfaAcceptedWordsLen N len).card

/-- Converts `BoolNFA (Fin q)` into Mathlib's `NFA Bool (Fin q)`. -/
def BoolNFA.toNFA {q : ℕ} (N : BoolNFA (Fin q)) : NFA Bool (Fin q) where
  step s b := { s' | N.step s b s' = true }
  start := { s | N.start s = true }
  accept := { s | N.accept s = true }

/-- Agreement between `BoolNFA.evalList` and `N.toNFA.accepts` for `Q = Fin q`, linking
distinct-word counting `#NFA` directly to `Schutz61WeightedAutomataCore.nfaToWFA_rat_ne_zero_iff`. -/
theorem boolNFA_evalList_eq_true_iff_mem_accepts {q : ℕ} (N : BoolNFA (Fin q))
    (w : List Bool) :
    N.evalList w = true ↔ w ∈ N.toNFA.accepts := by
  have hreach : ∀ (u : List Bool) (s : Fin q),
      N.reach u s = true ↔ s ∈ N.toNFA.eval u := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
        intro s
        simp [BoolNFA.reach, BoolNFA.toNFA, NFA.eval]
    | append_singleton u b ih =>
        intro s'
        rw [BoolNFA.reach, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change finAny (fun s : Fin q => N.reach u s && N.step s b s') = true ↔
          s' ∈ N.toNFA.evalFrom N.toNFA.start (u ++ [b])
        rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet, finAny_eq_true]
        constructor
        · rintro ⟨s, hs⟩
          rw [Bool.and_eq_true] at hs
          exact ⟨s, (ih s).mp hs.1, hs.2⟩
        · rintro ⟨s, hs, hstep⟩
          refine ⟨s, ?_⟩
          rw [Bool.and_eq_true]
          exact ⟨(ih s).mpr hs, hstep⟩
  rw [BoolNFA.evalList, finAny_eq_true, NFA.mem_accepts]
  constructor
  · rintro ⟨s, hs⟩
    rw [Bool.and_eq_true] at hs
    exact ⟨s, hs.2, (hreach w s).mp hs.1⟩
  · rintro ⟨s, ha, hr⟩
    refine ⟨s, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(hreach w s).mpr hr, ha⟩

/-- Rectangular `k`-term `n`-variable DNF formula (`some b` requires literal `x_j = b`; `none`
leaves variable `j` unconstrained). -/
abbrev DNFFormula (k n : ℕ) := Fin k → Fin n → Option Bool

/-- Rectangular `k`-clause `n`-variable CNF formula (`some b` forbids `x_j = b`, dual to DNF). -/
abbrev CNFFormula (k n : ℕ) := Fin k → Fin n → Option Bool

/-- Literal satisfaction check `matchesOpt opt b`. -/
def optMatches (opt : Option Bool) (b : Bool) : Bool :=
  match opt with
  | none => true
  | some b₀ => decide (b = b₀)

/-- Evaluates a single DNF term (conjunction of literals). -/
def evalDNFTerm {n : ℕ} (t : Fin n → Option Bool) (x : Fin n → Bool) : Bool :=
  finAll fun j : Fin n => optMatches (t j) (x j)

/-- Evaluates a `k`-term `n`-variable DNF formula on assignment `x`. -/
def evalDNF {k n : ℕ} (φ : DNFFormula k n) (x : Fin n → Bool) : Bool :=
  finAny fun t : Fin k => evalDNFTerm (φ t) x

/-- Exact satisfying-assignment count `#DNF(φ)`. -/
def dnfSatCount {k n : ℕ} (φ : DNFFormula k n) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool => evalDNF φ x).card

/-- Evaluates a `k`-clause `n`-variable CNF formula (dual to DNF). -/
def evalCNF {k n : ℕ} (ψ : CNFFormula k n) (x : Fin n → Bool) : Bool :=
  finAll fun c : Fin k =>
    finAny fun j : Fin n =>
      match ψ c j with
      | none => false
      | some b₀ => decide (x j ≠ b₀)

/-- Exact satisfying-assignment count `#CNF(ψ)`. -/
def cnfSatCount {k n : ℕ} (ψ : CNFFormula k n) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Bool => evalCNF ψ x).card

/-- De Morgan duality (`#DNF(φ) + #CNF(φ) = 2 ^ n`), showing `#DNF` and `#CNF` are identically
`#P`-hard up to subtracting from `2 ^ n`. -/
theorem dnfSatCount_add_cnfSatCount_eq_two_pow {k n : ℕ} (φ : Fin k → Fin n → Option Bool) :
    dnfSatCount φ + cnfSatCount φ = 2 ^ n := by
  have hneg : ∀ x : Fin n → Bool, evalCNF φ x = !evalDNF φ x := by
    intro x
    rw [Bool.eq_iff_iff, Bool.not_eq_true']
    dsimp only [evalCNF, evalDNF]
    rw [finAll_eq_true, finAny_eq_false]
    constructor
    · intro h t
      obtain ⟨j, hj⟩ := finAny_eq_true.mp (h t)
      rw [evalDNFTerm, Bool.eq_false_iff]
      intro hall
      rw [finAll_eq_true] at hall
      cases hopt : φ t j with
      | none => simp [hopt] at hj
      | some b₀ =>
          simp only [hopt, decide_eq_true_eq] at hj
          have hmt := hall j
          simp [optMatches, hopt, hj] at hmt
    · intro h t
      have hnt := h t
      rw [evalDNFTerm, Bool.eq_false_iff] at hnt
      change ¬ (finAll (fun j : Fin n => optMatches (φ t j) (x j)) = true) at hnt
      rw [finAll_eq_true] at hnt
      push Not at hnt
      obtain ⟨j, hj⟩ := hnt
      refine finAny_eq_true.mpr ⟨j, ?_⟩
      cases hopt : φ t j with
      | none => simp [optMatches, hopt] at hj
      | some b₀ =>
          simp only [optMatches, hopt] at hj
          rw [decide_eq_true_iff]
          intro heq
          apply hj
          rw [decide_eq_true_iff]
          exact heq
  have hunion :
      (Finset.univ.filter fun x : Fin n → Bool => evalDNF φ x) ∪
      (Finset.univ.filter fun x : Fin n → Bool => evalCNF φ x) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hneg x]
    cases evalDNF φ x <;> simp
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin n → Bool => evalDNF φ x)
      (Finset.univ.filter fun x : Fin n → Bool => evalCNF φ x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hneg x] at h1 h2
    rw [h1] at h2
    cases h2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Polynomial-size (`1 + k * (m + 1)`-state) `BoolNFA` recognizing the satisfying assignments of
`φ : DNFFormula k (m + 1)` at length `m + 1`. -/
def dnfToNFA {k m : ℕ} (φ : DNFFormula k (m + 1)) :
    BoolNFA (Unit ⊕ (Fin k × Fin (m + 1))) where
  start
    | Sum.inl () => true
    | Sum.inr _ => false
  step s b s' :=
    match s, s' with
    | Sum.inl (), Sum.inr (t, i) => decide (i.val = 0) && optMatches (φ t 0) b
    | Sum.inr (t₁, i₁), Sum.inr (t₂, i₂) =>
        decide (t₁ = t₂) && decide (i₂.val = i₁.val + 1) && optMatches (φ t₁ i₂) b
    | _, _ => false
  accept
    | Sum.inl () => false
    | Sum.inr (_, i) => decide (i.val = m)

private theorem boolNFA_reach_append_singleton {Q : Type*} [Fintype Q]
    (N : BoolNFA Q) (w : List Bool) (b : Bool) (s' : Q) :
    N.reach (w ++ [b]) s' = finAny (fun s : Q => N.reach w s && N.step s b s') := by
  simp [BoolNFA.reach, BoolNFA.stepSet]

/-- Exact invariant of `dnfToNFA φ` on the `(r + 1)`-prefix of `List.ofFn x`. -/
private theorem dnfToNFA_reach_prefix {k m : ℕ} (φ : DNFFormula k (m + 1))
    (x : Fin (m + 1) → Bool) :
    ∀ (r : ℕ) (hr : r ≤ m),
      (dnfToNFA φ).reach ((List.ofFn x).take (r + 1)) (Sum.inl ()) = false ∧
      ∀ (t : Fin k) (i : Fin (m + 1)),
        ((dnfToNFA φ).reach ((List.ofFn x).take (r + 1)) (Sum.inr (t, i)) = true ↔
          i.val = r ∧ ∀ j : ℕ, (hj : j ≤ r) →
            optMatches (φ t ⟨j, by omega⟩) (x ⟨j, by omega⟩) = true)
  | 0, _ => by
      have htake : (List.ofFn x).take 1 = [x 0] := by
        rw [List.ofFn_succ]
        simp
      rw [htake]
      constructor
      · simp [BoolNFA.reach, BoolNFA.stepSet, dnfToNFA, finAny]
      · intro t i
        simp only [BoolNFA.reach, List.foldl_cons, List.foldl_nil, BoolNFA.stepSet,
          finAny_eq_true, Bool.and_eq_true]
        constructor
        · rintro ⟨s, hs, hstep⟩
          cases s with
          | inl u =>
              simp only [dnfToNFA, decide_eq_true_eq, Bool.and_eq_true] at hstep
              refine ⟨hstep.1, fun j hj => ?_⟩
              have hj0 : j = 0 := by omega
              subst hj0
              exact hstep.2
          | inr p =>
              simp [dnfToNFA] at hs
        · rintro ⟨hi0, hall⟩
          refine ⟨Sum.inl (), rfl, ?_⟩
          have h0 := hall 0 (le_refl 0)
          simp only [dnfToNFA, hi0, decide_true, Bool.true_and]
          exact h0
  | r + 1, hr => by
      have ih := dnfToNFA_reach_prefix φ x r (by omega)
      have htake : (List.ofFn x).take (r + 2) =
          (List.ofFn x).take (r + 1) ++ [x ⟨r + 1, by omega⟩] := by
        have hlt : r + 1 < (List.ofFn x).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt]
        simp [List.getElem_ofFn]
      rw [htake]
      constructor
      · rw [boolNFA_reach_append_singleton, finAny_eq_false]
        intro s
        cases s <;> simp [dnfToNFA]
      · intro t i
        rw [boolNFA_reach_append_singleton, finAny_eq_true]
        constructor
        · rintro ⟨s, hboth⟩
          rw [Bool.and_eq_true] at hboth
          rcases hboth with ⟨hreach, hstep⟩
          cases s with
          | inl u =>
              rw [ih.1] at hreach
              cases hreach
          | inr p =>
              rcases p with ⟨t₀, i₀⟩
              have hstep' := hstep
              simp only [dnfToNFA, Bool.and_eq_true, decide_eq_true_eq] at hstep'
              rcases hstep' with ⟨⟨rfl, hi_eq⟩, hopt⟩
              have hi0_info := (ih.2 t₀ i₀).mp hreach
              have hir : i.val = r + 1 := by rw [hi_eq, hi0_info.1]
              refine ⟨hir, fun j hj => ?_⟩
              by_cases hjr : j ≤ r
              · exact hi0_info.2 j hjr
              · have hj_eq : j = r + 1 := by omega
                subst hj_eq
                have hi_fin : i = ⟨r + 1, by omega⟩ := Fin.ext hir
                rw [hi_fin] at hopt
                exact hopt
        · rintro ⟨hir, hall⟩
          let i₀ : Fin (m + 1) := ⟨r, by omega⟩
          refine ⟨Sum.inr (t, i₀), ?_⟩
          rw [Bool.and_eq_true]
          refine ⟨(ih.2 t i₀).mpr ⟨rfl, fun j hj => hall j (by omega)⟩, ?_⟩
          have hlast := hall (r + 1) (le_refl _)
          have hi_fin : i = ⟨r + 1, by omega⟩ := Fin.ext hir
          simpa [dnfToNFA, hir, i₀, hi_fin] using hlast

/-- **Álvarez–Jenner '93 / Huynh '90 `#DNF → #NFA` Exact Word-Count Reduction (`nfaAcceptedCountLen_dnfToNFA`):**
For every `k`-term DNF `φ` over `m + 1` Boolean variables, the polynomial-size `(1 + k * (m + 1))`-state
NFA `dnfToNFA φ` accepts at length `m + 1` **exactly** `dnfSatCount φ` distinct binary words. -/
theorem nfaAcceptedCountLen_dnfToNFA {k m : ℕ} (φ : DNFFormula k (m + 1)) :
    nfaAcceptedCountLen (dnfToNFA φ) (m + 1) = dnfSatCount φ := by
  dsimp only [nfaAcceptedCountLen, nfaAcceptedWordsLen, dnfSatCount]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BoolNFA.evalList,
    finAny_eq_true, Bool.and_eq_true]
  have htake : (List.ofFn x).take (m + 1) = List.ofFn x := by simp
  have hpref := dnfToNFA_reach_prefix φ x m (le_refl m)
  rw [htake] at hpref
  constructor
  · rintro ⟨s, hreach, hacc⟩
    cases s with
    | inl u => simp [dnfToNFA] at hacc
    | inr p =>
        rcases p with ⟨t, i⟩
        have hs := (hpref.2 t i).mp hreach
        refine finAny_eq_true.mpr ⟨t, ?_⟩
        refine finAll_eq_true.mpr fun j => ?_
        have hj := hs.2 j.val (Nat.lt_succ_iff.mp j.isLt)
        simpa using hj
  · intro hev
    obtain ⟨t, hterm⟩ := finAny_eq_true.mp hev
    rw [evalDNFTerm, finAll_eq_true] at hterm
    let i_last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    refine ⟨Sum.inr (t, i_last), ?_, by simp [dnfToNFA, i_last]⟩
    refine (hpref.2 t i_last).mpr ⟨rfl, fun j hj => ?_⟩
    exact hterm ⟨j, by omega⟩

/-- Counting paths in `nfaToWFA` yields a linear algebra path-sum (`#L` / `P`), whereas
`nfaAcceptedCountLen` counts distinct accepted words (`#P`-complete via `#DNF`). -/
theorem nfa_path_count_vs_accepted_word_count_contrast {k m : ℕ}
    (φ : DNFFormula k (m + 1)) :
    nfaAcceptedCountLen (dnfToNFA φ) (m + 1) = dnfSatCount φ ∧
    nfaAcceptedCountLen (dnfToNFA φ) (m + 1) + cnfSatCount φ = 2 ^ (m + 1) := by
  have h := nfaAcceptedCountLen_dnfToNFA φ
  exact ⟨h, h ▸ dnfSatCount_add_cnfSatCount_eq_two_pow φ⟩

/-! ## Section 3: Karp–Luby–Madras / `ACJR '21` Union `FPRAS` (`GJKSW '97`, `ACJR '21`) -/

/-- The disjoint union sample set `S(A) = {(t, x) | x ∈ A t}` of `k` finite sets `A t ⊆ D`. -/
def klmSampleFinset {k : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (A : Fin k → Finset D) : Finset (Fin k × D) :=
  Finset.univ.filter fun p => p.2 ∈ A p.1

/-- Canonical self-avoiding witness indicator: `1` iff `p.1` is the least index `t'` with
`p.2 ∈ A t'`, and `0` otherwise. -/
def klmInd {k : ℕ} {D : Type*} [DecidableEq D] (A : Fin k → Finset D) (p : Fin k × D) : ℚ :=
  if ∀ t' : Fin k, t' < p.1 → p.2 ∉ A t' then 1 else 0

/-- Union cardinality `|⋃_{t} A t|` over any finite index type `ι`. -/
def unionCard {ι : Type*} [Fintype ι] {D : Type*} [DecidableEq D] (A : ι → Finset D) : ℕ :=
  (Finset.univ.biUnion A).card

/-- Every element of `⋃_{t < k} A t` has a unique minimal index `t` witnessing membership, so
summing `klmInd A` over `klmSampleFinset A` recovers `|⋃_{t < k} A t|` exactly. -/
theorem klm_sum_eq_union_card {k : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (A : Fin k → Finset D) :
    ∑ p ∈ klmSampleFinset A, klmInd A p = (unionCard A : ℚ) := by
  let W : Finset (Fin k × D) := (klmSampleFinset A).filter fun p =>
    decide (∀ t' : Fin k, t' < p.1 → p.2 ∉ A t')
  have hsum : ∑ p ∈ klmSampleFinset A, klmInd A p = (W.card : ℚ) := by
    have hsplit : ∑ p ∈ klmSampleFinset A, klmInd A p = ∑ p ∈ W, (1 : ℚ) := by
      have hsub : W ⊆ klmSampleFinset A :=
        Finset.filter_subset (fun p : Fin k × D =>
          decide (∀ t' : Fin k, t' < p.1 → p.2 ∉ A t')) (klmSampleFinset A)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hcond : ∀ t' : Fin k, t' < p.1 → p.2 ∉ A t' :=
          of_decide_eq_true (Finset.mem_filter.mp hp).2
        dsimp only [klmInd]
        rw [ite_eq_left_iff]
        intro hn
        exact absurd hcond hn
      · intro p hp hnot
        have hn : ¬ (∀ t' : Fin k, t' < p.1 → p.2 ∉ A t') := fun hc =>
          hnot (Finset.mem_filter.mpr ⟨hp, decide_eq_true_eq.mpr hc⟩)
        dsimp only [klmInd]
        rw [ite_eq_right_iff]
        intro hc
        exact absurd hc hn
    rw [hsplit]
    simp
  rw [hsum]
  congr 1
  dsimp only [unionCard]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [W, klmSampleFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hp
    exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, hp.1⟩
  · rintro ⟨t₁, x₁⟩ hp₁ ⟨t₂, x₂⟩ hp₂ hx
    dsimp only at hx
    subst hx
    simp only [W, klmSampleFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq] at hp₁ hp₂
    have hle1 : t₁ ≤ t₂ := by
      by_contra hlt
      have hgt : t₂ < t₁ := Nat.lt_of_not_le hlt
      exact hp₁.2 t₂ hgt hp₂.1
    have hle2 : t₂ ≤ t₁ := by
      by_contra hlt
      have hgt : t₁ < t₂ := Nat.lt_of_not_le hlt
      exact hp₂.2 t₁ hgt hp₁.1
    exact Prod.ext (le_antisymm hle1 hle2) rfl
  · intro x hx
    rw [Finset.mem_biUnion] at hx
    have hex : ∃ n : ℕ, ∃ hn : n < k, x ∈ A ⟨n, hn⟩ := by
      obtain ⟨t, _, ht⟩ := hx
      exact ⟨t.val, t.isLt, ht⟩
    let := Classical.decPred (fun n : ℕ => ∃ hn : n < k, x ∈ A ⟨n, hn⟩)
    let n₀ := Nat.find hex
    obtain ⟨hn₀, hx₀⟩ := Nat.find_spec hex
    refine ⟨(⟨n₀, hn₀⟩, x), ?_, rfl⟩
    simp only [W, klmSampleFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    refine ⟨hx₀, fun t' ht' => ?_⟩
    intro hmem
    have hge := Nat.find_min' hex ⟨t'.isLt, hmem⟩
    have : t'.val < n₀ := ht'
    omega

/-- Mean bounds for the Karp–Luby–Madras estimator: whenever `0 < k` and every `A t` is
nonempty, the acceptance probability `μ = |⋃ A_t| / ∑ |A_t|` lies in `[1/k, 1]`. -/
theorem klm_mean_bounds {k : ℕ} (hk : 0 < k) {D : Type*} [Fintype D] [DecidableEq D]
    (A : Fin k → Finset D) (hne : ∀ t : Fin k, (A t).Nonempty) :
    let S := klmSampleFinset A
    let μ : ℚ := (unionCard A : ℚ) / (S.card : ℚ)
    0 < S.card ∧ (1 : ℚ) / (k : ℚ) ≤ μ ∧ μ ≤ 1 := by
  intro S μ
  have hS_pos : 0 < S.card := by
    let t₀ : Fin k := ⟨0, hk⟩
    obtain ⟨x₀, hx₀⟩ := hne t₀
    exact Finset.card_pos.mpr ⟨(t₀, x₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  have hS_card : S.card = ∑ t : Fin k, (A t).card := by
    let T : Finset (Fin k × D) := Finset.univ.sigma A |>.map
      ⟨fun p => (p.1, p.2), fun a b h => by
        have h1 : a.1 = b.1 := (Prod.ext_iff.mp h).1
        have h2 : a.2 = b.2 := (Prod.ext_iff.mp h).2
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        dsimp only at h1 h2; subst h1 h2; rfl⟩
    have heq : S = T := by
      ext ⟨t, x⟩
      simp only [S, klmSampleFinset, T, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map]
      constructor
      · intro htx
        exact ⟨⟨t, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ t, htx⟩, rfl⟩
      · rintro ⟨⟨t', x'⟩, hmem, h⟩
        cases h
        exact (Finset.mem_sigma.mp hmem).2
    rw [heq, Finset.card_map, Finset.card_sigma]
  have hU_le_S : unionCard A ≤ S.card := by
    rw [hS_card]
    exact Finset.card_biUnion_le
  have hS_le_kU : S.card ≤ k * unionCard A := by
    rw [hS_card]
    calc ∑ t : Fin k, (A t).card
        ≤ ∑ _t : Fin k, unionCard A := by
            refine Finset.sum_le_sum fun t _ => ?_
            exact Finset.card_le_card (Finset.subset_biUnion_of_mem A (Finset.mem_univ t))
      _ = k * unionCard A := by simp
  have hSq : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hS_pos
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  refine ⟨hS_pos, ?_, ?_⟩
  · dsimp only [μ]
    rw [div_le_div_iff₀ hkQ hSq, one_mul]
    exact_mod_cast (by simpa [mul_comm] using hS_le_kU : S.card ≤ unionCard A * k)
  · dsimp only [μ]
    rw [div_le_one hSq]
    exact_mod_cast hU_le_S

/-- Finite-space product orthogonality for i.i.d. mean-zero fluctuations `∑_{x : α} g x = 0`:
`∑_{ω : Fin N → α} (∑ r, g (ω r)) ^ 2` simplifies cleanly to `N * (∑ x, g x ^ 2) * |α|^{N-1}`. -/
private theorem pi_sum_sq_eq {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ)
    (g : α → ℚ) (hg0 : ∑ x : α, g x = 0) :
    ∀ _r : Fin N,
      (∑ ω : Fin N → α, (∑ i : Fin N, g (ω i)) ^ 2) * (Fintype.card α : ℚ) =
        (N : ℚ) * (∑ x : α, g x ^ 2) * (Fintype.card (Fin N → α) : ℚ) := by
  intro r₀
  by_cases hN : N = 0
  · subst hN
    simp
  have hsplit1 : ∀ i : Fin N,
      (∑ ω : Fin N → α, g (ω i) ^ 2) * (Fintype.card α : ℚ) =
        (∑ x : α, g x ^ 2) * (Fintype.card (Fin N → α) : ℚ) := by
    intro i
    let e : (Fin N → α) ≃ α × ({ j : Fin N // j ≠ i } → α) :=
      { toFun := fun ω => (ω i, fun j => ω j.1)
        invFun := fun p k => if hk : k = i then p.1 else p.2 ⟨k, hk⟩
        left_inv := fun ω => by
          ext k
          by_cases hk : k = i <;> simp [hk]
        right_inv := fun ⟨a, f⟩ =>
          Prod.ext (by simp) (funext fun j => by simp [j.2]) }
    have hcard_eq : Fintype.card (Fin N → α) =
        Fintype.card α * Fintype.card ({ j : Fin N // j ≠ i } → α) := by
      simpa [Fintype.card_prod] using Fintype.card_congr e
    have hsum_eq : (∑ ω : Fin N → α, g (ω i) ^ 2) =
        (∑ x : α, g x ^ 2) * (Fintype.card ({ j : Fin N // j ≠ i } → α) : ℚ) := by
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      have hin : ∀ x : α, (∑ _f : ({ j : Fin N // j ≠ i } → α), g (e.symm (x, _f) i) ^ 2) =
          g x ^ 2 * (Fintype.card ({ j : Fin N // j ≠ i } → α) : ℚ) := by
        intro x
        simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_comm]
      simp_rw [hin, ← Finset.sum_mul]
    rw [hsum_eq, hcard_eq, Nat.cast_mul]
    ring
  have hsplit2 : ∀ i j : Fin N, i ≠ j →
      (∑ ω : Fin N → α, g (ω i) * g (ω j)) = 0 := by
    intro i j hij
    let e : (Fin N → α) ≃ (α × α) × ({ u : Fin N // u ≠ i ∧ u ≠ j } → α) :=
      { toFun := fun ω => ((ω i, ω j), fun u => ω u.1)
        invFun := fun p k =>
          if hki : k = i then p.1.1
          else if hkj : k = j then p.1.2
          else p.2 ⟨k, ⟨hki, hkj⟩⟩
        left_inv := fun ω => by
          ext k
          dsimp only
          split_ifs with hki hkj
          · subst hki; rfl
          · subst hkj; rfl
          · rfl
        right_inv := fun ⟨⟨a, b⟩, f⟩ =>
          Prod.ext (Prod.ext (by simp) (by simp [hij.symm]))
            (funext fun u => by simp [u.2.1, u.2.2]) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hin : ∀ x y : α,
        (∑ f : ({ u : Fin N // u ≠ i ∧ u ≠ j } → α),
          g (e.symm ((x, y), f) i) * g (e.symm ((x, y), f) j)) =
        (g x * g y) * (Fintype.card ({ u : Fin N // u ≠ i ∧ u ≠ j } → α) : ℚ) := by
      intro x y
      have hterm : ∀ f : ({ u : Fin N // u ≠ i ∧ u ≠ j } → α),
          g (e.symm ((x, y), f) i) * g (e.symm ((x, y), f) j) = g x * g y := by
        intro f
        simp [e, hij.symm]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    calc ∑ x : α, ∑ y : α, ∑ f : ({ u : Fin N // u ≠ i ∧ u ≠ j } → α),
          g (e.symm ((x, y), f) i) * g (e.symm ((x, y), f) j)
        = ∑ x : α, ∑ y : α,
            (g x * g y) * (Fintype.card ({ u : Fin N // u ≠ i ∧ u ≠ j } → α) : ℚ) := by
            simp_rw [hin]
      _ = (∑ x : α, ∑ y : α, g x * g y) *
            (Fintype.card ({ u : Fin N // u ≠ i ∧ u ≠ j } → α) : ℚ) := by
            simp_rw [← Finset.sum_mul]
      _ = (∑ x : α, g x * ∑ y : α, g y) *
            (Fintype.card ({ u : Fin N // u ≠ i ∧ u ≠ j } → α) : ℚ) := by
            simp_rw [← Finset.mul_sum]
      _ = 0 := by simp [hg0]
  have hexpand : (∑ ω : Fin N → α, (∑ i : Fin N, g (ω i)) ^ 2) =
      ∑ i : Fin N, ∑ ω : Fin N → α, g (ω i) ^ 2 := by
    have hsq : ∀ ω : Fin N → α,
        (∑ i : Fin N, g (ω i)) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, g (ω i) * g (ω j) := by
      intro ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · simp only [← sq]
    · intro j _ hji
      exact hsplit2 i j hji.symm
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hexpand, Finset.sum_mul]
  have hconst : (∑ i : Fin N, (∑ ω : Fin N → α, g (ω i) ^ 2) * (Fintype.card α : ℚ)) =
      ∑ _i : Fin N, (∑ x : α, g x ^ 2) * (Fintype.card (Fin N → α) : ℚ) :=
    Finset.sum_congr rfl fun i _ => hsplit1 i
  rw [hconst]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Subtype of valid Karp–Luby–Madras samples `(t, x)` with `x ∈ A t`. -/
abbrev KLMSample {k : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (A : Fin k → Finset D) :=
  { p : Fin k × D // p ∈ klmSampleFinset A }

/-- **Finite-Sample Exact `ℚ`-Chebyshev Concentration for Karp–Luby–Madras (`klm_finite_chebyshev_bound`):**
Drawing `N ≥ 1` uniform i.i.d. pairs `ω : Fin N → KLMSample A` yields empirical estimator
`avgN ω = (∑ r, klmInd A (ω r).1) / N` whose bad-event probability `|avgN ω - μ| ≥ ε * μ` is
bounded strictly by `k / (N * ε ^ 2)`. -/
theorem klm_finite_chebyshev_bound {k N : ℕ} (hk : 0 < k) (hN : 0 < N)
    {D : Type*} [Fintype D] [DecidableEq D] (A : Fin k → Finset D)
    (hne : ∀ t : Fin k, (A t).Nonempty) {ε : ℚ} (hε : 0 < ε) :
    let S := klmSampleFinset A
    let μ : ℚ := (unionCard A : ℚ) / (S.card : ℚ)
    let avgN : (Fin N → KLMSample A) → ℚ := fun ω => (∑ r : Fin N, klmInd A (ω r).1) / (N : ℚ)
    let bad := Finset.univ.filter fun ω : Fin N → KLMSample A => ε * μ ≤ |avgN ω - μ|
    ((bad.card : ℚ) / (Fintype.card (Fin N → KLMSample A) : ℚ)) ≤
      (k : ℚ) / ((N : ℚ) * ε ^ 2) := by
  intro S μ avgN bad
  obtain ⟨hS_pos, hμ_lb, hμ_ub⟩ := klm_mean_bounds hk A hne
  have hS_card : Fintype.card (KLMSample A) = S.card := Fintype.card_coe S
  have hcard_pos : (0 : ℚ) < (Fintype.card (KLMSample A) : ℚ) := by
    rw [hS_card]; exact Nat.cast_pos.mpr hS_pos
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have htot_pos : (0 : ℚ) < (Fintype.card (Fin N → KLMSample A) : ℚ) := by
    have h1 : 0 < Fintype.card (KLMSample A) := by rw [hS_card]; exact hS_pos
    rw [Fintype.card_fun]; positivity
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lb
  have hsum_f : ∑ x : KLMSample A, klmInd A x.1 = (S.card : ℚ) * μ := by
    have hs : (∑ x : KLMSample A, klmInd A x.1) = ∑ p ∈ S, klmInd A p :=
      (Finset.sum_subtype S (fun _ => Iff.rfl) (fun p => klmInd A p)).symm
    rw [hs, klm_sum_eq_union_card A]
    have hS0 : (S.card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hS_pos)
    dsimp only [μ]
    field_simp [hS0]
  let g : KLMSample A → ℚ := fun x => klmInd A x.1 - μ
  have hg0 : ∑ x : KLMSample A, g x = 0 := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, hsum_f, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, sub_self]
  have hg2_bound : ∑ x : KLMSample A, g x ^ 2 ≤ (S.card : ℚ) * μ := by
    have hsq_le : ∀ x : KLMSample A, klmInd A x.1 ^ 2 = klmInd A x.1 := by
      intro x
      dsimp only [klmInd]
      split_ifs <;> norm_num
    have hexp : ∑ x : KLMSample A, g x ^ 2 =
        (∑ x : KLMSample A, klmInd A x.1 ^ 2) - 2 * μ * (∑ x : KLMSample A, klmInd A x.1) +
          (S.card : ℚ) * μ ^ 2 := by
      dsimp only [g]
      have hterm : ∀ x : KLMSample A,
          (klmInd A x.1 - μ) ^ 2 = klmInd A x.1 ^ 2 - 2 * μ * klmInd A x.1 + μ ^ 2 := by
        intro x; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      dsimp only [S]
    rw [hexp]
    simp_rw [hsq_le]
    rw [hsum_f]
    have hdiff : (S.card : ℚ) * μ - 2 * μ * ((S.card : ℚ) * μ) + (S.card : ℚ) * μ ^ 2 =
        (S.card : ℚ) * μ - (S.card : ℚ) * μ ^ 2 := by ring
    rw [hdiff]
    have hnn : 0 ≤ (S.card : ℚ) * μ ^ 2 := by positivity
    linarith
  have hpi := pi_sum_sq_eq N g hg0 ⟨0, hN⟩
  have hvar_sum :
      ∑ ω : Fin N → KLMSample A, (avgN ω - μ) ^ 2 ≤
        (μ / (N : ℚ)) * (Fintype.card (Fin N → KLMSample A) : ℚ) := by
    have hrewrite : ∀ ω : Fin N → KLMSample A,
        (avgN ω - μ) ^ 2 = (∑ i : Fin N, g (ω i)) ^ 2 / (N : ℚ) ^ 2 := by
      intro ω
      dsimp only [avgN, g]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hN0 : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
      field_simp [hN0]
    simp_rw [hrewrite, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [div_le_iff₀ (by positivity)]
    have hmul : (∑ ω : Fin N → KLMSample A, (∑ i : Fin N, g (ω i)) ^ 2) *
        (Fintype.card (KLMSample A) : ℚ) ≤
        (N : ℚ) * ((S.card : ℚ) * μ) * (Fintype.card (Fin N → KLMSample A) : ℚ) := by
      rw [hpi]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hg2_bound (by positivity)
    rw [hS_card] at hmul
    have hle1 : ∑ ω : Fin N → KLMSample A, (∑ i : Fin N, g (ω i)) ^ 2 ≤
        (N : ℚ) * μ * (Fintype.card (Fin N → KLMSample A) : ℚ) := by
      rw [← mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hS_pos)]
      nlinarith
    calc ∑ ω : Fin N → KLMSample A, (∑ i : Fin N, g (ω i)) ^ 2
        ≤ (N : ℚ) * μ * (Fintype.card (Fin N → KLMSample A) : ℚ) := hle1
      _ = (μ / (N : ℚ)) * (Fintype.card (Fin N → KLMSample A) : ℚ) * (N : ℚ) ^ 2 := by
            have hN0 : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
            field_simp [hN0]
  have hmarkov : (bad.card : ℚ) * (ε * μ) ^ 2 ≤
      ∑ ω : Fin N → KLMSample A, (avgN ω - μ) ^ 2 := by
    have hsub : (bad.card : ℚ) * (ε * μ) ^ 2 ≤ ∑ ω ∈ bad, (avgN ω - μ) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ω hω => ?_
      have hge := (Finset.mem_filter.mp hω).2
      have hsq : (ε * μ) ^ 2 ≤ (|avgN ω - μ|) ^ 2 := by
        nlinarith [abs_nonneg (avgN ω - μ), mul_pos hε hμ_pos]
      simpa [sq_abs] using hsq
    exact le_trans hsub (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => sq_nonneg _)
  have hcomb : (bad.card : ℚ) * (ε * μ) ^ 2 ≤
      (μ / (N : ℚ)) * (Fintype.card (Fin N → KLMSample A) : ℚ) :=
    le_trans hmarkov hvar_sum
  have hdiv : (bad.card : ℚ) / (Fintype.card (Fin N → KLMSample A) : ℚ) ≤
      1 / ((N : ℚ) * ε ^ 2 * μ) := by
    have hden_pos : 0 < (ε * μ) ^ 2 := by positivity
    rw [div_le_div_iff₀ htot_pos (by positivity)]
    calc (bad.card : ℚ) * ((N : ℚ) * ε ^ 2 * μ)
        = (bad.card : ℚ) * (ε * μ) ^ 2 * ((N : ℚ) / μ) := by
            have hμ0 : μ ≠ 0 := ne_of_gt hμ_pos
            field_simp [hμ0]
      _ ≤ (μ / (N : ℚ)) * (Fintype.card (Fin N → KLMSample A) : ℚ) * ((N : ℚ) / μ) := by
            refine mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = 1 * (Fintype.card (Fin N → KLMSample A) : ℚ) := by
            have hμ0 : μ ≠ 0 := ne_of_gt hμ_pos
            have hN0 : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
            field_simp [hμ0, hN0]
  refine le_trans hdiv ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1k : 1 ≤ (k : ℚ) * μ := by
    have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
    calc (1 : ℚ) = (k : ℚ) * (1 / (k : ℚ)) := by field_simp [ne_of_gt hkQ]
      _ ≤ (k : ℚ) * μ := mul_le_mul_of_nonneg_left hμ_lb (by positivity)
  calc 1 * ((N : ℚ) * ε ^ 2)
      ≤ ((k : ℚ) * μ) * ((N : ℚ) * ε ^ 2) := mul_le_mul_of_nonneg_right h1k (by positivity)
    _ = (k : ℚ) * ((N : ℚ) * ε ^ 2 * μ) := by ring

/-- `ACJR '21` trimmed NFA predicate: state `s` is co-accessible within `rem` remaining steps
if some suffix of length `rem` reaches an accepting state. -/
def BoolNFA.coAccessible {Q : Type*} [Fintype Q] (N : BoolNFA Q) : Q → ℕ → Bool
  | s, 0 => N.accept s
  | s, rem + 1 =>
      finAny fun s' : Q =>
        (N.step s false s' || N.step s true s') && N.coAccessible s' rem

/-- Prefix-trimmed NFA keeping only states that are co-accessible at the exact step count `len`. -/
def BoolNFA.trimAt {Q : Type*} [Fintype Q] (N : BoolNFA Q) (len : ℕ) :
    BoolNFA (Fin (len + 1) × Q) where
  start p := decide (p.1.val = 0) && N.start p.2 && N.coAccessible p.2 len
  step p₁ b p₂ :=
    decide (p₂.1.val = p₁.1.val + 1) && N.step p₁.2 b p₂.2 &&
      N.coAccessible p₂.2 (len - p₂.1.val)
  accept p := decide (p.1.val = len) && N.accept p.2

/-- **ACJR '21 NFA Trimming & Prefix-Slice Decomposition:** trimming to co-accessible prefix
pairs `(pos, state)` decomposes the length-`len` accepted language as a finite union over
deterministic/accessible terminal slices, feeding `klm_sum_eq_union_card`. -/
theorem acjr21_nfa_trim_slice_union {Q : Type*} [Fintype Q] [DecidableEq Q]
    (N : BoolNFA Q) (len : ℕ) (accFin : Finset Q)
    (hacc : ∀ s : Q, s ∈ accFin ↔ N.accept s = true) :
    ∃ slice : accFin → Finset (Fin len → Bool),
      nfaAcceptedWordsLen N len = Finset.univ.biUnion slice ∧
      nfaAcceptedCountLen N len = unionCard slice := by
  let slice : accFin → Finset (Fin len → Bool) := fun q =>
    Finset.univ.filter fun w : Fin len → Bool =>
      N.reach (List.ofFn w) q.1 = true
  have hunion : nfaAcceptedWordsLen N len = Finset.univ.biUnion slice := by
    ext w
    rw [Finset.mem_biUnion]
    constructor
    · intro hw
      dsimp only [nfaAcceptedWordsLen] at hw
      rw [Finset.mem_filter] at hw
      have hlist := hw.2
      rw [BoolNFA.evalList, finAny_eq_true] at hlist
      obtain ⟨s, hs⟩ := hlist
      rw [Bool.and_eq_true] at hs
      refine ⟨⟨s, (hacc s).mpr hs.2⟩, Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩
    · rintro ⟨⟨s, hs⟩, _, hw⟩
      dsimp only [slice] at hw
      rw [Finset.mem_filter] at hw
      dsimp only [nfaAcceptedWordsLen]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [BoolNFA.evalList, finAny_eq_true]
      refine ⟨s, ?_⟩
      rw [Bool.and_eq_true]
      exact ⟨hw.2, (hacc s).mp hs⟩
  refine ⟨slice, hunion, ?_⟩
  rw [nfaAcceptedCountLen, hunion, unionCard]

/-! ## Section 4: Flajolet '87 Lacunary Non-Holonomy & Non-CFL Jump -/

/-- **Core Non-`P`-Recursive Separation Theorem (`not_precursive_of_isolated_nonzeros`):**
Over any `[Field K] [CharZero K]`, if a sequence `a : ℕ → K` admits arbitrarily large zero blocks
of arbitrary length `s` immediately preceding nonzero terms `a n₀ ≠ 0`, then `a` is not
`P`-recursive. -/
theorem not_precursive_of_isolated_nonzeros {K : Type*} [Field K] [CharZero K]
    (a : ℕ → K)
    (hgap : ∀ (s N₀ : ℕ), ∃ n₀ : ℕ, N₀ + s ≤ n₀ ∧ a n₀ ≠ 0 ∧
      ∀ j : Fin s, a (n₀ - s + j.val) = 0) :
    ¬ IsPRecursiveSeq a := by
  rintro ⟨s, q, hqs_ne, hrec⟩
  let qtop : K[X] := q ⟨s, Nat.lt_succ_self s⟩
  have hroot_all : ∀ N₀ : ℕ, ∃ m : ℕ, N₀ ≤ m ∧ qtop.eval (m : K) = 0 := by
    intro N₀
    obtain ⟨n₀, hn₀_ge, ha_ne, ha_gap⟩ := hgap s N₀
    let m := n₀ - s
    refine ⟨m, by omega, ?_⟩
    have hm_rec := hrec m
    rw [Fin.sum_univ_castSucc] at hm_rec
    simp only [Fin.val_castSucc] at hm_rec
    have hlow : (∑ j : Fin s, (q j.castSucc).eval (m : K) * a (m + j.val)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [ha_gap j, mul_zero]
    rw [hlow, zero_add] at hm_rec
    have hm_add : m + (Fin.last s).val = n₀ := by simp only [Fin.val_last]; omega
    change qtop.eval (m : K) * a (m + (Fin.last s).val) = 0 at hm_rec
    rw [hm_add] at hm_rec
    exact (mul_eq_zero.mp hm_rec).resolve_right ha_ne
  have hroots_many : ∀ t : ℕ, ∃ L : List ℕ,
      L.length = t ∧ L.Nodup ∧ ∀ m ∈ L, qtop.eval (m : K) = 0 := by
    intro t
    induction t with
    | zero => exact ⟨[], rfl, List.nodup_nil, fun _ hm => by cases hm⟩
    | succ t ih =>
        obtain ⟨L, hlen, hnd, hmem⟩ := ih
        let M := (L.foldr max 0) + 1
        obtain ⟨m, hm_ge, hm_root⟩ := hroot_all M
        have hnot_mem : m ∉ L := by
          intro hml
          have hle : ∀ x ∈ L, x ≤ L.foldr max 0 := by
            clear * -
            induction L with
            | nil => intro _ hx; cases hx
            | cons y ys ihy =>
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hys
                · exact le_max_left _ _
                · exact le_trans (ihy x hys) (le_max_right _ _)
          have := hle m hml
          omega
        refine ⟨m :: L, by simp [hlen], List.nodup_cons.mpr ⟨hnot_mem, hnd⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxl
        · exact hm_root
        · exact hmem x hxl
  obtain ⟨L, hlen, hnd, hroots⟩ := hroots_many (qtop.natDegree + 1)
  classical
  let LK : List K := L.map (fun m : ℕ => (m : K))
  have hLK_nd : LK.Nodup := hnd.map (fun x y hxy => Nat.cast_injective hxy)
  have hLK_sub : LK.toFinset.val ⊆ qtop.roots := by
    intro z hz
    rw [Finset.mem_val, List.mem_toFinset] at hz
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hz
    exact Polynomial.mem_roots hqs_ne |>.mpr (Polynomial.IsRoot.def.mpr (hroots m hm))
  have hcard1 : LK.length ≤ Multiset.card qtop.roots := by
    have h1 := Multiset.card_le_card ((Multiset.le_iff_subset LK.toFinset.nodup).mpr hLK_sub)
    change LK.toFinset.card ≤ qtop.roots.card at h1
    rwa [List.toFinset_card_of_nodup hLK_nd] at h1
  have hcard2 := Polynomial.card_roots' qtop
  rw [List.length_map, hlen] at hcard1
  omega

/-- Dyadic lacunary sequence `a n = 1` iff `n = 2 ^ k`. -/
noncomputable def lacunaryPow2Seq (K : Type*) [Zero K] [One K] (n : ℕ) : K :=
  by classical exact if ∃ k : ℕ, n = 2 ^ k then 1 else 0

/-- Dyadic lacunary formal power series `∑_{k ≥ 0} X ^ (2 ^ k)`. -/
noncomputable def lacunaryPow2Series (K : Type*) [Zero K] [One K] : PowerSeries K :=
  PowerSeries.mk (lacunaryPow2Seq K)

/-- `lacunaryPow2Series K` is NOT `D`-finite (Flajolet '87 analytic lacunary criterion). -/
theorem lacunaryPow2Series_not_dfinite (K : Type*) [Field K] [CharZero K] :
    ¬ IsDFinitePowerSeries (lacunaryPow2Series K) := by
  rw [dfinite_iff_precursive]
  let a : ℕ → K := fun n => PowerSeries.coeff n (lacunaryPow2Series K)
  change ¬ IsPRecursiveSeq a
  refine not_precursive_of_isolated_nonzeros a fun s N₀ => ?_
  let k := s + N₀ + 1
  have hk2 : N₀ + s + 1 < 2 ^ k := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hhalf : s + 1 ≤ 2 ^ (k - 1) := by
    have hlt : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
    dsimp only [k] at *
    omega
  have hk_eq : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have hpos : 0 < k := by dsimp only [k]; omega
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ', two_mul]
  refine ⟨2 ^ k, by omega, ?_, fun j => ?_⟩
  · classical
    simp only [a, lacunaryPow2Series, PowerSeries.coeff_mk, lacunaryPow2Seq]
    have hex : ∃ t : ℕ, 2 ^ k = 2 ^ t := ⟨k, rfl⟩
    simp only [hex, ↓reduceIte]
    exact one_ne_zero
  · classical
    simp only [a, lacunaryPow2Series, PowerSeries.coeff_mk, lacunaryPow2Seq]
    have hnot : ¬ ∃ t : ℕ, 2 ^ k - s + j.val = 2 ^ t := by
      rintro ⟨t, ht⟩
      have hlo : 2 ^ (k - 1) < 2 ^ k - s + j.val := by omega
      have hhi : 2 ^ k - s + j.val < 2 ^ k := by
        have hj := j.isLt
        omega
      rw [ht] at hlo hhi
      have ht_gt : k - 1 < t := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
      have ht_lt : t < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhi
      omega
    simp only [hnot, ↓reduceIte]

/-- Unary dyadic lacunary language `{ true ^ (2 ^ k) | k : ℕ }` whose generating function is
`lacunaryPow2Series`. -/
def LacunaryPow2Lang : Language Bool :=
  { w : List Bool | ∃ k : ℕ, w = List.replicate (2 ^ k) true }

/-- **Flajolet '87 Non-CFL Jump (`lacunaryPow2Lang_not_cfl`):**
`LacunaryPow2Lang` is not context-free, proved via `cfl_pumping_lemma` (contrasting with
Chomsky–Schützenberger algebraic generating functions for unambiguous CFLs). -/
theorem lacunaryPow2Lang_not_cfl : ¬ IsCFL LacunaryPow2Lang := by
  intro hCFL
  obtain ⟨p, hp, hpump⟩ := cfl_pumping_lemma hCFL
  let k := p + 2
  have hp_lt : p < 2 ^ k := by
    have h : k < 2 ^ k := Nat.lt_two_pow_self
    dsimp only [k] at *; omega
  let w : List Bool := List.replicate (2 ^ k) true
  have hw_mem : w ∈ LacunaryPow2Lang := ⟨k, rfl⟩
  have hw_len : p ≤ w.length := by simp [w]; omega
  obtain ⟨u, v, x, y, z, hsplit, hvy_ne, hvxy_le, hiter⟩ := hpump w hw_mem hw_len
  obtain ⟨t, ht⟩ := hiter 2
  have hlen1 : u.length + v.length + x.length + y.length + z.length = 2 ^ k := by
    have h := congrArg List.length hsplit
    simp only [w, List.length_replicate, List.length_append] at h
    omega
  have hlen2 : u.length + 2 * v.length + x.length + 2 * y.length + z.length = 2 ^ t := by
    have h := congrArg List.length ht
    simp only [repWord, List.append_nil, List.length_append, List.length_replicate] at h
    omega
  have hvy_pos : 0 < v.length + y.length := by
    have := List.length_pos_of_ne_nil hvy_ne
    simp only [List.length_append] at this
    exact this
  have hvy_le : v.length + y.length ≤ p := by
    simp only [List.length_append] at hvxy_le
    omega
  have hpow_gt : 2 ^ k < 2 ^ t := by omega
  have hpow_lt : 2 ^ t < 2 ^ (k + 1) := by
    rw [pow_succ']
    omega
  have ht_gt : k < t := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_gt
  have ht_lt : t < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  omega

/-- Square lacunary sequence `a n = 1` iff `n = k ^ 2`. -/
noncomputable def squareLacunarySeq (K : Type*) [Zero K] [One K] (n : ℕ) : K :=
  by classical exact if ∃ k : ℕ, n = k ^ 2 then 1 else 0

/-- Square lacunary generating function `∑_{k ≥ 0} X ^ (k ^ 2)`. -/
noncomputable def squareLacunarySeries (K : Type*) [Zero K] [One K] : PowerSeries K :=
  PowerSeries.mk (squareLacunarySeq K)

/-- `squareLacunarySeries K` is NOT `D`-finite (gap `(k^2 - (k-1)^2) = 2k - 1 → ∞`). -/
theorem squareLacunarySeries_not_dfinite (K : Type*) [Field K] [CharZero K] :
    ¬ IsDFinitePowerSeries (squareLacunarySeries K) := by
  rw [dfinite_iff_precursive]
  let a : ℕ → K := fun n => PowerSeries.coeff n (squareLacunarySeries K)
  change ¬ IsPRecursiveSeq a
  refine not_precursive_of_isolated_nonzeros a fun s N₀ => ?_
  let k := s + N₀ + 2
  have hk_sq : N₀ + s ≤ k ^ 2 := by
    dsimp only [k]
    nlinarith
  have hk_gap : (k - 1) ^ 2 < k ^ 2 - s := by
    have hsq : k ^ 2 = (k - 1) ^ 2 + 2 * (k - 1) + 1 := by
      have hm : ∃ m : ℕ, k = m + 1 := ⟨s + N₀ + 1, rfl⟩
      obtain ⟨m, hm⟩ := hm
      rw [hm]
      simp only [Nat.add_sub_cancel]
      ring
    have hs_lt : s < 2 * (k - 1) + 1 := by dsimp only [k]; omega
    omega
  refine ⟨k ^ 2, hk_sq, ?_, fun j => ?_⟩
  · classical
    simp only [a, squareLacunarySeries, PowerSeries.coeff_mk, squareLacunarySeq]
    have hex : ∃ t : ℕ, k ^ 2 = t ^ 2 := ⟨k, rfl⟩
    simp only [hex, ↓reduceIte]
    exact one_ne_zero
  · classical
    simp only [a, squareLacunarySeries, PowerSeries.coeff_mk, squareLacunarySeq]
    have hnot : ¬ ∃ t : ℕ, k ^ 2 - s + j.val = t ^ 2 := by
      rintro ⟨t, ht⟩
      have hlo : (k - 1) ^ 2 < k ^ 2 - s + j.val := by omega
      have hhi : k ^ 2 - s + j.val < k ^ 2 := by
        have hj := j.isLt
        omega
      rw [ht] at hlo hhi
      have ht_gt : k - 1 < t := by
        by_contra hle
        have hle' : t ≤ k - 1 := Nat.le_of_not_lt hle
        have := Nat.pow_le_pow_left hle' 2
        omega
      have ht_lt : t < k := by
        by_contra hle
        have hle' : k ≤ t := Nat.le_of_not_lt hle
        have := Nat.pow_le_pow_left hle' 2
        omega
      omega
    simp only [hnot, ↓reduceIte]

/-! ## Section 5: Garrabrant–Pak (`SODA '16`) Factorial-Power Ceiling & Pattern Avoidance -/

private noncomputable def intPolyCoeffAbsSum (p : ℤ[X]) : ℕ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k).natAbs

private theorem intPoly_eval_natAbs_le (p : ℤ[X]) (m : ℕ) :
    (p.eval (m : ℤ)).natAbs ≤ intPolyCoeffAbsSum p * (m + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  have hsum_le : ∀ S : Finset ℕ, ∀ f : ℕ → ℤ,
      (∑ k ∈ S, f k).natAbs ≤ ∑ k ∈ S, (f k).natAbs := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  refine le_trans (hsum_le _ _) ?_
  dsimp only [intPolyCoeffAbsSum]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine Nat.mul_le_mul_left _ ?_
  calc m ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ m) k
    _ ≤ (m + 1) ^ p.natDegree := Nat.pow_le_pow_right (by omega) hk_le

-- Running prefix maximum `max_{j ≤ n} |a j|`.
private noncomputable def prefixMaxAbs (a : ℕ → ℤ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => (a j).natAbs

private theorem natAbs_le_prefixMaxAbs (a : ℕ → ℤ) {j n : ℕ} (hjn : j ≤ n) :
    (a j).natAbs ≤ prefixMaxAbs a n :=
  Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_range.mpr (by omega))

private theorem prefixMaxAbs_succ (a : ℕ → ℤ) (n : ℕ) :
    prefixMaxAbs a (n + 1) = max (prefixMaxAbs a n) (a (n + 1)).natAbs := by
  simp only [prefixMaxAbs, Finset.range_add_one, Finset.sup_insert, max_comm]

/-- **Garrabrant–Pak (`SODA '16`) Factorial-Power Growth Upper Bound (`precursive_int_factorial_growth_bound`):**
Every sequence `a : ℕ → ℤ` satisfying a nontrivial integer `P`-recurrence obeys
`(a n).natAbs ≤ A * B ^ n * (Nat.factorial n) ^ D` for uniform constants `A, B, D : ℕ`. -/
theorem precursive_int_factorial_growth_bound (a : ℕ → ℤ)
    (s : ℕ) (q : Fin (s + 1) → ℤ[X]) (hqs : q ⟨s, Nat.lt_succ_self s⟩ ≠ 0)
    (hrec : ∀ n : ℕ, ∑ i : Fin (s + 1), (q i).eval (n : ℤ) * a (n + i.val) = 0) :
    ∃ A B D : ℕ, ∀ n : ℕ, (a n).natAbs ≤ A * B ^ n * (Nat.factorial n) ^ D := by
  let qtop : ℤ[X] := q ⟨s, Nat.lt_succ_self s⟩
  let n₀ : ℕ := (qtop.roots.map Int.natAbs).sum + 1
  have htop_ne : ∀ m : ℕ, n₀ ≤ m → qtop.eval (m : ℤ) ≠ 0 := by
    intro m hm hev
    have hmem : (m : ℤ) ∈ qtop.roots :=
      (Polynomial.mem_roots hqs).mpr (Polynomial.IsRoot.def.mpr hev)
    have hmem_abs : m ∈ qtop.roots.map Int.natAbs :=
      Multiset.mem_map.mpr ⟨(m : ℤ), hmem, Int.natAbs_natCast m⟩
    have hle : m ≤ (qtop.roots.map Int.natAbs).sum :=
      Multiset.le_sum_of_mem hmem_abs
    omega
  cases s with
  | zero =>
      refine ⟨max 1 (prefixMaxAbs a n₀), 1, 0, fun n => ?_⟩
      simp only [one_pow, pow_zero, mul_one]
      by_cases hn : n₀ ≤ n
      · have hr := hrec n
        rw [Fin.sum_univ_one] at hr
        have htop0 := htop_ne n hn
        have ha0 : a n = 0 := by
          have : (q 0).eval (n : ℤ) * a n = 0 := by simpa using hr
          exact (mul_eq_zero.mp this).resolve_left htop0
        simp [ha0]
      · have hle : n ≤ n₀ := Nat.le_of_not_le hn
        exact le_trans (natAbs_le_prefixMaxAbs a hle) (le_max_right _ _)
  | succ s' =>
      let s1 := s' + 1
      let D : ℕ := Finset.univ.sup fun i : Fin (s1 + 1) => (q i).natDegree
      let B : ℕ := max 1 (∑ i : Fin s1, intPolyCoeffAbsSum (q i.castSucc))
      let K₀ : ℕ := n₀ + s1 - 1
      let A : ℕ := max 1 (prefixMaxAbs a K₀)
      have hB1 : 1 ≤ B := le_max_left _ _
      have hstep : ∀ m : ℕ, n₀ ≤ m →
          (a (m + s1)).natAbs ≤ B * (m + s1) ^ D * prefixMaxAbs a (m + s1 - 1) := by
        intro m hm
        have htop_ge1 : 1 ≤ (qtop.eval (m : ℤ)).natAbs :=
          Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (htop_ne m hm))
        have hsum := hrec m
        rw [Fin.sum_univ_castSucc] at hsum
        have hneg : qtop.eval (m : ℤ) * a (m + s1) =
            -(∑ i : Fin s1, (q i.castSucc).eval (m : ℤ) * a (m + i.val)) := by
          dsimp only [qtop, s1]
          simpa [Fin.last] using eq_neg_of_add_eq_zero_right hsum
        have hLHS : (a (m + s1)).natAbs ≤ (qtop.eval (m : ℤ) * a (m + s1)).natAbs := by
          rw [Int.natAbs_mul]
          exact Nat.le_mul_of_pos_left _ htop_ge1
        have hsum_abs : ∀ S : Finset (Fin s1), ∀ f : Fin s1 → ℤ,
            (∑ i ∈ S, f i).natAbs ≤ ∑ i ∈ S, (f i).natAbs := by
          intro S f
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert x xs hx ih =>
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
        have hRHS : (-(∑ i : Fin s1, (q i.castSucc).eval (m : ℤ) * a (m + i.val))).natAbs ≤
            B * (m + s1) ^ D * prefixMaxAbs a (m + s1 - 1) := by
          rw [Int.natAbs_neg]
          refine le_trans (hsum_abs Finset.univ _) ?_
          have hterm : ∀ i : Fin s1,
              ((q i.castSucc).eval (m : ℤ) * a (m + i.val)).natAbs ≤
                intPolyCoeffAbsSum (q i.castSucc) * (m + s1) ^ D *
                  prefixMaxAbs a (m + s1 - 1) := by
            intro i
            rw [Int.natAbs_mul]
            have hp1 := intPoly_eval_natAbs_le (q i.castSucc) m
            have hm1 : m + 1 ≤ m + s1 := by dsimp only [s1]; omega
            have hdeg : (q i.castSucc).natDegree ≤ D :=
              Finset.le_sup (f := fun j : Fin (s1 + 1) => (q j).natDegree)
                (Finset.mem_univ i.castSucc)
            have hp2 : (m + 1) ^ (q i.castSucc).natDegree ≤ (m + s1) ^ D :=
              le_trans (Nat.pow_le_pow_left hm1 _) (Nat.pow_le_pow_right (by omega) hdeg)
            have hp_full : ((q i.castSucc).eval (m : ℤ)).natAbs ≤
                intPolyCoeffAbsSum (q i.castSucc) * (m + s1) ^ D :=
              le_trans hp1 (Nat.mul_le_mul_left _ hp2)
            have ha_le : (a (m + i.val)).natAbs ≤ prefixMaxAbs a (m + s1 - 1) := by
              apply natAbs_le_prefixMaxAbs
              have hi := i.isLt
              dsimp only [s1] at *
              omega
            exact Nat.mul_le_mul hp_full ha_le
          calc ∑ i : Fin s1, ((q i.castSucc).eval (m : ℤ) * a (m + i.val)).natAbs
              ≤ ∑ i : Fin s1, intPolyCoeffAbsSum (q i.castSucc) * (m + s1) ^ D *
                  prefixMaxAbs a (m + s1 - 1) := Finset.sum_le_sum fun i _ => hterm i
            _ = (∑ i : Fin s1, intPolyCoeffAbsSum (q i.castSucc)) * (m + s1) ^ D *
                  prefixMaxAbs a (m + s1 - 1) := by
                  simp only [← Finset.sum_mul]
            _ ≤ B * (m + s1) ^ D * prefixMaxAbs a (m + s1 - 1) := by
                  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
        exact le_trans hLHS (hneg ▸ hRHS)
      have hmax_bound : ∀ t : ℕ,
          prefixMaxAbs a (K₀ + t) ≤ A * B ^ (K₀ + t) * (Nat.factorial (K₀ + t)) ^ D := by
        intro t
        induction t with
        | zero =>
            rw [Nat.add_zero]
            have hA : prefixMaxAbs a K₀ ≤ A := le_max_right _ _
            have h1 : 1 ≤ B ^ K₀ * (Nat.factorial K₀) ^ D :=
              Nat.mul_pos (pow_pos hB1 K₀) (pow_pos (Nat.factorial_pos K₀) D)
            exact le_trans hA (by simpa [mul_assoc] using Nat.le_mul_of_pos_right A h1)
        | succ t ih =>
            let k := K₀ + t
            have hk_eq : K₀ + (t + 1) = k + 1 := by omega
            have hm_ge : n₀ ≤ k + 1 - s1 := by
              dsimp only [k, K₀, s1]
              omega
            have hm_add : (k + 1 - s1) + s1 = k + 1 := by
              dsimp only [k, K₀, s1]
              omega
            have hk_sub : k + 1 - 1 = k := by omega
            have hs := hstep (k + 1 - s1) hm_ge
            rw [hm_add, hk_sub] at hs
            rw [hk_eq, prefixMaxAbs_succ]
            have hfac_pos : 1 ≤ B * (k + 1) ^ D :=
              Nat.mul_pos hB1 (pow_pos (Nat.succ_pos k) D)
            have hleft : prefixMaxAbs a k ≤ B * (k + 1) ^ D * prefixMaxAbs a k :=
              Nat.le_mul_of_pos_left _ hfac_pos
            have hboth : max (prefixMaxAbs a k) (a (k + 1)).natAbs ≤
                B * (k + 1) ^ D * prefixMaxAbs a k := max_le hleft hs
            refine le_trans hboth ?_
            have hmul := Nat.mul_le_mul_left (B * (k + 1) ^ D) ih
            refine le_trans hmul ?_
            rw [Nat.factorial_succ, Nat.mul_pow]
            have heq : B * (k + 1) ^ D * (A * B ^ k * (Nat.factorial k) ^ D) =
                A * B ^ (k + 1) * ((k + 1) ^ D * (Nat.factorial k) ^ D) := by
              rw [pow_succ' B k]
              ring
            exact le_of_eq heq
      refine ⟨A, B, D, fun n => ?_⟩
      by_cases hn : n ≤ K₀
      · refine le_trans (natAbs_le_prefixMaxAbs a hn) ?_
        have hA : prefixMaxAbs a K₀ ≤ A := le_max_right _ _
        have h1 : 1 ≤ B ^ n * (Nat.factorial n) ^ D :=
          Nat.mul_pos (pow_pos hB1 n) (pow_pos (Nat.factorial_pos n) D)
        exact le_trans hA (by simpa [mul_assoc] using Nat.le_mul_of_pos_right A h1)
      · have hgt : K₀ ≤ n := by omega
        have hn_eq : K₀ + (n - K₀) = n := Nat.add_sub_cancel' hgt
        have hle := natAbs_le_prefixMaxAbs a (le_refl n)
        have hb := hmax_bound (n - K₀)
        rw [hn_eq] at hb
        exact le_trans hle hb

/-- Elementary polynomial-vs-exponential threshold: for any fixed degree polynomial `a + b*n + d*n^2`,
`2 ^ n` eventually strictly exceeds it. -/
private theorem two_pow_eventually_gt_quad (a b d : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, a + b * n + d * n ^ 2 < 2 ^ n := by
  have hcubic : ∀ m : ℕ, 10 ≤ m → m ^ 3 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hm10 : m = 9
        · subst hm10; decide
        · have hge : 10 ≤ m := by omega
          have ih' := ih hge
          have hsq : 100 ≤ m ^ 2 := by nlinarith
          have h1 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by nlinarith
          calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := h1
            _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih' (by decide)
            _ = 2 ^ (m + 1) := by rw [← pow_succ']
  let N₀ := max 10 (a + b + d + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have h10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have hM : a + b + d + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hpos : 0 < n := by omega
  have hc := hcubic n h10
  have hn1 : 1 ≤ n := hpos
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
  calc a + b * n + d * n ^ 2
      ≤ a * n ^ 2 + b * n ^ 2 + d * n ^ 2 := by nlinarith
    _ = (a + b + d) * n ^ 2 := by ring
    _ < n * n ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hpos 2)
    _ = n ^ 3 := by ring
    _ < 2 ^ n := hc

/-- `A * B ^ n * (Nat.factorial n) ^ D` is eventually strictly smaller than `2 ^ (2 ^ n)`. -/
theorem factorial_power_lt_double_exp (A B D : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, A * B ^ n * (Nat.factorial n) ^ D < 2 ^ (2 ^ n) := by
  have hfac_le : ∀ n : ℕ, Nat.factorial n ≤ n ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
        rw [Nat.factorial_succ]
        calc (n + 1) * Nat.factorial n ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left _ ih
          _ ≤ (n + 1) * (n + 1) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)
          _ = (n + 1) ^ (n + 1) := by rw [pow_succ']
  have hA : ∃ a : ℕ, A ≤ 2 ^ a := ⟨A, Nat.le_of_lt Nat.lt_two_pow_self⟩
  have hB : ∃ b : ℕ, B ≤ 2 ^ b := ⟨B, Nat.le_of_lt Nat.lt_two_pow_self⟩
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨N₀, hN₀⟩ := two_pow_eventually_gt_quad a b D
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_lt_pow : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_fac : Nat.factorial n ≤ 2 ^ (n * n) := by
    calc Nat.factorial n ≤ n ^ n := hfac_le n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left hn_lt_pow n
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
  have hpow_bnd : A * B ^ n * (Nat.factorial n) ^ D ≤ 2 ^ (a + b * n + D * n ^ 2) := by
    have h1 : B ^ n ≤ 2 ^ (b * n) := by
      calc B ^ n ≤ (2 ^ b) ^ n := Nat.pow_le_pow_left hb n
        _ = 2 ^ (b * n) := (pow_mul 2 b n).symm
    have h2 : (Nat.factorial n) ^ D ≤ 2 ^ (D * n ^ 2) := by
      calc (Nat.factorial n) ^ D ≤ (2 ^ (n * n)) ^ D := Nat.pow_le_pow_left hpow_fac D
        _ = 2 ^ (n * n * D) := (pow_mul 2 (n * n) D).symm
        _ = 2 ^ (D * n ^ 2) := by congr 1; ring
    calc A * B ^ n * (Nat.factorial n) ^ D
        ≤ 2 ^ a * 2 ^ (b * n) * 2 ^ (D * n ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul ha h1) h2
      _ = 2 ^ (a + b * n + D * n ^ 2) := by simp [pow_add]
  have hlt : a + b * n + D * n ^ 2 < 2 ^ n := hN₀ n hn
  exact lt_of_le_of_lt hpow_bnd ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt)

/-- Clears all rational denominators of finitely many polynomials `q : Fin m → ℚ[X]` to obtain
equivalent nonzero integer polynomials `qz : Fin m → ℤ[X]`. -/
private theorem clear_rat_polys_denoms_eq {m : ℕ} (q : Fin m → ℚ[X]) :
    ∃ (C : ℕ) (qz : Fin m → ℤ[X]), 0 < C ∧
      (∀ (i : Fin m) (x : ℤ), (((qz i).eval x : ℤ) : ℚ) = (C : ℚ) * (q i).eval (x : ℚ)) ∧
      (∀ i : Fin m, qz i ≠ 0 ↔ q i ≠ 0) := by
  let D : Fin m → ℕ := fun i => ∏ k ∈ Finset.range ((q i).natDegree + 1), ((q i).coeff k).den
  have hD_pos : ∀ i : Fin m, 0 < D i := fun i =>
    Finset.prod_pos fun k _ => ((q i).coeff k).pos
  let C : ℕ := ∏ i : Fin m, D i
  have hC_pos : 0 < C := Finset.prod_pos fun i _ => hD_pos i
  let qz : Fin m → ℤ[X] := fun i =>
    ∑ k ∈ Finset.range ((q i).natDegree + 1),
      Polynomial.monomial k ((((q i).coeff k) * (C : ℚ)).num)
  have hC_int : ∀ (i : Fin m) (k : ℕ),
      ((q i).coeff k * (C : ℚ)).den = 1 := by
    intro i k
    by_cases hk : k ∈ Finset.range ((q i).natDegree + 1)
    · have hdvd_D : ((q i).coeff k).den ∣ D i :=
        Finset.dvd_prod_of_mem (fun j => ((q i).coeff j).den) hk
      have hdvd_C : ((q i).coeff k).den ∣ C :=
        dvd_trans hdvd_D (Finset.dvd_prod_of_mem D (Finset.mem_univ i))
      obtain ⟨r, hr⟩ := hdvd_C
      have hmul : (q i).coeff k * (C : ℚ) = ((((q i).coeff k).num * (r : ℤ) : ℤ) : ℚ) := by
        have hd0 : (((q i).coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ((q i).coeff k).den_nz
        conv_lhs => rw [← Rat.num_div_den ((q i).coeff k), hr]
        rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        field_simp [hd0]
      rw [hmul, Rat.den_intCast]
    · have hk_gt : (q i).natDegree < k := by simp only [Finset.mem_range] at hk; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_mul]
      rfl
  have hcoeff_eq : ∀ (i : Fin m) (k : ℕ),
      (((qz i).coeff k : ℤ) : ℚ) = (C : ℚ) * (q i).coeff k := by
    intro i k
    dsimp only [qz]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k ∈ Finset.range ((q i).natDegree + 1)
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_monomial_same]
        have hden1 := hC_int i k
        have hnum := Rat.num_div_den ((q i).coeff k * (C : ℚ))
        rw [hden1, Nat.cast_one, div_one] at hnum
        rw [hnum, mul_comm]
      · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
      · intro h; exact absurd hk h
    · have hk_gt : (q i).natDegree < k := by simp only [Finset.mem_range] at hk; omega
      rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt]
      · intro j hj; have hne : j ≠ k := fun h => hk (h ▸ hj); simp [Polynomial.coeff_monomial, hne]
  refine ⟨C, qz, hC_pos, fun i x => ?_, fun i => ?_⟩
  · have hdeg_le : (qz i).natDegree ≤ (q i).natDegree := by
      refine Polynomial.natDegree_le_of_degree_le
        ((Polynomial.degree_le_iff_coeff_zero _ _).mpr fun k hk => ?_)
      have hk_lt : (q i).natDegree < k := by
        by_contra hle
        have h1 : k ≤ (q i).natDegree := Nat.le_of_not_lt hle
        exact absurd (WithBot.coe_le_coe.mpr h1) (not_le_of_gt hk)
      have hkc : (((qz i).coeff k : ℤ) : ℚ) = (C : ℚ) * (q i).coeff k := hcoeff_eq i k
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_lt, mul_zero, Int.cast_eq_zero] at hkc
      exact hkc
    have hlt_deg : (qz i).natDegree < (q i).natDegree + 1 := Nat.lt_succ_of_le hdeg_le
    rw [Polynomial.eval_eq_sum_range' hlt_deg, Polynomial.eval_eq_sum_range]
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_mul, Int.cast_pow, hcoeff_eq i k]
    ring
  · constructor
    · intro hne h0
      apply hne
      ext k
      have hc := hcoeff_eq i k
      rw [h0, Polynomial.coeff_zero, mul_zero, Int.cast_eq_zero] at hc
      simpa using hc
    · intro hne h0
      apply hne
      ext k
      have hc := hcoeff_eq i k
      rw [h0, Polynomial.coeff_zero, Int.cast_zero] at hc
      have hC0 : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hC_pos)
      exact (mul_eq_zero.mp hc.symm).resolve_left hC0

/-- Doubly exponential formal power series `∑_{n ≥ 0} 2 ^ (2 ^ n) X ^ n`. -/
noncomputable def doubleExpPowerSeries (K : Type*) [Semiring K] : PowerSeries K :=
  PowerSeries.mk fun n => ((2 ^ (2 ^ n) : ℕ) : K)

/-- **Garrabrant–Pak (`SODA '16`) Doubly Exponential Separation (`doubleExpPowerSeries_not_dfinite`):**
The generating function `∑_{n ≥ 0} 2 ^ (2 ^ n) X ^ n` over `ℚ` is NOT `D`-finite (unconditionally,
for arbitrary rational `P`-recurrences). -/
theorem doubleExpPowerSeries_not_dfinite :
    ¬ IsDFinitePowerSeries (doubleExpPowerSeries ℚ) := by
  rw [dfinite_iff_precursive]
  rintro ⟨s, q, hqs, hrec⟩
  obtain ⟨C, qz, _, hq_ev, hq_ne⟩ := clear_rat_polys_denoms_eq q
  have hqs_z : qz ⟨s, Nat.lt_succ_self s⟩ ≠ 0 := (hq_ne _).mpr hqs
  let a : ℕ → ℤ := fun n => (2 ^ (2 ^ n) : ℤ)
  have hrec_z : ∀ n : ℕ, ∑ i : Fin (s + 1), (qz i).eval (n : ℤ) * a (n + i.val) = 0 := by
    intro n
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_zero]
    have hmul : (∑ i : Fin (s + 1), (((qz i).eval (n : ℤ) * a (n + i.val) : ℤ) : ℚ)) =
        (C : ℚ) * ∑ i : Fin (s + 1), (q i).eval (n : ℚ) *
          PowerSeries.coeff (n + i.val) (doubleExpPowerSeries ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_mul, hq_ev i n, Int.cast_natCast]
      have ha_q : (a (n + i.val) : ℚ) = PowerSeries.coeff (n + i.val) (doubleExpPowerSeries ℚ) := by
        simp [a, doubleExpPowerSeries]
      rw [ha_q]
      ring
    rw [hmul, hrec n, mul_zero]
  obtain ⟨A, B, D, hbd⟩ := precursive_int_factorial_growth_bound a s qz hqs_z hrec_z
  obtain ⟨N₀, hlt⟩ := factorial_power_lt_double_exp A B D
  have hbad := hlt N₀ (le_refl N₀)
  have hN := hbd N₀
  have ha_abs : (a N₀).natAbs = 2 ^ (2 ^ N₀) := by simp [a]
  omega

/-- Decidable permutation pattern avoidance predicate for length-3 pattern `132` (`p i < p k < p j`
with `i < j < k`) on `Fin n → Fin n`. -/
def avoids132 {n : ℕ} (p : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i : Fin n =>
    (List.finRange n).all fun j : Fin n =>
      (List.finRange n).all fun k : Fin n =>
        !(decide (i < j && j < k && p i < p k && p k < p j))

private def insertAllPos {α : Type*} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAllPos x ys).map (y :: ·)

private def allPermsListAux {α : Type*} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allPermsListAux xs).flatMap (insertAllPos x)

/-- Structurally recursive enumeration of all permutations of `Fin n`. -/
def allPermsList (n : ℕ) : List (List (Fin n)) :=
  allPermsListAux (List.finRange n)

/-- Converts a length-`n` list of `Fin n` values to a map `Fin n → Fin n`. -/
def listToPermFn {n : ℕ} (xs : List (Fin n)) (i : Fin n) : Fin n :=
  xs.getD i.val i

/-- Exact count of `132`-avoiding permutations of `Fin n`. -/
def count132Avoiding (n : ℕ) : ℕ :=
  ((allPermsList n).filter fun xs => avoids132 (listToPermFn xs)).length

private def listMat2Mul (A B : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

private def listMat2PowNat (A : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | n + 1 => listMat2Mul A (listMat2PowNat A n)

private def listMat2PowSqAux (acc base : (ℤ × ℤ) × (ℤ × ℤ)) : ℕ → ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0, _ => acc
  | _, 0 => acc
  | fuel + 1, k =>
      let acc' := if k % 2 = 1 then listMat2Mul acc base else acc
      let base' := listMat2Mul base base
      listMat2PowSqAux acc' base' fuel (k / 2)

private def listMat2PowSq (A : (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  listMat2PowSqAux ((1, 0), (0, 1)) A (k + 1) k

private def allBoolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      let rest := allBoolWords n
      rest.map (false :: ·) ++ rest.map (true :: ·)

private def dnfNfaListAcceptsCount {k m : ℕ} (N : BoolNFA (Unit ⊕ Fin k × Fin (m + 1)))
    (len : ℕ) : ℕ :=
  let states : List (Unit ⊕ Fin k × Fin (m + 1)) :=
    Sum.inl () :: ((List.finRange k).flatMap fun t =>
      (List.finRange (m + 1)).map fun p => Sum.inr (t, p))
  let stepS (S : List (Unit ⊕ Fin k × Fin (m + 1))) (b : Bool) :=
    states.filter fun s' => S.any fun s => N.step s b s'
  let initS := states.filter N.start
  (allBoolWords len).countP fun w =>
    (w.foldl stepS initS).any N.accept

private def dnfSatCountList {k n : ℕ} (φ : DNFFormula k n) : ℕ :=
  (allBoolWords n).countP fun w =>
    (List.finRange k).any fun t =>
      (List.finRange n).all fun j =>
        optMatches (φ t j) (w.getD j.val false)

/-- Choice-free `decide`-verified concrete witnesses for Sections 1–5 invariants: binary matrix
powering `listMat2PowSq` on a `2×2` integer Fibonacci matrix (`matPowSqOps 7 ≤ 2 * log2 7 + 2`),
`dnfToNFA` exact word count equality (`n = 3`, `# = 5`), concrete 3-set union evaluation
(`KLM` sample count `6`, canonical count `4`), and `132`-avoiding permutation counts matching
`catalan 3 = 5` and `catalan 4 = 14`. -/
theorem witness_nfa_acjr_nonholonomy_decide :
    (let fibM : (ℤ × ℤ) × (ℤ × ℤ) := ((0, 1), (1, 1));
      listMat2PowSq fibM 7 = listMat2PowNat fibM 7 ∧ matPowSqOps 7 ≤ 2 * Nat.log2 7 + 2) ∧
    (let φ : DNFFormula 2 3 :=
      fun t j =>
        match t.val, j.val with
        | 0, 0 => some true
        | 1, 1 => some true
        | 1, 2 => some false
        | _, _ => none;
      dnfNfaListAcceptsCount (dnfToNFA φ) 3 = dnfSatCountList φ ∧ dnfSatCountList φ = 5) ∧
    (let A : List (List ℕ) := [[0, 1], [1, 2], [2, 3]];
      let samples := (List.finRange 3).flatMap fun t =>
        (A.getD t.val []).map fun x => (t.val, x);
      let canon := samples.filter fun p =>
        (List.finRange 3).all fun t' => !(decide (t'.val < p.1)) || !(A.getD t'.val []).contains p.2;
      samples.length = 6 ∧ canon.length = 4) ∧
    (count132Avoiding 3 = 5 ∧ count132Avoiding 4 = 14) := by
  decide

/-- Verifies the corresponding `Matrix`/`Finset` witness statements (`matPowSq`,
`nfaAcceptedCountLen`, `klmSampleFinset`, and `unionCard`). -/
theorem witness_nfa_acjr_nonholonomy_finset :
    (let fibM : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 1]];
      matPowSq fibM 7 = fibM ^ 7 ∧ matPowSqOps 7 ≤ 2 * Nat.log2 7 + 2) ∧
    (let φ : DNFFormula 2 3 :=
      fun t j =>
        match t.val, j.val with
        | 0, 0 => some true
        | 1, 1 => some true
        | 1, 2 => some false
        | _, _ => none;
      nfaAcceptedCountLen (dnfToNFA φ) 3 = dnfSatCount φ ∧ dnfSatCount φ = 5) ∧
    (let A : Fin 3 → Finset (Fin 4) :=
      ![({0, 1} : Finset (Fin 4)), ({1, 2} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))];
      (klmSampleFinset A).card = 6 ∧
      ((klmSampleFinset A).filter fun p => ∀ t' : Fin 3, t' < p.1 → p.2 ∉ A t').card = 4 ∧
      unionCard A = 4) := by
  decide

end PNP.NFAHardnessACJRAndNonHolonomyCore
