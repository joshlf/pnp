/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PNP.RS59FiniteAutomataCore

/-!
# Self-Verifying Symmetric Difference Automata Core (Marais–van Zijl 2017)

Core definitions, `GF(2)` linear-algebraic semantics, companion-matrix LFSR polynomial
correspondence, and odd-weight state-space upper bounds following:

- Laurette Marais and Lynette van Zijl, *"Descriptional Complexity of Non-Unary Self-Verifying
  Symmetric Difference Automata"*, *EPTCS* 252:157–169, 2017 (`doi:10.4204/EPTCS.252.16`,
  `https://arxiv.org/abs/1708.06466`; journal version *IJFCS* 33(06n07):667–685, 2022,
  `doi:10.1142/S0129054122410076`).

## Main Contents

1. **`XNFA` and `SVXNFA` (`GF(2)` Row-Vector Semantics):** Set-theoretic symmetric-difference
   subset transitions (`δ_D`), parity acceptance, unrestricted `F^a ∩ F^r` self-verifying
   automata (Definition 2), exact equivalence with `GF(2)` row-vector / matrix products
   `v(Q_0) · M_w · v(F)^T`, and the general `2^n - 1` `RS59DFA` upper bound (`toSVXDFA`).
2. **Companion Matrix and Lemma 1:** Canonical companion matrix `companionMatrix n c` with
   verified characteristic polynomial `charpoly = c` and determinant `det = c.coeff 0`, exact
   row-vector polynomial correspondence `vecToPoly (v ᵥ* M) = (X * vecToPoly v) %ₘ c` (Lemma 1),
   Example 1 Table 1 verification, and an explicit refutation of the column-vector typo
   `M_σ · s` on Example 1.
3. **Repaired Lemma 2 and Theorem 1:** Odd-weight invariance whenever `(X + 1) ∣ c_σ(X)`,
   exact `2^{n-1}` odd-weight subset count, repaired Lemma 2(1) under `c(X) ≠ X^n + 1` together
   with a universal counterexample refuting unguarded Lemma 2(1) on `c(X) = X^n + 1` for every
   `n ≥ 2`, and Theorem 1 (odd-weight `≤ 2^{n-1}` state bound and validity of every partition
   SV-assignment `F^a ⊔ F^r = Q`).
-/

namespace PNP.MVZ17SVXNFACore

open Polynomial Matrix
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Elementary `ZMod 2` and Subset-Vector Encoding -/

/-- In `ZMod 2`, negation is the identity. -/
theorem zmod2_neg_eq (x : ZMod 2) : -x = x := by
  revert x; decide

/-- In `ZMod 2`, adding an element to itself yields `0`. -/
theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

/-- In `ZMod 2`, every element is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- In `ZMod 2`, subtraction coincides with addition. -/
theorem zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  revert x y; decide

/-- In `ZMod 2`, every element equals `1` iff it is nonzero. -/
theorem zmod2_eq_one_iff_ne_zero (x : ZMod 2) : x = 1 ↔ x ≠ 0 := by
  revert x; decide

/-- Casting a natural number to `ZMod 2` equals `1` iff the number is odd. -/
theorem natCast_zmod2_eq_one_iff_odd (k : ℕ) : ((k : ZMod 2) = 1) ↔ Odd k := by
  rw [ZMod.natCast_eq_iff, Nat.odd_iff, ZMod.val_one]
  exact ⟨by rintro ⟨m, rfl⟩; omega, fun h => ⟨k / 2, by omega⟩⟩

/-- Casting a natural number to `ZMod 2` equals `0` iff the number is even. -/
theorem natCast_zmod2_eq_zero_iff_even (k : ℕ) : ((k : ZMod 2) = 0) ↔ Even k := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- In `(ZMod 2)[X]`, negation is the identity. -/
theorem zmod2_poly_neg_eq (p : (ZMod 2)[X]) : -p = p := by
  ext k
  rw [coeff_neg, zmod2_neg_eq]

/-- In `(ZMod 2)[X]`, subtracting equals adding. -/
theorem zmod2_poly_sub_eq_add (p q : (ZMod 2)[X]) : p - q = p + q := by
  ext k
  simp [zmod2_sub_eq_add]

/-- In `(ZMod 2)[X]`, `p + p = 0`. -/
theorem zmod2_poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext k
  simp [zmod2_add_self]

/-- Characteristic-vector encoding `v(S) : Fin n → ZMod 2` of a state subset `S ⊆ Fin n`. -/
def stateVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

/-- Inverse decoding of a `GF(2)` state vector `v : Fin n → ZMod 2` back to a subset of `Fin n`. -/
def vecState {n : ℕ} (v : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i = 1)

/-- `i ∈ vecState v` iff `v i = 1`. -/
@[simp] theorem mem_vecState {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    i ∈ vecState v ↔ v i = 1 := by
  simp [vecState]

/-- Decoding `stateVec S` recovers `S`. -/
@[simp] theorem vecState_stateVec {n : ℕ} (S : Finset (Fin n)) :
    vecState (stateVec S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [stateVec, hi]

/-- Encoding `vecState v` recovers `v`. -/
@[simp] theorem stateVec_vecState {n : ℕ} (v : Fin n → ZMod 2) :
    stateVec (vecState v) = v := by
  ext i
  rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [stateVec, h]

/-- Explicit bijection between `Finset (Fin n)` and `Fin n → ZMod 2`. -/
def stateVecEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → ZMod 2) where
  toFun := stateVec
  invFun := vecState
  left_inv := vecState_stateVec
  right_inv := stateVec_vecState

/-- `stateVec` maps the empty subset to the zero vector. -/
@[simp] theorem stateVec_empty {n : ℕ} : stateVec (∅ : Finset (Fin n)) = 0 := by
  ext i
  simp [stateVec]

/-- `stateVec S = 0` iff `S = ∅`. -/
theorem stateVec_eq_zero_iff {n : ℕ} (S : Finset (Fin n)) :
    stateVec S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    have h0 : vecState (stateVec S) = vecState (0 : Fin n → ZMod 2) := congrArg vecState h
    rw [vecState_stateVec] at h0
    rw [h0]
    ext x
    simp [vecState]
  · rintro rfl
    exact stateVec_empty

/-- `stateVec` sends set symmetric difference to vector addition over `ZMod 2`. -/
theorem stateVec_symmDiff {n : ℕ} (A B : Finset (Fin n)) :
    stateVec (symmDiff A B) = stateVec A + stateVec B := by
  ext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [stateVec, symmDiff, ha, hb, zmod2_add_self]

/-- The `GF(2)` dot product of two state vectors equals the parity of their intersection size. -/
theorem dotProduct_stateVec {n : ℕ} (S F : Finset (Fin n)) :
    dotProduct (stateVec S) (stateVec F) = ((S ∩ F).card : ZMod 2) := by
  unfold dotProduct stateVec
  have hrew : (∑ i : Fin n, (if i ∈ S then (1 : ZMod 2) else 0) *
      (if i ∈ F then (1 : ZMod 2) else 0)) =
      ∑ i : Fin n, if i ∈ S ∩ F then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hs : i ∈ S <;> by_cases hf : i ∈ F <;> simp [hs, hf]
  rw [hrew, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `dotProduct (stateVec S) (stateVec F) = 1` iff `|S ∩ F|` is odd. -/
theorem dotProduct_stateVec_eq_one_iff {n : ℕ} (S F : Finset (Fin n)) :
    dotProduct (stateVec S) (stateVec F) = 1 ↔ Odd (S ∩ F).card := by
  rw [dotProduct_stateVec, natCast_zmod2_eq_one_iff_odd]

/-- The sum of coordinates of `stateVec S` is `(S.card : ZMod 2)`. -/
theorem sum_stateVec {n : ℕ} (S : Finset (Fin n)) :
    ∑ i : Fin n, stateVec S i = (S.card : ZMod 2) := by
  unfold stateVec
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `∑ i, stateVec S i = 1` iff `S` has odd cardinality. -/
theorem sum_stateVec_eq_one_iff_odd {n : ℕ} (S : Finset (Fin n)) :
    (∑ i : Fin n, stateVec S i = 1) ↔ Odd S.card := by
  rw [sum_stateVec, natCast_zmod2_eq_one_iff_odd]

/-- For every `n ≥ 1`, there are exactly `2 ^ (n - 1)` subsets of `Fin n` of odd cardinality. -/
theorem card_odd_finset_eq {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card { S : Finset (Fin n) // Odd S.card } = 2 ^ (n - 1) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let flip : Finset (Fin n) → Finset (Fin n) := fun S => symmDiff {i0} S
  have hflip_invol : ∀ S, flip (flip S) = S := by
    intro S
    ext x
    by_cases hx : x = i0 <;> by_cases hS : x ∈ S <;> simp [flip, symmDiff, hx, hS]
  have hflip_parity : ∀ S : Finset (Fin n), Odd (flip S).card ↔ ¬ Odd S.card := by
    intro S
    by_cases h0 : i0 ∈ S
    · have heq : flip S = S.erase i0 := by
        ext x
        by_cases hx : x = i0 <;> simp [flip, symmDiff, hx, h0]
      rw [heq, Finset.card_erase_of_mem h0]
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i0, h0⟩
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    · have heq : flip S = insert i0 S := by
        ext x
        by_cases hx : x = i0 <;> simp [flip, symmDiff, hx, h0]
      rw [heq, Finset.card_insert_of_notMem h0]
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
  have hequiv : { S : Finset (Fin n) // Odd S.card } ≃ { S : Finset (Fin n) // ¬ Odd S.card } :=
    { toFun := fun S => ⟨flip S.1, (hflip_parity S.1).not.mpr (not_not.mpr S.2)⟩
      invFun := fun S => ⟨flip S.1, (hflip_parity S.1).mpr S.2⟩
      left_inv := fun S => Subtype.ext (hflip_invol S.1)
      right_inv := fun S => Subtype.ext (hflip_invol S.1) }
  have hsum : Fintype.card { S : Finset (Fin n) // Odd S.card } +
      Fintype.card { S : Finset (Fin n) // ¬ Odd S.card } = Fintype.card (Finset (Fin n)) := by
    have h1 := Fintype.card_subtype_compl (fun S : Finset (Fin n) => Odd S.card)
    have h2 := Fintype.card_subtype_le (fun S : Finset (Fin n) => Odd S.card)
    omega
  rw [← Fintype.card_congr hequiv, Fintype.card_finset, Fintype.card_fin] at hsum
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Cardinality of the nonempty subsets of `Fin n` is `2 ^ n - 1`. -/
theorem card_nonempty_finset_eq (n : ℕ) :
    Fintype.card { S : Finset (Fin n) // S ≠ ∅ } = 2 ^ n - 1 := by
  have h := Fintype.card_subtype_compl (fun S : Finset (Fin n) => S = ∅)
  have h1 : Fintype.card { S : Finset (Fin n) // S = ∅ } = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨∅, rfl⟩, fun ⟨_, hs⟩ => Subtype.ext hs⟩
  rw [h1, Fintype.card_finset, Fintype.card_fin] at h
  omega

/-! ## Section 2: Symmetric Difference Automata (`XNFA`) and Matrix Semantics -/

/-- A symmetric difference nondeterministic finite automaton (`XNFA`) on state set `Fin n` and
alphabet `α` (Section 2.1 of Marais–van Zijl 2017). -/
structure XNFA (n : ℕ) (α : Type) where
  -- Nondeterministic transition function `δ : Q × Σ → 2^Q`.
  delta : Fin n → α → Finset (Fin n)
  -- Set of initial states `Q_0 ⊆ Q`.
  start : Finset (Fin n)
  -- Set of final (accepting) states `F ⊆ Q`.
  accept : Finset (Fin n)

namespace XNFA

variable {n : ℕ} {α : Type}

/-- Symmetric-difference subset transition `δ_D(S, σ) = ⨁_{p ∈ S} δ(p, σ)`: a state `q` lies in
`δ_D(S, σ)` iff an odd number of states `p ∈ S` transition to `q` on `σ`. -/
def deltaD (N : XNFA n α) (S : Finset (Fin n)) (a : α) : Finset (Fin n) :=
  Finset.univ.filter (fun q => Odd (S.filter (fun p => q ∈ N.delta p a)).card)

/-- Membership criterion for `deltaD`. -/
@[simp] theorem mem_deltaD (N : XNFA n α) (S : Finset (Fin n)) (a : α) (q : Fin n) :
    q ∈ N.deltaD S a ↔ Odd (S.filter (fun p => q ∈ N.delta p a)).card := by
  simp [deltaD]

/-- `δ_D(∅, σ) = ∅`. -/
@[simp] theorem deltaD_empty (N : XNFA n α) (a : α) : N.deltaD ∅ a = ∅ := by
  ext q
  simp [deltaD]

/-- `δ_D` distributes over `insert` via set symmetric difference `symmDiff`. -/
theorem deltaD_insert (N : XNFA n α) {p : Fin n} {S : Finset (Fin n)} (hp : p ∉ S) (a : α) :
    N.deltaD (insert p S) a = symmDiff (N.delta p a) (N.deltaD S a) := by
  ext q
  simp only [mem_deltaD, Finset.mem_symmDiff]
  by_cases hq : q ∈ N.delta p a
  · have hcard : ((insert p S).filter (fun r => q ∈ N.delta r a)).card =
        (S.filter (fun r => q ∈ N.delta r a)).card + 1 := by
      rw [Finset.filter_insert]
      simp only [hq, ↓reduceIte]
      rw [Finset.card_insert_of_notMem]
      simp [hp]
    rw [hcard, Nat.odd_iff, Nat.odd_iff]
    simp only [hq, true_and, not_true_eq_false]
    have hmod : ({r ∈ S | q ∈ N.delta r a}.card + 1) % 2 = 1 ↔
        ¬ {r ∈ S | q ∈ N.delta r a}.card % 2 = 1 := by omega
    simpa [or_false] using hmod
  · have hcard : ((insert p S).filter (fun r => q ∈ N.delta r a)).card =
        (S.filter (fun r => q ∈ N.delta r a)).card := by
      rw [Finset.filter_insert]
      simp only [hq, ↓reduceIte]
    rw [hcard]
    simp [hq]

/-- `δ_D({p}, σ) = δ(p, σ)`. -/
@[simp] theorem deltaD_singleton (N : XNFA n α) (p : Fin n) (a : α) :
    N.deltaD {p} a = N.delta p a := by
  rw [show ({p} : Finset (Fin n)) = insert p ∅ from rfl,
    deltaD_insert N (Finset.notMem_empty p), deltaD_empty]
  ext x
  simp [symmDiff]

/-- `δ_D` is additive with respect to symmetric difference:
`δ_D(A ⊕ B, σ) = δ_D(A, σ) ⊕ δ_D(B, σ)`. -/
theorem deltaD_symmDiff (N : XNFA n α) (A B : Finset (Fin n)) (a : α) :
    N.deltaD (symmDiff A B) a = symmDiff (N.deltaD A a) (N.deltaD B a) := by
  induction A using Finset.induction_on generalizing B with
  | empty =>
    ext x
    simp [symmDiff]
  | @insert p A hp ih =>
    by_cases hpb : p ∈ B
    · have h1 : symmDiff (insert p A) B = symmDiff A (B.erase p) := by
        ext x
        by_cases hx : x = p <;> simp [symmDiff, hx, hp, hpb]
      have h2 : B = insert p (B.erase p) := (Finset.insert_erase hpb).symm
      rw [h1, ih (B.erase p), deltaD_insert N hp]
      conv_rhs => rw [h2, deltaD_insert N (Finset.notMem_erase p B)]
      ext x
      by_cases h1x : x ∈ N.delta p a <;>
        by_cases h2x : x ∈ N.deltaD A a <;>
        by_cases h3x : x ∈ N.deltaD (B.erase p) a <;>
        simp [symmDiff, h1x, h2x, h3x]
    · have h1 : symmDiff (insert p A) B = insert p (symmDiff A B) := by
        ext x
        by_cases hx : x = p <;> simp [symmDiff, hx, hp, hpb]
      have hpab : p ∉ symmDiff A B := by simp [symmDiff, hp, hpb]
      rw [h1, deltaD_insert N hpab, ih B, deltaD_insert N hp]
      ext x
      by_cases h1x : x ∈ N.delta p a <;>
        by_cases h2x : x ∈ N.deltaD A a <;>
        by_cases h3x : x ∈ N.deltaD B a <;>
        simp [symmDiff, h1x, h2x, h3x]

/-- Equivalent `RS59DFA` (`XDFA`) obtained by the symmetric-difference subset construction with
parity acceptance (`|S ∩ F|` odd). -/
def toXDFA (N : XNFA n α) : RS59DFA (Finset (Fin n)) α where
  start := N.start
  step := N.deltaD
  accept := fun S => decide (Odd (S ∩ N.accept).card)

/-- Language acceptance predicate of an `XNFA` via its equivalent `XDFA`. -/
def accepts (N : XNFA n α) (w : List α) : Prop :=
  N.toXDFA.accepts w

/-- Transition matrix `M_σ ∈ GF(2)^{n × n}` of an `XNFA` for symbol `σ`: row `p` encodes `δ(p, σ)`. -/
def transMatrix (N : XNFA n α) (a : α) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun p q => if q ∈ N.delta p a then 1 else 0

/-- Construct an `XNFA` from a family of `GF(2)` transition matrices, initial subset, and final
subset. -/
def ofMatrices (M : α → Matrix (Fin n) (Fin n) (ZMod 2))
    (start accept : Finset (Fin n)) : XNFA n α where
  delta := fun p a => Finset.univ.filter (fun q => M a p q = 1)
  start := start
  accept := accept

/-- The transition matrices of `XNFA.ofMatrices M start accept` recover `M` verbatim. -/
@[simp] theorem transMatrix_ofMatrices (M : α → Matrix (Fin n) (Fin n) (ZMod 2))
    (start accept : Finset (Fin n)) (a : α) :
    (ofMatrices M start accept).transMatrix a = M a := by
  ext p q
  rcases zmod2_eq_zero_or_one (M a p q) with h | h <;> simp [transMatrix, ofMatrices, h]

/-- Word transition matrix `M_w = M_{σ_1} · M_{σ_2} · ... · M_{σ_k}` for a matrix family `M`. -/
def wordMatrix (M : α → Matrix (Fin n) (Fin n) (ZMod 2)) :
    List α → Matrix (Fin n) (Fin n) (ZMod 2)
  | [] => 1
  | a :: w => M a * wordMatrix M w

/-- `M_ε = I`. -/
@[simp] theorem wordMatrix_nil (M : α → Matrix (Fin n) (Fin n) (ZMod 2)) :
    wordMatrix M [] = 1 := rfl

/-- `M_{a :: w} = M_a · M_w`. -/
@[simp] theorem wordMatrix_cons (M : α → Matrix (Fin n) (Fin n) (ZMod 2)) (a : α) (w : List α) :
    wordMatrix M (a :: w) = M a * wordMatrix M w := rfl

/-- `M_{u ++ v} = M_u · M_v`. -/
theorem wordMatrix_append (M : α → Matrix (Fin n) (Fin n) (ZMod 2)) (u v : List α) :
    wordMatrix M (u ++ v) = wordMatrix M u * wordMatrix M v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Matrix.mul_assoc]

/-- `M_{a^k} = M_a^k`. -/
theorem wordMatrix_replicate (M : α → Matrix (Fin n) (Fin n) (ZMod 2)) (k : ℕ) (a : α) :
    wordMatrix M (List.replicate k a) = (M a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, wordMatrix_cons, ih, pow_succ']

/-- One-step equivalence between symmetric-difference subset transition and `GF(2)` row-vector
multiplication: `v(δ_D(S, σ)) = v(S) · M_σ`. -/
theorem stateVec_deltaD (N : XNFA n α) (S : Finset (Fin n)) (a : α) :
    stateVec (N.deltaD S a) = stateVec S ᵥ* N.transMatrix a := by
  ext q
  simp only [vecMul, dotProduct, stateVec, transMatrix, mem_deltaD]
  have hsum : (∑ p : Fin n, (if p ∈ S then (1 : ZMod 2) else 0) *
      (if q ∈ N.delta p a then (1 : ZMod 2) else 0)) =
      ((S.filter (fun p => q ∈ N.delta p a)).card : ZMod 2) := by
    have hrew : (∑ p : Fin n, (if p ∈ S then (1 : ZMod 2) else 0) *
        (if q ∈ N.delta p a then (1 : ZMod 2) else 0)) =
        ∑ p : Fin n, if p ∈ S.filter (fun r => q ∈ N.delta r a) then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ S <;> by_cases hq : q ∈ N.delta p a <;> simp [hp, hq]
    rw [hrew, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum]
  by_cases hodd : Odd (S.filter (fun p => q ∈ N.delta p a)).card
  · simp only [hodd, ↓reduceIte]
    exact ((natCast_zmod2_eq_one_iff_odd _).mpr hodd).symm
  · simp only [hodd, ↓reduceIte]
    have hev : Even (S.filter (fun p => q ∈ N.delta p a)).card := Nat.not_odd_iff_even.mp hodd
    exact ((natCast_zmod2_eq_zero_iff_even _).mpr hev).symm

/-- Multi-step equivalence from any starting subset `S`:
`v(evalFrom S w) = v(S) · M_w`. -/
theorem stateVec_evalFrom (N : XNFA n α) (S : Finset (Fin n)) (w : List α) :
    stateVec (N.toXDFA.evalFrom S w) = stateVec S ᵥ* wordMatrix N.transMatrix w := by
  induction w generalizing S with
  | nil => simp [RS59DFA.evalFrom]
  | cons a w ih =>
    simp only [RS59DFA.evalFrom_cons, wordMatrix_cons]
    change stateVec (N.toXDFA.evalFrom (N.deltaD S a) w) = _
    rw [ih, stateVec_deltaD, Matrix.vecMul_vecMul]

/-- Multi-step equivalence from `Q_0`: `v(eval w) = v(Q_0) · M_w`. -/
theorem stateVec_eval (N : XNFA n α) (w : List α) :
    stateVec (N.toXDFA.eval w) = stateVec N.start ᵥ* wordMatrix N.transMatrix w :=
  stateVec_evalFrom N N.start w

/-- Word weight `Δ(w) = v(Q_0) · M_w · v(F)^T ∈ GF(2)` of an `XNFA`. -/
def weight (N : XNFA n α) (w : List α) : ZMod 2 :=
  dotProduct (stateVec N.start ᵥ* wordMatrix N.transMatrix w) (stateVec N.accept)

/-- Exact equivalence between `XNFA` parity acceptance and `GF(2)` weighted-automaton semantics:
`N` accepts `w` iff `Δ(w) = 1`. -/
theorem accepts_iff_weight_eq_one (N : XNFA n α) (w : List α) :
    N.accepts w ↔ N.weight w = 1 := by
  unfold accepts RS59DFA.accepts weight
  rw [← stateVec_eval, dotProduct_stateVec_eq_one_iff]
  simp [toXDFA]

end XNFA

/-! ## Section 3: Self-Verifying Symmetric Difference Automata (`SVXNFA`) & `2^n - 1` Bound -/

/-- A self-verifying symmetric difference finite automaton (`SV-XNFA`, Definition 2 of
Marais–van Zijl 2017). Notably, `acceptF ∩ rejectF` is unrestricted and may be nonempty; the
self-verification condition requires that for every word `w`, the reached subset contains an odd
number of states from `acceptF` or an odd number from `rejectF`, but not both. -/
structure SVXNFA (n : ℕ) (α : Type) where
  -- Nondeterministic transition function `δ : Q × Σ → 2^Q`.
  delta : Fin n → α → Finset (Fin n)
  -- Initial state subset `Q_0 ⊆ Q`.
  start : Finset (Fin n)
  -- Accepting state subset `F^a ⊆ Q`.
  acceptF : Finset (Fin n)
  -- Rejecting state subset `F^r ⊆ Q` (`F^a ∩ F^r` unrestricted).
  rejectF : Finset (Fin n)
  -- Self-verification condition: `accept(w) ≠ reject(w)` in `GF(2)` for all `w ∈ Σ^*`.
  sv_cond : ∀ w : List α,
    dotProduct
      (stateVec start ᵥ* XNFA.wordMatrix (fun a p q => if q ∈ delta p a then 1 else 0) w)
      (stateVec acceptF) ≠
    dotProduct
      (stateVec start ᵥ* XNFA.wordMatrix (fun a p q => if q ∈ delta p a then 1 else 0) w)
      (stateVec rejectF)

namespace SVXNFA

variable {n : ℕ} {α : Type}

/-- Underlying `XNFA` for the accepting view `(Q, Σ, δ, Q_0, F^a)`. -/
def toXNFA (N : SVXNFA n α) : XNFA n α where
  delta := N.delta
  start := N.start
  accept := N.acceptF

/-- Transition matrix `M_σ` of an `SVXNFA`. -/
def transMatrix (N : SVXNFA n α) (a : α) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  N.toXNFA.transMatrix a

/-- Word transition matrix `M_w` of an `SVXNFA`. -/
def wordMatrix (N : SVXNFA n α) (w : List α) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  XNFA.wordMatrix N.transMatrix w

/-- Reached `XDFA` state subset after reading `w` from `Q_0`. -/
def evalSubset (N : SVXNFA n α) (w : List α) : Finset (Fin n) :=
  N.toXNFA.toXDFA.eval w

/-- `GF(2)` acceptance weight `accept(w) = v(Q_0) · M_w · v(F^a)^T`. -/
def acceptWeight (N : SVXNFA n α) (w : List α) : ZMod 2 :=
  dotProduct (stateVec N.start ᵥ* N.wordMatrix w) (stateVec N.acceptF)

/-- `GF(2)` rejection weight `reject(w) = v(Q_0) · M_w · v(F^r)^T`. -/
def rejectWeight (N : SVXNFA n α) (w : List α) : ZMod 2 :=
  dotProduct (stateVec N.start ᵥ* N.wordMatrix w) (stateVec N.rejectF)

/-- Language acceptance predicate of an `SVXNFA`. -/
def accepts (N : SVXNFA n α) (w : List α) : Prop :=
  N.toXNFA.accepts w

/-- Explicit rejection predicate of an `SVXNFA`: `reject(w) = 1`. -/
def rejects (N : SVXNFA n α) (w : List α) : Prop :=
  N.rejectWeight w = 1

/-- An SV-assignment is trivial if either `F^a` or `F^r` is empty (Section 2.3). -/
def IsTrivialAssignment (N : SVXNFA n α) : Prop :=
  N.acceptF = ∅ ∨ N.rejectF = ∅

/-- An SV-assignment is non-trivial if both `F^a` and `F^r` are nonempty. -/
def IsNonTrivialAssignment (N : SVXNFA n α) : Prop :=
  N.acceptF.Nonempty ∧ N.rejectF.Nonempty

/-- `stateVec` of the reached subset equals `v(Q_0) · M_w`. -/
theorem stateVec_evalSubset (N : SVXNFA n α) (w : List α) :
    stateVec (N.evalSubset w) = stateVec N.start ᵥ* N.wordMatrix w :=
  N.toXNFA.stateVec_eval w

/-- `accepts w ↔ acceptWeight w = 1`. -/
theorem accepts_iff_acceptWeight (N : SVXNFA n α) (w : List α) :
    N.accepts w ↔ N.acceptWeight w = 1 :=
  N.toXNFA.accepts_iff_weight_eq_one w

/-- `rejects w ↔ Odd |evalSubset w ∩ F^r|`. -/
theorem rejects_iff_odd (N : SVXNFA n α) (w : List α) :
    N.rejects w ↔ Odd (N.evalSubset w ∩ N.rejectF).card := by
  unfold rejects rejectWeight
  rw [← stateVec_evalSubset, dotProduct_stateVec_eq_one_iff]

/-- The matrix SV-condition is equivalent to requiring that every reached subset has odd overlap
with `F^a` iff it has even overlap with `F^r`. -/
theorem sv_cond_iff_parity (N : SVXNFA n α) (w : List α) :
    N.acceptWeight w ≠ N.rejectWeight w ↔
      (Odd (N.evalSubset w ∩ N.acceptF).card ↔ ¬ Odd (N.evalSubset w ∩ N.rejectF).card) := by
  unfold acceptWeight rejectWeight
  rw [← stateVec_evalSubset, dotProduct_stateVec, dotProduct_stateVec]
  rcases zmod2_eq_zero_or_one ((N.evalSubset w ∩ N.acceptF).card : ZMod 2) with ha | ha <;>
    rcases zmod2_eq_zero_or_one ((N.evalSubset w ∩ N.rejectF).card : ZMod 2) with hr | hr
  · rw [ha, hr]
    have ha' : ¬ Odd (N.evalSubset w ∩ N.acceptF).card := by
      intro h; exact absurd ((natCast_zmod2_eq_one_iff_odd _).mpr h) (by rw [ha]; decide)
    have hr' : ¬ Odd (N.evalSubset w ∩ N.rejectF).card := by
      intro h; exact absurd ((natCast_zmod2_eq_one_iff_odd _).mpr h) (by rw [hr]; decide)
    simp [ha', hr']
  · rw [ha, hr]
    have ha' : ¬ Odd (N.evalSubset w ∩ N.acceptF).card := by
      intro h; exact absurd ((natCast_zmod2_eq_one_iff_odd _).mpr h) (by rw [ha]; decide)
    have hr' : Odd (N.evalSubset w ∩ N.rejectF).card :=
      (natCast_zmod2_eq_one_iff_odd _).mp hr
    simp [ha', hr']
  · rw [ha, hr]
    have ha' : Odd (N.evalSubset w ∩ N.acceptF).card :=
      (natCast_zmod2_eq_one_iff_odd _).mp ha
    have hr' : ¬ Odd (N.evalSubset w ∩ N.rejectF).card := by
      intro h; exact absurd ((natCast_zmod2_eq_one_iff_odd _).mpr h) (by rw [hr]; decide)
    simp [ha', hr']
  · rw [ha, hr]
    have ha' : Odd (N.evalSubset w ∩ N.acceptF).card :=
      (natCast_zmod2_eq_one_iff_odd _).mp ha
    have hr' : Odd (N.evalSubset w ∩ N.rejectF).card :=
      (natCast_zmod2_eq_one_iff_odd _).mp hr
    simp [ha', hr']

/-- Every word is either explicitly accepted or explicitly rejected, and never both. -/
theorem rejects_iff_not_accepts (N : SVXNFA n α) (w : List α) :
    N.rejects w ↔ ¬ N.accepts w := by
  rw [accepts_iff_acceptWeight]
  have hne : N.acceptWeight w ≠ N.rejectWeight w := N.sv_cond w
  rcases zmod2_eq_zero_or_one (N.acceptWeight w) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (N.rejectWeight w) with hr | hr <;>
    simp_all [rejects]

/-- No word can ever reach the empty subset `∅` in an `SVXNFA`, because `0 ⬝ᵥ v(F^a) = 0 =
0 ⬝ᵥ v(F^r)` violates the SV-condition. -/
theorem evalSubset_ne_empty (N : SVXNFA n α) (w : List α) :
    N.evalSubset w ≠ ∅ := by
  intro hemp
  have h0 : stateVec N.start ᵥ* N.wordMatrix w = 0 := by
    rw [← stateVec_evalSubset, hemp, stateVec_empty]
  have hne : N.acceptWeight w ≠ N.rejectWeight w := N.sv_cond w
  unfold acceptWeight rejectWeight at hne
  rw [h0, zero_dotProduct, zero_dotProduct] at hne
  exact hne rfl

/-- The initial subset `Q_0` of any `SVXNFA` is nonempty. -/
theorem start_ne_empty (N : SVXNFA n α) : N.start ≠ ∅ :=
  N.evalSubset_ne_empty []

/-- Equivalent `RS59DFA` (`SV-XDFA`) of an `n`-state `SVXNFA` over the `(2^n - 1)`-element state
space of nonempty subsets `{ S : Finset (Fin n) // S ≠ ∅ }`. -/
def toSVXDFA (N : SVXNFA n α) : RS59DFA { S : Finset (Fin n) // S ≠ ∅ } α where
  start := ⟨N.start, N.start_ne_empty⟩
  step := fun ⟨S, _⟩ a =>
    if h : N.toXNFA.deltaD S a ≠ ∅ then ⟨N.toXNFA.deltaD S a, h⟩
    else ⟨N.start, N.start_ne_empty⟩
  accept := fun S => decide (Odd (S.1 ∩ N.acceptF).card)

/-- Along every word `w`, `N.toSVXDFA.eval w` tracks `N.evalSubset w` verbatim without ever taking
the fallback branch. -/
theorem toSVXDFA_eval_val (N : SVXNFA n α) (w : List α) :
    (N.toSVXDFA.eval w).1 = N.evalSubset w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have hne : N.toXNFA.deltaD (N.evalSubset w) a ≠ ∅ := by
      have h := N.evalSubset_ne_empty (w ++ [a])
      simpa [evalSubset, RS59DFA.eval_append, XNFA.toXDFA] using h
    rw [RS59DFA.eval_append]
    have hstep : (N.toSVXDFA.evalFrom (N.toSVXDFA.eval w) [a]).1 =
        (N.toSVXDFA.step (N.toSVXDFA.eval w) a).1 := rfl
    rw [hstep]
    rcases he : N.toSVXDFA.eval w with ⟨S, hS⟩
    have hSeq : S = N.evalSubset w := by simpa [he] using ih
    subst hSeq
    dsimp only [toSVXDFA]
    split_ifs
    · simp [evalSubset, RS59DFA.eval_append, XNFA.toXDFA]

/-- `toSVXDFA N` accepts the exact same language as `N`. -/
theorem toSVXDFA_accepts (N : SVXNFA n α) (w : List α) :
    N.toSVXDFA.accepts w ↔ N.accepts w := by
  have h := N.toSVXDFA_eval_val w
  unfold evalSubset at h
  change decide (Odd ((N.toSVXDFA.eval w).1 ∩ N.acceptF).card) = true ↔
    decide (Odd (N.toXNFA.toXDFA.eval w ∩ N.acceptF).card) = true
  rw [h]

/-- Exact state count of `toSVXDFA`: `2 ^ n - 1`. -/
theorem toSVXDFA_card (n : ℕ) :
    Fintype.card { S : Finset (Fin n) // S ≠ ∅ } = 2 ^ n - 1 :=
  card_nonempty_finset_eq n

/-- **General `2^n - 1` State-Complexity Upper Bound (Section 4):** every `n`-state `SV-XNFA` over
any alphabet `α` has an equivalent `RS59DFA` with `2^n - 1` states. -/
theorem mvz17_svxnfa_upper_bound_2_pow_sub_one (N : SVXNFA n α) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : RS59DFA Q α),
      (∀ w, A.accepts w ↔ N.accepts w) ∧ Fintype.card Q = 2 ^ n - 1 :=
  ⟨{ S : Finset (Fin n) // S ≠ ∅ }, inferInstance, inferInstance, N.toSVXDFA,
    N.toSVXDFA_accepts, toSVXDFA_card n⟩

/-- Construct an `SVXNFA` directly from `GF(2)` matrices and final sets, given the matrix
SV-condition. -/
def ofMatrices (M : α → Matrix (Fin n) (Fin n) (ZMod 2))
    (start acceptF rejectF : Finset (Fin n))
    (hsv : ∀ w : List α,
      dotProduct (stateVec start ᵥ* XNFA.wordMatrix M w) (stateVec acceptF) ≠
      dotProduct (stateVec start ᵥ* XNFA.wordMatrix M w) (stateVec rejectF)) : SVXNFA n α where
  delta := fun p a => Finset.univ.filter (fun q => M a p q = 1)
  start := start
  acceptF := acceptF
  rejectF := rejectF
  sv_cond := by
    have hM : (fun a p q => if q ∈ Finset.univ.filter (fun q => M a p q = 1) then (1 : ZMod 2)
        else 0) = M := by
      funext a p q
      rcases zmod2_eq_zero_or_one (M a p q) with h | h <;> simp [h]
    rw [hM]
    exact hsv

/-- The transition matrices of `SVXNFA.ofMatrices` recover `M`. -/
@[simp] theorem transMatrix_ofMatrices (M : α → Matrix (Fin n) (Fin n) (ZMod 2))
    (start acceptF rejectF : Finset (Fin n))
    (hsv : ∀ w : List α,
      dotProduct (stateVec start ᵥ* XNFA.wordMatrix M w) (stateVec acceptF) ≠
      dotProduct (stateVec start ᵥ* XNFA.wordMatrix M w) (stateVec rejectF))
    (a : α) :
    (ofMatrices M start acceptF rejectF hsv).transMatrix a = M a :=
  XNFA.transMatrix_ofMatrices M start acceptF a

end SVXNFA

/-! ## Section 4: Companion Matrices, Lemma 1, Example 1, and Column-Vector Refutation -/

/-- Canonical companion matrix (Figure 1 of Marais–van Zijl 2017) for a monic degree-`n`
polynomial `c(X) = X^n + c_{n-1} X^{n-1} + ... + c_1 X + c_0` over `ZMod 2`:
rows `0 .. n - 2` shift right by `1`, and row `n - 1` holds `[c_0, c_1, ..., c_{n-1}]`. -/
def companionMatrix (n : ℕ) (c : (ZMod 2)[X]) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j =>
    if i.val + 1 < n then
      if j.val = i.val + 1 then 1 else 0
    else
      c.coeff j.val

/-- Bijection map `f` from `GF(2)` state vectors `s : Fin n → ZMod 2` to polynomials of degree
`< n`: `f(s) = ∑_{i=0}^{n-1} s_i X^i`. -/
noncomputable def vecToPoly {n : ℕ} (v : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (v i) * X ^ i.val

/-- Inverse projection from polynomials over `ZMod 2` to length-`n` coefficient vectors. -/
def polyToVec (n : ℕ) (p : (ZMod 2)[X]) : Fin n → ZMod 2 :=
  fun i => p.coeff i.val

/-- Coefficient formula for `vecToPoly v`: equals `v ⟨k, _⟩` for `k < n` and `0` for `k ≥ n`. -/
theorem coeff_vecToPoly {n : ℕ} (v : Fin n → ZMod 2) (k : ℕ) :
    (vecToPoly v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  unfold vecToPoly
  rw [finsetSum_coeff]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro i _ hne
      have hne' : k ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [coeff_C_mul, coeff_X_pow, hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro i _
    have hne : k ≠ i.val := by omega
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- `polyToVec n (vecToPoly v) = v`. -/
@[simp] theorem polyToVec_vecToPoly {n : ℕ} (v : Fin n → ZMod 2) :
    polyToVec n (vecToPoly v) = v := by
  ext i
  simp [polyToVec, coeff_vecToPoly, i.isLt]

/-- Degree bound from vanishing upper coefficients: if `p.coeff k = 0` for all `k ≥ n`, then
`p.degree < n`. -/
theorem degree_lt_of_coeff_zero {n : ℕ} {p : (ZMod 2)[X]}
    (h : ∀ k : ℕ, n ≤ k → p.coeff k = 0) : p.degree < (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · rw [hp, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe n
  · rw [Polynomial.degree_eq_natDegree hp]
    refine Nat.cast_lt.mpr (Nat.lt_of_not_le fun hle => ?_)
    exact Polynomial.leadingCoeff_ne_zero.mpr hp (h p.natDegree hle)

/-- Every `vecToPoly v` has degree strictly less than `n` (in `WithBot ℕ`). -/
theorem degree_vecToPoly_lt {n : ℕ} (v : Fin n → ZMod 2) :
    (vecToPoly v).degree < (n : WithBot ℕ) := by
  refine degree_lt_of_coeff_zero fun k hk => ?_
  rw [coeff_vecToPoly]
  have hnot : ¬ (k < n) := by omega
  simp [hnot]

/-- `vecToPoly (polyToVec n p) = p` whenever `p.degree < n`. -/
theorem vecToPoly_polyToVec {n : ℕ} {p : (ZMod 2)[X]} (hp : p.degree < (n : WithBot ℕ)) :
    vecToPoly (polyToVec n p) = p := by
  ext k
  rw [coeff_vecToPoly]
  by_cases hk : k < n
  · simp [polyToVec, hk]
  · simp only [hk, ↓reduceDIte]
    have hge : p.degree < (k : WithBot ℕ) := lt_of_lt_of_le hp (Nat.cast_le.mpr (by omega))
    exact (Polynomial.coeff_eq_zero_of_degree_lt hge).symm

/-- `vecToPoly` is injective. -/
theorem vecToPoly_injective {n : ℕ} : Function.Injective (@vecToPoly n) :=
  Function.LeftInverse.injective polyToVec_vecToPoly

/-- `vecToPoly` is additive. -/
theorem vecToPoly_add {n : ℕ} (u v : Fin n → ZMod 2) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  ext k
  by_cases hk : k < n <;> simp [coeff_vecToPoly, hk]

/-- `vecToPoly` of the zero vector is `0`. -/
@[simp] theorem vecToPoly_zero {n : ℕ} : vecToPoly (0 : Fin n → ZMod 2) = 0 := by
  ext k
  by_cases hk : k < n <;> simp [coeff_vecToPoly, hk]

/-- `vecToPoly` of the singleton basis vector `{q_i}` is `X^i`. -/
theorem vecToPoly_stateVec_singleton {n : ℕ} (i : Fin n) :
    vecToPoly (stateVec ({i} : Finset (Fin n))) = X ^ i.val := by
  ext k
  rw [coeff_vecToPoly, coeff_X_pow]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    by_cases heq : k = i.val
    · subst heq
      simp [stateVec]
    · have hi : (⟨k, hk⟩ : Fin n) ≠ i := fun h => heq (congrArg Fin.val h)
      simp [stateVec, hi, heq]
  · simp only [hk, ↓reduceDIte]
    have hne : k ≠ i.val := by omega
    simp [hne]

/-- Evaluating `vecToPoly v` at `1` equals the sum of coordinates `∑ i, v i`. -/
theorem eval_one_vecToPoly {n : ℕ} (v : Fin n → ZMod 2) :
    (vecToPoly v).eval 1 = ∑ i : Fin n, v i := by
  unfold vecToPoly
  simp [eval_finsetSum]

/-- Evaluating `vecToPoly (stateVec S)` at `1` equals `1` iff `S` has odd cardinality. -/
theorem eval_one_vecToPoly_stateVec_iff_odd {n : ℕ} (S : Finset (Fin n)) :
    (vecToPoly (stateVec S)).eval 1 = 1 ↔ Odd S.card := by
  rw [eval_one_vecToPoly, sum_stateVec_eq_one_iff_odd]

/-- Coordinate formula for row-vector multiplication by `companionMatrix n c`. -/
theorem vecMul_companionMatrix_apply {n : ℕ} (hn : 1 ≤ n) (c : (ZMod 2)[X])
    (v : Fin n → ZMod 2) (j : Fin n) :
    (v ᵥ* companionMatrix n c) j =
      (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) +
        v ⟨n - 1, by omega⟩ * c.coeff j.val := by
  simp only [vecMul, dotProduct, companionMatrix]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsplit : ∑ i : Fin n, v i * (if i.val + 1 < n then
      (if j.val = i.val + 1 then (1 : ZMod 2) else 0) else c.coeff j.val) =
      v last * c.coeff j.val +
      ∑ i ∈ Finset.univ.erase last, v i *
        (if j.val = i.val + 1 then (1 : ZMod 2) else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
    congr 1
    · have hnot : ¬ (last.val + 1 < n) := by simp [last]; omega
      simp [hnot]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ last := Finset.ne_of_mem_erase hi
      have hlt : i.val + 1 < n := by
        have := i.isLt
        have hval : i.val ≠ n - 1 := fun h => hne (Fin.ext h)
        omega
      simp [hlt]
  rw [hsplit, add_comm]
  congr 1
  by_cases hj : 0 < j.val
  · simp only [hj, ↓reduceDIte]
    let prev : Fin n := ⟨j.val - 1, by omega⟩
    have hprev_mem : prev ∈ Finset.univ.erase last := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      have := congrArg Fin.val h
      simp [prev, last] at this
      omega
    rw [Finset.sum_eq_single prev]
    · have heq : j.val = prev.val + 1 := by simp [prev]; omega
      simp only [heq, ↓reduceIte, mul_one]
      congr 1
    · intro i _ hne
      have hne' : j.val ≠ i.val + 1 := fun h => hne (Fin.ext (by simp [prev]; omega))
      simp [hne']
    · intro h; exact absurd hprev_mem h
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro i _
    have hne : j.val ≠ i.val + 1 := by omega
    simp [hne]

/-- Helper: `(a * (b %ₘ c)) %ₘ c = (a * b) %ₘ c` for any monic polynomial `c` over `ZMod 2`. -/
theorem mul_modByMonic_right (a b : (ZMod 2)[X]) {c : (ZMod 2)[X]} (hc : c.Monic) :
    (a * (b %ₘ c)) %ₘ c = (a * b) %ₘ c := by
  have h1 : (a * (b %ₘ c)) %ₘ c + c * (a * (b /ₘ c) + (a * (b %ₘ c)) /ₘ c) = a * b := by
    have hb := Polynomial.modByMonic_add_div b c
    have hab := Polynomial.modByMonic_add_div (a * (b %ₘ c)) c
    calc (a * (b %ₘ c)) %ₘ c + c * (a * (b /ₘ c) + (a * (b %ₘ c)) /ₘ c)
        = ((a * (b %ₘ c)) %ₘ c + c * ((a * (b %ₘ c)) /ₘ c)) + a * (c * (b /ₘ c)) := by ring
      _ = a * (b %ₘ c) + a * (c * (b /ₘ c)) := by rw [hab]
      _ = a * (b %ₘ c + c * (b /ₘ c)) := by rw [← mul_add]
      _ = a * b := by rw [hb]
  exact (Polynomial.div_modByMonic_unique _ _ hc
    ⟨h1, Polynomial.degree_modByMonic_lt _ hc⟩).2.symm

/-- **Lemma 1 (Marais–van Zijl 2017, corrected to row-vector multiplication):** for a monic
polynomial `c` of degree `n ≥ 1`, multiplying a row state vector `v` on the right by
`companionMatrix n c` corresponds exactly to multiplying `vecToPoly v` by `X` modulo `c`. -/
theorem mvz17_lemma1_companion_poly_map {n : ℕ} (hn : 1 ≤ n) {c : (ZMod 2)[X]}
    (hmonic : c.Monic) (hdeg : c.natDegree = n) (v : Fin n → ZMod 2) :
    vecToPoly (v ᵥ* companionMatrix n c) = (X * vecToPoly v) %ₘ c := by
  have hcdeg : c.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
  let last : Fin n := ⟨n - 1, by omega⟩
  have heq : X * vecToPoly v = c * C (v last) + vecToPoly (v ᵥ* companionMatrix n c) := by
    ext k
    rw [coeff_add, coeff_mul_C, coeff_vecToPoly]
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      have h0lt : 0 < n := by omega
      simp only [h0lt, ↓reduceDIte]
      rw [vecMul_companionMatrix_apply hn c v ⟨0, h0lt⟩]
      simp only [Nat.not_lt_zero, ↓reduceDIte, zero_add]
      change (0 : ZMod 2) = c.coeff 0 * v last + v last * c.coeff 0
      rw [mul_comm (v last)]
      exact (zmod2_add_self _).symm
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      by_cases hk : k + 1 < n
      · simp only [hk, ↓reduceDIte]
        rw [coeff_vecToPoly]
        have hk' : k < n := by omega
        simp only [hk', ↓reduceDIte]
        rw [vecMul_companionMatrix_apply hn c v ⟨k + 1, hk⟩]
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
        have hcomm : c.coeff (k + 1) * v last = v last * c.coeff (k + 1) := mul_comm _ _
        rw [hcomm, ← add_assoc, add_comm (v last * c.coeff (k + 1)), add_assoc,
          zmod2_add_self, add_zero]
      · simp only [hk, ↓reduceDIte, add_zero]
        by_cases hkn : k + 1 = n
        · have hlc : c.coeff (k + 1) = 1 := by
            rw [hkn, ← hdeg]
            exact hmonic.leadingCoeff
          rw [hlc, one_mul, coeff_vecToPoly]
          have hk' : k < n := by omega
          simp only [hk', ↓reduceDIte]
          congr 1
          exact Fin.ext (by simp [last]; omega)
        · have hc0 : c.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hc0, zero_mul, coeff_vecToPoly]
          have hnotk : ¬ (k < n) := by omega
          simp [hnotk]
  have huniq := Polynomial.div_modByMonic_unique (f := X * vecToPoly v) (C (v last))
    (vecToPoly (v ᵥ* companionMatrix n c)) hmonic
    ⟨by rw [add_comm]; exact heq.symm, by rw [hcdeg]; exact degree_vecToPoly_lt _⟩
  exact huniq.2.symm

/-- Iterated Lemma 1: applying `companionMatrix n c` `k` times corresponds to multiplying
`vecToPoly v` by `X ^ k` modulo `c`. -/
theorem mvz17_lemma1_companion_pow_poly_map {n : ℕ} (hn : 1 ≤ n) {c : (ZMod 2)[X]}
    (hmonic : c.Monic) (hdeg : c.natDegree = n) (v : Fin n → ZMod 2) (k : ℕ) :
    vecToPoly (v ᵥ* (companionMatrix n c) ^ k) = (X ^ k * vecToPoly v) %ₘ c := by
  induction k with
  | zero =>
    have hcdeg : c.degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
    simp only [pow_zero, Matrix.vecMul_one, one_mul]
    exact ((Polynomial.modByMonic_eq_self_iff hmonic).mpr
      (by rw [hcdeg]; exact degree_vecToPoly_lt v)).symm
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, mvz17_lemma1_companion_poly_map hn hmonic hdeg, ih,
      mul_modByMonic_right _ _ hmonic, ← mul_assoc, ← pow_succ']

/-- Specialized iterated Lemma 1 starting from `Q_0 = {q_0}` (`vecToPoly = 1`):
`vecToPoly (v({q_0}) · M^k) = X^k %ₘ c`. -/
theorem mvz17_lemma1_start_q0_pow {n : ℕ} (hn : 1 ≤ n) {c : (ZMod 2)[X]}
    (hmonic : c.Monic) (hdeg : c.natDegree = n) (k : ℕ) :
    vecToPoly (stateVec ({⟨0, by omega⟩} : Finset (Fin n)) ᵥ* (companionMatrix n c) ^ k) =
      X ^ k %ₘ c := by
  rw [mvz17_lemma1_companion_pow_poly_map hn hmonic hdeg, vecToPoly_stateVec_singleton,
    pow_zero, mul_one]

/-- Helper for companion-matrix characteristic polynomial: the `(n-1, 0)` minor of
`charmatrix (companionMatrix (m+1) c)` is upper-triangular with `1`s on the diagonal, hence has
determinant `1`. -/
private theorem companionMatrix_submatrix_last_zero_det (m : ℕ) (c : (ZMod 2)[X]) :
    ((companionMatrix (m + 1) c).charmatrix.submatrix
      (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove).det = 1 := by
  rw [← Matrix.det_transpose]
  have htri : (((companionMatrix (m + 1) c).charmatrix.submatrix
      (Fin.last m).succAbove (0 : Fin (m + 1)).succAbove)ᵀ).BlockTriangular id := by
    intro i j hij
    have hij' : j.val < i.val := hij
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.succAbove_last,
      Fin.succAbove_zero]
    have hne : j.castSucc ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    rw [Matrix.charmatrix_apply_ne (h := hne)]
    have hcm : companionMatrix (m + 1) c j.castSucc i.succ = 0 := by
      unfold companionMatrix
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hlt : j.val + 1 < m + 1 := Nat.add_lt_add_right j.isLt 1
      have hneq : i.val ≠ j.val := by omega
      simp [hlt, hneq]
    simp [hcm]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
  have hne : i.castSucc ≠ i.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  rw [Matrix.charmatrix_apply_ne (h := hne)]
  have hcm : companionMatrix (m + 1) c i.castSucc i.succ = 1 := by
    unfold companionMatrix
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hlt : i.val + 1 < m + 1 := Nat.add_lt_add_right i.isLt 1
    simp [hlt]
  rw [hcm, map_one, zmod2_poly_neg_eq]

/-- Helper: stripping the constant term of a polynomial `c` via `divX` matches the `(0, 0)`
submatrix of `companionMatrix (m + 1) c`. -/
private theorem companionMatrix_submatrix_zero_zero (m : ℕ) (c : (ZMod 2)[X]) :
    (companionMatrix (m + 1) c).charmatrix.submatrix
      (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove =
      (companionMatrix m c.divX).charmatrix := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq]
    congr 2
    by_cases hlt : i.val + 1 < m
    · simp [companionMatrix, hlt]
    · simp [companionMatrix, hlt, Polynomial.coeff_divX]
  · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    rw [Matrix.charmatrix_apply_ne (h := hne), Matrix.charmatrix_apply_ne (h := hij)]
    congr 2
    by_cases hlt : i.val + 1 < m
    · simp [companionMatrix, hlt]
    · simp [companionMatrix, hlt, Polynomial.coeff_divX]

/-- **Characteristic Polynomial of the Companion Matrix (Section 3, Figure 1):**
for every monic polynomial `c` of degree `n` over `ZMod 2`,
`(companionMatrix n c).charpoly = c`. -/
theorem companionMatrix_charpoly (n : ℕ) :
    ∀ (c : (ZMod 2)[X]), c.Monic → c.natDegree = n → (companionMatrix n c).charpoly = c := by
  induction n with
  | zero =>
    intro c hmonic hdeg
    have hc : c = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
    subst hc
    exact Matrix.charpoly_isEmpty
  | succ m ih =>
    intro c hmonic hdeg
    have hdiv_monic : c.divX.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_divX_eq_natDegree_tsub_one,
        Polynomial.coeff_divX, hdeg]
      have hlc : c.coeff (m + 1) = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
      exact hlc
    have hdiv_deg : c.divX.natDegree = m := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hdeg]
      rfl
    have hrecon : X * c.divX + C (c.coeff 0) = c := by
      rw [mul_comm]
      exact Polynomial.divX_mul_X_add c
    change (companionMatrix (m + 1) c).charmatrix.det = c
    rw [Matrix.det_succ_column_zero]
    cases m with
    | zero =>
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, Matrix.det_isEmpty, mul_one]
      rw [Matrix.charmatrix_apply_eq]
      have h0 : companionMatrix 1 c 0 0 = c.coeff 0 := by simp [companionMatrix]
      rw [h0, zmod2_poly_sub_eq_add]
      have hdiv1 : c.divX = 1 := Polynomial.eq_one_of_monic_natDegree_zero hdiv_monic hdiv_deg
      conv_rhs => rw [← hrecon, hdiv1, mul_one]
    | succ k =>
      have h0neLast : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      have hneg1 : (-1 : (ZMod 2)[X]) = 1 := zmod2_poly_neg_eq 1
      have hsum : ∑ i : Fin (k + 2),
          (-1 : (ZMod 2)[X]) ^ (i : ℕ) *
            (companionMatrix (k + 2) c).charmatrix i 0 *
            ((companionMatrix (k + 2) c).charmatrix.submatrix i.succAbove Fin.succ).det =
          (companionMatrix (k + 2) c).charmatrix 0 0 *
            ((companionMatrix (k + 2) c).charmatrix.submatrix
              (0 : Fin (k + 2)).succAbove (0 : Fin (k + 2)).succAbove).det +
          (companionMatrix (k + 2) c).charmatrix (Fin.last (k + 1)) 0 *
            ((companionMatrix (k + 2) c).charmatrix.submatrix
              (Fin.last (k + 1)).succAbove (0 : Fin (k + 2)).succAbove).det := by
        simp only [hneg1, one_pow, one_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 2)))]
        have hzero_term :
            (companionMatrix (k + 2) c).charmatrix 0 0 *
              ((companionMatrix (k + 2) c).charmatrix.submatrix (0 : Fin (k + 2)).succAbove
                Fin.succ).det =
            (companionMatrix (k + 2) c).charmatrix 0 0 *
              ((companionMatrix (k + 2) c).charmatrix.submatrix (0 : Fin (k + 2)).succAbove
                (0 : Fin (k + 2)).succAbove).det := by
          simp [Fin.succAbove_zero]
        have hrest :
            ∑ x ∈ Finset.univ.erase (0 : Fin (k + 2)),
              (companionMatrix (k + 2) c).charmatrix x 0 *
                ((companionMatrix (k + 2) c).charmatrix.submatrix x.succAbove Fin.succ).det =
            (companionMatrix (k + 2) c).charmatrix (Fin.last (k + 1)) 0 *
              ((companionMatrix (k + 2) c).charmatrix.submatrix (Fin.last (k + 1)).succAbove
                (0 : Fin (k + 2)).succAbove).det := by
          rw [Finset.sum_eq_single (Fin.last (k + 1))]
          · simp [Fin.succAbove_zero]
          · intro i hi hne
            have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
            rw [Matrix.charmatrix_apply_ne (h := hi0)]
            have hlt : i.val + 1 < k + 2 := by
              have := i.isLt
              have hval : i.val ≠ k + 1 := fun h => hne (Fin.ext h)
              omega
            simp [companionMatrix, hlt]
          · intro h
            exact absurd (Finset.mem_erase.mpr ⟨h0neLast.symm, Finset.mem_univ _⟩) h
        rw [hzero_term, hrest]
      rw [hsum]
      have h00 : (companionMatrix (k + 2) c).charmatrix 0 0 = X := by
        rw [Matrix.charmatrix_apply_eq]
        have : companionMatrix (k + 2) c 0 0 = 0 := by simp [companionMatrix]
        simp [this]
      have hlast0 : (companionMatrix (k + 2) c).charmatrix (Fin.last (k + 1)) 0 = C (c.coeff 0) := by
        rw [Matrix.charmatrix_apply_ne (h := h0neLast.symm)]
        have : companionMatrix (k + 2) c (Fin.last (k + 1)) 0 = c.coeff 0 := by
          simp [companionMatrix]
        rw [this, zmod2_poly_neg_eq]
      rw [h00, hlast0, companionMatrix_submatrix_zero_zero (k + 1) c,
        companionMatrix_submatrix_last_zero_det (k + 1) c, mul_one]
      have hrec : ((companionMatrix (k + 1) c.divX).charmatrix).det = c.divX :=
        ih c.divX hdiv_monic hdiv_deg
      rw [hrec, hrecon]

/-- Determinant of `companionMatrix n c` over `ZMod 2`: equals `c.coeff 0` for monic degree-`n` `c`. -/
theorem companionMatrix_det {n : ℕ} {c : (ZMod 2)[X]} (hmonic : c.Monic) (hdeg : c.natDegree = n) :
    (companionMatrix n c).det = c.coeff 0 := by
  have h := Matrix.det_eq_sign_charpoly_coeff (companionMatrix n c)
  rw [companionMatrix_charpoly n c hmonic hdeg] at h
  have hneg1 : (-1 : ZMod 2) = 1 := zmod2_neg_eq 1
  simpa [hneg1] using h

/-- `companionMatrix n c` is non-singular (`IsUnit det`) iff `c.coeff 0 = 1`. -/
theorem companionMatrix_isUnit_det_iff {n : ℕ} {c : (ZMod 2)[X]}
    (hmonic : c.Monic) (hdeg : c.natDegree = n) :
    IsUnit (companionMatrix n c).det ↔ c.coeff 0 = 1 := by
  rw [companionMatrix_det hmonic hdeg]
  rcases zmod2_eq_zero_or_one (c.coeff 0) with h | h <;> simp [h]

/-! ### Example 1 and Column-Vector Refutation -/

/-- Characteristic polynomial `c_a(X) = X^4 + X^2 + X + 1` of Example 1 (Section 3). -/
noncomputable def example1CA : (ZMod 2)[X] := X ^ 4 + X ^ 2 + X + 1

/-- Characteristic polynomial `c_b(X) = X^4 + X^3 + X + 1` of Example 1 (Section 3). -/
noncomputable def example1CB : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X + 1

/-- Transition matrix `M_a` of Example 1 (Figure 2). -/
noncomputable def example1MA : Matrix (Fin 4) (Fin 4) (ZMod 2) := companionMatrix 4 example1CA

/-- Transition matrix `M_b` of Example 1 (Figure 3). -/
noncomputable def example1MB : Matrix (Fin 4) (Fin 4) (ZMod 2) := companionMatrix 4 example1CB

/-- Verification of all six rows of Table 1 in Example 1 (Marais–van Zijl 2017, Section 3). -/
theorem example1_table1_verified :
    (vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example1MA) = {1}) ∧
    (vecState (stateVec ({3} : Finset (Fin 4)) ᵥ* example1MA) = {0, 1, 2}) ∧
    (vecState (stateVec ({0, 2, 3} : Finset (Fin 4)) ᵥ* example1MA) = {0, 2, 3}) ∧
    (vecState (stateVec ({1} : Finset (Fin 4)) ᵥ* example1MB) = {2}) ∧
    (vecState (stateVec ({0, 1, 3} : Finset (Fin 4)) ᵥ* example1MB) = {0, 2, 3}) ∧
    (vecState (stateVec ({1, 2, 3} : Finset (Fin 4)) ᵥ* example1MB) = {0, 1, 2}) := by
  have h1 : example1MA = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example1MA, companionMatrix, example1CA, coeff_X_pow, coeff_X, coeff_one]
  have h2 : example1MB = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example1MB, companionMatrix, example1CB, coeff_X_pow, coeff_X, coeff_one]
  rw [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Column-Vector Refutation for Lemma 1:** on Example 1 (`M_a` for `c_a = X^4 + X^2 + X + 1`)
and state `s = {q_0}` (`f(s) = 1`), the row-vector product `s · M_a` yields `{q_1}` (`X`), whereas
the column-vector product `M_a · s` printed in Lemma 1 yields `{q_3}` (`X^3 ≠ X`). -/
theorem mvz17_e3_column_vector_refutation :
    vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example1MA) = {1} ∧
    vecState (example1MA *ᵥ stateVec ({0} : Finset (Fin 4))) = {3} ∧
    vecState (example1MA *ᵥ stateVec ({0} : Finset (Fin 4))) ≠
      vecState (stateVec ({0} : Finset (Fin 4)) ᵥ* example1MA) := by
  have h1 : example1MA = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example1MA, companionMatrix, example1CA, coeff_X_pow, coeff_X, coeff_one]
  rw [h1]
  decide

/-! ## Section 5: Odd-Weight Invariant, Repaired Lemma 2, and Theorem 1 -/

/-- `(X + 1) ∣ c` in `(ZMod 2)[X]` iff `c.eval 1 = 0`. -/
theorem X_add_one_dvd_iff_eval_one (c : (ZMod 2)[X]) :
    (X + 1 : (ZMod 2)[X]) ∣ c ↔ c.eval 1 = 0 := by
  have hsub : (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
    rw [map_one, zmod2_poly_sub_eq_add]
  rw [hsub, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

/-- **Odd-Weight Invariance under `(X + 1) ∣ c`:** if `c` is monic of degree `n ≥ 1` and
`(X + 1) ∣ c`, then multiplying any row vector by `companionMatrix n c` preserves `eval 1`
(hence preserves Hamming-weight parity). -/
theorem eval_one_vecMul_companion_of_dvd {n : ℕ} (hn : 1 ≤ n) {c : (ZMod 2)[X]}
    (hmonic : c.Monic) (hdeg : c.natDegree = n) (hdvd : (X + 1 : (ZMod 2)[X]) ∣ c)
    (v : Fin n → ZMod 2) :
    (vecToPoly (v ᵥ* companionMatrix n c)).eval 1 = (vecToPoly v).eval 1 := by
  rw [mvz17_lemma1_companion_poly_map hn hmonic hdeg]
  have hdiv := Polynomial.modByMonic_add_div (X * vecToPoly v) c
  have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hdiv
  simp only [eval_add, eval_mul, eval_X, one_mul] at hev
  rw [(X_add_one_dvd_iff_eval_one c).mp hdvd, zero_mul, add_zero] at hev
  exact hev

/-- Subset-level odd-weight preservation under `companionMatrix n c` when `(X + 1) ∣ c`. -/
theorem odd_card_vecState_vecMul_companion {n : ℕ} (hn : 1 ≤ n) {c : (ZMod 2)[X]}
    (hmonic : c.Monic) (hdeg : c.natDegree = n) (hdvd : (X + 1 : (ZMod 2)[X]) ∣ c)
    {S : Finset (Fin n)} (hodd : Odd S.card) :
    Odd (vecState (stateVec S ᵥ* companionMatrix n c)).card := by
  rw [← eval_one_vecToPoly_stateVec_iff_odd, stateVec_vecState,
    eval_one_vecMul_companion_of_dvd hn hmonic hdeg hdvd,
    eval_one_vecToPoly_stateVec_iff_odd]
  exact hodd

/-- Reachable subset set `Q_D` of an `XNFA` as a `Finset (Finset (Fin n))` (defined via the
finite image of words of length `< 2^n`, or directly as the subtype of reachable subsets). -/
def ReachableState {n : ℕ} {α : Type} (N : XNFA n α) (S : Finset (Fin n)) : Prop :=
  ∃ w : List α, N.toXDFA.eval w = S

/-- **Repaired Lemma 2 (Marais–van Zijl 2017, Section 4):** for a unary `XNFA` with canonical
companion transition matrix `M` of monic degree-`n` polynomial `c` (`n ≥ 1`), `(X + 1) ∣ c`,
non-singular `M` (`c.coeff 0 = 1`), and `Q_0 = {q_0}`:
1. *(Repaired with `c ≠ X^n + 1`)* Strictly more than `n` states are reachable (`n < |Q_D|`).
2. Every reachable state `d ∈ Q_D` has odd cardinality.
3. Every singleton `{q_i}` (`i : Fin n`) is reachable (`a^i` reaches `{q_i}`). -/
theorem mvz17_lemma2_repaired {n : ℕ} (hn : 1 ≤ n) {c : (ZMod 2)[X]}
    (hmonic : c.Monic) (hdeg : c.natDegree = n)
    (hdvd : (X + 1 : (ZMod 2)[X]) ∣ c) (hnonsing : IsUnit (companionMatrix n c).det) :
    let N := XNFA.ofMatrices (fun (_ : Unit) => companionMatrix n c)
      ({⟨0, by omega⟩} : Finset (Fin n)) ∅
    (∀ d, ReachableState N d → Odd d.card) ∧
    (∀ i : Fin n, ReachableState N {i}) ∧
    (c ≠ X ^ n + 1 →
      ∃ T : Finset (Finset (Fin n)), (∀ d ∈ T, ReachableState N d) ∧ n < T.card) := by
  intro N
  have hM : ∀ u : Unit, N.transMatrix u = companionMatrix n c :=
    fun u => XNFA.transMatrix_ofMatrices _ _ _ u
  have heval_pow : ∀ k : ℕ,
      vecToPoly (stateVec (N.toXDFA.eval (List.replicate k ()))) = X ^ k %ₘ c := by
    intro k
    rw [N.stateVec_eval, XNFA.wordMatrix_replicate, hM ()]
    exact mvz17_lemma1_start_q0_pow hn hmonic hdeg k
  have hpart2 : ∀ d, ReachableState N d → Odd d.card := by
    rintro d ⟨w, rfl⟩
    have hlen : w = List.replicate w.length () := List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
    rw [hlen]
    rw [← eval_one_vecToPoly_stateVec_iff_odd, heval_pow]
    have hdiv := Polynomial.modByMonic_add_div (X ^ w.length : (ZMod 2)[X]) c
    have hev := congrArg (Polynomial.eval (1 : ZMod 2)) hdiv
    simp only [eval_add, eval_mul, eval_pow, eval_X, one_pow] at hev
    rw [(X_add_one_dvd_iff_eval_one c).mp hdvd, zero_mul, add_zero] at hev
    exact hev
  have hpart3 : ∀ i : Fin n, ReachableState N {i} := by
    intro i
    refine ⟨List.replicate i.val (), ?_⟩
    apply stateVecEquiv n |>.injective
    apply vecToPoly_injective
    change vecToPoly (stateVec (N.toXDFA.eval (List.replicate i.val ()))) =
      vecToPoly (stateVec {i})
    rw [heval_pow, vecToPoly_stateVec_singleton, Polynomial.modByMonic_eq_self_iff hmonic,
      Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr i.isLt
  refine ⟨hpart2, hpart3, fun hne => ?_⟩
  let d_n := N.toXDFA.eval (List.replicate n ())
  have hdn_reach : ReachableState N d_n := ⟨List.replicate n (), rfl⟩
  have hdn_poly : vecToPoly (stateVec d_n) = c + X ^ n := by
    rw [heval_pow]
    have hdeg_lt : (c + X ^ n).degree < (n : WithBot ℕ) := by
      refine degree_lt_of_coeff_zero fun k hk => ?_
      rw [coeff_add, coeff_X_pow]
      by_cases hkn : k = n
      · rw [hkn]
        have hlc : c.coeff n = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
        rw [hlc]
        simp [zmod2_add_self]
      · have hc0 : c.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc0, hkn]
    have hdecomp : (X ^ n : (ZMod 2)[X]) = c * 1 + (c + X ^ n) := by
      rw [mul_one, ← add_assoc, zmod2_poly_add_self, zero_add]
    have huniq := Polynomial.div_modByMonic_unique (f := (X ^ n : (ZMod 2)[X]))
      (1 : (ZMod 2)[X]) (c + X ^ n) hmonic
      ⟨by rw [add_comm]; exact hdecomp.symm,
        by rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]; exact hdeg_lt⟩
    exact huniq.2
  have hdn_not_sing : ∀ i : Fin n, d_n ≠ {i} := by
    intro i hi
    have hp : c + X ^ n = X ^ i.val := by
      rw [← hdn_poly, hi, vecToPoly_stateVec_singleton]
    have hc_eq : c = X ^ n + X ^ i.val := by
      have := congrArg (· + X ^ n) hp
      simp only [add_assoc, zmod2_poly_add_self, add_zero] at this
      rw [add_comm] at this
      exact this
    by_cases hi0 : i.val = 0
    · rw [hi0, pow_zero] at hc_eq
      exact hne hc_eq
    · have hc0 : c.coeff 0 = 1 :=
        (companionMatrix_isUnit_det_iff hmonic hdeg).mp hnonsing
      have h0n : (0 : ℕ) ≠ n := by omega
      have h0i : (0 : ℕ) ≠ i.val := Ne.symm hi0
      rw [hc_eq, coeff_add, coeff_X_pow, coeff_X_pow] at hc0
      simp only [h0n, h0i, ↓reduceIte, add_zero] at hc0
      exact absurd hc0 (by decide)
  let sings : Finset (Finset (Fin n)) := Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))
  have hdn_not_mem : d_n ∉ sings := by
    simp only [sings, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h
    exact hdn_not_sing i h.symm
  refine ⟨insert d_n sings, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hs
    · exact hdn_reach
    · rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      exact hpart3 i
  · rw [Finset.card_insert_of_notMem hdn_not_mem, Finset.card_image_of_injective _ (fun _ _ h =>
      Finset.singleton_injective h), Finset.card_univ, Fintype.card_fin]
    omega

/-- **Refutation of Unguarded Lemma 2(1) on `c(X) = X^n + 1`:** for every `n ≥ 2`, the polynomial
`c(X) = X^n + 1` is monic of degree `n`, divisible by `X + 1`, and has non-singular companion
matrix (`det = 1`), yet its unary `XNFA` from `{q_0}` reaches ONLY the `n` singleton states
`{q_0}, ..., {q_{n-1}}`, so `|Q_D| = n` (refuting unguarded `|Q_D| > n`). -/
theorem mvz17_e2_xn_plus_one_refutation {n : ℕ} (hn : 2 ≤ n) :
    let c : (ZMod 2)[X] := X ^ n + 1
    c.Monic ∧ c.natDegree = n ∧ (X + 1 : (ZMod 2)[X]) ∣ c ∧
    IsUnit (companionMatrix n c).det ∧
    let N := XNFA.ofMatrices (fun (_ : Unit) => companionMatrix n c)
      ({⟨0, by omega⟩} : Finset (Fin n)) ∅
    let Q_D : Finset (Finset (Fin n)) := Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))
    (∀ d, ReachableState N d ↔ d ∈ Q_D) ∧ Q_D.card = n := by
  intro c
  have hmonic : c.Monic := by
    simpa [c] using Polynomial.monic_X_pow_add_C (1 : ZMod 2) (by omega : n ≠ 0)
  have hdeg : c.natDegree = n := by
    have hlt : (1 : (ZMod 2)[X]).natDegree < (X ^ n : (ZMod 2)[X]).natDegree := by
      simp [Polynomial.natDegree_X_pow]; omega
    rw [show c = X ^ n + 1 from rfl, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hdvd : (X + 1 : (ZMod 2)[X]) ∣ c := by
    rw [X_add_one_dvd_iff_eval_one]
    simp [c, zmod2_add_self]
  have hdet : IsUnit (companionMatrix n c).det := by
    rw [companionMatrix_isUnit_det_iff hmonic hdeg]
    simp [c, coeff_X_pow, show (0 : ℕ) ≠ n by omega]
  refine ⟨hmonic, hdeg, hdvd, hdet, ?_, ?_⟩
  · intro d
    have hM : ∀ u : Unit,
        (XNFA.ofMatrices (fun (_ : Unit) => companionMatrix n c)
          ({⟨0, by omega⟩} : Finset (Fin n)) ∅).transMatrix u = companionMatrix n c :=
      fun u => XNFA.transMatrix_ofMatrices _ _ _ u
    have hpow_mod : ∀ k : ℕ, (X ^ k : (ZMod 2)[X]) %ₘ c = X ^ (k % n) := by
      intro k
      have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
      have hrem_lt : k % n < n := Nat.mod_lt k (by omega)
      have h1deg : (1 : (ZMod 2)[X]).degree < c.degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]
        exact Nat.cast_pos.mpr (by omega)
      have hXn : (X ^ n : (ZMod 2)[X]) %ₘ c = 1 := by
        have hdecomp : (X ^ n : (ZMod 2)[X]) = c * 1 + 1 := by
          simp [c, add_assoc, zmod2_poly_add_self]
        exact (Polynomial.div_modByMonic_unique (1 : (ZMod 2)[X]) 1 hmonic
          ⟨by rw [add_comm]; exact hdecomp.symm, h1deg⟩).2
      have hq : (X ^ (n * (k / n)) : (ZMod 2)[X]) %ₘ c = 1 := by
        rw [pow_mul]
        induction (k / n) with
        | zero =>
          rw [pow_zero]
          exact (Polynomial.modByMonic_eq_self_iff hmonic).mpr h1deg
        | succ m ih =>
          rw [pow_succ, ← mul_modByMonic_right _ _ hmonic, hXn, mul_one, ih]
      conv_lhs => rw [hdiv, pow_add, mul_comm]
      rw [← mul_modByMonic_right _ _ hmonic, hq, mul_one]
      exact (Polynomial.modByMonic_eq_self_iff hmonic).mpr (by
        rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg, Polynomial.degree_X_pow]
        exact Nat.cast_lt.mpr hrem_lt)
    constructor
    · rintro ⟨w, rfl⟩
      have hlen : w = List.replicate w.length () := List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
      rw [hlen]
      refine Finset.mem_image.mpr ⟨⟨w.length % n, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      apply (stateVecEquiv n).injective
      apply vecToPoly_injective
      change vecToPoly (stateVec _) = vecToPoly (stateVec _)
      rw [XNFA.stateVec_eval, XNFA.wordMatrix_replicate, hM ()]
      have hstart : (XNFA.ofMatrices (fun (_ : Unit) => companionMatrix n c)
          ({⟨0, by omega⟩} : Finset (Fin n)) ∅).start = ({⟨0, by omega⟩} : Finset (Fin n)) := rfl
      rw [hstart, mvz17_lemma1_start_q0_pow (by omega) hmonic hdeg, hpow_mod,
        vecToPoly_stateVec_singleton]
    · intro hd
      rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
      exact (mvz17_lemma2_repaired (by omega) hmonic hdeg hdvd hdet).2.1 i
  · rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]

/-- Construct an `SVXNFA` from an arbitrary alphabet family of companion matrices whose
characteristic polynomials are divisible by `X + 1`, with `Q_0 = {q_0}` and any partition
`F^a ⊔ F^r = Q` (Theorem 1 of Marais–van Zijl 2017). -/
def companionPartitionSVXNFA {n : ℕ} {α : Type} (hn : 1 ≤ n)
    (c : α → (ZMod 2)[X]) (hmonic : ∀ a, (c a).Monic) (hdeg : ∀ a, (c a).natDegree = n)
    (hdvd : ∀ a, (X + 1 : (ZMod 2)[X]) ∣ c a)
    (acceptF rejectF : Finset (Fin n))
    (hunion : acceptF ∪ rejectF = Finset.univ) (hdisj : Disjoint acceptF rejectF) :
    SVXNFA n α :=
  SVXNFA.ofMatrices (fun a => companionMatrix n (c a)) ({⟨0, by omega⟩} : Finset (Fin n))
    acceptF rejectF <| by
      intro w
      have hodd_vec : ∀ u : List α,
          (vecToPoly (stateVec ({⟨0, by omega⟩} : Finset (Fin n)) ᵥ*
            XNFA.wordMatrix (fun a => companionMatrix n (c a)) u)).eval 1 = 1 := by
        intro u
        induction u using List.reverseRecOn with
        | nil =>
          simp [vecToPoly_stateVec_singleton]
        | append_singleton u a ih =>
          rw [XNFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
          have h1 : XNFA.wordMatrix (fun a => companionMatrix n (c a)) [a] =
              companionMatrix n (c a) := by simp
          rw [h1, eval_one_vecMul_companion_of_dvd hn (hmonic a) (hdeg a) (hdvd a), ih]
      let v := stateVec ({⟨0, by omega⟩} : Finset (Fin n)) ᵥ*
        XNFA.wordMatrix (fun a => companionMatrix n (c a)) w
      have hsum : dotProduct v (stateVec acceptF) + dotProduct v (stateVec rejectF) = 1 := by
        rw [← dotProduct_add]
        have hpart : stateVec acceptF + stateVec rejectF = (fun _ : Fin n => (1 : ZMod 2)) := by
          ext i
          have hmem : i ∈ acceptF ∨ i ∈ rejectF := by
            have : i ∈ acceptF ∪ rejectF := by rw [hunion]; exact Finset.mem_univ i
            exact Finset.mem_union.mp this
          rcases hmem with ha | hr
          · have hnr : i ∉ rejectF := Finset.disjoint_left.mp hdisj ha
            simp [stateVec, ha, hnr]
          · have hna : i ∉ acceptF := Finset.disjoint_right.mp hdisj hr
            simp [stateVec, hna, hr]
        rw [hpart]
        simp only [dotProduct, mul_one]
        rw [← eval_one_vecToPoly]
        exact hodd_vec w
      intro heq
      rw [heq, zmod2_add_self] at hsum
      exact absurd hsum (by decide)

/-- Equivalent `RS59DFA` on the `2^(n-1)`-element state space of odd-weight subsets for any
Theorem-1 companion-matrix automaton. -/
def companionOddWeightDFA {n : ℕ} {α : Type} (hn : 1 ≤ n)
    (c : α → (ZMod 2)[X]) (hmonic : ∀ a, (c a).Monic) (hdeg : ∀ a, (c a).natDegree = n)
    (hdvd : ∀ a, (X + 1 : (ZMod 2)[X]) ∣ c a)
    (acceptF : Finset (Fin n)) :
    RS59DFA { S : Finset (Fin n) // Odd S.card } α where
  start := ⟨{⟨0, by omega⟩}, by simp⟩
  step := fun ⟨S, hS⟩ a =>
    ⟨vecState (stateVec S ᵥ* companionMatrix n (c a)),
      odd_card_vecState_vecMul_companion hn (hmonic a) (hdeg a) (hdvd a) hS⟩
  accept := fun S => decide (Odd (S.1 ∩ acceptF).card)

/-- `companionOddWeightDFA` tracks `v({q_0}) · M_w` verbatim on every word `w`. -/
theorem companionOddWeightDFA_eval_stateVec {n : ℕ} {α : Type} (hn : 1 ≤ n)
    (c : α → (ZMod 2)[X]) (hmonic : ∀ a, (c a).Monic) (hdeg : ∀ a, (c a).natDegree = n)
    (hdvd : ∀ a, (X + 1 : (ZMod 2)[X]) ∣ c a) (acceptF : Finset (Fin n)) (w : List α) :
    stateVec ((companionOddWeightDFA hn c hmonic hdeg hdvd acceptF).eval w).1 =
      stateVec ({⟨0, by omega⟩} : Finset (Fin n)) ᵥ*
        XNFA.wordMatrix (fun a => companionMatrix n (c a)) w := by
  induction w using List.reverseRecOn with
  | nil => simp [companionOddWeightDFA, RS59DFA.eval]
  | append_singleton w a ih =>
    rw [RS59DFA.eval_append, XNFA.wordMatrix_append, ← Matrix.vecMul_vecMul]
    have h1 : XNFA.wordMatrix (fun a => companionMatrix n (c a)) [a] =
        companionMatrix n (c a) := by simp
    rw [h1]
    change stateVec (vecState (stateVec ((companionOddWeightDFA hn c hmonic hdeg hdvd acceptF).eval w).1 ᵥ*
      companionMatrix n (c a))) = _
    rw [stateVec_vecState, ih]

/-- **Theorem 1 (Marais–van Zijl 2017, Section 4):** if every symbol `σ ∈ α` has companion
transition matrix `M_σ` for a monic degree-`n` polynomial `c_σ` (`n ≥ 1`) divisible by `X + 1`,
and `Q_0 = {q_0}`, then:
1. Every reachable `XDFA` state has odd cardinality.
2. There is an equivalent `RS59DFA` on odd-weight subsets with exact state count `2 ^ (n - 1)`,
   so the reachable `XDFA` has at most `2 ^ (n - 1)` states.
3. Every partition `F^a ∪ F^r = Q`, `Disjoint F^a F^r` is a valid SV-assignment giving an
   `SVXNFA` accepting the exact same language as the `2^(n-1)`-state `RS59DFA`. -/
theorem mvz17_theorem1_odd_weight_bound {n : ℕ} {α : Type} (hn : 1 ≤ n)
    (c : α → (ZMod 2)[X]) (hmonic : ∀ a, (c a).Monic) (hdeg : ∀ a, (c a).natDegree = n)
    (hdvd : ∀ a, (X + 1 : (ZMod 2)[X]) ∣ c a)
    (acceptF rejectF : Finset (Fin n))
    (hunion : acceptF ∪ rejectF = Finset.univ) (hdisj : Disjoint acceptF rejectF) :
    let N := companionPartitionSVXNFA hn c hmonic hdeg hdvd acceptF rejectF hunion hdisj
    let D := companionOddWeightDFA hn c hmonic hdeg hdvd acceptF
    (∀ w, Odd (N.evalSubset w).card) ∧
    (∀ w, D.accepts w ↔ N.accepts w) ∧
    Fintype.card { S : Finset (Fin n) // Odd S.card } = 2 ^ (n - 1) := by
  intro N D
  have hvec : ∀ w, stateVec (N.evalSubset w) = stateVec (D.eval w).1 := by
    intro w
    rw [N.stateVec_evalSubset, companionOddWeightDFA_eval_stateVec]
    have hM : N.transMatrix = fun a => companionMatrix n (c a) := by
      funext a
      exact SVXNFA.transMatrix_ofMatrices _ _ _ _ _ a
    have hstart : N.start = ({⟨0, by omega⟩} : Finset (Fin n)) := rfl
    rw [SVXNFA.wordMatrix, hM, hstart]
  refine ⟨fun w => ?_, fun w => ?_, card_odd_finset_eq hn⟩
  · have hsub : N.evalSubset w = (D.eval w).1 := (stateVecEquiv n).injective (hvec w)
    rw [hsub]
    exact (D.eval w).2
  · have hsub : N.evalSubset w = (D.eval w).1 := (stateVecEquiv n).injective (hvec w)
    unfold RS59DFA.accepts SVXNFA.accepts XNFA.accepts
    simp only [D, companionOddWeightDFA, XNFA.toXDFA]
    change decide (Odd ((D.eval w).1 ∩ acceptF).card) = true ↔
      decide (Odd (N.evalSubset w ∩ acceptF).card) = true
    rw [hsub]

end PNP.MVZ17SVXNFACore
