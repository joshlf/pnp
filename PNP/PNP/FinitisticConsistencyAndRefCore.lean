/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OptimalProofSystems

/-!
# Finitistic Consistency Tautologies `Con_P(n)` and Reflection Principles `Ref_P(n, m)`

This module sets up a length-indexed framework for propositional proof systems in which the
finitistic consistency statements `Con_P(n)` and the propositional reflection principles
`Ref_P(n, m)` of a proof system `P` can be stated, compared, and transported along the
simulation preorder. It follows the treatment of Krajíček and Pudlák (*J. Symbolic Logic* 54(3),
1989) and Pudlák (*Logic Colloquium '84*, 1986).

## Main definitions

* `PropLanguage`: a type of formulas with a size measure and a truth predicate `Taut`.
* `ProofRel L`: a length-indexed proof relation `Proves φ n` ("`φ` has a proof of length `≤ n`"),
  monotone in `n`, with soundness `IsSound` and completeness `IsComplete` as separate predicates.
* `ProofRel.Simulates Q P`: `Q` simulates `P` with polynomial proof-length blow-up (the
  proof-size form of simulation used for Krajíček–Pudlák optimality).
* `RefData P`: reflection formulas `ref n m` whose truth says "every formula of size `≤ m` with a
  `P`-proof of length `≤ n` is true", with polynomial upper and linear lower size bounds.
* `ConData P`: consistency formulas `con n` whose truth says "there is no `P`-proof of the fixed
  false formula `falsum` of length `≤ n`".
* `Instantiates Q R`: the Krajíček–Pudlák instantiation property, saying that a `Q`-proof of
  `Ref_P(n, m)` together with a `P`-proof of `φ` yields a `Q`-proof of `φ` with polynomial
  overhead. This is the property proved for Extended Frege in `PNP.EFReflectionPrinciple`.

## Main results

1. **Semantics (`ref_all_taut_iff_sound`, `con_all_taut_iff_consistent`, `ref_taut_antitone`,
   `ref_taut_implies_con_taut`):** all reflection formulas are true exactly when `P` is sound,
   all consistency formulas are true exactly when `P` never proves `falsum`, the truth of
   `Ref_P(n, m)` is antitone in `(n, m)`, and `Ref_P(n, m)` semantically implies `Con_P(n)`.
2. **Simulation preorder (`simulates_refl`, `simulates_trans`):** `Simulates` is a preorder.
3. **Monotonicity and transfer (`PolyProvesRef.of_simulates`, `PolyProvesCon.of_simulates`,
   `PolyProvesRef.toCon`):** polynomial provability of `Ref_P` and of `Con_P` moves up the
   simulation preorder, and polynomial `Ref_P` proofs give polynomial `Con_P` proofs whenever the
   prover can specialize reflection to `falsum`.
4. **Krajíček–Pudlák reflection lemma (`simulates_of_polyProvesRef`):** if `Q` has
   polynomial-size proofs of `Ref_P` and the instantiation property, then `Q` simulates `P`.
5. **Stratification (`simulates_iff_polyProvesRef`, `optimalIn_iff_polyProvesRef_all`,
   `reflLe_trans`):** for a prover with instantiation that reflects its own simulations,
   simulation of `P` is equivalent to polynomial provability of `Ref_P`, optimality is
   equivalent to proving every admissible reflection principle, and the "proves the reflection
   principle of" relation is transitive.
6. **Bridge to Cook–Reckhow verifiers (`simulates_ofVerifier_iff`,
   `polyBounded_ofVerifier_iff`, `isOptimalProofSystem_iff_optimalIn`):** every
   `PNP.OptimalProofSystems.CookReckhowVerifier` induces a sound and complete `ProofRel` whose
   simulation, polynomial boundedness, and optimality agree with `optimalSimulates`,
   `PolyBoundedProofs`, and `IsOptimalProofSystem`.
7. **Consistency check (`semLang`, `semRef`, `truthRel`):** a semantic model in which reflection
   formulas exist for every proof relation and a truth-based prover proves all of them, showing
   that the hypotheses used above are jointly satisfiable.

## Scope

The framework is abstract: `RefData` and `ConData` record the *semantic meaning* and size of the
reflection and consistency formulas rather than constructing them as propositional encodings of
a verifier's computation, and `Instantiates` is a hypothesis about the prover. Proof-theoretic
results that need more (for example, that a prover reflects its own simulations) take that as an
explicit hypothesis. Simulation here bounds proof length only; it does not require a
polynomial-time translation of proofs.
-/

namespace PNP.FinitisticConsistencyAndRefCore

open PNP.OptimalProofSystems

/-! ## Section 1: Arithmetic helpers for polynomial bounds -/

/-- Every positive base gives a positive power. -/
theorem one_le_pow_of_one_le {X : Nat} (hX : 1 ≤ X) (k : Nat) : 1 ≤ X ^ k := by
  have h := Nat.pow_le_pow_left hX k
  rwa [Nat.one_pow] at h

/-- A summand bounded by `X` and a term `c * X ^ k` together fit under `(c + 1) * X ^ (k + 1)`. -/
theorem add_mul_pow_le {X a c k : Nat} (hX : 1 ≤ X) (ha : a ≤ X) :
    a + c * X ^ k ≤ (c + 1) * X ^ (k + 1) := by
  have h1 : X ≤ X ^ (k + 1) := by
    calc X = X ^ 1 := (Nat.pow_one X).symm
      _ ≤ X ^ (k + 1) := Nat.pow_le_pow_right hX (Nat.succ_pos k)
  have h2 : X ^ k ≤ X ^ (k + 1) := Nat.pow_le_pow_right hX (Nat.le_succ k)
  have h3 : c * X ^ k ≤ c * X ^ (k + 1) := Nat.mul_le_mul_left c h2
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Composing a polynomial `c₂ * y ^ k₂` with a bound `y ≤ (c₁ + 1) * X ^ k₁` stays polynomial
in `X`. -/
theorem poly_comp_le {X y c₁ k₁ c₂ k₂ : Nat} (hy : y ≤ (c₁ + 1) * X ^ k₁) :
    c₂ * y ^ k₂ ≤ (c₂ * (c₁ + 1) ^ k₂) * X ^ (k₁ * k₂) := by
  have hpow : y ^ k₂ ≤ ((c₁ + 1) * X ^ k₁) ^ k₂ := Nat.pow_le_pow_left hy k₂
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc c₂ * y ^ k₂ ≤ c₂ * ((c₁ + 1) ^ k₂ * X ^ (k₁ * k₂)) := Nat.mul_le_mul_left c₂ hpow
    _ = (c₂ * (c₁ + 1) ^ k₂) * X ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm

/-- Two polynomial terms in a common base `X ≥ 1` are dominated by one polynomial term. -/
theorem two_pow_terms_le {X c₁ k₁ c₂ k₂ : Nat} (hX : 1 ≤ X) :
    c₁ * X ^ k₁ + c₂ * X ^ k₂ ≤ (c₁ + c₂) * X ^ (k₁ + k₂) := by
  have h1 : X ^ k₁ ≤ X ^ (k₁ + k₂) := Nat.pow_le_pow_right hX (Nat.le_add_right k₁ k₂)
  have h2 : X ^ k₂ ≤ X ^ (k₁ + k₂) := Nat.pow_le_pow_right hX (Nat.le_add_left k₂ k₁)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)

/-- Raising both the coefficient and the base of a polynomial term is monotone. -/
theorem pow_term_mono {c c' X X' k : Nat} (hc : c ≤ c') (hX : X ≤ X') :
    c * X ^ k ≤ c' * X' ^ k :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_left hX k)

/-! ## Section 2: Languages, proof relations, soundness, and simulation -/

/-- A propositional language: formulas, a size measure, and a truth (tautology) predicate. -/
structure PropLanguage where
  -- The type of formulas.
  F : Type
  -- The size of a formula (for example, its number of symbols).
  size : F → Nat
  -- The tautologies of the language.
  Taut : F → Prop

/-- A length-indexed proof relation: `Proves φ n` means that `φ` has a proof of length at most
`n`. Larger length budgets allow at least the same formulas. -/
structure ProofRel (L : PropLanguage) where
  -- `Proves φ n`: the formula `φ` has a proof of length at most `n`.
  Proves : L.F → Nat → Prop
  -- Monotonicity of the length budget.
  mono : ∀ {φ : L.F} {n n' : Nat}, n ≤ n' → Proves φ n → Proves φ n'

namespace ProofRel

variable {L : PropLanguage}

/-- Soundness: every provable formula is a tautology. -/
def IsSound (P : ProofRel L) : Prop :=
  ∀ (φ : L.F) (n : Nat), P.Proves φ n → L.Taut φ

/-- Completeness: every tautology has a proof of some length. -/
def IsComplete (P : ProofRel L) : Prop :=
  ∀ φ : L.F, L.Taut φ → ∃ n : Nat, P.Proves φ n

/-- `Q` simulates `P`: every `P`-proof of length `n` of `φ` can be replaced by a `Q`-proof of
length at most `c * (size φ + n + 1) ^ k`. -/
def Simulates (Q P : ProofRel L) : Prop :=
  ∃ c k : Nat, ∀ (φ : L.F) (n : Nat), P.Proves φ n → Q.Proves φ (c * (L.size φ + n + 1) ^ k)

/-- Polynomially bounded proof relation: every tautology has a proof of length polynomial in its
size. -/
def PolyBounded (P : ProofRel L) : Prop :=
  ∃ c k : Nat, ∀ φ : L.F, L.Taut φ → P.Proves φ (c * (L.size φ + 1) ^ k)

/-- `P` is optimal within the admissible class `Adm`: it simulates every admissible relation. -/
def OptimalIn (Adm : ProofRel L → Prop) (P : ProofRel L) : Prop :=
  ∀ Q : ProofRel L, Adm Q → Simulates P Q

/-- Simulation is reflexive. -/
theorem simulates_refl (P : ProofRel L) : Simulates P P := by
  refine ⟨1, 1, fun φ n h => P.mono ?_ h⟩
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- Simulation is transitive. -/
theorem simulates_trans {P Q R : ProofRel L} (hRQ : Simulates R Q) (hQP : Simulates Q P) :
    Simulates R P := by
  obtain ⟨c₂, k₂, h₂⟩ := hRQ
  obtain ⟨c₁, k₁, h₁⟩ := hQP
  refine ⟨c₂ * (c₁ + 1) ^ k₂, (k₁ + 1) * k₂, fun φ n h => ?_⟩
  have hX : 1 ≤ L.size φ + n + 1 := Nat.succ_pos _
  have hy : L.size φ + c₁ * (L.size φ + n + 1) ^ k₁ + 1 ≤
      (c₁ + 1) * (L.size φ + n + 1) ^ (k₁ + 1) := by
    have := add_mul_pow_le (a := L.size φ + 1) (c := c₁) (k := k₁) hX (by omega)
    omega
  exact R.mono (poly_comp_le hy) (h₂ φ _ (h₁ φ n h))

/-- Simulation transfers polynomial boundedness downward along the preorder: if `Q` simulates
`P` and `P` is polynomially bounded, so is `Q`. -/
theorem polyBounded_of_simulates {P Q : ProofRel L} (hQP : Simulates Q P) (hP : PolyBounded P) :
    PolyBounded Q := by
  obtain ⟨c, k, hsim⟩ := hQP
  obtain ⟨cp, kp, hp⟩ := hP
  refine ⟨c * (cp + 1) ^ k, (kp + 1) * k, fun φ hφ => ?_⟩
  have hX : 1 ≤ L.size φ + 1 := Nat.succ_pos _
  have hy : L.size φ + cp * (L.size φ + 1) ^ kp + 1 ≤ (cp + 1) * (L.size φ + 1) ^ (kp + 1) := by
    have := add_mul_pow_le (c := cp) (k := kp) hX (Nat.le_refl (L.size φ + 1))
    omega
  exact Q.mono (poly_comp_le hy) (hsim φ _ (hp φ hφ))

/-- An optimal relation in a class containing a polynomially bounded member is itself
polynomially bounded. -/
theorem polyBounded_of_optimalIn {Adm : ProofRel L → Prop} {P : ProofRel L}
    (hP : OptimalIn Adm P) (hex : ∃ Q, Adm Q ∧ PolyBounded Q) : PolyBounded P := by
  obtain ⟨Q, hQ, hQb⟩ := hex
  exact polyBounded_of_simulates (hP Q hQ) hQb

end ProofRel

open ProofRel

/-! ## Section 3: Reflection and consistency formulas -/

/-- Reflection data for a proof relation `P`: formulas `ref n m` expressing "every formula of size
at most `m` with a `P`-proof of length at most `n` is a tautology", whose size is polynomial in
`n + m` and at least `n + m` (the formula speaks about a proof of length `n` and a formula of size
`m`). -/
structure RefData {L : PropLanguage} (P : ProofRel L) where
  -- The reflection formula `Ref_P(n, m)`.
  ref : Nat → Nat → L.F
  -- Meaning of `Ref_P(n, m)`: soundness of `P` on proofs of length `≤ n` of formulas of size `≤ m`.
  ref_taut_iff : ∀ n m : Nat,
    L.Taut (ref n m) ↔ ∀ φ : L.F, L.size φ ≤ m → P.Proves φ n → L.Taut φ
  -- Coefficient of the polynomial size bound.
  sizeC : Nat
  -- Degree of the polynomial size bound.
  sizeK : Nat
  -- Polynomial size upper bound.
  ref_size_le : ∀ n m : Nat, L.size (ref n m) ≤ sizeC * (n + m + 1) ^ sizeK
  -- Linear size lower bound.
  ref_size_ge : ∀ n m : Nat, n + m ≤ L.size (ref n m)

/-- Consistency data for a proof relation `P`: a fixed false formula `falsum` and formulas
`con n` expressing "`falsum` has no `P`-proof of length at most `n`", of polynomial size. -/
structure ConData {L : PropLanguage} (P : ProofRel L) where
  -- The fixed contradiction.
  falsum : L.F
  -- The contradiction is not a tautology.
  falsum_not_taut : ¬ L.Taut falsum
  -- The finitistic consistency formula `Con_P(n)`.
  con : Nat → L.F
  -- Meaning of `Con_P(n)`.
  con_taut_iff : ∀ n : Nat, L.Taut (con n) ↔ ¬ P.Proves falsum n
  -- Coefficient of the polynomial size bound.
  sizeC : Nat
  -- Degree of the polynomial size bound.
  sizeK : Nat
  -- Polynomial size upper bound.
  con_size_le : ∀ n : Nat, L.size (con n) ≤ sizeC * (n + 1) ^ sizeK

variable {L : PropLanguage}

/-- All reflection formulas of `P` are tautologies exactly when `P` is sound. -/
theorem ref_all_taut_iff_sound {P : ProofRel L} (R : RefData P) :
    (∀ n m : Nat, L.Taut (R.ref n m)) ↔ P.IsSound := by
  constructor
  · intro h φ n hφ
    exact (R.ref_taut_iff n (L.size φ)).mp (h n (L.size φ)) φ (Nat.le_refl _) hφ
  · intro hP n m
    exact (R.ref_taut_iff n m).mpr fun φ _ hφ => hP φ n hφ

/-- A sound relation has only true reflection formulas. -/
theorem ref_taut_of_sound {P : ProofRel L} (R : RefData P) (hP : P.IsSound) (n m : Nat) :
    L.Taut (R.ref n m) :=
  (ref_all_taut_iff_sound R).mpr hP n m

/-- An unsound relation has a false reflection formula. -/
theorem exists_ref_not_taut_of_not_sound {P : ProofRel L} (R : RefData P) (hP : ¬ P.IsSound) :
    ∃ n m : Nat, ¬ L.Taut (R.ref n m) := by
  refine Classical.byContradiction fun h => hP ((ref_all_taut_iff_sound R).mp fun n m => ?_)
  exact Classical.byContradiction fun hnm => h ⟨n, m, hnm⟩

/-- Truth of `Ref_P(n, m)` is antitone: it implies truth of `Ref_P(n', m')` for `n' ≤ n`,
`m' ≤ m`. -/
theorem ref_taut_antitone {P : ProofRel L} (R : RefData P) {n n' m m' : Nat}
    (hn : n' ≤ n) (hm : m' ≤ m) (h : L.Taut (R.ref n m)) : L.Taut (R.ref n' m') :=
  (R.ref_taut_iff n' m').mpr fun φ hφ hpf =>
    (R.ref_taut_iff n m).mp h φ (Nat.le_trans hφ hm) (P.mono hn hpf)

/-- All consistency formulas of `P` are tautologies exactly when `P` never proves `falsum`. -/
theorem con_all_taut_iff_consistent {P : ProofRel L} (C : ConData P) :
    (∀ n : Nat, L.Taut (C.con n)) ↔ ∀ n : Nat, ¬ P.Proves C.falsum n :=
  ⟨fun h n => (C.con_taut_iff n).mp (h n), fun h n => (C.con_taut_iff n).mpr (h n)⟩

/-- Truth of `Con_P(n)` is antitone in `n`. -/
theorem con_taut_antitone {P : ProofRel L} (C : ConData P) {n n' : Nat} (hn : n' ≤ n)
    (h : L.Taut (C.con n)) : L.Taut (C.con n') :=
  (C.con_taut_iff n').mpr fun hpf => (C.con_taut_iff n).mp h (P.mono hn hpf)

/-- `Ref_P(n, m)` semantically implies `Con_P(n)` once `m` covers the size of `falsum`. -/
theorem ref_taut_implies_con_taut {P : ProofRel L} (R : RefData P) (C : ConData P) {n m : Nat}
    (hm : L.size C.falsum ≤ m) (h : L.Taut (R.ref n m)) : L.Taut (C.con n) :=
  (C.con_taut_iff n).mpr fun hpf => C.falsum_not_taut ((R.ref_taut_iff n m).mp h _ hm hpf)

/-- A sound relation has only true consistency formulas. -/
theorem con_taut_of_sound {P : ProofRel L} (C : ConData P) (hP : P.IsSound) (n : Nat) :
    L.Taut (C.con n) :=
  (C.con_taut_iff n).mpr fun hpf => C.falsum_not_taut (hP _ n hpf)

/-! ## Section 4: Polynomial provability of reflection and consistency -/

/-- `Q` has proofs of `Ref_P(n, m)` of length polynomial in `n + m`. -/
def PolyProvesRef {P : ProofRel L} (Q : ProofRel L) (R : RefData P) : Prop :=
  ∃ c k : Nat, ∀ n m : Nat, Q.Proves (R.ref n m) (c * (n + m + 1) ^ k)

/-- `Q` has proofs of `Con_P(n)` of length polynomial in `n`. -/
def PolyProvesCon {P : ProofRel L} (Q : ProofRel L) (C : ConData P) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, Q.Proves (C.con n) (c * (n + 1) ^ k)

/-- Upward transfer of reflection along simulation: if `S` simulates `Q` and `Q` proves `Ref_P`
polynomially, then so does `S`. -/
theorem PolyProvesRef.of_simulates {P Q S : ProofRel L} {R : RefData P}
    (hSQ : Simulates S Q) (hQ : PolyProvesRef Q R) : PolyProvesRef S R := by
  obtain ⟨c, k, hsim⟩ := hSQ
  obtain ⟨cq, kq, hq⟩ := hQ
  refine ⟨c * (R.sizeC + cq + 1) ^ k, (R.sizeK + kq + 1) * k, fun n m => ?_⟩
  have hX : 1 ≤ n + m + 1 := Nat.succ_pos _
  have hsum := two_pow_terms_le (X := n + m + 1) (c₁ := R.sizeC) (k₁ := R.sizeK)
    (c₂ := cq) (k₂ := kq) hX
  have hpowle : (n + m + 1) ^ (R.sizeK + kq) ≤ (n + m + 1) ^ (R.sizeK + kq + 1) :=
    Nat.pow_le_pow_right hX (Nat.le_succ _)
  have hone : 1 ≤ (n + m + 1) ^ (R.sizeK + kq + 1) := one_le_pow_of_one_le hX _
  have hmul := Nat.mul_le_mul_left (R.sizeC + cq) hpowle
  have hy : L.size (R.ref n m) + cq * (n + m + 1) ^ kq + 1 ≤
      (R.sizeC + cq + 1) * (n + m + 1) ^ (R.sizeK + kq + 1) := by
    have := R.ref_size_le n m
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact S.mono (poly_comp_le hy) (hsim _ _ (hq n m))

/-- Upward transfer of consistency along simulation. -/
theorem PolyProvesCon.of_simulates {P Q S : ProofRel L} {C : ConData P}
    (hSQ : Simulates S Q) (hQ : PolyProvesCon Q C) : PolyProvesCon S C := by
  obtain ⟨c, k, hsim⟩ := hSQ
  obtain ⟨cq, kq, hq⟩ := hQ
  refine ⟨c * (C.sizeC + cq + 1) ^ k, (C.sizeK + kq + 1) * k, fun n => ?_⟩
  have hX : 1 ≤ n + 1 := Nat.succ_pos _
  have hsum := two_pow_terms_le (X := n + 1) (c₁ := C.sizeC) (k₁ := C.sizeK)
    (c₂ := cq) (k₂ := kq) hX
  have hpowle : (n + 1) ^ (C.sizeK + kq) ≤ (n + 1) ^ (C.sizeK + kq + 1) :=
    Nat.pow_le_pow_right hX (Nat.le_succ _)
  have hone : 1 ≤ (n + 1) ^ (C.sizeK + kq + 1) := one_le_pow_of_one_le hX _
  have hmul := Nat.mul_le_mul_left (C.sizeC + cq) hpowle
  have hy : L.size (C.con n) + cq * (n + 1) ^ kq + 1 ≤
      (C.sizeC + cq + 1) * (n + 1) ^ (C.sizeK + kq + 1) := by
    have := C.con_size_le n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact S.mono (poly_comp_le hy) (hsim _ _ (hq n))

/-- `Q` can specialize reflection to consistency: from a `Q`-proof of `Ref_P(n, |falsum|)` of
length `a` it obtains a `Q`-proof of `Con_P(n)` of length `a + c * (n + 1) ^ k`. -/
def ConFromRef {P : ProofRel L} (Q : ProofRel L) (R : RefData P) (C : ConData P) : Prop :=
  ∃ c k : Nat, ∀ n a : Nat, Q.Proves (R.ref n (L.size C.falsum)) a →
    Q.Proves (C.con n) (a + c * (n + 1) ^ k)

/-- Polynomial reflection yields polynomial consistency for a prover that specializes reflection
to `falsum`. -/
theorem PolyProvesRef.toCon {P Q : ProofRel L} {R : RefData P} {C : ConData P}
    (hRef : PolyProvesRef Q R) (hlink : ConFromRef Q R C) : PolyProvesCon Q C := by
  obtain ⟨c, k, hq⟩ := hRef
  obtain ⟨c', k', hl⟩ := hlink
  let s := L.size C.falsum
  refine ⟨c * (s + 1) ^ k + c', k + k', fun n => Q.mono ?_ (hl n _ (hq n s))⟩
  have hX : 1 ≤ n + 1 := Nat.succ_pos _
  have h1 : n + s + 1 ≤ (s + 1) * (n + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have : n ≤ s * n + n := Nat.le_add_left n (s * n)
    omega
  have h2 : (n + s + 1) ^ k ≤ (s + 1) ^ k * (n + 1) ^ k := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 k
  have h3 : c * (n + s + 1) ^ k ≤ (c * (s + 1) ^ k) * (n + 1) ^ k := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c h2
  have h4 := two_pow_terms_le (X := n + 1) (c₁ := c * (s + 1) ^ k) (k₁ := k) (c₂ := c')
    (k₂ := k') hX
  omega

/-! ## Section 5: The Krajíček–Pudlák reflection lemma and stratification -/

/-- Instantiation property of a prover `Q` for the reflection principle `R` of `P`: from a
`Q`-proof of `Ref_P(n, m)` of length `a` and a `P`-proof of length `≤ n` of a formula `φ` of size
`≤ m`, `Q` derives `φ` in length `a + c * (n + m + 1) ^ k`. -/
def Instantiates {P : ProofRel L} (Q : ProofRel L) (R : RefData P) : Prop :=
  ∃ c k : Nat, ∀ (n m : Nat) (φ : L.F) (a : Nat), L.size φ ≤ m → P.Proves φ n →
    Q.Proves (R.ref n m) a → Q.Proves φ (a + c * (n + m + 1) ^ k)

/-- **Krajíček–Pudlák reflection lemma:** a prover with polynomial proofs of `Ref_P` and the
instantiation property simulates `P`. -/
theorem simulates_of_polyProvesRef {P Q : ProofRel L} {R : RefData P}
    (hRef : PolyProvesRef Q R) (hInst : Instantiates Q R) : Simulates Q P := by
  obtain ⟨c, k, hq⟩ := hRef
  obtain ⟨c', k', hi⟩ := hInst
  refine ⟨c + c', k + k', fun φ n hφ => Q.mono ?_ (hi n (L.size φ) φ _ (Nat.le_refl _) hφ
    (hq n (L.size φ)))⟩
  have hX : 1 ≤ n + L.size φ + 1 := Nat.succ_pos _
  have h := two_pow_terms_le (X := n + L.size φ + 1) (c₁ := c) (k₁ := k) (c₂ := c') (k₂ := k') hX
  have heq : n + L.size φ + 1 = L.size φ + n + 1 := by omega
  rw [heq] at h ⊢
  exact h

/-- A reflection scheme assigns reflection data to every proof relation of the language. -/
abbrev RefScheme (L : PropLanguage) : Type := (P : ProofRel L) → RefData P

/-- The reflection preorder induced by a scheme: `ReflLe Rs P Q` says that `Q` proves `Ref_P`
polynomially. -/
def ReflLe (Rs : RefScheme L) (P Q : ProofRel L) : Prop :=
  PolyProvesRef Q (Rs P)

/-- The reflection relation is monotone in the prover along simulation. -/
theorem reflLe_of_simulates {Rs : RefScheme L} {P Q S : ProofRel L} (hSQ : Simulates S Q)
    (h : ReflLe Rs P Q) : ReflLe Rs P S :=
  PolyProvesRef.of_simulates hSQ h

/-- With instantiation, polynomial reflection lies below simulation: `ReflLe Rs P Q` implies
that `Q` simulates `P`. -/
theorem simulates_of_reflLe {Rs : RefScheme L} {P Q : ProofRel L}
    (hInst : Instantiates Q (Rs P)) (h : ReflLe Rs P Q) : Simulates Q P :=
  simulates_of_polyProvesRef h hInst

/-- **Transitivity of the reflection relation** for an instantiating middle prover: if `Q` proves
`Ref_P` and `S` proves `Ref_Q` and instantiates it, then `S` proves `Ref_P`. -/
theorem reflLe_trans {Rs : RefScheme L} {P Q S : ProofRel L} (hInst : Instantiates S (Rs Q))
    (hPQ : ReflLe Rs P Q) (hQS : ReflLe Rs Q S) : ReflLe Rs P S :=
  reflLe_of_simulates (simulates_of_reflLe hInst hQS) hPQ

/-- A prover reflects its simulations when every relation it simulates has its reflection
principle polynomially provable in the prover (the converse direction of the Krajíček–Pudlák
characterization, proved for Extended Frege under `EF`-verifiable simulations). -/
def ReflectsSimulations (Rs : RefScheme L) (Q : ProofRel L) : Prop :=
  ∀ P : ProofRel L, Simulates Q P → ReflLe Rs P Q

/-- **Stratification of the simulation preorder by reflection:** for a prover that instantiates
every reflection principle and reflects its simulations, simulating `P` is equivalent to proving
`Ref_P` polynomially. -/
theorem simulates_iff_polyProvesRef {Rs : RefScheme L} {Q : ProofRel L}
    (hInst : ∀ P : ProofRel L, Instantiates Q (Rs P)) (hRefl : ReflectsSimulations Rs Q)
    (P : ProofRel L) : Simulates Q P ↔ PolyProvesRef Q (Rs P) :=
  ⟨hRefl P, fun h => simulates_of_polyProvesRef h (hInst P)⟩

/-- **Optimality via reflection:** under the stratification hypotheses, a prover is optimal in an
admissible class exactly when it polynomially proves the reflection principle of every admissible
relation. -/
theorem optimalIn_iff_polyProvesRef_all {Rs : RefScheme L} {Q : ProofRel L}
    (Adm : ProofRel L → Prop) (hInst : ∀ P : ProofRel L, Instantiates Q (Rs P))
    (hRefl : ReflectsSimulations Rs Q) :
    OptimalIn Adm Q ↔ ∀ P : ProofRel L, Adm P → PolyProvesRef Q (Rs P) :=
  ⟨fun h P hP => (simulates_iff_polyProvesRef hInst hRefl P).mp (h P hP),
   fun h P hP => (simulates_iff_polyProvesRef hInst hRefl P).mpr (h P hP)⟩

/-- Consistency inherits the stratification: a prover that simulates `P` and specializes the
reflection principle of `P` to `falsum` proves `Con_P` polynomially. -/
theorem polyProvesCon_of_simulates {Rs : RefScheme L} {P Q : ProofRel L} (C : ConData P)
    (hRefl : ReflectsSimulations Rs Q) (hlink : ConFromRef Q (Rs P) C) (hQP : Simulates Q P) :
    PolyProvesCon Q C :=
  (hRefl P hQP).toCon hlink

/-! ## Section 6: Bridge to `PNP.OptimalProofSystems` Cook–Reckhow verifiers -/

/-- The language of binary words, with length as size and `coSatWord` as the truth predicate
(words that are not encodings of satisfiable formulas, i.e. the targets of refutations). -/
def wordLang : PropLanguage where
  F := List Bool
  size := List.length
  Taut := fun x => coSatWord x = true

/-- The proof relation of a Cook–Reckhow verifier: `x` is provable in length `n` when some proof
word of length at most `n` is accepted. -/
def ofVerifier (V : CookReckhowVerifier) : ProofRel wordLang where
  Proves := fun x n => ∃ π : List Bool, π.length ≤ n ∧ V.accepts x π = true
  mono := fun hn ⟨π, hπ, hacc⟩ => ⟨π, Nat.le_trans hπ hn, hacc⟩

/-- The proof relation of a Cook–Reckhow verifier is sound. -/
theorem ofVerifier_isSound (V : CookReckhowVerifier) : (ofVerifier V).IsSound :=
  fun _ _ ⟨_, _, hacc⟩ => V.accepts_sound hacc

/-- The proof relation of a Cook–Reckhow verifier is complete. -/
theorem ofVerifier_isComplete (V : CookReckhowVerifier) : (ofVerifier V).IsComplete := by
  intro x hx
  obtain ⟨π, hπ⟩ := V.accepts_complete hx
  exact ⟨π.length, π, Nat.le_refl _, hπ⟩

/-- Simulation of verifier proof relations coincides with `optimalSimulates`. -/
theorem simulates_ofVerifier_iff (U V : CookReckhowVerifier) :
    Simulates (ofVerifier U) (ofVerifier V) ↔ optimalSimulates U V := by
  constructor
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun x π hacc => ?_⟩
    obtain ⟨π', hlen, hacc'⟩ := h x π.length ⟨π, Nat.le_refl _, hacc⟩
    exact ⟨π', hlen, hacc'⟩
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun x n ⟨π, hπ, hacc⟩ => ?_⟩
    obtain ⟨π', hlen, hacc'⟩ := h x π hacc
    refine ⟨π', Nat.le_trans hlen (pow_term_mono (Nat.le_refl c) ?_), hacc'⟩
    show x.length + π.length + 1 ≤ x.length + n + 1
    omega

/-- Polynomial boundedness of a verifier proof relation coincides with `PolyBoundedProofs`. -/
theorem polyBounded_ofVerifier_iff (V : CookReckhowVerifier) :
    PolyBounded (ofVerifier V) ↔ PolyBoundedProofs V := by
  constructor
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun x hx => ?_⟩
    obtain ⟨π, hπ, hacc⟩ := h x hx
    exact ⟨π, hπ, hacc⟩
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun x hx => ?_⟩
    obtain ⟨π, hπ, hacc⟩ := h x hx
    exact ⟨π, hπ, hacc⟩

/-- The admissible class of verifier proof relations. -/
def VerifierAdm (Q : ProofRel wordLang) : Prop :=
  ∃ V : CookReckhowVerifier, Q = ofVerifier V

/-- Krajíček–Pudlák optimality of a verifier coincides with optimality of its proof relation
among verifier proof relations. -/
theorem isOptimalProofSystem_iff_optimalIn (U : CookReckhowVerifier) :
    IsOptimalProofSystem U ↔ OptimalIn VerifierAdm (ofVerifier U) := by
  constructor
  · rintro h Q ⟨V, rfl⟩
    exact (simulates_ofVerifier_iff U V).mpr (h V)
  · intro h V
    exact (simulates_ofVerifier_iff U V).mp (h _ ⟨V, rfl⟩)

/-- Polynomial-time `p`-simulation of verifiers gives simulation of their proof relations. -/
theorem simulates_ofVerifier_of_pSimulates {U V : CookReckhowVerifier} (h : pSimulates U V) :
    Simulates (ofVerifier U) (ofVerifier V) :=
  (simulates_ofVerifier_iff U V).mpr (pSimulates_imp_optimalSimulates h)

/-- Polynomial reflection plus instantiation for verifier relations yields `optimalSimulates`. -/
theorem optimalSimulates_of_polyProvesRef {U V : CookReckhowVerifier}
    {R : RefData (ofVerifier V)} (hRef : PolyProvesRef (ofVerifier U) R)
    (hInst : Instantiates (ofVerifier U) R) : optimalSimulates U V :=
  (simulates_ofVerifier_iff U V).mp (simulates_of_polyProvesRef hRef hInst)

/-! ## Section 7: A semantic model witnessing joint satisfiability -/

/-- A semantic language whose formulas are propositions tagged with a declared size. -/
def semLang : PropLanguage where
  F := Prop × Nat
  size := Prod.snd
  Taut := Prod.fst

/-- Every proof relation over `semLang` has reflection data: `Ref_P(n, m)` is the proposition
asserting the soundness of `P` on the relevant proofs, tagged with size `n + m`. -/
def semRef (P : ProofRel semLang) : RefData P where
  ref := fun n m =>
    (∀ φ : Prop × Nat, φ.2 ≤ m → P.Proves φ n → φ.1, n + m)
  ref_taut_iff := fun _ _ => Iff.rfl
  sizeC := 1
  sizeK := 1
  ref_size_le := fun n m => by
    show n + m ≤ 1 * (n + m + 1) ^ 1
    rw [Nat.pow_one, Nat.one_mul]; omega
  ref_size_ge := fun _ _ => Nat.le_refl _

/-- Every proof relation over `semLang` has consistency data relative to `False`. -/
def semCon (P : ProofRel semLang) : ConData P where
  falsum := (False, 0)
  falsum_not_taut := id
  con := fun n => (¬ P.Proves (False, 0) n, n)
  con_taut_iff := fun _ => Iff.rfl
  sizeC := 1
  sizeK := 1
  con_size_le := fun n => by
    show n ≤ 1 * (n + 1) ^ 1
    rw [Nat.pow_one, Nat.one_mul]; omega

/-- The truth prover over `semLang`: a formula is provable with any budget exactly when true. -/
def truthRel : ProofRel semLang where
  Proves := fun φ _ => φ.1
  mono := fun _ h => h

/-- The truth prover is sound. -/
theorem truthRel_isSound : truthRel.IsSound := fun _ _ h => h

/-- The truth prover is complete. -/
theorem truthRel_isComplete : truthRel.IsComplete := fun _ h => ⟨0, h⟩

/-- The truth prover polynomially proves the reflection principle of every sound relation. -/
theorem truthRel_polyProvesRef {P : ProofRel semLang} (hP : P.IsSound) :
    PolyProvesRef truthRel (semRef P) :=
  ⟨0, 0, fun n m => ref_taut_of_sound (semRef P) hP n m⟩

/-- The truth prover instantiates every reflection principle. -/
theorem truthRel_instantiates (P : ProofRel semLang) : Instantiates truthRel (semRef P) :=
  ⟨0, 0, fun _ _ φ _ hφ hpf href => href φ hφ hpf⟩

/-- In the semantic model the truth prover is optimal among sound relations, through the
Krajíček–Pudlák reflection lemma. -/
theorem truthRel_optimal_among_sound : OptimalIn (fun P => P.IsSound) truthRel :=
  fun P hP => simulates_of_polyProvesRef (truthRel_polyProvesRef hP) (truthRel_instantiates P)

/-- In the semantic model the truth prover polynomially proves the consistency statement of
every sound relation, via `ConFromRef`. -/
theorem truthRel_polyProvesCon {P : ProofRel semLang} (hP : P.IsSound) :
    PolyProvesCon truthRel (semCon P) := by
  refine (truthRel_polyProvesRef hP).toCon ⟨0, 0, fun n a _ => ?_⟩
  exact con_taut_of_sound (semCon P) hP n

end PNP.FinitisticConsistencyAndRefCore
