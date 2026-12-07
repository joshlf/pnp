/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FinitisticConsistencyAndRefCore
import PNP.ResKSwitchingAndSeparations

/-!
# Diagonalization, Reflection Extensions, and the Strict Hierarchy of Proof Systems

This module develops the reflection-extension and diagonalization side of the theory of
propositional proof systems in the framework of `PNP.FinitisticConsistencyAndRefCore`, following
Krajíček and Pudlák (*J. Symbolic Logic* 54(3), 1989) and the diagonal constructions of
Krajíček (*Diagonalization in proof complexity*, Fund. Math. 182(2), 2004).

## Main definitions

* `join P Q`: the proof relation proving whatever `P` or `Q` proves, the least upper bound of
  `P` and `Q` in the simulation preorder.
* `addRef P R`: the extension `P + Ref_Q` of `P` by the reflection formulas `R` of `Q` as axioms,
  each charged its size.
* `iterRef Rs P i`: the reflection tower `P₀ = P`, `P_{i+1} = P_i + Ref_{P_i}` over a reflection
  scheme `Rs`.
* `diagFormula`, `diagLength`: a single diagonal sequence of formulas that separates a prover
  `Q` from every member of a sequence of relations `P₀, P₁, …` that fail to simulate `Q`.

## Main results

1. **Join (`simulates_join_left`, `simulates_join_right`, `join_least`):** `join P Q` is the least
   upper bound in the simulation preorder; it is sound and complete when its parts are.
2. **Reflection extensions (`simulates_addRef_iff`, `simulates_addRef_self_iff`,
   `addRef_strict`):** a prover simulates `P + Ref_Q` exactly when it simulates `P` and proves
   `Ref_Q` polynomially; hence `P + Ref_P` is strictly stronger than `P` whenever `P` does not
   prove its own reflection principle polynomially.
3. **The reflection tower (`iterRef_mono`, `iterRef_polyProvesRef_lower`,
   `iterRef_collapse_iff`, `iterRef_strict_hierarchy`):** each level simulates the lower levels
   and proves all of their reflection principles; the tower collapses at level `i` exactly when
   `P_i` proves `Ref_{P_i}` polynomially, and if no level does, the hierarchy is strict
   everywhere.
4. **Optimality via self-reflection (`p_optimal_iff_self_reflection`):** for a prover that
   instantiates the reflection principles of an admissible class closed under `P + Ref_Q`, the
   following are equivalent: `P` is optimal; `P` simulates `P + Ref_Q` for every admissible `Q`;
   `P` proves `Ref_Q` polynomially for every admissible `Q`.
5. **Krajíček's criterion (`krajicek_hard_reflection_of_not_optimal`):** if such a prover is not
   optimal, some admissible `Q` has reflection formulas that are polynomially provable in
   `P + Ref_Q` but require superpolynomial proofs in `P` (`superpoly_of_not_polyProvesRef`).
6. **Lower-bound transfer (`not_simulates_of_hard_family`,
   `not_polyProvesRef_of_hard_family`):** any tautology family that is polynomially provable in
   `Q` but superpolynomial for `P` separates them and, under instantiation, makes `Ref_Q` hard
   for `P`; this is the interface through which concrete lower bounds for weak systems can be
   plugged in.
7. **Uniform diagonalization (`uniform_diagonal_separation`):** for any sequence `P₀, P₁, …` of
   relations none of which simulates `Q`, one sequence of formulas with `Q`-proofs defeats every
   `P_i` at every polynomial bound, infinitely often.
8. **Unconditional instance for weak systems (`simulates_ofCNFSystem_iff`,
   `resK_strict_chain`, `resK_below_ac0Frege`, `ac0Frege_uniform_diagonal_over_resK`):** the
   `CNFProofSystem` refutation systems of the library embed into the framework with simulation
   equal to `PNP.BussFregePHP.PSimulates`. Using the published separations
   `Res(k) ⊊ Res(k + 1)` and `Res(k) ⊊ AC⁰-Frege_d`, the `Res(k)` hierarchy is strict at every
   pair of levels, and a single sequence of CNFs with depth-`d` `AC⁰`-Frege refutations defeats
   every `Res(k)` at every polynomial bound, unconditionally.

## Scope

All results are stated for the abstract proof relations of `PNP.FinitisticConsistencyAndRefCore`.
The instantiation property, closure of an admissible class under reflection extensions, and the
existence of reflection data are explicit hypotheses. Krajíček's 2004 trichotomy (a hard
function in `E`, `NP ≠ coNP`, or no `p`-optimal proof system) is not formalized here; this module
covers the reflection hierarchy and the diagonal separation construction.
-/

namespace PNP.KrajicekDiagonalizationHierarchy

open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel

variable {L : PropLanguage}

/-- A polynomial term grows when both its coefficient and its degree grow (for a base `≥ 1`). -/
theorem term_le_of {X c c' k k' : Nat} (hX : 1 ≤ X) (hc : c ≤ c') (hk : k ≤ k') :
    c * X ^ k ≤ c' * X ^ k' :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hX hk)

/-! ## Section 1: The join of two proof relations -/

/-- The join of `P` and `Q`: a formula is provable in length `n` if `P` or `Q` proves it in
length `n`. -/
def join (P Q : ProofRel L) : ProofRel L where
  Proves := fun φ n => P.Proves φ n ∨ Q.Proves φ n
  mono := fun h hφ => hφ.imp (P.mono h) (Q.mono h)

/-- The join of sound relations is sound. -/
theorem join_isSound {P Q : ProofRel L} (hP : P.IsSound) (hQ : Q.IsSound) : (join P Q).IsSound :=
  fun φ n h => h.elim (hP φ n) (hQ φ n)

/-- The join of a complete relation with anything is complete. -/
theorem join_isComplete {P Q : ProofRel L} (hP : P.IsComplete) : (join P Q).IsComplete :=
  fun φ hφ => (hP φ hφ).imp fun _ h => Or.inl h

private theorem le_linear (s n : Nat) : n ≤ 1 * (s + n + 1) ^ 1 := by
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- The join simulates its left part. -/
theorem simulates_join_left (P Q : ProofRel L) : Simulates (join P Q) P :=
  ⟨1, 1, fun _ n h => (join P Q).mono (le_linear _ n) (Or.inl h)⟩

/-- The join simulates its right part. -/
theorem simulates_join_right (P Q : ProofRel L) : Simulates (join P Q) Q :=
  ⟨1, 1, fun _ n h => (join P Q).mono (le_linear _ n) (Or.inr h)⟩

/-- The join is the least upper bound in the simulation preorder. -/
theorem join_least {P Q R : ProofRel L} (hP : Simulates R P) (hQ : Simulates R Q) :
    Simulates R (join P Q) := by
  obtain ⟨c₁, k₁, h₁⟩ := hP
  obtain ⟨c₂, k₂, h₂⟩ := hQ
  refine ⟨c₁ + c₂, k₁ + k₂, fun φ n h => ?_⟩
  have hX : 1 ≤ L.size φ + n + 1 := Nat.succ_pos _
  rcases h with hp | hq
  · exact R.mono (term_le_of hX (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (h₁ φ n hp)
  · exact R.mono (term_le_of hX (Nat.le_add_left _ _) (Nat.le_add_left _ _)) (h₂ φ n hq)

/-! ## Section 2: Reflection extensions `P + Ref_Q` -/

/-- The extension `P + Ref_Q`: proofs of `P`, together with the reflection formulas of `Q` as
axioms whose proof length is their size. -/
def addRef {Q : ProofRel L} (P : ProofRel L) (R : RefData Q) : ProofRel L where
  Proves := fun φ n => P.Proves φ n ∨ ∃ a b : Nat, R.ref a b = φ ∧ L.size φ ≤ n
  mono := fun h hφ => hφ.imp (P.mono h) fun ⟨a, b, he, hs⟩ => ⟨a, b, he, Nat.le_trans hs h⟩

/-- `P + Ref_Q` is sound when `P` and `Q` are sound. -/
theorem addRef_isSound {P Q : ProofRel L} (R : RefData Q) (hP : P.IsSound) (hQ : Q.IsSound) :
    (addRef P R).IsSound := by
  rintro φ n (h | ⟨a, b, rfl, _⟩)
  · exact hP φ n h
  · exact ref_taut_of_sound R hQ a b

/-- `P + Ref_Q` is complete when `P` is complete. -/
theorem addRef_isComplete {P Q : ProofRel L} (R : RefData Q) (hP : P.IsComplete) :
    (addRef P R).IsComplete :=
  fun φ hφ => (hP φ hφ).imp fun _ h => Or.inl h

/-- `P + Ref_Q` simulates `P`. -/
theorem simulates_addRef_base {Q : ProofRel L} (P : ProofRel L) (R : RefData Q) :
    Simulates (addRef P R) P :=
  ⟨1, 1, fun _ n h => (addRef P R).mono (le_linear _ n) (Or.inl h)⟩

/-- `P + Ref_Q` proves the reflection principle of `Q` polynomially. -/
theorem polyProvesRef_addRef {Q : ProofRel L} (P : ProofRel L) (R : RefData Q) :
    PolyProvesRef (addRef P R) R :=
  ⟨R.sizeC, R.sizeK, fun n m => Or.inr ⟨n, m, rfl, R.ref_size_le n m⟩⟩

/-- **Simulation of a reflection extension:** a prover `S` simulates `P + Ref_Q` exactly when it
simulates `P` and proves `Ref_Q` polynomially. -/
theorem simulates_addRef_iff {Q : ProofRel L} (S P : ProofRel L) (R : RefData Q) :
    Simulates S (addRef P R) ↔ Simulates S P ∧ PolyProvesRef S R := by
  constructor
  · intro h
    exact ⟨simulates_trans h (simulates_addRef_base P R),
      PolyProvesRef.of_simulates h (polyProvesRef_addRef P R)⟩
  · rintro ⟨⟨c₁, k₁, h₁⟩, ⟨c₂, k₂, h₂⟩⟩
    refine ⟨c₁ + c₂, k₁ + k₂, fun φ n h => ?_⟩
    have hX : 1 ≤ L.size φ + n + 1 := Nat.succ_pos _
    rcases h with hp | ⟨a, b, rfl, _⟩
    · exact S.mono (term_le_of hX (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (h₁ _ n hp)
    · have hab : a + b + 1 ≤ L.size (R.ref a b) + n + 1 := by
        have := R.ref_size_ge a b
        omega
      refine S.mono (Nat.le_trans (pow_term_mono (Nat.le_refl c₂) hab) ?_) (h₂ a b)
      exact term_le_of hX (Nat.le_add_left _ _) (Nat.le_add_left _ _)

/-- A relation simulates its own reflection extension exactly when it proves the reflection
principle polynomially. -/
theorem simulates_addRef_self_iff {Q : ProofRel L} (P : ProofRel L) (R : RefData Q) :
    Simulates P (addRef P R) ↔ PolyProvesRef P R := by
  rw [simulates_addRef_iff]
  exact ⟨fun h => h.2, fun h => ⟨simulates_refl P, h⟩⟩

/-- **Strict reflection extension:** if `P` does not prove `Ref_Q` polynomially, then `P + Ref_Q`
is strictly above `P` in the simulation preorder. -/
theorem addRef_strict {Q : ProofRel L} {P : ProofRel L} {R : RefData Q}
    (h : ¬ PolyProvesRef P R) : Simulates (addRef P R) P ∧ ¬ Simulates P (addRef P R) :=
  ⟨simulates_addRef_base P R, fun hs => h ((simulates_addRef_self_iff P R).mp hs)⟩

/-- Failure of polynomial reflection means superpolynomial lower bounds: for every polynomial
`c * (n + m + 1) ^ k` some reflection formula has no proof within that bound. -/
theorem superpoly_of_not_polyProvesRef {P Q : ProofRel L} {R : RefData Q}
    (h : ¬ PolyProvesRef P R) (c k : Nat) :
    ∃ n m : Nat, ¬ P.Proves (R.ref n m) (c * (n + m + 1) ^ k) :=
  Classical.byContradiction fun hne =>
    h ⟨c, k, fun n m => Classical.byContradiction fun hp => hne ⟨n, m, hp⟩⟩

/-! ## Section 3: The reflection tower -/

/-- The reflection tower over a scheme `Rs`: `P₀ = P` and `P_{i+1} = P_i + Ref_{P_i}`. -/
def iterRef (Rs : RefScheme L) (P : ProofRel L) : Nat → ProofRel L
  | 0 => P
  | i + 1 => addRef (iterRef Rs P i) (Rs (iterRef Rs P i))

/-- Each level of the tower simulates the previous one. -/
theorem iterRef_succ_simulates (Rs : RefScheme L) (P : ProofRel L) (i : Nat) :
    Simulates (iterRef Rs P (i + 1)) (iterRef Rs P i) :=
  simulates_addRef_base _ _

/-- Higher levels of the tower simulate lower levels. -/
theorem iterRef_mono (Rs : RefScheme L) (P : ProofRel L) {i j : Nat} (h : i ≤ j) :
    Simulates (iterRef Rs P j) (iterRef Rs P i) := by
  induction h with
  | refl => exact simulates_refl _
  | step _ ih => exact simulates_trans (iterRef_succ_simulates Rs P _) ih

/-- Every level of the tower over a sound relation is sound. -/
theorem iterRef_isSound (Rs : RefScheme L) {P : ProofRel L} (hP : P.IsSound) :
    ∀ i : Nat, (iterRef Rs P i).IsSound
  | 0 => hP
  | i + 1 => addRef_isSound _ (iterRef_isSound Rs hP i) (iterRef_isSound Rs hP i)

/-- Every level of the tower over a complete relation is complete. -/
theorem iterRef_isComplete (Rs : RefScheme L) {P : ProofRel L} (hP : P.IsComplete) :
    ∀ i : Nat, (iterRef Rs P i).IsComplete
  | 0 => hP
  | i + 1 => addRef_isComplete _ (iterRef_isComplete Rs hP i)

/-- Each level proves the reflection principles of all strictly lower levels polynomially. -/
theorem iterRef_polyProvesRef_lower (Rs : RefScheme L) (P : ProofRel L) {i j : Nat} (h : i < j) :
    PolyProvesRef (iterRef Rs P j) (Rs (iterRef Rs P i)) :=
  PolyProvesRef.of_simulates (iterRef_mono Rs P h) (polyProvesRef_addRef _ _)

/-- **Collapse criterion:** the tower collapses at level `i` (level `i` simulates level `i + 1`)
exactly when `P_i` proves its own reflection principle polynomially. -/
theorem iterRef_collapse_iff (Rs : RefScheme L) (P : ProofRel L) (i : Nat) :
    Simulates (iterRef Rs P i) (iterRef Rs P (i + 1)) ↔
      PolyProvesRef (iterRef Rs P i) (Rs (iterRef Rs P i)) :=
  simulates_addRef_self_iff _ _

/-- **Strict non-collapsing hierarchy:** if no level of the tower proves its own reflection
principle polynomially, then no level simulates any strictly higher level. -/
theorem iterRef_strict_hierarchy (Rs : RefScheme L) (P : ProofRel L)
    (h : ∀ i : Nat, ¬ PolyProvesRef (iterRef Rs P i) (Rs (iterRef Rs P i))) {i j : Nat}
    (hij : i < j) : ¬ Simulates (iterRef Rs P i) (iterRef Rs P j) := by
  intro hs
  have hstep : Simulates (iterRef Rs P i) (iterRef Rs P (i + 1)) :=
    simulates_trans hs (iterRef_mono Rs P hij)
  exact h i ((iterRef_collapse_iff Rs P i).mp hstep)

/-! ## Section 4: Optimality via self-reflection and Krajíček's criterion -/

/-- Proving every reflection principle of a class is equivalent to simulating every reflection
extension of the prover by that class (unconditionally). -/
theorem polyProvesRef_all_iff_simulates_addRef_all (Rs : RefScheme L) (Adm : ProofRel L → Prop)
    (P : ProofRel L) :
    (∀ Q : ProofRel L, Adm Q → PolyProvesRef P (Rs Q)) ↔
      ∀ Q : ProofRel L, Adm Q → Simulates P (addRef P (Rs Q)) :=
  ⟨fun h Q hQ => (simulates_addRef_self_iff P (Rs Q)).mpr (h Q hQ),
   fun h Q hQ => (simulates_addRef_self_iff P (Rs Q)).mp (h Q hQ)⟩

/-- **Optimality via self-reflection:** for a prover `P` that instantiates the reflection
principle of every admissible relation, in an admissible class closed under `P + Ref_Q`, the
following are equivalent: `P` is optimal; `P` simulates `P + Ref_Q` for every admissible `Q`;
`P` proves `Ref_Q` polynomially for every admissible `Q`. -/
theorem p_optimal_iff_self_reflection (Rs : RefScheme L) (Adm : ProofRel L → Prop) (P : ProofRel L)
    (hInst : ∀ Q : ProofRel L, Adm Q → Instantiates P (Rs Q))
    (hAdm : ∀ Q : ProofRel L, Adm Q → Adm (addRef P (Rs Q))) :
    (OptimalIn Adm P ↔ ∀ Q : ProofRel L, Adm Q → Simulates P (addRef P (Rs Q))) ∧
      (OptimalIn Adm P ↔ ∀ Q : ProofRel L, Adm Q → PolyProvesRef P (Rs Q)) := by
  have h1 : OptimalIn Adm P → ∀ Q : ProofRel L, Adm Q → Simulates P (addRef P (Rs Q)) :=
    fun h Q hQ => h _ (hAdm Q hQ)
  have h3 : (∀ Q : ProofRel L, Adm Q → PolyProvesRef P (Rs Q)) → OptimalIn Adm P :=
    fun h Q hQ => simulates_of_polyProvesRef (h Q hQ) (hInst Q hQ)
  have h2 := polyProvesRef_all_iff_simulates_addRef_all Rs Adm P
  exact ⟨⟨h1, fun h => h3 (h2.mpr h)⟩, ⟨fun h => h2.mpr (h1 h), h3⟩⟩

/-- **Krajíček's criterion for a non-optimal prover:** if `P` instantiates the reflection
principles of an admissible class and is not optimal in it, then some admissible `Q` is not
simulated by `P`, its reflection principle is not polynomially provable in `P` (so it needs
superpolynomial proofs there), yet it is polynomially provable in `P + Ref_Q`, which is strictly
stronger than `P`. -/
theorem krajicek_hard_reflection_of_not_optimal (Rs : RefScheme L) (Adm : ProofRel L → Prop)
    (P : ProofRel L) (hInst : ∀ Q : ProofRel L, Adm Q → Instantiates P (Rs Q))
    (hnot : ¬ OptimalIn Adm P) :
    ∃ Q : ProofRel L, Adm Q ∧ ¬ Simulates P Q ∧ ¬ PolyProvesRef P (Rs Q) ∧
      PolyProvesRef (addRef P (Rs Q)) (Rs Q) ∧ Simulates (addRef P (Rs Q)) P ∧
      ¬ Simulates P (addRef P (Rs Q)) := by
  have hex : ∃ Q : ProofRel L, Adm Q ∧ ¬ Simulates P Q :=
    Classical.byContradiction fun hne =>
      hnot fun Q hQ => Classical.byContradiction fun hs => hne ⟨Q, hQ, hs⟩
  obtain ⟨Q, hQ, hns⟩ := hex
  have hnr : ¬ PolyProvesRef P (Rs Q) := fun hr => hns (simulates_of_polyProvesRef hr (hInst Q hQ))
  exact ⟨Q, hQ, hns, hnr, polyProvesRef_addRef P (Rs Q), (addRef_strict hnr).1, (addRef_strict hnr).2⟩

/-- The strictly stronger extension of Krajíček's criterion is sound when `P` and the admissible
relations are sound. -/
theorem krajicek_extension_isSound (Rs : RefScheme L) {P Q : ProofRel L} (hP : P.IsSound)
    (hQ : Q.IsSound) : (addRef P (Rs Q)).IsSound :=
  addRef_isSound (Rs Q) hP hQ

/-- An optimal prover in a class containing a polynomially bounded relation is polynomially
bounded, and proves every admissible reflection principle under the self-reflection
hypotheses (connecting reflection to the `CoNP_Q4` question of `PNP.OptimalProofSystems`). -/
theorem optimal_polyBounded_and_reflects (Rs : RefScheme L) (Adm : ProofRel L → Prop)
    (P : ProofRel L) (hInst : ∀ Q : ProofRel L, Adm Q → Instantiates P (Rs Q))
    (hAdm : ∀ Q : ProofRel L, Adm Q → Adm (addRef P (Rs Q))) (hopt : OptimalIn Adm P) :
    (∀ Q : ProofRel L, Adm Q → PolyProvesRef P (Rs Q)) ∧
      ((∃ Q : ProofRel L, Adm Q ∧ PolyBounded Q) → PolyBounded P) :=
  ⟨((p_optimal_iff_self_reflection Rs Adm P hInst hAdm).2).mp hopt,
   fun hex => polyBounded_of_optimalIn hopt hex⟩

/-- For Cook–Reckhow verifiers, Krajíček–Pudlák optimality of `U` is equivalent to polynomial
provability of every verifier's reflection principle, for any reflection scheme for which `U`
instantiates every reflection principle and reflects its simulations. -/
theorem isOptimalProofSystem_iff_reflection (Rs : RefScheme wordLang)
    (U : PNP.OptimalProofSystems.CookReckhowVerifier)
    (hInst : ∀ P : ProofRel wordLang, Instantiates (ofVerifier U) (Rs P))
    (hRefl : ReflectsSimulations Rs (ofVerifier U)) :
    PNP.OptimalProofSystems.IsOptimalProofSystem U ↔
      ∀ V : PNP.OptimalProofSystems.CookReckhowVerifier, PolyProvesRef (ofVerifier U) (Rs (ofVerifier V)) := by
  rw [isOptimalProofSystem_iff_optimalIn, optimalIn_iff_polyProvesRef_all VerifierAdm hInst hRefl]
  exact ⟨fun h V => h _ ⟨V, rfl⟩, fun h P ⟨V, hV⟩ => hV ▸ h V⟩

/-! ## Section 5: Transfer of concrete lower bounds -/

/-- **Separation from a hard family:** if a tautology family is polynomially provable in `Q`
(in its own size) but has no polynomial bound in `P`, then `P` does not simulate `Q`. -/
theorem not_simulates_of_hard_family {ι : Type} {P Q : ProofRel L} (τ : ι → L.F)
    (hQ : ∃ c k : Nat, ∀ i : ι, Q.Proves (τ i) (c * (L.size (τ i) + 1) ^ k))
    (hP : ∀ c k : Nat, ∃ i : ι, ¬ P.Proves (τ i) (c * (L.size (τ i) + 1) ^ k)) :
    ¬ Simulates P Q := by
  rintro ⟨c₁, k₁, hsim⟩
  obtain ⟨c, k, hq⟩ := hQ
  obtain ⟨i, hi⟩ := hP (c₁ * (c + 1) ^ k₁) ((k + 1) * k₁)
  apply hi
  have hX : 1 ≤ L.size (τ i) + 1 := Nat.succ_pos _
  have hy : L.size (τ i) + c * (L.size (τ i) + 1) ^ k + 1 ≤ (c + 1) * (L.size (τ i) + 1) ^ (k + 1) := by
    have := add_mul_pow_le (c := c) (k := k) hX (Nat.le_refl (L.size (τ i) + 1))
    omega
  exact P.mono (poly_comp_le hy) (hsim _ _ (hq i))

/-- **Hard reflection from a hard family:** under instantiation, a family separating `Q` from
`P` makes the reflection principle of `Q` superpolynomially hard for `P`. -/
theorem not_polyProvesRef_of_hard_family {ι : Type} {P Q : ProofRel L} (R : RefData Q)
    (hInst : Instantiates P R) (τ : ι → L.F)
    (hQ : ∃ c k : Nat, ∀ i : ι, Q.Proves (τ i) (c * (L.size (τ i) + 1) ^ k))
    (hP : ∀ c k : Nat, ∃ i : ι, ¬ P.Proves (τ i) (c * (L.size (τ i) + 1) ^ k)) :
    ¬ PolyProvesRef P R :=
  fun hr => not_simulates_of_hard_family τ hQ hP (simulates_of_polyProvesRef hr hInst)

/-! ## Section 6: Uniform diagonalization against a sequence of proof relations -/

/-- A relation that does not simulate `Q` is defeated, at any polynomial bound, by some formula
with a `Q`-proof. -/
theorem exists_hard_pair {P Q : ProofRel L} (h : ¬ Simulates P Q) (c k : Nat) :
    ∃ p : L.F × Nat, Q.Proves p.1 p.2 ∧ ¬ P.Proves p.1 (c * (L.size p.1 + p.2 + 1) ^ k) :=
  Classical.byContradiction fun hne =>
    h ⟨c, k, fun φ n hq => Classical.byContradiction fun hp => hne ⟨(φ, n), hq, hp⟩⟩

/-- The diagonal pair at stage `j = ⟨i, c⟩`: a formula with a `Q`-proof that defeats `P_i` at the
bound `c * (size + length + 1) ^ c`. -/
noncomputable def diagPair (P : Nat → ProofRel L) (Q : ProofRel L)
    (h : ∀ i : Nat, ¬ Simulates (P i) Q) (j : Nat) : L.F × Nat :=
  Classical.choose (exists_hard_pair (h (Nat.unpair j).1) (Nat.unpair j).2 (Nat.unpair j).2)

/-- The diagonal formula at stage `j`. -/
noncomputable def diagFormula (P : Nat → ProofRel L) (Q : ProofRel L)
    (h : ∀ i : Nat, ¬ Simulates (P i) Q) (j : Nat) : L.F :=
  (diagPair P Q h j).1

/-- The length of the `Q`-proof of the diagonal formula at stage `j`. -/
noncomputable def diagLength (P : Nat → ProofRel L) (Q : ProofRel L)
    (h : ∀ i : Nat, ¬ Simulates (P i) Q) (j : Nat) : Nat :=
  (diagPair P Q h j).2

/-- Specification of the diagonal pair at stage `j`. -/
theorem diagPair_spec (P : Nat → ProofRel L) (Q : ProofRel L)
    (h : ∀ i : Nat, ¬ Simulates (P i) Q) (j : Nat) :
    Q.Proves (diagFormula P Q h j) (diagLength P Q h j) ∧
      ¬ (P (Nat.unpair j).1).Proves (diagFormula P Q h j)
        ((Nat.unpair j).2 * (L.size (diagFormula P Q h j) + diagLength P Q h j + 1) ^ (Nat.unpair j).2) :=
  Classical.choose_spec (exists_hard_pair (h (Nat.unpair j).1) (Nat.unpair j).2 (Nat.unpair j).2)

/-- **Uniform diagonal separation:** for any sequence `P₀, P₁, …` of relations none of which
simulates `Q`, a single sequence of formulas with `Q`-proofs defeats every `P_i` at every
polynomial bound, at infinitely many stages. -/
theorem uniform_diagonal_separation (P : Nat → ProofRel L) (Q : ProofRel L)
    (h : ∀ i : Nat, ¬ Simulates (P i) Q) :
    ∃ (φ : Nat → L.F) (len : Nat → Nat), (∀ j : Nat, Q.Proves (φ j) (len j)) ∧
      ∀ i c k N : Nat, ∃ j : Nat, N ≤ j ∧
        ¬ (P i).Proves (φ j) (c * (L.size (φ j) + len j + 1) ^ k) := by
  refine ⟨diagFormula P Q h, diagLength P Q h, fun j => (diagPair_spec P Q h j).1, ?_⟩
  intro i c k N
  let M := Nat.max (Nat.max c k) N
  refine ⟨Nat.pair i M, Nat.le_trans (Nat.le_max_right _ _) (Nat.right_le_pair i M), fun hp => ?_⟩
  have hspec := (diagPair_spec P Q h (Nat.pair i M)).2
  simp only [Nat.unpair_pair] at hspec
  apply hspec
  have hX : 1 ≤ L.size (diagFormula P Q h (Nat.pair i M)) + diagLength P Q h (Nat.pair i M) + 1 :=
    Nat.succ_pos _
  have hc : c ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hk : k ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  exact (P i).mono (term_le_of hX hc hk) hp

/-- **Diagonalization against a reflection tower:** if a prover `Q` is not simulated by any level
of the reflection tower over `P`, one sequence of formulas with `Q`-proofs defeats every level
at every polynomial bound, infinitely often. -/
theorem diagonal_separation_from_tower (Rs : RefScheme L) (P Q : ProofRel L)
    (h : ∀ i : Nat, ¬ Simulates (iterRef Rs P i) Q) :
    ∃ (φ : Nat → L.F) (len : Nat → Nat), (∀ j : Nat, Q.Proves (φ j) (len j)) ∧
      ∀ i c k N : Nat, ∃ j : Nat, N ≤ j ∧
        ¬ (iterRef Rs P i).Proves (φ j) (c * (L.size (φ j) + len j + 1) ^ k) :=
  uniform_diagonal_separation (iterRef Rs P) Q h

/-! ## Section 7: Unconditional instance for weak systems: `Res(k)` below `AC⁰`-Frege -/

open PNP.PigeonholeTreeResolution (CNF)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.ResKCoreAndHierarchy (resKSystem)
open PNP.ParisWilkieAC0FregeIndependence (ac0PKFregeSystem)

/-- The language of CNFs over any number of variables; its "tautologies" are the unsatisfiable
CNFs (the targets of refutations), and the size of a CNF over `n` variables is
`cnfSize + n + 1`. -/
def cnfLang : PropLanguage where
  F := Σ n : Nat, CNF n
  size := fun φ => cnfSize φ.2 + φ.1 + 1
  Taut := fun φ => φ.2.Unsatisfiable

/-- The proof relation of a CNF refutation system: a CNF is provable in length `m` when it has a
refutation of size at most `m`. -/
def ofCNFSystem (S : CNFProofSystem) : ProofRel cnfLang where
  Proves := fun φ m => ∃ π : S.Proof φ.2, S.size π ≤ m
  mono := fun h ⟨π, hπ⟩ => ⟨π, Nat.le_trans hπ h⟩

/-- The proof relation of a CNF refutation system is sound. -/
theorem ofCNFSystem_isSound (S : CNFProofSystem) : (ofCNFSystem S).IsSound :=
  fun _ _ ⟨π, _⟩ => S.sound π

/-- Simulation of CNF proof relations coincides with `PNP.BussFregePHP.PSimulates`. -/
theorem simulates_ofCNFSystem_iff (S T : CNFProofSystem) :
    Simulates (ofCNFSystem S) (ofCNFSystem T) ↔ PSimulates S T := by
  constructor
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun {n} {cnf} π => ?_⟩
    obtain ⟨π', hπ'⟩ := h ⟨n, cnf⟩ (T.size π) ⟨π, Nat.le_refl _⟩
    have heq : cnfLang.size ⟨n, cnf⟩ + T.size π + 1 = T.size π + cnfSize cnf + n + 2 := by
      show cnfSize cnf + n + 1 + T.size π + 1 = _
      omega
    rw [heq] at hπ'
    exact ⟨π', hπ'⟩
  · rintro ⟨c, k, h⟩
    refine ⟨c, k, fun ⟨n, cnf⟩ m ⟨π, hπ⟩ => ?_⟩
    obtain ⟨π', hπ'⟩ := h π
    refine ⟨π', Nat.le_trans hπ' (pow_term_mono (Nat.le_refl c) ?_)⟩
    show T.size π + cnfSize cnf + n + 2 ≤ cnfSize cnf + n + 1 + m + 1
    omega

/-- **`Res(k) ⊊ Res(k + 1)`** in the simulation preorder of the framework, for every `k ≥ 1`. -/
theorem resK_succ_strict (k : Nat) (hk : 1 ≤ k) :
    Simulates (ofCNFSystem (resKSystem (k + 1))) (ofCNFSystem (resKSystem k)) ∧
      ¬ Simulates (ofCNFSystem (resKSystem k)) (ofCNFSystem (resKSystem (k + 1))) := by
  rw [simulates_ofCNFSystem_iff, simulates_ofCNFSystem_iff]
  exact PNP.ResKSwitchingAndSeparations.resK_strictly_p_dominated_by_succ k hk

/-- Higher levels of the `Res(k)` hierarchy simulate lower levels. -/
theorem resK_mono {i j : Nat} (hi : 1 ≤ i) (hij : i ≤ j) :
    Simulates (ofCNFSystem (resKSystem j)) (ofCNFSystem (resKSystem i)) := by
  induction hij with
  | refl => exact simulates_refl _
  | step hle ih => exact simulates_trans (resK_succ_strict _ (Nat.le_trans hi hle)).1 ih

/-- **Strict `Res(k)` hierarchy:** for `1 ≤ i < j`, `Res(i)` does not simulate `Res(j)`. -/
theorem resK_strict_chain {i j : Nat} (hi : 1 ≤ i) (hij : i < j) :
    ¬ Simulates (ofCNFSystem (resKSystem i)) (ofCNFSystem (resKSystem j)) :=
  fun hs => (resK_succ_strict i hi).2 (simulates_trans hs (resK_mono (by omega) hij))

/-- **`Res(k) ⊊ AC⁰-Frege_d`** in the simulation preorder of the framework. -/
theorem resK_below_ac0Frege (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    Simulates (ofCNFSystem (ac0PKFregeSystem d)) (ofCNFSystem (resKSystem k)) ∧
      ¬ Simulates (ofCNFSystem (resKSystem k)) (ofCNFSystem (ac0PKFregeSystem d)) := by
  rw [simulates_ofCNFSystem_iff, simulates_ofCNFSystem_iff]
  exact PNP.ResKSwitchingAndSeparations.resK_strictly_p_dominated_by_ac0Frege k d hk hd

/-- **Unconditional uniform diagonal sequence:** for every depth `d ≥ 1` there is one sequence of
CNFs, each with a depth-`d` `AC⁰`-Frege refutation of the recorded size, such that for every
`k ≥ 1` and every polynomial bound, infinitely many members have no `Res(k)` refutation within
that bound (measured in CNF size plus `AC⁰`-Frege refutation size). -/
theorem ac0Frege_uniform_diagonal_over_resK (d : Nat) (hd : 1 ≤ d) :
    ∃ (φ : Nat → cnfLang.F) (len : Nat → Nat),
      (∀ j : Nat, (ofCNFSystem (ac0PKFregeSystem d)).Proves (φ j) (len j)) ∧
      ∀ i c k N : Nat, ∃ j : Nat, N ≤ j ∧
        ¬ (ofCNFSystem (resKSystem (i + 1))).Proves (φ j) (c * (cnfLang.size (φ j) + len j + 1) ^ k) :=
  uniform_diagonal_separation (fun i => ofCNFSystem (resKSystem (i + 1)))
    (ofCNFSystem (ac0PKFregeSystem d)) (fun i => (resK_below_ac0Frege (i + 1) d (by omega) hd).2)

end PNP.KrajicekDiagonalizationHierarchy
