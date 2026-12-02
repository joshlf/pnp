/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FiniteDomainIncompletenessConjecturesCore
import PNP.PudlakFinitisticSecondIncompleteness
import PNP.KrajicekDiagonalizationHierarchy

/-!
# Pudlák's Finite Consistency Statements, Consistency Towers, and the `CON` Criterion

This module develops the finite consistency statements `Con_T(n)` ("`T` has no proof of
contradiction of length `≤ n`") from Pudlák's *Incompleteness in the Finite Domain*
(*Bull. Symbolic Logic* 23(4), 2017) in three settings, and connects them to the conjectures of
`PNP.FiniteDomainIncompletenessConjecturesCore`.

## Main results

1. **Quantitative finite incompleteness for first-order systems
   (`pudlak_finite_incompleteness_tower`, `poly_finite_incompleteness_tower`):** for every
   consistent `FinitisticProofSystem` (efficient numerals, efficient diagonalization, and
   length-tracked derivability conditions, from `PNP.PudlakFinitisticConsistencyBounds`), proofs of
   `Con_T(n)` have length `Ω(n)` and also `n ^ ε` through the polynomial-overhead route of
   `PNP.PudlakFinitisticSecondIncompleteness`, are superpolynomial in the size of `Con_T(n)`, `T`
   does not prove `∀x Con_T(x)`, and every extension proving `Con_T(n)` in logarithmic length is not
   polynomially simulated by `T` on these sentences (`T ⊊_p T + Con_T`). The concrete reflection
   calculus `reflProofSystem` and its sound extension `T + ∀x Con_T(x)` instantiate every clause
   (`reflProof_consistency_tower`).
2. **Consistency extensions of propositional proof relations (`addCon`, `iterCon`):** in the
   length-indexed framework of `PNP.FinitisticConsistencyAndRefCore`, the extension `P + Con_Q`
   proves `Con_Q` polynomially, simulates `P`, is sound when `P` and `Q` are sound, and is strictly
   stronger than `P` exactly when `P` lacks polynomial proofs of `Con_Q` (`addCon_strict`). The
   tower `P₀ = P`, `P_{i+1} = P_i + Con_{P_i}` is strict whenever no level proves its own
   consistency polynomially (`iterCon_strict_hierarchy`).
3. **Krajíček–Pudlák consistency criterion (`optimal_iff_universal_finite_consistency`):** under
   an explicit interface (`ConsistencyCriterionData`), an optimal prover exists exactly when a
   single prover has polynomial-size proofs of `Con_P(n)` for every admissible `P`. The interface
   is satisfiable (`semConsistencyCriterion`), and for Cook–Reckhow verifiers it gives
   `ConjCON ↔ ¬ ∃ U, ∀ V, PolyProvesCon U (Con_V)` (`con_iff_no_universal_finite_consistency`).
4. **Complete disjoint `NP` pairs are canonical pairs (`disj_complete_iff_universal_ref_pair`):**
   a complete disjoint `NP` pair exists exactly when the canonical pair `(SAT*, REF_V)` of some
   Cook–Reckhow verifier `V` is complete, and every complete pair is `≤_m^pp`-equivalent to such a
   canonical pair (`complete_disjNP_equiv_canonicalPair`).

## Scope

For first-order systems the lower bounds are unconditional consequences of the structure fields
(derivability conditions and consistency). For propositional proof relations no unconditional lower
bound for `Con_P(n)` is claimed: strong systems such as Extended Frege do have polynomial-size
proofs of their own consistency statements, so strictness of `P ⊊_p P + Con_P` is stated relative
to the failure of polynomial `Con_P` proofs. The consistency criterion takes its proof-theoretic
ingredients (instantiation, reflection of simulations, specialization of reflection to `Con`, and
reflection-from-consistency) as fields of `ConsistencyCriterionData`.
-/

set_option autoImplicit false

namespace PNP.PudlakFiniteConsistencyTower

open PNP.PV1BoundedArithmetic (PolyBound bitLen)
open PNP.PudlakFinitisticConsistencyBounds
open PNP.PudlakFinitisticSecondIncompleteness (PolyFinitisticSystem ofFinitistic
  finitistic_pudlak_poly_lower_bound finitistic_poly_second_incompleteness)
open PNP.PudlakFiniteConsistencyBounds (conSent_not_polyBounded pudlak_finite_incompleteness_lb
  finite_second_incompleteness no_poly_simulation_of_consistency_extension
  reflProof_no_poly_simulation_of_con reflPlusCon_proves_con_short)
open PNP.OptimalProofSystems
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel
open PNP.DisjointNPPairsCore (DisjNPPair DisjNPReduces DisjNPEquiv disjNPReduces_trans)
open PNP.CanonicalPairsAndOptimalSystems (canonicalPair gssz_canonicalPair_exists
  optimal_proofSystem_implies_complete_for_all_disjNP)
open PNP.FiniteDomainIncompletenessConjecturesCore

/-! ## Section 1: Quantitative Finite Incompleteness for First-Order Systems -/

/-- **Pudlák's quantitative finite incompleteness (linear-overhead systems).** For every consistent
`FinitisticProofSystem` `S`:
1. no polynomial in `|Con_S(n)|` bounds the proofs of `Con_S(n)`;
2. proofs of `Con_S(n)` have length `Ω(n)`;
3. proofs of `Con_S(n)` have length at least `n ^ ε` (polynomial-overhead route);
4. `S` does not prove `∀x Con_S(x)` in any length;
5. every extension proving each `Con_S(n)` in length `O(log n)` is not polynomially simulated by
   `S` on these sentences. -/
theorem pudlak_finite_incompleteness_tower (S : FinitisticProofSystem) :
    (¬ ∃ p : PolyBound, ∀ n : Nat, S.ProvLe (S.conSent n) (p.eval (S.formLen (S.conSent n))))
    ∧ (∃ C N₀ : Nat, 1 ≤ C ∧ ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → n ≤ C * m)
    ∧ (∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → n ≤ C * (m + 1) ^ d)
    ∧ (∀ L : Nat, ¬ S.ProvLe S.allCon L)
    ∧ (∀ (ProvExt : S.Form → Nat → Prop) (C' : Nat),
        (∀ n : Nat, ProvExt (S.conSent n) (C' * (bitLen n + 1))) →
        ¬ ∃ p : PolyBound, ∀ n m : Nat,
          ProvExt (S.conSent n) m → S.ProvLe (S.conSent n) (p.eval m)) :=
  ⟨conSent_not_polyBounded S, pudlak_finite_incompleteness_lb S,
   finitistic_pudlak_poly_lower_bound S, finite_second_incompleteness S,
   fun ProvExt C' hExt => no_poly_simulation_of_consistency_extension S ProvExt C' hExt⟩

/-- **Pudlák's quantitative finite incompleteness (polynomial-overhead systems).** For every
`PolyFinitisticSystem` `S`: an `n ^ ε` lower bound, superpolylogarithmic proof lengths,
superpolynomiality in the size of `Con_S(n)`, a superpolynomial speed-up for every extension with
`poly(log n)`-length proofs of `Con_S(n)`, and unprovability of `∀x Con_S(x)`. -/
theorem poly_finite_incompleteness_tower (S : PolyFinitisticSystem) :
    (∃ C d N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → n ≤ C * (m + 1) ^ d)
    ∧ (∀ p : PolyBound, ∃ N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m →
        p.eval (bitLen n) < m)
    ∧ (∀ p : PolyBound, ∃ N₀ : Nat, ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m →
        p.eval (S.formLen (S.conSent n)) < m)
    ∧ (∀ (ProvExt : S.Form → Nat → Prop) (Qe : PolyBound),
        (∀ n : Nat, ProvExt (S.conSent n) (Qe.eval (bitLen n))) →
        ∀ p : PolyBound, ∃ n : Nat, ProvExt (S.conSent n) (Qe.eval (bitLen n)) ∧
          ∀ m : Nat, S.ProvLe (S.conSent n) m → p.eval (Qe.eval (bitLen n)) < m)
    ∧ (∀ L : Nat, ¬ S.ProvLe S.allCon L) :=
  ⟨S.pudlak_con_lower_bound, S.con_proofs_superpolylog,
   S.pudlak_con_superpolynomial_in_sentence_size,
   fun ProvExt Qe hExt p => S.godel_pudlak_speedup_poly ProvExt Qe hExt p,
   S.poly_second_incompleteness⟩

/-- **Concrete consistency tower `T ⊊_p T + ∀x Con_T(x)`** for the binary-numeral reflection
calculus: the extension proves every `Con_T(n)` in length `2500 * (bitLen n + 1)`, the extension
is consistent, `T` needs proofs of length `Ω(n)`, `T` does not prove `∀x Con_T(x)`, and `T` does
not polynomially simulate the extension on the finite consistency sentences. -/
theorem reflProof_consistency_tower :
    (∀ n : Nat, ReflPlusConProvLe (reflConSent n) (2500 * (bitLen n + 1)))
    ∧ (∀ m : Nat, IsEmpty (ReflProofPlusCon .bot m))
    ∧ (∃ C N₀ : Nat, 1 ≤ C ∧ ∀ n m : Nat, N₀ ≤ n →
        reflProofSystem.ProvLe (reflProofSystem.conSent n) m → n ≤ C * m)
    ∧ (∀ m : Nat, IsEmpty (ReflProof reflAllConSent m))
    ∧ (¬ ∃ p : PolyBound, ∀ n m : Nat,
        ReflPlusConProvLe (reflConSent n) m → ReflProvLe (reflConSent n) (p.eval m)) :=
  ⟨reflPlusCon_proves_con_short, reflProofPlusCon_consistent,
   pudlak_finite_incompleteness_lb reflProofSystem, reflProof_second_incompleteness,
   reflProof_no_poly_simulation_of_con⟩

/-- **Explicit hard instances:** for every polynomial `p` there is an `n` such that `Con_T(n)`
has a proof of length `2500 * (bitLen n + 1)` in `T + ∀x Con_T(x)`, while every `T`-proof of it
is longer than `p` of that length. -/
theorem reflProof_explicit_speedup_witness (p : PolyBound) :
    ∃ n : Nat, ReflPlusConProvLe (reflConSent n) (2500 * (bitLen n + 1)) ∧
      ∀ m : Nat, ReflProvLe (reflConSent n) m → p.eval (2500 * (bitLen n + 1)) < m := by
  obtain ⟨n, hE, hLB⟩ := reflProof_godel_pudlak_exponential_speedup p
  refine ⟨n, hE, fun m ⟨m', hm', ⟨π⟩⟩ => ?_⟩
  exact Nat.lt_of_lt_of_le (hLB m' π).1 hm'

/-! ## Section 2: Consistency Extensions of Propositional Proof Relations -/

section ConsistencyExtensions

variable {L : PropLanguage}

/-- The extension `P + Con_Q`: proofs of `P`, together with the consistency formulas of `Q`, each
provable outright with proof length equal to its size. -/
def addCon {Q : ProofRel L} (P : ProofRel L) (C : ConData Q) : ProofRel L where
  Proves := fun φ n => P.Proves φ n ∨ ∃ a : Nat, C.con a = φ ∧ L.size φ ≤ n
  mono := fun h hφ => hφ.imp (P.mono h) fun ⟨a, he, hs⟩ => ⟨a, he, Nat.le_trans hs h⟩

/-- `P + Con_Q` is sound when `P` and `Q` are sound. -/
theorem addCon_isSound {P Q : ProofRel L} (C : ConData Q) (hP : P.IsSound) (hQ : Q.IsSound) :
    (addCon P C).IsSound := by
  rintro φ n (h | ⟨a, rfl, _⟩)
  · exact hP φ n h
  · exact con_taut_of_sound C hQ a

/-- `P + Con_Q` is complete when `P` is complete. -/
theorem addCon_isComplete {P Q : ProofRel L} (C : ConData Q) (hP : P.IsComplete) :
    (addCon P C).IsComplete :=
  fun φ hφ => (hP φ hφ).imp fun _ h => Or.inl h

/-- `n ≤ 1 * (s + n + 1) ^ 1`. -/
private theorem le_linear (s n : Nat) : n ≤ 1 * (s + n + 1) ^ 1 := by
  simp only [Nat.pow_one, Nat.one_mul]; omega

/-- `P + Con_Q` simulates `P`. -/
theorem simulates_addCon_base {Q : ProofRel L} (P : ProofRel L) (C : ConData Q) :
    Simulates (addCon P C) P :=
  ⟨1, 1, fun _ n h => (addCon P C).mono (le_linear _ n) (Or.inl h)⟩

/-- `P + Con_Q` proves the consistency statements of `Q` polynomially. -/
theorem polyProvesCon_addCon {Q : ProofRel L} (P : ProofRel L) (C : ConData Q) :
    PolyProvesCon (addCon P C) C :=
  ⟨C.sizeC, C.sizeK, fun n => Or.inr ⟨n, rfl, C.con_size_le n⟩⟩

/-- Consistency formulas are *size-faithful* when `Con_Q(n)` has size at least `n`, as for any
encoding that mentions a proof of length `n`. -/
def ConSizeFaithful {Q : ProofRel L} (C : ConData Q) : Prop :=
  ∀ n : Nat, n ≤ L.size (C.con n)

/-- A prover that simulates `P + Con_Q` simulates `P` and proves `Con_Q` polynomially. -/
theorem simulates_addCon_imp {Q : ProofRel L} {S P : ProofRel L} {C : ConData Q}
    (h : Simulates S (addCon P C)) : Simulates S P ∧ PolyProvesCon S C :=
  ⟨simulates_trans h (simulates_addCon_base P C),
   PolyProvesCon.of_simulates h (polyProvesCon_addCon P C)⟩

/-- **Simulation of a consistency extension:** for size-faithful consistency formulas, `S`
simulates `P + Con_Q` exactly when it simulates `P` and proves `Con_Q` polynomially. -/
theorem simulates_addCon_iff {Q : ProofRel L} (S P : ProofRel L) (C : ConData Q)
    (hC : ConSizeFaithful C) :
    Simulates S (addCon P C) ↔ Simulates S P ∧ PolyProvesCon S C := by
  refine ⟨simulates_addCon_imp, ?_⟩
  rintro ⟨⟨c, k, hsim⟩, ⟨cq, kq, hq⟩⟩
  refine ⟨c + cq, k + kq, fun φ n hφ => ?_⟩
  have hX : 1 ≤ L.size φ + n + 1 := by omega
  rcases hφ with h | ⟨a, rfl, _⟩
  · refine S.mono ?_ (hsim _ n h)
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX (by omega))
  · have ha : a + 1 ≤ L.size (C.con a) + n + 1 := by
      have h1 := hC a
      omega
    refine S.mono ?_ (hq a)
    calc cq * (a + 1) ^ kq
        ≤ cq * (L.size (C.con a) + n + 1) ^ kq := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
      _ ≤ (c + cq) * (L.size (C.con a) + n + 1) ^ (k + kq) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- A relation that simulates its own consistency extension proves the consistency statements
polynomially; for size-faithful formulas the converse holds as well. -/
theorem simulates_addCon_self_imp {Q : ProofRel L} {P : ProofRel L} {C : ConData Q}
    (h : Simulates P (addCon P C)) : PolyProvesCon P C :=
  (simulates_addCon_imp h).2

/-- For size-faithful consistency formulas, `P` simulates `P + Con_Q` exactly when it proves
`Con_Q` polynomially. -/
theorem simulates_addCon_self_iff {Q : ProofRel L} (P : ProofRel L) (C : ConData Q)
    (hC : ConSizeFaithful C) : Simulates P (addCon P C) ↔ PolyProvesCon P C :=
  ⟨simulates_addCon_self_imp, fun h =>
    (simulates_addCon_iff P P C hC).mpr ⟨simulates_refl P, h⟩⟩

/-- **Strict consistency extension (`P ⊊_p P + Con_Q`):** if `P` lacks polynomial proofs of
`Con_Q`, then `P + Con_Q` is strictly above `P` in the simulation preorder. -/
theorem addCon_strict {Q : ProofRel L} {P : ProofRel L} {C : ConData Q}
    (h : ¬ PolyProvesCon P C) : Simulates (addCon P C) P ∧ ¬ Simulates P (addCon P C) :=
  ⟨simulates_addCon_base P C, fun hs => h (simulates_addCon_self_imp hs)⟩

/-- Failure of polynomial consistency proofs means superpolynomial lower bounds: for every
polynomial `c * (n + 1) ^ k` some `Con_Q(n)` has no proof within that bound. -/
theorem superpoly_of_not_polyProvesCon {P Q : ProofRel L} {C : ConData Q}
    (h : ¬ PolyProvesCon P C) (c k : Nat) : ∃ n : Nat, ¬ P.Proves (C.con n) (c * (n + 1) ^ k) :=
  Classical.byContradiction fun hne =>
    h ⟨c, k, fun n => Classical.byContradiction fun hp => hne ⟨n, hp⟩⟩

/-- A consistency scheme assigns consistency data to every proof relation of the language. -/
abbrev ConScheme (L : PropLanguage) : Type := (P : ProofRel L) → ConData P

/-- The consistency tower over a scheme `Cs`: `P₀ = P` and `P_{i+1} = P_i + Con_{P_i}`. -/
def iterCon (Cs : ConScheme L) (P : ProofRel L) : Nat → ProofRel L
  | 0 => P
  | i + 1 => addCon (iterCon Cs P i) (Cs (iterCon Cs P i))

/-- Each level of the consistency tower simulates the previous one. -/
theorem iterCon_succ_simulates (Cs : ConScheme L) (P : ProofRel L) (i : Nat) :
    Simulates (iterCon Cs P (i + 1)) (iterCon Cs P i) :=
  simulates_addCon_base _ _

/-- Higher levels of the consistency tower simulate lower levels. -/
theorem iterCon_mono (Cs : ConScheme L) (P : ProofRel L) {i j : Nat} (h : i ≤ j) :
    Simulates (iterCon Cs P j) (iterCon Cs P i) := by
  induction h with
  | refl => exact simulates_refl _
  | step _ ih => exact simulates_trans (iterCon_succ_simulates Cs P _) ih

/-- Every level of the consistency tower over a sound relation is sound. -/
theorem iterCon_isSound (Cs : ConScheme L) {P : ProofRel L} (hP : P.IsSound) :
    ∀ i : Nat, (iterCon Cs P i).IsSound
  | 0 => hP
  | i + 1 => addCon_isSound _ (iterCon_isSound Cs hP i) (iterCon_isSound Cs hP i)

/-- Every level of the consistency tower over a complete relation is complete. -/
theorem iterCon_isComplete (Cs : ConScheme L) {P : ProofRel L} (hP : P.IsComplete) :
    ∀ i : Nat, (iterCon Cs P i).IsComplete
  | 0 => hP
  | i + 1 => addCon_isComplete _ (iterCon_isComplete Cs hP i)

/-- Each level proves the consistency statements of all strictly lower levels polynomially. -/
theorem iterCon_polyProvesCon_lower (Cs : ConScheme L) (P : ProofRel L) {i j : Nat} (h : i < j) :
    PolyProvesCon (iterCon Cs P j) (Cs (iterCon Cs P i)) :=
  PolyProvesCon.of_simulates (iterCon_mono Cs P h) (polyProvesCon_addCon _ _)

/-- **Strict consistency tower:** if no level proves its own consistency statements
polynomially, then no level simulates any strictly higher level. -/
theorem iterCon_strict_hierarchy (Cs : ConScheme L) (P : ProofRel L)
    (h : ∀ i : Nat, ¬ PolyProvesCon (iterCon Cs P i) (Cs (iterCon Cs P i))) {i j : Nat}
    (hij : i < j) : ¬ Simulates (iterCon Cs P i) (iterCon Cs P j) := fun hs =>
  h i (simulates_addCon_self_imp (simulates_trans hs (iterCon_mono Cs P hij)))

end ConsistencyExtensions

/-! ## Section 3: The Krajíček–Pudlák Consistency Criterion for `CON` -/

/-- **Interface for the consistency criterion.** A class `Prv` of provers and a class `Adm` of
proof relations to be simulated, with a reflection scheme `Rs` and a consistency scheme `Cs`,
such that every prover
* instantiates every reflection principle (`inst`, the Krajíček–Pudlák instantiation property),
* reflects its own simulations (`reflects`),
* specializes reflection principles to consistency statements (`conOfRef`), and
* recovers the reflection principle of each admissible `P` from the consistency statements of an
  admissible auxiliary relation `P'` (`refOfCon`; classically `P'` derives a contradiction from
  any `P`-proof of a false formula together with a falsifying assignment). -/
structure ConsistencyCriterionData (L : PropLanguage) where
  -- The admissible provers.
  Prv : ProofRel L → Prop
  -- The admissible relations to be simulated.
  Adm : ProofRel L → Prop
  -- The reflection scheme.
  Rs : RefScheme L
  -- The consistency scheme.
  Cs : ConScheme L
  -- Krajíček–Pudlák instantiation for every prover.
  inst : ∀ U P : ProofRel L, Prv U → Instantiates U (Rs P)
  -- Every prover reflects its simulations.
  reflects : ∀ U : ProofRel L, Prv U → ReflectsSimulations Rs U
  -- Every prover specializes reflection to consistency.
  conOfRef : ∀ U P : ProofRel L, Prv U → ConFromRef U (Rs P) (Cs P)
  -- Reflection of an admissible relation from consistency of an admissible auxiliary relation.
  refOfCon : ∀ U P : ProofRel L, Prv U → Adm P →
    ∃ P' : ProofRel L, Adm P' ∧ (PolyProvesCon U (Cs P') → PolyProvesRef U (Rs P))

/-- A prover is *universal for finite consistency* when it has polynomial-size proofs of the
consistency statements of every admissible relation. -/
def UniversalForConsistency {L : PropLanguage} (D : ConsistencyCriterionData L)
    (U : ProofRel L) : Prop :=
  ∀ P : ProofRel L, D.Adm P → PolyProvesCon U (D.Cs P)

/-- An optimal prover is universal for finite consistency. -/
theorem universalForConsistency_of_optimal {L : PropLanguage} (D : ConsistencyCriterionData L)
    {U : ProofRel L} (hU : D.Prv U) (hopt : OptimalIn D.Adm U) : UniversalForConsistency D U :=
  fun P hP => (D.reflects U hU P (hopt P hP)).toCon (D.conOfRef U P hU)

/-- A prover that is universal for finite consistency is optimal. -/
theorem optimal_of_universalForConsistency {L : PropLanguage} (D : ConsistencyCriterionData L)
    {U : ProofRel L} (hU : D.Prv U) (huniv : UniversalForConsistency D U) : OptimalIn D.Adm U :=
  fun P hP =>
    let ⟨P', hP', himp⟩ := D.refOfCon U P hU hP
    simulates_of_polyProvesRef (himp (huniv P' hP')) (D.inst U P hU)

/-- **Krajíček–Pudlák consistency criterion:** a prover is optimal exactly when it is universal
for finite consistency. -/
theorem optimal_iff_universalForConsistency {L : PropLanguage} (D : ConsistencyCriterionData L)
    {U : ProofRel L} (hU : D.Prv U) : OptimalIn D.Adm U ↔ UniversalForConsistency D U :=
  ⟨universalForConsistency_of_optimal D hU, optimal_of_universalForConsistency D hU⟩

/-- **Optimal provers exist exactly when universal consistency provers exist.** -/
theorem optimal_iff_universal_finite_consistency {L : PropLanguage}
    (D : ConsistencyCriterionData L) :
    (∃ U : ProofRel L, D.Prv U ∧ OptimalIn D.Adm U) ↔
      ∃ U : ProofRel L, D.Prv U ∧ UniversalForConsistency D U :=
  ⟨fun ⟨U, hU, h⟩ => ⟨U, hU, universalForConsistency_of_optimal D hU h⟩,
   fun ⟨U, hU, h⟩ => ⟨U, hU, optimal_of_universalForConsistency D hU h⟩⟩

/-- In the semantic model, the auxiliary relation whose only theorem is `falsum`, provable with
budget `n` exactly when `P` has a proof of length `≤ n` of a false formula of size `≤ n`. -/
def semAux (P : ProofRel semLang) : ProofRel semLang where
  Proves := fun ψ n => ψ = (False, 0) ∧ ∃ φ : Prop × Nat, φ.2 ≤ n ∧ P.Proves φ n ∧ ¬ φ.1
  mono := fun h ⟨he, φ, hs, hp, hf⟩ => ⟨he, φ, Nat.le_trans hs h, P.mono h hp, hf⟩

/-- The auxiliary relation of a sound relation is sound. -/
theorem semAux_isSound {P : ProofRel semLang} (hP : P.IsSound) : (semAux P).IsSound :=
  fun _ _ ⟨_, φ, _, hp, hf⟩ => absurd (hP φ _ hp) hf

/-- **The interface is satisfiable:** in the semantic model, with the truth prover as the only
prover and the sound relations as the admissible class. -/
def semConsistencyCriterion : ConsistencyCriterionData semLang where
  Prv := fun U => U = truthRel
  Adm := fun P => P.IsSound
  Rs := semRef
  Cs := semCon
  inst := fun U P hU => hU ▸ truthRel_instantiates P
  reflects := fun U hU P hsim => by
    subst hU
    obtain ⟨c, k, h⟩ := hsim
    exact ⟨0, 0, fun n m φ _ hp => h φ n hp⟩
  conOfRef := fun U P hU => by
    subst hU
    exact ⟨0, 0, fun n a href hp => href (False, 0) (Nat.le_refl 0) hp⟩
  refOfCon := fun U P hU hP => by
    subst hU
    refine ⟨semAux P, semAux_isSound hP, fun ⟨_, _, hcon⟩ => ⟨0, 0, fun n m φ hφ hp => ?_⟩⟩
    exact Classical.byContradiction fun hf =>
      hcon (n + m) ⟨rfl, φ, by change φ.2 ≤ m at hφ; omega, P.mono (by omega) hp, hf⟩

/-- In the semantic model the truth prover is universal for finite consistency, hence optimal
among sound relations through the consistency criterion. -/
theorem sem_truthRel_universal_and_optimal :
    UniversalForConsistency semConsistencyCriterion truthRel ∧
      OptimalIn (fun P : ProofRel semLang => P.IsSound) truthRel :=
  ⟨universalForConsistency_of_optimal semConsistencyCriterion rfl truthRel_optimal_among_sound,
   truthRel_optimal_among_sound⟩

/-- **Cook–Reckhow form of the criterion:** for any consistency-criterion interface over binary
words whose provers and admissible relations are exactly the verifier proof relations, an optimal
Cook–Reckhow proof system exists exactly when some verifier has polynomial-size proofs of the
consistency statements of every verifier. -/
theorem existsOptimal_iff_universal_finite_consistency (D : ConsistencyCriterionData wordLang)
    (hPrv : ∀ Q : ProofRel wordLang, D.Prv Q ↔ VerifierAdm Q)
    (hAdm : ∀ Q : ProofRel wordLang, D.Adm Q ↔ VerifierAdm Q) :
    ExistsOptimal ↔
      ∃ U : CookReckhowVerifier, ∀ V : CookReckhowVerifier,
        PolyProvesCon (ofVerifier U) (D.Cs (ofVerifier V)) := by
  have hOpt : ∀ U : CookReckhowVerifier,
      IsOptimalProofSystem U ↔ OptimalIn D.Adm (ofVerifier U) := fun U =>
    (isOptimalProofSystem_iff_optimalIn U).trans
      ⟨fun h Q hQ => h Q ((hAdm Q).mp hQ), fun h Q hQ => h Q ((hAdm Q).mpr hQ)⟩
  have hPrvU : ∀ U : CookReckhowVerifier, D.Prv (ofVerifier U) :=
    fun U => (hPrv _).mpr ⟨U, rfl⟩
  constructor
  · rintro ⟨U, hU⟩
    have huniv := universalForConsistency_of_optimal D (hPrvU U) ((hOpt U).mp hU)
    exact ⟨U, fun V => huniv _ ((hAdm _).mpr ⟨V, rfl⟩)⟩
  · rintro ⟨U, hU⟩
    refine ⟨U, (hOpt U).mpr (optimal_of_universalForConsistency D (hPrvU U) ?_)⟩
    intro P hP
    obtain ⟨V, rfl⟩ := (hAdm P).mp hP
    exact hU V

/-- **`CON` as unboundedness of finite consistency:** under the Cook–Reckhow interface, `CON`
holds exactly when no single proof system has polynomial-size proofs of the consistency
statements of every proof system. -/
theorem con_iff_no_universal_finite_consistency (D : ConsistencyCriterionData wordLang)
    (hPrv : ∀ Q : ProofRel wordLang, D.Prv Q ↔ VerifierAdm Q)
    (hAdm : ∀ Q : ProofRel wordLang, D.Adm Q ↔ VerifierAdm Q) :
    ConjCON ↔
      ¬ ∃ U : CookReckhowVerifier, ∀ V : CookReckhowVerifier,
        PolyProvesCon (ofVerifier U) (D.Cs (ofVerifier V)) :=
  not_congr (existsOptimal_iff_universal_finite_consistency D hPrv hAdm)

/-! ## Section 4: Complete Disjoint `NP` Pairs and Canonical Pairs `(SAT*, REF_V)` -/

/-- Every complete disjoint `NP` pair is `≤_m^pp`-equivalent to the canonical pair of some
Cook–Reckhow verifier (by the GSSZ representation theorem and completeness). -/
theorem complete_disjNP_equiv_canonicalPair {P : DisjNPPair} (hP : IsCompleteDisjNPPair P) :
    ∃ V : CookReckhowVerifier, DisjNPEquiv P (canonicalPair V) ∧
      IsCompleteDisjNPPair (canonicalPair V) := by
  obtain ⟨V, hPV, _⟩ := gssz_canonicalPair_exists P
  exact ⟨V, ⟨hPV, hP _⟩, fun Q => disjNPReduces_trans (hP Q) hPV⟩

/-- **Complete disjoint `NP` pairs are canonical:** a complete disjoint `NP` pair exists exactly
when the canonical pair `(SAT*, REF_V)` of some Cook–Reckhow verifier is complete. -/
theorem disj_complete_iff_universal_ref_pair :
    ExistsCompleteDisjNP ↔ ∃ V : CookReckhowVerifier, IsCompleteDisjNPPair (canonicalPair V) :=
  ⟨fun ⟨_, hP⟩ => let ⟨V, _, hV⟩ := complete_disjNP_equiv_canonicalPair hP; ⟨V, hV⟩,
   fun ⟨V, hV⟩ => ⟨canonicalPair V, hV⟩⟩

/-- `DISJ` holds exactly when no canonical pair is complete. -/
theorem conjDISJ_iff_no_complete_canonicalPair :
    ConjDISJ ↔ ∀ V : CookReckhowVerifier, ¬ IsCompleteDisjNPPair (canonicalPair V) :=
  ⟨fun h V hV => h ⟨canonicalPair V, hV⟩,
   fun h hex => let ⟨V, hV⟩ := disj_complete_iff_universal_ref_pair.mp hex; h V hV⟩

/-- **Razborov:** the canonical pair of an optimal proof system is complete. -/
theorem optimal_canonicalPair_complete {U : CookReckhowVerifier} (hU : IsOptimalProofSystem U) :
    IsCompleteDisjNPPair (canonicalPair U) :=
  fun Q => optimal_proofSystem_implies_complete_for_all_disjNP hU Q

/-- Under `DISJ`, no Cook–Reckhow proof system is optimal, and in particular every canonical pair
fails to be complete. -/
theorem conjDISJ_canonical_consequences (h : ConjDISJ) (U : CookReckhowVerifier) :
    ¬ IsCompleteDisjNPPair (canonicalPair U) ∧ ¬ IsOptimalProofSystem U :=
  ⟨conjDISJ_iff_no_complete_canonicalPair.mp h U,
   fun hU => conjDISJ_iff_no_complete_canonicalPair.mp h U (optimal_canonicalPair_complete hU)⟩

end PNP.PudlakFiniteConsistencyTower
