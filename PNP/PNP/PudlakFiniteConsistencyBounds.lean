import PNP.CanonicalPairsAndOptimalSystems
import PNP.PudlakFinitisticConsistencyBounds

/-!
# Finite Consistency Bounds, Consistency Speedups, and Polynomially Bounded Proof Systems

This module connects Pudlák's finite consistency lower bounds (`PNP.PudlakFinitisticConsistencyBounds`)
and the Cook–Reckhow / canonical-pair theory (`PNP.CanonicalPairsAndOptimalSystems`):

1. **Finite consistency is not polynomially provable (`conSent_not_polyBounded`):** for every
   consistent finitistic proof system `S`, the finite consistency sentences `Con_S(n)` (of size
   `O(log n)`) admit no proofs of size polynomial in their own length.
2. **No polynomial simulation of consistency extensions
   (`no_poly_simulation_of_consistency_extension`):** any extension proving `Con_S(n)` in length
   `O(log n)` cannot be polynomially simulated by `S` on these sentences; concretely, the reflection
   calculus does not polynomially simulate `T + ∀x Con_T(x)` (`reflProof_no_poly_simulation_of_con`).
3. **Finite Gödel second incompleteness (`finite_second_incompleteness`):** no consistent
   finitistic system proves its own universal consistency statement in any length.
4. **Polynomially bounded proof systems collapse `NP` and `coNP`
   (`polyBounded_proofSystem_implies_np_closed_under_complement`):** a Cook–Reckhow verifier with
   polynomial-size proofs puts every complement of an `NP` language into `NP`; consequently every
   disjoint `NP` pair, and in particular every canonical pair, becomes `NP ∩ coNP`-separable.
-/

set_option autoImplicit false

namespace PNP.PudlakFiniteConsistencyBounds

open PNP.PV1BoundedArithmetic (PolyBound bitLen)
open PNP.PudlakFinitisticConsistencyBounds
open PNP.SATCertificate (satWord)
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice (fstWord isPairWord)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge
open PNP.DisjointNPPairsCore (DisjNPPair IsSeparableInNPcoNP)
open PNP.CanonicalPairsAndOptimalSystems (canonicalPair canonSAT inBM_NP_canonSAT)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Finite Consistency Has No Polynomial-Size Proofs -/

/-- **Pudlák:** for every consistent finitistic proof system `S` there is no polynomial envelope
`p` such that each `Con_S(n)` has an `S`-proof of length at most `p (|Con_S(n)|)`. -/
theorem conSent_not_polyBounded (S : FinitisticProofSystem) :
    ¬ ∃ p : PolyBound, ∀ n : Nat, S.ProvLe (S.conSent n) (p.eval (S.formLen (S.conSent n))) := by
  rintro ⟨p, hp⟩
  obtain ⟨n, hn⟩ := pudlak_con_n_exponential_in_sentence_size S p
  exact lt_irrefl _ (hn _ (hp n))

/-- **Pudlák linear lower bound:** proofs of `Con_S(n)` have length `Ω(n)`. -/
theorem pudlak_finite_incompleteness_lb (S : FinitisticProofSystem) :
    ∃ C N₀ : Nat, 1 ≤ C ∧ ∀ n m : Nat, N₀ ≤ n → S.ProvLe (S.conSent n) m → n ≤ C * m := by
  obtain ⟨C, N₀, hC, hLB, _⟩ := pudlak_con_n_length_lower_bound S
  exact ⟨C, N₀, hC, hLB⟩

/-- **Finite Gödel second incompleteness:** no consistent finitistic system proves its own
universal consistency statement in any length. -/
theorem finite_second_incompleteness (S : FinitisticProofSystem) (L : Nat) :
    ¬ S.ProvLe S.allCon L :=
  godel_second_incompleteness_from_pudlak S L

/-! ## Section 2: Consistency Extensions Are Not Polynomially Simulated -/

/-- **Consistency speedup:** if an extension proves every `Con_S(n)` in logarithmic length, then `S`
cannot polynomially simulate the extension on the finite consistency sentences. -/
theorem no_poly_simulation_of_consistency_extension (S : FinitisticProofSystem)
    (ProvExt : S.Form → Nat → Prop) (C' : Nat)
    (hExt : ∀ n : Nat, ProvExt (S.conSent n) (C' * (bitLen n + 1))) :
    ¬ ∃ p : PolyBound, ∀ n m : Nat, ProvExt (S.conSent n) m → S.ProvLe (S.conSent n) (p.eval m) := by
  rintro ⟨p, hsim⟩
  obtain ⟨n, hE, hLB⟩ := godel_pudlak_exponential_speedup S ProvExt C' hExt p
  exact lt_irrefl _ (hLB _ (hsim n _ hE)).1

/-- **Concrete consistency speedup:** the reflection calculus does not polynomially simulate its
extension by the universal consistency axiom on the finite consistency sentences. -/
theorem reflProof_no_poly_simulation_of_con :
    ¬ ∃ p : PolyBound, ∀ n m : Nat,
      ReflPlusConProvLe (reflConSent n) m → ReflProvLe (reflConSent n) (p.eval m) := by
  rintro ⟨p, hsim⟩
  obtain ⟨n, hE, hLB⟩ := reflProof_godel_pudlak_exponential_speedup p
  obtain ⟨m', hm', ⟨π⟩⟩ := hsim n _ hE
  have := (hLB m' π).1
  omega

/-- The extension `T + ∀x Con_T(x)` proves every `Con_T(n)` in logarithmic length. -/
theorem reflPlusCon_proves_con_short (n : Nat) :
    ReflPlusConProvLe (reflConSent n) (2500 * (bitLen n + 1)) :=
  t_plus_con_proves_con_n_in_log_length n

/-! ## Section 3: Polynomially Bounded Proof Systems and `NP = coNP` -/

private theorem core_isPairWord' : CorePolyTimeFn (fun u : Word => [isPairWord u]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord

/-- A Cook–Reckhow verifier with polynomial-size proofs puts `coSatWord` into `NP`. -/
theorem polyBounded_implies_inBM_NP_coSat {V : CookReckhowVerifier} (hV : PolyBoundedProofs V) :
    UniversalMachineNKt.InBM_NP coSatWord :=
  (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP _).mpr
    (inNP_coSatWord_iff_exists_polyBounded_verifier.mpr ⟨V, hV⟩)

/-- **Cook–Reckhow:** a polynomially bounded proof system puts the complement of every `NP`
language into `NP`. -/
theorem polyBounded_proofSystem_implies_np_closed_under_complement {V : CookReckhowVerifier}
    (hV : PolyBoundedProofs V) (L : Word → Bool) (hL : UniversalMachineNKt.InBM_NP L) :
    UniversalMachineNKt.InBM_NP (fun x => !L x) := by
  obtain ⟨f, hf, hc⟩ := inBM_NP_cookLevin_reduction hL
  exact inBM_NP_of_corePolyTimeReduces f hf (fun x => by rw [hc x]; rfl)
    (polyBounded_implies_inBM_NP_coSat hV)

/-- A polynomially bounded proof system makes every disjoint `NP` pair `NP ∩ coNP`-separable. -/
theorem polyBounded_implies_all_disjNP_npconp_separable {V : CookReckhowVerifier}
    (hV : PolyBoundedProofs V) (P : DisjNPPair) : IsSeparableInNPcoNP P :=
  PNP.DisjointNPPairsCore.np_eq_conp_implies_all_disjNP_np_conp_separable
    (polyBounded_proofSystem_implies_np_closed_under_complement hV) P

/-- A polynomially bounded proof system makes every canonical pair `NP ∩ coNP`-separable, with
`canonSAT` itself as separator. -/
theorem polyBounded_implies_canonicalPair_npconp_separable {V : CookReckhowVerifier}
    (hV : PolyBoundedProofs V) (U : CookReckhowVerifier) :
    IsSeparableInNPcoNP (canonicalPair U) := by
  refine ⟨canonSAT, inBM_NP_canonSAT, ?_, PNP.DisjointNPPairsCore.separates_self _⟩
  refine inBM_NP_of_corePolyTimeReduces (fun z => if isPairWord z then fstWord z else [])
    (core_iteBool core_isPairWord' core_fst (core_const [])) (fun z => ?_)
    (polyBounded_implies_inBM_NP_coSat hV)
  cases h : isPairWord z
  · simp only [canonSAT, h, Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [canonSAT, h, Bool.true_and, ↓reduceIte, coSatWord]

end PNP.PudlakFiniteConsistencyBounds
