/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GrigorievPositivstellensatzAndCharSep
import PNP.AlgebraicProofSpaceTradeoffAtlas
import PNP.AlekhnovichRazborovExpanderPC
import PNP.GrigorievKnapsackSoSLowerBound

/-!
# Atlas: Grigoriev's Algebraic and Semi-Algebraic Lower Bounds for Tseitin Tautologies

This capstone collects the Tseitin results of `GrigorievTseitinFourierCosetCore`,
`GrigorievLinearNSAndPCLowerBound`, and `GrigorievPositivstellensatzAndCharSep`, and places them
next to published companion results on algebraic proof complexity.

1. **Encodings (`tseitin_encodings_pillar`).** Over every field with `2 ≠ 0` the `{±1}` and
   `{0,1}` Tseitin systems are exchanged by degree-preserving substitutions, and both are
   unsatisfiable for odd total charge.
2. **Degree lower bounds on expanders (`tseitin_degree_lower_bounds_pillar`).** Under
   `GrigorievHyp G E d` (connectivity, middle-range edge expansion `E > 2d`) with vertex degrees
   `≤ d`, Nullstellensatz, Polynomial Calculus, and (over ordered fields) Positivstellensatz
   refutations of every encoding have degree `> d`.
3. **Explicit expanders (`tseitin_explicit_expander_pillar`).** On
   `simpleGraphToTseitin (explicitMGTGraph n)` with `n ≥ 4200`, every `NS_F`, `PC_F`, and `PCR_F`
   refutation (`2 ≠ 0` in `F`) and every Positivstellensatz refutation over `ℚ` has degree
   `> n / 200`, `PCR_F` refutations have `2^{Ω(n)}` monomials, and `NS_{𝔽₂}` refutes the same CNF
   in degree `≤ 22`.
4. **Companion results (`tseitin_algebraic_companions_pillar`).** The published `PCR_{𝔽₂}` versus
   `PCR_{𝔽₃}` incomparability and all-field `2^{Ω(n)}` `PCR` lower bound on boundary expanders,
   Grigoriev's knapsack sum-of-squares lower bound, and the blackboard `NS`/`PCR` space simulation
   foundations.

The theorem `grigoriev_tseitin_algebraic_atlas` bundles all four pillars.

## References

- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  FOCS 1998, 648–652.
- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2), 613–622.
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps between
  degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci. 62(2),
  267–289.
- Michael Alekhnovich and Alexander A. Razborov (2001), *Lower bounds for polynomial calculus:
  non-binomial case*, FOCS 2001, 290–299.
-/

namespace PNP.GrigorievTseitinAlgebraicAtlas

open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge tseitinCNF)
open PNP.AlgebraicProofCore (polyDeg clausePoly AlgNSRefutation PCProof PCRProof)
open PNP.GrigorievTseitinFourierCosetCore
open PNP.GrigorievLinearNSAndPCLowerBound
open PNP.GrigorievPositivstellensatzAndCharSep

/-- **Pillar 1: Tseitin encodings.** Over every field with `2 ≠ 0`, `y ↦ 1 - 2x` and
`x ↦ (1 - y) / 2` are mutually inverse and degree-preserving, they exchange the Fourier and
Boolean vertex equations, and both Tseitin systems are unsatisfiable for odd total charge. -/
theorem tseitin_encodings_pillar :
    ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (G : TseitinGraph) (χ : Fin G.numV → Bool),
      ((toFourierHom F G.numE).comp (toBoolHom F G.numE) = AlgHom.id F _) ∧
      (∀ p : MvPolynomial (Fin G.numE) F, (toBoolHom F G.numE p).totalDegree = p.totalDegree) ∧
      (∀ v, toBoolHom F G.numE (fourierVertexPoly F G χ v) = boolVertexPoly F G χ v) ∧
      (totalCharge G χ = true →
        (∀ y : Fin G.numE → F, ¬ ∀ f ∈ tseitinFourierSys F G χ, MvPolynomial.eval y f = 0) ∧
        (∀ x : Fin G.numE → F, (∀ e, x e ^ 2 - x e = 0) →
          ¬ ∀ f ∈ tseitinPolySys F G χ, MvPolynomial.eval x f = 0)) := by
  intro F _ h2 G χ
  exact ⟨toFourierHom_comp_toBoolHom h2 _, totalDegree_toBoolHom h2,
    toBoolHom_fourierVertexPoly G χ, fun hodd =>
      ⟨tseitinFourierSys_unsat h2 G χ hodd, fun x hx => tseitinPolySys_no_boolean_zero h2 G χ hodd x hx⟩⟩

/-- **Pillar 2: degree lower bounds on expanders.** Under `GrigorievHyp G E d` with all vertex
degrees `≤ d`: over every field with `2 ≠ 0`, `NS` and `PC` refutations of the `{±1}`, parity,
and CNF encodings have degree `> d`; over every ordered field, so do Positivstellensatz
refutations; and Grigoriev's functional is well defined. -/
theorem tseitin_degree_lower_bounds_pillar :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (G : TseitinGraph) (χ : Fin G.numV → Bool) (E d : Nat),
      GrigorievHyp G E d → (∀ v, (incEdges G v).length ≤ d) →
      (∀ π : FourierNSRefutation (tseitinFourierSys F G χ), d < π.deg) ∧
      (∀ π : AlgNSRefutation F (tseitinPolySys F G χ), d < π.deg) ∧
      (∀ π : AlgNSRefutation F ((tseitinCNF G χ).map (clausePoly F)), d < π.deg) ∧
      (∀ π : FourierPCProof (tseitinFourierSys F G χ), d < π.deg) ∧
      (∀ π : PCProof F (tseitinPolySys F G χ), d < π.deg) ∧
      (∀ π : PCProof F ((tseitinCNF G χ).map (clausePoly F)), d < π.deg) ∧
      (∀ π : PCRProof F (tseitinCNF G χ), d < π.deg)) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (G : TseitinGraph)
      (χ : Fin G.numV → Bool) (E d : Nat), GrigorievHyp G E d → (∀ v, (incEdges G v).length ≤ d) →
      (∀ π : PsatzRefutation F (fourierBools F G.numE) (tseitinFourierSys F G χ), d < π.deg) ∧
      (∀ π : PsatzRefutation F (boolBools F G.numE) (tseitinPolySys F G χ), d < π.deg) ∧
      (∀ π : PsatzRefutation F (boolBools F G.numE) ((tseitinCNF G χ).map (clausePoly F)),
        d < π.deg)) ∧
    (∀ (G : TseitinGraph) (χ : Fin G.numV → Bool) (E d : Nat), GrigorievHyp G E d →
      ∀ U W : Finset (Fin G.numV), U.card ≤ G.numV / 3 → W.card ≤ G.numV / 3 →
        cutVec G U = cutVec G W → U = W ∧ chargePar G χ U = chargePar G χ W) := by
  refine ⟨fun F _ h2 G χ E d hyp hΔ => ?_, fun F _ _ _ G χ E d hyp hΔ =>
    grigoriev_tseitin_sos_degree_lb hyp hΔ, fun G χ E d hyp =>
    (grigorievFunctional_well_defined (χ := χ) hyp).2.1⟩
  obtain ⟨h1, h2', h3⟩ := grigoriev_tseitin_ns_degree_lb (χ := χ) h2 hyp hΔ
  obtain ⟨h4, h5, h6, h7⟩ := grigoriev_tseitin_pc_degree_lb (χ := χ) h2 hyp hΔ
  exact ⟨h1, h2', h3, h4, h5, h6, h7⟩

/-- **Pillar 3: explicit expanders.** For `n ≥ 4200` and every odd charge `χ` on
`G = simpleGraphToTseitin (explicitMGTGraph n)`: `NS_F` and `PC_F` (`2 ≠ 0`) need degree
`> n / 200` on the `{±1}` and parity encodings, `PCR_F` refutations of the CNF need degree
`> n / 200` and `2 ^ (((n / 93 - 1) / 2 - 22)² / (176 n))` monomials, Positivstellensatz over
`ℚ` needs degree `> n / 200`, and `NS_{𝔽₂}` refutes the CNF in degree `≤ 22`. -/
theorem tseitin_explicit_expander_pillar (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → Bool)
    (hodd : totalCharge (explicitTseitinGraph n) χ = true) :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      (∀ π : FourierNSRefutation (tseitinFourierSys F (explicitTseitinGraph n) χ),
        n / 200 < π.deg) ∧
      (∀ π : AlgNSRefutation F (tseitinPolySys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
      (∀ π : FourierPCProof (tseitinFourierSys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
      (∀ π : PCProof F (tseitinPolySys F (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
      (∀ π : PCRProof F (tseitinCNF (explicitTseitinGraph n) χ),
        n / 200 < π.deg ∧ 2 ^ (((n / 93 - 1) / 2 - 22) ^ 2 / (176 * n)) ≤ π.size)) ∧
    (∀ π : PsatzRefutation ℚ (fourierBools ℚ (explicitTseitinGraph n).numE)
      (tseitinFourierSys ℚ (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
    (∀ π : PsatzRefutation ℚ (boolBools ℚ (explicitTseitinGraph n).numE)
      ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly ℚ)), n / 200 < π.deg) ∧
    (∃ π : AlgNSRefutation (ZMod 2)
      ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly (ZMod 2))), π.deg ≤ 22) := by
  refine ⟨fun F _ h2 => ?_, (grigoriev_explicit_tseitin_sos_degree_lb (F := ℚ) n hn χ hodd).1,
    (grigoriev_explicit_tseitin_sos_degree_lb (F := ℚ) n hn χ hodd).2.2,
    (ns_f2_not_simulated_by_sos_or_charNe2_pc n hn χ hodd).1⟩
  obtain ⟨h1, h2', h3, h4, h5⟩ := grigoriev_explicit_tseitin_degree_lb_linear h2 n hn χ hodd
  exact ⟨h1, h2', h3, h4, fun π => ⟨h5 π, grigoriev_explicit_tseitin_pcr_size_lb h2 n hn χ hodd π⟩⟩

/-- **Pillar 4: published companion results**, restated verbatim by type: `PCR_{𝔽₂}` versus
`PCR_{𝔽₃}` incomparability and the all-field `2^{Ω(n)}` `PCR` lower bound on boundary-expander
CNFs (`AlekhnovichRazborovExpanderPC`), Grigoriev's linear knapsack sum-of-squares lower bound
(`GrigorievKnapsackSoSLowerBound`), and the blackboard `NS`/`PCR` space simulation foundations
(`AlgebraicProofSpaceTradeoffAtlas`). -/
theorem tseitin_algebraic_companions_pillar :
    (type_of% @PNP.AlekhnovichRazborovExpanderPC.pcr_prime_field_incomparability) ∧
    (type_of% @PNP.AlekhnovichRazborovExpanderPC.universalExpanderKCNF_pcr_exp_lb_all_fields) ∧
    (type_of% @PNP.GrigorievKnapsackSoSLowerBound.grigoriev_knapsack_half_linear_sos_degree_lb) ∧
    (type_of% @PNP.AlgebraicProofSpaceTradeoffAtlas.blackboard_ns_pcr_simulation_foundations) :=
  ⟨PNP.AlekhnovichRazborovExpanderPC.pcr_prime_field_incomparability,
    PNP.AlekhnovichRazborovExpanderPC.universalExpanderKCNF_pcr_exp_lb_all_fields,
    PNP.GrigorievKnapsackSoSLowerBound.grigoriev_knapsack_half_linear_sos_degree_lb,
    PNP.AlgebraicProofSpaceTradeoffAtlas.blackboard_ns_pcr_simulation_foundations⟩

/-- **Grigoriev–Tseitin algebraic atlas (`grigoriev_tseitin_algebraic_atlas`).** The conjunction of
the four pillars: Tseitin encodings, degree lower bounds on expanders (`NS`, `PC`, `PCR`, and
Positivstellensatz), explicit-expander linear degree and exponential size bounds with the
`NS_{𝔽₂}` contrast, and the published companion results. -/
theorem grigoriev_tseitin_algebraic_atlas :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (G : TseitinGraph) (χ : Fin G.numV → Bool),
      totalCharge G χ = true →
        (∀ y : Fin G.numE → F, ¬ ∀ f ∈ tseitinFourierSys F G χ, MvPolynomial.eval y f = 0)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (G : TseitinGraph) (χ : Fin G.numV → Bool) (E d : Nat),
      GrigorievHyp G E d → (∀ v, (incEdges G v).length ≤ d) →
      (∀ π : AlgNSRefutation F (tseitinPolySys F G χ), d < π.deg) ∧
      (∀ π : PCProof F (tseitinPolySys F G χ), d < π.deg) ∧
      (∀ π : PCRProof F (tseitinCNF G χ), d < π.deg)) ∧
    (∀ n : Nat, 4200 ≤ n → ∀ χ : Fin (explicitTseitinGraph n).numV → Bool,
      totalCharge (explicitTseitinGraph n) χ = true →
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
        ∀ π : PCRProof F (tseitinCNF (explicitTseitinGraph n) χ),
          n / 200 < π.deg ∧ 2 ^ (((n / 93 - 1) / 2 - 22) ^ 2 / (176 * n)) ≤ π.size) ∧
      (∀ π : PsatzRefutation ℚ (boolBools ℚ (explicitTseitinGraph n).numE)
        ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly ℚ)), n / 200 < π.deg) ∧
      (∃ π : AlgNSRefutation (ZMod 2)
        ((tseitinCNF (explicitTseitinGraph n) χ).map (clausePoly (ZMod 2))), π.deg ≤ 22)) ∧
    (type_of% @tseitin_algebraic_companions_pillar) := by
  refine ⟨fun F _ h2 G χ hodd => ((tseitin_encodings_pillar F h2 G χ).2.2.2 hodd).1,
    fun F _ h2 G χ E d hyp hΔ => ?_, fun n hn χ hodd => ?_, tseitin_algebraic_companions_pillar⟩
  · obtain ⟨_, h2', _, _, h5, _, h7⟩ := tseitin_degree_lower_bounds_pillar.1 F h2 G χ E d hyp hΔ
    exact ⟨h2', h5, h7⟩
  · obtain ⟨hF, _, hQ, hZ⟩ := tseitin_explicit_expander_pillar n hn χ hodd
    exact ⟨fun F _ h2 => (hF F h2).2.2.2.2, hQ, hZ⟩

end PNP.GrigorievTseitinAlgebraicAtlas
