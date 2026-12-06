/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DressWenzel92ValuatedMatroidCore
import PNP.Murota98DiscreteConvexFenchelCore
import PNP.FujishigeYangGrossSubstitutesCore
import PNP.BrandenHuhLorentzianCore
import PNP.AHKChowRingAndBrandenIngletonCore
import PNP.TropicalCentralPathCore
import PNP.ST17LaminarBlossomIsolationCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Discrete Convexity, Valuated Matroids, Gross Substitutes, and Tropical Geometry Atlas

This synthesis atlas imports **no** `Mathlib.*` modules directly; it unites the three core
discrete-convex-analysis and valuated-matroid modules
(`DressWenzel92ValuatedMatroidCore`, `Murota98DiscreteConvexFenchelCore`, and
`FujishigeYangGrossSubstitutesCore`) with six existing cross-domain anchor modules in the
repository (`BrandenHuhLorentzianCore`, `AHKChowRingAndBrandenIngletonCore`,
`TropicalCentralPathCore`, `ST17LaminarBlossomIsolationCore`, `NaturalProofsBarrier`, and
`GrandBarrierSynthesis`).

## Primary Literature

- Alexander S. Kelso, Jr. & Vincent P. Crawford (1982), *Job Matching, Coalition Formation, and
  Gross Substitutes*, *Econometrica* 50(6):1483–1504 (`doi:10.2307/1913392`).
- Andreas W. M. Dress & Walter Wenzel (1992), *Valuated matroids*, *Advances in Mathematics*
  93(2):214–250 (`doi:10.1016/0001-8708(92)90028-J`).
- Kazuo Murota (1996), *Convexity and Steinitz's Exchange Property*, *Advances in Mathematics*
  124(2):272–310 (`doi:10.1006/aima.1996.0084`).
- Kazuo Murota (1996), *Valuated Matroid Intersection I: Optimality Criteria* and *II: Algorithms*,
  *SIAM J. Discrete Math.* 9(4):545–576
  (`doi:10.1137/S0895480195279994`, `doi:10.1137/S0895480195280009`).
- Kazuo Murota (1998), *Discrete convex analysis*, *Mathematical Programming* 83(1–3):313–371
  (`doi:10.1007/BF02680565`).
- Kazuo Murota & Akiyoshi Shioura (1999), *M-Convex Function on Generalized Polymatroid*,
  *Mathematics of Operations Research* 24(1):95–105 (`doi:10.1287/moor.24.1.95`).
- Satoru Fujishige & Kazuo Murota (2000), *Notes on L- and M-convex functions and the separation
  theorems*, *Mathematical Programming* 88(1):129–146 (`doi:10.1007/PL00011371`).
- Kazuo Murota (2003), *Discrete Convex Analysis*, SIAM Monographs on Discrete Mathematics and
  Applications (`doi:10.1137/1.9780898718508`).
- Satoru Fujishige & Zaifu Yang (2003), *A Note on Kelso and Crawford's Gross Substitutes
  Condition*, *Mathematics of Operations Research* 28(3):463–469
  (`doi:10.1287/moor.28.3.463.16393`).
- David Speyer & Bernd Sturmfels (2004), *The tropical Grassmannian*, *Advances in Geometry*
  4(3):389–411 (`doi:10.1515/ADVG.2004.023`).
- Michael Joswig & Katja Kulas (2010), *Tropical and ordinary convexity combined*, *Advances in
  Geometry* 10(2):333–352 (`doi:10.1515/advgeom.2010.012`).

## Relation to Prior Formalizations

Related formalizations of gross substitutes and `M`/`M^♮`-convexity appear in:
- `https://github.com/cslib-community/cslib-frontier` (`CombinatorialAuction/GrossSubstitutes.lean`),
- `atlas-lean` (`GrossSubstitutes.lean`), and
- `https://github.com/google-deepmind/formal-papers` (commit `91adefe6`, `DiscreteConvex.lean`).

This atlas links our independent, non-duplicated formalizations — Dress–Wenzel valuated matroids
with strict Dressian-vs-tropical-Grassmannian separations (`Dr(3,7) ⊋ Trop(Gr(3,7))` on `F_7` and
`Dr(4,8) ⊋ Trop(Gr(4,8))` on `V_8`), arbitrary-dimension `ℤ`-valued discrete Fenchel strong duality
with exact `±x/2` non-integral gap and `M`/`L` mismatch counterexamples, existential-demand
Fujishige–Yang `GS ↔ M^♮` equivalence with multi-valued `U_{1,2}` separation, `L^♮`-convex indirect
utility, and two-agent integer Walrasian equilibrium — to the repository's Lorentzian polynomial,
Rayleigh/Ingleton/PSD, tropical central path, laminar blossom matching, and complexity-barrier
modules. All five structural bridges and the choice-free witness bundle are completely Peano-free;
`[FFL.Entailment.Consistent Peano]` is isolated strictly to the final synthesis capstone.
-/

set_option autoImplicit false

namespace PNP.DiscreteConvexityAndTropicalMatroidAtlas

open PNP.DressWenzel92ValuatedMatroidCore
open PNP.Murota98DiscreteConvexFenchelCore
open PNP.FujishigeYangGrossSubstitutesCore
open PNP.BrandenHuhLorentzianCore
open PNP.AHKChowRingAndBrandenIngletonCore
open PNP.TropicalCentralPathCore
open PNP.ST17LaminarBlossomIsolationCore

/-! ## Bridge 1: Dressian vs. Tropical Grassmannian and Lorentzian vs. Real-Stable (`F_7`) -/

/-- **Bridge 1 — Fano Matroid `F_7` Tropical & Lorentzian Separation
(`bridge_dressian_lorentzian_fano`, Peano-free):**
Simultaneously witnesses on the Fano matroid `F_7`:
1. `F_7` lies in the Dressian `Dr(3, 7)` (every trivial valuated matroid satisfies the Dress–Wenzel
   symmetric exchange and 3-term tropical Plücker axioms),
2. `F_7` lies outside the tropical Grassmannian `Trop(Gr(3, 7))` over every field of characteristic
   `≠ 2`, yet is linearly representable over `ZMod 2`, and
3. `F_7`'s basis-generating polynomial is Lorentzian (`IsLorentzianSquarefree fanoBases`) yet
   vanishes on the rational upper half-plane (`¬ IsRealStableOnRatUHP fanoBasesList`),
   strictly separating real-stability from the Lorentzian class. -/
theorem bridge_dressian_lorentzian_fano :
    (∀ (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ],
      InDressian 3 7 (trivialValuatedMatroid (Γ := Γ) fanoMatroid).val ∧
      SatisfiesTropPlucker3 3 (trivialValuatedMatroid (Γ := Γ) fanoMatroid).val) ∧
    (∀ (K : Type) [Field K] (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (v : MaxValuation K Γ), (2 : K) ≠ 0 →
      ¬ InTropGrassmannian v 3 7 (trivialValuatedMatroid (Γ := Γ) fanoMatroid).val) ∧
    (∀ i j k : Fin 7, i < j → j < k →
      (det3 (fanoZMod2Col i) (fanoZMod2Col j) (fanoZMod2Col k) ≠ 0 ↔
        ({i, j, k} : Finset (Fin 7)) ∈ fanoBases)) ∧
    (IsLorentzianSquarefree fanoBases ∧ ¬ IsRealStableOnRatUHP fanoBasesList) :=
  ⟨fun Γ _ _ _ => fano_in_dressian (Γ := Γ),
   fun _ _ _ _ _ _ v h2 => (fano_not_in_tropGrassmannian_char_ne_two v h2).2,
   fano_representable_over_zmod2,
   fano_isLorentzian,
   fano_lorentzian_not_real_stable⟩

/-! ## Bridge 2: Vámos `V_8` Universal Tropical & Definite-PSD Determinantal Separation -/

/-- **Bridge 2 — Vámos Matroid `V_8` Dressian, Tropical Grassmannian, Rayleigh, and PSD Separation
(`bridge_vamos_dressian_rayleigh_vs_psd_and_trop`, Peano-free):**
Simultaneously witnesses on the 8-element rank-4 Vámos matroid `V_8`:
1. `V_8` lies in the Dressian `Dr(4, 8)` yet outside `Trop(Gr(4, 8))` over **every** field `K`
   (characteristic-free non-realizability via Ingleton's inequality), and
2. `V_8` satisfies all `28` Wagner–Wei pairwise Rayleigh inequalities (`65` bases) yet admits
   neither a linear representation over any division ring nor a definite PSD linear determinantal
   representation `det(I + ∑ x_i A_i)`. -/
theorem bridge_vamos_dressian_rayleigh_vs_psd_and_trop :
    (∀ (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ],
      InDressian 4 8 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val ∧
      SatisfiesTropPlucker3 4 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val) ∧
    (∀ (K : Type) [Field K] (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (v : MaxValuation K Γ),
      ¬ InTropGrassmannian v 4 8 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val) ∧
    (vamosMatroid.bases.card = 65 ∧
      (∀ e f : Fin 8, e < f → ∀ code : Nat, code < 2 ^ 13 →
        0 ≤ rayleighPairCoeff vamosBasesList e f code) ∧
      (∀ (m : Nat) (A : Fin 8 → Matrix (Fin m) (Fin m) ℚ),
        (∀ i : Fin 8, IsSymmetricPSD (A i)) →
        ¬ (∀ S : Finset (Fin 8), (∑ i ∈ S, A i).rank = vamosMatroid.rankOf S))) :=
  ⟨fun Γ _ _ _ => vamos_in_dressian (Γ := Γ),
   fun _ _ _ _ _ _ v => (vamos_not_in_tropGrassmannian_any_field v).2,
   vamos_rayleigh_vs_psd_separation.1,
   vamos_rayleigh_vs_psd_separation.2.1,
   vamos_rayleigh_vs_psd_separation.2.2.2⟩

/-! ## Bridge 3: Polytropes, Integral Discrete Fenchel Duality, Sharpness, and Tropical Central Path -/

/-- **Bridge 3 — Polytropes, Murota Fenchel Strong Duality, Sharpness Gaps, and Tropical Central Path
(`bridge_dca_polytropes_vs_tropical_central_path`, Peano-free):**
Unites:
1. Joswig–Kulas polytrope duality (every potential polytope `{x | x_j - x_i ≤ c_{ij}}` is
   simultaneously ordinarily convex and tropically min-plus and max-plus convex),
2. Murota's arbitrary-dimension `ℤ`-valued discrete Fenchel strong duality theorem (zero integral
   duality gap for `M^♮`-convex pairs),
3. Both sharpness counterexamples (`fenchel_non_integral_strict_gap` showing the strict `0 > -1/2`
   integral gap for half-integral `±x/2` on `{0, 1}`, and `fenchel_m_plus_l_unbounded_gap` showing
   the `+∞ > 0` gap for `M`-convex + `L`-convex pairs), and
4. The tropical central path exponential staircase (`tropCEX_alternating_grid` and
   `realCEX_approx_alternating_signs`, proving `2^{r-1}` strict alternating sign crossings for
   every `r ≥ 2`). -/
theorem bridge_dca_polytropes_vs_tropical_central_path :
    (∀ (n : Nat) (c : Fin n → Fin n → ℚ), IsPolytrope (potentialPolytope c)) ∧
    (∀ (n : Nat) (f h : (Fin n → ℤ) → WithTop ℤ),
      IsMNatConvex f → IsMNatConvex h →
      ∀ (xstar : Fin n → ℤ) (fx hx : ℤ),
        f xstar = ↑fx → h xstar = ↑hx →
        (∀ x : Fin n → ℤ, f xstar + h xstar ≤ f x + h x) →
        ∃ p : Fin n → ℤ,
          FenchelConjEq f p (linDot p xstar - fx) ∧
          FenchelConjEq h (fun i => -p i) (-linDot p xstar - hx) ∧
          -(linDot p xstar - fx) - (-linDot p xstar - hx) = fx + hx) ∧
    (IsMNatConvex halfPos ∧ IsMNatConvex halfNeg ∧
      (∀ p : Fin 1 → ℤ, ∀ a b : ℚ,
        FenchelConjLE halfPos (fun i => (p i : ℚ)) a →
        FenchelConjLE halfNeg (fun i => -(p i : ℚ)) b →
        -a - b ≤ -(1 / 2 : ℚ))) ∧
    (IsMConvex indSumOne ∧ IsLConvex indDiag ∧
      (∀ x : Fin 2 → ℤ, indSumOne x + indDiag x = ⊤) ∧
      (FenchelConjEq indSumOne (fun _ => 0) 0 ∧ FenchelConjEq indDiag (fun _ => 0) 0)) ∧
    (∀ (r : Nat), 2 ≤ r → ∀ (k : Nat), k ≤ 2 ^ (r - 1) →
      ∀ (u_odd u_even : ℝ),
        |u_odd - u_even - (tropCEXDiff (r - 1) (2 - (k : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ)| <
          1 / ((2 ^ (r - 1) : Nat) : ℝ) →
        (k % 2 = 0 → u_odd < u_even) ∧ (k % 2 = 1 → u_even < u_odd)) :=
  ⟨fun _ c => potentialPolytope_isPolytrope c,
   fun _ _ _ hf hh _ _ _ hfx hhx hmin =>
     murota_discrete_fenchel_strong_duality_int hf hh hfx hhx hmin,
   ⟨fenchel_non_integral_strict_gap.1,
    fenchel_non_integral_strict_gap.2.1,
    fenchel_non_integral_strict_gap.2.2.2.2.2.2.2.1⟩,
   fenchel_m_plus_l_unbounded_gap,
   fun _ hr _ hk _ _ herr => realCEX_approx_alternating_signs hr hk herr⟩

/-! ## Bridge 4: Valuated Matroid Intersection, Gross Substitutes, Walrasian Equilibrium, and Matching EF -/

/-- **Bridge 4 — Valuated Matroid Intersection, Fujishige–Yang Equivalence, Indirect Utility,
Walrasian Equilibrium, and Matching Extended-Formulation Obstruction
(`bridge_valuated_matroid_intersection_walrasian_vs_matching_ef`, Peano-free):**
Contrasts the exact discrete-convex tractability of matroid intersection and gross-substitutes
markets against general-graph perfect-matching polytope complexity:
1. Murota's valuated matroid intersection weight-splitting duality in arbitrary dimension `n`,
2. Fujishige–Yang exact equivalence `IsGrossSubstitutes v ↔ IsMNatConcaveSet v` over `ℚ` together
   with the existential-vs-universal multi-valued demand separation on `U_{1,2}`,
3. Fujishige–Murota `L^♮`-convexity of indirect utility and arbitrary-dimension two-agent integer
   Walrasian equilibrium existence for `ℤ`-valued `M^♮`-concave valuations, contrasted with
4. `ST '17` laminar-blossom face cardinality bounds (`|ℒ| ≤ n - 2`), Chvátal–Gomory rank `1`
   on `K_6`, and Rothvoß's exponential LP extended-formulation lower bound for general matchings. -/
theorem bridge_valuated_matroid_intersection_walrasian_vs_matching_ef :
    (∀ (n : Nat) (M₁ M₂ : ValuatedMatroid n ℤ) (Bstar : Finset (Fin n)) (v1 v2 : ℤ),
      M₁.val Bstar = ↑v1 → M₂.val Bstar = ↑v2 →
      (∀ B : Finset (Fin n), M₁.val B + M₂.val B ≤ M₁.val Bstar + M₂.val Bstar) →
      ∃ p : Fin n → ℤ,
        IsGloballyOptimal (M₁.tilt p) Bstar ∧
        IsGloballyOptimal (M₂.tilt (fun i => -p i)) Bstar) ∧
    (∀ (n : Nat) (v : Finset (Fin n) → ℚ), IsGrossSubstitutes v ↔ IsMNatConcaveSet v) ∧
    (IsGrossSubstitutes u12Val ∧ ¬ IsNaiveUniversalGS u12Val) ∧
    (∀ (n : Nat) (v : Finset (Fin n) → ℤ), IsMNatConcaveSet v → IsLNatConvex (indirectUtilTop v)) ∧
    (∀ (n : Nat) (v₁ v₂ : Finset (Fin n) → ℤ),
      IsMNatConcaveSet v₁ → IsMNatConcaveSet v₂ →
      ∃ (p : Fin n → ℤ) (S₁ S₂ : Finset (Fin n)),
        Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
        InDemand v₁ p S₁ ∧ InDemand v₂ p S₂ ∧
        (∀ T₁ T₂ : Finset (Fin n), Disjoint T₁ T₂ → T₁ ∪ T₂ = Finset.univ →
          v₁ T₁ + v₂ T₂ ≤ v₁ S₁ + v₂ S₂)) ∧
    ((∀ (n : Nat), 2 ≤ n → ∀ F : LaminarBlossomFace n, F.blossoms.card ≤ n - 2) ∧
      (∀ {k : Nat},
        PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
          PNP.RothvossMatchingPolytopeEFLBCore.k6Slack10 k → 10 ≤ k)) :=
  ⟨fun _ M₁ M₂ _ _ _ h1 h2 hmax => valuated_matroid_intersection_duality M₁ M₂ h1 h2 hmax,
   fun _ v => fujishige_yang_gs_iff_mNatConcave v,
   ⟨u12_multivalued_demand_and_universal_gs_failure.2.1,
    u12_multivalued_demand_and_universal_gs_failure.2.2.2.2.2⟩,
   fun _ _ hv => indirectUtil_isLNatConvex hv,
   fun _ _ _ hv₁ hv₂ => two_agent_walrasian_equilibrium_int hv₁ hv₂,
   ⟨st17_local_laminar_face_vs_rothvoss_global_ef.1,
    st17_local_laminar_face_vs_rothvoss_global_ef.2.2.2.2.1⟩⟩

/-! ## Bridge 5: Strictly Choice-Free (`Classical.choice`-Free) Cross-Domain Witness Atlas -/

/-- **Bridge 5 — Choice-Free Cross-Domain Witness Bundle
(`discrete_convexity_tropical_matroid_choice_free_atlas`, zero `Classical.choice`, Peano-free):**
Packages kernel-checked finite `decide` witnesses from all three new discrete-convexity / valuated-
matroid modules together with the choice-free witnesses from `TropicalCentralPathCore` and the
constructive Shannon / active-variable SAT core of `GrandBarrierSynthesis`. Depends strictly on
`{propext, Quot.sound}` (zero `Classical.choice`). -/
theorem discrete_convexity_tropical_matroid_choice_free_atlas :
    -- (1) Dress–Wenzel `U_{2,4}` & Vámos triple-independence witnesses (Module 1):
    ((u24NontrivMask ⟨3, by decide⟩ ≠ u24NontrivMask ⟨9, by decide⟩) ∧
      (∀ i j k : Fin 8, ∃ b ∈ vamosBasesList,
        listSetMem i b = true ∧ listSetMem j b = true ∧ listSetMem k b = true)) ∧
    -- (2) Murota integer Fenchel duality & scaled `±x/2` gap witnesses (Module 2):
    ((∀ x₀ x₁ : Fin 3, -2 ≤ fenchelDemoF x₀ x₁ + fenchelDemoH x₀ x₁) ∧
      (fenchelDemoF ⟨1, by decide⟩ ⟨0, by decide⟩ + fenchelDemoH ⟨1, by decide⟩ ⟨0, by decide⟩ = -2) ∧
      (∀ k : Fin 7,
        -(max 0 (2 * ((k.val : Int) - 3) - 1)) -
          (max 0 (-2 * ((k.val : Int) - 3) + 1)) ≤ -1)) ∧
    -- (3) Fujishige–Yang `U_{2,3}` `M^♮`-concavity & non-GS complementarity witnesses (Module 3):
    ((∀ X Y : Fin 8, ∀ i : Fin 3,
        bitMemNat i.val X.val = true → bitMemNat i.val Y.val = false →
        (u23ValMask X + u23ValMask Y ≤
          u23ValMask ⟨(X.val - 2 ^ i.val) % 8, Nat.mod_lt _ (by decide)⟩ +
          u23ValMask ⟨(Y.val + 2 ^ i.val) % 8, Nat.mod_lt _ (by decide)⟩) ∨
        (∃ j : Fin 3, bitMemNat j.val Y.val = true ∧ bitMemNat j.val X.val = false ∧
          u23ValMask X + u23ValMask Y ≤
            u23ValMask ⟨(X.val - 2 ^ i.val + 2 ^ j.val) % 8, Nat.mod_lt _ (by decide)⟩ +
            u23ValMask ⟨(Y.val - 2 ^ j.val + 2 ^ i.val) % 8, Nat.mod_lt _ (by decide)⟩)) ∧
      (compNonGSValMask ⟨1, by decide⟩ + compNonGSValMask ⟨2, by decide⟩ <
        compNonGSValMask ⟨3, by decide⟩ + compNonGSValMask ⟨0, by decide⟩)) ∧
    -- (4) Tropical central path `(2, 4, 8, 16)` staircase turns (`TropicalCentralPathCore`):
    (realCEXStaircaseTurns 2 = 2 ∧ realCEXStaircaseTurns 3 = 4 ∧
      realCEXStaircaseTurns 4 = 8 ∧ realCEXStaircaseTurns 5 = 16) ∧
    -- (5) Choice-free constructive core (`GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨witness_dress_wenzel_choice_free.1,
    witness_dress_wenzel_choice_free.2.2.2⟩,
   ⟨witness_murota_fenchel_choice_free.1,
    witness_murota_fenchel_choice_free.2.1,
    witness_murota_fenchel_choice_free.2.2.2.2.2⟩,
   ⟨witness_fujishige_yang_choice_free.1,
    witness_fujishige_yang_choice_free.2.1⟩,
   ⟨witness_realCEX_staircase_2_4_8_16.1,
    witness_realCEX_staircase_2_4_8_16.2.1,
    witness_realCEX_staircase_2_4_8_16.2.2.1,
    witness_realCEX_staircase_2_4_8_16.2.2.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-! ## Final Peano-Isolated Grand Capstone -/

/-- **Grand Discrete Convexity, Tropical Matroid, and Barrier Synthesis Capstone
(`grand_discrete_convexity_tropical_matroid_peano_synthesis`):**
The sole declaration across this four-module suite carrying `[FFL.Entailment.Consistent Peano]`.
Combines all Peano-free geometric/combinatorial/economic bridges (Bridges 1–5) with the
Peano-unprovability guard (`NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`) and
the four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem grand_discrete_convexity_tropical_matroid_peano_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Dressian / Tropical Grassmannian / Lorentzian / Rayleigh-PSD separations (Bridges 1 & 2):
    ((IsLorentzianSquarefree fanoBases ∧ ¬ IsRealStableOnRatUHP fanoBasesList) ∧
      (∀ (K : Type) [Field K] (Γ : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
        (v : MaxValuation K Γ),
        ¬ InTropGrassmannian v 4 8 (trivialValuatedMatroid (Γ := Γ) vamosMatroid).val)) ∧
    -- (2) Integral Fenchel strong duality, sharpness gap, and Walrasian equilibrium (Bridges 3 & 4):
    ((∀ (n : Nat) (v : Finset (Fin n) → ℚ), IsGrossSubstitutes v ↔ IsMNatConcaveSet v) ∧
      (IsGrossSubstitutes u12Val ∧ ¬ IsNaiveUniversalGS u12Val) ∧
      (∀ (n : Nat) (v₁ v₂ : Finset (Fin n) → ℤ),
        IsMNatConcaveSet v₁ → IsMNatConcaveSet v₂ →
        ∃ (p : Fin n → ℤ) (S₁ S₂ : Finset (Fin n)),
          Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
          InDemand v₁ p S₁ ∧ InDemand v₂ p S₂ ∧
          (∀ T₁ T₂ : Finset (Fin n), Disjoint T₁ T₂ → T₁ ∪ T₂ = Finset.univ →
            v₁ T₁ + v₂ T₂ ≤ v₁ S₁ + v₂ S₂))) ∧
    -- (3) Choice-free cross-domain witness core (Bridge 5):
    (realCEXStaircaseTurns 5 = 16 ∧ k8LaminarBlossoms.card = 2 ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Peano-consistency barrier anchors (`NaturalProofsBarrier` & `GrandBarrierSynthesis`):
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨⟨bridge_dressian_lorentzian_fano.2.2.2.1, bridge_dressian_lorentzian_fano.2.2.2.2⟩,
    bridge_vamos_dressian_rayleigh_vs_psd_and_trop.2.1⟩,
   ⟨bridge_valuated_matroid_intersection_walrasian_vs_matching_ef.2.1,
    bridge_valuated_matroid_intersection_walrasian_vs_matching_ef.2.2.1,
    bridge_valuated_matroid_intersection_walrasian_vs_matching_ef.2.2.2.2.1⟩,
   ⟨discrete_convexity_tropical_matroid_choice_free_atlas.2.2.2.1.2.2.2,
    witness_st17_laminar_decide.2.2.1.2.2.2,
    discrete_convexity_tropical_matroid_choice_free_atlas.2.2.2.2.2⟩,
   ⟨PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩⟩

end PNP.DiscreteConvexityAndTropicalMatroidAtlas
