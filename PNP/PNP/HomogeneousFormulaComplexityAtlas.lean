/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HomogeneousFormulaDecompCore
import PNP.HYElementarySymmetricFormulaLB
import PNP.HYHomogeneousVsNonHomogeneousSeps
import PNP.PartialDerivativeDepth3BarrierAtlas
import PNP.AlgebraicGradientAndSuperlinearAtlas
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Homogeneous Arithmetic Formula Complexity, Symmetric Polynomials, & Algebraic Lower-Bound Atlas

This capstone synthesis atlas unifies our formalization of Hrubeš and Yehudayoff (*Comput.
Complex.* 20(3):559–578, 2011, `doi:10.1007/s00037-011-0007-3`) and Shpilka and Wigderson
(*Comput. Complex.* 10(1):1–27, 2001) with the surrounding algebraic circuit complexity stack in
`PNP`:

1. **Structural Decomposition of Syntactic Homogeneous Formulas (`Section 1`):**
   - Syntactic homogeneous formulas (`HomogFormula`, `HomogAlgFormula`) preserve exact polynomial
     homogeneity (`eval_isHomogeneous`), compile linearly to straight-line `AlgCircuit`s, and obey
     Hrubeš–Yehudayoff's balanced product-decomposition theorem (`hy_homog_formula_decomp`,
     `hy_homog_formula_balanced_decomp`) and iterated log-product decomposition
     (`hy_homog_formula_iter_decomp`).
2. **Unconditional Characteristic-Free `Ω(d · (n - d))` Bounds on `ESym` (`Section 2`):**
   - Through the singular-locus cardinality bound (`esym_singular_locus_card_le`), Krull's height
     theorem + Hilbert's Nullstellensatz (`exists_nonzero_common_zero_of_lt`), and the unifying
     bilinear-decomposition lower bound (`bilinear_decomp_esym_lb`), establishes unconditional
     characteristic-free lower bounds over **every** field `[Field F]`:
     - **`(n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize`** (`Ω(n²)` at `n = 2 * d`) for all syntactic
       homogeneous formulas (`hy_esym_homog_formula_lb`), matched tightly at `d = 2` (`Θ(n)`) and
       contrasted with `O(n · d)` homogeneous circuits (`esym_pascal_homog_dag_ub`) and
       `2^{O(log² d)}` divide-and-conquer homogeneous formulas (`esym_homog_formula_divConq_ub`);
     - **`(n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ≤ 2 * sigmaPiSigmaGateCount C`** for
       all unrestricted (possibly non-homogeneous) depth-3 `ΣΠΣ` circuits (`sw_esym_depth3_lb`),
       tightly matching Ben-Or's `(2 * d + 1)² + 1` upper bound (`Θ(n²)`).
3. **Homogenization & Depth Separations (`Section 3`):**
   - Characteristic-free super-polynomial separation **`Homog-ΣΠΣ ⊊ Homog-Formula`** on
     `ESym_{2d, d}` (`hy_depth3_vs_homogFormula_sep`), paired with the `CharZero` depth-3
     homogenization separation (`Homog-ΣΠΣ ⊊ NonHomog-ΣΠΣ`, Ben-Or vs. Nisan–Wigderson) and the
     three-way trichotomy (`hy_depth3_homog_vs_nonhomog_vs_formula_trichotomy`).
4. **Grand Algebraic Complexity Landscape (`Section 4`):**
   - Packages all four pillars into `homogeneous_formula_complexity_grand_atlas`, juxtaposing
     Hrubeš–Yehudayoff (`Ω(n²)` homogeneous formulas), Shpilka–Wigderson (`Θ(n²)` non-homogeneous
     `ΣΠΣ`), Nisan–Wigderson (`2^{Ω(n)}` homogeneous `ΣΠΣ` & plain partial-derivative barrier on
     `Det` vs. `Perm`), Baur–Strassen / Strassen (`Ω(n log n)` general circuits), and Raz
     (`n^{Ω(log n)}` multilinear formulas and `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP`).
-/

namespace PNP.HomogeneousFormulaComplexityAtlas

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.BaurStrassenReverseGradientCore
open PNP.PartialDerivativeDepth3BarrierAtlas
open PNP.AlgebraicGradientAndSuperlinearAtlas
open PNP.MultilinearFormulaAndLogProdCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.HomogeneousFormulaDecompCore
open PNP.HYElementarySymmetricFormulaLB
open PNP.HYHomogeneousVsNonHomogeneousSeps

/-! ## Section 1: Syntactic Homogeneous Formula Decomposition & Compilation Suite -/

/-- **Homogeneous Formula Structural Decomposition Suite
(`homog_formula_structural_decomp_suite`):**
Collects the characteristic-free structural theorems for `HomogFormula` and `HomogAlgFormula`:
1. Exact polynomial homogeneity (`Φ.eval.IsHomogeneous Φ.fdeg`) and degree-vs-size invariant;
2. Hrubeš–Yehudayoff threshold product decomposition (`L.length * t ≤ Φ.leafSize`,
   `t ≤ deg(g_j) < 2 * t`);
3. Balanced `(1/3)–(2/3)` product decomposition for every `Φ : HomogAlgFormula F n` of degree `≥ 3`;
4. Iterated `k`-way balanced log-product decomposition (`≤ Φ.leafSize` products, each with at least
   `homogLogSteps d Δ` homogeneous factors of degree `≥ Δ`);
5. Linear-size compilation `HomogFormula.toAlgCircuit` into well-formed `IdealProofSystem.AlgCircuit`. -/
theorem homog_formula_structural_decomp_suite :
    (∀ {F : Type} [CommSemiring F] {n : Nat} (Φ : HomogAlgFormula F n),
      Φ.eval.IsHomogeneous Φ.fdeg ∧ 1 ≤ Φ.size ∧ Φ.fdeg ≤ Φ.size) ∧
    (∀ {F : Type} [CommSemiring F] {n d : Nat} (t : Nat), 1 ≤ t → t ≤ d →
      ∀ Φ : HomogFormula F n d,
        ∃ L : List (HomogBilinearTerm F n d),
          L.length * t ≤ Φ.leafSize ∧
          L.length ≤ Φ.leafSize ∧
          Φ.eval = (L.map HomogBilinearTerm.eval).sum ∧
          ∀ T ∈ L, t ≤ T.gDeg ∧ T.gDeg < 2 * t) ∧
    (∀ {F : Type} [CommSemiring F] {n : Nat} (Φ : HomogAlgFormula F n), 3 ≤ Φ.fdeg →
      ∃ L : List (HomogBilinearTerm F n Φ.fdeg),
        L.length * (Φ.fdeg / 3) ≤ Φ.size ∧
        L.length ≤ Φ.size ∧
        Φ.eval = (L.map HomogBilinearTerm.eval).sum ∧
        ∀ T ∈ L, Φ.fdeg / 3 ≤ T.gDeg ∧ T.gDeg ≤ 2 * Φ.fdeg / 3 ∧ Φ.fdeg / 3 ≤ Φ.fdeg - T.gDeg) ∧
    (∀ {F : Type} [CommSemiring F] {n : Nat} (Δ : Nat), 1 ≤ Δ →
      ∀ {d : Nat} (Φ : HomogFormula F n d),
        ∃ L : List (HomogFactorProd F n d),
          L.length ≤ Φ.leafSize ∧
          Φ.eval = (L.map HomogFactorProd.eval).sum ∧
          ∀ P ∈ L, homogLogSteps d Δ ≤ P.largeFactorCount Δ) ∧
    (∀ {R : Type} [CommRing R] {n d : Nat} (Φ : HomogFormula R n d),
      Φ.toAlgCircuit.WellFormed = true ∧
      Φ.toAlgCircuit.numGates ≤ 2 * Φ.gateSize ∧
      Φ.toAlgCircuit.toMvPoly = Φ.eval) := by
  refine ⟨fun Φ => ⟨Φ.eval_isHomogeneous, Φ.deg_le_size.1, Φ.deg_le_size.2⟩,
    fun t ht htd Φ => hy_homog_formula_decomp t ht htd Φ,
    fun Φ hd => hy_homog_formula_balanced_decomp Φ hd,
    fun Δ hΔ _ Φ => hy_homog_formula_iter_decomp Δ hΔ Φ,
    fun Φ => ?_⟩
  have h := Φ.toAlgCircuit_spec
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ## Section 2: Unconditional Characteristic-Free Lower & Upper Bounds on `ESym` -/

/-- **Unconditional `ESym_{n, d}` Homogeneous Formula & Depth-3 Bounds Suite
(`esym_homog_and_depth3_bounds_suite`):**
Assembles the characteristic-free lower and upper bounds on `MvPolynomial.esymm (Fin n) F d`:
1. **Unifying Bilinear-Decomposition Bound:** Over every `[Field F]`, `2 ≤ d ≤ n`, any balanced
   bilinear sum `ESym_{n, d} = ∑_{j=1}^r g_j · h_j` (`1 ≤ deg(g_j) < d`) obeys `n - d + 1 ≤ 2 * r`.
2. **Hrubeš–Yehudayoff Homogeneous Formula Lower Bound:** Over every `[Field F]`, `2 ≤ d ≤ n`,
   `(n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize` (hence `d² ≤ 8 * Φ.leafSize` at `n = 2 * d`).
3. **Shpilka–Wigderson Non-Homogeneous `ΣΠΣ` Lower Bound:** Over every `[Field F]`, `2 ≤ d ≤ n`,
   `(n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ≤ 2 * sigmaPiSigmaGateCount C`.
4. **Constructive Upper Bounds:**
   - Pascal DP `HomogArithDAG` of size `≤ 2 * n * d + n + 1` (`O(n · d)`) over every `[CommRing F]`;
   - Divide-and-conquer `HomogFormula` of leaf-size
     `≤ n * Nat.choose (ceilLog2Nat n + d - 1) (ceilLog2Nat n)` over every `[CommSemiring F]`;
   - Tight `Θ(n)` degree-2 homogeneous formula (`4 * n` vs. `(n - 1) / 2`) over every `[Field F]`
     with `(2 : F) ≠ 0`. -/
theorem esym_homog_and_depth3_bounds_suite :
    (∀ {F : Type} [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
      ∀ L : List (HomogBilinearTerm F n d),
        MvPolynomial.esymm (Fin n) F d = (L.map HomogBilinearTerm.eval).sum →
        (∀ T ∈ L, 1 ≤ T.gDeg ∧ T.gDeg < d) →
        n - d + 1 ≤ 2 * L.length) ∧
    (∀ {F : Type} [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
      ∀ Φ : HomogFormula F n d, Φ.eval = MvPolynomial.esymm (Fin n) F d →
        (n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize ∧ (n - d + 1) * (d / 2) ≤ 2 * Φ.gateSize) ∧
    (∀ {F : Type} [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
      ∀ C : SigmaPiSigma F n, C.toMvPoly = MvPolynomial.esymm (Fin n) F d →
        (n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
        (n - d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C) ∧
    (∀ (F : Type) [CommRing F] {n d : Nat}, d ≤ n →
      ∃ D : HomogArithDAG F n d,
        D.circuit.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
        D.circuit.numGates ≤ 2 * n * d + n + 1) ∧
    (∀ (F : Type) [CommSemiring F] {n d : Nat}, 1 ≤ d → d ≤ n →
      ∃ Φ : HomogFormula F n d,
        Φ.eval = MvPolynomial.esymm (Fin n) F d ∧
        Φ.leafSize ≤ n * Nat.choose (ceilLog2Nat n + d - 1) (ceilLog2Nat n)) ∧
    (∀ {F : Type} [Field F], (2 : F) ≠ 0 → ∀ {n : Nat}, 2 ≤ n →
      (∃ Φ : HomogFormula F n 2, Φ.eval = MvPolynomial.esymm (Fin n) F 2 ∧ Φ.leafSize = 4 * n) ∧
      (∀ Φ : HomogFormula F n 2, Φ.eval = MvPolynomial.esymm (Fin n) F 2 → n - 1 ≤ 2 * Φ.leafSize)) := by
  refine ⟨fun hd hdn L heq hwin => bilinear_decomp_esym_lb hd hdn L heq hwin,
    fun hd hdn Φ hΦ => hy_esym_homog_formula_lb hd hdn Φ hΦ,
    fun hd hdn C hC => sw_esym_depth3_lb hd hdn C hC,
    fun F _ n d hdn => esym_pascal_homog_dag_ub F hdn,
    fun F _ n d h1 hdn => ?_,
    fun h2 n hn => esym_deg2_homog_formula_tight_theta_n h2 hn⟩
  obtain ⟨Φ, hpol, _, hsz⟩ := esym_homog_formula_divConq_ub F h1 hdn
  exact ⟨Φ, hpol, hsz⟩

/-! ## Section 3: Homogenization & Depth Separations Synthesis -/

/-- **Homogeneous Formula vs. Depth-3 Separations Synthesis
(`homog_formula_vs_depth3_separations_atlas`):**
Unites the characteristic-free super-polynomial separation `Homog-ΣΠΣ ⊊ Homog-Formula` on
`ESym_{2d, d}` with the tight `Θ(d²)` non-homogeneous `ΣΠΣ` complexity (Ben-Or vs.
Shpilka–Wigderson) and the `CharZero` three-way trichotomy. -/
theorem homog_formula_vs_depth3_separations_atlas :
    -- Characteristic-free super-polynomial separation Homog-ΣΠΣ ⊊ Homog-Formula
    (∀ (F : Type) [Field F],
      (∀ d : Nat, 2 ≤ d →
        (∃ Φ : HomogFormula F (2 * d) d,
          Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          Φ.leafSize ≤ 2 ^ (ceilLog2Nat (2 * d) * (ceilLog2Nat (2 * d) + 1))) ∧
        (∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) ∧
      (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∃ Φ : HomogFormula F (2 * d) d,
          Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          ∀ H : HomogSigmaPiSigma F (2 * d) d,
            H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
            c * Φ.leafSize ^ p < H.size)) ∧
    -- CharZero tight Θ(d²) non-homogeneous ΣΠΣ & exponential gap vs. Homog-ΣΠΣ
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
      (∀ d : Nat, 2 ≤ d →
        (∃ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          C.size = 2 * d + 1 ∧
          sigmaPiSigmaGateCount C = (2 * d + 1) ^ 2 + 1) ∧
        (∀ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d →
          (d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
          (d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C)) ∧
      (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          c * (2 * d + 1) ^ p < H.size)) := by
  refine ⟨fun F _ => ?_, fun F _ _ _ => ?_⟩
  · have hsep := hy_depth3_vs_homogFormula_sep F
    refine ⟨fun d hd => ?_, hsep.2⟩
    obtain ⟨⟨Φ, hpol, _, hq⟩, hnw⟩ := hsep.1 d hd
    exact ⟨⟨Φ, hpol, hq⟩, hnw⟩
  · have htri := hy_depth3_homog_vs_nonhomog_vs_formula_trichotomy F
    exact ⟨fun d hd => (htri.1 d hd).1, htri.2.2⟩

/-! ## Section 4: Grand Capstone Synthesis Atlas -/

/-- **Grand Homogeneous Formula & Algebraic Lower-Bound Atlas
(`homogeneous_formula_complexity_grand_atlas`):**
Unites four complementary pillars of algebraic circuit and formula complexity across `PNP`:
1. **Pillar I — Hrubeš–Yehudayoff Homogeneous Formula Decomposition & `Ω(d · (n - d))` Lower Bound:**
   Balanced `(1/3)–(2/3)` and half-degree decompositions (`r * t ≤ Φ.leafSize`), iterated
   `k`-way log-product decomposition, and unconditional characteristic-free
   `(n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize` (`Ω(n²)` at `n = 2 * d`) for `ESym_{n, d}` over every
   `[Field F]`.
2. **Pillar II — Shpilka–Wigderson Tight `Θ(n²)` Non-Homogeneous `ΣΠΣ` & Exponential
   `Homog-ΣΠΣ ⊊ Homog-Formula` Separation:**
   Unconditional characteristic-free `(n - d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C` matching
   Ben-Or's `(2d + 1)² + 1` upper bound (`Θ(d²)`), together with the characteristic-free
   super-polynomial separation `Homog-ΣΠΣ ⊊ Homog-Formula` on `ESym_{2d, d}` (`2^{O(log² d)}` vs.
   `2^{Ω(d)}`).
3. **Pillar III — Nisan–Wigderson `2^{Ω(n)}` Homogeneous Depth-3 Lower Bounds & Plain
   Partial-Derivative Barrier:**
   Exponential `HomogSigmaPiSigma` bounds for `ESym`, `Det`, and `Perm` alongside exact
   `pdDimEq`/`pdDim` blindness between `Det ∈ VP` and `Perm ∈ VNP`.
4. **Pillar IV — Strassen `Ω(n log n)` General Circuits, Baur–Strassen Reverse Gradient, &
   Raz Multilinear Separations:**
   Direct compilation of homogeneous formulas into `AlgCircuit`s subject to Baur–Strassen gradient
   compilation and Strassen's `Ω(n log n)` general circuit bound, contrasted with Raz's
   `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP` separations. -/
theorem homogeneous_formula_complexity_grand_atlas :
    -- Pillar I: Hrubeš-Yehudayoff decomposition & Ω(d(n-d)) homogeneous formula LB
    ((∀ {F : Type} [CommSemiring F] {n d : Nat} (t : Nat), 1 ≤ t → t ≤ d →
        ∀ Φ : HomogFormula F n d,
          ∃ L : List (HomogBilinearTerm F n d),
            L.length * t ≤ Φ.leafSize ∧
            Φ.eval = (L.map HomogBilinearTerm.eval).sum ∧
            ∀ T ∈ L, t ≤ T.gDeg ∧ T.gDeg < 2 * t) ∧
      (∀ {F : Type} [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
        ∀ Φ : HomogFormula F n d, Φ.eval = MvPolynomial.esymm (Fin n) F d →
          (n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize) ∧
      (∀ (F : Type) [CommRing F] {n d : Nat}, d ≤ n →
        ∃ D : HomogArithDAG F n d,
          D.circuit.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
          D.circuit.numGates ≤ 2 * n * d + n + 1)) ∧
    -- Pillar II: Shpilka-Wigderson Θ(d²) non-homogeneous ΣΠΣ & Homog-ΣΠΣ ⊊ Homog-Formula
    ((∀ {F : Type} [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
        ∀ C : SigmaPiSigma F n, C.toMvPoly = MvPolynomial.esymm (Fin n) F d →
          (n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
          (n - d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C) ∧
      (∀ (F : Type) [Field F] (c p : Nat), ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∃ Φ : HomogFormula F (2 * d) d,
          Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          ∀ H : HomogSigmaPiSigma F (2 * d) d,
            H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
            c * Φ.leafSize ^ p < H.size)) ∧
    -- Pillar III: Nisan-Wigderson 2^{Ω(n)} Homog-ΣΠΣ & plain partial-derivative barrier
    ((∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
        ∀ H : HomogSigmaPiSigma F (2 * d) d, H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size) ∧
      (∀ (F : Type) [Field F],
        InVP F (detFamily F) ∧ InVNP F (permanentFamily F) ∧
        ∀ n k : Nat,
          pdDimEq F k (detPoly F n) = pdDimEq F k (permPoly F n) ∧
          pdDim F k (detPoly F n) = pdDim F k (permPoly F n))) ∧
    -- Pillar IV: Strassen Ω(n log n), Baur-Strassen gradient, & Raz multilinear separations
    ((∀ {F : Type} [Field F] [CharZero F] {m : Nat}, 2 ≤ m →
        ∀ (C : AlgCircuit F (2 * m)), C.WellFormed = true →
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
          ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ)) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n), C.WellFormed = true →
        (gradAlgCircuit C).WellFormed = true ∧
        (gradAlgCircuit C).size ≤ 5 * C.size ∧
        ∀ i : Fin n, (gradAlgCircuit C).toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly) ∧
      (∀ (F : Type) [Field F],
        InMultilinearCircuitPoly F (razWitnessFamily F) ∧
        ¬ InMultilinearFormulaPoly F (razWitnessFamily F) ∧
        ¬ InMultilinearFormulaPoly F (detFamily F) ∧
        ¬ InMultilinearFormulaPoly F (permanentFamily F))) := by
  have h1 := homog_formula_structural_decomp_suite
  have h2 := esym_homog_and_depth3_bounds_suite
  have h3 := homog_formula_vs_depth3_separations_atlas
  have hnw := nisan_wigderson_depth3_partial_derivative_grand_atlas
  have hbr := hy_vs_strassen_gradient_bridge
  have hraz := raz_multilinear_and_algebraic_separations_atlas
  refine ⟨⟨?_, fun hd hdn Φ hΦ => (h2.2.1 hd hdn Φ hΦ).1, h2.2.2.2.1⟩,
    ⟨h2.2.2.1, fun F _ c p => (h3.1 F).2 c p⟩,
    ⟨hnw.1.1, hnw.2.2.1⟩,
    ⟨hbr.1.1, hbr.1.2, fun F _ => ?_⟩⟩
  · intro F _ n d t ht htd Φ
    obtain ⟨L, hmul, _, hsum, hwin⟩ := h1.2.1 t ht htd Φ
    exact ⟨L, hmul, hsum, hwin⟩
  · have hr := hraz.2.1 F
    exact ⟨hr.2.2.1.1, hr.2.2.1.2, hr.2.2.2.1.2, hr.2.2.2.2.2⟩

end PNP.HomogeneousFormulaComplexityAtlas
