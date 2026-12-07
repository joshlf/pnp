/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaurStrassenReverseGradientCore
import PNP.StrassenDegreeGeometrySuperlinearLB
import PNP.MorgensternBoundedCoeffLinearLB
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Algebraic Gradient, Superlinear Lower Bounds, & `VP` vs. `VNP` Horizon Atlas

This synthesis atlas unifies three classical pillars of algebraic circuit complexity with the
`VP` vs. `VNP` depth-reduction and barrier landscape:

1. **Baur–Strassen Reverse-Mode Algebraic Gradient Theorem (`PNP.BaurStrassenReverseGradientCore`):**
   Walter Baur and Volker Strassen (*Theoret. Comput. Sci.* 22(3):317–330, 1983, *"The complexity
   of partial derivatives"*): every straight-line arithmetic DAG `C` over any commutative ring
   `[CommRing R]` computing `f(x_0, ..., x_{n-1})` compiles constructively via reverse-mode adjoint
   differentiation `gradCircuit C` into a multi-output circuit computing
   `(f, ∂f/∂x_0, ..., ∂f/∂x_{n-1})` in total size `≤ 5 * C.size` and non-scalar multiplication
   count `≤ 3 * C.multCost`, extending uniformly across `LinArithDAG`, `ArithDAG`, and
   `IdealProofSystem.AlgCircuit`.
2. **Strassen Degree-Geometry & Unconditional `Ω(n log n)` Non-Linear Lower Bounds
   (`PNP.StrassenDegreeGeometrySuperlinearLB`):**
   Volker Strassen (*Numer. Math.* 20:238–251, 1973, *"Die Berechnungskomplexität von
   elementarsymmetrischen Funktionen und von Interpolationskoeffizienten"*) combined with Baur–Strassen
   (1983): projective Bezout degree bounds for quadratic-equation zero fibers yield `Ω(n log d)` and
   `Ω(n log n)` non-scalar multiplication and gate lower bounds for monomial powers `(X_0^d, ...,
   X_{n-1}^d)`, single and simultaneous power sums `∑ i, X_i^{n+1}`, and single-output elementary
   symmetric polynomials `esymm (2 * m) (m + 1)` over any `[Field F] [CharZero F]`.
   By the Baur–Strassen gradient frontier reduction, any super-linear bound proved by differentiating
   a single output `f ↦ ∇f` is bounded by one-fifth of the multi-output complexity of `∇f`.
3. **Morgenstern `Θ(N log N)` Bounded-Coefficient Linear Dichotomy
   (`PNP.MorgensternBoundedCoeffLinearLB`):**
   Jacques Morgenstern (*J. ACM* 20(2):305–306, 1973, `doi:10.1145/321752.321761`, *"Note on a
   lower bound on the linear complexity of the fast Fourier transform"*): over any linearly ordered
   commutative ring, every linear circuit with gate coefficients bounded by `|α|, |β|` obeys the
   determinant potential inequality `|det A| ≤ ∏ g, max 1 (|g.α| + |g.β|)`. For the Sylvester
   Walsh–Hadamard matrix `H_{2^k}`, this yields tight `Θ(N log N)` complexity matching `fastWHTCirc`
   (`size = k * 2 ^ k` with `{+1, -1}` coefficients), contrasting sharply with the `O(N)` linear
   circuit `diagScaleCirc` when unbounded scalars are permitted.
4. **Valiant `VP` vs. `VNP` Horizon & Conditional Chasm Bridge
   (`PNP.AlgebraicChasmAndVPBarrierAtlas`, `PNP.MultilinearCircuitVsFormulaAtlas`):**
   Connects Baur–Strassen gradient compilation and unconditional `Ω(n log n)` / `Θ(N log N)`
   lower bounds directly to the VSBR logarithmic-depth reduction, the Agrawal–Vinay / Koiran /
   Tavenas depth-4 `ΣΠΣΠ^{[√d]}` chasm, the GKKS characteristic-`0` depth-3 `ΣΠΣ` chasm,
   Grochow–Pitassi `IPS` vs. `VP ≠ VNP`, monotone separations (`mVP ⊊ mVNP`, `mVP ⊊ VP`), and
   Raz's multilinear formula separations (`Det ∈ VP \ MultilinearFormula_poly`,
   `Perm ∈ VNP \ MultilinearFormula_poly`).
-/

namespace PNP.AlgebraicGradientAndSuperlinearAtlas

open scoped BigOperators Matrix
open PNP.BaurStrassenReverseGradientCore
open PNP.StrassenDegreeGeometrySuperlinearLB
open PNP.MorgensternBoundedCoeffLinearLB
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.AlgebraicNaturalProofsCore (ArithGate ArithDAG)

/-! ## Section 1: Reverse-Mode Gradient Compilation Across Circuit Families -/

/-- Reverse-mode gradient compiler applied directly to an `IdealProofSystem.AlgCircuit R n`,
yielding an `(n + 1)`-output `MultiOutLinArithDAG R n (n + 1)` computing `(f, ∂_0 f, ...,
∂_{n-1} f)`. -/
def gradAlgCircuit {R : Type} [Zero R] [One R] [Neg R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) : MultiOutLinArithDAG R n (n + 1) :=
  gradCircuit (LinArithDAG.ofAlgCircuit C)

/-- Extract a single output wire `j : Fin m` of a multi-output `LinArithDAG` as a single-output
`LinArithDAG R n`. -/
def selectLinOutput {R : Type} {n m : Nat} (G : MultiOutLinArithDAG R n m) (j : Fin m) :
    LinArithDAG R n where
  gates  := G.gates
  output := G.outputs j

/-- Extract a single output wire `j : Fin m` of a pure `MultiOutArithDAG` as a single-output
`ArithDAG R n`. -/
def selectArithOutput {R : Type} {n m : Nat} (G : MultiOutArithDAG R n m) (j : Fin m) :
    ArithDAG R n where
  gates  := G.gates
  output := G.outputs j

/-- `LinArithDAG.ofAlgCircuit C` introduces no `sub` or `smul` gates. -/
theorem ofAlgCircuit_hasNoSubSmul {R : Type} {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) :
    (LinArithDAG.ofAlgCircuit C).HasNoSubSmul = true := by
  simp only [LinArithDAG.HasNoSubSmul, LinArithDAG.ofAlgCircuit, List.all_map,
    List.all_eq_true]
  intro g _
  cases g <;> rfl

/-- Specification of `selectLinOutput`: preserves well-formedness, size, and `multCost`, and
computes output polynomial `G.toMvPolyVec j`. -/
theorem selectLinOutput_spec {R : Type} [CommRing R] {n m : Nat}
    (G : MultiOutLinArithDAG R n m) (hWF : G.WellFormed = true) (j : Fin m) :
    let S := selectLinOutput G j
    S.WellFormed = true ∧
    S.size = G.size ∧
    S.multCost = G.multCost ∧
    S.toMvPoly = G.toMvPolyVec j := by
  simp only [MultiOutLinArithDAG.WellFormed, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, decide_eq_true_eq, true_implies] at hWF
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [selectLinOutput, LinArithDAG.WellFormed, Bool.and_eq_true]
  exact ⟨hWF.1, decide_eq_true (hWF.2 j)⟩

/-- Specification of `selectArithOutput`: preserves well-formedness and size, and computes output
polynomial `G.toMvPolyVec j`. -/
theorem selectArithOutput_spec {R : Type} [CommRing R] {n m : Nat}
    (G : MultiOutArithDAG R n m) (hWF : G.WellFormed) (j : Fin m) :
    let S := selectArithOutput G j
    S.WellFormed ∧
    S.size = G.size ∧
    S.toMvPoly = G.toMvPolyVec j := by
  refine ⟨⟨hWF.1, hWF.2 j⟩, rfl, ?_⟩
  simp only [selectArithOutput, ArithDAG.toMvPoly, ArithDAG.evalRing,
    MultiOutArithDAG.toMvPolyVec]

/-- **Baur–Strassen Theorem for `IdealProofSystem.AlgCircuit` (`algCircuit_reverse_gradient`):**
Any well-formed `C : AlgCircuit R n` compiles constructively to both `G := gradAlgCircuit C` and a
pure `ArithGate` multi-output DAG `P := MultiOutArithDAG.ofMultiOutLin G`, each well-formed with
size `≤ 5 * C.numGates` (`≤ 5 * C.size`), multiplication cost
`≤ 3 * (LinArithDAG.ofAlgCircuit C).multCost`, and exact formal partial derivatives
`MvPolynomial.pderiv i C.toMvPoly`. Furthermore, every partial derivative `∂_i C.toMvPoly` admits
a single-output `ArithDAG R n` of size `≤ 5 * C.numGates`. -/
theorem algCircuit_reverse_gradient {R : Type} [CommRing R] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit R n) (hWF : C.WellFormed = true) :
    let L := LinArithDAG.ofAlgCircuit C
    let G := gradAlgCircuit C
    let P := MultiOutArithDAG.ofMultiOutLin G
    G.WellFormed = true ∧
    G.size ≤ 5 * C.numGates ∧
    G.size ≤ 5 * C.size ∧
    G.multCost ≤ 3 * L.multCost ∧
    G.toMvPolyVec 0 = C.toMvPoly ∧
    (∀ i : Fin n, G.toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly) ∧
    P.WellFormed ∧
    P.size = G.size ∧
    P.multCost = G.multCost ∧
    P.toMvPolyVec = G.toMvPolyVec ∧
    (∀ i : Fin n, ∃ Di : ArithDAG R n,
      Di.WellFormed ∧ Di.size ≤ 5 * C.numGates ∧ Di.toMvPoly = MvPolynomial.pderiv i C.toMvPoly) := by
  have hL_wf : (LinArithDAG.ofAlgCircuit C).WellFormed = true := by
    rw [LinArithDAG.ofAlgCircuit_wellFormed]; exact hWF
  have hbs := baur_strassen_reverse_gradient (LinArithDAG.ofAlgCircuit C) hL_wf
  dsimp only at hbs
  dsimp only [gradAlgCircuit]
  have hbas : (gradCircuit (LinArithDAG.ofAlgCircuit C)).HasNoSubSmul = true :=
    hbs.2.2.2.2.2 (ofAlgCircuit_hasNoSubSmul C)
  have hpure := MultiOutArithDAG.ofMultiOutLin_spec hbs.1 hbas
  have hsz_gates : (gradCircuit (LinArithDAG.ofAlgCircuit C)).size ≤ 5 * C.numGates := by
    rw [← LinArithDAG.ofAlgCircuit_size C]; exact hbs.2.1
  have hsz_alg : (gradCircuit (LinArithDAG.ofAlgCircuit C)).size ≤ 5 * C.size :=
    hsz_gates.trans (Nat.mul_le_mul_left 5 (Nat.le_succ _))
  refine ⟨hbs.1, hsz_gates, hsz_alg, hbs.2.2.1, ?_, ?_, hpure.1, hpure.2.1, hpure.2.2.1,
    hpure.2.2.2, ?_⟩
  · rw [hbs.2.2.2.1, LinArithDAG.ofAlgCircuit_toMvPoly]
  · intro i
    rw [hbs.2.2.2.2.1 i, LinArithDAG.ofAlgCircuit_toMvPoly]
  · intro i
    refine ⟨selectArithOutput (MultiOutArithDAG.ofMultiOutLin (gradCircuit (LinArithDAG.ofAlgCircuit C)))
      i.succ, ?_⟩
    have hsel := selectArithOutput_spec
      (MultiOutArithDAG.ofMultiOutLin (gradCircuit (LinArithDAG.ofAlgCircuit C))) hpure.1 i.succ
    dsimp only at hsel
    refine ⟨hsel.1, ?_, ?_⟩
    · rw [hsel.2.1, hpure.2.1]; exact hsz_gates
    · rw [hsel.2.2, congrFun hpure.2.2.2 i.succ, hbs.2.2.2.2.1 i, LinArithDAG.ofAlgCircuit_toMvPoly]

/-- **Combined Baur–Strassen Gradient & VSBR / Chasm Pipeline over `ℚ`
(`algCircuit_gradient_vsbr_depth_reduction`):**
For any well-formed homogeneous degree-`d` circuit `C : IdealProofSystem.AlgCircuit ℚ n`,
simultaneously constructs:
1. the reverse-mode gradient circuit `gradAlgCircuit C` computing `(C.toMvPoly, ∇ C.toMvPoly)` in
   size `≤ 5 * C.numGates` (`≤ 5 * C.size`) and `multCost ≤ 3 * (LinArithDAG.ofAlgCircuit C).multCost`;
2. the VSBR logarithmic-depth `ArithDAG ℚ n` (`multDepth ≤ 3 * ceilLog2 d + 1`), the homogeneous
   depth-4 `Depth4SPSP ℚ n` `ΣΠΣΠ^{[√d]}` chasm formula, and the depth-3 `Depth3SPS ℚ n` `ΣΠΣ`
   chasm circuit from `algCircuit_depth_reduction_cascade`. -/
theorem algCircuit_gradient_vsbr_depth_reduction {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit ℚ n) (hWF : C.WellFormed = true)
    (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) :
    let G := gradAlgCircuit C
    let A := PNP.VSBRDepthReduction.algCircuitToArithDAG C
    let H := PNP.VSBRDepthReduction.strassenHomogenizeAt A d d
    let D := PNP.VSBRBalancedCompilation.balancedHomogToArithDAG (PNP.VSBRMainTheorem.vsbrCompile H)
    let D4 := PNP.AgrawalVinayDepth4Chasm.balancedHomogToDepth4 (PNP.VSBRMainTheorem.vsbrCompile H)
      (max 1 (Nat.sqrt d))
    (G.WellFormed = true ∧
      G.size ≤ 5 * C.numGates ∧
      G.multCost ≤ 3 * (LinArithDAG.ofAlgCircuit C).multCost ∧
      G.toMvPolyVec 0 = C.toMvPoly ∧
      (∀ i : Fin n, G.toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly)) ∧
    (D.WellFormed ∧
      PNP.VSBRDepthReduction.arithDAGMultDepth D ≤ 3 * PNP.VSBRDepthReduction.ceilLog2 d + 1 ∧
      D.toMvPoly = C.toMvPoly ∧
      D4.IsHomogeneous d ∧
      D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
      D4.toMvPoly = C.toMvPoly ∧
      ∃ C3 : PNP.AlgebraicNaturalProofsCore.Depth3SPS ℚ n,
        C3.toMvPoly = C.toMvPoly ∧
        C3.size ≤ (C.numGates + d + 2) ^ (600 * (Nat.sqrt d + 1))) := by
  have hgrad := algCircuit_reverse_gradient C hWF
  obtain ⟨⟨hD_wf, _, _, hD_md, hD_pol⟩, ⟨h4_hom, h4_fan, _, h4_pol⟩, ⟨C3, hC3_mv, _, hC3_sz⟩⟩ :=
    algCircuit_depth_reduction_cascade C hWF d hhom
  dsimp only at hgrad ⊢
  exact ⟨⟨hgrad.1, hgrad.2.1, hgrad.2.2.2.1, hgrad.2.2.2.2.1, hgrad.2.2.2.2.2.1⟩,
    ⟨hD_wf, hD_md, hD_pol, h4_hom, h4_fan, h4_pol, ⟨C3, hC3_mv, hC3_sz⟩⟩⟩

/-! ## Section 2: Unconditional `Ω(n log n)` Lower Bounds & Gradient Frontier Reduction -/

/-- **Baur–Strassen Gradient Frontier Reduction (`baur_strassen_gradient_frontier_reduction`):**
For any well-formed single-output `C : LinArithDAG R n`:
1. Any lower bound `M ≤ D.multCost` (`S ≤ D.size`) proved for every well-formed `n`-output circuit
   `D` computing `∇ C.toMvPoly` yields `M ≤ 3 * C.multCost` (`S ≤ 5 * C.size`).
2. Conversely, there exists an explicit well-formed `n`-output circuit `D := dropFirstOutput
   (gradCircuit C)` computing `∇ C.toMvPoly` with `D.size ≤ 5 * C.size` and `D.multCost ≤
   3 * C.multCost`, so gradient-reduction lower bounds on `C` cannot exceed those of `∇ C`. -/
theorem baur_strassen_gradient_frontier_reduction {R : Type} [CommRing R] {n : Nat}
    (C : LinArithDAG R n) (hWF : C.WellFormed = true) :
    (∀ M S : Nat,
      (∀ D : MultiOutLinArithDAG R n n, D.WellFormed = true →
        (∀ i : Fin n, D.toMvPolyVec i = MvPolynomial.pderiv i C.toMvPoly) →
        M ≤ D.multCost ∧ S ≤ D.size) →
      M ≤ 3 * C.multCost ∧ S ≤ 5 * C.size) ∧
    (∃ D : MultiOutLinArithDAG R n n,
      D.WellFormed = true ∧
      D.size ≤ 5 * C.size ∧
      D.multCost ≤ 3 * C.multCost ∧
      (∀ i : Fin n, D.toMvPolyVec i = MvPolynomial.pderiv i C.toMvPoly)) := by
  have hbs := baur_strassen_reverse_gradient C hWF
  dsimp only at hbs
  have hdrop := dropFirstOutput_spec (gradCircuit C) hbs.1
  set D := dropFirstOutput (gradCircuit C)
  have hD_poly : ∀ i : Fin n, D.toMvPolyVec i = MvPolynomial.pderiv i C.toMvPoly := fun i => by
    rw [hdrop.2.2.2 i, hbs.2.2.2.2.1 i]
  have hD_sz : D.size ≤ 5 * C.size := by rw [hdrop.2.1]; exact hbs.2.1
  have hD_mc : D.multCost ≤ 3 * C.multCost := by rw [hdrop.2.2.1]; exact hbs.2.2.1
  refine ⟨fun M S hlb => ?_, ⟨D, hdrop.1, hD_sz, hD_mc, hD_poly⟩⟩
  have ⟨hM, hS⟩ := hlb D hdrop.1 hD_poly
  exact ⟨hM.trans hD_mc, hS.trans hD_sz⟩

/-- **Strassen `Ω(n log n)` Lower Bound for Power Sums in `IdealProofSystem.AlgCircuit`:**
Every well-formed single-output `C : AlgCircuit F n` (`n ≥ 1`, `[CharZero F]`) computing
`∑ i : Fin n, X_i ^ (n + 1)` obeys `n ^ n ≤ 2 ^ (3 * (LinArithDAG.ofAlgCircuit C).multCost)`
and `n * Real.logb 2 n ≤ 3 * C.numGates ≤ 3 * C.size`. -/
theorem strassen_powerSum_algCircuit_n_log_n_lb {F : Type} [Field F] [CharZero F] {n : Nat}
    (hn : 1 ≤ n) (C : PNP.IdealProofSystem.AlgCircuit F n) (hWF : C.WellFormed = true)
    (hpow : C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (n + 1)) :
    n ^ n ≤ 2 ^ (3 * (LinArithDAG.ofAlgCircuit C).multCost) ∧
    (n : ℝ) * Real.logb 2 n ≤ 3 * (C.numGates : ℝ) ∧
    3 * (C.numGates : ℝ) ≤ 3 * (C.size : ℝ) := by
  have hL_wf : (LinArithDAG.ofAlgCircuit C).WellFormed = true := by
    rw [LinArithDAG.ofAlgCircuit_wellFormed]; exact hWF
  have hL_poly : (LinArithDAG.ofAlgCircuit C).toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (n + 1) := by
    rw [LinArithDAG.ofAlgCircuit_toMvPoly]; exact hpow
  have hstr := strassen_powerSum_n_log_n_lb hn (LinArithDAG.ofAlgCircuit C) hL_wf hL_poly
  refine ⟨hstr.1, ?_, ?_⟩
  · have hle := hstr.2.1.trans hstr.2.2
    rwa [LinArithDAG.ofAlgCircuit_size] at hle
  · have hle : C.numGates ≤ C.size := Nat.le_succ _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)

/-- **Strassen `Ω(n log n)` Lower Bound for Elementary Symmetric Polynomials in `AlgCircuit`:**
Every well-formed `C : AlgCircuit F (2 * m)` (`m ≥ 2`, `[CharZero F]`) computing
`MvPolynomial.esymm (Fin (2 * m)) F (m + 1)` obeys
`m! ≤ (2 * m)! / 2^m ≤ 2 ^ (3 * (LinArithDAG.ofAlgCircuit C).multCost)` and
`(m - m / 2) * Real.logb 2 (m / 2 : ℕ) ≤ 3 * C.numGates ≤ 3 * C.size`. -/
theorem strassen_esymm_algCircuit_n_log_n_lb {F : Type} [Field F] [CharZero F] {m : Nat}
    (hm : 2 ≤ m) (C : PNP.IdealProofSystem.AlgCircuit F (2 * m)) (hWF : C.WellFormed = true)
    (hEsymm : C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1)) :
    m.factorial ≤ (2 * m).factorial / (2 ^ m) ∧
    (2 * m).factorial / (2 ^ m) ≤ 2 ^ (3 * (LinArithDAG.ofAlgCircuit C).multCost) ∧
    ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.numGates : ℝ) ∧
    3 * (C.numGates : ℝ) ≤ 3 * (C.size : ℝ) := by
  have hL_wf : (LinArithDAG.ofAlgCircuit C).WellFormed = true := by
    rw [LinArithDAG.ofAlgCircuit_wellFormed]; exact hWF
  have hL_poly : (LinArithDAG.ofAlgCircuit C).toMvPoly =
      MvPolynomial.esymm (Fin (2 * m)) F (m + 1) := by
    rw [LinArithDAG.ofAlgCircuit_toMvPoly]; exact hEsymm
  have hstr := strassen_esymm_single_n_log_n hm (LinArithDAG.ofAlgCircuit C) hL_wf hL_poly
  refine ⟨hstr.1, hstr.2.1, ?_, ?_⟩
  · have hle := hstr.2.2
    rwa [LinArithDAG.ofAlgCircuit_size] at hle
  · have hle : C.numGates ≤ C.size := Nat.le_succ _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)

/-- **Unified Strassen Unconditional `Ω(n log n)` Lower-Bound Suite
(`strassen_unconditional_n_log_n_suite`):**
Collects all unconditional general arithmetic circuit lower bounds:
1. Monomial powers `(X_0^d, ..., X_{n-1}^d)` (`d ^ n ≤ 2 ^ C.multCost` and `n * log_2 d ≤ C.size`);
2. Simultaneous power sums `(p_1, ..., p_n)` (`n! ≤ 2 ^ C.multCost`);
3. Single power sum `∑ i, X_i ^ (n + 1)` (`n * log_2 n ≤ 3 * C.size`, on `LinArithDAG` & `AlgCircuit`);
4. Single elementary symmetric polynomial `esymm (Fin (q * m)) F (m + 1)` (`(q * m)! / q!^m ≤
   2 ^ (3 * C.multCost)` and `q = 2` `Ω(n log n)` bound on `LinArithDAG` & `AlgCircuit`). -/
theorem strassen_unconditional_n_log_n_suite :
    (∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d → (d : F) ≠ 0 →
      ∀ (C : MultiOutLinArithDAG F n n), C.WellFormed = true →
      (∀ j : Fin n, C.toMvPolyVec j = MvPolynomial.X j ^ d) →
      d ^ n ≤ 2 ^ C.multCost ∧ (n : ℝ) * Real.logb 2 d ≤ (C.size : ℝ)) ∧
    (∀ {F : Type} [Field F] [CharZero F] {n : Nat} (C : MultiOutLinArithDAG F n n),
      C.WellFormed = true →
      (∀ j : Fin n, C.toMvPolyVec j = ∑ i : Fin n, MvPolynomial.X i ^ (j.val + 1)) →
      n.factorial ≤ 2 ^ C.multCost) ∧
    (∀ {F : Type} [Field F] [CharZero F] {n : Nat}, 1 ≤ n →
      (∀ (C : LinArithDAG F n), C.WellFormed = true →
        C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (n + 1) →
        n ^ n ≤ 2 ^ (3 * C.multCost) ∧ (n : ℝ) * Real.logb 2 n ≤ 3 * (C.size : ℝ)) ∧
      (∀ (C : PNP.IdealProofSystem.AlgCircuit F n), C.WellFormed = true →
        C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (n + 1) →
        (n : ℝ) * Real.logb 2 n ≤ 3 * (C.size : ℝ))) ∧
    (∀ {F : Type} [Field F] [CharZero F] {q m : Nat}, 2 ≤ q → 1 ≤ m →
      ∀ (C : LinArithDAG F (q * m)), C.WellFormed = true →
      C.toMvPoly = MvPolynomial.esymm (Fin (q * m)) F (m + 1) →
      (q * m).factorial / (q.factorial ^ m) ≤ 2 ^ (3 * C.multCost)) ∧
    (∀ {F : Type} [Field F] [CharZero F] {m : Nat}, 2 ≤ m →
      (∀ (C : LinArithDAG F (2 * m)), C.WellFormed = true →
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
        m.factorial ≤ 2 ^ (3 * C.multCost) ∧
        ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ)) ∧
      (∀ (C : PNP.IdealProofSystem.AlgCircuit F (2 * m)), C.WellFormed = true →
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
        ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ n d hd hdF C hWF hpow
    have hr := strassen_monomial_powers_real_lb hd hdF C hWF hpow
    exact ⟨strassen_monomial_powers_mult_lb hd hdF C hWF hpow, hr.1.trans hr.2⟩
  · intro F _ _ n C hWF hpow
    exact strassen_simultaneous_powerSums_lb C hWF hpow
  · intro F _ _ n hn
    refine ⟨fun C hWF hpow => ?_, fun C hWF hpow => ?_⟩
    · have h := strassen_powerSum_n_log_n_lb hn C hWF hpow
      exact ⟨h.1, h.2.1.trans h.2.2⟩
    · have h := strassen_powerSum_algCircuit_n_log_n_lb hn C hWF hpow
      exact h.2.1.trans h.2.2
  · intro F _ _ q m hq hm C hWF hEsymm
    exact strassen_esymm_single_lb hq hm C hWF hEsymm
  · intro F _ _ m hm
    refine ⟨fun C hWF hEsymm => ?_, fun C hWF hEsymm => ?_⟩
    · have h := strassen_esymm_single_n_log_n hm C hWF hEsymm
      exact ⟨h.1.trans h.2.1, h.2.2⟩
    · have h := strassen_esymm_algCircuit_n_log_n_lb hm C hWF hEsymm
      exact h.2.2.1.trans h.2.2.2

/-! ## Section 3: Morgenstern `Θ(N log N)` Bounded-Coefficient Linear Dichotomy -/

/-- **Morgenstern `Θ(N log N)` Linear-Circuit Tight Dichotomy (`morgenstern_linear_tight_dichotomy`):**
Combines Morgenstern's (*J. ACM* 1973) determinant potential inequality with the tight `Θ(N log N)`
Sylvester Walsh–Hadamard upper and lower bounds and the `O(N)` unbounded-coefficient contrast:
1. Determinant potential bound: `|det C.toMatrix| ≤ ∏ g ∈ C.gates, max 1 (|g.α| + |g.β|)` and
   its asymmetric `(1 + M) ^ C.size` and symmetric `(2 * M) ^ C.size` forms;
2. Tight Sylvester WHT complexity: `fastWHTCirc R k` achieves `size = k * 2 ^ k` with `{+1, -1}`
   bounded coefficients, while every unit-bounded linear circuit computing `sylvesterHad k` satisfies
   `k * 2 ^ k ≤ 2 * C.size`, and for any `1 ≤ M` over `ℝ`, `(k * 2 ^ k) / (2 * log_2 (1 + M)) ≤
   C.size`;
3. Sharp unbounded-coefficient contrast: `diagScaleCirc (fun _ => (2 ^ k : ℝ))` achieves exact linear
   size `N = 2 ^ k` with determinant `2 ^ (k * N)`, whereas any `M`-bounded circuit with the same
   determinant magnitude requires `((k : ℝ) * (N : ℝ)) * Real.log 2 ≤ (C.size : ℝ) * Real.log (1 + M)`. -/
theorem morgenstern_linear_tight_dichotomy :
    (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      {N : Nat} (C : LinFormCirc R N N), C.WellFormed = true →
      |Matrix.det C.toMatrix| ≤ (C.gates.map LinFormGate.detWeight).prod ∧
      (∀ M : R, 1 ≤ M → C.AllAsymBounded M → |Matrix.det C.toMatrix| ≤ (1 + M) ^ C.size) ∧
      (∀ M : R, 1 ≤ M → C.AllSymBounded M → |Matrix.det C.toMatrix| ≤ (2 * M) ^ C.size)) ∧
    (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (k : Nat),
      (fastWHTCirc R k).WellFormed = true ∧
      (fastWHTCirc R k).size = k * 2 ^ k ∧
      (fastWHTCirc R k).AllAsymBounded 1 ∧
      (fastWHTCirc R k).toMatrix = sylvesterHad k ∧
      (∀ C : LinFormCirc R (2 ^ k) (2 ^ k),
        C.WellFormed = true → C.AllAsymBounded 1 → C.toMatrix = sylvesterHad k →
        k * 2 ^ k ≤ 2 * C.size)) ∧
    (∀ (k : Nat) (C : LinFormCirc ℝ (2 ^ k) (2 ^ k)),
      C.WellFormed = true → ∀ M : ℝ, 1 ≤ M → C.AllAsymBounded M →
      C.toMatrix = sylvesterHad k →
      ((k : ℝ) * ((2 ^ k : Nat) : ℝ)) / (2 * Real.logb 2 (1 + M)) ≤ (C.size : ℝ)) ∧
    (∀ k : Nat,
      let N := 2 ^ k
      let D := diagScaleCirc (fun _ : Fin N => ((2 ^ k : Nat) : ℝ))
      D.WellFormed = true ∧
      D.size = N ∧
      Matrix.det D.toMatrix = (2 : ℝ) ^ (k * N) ∧
      (∀ (C : LinFormCirc ℝ N N) (M : ℝ),
        C.WellFormed = true → 1 ≤ M → C.AllAsymBounded M →
        |Matrix.det C.toMatrix| = (2 : ℝ) ^ (k * N) →
        ((k : ℝ) * (N : ℝ)) * Real.log 2 ≤ (C.size : ℝ) * Real.log (1 + M))) := by
  refine ⟨?_, ?_, ?_, morgenstern_bounded_vs_unbounded_contrast⟩
  · intro R _ _ _ N C hWF
    exact ⟨morgenstern_det_potential C hWF,
      fun M hM hb => morgenstern_det_asym_bound C hWF M hM hb,
      fun M hM hb => morgenstern_det_sym_bound C hWF M hM hb⟩
  · intro R _ _ _ k
    have hsp := fastWHTCirc_spec (R := R) k
    have hth := morgenstern_sylvester_theta_n_log_n (R := R) k
    exact ⟨hsp.1, hth.1, hsp.2.2.1, hth.2.1, hth.2.2⟩
  · intro k C hWF M hM hb hm
    exact (morgenstern_sylvester_real_lb C hWF M hM hb hm).2

/-! ## Section 4: Grand Synthesis — Algebraic Gradient, Superlinear Lower Bounds, & `VP` vs. `VNP` -/

/-- **Grand Synthesis Atlas (`algebraic_gradient_superlinear_landscape_atlas`):**
Unifies four fundamental pillars of algebraic circuit complexity into a single theorem:
1. **Pillar I — Baur–Strassen (1983) Reverse-Mode Algebraic Gradient:**
   Every well-formed `LinArithDAG`, `ArithDAG`, or `AlgCircuit` computing `f` compiles to a
   multi-output gradient circuit for `(f, ∂_0 f, ..., ∂_{n-1} f)` of size `≤ 5 * L` and
   multiplication cost `≤ 3 * L_*`, inducing the single-vs-multi-output gradient frontier reduction
   (`baur_strassen_gradient_frontier_reduction`).
2. **Pillar II — Strassen (1973) Unconditional `Ω(n log n)` Non-Linear Lower Bounds:**
   Unconditional `Ω(n log d)` / `Ω(n log n)` general arithmetic circuit lower bounds for monomial
   powers, simultaneous and single power sums, and single-output elementary symmetric polynomials
   across both `LinArithDAG` and `AlgCircuit`.
3. **Pillar III — Morgenstern (1973) `Θ(N log N)` Bounded-Coefficient Linear Dichotomy:**
   Determinant potential inequality, matching `k * 2 ^ k` Sylvester Walsh–Hadamard upper and lower
   bounds, and the sharp `O(N)` unbounded-coefficient separation.
4. **Pillar IV — Valiant `VP` vs. `VNP` Horizon, Chasms, & Multilinear Separations:**
   Direct bridge to `AlgebraicChasmAndVPBarrierAtlas` (monotone separations `mVP ⊊ mVNP` &
   `mVP ⊊ VP`, `IPS` vs. `VP ≠ VNP`, VSBR log-depth reduction, Tavenas depth-4 `ΣΠΣΠ^{[√d]}` chasm,
   GKKS depth-3 `ΣΠΣ` chasm, algebraic natural proofs barrier) and `MultilinearCircuitVsFormulaAtlas`
   (`Det ∈ VP \ MultilinearFormula_poly`, `Perm ∈ VNP \ MultilinearFormula_poly`), delineating the
   exact boundary between current unconditional `Ω(n log n)` / `Θ(N log N)` / multilinear-formula
   lower bounds and super-polynomial bounds implying `VP ≠ VNP`. -/
theorem algebraic_gradient_superlinear_landscape_atlas :
    -- Pillar I: Baur–Strassen (1983) reverse-mode algebraic gradient & frontier reduction
    ((∀ {R : Type} [CommRing R] {n : Nat} (C : LinArithDAG R n), C.WellFormed = true →
        let G := gradCircuit C
        G.WellFormed = true ∧ G.size ≤ 5 * C.size ∧ G.multCost ≤ 3 * C.multCost ∧
        G.toMvPolyVec 0 = C.toMvPoly ∧
        (∀ i : Fin n, G.toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly)) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (C : PNP.IdealProofSystem.AlgCircuit R n),
        C.WellFormed = true →
        let G := gradAlgCircuit C
        G.WellFormed = true ∧ G.size ≤ 5 * C.size ∧
        (∀ i : Fin n, G.toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly)) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (C : LinArithDAG R n), C.WellFormed = true →
        ∀ M S : Nat,
        (∀ D : MultiOutLinArithDAG R n n, D.WellFormed = true →
          (∀ i : Fin n, D.toMvPolyVec i = MvPolynomial.pderiv i C.toMvPoly) →
          M ≤ D.multCost ∧ S ≤ D.size) →
        M ≤ 3 * C.multCost ∧ S ≤ 5 * C.size)) ∧
    -- Pillar II: Strassen (1973) unconditional `Ω(n log n)` non-linear circuit lower bounds
    ((∀ {F : Type} [Field F] {n d : Nat}, 1 ≤ d → (d : F) ≠ 0 →
        ∀ (C : MultiOutLinArithDAG F n n), C.WellFormed = true →
        (∀ j : Fin n, C.toMvPolyVec j = MvPolynomial.X j ^ d) →
        d ^ n ≤ 2 ^ C.multCost ∧ (n : ℝ) * Real.logb 2 d ≤ (C.size : ℝ)) ∧
      (∀ {F : Type} [Field F] [CharZero F] {n : Nat}, 1 ≤ n →
        ∀ (C : PNP.IdealProofSystem.AlgCircuit F n), C.WellFormed = true →
        C.toMvPoly = ∑ i : Fin n, MvPolynomial.X i ^ (n + 1) →
        (n : ℝ) * Real.logb 2 n ≤ 3 * (C.size : ℝ)) ∧
      (∀ {F : Type} [Field F] [CharZero F] {m : Nat}, 2 ≤ m →
        ∀ (C : PNP.IdealProofSystem.AlgCircuit F (2 * m)), C.WellFormed = true →
        C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
        m.factorial ≤ 2 ^ (3 * (LinArithDAG.ofAlgCircuit C).multCost) ∧
        ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ))) ∧
    -- Pillar III: Morgenstern (1973) `Θ(N log N)` bounded-coefficient linear dichotomy
    ((∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (k : Nat),
        (fastWHTCirc R k).WellFormed = true ∧ (fastWHTCirc R k).size = k * 2 ^ k ∧
        (fastWHTCirc R k).AllAsymBounded 1 ∧ (fastWHTCirc R k).toMatrix = sylvesterHad k ∧
        (∀ C : LinFormCirc R (2 ^ k) (2 ^ k),
          C.WellFormed = true → C.AllAsymBounded 1 → C.toMatrix = sylvesterHad k →
          k * 2 ^ k ≤ 2 * C.size)) ∧
      (∀ k : Nat,
        let N := 2 ^ k
        let D := diagScaleCirc (fun _ : Fin N => ((2 ^ k : Nat) : ℝ))
        D.WellFormed = true ∧ D.size = N ∧ Matrix.det D.toMatrix = (2 : ℝ) ^ (k * N) ∧
        (∀ (C : LinFormCirc ℝ N N) (M : ℝ),
          C.WellFormed = true → 1 ≤ M → C.AllAsymBounded M →
          |Matrix.det C.toMatrix| = (2 : ℝ) ^ (k * N) →
          ((k : ℝ) * (N : ℝ)) * Real.log 2 ≤ (C.size : ℝ) * Real.log (1 + M)))) ∧
    -- Pillar IV: Valiant `VP` vs. `VNP` chasm triggers & multilinear separations
    ((∀ (F : Type) [Field F],
        PNP.IdealProofSystem.InVP F (detFamily F) ∧
        ¬ InMultilinearFormulaPoly F (detFamily F) ∧
        PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
        ¬ InMultilinearFormulaPoly F (PNP.IdealProofSystem.permanentFamily F)) ∧
      (∀ {F : Type} [CommRing F] (P : PNP.IdealProofSystem.PolyFamily F),
        PNP.IdealProofSystem.InVNP F P →
        ∀ (d : Nat → Nat),
        (∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) →
        (∀ c : Nat, ∃ N : Nat, ∀ D4 : PNP.AgrawalVinayDepth4Chasm.Depth4SPSP F (P.numVars N),
          D4.IsHomogeneous (d N) →
          D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) →
          D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X →
          (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) < D4.size) →
        ¬ PNP.IdealProofSystem.InVP F P ∧ PNP.IdealProofSystem.VPNeVNP F) ∧
      (∀ F : PNP.IdealProofSystem.ExplicitUnsatCNFFamily,
        PNP.IdealProofSystem.RequiresSuperpolyIPS ℚ F →
        PNP.IdealProofSystem.VNPNotInAlgPolySize ℚ ∧ PNP.IdealProofSystem.VPNeVNP ℚ)) := by
  have hstr := strassen_unconditional_n_log_n_suite
  have hmorg := morgenstern_linear_tight_dichotomy
  have htrig := vp_ne_vnp_conditional_chasm_suite
  refine ⟨⟨fun C hWF => ?_, fun C hWF => ?_, fun C hWF => ?_⟩,
    ⟨hstr.1, ?_, ?_⟩,
    ⟨hmorg.2.1, hmorg.2.2.2⟩,
    ⟨?_, fun P hVNP d hhom hlb =>
      PNP.AgrawalVinayDepth4Chasm.chasm_at_depth4_implies_vp_ne_vnp P hVNP d hhom hlb,
      htrig.1⟩⟩
  · have h := baur_strassen_reverse_gradient C hWF
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · have h := algCircuit_reverse_gradient C hWF
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.1⟩
  · exact (baur_strassen_gradient_frontier_reduction C hWF).1
  · intro F _ _ n hn C hWF hpow
    exact (hstr.2.2.1 hn).2 C hWF hpow
  · intro F _ _ m hm C hWF hEsymm
    have h := strassen_esymm_algCircuit_n_log_n_lb hm C hWF hEsymm
    exact ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩
  · intro F _
    have hp := perm_in_vnp_not_in_multilinear_formula_poly F
    exact ⟨detFamily_inVP F, detFamily_not_inMultilinearFormulaPoly F, hp.1, hp.2⟩

end PNP.AlgebraicGradientAndSuperlinearAtlas
