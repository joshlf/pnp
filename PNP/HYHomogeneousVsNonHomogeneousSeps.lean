/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HomogeneousFormulaDecompCore
import PNP.HYElementarySymmetricFormulaLB
import PNP.PartialDerivativeDepth3BarrierAtlas
import PNP.AlgebraicGradientAndSuperlinearAtlas
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Homogeneous Formula vs. Depth-3 & General Circuit Separations on Elementary Symmetric Polynomials

This module synthesizes the complexity separations and structural contrasts around Hrubeš and
Yehudayoff (*Comput. Complex.* 20(3):559–578, 2011, `doi:10.1007/s00037-011-0007-3`), Shpilka and
Wigderson (*Comput. Complex.* 10(1):1–27, 2001), Nisan and Wigderson (*FOCS* 1995 / *Comput.
Complex.* 6(3):217–234, 1997), and Baur–Strassen (1983) / Strassen (1973) on the elementary
symmetric polynomials `MvPolynomial.esymm (Fin n) F d` (`ESym_{n, d}`):

1. **Tight `Θ(n)` & `Θ(n²)` Complexity Bounds on `ESym` (Section 1):**
   - **Tight `Θ(n)` Degree-2 Homogeneous Formula Complexity (`esym_deg2_homog_formula_tight_theta_n`):**
     Over every field `[Field F]` with `(2 : F) ≠ 0` and `2 ≤ n`, `ESym_{n, 2}` has an explicit
     homogeneous formula of leaf-size `4 * n` and every homogeneous formula computing `ESym_{n, 2}`
     has leaf-size at least `(n - 1) / 2` (`n - 1 ≤ 2 * Φ.leafSize`).
   - **Tight `Θ(n²)` Non-Homogeneous Depth-3 `ΣΠΣ` Complexity (`esym_depth3_tight_theta_n2`):**
     Over every `[Field F] [CharZero F] [DecidableEq F]` and `2 ≤ d`, Ben-Or's non-homogeneous
     `ΣΠΣ` circuit achieves `sigmaPiSigmaGateCount = (2 * d + 1)² + 1`, matching Shpilka–Wigderson's
     unconditional lower bound `(d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ≤ 2 * sigmaPiSigmaGateCount C`
     up to a constant factor.
   - **Homogeneous Circuit vs. Homogeneous Formula Complexity (`esym_homog_formula_vs_circuit_bounds`):**
     Over every `[Field F]` and `2 ≤ d`, `ESym_{2d, d}` admits an `O(d²)` homogeneous arithmetic
     circuit (`HomogArithDAG`, at most `4 * d² + 2 * d + 1` gates), requires `Ω(d²)` homogeneous
     formula leaf-size (`(d + 1) * (d / 2) ≤ 2 * Φ.leafSize`, `d² ≤ 8 * Φ.leafSize`), and admits a
     quasipolynomial `2^{O(log² d)}` divide-and-conquer homogeneous formula of leaf-size at most
     `(2 * d) * Nat.choose (ceilLog2Nat (2 * d) + d - 1) (ceilLog2Nat (2 * d))`. (Whether
     `ESym_{2d, d}` admits a polynomial-size homogeneous *formula* remains open.)
2. **Unconditional Characteristic-Free Exponential Separation `Homog-ΣΠΣ ⊊ Homog-Formula`
   (`hy_depth3_vs_homogFormula_sep`, Section 2):**
   - Proves purely over `Nat` that for every `c, p : Nat`, there exists `d₀` such that for all
     `d ≥ d₀`, our divide-and-conquer homogeneous formula `Φ : HomogFormula F (2 * d) d` computing
     `ESym_{2d, d}` satisfies `c * Φ.leafSize ^ p < H.size` against **every** homogeneous depth-3
     circuit `H : HomogSigmaPiSigma F (2 * d) d` computing `ESym_{2d, d}` — holding over **every**
     field `[Field F]` of **any** characteristic.
   - Packages the full three-way depth-3 / formula trichotomy
     (`hy_depth3_homog_vs_nonhomog_vs_formula_trichotomy`) over `[CharZero F]`.
3. **Bridge to Baur–Strassen, Strassen, Nisan–Wigderson, & Raz (`hy_vs_strassen_gradient_bridge`,
   Section 3):**
   - Compiles any `Φ : HomogFormula F (2 * m) (m + 1)` computing `ESym_{2m, m + 1}` into a
     well-formed `AlgCircuit F (2 * m)`, simultaneously instantiating Baur–Strassen's reverse-mode
     gradient compiler (`≤ 10 * Φ.gateSize`), Strassen's `Ω(m log m)` general circuit lower bound,
     and Hrubeš–Yehudayoff's strictly stronger `Ω(m²)` homogeneous formula lower bound.
   - Contrasts the four-tier complexity landscape on `ESym` (Strassen `Ω(n log n)` general circuits,
     Hrubeš–Yehudayoff `Ω(n²)` homogeneous formulas, Shpilka–Wigderson / Ben-Or `Θ(n²)`
     non-homogeneous `ΣΠΣ`, Nisan–Wigderson `2^{Ω(n)}` homogeneous `ΣΠΣ`) alongside Raz's
     `n^{Ω(log n)}` multilinear formula lower bounds for `Det` and `Perm`.
-/

namespace PNP.HYHomogeneousVsNonHomogeneousSeps

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.BaurStrassenReverseGradientCore
open PNP.StrassenDegreeGeometrySuperlinearLB
open PNP.PartialDerivativeDepth3BarrierAtlas
open PNP.AlgebraicGradientAndSuperlinearAtlas
open PNP.MultilinearFormulaAndLogProdCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.HomogeneousFormulaDecompCore
open PNP.HYElementarySymmetricFormulaLB

/-! ## Section 1: Tight `Θ(n)` & `Θ(n²)` Bounds and Homogeneous Circuit vs. Formula Comparison -/

/-- **Tight `Θ(n)` Homogeneous Formula Complexity of `ESym_{n, 2}`
(`esym_deg2_homog_formula_tight_theta_n`):**
Over every field `[Field F]` with `(2 : F) ≠ 0` and every `2 ≤ n`:
1. `ESym_{n, 2}` has an explicit syntactic homogeneous formula of leaf-size `4 * n`;
2. Every syntactic homogeneous formula computing `ESym_{n, 2}` has `n - 1 ≤ 2 * Φ.leafSize`. -/
theorem esym_deg2_homog_formula_tight_theta_n {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 2 ≤ n) :
    (∃ Φ : HomogFormula F n 2,
      Φ.eval = MvPolynomial.esymm (Fin n) F 2 ∧ Φ.leafSize = 4 * n) ∧
    (∀ Φ : HomogFormula F n 2,
      Φ.eval = MvPolynomial.esymm (Fin n) F 2 → n - 1 ≤ 2 * Φ.leafSize) := by
  refine ⟨esym_deg2_linear_homog_formula_ub h2 (by omega), fun Φ hΦ => ?_⟩
  have h := (hy_esym_homog_formula_lb (by omega : 2 ≤ 2) hn Φ hΦ).1
  have hsub : (n - 2 + 1) * (2 / 2) = n - 1 := by omega
  rwa [hsub] at h

/-- **Tight `Θ(d²)` = `Θ(n²)` Non-Homogeneous Depth-3 `ΣΠΣ` Complexity of `ESym_{2d, d}`
(`esym_depth3_tight_theta_n2`):**
Over every `[Field F] [CharZero F] [DecidableEq F]` and every `d ≥ 2`:
1. **Ben-Or Upper Bound:** `ESym_{2d, d}` is computed by an explicit non-homogeneous
   `SigmaPiSigma F (2 * d)` circuit of top fan-in `2 * d + 1`, total gate count `(2 * d + 1)^2 + 1`,
   and sparse wire size `≤ (2 * d + 1) * (6 * d + 1)`.
2. **Shpilka–Wigderson Lower Bound:** Every unrestricted `SigmaPiSigma F (2 * d)` circuit computing
   `ESym_{2d, d}` satisfies `(d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C` and
   `(d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C`. -/
theorem esym_depth3_tight_theta_n2 (F : Type) [Field F] [CharZero F] [DecidableEq F]
    {d : Nat} (hd : 2 ≤ d) :
    (∃ C : SigmaPiSigma F (2 * d),
      C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
      C.size = 2 * d + 1 ∧
      sigmaPiSigmaGateCount C = (2 * d + 1) ^ 2 + 1 ∧
      sigmaPiSigmaSparseWireSize C ≤ (2 * d + 1) * (6 * d + 1)) ∧
    (∀ C : SigmaPiSigma F (2 * d),
      C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d →
      (d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
      (d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C) := by
  refine ⟨?_, fun C hC => sw_esym_half_deg_quadratic_lb hd C hC⟩
  obtain ⟨C, h1, h2, _, h4, h5⟩ := benOr_esym_nonhomog_depth3_ub_charZero F (2 * d) d
  exact ⟨C, h1, h2, h4, by simpa [show 3 * (2 * d) = 6 * d by omega] using h5⟩

/-- **Homogeneous Circuit vs. Homogeneous Formula Bounds for `ESym_{2d, d}`
(`esym_homog_formula_vs_circuit_bounds`):**
Over **every** field `[Field F]` of **any** characteristic and every `d ≥ 2`:
1. **Homogeneous Circuit Upper Bound (Pascal DP):** `ESym_{2d, d}` is computed by a syntactically
   homogeneous arithmetic DAG `D : HomogArithDAG F (2 * d) d` with `≤ 4 * d² + 2 * d + 1` gates.
2. **Homogeneous Formula Lower Bound (Hrubeš–Yehudayoff):** Every syntactic homogeneous formula
   `Φ : HomogFormula F (2 * d) d` computing `ESym_{2d, d}` satisfies
   `(d + 1) * (d / 2) ≤ 2 * Φ.leafSize` and `d * d ≤ 8 * Φ.leafSize`.
3. **Homogeneous Formula Upper Bound (Divide-and-Conquer):** `ESym_{2d, d}` is computed by a
   syntactic homogeneous formula of leaf-size at most
   `(2 * d) * Nat.choose (ceilLog2Nat (2 * d) + d - 1) (ceilLog2Nat (2 * d))` (`2^{O(log² d)}`). -/
theorem esym_homog_formula_vs_circuit_bounds (F : Type) [Field F] {d : Nat} (hd : 2 ≤ d) :
    (∃ D : HomogArithDAG F (2 * d) d,
      D.circuit.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
      D.circuit.numGates ≤ 4 * d ^ 2 + 2 * d + 1) ∧
    (∀ Φ : HomogFormula F (2 * d) d,
      Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
      (d + 1) * (d / 2) ≤ 2 * Φ.leafSize ∧ d * d ≤ 8 * Φ.leafSize) ∧
    (∃ Φ : HomogFormula F (2 * d) d,
      Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
      Φ.leafSize ≤ (2 * d) * Nat.choose (ceilLog2Nat (2 * d) + d - 1) (ceilLog2Nat (2 * d))) := by
  refine ⟨?_, fun Φ hΦ => hy_esym_half_deg_quadratic_lb hd Φ hΦ, ?_⟩
  · obtain ⟨D, hpol, hsz⟩ := esym_pascal_homog_dag_ub F (n := 2 * d) (d := d) (by omega)
    refine ⟨D, hpol, hsz.trans (by nlinarith)⟩
  · obtain ⟨Φ, hpol, _, hsz⟩ := esym_homog_formula_divConq_ub F (n := 2 * d) (d := d)
      (by omega) (by omega)
    exact ⟨Φ, hpol, hsz⟩

/-! ## Section 2: Unconditional Characteristic-Free Exponential Separation `Homog-ΣΠΣ ⊊ Homog-Formula` -/

/-- Elementary binomial upper bound: `Nat.choose n r ≤ n ^ r` for all `n, r : Nat`. -/
theorem choose_le_pow (n : Nat) : ∀ r : Nat, Nat.choose n r ≤ n ^ r
  | 0 => by simp
  | r + 1 => by
      have hrec := Nat.choose_succ_right_eq n r
      have hih := choose_le_pow n r
      have hmul : Nat.choose n (r + 1) * (r + 1) ≤ n ^ (r + 1) * (r + 1) := by
        calc Nat.choose n (r + 1) * (r + 1)
            = Nat.choose n r * (n - r) := hrec
          _ ≤ n ^ r * n := Nat.mul_le_mul hih (Nat.sub_le n r)
          _ = n ^ (r + 1) := (Nat.pow_succ n r).symm
          _ = n ^ (r + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ n ^ (r + 1) * (r + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- For every `m ≥ 1`, `ceilLog2Nat m ≤ m`. -/
theorem ceilLog2Nat_le_self (m : Nat) : ceilLog2Nat m ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      unfold ceilLog2Nat
      split_ifs with h
      · exact Nat.zero_le _
      · have hlt : (m + 1) / 2 < m := by omega
        have hrec := ih ((m + 1) / 2) hlt
        omega

/-- Monotonicity of `ceilLog2Nat` via powers of `2`: if `2 ^ k < n`, then `k + 1 ≤ ceilLog2Nat n`. -/
theorem succ_le_ceilLog2Nat_of_two_pow_lt {k n : Nat} (h : 2 ^ k < n) :
    k + 1 ≤ ceilLog2Nat n := by
  by_contra hlt
  have hle : ceilLog2Nat n ≤ k := by omega
  have h1 : n ≤ 2 ^ ceilLog2Nat n := le_two_pow_ceilLog2Nat n
  have h2 : 2 ^ ceilLog2Nat n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
  omega

/-- For every `d ≥ 2`, `ceilLog2Nat (2 * d) ≤ d`. -/
theorem ceilLog2Nat_two_mul_le {d : Nat} (hd : 2 ≤ d) : ceilLog2Nat (2 * d) ≤ d := by
  have hpow : ∀ m : Nat, 2 ≤ m → 2 * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        rw [Nat.pow_succ]
        omega
  have h1 : 2 ^ ceilLog2Nat (2 * d) < 2 * (2 * d) := two_pow_ceilLog2Nat_lt (by omega)
  have h2 : 2 * (2 * d) ≤ 2 ^ (d + 1) := by
    rw [Nat.pow_succ]
    have := hpow d hd
    omega
  have hlt : 2 ^ ceilLog2Nat (2 * d) < 2 ^ (d + 1) := lt_of_lt_of_le h1 h2
  have hlt_exp : ceilLog2Nat (2 * d) < d + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-- Cubic-vs-exponential domination: `m ^ 3 < 2 ^ m` for every `m ≥ 10`. -/
theorem cube_lt_two_pow {m : Nat} (hm : 10 ≤ m) : m ^ 3 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [Nat.pow_succ 2 m]
      have hpoly : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        have h1 : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by nlinarith
        nlinarith
      omega

/-- Quasipolynomial upper bound for the divide-and-conquer homogeneous formula on `ESym_{2d, d}`:
setting `k := ceilLog2Nat (2 * d)`, for `d ≥ 2`,
`(2 * d) * Nat.choose (k + d - 1) k ≤ 2 ^ (k * (k + 1))`. -/
theorem divConq_esym_quasipoly_bound {d : Nat} (hd : 2 ≤ d) :
    let k := ceilLog2Nat (2 * d)
    (2 * d) * Nat.choose (k + d - 1) k ≤ 2 ^ (k * (k + 1)) := by
  dsimp only
  set k : Nat := ceilLog2Nat (2 * d)
  have h2d_le : 2 * d ≤ 2 ^ k := le_two_pow_ceilLog2Nat (2 * d)
  have hk_le_d : k ≤ d := ceilLog2Nat_two_mul_le hd
  have hkd_le : k + d - 1 ≤ 2 ^ k := by omega
  calc (2 * d) * Nat.choose (k + d - 1) k
      ≤ 2 ^ k * (k + d - 1) ^ k := Nat.mul_le_mul h2d_le (choose_le_pow (k + d - 1) k)
    _ ≤ 2 ^ k * (2 ^ k) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkd_le k)
    _ = 2 ^ k * 2 ^ (k * k) := by rw [← Nat.pow_mul]
    _ = 2 ^ (k + k * k) := (Nat.pow_add 2 k (k * k)).symm
    _ = 2 ^ (k * (k + 1)) := by congr 1; ring

/-- **Unconditional Characteristic-Free Exponential Separation `Homog-ΣΠΣ ⊊ Homog-Formula`
(`hy_depth3_vs_homogFormula_sep`):**
Over **every** field `[Field F]` of **any** characteristic:
1. For every `d ≥ 2`, `ESym_{2d, d}` admits a `HomogFormula F (2 * d) d` of quasipolynomial
   leaf-size `≤ 2 ^ (k * (k + 1))` (`k = ceilLog2Nat (2 * d)`), whereas every homogeneous depth-3
   circuit `H : HomogSigmaPiSigma F (2 * d) d` computing `ESym_{2d, d}` satisfies
   `2 ^ (d / 2) ≤ 2 * H.size` and `2 ^ (d / 2 - 1) ≤ H.size`.
2. For every polynomial blowup `c, p : Nat`, there exists `d₀ : Nat` such that for all `d ≥ d₀`,
   `ESym_{2d, d}` is computed by a syntactic homogeneous formula `Φ : HomogFormula F (2 * d) d`
   satisfying `c * Φ.leafSize ^ p < H.size` for **every** homogeneous depth-3 circuit
   `H : HomogSigmaPiSigma F (2 * d) d` computing `ESym_{2d, d}`. -/
theorem hy_depth3_vs_homogFormula_sep (F : Type) [Field F] :
    (∀ d : Nat, 2 ≤ d →
      (∃ Φ : HomogFormula F (2 * d) d,
        Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
        Φ.leafSize ≤ (2 * d) * Nat.choose (ceilLog2Nat (2 * d) + d - 1) (ceilLog2Nat (2 * d)) ∧
        Φ.leafSize ≤ 2 ^ (ceilLog2Nat (2 * d) * (ceilLog2Nat (2 * d) + 1))) ∧
      (∀ H : HomogSigmaPiSigma F (2 * d) d,
        H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
        2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) ∧
    (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
      ∃ Φ : HomogFormula F (2 * d) d,
        Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
        ∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          c * Φ.leafSize ^ p < H.size) := by
  refine ⟨fun d hd => ⟨?_, fun H hH => nisan_wigderson_esym_half_deg_exp_lb F hd H hH⟩, ?_⟩
  · obtain ⟨Φ, hpol, _, hsz⟩ := esym_homog_formula_divConq_ub F (n := 2 * d) (d := d)
      (by omega) (by omega)
    exact ⟨Φ, hpol, hsz, hsz.trans (divConq_esym_quasipoly_bound hd)⟩
  · intro c p
    let K : Nat := max 14 (c + 16 * p + 16)
    refine ⟨2 ^ K, fun d hd => ?_⟩
    have hd2 : 2 ≤ d := by
      have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨Φ, hpol, _, hsz⟩ := esym_homog_formula_divConq_ub F (n := 2 * d) (d := d)
      (by omega) (by omega)
    refine ⟨Φ, hpol, fun H hH => ?_⟩
    have hHlb : 2 ^ (d / 2 - 1) ≤ H.size := (nisan_wigderson_esym_half_deg_exp_lb F hd2 H hH).2
    set k : Nat := ceilLog2Nat (2 * d)
    have hk_ge : K + 1 ≤ k := by
      apply succ_le_ceilLog2Nat_of_two_pow_lt
      have : 0 < 2 ^ K := Nat.pow_pos (by omega)
      omega
    have hΦ_le : Φ.leafSize ≤ 2 ^ (k * (k + 1)) := hsz.trans (divConq_esym_quasipoly_bound hd2)
    have hc_le : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
    have hlhs : c * Φ.leafSize ^ p ≤ 2 ^ (c + p * (k * (k + 1))) := by
      calc c * Φ.leafSize ^ p
          ≤ 2 ^ c * (2 ^ (k * (k + 1))) ^ p := Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hΦ_le p)
        _ = 2 ^ c * 2 ^ (k * (k + 1) * p) := by rw [← Nat.pow_mul]
        _ = 2 ^ (c + k * (k + 1) * p) := (Nat.pow_add 2 c _).symm
        _ = 2 ^ (c + p * (k * (k + 1))) := by congr 1; ring
    -- Compare exponent `c + p * (k * (k + 1))` against `d / 2 - 1`, using `2 ^ (k - 3) ≤ d / 2`.
    have h2k_lt : 2 ^ k < 4 * d := by
      simpa [show 2 * (2 * d) = 4 * d by omega] using two_pow_ceilLog2Nat_lt (n := 2 * d) (by omega)
    have hk4 : 4 ≤ k := by omega
    have hpow_split : 2 ^ k = 8 * 2 ^ (k - 3) := by
      conv_lhs => rw [show k = (k - 3) + 3 by omega, Nat.pow_add]
      ring
    have hhalf_ge : 2 ^ (k - 3) ≤ d / 2 := by
      rw [hpow_split] at h2k_lt
      omega
    have hm10 : 10 ≤ k - 3 := by omega
    have hcube : (k - 3) ^ 3 < 2 ^ (k - 3) := cube_lt_two_pow hm10
    have hexp_lt : c + p * (k * (k + 1)) < (k - 3) ^ 3 - 1 := by
      set m : Nat := k - 3
      have hk_eq : k = m + 3 := by omega
      have h1 : c ≤ m := by omega
      have h2 : 16 * p ≤ m := by omega
      have h3 : 12 ≤ m := by omega
      have hk1 : (m + 3) * (m + 4) ≤ 2 * m ^ 2 := by nlinarith
      have hprod : p * ((m + 3) * (m + 4)) ≤ p * (2 * m ^ 2) := Nat.mul_le_mul_left p hk1
      have hpm : 8 * (p * (2 * m ^ 2)) ≤ m ^ 3 := by nlinarith
      have hcm : 8 * c + 16 < 7 * m ^ 3 := by nlinarith
      rw [hk_eq, show m + 3 + 1 = m + 4 by omega]
      omega
    have hstrict : c + p * (k * (k + 1)) < d / 2 - 1 := by omega
    have hlt_pow : 2 ^ (c + p * (k * (k + 1))) < 2 ^ (d / 2 - 1) :=
      Nat.pow_lt_pow_right (by omega : 1 < 2) hstrict
    exact (lt_of_le_of_lt hlhs hlt_pow).trans_le hHlb

/-- **Three-Way Depth-3 & Homogeneous Formula Trichotomy on `ESym_{2d, d}`
(`hy_depth3_homog_vs_nonhomog_vs_formula_trichotomy`):**
Over every `[Field F] [CharZero F] [DecidableEq F]`, juxtaposes on `ESym_{2d, d}`:
1. **Non-Homogeneous `ΣΠΣ`:** tight `Θ(d²)` (Ben-Or `(2d + 1)² + 1` gates vs. Shpilka–Wigderson
   `(d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C`);
2. **Homogeneous Circuits & Homogeneous Formulas:** `O(d²)` homogeneous circuit (`HomogArithDAG`),
   `Ω(d²)` homogeneous formula lower bound (`(d + 1) * (d / 2) ≤ 2 * Φ.leafSize`), and
   quasipolynomial `2^{O(log² d)}` homogeneous formula upper bound;
3. **Homogeneous `ΣΠΣ`:** `2^{Ω(d)}` lower bound, super-polynomially separated from **both**
   non-homogeneous `ΣΠΣ` and unbounded-depth homogeneous formulas. -/
theorem hy_depth3_homog_vs_nonhomog_vs_formula_trichotomy
    (F : Type) [Field F] [CharZero F] [DecidableEq F] :
    (∀ d : Nat, 2 ≤ d →
      -- Non-homogeneous ΣΠΣ: tight Θ(d²)
      ((∃ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          C.size = 2 * d + 1 ∧
          sigmaPiSigmaGateCount C = (2 * d + 1) ^ 2 + 1) ∧
        (∀ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d →
          (d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
          (d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C)) ∧
      -- Homogeneous circuit O(d²), homogeneous formula Ω(d²) LB & 2^{O(log² d)} UB
      ((∃ D : HomogArithDAG F (2 * d) d,
          D.circuit.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          D.circuit.numGates ≤ 4 * d ^ 2 + 2 * d + 1) ∧
        (∀ Φ : HomogFormula F (2 * d) d,
          Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          (d + 1) * (d / 2) ≤ 2 * Φ.leafSize ∧ d * d ≤ 8 * Φ.leafSize) ∧
        (∃ Φ : HomogFormula F (2 * d) d,
          Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          Φ.leafSize ≤ 2 ^ (ceilLog2Nat (2 * d) * (ceilLog2Nat (2 * d) + 1)))) ∧
      -- Homogeneous ΣΠΣ: 2^{Ω(d)} LB
      (∀ H : HomogSigmaPiSigma F (2 * d) d,
        H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
        2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size)) ∧
    -- Super-polynomial separations of Homog-ΣΠΣ from both Homog-Formula and NonHomog-ΣΠΣ
    ((∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∃ Φ : HomogFormula F (2 * d) d,
          Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          ∀ H : HomogSigmaPiSigma F (2 * d) d,
            H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
            c * Φ.leafSize ^ p < H.size) ∧
      (∀ c p : Nat, ∃ d₀ : Nat, ∀ d ≥ d₀,
        ∀ H : HomogSigmaPiSigma F (2 * d) d,
          H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          c * (2 * d + 1) ^ p < H.size)) := by
  refine ⟨fun d hd => ⟨?_, ?_, fun H hH => nisan_wigderson_esym_half_deg_exp_lb F hd H hH⟩,
    ⟨(hy_depth3_vs_homogFormula_sep F).2, (homog_vs_nonhomog_depth3_exp_sep F).2⟩⟩
  · have hth := esym_depth3_tight_theta_n2 F hd
    obtain ⟨C, h1, h2, h4, _⟩ := hth.1
    exact ⟨⟨C, h1, h2, h4⟩, hth.2⟩
  · have hhc := esym_homog_formula_vs_circuit_bounds F hd
    obtain ⟨Φ, hpol, hsz⟩ := hhc.2.2
    exact ⟨hhc.1, hhc.2.1, ⟨Φ, hpol, hsz.trans (divConq_esym_quasipoly_bound hd)⟩⟩

/-! ## Section 3: Bridge to Baur–Strassen, Strassen, Nisan–Wigderson, & Raz -/

/-- **Single-Formula Bridge to Baur–Strassen Reverse Gradient & Strassen `Ω(m log m)`
(`homogFormula_esym_strassen_gradient_bridge`):**
Any syntactic homogeneous formula `Φ : HomogFormula F (2 * m) (m + 1)` (`[CharZero F]`, `2 ≤ m`)
computing `ESym_{2m, m + 1}` compiles via `Φ.toAlgCircuit` into a well-formed `AlgCircuit F (2 * m)`
that simultaneously:
1. admits a reverse-mode gradient circuit `gradAlgCircuit Φ.toAlgCircuit` of size
   `≤ 10 * Φ.gateSize` computing `(ESym_{2m, m + 1}, ∇ ESym_{2m, m + 1})`,
2. obeys Strassen's general circuit lower bound
   `((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (Φ.toAlgCircuit.size : ℝ)`,
3. obeys Hrubeš–Yehudayoff's strictly stronger quadratic homogeneous formula lower bound
   `m * ((m + 1) / 2) ≤ 2 * Φ.leafSize` (`Ω(m²)`). -/
theorem homogFormula_esym_strassen_gradient_bridge {F : Type} [Field F] [CharZero F] {m : Nat}
    (hm : 2 ≤ m) (Φ : HomogFormula F (2 * m) (m + 1))
    (hΦ : Φ.eval = MvPolynomial.esymm (Fin (2 * m)) F (m + 1)) :
    let C := Φ.toAlgCircuit
    let G := gradAlgCircuit C
    C.WellFormed = true ∧
    C.numGates ≤ 2 * Φ.gateSize ∧
    C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) ∧
    G.WellFormed = true ∧
    G.size ≤ 10 * Φ.gateSize ∧
    (∀ i : Fin (2 * m), G.toMvPolyVec i.succ = MvPolynomial.pderiv i (MvPolynomial.esymm (Fin (2 * m)) F (m + 1))) ∧
    ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ) ∧
    m * ((m + 1) / 2) ≤ 2 * Φ.leafSize := by
  have hcomp := Φ.toAlgCircuit_spec
  have hCpol : Φ.toAlgCircuit.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) :=
    hcomp.2.2.2.trans hΦ
  have hgrad := algCircuit_reverse_gradient Φ.toAlgCircuit hcomp.1
  have hstr := strassen_esymm_algCircuit_n_log_n_lb hm Φ.toAlgCircuit hcomp.1 hCpol
  have hhy := (hy_esym_homog_formula_lb (by omega : 2 ≤ m + 1) (by omega : m + 1 ≤ 2 * m) Φ hΦ).1
  have hsub : 2 * m - (m + 1) + 1 = m := by omega
  rw [hsub] at hhy
  dsimp only at hgrad ⊢
  refine ⟨hcomp.1, hcomp.2.1, hCpol, hgrad.1, ?_, ?_, hstr.2.2.1.trans hstr.2.2.2, hhy⟩
  · have h1 := hgrad.2.1
    have h2 := hcomp.2.1
    omega
  · intro i
    rw [hgrad.2.2.2.2.2.1 i, hCpol]

/-- **Four-Tier Algebraic Complexity Bridge on `ESym` & Multilinear Landscape
(`hy_vs_strassen_gradient_bridge`):**
Contrasts the four unconditional lower-bound tiers on elementary symmetric polynomials alongside
Raz's multilinear formula separations:
1. **General Unrestricted `AlgCircuit` (Strassen 1973 + Baur–Strassen 1983):** `Ω(m log m)` lower
   bound on `ESym_{2m, m + 1}` over `[CharZero F]`, paired with reverse-mode gradient compilation
   (`≤ 5 * C.size`).
2. **Unrestricted Homogeneous Formulas (Hrubeš–Yehudayoff 2011):** `Ω(d · (n - d))` (`Ω(d²)` at
   `n = 2 * d`) lower bound over **every** `[Field F]`, strictly surpassing Strassen's `Ω(n log n)`
   on homogeneous formulas.
3. **Unrestricted Non-Homogeneous Depth-3 `ΣΠΣ` (Shpilka–Wigderson 2001 vs. Ben-Or):** tight
   `Θ(d²)` gate complexity on `ESym_{2d, d}` (`(d + 1) * d / 2` LB over all fields vs.
   `(2 * d + 1)² + 1` UB over `[CharZero F]`).
4. **Homogeneous Depth-3 `ΣΠΣ` (Nisan–Wigderson 1995/1997) & Multilinear Formulas (Raz 2004/2009):**
   exponential `2^{Ω(d)}` homogeneous `ΣΠΣ` lower bound on `ESym_{2d, d}` (exponentially separated
   from homogeneous formulas and non-homogeneous `ΣΠΣ`), contrasted with Raz's `n^{Ω(log n)}`
   multilinear formula lower bounds separating `Det ∈ VP` and `Perm ∈ VNP` from
   `MultilinearFormula_poly`. -/
theorem hy_vs_strassen_gradient_bridge :
    -- Tier 1: Strassen Ω(n log n) general AlgCircuit LB & Baur-Strassen gradient compilation
    ((∀ {F : Type} [Field F] [CharZero F] {m : Nat}, 2 ≤ m →
        ∀ (C : AlgCircuit F (2 * m)), C.WellFormed = true →
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * m)) F (m + 1) →
          ((m - m / 2 : Nat) : ℝ) * Real.logb 2 ((m / 2 : Nat) : ℝ) ≤ 3 * (C.size : ℝ)) ∧
      (∀ {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n), C.WellFormed = true →
        (gradAlgCircuit C).WellFormed = true ∧
        (gradAlgCircuit C).size ≤ 5 * C.size ∧
        ∀ i : Fin n, (gradAlgCircuit C).toMvPolyVec i.succ = MvPolynomial.pderiv i C.toMvPoly)) ∧
    -- Tier 2: Hrubeš-Yehudayoff Ω(d(n-d)) homogeneous formula LB (all fields)
    (∀ (F : Type) [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
      ∀ Φ : HomogFormula F n d, Φ.eval = MvPolynomial.esymm (Fin n) F d →
        (n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize) ∧
    -- Tier 3: Shpilka-Wigderson Ω(d(n-d)) non-homogeneous ΣΠΣ LB (all fields) & Ben-Or O(d²) UB
    ((∀ (F : Type) [Field F] {n d : Nat}, 2 ≤ d → d ≤ n →
        ∀ C : SigmaPiSigma F n, C.toMvPoly = MvPolynomial.esymm (Fin n) F d →
          (n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
          (n - d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C) ∧
      (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F] {d : Nat}, 2 ≤ d →
        ∃ C : SigmaPiSigma F (2 * d),
          C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d ∧
          sigmaPiSigmaGateCount C = (2 * d + 1) ^ 2 + 1)) ∧
    -- Tier 4: Nisan-Wigderson 2^{Ω(d)} Homog-ΣΠΣ LB & Raz multilinear separations
    ((∀ (F : Type) [Field F] {d : Nat}, 2 ≤ d →
        ∀ H : HomogSigmaPiSigma F (2 * d) d, H.eval = MvPolynomial.esymm (Fin (2 * d)) F d →
          2 ^ (d / 2) ≤ 2 * H.size ∧ 2 ^ (d / 2 - 1) ≤ H.size) ∧
      (∀ (F : Type) [Field F],
        InVP F (detFamily F) ∧ ¬ InMultilinearFormulaPoly F (detFamily F) ∧
        InVNP F (permanentFamily F) ∧ ¬ InMultilinearFormulaPoly F (permanentFamily F))) := by
  refine ⟨⟨?_, ?_⟩, fun F _ n d hd hdn Φ hΦ => (hy_esym_homog_formula_lb hd hdn Φ hΦ).1,
    ⟨fun F _ n d hd hdn C hC => sw_esym_depth3_lb hd hdn C hC, ?_⟩,
    ⟨fun F _ d hd H hH => nisan_wigderson_esym_half_deg_exp_lb F hd H hH, ?_⟩⟩
  · intro F _ _ m hm C hWF hE
    have h := strassen_esymm_algCircuit_n_log_n_lb hm C hWF hE
    exact h.2.2.1.trans h.2.2.2
  · intro R _ n C hWF
    have h := algCircuit_reverse_gradient C hWF
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.1⟩
  · intro F _ _ _ d hd
    obtain ⟨C, hpol, _, hgc, _⟩ := (esym_depth3_tight_theta_n2 F hd).1
    exact ⟨C, hpol, hgc⟩
  · intro F _
    have hp := perm_in_vnp_not_in_multilinear_formula_poly F
    exact ⟨detFamily_inVP F, detFamily_not_inMultilinearFormulaPoly F, hp.1, hp.2⟩

end PNP.HYHomogeneousVsNonHomogeneousSeps
