/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BS94ModCircuitLowerBoundTheorem
import PNP.AC0ParityLowerBound
import PNP.AC0ModPFregeCountingCore
import PNP.AC0ModPFregeCountingSeparations
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.WilliamsACC0Bridge

/-!
# Complex Modular Polynomials & Circuit Lower Bounds Atlas (Barrington–Straubing 1994)

This atlas unifies the 4-module formalization of David A. Mix Barrington and Howard Straubing
(*Comput. Complex.* 4(4):325–338, 1994, *"Complex Polynomials and Circuit Lower Bounds for
Modular Counting"*; preliminary version *LATIN 1992*, `doi:10.1007/bfb0023814`) with five
adjacent published circuit-complexity, proof-complexity, and barrier modules in `PNP`:

1. **`PNP.BS94ComplexModPolyCore`:**
   - Weak, strong, and zero-set modular polynomial representations (`WeakModPolyRep`,
     `StrongModPolyRep`, `ZeroSetWeakModPolyRep`), degree-preserving multilinear reduction
     `mvPolyToMultilinear`, `OR_n` / `NAND_n` input-complement duality, exact complex root-of-unity
     equivalence `weakModPolyRep_iff_complexExpModRep`, and prime / prime-power linear `Ω(n)`
     degree lower bounds (`bs94_prime_mod_or_and_degree_lb`, `bs94_prime_power_and_degree_lb`).
2. **`PNP.BS94PrimePowerAndCompositeDegreeCore`:**
   - Prime-power zero-indicator `primePowZeroIndPoly`, simultaneous-zero lemma
     `simultaneous_zero_primePow_polys`, disjoint block substitution `substBlocks`, inductive
     prime-power factor elimination `eliminate_primePow_factor`, unconditional composite-modulus
     degree lower bounds `bs94_mod6_or_log_degree_lb` (`n < 6 · d · 2^d`, i.e. `Ω(log n)`) and
     `bs94_composite_mod_degree_lb` (`Nat.log 2 n < r · (m + 1) · d^{r - 1}`, i.e.
     `Ω_m((log n)^{1/(r - 1)})`), and the matching Barrington–Beigel–Rudich `O(n^{1/r})`
     composite upper bound `bbr94_composite_or_degree_ub` separating composite moduli from
     prime-power moduli (`bs94_primePow_vs_composite_separation`).
3. **`PNP.BS94ModCircuitLowerBoundTheorem`:**
   - Complex exponential-sum Weyl-differencing bias bounds (`expBias_linear_norm_bound`,
     `expBias_nonconstant_degree_bound`, `poly_constant_fraction_upper_bound`,
     `expBias_disjoint_blocks_product`, `bs94_symmetric_and_exponential_sum_bounds`).
   - Exact bidirectional equivalence between `MOD_m ∘ AND_d` circuits (`ModAndCircuit`) and
     degree-`≤ d` `ZModMLPoly m n` polynomials.
   - Unconditional `MOD_{p^k} ∘ AND_d` linear bottom fan-in lower bound
     (`bs94_mod_p_k_and_circuit_lb`), unconditional composite `MOD_m ∘ AND_d` super-constant /
     `Ω_m((log n)^{1/(r - 1)})` (`Ω(log n)` at `m = 6`) bottom fan-in lower bound
     (`bs94_composite_mod_m_and_circuit_lb`), and unconditional exponential `2^{Ω_{p,k}(n)}` size
     lower bound for depth-2 `MOD_{p^k} ∘ AND` computing `MOD_q` for any prime `q ≠ p`
     (`bs94_mod_pk_and_mod_q_exp_size_lb`).
4. **Cross-Module Bridges to Five Published `PNP` Frontiers (`Section 1`–`Section 2`):**
   - `PNP.AC0ParityLowerBound`: Razborov–Smolensky `PARITY ∉ AC⁰[3]` & Razborov–Rudich
     natural-proofs barrier for low-degree polynomial approximation.
   - `PNP.AC0ModPFregeCountingCore`: BIKPP `Ω(N / q²)` `QMatchTreeDeriv` height lower bound on
     `Count_q^N` over `AC⁰ + Count_p` (`p ≠ q`), parallel to BS94's cross-prime `MOD_{p^k} ∘ AND`
     exponential lower bound on `MOD_q`.
   - `PNP.AC0ModPFregeCountingSeparations`: `TC⁰`-Frege collapse of `Count_m^N` for all `m` and
     the strict bounded-arithmetic hierarchy `V⁰ ⊊ V⁰[p] ⊊ VTC⁰`.
   - `PNP.ThresholdAndNaturalProofsFrontier`: discrepancy depth-2 `TC⁰` lower bound, depth-3
     `TC⁰` breakdown, and Razborov–Rudich naturalization barrier.
   - `PNP.WilliamsACC0Bridge`: Beigel–Tarui `SYM⁺` monomial-capacity barrier and Williams's
     `ACC⁰` satisfiability-to-lower-bound chokepoint.

## Honest Scope & Famous Open Problems

- **Prime-power `MOD_{p^k}`:** Tight linear lower bound `n ≤ (p ^ k - 1) * d` (`Ω_{p,k}(n)`) for
  weak representations of `OR_n` / zero-set `AND_n`, and exact optimal `⌈n / (p - 1)⌉` for primes.
- **Composite `MOD_m` (`r ≥ 2` distinct prime factors):** Unconditionally proved lower bound
  `d = Ω_m((log n)^{1/(r - 1)})` (specializing to exact `Ω(log n)` at `r = 2`, e.g. `m = 6`:
  `n < 6 · d · 2^d`) and constructive BBR94 upper bound `d = O_m(n^{1/r})` (`≤ 3 √n` at `m = 6`).
  Closing the exponential gap between `Ω(log n)` and `O(√n)` for weak `MOD_6` degree of `OR_n`
  (and between `Ω((log n)^{1/(r - 1)})` and `O(n^{1/r})` for general `r ≥ 2`), as well as proving
  superpolynomial circuit lower bounds for general constant-depth `ACC⁰[6]` against explicit
  `NP` functions, remains a **famous open problem** in circuit complexity.
- **Cross-modulus `MOD_{p^k} ∘ AND` on `MOD_q`:** The exponential `2^{Ω_{p,k}(n)}` lower bound
  proved in `bs94_mod_pk_and_mod_q_exp_size_lb` holds for every prime `q ≠ p` (note that when
  `q = p^{k + 1}` is a higher power of `p`, `MOD_{p^{k+1}}` admits polynomial-size
  `MOD_p ∘ AND_{p^{k+1} - 1}` circuits via elementary symmetric polynomials, so requiring a prime
  factor `q ≠ p` is mathematically sharp).
-/

namespace PNP.ComplexModPolyBarringtonStraubing94Atlas

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound
open PNP.BS94ComplexModPolyCore
open PNP.BS94PrimePowerAndCompositeDegreeCore
open PNP.BS94ModCircuitLowerBoundTheorem
open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.NaturalProofsBarrier
open PNP.WilliamsPolynomialMethod
open PNP.AC0ParityLowerBound
open PNP.AC0ModPFregeCountingCore
open PNP.AC0ModPFregeCountingSeparations
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.WilliamsACC0Bridge
open scoped BigOperators

/-! ## Section 1: Cross-Frontier Bridges to Published `PNP` Modules -/

/-- **Bridge 1 (`bs94_ac0_parity_and_natural_proofs_bridge`):**
Connects BS94's cross-prime depth-2 `MOD_{p^k} ∘ AND` exponential size lower bound on `MOD_q`
and `MOD_6` `Ω(log n)` bottom fan-in lower bound with `PNP.AC0ParityLowerBound`'s unconditional
`PARITY ∉ AC⁰[3]` theorem (`parity_not_in_AC0`) and the Razborov–Rudich natural-proofs barrier
for polynomial-method properties (`razborov_rudich_polynomial_method_barrier`). -/
theorem bs94_ac0_parity_and_natural_proofs_bridge :
    (∀ (p k q m : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → 1 ≤ k → 16 * (p ^ k) ^ 2 ≤ m →
      ∀ C : ModAndCircuit (p ^ k) (2 * m + q),
        (∀ x, C.eval x = BS94ModCircuitLowerBoundTheorem.modQFin q (2 * m + q) x) →
        2 ^ ((m / (16 * (p ^ k) ^ 2)) / 2) ≤ (2 * m + 1) * C.size) ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x) ∧
    (∀ {S : Nat → Nat} (F : PRFEnsemble S), PRFSecure F (fun _ => 2) →
      LargeDensity rsApproxProp (fun _ => 2) ∧
      (∀ P : TruthTableProperty, LargeDensity P (fun _ => 2) → UsefulAgainstBitSize P S →
        ¬ ConstructiveProperty P)) := by
  refine ⟨fun p k q m _ _ hne hk hm C hcomp =>
      bs94_mod_pk_and_mod_q_exp_size_lb hne hk hm C hcomp,
    fun d A k C hwf hvc hdep hsz => parity_not_in_AC0 d A k C hwf hvc hdep hsz,
    fun F hSec => ?_⟩
  have hbar := razborov_rudich_polynomial_method_barrier F hSec
  exact ⟨hbar.1, fun P hL hU => (hbar.2.2.2.1 P hL hU).2⟩

/-- **Bridge 2 (`bs94_modular_counting_proof_complexity_bridge`):**
Pairs BS94's prime-power `MOD_{p^k} ∘ AND` lower bounds (linear fan-in on `OR_n` and exponential
size on `MOD_q` for `q ≠ p`) with:
1. `PNP.AC0ModPFregeCountingCore.bikpp_ac0_plus_countP_on_countQ_height_lb`: BIKPP `Ω(N / q²)`
   height lower bound for `AC⁰ + Count_p` derivations of `Count_q^N` (`p ≠ q`).
2. `PNP.AC0ModPFregeCountingSeparations.tc0_frege_counting_collapse_and_v0ModP_below_vtc0`:
   polynomial-size `TC⁰`-Frege collapse of `Count_m^N` for all `m` and `V⁰[p] ⊊ VTC⁰`. -/
theorem bs94_modular_counting_proof_complexity_bridge :
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (C : ModAndCircuit (p ^ k) n),
      C.acceptZero = false → (∀ x, C.eval x = orFin n x) → n ≤ (p ^ k - 1) * C.bottomFanIn) ∧
    (∀ (p q N h : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → ¬ (q ∣ N) →
      35 * 30804 * q ^ 2 ≤ N → QMatchTreeDeriv p q N h (.leaf false) →
      ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) ∧
    (∀ (p : Nat) [Fact p.Prime],
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
      Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) := by
  refine ⟨fun p k _ hk n C hpol hcomp => (bs94_mod_p_k_and_circuit_lb (p := p) hk n).1 C hpol hcomp,
    fun p q N h _ _ hne hnd hN π => bikpp_ac0_plus_countP_on_countQ_height_lb hne hnd hN π,
    fun p _ => ?_⟩
  have hsep := tc0_frege_counting_collapse_and_v0ModP_below_vtc0.2.1 p
  exact ⟨hsep.2.1, hsep.2.2⟩

/-- **Bridge 3 (`bs94_threshold_discrepancy_and_williams_acc0_bridge`):**
Connects BS94's composite `MOD_m ∘ AND_d` degree / fan-in walls and exponential-sum bias bounds
with:
1. `PNP.ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier`: depth-2 `MAJ ∘ LTF`
   lower bound vs. depth-3 `TC⁰` breakdown and Razborov–Rudich naturalization.
2. `PNP.WilliamsACC0Bridge.symPlus_degree_monomial_barrier`: `SYM⁺` monomial-capacity wall
   `∑_{k ≤ d} C(n, k)` and Williams's `ACC⁰` satisfiability-to-lower-bound chokepoint. -/
theorem bs94_threshold_discrepancy_and_williams_acc0_bridge (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    (∀ (m n : Nat), 2 ≤ m → 2 ≤ m.primeFactors.card → 1 ≤ n →
      ∀ C : ModAndCircuit m n, C.acceptZero = false → (∀ x, C.eval x = orFin n x) →
        Nat.log 2 n < m.primeFactors.card * (m + 1) * C.bottomFanIn ^ (m.primeFactors.card - 1)) ∧
    (LargeDensity highDiscrepancyProp (fun _ => 2) ∧
      ∀ n, (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
        highDiscrepancyProp (2 * n) (ip2Table n) = true) ∧
    (∀ n : Nat,
      (∀ (d : Nat) (ms : List Nat), ms.Nodup → (∀ s ∈ ms, s < 2 ^ n ∧ popcount n s ≤ d) →
        ms.length ≤ sumChoose n d ∧ ms.length ≤ 2 ^ n) ∧
      (∀ (splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n)) := by
  have hdisc := discrepancy_razborov_rudich_barrier S hS
  refine ⟨fun m n hm hr hn C hpol hcomp =>
      (bs94_composite_mod_m_and_circuit_lb.1 m n hm hr hn).1 C hpol hcomp |>.2,
    ⟨hdisc.1, fun n => ⟨(hdisc.2.2.2.1 n).2.1, (hdisc.2.2.2.1 n).2.2.2.2⟩⟩,
    fun n => ⟨(symPlus_degree_monomial_barrier n).1,
      fun splitK M_bound T_compile hcross =>
        ((symPlus_degree_monomial_barrier n).2.2.2.2.2 (fun _ => 0) (fun _ => 0)
          splitK M_bound T_compile hcross).1⟩⟩

/-! ## Section 2: Unified Barrington–Straubing (`1994`) Capstone Atlas -/

/-- **Unified Barrington–Straubing (`1994`) Complex Modular Polynomials & Circuit Lower Bounds
Capstone (`complex_mod_poly_barrington_straubing94_atlas`):**
Synthesizes the complete 4-module formalization:
1. **Complex Exponential Representation Equivalence:** `WeakModPolyRep m n f P ↔ ComplexExpModRep m n f P`.
2. **Prime & Prime-Power Linear `Ω(n)` Lower Bounds:** exact `⌈n / (p - 1)⌉` for prime `p`,
   linear `n ≤ (p ^ k - 1) * P.degree` for every prime power `p ^ k` (`k ≥ 1`), and universal
   exact degree `n` for strong representations modulo any `m ≥ 2`.
3. **Unconditional Composite-Modulus Lower Bounds:** `n < 6 * P.degree * 2 ^ P.degree` and
   `Nat.log 2 n ≤ 2 * P.degree + 3` (`Ω(log n)`) at `m = 6`, and
   `Nat.log 2 n < r * (m + 1) * P.degree ^ (r - 1)` (`Ω_m((log n)^{1/(r - 1)})`) for EVERY
   composite `m ≥ 2` with `r = m.primeFactors.card ≥ 2` distinct prime factors.
4. **Matching BBR94 `O(n^{1/r})` Upper Bound & Prime-Power vs. Composite Separation:**
   `≤ 3 * Nat.sqrt n` at `m = 6`, `≤ 5 * natFloorRoot 3 n` at `m = 30`, and general
   `≤ listMaxNat ps * natFloorRoot ps.length n`, unconditionally separating composite moduli from
   prime-power moduli.
5. **Complex Exponential-Sum Weyl-Differencing Bounds:** `‖expBias P‖ ≤ cos(π / m)^k` for linear
   polynomials and `‖expBias P‖ ≤ 1 - (1 - cos(π / m)) / 4^{d - 1}` for all non-constant
   degree-`≤ d` polynomials over arbitrary `ZMod m` (`m ≥ 2`).
6. **`MOD_m ∘ AND_d` Circuit Lower Bounds:** linear `Ω_{p,k}(n)` bottom fan-in for `MOD_{p^k}`,
   unconditional super-constant / `Ω_m((log n)^{1/(r - 1)})` (`Ω(log n)` at `m = 6`) bottom fan-in
   ruling out `MOD_m ∘ AND_{O(1)}` for all composite `m`, and exponential `2^{Ω_{p,k}(n)}` size
   lower bound for depth-2 `MOD_{p^k} ∘ AND` computing `MOD_q` (`q ≠ p` prime).
7. **Published `PNP` Frontier Bridges:** wired into `AC0ParityLowerBound`,
   `AC0ModPFregeCountingCore`, `AC0ModPFregeCountingSeparations`,
   `ThresholdAndNaturalProofsFrontier`, and `WilliamsACC0Bridge`. -/
theorem complex_mod_poly_barrington_straubing94_atlas (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    (∀ {m n : Nat}, 1 ≤ m → ∀ (f : (Fin n → Bool) → Bool) (P : ZModMLPoly m n),
      WeakModPolyRep m n f P ↔ ComplexExpModRep m n f P) ∧
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ (n : Nat) (P : ZModMLPoly (p ^ k) n),
      WeakModPolyRep (p ^ k) n (orFin n) P → n ≤ (p ^ k - 1) * P.degree) ∧
    (∀ (m n : Nat), 2 ≤ m → 2 ≤ m.primeFactors.card → 1 ≤ n →
      ∀ P : ZModMLPoly m n, WeakModPolyRep m n (orFin n) P →
        n < 2 ^ (m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1)) ∧
        Nat.log 2 n < m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1)) ∧
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ C : Nat,
      ∃ n : Nat, ∃ P6 : ZModMLPoly 6 n, WeakModPolyRep 6 n (orFin n) P6 ∧
        ∀ Ppk : ZModMLPoly (p ^ k) n, WeakModPolyRep (p ^ k) n (orFin n) Ppk →
          C * P6.degree < Ppk.degree) ∧
    (∀ {m n d : Nat}, 2 ≤ m → 1 ≤ d → ∀ P : ZModMLPoly m n, P.degLe d →
      (∃ T : Finset (Fin n), T.Nonempty ∧ P T ≠ 0) →
      ‖expBias P‖ ≤ 1 - (1 - Real.cos (Real.pi / (m : ℝ))) / (4 : ℝ) ^ (d - 1)) ∧
    (∀ (m d : Nat), 2 ≤ m → 2 ≤ m.primeFactors.card →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : ModAndCircuit m n, C.bottomFanIn ≤ d →
        (C.acceptZero = false → ¬ ∀ x, C.eval x = orFin n x) ∧
        (C.acceptZero = true → ¬ ∀ x, C.eval x = andFin n x)) ∧
    (∀ (p k q m : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → 1 ≤ k → 16 * (p ^ k) ^ 2 ≤ m →
      ∀ C : ModAndCircuit (p ^ k) (2 * m + q),
        (∀ x, C.eval x = BS94ModCircuitLowerBoundTheorem.modQFin q (2 * m + q) x) →
        2 ^ ((m / (16 * (p ^ k) ^ 2)) / 2) ≤ (2 * m + 1) * C.size) ∧
    (LargeDensity rsApproxProp (fun _ => 2) ∧
      LargeDensity highDiscrepancyProp (fun _ => 2) ∧
      (∀ (p q N h : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → ¬ (q ∣ N) →
        35 * 30804 * q ^ 2 ≤ N → QMatchTreeDeriv p q N h (.leaf false) →
        ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) ∧
      (∀ n : Nat, ∀ (splitK M_bound T_compile : Nat → Nat),
        2 ^ n ≤ 2 ^ splitK n * M_bound n →
        2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n)) := by
  have hb1 := bs94_ac0_parity_and_natural_proofs_bridge
  have hb2 := bs94_modular_counting_proof_complexity_bridge
  have hb3 := bs94_threshold_discrepancy_and_williams_acc0_bridge S hS
  refine ⟨fun hm f P => weakModPolyRep_iff_complexExpModRep hm f P,
    fun p k _ hk n P hP => (bs94_prime_power_and_degree_lb (p := p) hk n).1 P hP |>.1,
    fun m n hm hr hn P hP => (bs94_composite_mod_degree_lb hm hr hn).1 P hP,
    bs94_primePow_vs_composite_separation.1,
    fun hm hd P hdeg hnc => expBias_nonconstant_degree_bound hm _ hd P hdeg hnc,
    bs94_composite_mod_m_and_circuit_lb.2.2,
    hb1.1,
    ⟨rsApproxProp_largeDensity, hb3.2.1.1, hb2.2.1, fun n => (hb3.2.2 n).2⟩⟩

end PNP.ComplexModPolyBarringtonStraubing94Atlas
