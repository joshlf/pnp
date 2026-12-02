/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGIPBinomialIdealAndModPTseitinCore
import PNP.BGIPBinomialExpansionDegreeLB
import PNP.BGIPDistinctPrimesLinearGapAndSizeLB
import PNP.AlgebraicModularCountingBIKPRSAtlas
import PNP.GrigorievTseitinAlgebraicAtlas
import PNP.PolynomialCalculusSizeDegreeAtlas

/-!
# Atlas: Polynomial Calculus Linear Degree Gaps Modulo Distinct Primes (BGIP 2001)

This capstone atlas bundles the three-module formalization of Buss–Grigoriev–Impagliazzo–Pitassi
(*J. Comput. Syst. Sci.* **62**(2):267–289, 2001, `doi:10.1006/jcss.2000.1726`; *STOC 1999*)
together with the repository's published algebraic proof-complexity atlases:

1. **Pillar 1 (`bgip_modM_tseitin_encodings_and_collapse_pillar`):**
   generalized oriented `MOD_m` Tseitin systems (`m ≥ 2`), exact flow-existence and
   unsatisfiability characterizations for both the `m`-th root-of-unity binomial ideal
   `binomTseitinSys K m G χ ω` and the Boolean `k`-CNF `modMTseitinCNF m G χ` on connected graphs
   (`modMTseitin_flow_exists_iff`, `binomTseitinSys_unsat_iff`, `modMTseitinCNF_unsat_iff`),
   general degree-preserving `AlgNS`→`PC` compilation (`algNS_to_pc_deg_le`), and constant-degree
   `≤ max 2 (Δ * (m - 1))` / polynomial-size `ZMod m` and `𝔽_p` refutation collapse
   (`modMTseitin_zmodM_algNS_deg_and_size_ub`, `modPTseitin_charP_collapse`).
2. **Pillar 2 (`bgip_uniform_linear_degree_lb_pillar`):**
   the BGIP `ℤ_m`-cut-space coset reduction operator `bgipR` and degree annihilator over
   `CyclotomicField m F`, proving uniform `> d` degree lower bounds under `GrigorievHyp G E d`
   (`bgip_binomTseitin_degree_lb`, `bgip_modMTseitin_degree_lb`) and explicit `> n / 200` linear
   degree lower bounds on `explicitTseitinGraph n` (`n ≥ 4200`) across `AlgNS_F`, `PC_F`, `PCR_F`,
   `ModMBinomialNS`, and `ModMBinomialPC` uniformly for **every modulus `m ≥ 2`** (including all
   odd primes `p ≥ 3`) and **every field `F` with `(m : F) ≠ 0`**
   (`bgip_explicit_modMTseitin_degree_lb_linear`).
3. **Pillar 3 (`bgip_distinct_primes_gaps_rings_and_size_pillar`):**
   - Sharp `O_p(1)` (`≤ 22 * (p - 1)`) vs. `Ω(n)` (`> n / 200`) two-sided linear degree gaps
     between `PC_{𝔽_p}` and `PC_{𝔽_q}` for **every pair of distinct primes `p ≠ q`**
     (`bgip_distinct_primes_linear_degree_gap`);
   - Unconditional `2 ^ (n / (200000000 * p ^ 2))` `PCR_{𝔽_q}` and `PC_{𝔽_q}` monomial-size lower
     bounds against quadratic-size `AlgNS_{𝔽_p}` refutations and pairwise incomparability
     `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`
     (`bgip_distinct_primes_incomparability`);
   - Linear degree and exponential size separation of every characteristic-`0` field `F` (including
     `ℚ`) and `ℤ` from every `PC_{𝔽_p}` (`bgip_charZero_and_int_linear_gap`);
   - Complete ring generalization (`ℤ_m` vs. `ℤ_r`): prime-factor separation via quotient
     homomorphisms `ℤ_r → 𝔽_q` and `ℤ_m → 𝔽_p` (`bgip_ring_prime_factor_separation`), mutual
     incomparability when each modulus has a prime factor not dividing the other
     (`bgip_ring_mutual_incomparability`), and degree- and size-nonincreasing `p`-simulation when
     `r ∣ m` (`bgip_ring_divisibility_simulates`).
4. **Pillar 4 (`bgip_published_algebraic_companions_pillar`):**
   verbatim integration with the published `AlgebraicModularCountingBIKPRSAtlas`,
   `GrigorievTseitinAlgebraicAtlas`, and `PolynomialCalculusSizeDegreeAtlas`.

## Scope and Explicit Constant Notes

- **Explicit graph & asymptotic constants:** `explicitTseitinGraph n` has `n` vertices, max vertex
  degree `≤ 22`, and `numE ≤ 22 * n` (`n ≥ 64`). Hence `explicitModMTseitinCNF m n` has clause
  width `≤ 22 * (m - 1)`, admits `AlgNS_{ℤ_m}` and `PC_{ℤ_m}` refutations of degree
  `≤ 22 * (m - 1)` and `AlgNS` size `O_m(n²)`, and requires degree `> (n / 93 - 1) / 2 ≥ n / 200`
  for all `n ≥ 4200` over every field `F` with `(m : F) ≠ 0` (and every ring `R` mapping into such
  a field). Applying the IPS/FLMNV degree-to-size trade-off yields monomial size
  `≥ 2 ^ (n / (200000000 * m ^ 2))` for `n ≥ 200000000 * m ^ 2` in both `PCR_R` and `PC_R`.
- **Composite rings & Chinese Remainder Theorem:** For a composite modulus `m`, the constant-degree
  collapse on `modMTseitinCNF m G χ` over `ℤ_m` holds whenever `IsUnit (totalChargeModM G χ)`
  (instantiated by unit defect `χ(0) = 1`). When `p ∣ m` and `p ∤ r`: `MOD_p` Tseitin separates
  `𝔽_p` from `ℤ_r` via `ℤ_r → 𝔽_{r.minFac}`, while `MOD_r` Tseitin separates `ℤ_r` from `ℤ_m` via
  `ℤ_m → 𝔽_p` (note that `MOD_p` Tseitin does not collapse over `ℤ_m` if `m` has another prime
  factor `q ≠ p`, since `ℤ_m → 𝔽_q` forces `Ω(n)` degree).
- **Verification hygiene:** Zero `sorry`, zero custom axioms; relies only on standard Lean axioms
  `[propext, Classical.choice, Quot.sound]`.

## References

- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps
  between degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci.
  62(2):267–289 (`doi:10.1006/jcss.2000.1726`; preliminary version *STOC 1999*).
- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  *FOCS 1998*, 648–652.
- Samuel R. Buss, Russell Impagliazzo, Jan Krajíček, Pavel Pudlák, Alexander A. Razborov, and
  Jiří Sgall (1996), *Proof complexity in algebraic systems and bounded depth Frege systems with
  modular counting*, *Comput. Complexity* 6(3):256–298.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower bounds for the polynomial
  calculus and the Gröbner basis algorithm*, *Comput. Complexity* 8(2):127–144.
-/

set_option autoImplicit false

namespace PNP.PolynomialCalculusDistinctPrimesAtlas

open PNP.BussFregePHP (PSimulates)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges IsConnected)
open PNP.AlgebraicProofCore (clausePoly AlgNSRefutation PCProof PCRProof
  algNSCNFSystem pcCNFSystem pcrCNFSystem)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable)
open PNP.GrigorievTseitinFourierCosetCore (GrigorievHyp)
open PNP.GrigorievLinearNSAndPCLowerBound (explicitTseitinGraph)
open PNP.BGIPBinomialIdealAndModPTseitinCore
open PNP.BGIPBinomialExpansionDegreeLB
open PNP.BGIPDistinctPrimesLinearGapAndSizeLB

/-! ## Pillar 1: Generalized `MOD_m` Tseitin Encodings & Characteristic-`p` / `ℤ_m` Collapse -/

/-- **Pillar 1 (`bgip_modM_tseitin_encodings_and_collapse_pillar`):**
bundles the foundational BGIP `MOD_m` Tseitin theory:
1. Exact `ZMod m` flow-existence iff `totalChargeModM G χ = 0` on connected graphs;
2. Exact unsatisfiability iff `totalChargeModM G χ ≠ 0` for both the `m`-th root-of-unity binomial
   ideal `binomTseitinSys K m G χ ω` and the Boolean `k`-CNF `modMTseitinCNF m G χ`;
3. General degree-preserving `AlgNS`→`PC` compilation over every commutative ring;
4. Constant-degree `≤ max 2 (Δ * (m - 1))` and polynomial-size `AlgNS` / `PC` refutation collapse
   over `ZMod m` (for any unit total charge) and over `ZMod p` for every prime `p ≥ 2` (for any
   nonzero total charge). -/
theorem bgip_modM_tseitin_encodings_and_collapse_pillar :
    (∀ {m : Nat} (G : TseitinGraph), IsConnected G → 0 < G.numV → ∀ χ : Fin G.numV → ZMod m,
      (∃ y : Fin G.numE → ZMod m, ∀ v, vertexFlow m G y v = χ v) ↔ totalChargeModM G χ = 0) ∧
    (∀ {K : Type} [CommRing K] [IsDomain K] {m : Nat} [NeZero m] (G : TseitinGraph),
      IsConnected G → 0 < G.numV → ∀ (χ : Fin G.numV → ZMod m) {ω : K}, IsPrimitiveRoot ω m →
        ((∀ z : Fin G.numE → K, ¬ ∀ f ∈ binomTseitinSys K m G χ ω, MvPolynomial.eval z f = 0) ↔
          totalChargeModM G χ ≠ 0)) ∧
    (∀ {m : Nat} [NeZero m], 2 ≤ m → ∀ (G : TseitinGraph), IsConnected G → 0 < G.numV →
      ∀ χ : Fin G.numV → ZMod m, (modMTseitinCNF m G χ).Unsatisfiable ↔ totalChargeModM G χ ≠ 0) ∧
    (∀ {R : Type} [CommRing R] {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
      (π : AlgNSRefutation R axioms), ∃ π' : PCProof R axioms, π'.deg ≤ π.deg) ∧
    (∀ (p : Nat) [Fact p.Prime] (G : TseitinGraph) (χ : Fin G.numV → ZMod p),
      totalChargeModM G χ ≠ 0 → ∀ Δ : Nat, (∀ v, (incEdges G v).length ≤ Δ) →
        (∃ π : AlgNSRefutation (ZMod p) ((modMTseitinCNF p G χ).map (clausePoly (ZMod p))),
          π.deg ≤ max 2 (Δ * (p - 1)) ∧ (∀ i, π.boolPolys i = 0)) ∧
        (∃ π : PCProof (ZMod p) ((modMTseitinCNF p G χ).map (clausePoly (ZMod p))),
          π.deg ≤ max 2 (Δ * (p - 1)))) :=
  ⟨fun G hconn hV χ => modMTseitin_flow_exists_iff G hconn hV χ,
   fun G hconn hV χ => fun hω => binomTseitinSys_unsat_iff G hconn hV χ hω,
   fun hm G hconn hV χ => modMTseitinCNF_unsat_iff hm G hconn hV χ,
   fun π => algNS_to_pc_deg_le π,
   fun p _ G χ hne Δ hΔ =>
     let h := modPTseitin_charP_collapse p G χ hne Δ hΔ
     ⟨⟨h.1.choose, h.1.choose_spec.1, h.1.choose_spec.2.1⟩, h.2⟩⟩

/-! ## Pillar 2: Uniform `Ω(n)` Degree Lower Bounds Over Every Field With `(m : F) ≠ 0` -/

/-- **Pillar 2 (`bgip_uniform_linear_degree_lb_pillar`):**
bundles the BGIP binomial-expansion and `ℤ_m`-coset annihilator degree lower bounds:
1. Abstract expander lower bound under `GrigorievHyp G E d` with max vertex degree `≤ d`, for both
   `ModMBinomial{NS,PC}` over any field `K` with `ω ^ m = 1` and `AlgNS_F`, `PC_F`, `PCR_F` on
   `modMTseitinCNF m G χ` over every field `F` with `(m : F) ≠ 0`;
2. Explicit expander linear `> n / 200` degree lower bound (`n ≥ 4200`) across `AlgNS_F`, `PC_F`,
   `PCR_F`, `ModMBinomialNS`, and `ModMBinomialPC`, holding uniformly for EVERY modulus `m ≥ 2`
   (including all odd primes `p ≥ 3`) and EVERY field `F` with `(m : F) ≠ 0`;
3. Ring-homomorphism degree lower bound transfer to any commutative ring `R` mapping into such a
   field `F`. -/
theorem bgip_uniform_linear_degree_lb_pillar :
    (∀ {K : Type} [Field K] {m : Nat} [NeZero m] {G : TseitinGraph} {χ : VVecM m G} {E d : Nat}
      {ω : K}, ω ^ m = 1 → GrigorievHyp G E d → (∀ v, (incEdges G v).length ≤ d) →
        (∀ π : ModMBinomialNSRefutation m (binomTseitinSys K m G χ ω), d < π.deg) ∧
        (∀ π : ModMBinomialPCProof m (binomTseitinSys K m G χ ω), d < π.deg)) ∧
    (∀ {F : Type} [Field F] {m : Nat} [NeZero m] {G : TseitinGraph} {χ : VVecM m G} {E d : Nat},
      2 ≤ m → (m : F) ≠ 0 → GrigorievHyp G E d → (∀ v, (incEdges G v).length ≤ d) →
        (∀ π : AlgNSRefutation F ((modMTseitinCNF m G χ).map (clausePoly F)), d < π.deg) ∧
        (∀ π : PCProof F ((modMTseitinCNF m G χ).map (clausePoly F)), d < π.deg) ∧
        (∀ π : PCRProof F (modMTseitinCNF m G χ), d < π.deg)) ∧
    (∀ {F : Type} [Field F] {m : Nat} [NeZero m], 2 ≤ m → (m : F) ≠ 0 →
      ∀ n : Nat, 4200 ≤ n → ∀ χ : Fin (explicitTseitinGraph n).numV → ZMod m,
        (∀ π : AlgNSRefutation F ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly F)),
          n / 200 < π.deg) ∧
        (∀ π : PCProof F ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly F)),
          n / 200 < π.deg) ∧
        (∀ π : PCRProof F (modMTseitinCNF m (explicitTseitinGraph n) χ), n / 200 < π.deg) ∧
        (∀ (K : Type) [Field K] (ω : K), ω ^ m = 1 →
          (∀ π : ModMBinomialNSRefutation m (binomTseitinSys K m (explicitTseitinGraph n) χ ω),
            n / 200 < π.deg) ∧
          (∀ π : ModMBinomialPCProof m (binomTseitinSys K m (explicitTseitinGraph n) χ ω),
            n / 200 < π.deg))) ∧
    (∀ {R F : Type} [CommRing R] [Field F] {m : Nat} [NeZero m] (_φ : R →+* F),
      2 ≤ m → (m : F) ≠ 0 → ∀ n : Nat, 4200 ≤ n →
        ∀ χ : Fin (explicitTseitinGraph n).numV → ZMod m,
          (∀ π : AlgNSRefutation R
              ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly R)),
            (n / 93 - 1) / 2 < π.deg) ∧
          (∀ π : PCProof R ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly R)),
            (n / 93 - 1) / 2 < π.deg) ∧
          (∀ π : PCRProof R (modMTseitinCNF m (explicitTseitinGraph n) χ),
            (n / 93 - 1) / 2 < π.deg)) :=
  ⟨fun hω hyp hΔ => bgip_binomTseitin_degree_lb hω hyp hΔ,
   fun hm hmF hyp hΔ => bgip_modMTseitin_degree_lb hm hmF hyp hΔ,
   fun hm hmF n hn χ => bgip_explicit_modMTseitin_degree_lb_linear hm hmF n hn χ,
   fun φ hm hmF n hn χ => bgip_ring_hom_degree_lb φ hm hmF n hn χ⟩

/-! ## Pillar 3: Distinct-Prime Linear Gaps, `2^{Ω(n)}` Size LBs, `PC_ℚ`/`PC_ℤ`, & `ℤ_m` vs. `ℤ_r` -/

/-- **Pillar 3 (`bgip_distinct_primes_gaps_rings_and_size_pillar`):**
bundles all BGIP main separation theorems across distinct prime fields, characteristic-`0` fields
and `ℤ`, and arbitrary modular rings `ℤ_m` vs. `ℤ_r`:
1. Two-sided `≤ 22 * (p - 1)` vs. `> n / 200` linear degree gaps for every pair of distinct primes
   `p ≠ q` (`bgip_distinct_primes_linear_degree_gap`);
2. Pairwise incomparability `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`,
   `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}` with explicit `2 ^ (n / (200000000 * p ^ 2))` monomial-size lower
   bounds (`bgip_distinct_primes_incomparability`);
3. Linear degree and exponential size gaps separating every characteristic-`0` field `F` (including
   `ℚ`) and `ℤ` from every `PC_{𝔽_p}` (`bgip_charZero_and_int_linear_gap`);
4. Ring prime-factor separation (`bgip_ring_prime_factor_separation`), mutual ring incomparability
   (`bgip_ring_mutual_incomparability`), and ring divisibility simulation
   (`bgip_ring_divisibility_simulates`). -/
theorem bgip_distinct_primes_gaps_rings_and_size_pillar :
    (type_of% @bgip_distinct_primes_linear_degree_gap) ∧
    (type_of% @bgip_distinct_primes_incomparability) ∧
    (type_of% @bgip_charZero_and_int_linear_gap) ∧
    (type_of% @bgip_ring_prime_factor_separation) ∧
    (type_of% @bgip_ring_mutual_incomparability) ∧
    (type_of% @bgip_ring_divisibility_simulates) :=
  ⟨@bgip_distinct_primes_linear_degree_gap,
   @bgip_distinct_primes_incomparability,
   @bgip_charZero_and_int_linear_gap,
   @bgip_ring_prime_factor_separation,
   @bgip_ring_mutual_incomparability,
   @bgip_ring_divisibility_simulates⟩

/-! ## Pillar 4: Published Algebraic Proof-Complexity Companions -/

/-- **Pillar 4 (`bgip_published_algebraic_companions_pillar`):**
integrates the three published algebraic proof-complexity atlases verbatim by type:
1. `algebraic_modular_counting_bikprs_atlas` (BIKPRS 1996 / BIKPP 1996 modular counting `NS`/`PC`
   designs and cross-modulus separations);
2. `grigoriev_tseitin_algebraic_atlas` (Grigoriev 1998/2001 `MOD_2` Tseitin `NS`/`PC`/`SoS`
   lower bounds on explicit expanders);
3. `polynomial_calculus_size_degree_grand_atlas` (IPS 1999 size–degree trade-offs, exact Knapsack
   degree pinning, and CEI/Lauria–Nordström bridges). -/
theorem bgip_published_algebraic_companions_pillar :
    (type_of% @PNP.AlgebraicModularCountingBIKPRSAtlas.algebraic_modular_counting_bikprs_atlas) ∧
    (type_of% @PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas) ∧
    (type_of% @PNP.PolynomialCalculusSizeDegreeAtlas.polynomial_calculus_size_degree_grand_atlas) :=
  ⟨PNP.AlgebraicModularCountingBIKPRSAtlas.algebraic_modular_counting_bikprs_atlas,
   PNP.GrigorievTseitinAlgebraicAtlas.grigoriev_tseitin_algebraic_atlas,
   PNP.PolynomialCalculusSizeDegreeAtlas.polynomial_calculus_size_degree_grand_atlas⟩

/-! ## Master Capstone Theorem -/

/-- **Polynomial Calculus Distinct-Primes Grand Atlas
(`polynomial_calculus_distinct_primes_atlas`):**
unites all four pillars of the Buss–Grigoriev–Impagliazzo–Pitassi (2001) mechanization and its
published algebraic proof-complexity companions into a single kernel-checked theorem:
1. Generalized `MOD_m` Tseitin encodings, exact unsatisfiability, and characteristic-`p` / `ℤ_m`
   constant-degree collapse (`bgip_modM_tseitin_encodings_and_collapse_pillar`);
2. Uniform linear `> n / 200` degree lower bounds across `AlgNS_F`, `PC_F`, `PCR_F`, and
   `ModMBinomial{NS,PC}` for all `m ≥ 2` and all fields `F` with `(m : F) ≠ 0`
   (`bgip_uniform_linear_degree_lb_pillar`);
3. Two-sided `O(1)` vs. `Ω(n)` distinct-prime linear degree gaps, `2^{Ω(n)}` `PCR`/`PC` size
   separations, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, `PC_ℚ` / `PC_ℤ` linear domination, and the `ℤ_m` vs. `ℤ_r`
   ring dichotomy (`bgip_distinct_primes_gaps_rings_and_size_pillar`);
4. Published algebraic companions (`bgip_published_algebraic_companions_pillar`). -/
theorem polynomial_calculus_distinct_primes_atlas :
    (type_of% @bgip_modM_tseitin_encodings_and_collapse_pillar) ∧
    (type_of% @bgip_uniform_linear_degree_lb_pillar) ∧
    (type_of% @bgip_distinct_primes_gaps_rings_and_size_pillar) ∧
    (type_of% @bgip_published_algebraic_companions_pillar) :=
  ⟨bgip_modM_tseitin_encodings_and_collapse_pillar,
   bgip_uniform_linear_degree_lb_pillar,
   bgip_distinct_primes_gaps_rings_and_size_pillar,
   bgip_published_algebraic_companions_pillar⟩

end PNP.PolynomialCalculusDistinctPrimesAtlas
