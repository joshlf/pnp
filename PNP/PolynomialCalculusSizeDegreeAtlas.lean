/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IPSSymmetricPolynomialReductionCore
import PNP.IPSKnapsackPCDegreeLowerBound
import PNP.IPSPCSizeDegreeTradeoff
import PNP.AlgebraicProofAutomationAtlas
import PNP.AlgebraicGraphColoringAtlas
import PNP.KnapsackSymmetricPseudoExpCore
import PNP.GrigorievKnapsackSoSLowerBound
import PNP.KnapsackCPVsSoSIncomparability

/-!
# Polynomial Calculus Size–Degree Trade-Off & Knapsack Proof-Complexity Atlas

Grand capstone synthesis uniting the three-module Impagliazzo–Pudlák–Sgall (*Comput. Complex.*
**8**(2):127–144, 1999, `doi:10.1007/s000370050024`) development with the published
Clegg–Edmonds–Impagliazzo (*STOC '96*) algebraic proof automation atlas, the Lauria–Nordström
(*CCC 2017*) algebraic graph `k`-colorability atlas, and the Grigoriev–Laurent Knapsack
Sum-of-Squares versus Cutting Planes incomparability suite:

1. **IPS Symmetric Polynomial Reduction Core (`IPSSymmetricReductionCorePackage`):**
   - Exact unsatisfiability equivalence for the Knapsack polynomial system `knapsackPolySys F n k`
     and its twin-variable `PCR` encoding `knapsackPCRPolySys F n k` over every `[Field F]`.
   - Exact Johnson-lattice up/down commutation (`downOpF_upOpF_comm`) and injectivity of the
     raising operator `upOpF` below the middle layer (`2 * s < n`).
   - Exact degree-`d` IPS normal-form reduction `ipsSymReduce F n k hchar d hd` (`2 * d ≤ n + 1`)
     fixing `1`, annihilating `x_i² - x_i` and `∑ x_i - k`, preserving degree, idempotent, and
     satisfying the IPS Theorem 2.1 linear-closure invariant (`ips_linear_closure_invariant`).
   - Exact IPS symmetric evaluation functional `ipsSymEval F n k` annihilating all Boolean ideal
     multiples and all degree-`< n` Knapsack multiples while factoring through `ipsSymReduce`.

2. **Exact `⌈n / 2⌉ + 1` Knapsack `PC_F` / `PCR_F` Degree Pinning (`IPSKnapsackDegreePackage`):**
   - Unconditional exact `(n + 1) / 2 + 1` lower bound for both `PC_F` and `PCR_F` whenever
     `KnapsackCharCondition F n` holds (`CharZero F` or `ZMod p` with `p > n`), paired with a
     matching constructive `(n + 1) / 2 + 1` `PC_F` degree upper bound over EVERY `[Field F]`
     (`ips_knapsack_pc_exact_degree`).
   - Exact `n + 1` static Nullstellensatz (`AlgNS_F`) degree lower bound
     (`ips_knapsack_ns_degree_lb`), showing a sharp factor-of-`2` dynamic-vs-static gap on
     Knapsack.
   - Sharp half-integer Knapsack contrast against `5`-line, Chvátal–Gomory rank-`1` Cutting Planes
     (`ips_knapsack_pc_vs_cp_contrast`).

3. **General IPS Size–Degree Trade-Off & Exponential Lower Bounds
   (`IPSPCSizeDegreeTradeoffPackage`):**
   - Restriction closure of `PC` (`pc_restrict_degree_le`) and deterministic high-degree monomial
     killing (`ips_random_restriction_kills_high_deg`).
   - General IPS size–degree trade-off over ANY `[CommRing R] [Nontrivial R]` and ANY polynomial
     system `axioms`: `2 ^ ((w - (axiomsMaxDeg axioms + 1)) ^ 2 / (4 * n)) ≤ π.size` for `PC`
     (`ips_pc_size_degree_tradeoff`), `8 * n` for twin-variable `PCR` polynomial systems
     (`ips_pcr_poly_size_degree_tradeoff`), and `8 * n` for `PCRProof R cnf`
     (`ips_pcr_cnf_size_degree_tradeoff`).
   - Unconditional `2 ^ (n / 32)` `PC_F` and `2 ^ (n / 64)` `PCR_F` monomial-size lower bounds on
     Knapsack (`n ≥ 16`, `CharZero F` and `ZMod p` for `p > n + 1`), plus a single
     field-independent constant `C ≥ 1` yielding `n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size` on
     `universalExpanderKCNF n` for BOTH `PC_F` and `PCR_F` across EVERY `[Field F]`
     (`ips_expander_pc_and_pcr_exp_size_lb`).

4. **Knapsack Multi-System Bridge: `PC_ℚ` / `PCR_ℚ` / `AlgNS_ℚ` / `SoS` / `LS₊` vs. `CP`
   (`KnapsackMultiSystemBridgePackage`):**
   - Places IPS Knapsack `PC_ℚ`/`PCR_ℚ` (exact degree `(n + 1) / 2 + 1`, size `≥ 2 ^ (n / 32)` /
     `2 ^ (n / 64)`) and `AlgNS_ℚ` (degree `≥ n + 1`) directly alongside Grigoriev–Laurent `SoS`
     (degree `2 * min (k + 1) (n - k)` with matching `+2` upper bound, size `≥ 2 ^ (n / 256)` at
     `k = n / 2`), linear `LS₊` round lower bounds, `5`-line CG-rank-`1` Cutting Planes, and
     unconditional `CP ⋈_p SoS` mutual polynomial incomparability.

5. **Cross-Domain Algebraic Automation & Graph Coloring Bridge
   (`AlgebraicAutomationAndColoringBridgePackage`):**
   - Integrates the Clegg–Edmonds–Impagliazzo Gröbner-basis automation & separation atlas
     (`algebraic_proof_automation_grand_atlas`) and the Lauria–Nordström algebraic graph
     `k`-colorability atlas (`algebraic_graph_coloring_grand_atlas`).

## Verification Notes
- Zero `sorry`, zero custom axioms; relies only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

set_option autoImplicit false

namespace PNP.PolynomialCalculusSizeDegreeAtlas

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.CEIDegreeBoundedGroebnerAlg
open PNP.CEIResWidthToPCDegreeAndAutom
open PNP.BoundaryExpanderKCNFCore (expanderMod2CNF expanderMod3CNF universalExpanderKCNF)
open PNP.ChvatalGomoryRankCore (HasCGRefutation)
open PNP.KnapsackSymmetricPseudoExpCore
open PNP.GrigorievKnapsackSoSLowerBound
open PNP.KnapsackCPVsSoSIncomparability
open PNP.AlgebraicProofAutomationAtlas
open PNP.AlgebraicGraphColoringAtlas
open PNP.IPSSymmetricPolynomialReductionCore
open PNP.IPSKnapsackPCDegreeLowerBound
open PNP.IPSPCSizeDegreeTradeoff

/-! ## Section 1: Bundled Domain Packages -/

/-- Bundled Impagliazzo–Pudlák–Sgall (1999) Knapsack polynomial encoding, Johnson-lattice
algebraic core, symmetric degree-`d` normal-form reduction `ipsSymReduce`, and evaluation
functional `ipsSymEval`. -/
structure IPSSymmetricReductionCorePackage : Prop where
  -- Exact Boolean-root satisfiability equivalence for knapsackPolySys over every field.
  knapsack_sat_iff :
    ∀ (F : Type) [Field F] (n : Nat) (k : F),
      (∃ α : Fin n → F, ∀ f ∈ knapsackPolySys F n k, MvPolynomial.eval α f = 0) ↔
        ∃ m : Nat, m ≤ n ∧ (m : F) = k
  -- Unsatisfiability of both PC and twin-variable PCR Knapsack encodings under KnapsackUnsatParam.
  knapsack_unsat :
    ∀ (F : Type) [Field F] {n : Nat} {k : F}, KnapsackUnsatParam F n k →
      (¬ ∃ α : Fin n → F, ∀ f ∈ knapsackPolySys F n k, MvPolynomial.eval α f = 0) ∧
      (¬ ∃ β : Fin (2 * n) → F, ∀ f ∈ knapsackPCRPolySys F n k, MvPolynomial.eval β f = 0)
  -- Exact Johnson-lattice commutation [downOpF, upOpF] = (n - 2 * |R|) Id on MlVec F n.
  johnson_comm :
    ∀ (F : Type) [CommRing F] {n : Nat} (g : MlVec F n) (R : Finset (Fin n)),
      downOpF (upOpF g) R - upOpF (downOpF g) R = ((n : F) - 2 * (R.card : F)) * g R
  -- Injectivity of upOpF on homogeneous degree-s vectors below the middle layer (2 * s < n).
  upOp_injective :
    ∀ (F : Type) [Field F] {n s : Nat}, 2 * s < n → KnapsackCharCondition F n →
      ∀ f : MlVec F n, IsHomogMlVec s f → upOpF f = 0 → f = 0
  -- Core IPS degree-d reduction operator ipsSymReduce: fixes 1, kills axioms, preserves degree,
  -- is idempotent, and satisfies the IPS Theorem 2.1 linear-closure invariant.
  symReduce_properties :
    ∀ (F : Type) [Field F] (n : Nat) (k : F) (hchar : KnapsackCharCondition F n)
      (d : Nat) (hd : 2 * d ≤ n + 1),
      ipsSymReduce F n k hchar d hd 1 = 1 ∧
      (∀ i : Fin n,
        ipsSymReduce F n k hchar d hd (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0) ∧
      (1 ≤ d → ipsSymReduce F n k hchar d hd (knapsackLinPoly F n k) = 0) ∧
      (∀ {r : Nat}, r ≤ d → ∀ {p : MvPolynomial (Fin n) F}, p.totalDegree ≤ r →
        (ipsSymReduce F n k hchar d hd p).totalDegree ≤ r) ∧
      (∀ p : MvPolynomial (Fin n) F,
        ipsSymReduce F n k hchar d hd (ipsSymReduce F n k hchar d hd p) =
          ipsSymReduce F n k hchar d hd p) ∧
      (∀ (i : Fin n) {p : MvPolynomial (Fin n) F}, p.totalDegree < d →
        ipsSymReduce F n k hchar d hd (MvPolynomial.X i * p) =
          ipsSymReduce F n k hchar d hd (MvPolynomial.X i * ipsSymReduce F n k hchar d hd p))
  -- Exact IPS symmetric linear functional ipsSymEval annihilating degree-< n Knapsack multiples.
  symEval_properties :
    ∀ (F : Type) [Field F] {n : Nat} (k : F) (hchar : KnapsackCharCondition F n),
      ipsSymEval F n k 1 = 1 ∧
      (∀ (q : MvPolynomial (Fin n) F) (i : Fin n),
        ipsSymEval F n k (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0) ∧
      (∀ {p : MvPolynomial (Fin n) F}, p.totalDegree < n →
        ipsSymEval F n k (p * knapsackLinPoly F n k) = 0) ∧
      (∀ {d : Nat} (hd : 2 * d ≤ n + 1) {p : MvPolynomial (Fin n) F}, p.totalDegree ≤ d →
        ipsSymEval F n k (ipsSymReduce F n k hchar d hd p) = ipsSymEval F n k p)

/-- Bundled Impagliazzo–Pudlák–Sgall (1999) exact `⌈n / 2⌉ + 1` Knapsack `PC_F` / `PCR_F`
degree characterization, `n + 1` static `AlgNS_F` degree lower bound, characteristic-zero and
finite-field instantiations, and contrast with `5`-line Cutting Planes. -/
structure IPSKnapsackDegreePackage : Prop where
  -- Exact (n + 1) / 2 + 1 PC_F and PCR_F degree lower bound + matching PC_F upper bound.
  exact_pc_degree :
    ∀ (F : Type) [Field F] {n : Nat} {k : F}, 1 ≤ n →
      KnapsackCharCondition F n → KnapsackUnsatParam F n k →
      (∀ π : PCProof F (knapsackPolySys F n k), (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∀ π : PCProof F (knapsackPCRPolySys F n k), (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∃ π : PCProof F (knapsackPolySys F n k), π.deg = (n + 1) / 2 + 1)
  -- Arbitrary-characteristic matching PC_F upper bound (holds even when char F <= n).
  arbitrary_char_pc_ub :
    ∀ (F : Type) [Field F] (n : Nat) (k : F), KnapsackUnsatParam F n k →
      ∃ π : PCProof F (knapsackPolySys F n k), π.deg ≤ if n = 0 then 0 else (n + 1) / 2 + 1
  -- Exact n + 1 static Nullstellensatz (AlgNS_F) degree lower bound.
  static_ns_degree_lb :
    ∀ (F : Type) [Field F] {n : Nat} {k : F}, 1 ≤ n → KnapsackCharCondition F n →
      ∀ π : AlgNSRefutation F (knapsackPolySys F n k), n + 1 ≤ π.deg
  -- Concrete CharZero F and ZMod p (p > n + 1) exact degree instantiations at k = n + 1.
  charZero_and_zmod_exact :
    (∀ (F : Type) [Field F] [CharZero F] {n : Nat}, 1 ≤ n →
      (∀ π : PCProof F (knapsackPolySys F n ((n + 1 : Nat) : F)), (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∀ π : PCProof F (knapsackPCRPolySys F n ((n + 1 : Nat) : F)), (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∃ π : PCProof F (knapsackPolySys F n ((n + 1 : Nat) : F)), π.deg = (n + 1) / 2 + 1)) ∧
    (∀ (p : Nat) [Fact (Nat.Prime p)] {n : Nat}, 1 ≤ n → n + 1 < p →
      (∀ π : PCProof (ZMod p) (knapsackPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
        (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∀ π : PCProof (ZMod p) (knapsackPCRPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
        (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∃ π : PCProof (ZMod p) (knapsackPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
        π.deg = (n + 1) / 2 + 1))
  -- Sharp half-integer Knapsack contrast: 5-line CG-rank-1 CP vs. (n+1)/2+1 PC_Q/PCR_Q & n+1 NS_Q.
  pc_vs_cp_contrast :
    ∀ {n : Nat}, 1 ≤ n → ∀ r : Nat,
      ((knapsackCPProof n r).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n r)) ∧
      (∀ π : PCProof ℚ (knapsackPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∀ π : PCProof ℚ (knapsackPCRPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), (n + 1) / 2 + 1 ≤ π.deg) ∧
      (∃ π : PCProof ℚ (knapsackPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), π.deg = (n + 1) / 2 + 1) ∧
      (∀ π : AlgNSRefutation ℚ (knapsackPolySys ℚ n ((r : ℚ) + (2 : ℚ)⁻¹)), n + 1 ≤ π.deg)

/-- Bundled Impagliazzo–Pudlák–Sgall (1999) general `PC` / `PCR` size–degree trade-off over
arbitrary nontrivial commutative rings, plus unconditional `2 ^ Ω(n)` monomial-size lower bounds
on Knapsack and published boundary-expander `k`-CNFs. -/
structure IPSPCSizeDegreeTradeoffPackage : Prop where
  -- Restriction closure of PC proofs preserving degree and monomial size.
  restrict_closure :
    ∀ (R : Type) [CommRing R] {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
      (ρ : PartialBoolRestrict n) (π : PCProof R axioms),
      (restrictPCProof ρ π).deg =
        ((pcLines axioms π.steps).map fun p => polyDeg (restrictPolyHom R ρ p)).foldl max 0 ∧
      (restrictPCProof ρ π).deg ≤ π.deg ∧
      (restrictPCProof ρ π).size ≤ π.size
  -- Deterministic greedy restriction killing all monomials of support size > d.
  greedy_kill_high_deg :
    ∀ (R : Type) [CommRing R] {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
      (π : PCProof R axioms) (d b : Nat),
      (0 < n → pcFatMonoSum (pcLines axioms π.steps) d * (n - (d + 1)) ^ b < n ^ b) →
      ∃ ρ : PartialBoolRestrict n,
        ρ.fixedCount ≤ b ∧
        (∀ v, (ρ v).isSome → ρ v = some false) ∧
        pcFatMonoSum (pcLines (axioms.map (restrictPolyHom R ρ)) (restrictPCProof ρ π).steps) d = 0
  -- General IPS PC size-degree trade-off: 2 ^ ((w - (d_0 + 1))^2 / (4 * n)) <= π.size.
  pc_size_degree_tradeoff :
    ∀ (R : Type) [CommRing R] [Nontrivial R] {n : Nat}
      {axioms : List (MvPolynomial (Fin n) R)} {w : Nat},
      (∀ π' : PCProof R axioms, w ≤ π'.deg) →
      ∀ π : PCProof R axioms, 2 ^ ((w - (axiomsMaxDeg axioms + 1)) ^ 2 / (4 * n)) ≤ π.size
  -- Twin-variable PCR polynomial-system & CNF size-degree trade-offs (8 * n constant).
  pcr_size_degree_tradeoff :
    (∀ (R : Type) [CommRing R] [Nontrivial R] {n : Nat}
      {axioms : List (MvPolynomial (Fin (2 * n)) R)} {w : Nat},
      (∀ π' : PCProof R axioms, w ≤ π'.deg) →
      ∀ π : PCProof R axioms, 2 ^ ((w - (axiomsMaxDeg axioms + 1)) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] {n : Nat} {cnf : CNF n} {w : Nat},
      (∀ π' : PCRProof R cnf, w ≤ π'.deg) →
      ∀ π : PCRProof R cnf, 2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * n)) ≤ π.size)
  -- Unconditional 2 ^ (n / 32) PC_F and 2 ^ (n / 64) PCR_F monomial-size lower bounds on Knapsack.
  knapsack_exp_size_lb :
    (∀ (F : Type) [Field F] {n : Nat} {k : F}, 1 ≤ n → KnapsackCharCondition F n →
      (∀ π : PCProof F (knapsackPolySys F n k),
        2 ^ (((n + 1) / 2 - 2) ^ 2 / (4 * n)) ≤ π.size ∧ (16 ≤ n → 2 ^ (n / 32) ≤ π.size)) ∧
      (∀ π : PCProof F (knapsackPCRPolySys F n k),
        2 ^ (((n + 1) / 2 - 2) ^ 2 / (8 * n)) ≤ π.size ∧ (16 ≤ n → 2 ^ (n / 64) ≤ π.size))) ∧
    (∀ (F : Type) [Field F] [CharZero F] (n : Nat), 16 ≤ n →
      (∀ π : PCProof F (knapsackPolySys F n ((n + 1 : Nat) : F)), 2 ^ (n / 32) ≤ π.size) ∧
      (∀ π : PCProof F (knapsackPCRPolySys F n ((n + 1 : Nat) : F)), 2 ^ (n / 64) ≤ π.size)) ∧
    (∀ (p : Nat) [Fact (Nat.Prime p)] (n : Nat), 16 ≤ n → n + 1 < p →
      (∀ π : PCProof (ZMod p) (knapsackPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
        2 ^ (n / 32) ≤ π.size) ∧
      (∀ π : PCProof (ZMod p) (knapsackPCRPolySys (ZMod p) n ((n + 1 : Nat) : ZMod p)),
        2 ^ (n / 64) ≤ π.size))
  -- Single field-independent constant C >= 1 giving 2 ^ (n / C) PC_F and PCR_F size lower bounds
  -- on universalExpanderKCNF n across EVERY field F.
  expander_all_field_pc_pcr_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (F : Type) [Field F] (n : Nat), C ≤ n →
      (∀ π : PCProof F ((universalExpanderKCNF n).map (clausePoly F)),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : PCRProof F (universalExpanderKCNF n),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)

/-- Multi-system Knapsack proof-complexity bridge uniting IPS (`PC_ℚ`, `PCR_ℚ`, `AlgNS_ℚ`) with
Grigoriev–Laurent `SoS`, `LS₊`, `5`-line Cutting Planes, and `CP ⋈_p SoS` incomparability. -/
structure KnapsackMultiSystemBridgePackage : Prop where
  -- Rational half-integer Knapsack: simultaneous PC_Q, PCR_Q, AlgNS_Q bounds & 5-line CP refutation.
  knapsack_algebraic_vs_cp :
    ∀ {n : Nat}, 16 ≤ n → ∀ r : Nat,
      let b : ℚ := (r : ℚ) + (2 : ℚ)⁻¹
      ((knapsackCPProof n r).size = 5 ∧ HasCGRefutation 1 (knapsackPolySystem n r)) ∧
      (∀ π : PCProof ℚ (knapsackPolySys ℚ n b), (n + 1) / 2 + 1 ≤ π.deg ∧ 2 ^ (n / 32) ≤ π.size) ∧
      (∀ π : PCProof ℚ (knapsackPCRPolySys ℚ n b),
        (n + 1) / 2 + 1 ≤ π.deg ∧ 2 ^ (n / 64) ≤ π.size) ∧
      (∃ π : PCProof ℚ (knapsackPolySys ℚ n b), π.deg = (n + 1) / 2 + 1) ∧
      (∀ π : AlgNSRefutation ℚ (knapsackPolySys ℚ n b), n + 1 ≤ π.deg)
  -- Grigoriev-Laurent exact Knapsack SoS degree bounds (2 * min(k+1, n-k) LB and +2 UB).
  knapsack_sos_degree_tight :
    (∀ {n k : Nat}, k < n →
      (∀ π : KnapsackSoSRefutation n (knapsackHalfInt k), 2 * min (k + 1) (n - k) ≤ π.degree) ∧
      (∀ π : PolySoSRefutation (knapsackPolySystem n k), 2 * min (k + 1) (n - k) ≤ π.degree) ∧
      (∃ π : KnapsackSoSRefutation n (knapsackHalfInt k),
        π.degree ≤ 2 * min (k + 1) (n - k) + 2)) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (∀ π : KnapsackSoSRefutation n (knapsackHalfInt (n / 2)), n ≤ π.degree) ∧
      (∀ π : PolySoSRefutation (knapsackPolySystem n (n / 2)), n ≤ π.degree))
  -- Exponential 2 ^ (n / 256) SoS size LB, linear LS_+ round LB, and CP ⋈_p SoS incomparability.
  knapsack_sos_exp_and_cp_incomp :
    (∀ {n : Nat}, 256 ≤ n → ∀ π : PolySoSRefutation (knapsackPolySystem n (n / 2)),
      n ≤ π.degree ∧ 2 ^ (n / 256) ≤ π.monomialSize ∧ 2 ^ (n / 256) ≤ π.size) ∧
    (∀ n : Nat, 1 ≤ n →
      HasCGRefutation 1 (knapsackPolySystem n (n / 2)) ∧
      ∀ π : PNP.LovaszSchrijverPSDCore.LSPlusProof
        (PNP.LovaszSchrijverPSDCore.polySystemToQMLAxioms (knapsackPolySystem n (n / 2))),
        n ≤ 2 * π.rounds + 2) ∧
    PolyPIncomparable polyCPSystem polySoSSystem

/-- Cross-domain bridge uniting the IPS size–degree trade-off with the published
Clegg–Edmonds–Impagliazzo Gröbner automation atlas and the Lauria–Nordström algebraic graph
`k`-colorability atlas. -/
structure AlgebraicAutomationAndColoringBridgePackage : Prop where
  -- Complete Lauria-Nordstrom algebraic graph k-colorability atlas.
  graph_coloring_atlas : AlgebraicGraphColoringAtlasPackage
  -- Exact CEI degree-bounded Grobner automation & sub-exponential PCR_F automation.
  cei_automation :
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) (d : Nat),
      ((∀ π : PCProof F (cnf.map (clausePoly F)),
          ceiGroebnerSearchCNF F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
        (∀ π : PCProof F (cnf.map (clausePoly F)), π.deg ≤ d →
          ∃ π' : PCProof F (cnf.map (clausePoly F)),
            ceiGroebnerSearchCNF F cnf d = some π' ∧ π'.deg ≤ d)) ∧
      ((∀ π : PCRProof F cnf,
          ceiGroebnerSearchPCR F cnf d = some π → π.deg ≤ d ∧ cnf.Unsatisfiable) ∧
        (∀ π : PCRProof F cnf, π.deg ≤ d →
          ∃ π' : PCRProof F cnf,
            ceiGroebnerSearchPCR F cnf d = some π' ∧ π'.deg ≤ d))) ∧
    (∀ (F : Type) [Field F] [DecidableEq F] {n : Nat} (cnf : CNF n) (π : PCRProof F cnf),
      let dStar := cnfMaxLen cnf + 1 + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))
      ∃ π' : PCRProof F cnf,
        ceiPCRSizeAutomate F cnf dStar = some π' ∧
        π'.deg ≤ dStar ∧
        ceiPCRSizeAutomateSteps F cnf dStar ≤
          (dStar + 1) * ceiSingleDegOpBound (2 * n) (cnf.length + n) dStar)
  -- Dynamic CEI vs. static AlgNS_F separation (AlgNS_F ⊊_p PC_F <=_p PCR_F).
  dynamic_vs_static :
    ∀ (F : Type) [Field F],
      PNP.BussFregePHP.PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
      ¬ PNP.BussFregePHP.PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
      ¬ PNP.BussFregePHP.PSimulates (algNSCNFSystem F) (pcrCNFSystem F)
  -- Universal expander defeat of CEI & prime-characteristic sensitivity (PCR_{F2} ⋈_p PCR_{F3}).
  expander_cei_defeat_and_char_sens :
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
      (∀ (F : Type) [Field F] [DecidableEq F] (d : Nat), d ≤ n / C →
        ceiGroebnerSearchPCR F (universalExpanderKCNF n) d = none ∧
        ceiPCRSizeAutomate F (universalExpanderKCNF n) d = none) ∧
      (∀ (F : Type) [Field F] (π : PCRProof F (universalExpanderKCNF n)),
        n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
    PNP.AlekhnovichRazborovExpanderPC.PIncomparable
      (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3))

/-- **Grand Polynomial Calculus Size–Degree & Knapsack Proof-Complexity Atlas Package
(`PolynomialCalculusSizeDegreeAtlasPackage`):**
Unites all five domain packages into a single structured theorem target. -/
structure PolynomialCalculusSizeDegreeAtlasPackage : Prop where
  symCore : IPSSymmetricReductionCorePackage
  knapsackDegree : IPSKnapsackDegreePackage
  sizeDegreeTradeoff : IPSPCSizeDegreeTradeoffPackage
  knapsackMultiSystem : KnapsackMultiSystemBridgePackage
  automationAndColoring : AlgebraicAutomationAndColoringBridgePackage

/-! ## Section 2: Constructive Package Instantiations & Grand Atlas Theorem -/

/-- Constructive instantiation of `IPSSymmetricReductionCorePackage`. -/
theorem ips_symmetric_reduction_core_package : IPSSymmetricReductionCorePackage where
  knapsack_sat_iff := fun F _ n k => knapsackPolySys_sat_iff F n k
  knapsack_unsat := fun _ _ {_ _} hk =>
    ⟨knapsackPolySys_unsat hk, knapsackPCRPolySys_unsat hk⟩
  johnson_comm := fun _ _ {_} g R => downOpF_upOpF_comm g R
  upOp_injective := fun _ _ {_ _} hs hchar _ hf h0 =>
    upOpF_injective_of_two_mul_lt hchar hs hf h0
  symReduce_properties := fun F _ n k hchar d hd =>
    ⟨ipsSymReduce_one F n k hchar d hd,
     fun i => ipsSymReduce_boolAx F n k hchar d hd i,
     fun hd1 => ipsSymReduce_knapsackLinPoly F n k hchar hd1 hd,
     fun {_} hrd {_} hp => ipsSymReduce_deg_le F n k hchar hrd hd hp,
     fun p => ipsSymReduce_idemp F n k hchar d hd p,
     fun i {_} hp => ips_linear_closure_invariant F n k hchar d hd i hp⟩
  symEval_properties := fun F _ {_} k hchar =>
    ⟨ipsSymEval_one F _ k,
     fun q i => ipsSymEval_mul_boolAx F k q i,
     fun {_} hp => ipsSymEval_mul_knapsackLinPoly k hchar hp,
     fun {_} hd {_} hp => ipsSymEval_ipsSymReduce k hchar hd hp⟩

/-- Constructive instantiation of `IPSKnapsackDegreePackage`. -/
theorem ips_knapsack_degree_package : IPSKnapsackDegreePackage where
  exact_pc_degree := fun _ _ {_ _} hn hchar hk => ips_knapsack_pc_exact_degree hn hchar hk
  arbitrary_char_pc_ub := fun _ _ n k hk => ips_knapsack_pc_degree_ub n k hk
  static_ns_degree_lb := fun _ _ {_ _} hn hchar π => ips_knapsack_ns_degree_lb hn hchar π
  charZero_and_zmod_exact :=
    ⟨fun F _ _ {_} hn => ips_knapsack_charZero_succ_exact_degree F hn,
     fun _ _ {_} hn hnp => ips_knapsack_zmod_succ_exact_degree hn hnp⟩
  pc_vs_cp_contrast := fun {_} hn r => ips_knapsack_pc_vs_cp_contrast hn r

/-- Constructive instantiation of `IPSPCSizeDegreeTradeoffPackage`. -/
theorem ips_pc_size_degree_tradeoff_package : IPSPCSizeDegreeTradeoffPackage where
  restrict_closure := fun _ _ {_ _} ρ π => pc_restrict_degree_le ρ π
  greedy_kill_high_deg := fun _ _ {_ _} π d b hcount =>
    ips_random_restriction_kills_high_deg π d b hcount
  pc_size_degree_tradeoff := fun _ _ _ {_ _ _} hmin π =>
    ips_pc_size_degree_tradeoff hmin π
  pcr_size_degree_tradeoff :=
    ⟨fun _ _ _ {_ _ _} hmin π => ips_pcr_poly_size_degree_tradeoff hmin π,
     fun _ _ _ {_ _ _} hmin π => ips_pcr_cnf_size_degree_tradeoff hmin π⟩
  knapsack_exp_size_lb :=
    ⟨fun _ _ {_ _} hn hchar =>
      ⟨fun π => ips_knapsack_pc_exp_size_lb hn hchar π,
       fun π => ips_knapsack_pcr_exp_size_lb hn hchar π⟩,
     ips_knapsack_charZero_and_zmod_exp_size_lb.1,
     ips_knapsack_charZero_and_zmod_exp_size_lb.2⟩
  expander_all_field_pc_pcr_lb := ips_expander_pc_and_pcr_exp_size_lb

/-- Constructive instantiation of `KnapsackMultiSystemBridgePackage`. -/
theorem knapsack_multi_system_bridge_package : KnapsackMultiSystemBridgePackage where
  knapsack_algebraic_vs_cp := fun {n} hn r => by
    have hcon := ips_knapsack_pc_vs_cp_contrast (by omega : 1 ≤ n) r
    have hchar := knapsackCharCondition_charZero ℚ n
    refine ⟨hcon.1, fun π => ⟨hcon.2.1 π, (ips_knapsack_pc_exp_size_lb (by omega) hchar π).2 hn⟩,
      fun π => ⟨hcon.2.2.1 π, (ips_knapsack_pcr_exp_size_lb (by omega) hchar π).2 hn⟩,
      hcon.2.2.2.1, hcon.2.2.2.2⟩
  knapsack_sos_degree_tight :=
    ⟨fun {_ _} hk =>
      ⟨fun π => grigoriev_knapsack_sos_degree_lb hk π,
       fun π => grigoriev_knapsack_poly_sos_degree_lb hk π,
       knapsack_sos_degree_upper_bound hk⟩,
     fun {_} hn => grigoriev_knapsack_half_linear_sos_degree_lb hn⟩
  knapsack_sos_exp_and_cp_incomp :=
    ⟨knapsack_cp_vs_sos_incomparability_synthesis.2.1,
     knapsack_cp_vs_sos_incomparability_synthesis.2.2.2.2.2.1,
     knapsack_cp_vs_sos_incomparability_synthesis.2.2.2.2.1⟩

/-- Constructive instantiation of `AlgebraicAutomationAndColoringBridgePackage`. -/
theorem algebraic_automation_and_coloring_bridge_package :
    AlgebraicAutomationAndColoringBridgePackage where
  graph_coloring_atlas := algebraic_graph_coloring_grand_atlas
  cei_automation :=
    ⟨algebraic_proof_automation_grand_atlas.1,
     algebraic_proof_automation_grand_atlas.2.1.2.1⟩
  dynamic_vs_static := algebraic_proof_automation_grand_atlas.2.2.1.2.2
  expander_cei_defeat_and_char_sens :=
    ⟨by
      obtain ⟨C, hC, hExp⟩ := expander_kcnf_defeats_cei_groebner
      exact ⟨C, hC, fun n hn => ⟨(hExp n hn).2.2.2.2.1, (hExp n hn).2.2.2.2.2.1⟩⟩,
     algebraic_proof_automation_grand_atlas.2.2.2.1.2.2⟩

/-- **Grand Polynomial Calculus Size–Degree & Knapsack Proof-Complexity Atlas
(`polynomial_calculus_size_degree_grand_atlas`):**
Master Lean 4 unification of:
1. Impagliazzo–Pudlák–Sgall's (*Comput. Complex.* 1999) Knapsack symmetric polynomial reduction
   core (`ipsSymReduce`, `ips_linear_closure_invariant`, `ipsSymEval`) and Johnson-lattice
   commutation / injectivity over every field with `KnapsackCharCondition F n`;
2. Exact `(n + 1) / 2 + 1` Knapsack `PC_F` and `PCR_F` degree characterization (with matching
   arbitrary-characteristic `PC_F` upper bound) alongside the `n + 1` static `AlgNS_F` degree
   lower bound and `5`-line Cutting Planes contrast;
3. The general IPS `PC` / `PCR` size–degree trade-off (`4 * n` for `PC`, `8 * n` for `PCR`) over
   arbitrary nontrivial commutative rings, yielding unconditional `2 ^ (n / 32)` `PC_F` and
   `2 ^ (n / 64)` `PCR_F` monomial-size lower bounds on Knapsack plus a field-independent
   `2 ^ (n / C)` lower bound on `universalExpanderKCNF` for both `PC_F` and `PCR_F`;
4. Cross-system Knapsack synthesis uniting `PC_ℚ`, `PCR_ℚ`, `AlgNS_ℚ`, Grigoriev–Laurent `SoS`,
   `LS₊`, Cutting Planes, and `CP ⋈_p SoS` incomparability;
5. Integration with the Clegg–Edmonds–Impagliazzo Gröbner automation atlas and the
   Lauria–Nordström algebraic graph `k`-colorability atlas. -/
theorem polynomial_calculus_size_degree_grand_atlas :
    PolynomialCalculusSizeDegreeAtlasPackage where
  symCore := ips_symmetric_reduction_core_package
  knapsackDegree := ips_knapsack_degree_package
  sizeDegreeTradeoff := ips_pc_size_degree_tradeoff_package
  knapsackMultiSystem := knapsack_multi_system_bridge_package
  automationAndColoring := algebraic_automation_and_coloring_bridge_package

end PNP.PolynomialCalculusSizeDegreeAtlas
