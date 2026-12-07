/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovPRGResKLowerBound
import PNP.ABSRWNWPolynomialCalculusLB
import PNP.ABSRWNWResolutionWidthSizeLB

/-!
# Polynomial Calculus Resolution Lower Bounds for XOR-Encoded Generator Tautologies

This module establishes `PC_F` and `PCR_F` lower bounds, over fields of characteristic different
from `2`, for the XOR-encoded Nisan–Wigderson generator tautologies of
`PNP.RazborovPRGResKLowerBound`, and assembles the simultaneous hardness of a single formula family
for DAG-like Resolution, `Res(k)`, and `PCR_F`, in the spirit of the `PCR` results of Alexander A.
Razborov (Annals of Mathematics 181(2):415–472, 2015).

## Main Components

1. **Projection onto the base formula (Section 1).** Setting coordinate `0` of every block to the
   base variable and the other coordinates to constants of even parity maps every refutation of the
   XOR lift `liftXorCNF H K` (`K ≥ 1`) to a refutation of `H`: `PCR` degree and monomial size do not
   grow (`liftXor_pcr_project`), nor does `PC` degree (`liftXor_pc_project`), nor Resolution size
   and width (`liftXor_dagRes_project`).
2. **Degree lower bounds (Section 2).** For parity predicates on any `(r, 2)`-boundary expander and
   any field with `(2 : F) ≠ 0`, `PC_F` and `PCR_F` refutations of the encoded tautology need large
   degree (`liftedTau_xor_pc_pcr_deg_lb`), transferring the library's coset-operator bound.
3. **Explicit exponential bounds (Section 3).** On the explicit degree-`8` expander, every
   `PCR_F` refutation has degree `> n / C` and monomial size `≥ 2 ^ (n / C)`
   (`explicit_liftedTau_xor_pcr_exp_lb`), and every DAG-like Resolution refutation has width
   `> n / C` and size `≥ 2 ^ (n / C)` (`explicit_liftedTau_xor_dagRes_exp_lb`).
4. **Simultaneous hardness and scope facts (Section 4).** `explicit_liftedTau_simultaneous_hardness`
   packages unsatisfiability with the `Res(k)`, Resolution, and `PCR_F` lower bounds for the same
   formulas. `base_xor_pc_f2_const_deg` records that over `ZMod 2` the unencoded parity tautology
   has constant-degree `PC` refutations, and `liftedTau_vars_exceed_outputs` records that the
   encoding uses more variables than the generator has outputs.

## Scope

- The `PCR_F` bounds are for parity predicates and `(2 : F) ≠ 0`; they come from projecting onto the
  base formula and applying the library's degree lower bound and the Impagliazzo–Pudlák–Sgall
  size–degree tradeoff. Razborov's `PCR` argument for his own generators and encoding, and degree
  lower bounds for non-linear predicates over arbitrary fields, are not formalized here.
- The closure operator of `PNP.RazborovPRGClosureOperatorCore` enters through the `Res(k)` bound;
  the algebraic bounds here do not use it.

## References

- Alexander A. Razborov (2015), *Pseudorandom generators hard for `k`-DNF resolution and polynomial
  calculus resolution*, Annals of Mathematics 181(2):415–472, `doi:10.4007/annals.2015.181.2.1`.
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *Pseudorandom generators in propositional proof complexity*, SIAM J. Comput. 34(1):67–88.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower bounds for the polynomial
  calculus and the Gröbner basis algorithm*, Comput. Complexity 8(2):127–144.
-/

set_option linter.unusedSectionVars false

namespace PNP.RazborovPRGPCRLowerBound

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ABSRWGenerator hiding Word
open PNP.BSWWidthSizeAndExpanderRes (clauseFixedTrue projClause projectDAGResProof
  projectDAGResProof_size_and_width_le)
open PNP.AlgebraicProofCore
open PNP.PCRSizeDegreeTradeoff (projectPCRProof projectPCRProof_deg_and_size_le)
open PNP.ABSRWGeneratorTautologyCore
open PNP.ABSRWNWPolynomialCalculusLB
open PNP.ABSRWNWResolutionWidthSizeLB
open PNP.ResKCoreAndHierarchy
open PNP.SBIKDNFResolutionLowerBounds
open PNP.RazborovPRGClosureOperatorCore
open PNP.RazborovPRGResKLowerBound

variable {m n d : Nat}

/-! ## Section 1: Projecting Refutations of XOR-Encoded Formulas onto the Base Formula -/

/-- With at least two coordinates per block, the empty restriction leaves every block with two free
coordinates. -/
theorem goodBlocks_none {M K : Nat} (hK : 1 ≤ K) :
    GoodBlocks (fun _ : Fin (M * (K + 1)) => (none : Option Bool)) := by
  intro u
  have hfc : freeCoords (fun _ : Fin (M * (K + 1)) => (none : Option Bool)) u =
      List.finRange (K + 1) := by
    simp [freeCoords]
  rw [hfc, List.length_finRange]
  omega

/-- The base projection: coordinate `0` of block `u` becomes the base variable `u`, all other
coordinates become constants with even total parity. -/
def baseVarMap (M K : Nat) : Fin (M * (K + 1)) → Sum Bool (Fin M) :=
  liftVarMap (fun _ => none)

/-- Every encoded clause that the base projection does not satisfy projects onto a clause of the
base formula. -/
theorem baseVarMap_hax {M K : Nat} (hK : 1 ≤ K) (H : CNF M) :
    ∀ c ∈ liftXorCNF H K, clauseFixedTrue (baseVarMap M K) c = false →
      projClause (baseVarMap M K) c ∈ H := by
  intro c hc hft
  obtain ⟨C, hC, hcl⟩ := List.mem_flatMap.mp hc
  unfold baseVarMap at hft ⊢
  rw [liftXorClause_proj (liftVarMap _) (liftVarMap_block (goodBlocks_none hK)) C c hcl hft]
  exact hC

/-- **`PCR` projection.** Every `PCR` refutation of the XOR lift `liftXorCNF H K` (`K ≥ 1`) yields a
`PCR` refutation of `H` of no larger degree and no larger monomial size. -/
theorem liftXor_pcr_project {R : Type} [CommRing R] {M K : Nat} (hK : 1 ≤ K) (H : CNF M)
    (π : PCRProof R (liftXorCNF H K)) :
    ∃ π' : PCRProof R H, π'.deg ≤ π.deg ∧ π'.size ≤ π.size :=
  ⟨projectPCRProof _ (baseVarMap_hax hK H) π, projectPCRProof_deg_and_size_le _ _ π⟩

/-- **`PC` projection.** Every `PC` refutation of the clause polynomials of `liftXorCNF H K`
(`K ≥ 1`) yields one of the clause polynomials of `H` of no larger degree. -/
theorem liftXor_pc_project {R : Type} [CommRing R] {M K : Nat} (hK : 1 ≤ K) (H : CNF M)
    (π : PCProof R ((liftXorCNF H K).map (clausePoly R))) :
    ∃ π' : PCProof R (H.map (clausePoly R)), π'.deg ≤ π.deg :=
  projectPCProof_deg_le _ (baseVarMap_hax hK H) π

/-- **Resolution projection.** Every DAG-like Resolution refutation of `liftXorCNF H K` (`K ≥ 1`)
yields one of `H` of no larger size and no larger width. -/
theorem liftXor_dagRes_project {M K : Nat} (hK : 1 ≤ K) (H : CNF M)
    (π : DAGResProof (liftXorCNF H K)) :
    ∃ π' : DAGResProof H, π'.size ≤ π.size ∧ π'.width ≤ π.width :=
  ⟨projectDAGResProof _ (baseVarMap_hax hK H) π, projectDAGResProof_size_and_width_le _ _ π⟩

/-! ## Section 2: Degree Lower Bounds over Fields of Characteristic Different from `2` -/

/-- **`PC_F` / `PCR_F` degree lower bound for XOR-encoded parity generators.** Over any field with
`(2 : F) ≠ 0`, for any `(r, 2)`-boundary-expanding generator graph and any target `b`, if
`1 ≤ L`, `3 * L ≤ r`, `D + 1 < L`, and `2 * d < L`, then every `PC_F` refutation of the clause
polynomials of `liftedTau G xor b K` and every `PCR_F` refutation of `liftedTau G xor b K`
(`K ≥ 1`) has degree greater than `D`. -/
theorem liftedTau_xor_pc_pcr_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {r L D : Nat} (G : BipartiteGenGraph m n d) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r 2) (hL1 : 1 ≤ L) (h3L : 3 * L ≤ r) (hD1 : D + 1 < L)
    (h2d : 2 * d < L) {K : Nat} (hK : 1 ≤ K) :
    (∀ π : PCProof F ((liftedTau G (fun _ => xorPred d) b K).map (clausePoly F)), D < π.deg) ∧
    (∀ π : PCRProof F (liftedTau G (fun _ => xorPred d) b K), D < π.deg) := by
  obtain ⟨hpc, hpcr⟩ := absrw_nw_xor_pc_pcr_deg_lb h2 G b hexp hL1 h3L hD1 h2d
  refine ⟨fun π => ?_, fun π => ?_⟩
  · obtain ⟨π', hle⟩ := liftXor_pc_project hK _ π
    exact Nat.lt_of_lt_of_le (hpc π') hle
  · obtain ⟨π', hle, _⟩ := liftXor_pcr_project hK _ π
    exact Nat.lt_of_lt_of_le (hpcr π') hle

/-! ## Section 3: Explicit Exponential `PCR_F` and Resolution Lower Bounds -/

/-- **Explicit `PCR_F` lower bound for XOR-encoded generator tautologies.** There is a constant
`C ≥ 8` such that for every field `F` with `(2 : F) ≠ 0`, every `n ≥ C`, every `K ≥ 1`, and every
non-output `b` of the parity generator on `explicitNWGenGraph n`, every `PC_F` refutation of the
clause polynomials of `liftedTau G xor b K` has degree greater than `n / C`, and every `PCR_F`
refutation of `liftedTau G xor b K` has degree greater than `n / C` and monomial size at least
`2 ^ (n / C)`. -/
theorem explicit_liftedTau_xor_pcr_exp_lb :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      ∀ (n : Nat) (hn : C ≤ n) (K : Nat), 1 ≤ K →
        ∀ b : Fin (2 * n) → Bool,
          ¬ InNWRange (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b →
          (∀ π : PCProof F ((liftedTau (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8)
              b K).map (clausePoly F)), n / C < π.deg) ∧
          (∀ π : PCRProof F (liftedTau (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8)
              b K), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) := by
  obtain ⟨C, hC8, hall⟩ := absrw_explicit_nw_xor_pc_pcr_exp_lb
  refine ⟨C, hC8, fun F _ h2 n hn K hK b hb => ?_⟩
  obtain ⟨_, hbase⟩ := hall F h2 n hn
  obtain ⟨hpc, hpcr⟩ := hbase b hb
  refine ⟨fun π => ?_, fun π => ?_⟩
  · obtain ⟨π', hle⟩ := liftXor_pc_project hK _ π
    exact Nat.lt_of_lt_of_le (hpc π') hle
  · obtain ⟨π', hdeg, hsize⟩ := liftXor_pcr_project hK _ π
    obtain ⟨h1, h2'⟩ := hpcr π'
    exact ⟨Nat.lt_of_lt_of_le h1 hdeg, Nat.le_trans h2' hsize⟩

/-- **Explicit Resolution lower bound for XOR-encoded generator tautologies.** There is a constant
`C ≥ 8` such that for every `n ≥ C`, every `K ≥ 1`, and every non-output `b` of the parity generator
on `explicitNWGenGraph n`, every DAG-like Resolution refutation of `liftedTau G xor b K` has width
greater than `n / C` and size at least `2 ^ (n / C)`. -/
theorem explicit_liftedTau_xor_dagRes_exp_lb :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (n : Nat) (hn : C ≤ n) (K : Nat), 1 ≤ K →
      ∀ b : Fin (2 * n) → Bool,
        ¬ InNWRange (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b →
        ∀ π : DAGResProof (liftedTau (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b K),
          n / C < π.width ∧ 2 ^ (n / C) ≤ π.size := by
  obtain ⟨C, hC8, hall⟩ := absrw_explicit_nw_xor_dagRes_exp_lb
  refine ⟨C, hC8, fun n hn K hK b hb π => ?_⟩
  obtain ⟨_, hbase⟩ := hall n hn
  obtain ⟨_, hdag, _⟩ := hbase b hb
  obtain ⟨π', hsize, hwidth⟩ := liftXor_dagRes_project hK _ π
  obtain ⟨h1, h2⟩ := hdag π'
  exact ⟨Nat.lt_of_lt_of_le h1 hwidth, Nat.le_trans h2 hsize⟩

/-! ## Section 4: Simultaneous Hardness and Scope Facts -/

/-- **Simultaneous hardness of one formula family.** There is a constant `C ≥ 8` such that, for
every `k`, every `R ≥ 3 * sbiLiftConst k + 32 * k ^ 2 + 200`, `n = 1208 * R ^ (2 * (k ^ 2 + 1)) ≥ C`,
and every non-output `b` of the parity generator on `explicitNWGenGraph n`, the XOR-encoded
generator tautology `Φ = liftedTau G xor b (4 * (k ^ 2 + 1) + 16)` is unsatisfiable and
1. every `Res(k)` refutation of `Φ` has symbol size greater than `2 ^ (R ^ (k ^ 2 + 1) - 2)`;
2. every DAG-like Resolution refutation of `Φ` has width greater than `n / C` and size at least
   `2 ^ (n / C)`;
3. over every field with `(2 : F) ≠ 0`, every `PCR_F` refutation of `Φ` has degree greater than
   `n / C` and monomial size at least `2 ^ (n / C)`. -/
theorem explicit_liftedTau_simultaneous_hardness :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (k R : Nat), 3 * sbiLiftConst k + 32 * k ^ 2 + 200 ≤ R →
      ∀ (n : Nat) (hn : C ≤ n), n = 1208 * R ^ (2 * (k ^ 2 + 1)) →
        ∀ b : Fin (2 * n) → Bool,
          ¬ InNWRange (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b →
          (liftedTau (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b
            (4 * (k ^ 2 + 1) + 16)).Unsatisfiable ∧
          (∀ π : ResKProof k (liftedTau (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b
              (4 * (k ^ 2 + 1) + 16)), 2 ^ (R ^ (k ^ 2 + 1) - 2) < π.symbolSize) ∧
          (∀ π : DAGResProof (liftedTau (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b
              (4 * (k ^ 2 + 1) + 16)), n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
          (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
            ∀ π : PCRProof F (liftedTau (explicitNWGenGraph n (by omega)) (fun _ => xorPred 8) b
              (4 * (k ^ 2 + 1) + 16)), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) := by
  obtain ⟨C₁, hC₁, hdag⟩ := explicit_liftedTau_xor_dagRes_exp_lb
  obtain ⟨C₂, hC₂, hpcr⟩ := explicit_liftedTau_xor_pcr_exp_lb
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun k R hR n hn hnR b hb => ?_⟩
  have hn1 : C₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : C₂ ≤ n := le_trans (le_max_right _ _) hn
  have hdiv1 : n / max C₁ C₂ ≤ n / C₁ := Nat.div_le_div_left (le_max_left _ _) (by omega)
  have hdiv2 : n / max C₁ C₂ ≤ n / C₂ := Nat.div_le_div_left (le_max_right _ _) (by omega)
  refine ⟨(liftedTau_unsat_iff _ _ _ _).mpr hb,
    fun π => explicit_liftedTau_resK_exp_lb k R hR n _ hnR 8 (by omega) le_rfl _
      (fun _ => xorPred_kImmune 8) b π, fun π => ?_, fun F _ h2 π => ?_⟩
  · obtain ⟨h1, h2⟩ := hdag n hn1 _ (by omega) b hb π
    exact ⟨lt_of_le_of_lt hdiv1 h1, le_trans (Nat.pow_le_pow_right (by norm_num) hdiv1) h2⟩
  · obtain ⟨_, hp⟩ := hpcr F h2 n hn2 (4 * (k ^ 2 + 1) + 16) (by omega) b hb
    obtain ⟨h1, h2'⟩ := hp π
    exact ⟨lt_of_le_of_lt hdiv2 h1, le_trans (Nat.pow_le_pow_right (by norm_num) hdiv2) h2'⟩

/-- **Characteristic `2` is genuinely excluded for parity generators.** Over `ZMod 2`, the
unencoded parity generator tautology on any generator graph has a `PC` refutation of degree at most
`d` (Gaussian elimination), so the `(2 : F) ≠ 0` hypothesis of the parity lower bounds cannot be
dropped for the base formula. -/
theorem base_xor_pc_f2_const_deg (G : BipartiteGenGraph m n d) (b : Fin m → Bool)
    (hnot : ¬ InNWRange G (fun _ => xorPred d) b) :
    ∃ π : PCProof (ZMod 2) (tauPolySys (ZMod 2) G (fun _ => xorPred d) b), π.deg ≤ d :=
  absrw_nw_xor_pc_f2_const_deg_ub G b hnot

/-- **The XOR encoding does not stretch.** With `K ≥ 2` and `n ≥ 1`, the XOR-encoded tautology for a
generator with `2 * n` outputs has `n * (K + 1) > 2 * n` variables, so the encoded generator maps
more seed bits to fewer output bits. -/
theorem liftedTau_vars_exceed_outputs {n K : Nat} (hn : 1 ≤ n) (hK : 2 ≤ K) :
    2 * n < n * (K + 1) := by
  nlinarith

end PNP.RazborovPRGPCRLowerBound
