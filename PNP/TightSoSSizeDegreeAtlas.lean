/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedCliqueCore
import PNP.ExpanderCliqueSoSDegreeLB
import PNP.RelativizedSoSSizeLB
import PNP.SoSAndSheraliAdamsAtlas
import PNP.ALNRelativizedCliqueCNFCore
import PNP.ALNRandomRestrictionCliqueLB
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Tight Sum-of-Squares Size–Degree Atlas & Classical Proof/Complexity Barriers

This synthesis module unites the formalization of Lauria and Nordström,
*Tight Size-Degree Bounds for Sums-of-Squares Proofs* (**CCC 2015**,
`https://doi.org/10.4230/LIPIcs.CCC.2015.448`; full *ECCC* report **TR15-053**,
`https://eccc.weizmann.ac.il/report/2015/053/`), with the broader `PNP` proof-complexity and
complexity-barrier infrastructure:

1. **Matched `DAGRes -> SA -> SoS` Compilation & `m^{O(k)}` Upper Bound (`Section 1`):**
   - Compiles explicit `DAGResProof` refutations (`dagResToSA`, `saToSoS` via
     `SoSAndSheraliAdamsAtlas.dagRes_le_p_sa_le_p_sos`) into `SoSProof` certificates of degree
     `≤ 2 * (π.width + 1)` and monomial size `≤ 2 ^ (π.width + 1) * ((4 * n + 3) * π.size)`
     (`dagRes_compiles_to_sos`).
   - Instantiates the compilation on `relativizeCliqueCNF k m (expanderPartiteGraph k b).toCliqueGraph`
     (`200000 ≤ k ≤ m / (4 * Nat.log2 m)`, `64 * expBlockSize ≤ m`), yielding an explicit degree-`(4k + 4)`
     `SoSProof` of monomial size and term count at most `m ^ (6 * k)` (`relativized_expanderClique_sos_ub`),
     tightly matching the `m ^ (k / (320000 * q))` lower bound of `RelativizedSoSSizeLB`
     (`tight_sos_size_degree_matched`, `tight_sos_exists_family`).

2. **Sharp Contrast with Atserias–Hakoniemi (*SICOMP* 2021) Trade-offs (`Section 2`):**
   - Shows that at `D = 4k + 4` and `n = relN k m (k * expBlockSize)`, we strictly have
     `((D - 2) / 4) ^ 2 < 2 * (n + D)` whenever `16 ≤ m` and `200000 ≤ k ≤ m / (4 * Nat.log2 m)`,
     so the generic Atserias–Hakoniemi trade-off exponent collapses to `0` (`2 ^ 0 = 1`) while
     `RelativizedSoSSizeLB` gives `m^{Ω(k)}` (`ah_quadratic_tradeoff_trivial_on_relativized`).

3. **Unified Relativized Clique & Semi-Algebraic Proof-Complexity Atlas (`Section 3`):**
   - Packages `RelativizedCliqueCore`, `ExpanderCliqueSoSDegreeLB`, `RelativizedSoSSizeLB`,
     `ALNRelativizedCliqueCNFCore` / `ALNRandomRestrictionCliqueLB` (Atserias–Lauria–Nordström,
     *CCC* 2014 / *ToCL* 2016), and `SoSAndSheraliAdamsAtlas` into
     `unified_relativized_clique_proof_atlas`.

4. **Complexity-Theoretic Barriers & Isolated Consistency Capstone (`Section 4`):**
   - Combines `unified_relativized_clique_proof_atlas` with relativization, Razborov–Rudich
     natural proofs, Aaronson–Wigderson algebrization, and Pich's `VTC⁰` / `VNC¹` unprovability
     theorems (`tr15_and_classical_barriers_without_consistency`), isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final synthesis
     (`tr15_grand_tight_sos_and_barrier_capstone`).
-/

namespace PNP.TightSoSSizeDegreeAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ExpanderSoSLowerBounds
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.SoSAndSheraliAdamsAtlas
open PNP.RelativizedCliqueCore
open PNP.ExpanderCliqueSoSDegreeLB
open PNP.RelativizedSoSSizeLB
open PNP.ALNRelativizedCliqueCNFCore
open PNP.ALNRandomRestrictionCliqueLB

/-! ## Section 1: Matched `DAGRes -> SA -> SoS` Upper Bound vs. `m^{Ω(k)}` Lower Bound -/

/-- Compiling any `DAGResProof cnf` via `saToSoS (dagResToSA π)` produces an explicit `SoSProof cnf`
of degree at most `2 * (π.width + 1)` and monomial size and term count at most
`2 ^ (π.width + 1) * ((4 * n + 3) * π.size)`. -/
theorem dagRes_compiles_to_sos {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    let π_sos := saToSoS (dagResToSA π)
    π_sos.degree ≤ 2 * (π.width + 1) ∧
    π_sos.monomialSize ≤ 2 ^ (π.width + 1) * ((4 * n + 3) * π.size) ∧
    π_sos.termCount ≤ 2 ^ (π.width + 1) * ((4 * n + 3) * π.size) := by
  obtain ⟨hSA, hSoS, _⟩ := dagRes_le_p_sa_le_p_sos
  have h1 := hSA π
  have h2 := hSoS (dagResToSA π)
  have hpow : 2 ^ (dagResToSA π).degree ≤ 2 ^ (π.width + 1) :=
    Nat.pow_le_pow_right (by omega) h1.2.1
  refine ⟨Nat.le_trans h2.1 (Nat.mul_le_mul_left 2 h1.2.1), ?_, ?_⟩
  · exact Nat.le_trans h2.2.1 (Nat.mul_le_mul hpow h1.2.2.1)
  · exact Nat.le_trans h2.2.2 (Nat.mul_le_mul hpow h1.2.2.1)

private theorem rel_log2_ge_four {m : Nat} (hm : 16 ≤ m) : 4 ≤ Nat.log2 m := by
  by_contra hlt
  have h1 : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt (by omega : m ≠ 0)).mp (Nat.lt_succ_self _)
  have h2 : Nat.log2 m + 1 ≤ 4 := by omega
  have h3 : 2 ^ (Nat.log2 m + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) h2
  have h4 : 2 ^ 4 = 16 := rfl
  omega

/-- **Matched Degree-`O(k)`, Size-`m^{O(k)}` `SoS` Upper Bound (`relativized_expanderClique_sos_ub`):**
when `16 ≤ m`, `200000 ≤ k ≤ m / (4 * Nat.log2 m)`, and `64 * expBlockSize ≤ m`, the relativized
expander `k`-clique CNF `relativizeCliqueCNF k m (expanderPartiteGraph k b).toCliqueGraph` admits an
explicit `SoSProof` of degree at most `4 * k + 4` and monomial size and term count at most `m ^ (6 * k)`. -/
theorem relativized_expanderClique_sos_ub {k m : Nat}
    (hm : 16 ≤ m) (hk_min : 200000 ≤ k) (hk_max : k ≤ m / (4 * Nat.log2 m))
    (hexp : 64 * expBlockSize ≤ m)
    (b : Fin (2 * (expN₀ * k)) → Bool)
    (hunsat : ∀ x : Fin (expN₀ * k) → Bool, f2MatVec (explicitExpanderMat (expN₀ * k)) x ≠ b) :
    let G := (expanderPartiteGraph k b).toCliqueGraph
    let F := relativizeCliqueCNF k m G
    ∃ π_sos : SoSProof F,
      π_sos.degree ≤ 4 * k + 4 ∧
      π_sos.monomialSize ≤ m ^ (6 * k) ∧
      π_sos.termCount ≤ m ^ (6 * k) := by
  intro G F
  have hmain := relativized_expanderClique_tight_size_degree hm hk_min hk_max b hunsat
  have hn_le : relN k m G.numV ≤ (5 + 2 * expBlockSize) * k * m := hmain.2.2.1
  obtain ⟨π_res, hw_res, hsz_res⟩ := hmain.2.2.2.2.1
  have hlog4 : 4 ≤ Nat.log2 m := rel_log2_ge_four hm
  have hk_mul : k * (4 * Nat.log2 m) ≤ m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Nat.log2 m)).mp hk_max
  have hk_le_m : k ≤ m := by
    calc k ≤ k * 16 := Nat.le_mul_of_pos_right k (by omega)
      _ ≤ k * (4 * Nat.log2 m) := Nat.mul_le_mul_left k (by omega)
      _ ≤ m := hk_mul
  have hcomp := dagRes_compiles_to_sos π_res
  let π_sos := saToSoS (dagResToSA π_res)
  have hdeg : π_sos.degree ≤ 4 * k + 4 := by
    dsimp only [π_sos]
    have h1 := hcomp.1
    omega
  have hpow2 : 2 ^ (π_res.width + 1) ≤ m ^ (k + 1) := by
    calc 2 ^ (π_res.width + 1) ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 ^ (2 * (k + 1)) := by congr 1
      _ = (2 ^ 2) ^ (k + 1) := Nat.pow_mul 2 2 (k + 1)
      _ = 4 ^ (k + 1) := rfl
      _ ≤ m ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
  have h4n3 : 4 * relN k m G.numV + 3 ≤ m ^ 4 := by
    have he1 : 1 ≤ expBlockSize := one_le_expBlockSize
    have hcoeff : 4 * (5 + 2 * expBlockSize) ≤ 64 * expBlockSize := by omega
    have hkm_m2 : k * m ≤ m * m := Nat.mul_le_mul_right m hk_le_m
    have h4n_le : 4 * relN k m G.numV ≤ m * (m * m) :=
      calc 4 * relN k m G.numV
          ≤ 4 * ((5 + 2 * expBlockSize) * k * m) := Nat.mul_le_mul_left 4 hn_le
        _ = (4 * (5 + 2 * expBlockSize)) * (k * m) := by
            rw [Nat.mul_assoc, Nat.mul_assoc]
        _ ≤ (64 * expBlockSize) * (m * m) := Nat.mul_le_mul hcoeff hkm_m2
        _ ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) hexp
    have hm_le_m3 : m ≤ m * (m * m) :=
      Nat.le_mul_of_pos_right m (Nat.mul_pos (by omega) (by omega))
    have h3_le_m3 : 3 ≤ m * (m * m) := by omega
    calc 4 * relN k m G.numV + 3
        ≤ m * (m * m) + m * (m * m) := Nat.add_le_add h4n_le h3_le_m3
      _ = 2 * (m * (m * m)) := by omega
      _ ≤ m * (m * (m * m)) := Nat.mul_le_mul_right _ (by omega)
      _ = m ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
  have hkm4 : 64 * k * k * expBlockSize * m ≤ m ^ 4 := by
    have h1 : 64 * k * k * expBlockSize * m = (64 * expBlockSize) * (k * (k * m)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [h1]
    have h2 : k * (k * m) ≤ m * (m * m) :=
      Nat.mul_le_mul hk_le_m (Nat.mul_le_mul_right m hk_le_m)
    calc (64 * expBlockSize) * (k * (k * m)) ≤ m * (m * (m * m)) := Nat.mul_le_mul hexp h2
      _ = m ^ 4 := by simp [Nat.pow_succ, Nat.mul_assoc]
  have hres_m4k : π_res.size ≤ m ^ (4 * k) :=
    calc π_res.size ≤ (64 * k * k * expBlockSize * m) ^ k := hsz_res
      _ ≤ (m ^ 4) ^ k := Nat.pow_le_pow_left hkm4 k
      _ = m ^ (4 * k) := (Nat.pow_mul m 4 k).symm
  have hbound : 2 ^ (π_res.width + 1) * ((4 * relN k m G.numV + 3) * π_res.size) ≤ m ^ (6 * k) := by
    calc 2 ^ (π_res.width + 1) * ((4 * relN k m G.numV + 3) * π_res.size)
        ≤ m ^ (k + 1) * (m ^ 4 * m ^ (4 * k)) :=
          Nat.mul_le_mul hpow2 (Nat.mul_le_mul h4n3 hres_m4k)
      _ = m ^ ((k + 1) + (4 + 4 * k)) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ m ^ (6 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨π_sos, hdeg, Nat.le_trans hcomp.2.1 hbound, Nat.le_trans hcomp.2.2 hbound⟩

/-- **Tight Size–Degree Separation & Match (`tight_sos_size_degree_matched`, `Theorem 1.1` /
`Theorem 4.12`):** in the regime `16 ≤ m`, `200000 ≤ k ≤ m / (4 * Nat.log2 m)`, `80000 * p < q`,
`480000 * q ≤ k`, `k ^ q ≤ m ^ p`, `(4 * Nat.log2 m) ^ (160000 * q) ≤ m`, and
`64 * expBlockSize ≤ m`:
1. `relativizeCliqueCNF k m G` is an unsatisfiable `4`-CNF over `O(k * m)` variables and `O(k^2 * m^2)`
   clauses;
2. `DAGRes` refutes it in width `≤ 2 * k + 1` and size `≤ m ^ (4 * k)`;
3. `SoS` refutes it in degree `≤ 4 * k + 4` and monomial size and term count `≤ m ^ (6 * k)`;
4. Every `SoSProof` requires `m ^ (k / (320000 * q))` monomials and total size. -/
theorem tight_sos_size_degree_matched {k m p q : Nat}
    (hm : 16 ≤ m) (hk_min : 200000 ≤ k) (hk_max : k ≤ m / (4 * Nat.log2 m))
    (hpq : 80000 * p < q) (hkq : 480000 * q ≤ k) (hkmp : k ^ q ≤ m ^ p)
    (hlogm : (4 * Nat.log2 m) ^ (160000 * q) ≤ m) (hexp : 64 * expBlockSize ≤ m)
    (b : Fin (2 * (expN₀ * k)) → Bool)
    (hunsat : ∀ x : Fin (expN₀ * k) → Bool, f2MatVec (explicitExpanderMat (expN₀ * k)) x ≠ b) :
    let G := (expanderPartiteGraph k b).toCliqueGraph
    let F := relativizeCliqueCNF k m G
    F.Unsatisfiable ∧
    cnfWidth F ≤ 4 ∧
    relN k m G.numV ≤ (5 + 2 * expBlockSize) * k * m ∧
    F.length ≤ (7 + 3 * expBlockSize * expBlockSize) * k * k * m * m ∧
    (∃ π_res : DAGResProof F, π_res.width ≤ 2 * k + 1 ∧ π_res.size ≤ m ^ (4 * k)) ∧
    (∃ π_sos : SoSProof F,
      π_sos.degree ≤ 4 * k + 4 ∧ π_sos.monomialSize ≤ m ^ (6 * k) ∧
      π_sos.termCount ≤ m ^ (6 * k)) ∧
    ∀ π : SoSProof F, m ^ (k / (320000 * q)) ≤ π.monomialSize ∧ m ^ (k / (320000 * q)) ≤ π.size := by
  have hmain := relativized_expanderClique_tight_size_degree hm hk_min hk_max b hunsat
  have hasymp := hmain.2.2.2.2.2.2 p q hpq hkq hkmp hlogm hexp
  have hsos_ub := relativized_expanderClique_sos_ub hm hk_min hk_max hexp b hunsat
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hasymp.1, hsos_ub, hasymp.2⟩

/-- **Existential Tight `SoS` Size–Degree Family (`tight_sos_exists_family`):**
unpacks deterministic expander existence (`exists_unsat_f2_rhs`) to witness `tight_sos_size_degree_matched`
for every valid tuple `(k, m, p, q)`. -/
theorem tight_sos_exists_family {k m p q : Nat}
    (hm : 16 ≤ m) (hk_min : 200000 ≤ k) (hk_max : k ≤ m / (4 * Nat.log2 m))
    (hpq : 80000 * p < q) (hkq : 480000 * q ≤ k) (hkmp : k ^ q ≤ m ^ p)
    (hlogm : (4 * Nat.log2 m) ^ (160000 * q) ≤ m) (hexp : 64 * expBlockSize ≤ m) :
    ∃ b : Fin (2 * (expN₀ * k)) → Bool,
      let G := (expanderPartiteGraph k b).toCliqueGraph
      let F := relativizeCliqueCNF k m G
      F.Unsatisfiable ∧
      cnfWidth F ≤ 4 ∧
      (∃ π_res : DAGResProof F, π_res.width ≤ 2 * k + 1 ∧ π_res.size ≤ m ^ (4 * k)) ∧
      (∃ π_sos : SoSProof F,
        π_sos.degree ≤ 4 * k + 4 ∧ π_sos.monomialSize ≤ m ^ (6 * k) ∧
        π_sos.termCount ≤ m ^ (6 * k)) ∧
      ∀ π : SoSProof F,
        m ^ (k / (320000 * q)) ≤ π.monomialSize ∧ m ^ (k / (320000 * q)) ≤ π.size := by
  have hn : 1 ≤ expN₀ * k := by dsimp [expN₀]; omega
  obtain ⟨b, hb⟩ := exists_unsat_f2_rhs (expN₀ * k) hn (explicitExpanderMat (expN₀ * k))
  have hm_all := tight_sos_size_degree_matched hm hk_min hk_max hpq hkq hkmp hlogm hexp b hb
  exact ⟨b, hm_all.1, hm_all.2.1, hm_all.2.2.2.2.1, hm_all.2.2.2.2.2.1, hm_all.2.2.2.2.2.2⟩

/-! ## Section 2: Contrast with Atserias–Hakoniemi (*SICOMP* 2021) Trade-offs -/

/-- **Low-Degree Collapse of Atserias–Hakoniemi vs. Relativized `m^{Ω(k)}` Bound:**
at `D = 4 * k + 4` (`O(k)`) and `n = relN k m (k * expBlockSize)` (`O(k * m)`), whenever
`16 ≤ m` and `200000 ≤ k ≤ m / (4 * Nat.log2 m)`, we strictly have `((D - 2) / 4) ^ 2 < 2 * (n + D)`.
Consequently, the generic Atserias–Hakoniemi monomial-size exponent `((D - 2) / 4) ^ 2 / (2 * (n + D))`
evaluates to `0` (`2 ^ 0 = 1`), whereas `tight_sos_size_degree_matched` establishes `m ^ Ω(k)`
monomial size at the exact same degree `D = 4 * k + 4`. -/
theorem ah_quadratic_tradeoff_trivial_on_relativized {k m : Nat}
    (hm : 16 ≤ m) (hk_min : 200000 ≤ k) (hk_max : k ≤ m / (4 * Nat.log2 m)) :
    let n := relN k m (k * expBlockSize)
    let D := 4 * k + 4
    0 < n ∧ 4 ≤ D ∧
    ((D - 2) / 4) ^ 2 < 2 * (n + D) ∧
    ((D - 2) / 4) ^ 2 / (2 * (n + D)) = 0 ∧
    2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) = 1 := by
  intro n D
  have hlog4 : 4 ≤ Nat.log2 m := rel_log2_ge_four hm
  have hk_mul : k * (4 * Nat.log2 m) ≤ m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4 * Nat.log2 m)).mp hk_max
  have hk_le_m : k ≤ m := by
    calc k ≤ k * 16 := Nat.le_mul_of_pos_right k (by omega)
      _ ≤ k * (4 * Nat.log2 m) := Nat.mul_le_mul_left k (by omega)
      _ ≤ m := hk_mul
  have hn_pos : 0 < n := by
    dsimp [n]
    unfold relN thrN
    omega
  have hD_ge4 : 4 ≤ D := by dsimp [D]; omega
  have hdivD : (D - 2) / 4 = k := by
    dsimp [D]
    omega
  have hn_ge_km : k * m ≤ n := by
    dsimp [n]
    unfold relN thrN cliqueN
    have he1 : 1 ≤ expBlockSize := one_le_expBlockSize
    have hk_eq : m * (2 * (k * expBlockSize) + 1) = 2 * ((k * m) * expBlockSize) + m := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hkm_le : k * m ≤ (k * m) * expBlockSize := Nat.le_mul_of_pos_right _ he1
    omega
  have hlt : ((D - 2) / 4) ^ 2 < 2 * (n + D) := by
    rw [hdivD]
    calc k ^ 2 = k * k := Nat.pow_two k
      _ ≤ k * m := Nat.mul_le_mul_left k hk_le_m
      _ ≤ n := hn_ge_km
      _ < 2 * (n + D) := by omega
  have hq0 : ((D - 2) / 4) ^ 2 / (2 * (n + D)) = 0 := Nat.div_eq_of_lt hlt
  refine ⟨hn_pos, hD_ge4, hlt, hq0, by rw [hq0, Nat.pow_zero]⟩

/-! ## Section 3: Unified Relativized Clique & Semi-Algebraic Proof-Complexity Atlas -/

/-- **Unified Relativized Clique & SoS Proof-Complexity Atlas
(`unified_relativized_clique_proof_atlas`):**
packages the complete hierarchy of relativized clique and semi-algebraic size–degree bounds:
1. **Unrelativized `k-Clique` Core (`RelativizedCliqueCore`):** `3`-CNF encoding, domain-width `≤ 2`,
   `O(N^k)` `DAGRes` width-`(k + 1)` refutation, `1`-clique satisfiability, and `SoS -> BlockSoS`
   domain-degree preservation (`Proposition 3.2`, `Proposition 3.4`).
2. **Deterministic Expander `k-Clique` Domain-Degree LB (`ExpanderCliqueSoSDegreeLB`, `Theorem 3.9`):**
   for `2 ≤ k`, `k / 40000 ≤ sosProofDomainDeg` (`1 ≤ sosProofDomainDeg`) paired with `DAGRes`
   width `≤ k + 1` and size `≤ (16 * k * (k * expBlockSize)) ^ k + 3`.
3. **Relativized `SoS` Tight `m^{Ω(k)}` vs. `m^{O(k)}` Bounds (`RelativizedSoSSizeLB`, `Theorem 4.12`
   + `relativized_expanderClique_sos_ub`):** explicit `4`-CNF family with `DAGRes` width `≤ 2k + 1`,
   `SoS` degree `≤ 4k + 4`, `SoS` monomial size `≤ m^{6k}`, and `SoS` lower bound
   `m ^ (k / (320000 * q))` in the `D ≪ √n` regime where Atserias–Hakoniemi gives `2 ^ 0 = 1`.
4. **Atserias–Lauria–Nordström Resolution Width–Size Sharpness (`ALNRelativizedCliqueCNFCore`,
   `ALNRandomRestrictionCliqueLB`):** narrow width-`(2k + h + 2)`, size-`N^{O(k)}` refutations vs.
   `m ^ h ≤ Nat.choose k h * π.size` and `h ≤ π.width` lower bounds.
5. **Semi-Algebraic Size–Degree–Bit-Complexity Atlas (`SoSAndSheraliAdamsAtlas`):**
   `DAGRes ≤_p SA ≤_p SoS`, `TreeSA ⊊_p SA`, Atserias–Hakoniemi trade-offs and `2^Ω(n)` expander
   bounds, and clocked verifiers / O'Donnell / `TreeRef` obstructions. -/
theorem unified_relativized_clique_proof_atlas :
    -- (1) RelativizedCliqueCore (`Prop 3.2`, `Prop 3.4`, `1`-Clique sat):
    ((∀ (k : Nat) (G : CliqueGraph),
        cnfWidth (cliqueCNF k G) ≤ 3 ∧
        cnfDomainWidth (cliqueDom k G.numV) (cliqueCNF k G) ≤ 2) ∧
      (∀ {k : Nat}, 2 ≤ k → ∀ (G : CliqueGraph),
        ¬HasClique G k →
        ∃ π : DAGResProof (cliqueCNF k G),
          π.width ≤ k + 1 ∧ π.size ≤ (16 * k * max G.numV 1) ^ k + 3) ∧
      (∀ (G : CliqueGraph), 1 ≤ G.numV →
        ∃ a : Assignment (cliqueN 1 G.numV), (cliqueCNF 1 G).eval a = true) ∧
      (∀ {k : Nat} (G : PartiteGraph k) (π : SoSProof (cliqueCNF k G.toCliqueGraph)),
        ∃ π' : BlockSoSProof G,
          π'.domainDeg ≤ sosProofDomainDeg (cliqueDom k G.numV) π + 1)) ∧
    -- (2) ExpanderCliqueSoSDegreeLB (`Theorem 3.9` domain-degree `Ω(k)` LB vs. `DAGRes` UB):
    (∀ {k : Nat}, 2 ≤ k → ∀ (b : Fin (2 * (expN₀ * k)) → Bool),
      (∀ x : Fin (expN₀ * k) → Bool, f2MatVec (explicitExpanderMat (expN₀ * k)) x ≠ b) →
      (cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph).Unsatisfiable ∧
      (∀ π : SoSProof (cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph),
        k / 40000 ≤ sosProofDomainDeg (cliqueDom k (k * expBlockSize)) π ∧
        1 ≤ sosProofDomainDeg (cliqueDom k (k * expBlockSize)) π) ∧
      (∃ π : DAGResProof (cliqueCNF k (expanderPartiteGraph k b).toCliqueGraph),
        π.width ≤ k + 1 ∧ π.size ≤ (16 * k * (k * expBlockSize)) ^ k + 3)) ∧
    -- (3) RelativizedSoSSizeLB (`Theorem 4.12`) + Matched `SoS` UB + AH Low-Degree Contrast:
    ((∀ {k m p q : Nat},
        16 ≤ m → 200000 ≤ k → k ≤ m / (4 * Nat.log2 m) →
        80000 * p < q → 480000 * q ≤ k → k ^ q ≤ m ^ p →
        (4 * Nat.log2 m) ^ (160000 * q) ≤ m → 64 * expBlockSize ≤ m →
        ∃ b : Fin (2 * (expN₀ * k)) → Bool,
          let G := (expanderPartiteGraph k b).toCliqueGraph
          let F := relativizeCliqueCNF k m G
          F.Unsatisfiable ∧ cnfWidth F ≤ 4 ∧
          (∃ π_res : DAGResProof F, π_res.width ≤ 2 * k + 1 ∧ π_res.size ≤ m ^ (4 * k)) ∧
          (∃ π_sos : SoSProof F,
            π_sos.degree ≤ 4 * k + 4 ∧ π_sos.monomialSize ≤ m ^ (6 * k) ∧
            π_sos.termCount ≤ m ^ (6 * k)) ∧
          ∀ π : SoSProof F,
            m ^ (k / (320000 * q)) ≤ π.monomialSize ∧ m ^ (k / (320000 * q)) ≤ π.size) ∧
      (∀ {k m : Nat}, 16 ≤ m → 200000 ≤ k → k ≤ m / (4 * Nat.log2 m) →
        let n := relN k m (k * expBlockSize)
        let D := 4 * k + 4
        ((D - 2) / 4) ^ 2 < 2 * (n + D) ∧
        2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) = 1)) ∧
    -- (4) Atserias–Lauria–Nordström Resolution Width–Size Sharpness (`ALN`):
    ((∀ {k m h : Nat}, 1 ≤ m → h < k →
        ∃ π : DAGResProof (alnCNF k m h),
          π.width ≤ 2 * k + h + 2 ∧ π.size ≤ (2 * alnN k m h + 1) ^ (2 * k + h + 3)) ∧
      (∀ {k m h : Nat} (π : DAGResProof (alnCNF k m h)), m ^ h ≤ Nat.choose k h * π.size) ∧
      (∀ {k m h : Nat}, 1 ≤ m → ∀ (π : DAGResProof (alnCNF k m h)), h ≤ π.width)) ∧
    -- (5) Semi-Algebraic Atlas (`SoSAndSheraliAdamsAtlas`):
    ((∀ {n : Nat} {cnf : CNF n} (π : DAGResProof cnf),
        (dagResToSA π).degree ≤ π.width + 1 ∧ (dagResToSA π).termCount ≤ (4 * n + 3) * π.size) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : SAProof cnf),
        (saToSoS π).degree ≤ 2 * π.degree ∧ (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount) ∧
      (∀ {n D : Nat} {cnf : CNF n}, 0 < n → 4 ≤ D →
        SoSPseudoExpectation D cnf → ∀ π : SoSProof cnf,
          2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
        ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size)) := by
  refine ⟨⟨fun k G => ⟨cliqueCNF_width_le_three k G, cliqueCNF_domainWidth_le_two k G⟩,
      fun hk G hno => cliqueCNF_dagRes_refutation hk G hno,
      fun G hN => one_clique_satisfiable G hN,
      fun G π => clique_sos_to_block_sos G π⟩,
    fun hk b hunsat =>
      let hdeg := expanderClique_sos_domainDeg_lb hk b hunsat
      ⟨hdeg.1, fun π => ⟨(hdeg.2 π).1, (hdeg.2 π).2.1⟩,
        expanderClique_unsat_and_dagRes_ub hk b hunsat⟩,
    ⟨fun hm hk_min hk_max hpq hkq hkmp hlogm hexp =>
        tight_sos_exists_family hm hk_min hk_max hpq hkq hkmp hlogm hexp,
      fun hm hk_min hk_max =>
        let h := ah_quadratic_tradeoff_trivial_on_relativized hm hk_min hk_max
        ⟨h.2.2.1, h.2.2.2.2⟩⟩,
    ⟨fun hm hhk => alnCNF_narrow_and_short_refutation hm hhk,
      fun π => aln_dagRes_size_lower_bound π,
      fun hm π => aln_dagRes_width_lower_bound hm π⟩,
    ?_⟩
  obtain ⟨hSA, hSoS, _⟩ := dagRes_le_p_sa_le_p_sos
  obtain ⟨hAH, _, _, ⟨C, hC, hExp⟩, _⟩ := ah_tradeoffs_and_expander_bounds
  exact ⟨fun π => ⟨(hSA π).2.1, (hSA π).2.2.1⟩,
    fun π => ⟨(hSoS π).1, (hSoS π).2.1⟩,
    fun hn hD E π => hAH hn hD E π,
    ⟨C, hC, hExp⟩⟩

/-! ## Section 4: Complexity-Theoretic Barriers & Isolated Consistency Capstone -/

/-- **Unconditional Proof-Complexity & Classical Barriers Synthesis
(`tr15_and_classical_barriers_without_consistency`):**
unites `unified_relativized_clique_proof_atlas` with the consistency-free classical complexity
barriers across the repository (`three_barriers_p_vs_np_synthesis`,
`algebrization_prevents_p_eq_np_and_p_neq_np`, `razborov_rudich_natural_proofs_barrier`, and Pich's
`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf` /
`vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`), without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem tr15_and_classical_barriers_without_consistency :
    -- (1) Complete Relativized Clique & Tight SoS Size–Degree Atlas (`TR15` + `ALN` + `AH`):
    ((∀ (k : Nat) (G : CliqueGraph),
        cnfWidth (cliqueCNF k G) ≤ 3 ∧
        cnfDomainWidth (cliqueDom k G.numV) (cliqueCNF k G) ≤ 2) ∧
      (∀ {k m p q : Nat},
        16 ≤ m → 200000 ≤ k → k ≤ m / (4 * Nat.log2 m) →
        80000 * p < q → 480000 * q ≤ k → k ^ q ≤ m ^ p →
        (4 * Nat.log2 m) ^ (160000 * q) ≤ m → 64 * expBlockSize ≤ m →
        ∃ b : Fin (2 * (expN₀ * k)) → Bool,
          let G := (expanderPartiteGraph k b).toCliqueGraph
          let F := relativizeCliqueCNF k m G
          F.Unsatisfiable ∧ cnfWidth F ≤ 4 ∧
          (∃ π_res : DAGResProof F, π_res.width ≤ 2 * k + 1 ∧ π_res.size ≤ m ^ (4 * k)) ∧
          (∃ π_sos : SoSProof F,
            π_sos.degree ≤ 4 * k + 4 ∧ π_sos.monomialSize ≤ m ^ (6 * k) ∧
            π_sos.termCount ≤ m ^ (6 * k)) ∧
          ∀ π : SoSProof F,
            m ^ (k / (320000 * q)) ≤ π.monomialSize ∧ m ^ (k / (320000 * q)) ≤ π.size) ∧
      (∀ {k m h : Nat}, 1 ≤ m → h < k →
        ∃ π : DAGResProof (alnCNF k m h),
          π.width ≤ 2 * k + h + 2 ∧ π.size ≤ (2 * alnN k m h + 1) ^ (2 * k + h + 3)) ∧
      (∀ {k m h : Nat} (π : DAGResProof (alnCNF k m h)), m ^ h ≤ Nat.choose k h * π.size)) ∧
    -- (2) Relativization, Natural Proofs & Algebrization (`AlgebrizationBarrier`):
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (3) Pich's `VTC⁰` (`≡ TC⁰-Frege`) & `VNC¹` (`≡ Frege`) Conditional Unprovability:
    (∀ {d A k : Nat} {invDenom : Nat → Nat} (F : PNP.PichVTC0AndVNC1Unprovability.TC0PRF d A k),
      PNP.PichVTC0AndVNC1Unprovability.TC0PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
            premForm.hasStrVar cVar = false →
            ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
              (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
              (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
              (∀ n ≥ n₀,
                PNP.Depth3TC0AndPRFFrontier.tc0CompiledPolyBound A k n + 1 ≤
                  sTerm.eval (ρ n) (fun _ => [])) →
              ∀ (P : PNP.SATCertificate.Word → Bool),
                PNP.SecondOrderBoundedArith.InUniformTC0 P →
                PNP.NaturalProofsBarrier.LargeDensity (fun _ T => P T) invDenom →
                (∀ n ≥ n₀, ∀ T : PNP.SATCertificate.Word, T.length = 2 ^ n → P T = true →
                  PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
                    (PNP.ParisWilkieAC0FregeIndependence.updateEnv
                      (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) tVar T)
                      mVar (PNP.SecondOrderBoundedArith.pow2Table n))
                    premForm = true) →
                IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
                  [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                   (cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
                  [PNP.SecondOrderBoundedArith.isPow2TableForm mVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                   premForm,
                   PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
                     (max (max nTerm.maxVar sTerm.maxVar)
                       (PNP.VTC0AndVNC1KPTWitnessing.ttBitAtWord tVar mVar xVar nTerm pow2Term
                         (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
                  [PNP.VTC0AndVNC1KPTWitnessing.circuitLBTTBodyS2
                     tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    (∀ {c d A k : Nat} {invDenom : Nat → Nat} (F : PNP.PichVTC0AndVNC1Unprovability.NC1PRF c d A k),
      PNP.PichVTC0AndVNC1Unprovability.NC1PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
            premForm.hasStrVar cVar = false →
            ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
              (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
              (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
              (∀ n ≥ n₀,
                PNP.PichVTC0AndVNC1Unprovability.nc1CompiledPolyBound A k n + 1 ≤
                  sTerm.eval (ρ n) (fun _ => [])) →
              ∀ (P : PNP.SATCertificate.Word → Bool),
                PNP.SecondOrderBoundedArith.InUniformNC1 P →
                PNP.NaturalProofsBarrier.LargeDensity (fun _ T => P T) invDenom →
                (∀ n ≥ n₀, ∀ T : PNP.SATCertificate.Word, T.length = 2 ^ n → P T = true →
                  PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
                    (PNP.ParisWilkieAC0FregeIndependence.updateEnv
                      (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) tVar T)
                      mVar (PNP.SecondOrderBoundedArith.pow2Table n))
                    premForm = true) →
                IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vnc1
                  [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                   (cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
                  [PNP.SecondOrderBoundedArith.isPow2TableForm mVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                   premForm,
                   PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
                     (max (max nTerm.maxVar sTerm.maxVar)
                       (PNP.VTC0AndVNC1KPTWitnessing.ttBitAtWord tVar mVar xVar nTerm pow2Term
                         (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
                  [PNP.VTC0AndVNC1KPTWitnessing.circuitLBTTBodyS2
                     tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) := by
  have hU := unified_relativized_clique_proof_atlas
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hA := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  refine ⟨⟨hU.1.1, hU.2.2.1.1, hU.2.2.2.1.1, hU.2.2.2.1.2.1⟩,
    ⟨h3.1.1, h3.1.2.1, PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
      hA.1.1, hA.2.1.1⟩,
    PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
    PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf⟩

/-- **Grand Relativized `SoS` & Four-Barrier Capstone (`tr15_grand_tight_sos_and_barrier_capstone`):**
the sole theorem in this atlas taking `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
isolating the consistency hypothesis strictly to this final synthesis combining
`unified_relativized_clique_proof_atlas`, `tr15_and_classical_barriers_without_consistency`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem tr15_grand_tight_sos_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {k m p q : Nat},
        16 ≤ m → 200000 ≤ k → k ≤ m / (4 * Nat.log2 m) →
        80000 * p < q → 480000 * q ≤ k → k ^ q ≤ m ^ p →
        (4 * Nat.log2 m) ^ (160000 * q) ≤ m → 64 * expBlockSize ≤ m →
        ∃ b : Fin (2 * (expN₀ * k)) → Bool,
          let G := (expanderPartiteGraph k b).toCliqueGraph
          let F := relativizeCliqueCNF k m G
          F.Unsatisfiable ∧ cnfWidth F ≤ 4 ∧
          (∃ π_res : DAGResProof F, π_res.width ≤ 2 * k + 1 ∧ π_res.size ≤ m ^ (4 * k)) ∧
          (∃ π_sos : SoSProof F,
            π_sos.degree ≤ 4 * k + 4 ∧ π_sos.monomialSize ≤ m ^ (6 * k) ∧
            π_sos.termCount ≤ m ^ (6 * k)) ∧
          ∀ π : SoSProof F,
            m ^ (k / (320000 * q)) ≤ π.monomialSize ∧ m ^ (k / (320000 * q)) ≤ π.size) ∧
      (∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have hT := tr15_and_classical_barriers_without_consistency
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hT.1.2.1, hT.2.1.1, hT.2.1.2.2.1⟩, hG.1.1.2.2.2.2.2.2, hG.2.2.2.1⟩

end PNP.TightSoSSizeDegreeAtlas
