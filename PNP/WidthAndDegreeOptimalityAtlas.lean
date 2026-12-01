/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphOrderingPrincipleCore
import PNP.BonetGalesiWidthOptimalityLB
import PNP.GalesiLauriaPCDegreeOptimalityLB

/-!
# Width, Degree & Size–Trade-Off Optimality Atlas for Graph Ordering Principles

Synthesis module unifying the core graph ordering construction (`GraphOrderingPrincipleCore`),
Bonet–Galesi's `Ω(√N)` Resolution width lower bound and `BSW` size–width optimality theorem
(`BonetGalesiWidthOptimalityLB`), and Galesi–Lauria's field-independent `Ω(√N)` `PC_F`/`PCR_F`
degree and `SA` rank lower bounds (`GalesiLauriaPCDegreeOptimalityLB`).

## Main Results

1. **`gt_and_mgt_upper_bounds_summary`:**
   - Unsatisfiability, `cnfWidth ≤ 22` / `cnfMaxLen ≤ 22`, and polynomial `O(n^3)` Regular/`DAG`
     Resolution refutations of `GT_n` and constant-width `MGT(explicitMGTGraph n)` alongside
     `O(n^3 log n)` all-ring `PCR` refutations (Gunnar Stålmarck, *Acta Informatica*
     33(3):277–280, 1996, `doi:10.1007/s002360050044`).
2. **`width_and_degree_tradeoff_optimality_atlas`:**
   - Grand synthesis at `n ≥ 12288` over every `[Field F]`, pairing the `O(n^3)`/`O(n^3 log n)`
     upper bounds on `MGT(explicitMGTGraph n)` with `Ω(√N)` Resolution width (`n / 256 ≤ width`),
     Ben-Sasson–Wigderson size–width trade-off optimality, `2^{Ω(n)}` `TreeRes` lower bounds,
     field-independent `Ω(√N)` `PC_F`/`PCR_F` degree (`n / 512 < deg`), Impagliazzo–Pudlák–Sgall
     size–degree trade-off optimality, and unconditional `(n + 1) / 4 < SA.degree` on `GT_n`.
3. **`width_degree_tree_regular_separation_atlas`:**
   - Combines superpolynomial `RegularRes`/`DAGRes` vs. `TreeRes` p-simulation failure on constant-
     width `MGT(G)` (`treeRes_strictly_p_dominated_on_mgt`) with universal all-field `PC_F`/`PCR_F`
     degree and `SA` rank lower bounds.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WidthAndDegreeOptimalityAtlas

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.BSWWidthSizeAndExpanderRes
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.PCRSizeDegreeTradeoff
open PNP.SheraliAdamsCore
open PNP.GraphOrderingPrincipleCore
open PNP.BonetGalesiWidthOptimalityLB
open PNP.GalesiLauriaPCDegreeOptimalityLB

/-- **Graph Ordering Upper-Bound Synthesis (`GT_n` and Constant-Width `MGT(G)`):**
For every `n ≥ 64` and every nontrivial commutative ring `R`, both `gtCNF n` and constant-width
`mgtCNF (explicitMGTGraph n)` (`cnfWidth ≤ 22`, `cnfMaxLen ≤ 22`) are unsatisfiable, admit
`O(n^3)` Regular and `DAG` Resolution refutations (Stålmarck, *Acta Informatica* 33(3):277–280,
1996, `doi:10.1007/s002360050044`), and `mgtCNF (explicitMGTGraph n)` admits an `O(n^3 log n)`
`PCRProof R` refutation while `gtCNF n` already requires `2^{n - 1}` `TreeRes` size. -/
theorem gt_and_mgt_upper_bounds_summary (R : Type) [CommRing R] [Nontrivial R]
    {n : Nat} (hn : 64 ≤ n) :
    let mgt := mgtCNF (explicitMGTGraph n)
    (gtCNF n).Unsatisfiable ∧
    (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
    (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.leaves ∧ 2 ^ (n - 1) ≤ t.tree.size) ∧
    mgt.Unsatisfiable ∧
    cnfWidth mgt ≤ 22 ∧
    cnfMaxLen mgt ≤ 22 ∧
    (∃ π : RegularResProof mgt, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∃ π : DAGResProof mgt, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∃ π : PCRProof R mgt, π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)) := by
  intro mgt
  have hmgt_reg := mgtCNF_regularRes_poly_refutation (explicitMGTGraph n) (by omega)
  have hmgt_dag := mgtCNF_dagRes_poly_refutation (explicitMGTGraph n) (by omega)
  refine ⟨(gtCNF_unsat n (by omega)).1, gtCNF_regularRes_poly_refutation n (by omega),
    fun t => ⟨(gtCNF_treeRes_exp_lower_bound n t).1, (gtCNF_treeRes_exp_lower_bound n t).2.1⟩,
    mgtCNF_unsat _ (by omega), mgtCNF_explicit_width_le_22 n hn,
    mgtCNF_explicit_maxLen_le_22 n hn, ⟨hmgt_reg.1, hmgt_reg.2⟩, ⟨hmgt_dag.1, hmgt_dag.2⟩,
    mgtCNF_pcr_poly_refutation R (explicitMGTGraph n) (by omega)⟩

/-- **Grand Optimality Atlas for Size–Width and Size–Degree Trade-Offs:**
For every `n ≥ 12288` (`N = n^2` variables) and **every `[Field F]`**, constant-width
`mgt := mgtCNF (explicitMGTGraph n)` (`cnfWidth ≤ 22`, `cnfMaxLen ≤ 22`) simultaneously satisfies:
1. Unsatisfiability and `O(n^3)` Regular / `DAG` Resolution refutations alongside `O(n^3 log n)`
   `PCR_F` refutations (Stålmarck, *Acta Informatica* 33(3):277–280, 1996).
2. Bonet–Galesi (*FOCS* 1999 / *Comput. Complex.* 10(4):261–298, 2001) `Ω(√N)` width lower
   bound `n / 256 ≤ π.width` (`n / 256 ≤ treeResWidth t.tree`), proving Ben-Sasson–Wigderson
   (`BSW`) size–width optimality `2 ^ ((n / 256 - 22) ^ 2 / (8 * (n * n))) ≤ π.size` and
   `2 ^ (n / 256 - 22)` `TreeRes` exponential lower bounds.
3. Galesi–Lauria (*ACM Trans. Comput. Logic* 11(4):Art. 24, 2010) field-independent `Ω(√N)`
   `PC_F` and `PCR_F` degree lower bounds `n / 512 < π.deg`, proving Impagliazzo–Pudlák–Sgall
   (`IPS`) size–degree optimality `2 ^ ((n / 512 - 22) ^ 2 / (8 * (n * n))) ≤ π.size`.
4. Unconditional `Ω(√N)` Sherali–Adams rank lower bound `(n + 1) / 4 < π.degree` on `gtCNF n`. -/
theorem width_and_degree_tradeoff_optimality_atlas (F : Type) [Field F]
    {n : Nat} (hn : 12288 ≤ n) :
    let mgt := mgtCNF (explicitMGTGraph n)
    mgt.Unsatisfiable ∧
    cnfWidth mgt ≤ 22 ∧
    cnfMaxLen mgt ≤ 22 ∧
    (∃ π : RegularResProof mgt, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∃ π : DAGResProof mgt, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∃ π : PCRProof F mgt, π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)) ∧
    (∀ π : DAGResProof mgt, n / 256 ≤ π.width) ∧
    (∀ t : TreeResProof mgt, n / 256 ≤ treeResWidth t.tree) ∧
    (∀ π : DAGResProof mgt, 2 ^ ((n / 256 - 22) ^ 2 / (8 * (n * n))) ≤ π.size) ∧
    (∀ t : TreeResProof mgt, 2 ^ (n / 256 - 22) ≤ t.tree.leaves ∧
      2 ^ (n / 256 - 22) ≤ t.tree.size) ∧
    (∀ π : PCProof F (mgt.map (AlgebraicProofCore.clausePoly F)), n / 512 < π.deg) ∧
    (∀ π : PCRProof F mgt, n / 512 < π.deg) ∧
    (∀ π : PCRProof F mgt, 2 ^ ((n / 512 - 22) ^ 2 / (8 * (n * n))) ≤ π.size) ∧
    (∀ π : SAProof (gtCNF n), (n + 1) / 4 < π.degree) := by
  intro mgt
  have hbsw := bsw_size_width_tradeoff_optimal n (by omega)
  have hips := ips_pcr_size_degree_tradeoff_optimal (F := F) hn
  refine ⟨hbsw.1, hbsw.2.1, hbsw.2.2.1, hbsw.2.2.2.1, hbsw.2.2.2.2.1, hips.2.2.2.1,
    hbsw.2.2.2.2.2.1, fun t => mgtCNF_explicit_treeRes_width_lb n (by omega) t,
    hbsw.2.2.2.2.2.2.1, hbsw.2.2.2.2.2.2.2, hips.2.2.2.2.1, hips.2.2.2.2.2.1,
    hips.2.2.2.2.2.2, fun π => gtCNF_sa_rank_lb (by omega) π⟩

/-- **Separation & Proof-Complexity Atlas (`TreeRes < RegularRes/DAGRes` + All-Field Optimality):**
Synthesizes strict non-p-simulation of `RegularRes`/`DAGRes` by `TreeRes` on constant-width
`MGT(explicitMGTGraph n)` alongside the all-field `PC_F`/`PCR_F` `Ω(√N)` degree and `SA` rank
lower-bound optimality family (`n ≥ 12288`). -/
theorem width_degree_tree_regular_separation_atlas :
    (∀ {m : Nat} {cnf : CNF m} (t : TreeResProof cnf),
      ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
    (∀ c k : Nat, ∃ n : Nat, 512 ≤ n ∧
      (mgtCNF (explicitMGTGraph n)).Unsatisfiable ∧
      cnfWidth (mgtCNF (explicitMGTGraph n)) ≤ 22 ∧
      (∃ π : RegularResProof (mgtCNF (explicitMGTGraph n)), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ t : TreeResProof (mgtCNF (explicitMGTGraph n)),
        c * (3 * n ^ 3 + 3 * n + 1) ^ k < t.tree.size)) ∧
    (∀ (F : Type) [Field F] {n : Nat}, 12288 ≤ n →
      let mgt := mgtCNF (explicitMGTGraph n)
      (∃ π : PCRProof F mgt, π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)) ∧
      (∀ π : PCProof F (mgt.map (AlgebraicProofCore.clausePoly F)), n / 512 < π.deg) ∧
      (∀ π : PCRProof F mgt, n / 512 < π.deg) ∧
      (∀ π : PCRProof F mgt, 2 ^ ((n / 512 - 22) ^ 2 / (8 * (n * n))) ≤ π.size)) ∧
    (∀ {n : Nat}, 2 ≤ n → ∀ π : SAProof (gtCNF n), (n + 1) / 4 < π.degree) := by
  refine ⟨treeRes_strictly_p_dominated_on_mgt.1, treeRes_strictly_p_dominated_on_mgt.2,
    fun F _ n hn => ?_, fun {n} hn π => gtCNF_sa_rank_lb hn π⟩
  have hips := ips_pcr_size_degree_tradeoff_optimal (F := F) hn
  exact ⟨hips.2.2.2.1, hips.2.2.2.2.1, hips.2.2.2.2.2.1, hips.2.2.2.2.2.2⟩

/-- **Grand Synthesis (`width_and_degree_tradeoff_optimality_grand_atlas`):**
Unifies:
1. The general Ben-Sasson–Wigderson size–width trade-off (`bsw_general_width_size_tradeoff`) and
   general Impagliazzo–Pudlák–Sgall `PCR` size–degree trade-off
   (`pcr_degree_to_monomial_size_lb`).
2. Bonet–Galesi `Ω(√N)` Resolution width optimality, Stålmarck's (*Acta Informatica*
   33(3):277–280, 1996, `doi:10.1007/s002360050044`) `O(n^3)`/`O(n^3 log n)` upper bounds, and
   Galesi–Lauria `Ω(√N)` all-field `PC_F`/`PCR_F` degree & `SA` rank optimality at `n ≥ 12288`
   (`width_and_degree_tradeoff_optimality_atlas`).
3. Exponential `2^{Ω(n)}` `TreeRes` vs. `O(n^3)` `RegularRes`/`DAGRes` separation on constant-width
   `MGT(explicitMGTGraph n)` (`width_degree_tree_regular_separation_atlas`). -/
theorem width_and_degree_tradeoff_optimality_grand_atlas (F : Type) [Field F]
    {n : Nat} (hn : 12288 ≤ n) :
    (∀ {m : Nat} (cnf : CNF m) (π : DAGResProof cnf),
      2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * m)) ≤ π.size) ∧
    (∀ {m : Nat} {cnf : CNF m} {w : Nat},
      (∀ π' : PCRProof F cnf, w ≤ π'.deg) → ∀ π : PCRProof F cnf,
        2 ^ ((w - (cnfMaxLen cnf + 1)) ^ 2 / (8 * m)) ≤ π.size) ∧
    (let mgt := mgtCNF (explicitMGTGraph n);
      mgt.Unsatisfiable ∧
      cnfWidth mgt ≤ 22 ∧
      cnfMaxLen mgt ≤ 22 ∧
      (∃ π : RegularResProof mgt, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∃ π : DAGResProof mgt, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∃ π : PCRProof F mgt, π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)) ∧
      (∀ π : DAGResProof mgt, n / 256 ≤ π.width) ∧
      (∀ t : TreeResProof mgt, n / 256 ≤ treeResWidth t.tree) ∧
      (∀ π : DAGResProof mgt, 2 ^ ((n / 256 - 22) ^ 2 / (8 * (n * n))) ≤ π.size) ∧
      (∀ t : TreeResProof mgt, 2 ^ (n / 256 - 22) ≤ t.tree.leaves ∧
        2 ^ (n / 256 - 22) ≤ t.tree.size) ∧
      (∀ π : PCProof F (mgt.map (AlgebraicProofCore.clausePoly F)), n / 512 < π.deg) ∧
      (∀ π : PCRProof F mgt, n / 512 < π.deg) ∧
      (∀ π : PCRProof F mgt, 2 ^ ((n / 512 - 22) ^ 2 / (8 * (n * n))) ≤ π.size) ∧
      (∀ π : SAProof (gtCNF n), (n + 1) / 4 < π.degree)) ∧
    (∀ c k : Nat, ∃ m : Nat, 512 ≤ m ∧
      (mgtCNF (explicitMGTGraph m)).Unsatisfiable ∧
      cnfWidth (mgtCNF (explicitMGTGraph m)) ≤ 22 ∧
      (∃ π : RegularResProof (mgtCNF (explicitMGTGraph m)), π.size ≤ 3 * m ^ 3 + 3 * m) ∧
      (∀ t : TreeResProof (mgtCNF (explicitMGTGraph m)),
        c * (3 * m ^ 3 + 3 * m + 1) ^ k < t.tree.size)) := by
  refine ⟨fun cnf π => (bsw_general_width_size_tradeoff cnf).2.1 π,
    fun hmin π => pcr_degree_to_monomial_size_lb hmin π,
    width_and_degree_tradeoff_optimality_atlas F hn,
    width_degree_tree_regular_separation_atlas.2.1⟩

end PNP.WidthAndDegreeOptimalityAtlas
