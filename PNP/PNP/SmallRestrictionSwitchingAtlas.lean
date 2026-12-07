/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SBISmallRestrictionCore
import PNP.SBISmallRestrictionSwitchingLemma
import PNP.SBIKDNFResolutionLowerBounds
import PNP.ResKSwitchingAndSeparations
import PNP.DAGResolutionWidthSize

/-!
# Small-Restriction Switching for `k`-DNF Resolution: Unified Atlas

This capstone bundles the three-module formalization of the switching lemma for small restrictions
of Segerlind, Buss, and Impagliazzo (*A Switching Lemma for Small Restrictions and Lower Bounds for
`k`-DNF Resolution*, *SIAM J. Comput.* 33(5):1171–1200, 2004, `doi:10.1137/S0097539703428555`) with
the library's existing `Res(k)` and DAG-like Resolution results.

1. **Pillar 1 — Small-restriction spaces (`PNP.SBISmallRestrictionCore`):** exact-counting
   regularity `SBIRegular`, the covering-number lemma `sbi_covering_number_lemma`, and the
   independent small-restriction space `bernoulliRes`, proved regular (`bernoulli_sbiRegular`) and
   small (`bernoulli_card_allSet`, `bernoulli_card_free`).
2. **Pillar 2 — The switching lemma (`PNP.SBISmallRestrictionSwitchingLemma`):**
   `sbi_switching_lemma` for every regular space and every `k`-DNF, the explicit height bound
   `sbiHeight_lt`, and the compilation `sbi_resK_to_narrow_dagRes` of `Res(k)` refutations into
   narrow DAG-like Resolution refutations of the restricted formula.
3. **Pillar 3 — Lower bounds (`PNP.SBIKDNFResolutionLowerBounds`):** the `2 ^ (√n - 2)` lower
   bound `sbi_resK_lifted_ord_exp_lb_sqrt` for `Res(k)` on the XOR-lifted ordering principle and
   the `2 ^ (√m - 2)` lower bound `sbi_resK_tseitin_exp_lb_sqrt` on XOR-lifted Tseitin formulas
   over explicit expanders with `m` vertices, both obtained with restrictions that fix each
   variable with probability `1 / (2 * R)`; the separation `sbi_resK_not_p_simulates`; and the
   dense-restriction contrast `dense_restriction_spoils_blocks`.
4. **Pillar 4 — Library context:** the large-restriction `(k + 1)`-block switching lemma
   `resK_switching_lemma`, the decision-tree-to-width reduction `resK_dt_height_to_dagRes_width`,
   the `Res(k)` lower bounds `resK_lifted_pebbling_exp_lb` and `resK_php_exp_lower_bound`, the strict
   hierarchy `resK_strictly_p_dominated_by_succ`, and the superpolynomial DAG-like Resolution lower
   bound `dagRes_not_polyBounded`.

**Scope.** The lower bounds proved here concern XOR-lifted formulas `liftXorCNF H K` (the lifted
ordering principle and lifted Tseitin formulas on explicit expanders), where the lift size `K + 1`
grows quadratically with `k`. Unlifted Tseitin formulas, random `k`-CNFs, and the (graph)
pigeonhole principle are not derived from small restrictions in these modules; pigeonhole lower
bounds for `Res(k)` appear only through the library result `resK_php_exp_lower_bound`, which is
proved differently.
-/

namespace PNP.SmallRestrictionSwitchingAtlas

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.SBISmallRestrictionCore
open PNP.SBISmallRestrictionSwitchingLemma
open PNP.SBIKDNFResolutionLowerBounds

/-! ## Section 1: Four Pillars -/

/-- **Pillar 1 (`sbi_core_pillar`):** independent small restrictions are regular with ratio
`(W ^ k - b ^ k) / W ^ k`; under any regular space a large greedy packing kills a `k`-DNF; a set
of `|S|` variables is entirely fixed in exactly a `(2 * b / W) ^ |S|` fraction of independent small
restrictions. -/
theorem sbi_core_pillar :
    (∀ n W b k : Nat, 2 * b ≤ W → 0 < W →
      SBIRegular (bernoulliRes n W b) k (W ^ k - b ^ k) (W ^ k)) ∧
    (∀ (n k num den : Nat) (ι : Type) [Fintype ι] (R : ι → PartialRes n),
      SBIRegular R k num den → ∀ φ : ResKDNF n, isKDNF k φ = true →
      ∀ m : Nat, m ≤ (greedyDisjoint (consistentPart φ)).length → ∀ s : Nat,
        cnt (fun i => sbiFail φ s (R i)) * den ^ m ≤ num ^ m * Fintype.card ι) ∧
    (∀ n W b : Nat, 2 * b ≤ W → ∀ S : Finset (Fin n),
      cnt (fun f : Fin n → Fin W => ∀ v ∈ S, bernoulliRes n W b f v ≠ none) =
        (2 * b) ^ S.card * W ^ (n - S.card)) :=
  ⟨fun n W b k hb hW => bernoulli_sbiRegular n W b k hb hW,
    fun _ _ _ _ _ _ _ hreg φ hφ m hm s => sbi_covering_number_lemma hreg φ hφ m hm s,
    fun _ _ _ hb S => bernoulli_card_allSet hb S⟩

/-- **Pillar 2 (`sbi_switching_pillar`):** the switching lemma for small restrictions for every
regular space, its explicit height bound, and the compilation of `Res(k)` refutations into narrow
DAG-like Resolution refutations under one good restriction. -/
theorem sbi_switching_pillar :
    (∀ (n k num den c : Nat) (ι : Type) [Fintype ι] (R : ι → PartialRes n),
      SBIRegular R k num den → num ^ c * 2 ≤ den ^ c → ∀ φ : ResKDNF n, isKDNF k φ = true →
      ∀ s : Nat, 2 ^ s * cnt (fun i => sbiFail φ (sbiHeight c k s) (R i)) ≤ Fintype.card ι) ∧
    (∀ c k s : Nat, sbiHeight c k s < (1 + k * c) ^ k * (s + 1)) ∧
    (∀ (n k num den c : Nat) (ι : Type) [Fintype ι] (R : ι → PartialRes n),
      SBIRegular R k num den → num ^ c * 2 ≤ den ^ c → ∀ (cnf : CNF n) (π : ResKProof k cnf)
      (Bad : ι → Prop) (s : Nat),
      π.lineCount * Fintype.card ι + 2 ^ s * cnt Bad < 2 ^ s * Fintype.card ι →
      ∃ i, ¬ Bad i ∧ ∃ δ : DAGResProof (applyResCNF (R i) cnf),
        δ.width ≤ max (cnfWidth (applyResCNF (R i) cnf)) (3 * sbiHeight c k s)) :=
  ⟨fun _ _ _ _ _ _ _ _ hreg hc φ hφ s => sbi_switching_lemma hreg hc φ hφ s,
    sbiHeight_lt,
    fun _ _ _ _ _ _ _ _ hreg hc _ π Bad s hcount => sbi_resK_to_narrow_dagRes hreg hc π Bad s hcount⟩

/-- **Pillar 3 (`sbi_lower_bound_pillar`):** the `2 ^ (√n - 2)` `Res(k)` lower bounds on the
XOR-lifted ordering principle and on XOR-lifted Tseitin formulas over explicit expanders via small
restrictions, the separation of `Res(k)` from `Res(4 * k ^ 2 + 9)`, smallness of the restrictions
used, and the dense-restriction contrast. -/
theorem sbi_lower_bound_pillar :
    (∀ k R : Nat, 18 * (sbiLiftConst k + 4 * k ^ 2 + 10) ≤ R →
      ∀ π : ResKProof k (e3OrdXorCNF (R ^ (2 * (k ^ 2 + 1))) (4 * (k ^ 2 + 1) + 4)),
        2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize) ∧
    (∀ k R : Nat, 13000 * (sbiLiftConst k + k ^ 2 + 6) ≤ R →
      ∀ (charge : Fin (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numV → Bool),
      totalCharge (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge = true →
      ∀ π : ResKProof k (liftXorCNF (tseitinCNF (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge)
        (2 * (k ^ 2 + 1) + 8)),
        2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize) ∧
    (∀ k : Nat, ¬ PSimulates (resKSystem k) (resKSystem (4 * (k ^ 2 + 1) + 5))) ∧
    (∀ N R : Nat, 1 ≤ R → ∀ v : Fin N,
      cnt (fun f : Fin N → Fin (4 * R) => bernoulliRes N (4 * R) 1 f v = none) * (4 * R) =
        (4 * R - 2) * (4 * R) ^ N) ∧
    (∀ M K b : Nat, ∀ u : Fin M,
      cnt (fun f : Fin (M * (K + 1)) → Fin (2 * b + 1) =>
          2 ≤ (freeCoords (bernoulliRes (M * (K + 1)) (2 * b + 1) b f) u).length) *
          (2 * b + 1) ^ 2 ≤ (K + 1) ^ 2 * (2 * b + 1) ^ (M * (K + 1))) :=
  ⟨fun k R hR π => sbi_resK_lifted_ord_exp_lb_sqrt k R hR π,
    fun k R hR charge hodd π => sbi_resK_tseitin_exp_lb_sqrt k R hR charge hodd π,
    sbi_resK_not_p_simulates,
    fun _ _ hR v => sbi_lifted_restriction_is_small hR v,
    fun _ _ _ u => dense_restriction_spoils_blocks u⟩

/-- **Pillar 4 (`sbi_library_context_pillar`):** the library's large-restriction `(k + 1)`-block
switching lemma, the decision-tree-height-to-width reduction, the `Res(k)` lower bound on the
`(k + 1)`-lifted ordering principle, and the strict `Res(k)` hierarchy. -/
theorem sbi_library_context_pillar :
    (∀ (m k r s : Nat), r ≤ k → ∀ F : ResKDNF (m * (k + 1)), isKDNF r F = true →
      2 ^ s * countTrue (notHasDT (resKSwitchConst r k * s) F) (allBlockOutcomes m k) ≤
        (allBlockOutcomes m k).length) ∧
    (∀ (k n : Nat) (cnf : CNF n) (ρ : PartialRes n) (h : Nat) (π : ResKProof k cnf),
      (∀ s ∈ π.steps, ∃ T : ResKDT n,
        T.height ≤ h ∧ ∀ a : Assignment n, T.eval a = (applyResDNF ρ s.dnf).eval a) →
      ∃ δ : DAGResProof (applyResCNF ρ cnf),
        δ.width ≤ max (cnfWidth (applyResCNF ρ cnf)) (3 * h)) ∧
    (∀ k n : Nat, 24 * (resKSwitchConst k k + 1) ≤ n → ∀ π : ResKProof k (e3OrdXorCNF n k),
      2 ^ (n / (24 * (resKSwitchConst k k + 1))) < π.symbolSize) ∧
    (∀ k : Nat, 1 ≤ k →
      PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) :=
  ⟨fun m k r s hrk F hF => resK_switching_lemma m k r s hrk F hF,
    fun _ _ _ ρ h π hDT => resK_dt_height_to_dagRes_width ρ h π hDT,
    fun k n hn π => resK_lifted_pebbling_exp_lb k n hn π,
    fun k hk => resK_strictly_p_dominated_by_succ k hk⟩

/-! ## Section 2: Grand Capstone -/

/-- **Small-restriction switching atlas (`small_restriction_switching_grand_atlas`):** the
conjunction of the four pillars. -/
theorem small_restriction_switching_grand_atlas :
    (∀ n W b k : Nat, 2 * b ≤ W → 0 < W →
      SBIRegular (bernoulliRes n W b) k (W ^ k - b ^ k) (W ^ k)) ∧
    (∀ (n k num den c : Nat) (ι : Type) [Fintype ι] (R : ι → PartialRes n),
      SBIRegular R k num den → num ^ c * 2 ≤ den ^ c → ∀ φ : ResKDNF n, isKDNF k φ = true →
      ∀ s : Nat, 2 ^ s * cnt (fun i => sbiFail φ (sbiHeight c k s) (R i)) ≤ Fintype.card ι) ∧
    (∀ k R : Nat, 18 * (sbiLiftConst k + 4 * k ^ 2 + 10) ≤ R →
      ∀ π : ResKProof k (e3OrdXorCNF (R ^ (2 * (k ^ 2 + 1))) (4 * (k ^ 2 + 1) + 4)),
        2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize) ∧
    (∀ k R : Nat, 13000 * (sbiLiftConst k + k ^ 2 + 6) ≤ R →
      ∀ (charge : Fin (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))).numV → Bool),
      totalCharge (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge = true →
      ∀ π : ResKProof k (liftXorCNF (tseitinCNF (mgtTseitinGraph (R ^ (2 * (k ^ 2 + 1)))) charge)
        (2 * (k ^ 2 + 1) + 8)),
        2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize) ∧
    (∀ k : Nat, ¬ PSimulates (resKSystem k) (resKSystem (4 * (k ^ 2 + 1) + 5))) ∧
    (∀ k : Nat, 1 ≤ k →
      PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
        ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) :=
  ⟨sbi_core_pillar.1, sbi_switching_pillar.1, sbi_lower_bound_pillar.1, sbi_lower_bound_pillar.2.1,
    sbi_lower_bound_pillar.2.2.1, sbi_library_context_pillar.2.2.2⟩

end PNP.SmallRestrictionSwitchingAtlas
