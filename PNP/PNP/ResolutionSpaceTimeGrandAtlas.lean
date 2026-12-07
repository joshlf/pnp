/-
Copyright (c) 2026 PNP Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.ResolutionBlackboardSpaceCore
import PNP.PebblingDAGAndBWCore
import PNP.PebblingSubstitutionTimeSpace
import PNP.BonacinaTotalSpaceLowerBounds
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.DAGResolutionWidthSize

/-!
# Grand Propositional Resolution Space–Time–Width Atlas

Unifies the propositional Resolution space–time–width formalization with the algebraic and
semi-algebraic blackboard proof space atlas:

1. **Blackboard Clause-Space Foundations (`ResolutionBlackboardSpaceCore`):**
   weakening-free `ResConfigProof` equivalence with `ResSpaceProof` and `DAGResProof`,
   universal `n + 2` linear clause-space completeness, and Esteban–Torán logarithmic
   `⌈log₂(S + 1)⌉ + 2` clause-space simulation of `TreeResProof`.
2. **Pebbling Substitution & Clause-Space vs. Width Separation (`PebblingDAGAndBWCore`,
   `PebblingSubstitutionTimeSpace`):**
   black–white pebbling lower bound `h / 2 + 2 ≤ bwPebCost (treePebDAG h hh)`, explicit
   constant-width (`≤ 6`) linear-length refutations of `pebXorCNF G`, strict separation of
   Clause Space from Resolution Width (`clauseSpace_strictly_exceeds_width_with_witness`),
   and unconditional Resolution time–space trade-offs (`pebbling_resolution_time_space_tradeoff`).
3. **Quadratic Total-Space Lower Bounds (`BonacinaTotalSpaceLowerBounds`):**
   sharp `n ^ 2 / 4` (hence `n ^ 2 / 64`) total literal space lower bound for Blackboard
   Resolution refutations of `phpCNF n`, alongside general Atserias–Dalmau and Bonacina
   width-to-space bridges from `AlgebraicVsSemiAlgebraicSpaceAtlas`.
4. **Cross-System Space Dichotomy (`cross_system_php_space_dichotomy`,
   `resolution_space_time_width_grand_atlas`):**
   constant `≤ 4` Cutting Planes line space (in polynomial length) vs. `Ω(n)` `PCR_F`
   monomial space over every field `F` vs. `Ω(n)` Resolution clause space vs. `Ω(n²)`
   Resolution total literal space.

Credit: prior propositional resolution clause-space formalizations include `cslib-frontier`
(`Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,PigeonholeSpace,TseitinSpace}.lean`).
-/

namespace PNP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.GalesiPudlakThapenCPSpace
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.ABSRWGenerator
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.BonacinaTotalSpaceLowerBounds

namespace ResolutionSpaceTimeGrandAtlas

/-- **Tree Pebbling XOR Clause-Space Lower Bound for `ResSpaceProof`:**
every blackboard Resolution refutation (allowing weakening) of `pebXorCNF (treePebDAG h hh)`
requires clause space at least `h / 2`. -/
theorem pebXorCNF_tree_resSpace_clauseSpace_lb (h : Nat) (hh : 1 ≤ h)
    (π : ResSpaceProof (pebXorCNF (treePebDAG h hh))) :
    h / 2 ≤ resClauseSpace π :=
  le_trans (pebXorCNF_tree_clauseSpace_lb h hh (resSpace_to_resConfig π))
    (resSpace_to_resConfig_preserves π).2.1

/-- **Strict Separation of Clause Space from Resolution Width (with Explicit Witnesses):**
for every target clause-space threshold `W`, there exists an unsatisfiable `6`-CNF formula
over `n = 2 * (2 ^ (2 * W + 2) - 1)` variables that simultaneously admits:
1. a linear-length, constant-width (`≤ 6`) weakening-free `ResConfigProof`,
2. a constant-width (`≤ 6`) `DAGResProof`,
yet EVERY blackboard Resolution refutation (both `ResConfigProof` and `ResSpaceProof`)
requires clause space strictly exceeding `W`. -/
theorem clauseSpace_strictly_exceeds_width_with_witness (W : Nat) :
    let h := 2 * W + 2
    let hh : 1 ≤ h := by omega
    let G := treePebDAG h hh
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    CNF.Unsatisfiable (pebXorCNF G) ∧
    (∃ p1 : ResConfigProof (pebXorCNF G),
      p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
    (∃ pDag : DAGResProof (pebXorCNF G),
      pDag.size ≤ 26 * G.numVerts + 6 ∧ pDag.width ≤ 6) ∧
    (∀ π : ResConfigProof (pebXorCNF G), W < π.clauseSpace) ∧
    (∀ π : ResSpaceProof (pebXorCNF G), W < resClauseSpace π) := by
  intro h hh G
  obtain ⟨p1, hp1_len, hp1_w⟩ := pebXorCNF_linear_length_const_width G
  have hdag := resConfig_to_dagRes_spec p1
  refine ⟨cnfWidth_pebXorCNF_le_6 G, pebXorCNF_unsat G,
    ⟨p1, hp1_len, hp1_w⟩,
    ⟨resConfig_to_dagRes p1, by omega, le_trans hdag.2 hp1_w⟩,
    fun π => by have := pebXorCNF_tree_clauseSpace_lb h hh π; omega,
    fun π => by have := pebXorCNF_tree_resSpace_clauseSpace_lb h hh π; omega⟩

/-- **Unconditional Resolution Time–Space Trade-Off on Both `ResConfigProof` and `ResSpaceProof`:**
for every `k ≥ 2`, `L ≥ 1`, `m ≥ 1`, `pebXorCNF (csTradeoffDAG k L m)` admits both a
linear-length width-`≤ 6` refutation and a constant `≤ 34` clause-space width-`≤ 6`
refutation, yet any `ResConfigProof` or `ResSpaceProof` with `q * (2 * space) < m` must
have length strictly exceeding `q * ((k - 2 * space) * L - 1)`. -/
theorem pebbling_resSpace_time_space_tradeoff (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L)
    (hm : 1 ≤ m) :
    let G := csTradeoffDAG k L m hk hL hm
    cnfWidth (pebXorCNF G) ≤ 6 ∧
    CNF.Unsatisfiable (pebXorCNF G) ∧
    (∃ p1 : ResConfigProof (pebXorCNF G), p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
    (∃ p2 : ResConfigProof (pebXorCNF G), p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
    (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat),
      q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length) ∧
    (∀ (π : ResSpaceProof (pebXorCNF G)) (q : Nat),
      q * (2 * resClauseSpace π) < m →
        q * ((k - 2 * resClauseSpace π) * L - 1) < π.steps.length) := by
  intro G
  obtain ⟨hw, hunsat, hlin, hsp, htr⟩ := pebbling_resolution_time_space_tradeoff k L m hk hL hm
  refine ⟨hw, hunsat, hlin, hsp, htr, ?_⟩
  intro π q hq
  let π' := resSpace_to_resConfig π
  have hp := resSpace_to_resConfig_preserves π
  have hpcl : π'.clauseSpace ≤ resClauseSpace π := hp.2.1
  have hplen : π'.length ≤ π.steps.length := hp.1
  have hq' : q * (2 * π'.clauseSpace) < m := by
    have hmul : q * (2 * π'.clauseSpace) ≤ q * (2 * resClauseSpace π) :=
      Nat.mul_le_mul_left q (Nat.mul_le_mul_left 2 hpcl)
    omega
  have hlb := htr π' q hq'
  have hsub_le : k - 2 * resClauseSpace π ≤ k - 2 * π'.clauseSpace := by omega
  have hmul_le : (k - 2 * resClauseSpace π) * L ≤ (k - 2 * π'.clauseSpace) * L :=
    Nat.mul_le_mul_right L hsub_le
  have hq_le : q * ((k - 2 * resClauseSpace π) * L - 1) ≤
      q * ((k - 2 * π'.clauseSpace) * L - 1) :=
    Nat.mul_le_mul_left q (Nat.sub_le_sub_right hmul_le 1)
  exact lt_of_le_of_lt hq_le (lt_of_lt_of_le hlb hplen)

/-- **Complete Cross-System Space Dichotomy on `phpCNF n`:**
for every `n : Nat`, the propositional pigeonhole principle `phpCNF n` simultaneously exhibits:
1. a polynomial-length (`≤ 12 * (n + 1) ^ 3 + 20`), linear-coefficient (`≤ n + 1`),
   constant `≤ 4` line-space Cutting Planes refutation,
2. linear `> n / 4` `PCR_F` monomial-space lower bound over every field `F`,
3. linear `> n / 4 - 6` Resolution clause-space lower bound (via `PCR_F` simulation), and
4. quadratic `≥ n ^ 2 / 4` (hence `≥ n ^ 2 / 64`) Resolution total literal space lower
   bound on both `ResSpaceProof` and `ResConfigProof`. -/
theorem cross_system_php_space_dichotomy (n : Nat) :
    (∃ π_cp : CPSpaceProof (phpCNF n),
      π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧
      cpLineSpace π_cp ≤ 4 ∧
      cpTraceMaxCoeff [] π_cp.steps ≤ n + 1) ∧
    (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
      n / 4 < pcrMonomialSpace π_pcr) ∧
    (∀ π_res : ResSpaceProof (phpCNF n),
      n / 4 < resClauseSpace π_res + 6 ∧ n ^ 2 / 4 ≤ resTotalSpace π_res) ∧
    (∀ π_cfg : ResConfigProof (phpCNF n),
      n / 4 < π_cfg.clauseSpace + 6 ∧ n ^ 2 / 4 ≤ π_cfg.totalSpace) := by
  have hcp := cp_const_line_space_vs_res_quadratic_total_space n
  have hatlas := blackboard_proof_space_grand_atlas
  have hpcr : ∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
      n / 4 < pcrMonomialSpace π_pcr := (hatlas.2.2.2.2.2.2.2.2.1 n).2
  have hres_cl : ∀ π_res : ResSpaceProof (phpCNF n), n / 4 < resClauseSpace π_res + 6 := by
    intro π_res
    obtain ⟨π_pcr, hle⟩ := hatlas.2.1 (ZMod 2) π_res
    have hgt := hpcr (ZMod 2) π_pcr
    omega
  refine ⟨hcp.1, hpcr, fun π_res => ⟨hres_cl π_res, hcp.2.1 π_res⟩, fun π_cfg => ?_⟩
  have hpres := resConfig_toResSpace_preserves π_cfg
  refine ⟨?_, hcp.2.2 π_cfg⟩
  have := hres_cl π_cfg.toResSpace
  rw [hpres.2.1] at this
  exact this

/-- **Grand Propositional Resolution Space–Time–Width Atlas (`resolution_space_time_width_grand_atlas`):**
unites all five core pillars of the propositional space–time–width theory:
1. Universal linear `n + 2` clause-space upper bound (`ResConfigProof`) and Esteban–Torán
   logarithmic `⌈log₂(S + 1)⌉ + 2` clause-space simulation of `TreeResProof`;
2. Black–white pebbling lower bound `h / 2 + 2 ≤ bwPebCost (treePebDAG h hh)` and strict
   separation of Clause Space from Resolution Width (`w ≤ 6`, linear length, yet
   `clauseSpace > W` for arbitrarily large `W`);
3. Unconditional Resolution time–space trade-offs on `pebXorCNF (csTradeoffDAG k L m)`
   (simultaneous linear-length width-`≤ 6` and constant-space width-`≤ 6` upper bounds
   against a super-linear / multiplicative length–space lower bound);
4. Bonacina–Galesi–Thapen quadratic `n ^ 2 / 4` (hence `n ^ 2 / 64`) total literal space
   lower bound on `phpCNF n`, alongside the general width-squared total-space and
   Atserias–Dalmau width-to-clause-space bounds;
5. Complete cross-system space dichotomy (`O(1)` Cutting Planes line space vs. `Ω(n)`
   `PCR_F` monomial space vs. `Ω(n)` Resolution clause space vs. `Ω(n²)` Resolution
   total literal space on `phpCNF n`, plus `3`-CNF expander Tseitin). -/
theorem resolution_space_time_width_grand_atlas :
    -- Pillar 1: Universal linear clause space & Esteban–Torán TreeRes simulation
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π : ResConfigProof cnf, π.clauseSpace ≤ n + 2) ∧
    (∀ {n : Nat} {cnf : CNF n} (p : TreeResProof cnf),
      ∃ π : ResConfigProof cnf,
        π.clauseSpace ≤ Nat.clog 2 (p.tree.size + 1) + 2 ∧ π.length ≤ 2 * p.tree.size) ∧
    -- Pillar 2: BW pebbling lower bound & strict Clause Space vs. Width separation
    (∀ (h : Nat) (hh : 1 ≤ h), 2 ≤ h → h / 2 + 2 ≤ bwPebCost (treePebDAG h hh)) ∧
    (∀ W : Nat,
      let h := 2 * W + 2
      let hh : 1 ≤ h := by omega
      let G := treePebDAG h hh
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      CNF.Unsatisfiable (pebXorCNF G) ∧
      (∃ p1 : ResConfigProof (pebXorCNF G),
        p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∀ π : ResConfigProof (pebXorCNF G), W < π.clauseSpace) ∧
      (∀ π : ResSpaceProof (pebXorCNF G), W < resClauseSpace π)) ∧
    -- Pillar 3: Unconditional Resolution Time–Space Trade-Off
    (∀ (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m),
      let G := csTradeoffDAG k L m hk hL hm
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p1 : ResConfigProof (pebXorCNF G),
        p1.length ≤ 26 * G.numVerts + 5 ∧ p1.maxWidth ≤ 6) ∧
      (∃ p2 : ResConfigProof (pebXorCNF G),
        p2.clauseSpace ≤ 34 ∧ p2.maxWidth ≤ 6) ∧
      (∀ (π : ResConfigProof (pebXorCNF G)) (q : Nat),
        q * (2 * π.clauseSpace) < m → q * ((k - 2 * π.clauseSpace) * L - 1) < π.length)) ∧
    -- Pillar 4: Quadratic Total Space on PHP_n & general width-squared / Atserias–Dalmau bridge
    (∀ (n : Nat) (π : ResConfigProof (phpCNF n)),
      n ^ 2 / 4 ≤ π.totalSpace ∧ (8 ≤ n → n ^ 2 / 64 ≤ π.totalSpace)) ∧
    (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
      cnfWidth cnf ≤ k → k ≤ w → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
      ∀ π_res : ResSpaceProof cnf,
        (w - k) ^ 2 / 8 ≤ resTotalSpace π_res ∧ w - k ≤ resClauseSpace π_res) ∧
    -- Pillar 5: Complete Cross-System Space Dichotomy on PHP_n & 3-CNF expander Tseitin
    (∀ n : Nat,
      (∃ π_cp : CPSpaceProof (phpCNF n),
        π_cp.steps.length ≤ 12 * (n + 1) ^ 3 + 20 ∧ cpLineSpace π_cp ≤ 4) ∧
      (∀ (F : Type) [Field F] (π_pcr : PCRSpaceProof F (phpCNF n)),
        n / 4 < pcrMonomialSpace π_pcr) ∧
      (∀ π_res : ResSpaceProof (phpCNF n),
        n / 4 < resClauseSpace π_res + 6 ∧ n ^ 2 / 4 ≤ resTotalSpace π_res)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := explicitExpanderMat m
      let hwt := explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        (∃ π_cp : CPSpaceProof (expanderTseitin3CNF A hwt b), cpLineSpace π_cp ≤ 5) ∧
        (∃ π_f2 : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_f2.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_f2 ≤ 3) ∧
        (∀ π_res : ResSpaceProof (expanderTseitin3CNF A hwt b),
          m / 4832 - 3 ≤ resClauseSpace π_res ∧
          (m / 4832 - 3) ^ 2 / 8 ≤ resTotalSpace π_res)) := by
  have hatlas := blackboard_proof_space_grand_atlas
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n cnf hunsat
    let r := every_unsat_cnf_refutable_in_linear_clause_space hunsat
    exact ⟨r.1, r.2⟩
  · intro n cnf p
    let r := treeRes_pebbling_space p
    exact ⟨r.1, r.2.2.1, r.2.2.2⟩
  · intro h hh hh2
    exact bwPeb_tree_lower_bound h hh hh2
  · intro W
    have hsep := clauseSpace_strictly_exceeds_width_with_witness W
    exact ⟨hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2⟩
  · intro k L m hk hL hm
    have htr := pebbling_resolution_time_space_tradeoff k L m hk hL hm
    exact ⟨htr.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2⟩
  · intro n π
    exact ⟨php_totalSpace_sharp_lb n π, fun hn => php_totalSpace_quadratic_lb n hn π⟩
  · exact hatlas.2.2.2.2.2.2.2.1
  · intro n
    have hd := cross_system_php_space_dichotomy n
    obtain ⟨π_cp, hlen, hsp, _⟩ := hd.1
    exact ⟨⟨π_cp, hlen, hsp⟩, hd.2.1, hd.2.2.1⟩
  · intro m hm
    obtain ⟨b, hw, hcp, hf2, _, hres⟩ := hatlas.2.2.2.2.2.2.2.2.2 m hm
    exact ⟨b, hw, hcp, hf2, hres⟩

end ResolutionSpaceTimeGrandAtlas
end PNP
