/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GalesiThapenGameUpperBoundsAndSearch
import PNP.BonetGalesiWidthOptimalityLB
import PNP.ResolutionWidthGameAndSAAtlas

/-!
# Galesi–Thapen Delayer-Criterion Width & Size Lower Bounds and Pebble Separations

This module formalizes Galesi & Thapen's (2005, *SAT 2005*, LNCS 3569, pp. 76–90) general
Extension/Locality Delayer Criterion for lower-bounding `k`-pebble games and Resolution width/size,
and instantiates it across concrete propositional formula families:

1. **General Extension / Locality Delayer Criterion (`Section 1`):**
   - Defines `GTExtensionFamily F m`: a restriction-closed family `ℋ` of partial assignments over
     `Fin n` containing `emptyAssign n`, falsifying no clause of `F`, and satisfying the
     `m`-extension property (`∀ ρ ∈ ℋ, assignCard ρ < m → ∀ v, ∃ b, assignSet ρ v b ∈ ℋ`).
   - Proves exact equivalence with `KConsistencyFamily F m`, constructive choice-free extraction
     of `GTDelayerStrategy F k` from `GTExtensionFamily F (k + 1)` (`GTExtensionFamily.toGTDelayerStrategy`),
     and the master Delayer lower-bound theorems (`gt_delayer_width_lb`, `gt_extension_family_lb`,
     `gt_delayer_exp_size_of_super_sqrt`) forcing `k + 1 ≤ narrowWidth π`, `k + 1 ≤ π.width`,
     `2 ^ ((k + 1 - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size` on every `DAGResProof F`,
     `2 ^ (k + 1 - cnfWidth F) ≤ t.tree.size` on every `TreeResProof F`, and
     `gtSolvePebbleGame F k = none`.
   - Connects Sherali–Adams level-`(k + 1)` pseudo-expectations directly to `GTExtensionFamily`
     (`gtExtensionFamily_of_sheraliAdams`).
2. **Concrete Delayer Lower Bounds on `PHP_n`, Expander `Tseitin`, & `𝔽₂` Boundary Expanders (`Section 2`):**
   - `phpGTExtensionFamily` / `php_gt_delayer_lb`: direct `n`-pebble extension family on `phpCNF n`,
     forcing `GTDelayerStrategy (phpCNF n) (n - 1)`, `n ≤ narrowWidth π`, `n ≤ π.width`,
     `gtSolvePebbleGame (phpCNF n) (n - 1) = none`, and `2 ^ n ≤ t.tree.size` on `TreeRes`.
   - `expanderTseitin_gt_delayer_lb` and `gridTseitin_gt_delayer_lb`: `Ω(N^{3/4})`-pebble Delayer
     on explicit 4D-grid Tseitin (`gridTseitinCNF m`) and general bounded-degree expander Tseitin,
     forcing `BSW` `2 ^ Ω(√N)` `DAGRes` size while `Res(⊕)` refutes them in linear size.
   - `absrwExpander_gt_delayer_lb`: linear `Ω(n)`-pebble Delayer on explicit `8`-local boundary-expander
     `𝔽₂` linear systems (`f2LinearSystemCNF (explicitExpanderMat n) b`), forcing `2 ^ Ω(n)`
     `DAGRes` size directly through `gt_extension_family_lb`.
3. **Graph-`LOP` (`MGT(G)`) `Ω(n)`-Pebble Delayer & Pebble / Proof-System Separations (`Section 3`):**
   - `mgt_gt_extension_family` / `mgt_gt_delayer_lb`: instantiates `GTExtensionFamily` at linear
     order `n / 256` on constant-width sparse Graph-`LOP` `mgtCNF (explicitMGTGraph n)`
     (`IsKLocalCNF ... 22`), forcing `(n / 256 - 1)`-pebble Delayer victory, `Ω(n) = Ω(√N)` narrow
     and standard width, and `2 ^ (n / 256 - 22)` `TreeRes` size while admitting `O(n^3)` `DAGRes`.
   - `lop_vs_php_tseitin_mgt_pebble_separation`: cleanly separates `O(1)`-pebble `extLopCNF n`
     (`4` pebbles) and `pebCNF` (`2` pebbles) from `Ω(n)`-pebble `PHP_n`, sparse Graph-`LOP`
     `MGT(G)`, 4D-grid `Tseitin`, and `ABSRW` boundary-expander linear systems.
   - `lop_treeRes_vs_const_pebble_dagRes_separation`: unites `extLopCNF n` (`4`-pebble / width-`4`
     `O(n^3)` `DAGRes`), `gtCNF n` (`O(n^3)` `DAGRes` vs `2 ^ (n - 1)` `TreeRes`), and
     `mgtCNF (explicitMGTGraph n)` (`O(n^3)` `DAGRes` vs `Ω(n)`-pebble Delayer and
     `2 ^ (n / 256 - 22)` `TreeRes`).

## References

- Nicola Galesi and Neil Thapen (2005), *Resolution and Pebbling Games*, SAT 2005, LNCS 3569,
  pp. 76–90, `doi:10.1007/11499107_6`.
- Maria Luisa Bonet and Nicola Galesi (2001), *Optimality of size-width tradeoffs for resolution*,
  Comput. Complex. 10(4), 261–276.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GalesiThapenDelayerLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.GraphOrderingPrincipleCore
open PNP.BonetGalesiWidthOptimalityLB
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.SheraliAdamsCore
open PNP.AC02FregeWRPBarrier
open PNP.ABSRWGenerator
open PNP.MonotoneCircuitFromResolutionLB
open PNP.ResolutionWidthGameAndSAAtlas
open PNP.GalesiThapenPebbleGameCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP (PebDAG treePebDAG pyrPebDAG)

/-! ## Section 1: Galesi–Thapen Extension / Locality Criterion & General Delayer Lower Bounds -/

/-- **Galesi–Thapen `m`-Extension / Locality Family (`GTExtensionFamily F m`):**
A family `mem` of partial assignments on `F : CNF n` that:
1. Contains the empty partial assignment (`empty_mem`),
2. Contains no partial assignment falsifying any clause of `F` (`no_falsified`),
3. Is closed under restriction / pebble forgetting (`downward_closed`), and
4. Satisfies the `m`-extension property (`extend`: every `ρ ∈ mem` with `assignCard ρ < m`
   extends to `assignSet ρ v b ∈ mem` for every queried variable `v : Fin n`). -/
structure GTExtensionFamily {n : Nat} (F : CNF n) (m : Nat) where
  -- Membership predicate defining the partial-assignment family `ℋ`.
  mem : PartialAssign n → Prop
  -- The empty partial assignment belongs to `ℋ`.
  empty_mem : mem (emptyAssign n)
  -- No member of `ℋ` falsifies an axiom clause of `F`.
  no_falsified : ∀ {ρ : PartialAssign n}, mem ρ → LocallyConsistent F ρ
  -- Closure under restriction (`ρ' ⊆ ρ`).
  downward_closed : ∀ {ρ' ρ : PartialAssign n}, mem ρ → SubAssign ρ' ρ → mem ρ'
  -- `m`-extension property: whenever `|ρ| < m`, any variable `v` has a consistent Boolean reply.
  extend : ∀ {ρ : PartialAssign n} (v : Fin n),
    mem ρ → assignCard ρ < m → ∃ b : Bool, mem (assignSet ρ v b)

/-- Anti-monotonicity of `GTExtensionFamily` in the extension order `m`. -/
def GTExtensionFamily.mono {n m₁ m₂ : Nat} {F : CNF n} (hle : m₁ ≤ m₂)
    (H : GTExtensionFamily F m₂) : GTExtensionFamily F m₁ where
  mem := H.mem
  empty_mem := H.empty_mem
  no_falsified := H.no_falsified
  downward_closed := H.downward_closed
  extend v hρ hlt := H.extend v hρ (Nat.lt_of_lt_of_le hlt hle)

/-- Canonical conversion from `GTExtensionFamily F m` to `KConsistencyFamily F m` (truncating to
domain cardinality `≤ m`). -/
def GTExtensionFamily.toKConsistencyFamily {n m : Nat} {F : CNF n}
    (H : GTExtensionFamily F m) : KConsistencyFamily F m where
  mem ρ := assignCard ρ ≤ m ∧ H.mem ρ
  witness := emptyAssign n
  witness_mem := ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le m, H.empty_mem⟩
  card_le h := h.1
  locally_consistent h := H.no_falsified h.2
  downward_closed h hsub :=
    ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) h.1, H.downward_closed h.2 hsub⟩
  forth v h hcard := by
    obtain ⟨b, hb⟩ := H.extend v h.2 hcard
    exact ⟨b, Nat.le_trans (assignCard_assignSet_le _ v b) hcard, hb⟩

/-- Canonical converse conversion from `KConsistencyFamily F m` to `GTExtensionFamily F m`. -/
def kConsistencyFamilyToGTExtension {n m : Nat} {F : CNF n}
    (H : KConsistencyFamily F m) : GTExtensionFamily F m where
  mem := H.mem
  empty_mem := H.emptyAssign_mem
  no_falsified := H.locally_consistent
  downward_closed := H.downward_closed
  extend v hρ hlt := H.forth v hρ hlt

/-- **Constructive Choice-Free Delayer Extraction (`GTExtensionFamily.toGTDelayerStrategy`):**
Given any `H : GTExtensionFamily F (k + 1)`, canonically constructs a computable
`GTDelayerStrategy F k` (via `maximalDuplicatorStrategy`, strictly choice-free). -/
def GTExtensionFamily.toGTDelayerStrategy {n k : Nat} {F : CNF n}
    (H : GTExtensionFamily F (k + 1)) : GTDelayerStrategy F k :=
  let K := H.toKConsistencyFamily
  have hsurv : SpoilerWinsInRounds F (k + 1) (allPartAssignsLe n (k + 1)).length = false :=
    kConsistencyFamily_blocks_spoilerWinPos K (allPartAssignsLe n (k + 1)).length K.emptyAssign_mem
  duplicatorStrategyToGTDelayer (maximalDuplicatorStrategy F hsurv)

/-- Exact equivalence between `Nonempty (GTExtensionFamily F (k + 1))`,
`Nonempty (GTDelayerStrategy F k)`, and `¬ GTPebbleGame F k`. -/
theorem gtExtensionFamily_iff_gtDelayer {n : Nat} (F : CNF n) (k : Nat) :
    (Nonempty (GTExtensionFamily F (k + 1)) ↔ Nonempty (GTDelayerStrategy F k)) ∧
    (Nonempty (GTExtensionFamily F (k + 1)) ↔ ¬ GTPebbleGame F k) ∧
    (Nonempty (GTExtensionFamily F (k + 1)) ↔ ¬ HasNarrowRes F k) := by
  have h1 : Nonempty (GTExtensionFamily F (k + 1)) ↔ Nonempty (GTDelayerStrategy F k) :=
    ⟨fun ⟨H⟩ => ⟨H.toGTDelayerStrategy⟩,
     fun ⟨D⟩ => ⟨kConsistencyFamilyToGTExtension D.toKConsistencyFamily⟩⟩
  have hdet := (gt_pebble_game_determinacy F k).2.2.2
  have hnarrow := (gt_pebble_game_iff_narrow_res F k).1
  exact ⟨h1, h1.trans hdet, h1.trans (hdet.trans (not_congr hnarrow))⟩

/-- **Galesi–Thapen Master Delayer Width & Size Lower Bound (`gt_delayer_width_lb`):**
If `H : GTExtensionFamily F (k + 1)` exists (restriction-closed, containing `∅`, locally consistent,
and extending every `ρ ∈ ℋ` with `assignCard ρ ≤ k`), then:
1. Delayer has an explicit winning strategy `GTDelayerStrategy F k`,
2. Prover loses `GTPebbleGame F k`, `¬ HasNarrowRes F k`, and `gtSolvePebbleGame F k = none`,
3. Every `DAGResProof F` has narrow width and standard width at least `k + 1`,
4. Every `DAGResProof F` has size `≥ 2 ^ ((k + 1 - cnfWidth F) ^ 2 / (8 * n))` (`BSW`),
5. Every `TreeResProof F` has width `≥ k + 1`, leaves `≥ 2 ^ (k + 1 - cnfWidth F)`, and size
   `≥ 2 ^ (k + 1 - cnfWidth F)`. -/
theorem gt_delayer_width_lb {n k : Nat} {F : CNF n}
    (H : GTExtensionFamily F (k + 1)) :
    Nonempty (GTDelayerStrategy F k) ∧
    ¬ GTPebbleGame F k ∧
    ¬ HasNarrowRes F k ∧
    gtSolvePebbleGame F k = none ∧
    (∀ π : DAGResProof F, k + 1 ≤ narrowWidth π ∧ k + 1 ≤ π.width) ∧
    (∀ π : DAGResProof F, 2 ^ ((k + 1 - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ t : TreeResProof F,
      k + 1 ≤ treeResWidth t.tree ∧
      2 ^ (k + 1 - cnfWidth F) ≤ t.tree.leaves ∧
      2 ^ (k + 1 - cnfWidth F) ≤ t.tree.size) := by
  let D := H.toGTDelayerStrategy
  have hnoP : ¬ GTPebbleGame F k := gtDelayerStrategy_blocks_gtPebbleGame D
  have hnoN : ¬ HasNarrowRes F k := fun h => hnoP ((gt_pebble_game_iff_narrow_res F k).1.mpr h)
  have hnone : gtSolvePebbleGame F k = none := by
    cases h : gtSolvePebbleGame F k with
    | none => rfl
    | some π => exact False.elim (hnoP (gtSolvePebbleGame_sound h).2.2.2.1)
  have hdagW : ∀ π : DAGResProof F, k + 1 ≤ narrowWidth π ∧ k + 1 ≤ π.width :=
    gtDelayer_blocks_narrow_res D
  have hdagS : ∀ π : DAGResProof F, 2 ^ ((k + 1 - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size :=
    gtDelayer_bsw_size_lb D
  have htreeW : ∀ t : TreeResProof F, k + 1 ≤ treeResWidth t.tree := by
    intro t
    obtain ⟨π, _, hw⟩ := treeRes_embeds_in_dagRes t
    rw [← hw]
    exact (hdagW π).2
  refine ⟨⟨D⟩, hnoP, hnoN, hnone, hdagW, hdagS, fun t => ?_⟩
  obtain ⟨hl, hs, _⟩ := bsw_tree_width_to_size htreeW t
  exact ⟨htreeW t, hl, hs⟩

/-- **`m`-Indexed Galesi–Thapen Delayer Lower Bound (`gt_extension_family_lb`):**
For any `m ≥ 1` and `H : GTExtensionFamily F m` (extension whenever `assignCard ρ < m`),
Delayer wins `GTPebbleGame F (m - 1)` and forces `m ≤ narrowWidth π`, `m ≤ π.width`,
`2 ^ ((m - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size` on every `DAGResProof F`, and
`2 ^ (m - cnfWidth F) ≤ t.tree.size` on every `TreeResProof F`. -/
theorem gt_extension_family_lb {n m : Nat} {F : CNF n} (hm : 1 ≤ m)
    (H : GTExtensionFamily F m) :
    Nonempty (GTDelayerStrategy F (m - 1)) ∧
    ¬ GTPebbleGame F (m - 1) ∧
    ¬ HasNarrowRes F (m - 1) ∧
    gtSolvePebbleGame F (m - 1) = none ∧
    (∀ π : DAGResProof F, m ≤ narrowWidth π ∧ m ≤ π.width) ∧
    (∀ π : DAGResProof F, 2 ^ ((m - cnfWidth F) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ t : TreeResProof F,
      m ≤ treeResWidth t.tree ∧
      2 ^ (m - cnfWidth F) ≤ t.tree.leaves ∧
      2 ^ (m - cnfWidth F) ≤ t.tree.size) := by
  have heq : (m - 1) + 1 = m := by omega
  have H' : GTExtensionFamily F ((m - 1) + 1) := heq ▸ H
  simpa only [heq] using gt_delayer_width_lb H'

/-- **Super-`√n` `BSW` Exponential Size Threshold (`gt_delayer_exp_size_of_super_sqrt`):**
Whenever `H : GTExtensionFamily F m` (`1 ≤ m`) satisfies `t * (8 * n) ≤ (m - cnfWidth F) ^ 2`
(for `n ≥ 1`), every `DAGResProof F` has size at least `2 ^ t`. -/
theorem gt_delayer_exp_size_of_super_sqrt {n m t : Nat} {F : CNF n}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (H : GTExtensionFamily F m)
    (hthresh : t * (8 * n) ≤ (m - cnfWidth F) ^ 2) (π : DAGResProof F) :
    2 ^ t ≤ π.size := by
  have hbsw := (gt_extension_family_lb hm H).2.2.2.2.2.1 π
  have hdiv : t ≤ (m - cnfWidth F) ^ 2 / (8 * n) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 8 * n)).mpr hthresh
  exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hdiv) hbsw

/-- **Sherali–Adams to Galesi–Thapen Extension Family Bridge (`CNF.ClauseNodup`):**
Any level-`(k + 1)` Sherali–Adams pseudo-expectation on a duplicate-free CNF induces a
`GTExtensionFamily F (k + 1)`. -/
def gtExtensionFamily_of_sheraliAdams_nodup {n k : Nat} {F : CNF n}
    (hnd : CNF.ClauseNodup F) (E : SAPseudoExpectation (k + 1) F) :
    GTExtensionFamily F (k + 1) :=
  kConsistencyFamilyToGTExtension (sa_level_k_plus_1_implies_kConsistencyFamily hnd E)

/-- **Sherali–Adams to Galesi–Thapen Extension Family Bridge (`IsKLocalCNF`):**
Any level-`(k + 1)` Sherali–Adams pseudo-expectation on a `k`-local CNF induces a
`GTExtensionFamily F (k + 1)`. -/
def gtExtensionFamily_of_sheraliAdams_kLocal {n k : Nat} {F : CNF n}
    (hloc : IsKLocalCNF F k) (E : SAPseudoExpectation (k + 1) F) :
    GTExtensionFamily F (k + 1) :=
  kConsistencyFamilyToGTExtension (sa_level_k_plus_1_implies_kConsistencyFamily_of_cnfWidth_le hloc E)

/-- **Combined Sherali–Adams to Galesi–Thapen Delayer Bridge (`gtExtensionFamily_of_sheraliAdams`):**
Under either `CNF.ClauseNodup F` or `IsKLocalCNF F k`, any level-`(k + 1)` Sherali–Adams
pseudo-expectation yields `Nonempty (GTExtensionFamily F (k + 1))` and `Nonempty (GTDelayerStrategy F k)`. -/
theorem gtExtensionFamily_of_sheraliAdams {n k : Nat} {F : CNF n}
    (hF : CNF.ClauseNodup F ∨ IsKLocalCNF F k) (E : SAPseudoExpectation (k + 1) F) :
    Nonempty (GTExtensionFamily F (k + 1)) ∧ Nonempty (GTDelayerStrategy F k) := by
  have hH : Nonempty (GTExtensionFamily F (k + 1)) :=
    hF.elim
      (fun hnd => ⟨gtExtensionFamily_of_sheraliAdams_nodup hnd E⟩)
      (fun hloc => ⟨gtExtensionFamily_of_sheraliAdams_kLocal hloc E⟩)
  exact ⟨hH, (gtExtensionFamily_iff_gtDelayer F k).1.mp hH⟩

/-! ## Section 2: Concrete Delayer Lower Bounds on `PHP_n`, Expander `Tseitin`, & `𝔽₂` Expanders -/

/-- Direct combinatorial `n`-extension family on `phpCNF n` (`n ≥ 1`), derived from
`ResolutionWidthGameAndSAAtlas.phpDirectKConsistency`. -/
def phpGTExtensionFamily {n : Nat} (hn : 1 ≤ n) : GTExtensionFamily (phpCNF n) n :=
  kConsistencyFamilyToGTExtension (phpDirectKConsistency hn)

/-- **`PHP_n` `n`-Pebble Delayer Width & `TreeRes` Lower Bound (`php_gt_delayer_lb`):**
For every `n ≥ 1`, `phpGTExtensionFamily hn` gives an explicit `(n - 1)`-pebble Delayer strategy
on `phpCNF n`, proving `¬ GTPebbleGame (phpCNF n) (n - 1)`,
`gtSolvePebbleGame (phpCNF n) (n - 1) = none`, `n ≤ narrowWidth π ∧ n ≤ π.width` for every
`DAGResProof (phpCNF n)`, and `2 ^ n ≤ t.tree.leaves ∧ 2 ^ n ≤ t.tree.size` for every
`TreeResProof (phpCNF n)`. -/
theorem php_gt_delayer_lb (n : Nat) (hn : 1 ≤ n) :
    Nonempty (GTExtensionFamily (phpCNF n) n) ∧
    Nonempty (GTDelayerStrategy (phpCNF n) (n - 1)) ∧
    ¬ GTPebbleGame (phpCNF n) (n - 1) ∧
    ¬ HasNarrowRes (phpCNF n) (n - 1) ∧
    gtSolvePebbleGame (phpCNF n) (n - 1) = none ∧
    (∀ π : DAGResProof (phpCNF n), n ≤ narrowWidth π ∧ n ≤ π.width) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.leaves ∧ 2 ^ n ≤ t.tree.size) := by
  let H := phpGTExtensionFamily hn
  obtain ⟨hD, hnoP, hnoN, hnone, hdagW, _, _⟩ := gt_extension_family_lb hn H
  refine ⟨⟨H⟩, hD, hnoP, hnoN, hnone, hdagW, fun t => ?_⟩
  obtain ⟨hl, _, hs⟩ := php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil
  exact ⟨hl, hs⟩

/-- **General Bounded-Degree Expander `Tseitin` Delayer Lower Bound (`expanderTseitin_gt_delayer_lb`):**
For any connected odd-charged graph `G` (`3 ≤ G.numV`, max degree `≤ D`, boundary edge expansion
`≥ E_exp` with `D + 1 ≤ E_exp`), `tseitinCNF G charge` admits a `GTExtensionFamily` of order `E_exp`
and an `(E_exp - 1)`-pebble Delayer strategy forcing narrow/standard width `≥ E_exp` and `BSW`
`DAGRes` size `≥ 2 ^ ((E_exp - D) ^ 2 / (8 * G.numE))`, while `Res(⊕)` refutes it in
`≤ 2 * G.numV + 1` steps. -/
theorem expanderTseitin_gt_delayer_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G charge = true) (hV : 3 ≤ G.numV)
    (D E_exp : Nat) (hdeg : ∀ v, (incEdges G v).length ≤ D) (hDE : D + 1 ≤ E_exp)
    (hexp : ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length →
      S.length ≤ 2 * G.numV / 3 → E_exp ≤ (cutEdges G S).length) :
    let F := tseitinCNF G charge
    F.Unsatisfiable ∧
    IsKLocalCNF F D ∧
    Nonempty (GTExtensionFamily F E_exp) ∧
    Nonempty (GTDelayerStrategy F (E_exp - 1)) ∧
    ¬ GTPebbleGame F (E_exp - 1) ∧
    gtSolvePebbleGame F (E_exp - 1) = none ∧
    (∀ π : DAGResProof F,
      E_exp ≤ narrowWidth π ∧ E_exp ≤ π.width ∧
      2 ^ ((E_exp - D) ^ 2 / (8 * G.numE)) ≤ π.size) ∧
    (∃ π_xor : ParityExtendedResProof F, π_xor.size ≤ 2 * G.numV + 1) := by
  intro F
  obtain ⟨huns, hcw, ⟨K⟩, _, _, _, hxor⟩ :=
    expander_tseitin_kConsistency_and_bsw G charge hconn hodd hV D E_exp hdeg hDE hexp
  let H := kConsistencyFamilyToGTExtension K
  obtain ⟨hD, hnoP, _, hnone, hdagW, hdagS, _⟩ := gt_extension_family_lb (by omega : 1 ≤ E_exp) H
  refine ⟨huns, hcw, ⟨H⟩, hD, hnoP, hnone, fun π => ?_, hxor⟩
  have hcw' : cnfWidth F ≤ D := hcw
  have hexp_le : E_exp - D ≤ E_exp - cnfWidth F := by omega
  have hsq : (E_exp - D) ^ 2 ≤ (E_exp - cnfWidth F) ^ 2 := Nat.pow_le_pow_left hexp_le 2
  have hdiv := Nat.div_le_div_right (c := 8 * G.numE) hsq
  have hpow := Nat.pow_le_pow_right Nat.zero_lt_two hdiv
  exact ⟨(hdagW π).1, (hdagW π).2, Nat.le_trans hpow (hdagS π)⟩

/-- **Explicit 4D-Grid `Tseitin` `Ω(N^{3/4})`-Pebble Delayer Lower Bound (`gridTseitin_gt_delayer_lb`):**
For every `m ≥ 5`, `F := gridTseitinCNF m hm` (`IsKLocalCNF F 8`) admits a `GTExtensionFamily` of
order `m ^ 3 / 9` and an `(m ^ 3 / 9 - 1)`-pebble Delayer strategy forcing width `≥ m ^ 3 / 9` and
`DAGRes` size `≥ 2 ^ (m ^ 2 / 4096)`, contrasted with linear `≤ 2 * m ^ 4 + 1` `Res(⊕)` proofs. -/
theorem gridTseitin_gt_delayer_lb (m : Nat) (hm5 : 5 ≤ m) :
    let hm : 2 ≤ m := by omega
    let F := gridTseitinCNF m hm
    F.Unsatisfiable ∧
    IsKLocalCNF F 8 ∧
    Nonempty (GTExtensionFamily F (m ^ 3 / 9)) ∧
    Nonempty (GTDelayerStrategy F (m ^ 3 / 9 - 1)) ∧
    ¬ GTPebbleGame F (m ^ 3 / 9 - 1) ∧
    gtSolvePebbleGame F (m ^ 3 / 9 - 1) = none ∧
    (∀ π : DAGResProof F, m ^ 3 / 9 ≤ narrowWidth π ∧ m ^ 3 / 9 ≤ π.width) ∧
    (∀ π : DAGResProof F, 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∃ π_xor : ParityExtendedResProof F, π_xor.size ≤ 2 * m ^ 4 + 1) := by
  intro hm F
  obtain ⟨huns, hcw8, ⟨K⟩, hdagS, hxor⟩ := kConsistency_strict_vs_linear_algebra m hm5
  have hm3 : 125 ≤ m ^ 3 := by
    have := Nat.pow_le_pow_left hm5 3
    simpa using this
  let H := kConsistencyFamilyToGTExtension K
  obtain ⟨hD, hnoP, _, hnone, hdagW, _, _⟩ := gt_extension_family_lb (by omega : 1 ≤ m ^ 3 / 9) H
  exact ⟨huns, hcw8, ⟨H⟩, hD, hnoP, hnone, hdagW, hdagS, hxor⟩

/-- **Explicit Linear `Ω(n)`-Pebble Delayer & `2 ^ Ω(n)` `DAGRes` Size Lower Bound on `ABSRW`
Boundary-Expander Linear Systems (`absrwExpander_gt_delayer_lb`):**
For every `n ≥ 4832` and every unsatisfiable `b : Fin (2 * n) → Bool` (guaranteed to exist by
`exists_unsat_absrw_target`), `F := f2LinearSystemCNF (explicitExpanderMat n) b` is an `8`-local
CNF over `n` variables admitting a linear-order `GTExtensionFamily F W` (`W = 2 * ((n / 604) / 2 + 1)`)
and `(W - 1)`-pebble Delayer strategy forcing `W ≤ narrowWidth π`, `W ≤ π.width`, and
`2 ^ ((W - 8) ^ 2 / (8 * n)) ≤ π.size` (`= 2 ^ Ω(n)`). -/
theorem absrwExpander_gt_delayer_lb (n : Nat) (hn : 4832 ≤ n)
    (b : Fin (2 * n) → Bool) (hU : (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable) :
    let F := f2LinearSystemCNF (explicitExpanderMat n) b
    let W := 2 * ((n / 604) / 2 + 1)
    F.Unsatisfiable ∧
    IsKLocalCNF F 8 ∧
    Nonempty (GTExtensionFamily F W) ∧
    Nonempty (GTDelayerStrategy F (W - 1)) ∧
    ¬ GTPebbleGame F (W - 1) ∧
    gtSolvePebbleGame F (W - 1) = none ∧
    (∀ π : DAGResProof F,
      W ≤ narrowWidth π ∧ W ≤ π.width ∧ 2 ^ ((W - 8) ^ 2 / (8 * n)) ≤ π.size) := by
  intro F W
  obtain ⟨hcw8, ⟨K⟩, _, _, _, _⟩ := absrw_expander_kConsistency_and_monotone_lb n hn b hU
  let H := kConsistencyFamilyToGTExtension K
  have hW1 : 1 ≤ W := by dsimp only [W]; omega
  obtain ⟨hD, hnoP, _, hnone, hdagW, hdagS, _⟩ := gt_extension_family_lb hW1 H
  refine ⟨hU, hcw8, ⟨H⟩, hD, hnoP, hnone, fun π => ?_⟩
  have hcw8' : cnfWidth F ≤ 8 := hcw8
  have hexp_le : W - 8 ≤ W - cnfWidth F := by omega
  have hsq : (W - 8) ^ 2 ≤ (W - cnfWidth F) ^ 2 := Nat.pow_le_pow_left hexp_le 2
  have hdiv := Nat.div_le_div_right (c := 8 * n) hsq
  have hpow := Nat.pow_le_pow_right Nat.zero_lt_two hdiv
  exact ⟨(hdagW π).1, (hdagW π).2, Nat.le_trans hpow (hdagS π)⟩

/-! ## Section 3: Sparse Graph-`LOP` (`MGT(G)`) `Ω(n)`-Pebble Delayer & Pebble Separations -/

/-- Direct `(n - 2)`-extension family on unmodified `gtCNF n` (`n ≥ 3`): all partial assignments of
size `≤ n - 2` agreeing with the standard strict order `i < j` on `Fin n` satisfy asymmetry and
transitivity and cannot falsify any `(n - 1)`-literal no-maximum clause `gtNoMaxClause n i`. -/
def gtCNF_gt_extension_family (n : Nat) (hn : 3 ≤ n) :
    GTExtensionFamily (gtCNF n) (n - 2) where
  mem ρ := assignCard ρ ≤ n - 2 ∧
    ∀ (i j : Fin n) (b : Bool), ρ (gtVar n i j) = some b → b = decide (i.val < j.val)
  empty_mem := ⟨by rw [assignCard_emptyAssign]; exact Nat.zero_le _, fun _ _ _ h => by cases h⟩
  no_falsified := by
    rintro ρ ⟨hcard, hord⟩
    rw [locallyConsistent_iff]
    intro c hc
    cases hf : c.falsifiedBy ρ with
    | false => rfl
    | true =>
        exfalso
        dsimp only [gtCNF] at hc
        rcases List.mem_append.mp hc with h1 | hnomax
        · rcases List.mem_append.mp h1 with hasym | htrans
          · obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp hasym
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
            have hf1 := (Clause.falsifiedBy_iff ρ _).mp hf ⟨gtVar n i j, false⟩ List.mem_cons_self
            have hf2 := (Clause.falsifiedBy_iff ρ _).mp hf ⟨gtVar n j i, false⟩
              (List.mem_cons_of_mem _ List.mem_cons_self)
            have hlt1 := hord i j true hf1
            have hlt2 := hord j i true hf2
            have h1' : i.val < j.val := of_decide_eq_true hlt1.symm
            have h2' : j.val < i.val := of_decide_eq_true hlt2.symm
            omega
          · obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp htrans
            obtain ⟨j, _, h3⟩ := List.mem_flatMap.mp h2
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp h3
            have hf1 := (Clause.falsifiedBy_iff ρ _).mp hf ⟨gtVar n i j, false⟩ List.mem_cons_self
            have hf2 := (Clause.falsifiedBy_iff ρ _).mp hf ⟨gtVar n j k, false⟩
              (List.mem_cons_of_mem _ List.mem_cons_self)
            have hf3 := (Clause.falsifiedBy_iff ρ _).mp hf ⟨gtVar n i k, true⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have h1' : i.val < j.val := of_decide_eq_true (hord i j true hf1).symm
            have h2' : j.val < k.val := of_decide_eq_true (hord j k true hf2).symm
            have h3' : ¬ (i.val < k.val) := of_decide_eq_false (hord i k false hf3).symm
            omega
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnomax
          have hcw_le := clauseWidth_le_assignCard_of_falsifiedBy hf
          have hnd_filt : ((List.finRange n).filter fun j => decide (j ≠ i)).Nodup :=
            (List.nodup_finRange n).filter _
          have hnd_cl : (gtNoMaxClause n i).Nodup :=
            hnd_filt.map fun j₁ j₂ heq => (gtVar_injective (congrArg Lit.var heq)).2
          have hlen_le := clause_length_le_assignCard_of_nodup_falsifiedBy hnd_cl hf
          have hcl_len : (gtNoMaxClause n i).length = n - 1 := by
            dsimp only [gtNoMaxClause]
            rw [List.length_map]
            have hlen_all : ((List.finRange n).filter fun j => decide (j ≠ i)).length + 1 =
                (List.finRange n).length := by
              have hpart : ∀ (xs : List (Fin n)), xs.Nodup → i ∈ xs →
                  (xs.filter fun j => decide (j ≠ i)).length + 1 = xs.length := by
                intro xs
                induction xs with
                | nil => intro _ hi; cases hi
                | cons y ys ih =>
                    intro hnd hi
                    obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
                    rcases List.mem_cons.mp hi with rfl | hys
                    · have hkeep : ys.filter (fun j => decide (j ≠ i)) = ys :=
                        List.filter_eq_self.mpr fun z hz =>
                          decide_eq_true (fun heq => hy_nin (heq ▸ hz))
                      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                        Bool.false_eq_true, ↓reduceIte, hkeep, List.length_cons]
                    · have hne : y ≠ i := fun heq => hy_nin (heq ▸ hys)
                      simp only [List.filter_cons, decide_eq_true hne, ↓reduceIte, List.length_cons]
                      have := ih hys_nd hys
                      omega
              exact hpart (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
            rw [List.length_finRange] at hlen_all
            omega
          omega
  downward_closed := by
    rintro ρ' ρ ⟨hcard, hord⟩ hsub
    exact ⟨Nat.le_trans (assignCard_mono_of_subAssign hsub) hcard,
      fun i j b h => hord i j b (hsub _ _ h)⟩
  extend := by
    rintro ρ v ⟨_, hord⟩ hlt
    let i := (decodeGtVar n v).1
    let j := (decodeGtVar n v).2
    refine ⟨decide (i.val < j.val),
      Nat.le_trans (assignCard_assignSet_le ρ v _) hlt, ?_⟩
    intro i' j' b h
    by_cases hv : gtVar n i' j' = v
    · rw [hv, assignSet_self] at h
      have hb : b = decide (i.val < j.val) := (Option.some.inj h).symm
      have hij : i' = i ∧ j' = j := gtVar_injective (hv.trans (gtVar_decodeGtVar n v).symm)
      rw [hb, hij.1, hij.2]
    · rw [assignSet_ne ρ hv] at h
      exact hord i' j' b h

/-- **Unmodified `gtCNF n` Narrow-Width Delayer Lower Bound (`gtCNF_gt_delayer_lb`):**
For every `n ≥ 3`, unmodified `gtCNF n` (whose no-maximum clauses have width `n - 1`) admits an
`(n - 3)`-pebble Delayer strategy forcing `n - 2 ≤ narrowWidth π` on every `DAGResProof (gtCNF n)`,
explaining why Tseitin-splitting into the `3`-CNF conservative extension `extLopCNF n` drops the
pebble number from `n - 2` down to `4` while preserving `O(n^3)` `DAGRes` size! -/
theorem gtCNF_gt_delayer_lb (n : Nat) (hn : 3 ≤ n) :
    Nonempty (GTExtensionFamily (gtCNF n) (n - 2)) ∧
    Nonempty (GTDelayerStrategy (gtCNF n) (n - 3)) ∧
    ¬ GTPebbleGame (gtCNF n) (n - 3) ∧
    (∀ π : DAGResProof (gtCNF n), n - 2 ≤ narrowWidth π ∧ n - 2 ≤ π.width) := by
  let H := gtCNF_gt_extension_family n hn
  obtain ⟨hD, hnoP, _, _, hdagW, _, _⟩ := gt_extension_family_lb (by omega : 1 ≤ n - 2) H
  exact ⟨⟨H⟩, hD, hnoP, hdagW⟩

/-- General expander Graph-`LOP` (`MGT(G)`) `GTExtensionFamily` of order `m` whenever
`4 * (C_exp + 1) * (2 * m) ≤ n`. -/
def mgtGraphGTExtensionFamily {n C_exp m : Nat} (G : SimpleGraphSpec n)
    (hm : 1 ≤ m) (hC : 1 ≤ C_exp) (hexp : IsGraphVertexExpander G C_exp)
    (hbound : 4 * (C_exp + 1) * (2 * m) ≤ n) (hne_nbrs : ∀ u : Fin n, nbrs G u ≠ []) :
    GTExtensionFamily (mgtCNF G) m :=
  kConsistencyFamilyToGTExtension (mgtKConsistencyFamily G hm hC hexp hbound hne_nbrs)

/-- Explicit `n / 256`-order `GTExtensionFamily` on constant-width sparse Graph-`LOP`
`mgtCNF (explicitMGTGraph n)` (`n ≥ 512`). -/
def mgt_gt_extension_family (n : Nat) (hn : 512 ≤ n) :
    GTExtensionFamily (mgtCNF (explicitMGTGraph n)) (n / 256) :=
  kConsistencyFamilyToGTExtension (explicitMGT_kConsistencyFamily n hn)

/-- **Sparse Graph-`LOP` (`MGT(G)`) `Ω(n)`-Pebble Delayer Lower Bound (`mgt_gt_delayer_lb`):**
For every `n ≥ 512`, the constant-width Modified Graph Ordering Principle
`F := mgtCNF (explicitMGTGraph n)` (`IsKLocalCNF F 22`) over `N = n^2` variables:
1. Admits an explicit `GTExtensionFamily F (n / 256)` and `(n / 256 - 1)`-pebble Delayer strategy,
2. Defeats every `(n / 256 - 1)`-pebble Prover (`¬ GTPebbleGame F (n / 256 - 1)`,
   `gtSolvePebbleGame F (n / 256 - 1) = none`),
3. Forces narrow width and standard width `≥ n / 256 = Ω(√N)` on every `DAGResProof F`,
4. Forces exponential `2 ^ (n / 256 - 22)` leaves and size on every `TreeResProof F`,
5. Yet STILL admits polynomial `O(n^3)` `RegularRes` and `DAGRes` refutations (`≤ 3 * n ^ 3 + 3 * n`)! -/
theorem mgt_gt_delayer_lb (n : Nat) (hn : 512 ≤ n) :
    let F := mgtCNF (explicitMGTGraph n)
    F.Unsatisfiable ∧
    IsKLocalCNF F 22 ∧
    Nonempty (GTExtensionFamily F (n / 256)) ∧
    Nonempty (GTDelayerStrategy F (n / 256 - 1)) ∧
    ¬ GTPebbleGame F (n / 256 - 1) ∧
    gtSolvePebbleGame F (n / 256 - 1) = none ∧
    (∀ π : DAGResProof F, n / 256 ≤ narrowWidth π ∧ n / 256 ≤ π.width) ∧
    (∀ t : TreeResProof F, 2 ^ (n / 256 - 22) ≤ t.tree.leaves ∧ 2 ^ (n / 256 - 22) ≤ t.tree.size) ∧
    (∃ π : RegularResProof F, π.size ≤ 3 * n ^ 3 + 3 * n) ∧
    (∃ π : DAGResProof F, π.size ≤ 3 * n ^ 3 + 3 * n) := by
  intro F
  let H := mgt_gt_extension_family n hn
  obtain ⟨hD, hnoP, _, hnone, hdagW, _, htree⟩ :=
    gt_extension_family_lb (by omega : 1 ≤ n / 256) H
  obtain ⟨huns, hcw22, _, hreg, hdag, _, _, htree_exp⟩ := bsw_size_width_tradeoff_optimal n hn
  exact ⟨huns, hcw22, ⟨H⟩, hD, hnoP, hnone, hdagW, htree_exp, hreg, hdag⟩

/-- **Pebble-Game Complexity Separation: `O(1)`-Pebble `LOP` & Pebbling DAGs vs. `Ω(n)`-Pebble
`PHP_n`, Sparse Graph-`LOP` `MGT(G)`, & Expander `Tseitin` (`lop_vs_php_tseitin_mgt_pebble_separation`):**
Cleanly separates constant-pebble unsatisfiable `3`-CNF families from linear/polynomial-pebble
Delayer-hard families:
1. **`O(1)`-Pebble Upper Bounds:** For every `n ≥ 1` and every `h ≥ 1`, `extLopCNF n` is won by a
   `4`-pebble Prover (compiling to `O(n^3)` width-`4` `DAGRes`), and `pebCNF (treePebDAG h hh)` /
   `pebCNF (pyrPebDAG h hh)` are won by a `2`-pebble Prover (compiling to `O(|V|)` `DAGRes`).
2. **`Ω(n)`-Pebble Lower Bounds:**
   - `phpCNF n` (`n ≥ 1`): `(n - 1)`-pebble Delayer (`n ≤ narrowWidth π`).
   - Sparse Graph-`LOP` `mgtCNF (explicitMGTGraph n)` (`n ≥ 512`): `(n / 256 - 1)`-pebble Delayer
     (`n / 256 ≤ narrowWidth π`, despite `O(n^3)` `DAGRes`!).
   - 4D-Grid `Tseitin` `gridTseitinCNF m` (`m ≥ 5`): `(m ^ 3 / 9 - 1)`-pebble Delayer
     (`2 ^ (m ^ 2 / 4096) ≤ π.size`).
   - `ABSRW` boundary-expander `𝔽₂` linear systems (`n ≥ 4832`): `Ω(n)`-pebble Delayer
     (`2 ^ ((W - 8) ^ 2 / (8 * n)) ≤ π.size`). -/
theorem lop_vs_php_tseitin_mgt_pebble_separation :
    (∀ n : Nat, 1 ≤ n →
      IsKLocalCNF (extLopCNF n) 3 ∧ GTPebbleGame (extLopCNF n) 4 ∧
      ∃ π : DAGResProof (extLopCNF n), π.width ≤ 4 ∧ π.size ≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      GTPebbleGame (pebCNF (treePebDAG h hh)) 2 ∧
      GTPebbleGame (pebCNF (pyrPebDAG h hh)) 2) ∧
    (∀ n : Nat, 1 ≤ n →
      Nonempty (GTDelayerStrategy (phpCNF n) (n - 1)) ∧
      ¬ GTPebbleGame (phpCNF n) (n - 1) ∧
      ∀ π : DAGResProof (phpCNF n), n ≤ narrowWidth π) ∧
    (∀ n : Nat, 512 ≤ n →
      Nonempty (GTDelayerStrategy (mgtCNF (explicitMGTGraph n)) (n / 256 - 1)) ∧
      ¬ GTPebbleGame (mgtCNF (explicitMGTGraph n)) (n / 256 - 1) ∧
      (∀ π : DAGResProof (mgtCNF (explicitMGTGraph n)), n / 256 ≤ narrowWidth π) ∧
      (∃ π : DAGResProof (mgtCNF (explicitMGTGraph n)), π.size ≤ 3 * n ^ 3 + 3 * n)) ∧
    (∀ (m : Nat) (hm5 : 5 ≤ m),
      let hm : 2 ≤ m := by omega
      Nonempty (GTDelayerStrategy (gridTseitinCNF m hm) (m ^ 3 / 9 - 1)) ∧
      ¬ GTPebbleGame (gridTseitinCNF m hm) (m ^ 3 / 9 - 1) ∧
      ∀ π : DAGResProof (gridTseitinCNF m hm), 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∀ n : Nat, 4832 ≤ n →
      ∃ b : Fin (2 * n) → Bool,
        let F := f2LinearSystemCNF (explicitExpanderMat n) b
        let W := 2 * ((n / 604) / 2 + 1)
        F.Unsatisfiable ∧
        Nonempty (GTDelayerStrategy F (W - 1)) ∧
        ¬ GTPebbleGame F (W - 1) ∧
        ∀ π : DAGResProof F, W ≤ narrowWidth π ∧ 2 ^ ((W - 8) ^ 2 / (8 * n)) ≤ π.size) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hloc, _, hgame, _, hdag⟩ := gt_lop_const_pebble_strategy n hn
    exact ⟨hloc, hgame, hdag⟩
  · intro h hh
    obtain ⟨⟨hT, _⟩, ⟨hP, _⟩⟩ := pebCNF_tree_and_pyramid_upper_bounds h hh
    exact ⟨hT, hP⟩
  · intro n hn
    obtain ⟨_, hD, hnoP, _, _, hdagW, _⟩ := php_gt_delayer_lb n hn
    exact ⟨hD, hnoP, fun π => (hdagW π).1⟩
  · intro n hn
    obtain ⟨_, _, _, hD, hnoP, _, hdagW, _, _, hdag⟩ := mgt_gt_delayer_lb n hn
    exact ⟨hD, hnoP, fun π => (hdagW π).1, hdag⟩
  · intro m hm5 hm
    obtain ⟨_, _, _, hD, hnoP, _, _, hdagS, _⟩ := gridTseitin_gt_delayer_lb m hm5
    exact ⟨hD, hnoP, hdagS⟩
  · intro n hn
    obtain ⟨b, _, hU⟩ := exists_unsat_absrw_target n (by omega)
    obtain ⟨_, _, _, hD, hnoP, _, hdag⟩ := absrwExpander_gt_delayer_lb n hn b hU
    exact ⟨b, hU, hD, hnoP, fun π => ⟨(hdag π).1, (hdag π).2.2⟩⟩

/-- **`TreeRes` `2^{Ω(n)}` vs. `O(1)`-Pebble / `O(n^3)` `DAGRes` Ordering-Principle Separation
(`lop_treeRes_vs_const_pebble_dagRes_separation`):**
Unites the full Ordering-Principle separation landscape:
1. Extended `3`-CNF `extLopCNF n` is equisatisfiable with `gtCNF n`, won by a `4`-pebble Prover
   with polynomial query depth, and refuted in width `≤ 4` and size `≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4`.
2. Standard `gtCNF n` admits `O(n^3)` `RegularRes` / `DAGRes` refutations while forcing
   `2 ^ (n - 1)` `TreeRes` leaves and size (`TreeRes ⊊_p RegularRes`).
3. Constant-width Graph-`LOP` `mgtCNF (explicitMGTGraph n)` admits `O(n^3)` `RegularRes` / `DAGRes`
   refutations while forcing BOTH `(n / 256 - 1)`-pebble Delayer victory (`Ω(n)` width) AND
   `2 ^ (n / 256 - 22)` `TreeRes` size (`TreeRes ⊊_p RegularRes` on constant-width CNFs). -/
theorem lop_treeRes_vs_const_pebble_dagRes_separation :
    (∀ n : Nat, 1 ≤ n →
      ((∃ α : Assignment (extLopVars n), (extLopCNF n).eval α = true) ↔
        (∃ β : Assignment (n * n), (gtCNF n).eval β = true)) ∧
      GTPebbleGame (extLopCNF n) 4 ∧
      (∃ π : DAGResProof (extLopCNF n),
        π.width ≤ 4 ∧ π.size ≤ 8 * n ^ 3 + 6 * n ^ 2 + 3 * n + 4)) ∧
    (∀ n : Nat, 1 ≤ n →
      (∃ π : DAGResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
      (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.leaves ∧ 2 ^ (n - 1) ≤ t.tree.size)) ∧
    (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
      (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
      (∀ t : TreeResProof (gtCNF n), c * (3 * n ^ 3 + n + 1) ^ k < t.tree.size)) ∧
    (∀ c k : Nat, ∃ n : Nat, 512 ≤ n ∧
      IsKLocalCNF (mgtCNF (explicitMGTGraph n)) 22 ∧
      Nonempty (GTDelayerStrategy (mgtCNF (explicitMGTGraph n)) (n / 256 - 1)) ∧
      (∃ π : RegularResProof (mgtCNF (explicitMGTGraph n)), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ t : TreeResProof (mgtCNF (explicitMGTGraph n)),
        c * (3 * n ^ 3 + 3 * n + 1) ^ k < t.tree.size)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨_, _, hgame, _, hdag⟩ := gt_lop_const_pebble_strategy n hn
    exact ⟨extLopCNF_equisat_gtCNF n, hgame, hdag⟩
  · intro n hn
    exact ⟨(gtCNF_dagRes_poly_refutation n hn).2, fun t =>
      let ⟨h1, h2, _⟩ := gtCNF_treeRes_exp_lower_bound n t; ⟨h1, h2⟩⟩
  · intro c k
    obtain ⟨n, hn2, _, _, hreg, htree⟩ := treeRes_strictly_p_dominated_by_regularRes.2 c k
    exact ⟨n, hn2, hreg, htree⟩
  · intro c k
    obtain ⟨n, hn512, _, hcw22, hreg, htree⟩ := treeRes_strictly_p_dominated_on_mgt.2 c k
    obtain ⟨_, _, _, hD, _, _, _, _, _, _⟩ := mgt_gt_delayer_lb n hn512
    exact ⟨n, hn512, hcw22, hD, hreg, htree⟩

end PNP.GalesiThapenDelayerLowerBounds
