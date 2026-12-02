/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBIClauseVsTotalSpaceHierarchy
import PNP.TotalSymbolSpaceLowerBoundsAndAtlas
import PNP.AlgebraicProofSpaceTradeoffAtlas

/-!
# Atlas: Resolution Time–Space Trade-Offs

This capstone collects, in one statement, the Resolution length–space results of
`PNP.BBIKWaySubspaceAndTotalSpaceCore`, `PNP.BBISuperlinearSpaceLowerBound`, and
`PNP.BBIClauseVsTotalSpaceHierarchy`, next to the previously formalized pebbling trade-off
(`PNP.PebblingSubstitutionTimeSpace`), the propositional total- and symbol-space atlas
(`PNP.TotalSymbolSpaceLowerBoundsAndAtlas`), and the algebraic proof-space trade-off atlas
(`PNP.AlgebraicProofSpaceTradeoffAtlas`).

**Pillars.**
1. *Proof structure* (Beame–Beck–Impagliazzo framework): slice decomposition with `(T + 1) · s`
   snapshot clauses, the three-valued killing lemma, and narrow slice chains
   (`bbi_framework_pillar`).
2. *Explicit trade-off*: linear-length and constant-space refutations of `bbiFormula n c` exist,
   while clause space `s ≤ n / 4` forces `n ^ (2 c + 1) < 16 s L` (`explicit_tradeoff_pillar`).
3. *Regime map*: ceilings, the pigeonhole total-space floor, exponential length at every space for
   expander parity formulas, and logarithmic-width narrow chains for arbitrarily large total space
   (`res_time_space_regime_map`).
4. *Context*: the chain-and-spine pebbling trade-off, the propositional proof-space grand atlas,
   and the algebraic proof-space trade-off grand atlas.

**Not covered.** The unconditional superpolynomial length lower bound for superlinear space of
Beame–Beck–Impagliazzo requires their formula-specific narrow-progress analysis, which is not
formalized; the corresponding statement here is conditional
(`bbi_superlinear_total_space_length_lb_of_no_narrow_chain`).
-/

namespace PNP.ResolutionTimeSpaceTradeoffAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BBIKWaySubspaceAndTotalSpaceCore
open PNP.BBISuperlinearSpaceLowerBound
open PNP.BBIClauseVsTotalSpaceHierarchy

/-- **Pillar 1 (`bbi_framework_pillar`).** For every refutation `π` of every CNF and every
`T ≥ 1`: the `T + 1` slice-boundary snapshots start empty, end with `⊥`, and contain at most
`(T + 1) · s` distinct clauses; whenever `(T + 1) · s · 2 ^ W < 3 ^ W`, a three-valued restriction
yields a narrow slice chain with slices of `≤ ⌈L / T⌉` axioms. -/
theorem bbi_framework_pillar :
    ∀ {N : Nat} {cnf : CNF N} (π : ResConfigProof cnf) (T W : Nat), 1 ≤ T →
      sliceSnap π T 0 = [] ∧ [] ∈ sliceSnap π T T ∧
      (snapshotClauseSets π T).card ≤ (T + 1) * π.clauseSpace ∧
      ((T + 1) * π.clauseSpace * 2 ^ W < 3 ^ W →
        ∃ ρ : Fin N → Option Bool,
          Nonempty (NarrowSliceChain stdDec cnf ρ T (sliceLen π.length T) π.clauseSpace W)) := by
  intro N cnf π T W hT
  obtain ⟨h0, hT', -, -, -, hcard⟩ := bbi_slice_decomp π hT
  exact ⟨h0, hT', hcard, fun hcount => bbi_narrow_slice_chain stdDec π hT 1 W
    one_le_symbolsFor_stdDec (by simp) (by simp) (by simpa using hcount)⟩

/-- **Pillar 2 (`explicit_tradeoff_pillar`).** For `c ≥ 1`, `n ≥ 2`: `bbiFormula n c` is an
unsatisfiable `6`-CNF on `N ≤ 8 n ^ (c + 1)` variables with a refutation of length `≤ 13 N + 5`
and one of clause space `≤ 34`, while every refutation of clause space `s ≤ n / 4` has
`n ^ (2 c + 1) < 16 s L`, and every refutation with `8 (4 s) ^ (c + 1) ≤ N` has
`N ^ (2 c + 1) < 8 ^ (2 c + 1) (16 s L) ^ (c + 1)`. -/
theorem explicit_tradeoff_pillar :
    ∀ (n c : Nat), 1 ≤ c → ∀ (hn : 2 ≤ n),
      CNF.Unsatisfiable (bbiFormula n c hn) ∧ cnfWidth (bbiFormula n c hn) ≤ 6 ∧
      bbiNumVars n c hn ≤ 8 * n ^ (c + 1) ∧
      (∃ π : ResConfigProof (bbiFormula n c hn), π.length ≤ 13 * bbiNumVars n c hn + 5) ∧
      (∃ π : ResConfigProof (bbiFormula n c hn), π.clauseSpace ≤ 34) ∧
      (∀ π : ResConfigProof (bbiFormula n c hn), 4 * π.clauseSpace ≤ n →
        n ^ (2 * c + 1) < 16 * π.clauseSpace * π.length) ∧
      (∀ π : ResConfigProof (bbiFormula n c hn),
        8 * (4 * π.clauseSpace) ^ (c + 1) ≤ bbiNumVars n c hn →
        bbiNumVars n c hn ^ (2 * c + 1) <
          8 ^ (2 * c + 1) * (16 * π.clauseSpace * π.length) ^ (c + 1)) := by
  intro n c hc hn
  obtain ⟨p₁, -, -, hl₁⟩ := bbiFormula_poly_length_ub n c hn
  obtain ⟨p₂, hs₂, -⟩ := bbiFormula_const_space_ub n c hn
  exact ⟨bbiFormula_unsat n c hn, bbiFormula_width_le n c hn,
    (bbiFormula_numVars_bounds n c hn).2, ⟨p₁, hl₁⟩, ⟨p₂, hs₂⟩,
    fun π hs => bbi_res_length_space_tradeoff n c hc hn π hs,
    fun π hs => (bbi_tradeoff_in_numVars n c hc hn π hs).2⟩

/-- Package of all pillars of the Resolution time–space atlas. -/
structure ResolutionTimeSpaceAtlasPackage : Prop where
  -- Pillar 1: slice decomposition, killing lemma, and narrow slice chains.
  framework : type_of% @bbi_framework_pillar
  -- Pillar 2: the explicit sublinear-space trade-off on `bbiFormula n c`.
  explicitTradeoff : type_of% @explicit_tradeoff_pillar
  -- Pillar 3: the regime map (ceilings, floors, expanders, superlinear-space structure).
  regimeMap : type_of% @res_time_space_regime_map
  -- Pillar 3 (conditional part): superlinear total space from narrow-chain hardness.
  superlinearConditional : type_of% @bbi_superlinear_total_space_length_lb_of_no_narrow_chain
  -- Pillar 4: the chain-and-spine pebbling trade-off for `ResConfigProof`.
  pebblingTradeoff : type_of% @PNP.pebbling_resolution_time_space_tradeoff
  -- Pillar 4: the propositional proof-space grand atlas.
  propositionalSpace :
    type_of% @PNP.TotalSymbolSpaceLowerBoundsAndAtlas.propositional_proof_space_grand_atlas
  -- Pillar 4: the algebraic proof-space trade-off grand atlas.
  algebraicSpace :
    type_of% @PNP.AlgebraicProofSpaceTradeoffAtlas.algebraic_proof_space_tradeoff_grand_atlas

/-- **Resolution time–space trade-off grand atlas (`resolution_time_space_tradeoff_grand_atlas`).**
All pillars hold. -/
theorem resolution_time_space_tradeoff_grand_atlas : ResolutionTimeSpaceAtlasPackage where
  framework := bbi_framework_pillar
  explicitTradeoff := explicit_tradeoff_pillar
  regimeMap := res_time_space_regime_map
  superlinearConditional := bbi_superlinear_total_space_length_lb_of_no_narrow_chain
  pebblingTradeoff := PNP.pebbling_resolution_time_space_tradeoff
  propositionalSpace := PNP.TotalSymbolSpaceLowerBoundsAndAtlas.propositional_proof_space_grand_atlas
  algebraicSpace := PNP.AlgebraicProofSpaceTradeoffAtlas.algebraic_proof_space_tradeoff_grand_atlas

end PNP.ResolutionTimeSpaceTradeoffAtlas
