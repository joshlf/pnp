/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BLS85QualitativeEquivalenceTheoremsCore

/-!
# Qualitative Relativization Sharpness Contrasts & Executable Witnesses (Book–Long–Selman 1985)

This module proves the three structural sharpness contrasts accompanying the Book–Long–Selman (1985)
qualitative relativization equivalences, together with five concrete `decide`-checked executable
witnesses exercising query-pool substitution, monotone positive oracle access, adaptive query
trees, tally-pool lookup, and finite Baker–Gill–Solovay diagonalization.

## Architecture

1. **Sharpness Contrast 1 (`bls85_unconstrained_oracle_breaks_iff`):**
   Proves that lifting qualitative query-pool / non-adaptive discipline destroys the equivalence
   between unrelativized class equations (`P = NP`, `NP = co-NP`, `P = PSPACE`) and relativized
   oracle collapse: unrestricted universal collapse (`∀ A, P^A = NP^A`) is unconditionally false
   while unrestricted existential collapse (`∃ B, P^B = NP^B = PSPACE^B`) is unconditionally true.
2. **Sharpness Contrast 2 (`bls85_adaptive_np_escapes_det_pool`):**
   Proves via `sepOracle` and `sepLang sepOracle` that unrestricted adaptive `NP^O` (and even
   monotone `NP_+^O`) strictly escapes deterministic-pool `NP^O_{det-pool}` and non-adaptive
   `NP_{||}^O`, in sharp contrast to deterministic `P^O = P^O_{det-pool}` and tally collapse
   `NP^T = NP_{||}^T`.
3. **Sharpness Contrast 3 (`bls85_monotone_cannot_negate_oracle`):**
   Proves that no uniform `QualMonotoneQuery` deterministic program, nondeterministic machine, or
   monotone `QueryTree` can recognize the oracle complement `langCompl A` across all oracles `A`,
   contrasting monotone positive access `P_+^A` against general non-monotone `P^A = co-P^A`.
4. **Executable `decide` Witnesses (`Section 4`):**
   Five kernel-evaluated `decide`-checked theorems on concrete finite oracles, query pools,
   adaptive query trees, tally pools, and length-`2` BGS diagonalization steps.
-/

set_option autoImplicit false

namespace PNP.BLS85

/-! ## Section 1: Sharpness Contrast 1 — Lifting Qualitative Constraints Breaks the Equivalence -/

/-- Unrestricted universal collapse `∀ A, P^A = NP^A` is unconditionally false (witnessed by
`sepOracle`). -/
theorem not_forall_inNPRel_iff_inPRel : ¬(∀ A : Oracle, ∀ L : Lang, InNPRel A L ↔ InPRel A L) := by
  intro hall
  have hNP : InNPRel sepOracle (sepLang sepOracle) :=
    let ⟨M, _, h⟩ := sepLang_in_inNPPos sepOracle
    ⟨M, h⟩
  exact sepLang_not_inPRel ((hall sepOracle (sepLang sepOracle)).mp hNP)

/-- Unrestricted universal collapse `∀ A, NP^A = co-NP^A` is unconditionally false (witnessed by
`sepOracle`). -/
theorem not_forall_inNPRel_iff_inCoNPRel :
    ¬(∀ A : Oracle, ∀ L : Lang, InNPRel A L ↔ InCoNPRel A L) := by
  intro hall
  have hNP : InNPRel sepOracle (sepLang sepOracle) :=
    let ⟨M, _, h⟩ := sepLang_in_inNPPos sepOracle
    ⟨M, h⟩
  exact sepLang_not_inCoNPRel ((hall sepOracle (sepLang sepOracle)).mp hNP)

/-- Unrestricted universal collapse `∀ A, P^A = PSPACE^A` is unconditionally false (witnessed by
`sepOracle`). -/
theorem not_forall_inPSPACERel_iff_inPRel :
    ¬(∀ A : Oracle, ∀ L : Lang, InPSPACERel A L ↔ InPRel A L) := by
  intro hall
  have hPS : InPSPACERel sepOracle (sepLang sepOracle) :=
    inNPRel_subset_inPSPACERel (let ⟨M, _, h⟩ := sepLang_in_inNPPos sepOracle; ⟨M, h⟩)
  exact sepLang_not_inPRel ((hall sepOracle (sepLang sepOracle)).mp hPS)

/-- Unrestricted existential collapse `∃ B, P^B = NP^B = co-NP^B = PSPACE^B` is unconditionally
true (witnessed by `colOracle`). -/
theorem exists_unrestricted_full_collapse_oracle :
    ∃ B : Oracle,
      (∀ L : Lang, InNPRel B L ↔ InPRel B L) ∧
      (∀ L : Lang, InNPRel B L ↔ InCoNPRel B L) ∧
      (∀ L : Lang, InPSPACERel B L ↔ InPRel B L) := by
  refine ⟨colOracle, inNPRel_iff_inPRel_colOracle, fun L => ?_, inPSPACERel_iff_inPRel_colOracle⟩
  constructor
  · intro h
    have hP : InPRel colOracle L := (inNPRel_iff_inPRel_colOracle L).mp h
    exact inPRel_subset_inCoNPRel hP
  · intro h
    have hPc : InPRel colOracle (langCompl L) := (inNPRel_iff_inPRel_colOracle (langCompl L)).mp h
    have hP : InPRel colOracle L := by simpa using inPRel_compl hPc
    exact inPRel_subset_inNPRel hP

/-- **Sharpness Contrast 1 (`bls85_unconstrained_oracle_breaks_iff`):**
Regardless of the truth value of `P = NP`, unrestricted oracle relativizations cannot simultaneously
characterize `P = NP` via universal and existential oracle quantifiers:
1. `¬(∀ A, P^A = NP^A)` and `∃ B, P^B = NP^B` hold unconditionally (and likewise for `NP = co-NP`
   and `P = PSPACE`),
2. If `P = NP` holds then `¬(PEqNP ↔ ∀ A, P^A = NP^A)`; if `P ≠ NP` holds then
   `¬(PEqNP ↔ ∃ B, P^B = NP^B)`; unconditionally
   `¬((PEqNP ↔ ∀ A, P^A = NP^A) ∧ (PEqNP ↔ ∃ B, P^B = NP^B))`,
3. In sharp contrast, qualitative query-pool and non-adaptive restrictions restore exact
   unconditional equivalences `PEqNP ↔ ∀ A, NP^A_{det-pool} = P^A_{det-pool}` and
   `PEqNP ↔ ∀ A, NP_{||}^A = P_{||}^A`. -/
theorem bls85_unconstrained_oracle_breaks_iff :
    (¬(∀ A L, InNPRel A L ↔ InPRel A L)) ∧
    (∃ B, ∀ L, InNPRel B L ↔ InPRel B L) ∧
    (¬(∀ A L, InNPRel A L ↔ InCoNPRel A L)) ∧
    (∃ B, ∀ L, InNPRel B L ↔ InCoNPRel B L) ∧
    (¬(∀ A L, InPSPACERel A L ↔ InPRel A L)) ∧
    (∃ B, ∀ L, InPSPACERel B L ↔ InPRel B L) ∧
    (PEqNP → ¬(PEqNP ↔ ∀ A L, InNPRel A L ↔ InPRel A L)) ∧
    (¬PEqNP → ¬(PEqNP ↔ ∃ B, ∀ L, InNPRel B L ↔ InPRel B L)) ∧
    (¬((PEqNP ↔ ∀ A L, InNPRel A L ↔ InPRel A L) ∧
       (PEqNP ↔ ∃ B, ∀ L, InNPRel B L ↔ InPRel B L))) ∧
    ((PEqNP ↔ ∀ A L, InNPDetPool A L ↔ InPDetPool A L) ∧
     (PEqNP ↔ ∀ A L, InNPNonAdapt A L ↔ InPNonAdapt A L)) := by
  obtain ⟨B, hBNP, hBCo, hBPS⟩ := exists_unrestricted_full_collapse_oracle
  refine ⟨not_forall_inNPRel_iff_inPRel, ⟨B, hBNP⟩,
    not_forall_inNPRel_iff_inCoNPRel, ⟨B, hBCo⟩,
    not_forall_inPSPACERel_iff_inPRel, ⟨B, hBPS⟩,
    fun hP hIff => not_forall_inNPRel_iff_inPRel (hIff.mp hP),
    fun hNP hIff => hNP (hIff.mpr ⟨B, hBNP⟩),
    fun ⟨hAll, hEx⟩ => not_forall_inNPRel_iff_inPRel (hAll.mp (hEx.mpr ⟨B, hBNP⟩)),
    ⟨bls85_p_eq_np_iff_detPool, bls85_p_eq_np_iff_nonAdapt⟩⟩

/-! ## Section 2: Sharpness Contrast 2 — Adaptive `NP` Escapes Fixed Query Pools -/

/-- Monotonicity alone does NOT force `NP_+^A = P_+^A` across arbitrary oracles `A`:
`sepLang sepOracle ∈ NP_+^{sepOracle} \ P_+^{sepOracle}`. -/
theorem not_forall_inNPPos_subset_inPPos :
    ¬(∀ A : Oracle, ∀ L : Lang, InNPPos A L → InPPos A L) := by
  intro hall
  rcases hall sepOracle (sepLang sepOracle) (sepLang_in_inNPPos sepOracle) with ⟨p, _, hdec⟩
  exact sepLang_not_inPRel ⟨p, hdec⟩

/-- **Sharpness Contrast 2 (`bls85_adaptive_np_escapes_det_pool`):**
Unrestricted adaptive nondeterministic oracle machines strictly escape deterministic query pools
and non-adaptive parallel oracle access:
1. There exists an explicit oracle `O` (`sepOracle`) and language `L` (`sepLang sepOracle`) with
   `L ∈ NP_+^O ⊆ NP^O` yet `L ∉ NP^O_{det-pool}`, `L ∉ NP_{||}^O`, and `L ∉ P^O`,
2. Hence `¬(∀ O L, InNPRel O L → InNPDetPool O L)`, `¬(∀ O L, InNPPos O L → InNPDetPool O L)`,
   `¬(∀ O L, InNPRel O L → InNPNonAdapt O L)`, and `¬(∀ O L, InNPPos O L → InPPos O L)`,
3. Contrasting sharply with deterministic `∀ O L, InPRel O L ↔ InPDetPool O L` and tally-oracle
   collapse `∀ T, IsTally T → ∀ L, InNPRel T L ↔ InNPNonAdapt T L`. -/
theorem bls85_adaptive_np_escapes_det_pool :
    (∃ O : Oracle, ∃ L : Lang,
      InNPPos O L ∧ InNPRel O L ∧ ¬InNPDetPool O L ∧ ¬InNPNonAdapt O L ∧ ¬InPRel O L) ∧
    (¬(∀ O L, InNPRel O L → InNPDetPool O L)) ∧
    (¬(∀ O L, InNPPos O L → InNPDetPool O L)) ∧
    (¬(∀ O L, InNPRel O L → InNPNonAdapt O L)) ∧
    (¬(∀ O L, InNPPos O L → InPPos O L)) ∧
    (∀ O L, InPRel O L ↔ InPDetPool O L) ∧
    (∀ T, IsTally T → ∀ L, InNPRel T L ↔ InNPNonAdapt T L) := by
  have hNPPos : InNPPos sepOracle (sepLang sepOracle) := sepLang_in_inNPPos sepOracle
  have hNP : InNPRel sepOracle (sepLang sepOracle) :=
    let ⟨M, _, h⟩ := hNPPos; ⟨M, h⟩
  have hNotDet : ¬InNPDetPool sepOracle (sepLang sepOracle) := sepLang_not_inNPDetPool
  have hNotNA : ¬InNPNonAdapt sepOracle (sepLang sepOracle) := fun h =>
    hNotDet (inNPNonAdapt_subset_inNPDetPool h)
  refine ⟨⟨sepOracle, sepLang sepOracle, hNPPos, hNP, hNotDet, hNotNA, sepLang_not_inPRel⟩,
    fun hall => hNotDet (hall sepOracle (sepLang sepOracle) hNP),
    fun hall => hNotDet (hall sepOracle (sepLang sepOracle) hNPPos),
    fun hall => hNotNA (hall sepOracle (sepLang sepOracle) hNP),
    not_forall_inNPPos_subset_inPPos,
    inPRel_iff_inPDetPool,
    fun T hT => inNPRel_iff_inNPNonAdapt_of_isTally hT⟩

/-! ## Section 3: Sharpness Contrast 3 — Monotone `P_+^A` Cannot Uniformly Negate the Oracle -/

/-- The all-`true` full oracle returning `true` on every binary word. -/
def fullOracle : Oracle := fun _ => true

/-- Every oracle is pointwise included in `fullOracle`. -/
theorem oracleSub_fullOracle (A : Oracle) : oracleSub A fullOracle := fun _ _ => rfl

/-- Acceptance of any `NDetOracleMachine` with a monotone verifier is monotone in the oracle. -/
theorem ndet_accepts_mono_of_qualMonotone {M : NDetOracleMachine}
    (hmono : QualMonotoneQuery M.verifier) {A B : Oracle} (hsub : oracleSub A B) (x : Word) :
    M.accepts A x = true → M.accepts B x = true := by
  rw [NDetOracleMachine.accepts_eq_true_iff, NDetOracleMachine.accepts_eq_true_iff]
  rintro ⟨w, hwl, hw⟩
  exact ⟨w, hwl, hmono A B hsub (pairWord x w) hw⟩

/-- Concrete non-monotone oracle program deciding the oracle complement `langCompl A`. -/
def negOracleProg : OracleBoolProg := .bNot (.query .id)

/-- `negOracleProg` decides `langCompl A` for EVERY oracle `A`. -/
theorem evalB_negOracleProg (A : Oracle) (x : Word) :
    evalB A negOracleProg x = langCompl A x := rfl

/-- **Sharpness Contrast 3 (`bls85_monotone_cannot_negate_oracle`):**
Monotone positive oracle access strictly forbids uniform oracle complementation:
1. No `QualMonotoneQuery` deterministic program `p` can decide `langCompl A` uniformly across
   oracles `A` (even on a single fixed input `x`),
2. No `NDetOracleMachine` with `QualMonotoneQuery M.verifier` can decide `langCompl A` uniformly
   across oracles `A`,
3. No monotone `QueryTree` `t` can compute `!A q` uniformly across oracles `A`,
4. Contrasting sharply with general non-monotone `P^A`, where `negOracleProg` decides `langCompl A`
   for every oracle `A` and `P^A = co-P^A` (`∀ A L, InPRel A L ↔ InPRel A (langCompl L)`). -/
theorem bls85_monotone_cannot_negate_oracle :
    (∀ x : Word, ¬∃ p : OracleBoolProg, QualMonotoneQuery p ∧
      ∀ A : Oracle, evalB A p x = langCompl A x) ∧
    (∀ x : Word, ¬∃ M : NDetOracleMachine, QualMonotoneQuery M.verifier ∧
      ∀ A : Oracle, M.accepts A x = langCompl A x) ∧
    (∀ q : Word, ¬∃ t : QueryTree, t.IsMonotone ∧ ∀ A : Oracle, t.eval A = !A q) ∧
    (∀ A : Oracle, InPRel A (langCompl A)) ∧
    (∀ A : Oracle, ∀ L : Lang, InPRel A L ↔ InPRel A (langCompl L)) := by
  refine ⟨?_, ?_, ?_, fun A => ⟨negOracleProg, evalB_negOracleProg A⟩, fun A L =>
    ⟨inPRel_compl, fun h => by simpa using inPRel_compl h⟩⟩
  · intro x ⟨p, hmono, hdec⟩
    have h0 : evalB emptyOracle p x = true := by rw [hdec emptyOracle]; rfl
    have h1 : evalB fullOracle p x = true := hmono emptyOracle fullOracle (emptyOracle_sub _) x h0
    have h1' : evalB fullOracle p x = false := by rw [hdec fullOracle]; rfl
    rw [h1] at h1'
    cases h1'
  · intro x ⟨M, hmono, hdec⟩
    have h0 : M.accepts emptyOracle x = true := by rw [hdec emptyOracle]; rfl
    have h1 : M.accepts fullOracle x = true :=
      ndet_accepts_mono_of_qualMonotone hmono (emptyOracle_sub _) x h0
    have h1' : M.accepts fullOracle x = false := by rw [hdec fullOracle]; rfl
    rw [h1] at h1'
    cases h1'
  · intro q ⟨t, hmono, hdec⟩
    have h0 : t.eval emptyOracle = true := by rw [hdec emptyOracle]; rfl
    have h1 : t.eval fullOracle = true := hmono emptyOracle fullOracle (emptyOracle_sub _) h0
    have h1' : t.eval fullOracle = false := by rw [hdec fullOracle]; rfl
    rw [h1] at h1'
    cases h1'

/-! ## Section 4: Concrete `decide`-Checked Executable Witnesses -/

/-- Concrete finite 4-bit oracle accepting only `[true, false, true, false]` and `[false, true]`. -/
def witnessOracle4 (w : Word) : Bool :=
  (w == [true, false, true, false]) || (w == [false, true])

/-- Concrete deterministic program querying `x` and `tail x` and combining their oracle answers. -/
def witnessPoolProg : OracleBoolProg :=
  .bOr (.query .id) (.query (.tail .id))

/-- **Executable Witness 1 (`decide`):** Deterministic query-pool evaluation trace over the 4-bit
oracle `witnessOracle4`, checking exact `evalB`, query traces `queriesB`, and `poolLookupList`
agreement on `[true, false, true, false]` (accepting via first query), `[true, false, true]`
(accepting via tail query `[false, true]`), and `[false, false, false]` (rejecting). -/
theorem bls85_witness_det_pool_4bit :
    let x₁ : Word := [true, false, true, false]
    let x₂ : Word := [true, false, true]
    let x₃ : Word := [false, false, false]
    let pool : List Word := [x₁, x₁.tail, x₂, x₂.tail, x₃, x₃.tail]
    let ansBits : Word := pool.map witnessOracle4
    evalB witnessOracle4 witnessPoolProg x₁ = true ∧
    queriesB witnessOracle4 witnessPoolProg x₁ = [x₁, x₁.tail] ∧
    ((queriesB witnessOracle4 witnessPoolProg x₁).all fun q =>
      poolLookupList pool ansBits q == witnessOracle4 q) = true ∧
    evalB witnessOracle4 witnessPoolProg x₂ = true ∧
    queriesB witnessOracle4 witnessPoolProg x₂ = [x₂, x₂.tail] ∧
    ((queriesB witnessOracle4 witnessPoolProg x₂).all fun q =>
      poolLookupList pool ansBits q == witnessOracle4 q) = true ∧
    evalB witnessOracle4 witnessPoolProg x₃ = false ∧
    ((queriesB witnessOracle4 witnessPoolProg x₃).all fun q =>
      poolLookupList pool ansBits q == witnessOracle4 q) = true := by
  decide

/-- Concrete lower oracle on 2-bit words: accepts only `[false, true]`. -/
def witnessOracleLo (w : Word) : Bool := w == [false, true]

/-- Concrete upper oracle on 2-bit words extending `witnessOracleLo`: accepts `[false, true]` and
`[true, true]`. -/
def witnessOracleHi (w : Word) : Bool := (w == [false, true]) || (w == [true, true])

/-- Syntactically positive (`IsPositiveB`) program querying `x` and `[true, true]`. -/
def witnessPosProg : OracleBoolProg :=
  .bAnd (.query .id) (.query (.const [true, true]))

/-- **Executable Witness 2 (`decide`):** Monotone positive oracle monotonicity check
`witnessOracleLo ⊆ witnessOracleHi` on all length-2 words: `witnessPosProg` is syntactically
positive (`IsPositiveB = true`) and transitions monotonically `false → true` on `[false, true]`,
whereas non-monotone `negOracleProg` flips `true → false` on `[true, true]`. -/
theorem bls85_witness_monotone_vs_negation :
    IsPositiveB witnessPosProg = true ∧
    ((wordsOfLen 2).all fun w => (!witnessOracleLo w) || witnessOracleHi w) = true ∧
    evalB witnessOracleLo witnessPosProg [false, true] = false ∧
    evalB witnessOracleHi witnessPosProg [false, true] = true ∧
    evalB witnessOracleLo negOracleProg [true, true] = true ∧
    evalB witnessOracleHi negOracleProg [true, true] = false := by
  decide

/-- Concrete depth-2 adaptive `QueryTree` over 3-bit words querying `[false, false, false]` first,
then branching adaptively to either `[true, true, true]` or `[false, true, false]`. -/
def witnessAdaptiveTree : QueryTree :=
  .query [false, false, false]
    (.query [false, true, false] (.leaf false) (.leaf true))
    (.query [true, true, true] (.leaf false) (.leaf true))

/-- Concrete 3-bit oracle matching `[false, false, false]` and `[true, true, true]`. -/
def witnessOracle3 (w : Word) : Bool :=
  (w == [false, false, false]) || (w == [true, true, true])

/-- **Executable Witness 3 (`decide`):** Finite adaptive `QueryTree` evaluation vs full support on
3-bit inputs (`|wordsOfLen 3| = 8`): active path queries strictly undercut `allQueries` (`2 < 3`)
and agree on `eval` under the restricted oracle answering only the active path. -/
theorem bls85_witness_querytree_vs_adaptive_3bit :
    (wordsOfLen 3).length = 8 ∧
    witnessAdaptiveTree.depth = 2 ∧
    witnessAdaptiveTree.eval witnessOracle3 = true ∧
    witnessAdaptiveTree.pathQueries witnessOracle3 =
      [[false, false, false], [true, true, true]] ∧
    (witnessAdaptiveTree.pathQueries witnessOracle3).length <
      witnessAdaptiveTree.allQueries.length ∧
    witnessAdaptiveTree.eval (fun w => w == [false, false, false] || w == [true, true, true]) =
      witnessAdaptiveTree.eval witnessOracle3 := by
  decide

/-- Concrete deterministic program probing two fixed length-2 words `[false, false]` and
`[false, true]`. -/
def witnessProbeLen2 : OracleBoolProg :=
  .bOr (.query (.const [false, false])) (.query (.const [false, true]))

/-- **Executable Witness 4 (`decide`):** Explicit finite Baker–Gill–Solovay diagonalization step
on length-2 binary words (`|wordsOfLen 2| = 4`): `witnessProbeLen2` queries only `2 < 4` words on
`[false, false]` under `emptyOracle`, leaving `findFreshWord 2` to pick `z = [true, false]`; adding
`z` to the oracle preserves `evalB = false` while flipping `sepLang` from `false` to `true`. -/
theorem bls85_witness_finite_bgs_diag_len2 :
    let x : Word := [false, false]
    let qs : List Word := queriesB emptyOracle witnessProbeLen2 x
    let z : Word := [true, false]
    let diagO : Oracle := fun w => w == z
    (wordsOfLen 2).length = 4 ∧
    qs.length = 2 ∧
    findFreshWord 2 qs = some z ∧
    evalB emptyOracle witnessProbeLen2 x = false ∧
    evalB diagO witnessProbeLen2 x = false ∧
    sepLang emptyOracle x = false ∧
    sepLang diagO x = true := by
  decide

/-- Concrete tally oracle accepting only `1^1` and `1^3`. -/
def witnessTallyOracle (w : Word) : Bool :=
  (w == [true]) || (w == [true, true, true])

/-- **Executable Witness 5 (`decide`):** Tally-pool lookup soundness across ALL words of length
`≤ 3` (`|wordsUpTo 3| = 15`), verifying that the 4-element `tallyPool 3` answers every tally and
non-tally query of length `≤ 3` identically to `witnessTallyOracle`. -/
theorem bls85_witness_tally_pool_lookup :
    (tallyPool 3).length = 4 ∧
    (wordsUpTo 3).length = 15 ∧
    ((wordsUpTo 3).all fun q =>
      poolLookupList (tallyPool 3) ((tallyPool 3).map witnessTallyOracle) q ==
        witnessTallyOracle q) = true := by
  decide

end PNP.BLS85
