/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovMatrixMeasureCore
import PNP.RazborovLinearBarrierTheorem
import PNP.RazborovMonotoneMatrixRankLB
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis
import PNP.MonotoneKWAndRazborovBarrier
import PNP.MonotoneVsNonMonotoneGapAtlas

/-!
# Grand Matrix-Rank & Classical Circuit Lower-Bound Barriers Atlas

This module packages all three pillars of Alexander A. Razborov's matrix-rank lower-bound
framework and universal `O(n)` barrier (*Combinatorica* **10**(1):81–93, 1990,
`doi:10.1007/bf02122698`; *Boolean Function Complexity*, LMS Lecture Note Series 169,
pp. 76–83, 1992) together with the repository's published complexity-barrier modules into a
single verified atlas:

1. **Pillar 1 (`RazborovMatrixMeasurePackage` — `PNP.RazborovMatrixMeasureCore`):**
   - Exact zero-overhead De Morgan compilation (`GeneralFormula.toDeMorgan`),
   - Formula-induced Karchmer–Wigderson disjoint rectangle partitions (`formula_kw_partition`,
     `monoFormula_kw_partition`),
   - Characteristic-free matrix-rank submodularity (`razborov_matrix_rank_submodular`) over
     every field `F`,
   - General and monotone formal complexity measure bounds (`formalMeasure_le_leafSize`,
     `monoFormalMeasure_le_leafSize`), Razborov's matrix-rank formula lower bounds
     (`razborov_matrix_rank_lb`, `razborov_monotone_matrix_rank_lb`), and Razborov's monotone
     span-program rank-1 cover lower bound (`razborov_monotone_span_cover_lb`).

2. **Pillar 2 (`RazborovLinearBarrierPackage` — `PNP.RazborovLinearBarrierTheorem`):**
   - Universal submodular `O(n)` barrier (`razborov_submodular_linear_barrier`,
     `razborov_submodular_le_4n`, `razborov_symmetric_submodular_le_2n`),
   - Razborov's 1990 all-field matrix-rank barrier (`razborov_1990_matrix_rank_sum_barrier`,
     `razborov_1990_matrix_rank_barrier`, `razborov_1990_matrix_rank_barrier_rat`):
     `A.rank ≤ 4 * n * maxLitRank A πU πV` over **every** field `F` and for **every** Boolean
     function `f`,
   - Constant-factor tightness on `parityFn n` (`razborov_barrier_tight_parity_2n`:
     `A.rank = 2 * n` with `maxLitRank = 1` for every `n ≥ 5` over every field `F`),
   - Khrapchenko's (1971) quadratic lower bound on parity (`khrapchenko_formula_lb`,
     `khrapchenko_parity_quad_lb`) and its exact escape mechanism
     (`khrapchenko_not_submodular`: `¬IsSubmodularMeasure khrapchenkoMeasure` for `n ≥ 5`).

3. **Pillar 3 (`RazborovMonotoneEscapePackage` — `PNP.RazborovMonotoneMatrixRankLB`):**
   - Gál's covering-to-monotone-function compiler (`CoverSystem.monoFn`),
   - Explicit tensor-complement matrix family `escapeMat F d r = I_{2^d} ⊗ (J_{2^d} - I_{2^d})^{⊗ r}`
     with `maxPosLitRank ≤ 1` and `2^d * (2^d - 1)^r ≤ rank_F(escapeMat F d r)` over every field
     `F`,
   - Concrete defeat of Razborov's `4n` ceiling (`monotone_escapes_razborov_4n_barrier_concrete`
     at `d = 6, r = 1`, `N = 844`, `rank ≥ 4032 > 4 * 844`),
   - Unconditional super-polynomial monotone formula and monotone span-program lower bounds over
     every field `F` (`monotone_superpoly_formula_lb_via_matrix_rank`,
     `monotone_superpoly_span_cover_lb`),
   - Direct negated-literal blowup dichotomy (`monotone_escape_forces_negated_literal_blowup`):
     on the exact same matrix where every positive literal has rank `≤ 1`, some negated literal
     necessarily has super-polynomial rank `> C * (N + 2) ^ k`.

4. **Four Classical Circuit & Complexity Barriers (`FourClassicalBarriersContextPackage`):**
   - **Relativization** (Baker–Gill–Solovay collapse `bstar` and separation `sepOracle`),
   - **Algebrization** (Aaronson–Wigderson bidirectional algebraic collapse and separation,
     `DISJ_n` algebraic query lower bound, and `AND_n`/`OR_n` polynomial degree walls),
   - **Natural Proofs** (Razborov–Rudich barrier against any secure `PRFEnsemble` plus
     anti-large and non-extensional escape routes),
   - **Razborov's Matrix-Rank Barrier** (all-field `4n` ceiling for submodular/matrix-rank
     measures on general De Morgan formulas, contrasted with both Khrapchenko's non-submodular
     `n²` escape and the monotone super-polynomial escape),
   - Together with the monotone-vs-non-monotone exponential gap atlas
     (`MonotoneKWAndRazborovBarrier`, `MonotoneVsNonMonotoneGapAtlas`).

## Honest Scope Notes
- Unrelativized `P vs NP` and super-polynomial general circuit or De Morgan formula lower bounds
  remain completely open; this atlas proves barrier theorems, escape mechanisms, and monotone
  lower bounds without claiming any resolution of `P vs NP`.
- Razborov's `4n` ceiling applies to all submodular formal complexity measures (and hence every
  matrix-rank measure `g ↦ (funcMat A πU πV g).rank` over every field `F`) on general formulas
  over `{∧, ∨, ¬}`. It does **not** obstruct non-submodular measures (as witnessed by
  Khrapchenko's `n²` parity bound) or monotone-only measures where negated literals are absent
  (as witnessed by the super-polynomial monotone formula and span-program lower bounds).
- The super-polynomial monotone escape uses Gál's covering-to-monotone-function compiler on the
  explicit tensor family `I_{2^d} ⊗ (J_{2^d} - I_{2^d})^{⊗ d}` (`N = 2^{O(d log d)}` vs.
  `rank ≥ 2^{d²}`), establishing `N^{Ω(log N / log log N)}` monotone formula and span-program
  lower bounds over every field `F`; it does not formalize Razborov's specific `st-Connectivity`
  or bipartite-matching graph instantiation.
- The main grand atlas (`razborov_matrix_rank_barrier_grand_atlas`) requires zero extra axioms
  beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). The optional
  extended synthesis (`razborov_matrix_rank_barrier_grand_atlas_with_peano_context`) additionally
  bundles the Peano-consistency non-extensional counterexample theorems from
  `PNP.GrandBarrierSynthesis` and `PNP.AlgebrizationBarrier` under
  `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MatrixRankBarrierAtlas

open PNP.FiniteSearch (Assignment)
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.OracleTapeMachine (evalCode)
open PNP.SelfReduciblePSPACE (bstarQBF qbfOracleSatBool)
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RazborovMatrixMeasureCore
open PNP.RazborovLinearBarrierTheorem
open PNP.RazborovMonotoneMatrixRankLB
open PNP.NaturalProofsBarrier
open PNP.AlgebrizationBarrier
open PNP.GrandBarrierSynthesis
open PNP.MonotoneVsNonMonotoneGapAtlas

/-! ## Section 1: Pillar 1 — Matrix-Rank Lower-Bound Method & Submodularity -/

/-- **Pillar 1 Package (`RazborovMatrixMeasurePackage`):**
Bundles De Morgan formula compilation, formula-induced Karchmer–Wigderson rectangle partitions,
characteristic-free matrix-rank submodularity, formal complexity measure lower bounds, Razborov's
general and monotone matrix-rank formula lower bounds, and the monotone span-program cover lower
bound over every field `F`. -/
structure RazborovMatrixMeasurePackage : Prop where
  -- Zero-overhead compilation of arbitrary `{const, var, not, and, or}` formulas to De Morgan form.
  toDeMorgan_exact :
    ∀ {n : Nat} (φ : GeneralFormula n),
      (∀ x : Assignment n, φ.toDeMorgan.eval x = φ.eval x) ∧
      φ.toDeMorgan.leafSize = φ.leafSize
  -- General De Morgan formula induces a disjoint KW literal-rectangle partition of size `≤ leafSize`.
  general_kw_partition :
    ∀ {n : Nat} {U V : Type} (πU : U → Assignment n) (πV : V → Assignment n)
      {f : Assignment n → Bool} (φ : DeMorganFormula n),
      ComputesDeMorgan φ f → (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
      ∃ P : DisjointRectPartition (KWRect.full U V),
        P.pieces.length ≤ φ.leafSize ∧
        ∀ Q ∈ P.pieces, ∃ i pos, Q.SubRect (litRect πU πV i pos)
  -- Monotone formula induces a disjoint KW positive-literal rectangle partition of size `≤ leafSize`.
  monotone_kw_partition :
    ∀ {n : Nat} {U V : Type} (πU : U → Assignment n) (πV : V → Assignment n)
      {f : Assignment n → Bool} (φ : MonoFormula n),
      ComputesMonoFormula φ f → (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
      ∃ P : DisjointRectPartition (KWRect.full U V),
        P.pieces.length ≤ monoLeafSize φ ∧
        ∀ Q ∈ P.pieces, ∃ i, Q.SubRect (posLitRect πU πV i)
  -- Matrix-rank submodularity holds unconditionally over every field `F`.
  matrix_rank_submodular :
    ∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
      (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n),
      IsSubmodularMeasure (fun g => (funcMat A πU πV g).rank)
  -- General formal complexity measure lower bound on `DeMorganFormula`.
  formal_measure_lb :
    ∀ {n M : Nat} {μ : (Assignment n → Bool) → Nat},
      IsFormalMeasure μ M →
      ∀ {f : Assignment n → Bool} (φ : DeMorganFormula n),
        ComputesDeMorgan φ f → μ f ≤ φ.leafSize * M
  -- Monotone formal complexity measure lower bound on `MonoFormula`.
  mono_formal_measure_lb :
    ∀ {n M : Nat} {μ : (Assignment n → Bool) → Nat},
      IsMonoFormalMeasure μ M →
      ∀ {f : Assignment n → Bool} (φ : MonoFormula n),
        ComputesMonoFormula φ f → μ f ≤ monoLeafSize φ * M
  -- Razborov's general matrix-rank formula lower bound over every field `F`.
  matrix_rank_formula_lb :
    ∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
      (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
      {f : Assignment n → Bool} (φ : DeMorganFormula n),
      ComputesDeMorgan φ f → (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
      A.rank ≤ φ.leafSize * maxLitRank A πU πV
  -- Razborov's monotone matrix-rank formula lower bound over every field `F`.
  monotone_matrix_rank_formula_lb :
    ∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
      (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
      {f : Assignment n → Bool} (φ : MonoFormula n),
      ComputesMonoFormula φ f → (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
      A.rank ≤ monoLeafSize φ * maxPosLitRank A πU πV
  -- Razborov's monotone span-program cover lower bound over every field `F`.
  monotone_span_cover_lb :
    ∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
      (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
      (C : MonoSpanCover F πU πV),
      A.rank ≤ C.size * maxPosLitRank A πU πV

/-- Pillar 1 holds unconditionally. -/
theorem razborov_matrix_measure_package : RazborovMatrixMeasurePackage where
  toDeMorgan_exact := fun φ => ⟨fun x => φ.eval_toDeMorgan x, φ.leafSize_toDeMorgan⟩
  general_kw_partition := fun {_ _ _} πU πV {_} φ hφ hU hV => formula_kw_partition πU πV φ hφ hU hV
  monotone_kw_partition := fun {_ _ _} πU πV {_} φ hφ hU hV => monoFormula_kw_partition πU πV φ hφ hU hV
  matrix_rank_submodular := fun _ _ {_ _ _} _ _ A πU πV => razborov_matrix_rank_submodular A πU πV
  formal_measure_lb := fun {_ _ _} hμ {_} φ hφ => formalMeasure_le_leafSize hμ φ hφ
  mono_formal_measure_lb := fun {_ _ _} hμ {_} φ hφ => monoFormalMeasure_le_leafSize hμ φ hφ
  matrix_rank_formula_lb := fun _ _ {_ _ _} _ _ A πU πV {_} φ hφ hU hV =>
    razborov_matrix_rank_lb A πU πV φ hφ hU hV
  monotone_matrix_rank_formula_lb := fun _ _ {_ _ _} _ _ A πU πV {_} φ hφ hU hV =>
    razborov_monotone_matrix_rank_lb A πU πV φ hφ hU hV
  monotone_span_cover_lb := fun _ _ {_ _ _} _ _ A πU πV C =>
    razborov_monotone_span_cover_lb A πU πV C

/-! ## Section 2: Pillar 2 — Razborov's `O(n)` Barrier, Tightness, & Khrapchenko Contrast -/

/-- **Pillar 2 Package (`RazborovLinearBarrierPackage`):**
Bundles Razborov's unconditional `O(n)` barrier for all submodular formal complexity measures
and all matrix-rank measures over every field `F`, exact `2n` tightness on `parityFn n`, and
Khrapchenko's `Ω(n²)` parity lower bound with its non-submodularity witness. -/
structure RazborovLinearBarrierPackage : Prop where
  -- Universal submodular sum barrier (`μ f + μ ¬f + μ 0 + μ 1 ≤ 2 ∑ (μ x_i + μ ¬x_i)`).
  submodular_sum_barrier :
    ∀ {n : Nat}, 1 ≤ n → ∀ {μ : (Assignment n → Bool) → Nat},
      IsSubmodularMeasure μ → ∀ f : Assignment n → Bool,
      μ f + μ (notFn f) + μ (constFalseFn n) + μ (constTrueFn n) ≤
        2 * ∑ i : Fin n, (μ (litFn i true) + μ (litFn i false))
  -- Universal `4n` ceiling for arbitrary submodular measures and `2n` for negation-symmetric ones.
  submodular_4n_and_2n_ceiling :
    ∀ {n M : Nat} {μ : (Assignment n → Bool) → Nat},
      IsSubmodularMeasure μ → μ (constFalseFn n) = 0 → μ (constTrueFn n) = 0 →
      (∀ (i : Fin n) (pos : Bool), μ (litFn i pos) ≤ M) →
      ∀ f : Assignment n → Bool,
        μ f ≤ 4 * n * M ∧ (μ (notFn f) = μ f → μ f ≤ 2 * n * M)
  -- Razborov's 1990 all-field matrix-rank `4n` barrier (both `Nat` and rational `ℚ` forms).
  matrix_rank_4n_barrier :
    ∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
      (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
      {f : Assignment n → Bool},
      (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
      A.rank ≤ 4 * n * maxLitRank A πU πV ∧
      (0 < maxLitRank A πU πV → (A.rank : ℚ) / (maxLitRank A πU πV : ℚ) ≤ 4 * (n : ℚ))
  -- Exact `2n` tightness of Razborov's barrier on `parityFn n` (`n ≥ 5`) over every field `F`.
  barrier_tight_parity_2n :
    ∀ (F : Type) [Field F] {n : Nat}, 5 ≤ n →
      let A : Matrix (Fin n × Bool) (Fin n × Bool) F := 1
      Function.Injective (parityTight2U (n := n)) ∧
      Function.Injective (parityTight2V (n := n)) ∧
      (∀ p, parityFn n (parityTight2U p) = true) ∧
      (∀ p, parityFn n (parityTight2V p) = false) ∧
      A.rank = 2 * n ∧
      maxLitRank A parityTight2U parityTight2V = 1
  -- Khrapchenko's quadratic formula lower bound `n² ≤ φ.leafSize` for `parityFn n`.
  khrapchenko_parity_quad :
    ∀ {n : Nat} (φ : DeMorganFormula n), ComputesDeMorgan φ (parityFn n) → n ^ 2 ≤ φ.leafSize
  -- Khrapchenko's measure evaluates to `≤ 1` on literals, `n²` on parity, and fails submodularity.
  khrapchenko_escapes_via_non_submodularity :
    (∀ {n : Nat} (i : Fin n) (pos : Bool), khrapchenkoMeasure (litFn i pos) ≤ 1) ∧
    (∀ {n : Nat}, 1 ≤ n → khrapchenkoMeasure (parityFn n) = n ^ 2) ∧
    (∀ {n : Nat}, 5 ≤ n → ¬IsSubmodularMeasure (khrapchenkoMeasure (n := n)))

/-- Pillar 2 holds unconditionally. -/
theorem razborov_linear_barrier_package : RazborovLinearBarrierPackage where
  submodular_sum_barrier := fun {_} hn {_} hμ f => razborov_submodular_linear_barrier hn hμ f
  submodular_4n_and_2n_ceiling := fun hμ h0 h1 hlit f =>
    ⟨razborov_submodular_le_4n hμ h0 h1 hlit f,
     fun hsym => razborov_symmetric_submodular_le_2n hμ h0 h1 hlit f hsym⟩
  matrix_rank_4n_barrier := fun _ _ {_ _ _} _ _ A πU πV {_} hU hV =>
    ⟨razborov_1990_matrix_rank_barrier A πU πV hU hV,
     fun hpos => razborov_1990_matrix_rank_barrier_rat A πU πV hU hV hpos⟩
  barrier_tight_parity_2n := fun F _ {_} hn => razborov_barrier_tight_parity_2n F hn
  khrapchenko_parity_quad := fun φ hφ => khrapchenko_parity_quad_lb φ hφ
  khrapchenko_escapes_via_non_submodularity :=
    ⟨fun i pos => khrapchenkoMeasure_lit_le_one i pos,
     fun hn => khrapchenkoMeasure_parity hn,
     fun hn => khrapchenko_not_submodular hn⟩

/-! ## Section 3: Pillar 3 — Monotone Super-Polynomial Escape & Negated-Literal Blowup -/

/-- **Pillar 3 Package (`RazborovMonotoneEscapePackage`):**
Bundles the explicit characteristic-free matrix-rank separation on `escapeMat F d r`, the concrete
`d = 6, r = 1` defeat of Razborov's `4n` ceiling (`N = 844`, `rank ≥ 4032`), the unconditional
super-polynomial monotone formula and monotone span-program lower bounds over every field `F`,
and the negated-literal blowup dichotomy. -/
structure RazborovMonotoneEscapePackage : Prop where
  -- Characteristic-free positive-literal ceiling `≤ 1` and global rank `≥ 2^d * (2^d - 1)^r`.
  escapeMat_rank_vs_posLit :
    ∀ (F : Type) [Field F] {d : Nat}, 1 ≤ d → ∀ r : Nat,
      IsMonotoneFn (monoEscapeFn d r) ∧
      maxPosLitRank (escapeMat F d r) (escapeCoverSystem d r).rowAssign
        (escapeCoverSystem d r).colAssign ≤ 1 ∧
      2 ^ d * (2 ^ d - 1) ^ r ≤ (escapeMat F d r).rank
  -- Concrete defeat of `4 * N` at `d = 6, r = 1` (`N = 844`, `rank ≥ 4032 > 4 * 844`).
  concrete_4n_escape :
    ∀ (F : Type) [Field F],
      IsMonotoneFn (monoEscapeFn 6 1) ∧
      escapeVarCount 6 1 = 844 ∧
      maxPosLitRank (escapeMat F 6 1) (escapeCoverSystem 6 1).rowAssign
        (escapeCoverSystem 6 1).colAssign ≤ 1 ∧
      4 * escapeVarCount 6 1 < (escapeMat F 6 1).rank ∧
      ∀ φ : MonoFormula (escapeVarCount 6 1), ComputesMonoFormula φ (monoEscapeFn 6 1) →
        4 * escapeVarCount 6 1 < monoLeafSize φ
  -- Super-polynomial monotone formula lower bound over every field `F`.
  superpoly_monotone_formula_lb :
    ∀ (F : Type) [Field F] (C k : Nat),
      let d := 2 ^ (C + k + 6)
      let N := escapeVarCount d d
      IsMonotoneFn (monoEscapeFn d d) ∧
      maxPosLitRank (escapeMat F d d) (escapeCoverSystem d d).rowAssign
        (escapeCoverSystem d d).colAssign ≤ 1 ∧
      C * (N + 2) ^ k < (escapeMat F d d).rank ∧
      ∀ φ : MonoFormula N, ComputesMonoFormula φ (monoEscapeFn d d) →
        C * (N + 2) ^ k < monoLeafSize φ
  -- Super-polynomial monotone span-program rank-1 cover lower bound over every field `F`.
  superpoly_monotone_span_cover_lb :
    ∀ (F : Type) [Field F] (C k : Nat),
      let d := 2 ^ (C + k + 6)
      ∀ S : MonoSpanCover F (escapeCoverSystem d d).rowAssign (escapeCoverSystem d d).colAssign,
        C * (escapeVarCount d d + 2) ^ k < S.size
  -- Negated-literal blowup dichotomy: all positive literals `≤ 1`, yet some negated literal `> C*(N+2)^k`.
  negated_literal_blowup :
    ∀ (F : Type) [Field F] (C k : Nat),
      let d := 2 ^ ((4 * C + 4) + (k + 1) + 6)
      let N := escapeVarCount d d
      let A := escapeMat F d d
      let πU := (escapeCoverSystem d d).rowAssign
      let πV := (escapeCoverSystem d d).colAssign
      (∀ e : Fin N, (funcMat A πU πV (litFn e true)).rank ≤ 1) ∧
      (∃ e : Fin N, C * (N + 2) ^ k < (funcMat A πU πV (litFn e false)).rank)

/-- Pillar 3 holds unconditionally. -/
theorem razborov_monotone_escape_package : RazborovMonotoneEscapePackage where
  escapeMat_rank_vs_posLit := fun F _ {_} hd r =>
    ⟨monoEscapeFn_monotone _ r, escapeMat_maxPosLitRank_le_one F _ r, escapeMat_rank_ge F hd r⟩
  concrete_4n_escape := fun F _ => monotone_escapes_razborov_4n_barrier_concrete F
  superpoly_monotone_formula_lb := fun F _ C k =>
    monotone_superpoly_formula_lb_via_matrix_rank F C k
  superpoly_monotone_span_cover_lb := fun F _ C k => monotone_superpoly_span_cover_lb F C k
  negated_literal_blowup := fun F _ C k => monotone_escape_forces_negated_literal_blowup F C k

/-! ## Section 4: Unification With Relativization, Algebrization, Natural Proofs, & Monotone Gaps -/

/-- **Published Complexity Barriers & Monotone Gap Context (`FourClassicalBarriersContextPackage`):**
Unites the repository's three published P-vs-NP barriers (Baker–Gill–Solovay Relativization,
Aaronson–Wigderson Algebrization, and Razborov–Rudich Natural Proofs) with the monotone circuit,
Karchmer–Wigderson, and monotone-vs-non-monotone exponential gap atlases. -/
structure FourClassicalBarriersContextPackage : Prop where
  -- Baker–Gill–Solovay Relativization: collapse `bstar`, separation `sepOracle`, and no uniform solver.
  relativization_barrier :
    (∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
      PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
    (PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      (∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA A L →
        PNP.OracleComplexityClasses.InPA A L) →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.OracleCircuit.Sat A x))
  -- Razborov–Rudich Natural Proofs barrier plus anti-large and non-extensional evasion witnesses.
  natural_proofs_barrier :
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) ∧
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : List Bool) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T))
  -- Aaronson–Wigderson bidirectional Algebrization barrier (`NP^A ⊆ P^{\tilde{A}}`, `NP^B ⊈ P^{\tilde{B}}`,
  -- `DISJ_n` query lower bound, and degree-`n` polynomial walls for `AND_n`/`OR_n`).
  algebrization_barrier :
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
        PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA (algExtOracle bstarQBF) (qbfOracleSatBool bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
            (PNP.CircuitClosureOracle.satBool sepOracle)) ∧
      (PNP.OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ PNP.OracleComplexityClasses.InPA sepOracle
            (PNP.CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    (∀ {p n d : Nat}, 1 ≤ p → ∀ (T : AlgQueryTree (n + 1) p), T.depth ≤ d →
      (∀ X Y, T.eval (mleExt p (pairOracle X Y)) = disjPred X Y) → 2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PolyTower p n),
      ((∀ b, P.eval (boolVec p b) = boolToZMod p (andBool b)) ∨
       (∀ b, P.eval (boolVec p b) = boolToZMod p (orBool b))) → n ≤ P.totalDeg)
  -- Monotone `CLIQUE`, Karchmer–Wigderson depth, `DAGRes` interpolation, & `PARITY` barrier.
  monotone_kw_and_razborov :
    (∀ (α : Type) [DecidableEq α] (ℓ p : Nat), 1 ≤ p →
      ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * (p - 1) ^ ℓ < F.card →
        ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core) ∧
    (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ C : MonotoneCircuit (n * n), ComputesClique n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ (n : Nat) (_ : 0 < n) (f : Assignment n → Bool) (d : Nat),
      (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
      (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x)) ∧
    (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (t - 1) ≤ π.size) ∧
    (∀ m : Nat, 2 ≤ m →
      (parityInterpCircuit m).size = 4 * m ∧
      (∀ x, (parityInterpCircuit m).eval x = parityFn m x) ∧
      ∀ C : MonotoneCircuit m,
        2 ^ (m - 2) ≤ (Finset.univ.filter (fun x => C.eval x ≠ parityFn m x)).card)
  -- Full Alon–Boppana & Tardos monotone-vs-non-monotone exponential gap atlas (`mP ⊊ P/poly`).
  monotone_vs_nonmonotone_gap : MonotoneVsNonMonotoneGapGrandAtlas

/-- All published barrier context components hold unconditionally. -/
theorem four_classical_barriers_context_package : FourClassicalBarriersContextPackage where
  relativization_barrier := three_barriers_p_vs_np_synthesis.1
  natural_proofs_barrier := three_barriers_p_vs_np_synthesis.2.1
  algebrization_barrier := algebrization_prevents_p_eq_np_and_p_neq_np
  monotone_kw_and_razborov := monotone_kw_razborov_barrier_synthesis
  monotone_vs_nonmonotone_gap := monotone_vs_nonmonotone_gap_grand_atlas

/-! ## Section 5: Grand Matrix-Rank & Four-Barrier Atlas Capstone -/

/-- **Grand Matrix-Rank Barrier Atlas (`RazborovMatrixRankBarrierGrandAtlas`):**
Unites all three pillars of Razborov's 1990 matrix-rank lower-bound method and barrier with the
published complexity-barrier context (Relativization, Algebrization, Natural Proofs, and
Monotone-vs-Non-Monotone exponential gaps). -/
structure RazborovMatrixRankBarrierGrandAtlas : Prop where
  -- Pillar 1: Matrix-rank lower-bound framework, KW partitions, submodularity, & span covers.
  matrixMeasure : RazborovMatrixMeasurePackage
  -- Pillar 2: Universal submodular & all-field matrix-rank `O(n)` barrier, `2n` tightness, & Khrapchenko.
  linearBarrier : RazborovLinearBarrierPackage
  -- Pillar 3: Super-polynomial all-field monotone escape & negated-literal blowup dichotomy.
  monotoneEscape : RazborovMonotoneEscapePackage
  -- Context: Relativization, Algebrization, Natural Proofs, & Monotone-vs-Non-Monotone gaps.
  classicalBarriers : FourClassicalBarriersContextPackage

/-- **Grand Matrix-Rank Barrier Atlas Theorem (`razborov_matrix_rank_barrier_grand_atlas`):**
All four packages of `RazborovMatrixRankBarrierGrandAtlas` hold unconditionally (standard Lean
axioms only). -/
theorem razborov_matrix_rank_barrier_grand_atlas : RazborovMatrixRankBarrierGrandAtlas where
  matrixMeasure := razborov_matrix_measure_package
  linearBarrier := razborov_linear_barrier_package
  monotoneEscape := razborov_monotone_escape_package
  classicalBarriers := four_classical_barriers_context_package

/-- **Extended Peano-Context Grand Synthesis
(`razborov_matrix_rank_barrier_grand_atlas_with_peano_context`):**
Combines `razborov_matrix_rank_barrier_grand_atlas` with the Peano-consistency non-extensional
counterexamples and four-barrier escape synthesis from `PNP.GrandBarrierSynthesis` and
`PNP.AlgebrizationBarrier`. -/
theorem razborov_matrix_rank_barrier_grand_atlas_with_peano_context
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    RazborovMatrixRankBarrierGrandAtlas ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨razborov_matrix_rank_barrier_grand_atlas,
   ⟨three_barriers_with_nonextensional_counterexample.2.1,
    three_barriers_with_nonextensional_counterexample.2.2.1,
    three_barriers_with_nonextensional_counterexample.2.2.2.1,
    three_barriers_with_nonextensional_counterexample.2.2.2.2⟩,
   four_barrier_and_escape_route_synthesis.2.2.2.1⟩

/-- **Headline Matrix-Rank Barrier & Escape Summary
(`razborov_matrix_rank_barrier_headline_summary`):**
Self-contained one-theorem summary directly exposing:
1. Razborov's all-field matrix-rank lower bound for general and monotone formulas;
2. Razborov's 1990 universal all-field `4n` barrier for general formulas and `2n` parity tightness;
3. Khrapchenko's `n²` parity lower bound and its escape via non-submodularity (`n ≥ 5`);
4. The super-polynomial all-field monotone formula and span-program escape together with the
   forced negated-literal rank blowup;
5. Coexistence with Relativization, Algebrization, Natural Proofs, and the `mP ⊊ P/poly` gap. -/
theorem razborov_matrix_rank_barrier_headline_summary :
    -- (1) All-field matrix-rank formula lower bounds (general & monotone)
    ((∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
        (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
        {f : Assignment n → Bool} (φ : DeMorganFormula n),
        ComputesDeMorgan φ f → (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
        A.rank ≤ φ.leafSize * maxLitRank A πU πV) ∧
     (∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
        (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
        {f : Assignment n → Bool} (φ : MonoFormula n),
        ComputesMonoFormula φ f → (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
        A.rank ≤ monoLeafSize φ * maxPosLitRank A πU πV)) ∧
    -- (2) All-field `4n` non-monotone matrix-rank barrier & `2n` tightness on `parityFn n`
    ((∀ (F : Type) [Field F] {n : Nat} {U V : Type} [Fintype U] [Fintype V]
        (A : Matrix U V F) (πU : U → Assignment n) (πV : V → Assignment n)
        {f : Assignment n → Bool},
        (∀ u, f (πU u) = true) → (∀ v, f (πV v) = false) →
        A.rank ≤ 4 * n * maxLitRank A πU πV) ∧
     (∀ (F : Type) [Field F] {n : Nat}, 5 ≤ n →
        let A : Matrix (Fin n × Bool) (Fin n × Bool) F := 1
        A.rank = 2 * n ∧ maxLitRank A parityTight2U parityTight2V = 1)) ∧
    -- (3) Khrapchenko `n²` parity lower bound & non-submodularity escape
    ((∀ {n : Nat} (φ : DeMorganFormula n),
        ComputesDeMorgan φ (parityFn n) → n ^ 2 ≤ φ.leafSize) ∧
     (∀ {n : Nat}, 5 ≤ n → ¬IsSubmodularMeasure (khrapchenkoMeasure (n := n)))) ∧
    -- (4) All-field super-polynomial monotone escape & negated-literal blowup dichotomy
    ((∀ (F : Type) [Field F] (C k : Nat),
        let d := 2 ^ (C + k + 6)
        let N := escapeVarCount d d
        (∀ φ : MonoFormula N, ComputesMonoFormula φ (monoEscapeFn d d) →
          C * (N + 2) ^ k < monoLeafSize φ) ∧
        (∀ S : MonoSpanCover F (escapeCoverSystem d d).rowAssign
            (escapeCoverSystem d d).colAssign,
          C * (N + 2) ^ k < S.size)) ∧
     (∀ (F : Type) [Field F] (C k : Nat),
        let d := 2 ^ ((4 * C + 4) + (k + 1) + 6)
        let N := escapeVarCount d d
        let A := escapeMat F d d
        let πU := (escapeCoverSystem d d).rowAssign
        let πV := (escapeCoverSystem d d).colAssign
        (∀ e : Fin N, (funcMat A πU πV (litFn e true)).rank ≤ 1) ∧
        (∃ e : Fin N, C * (N + 2) ^ k < (funcMat A πU πV (litFn e false)).rank))) ∧
    -- (5) Classical barriers (Relativization, Algebrization, Natural Proofs) & `mP ⊊ P/poly`
    FourClassicalBarriersContextPackage :=
  ⟨⟨fun _ _ {_ _ _} _ _ A πU πV {_} φ hφ hU hV => razborov_matrix_rank_lb A πU πV φ hφ hU hV,
    fun _ _ {_ _ _} _ _ A πU πV {_} φ hφ hU hV =>
      razborov_monotone_matrix_rank_lb A πU πV φ hφ hU hV⟩,
   ⟨fun _ _ {_ _ _} _ _ A πU πV {_} hU hV => razborov_1990_matrix_rank_barrier A πU πV hU hV,
    fun F _ {_} hn =>
      let h := razborov_barrier_tight_parity_2n F hn
      ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩,
   ⟨fun φ hφ => khrapchenko_parity_quad_lb φ hφ,
    fun hn => khrapchenko_not_submodular hn⟩,
   ⟨fun F _ C k =>
      ⟨(monotone_superpoly_formula_lb_via_matrix_rank F C k).2.2.2,
       monotone_superpoly_span_cover_lb F C k⟩,
    fun F _ C k => monotone_escape_forces_negated_literal_blowup F C k⟩,
   four_classical_barriers_context_package⟩

end PNP.MatrixRankBarrierAtlas
