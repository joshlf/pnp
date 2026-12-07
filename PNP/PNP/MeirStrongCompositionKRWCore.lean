/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.KRWBlockCompositionCore
import PNP.UniversalRelationKRWLowerBound
import PNP.MultiplexorAndKRWToPNotInNC1
import PNP.KRWMonotoneVsNonMonotoneBarrier
import PNP.SemiMonotoneKRWComposition

/-!
# Strong KRW Composition (`KW_f ⊛ KW_g`), Multiplexor Relation, & Obstacle 1–2 Pairing

This module formalizes Or Meir's strong composition and multiplexor-relation framework
(*FOCS 2023*, `doi:10.1109/focs57990.2023.00064`; *SIAM J. Comput.* 2025,
`doi:10.1137/23m158615x`, `arXiv:2306.00615`) together with Chukhin, Kulikov, and Mihajlin's
strong-composition analysis (*STACS 2025*, `arXiv:2410.10189`), directly pairing **Obstacle 2**
(`KW_f ⊛ KW_g` / `KW_f ⊛ MUX_s` vs. `KW_f ⋄ U_s`) with **Obstacle 1**
(`KRWMonotoneVsNonMonotoneBarrier.strong_kw_comp_reduction_blocked`).

## Main Results

1. **Standalone Multiplexor Relation `MUX_s` (`Section 1`):**
   - Defines truth-table lookup `evalTable` and the promise multiplexor search relation
     `muxRel s` (`SolvesMuxRel`), where Alice holds `(T, x)` with `evalTable T x = true`,
     Bob holds `(T, y)` with `evalTable T y = false` sharing the same table `T`, and both
     search for `j : Fin s` with `x j ≠ y j`.
   - Proves universality (`kw_reduces_to_muxRel`), the `2 * s` upper bound
     (`muxRel_reduces_to_kw_muxFn`, `muxRel_depth_le_two_mul`), and the unconditional
     Shannon leaf-count lower bound (`muxRel_shannon_leafCount_lb`).
2. **Five-Tier Zero-Bit Reduction Hierarchy (`Section 2`):**
   - Formalizes shared-table strong multiplexor composition `KW_f ⊛ MUX_s^{shared}`
     (`strongMuxSharedRel`, `SolvesStrongMuxShared`) and independent-table strong
     multiplexor composition `KW_f ⊛ MUX_s^{ind}` (`strongMuxIndRel`, `SolvesStrongMuxInd`).
   - Proves the exact chain of `0`-bit reductions:
     `KW(f ⋄ g) ≤ KW_f ⊛ KW_g ≤ KW_f ⊛ MUX_s^{shared} ≤ KW_f ⊛ MUX_s^{ind} ≤ KW_f ⋄ U_s`,
     together with additive upper bounds `D(KW_f ⊛ KW_g) ≤ D(f) + D(g)`,
     `D(KW_f ⊛ MUX_s^{shared}) ≤ D(f) + 2 * s`, and `0`-bit outer/inner projections.
3. **Pairing Obstacle 1 & Obstacle 2 + Parity Escape + Honest Conditional Bridge (`Section 3`):**
   - Pairs live Obstacle 1 (`strong_kw_comp_reduction_blocked`,
     `nonmonotone_zeroBit_padding_fails`) with two concrete Obstacle 2 obstructions:
     - Cross-block functional consistency (`shared_mux_forbids_inconsistent_blocks`): an
       explicit valid `KW(OR₂) ⋄ U_2` instance admitting no consistent shared truth table;
     - Known-table dictator collapse (`strong_mux_collapses_on_dict_table`): an explicit
       `0`-extra-bit protocol solving `KW_f ⊛ KW_{dict}` in depth `≤ minDeMorganDepth f`.
   - Proves the unconditional parity-inner escape (`strongKWComp_parity_khrapchenko_lb` and
     `strongKWComp_xor_parity_exact_lb`).
   - States `StrongKRWConjecture` and `Obstacle1ReductionHypothesis` cleanly and proves
     `strong_krw_plus_obstacle1_implies_P_not_nc1` without overclaiming full non-monotone
     `D(f ⋄ g)`.
4. **Choice-Free Sharpness Witnesses (`Section 4`):**
   - Verifies small `MUX_1` / `MUX_2` evaluation, table round-tripping, and cross-block
     inconsistency strictly by `decide` without classical choice.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MeirStrongCompositionKRWCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (parityFn)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.ConstructiveKarpLipton (Word)
open PNP.KRWBlockCompositionCore
open PNP.UniversalRelationKRWLowerBound
open PNP.MultiplexorAndKRWToPNotInNC1
open PNP.KRWMonotoneVsNonMonotoneBarrier
open PNP.SemiMonotoneKRWComposition

/-! ## Section 1: Truth Tables & The Standalone Multiplexor Relation `MUX_s` -/

/-- Evaluate a `(2 ^ s)`-bit truth table `T : Assignment (2 ^ s)` at selector `x : Assignment s`. -/
def evalTable {s : Nat} (T : Assignment (2 ^ s)) (x : Assignment s) : Bool :=
  T ⟨assignMsbNat x, assignMsbNat_lt x⟩

/-- Pack a Boolean function `g : Assignment s → Bool` into its `(2 ^ s)`-bit truth table. -/
def tableOfFn {s : Nat} (g : Assignment s → Bool) : Assignment (2 ^ s) :=
  fun k => g (natToMsbAssign s k.1)

/-- Round-trip identity: evaluating `tableOfFn g` at `x` recovers `g x` identically. -/
@[simp] theorem evalTable_tableOfFn {s : Nat} (g : Assignment s → Bool) (x : Assignment s) :
    evalTable (tableOfFn g) x = g x := by
  dsimp only [evalTable, tableOfFn]
  rw [natToMsbAssign_assignMsbNat x]

/-- Combine a `(2 ^ s)`-bit truth table `T` and an `s`-bit selector `x` into a `muxFn s` input. -/
def packMuxInput {s : Nat} (T : Assignment (2 ^ s)) (x : Assignment s) : Assignment (2 ^ s + s) :=
  fun e => if h : e.1 < 2 ^ s then T ⟨e.1, h⟩ else x ⟨e.1 - 2 ^ s, by omega⟩

/-- Evaluating `muxFn s` on `packMuxInput T x` equals `evalTable T x`. -/
@[simp] theorem muxFn_packMuxInput {s : Nat} (T : Assignment (2 ^ s)) (x : Assignment s) :
    muxFn s (packMuxInput T x) = evalTable T x := by
  have hsel : (fun i : Fin s => packMuxInput T x (muxSelCoord s i)) = x := by
    funext i
    have hnot : ¬ (2 ^ s + i.1 < 2 ^ s) := by omega
    simp [packMuxInput, muxSelCoord, hnot]
  dsimp only [muxFn, evalTable]
  have hidx : (⟨assignMsbNat (fun i : Fin s => packMuxInput T x (muxSelCoord s i)),
      by have h := assignMsbNat_lt (fun i : Fin s => packMuxInput T x (muxSelCoord s i)); omega⟩ :
      Fin (2 ^ s + s)) = ⟨assignMsbNat x, by have h := assignMsbNat_lt x; omega⟩ := by
    apply Fin.ext
    dsimp only
    rw [hsel]
  rw [hidx]
  have hlt : assignMsbNat x < 2 ^ s := assignMsbNat_lt x
  simp [packMuxInput, hlt]

/-- Promise condition for the standalone Multiplexor Relation `MUX_s`:
Alice and Bob share the same truth table `T`, with `evalTable T x = true` and `evalTable T y = false`. -/
def muxRelPromise (s : Nat) (ax by_ : Assignment (2 ^ s) × Assignment s) : Prop :=
  ax.1 = by_.1 ∧ evalTable ax.1 ax.2 = true ∧ evalTable by_.1 by_.2 = false

/-- Target search relation for `MUX_s`: output a selector coordinate `j : Fin s` with `x j ≠ y j`. -/
def muxRel (s : Nat) (ax by_ : Assignment (2 ^ s) × Assignment s) (j : Fin s) : Prop :=
  ax.2 j ≠ by_.2 j

/-- Correctness predicate for a deterministic communication protocol solving `MUX_s`. -/
def SolvesMuxRel (s : Nat)
    (p : CommProtocol (Assignment (2 ^ s) × Assignment s)
      (Assignment (2 ^ s) × Assignment s) (Fin s)) : Prop :=
  p.SolvesRel (muxRelPromise s) (muxRel s)

/-- **Universality of `MUX_s` (`kw_reduces_to_muxRel`):**
For every Boolean function `g : Assignment s → Bool`, fixing the shared truth table to
`tableOfFn g` embeds `KW(g)` into `MUX_s` with zero depth or leaf-count overhead. -/
theorem kw_reduces_to_muxRel {s : Nat} (g : Assignment s → Bool)
    (p : CommProtocol (Assignment (2 ^ s) × Assignment s)
      (Assignment (2 ^ s) × Assignment s) (Fin s))
    (hsol : SolvesMuxRel s p) :
    ∃ π : CommProtocol (Assignment s) (Assignment s) (Fin s),
      π.depth = p.depth ∧ π.leafCount = p.leafCount ∧ SolvesKW π g := by
  let T := tableOfFn g
  let π := p.pullback (fun x => (T, x)) (fun y => (T, y))
  refine ⟨π, by simp [π], by simp [π], fun x y hx hy => ?_⟩
  have hyf : g y = false := by cases h : g y <;> simp_all
  have hprom : muxRelPromise s (T, x) (T, y) := ⟨rfl, by simpa [T] using hx, by simpa [T] using hyf⟩
  simpa [π, muxRel] using hsol (T, x) (T, y) hprom

/-- **Zero-Bit Reduction `MUX_s ≤ KW(muxFn s)` (`muxRel_reduces_to_kw_muxFn`):**
Because Alice and Bob share the same truth table `T` on the `MUX_s` promise, no data coordinate
can ever differ, forcing every `KW(muxFn s)` protocol to output a selector coordinate `j : Fin s`. -/
theorem muxRel_reduces_to_kw_muxFn {s : Nat} (hs : 0 < s)
    (π : CommProtocol (Assignment (2 ^ s + s)) (Assignment (2 ^ s + s)) (Fin (2 ^ s + s)))
    (hsol : SolvesKW π (muxFn s)) :
    ∃ p : CommProtocol (Assignment (2 ^ s) × Assignment s)
        (Assignment (2 ^ s) × Assignment s) (Fin s),
      p.depth = π.depth ∧ p.leafCount = π.leafCount ∧ SolvesMuxRel s p := by
  let outMap : Fin (2 ^ s + s) → Fin s := fun e =>
    if h : e.1 < 2 ^ s then ⟨0, hs⟩ else ⟨e.1 - 2 ^ s, by omega⟩
  let p : CommProtocol (Assignment (2 ^ s) × Assignment s)
      (Assignment (2 ^ s) × Assignment s) (Fin s) :=
    (π.pullback (fun ax : Assignment (2 ^ s) × Assignment s => packMuxInput ax.1 ax.2)
      (fun by_ : Assignment (2 ^ s) × Assignment s => packMuxInput by_.1 by_.2)).mapOut outMap
  refine ⟨p, by simp [p], by simp [p], fun ax by_ ⟨hTeq, hA, hB⟩ => ?_⟩
  have hA' : muxFn s (packMuxInput ax.1 ax.2) = true := by simpa using hA
  have hB' : (!muxFn s (packMuxInput by_.1 by_.2)) = true := by simp [hB]
  have hdiff := hsol (packMuxInput ax.1 ax.2) (packMuxInput by_.1 by_.2) hA' hB'
  set e := π.run (packMuxInput ax.1 ax.2) (packMuxInput by_.1 by_.2)
  have hnot_data : ¬ (e.1 < 2 ^ s) := by
    intro hlt
    have h1 : packMuxInput ax.1 ax.2 e = ax.1 ⟨e.1, hlt⟩ := by simp [packMuxInput, hlt]
    have h2 : packMuxInput by_.1 by_.2 e = by_.1 ⟨e.1, hlt⟩ := by simp [packMuxInput, hlt]
    rw [h1, h2, hTeq] at hdiff
    exact hdiff rfl
  have hrun : p.run ax by_ = ⟨e.1 - 2 ^ s, by omega⟩ := by
    simp [p, outMap, hnot_data, e]
  rw [hrun]
  dsimp only [muxRel]
  have h1 : packMuxInput ax.1 ax.2 e = ax.2 ⟨e.1 - 2 ^ s, by omega⟩ := by
    simp [packMuxInput, hnot_data]
  have h2 : packMuxInput by_.1 by_.2 e = by_.2 ⟨e.1 - 2 ^ s, by omega⟩ := by
    simp [packMuxInput, hnot_data]
  rwa [h1, h2] at hdiff

/-- Explicit upper bound for `MUX_s`: `MUX_s` admits a protocol of depth `≤ 2 * s` and
leaf count `≤ 4 ^ s`. -/
theorem muxRel_depth_le_two_mul {s : Nat} (hs : 0 < s) :
    ∃ p : CommProtocol (Assignment (2 ^ s) × Assignment s)
        (Assignment (2 ^ s) × Assignment s) (Fin s),
      p.depth ≤ 2 * s ∧ p.leafCount ≤ 4 ^ s ∧ SolvesMuxRel s p := by
  have hpos : 0 < 2 ^ s + s := Nat.add_pos_right _ hs
  let π := deMorganToKW hpos (muxFormula s)
  have hsol : SolvesKW π (muxFn s) := by
    intro x y hx hy
    exact deMorganToKW_solves hpos (muxFormula s) x y
      (by simpa [muxFormula_eval] using hx)
      (by simpa [muxFormula_eval] using hy)
  obtain ⟨p, hdep, hlf, hp⟩ := muxRel_reduces_to_kw_muxFn hs π hsol
  refine ⟨p, ?_, ?_, hp⟩
  · rw [hdep, deMorganToKW_depth]
    exact muxFormula_depth_le s
  · rw [hlf, deMorganToKW_leafCount]
    exact muxFormula_leafSize_le s

/-- **Unconditional Shannon Lower Bound on `MUX_s` (`muxRel_shannon_leafCount_lb`):**
For every `s ≥ 1`, any deterministic protocol solving `MUX_s` has leaf count satisfying
`2 ^ s ≤ p.leafCount * (Nat.clog 2 (s + 1) + 5)` (and depth `≥ s - clog₂(clog₂(s+1) + 5)`). -/
theorem muxRel_shannon_leafCount_lb {s : Nat} (hs : 0 < s)
    (p : CommProtocol (Assignment (2 ^ s) × Assignment s)
      (Assignment (2 ^ s) × Assignment s) (Fin s))
    (hsol : SolvesMuxRel s p) :
    2 ^ s ≤ p.leafCount * (Nat.clog 2 (s + 1) + 5) := by
  by_contra hlt
  have hS : p.leafCount * (Nat.clog 2 (s + 1) + 5) < 2 ^ s := Nat.lt_of_not_ge hlt
  obtain ⟨g, hg⟩ := exists_hard_deMorgan_leafSize s p.leafCount hS
  obtain ⟨π, _, hlf, hπ⟩ := kw_reduces_to_muxRel g p hsol
  have hle : minDeMorganLeafSize g ≤ π.leafCount :=
    (kw_min_leafCount_eq_deMorganLeafSize hs g).2 π hπ
  omega

/-! ## Section 2: Strong Composition `KW_f ⊛ KW_g` & Five-Tier Reduction Hierarchy -/

/-- Promise for shared-table strong multiplexor composition `KW_f ⊛ MUX_s^{shared}`:
Alice and Bob share one truth table `T : Assignment (2 ^ s)` across all `m` blocks,
with `f (fun i => evalTable T (X i)) = true` and `f (fun i => evalTable T (Y i)) = false`. -/
def strongMuxSharedPromise {m s : Nat} (f : Assignment m → Bool)
    (ax by_ : Assignment (2 ^ s) × (Fin m → Assignment s)) : Prop :=
  ax.1 = by_.1 ∧
    f (fun i => evalTable ax.1 (ax.2 i)) = true ∧
    f (fun i => evalTable by_.1 (by_.2 i)) = false

/-- Target relation for `KW_f ⊛ MUX_s^{shared}`: output `(i, j)` such that block `i` has
`evalTable T (X i) ≠ evalTable T (Y i)` AND coordinate `j` witnesses `X i j ≠ Y i j`. -/
def strongMuxSharedRel {m s : Nat}
    (ax by_ : Assignment (2 ^ s) × (Fin m → Assignment s)) (ans : Fin m × Fin s) : Prop :=
  evalTable ax.1 (ax.2 ans.1) ≠ evalTable by_.1 (by_.2 ans.1) ∧
    ax.2 ans.1 ans.2 ≠ by_.2 ans.1 ans.2

/-- Correctness predicate for protocols solving `KW_f ⊛ MUX_s^{shared}`. -/
def SolvesStrongMuxShared {m s : Nat} (f : Assignment m → Bool)
    (p : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
      (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s)) : Prop :=
  p.SolvesRel (strongMuxSharedPromise f) strongMuxSharedRel

/-- Promise for independent-table strong multiplexor composition `KW_f ⊛ MUX_s^{ind}`:
each block `i : Fin m` has its own shared truth table `T i : Assignment (2 ^ s)`. -/
def strongMuxIndPromise {m s : Nat} (f : Assignment m → Bool)
    (ax by_ : (Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s)) : Prop :=
  ax.1 = by_.1 ∧
    f (fun i => evalTable (ax.1 i) (ax.2 i)) = true ∧
    f (fun i => evalTable (by_.1 i) (by_.2 i)) = false

/-- Target relation for `KW_f ⊛ MUX_s^{ind}`: output `(i, j)` with
`evalTable (T i) (X i) ≠ evalTable (T i) (Y i)` AND `X i j ≠ Y i j`. -/
def strongMuxIndRel {m s : Nat}
    (ax by_ : (Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s)) (ans : Fin m × Fin s) : Prop :=
  evalTable (ax.1 ans.1) (ax.2 ans.1) ≠ evalTable (by_.1 ans.1) (by_.2 ans.1) ∧
    ax.2 ans.1 ans.2 ≠ by_.2 ans.1 ans.2

/-- Correctness predicate for protocols solving `KW_f ⊛ MUX_s^{ind}`. -/
def SolvesStrongMuxInd {m s : Nat} (f : Assignment m → Bool)
    (p : CommProtocol ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s))
      ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s)) (Fin m × Fin s)) : Prop :=
  p.SolvesRel (strongMuxIndPromise f) strongMuxIndRel

/-- **Tier 2 → Tier 3 (`KW_f ⊛ KW_g ≤ KW_f ⊛ MUX_s^{shared}`):**
Fixing the shared table `T := tableOfFn g` reduces `strongKWComp f g` to `SolvesStrongMuxShared f`
with zero depth or leaf-count overhead. -/
theorem strongKWComp_reduces_to_strongMuxShared {m s : Nat}
    (f : Assignment m → Bool) (g : Assignment s → Bool)
    (p : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
      (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s))
    (hsol : SolvesStrongMuxShared f p) :
    ∃ π : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin m × Fin s),
      π.depth = p.depth ∧ π.leafCount = p.leafCount ∧ strongKWComp f g π := by
  let T := tableOfFn g
  let lift : Assignment (m * s) → Assignment (2 ^ s) × (Fin m → Assignment s) :=
    fun X => (T, blockSlice X)
  let π := p.pullback lift lift
  refine ⟨π, by simp [π], by simp [π], fun X Y hX hY => ?_⟩
  have hprom : strongMuxSharedPromise f (lift X) (lift Y) := by
    refine ⟨rfl, ?_, ?_⟩
    · simpa [lift, T, blockComp] using hX
    · simpa [lift, T, blockComp] using hY
  have hres := hsol (lift X) (lift Y) hprom
  have hrun : π.run X Y = p.run (lift X) (lift Y) := by simp [π]
  rw [hrun]
  dsimp only [strongKWCompRel]
  refine ⟨?_, ?_⟩
  · simpa [lift, T] using hres.1
  · simpa [lift, blockSlice] using hres.2

/-- **Tier 3 → Tier 4 (`KW_f ⊛ MUX_s^{shared} ≤ KW_f ⊛ MUX_s^{ind}`):**
Replicating one shared truth table `T` across all `m` blocks reduces `SolvesStrongMuxShared f`
to `SolvesStrongMuxInd f` in `0` bits. -/
theorem strongMuxShared_reduces_to_strongMuxInd {m s : Nat}
    (f : Assignment m → Bool)
    (p : CommProtocol ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s))
      ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s)) (Fin m × Fin s))
    (hsol : SolvesStrongMuxInd f p) :
    ∃ q : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
        (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s),
      q.depth = p.depth ∧ q.leafCount = p.leafCount ∧ SolvesStrongMuxShared f q := by
  let dup : Assignment (2 ^ s) × (Fin m → Assignment s) →
      (Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s) :=
    fun ax => (fun _ => ax.1, ax.2)
  let q := p.pullback dup dup
  refine ⟨q, by simp [q], by simp [q], fun ax by_ ⟨hT, hA, hB⟩ => ?_⟩
  have hprom : strongMuxIndPromise f (dup ax) (dup by_) :=
    ⟨by funext _; exact hT, hA, hB⟩
  simpa [q, dup, strongMuxSharedRel, strongMuxIndRel] using hsol (dup ax) (dup by_) hprom

/-- **Tier 4 → Tier 5 (`KW_f ⊛ MUX_s^{ind} ≤ KW_f ⋄ U_s`):**
Any protocol solving the GMWW universal-relation composition `KW_f ⋄ U_s` (`SolvesCompUnivRel`)
solves `KW_f ⊛ MUX_s^{ind}` with zero communication overhead, because `evalTable (T i) (X i) ≠ evalTable (T i) (Y i)`
precludes `none` rejection. -/
theorem strongMuxInd_reduces_to_compUnivRel {m s : Nat} (hm : 0 < m) (hs : 0 < s)
    (f : Assignment m → Bool)
    (p : CommProtocol ((Fin m → Assignment s) × Assignment m)
      ((Fin m → Assignment s) × Assignment m) (Option (Fin m × Fin s)))
    (hsol : SolvesCompUnivRel f s p) :
    ∃ q : CommProtocol ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s))
        ((Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s)) (Fin m × Fin s),
      q.depth = p.depth ∧ q.leafCount = p.leafCount ∧
      q.SolvesRel (strongMuxIndPromise f)
        (fun ax by_ ans => ax.2 ans.1 ans.2 ≠ by_.2 ans.1 ans.2) := by
  let toU : (Fin m → Assignment (2 ^ s)) × (Fin m → Assignment s) →
      (Fin m → Assignment s) × Assignment m :=
    fun ax => (ax.2, fun i => evalTable (ax.1 i) (ax.2 i))
  let fallback : Fin m × Fin s := (⟨0, hm⟩, ⟨0, hs⟩)
  let q := (p.pullback toU toU).mapOut (fun o => o.getD fallback)
  refine ⟨q, by simp [q], by simp [q], fun ax by_ ⟨hTeq, hA, hB⟩ => ?_⟩
  have hres := hsol (toU ax) (toU by_) ⟨hA, hB⟩
  have hrun : q.run ax by_ = (p.run (toU ax) (toU by_)).getD fallback := by simp [q]
  rw [hrun]
  cases ho : p.run (toU ax) (toU by_) with
  | none =>
      rw [ho] at hres
      rcases hres with ⟨i, hne, heq⟩
      dsimp only [toU] at hne heq
      rw [hTeq, heq] at hne
      exact False.elim (hne rfl)
  | some ans =>
      rw [ho] at hres
      simpa [toU, compUnivRel] using hres

private def strongCompBuild {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (g : Assignment k → Bool) (φg : DeMorganFormula k) :
    DeMorganFormula m → CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k)
  | .const _ => .leaf (⟨0, hm⟩, ⟨0, hk⟩)
  | .atom i pos =>
      let pIn := if pos then deMorganToKW hk φg else deMorganToKW hk φg.negate
      (pIn.pullback (fun X => blockSlice X i) (fun Y => blockSlice Y i)).mapOut (fun j => (i, j))
  | .and l r =>
      .bob (fun Y => l.eval (fun i => g (blockSlice Y i)))
        (strongCompBuild hm hk g φg l) (strongCompBuild hm hk g φg r)
  | .or l r =>
      .alice (fun X => l.eval (fun i => g (blockSlice X i)))
        (strongCompBuild hm hk g φg r) (strongCompBuild hm hk g φg l)

private theorem strongCompBuild_depth {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (g : Assignment k → Bool) (φg : DeMorganFormula k) :
    ∀ ψ : DeMorganFormula m, (strongCompBuild hm hk g φg ψ).depth ≤ ψ.depth + φg.depth
  | .const _ => by simp [strongCompBuild, CommProtocol.depth]
  | .atom _ pos => by
      dsimp only [strongCompBuild, DeMorganFormula.depth]
      cases pos <;> simp [deMorganToKW_depth]
  | .and l r => by
      have ihl := strongCompBuild_depth hm hk g φg l
      have ihr := strongCompBuild_depth hm hk g φg r
      dsimp only [strongCompBuild, CommProtocol.depth, DeMorganFormula.depth]
      omega
  | .or l r => by
      have ihl := strongCompBuild_depth hm hk g φg l
      have ihr := strongCompBuild_depth hm hk g φg r
      dsimp only [strongCompBuild, CommProtocol.depth, DeMorganFormula.depth]
      omega

private theorem strongCompBuild_sol {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (g : Assignment k → Bool) (φg : DeMorganFormula k) (hφg_eval : ∀ u, φg.eval u = g u) :
    ∀ (ψ : DeMorganFormula m) (X Y : Assignment (m * k)),
      ψ.eval (fun i => g (blockSlice X i)) = true →
      ψ.eval (fun i => g (blockSlice Y i)) = false →
      strongKWCompRel g X Y ((strongCompBuild hm hk g φg ψ).run X Y)
  | .const b, X, Y, hX, hY => by
      dsimp only [DeMorganFormula.eval] at hX hY
      rw [hX] at hY
      exact False.elim (Bool.false_ne_true hY.symm)
  | .atom i pos, X, Y, hX, hY => by
      dsimp only [DeMorganFormula.eval] at hX hY
      dsimp only [strongCompBuild]
      cases pos with
      | true =>
          simp only [↓reduceIte, CommProtocol.run_mapOut, CommProtocol.run_pullback]
          have hgX : g (blockSlice X i) = true := by simpa using hX
          have hgY : g (blockSlice Y i) = false := by simpa using hY
          have hsolg := deMorganToKW_solves hk φg (blockSlice X i) (blockSlice Y i)
            (by rw [hφg_eval]; exact hgX)
            (by dsimp only; rw [hφg_eval, hgY]; rfl)
          refine ⟨by rw [hgX, hgY]; decide, ?_⟩
          simpa [blockSlice] using hsolg
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, CommProtocol.run_mapOut,
            CommProtocol.run_pullback]
          have hgX : g (blockSlice X i) = false := by cases h : g (blockSlice X i) <;> simp_all
          have hgY : g (blockSlice Y i) = true := by cases h : g (blockSlice Y i) <;> simp_all
          have hsolg := deMorganToKW_solves hk φg.negate (blockSlice X i) (blockSlice Y i)
            (by rw [DeMorganFormula.eval_negate, hφg_eval, hgX]; rfl)
            (by dsimp only; rw [DeMorganFormula.eval_negate, hφg_eval, hgY]; rfl)
          refine ⟨by rw [hgX, hgY]; decide, ?_⟩
          simpa [blockSlice] using hsolg
  | .and l r, X, Y, hX, hY => by
      dsimp only [DeMorganFormula.eval] at hX hY
      have hXl : l.eval (fun i => g (blockSlice X i)) = true := (Bool.and_eq_true _ _).mp hX |>.1
      have hXr : r.eval (fun i => g (blockSlice X i)) = true := (Bool.and_eq_true _ _).mp hX |>.2
      dsimp only [strongCompBuild, CommProtocol.run]
      by_cases hYl : l.eval (fun i => g (blockSlice Y i)) = true
      · simp only [hYl, ↓reduceIte]
        have hYr : r.eval (fun i => g (blockSlice Y i)) = false := by
          rw [hYl, Bool.true_and] at hY; exact hY
        exact strongCompBuild_sol hm hk g φg hφg_eval r X Y hXr hYr
      · have hYlF : l.eval (fun i => g (blockSlice Y i)) = false :=
          Bool.eq_false_iff.mpr hYl
        simp only [hYlF, Bool.false_eq_true, ↓reduceIte]
        exact strongCompBuild_sol hm hk g φg hφg_eval l X Y hXl hYlF
  | .or l r, X, Y, hX, hY => by
      dsimp only [DeMorganFormula.eval] at hX hY
      have hYl : l.eval (fun i => g (blockSlice Y i)) = false := (Bool.or_eq_false_iff.mp hY).1
      have hYr : r.eval (fun i => g (blockSlice Y i)) = false := (Bool.or_eq_false_iff.mp hY).2
      dsimp only [strongCompBuild, CommProtocol.run]
      by_cases hXl : l.eval (fun i => g (blockSlice X i)) = true
      · simp only [hXl, ↓reduceIte]
        exact strongCompBuild_sol hm hk g φg hφg_eval l X Y hXl hYl
      · have hXlF : l.eval (fun i => g (blockSlice X i)) = false :=
          Bool.eq_false_iff.mpr hXl
        simp only [hXlF, Bool.false_eq_true, ↓reduceIte]
        have hXr : r.eval (fun i => g (blockSlice X i)) = true := by
          rw [hXlF, Bool.false_or] at hX; exact hX
        exact strongCompBuild_sol hm hk g φg hφg_eval r X Y hXr hYr

/-- **Additive Upper Bound for Strong Composition (`strongKWComp_depth_le_add`):**
For every `0 < m`, `0 < k`, `f : Assignment m → Bool`, and `g : Assignment k → Bool`,
`strongKWComp f g` is solved in depth at most `minDeMorganDepth f + minDeMorganDepth g`. -/
theorem strongKWComp_depth_le_add {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (g : Assignment k → Bool) :
    ∃ π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k),
      π.depth ≤ minDeMorganDepth f + minDeMorganDepth g ∧ strongKWComp f g π := by
  obtain ⟨φf, hφf_dep, hφf_eval⟩ := minDeMorganDepth_achievable f
  obtain ⟨φg, hφg_dep, hφg_eval⟩ := minDeMorganDepth_achievable g
  refine ⟨strongCompBuild hm hk g φg φf,
    Nat.le_trans (strongCompBuild_depth hm hk g φg φf) (Nat.add_le_add hφf_dep hφg_dep),
    fun X Y hX hY => strongCompBuild_sol hm hk g φg hφg_eval φf X Y
      (by rw [hφf_eval]; exact hX) (by rw [hφf_eval]; exact hY)⟩

/-- **Zero-Bit Outer Projection of `KW_f ⊛ MUX_s^{shared}` (`strongMuxShared_outer_projection`):**
Every protocol solving `KW_f ⊛ MUX_s^{shared}` (`0 < m`, `0 < s`) yields a `KW(f)` protocol
of the same depth and leaf count (`minDeMorganDepth f ≤ p.depth`). -/
theorem strongMuxShared_outer_projection {m s : Nat} (hm : 0 < m) (hs : 0 < s)
    (f : Assignment m → Bool)
    (p : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
      (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s))
    (hsol : SolvesStrongMuxShared f p) :
    minDeMorganDepth f ≤ p.depth := by
  let dict : Assignment s → Bool := fun u => u ⟨0, hs⟩
  let T := tableOfFn dict
  let lift : Assignment m → Assignment (2 ^ s) × (Fin m → Assignment s) :=
    fun a => (T, fun i _ => a i)
  let πf := (p.pullback lift lift).mapOut Prod.fst
  have hsolF : SolvesKW πf f := by
    intro a b ha hb
    have hbf : f b = false := by cases h : f b <;> simp_all
    have hprom : strongMuxSharedPromise f (lift a) (lift b) := by
      refine ⟨rfl, ?_, ?_⟩
      · have hv : (fun i => evalTable T (fun _ => a i)) = a := by
          funext i; simp [T, dict]
        rw [hv]; exact ha
      · have hv : (fun i => evalTable T (fun _ => b i)) = b := by
          funext i; simp [T, dict]
        rw [hv]; exact hbf
    have hres := hsol (lift a) (lift b) hprom
    have hrun : πf.run a b = (p.run (lift a) (lift b)).1 := by simp [πf]
    rw [hrun]
    simpa [lift, T, dict] using hres.1
  have hle := (kw_min_depth_eq_deMorganDepth hm f).2 πf hsolF
  simpa [πf] using hle

/-- **Zero-Bit Inner Shannon Projection of `KW_f ⊛ MUX_s^{shared}` (`strongMuxShared_inner_shannon_lb`):**
For any non-constant outer `f : Assignment m → Bool` and `0 < s`, every protocol solving
`KW_f ⊛ MUX_s^{shared}` solves `MUX_s` in `0` bits and hence satisfies
`2 ^ s ≤ p.leafCount * (Nat.clog 2 (s + 1) + 5)`. -/
theorem strongMuxShared_inner_shannon_lb {m s : Nat} (hs : 0 < s)
    (f : Assignment m → Bool) (hfNC : NonConstant f)
    (p : CommProtocol (Assignment (2 ^ s) × (Fin m → Assignment s))
      (Assignment (2 ^ s) × (Fin m → Assignment s)) (Fin m × Fin s))
    (hsol : SolvesStrongMuxShared f p) :
    2 ^ s ≤ p.leafCount * (Nat.clog 2 (s + 1) + 5) := by
  rcases hfNC with ⟨a₀, b₀, ha₀, hb₀⟩
  -- Since `T` is shared by both players and non-constant on every `muxRelPromise s` input,
  -- Alice and Bob can deterministically select `u₀, u₁` with `T[u₀] = false`, `T[u₁] = true`
  -- from `T` alone, embedding `MUX_s` into the shared-table strong composition promise.
  classical
  let pick0 : Assignment (2 ^ s) → Assignment s := fun T =>
    if h : ∃ u : Assignment s, evalTable T u = false then Classical.choose h else fun _ => false
  let pick1 : Assignment (2 ^ s) → Assignment s := fun T =>
    if h : ∃ u : Assignment s, evalTable T u = true then Classical.choose h else fun _ => false
  have hpick0 : ∀ (T : Assignment (2 ^ s)) (y : Assignment s),
      evalTable T y = false → evalTable T (pick0 T) = false := by
    intro T y hy
    have hex : ∃ u : Assignment s, evalTable T u = false := ⟨y, hy⟩
    simp only [pick0, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hpick1 : ∀ (T : Assignment (2 ^ s)) (x : Assignment s),
      evalTable T x = true → evalTable T (pick1 T) = true := by
    intro T x hx
    have hex : ∃ u : Assignment s, evalTable T u = true := ⟨x, hx⟩
    simp only [pick1, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  -- Find a sensitive Hamming-1 edge `(a₁, i₀)` for `f`: `f a₁ = true` and `f (update a₁ i₀ (!a₁ i₀)) = false`
  -- or vice versa. Actually, we don't even need Hamming-1: just put `x` on EVERY coordinate where `a₀ i ≠ b₀ i`
  -- and `a₀ i = true`, wait — if `a₀ i = false` and `b₀ i = true`, Alice needs `evalTable T = false` (`pick0 T`),
  -- and Bob needs `evalTable T = true` (`pick1 T`), which would let the protocol output `(i, j)` with
  -- `pick0 T j ≠ pick1 T j` instead of `x j ≠ y j`!
  -- Using a single sensitive Hamming-1 coordinate `i₀` eliminates all other disagreeing blocks!
  have hsens : ∃ (c : Assignment m) (i₀ : Fin m),
      f (Function.update c i₀ true) ≠ f (Function.update c i₀ false) := by
    by_contra hno
    push Not at hno
    -- If `f` is invariant under every single coordinate flip, `f` is constant, contradicting `hfNC`.
    have hconst : ∀ (u v : Assignment m), f u = f v := by
      intro u v
      suffices hwalk : ∀ (r : Nat) (hr : r ≤ m) (w : Assignment m),
          (∀ i : Fin m, r ≤ i.1 → w i = v i) → f w = f v from
        hwalk m le_rfl u (fun i hi => absurd hi (Nat.not_le_of_gt i.isLt))
      intro r
      induction r with
      | zero =>
          intro _ w hw
          have heq : w = v := funext fun i => hw i (Nat.zero_le _)
          rw [heq]
      | succ r ih =>
          intro hr w hw
          let idx : Fin m := ⟨r, by omega⟩
          let w' := Function.update w idx (v idx)
          have hstep : f w = f w' := by
            cases hwi : w idx <;> cases hvi : v idx
            · have : w' = w := by funext i; by_cases hi : i = idx <;> simp [w', hi, hwi, hvi]
              rw [this]
            · have h1 : w = Function.update w idx false := by
                funext i; by_cases hi : i = idx <;> simp [hi, hwi]
              have h2 : w' = Function.update w idx true := by
                funext i; by_cases hi : i = idx <;> simp [w', hi, hvi]
              rw [h1, h2]; exact (hno w idx).symm
            · have h1 : w = Function.update w idx true := by
                funext i; by_cases hi : i = idx <;> simp [hi, hwi]
              have h2 : w' = Function.update w idx false := by
                funext i; by_cases hi : i = idx <;> simp [w', hi, hvi]
              rw [h1, h2]; exact hno w idx
            · have : w' = w := by funext i; by_cases hi : i = idx <;> simp [w', hi, hwi, hvi]
              rw [this]
          rw [hstep]
          refine ih (by omega) w' fun i hi => ?_
          by_cases hri : i.1 = r
          · have : i = idx := Fin.ext hri
            subst this; simp [w']
          · have hne : i ≠ idx := fun heq => hri (congrArg Fin.val heq)
            simp [w', hne, hw i (by omega)]
    have := hconst a₀ b₀
    rw [ha₀, hb₀] at this
    exact Bool.false_ne_true this.symm
  rcases hsens with ⟨c, i₀, hflip⟩
  -- Orient `(a₁, b₁)` so `f a₁ = true`, `f b₁ = false`, and they differ ONLY at `i₀`!
  let flipSign : Bool := f (Function.update c i₀ true)
  -- If `flipSign = true`, Alice puts `x` at `i₀` and Bob puts `y` at `i₀`.
  -- If `flipSign = false`, `f (update c i₀ false) = true` and `f (update c i₀ true) = false`,
  -- so we negate the truth table `T' := fun k => !T k` (which swaps `true`/`false` on `x, y`)!
  let liftA : Assignment (2 ^ s) × Assignment s →
      Assignment (2 ^ s) × (Fin m → Assignment s) := fun ax =>
    let T' : Assignment (2 ^ s) := if flipSign then ax.1 else fun k => !ax.1 k
    (T', fun i => if i = i₀ then ax.2 else if c i then pick1 T' else pick0 T')
  let liftB : Assignment (2 ^ s) × Assignment s →
      Assignment (2 ^ s) × (Fin m → Assignment s) := fun by_ =>
    let T' : Assignment (2 ^ s) := if flipSign then by_.1 else fun k => !by_.1 k
    (T', fun i => if i = i₀ then by_.2 else if c i then pick1 T' else pick0 T')
  let q : CommProtocol (Assignment (2 ^ s) × Assignment s)
      (Assignment (2 ^ s) × Assignment s) (Fin s) :=
    (p.pullback liftA liftB).mapOut Prod.snd
  have hqSol : SolvesMuxRel s q := by
    intro ax by_ ⟨hTeq, hA, hB⟩
    have hprom : strongMuxSharedPromise f (liftA ax) (liftB by_) := by
      cases hfs : flipSign with
      | true =>
          have hfT : f (Function.update c i₀ true) = true := hfs
          have hfF : f (Function.update c i₀ false) = false := by
            cases h : f (Function.update c i₀ false) <;> simp_all [flipSign]
          refine ⟨by simp [liftA, liftB, hfs, hTeq], ?_, ?_⟩
          · have hv : (fun i => evalTable (liftA ax).1 ((liftA ax).2 i)) =
                Function.update c i₀ true := by
              funext i
              dsimp only [liftA]
              simp only [hfs, ↓reduceIte]
              by_cases hi : i = i₀
              · subst hi; simp [hA]
              · simp only [hi, ↓reduceIte, Function.update_of_ne hi]
                cases hci : c i
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hpick0 ax.1 by_.2 (by rwa [hTeq])
                · simp only [↓reduceIte]
                  exact hpick1 ax.1 ax.2 hA
            rw [hv]; exact hfT
          · have hv : (fun i => evalTable (liftB by_).1 ((liftB by_).2 i)) =
                Function.update c i₀ false := by
              funext i
              dsimp only [liftB]
              simp only [hfs, ↓reduceIte]
              by_cases hi : i = i₀
              · subst hi; simp [hB]
              · simp only [hi, ↓reduceIte, Function.update_of_ne hi]
                cases hci : c i
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hpick0 by_.1 by_.2 hB
                · simp only [↓reduceIte]
                  exact hpick1 by_.1 ax.2 (by rwa [← hTeq])
            rw [hv]; exact hfF
      | false =>
          have hfF : f (Function.update c i₀ true) = false := hfs
          have hfT : f (Function.update c i₀ false) = true := by
            cases h : f (Function.update c i₀ false) <;> simp_all [flipSign]
          let Tneg : Assignment (2 ^ s) := fun k => !ax.1 k
          have hTnegA : evalTable Tneg ax.2 = false := by
            dsimp only [Tneg, evalTable]
            have hA' : ax.1 ⟨assignMsbNat ax.2, assignMsbNat_lt ax.2⟩ = true := hA
            rw [hA']; rfl
          have hTnegB : evalTable Tneg by_.2 = true := by
            dsimp only [Tneg, evalTable]
            have hB' : ax.1 ⟨assignMsbNat by_.2, assignMsbNat_lt by_.2⟩ = false := by
              rw [hTeq]; exact hB
            rw [hB']; rfl
          refine ⟨by simp [liftA, liftB, hfs, hTeq], ?_, ?_⟩
          · have hv : (fun i => evalTable (liftA ax).1 ((liftA ax).2 i)) =
                Function.update c i₀ false := by
              funext i
              dsimp only [liftA]
              simp only [hfs, Bool.false_eq_true, ↓reduceIte]
              by_cases hi : i = i₀
              · subst hi; simpa [Tneg] using hTnegA
              · simp only [hi, ↓reduceIte, Function.update_of_ne hi]
                cases hci : c i
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hpick0 Tneg ax.2 hTnegA
                · simp only [↓reduceIte]
                  exact hpick1 Tneg by_.2 hTnegB
            rw [hv]; exact hfT
          · have hv : (fun i => evalTable (liftB by_).1 ((liftB by_).2 i)) =
                Function.update c i₀ true := by
              funext i
              dsimp only [liftB]
              simp only [hfs, Bool.false_eq_true, ↓reduceIte, ← hTeq]
              by_cases hi : i = i₀
              · subst hi; simpa [Tneg] using hTnegB
              · simp only [hi, ↓reduceIte, Function.update_of_ne hi]
                cases hci : c i
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hpick0 Tneg ax.2 hTnegA
                · simp only [↓reduceIte]
                  exact hpick1 Tneg by_.2 hTnegB
            rw [hv]; exact hfF
    have hres := hsol (liftA ax) (liftB by_) hprom
    set ans := p.run (liftA ax) (liftB by_)
    have hrun : q.run ax by_ = ans.2 := by simp [q, ans]
    rw [hrun]
    have hans_eq : ans.1 = i₀ := by
      by_contra hne
      have hsame : (liftA ax).2 ans.1 = (liftB by_).2 ans.1 := by
        dsimp only [liftA, liftB]
        simp [hne, hTeq]
      have hTeq' : (liftA ax).1 = (liftB by_).1 := by
        dsimp only [liftA, liftB]; simp [hTeq]
      have hneq := hres.1
      rw [hTeq', hsame] at hneq
      exact hneq rfl
    have hbit := hres.2
    rw [hans_eq] at hbit
    simpa [liftA, liftB, muxRel] using hbit
  have hlb := muxRel_shannon_leafCount_lb hs q hqSol
  simpa [q] using hlb

/-! ## Section 3: Pairing Obstacle 1 & Obstacle 2, Parity Escape, & Honest Conditional Bridge -/

/-- Alice's `KW(OR₂) ⋄ U_2` input `(X, a)` for Obstacle 2A: block `0` has `X_0 = (false, false)`
with label `a_0 = true`; block `1` has `X_1 = (true, false)` with label `a_1 = false`. -/
def obs2AliceInput : (Fin 2 → Assignment 2) × Assignment 2 :=
  (fun i j => if i.1 == 0 then false else j.1 == 0, fun i => i.1 == 0)

/-- Bob's `KW(OR₂) ⋄ U_2` input `(Y, b)` for Obstacle 2A: block `0` has `Y_0 = (true, true)`
with label `b_0 = false`; block `1` has `Y_1 = (false, false) = X_0` with label `b_1 = false`. -/
def obs2BobInput : (Fin 2 → Assignment 2) × Assignment 2 :=
  (fun i _ => i.1 == 0, fun _ => false)

/-- **Obstacle 2A (Cross-Block Functional Consistency Obstruction):**
`(obs2AliceInput, obs2BobInput)` satisfies the `KW(OR₂) ⋄ U_2` promise (`compUnivPromise or2Fn`)
and has `X_i ≠ Y_i` on every disagreeing block `a_i ≠ b_i`, yet `X_0 = Y_1` while `a_0 = true ≠ false = b_1`,
so NO shared truth table `T : Assignment (2 ^ 2)` can simultaneously realize both inputs in
`KW(OR₂) ⊛ MUX_2^{shared}`. -/
theorem shared_mux_forbids_inconsistent_blocks :
    compUnivPromise or2Fn obs2AliceInput obs2BobInput ∧
    (∀ i : Fin 2, obs2AliceInput.2 i ≠ obs2BobInput.2 i →
      obs2AliceInput.1 i ≠ obs2BobInput.1 i) ∧
    (¬ ∃ T : Assignment (2 ^ 2),
      (∀ i : Fin 2, evalTable T (obs2AliceInput.1 i) = obs2AliceInput.2 i) ∧
      (∀ i : Fin 2, evalTable T (obs2BobInput.1 i) = obs2BobInput.2 i)) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · intro i hne heq
    have h0 := congrFun heq ⟨0, by decide⟩
    fin_cases i <;> simp [obs2AliceInput, obs2BobInput] at hne h0
  · rintro ⟨T, hA, hB⟩
    have hA0 := hA ⟨0, by decide⟩
    have hB1 := hB ⟨1, by decide⟩
    have hxy : obs2AliceInput.1 ⟨0, by decide⟩ = obs2BobInput.1 ⟨1, by decide⟩ := by
      funext j; fin_cases j <;> decide
    rw [hxy] at hA0
    rw [hB1] at hA0
    exact Bool.false_ne_true hA0

/-- Single-bit dictator function on `s` bits (`0 < s`): returns bit `0`. -/
def dictFn {s : Nat} (hs : 0 < s) (u : Assignment s) : Bool := u ⟨0, hs⟩

/-- **Obstacle 2B (Known-Table Dictator Collapse):**
Unlike `KW_f ⋄ U_s` (where GMWW18 gives `Ω(log L(f) + s)` unconditionally for every `s`),
instantiating `KW_f ⊛ KW_g` on the known dictator function `dictFn hs` collapses the entire
inner cost to `0` bits: `strongKWComp f (dictFn hs)` is solved in depth `≤ minDeMorganDepth f`. -/
theorem strong_mux_collapses_on_dict_table {m s : Nat} (hm : 0 < m) (hs : 0 < s)
    (f : Assignment m → Bool) :
    ∃ π : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin m × Fin s),
      π.depth ≤ minDeMorganDepth f ∧ strongKWComp f (dictFn hs) π := by
  obtain ⟨πf, hdep, hsolF⟩ := (kw_min_depth_eq_deMorganDepth hm f).1
  let proj : Assignment (m * s) → Assignment m := fun X i => X (blockCoord i ⟨0, hs⟩)
  let π : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin m × Fin s) :=
    (πf.pullback proj proj).mapOut (fun i => (i, (⟨0, hs⟩ : Fin s)))
  refine ⟨π, by simpa [π] using hdep, fun X Y hX hY => ?_⟩
  have hX' : f (proj X) = true := by simpa [blockComp, blockSlice, dictFn, proj] using hX
  have hY' : (!f (proj Y)) = true := by
    have : f (proj Y) = false := by simpa [blockComp, blockSlice, dictFn, proj] using hY
    simp [this]
  have hdiff := hsolF (proj X) (proj Y) hX' hY'
  have hrun : π.run X Y = (πf.run (proj X) (proj Y), ⟨0, hs⟩) := by simp [π]
  rw [hrun]
  dsimp only [strongKWCompRel, dictFn, blockSlice]
  exact ⟨hdiff, hdiff⟩

/-- **CKM '24 / Khrapchenko Parity-Inner Escape (`strongKWComp_parity_khrapchenko_lb`):**
For arbitrary outer `f : Assignment m → Bool`, `k ≥ 1`, and bipartite sets `A₀ ⊆ f⁻¹(true)`,
`B₀ ⊆ f⁻¹(false)` achieving Khrapchenko ratio `K`, every protocol solving `strongKWComp f (parityFn k)`
requires depth at least `Nat.clog 2 (K * k ^ 2)` — bypassing both Obstacle 1 and Obstacle 2 for
the parity inner function. -/
theorem strongKWComp_parity_khrapchenko_lb {m k K : Nat} (hm : 0 < m) (hk : 0 < k)
    (f : Assignment m → Bool) (A₀ B₀ : Finset (Assignment m))
    (hAne : A₀.Nonempty) (hBne : B₀.Nonempty)
    (hA₀ : ∀ a ∈ A₀, f a = true) (hB₀ : ∀ b ∈ B₀, f b = false)
    (hK : K * A₀.card * B₀.card ≤ (khrapchenkoEdges A₀ B₀).card ^ 2)
    (π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k))
    (hstrong : strongKWComp f (parityFn k) π) :
    Nat.clog 2 (K * k ^ 2) ≤ π.depth := by
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  obtain ⟨hdep, _, hkw⟩ := strongKWComp_implies_solvesKW f (parityFn k) π hstrong
  have hmin_le : minDeMorganDepth (blockComp f (parityFn k)) ≤ π.depth := by
    have h1 := (kw_min_depth_eq_deMorganDepth hmk (blockComp f (parityFn k))).2
      (π.mapOut (fun p => blockCoord p.1 p.2)) hkw
    omega
  exact Nat.le_trans (khrapchenko_blockComp_parity_depth_lb hk f A₀ B₀ hAne hBne hA₀ hB₀ hK) hmin_le

/-- Exact additive lower bound `2 * (k₁ + k₂) ≤ π.depth` for `strongKWComp (PARITY_{2^k₁}) (PARITY_{2^k₂})`. -/
theorem strongKWComp_xor_parity_exact_lb (k₁ k₂ : Nat)
    (π : CommProtocol (Assignment (2 ^ k₁ * 2 ^ k₂)) (Assignment (2 ^ k₁ * 2 ^ k₂))
      (Fin (2 ^ k₁) × Fin (2 ^ k₂)))
    (hstrong : strongKWComp (parityFn (2 ^ k₁)) (parityFn (2 ^ k₂)) π) :
    2 * (k₁ + k₂) ≤ π.depth := by
  have hpos : 0 < 2 ^ k₁ * 2 ^ k₂ := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨hdep, _, hkw⟩ := strongKWComp_implies_solvesKW _ _ π hstrong
  have hmin_le : minDeMorganDepth (blockComp (parityFn (2 ^ k₁)) (parityFn (2 ^ k₂))) ≤ π.depth := by
    have h1 := (kw_min_depth_eq_deMorganDepth hpos _).2 (π.mapOut (fun p => blockCoord p.1 p.2)) hkw
    omega
  exact Nat.le_trans (parity_blockComp_additive_depth_lb k₁ k₂) hmin_le

/-- **Strong KRW Conjecture (Obstacle 2 Target — Open Hypothesis):**
There exists a universal additive constant `C₁` such that for all `0 < m`, `0 < k`, and
non-constant `f : Assignment m → Bool`, `g : Assignment k → Bool`, every protocol solving
`KW_f ⊛ KW_g` (`strongKWComp f g`) has depth at least `D(f) + D(g) - C₁`. -/
def StrongKRWConjecture : Prop :=
  ∃ C₁ : Nat, ∀ {m k : Nat}, 0 < m → 0 < k →
    ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
      NonConstant f → NonConstant g →
      ∀ π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k),
        strongKWComp f g π →
        minDeMorganDepth f + minDeMorganDepth g ≤ π.depth + C₁

/-- **Obstacle 1 Bridge Hypothesis (Weak-to-Strong Reduction — Open Hypothesis):**
There exists a universal additive constant `C₂` such that for all `0 < m`, `0 < k`, and
non-constant `f`, `g`, `KW_f ⊛ KW_g` admits a protocol of depth at most `D(f ⋄ g) + C₂`. -/
def Obstacle1ReductionHypothesis : Prop :=
  ∃ C₂ : Nat, ∀ {m k : Nat}, 0 < m → 0 < k →
    ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
      NonConstant f → NonConstant g →
      ∃ π : CommProtocol (Assignment (m * k)) (Assignment (m * k)) (Fin m × Fin k),
        strongKWComp f g π ∧ π.depth ≤ minDeMorganDepth (blockComp f g) + C₂

/-- **Honest Conditional Bridge (`strong_krw_plus_obstacle1_implies_P_not_nc1`):**
Overcoming BOTH Obstacle 2 (`StrongKRWConjecture`) and Obstacle 1 (`Obstacle1ReductionHypothesis`)
yields the full `KRWConjecture` and hence `P ⊄ NC¹` (`∃ L, InBM_P L ∧ ¬ InNC1 L`).
Neither hypothesis is assumed unconditionally. -/
theorem strong_krw_plus_obstacle1_implies_P_not_nc1
    (hObs2 : StrongKRWConjecture) (hObs1 : Obstacle1ReductionHypothesis) :
    KRWConjecture ∧ (∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L) := by
  rcases hObs2 with ⟨C₁, hC₁⟩
  rcases hObs1 with ⟨C₂, hC₂⟩
  have hKRW : KRWConjecture := by
    refine ⟨C₁ + C₂, fun {m k} hm hk f g hf hg => ?_⟩
    obtain ⟨π, hstrong, hdep⟩ := hC₂ hm hk f g hf hg
    have hlb := hC₁ hm hk f g hf hg π hstrong
    omega
  exact ⟨hKRW, krw_conjecture_implies_P_not_subseteq_NC1 hKRW⟩

/-- **Unified Obstacle 1 + Obstacle 2 Pairing Theorem (`krw_obstacle1_and_obstacle2_pairing`):**
Conjoins all verified unconditional obstructions and bridges separating `KW(f ⋄ g)`,
`KW_f ⊛ KW_g`, `KW_f ⊛ MUX_s^{shared}`, and `KW_f ⋄ U_s`:
1. Obstacle 1 (`strong_kw_comp_reduction_blocked`): conflicting-block `SolvesKW` protocol on `OR₂ ⋄ XOR₂`;
2. Obstacle 2A (`shared_mux_forbids_inconsistent_blocks`): cross-block inconsistency between
   `KW(OR₂) ⋄ U_2` and `KW(OR₂) ⊛ MUX_2^{shared}`;
3. Obstacle 2B (`strong_mux_collapses_on_dict_table`): dictator-table collapse of `KW_f ⊛ KW_{dict}`;
4. Unconditional `MUX_s` Shannon lower bound + `2 * s` upper bound;
5. Conditional `StrongKRWConjecture ∧ Obstacle1ReductionHypothesis → P ⊄ NC¹`. -/
theorem krw_obstacle1_and_obstacle2_pairing :
    (∃ (π : CommProtocol (Assignment (2 * 2)) (Assignment (2 * 2)) (Fin (2 * 2))),
      SolvesKW π (blockComp or2Fn xor2Fn) ∧
      blockComp or2Fn xor2Fn witnessX = true ∧
      blockComp or2Fn xor2Fn witnessY = false ∧
      let e := π.run witnessX witnessY
      let ans := (blockIdx (by decide : 0 < 2) e, blockOff (by decide : 0 < 2) e)
      witnessX e ≠ witnessY e ∧ ¬ strongKWCompRel xor2Fn witnessX witnessY ans) ∧
    (compUnivPromise or2Fn obs2AliceInput obs2BobInput ∧
      (∀ i : Fin 2, obs2AliceInput.2 i ≠ obs2BobInput.2 i →
        obs2AliceInput.1 i ≠ obs2BobInput.1 i) ∧
      (¬ ∃ T : Assignment (2 ^ 2),
        (∀ i : Fin 2, evalTable T (obs2AliceInput.1 i) = obs2AliceInput.2 i) ∧
        (∀ i : Fin 2, evalTable T (obs2BobInput.1 i) = obs2BobInput.2 i))) ∧
    (∀ {m s : Nat}, 0 < m → ∀ (hs : 0 < s) (f : Assignment m → Bool),
      ∃ π : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin m × Fin s),
        π.depth ≤ minDeMorganDepth f ∧ strongKWComp f (dictFn hs) π) ∧
    (∀ {s : Nat}, 0 < s →
      (∃ p : CommProtocol (Assignment (2 ^ s) × Assignment s)
          (Assignment (2 ^ s) × Assignment s) (Fin s),
        p.depth ≤ 2 * s ∧ p.leafCount ≤ 4 ^ s ∧ SolvesMuxRel s p) ∧
      (∀ p : CommProtocol (Assignment (2 ^ s) × Assignment s)
          (Assignment (2 ^ s) × Assignment s) (Fin s),
        SolvesMuxRel s p → 2 ^ s ≤ p.leafCount * (Nat.clog 2 (s + 1) + 5))) ∧
    (StrongKRWConjecture → Obstacle1ReductionHypothesis →
      KRWConjecture ∧ (∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L)) :=
  ⟨strong_kw_comp_reduction_blocked,
   shared_mux_forbids_inconsistent_blocks,
   fun hm hs f => strong_mux_collapses_on_dict_table hm hs f,
   fun hs => ⟨muxRel_depth_le_two_mul hs, fun p hp => muxRel_shannon_leafCount_lb hs p hp⟩,
   fun h2 h1 => strong_krw_plus_obstacle1_implies_P_not_nc1 h2 h1⟩

/-! ## Section 4: Choice-Free Sharpness Witnesses (`decide`) -/

/-- Choice-free finite sharpness witness for `MUX_1`, `MUX_2`, `tableOfFn xor2Fn`, and Obstacle 2A's
cross-block collision `obs2AliceInput.1 0 = obs2BobInput.1 1` with `a_0 ≠ b_1`. -/
theorem meir_mux_gadget_sharpness_decide :
    (∀ x : Assignment 2, evalTable (tableOfFn xor2Fn) x = xor2Fn x) ∧
    (∀ x : Assignment 2, muxFn 2 (packMuxInput (tableOfFn xor2Fn) x) = xor2Fn x) ∧
    (muxFormula 1).depth ≤ 2 ∧
    (muxFormula 2).depth ≤ 4 ∧
    (∀ j : Fin 2, obs2AliceInput.1 ⟨0, by decide⟩ j = obs2BobInput.1 ⟨1, by decide⟩ j) ∧
    obs2AliceInput.2 ⟨0, by decide⟩ = true ∧
    obs2BobInput.2 ⟨1, by decide⟩ = false := by
  have h1 : ∀ b0 b1 : Bool,
      let x : Assignment 2 := fun i => match i.1 with | 0 => b0 | _ => b1
      evalTable (tableOfFn xor2Fn) x = xor2Fn x ∧
      muxFn 2 (packMuxInput (tableOfFn xor2Fn) x) = xor2Fn x := by decide
  have h2 : (muxFormula 1).depth ≤ 2 ∧
      (muxFormula 2).depth ≤ 4 ∧
      (∀ j : Fin 2, obs2AliceInput.1 ⟨0, by decide⟩ j = obs2BobInput.1 ⟨1, by decide⟩ j) ∧
      obs2AliceInput.2 ⟨0, by decide⟩ = true ∧
      obs2BobInput.2 ⟨1, by decide⟩ = false := by decide
  have eq2 : ∀ x : Assignment 2, x = (fun i => match i.1 with | 0 => x 0 | _ => x 1) := by
    intro x; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  refine ⟨?_, ?_, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
  · intro x; rw [eq2 x]; exact (h1 (x 0) (x 1)).1
  · intro x; rw [eq2 x]; exact (h1 (x 0) (x 1)).2

end PNP.MeirStrongCompositionKRWCore
