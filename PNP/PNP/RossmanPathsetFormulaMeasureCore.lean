/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RossmanDistConnCircuitCore
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Card

/-!
# Pathset Measures for Distance Connectivity: Path–Cut Separation Complexity

Benjamin Rossman's lower bound for small distance connectivity (*STOC 2014*, pp. 203–212,
doi:10.1145/2591796.2591828; *SIAM J. Comput.* 47(5):1986–2028, 2018, doi:10.1137/15m1027310)
measures a formula by the *pathsets* it accepts: families of layered `s-t` paths
`s → v_1 → ... → v_{L-1} → t`, combined by union (for `∨`-gates) and by join (for `∧`-gates).
This module develops the formula-measure layer of that viewpoint in the form that our lower-bound
module can make fully unconditional, namely the monotone **path–cut separation complexity**.

1. **Pathsets, Cutsets, and Separation (`Pathset`, `Cutset`, `Separates`):**
   - A `Pathset L W` is a set of layered paths `x : XDom (L - 1) W` (one vertex in each of the
     `L - 1` internal layers of width `W`), and a `Cutset L W` is a set of two-colorings
     `y : YDom (L - 1) W` of the internal vertices (`s` colored `false`, `t` colored `true`).
   - `Separates hN φ A B` says that the monotone formula `φ` on `N`-vertex graphs accepts every
     path graph `pathToGeneralAssign hN x` with `x ∈ A` and rejects every directed cut graph
     `cutToDirGeneralAssign hN y` with `y ∈ B`.
   - `separates_or` and `separates_and` are the exact rectangle rules: an `∨`-gate separates the
     union of the path families from the intersection of the cut families, and an `∧`-gate
     separates the intersection of the path families from the union of the cut families.

2. **Path–Cut Separation Complexity (`pathCutComplexity`):**
   - `pathCutComplexity hN A B` is the least monotone-formula leaf size of a separator.
     Whenever `2 ≤ L` a separator exists (the Savitch formula from
     `PNP.RossmanDistConnCircuitCore`), so the minimum is attained (`pathCutComplexity_spec`).
   - Sub-additivity: `χ(A ∪ A', B ∩ B') ≤ χ(A, B) + χ(A', B')` (`pathCutComplexity_union`) and
     the join rule `χ(A ∩ A', B ∪ B') ≤ χ(A, B) + χ(A', B')` (`pathCutComplexity_inter`), together
     with monotonicity under shrinking either family (`pathCutComplexity_mono`).
   - Formula bound: every monotone formula computing `distConnFn N hn k` with `2 ≤ L ≤ k` is a
     separator of all paths from all cuts, so `χ(univ, univ) ≤ monoLeafSize φ`
     (`pathCutComplexity_le_of_computes`).

3. **Counting Upper Bounds (Density Form):**
   - A single path is separated from all cuts by the conjunction of its `L` edges
     (`pathCutComplexity_singleton_le`), so every finite pathset satisfies
     `χ(A, univ) ≤ L * |A| + 1` (`pathCutComplexity_finset_le`), and in particular
     `χ(univ, univ) ≤ L * W ^ (L - 1) + 1` (`pathCutComplexity_univ_le`).
   - Read contrapositively, a pathset of large separation complexity must contain many paths;
     `PNP.RossmanDistConnFormulaLowerBound` combines this with the `n^{Ω(log k)}` lower bound on
     `χ(univ, univ)`.

**Scope note.** Rossman's pathset complexity `χ*` restricts the joins to *thin* pathsets whose
projections have small density, and his main combinatorial theorem bounds `χ*` of the complete
pathset by `n^{Ω(log k)}` through a potential-function induction over join trees. That
density-restricted measure and its lower bound are not formalized here. The measure in this module
is the monotone Karchmer–Wigderson form of the same idea, whose lower bound is proved
unconditionally in `PNP.RossmanDistConnFormulaLowerBound` from the round-elimination theorem of
`PNP.KWPathCutRoundElimination`.

## Related Mechanizations

- `PNP.STConnMonotoneKWGameCore` defines the path graphs, cut graphs, and the path–cut games.
- `PNP.RossmanDistConnCircuitCore` provides `distConnFn` and its exact behavior on path and cut
  graphs.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RossmanPathsetFormulaMeasureCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.SemiMonotoneKRWComposition (monoLeafSize monoLeafSize_pos)
open PNP.STConnMonotoneKWGameCore
  (stEdgeIdx stEdgeSrc_stEdgeIdx stEdgeDst_stEdgeIdx layeredNumVerts layeredNumVerts_ge_two
    pathVert vertColor vertColor_source vertColor_sink pathToGeneralAssign cutToDirGeneralAssign)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.RossmanDistConnCircuitCore
  (distConnFn savitchDistFormula savitchDistFormula_eval distConnFn_pathToGeneralAssign
    distConnFn_cutToDirGeneralAssign pathVert_zero_eq pathVert_end_eq)

/-! ## Section 1: Pathsets, Cutsets, and Separation -/

/-- A pathset of layered length `L` and width `W`: a set of `s-t` paths
`s → x 0 → ... → x (L - 2) → t`, one internal vertex per layer. -/
abbrev Pathset (L W : Nat) := Set (XDom (L - 1) W)

/-- A cutset of layered length `L` and width `W`: a set of two-colorings of the internal
vertices, extended by `s ↦ false` and `t ↦ true`. -/
abbrev Cutset (L W : Nat) := Set (YDom (L - 1) W)

/-- `Separates hN φ A B`: the monotone formula `φ` on `N`-vertex graphs accepts the path graph of
every `x ∈ A` and rejects the directed cut graph of every `y ∈ B`. -/
def Separates {L W N : Nat} (hN : layeredNumVerts L W ≤ N) (φ : MonoFormula (N * N))
    (A : Pathset L W) (B : Cutset L W) : Prop :=
  (∀ x ∈ A, φ.eval (pathToGeneralAssign hN x) = true) ∧
    (∀ y ∈ B, φ.eval (cutToDirGeneralAssign hN y) = false)

/-- Separation depends only on the Boolean function computed by the formula. -/
theorem separates_of_eval_eq {L W N : Nat} {hN : layeredNumVerts L W ≤ N}
    {φ ψ : MonoFormula (N * N)} {A : Pathset L W} {B : Cutset L W}
    (heq : ∀ z, ψ.eval z = φ.eval z) (h : Separates hN φ A B) : Separates hN ψ A B :=
  ⟨fun x hx => (heq _).trans (h.1 x hx), fun y hy => (heq _).trans (h.2 y hy)⟩

/-- Separation is inherited by smaller path and cut families. -/
theorem separates_mono {L W N : Nat} {hN : layeredNumVerts L W ≤ N} {φ : MonoFormula (N * N)}
    {A A' : Pathset L W} {B B' : Cutset L W} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h : Separates hN φ A B) : Separates hN φ A' B' :=
  ⟨fun x hx => h.1 x (hA hx), fun y hy => h.2 y (hB hy)⟩

/-- **Union rule (`∨`-gates).** If `φ` separates `A` from `B` and `ψ` separates `A'` from `B'`,
then `φ ∨ ψ` separates `A ∪ A'` from `B ∩ B'`. -/
theorem separates_or {L W N : Nat} {hN : layeredNumVerts L W ≤ N} {φ ψ : MonoFormula (N * N)}
    {A A' : Pathset L W} {B B' : Cutset L W}
    (h : Separates hN φ A B) (h' : Separates hN ψ A' B') :
    Separates hN (.or φ ψ) (A ∪ A') (B ∩ B') := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rcases hx with hx | hx
    · simp [MonoFormula.eval, h.1 x hx]
    · simp [MonoFormula.eval, h'.1 x hx]
  · simp [MonoFormula.eval, h.2 y hy.1, h'.2 y hy.2]

/-- **Join rule (`∧`-gates).** If `φ` separates `A` from `B` and `ψ` separates `A'` from `B'`,
then `φ ∧ ψ` separates `A ∩ A'` from `B ∪ B'`. -/
theorem separates_and {L W N : Nat} {hN : layeredNumVerts L W ≤ N} {φ ψ : MonoFormula (N * N)}
    {A A' : Pathset L W} {B B' : Cutset L W}
    (h : Separates hN φ A B) (h' : Separates hN ψ A' B') :
    Separates hN (.and φ ψ) (A ∩ A') (B ∪ B') := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · simp [MonoFormula.eval, h.1 x hx.1, h'.1 x hx.2]
  · rcases hy with hy | hy
    · simp [MonoFormula.eval, h.2 y hy]
    · simp [MonoFormula.eval, h'.2 y hy]

/-- The constant-`false` formula separates the empty pathset from every cutset. -/
theorem separates_empty {L W N : Nat} (hN : layeredNumVerts L W ≤ N) (B : Cutset L W) :
    Separates hN (.const false) (∅ : Pathset L W) B :=
  ⟨fun _ hx => absurd hx (Set.notMem_empty _), fun _ _ => rfl⟩

/-- **Formulas for distance connectivity are separators.** If `2 ≤ L ≤ k`, every monotone formula
computing `distConnFn N hn k` separates all paths from all cuts. -/
theorem separates_of_computes {L W N k : Nat} (hL : 2 ≤ L) (hLk : L ≤ k)
    (hN : layeredNumVerts L W ≤ N) (hn : 2 ≤ N) (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = distConnFn N hn k z) :
    Separates hN φ (Set.univ : Pathset L W) (Set.univ : Cutset L W) :=
  ⟨fun x _ => (hcomp _).trans (distConnFn_pathToGeneralAssign hL hLk hN hn x),
    fun y _ => (hcomp _).trans (distConnFn_cutToDirGeneralAssign hN hn k y)⟩

/-- For `2 ≤ L`, a separator exists for every pair of families: the Savitch formula for
distance-`L` connectivity separates all paths from all cuts. -/
theorem separates_exists {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A : Pathset L W) (B : Cutset L W) : ∃ φ : MonoFormula (N * N), Separates hN φ A B := by
  have hn : 2 ≤ N := Nat.le_trans (layeredNumVerts_ge_two L W) hN
  refine ⟨savitchDistFormula N L _ _, separates_mono (Set.subset_univ A) (Set.subset_univ B)
    (separates_of_computes hL (Nat.le_refl L) hN hn _ (fun z => savitchDistFormula_eval z L _ _))⟩

/-! ## Section 2: Path–Cut Separation Complexity -/

/-- **Path–cut separation complexity** `χ(A, B)`: the least monotone-formula leaf size of a
formula separating the pathset `A` from the cutset `B` (`0` only if no separator exists, which
never happens for `2 ≤ L`). -/
noncomputable def pathCutComplexity {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (A : Pathset L W) (B : Cutset L W) : Nat :=
  sInf {s | ∃ φ : MonoFormula (N * N), Separates hN φ A B ∧ monoLeafSize φ = s}

/-- Every separator bounds the complexity from above: `χ(A, B) ≤ monoLeafSize φ`. -/
theorem pathCutComplexity_le {L W N : Nat} {hN : layeredNumVerts L W ≤ N}
    {A : Pathset L W} {B : Cutset L W} {φ : MonoFormula (N * N)} (h : Separates hN φ A B) :
    pathCutComplexity hN A B ≤ monoLeafSize φ :=
  Nat.sInf_le ⟨φ, h, rfl⟩

/-- For `2 ≤ L` the minimum is attained by an explicit separator. -/
theorem pathCutComplexity_spec {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A : Pathset L W) (B : Cutset L W) :
    ∃ φ : MonoFormula (N * N), Separates hN φ A B ∧ monoLeafSize φ = pathCutComplexity hN A B := by
  obtain ⟨φ, hφ⟩ := separates_exists hL hN A B
  exact Nat.sInf_mem
    (s := {s | ∃ φ : MonoFormula (N * N), Separates hN φ A B ∧ monoLeafSize φ = s})
    ⟨monoLeafSize φ, φ, hφ, rfl⟩

/-- Lower bounds transfer: if every separator has leaf size at least `X`, then `X ≤ χ(A, B)`. -/
theorem le_pathCutComplexity {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A : Pathset L W) (B : Cutset L W) (X : Nat)
    (h : ∀ φ : MonoFormula (N * N), Separates hN φ A B → X ≤ monoLeafSize φ) :
    X ≤ pathCutComplexity hN A B := by
  obtain ⟨φ, hφ, hsz⟩ := pathCutComplexity_spec hL hN A B
  rw [← hsz]; exact h φ hφ

/-- For `2 ≤ L` the complexity is positive. -/
theorem pathCutComplexity_pos {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A : Pathset L W) (B : Cutset L W) : 1 ≤ pathCutComplexity hN A B :=
  le_pathCutComplexity hL hN A B 1 (fun φ _ => monoLeafSize_pos φ)

/-- Monotonicity: shrinking either family can only decrease the complexity. -/
theorem pathCutComplexity_mono {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    {A A' : Pathset L W} {B B' : Cutset L W} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    pathCutComplexity hN A' B' ≤ pathCutComplexity hN A B := by
  obtain ⟨φ, hφ, hsz⟩ := pathCutComplexity_spec hL hN A B
  rw [← hsz]; exact pathCutComplexity_le (separates_mono hA hB hφ)

/-- **Sub-additivity under union:** `χ(A ∪ A', B ∩ B') ≤ χ(A, B) + χ(A', B')`. -/
theorem pathCutComplexity_union {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A A' : Pathset L W) (B B' : Cutset L W) :
    pathCutComplexity hN (A ∪ A') (B ∩ B') ≤
      pathCutComplexity hN A B + pathCutComplexity hN A' B' := by
  obtain ⟨φ, hφ, hsz⟩ := pathCutComplexity_spec hL hN A B
  obtain ⟨ψ, hψ, hsz'⟩ := pathCutComplexity_spec hL hN A' B'
  rw [← hsz, ← hsz']
  exact pathCutComplexity_le (separates_or hφ hψ)

/-- **Sub-additivity under join:** `χ(A ∩ A', B ∪ B') ≤ χ(A, B) + χ(A', B')`. -/
theorem pathCutComplexity_inter {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A A' : Pathset L W) (B B' : Cutset L W) :
    pathCutComplexity hN (A ∩ A') (B ∪ B') ≤
      pathCutComplexity hN A B + pathCutComplexity hN A' B' := by
  obtain ⟨φ, hφ, hsz⟩ := pathCutComplexity_spec hL hN A B
  obtain ⟨ψ, hψ, hsz'⟩ := pathCutComplexity_spec hL hN A' B'
  rw [← hsz, ← hsz']
  exact pathCutComplexity_le (separates_and hφ hψ)

/-- Union of pathsets against a fixed cutset: `χ(A ∪ A', B) ≤ χ(A, B) + χ(A', B)`. -/
theorem pathCutComplexity_union_left {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A A' : Pathset L W) (B : Cutset L W) :
    pathCutComplexity hN (A ∪ A') B ≤ pathCutComplexity hN A B + pathCutComplexity hN A' B := by
  have h := pathCutComplexity_union hL hN A A' B B
  rwa [Set.inter_self] at h

/-- Union of cutsets against a fixed pathset: `χ(A, B ∪ B') ≤ χ(A, B) + χ(A, B')`. -/
theorem pathCutComplexity_union_right {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A : Pathset L W) (B B' : Cutset L W) :
    pathCutComplexity hN A (B ∪ B') ≤ pathCutComplexity hN A B + pathCutComplexity hN A B' := by
  have h := pathCutComplexity_inter hL hN A A B B'
  rwa [Set.inter_self] at h

/-- Product form of the join rule: whenever `2 ≤ χ(A, B)` and `2 ≤ χ(A', B')`, the additive join
bound implies `χ(A ∩ A', B ∪ B') ≤ χ(A, B) * χ(A', B')`. -/
theorem pathCutComplexity_inter_le_mul {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A A' : Pathset L W) (B B' : Cutset L W)
    (h1 : 2 ≤ pathCutComplexity hN A B) (h2 : 2 ≤ pathCutComplexity hN A' B') :
    pathCutComplexity hN (A ∩ A') (B ∪ B') ≤
      pathCutComplexity hN A B * pathCutComplexity hN A' B' := by
  refine Nat.le_trans (pathCutComplexity_inter hL hN A A' B B') ?_
  nlinarith

/-- The empty pathset costs at most one leaf: `χ(∅, B) ≤ 1`. -/
theorem pathCutComplexity_empty_le {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (B : Cutset L W) : pathCutComplexity hN (∅ : Pathset L W) B ≤ 1 :=
  pathCutComplexity_le (separates_empty hN B)

/-- **Formula bound.** Every monotone formula computing distance-`k` connectivity on `N` vertices
with `2 ≤ L ≤ k` has leaf size at least `χ(univ, univ)`. -/
theorem pathCutComplexity_le_of_computes {L W N k : Nat} (hL : 2 ≤ L) (hLk : L ≤ k)
    (hN : layeredNumVerts L W ≤ N) (hn : 2 ≤ N) (φ : MonoFormula (N * N))
    (hcomp : ∀ z, φ.eval z = distConnFn N hn k z) :
    pathCutComplexity hN (Set.univ : Pathset L W) (Set.univ : Cutset L W) ≤ monoLeafSize φ :=
  pathCutComplexity_le (separates_of_computes hL hLk hN hn φ hcomp)

/-! ## Section 3: Counting Upper Bounds -/

/-- Right-nested conjunction of a list of monotone formulas (`[] ↦ true`, `[φ] ↦ φ`). -/
def andFormulaList {m : Nat} : List (MonoFormula m) → MonoFormula m
  | [] => .const true
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (andFormulaList (ψ :: rest))

/-- `andFormulaList fs` evaluates to the conjunction of the evaluations of `fs`. -/
theorem andFormulaList_eval {m : Nat} (z : Assignment m) :
    ∀ fs : List (MonoFormula m), (andFormulaList fs).eval z = fs.all (fun φ => φ.eval z)
  | [] => rfl
  | [φ] => by simp [andFormulaList]
  | φ :: ψ :: rest => by
      simp only [andFormulaList, MonoFormula.eval, andFormulaList_eval z (ψ :: rest), List.all_cons]

/-- On a nonempty list, the leaf size of `andFormulaList fs` is the sum of the leaf sizes. -/
theorem andFormulaList_leafSize {m : Nat} :
    ∀ fs : List (MonoFormula m), fs ≠ [] →
      monoLeafSize (andFormulaList fs) = (fs.map monoLeafSize).sum
  | [], h => absurd rfl h
  | [φ], _ => by simp [andFormulaList]
  | φ :: ψ :: rest, _ => by
      have ih := andFormulaList_leafSize (ψ :: rest) (List.cons_ne_nil _ _)
      simp only [andFormulaList, monoLeafSize] at ih ⊢
      rw [ih]
      simp only [List.map_cons, List.sum_cons]

/-- The edge formula of a single layered path: the conjunction of its `L` edge variables. -/
def pathFormula {L W N : Nat} (hN : layeredNumVerts L W ≤ N) (x : XDom (L - 1) W) :
    MonoFormula (N * N) :=
  andFormulaList ((List.finRange L).map fun i =>
    .var (stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1))))

/-- Discrete intermediate value property for colorings along a path: if position `0` is colored
`false` and position `L` is colored `true`, some step `i < L` goes from `false` to `true`. -/
theorem exists_false_true_step (c : Nat → Bool) :
    ∀ L : Nat, c 0 = false → c L = true → ∃ i, i < L ∧ c i = false ∧ c (i + 1) = true
  | 0, h0, hL => by rw [h0] at hL; cases hL
  | L + 1, h0, hL => by
      cases hc : c L with
      | false => exact ⟨L, Nat.lt_succ_self L, hc, hL⟩
      | true =>
          obtain ⟨i, hi, h1, h2⟩ := exists_false_true_step c L h0 hc
          exact ⟨i, by omega, h1, h2⟩

/-- **A single path is cheap.** For `1 ≤ L`, `pathFormula hN x` separates `{x}` from every cut,
with leaf size exactly `L`. -/
theorem pathFormula_spec {L W N : Nat} (hL : 1 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) :
    Separates hN (pathFormula hN x) {x} (Set.univ : Cutset L W) ∧
      monoLeafSize (pathFormula hN x) = L := by
  have hn : 2 ≤ N := Nat.le_trans (layeredNumVerts_ge_two L W) hN
  have hpos : 0 < N := by omega
  have hne : ((List.finRange L).map fun i =>
      (MonoFormula.var (stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1))) :
        MonoFormula (N * N))) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  refine ⟨⟨fun x' hx' => ?_, fun y _ => ?_⟩, ?_⟩
  · rw [Set.mem_singleton_iff] at hx'
    subst hx'
    dsimp only [pathFormula]
    rw [andFormulaList_eval, List.all_map]
    apply List.all_eq_true.mpr
    intro i _
    simp only [Function.comp, MonoFormula.eval]
    exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true rfl⟩
  · dsimp only [pathFormula]
    rw [andFormulaList_eval, List.all_map]
    let c : Nat → Bool := fun i => vertColor hN y (pathVert hN x i)
    have hc0 : c 0 = false := by
      dsimp only [c]; rw [pathVert_zero_eq hN hn x]; exact vertColor_source hN y
    have hcL : c L = true := by
      dsimp only [c]; rw [pathVert_end_eq hL hN hn x]; exact vertColor_sink hN y
    obtain ⟨i, hi, hf, ht⟩ := exists_false_true_step c L hc0 hcL
    apply List.all_eq_false.mpr
    refine ⟨⟨i, hi⟩, List.mem_finRange _, ?_⟩
    simp only [Function.comp, MonoFormula.eval, cutToDirGeneralAssign]
    rw [stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos]
    dsimp only [c] at hf ht
    rw [hf, ht]
    decide
  · dsimp only [pathFormula]
    rw [andFormulaList_leafSize _ hne, List.map_map]
    have hall : ((List.finRange L).map (monoLeafSize ∘ fun i =>
        (MonoFormula.var (stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1))) :
          MonoFormula (N * N)))) = List.replicate L 1 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      rfl
    rw [hall, List.sum_replicate, smul_eq_mul, Nat.mul_one]

/-- A single path costs at most `L` leaves: `χ({x}, univ) ≤ L`. -/
theorem pathCutComplexity_singleton_le {L W N : Nat} (hL : 1 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) : pathCutComplexity hN {x} (Set.univ : Cutset L W) ≤ L := by
  have h := pathFormula_spec hL hN x
  exact (pathCutComplexity_le h.1).trans (Nat.le_of_eq h.2)

/-- **Counting bound (density form).** Every finite pathset satisfies
`χ(A, univ) ≤ L * |A| + 1`. -/
theorem pathCutComplexity_finset_le {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (A : Finset (XDom (L - 1) W)) :
    pathCutComplexity hN (↑A : Pathset L W) (Set.univ : Cutset L W) ≤ L * A.card + 1 := by
  induction A using Finset.induction_on with
  | empty => simpa using pathCutComplexity_empty_le hN (Set.univ : Cutset L W)
  | insert x A hx ih =>
      rw [Finset.coe_insert, Finset.card_insert_of_notMem hx, Set.insert_eq]
      have h1 := pathCutComplexity_union_left hL hN {x} (↑A : Pathset L W) Set.univ
      have h2 := pathCutComplexity_singleton_le (by omega) hN x
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- **Trivial upper bound for the complete pathset:** `χ(univ, univ) ≤ L * W ^ (L - 1) + 1`,
from the disjunction over all `W ^ (L - 1)` paths of their edge conjunctions. -/
theorem pathCutComplexity_univ_le {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N) :
    pathCutComplexity hN (Set.univ : Pathset L W) (Set.univ : Cutset L W) ≤
      L * W ^ (L - 1) + 1 := by
  have h := pathCutComplexity_finset_le hL hN (Finset.univ : Finset (XDom (L - 1) W))
  rw [Finset.coe_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

/-- **Covering bound.** If finitely many pathsets cover a pathset `A`, the complexity of `A` is at
most one plus the sum of the complexities of the pieces. -/
theorem pathCutComplexity_cover_le {L W N : Nat} (hL : 2 ≤ L) (hN : layeredNumVerts L W ≤ N)
    (B : Cutset L W) :
    ∀ (ps : List (Pathset L W)) (A : Pathset L W), (∀ x ∈ A, ∃ P ∈ ps, x ∈ P) →
      pathCutComplexity hN A B ≤ (ps.map fun P => pathCutComplexity hN P B).sum + 1
  | [], A, hcov => by
      have hA : A ⊆ ∅ := fun x hx => by
        obtain ⟨P, hP, _⟩ := hcov x hx; cases hP
      simpa using Nat.le_trans (pathCutComplexity_mono hL hN hA (subset_refl B))
        (pathCutComplexity_empty_le hN B)
  | P :: ps, A, hcov => by
      let A' : Pathset L W := {x | x ∈ A ∧ ∃ Q ∈ ps, x ∈ Q}
      have hA : A ⊆ P ∪ A' := by
        intro x hx
        obtain ⟨Q, hQ, hxQ⟩ := hcov x hx
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact Or.inl hxQ
        · exact Or.inr ⟨hx, Q, hQ', hxQ⟩
      have ih := pathCutComplexity_cover_le hL hN B ps A' (fun x hx => hx.2)
      have h1 := pathCutComplexity_mono hL hN hA (subset_refl B)
      have h2 := pathCutComplexity_union_left hL hN P A' B
      simp only [List.map_cons, List.sum_cons]
      omega

end PNP.RossmanPathsetFormulaMeasureCore
