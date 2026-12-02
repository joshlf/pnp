/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STConnMonotoneKWGameCore
import PNP.SemiMonotoneKRWComposition
import Mathlib.Data.Nat.Log

/-!
# Distance-`k` `s-t` Connectivity: Exact Semantics, Savitch Formulas, & `O(n³ log k)` Circuits

This module sets up the upper-bound side of Benjamin Rossman's *Formulas versus Circuits for
Small Distance Connectivity* (*STOC 2014*, pp. 203–212, doi:10.1145/2591796.2591828; *SIAM J.
Comput.* 47(5):1986–2028, 2018, doi:10.1137/15m1027310). Rossman studies the Boolean function
`STCONN(k(n))`: given a directed graph on `n` vertices, decide whether the distinguished vertices
`s` and `t` lie at distance at most `k`. Recursive doubling decides it with polynomial-size circuits
for every `k` (in the paper: unbounded fan-in circuits of depth `O(log k)` and size `O(k n³)`),
whereas Rossman shows that bounded-depth formulas need size `n^{Ω(log k)}` for `k ≤ log log n`.
This module proves the two upper bounds in the bounded fan-in monotone setting: `n^{O(log k)}`
formulas and `O(n³ log k)` circuits.

1. **Exact Semantics (`distLe`, `distConnFn`):**
   - `distLe z k u v` is the breadth-first `k`-step reachability predicate on the `n`-vertex
     graph encoded by `z : Assignment (n * n)` (edge `(u, v)` is the variable `stEdgeIdx n u v`
     shared with `PNP.STConnMonotoneKWGameCore`), and `distConnFn n hn k` evaluates it from
     `s = 0` to `t = n - 1`.
   - `distLe_add` proves the exact composition law
     `distLe z (a + b) u v = ∃ w, distLe z a u w ∧ distLe z b w v` that drives both upper bounds;
     `distConnFn_monotone` proves monotonicity.
   - `distConnFn_pathToGeneralAssign` and `distConnFn_cutToDirGeneralAssign` evaluate
     `distConnFn` on the Karchmer–Wigderson path graphs (accepted whenever the layered length `L`
     satisfies `L ≤ k`) and on the directed cut graphs (always rejected). These two facts are the
     only properties of the function used by the lower-bound modules.

2. **Savitch Formula Upper Bound (`distConn_formula_ub`):**
   - `savitchDistFormula n k u v` splits a walk of length `≤ k` at its midpoint, so its leaf size
     obeys `S(k) ≤ 2 n · S(⌈k / 2⌉)`. The theorem proves an explicit monotone formula computing
     `distConnFn n hn k` with `monoLeafSize ≤ (2 * n) ^ Nat.clog 2 k`, i.e. `n^{O(log k)}`.

3. **Monotone Circuit Upper Bound (`distConn_circuit_ub`):**
   - Using the `MonoBuilder` interface of `PNP.MonotoneNCHierarchyCore`, the module builds a
     well-formed `MonotoneCircuit (n * n)` computing `distConnFn n hn k` with at most
     `4 * n ^ 3 * Nat.clog 2 k` gates and depth at most
     `Nat.clog 2 k * (Nat.log 2 (n + 1) + 2)`, i.e. size `O(n³ log k)` and depth
     `O(log k · log n)`. The builder keeps the pair of reachability matrices
     `(R_{≤c}, R_{≤c-1})` with `c = ⌈k / 2^j⌉` and spends two Boolean matrix products per halving
     step.

The two upper bounds are compared with the `n^{Ω(log k)}` monotone formula lower bound in
`PNP.RossmanDistConnFormulaLowerBound` and summarized in `PNP.DistanceConnectivityFormulasAtlas`.

## Related Mechanizations

- `PNP.STConnMonotoneKWGameCore` formalizes unbounded `s-t` connectivity, the Savitch
  `O(log² n)`-depth formula, and the Karchmer–Wigderson path and cut graphs reused here.
- `PNP.MonotoneNCHierarchyCore` provides the `MonoBuilder` circuit construction API, the
  `circuitDepth` measure, and the general Savitch simulation `mNL ⊆ mNC²`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RossmanDistConnCircuitCore

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation
  (MonotoneCircuit MonoGate MonoWire evalMonoGates)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.MonotoneNCHierarchyCore
  (MonoBuilder ComputesMonoFn circuitDepth wireDepth gateDepth evalMonoGateDepths)
open PNP.SemiMonotoneKRWComposition (monoLeafSize)
open PNP.STConnMonotoneKWGameCore
  (stEdgeIdx stEdgeSrc stEdgeDst stEdgeSrc_stEdgeIdx stEdgeDst_stEdgeIdx stSource stSink
    layeredNumVerts layeredNumVerts_ge_two pathVert vertColor vertColor_source vertColor_sink
    pathToGeneralAssign cutToDirGeneralAssign)
open PNP.TreeCPDensityCore (XDom YDom)

/-! ## Section 1: Exact Semantics of Distance-`k` Connectivity -/

/-- Bounded-distance reachability on the `n`-vertex directed graph encoded by
`z : Assignment (n * n)`: `distLe z k u v = true` iff some walk of at most `k` edges leads from
`u` to `v`. The recursion is breadth-first: a walk of length `≤ k + 1` is either a walk of length
`≤ k` or a walk of length `≤ k` to some `w` followed by the edge `(w, v)`. -/
def distLe {n : Nat} (z : Assignment (n * n)) : Nat → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      distLe z k u v || (List.finRange n).any fun w => distLe z k u w && z (stEdgeIdx n w v)

/-- Distance-`k` `s-t` connectivity `STCONN(k)` on `n ≥ 2` vertices: `true` iff the sink
`t = n - 1` is reachable from the source `s = 0` by a walk of at most `k` edges. -/
def distConnFn (n : Nat) (hn : 2 ≤ n) (k : Nat) (z : Assignment (n * n)) : Bool :=
  distLe z k (stSource n hn) (stSink n hn)

/-- Unfolding `distLe` at a successor step, stated as a propositional equivalence. -/
theorem distLe_succ_iff {n : Nat} (z : Assignment (n * n)) (k : Nat) (u v : Fin n) :
    distLe z (k + 1) u v = true ↔
      distLe z k u v = true ∨ ∃ w, distLe z k u w = true ∧ z (stEdgeIdx n w v) = true := by
  simp only [distLe, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true]

/-- Zero-step reachability holds exactly on the diagonal. -/
theorem distLe_zero_iff {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    distLe z 0 u v = true ↔ u = v := by
  simp only [distLe, decide_eq_true_eq]

/-- One extra step never destroys reachability: `distLe z k u v → distLe z (k + 1) u v`. -/
theorem distLe_succ_of {n : Nat} (z : Assignment (n * n)) (k : Nat) (u v : Fin n)
    (h : distLe z k u v = true) : distLe z (k + 1) u v = true :=
  (distLe_succ_iff z k u v).mpr (Or.inl h)

/-- Monotonicity in the distance bound: `k ≤ k'` and `distLe z k u v` imply `distLe z k' u v`. -/
theorem distLe_mono_steps {n : Nat} (z : Assignment (n * n)) {k k' : Nat} (hk : k ≤ k')
    (u v : Fin n) (h : distLe z k u v = true) : distLe z k' u v = true := by
  induction hk with
  | refl => exact h
  | step _ ih => exact distLe_succ_of z _ u v ih

/-- Monotonicity in the edge set: adding edges never destroys bounded-distance reachability. -/
theorem distLe_mono_assign {n : Nat} {x y : Assignment (n * n)}
    (hxy : ∀ e, x e = true → y e = true) :
    ∀ (k : Nat) (u v : Fin n), distLe x k u v = true → distLe y k u v = true := by
  intro k
  induction k with
  | zero => intro u v h; exact (distLe_zero_iff y u v).mpr ((distLe_zero_iff x u v).mp h)
  | succ k ih =>
      intro u v h
      rcases (distLe_succ_iff x k u v).mp h with h | ⟨w, h1, h2⟩
      · exact (distLe_succ_iff y k u v).mpr (Or.inl (ih u v h))
      · exact (distLe_succ_iff y k u v).mpr (Or.inr ⟨w, ih u w h1, hxy _ h2⟩)

/-- Exact one-step reachability: `distLe z 1 u v = (u = v) ∨ (u, v) ∈ E`. -/
theorem distLe_one {n : Nat} (z : Assignment (n * n)) (u v : Fin n) :
    distLe z 1 u v = (decide (u = v) || z (stEdgeIdx n u v)) := by
  apply Bool.eq_iff_iff.mpr
  rw [distLe_succ_iff, distLe_zero_iff, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨w, hw, h⟩)
    · exact Or.inl h
    · rw [distLe_zero_iff] at hw; subst hw; exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨u, (distLe_zero_iff z u u).mpr rfl, h⟩

/-- **Composition law.** A walk of length `≤ a + b` splits at an intermediate vertex `w` into a
walk of length `≤ a` and a walk of length `≤ b`, and conversely:
`distLe z (a + b) u v = ∃ w, distLe z a u w ∧ distLe z b w v`. -/
theorem distLe_add {n : Nat} (z : Assignment (n * n)) (a : Nat) :
    ∀ (b : Nat) (u v : Fin n),
      distLe z (a + b) u v = (List.finRange n).any fun w => distLe z a u w && distLe z b w v := by
  intro b
  induction b with
  | zero =>
      intro u v
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.add_zero, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        distLe_zero_iff]
      constructor
      · intro h; exact ⟨v, h, rfl⟩
      · rintro ⟨w, h, rfl⟩; exact h
  | succ b ih =>
      intro u v
      apply Bool.eq_iff_iff.mpr
      rw [← Nat.add_assoc, distLe_succ_iff]
      simp only [ih, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        distLe_succ_iff]
      constructor
      · rintro (⟨m, h1, h2⟩ | ⟨w, ⟨m, h1, h2⟩, h3⟩)
        · exact ⟨m, h1, Or.inl h2⟩
        · exact ⟨m, h1, Or.inr ⟨w, h2, h3⟩⟩
      · rintro ⟨m, h1, (h2 | ⟨w, h2, h3⟩)⟩
        · exact Or.inl ⟨m, h1, h2⟩
        · exact Or.inr ⟨w, ⟨m, h1, h2⟩, h3⟩

/-- `distConnFn n hn k` is a monotone Boolean function of the edge variables. -/
theorem distConnFn_monotone (n : Nat) (hn : 2 ≤ n) (k : Nat) :
    IsMonotone (distConnFn n hn k) := by
  intro x y hxy hx
  exact distLe_mono_assign hxy k _ _ hx

/-- Distance-`k` connectivity is monotone in `k`: `k ≤ k'` and `distConnFn n hn k z` imply
`distConnFn n hn k' z`. -/
theorem distConnFn_mono_steps (n : Nat) (hn : 2 ≤ n) {k k' : Nat} (hk : k ≤ k')
    (z : Assignment (n * n)) (h : distConnFn n hn k z = true) : distConnFn n hn k' z = true :=
  distLe_mono_steps z hk _ _ h

/-- `distConnFn n hn 0` is identically `false`, since `s = 0 ≠ n - 1 = t`. -/
theorem distConnFn_zero (n : Nat) (hn : 2 ≤ n) (z : Assignment (n * n)) :
    distConnFn n hn 0 z = false := by
  dsimp only [distConnFn, distLe]
  apply decide_eq_false
  intro h
  have := congrArg Fin.val h
  simp only [stSource, stSink] at this
  omega

/-! ### Path Graphs and Cut Graphs -/

/-- The `0`-th vertex of every Karchmer–Wigderson path is the source `s`. -/
theorem pathVert_zero_eq {L W N : Nat} (hN : layeredNumVerts L W ≤ N) (hn : 2 ≤ N)
    (x : XDom (L - 1) W) : pathVert hN x 0 = stSource N hn := by
  simp [pathVert]

/-- The `L`-th vertex of every Karchmer–Wigderson path of layered length `L ≥ 1` is the sink
`t`. -/
theorem pathVert_end_eq {L W N : Nat} (hL : 1 ≤ L) (hN : layeredNumVerts L W ≤ N) (hn : 2 ≤ N)
    (x : XDom (L - 1) W) : pathVert hN x L = stSink N hn := by
  dsimp only [pathVert]
  have hne : L ≠ 0 := by omega
  have hnot : ¬ (L - 1 < L - 1) := Nat.lt_irrefl _
  simp [hne, hnot]

/-- Along a Karchmer–Wigderson path graph, the `i`-th path vertex is reachable from the source
within `i` steps (`i ≤ L`). -/
theorem distLe_pathToGeneralAssign {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) :
    ∀ i, i ≤ L → distLe (pathToGeneralAssign hN x) i (pathVert hN x 0) (pathVert hN x i) = true := by
  intro i
  induction i with
  | zero => intro _; exact (distLe_zero_iff _ _ _).mpr rfl
  | succ i ih =>
      intro hi
      refine (distLe_succ_iff _ i _ _).mpr (Or.inr ⟨pathVert hN x i, ih (by omega), ?_⟩)
      dsimp only [pathToGeneralAssign]
      exact List.any_eq_true.mpr ⟨⟨i, by omega⟩, List.mem_finRange _, decide_eq_true rfl⟩

/-- **Path graphs are accepted.** If the layered length satisfies `2 ≤ L ≤ k`, every
Karchmer–Wigderson path graph `pathToGeneralAssign hN x` (an `s-t` path with exactly `L` edges)
satisfies `distConnFn N hn k = true`. -/
theorem distConnFn_pathToGeneralAssign {L W N k : Nat} (hL : 2 ≤ L) (hLk : L ≤ k)
    (hN : layeredNumVerts L W ≤ N) (hn : 2 ≤ N) (x : XDom (L - 1) W) :
    distConnFn N hn k (pathToGeneralAssign hN x) = true := by
  have h0 : pathVert hN x 0 = stSource N hn := pathVert_zero_eq hN hn x
  have hLend : pathVert hN x L = stSink N hn := pathVert_end_eq (by omega) hN hn x
  have hpath := distLe_pathToGeneralAssign hN x L (Nat.le_refl L)
  rw [h0, hLend] at hpath
  exact distLe_mono_steps _ hLk _ _ hpath

/-- In a directed cut graph, every vertex reachable from the source carries color `false`. -/
theorem distLe_cutToDirGeneralAssign_color {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (hn : 2 ≤ N) (y : YDom (L - 1) W) :
    ∀ (k : Nat) (v : Fin N),
      distLe (cutToDirGeneralAssign hN y) k (stSource N hn) v = true → vertColor hN y v = false := by
  have hpos : 0 < N := by omega
  intro k
  induction k with
  | zero =>
      intro v h
      rw [distLe_zero_iff] at h
      subst h
      exact vertColor_source hN y
  | succ k ih =>
      intro v h
      rcases (distLe_succ_iff _ k _ _).mp h with h | ⟨w, h1, h2⟩
      · exact ih v h
      · have hw := ih w h1
        dsimp only [cutToDirGeneralAssign] at h2
        rw [stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos, hw, Bool.false_or] at h2
        simpa using h2

/-- **Cut graphs are rejected.** Every directed cut graph `cutToDirGeneralAssign hN y` satisfies
`distConnFn N hn k = false` for every distance bound `k`. -/
theorem distConnFn_cutToDirGeneralAssign {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (hn : 2 ≤ N) (k : Nat) (y : YDom (L - 1) W) :
    distConnFn N hn k (cutToDirGeneralAssign hN y) = false := by
  cases h : distConnFn N hn k (cutToDirGeneralAssign hN y) with
  | false => rfl
  | true =>
      have hc := distLe_cutToDirGeneralAssign_color hN hn y k (stSink N hn) h
      have hs := vertColor_sink hN y
      rw [hc] at hs
      cases hs

/-! ## Section 2: Savitch Formula Upper Bound `n^{O(log k)}` -/

/-- Right-nested disjunction of a list of monotone formulas, without a constant leaf when the
list is nonempty (`[] ↦ false`, `[φ] ↦ φ`, `φ :: ψ :: rest ↦ φ ∨ (ψ ∨ ...)`). -/
def orFormulaList {m : Nat} : List (MonoFormula m) → MonoFormula m
  | [] => .const false
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (orFormulaList (ψ :: rest))

/-- `orFormulaList fs` evaluates to the disjunction of the evaluations of `fs`. -/
theorem orFormulaList_eval {m : Nat} (z : Assignment m) :
    ∀ fs : List (MonoFormula m), (orFormulaList fs).eval z = fs.any (fun φ => φ.eval z)
  | [] => rfl
  | [φ] => by simp [orFormulaList]
  | φ :: ψ :: rest => by
      simp only [orFormulaList, MonoFormula.eval, orFormulaList_eval z (ψ :: rest), List.any_cons]

/-- On a nonempty list, the leaf size of `orFormulaList fs` is the sum of the leaf sizes. -/
theorem orFormulaList_leafSize {m : Nat} :
    ∀ fs : List (MonoFormula m), fs ≠ [] →
      monoLeafSize (orFormulaList fs) = (fs.map monoLeafSize).sum
  | [], h => absurd rfl h
  | [φ], _ => by simp [orFormulaList]
  | φ :: ψ :: rest, _ => by
      have ih := orFormulaList_leafSize (ψ :: rest) (List.cons_ne_nil _ _)
      simp only [orFormulaList, monoLeafSize] at ih ⊢
      rw [ih]
      simp only [List.map_cons, List.sum_cons]

/-- Savitch's midpoint recursion for distance-`k` reachability: `R_{≤0}(u, v) = [u = v]`,
`R_{≤1}(u, v) = [u = v] ∨ x_{uv}` (a single leaf), and for `k ≥ 2`
`R_{≤k}(u, v) = ⋁_w R_{≤⌈k/2⌉}(u, w) ∧ R_{≤k - ⌈k/2⌉}(w, v)`. -/
def savitchDistFormula (n : Nat) : Nat → Fin n → Fin n → MonoFormula (n * n)
  | 0, u, v => .const (decide (u = v))
  | 1, u, v => if u = v then .const true else .var (stEdgeIdx n u v)
  | k + 2, u, v =>
      orFormulaList ((List.finRange n).map fun w =>
        .and (savitchDistFormula n ((k + 3) / 2) u w)
          (savitchDistFormula n (k + 2 - (k + 3) / 2) w v))
termination_by k _ _ => k
decreasing_by all_goals omega

/-- Correctness of the Savitch formula: `(savitchDistFormula n k u v).eval z = distLe z k u v`. -/
theorem savitchDistFormula_eval {n : Nat} (z : Assignment (n * n)) :
    ∀ (k : Nat) (u v : Fin n), (savitchDistFormula n k u v).eval z = distLe z k u v
  | 0, u, v => by
      rw [savitchDistFormula]; rfl
  | 1, u, v => by
      rw [savitchDistFormula, distLe_one]
      by_cases h : u = v
      · simp [h, MonoFormula.eval]
      · simp [h, MonoFormula.eval]
  | k + 2, u, v => by
      have ih1 := savitchDistFormula_eval z ((k + 3) / 2)
      have ih2 := savitchDistFormula_eval z (k + 2 - (k + 3) / 2)
      rw [savitchDistFormula, orFormulaList_eval, List.any_map]
      have hab : (k + 3) / 2 + (k + 2 - (k + 3) / 2) = k + 2 := by omega
      have hadd := distLe_add z ((k + 3) / 2) (k + 2 - (k + 3) / 2) u v
      rw [hab] at hadd
      rw [hadd]
      congr 1
      funext w
      simp only [Function.comp, MonoFormula.eval, ih1, ih2]
termination_by k _ _ => k
decreasing_by all_goals omega

/-- Sum bound over a mapped list: if every term is at most `c`, the sum is at most
`length * c`. -/
theorem list_sum_map_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
      have h1 := h a List.mem_cons_self
      have h2 := list_sum_map_le f c l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Leaf-size bound for the Savitch formula: `monoLeafSize ≤ (2 * n) ^ Nat.clog 2 k`. -/
theorem savitchDistFormula_leafSize {n : Nat} (hn : 1 ≤ n) :
    ∀ (k : Nat) (u v : Fin n), monoLeafSize (savitchDistFormula n k u v) ≤ (2 * n) ^ Nat.clog 2 k
  | 0, u, v => by rw [savitchDistFormula]; simp [monoLeafSize]
  | 1, u, v => by
      rw [savitchDistFormula]
      by_cases h : u = v
      · simp [h, monoLeafSize]
      · simp [h, monoLeafSize]
  | k + 2, u, v => by
      have ih1 := savitchDistFormula_leafSize hn ((k + 3) / 2)
      have ih2 := savitchDistFormula_leafSize hn (k + 2 - (k + 3) / 2)
      have hclog : Nat.clog 2 (k + 2) = Nat.clog 2 ((k + 3) / 2) + 1 := by
        rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < k + 2),
          show (k + 2 + 2 - 1) / 2 = (k + 3) / 2 by omega]
      have hpos : 0 < 2 * n := by omega
      let B := (2 * n) ^ Nat.clog 2 ((k + 3) / 2)
      have hB2 : ∀ (a c : Fin n),
          monoLeafSize (savitchDistFormula n (k + 2 - (k + 3) / 2) a c) ≤ B := by
        intro a c
        refine Nat.le_trans (ih2 a c) (Nat.pow_le_pow_right hpos ?_)
        exact Nat.clog_mono_right 2 (by omega)
      have hne : ((List.finRange n).map fun w =>
          (MonoFormula.and (savitchDistFormula n ((k + 3) / 2) u w)
            (savitchDistFormula n (k + 2 - (k + 3) / 2) w v))) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
        omega
      rw [savitchDistFormula, orFormulaList_leafSize _ hne, List.map_map]
      have hsum := list_sum_map_le
        (monoLeafSize ∘ fun w => (MonoFormula.and (savitchDistFormula n ((k + 3) / 2) u w)
            (savitchDistFormula n (k + 2 - (k + 3) / 2) w v))) (2 * B) (List.finRange n)
        (fun w _ => by
          simp only [Function.comp, monoLeafSize]
          have := ih1 u w
          have := hB2 w v
          omega)
      rw [List.length_finRange] at hsum
      calc _ ≤ n * (2 * B) := hsum
        _ = (2 * n) * B := by ring
        _ = (2 * n) ^ Nat.clog 2 (k + 2) := by rw [hclog, Nat.pow_succ, Nat.mul_comm]
termination_by k _ _ => k
decreasing_by all_goals omega

/-- **Savitch Formula Upper Bound.** For every `n ≥ 2` and `k`, there is a monotone formula
computing distance-`k` `s-t` connectivity with leaf size at most `(2 * n) ^ Nat.clog 2 k`, i.e.
`n^{O(log k)}`. -/
theorem distConn_formula_ub (n : Nat) (hn : 2 ≤ n) (k : Nat) :
    ∃ φ : MonoFormula (n * n), (∀ z, φ.eval z = distConnFn n hn k z) ∧
      monoLeafSize φ ≤ (2 * n) ^ Nat.clog 2 k :=
  ⟨savitchDistFormula n k (stSource n hn) (stSink n hn),
    fun z => savitchDistFormula_eval z k _ _,
    savitchDistFormula_leafSize (by omega) k _ _⟩

/-! ## Section 3: Monotone Circuit Upper Bound `O(n³ log k)` via Repeated Matrix Products -/

/-- Emit the conjunction wires `A u w ∧ B w v` for every `w ∈ ws`, recording size, semantics,
and depth. -/
private def buildProdPairs {m S : Nat} (A B : Fin S → Fin S → MonoWire m) (u v : Fin S) :
    (b : MonoBuilder m) → (ws : List (Fin S)) →
    (∀ a c, (A a c).valid b.gates.length = true) →
    (∀ a c, (B a c).valid b.gates.length = true) →
    { p : MonoBuilder m × List (MonoWire m) //
      p.2.length = ws.length ∧
      (∀ x ∈ p.2, x.valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire m), w.valid b.gates.length = true →
        (∀ z : Assignment m,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w =
          wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment m,
        (p.2.any fun x => x.eval z (evalMonoGates z p.1.gates [])) =
          ws.any fun w => (A u w).eval z (evalMonoGates z b.gates []) &&
            (B w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ D : Nat, (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (A a c) ≤ D) →
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (B a c) ≤ D) →
        ∀ x ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) x ≤ D + 1 }
  | b, [], _, _ => by
      refine ⟨(b, []), rfl, ?_, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro _ h; cases h
      · intro _ _ _ _ h; cases h
  | b, w :: ws, hA, hB => by
      have hg : (MonoGate.and (A u w) (B w v)).valid b.gates.length = true :=
        Bool.and_eq_true_iff.mpr ⟨hA u w, hB w v⟩
      let e := b.emit (.and (A u w) (B w v)) hg
      have he := b.emit_spec (.and (A u w) (B w v)) hg
      have hlen1 : b.gates.length ≤ e.1.gates.length := by rw [he.1]; exact Nat.le_succ _
      have hA1 : ∀ a c, (A a c).valid e.1.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen1 (hA a c)
      have hB1 : ∀ a c, (B a c).valid e.1.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen1 (hB a c)
      obtain ⟨⟨b2, rest⟩, hlen2, hval2, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        buildProdPairs A B u v e.1 ws hA1 hB1
      dsimp only at hlen2 hval2 hmono2 hsz2 hpres2 hev2 hdep2
      refine ⟨(b2, e.2 :: rest), by simp [hlen2], ?_, Nat.le_trans hlen1 hmono2, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact MonoWire.valid_mono hmono2 he.2.1
        · exact hval2 x hx'
      · have he1 : e.1.gates.length = b.gates.length + 1 := he.1
        simp only [List.length_cons] at hsz2 ⊢; omega
      · intro x hxb
        have hxe : x.valid e.1.gates.length = true := MonoWire.valid_mono hlen1 hxb
        exact ⟨fun z => ((hpres2 x hxe).1 z).trans (he.2.2.1 z x hxb),
          (hpres2 x hxe).2.trans (he.2.2.2.1 x hxb)⟩
      · intro z
        simp only [List.any_cons]
        rw [hev2 z]
        have he2_eq : e.2.eval z (evalMonoGates z b2.gates []) =
            ((A u w).eval z (evalMonoGates z b.gates []) &&
              (B w v).eval z (evalMonoGates z b.gates [])) := by
          rw [(hpres2 e.2 he.2.1).1 z, he.2.2.2.2.1 z]
          rfl
        have hws_eq : (ws.any fun w' =>
            (A u w').eval z (evalMonoGates z e.1.gates []) &&
              (B w' v).eval z (evalMonoGates z e.1.gates [])) =
            (ws.any fun w' =>
              (A u w').eval z (evalMonoGates z b.gates []) &&
                (B w' v).eval z (evalMonoGates z b.gates [])) :=
          congrArg (List.any ws) (funext fun w' => by
            rw [he.2.2.1 z (A u w') (hA u w'), he.2.2.1 z (B w' v) (hB w' v)])
        rw [he2_eq, hws_eq]
      · intro D hDA hDB x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [(hpres2 e.2 he.2.1).2, he.2.2.2.2.2]
          dsimp only [gateDepth]
          have h1 := hDA u w
          have h2 := hDB w v
          omega
        · refine hdep2 D (fun a c => ?_) (fun a c => ?_) x hx'
          · rw [he.2.2.2.1 (A a c) (hA a c)]; exact hDA a c
          · rw [he.2.2.2.1 (B a c) (hB a c)]; exact hDB a c

/-- Build the Boolean matrix product `(A ∘ B)(u, v) = ⋁_w A(u, w) ∧ B(w, v)` over a list `ps` of
entry positions, each entry costing `≤ 2 * S` gates and `≤ Nat.log 2 (S + 1) + 2` extra depth. -/
private def buildProdLayerAux {m S : Nat} (A B : Fin S → Fin S → MonoWire m) :
    (b : MonoBuilder m) → (ps : List (Fin S × Fin S)) →
    (∀ a c, (A a c).valid b.gates.length = true) →
    (∀ a c, (B a c).valid b.gates.length = true) →
    { p : MonoBuilder m × (Fin S → Fin S → MonoWire m) //
      (∀ a c, (p.2 a c).valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ps.length * (2 * S) ∧
      (∀ (w : MonoWire m), w.valid b.gates.length = true →
        (∀ z : Assignment m,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w =
          wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ (z : Assignment m) (u v : Fin S), (u, v) ∈ ps →
        (p.2 u v).eval z (evalMonoGates z p.1.gates []) =
          (List.finRange S).any fun w =>
            (A u w).eval z (evalMonoGates z b.gates []) &&
              (B w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ D : Nat, (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (A a c) ≤ D) →
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (B a c) ≤ D) →
        ∀ u v, (u, v) ∈ ps →
          wireDepth (evalMonoGateDepths p.1.gates []) (p.2 u v) ≤
            D + (Nat.log 2 (S + 1) + 2) }
  | b, [], _, _ => by
      refine ⟨(b, fun _ _ => .const false), fun _ _ => rfl, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ _ _ h; cases h
  | b, (u, v) :: ps, hA, hB => by
      obtain ⟨⟨b1, ws1⟩, hws1_len, hws1_val, hmono1, hsz1, hpres1, hev1, hdep1⟩ :=
        buildProdPairs A B u v b (List.finRange S) hA hB
      dsimp only at hws1_len hws1_val hmono1 hsz1 hpres1 hev1 hdep1
      obtain ⟨⟨b2, out_uv⟩, hout_val, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        b1.balancedOr ws1 hws1_val
      dsimp only at hout_val hmono2 hsz2 hpres2 hev2 hdep2
      have hlen12 : b.gates.length ≤ b2.gates.length := Nat.le_trans hmono1 hmono2
      have hA2 : ∀ a c, (A a c).valid b2.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen12 (hA a c)
      have hB2 : ∀ a c, (B a c).valid b2.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen12 (hB a c)
      obtain ⟨⟨b3, fn3⟩, hfn3_val, hmono3, hsz3, hpres3, hev3, hdep3⟩ :=
        buildProdLayerAux A B b2 ps hA2 hB2
      dsimp only at hfn3_val hmono3 hsz3 hpres3 hev3 hdep3
      let fn : Fin S → Fin S → MonoWire m := fun a c =>
        if a = u ∧ c = v then out_uv else fn3 a c
      have hpres12 : ∀ (w : MonoWire m), w.valid b.gates.length = true →
          (∀ z : Assignment m,
            w.eval z (evalMonoGates z b2.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b2.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwb1 : w.valid b1.gates.length = true := MonoWire.valid_mono hmono1 hwb
        exact ⟨fun z => ((hpres2 w hwb1).1 z).trans ((hpres1 w hwb).1 z),
          (hpres2 w hwb1).2.trans (hpres1 w hwb).2⟩
      have hpres13 : ∀ (w : MonoWire m), w.valid b.gates.length = true →
          (∀ z : Assignment m,
            w.eval z (evalMonoGates z b3.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b3.gates []) w =
            wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwb2 : w.valid b2.gates.length = true := MonoWire.valid_mono hlen12 hwb
        exact ⟨fun z => ((hpres3 w hwb2).1 z).trans ((hpres12 w hwb).1 z),
          (hpres3 w hwb2).2.trans ((hpres12 w hwb).2)⟩
      refine ⟨(b3, fn), ?_, Nat.le_trans hlen12 hmono3, ?_, hpres13, ?_, ?_⟩
      · intro a c
        dsimp only [fn]
        split
        · exact MonoWire.valid_mono hmono3 hout_val
        · exact hfn3_val a c
      · rw [List.length_finRange] at hws1_len hsz1
        rw [hws1_len] at hsz2
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsz3 ⊢
        omega
      · intro z a c hac
        dsimp only [fn]
        by_cases hEq : a = u ∧ c = v
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [(hpres3 out_uv hout_val).1 z, hev2 z, hev1 z]
        · simp only [hEq, ↓reduceIte]
          have hac' : (a, c) ∈ ps := by
            rcases List.mem_cons.mp hac with h | h
            · cases h; exact False.elim (hEq ⟨rfl, rfl⟩)
            · exact h
          rw [hev3 z a c hac']
          exact congrArg (List.any (List.finRange S)) (funext fun w => by
            rw [(hpres12 (A a w) (hA a w)).1 z, (hpres12 (B w c) (hB w c)).1 z])
      · intro D hDA hDB a c hac
        dsimp only [fn]
        by_cases hEq : a = u ∧ c = v
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [(hpres3 out_uv hout_val).2]
          have hdep_ws1 := hdep1 D hDA hDB
          have hdep_out := hdep2 (D + 1) hdep_ws1
          rw [hws1_len, List.length_finRange] at hdep_out
          omega
        · simp only [hEq, ↓reduceIte]
          have hac' : (a, c) ∈ ps := by
            rcases List.mem_cons.mp hac with h | h
            · cases h; exact False.elim (hEq ⟨rfl, rfl⟩)
            · exact h
          refine hdep3 D (fun a' c' => ?_) (fun a' c' => ?_) a c hac'
          · rw [(hpres12 (A a' c') (hA a' c')).2]; exact hDA a' c'
          · rw [(hpres12 (B a' c') (hB a' c')).2]; exact hDB a' c'

/-- The list of all `S * S` matrix positions `(u, v)`. -/
private def allPairs (S : Nat) : List (Fin S × Fin S) :=
  (List.finRange S).flatMap fun u => (List.finRange S).map fun v => (u, v)

private theorem allPairs_length (S : Nat) : (allPairs S).length = S * S := by
  dsimp only [allPairs]
  have hfl : ∀ (l : List (Fin S)),
      (l.flatMap fun u => (List.finRange S).map fun v => (u, v)).length = l.length * S := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map,
          List.length_finRange, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  rw [hfl, List.length_finRange]

private theorem mem_allPairs {S : Nat} (u v : Fin S) : (u, v) ∈ allPairs S :=
  List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩

/-- Full Boolean matrix product `A ∘ B` with `≤ S * S * (2 * S)` new gates and
`≤ Nat.log 2 (S + 1) + 2` extra depth. -/
private def buildProduct {m S : Nat} (b : MonoBuilder m) (A B : Fin S → Fin S → MonoWire m)
    (hA : ∀ a c, (A a c).valid b.gates.length = true)
    (hB : ∀ a c, (B a c).valid b.gates.length = true) :
    { p : MonoBuilder m × (Fin S → Fin S → MonoWire m) //
      (∀ a c, (p.2 a c).valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + S * S * (2 * S) ∧
      (∀ (w : MonoWire m), w.valid b.gates.length = true →
        (∀ z : Assignment m,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w =
          wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ (z : Assignment m) (u v : Fin S),
        (p.2 u v).eval z (evalMonoGates z p.1.gates []) =
          (List.finRange S).any fun w =>
            (A u w).eval z (evalMonoGates z b.gates []) &&
              (B w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ D : Nat, (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (A a c) ≤ D) →
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (B a c) ≤ D) →
        ∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2 u v) ≤
          D + (Nat.log 2 (S + 1) + 2) } := by
  obtain ⟨p, hval, hmono, hsz, hpres, hev, hdep⟩ := buildProdLayerAux A B b (allPairs S) hA hB
  refine ⟨p, hval, hmono, ?_, hpres, fun z u v => hev z u v (mem_allPairs u v),
    fun D hDA hDB u v => hdep D hDA hDB u v (mem_allPairs u v)⟩
  rw [allPairs_length] at hsz
  exact hsz

/-- Base reachability matrix `R_{≤1}(u, v) = [u = v] ∨ x_{uv}` as wires (no gates needed). -/
private def baseHi (n : Nat) (u v : Fin n) : MonoWire (n * n) :=
  if u = v then .const true else .var (stEdgeIdx n u v)

/-- Base reachability matrix `R_{≤0}(u, v) = [u = v]` as constant wires. -/
private def baseLo (n : Nat) (u v : Fin n) : MonoWire (n * n) :=
  .const (decide (u = v))

/-- Fuel-indexed builder: for `1 ≤ k ≤ 2 ^ j`, produce wires for the pair of reachability
matrices `(R_{≤k}, R_{≤k-1})` using `≤ j * (2 * (n * n * (2 * n)))` gates and depth
`≤ j * (Nat.log 2 (n + 1) + 2)`. Each fuel step halves `k` to `c = ⌈k / 2⌉` and performs two
matrix products from `(R_{≤c}, R_{≤c-1})`. -/
private def buildDistPair (n : Nat) :
    (j k : Nat) → 1 ≤ k → k ≤ 2 ^ j →
    { p : MonoBuilder (n * n) × (Fin n → Fin n → MonoWire (n * n)) ×
        (Fin n → Fin n → MonoWire (n * n)) //
      (∀ a c, (p.2.1 a c).valid p.1.gates.length = true) ∧
      (∀ a c, (p.2.2 a c).valid p.1.gates.length = true) ∧
      p.1.gates.length ≤ j * (2 * (n * n * (2 * n))) ∧
      (∀ (z : Assignment (n * n)) (u v : Fin n),
        (p.2.1 u v).eval z (evalMonoGates z p.1.gates []) = distLe z k u v) ∧
      (∀ (z : Assignment (n * n)) (u v : Fin n),
        (p.2.2 u v).eval z (evalMonoGates z p.1.gates []) = distLe z (k - 1) u v) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.1 u v) ≤
        j * (Nat.log 2 (n + 1) + 2)) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.2 u v) ≤
        j * (Nat.log 2 (n + 1) + 2)) }
  | j, k, hk1, hkj =>
    if hk : k = 1 then by
      subst hk
      refine ⟨(MonoBuilder.empty _, baseHi n, baseLo n), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a c; dsimp only [baseHi]; split <;> rfl
      · intro a c; rfl
      · dsimp only [MonoBuilder.empty]; simp
      · intro z u v
        rw [distLe_one]
        dsimp only [baseHi]
        by_cases h : u = v
        · simp [h, MonoWire.eval]
        · simp [h, MonoWire.eval]
      · intro z u v; rfl
      · intro u v; dsimp only [baseHi]; split <;> simp [wireDepth]
      · intro u v; simp [baseLo, wireDepth]
    else
      match j, hkj with
      | 0, hkj => by simp at hkj; omega
      | j + 1, hkj => by
        let c := (k + 1) / 2
        have hc1 : 1 ≤ c := by omega
        have hcj : c ≤ 2 ^ j := by
          have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        obtain ⟨⟨b0, H, Lo⟩, hHv, hLv, hsz0, hHev, hLev, hHd, hLd⟩ := buildDistPair n j c hc1 hcj
        dsimp only at hHv hLv hsz0 hHev hLev hHd hLd
        let X : Fin n → Fin n → MonoWire (n * n) := if k % 2 = 0 then H else Lo
        have hXv : ∀ a c', (X a c').valid b0.gates.length = true := by
          intro a c'; dsimp only [X]; split
          · exact hHv a c'
          · exact hLv a c'
        have hXev : ∀ (z : Assignment (n * n)) (u v : Fin n),
            (X u v).eval z (evalMonoGates z b0.gates []) = distLe z (k - c) u v := by
          intro z u v; dsimp only [X]; split
          · rw [hHev z u v]; congr 1; omega
          · rw [hLev z u v]; congr 1; omega
        have hXd : ∀ u v, wireDepth (evalMonoGateDepths b0.gates []) (X u v) ≤
            j * (Nat.log 2 (n + 1) + 2) := by
          intro u v; dsimp only [X]; split
          · exact hHd u v
          · exact hLd u v
        obtain ⟨⟨b1, Hi'⟩, hHi_v, hmono1, hsz1, hpres1, hHi_ev, hHi_d⟩ :=
          buildProduct b0 H X hHv hXv
        dsimp only at hHi_v hmono1 hsz1 hpres1 hHi_ev hHi_d
        have hXv1 : ∀ a c', (X a c').valid b1.gates.length = true := fun a c' =>
          MonoWire.valid_mono hmono1 (hXv a c')
        have hLv1 : ∀ a c', (Lo a c').valid b1.gates.length = true := fun a c' =>
          MonoWire.valid_mono hmono1 (hLv a c')
        obtain ⟨⟨b2, Lo'⟩, hLo_v, hmono2, hsz2, hpres2, hLo_ev, hLo_d⟩ :=
          buildProduct b1 X Lo hXv1 hLv1
        dsimp only at hLo_v hmono2 hsz2 hpres2 hLo_ev hLo_d
        refine ⟨(b2, Hi', Lo'), ?_, hLo_v, ?_, ?_, ?_, ?_, ?_⟩
        · intro a c'; exact MonoWire.valid_mono hmono2 (hHi_v a c')
        · change b2.gates.length ≤ (j + 1) * (2 * (n * n * (2 * n)))
          rw [Nat.add_mul, Nat.one_mul]
          have h2 : 2 * (n * n * (2 * n)) = n * n * (2 * n) + n * n * (2 * n) := by ring
          omega
        · intro z u v
          rw [(hpres2 (Hi' u v) (hHi_v u v)).1 z, hHi_ev z u v]
          have hadd := distLe_add z c (k - c) u v
          have hck : c + (k - c) = k := by omega
          rw [hck] at hadd
          rw [hadd]
          exact congrArg (List.any (List.finRange n)) (funext fun w => by
            rw [hHev z u w, hXev z w v])
        · intro z u v
          rw [hLo_ev z u v]
          have hadd := distLe_add z (k - c) (c - 1) u v
          have hck : k - c + (c - 1) = k - 1 := by omega
          rw [hck] at hadd
          rw [hadd]
          exact congrArg (List.any (List.finRange n)) (funext fun w => by
            rw [(hpres1 (X u w) (hXv u w)).1 z, (hpres1 (Lo w v) (hLv w v)).1 z,
              hXev z u w, hLev z w v])
        · intro u v
          rw [(hpres2 (Hi' u v) (hHi_v u v)).2]
          have := hHi_d (j * (Nat.log 2 (n + 1) + 2)) hHd hXd u v
          rw [Nat.add_mul, Nat.one_mul]
          exact this
        · intro u v
          have hXd1 : ∀ a c', wireDepth (evalMonoGateDepths b1.gates []) (X a c') ≤
              j * (Nat.log 2 (n + 1) + 2) := fun a c' => by
            rw [(hpres1 (X a c') (hXv a c')).2]; exact hXd a c'
          have hLd1 : ∀ a c', wireDepth (evalMonoGateDepths b1.gates []) (Lo a c') ≤
              j * (Nat.log 2 (n + 1) + 2) := fun a c' => by
            rw [(hpres1 (Lo a c') (hLv a c')).2]; exact hLd a c'
          have := hLo_d (j * (Nat.log 2 (n + 1) + 2)) hXd1 hLd1 u v
          rw [Nat.add_mul, Nat.one_mul]
          exact this

/-- **Monotone Circuit Upper Bound `O(n³ log k)` and Depth `O(log k · log n)`.**
For every `n ≥ 2` and every distance bound `k`, there is a well-formed `MonotoneCircuit (n * n)`
computing `distConnFn n hn k` with at most `4 * n ^ 3 * Nat.clog 2 k` gates and DAG depth at most
`Nat.clog 2 k * (Nat.log 2 (n + 1) + 2)`. -/
theorem distConn_circuit_ub (n : Nat) (hn : 2 ≤ n) (k : Nat) :
    ∃ C : MonotoneCircuit (n * n), ComputesMonoFn C (distConnFn n hn k) ∧
      C.size ≤ 4 * n ^ 3 * Nat.clog 2 k ∧
      circuitDepth C ≤ Nat.clog 2 k * (Nat.log 2 (n + 1) + 2) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨⟨[], .const false⟩, ⟨⟨rfl, fun i hi => by cases hi⟩, fun z => ?_⟩, by
      simp [MonotoneCircuit.size], by simp [circuitDepth, wireDepth]⟩
    rw [distConnFn_zero]
    rfl
  · have hk1 : 1 ≤ k := by omega
    let j := Nat.clog 2 k
    have hkj : k ≤ 2 ^ j := Nat.le_pow_clog (by decide) k
    obtain ⟨⟨b, Hi, Lo⟩, hHv, _, hsz, hHev, _, hHd, _⟩ := buildDistPair n j k hk1 hkj
    dsimp only at hHv hsz hHev hHd
    refine ⟨b.toCircuit (Hi (stSource n hn) (stSink n hn)), ⟨b.toCircuit_wellFormed _ (hHv _ _),
      fun z => hHev z _ _⟩, ?_, hHd _ _⟩
    change b.gates.length ≤ _
    have hcube : 2 * (n * n * (2 * n)) = 4 * n ^ 3 := by ring
    rw [hcube] at hsz
    calc b.gates.length ≤ j * (4 * n ^ 3) := hsz
      _ = 4 * n ^ 3 * Nat.clog 2 k := Nat.mul_comm _ _

end PNP.RossmanDistConnCircuitCore
