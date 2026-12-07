/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RossmanPathsetFormulaMeasureCore
import PNP.KWPathCutRoundElimination

/-!
# `n^{Ω(log k)}` Monotone Formula Lower Bounds for Distance-`k` Connectivity

This module proves the lower-bound side of the formula/circuit gap for small distance
connectivity studied by Benjamin Rossman (*STOC 2014*, pp. 203–212,
doi:10.1145/2591796.2591828; *SIAM J. Comput.* 47(5):1986–2028, 2018,
doi:10.1137/15m1027310), in the **monotone** setting, and isolates the non-monotone
bounded-depth theorem of that paper as an explicit, separately named hypothesis.

1. **Separators Yield Path–Cut Protocols (`separates_to_dirPathCut`):**
   - Any monotone formula that accepts all Karchmer–Wigderson path graphs and rejects all directed
     cut graphs on `N ≥ layeredNumVerts L W` vertices compiles, without depth loss, into a
     deterministic protocol for the directed path–cut game `SolvesDirPathCut L W`. The proof is the
     monotone Karchmer–Wigderson simulation; it only uses the two separation properties, so it
     applies to distance-`k` connectivity for every `k ≥ L`.

2. **Unconditional Depth and Size Lower Bounds (Explicit Parameters):**
   - With `L = 2 ^ j` layers and width `W = M ^ 5` (`256 * (2 ^ j - 1) ≤ M`), the round-elimination
     theorem `kw_dirPathCut_round_elimination` gives `j * Nat.log 2 M ≤ 2 * φ.depth` for every
     separator (`separates_depth_lb`), and monotone Spira balancing turns this into
     `2 ^ (j * Nat.log 2 M) ≤ 1024 * monoLeafSize φ ^ 8` (`separates_leafSize_lb`).
   - The same bound holds for the path–cut separation complexity of
     `PNP.RossmanPathsetFormulaMeasureCore` (`pathCutComplexity_lb`) and for every monotone formula
     or well-formed monotone circuit computing `distConnFn n hn k` with `2 ^ j ≤ k`
     (`distConn_monotone_depth_lb`, `distConn_monotone_leafSize_lb`,
     `distConn_monotone_circuit_depth_lb`).

3. **Unconditional `n^{Ω(log k)}` Form (`k ≥ 2`, `6 * Nat.log 2 k + 41 ≤ Nat.log 2 n`):**
   - `distConn_monotone_depth_lb_asymp`: `Nat.log 2 k * Nat.log 2 n ≤ 12 * φ.depth`, and the same for
     `circuitDepth` of monotone circuits (`distConn_monotone_circuit_depth_lb_asymp`).
   - `distConn_monotone_leafSize_lb_asymp`: `n ^ Nat.log 2 k ≤ (1024 * monoLeafSize φ ^ 8) ^ 6`, i.e.
     `monoLeafSize φ ≥ n^{(log₂ k) / 48} / 2^{5/4}`. Together with the Savitch bound
     `(2 * n) ^ Nat.clog 2 k` this pins the monotone formula complexity at `n^{Θ(log k)}` throughout
     the range `6 * Nat.log 2 k + 41 ≤ Nat.log 2 n` (roughly `k ≤ n^{1/6} / 2^7`), which contains
     the small-distance regime `k ≤ log n` for `n ≥ 2 ^ 128`.
   - `pathCutComplexity_lb_asymp`: inside every such instance there is a layered sub-instance of
     length `L ≤ k` whose complete pathset has separation complexity `n^{Ω(log k)}`.

4. **Bounded-Depth De Morgan Formulas and Rossman's Theorem (Interface):**
   - `DMFormula` is the class of De Morgan formulas (literals and constants at the leaves, binary
     `∧`/`∨`), `DMFormula.acDepth` is the unbounded fan-in (alternation) depth obtained by merging
     chains of equal gates, and `DMFormula.leafSize` is the number of leaves.
   - `RossmanBoundedDepthDistConnLB` states the main theorem of the paper as recorded in its
     abstract: for `k ≤ log log n` and depth `d ≤ log n / (log log n)^{O(1)}`, De Morgan formulas
     of depth `d` computing distance-`k` connectivity have size `n^{Ω(log k)}`. It is **not proved
     here**; its proof uses Rossman's pathset-complexity lower bound for random layered graphs,
     which this development does not formalize.
   - Unconditional non-monotone depth-2 case: `dnf_term_count_lb` shows that every DNF (with
     negated literals allowed) computing distance-`k` connectivity with `2 ≤ L ≤ k` has at least
     `W ^ (L - 1)` terms, because every layered path needs a term containing all of its edges
     positively (removing one edge leaves a subgraph of a cut graph).
   - Unconditional partial evidence: `rossmanBoundedDepth_negationFree` proves the conclusion of the
     interface for every negation-free formula, of any depth, in the same parameter range, and
     `rossmanBoundedDepth_superpoly` derives the conditional super-polynomial consequence.

**Scope.** Sections 1–3 and the DNF bound of Section 4 are unconditional and use only Lean's
standard axioms.
For *general* (unbounded-depth) De Morgan formulas no super-polynomial lower bound for distance
connectivity is known: such a bound would separate `NC¹` from `NL`.

## Related Mechanizations

- `PNP.KWPathCutRoundElimination` proves the path–cut round-elimination theorem.
- `PNP.STConnMonotoneDepthLowerBound` derives the `Ω(log² N)` monotone depth bound for unbounded
  `s-t` connectivity from the same theorem; this module transfers it to bounded distance.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RossmanDistConnFormulaLowerBound

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneKWAndRazborovBarrier
  (MonoFormula monoFormulaToKW monoFormulaToKW_depth monoFormulaToKW_solves)
open PNP.MonotoneNCHierarchyCore
  (ComputesMonoFn circuitDepth circuitToMonoFormula circuitToMonoFormula_eval
    circuitToMonoFormula_depth_le)
open PNP.SemiMonotoneKRWComposition (monoLeafSize monoLeafSize_pos mono_spira_balance)
open PNP.STConnMonotoneKWGameCore
  (stEdgeIdx stEdgeSrc stEdgeDst stEdgeSrc_stEdgeIdx stEdgeDst_stEdgeIdx layeredNumVerts
    layeredNumVerts_ge_two pathVert vertColor pathToGeneralAssign cutToDirGeneralAssign
    generalEdgeLayer generalEdgeLayer_pathEdge SolvesDirPathCut SolvesDirPathCutEdge
    compileKWToBinComm compileKWToBinComm_eval mapProtocolOut mapProtocolOut_depth
    solvesDirPathCutEdge_to_layer layeredVert layeredVert_inj layeredVert_ne_endpoints
    stEdgeIdx_inj vertColor_pathVert pathColorAt)
open PNP.KWPathCutRoundElimination (kw_dirPathCut_round_elimination)
open PNP.PyramidPebblingAndDARTCore (BinCommProtocol)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.RossmanDistConnCircuitCore
  (distConnFn distConnFn_monotone distConnFn_pathToGeneralAssign distConnFn_cutToDirGeneralAssign)
open PNP.RossmanPathsetFormulaMeasureCore
  (Pathset Cutset Separates separates_of_eval_eq separates_of_computes pathCutComplexity
    pathCutComplexity_spec pathCutComplexity_cover_le)

/-! ## Section 1: Separators Yield Path–Cut Protocols -/

/-- **Monotone Karchmer–Wigderson simulation for separators.** A monotone formula on
`N ≥ layeredNumVerts L W` vertices that accepts every path graph and rejects every directed cut
graph yields a deterministic protocol of depth `≤ φ.depth` solving `SolvesDirPathCut L W`. -/
theorem separates_to_dirPathCut {L W N : Nat} (hL : 2 ≤ L) (hW : 1 ≤ W)
    (hN : layeredNumVerts L W ≤ N) (φ : MonoFormula (N * N))
    (hsep : Separates hN φ (Set.univ : Pathset L W) (Set.univ : Cutset L W)) :
    ∃ P : BinCommProtocol (XDom (L - 1) W) (YDom (L - 1) W) (Fin L),
      P.depth ≤ φ.depth ∧ SolvesDirPathCut L W P := by
  have hge2 : 2 ≤ N := Nat.le_trans (layeredNumVerts_ge_two L W) hN
  have hpos : 0 < N := by omega
  have hvars : 0 < N * N := Nat.mul_pos hpos hpos
  let π := monoFormulaToKW hvars φ
  let dec : Fin (N * N) → Fin L × Fin N × Fin N := fun e =>
    (generalEdgeLayer hL hW hN e, stEdgeSrc hpos e, stEdgeDst hpos e)
  let P := compileKWToBinComm (pathToGeneralAssign hN) (cutToDirGeneralAssign hN) dec π
  have hedge : SolvesDirPathCutEdge hN P := by
    intro x y
    have hsol := monoFormulaToKW_solves hvars φ
    have hx : φ.eval (pathToGeneralAssign hN x) = true := hsep.1 x (Set.mem_univ _)
    have hy : (!φ.eval (cutToDirGeneralAssign hN y)) = true := by
      rw [hsep.2 y (Set.mem_univ _)]; rfl
    obtain ⟨hA, hB⟩ := hsol (pathToGeneralAssign hN x) (cutToDirGeneralAssign hN y) hx hy
    let e := π.run (pathToGeneralAssign hN x) (cutToDirGeneralAssign hN y)
    change pathToGeneralAssign hN x e = true at hA
    change cutToDirGeneralAssign hN y e = false at hB
    dsimp only [pathToGeneralAssign] at hA
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hA
    have heq : e = stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1)) :=
      of_decide_eq_true hi
    have hlay : generalEdgeLayer hL hW hN e = i := by
      rw [heq]; exact generalEdgeLayer_pathEdge hL hW hN x i
    have hsrc : stEdgeSrc hpos e = pathVert hN x i.val := by
      rw [heq, stEdgeSrc_stEdgeIdx]
    have hdst : stEdgeDst hpos e = pathVert hN x (i.val + 1) := by
      rw [heq, stEdgeDst_stEdgeIdx]
    dsimp only [cutToDirGeneralAssign] at hB
    obtain ⟨hc0, hc1not⟩ := Bool.or_eq_false_iff.mp hB
    have hc1 : vertColor hN y (stEdgeDst hpos e) = true := by
      cases hc : vertColor hN y (stEdgeDst hpos e) <;> simp [hc] at hc1not ⊢
    have hPeval : P.eval x y = dec e := compileKWToBinComm_eval _ _ _ π x y
    rw [hPeval]
    dsimp only [dec]
    rw [hlay]
    exact ⟨hsrc, hdst, hc0, hc1⟩
  refine ⟨mapProtocolOut Prod.fst P, ?_, solvesDirPathCutEdge_to_layer hN hedge⟩
  rw [mapProtocolOut_depth]
  simp [P, π, monoFormulaToKW_depth]

/-! ## Section 2: Unconditional Lower Bounds with Explicit Parameters -/

/-- `2 ≤ 2 ^ j` for `1 ≤ j`. -/
theorem two_le_two_pow {j : Nat} (hj : 1 ≤ j) : 2 ≤ 2 ^ j :=
  calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj

/-- **Depth lower bound for separators.** With `L = 2 ^ j` layers and width `W = M ^ 5`
(`1 ≤ j`, `256 * (2 ^ j - 1) ≤ M`), every separator of all paths from all cuts has
`j * Nat.log 2 M ≤ 2 * φ.depth`. -/
theorem separates_depth_lb (j M : Nat) (hj : 1 ≤ j) (hM : 256 * (2 ^ j - 1) ≤ M) {N : Nat}
    (hN : layeredNumVerts (2 ^ j) (M ^ 5) ≤ N) (φ : MonoFormula (N * N))
    (hsep : Separates hN φ (Set.univ : Pathset (2 ^ j) (M ^ 5))
      (Set.univ : Cutset (2 ^ j) (M ^ 5))) :
    j * Nat.log 2 M ≤ 2 * φ.depth := by
  have hL := two_le_two_pow hj
  have hM1 : 1 ≤ M := by omega
  have hW : 1 ≤ M ^ 5 := Nat.one_le_pow _ _ hM1
  obtain ⟨P, hPd, hPs⟩ := separates_to_dirPathCut hL hW hN φ hsep
  have := kw_dirPathCut_round_elimination j M hj hM P hPs
  omega

/-- Monotone Spira balancing converts a depth lower bound `D ≤ 2 * depth` valid for every
equivalent formula into the size lower bound `2 ^ D ≤ 1024 * monoLeafSize φ ^ 8`. -/
theorem pow_le_leafSize_of_depth_lb {m : Nat} (φ : MonoFormula m) (D : Nat)
    (h : ∀ ψ : MonoFormula m, (∀ z, ψ.eval z = φ.eval z) → D ≤ 2 * ψ.depth) :
    2 ^ D ≤ 1024 * monoLeafSize φ ^ 8 := by
  obtain ⟨ψ, hev, hsp⟩ := mono_spira_balance φ
  have hD := h ψ hev
  rw [Nat.log2_eq_log_two] at hsp
  have hle : D ≤ 8 * Nat.log 2 (monoLeafSize φ) + 10 := by omega
  have hpowlog : 2 ^ Nat.log 2 (monoLeafSize φ) ≤ monoLeafSize φ :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt (monoLeafSize_pos φ))
  calc 2 ^ D ≤ 2 ^ (8 * Nat.log 2 (monoLeafSize φ) + 10) := Nat.pow_le_pow_right (by decide) hle
    _ = 1024 * (2 ^ Nat.log 2 (monoLeafSize φ)) ^ 8 := by
        rw [Nat.pow_add, Nat.mul_comm 8, Nat.pow_mul]; ring
    _ ≤ 1024 * monoLeafSize φ ^ 8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpowlog 8)

/-- **Size lower bound for separators:** `2 ^ (j * Nat.log 2 M) ≤ 1024 * monoLeafSize φ ^ 8`. -/
theorem separates_leafSize_lb (j M : Nat) (hj : 1 ≤ j) (hM : 256 * (2 ^ j - 1) ≤ M) {N : Nat}
    (hN : layeredNumVerts (2 ^ j) (M ^ 5) ≤ N) (φ : MonoFormula (N * N))
    (hsep : Separates hN φ (Set.univ : Pathset (2 ^ j) (M ^ 5))
      (Set.univ : Cutset (2 ^ j) (M ^ 5))) :
    2 ^ (j * Nat.log 2 M) ≤ 1024 * monoLeafSize φ ^ 8 :=
  pow_le_leafSize_of_depth_lb φ _ fun ψ hψ =>
    separates_depth_lb j M hj hM hN ψ (separates_of_eval_eq hψ hsep)

/-- **Lower bound for the path–cut separation complexity of the complete pathset:**
`2 ^ (j * Nat.log 2 M) ≤ 1024 * χ(univ, univ) ^ 8`. -/
theorem pathCutComplexity_lb (j M : Nat) (hj : 1 ≤ j) (hM : 256 * (2 ^ j - 1) ≤ M) {N : Nat}
    (hN : layeredNumVerts (2 ^ j) (M ^ 5) ≤ N) :
    2 ^ (j * Nat.log 2 M) ≤ 1024 * pathCutComplexity hN (Set.univ : Pathset (2 ^ j) (M ^ 5))
      (Set.univ : Cutset (2 ^ j) (M ^ 5)) ^ 8 := by
  obtain ⟨φ, hφ, hsz⟩ := pathCutComplexity_spec (two_le_two_pow hj) hN Set.univ Set.univ
  rw [← hsz]
  exact separates_leafSize_lb j M hj hM hN φ hφ

/-- **Covering form.** If `r` pathsets, each of separation complexity at most `c` against all
cuts, cover all paths, then `2 ^ (j * Nat.log 2 M) ≤ 1024 * (r * c + 1) ^ 8`. -/
theorem pathCutComplexity_cover_lb (j M : Nat) (hj : 1 ≤ j) (hM : 256 * (2 ^ j - 1) ≤ M)
    {N : Nat} (hN : layeredNumVerts (2 ^ j) (M ^ 5) ≤ N)
    (ps : List (Pathset (2 ^ j) (M ^ 5))) (c : Nat)
    (hcov : ∀ x, ∃ P ∈ ps, x ∈ P)
    (hc : ∀ P ∈ ps, pathCutComplexity hN P (Set.univ : Cutset (2 ^ j) (M ^ 5)) ≤ c) :
    2 ^ (j * Nat.log 2 M) ≤ 1024 * (ps.length * c + 1) ^ 8 := by
  have hcover := pathCutComplexity_cover_le (two_le_two_pow hj) hN Set.univ ps Set.univ
    (fun x _ => hcov x)
  have hsum : (ps.map fun P => pathCutComplexity hN P Set.univ).sum ≤ ps.length * c :=
    PNP.RossmanDistConnCircuitCore.list_sum_map_le _ c ps hc
  refine Nat.le_trans (pathCutComplexity_lb j M hj hM hN) ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)

/-- **Monotone formula depth lower bound for distance-`k` connectivity (explicit parameters).**
If `2 ^ j ≤ k`, `256 * (2 ^ j - 1) ≤ M`, and `layeredNumVerts (2 ^ j) (M ^ 5) ≤ n`, every monotone
formula computing `distConnFn n hn k` has `j * Nat.log 2 M ≤ 2 * φ.depth`. -/
theorem distConn_monotone_depth_lb (j M : Nat) (hj : 1 ≤ j) (hM : 256 * (2 ^ j - 1) ≤ M)
    {n : Nat} (hN : layeredNumVerts (2 ^ j) (M ^ 5) ≤ n) (hn : 2 ≤ n) (k : Nat) (hjk : 2 ^ j ≤ k)
    (φ : MonoFormula (n * n)) (hcomp : ∀ z, φ.eval z = distConnFn n hn k z) :
    j * Nat.log 2 M ≤ 2 * φ.depth :=
  separates_depth_lb j M hj hM hN φ (separates_of_computes (two_le_two_pow hj) hjk hN hn φ hcomp)

/-- **Monotone formula size lower bound for distance-`k` connectivity (explicit parameters):**
`2 ^ (j * Nat.log 2 M) ≤ 1024 * monoLeafSize φ ^ 8`. -/
theorem distConn_monotone_leafSize_lb (j M : Nat) (hj : 1 ≤ j) (hM : 256 * (2 ^ j - 1) ≤ M)
    {n : Nat} (hN : layeredNumVerts (2 ^ j) (M ^ 5) ≤ n) (hn : 2 ≤ n) (k : Nat) (hjk : 2 ^ j ≤ k)
    (φ : MonoFormula (n * n)) (hcomp : ∀ z, φ.eval z = distConnFn n hn k z) :
    2 ^ (j * Nat.log 2 M) ≤ 1024 * monoLeafSize φ ^ 8 :=
  separates_leafSize_lb j M hj hM hN φ (separates_of_computes (two_le_two_pow hj) hjk hN hn φ hcomp)

/-- **Monotone circuit depth lower bound for distance-`k` connectivity (explicit parameters).**
Every well-formed `MonotoneCircuit` computing `distConnFn n hn k` has
`j * Nat.log 2 M ≤ 2 * circuitDepth C`. -/
theorem distConn_monotone_circuit_depth_lb (j M : Nat) (hj : 1 ≤ j)
    (hM : 256 * (2 ^ j - 1) ≤ M) {n : Nat} (hN : layeredNumVerts (2 ^ j) (M ^ 5) ≤ n)
    (hn : 2 ≤ n) (k : Nat) (hjk : 2 ^ j ≤ k) (C : MonotoneCircuit (n * n))
    (hcomp : ComputesMonoFn C (distConnFn n hn k)) :
    j * Nat.log 2 M ≤ 2 * circuitDepth C := by
  have h := distConn_monotone_depth_lb j M hj hM hN hn k hjk (circuitToMonoFormula C hcomp.1)
    (fun z => (circuitToMonoFormula_eval C hcomp.1 z).trans (hcomp.2 z))
  have := circuitToMonoFormula_depth_le C hcomp.1
  omega

/-! ## Section 3: Unconditional `n^{Ω(log k)}` Form -/

/-- Parameter selection for the asymptotic statements. With `j = Nat.log 2 k`,
`ℓ = Nat.log 2 n`, and `m = (ℓ - j - 1) / 5`, the hypothesis `6 * j + 41 ≤ ℓ` makes the layered
instance with `2 ^ j` layers and width `(2 ^ m) ^ 5` fit into `n` vertices, satisfies the width
condition of the round-elimination theorem, and gives `ℓ + 1 ≤ 6 * m`. -/
theorem scale_params {n k : Nat} (hk : 2 ≤ k) (hnk : 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n) :
    1 ≤ Nat.log 2 k ∧ 2 ^ Nat.log 2 k ≤ k ∧
    256 * (2 ^ Nat.log 2 k - 1) ≤ 2 ^ ((Nat.log 2 n - Nat.log 2 k - 1) / 5) ∧
    layeredNumVerts (2 ^ Nat.log 2 k) ((2 ^ ((Nat.log 2 n - Nat.log 2 k - 1) / 5)) ^ 5) ≤ n ∧
    Nat.log 2 n + 1 ≤ 6 * ((Nat.log 2 n - Nat.log 2 k - 1) / 5) := by
  have hj1 : 1 ≤ Nat.log 2 k :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hk)
  have hjk : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hn0 : n ≠ 0 := by
    intro h; rw [h, Nat.log_zero_right] at hnk; omega
  have hnℓ : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  generalize hj : Nat.log 2 k = j at hj1 hjk hnk ⊢
  generalize hℓ : Nat.log 2 n = ℓ at hnk hnℓ ⊢
  generalize hm : (ℓ - j - 1) / 5 = m
  have hmj : j + 8 ≤ m := by omega
  refine ⟨hj1, hjk, ?_, ?_, by omega⟩
  · calc 256 * (2 ^ j - 1) ≤ 256 * 2 ^ j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 ^ (j + 8) := by rw [Nat.pow_add]; ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hmj
  · dsimp only [layeredNumVerts]
    have hX : 2 ≤ (2 ^ m) ^ 5 :=
      calc 2 ≤ 2 ^ m := two_le_two_pow (by omega)
        _ ≤ (2 ^ m) ^ 5 := Nat.le_self_pow (by decide) _
    have ha : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hsub : (2 ^ j - 1) * (2 ^ m) ^ 5 = 2 ^ j * (2 ^ m) ^ 5 - (2 ^ m) ^ 5 :=
      Nat.sub_one_mul _ _
    have hge : (2 ^ m) ^ 5 ≤ 2 ^ j * (2 ^ m) ^ 5 := Nat.le_mul_of_pos_left _ ha
    have h2 : 2 ^ j * (2 ^ m) ^ 5 = 2 ^ (j + 5 * m) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm m 5]
    have h3 : 2 ^ (j + 5 * m) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- **`Ω(log k · log n)` monotone formula depth lower bound.** For `k ≥ 2` and
`6 * Nat.log 2 k + 41 ≤ Nat.log 2 n`, every monotone formula computing distance-`k`
connectivity on `n` vertices has `Nat.log 2 k * Nat.log 2 n ≤ 12 * φ.depth`. -/
theorem distConn_monotone_depth_lb_asymp (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hnk : 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n) (φ : MonoFormula (n * n))
    (hcomp : ∀ z, φ.eval z = distConnFn n hn k z) :
    Nat.log 2 k * Nat.log 2 n ≤ 12 * φ.depth := by
  obtain ⟨hj1, hjk, hM, hN, h6⟩ := scale_params hk hnk
  have hlb := distConn_monotone_depth_lb _ _ hj1 hM hN hn k hjk φ hcomp
  rw [Nat.log_pow (by decide)] at hlb
  generalize Nat.log 2 k = j at hlb h6 ⊢
  generalize Nat.log 2 n = ℓ at hlb h6 ⊢
  generalize (ℓ - j - 1) / 5 = m at hlb h6 ⊢
  calc j * ℓ ≤ j * (6 * m) := Nat.mul_le_mul_left j (by omega)
    _ = 6 * (j * m) := by ring
    _ ≤ 12 * φ.depth := by omega

/-- **`n^{Ω(log k)}` monotone formula size lower bound.** For `k ≥ 2` and
`6 * Nat.log 2 k + 41 ≤ Nat.log 2 n`, every monotone formula computing distance-`k`
connectivity on `n` vertices satisfies `n ^ Nat.log 2 k ≤ (1024 * monoLeafSize φ ^ 8) ^ 6`. -/
theorem distConn_monotone_leafSize_lb_asymp (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hnk : 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n) (φ : MonoFormula (n * n))
    (hcomp : ∀ z, φ.eval z = distConnFn n hn k z) :
    n ^ Nat.log 2 k ≤ (1024 * monoLeafSize φ ^ 8) ^ 6 := by
  obtain ⟨hj1, hjk, hM, hN, h6⟩ := scale_params hk hnk
  have hlb := distConn_monotone_leafSize_lb _ _ hj1 hM hN hn k hjk φ hcomp
  rw [Nat.log_pow (by decide)] at hlb
  have hnlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  generalize Nat.log 2 k = j at hlb h6 ⊢
  generalize Nat.log 2 n = ℓ at hlb h6 hnlt ⊢
  generalize (ℓ - j - 1) / 5 = m at hlb h6 ⊢
  calc n ^ j ≤ (2 ^ (ℓ + 1)) ^ j := Nat.pow_le_pow_left (Nat.le_of_lt hnlt) j
    _ = 2 ^ ((ℓ + 1) * j) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ (6 * (j * m)) := by
        apply Nat.pow_le_pow_right (by decide)
        calc (ℓ + 1) * j ≤ (6 * m) * j := Nat.mul_le_mul_right j h6
          _ = 6 * (j * m) := by ring
    _ = (2 ^ (j * m)) ^ 6 := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (1024 * monoLeafSize φ ^ 8) ^ 6 := Nat.pow_le_pow_left hlb 6

/-- **`Ω(log k · log n)` monotone circuit depth lower bound.** Under the same hypotheses, every
well-formed `MonotoneCircuit` computing distance-`k` connectivity satisfies
`Nat.log 2 k * Nat.log 2 n ≤ 12 * circuitDepth C`. -/
theorem distConn_monotone_circuit_depth_lb_asymp (n k : Nat) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hnk : 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n) (C : MonotoneCircuit (n * n))
    (hcomp : ComputesMonoFn C (distConnFn n hn k)) :
    Nat.log 2 k * Nat.log 2 n ≤ 12 * circuitDepth C := by
  have h := distConn_monotone_depth_lb_asymp n k hn hk hnk (circuitToMonoFormula C hcomp.1)
    (fun z => (circuitToMonoFormula_eval C hcomp.1 z).trans (hcomp.2 z))
  have := circuitToMonoFormula_depth_le C hcomp.1
  omega

/-- **Pathset form.** For `k ≥ 2` and `6 * Nat.log 2 k + 41 ≤ Nat.log 2 n`, there is a layered
sub-instance with `2 ≤ L ≤ k` embedded in `n` vertices whose complete pathset has path–cut
separation complexity `χ` with `n ^ Nat.log 2 k ≤ (1024 * χ ^ 8) ^ 6`. -/
theorem pathCutComplexity_lb_asymp (n k : Nat) (hk : 2 ≤ k)
    (hnk : 6 * Nat.log 2 k + 41 ≤ Nat.log 2 n) :
    ∃ (L W : Nat) (hN : layeredNumVerts L W ≤ n), 2 ≤ L ∧ L ≤ k ∧
      n ^ Nat.log 2 k ≤
        (1024 * pathCutComplexity hN (Set.univ : Pathset L W) (Set.univ : Cutset L W) ^ 8) ^ 6 := by
  obtain ⟨hj1, hjk, hM, hN, h6⟩ := scale_params hk hnk
  refine ⟨_, _, hN, two_le_two_pow hj1, hjk, ?_⟩
  have hlb := pathCutComplexity_lb _ _ hj1 hM hN
  rw [Nat.log_pow (by decide)] at hlb
  have hnlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  generalize pathCutComplexity hN _ _ = χ at hlb ⊢
  generalize Nat.log 2 k = j at hlb h6 ⊢
  generalize Nat.log 2 n = ℓ at hlb h6 hnlt ⊢
  generalize (ℓ - j - 1) / 5 = m at hlb h6 ⊢
  calc n ^ j ≤ (2 ^ (ℓ + 1)) ^ j := Nat.pow_le_pow_left (Nat.le_of_lt hnlt) j
    _ = 2 ^ ((ℓ + 1) * j) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ (6 * (j * m)) := by
        apply Nat.pow_le_pow_right (by decide)
        calc (ℓ + 1) * j ≤ (6 * m) * j := Nat.mul_le_mul_right j h6
          _ = 6 * (j * m) := by ring
    _ = (2 ^ (j * m)) ^ 6 := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (1024 * χ ^ 8) ^ 6 := Nat.pow_le_pow_left hlb 6

/-! ## Section 4: Bounded-Depth De Morgan Formulas and Rossman's Theorem (Interface) -/

/-- De Morgan formulas over `m` variables: constants and (possibly negated) literals at the
leaves, binary conjunctions and disjunctions at internal nodes. -/
inductive DMFormula (m : Nat) where
  | const (b : Bool)
  | lit (v : Fin m) (pos : Bool)
  | and (l r : DMFormula m)
  | or (l r : DMFormula m)

/-- Evaluation of a De Morgan formula (`lit v true ↦ z v`, `lit v false ↦ ¬ z v`). -/
def DMFormula.eval {m : Nat} : DMFormula m → Assignment m → Bool
  | .const b, _ => b
  | .lit v pos, z => if pos then z v else !z v
  | .and l r, z => l.eval z && r.eval z
  | .or l r, z => l.eval z || r.eval z

/-- Leaf count of a De Morgan formula (the formula-size measure of the lower bound). -/
def DMFormula.leafSize {m : Nat} : DMFormula m → Nat
  | .const _ => 1
  | .lit _ _ => 1
  | .and l r => l.leafSize + r.leafSize
  | .or l r => l.leafSize + r.leafSize

/-- Unbounded fan-in depth of a De Morgan formula below a parent gate of type `p`
(`some true` = `∧`, `some false` = `∨`, `none` = root): a gate of the same type as its parent is
merged into it, so `acDepth none φ` is the depth of `φ` as an `AC⁰`-style formula. -/
def DMFormula.acDepth {m : Nat} : Option Bool → DMFormula m → Nat
  | _, .const _ => 0
  | _, .lit _ _ => 0
  | p, .and l r =>
      (if p = some true then 0 else 1) + max (acDepth (some true) l) (acDepth (some true) r)
  | p, .or l r =>
      (if p = some false then 0 else 1) + max (acDepth (some false) l) (acDepth (some false) r)

/-- A De Morgan formula is negation-free if all of its literals are positive. -/
def DMFormula.NegationFree {m : Nat} : DMFormula m → Prop
  | .const _ => True
  | .lit _ pos => pos = true
  | .and l r => l.NegationFree ∧ r.NegationFree
  | .or l r => l.NegationFree ∧ r.NegationFree

/-- Forget literal polarities, producing a monotone formula of the same shape. -/
def DMFormula.toMono {m : Nat} : DMFormula m → MonoFormula m
  | .const b => .const b
  | .lit v _ => .var v
  | .and l r => .and l.toMono r.toMono
  | .or l r => .or l.toMono r.toMono

/-- On negation-free formulas, `toMono` preserves the computed function. -/
theorem DMFormula.toMono_eval {m : Nat} (z : Assignment m) :
    ∀ φ : DMFormula m, φ.NegationFree → φ.toMono.eval z = φ.eval z
  | .const _, _ => rfl
  | .lit v pos, h => by
      simp only [DMFormula.NegationFree] at h
      subst h
      rfl
  | .and l r, h => by
      simp only [DMFormula.toMono, MonoFormula.eval, DMFormula.eval,
        DMFormula.toMono_eval z l h.1, DMFormula.toMono_eval z r h.2]
  | .or l r, h => by
      simp only [DMFormula.toMono, MonoFormula.eval, DMFormula.eval,
        DMFormula.toMono_eval z l h.1, DMFormula.toMono_eval z r h.2]

/-- `toMono` preserves the leaf count. -/
theorem DMFormula.toMono_leafSize {m : Nat} :
    ∀ φ : DMFormula m, monoLeafSize φ.toMono = φ.leafSize
  | .const _ => rfl
  | .lit _ _ => rfl
  | .and l r => by
      simp only [DMFormula.toMono, monoLeafSize, DMFormula.leafSize,
        DMFormula.toMono_leafSize l, DMFormula.toMono_leafSize r]
  | .or l r => by
      simp only [DMFormula.toMono, monoLeafSize, DMFormula.leafSize,
        DMFormula.toMono_leafSize l, DMFormula.toMono_leafSize r]

/-! ### Unconditional Depth-2 Case: DNF Lower Bound -/

/-- A DNF term: a list of literals `(v, pos)` (`pos = true` for `x_v`, `false` for `¬ x_v`). -/
abbrev DNFTerm (m : Nat) := List (Fin m × Bool)

/-- A term is satisfied by `z` if every literal `(v, pos)` has `z v = pos`. -/
def DNFTerm.Sat {m : Nat} (T : DNFTerm m) (z : Assignment m) : Prop :=
  ∀ l ∈ T, z l.1 = l.2

/-- The DNF `D` (a disjunction of terms) computes `f`. -/
def DNFComputes {m : Nat} (D : List (DNFTerm m)) (f : Assignment m → Bool) : Prop :=
  ∀ z, f z = true ↔ ∃ T ∈ D, T.Sat z

/-- The coloring that cuts a layered path `x` after position `i`: the internal vertex `x l` of
layer `l` gets color `true` iff `i < l + 1`, and every other internal vertex gets `false`. -/
def cutAt {L W : Nat} (x : XDom (L - 1) W) (i : Nat) : YDom (L - 1) W :=
  fun l w => decide (i < l.val + 1 ∧ w = x l)

/-- Under `cutAt x i`, the `idx`-th vertex of the path `x` has color `true` iff `i < idx`. -/
theorem vertColor_pathVert_cutAt {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) (i idx : Nat) (hi : i < L) (hidx : idx ≤ L) :
    vertColor hN (cutAt x i) (pathVert hN x idx) = decide (i < idx) := by
  rw [vertColor_pathVert]
  unfold pathColorAt
  split_ifs with h0 h1
  · subst h0; simp
  · simp only [cutAt, and_true, decide_eq_decide]
    constructor <;> intro <;> omega
  · simp only [Bool.true_eq, decide_eq_true_eq]
    omega

/-- The `(l + 1)`-th vertex of a layered path is its layer-`l` internal vertex. -/
theorem pathVert_succ_eq {L W N : Nat} (hN : layeredNumVerts L W ≤ N) (x : XDom (L - 1) W)
    (l : Fin (L - 1)) : pathVert hN x (l.val + 1) = layeredVert hN l (x l) := by
  have h1 : l.val + 1 ≠ 0 := by omega
  have h2 : l.val + 1 - 1 < L - 1 := by simp
  have h3 : (⟨l.val + 1 - 1, h2⟩ : Fin (L - 1)) = l := Fin.ext (by simp)
  simp only [pathVert, h1, ↓reduceIte, h2, ↓reduceDIte, h3]

/-- If a path vertex equals the internal vertex `(l, w)`, it sits at position `l + 1` and the
path passes through `w` in layer `l`. -/
theorem pathVert_eq_layeredVert {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (x' : XDom (L - 1) W) (j : Nat) (l : Fin (L - 1)) (w : Fin W)
    (h : pathVert hN x' j = layeredVert hN l w) : j = l.val + 1 ∧ x' l = w := by
  unfold pathVert at h
  split_ifs at h with h0 h1
  · exact absurd h.symm (layeredVert_ne_endpoints hN l w).1
  · obtain ⟨hi, hw⟩ := layeredVert_inj hN h
    subst hi
    exact ⟨by simp only; omega, hw⟩
  · exact absurd h.symm (layeredVert_ne_endpoints hN l w).2

/-- A layered path is determined by its edge set: if every edge of `x` is an edge of the path
graph of `x'`, then `x = x'`. -/
theorem path_eq_of_edges {L W N : Nat} (hN : layeredNumVerts L W ≤ N) {x x' : XDom (L - 1) W}
    (h : ∀ i : Fin L, pathToGeneralAssign hN x'
      (stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1))) = true) : x = x' := by
  funext l
  have hL : l.val + 1 < L := by omega
  have he := h ⟨l.val + 1, hL⟩
  dsimp only [pathToGeneralAssign] at he
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp he
  have heq := of_decide_eq_true hj
  obtain ⟨hsrc, _⟩ := stEdgeIdx_inj heq
  rw [pathVert_succ_eq hN x l] at hsrc
  exact (pathVert_eq_layeredVert hN x' j.val l (x l) hsrc.symm).2.symm

/-- Removing one edge from a path graph leaves a subgraph of a directed cut graph: every other
path edge is present in the cut graph of `cutAt x i`. -/
theorem pathToGeneralAssign_le_cutAt {L W N : Nat} (hN : layeredNumVerts L W ≤ N)
    (x : XDom (L - 1) W) (i : Fin L) (v : Fin (N * N))
    (hv : pathToGeneralAssign hN x v = true)
    (hne : v ≠ stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1))) :
    cutToDirGeneralAssign hN (cutAt x i.val) v = true := by
  have hpos : 0 < N := by have := layeredNumVerts_ge_two L W; omega
  dsimp only [pathToGeneralAssign] at hv
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hv
  have heq : v = stEdgeIdx N (pathVert hN x j.val) (pathVert hN x (j.val + 1)) :=
    of_decide_eq_true hj
  have hji : j.val ≠ i.val := fun h => hne (by rw [heq, Fin.ext h])
  subst heq
  dsimp only [cutToDirGeneralAssign]
  rw [stEdgeSrc_stEdgeIdx hpos, stEdgeDst_stEdgeIdx hpos,
    vertColor_pathVert_cutAt hN x i.val j.val i.isLt (by omega),
    vertColor_pathVert_cutAt hN x i.val (j.val + 1) i.isLt (by omega)]
  rcases Nat.lt_or_gt_of_ne hji with h | h
  · rw [decide_eq_false (by omega : ¬ i.val < j.val),
      decide_eq_false (by omega : ¬ i.val < j.val + 1)]
    rfl
  · rw [decide_eq_true h]
    rfl

/-- **Unconditional depth-2 lower bound (DNF).** If `2 ≤ L ≤ k`, every DNF computing
distance-`k` connectivity on `N ≥ layeredNumVerts L W` vertices has at least `W ^ (L - 1)`
terms: each layered path needs its own term, which must contain all `L` path edges as positive
literals. -/
theorem dnf_term_count_lb {L W N k : Nat} (hL : 2 ≤ L) (hLk : L ≤ k)
    (hN : layeredNumVerts L W ≤ N) (hn : 2 ≤ N) (D : List (DNFTerm (N * N)))
    (hD : DNFComputes D (distConnFn N hn k)) : W ^ (L - 1) ≤ D.length := by
  classical
  have hacc : ∀ x : XDom (L - 1) W, ∃ T ∈ D, T.Sat (pathToGeneralAssign hN x) := fun x =>
    (hD _).mp (distConnFn_pathToGeneralAssign hL hLk hN hn x)
  choose f hfD hfSat using hacc
  have hpos : ∀ (x : XDom (L - 1) W) (i : Fin L),
      (stEdgeIdx N (pathVert hN x i.val) (pathVert hN x (i.val + 1)), true) ∈ f x := by
    intro x i
    by_contra hnot
    let G : Assignment (N * N) := fun v => decide ((v, true) ∈ f x)
    have hGsat : (f x).Sat G := by
      rintro ⟨v, b⟩ hl
      cases b with
      | true => exact decide_eq_true hl
      | false =>
          show decide ((v, true) ∈ f x) = false
          apply decide_eq_false
          intro hvt
          have h1 := hfSat x (v, true) hvt
          have h2 := hfSat x (v, false) hl
          dsimp only at h1 h2
          rw [h1] at h2
          cases h2
    have hGtrue : distConnFn N hn k G = true := (hD G).mpr ⟨f x, hfD x, hGsat⟩
    have hGle : ∀ v, G v = true → cutToDirGeneralAssign hN (cutAt x i.val) v = true := by
      intro v hv
      have hvt : (v, true) ∈ f x := of_decide_eq_true hv
      have hpv : pathToGeneralAssign hN x v = true := hfSat x (v, true) hvt
      refine pathToGeneralAssign_le_cutAt hN x i v hpv ?_
      intro hve
      rw [hve] at hvt
      exact hnot hvt
    have hcut := distConnFn_monotone N hn k G _ hGle hGtrue
    rw [distConnFn_cutToDirGeneralAssign] at hcut
    cases hcut
  have hinj : Function.Injective f := by
    intro x x' hxx'
    apply path_eq_of_edges hN
    intro i
    have h := hpos x i
    rw [hxx'] at h
    exact hfSat x' _ h
  have hcard : (Finset.univ.image f).card = W ^ (L - 1) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hsub : Finset.univ.image f ⊆ D.toFinset := by
    intro T hT
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT
    exact List.mem_toFinset.mpr (hfD x)
  calc W ^ (L - 1) = (Finset.univ.image f).card := hcard.symm
    _ ≤ D.toFinset.card := Finset.card_le_card hsub
    _ ≤ D.length := List.toFinset_card_le D

/-- **Rossman's bounded-depth formula lower bound for distance-`k` connectivity** (*STOC 2014*;
*SIAM J. Comput.* 2018), stated as an explicit hypothesis and **not proved in this development**:
there are constants `c, e, n₀` such that for all `n ≥ n₀`, `2 ≤ k ≤ log log n`, and depth
`d` with `d * (log log n) ^ e ≤ log n`, every De Morgan formula of unbounded fan-in depth `≤ d`
computing distance-`k` connectivity on `n` vertices satisfies `n ^ log k ≤ c * size ^ c`. -/
def RossmanBoundedDepthDistConnLB : Prop :=
  ∃ c e n₀ : Nat, ∀ (n : Nat) (hn : 2 ≤ n) (k d : Nat) (φ : DMFormula (n * n)),
    n₀ ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) →
    d * Nat.log 2 (Nat.log 2 n) ^ e ≤ Nat.log 2 n →
    φ.acDepth none ≤ d → (∀ z, φ.eval z = distConnFn n hn k z) →
    n ^ Nat.log 2 k ≤ c * φ.leafSize ^ c

/-- `6 * a + 41 ≤ 2 ^ a` for all `a ≥ 7`. -/
theorem six_mul_add_le_two_pow {a : Nat} (ha : 7 ≤ a) : 6 * a + 41 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
      rw [Nat.pow_succ]
      omega

/-- In the parameter range of `RossmanBoundedDepthDistConnLB` with `n ≥ 2 ^ 128`, the hypothesis
`6 * Nat.log 2 k + 41 ≤ Nat.log 2 n` of the unconditional monotone bound holds. -/
theorem range_of_le_loglog {n k : Nat} (hn : 2 ^ 128 ≤ n) (hk : k ≤ Nat.log 2 (Nat.log 2 n)) :
    6 * Nat.log 2 k + 41 ≤ Nat.log 2 n := by
  have hℓ : 128 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr hn
  have ha : 7 ≤ Nat.log 2 (Nat.log 2 n) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hpow : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
  have hlogk : Nat.log 2 k ≤ Nat.log 2 (Nat.log 2 n) :=
    Nat.le_trans (Nat.log_le_self 2 k) hk
  have := six_mul_add_le_two_pow ha
  omega

/-- **Unconditional negation-free case of the interface.** The conclusion of
`RossmanBoundedDepthDistConnLB` holds, with `c = 2 ^ 60` and `n₀ = 2 ^ 128`, for every
negation-free De Morgan formula of *any* depth. -/
theorem rossmanBoundedDepth_negationFree :
    ∀ (n : Nat) (hn : 2 ≤ n) (k : Nat) (φ : DMFormula (n * n)),
      2 ^ 128 ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) → φ.NegationFree →
      (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ Nat.log 2 k ≤ 2 ^ 60 * φ.leafSize ^ (2 ^ 60) := by
  intro n hn k φ hn0 hk hkn hneg hcomp
  have hrange := range_of_le_loglog hn0 hkn
  have hlb := distConn_monotone_leafSize_lb_asymp n k hn hk hrange φ.toMono
    (fun z => (DMFormula.toMono_eval z φ hneg).trans (hcomp z))
  rw [DMFormula.toMono_leafSize] at hlb
  have hS : 1 ≤ φ.leafSize := by
    rw [← DMFormula.toMono_leafSize]; exact monoLeafSize_pos _
  calc n ^ Nat.log 2 k ≤ (1024 * φ.leafSize ^ 8) ^ 6 := hlb
    _ = 2 ^ 60 * φ.leafSize ^ 48 := by ring
    _ ≤ 2 ^ 60 * φ.leafSize ^ (2 ^ 60) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS (by decide))

/-- **Conditional super-polynomial consequence.** Assume `RossmanBoundedDepthDistConnLB` with
constants `(c, e, n₀)`. Then for every exponent `q`, every `n > max n₀ c`, and every
`k ≤ log log n` with `c * (q + 1) ≤ Nat.log 2 k`, De Morgan formulas of depth `d` in the range
of the interface computing distance-`k` connectivity have more than `n ^ q` leaves. -/
theorem rossmanBoundedDepth_superpoly (c e n₀ : Nat)
    (hR : ∀ (n : Nat) (hn : 2 ≤ n) (k d : Nat) (φ : DMFormula (n * n)),
      n₀ ≤ n → 2 ≤ k → k ≤ Nat.log 2 (Nat.log 2 n) →
      d * Nat.log 2 (Nat.log 2 n) ^ e ≤ Nat.log 2 n →
      φ.acDepth none ≤ d → (∀ z, φ.eval z = distConnFn n hn k z) →
      n ^ Nat.log 2 k ≤ c * φ.leafSize ^ c)
    (q n : Nat) (hn : 2 ≤ n) (hn₀ : n₀ ≤ n) (hcn : c < n) (k d : Nat) (hk : 2 ≤ k)
    (hkn : k ≤ Nat.log 2 (Nat.log 2 n)) (hq : c * (q + 1) ≤ Nat.log 2 k)
    (hd : d * Nat.log 2 (Nat.log 2 n) ^ e ≤ Nat.log 2 n) (φ : DMFormula (n * n))
    (hdep : φ.acDepth none ≤ d) (hcomp : ∀ z, φ.eval z = distConnFn n hn k z) :
    n ^ q < φ.leafSize := by
  have hlb := hR n hn k d φ hn₀ hk hkn hd hdep hcomp
  have hnpos : 0 < n ^ Nat.log 2 k := Nat.pow_pos (by omega)
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    rw [Nat.zero_mul] at hlb
    omega
  by_contra hlt
  have hle : φ.leafSize ≤ n ^ q := Nat.not_lt.mp hlt
  have h1 : c * φ.leafSize ^ c ≤ c * (n ^ q) ^ c :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle c)
  have h2 : c * (n ^ q) ^ c < n * n ^ (q * c) := by
    rw [← Nat.pow_mul]
    exact Nat.mul_lt_mul_of_pos_right hcn (Nat.pow_pos (by omega))
  have h3 : n * n ^ (q * c) ≤ n ^ Nat.log 2 k := by
    rw [← Nat.pow_succ']
    apply Nat.pow_le_pow_right (by omega)
    have : q * c + 1 ≤ c * (q + 1) := by nlinarith
    omega
  omega

end PNP.RossmanDistConnFormulaLowerBound
