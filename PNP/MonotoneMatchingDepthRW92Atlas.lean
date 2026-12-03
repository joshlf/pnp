/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RW92LinearMatchingDepthLBTheorem
import PNP.MonotoneKWAndRazborovBarrier
import PNP.STConnMonotoneDepthLowerBound
import PNP.SpiraFormulaBalancing
import PNP.SherstovDiscrepancyAndCommLB

/-!
# Atlas: Monotone Depth of Matching (Raz–Wigderson 1992)

This module connects the Raz–Wigderson development (`PNP.RW92MatchingKWGameCore`,
`PNP.RW92DisjointnessToMatchingRedCore`, `PNP.RW92LinearMatchingDepthLBTheorem`) to the
published monotone-complexity and communication-complexity library, and collects everything into
one capstone statement (`monotone_matching_depth_rw92_atlas`).

1. **Karchmer–Wigderson pillar (`PNP.MonotoneKWAndRazborovBarrier`).** The matching game is an
   instance of the published equivalence `kw_monotone_depth_iff`; the minimal protocol depth equals
   the minimal monotone formula depth (`bipPM_kw_min_depth_eq_formula_min_depth`). Next to the
   published `kw_clique_depth_lower_bound` (depth `≥ t` for clique-versus-coloring separators on
   `n ≥ 256 t^8` vertices), matching gives a depth bound linear in the number of vertices
   (`matching_vs_clique_kw_depth`).
2. **Connectivity pillar (`PNP.STConnMonotoneKWGameCore`, `PNP.STConnMonotoneDepthLowerBound`).**
   `s-t` connectivity has monotone depth `Θ(log² N)`: it lies in `mNC²` and needs depth
   `(log N)² / 5202`. Bipartite matching lies outside every `mNC^i`
   (`matching_vs_stConn_depth_atlas`).
3. **Balancing pillar (`PNP.SpiraFormulaBalancing`, monotone Spira balancing).** A monotone formula
   is also a general formula (`monoToBForm`, `bEval_monoToBForm`), so Spira's balancing turns any
   monotone formula for matching into an equivalent general formula of logarithmic depth
   (`matching_general_spira_balance`). The monotone lower bound therefore cannot be transferred to
   general formulas, while the monotone version of balancing yields the exponential size bound
   (`rw92_matching_exp_monotone_formula_size`).
4. **Communication pillar (`PNP.SherstovDiscrepancyAndCommLB`,
   `PNP.GPWQueryToCommClassLiftingCore`).** The reduction's two independent runs are composed with
   the published `protoBind` (`twoRun_eq_protoBind`), and the linear lower bound uses the published
   Razborov bound `disj_bpp_lb`, extended to every input length by `razborov_disj_linear`.
-/

set_option linter.unusedSectionVars false

namespace PNP.MonotoneMatchingDepthRW92Atlas

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier
  (MonoFormula KWProtocol kw_monotone_depth_iff kw_min_depth_eq_monoFormula_min_depth
    kw_clique_depth_lower_bound cliqueAssign coloringAssign)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit)
open PNP.MonotoneNCHierarchyCore
  (IsMonotoneFamily ComputesMonoFn circuitDepth InMonotoneNCLevel)
open PNP.SemiMonotoneKRWComposition (monoLeafSize)
open PNP.STConnMonotoneKWGameCore (stConnFn stConnFamily)
open PNP.STConnMonotoneDepthLowerBound (stConn_monotone_circuit_depth_lb)
open PNP.FregeTreeAndDepth (BForm)
open PNP.SpiraFormulaBalancing (spiraBalance bEval_spiraBalance bDepth_spiraBalance_le)
open PNP.SherstovDiscrepancyAndCommLB (protoBind)
open PNP.CommunicationComplexityClassesCore (HasBPPCost)
open PNP.GPWQueryToCommClassLiftingCore (disjFn disj_bpp_lb)
open PNP.RW92MatchingKWGameCore
open PNP.RW92DisjointnessToMatchingRedCore
open PNP.RW92LinearMatchingDepthLBTheorem

/-! ## Section 1: Karchmer–Wigderson pillar -/

/-- **Minimal matching-game depth equals minimal monotone formula depth.** If `dKW` is the least
depth of a protocol for the monotone game of `bipPMFn n` and `dFm` the least depth of a monotone
formula computing it, then `dKW = dFm`. -/
theorem bipPM_kw_min_depth_eq_formula_min_depth {n : Nat} (hn : 0 < n) {dKW dFm : Nat}
    (hKW_ach : ∃ π : KWProtocol (n * n), π.depth ≤ dKW ∧ π.SolvesMonoKW (bipPMFn n))
    (hKW_min : ∀ d, (∃ π : KWProtocol (n * n), π.depth ≤ d ∧ π.SolvesMonoKW (bipPMFn n)) →
      dKW ≤ d)
    (hFm_ach : ∃ φ : MonoFormula (n * n), φ.depth ≤ dFm ∧ ∀ x, φ.eval x = bipPMFn n x)
    (hFm_min : ∀ d, (∃ φ : MonoFormula (n * n), φ.depth ≤ d ∧ ∀ x, φ.eval x = bipPMFn n x) →
      dFm ≤ d) :
    dKW = dFm :=
  kw_min_depth_eq_monoFormula_min_depth (Nat.mul_pos hn hn) _ hKW_ach hKW_min hFm_ach hFm_min

/-- **Matching versus clique (Karchmer–Wigderson depth).** The published clique bound gives depth
`≥ t` only on graphs with `n ≥ 256 t^8` vertices, whereas every protocol for the matching game on
`K_{n,n}` has depth at least `(n - 1343) / 46080`. -/
theorem matching_vs_clique_kw_depth :
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ {f : Assignment (n * n) → Bool},
      (∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true) →
      (∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false) →
      ∀ {π : KWProtocol (n * n)}, π.SolvesMonoKW f → t ≤ π.depth) ∧
    (∀ {n : Nat} {π : KWProtocol (n * n)}, π.SolvesMonoKW (bipPMFn n) →
      n ≤ 46080 * π.depth + 1343) :=
  ⟨fun ht hn _ hpos hneg _ hsol => kw_clique_depth_lower_bound ht hn hpos hneg hsol,
    fun hsol => rw92_kw_bipPM_linear hsol⟩

/-! ## Section 2: Connectivity pillar -/

/-- **Monotone depth: matching versus `s-t` connectivity.** Connectivity needs monotone circuit
depth `(log N)² / 5202` (for `N ≥ 2^47`) and lies in `mNC²` but not `mNC¹`; bipartite matching
needs depth `(n - 1343) / 46080` and lies in no `mNC^i`. -/
theorem matching_vs_stConn_depth_atlas :
    (∀ (N : Nat) (hN : 2 ^ 47 ≤ N) (C : MonotoneCircuit (N * N)),
      ComputesMonoFn C (stConnFn N (Nat.le_trans (by decide : 2 ≤ 2 ^ 47) hN)) →
      (Nat.log 2 N) ^ 2 ≤ 5202 * circuitDepth C) ∧
    (∀ (n : Nat) (C : MonotoneCircuit (n * n)), ComputesMonoFn C (bipPMFn n) →
      n ≤ 46080 * circuitDepth C + 1343) ∧
    InMonotoneNCLevel 2 stConnFamily ∧ ¬ InMonotoneNCLevel 1 stConnFamily ∧
    IsMonotoneFamily bipPMFamily ∧ ∀ i, ¬ InMonotoneNCLevel i bipPMFamily :=
  ⟨stConn_monotone_circuit_depth_lb, rw92_bipPM_monotone_circuit_depth,
    matching_vs_stConn_monotone_depth_separation⟩

/-! ## Section 3: Balancing pillar -/

/-- A monotone formula read as a general propositional formula (variable `v` becomes `v.val`). -/
def monoToBForm {n : Nat} : MonoFormula n → BForm
  | .const b => if b then .top else .bot
  | .var v => .var v.val
  | .and l r => .and (monoToBForm l) (monoToBForm r)
  | .or l r => .or (monoToBForm l) (monoToBForm r)

/-- The truth assignment on `Nat`-indexed variables induced by `x : Assignment n`. -/
def natAssign {n : Nat} (x : Assignment n) : Nat → Bool :=
  fun k => if h : k < n then x ⟨k, h⟩ else false

/-- `monoToBForm` preserves semantics. -/
theorem bEval_monoToBForm {n : Nat} (φ : MonoFormula n) (x : Assignment n) :
    (monoToBForm φ).bEval (natAssign x) = φ.eval x := by
  induction φ with
  | const b => cases b <;> rfl
  | var v => simp [monoToBForm, natAssign, BForm.bEval, MonoFormula.eval]
  | and l r ihl ihr => simp only [monoToBForm, BForm.bEval, MonoFormula.eval, ihl, ihr]
  | or l r ihl ihr => simp only [monoToBForm, BForm.bEval, MonoFormula.eval, ihl, ihr]

/-- **General balancing versus monotone depth for matching.** Every monotone formula `φ` computing
`bipPMFn n` balances (Spira) into a general formula with the same values and depth at most
`6 * Nat.log2 (size + 2) + 4`, whereas `φ` itself, like every monotone formula for `bipPMFn n`,
has depth at least `(n - 1343) / 46080`. -/
theorem matching_general_spira_balance (n : Nat) (φ : MonoFormula (n * n))
    (hφ : ∀ x, φ.eval x = bipPMFn n x) :
    (∀ x, (spiraBalance (monoToBForm φ)).bEval (natAssign x) = bipPMFn n x) ∧
    (spiraBalance (monoToBForm φ)).bDepth ≤ 6 * Nat.log2 ((monoToBForm φ).bSize + 2) + 4 ∧
    n ≤ 46080 * φ.depth + 1343 :=
  ⟨fun x => by rw [bEval_spiraBalance, bEval_monoToBForm, hφ],
    bDepth_spiraBalance_le _, rw92_bipPM_monotone_formula_depth n φ hφ⟩

/-! ## Section 4: Communication pillar -/

/-- The reduction's two-run protocol is the published sequential composition `protoBind`. -/
theorem twoRun_eq_protoBind {m n : Nat} (hmn : m + 1 ≤ n) (π : KWProtocol (n * n))
    (ω : Relabel n × Relabel n) :
    twoRun hmn π ω = protoBind (oneRun (m := m) hmn π ω.1 (decodesDummy hmn ω.1))
      (fun b => oneRun hmn π ω.2 fun e => b && decodesDummy hmn ω.2 e) :=
  rfl

/-- **Communication pillar.** Razborov's bound on balanced instances (`disj_bpp_lb`), its extension
to every length, and the Raz–Wigderson reduction from disjointness to the matching game. -/
theorem matching_communication_atlas :
    (∀ {r c : Nat}, 1 ≤ r → HasBPPCost (disjFn (192 * r - 1)) c → r ≤ 120 * c + 6) ∧
    (∀ {m c : Nat}, HasBPPCost (disjFn m) c → m ≤ 23040 * c + 1342) ∧
    (∀ {m n : Nat}, m + 1 ≤ n → ∀ {π : KWProtocol (n * n)}, π.SolvesMonoKW (bipPMFn n) →
      HasBPPCost (disjFn m) (2 * π.depth)) :=
  ⟨fun hr h => disj_bpp_lb hr h, fun h => razborov_disj_linear h,
    fun hmn _ hπ => rw92_disj_hasBPPCost hmn hπ⟩

/-! ## Section 5: Capstone -/

/-- **Raz–Wigderson atlas.** All four pillars together:
1. the matching game is equivalent to monotone formula depth (Karchmer–Wigderson);
2. a depth-`d` protocol for the matching game on `K_{n,n}` gives a `2d`-bit bounded-error protocol
   for disjointness on `n - 1` bits, and disjointness on `m` bits needs `(m - 1342) / 23040` bits;
3. monotone circuits and formulas for bipartite and for general perfect matching need depth
   `(n - 1343) / 46080`, monotone formulas need leaf size `2 ^ ((n - 231743) / 184320)`, and
   `k`-matching needs depth `(k - 1343) / 46080`;
4. bipartite matching lies in no `mNC^i`, while `s-t` connectivity lies in `mNC²`. -/
theorem monotone_matching_depth_rw92_atlas :
    (∀ {n : Nat}, 0 < n → ∀ d : Nat,
      (∃ π : KWProtocol (n * n), π.depth ≤ d ∧ π.SolvesMonoKW (bipPMFn n)) ↔
        ∃ φ : MonoFormula (n * n), φ.depth ≤ d ∧ ∀ x, φ.eval x = bipPMFn n x) ∧
    (∀ {m n : Nat}, m + 1 ≤ n → ∀ {π : KWProtocol (n * n)}, π.SolvesMonoKW (bipPMFn n) →
      HasBPPCost (disjFn m) (2 * π.depth)) ∧
    (∀ {m c : Nat}, HasBPPCost (disjFn m) c → m ≤ 23040 * c + 1342) ∧
    (∀ (n : Nat) (C : MonotoneCircuit (n * n)), ComputesMonoFn C (bipPMFn n) →
      n ≤ 46080 * circuitDepth C + 1343) ∧
    (∀ (n : Nat) (C : MonotoneCircuit ((n + n) * (n + n))), ComputesMonoFn C (pmFn (n + n)) →
      n ≤ 46080 * circuitDepth C + 1343) ∧
    (∀ (n : Nat) (φ : MonoFormula (n * n)), (∀ x, φ.eval x = bipPMFn n x) →
      2 ^ ((n - 231743) / 184320) ≤ monoLeafSize φ) ∧
    (∀ (n : Nat) (φ : MonoFormula ((n + n) * (n + n))), (∀ x, φ.eval x = pmFn (n + n) x) →
      2 ^ ((n - 231743) / 184320) ≤ monoLeafSize φ) ∧
    (∀ (n k : Nat), k ≤ n → ∀ C : MonotoneCircuit (n * n), ComputesMonoFn C (kBipMatchFn n k) →
      k ≤ 46080 * circuitDepth C + 1343) ∧
    InMonotoneNCLevel 2 stConnFamily ∧ (∀ i, ¬ InMonotoneNCLevel i bipPMFamily) :=
  ⟨fun hn d => kw_bipPM_depth_iff hn d,
    matching_communication_atlas.2.2,
    matching_communication_atlas.2.1,
    rw92_matching_linear_monotone_depth.1,
    rw92_matching_linear_monotone_depth.2.1,
    rw92_matching_exp_monotone_formula_size.1,
    rw92_matching_exp_monotone_formula_size.2,
    rw92_k_matching_depth_lb.1,
    matching_vs_stConn_monotone_depth_separation.1,
    matching_vs_stConn_monotone_depth_separation.2.2.2⟩

end PNP.MonotoneMatchingDepthRW92Atlas
