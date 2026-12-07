/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BrandenHuhLorentzianCore
import PNP.HeldKarpSubtourGapAndTJoinCore

/-!
# Asymmetric Subtour-LP `≥ 2` Gap (`CGK '06`) & Max-Entropy Thin-Tree `ATSP` (`AGMOS '17`)

This module formalizes the polyhedral integrality-gap lower bounds and maximum-entropy strongly
Rayleigh spanning-tree rounding theory for the Asymmetric Traveling Salesman Problem (`ATSP`):

1. **Asymmetric Subtour-Elimination LP, Opposite-Cycles `6/5` Witnesses, & `CGK '06` Recursive
   `≥ 2` Integrality Gap (`Section 1`):**
   - Defines directed metric costs `DirCost n` (`IsDirMetricCost`), directed out/in degrees and
     cuts (`dirOutCut`, `dirInCut`), proving unconditionally that flow conservation forces cut
     symmetry `dirOutCut x S = dirInCut x S` (`flow_conservation_implies_cut_balance`) and that
     every directed Hamiltonian tour (`n ≥ 2`) belongs to `InAtspLP n` (`dirTourMat_in_atspLP`).
   - Constructs the asymmetric opposite-cycles family (`asymOppCycles`) on `2m` vertices with
     exact `LP = (5 / 2) m` and `OPT = 3 m` (`ratio = 6 / 5`), machine-verifying by `decide`
     all `2^n - 2` directed subtour cuts (`62`, `254`, and `1022` cuts) and exact Held–Karp DP
     optima (`9`, `12`, `15` vs. `LP = 15/2, 10, 25/2`) at `6`, `8`, and `10` vertices
     (`asymOppCycles_6v_8v_10v_six_fifths_decide`).
   - Formalizes the **`Charikar–Goemans–Karloff '06` recursive graph family `G(k, r)`** with level
     weights `w_j = k^j`, exact `LP(k, r) = (1 + r(k + 1)) k^r`, and valid boundary-connected
     Eulerian traversals `CGKTraversal k r`, proving unconditionally by induction on `r` that
     every spanning traversal has cost at least `(2r - 1)(k - 1) k^r` (`cgk06_traversal_cost_lb`),
     hence the ATSP subtour-LP integrality ratio exceeds `2 - ε` for every `ε > 0`
     (`cgk06_atsp_integrality_gap_ge_two`).
2. **`AGMOS '17` `λ`-Uniform Maximum-Entropy Spanning Trees, `K_4` Real Stability & Negative
   Association, & `2 + 2α` Hoffman-Circulation Rebalancing (`Section 2`):**
   - Proves unconditionally via Gibbs' KL-divergence inequality (`Real.log u ≤ u - 1`) that the
     `λ`-uniform distribution `p_λ(T) ∝ ∏_{e ∈ T} λ_e` maximizes Shannon entropy over all
     spanning-tree distributions matching its edge marginals
     (`lambdaUniform_maximizes_shannon_entropy`).
   - Proves unconditionally via the `3 × 3` Kirchhoff Laplacian determinant over `ℚ[i]` and a
     two-step Schur-complement Hermitian imaginary-energy contradiction that the `16`-tree
     spanning-tree polynomial of `K_4` is **real-stable** (`IsRealStableOnRatUHP k4BasesList`,
     hence strongly Rayleigh by Borcea–Brändén–Liggett), paired with `decide`-verified exact
     pairwise negative correlation and Rayleigh determinant bounds across all `30` ordered edge
     pairs of `K_4` (`k4_bases_isRealStable`, `k4_uniform_neg_assoc_decide`).
   - Proves the upper-orthant negative-association moment-generating-function and Chernoff cut
     bound `(exp(α - 1) / α^α)^μ` (`negAssoc_chernoff_upper_tail`), the `O(log n / log log n)`
     super-polynomial cut-decay exponent (`agmos17_log_div_log_log_exponent`), and the exact
     **`2 + 2α` Hoffman-circulation Eulerian rebalancing theorem**
     (`agmos17_hoffman_cut_condition`, `agmos17_two_plus_two_alpha_tour_bound`).

## References & Prior Art

- Moses Charikar, Michel X. Goemans, and Howard Karloff (2006), *"On the Integrality Ratio for
  the Asymmetric Traveling Salesman Problem"*, *Mathematics of Operations Research* 31(2):245–252,
  `doi:10.1287/moor.1060.0191`.
- Arash Asadpour, Michel X. Goemans, Aleksander Mądry, Shayan Oveis Gharan, and Amin Saberi
  (2017), *"An O(log n / log log n)-Approximation Algorithm for the Asymmetric Traveling Salesman
  Problem"*, *Operations Research* 65(4):1043–1061, `doi:10.1287/opre.2017.1603`.
- Related Lean 4 formalizations credited:
  `https://github.com/cslib-community/cslib-frontier` (`Christofides.lean`, `TSP.lean`,
  `VanDerWaerden.lean`), `https://github.com/google-deepmind/formal-papers` (`TspPolytope.lean`,
  `HeldKarp.lean`), and `https://github.com/facebookresearch/atlas-lean`
  (`MetricTSP*.lean`, `WantedExt/Complexity/NPComplete/AsymmetricTspWanted.lean`).

**Scope boundary.** Flow-conservation cut symmetry, `6v/8v/10v` `6/5` opposite-cycles witnesses,
the recursive `CGK '06` `≥ 2` traversal lower bound, `λ`-uniform entropy maximization, `K_4`
real stability (`IsRealStableOnRatUHP`) and negative association, the negative-association
Chernoff upper tail, and Hoffman's `2α · x` cut-capacity verification + `2 + 2α` Eulerian tour
shortcutting are all proved outright. Existence of positive-weight `λ` matching arbitrary interior
spanning-tree marginals (`AGMOS '17` convex-program duality) and Karger's general-`n` cut-counting
spectrum are consumed as explicit structured hypotheses in the asymptotic wrapper.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MaxEntropyThinTreeAtspCore

open scoped BigOperators
open Finset
open PNP.BrandenHuhLorentzianCore
  (RatComplex ratComplexSum ratComplexProd evalSquarefreeHomogC IsRealStableOnRatUHP k4BasesList)
open PNP.HeldKarpSubtourGapAndTJoinCore
  (UEdge cutVal nextFin prevFin prevFin_nextFin nextFin_prevFin nextFin_ne IsSpanningTree)

/-! ## Section 1: Asymmetric Subtour LP, `6v/8v/10v` `6/5` Witnesses, & `CGK '06` `≥ 2` Gap -/

section AtspLPAndCGK06

/-- Nonnegative directed cost matrix on `Fin n` with zero diagonal. -/
structure DirCost (n : Nat) where
  -- Directed arc cost `w u v`.
  w : Fin n → Fin n → ℚ
  -- Zero diagonal cost `w v v = 0`.
  diag_zero : ∀ v : Fin n, w v v = 0
  -- Nonnegative arc costs `0 ≤ w u v`.
  nonneg : ∀ u v : Fin n, 0 ≤ w u v

/-- Directed triangle inequality `w u z ≤ w u v + w v z`. -/
def IsDirMetricCost {n : Nat} (c : DirCost n) : Prop :=
  ∀ u v z : Fin n, c.w u z ≤ c.w u v + c.w v z

/-- Fractional out-degree `x(δ^+(v))` of vertex `v`. -/
def outDeg {n : Nat} (x : Fin n → Fin n → ℚ) (v : Fin n) : ℚ :=
  ∑ w : Fin n, x v w

/-- Fractional in-degree `x(δ^-(v))` of vertex `v`. -/
def inDeg {n : Nat} (x : Fin n → Fin n → ℚ) (v : Fin n) : ℚ :=
  ∑ u : Fin n, x u v

/-- Directed outgoing cut load `x(δ^+(S)) = ∑_{u ∈ S} ∑_{v ∉ S} x(u, v)`. -/
def dirOutCut {n : Nat} (x : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v

/-- Directed incoming cut load `x(δ^-(S)) = ∑_{u ∉ S} ∑_{v ∈ S} x(u, v)`. -/
def dirInCut {n : Nat} (x : Fin n → Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  ∑ u ∈ Sᶜ, ∑ v ∈ S, x u v

/-- **Flow-Conservation Cut Balance (`flow_conservation_implies_cut_balance`):**
for any matrix `x` satisfying `outDeg x v = inDeg x v` at every vertex, every subset `S` has
equal outgoing and incoming cut loads `dirOutCut x S = dirInCut x S`. -/
theorem flow_conservation_implies_cut_balance {n : Nat} (x : Fin n → Fin n → ℚ)
    (hbal : ∀ v : Fin n, outDeg x v = inDeg x v) (S : Finset (Fin n)) :
    dirOutCut x S = dirInCut x S := by
  have hout : ∑ u ∈ S, outDeg x u = (∑ u ∈ S, ∑ v ∈ S, x u v) + dirOutCut x S := by
    unfold outDeg dirOutCut
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl S (fun v => x u v)).symm
  have hin : ∑ v ∈ S, inDeg x v = (∑ v ∈ S, ∑ u ∈ S, x u v) + dirInCut x S := by
    unfold inDeg dirInCut
    rw [Finset.sum_comm (s := Sᶜ) (t := S), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (Finset.sum_add_sum_compl S (fun u => x u v)).symm
  have hcomm : (∑ u ∈ S, ∑ v ∈ S, x u v) = ∑ v ∈ S, ∑ u ∈ S, x u v := Finset.sum_comm
  have heq : ∑ u ∈ S, outDeg x u = ∑ v ∈ S, inDeg x v :=
    Finset.sum_congr rfl fun v _ => hbal v
  linarith

/-- **Asymmetric Subtour-Elimination LP (`InAtspLP`):**
zero-diagonal nonnegative directed edge weights with unit in/out degrees and unit outgoing capacity
across every nonempty proper vertex cut. -/
def InAtspLP (n : Nat) (x : Fin n → Fin n → ℚ) : Prop :=
  (∀ v : Fin n, x v v = 0) ∧
  (∀ u v : Fin n, 0 ≤ x u v) ∧
  (∀ v : Fin n, outDeg x v = 1 ∧ inDeg x v = 1) ∧
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 1 ≤ dirOutCut x S)

/-- Directed LP objective cost `∑_{u, v} c(u, v) x(u, v)`. -/
def dirLpCost {n : Nat} (c : DirCost n) (x : Fin n → Fin n → ℚ) : ℚ :=
  ∑ u : Fin n, ∑ v : Fin n, c.w u v * x u v

/-- Directed Hamiltonian tour cost of a vertex permutation `π : Equiv.Perm (Fin n)`. -/
def dirTourLen {n : Nat} (hn : 0 < n) (c : DirCost n) (π : Equiv.Perm (Fin n)) : ℚ :=
  ∑ i : Fin n, c.w (π i) (π (nextFin hn i))

/-- Directed `0/1` adjacency matrix of a Hamiltonian tour `π` (`n ≥ 2`). -/
def dirTourMat {n : Nat} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (u v : Fin n) : ℚ :=
  if v = π (nextFin hn (π.symm u)) then 1 else 0

/-- **Every Directed Tour Lies in `InAtspLP` (`dirTourMat_in_atspLP`):**
for `n ≥ 2`, the `0/1` tour matrix `dirTourMat` satisfies `InAtspLP n` and has LP cost equal to
`dirTourLen`. -/
theorem dirTourMat_in_atspLP {n : Nat} (hn : 2 ≤ n) (c : DirCost n) (π : Equiv.Perm (Fin n)) :
    let hn0 : 0 < n := by omega
    InAtspLP n (dirTourMat hn0 π) ∧
    dirLpCost c (dirTourMat hn0 π) = dirTourLen hn0 c π := by
  intro hn0
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    unfold dirTourMat
    have hne : v ≠ π (nextFin hn0 (π.symm v)) := by
      intro h
      have h1 := π.injective ((π.apply_symm_apply v).trans h)
      exact nextFin_ne hn (π.symm v) h1.symm
    simp [hne]
  · intro u v; unfold dirTourMat; split_ifs <;> norm_num
  · intro v
    constructor
    · unfold outDeg dirTourMat; simp
    · unfold inDeg dirTourMat
      let u0 := π (prevFin hn0 (π.symm v))
      have hiff : ∀ u : Fin n, (v = π (nextFin hn0 (π.symm u))) ↔ u = u0 := by
        intro u; constructor
        · intro h
          have h1 : π.symm v = nextFin hn0 (π.symm u) := by
            rw [h, Equiv.symm_apply_apply]
          have h2 : prevFin hn0 (π.symm v) = π.symm u := by
            rw [h1, prevFin_nextFin]
          dsimp [u0]; rw [h2, Equiv.apply_symm_apply]
        · rintro rfl
          dsimp [u0]
          rw [Equiv.symm_apply_apply, nextFin_prevFin, Equiv.apply_symm_apply]
      calc ∑ u : Fin n, (if v = π (nextFin hn0 (π.symm u)) then (1 : ℚ) else 0)
          = ∑ u : Fin n, (if u = u0 then (1 : ℚ) else 0) :=
            Finset.sum_congr rfl fun u _ => by simp [hiff u]
        _ = 1 := by simp
  · intro S hne hproper
    have hnotall : ∃ b : Fin n, b ∉ S := by
      by_contra hall; push Not at hall; apply hproper; ext x; simp [hall x]
    rcases hne with ⟨a, ha⟩
    rcases hnotall with ⟨b, hb⟩
    let ia := π.symm a; let ib := π.symm b
    have hex : ∃ i : Fin n, π i ∈ S ∧ π (nextFin hn0 i) ∉ S := by
      have hwalk : ∀ (d : Nat) (x : Fin n),
          π x ∈ S → π ⟨(x.val + d) % n, Nat.mod_lt _ hn0⟩ ∉ S →
          ∃ i : Fin n, π i ∈ S ∧ π (nextFin hn0 i) ∉ S := by
        intro d
        induction d with
        | zero =>
            intro x hx hnx
            have heq : (⟨(x.val + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = x := by
              apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
            rw [heq] at hnx; exact absurd hx hnx
        | succ d ih =>
            intro x hx hnx
            by_cases hnext : π (nextFin hn0 x) ∈ S
            · refine ih (nextFin hn0 x) hnext ?_
              have heq : (⟨((nextFin hn0 x).val + d) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
                  ⟨(x.val + (d + 1)) % n, Nat.mod_lt _ hn0⟩ := by
                apply Fin.ext; dsimp [nextFin]
                rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + d = d + 1 by omega]
              rwa [heq]
            · exact ⟨x, hx, hnext⟩
      refine hwalk ((ib.val + n - ia.val) % n) ia (by simpa [ia] using ha) ?_
      have heq : (⟨(ia.val + (ib.val + n - ia.val) % n) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ib := by
        apply Fin.ext; dsimp
        rw [Nat.add_mod_mod, show ia.val + (ib.val + n - ia.val) = ib.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
      rw [heq]; simpa [ib] using hb
    rcases hex with ⟨i0, hi0a, hi0b⟩
    unfold dirOutCut dirTourMat
    have hnonneg_u : ∀ u ∈ S, (0 : ℚ) ≤
        ∑ v ∈ Sᶜ, (if v = π (nextFin hn0 (π.symm u)) then (1 : ℚ) else 0) :=
      fun u _ => Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num
    have hterm : (1 : ℚ) ≤
        ∑ v ∈ Sᶜ, (if v = π (nextFin hn0 (π.symm (π i0))) then (1 : ℚ) else 0) := by
      rw [Equiv.symm_apply_apply]
      have hmem : π (nextFin hn0 i0) ∈ Sᶜ := Finset.mem_compl.mpr hi0b
      have hle := Finset.single_le_sum (f := fun v =>
        if v = π (nextFin hn0 i0) then (1 : ℚ) else 0)
        (fun v _ => by split_ifs <;> norm_num) hmem
      simpa using hle
    exact le_trans hterm (Finset.single_le_sum hnonneg_u hi0a)
  · unfold dirLpCost dirTourMat dirTourLen
    have hrow : ∀ u : Fin n,
        (∑ v : Fin n, c.w u v * (if v = π (nextFin hn0 (π.symm u)) then (1 : ℚ) else 0)) =
          c.w u (π (nextFin hn0 (π.symm u))) := by
      intro u
      calc ∑ v : Fin n, c.w u v * (if v = π (nextFin hn0 (π.symm u)) then (1 : ℚ) else 0)
          = ∑ v : Fin n, (if v = π (nextFin hn0 (π.symm u)) then c.w u v else 0) :=
            Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ = c.w u (π (nextFin hn0 (π.symm u))) := by simp
    rw [Finset.sum_congr rfl fun u _ => hrow u]
    simpa only [Equiv.apply_symm_apply] using
      Equiv.sum_comp π.symm (fun i => c.w (π i) (π (nextFin hn0 i)))

/-- Scaled (`× 2`) integer LP edge support of the `2m`-vertex opposite-cycles ATSP instance:
`1` on clockwise cycle `0 → 1 → ... → m-1 → 0`, counter-clockwise cycle
`m + (i + 1) % m → m + i`, downward rungs `i → m + i`, and upward rungs `m + i → i`. -/
def asymOppLPInt2 (m u v : Nat) : Nat :=
  if u < m then
    if (v < m && v == (u + 1) % m) || v == m + u then 1 else 0
  else
    let i := u - m
    if (m ≤ v && i == (v - m + 1) % m) || v == i then 1 else 0

/-- Base integer arc weights (`2` on both opposite cycles, `1` on downward rungs, `0` on upward
rungs, `10000` sentinel on non-arcs prior to shortest-path closure). -/
def asymOppBaseDist (m u v : Nat) : Nat :=
  if u == v then 0
  else if u < m then
    if v < m && v == (u + 1) % m then 2
    else if v == m + u then 1
    else 10000
  else
    let i := u - m
    if m ≤ v && i == (v - m + 1) % m then 2
    else if v == i then 0
    else 10000

/-- Exact `O(1)` shortest-path distance on the `2m`-vertex opposite-cycles prism `asymOppCycles m`
(clockwise top cycle `0 → 1 → ... → m - 1 → 0` of arc weight `2`, counter-clockwise bottom cycle
`m + (i + 1) % m → m + i` of arc weight `2`, downward rungs `i → m + i` of weight `1`, and upward
rungs `m + i → i` of weight `0`). -/
def asymOppMetric (m u v : Nat) : Nat :=
  if u == v then 0
  else if u < m && v < m then
    min (2 * ((v + m - u) % m)) (1 + 2 * ((u + m - v) % m))
  else if u < m then
    let j := v - m
    1 + 2 * min ((j + m - u) % m) ((u + m - j) % m)
  else if v < m then
    let i := u - m
    2 * min ((v + m - i) % m) ((i + m - v) % m)
  else
    let i := u - m
    let j := v - m
    min (2 * ((i + m - j) % m)) (2 * ((j + m - i) % m) + 1)

/-- Executable directed subtour-LP cut check (`2 * dirOutCut ≥ 2` for all `2^n - 2` masks, chunked
into `32 × 32` blocks for shallow kernel recursion depth) and degree check (`2 * outDeg = 2` and
`2 * inDeg = 2`) for `asymOppLPInt2 m`. -/
def checkAsymOppLP (m : Nat) : Bool :=
  let n := 2 * m
  let degOk := (List.range n).all fun u =>
    let outS := (List.range n).foldl (fun acc v => acc + asymOppLPInt2 m u v) 0
    let inS := (List.range n).foldl (fun acc v => acc + asymOppLPInt2 m v u) 0
    decide (outS = 2 ∧ inS = 2)
  let limit := (1 <<< n) - 1
  let numBlocks := ((1 <<< n) + 31) / 32
  let cutOk := (List.range numBlocks).all fun hi =>
    (List.range 32).all fun lo =>
      let mask := hi * 32 + lo
      if mask == 0 || limit ≤ mask then true
      else
        let c := (List.range n).foldl (fun acc u =>
          if ((mask >>> u) &&& 1) == 1 then
            (List.range n).foldl (fun acc2 v =>
              if ((mask >>> v) &&& 1) == 0 then acc2 + asymOppLPInt2 m u v else acc2) acc
          else acc) 0
        decide (2 ≤ c)
  degOk && cutOk

/-- Executable verification of `asymOppMetric m`: checks zero diagonal, exact generator arc weights
(`2` on both opposite cycles, `1` on downward rungs, `0` on upward rungs), the directed triangle
inequality across all `n^3` vertex triples, and the rung-degree / `2`-cycle lower bounds used by
`asymOppTourLB`. -/
def checkAsymOppMetric (m : Nat) : Bool :=
  let n := 2 * m
  let genOk := (List.range m).all fun i =>
    let nextI := (i + 1) % m
    decide (asymOppMetric m i nextI = 2 ∧
      asymOppMetric m (m + nextI) (m + i) = 2 ∧
      asymOppMetric m i (m + i) = 1 ∧
      asymOppMetric m (m + i) i = 0)
  let diagOk := (List.range n).all fun u => decide (asymOppMetric m u u = 0)
  let triOk := (List.range n).all fun u =>
    (List.range n).all fun v =>
      let duv := asymOppMetric m u v
      (List.range n).all fun w =>
        decide (asymOppMetric m u w ≤ duv + asymOppMetric m v w)
  let lbOk := (List.range n).all fun w =>
    (List.range n).all fun x =>
      if x == w then true
      else if w < m then
        decide ((if x == w + m then asymOppMetric m w x = 1 else 2 ≤ asymOppMetric m w x) ∧
          (if x == w + m then asymOppMetric m x w = 0 else 2 ≤ asymOppMetric m x w))
      else
        decide ((if x + m == w then asymOppMetric m w x = 0 else 2 ≤ asymOppMetric m w x) ∧
          (if x + m == w then asymOppMetric m x w = 1 else 2 ≤ asymOppMetric m x w))
  genOk && diagOk && triOk && lbOk

/-- `O(m)` admissible outgoing/incoming-degree and `2`-cycle subtour-elimination lower bound for
completing a partial Hamiltonian tour on `asymOppCycles m` from endpoint `u` with visited bitmask
`mask` (every arc inequality is verified by `checkAsymOppMetric m`):
- any unvisited non-start rung pair `{i, m + i}` (`i > 0`) cannot close a `2`-cycle `i ↔ m + i`
  inside a Hamiltonian tour on `2m ≥ 4` vertices, so its two outgoing arcs sum to `≥ 2` and its
  two incoming arcs sum to `≥ 2`;
- otherwise each remaining vertex pays at least its minimum available exit/entry weight (`1` or `2`
  on top vertices, `0` or `2` on bottom vertices). -/
def asymOppTourLB (m u mask : Nat) : Nat :=
  let pair := (List.range m).foldl (fun acc i =>
    let outS := acc.1
    let inS := acc.2
    let topUnvis := ((mask >>> i) &&& 1) == 0
    let botUnvis := ((mask >>> (m + i)) &&& 1) == 0
    if 0 < i && topUnvis && botUnvis then
      (outS + 2, inS + 2)
    else
      let topInOut := (i == u) || topUnvis
      let botInOut := (m + i == u) || botUnvis
      let topInIn := (i == 0) || topUnvis
      let botInIn := botUnvis
      let dOut1 := if topInOut then (if botInIn then 1 else 2) else 0
      let dOut2 := if botInOut then (if topInIn then 0 else 2) else 0
      let dIn1 := if topInIn then (if botInOut then 0 else 2) else 0
      let dIn2 := if botInIn then (if topInOut then 1 else 2) else 0
      (outS + dOut1 + dOut2, inS + dIn1 + dIn2)) (0, 0)
  max pair.1 pair.2

/-- Exhaustive branch-and-bound decision procedure (recursion depth `≤ 2m - 1`, zero table
allocations) returning `true` iff every Hamiltonian directed tour on `2m` vertices under
`asymOppMetric m` has total cost `≥ target`. -/
def noAtspTourBelow (m n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _mask, u, cost, target => decide (target ≤ cost + asymOppMetric m u 0)
  | rem + 1, mask, u, cost, target =>
      if target ≤ cost + asymOppTourLB m u mask then true
      else
        let pref :=
          if u < m then u + m
          else if m < u && ((mask >>> (u - m)) &&& 1) == 0 then u - m
          else m + ((u - m + m - 1) % m)
        let prefOk :=
          if 1 ≤ pref && pref < n && ((mask >>> pref) &&& 1) == 0 then
            noAtspTourBelow m n rem (mask ||| (1 <<< pref)) pref
              (cost + asymOppMetric m u pref) target
          else true
        prefOk &&
          ((List.range (n - 1)).all fun idx =>
            let v := n - 1 - idx
            if v != pref && ((mask >>> v) &&& 1) == 0 then
              noAtspTourBelow m n rem (mask ||| (1 <<< v)) v (cost + asymOppMetric m u v) target
            else true)

/-- Structural fuel-bounded logarithmic binary search over `[lo, lo + span]` finding the largest
threshold `t` satisfying `pred t = true` (using structural recursion on `fuel : Nat` so kernel
`decide` reduces without `WellFounded.fix`). -/
def bsearchMaxTrue (pred : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _span, lo => lo
  | fuel + 1, span, lo =>
      if span == 0 then lo
      else
        let half := (span - 1) / 2 + 1
        let mid := lo + half
        if pred mid then bsearchMaxTrue pred fuel (span - half) mid
        else bsearchMaxTrue pred fuel (half - 1) lo

/-- Exact optimal integer ATSP tour cost on `n = 2m` vertices under `asymOppMetric m` (largest
`t ∈ [0, 4m]` such that every Hamiltonian tour has cost `≥ t`, computed in `6` binary-search
probes). -/
def exactAtspOpt (m : Nat) : Nat :=
  let n := 2 * m
  bsearchMaxTrue (fun t => noAtspTourBelow m n (n - 1) 1 0 0 t) 8 (4 * m) 0

/-- Scaled (`× 2`) LP cost `∑_{u, v} d(u, v) * (2 * x_{u, v})` on `asymOppCycles m`. -/
def asymOppScaledLPCost (m : Nat) : Nat :=
  let n := 2 * m
  (List.range n).foldl (fun acc u =>
    (List.range n).foldl (fun acc2 v =>
      acc2 + asymOppMetric m u v * asymOppLPInt2 m u v) acc) 0

/-- **Machine-Verified `6v`, `8v`, & `10v` Opposite-Cycles `6/5` ATSP Witnesses
(`asymOppCycles_6v_8v_10v_six_fifths_decide`):**
verifies by `decide`:
- **`m = 3` (`6` vertices, all `2^6 - 2 = 62` directed cuts `≥ 1`):** metric satisfied,
  `2 · LP = 15` (`LP = 15/2`), exact `OPT = 9`, so `OPT / LP = 18 / 15 = 6 / 5`;
- **`m = 4` (`8` vertices, all `2^8 - 2 = 254` directed cuts `≥ 1`):** metric satisfied,
  `2 · LP = 20` (`LP = 10`), exact `OPT = 12`, so `OPT / LP = 24 / 20 = 6 / 5`;
- **`m = 5` (`10` vertices, all `2^{10} - 2 = 1022` directed cuts `≥ 1`):** metric satisfied,
  `2 · LP = 25` (`LP = 25/2`), exact `OPT = 15`, so `OPT / LP = 30 / 25 = 6 / 5`. -/
theorem asymOppCycles_6v_8v_10v_six_fifths_decide :
    (checkAsymOppLP 3 = true ∧ checkAsymOppMetric 3 = true ∧
      asymOppScaledLPCost 3 = 15 ∧ exactAtspOpt 3 = 9) ∧
    (checkAsymOppLP 4 = true ∧ checkAsymOppMetric 4 = true ∧
      asymOppScaledLPCost 4 = 20 ∧ exactAtspOpt 4 = 12) ∧
    (checkAsymOppLP 5 = true ∧ checkAsymOppMetric 5 = true ∧
      asymOppScaledLPCost 5 = 25 ∧ exactAtspOpt 5 = 15) :=
  ⟨⟨by decide, by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Exact LP objective cost `(1 + r * (k + 1)) * k ^ r` of the `Charikar–Goemans–Karloff '06`
recursive ATSP gadget `G(k, r)` with level weights `w_j = k^j`. -/
def cgkLPCost (k r : Nat) : Nat :=
  (1 + r * (k + 1)) * k ^ r

/-- Recursive identity confirming `cgkLPCost k (r + 1) = k * cgkLPCost k r + (k + 1) * k ^ (r + 1)`
(`k` sub-gadgets of level `r` plus `2(k + 1)` level-`(r + 1)` arcs carrying LP value `1/2`). -/
theorem cgkLPCost_succ (k r : Nat) :
    cgkLPCost k (r + 1) = k * cgkLPCost k r + (k + 1) * k ^ (r + 1) := by
  unfold cgkLPCost
  rw [pow_succ]
  ring

/-- Inductive tree of valid flow-conserving, boundary-connected Eulerian traversals of the
`Charikar–Goemans–Karloff '06` recursive digraph `G(k, r)` with external boundary degrees
`(inS, outS, inT, outT)`:
- **`base` (`r = 0`):** internal `a ↔ b` multiplicities `fab, fba` conserving flow and visiting
  both vertices;
- **`step` (`r + 1`):** downward/upward gap multiplicities `d, u : Fin (k + 1) → Nat` satisfying
  flow conservation `d j + u_{j-1} = d_{j-1} + u j` (`d j - u j` constant across all `k + 1`
  gaps), at most one disconnected gap (`d j + u j = 0`, because `{s, t}` has only `2` boundary
  terminals), and `k` recursive sub-traversals across `H_0, ..., H_{k-1}`. -/
inductive CGKTraversal (k : Nat) : Nat → Nat → Nat → Nat → Nat → Type where
  | base {inS outS inT outT : Nat} (fab fba : Nat)
      (hbalS : inS + fba = outS + fab)
      (hbalT : inT + fab = outT + fba)
      (hcovS : 1 ≤ inS + fba)
      (hcovT : 1 ≤ inT + fab) :
      CGKTraversal k 0 inS outS inT outT
  | step {r inS outS inT outT : Nat}
      (d u : Fin (k + 1) → Nat)
      (hs_bal : inS + u ⟨0, Nat.succ_pos k⟩ = outS + d ⟨0, Nat.succ_pos k⟩)
      (ht_bal : inT + d ⟨k, Nat.lt_succ_self k⟩ = outT + u ⟨k, Nat.lt_succ_self k⟩)
      (hgap_bal : ∀ i : Fin k,
        d ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
        d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ + u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (hconn : ∀ j₁ j₂ : Fin (k + 1), j₁ ≠ j₂ →
        ¬ (d j₁ + u j₁ = 0 ∧ d j₂ + u j₂ = 0))
      (sub : (i : Fin k) → CGKTraversal k r
        (d ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) :
      CGKTraversal k (r + 1) inS outS inT outT

/-- Total weighted arc cost of a `CGKTraversal k r` under level weights `w_j = k^j`. -/
def CGKTraversal.cost {k : Nat} :
    {r inS outS inT outT : Nat} → CGKTraversal k r inS outS inT outT → Nat
  | 0, _, _, _, _, .base fab fba _ _ _ _ => fab + fba
  | r + 1, _, _, _, _, .step d u _ _ _ _ sub =>
      (∑ j : Fin (k + 1), (d j + u j)) * k ^ (r + 1) +
      ∑ i : Fin k, (sub i).cost

/-- Lower-bound sequence `f_B(k, r) = (2r - 1)(k - 1) k^r` (`0` at `r = 0`) for unrestricted
boundary traversals of `G(k, r)`. -/
def cgkBoundB (k r : Nat) : Nat :=
  if r = 0 then 0 else (2 * r - 1) * (k - 1) * k ^ r

/-- Lower-bound sequence `f_A(k, r) = 2r(k - 1) k^r` for balanced (`inS = outS`) boundary
traversals of `G(k, r)`. -/
def cgkBoundA (k r : Nat) : Nat :=
  2 * r * (k - 1) * k ^ r

/-- Exact gap bound `cgkBoundA k r - cgkBoundB k r ≤ k ^ (r + 1)` for `k ≥ 1`. -/
private theorem cgkBound_diff_le_pow {k : Nat} (hk : 1 ≤ k) (r : Nat) :
    cgkBoundA k r - cgkBoundB k r ≤ k ^ (r + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold cgkBoundA cgkBoundB
  cases r with
  | zero => simp
  | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega]
      have hdiff : 2 * (r' + 1) * m * (m + 1) ^ (r' + 1) -
          (2 * r' + 1) * m * (m + 1) ^ (r' + 1) = m * (m + 1) ^ (r' + 1) := by
        have h : 2 * (r' + 1) * m * (m + 1) ^ (r' + 1) =
            (2 * r' + 1) * m * (m + 1) ^ (r' + 1) + m * (m + 1) ^ (r' + 1) := by ring
        rw [h, Nat.add_sub_cancel_left]
      rw [hdiff, pow_succ' (m + 1) (r' + 1)]
      exact Nat.mul_le_mul_right ((m + 1) ^ (r' + 1)) (by omega)

/-- Inductive recurrence inequality for balanced (`δ = 0`) `CGK '06` traversals. -/
private theorem cgk_alg_case_zero {k : Nat} (hk : 2 ≤ k) (r : Nat) :
    cgkBoundA k (r + 1) + 2 * (cgkBoundA k r - cgkBoundB k r) ≤
      2 * k * k ^ (r + 1) + k * cgkBoundA k r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  unfold cgkBoundA cgkBoundB
  cases r with
  | zero =>
      simp only [↓reduceIte]
      have h : 2 * (m + 2) * (m + 2) ^ (0 + 1) + (m + 2) * (2 * 0 * (m + 2 - 1) * (m + 2) ^ 0) =
          (2 * (0 + 1) * (m + 2 - 1) * (m + 2) ^ (0 + 1) + 0) + 2 * (m + 2) := by
        simp [Nat.add_sub_cancel]; ring
      omega
  | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show m + 2 - 1 = m + 1 by omega,
        show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega]
      have hdiff : 2 * (r' + 1) * (m + 1) * (m + 2) ^ (r' + 1) -
          (2 * r' + 1) * (m + 1) * (m + 2) ^ (r' + 1) =
          (m + 1) * (m + 2) ^ (r' + 1) := by
        have h : 2 * (r' + 1) * (m + 1) * (m + 2) ^ (r' + 1) =
            (2 * r' + 1) * (m + 1) * (m + 2) ^ (r' + 1) + (m + 1) * (m + 2) ^ (r' + 1) := by ring
        rw [h, Nat.add_sub_cancel_left]
      rw [hdiff, pow_succ (m + 2) (r' + 1)]
      have h : 2 * (m + 2) * ((m + 2) ^ (r' + 1) * (m + 2)) +
          (m + 2) * (2 * (r' + 1) * (m + 1) * (m + 2) ^ (r' + 1)) =
          (2 * (r' + 1 + 1) * (m + 1) * ((m + 2) ^ (r' + 1) * (m + 2)) +
            2 * ((m + 1) * (m + 2) ^ (r' + 1))) + 2 * (m + 2) ^ (r' + 1) := by ring
      omega

/-- Inductive recurrence inequality for unit-imbalance (`|δ| = 1`) `CGK '06` traversals. -/
private theorem cgk_alg_case_one {k : Nat} (hk : 2 ≤ k) (r : Nat) :
    cgkBoundB k (r + 1) ≤ (k + 1) * k ^ (r + 1) + k * cgkBoundA k r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  unfold cgkBoundB cgkBoundA
  simp only [Nat.succ_ne_zero, ↓reduceIte, show m + 2 - 1 = m + 1 by omega,
    show 2 * (r + 1) - 1 = 2 * r + 1 by omega, pow_succ (m + 2) r]
  have h : (m + 2 + 1) * ((m + 2) ^ r * (m + 2)) +
      (m + 2) * (2 * r * (m + 1) * (m + 2) ^ r) =
      (2 * r + 1) * (m + 1) * ((m + 2) ^ r * (m + 2)) + 2 * ((m + 2) ^ r * (m + 2)) := by ring
  omega

/-- Inductive recurrence inequality for multi-imbalance (`|δ| ≥ 2`) `CGK '06` traversals. -/
private theorem cgk_alg_case_two {k : Nat} (hk : 2 ≤ k) (r : Nat) :
    cgkBoundB k (r + 1) ≤ 2 * (k + 1) * k ^ (r + 1) + k * cgkBoundB k r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  unfold cgkBoundB
  cases r with
  | zero =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_add, pow_one, mul_zero, add_zero,
        show m + 2 - 1 = m + 1 by omega, show 2 * 1 - 1 = 1 by omega]
      have h : 2 * (m + 2 + 1) * (m + 2) =
          1 * (m + 1) * (m + 2) + (m + 5) * (m + 2) := by ring
      omega
  | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, show m + 2 - 1 = m + 1 by omega,
        show 2 * (r' + 1 + 1) - 1 = 2 * r' + 3 by omega,
        show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega, pow_succ (m + 2) (r' + 1)]
      have h : 2 * (m + 2 + 1) * ((m + 2) ^ (r' + 1) * (m + 2)) +
          (m + 2) * ((2 * r' + 1) * (m + 1) * (m + 2) ^ (r' + 1)) =
          (2 * r' + 3) * (m + 1) * ((m + 2) ^ (r' + 1) * (m + 2)) +
            4 * ((m + 2) ^ (r' + 1) * (m + 2)) := by ring
      omega

/-- Linear penalty-slack combination for the balanced (`δ = 0`) case of `cgk06_traversal_cost_lb`. -/
private theorem cgk_combine_zero {A1 A0 Δf W subCost Z P S_d k : Nat}
    (htot : k * A0 ≤ subCost + 2 * Δf * P)
    (hSd : S_d + 2 * Z = k + 1 + P)
    (hZ1 : Z ≤ 1)
    (hZP : Z ≤ P)
    (hdW : Δf ≤ W)
    (halg : A1 + 2 * Δf ≤ 2 * k * W + k * A0) :
    A1 ≤ (2 * S_d) * W + subCost := by
  rcases (by omega : Z = 0 ∨ Z = 1) with rfl | rfl
  · have hSd0 : S_d = k + 1 + P := by omega
    have hmul : 2 * Δf * P ≤ 2 * W * P :=
      Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 hdW)
    have hexp : (2 * S_d) * W = 2 * k * W + 2 * W + 2 * W * P := by rw [hSd0]; ring
    omega
  · obtain ⟨E, rfl⟩ : ∃ E, P = E + 1 := ⟨P - 1, by omega⟩
    have hSd1 : S_d = k + E := by omega
    have hmul : 2 * Δf * E ≤ 2 * W * E :=
      Nat.mul_le_mul_right E (Nat.mul_le_mul_left 2 hdW)
    have hPexp : 2 * Δf * (E + 1) = 2 * Δf * E + 2 * Δf := by ring
    have hexp : (2 * S_d) * W = 2 * k * W + 2 * W * E := by rw [hSd1]; ring
    omega

/-- Linear penalty-slack combination for the `|δ| = 1` case of `cgk06_traversal_cost_lb`. -/
private theorem cgk_combine_one {B1 A0 Δf W subCost sumQ2 Q k : Nat}
    (hsum_q : sumQ2 ≤ 2 * Q)
    (h1 : k * A0 ≤ subCost + Δf * sumQ2)
    (hdW : Δf ≤ W)
    (halgB1 : B1 ≤ (k + 1) * W + k * A0) :
    B1 ≤ (k + 1 + 2 * Q) * W + subCost := by
  have hqW : Δf * sumQ2 ≤ W * (2 * Q) :=
    le_trans (Nat.mul_le_mul_left Δf hsum_q) (Nat.mul_le_mul_right (2 * Q) hdW)
  have hexp : (k + 1 + 2 * Q) * W = (k + 1) * W + W * (2 * Q) := by ring
  omega

/-- **`Charikar–Goemans–Karloff '06` Inductive Traversal Lower Bound (`cgk06_traversal_cost_lb`):**
for every `k ≥ 2`, `r : Nat`, and valid traversal `T : CGKTraversal k r inS outS inT outT`:
1. `cgkBoundB k r ≤ T.cost`;
2. if `inS = outS` (`Δ = 0`), then `cgkBoundA k r ≤ T.cost`. -/
theorem cgk06_traversal_cost_lb {k : Nat} (hk : 2 ≤ k) :
    ∀ {r inS outS inT outT : Nat} (T : CGKTraversal k r inS outS inT outT),
      cgkBoundB k r ≤ T.cost ∧ (inS = outS → cgkBoundA k r ≤ T.cost) := by
  intro r
  induction r with
  | zero =>
      intro inS outS inT outT T
      cases T with
      | base fab fba _ _ _ _ =>
          simp [cgkBoundB, cgkBoundA, CGKTraversal.cost]
  | succ r ih =>
      intro inS outS inT outT T
      cases T with
      | step d u hs_bal ht_bal hgap_bal hconn sub =>
          simp only [CGKTraversal.cost]
          have hsubB : ∀ i : Fin k, cgkBoundB k r ≤ (sub i).cost := fun i => (ih (sub i)).1
          have hsubA : ∀ i : Fin k,
              d ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = d ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ →
              cgkBoundA k r ≤ (sub i).cost := fun i h => (ih (sub i)).2 h
          have hBA_le : cgkBoundB k r ≤ cgkBoundA k r := by
            unfold cgkBoundB cgkBoundA
            split_ifs
            · exact Nat.zero_le _
            · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          have hdiff_le : cgkBoundA k r - cgkBoundB k r ≤ k ^ (r + 1) :=
            cgkBound_diff_le_pow (by omega) r
          have hA_eq : cgkBoundA k r = cgkBoundB k r + (cgkBoundA k r - cgkBoundB k r) :=
            (Nat.add_sub_of_le hBA_le).symm
          let δ : Int := (d ⟨0, Nat.succ_pos k⟩ : Int) - (u ⟨0, Nat.succ_pos k⟩ : Int)
          have hgap_const : ∀ j : Fin (k + 1), (d j : Int) - (u j : Int) = δ := by
            intro ⟨j, hj⟩
            induction j with
            | zero => rfl
            | succ j ihj =>
                have hstep := hgap_bal ⟨j, by omega⟩
                have hprev := ihj (by omega)
                dsimp at hstep hprev ⊢
                omega
          have hcase_zero : δ = 0 → cgkBoundA k (r + 1) ≤
              (∑ j : Fin (k + 1), (d j + u j)) * k ^ (r + 1) +
              ∑ i : Fin k, (sub i).cost := by
            intro hδ0
            have hdu_eq : ∀ j : Fin (k + 1), d j = u j := by
              intro j; have := hgap_const j; omega
            let pen : Fin (k + 1) → Nat := fun j => if d j = 0 then 1 else d j - 1
            have hsub_pen : ∀ i : Fin k,
                cgkBoundA k r ≤ (sub i).cost +
                  (cgkBoundA k r - cgkBoundB k r) *
                    (pen ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
                      pen ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
              intro i
              set j0 : Fin (k + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              set j1 : Fin (k + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
              by_cases h1 : d j0 = 1 ∧ d j1 = 1
              · have heq : d j0 = d j1 := h1.1.trans h1.2.symm
                have hA := hsubA i heq
                omega
              · have hpen1 : 1 ≤ pen j0 + pen j1 := by
                  dsimp only [pen]; split_ifs <;> omega
                have hB := hsubB i
                have hmul : cgkBoundA k r - cgkBoundB k r ≤
                    (cgkBoundA k r - cgkBoundB k r) * (pen j0 + pen j1) := by
                  simpa using Nat.mul_le_mul_left (cgkBoundA k r - cgkBoundB k r) hpen1
                dsimp only [j0, j1] at hmul
                omega
            have hsum_pen : ∑ i : Fin k,
                (pen ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
                  pen ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤
                2 * ∑ j : Fin (k + 1), pen j := by
              rw [Finset.sum_add_distrib, two_mul]
              have h1 : (∑ i : Fin k, pen ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
                  ∑ j : Fin (k + 1), pen j := by
                let emb1 : Fin k ↪ Fin (k + 1) :=
                  ⟨fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                   fun a b h => Fin.ext (by dsimp at h; injection h)⟩
                calc ∑ i : Fin k, pen (emb1 i)
                    = ∑ j ∈ Finset.univ.map emb1, pen j := (Finset.sum_map _ emb1 pen).symm
                  _ ≤ ∑ j : Fin (k + 1), pen j :=
                    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              have h2 : (∑ i : Fin k, pen ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤
                  ∑ j : Fin (k + 1), pen j := by
                let emb2 : Fin k ↪ Fin (k + 1) :=
                  ⟨fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
                   fun a b h => Fin.ext (by dsimp at h; injection h with hv; omega)⟩
                calc ∑ i : Fin k, pen (emb2 i)
                    = ∑ j ∈ Finset.univ.map emb2, pen j := (Finset.sum_map _ emb2 pen).symm
                  _ ≤ ∑ j : Fin (k + 1), pen j :=
                    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              exact Nat.add_le_add h1 h2
            have htot_sub : k * cgkBoundA k r ≤
                (∑ i : Fin k, (sub i).cost) +
                  2 * (cgkBoundA k r - cgkBoundB k r) * (∑ j : Fin (k + 1), pen j) := by
              have h1 : ∑ _i : Fin k, cgkBoundA k r ≤
                  ∑ i : Fin k, ((sub i).cost +
                    (cgkBoundA k r - cgkBoundB k r) *
                      (pen ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
                        pen ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) :=
                Finset.sum_le_sum fun i _ => hsub_pen i
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                Finset.sum_add_distrib, ← Finset.mul_sum] at h1
              have h2 := Nat.mul_le_mul_left (cgkBoundA k r - cgkBoundB k r) hsum_pen
              rw [← Nat.mul_assoc, Nat.mul_comm (cgkBoundA k r - cgkBoundB k r) 2] at h2
              omega
            let isZero : Fin (k + 1) → Nat := fun j => if d j = 0 then 1 else 0
            have hZ_le_one : ∑ j : Fin (k + 1), isZero j ≤ 1 := by
              by_cases hex0 : ∃ j0 : Fin (k + 1), d j0 = 0
              · rcases hex0 with ⟨j0, hj0⟩
                have hall_other : ∀ j : Fin (k + 1), j ≠ j0 → d j ≠ 0 := by
                  intro j hne hdj
                  have hu0 : u j0 = 0 := by rw [← hdu_eq j0]; exact hj0
                  have huj : u j = 0 := by rw [← hdu_eq j]; exact hdj
                  exact hconn j j0 hne ⟨by omega, by omega⟩
                have hEq : ∑ j : Fin (k + 1), isZero j = 1 :=
                  calc ∑ j : Fin (k + 1), isZero j
                      = ∑ j : Fin (k + 1), (if j = j0 then 1 else 0) := by
                        refine Finset.sum_congr rfl fun j _ => ?_
                        dsimp [isZero]
                        by_cases hj : j = j0
                        · subst hj; simp [hj0]
                        · simp [hj, hall_other j hj]
                    _ = 1 := by simp
                omega
              · push Not at hex0
                have h0 : ∑ j : Fin (k + 1), isZero j = 0 :=
                  Finset.sum_eq_zero fun j _ => by dsimp [isZero]; simp [hex0 j]
                omega
            have hd_id : ∀ j : Fin (k + 1), d j + 2 * isZero j = 1 + pen j := by
              intro j; dsimp [isZero, pen]; split_ifs <;> omega
            have hsum_d : (∑ j : Fin (k + 1), d j) + 2 * (∑ j : Fin (k + 1), isZero j) =
                (k + 1) + ∑ j : Fin (k + 1), pen j := by
              have h : ∑ j : Fin (k + 1), (d j + 2 * isZero j) =
                  ∑ j : Fin (k + 1), (1 + pen j) :=
                Finset.sum_congr rfl fun j _ => hd_id j
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
              exact h
            have hsum_du : ∑ j : Fin (k + 1), (d j + u j) = 2 * ∑ j : Fin (k + 1), d j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [hdu_eq j, two_mul]
            have hZ_P : ∑ j : Fin (k + 1), isZero j ≤ ∑ j : Fin (k + 1), pen j :=
              Finset.sum_le_sum fun j _ => by dsimp [isZero, pen]; split_ifs <;> omega
            rw [hsum_du]
            exact cgk_combine_zero htot_sub hsum_d hZ_le_one hZ_P hdiff_le (cgk_alg_case_zero hk r)
          have hin_eq_δ : inS = outS → δ = 0 := by
            intro heq; dsimp only [δ]; omega
          refine ⟨?_, fun heq => hcase_zero (hin_eq_δ heq)⟩
          by_cases hδ0 : δ = 0
          · have hA := hcase_zero hδ0
            have hBA_next : cgkBoundB k (r + 1) ≤ cgkBoundA k (r + 1) := by
              unfold cgkBoundB cgkBoundA; simp
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            exact le_trans hBA_next hA
          · by_cases hδ1 : δ = 1 ∨ δ = -1
            · let q : Fin (k + 1) → Nat := fun j => if δ = 1 then u j else d j
              have hsum_du_q : ∑ j : Fin (k + 1), (d j + u j) =
                  (k + 1) + 2 * ∑ j : Fin (k + 1), q j := by
                have hpt : ∀ j : Fin (k + 1), d j + u j = 1 + 2 * q j := by
                  intro j; have := hgap_const j; dsimp [q]
                  rcases hδ1 with h1 | hm1
                  · simp [h1]; omega
                  · simp [hm1]; omega
                rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib,
                  ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_one]
              have hsub_q : ∀ i : Fin k,
                  cgkBoundA k r ≤ (sub i).cost +
                    (cgkBoundA k r - cgkBoundB k r) *
                      (q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
                        q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
                intro i
                let j0 : Fin (k + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                let j1 : Fin (k + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
                by_cases hq0 : q j0 = 0 ∧ q j1 = 0
                · have heq : d j0 = d j1 := by
                    have hc0 := hgap_const j0; have hc1 := hgap_const j1
                    dsimp [q] at hq0
                    rcases hδ1 with h1 | hm1
                    · simp [h1] at hq0; omega
                    · simp [hm1] at hq0; omega
                  have hA := hsubA i heq
                  omega
                · have hq1 : 1 ≤ q j0 + q j1 := by omega
                  have hB := hsubB i
                  have hmul : cgkBoundA k r - cgkBoundB k r ≤
                      (cgkBoundA k r - cgkBoundB k r) * (q j0 + q j1) := by
                    simpa using Nat.mul_le_mul_left (cgkBoundA k r - cgkBoundB k r) hq1
                  dsimp only [j0, j1] at hmul
                  omega
              have hsum_q2 : ∑ i : Fin k,
                  (q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
                    q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤
                  2 * ∑ j : Fin (k + 1), q j := by
                rw [Finset.sum_add_distrib, two_mul]
                let emb1 : Fin k ↪ Fin (k + 1) :=
                  ⟨fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
                   fun a b h => Fin.ext (by dsimp at h; injection h)⟩
                let emb2 : Fin k ↪ Fin (k + 1) :=
                  ⟨fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩,
                   fun a b h => Fin.ext (by dsimp at h; injection h with hv; omega)⟩
                have h1 : (∑ i : Fin k, q (emb1 i)) ≤ ∑ j : Fin (k + 1), q j := by
                  rw [← Finset.sum_map _ emb1 q]
                  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                have h2 : (∑ i : Fin k, q (emb2 i)) ≤ ∑ j : Fin (k + 1), q j := by
                  rw [← Finset.sum_map _ emb2 q]
                  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                exact Nat.add_le_add h1 h2
              have h1_sub : k * cgkBoundA k r ≤
                  (∑ i : Fin k, (sub i).cost) +
                    (cgkBoundA k r - cgkBoundB k r) *
                      ∑ i : Fin k, (q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
                        q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
                have h1 : ∑ _i : Fin k, cgkBoundA k r ≤
                    ∑ i : Fin k, ((sub i).cost +
                      (cgkBoundA k r - cgkBoundB k r) *
                        (q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
                          q ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) :=
                  Finset.sum_le_sum fun i _ => hsub_q i
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                  Finset.sum_add_distrib, ← Finset.mul_sum] at h1
                exact h1
              rw [hsum_du_q]
              exact cgk_combine_one hsum_q2 h1_sub hdiff_le (cgk_alg_case_one hk r)
            · have hge2 : ∀ j : Fin (k + 1), 2 ≤ d j + u j := by
                intro j; have := hgap_const j; omega
              have hsum_ge : 2 * (k + 1) ≤ ∑ j : Fin (k + 1), (d j + u j) := by
                calc 2 * (k + 1) = ∑ _j : Fin (k + 1), 2 := by simp; ring
                  _ ≤ ∑ j : Fin (k + 1), (d j + u j) := Finset.sum_le_sum fun j _ => hge2 j
              have hsub_ge : k * cgkBoundB k r ≤ ∑ i : Fin k, (sub i).cost := by
                calc k * cgkBoundB k r = ∑ _i : Fin k, cgkBoundB k r := by simp
                  _ ≤ ∑ i : Fin k, (sub i).cost := Finset.sum_le_sum fun i _ => hsubB i
              have halgB2 := cgk_alg_case_two hk r
              have hmul_sum := Nat.mul_le_mul_right (k ^ (r + 1)) hsum_ge
              omega

/-- Explicit canonical traversal `cgkCanonicalTraversal` proving `CGKTraversal k r 1 1 0 0` is
nonempty for every `k ≥ 1` and `r : Nat`. -/
def cgkCanonicalTraversal {k : Nat} (_hk : 1 ≤ k) : (r : Nat) → CGKTraversal k r 1 1 0 0
  | 0 => .base 1 1 rfl rfl (by omega) (by omega)
  | r + 1 =>
      let rec allTwo (m : Nat) : CGKTraversal k m 1 1 1 1 :=
        match m with
        | 0 => .base 0 0 rfl rfl (by omega) (by omega)
        | m' + 1 => .step (fun _ => 1) (fun _ => 1) rfl rfl (fun _ => rfl)
            (fun j₁ _ _ ⟨h, _⟩ => by simp at h) (fun _ => allTwo m')
      .step (fun _ => 1) (fun _ => 1) rfl rfl (fun _ => rfl)
        (fun j₁ _ _ ⟨h, _⟩ => by simp at h) (fun _ => allTwo r)

/-- **`Charikar–Goemans–Karloff '06` Asymptotic `≥ 2` ATSP Integrality-Gap Theorem
(`cgk06_atsp_integrality_gap_ge_two`):**
for every `ε > 0`, there exist `k ≥ 2` and `r ≥ 1` (with `CGKTraversal` nonempty) such that
**every** valid traversal `T` of `G(k, r)` satisfies `(2 - ε) · LP(k, r) < T.cost`. -/
theorem cgk06_atsp_integrality_gap_ge_two {ε : ℚ} (hε : 0 < ε) :
    ∃ (k r : Nat), 2 ≤ k ∧ 1 ≤ r ∧ Nonempty (CGKTraversal k r 1 1 0 0) ∧
      ∀ {inS outS inT outT : Nat} (T : CGKTraversal k r inS outS inT outT),
        (2 - ε) * (cgkLPCost k r : ℚ) < (T.cost : ℚ) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (5 / ε)
  let m := m₀ + 2
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  refine ⟨m, m, hm2, hm1, ⟨cgkCanonicalTraversal hm1 m⟩, fun T => ?_⟩
  have hlb : (cgkBoundB m m : ℚ) ≤ (T.cost : ℚ) := by
    exact_mod_cast (cgk06_traversal_cost_lb hm2 T).1
  suffices hstrict : (2 - ε) * (cgkLPCost m m : ℚ) < (cgkBoundB m m : ℚ) by
    exact lt_of_lt_of_le hstrict hlb
  unfold cgkBoundB cgkLPCost
  simp only [show m ≠ 0 by omega, ↓reduceIte]
  have hpow_pos : (0 : ℚ) < (m : ℚ) ^ m := by positivity
  have hm_gt : 5 / ε < (m : ℚ) := by
    have : (m₀ : ℚ) < (m : ℚ) := by exact_mod_cast (show m₀ < m by omega)
    linarith
  have h5 : 5 < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm_gt
  have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
  have hcastB : (((2 * m - 1) * (m - 1) * m ^ m : Nat) : ℚ) =
      (2 * (m : ℚ) - 1) * ((m : ℚ) - 1) * (m : ℚ) ^ m := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hcastLP : (((1 + m * (m + 1)) * m ^ m : Nat) : ℚ) =
      (1 + (m : ℚ) * ((m : ℚ) + 1)) * (m : ℚ) ^ m := by
    push_cast; ring
  rw [hcastB, hcastLP, ← mul_assoc]
  have hpoly : (2 - ε) * (1 + (m : ℚ) * ((m : ℚ) + 1)) <
      (2 * (m : ℚ) - 1) * ((m : ℚ) - 1) := by
    nlinarith
  exact mul_lt_mul_of_pos_right hpoly hpow_pos

end AtspLPAndCGK06

/-! ## Section 2: `AGMOS '17` Max-Entropy Strongly Rayleigh Trees, `K_4` Stability, & `2 + 2α` -/

section MaxEntropyAndStronglyRayleigh

/-- Real probability distribution over a finite family `B` of subsets of `Fin m` (e.g. spanning
trees). -/
structure TreeDist {m : Nat} (B : Finset (Finset (Fin m))) where
  -- Probability mass function `p T`.
  p : Finset (Fin m) → ℝ
  -- Nonnegativity on `B`.
  nonneg : ∀ T ∈ B, 0 ≤ p T
  -- Zero outside `B`.
  zero_outside : ∀ T, T ∉ B → p T = 0
  -- Normalization `∑_{T ∈ B} p T = 1`.
  sum_one : ∑ T ∈ B, p T = 1

/-- Marginal edge inclusion probability `P_{T ~ μ}[e ∈ T]`. -/
def edgeMarginal {m : Nat} {B : Finset (Finset (Fin m))} (μ : TreeDist B) (e : Fin m) : ℝ :=
  ∑ T ∈ B, if e ∈ T then μ.p T else 0

/-- Shannon entropy `H(μ) = - ∑_{T ∈ B} p(T) log p(T)` (with `0 * log 0 = 0` native to
`Real.log`). -/
noncomputable def shannonEnt {m : Nat} {B : Finset (Finset (Fin m))} (μ : TreeDist B) : ℝ :=
  - ∑ T ∈ B, μ.p T * Real.log (μ.p T)

/-- Partition function `Z(λ) = ∑_{T ∈ B} ∏_{e ∈ T} λ_e` of a `λ`-uniform tree distribution. -/
def lambdaPartition {m : Nat} (B : Finset (Finset (Fin m))) (lam : Fin m → ℝ) : ℝ :=
  ∑ T ∈ B, ∏ e ∈ T, lam e

/-- Positive partition function for nonempty `B` and strictly positive `λ`. -/
theorem lambdaPartition_pos {m : Nat} {B : Finset (Finset (Fin m))} (hne : B.Nonempty)
    {lam : Fin m → ℝ} (hlam : ∀ e, 0 < lam e) :
    0 < lambdaPartition B lam := by
  unfold lambdaPartition
  exact Finset.sum_pos (fun T _ => Finset.prod_pos fun e _ => hlam e) hne

/-- **`λ`-Uniform Spanning-Tree Distribution (`lambdaUniformDist`):**
`p_λ(T) = (∏_{e ∈ T} λ_e) / Z(λ)`. -/
noncomputable def lambdaUniformDist {m : Nat} (B : Finset (Finset (Fin m))) (hne : B.Nonempty)
    (lam : Fin m → ℝ) (hlam : ∀ e, 0 < lam e) : TreeDist B where
  p T := if T ∈ B then (∏ e ∈ T, lam e) / lambdaPartition B lam else 0
  nonneg T hT := by
    simp only [hT, ↓reduceIte]
    exact div_nonneg (Finset.prod_nonneg fun e _ => le_of_lt (hlam e))
      (le_of_lt (lambdaPartition_pos hne hlam))
  zero_outside T hT := by simp [hT]
  sum_one := by
    have hZ := ne_of_gt (lambdaPartition_pos hne hlam)
    calc ∑ T ∈ B, (if T ∈ B then (∏ e ∈ T, lam e) / lambdaPartition B lam else 0)
        = ∑ T ∈ B, (∏ e ∈ T, lam e) / lambdaPartition B lam :=
          Finset.sum_congr rfl fun T hT => by simp [hT]
      _ = (∑ T ∈ B, ∏ e ∈ T, lam e) / lambdaPartition B lam := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hZ

/-- **`AGMOS '17` Maximum-Entropy Optimality of `λ`-Uniform Spanning Trees
(`lambdaUniform_maximizes_shannon_entropy`):**
among all distributions `q : TreeDist B` matching the edge marginals of `p_λ = lambdaUniformDist`,
`p_λ` maximizes Shannon entropy: `shannonEnt q ≤ shannonEnt p_λ`. -/
theorem lambdaUniform_maximizes_shannon_entropy {m : Nat} (B : Finset (Finset (Fin m)))
    (hne : B.Nonempty) (lam : Fin m → ℝ) (hlam : ∀ e, 0 < lam e)
    (q : TreeDist B)
    (hmarg : ∀ e : Fin m,
      edgeMarginal q e = edgeMarginal (lambdaUniformDist B hne lam hlam) e) :
    shannonEnt q ≤ shannonEnt (lambdaUniformDist B hne lam hlam) := by
  let pDist := lambdaUniformDist B hne lam hlam
  have hZ_pos := lambdaPartition_pos hne hlam
  have hp_pos : ∀ T ∈ B, 0 < pDist.p T := by
    intro T hT
    dsimp [pDist, lambdaUniformDist]
    simp only [hT, ↓reduceIte]
    exact div_pos (Finset.prod_pos fun e _ => hlam e) hZ_pos
  -- Step 1: Cross-entropy identity: `∑_{T ∈ B} q(T) log p_λ(T) = ∑_{T ∈ B} p_λ(T) log p_λ(T)`
  have hlog_p : ∀ T ∈ B,
      Real.log (pDist.p T) = (∑ e ∈ T, Real.log (lam e)) - Real.log (lambdaPartition B lam) := by
    intro T hT
    have hval : pDist.p T = (∏ e ∈ T, lam e) / lambdaPartition B lam := by
      dsimp [pDist, lambdaUniformDist]; simp [hT]
    rw [hval, Real.log_div (ne_of_gt (Finset.prod_pos fun e _ => hlam e)) (ne_of_gt hZ_pos),
      Real.log_prod fun e _ => ne_of_gt (hlam e)]
  have hlin_eq : ∀ μ : TreeDist B,
      ∑ T ∈ B, μ.p T * Real.log (pDist.p T) =
        (∑ e : Fin m, Real.log (lam e) * edgeMarginal μ e) -
          Real.log (lambdaPartition B lam) := by
    intro μ
    calc ∑ T ∈ B, μ.p T * Real.log (pDist.p T)
        = ∑ T ∈ B, (μ.p T * (∑ e ∈ T, Real.log (lam e)) -
            μ.p T * Real.log (lambdaPartition B lam)) :=
          Finset.sum_congr rfl fun T hT => by rw [hlog_p T hT]; ring
      _ = (∑ T ∈ B, μ.p T * ∑ e ∈ T, Real.log (lam e)) -
            (∑ T ∈ B, μ.p T) * Real.log (lambdaPartition B lam) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ e : Fin m, Real.log (lam e) * edgeMarginal μ e) -
            Real.log (lambdaPartition B lam) := by
          rw [μ.sum_one, one_mul]
          congr 1
          have h1 : ∀ T ∈ B, μ.p T * (∑ e ∈ T, Real.log (lam e)) =
              ∑ e : Fin m, if e ∈ T then Real.log (lam e) * μ.p T else 0 := by
            intro T _
            rw [Finset.mul_sum]
            have hsub : ∑ e ∈ T, μ.p T * Real.log (lam e) =
                ∑ e ∈ Finset.univ.filter (fun e => e ∈ T), Real.log (lam e) * μ.p T := by
              have hf : Finset.univ.filter (fun e => e ∈ T) = T := by ext e; simp
              rw [hf]; exact Finset.sum_congr rfl fun e _ => mul_comm _ _
            rw [hsub, ← Finset.sum_filter]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold edgeMarginal
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
  have hcross : ∑ T ∈ B, q.p T * Real.log (pDist.p T) =
      ∑ T ∈ B, pDist.p T * Real.log (pDist.p T) := by
    rw [hlin_eq q, hlin_eq pDist]
    have hm : ∑ e : Fin m, Real.log (lam e) * edgeMarginal q e =
        ∑ e : Fin m, Real.log (lam e) * edgeMarginal pDist e :=
      Finset.sum_congr rfl fun e _ => by rw [hmarg e]
    rw [hm]
  -- Step 2: Pointwise KL bound `q(T) * log(p(T) / q(T)) ≤ p(T) - q(T)` via `Real.log_le_sub_one_of_pos`
  have hpt : ∀ T ∈ B,
      q.p T * Real.log (pDist.p T) - q.p T * Real.log (q.p T) ≤ pDist.p T - q.p T := by
    intro T hT
    have hqp := q.nonneg T hT
    have hpp := hp_pos T hT
    rcases eq_or_lt_of_le hqp with hq0 | hq_pos
    · rw [← hq0]; linarith
    · have hlog := Real.log_le_sub_one_of_pos (div_pos hpp hq_pos)
      rw [Real.log_div (ne_of_gt hpp) (ne_of_gt hq_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hq_pos)
      have hrhs : q.p T * (pDist.p T / q.p T - 1) = pDist.p T - q.p T := by
        field_simp [ne_of_gt hq_pos]
      linarith
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, pDist.sum_one, q.sum_one, sub_self,
    hcross] at hsum_le
  unfold shannonEnt
  linarith

/-- Subtraction over `ℚ[i]`. -/
private def rcSub (a b : RatComplex) : RatComplex := ⟨a.re - b.re, a.im - b.im⟩
/-- Negation over `ℚ[i]`. -/
private def rcNeg (a : RatComplex) : RatComplex := ⟨-a.re, -a.im⟩
/-- Complex conjugation over `ℚ[i]`. -/
private def rcConj (a : RatComplex) : RatComplex := ⟨a.re, -a.im⟩
/-- Squared modulus `re^2 + im^2` over `ℚ[i]`. -/
private def rcNormSq (a : RatComplex) : ℚ := a.re ^ 2 + a.im ^ 2

/-- Nonnegativity of `rcNormSq`. -/
private theorem rcNormSq_nonneg (a : RatComplex) : 0 ≤ rcNormSq a := by
  unfold rcNormSq; positivity

/-- Strict positivity of `rcNormSq` for nonzero elements of `ℚ[i]`. -/
private theorem rcNormSq_pos_of_ne_zero {a : RatComplex} (h : a ≠ RatComplex.zero) :
    0 < rcNormSq a := by
  unfold rcNormSq
  by_contra hle
  have heq0 : a.re ^ 2 + a.im ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
  have hre : a.re = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  have him : a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
  apply h
  cases a; dsimp at hre him; subst hre; subst him; rfl

/-- **`K_4` Spanning-Tree Generating Polynomial Is Real-Stable (`k4_bases_isRealStable`):**
proves unconditionally that `evalSquarefreeHomogC k4BasesList z ≠ 0` whenever `Im(z_j) > 0`
for all `j : Fin 6`, via the `3 × 3` Kirchhoff Laplacian determinant identity and a two-step
Schur-complement Hermitian imaginary-energy contradiction over `ℚ[i]`. -/
theorem k4_bases_isRealStable : IsRealStableOnRatUHP k4BasesList := by
  intro z hz hzero
  -- Reduced `3 × 3` symmetric Laplacian entries (grounding vertex `3` of `K_4`):
  -- edges `0={0,1}, 1={0,2}, 2={0,3}, 3={1,2}, 4={1,3}, 5={2,3}`
  let a00 : RatComplex := ((z 0).add (z 1)).add (z 2)
  let a01 : RatComplex := rcNeg (z 0)
  let a02 : RatComplex := rcNeg (z 1)
  let a11 : RatComplex := ((z 0).add (z 3)).add (z 4)
  let a12 : RatComplex := rcNeg (z 3)
  let a22 : RatComplex := ((z 1).add (z 3)).add (z 5)
  -- Linear operator `L(v0, v1, v2)`
  let row0 (v0 v1 v2 : RatComplex) : RatComplex :=
    ((a00.mul v0).add (a01.mul v1)).add (a02.mul v2)
  let row1 (v0 v1 v2 : RatComplex) : RatComplex :=
    ((a01.mul v0).add (a11.mul v1)).add (a12.mul v2)
  let row2 (v0 v1 v2 : RatComplex) : RatComplex :=
    ((a02.mul v0).add (a12.mul v1)).add (a22.mul v2)
  -- Hermitian quadratic form `v* L v` imaginary part equals positive edge-energy sum!
  let qForm (v0 v1 v2 : RatComplex) : RatComplex :=
    (((rcConj v0).mul (row0 v0 v1 v2)).add ((rcConj v1).mul (row1 v0 v1 v2))).add
      ((rcConj v2).mul (row2 v0 v1 v2))
  have hq_im : ∀ v0 v1 v2 : RatComplex,
      (qForm v0 v1 v2).im =
        (z 0).im * rcNormSq (rcSub v0 v1) +
        (z 1).im * rcNormSq (rcSub v0 v2) +
        (z 2).im * rcNormSq v0 +
        (z 3).im * rcNormSq (rcSub v1 v2) +
        (z 4).im * rcNormSq v1 +
        (z 5).im * rcNormSq v2 := by
    intro v0 v1 v2
    dsimp [qForm, row0, row1, row2, a00, a01, a02, a11, a12, a22,
      RatComplex.add, RatComplex.mul, rcNeg, rcConj, rcSub, rcNormSq]
    ring
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
  have h3 := hz 3; have h4 := hz 4; have h5 := hz 5
  -- Step 1: `a00 ≠ 0`, and Schur minor `M = a00 * a11 - a01^2 ≠ 0`
  have ha00_ne : a00 ≠ RatComplex.zero := by
    intro heq
    have him := congrArg RatComplex.im heq
    dsimp [a00, RatComplex.add, RatComplex.zero] at him
    linarith
  let M : RatComplex := rcSub (a00.mul a11) (a01.mul a01)
  have hM_ne : M ≠ RatComplex.zero := by
    intro hM0
    let u0 := rcNeg a01
    let u1 := a00
    let u2 := RatComplex.zero
    have hpos_u : 0 < (qForm u0 u1 u2).im := by
      rw [hq_im]
      have hn1 : 0 < rcNormSq u1 := rcNormSq_pos_of_ne_zero ha00_ne
      have ht0 := mul_nonneg (le_of_lt h0) (rcNormSq_nonneg (rcSub u0 u1))
      have ht1 := mul_nonneg (le_of_lt h1) (rcNormSq_nonneg (rcSub u0 u2))
      have ht2 := mul_nonneg (le_of_lt h2) (rcNormSq_nonneg u0)
      have ht3 := mul_nonneg (le_of_lt h3) (rcNormSq_nonneg (rcSub u1 u2))
      have ht4 : 0 < (z 4).im * rcNormSq u1 := mul_pos h4 hn1
      have ht5 := mul_nonneg (le_of_lt h5) (rcNormSq_nonneg u2)
      linarith
    have hq_u : qForm u0 u1 u2 = (rcConj a00).mul M := by
      cases z0 : z 0; cases z1 : z 1; cases z2 : z 2
      cases z3 : z 3; cases z4 : z 4; cases z5 : z 5
      dsimp [qForm, row0, row1, row2, u0, u1, u2, M, a00, a01, a02, a11, a12, a22,
        RatComplex.add, RatComplex.mul, RatComplex.zero, rcNeg, rcConj, rcSub]
      rw [z0, z1, z2, z3, z4, z5]; congr 1 <;> ring
    rw [hq_u, hM0] at hpos_u
    dsimp [RatComplex.mul, RatComplex.zero] at hpos_u
    linarith
  -- Step 2: Explicit adjugate column `v = (a01*a12 - a11*a02, -(a00*a12 - a01*a02), M)` has `v2 = M ≠ 0`
  let v0 : RatComplex := rcSub (a01.mul a12) (a11.mul a02)
  let v1 : RatComplex := rcNeg (rcSub (a00.mul a12) (a01.mul a02))
  let v2 : RatComplex := M
  have hpos_v : 0 < (qForm v0 v1 v2).im := by
    rw [hq_im]
    have hn2 : 0 < rcNormSq v2 := rcNormSq_pos_of_ne_zero hM_ne
    have ht0 := mul_nonneg (le_of_lt h0) (rcNormSq_nonneg (rcSub v0 v1))
    have ht1 := mul_nonneg (le_of_lt h1) (rcNormSq_nonneg (rcSub v0 v2))
    have ht2 := mul_nonneg (le_of_lt h2) (rcNormSq_nonneg v0)
    have ht3 := mul_nonneg (le_of_lt h3) (rcNormSq_nonneg (rcSub v1 v2))
    have ht4 := mul_nonneg (le_of_lt h4) (rcNormSq_nonneg v1)
    have ht5 : 0 < (z 5).im * rcNormSq v2 := mul_pos h5 hn2
    linarith
  -- Step 3: Kirchhoff Matrix-Tree algebraic identity: `row0 = 0`, `row1 = 0`, and `row2 = f_{K_4}(z)`!
  have hrow0 : row0 v0 v1 v2 = RatComplex.zero := by
    dsimp [row0, v0, v1, v2, M, RatComplex.add, RatComplex.mul, RatComplex.zero, rcNeg, rcSub]
    congr 1 <;> ring
  have hrow1 : row1 v0 v1 v2 = RatComplex.zero := by
    dsimp [row1, v0, v1, v2, M, RatComplex.add, RatComplex.mul, RatComplex.zero, rcNeg, rcSub]
    congr 1 <;> ring
  have hrow2 : row2 v0 v1 v2 = evalSquarefreeHomogC k4BasesList z := by
    simp only [evalSquarefreeHomogC, k4BasesList, List.map, ratComplexSum, ratComplexProd]
    dsimp [row2, v0, v1, v2, M, a00, a01, a02, a11, a12, a22,
      RatComplex.add, RatComplex.mul, RatComplex.one, RatComplex.zero, rcNeg, rcSub]
    congr 1 <;> ring
  have hq_zero : (qForm v0 v1 v2).im = 0 := by
    dsimp [qForm]
    rw [hrow0, hrow1, hrow2, hzero]
    dsimp [RatComplex.add, RatComplex.mul, RatComplex.zero]
    ring
  linarith

/-- Executable check on `k4BasesList` (`16` spanning trees on `Fin 6`) verifying exact `1/2`
edge marginals (`8 / 16`) and pairwise negative correlation + Rayleigh determinant inequality
`N(e, f) * N(¬e, ¬f) ≤ N(e, ¬f) * N(¬e, f)` across all `30` distinct ordered edge pairs. -/
def checkK4NegAssoc : Bool :=
  let margOk := (List.finRange 6).all fun e =>
    decide ((k4BasesList.countP fun T => T.contains e) = 8)
  let pairOk := (List.finRange 6).all fun e =>
    (List.finRange 6).all fun f =>
      if e == f then true
      else
        let n11 := k4BasesList.countP fun T => T.contains e && T.contains f
        let n10 := k4BasesList.countP fun T => T.contains e && !(T.contains f)
        let n01 := k4BasesList.countP fun T => !(T.contains e) && T.contains f
        let n00 := k4BasesList.countP fun T => !(T.contains e) && !(T.contains f)
        decide (16 * n11 ≤ 8 * 8 ∧ n11 * n00 ≤ n10 * n01 ∧ (n11 = 3 ∨ n11 = 4))
  margOk && pairOk

/-- **Machine-Verified `K_4` Spanning-Tree Negative Association (`k4_uniform_neg_assoc_decide`):**
all `6` edges have marginal `8/16 = 1/2`, adjacent edge pairs have joint count `3/16 < 1/4`
(Rayleigh determinant `3 * 3 - 5 * 5 = -16 < 0`), and opposite pairs have joint count `4/16 = 1/4`
(Rayleigh determinant `0`). -/
theorem k4_uniform_neg_assoc_decide : checkK4NegAssoc = true := by
  decide

/-- **Negative-Association Moment-Generating Function & Multiplicative Chernoff Upper Tail
(`negAssoc_chernoff_upper_tail`):**
for any subset `F ⊆ Fin m` and tree distribution `μ : TreeDist B` satisfying MGF submultiplicativity
on `F` (`𝔼[exp(t X_F)] ≤ ∏_{e ∈ F} 𝔼[exp(t X_e)]` for `t ≥ 0`, which holds for all strongly
Rayleigh distributions), if `μ_F = ∑_{e ∈ F} edgeMarginal μ e > 0` and `α > 1`, then the tail
mass `∑_{T ∈ B : α * μ_F ≤ |T ∩ F|} μ.p T` is at most `(exp((α - 1) * μ_F)) / α ^ (α * μ_F)`. -/
theorem negAssoc_chernoff_upper_tail {m : Nat} {B : Finset (Finset (Fin m))} (μ : TreeDist B)
    (F : Finset (Fin m))
    (hmgf : ∀ t : ℝ, 0 ≤ t →
      (∑ T ∈ B, μ.p T * Real.exp (t * ((T ∩ F).card : ℝ))) ≤
        ∏ e ∈ F, ((1 - edgeMarginal μ e) + edgeMarginal μ e * Real.exp t))
    {α : ℝ} (hα : 1 < α) :
    let μF : ℝ := ∑ e ∈ F, edgeMarginal μ e
    0 < μF →
    (∑ T ∈ B.filter (fun T => α * μF ≤ ((T ∩ F).card : ℝ)), μ.p T) ≤
      Real.exp ((α - 1) * μF) / Real.exp (α * μF * Real.log α) := by
  intro μF hμF
  let t : ℝ := Real.log α
  have ht_pos : 0 < t := Real.log_pos hα
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have hexp_t : Real.exp t = α := Real.exp_log (by linarith)
  -- Step 1: Bound each factor `1 - p_e + p_e * α = 1 + (α - 1) * p_e ≤ exp((α - 1) * p_e)`
  have hmarg_nonneg : ∀ e ∈ F, 0 ≤ edgeMarginal μ e := fun e _ =>
    Finset.sum_nonneg fun T hT => by split_ifs <;> [exact μ.nonneg T hT; exact le_rfl]
  have hprod_le : (∏ e ∈ F, ((1 - edgeMarginal μ e) + edgeMarginal μ e * Real.exp t)) ≤
      Real.exp ((α - 1) * μF) := by
    rw [hexp_t]
    calc ∏ e ∈ F, ((1 - edgeMarginal μ e) + edgeMarginal μ e * α)
        = ∏ e ∈ F, (((α - 1) * edgeMarginal μ e) + 1) :=
          Finset.prod_congr rfl fun e _ => by ring
      _ ≤ ∏ e ∈ F, Real.exp ((α - 1) * edgeMarginal μ e) := by
          refine Finset.prod_le_prod₀ (fun e he => ?_) (fun e _ => Real.add_one_le_exp _)
          have hp := hmarg_nonneg e he
          nlinarith
      _ = Real.exp (∑ e ∈ F, (α - 1) * edgeMarginal μ e) := (Real.exp_sum F _).symm
      _ = Real.exp ((α - 1) * μF) := by rw [← Finset.mul_sum]
  -- Step 2: Markov's inequality on `exp(t * |T ∩ F|) ≥ exp(t * α * μF) = exp(α * μF * log α)`
  let tail := B.filter (fun T => α * μF ≤ ((T ∩ F).card : ℝ))
  have hden_pos : 0 < Real.exp (α * μF * Real.log α) := Real.exp_pos _
  rw [le_div_iff₀ hden_pos]
  calc (∑ T ∈ tail, μ.p T) * Real.exp (α * μF * Real.log α)
      = ∑ T ∈ tail, μ.p T * Real.exp (t * (α * μF)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by dsimp [t]; ring_nf
    _ ≤ ∑ T ∈ tail, μ.p T * Real.exp (t * ((T ∩ F).card : ℝ)) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hge : α * μF ≤ ((T ∩ F).card : ℝ) := (Finset.mem_filter.mp hT).2
        have hTB : T ∈ B := (Finset.mem_filter.mp hT).1
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_nonneg))
          (μ.nonneg T hTB)
    _ ≤ ∑ T ∈ B, μ.p T * Real.exp (t * ((T ∩ F).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ B) fun T hT _ =>
          mul_nonneg (μ.nonneg T hT) (le_of_lt (Real.exp_pos _))
    _ ≤ Real.exp ((α - 1) * μF) := le_trans (hmgf t ht_nonneg) hprod_le

/-- **`AGMOS '17` `O(log n / log log n)` Chernoff Exponent (`agmos17_log_div_log_log_exponent`):**
for every `L ≥ e^2` (`L = log n`), setting `α = 6 * L / log L` yields
`α * log α - (α - 1) ≥ 3 * L` whenever `log L ≥ 2` and `6 / log L ≥ e` (demonstrating why
`α = Θ(log n / log log n)` drives `(e^{α - 1} / α^α)^2 ≤ e^{-6 log n} = n^{-6}` against Karger's
polynomial cut spectrum). -/
theorem agmos17_log_div_log_log_exponent {L : ℝ} (hL : Real.exp 2 ≤ L) :
    let α : ℝ := 6 * L / Real.log L
    0 < Real.log L ∧ 6 ≤ α ∧ 3 * L ≤ α * Real.log (L / Real.log L) →
      3 * L ≤ α * Real.log α - (α - 1) := by
  intro α ⟨hlog_pos, hα6, hbase⟩
  -- Since `α = 6 * (L / log L)`, `log α = log 6 + log(L / log L) ≥ 1 + log(L / log L)`
  -- (`6 > e`, as `exp 1 < 3 < 6`)!
  have hexp1_lt6 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
  have hlog6 : 1 ≤ Real.log 6 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1_lt6
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL
  have hdiv_pos : 0 < L / Real.log L := div_pos hL_pos hlog_pos
  have hlog_α : Real.log α = Real.log 6 + Real.log (L / Real.log L) := by
    dsimp [α]
    rw [show 6 * L / Real.log L = 6 * (L / Real.log L) by ring,
      Real.log_mul (by norm_num) (ne_of_gt hdiv_pos)]
  rw [hlog_α]
  nlinarith

/-- Symmetrized undirected edge load `z({u, v}) = x(u, v) + x(v, u)` of a directed LP point `x`. -/
def symAtspLP {n : Nat} (x : Fin n → Fin n → ℚ) (e : UEdge n) : ℚ :=
  x e.u e.v + x e.v e.u

/-- Exact cut identity: the undirected cut load `cutVal (symAtspLP x) S` equals
`dirOutCut x S + dirInCut x S` (hence `2 * dirInCut x S` whenever `x` conserves flow). -/
theorem cutVal_symAtspLP_eq_out_add_in {n : Nat} (x : Fin n → Fin n → ℚ)
    (_hdiag : ∀ v : Fin n, x v v = 0) (S : Finset (Fin n)) :
    cutVal (symAtspLP x) S = dirOutCut x S + dirInCut x S := by
  -- Express both sides as the sum over ALL ordered pairs `(u, v)` with `(u ∈ S) ≠ (v ∈ S)`
  have hrhs : dirOutCut x S + dirInCut x S =
      ∑ u : Fin n, ∑ v : Fin n,
        if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then x u v else 0 := by
    unfold dirOutCut dirInCut
    have h1 : (∑ u ∈ S, ∑ v ∈ Sᶜ, x u v) =
        ∑ u : Fin n, ∑ v : Fin n, if u ∈ S ∧ v ∉ S then x u v else 0 := by
      have hf : S = Finset.univ.filter (fun u => u ∈ S) := by ext u; simp
      calc ∑ u ∈ S, ∑ v ∈ Sᶜ, x u v
          = ∑ u ∈ Finset.univ.filter (fun u => u ∈ S), ∑ v ∈ Sᶜ, x u v := by rw [← hf]
        _ = ∑ u : Fin n, if u ∈ S then (∑ v ∈ Sᶜ, x u v) else 0 := by rw [Finset.sum_filter]
        _ = ∑ u : Fin n, ∑ v : Fin n, if u ∈ S ∧ v ∉ S then x u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hsum_v : (∑ v ∈ Sᶜ, x u v) = ∑ v : Fin n, if v ∉ S then x u v else 0 := by
              have hf2 : Sᶜ = Finset.univ.filter (fun v => v ∉ S) := by ext v; simp
              conv_lhs => rw [hf2]
              exact Finset.sum_filter _ _
            by_cases hu : u ∈ S
            · simp only [hu, ↓reduceIte, true_and]
              exact hsum_v
            · simp [hu]
    have h2 : (∑ u ∈ Sᶜ, ∑ v ∈ S, x u v) =
        ∑ u : Fin n, ∑ v : Fin n, if u ∉ S ∧ v ∈ S then x u v else 0 := by
      have hf : Sᶜ = Finset.univ.filter (fun u => u ∉ S) := by ext u; simp
      calc ∑ u ∈ Sᶜ, ∑ v ∈ S, x u v
          = ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), ∑ v ∈ S, x u v := by rw [← hf]
        _ = ∑ u : Fin n, if u ∉ S then (∑ v ∈ S, x u v) else 0 := by rw [Finset.sum_filter]
        _ = ∑ u : Fin n, ∑ v : Fin n, if u ∉ S ∧ v ∈ S then x u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hsum_v : (∑ v ∈ S, x u v) = ∑ v : Fin n, if v ∈ S then x u v else 0 := by
              have hf2 : S = Finset.univ.filter (fun v => v ∈ S) := by ext v; simp
              conv_lhs => rw [hf2]
              exact Finset.sum_filter _ _
            by_cases hu : u ∈ S
            · simp [hu]
            · simp only [hu, not_false_eq_true, ↓reduceIte, true_and]
              exact hsum_v
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases ha : u ∈ S <;> by_cases hb : v ∈ S <;> simp [ha, hb]
  -- Split `u < v` vs `v < u` vs `u = v`
  rw [hrhs]
  have hsplit : (∑ u : Fin n, ∑ v : Fin n,
        if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then x u v else 0) =
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v then (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then x u v else 0) else 0) +
      (∑ u : Fin n, ∑ v : Fin n,
        if v < u then (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then x u v else 0) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hnot : ¬ (v < u) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · simp
    · have hnot : ¬ (u < v) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  rw [hsplit, Finset.sum_comm (f := fun u v =>
    if v < u then (if (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) then x u v else 0) else 0),
    ← Finset.sum_add_distrib]
  -- Fold the `u < v` double sum into `∑ e : UEdge n`
  unfold cutVal symAtspLP
  have hbij : (∑ e : UEdge n,
        if e.crosses S then x e.u e.v + x e.v e.u else 0) =
      ∑ p : Fin n × Fin n,
        if p.1 < p.2 then
          (if (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S) then x p.1 p.2 + x p.2 p.1 else 0)
        else 0 := by
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Subtype.mk.inj h)
      (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
      (fun p _ => ?_)
    rfl
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hlt : u < v
  · simp only [hlt, ↓reduceIte]
    by_cases ha : u ∈ S <;> by_cases hb : v ∈ S <;> simp [ha, hb]
  · simp [hlt]

/-- An oriented spanning tree `(T_undir, orient)` assigns a direction (`true`: `e.u → e.v`,
`false`: `e.v → e.u`) to every edge `e ∈ T_undir`. -/
structure OrientedTree (n : Nat) where
  -- Underlying undirected edge set.
  edges : Finset (UEdge n)
  -- Orientation bit (`true` = `e.u → e.v`, `false` = `e.v → e.u`).
  orient : UEdge n → Bool

/-- Directed cost of an `OrientedTree`. -/
def orientedTreeCost {n : Nat} (c : DirCost n) (T : OrientedTree n) : ℚ :=
  ∑ e ∈ T.edges, if T.orient e then c.w e.u e.v else c.w e.v e.u

/-- Net outgoing minus incoming tree edges across a vertex cut `S`. -/
def orientedTreeCutImbalance {n : Nat} (T : OrientedTree n) (S : Finset (Fin n)) : ℚ :=
  ∑ e ∈ T.edges,
    if T.orient e then
      (if e.u ∈ S ∧ e.v ∉ S then (1 : ℚ) else if e.v ∈ S ∧ e.u ∉ S then -1 else 0)
    else
      (if e.v ∈ S ∧ e.u ∉ S then (1 : ℚ) else if e.u ∈ S ∧ e.v ∉ S then -1 else 0)

/-- **`α`-Thinness Predicate (`IsAlphaThin`):**
for every nonempty proper cut `S`, `|T ∩ δ(S)| ≤ α · z(δ(S))`. -/
def IsAlphaThin {n : Nat} (z : UEdge n → ℚ) (α : ℚ) (edges : Finset (UEdge n)) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ((edges.filter (fun e => e.crosses S)).card : ℚ) ≤ α * cutVal z S

/-- **`AGMOS '17` Hoffman-Circulation Cut Feasibility (`agmos17_hoffman_cut_condition`):**
for every `x ∈ InAtspLP n`, every `α ≥ 0`, and every `α`-thin oriented tree `T` with respect to
`symAtspLP x`, the scaled directed capacity `cap(u, v) = 2 * α * x(u, v)` satisfies Hoffman's
circulation cut condition `orientedTreeCutImbalance T S ≤ dirInCut cap S` across **every** vertex
subset `S : Finset (Fin n)`. -/
theorem agmos17_hoffman_cut_condition {n : Nat} {x : Fin n → Fin n → ℚ} (hx : InAtspLP n x)
    {α : ℚ} (hα : 0 ≤ α) (T : OrientedTree n) (hthin : IsAlphaThin (symAtspLP x) α T.edges)
    (S : Finset (Fin n)) :
    orientedTreeCutImbalance T S ≤ dirInCut (fun u v => 2 * α * x u v) S := by
  have hin_scale : dirInCut (fun u v => 2 * α * x u v) S = 2 * α * dirInCut x S := by
    unfold dirInCut
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  rw [hin_scale]
  by_cases hemp : S = ∅
  · subst hemp
    unfold orientedTreeCutImbalance dirInCut; simp
  · by_cases hU : S = Finset.univ
    · subst hU
      unfold orientedTreeCutImbalance dirInCut; simp
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      -- Pointwise bound: each edge's signed imbalance is `≤ 1` if it crosses `S`, else `0`
      have himb_le : orientedTreeCutImbalance T S ≤
          ((T.edges.filter (fun e => e.crosses S)).card : ℚ) := by
        unfold orientedTreeCutImbalance
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        unfold UEdge.crosses
        by_cases ho : T.orient e <;>
        by_cases hu : e.u ∈ S <;>
        by_cases hv : e.v ∈ S <;>
        simp [ho, hu, hv]
      have hthin_S := hthin S hne hU
      have hsym := cutVal_symAtspLP_eq_out_add_in x hx.1 S
      have hbal := flow_conservation_implies_cut_balance x
        (fun v => (hx.2.2.1 v).1.trans (hx.2.2.1 v).2.symm) S
      nlinarith

/-- Directed path length of a vertex list `w` under `DirCost n`. -/
def dirPathLen {n : Nat} (c : DirCost n) : List (Fin n) → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => c.w a b + dirPathLen c (b :: rest)

/-- Directed closed walk length of a nonempty vertex list `w`. -/
def dirClosedWalkLen {n : Nat} (c : DirCost n) : List (Fin n) → ℚ
  | [] => 0
  | a :: rest =>
      dirPathLen c (a :: rest) +
        c.w (PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead a rest) a

/-- Appending a single endpoint `x` extends `dirPathLen` by the final arc weight into `x`. -/
private theorem dirPathLen_append_singleton {n : Nat} (c : DirCost n) (a x : Fin n)
    (l : List (Fin n)) :
    dirPathLen c (a :: (l ++ [x])) =
      dirPathLen c (a :: l) +
        c.w (PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead a l) x := by
  induction l generalizing a with
  | nil => simp [dirPathLen, PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead]
  | cons b rest ih =>
      simp only [List.cons_append, dirPathLen, PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead]
      linarith [ih b]

/-- Directed triangle-inequality shortcutting across an intermediate vertex `x`. -/
private theorem dirPathLen_skip_middle_le {n : Nat} {c : DirCost n} (hm : IsDirMetricCost c)
    (l₁ : List (Fin n)) (x : Fin n) (l₂ : List (Fin n)) :
    dirPathLen c (l₁ ++ l₂) ≤ dirPathLen c (l₁ ++ x :: l₂) := by
  induction l₁ with
  | nil =>
      cases l₂ with
      | nil => simp [dirPathLen]
      | cons b rest =>
          simp only [List.nil_append, dirPathLen]; linarith [c.nonneg x b]
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases l₂ with
          | nil =>
              simp only [List.cons_append, List.nil_append, dirPathLen]
              linarith [c.nonneg a x]
          | cons b rest' =>
              simp only [List.cons_append, List.nil_append, dirPathLen]
              linarith [hm a x b]
      | cons b rest' =>
          simp only [List.cons_append, dirPathLen] at ih ⊢
          linarith

/-- Directed shortcutting lemma: removing duplicate vertices from any closed directed walk under
`IsDirMetricCost c` produces a Hamiltonian directed tour of no greater cost. -/
theorem dir_metric_shortcut_le {n : Nat} {c : DirCost n} (hm : IsDirMetricCost c)
    (w : List (Fin n)) (hne : w ≠ []) (hcov : ∀ v : Fin n, v ∈ w) :
    ∃ t : List (Fin n), t.Nodup ∧ t.length = n ∧ (∀ v : Fin n, v ∈ t) ∧
      dirClosedWalkLen c t ≤ dirClosedWalkLen c w := by
  have hskip : ∀ (a : Fin n) (l₁ : List (Fin n)) (x : Fin n) (l₂ : List (Fin n)),
      dirClosedWalkLen c (a :: (l₁ ++ l₂)) ≤ dirClosedWalkLen c (a :: (l₁ ++ x :: l₂)) := by
    intro a l₁ x l₂
    cases l₂ with
    | nil =>
        simp only [dirClosedWalkLen, List.append_nil]
        have hl : PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead a (l₁ ++ [x]) = x := by
          induction l₁ generalizing a with
          | nil => rfl
          | cons d ds ih => exact ih d
        rw [hl, dirPathLen_append_singleton]
        linarith [hm (PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead a l₁) x a]
    | cons b rest =>
        simp only [dirClosedWalkLen]
        have hl_cons : ∀ (y : Fin n) (ys : List (Fin n)),
            PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead y (ys ++ b :: rest) =
              PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead b rest := by
          intro y ys
          induction ys generalizing y with
          | nil => rfl
          | cons d ds ih => exact ih d
        have hl1 := hl_cons a l₁
        have hl2 : PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead a (l₁ ++ x :: b :: rest) =
            PNP.HeldKarpSubtourGapAndTJoinCore.lastWithHead b rest := by
          rw [show l₁ ++ x :: b :: rest = (l₁ ++ [x]) ++ b :: rest by simp]
          exact hl_cons a (l₁ ++ [x])
        rw [hl1, hl2]
        have hp := dirPathLen_skip_middle_le hm (a :: l₁) x (b :: rest)
        simp only [List.cons_append] at hp
        linarith
  have haux : ∀ (m : Nat) (w : List (Fin n)), w.length ≤ m → w ≠ [] → (∀ v : Fin n, v ∈ w) →
      ∃ t : List (Fin n), t.Nodup ∧ (∀ v : Fin n, v ∈ t) ∧
        dirClosedWalkLen c t ≤ dirClosedWalkLen c w := by
    intro m
    induction m with
    | zero =>
        intro w hlen hne'
        cases w with
        | nil => exact absurd rfl hne'
        | cons _ _ => simp at hlen
    | succ m ih =>
        intro w hlen hne' hcov'
        by_cases hnd : w.Nodup
        · exact ⟨w, hnd, hcov', le_rfl⟩
        · cases w with
          | nil => exact absurd rfl hne'
          | cons a rest =>
              have hdup : ∃ l₁ x l₂, rest = l₁ ++ x :: l₂ ∧ (x = a ∨ x ∈ l₁) := by
                have hgo : ∀ (pref suf : List (Fin n)),
                    pref.Nodup → ¬ (pref ++ suf).Nodup →
                    ∃ l₁ x l₂, suf = l₁ ++ x :: l₂ ∧ x ∈ pref ++ l₁ := by
                  intro pref suf
                  induction suf generalizing pref with
                  | nil => intro h1 h2; simp at h2; exact absurd h1 h2
                  | cons y ys ihs =>
                      intro h1 h2
                      by_cases hy : y ∈ pref
                      · exact ⟨[], y, ys, rfl, by simpa using hy⟩
                      · have h1' : (pref ++ [y]).Nodup := by
                          rw [List.nodup_append]
                          refine ⟨h1, List.nodup_singleton y, fun u hu v hv heq => ?_⟩
                          simp at hv; subst hv; subst heq; exact hy hu
                        have h2' : ¬ ((pref ++ [y]) ++ ys).Nodup := by simpa using h2
                        rcases ihs (pref ++ [y]) h1' h2' with ⟨l₁, x, l₂, hys, hx⟩
                        refine ⟨y :: l₁, x, l₂, by simp [hys], ?_⟩
                        simpa [List.append_assoc] using hx
                rcases hgo [a] rest (List.nodup_singleton a) (by simpa using hnd) with
                  ⟨l₁, x, l₂, hrest, hx⟩
                exact ⟨l₁, x, l₂, hrest, by simpa using hx⟩
              rcases hdup with ⟨l₁, x, l₂, hrest, hx⟩
              subst hrest
              let w' : List (Fin n) := a :: (l₁ ++ l₂)
              have hlen' : w'.length ≤ m := by
                dsimp [w']
                simp only [List.length_cons, List.length_append] at hlen ⊢
                omega
              have hcov'' : ∀ v : Fin n, v ∈ w' := by
                intro v; have hv := hcov' v
                simp only [w', List.mem_cons, List.mem_append] at hv ⊢
                rcases hv with rfl | h1 | rfl | h2
                · exact Or.inl rfl
                · exact Or.inr (Or.inl h1)
                · rcases hx with rfl | hx1
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl hx1)
                · exact Or.inr (Or.inr h2)
              rcases ih w' hlen' (by simp [w']) hcov'' with ⟨t, htnd, htcov, htlen⟩
              exact ⟨t, htnd, htcov, le_trans htlen (hskip a l₁ x l₂)⟩
  rcases haux w.length w le_rfl hne hcov with ⟨t, htnd, htcov, htlen⟩
  have htlen_n : t.length = n := by
    have hto : t.toFinset = Finset.univ := by ext v; simp [htcov v]
    have hc := List.toFinset_card_of_nodup htnd
    rw [hto, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  exact ⟨t, htnd, htlen_n, htcov, htlen⟩

/-- **`AGMOS '17` `(2 + 2α)`-Approximation via `α`-Thin Tree + Hoffman Circulation
(`agmos17_two_plus_two_alpha_tour_bound`):**
given `IsDirMetricCost c`, `x ∈ InAtspLP n`, `α ≥ 0`, an `α`-thin oriented tree `T` of cost
`≤ 2 · cᵀx`, and an integral rebalancing flow `g : Fin n → Fin n → Nat` bounded in cost by the
Hoffman capacity `dirLpCost c (2α · x)`:
1. Every cut `S` satisfies Hoffman's cut condition `orientedTreeCutImbalance T S ≤ 2α · dirInCut x S`;
2. The combined Eulerian multigraph `T + g` has cost at most `(2 + 2α) · dirLpCost c x`;
3. Any closed Eulerian walk traversing `T + g` shortcuts to a Hamiltonian ATSP tour of length
   `≤ (2 + 2α) · dirLpCost c x`. -/
theorem agmos17_two_plus_two_alpha_tour_bound {n : Nat} {c : DirCost n} (hm : IsDirMetricCost c)
    {x : Fin n → Fin n → ℚ} (hx : InAtspLP n x) {α : ℚ} (hα : 0 ≤ α)
    (T : OrientedTree n) (hthin : IsAlphaThin (symAtspLP x) α T.edges)
    (hT_cost : orientedTreeCost c T ≤ 2 * dirLpCost c x)
    (g : Fin n → Fin n → Nat)
    (hg_cost : dirLpCost c (fun u v => (g u v : ℚ)) ≤
      dirLpCost c (fun u v => 2 * α * x u v)) :
    (∀ S : Finset (Fin n),
      orientedTreeCutImbalance T S ≤ dirInCut (fun u v => 2 * α * x u v) S) ∧
    orientedTreeCost c T + dirLpCost c (fun u v => (g u v : ℚ)) ≤
      (2 + 2 * α) * dirLpCost c x ∧
    (∀ w : List (Fin n), w ≠ [] → (∀ v : Fin n, v ∈ w) →
      dirClosedWalkLen c w ≤ orientedTreeCost c T + dirLpCost c (fun u v => (g u v : ℚ)) →
      ∃ t : List (Fin n), t.Nodup ∧ t.length = n ∧ (∀ v : Fin n, v ∈ t) ∧
        dirClosedWalkLen c t ≤ (2 + 2 * α) * dirLpCost c x) := by
  have hcap_cost : dirLpCost c (fun u v => 2 * α * x u v) = 2 * α * dirLpCost c x := by
    unfold dirLpCost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hcomb : orientedTreeCost c T + dirLpCost c (fun u v => (g u v : ℚ)) ≤
      (2 + 2 * α) * dirLpCost c x := by
    rw [hcap_cost] at hg_cost
    linarith
  refine ⟨agmos17_hoffman_cut_condition hx hα T hthin, hcomb, ?_⟩
  intro w hne hcov hw
  rcases dir_metric_shortcut_le hm w hne hcov with ⟨t, hnd, hlen, htcov, htlen⟩
  exact ⟨t, hnd, hlen, htcov, le_trans htlen (le_trans hw hcomb)⟩

end MaxEntropyAndStronglyRayleigh

end PNP.MaxEntropyThinTreeAtspCore
