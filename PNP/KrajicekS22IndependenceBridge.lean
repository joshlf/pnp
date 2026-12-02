/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekResAndCPCommInterp
import PNP.PudlakCuttingPlanesLowerBound
import PNP.STConnMonotoneDepthLowerBound

/-!
# Lower Bounds and Independence via Krajíček's Communication Interpolation

This module draws the consequences of J. Krajíček, *Interpolation Theorems, Lower Bounds for
Proof Systems, and Independence Results for Bounded Arithmetic*, J. Symbolic Logic
62(2):457–486, 1997, from the protocols built in `PNP.KrajicekResAndCPCommInterp`.

## Proof systems with Boolean communication interpolation (Sections 1–2)

`CliqueColoringCommSystem` packages a proof system for the split clique–coloring formulas
`cliqueColoringSplitCNF n k` (`PNP.MonotoneKWAndRazborovBarrier`) together with a certified
protocol for the monotone interpolation game of every refutation, of cost polynomial in the
refutation size. Compiling the protocol (`krajicek_monotone_interpolation`) and applying the
Razborov–Alon–Boppana bound gives exponential (`commSystem_exp_lb`) and super-polynomial
(`commSystem_superpoly_lb`) lower bounds. The three instances are DAG resolution, tree-like
resolution, and bounded-coefficient Cutting Planes (`CP*`, size measured as proof length plus
coefficient bound plus number of variables):
- `krajicek_dagRes_cliqueColoring_exp_lb`: `2 ^ t ≤ 2 * S` for DAG resolution,
- `krajicek_treeRes_cliqueColoring_exp_lb`: `2 ^ t ≤ S` for tree-like resolution,
- `krajicek_cpStar_cliqueColoring_exp_lb`: `2 ^ t ≤ S * (nZ * R + 2 * R + 1) * (4 * (2 * R + 1))`
  for `CP*` with coefficient bound `M` and `R = (number of variables) * M`,
for `cliqueColoringSplitCNF n (t ^ 2 + 1)` with `t ≥ 2`, `n ≥ 256 * t ^ 8`.

## `s`-`t` connectivity and tree-like resolution (Section 3)

`stConnSplitCNF N` is a split CNF whose `A`-part (with positive edge variables) says that a
layered reachability certificate reaches the sink, and whose `B`-part (with negative edge
variables) says that a layered closure set starting at the source avoids the sink. For every
graph exactly one side is satisfiable, so the monotone formula extracted from a tree-like
refutation computes directed `s`-`t` connectivity. Combining with the Karchmer–Wigderson
lower bounds of `PNP.STConnMonotoneDepthLowerBound` yields
`krajicek_treeRes_stConn_lb`: every tree-like refutation of `stConnSplitCNF N` (`N ≥ 2 ^ 52`)
has size at least `N ^ (log₂ N / 67626)` and height at least `(log₂ N) ^ 2 / 10404`.

## Bounded arithmetic (Section 4)

Krajíček derives independence results for relativized bounded arithmetic (`T¹₂(α)`, `S²₂(α)`) by
translating proofs of `Σ^b_1(α)` principles into small propositional refutations
(Paris–Wilkie translation) in systems with feasible communication interpolation. The theories
and the translation itself are **not** formalized here. Instead `BoundedArithCommTranslation`
states the translation as an explicit hypothesis: proofs of the relativized clique–coloring
principle become polynomial-size refutations in a system with Boolean communication
interpolation. `krajicek_s22_clique_coloring_independence` proves unconditionally that any
theory with such a translation does not prove the principle.

## `CP*` versus `CP` (Section 5)

`cpStar_boolean_vs_cp_real_contrast` places side by side the Boolean communication bound for
`CP*` (whose cost grows with the coefficient bound `M`) and Pudlák's monotone real circuit bound
for unrestricted Cutting Planes (`PNP.PudlakCuttingPlanesLowerBound`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.KrajicekS22IndependenceBridge

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.KrajicekCommInterpolationCore
open PNP.KrajicekResAndCPCommInterp

/-! ## Section 1: Proof Systems with Boolean Communication Interpolation -/

/-- A proof system for the split clique–coloring formulas whose refutations yield certified
protocols for the monotone interpolation game of total cost `≤ c * size ^ e + c`. -/
structure CliqueColoringCommSystem where
  -- Refutations of `cliqueColoringSplitCNF n k`.
  Ref : Nat → Nat → Type
  -- Size measure of a refutation.
  size : {n k : Nat} → Ref n k → Nat
  -- Protocol extracted from a refutation.
  proto : {n k : Nat} → Ref n k →
    DAGCommInterpProto (AliceInput (k * n) (n * n)) (BobInput (n * (k - 1)) (n * n)) (n * n)
  -- The protocol solves the monotone interpolation game.
  solves : ∀ {n k : Nat} (π : Ref n k), SolvesMonoInterpGame (cliqueColoringSplitCNF n k) (proto π)
  -- Multiplicative constant of the cost bound.
  c : Nat
  -- Exponent of the cost bound.
  e : Nat
  -- Polynomial cost bound.
  cost_le : ∀ {n k : Nat} (π : Ref n k), (proto π).totalCost ≤ c * size π ^ e + c

/-- A refutation in a communication-interpolation system yields a small monotone circuit
separating `k`-cliques from `(k - 1)`-colorings. -/
theorem commSystem_separates (Sys : CliqueColoringCommSystem) {n k : Nat} (π : Sys.Ref n k) :
    ∃ I : MonotoneCircuit (n * n), I.size ≤ Sys.c * Sys.size π ^ Sys.e + Sys.c ∧
      SeparatesCliqueColoring n k I := by
  obtain ⟨_, hsz, hA, hB⟩ := krajicek_monotone_interpolation _ _ (Sys.solves π)
  exact ⟨_, hsz ▸ Sys.cost_le π,
    fun K hK => hA _ (cliqueColoringSplitCNF_evalA_of_clique hK),
    fun col => hB _ (cliqueColoringSplitCNF_evalB_of_coloring col)⟩

/-- Every communication-interpolation system has Boolean monotone feasible interpolation in the
sense of `AdmitsBoolMonotoneInterpolation`. -/
theorem commSystem_boolMonotoneInterpolation (Sys : CliqueColoringCommSystem) :
    AdmitsBoolMonotoneInterpolation (fun n k s => ∃ π : Sys.Ref n k, Sys.size π ≤ s)
      Sys.c Sys.e := by
  intro n k s ⟨π, hπ⟩
  obtain ⟨I, hI, hsep⟩ := commSystem_separates Sys π
  refine ⟨I, Nat.le_trans hI ?_, hsep⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hπ _)) _

/-- **Exponential lower bound.** Every refutation of `cliqueColoringSplitCNF n (t ^ 2 + 1)`
(`t ≥ 2`, `n ≥ 256 * t ^ 8`) in a communication-interpolation system satisfies
`2 ^ t ≤ c * size ^ e + c`. -/
theorem commSystem_exp_lb (Sys : CliqueColoringCommSystem) {t n : Nat} (ht : 2 ≤ t)
    (hn : 256 * t ^ 8 ≤ n) (π : Sys.Ref n (t ^ 2 + 1)) :
    2 ^ t ≤ Sys.c * Sys.size π ^ Sys.e + Sys.c := by
  obtain ⟨I, hI, hsep⟩ := commSystem_separates Sys π
  exact Nat.le_trans (razborov_alon_boppana_exp_bound ht hn hsep) hI

/-- **Super-polynomial lower bound.** For every polynomial `A * n ^ d` and all large `n` there is
`k ≤ n` such that every refutation of `cliqueColoringSplitCNF n k` in a communication
interpolation system has size exceeding `A * n ^ d`. -/
theorem commSystem_superpoly_lb (Sys : CliqueColoringCommSystem) (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ k : Nat, k ≤ n ∧ ∀ π : Sys.Ref n k, A * n ^ d < Sys.size π := by
  obtain ⟨N, hN⟩ :=
    boolMonotoneInterpolation_superpoly_lower_bound (commSystem_boolMonotoneInterpolation Sys)
      A d
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, hk, hall⟩ := hN n hn
  exact ⟨k, hk, fun π => hall _ ⟨π, Nat.le_refl _⟩⟩

/-! ## Section 2: Resolution and `CP*` as Communication-Interpolation Systems -/

/-- DAG resolution with its `2`-bit protocols (cost `≤ 2 * size`). -/
def dagResCommSystem : CliqueColoringCommSystem where
  Ref n k := DAGResProof (cliqueColoringSplitCNF n k).toCNF
  size π := π.size
  proto π := resProto monoGadget _ π
  solves π := (krajicek_dagRes_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) π).1
  c := 2
  e := 1
  cost_le π := by
    have := (krajicek_dagRes_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) π).2.2.2.1
    simp only [Nat.pow_one]; omega

/-- Tree-like resolution with its tree protocols viewed as one-node DAG protocols. -/
def treeResCommSystem : CliqueColoringCommSystem where
  Ref n k := TreeResProof (cliqueColoringSplitCNF n k).toCNF
  size t := t.tree.size
  proto t := TreeCommInterpProto.toDAG (treeResProto monoGadget _ t.tree)
  solves t := (TreeCommInterpProto.toDAG_solves
    (krajicek_treeRes_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) t).1).1
  c := 1
  e := 1
  cost_le t := by
    have h := krajicek_treeRes_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) t
    have hc := (TreeCommInterpProto.toDAG_solves h.1).2.1
    have hl := (treeResProto monoGadget (cliqueColoringSplitCNF _ _) t.tree).leafCount_eq_cost_add_one
    rw [hc]
    have := h.2.1
    simp only [Nat.pow_one, Nat.one_mul]; omega

/-- A `CP*` refutation of `cliqueColoringSplitCNF n k` together with a coefficient bound. -/
structure CPStarRef (n k : Nat) where
  -- The Cutting Planes refutation.
  proof : CPProof (cliqueColoringSplitCNF n k).toCNF
  -- The coefficient bound `M`.
  bound : Nat
  -- Every coefficient of every line lies in `[-M, M]`.
  bounded : CPStarBound proof bound

/-- Size of a `CP*` refutation: number of lines plus coefficient bound plus number of variables. -/
def CPStarRef.size {n k : Nat} (π : CPStarRef n k) : Nat :=
  π.proof.size + π.bound + ccTotalVars n k

private theorem cpStar_poly (a M N nZ s : Nat) (hnZ : nZ ≤ N) (hs : a + M + N ≤ s)
    (ha : 1 ≤ a) :
    a * (nZ * (N * M) + (2 * (N * M) + 1)) * (4 * (2 * (N * M) + 1)) ≤ 48 * s ^ 6 := by
  have hs1 : 1 ≤ s := by omega
  have hR : N * M ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
  have hss : 1 ≤ s * s := Nat.mul_le_mul hs1 hs1
  have h1 : nZ * (N * M) ≤ s * (s * s) := Nat.mul_le_mul (by omega) hR
  have h3 : s * s ≤ s * (s * s) := Nat.le_mul_of_pos_left _ (by omega)
  have hB : nZ * (N * M) + (2 * (N * M) + 1) ≤ 4 * (s * (s * s)) := by omega
  have hC : 4 * (2 * (N * M) + 1) ≤ 12 * (s * s) := by omega
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (show a ≤ s by omega) hB) hC
  have heq : s * (4 * (s * (s * s))) * (12 * (s * s)) = 48 * s ^ 6 := by ring
  omega

/-- Bounded-coefficient Cutting Planes with Krajíček's protocols (cost `≤ 48 * size ^ 6`). -/
def cpStarCommSystem : CliqueColoringCommSystem where
  Ref := CPStarRef
  size π := π.size
  proto π := cpProto _ π.proof π.bound
  solves π := cpProto_solves _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) π.proof π.bound π.bounded
  c := 48
  e := 6
  cost_le := by
    intro n k π
    have h := (krajicek_cpStar_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) π.proof
      π.bound π.bounded).2.2.2.1
    have hpos : 1 ≤ π.proof.size := List.length_pos_of_ne_nil π.proof.nonempty
    have hnZ : n * n ≤ ccTotalVars n k := Nat.le_add_left _ _
    have hpoly := cpStar_poly π.proof.size π.bound (ccTotalVars n k) (n * n) π.size hnZ
      (Nat.le_refl _) hpos
    unfold blockSize at h
    exact Nat.le_trans h (Nat.le_trans hpoly (Nat.le_add_right _ _))

/-- **Krajíček's lower bound for DAG resolution via communication interpolation.** -/
theorem krajicek_dagRes_cliqueColoring_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) : 2 ^ t ≤ 2 * π.size := by
  obtain ⟨_, _, _, _, I, _, hI, hA, hB⟩ :=
    krajicek_dagRes_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) π
  have hsep : SeparatesCliqueColoring n (t ^ 2 + 1) I :=
    ⟨fun K hK => hA _ (cliqueColoringSplitCNF_evalA_of_clique hK),
      fun col => hB _ (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  exact Nat.le_trans (razborov_alon_boppana_exp_bound ht hn hsep) hI

/-- **Krajíček's lower bound for tree-like resolution via monotone formula interpolation.** -/
theorem krajicek_treeRes_cliqueColoring_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (τ : TreeResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) : 2 ^ t ≤ τ.tree.size := by
  have h := krajicek_treeRes_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) τ
  have hc := (TreeCommInterpProto.toDAG_solves h.1).2.1
  obtain ⟨_, hsz, hA, hB⟩ := krajicek_monotone_interpolation _ _ (treeResCommSystem.solves τ)
  have hsep : SeparatesCliqueColoring n (t ^ 2 + 1)
      (treeResCommSystem.proto τ).toMonotoneCircuit :=
    ⟨fun K hK => hA _ (cliqueColoringSplitCNF_evalA_of_clique hK),
      fun col => hB _ (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlow := razborov_alon_boppana_exp_bound ht hn hsep
  rw [hsz] at hlow
  change 2 ^ t ≤ (TreeCommInterpProto.toDAG (treeResProto monoGadget _ τ.tree)).totalCost at hlow
  rw [hc] at hlow
  have hl := (treeResProto monoGadget (cliqueColoringSplitCNF n (t ^ 2 + 1))
    τ.tree).leafCount_eq_cost_add_one
  have := h.2.1
  omega

/-- **Krajíček's lower bound for bounded-coefficient Cutting Planes.** Every `CP*` refutation
with coefficient bound `M` of `cliqueColoringSplitCNF n (t ^ 2 + 1)` satisfies
`2 ^ t ≤ S * (nZ * R + 2 * R + 1) * (4 * (2 * R + 1))` with `R = ccTotalVars n k * M`. -/
theorem krajicek_cpStar_cliqueColoring_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (M : Nat) (hM : CPStarBound π M) :
    2 ^ t ≤ π.size * blockSize (n * n) (ccTotalVars n (t ^ 2 + 1) * M) *
      (4 * (2 * (ccTotalVars n (t ^ 2 + 1) * M) + 1)) := by
  obtain ⟨_, _, _, _, I, _, hI, hA, hB⟩ :=
    krajicek_cpStar_comm_interp _ (cliqueColoringSplitCNF_zPosOnlyInA _ _) π M hM
  have hsep : SeparatesCliqueColoring n (t ^ 2 + 1) I :=
    ⟨fun K hK => hA _ (cliqueColoringSplitCNF_evalA_of_clique hK),
      fun col => hB _ (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  exact Nat.le_trans (razborov_alon_boppana_exp_bound ht hn hsep) hI

/-! ## Section 3: `s`-`t` Connectivity and Tree-Like Resolution -/

open PNP.MonotoneNCHierarchyCore (MonoBP MonoBPLabel)
open PNP.STConnMonotoneKWGameCore (stConnFn stConnBP stEdgeIdx stSource stSink)
open PNP.SemiMonotoneKRWComposition (monoLeafSize)

/-- Number of `A`-private variables: reachability bits `q_{k, v}` (`k ≤ N`) followed by edge
witness bits `e_{k, u, v}` (`k < N`). -/
abbrev stA (N : Nat) : Nat := (N + 1) * N + N * N * N

/-- Number of `B`-private variables: layered closure bits `r_{k, v}` (`k ≤ N`). -/
abbrev stB (N : Nat) : Nat := (N + 1) * N

private theorem lt_layer {N k v : Nat} (hk : k ≤ N) (hv : v < N) : k * N + v < (N + 1) * N := by
  have : k * N + N ≤ (N + 1) * N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

private theorem lt_cube {N k u v : Nat} (hk : k < N) (hu : u < N) (hv : v < N) :
    (k * N + u) * N + v < N * N * N := by
  have h1 : k * N + u < N * N := by
    have := lt_layer (N := N) (k := k) (v := u) (by omega) hu
    have : k * N + N ≤ N * N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
    omega
  have h2 : (k * N + u) * N + N ≤ N * N * N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
  omega

/-- Reachability bit `q_{k, v}`. -/
def qVar {N : Nat} (k : Fin (N + 1)) (v : Fin N) : Fin (stA N) :=
  ⟨k.val * N + v.val,
    Nat.lt_of_lt_of_le (lt_layer (Nat.lt_succ_iff.mp k.isLt) v.isLt) (Nat.le_add_right _ _)⟩

/-- Edge witness bit `e_{k, u, v}`: the certificate reaches `v` in layer `k + 1` via `u → v`. -/
def eVar {N : Nat} (k u v : Fin N) : Fin (stA N) :=
  ⟨(N + 1) * N + ((k.val * N + u.val) * N + v.val),
    Nat.add_lt_add_left (lt_cube k.isLt u.isLt v.isLt) _⟩

/-- Closure bit `r_{k, v}`. -/
def rVar {N : Nat} (k : Fin (N + 1)) (v : Fin N) : Fin (stB N) :=
  ⟨k.val * N + v.val, lt_layer (Nat.lt_succ_iff.mp k.isLt) v.isLt⟩

/-- `A`-literal. -/
def litX {N : Nat} (i : Fin (stA N)) (s : Bool) : Lit (stA N + stB N + N * N) :=
  ⟨splitVarX (stA N) (stB N) (N * N) i, s⟩

/-- `B`-literal. -/
def litY {N : Nat} (i : Fin (stB N)) (s : Bool) : Lit (stA N + stB N + N * N) :=
  ⟨splitVarY (stA N) (stB N) (N * N) i, s⟩

/-- Shared edge literal. -/
def litZ {N : Nat} (i : Fin (N * N)) (s : Bool) : Lit (stA N + stB N + N * N) :=
  ⟨splitVarZ (stA N) (stB N) (N * N) i, s⟩

/-- `A`-clauses: layer `0` contains only the source, layer `N` contains the sink, every vertex of
layer `k + 1` is in layer `k` or has a witnessed incoming edge from layer `k`. -/
def stClausesA (N : Nat) (hN : 2 ≤ N) : CNF (stA N + stB N + N * N) :=
  ((List.finRange N).filter (fun v => decide (v ≠ stSource N hN))).map
      (fun v => [litX (qVar 0 v) false]) ++
    [[litX (qVar (Fin.last N) (stSink N hN)) true]] ++
    (List.finRange N).flatMap (fun k => (List.finRange N).map (fun v =>
      litX (qVar k.succ v) false :: litX (qVar k.castSucc v) true ::
        (List.finRange N).map (fun u => litX (eVar k u v) true))) ++
    (List.finRange N).flatMap (fun k => (List.finRange N).flatMap (fun u =>
      (List.finRange N).flatMap (fun v =>
        [[litX (eVar k u v) false, litX (qVar k.castSucc u) true],
          [litX (eVar k u v) false, litZ (stEdgeIdx N u v) true]])))

/-- `B`-clauses: the closure contains the source, is closed under staying and under edges from
layer `k` to layer `k + 1`, and avoids the sink in layer `N`. -/
def stClausesB (N : Nat) (hN : 2 ≤ N) : CNF (stA N + stB N + N * N) :=
  [[litY (rVar 0 (stSource N hN)) true]] ++
    (List.finRange N).flatMap (fun k => (List.finRange N).map (fun v =>
      [litY (rVar k.castSucc v) false, litY (rVar k.succ v) true])) ++
    (List.finRange N).flatMap (fun k => (List.finRange N).flatMap (fun u =>
      (List.finRange N).map (fun v =>
        [litY (rVar k.castSucc u) false, litZ (stEdgeIdx N u v) false,
          litY (rVar k.succ v) true]))) ++
    [[litY (rVar (Fin.last N) (stSink N hN)) false]]

private theorem isVarY_litX {N : Nat} (i : Fin (stA N)) (s : Bool) :
    isVarY (stA N) (stB N) (N * N) (litX i s).var = false := by
  unfold litX isVarY splitVarX
  rw [decide_eq_false (Nat.not_le.mpr i.isLt), Bool.false_and]

private theorem isVarY_litZ {N : Nat} (i : Fin (N * N)) (s : Bool) :
    isVarY (stA N) (stB N) (N * N) (litZ i s).var = false := by
  unfold litZ isVarY splitVarZ
  rw [decide_eq_false (by omega : ¬ (stA N + stB N + i.val < stA N + stB N)), Bool.and_false]

private theorem isVarX_litY {N : Nat} (i : Fin (stB N)) (s : Bool) :
    isVarX (stA N) (stB N) (N * N) (litY i s).var = false := by
  unfold litY isVarX splitVarY
  exact decide_eq_false (by omega : ¬ (stA N + i.val < stA N))

private theorem isVarX_litZ {N : Nat} (i : Fin (N * N)) (s : Bool) :
    isVarX (stA N) (stB N) (N * N) (litZ i s).var = false := by
  unfold litZ isVarX splitVarZ
  exact decide_eq_false (by omega : ¬ (stA N + stB N + i.val < stA N))

private theorem isVarZ_litX {N : Nat} (i : Fin (stA N)) (s : Bool) :
    isVarZ (stA N) (stB N) (N * N) (litX i s).var = false := by
  unfold litX isVarZ splitVarX
  exact decide_eq_false (by have := i.isLt; omega : ¬ (stA N + stB N ≤ i.val))

/-- Membership in `stClausesA`, by kind of clause. -/
theorem mem_stClausesA {N : Nat} {hN : 2 ≤ N} {c : Clause (stA N + stB N + N * N)}
    (hc : c ∈ stClausesA N hN) :
    (∃ v : Fin N, v ≠ stSource N hN ∧ c = [litX (qVar 0 v) false]) ∨
    c = [litX (qVar (Fin.last N) (stSink N hN)) true] ∨
    (∃ k v : Fin N, c = litX (qVar k.succ v) false :: litX (qVar k.castSucc v) true ::
      (List.finRange N).map (fun u => litX (eVar k u v) true)) ∨
    (∃ k u v : Fin N, c = [litX (eVar k u v) false, litX (qVar k.castSucc u) true] ∨
      c = [litX (eVar k u v) false, litZ (stEdgeIdx N u v) true]) := by
  simp only [stClausesA, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, List.mem_singleton, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ((⟨v, hv, rfl⟩ | rfl) | ⟨k, v, rfl⟩) | ⟨k, u, v, h | h⟩
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨k, v, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, u, v, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, u, v, Or.inr h⟩))

/-- Membership in `stClausesB`, by kind of clause. -/
theorem mem_stClausesB {N : Nat} {hN : 2 ≤ N} {c : Clause (stA N + stB N + N * N)}
    (hc : c ∈ stClausesB N hN) :
    c = [litY (rVar 0 (stSource N hN)) true] ∨
    (∃ k v : Fin N, c = [litY (rVar k.castSucc v) false, litY (rVar k.succ v) true]) ∨
    (∃ k u v : Fin N, c = [litY (rVar k.castSucc u) false, litZ (stEdgeIdx N u v) false,
      litY (rVar k.succ v) true]) ∨
    c = [litY (rVar (Fin.last N) (stSink N hN)) false] := by
  simp only [stClausesB, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton, List.mem_flatMap] at hc
  rcases hc with ((rfl | ⟨k, v, rfl⟩) | ⟨k, u, v, rfl⟩) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨k, v, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, u, v, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- **Split `s`-`t` connectivity CNF.** `A` certifies reachability of the sink, `B` certifies a
closed set containing the source and avoiding the sink; edge variables are shared. -/
def stConnSplitCNF (N : Nat) (hN : 2 ≤ N) : SplitCNF (stA N) (stB N) (N * N) where
  clausesA := stClausesA N hN
  clausesB := stClausesB N hN
  onlyXZ := by
    intro c hc
    rcases mem_stClausesA hc with ⟨v, _, rfl⟩ | rfl | ⟨k, v, rfl⟩ | ⟨k, u, v, rfl | rfl⟩ <;>
      simp only [isAClause, List.all_cons, List.all_nil, isVarY_litX, isVarY_litZ, Bool.not_false,
        Bool.and_true, List.all_map, Function.comp_def, List.all_eq_true, implies_true,
        decide_true, Bool.true_and]
  onlyYZ := by
    intro c hc
    rcases mem_stClausesB hc with rfl | ⟨k, v, rfl⟩ | ⟨k, u, v, rfl⟩ | rfl <;>
      simp only [isBClause, List.all_cons, List.all_nil, isVarX_litY, isVarX_litZ, Bool.not_false,
        Bool.and_true]

/-- Edge variables occur only positively in the `A`-part. -/
theorem stConnSplitCNF_zPosOnlyInA (N : Nat) (hN : 2 ≤ N) : (stConnSplitCNF N hN).zPosOnlyInA := by
  intro c hc l hl hz
  rcases mem_stClausesA hc with ⟨v, _, rfl⟩ | rfl | ⟨k, v, rfl⟩ | ⟨k, u, v, rfl | rfl⟩
  · simp only [List.mem_singleton] at hl; subst hl; rw [isVarZ_litX] at hz; cases hz
  · simp only [List.mem_singleton] at hl; subst hl; rw [isVarZ_litX] at hz; cases hz
  · simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hl
    rcases hl with rfl | rfl | ⟨u, rfl⟩ <;> rw [isVarZ_litX] at hz <;> cases hz
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rw [isVarZ_litX] at hz <;> cases hz
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [isVarZ_litX] at hz; cases hz
    · rfl

private theorem divmod_layer {N k v : Nat} (hv : v < N) : (k * N + v) / N = k ∧ (k * N + v) % N = v := by
  have hN : 0 < N := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hv, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- Reachability of `v` from the source within `k` steps. -/
def reachK (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) (k : Nat) (v : Fin N) : Bool :=
  (stConnBP N hN).reachWithin z k (stSource N hN) v

/-- Reachability in `k + 1` steps unfolds into staying or taking one more edge. -/
theorem reachK_succ (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) (k : Nat) (v : Fin N) :
    reachK N hN z (k + 1) v = (reachK N hN z k v ||
      (List.finRange N).any (fun w => reachK N hN z k w && z (stEdgeIdx N w v))) := rfl

/-- Reachability in `0` steps holds only for the source. -/
theorem reachK_zero (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) (v : Fin N) :
    reachK N hN z 0 v = decide (stSource N hN = v) := rfl

/-- Directed `s`-`t` connectivity is reachability of the sink within `N` steps. -/
theorem stConnFn_eq_reachK (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) :
    stConnFn N hN z = reachK N hN z N (stSink N hN) := rfl

/-- Canonical `A`-assignment: true layered reachability and the edges used by it. -/
def stXAssign (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) : Assignment (stA N) := fun i =>
  if i.val < (N + 1) * N then
    reachK N hN z (i.val / N) ⟨i.val % N, Nat.mod_lt _ (by omega)⟩
  else
    reachK N hN z ((i.val - (N + 1) * N) / N / N) ⟨(i.val - (N + 1) * N) / N % N,
        Nat.mod_lt _ (by omega)⟩ &&
      z (stEdgeIdx N ⟨(i.val - (N + 1) * N) / N % N, Nat.mod_lt _ (by omega)⟩
        ⟨(i.val - (N + 1) * N) % N, Nat.mod_lt _ (by omega)⟩)

/-- Canonical `B`-assignment: the layered reachability sets. -/
def stYAssign (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) : Assignment (stB N) := fun i =>
  reachK N hN z (i.val / N) ⟨i.val % N, Nat.mod_lt _ (by omega)⟩

/-- The canonical `A`-assignment on reachability bits. -/
theorem stXAssign_q (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) (k : Fin (N + 1)) (v : Fin N) :
    stXAssign N hN z (qVar k v) = reachK N hN z k v := by
  obtain ⟨h1, h2⟩ := divmod_layer (k := k.val) v.isLt
  have hlt := lt_layer (Nat.lt_succ_iff.mp k.isLt) v.isLt
  simp only [stXAssign, qVar, hlt, ↓reduceIte]
  congr 1
  exact Fin.ext h2

/-- The canonical `A`-assignment on edge witness bits. -/
theorem stXAssign_e (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) (k u v : Fin N) :
    stXAssign N hN z (eVar k u v) = (reachK N hN z k u && z (stEdgeIdx N u v)) := by
  obtain ⟨h1, h2⟩ := divmod_layer (k := k.val * N + u.val) v.isLt
  obtain ⟨h3, h4⟩ := divmod_layer (k := k.val) u.isLt
  have hn : ¬ ((N + 1) * N + ((k.val * N + u.val) * N + v.val) < (N + 1) * N) := by omega
  have hs : (N + 1) * N + ((k.val * N + u.val) * N + v.val) - (N + 1) * N =
      (k.val * N + u.val) * N + v.val := by omega
  simp only [stXAssign, eVar, hn, ↓reduceIte, hs, h1, h2, h3, h4]

/-- The canonical `B`-assignment on closure bits. -/
theorem stYAssign_r (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N)) (k : Fin (N + 1)) (v : Fin N) :
    stYAssign N hN z (rVar k v) = reachK N hN z k v := by
  obtain ⟨h1, h2⟩ := divmod_layer (k := k.val) v.isLt
  simp only [stYAssign, rVar]
  congr 1
  exact Fin.ext h2

private theorem litX_eval {N : Nat} (i : Fin (stA N)) (s : Bool) (x : Assignment (stA N))
    (y : Assignment (stB N)) (z : Assignment (N * N)) :
    (litX i s).eval (splitAssign x y z) = (x i == s) := by
  simp only [litX, Lit.eval, splitAssign_varX]

private theorem litY_eval {N : Nat} (i : Fin (stB N)) (s : Bool) (x : Assignment (stA N))
    (y : Assignment (stB N)) (z : Assignment (N * N)) :
    (litY i s).eval (splitAssign x y z) = (y i == s) := by
  simp only [litY, Lit.eval, splitAssign_varY]

private theorem litZ_eval {N : Nat} (i : Fin (N * N)) (s : Bool) (x : Assignment (stA N))
    (y : Assignment (stB N)) (z : Assignment (N * N)) :
    (litZ i s).eval (splitAssign x y z) = (z i == s) := by
  simp only [litZ, Lit.eval, splitAssign_varZ]

/-- **Connected graphs satisfy `A`.** -/
theorem stConn_evalA (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N))
    (hz : stConnFn N hN z = true) : (stConnSplitCNF N hN).evalA (stXAssign N hN z) z = true := by
  unfold SplitCNF.evalA
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rcases mem_stClausesA hc with ⟨v, hv, rfl⟩ | rfl | ⟨k, v, rfl⟩ | ⟨k, u, v, rfl | rfl⟩
  · have h0 : reachK N hN z 0 v = false := by
      rw [reachK_zero]; exact decide_eq_false (fun h => hv h.symm)
    simp only [Clause.eval_cons, Clause.eval_nil, litX_eval, stXAssign_q, Fin.val_zero, h0,
      beq_self_eq_true, Bool.true_or]
  · rw [stConnFn_eq_reachK] at hz
    simp only [Clause.eval_cons, Clause.eval_nil, litX_eval, stXAssign_q, Fin.val_last, hz,
      beq_self_eq_true, Bool.true_or]
  · rw [Clause.eval_eq_true_iff]
    cases hk1 : reachK N hN z (k.val + 1) v with
    | false =>
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [litX_eval, stXAssign_q, Fin.val_succ, hk1, beq_self_eq_true]
    | true =>
        rw [reachK_succ] at hk1
        rcases Bool.or_eq_true_iff.mp hk1 with h | h
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp only [litX_eval, stXAssign_q, Fin.val_castSucc, h, beq_self_eq_true]
        · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h
          refine ⟨litX (eVar k w v) true, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩)), ?_⟩
          simp only [litX_eval, stXAssign_e, hw, beq_self_eq_true]
  · rw [Clause.eval_eq_true_iff]
    cases he : (reachK N hN z k u && z (stEdgeIdx N u v)) with
    | false =>
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [litX_eval, stXAssign_e, he, beq_self_eq_true]
    | true =>
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [litX_eval, stXAssign_q, Fin.val_castSucc, (Bool.and_eq_true_iff.mp he).1,
          beq_self_eq_true]
  · rw [Clause.eval_eq_true_iff]
    cases he : (reachK N hN z k u && z (stEdgeIdx N u v)) with
    | false =>
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [litX_eval, stXAssign_e, he, beq_self_eq_true]
    | true =>
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [litZ_eval, (Bool.and_eq_true_iff.mp he).2, beq_self_eq_true]

/-- **Disconnected graphs satisfy `B`.** -/
theorem stConn_evalB (N : Nat) (hN : 2 ≤ N) (z : Assignment (N * N))
    (hz : stConnFn N hN z = false) : (stConnSplitCNF N hN).evalB (stYAssign N hN z) z = true := by
  unfold SplitCNF.evalB
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rcases mem_stClausesB hc with rfl | ⟨k, v, rfl⟩ | ⟨k, u, v, rfl⟩ | rfl
  · have h0 : reachK N hN z 0 (stSource N hN) = true := by
      rw [reachK_zero]; exact decide_eq_true rfl
    simp only [Clause.eval_cons, Clause.eval_nil, litY_eval, stYAssign_r, Fin.val_zero, h0,
      beq_self_eq_true, Bool.true_or]
  · rw [Clause.eval_eq_true_iff]
    cases hr : reachK N hN z k v with
    | false =>
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [litY_eval, stYAssign_r, Fin.val_castSucc, hr, beq_self_eq_true]
    | true =>
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        have : reachK N hN z (k.val + 1) v = true := by
          rw [reachK_succ, hr, Bool.true_or]
        simp only [litY_eval, stYAssign_r, Fin.val_succ, this, beq_self_eq_true]
  · rw [Clause.eval_eq_true_iff]
    cases hr : reachK N hN z k u with
    | false =>
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [litY_eval, stYAssign_r, Fin.val_castSucc, hr, beq_self_eq_true]
    | true =>
        cases he : z (stEdgeIdx N u v) with
        | false =>
            refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            simp only [litZ_eval, he, beq_self_eq_true]
        | true =>
            refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            have : reachK N hN z (k.val + 1) v = true := by
              rw [reachK_succ]
              refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                ⟨u, List.mem_finRange u, ?_⟩))
              rw [hr, he]; rfl
            simp only [litY_eval, stYAssign_r, Fin.val_succ, this, beq_self_eq_true]
  · rw [stConnFn_eq_reachK] at hz
    simp only [Clause.eval_cons, Clause.eval_nil, litY_eval, stYAssign_r, Fin.val_last, hz,
      beq_self_eq_true, Bool.true_or]

/-- Leaf count of the formula read off a local tree. -/
theorem monoLeafSize_toMonoFormula {α β : Type} {m : Nat} (t : LocalTree α β m) :
    monoLeafSize t.toMonoFormula = t.leafCount := by
  induction t with
  | leaf l => cases l <;> rfl
  | alice _ l r ihl ihr =>
      simp only [LocalTree.toMonoFormula, monoLeafSize, LocalTree.leafCount, ihl, ihr]
  | bob _ l r ihl ihr =>
      simp only [LocalTree.toMonoFormula, monoLeafSize, LocalTree.leafCount, ihl, ihr]

/-- **Tree-like refutations of `stConnSplitCNF` compute `s`-`t` connectivity.** The monotone
formula extracted from a tree-like refutation computes `stConnFn` on every graph, has at most
as many leaves as the refutation has nodes, and has depth at most twice the refutation height. -/
theorem treeRes_stConn_formula (N : Nat) (hN : 2 ≤ N)
    (τ : TreeResProof (stConnSplitCNF N hN).toCNF) :
    (∀ z, (treeResProto monoGadget (stConnSplitCNF N hN) τ.tree).toMonoFormula.eval z =
      stConnFn N hN z) ∧
    monoLeafSize (treeResProto monoGadget (stConnSplitCNF N hN) τ.tree).toMonoFormula ≤
      τ.tree.size ∧
    (treeResProto monoGadget (stConnSplitCNF N hN) τ.tree).toMonoFormula.depth ≤
      2 * treeHeight τ.tree := by
  obtain ⟨_, hleaf, hdepth, hA, hB⟩ :=
    krajicek_treeRes_comm_interp _ (stConnSplitCNF_zPosOnlyInA N hN) τ
  refine ⟨fun z => ?_, by rw [monoLeafSize_toMonoFormula]; exact hleaf,
    by rw [LocalTree.toMonoFormula_depth]; exact hdepth⟩
  cases hz : stConnFn N hN z with
  | true => exact hA z ⟨_, stConn_evalA N hN z hz⟩
  | false => exact hB z ⟨_, stConn_evalB N hN z hz⟩

/-- Size threshold of the connectivity lower bounds implies at least two vertices. -/
theorem two_le_of_pow52 {N : Nat} (hN : 2 ^ 52 ≤ N) : 2 ≤ N :=
  Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 2 ^ 52) (Nat.le_refl _)) hN

/-- **Quasi-polynomial tree-like resolution lower bound for `s`-`t` connectivity via
communication interpolation.** For `N ≥ 2 ^ 52`, every tree-like refutation of
`stConnSplitCNF N` has at least `N ^ (log₂ N / 67626)` nodes, and its height `h` satisfies
`(log₂ N) ^ 2 ≤ 5202 * (2 * h)`. -/
theorem krajicek_treeRes_stConn_lb (N : Nat) (hN : 2 ^ 52 ≤ N)
    (τ : TreeResProof (stConnSplitCNF N (two_le_of_pow52 hN)).toCNF) :
    N ^ (Nat.log 2 N / 67626) ≤ τ.tree.size ∧
    (Nat.log 2 N) ^ 2 ≤ 5202 * (2 * treeHeight τ.tree) := by
  have hN2 : 2 ≤ N := two_le_of_pow52 hN
  obtain ⟨hcomp, hleaf, hdepth⟩ := treeRes_stConn_formula N hN2 τ
  have hl := PNP.STConnMonotoneDepthLowerBound.stConn_monotone_leafSize_lb N hN _ hcomp
  have hN47 : 2 ^ 47 ≤ N := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hN
  have hd := PNP.STConnMonotoneDepthLowerBound.stConn_monotone_formula_depth_lb N hN47 _ hcomp
  exact ⟨Nat.le_trans hl hleaf, Nat.le_trans hd (Nat.mul_le_mul_left _ hdepth)⟩

/-- **Krajíček's monotone-formula lower bounds for tree-like resolution.** Exponential for split
clique–coloring and quasi-polynomial (with `Ω(log² N)` height) for split `s`-`t` connectivity,
both derived from tree protocols and monotone formula interpolation. -/
theorem krajicek_treeRes_monotone_formula_lb :
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ τ : TreeResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ τ.tree.size) ∧
    (∀ (N : Nat) (hN : 2 ^ 52 ≤ N) (τ : TreeResProof (stConnSplitCNF N (two_le_of_pow52 hN)).toCNF),
      N ^ (Nat.log 2 N / 67626) ≤ τ.tree.size ∧
      (Nat.log 2 N) ^ 2 ≤ 5202 * (2 * treeHeight τ.tree)) :=
  ⟨fun ht hn τ => krajicek_treeRes_cliqueColoring_exp_lb ht hn τ,
    fun N hN τ => krajicek_treeRes_stConn_lb N hN τ⟩

/-! ## Section 4: Bounded Arithmetic Independence via Communication Interpolation -/

/-- **Translation interface (hypothesis, not a formalization of bounded arithmetic).** A theory
`T` (for instance `T¹₂(α)` or `S²₂(α)`) is represented only by the proposition `ProvesCC` that it
proves the relativized clique–coloring principle, together with the assumption that every such
proof translates into polynomial-size refutations of `cliqueColoringSplitCNF n k` in `Sys`. -/
structure BoundedArithCommTranslation (Sys : CliqueColoringCommSystem) where
  -- The theory proves the relativized clique–coloring principle.
  ProvesCC : Prop
  -- Translation into refutations of size `≤ A * n ^ d` for all `k ≤ n`.
  translate : ProvesCC → ∃ A d : Nat, ∀ n k : Nat, k ≤ n → ∃ π : Sys.Ref n k, Sys.size π ≤ A * n ^ d

/-- **Krajíček-style independence (polynomial translations).** A theory whose proofs of the
relativized clique–coloring principle translate into polynomial-size refutations in a system
with Boolean communication interpolation does not prove the principle. -/
theorem krajicek_s22_clique_coloring_independence (Sys : CliqueColoringCommSystem)
    (T : BoundedArithCommTranslation Sys) : ¬ T.ProvesCC := by
  intro hp
  obtain ⟨A, d, htr⟩ := T.translate hp
  obtain ⟨N, hN⟩ := commSystem_superpoly_lb Sys A d
  obtain ⟨k, hk, hall⟩ := hN N (Nat.le_refl _)
  obtain ⟨π, hπ⟩ := htr N k hk
  have := hall π
  omega

/-- Polynomials are eventually below `2 ^ m`. -/
theorem poly_lt_two_pow : ∀ (k c : Nat), ∃ T : Nat, ∀ m : Nat, T ≤ m → c * m ^ k < 2 ^ m := by
  intro k
  induction k with
  | zero =>
      intro c
      refine ⟨c + 1, fun m hm => ?_⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_trans (by omega) Nat.lt_two_pow_self
  | succ k ih =>
      intro c
      obtain ⟨T₁, hT₁⟩ := ih (c * 3 ^ (k + 1))
      refine ⟨2 * max T₁ 1, fun m hm => ?_⟩
      have hs1 : 1 ≤ m / 2 := by omega
      have hsT : T₁ ≤ m / 2 := by omega
      have hle : m ≤ 3 * (m / 2) := by omega
      have h2le : 2 * (m / 2) ≤ m := by omega
      have h1 : c * 3 ^ (k + 1) * (m / 2) ^ k < 2 ^ (m / 2) := hT₁ _ hsT
      have h2 : m / 2 < 2 ^ (m / 2) := Nat.lt_two_pow_self
      calc
        c * m ^ (k + 1) ≤ c * (3 * (m / 2)) ^ (k + 1) :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle _)
        _ = (c * 3 ^ (k + 1) * (m / 2) ^ k) * (m / 2) := by
          rw [Nat.mul_pow, Nat.pow_succ (m / 2) k]; ac_rfl
        _ < 2 ^ (m / 2) * 2 ^ (m / 2) := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (2 * (m / 2)) := by rw [← Nat.pow_add, Nat.two_mul]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h2le

/-- **Quasi-polynomial translation interface (hypothesis).** As `BoundedArithCommTranslation`,
but proofs translate into refutations of size `≤ A * 2 ^ ((log₂ n + 1) ^ d)`, the size regime
of the Paris–Wilkie translation of relativized bounded arithmetic. -/
structure QuasiPolyCommTranslation (Sys : CliqueColoringCommSystem) where
  -- The theory proves the relativized clique–coloring principle.
  ProvesCC : Prop
  -- Translation into quasi-polynomial-size refutations for all `k ≤ n`.
  translate : ProvesCC → ∃ A d : Nat, ∀ n k : Nat, k ≤ n →
    ∃ π : Sys.Ref n k, Sys.size π ≤ A * 2 ^ ((Nat.log 2 n + 1) ^ d)

/-- **Krajíček-style independence (quasi-polynomial translations).** A theory whose proofs of
the relativized clique–coloring principle translate into quasi-polynomial-size refutations in
a system with Boolean communication interpolation does not prove the principle. -/
theorem krajicek_quasipoly_clique_coloring_independence (Sys : CliqueColoringCommSystem)
    (T : QuasiPolyCommTranslation Sys) : ¬ T.ProvesCC := by
  intro hp
  obtain ⟨A, d, htr⟩ := T.translate hp
  let B := Sys.c * A ^ Sys.e + Sys.c
  obtain ⟨M₀, hM₀⟩ := poly_lt_two_pow d (B + Sys.e * 17 ^ d)
  let m := max M₀ 1
  have hm1 : 1 ≤ m := Nat.le_max_right _ _
  let t := 2 ^ m
  have ht : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
    simpa using this
  let n := 256 * t ^ 8
  have hn : n = 2 ^ (8 + 8 * m) := by
    show 256 * (2 ^ m) ^ 8 = 2 ^ (8 + 8 * m)
    rw [← Nat.pow_mul, Nat.pow_add]; ring
  have hlog : Nat.log 2 n = 8 + 8 * m := by rw [hn, Nat.log_pow (by omega)]
  have hk : t ^ 2 + 1 ≤ n := by
    have h1 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ t ^ 8 := Nat.pow_pos (by omega)
    omega
  obtain ⟨π, hπ⟩ := htr n (t ^ 2 + 1) hk
  have hlow := commSystem_exp_lb Sys ht (Nat.le_refl n) π
  rw [hlog] at hπ
  let P := (8 + 8 * m + 1) ^ d
  have hP : P ≤ 17 ^ d * m ^ d := by
    show (8 + 8 * m + 1) ^ d ≤ 17 ^ d * m ^ d
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  have hsz : Sys.c * Sys.size π ^ Sys.e + Sys.c ≤ B * 2 ^ (Sys.e * P) := by
    have h1 : Sys.size π ^ Sys.e ≤ (A * 2 ^ P) ^ Sys.e := Nat.pow_le_pow_left hπ _
    have h2 : (A * 2 ^ P) ^ Sys.e = A ^ Sys.e * 2 ^ (Sys.e * P) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm P]
    have h3 : 1 ≤ 2 ^ (Sys.e * P) := Nat.one_le_two_pow
    calc Sys.c * Sys.size π ^ Sys.e + Sys.c
        ≤ Sys.c * (A ^ Sys.e * 2 ^ (Sys.e * P)) + Sys.c * 2 ^ (Sys.e * P) := by
          rw [← h2]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.le_mul_of_pos_right _ h3)
      _ = B * 2 ^ (Sys.e * P) := by
          show _ = (Sys.c * A ^ Sys.e + Sys.c) * 2 ^ (Sys.e * P)
          rw [Nat.add_mul, Nat.mul_assoc]
  have hB : B * 2 ^ (Sys.e * P) < 2 ^ (B + Sys.e * P) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  have hexp : B + Sys.e * P < t := by
    have h1 := hM₀ m (Nat.le_max_left _ _)
    have h2 : Sys.e * P ≤ Sys.e * 17 ^ d * m ^ d := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hP
    have h3 : B ≤ B * m ^ d := Nat.le_mul_of_pos_right _ (Nat.pow_pos hm1)
    have h4 : (B + Sys.e * 17 ^ d) * m ^ d = B * m ^ d + Sys.e * 17 ^ d * m ^ d := Nat.add_mul _ _ _
    show B + Sys.e * P < 2 ^ m
    omega
  have hfin : 2 ^ (B + Sys.e * P) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hexp)
  have : 2 ^ t < 2 ^ t := Nat.lt_of_le_of_lt hlow (Nat.lt_of_le_of_lt hsz (Nat.lt_of_lt_of_le hB hfin))
  exact Nat.lt_irrefl _ this

/-- Independence for the three concrete systems: DAG resolution, tree-like resolution, and
`CP*` (with polynomial-size translations). -/
theorem krajicek_independence_for_resolution_and_cpStar
    (Tdag : BoundedArithCommTranslation dagResCommSystem)
    (Ttree : BoundedArithCommTranslation treeResCommSystem)
    (Tcp : BoundedArithCommTranslation cpStarCommSystem) :
    ¬ Tdag.ProvesCC ∧ ¬ Ttree.ProvesCC ∧ ¬ Tcp.ProvesCC :=
  ⟨krajicek_s22_clique_coloring_independence _ Tdag,
    krajicek_s22_clique_coloring_independence _ Ttree,
    krajicek_s22_clique_coloring_independence _ Tcp⟩

/-! ## Section 5: Boolean Communication for `CP*` versus Real Communication for `CP` -/

/-- **`CP*` versus `CP`.** For `t ≥ 2` and `n ≥ 2048 * t ^ 8`, every bounded-coefficient
refutation of `cliqueColoringSplitCNF n (t ^ 2 + 1)` obeys the Boolean communication bound,
whose cost factor grows with the coefficient bound `M`, while every unrestricted Cutting Planes
refutation obeys Pudlák's monotone real circuit bound `2 ^ t ≤ S + 1`. -/
theorem cpStar_boolean_vs_cp_real_contrast {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n) :
    (∀ (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (M : Nat), CPStarBound π M →
      2 ^ t ≤ π.size * blockSize (n * n) (ccTotalVars n (t ^ 2 + 1) * M) *
        (4 * (2 * (ccTotalVars n (t ^ 2 + 1) * M) + 1))) ∧
    (∀ π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ π.size + 1) :=
  ⟨fun π M hM => krajicek_cpStar_cliqueColoring_exp_lb ht (by omega) π M hM,
    fun π => (PNP.PudlakCuttingPlanesLowerBound.cutting_planes_clique_coloring_exp_lower_bound
      ht hn π).1⟩

/-- **Super-polynomial lower bounds for all three communication-interpolation systems.** -/
theorem krajicek_comm_interp_superpoly_lbs (A d : Nat) :
    (∃ N, ∀ n, N ≤ n → ∃ k, k ≤ n ∧
      ∀ π : DAGResProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size) ∧
    (∃ N, ∀ n, N ≤ n → ∃ k, k ≤ n ∧
      ∀ τ : TreeResProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < τ.tree.size) ∧
    (∃ N, ∀ n, N ≤ n → ∃ k, k ≤ n ∧ ∀ π : CPStarRef n k, A * n ^ d < π.size) :=
  ⟨commSystem_superpoly_lb dagResCommSystem A d, commSystem_superpoly_lb treeResCommSystem A d,
    commSystem_superpoly_lb cpStarCommSystem A d⟩

end PNP.KrajicekS22IndependenceBridge
