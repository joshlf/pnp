/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekS22IndependenceBridge
import PNP.CuttingPlanesRealInterpolationAtlas
import PNP.MonotoneDepthConnectivityAtlas

/-!
# Atlas: Krajíček's Communication-Protocol Interpolation

This capstone module collects, in one `Prop`-valued package, the results formalized in
`PNP.KrajicekCommInterpolationCore`, `PNP.KrajicekResAndCPCommInterp`, and
`PNP.KrajicekS22IndependenceBridge` around J. Krajíček, *Interpolation Theorems, Lower Bounds
for Proof Systems, and Independence Results for Bounded Arithmetic*, J. Symbolic Logic
62(2):457–486, 1997, and relates them to neighbouring developments:
- `PNP.BoundedDepthFregeAndInterpolation`: direct (non-communication) monotone interpolation for
  DAG resolution, which the communication route reproduces up to an additive constant;
- `PNP.CuttingPlanesRealInterpolationAtlas`: Pudlák's monotone *real* circuit interpolation for
  unrestricted Cutting Planes, the successor of the Boolean `CP*` protocol;
- `PNP.MonotoneDepthConnectivityAtlas`: the tight `Θ(log² N)` monotone depth of `s`-`t`
  connectivity, which drives the tree-like resolution bound for `stConnSplitCNF`.

The package `KrajicekCommAtlasPackage` has five groups of fields:
1. the protocol framework (Theorem 3.1 in its monotone, size, and operational forms),
2. communication interpolation for DAG resolution, tree-like resolution, and `CP*`,
3. lower bounds for split clique–coloring and split `s`-`t` connectivity,
4. the independence principle for theories with (quasi-)polynomial translations, stated relative
   to the explicit translation interfaces of `PNP.KrajicekS22IndependenceBridge`,
5. the neighbouring packages listed above.
`krajicek_comm_interpolation_atlas` proves every field.
-/

namespace PNP.KrajicekCommInterpolationAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.KrajicekCommInterpolationCore
open PNP.KrajicekResAndCPCommInterp
open PNP.KrajicekS22IndependenceBridge
open PNP.STConnMonotoneKWGameCore (stConnFn)

/-- **Krajíček communication-interpolation atlas.** -/
structure KrajicekCommAtlasPackage : Prop where
  -- Theorem 3.1 (monotone): certified DAG protocols compile into separating monotone circuits
  -- with exactly `totalCost` gates.
  thm31_monotone : ∀ {α β : Type} {n : Nat} (P : DAGCommInterpProto α β n)
    (pa : α → Assignment n) (pb : β → Assignment n) (U : α → Prop) (V : β → Prop),
    P.SolvesMonoKW pa pb U V →
      P.toMonotoneCircuit.WellFormed ∧ P.toMonotoneCircuit.size = P.totalCost ∧
      (∀ a, U a → P.toMonotoneCircuit.eval (pa a) = true) ∧
      (∀ b, V b → P.toMonotoneCircuit.eval (pb b) = false)
  -- Theorem 3.1 (size form): `S` nodes with `c` bits each give at most `S * 2 ^ c` gates.
  thm31_size : ∀ {α β : Type} {n : Nat} (P : DAGCommInterpProto α β n)
    (pa : α → Assignment n) (pb : β → Assignment n) (U : α → Prop) (V : β → Prop) (c : Nat),
    P.SolvesMonoKW pa pb U V → P.MaxBits c → P.toMonotoneCircuit.size ≤ P.size * 2 ^ c
  -- Certified protocols really solve the monotone Karchmer–Wigderson game when executed.
  exec_correct : ∀ {α β : Type} {n : Nat} (P : DAGCommInterpProto α β n)
    (pa : α → Assignment n) (pb : β → Assignment n) (U : α → Prop) (V : β → Prop),
    P.SolvesMonoKW pa pb U V → ∀ a b, U a → V b →
      ∃ i, P.exec a b (P.root + 1) P.root = some i ∧ pa a i = true ∧ pb b i = false
  -- DAG resolution: `2`-bit protocols and monotone interpolants with `≤ 2 * S` gates.
  dagRes_monotone : ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
    ∀ π : DAGResProof S.toCNF, ∃ I : MonotoneCircuit nZ, I.WellFormed ∧ I.size ≤ 2 * π.size ∧
      (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
      (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false)
  -- DAG resolution, general split CNFs: De Morgan interpolants with `≤ 3 * S` gates.
  dagRes_general : ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (π : DAGResProof S.toCNF),
    ∃ I : InterpCircuit nZ, I.WellFormed ∧ I.size ≤ 3 * π.size ∧
      (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
      (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false)
  -- Tree-like resolution: monotone interpolating formulas of depth `≤ 2 * height`.
  treeRes_formula : ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
    ∀ τ : TreeResProof S.toCNF, ∃ φ : MonoFormula nZ, φ.depth ≤ 2 * treeHeight τ.tree ∧
      (∀ z, (∃ x, S.evalA x z = true) → φ.eval z = true) ∧
      (∀ z, (∃ y, S.evalB y z = true) → φ.eval z = false)
  -- `CP*`: monotone interpolants of size polynomial in length, variables, and coefficients.
  cpStar : ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
    ∀ (π : CPProof S.toCNF) (M : Nat), CPStarBound π M →
      ∃ I : MonotoneCircuit nZ, I.WellFormed ∧
        I.size ≤ π.size * (nZ * ((nA + nB + nZ) * M) + (2 * ((nA + nB + nZ) * M) + 1)) *
          (4 * (2 * ((nA + nB + nZ) * M) + 1)) ∧
        (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
        (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false)
  -- Clique–coloring lower bound for DAG resolution.
  cc_dagRes : ∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
    ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ 2 * π.size
  -- Clique–coloring lower bound for tree-like resolution.
  cc_treeRes : ∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
    ∀ τ : TreeResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF, 2 ^ t ≤ τ.tree.size
  -- Clique–coloring lower bound for `CP*`.
  cc_cpStar : ∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
    ∀ (π : CPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) (M : Nat), CPStarBound π M →
      2 ^ t ≤ π.size * blockSize (n * n) (ccTotalVars n (t ^ 2 + 1) * M) *
        (4 * (2 * (ccTotalVars n (t ^ 2 + 1) * M) + 1))
  -- Quasi-polynomial tree-like resolution lower bound for split `s`-`t` connectivity.
  stConn_treeRes : ∀ (N : Nat) (hN : 2 ^ 52 ≤ N)
    (τ : TreeResProof (stConnSplitCNF N (two_le_of_pow52 hN)).toCNF),
    N ^ (Nat.log 2 N / 67626) ≤ τ.tree.size ∧ (Nat.log 2 N) ^ 2 ≤ 5202 * (2 * treeHeight τ.tree)
  -- Tree-like refutations of `stConnSplitCNF` yield formulas computing `s`-`t` connectivity.
  stConn_formula : ∀ (N : Nat) (hN : 2 ≤ N) (τ : TreeResProof (stConnSplitCNF N hN).toCNF),
    ∃ φ : MonoFormula (N * N), (∀ z, φ.eval z = stConnFn N hN z) ∧
      φ.depth ≤ 2 * treeHeight τ.tree
  -- Independence relative to polynomial translations.
  independence_poly : ∀ (Sys : CliqueColoringCommSystem) (T : BoundedArithCommTranslation Sys),
    ¬ T.ProvesCC
  -- Independence relative to quasi-polynomial translations.
  independence_quasipoly : ∀ (Sys : CliqueColoringCommSystem) (T : QuasiPolyCommTranslation Sys),
    ¬ T.ProvesCC
  -- Direct monotone interpolation for DAG resolution (`≤ 2 * S + 1` gates).
  direct_dagRes : ∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ), S.zPosOnlyInA →
    ∀ π : DAGResProof S.toCNF, (extractMonotoneDAGResInterpolant S π).size ≤ 2 * π.size + 1
  -- Pudlák's monotone real circuit interpolation for unrestricted Cutting Planes.
  cp_real : PNP.CuttingPlanesRealInterpolationAtlas.CPRealInterpolationPackage
  -- Tight `Θ(log² N)` monotone depth of `s`-`t` connectivity.
  stConn_depth : PNP.MonotoneDepthConnectivityAtlas.STConnTightDepthPackage

/-- **Every field of the Krajíček communication-interpolation atlas holds.** -/
theorem krajicek_comm_interpolation_atlas : KrajicekCommAtlasPackage where
  thm31_monotone _ _ _ _ _ h := dagCommProto_to_monotoneCircuit h
  thm31_size _ _ _ _ _ _ h hc := dagCommProto_monotoneCircuit_size_le h hc
  exec_correct _ _ _ _ _ h a b ha hb := exec_solves_monoKW h a b ha hb
  dagRes_monotone S hpos π := (krajicek_dagRes_comm_interp S hpos π).2.2.2.2
  dagRes_general S π := (krajicek_dagRes_comm_interp_general S π).2.2.2
  treeRes_formula S hpos τ := by
    obtain ⟨_, _, hd, hA, hB⟩ := krajicek_treeRes_comm_interp S hpos τ
    exact ⟨_, by rw [LocalTree.toMonoFormula_depth]; exact hd, hA, hB⟩
  cpStar S hpos π M hM := (krajicek_cpStar_comm_interp S hpos π M hM).2.2.2.2
  cc_dagRes ht hn π := krajicek_dagRes_cliqueColoring_exp_lb ht hn π
  cc_treeRes ht hn τ := krajicek_treeRes_cliqueColoring_exp_lb ht hn τ
  cc_cpStar ht hn π M hM := krajicek_cpStar_cliqueColoring_exp_lb ht hn π M hM
  stConn_treeRes N hN τ := krajicek_treeRes_stConn_lb N hN τ
  stConn_formula N hN τ := by
    obtain ⟨hcomp, _, hd⟩ := treeRes_stConn_formula N hN τ
    exact ⟨_, hcomp, hd⟩
  independence_poly Sys T := krajicek_s22_clique_coloring_independence Sys T
  independence_quasipoly Sys T := krajicek_quasipoly_clique_coloring_independence Sys T
  direct_dagRes S hpos π := (dagRes_monotone_feasible_interpolation S hpos π).2.1
  cp_real := PNP.CuttingPlanesRealInterpolationAtlas.cp_real_interpolation_package
  stConn_depth := PNP.MonotoneDepthConnectivityAtlas.stConn_tight_depth_package

/-- The communication route for DAG resolution matches the direct extraction up to one gate:
both give monotone interpolants with at most `2 * S + 1` gates. -/
theorem comm_route_matches_direct_dagRes {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (π : DAGResProof S.toCNF) :
    (resProto monoGadget S π).toMonotoneCircuit.size ≤ 2 * π.size + 1 ∧
    (extractMonotoneDAGResInterpolant S π).size ≤ 2 * π.size + 1 := by
  obtain ⟨hsolve, _, _, hcost, _⟩ := krajicek_dagRes_comm_interp S hpos π
  refine ⟨?_, (dagRes_monotone_feasible_interpolation S hpos π).2.1⟩
  rw [(krajicek_monotone_interpolation S _ hsolve).2.1]
  omega

end PNP.KrajicekCommInterpolationAtlas
