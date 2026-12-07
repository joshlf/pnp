/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPAndProofDualityCore
import PNP.GPWQueryToCommLiftingTheorem
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.PudlakRealMonotoneCore
import PNP.CuttingPlanesRealInterpolationCore
import PNP.MonotoneKWAndRazborovBarrier
import PNP.RectangleDAGCore
import PNP.SemiMonotoneKRWComposition
import PNP.MonotoneCircuitFromResolutionLB

/-!
# GKRS Canonical Transformation from Query-`TFNP` to Monotone Circuits and Lifting Transfer

This module formalizes the Göös–Kamath–Robere–Sokolov (*ITCS* 2019) canonical bridge from
total query search problems `Search(F) ∈ TFNP^{dt}` to monotone Boolean functions `Gen(F, m)`
(whose monotone Karchmer–Wigderson relation `KW(Gen(F, m))` embeds `Search(F) ∘ Ind_m`),
proving both the **Upper-Bound Proof-to-Monotone-Model Compilers** and the **Lower-Bound
Query-to-Communication Lifting Transfers**:

1. **Canonical Monotone Generator `Gen(F, m)` and Lifted `KW` Game:**
   - Exposes `gkrsGenFn F m := liftedMonotoneFn F m` on `liftedInputLen F m` inputs, the
     canonical upward-closed YES-set `gkrsYesSet F m`, the downward-closed NO-set
     `gkrsNoSet F m`, and separation predicates `SeparatesGKRS` and `SeparatesGKRSReal`.
   - Proves exact monotone separation equivalence and bidirectional protocol embeddings
     (`kwProtocol_to_liftedSearch_detComm` and `detComm_to_gkrs_kwProtocol`) linking
     `KW_m(Gen(F, m))` to `Search(F) ∘ Ind_m`.

2. **Upper-Bound Compiler 1 — `TreeRes` Depth `d` ⇒ Monotone Formula of Depth `O(d · log m)`:**
   - Compiles any `p : TreeResProof F` (`1 ≤ m`) into a deterministic communication protocol
     `treeRes_to_liftedDetComm` of cost `≤ treeResDepth p.tree * (Nat.log 2 m + 2)`, and hence
     via Karchmer–Wigderson synthesis into a `MonoFormula (liftedInputLen F m)` of depth
     `≤ treeResDepth p.tree * (Nat.log 2 m + 2)` and leaf size
     `≤ 2 ^ (treeResDepth p.tree * (Nat.log 2 m + 2))` separating `gkrsYesSet F m` from
     `gkrsNoSet F m` (`treeRes_to_lifted_monoFormula`).

3. **Upper-Bound Compiler 2 — `DAGRes` Width `w` / `PLS^{dt}` ⇒ Monotone Boolean Circuit (`mP`):**
   - Introduces a bottom-up `RevRectDAG` accumulator with lossless index-reversing conversion
     `RevRectDAG.toRectDAG`.
   - Compiles any `π : DAGResProof F` of size `S` and width `w` (`1 ≤ m`) into a `RectDAG`
     solving `liftedSearch` of size `≤ 2 * m * S * m ^ w`, and via `rectDAG_to_monotoneCircuit_sep`
     into a well-formed `MonotoneCircuit (liftedInputLen F m)` of size `≤ 2 * m * S * m ^ w`
     separating `gkrsYesSet F m` from `gkrsNoSet F m` (`dagRes_to_lifted_monotoneCircuit`).
   - Combines with Module 1 (`pls_dt_iff_dagRes`) to compile `PLS^{dt}` (`Iter`) reductions into
     monotone circuits (`pls_to_lifted_monotoneCircuit`).

4. **Upper-Bound Compiler 3 — `CP` (Cutting Planes) ⇒ Monotone Real Circuit (`mRealP`):**
   - Defines the lifted split CNF `liftedSplitCNF F m : SplitCNF (N * m) (N * m) (liftedInputLen F m)`
     satisfying `zPosOnlyInA` and `maxZLiterals ≤ 1`.
   - Compiles any `π : CPProof (liftedSplitCNF F m).toCNF` via Pudlák's real interpolation
     (`cp_extracts_monotone_real_interpolant`) into a well-formed
     `MonotoneRealCircuit (liftedInputLen F m)` of size `≤ π.size + 1` separating
     `gkrsYesSet F m` from `gkrsNoSet F m` (`cp_to_lifted_monotoneRealCircuit`), and packages
     all three upper-bound compilers in `gkrs_proof_to_monotone_model`.

5. **Lower-Bound Transfer via Query-to-Communication Lifting (`gkrs_lifting_to_monotone_lb`):**
   - Lifts decision-tree / `TreeRes` depth lower bounds for `Search(F)` through
     `gpw_deterministic_query_to_comm_lifting` and monotone Spira balancing (`mono_spira_balance`)
     into monotone formula depth (`(d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * φ.depth`) and leaf-size
     lower bounds for every `MonoFormula` separating `gkrsYesSet F (M ^ 5)` from
     `gkrsNoSet F (M ^ 5)` (in particular every formula computing `gkrsGenFn F (M ^ 5)`).
   - Combines with GGKS DAG-like lifting for monotone circuits (`monotoneCircuit_exp_lb_from_res_width`)
     and `NS_{𝔽_p}`-to-`TreeRes` lower-bound transfer (`gkrs_lifting_to_monotone_lb`).

## References

- Mika Göös, Pritish Kamath, Robert Robere, and Dmitry Sokolov (2019), *Adventures in
  Monotone Complexity and TFNP*, ITCS 2019, LIPIcs vol. 124, Article 38, pp. 38:1–38:19.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic Communication vs.
  Partition Number*, SIAM J. Comput. 47(6):2435–2450.
- Pavel Pudlák (1997), *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone
  Computations*, J. Symbolic Logic 62(3):981–998.
-/

set_option maxHeartbeats 1600000

namespace PNP.GKRSMonotoneCircuitFromTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.GKRSQueryTFNPDuality
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.BoundedDepthFregeAndInterpolation
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RectangleDAGCore
open PNP.SemiMonotoneKRWComposition
open PNP.TreeCPDensityCore
open PNP.GGKSResolutionLifting
open PNP.MonotoneCircuitFromResolutionLB
open PNP.DeterministicQueryLiftingCore
open PNP.GPWQueryToCommLiftingTheorem

/-! ## Section 1: Canonical Monotone Generator `Gen(F, m)` and Lifted `KW` Game -/

/-- Canonical GKRS monotone Boolean function `Gen(F, m)` associated with an unsatisfiable
CNF `F : CNF N` and gadget size `m`, accepting `u` iff `aliceEnc F m x ≤ u` for some `x`. -/
abbrev gkrsGenFn {N : Nat} (F : CNF N) (m : Nat) :
    Assignment (liftedInputLen F m) → Bool :=
  liftedMonotoneFn F m

/-- Upward-closed YES-promise set `gkrsYesSet F m`: inputs dominating some `aliceEnc F m x`. -/
def gkrsYesSet {N : Nat} (F : CNF N) (m : Nat) (u : Assignment (liftedInputLen F m)) : Prop :=
  ∃ x : XDom N m, ∀ q, aliceEnc F m x q = true → u q = true

/-- Downward-closed NO-promise set `gkrsNoSet F m`: inputs dominated by some `bobEnc F m y`. -/
def gkrsNoSet {N : Nat} (F : CNF N) (m : Nat) (v : Assignment (liftedInputLen F m)) : Prop :=
  ∃ y : YDom N m, ∀ q, v q = true → bobEnc F m y q = true

/-- Exact characterization: `gkrsGenFn F m u = true` iff `gkrsYesSet F m u`. -/
theorem gkrsGenFn_eq_true_iff {N m : Nat} (F : CNF N) (u : Assignment (liftedInputLen F m)) :
    gkrsGenFn F m u = true ↔ gkrsYesSet F m u := by
  unfold gkrsGenFn liftedMonotoneFn gkrsYesSet
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hall⟩
    refine ⟨x, fun q hA => ?_⟩
    have hq := List.all_eq_true.mp hall q (List.mem_finRange q)
    simpa [hA] using hq
  · rintro ⟨x, hle⟩
    refine ⟨x, mem_allXDom x, List.all_eq_true.mpr fun q _ => ?_⟩
    cases hA : aliceEnc F m x q with
    | false => simp
    | true => simp [hle q hA]

/-- Separation predicate for a Boolean function `g` on the GKRS generator `(aliceEnc, bobEnc)`:
`g (aliceEnc F m x) = true` for all `x` and `g (bobEnc F m y) = false` for all `y`. -/
def SeparatesGKRS {N : Nat} (F : CNF N) (m : Nat)
    (g : Assignment (liftedInputLen F m) → Bool) : Prop :=
  (∀ x : XDom N m, g (aliceEnc F m x) = true) ∧
  (∀ y : YDom N m, g (bobEnc F m y) = false)

/-- Separation predicate for a `MonotoneRealCircuit` on the GKRS generator `(aliceEnc, bobEnc)`:
`1 ≤ C.eval (aliceEnc F m x)` for all `x` and `C.eval (bobEnc F m y) ≤ 0` for all `y`. -/
def SeparatesGKRSReal {N : Nat} (F : CNF N) (m : Nat)
    (C : MonotoneRealCircuit (liftedInputLen F m)) : Prop :=
  SeparatesMRC C (gkrsYesSet F m) (gkrsNoSet F m)

/-- `gkrsGenFn F m` is monotone and satisfies `SeparatesGKRS F m` whenever `F` is unsatisfiable. -/
theorem gkrsGenFn_monotone_and_separates {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable) :
    (∀ u v, (∀ q, u q = true → v q = true) → gkrsGenFn F m u = true → gkrsGenFn F m v = true) ∧
    SeparatesGKRS F m (gkrsGenFn F m) :=
  ⟨fun _ _ hle hu => liftedMonotoneFn_monotone F hle hu,
   ⟨liftedMonotoneFn_aliceEnc F, liftedMonotoneFn_bobEnc_false hU⟩⟩

/-- Any monotone Boolean function `g` satisfying `SeparatesGKRS F m g` separates the full
upward/downward promise pair `(gkrsYesSet F m, gkrsNoSet F m)`. -/
theorem separatesGKRS_lifts_to_promise {N m : Nat} {F : CNF N}
    {g : Assignment (liftedInputLen F m) → Bool}
    (hmono : ∀ u v, (∀ q, u q = true → v q = true) → g u = true → g v = true)
    (hsep : SeparatesGKRS F m g) :
    (∀ u, gkrsYesSet F m u → g u = true) ∧ (∀ v, gkrsNoSet F m v → g v = false) := by
  refine ⟨?_, ?_⟩
  · rintro u ⟨x, hle⟩
    exact hmono (aliceEnc F m x) u hle (hsep.1 x)
  · rintro v ⟨y, hle⟩
    cases hgv : g v with
    | false => rfl
    | true =>
        have hby := hmono v (bobEnc F m y) hle hgv
        rw [hsep.2 y] at hby; cases hby

/-- Disjointness of `gkrsYesSet F m` and `gkrsNoSet F m` whenever `F` is unsatisfiable. -/
theorem gkrsYesSet_disjoint_noSet {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    {u : Assignment (liftedInputLen F m)} (hY : gkrsYesSet F m u) (hN : gkrsNoSet F m u) :
    False := by
  have hgen := gkrsGenFn_monotone_and_separates (m := m) hU
  have hsep := separatesGKRS_lifts_to_promise hgen.1 hgen.2
  have h1 := hsep.1 u hY
  have h2 := hsep.2 u hN
  rw [h1] at h2; cases h2

/-- Indicator of the Alice image `{ aliceEnc F m x | x ∈ XDom N m }` as a Boolean predicate. -/
def aliceImg {N : Nat} (F : CNF N) (m : Nat) : Assignment (liftedInputLen F m) → Bool :=
  fun u => (allXDom N m).any fun x => decide (aliceEnc F m x = u)

/-- Indicator of the Bob image `{ bobEnc F m y | y ∈ YDom N m }` as a Boolean predicate. -/
def bobImg {N : Nat} (F : CNF N) (m : Nat) : Assignment (liftedInputLen F m) → Bool :=
  fun v => (allYDom N m).any fun y => decide (bobEnc F m y = v)

/-- Every `aliceEnc F m x` belongs to `aliceImg F m`. -/
theorem aliceImg_aliceEnc {N m : Nat} (F : CNF N) (x : XDom N m) :
    aliceImg F m (aliceEnc F m x) = true := by
  unfold aliceImg
  exact List.any_eq_true.mpr ⟨x, mem_allXDom x, decide_eq_true_eq.mpr rfl⟩

/-- Every `bobEnc F m y` belongs to `bobImg F m`. -/
theorem bobImg_bobEnc {N m : Nat} (F : CNF N) (y : YDom N m) :
    bobImg F m (bobEnc F m y) = true := by
  unfold bobImg
  exact List.any_eq_true.mpr ⟨y, mem_allYDom y, decide_eq_true_eq.mpr rfl⟩

/-- Canonical Alice preimage decoder on `aliceImg F m` (using `allXDom.find?`). -/
def decodeAliceImg {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    (u : Assignment (liftedInputLen F m)) : XDom N m :=
  match (allXDom N m).find? (fun x => decide (aliceEnc F m x = u)) with
  | some x => x
  | none => fun _ => ⟨0, hm⟩

/-- Canonical Bob preimage decoder on `bobImg F m` (using `allYDom.find?`). -/
def decodeBobImg {N m : Nat} (F : CNF N)
    (v : Assignment (liftedInputLen F m)) : YDom N m :=
  match (allYDom N m).find? (fun y => decide (bobEnc F m y = v)) with
  | some y => y
  | none => fun _ _ => false

/-- Specification of `decodeAliceImg`: on any `u` with `aliceImg F m u = true`,
`aliceEnc F m (decodeAliceImg F hm u) = u`. -/
theorem aliceEnc_decodeAliceImg {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    {u : Assignment (liftedInputLen F m)} (hu : aliceImg F m u = true) :
    aliceEnc F m (decodeAliceImg F hm u) = u := by
  unfold decodeAliceImg
  cases hf : (allXDom N m).find? (fun x => decide (aliceEnc F m x = u)) with
  | some x =>
      dsimp only
      have h := List.find?_some hf
      exact of_decide_eq_true h
  | none =>
      exfalso
      obtain ⟨x, hx, hdec⟩ := List.any_eq_true.mp hu
      have hnot := List.find?_eq_none.mp hf x hx
      rw [hdec] at hnot; exact hnot rfl

/-- Specification of `decodeBobImg`: on any `v` with `bobImg F m v = true`,
`bobEnc F m (decodeBobImg F v) = v`. -/
theorem bobEnc_decodeBobImg {N m : Nat} (F : CNF N)
    {v : Assignment (liftedInputLen F m)} (hv : bobImg F m v = true) :
    bobEnc F m (decodeBobImg F v) = v := by
  unfold decodeBobImg
  cases hf : (allYDom N m).find? (fun y => decide (bobEnc F m y = v)) with
  | some y =>
      dsimp only
      have h := List.find?_some hf
      exact of_decide_eq_true h
  | none =>
      exfalso
      obtain ⟨y, hy, hdec⟩ := List.any_eq_true.mp hv
      have hnot := List.find?_eq_none.mp hf y hy
      rw [hdec] at hnot; exact hnot rfl

/-- Exact lifted coordinate relation `gkrsCoordRel F m x y q`: `aliceEnc x q = true` and
`bobEnc y q = false`. -/
def gkrsCoordRel {N : Nat} (F : CNF N) (m : Nat) :
    XDom N m → YDom N m → Fin (liftedInputLen F m) → Prop :=
  fun x y q => aliceEnc F m x q = true ∧ bobEnc F m y q = false

/-- Canonical lifted CNF clause-index search relation `Search(F) ∘ Ind_m` matching
`DeterministicQueryLiftingCore.liftedRel`. -/
def liftedClauseIdxRel {N : Nat} (F : CNF N) (m : Nat) :
    XDom N m → YDom N m → Fin F.length → Prop :=
  liftedRel (fun (α : Assignment N) (ci : Fin F.length) => (F[ci.val]'ci.isLt).eval α = false) m

/-- Translate any `KWProtocol (liftedInputLen F m)` into a `DetCommProtocol` for
`liftedClauseIdxRel F m` preserving communication cost identically. -/
def kwProtocol_to_liftedSearch_detComm {N m : Nat} (F : CNF N) :
    KWProtocol (liftedInputLen F m) →
      DetCommProtocol (XDom N m) (YDom N m) (Fin F.length)
  | .leaf q => .leaf (getLiftedCoord F m q).1
  | .alice bit onF onT =>
      .alice (fun x => bit (aliceEnc F m x))
        (kwProtocol_to_liftedSearch_detComm F onF)
        (kwProtocol_to_liftedSearch_detComm F onT)
  | .bob bit onF onT =>
      .bob (fun y => bit (bobEnc F m y))
        (kwProtocol_to_liftedSearch_detComm F onF)
        (kwProtocol_to_liftedSearch_detComm F onT)

/-- Exact cost preservation for `kwProtocol_to_liftedSearch_detComm`. -/
theorem kwProtocol_to_liftedSearch_detComm_cost {N m : Nat} (F : CNF N)
    (π : KWProtocol (liftedInputLen F m)) :
    (kwProtocol_to_liftedSearch_detComm F π).ccCost = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [kwProtocol_to_liftedSearch_detComm, DetCommProtocol.ccCost,
      KWProtocol.depth, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [kwProtocol_to_liftedSearch_detComm, DetCommProtocol.ccCost,
      KWProtocol.depth, ihF, ihT]

/-- Exact run correspondence for `kwProtocol_to_liftedSearch_detComm`. -/
theorem kwProtocol_to_liftedSearch_detComm_eval {N m : Nat} (F : CNF N)
    (π : KWProtocol (liftedInputLen F m)) (x : XDom N m) (y : YDom N m) :
    (kwProtocol_to_liftedSearch_detComm F π).eval x y =
      (getLiftedCoord F m (π.run (aliceEnc F m x) (bobEnc F m y))).1 := by
  induction π with
  | leaf _ => rfl
  | alice bit onF onT ihF ihT =>
      dsimp only [kwProtocol_to_liftedSearch_detComm, DetCommProtocol.eval, KWProtocol.run]
      by_cases hb : bit (aliceEnc F m x) = true <;> simp [hb, ihF, ihT]
  | bob bit onF onT ihF ihT =>
      dsimp only [kwProtocol_to_liftedSearch_detComm, DetCommProtocol.eval, KWProtocol.run]
      by_cases hb : bit (bobEnc F m y) = true <;> simp [hb, ihF, ihT]

/-- Soundness of `kwProtocol_to_liftedSearch_detComm`: if `π` solves `KW_m(g)` for any `g`
satisfying `SeparatesGKRS F m g`, then `kwProtocol_to_liftedSearch_detComm F π` solves
`liftedClauseIdxRel F m`. -/
theorem kwProtocol_to_liftedSearch_detComm_solves {N m : Nat} {F : CNF N}
    {g : Assignment (liftedInputLen F m) → Bool} (hsep : SeparatesGKRS F m g)
    {π : KWProtocol (liftedInputLen F m)} (hsol : π.SolvesMonoKW g) :
    (kwProtocol_to_liftedSearch_detComm F π).SolvesRel (liftedClauseIdxRel F m) := by
  intro x y
  rw [kwProtocol_to_liftedSearch_detComm_eval]
  have hkw := hsol (aliceEnc F m x) (bobEnc F m y) (hsep.1 x) (by simp [hsep.2 y])
  have hB := bobEnc_eq_eval_of_aliceEnc F x y _ hkw.1
  dsimp only [liftedClauseIdxRel, liftedRel]
  dsimp only at hB
  rw [← hB]
  exact hkw.2

/-- Translate any `DetCommProtocol (XDom N m) (YDom N m) (Fin (liftedInputLen F m))` solving
`gkrsCoordRel F m` into a `KWProtocol (liftedInputLen F m)` solving `SolvesRect aliceImg bobImg`
at the exact same communication depth. -/
def detComm_to_gkrs_kwProtocol {N m : Nat} (F : CNF N) (hm : 1 ≤ m) :
    DetCommProtocol (XDom N m) (YDom N m) (Fin (liftedInputLen F m)) →
      KWProtocol (liftedInputLen F m)
  | .leaf q => .leaf q
  | .alice bit onF onT =>
      .alice (fun u => bit (decodeAliceImg F hm u))
        (detComm_to_gkrs_kwProtocol F hm onF)
        (detComm_to_gkrs_kwProtocol F hm onT)
  | .bob bit onF onT =>
      .bob (fun v => bit (decodeBobImg F v))
        (detComm_to_gkrs_kwProtocol F hm onF)
        (detComm_to_gkrs_kwProtocol F hm onT)

/-- Exact depth preservation for `detComm_to_gkrs_kwProtocol`. -/
theorem detComm_to_gkrs_kwProtocol_depth {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    (π : DetCommProtocol (XDom N m) (YDom N m) (Fin (liftedInputLen F m))) :
    (detComm_to_gkrs_kwProtocol F hm π).depth = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihF ihT => simp [detComm_to_gkrs_kwProtocol, KWProtocol.depth,
      DetCommProtocol.ccCost, ihF, ihT]
  | bob _ _ _ ihF ihT => simp [detComm_to_gkrs_kwProtocol, KWProtocol.depth,
      DetCommProtocol.ccCost, ihF, ihT]

/-- Exact run correspondence for `detComm_to_gkrs_kwProtocol`. -/
theorem detComm_to_gkrs_kwProtocol_run {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    (π : DetCommProtocol (XDom N m) (YDom N m) (Fin (liftedInputLen F m)))
    (u v : Assignment (liftedInputLen F m)) :
    (detComm_to_gkrs_kwProtocol F hm π).run u v =
      π.eval (decodeAliceImg F hm u) (decodeBobImg F v) := by
  induction π with
  | leaf _ => rfl
  | alice bit onF onT ihF ihT =>
      dsimp only [detComm_to_gkrs_kwProtocol, KWProtocol.run, DetCommProtocol.eval]
      by_cases hb : bit (decodeAliceImg F hm u) = true <;> simp [hb, ihF, ihT]
  | bob bit onF onT ihF ihT =>
      dsimp only [detComm_to_gkrs_kwProtocol, KWProtocol.run, DetCommProtocol.eval]
      by_cases hb : bit (decodeBobImg F v) = true <;> simp [hb, ihF, ihT]

/-- Soundness of `detComm_to_gkrs_kwProtocol`: if `π` solves `gkrsCoordRel F m`, then
`detComm_to_gkrs_kwProtocol F hm π` solves `SolvesRect (aliceImg F m) (bobImg F m)`. -/
theorem detComm_to_gkrs_kwProtocol_solves {N m : Nat} {F : CNF N} (hm : 1 ≤ m)
    {π : DetCommProtocol (XDom N m) (YDom N m) (Fin (liftedInputLen F m))}
    (hsol : π.SolvesRel (gkrsCoordRel F m)) :
    (detComm_to_gkrs_kwProtocol F hm π).SolvesRect (aliceImg F m) (bobImg F m) := by
  intro u v hu hv
  rw [detComm_to_gkrs_kwProtocol_run]
  have hrel := hsol (decodeAliceImg F hm u) (decodeBobImg F v)
  dsimp only [gkrsCoordRel] at hrel
  rw [aliceEnc_decodeAliceImg F hm hu, bobEnc_decodeBobImg F hv] at hrel
  exact hrel

/-! ## Section 2: Upper-Bound Compiler 1 — `TreeRes` Depth `d` ⇒ `MonoFormula` Depth `O(d · log m)` -/

/-- Binary-search Alice transmission protocol transmitting a value `f x : Fin m` known to lie in
`[lo, lo + 2 ^ k)` in exact depth `k` bits. -/
def aliceSendFin {X Y Out : Type} (m : Nat) (hm : 1 ≤ m) (f : X → Fin m) :
    Nat → Nat → (Fin m → DetCommProtocol X Y Out) → DetCommProtocol X Y Out
  | 0, lo, cont =>
      if hlt : lo < m then cont ⟨lo, hlt⟩ else cont ⟨0, hm⟩
  | k + 1, lo, cont =>
      let mid := lo + 2 ^ k
      .alice (fun x => decide (mid ≤ (f x).val))
        (aliceSendFin m hm f k lo cont)
        (aliceSendFin m hm f k mid cont)

/-- Exact cost bound for `aliceSendFin`: transmitting `k` bits adds at most `k` to the
maximum continuation cost. -/
theorem aliceSendFin_cost {X Y Out : Type} (m : Nat) (hm : 1 ≤ m) (f : X → Fin m)
    (B : Nat) (cont : Fin m → DetCommProtocol X Y Out)
    (hB : ∀ j : Fin m, (cont j).ccCost ≤ B) :
    ∀ k lo, (aliceSendFin m hm f k lo cont).ccCost ≤ k + B
  | 0, lo => by
      unfold aliceSendFin
      split_ifs with hlt
      · simpa using hB ⟨lo, hlt⟩
      · simpa using hB ⟨0, hm⟩
  | k + 1, lo => by
      dsimp only [aliceSendFin, DetCommProtocol.ccCost]
      have h1 := aliceSendFin_cost m hm f B cont hB k lo
      have h2 := aliceSendFin_cost m hm f B cont hB k (lo + 2 ^ k)
      have hm_le : max (aliceSendFin m hm f k lo cont).ccCost
          (aliceSendFin m hm f k (lo + 2 ^ k) cont).ccCost ≤ k + B :=
        Nat.max_le.mpr ⟨h1, h2⟩
      omega

/-- Exact evaluation of `aliceSendFin`: if `lo ≤ (f x).val < lo + 2 ^ k`, then
`(aliceSendFin m hm f k lo cont).eval x y = (cont (f x)).eval x y`. -/
theorem aliceSendFin_eval {X Y Out : Type} (m : Nat) (hm : 1 ≤ m) (f : X → Fin m)
    (cont : Fin m → DetCommProtocol X Y Out) (x : X) (y : Y) :
    ∀ k lo, lo ≤ (f x).val → (f x).val < lo + 2 ^ k →
      (aliceSendFin m hm f k lo cont).eval x y = (cont (f x)).eval x y
  | 0, lo, hlo, hhi => by
      unfold aliceSendFin
      have heq : lo = (f x).val := by simp at hhi; omega
      have hlt : lo < m := heq ▸ (f x).isLt
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨lo, hlt⟩ : Fin m) = f x := Fin.ext heq
      rw [hfin]
  | k + 1, lo, hlo, hhi => by
      dsimp only [aliceSendFin, DetCommProtocol.eval]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      by_cases hmid : lo + 2 ^ k ≤ (f x).val
      · simp only [hmid, decide_true, ↓reduceIte]
        exact aliceSendFin_eval m hm f cont x y k (lo + 2 ^ k) hmid (by omega)
      · simp only [hmid, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact aliceSendFin_eval m hm f cont x y k lo hlo (by omega)

/-- Membership in `allFinFuns k dom` for any function taking values in `dom`. -/
theorem mem_allFinFuns_local (k : Nat) {β : Type} (dom : List β)
    (hdom : ∀ b : β, b ∈ dom) (f : Fin k → β) :
    f ∈ allFinFuns k dom := by
  induction k with
  | zero =>
      simp only [allFinFuns, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | succ k ih =>
      dsimp only [allFinFuns]
      refine List.mem_flatMap.mpr ⟨f 0, hdom (f 0),
        List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

/-- Length of `allFinFuns k dom` equals `dom.length ^ k`. -/
theorem allFinFuns_length_local (k : Nat) {β : Type} (dom : List β) :
    (allFinFuns k dom).length = dom.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [allFinFuns]
      rw [List.length_flatMap]
      have hmap : ∀ b ∈ dom,
          ((allFinFuns k dom).map (fun f => (Fin.cases b f : Fin (k + 1) → β))).length =
          dom.length ^ k := fun _ _ => by rw [List.length_map, ih]
      rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul,
        Nat.pow_succ, Nat.mul_comm]

/-- Lookup the lifted coordinate index `Fin (liftedInputLen F m)` for `(ci, β)` (choice-free). -/
def findLiftedCoordIdx {N m : Nat} (F : CNF N) (hpos : 0 < liftedInputLen F m)
    (ci : Fin F.length) (β : Fin (clauseVarList (F[ci.val]'ci.isLt)).length → Fin m) :
    Fin (liftedInputLen F m) :=
  let coord : LiftedCoord F m := ⟨ci, β⟩
  let pos := listPosOf coord (liftedCoordList F m)
  if hlt : pos < liftedInputLen F m then ⟨pos, hlt⟩ else ⟨0, hpos⟩

/-- Specification of `findLiftedCoordIdx`: `getLiftedCoord F m (findLiftedCoordIdx ...) = ⟨ci, β⟩`. -/
theorem getLiftedCoord_findLiftedCoordIdx {N m : Nat} (F : CNF N)
    (hpos : 0 < liftedInputLen F m) (ci : Fin F.length)
    (β : Fin (clauseVarList (F[ci.val]'ci.isLt)).length → Fin m) :
    getLiftedCoord F m (findLiftedCoordIdx F hpos ci β) = ⟨ci, β⟩ := by
  have hmem : (⟨ci, β⟩ : LiftedCoord F m) ∈ liftedCoordList F m := by
    unfold liftedCoordList
    exact List.mem_flatMap.mpr ⟨ci, List.mem_finRange ci,
      List.mem_map.mpr ⟨β, mem_allFinFuns_local _ (List.finRange m) List.mem_finRange β, rfl⟩⟩
  obtain ⟨hlt, heq⟩ := listPosOf_spec hmem
  unfold findLiftedCoordIdx getLiftedCoord
  have hlt' : listPosOf (⟨ci, β⟩ : LiftedCoord F m) (liftedCoordList F m) < liftedInputLen F m :=
    hlt
  simp only [hlt', ↓reduceDIte]
  exact heq

/-- Compile a `TreeResTree N` into a deterministic communication protocol solving `gkrsCoordRel F m`
given a partial map `β : Fin N → Option (Fin m)` of already-transmitted Alice pointers. -/
def treeResTree_to_liftedDetComm {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    (hpos : 0 < liftedInputLen F m) :
    TreeResTree N → (Fin N → Option (Fin m)) →
      DetCommProtocol (XDom N m) (YDom N m) (Fin (liftedInputLen F m))
  | .leaf c, β =>
      if hc : c ∈ F then
        let ci := findClauseFin F c hc
        let vs := clauseVarList (F[ci.val]'ci.isLt)
        let βloc : Fin vs.length → Fin m := fun r => (β (vs[r.val]'r.isLt)).getD ⟨0, hm⟩
        .leaf (findLiftedCoordIdx F hpos ci βloc)
      else .leaf ⟨0, hpos⟩
  | .resolve v _ l r, β =>
      aliceSendFin m hm (fun x => x v) (Nat.log 2 m + 1) 0 fun j =>
        let β' : Fin N → Option (Fin m) := fun u => if u = v then some j else β u
        .bob (fun y => y v j)
          (treeResTree_to_liftedDetComm F hm hpos l β')
          (treeResTree_to_liftedDetComm F hm hpos r β')

/-- Exact communication cost bound for `treeResTree_to_liftedDetComm`:
`ccCost ≤ treeResDepth t * (Nat.log 2 m + 2)`. -/
theorem treeResTree_to_liftedDetComm_cost {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    (hpos : 0 < liftedInputLen F m) :
    ∀ (t : TreeResTree N) (β : Fin N → Option (Fin m)),
      (treeResTree_to_liftedDetComm F hm hpos t β).ccCost ≤
        treeResDepth t * (Nat.log 2 m + 2)
  | .leaf c, β => by
      unfold treeResTree_to_liftedDetComm treeResDepth
      split_ifs <;> simp [DetCommProtocol.ccCost]
  | .resolve v c l r, β => by
      dsimp only [treeResTree_to_liftedDetComm, treeResDepth]
      have hB : ∀ j : Fin m,
          (DetCommProtocol.bob (fun y : YDom N m => y v j)
            (treeResTree_to_liftedDetComm F hm hpos l (fun u => if u = v then some j else β u))
            (treeResTree_to_liftedDetComm F hm hpos r (fun u => if u = v then some j else β u))).ccCost ≤
          max (treeResDepth l) (treeResDepth r) * (Nat.log 2 m + 2) + 1 := by
        intro j
        dsimp only [DetCommProtocol.ccCost]
        have hL := treeResTree_to_liftedDetComm_cost F hm hpos l
          (fun u => if u = v then some j else β u)
        have hR := treeResTree_to_liftedDetComm_cost F hm hpos r
          (fun u => if u = v then some j else β u)
        have hL' : (treeResTree_to_liftedDetComm F hm hpos l _).ccCost ≤
            max (treeResDepth l) (treeResDepth r) * (Nat.log 2 m + 2) :=
          Nat.le_trans hL (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        have hR' : (treeResTree_to_liftedDetComm F hm hpos r _).ccCost ≤
            max (treeResDepth l) (treeResDepth r) * (Nat.log 2 m + 2) :=
          Nat.le_trans hR (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hL', hR'⟩)
      have hsend := aliceSendFin_cost m hm (fun x : XDom N m => x v)
        (max (treeResDepth l) (treeResDepth r) * (Nat.log 2 m + 2) + 1) _ hB
        (Nat.log 2 m + 1) 0
      calc
        (aliceSendFin m hm (fun x : XDom N m => x v) (Nat.log 2 m + 1) 0 _).ccCost
            ≤ (Nat.log 2 m + 1) +
                (max (treeResDepth l) (treeResDepth r) * (Nat.log 2 m + 2) + 1) := hsend
        _ = (max (treeResDepth l) (treeResDepth r) + 1) * (Nat.log 2 m + 2) := by
              rw [Nat.add_mul, Nat.one_mul]; omega

/-- Soundness invariant for `treeResTree_to_liftedDetComm`. -/
theorem treeResTree_to_liftedDetComm_sound {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    (hpos : 0 < liftedInputLen F m) (x : XDom N m) (y : YDom N m) :
    ∀ (t : TreeResTree N) (β : Fin N → Option (Fin m)),
      t.isValid F = true →
      (∀ u j, β u = some j → x u = j) →
      (∀ lt ∈ t.rootClause, β lt.var ≠ none) →
      t.rootClause.eval (indAssign x y) = false →
      gkrsCoordRel F m x y ((treeResTree_to_liftedDetComm F hm hpos t β).eval x y)
  | .leaf c, β, hval, hcons, hknown, hfalse => by
      have hc : c ∈ F := of_decide_eq_true hval
      unfold treeResTree_to_liftedDetComm
      simp only [hc, ↓reduceDIte, DetCommProtocol.eval]
      set ci := findClauseFin F c hc
      have hci_eq : F[ci.val]'ci.isLt = c := findClauseFin_get F c hc
      set vs := clauseVarList (F[ci.val]'ci.isLt)
      set βloc : Fin vs.length → Fin m := fun r => (β (vs[r.val]'r.isLt)).getD ⟨0, hm⟩
      set q := findLiftedCoordIdx F hpos ci βloc
      have hgetq : getLiftedCoord F m q = ⟨ci, βloc⟩ :=
        getLiftedCoord_findLiftedCoordIdx F hpos ci βloc
      have hA : aliceEnc F m x q = true := by
        let check : LiftedCoord F m → Bool := fun p =>
          let vs' := clauseVarList (F[p.1.val]'p.1.isLt)
          (List.finRange vs'.length).all fun j => x (vs'[j.val]'j.isLt) == p.2 j
        change check (getLiftedCoord F m q) = true
        rw [hgetq]
        refine List.all_eq_true.mpr fun r _ => beq_iff_eq.mpr ?_
        have hmem_vs : vs[r.val]'r.isLt ∈ clauseVarList c := by
          rw [← hci_eq]; exact List.getElem_mem r.isLt
        obtain ⟨lt, hlt, hvar⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hmem_vs)
        have hne : β (vs[r.val]'r.isLt) ≠ none := by rw [← hvar]; exact hknown lt hlt
        cases hopt : β (vs[r.val]'r.isLt) with
        | none => exact False.elim (hne hopt)
        | some j =>
            dsimp only [βloc]
            rw [hopt, Option.getD_some]
            exact hcons _ _ hopt
      have hB : bobEnc F m y q = false := by
        have hev := bobEnc_eq_eval_of_aliceEnc F x y q hA
        dsimp only at hev
        have hci1 : (getLiftedCoord F m q).1 = ci := by rw [hgetq]
        rw [hev]
        have hF_eq : F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt = c := by
          rw [hci1]; exact hci_eq
        rw [hF_eq]; exact hfalse
      exact ⟨hA, hB⟩
  | .resolve v c l r, β, hval, hcons, hknown, hfalse => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨⟨⟨hvl, hvr⟩, hmemL⟩, hmemR⟩, hsubL⟩, hsubR⟩ := hval
      dsimp only [treeResTree_to_liftedDetComm]
      have hpow : (x v).val < 0 + 2 ^ (Nat.log 2 m + 1) := by
        rw [Nat.zero_add]
        exact Nat.lt_trans (x v).isLt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
      rw [aliceSendFin_eval m hm (fun x' : XDom N m => x' v) _ x y (Nat.log 2 m + 1) 0
        (Nat.zero_le _) hpow]
      dsimp only [DetCommProtocol.eval]
      set β' : Fin N → Option (Fin m) := fun u => if u = v then some (x v) else β u
      have hcons' : ∀ u j, β' u = some j → x u = j := by
        intro u j hu
        dsimp only [β'] at hu
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, Option.some.injEq] at hu; exact hu
        · simp only [huv, ↓reduceIte] at hu; exact hcons u j hu
      by_cases hyv : y v (x v) = true
      · simp only [hyv, ↓reduceIte]
        apply treeResTree_to_liftedDetComm_sound F hm hpos x y r β' hvr hcons'
        · intro lt hlt
          have hlt' := List.all_eq_true.mp hsubR lt hlt
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt'
          rcases hlt' with rfl | hmemc
          · simp [β']
          · dsimp only [β']
            split_ifs
            · simp
            · exact hknown lt hmemc
        · exact clause_eval_false_of_resolve_side hsubR
            (by simp [Lit.eval, indAssign, indexGadget, hyv]) hfalse
      · have hyvf : y v (x v) = false := Bool.eq_false_iff.mpr hyv
        simp only [hyv]
        apply treeResTree_to_liftedDetComm_sound F hm hpos x y l β' hvl hcons'
        · intro lt hlt
          have hlt' := List.all_eq_true.mp hsubL lt hlt
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt'
          rcases hlt' with rfl | hmemc
          · simp [β']
          · dsimp only [β']
            split_ifs
            · simp
            · exact hknown lt hmemc
        · exact clause_eval_false_of_resolve_side hsubL
            (by simp [Lit.eval, indAssign, indexGadget, hyvf]) hfalse

/-- **GKRS Upper-Bound Compiler 1 (`treeRes_to_lifted_monoFormula`):**
Any `TreeResProof F` of depth `d = treeResDepth p.tree` compiles (`1 ≤ m`) into a
`MonoFormula (liftedInputLen F m)` of depth `≤ d * (Nat.log 2 m + 2)` and leaf size
`≤ 2 ^ (d * (Nat.log 2 m + 2))` separating `gkrsYesSet F m` from `gkrsNoSet F m` (and in
particular satisfying `SeparatesGKRS F m φ.eval`). -/
theorem treeRes_to_lifted_monoFormula {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (hm : 1 ≤ m) (p : TreeResProof F) :
    ∃ φ : MonoFormula (liftedInputLen F m),
      φ.depth ≤ treeResDepth p.tree * (Nat.log 2 m + 2) ∧
      monoLeafSize φ ≤ 2 ^ (treeResDepth p.tree * (Nat.log 2 m + 2)) ∧
      SeparatesGKRS F m φ.eval ∧
      (∀ u, gkrsYesSet F m u → φ.eval u = true) ∧
      (∀ v, gkrsNoSet F m v → φ.eval v = false) := by
  have hpos : 0 < liftedInputLen F m := liftedInputLen_pos hU hm
  let π0 := treeResTree_to_liftedDetComm F hm hpos p.tree (fun _ => none)
  have hcost : π0.ccCost ≤ treeResDepth p.tree * (Nat.log 2 m + 2) :=
    treeResTree_to_liftedDetComm_cost F hm hpos p.tree (fun _ => none)
  have hsol0 : π0.SolvesRel (gkrsCoordRel F m) := fun x y =>
    treeResTree_to_liftedDetComm_sound F hm hpos x y p.tree (fun _ => none) p.valid
      (fun _ _ h => by cases h)
      (fun lt hlt => by rw [p.root_nil] at hlt; cases hlt)
      (by rw [p.root_nil]; rfl)
  let πKW := detComm_to_gkrs_kwProtocol F hm π0
  have hdepKW : πKW.depth ≤ treeResDepth p.tree * (Nat.log 2 m + 2) := by
    rw [detComm_to_gkrs_kwProtocol_depth]; exact hcost
  have hsolKW : πKW.SolvesRect (aliceImg F m) (bobImg F m) :=
    detComm_to_gkrs_kwProtocol_solves hm hsol0
  let φ := kwToMonoFormula (aliceImg F m) (bobImg F m) πKW
  have hdep : φ.depth ≤ treeResDepth p.tree * (Nat.log 2 m + 2) :=
    Nat.le_trans (kwToMonoFormula_depth πKW _ _) hdepKW
  have hleaf : monoLeafSize φ ≤ 2 ^ (treeResDepth p.tree * (Nat.log 2 m + 2)) :=
    Nat.le_trans (monoLeafSize_le_two_pow_depth φ)
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdep)
  obtain ⟨hA, hB⟩ := kwToMonoFormula_separates πKW (aliceImg F m) (bobImg F m) hsolKW
  have hsep : SeparatesGKRS F m φ.eval :=
    ⟨fun x => hA (aliceEnc F m x) (aliceImg_aliceEnc F x),
     fun y => hB (bobEnc F m y) (bobImg_bobEnc F y)⟩
  have hprom := separatesGKRS_lifts_to_promise
    (fun _ _ hle hu => MonoFormula.eval_monotone φ hle hu) hsep
  exact ⟨φ, hdep, hleaf, hsep, hprom.1, hprom.2⟩

/-! ## Section 3: Upper-Bound Compiler 2 — `DAGRes` Width `w` / `PLS^{dt}` ⇒ `MonotoneCircuit` (`mP`) -/

/-! ### Part 3A: Bottom-Up `RevRectDAG` Accumulator and Index-Reversing Conversion -/

/-- Bottom-up Rectangle-DAG (`RevRectDAG`) where internal nodes point strictly backward
(`l < i`, `r < i`) and the final node is the root `univ`. Appending nodes never shifts indices. -/
structure RevRectDAG (X Y Out : Type*) (S : X → Y → Out → Prop) where
  nodes : List (RectDAGNode X Y Out)
  valid : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf r o => ∀ x y, r.mem x y = true → S x y o
    | .internal r l rgt =>
        ∃ (hl : l < i) (hr : rgt < i),
        ∀ x y, r.mem x y = true →
          (nodes[l]'(Nat.lt_trans hl hi)).rect.mem x y = true ∨
          (nodes[rgt]'(Nat.lt_trans hr hi)).rect.mem x y = true

/-- Append a single valid `leaf` node to a `RevRectDAG`. -/
def RevRectDAG.pushLeaf {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RevRectDAG X Y Out S) (r : Rect X Y) (o : Out)
    (ho : ∀ x y, r.mem x y = true → S x y o) : RevRectDAG X Y Out S where
  nodes := D.nodes ++ [.leaf r o]
  valid i hi := by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < D.nodes.length
    · rw [List.getElem_append_left hlt]
      have hv := D.valid i hlt
      cases hnd : D.nodes[i]'hlt with
      | leaf r' o' => rw [hnd] at hv; exact hv
      | internal r' l rgt =>
          rw [hnd] at hv
          obtain ⟨hl, hr, hcov⟩ := hv
          refine ⟨hl, hr, fun x y hxy => ?_⟩
          have hl' : l < D.nodes.length := Nat.lt_trans hl hlt
          have hr' : rgt < D.nodes.length := Nat.lt_trans hr hlt
          rw [List.getElem_append_left hl', List.getElem_append_left hr']
          exact hcov x y hxy
    · have heq : i = D.nodes.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using ho

/-- Append a single valid `internal` node with children `l, rgt < D.nodes.length` to a `RevRectDAG`. -/
def RevRectDAG.pushInternal {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RevRectDAG X Y Out S) (r : Rect X Y) (l rgt : Nat)
    (hl : l < D.nodes.length) (hr : rgt < D.nodes.length)
    (hcov : ∀ x y, r.mem x y = true →
      (D.nodes[l]'hl).rect.mem x y = true ∨ (D.nodes[rgt]'hr).rect.mem x y = true) :
    RevRectDAG X Y Out S where
  nodes := D.nodes ++ [.internal r l rgt]
  valid i hi := by
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < D.nodes.length
    · rw [List.getElem_append_left hlt]
      have hv := D.valid i hlt
      cases hnd : D.nodes[i]'hlt with
      | leaf r' o' => rw [hnd] at hv; exact hv
      | internal r' l' rgt' =>
          rw [hnd] at hv
          obtain ⟨hl', hr', hcov'⟩ := hv
          refine ⟨hl', hr', fun x y hxy => ?_⟩
          have hl2 : l' < D.nodes.length := Nat.lt_trans hl' hlt
          have hr2 : rgt' < D.nodes.length := Nat.lt_trans hr' hlt
          rw [List.getElem_append_left hl2, List.getElem_append_left hr2]
          exact hcov' x y hxy
    · have heq : i = D.nodes.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine ⟨hl, hr, fun x y hxy => ?_⟩
      rw [List.getElem_append_left hl, List.getElem_append_left hr]
      exact hcov x y hxy

/-- Reverse a nonempty `RevRectDAG` whose last node covers `X × Y` into a standard `RectDAG`
of the exact same size (`nodes.length`). -/
def RevRectDAG.toRectDAG {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RevRectDAG X Y Out S) (hne : D.nodes ≠ [])
    (hroot : ∀ x y, (D.nodes[D.nodes.length - 1]'(by
      have := List.length_pos_iff_ne_nil.mpr hne; omega)).rect.mem x y = true) :
    RectDAG X Y Out S where
  nodes :=
    D.nodes.reverse.map fun nd =>
      match nd with
      | .leaf r o => .leaf r o
      | .internal r l rgt => .internal r (D.nodes.length - 1 - l) (D.nodes.length - 1 - rgt)
  nonempty := by
    simp [hne]
  root_univ x y := by
    have hpos : 0 < D.nodes.length := List.length_pos_iff_ne_nil.mpr hne
    simp only [List.getElem_map, List.getElem_reverse, Nat.sub_zero]
    cases hnd : D.nodes[D.nodes.length - 1]'(by omega) with
    | leaf r o =>
        have hr := hroot x y; rw [hnd] at hr; exact hr
    | internal r l rgt =>
        have hr := hroot x y; rw [hnd] at hr; exact hr
  dag_valid i hi := by
    simp only [List.length_map, List.length_reverse] at hi
    simp only [List.getElem_map, List.getElem_reverse]
    set j := D.nodes.length - 1 - i
    have hj : j < D.nodes.length := by omega
    have hv := D.valid j hj
    cases hnd : D.nodes[j]'hj with
    | leaf r o =>
        rw [hnd] at hv; exact hv
    | internal r l rgt =>
        rw [hnd] at hv
        obtain ⟨hl, hr, hcov⟩ := hv
        have hl_lt : i < D.nodes.length - 1 - l ∧
            D.nodes.length - 1 - l <
              (D.nodes.reverse.map fun nd =>
                match nd with
                | RectDAGNode.leaf r o => RectDAGNode.leaf r o
                | RectDAGNode.internal r l rgt => RectDAGNode.internal r (D.nodes.length - 1 - l)
                    (D.nodes.length - 1 - rgt)).length := by
          simp only [List.length_map, List.length_reverse]; omega
        have hr_lt : i < D.nodes.length - 1 - rgt ∧
            D.nodes.length - 1 - rgt <
              (D.nodes.reverse.map fun nd =>
                match nd with
                | RectDAGNode.leaf r o => RectDAGNode.leaf r o
                | RectDAGNode.internal r l rgt => RectDAGNode.internal r (D.nodes.length - 1 - l)
                    (D.nodes.length - 1 - rgt)).length := by
          simp only [List.length_map, List.length_reverse]; omega
        refine ⟨hl_lt, hr_lt, fun x y hxy => ?_⟩
        have hrevL : D.nodes.length - 1 - (D.nodes.length - 1 - l) = l := by omega
        have hrevR : D.nodes.length - 1 - (D.nodes.length - 1 - rgt) = rgt := by omega
        have hrect_map : ∀ nd : RectDAGNode X Y Out,
            (match nd with
              | RectDAGNode.leaf r o => RectDAGNode.leaf r o
              | RectDAGNode.internal r l rgt => RectDAGNode.internal r (D.nodes.length - 1 - l)
                  (D.nodes.length - 1 - rgt)).rect = nd.rect := by
          intro nd; cases nd <;> rfl
        rw [hrect_map, hrect_map]
        simp only [hrevL, hrevR]
        exact hcov x y hxy

/-- Exact size preservation of `RevRectDAG.toRectDAG`. -/
theorem RevRectDAG.toRectDAG_size {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RevRectDAG X Y Out S) (hne : D.nodes ≠ []) (hroot) :
    (D.toRectDAG hne hroot).size = D.nodes.length := by
  simp [RevRectDAG.toRectDAG, RectDAG.size]

/-! ### Part 3B: Direct `DAGRes` (Size `S`, Width `w`) → `RectDAG` → `MonotoneCircuit` Compiler -/

/-- Combinatorial rectangle `clauseRect c m β` for a clause `c : Clause N` and local pointer
tuple `β : Fin (clauseVarList c).length → Fin m`:
- Alice matches `β` on every variable in `clauseVarList c`;
- Bob's local values at `β` falsify `c`. -/
def clauseRect {N : Nat} (c : Clause N) (m : Nat)
    (β : Fin (clauseVarList c).length → Fin m) : Rect (XDom N m) (YDom N m) where
  A x :=
    let vs := clauseVarList c
    (List.finRange vs.length).all fun r => x (vs[r.val]'r.isLt) == β r
  B y := !(c.eval fun v =>
    match idxOfVar (clauseVarList c) v with
    | some r => y v (β r)
    | none => false)

/-- Characterization of `(clauseRect c m β).mem x y = true`: `x` agrees with `β` on
`clauseVarList c`, and `c.eval (indAssign x y) = false`. -/
theorem clauseRect_mem_iff {N m : Nat} (c : Clause N)
    (β : Fin (clauseVarList c).length → Fin m) (x : XDom N m) (y : YDom N m) :
    (clauseRect c m β).mem x y = true ↔
      (∀ r : Fin (clauseVarList c).length, x ((clauseVarList c).get r) = β r) ∧
      c.eval (indAssign x y) = false := by
  unfold Rect.mem clauseRect
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hA, hB⟩
    have hagree : ∀ r : Fin (clauseVarList c).length,
        x ((clauseVarList c).get r) = β r := fun r => hA r (List.mem_finRange r)
    refine ⟨hagree, ?_⟩
    have hloc : c.eval (fun v => match idxOfVar (clauseVarList c) v with
        | some r => y v (β r) | none => false) = c.eval (indAssign x y) := by
      refine clause_eval_eq_of_eq_on_clauseVarList c fun v hv => ?_
      obtain ⟨r, hr_eq, hr_var⟩ := idxOfVar_of_mem hv
      rw [hr_eq]
      dsimp only [indAssign, indexGadget]
      have ha := hagree r
      simp only [List.get_eq_getElem, hr_var] at ha
      rw [ha]
    rw [← hloc]; exact hB
  · rintro ⟨hagree, hfalse⟩
    refine ⟨fun r _ => hagree r, ?_⟩
    have hloc : c.eval (fun v => match idxOfVar (clauseVarList c) v with
        | some r => y v (β r) | none => false) = c.eval (indAssign x y) := by
      refine clause_eval_eq_of_eq_on_clauseVarList c fun v hv => ?_
      obtain ⟨r, hr_eq, hr_var⟩ := idxOfVar_of_mem hv
      rw [hr_eq]
      dsimp only [indAssign, indexGadget]
      have ha := hagree r
      simp only [List.get_eq_getElem, hr_var] at ha
      rw [ha]
    rw [hloc]; exact hfalse

/-- For any `c₀` whose variables lie in `clauseVarList c` (with optional extra variable `v`),
restrict `β` (extended by `v ↦ j`) to `clauseVarList c₀`. -/
def restrictTupleExt {N m : Nat} (hm : 1 ≤ m) (c c₀ : Clause N)
    (v : Fin N) (j : Fin m)
    (β : Fin (clauseVarList c).length → Fin m) :
    Fin (clauseVarList c₀).length → Fin m :=
  fun r =>
    let u := (clauseVarList c₀).get r
    if u = v then j
    else
      match idxOfVar (clauseVarList c) u with
      | some r' => β r'
      | none => ⟨0, hm⟩

/-- Restrict `β` from `clauseVarList c` to `clauseVarList c₀`. -/
def restrictTuple {N m : Nat} (hm : 1 ≤ m) (c c₀ : Clause N)
    (β : Fin (clauseVarList c).length → Fin m) :
    Fin (clauseVarList c₀).length → Fin m :=
  fun r =>
    let u := (clauseVarList c₀).get r
    match idxOfVar (clauseVarList c) u with
    | some r' => β r'
    | none => ⟨0, hm⟩

/-- Helper: merge a nonempty list of child indices covering `r_union` via a linear chain of
internal nodes in a `RevRectDAG`. -/
def pushUnionChain {X Y Out : Type*} {S : X → Y → Out → Prop}
    (D : RevRectDAG X Y Out S) (baseRect : Rect X Y) (varCheck : X → Nat → Bool)
    (children : List Nat) (k : Nat)
    (hch : ∀ p (hp : p < children.length), children[p]'hp < D.nodes.length)
    (hcov : ∀ p (hp : p < children.length) (x : X) (y : Y),
      baseRect.mem x y = true → varCheck x (k + p) = true →
      (D.nodes[children[p]'hp]'(hch p hp)).rect.mem x y = true) :
    { p : RevRectDAG X Y Out S × Nat //
      D.nodes.length ≤ p.1.nodes.length ∧
      p.1.nodes.length ≤ D.nodes.length + children.length ∧
      (∀ i (hi : i < D.nodes.length) (hi' : i < p.1.nodes.length),
        p.1.nodes[i]'hi' = D.nodes[i]'hi) ∧
      (children ≠ [] →
        ∃ hlt : p.2 < p.1.nodes.length,
        ∀ x y, baseRect.mem x y = true →
          (∃ q < children.length, varCheck x (k + q) = true) →
          (p.1.nodes[p.2]'hlt).rect.mem x y = true) } := by
  induction children generalizing k with
  | nil =>
      exact ⟨(D, 0), Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, fun h => False.elim (h rfl)⟩
  | cons c cs ih =>
      cases cs with
      | nil =>
          refine ⟨(D, c), Nat.le_refl _, Nat.le_succ _, fun _ _ _ => rfl, fun _ => ?_⟩
          refine ⟨hch 0 (by simp), fun x y hxy ⟨q, hq, hvc⟩ => ?_⟩
          have hq0 : q = 0 := by simp at hq; omega
          subst hq0
          exact hcov 0 (by simp) x y hxy hvc
      | cons c2 cs2 =>
          let tail := c2 :: cs2
          have hch_tail : ∀ p (hp : p < tail.length),
              tail[p]'hp < D.nodes.length := fun p hp =>
            hch (p + 1) (Nat.succ_lt_succ hp)
          have hcov_tail : ∀ p (hp : p < tail.length) (x : X) (y : Y),
              baseRect.mem x y = true → varCheck x ((k + 1) + p) = true →
              (D.nodes[tail[p]'hp]'(hch_tail p hp)).rect.mem x y = true := by
            intro p hp x y hxy hvc
            exact hcov (p + 1) (Nat.succ_lt_succ hp) x y hxy
              (by simpa [Nat.add_assoc, Nat.add_comm 1 p] using hvc)
          let res := ih (k + 1) hch_tail hcov_tail
          have hlen_ge : D.nodes.length ≤ res.1.1.nodes.length := res.2.1
          have hlen_le : res.1.1.nodes.length ≤ D.nodes.length + tail.length := res.2.2.1
          have hpref : ∀ i (hi : i < D.nodes.length) (hi' : i < res.1.1.nodes.length),
              res.1.1.nodes[i]'hi' = D.nodes[i]'hi := res.2.2.2.1
          have hne_spec := res.2.2.2.2 (by simp)
          have hidx_lt : res.1.2 < res.1.1.nodes.length := hne_spec.1
          have htail_cov := hne_spec.2
          let rMerge : Rect X Y :=
            { A := fun x => baseRect.A x &&
                (List.range (c :: c2 :: cs2).length).any (fun q => varCheck x (k + q))
              B := baseRect.B }
          have hc_lt : c < res.1.1.nodes.length :=
            Nat.lt_of_lt_of_le (hch 0 (by simp)) hlen_ge
          let D' := res.1.1.pushInternal rMerge c res.1.2 hc_lt hidx_lt fun x y hmem => by
            dsimp only [Rect.mem, rMerge] at hmem
            simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hmem
            obtain ⟨⟨hAx, ⟨q, hq, hvc⟩⟩, hBy⟩ := hmem
            have hbase : baseRect.mem x y = true := by
              simp [Rect.mem, hAx, hBy]
            cases q with
            | zero =>
                left
                rw [hpref c (hch 0 (by simp)) hc_lt]
                exact hcov 0 (by simp) x y hbase hvc
            | succ q' =>
                right
                exact htail_cov x y hbase ⟨q', Nat.lt_of_succ_lt_succ hq, by
                  simpa [Nat.add_assoc, Nat.add_comm 1 q'] using hvc⟩
          refine ⟨(D', res.1.1.nodes.length), ?_, ?_, ?_, ?_⟩
          · dsimp only [D', RevRectDAG.pushInternal]; rw [List.length_append]; omega
          · dsimp only [D', RevRectDAG.pushInternal]
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen_le ⊢
            dsimp only [tail] at hlen_le; simp only [List.length_cons] at hlen_le
            omega
          · intro i hi hi'
            dsimp only [D', RevRectDAG.pushInternal] at hi' ⊢
            rw [List.getElem_append_left (Nat.lt_of_lt_of_le hi hlen_ge)]
            exact hpref i hi (Nat.lt_of_lt_of_le hi hlen_ge)
          · intro _
            refine ⟨by dsimp only [D', RevRectDAG.pushInternal]; rw [List.length_append]; simp,
              fun x y hbase ⟨q, hq, hvc⟩ => ?_⟩
            dsimp only [D', RevRectDAG.pushInternal]
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero, RectDAGNode.rect, Rect.mem, rMerge,
              Bool.and_eq_true, List.any_eq_true, List.mem_range]
            have hAB := (Rect.mem_eq_true_iff baseRect x y).mp hbase
            exact ⟨⟨hAB.1, ⟨q, hq, hvc⟩⟩, hAB.2⟩

/-- Builder state during bottom-up compilation of `π : DAGResProof F` into a `RevRectDAG`
solving `gkrsCoordRel F m`. -/
structure DAGResLiftState {N : Nat} (F : CNF N) (m : Nat) (π : DAGResProof F) (t : Nat) where
  dag : RevRectDAG (XDom N m) (YDom N m) (Fin (liftedInputLen F m)) (gkrsCoordRel F m)
  size_le : dag.nodes.length ≤ 2 * m * t * m ^ π.width
  idxOf : (s : Nat) → (hs : s < t) → (hst : s < π.steps.length) →
    (Fin (clauseVarList (π.steps[s]'hst).clause).length → Fin m) → Nat
  idx_lt : ∀ s hs hst β, idxOf s hs hst β < dag.nodes.length
  idx_cov : ∀ s hs hst β x y,
    (clauseRect (π.steps[s]'hst).clause m β).mem x y = true →
    (dag.nodes[idxOf s hs hst β]'(idx_lt s hs hst β)).rect.mem x y = true

/-- Append a single step `s = π.steps[t]` across all pointer tuples `β` of `clauseVarList s.clause`,
advancing `DAGResLiftState` from `t` to `t + 1` while adding at most `2 * m * m ^ π.width` nodes. -/
def dagResLiftExtendStep {N m : Nat} {F : CNF N} (hm : 1 ≤ m) (hpos : 0 < liftedInputLen F m)
    (π : DAGResProof F) (t : Nat) (ht : t < π.steps.length)
    (st : DAGResLiftState F m π t) :
    DAGResLiftState F m π (t + 1) := by
  let c := (π.steps[t]'ht).clause
  let vs := clauseVarList c
  have hcw : vs.length ≤ π.width :=
    Nat.le_trans (clauseVarList_length_le_clauseWidth c)
      (clauseWidth_le_dagStepsWidth (List.getElem_mem ht))
  have hval := dagStepsValid_get_valid π.steps [] t ht π.valid
  simp only [List.nil_append] at hval
  let prev := (π.steps.take t).map DAGResStep.clause
  change (π.steps[t]'ht).isValid F prev = true at hval
  have hprev_len : prev.length = t := by
    simp [prev, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
  -- Compile a single `β` for step `t` on top of any current `RevRectDAG` extending `st.dag`
  have haddOne : ∀ (D : RevRectDAG (XDom N m) (YDom N m) (Fin (liftedInputLen F m)) (gkrsCoordRel F m)),
      st.dag.nodes.length ≤ D.nodes.length →
      (∀ i (hi : i < st.dag.nodes.length) (hi' : i < D.nodes.length),
        D.nodes[i]'hi' = st.dag.nodes[i]'hi) →
      ∀ β : Fin vs.length → Fin m,
        { p : RevRectDAG (XDom N m) (YDom N m) (Fin (liftedInputLen F m)) (gkrsCoordRel F m) × Nat //
          D.nodes.length ≤ p.1.nodes.length ∧
          p.1.nodes.length ≤ D.nodes.length + 2 * m ∧
          (∀ i (hi : i < D.nodes.length) (hi' : i < p.1.nodes.length),
            p.1.nodes[i]'hi' = D.nodes[i]'hi) ∧
          ∃ hlt : p.2 < p.1.nodes.length,
            ∀ x y, (clauseRect c m β).mem x y = true →
              (p.1.nodes[p.2]'hlt).rect.mem x y = true } := by
    intro D hDge hDpref β
    cases hs : π.steps[t]'ht with
    | axiomClause c' =>
        have hc_eq : c = c' := by dsimp only [c]; rw [hs]; rfl
        rw [hs] at hval
        have hcF : c' ∈ F := of_decide_eq_true hval
        let ci := findClauseFin F c' hcF
        have hci_eq : F[ci.val]'ci.isLt = c' := findClauseFin_get F c' hcF
        let β' : Fin (clauseVarList (F[ci.val]'ci.isLt)).length → Fin m :=
          fun r => β ⟨r.val, by dsimp only [vs]; rw [hc_eq, ← hci_eq]; exact r.isLt⟩
        let q := findLiftedCoordIdx F hpos ci β'
        have hgetq : getLiftedCoord F m q = ⟨ci, β'⟩ :=
          getLiftedCoord_findLiftedCoordIdx F hpos ci β'
        let D' := D.pushLeaf (clauseRect c m β) q fun x y hmem => by
          obtain ⟨hagree, hfalse⟩ := (clauseRect_mem_iff c β x y).mp hmem
          have hA : aliceEnc F m x q = true := by
            let check : LiftedCoord F m → Bool := fun p =>
              let vs' := clauseVarList (F[p.1.val]'p.1.isLt)
              (List.finRange vs'.length).all fun r => x (vs'[r.val]'r.isLt) == p.2 r
            change check (getLiftedCoord F m q) = true
            rw [hgetq]
            refine List.all_eq_true.mpr fun r _ => beq_iff_eq.mpr ?_
            have hr := hagree ⟨r.val, by dsimp only [vs]; rw [hc_eq, ← hci_eq]; exact r.isLt⟩
            simpa [vs, β', hc_eq, hci_eq, List.get_eq_getElem] using hr
          have hB : bobEnc F m y q = false := by
            have hev := bobEnc_eq_eval_of_aliceEnc F x y q hA
            dsimp only at hev
            rw [hev]
            have hci1 : (getLiftedCoord F m q).1 = ci := by rw [hgetq]
            have hFeq : F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt = c := by
              rw [hci1, hci_eq, hc_eq]
            rw [hFeq]; exact hfalse
          exact ⟨hA, hB⟩
        refine ⟨(D', D.nodes.length), ?_, ?_, ?_, ?_⟩
        · dsimp only [D', RevRectDAG.pushLeaf]; rw [List.length_append]; omega
        · dsimp only [D', RevRectDAG.pushLeaf]; rw [List.length_append, List.length_singleton]; omega
        · intro i hi hi'; dsimp only [D', RevRectDAG.pushLeaf] at hi' ⊢; rw [List.getElem_append_left hi]
        · refine ⟨by dsimp only [D', RevRectDAG.pushLeaf]; rw [List.length_append]; simp,
            fun x y hmem => ?_⟩
          dsimp only [D', RevRectDAG.pushLeaf]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero, RectDAGNode.rect]
          exact hmem
    | weaken idx c' =>
        have hc_eq : c = c' := by dsimp only [c]; rw [hs]; rfl
        rw [hs] at hval
        simp only [DAGResStep.isValid] at hval
        cases hget : prev[idx]? with
        | none => rw [hget] at hval; cases hval
        | some c₀ =>
            rw [hget] at hval
            have hidx_lt : idx < t := by
              obtain ⟨hlt_prev, _⟩ := List.getElem?_eq_some_iff.mp hget
              omega
            have hidx_st : idx < π.steps.length := Nat.lt_trans hidx_lt ht
            have hc₀_eq : (π.steps[idx]'hidx_st).clause = c₀ := by
              obtain ⟨_, heq_c₀⟩ := List.getElem?_eq_some_iff.mp hget
              simpa [prev, List.getElem_map, List.getElem_take] using heq_c₀
            let β₀ := restrictTuple hm c (π.steps[idx]'hidx_st).clause β
            let child := st.idxOf idx hidx_lt hidx_st β₀
            have hch_lt : child < D.nodes.length :=
              Nat.lt_of_lt_of_le (st.idx_lt idx hidx_lt hidx_st β₀) hDge
            let D' := D.pushInternal (clauseRect c m β) child child hch_lt hch_lt fun x y hmem => by
              left
              rw [hDpref child (st.idx_lt idx hidx_lt hidx_st β₀) hch_lt]
              apply st.idx_cov idx hidx_lt hidx_st β₀ x y
              obtain ⟨hagree, hfalse⟩ := (clauseRect_mem_iff c β x y).mp hmem
              refine (clauseRect_mem_iff _ β₀ x y).mpr ⟨fun r => ?_, ?_⟩
              · dsimp only [β₀, restrictTuple]
                have hmem_v : (clauseVarList (π.steps[idx]'hidx_st).clause).get r ∈
                    clauseVarList c₀ := by rw [← hc₀_eq]; exact List.get_mem _ _
                obtain ⟨lt, hlt, hvar⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hmem_v)
                have hlt_c' : lt ∈ c' := of_decide_eq_true (List.all_eq_true.mp hval lt hlt)
                have hlt_c : lt ∈ c := hc_eq ▸ hlt_c'
                have hv_c : lt.var ∈ clauseVarList c := mem_clauseVarList_of_mem hlt_c
                rw [← hvar]
                obtain ⟨r', hr'_eq, hr'_var⟩ := idxOfVar_of_mem hv_c
                rw [hr'_eq]
                have ha := hagree r'
                simp only [List.get_eq_getElem, hr'_var] at ha
                exact ha
              · rw [hc₀_eq]
                exact clause_eval_false_of_subset hval (hc_eq ▸ hfalse)
            refine ⟨(D', D.nodes.length), ?_, ?_, ?_, ?_⟩
            · dsimp only [D', RevRectDAG.pushInternal]; rw [List.length_append]; omega
            · dsimp only [D', RevRectDAG.pushInternal]
              rw [List.length_append, List.length_singleton]; omega
            · intro i hi hi'; dsimp only [D', RevRectDAG.pushInternal] at hi' ⊢; rw [List.getElem_append_left hi]
            · refine ⟨by dsimp only [D', RevRectDAG.pushInternal]; rw [List.length_append]; simp,
                fun x y hmem => ?_⟩
              dsimp only [D', RevRectDAG.pushInternal]
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero, RectDAGNode.rect]
              exact hmem
    | resolve v iL iR c' =>
        have hc_eq : c = c' := by dsimp only [c]; rw [hs]; rfl
        rw [hs] at hval
        simp only [DAGResStep.isValid] at hval
        cases hL : prev[iL]? with
        | none => rw [hL] at hval; cases hval
        | some cL =>
            rw [hL] at hval
            cases hR : prev[iR]? with
            | none => rw [hR] at hval; cases hval
            | some cR =>
                rw [hR] at hval
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
                have hiL : iL < t := by
                  obtain ⟨hltL, _⟩ := List.getElem?_eq_some_iff.mp hL; omega
                have hiR : iR < t := by
                  obtain ⟨hltR, _⟩ := List.getElem?_eq_some_iff.mp hR; omega
                have hiL_st : iL < π.steps.length := Nat.lt_trans hiL ht
                have hiR_st : iR < π.steps.length := Nat.lt_trans hiR ht
                have hcL_eq : (π.steps[iL]'hiL_st).clause = cL := by
                  obtain ⟨_, heqL⟩ := List.getElem?_eq_some_iff.mp hL
                  simpa [prev, List.getElem_map, List.getElem_take] using heqL
                have hcR_eq : (π.steps[iR]'hiR_st).clause = cR := by
                  obtain ⟨_, heqR⟩ := List.getElem?_eq_some_iff.mp hR
                  simpa [prev, List.getElem_map, List.getElem_take] using heqR
                -- Helper: push `m` per-pointer nodes `R_{β, j}` for `j = 0..m-1`
                let rJ : Fin m → Rect (XDom N m) (YDom N m) := fun j =>
                  { A := fun x => (clauseRect c m β).A x && decide (x v = j)
                    B := (clauseRect c m β).B }
                have hpushJ : ∀ (k : Nat) (hk : k ≤ m),
                    { p : RevRectDAG (XDom N m) (YDom N m) (Fin (liftedInputLen F m))
                        (gkrsCoordRel F m) × List Nat //
                      D.nodes.length ≤ p.1.nodes.length ∧
                      p.1.nodes.length = D.nodes.length + k ∧
                      p.2.length = k ∧
                      (∀ i (hi : i < D.nodes.length) (hi' : i < p.1.nodes.length),
                        p.1.nodes[i]'hi' = D.nodes[i]'hi) ∧
                      (∀ q (hq : q < k) (hq' : q < p.2.length),
                        ∃ hlt : p.2[q]'hq' < p.1.nodes.length,
                        ∀ x y, (rJ ⟨q, by omega⟩).mem x y = true →
                          (p.1.nodes[p.2[q]'hq']'hlt).rect.mem x y = true) } := by
                  intro k
                  induction k with
                  | zero =>
                      intro _
                      exact ⟨(D, []), Nat.le_refl _, rfl, rfl, fun _ _ _ => rfl,
                        fun _ hq _ => (Nat.not_lt_zero _ hq).elim⟩
                  | succ k ih =>
                      intro hk
                      let prevJ := ih (Nat.le_of_lt hk)
                      have hge : D.nodes.length ≤ prevJ.1.1.nodes.length := prevJ.2.1
                      have hlen : prevJ.1.1.nodes.length = D.nodes.length + k := prevJ.2.2.1
                      have hclen : prevJ.1.2.length = k := prevJ.2.2.2.1
                      have hpr := prevJ.2.2.2.2.1
                      have hcovJ := prevJ.2.2.2.2.2
                      let j : Fin m := ⟨k, hk⟩
                      let βL := restrictTupleExt hm c (π.steps[iL]'hiL_st).clause v j β
                      let βR := restrictTupleExt hm c (π.steps[iR]'hiR_st).clause v j β
                      let chL := st.idxOf iL hiL hiL_st βL
                      let chR := st.idxOf iR hiR hiR_st βR
                      have hchL_D : chL < D.nodes.length :=
                        Nat.lt_of_lt_of_le (st.idx_lt iL hiL hiL_st βL) hDge
                      have hchR_D : chR < D.nodes.length :=
                        Nat.lt_of_lt_of_le (st.idx_lt iR hiR hiR_st βR) hDge
                      have hchL : chL < prevJ.1.1.nodes.length := Nat.lt_of_lt_of_le hchL_D hge
                      have hchR : chR < prevJ.1.1.nodes.length := Nat.lt_of_lt_of_le hchR_D hge
                      let Dnext := prevJ.1.1.pushInternal (rJ j) chL chR hchL hchR fun x y hmem => by
                        dsimp only [Rect.mem, rJ] at hmem
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
                        obtain ⟨⟨hA, hxv⟩, hB⟩ := hmem
                        have hbase : (clauseRect c m β).mem x y = true := by
                          simp [Rect.mem, hA, hB]
                        obtain ⟨hagree, hfalse⟩ := (clauseRect_mem_iff c β x y).mp hbase
                        cases hyv : y v j with
                        | false =>
                            left
                            rw [hpr chL hchL_D hchL,
                                hDpref chL (st.idx_lt iL hiL hiL_st βL) hchL_D]
                            apply st.idx_cov iL hiL hiL_st βL x y
                            refine (clauseRect_mem_iff _ βL x y).mpr ⟨fun r => ?_, ?_⟩
                            · dsimp only [βL, restrictTupleExt]
                              by_cases huv : (clauseVarList (π.steps[iL]'hiL_st).clause).get r = v
                              · simp only [huv, ↓reduceIte]; exact hxv
                              · simp only [huv, ↓reduceIte]
                                have hmem_v : (clauseVarList (π.steps[iL]'hiL_st).clause).get r ∈
                                    clauseVarList cL := by rw [← hcL_eq]; exact List.get_mem _ _
                                obtain ⟨lt, hlt, hvar⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hmem_v)
                                have hlt' := List.all_eq_true.mp hval.1.2 lt hlt
                                simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt'
                                rcases hlt' with hltv | hltc'
                                · exfalso; apply huv; rw [← hvar, hltv]
                                · have hv_c : lt.var ∈ clauseVarList c :=
                                    mem_clauseVarList_of_mem (hc_eq ▸ hltc')
                                  rw [← hvar]
                                  obtain ⟨r', hr'_eq, hr'_var⟩ := idxOfVar_of_mem hv_c
                                  rw [hr'_eq]
                                  have ha := hagree r'
                                  simp only [List.get_eq_getElem, hr'_var] at ha
                                  exact ha
                            · rw [hcL_eq]
                              exact clause_eval_false_of_resolve_side hval.1.2
                                (by simp [Lit.eval, indAssign, indexGadget, hxv, hyv]) (hc_eq ▸ hfalse)
                        | true =>
                            right
                            rw [hpr chR hchR_D hchR,
                                hDpref chR (st.idx_lt iR hiR hiR_st βR) hchR_D]
                            apply st.idx_cov iR hiR hiR_st βR x y
                            refine (clauseRect_mem_iff _ βR x y).mpr ⟨fun r => ?_, ?_⟩
                            · dsimp only [βR, restrictTupleExt]
                              by_cases huv : (clauseVarList (π.steps[iR]'hiR_st).clause).get r = v
                              · simp only [huv, ↓reduceIte]; exact hxv
                              · simp only [huv, ↓reduceIte]
                                have hmem_v : (clauseVarList (π.steps[iR]'hiR_st).clause).get r ∈
                                    clauseVarList cR := by rw [← hcR_eq]; exact List.get_mem _ _
                                obtain ⟨lt, hlt, hvar⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hmem_v)
                                have hlt' := List.all_eq_true.mp hval.2 lt hlt
                                simp only [Bool.or_eq_true, decide_eq_true_eq] at hlt'
                                rcases hlt' with hltv | hltc'
                                · exfalso; apply huv; rw [← hvar, hltv]
                                · have hv_c : lt.var ∈ clauseVarList c :=
                                    mem_clauseVarList_of_mem (hc_eq ▸ hltc')
                                  rw [← hvar]
                                  obtain ⟨r', hr'_eq, hr'_var⟩ := idxOfVar_of_mem hv_c
                                  rw [hr'_eq]
                                  have ha := hagree r'
                                  simp only [List.get_eq_getElem, hr'_var] at ha
                                  exact ha
                            · rw [hcR_eq]
                              exact clause_eval_false_of_resolve_side hval.2
                                (by simp [Lit.eval, indAssign, indexGadget, hxv, hyv]) (hc_eq ▸ hfalse)
                      refine ⟨(Dnext, prevJ.1.2 ++ [prevJ.1.1.nodes.length]), ?_, ?_, ?_, ?_, ?_⟩
                      · dsimp only [Dnext, RevRectDAG.pushInternal]; rw [List.length_append]; omega
                      · dsimp only [Dnext, RevRectDAG.pushInternal]
                        rw [List.length_append, List.length_singleton, hlen]; omega
                      · rw [List.length_append, List.length_singleton, hclen]
                      · intro i hi hi'
                        dsimp only [Dnext, RevRectDAG.pushInternal] at hi' ⊢
                        rw [List.getElem_append_left (Nat.lt_of_lt_of_le hi hge)]
                        exact hpr i hi (Nat.lt_of_lt_of_le hi hge)
                      · intro q hq hq'
                        let L := prevJ.1.2 ++ [prevJ.1.1.nodes.length]
                        by_cases hqk : q < k
                        · have hqk_len : q < prevJ.1.2.length := by omega
                          obtain ⟨hltq, hcovq⟩ := hcovJ q hqk hqk_len
                          have heq_el : L[q]'hq' = prevJ.1.2[q]'hqk_len :=
                            List.getElem_append_left hqk_len
                          refine ⟨by
                            change L[q]'hq' < Dnext.nodes.length
                            rw [heq_el]
                            dsimp only [Dnext, RevRectDAG.pushInternal]
                            rw [List.length_append]; omega, fun x y hxy => ?_⟩
                          change (Dnext.nodes[L[q]'hq']'_).rect.mem x y = true
                          simp only [heq_el, Dnext, RevRectDAG.pushInternal,
                            List.getElem_append_left hltq]
                          exact hcovq x y hxy
                        · have hqe : q = k := by omega
                          subst q
                          have heq_el : L[k]'hq' = prevJ.1.1.nodes.length := by
                            dsimp only [L]
                            rw [List.getElem_append_right (by omega)]
                            simp [hclen]
                          refine ⟨by
                            change L[k]'hq' < Dnext.nodes.length
                            rw [heq_el]
                            dsimp only [Dnext, RevRectDAG.pushInternal]
                            rw [List.length_append, List.length_singleton]; omega, fun x y hxy => ?_⟩
                          change (Dnext.nodes[L[k]'hq']'_).rect.mem x y = true
                          simp only [heq_el, Dnext, RevRectDAG.pushInternal]
                          rw [List.getElem_append_right (Nat.le_refl _)]
                          simp only [Nat.sub_self, List.getElem_cons_zero, RectDAGNode.rect]
                          exact hxy
                let resJ := hpushJ m (Nat.le_refl m)
                have hgeJ : D.nodes.length ≤ resJ.1.1.nodes.length := resJ.2.1
                have hlenJ : resJ.1.1.nodes.length = D.nodes.length + m := resJ.2.2.1
                have hclenJ : resJ.1.2.length = m := resJ.2.2.2.1
                have hprJ := resJ.2.2.2.2.1
                have hcovJ := resJ.2.2.2.2.2
                let resChain := pushUnionChain resJ.1.1 (clauseRect c m β)
                  (fun x q => decide ((x v).val = q)) resJ.1.2 0
                  (fun p hp => (hcovJ p (by omega) hp).1)
                  (fun p hp x y hbase hvc => by
                    obtain ⟨_, hc⟩ := hcovJ p (by omega) hp
                    apply hc x y
                    have hAB := (Rect.mem_eq_true_iff _ x y).mp hbase
                    have hv_eq : x v = ⟨p, by omega⟩ := Fin.ext (by simpa using hvc)
                    simp [rJ, Rect.mem, hAB.1, hAB.2, hv_eq])
                have hgeC : resJ.1.1.nodes.length ≤ resChain.1.1.nodes.length := resChain.2.1
                have hlenC : resChain.1.1.nodes.length ≤ resJ.1.1.nodes.length + resJ.1.2.length :=
                  resChain.2.2.1
                have hprC := resChain.2.2.2.1
                have hne_list : resJ.1.2 ≠ [] := by
                  intro h0; rw [h0] at hclenJ; simp at hclenJ; omega
                have hneC := resChain.2.2.2.2 hne_list
                refine ⟨resChain.1, Nat.le_trans hgeJ hgeC, ?_, ?_, ⟨hneC.1, fun x y hbase => ?_⟩⟩
                · omega
                · intro i hi hi'
                  rw [hprC i (Nat.lt_of_lt_of_le hi hgeJ) hi']
                  exact hprJ i hi (Nat.lt_of_lt_of_le hi hgeJ)
                · exact hneC.2 x y hbase ⟨(x v).val, by rw [hclenJ]; exact (x v).isLt, by simp⟩
  -- Fold `haddOne` over all `m ^ vs.length` tuples in `allFinFuns vs.length m`
  let allβ := allFinFuns vs.length (List.finRange m)
  have hallβ_len : allβ.length = m ^ vs.length := by
    dsimp only [allβ]; rw [allFinFuns_length_local, List.length_finRange]
  have hfold : ∀ (bs : List (Fin vs.length → Fin m)),
      { p : RevRectDAG (XDom N m) (YDom N m) (Fin (liftedInputLen F m)) (gkrsCoordRel F m) ×
          ((Fin vs.length → Fin m) → Nat) //
        st.dag.nodes.length ≤ p.1.nodes.length ∧
        p.1.nodes.length ≤ st.dag.nodes.length + 2 * m * bs.length ∧
        (∀ i (hi : i < st.dag.nodes.length) (hi' : i < p.1.nodes.length),
          p.1.nodes[i]'hi' = st.dag.nodes[i]'hi) ∧
        (∀ β ∈ bs, ∃ hlt : p.2 β < p.1.nodes.length,
          ∀ x y, (clauseRect c m β).mem x y = true →
            (p.1.nodes[p.2 β]'hlt).rect.mem x y = true) } := by
    intro bs
    induction bs with
    | nil =>
        exact ⟨(st.dag, fun _ => 0), Nat.le_refl _, by simp, fun _ _ _ => rfl,
          fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons β rest ih =>
        have hgeR : st.dag.nodes.length ≤ ih.1.1.nodes.length := ih.2.1
        have hlenR : ih.1.1.nodes.length ≤ st.dag.nodes.length + 2 * m * rest.length := ih.2.2.1
        have hprR := ih.2.2.2.1
        have hspecR := ih.2.2.2.2
        let one := haddOne ih.1.1 hgeR hprR β
        have hge1 : ih.1.1.nodes.length ≤ one.1.1.nodes.length := one.2.1
        have hlen1 : one.1.1.nodes.length ≤ ih.1.1.nodes.length + 2 * m := one.2.2.1
        have hpr1 := one.2.2.2.1
        have hlt1 := one.2.2.2.2.1
        have hcov1 := one.2.2.2.2.2
        let idx' : (Fin vs.length → Fin m) → Nat := fun β' =>
          if β' = β then one.1.2 else ih.1.2 β'
        refine ⟨(one.1.1, idx'), Nat.le_trans hgeR hge1, ?_, ?_, ?_⟩
        · simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hlenR hlen1 ⊢
          omega
        · intro i hi hi'
          rw [hpr1 i (Nat.lt_of_lt_of_le hi hgeR) hi']
          exact hprR i hi (Nat.lt_of_lt_of_le hi hgeR)
        · intro β' hβ'
          by_cases hEq : β' = β
          · subst hEq
            refine ⟨by simp only [idx', ↓reduceIte]; exact hlt1, fun x y hxy => ?_⟩
            simp only [idx', ↓reduceIte]
            exact hcov1 x y hxy
          · have hmemR : β' ∈ rest := by
              rcases List.mem_cons.mp hβ' with rfl | htail
              · exact False.elim (hEq rfl)
              · exact htail
            obtain ⟨hltR, hcovR⟩ := hspecR β' hmemR
            refine ⟨by simp only [idx', hEq, ↓reduceIte]; exact Nat.lt_of_lt_of_le hltR hge1,
              fun x y hxy => ?_⟩
            simp only [idx', hEq, ↓reduceIte]
            rw [hpr1 (ih.1.2 β') hltR (Nat.lt_of_lt_of_le hltR hge1)]
            exact hcovR x y hxy
  let built := hfold allβ
  have hgeB : st.dag.nodes.length ≤ built.1.1.nodes.length := built.2.1
  have hlenB : built.1.1.nodes.length ≤ st.dag.nodes.length + 2 * m * allβ.length := built.2.2.1
  have hprB := built.2.2.2.1
  have hspecB := built.2.2.2.2
  have hpow_le : m ^ vs.length ≤ m ^ π.width := Nat.pow_le_pow_right hm hcw
  have hsz_next : built.1.1.nodes.length ≤ 2 * m * (t + 1) * m ^ π.width := by
    have h1 := st.size_le
    have h2 : 2 * m * allβ.length ≤ 2 * m * m ^ π.width := by
      rw [hallβ_len]; exact Nat.mul_le_mul_left _ hpow_le
    calc
      built.1.1.nodes.length
          ≤ st.dag.nodes.length + 2 * m * allβ.length := hlenB
      _ ≤ 2 * m * t * m ^ π.width + 2 * m * m ^ π.width := Nat.add_le_add h1 h2
      _ = 2 * m * (t + 1) * m ^ π.width := by ring
  refine {
    dag := built.1.1
    size_le := hsz_next
    idxOf := fun s hs hst β =>
      if hst' : s < t then st.idxOf s hst' hst β
      else
        have hst_eq : s = t := by omega
        built.1.2 (fun r => β ⟨r.val, by subst hst_eq; exact r.isLt⟩)
    idx_lt := fun s hs hst β => by
      by_cases hst' : s < t
      · simp only [hst', ↓reduceDIte]
        exact Nat.lt_of_lt_of_le (st.idx_lt s hst' hst β) hgeB
      · simp only [hst', ↓reduceDIte]
        have hst_eq : s = t := by omega
        let βt : Fin vs.length → Fin m := fun r => β ⟨r.val, by subst hst_eq; exact r.isLt⟩
        have hmem : βt ∈ allβ :=
          mem_allFinFuns_local _ (List.finRange m) List.mem_finRange βt
        exact (hspecB βt hmem).1
    idx_cov := fun s hs hst β x y hxy => by
      by_cases hst' : s < t
      · simp only [hst', ↓reduceDIte]
        rw [hprB (st.idxOf s hst' hst β) (st.idx_lt s hst' hst β)
          (Nat.lt_of_lt_of_le (st.idx_lt s hst' hst β) hgeB)]
        exact st.idx_cov s hst' hst β x y hxy
      · simp only [hst', ↓reduceDIte]
        have hst_eq : s = t := by omega
        subst hst_eq
        have hmem : β ∈ allβ :=
          mem_allFinFuns_local _ (List.finRange m) List.mem_finRange β
        exact (hspecB β hmem).2 x y hxy
  }

/-- Iteratively compile steps `0, ..., t - 1` of `π : DAGResProof F`. -/
def dagResLiftLoop {N m : Nat} {F : CNF N} (hm : 1 ≤ m) (hpos : 0 < liftedInputLen F m)
    (π : DAGResProof F) : (t : Nat) → t ≤ π.steps.length → DAGResLiftState F m π t
  | 0, _ =>
      { dag := { nodes := [], valid := fun _ hi => (Nat.not_lt_zero _ hi).elim }
        size_le := by simp
        idxOf := fun _ hs => (Nat.not_lt_zero _ hs).elim
        idx_lt := fun _ hs => (Nat.not_lt_zero _ hs).elim
        idx_cov := fun _ hs => (Nat.not_lt_zero _ hs).elim }
  | t + 1, ht =>
      dagResLiftExtendStep hm hpos π t ht (dagResLiftLoop hm hpos π t (Nat.le_of_lt ht))

/-- **GKRS Upper-Bound Compiler 2A (`dagRes_to_lifted_monotoneCircuit`):**
Any general `DAGResProof F` of size `S = π.size` and width `w = π.width` compiles (`1 ≤ m`)
into a `RectDAG` solving `gkrsCoordRel F m` and a well-formed `MonotoneCircuit (liftedInputLen F m)`
of size `≤ 2 * m * S * m ^ w + 1` separating `gkrsYesSet F m` from `gkrsNoSet F m`. -/
theorem dagRes_to_lifted_monotoneCircuit {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (hm : 1 ≤ m) (π : DAGResProof F) :
    ∃ C : MonotoneCircuit (liftedInputLen F m),
      C.WellFormed ∧
      C.size ≤ 2 * m * π.size * m ^ π.width + 1 ∧
      SeparatesGKRS F m C.eval ∧
      (∀ u, gkrsYesSet F m u → C.eval u = true) ∧
      (∀ v, gkrsNoSet F m v → C.eval v = false) := by
  have hpos : 0 < liftedInputLen F m := liftedInputLen_pos hU hm
  have hlen_pos : 0 < π.steps.length := List.length_pos_iff_ne_nil.mpr π.nonempty
  let st := dagResLiftLoop hm hpos π π.steps.length (Nat.le_refl _)
  have hlast_lt : π.steps.length - 1 < π.steps.length := by omega
  have hlast_nil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
    have h := π.last_nil
    rwa [List.getLast_eq_getElem] at h
  let β0 : Fin (clauseVarList (π.steps[π.steps.length - 1]'hlast_lt).clause).length → Fin m :=
    fun r => ⟨0, hm⟩
  let rootIdx := st.idxOf (π.steps.length - 1) hlast_lt hlast_lt β0
  have hroot_lt : rootIdx < st.dag.nodes.length := st.idx_lt _ hlast_lt hlast_lt β0
  let Dfin := st.dag.pushInternal (Rect.univ (XDom N m) (YDom N m)) rootIdx rootIdx
    hroot_lt hroot_lt fun x y _ => by
      left
      apply st.idx_cov _ hlast_lt hlast_lt β0 x y
      refine (clauseRect_mem_iff _ β0 x y).mpr ⟨fun r => ?_, ?_⟩
      · exfalso
        have hlen0 : (clauseVarList (π.steps[π.steps.length - 1]'hlast_lt).clause).length = 0 := by
          rw [hlast_nil]; rfl
        have hr := r.isLt
        omega
      · rw [hlast_nil]; rfl
  have hne : Dfin.nodes ≠ [] := by
    dsimp only [Dfin, RevRectDAG.pushInternal]; simp
  have hroot_univ : ∀ x y, (Dfin.nodes[Dfin.nodes.length - 1]'(by
      have := List.length_pos_iff_ne_nil.mpr hne; omega)).rect.mem x y = true := by
    intro x y
    dsimp only [Dfin, RevRectDAG.pushInternal]
    have hlen_eq : (st.dag.nodes ++ [RectDAGNode.internal (Rect.univ _ _) rootIdx rootIdx]).length - 1 =
        st.dag.nodes.length := by rw [List.length_append, List.length_singleton]; omega
    simp only [hlen_eq]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, RectDAGNode.rect, Rect.mem, Rect.univ,
      Bool.and_self]
  let Drect := Dfin.toRectDAG hne hroot_univ
  have hDrect_sz : Drect.size ≤ 2 * m * π.size * m ^ π.width + 1 := by
    rw [RevRectDAG.toRectDAG_size]
    dsimp only [Dfin, RevRectDAG.pushInternal]
    rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ st.size_le
  -- Pull back `Drect` onto `aliceImg × bobImg` to obtain a `monoSepRel` `RectDAG`
  let Dsep : RectDAG { u : Assignment (liftedInputLen F m) // aliceImg F m u = true }
      { v : Assignment (liftedInputLen F m) // bobImg F m v = true }
      (Fin (liftedInputLen F m)) (monoSepRel (aliceImg F m) (bobImg F m)) :=
    Drect.mapRelation
      (fun u => decodeAliceImg F hm u.1)
      (fun v => decodeBobImg F v.1)
      id
      fun u v q hrel => by
        dsimp only [gkrsCoordRel] at hrel
        rw [aliceEnc_decodeAliceImg F hm u.2, bobEnc_decodeBobImg F v.2] at hrel
        exact hrel
  let C := rectDAG_to_monotoneCircuit_sep Dsep
  have hspec := rectDAG_to_monotoneCircuit_sep_spec Dsep
  have hCsz : C.size ≤ 2 * m * π.size * m ^ π.width + 1 := by
    calc
      C.size ≤ Dsep.internalCount := hspec.2.1
      _ ≤ Dsep.size := Dsep.internalCount_le_size
      _ = Drect.size := RectDAG.mapRelation_size _ _ _ _ Drect
      _ ≤ 2 * m * π.size * m ^ π.width + 1 := hDrect_sz
  have hsep : SeparatesGKRS F m C.eval :=
    ⟨fun x => hspec.2.2.1 (aliceEnc F m x) (aliceImg_aliceEnc F x),
     fun y => hspec.2.2.2 (bobEnc F m y) (bobImg_bobEnc F y)⟩
  have hprom := separatesGKRS_lifts_to_promise
    (fun _ _ hle hu => MonotoneCircuit.eval_monotone C hle hu) hsep
  exact ⟨C, hspec.1, hCsz, hsep, hprom.1, hprom.2⟩

/-- **GKRS Upper-Bound Compiler 2B (`pls_to_lifted_monotoneCircuit`):**
Combining `cnf_queryRed_to_pls_yields_dagRes` with `dagRes_to_lifted_monotoneCircuit`, any
`PLS^{dt}` reduction `DTReduction qd sd (Search(F)) (iterProblem M)` yields a `DAGResProof F`
of size `≤ (M + 2) * 5 * 2 ^ (2 * qd + sd)` and width `w` compiling to a well-formed
`MonotoneCircuit (liftedInputLen F m)` of size `≤ 2 * m * π.size * m ^ w + 1` separating
`gkrsYesSet F m` from `gkrsNoSet F m`. -/
theorem pls_to_lifted_monotoneCircuit {N m qd sd M : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (hm : 1 ≤ m) (r : DTReduction qd sd (cnfSearchProb F hU) (iterProblem M)) :
    ∃ (π : DAGResProof F) (C : MonotoneCircuit (liftedInputLen F m)),
      π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd) ∧
      C.WellFormed ∧
      C.size ≤ 2 * m * π.size * m ^ π.width + 1 ∧
      SeparatesGKRS F m C.eval ∧
      (∀ u, gkrsYesSet F m u → C.eval u = true) ∧
      (∀ v, gkrsNoSet F m v → C.eval v = false) := by
  obtain ⟨π, hπsz⟩ := (pls_dt_iff_dagRes hU).2 r
  obtain ⟨C, hWF, hCsz, hsep, hY, hN⟩ := dagRes_to_lifted_monotoneCircuit hU hm π
  exact ⟨π, C, hπsz, hWF, hCsz, hsep, hY, hN⟩

/-! ## Section 4: Upper-Bound Compiler 3 — `CP` (Cutting Planes) ⇒ `MonotoneRealCircuit` (`mRealP`) -/

/-- Variable encoding `(v : Fin N, j : Fin m) ↦ v.val * m + j.val : Fin (N * m)`. -/
def pairIdx {N m : Nat} (v : Fin N) (j : Fin m) : Fin (N * m) :=
  ⟨v.val * m + j.val, by
    have h1 : (v.val + 1) * m ≤ N * m := Nat.mul_le_mul_right m v.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Alice's `clausesA` for `liftedSplitCNF F m`:
1. For each `v : Fin N`, the clause `⋁_{j : Fin m} p_{v, j}` (total pointer choice);
2. For each lifted coordinate `q = (ci, β)`, the clause `(⋁_r ¬p_{v_r, β r}) ∨ z_q`.
Shared variables `z_q` occur only positively and at most once per clause. -/
def liftedSplitClausesA {N : Nat} (F : CNF N) (m : Nat) :
    CNF (N * m + N * m + liftedInputLen F m) :=
  let nA := N * m
  let nB := N * m
  let nZ := liftedInputLen F m
  let pickClauses := (List.finRange N).map fun v =>
    (List.finRange m).map fun j =>
      Lit.mk (splitVarX nA nB nZ (pairIdx v j)) true
  let encClauses := (List.finRange nZ).map fun q =>
    let coord := getLiftedCoord F m q
    let vs := clauseVarList (F[coord.1.val]'coord.1.isLt)
    let negPs := (List.finRange vs.length).map fun r =>
      Lit.mk (splitVarX nA nB nZ (pairIdx (vs[r.val]'r.isLt) (coord.2 r))) false
    Lit.mk (splitVarZ nA nB nZ q) true :: negPs
  pickClauses ++ encClauses

/-- Bob's `clausesB` for `liftedSplitCNF F m`:
For each lifted coordinate `q = (ci, β)`, the clause `¬z_q ∨ F[ci](y(β))`. -/
def liftedSplitClausesB {N : Nat} (F : CNF N) (m : Nat) :
    CNF (N * m + N * m + liftedInputLen F m) :=
  let nA := N * m
  let nB := N * m
  let nZ := liftedInputLen F m
  (List.finRange nZ).map fun q =>
    let coord := getLiftedCoord F m q
    let c := F[coord.1.val]'coord.1.isLt
    let vs := clauseVarList c
    let body := c.filterMap fun lt =>
      match idxOfVar vs lt.var with
      | some r => some (Lit.mk (splitVarY nA nB nZ (pairIdx lt.var (coord.2 r))) lt.sign)
      | none => none
    Lit.mk (splitVarZ nA nB nZ q) false :: body

/-- **Lifted Split CNF (`liftedSplitCNF F m`):**
Canonical `SplitCNF (N * m) (N * m) (liftedInputLen F m)` for `Gen(F, m)` whose shared
variables `z` occur only positively and at most once per `A`-clause. -/
def liftedSplitCNF {N : Nat} (F : CNF N) (m : Nat) :
    SplitCNF (N * m) (N * m) (liftedInputLen F m) where
  clausesA := liftedSplitClausesA F m
  clausesB := liftedSplitClausesB F m
  onlyXZ c hc := by
    unfold liftedSplitClausesA at hc
    rw [List.mem_append] at hc
    rcases hc with h1 | h2
    · rw [List.mem_map] at h1
      obtain ⟨v, _, rfl⟩ := h1
      refine List.all_eq_true.mpr fun l hl => ?_
      rw [List.mem_map] at hl
      obtain ⟨j, _, rfl⟩ := hl
      have hlt := (pairIdx v j).isLt
      simp only [isVarY, splitVarX, Bool.not_eq_true', Bool.and_eq_false_iff]
      left; exact decide_eq_false (by omega)
    · rw [List.mem_map] at h2
      obtain ⟨q, _, rfl⟩ := h2
      refine List.all_eq_true.mpr fun l hl => ?_
      rcases List.mem_cons.mp hl with rfl | hl'
      · dsimp only
        simp only [isVarY, splitVarZ, Bool.not_eq_true', Bool.and_eq_false_iff]
        right; exact decide_eq_false (by omega)
      · rw [List.mem_map] at hl'
        obtain ⟨r, _, rfl⟩ := hl'
        let vs := clauseVarList (F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt)
        have hlt := (pairIdx (vs[r.val]'r.isLt) ((getLiftedCoord F m q).2 r)).isLt
        dsimp only
        simp only [isVarY, splitVarX, Bool.not_eq_true', Bool.and_eq_false_iff]
        left; exact decide_eq_false (by omega)
  onlyYZ c hc := by
    unfold liftedSplitClausesB at hc
    rw [List.mem_map] at hc
    obtain ⟨q, _, rfl⟩ := hc
    refine List.all_eq_true.mpr fun l hl => ?_
    rcases List.mem_cons.mp hl with rfl | hl'
    · dsimp only
      simp only [isVarX, splitVarZ, Bool.not_eq_true']
      exact decide_eq_false (by omega)
    · rw [List.mem_filterMap] at hl'
      obtain ⟨lt, _, hsome⟩ := hl'
      cases hidx : idxOfVar (clauseVarList (F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt)) lt.var with
      | none => rw [hidx] at hsome; cases hsome
      | some r =>
          rw [hidx] at hsome
          have hl_eq := Option.some.inj hsome
          subst hl_eq
          dsimp only
          simp only [isVarX, splitVarY, Bool.not_eq_true']
          exact decide_eq_false (by omega)

/-- Shared variables `z` appear only positively in `(liftedSplitCNF F m).clausesA`. -/
theorem liftedSplitCNF_zPosOnlyInA {N : Nat} (F : CNF N) (m : Nat) :
    (liftedSplitCNF F m).zPosOnlyInA := by
  intro c hc l hl hZ
  dsimp only [liftedSplitCNF, liftedSplitClausesA] at hc
  rw [List.mem_append] at hc
  rcases hc with h1 | h2
  · rw [List.mem_map] at h1
    obtain ⟨v, _, rfl⟩ := h1
    rw [List.mem_map] at hl
    obtain ⟨j, _, rfl⟩ := hl
    dsimp only [isVarZ, splitVarX] at hZ
    have hZ' : N * m + N * m ≤ (pairIdx v j).val := of_decide_eq_true hZ
    have hlt := (pairIdx v j).isLt; omega
  · rw [List.mem_map] at h2
    obtain ⟨q, _, rfl⟩ := h2
    rcases List.mem_cons.mp hl with rfl | hl'
    · rfl
    · rw [List.mem_map] at hl'
      obtain ⟨r, _, rfl⟩ := hl'
      dsimp only [isVarZ, splitVarX] at hZ
      have hZ' : N * m + N * m ≤ _ := of_decide_eq_true hZ
      let vs := clauseVarList (F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt)
      have hlt := (pairIdx (vs[r.val]'r.isLt) ((getLiftedCoord F m q).2 r)).isLt
      omega

/-- Helper: a clause with no `z`-variables has `zVarsOfClause c = []`. -/
theorem zVarsOfClause_eq_nil_of_lt {nA nB nZ : Nat} :
    ∀ c : Clause (nA + nB + nZ), (∀ l ∈ c, l.var.val < nA + nB) →
      zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c = []
  | [], _ => rfl
  | l :: ls, hall => by
      have hl : ¬ (nA + nB ≤ l.var.val) := Nat.not_le_of_lt (hall l List.mem_cons_self)
      unfold zVarsOfClause
      simp only [hl, ↓reduceDIte]
      exact zVarsOfClause_eq_nil_of_lt ls (fun l' hl' => hall l' (List.mem_cons_of_mem l hl'))

/-- Every `A`-clause of `liftedSplitCNF F m` has at most `1` shared `z`-literal. -/
theorem liftedSplitCNF_maxZLiterals_le_one {N : Nat} (F : CNF N) (m : Nat) :
    maxZLiterals (liftedSplitCNF F m).clausesA ≤ 1 := by
  suffices h : ∀ (cs : CNF (N * m + N * m + liftedInputLen F m)) (init : Nat),
      init ≤ 1 →
      (∀ c ∈ cs, (zVarsOfClause (nA := N * m) (nB := N * m) (nZ := liftedInputLen F m) c).length ≤ 1) →
      cs.foldl (fun acc c => max acc
        (zVarsOfClause (nA := N * m) (nB := N * m) (nZ := liftedInputLen F m) c).length) init ≤ 1 by
    apply h _ 0 (Nat.zero_le 1)
    intro c hc
    dsimp only [liftedSplitCNF, liftedSplitClausesA] at hc
    rw [List.mem_append] at hc
    rcases hc with h1 | h2
    · rw [List.mem_map] at h1
      obtain ⟨v, _, rfl⟩ := h1
      rw [zVarsOfClause_eq_nil_of_lt]
      · simp
      · intro l hl
        rw [List.mem_map] at hl
        obtain ⟨j, _, rfl⟩ := hl
        have := (pairIdx v j).isLt
        simp only [splitVarX]; omega
    · rw [List.mem_map] at h2
      obtain ⟨q, _, rfl⟩ := h2
      unfold zVarsOfClause
      have hge : N * m + N * m ≤ (splitVarZ (N * m) (N * m) (liftedInputLen F m) q).val :=
        Nat.le_add_right _ _
      simp only [hge, ↓reduceDIte, List.length_cons]
      rw [zVarsOfClause_eq_nil_of_lt]
      · simp
      · intro l hl
        rw [List.mem_map] at hl
        obtain ⟨r, _, rfl⟩ := hl
        let vs := clauseVarList (F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt)
        have hlt := (pairIdx (vs[r.val]'r.isLt) ((getLiftedCoord F m q).2 r)).isLt
        dsimp only [splitVarX]; omega
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons c cs ih =>
      intro init hi hall
      apply ih (max init (zVarsOfClause c).length)
      · exact Nat.max_le.mpr ⟨hi, hall c List.mem_cons_self⟩
      · exact fun d hd => hall d (List.mem_cons_of_mem c hd)

/-- One-hot encoding of Alice's pointer tuple `x : XDom N m` as `Assignment (N * m)`. -/
def encodeAliceOneHot {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) : Assignment (N * m) :=
  fun idx => decide (x ⟨idx.val / m, Nat.div_lt_of_lt_mul (calc
    idx.val < N * m := idx.isLt
    _ = m * N := Nat.mul_comm N m)⟩ =
    ⟨idx.val % m, Nat.mod_lt _ hm⟩)

/-- `encodeAliceOneHot` evaluated at `pairIdx v j` equals `decide (x v = j)`. -/
theorem encodeAliceOneHot_pairIdx {N m : Nat} (hm : 1 ≤ m) (x : XDom N m)
    (v : Fin N) (j : Fin m) :
    encodeAliceOneHot hm x (pairIdx v j) = decide (x v = j) := by
  unfold encodeAliceOneHot pairIdx
  have hdiv : (v.val * m + j.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (v.val * m + j.val) % m = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have h1 : ∀ hlt, (⟨(v.val * m + j.val) / m, hlt⟩ : Fin N) = v := fun _ => Fin.ext hdiv
  have h2 : ∀ hlt, (⟨(v.val * m + j.val) % m, hlt⟩ : Fin m) = j := fun _ => Fin.ext hmod
  simp only [h1, h2]

/-- Flattened encoding of Bob's table `y : YDom N m` as `Assignment (N * m)`. -/
def encodeBobTable {N m : Nat} (hm : 1 ≤ m) (y : YDom N m) : Assignment (N * m) :=
  fun idx => y ⟨idx.val / m, Nat.div_lt_of_lt_mul (calc
    idx.val < N * m := idx.isLt
    _ = m * N := Nat.mul_comm N m)⟩
    ⟨idx.val % m, Nat.mod_lt _ hm⟩

/-- `encodeBobTable` evaluated at `pairIdx v j` equals `y v j`. -/
theorem encodeBobTable_pairIdx {N m : Nat} (hm : 1 ≤ m) (y : YDom N m)
    (v : Fin N) (j : Fin m) :
    encodeBobTable hm y (pairIdx v j) = y v j := by
  unfold encodeBobTable pairIdx
  have hdiv : (v.val * m + j.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (v.val * m + j.val) % m = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have h1 : ∀ hlt, (⟨(v.val * m + j.val) / m, hlt⟩ : Fin N) = v := fun _ => Fin.ext hdiv
  have h2 : ∀ hlt, (⟨(v.val * m + j.val) % m, hlt⟩ : Fin m) = j := fun _ => Fin.ext hmod
  simp only [h1, h2]

/-- Every `u` in `gkrsYesSet F m` satisfies `∃ a, (liftedSplitCNF F m).evalA a u = true`. -/
theorem liftedSplitCNF_evalA_of_yesSet {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    {u : Assignment (liftedInputLen F m)} (hY : gkrsYesSet F m u) :
    ∃ a : Assignment (N * m), (liftedSplitCNF F m).evalA a u = true := by
  obtain ⟨x, hle⟩ := hY
  refine ⟨encodeAliceOneHot hm x, ?_⟩
  unfold SplitCNF.evalA
  dsimp only [liftedSplitCNF, liftedSplitClausesA]
  rw [CNF.eval, List.all_eq_true]
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with h1 | h2
  · rw [List.mem_map] at h1
    obtain ⟨v, _, rfl⟩ := h1
    rw [Clause.eval, List.any_eq_true]
    refine ⟨Lit.mk (splitVarX (N * m) (N * m) (liftedInputLen F m) (pairIdx v (x v))) true,
      List.mem_map.mpr ⟨x v, List.mem_finRange _, rfl⟩, ?_⟩
    simp [Lit.eval, encodeAliceOneHot_pairIdx]
  · rw [List.mem_map] at h2
    obtain ⟨q, _, rfl⟩ := h2
    rw [Clause.eval, List.any_eq_true]
    by_cases hA : aliceEnc F m x q = true
    · refine ⟨Lit.mk (splitVarZ (N * m) (N * m) (liftedInputLen F m) q) true,
        List.mem_cons_self, ?_⟩
      simp [Lit.eval, hle q hA]
    · unfold aliceEnc at hA
      set coord := getLiftedCoord F m q
      set vs := clauseVarList (F[coord.1.val]'coord.1.isLt)
      have hnot := mt List.all_eq_true.mpr hA
      push Not at hnot
      obtain ⟨r, hr, hne⟩ := hnot
      have hne' : x (vs[r.val]'r.isLt) ≠ coord.2 r := by
        intro hEq; exact hne (beq_iff_eq.mpr hEq)
      refine ⟨Lit.mk (splitVarX (N * m) (N * m) (liftedInputLen F m)
          (pairIdx (vs[r.val]'r.isLt) (coord.2 r))) false,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩), ?_⟩
      simp [Lit.eval, encodeAliceOneHot_pairIdx, hne']

/-- Every `v` in `gkrsNoSet F m` satisfies `∃ b, (liftedSplitCNF F m).evalB b v = true`. -/
theorem liftedSplitCNF_evalB_of_noSet {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    {v : Assignment (liftedInputLen F m)} (hN : gkrsNoSet F m v) :
    ∃ b : Assignment (N * m), (liftedSplitCNF F m).evalB b v = true := by
  obtain ⟨y, hle⟩ := hN
  refine ⟨encodeBobTable hm y, ?_⟩
  unfold SplitCNF.evalB
  dsimp only [liftedSplitCNF, liftedSplitClausesB]
  rw [CNF.eval, List.all_eq_true]
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨q, _, rfl⟩ := hc
  rw [Clause.eval, List.any_eq_true]
  cases hvq : v q with
  | false =>
      refine ⟨Lit.mk (splitVarZ (N * m) (N * m) (liftedInputLen F m) q) false,
        List.mem_cons_self, ?_⟩
      simp [Lit.eval, hvq]
  | true =>
      have hBq : bobEnc F m y q = true := hle q hvq
      unfold bobEnc at hBq
      rw [Clause.eval, List.any_eq_true] at hBq
      obtain ⟨lt, hlt_mem, hlt_eval⟩ := hBq
      set coord := getLiftedCoord F m q
      set cl := F[coord.1.val]'coord.1.isLt
      set vs := clauseVarList cl
      obtain ⟨r, hr_eq, hr_var⟩ := idxOfVar_of_mem (mem_clauseVarList_of_mem hlt_mem)
      have hfilt : Lit.mk (splitVarY (N * m) (N * m) (liftedInputLen F m)
          (pairIdx lt.var (coord.2 r))) lt.sign ∈
          cl.filterMap (fun lt' => match idxOfVar vs lt'.var with
            | some r' => some (Lit.mk (splitVarY (N * m) (N * m) (liftedInputLen F m)
                (pairIdx lt'.var (coord.2 r'))) lt'.sign)
            | none => none) :=
        List.mem_filterMap.mpr ⟨lt, hlt_mem, by rw [hr_eq]⟩
      refine ⟨Lit.mk (splitVarY (N * m) (N * m) (liftedInputLen F m)
          (pairIdx lt.var (coord.2 r))) lt.sign,
        List.mem_cons_of_mem _ hfilt, ?_⟩
      simp only [Lit.eval, splitAssign_varY, encodeBobTable_pairIdx]
      dsimp only [Lit.eval] at hlt_eval
      rw [hr_eq] at hlt_eval
      exact hlt_eval

/-- **GKRS Upper-Bound Compiler 3 (`cp_to_lifted_monotoneRealCircuit`):**
Any Cutting Planes refutation `π : CPProof (liftedSplitCNF F m).toCNF` (`1 ≤ m`) compiles via
Pudlák's monotone real interpolation into a well-formed `MonotoneRealCircuit (liftedInputLen F m)`
of size `≤ π.size + 1` separating `gkrsYesSet F m` from `gkrsNoSet F m` (`SeparatesGKRSReal F m`). -/
theorem cp_to_lifted_monotoneRealCircuit {N m : Nat} (F : CNF N) (hm : 1 ≤ m)
    (π : CPProof (liftedSplitCNF F m).toCNF) :
    ∃ C : MonotoneRealCircuit (liftedInputLen F m),
      C.WellFormed ∧
      C.size ≤ π.size + 1 ∧
      SeparatesGKRSReal F m C := by
  have hinterp := cp_extracts_monotone_real_interpolant (liftedSplitCNF F m)
    (liftedSplitCNF_zPosOnlyInA F m) π
  obtain ⟨hWF, hsz, hsep⟩ := hinterp
  have hmax1 : max 1 (maxZLiterals (liftedSplitCNF F m).clausesA) = 1 := by
    have := liftedSplitCNF_maxZLiterals_le_one F m
    omega
  rw [hmax1, Nat.one_mul] at hsz
  refine ⟨extractCPRealInterpolant (liftedSplitCNF F m) π, hWF, hsz, ?_, ?_⟩
  · intro u hY
    exact hsep.1 u (liftedSplitCNF_evalA_of_yesSet F hm hY)
  · intro v hN
    exact hsep.2 v (liftedSplitCNF_evalB_of_noSet F hm hN)

/-- **Master GKRS Proof-to-Monotone-Model Compiler (`gkrs_proof_to_monotone_model`):**
Packages all three upper-bound compilers for any unsatisfiable CNF `F : CNF N` (`1 ≤ m`):
1. `TreeRes` depth `d` ⇒ `MonoFormula` of depth `≤ d * (Nat.log 2 m + 2)` and leaf size
   `≤ 2 ^ (d * (Nat.log 2 m + 2))` separating `gkrsYesSet F m` from `gkrsNoSet F m`;
2. `DAGRes` size `S`, width `w` (or `PLS^{dt}` reduction) ⇒ well-formed `MonotoneCircuit` of
   size `≤ 2 * m * S * m ^ w + 1` separating `gkrsYesSet F m` from `gkrsNoSet F m`;
3. `CP` refutation of `liftedSplitCNF F m` of size `S` ⇒ well-formed `MonotoneRealCircuit`
   of size `≤ S + 1` separating `gkrsYesSet F m` from `gkrsNoSet F m`. -/
theorem gkrs_proof_to_monotone_model {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable) (hm : 1 ≤ m) :
    (∀ p : TreeResProof F,
      ∃ φ : MonoFormula (liftedInputLen F m),
        φ.depth ≤ treeResDepth p.tree * (Nat.log 2 m + 2) ∧
        monoLeafSize φ ≤ 2 ^ (treeResDepth p.tree * (Nat.log 2 m + 2)) ∧
        SeparatesGKRS F m φ.eval) ∧
    (∀ π : DAGResProof F,
      ∃ C : MonotoneCircuit (liftedInputLen F m),
        C.WellFormed ∧
        C.size ≤ 2 * m * π.size * m ^ π.width + 1 ∧
        SeparatesGKRS F m C.eval) ∧
    (∀ π : CPProof (liftedSplitCNF F m).toCNF,
      ∃ C : MonotoneRealCircuit (liftedInputLen F m),
        C.WellFormed ∧
        C.size ≤ π.size + 1 ∧
        SeparatesGKRSReal F m C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨φ, h1, h2, h3, _, _⟩ := treeRes_to_lifted_monoFormula hU hm p
    exact ⟨φ, h1, h2, h3⟩
  · intro π
    obtain ⟨C, h1, h2, h3, _, _⟩ := dagRes_to_lifted_monotoneCircuit hU hm π
    exact ⟨C, h1, h2, h3⟩
  · intro π
    exact cp_to_lifted_monotoneRealCircuit F hm π

/-! ## Section 5: Lower-Bound Transfer via Query-to-Communication Lifting -/

/-- **GPW Lifting from Query-`TFNP` Depth to Monotone Formula Depth (`gkrs_gpw_formula_depth_lb`):**
For any unsatisfiable `F : CNF N` (`1 ≤ N`, `256 * N ≤ M`), if `Search(F)` requires decision-tree
depth `> d` (equivalently every `TreeResProof F` has depth `> d`), then every `MonoFormula`
`φ` satisfying `SeparatesGKRS F (M ^ 5) φ.eval` (in particular any `MonoFormula` computing
`gkrsGenFn F (M ^ 5)`) satisfies:
- `(d + 1) * Nat.log 2 M ≤ 2 * φ.depth`,
- `(d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * φ.depth`, and
- `(d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5)` (via Spira balancing). -/
theorem gkrs_gpw_formula_depth_lb {N M d : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (hN : 1 ≤ N) (hM : 256 * N ≤ M)
    (hdt_lb : ¬ SolvesDT d (cnfSearchProb F hU))
    (φ : MonoFormula (liftedInputLen F (M ^ 5)))
    (hsep : SeparatesGKRS F (M ^ 5) φ.eval) :
    (d + 1) * Nat.log 2 M ≤ 2 * φ.depth ∧
    (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * φ.depth ∧
    (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5) := by
  have hm1 : 1 ≤ M ^ 5 := Nat.pow_pos (by omega)
  have hpos : 0 < liftedInputLen F (M ^ 5) := liftedInputLen_pos hU hm1
  -- Helper proving the depth bound for any separating formula `ψ`
  have hdepth_of : ∀ ψ : MonoFormula (liftedInputLen F (M ^ 5)),
      SeparatesGKRS F (M ^ 5) ψ.eval →
      (d + 1) * Nat.log 2 M ≤ 2 * ψ.depth ∧
      (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * ψ.depth := by
    intro ψ hsepψ
    let πKW := monoFormulaToKW hpos ψ
    have hsolKW : πKW.SolvesMonoKW ψ.eval := fun x y hx hy =>
      monoFormulaToKW_solves hpos ψ x y hx hy
    let πCC := kwProtocol_to_liftedSearch_detComm F πKW
    have hcost : πCC.ccCost = ψ.depth := by
      rw [kwProtocol_to_liftedSearch_detComm_cost, monoFormulaToKW_depth]
    have hsolCC : πCC.SolvesRel (liftedClauseIdxRel F (M ^ 5)) :=
      kwProtocol_to_liftedSearch_detComm_solves hsepψ hsolKW
    obtain ⟨T, hTsol, hmulM, hmul5⟩ :=
      gpw_deterministic_query_to_comm_lifting hN hM πCC hsolCC
    have hdt_ge : d + 1 ≤ dtDepth T := by
      by_contra hlt
      have hle : dtDepth T ≤ d := by omega
      apply hdt_lb
      exact ⟨T, (dtDepth_le_iff_depthLe T d).mp hle, hTsol⟩
    rw [hcost] at hmulM hmul5
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hdt_ge) hmulM,
      Nat.le_trans (Nat.mul_le_mul_right _ hdt_ge) hmul5⟩
  obtain ⟨h1, h2⟩ := hdepth_of φ hsep
  obtain ⟨ψ, hevψ, hdepψ⟩ := mono_spira_balance φ
  have hsepψ : SeparatesGKRS F (M ^ 5) ψ.eval :=
    ⟨fun x => by rw [hevψ]; exact hsep.1 x,
     fun y => by rw [hevψ]; exact hsep.2 y⟩
  have h3 := (hdepth_of ψ hsepψ).2
  exact ⟨h1, h2, Nat.le_trans h3 (Nat.mul_le_mul_left 12 hdepψ)⟩

/-- Corollary: `TreeRes` depth lower bound transfers directly to monotone formula depth and
leaf-size lower bounds for `gkrsGenFn F (M ^ 5)`. -/
theorem gkrs_treeRes_depth_lb_to_monoFormula {N M d : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (hN : 1 ≤ N) (hM : 256 * N ≤ M)
    (htr_lb : ∀ p : TreeResProof F, d < treeResDepth p.tree)
    (φ : MonoFormula (liftedInputLen F (M ^ 5)))
    (hcomp : ∀ u, φ.eval u = gkrsGenFn F (M ^ 5) u) :
    (d + 1) * Nat.log 2 M ≤ 2 * φ.depth ∧
    (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * φ.depth ∧
    (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5) := by
  have hdt_lb : ¬ SolvesDT d (cnfSearchProb F hU) := by
    intro hsol
    obtain ⟨p, hp⟩ := (fp_dt_iff_treeRes_depth hU).mp hsol
    have := htr_lb p
    omega
  have hsep : SeparatesGKRS F (M ^ 5) φ.eval :=
    ⟨fun x => by rw [hcomp]; exact liftedMonotoneFn_aliceEnc F x,
     fun y => by rw [hcomp]; exact liftedMonotoneFn_bobEnc_false hU y⟩
  exact gkrs_gpw_formula_depth_lb hU hN hM hdt_lb φ hsep

/-- **Lower-Bound Transfer from `NS_{𝔽_p}` Degree (`PPA_p^{dt}`) to Monotone Formula Depth:**
Because `SolvesDT d (Search(F))` induces a `TreeResProof` of depth `≤ d` and a `0`-query
reduction to `modPCountProblem p 0 hp` (giving `NS_{𝔽_p}` degree `≤ d + cnfMaxWidth F + 2`),
any `NS_{𝔽_p}` degree lower bound `> d + cnfMaxWidth F + 2` lifts via GPW directly to monotone
formula depth and leaf-size lower bounds for `gkrsGenFn F (M ^ 5)`. -/
theorem gkrs_ns_degree_lb_to_monoFormula {p N M d : Nat} (hp : 2 ≤ p) {F : CNF N}
    (hU : F.Unsatisfiable) (hN : 1 ≤ N) (hM : 256 * N ≤ M)
    (hns_lb : ∀ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F),
      d + cnfMaxWidth F + 2 < π.degree)
    (φ : MonoFormula (liftedInputLen F (M ^ 5)))
    (hsep : SeparatesGKRS F (M ^ 5) φ.eval) :
    (d + 1) * Nat.log 2 M ≤ 2 * φ.depth ∧
    (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * φ.depth ∧
    (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5) := by
  have hdt_lb : ¬ SolvesDT d (cnfSearchProb F hU) := by
    intro hsol
    let a0 : (modPCountProblem p 0 hp).Ans := fun _ => ⟨0, by omega⟩
    obtain ⟨r⟩ := solvesDT_reduces_to_target (T := modPCountProblem p 0 hp) a0 hsol
    obtain ⟨π, hdeg⟩ := (ppa_p_dt_iff_ns_degree hp hU).1 r
    have hlb := hns_lb π
    omega
  exact gkrs_gpw_formula_depth_lb hU hN hM hdt_lb φ hsep

/-- **Master GKRS Lower-Bound Lifting Transfer Theorem (`gkrs_lifting_to_monotone_lb`):**
Unifies all three query-to-monotone lifting transfers on `gkrsGenFn F (M ^ 5)`:
1. Decision-tree / `TreeRes` depth LB `> d` ⇒ `MonoFormula` depth `Ω(d log M)` and Spira
   leaf-size lower bound;
2. `NS_{𝔽_p}` degree LB `> d + cnfMaxWidth F + 2` ⇒ `MonoFormula` depth `Ω(d log M)` and Spira
   leaf-size lower bound;
3. `DAGRes` width LB `> 3 * d` (e.g., from `PLS^{dt}` lower bounds) ⇒ `MonotoneCircuit`
   exponential size lower bound `M ^ d < 4 * (3 * C.size + 1)` and
   `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`. -/
theorem gkrs_lifting_to_monotone_lb {N M d : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M) :
    ((¬ SolvesDT d (cnfSearchProb F hU)) →
      ∀ φ : MonoFormula (liftedInputLen F (M ^ 5)),
        SeparatesGKRS F (M ^ 5) φ.eval →
        (d + 1) * Nat.log 2 M ≤ 2 * φ.depth ∧
        (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * φ.depth ∧
        (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5)) ∧
    (∀ {p : Nat}, 2 ≤ p →
      (∀ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F), d + cnfMaxWidth F + 2 < π.degree) →
      ∀ φ : MonoFormula (liftedInputLen F (M ^ 5)),
        SeparatesGKRS F (M ^ 5) φ.eval →
        (d + 1) * Nat.log 2 M ≤ 2 * φ.depth ∧
        (d + 1) * Nat.log 2 (M ^ 5) ≤ 12 * (4 * Nat.log2 (monoLeafSize φ) + 5)) ∧
    ((∀ π : DAGResProof F, 3 * d < π.width) →
      ∀ C : MonotoneCircuit (liftedInputLen F (M ^ 5)),
        C.WellFormed → (∀ u, C.eval u = gkrsGenFn F (M ^ 5) u) →
        M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)) := by
  have hM256 : 256 * N ≤ M := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hdt φ hsep
    exact gkrs_gpw_formula_depth_lb hU hN hM256 hdt φ hsep
  · intro p hp hns φ hsep
    have h := gkrs_ns_degree_lb_to_monoFormula hp hU hN hM256 hns φ hsep
    exact ⟨h.1, h.2.2⟩
  · intro hw C hWF hcomp
    exact monotoneCircuit_exp_lb_from_res_width hN hd1 hdN hM hU hw C hWF hcomp

end PNP.GKRSMonotoneCircuitFromTFNP
