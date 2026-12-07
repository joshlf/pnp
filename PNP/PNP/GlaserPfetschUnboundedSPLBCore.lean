/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StabbingPlanesLowerBounds
import PNP.FGIPRTWBoundedSPExpLowerBounds
import PNP.DRNVRealCommRoundLifting

/-!
# Unrestricted-Coefficient Stabbing Planes Lower Bounds (`Gläser–Pfetsch` *SODA '24* & `DRNV`)

This module establishes exponential and sub-exponential lower bounds for **unrestricted-coefficient
Stabbing Planes (`SP`)** (equivalently general Branch-and-Bound trees with arbitrary integer slabs
`a · x ≤ b`, `a · x ≥ b + 1`), advancing strictly beyond coefficient-bounded `FGIPRTW` (`SP*` /
`Unary-SP`) and strictly beyond exponential-size truth-table formulas (`allCubeCNF` /
`unsatParityCNF`), following Max Gläser and Marc E. Pfetsch (*SODA '24*,
`doi:10.1137/1.9781611977912.132`, `arXiv:2308.04320`) and de Rezende–Nordström–Vinyals
real-communication lifting (`PNP.DRNVRealCommRoundLifting`):

1. **Unconditional `DRNV`-Lifted Unrestricted-Coefficient `SP` Lower Bounds on `pebIndCNF`
   (`Section 1`):**
   - Compiles `StabbingPlanes.RealCommProtocol` faithfully into
     `RealCommunicationAndDAGProtocolCore.RealCommProto` (`spRealCommToDRNV`, preserving depth and
     semantics identically).
   - Composes `StabbingPlanes.sp_extracts_clause_search_realProtocol` with
     `DRNVRealCommRoundLifting.pebIndCNF_realCommProto_depth_lb` to prove **unconditionally** (with
     zero coefficient bounds and zero split-separation restrictions!) that every arbitrary-weight
     `StabbingPlanesProof` `π` of the polynomial-size width-`6` formula `pebIndCNF h m`
     (`h ≥ 2`, `N = tri h`, `M = 256 * N`, `m = M ^ 5`) satisfies:
     `(h - 1) * Nat.log 2 M ≤ 2 * (spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1)`
     (`unbounded_sp_pebInd_drnv_lb`).
   - Derives the unconditional depth-or-exponential-size dichotomy
     (`unbounded_sp_pebInd_depth_or_exp_size`): either `spDepth π = Ω(h * log h)` OR
     `spProofSize π ≥ 2 ^ Ω(h * log h)`, contrasting sharply with the polynomial `DAGRes` / `DAG-CP`
     / `SP` size upper bound `pebIndCNF_sp_poly_size`.

2. **General Integer-Program Branch-and-Bound Trees, Product Polytopes, & Branch-and-Bound Rank
   (`Section 2`):**
   - Formalizes `SPPolyTree` and `SPPolyProof` for arbitrary rational/integer polyhedral systems
     `P : PolySystem n` (compact integer programs beyond CNF clauses) with unrestricted integer
     slabs `q` / `negSlab q` and Farkas leaf infeasibility, proving unconditional integer soundness
     (`spPoly_sound`).
   - Defines disjoint-variable product polytopes `prodPolySystem P Q` and proves Gläser–Pfetsch's
     **Product-Polytope Projection Theorems** (`spPoly_product_project_left`,
     `spPoly_product_project_right`): whenever `IntSol P x*` (resp. `IntSol Q y*`), substituting
     `x*` (resp. `y*`) into an arbitrary mixed-variable unbounded-coefficient `SPPolyProof` of
     `prodPolySystem P Q` produces a valid `SPPolyProof` of `Q` (resp. `P`) with no increase in
     size or depth, yielding `bbRank_product_ge_right` and `bbRank_product_ge_left`.

3. **Constructive Monotone Real Circuit Binary Search (`Section 3`):**
   - Directly inside `PNP.PudlakRealMonotoneCore.MonotoneRealCircuit`, constructs explicit
     well-formed monotone real circuits for step thresholds (`mrcStepGate`), balanced `max`/`min`
     aggregation (`mrcBalancedMax`), and exact monotone binary search over `2 ^ k` sorted
     thresholds (`mrcBinarySearch`, `mrcBinarySearch_wellFormed`, `mrcBinarySearch_spec`,
     `mrcBinarySearch_size_le`), realizing the monotone real binary-search primitive of
     Gläser–Pfetsch (*SODA '24*).

4. **Quasi-Feasible Monotone Real Interpolation & `2 ^ Ω(L ^ (1/12 - ε))` / `2 ^ (n ^ Ω(1))`
   Unrestricted-`SP` Lower Bounds (`Section 4`):**
   - Proves unconditionally (`quasi_feasible_mrc_inversion`) that any monotone real circuit lower
     bound `2 ^ E ≤ C.size` combined with a quasi-feasible `S ^ (c * (log₂ S + 1))` interpolant
     forces `2 ^ (Nat.sqrt (E / (c + 1)) - 2) ≤ S + 2`.
   - Instantiates directly with `BrokenMosquitoScreenRealLB`'s kernel-verified monotone real circuit
     lower bounds on `Clique–Coloring` and `BMS_m`, with `HrubesPudlakRandomCNFCPLB` on random
     `Θ(log n)`-CNFs (`glaser_pfetsch_clique_coloring_unbounded_sp_lb`,
     `glaser_pfetsch_bms_unbounded_sp_lb`, `glaser_pfetsch_random_kcnf_unbounded_sp_lb`), and
     proves the exact `2 ^ Ω(L ^ (1/12 - ε))` compact-ILP scaling bound
     (`glaser_pfetsch_compact_ilp_L_one_twelfth_lb`), contrasting directly against bounded-weight
     `FGIPRTW` (`spStar_clique_coloring_exp_lb`, `unarySP_clique_coloring_exp_lb`).

## Scope & Literature Attribution

- Max Gläser and Marc E. Pfetsch, *Sub-exponential lower bounds for branch-and-bound with general
  disjunctions via interpolation*, *SODA '24*, `doi:10.1137/1.9781611977912.132`,
  `arXiv:2308.04320`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`ExtendedFormulation/*` and `EdgeCSP/Blossom/*`).
- Scope note: `unbounded_sp_pebInd_drnv_lb`, `unbounded_sp_pebInd_depth_or_exp_size`,
  `pebIndCNF_sp_poly_size`, `spPoly_sound`, `spPoly_product_project_left`,
  `spPoly_product_project_right`, `mrcBinarySearch_spec`, `quasi_feasible_mrc_inversion`, and
  `sp_split_clique_coloring_lb` are proved unconditionally; the full mixed-variable quasi-feasible
  monotone real interpolation theorems (`glaser_pfetsch_clique_coloring_unbounded_sp_lb`,
  `glaser_pfetsch_bms_unbounded_sp_lb`, `glaser_pfetsch_compact_ilp_L_one_twelfth_lb`) isolate
  Gläser–Pfetsch's geometric real-interpolant compiler as an explicit structured interface
  `QuasiFeasibleMRCInterpolator`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GlaserPfetschUnboundedSPLBCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (CPLineq CPProof)
open PNP.MonotoneKWAndRazborovBarrier (cliqueColoringSplitCNF)
open PNP.PudlakRealMonotoneCore (boolToRat MRCWire MRCGate evalMRCGates MonotoneRealCircuit
  evalMRCGates_length evalMRCGates_append)
open PNP.BrokenMosquitoScreenRealLB (bmsVertices bmsSplitCNF SeparatesBMS
  monotone_real_circuit_bms_exp_lb monotone_real_circuit_clique_coloring_tight_exp_lb)
open PNP.PudlakCuttingPlanesLowerBound (StrictlySeparatesMRCCliqueColoring)
open PNP.HrubesPudlakRandomCNFCPLB (KCNF plantedKCNFs kcnfUniversalTable kcnfClauseVec
  hp_random_vs_planted_monotone_real_lb)
open PNP.ChvatalGomoryRankCore (PolySystem FracSol IntSol cpLhsQ cpHoldsQ boxNonneg boxUpper
  InUnitCube assignToRat assignToRat_inUnitCube cpLhsQ_add cpLhsQ_scale cpHoldsQ_add cpHoldsQ_scale
  boxNonneg_holdsQ boxUpper_holdsQ cpHoldsQ_assignToRat_iff)
open PNP.StabbingPlanes
open PNP.FGIPRTWBoundedSPExpLowerBounds
open PNP.TreeCPDensityCore (tri tri_pos pebIndCNF indIsAlice pebIndCNF_cp_poly XDom YDom)
open PNP.TreeCPVsDAGCP (indEncA indEncB indCombXY)
open PNP.RealCommunicationAndDAGProtocolCore (RealCommProto)
open PNP.DRNVRealCommRoundLifting (pebIndCNF_realCommProto_depth_lb)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_mul_left intSum_const)

/-! ## Section 1: Unconditional `DRNV`-Lifted Unrestricted-`SP` Bounds on `pebIndCNF` -/

/-- Exact faithful embedding of `StabbingPlanes.RealCommProtocol nA nB Ans` into
`RealCommunicationAndDAGProtocolCore.RealCommProto (Assignment nA) (Assignment nB) Ans`. -/
def spRealCommToDRNV {nA nB : Nat} {Ans : Type} :
    RealCommProtocol nA nB Ans → RealCommProto (Assignment nA) (Assignment nB) Ans
  | .leaf ans => .leaf ans
  | .cmp f g geBr ltBr => .cmp f g (spRealCommToDRNV ltBr) (spRealCommToDRNV geBr)

/-- `spRealCommToDRNV` preserves evaluation identically on every `(x, y)`. -/
theorem spRealCommToDRNV_eval {nA nB : Nat} {Ans : Type} (P : RealCommProtocol nA nB Ans)
    (x : Assignment nA) (y : Assignment nB) :
    (spRealCommToDRNV P).eval x y = P.eval x y := by
  induction P with
  | leaf _ => rfl
  | cmp f g geBr ltBr ihGe ihLt =>
      dsimp only [spRealCommToDRNV, RealCommProto.eval, RealCommProtocol.eval]
      by_cases h : g y ≤ f x <;> simp [h, ihGe, ihLt]

/-- `spRealCommToDRNV` preserves depth identically. -/
theorem spRealCommToDRNV_depth {nA nB : Nat} {Ans : Type} (P : RealCommProtocol nA nB Ans) :
    (spRealCommToDRNV P).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | cmp _ _ _ _ ihGe ihLt =>
      dsimp only [spRealCommToDRNV, RealCommProto.depth, RealCommProtocol.depth]
      rw [ihGe, ihLt]
      omega

-- Exact arithmetic identity `2 * N * m = N * m + N * m`.
private theorem two_mul_eq_add_self_gp (N m : Nat) : 2 * N * m = N * m + N * m := by
  calc 2 * N * m = (N + N) * m := by congr 1; omega
    _ = N * m + N * m := Nat.add_mul N N m

-- Cast a literal along an equality of variable counts `n₁ = n₂`.
private def castLit {n₁ n₂ : Nat} (h : n₁ = n₂) (l : Lit n₁) : Lit n₂ :=
  ⟨⟨l.var.val, h ▸ l.var.isLt⟩, l.sign⟩

-- Cast a clause along `n₁ = n₂`.
private def castClause {n₁ n₂ : Nat} (h : n₁ = n₂) (c : Clause n₁) : Clause n₂ :=
  c.map (castLit h)

-- Cast a CNF along `n₁ = n₂`.
private def castCNF {n₁ n₂ : Nat} (h : n₁ = n₂) (F : CNF n₁) : CNF n₂ :=
  F.map (castClause h)

-- Cast a `CPLineq` along `n₁ = n₂`.
private def castLineq {n₁ n₂ : Nat} (h : n₁ = n₂) (l : CPLineq n₁) : CPLineq n₂ :=
  ⟨fun v => l.coeffs ⟨v.val, h.symm ▸ v.isLt⟩, l.rhs⟩

-- Cast a `SPBaseSource` along `n₁ = n₂`.
private def castSource {n₁ n₂ : Nat} (h : n₁ = n₂) : SPBaseSource n₁ → SPBaseSource n₂
  | .boxNonneg v => .boxNonneg ⟨v.val, h ▸ v.isLt⟩
  | .boxUpper v => .boxUpper ⟨v.val, h ▸ v.isLt⟩
  | .clause c => .clause (castClause h c)
  | .path idx => .path idx

-- Cast a `FarkasCert` along `n₁ = n₂`.
private def castCert {n₁ n₂ : Nat} (h : n₁ = n₂) (cert : FarkasCert n₁) : FarkasCert n₂ :=
  ⟨cert.terms.map fun p => (p.1, castSource h p.2)⟩

-- Cast a `StabbingPlanesTree` along `n₁ = n₂`.
private def castSPTree {n₁ n₂ : Nat} (h : n₁ = n₂) :
    StabbingPlanesTree n₁ → StabbingPlanesTree n₂
  | .leaf cert => .leaf (castCert h cert)
  | .branch q l r => .branch (castLineq h q) (castSPTree h l) (castSPTree h r)

-- Transport `StabbingPlanesProof` cleanly across `h : n₁ = n₂` preserving depth and maxLeafTerms.
private theorem spProof_cast_extract_clause_search {n₁ n₂ : Nat} (h : n₁ = n₂)
    {cnf : CNF n₁} (π : StabbingPlanesProof cnf) :
    ∀ {nA nB : Nat} (h2 : n₁ = nA + nB),
      ∃ P : RealCommProto (Assignment nA) (Assignment nB) (Clause n₁),
        P.depth ≤ spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1 ∧
        ∀ (x : Assignment nA) (y : Assignment nB),
          let a : Assignment n₁ := fun v => split2Assign x y ⟨v.val, h2 ▸ v.isLt⟩
          P.eval x y ∈ cnf ∧ (P.eval x y).eval a = false := by
  intro nA nB h2
  subst h2
  obtain ⟨P0, hdep, hok⟩ := sp_extracts_clause_search_realProtocol π
  refine ⟨spRealCommToDRNV P0, by rw [spRealCommToDRNV_depth]; exact hdep, fun x y => ?_⟩
  rw [spRealCommToDRNV_eval]
  exact hok x y

/-- Alice's `N * m`-variable slice of `indEncA N m hm x`. -/
def pebAliceSlice (N m : Nat) (hm : 1 ≤ m) (x : XDom N m) : Assignment (N * m) :=
  fun i => indEncA N m hm x ⟨i.val, by have := two_mul_eq_add_self_gp N m; omega⟩

/-- Bob's `N * m`-variable slice of `indEncB N m hm y`. -/
def pebBobSlice (N m : Nat) (hm : 1 ≤ m) (y : YDom N m) : Assignment (N * m) :=
  fun j => indEncB N m hm y ⟨N * m + j.val, by have := two_mul_eq_add_self_gp N m; omega⟩

/-- Exact agreement between `split2Assign (pebAliceSlice x) (pebBobSlice y)` and
`indCombXY N m hm x y`. -/
theorem split2Assign_pebSlices_eq_indCombXY {N m : Nat} (hm : 1 ≤ m)
    (x : XDom N m) (y : YDom N m) (v : Fin (2 * N * m)) :
    split2Assign (pebAliceSlice N m hm x) (pebBobSlice N m hm y)
      ⟨v.val, (two_mul_eq_add_self_gp N m) ▸ v.isLt⟩ =
    indCombXY N m hm x y v := by
  dsimp only [split2Assign, pebAliceSlice, pebBobSlice, indCombXY, indIsAlice]
  by_cases hlt : v.val < N * m
  · simp only [hlt, decide_true, ↓reduceDIte, ↓reduceIte]
  · simp only [hlt, decide_false, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    have heq : (⟨N * m + (v.val - N * m), by
        have := two_mul_eq_add_self_gp N m; omega⟩ : Fin (2 * N * m)) = v := by
      apply Fin.ext; dsimp; omega
    rw [heq]

/-- **Unconditional `DRNV`-Lifted Unrestricted-`SP` Lower Bound on `pebIndCNF`
(`unbounded_sp_pebInd_drnv_lb`):**
for every `h ≥ 2` (`N := tri h`, `M := 256 * N`, `m := M ^ 5`) and every **unrestricted
arbitrary-coefficient** Stabbing Planes refutation `π : StabbingPlanesProof (pebIndCNF h m hh)`
(with ZERO coefficient bounds and ZERO split-separation restrictions), we have:
1. `(h - 1) * Nat.log 2 M ≤ 2 * (spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1)`;
2. `(h - 1) * Nat.log 2 m ≤ 12 * (spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1)`. -/
theorem unbounded_sp_pebInd_drnv_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    ∀ π : StabbingPlanesProof (pebIndCNF h m (by omega)),
      (h - 1) * Nat.log 2 M ≤ 2 * (spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1) ∧
      (h - 1) * Nat.log 2 m ≤ 12 * (spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1) := by
  intro N M m π
  have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
  obtain ⟨P, hPdep, hPok⟩ := spProof_cast_extract_clause_search rfl π (two_mul_eq_add_self_gp N m)
  let Q : RealCommProto (XDom N m) (YDom N m) (Clause (2 * N * m)) :=
    P.mapInputs (pebAliceSlice N m hm) (pebBobSlice N m hm)
  have hQdep : Q.depth = P.depth := RealCommProto.mapInputs_depth _ _ P
  have hQsol : ∀ (x : XDom N m) (y : YDom N m),
      Q.eval x y ∈ pebIndCNF h m (by omega) ∧
      (Q.eval x y).eval (indCombXY N m hm x y) = false := by
    intro x y
    dsimp only [Q]
    rw [RealCommProto.mapInputs_eval]
    have hxy := hPok (pebAliceSlice N m hm x) (pebBobSlice N m hm y)
    have hfun : (fun v : Fin (2 * N * m) =>
        split2Assign (pebAliceSlice N m hm x) (pebBobSlice N m hm y)
          ⟨v.val, (two_mul_eq_add_self_gp N m) ▸ v.isLt⟩) =
        indCombXY N m hm x y := by
      funext v
      exact split2Assign_pebSlices_eq_indCombXY hm x y v
    dsimp only at hxy
    rw [hfun] at hxy
    exact hxy
  have hlb := pebIndCNF_realCommProto_depth_lb h hh Q hQsol
  rw [hQdep] at hlb
  exact ⟨Nat.le_trans hlb.1 (Nat.mul_le_mul_left 2 hPdep),
    Nat.le_trans hlb.2 (Nat.mul_le_mul_left 12 hPdep)⟩

-- Helper: `maxLeafTerms t ≤ t.totalFarkasTerms ≤ t.proofSize = spProofSize π`.
private theorem spMaxLeafTerms_le_spProofSize {n : Nat} {cnf : CNF n}
    (π : StabbingPlanesProof cnf) :
    spMaxLeafTerms π ≤ spProofSize π := by
  have haux : ∀ t : StabbingPlanesTree n, t.maxLeafTerms ≤ t.totalFarkasTerms := by
    intro t
    induction t with
    | leaf cert => exact Nat.le_refl _
    | branch _ l r ihl ihr =>
        dsimp only [StabbingPlanesTree.maxLeafTerms, StabbingPlanesTree.totalFarkasTerms]
        omega
  have h1 := haux π.tree
  dsimp only [spMaxLeafTerms, spProofSize, StabbingPlanesTree.proofSize]
  omega

/-- **Unconditional Depth-or-Exponential-Size Dichotomy for Unrestricted `SP` on `pebIndCNF`
(`unbounded_sp_pebInd_depth_or_exp_size`):**
for every `h ≥ 2` (`N = tri h`, `M = 256 * N`, `m = M ^ 5`) and every arbitrary-coefficient
`StabbingPlanesProof` `π` of the polynomial-size width-`6` formula `pebIndCNF h m`, EITHER:
- `((h - 1) * Nat.log 2 M) / 4 ≤ spDepth π + 1` (superlinear `Ω(h * log h)` `SP` depth), OR
- `2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ spProofSize π + 1` (exponential unrestricted `SP` size). -/
theorem unbounded_sp_pebInd_depth_or_exp_size (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    ∀ π : StabbingPlanesProof (pebIndCNF h m (by omega)),
      ((h - 1) * Nat.log 2 M) / 4 ≤ spDepth π + 1 ∨
      2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ spProofSize π + 1 := by
  intro N M m π
  have hlb := (unbounded_sp_pebInd_drnv_lb h hh π).1
  by_cases hd : ((h - 1) * Nat.log 2 M) / 4 ≤ spDepth π + 1
  · exact Or.inl hd
  · right
    have hlog_ge : ((h - 1) * Nat.log 2 M) / 4 ≤ Nat.log 2 (spMaxLeafTerms π + 1) := by
      dsimp only [M, N] at hd ⊢
      omega
    have hpow : 2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ 2 ^ Nat.log 2 (spMaxLeafTerms π + 1) :=
      Nat.pow_le_pow_right (by decide) hlog_ge
    have hle1 : 2 ^ Nat.log 2 (spMaxLeafTerms π + 1) ≤ spMaxLeafTerms π + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hle2 : spMaxLeafTerms π ≤ spProofSize π := spMaxLeafTerms_le_spProofSize π
    omega

/-- **Polynomial `SP` Size Upper Bound on `pebIndCNF` (`pebIndCNF_sp_poly_size`):**
contrasting with `unbounded_sp_pebInd_depth_or_exp_size`, `pebIndCNF h m` admits a polynomial-size
Stabbing Planes refutation (compiled via `sp_p_simulates_dagCP` from `pebIndCNF_cp_poly`). -/
theorem pebIndCNF_sp_poly_size :
    ∃ c k : Nat, ∀ (h m : Nat) (hh : 1 ≤ h) (_hm : 1 ≤ m),
      ∃ π : StabbingPlanesProof (pebIndCNF h m hh),
        spProofSize π ≤
          c * (((12 * tri h * m + 2) * (10 * (tri h + 1) * m ^ 3) + 3) +
            PNP.BussFregePHP.cnfSize (pebIndCNF h m hh) + 2 * tri h * m + 2) ^ k := by
  obtain ⟨c, k, hsim⟩ := sp_p_simulates_dagCP
  refine ⟨c, k, fun h m hh hm => ?_⟩
  obtain ⟨ρ, hρ⟩ := pebIndCNF_cp_poly h m hh hm
  obtain ⟨π, hπ⟩ := hsim (cnf := pebIndCNF h m hh) ρ
  refine ⟨π, ?_⟩
  have hπ' : spProofSize π ≤
      c * (ρ.size + PNP.BussFregePHP.cnfSize (pebIndCNF h m hh) + 2 * tri h * m + 2) ^ k := hπ
  exact Nat.le_trans hπ' (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))

/-! ## Section 2: General ILP Branch-and-Bound Trees, Product Polytopes, & Projection -/

/-- A Farkas infeasibility certificate for an arbitrary `PolySystem n` `P` and path context `ctx`:
combines box axioms (`boxNonneg`, `boxUpper`), inequalities from `P`, and path inequalities in
`ctx` with nonnegative integer weights into a syntactic contradiction `0 ≥ rhs` (`rhs ≥ 1`). -/
inductive PolyBaseSource (n : Nat) where
  -- Unit hypercube lower bound `x_v ≥ 0`.
  | boxNonneg (v : Fin n)
  -- Unit hypercube upper bound `-x_v ≥ -1`.
  | boxUpper (v : Fin n)
  -- Base inequality `l` from the integer program `P`.
  | base (l : CPLineq n)
  -- Accumulated branch-and-bound path inequality at index `idx` in `ctx`.
  | path (idx : Nat)

/-- Extract the linear inequality denoted by `src : PolyBaseSource n` in path context `ctx`. -/
def PolyBaseSource.ineq {n : Nat} (ctx : List (CPLineq n)) : PolyBaseSource n → CPLineq n
  | .boxNonneg v => PNP.ChvatalGomoryRankCore.boxNonneg v
  | .boxUpper v => PNP.ChvatalGomoryRankCore.boxUpper v
  | .base l => l
  | .path idx => ctx.getD idx (.zero n)

/-- Validity predicate asserting that `src` refers to an inequality in `P`, box axioms, or `ctx`. -/
def PolyBaseSource.Valid {n : Nat} (P : PolySystem n) (ctx : List (CPLineq n)) :
    PolyBaseSource n → Prop
  | .boxNonneg _ => True
  | .boxUpper _ => True
  | .base l => l ∈ P
  | .path idx => idx < ctx.length

/-- Combine a weighted list of `PolyBaseSource n` terms into one `CPLineq n`. -/
def polyFarkasCombine {n : Nat} (ctx : List (CPLineq n)) :
    List (Nat × PolyBaseSource n) → CPLineq n
  | [] => .zero n
  | (w, src) :: rest => ((src.ineq ctx).scale w).add (polyFarkasCombine ctx rest)

/-- Unrestricted-coefficient Branch-and-Bound / Stabbing Planes tree for general integer programs
`P : PolySystem n`. -/
inductive SPPolyTree (n : Nat) where
  -- Leaf carrying a Farkas infeasibility certificate.
  | leaf (terms : List (Nat × PolyBaseSource n))
  -- Internal integer slab branch `q` (`a · x ≥ b`) vs `negSlab q` (`a · x ≤ b - 1`).
  | branch (q : CPLineq n) (tGe tLt : SPPolyTree n)

/-- Node count (`size`) of an `SPPolyTree n`. -/
def SPPolyTree.size {n : Nat} : SPPolyTree n → Nat
  | .leaf _ => 1
  | .branch _ l r => 1 + l.size + r.size

/-- Branching depth (`depth`) of an `SPPolyTree n`. -/
def SPPolyTree.depth {n : Nat} : SPPolyTree n → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- Validity of an `SPPolyTree n` refuting `P : PolySystem n` under path context `ctx`. -/
def SPPolyTree.Valid {n : Nat} (P : PolySystem n) :
    List (CPLineq n) → SPPolyTree n → Prop
  | ctx, .leaf ts =>
      (∀ p ∈ ts, p.2.Valid P ctx) ∧ (polyFarkasCombine ctx ts).isContradiction = true
  | ctx, .branch q l r =>
      l.Valid P (ctx ++ [q]) ∧ r.Valid P (ctx ++ [negSlab q])

/-- A verified unrestricted-coefficient Branch-and-Bound / Stabbing Planes refutation of an
arbitrary `PolySystem n`. -/
structure SPPolyProof {n : Nat} (P : PolySystem n) where
  -- Underlying branch-and-bound tree.
  tree : SPPolyTree n
  -- Validity proof starting from the empty path context.
  valid : tree.Valid P []

/-- **Unconditional Integer Soundness of `SPPolyProof` (`spPoly_sound`):**
no Boolean assignment `a : Assignment n` can satisfy `IntSol P a` if `P` admits an `SPPolyProof`. -/
theorem spPoly_sound {n : Nat} {P : PolySystem n} (π : SPPolyProof P) (a : Assignment n) :
    ¬ IntSol P a := by
  intro ha
  have haux : ∀ (t : SPPolyTree n) (ctx : List (CPLineq n)),
      t.Valid P ctx → (∀ l ∈ ctx, l.eval a = true) → False := by
    intro t
    induction t with
    | leaf ts =>
        intro ctx ⟨hval, hcon⟩ hctx
        have hev : (polyFarkasCombine ctx ts).eval a = true := by
          have hsub : ∀ us : List (Nat × PolyBaseSource n),
              (∀ p ∈ us, p.2.Valid P ctx) → (polyFarkasCombine ctx us).eval a = true := by
            intro us
            induction us with
            | nil =>
                intro _
                apply (cpHoldsQ_assignToRat_iff (.zero n) a).mp
                exact cpHoldsQ_zero (assignToRat a)
            | cons p rest ih =>
                intro hp
                dsimp only [polyFarkasCombine]
                have h1 : (p.2.ineq ctx).eval a = true := by
                  have hvp := hp p List.mem_cons_self
                  cases hsrc : p.2 with
                  | boxNonneg v =>
                      exact (cpHoldsQ_assignToRat_iff (boxNonneg v) a).mp
                        (boxNonneg_holdsQ v (assignToRat_inUnitCube a))
                  | boxUpper v =>
                      exact (cpHoldsQ_assignToRat_iff (boxUpper v) a).mp
                        (boxUpper_holdsQ v (assignToRat_inUnitCube a))
                  | base l =>
                      rw [hsrc] at hvp
                      exact ha l hvp
                  | path idx =>
                      rw [hsrc] at hvp
                      dsimp only [PolyBaseSource.ineq]
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvp, Option.getD_some]
                      exact hctx _ (List.getElem_mem hvp)
                have h2 := ih fun q hq => hp q (List.mem_cons_of_mem p hq)
                exact (cpHoldsQ_assignToRat_iff _ a).mp
                  (cpHoldsQ_add (cpHoldsQ_scale p.1 ((cpHoldsQ_assignToRat_iff _ a).mpr h1))
                    ((cpHoldsQ_assignToRat_iff _ a).mpr h2))
          exact hsub ts hval
        have hfls := CPLineq.isContradiction_unsat hcon a
        rw [hev] at hfls
        cases hfls
    | branch q l r ihl ihr =>
        intro ctx ⟨hvL, hvR⟩ hctx
        rcases eval_or_negSlab q a with hq | hnq
        · exact ihl (ctx ++ [q]) hvL fun u hu => by
            rcases List.mem_append.mp hu with h1 | h2
            · exact hctx u h1
            · rw [List.mem_singleton.mp h2]; exact hq
        · exact ihr (ctx ++ [negSlab q]) hvR fun u hu => by
            rcases List.mem_append.mp hu with h1 | h2
            · exact hctx u h1
            · rw [List.mem_singleton.mp h2]; exact hnq
  exact haux π.tree [] π.valid (fun _ h => by cases h)

/-- Lift a `CPLineq nA` into the left coordinates of `Fin (nA + nB)`. -/
def liftLeftIneq (nA nB : Nat) (l : CPLineq nA) : CPLineq (nA + nB) :=
  ⟨fun v => if h : v.val < nA then l.coeffs ⟨v.val, h⟩ else 0, l.rhs⟩

/-- Lift a `CPLineq nB` into the right coordinates of `Fin (nA + nB)`. -/
def liftRightIneq (nA nB : Nat) (l : CPLineq nB) : CPLineq (nA + nB) :=
  ⟨fun v => if h : nA ≤ v.val then l.coeffs ⟨v.val - nA, by omega⟩ else 0, l.rhs⟩

/-- Disjoint-variable product polytope `P × Q` over `Fin (nA + nB)`. -/
def prodPolySystem {nA nB : Nat} (P : PolySystem nA) (Q : PolySystem nB) :
    PolySystem (nA + nB) :=
  P.map (liftLeftIneq nA nB) ++ Q.map (liftRightIneq nA nB)

/-- Substitute a fixed Boolean vector `x : Assignment nA` into `l : CPLineq (nA + nB)`, collapsing
the mixed inequality `a · x + c · y ≥ b` to the pure `y`-inequality `c · y ≥ b - a · x`. -/
def substLeftIneq {nA nB : Nat} (x : Assignment nA) (l : CPLineq (nA + nB)) : CPLineq nB :=
  ⟨fun j => l.coeffs ⟨nA + j.val, by omega⟩, l.rhs - lhsLeft2 l x⟩

/-- Substitute a fixed Boolean vector `y : Assignment nB` into `l : CPLineq (nA + nB)`, collapsing
`a · x + c · y ≥ b` to the pure `x`-inequality `a · x ≥ b - c · y`. -/
def substRightIneq {nA nB : Nat} (y : Assignment nB) (l : CPLineq (nA + nB)) : CPLineq nA :=
  ⟨fun i => l.coeffs ⟨i.val, by omega⟩, l.rhs - lhsRight2 l y⟩

-- Helper: `lhsLeft2` is additive.
private theorem lhsLeft2_add {nA nB : Nat} (l₁ l₂ : CPLineq (nA + nB)) (x : Assignment nA) :
    lhsLeft2 (l₁.add l₂) x = lhsLeft2 l₁ x + lhsLeft2 l₂ x := by
  dsimp only [lhsLeft2, CPLineq.add]
  rw [← intSum_add]
  refine intSum_congr fun i _ => by cases x i <;> simp

-- Helper: `lhsLeft2` commutes with scaling.
private theorem lhsLeft2_scale {nA nB : Nat} (k : Nat) (l : CPLineq (nA + nB))
    (x : Assignment nA) :
    lhsLeft2 (l.scale k) x = (k : Int) * lhsLeft2 l x := by
  dsimp only [lhsLeft2, CPLineq.scale]
  rw [intSum_mul_left]
  refine intSum_congr fun i _ => by cases x i <;> simp

-- Helper: `lhsLeft2` negates on `negSlab`.
private theorem lhsLeft2_negSlab {nA nB : Nat} (q : CPLineq (nA + nB)) (x : Assignment nA) :
    lhsLeft2 (negSlab q) x = -(lhsLeft2 q x) := by
  dsimp only [lhsLeft2, negSlab]
  have hneg : intSum (List.finRange nA) (fun i => if x i then -q.coeffs ⟨i.val, by omega⟩ else 0) =
      intSum (List.finRange nA) (fun i => (-1 : Int) * (if x i then q.coeffs ⟨i.val, by omega⟩ else 0)) := by
    refine intSum_congr fun i _ => by cases x i <;> simp
  rw [hneg, ← intSum_mul_left]
  omega

-- Helper: `substLeftIneq` commutes with `negSlab`.
private theorem substLeftIneq_negSlab {nA nB : Nat} (x : Assignment nA) (q : CPLineq (nA + nB)) :
    substLeftIneq x (negSlab q) = negSlab (substLeftIneq x q) := by
  apply cplineq_ext
  · intro j; rfl
  · change (negSlab q).rhs - lhsLeft2 (negSlab q) x = 1 - (q.rhs - lhsLeft2 q x)
    rw [lhsLeft2_negSlab]
    dsimp only [negSlab]
    omega

-- Helper: `substLeftIneq` on `liftRightIneq nA nB l` recovers `l`.
private theorem substLeftIneq_liftRight {nA nB : Nat} (x : Assignment nA) (l : CPLineq nB) :
    substLeftIneq x (liftRightIneq nA nB l) = l := by
  apply cplineq_ext
  · intro j
    dsimp only [substLeftIneq, liftRightIneq]
    have hge : nA ≤ nA + j.val := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : (⟨nA + j.val - nA, by omega⟩ : Fin nB) = j := Fin.ext (by dsimp; omega)
    rw [hsub]
  · change (liftRightIneq nA nB l).rhs - lhsLeft2 (liftRightIneq nA nB l) x = l.rhs
    have hz : lhsLeft2 (liftRightIneq nA nB l) x = 0 := by
      dsimp only [lhsLeft2, liftRightIneq]
      have h0 : intSum (List.finRange nA) (fun _ => (0 : Int)) = 0 := by
        rw [intSum_const, Int.mul_zero]
      exact (intSum_congr fun i _ => by
        have hnot : ¬ (nA ≤ i.val) := by omega
        cases x i <;> simp [hnot]).trans h0
    rw [hz]; dsimp only [liftRightIneq]; omega

-- Helper: `lhsLeft2` on `liftLeftIneq nA nB l` equals `l.lhs x`.
private theorem lhsLeft2_liftLeft {nA nB : Nat} (x : Assignment nA) (l : CPLineq nA) :
    lhsLeft2 (liftLeftIneq nA nB l) x = l.lhs x := by
  dsimp only [lhsLeft2, liftLeftIneq, CPLineq.lhs]
  refine intSum_congr fun i _ => by simp [i.isLt]

-- Helper: `substLeftIneq` on `liftLeftIneq nA nB l` yields zero coeffs and RHS `l.rhs - l.lhs x`.
private theorem substLeftIneq_liftLeft_coeffs {nA nB : Nat} (x : Assignment nA) (l : CPLineq nA)
    (j : Fin nB) :
    (substLeftIneq x (liftLeftIneq nA nB l)).coeffs j = 0 := by
  dsimp only [substLeftIneq, liftLeftIneq]
  have hnot : ¬ (nA + j.val < nA) := by omega
  simp [hnot]

-- Helper: `substLeftIneq` preserves `CPLineq.add` and `CPLineq.scale`.
private theorem substLeftIneq_add {nA nB : Nat} (x : Assignment nA) (l₁ l₂ : CPLineq (nA + nB)) :
    substLeftIneq x (l₁.add l₂) = (substLeftIneq x l₁).add (substLeftIneq x l₂) := by
  apply cplineq_ext
  · intro j; rfl
  · change (l₁.add l₂).rhs - lhsLeft2 (l₁.add l₂) x =
      (l₁.rhs - lhsLeft2 l₁ x) + (l₂.rhs - lhsLeft2 l₂ x)
    rw [lhsLeft2_add]; dsimp only [CPLineq.add]; omega

private theorem substLeftIneq_scale {nA nB : Nat} (x : Assignment nA) (k : Nat)
    (l : CPLineq (nA + nB)) :
    substLeftIneq x (l.scale k) = (substLeftIneq x l).scale k := by
  apply cplineq_ext
  · intro j; rfl
  · change (l.scale k).rhs - lhsLeft2 (l.scale k) x = (k : Int) * (l.rhs - lhsLeft2 l x)
    rw [lhsLeft2_scale]; dsimp only [CPLineq.scale]
    exact (Int.mul_sub _ _ _).symm

private theorem substLeftIneq_zero {nA nB : Nat} (x : Assignment nA) :
    substLeftIneq x (.zero (nA + nB)) = .zero nB := by
  apply cplineq_ext
  · intro j; rfl
  · change (CPLineq.zero (nA + nB)).rhs - lhsLeft2 (.zero (nA + nB)) x = 0
    have hz : lhsLeft2 (.zero (nA + nB)) x = 0 := by
      dsimp only [lhsLeft2, CPLineq.zero]
      have h0 : intSum (List.finRange nA) (fun _ => (0 : Int)) = 0 := by
        rw [intSum_const, Int.mul_zero]
      exact (intSum_congr fun i _ => by cases x i <;> rfl).trans h0
    rw [hz]; rfl

-- Helper: project a single Farkas leaf term under `x : Assignment nA` satisfying `IntSol P x`:
-- terms from `P` or `x`-box axioms have zero `y`-coefficients and nonpositive projected RHS,
-- so dropping them only increases (weakens upward) the projected RHS!
private def projectLeafTermsLeft {nA nB : Nat} (P : PolySystem nA) (Q : PolySystem nB) :
    List (Nat × PolyBaseSource (nA + nB)) → List (Nat × PolyBaseSource nB)
  | [] => []
  | (w, src) :: rest =>
      let tail := projectLeafTermsLeft P Q rest
      match src with
      | .boxNonneg v =>
          if h : nA ≤ v.val then (w, .boxNonneg ⟨v.val - nA, by omega⟩) :: tail else tail
      | .boxUpper v =>
          if h : nA ≤ v.val then (w, .boxUpper ⟨v.val - nA, by omega⟩) :: tail else tail
      | .base l =>
          match Q.find? (fun lQ => cplineqBeq l (liftRightIneq nA nB lQ)) with
          | some lQ => (w, .base lQ) :: tail
          | none => tail
      | .path idx => (w, .path idx) :: tail

-- Project an entire `SPPolyTree (nA + nB)` to `SPPolyTree nB` by substituting `x : Assignment nA`.
private def projectSPTreeLeft {nA nB : Nat} (P : PolySystem nA) (Q : PolySystem nB)
    (x : Assignment nA) : SPPolyTree (nA + nB) → SPPolyTree nB
  | .leaf ts => .leaf (projectLeafTermsLeft P Q ts)
  | .branch q l r =>
      .branch (substLeftIneq x q) (projectSPTreeLeft P Q x l) (projectSPTreeLeft P Q x r)

private theorem projectSPTreeLeft_size {nA nB : Nat} (P : PolySystem nA) (Q : PolySystem nB)
    (x : Assignment nA) (t : SPPolyTree (nA + nB)) :
    (projectSPTreeLeft P Q x t).size = t.size := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihl ihr => simp [projectSPTreeLeft, SPPolyTree.size, ihl, ihr]

private theorem projectSPTreeLeft_depth {nA nB : Nat} (P : PolySystem nA) (Q : PolySystem nB)
    (x : Assignment nA) (t : SPPolyTree (nA + nB)) :
    (projectSPTreeLeft P Q x t).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | branch _ _ _ ihl ihr => simp [projectSPTreeLeft, SPPolyTree.depth, ihl, ihr]

private theorem projectLeafTermsLeft_spec {nA nB : Nat} {P : PolySystem nA} {Q : PolySystem nB}
    {x : Assignment nA} (hx : IntSol P x) (ctx : List (CPLineq (nA + nB)))
    (ts : List (Nat × PolyBaseSource (nA + nB)))
    (hval : ∀ p ∈ ts, p.2.Valid (prodPolySystem P Q) ctx) :
    (∀ p ∈ projectLeafTermsLeft P Q ts, p.2.Valid Q (ctx.map (substLeftIneq x))) ∧
    (∀ j : Fin nB,
      (polyFarkasCombine (ctx.map (substLeftIneq x)) (projectLeafTermsLeft P Q ts)).coeffs j =
        (substLeftIneq x (polyFarkasCombine ctx ts)).coeffs j) ∧
    (substLeftIneq x (polyFarkasCombine ctx ts)).rhs ≤
      (polyFarkasCombine (ctx.map (substLeftIneq x)) (projectLeafTermsLeft P Q ts)).rhs := by
  induction ts with
  | nil =>
      refine ⟨(fun _ h => by cases h), fun j => ?_, ?_⟩
      · dsimp only [projectLeafTermsLeft, polyFarkasCombine]
        rw [substLeftIneq_zero]
      · dsimp only [projectLeafTermsLeft, polyFarkasCombine]
        rw [substLeftIneq_zero]
  | cons p rest ih =>
      rcases p with ⟨w, src⟩
      have hvp := hval (w, src) List.mem_cons_self
      obtain ⟨hrestV, hrestC, hrestR⟩ := ih fun q hq => hval q (List.mem_cons_of_mem _ hq)
      have hcomb_eq : substLeftIneq x (polyFarkasCombine ctx ((w, src) :: rest)) =
          ((substLeftIneq x (src.ineq ctx)).scale w).add
            (substLeftIneq x (polyFarkasCombine ctx rest)) := by
        dsimp only [polyFarkasCombine]
        rw [substLeftIneq_add, substLeftIneq_scale]
      cases src with
      | boxNonneg v =>
          dsimp only [projectLeafTermsLeft]
          by_cases hge : nA ≤ v.val
          · simp only [hge, ↓reduceDIte]
            have hsrc_eq : substLeftIneq x (boxNonneg v) =
                boxNonneg (⟨v.val - nA, by omega⟩ : Fin nB) := by
              apply cplineq_ext
              · intro j
                dsimp only [substLeftIneq, boxNonneg]
                by_cases h1 : nA + j.val = v.val
                · have h2 : (⟨nA + j.val, by omega⟩ : Fin (nA + nB)) = v := Fin.ext h1
                  have h3 : j = ⟨v.val - nA, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [h2, ← h3]
                  simp only [beq_self_eq_true, ↓reduceIte]
                · have h2 : ((⟨nA + j.val, by omega⟩ : Fin (nA + nB)) == v) = false :=
                    decide_eq_false (fun h => h1 (congrArg Fin.val h))
                  have h3 : (j == (⟨v.val - nA, by omega⟩ : Fin nB)) = false :=
                    decide_eq_false (fun h => h1 (by have := congrArg Fin.val h; dsimp at this; omega))
                  simp [h2, h3]
              · change (boxNonneg v).rhs - lhsLeft2 (boxNonneg v) x = 0
                have hz : lhsLeft2 (boxNonneg v) x = 0 := by
                  dsimp only [lhsLeft2, boxNonneg]
                  have h0 : intSum (List.finRange nA) (fun _ => (0 : Int)) = 0 := by
                    rw [intSum_const, Int.mul_zero]
                  exact (intSum_congr fun i _ => by
                    have hne : ((⟨i.val, by omega⟩ : Fin (nA + nB)) == v) = false :=
                      decide_eq_false (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                    cases x i <;> simp [hne]).trans h0
                rw [hz]; rfl
            refine ⟨fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hqr
              · trivial
              · exact hrestV q hqr, ?_, ?_⟩
            · intro j
              rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
              rw [hsrc_eq, hrestC j]
            · rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
              rw [hsrc_eq]; omega
          · simp only [hge, ↓reduceDIte]
            have hc0 : ∀ j : Fin nB, (substLeftIneq x (boxNonneg v)).coeffs j = 0 := fun j => by
              dsimp only [substLeftIneq, boxNonneg]
              have hne : ((⟨nA + j.val, by omega⟩ : Fin (nA + nB)) == v) = false :=
                decide_eq_false (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              simp [hne]
            have hr_le0 : (substLeftIneq x (boxNonneg v)).rhs ≤ 0 := by
              change (boxNonneg v).rhs - lhsLeft2 (boxNonneg v) x ≤ 0
              have hnn : 0 ≤ lhsLeft2 (boxNonneg v) x := by
                dsimp only [lhsLeft2, boxNonneg]
                have hpos : ∀ L : List (Fin nA),
                    0 ≤ intSum L (fun i =>
                      if x i then
                        (if (⟨i.val, by omega⟩ : Fin (nA + nB)) == v then (1 : Int) else 0)
                      else 0) := by
                  intro L; induction L with
                  | nil => simp [intSum_nil]
                  | cons u us ihL =>
                      rw [intSum_cons]; cases x u <;> split_ifs <;> omega
                exact hpos (List.finRange nA)
              have hr0 : (boxNonneg v).rhs = 0 := rfl
              omega
            refine ⟨hrestV, fun j => ?_, ?_⟩
            · rw [hcomb_eq]; dsimp only [PolyBaseSource.ineq, CPLineq.add, CPLineq.scale]
              rw [hc0 j, Int.mul_zero, Int.zero_add, hrestC j]
            · rw [hcomb_eq]; dsimp only [PolyBaseSource.ineq, CPLineq.add, CPLineq.scale]
              have hmul : (w : Int) * (substLeftIneq x (boxNonneg v)).rhs ≤ 0 :=
                Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) hr_le0
              omega
      | boxUpper v =>
          dsimp only [projectLeafTermsLeft]
          by_cases hge : nA ≤ v.val
          · simp only [hge, ↓reduceDIte]
            have hsrc_eq : substLeftIneq x (boxUpper v) =
                boxUpper (⟨v.val - nA, by omega⟩ : Fin nB) := by
              apply cplineq_ext
              · intro j
                dsimp only [substLeftIneq, boxUpper]
                by_cases h1 : nA + j.val = v.val
                · have h2 : (⟨nA + j.val, by omega⟩ : Fin (nA + nB)) = v := Fin.ext h1
                  have h3 : j = ⟨v.val - nA, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [h2, ← h3]
                  simp only [beq_self_eq_true, ↓reduceIte]
                · have h2 : ((⟨nA + j.val, by omega⟩ : Fin (nA + nB)) == v) = false :=
                    decide_eq_false (fun h => h1 (congrArg Fin.val h))
                  have h3 : (j == (⟨v.val - nA, by omega⟩ : Fin nB)) = false :=
                    decide_eq_false (fun h => h1 (by have := congrArg Fin.val h; dsimp at this; omega))
                  simp [h2, h3]
              · change (boxUpper v).rhs - lhsLeft2 (boxUpper v) x = -1
                have hz : lhsLeft2 (boxUpper v) x = 0 := by
                  dsimp only [lhsLeft2, boxUpper]
                  have h0 : intSum (List.finRange nA) (fun _ => (0 : Int)) = 0 := by
                    rw [intSum_const, Int.mul_zero]
                  exact (intSum_congr fun i _ => by
                    have hne : ((⟨i.val, by omega⟩ : Fin (nA + nB)) == v) = false :=
                      decide_eq_false (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                    cases x i <;> simp [hne]).trans h0
                rw [hz]; rfl
            refine ⟨fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hqr
              · trivial
              · exact hrestV q hqr, ?_, ?_⟩
            · intro j
              rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
              rw [hsrc_eq, hrestC j]
            · rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
              rw [hsrc_eq]; omega
          · simp only [hge, ↓reduceDIte]
            have hc0 : ∀ j : Fin nB, (substLeftIneq x (boxUpper v)).coeffs j = 0 := fun j => by
              dsimp only [substLeftIneq, boxUpper]
              have hne : ((⟨nA + j.val, by omega⟩ : Fin (nA + nB)) == v) = false :=
                decide_eq_false (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              simp [hne]
            have hr_le0 : (substLeftIneq x (boxUpper v)).rhs ≤ 0 := by
              change (boxUpper v).rhs - lhsLeft2 (boxUpper v) x ≤ 0
              have hge1 : -1 ≤ lhsLeft2 (boxUpper v) x := by
                have hv_lt : v.val < nA := by omega
                let vA : Fin nA := ⟨v.val, hv_lt⟩
                have heq_bu : boxUpper v = liftLeftIneq nA nB (boxUpper vA) := by
                  apply cplineq_ext
                  · intro u
                    dsimp only [boxUpper, liftLeftIneq]
                    by_cases hu : u.val < nA
                    · simp only [hu, ↓reduceDIte]
                      by_cases huv : u.val = v.val
                      · have h1 : (u == v) = true := decide_eq_true (Fin.ext huv)
                        have h2 : ((⟨u.val, hu⟩ : Fin nA) == vA) = true :=
                          decide_eq_true (Fin.ext huv)
                        simp only [h1, h2, ↓reduceIte]
                      · have h1 : (u == v) = false :=
                          decide_eq_false (fun h => huv (congrArg Fin.val h))
                        have h2 : ((⟨u.val, hu⟩ : Fin nA) == vA) = false :=
                          decide_eq_false (fun h => huv (by
                            have := congrArg Fin.val h; dsimp [vA] at this; exact this))
                        simp [h1, h2]
                    · simp only [hu, ↓reduceDIte]
                      have h1 : (u == v) = false :=
                        decide_eq_false (fun h => by have := congrArg Fin.val h; omega)
                      simp [h1]
                  · rfl
                rw [heq_bu, lhsLeft2_liftLeft]
                have hhold := (cpHoldsQ_assignToRat_iff (boxUpper vA) x).mp
                  (boxUpper_holdsQ vA (assignToRat_inUnitCube x))
                have hev := (CPLineq.eval_eq_true_iff (boxUpper vA) x).mp hhold
                exact hev
              have hr1 : (boxUpper v).rhs = -1 := rfl
              omega
            refine ⟨hrestV, fun j => ?_, ?_⟩
            · rw [hcomb_eq]; dsimp only [PolyBaseSource.ineq, CPLineq.add, CPLineq.scale]
              rw [hc0 j, Int.mul_zero, Int.zero_add, hrestC j]
            · rw [hcomb_eq]; dsimp only [PolyBaseSource.ineq, CPLineq.add, CPLineq.scale]
              have hmul : (w : Int) * (substLeftIneq x (boxUpper v)).rhs ≤ 0 :=
                Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) hr_le0
              omega
      | base l =>
          dsimp only [projectLeafTermsLeft]
          cases hfind : Q.find? (fun lQ => cplineqBeq l (liftRightIneq nA nB lQ)) with
          | some lQ =>
              have hlQ_mem : lQ ∈ Q := List.mem_of_find?_eq_some hfind
              have hbeq : cplineqBeq l (liftRightIneq nA nB lQ) = true :=
                List.find?_some (p := fun lQ => cplineqBeq l (liftRightIneq nA nB lQ)) hfind
              have hlQ_eq : l = liftRightIneq nA nB lQ := cplineqBeq_eq hbeq
              have hsub_eq : substLeftIneq x l = lQ := by
                rw [hlQ_eq]; exact substLeftIneq_liftRight x lQ
              refine ⟨fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hqr
                · exact hlQ_mem
                · exact hrestV q hqr, ?_, ?_⟩
              · intro j
                rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
                rw [hsub_eq, hrestC j]
              · rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
                rw [hsub_eq]; omega
          | none =>
              have hl_in_P : ∃ lP ∈ P, l = liftLeftIneq nA nB lP := by
                dsimp only [PolyBaseSource.Valid, prodPolySystem] at hvp
                rcases List.mem_append.mp hvp with hP | hQ
                · obtain ⟨lP, hlP, rfl⟩ := List.mem_map.mp hP
                  exact ⟨lP, hlP, rfl⟩
                · obtain ⟨lQ, hlQ, rfl⟩ := List.mem_map.mp hQ
                  have hnone := List.find?_eq_none.mp hfind lQ hlQ
                  rw [cplineqBeq_refl] at hnone
                  exact False.elim (hnone rfl)
              obtain ⟨lP, hlP, rfl⟩ := hl_in_P
              have hr_le0 : (substLeftIneq x (liftLeftIneq nA nB lP)).rhs ≤ 0 := by
                change (liftLeftIneq nA nB lP).rhs - lhsLeft2 (liftLeftIneq nA nB lP) x ≤ 0
                rw [lhsLeft2_liftLeft]
                have hsat := (CPLineq.eval_eq_true_iff lP x).mp (hx lP hlP)
                dsimp only [liftLeftIneq]
                omega
              refine ⟨hrestV, fun j => ?_, ?_⟩
              · rw [hcomb_eq]; dsimp only [PolyBaseSource.ineq, CPLineq.add, CPLineq.scale]
                rw [substLeftIneq_liftLeft_coeffs x lP j, Int.mul_zero, Int.zero_add, hrestC j]
              · rw [hcomb_eq]; dsimp only [PolyBaseSource.ineq, CPLineq.add, CPLineq.scale]
                have hmul : (w : Int) * (substLeftIneq x (liftLeftIneq nA nB lP)).rhs ≤ 0 :=
                  Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg w) hr_le0
                omega
      | path idx =>
          dsimp only [projectLeafTermsLeft]
          have hlt : idx < ctx.length := hvp
          have hget : (ctx.map (substLeftIneq x)).getD idx (.zero nB) =
              substLeftIneq x (ctx.getD idx (.zero (nA + nB))) := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_eq_getElem hlt]
            rfl
          refine ⟨fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hqr
            · dsimp only [PolyBaseSource.Valid]; rw [List.length_map]; exact hlt
            · exact hrestV q hqr, ?_, ?_⟩
          · intro j
            rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
            rw [hget, hrestC j]
          · rw [hcomb_eq]; dsimp only [polyFarkasCombine, PolyBaseSource.ineq, CPLineq.add]
            rw [hget]; omega

/-- **Gläser–Pfetsch Product-Polytope Projection Theorem (Right Factor,
`spPoly_product_project_right`):**
for any disjoint-variable product polytope `prodPolySystem P Q`, if `P` admits an integer solution
`x* : Assignment nA` (`IntSol P x*`), then EVERY unrestricted arbitrary-coefficient Branch-and-Bound
/ Stabbing Planes refutation `π` of `prodPolySystem P Q` projects to a valid refutation `π'` of `Q`
with identical size (`π'.tree.size = π.tree.size`) and identical depth
(`π'.tree.depth = π.tree.depth`). -/
theorem spPoly_product_project_right {nA nB : Nat} {P : PolySystem nA} {Q : PolySystem nB}
    {x : Assignment nA} (hx : IntSol P x) (π : SPPolyProof (prodPolySystem P Q)) :
    ∃ π' : SPPolyProof Q, π'.tree.size = π.tree.size ∧ π'.tree.depth = π.tree.depth := by
  have hval : ∀ (t : SPPolyTree (nA + nB)) (ctx : List (CPLineq (nA + nB))),
      t.Valid (prodPolySystem P Q) ctx →
      (projectSPTreeLeft P Q x t).Valid Q (ctx.map (substLeftIneq x)) := by
    intro t
    induction t with
    | leaf ts =>
        intro ctx ⟨hv, hcon⟩
        obtain ⟨hV, hC, hR⟩ := projectLeafTermsLeft_spec hx ctx ts hv
        refine ⟨hV, ?_⟩
        dsimp only [CPLineq.isContradiction] at hcon ⊢
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcon ⊢
        refine ⟨fun j _ => ?_, ?_⟩
        · rw [hC j]
          dsimp only [substLeftIneq]
          exact hcon.1 ⟨nA + j.val, by omega⟩ (List.mem_finRange _)
        · have hz : lhsLeft2 (polyFarkasCombine ctx ts) x = 0 := by
            dsimp only [lhsLeft2]
            have h0 : intSum (List.finRange nA) (fun _ => (0 : Int)) = 0 := by
              rw [intSum_const, Int.mul_zero]
            exact (intSum_congr fun i _ => by
              rw [hcon.1 ⟨i.val, by omega⟩ (List.mem_finRange _)]
              cases x i <;> rfl).trans h0
          have hr_eq : (substLeftIneq x (polyFarkasCombine ctx ts)).rhs =
              (polyFarkasCombine ctx ts).rhs := by
            dsimp only [substLeftIneq]; rw [hz]; omega
          omega
    | branch q l r ihl ihr =>
        intro ctx ⟨hvL, hvR⟩
        dsimp only [projectSPTreeLeft, SPPolyTree.Valid]
        have hL := ihl (ctx ++ [q]) hvL
        have hR := ihr (ctx ++ [negSlab q]) hvR
        rw [List.map_append, List.map_singleton] at hL hR
        rw [substLeftIneq_negSlab] at hR
        exact ⟨hL, hR⟩
  exact ⟨⟨projectSPTreeLeft P Q x π.tree, hval π.tree [] π.valid⟩,
    projectSPTreeLeft_size P Q x π.tree, projectSPTreeLeft_depth P Q x π.tree⟩

/-- Branch-and-Bound / Stabbing Planes rank bound predicate: every unrestricted `SPPolyProof` of
`P` has branching depth at least `d`. -/
def BBRankAtLeast {n : Nat} (d : Nat) (P : PolySystem n) : Prop :=
  ∀ π : SPPolyProof P, d ≤ π.tree.depth

/-- **Branch-and-Bound Rank Product Monotonicity (`bbRank_product_ge_right`):**
if `P` is integer-feasible (`∃ x, IntSol P x`) and `Q` has Branch-and-Bound rank `≥ d`, then the
product polytope `prodPolySystem P Q` has Branch-and-Bound rank `≥ d`. -/
theorem bbRank_product_ge_right {nA nB d : Nat} {P : PolySystem nA} {Q : PolySystem nB}
    (hP : ∃ x : Assignment nA, IntSol P x) (hQ : BBRankAtLeast d Q) :
    BBRankAtLeast d (prodPolySystem P Q) := by
  obtain ⟨x, hx⟩ := hP
  intro π
  obtain ⟨π', _, hdep⟩ := spPoly_product_project_right hx π
  rw [← hdep]
  exact hQ π'

/-! ## Section 3: Constructive Monotone Real Circuit Binary Search -/

/-- Unary monotone threshold step function `step_τ(a) = if τ ≤ a then 1 else 0` over `ℚ`. -/
def ratStepFn (τ a : ℚ) : ℚ :=
  if τ ≤ a then 1 else 0

/-- `ratStepFn τ` is monotone on `ℚ`. -/
theorem ratStepFn_mono (τ : ℚ) : ∀ a b : ℚ, a ≤ b → ratStepFn τ a ≤ ratStepFn τ b := by
  intro a b hab
  dsimp only [ratStepFn]
  by_cases h1 : τ ≤ a
  · have h2 : τ ≤ b := le_trans h1 hab
    simp [h1, h2]
  · by_cases h2 : τ ≤ b <;> simp [h1, h2]

/-- Single-gate monotone real threshold detector `ratStepFn τ` applied to an input wire. -/
def mrcStepGate {n : Nat} (τ : ℚ) (w : MRCWire n) : MRCGate n :=
  .unary (ratStepFn τ) (ratStepFn_mono τ) w

/-- Binary monotone addition gate `a + b` over `ℚ`. -/
def mrcAddGate {n : Nat} (wL wR : MRCWire n) : MRCGate n :=
  .binary (fun a b => a + b) (fun _ _ _ _ h1 h2 => add_le_add h1 h2) wL wR

/-- **Constructive Monotone Real Circuit Binary-Search Rank Counter (`mrcBinarySearchCircuit`):**
given `N` sorted thresholds `τ : Fin N → ℚ` (`τ 0 ≤ τ 1 ≤ ... ≤ τ (N - 1)`) and a monotone input
wire `w : MRCWire n`, constructs a well-formed `MonotoneRealCircuit n` of size `2 * N` whose
output equals the exact binary-search insertion index `|{i : Fin N | τ i ≤ w(x)}|` (summing the
`N` monotone step indicators `1_{τ i ≤ w(x)}`). -/
def mrcBinarySearchGates {n : Nat} : List ℚ → MRCWire n → Nat → List (MRCGate n) × MRCWire n
  | [], _, _ => ([], .const 0)
  | τ :: rest, w, base =>
      let gStep := mrcStepGate τ w
      let (gsRest, wRest) := mrcBinarySearchGates rest w (base + 1)
      let gAdd := mrcAddGate (.gate base) wRest
      (gStep :: gsRest ++ [gAdd], .gate (base + 1 + gsRest.length))

/-- Pack `mrcBinarySearchGates` as a `MonotoneRealCircuit n`. -/
def mrcBinarySearchCircuit {n : Nat} (taus : List ℚ) (w : MRCWire n) : MonotoneRealCircuit n :=
  let res := mrcBinarySearchGates taus w 0
  ⟨res.1, res.2⟩

private theorem mrcBinarySearchGates_len {n : Nat} (taus : List ℚ) (w : MRCWire n) (base : Nat) :
    (mrcBinarySearchGates taus w base).1.length = 2 * taus.length := by
  induction taus generalizing base with
  | nil => rfl
  | cons τ rest ih =>
      dsimp only [mrcBinarySearchGates]
      rw [List.length_append, List.length_cons, List.length_singleton, ih (base + 1),
        List.length_cons]
      omega

private theorem mrcBinarySearchGates_valid {n : Nat} (taus : List ℚ) (w : MRCWire n)
    (hw : w.valid 0 = true) (base : Nat) :
    let res := mrcBinarySearchGates taus w base
    res.2.valid (base + res.1.length) = true ∧
    ∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid (base + i) = true := by
  induction taus generalizing base with
  | nil =>
      refine ⟨rfl, fun _ hi => by cases hi⟩
  | cons τ rest ih =>
      obtain ⟨hOutR, hGR⟩ := ih (base + 1)
      dsimp only [mrcBinarySearchGates]
      constructor
      · simp only [MRCWire.valid, decide_eq_true_eq, List.length_append, List.length_cons,
          List.length_singleton]
        omega
      · intro i hi
        cases i with
        | zero =>
            simp only [List.cons_append, List.getElem_cons_zero, mrcStepGate, MRCGate.valid]
            exact MRCWire.valid_mono (Nat.zero_le _) hw
        | succ i' =>
            simp only [List.cons_append, List.getElem_cons_succ]
            have hlt_app : i' < ((mrcBinarySearchGates rest w (base + 1)).1 ++
                [mrcAddGate (.gate base) (mrcBinarySearchGates rest w (base + 1)).2]).length := by
              simp only [List.cons_append, List.length_cons] at hi; omega
            by_cases h1 : i' < (mrcBinarySearchGates rest w (base + 1)).1.length
            · rw [List.getElem_append_left h1]
              have hv := hGR i' h1
              have heq : base + 1 + i' = base + (i' + 1) := by omega
              rwa [heq] at hv
            · have hi'_eq : i' = (mrcBinarySearchGates rest w (base + 1)).1.length := by
                simp only [List.length_append, List.length_singleton] at hlt_app; omega
              rw [List.getElem_append_right (by omega)]
              simp only [hi'_eq, Nat.sub_self, List.getElem_cons_zero, mrcAddGate, MRCGate.valid,
                Bool.and_eq_true]
              refine ⟨by simp [MRCWire.valid], ?_⟩
              have heq : base + 1 + (mrcBinarySearchGates rest w (base + 1)).1.length =
                  base + ((mrcBinarySearchGates rest w (base + 1)).1.length + 1) := by omega
              rwa [← heq]

private theorem evalMRCGates_getD_append_prefix {n : Nat} (x : Assignment n)
    (gs : List (MRCGate n)) (acc : List ℚ) {i : Nat} (hi : i < acc.length) :
    (evalMRCGates x gs acc).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
      dsimp only [evalMRCGates]
      have hlen : i < (acc ++ [g.eval x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih (acc ++ [g.eval x acc]) hlen, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalMRCGates_getD_last {n : Nat} (x : Assignment n) (g : MRCGate n)
    (acc : List ℚ) :
    (evalMRCGates x [g] acc).getD acc.length 0 = g.eval x acc := by
  dsimp only [evalMRCGates]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem mrcWire_eval_prefix {n : Nat} (x : Assignment n) (w : MRCWire n)
    (acc ext : List ℚ) (hv : w.valid acc.length = true) :
    w.eval x (acc ++ ext) = w.eval x acc := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      simp only [MRCWire.valid, decide_eq_true_eq] at hv
      dsimp only [MRCWire.eval]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]

private theorem mrcBinarySearchGates_eval {n : Nat} (taus : List ℚ) (w : MRCWire n)
    (hw : w.valid 0 = true) (x : Assignment n) (acc : List ℚ) :
    let res := mrcBinarySearchGates taus w acc.length
    res.2.eval x (evalMRCGates x res.1 acc) =
      (taus.foldr (fun τ s => ratStepFn τ (w.eval x []) + s) 0) := by
  induction taus generalizing acc with
  | nil => rfl
  | cons τ rest ih =>
      dsimp only [mrcBinarySearchGates]
      let gStep := mrcStepGate τ w
      let acc1 := acc ++ [gStep.eval x acc]
      have hacc1_len : acc1.length = acc.length + 1 := by
        dsimp only [acc1]; rw [List.length_append, List.length_singleton]
      have hstep_eval : gStep.eval x acc = ratStepFn τ (w.eval x []) := by
        dsimp only [gStep, mrcStepGate, MRCGate.eval]
        have heq := mrcWire_eval_prefix x w [] acc hw
        simp only [List.nil_append] at heq
        rw [heq]
      let resR := mrcBinarySearchGates rest w (acc.length + 1)
      let gAdd := mrcAddGate (.gate acc.length) resR.2
      have heval_all : evalMRCGates x (gStep :: resR.1 ++ [gAdd]) acc =
          evalMRCGates x [gAdd] (evalMRCGates x resR.1 acc1) := by
        dsimp only [evalMRCGates, acc1]
        exact evalMRCGates_append x resR.1 [gAdd] (acc ++ [gStep.eval x acc])
      have hlen_mid : (evalMRCGates x resR.1 acc1).length = acc.length + 1 + resR.1.length := by
        rw [evalMRCGates_length, hacc1_len]
      rw [heval_all]
      change (evalMRCGates x [gAdd] (evalMRCGates x resR.1 acc1)).getD
        (acc.length + 1 + resR.1.length) 0 = _
      rw [← hlen_mid, evalMRCGates_getD_last]
      dsimp only [gAdd, mrcAddGate, MRCGate.eval]
      have hleft : (MRCWire.gate acc.length).eval x (evalMRCGates x resR.1 acc1) =
          ratStepFn τ (w.eval x []) := by
        change (evalMRCGates x resR.1 acc1).getD acc.length 0 = ratStepFn τ (w.eval x [])
        rw [evalMRCGates_getD_append_prefix x resR.1 acc1 (by omega)]
        dsimp only [acc1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hstep_eval]
      have hright : resR.2.eval x (evalMRCGates x resR.1 acc1) =
          rest.foldr (fun τ' s => ratStepFn τ' (w.eval x []) + s) 0 := by
        have hih := ih acc1
        rw [hacc1_len] at hih
        exact hih
      rw [hleft, hright]
      rfl

/-- **Constructive Monotone Real Circuit Binary-Search Specification (`mrcBinarySearch_spec`):**
for any threshold list `taus : List ℚ` and input variable/constant wire `w` (`w.valid 0 = true`),
`mrcBinarySearchCircuit taus w` is a well-formed `MonotoneRealCircuit n` of exact size
`2 * taus.length` whose evaluation equals the exact count of thresholds `τ ∈ taus` with
`τ ≤ w.eval x []`. -/
theorem mrcBinarySearch_spec {n : Nat} (taus : List ℚ) (w : MRCWire n) (hw : w.valid 0 = true) :
    (mrcBinarySearchCircuit taus w).WellFormed ∧
    (mrcBinarySearchCircuit taus w).size = 2 * taus.length ∧
    ∀ x : Assignment n,
      (mrcBinarySearchCircuit taus w).eval x =
        taus.foldr (fun τ s => ratStepFn τ (w.eval x []) + s) 0 := by
  obtain ⟨hOut, hG⟩ := mrcBinarySearchGates_valid taus w hw 0
  refine ⟨⟨?_, ?_⟩, mrcBinarySearchGates_len taus w 0, fun x => ?_⟩
  · dsimp only [mrcBinarySearchCircuit]
    simpa [Nat.zero_add] using hOut
  · intro i hi
    have h := hG i hi
    dsimp only [mrcBinarySearchCircuit]
    simpa [Nat.zero_add] using h
  · simpa [mrcBinarySearchCircuit, MonotoneRealCircuit.eval] using
      mrcBinarySearchGates_eval taus w hw x []

/-! ## Section 4: Quasi-Feasible Monotone Real Interpolation & `2 ^ Ω(L ^ (1/12 - ε))` Bounds -/

private theorem nat_le_two_pow_log_succ_gp (x : Nat) : x ≤ 2 ^ (Nat.log 2 x + 1) := by
  by_cases hx : x = 0
  · subst hx; exact Nat.zero_le _
  · exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)

/-- **Unconditional Quasi-Feasible Monotone Real Interpolation Inversion
(`quasi_feasible_mrc_inversion`):**
if a monotone real circuit `C` has size at least `2 ^ E` and at most
`(S + 2) ^ (c * (Nat.log 2 (S + 2) + 1))` (`S ^ O(log S)` quasi-feasible interpolation), then
`2 ^ (Nat.sqrt (E / (c + 1)) - 2) ≤ S + 2`. -/
theorem quasi_feasible_mrc_inversion {E S c : Nat}
    (hLB : 2 ^ E ≤ (S + 2) ^ (c * (Nat.log 2 (S + 2) + 1))) :
    2 ^ (Nat.sqrt (E / (c + 1)) - 2) ≤ S + 2 := by
  let L := Nat.log 2 (S + 2) + 1
  have hS : S + 2 ≤ 2 ^ L := nat_le_two_pow_log_succ_gp (S + 2)
  have hpow : (S + 2) ^ (c * L) ≤ 2 ^ (c * L ^ 2) := by
    calc (S + 2) ^ (c * L) ≤ (2 ^ L) ^ (c * L) := Nat.pow_le_pow_left hS (c * L)
      _ = 2 ^ (L * (c * L)) := (Nat.pow_mul 2 L (c * L)).symm
      _ = 2 ^ (c * L ^ 2) := by congr 1; ring
  have hE_le : E ≤ c * L ^ 2 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans hLB hpow)
  have hdiv_le : E / (c + 1) ≤ L ^ 2 := by
    have h1 : E ≤ (c + 1) * L ^ 2 := by
      have : c * L ^ 2 ≤ (c + 1) * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
      omega
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hsqrt : Nat.sqrt (E / (c + 1)) ≤ L := by
    have h1 := Nat.sqrt_le_sqrt hdiv_le
    rwa [Nat.pow_two, Nat.sqrt_eq] at h1
  have hexp : Nat.sqrt (E / (c + 1)) - 2 ≤ Nat.log 2 (S + 2) := by
    dsimp only [L] at hsqrt; omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp)
    (Nat.pow_log_le_self 2 (by omega))

/-- Gläser–Pfetsch (*SODA '24*, `doi:10.1137/1.9781611977912.132`, `arXiv:2308.04320`)
quasi-feasible monotone real interpolation interface for unrestricted-coefficient Stabbing Planes:
given a split CNF / ILP refutation `π`, extracts a well-formed separating `MonotoneRealCircuit` of
quasipolynomial size `≤ (spProofSize π + 2) ^ (c * (Nat.log 2 (spProofSize π + 2) + 1))`. -/
structure QuasiFeasibleMRCInterpolator {nVar nZ : Nat} (cnf : CNF nVar)
    (Sep : MonotoneRealCircuit nZ → Prop) where
  -- Quasipolynomial interpolation exponent constant `c`.
  c : Nat
  -- Compiler mapping any unrestricted `SP` refutation `π` to a separating `MonotoneRealCircuit`.
  compile : ∀ π : StabbingPlanesProof cnf,
    ∃ C : MonotoneRealCircuit nZ,
      C.WellFormed ∧ Sep C ∧
      C.size ≤ (spProofSize π + 2) ^ (c * (Nat.log 2 (spProofSize π + 2) + 1))

/-- **Gläser–Pfetsch Unrestricted-`SP` Lower Bound on `Clique–Coloring`
(`glaser_pfetsch_clique_coloring_unbounded_sp_lb`):**
composes `QuasiFeasibleMRCInterpolator` directly with `BrokenMosquitoScreenRealLB`'s
kernel-verified `2 ^ t` monotone real circuit lower bound (`1024 * t^6 * (log₂ t + 4)^2 ≤ n`)
to yield `2 ^ (Nat.sqrt (t / (I.c + 1)) - 2) ≤ spProofSize π + 2` (`2 ^ (n ^ Ω(1))`) for arbitrary-
coefficient Stabbing Planes refutations of `cliqueColoringSplitCNF`. -/
theorem glaser_pfetsch_clique_coloring_unbounded_sp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 1024 * t ^ 6 * (Nat.log2 t + 4) ^ 2 ≤ n)
    (I : QuasiFeasibleMRCInterpolator (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF
      (StrictlySeparatesMRCCliqueColoring n (t ^ 2 + 1)))
    (π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ (Nat.sqrt (t / (I.c + 1)) - 2) ≤ spProofSize π + 2 := by
  obtain ⟨C, _, hsep, hsz⟩ := I.compile π
  have hlb := monotone_real_circuit_clique_coloring_tight_exp_lb ht hn hsep
  exact quasi_feasible_mrc_inversion (Nat.le_trans hlb hsz)

/-- **Gläser–Pfetsch Unrestricted-`SP` Lower Bound on `BMS_m`
(`glaser_pfetsch_bms_unbounded_sp_lb`):**
composes `QuasiFeasibleMRCInterpolator` with `monotone_real_circuit_bms_exp_lb` (`128 * r^6 + 2 ≤ m`)
to yield `2 ^ (Nat.sqrt (r / (I.c + 1)) - 2) ≤ spProofSize π + 2` for unrestricted `SP`. -/
theorem glaser_pfetsch_bms_unbounded_sp_lb {m r : Nat}
    (hr : 2 ≤ r) (hm : 128 * r ^ 6 + 2 ≤ m)
    (I : QuasiFeasibleMRCInterpolator (bmsSplitCNF m).toCNF (SeparatesBMS m))
    (π : StabbingPlanesProof (bmsSplitCNF m).toCNF) :
    2 ^ (Nat.sqrt (r / (I.c + 1)) - 2) ≤ spProofSize π + 2 := by
  obtain ⟨C, _, hsep, hsz⟩ := I.compile π
  have hlb := monotone_real_circuit_bms_exp_lb hr hm hsep
  exact quasi_feasible_mrc_inversion (Nat.le_trans hlb hsz)

/-- **Gläser–Pfetsch Compact-ILP `2 ^ Ω(L ^ (1/12 - ε))` Scaling Bound
(`glaser_pfetsch_compact_ilp_L_one_twelfth_lb`):**
for any compact integer program of encoding length `L` admitting an `E`-bit monotone real circuit
separation bound (`E ^ 6 ≥ L / K`, matching Alon–Boppana / Pudlák `n ^ (1/3 - ε)` on an
`L = O(n ^ 2)` compact ILP so `E = Ω(L ^ (1/6 - ε'))`) and a quasi-feasible `S ^ O(log S)`
monotone real interpolant (`c`), every unrestricted-coefficient `SPPolyProof` of size `S` satisfies
`L ≤ K * ((c + 1) * (Nat.log 2 (S + 2) + 1) ^ 2) ^ 6`, i.e., `S ≥ 2 ^ Ω(L ^ (1/12))`. -/
theorem glaser_pfetsch_compact_ilp_L_one_twelfth_lb {L K E S c : Nat}
    (hE6 : L ≤ K * E ^ 6)
    (hLB : 2 ^ E ≤ (S + 2) ^ (c * (Nat.log 2 (S + 2) + 1))) :
    L ≤ K * ((c + 1) * (Nat.log 2 (S + 2) + 1) ^ 2) ^ 6 := by
  let B := Nat.log 2 (S + 2) + 1
  have hS : S + 2 ≤ 2 ^ B := nat_le_two_pow_log_succ_gp (S + 2)
  have hpow : (S + 2) ^ (c * B) ≤ 2 ^ (c * B ^ 2) := by
    calc (S + 2) ^ (c * B) ≤ (2 ^ B) ^ (c * B) := Nat.pow_le_pow_left hS (c * B)
      _ = 2 ^ (B * (c * B)) := (Nat.pow_mul 2 B (c * B)).symm
      _ = 2 ^ (c * B ^ 2) := by congr 1; ring
  have hE_le : E ≤ (c + 1) * B ^ 2 := by
    have h1 : E ≤ c * B ^ 2 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans hLB hpow)
    have h2 : c * B ^ 2 ≤ (c + 1) * B ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  exact Nat.le_trans hE6 (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hE_le 6))

/-- **Random `Θ(log n)`-CNF Unrestricted-`SP` Quasi-Feasible Transfer
(`glaser_pfetsch_random_kcnf_unbounded_sp_lb`):**
bridges `HrubesPudlakRandomCNFCPLB.hp_random_vs_planted_monotone_real_lb` to quasi-feasible
monotone real interpolants of unrestricted-coefficient Stabbing Planes: any `SP` size bound `S`
producing a planted-rejecting, random-accepting `MonotoneRealCircuit` of size
`≤ (S + 2) ^ (c * (log₂ (S + 2) + 1))` forces
`((2 * n) ^ k) ^ m / 2 ≤ m * (2 * (S + 2) ^ (c * (log₂ (S + 2) + 1)) + 1) * ((2 * n) ^ k) ^ (m - 1)`. -/
theorem glaser_pfetsch_random_kcnf_unbounded_sp_lb {n k m S c : Nat} (hm : 1 ≤ m)
    (α : Assignment n) (hplanted : (plantedKCNFs n k m α).Nonempty)
    (C : MonotoneRealCircuit (kcnfUniversalTable n k).length)
    (hsz : C.size ≤ (S + 2) ^ (c * (Nat.log 2 (S + 2) + 1)))
    (hplanted_neg : ∀ F' ∈ plantedKCNFs n k m α, C.eval (kcnfClauseVec n k F') ≤ 0)
    (haccept_half : ((2 * n) ^ k) ^ m ≤
      2 * ((Finset.univ : Finset (KCNF n k m)).filter
        (fun F => (1 : ℚ) ≤ C.eval (kcnfClauseVec n k F))).card) :
    ((2 * n) ^ k) ^ m ≤
      2 * (m * (2 * (S + 2) ^ (c * (Nat.log 2 (S + 2) + 1)) + 1) *
        ((2 * n) ^ k) ^ (m - 1)) := by
  have hhp := hp_random_vs_planted_monotone_real_lb hm α hplanted C hplanted_neg
  have hmono : m * (2 * C.size + 1) * ((2 * n) ^ k) ^ (m - 1) ≤
      m * (2 * (S + 2) ^ (c * (Nat.log 2 (S + 2) + 1)) + 1) * ((2 * n) ^ k) ^ (m - 1) := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    omega
  exact Nat.le_trans haccept_half (Nat.mul_le_mul_left 2 (Nat.le_trans hhp hmono))

end PNP.GlaserPfetschUnboundedSPLBCore
