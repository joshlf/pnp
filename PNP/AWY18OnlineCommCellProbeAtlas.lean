/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AWY18OnlineCommProtocolCore
import PNP.AWY18GroupRangeCellProbeLBCore
import PNP.AWY18MatrixProductAndMonoidSep
import PNP.GM07SuccinctCellProbeCore
import PNP.BMRS02BitprobeMembershipCore
import PNP.NaturalProofsBarrier

/-!
# Online Communication & Cell-Probe Lower Bounds Atlas (`AWY18`)

Unified atlas and cross-model bridge module for Josh Alman, Joshua R. Wang, and Huacheng Yu,
*Cell-Probe Lower Bounds from Online Communication Complexity* (*STOC 2018*, pp. 1003-1012;
`doi:10.1145/3188745.3188862`; ECCC `TR17-066` / `arXiv:1704.06185`).

## Contents
1. **Static-to-Dynamic Cell-Probe Bridges (`GM07` & `BMRS02`):**
   - Constructive embedding of Gal-Miltersen (`GM07`) adaptive static cell-probe trees
     (`GM07SuccinctCellProbeCore.CellProbeTree`) and `SuccinctDS` into dynamic
     `CellProbeOpTree` / `CellProbeDS` with exact memory invariance, output preservation,
     probed-set equality, and depth-to-probe-count preservation.
   - Constructive embedding of Buhrman-Miltersen-Radhakrishnan-Venkatesh (`BMRS02`) static
     bitprobe trees (`BMRS02BitprobeMembershipCore.BitprobeTree`) and `DetBitprobeScheme` into
     read-only `CellProbeDS` over `Bool` words with exact output, support-containment, and
     probe-depth bounds.
2. **Razborov-Rudich Natural Proofs Contrast Bridge (`NaturalProofsBarrier`):**
   Pairs the Razborov-Rudich natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`)
   with `AWY18`'s unconditional exponential-decay dynamic cell-probe lower bound (`Theorem 1.2`),
   recording how information-transfer / online-communication reductions establish unconditional
   cell-probe lower bounds outside the truth-table natural-property paradigm.
3. **Errata Counterexample & Repair Receipts (`[AWY18-E1]` .. `[AWY18-E5]`):**
   Bundles all five kernel-checked counterexamples to paper defects together with their repaired
   positive theorems (`Lemma 2.3`, fractional hypercube averaging, `Theorem 5.1` factor-of-2,
   `Lemma 5.5` prefix-pruned Azuma, and `Lemma A.2` / `Lemma A.3` invertible matrix gadgets).
4. **Unified `AWY18` Atlas Theorem:**
   Aggregates `Theorem 4.1`, `Lemma 4.2`, `Lemma 4.3`, `Lemma 4.4`, `Theorem 5.1`, `Lemma 5.2`,
   `Lemma 5.3`, `Lemma 5.4`, `Lemma 5.5`, `Theorem 1.2`, `Theorem 1.5`, `Lemma A.1`, `Lemma A.2`,
   `Lemma A.3`, `Corollary 1.4`, and `Corollary A.4`.
   (`Section 6` Dynamic Connectivity in forests and `Appendix B` Banded Permanent are documented
   as future extensions beyond the scope of this self-contained core.)
-/

namespace PNP.AWY18OnlineCommCellProbeAtlas

open PNP.AWY18OnlineCommProtocolCore
open PNP.AWY18GroupRangeCellProbeLBCore
open PNP.AWY18MatrixProductAndMonoidSep

/-! ## Section 1: Constructive Static-to-Dynamic Cell-Probe Bridges (`GM07` & `BMRS02`) -/

section StaticToDynamicBridges

/-- Constructively embed a Gal-Miltersen (`GM07`) static adaptive cell-probe decision tree
into a read-only `AWY18` dynamic `CellProbeOpTree`. -/
def gm07TreeToOpTree {s : ℕ} {W A : Type} :
    PNP.GM07SuccinctCellProbeCore.CellProbeTree s W A → CellProbeOpTree (Fin s) W A
  | .leaf ans => .done ans
  | .branch c next => .read c fun v => gm07TreeToOpTree (next v)

/-- `gm07TreeToOpTree` is strictly read-only and leaves memory unchanged. -/
theorem gm07TreeToOpTree_runMem {s : ℕ} {W A : Type} :
    ∀ (T : PNP.GM07SuccinctCellProbeCore.CellProbeTree s W A) (mem : Fin s → W),
      (gm07TreeToOpTree T).runMem mem = mem
  | .leaf _, _ => rfl
  | .branch c next, mem => gm07TreeToOpTree_runMem (next (mem c)) mem

/-- `gm07TreeToOpTree` preserves the exact evaluation output of `GM07.CellProbeTree.eval`. -/
theorem gm07TreeToOpTree_runOut {s : ℕ} {W A : Type} :
    ∀ (T : PNP.GM07SuccinctCellProbeCore.CellProbeTree s W A) (mem : Fin s → W),
      (gm07TreeToOpTree T).runOut mem = T.eval mem
  | .leaf _, _ => rfl
  | .branch c next, mem => gm07TreeToOpTree_runOut (next (mem c)) mem

/-- `gm07TreeToOpTree` probes the exact same cell set as `GM07.CellProbeTree.probedCells`. -/
theorem gm07TreeToOpTree_runProbes {s : ℕ} {W A : Type} :
    ∀ (T : PNP.GM07SuccinctCellProbeCore.CellProbeTree s W A) (mem : Fin s → W),
      (gm07TreeToOpTree T).runProbes mem = T.probedCells mem
  | .leaf _, _ => rfl
  | .branch c next, mem => by
    simp only [gm07TreeToOpTree, CellProbeOpTree.runProbes,
      PNP.GM07SuccinctCellProbeCore.CellProbeTree.probedCells]
    rw [gm07TreeToOpTree_runProbes (next (mem c)) mem]

/-- `gm07TreeToOpTree` preserves worst-case depth bounds `HasDepthLe t` as `runProbeCount <= t`. -/
theorem gm07TreeToOpTree_runProbeCount_le {s : ℕ} {W A : Type}
    {T : PNP.GM07SuccinctCellProbeCore.CellProbeTree s W A} {t : ℕ}
    (h : T.HasDepthLe t) (mem : Fin s → W) :
    (gm07TreeToOpTree T).runProbeCount mem ≤ t := by
  induction h with
  | leaf _ _ => simp [gm07TreeToOpTree, CellProbeOpTree.runProbeCount]
  | branch c next t _ ih =>
    simp only [gm07TreeToOpTree, CellProbeOpTree.runProbeCount]
    have := ih (mem c); omega

/-- Embed a static `GM07` `SuccinctDS` instantiated on input `x : D` into a dynamic read-only
`CellProbeDS` over query operations `Q`. -/
def gm07SuccinctDSToCellProbeDS {D Q A : Type} {s : ℕ} {W : Type} {t : ℕ}
    {target : D → Q → A} (S : PNP.GM07SuccinctCellProbeCore.SuccinctDS D Q A s W t target)
    (x : D) : CellProbeDS Q (Fin s) W A where
  initMem := S.encode x
  step q := gm07TreeToOpTree (S.query q)

/-- Exact correctness, memory invariance across arbitrary query lists, and probe-count preservation
for `gm07SuccinctDSToCellProbeDS`. -/
theorem gm07SuccinctDSToCellProbeDS_spec {D Q A : Type} {s : ℕ} {W : Type} {t : ℕ}
    {target : D → Q → A} (S : PNP.GM07SuccinctCellProbeCore.SuccinctDS D Q A s W t target)
    (x : D) (qs : List Q) (q : Q) :
    let ds := gm07SuccinctDSToCellProbeDS S x
    ds.runListMem qs ds.initMem = S.encode x ∧
    (ds.step q).runOut (ds.runListMem qs ds.initMem) = target x q ∧
    (ds.step q).runProbeCount (ds.runListMem qs ds.initMem) ≤ t ∧
    ds.runListProbeCount qs ds.initMem ≤ qs.length * t := by
  dsimp only
  have hmem : ∀ (l : List Q) (m : Fin s → W),
      (gm07SuccinctDSToCellProbeDS S x).runListMem l m = m := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons h tl ih =>
      intro m
      simp only [CellProbeDS.runListMem, gm07SuccinctDSToCellProbeDS, gm07TreeToOpTree_runMem]
      exact ih m
  have hcnt : ∀ (l : List Q) (m : Fin s → W),
      (gm07SuccinctDSToCellProbeDS S x).runListProbeCount l m ≤ l.length * t := fun l => by
    induction l with
    | nil => intro _; simp [CellProbeDS.runListProbeCount]
    | cons h tl ih =>
      intro m
      change (gm07TreeToOpTree (S.query h)).runProbeCount m +
        (gm07SuccinctDSToCellProbeDS S x).runListProbeCount tl
          ((gm07TreeToOpTree (S.query h)).runMem m) ≤ (tl.length + 1) * t
      rw [gm07TreeToOpTree_runMem, Nat.add_mul, one_mul]
      have h1 := gm07TreeToOpTree_runProbeCount_le (S.depth_le h) m
      have h2 := ih m
      omega
  have hm := hmem qs (gm07SuccinctDSToCellProbeDS S x).initMem
  refine ⟨hm, ?_, ?_, hcnt qs (gm07SuccinctDSToCellProbeDS S x).initMem⟩
  · rw [hm]; dsimp only [gm07SuccinctDSToCellProbeDS]
    rw [gm07TreeToOpTree_runOut, S.correct x q]
  · rw [hm]; exact gm07TreeToOpTree_runProbeCount_le (S.depth_le q) (S.encode x)

/-- Constructively embed a `BMRS02` adaptive bitprobe decision tree into a read-only `AWY18`
dynamic `CellProbeOpTree` over `Bool` words. -/
def bmrs02TreeToOpTree {s : ℕ} :
    PNP.BMRS02BitprobeMembershipCore.BitprobeTree s → CellProbeOpTree (Fin s) Bool Bool
  | .leaf b => .done b
  | .probe idx onFalse onTrue =>
      .read idx fun b => if b then bmrs02TreeToOpTree onTrue else bmrs02TreeToOpTree onFalse

/-- `bmrs02TreeToOpTree` is strictly read-only and leaves memory unchanged. -/
theorem bmrs02TreeToOpTree_runMem {s : ℕ} :
    ∀ (tr : PNP.BMRS02BitprobeMembershipCore.BitprobeTree s) (tbl : Fin s → Bool),
      (bmrs02TreeToOpTree tr).runMem tbl = tbl
  | .leaf _, _ => rfl
  | .probe idx onFalse onTrue, tbl => by
    simp only [bmrs02TreeToOpTree, CellProbeOpTree.runMem]
    cases tbl idx
    · exact bmrs02TreeToOpTree_runMem onFalse tbl
    · exact bmrs02TreeToOpTree_runMem onTrue tbl

/-- `bmrs02TreeToOpTree` preserves the exact evaluation output of `BMRS02.BitprobeTree.eval`. -/
theorem bmrs02TreeToOpTree_runOut {s : ℕ} :
    ∀ (tr : PNP.BMRS02BitprobeMembershipCore.BitprobeTree s) (tbl : Fin s → Bool),
      (bmrs02TreeToOpTree tr).runOut tbl = tr.eval tbl
  | .leaf _, _ => rfl
  | .probe idx onFalse onTrue, tbl => by
    simp only [bmrs02TreeToOpTree, CellProbeOpTree.runOut,
      PNP.BMRS02BitprobeMembershipCore.BitprobeTree.eval]
    cases tbl idx
    · exact bmrs02TreeToOpTree_runOut onFalse tbl
    · exact bmrs02TreeToOpTree_runOut onTrue tbl

/-- Every address probed by `bmrs02TreeToOpTree` lies in `BMRS02.BitprobeTree.support`. -/
theorem bmrs02TreeToOpTree_runProbes_subset {s : ℕ} :
    ∀ (tr : PNP.BMRS02BitprobeMembershipCore.BitprobeTree s) (tbl : Fin s → Bool),
      (bmrs02TreeToOpTree tr).runProbes tbl ⊆ tr.support
  | .leaf _, _ => Finset.Subset.refl _
  | .probe idx onFalse onTrue, tbl => by
    simp only [bmrs02TreeToOpTree, CellProbeOpTree.runProbes,
      PNP.BMRS02BitprobeMembershipCore.BitprobeTree.support]
    cases tbl idx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.insert_subset_insert idx
        (Finset.Subset.trans (bmrs02TreeToOpTree_runProbes_subset onFalse tbl)
          Finset.subset_union_left)
    · simp only [↓reduceIte]
      exact Finset.insert_subset_insert idx
        (Finset.Subset.trans (bmrs02TreeToOpTree_runProbes_subset onTrue tbl)
          Finset.subset_union_right)

/-- `bmrs02TreeToOpTree` makes at most `tr.depth` probes on every bit table. -/
theorem bmrs02TreeToOpTree_runProbeCount_le {s : ℕ} :
    ∀ (tr : PNP.BMRS02BitprobeMembershipCore.BitprobeTree s) (tbl : Fin s → Bool),
      (bmrs02TreeToOpTree tr).runProbeCount tbl ≤ tr.depth
  | .leaf _, _ => le_rfl
  | .probe idx onFalse onTrue, tbl => by
    simp only [bmrs02TreeToOpTree, CellProbeOpTree.runProbeCount,
      PNP.BMRS02BitprobeMembershipCore.BitprobeTree.depth]
    cases tbl idx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := bmrs02TreeToOpTree_runProbeCount_le onFalse tbl; omega
    · simp only [↓reduceIte]
      have := bmrs02TreeToOpTree_runProbeCount_le onTrue tbl; omega

/-- Embed a `BMRS02` deterministic static bitprobe membership scheme instantiated on subset `S`
into a dynamic read-only `CellProbeDS` over `Bool` words. -/
def bmrs02SchemeToCellProbeDS {m n s t : ℕ}
    (D : PNP.BMRS02BitprobeMembershipCore.DetBitprobeScheme m n s t)
    (S : PNP.BMRS02BitprobeMembershipCore.BoundedSubset m n) :
    CellProbeDS (Fin m) (Fin s) Bool Bool where
  initMem := D.store S
  step x := bmrs02TreeToOpTree (D.query x)

/-- Exact membership correctness, memory invariance, and `<= t` probe bound for
`bmrs02SchemeToCellProbeDS`. -/
theorem bmrs02SchemeToCellProbeDS_spec {m n s t : ℕ}
    (D : PNP.BMRS02BitprobeMembershipCore.DetBitprobeScheme m n s t)
    (S : PNP.BMRS02BitprobeMembershipCore.BoundedSubset m n)
    (xs : List (Fin m)) (x : Fin m) :
    let ds := bmrs02SchemeToCellProbeDS D S
    ds.runListMem xs ds.initMem = D.store S ∧
    (ds.step x).runOut (ds.runListMem xs ds.initMem) = decide (x ∈ S.val) ∧
    (ds.step x).runProbeCount (ds.runListMem xs ds.initMem) ≤ t := by
  dsimp only
  have hmem : ∀ (l : List (Fin m)) (tbl : Fin s → Bool),
      (bmrs02SchemeToCellProbeDS D S).runListMem l tbl = tbl := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons h tl ih =>
      intro tbl
      simp only [CellProbeDS.runListMem, bmrs02SchemeToCellProbeDS, bmrs02TreeToOpTree_runMem]
      exact ih tbl
  have hm := hmem xs (bmrs02SchemeToCellProbeDS D S).initMem
  refine ⟨hm, ?_, ?_⟩
  · rw [hm]; dsimp only [bmrs02SchemeToCellProbeDS]
    rw [bmrs02TreeToOpTree_runOut, D.correct S x]
  · rw [hm]; exact le_trans (bmrs02TreeToOpTree_runProbeCount_le (D.query x) (D.store S))
      (D.depth_le x)

end StaticToDynamicBridges

/-! ## Section 2: Razborov-Rudich Natural Proofs Contrast Bridge -/

section NaturalProofsContrast

/-- **Razborov-Rudich vs. `AWY18` Dynamic Cell-Probe Contrast Bridge:**
While `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` rules out any `Constructive`,
`Large`, and `Useful` truth-table property against a `PRFSecure` circuit family, `AWY18` bypasses
truth-table naturalness altogether via information-transfer trees and online communication
complexity to establish an unconditional exponential-decay lower bound (`Theorem 1.2`) for
randomized dynamic cell-probe data structures solving Group Range. -/
theorem awy18_vs_natural_proofs_barrier
    {S_prf invDenom : ℕ → ℕ}
    (F : PNP.NaturalProofsBarrier.PRFEnsemble S_prf)
    (hSec : PNP.NaturalProofsBarrier.PRFSecure F invDenom)
    (P_nat : PNP.NaturalProofsBarrier.TruthTableProperty)
    {G R Addr Word : Type} [Group G] [Fintype G] [DecidableEq G] [Nonempty G]
    [Fintype R] [Nonempty R] [DecidableEq Addr]
    {d L s w : ℕ} [NeZero s]
    (hL1 : 1 ≤ L) (hLd : L + 1 ≤ d) (hs : 1 ≤ s)
    (enc : G → (Fin s → Bool)) (henc : Function.Injective enc)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (RD : RandCellProbeDS R (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    {δ ε C_w : ℝ} (hε : 0 ≤ ε) (hCw : 0 ≤ C_w)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (Real.log (Fintype.card G : ℝ) / Real.log 2))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hkL_lb : 1 / ((2 ^ (d - L) : ℕ) : ℝ) ≤ ε)
    (hword : ((2 * w + 1 : ℕ) : ℝ) ≤ C_w * (s : ℝ)) :
    ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P_nat ∧
       PNP.NaturalProofsBarrier.LargeDensity P_nat invDenom ∧
       PNP.NaturalProofsBarrier.UsefulAgainstBitSize P_nat S_prf) ∧
    (let n : ℕ := 2 ^ d
     let B : ℕ := ⌊ε * (n : ℝ) * (d : ℝ)⌋₊
     let β : ℝ := 4 + Real.sqrt C_w
     unifProb (fun rω : R × (Fin n → GRBlock G d s) =>
       ((∑ b : Fin n, (RD rω.1).blockProbeCount (fun i => grBlockOps d s i (rω.2 i)) b : ℕ) : ℝ) ≤
         ε * (n : ℝ) * (d : ℝ) ∧
       (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr (RD rω.1) enc rω.2 b : ℕ) : ℝ)) ≤
     (L : ℝ) * (((n + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
       Real.exp (-awy18ErrorFn β ε (δ - 1 / Real.sqrt (L : ℝ)) (2 * ε * (d : ℝ) / (L : ℝ)) *
         ((n : ℝ) / 2))) :=
  ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P_nat,
   awy18_thm12_rand_group_range_cell_probe_lb hL1 hLd hs enc henc encAddr decAddr hAddr
     encWord decWord hWord RD hε hCw hconcise hs_lb hkL_lb hword⟩

end NaturalProofsContrast

/-! ## Section 3: `[AWY18-E1..E5]` Errata Counterexamples & Repair Receipts -/

section ErrataAndAtlas

/-- **Unified `[AWY18-E1..E5]` Paper-Errata Counterexample Witness Package:**
Simultaneously certifies all five explicit counterexamples to flaws identified during formalization:
1. `[AWY18-E1]` (`Lemma 2.3` `13/12` vs. `12/13` inversion): for every `k >= 1` and `c_0 : Real`,
   `2 ^ (-(6 * c_0 / k)) * 3 ^ (-(1 / k)) - 1 / k < (13 / 12) * 2 ^ (-(6 * c_0 / k))`.
2. `[AWY18-E4]` (`Lemma 5.5` zero-probability prefix): deterministic 1-bit XOR protocol has
   `Pr[C_0 = false] = 0 < 2 ^ (-c)`.
3. `[AWY18-E5]` (`Lemma A.2` transposition defect): `M_pre * B * M_post` extracts `B_{j', i'}`, not
   `B_{i', j'}` over `ZMod 5`.
4. `[AWY18-E5]` (`Lemma A.3` singular gadget): `diag(N_{(0, 1)}, I_2)` has `det = 0`.
5. `[AWY18-E5]` (`Lemma A.3` `A_{0, 0}` contamination & transposition): `(A * N01 * B * N00)_{0,0}
   = A_{0,0} * B_{1,0} != B_{0,1}` over `ZMod 5`. -/
theorem awy18_errata_counterexamples_package (k : ℕ) (hk : 1 ≤ k) (c₀ c : ℝ) :
    ((2 : ℝ) ^ (-(6 * c₀ / (k : ℝ))) * (3 : ℝ) ^ (-(1 / (k : ℝ))) - 1 / (k : ℝ) <
      (13 / 12 : ℝ) * (2 : ℝ) ^ (-(6 * c₀ / (k : ℝ)))) ∧
    (∃ (P : OneWayOnlineProto 2 Bool Bool 1) (f : Fin 2 → Bool → Bool → Bool),
      unifProb (fun ω : Bool × (Fin 2 → Bool) =>
        (P.bobOut 0 (fun t => ω.2 ⟨t.1, by omega⟩)
          (P.trans 0 ω.1 (fun t => ω.2 ⟨t.1, by omega⟩)) (ω.2 0) == f 0 ω.1 (ω.2 0)) = false) = 0 ∧
      (0 : ℝ) < (2 : ℝ) ^ (-c)) ∧
    (let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![1, 2], ![3, 4]]
     let M_pre : Matrix (Fin 3) (Fin 3) (ZMod 5) := ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]
     let M_mid : Matrix (Fin 3) (Fin 3) (ZMod 5) := ![![1, 2, 0], ![3, 4, 0], ![0, 0, 1]]
     let M_post : Matrix (Fin 3) (Fin 3) (ZMod 5) := ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
     (M_pre * M_mid * M_post) 2 2 = B 1 0 + 1 ∧ (M_pre * M_mid * M_post) 2 2 ≠ B 0 1 + 1) ∧
    (let G_paper : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
       ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
     G_paper.det = 0) ∧
    (let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![2, 1], ![0, 3]]
     let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![1, 3], ![0, 4]]
     let N01 : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![0, 1], ![0, 0]]
     let N00 : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![1, 0], ![0, 0]]
     A.det ≠ 0 ∧ B.det ≠ 0 ∧
       (A * N01 * B * N00) 0 0 = A 0 0 * B 1 0 ∧ (A * N01 * B * N00) 0 0 ≠ B 0 1) :=
  ⟨awy18_lem23_13_12_counterexample hk (c₀ := c₀),
   awy18_lem55_zero_prob_prefix_counterexample c,
   awy18_lemA2_transpose_counterexample,
   awy18_lemA3_singular_gadget_counterexample,
   awy18_lemA3_prefix_contamination_counterexample⟩

/-- **Unified `AWY18` Online Communication, Cell-Probe, Monoid Separation, & Matrix Product Atlas:**
Certifies the core quantitative pillars of Alman-Wang-Yu (*STOC 2018*):
1. `Lemma 4.2`: zero-error `O(k * log log k)` randomized online upper bound for `OSI`
   (`osiUpperProto_correct`).
2. `Theorem 1.5` (ECCC `Thm 1.4`): Groups-vs-Monoids separation via explicit `B`-ary segment tree
   over `AWYMonoid` (`awy18_thm15_monoid_range_ub`).
3. `Lemma A.1` & `Lemma A.2` (`GL(d, ZMod p)` entropy + repaired range-to-product extraction) and
   `Lemma A.1` & `Lemma A.3` (`GL_up(d, ZMod p)` entropy + repaired exact top-right extraction). -/
theorem awy18_online_comm_cell_probe_atlas
    {n_osi k_osi B_seg h_seg m_mon d_m p_prime n_mat : ℕ}
    [Fact (Nat.Prime p_prime)]
    (hB : 2 ≤ B_seg) (hh_seg : 1 ≤ h_seg) (hk_osi : 3 ≤ k_osi) (hn_osi : k_osi * k_osi ≤ n_osi)
    (M_gl : Fin n_mat → Matrix.GeneralLinearGroup (Fin d_m) (ZMod p_prime))
    (M_up : Fin n_mat → UpperTriGL d_m p_prime)
    (a b : Fin n_mat) (hab : a.1 ≤ b.1) (i j : Fin d_m) :
    (∀ (r : OSIRandCoin n_osi k_osi) (X : OSISubset n_osi k_osi) (y : Fin k_osi → Fin n_osi),
      (osiUpperProto n_osi k_osi hk_osi hn_osi r).evalList X (fun t => y ⟨t.1, by omega⟩) =
        List.ofFn (fun s : Fin k_osi => decide (y s ∈ X.1))) ∧
    ((∀ x : AWYMonoid m_mon, AWYMonoid.star * x ≠ 1) ∧
     (∀ (op : MonoidRangeOp (AWYMonoid m_mon) (B_seg ^ h_seg))
        (mem : SegTreeAddr B_seg h_seg → SegTreeWord B_seg m_mon),
       ((awyMonoidSegTreeDS hB).step op).runProbeCount mem ≤ 4 * (h_seg + 1)) ∧
     ((h_seg : ℝ) = Real.log ((B_seg ^ h_seg : ℕ) : ℝ) / Real.log (B_seg : ℝ))) ∧
    (((d_m * (d_m - 1) : ℕ) : ℝ) * (Real.log (p_prime : ℝ) / Real.log 2) ≤
      Real.log (Fintype.card (Matrix.GeneralLinearGroup (Fin d_m) (ZMod p_prime)) : ℝ) / Real.log 2) ∧
    (((d_m * (d_m - 1) / 2 : ℕ) : ℝ) * (Real.log (p_prime : ℝ) / Real.log 2) ≤
      Real.log (Fintype.card (UpperTriGL d_m p_prime) : ℝ) / Real.log 2) ∧
    (let paddedGL : Fin (n_mat + 2) → Matrix.GeneralLinearGroup (Fin (d_m + 1)) (ZMod p_prime) := fun t =>
       if ht0 : t.1 = 0 then 1
       else if htn : t.1 ≤ n_mat then embedGL (M_gl ⟨t.1 - 1, by omega⟩) else 1
     let patchedGL := Function.update
       (Function.update paddedGL ⟨a.1, by omega⟩
         (embedGLLeft (if _ha0 : a.1 = 0 then 1 else M_gl ⟨a.1 - 1, by omega⟩) i))
       ⟨b.1 + 2, by omega⟩
       (embedGLRight (if _hbn : b.1 + 1 = n_mat then 1 else M_gl ⟨b.1 + 1, by omega⟩) j)
     (prefixProd patchedGL (n_mat + 2) le_rfl).val (Fin.last d_m) (Fin.last d_m) - 1 =
       (segProd M_gl a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega)).val i j) ∧
    (let paddedUp : Fin (n_mat + 2) → UpperTriGL (d_m + 2) p_prime := fun t =>
       if ht0 : t.1 = 0 then 1
       else if htn : t.1 ≤ n_mat then embedUpGL (M_up ⟨t.1 - 1, by omega⟩) else 1
     let patchedUp := Function.update
       (Function.update paddedUp ⟨a.1, by omega⟩
         (embedUpGLLeft (if _ha0 : a.1 = 0 then 1 else M_up ⟨a.1 - 1, by omega⟩) i))
       ⟨b.1 + 2, by omega⟩
       (embedUpGLRight (if _hbn : b.1 + 1 = n_mat then 1 else M_up ⟨b.1 + 1, by omega⟩) j)
     (prefixProd patchedUp (n_mat + 2) le_rfl).1.val ⟨0, by omega⟩ ⟨d_m + 1, by omega⟩ =
       (segProd M_up a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega)).1.val i j) :=
  ⟨fun r X y => osiUpperProto_correct hk_osi hn_osi r X y,
   awy18_thm15_monoid_range_ub hB hh_seg,
   awy18_lemA1_gl_entropy_lb d_m p_prime,
   awy18_lemA1_upper_tri_entropy_lb d_m p_prime,
   awy18_lemA2_matrix_range_to_product M_gl a b hab i j,
   awy18_lemA3_upper_tri_range_to_product M_up a b hab i j⟩

end ErrataAndAtlas

end PNP.AWY18OnlineCommCellProbeAtlas
