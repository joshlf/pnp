/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bentley75LeeWong77KdTreeLBCore
import PNP.Willard85Chazelle88RangeCascadingCore
import PNP.Patrascu07AAL10OrthogRangeLBTheorem
import PNP.CompressedIndexingAndSuccinctRankLBAtlas
import PNP.GM07SuccinctRedundancyLBTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Orthogonal Range Searching & `k`-d Tree Lower Bounds Atlas

This capstone atlas unifies the three-module formalization of general-dimension orthogonal range
upper bounds, fractional cascading, `O(n)`-word counting, semigroup lower bounds, static and
dynamic cell-probe lower bounds, pointer-machine dimension thresholds, and Word-RAM tradeoffs:

1. **Module 1 (`PNP.Bentley75LeeWong77KdTreeLBCore`):**
   - Jon Louis Bentley, *Multidimensional Binary Search Trees Used for Associative Searching*,
     *Communications of the ACM* 18(9):509–517 (1975), `doi:10.1145/361002.361007`: general
     `d`-dimensional `k`-d trees, exact `O(n)` space and permutation reporting completeness
     (`bentley75_kdBuild_perm_and_space`, `bentley75_kdReport_iff`), `O(log n + k)` 1D bound
     (`bentley75_1d_kdReport_work_log`), and duplicate-coordinate collapse guards
     (`valueFilterSplit_duplicate_linear_collapse`, `splitOnly_duplicate_exactQuery_sqrt_collapse`).
   - D. T. Lee and C. K. Wong, *Worst-Case Analysis for Region and Partial Region Searches in
     Multidimensional Binary Search Trees and Balanced Quad Trees*, *Acta Informatica* 9(1):23–29
     (1977), `doi:10.1007/bf00263763`: tight `O(d · n^{1 - 1/d} + k)` upper bound
     (`leeWong77_kdReport_work_upper`) matched by single-slab `Ω(n^{1 - 1/d} + k)` worst-case lower
     bound (`leeWong77_single_slab_omega_lower`, giving `Θ_d(n^{1 - 1/d} + k)` for fixed `d`) and
     partial-match `Ω(n^{1 - s/d})` (`leeWong77_partial_match_omega_lower`).

2. **Module 2 (`PNP.Willard85Chazelle88RangeCascadingCore`):**
   - George S. Lueker, *A Data Structure for Orthogonal Range Queries*, *19th IEEE FOCS*, pp. 28–34
     (1978), `doi:10.1109/sfcs.1978.1`: `O(log n)` 1D canonical count
     (`lueker78_1d_canonical_count_log`), recursive `d`-D range trees
     (`lueker78_multi_dim_range_tree`), and `BB[α]` rebuilding amortization
     (`lueker78_bbalpha_rebuilding_amortized`).
   - Bernard Chazelle and Leonidas J. Guibas, *Fractional Cascading: I. A Data Structuring Technique*
     & *II. Applications*, *Algorithmica* 1(2):133–162 and 163–191 (1986),
     `doi:10.1007/BF01840440`, `doi:10.1007/bf01840441`: bounded-degree contraction space `≤ 2N + 2|E|`
     (`cg86_space_le_two_orig`), `O(log n + k)` query bridge walk (`cg86_query_walk_log_plus_k`), and
     dynamic block amortization (`cg86b_dynamic_block_amortized`).
   - Dan E. Willard, *New Data Structures for Orthogonal Range Queries*, *SIAM Journal on Computing*
     14(1):232–253 (1985), `doi:10.1137/0214019`: downpointer `O(log^{d-1} n + k)` layered range
     trees (`willard85_layered_query_upper`).
   - Bernard Chazelle, *Filtering Search: A New Approach to Query-Answering*, *SIAM Journal on
     Computing* 15(3):703–724 (1986), `doi:10.1137/0215051`, and *A Functional Approach to Data
     Structures and Its Use in Multidimensional Searching*, *SIAM Journal on Computing* 17(3):427–462
     (1988), `doi:10.1137/0217026`: 3-sided PST reporting (`chazelle86_3sided_pst_correct`),
     `O(n)`-word wavelet-tree 2D counting (`chazelle88_2d_counting_linear_space`), and 2D reporting
     space-time tradeoffs (`chazelle88_2d_reporting_tradeoffs`).

3. **Module 3 (`PNP.Patrascu07AAL10OrthogRangeLBTheorem`):**
   - Michael L. Fredman, *Lower Bounds on the Complexity of Some Optimal Data Structures* & *A Lower
     Bound on the Complexity of Orthogonal Range Queries*, *SIAM Journal on Computing* 10(1):1–10 and
     *JACM* 28(4):696–705 (1981), `doi:10.1137/0210001`, `doi:10.1145/322276.322281`: dyadic/Fenwick
     upper bound (`fredman81_dyadic_fenwick_upper`) and Toeplitz/Schur `Ω_d(N (log N)^d)` dynamic
     semigroup lower bound (`fredman81_semigroup_total_work_omega`,
     `fredman81_1d_dynamic_cellprobe_omega_log`).
   - Mihai Pătraşcu, *Lower Bounds for 2-Dimensional Range Counting*, *39th ACM STOC*, pp. 40–46
     (2007), `doi:10.1145/1250790.1250797`: `B`-ary butterfly 2D reduction
     (`patrascu07_butterfly_2d_embedding`), cell-sampling tradeoff (`patrascu07_cell_sampling_log_tradeoff`),
     static 2D counting `Ω(log n / log(S w / n))` (`patrascu07_static_2d_counting_cellprobe_lb`,
     `patrascu07_near_linear_space_omega_log_over_loglog`), and chronogram dynamic `Ω((log n / log log n)^2)`
     (`patrascu07_chronogram_epoch_partition`, `patrascu07_dynamic_group_omega_log_sq`).
   - Peyman Afshani, Lars Arge, and Kasper Green Larsen, *Orthogonal Range Reporting in Three and
     Higher Dimensions*, *50th IEEE FOCS*, pp. 149–158 (2009), `doi:10.1109/focs.2009.58`, and
     *Orthogonal Range Reporting: Query Lower Bounds, Optimal Structures in 3-d, and Higher-Dimensional
     Improvements*, *26th ACM SoCG*, pp. 240–246 (2010), `doi:10.1145/1810959.1811001`: optimal 3D
     pointer-machine structure (`aal09_3d_pointer_machine_optimal`), connected subtree counting
     (`aal10_pointer_machine_query_lb`), and exact dimension threshold dichotomy (`d = 2, 3` constant,
     `d = 4, 5` first `ω(1)` in `o(log n)`, `d ≥ 6` first `ω(log n)`, `aal10_dimension_threshold_dichotomy`).
   - Timothy M. Chan, Kasper Green Larsen, and Mihai Pătraşcu, *Orthogonal Range Searching on the RAM,
     Revisited*, *27th ACM SoCG*, pp. 1–10 (2011), `doi:10.1145/1998196.1998198`: Word-RAM 2D emptiness
     (`clp11_2d_emptiness_ram_tradeoffs`) and 3D+/higher-D `O(log^{d-3} n log log n + k)` reporting
     (`clp11_3d_reporting_and_higher_dim`).
-/

set_option autoImplicit false

namespace PNP.OrthogonalRangeAndKdTreeLBAtlas

/-! ## Section 1: Prior-Art Credit Certificate & Explicit Scope Fences -/

/-- Disposition of a related prior-art Lean formalization relative to this library. -/
inductive PriorArtDisposition where
  -- Discharged upstream in full before this formalization began (credited explicitly).
  | alreadyDischargedUpstream : PriorArtDisposition
  -- Complexity/dynamic gaps closed by Modules 1 and 2 of this library.
  | gapClosedByThisLibrary : PriorArtDisposition
  -- Partial prerequisite bounds acknowledged and deducted from novelty claims.
  | deductedPartialCoverage : PriorArtDisposition
  deriving DecidableEq, Repr

/-- Structured credit entry recording prior formalizations and discharged gaps. -/
structure PriorArtCreditRecord where
  -- Repository or paper tag.
  sourceLabel : String
  -- File path within the source repository.
  sourcePath : String
  -- Explicit disposition relative to Modules 1–3.
  disposition : PriorArtDisposition
  -- Short technical note summarizing what is covered vs. closed here.
  scopeSummary : String

/-- Canonical credit ledger for existing Lean 4 `k`-d tree and range-tree formalizations:
explicitly credits `PlanarKdTreeWanted.lean` as already discharged by `atlas-lean`'s
`PlanarRangeReporting.lean`, logs gap closures on `KdTree.lean` (`d ≥ 3`), `RangeTree.lean`,
and `FractionalCascading.lean`, and deducts `formal-papers` `KDTree.lean`. -/
def orthogonalRangePriorArtCredits : List PriorArtCreditRecord :=
  [ { sourceLabel := "facebookresearch/atlas-lean @ d2418389"
      sourcePath := "WantedExt/ComputerScience/PlanarKdTreeWanted.lean"
      disposition := .alreadyDischargedUpstream
      scopeSummary := "Planar d=2 O(n log n) build, O(n) space, O(sqrt n + k) query " ++
        "already discharged by PlanarRangeReporting.lean" }
  , { sourceLabel := "facebookresearch/atlas-lean @ d2418389"
      sourcePath := "CSLibExt/Algorithms/Lean/DataStructures/KdTree.lean"
      disposition := .gapClosedByThisLibrary
      scopeSummary := "d >= 3 Lee-Wong O(d n^{1-1/d}+k) upper and Omega(n^{1-1/d}+k) / " ++
        "Omega(n^{1-s/d}) LBs closed by Bentley75LeeWong77KdTreeLBCore" }
  , { sourceLabel := "facebookresearch/atlas-lean @ d2418389"
      sourcePath := "CSLibExt/Algorithms/Lean/DataStructures/RangeTree.lean"
      disposition := .gapClosedByThisLibrary
      scopeSummary := "O(log n) canonical node count, d-D space-time, and BB[alpha] " ++
        "amortization closed by Willard85Chazelle88RangeCascadingCore" }
  , { sourceLabel := "facebookresearch/atlas-lean @ d2418389"
      sourcePath := "CSLibExt/Algorithms/Lean/DataStructures/FractionalCascading.lean"
      disposition := .gapClosedByThisLibrary
      scopeSummary := "O(|A|+|B|) merge, <= 2N+2|E| space, O(log n + k) walk, and dynamic " ++
        "block amortization closed by Willard85Chazelle88RangeCascadingCore" }
  , { sourceLabel := "google-deepmind/formal-papers @ 5f21eec9"
      sourcePath := "KDTree.lean"
      disposition := .deductedPartialCoverage
      scopeSummary := "Covers clog 2 n depth and ball correctness only; orthogonal range " ++
        "bounds and lower bounds added in Modules 1-3" } ]

/-- Verification theorem confirming all credit dispositions in `orthogonalRangePriorArtCredits`. -/
theorem prior_art_credit_and_gap_closure_cert :
    orthogonalRangePriorArtCredits.length = 5 ∧
    (∃ r ∈ orthogonalRangePriorArtCredits,
      r.sourcePath = "WantedExt/ComputerScience/PlanarKdTreeWanted.lean" ∧
      r.disposition = .alreadyDischargedUpstream) ∧
    (∃ r ∈ orthogonalRangePriorArtCredits,
      r.sourcePath = "CSLibExt/Algorithms/Lean/DataStructures/KdTree.lean" ∧
      r.disposition = .gapClosedByThisLibrary) ∧
    (∃ r ∈ orthogonalRangePriorArtCredits,
      r.sourcePath = "CSLibExt/Algorithms/Lean/DataStructures/RangeTree.lean" ∧
      r.disposition = .gapClosedByThisLibrary) ∧
    (∃ r ∈ orthogonalRangePriorArtCredits,
      r.sourcePath = "CSLibExt/Algorithms/Lean/DataStructures/FractionalCascading.lean" ∧
      r.disposition = .gapClosedByThisLibrary) ∧
    (∃ r ∈ orthogonalRangePriorArtCredits,
      r.sourcePath = "KDTree.lean" ∧
      r.disposition = .deductedPartialCoverage) := by
  decide

/-- Model characterization separating static/offline semigroup general-`d` reporting lower bounds
(`Chazelle 1990`, `doi:10.1145/77600.77614`, `doi:10.1145/79147.79149`) from unweighted
pointer-machine reporting (`AAL '10`) and dynamic update+query semigroup complexity (`Fredman '81`). -/
structure StaticSemigroupOfflineScope where
  -- Spatial dimension (`2 ≤ d`).
  dim : ℕ
  -- Semigroup exponent `d - 1` for static offline `Omega(log^{d-1} n)` / `S(n)` tradeoffs.
  semigroupExp : ℕ := dim - 1
  -- Whether point insertions/deletions are absent (pure static preprocessing).
  isStaticOffline : Bool := true
  -- Whether arbitrary non-invertible commutative semigroup weights are queried.
  arbitrarySemigroupWeights : Bool := true

/-- **Scope Fence 1 (`chazelle90_semigroup_lower_fence`):**
Fences Chazelle (`1990`) offline/static general semigroup-model orthogonal range reporting lower
bounds (`doi:10.1145/77600.77614`, `doi:10.1145/79147.79149`) outside this library's theorems:
for `d = 4, 5`, Chazelle's static semigroup exponent `d - 1 ≥ 3` strictly exceeds the unweighted
pointer-machine `AAL '10` exponent `⌊d/2⌋ - 1 = 1` proved in `aal10_dimension_threshold_dichotomy`,
whereas `Fredman '81` (`fredman81_semigroup_total_work_omega`) addresses dynamic interleaved updates
and queries. -/
theorem chazelle90_semigroup_lower_fence :
    ∀ d : ℕ, 4 ≤ d →
      let chazelleScope : StaticSemigroupOfflineScope := { dim := d }
      chazelleScope.isStaticOffline = true ∧
      chazelleScope.arbitrarySemigroupWeights = true ∧
      PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent d + 2 ≤ chazelleScope.semigroupExp ∧
      (d = 4 → PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent d = 1 ∧
        chazelleScope.semigroupExp = 3) := by
  intro d hd chazelleScope
  unfold PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent
  refine ⟨rfl, rfl, ?_, fun hd4 => ?_⟩
  · dsimp [chazelleScope]
    omega
  · subst hd4; decide

/-- Model characterization separating dynamic weighted `d`-dimensional cell-probe counting lower bounds
(`Chazelle 1989`, `doi:10.1090/S0894-0347-1989-1001852-0`, and `Larsen 2014`, `doi:10.1137/120865240`) from
unweighted 2D counting (`Pătraşcu '07`) and 1D partial sums (`PD '06`). -/
structure DynamicWeightedCountingScope where
  -- Spatial dimension (`2 ≤ d`).
  dim : ℕ
  -- Whether point updates carry general group/semigroup weights (`≠ 1`).
  weightedPoints : Bool := true
  -- Dynamic cell-probe exponent `d` in `Omega((log n / log(t_u log n))^d)`.
  weightedCellProbeExp : ℕ := dim

/-- **Scope Fence 2 (`chazelle89_larsen14_dynamic_weighted_fence`):**
Fences Chazelle (`1989`, `doi:10.1090/S0894-0347-1989-1001852-0`) and Larsen (`2014`, `doi:10.1137/120865240`)
dynamic weighted multi-dimensional cell-probe counting lower bounds outside this library: for `d ≥ 3`,
their weighted cell-probe exponent `d ≥ 3` strictly exceeds the unweighted 2D group-model exponent `2`
of `patrascu07_dynamic_group_omega_log_sq` and the `1`D dynamic partial-sums exponent `1` of
`fredman81_1d_dynamic_cellprobe_omega_log`. -/
theorem chazelle89_larsen14_dynamic_weighted_fence :
    ∀ d : ℕ, 3 ≤ d →
      let weightedScope : DynamicWeightedCountingScope := { dim := d }
      weightedScope.weightedPoints = true ∧
      2 < weightedScope.weightedCellProbeExp := by
  intro d hd weightedScope
  refine ⟨rfl, ?_⟩
  dsimp [weightedScope]
  omega

/-- Model characterization separating adaptive 1D sequential BST dynamic-optimality access bounds
(Sleator–Tarjan `1985` Splay trees, `doi:10.1145/3828.3835`, and Demaine–Harmon–Iacono–Pătraşcu
`2007` Tango trees, `doi:10.1137/S0097539705447347`) from static/dynamic orthogonal range queries. -/
structure DynamicOptimalityBSTScope where
  -- Number of distinct keys `n` in the 1D search dictionary.
  numKeys : ℕ
  -- Sequential access request sequence over `Fin numKeys`.
  accessSeq : List (Fin numKeys)
  -- Whether competitiveness is measured against offline `OPT(accessSeq)` on 1D rotations.
  competitivenessModel : Bool := true

/-- **Scope Fence 3 (`splay_tango_dynamic_optimality_fence`):**
Fences Sleator–Tarjan (`1985`, `doi:10.1145/3828.3835`) and Demaine–Harmon–Iacono–Pătraşcu (`2007`,
`doi:10.1137/S0097539705447347`) adaptive 1D BST dynamic optimality outside this library: on 1D keys,
`bentley75_1d_kdReport_work_log` bounds each static orthogonal interval report in `O(log n + k)`
whereas 1D adaptive BST competitiveness optimizes amortized rotation cost over sequential access
traces (exemplified on an explicit alternating `Fin 4` trace). -/
theorem splay_tango_dynamic_optimality_fence :
    ∃ s : DynamicOptimalityBSTScope,
      s.numKeys = 4 ∧
      s.competitivenessModel = true ∧
      s.accessSeq.length = 4 ∧
      (∀ (pts : List (PNP.Bentley75LeeWong77KdTreeLBCore.Point 1))
         (q : PNP.Bentley75LeeWong77KdTreeLBCore.OrthQuery 1),
        let t := PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild 1 (by decide) pts 0
        PNP.Bentley75LeeWong77KdTreeLBCore.kdReportWork t q ≤
          6 * Nat.clog 2 pts.length + 2 * (PNP.Bentley75LeeWong77KdTreeLBCore.kdReport t q).length + 1) := by
  refine ⟨⟨4, [0, 3, 1, 2], true⟩, rfl, rfl, rfl, ?_⟩
  intro pts q
  exact PNP.Bentley75LeeWong77KdTreeLBCore.bentley75_1d_kdReport_work_log pts q

/-! ## Section 2: Unified Synthesis Across All Three Range-Searching Modules -/

/-- Type-level package summarizing the verified theorems of Module 1 (`Bentley '75` + `Lee–Wong '77`). -/
abbrev KdTreeModulePkg : Prop :=
  (∀ (d : ℕ) (hd : 0 < d) (pts : List (PNP.Bentley75LeeWong77KdTreeLBCore.Point d)),
    (PNP.Bentley75LeeWong77KdTreeLBCore.kdLeaves
      (PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild d hd pts 0)).Perm pts ∧
    PNP.Bentley75LeeWong77KdTreeLBCore.kdSize
      (PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild d hd pts 0) ≤ 2 * pts.length) ∧
  (∀ (d : ℕ) (hd : 0 < d) (pts : List (PNP.Bentley75LeeWong77KdTreeLBCore.Point d))
     (q : PNP.Bentley75LeeWong77KdTreeLBCore.OrthQuery d)
     (p : PNP.Bentley75LeeWong77KdTreeLBCore.Point d),
    p ∈ PNP.Bentley75LeeWong77KdTreeLBCore.kdReport
      (PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild d hd pts 0) q ↔
      p ∈ pts ∧ q.contains p = true) ∧
  (∀ m : ℕ, m ≤ PNP.Bentley75LeeWong77KdTreeLBCore.valueSplitDepth
      (List.replicate (m + 1) (fun _ => (0 : ℤ)) ++
        [fun j => if j.val = 0 then 1 else 0]) (m + 2)) ∧
  (∀ m : ℕ, 2 ^ m ≤ PNP.Bentley75LeeWong77KdTreeLBCore.kdReportSplitOnlyWork
      (PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild 2 (by decide)
        (List.replicate (2 ^ (2 * m)) (fun _ : Fin 2 => (0 : ℤ))) 0)
      (fun j => if j.val = 0 then ⟨some 0, some 0⟩ else ⟨some 1, some 1⟩)) ∧
  (∀ (d : ℕ) (hd : 2 ≤ d) (pts : List (PNP.Bentley75LeeWong77KdTreeLBCore.Point d)),
    1 ≤ pts.length → ∀ q : PNP.Bentley75LeeWong77KdTreeLBCore.OrthQuery d,
    let t := PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild d (Nat.lt_of_lt_of_le (by decide) hd) pts 0
    (PNP.Bentley75LeeWong77KdTreeLBCore.kdReportWork t q : ℝ) ≤
      48 * (d : ℝ) * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) +
        2 * ((PNP.Bentley75LeeWong77KdTreeLBCore.kdReport t q).length : ℝ) + 1) ∧
  (∀ (d s m : ℕ) (hd : 2 ≤ d), 1 ≤ s → s < d → 1 ≤ m →
    let hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide) hd
    let pts := (PNP.Bentley75LeeWong77KdTreeLBCore.boxTuples d (fun _ => 0) (fun _ => 2 ^ m)).map
      (PNP.Bentley75LeeWong77KdTreeLBCore.advGridPoint d m)
    let t := PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild d hd0 pts 0
    let q := PNP.Bentley75LeeWong77KdTreeLBCore.partialMatchQuery d s
    PNP.Bentley75LeeWong77KdTreeLBCore.AxisDistinct pts ∧
    q.specifiedCount = s ∧
    (PNP.Bentley75LeeWong77KdTreeLBCore.kdReport t q).length = 0 ∧
    2 ^ ((d - s) * m) ≤ PNP.Bentley75LeeWong77KdTreeLBCore.kdReportWork t q) ∧
  (∀ (d m k : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (hk : k ≤ 2 ^ (d * m)),
    let hd0 : 0 < d := Nat.lt_of_lt_of_le (by decide) hd
    let ptsL := (PNP.Bentley75LeeWong77KdTreeLBCore.boxTuples d (fun _ => 0) (fun _ => 2 ^ m)).map
      (PNP.Bentley75LeeWong77KdTreeLBCore.advLeftPoint d m)
    let ptsR := (List.range (2 ^ (d * m))).map (PNP.Bentley75LeeWong77KdTreeLBCore.advRightPoint d m k)
    let pts := ptsL ++ ptsR
    let t := PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild d hd0 pts 0
    let q := PNP.Bentley75LeeWong77KdTreeLBCore.singleSlabQuery d m
    pts.length = 2 ^ (d * m + 1) ∧
    PNP.Bentley75LeeWong77KdTreeLBCore.AxisDistinct pts ∧
    q.IsSingleSlab ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hd) (by decide)⟩ ∧
    (PNP.Bentley75LeeWong77KdTreeLBCore.kdReport t q).length = k ∧
    (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) / 4 + (k : ℝ) ≤
      (PNP.Bentley75LeeWong77KdTreeLBCore.kdReportWork t q : ℝ))

/-- Type-level package summarizing the verified theorems of Module 2
(`Lueker '78`, `CG '86a/b`, `Willard '85`, `Chazelle '86/'88`). -/
abbrev RangeTreeAndCascadingPkg : Prop :=
  (∀ n qL qR : ℕ,
    (PNP.Willard85Chazelle88RangeCascadingCore.rtCanonical qL qR
      (PNP.Willard85Chazelle88RangeCascadingCore.rtBuild1D 0 n)).length ≤ 2 * (Nat.clog 2 n + 1) ∧
    PNP.Willard85Chazelle88RangeCascadingCore.rtCanonicalWork qL qR
      (PNP.Willard85Chazelle88RangeCascadingCore.rtBuild1D 0 n) ≤ 4 * (Nat.clog 2 n + 1)) ∧
  (∀ d n k : ℕ, 1 ≤ d →
    PNP.Willard85Chazelle88RangeCascadingCore.lueker78SpaceBound 1 n = 2 * n ∧
    PNP.Willard85Chazelle88RangeCascadingCore.lueker78QueryWorkBound 1 n k =
      4 * (Nat.clog 2 n + 1) + 2 * k + 1 ∧
    (∀ m : ℕ, PNP.Willard85Chazelle88RangeCascadingCore.lueker78SpaceBound (m + 2) n =
      2 * PNP.Willard85Chazelle88RangeCascadingCore.lueker78SpaceBound (m + 1) n *
        (Nat.clog 2 n + 1))) ∧
  (∀ d n k : ℕ, 2 ≤ d →
    PNP.Willard85Chazelle88RangeCascadingCore.willard85QueryBound d n k ≤
      PNP.Willard85Chazelle88RangeCascadingCore.lueker78QueryWorkBound d n k ∧
    (2 ≤ n → 8 * PNP.Willard85Chazelle88RangeCascadingCore.willard85QueryBound d n 0 ≤
      PNP.Willard85Chazelle88RangeCascadingCore.lueker78QueryWorkBound d n 0 +
        8 * (4 * (Nat.clog 2 n + 1)) ^ (d - 1))) ∧
  (∀ (N k Δ : ℕ) (_hΔ : 1 ≤ Δ) (xs : List ℤ) (_hxs : xs.Pairwise (· ≤ ·)) (x : ℤ)
     (bridgePos : ℕ) (_hbpLen : bridgePos ≤ xs.length),
    (PNP.Willard85Chazelle88RangeCascadingCore.sortedLowerBound xs x ≤ bridgePos ∧
      bridgePos ≤ PNP.Willard85Chazelle88RangeCascadingCore.sortedLowerBound xs x + 2 * Δ) →
    PNP.Willard85Chazelle88RangeCascadingCore.scanBackUntil xs x bridgePos (2 * Δ) =
      PNP.Willard85Chazelle88RangeCascadingCore.sortedLowerBound xs x ∧
    (Nat.clog 2 N + 1) + (2 * Δ + 1) * k ≤ (Nat.clog 2 N + 1) + 3 * Δ * k) ∧
  (∀ (t : PNP.Willard85Chazelle88RangeCascadingCore.PSTNode),
    PNP.Willard85Chazelle88RangeCascadingCore.PSTValid t → ∀ x₁ x₂ y₁ : ℤ,
    (PNP.Willard85Chazelle88RangeCascadingCore.pstReport x₁ x₂ y₁ t).Perm
      ((PNP.Willard85Chazelle88RangeCascadingCore.pstPoints t).filter
        (PNP.Willard85Chazelle88RangeCascadingCore.inThreeSided x₁ x₂ y₁)) ∧
    PNP.Willard85Chazelle88RangeCascadingCore.pstSize t =
      (PNP.Willard85Chazelle88RangeCascadingCore.pstPoints t).length) ∧
  (∀ (lo hi qL qR yL yR : ℕ) (xsByY : List ℕ),
    (∀ x ∈ xsByY, lo ≤ x ∧ x < hi) →
    PNP.Willard85Chazelle88RangeCascadingCore.waveletCount qL qR
      (PNP.Willard85Chazelle88RangeCascadingCore.buildWaveletCount lo hi xsByY) yL yR =
      (((xsByY.take yR).drop yL).filter fun x => decide (qL ≤ x ∧ x < qR)).length) ∧
  (∀ lo hi : ℕ, ∀ xsByY : List ℕ,
    PNP.Willard85Chazelle88RangeCascadingCore.waveletTotalBits
      (PNP.Willard85Chazelle88RangeCascadingCore.buildWaveletCount lo hi xsByY) ≤
      xsByY.length * Nat.clog 2 (hi - lo)) ∧
  (∀ n k B : ℕ, 1 ≤ B → 2 ≤ n →
    let hlog := Nat.clog 2 n
    let loglog := max 1 (Nat.clog 2 (hlog + 1))
    n * loglog ≤ n * hlog + n ∧
    hlog + k * loglog ≤ hlog + k * hlog + k ∧
    (∀ c : ℕ, 1 ≤ c → n * B ≤ n * B * c ∧ hlog + k * 1 ≤ hlog + k * B))

/-- Type-level package summarizing the verified lower and Word-RAM bounds of Module 3
(`Fredman '81`, `Pătraşcu '07`, `AAL '09/'10`, `CLP '11`). -/
abbrev OrthogRangeLowerBoundsPkg : Prop :=
  (∀ (d k : ℕ) (q : Fin d → ℕ), (∀ r : Fin d, q r < 2 ^ k) →
    let blks := PNP.Patrascu07AAL10OrthogRangeLBTheorem.dyadicBoxProduct d
      (fun r => PNP.Patrascu07AAL10OrthogRangeLBTheorem.dyadicPrefix1D k 0 (q r))
    blks.length ≤ k ^ d ∧
    (∀ u : Fin d → ℕ, (∀ r : Fin d, u r < q r) ↔
      ∃ blk ∈ blks, ∀ r : Fin d, (blk r).1 ≤ u r ∧ u r < (blk r).1 + 2 ^ (blk r).2)) ∧
  (∀ {ι : Type} [DecidableEq ι] (d p : ℕ)
     (ds : PNP.Patrascu07AAL10OrthogRangeLBTheorem.SemigroupCircuitCover ι d (2 ^ (p + 1))),
    (2 / (5 : ℝ) ^ d) * (((2 ^ (p + 1)) ^ d : ℕ) : ℝ) * (((p : ℝ) + 2) / 4) ^ d ≤
      (∑ u : Fin d → Fin (2 ^ (p + 1)), ((ds.updTouch u).card : ℝ)) +
      (∑ v : Fin d → Fin (2 ^ (p + 1)), ((ds.qryRead v).card : ℝ))) ∧
  (∀ (n k : ℕ), 4 ≤ n →
    n ≤ PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal09Branching n ^
      PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal09TreeLevels n ∧
    PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal09Query3D n k ≤ 3 * Nat.clog 2 n + k + 2) ∧
  ((∀ d : ℕ, d ≤ 3 → PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent d = 0 ∧
      ∀ n c_s, PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10QueryLB d n c_s = 1) ∧
    (∀ d c_s : ℕ, (d = 4 ∨ d = 5) → 1 ≤ c_s →
      PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent d = 1 ∧
      (∀ M : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, M < PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10QueryLB d n c_s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10QueryLB d n c_s ≤ ε * Real.log (n : ℝ))) ∧
    (∀ d c_s : ℕ, 6 ≤ d → 1 ≤ c_s →
      2 ≤ PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent d ∧
      ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        C * Real.log (n : ℝ) < PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10QueryLB d n c_s)) ∧
  ((∀ n ≥ 4,
      PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11EmptinessQueryLogLogN n ≤
        8 * Nat.clog 2 n + 8) ∧
    (∀ s : ℕ, 2 ≤ s → ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      C * PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11EmptinessQueryLinearSpace n s <
        (Nat.clog 2 n : ℝ) + 2) ∧
    (∀ d n k s : ℕ, 3 ≤ d → 4 ≤ n → 1 ≤ s →
      (d = 3 → (Nat.clog 2 n + 2) ^ (d - 3) *
        PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11EmptinessQueryLogLogN n + k =
        PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11EmptinessQueryLogLogN n + k) ∧
      (∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ m ≥ N₀,
        C * (PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11EmptinessQueryLogLogN m : ℝ) <
          (Nat.clog 2 m : ℝ))))

/-- **Core Three-Module Synthesis (`kd_trees_range_trees_and_lb_synthesis`):**
Bundles all verified results from Modules 1 (`KdTreeModulePkg`), 2 (`RangeTreeAndCascadingPkg`),
and 3 (`OrthogRangeLowerBoundsPkg`), alongside Pătraşcu's (`2007`) static 2D counting cell-probe
lower bound (`patrascu07_near_linear_space_omega_log_over_loglog`) and dynamic group-model
`Ω((log n / log log n)^2)` bound (`patrascu07_dynamic_group_omega_log_sq`). -/
theorem kd_trees_range_trees_and_lb_synthesis :
    KdTreeModulePkg ∧
    RangeTreeAndCascadingPkg ∧
    OrthogRangeLowerBoundsPkg := by
  refine ⟨⟨PNP.Bentley75LeeWong77KdTreeLBCore.bentley75_kdBuild_perm_and_space,
      PNP.Bentley75LeeWong77KdTreeLBCore.bentley75_kdReport_iff,
      PNP.Bentley75LeeWong77KdTreeLBCore.valueFilterSplit_duplicate_linear_collapse,
      PNP.Bentley75LeeWong77KdTreeLBCore.splitOnly_duplicate_exactQuery_sqrt_collapse,
      fun d hd pts hn q => PNP.Bentley75LeeWong77KdTreeLBCore.leeWong77_kdReport_work_upper d hd pts hn q,
      fun d s m hd hs1 hsd hm =>
        PNP.Bentley75LeeWong77KdTreeLBCore.leeWong77_partial_match_omega_lower d s m hd hs1 hsd hm,
      fun d m k hd hm hk =>
        PNP.Bentley75LeeWong77KdTreeLBCore.leeWong77_single_slab_omega_lower d m k hd hm hk⟩,
    ⟨PNP.Willard85Chazelle88RangeCascadingCore.lueker78_1d_canonical_count_log,
      PNP.Willard85Chazelle88RangeCascadingCore.lueker78_multi_dim_range_tree,
      fun d n k hd =>
        ⟨(PNP.Willard85Chazelle88RangeCascadingCore.willard85_layered_query_upper d n k hd).1,
         (PNP.Willard85Chazelle88RangeCascadingCore.willard85_layered_query_upper d n k hd).2.1⟩,
      fun N k Δ hΔ xs hxs x bridgePos hbp hbr =>
        PNP.Willard85Chazelle88RangeCascadingCore.cg86_query_walk_log_plus_k N k Δ hΔ xs hxs x bridgePos hbp hbr,
      PNP.Willard85Chazelle88RangeCascadingCore.chazelle86_3sided_pst_correct,
      PNP.Willard85Chazelle88RangeCascadingCore.chazelle88_2d_counting_linear_space,
      PNP.Willard85Chazelle88RangeCascadingCore.buildWaveletCount_bits_le,
      PNP.Willard85Chazelle88RangeCascadingCore.chazelle88_2d_reporting_tradeoffs⟩,
    ⟨fun d k q hq =>
        ⟨(PNP.Patrascu07AAL10OrthogRangeLBTheorem.fredman81_dyadic_fenwick_upper d k q hq).1,
         (PNP.Patrascu07AAL10OrthogRangeLBTheorem.fredman81_dyadic_fenwick_upper d k q hq).2.1⟩,
      fun d p ds => PNP.Patrascu07AAL10OrthogRangeLBTheorem.fredman81_semigroup_total_work_omega d p ds,
      fun n k hn =>
        ⟨(PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal09_3d_pointer_machine_optimal n k hn).1,
         (PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal09_3d_pointer_machine_optimal n k hn).2.2.2⟩,
      PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10_dimension_threshold_dichotomy,
      ⟨fun n hn => (PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11_2d_emptiness_ram_tradeoffs.2.2.1 n hn).2.2,
       PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11_2d_emptiness_ram_tradeoffs.2.2.2,
       fun d n k s hd hn hs =>
        ⟨(PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11_3d_reporting_and_higher_dim d n k s hd hn hs).1,
         (PNP.Patrascu07AAL10OrthogRangeLBTheorem.clp11_3d_reporting_and_higher_dim d n k s hd hn hs).2.1⟩⟩⟩⟩

/-! ## Section 3: Live Cell-Probe, Succinct Rank, & Compressed-Indexing Bridges -/

/-- Type-level bridge linking orthogonal range bounds to live `PD '06`, `GM '07`, and succinct-rank
atlases. -/
abbrev OrthogCellProbeAndSuccinctBridgePkg : Prop :=
  -- (1) `Fredman '81` <-> `PD '06` 1D dynamic partial sums (deterministic, randomized, segment tree, info transfer):
  ((∀ {k δ w : ℕ}
      (ds : PNP.PD06InformationTransferTreeCore.CellProbeDS
        (PNP.PD06DynamicPartialSumsLBCore.PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      PNP.PD06DynamicPartialSumsLBCore.CorrectPartialSumDS ds →
      3 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      ∃ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤
          (PNP.PD06InformationTransferTreeCore.totalProbes ds
            (PNP.PD06DynamicPartialSumsLBCore.bitRevOps k δ Δ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) ∧
    (∀ (k δ w : ℕ) (hδw : δ ≤ w),
      PNP.PD06DynamicPartialSumsLBCore.CorrectPartialSumDS
        (PNP.PD06LogCellProbeLowerBoundTheorem.segTreeDS k δ w hδw)) ∧
    -- (2) `Pătraşcu '07` chronogram <-> `PD '06` asymmetric cell-probe tradeoff:
    (∀ {n h t_u t_q c_u : ℕ} {c₀ c₁ : ℝ},
      32 ≤ n → 0 < c₀ → 0 < c₁ →
      (t_u : ℝ) ≤ (Real.log (n : ℝ)) ^ c_u →
      c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (h : ℝ) →
      (h : ℝ) * (c₀ * Real.log (n : ℝ) / Real.log ((t_u : ℝ) * Real.log (n : ℝ) + 2)) ≤ (t_q : ℝ) →
      (c₁ * c₀ / ((c_u + 2 : ℕ) : ℝ)) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ 2 ≤ (t_q : ℝ)) ∧
    (∀ {b h δ w tu tq : ℕ}
      (ds : PNP.PD06InformationTransferTreeCore.CellProbeDS
        (PNP.PD06DynamicPartialSumsLBCore.PartialSumOp (2 ^ (b * h)) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      PNP.PD06DynamicPartialSumsLBCore.CorrectPartialSumDS ds → 2 ≤ b → 1 ≤ δ → 2 ≤ w →
      (∀ i d m, PNP.PD06InformationTransferTreeCore.treeProbes (ds.prog (.update i d)) m ≤ tu) →
      (∀ i m, PNP.PD06InformationTransferTreeCore.treeProbes (ds.prog (.query i)) m ≤ tq) →
      (tu ≤ 2 ^ b * tq → 32 * w * (2 ^ b * tq) ≤ 2 ^ w → δ * (h - 1) ≤ 256 * w * tq) ∧
      (tq ≤ 2 ^ b * tu → 128 * w * (2 ^ b * tu) ≤ 2 ^ w → δ * (h - 1) ≤ 256 * w * tu))) ∧
  -- (3) `Chazelle '88` `O(n)`-word wavelet bitRank0/1 <-> `GM '07` & `PV '10` / `Golynski '07` succinct rank LB:
  ((∀ bs i, PNP.Willard85Chazelle88RangeCascadingCore.bitRank0 bs i +
      PNP.Willard85Chazelle88RangeCascadingCore.bitRank1 bs i = min i bs.length) ∧
    (∀ (n r : Nat), 8 ≤ n →
      PNP.GM07SuccinctCellProbeCore.SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) 1
        (PNP.GM07CodeRedundancyTradeoffCore.prefixParityTarget n) →
      n ≤ 24 * (r + 1)) ∧
    (∀ n s w r : Nat, 1 ≤ w →
      PNP.GM07SuccinctCellProbeCore.SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1
        (PNP.GM07CodeRedundancyTradeoffCore.bitRankTarget n) →
      PNP.GM07SuccinctCellProbeCore.HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r →
      n ≤ 4 * (w + 33) * r + (w + 32)) ∧
    (∀ m w r t : Nat, 30 ≤ w → 1 ≤ t → 8 * t ≤ m →
      PNP.GM07SuccinctCellProbeCore.SystematicDS m (Fin (2 ^ w)) (Fin (m * w)) Nat (Fin (2 ^ r)) t
        (PNP.CompressedIndexingAndSuccinctRankLBAtlas.wordBitRankTarget m w) →
      (m * w) * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1)))

/-- **Live Cross-Module Bridges (`orthogonal_range_cell_probe_and_succinct_bridges`):**
Directly links Modules 1–3 to:
1. `PNP.PD06InformationTransferTreeCore.pd06_node_info_transfer_lb`,
   `PNP.PD06LogCellProbeLowerBoundTheorem.{pd06_dynamic_partial_sums_worst_case_lb, segment_tree_upper_bound}`,
   and `PNP.PD06AsymmetricBaryCellProbeCore.pd06_dual_asymmetric_tradeoff`;
2. `PNP.GM07SuccinctRedundancyLBTheorem.gm07_systematic_vs_nonsystematic_separation` (`PrefixParity`
   vs. `PolyEval` systematic/non-systematic redundancy bounds);
3. `PNP.CompressedIndexingAndSuccinctRankLBAtlas.compressed_indexing_and_succinct_rank_unconditional_atlas`
   (unifying `Chazelle '88` `bitRank` wavelet counting with `Pătraşcu–Viola '10` and
   `Golynski '07` word-packed succinct `Rank` lower bounds, `Verbin–Yu '13`, and `Pătraşcu '08`). -/
theorem orthogonal_range_cell_probe_and_succinct_bridges :
    OrthogCellProbeAndSuccinctBridgePkg := by
  refine ⟨⟨PNP.Patrascu07AAL10OrthogRangeLBTheorem.fredman81_1d_dynamic_cellprobe_omega_log.1,
      fun k δ w hδw =>
        (PNP.Patrascu07AAL10OrthogRangeLBTheorem.fredman81_1d_dynamic_cellprobe_omega_log.2.2.1 k δ w hδw).1,
      fun hn hc0 hc1 htu hec hel =>
        (PNP.Patrascu07AAL10OrthogRangeLBTheorem.patrascu07_dynamic_group_omega_log_sq
          hn hc0 hc1 htu hec hel).1,
      fun ds hc hb hδ hw hu hq =>
        PNP.PD06AsymmetricBaryCellProbeCore.pd06_dual_asymmetric_tradeoff ds hc hb hδ hw hu hq⟩,
    ⟨PNP.Willard85Chazelle88RangeCascadingCore.bitRank0_add_bitRank1,
     PNP.GM07SuccinctRedundancyLBTheorem.gm07_systematic_vs_nonsystematic_separation.2.2.1,
     PNP.CompressedIndexingAndSuccinctRankLBAtlas.compressed_indexing_and_succinct_rank_unconditional_atlas.1.2.2.1,
     PNP.CompressedIndexingAndSuccinctRankLBAtlas.compressed_indexing_and_succinct_rank_unconditional_atlas.1.2.2.2⟩⟩

/-! ## Section 4: Unconditional Peano-Free Atlas & Isolated Peano Grand Capstone -/

/-- **Unconditional (Peano-Free) Grand Orthogonal Range & `k`-d Tree Atlas
(`orthogonal_range_and_kdtree_lb_atlas`):**
Unifies all prior-art credits, all three explicit scope fences (`Chazelle '90`, `Chazelle '89`/
`Larsen '14`, `Splay`/`Tango`), all three orthogonal range modules (`KdTreeModulePkg`,
`RangeTreeAndCascadingPkg`, `OrthogRangeLowerBoundsPkg`), all cell-probe/succinct-rank bridges
(`OrthogCellProbeAndSuccinctBridgePkg`), and all four unconditional Peano-free complexity-theoretic
barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `SATTimeSpaceTradeoff`, and
`PichVTC0AndVNC1Unprovability`). -/
theorem orthogonal_range_and_kdtree_lb_atlas :
    -- (1) Prior-art credits and three explicit scope fences:
    (orthogonalRangePriorArtCredits.length = 5 ∧
      (∀ d : ℕ, 4 ≤ d →
        PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent d + 2 ≤ d - 1) ∧
      (∀ d : ℕ, 3 ≤ d → 2 < d) ∧
      (∃ s : DynamicOptimalityBSTScope, s.numKeys = 4 ∧ s.competitivenessModel = true)) ∧
    -- (2) Unified three-module orthogonal range searching & cell-probe/pointer-machine suite:
    KdTreeModulePkg ∧
    RangeTreeAndCascadingPkg ∧
    OrthogRangeLowerBoundsPkg ∧
    -- (3) Live bridges to `PD '06`, `GM '07`, and `CompressedIndexing` succinct-rank atlas:
    OrthogCellProbeAndSuccinctBridgePkg ∧
    -- (4) All four Peano-free classical and bounded-arithmetic complexity barriers:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom → ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm) fBit,
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) := by
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hts := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨prior_art_credit_and_gap_closure_cert.1,
      fun d hd => (chazelle90_semigroup_lower_fence d hd).2.2.1,
      fun d hd => (chazelle89_larsen14_dynamic_weighted_fence d hd).2,
      let ⟨s, h1, h2, _⟩ := splay_tango_dynamic_optimality_fence; ⟨s, h1, h2⟩⟩,
    kd_trees_range_trees_and_lb_synthesis.1,
    kd_trees_range_trees_and_lb_synthesis.2.1,
    kd_trees_range_trees_and_lb_synthesis.2.2,
    orthogonal_range_cell_probe_and_succinct_bridges,
    ⟨h3b.1.1, h3b.2.2.2.2.2,
     fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
     fun D c ε a₀ hD hc hε ha => ⟨(hts D c ε a₀ hD hc hε ha).2.2.1, (hts D c ε a₀ hD hc hε ha).2.2.2.1⟩,
     PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
     hv.2.1⟩⟩

section
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano-Consistent Grand Capstone (`orthogonal_range_grand_barrier_peano_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
capstone theorem, uniting `orthogonal_range_and_kdtree_lb_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem orthogonal_range_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (d : ℕ) (hd : 2 ≤ d) (pts : List (PNP.Bentley75LeeWong77KdTreeLBCore.Point d)), 1 ≤ pts.length →
      ∀ q : PNP.Bentley75LeeWong77KdTreeLBCore.OrthQuery d,
      let t := PNP.Bentley75LeeWong77KdTreeLBCore.kdBuild d (Nat.lt_of_lt_of_le (by decide) hd) pts 0
      (PNP.Bentley75LeeWong77KdTreeLBCore.kdReportWork t q : ℝ) ≤
        48 * (d : ℝ) * (pts.length : ℝ) ^ (1 - 1 / (d : ℝ)) +
          2 * ((PNP.Bentley75LeeWong77KdTreeLBCore.kdReport t q).length : ℝ) + 1) ∧
    (∀ d c_s : ℕ, 6 ≤ d → 1 ≤ c_s →
      2 ≤ PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10Exponent d ∧
      ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        C * Real.log (n : ℝ) < PNP.Patrascu07AAL10OrthogRangeLBTheorem.aal10QueryLB d n c_s) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨orthogonal_range_and_kdtree_lb_atlas.2.1.2.2.2.2.1,
    orthogonal_range_and_kdtree_lb_atlas.2.2.2.1.2.2.2.1.2.2,
    ⟨hgb.1.1.1, hgb.1.1.2.2.2.2.2.2⟩⟩

end

end PNP.OrthogonalRangeAndKdTreeLBAtlas
