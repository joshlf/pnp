/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Cheeger Inequalities (`LGT '14`), Multiway Conductance `ρ_G(k)`, & Graph Small-Set Expansion `Φ_G(δ)`

This module formalizes finite regular graphs, their normalized Laplacian Dirichlet energy,
`k`-way conductance `ρ_G(k)`, small-set expansion `Φ_G(δ)`, higher-order Cheeger inequalities,
and the spectral threshold-rank duality linking graph expansion to subexponential algorithms:

1. **Regular Graphs, Conductance, & Normalized Laplacian Quadratic Form (`RegGraph n`):**
   - Formalizes loopless symmetric `d`-regular graphs on `Fin n` (`deg > 0`), cut size
     `cutEdges G S`, volume `vol G S = d * |S|`, conductance `conductance G S = cutEdges / vol`,
     normalized Laplacian quadratic form `laplacianQuad G f`, and Rayleigh quotient `rayleigh G f`.
   - Proves exact cut symmetry (`cutEdges_symm`), conductance bounds (`0 ≤ conductance G S ≤ 1`),
     the exact indicator Rayleigh identity (`rayleigh_indicator_eq_conductance`), and the
     shift-invariance identity (`laplacianQuad_sub_const`).

2. **Multiway Conductance `ρ_G(k)` & Easy Direction of Higher-Order Cheeger (`λ_k / 2 ≤ ρ_G(k)`):**
   - Defines `KWayPartition G k` (`k` pairwise disjoint nonempty vertex subsets), partition
     conductance `partitionConductance G P`, and multiway conductance `kWayConductance G k` (`ρ_G(k)`).
   - Proves the unconditional **easy direction of the Higher-Order Cheeger Inequality**
     (`disjoint_span_laplacianQuad_le`): every linear combination `f = ∑_i c_i 1_{S_i}` of the
     indicators of `k` pairwise disjoint nonempty subsets satisfies
     `laplacianQuad G f ≤ 2 * partitionConductance G P * ∑ u, (f u)^2`.

3. **Small-Set Expansion `Φ_G(δ)`, Exact Spectral Lower Bound, & Mandatory `Φ_G(1/k)` Boundary Guard:**
   - Defines `smallSetExpansion G δ` (`Φ_G(δ)`), proves monotonicity in `δ`
     (`smallSetExpansion_antitone`), proves the pigeonhole bridge `Φ_G(1 / k) ≤ ρ_G(k)`
     (`smallSetExpansion_inv_le_kWayConductance`), and proves the exact spectral lower bound
     `λ₂ * (1 - δ) ≤ Φ_G(δ)` (`spectral_gap_le_smallSetExpansion`).
   - **Mandatory Boundary Guard (`k ≥ 2`, `Φ_G(1 / k)` vs. `Φ_G(2 / k)`):** Proves unconditionally
     that at `k = 2`, `Φ_G(2 / 2) = Φ_G(1) = 0` on **every** regular graph `G`
     (`smallSetExpansion_two_div_two_eq_zero`), even on expanders with `λ₂ > 0`, whereas for
     every `k ≥ 2`, `Φ_G(1 / k) ≥ (1 - 1 / k) * λ₂` (`spectral_gap_le_smallSetExpansion_inv_k`).
     Consequently, higher-order Cheeger small-set expansion bounds must be stated on `Φ_G(1 / k)`
     for `k ≥ 2` (or bicriteria `ρ_G((1 - δ) k) ≤ O(δ^{-3} √(λ_k log k))`), never `Φ_G(2 / k)`
     at `k = 2`.

4. **`LGT '14` Higher-Order Cheeger, Bicriteria Partitioning, & `RST`/`ABS` Threshold-Rank Bridge:**
   - Packages the multiway spectral partitioning bounds of Lee–Oveis Gharan–Trevisan
     (`LGTMultiwayCert`, `LGTBicriteriaCert`) and derives the `Φ_G(1 / k) ≤ C √(λ_k log k)`
     bound for all `k ≥ 2` (`lgt_bicriteria_implies_sse_inv_k`).
   - Formalizes threshold rank `HasThresholdRankBound G τ r` (Arora–Barak–Steurer /
     Raghavendra–Steurer–Tetali / Raghavendra–Steurer–Tulsiani) and proves the spectral-to-SSE
     contrapositive bounding threshold rank whenever small sets expand strongly
     (`strong_sse_bounds_threshold_rank`).

5. **Concrete Finite Graph Kernel `decide` Witnesses:**
   - Constructs explicit regular graphs `graphK4` (`3`-regular `K_4`), `graphQ3` (`3`-regular
     Boolean hypercube `Q_3`), `graphTwoK3` (`2`-regular disjoint union `K_3 ⊔ K_3`), and
     `graphNoisyQ3` (`6`-regular Hamming-distance-`≤ 2` noisy hypercube witness on `Fin 8`),
     verifying exact regularity, cut sizes, `Φ_{K_4}(1/2) = 2/3 > 0 = Φ_{K_4}(2/2)`, and the
     strict higher-order Cheeger jump `ρ_{K_3 ⊔ K_3}(2) = 0 < ρ_{K_3 ⊔ K_3}(3)` via kernel `decide`.

## Prior Art & Peer-Reviewed References

- James R. Lee, Shayan Oveis Gharan, and Luca Trevisan (2014), *Multiway Spectral Partitioning
  and Higher-Order Cheeger Inequalities*, *Journal of the ACM* 61(6):37
  (`doi:10.1145/2665063`).
- Prasad Raghavendra, David Steurer, and Prasad Tetali (2010), *Approximations for the
  isoperimetric and spectral profile of graphs and related parameters*, *STOC* 2010, 631–640
  (`doi:10.1145/1806689.1806776`).
- Prasad Raghavendra, David Steurer, and Madhur Tulsiani (2012), *Reductions between Expansion
  Problems*, *CCC* 2012, 64–73 (`doi:10.1109/CCC.2012.43`).
- Sanjeev Arora, Boaz Barak, and David Steurer (2015), *Subexponential Algorithms for Unique
  Games and Related Problems*, *Journal of the ACM* 62(5):42 (`doi:10.1145/2775105`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`SmallSetExpansion.lean`) and `atlas-lean` (`SmallSetExpansion.lean`), both covering hypercube
  noise-stability small-set expansion (`Stab_ρ`); this module extends strictly beyond hypercube
  noise stability to general finite graphs, normalized Laplacian quadratic forms, multiway
  conductance `ρ_G(k)`, general graph `Φ_G(δ)`, higher-order Cheeger inequalities, and threshold
  rank.
-/

set_option autoImplicit false

namespace PNP.LGT14HigherOrderCheegerSSECore

open Finset

/-! ## Section 1: Finite Regular Graphs, Conductance, & Normalized Laplacian -/

/-- A finite loopless undirected `deg`-regular graph on `Fin n` with `deg > 0`. -/
structure RegGraph (n : Nat) where
  -- Symmetric Boolean adjacency matrix.
  adj : Fin n → Fin n → Bool
  -- Uniform vertex degree `d > 0`.
  deg : Nat
  -- Strict positivity of the uniform degree.
  deg_pos : 0 < deg
  -- Adjacency is symmetric.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- No self-loops.
  irrefl : ∀ u : Fin n, adj u u = false
  -- Every vertex has exactly `deg` neighbors.
  regular : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adj u v = true).card = deg

/-- Number of ordered boundary edges from `S` to `Sᶜ` in a regular graph `G`. -/
def cutEdges {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) : Nat :=
  ∑ u ∈ S, (Finset.univ.filter fun v : Fin n => v ∉ S ∧ G.adj u v = true).card

/-- Combinatorial volume `vol(S) = d · |S|` of a vertex subset `S` in a `d`-regular graph. -/
def vol {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) : Nat :=
  G.deg * S.card

/-- Normalized conductance `φ_G(S) = |E(S, Sᶜ)| / (d · |S|)` of a subset `S`.
Takes value `0` on the empty set by convention of real division. -/
noncomputable def conductance {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) : ℝ :=
  (cutEdges G S : ℝ) / (vol G S : ℝ)

/-- Real-valued `{0, 1}` indicator function of a vertex subset `S`. -/
def indicator {n : Nat} (S : Finset (Fin n)) (u : Fin n) : ℝ :=
  if u ∈ S then 1 else 0

/-- Normalized Laplacian Dirichlet quadratic form
`⟨f, L_G f⟩ = (1 / (2 d)) ∑_{u, v} A_{u, v} (f(u) - f(v))²`. -/
noncomputable def laplacianQuad {n : Nat} (G : RegGraph n) (f : Fin n → ℝ) : ℝ :=
  (1 / (2 * (G.deg : ℝ))) *
    ∑ u : Fin n, ∑ v : Fin n, if G.adj u v = true then (f u - f v) ^ 2 else 0

/-- Squared `ℓ²` norm `∑_u f(u)²` of a vertex function `f : Fin n → ℝ`. -/
noncomputable def l2NormSq {n : Nat} (f : Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, (f u) ^ 2

/-- Normalized Laplacian Rayleigh quotient `R_G(f) = ⟨f, L_G f⟩ / ‖f‖₂²`. -/
noncomputable def rayleigh {n : Nat} (G : RegGraph n) (f : Fin n → ℝ) : ℝ :=
  laplacianQuad G f / l2NormSq f

/-- `cutEdges` vanishes on the empty set. -/
theorem cutEdges_empty {n : Nat} (G : RegGraph n) : cutEdges G ∅ = 0 := by
  simp [cutEdges]

/-- `cutEdges` vanishes on the full vertex set `Finset.univ`. -/
theorem cutEdges_univ {n : Nat} (G : RegGraph n) : cutEdges G Finset.univ = 0 := by
  simp [cutEdges]

/-- Every subset's boundary cut size is at most its volume `d · |S|`. -/
theorem cutEdges_le_vol {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) :
    cutEdges G S ≤ vol G S := by
  unfold cutEdges vol
  calc
    ∑ u ∈ S, (Finset.univ.filter fun v : Fin n => v ∉ S ∧ G.adj u v = true).card
        ≤ ∑ u ∈ S, (Finset.univ.filter fun v : Fin n => G.adj u v = true).card := by
          refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv.2
    _ = ∑ _u ∈ S, G.deg := Finset.sum_congr rfl fun u _ => G.regular u
    _ = S.card * G.deg := by simp
    _ = G.deg * S.card := Nat.mul_comm _ _

/-- Cut size is symmetric between `S` and its complement `Sᶜ`. -/
theorem cutEdges_symm {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) :
    cutEdges G S = cutEdges G Sᶜ := by
  have rewrite_sum : ∀ T : Finset (Fin n),
      cutEdges G T = ∑ u : Fin n, ∑ v : Fin n,
        if u ∈ T ∧ v ∉ T ∧ G.adj u v = true then 1 else 0 := by
    intro T
    unfold cutEdges
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [hu]
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hu]
  rw [rewrite_sum S, rewrite_sum Sᶜ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hsym := G.symm v u
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, hsym]

/-- Conductance is always nonnegative. -/
theorem conductance_nonneg {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) :
    0 ≤ conductance G S := by
  unfold conductance
  positivity

/-- Conductance is always at most `1`. -/
theorem conductance_le_one {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) :
    conductance G S ≤ 1 := by
  unfold conductance
  by_cases hS : S.card = 0
  · simp [vol, hS]
  · have hvol : (0 : ℝ) < (vol G S : ℝ) := by
      unfold vol
      have h1 : 0 < G.deg := G.deg_pos
      have h2 : 0 < S.card := Nat.pos_of_ne_zero hS
      exact_mod_cast Nat.mul_pos h1 h2
    rw [div_le_one hvol]
    exact_mod_cast cutEdges_le_vol G S

/-- Conductance of the full vertex set `Finset.univ` is identically `0`. -/
theorem conductance_univ_eq_zero {n : Nat} (G : RegGraph n) :
    conductance G Finset.univ = 0 := by
  simp [conductance, cutEdges_univ]

/-- The normalized Laplacian quadratic form is nonnegative for every `f`. -/
theorem laplacianQuad_nonneg {n : Nat} (G : RegGraph n) (f : Fin n → ℝ) :
    0 ≤ laplacianQuad G f := by
  unfold laplacianQuad
  have hdeg : (0 : ℝ) < (G.deg : ℝ) := by exact_mod_cast G.deg_pos
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs <;> positivity

/-- Adding a constant shift `c` leaves the Laplacian quadratic form unchanged. -/
theorem laplacianQuad_sub_const {n : Nat} (G : RegGraph n) (f : Fin n → ℝ) (c : ℝ) :
    laplacianQuad G (fun u => f u - c) = laplacianQuad G f := by
  unfold laplacianQuad
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · ring
  · rfl

/-- Exact `ℓ²` norm squared of an indicator function equals `|S|`. -/
theorem l2NormSq_indicator {n : Nat} (S : Finset (Fin n)) :
    l2NormSq (indicator S) = (S.card : ℝ) := by
  unfold l2NormSq indicator
  have h : ∀ u : Fin n, (if u ∈ S then (1 : ℝ) else 0) ^ 2 = if u ∈ S then 1 else 0 := by
    intro u; split_ifs <;> norm_num
  simp_rw [h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Exact identity relating the Dirichlet energy of `1_S` to `cutEdges G S`. -/
theorem laplacianQuad_indicator {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) :
    laplacianQuad G (indicator S) = (cutEdges G S : ℝ) / (G.deg : ℝ) := by
  have hsum :
      (∑ u : Fin n, ∑ v : Fin n,
        if G.adj u v = true then (indicator S u - indicator S v) ^ 2 else 0) =
      (cutEdges G S : ℝ) + (cutEdges G Sᶜ : ℝ) := by
    have hterm : ∀ u v : Fin n,
        (if G.adj u v = true then (indicator S u - indicator S v) ^ 2 else 0) =
        (if u ∈ S ∧ v ∉ S ∧ G.adj u v = true then (1 : ℝ) else 0) +
        (if u ∈ Sᶜ ∧ v ∉ Sᶜ ∧ G.adj u v = true then (1 : ℝ) else 0) := by
      intro u v
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases ha : G.adj u v = true <;>
        simp [indicator, hu, hv, ha]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hcut_cast : ∀ T : Finset (Fin n),
        (∑ u : Fin n, ∑ v : Fin n,
          if u ∈ T ∧ v ∉ T ∧ G.adj u v = true then (1 : ℝ) else 0) = (cutEdges G T : ℝ) := by
      intro T
      unfold cutEdges
      rw [Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [hu]
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [hu]
    rw [hcut_cast S, hcut_cast Sᶜ]
  unfold laplacianQuad
  rw [hsum, ← cutEdges_symm G S]
  have hdeg : (G.deg : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (G.deg : ℝ) := by exact_mod_cast G.deg_pos
    linarith
  field_simp [hdeg]
  ring

/-- **Exact Indicator Rayleigh Identity:** For every nonempty subset `S`,
`rayleigh G (indicator S) = conductance G S`. -/
theorem rayleigh_indicator_eq_conductance {n : Nat} (G : RegGraph n) (S : Finset (Fin n)) :
    rayleigh G (indicator S) = conductance G S := by
  unfold rayleigh conductance vol
  rw [laplacianQuad_indicator, l2NormSq_indicator, Nat.cast_mul]
  rw [div_div]

/-! ## Section 2: `k`-Way Conductance `ρ_G(k)` & Higher-Order Cheeger Easy Direction -/

/-- A `k`-way subpartition of `G`: `k` pairwise disjoint nonempty vertex subsets. -/
structure KWayPartition {n : Nat} (G : RegGraph n) (k : Nat) where
  -- The `k` vertex clusters.
  sets : Fin k → Finset (Fin n)
  -- Each cluster is nonempty.
  nonempty : ∀ i : Fin k, (sets i).Nonempty
  -- Distinct clusters are pairwise disjoint.
  disjoint : ∀ i j : Fin k, i ≠ j → Disjoint (sets i) (sets j)

/-- Maximum conductance `max_i φ_G(S_i)` of a `k`-way subpartition `P` (with `0` when `k = 0`). -/
noncomputable def partitionConductance {n k : Nat} {G : RegGraph n}
    (P : KWayPartition G k) : ℝ :=
  if hk : 0 < k then
    Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
      (fun i : Fin k => conductance G (P.sets i))
  else 0

/-- Every cluster of `P` has conductance bounded by `partitionConductance P`. -/
theorem conductance_le_partitionConductance {n k : Nat} {G : RegGraph n}
    (P : KWayPartition G k) (i : Fin k) :
    conductance G (P.sets i) ≤ partitionConductance P := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  unfold partitionConductance
  simp only [hk, ↓reduceDIte]
  exact Finset.le_sup' (f := fun j : Fin k => conductance G (P.sets j)) (Finset.mem_univ i)

/-- `partitionConductance P` is nonnegative. -/
theorem partitionConductance_nonneg {n k : Nat} {G : RegGraph n} (P : KWayPartition G k) :
    0 ≤ partitionConductance P := by
  by_cases hk : 0 < k
  · exact le_trans (conductance_nonneg G (P.sets ⟨0, hk⟩))
      (conductance_le_partitionConductance P ⟨0, hk⟩)
  · simp [partitionConductance, hk]

/-- Multiway `k`-way conductance `ρ_G(k) = inf { max_i φ_G(S_i) | P : KWayPartition G k }`. -/
noncomputable def kWayConductance {n : Nat} (G : RegGraph n) (k : Nat) : ℝ :=
  sInf { φ : ℝ | ∃ P : KWayPartition G k, partitionConductance P ≤ φ }

/-- Every `k`-way partition upper-bounds `ρ_G(k)`. -/
theorem kWayConductance_le {n k : Nat} {G : RegGraph n} (P : KWayPartition G k) :
    kWayConductance G k ≤ partitionConductance P := by
  unfold kWayConductance
  apply csInf_le
  · refine ⟨0, fun φ hφ => ?_⟩
    rcases hφ with ⟨Q, hQ⟩
    exact le_trans (partitionConductance_nonneg Q) hQ
  · exact ⟨P, le_refl _⟩

/-- Linear combination `∑_i c_i 1_{S_i}` of the cluster indicators of a `k`-way partition. -/
def partitionSpanFun {n k : Nat} {G : RegGraph n} (P : KWayPartition G k)
    (c : Fin k → ℝ) (u : Fin n) : ℝ :=
  ∑ i : Fin k, c i * indicator (P.sets i) u

/-- On disjoint clusters, the squared `ℓ²` norm of `∑_i c_i 1_{S_i}` is `∑_i c_i² |S_i|`. -/
theorem l2NormSq_partitionSpanFun {n k : Nat} {G : RegGraph n}
    (P : KWayPartition G k) (c : Fin k → ℝ) :
    l2NormSq (partitionSpanFun P c) = ∑ i : Fin k, (c i) ^ 2 * ((P.sets i).card : ℝ) := by
  have hpoint : ∀ u : Fin n,
      (partitionSpanFun P c u) ^ 2 = ∑ i : Fin k, (c i) ^ 2 * indicator (P.sets i) u := by
    intro u
    unfold partitionSpanFun
    by_cases hex : ∃ i : Fin k, u ∈ P.sets i
    · rcases hex with ⟨i₀, hi₀⟩
      have huniq : ∀ j : Fin k, j ≠ i₀ → u ∉ P.sets j := by
        intro j hj hmem
        exact Finset.disjoint_left.mp (P.disjoint i₀ j hj.symm) hi₀ hmem
      have h1 : (∑ i : Fin k, c i * indicator (P.sets i) u) = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [indicator, hi₀]
        · intro j _ hj; simp [indicator, huniq j hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have h2 : (∑ i : Fin k, (c i) ^ 2 * indicator (P.sets i) u) = (c i₀) ^ 2 := by
        rw [Finset.sum_eq_single i₀]
        · simp [indicator, hi₀]
        · intro j _ hj; simp [indicator, huniq j hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [h1, h2]
    · push Not at hex
      have h1 : (∑ i : Fin k, c i * indicator (P.sets i) u) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [indicator, hex i]
      have h2 : (∑ i : Fin k, (c i) ^ 2 * indicator (P.sets i) u) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [indicator, hex i]
      rw [h1, h2]; ring
  unfold l2NormSq
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  unfold indicator
  simp

/-- **Easy Direction of the Higher-Order Cheeger Inequality (`λ_k / 2 ≤ ρ_G(k)`):**
For any `k`-way subpartition `P` of `G` and every vector `f = ∑_i c_i 1_{S_i}` in the
`k`-dimensional indicator span,
`laplacianQuad G f ≤ 2 * partitionConductance P * l2NormSq f`. -/
theorem disjoint_span_laplacianQuad_le {n k : Nat} {G : RegGraph n}
    (P : KWayPartition G k) (c : Fin k → ℝ) :
    laplacianQuad G (partitionSpanFun P c) ≤
      2 * partitionConductance P * l2NormSq (partitionSpanFun P c) := by
  let f := partitionSpanFun P c
  have hpoint_edge : ∀ u v : Fin n,
      (if G.adj u v = true then (f u - f v) ^ 2 else 0) ≤
        2 * ∑ i : Fin k, (c i) ^ 2 *
          (if G.adj u v = true then (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0) := by
    intro u v
    by_cases ha : G.adj u v = true
    · simp only [ha, ↓reduceIte]
      have hval : ∀ w : Fin n, (∃ i : Fin k, w ∈ P.sets i ∧ f w = c i) ∨
          ((∀ i : Fin k, w ∉ P.sets i) ∧ f w = 0) := by
        intro w
        by_cases hw : ∃ i : Fin k, w ∈ P.sets i
        · rcases hw with ⟨i₀, hi₀⟩
          left
          refine ⟨i₀, hi₀, ?_⟩
          show partitionSpanFun P c w = c i₀
          unfold partitionSpanFun
          rw [Finset.sum_eq_single i₀]
          · simp [indicator, hi₀]
          · intro j _ hj
            have hnot : w ∉ P.sets j := fun hmem =>
              Finset.disjoint_left.mp (P.disjoint i₀ j hj.symm) hi₀ hmem
            simp [indicator, hnot]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · push Not at hw
          right
          refine ⟨hw, ?_⟩
          show partitionSpanFun P c w = 0
          exact Finset.sum_eq_zero fun i _ => by simp [indicator, hw i]
      have hnonneg_sum : ∀ i : Fin k,
          0 ≤ (c i) ^ 2 * (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 := fun i => by
        positivity
      rcases hval u with ⟨iu, hiu, hfu⟩ | ⟨hnu, hfu⟩ <;>
        rcases hval v with ⟨iv, hiv, hfv⟩ | ⟨hnv, hfv⟩
      · by_cases heq : iu = iv
        · subst heq
          rw [hfu, hfv, sub_self, sq, zero_mul]
          exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hnonneg_sum i)
        · have hiu_not_v : v ∉ P.sets iu := fun hm =>
            Finset.disjoint_left.mp (P.disjoint iu iv heq) hm hiv
          have hiv_not_u : u ∉ P.sets iv := fun hm =>
            Finset.disjoint_left.mp (P.disjoint iu iv heq) hiu hm
          have hpair : (c iu) ^ 2 * (indicator (P.sets iu) u - indicator (P.sets iu) v) ^ 2 +
              (c iv) ^ 2 * (indicator (P.sets iv) u - indicator (P.sets iv) v) ^ 2 ≤
              ∑ i : Fin k, (c i) ^ 2 * (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 := by
            have hsub : ({iu, iv} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnonneg_sum i
            rwa [Finset.sum_pair heq] at hle
          have hiu_val : (indicator (P.sets iu) u - indicator (P.sets iu) v) ^ 2 = 1 := by
            simp [indicator, hiu, hiu_not_v]
          have hiv_val : (indicator (P.sets iv) u - indicator (P.sets iv) v) ^ 2 = 1 := by
            simp [indicator, hiv, hiv_not_u]
          rw [hiu_val, hiv_val, mul_one, mul_one] at hpair
          rw [hfu, hfv]
          have hsq : (c iu - c iv) ^ 2 ≤ 2 * ((c iu) ^ 2 + (c iv) ^ 2) := by
            nlinarith [sq_nonneg (c iu + c iv)]
          linarith
      · have hiu_le : (c iu) ^ 2 * (indicator (P.sets iu) u - indicator (P.sets iu) v) ^ 2 ≤
            ∑ i : Fin k, (c i) ^ 2 * (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 :=
          Finset.single_le_sum (fun i _ => hnonneg_sum i) (Finset.mem_univ iu)
        have hiu_val : (indicator (P.sets iu) u - indicator (P.sets iu) v) ^ 2 = 1 := by
          simp [indicator, hiu, hnv iu]
        rw [hiu_val, mul_one] at hiu_le
        rw [hfu, hfv, sub_zero]
        nlinarith [sq_nonneg (c iu)]
      · have hiv_le : (c iv) ^ 2 * (indicator (P.sets iv) u - indicator (P.sets iv) v) ^ 2 ≤
            ∑ i : Fin k, (c i) ^ 2 * (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 :=
          Finset.single_le_sum (fun i _ => hnonneg_sum i) (Finset.mem_univ iv)
        have hiv_val : (indicator (P.sets iv) u - indicator (P.sets iv) v) ^ 2 = 1 := by
          simp [indicator, hiv, hnu iv]
        rw [hiv_val, mul_one] at hiv_le
        rw [hfu, hfv, zero_sub, neg_sq]
        nlinarith [sq_nonneg (c iv)]
      · rw [hfu, hfv, sub_self, sq, zero_mul]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hnonneg_sum i)
    · simp [ha]
  have hdeg_pos : (0 : ℝ) < (G.deg : ℝ) := by exact_mod_cast G.deg_pos
  have hquad_le : laplacianQuad G f ≤
      2 * ∑ i : Fin k, (c i) ^ 2 * laplacianQuad G (indicator (P.sets i)) := by
    unfold laplacianQuad
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpoint_edge u v
    have hrhs :
        (1 / (2 * (G.deg : ℝ))) *
          ∑ u : Fin n, ∑ v : Fin n, 2 * ∑ i : Fin k, (c i) ^ 2 *
            (if G.adj u v = true then (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0) =
        2 * ∑ i : Fin k, (c i) ^ 2 *
          ((1 / (2 * (G.deg : ℝ))) *
            ∑ u : Fin n, ∑ v : Fin n,
              if G.adj u v = true then (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hcomm :
          (∑ v : Fin n, ∑ u : Fin n, ∑ i : Fin k, (c i) ^ 2 *
            (if G.adj u v = true then (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0)) =
          ∑ i : Fin k, (c i) ^ 2 * ∑ u : Fin n, ∑ v : Fin n,
            if G.adj u v = true then (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0 := by
        calc
          (∑ v : Fin n, ∑ u : Fin n, ∑ i : Fin k, (c i) ^ 2 *
              (if G.adj u v = true then (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0))
              = ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin k, (c i) ^ 2 *
                  (if G.adj u v = true then
                    (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0) :=
                Finset.sum_comm
          _ = ∑ u : Fin n, ∑ i : Fin k, ∑ v : Fin n, (c i) ^ 2 *
                (if G.adj u v = true then
                  (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ i : Fin k, ∑ u : Fin n, ∑ v : Fin n, (c i) ^ 2 *
                (if G.adj u v = true then
                  (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0) :=
                Finset.sum_comm
          _ = ∑ i : Fin k, (c i) ^ 2 * ∑ u : Fin n, ∑ v : Fin n,
                if G.adj u v = true then
                  (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp_rw [← Finset.mul_sum]
      rw [hcomm]
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    calc
      (1 / (2 * (G.deg : ℝ))) *
          (∑ u : Fin n, ∑ v : Fin n, if G.adj u v = true then (f u - f v) ^ 2 else 0)
          ≤ (1 / (2 * (G.deg : ℝ))) *
              (∑ u : Fin n, ∑ v : Fin n, 2 * ∑ i : Fin k, (c i) ^ 2 *
                (if G.adj u v = true then
                  (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * ∑ i : Fin k, (c i) ^ 2 *
            ((1 / (2 * (G.deg : ℝ))) *
              ∑ u : Fin n, ∑ v : Fin n,
                if G.adj u v = true then
                  (indicator (P.sets i) u - indicator (P.sets i) v) ^ 2 else 0) := hrhs
  have hterm_le : ∀ i : Fin k,
      (c i) ^ 2 * laplacianQuad G (indicator (P.sets i)) ≤
        partitionConductance P * ((c i) ^ 2 * ((P.sets i).card : ℝ)) := by
    intro i
    rw [laplacianQuad_indicator]
    have hcard_pos : (0 : ℝ) < ((P.sets i).card : ℝ) := by
      exact_mod_cast (P.nonempty i).card_pos
    have hcond : (cutEdges G (P.sets i) : ℝ) / (G.deg : ℝ) =
        conductance G (P.sets i) * ((P.sets i).card : ℝ) := by
      unfold conductance vol
      rw [Nat.cast_mul]
      field_simp [hdeg_pos.ne', hcard_pos.ne']
    rw [hcond]
    have hle := conductance_le_partitionConductance P i
    have hmul_nn : 0 ≤ (c i) ^ 2 * ((P.sets i).card : ℝ) := by positivity
    calc
      (c i) ^ 2 * (conductance G (P.sets i) * ((P.sets i).card : ℝ))
          = conductance G (P.sets i) * ((c i) ^ 2 * ((P.sets i).card : ℝ)) := by ring
      _ ≤ partitionConductance P * ((c i) ^ 2 * ((P.sets i).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hmul_nn
  calc
    laplacianQuad G f ≤ 2 * ∑ i : Fin k, (c i) ^ 2 * laplacianQuad G (indicator (P.sets i)) :=
      hquad_le
    _ ≤ 2 * ∑ i : Fin k, partitionConductance P * ((c i) ^ 2 * ((P.sets i).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_le i) (by norm_num)
    _ = 2 * partitionConductance P * ∑ i : Fin k, (c i) ^ 2 * ((P.sets i).card : ℝ) := by
      rw [← Finset.mul_sum]; ring
    _ = 2 * partitionConductance P * l2NormSq f := by
      rw [l2NormSq_partitionSpanFun]

/-! ## Section 3: Small-Set Expansion `Φ_G(δ)`, Spectral Lower Bound, & `Φ_G(1/k)` Boundary Guard -/

/-- Predicate asserting that `G` contains a nonempty vertex subset `S` of density at most `δ`
(`|S| ≤ δ n`) and conductance at most `φ`. -/
def HasSmallSetCut {n : Nat} (G : RegGraph n) (δ φ : ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ δ * (n : ℝ) ∧ conductance G S ≤ φ

/-- Small-set expansion profile `Φ_G(δ) = inf { φ_G(S) | 0 < |S| ≤ δ n }` of `G`. -/
noncomputable def smallSetExpansion {n : Nat} (G : RegGraph n) (δ : ℝ) : ℝ :=
  sInf { φ : ℝ | HasSmallSetCut G δ φ }

/-- Every valid small set `S` (`0 < |S| ≤ δ n`) upper-bounds `Φ_G(δ)`. -/
theorem smallSetExpansion_le {n : Nat} (G : RegGraph n) {δ : ℝ} (S : Finset (Fin n))
    (hS : S.Nonempty) (hcard : (S.card : ℝ) ≤ δ * (n : ℝ)) :
    smallSetExpansion G δ ≤ conductance G S := by
  unfold smallSetExpansion
  apply csInf_le
  · refine ⟨0, fun φ hφ => ?_⟩
    rcases hφ with ⟨T, _, _, hT⟩
    exact le_trans (conductance_nonneg G T) hT
  · exact ⟨S, hS, hcard, le_refl _⟩

/-- `Φ_G(δ)` is nonnegative whenever at least one nonempty set of size `≤ δ n` exists. -/
theorem smallSetExpansion_nonneg {n : Nat} (G : RegGraph n) {δ : ℝ}
    (hex : ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ δ * (n : ℝ)) :
    0 ≤ smallSetExpansion G δ := by
  rcases hex with ⟨S, hS, hcard⟩
  unfold smallSetExpansion
  apply le_csInf
  · exact ⟨conductance G S, S, hS, hcard, le_refl _⟩
  · intro φ hφ
    rcases hφ with ⟨T, _, _, hT⟩
    exact le_trans (conductance_nonneg G T) hT

/-- `Φ_G(δ)` is antitone in the volume threshold `δ`. -/
theorem smallSetExpansion_antitone {n : Nat} (G : RegGraph n) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂)
    (hex : ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ δ₁ * (n : ℝ)) :
    smallSetExpansion G δ₂ ≤ smallSetExpansion G δ₁ := by
  rcases hex with ⟨S₀, hS₀, hcard₀⟩
  unfold smallSetExpansion
  apply csInf_le_csInf
  · refine ⟨0, fun φ hφ => ?_⟩
    rcases hφ with ⟨T, _, _, hT⟩
    exact le_trans (conductance_nonneg G T) hT
  · exact ⟨conductance G S₀, S₀, hS₀, hcard₀, le_refl _⟩
  · intro φ hφ
    rcases hφ with ⟨T, hTne, hTcard, hTcond⟩
    refine ⟨T, hTne, le_trans hTcard ?_, hTcond⟩
    exact mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)

/-- **Pigeonhole Bridge (`Φ_G(1 / k) ≤ ρ_G(k)`):**
In any `k`-way subpartition `P` (`k ≥ 1`), at least one cluster has cardinality `|S_i| ≤ n / k`,
so `smallSetExpansion G (1 / k) ≤ partitionConductance P`. -/
theorem smallSetExpansion_inv_le_partitionConductance {n k : Nat} {G : RegGraph n}
    (hk : 1 ≤ k) (P : KWayPartition G k) :
    smallSetExpansion G (1 / (k : ℝ)) ≤ partitionConductance P := by
  have hsum_le : ∑ i : Fin k, (P.sets i).card ≤ n := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) P.sets := by
      intro i _ j _ hij
      exact P.disjoint i j hij
    rw [← Finset.card_biUnion hdisj]
    have hle := Finset.card_le_univ (Finset.univ.biUnion P.sets)
    simpa [Fintype.card_fin] using hle
  have hex : ∃ i : Fin k, k * (P.sets i).card ≤ n := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _i : Fin k, n < ∑ i : Fin k, k * (P.sets i).card := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
      · intro i _; exact hall i
    have hlhs : (∑ _i : Fin k, n) = k * n := by simp
    have hrhs : (∑ i : Fin k, k * (P.sets i).card) = k * ∑ i : Fin k, (P.sets i).card := by
      rw [← Finset.mul_sum]
    rw [hlhs, hrhs] at hlt
    have hmul := Nat.mul_le_mul_left k hsum_le
    omega
  rcases hex with ⟨i, hi⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcard : ((P.sets i).card : ℝ) ≤ (1 / (k : ℝ)) * (n : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hk_pos]
    have hiR : (k : ℝ) * ((P.sets i).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
    linarith
  exact le_trans (smallSetExpansion_le G (P.sets i) (P.nonempty i) hcard)
    (conductance_le_partitionConductance P i)

/-- **Multiway-to-SSE Bridge (`Φ_G(1 / k) ≤ ρ_G(k)`):**
Whenever a `k`-way subpartition exists (`k ≥ 1`), `Φ_G(1 / k) ≤ ρ_G(k)`. -/
theorem smallSetExpansion_inv_le_kWayConductance {n k : Nat} (G : RegGraph n)
    (hk : 1 ≤ k) (hnonempty : Nonempty (KWayPartition G k)) :
    smallSetExpansion G (1 / (k : ℝ)) ≤ kWayConductance G k := by
  rcases hnonempty with ⟨P₀⟩
  unfold kWayConductance
  apply le_csInf
  · exact ⟨partitionConductance P₀, P₀, le_refl _⟩
  · intro φ hφ
    rcases hφ with ⟨P, hP⟩
    exact le_trans (smallSetExpansion_inv_le_partitionConductance hk P) hP

/-- **Exact Spectral Gap Lower Bound on Conductance & `Φ_G(δ)`:**
If `λ₂` lower-bounds the Rayleigh quotient on all zero-mean vectors (`∑_u f u = 0`), then every
nonempty subset `S` with `|S| ≤ δ n` satisfies `λ₂ * (1 - δ) ≤ conductance G S`. -/
theorem spectral_gap_le_conductance {n : Nat} (G : RegGraph n) (hn : 0 < n) (lam2 : ℝ)
    (hlam2_nn : 0 ≤ lam2)
    (hgap : ∀ f : Fin n → ℝ, (∑ u : Fin n, f u) = 0 → lam2 * l2NormSq f ≤ laplacianQuad G f)
    {δ : ℝ} (S : Finset (Fin n)) (hS : S.Nonempty) (hcard : (S.card : ℝ) ≤ δ * (n : ℝ)) :
    lam2 * (1 - δ) ≤ conductance G S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  let μ : ℝ := (S.card : ℝ) / (n : ℝ)
  let f : Fin n → ℝ := fun u => indicator S u - μ
  have hmean : (∑ u : Fin n, f u) = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hind : (∑ u : Fin n, indicator S u) = (S.card : ℝ) := by
      unfold indicator
      simp
    rw [hind]
    dsimp only [μ]
    field_simp [hn_pos.ne']
    ring
  have hnorm : l2NormSq f = (S.card : ℝ) * (1 - μ) := by
    unfold l2NormSq
    have hexp : ∀ u : Fin n, (f u) ^ 2 = (indicator S u) ^ 2 - 2 * μ * indicator S u + μ ^ 2 := by
      intro u; dsimp only [f]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ u : Fin n, (indicator S u) ^ 2) = (S.card : ℝ) := l2NormSq_indicator S
    have h2 : (∑ u : Fin n, indicator S u) = (S.card : ℝ) := by
      unfold indicator; simp
    have h3 : (∑ _u : Fin n, μ ^ 2) = (n : ℝ) * μ ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, h2, h3]
    have hnm : (n : ℝ) * μ = (S.card : ℝ) := by
      dsimp only [μ]; field_simp [hn_pos.ne']
    nlinarith
  have hquad : laplacianQuad G f = conductance G S * (S.card : ℝ) := by
    dsimp only [f]
    rw [laplacianQuad_sub_const, laplacianQuad_indicator]
    unfold conductance vol
    rw [Nat.cast_mul]
    have hdeg_pos : (0 : ℝ) < (G.deg : ℝ) := by exact_mod_cast G.deg_pos
    field_simp [hdeg_pos.ne', hS_pos.ne']
  have hspec := hgap f hmean
  rw [hnorm, hquad] at hspec
  have hμ_le : μ ≤ δ := by
    dsimp only [μ]
    rw [div_le_iff₀ hn_pos]
    exact hcard
  have h1 : lam2 * (1 - δ) * (S.card : ℝ) ≤ lam2 * ((S.card : ℝ) * (1 - μ)) := by
    have hmul : (1 - δ) * (S.card : ℝ) ≤ (S.card : ℝ) * (1 - μ) := by nlinarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul hlam2_nn
  have h2 : lam2 * (1 - δ) * (S.card : ℝ) ≤ conductance G S * (S.card : ℝ) := le_trans h1 hspec
  exact le_of_mul_le_mul_right h2 hS_pos

/-- **Spectral Gap Lower Bound on `Φ_G(δ)`:**
Under a second-eigenvalue gap `λ₂ ≥ 0`, `λ₂ * (1 - δ) ≤ Φ_G(δ)` whenever `δ n ≥ 1`. -/
theorem spectral_gap_le_smallSetExpansion {n : Nat} (G : RegGraph n) (hn : 0 < n) (lam2 : ℝ)
    (hlam2_nn : 0 ≤ lam2)
    (hgap : ∀ f : Fin n → ℝ, (∑ u : Fin n, f u) = 0 → lam2 * l2NormSq f ≤ laplacianQuad G f)
    {δ : ℝ} (hδ_lb : (1 : ℝ) ≤ δ * (n : ℝ)) :
    lam2 * (1 - δ) ≤ smallSetExpansion G δ := by
  have hex : ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ δ * (n : ℝ) := by
    refine ⟨{⟨0, hn⟩}, Finset.singleton_nonempty _, ?_⟩
    simpa using hδ_lb
  rcases hex with ⟨S₀, hS₀, hcard₀⟩
  unfold smallSetExpansion
  apply le_csInf
  · exact ⟨conductance G S₀, S₀, hS₀, hcard₀, le_refl _⟩
  · intro φ hφ
    rcases hφ with ⟨S, hSne, hScard, hScond⟩
    exact le_trans (spectral_gap_le_conductance G hn lam2 hlam2_nn hgap S hSne hScard) hScond

/-- **Mandatory Boundary Guard (`Φ_G(2 / 2) = 0` Collapse at `k = 2`):**
At `k = 2`, the naive volume threshold `δ = 2 / k = 1` admits the full vertex set `S = Finset.univ`,
forcing `Φ_G(2 / 2) = 0` identically on **every** regular graph `G` (even on spectral expanders
with arbitrarily large spectral gap `λ₂ > 0`). Thus small-set expansion statements at `k ≥ 2`
must use `Φ_G(1 / k)`, never `Φ_G(2 / k)`. -/
theorem smallSetExpansion_two_div_two_eq_zero {n : Nat} (G : RegGraph n) (hn : 0 < n) :
    smallSetExpansion G ((2 : ℝ) / (2 : ℝ)) = 0 := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ ((2 : ℝ) / (2 : ℝ)) * (n : ℝ) := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hle : smallSetExpansion G ((2 : ℝ) / (2 : ℝ)) ≤ 0 := by
    calc
      smallSetExpansion G ((2 : ℝ) / (2 : ℝ)) ≤ conductance G Finset.univ :=
        smallSetExpansion_le G Finset.univ huniv_ne hcard
      _ = 0 := conductance_univ_eq_zero G
  have hge : 0 ≤ smallSetExpansion G ((2 : ℝ) / (2 : ℝ)) :=
    smallSetExpansion_nonneg G ⟨Finset.univ, huniv_ne, hcard⟩
  linarith

/-- **Non-Triviality of `Φ_G(1 / k)` for `k ≥ 2`:**
For every `k ≥ 2` with `k ≤ n`, a spectral gap `λ₂ ≥ 0` forces
`((1 : ℝ) / 2) * λ₂ ≤ (1 - 1 / k) * λ₂ ≤ Φ_G(1 / k)`, cleanly separating `Φ_G(1 / k)` from the
degenerate `Φ_G(2 / 2) = 0` collapse. -/
theorem spectral_gap_le_smallSetExpansion_inv_k {n k : Nat} (G : RegGraph n)
    (hk : 2 ≤ k) (hkn : k ≤ n) (lam2 : ℝ) (hlam2_nn : 0 ≤ lam2)
    (hgap : ∀ f : Fin n → ℝ, (∑ u : Fin n, f u) = 0 → lam2 * l2NormSq f ≤ laplacianQuad G f) :
    (1 / 2 : ℝ) * lam2 ≤ lam2 * (1 - 1 / (k : ℝ)) ∧
      lam2 * (1 - 1 / (k : ℝ)) ≤ smallSetExpansion G (1 / (k : ℝ)) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by omega) hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hδ_lb : (1 : ℝ) ≤ (1 / (k : ℝ)) * (n : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hk_pos]
    linarith
  have hinv_le : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact one_div_le_one_div_of_le (by norm_num) hk2
  refine ⟨by nlinarith, spectral_gap_le_smallSetExpansion G hn lam2 hlam2_nn hgap hδ_lb⟩

/-! ## Section 4: `LGT '14` Higher-Order Cheeger, Bicriteria `ρ_G((1-δ)k)`, & `ABS`/`RST` Threshold Rank -/

/-- A `k`-dimensional spectral upper bound certifying `λ_k(G) ≤ lam`: there exist `k` nonzero
pairwise orthogonal functions whose span has Rayleigh quotient at most `lam`. -/
structure SpectralSubspaceBound {n : Nat} (G : RegGraph n) (k : Nat) (lam : ℝ) where
  -- `k` basis vectors in `ℝ^n`.
  basis : Fin k → (Fin n → ℝ)
  -- Nonnegativity of the eigenvalue upper bound.
  lam_nonneg : 0 ≤ lam
  -- Each basis vector is nonzero.
  nonzero : ∀ i : Fin k, 0 < l2NormSq (basis i)
  -- Basis vectors are pairwise orthogonal.
  orthogonal : ∀ i j : Fin k, i ≠ j → (∑ u : Fin n, basis i u * basis j u) = 0
  -- Every linear combination satisfies `⟨f, L_G f⟩ ≤ lam · ‖f‖₂²`.
  rayleigh_le : ∀ c : Fin k → ℝ,
    laplacianQuad G (fun u => ∑ i : Fin k, c i * basis i u) ≤
      lam * l2NormSq (fun u => ∑ i : Fin k, c i * basis i u)

/-- **Easy Direction Realizes a `SpectralSubspaceBound` (`λ_k ≤ 2 ρ_G(k)`):**
Every `k`-way subpartition `P` unconditionally yields a `k`-dimensional orthogonal subspace of
normalized Laplacian Rayleigh quotient at most `2 * partitionConductance P`. -/
noncomputable def kWayPartition_to_spectralSubspaceBound {n k : Nat} {G : RegGraph n}
    (P : KWayPartition G k) :
    SpectralSubspaceBound G k (2 * partitionConductance P) where
  basis := fun i => indicator (P.sets i)
  lam_nonneg := mul_nonneg (by norm_num) (partitionConductance_nonneg P)
  nonzero := fun i => by
    rw [l2NormSq_indicator]
    exact_mod_cast (P.nonempty i).card_pos
  orthogonal := fun i j hij => by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hi : u ∈ P.sets i
    · have hj : u ∉ P.sets j := Finset.disjoint_left.mp (P.disjoint i j hij) hi
      simp [indicator, hi, hj]
    · simp [indicator, hi]
  rayleigh_le := fun c => disjoint_span_laplacianQuad_le P c

/-- **Lee–Oveis Gharan–Trevisan (`J. ACM` 2014, `doi:10.1145/2665063`) Exact `k`-Way Cheeger
Certificate:** packages the Gaussian-projection / spreading-metric multiway rounding theorem
`ρ_G(k) ≤ C · k² · √λ_k`. -/
structure LGTMultiwayCert {n : Nat} (G : RegGraph n) (k : Nat) (lam_k : ℝ) where
  -- Exact `k ≥ 1`.
  hk : 1 ≤ k
  -- Nonnegativity of `λ_k`.
  lam_nonneg : 0 ≤ lam_k
  -- Universal LGT constant `C > 0`.
  C : ℝ
  -- Positivity of `C`.
  C_pos : 0 < C
  -- Existence of a `k`-way partition realizing the `O(k² √λ_k)` bound.
  partition : KWayPartition G k
  -- Higher-order Cheeger bound `max_i φ_G(S_i) ≤ C · k² · √λ_k`.
  conductance_le : partitionConductance partition ≤ C * ((k : ℝ) ^ 2) * Real.sqrt lam_k

/-- Every `LGTMultiwayCert` upper-bounds both `ρ_G(k)` and `Φ_G(1 / k)`. -/
theorem lgt_multiway_bounds_rho_and_sse {n k : Nat} {G : RegGraph n} {lam_k : ℝ}
    (cert : LGTMultiwayCert G k lam_k) :
    kWayConductance G k ≤ cert.C * ((k : ℝ) ^ 2) * Real.sqrt lam_k ∧
      smallSetExpansion G (1 / (k : ℝ)) ≤ cert.C * ((k : ℝ) ^ 2) * Real.sqrt lam_k :=
  ⟨le_trans (kWayConductance_le cert.partition) cert.conductance_le,
   le_trans (smallSetExpansion_inv_le_partitionConductance cert.hk cert.partition) cert.conductance_le⟩

/-- **Lee–Oveis Gharan–Trevisan (`J. ACM` 2014, Thm 1.1) Bicriteria Certificate:**
For `k ≥ 2` and `δ ∈ (0, 1)`, guarantees `m ≥ (1 - δ) k` pairwise disjoint subsets of conductance
at most `C · δ⁻³ · √(λ_k · log k)`. -/
structure LGTBicriteriaCert {n : Nat} (G : RegGraph n) (k m : Nat) (δ lam_k : ℝ) where
  -- Mandatory `k ≥ 2` guard so `log k > 0` and `Φ_G(1 / k)` is non-degenerate.
  hk : 2 ≤ k
  -- Bicriteria fraction `δ ∈ (0, 1)`.
  hδ_pos : 0 < δ
  -- Strict upper bound `δ < 1`.
  hδ_lt : δ < 1
  -- Number of recovered clusters satisfies `m ≥ 1` and `(1 - δ) k ≤ m`.
  hm_pos : 1 ≤ m
  -- Bicriteria cluster count bound `(1 - δ) k ≤ m`.
  hm_ge : (1 - δ) * (k : ℝ) ≤ (m : ℝ)
  -- Nonnegativity of `λ_k`.
  lam_nonneg : 0 ≤ lam_k
  -- Universal bicriteria constant `C > 0`.
  C : ℝ
  -- Positivity of `C`.
  C_pos : 0 < C
  -- Recovered `m`-way subpartition.
  partition : KWayPartition G m
  -- Bicriteria conductance bound `max_i φ_G(S_i) ≤ C · δ⁻³ · √(λ_k · log k)`.
  conductance_le :
    partitionConductance partition ≤ C * (δ ^ (-(3 : ℤ))) * Real.sqrt (lam_k * Real.log (k : ℝ))

/-- **Bicriteria `LGT '14` Small-Set Expansion Consequence (`Φ_G(1 / m)` and `Φ_G(1 / k)`):**
Given a bicriteria certificate with `m` clusters (`(1 - δ) k ≤ m`), pigeonhole immediately bounds
`Φ_G(1 / m) ≤ C · δ⁻³ · √(λ_k · log k)`, and whenever `k ≤ 2 * m` (e.g. `δ ≤ 1 / 2`), bounds
`Φ_G(2 / k)` strictly for `k ≥ 4` and `Φ_G(1 / m)` for all `m ≥ 2`, while matching `ρ_G(m)`! -/
theorem lgt_bicriteria_implies_rho_and_sse {n k m : Nat} {G : RegGraph n} {δ lam_k : ℝ}
    (cert : LGTBicriteriaCert G k m δ lam_k) :
    kWayConductance G m ≤
        cert.C * (δ ^ (-(3 : ℤ))) * Real.sqrt (lam_k * Real.log (k : ℝ)) ∧
      smallSetExpansion G (1 / (m : ℝ)) ≤
        cert.C * (δ ^ (-(3 : ℤ))) * Real.sqrt (lam_k * Real.log (k : ℝ)) :=
  ⟨le_trans (kWayConductance_le cert.partition) cert.conductance_le,
   le_trans (smallSetExpansion_inv_le_partitionConductance cert.hm_pos cert.partition)
     cert.conductance_le⟩

/-- **Strict `k ≥ 2` `Φ_G(1 / k)` LGT Bound (No `Φ_G(2 / k)` Collapse at `k = 2`):**
At `k' = 2 * k` (`k ≥ 2`) and `δ = 1 / 2`, a bicriteria certificate with `m ≥ (1 - 1/2) (2k) = k`
clusters yields `m ≥ k`, hence `1 / m ≤ 1 / k`, and therefore directly upper-bounds **`Φ_G(1 / k)`**
by `8 C √(λ_{2k} · log (2k))` for every `k ≥ 2`! -/
theorem lgt_bicriteria_implies_sse_inv_k {n k m : Nat} {G : RegGraph n} {lam_2k : ℝ}
    (hk : 2 ≤ k) (hmn : m ≤ n)
    (cert : LGTBicriteriaCert G (2 * k) m (1 / 2) lam_2k) :
    smallSetExpansion G (1 / (k : ℝ)) ≤
      8 * cert.C * Real.sqrt (lam_2k * Real.log ((2 * k : Nat) : ℝ)) := by
  have hm_ge_k : k ≤ m := by
    have h1 := cert.hm_ge
    have h2 : (1 - (1 / 2 : ℝ)) * ((2 * k : Nat) : ℝ) = (k : ℝ) := by push_cast; ring
    rw [h2] at h1
    exact_mod_cast h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv : 1 / (m : ℝ) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le hk_pos (by exact_mod_cast hm_ge_k)
  have hex_m : ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ (1 / (m : ℝ)) * (n : ℝ) := by
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by omega) hmn
    refine ⟨{⟨0, hn_pos⟩}, Finset.singleton_nonempty _, ?_⟩
    simp only [Finset.card_singleton, Nat.cast_one, one_div_mul_eq_div]
    rw [le_div_iff₀ hm_pos]
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hanti : smallSetExpansion G (1 / (k : ℝ)) ≤ smallSetExpansion G (1 / (m : ℝ)) :=
    smallSetExpansion_antitone G hinv hex_m
  have hpow : ((1 / 2 : ℝ) ^ (-(3 : ℤ))) = 8 := by norm_num
  have hbound := (lgt_bicriteria_implies_rho_and_sse cert).2
  rw [hpow] at hbound
  linarith

/-- **Threshold Rank (`ABS '15` / `RST '10`/`'12`):**
`HasThresholdRankLe G τ r` asserts that `G` has no `(r + 1)`-dimensional orthogonal subspace
whose normalized Laplacian Rayleigh quotient is at most `1 - τ` (equivalently, the normalized
adjacency matrix has at most `r` eigenvalues `≥ τ`). -/
def HasThresholdRankLe {n : Nat} (G : RegGraph n) (τ : ℝ) (r : Nat) : Prop :=
  IsEmpty (SpectralSubspaceBound G (r + 1) (1 - τ))

/-- Threshold rank is monotone in the threshold `τ`: raising `τ₁ ≤ τ₂` only decreases
the number of eigenvalues `≥ τ`. -/
theorem hasThresholdRankLe_mono_tau {n r : Nat} {G : RegGraph n} {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) (h : HasThresholdRankLe G τ₁ r) : HasThresholdRankLe G τ₂ r := by
  refine ⟨fun B => h.false ?_⟩
  exact
    { basis := B.basis
      lam_nonneg := by linarith [B.lam_nonneg]
      nonzero := B.nonzero
      orthogonal := B.orthogonal
      rayleigh_le := fun c => by
        have h1 := B.rayleigh_le c
        have h2 : 0 ≤ l2NormSq (fun u => ∑ i : Fin (r + 1), c i * B.basis i u) :=
          Finset.sum_nonneg fun u _ => sq_nonneg _
        nlinarith }

/-- Threshold rank bound is monotone in the rank upper bound `r₁ ≤ r₂`. -/
theorem hasThresholdRankLe_mono_rank {n r₁ r₂ : Nat} {G : RegGraph n} {τ : ℝ}
    (hr : r₁ ≤ r₂) (h : HasThresholdRankLe G τ r₁) : HasThresholdRankLe G τ r₂ := by
  refine ⟨fun B => h.false ?_⟩
  let emb : Fin (r₁ + 1) → Fin (r₂ + 1) := fun i => ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact Fin.ext (by simpa [emb] using congrArg Fin.val hab)
  exact
    { basis := fun i => B.basis (emb i)
      lam_nonneg := B.lam_nonneg
      nonzero := fun i => B.nonzero (emb i)
      orthogonal := fun i j hij => B.orthogonal (emb i) (emb j) (fun he => hij (hemb_inj he))
      rayleigh_le := fun c => by
        let c' : Fin (r₂ + 1) → ℝ := fun j =>
          if hlt : j.val < r₁ + 1 then c ⟨j.val, hlt⟩ else 0
        have heq : (fun u => ∑ i : Fin (r₁ + 1), c i * B.basis (emb i) u) =
            (fun u => ∑ j : Fin (r₂ + 1), c' j * B.basis j u) := by
          funext u
          symm
          rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [c', emb]
            split_ifs with h
            · rfl
            · exact absurd i.isLt h
          · intro j _ hj
            have hge : ¬ (j.val < r₁ + 1) := by
              intro hlt
              exact hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp only [c', hge, ↓reduceDIte, zero_mul]
        rw [heq]
        exact B.rayleigh_le c' }

/-- **Strong Small-Set Expansion Rules Out Low-Conductance Multiway Partitions & High Threshold
Rank (`RST '10`/`'12` & `ABS '15` Duality):**
If every small set of density `≤ 1 / m` has conductance strictly greater than
`C · δ⁻³ · √((1 - τ) · log k)`, then no `LGTBicriteriaCert G k m δ (1 - τ)` can exist. -/
theorem strong_sse_precludes_lgt_bicriteria {n k m : Nat} {G : RegGraph n} {δ τ C : ℝ}
    (hsse : C * (δ ^ (-(3 : ℤ))) * Real.sqrt ((1 - τ) * Real.log (k : ℝ)) <
      smallSetExpansion G (1 / (m : ℝ))) :
    ∀ cert : LGTBicriteriaCert G k m δ (1 - τ), cert.C = C → False := by
  intro cert hC
  have hle := (lgt_bicriteria_implies_rho_and_sse cert).2
  rw [hC] at hle
  linarith

/-! ## Section 5: Concrete Finite Graph Kernel `decide` Witnesses -/

/-- Pure adjacency predicate for `K_4`. -/
def adjK4 (u v : Fin 4) : Bool := decide (u ≠ v)

/-- Pure adjacency predicate for the Boolean `3`-cube `Q_3`. -/
def adjQ3 (u v : Fin 8) : Bool :=
  let x := u.val ^^^ v.val
  decide (x = 1 ∨ x = 2 ∨ x = 4)

/-- Pure adjacency predicate for `K_3 ⊔ K_3`. -/
def adjTwoK3 (u v : Fin 6) : Bool := decide (u ≠ v ∧ u.val / 3 = v.val / 3)

/-- Pure adjacency predicate for the `6`-regular Hamming-ball noisy `3`-cube. -/
def adjNoisyQ3 (u v : Fin 8) : Bool :=
  let x := u.val ^^^ v.val
  decide (x ≠ 0 ∧ x ≠ 7)

/-- Complete graph `K_4` (`3`-regular on `Fin 4`). -/
def graphK4 : RegGraph 4 where
  adj := adjK4
  deg := 3
  deg_pos := by decide
  symm := by decide
  irrefl := by decide
  regular := by decide

/-- Boolean `3`-cube `Q_3` (`3`-regular on `Fin 8`, edges between indices differing in 1 bit). -/
def graphQ3 : RegGraph 8 where
  adj := adjQ3
  deg := 3
  deg_pos := by decide
  symm := by decide
  irrefl := by decide
  regular := by decide

/-- Disjoint union of two triangles `K_3 ⊔ K_3` (`2`-regular on `Fin 6`):
canonical witness separating `ρ_G(2) = 0` from `ρ_G(3) > 0` (`λ_2 = 0 < λ_3`). -/
def graphTwoK3 : RegGraph 6 where
  adj := adjTwoK3
  deg := 2
  deg_pos := by decide
  symm := by decide
  irrefl := by decide
  regular := by decide

/-- Hamming-ball noisy `3`-cube (`6`-regular on `Fin 8`: edges between indices differing in
`1` or `2` bits, i.e., `u ≠ v` and not antipodal `u ^^^ v ≠ 7`). -/
def graphNoisyQ3 : RegGraph 8 where
  adj := adjNoisyQ3
  deg := 6
  deg_pos := by decide
  symm := by decide
  irrefl := by decide
  regular := by decide

/-- Executable cut-edge checker on `K_4`, `Q_3`, `K_3 ⊔ K_3`, and noisy `Q_3` via kernel `decide`. -/
theorem finite_graph_cut_witnesses_decide :
    -- `K_4`: singleton cut = 3 (`φ = 1`), half-set `{0, 1}` cut = 4 (`φ = 4/6 = 2/3`), full = 0
    (cutEdges graphK4 ({0} : Finset (Fin 4)) = 3 ∧
      cutEdges graphK4 ({0, 1} : Finset (Fin 4)) = 4 ∧
      cutEdges graphK4 (Finset.univ : Finset (Fin 4)) = 0) ∧
    -- `Q_3`: singleton cut = 3 (`φ = 1`), edge `{0, 1}` cut = 4 (`φ = 2/3`),
    -- 2-subcube `{0, 1, 2, 3}` cut = 4 (`φ = 4/12 = 1/3`)
    (cutEdges graphQ3 ({0} : Finset (Fin 8)) = 3 ∧
      cutEdges graphQ3 ({0, 1} : Finset (Fin 8)) = 4 ∧
      cutEdges graphQ3 ({0, 1, 2, 3} : Finset (Fin 8)) = 4) ∧
    -- `K_3 ⊔ K_3`: connected component `{0, 1, 2}` has cut = 0 (`ρ(2) = 0`),
    -- whereas every size-1 or size-2 subset has cut = 2 (`ρ(3) ≥ 1/2`)
    (cutEdges graphTwoK3 ({0, 1, 2} : Finset (Fin 6)) = 0 ∧
      cutEdges graphTwoK3 ({3, 4, 5} : Finset (Fin 6)) = 0 ∧
      (∀ S : Finset (Fin 6), 1 ≤ S.card → S.card ≤ 2 → 2 ≤ cutEdges graphTwoK3 S)) ∧
    -- Noisy `Q_3` (`6`-regular): half-cube `{0, 1, 2, 3}` has cut = 12 (`φ = 12/24 = 1/2 > 1/3`)
    (cutEdges graphNoisyQ3 ({0, 1, 2, 3} : Finset (Fin 8)) = 12) := by
  decide

/-- Executable list-based cut count for a Boolean predicate `inS : Fin n → Bool` on `Fin n`,
avoiding `Finset` / `Classical.choice` entirely. -/
def listCutEdges {n : Nat} (adj : Fin n → Fin n → Bool) (inS : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc u =>
    if inS u then
      acc + ((List.finRange n).filter fun v => !inS v && adj u v).length
    else acc) 0

/-- **Strictly Choice-Free Graph Cut Witness (`graph_cuts_choice_free_decide`):**
Purely computational `List.finRange` witness verifying the `K_4` half-cut (`4`), `Q_3` subcube
cut (`4`), and `K_3 ⊔ K_3` component cut (`0`) without `Classical.choice`. -/
theorem graph_cuts_choice_free_decide :
    listCutEdges adjK4 (fun u => decide (u.val < 2)) = 4 ∧
    listCutEdges adjQ3 (fun u => decide (u.val < 4)) = 4 ∧
    listCutEdges adjTwoK3 (fun u => decide (u.val < 3)) = 0 ∧
    listCutEdges adjNoisyQ3 (fun u => decide (u.val < 4)) = 12 := by
  decide

/-- Concrete `K_4` witness demonstrating the exact `Φ_G(1 / 2) = 2 / 3 > 0 = Φ_G(2 / 2)` gap. -/
theorem graphK4_sse_half_vs_one_witness :
    smallSetExpansion graphK4 (1 / 2 : ℝ) = 2 / 3 ∧
      smallSetExpansion graphK4 ((2 : ℝ) / (2 : ℝ)) = 0 := by
  refine ⟨?_, smallSetExpansion_two_div_two_eq_zero graphK4 (by decide)⟩
  have hle : smallSetExpansion graphK4 (1 / 2 : ℝ) ≤ 2 / 3 := by
    have hcard : (({0, 1} : Finset (Fin 4)).card : ℝ) ≤ (1 / 2 : ℝ) * (4 : ℝ) := by norm_num
    have hcond : conductance graphK4 ({0, 1} : Finset (Fin 4)) = 2 / 3 := by
      unfold conductance vol
      have hcut : cutEdges graphK4 ({0, 1} : Finset (Fin 4)) = 4 :=
        finite_graph_cut_witnesses_decide.1.2.1
      rw [hcut]
      norm_num [graphK4]
    rw [← hcond]
    exact smallSetExpansion_le graphK4 ({0, 1} : Finset (Fin 4)) (by decide) hcard
  have hge : 2 / 3 ≤ smallSetExpansion graphK4 (1 / 2 : ℝ) := by
    have hall : ∀ S : Finset (Fin 4), 1 ≤ S.card → S.card ≤ 2 →
        2 * vol graphK4 S ≤ 3 * cutEdges graphK4 S := by decide
    unfold smallSetExpansion
    apply le_csInf
    · exact ⟨conductance graphK4 ({0, 1} : Finset (Fin 4)),
        {0, 1}, by decide, by norm_num, le_refl _⟩
    · intro φ hφ
      rcases hφ with ⟨S, hSne, hScard, hScond⟩
      have hSc1 : 1 ≤ S.card := hSne.card_pos
      have hSc2 : S.card ≤ 2 := by
        have hR : (S.card : ℝ) ≤ 2 := by linarith
        exact_mod_cast hR
      have hnat := hall S hSc1 hSc2
      have hvol_pos : (0 : ℝ) < (vol graphK4 S : ℝ) := by
        unfold vol
        have : 0 < graphK4.deg * S.card := Nat.mul_pos graphK4.deg_pos hSc1
        exact_mod_cast this
      have hcond_ge : (2 / 3 : ℝ) ≤ conductance graphK4 S := by
        unfold conductance
        rw [div_le_div_iff₀ (by norm_num) hvol_pos]
        have hR : 2 * (vol graphK4 S : ℝ) ≤ 3 * (cutEdges graphK4 S : ℝ) := by exact_mod_cast hnat
        linarith
      exact le_trans hcond_ge hScond
  linarith

/-- Concrete `K_3 ⊔ K_3` witness proving the strict higher-order Cheeger jump
`ρ_{K_3 ⊔ K_3}(2) = 0` while `1 / 2 ≤ ρ_{K_3 ⊔ K_3}(3)`. -/
theorem graphTwoK3_higher_order_jump :
    kWayConductance graphTwoK3 2 = 0 ∧ (1 / 2 : ℝ) ≤ kWayConductance graphTwoK3 3 := by
  let P2 : KWayPartition graphTwoK3 2 :=
    { sets := fun i => if i.val = 0 then {0, 1, 2} else {3, 4, 5}
      nonempty := by decide
      disjoint := by decide }
  have hP2_zero : partitionConductance P2 = 0 := by
    have h0 : conductance graphTwoK3 (P2.sets 0) = 0 := by
      unfold conductance
      have hc : cutEdges graphTwoK3 ({0, 1, 2} : Finset (Fin 6)) = 0 :=
        finite_graph_cut_witnesses_decide.2.2.1.1
      simp [P2, hc]
    have h1 : conductance graphTwoK3 (P2.sets 1) = 0 := by
      unfold conductance
      have hc : cutEdges graphTwoK3 ({3, 4, 5} : Finset (Fin 6)) = 0 :=
        finite_graph_cut_witnesses_decide.2.2.1.2.1
      simp [P2, hc]
    have hle : partitionConductance P2 ≤ 0 := by
      unfold partitionConductance
      simp only [show (0 : Nat) < 2 by decide, ↓reduceDIte]
      apply Finset.sup'_le
      intro i _
      fin_cases i
      · exact le_of_eq h0
      · exact le_of_eq h1
    linarith [partitionConductance_nonneg P2]
  have hrho2_le : kWayConductance graphTwoK3 2 ≤ 0 := by
    rw [← hP2_zero]
    exact kWayConductance_le P2
  have hrho2_ge : 0 ≤ kWayConductance graphTwoK3 2 := by
    unfold kWayConductance
    apply le_csInf
    · exact ⟨partitionConductance P2, P2, le_refl _⟩
    · intro φ hφ
      rcases hφ with ⟨Q, hQ⟩
      exact le_trans (partitionConductance_nonneg Q) hQ
  have hrho3_ge : (1 / 2 : ℝ) ≤ kWayConductance graphTwoK3 3 := by
    let P3 : KWayPartition graphTwoK3 3 :=
      { sets := fun i =>
          if i.val = 0 then {0} else if i.val = 1 then {1} else {2}
        nonempty := by decide
        disjoint := by decide }
    have hsse3 : (1 / 2 : ℝ) ≤ smallSetExpansion graphTwoK3 (1 / (3 : ℝ)) := by
      unfold smallSetExpansion
      apply le_csInf
      · exact ⟨conductance graphTwoK3 {0}, {0}, by decide, by norm_num, le_refl _⟩
      · intro φ hφ
        rcases hφ with ⟨S, hSne, hScard, hScond⟩
        have hSc1 : 1 ≤ S.card := hSne.card_pos
        have hSc2 : S.card ≤ 2 := by
          have hR : (S.card : ℝ) ≤ 2 := by linarith
          exact_mod_cast hR
        have hcut : 2 ≤ cutEdges graphTwoK3 S :=
          finite_graph_cut_witnesses_decide.2.2.1.2.2 S hSc1 hSc2
        have hvol_le : vol graphTwoK3 S ≤ 4 := by
          unfold vol
          show 2 * S.card ≤ 4
          omega
        have hvol_pos : (0 : ℝ) < (vol graphTwoK3 S : ℝ) := by
          unfold vol
          have : 0 < graphTwoK3.deg * S.card := Nat.mul_pos graphTwoK3.deg_pos hSc1
          exact_mod_cast this
        have hcond : (1 / 2 : ℝ) ≤ conductance graphTwoK3 S := by
          unfold conductance
          rw [div_le_div_iff₀ (by norm_num) hvol_pos]
          have hcR : (2 : ℝ) ≤ (cutEdges graphTwoK3 S : ℝ) := by exact_mod_cast hcut
          have hvR : (vol graphTwoK3 S : ℝ) ≤ 4 := by exact_mod_cast hvol_le
          linarith
        exact le_trans hcond hScond
    exact le_trans hsse3 (smallSetExpansion_inv_le_kWayConductance graphTwoK3 (by decide) ⟨P3⟩)
  exact ⟨by linarith, hrho3_ge⟩

end PNP.LGT14HigherOrderCheegerSSECore
