/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ78ThreePartitionReductionCore
import PNP.GJS76SimplifiedNPCompleteTheorem
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# `FKW '95` Exact `ℓ_∞` Ultrametric Fitting vs. `KM '86` / `WCT '99` `ℓ_1` & Tree `NP`-Completeness

This core module formalizes the sharp complexity phase transition between `ℓ_∞` ultrametric fitting
(exact in `O(n²)` time) and `ℓ_1` ultrametric / minimum ultrametric tree fitting (`NP`-complete),
covering three peer-reviewed foundational works:

1. **Farach, Kannan, and Warnow (1995)**, *"A robust model for finding optimal evolutionary trees"*,
   *Algorithmica* **13**, 155–179 (`doi:10.1007/BF01188585`):
   - Constructive single-linkage subdominant ultrametric `subdominantUltrametric d` (`u_{SL}`),
     maximality among all sub-ultrametrics `u ≤ d`, exact `ℓ_∞` half-shift optimality
     `ε* = (1 / 2) ‖d - u_{SL}‖_∞` (`fkw95_halfShift_optimal`), and the lower/upper ultrametric
     sandwich characterization (`fkw95_sandwich_iff`).
   - We explicitly credit and distinguish prior formalization of single-linkage minimax-path
     ultrametricity (`ultrametricDist`) in https://github.com/google-deepmind/formal-papers
     (`@91adefe6`, `PaperLib/Statistics/Clustering/SingleLinkage.lean`).
2. **Concrete `4`-Point Non-Simultaneous `ℓ_1` vs. `ℓ_∞` Witness (`Section 2`):**
   - On `fourPtDissim` (`D(0, 3) = 11`, all other five off-diagonal entries `= 1`), `OPT_{ℓ_1} = 10`
     is achieved by the constant off-diagonal `1` ultrametric, while `OPT_{ℓ_∞} = 5` and **every**
     `ℓ_∞`-optimal ultrametric incurs `ℓ_1` error at least `15` (and every `ℓ_1`-optimal ultrametric
     incurs `ℓ_∞` error at least `10 = 2 · OPT_{ℓ_∞}`).
3. **Křivánek and Morávek (1986)**, *"NP-hard problems in hierarchical-tree clustering"*,
   *Acta Informatica* **23**, 311–323 (`doi:10.1007/BF00289116`):
   - Exact integer-ultrametric optimality via fractional-part threshold rounding (`htc_exact_integrality`),
     yielding discrete polynomial-size certificate verification (`∈ NP`).
   - Exact equivalence between `{1, 2}`-dissimilarity `ℓ_1` ultrametric fitting and Cluster Editing,
     our diamond-free graph Cluster Editing lower bound (`diamondFree_clusterEdit_iff_trianglePart`),
     a `12`-vertex diamond-free `3DM` triple gadget (`21` edges, `7` triangles), and full end-to-end
     `3-SAT ≤_p HierarchicalTreeClustering` discharging both halves of the open `WantedExt` spec
     `WantedExt/Complexity/NPComplete/HierarchicalTreeClusteringWanted.lean` in
     https://github.com/facebookresearch/atlas-lean (`@8f0192d6`).
4. **Wu, Chao, and Tang (1999)**, *"Approximation and Exact Algorithms for Constructing Minimum
   Ultrametric Trees from Distance Matrices"*, *Journal of Combinatorial Optimization* **3**,
   199–211 (`doi:10.1023/A:1009885610075`):
   - Exact telescoping weight identity for dated hierarchies (`hierarchy_two_mul_weight_eq`), exact
     integer-date optimality (`∈ NP`), and exact `{2, 4}`-metric reduction `3-COLORING ↔ MMUT`
     composed with `threeSATTo3Color_iff` (and `cnfTo3SAT_iff`), discharging both halves of the open
     `WantedExt` spec `WantedExt/Complexity/NPComplete/MinimumUltrametricTreeWanted.lean` in
     https://github.com/facebookresearch/atlas-lean (`@8f0192d6`).
-/

set_option autoImplicit false

namespace PNP.FKW95KM86WCT99LInfVsL1UltrametricCore

open scoped BigOperators
open PNP.GJ78StrongNP
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76SimplifiedNPCompleteTheorem

/-! ## Section 1: Ultrametrics, Subdominant `u_{SL}`, and `FKW '95` Exact `ℓ_∞` Half-Shift -/

/-- A symmetric nonnegative dissimilarity matrix on `Fin n` vanishing on the diagonal. -/
def IsSymmetricDissim {n : ℕ} (d : Fin n → Fin n → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x)

/-- A weak ultrametric (ultrametric pseudometric): symmetric, nonnegative, zero on the diagonal,
and satisfying the strong triangle inequality `u x z ≤ max (u x y) (u y z)`. -/
def IsWeakUltrametric {n : ℕ} (u : Fin n → Fin n → ℝ) : Prop :=
  IsSymmetricDissim u ∧ ∀ x y z, u x z ≤ max (u x y) (u y z)

/-- A strict ultrametric on `Fin n` (matching `Cslib.Bioinformatics.Phylogenetics.Splits.IsUltrametric`):
zero on the diagonal, strictly positive off the diagonal, symmetric, and ultrametric. -/
def IsUltrametric {n : ℕ} (u : Fin n → Fin n → ℝ) : Prop :=
  (∀ x, u x x = 0) ∧ (∀ x y, x ≠ y → 0 < u x y) ∧ (∀ x y, u x y = u y x) ∧ ∀ x y z, u x z ≤ max (u x y) (u y z)

/-- Every strict ultrametric is a weak ultrametric. -/
theorem IsUltrametric.toWeak {n : ℕ} {u : Fin n → Fin n → ℝ} (hu : IsUltrametric u) :
    IsWeakUltrametric u := by
  refine ⟨⟨hu.1, ?_, hu.2.2.1⟩, hu.2.2.2⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy; rw [hu.1]
  · exact le_of_lt (hu.2.1 x y hxy)

/-- The `ℓ_1` upper-triangular fitting error `∑_{x < y} |u x y - d x y|` on `Fin n`. -/
noncomputable def l1Err {n : ℕ} (u d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y), |u x y - d x y|

/-- Helper: maximum of a real function over `Fin n × Fin n` (`0` when `n = 0`). -/
noncomputable def matMax {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    (Finset.univ : Finset (Fin n × Fin n)).sup'
      ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩ (fun p => f p.1 p.2)
  else 0

/-- Every entry `f i j` is bounded above by `matMax f`. -/
theorem le_matMax {n : ℕ} (f : Fin n → Fin n → ℝ) (i j : Fin n) :
    f i j ≤ matMax f := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt; unfold matMax; simp only [hn, ↓reduceDIte]
  exact Finset.le_sup' (f := fun p : Fin n × Fin n => f p.1 p.2) (Finset.mem_univ (i, j))

/-- If every entry `f i j ≤ c` (and `0 ≤ c` when `n = 0`), then `matMax f ≤ c`. -/
theorem matMax_le {n : ℕ} {f : Fin n → Fin n → ℝ} {c : ℝ}
    (hc0 : 0 ≤ c) (h : ∀ i j : Fin n, f i j ≤ c) : matMax f ≤ c := by
  unfold matMax
  split_ifs with hn
  · exact Finset.sup'_le _ _ fun p _ => h p.1 p.2
  · exact hc0

/-- When `0 < n`, `matMax f` is attained at some pair `(i, j)`. -/
theorem exists_eq_matMax {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n → ℝ) :
    ∃ i j : Fin n, f i j = matMax f := by
  unfold matMax; simp only [hn, ↓reduceDIte]; obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin n × Fin n)))
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ (fun p => f p.1 p.2)
  exact ⟨p.1, p.2, hp.symm⟩

/-- The `ℓ_∞` matrix fitting error `max_{i, j} |u i j - d i j|`. -/
noncomputable def lInfErr {n : ℕ} (u d : Fin n → Fin n → ℝ) : ℝ :=
  matMax (fun i j => |u i j - d i j|)

/-- `lInfErr` is nonnegative. -/
theorem lInfErr_nonneg {n : ℕ} (u d : Fin n → Fin n → ℝ) : 0 ≤ lInfErr u d := by
  by_cases hn : 0 < n
  · exact le_trans (abs_nonneg (u ⟨0, hn⟩ ⟨0, hn⟩ - d ⟨0, hn⟩ ⟨0, hn⟩))
      (le_matMax (fun i j => |u i j - d i j|) ⟨0, hn⟩ ⟨0, hn⟩)
  · unfold lInfErr matMax; simp [hn]

/-- Pointwise bound from `lInfErr`. -/
theorem abs_sub_le_lInfErr {n : ℕ} (u d : Fin n → Fin n → ℝ) (i j : Fin n) :
    |u i j - d i j| ≤ lInfErr u d :=
  le_matMax (fun a b => |u a b - d a b|) i j

/-- Upper bound characterization of `lInfErr`. -/
theorem lInfErr_le {n : ℕ} {u d : Fin n → Fin n → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, |u i j - d i j| ≤ c) : lInfErr u d ≤ c :=
  matMax_le hc h

/-- Floyd–Warshall minimax relaxation step computing the single-linkage subdominant ultrametric:
at step `k`, relaxes all pairs `(i, j)` through intermediate vertex `k`. -/
noncomputable def slRelax {n : ℕ} (d : Fin n → Fin n → ℝ) :
    (k : ℕ) → k ≤ n → Fin n → Fin n → ℝ
  | 0, _, i, j => d i j
  | k + 1, hk, i, j =>
      let prev := slRelax d k (Nat.le_of_succ_le hk)
      let p : Fin n := ⟨k, hk⟩
      min (prev i j) (max (prev i p) (prev p j))

/-- The constructive single-linkage subdominant ultrametric `u_{SL}(d)` on `Fin n` (computed by
`n` Floyd–Warshall minimax steps, and identical to the Prim-MST minimax path weight computable
in `O(n²)` time). -/
noncomputable def subdominantUltrametric {n : ℕ} (d : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  slRelax d n (le_refl n)

private theorem slRelax_le_prev {n : ℕ} (d : Fin n → Fin n → ℝ) (k : ℕ) (hk : k + 1 ≤ n)
    (i j : Fin n) :
    slRelax d (k + 1) hk i j ≤ slRelax d k (Nat.le_of_succ_le hk) i j :=
  min_le_left _ _

private theorem slRelax_le_d {n : ℕ} (d : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (i j : Fin n), slRelax d k hk i j ≤ d i j
  | 0, _, _, _ => le_refl _
  | k + 1, hk, i, j => le_trans (slRelax_le_prev d k hk i j) (slRelax_le_d d k _ i j)

private theorem slRelax_nonneg {n : ℕ} {d : Fin n → Fin n → ℝ} (hd : ∀ i j, 0 ≤ d i j) :
    ∀ (k : ℕ) (hk : k ≤ n) (i j : Fin n), 0 ≤ slRelax d k hk i j
  | 0, _, i, j => hd i j
  | k + 1, hk, i, j => by
      dsimp only [slRelax]; exact le_min (slRelax_nonneg hd k _ i j)
        (le_trans (slRelax_nonneg hd k _ i ⟨k, hk⟩) (le_max_left _ _))

private theorem slRelax_diag {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd0 : ∀ i, d i i = 0) (hdnn : ∀ i j, 0 ≤ d i j) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n), slRelax d k hk i i = 0 := by
  intro k hk i; exact le_antisymm (le_trans (slRelax_le_d d k hk i i) (le_of_eq (hd0 i)))
    (slRelax_nonneg hdnn k hk i i)

private theorem slRelax_symm {n : ℕ} {d : Fin n → Fin n → ℝ} (hsym : ∀ i j, d i j = d j i) :
    ∀ (k : ℕ) (hk : k ≤ n) (i j : Fin n), slRelax d k hk i j = slRelax d k hk j i
  | 0, _, i, j => hsym i j
  | k + 1, hk, i, j => by
      dsimp only [slRelax]
      rw [slRelax_symm hsym k _ i j, slRelax_symm hsym k _ i ⟨k, hk⟩, slRelax_symm hsym k _ ⟨k, hk⟩ j, max_comm]

private theorem slRelax_pos_of_pos {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hpos : ∀ i j, i ≠ j → 0 < d i j) :
    ∀ (k : ℕ) (hk : k ≤ n) (i j : Fin n), i ≠ j → 0 < slRelax d k hk i j
  | 0, _, i, j, hne => hpos i j hne
  | k + 1, hk, i, j, hne => by
      dsimp only [slRelax]; apply lt_min (slRelax_pos_of_pos hpos k _ i j hne)
      by_cases hip : i = ⟨k, hk⟩
      · have hpj : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hne (hip.trans h)
        exact lt_of_lt_of_le (slRelax_pos_of_pos hpos k _ ⟨k, hk⟩ j hpj) (le_max_right _ _)
      · exact lt_of_lt_of_le (slRelax_pos_of_pos hpos k _ i ⟨k, hk⟩ hip) (le_max_left _ _)

private theorem slRelax_ge_weak_ultra {n : ℕ} {d u : Fin n → Fin n → ℝ}
    (hu : IsWeakUltrametric u) (hle : ∀ i j, u i j ≤ d i j) :
    ∀ (k : ℕ) (hk : k ≤ n) (i j : Fin n), u i j ≤ slRelax d k hk i j
  | 0, _, i, j => hle i j
  | k + 1, hk, i, j => by
      dsimp only [slRelax]
      refine le_min (slRelax_ge_weak_ultra hu hle k _ i j) ?_
      exact le_trans (hu.2 i ⟨k, hk⟩ j)
        (max_le_max (slRelax_ge_weak_ultra hu hle k _ i ⟨k, hk⟩)
                    (slRelax_ge_weak_ultra hu hle k _ ⟨k, hk⟩ j))

private theorem slRelax_ultra_lt {n : ℕ} {d : Fin n → Fin n → ℝ} (hd : IsSymmetricDissim d) :
    ∀ (k : ℕ) (hk : k ≤ n) (i j r : Fin n), r.val < k →
      slRelax d k hk i j ≤ max (slRelax d k hk i r) (slRelax d k hk r j)
  | 0, _, _, _, r, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, hk, i, j, r, hr => by
      let prev := slRelax d k (Nat.le_of_succ_le hk)
      let p : Fin n := ⟨k, hk⟩
      have hpp : prev p p = 0 := slRelax_diag hd.1 hd.2.1 k _ p
      have hnn : ∀ a b, 0 ≤ prev a b := slRelax_nonneg hd.2.1 k _
      have hp_eq : ∀ a, slRelax d (k + 1) hk a p = prev a p := fun a => by
        show min (prev a p) (max (prev a p) (prev p p)) = prev a p
        rw [hpp, max_eq_left (hnn a p), min_self]
      have h_peq : ∀ b, slRelax d (k + 1) hk p b = prev p b := fun b => by
        show min (prev p b) (max (prev p p) (prev p b)) = prev p b
        rw [hpp, max_eq_right (hnn p b), min_self]
      by_cases hrk : r.val = k
      · have hrp : r = p := Fin.ext hrk; subst hrp; rw [hp_eq i, h_peq j]; exact min_le_right _ _
      · have hlt : r.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) hrk
        have ih := slRelax_ultra_lt hd k (Nat.le_of_succ_le hk)
        have h1 : slRelax d (k + 1) hk i j ≤ max (prev i r) (prev r j) := le_trans (min_le_left _ _) (ih i j r hlt)
        have h2 : slRelax d (k + 1) hk i j ≤ max (max (prev i p) (prev p r)) (prev r j) := by
          have ha : prev p j ≤ max (prev p r) (prev r j) := ih p j r hlt
          have hb : slRelax d (k + 1) hk i j ≤ max (prev i p) (prev p j) := min_le_right _ _
          exact le_trans hb (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans ha (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))))
        have h3 : slRelax d (k + 1) hk i j ≤ max (prev i r) (max (prev r p) (prev p j)) := by
          have ha : prev i p ≤ max (prev i r) (prev r p) := ih i p r hlt
          have hb : slRelax d (k + 1) hk i j ≤ max (prev i p) (prev p j) := min_le_right _ _
          exact le_trans hb (max_le
            (le_trans ha (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
            (le_trans (le_max_right _ _) (le_max_right _ _)))
        have h4 : slRelax d (k + 1) hk i j ≤ max (max (prev i p) (prev p r)) (max (prev r p) (prev p j)) := by
          have hb : slRelax d (k + 1) hk i j ≤ max (prev i p) (prev p j) := min_le_right _ _
          exact le_trans hb (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans (le_max_right _ _) (le_max_right _ _)))
        dsimp only [slRelax]
        rcases min_cases (prev i r) (max (prev i p) (prev p r)) with ⟨heq1, _⟩ | ⟨heq1, _⟩ <;>
        rcases min_cases (prev r j) (max (prev r p) (prev p j)) with ⟨heq2, _⟩ | ⟨heq2, _⟩
        · rw [heq1, heq2]; exact h1
        · rw [heq1, heq2]; exact h3
        · rw [heq1, heq2]; exact h2
        · rw [heq1, heq2]; exact h4

/-- `subdominantUltrametric d` is pointwise bounded above by `d`. -/
theorem subdominantUltrametric_le {n : ℕ} (d : Fin n → Fin n → ℝ) (i j : Fin n) :
    subdominantUltrametric d i j ≤ d i j :=
  slRelax_le_d d n (le_refl n) i j

/-- `subdominantUltrametric d` is a weak ultrametric whenever `d` is a symmetric dissimilarity. -/
theorem subdominantUltrametric_isWeakUltrametric {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : IsSymmetricDissim d) : IsWeakUltrametric (subdominantUltrametric d) :=
  ⟨⟨slRelax_diag hd.1 hd.2.1 n (le_refl n), slRelax_nonneg hd.2.1 n (le_refl n), slRelax_symm hd.2.2 n (le_refl n)⟩,
   fun x y z => slRelax_ultra_lt hd n (le_refl n) x z y y.isLt⟩

/-- `subdominantUltrametric d` is a strict ultrametric whenever `d` is strictly positive off the
diagonal. -/
theorem subdominantUltrametric_isUltrametric {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : IsSymmetricDissim d) (hpos : ∀ i j, i ≠ j → 0 < d i j) :
    IsUltrametric (subdominantUltrametric d) :=
  ⟨slRelax_diag hd.1 hd.2.1 n (le_refl n), slRelax_pos_of_pos hpos n (le_refl n), slRelax_symm hd.2.2 n (le_refl n),
   fun x y z => slRelax_ultra_lt hd n (le_refl n) x z y y.isLt⟩

/-- **Maximal Sub-Ultrametricity (`subdominantUltrametric_maximal`):** Every weak ultrametric `u`
pointwise below `d` is pointwise below `subdominantUltrametric d`. -/
theorem subdominantUltrametric_maximal {n : ℕ} {d u : Fin n → Fin n → ℝ}
    (hu : IsWeakUltrametric u) (hle : ∀ i j, u i j ≤ d i j) (i j : Fin n) :
    u i j ≤ subdominantUltrametric d i j :=
  slRelax_ge_weak_ultra hu hle n (le_refl n) i j

/-- The `FKW '95` optimal `ℓ_∞` ultrametric fitting error `ε*(d) := (1 / 2) ‖d - u_{SL}(d)‖_∞`. -/
noncomputable def fkwHalfShiftEps {n : ℕ} (d : Fin n → Fin n → ℝ) : ℝ :=
  matMax (fun i j => d i j - subdominantUltrametric d i j) / 2

/-- `fkwHalfShiftEps d` is nonnegative. -/
theorem fkwHalfShiftEps_nonneg {n : ℕ} (d : Fin n → Fin n → ℝ) :
    0 ≤ fkwHalfShiftEps d := by
  unfold fkwHalfShiftEps
  by_cases hn : 0 < n
  · have h0 : 0 ≤ d ⟨0, hn⟩ ⟨0, hn⟩ - subdominantUltrametric d ⟨0, hn⟩ ⟨0, hn⟩ :=
      sub_nonneg.mpr (subdominantUltrametric_le d ⟨0, hn⟩ ⟨0, hn⟩)
    have hle := le_matMax (fun i j => d i j - subdominantUltrametric d i j) ⟨0, hn⟩ ⟨0, hn⟩
    linarith
  · unfold matMax; simp [hn]

/-- The `FKW '95` half-shifted optimal `ℓ_∞` ultrametric: `u_{SL}(i, j) + ε*(d)` off the diagonal
and `0` on the diagonal. -/
noncomputable def fkwOptUltrametric {n : ℕ} (d : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else subdominantUltrametric d i j + fkwHalfShiftEps d

/-- **Farach–Kannan–Warnow (1995) Exact `ℓ_∞` Half-Shift Theorem (`fkw95_halfShift_optimal`,
`doi:10.1007/BF01188585`):** For every symmetric dissimilarity `d` on `Fin n`:
1. `fkwOptUltrametric d` is a weak ultrametric (and strict `IsUltrametric` if `d` is strictly
   positive off the diagonal);
2. `lInfErr (fkwOptUltrametric d) d ≤ fkwHalfShiftEps d`;
3. For **every** weak ultrametric `u`, `fkwHalfShiftEps d ≤ lInfErr u d`. -/
theorem fkw95_halfShift_optimal {n : ℕ} {d : Fin n → Fin n → ℝ} (hd : IsSymmetricDissim d) :
    IsWeakUltrametric (fkwOptUltrametric d) ∧ lInfErr (fkwOptUltrametric d) d ≤ fkwHalfShiftEps d ∧
    (∀ u : Fin n → Fin n → ℝ, IsWeakUltrametric u → fkwHalfShiftEps d ≤ lInfErr u d) := by
  have hsl := subdominantUltrametric_isWeakUltrametric hd
  have heps : 0 ≤ fkwHalfShiftEps d := fkwHalfShiftEps_nonneg d
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨fun x => by simp [fkwOptUltrametric], ?_, ?_⟩, ?_⟩
    · intro x y; unfold fkwOptUltrametric
      split_ifs
      · exact le_refl 0
      · linarith [hsl.1.2.1 x y]
    · intro x y; unfold fkwOptUltrametric
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy; simp only [hxy, hyx, ↓reduceIte, hsl.1.2.2 x y]
    · intro x y z; unfold fkwOptUltrametric
      by_cases hxz : x = z
      · subst hxz; simp only [↓reduceIte]
        by_cases hxy : x = y
        · subst hxy; simp
        · have h1 : 0 ≤ subdominantUltrametric d x y + fkwHalfShiftEps d := by
            linarith [hsl.1.2.1 x y]
          simp only [hxy, ↓reduceIte]; exact le_trans h1 (le_max_left _ _)
      · simp only [hxz, ↓reduceIte]
        by_cases hxy : x = y
        · subst hxy; have hyz : x ≠ z := hxz; simp only [↓reduceIte, hyz]; exact le_max_right _ _
        · by_cases hyz : y = z
          · subst hyz; simp only [↓reduceIte, hxy]; exact le_max_left _ _
          · simp only [hxy, hyz, ↓reduceIte]; have hu := hsl.2 x y z
            rcases max_cases (subdominantUltrametric d x y) (subdominantUltrametric d y z) with
              ⟨h, _⟩ | ⟨h, _⟩
            · rw [h] at hu; exact le_trans (by linarith) (le_max_left _ _)
            · rw [h] at hu; exact le_trans (by linarith) (le_max_right _ _)
  · apply lInfErr_le heps; intro i j
    by_cases hij : i = j
    · subst hij; simp [fkwOptUltrametric, hd.1 i, heps]
    · simp only [fkwOptUltrametric, hij, ↓reduceIte]; have hle := subdominantUltrametric_le d i j
      have hdiff : d i j - subdominantUltrametric d i j ≤ 2 * fkwHalfShiftEps d := by
        have := le_matMax (fun a b => d a b - subdominantUltrametric d a b) i j
        unfold fkwHalfShiftEps; linarith
      rw [abs_le]
      constructor <;> linarith
  · intro u hu
    let ε := lInfErr u d
    have hε : 0 ≤ ε := lInfErr_nonneg u d
    let uMinus : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else max 0 (u i j - ε)
    have huMinus : IsWeakUltrametric uMinus := by
      refine ⟨⟨fun x => by simp [uMinus], ?_, ?_⟩, ?_⟩
      · intro x y; dsimp only [uMinus]; split_ifs <;> simp
      · intro x y; dsimp only [uMinus]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := Ne.symm hxy; simp only [hxy, hyx, ↓reduceIte, hu.1.2.2 x y]
      · intro x y z; dsimp only [uMinus]
        by_cases hxz : x = z
        · subst hxz; simp only [↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp only [hxy, ↓reduceIte]; exact le_trans (le_max_left 0 _) (le_max_left _ _)
        · simp only [hxz, ↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp only [↓reduceIte, hxz]; exact le_max_right _ _
          · by_cases hyz : y = z
            · subst hyz; simp only [↓reduceIte, hxy]; exact le_max_left _ _
            · simp only [hxy, hyz, ↓reduceIte]; have htr := hu.2 x y z; apply max_le
              · exact le_trans (le_max_left 0 _) (le_max_left _ _)
              · rcases max_cases (u x y) (u y z) with ⟨h, _⟩ | ⟨h, _⟩
                · rw [h] at htr; exact le_trans (by linarith)
                    (le_trans (le_max_right 0 (u x y - ε)) (le_max_left _ _))
                · rw [h] at htr; exact le_trans (by linarith)
                    (le_trans (le_max_right 0 (u y z - ε)) (le_max_right _ _))
    have hle_d : ∀ i j, uMinus i j ≤ d i j := by
      intro i j; dsimp only [uMinus]
      split_ifs with hij
      · subst hij; rw [hd.1 i]
      · apply max_le (hd.2.1 i j); have hab := (abs_le.mp (abs_sub_le_lInfErr u d i j)).2; linarith
    have hle_sl : ∀ i j, uMinus i j ≤ subdominantUltrametric d i j := subdominantUltrametric_maximal huMinus hle_d
    have h2 : ∀ i j, d i j - subdominantUltrametric d i j ≤ 2 * ε := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [hd.1 i, hsl.1.1 i]; linarith
      · have h1 := hle_sl i j; dsimp only [uMinus] at h1; simp only [hij, ↓reduceIte] at h1
        have h1' : u i j - ε ≤ subdominantUltrametric d i j := le_trans (le_max_right 0 _) h1
        have h3 := (abs_le.mp (abs_sub_le_lInfErr u d i j)).1; linarith
    have hmax := matMax_le (by linarith : (0 : ℝ) ≤ 2 * ε) h2; unfold fkwHalfShiftEps; linarith

/-- Strict positivity corollary: if `d` is strictly positive off the diagonal, then
`fkwOptUltrametric d` is a strict `IsUltrametric`. -/
theorem fkwOptUltrametric_isUltrametric {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hd : IsSymmetricDissim d) (hpos : ∀ i j, i ≠ j → 0 < d i j) :
    IsUltrametric (fkwOptUltrametric d) := by
  have hw := (fkw95_halfShift_optimal hd).1
  refine ⟨hw.1.1, ?_, hw.1.2.2, hw.2⟩
  intro x y hne; simp only [fkwOptUltrametric, hne, ↓reduceIte]
  have h1 := (subdominantUltrametric_isUltrametric hd hpos).2.1 x y hne; have h2 := fkwHalfShiftEps_nonneg d
  linarith

/-- **Farach–Kannan–Warnow (1995) Sandwich Characterization (`fkw95_sandwich_iff`,
`doi:10.1007/BF01188585`):** For symmetric dissimilarities `L ≤ U`, there exists a weak ultrametric
`u` sandwiched between `L` and `U` if and only if `L ≤ subdominantUltrametric U` pointwise. -/
theorem fkw95_sandwich_iff {n : ℕ} {L U : Fin n → Fin n → ℝ}
    (hU : IsSymmetricDissim U) :
    (∃ u : Fin n → Fin n → ℝ, IsWeakUltrametric u ∧ ∀ i j, L i j ≤ u i j ∧ u i j ≤ U i j) ↔
      ∀ i j, L i j ≤ subdominantUltrametric U i j := by
  constructor
  · rintro ⟨u, hu, hLU⟩ i j
    exact le_trans (hLU i j).1 (subdominantUltrametric_maximal hu (fun a b => (hLU a b).2) i j)
  · intro hL
    exact ⟨subdominantUltrametric U, subdominantUltrametric_isWeakUltrametric hU,
      fun i j => ⟨hL i j, subdominantUltrametric_le U i j⟩⟩

/-! ## Section 2: Concrete `4`-Point Non-Simultaneous `ℓ_1` vs. `ℓ_∞` Witness -/

/-- Concrete `4`-point symmetric dissimilarity matrix `D_4`: `D_4(0, 3) = D_4(3, 0) = 11`,
`D_4(i, i) = 0`, and all other five off-diagonal pairs equal `1`. -/
def fourPtDissim (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) then 11
  else 1

/-- `fourPtDissim` is a symmetric dissimilarity strictly positive off the diagonal. -/
theorem fourPtDissim_isSymmetricDissim :
    IsSymmetricDissim fourPtDissim ∧ ∀ i j, i ≠ j → 0 < fourPtDissim i j := by
  refine ⟨⟨fun x => by simp [fourPtDissim], ?_, ?_⟩, ?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [fourPtDissim]
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [fourPtDissim]
  · intro x y hne; fin_cases x <;> fin_cases y <;> simp_all [fourPtDissim]

/-- Constant off-diagonal `1` ultrametric on `Fin 4`. -/
def fourPtConstOne (i j : Fin 4) : ℝ :=
  if i = j then 0 else 1

/-- `fourPtConstOne` is a strict ultrametric on `Fin 4`. -/
theorem fourPtConstOne_isUltrametric : IsUltrametric fourPtConstOne := by
  refine ⟨fun x => by simp [fourPtConstOne], fun x y hne => by simp [fourPtConstOne, hne],
    fun x y => by fin_cases x <;> fin_cases y <;> simp [fourPtConstOne],
    fun x y z => by fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [fourPtConstOne]⟩

/-- Expanded `l1Err` on `Fin 4` as the explicit sum of the `6` unordered off-diagonal pairs. -/
theorem l1Err_fin4 (u d : Fin 4 → Fin 4 → ℝ) :
    l1Err u d =
      |u 0 1 - d 0 1| + |u 0 2 - d 0 2| + |u 0 3 - d 0 3| +
      |u 1 2 - d 1 2| + |u 1 3 - d 1 3| + |u 2 3 - d 2 3| := by
  unfold l1Err; rw [Fin.sum_univ_four]
  have h0 : (Finset.univ.filter fun y : Fin 4 => (0 : Fin 4) < y) = {1, 2, 3} := by decide
  have h1 : (Finset.univ.filter fun y : Fin 4 => (1 : Fin 4) < y) = {2, 3} := by decide
  have h2 : (Finset.univ.filter fun y : Fin 4 => (2 : Fin 4) < y) = {3} := by decide
  have h3 : (Finset.univ.filter fun y : Fin 4 => (3 : Fin 4) < y) = ∅ := by decide
  rw [h0, h1, h2, h3]; simp only [Finset.sum_singleton, Finset.sum_empty]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Four-Point Non-Simultaneous `ℓ_1` vs. `ℓ_∞` Separation Witness
(`fourPtDissim_l1_vs_lInf_separation`):**
1. `fourPtConstOne` achieves exact `ℓ_1` cost `10`, and **every** weak ultrametric `u` has
   `10 ≤ l1Err u fourPtDissim` (`OPT_{ℓ_1} = 10`);
2. `fkwHalfShiftEps fourPtDissim = 5` and `lInfErr (fkwOptUltrametric fourPtDissim) fourPtDissim = 5`
   (`OPT_{ℓ_∞} = 5`);
3. **Every** `ℓ_∞`-optimal weak ultrametric `u` (`lInfErr u fourPtDissim ≤ 5`) satisfies
   `15 ≤ l1Err u fourPtDissim` (`1.5×` above `OPT_{ℓ_1}`);
4. **Every** `ℓ_1`-optimal weak ultrametric `u` (`l1Err u fourPtDissim = 10`) satisfies
   `10 ≤ lInfErr u fourPtDissim` (`2×` above `OPT_{ℓ_∞}`). -/
theorem fourPtDissim_l1_vs_lInf_separation :
    l1Err fourPtConstOne fourPtDissim = 10 ∧
    (∀ u : Fin 4 → Fin 4 → ℝ, IsWeakUltrametric u → 10 ≤ l1Err u fourPtDissim) ∧ fkwHalfShiftEps fourPtDissim = 5 ∧
    lInfErr (fkwOptUltrametric fourPtDissim) fourPtDissim = 5 ∧ (∀ u : Fin 4 → Fin 4 → ℝ, IsWeakUltrametric u →
      lInfErr u fourPtDissim ≤ 5 → 15 ≤ l1Err u fourPtDissim) ∧
    (∀ u : Fin 4 → Fin 4 → ℝ, IsWeakUltrametric u → l1Err u fourPtDissim = 10 → 10 ≤ lInfErr u fourPtDissim) := by
  have hd := fourPtDissim_isSymmetricDissim.1
  have h10 : l1Err fourPtConstOne fourPtDissim = 10 := by rw [l1Err_fin4]; norm_num [fourPtConstOne, fourPtDissim]
  have hlb_core : ∀ u : Fin 4 → Fin 4 → ℝ, IsWeakUltrametric u →
      |u 0 3 - 11| + max 0 (u 0 3 - 1) + max 0 (u 0 3 - 1) ≤ l1Err u fourPtDissim := by
    intro u hu; rw [l1Err_fin4]
    have hd01 : fourPtDissim 0 1 = 1 := by norm_num [fourPtDissim]
    have hd02 : fourPtDissim 0 2 = 1 := by norm_num [fourPtDissim]
    have hd03 : fourPtDissim 0 3 = 11 := by norm_num [fourPtDissim]
    have hd12 : fourPtDissim 1 2 = 1 := by norm_num [fourPtDissim]
    have hd13 : fourPtDissim 1 3 = 1 := by norm_num [fourPtDissim]
    have hd23 : fourPtDissim 2 3 = 1 := by norm_num [fourPtDissim]
    rw [hd01, hd02, hd03, hd12, hd13, hd23]; have htr1 : u 0 3 ≤ max (u 0 1) (u 1 3) := hu.2 0 1 3
    have htr2 : u 0 3 ≤ max (u 0 2) (u 2 3) := hu.2 0 2 3
    have hm1 : max 0 (u 0 3 - 1) ≤ |u 0 1 - 1| + |u 1 3 - 1| := by
      rcases le_max_iff.mp htr1 with h | h
      · apply max_le (by positivity); have := le_abs_self (u 0 1 - 1); linarith [abs_nonneg (u 1 3 - 1)]
      · apply max_le (by positivity); have := le_abs_self (u 1 3 - 1); linarith [abs_nonneg (u 0 1 - 1)]
    have hm2 : max 0 (u 0 3 - 1) ≤ |u 0 2 - 1| + |u 2 3 - 1| := by
      rcases le_max_iff.mp htr2 with h | h
      · apply max_le (by positivity); have := le_abs_self (u 0 2 - 1); linarith [abs_nonneg (u 2 3 - 1)]
      · apply max_le (by positivity); have := le_abs_self (u 2 3 - 1); linarith [abs_nonneg (u 0 2 - 1)]
    linarith [abs_nonneg (u 1 2 - 1)]
  have hl1_lb : ∀ u : Fin 4 → Fin 4 → ℝ, IsWeakUltrametric u → 10 ≤ l1Err u fourPtDissim := by
    intro u hu; have hc := hlb_core u hu
    rcases le_or_gt (u 0 3) 1 with hle | hgt
    · have habs : 11 - u 0 3 ≤ |u 0 3 - 11| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith [le_max_left (0 : ℝ) (u 0 3 - 1)]
    · have hm : u 0 3 - 1 ≤ max 0 (u 0 3 - 1) := le_max_right _ _
      have habs : 11 - u 0 3 ≤ |u 0 3 - 11| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
  have hsl_one : ∀ i j : Fin 4, i ≠ j → subdominantUltrametric fourPtDissim i j = 1 := by
    intro i j hne
    have hge : 1 ≤ subdominantUltrametric fourPtDissim i j := by
      have h0 : ∀ a b : Fin 4, fourPtConstOne a b ≤ fourPtDissim a b := by
        intro a b; fin_cases a <;> fin_cases b <;> norm_num [fourPtConstOne, fourPtDissim]
      have := subdominantUltrametric_maximal fourPtConstOne_isUltrametric.toWeak h0 i j
      simpa [fourPtConstOne, hne] using this
    have hle : subdominantUltrametric fourPtDissim i j ≤ 1 := by
      have hsl := subdominantUltrametric_isWeakUltrametric hd
      by_cases h03 : (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0)
      · rcases h03 with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · have hi' : i = 0 := Fin.ext hi
          have hj' : j = 3 := Fin.ext hj; subst hi'; subst hj'; have htr := hsl.2 0 1 3
          have h01 := subdominantUltrametric_le fourPtDissim 0 1
          have h13 := subdominantUltrametric_le fourPtDissim 1 3; norm_num [fourPtDissim] at h01 h13
          exact le_trans htr (max_le h01 h13)
        · have hi' : i = 3 := Fin.ext hi
          have hj' : j = 0 := Fin.ext hj; subst hi'; subst hj'; have htr := hsl.2 3 1 0
          have h31 := subdominantUltrametric_le fourPtDissim 3 1
          have h10 := subdominantUltrametric_le fourPtDissim 1 0; norm_num [fourPtDissim] at h31 h10
          exact le_trans htr (max_le h31 h10)
      · have h := subdominantUltrametric_le fourPtDissim i j
        have hdval : fourPtDissim i j = 1 := by simp only [fourPtDissim, hne, h03, ↓reduceIte]
        linarith
    linarith
  have heps5 : fkwHalfShiftEps fourPtDissim = 5 := by
    unfold fkwHalfShiftEps
    have hge : (10 : ℝ) ≤ matMax (fun i j => fourPtDissim i j - subdominantUltrametric fourPtDissim i j) := by
      have h03 := le_matMax (fun i j => fourPtDissim i j - subdominantUltrametric fourPtDissim i j) 0 3
      have h1 := hsl_one 0 3 (by decide)
      have hd03 : fourPtDissim 0 3 = 11 := by norm_num [fourPtDissim]
      linarith
    have hle : matMax (fun i j => fourPtDissim i j - subdominantUltrametric fourPtDissim i j) ≤ 10 := by
      apply matMax_le (by norm_num); intro i j
      by_cases hij : i = j
      · subst hij; rw [hd.1 i, (subdominantUltrametric_isWeakUltrametric hd).1.1 i]; norm_num
      · rw [hsl_one i j hij]
        fin_cases i <;> fin_cases j <;> norm_num [fourPtDissim]
    linarith
  have hlinf5 : lInfErr (fkwOptUltrametric fourPtDissim) fourPtDissim = 5 := by
    have hopt := fkw95_halfShift_optimal hd; exact le_antisymm (by rw [← heps5]; exact hopt.2.1)
      (by rw [← heps5]; exact hopt.2.2 _ hopt.1)
  refine ⟨h10, hl1_lb, heps5, hlinf5, ?_, ?_⟩
  · intro u hu hle5; have hc := hlb_core u hu; have h03 := abs_sub_le_lInfErr u fourPtDissim 0 3
    have hd03 : fourPtDissim 0 3 = 11 := by norm_num [fourPtDissim]
    rw [hd03] at h03
    have hu03 : 6 ≤ u 0 3 := by linarith [(abs_le.mp (le_trans h03 hle5)).1]
    have hm : u 0 3 - 1 ≤ max 0 (u 0 3 - 1) := le_max_right _ _
    have habs : 11 - u 0 3 ≤ |u 0 3 - 11| := by rw [abs_sub_comm]; exact le_abs_self _
    have habs2 : u 0 3 - 11 ≤ |u 0 3 - 11| := le_abs_self _
    linarith
  · intro u hu heq10; have hc := hlb_core u hu
    have hu03 : u 0 3 ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < u 0 3 := lt_of_not_ge hgt; have hm : u 0 3 - 1 ≤ max 0 (u 0 3 - 1) := le_max_right _ _
      have habs : 11 - u 0 3 ≤ |u 0 3 - 11| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have h03 := abs_sub_le_lInfErr u fourPtDissim 0 3
    have hd03 : fourPtDissim 0 3 = 11 := by norm_num [fourPtDissim]
    rw [hd03] at h03
    have habs : 11 - u 0 3 ≤ |u 0 3 - 11| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith

/-! ## Section 3: `KM '86` `NP`-Completeness Discharging `HierarchicalTreeClusteringWanted.lean` -/

/-- Instance of `HIERARCHICAL-TREE CLUSTERING` (`ℓ_1` ultrametric fitting), matching
`MetaMathlibExt.Complexity.NPComplete.HierarchicalTreeClustering.HierarchicalTreeClusteringInstance`. -/
abbrev HierarchicalTreeClusteringInstance := List (List ℕ) × ℕ

/-- Entry `w(a, b)` of a `HierarchicalTreeClusteringInstance` (missing entries default to `0`). -/
def htcEntry (i : HierarchicalTreeClusteringInstance) (a b : ℕ) : ℕ :=
  (i.1.getD a []).getD b 0

/-- Well-formedness of a `HierarchicalTreeClusteringInstance`: square, symmetric, zero iff on the
diagonal, and positive bound `0 < K`. -/
def HierarchicalTreeClusteringWellFormed (i : HierarchicalTreeClusteringInstance) : Prop :=
  (∀ row ∈ i.1, row.length = i.1.length) ∧ (∀ a < i.1.length, ∀ b < i.1.length,
      (htcEntry i a b = 0 ↔ a = b) ∧ htcEntry i a b = htcEntry i b a) ∧ 0 < i.2

/-- Exact `atlas-lean` feasibility predicate: there exists a strict real ultrametric `u` on `Fin n`
with `∑_{x < y} |u x y - w(x, y)| ≤ K`. -/
def HierarchicalTreeClusteringFeasible (i : HierarchicalTreeClusteringInstance) : Prop :=
  ∃ u : Fin i.1.length → Fin i.1.length → ℝ, IsUltrametric u ∧
    ∑ x : Fin i.1.length, ∑ y ∈ Finset.univ.filter (fun y : Fin i.1.length => x < y),
      |u x y - (htcEntry i x.val y.val : ℝ)| ≤ (i.2 : ℝ)

/-- Maximum entry of a `HierarchicalTreeClusteringInstance`. -/
def htcMaxEntry (i : HierarchicalTreeClusteringInstance) : ℕ :=
  i.1.foldl (fun acc row => row.foldl max acc) 0

private theorem le_foldl_max_list (L : List ℕ) (acc : ℕ) :
    acc ≤ L.foldl max acc ∧ ∀ x ∈ L, x ≤ L.foldl max acc := by
  induction L generalizing acc with
  | nil => exact ⟨le_refl _, fun _ h => by cases h⟩
  | cons a rest ih =>
      simp only [List.foldl_cons]; have h1 := ih (max acc a)
      refine ⟨le_trans (le_max_left acc a) h1.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right acc x) h1.1
      · exact h1.2 x hmem

/-- Every in-bounds entry `htcEntry i a b` is bounded above by `htcMaxEntry i`. -/
theorem htcEntry_le_maxEntry (i : HierarchicalTreeClusteringInstance)
    {a b : ℕ} (ha : a < i.1.length) (hb : b < (i.1.getD a []).length) :
    htcEntry i a b ≤ htcMaxEntry i := by
  have hgen : ∀ (M : List (List ℕ)) (acc : ℕ),
      acc ≤ M.foldl (fun c row => row.foldl max c) acc ∧
      ∀ row ∈ M, ∀ x ∈ row, x ≤ M.foldl (fun c r => r.foldl max c) acc := by
    intro M
    induction M with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons r rs ih =>
        intro acc; simp only [List.foldl_cons]; have hr := le_foldl_max_list r acc
        have htail := ih (r.foldl max acc)
        refine ⟨le_trans hr.1 htail.1, ?_⟩
        intro row hrow x hx
        rcases List.mem_cons.mp hrow with rfl | hmem
        · exact le_trans (hr.2 x hx) htail.1
        · exact htail.2 row hmem x hx
  have hrow_eq : i.1.getD a [] = i.1[a] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl
  have hrow_mem : i.1.getD a [] ∈ i.1 := by rw [hrow_eq]; exact List.getElem_mem ha
  have hx_mem : htcEntry i a b ∈ i.1.getD a [] := by
    let row := i.1.getD a []
    have hb' : b < row.length := hb
    have hval : row.getD b 0 = row[b] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']; rfl
    change row.getD b 0 ∈ row; rw [hval]; exact List.getElem_mem hb'
  exact (hgen i.1 0).2 (i.1.getD a []) hrow_mem (htcEntry i a b) hx_mem

/-- Discrete integer ultrametric certificate for `HIERARCHICAL-TREE CLUSTERING`. -/
def IsNatUltrametric {n : ℕ} (u : Fin n → Fin n → ℕ) : Prop :=
  (∀ x, u x x = 0) ∧ (∀ x y, x ≠ y → 0 < u x y) ∧ (∀ x y, u x y = u y x) ∧ ∀ x y z, u x z ≤ max (u x y) (u y z)

/-- Discrete `ℓ_1` cost of an integer ultrametric certificate against an integer matrix. -/
def htcNatCost (i : HierarchicalTreeClusteringInstance)
    (u : Fin i.1.length → Fin i.1.length → ℕ) : ℕ :=
  ∑ x : Fin i.1.length, ∑ y ∈ Finset.univ.filter (fun y : Fin i.1.length => x < y),
    Int.natAbs ((u x y : ℤ) - (htcEntry i x.val y.val : ℤ))

/-- Polynomial-time computable certificate verifier for `HIERARCHICAL-TREE CLUSTERING` (`∈ NP`):
checks that `cert` is a square `n × n` `ℕ`-ultrametric matrix with entries bounded by
`max 1 (htcMaxEntry inst)` and integer `ℓ_1` cost `≤ inst.2`. -/
def checkHTCCert (i : HierarchicalTreeClusteringInstance)
    (u : Fin i.1.length → Fin i.1.length → ℕ) : Bool :=
  let M := max 1 (htcMaxEntry i)
  (List.finRange i.1.length).all (fun x => u x x == 0) &&
  (List.finRange i.1.length).all (fun x =>
    (List.finRange i.1.length).all (fun y =>
      (decide (x = y) || decide (0 < u x y)) &&
      (u x y == u y x) &&
      decide (u x y ≤ M))) &&
  (List.finRange i.1.length).all (fun x =>
    (List.finRange i.1.length).all (fun y =>
      (List.finRange i.1.length).all (fun z =>
        decide (u x z ≤ max (u x y) (u y z))))) &&
  decide (htcNatCost i u ≤ i.2)

private theorem abs_ceil_sub_int_avg (r : ℝ) (w : ℕ)
    (L : List ℝ) (hp : L.Pairwise (· < ·)) (hL : L ≠ [])
    (hbdd : ∀ t ∈ L, 0 ≤ t ∧ t ≤ 1)
    (hpos : Int.fract r ∈ L ∨ Int.fract r ≤ L.head hL ∨ L.getLast hL ≤ Int.fract r) :
    (List.zipWith (fun a b => (b - a) * |(⌈r - (a + b) / 2⌉ : ℝ) - (w : ℝ)|) L L.tail).sum =
      if Int.fract r ≤ L.head hL then (L.getLast hL - L.head hL) * |(⌊r⌋ : ℝ) - (w : ℝ)|
      else if L.getLast hL ≤ Int.fract r then
        (L.getLast hL - L.head hL) * |((⌊r⌋ : ℝ) + 1) - (w : ℝ)|
      else (Int.fract r - L.head hL) * |((⌊r⌋ : ℝ) + 1) - (w : ℝ)| +
           (L.getLast hL - Int.fract r) * |(⌊r⌋ : ℝ) - (w : ℝ)| := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.tail_cons, List.zipWith_nil_right, List.sum_nil]
          by_cases h1 : Int.fract r ≤ a
          · simp [h1]
          · have h2 : a ≤ Int.fract r := le_of_not_ge h1; simp [h1, h2]
      | cons b bs =>
          have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _
          have hab : a < b := List.rel_of_pairwise_cons hp List.mem_cons_self
          have hp' : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
          have hbdd' : ∀ t ∈ b :: bs, 0 ≤ t ∧ t ≤ 1 := fun t ht => hbdd t (List.mem_cons_of_mem _ ht)
          have hb_le_last : b ≤ (b :: bs).getLast hne' := by
            cases bs with
            | nil => simp
            | cons c cs =>
                have hmem_last : (b :: c :: cs).getLast (List.cons_ne_nil _ _) ∈ c :: cs := by
                  rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact List.getLast_mem _
                exact le_of_lt (List.rel_of_pairwise_cons hp' hmem_last)
          have hpos' : Int.fract r ∈ b :: bs ∨ Int.fract r ≤ (b :: bs).head hne' ∨
              (b :: bs).getLast hne' ≤ Int.fract r := by
            simp only [List.head_cons]
            rcases hpos with hm | hle | hge
            · rcases List.mem_cons.mp hm with heq | hm'
              · right; left; rw [heq]; exact le_of_lt hab
              · left; exact hm'
            · simp only [List.head_cons] at hle; right; left; exact le_trans hle (le_of_lt hab)
            · right; right; simpa [List.getLast_cons hne'] using hge
          have htail := ih hp' hne' hbdd' hpos'; simp only [List.tail_cons, List.head_cons] at htail
          simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]; rw [htail]
          have hmid_gt_a : a < (a + b) / 2 := by linarith
          have hmid_lt_b : (a + b) / 2 < b := by linarith
          have ha0 : 0 ≤ a := (hbdd a List.mem_cons_self).1
          have hb1 : b ≤ 1 := (hbdd b (List.mem_cons_of_mem _ List.mem_cons_self)).2
          have hmid_pos : 0 < (a + b) / 2 := by linarith
          have hmid_lt1 : (a + b) / 2 < 1 := by linarith
          have hceil_hi : (a + b) / 2 < Int.fract r → (⌈r - (a + b) / 2⌉ : ℝ) = (⌊r⌋ : ℝ) + 1 := by
            intro hlt
            have h1 : (⌊r⌋ : ℝ) < r - (a + b) / 2 := by have hf := Int.fract_add_floor r; linarith
            have h2 : r - (a + b) / 2 ≤ (⌊r⌋ : ℝ) + 1 := by
              have hf := Int.fract_add_floor r; have hflt := Int.fract_lt_one r; linarith
            have hce : ⌈r - (a + b) / 2⌉ = ⌊r⌋ + 1 := by
              rw [Int.ceil_eq_iff]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩
            rw [hce]; push_cast; ring
          have hceil_lo : Int.fract r ≤ (a + b) / 2 → (⌈r - (a + b) / 2⌉ : ℝ) = (⌊r⌋ : ℝ) := by
            intro hle
            have h1 : (⌊r⌋ : ℝ) - 1 < r - (a + b) / 2 := by
              have hf := Int.fract_add_floor r; have hf0 := Int.fract_nonneg r; linarith
            have h2 : r - (a + b) / 2 ≤ (⌊r⌋ : ℝ) := by have hf := Int.fract_add_floor r; linarith
            have hce : ⌈r - (a + b) / 2⌉ = ⌊r⌋ := by
              rw [Int.ceil_eq_iff]
              exact ⟨by linarith, by linarith⟩
            rw [hce]
          by_cases hfa : Int.fract r ≤ a
          · have hfb : Int.fract r ≤ b := le_trans hfa (le_of_lt hab)
            have hfm : Int.fract r ≤ (a + b) / 2 := le_trans hfa (le_of_lt hmid_gt_a); rw [hceil_lo hfm]
            simp only [List.head_cons, List.getLast_cons hne', hfa, hfb, ↓reduceIte]; ring
          · have hfa' : a < Int.fract r := lt_of_not_ge hfa
            have hnot_in_open : ¬ (a < Int.fract r ∧ Int.fract r < b) := by
              intro ⟨h1, h2⟩
              rcases hpos with hm | hle | hge
              · rcases List.mem_cons.mp hm with heq | hm'
                · linarith
                · rcases List.mem_cons.mp hm' with heq | hm''
                  · linarith
                  · have := List.rel_of_pairwise_cons hp' hm''; linarith
              · simp only [List.head_cons] at hle; linarith
              · simp only [List.getLast_cons hne'] at hge; linarith
            have hfb : b ≤ Int.fract r := by
              by_contra hlt; exact hnot_in_open ⟨hfa', lt_of_not_ge hlt⟩
            have hfm : (a + b) / 2 < Int.fract r := lt_of_lt_of_le hmid_lt_b hfb; rw [hceil_hi hfm]
            by_cases hflast : (b :: bs).getLast hne' ≤ Int.fract r
            · by_cases hfb_eq : Int.fract r ≤ b
              · have hbeq : Int.fract r = b := le_antisymm hfb_eq hfb
                have hleq : (b :: bs).getLast hne' = b := le_antisymm (by linarith) hb_le_last
                simp only [List.head_cons, List.getLast_cons hne', hfa, hfb_eq, hflast, ↓reduceIte]; rw [hleq]; ring
              · simp only [List.head_cons, List.getLast_cons hne', hfa, hfb_eq, hflast, ↓reduceIte]; ring
            · by_cases hfb_eq : Int.fract r ≤ b
              · have hbeq : Int.fract r = b := le_antisymm hfb_eq hfb
                simp only [List.head_cons, List.getLast_cons hne', hfa, hfb_eq, hflast, ↓reduceIte]; rw [hbeq]
              · simp only [List.head_cons, List.getLast_cons hne', hfa, hfb_eq, hflast, ↓reduceIte]; ring

private theorem fract_interp_abs (r : ℝ) (w : ℕ) :
    Int.fract r * |((⌊r⌋ : ℝ) + 1) - (w : ℝ)| + (1 - Int.fract r) * |(⌊r⌋ : ℝ) - (w : ℝ)| =
      |r - (w : ℝ)| := by
  have hf0 : 0 ≤ Int.fract r := Int.fract_nonneg r; have hf1 : Int.fract r < 1 := Int.fract_lt_one r
  have hsum : Int.fract r + (⌊r⌋ : ℝ) = r := Int.fract_add_floor r
  by_cases hkw : (w : ℤ) ≤ ⌊r⌋
  · have hkwR : (w : ℝ) ≤ (⌊r⌋ : ℝ) := by exact_mod_cast hkw
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring_nf; linarith
  · have hkw' : ⌊r⌋ + 1 ≤ (w : ℤ) := by omega
    have hkwR : (⌊r⌋ : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hkw'
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring_nf; linarith

/-- **Exact Integrality of `ℓ_1` Ultrametric Fitting (`htc_exact_integrality`):**
For every well-formed `HierarchicalTreeClusteringInstance`, feasibility over arbitrary real
ultrametrics `ℝ` is **equivalent** to the existence of a discrete integer ultrametric
`u : Fin n → Fin n → ℕ` bounded by `max 1 (htcMaxEntry inst)` with `htcNatCost inst u ≤ inst.2`. -/
theorem htc_exact_integrality (i : HierarchicalTreeClusteringInstance)
    (hWF : HierarchicalTreeClusteringWellFormed i) :
    HierarchicalTreeClusteringFeasible i ↔ ∃ u : Fin i.1.length → Fin i.1.length → ℕ,
        IsNatUltrametric u ∧ (∀ x y, u x y ≤ max 1 (htcMaxEntry i)) ∧ htcNatCost i u ≤ i.2 := by
  let n := i.1.length
  let M := max 1 (htcMaxEntry i)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hw_bdd : ∀ x y : Fin n, x ≠ y → 1 ≤ htcEntry i x.val y.val ∧ htcEntry i x.val y.val ≤ M := by
    intro x y hne; have hpair := hWF.2.1 x.val x.isLt y.val y.isLt
    have hnz : htcEntry i x.val y.val ≠ 0 := fun h => hne (Fin.ext (hpair.1.mp h))
    have hrow_len : (i.1.getD x.val []).length = n := by
      have hmem : i.1.getD x.val [] ∈ i.1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.isLt]; exact List.getElem_mem x.isLt
      exact hWF.1 _ hmem
    have hleM : htcEntry i x.val y.val ≤ htcMaxEntry i :=
      htcEntry_le_maxEntry i x.isLt (by rw [hrow_len]; exact y.isLt)
    exact ⟨Nat.pos_of_ne_zero hnz, le_trans hleM (le_max_right 1 _)⟩
  constructor
  · rintro ⟨u, hu, hcost⟩
    -- Step 1: clamp `u` into `[1, M]` off the diagonal (preserves ultrametricity and never
    -- increases `|u x y - w x y|`).
    let u' : Fin n → Fin n → ℝ := fun x y =>
      if x = y then 0 else max 1 (min (M : ℝ) (u x y))
    have hu'_bdd : ∀ x y : Fin n, x ≠ y → (1 : ℝ) ≤ u' x y ∧ u' x y ≤ (M : ℝ) := by
      intro x y hne; simp only [u', hne, ↓reduceIte]
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      exact ⟨le_max_left _ _, max_le hM1R (min_le_left _ _)⟩
    have hu'_ultra : ∀ x y z : Fin n, u' x z ≤ max (u' x y) (u' y z) := by
      intro x y z
      by_cases hxz : x = z
      · subst hxz; simp only [u', ↓reduceIte]
        by_cases hxy : x = y
        · subst hxy; simp
        · exact le_trans (by linarith [(hu'_bdd x y hxy).1]) (le_max_left _ _)
      · by_cases hxy : x = y
        · subst hxy; exact le_max_right _ _
        · by_cases hyz : y = z
          · subst hyz; exact le_max_left _ _
          · simp only [u', hxz, hxy, hyz, ↓reduceIte]; have htr := hu.2.2.2 x y z
            have hmono : ∀ a b : ℝ, a ≤ b → max (1 : ℝ) (min (M : ℝ) a) ≤ max 1 (min (M : ℝ) b) :=
              fun a b h => max_le_max_left 1 (min_le_min_left _ h)
            rcases max_cases (u x y) (u y z) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h] at htr; exact le_trans (hmono _ _ htr) (le_max_left _ _)
            · rw [h] at htr; exact le_trans (hmono _ _ htr) (le_max_right _ _)
    have hu'_cost : ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
          |u' x y - (htcEntry i x.val y.val : ℝ)| ≤ (i.2 : ℝ) := by
      refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_) hcost
      have hxy : x ≠ y := ne_of_lt (Finset.mem_filter.mp hy).2; have hwb := hw_bdd x y hxy
      have hw1 : (1 : ℝ) ≤ (htcEntry i x.val y.val : ℝ) := by exact_mod_cast hwb.1
      have hwM : (htcEntry i x.val y.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast hwb.2
      simp only [u', hxy, ↓reduceIte]
      rcases le_total (u x y) (M : ℝ) with h1 | h1
      · rw [min_eq_right h1]
        rcases le_total (1 : ℝ) (u x y) with h2 | h2
        · rw [max_eq_right h2]
        · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_left h1, max_eq_right (by linarith)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    -- Step 2: form sorted breakpoint list `L` containing `0`, `1`, and all `Int.fract (u' x y)`.
    let fracts : Finset ℝ := {0, 1} ∪ (Finset.univ : Finset (Fin n × Fin n)).image (fun p => Int.fract (u' p.1 p.2))
    let L : List ℝ := fracts.sort (· ≤ ·)
    have hL_nodup : L.Nodup := fracts.sort_nodup (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := fracts.pairwise_sort (· ≤ ·)
    have hL_strict : L.Pairwise (· < ·) := by
      have hnd : L.Pairwise (· ≠ ·) := hL_nodup
      rw [List.pairwise_iff_getElem] at hL_sorted hnd ⊢; intro a b ha hb hab
      exact lt_of_le_of_ne (hL_sorted a b ha hb hab) (hnd a b ha hb hab)
    have hmem_L : ∀ r : ℝ, r ∈ L ↔ r ∈ fracts := fun r => Finset.mem_sort (· ≤ ·)
    have h0_mem : (0 : ℝ) ∈ L := (hmem_L 0).mpr (by simp [fracts])
    have h1_mem : (1 : ℝ) ∈ L := (hmem_L 1).mpr (by simp [fracts]); have hL_ne : L ≠ [] := List.ne_nil_of_mem h0_mem
    have hL_bdd : ∀ t ∈ L, 0 ≤ t ∧ t ≤ 1 := by
      intro t ht; have htf := (hmem_L t).mp ht
      simp only [fracts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at htf
      rcases htf with (rfl | rfl) | ⟨p, rfl⟩
      · norm_num
      · norm_num
      · exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
    have hL_head : L.head hL_ne = 0 := by
      apply le_antisymm
      · have hgen_head : ∀ (xs : List ℝ) (hxs : xs ≠ []), (0 : ℝ) ∈ xs → xs.Pairwise (· ≤ ·) →
            xs.head hxs ≤ 0 := by
          intro xs hxs h0 hpw
          cases xs with
          | nil => exact absurd rfl hxs
          | cons a rest =>
              simp only [List.head_cons]
              rcases List.mem_cons.mp h0 with h | h
              · linarith
              · exact List.rel_of_pairwise_cons hpw h
        exact hgen_head L hL_ne h0_mem hL_sorted
      · exact (hL_bdd _ (List.head_mem hL_ne)).1
    have hL_last : L.getLast hL_ne = 1 := by
      apply le_antisymm (hL_bdd _ (List.getLast_mem hL_ne)).2; have hpw := List.pairwise_iff_getElem.mp hL_sorted
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h1_mem
      have hle_last : idx ≤ L.length - 1 := Nat.le_sub_one_of_lt hidx; rw [List.getLast_eq_getElem]
      rcases eq_or_lt_of_le hle_last with heq | hlt
      · simp [← heq, hval]
      · rw [← hval]; exact hpw idx (L.length - 1) hidx (Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) (by omega)) hlt
    -- For each `θ ∈ (0, 1)`, define integer ultrametric `roundU θ x y := (⌈u' x y - θ⌉).toNat`.
    let roundU (θ : ℝ) (x y : Fin n) : ℕ := if x = y then 0 else Int.toNat ⌈u' x y - θ⌉
    have hround_val : ∀ (θ : ℝ), 0 < θ → θ < 1 → ∀ x y : Fin n, x ≠ y →
        1 ≤ roundU θ x y ∧ roundU θ x y ≤ M ∧ (roundU θ x y : ℝ) = (⌈u' x y - θ⌉ : ℝ) := by
      intro θ hθ0 hθ1 x y hne; have hb := hu'_bdd x y hne
      have h1 : (0 : ℤ) < ⌈u' x y - θ⌉ := by rw [Int.lt_ceil]; push_cast; linarith
      have h2 : ⌈u' x y - θ⌉ ≤ (M : ℤ) := by rw [Int.ceil_le]; push_cast; linarith
      simp only [roundU, hne, ↓reduceIte]
      have hto : ((Int.toNat ⌈u' x y - θ⌉ : ℕ) : ℤ) = ⌈u' x y - θ⌉ := Int.toNat_of_nonneg (le_of_lt h1)
      refine ⟨by omega, by omega, by exact_mod_cast hto⟩
    have hround_ultra : ∀ (θ : ℝ), 0 < θ → θ < 1 → IsNatUltrametric (roundU θ) := by
      intro θ hθ0 hθ1
      refine ⟨fun x => by simp [roundU], fun x y hne => (hround_val θ hθ0 hθ1 x y hne).1, ?_, ?_⟩
      · intro x y
        by_cases hxy : x = y
        · subst hxy; simp [roundU]
        · have hyx : y ≠ x := Ne.symm hxy
          have hsym : u' x y = u' y x := by simp [u', hxy, hyx, hu.2.2.1 x y]
          simp only [roundU, hxy, hyx, ↓reduceIte, hsym]
      · intro x y z
        by_cases hxz : x = z
        · subst hxz; simp [roundU]
        · by_cases hxy : x = y
          · subst hxy; exact le_max_right _ _
          · by_cases hyz : y = z
            · subst hyz; exact le_max_left _ _
            · have htr := hu'_ultra x y z
              have hmono : ∀ a b : ℝ, a ≤ b → Int.toNat ⌈a - θ⌉ ≤ Int.toNat ⌈b - θ⌉ := by
                intro a b h; exact Int.toNat_le_toNat (Int.ceil_le_ceil (by linarith))
              simp only [roundU, hxz, hxy, hyz, ↓reduceIte]
              rcases max_cases (u' x y) (u' y z) with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h] at htr; exact le_trans (hmono _ _ htr) (le_max_left _ _)
              · rw [h] at htr; exact le_trans (hmono _ _ htr) (le_max_right _ _)
    -- Average cost over intervals of `L` equals `∑_{x < y} |u' x y - w x y| ≤ i.2`.
    let costAt (θ : ℝ) : ℝ := ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
        |(⌈u' x y - θ⌉ : ℝ) - (htcEntry i x.val y.val : ℝ)|
    have hzip_sum : ∀ {α : Type} (s : Finset α) (f : α → ℝ → ℝ),
        (List.zipWith (fun a b => (b - a) * ∑ x ∈ s, f x ((a + b) / 2)) L L.tail).sum =
          ∑ x ∈ s, (List.zipWith (fun a b => (b - a) * f x ((a + b) / 2)) L L.tail).sum := by
      intro α s f
      have hgen : ∀ (L1 L2 : List ℝ),
          (List.zipWith (fun a b => (b - a) * ∑ x ∈ s, f x ((a + b) / 2)) L1 L2).sum =
            ∑ x ∈ s, (List.zipWith (fun a b => (b - a) * f x ((a + b) / 2)) L1 L2).sum := by
        intro L1
        induction L1 with
        | nil => intro L2; simp
        | cons a as ih =>
            intro L2
            cases L2 with
            | nil => simp
            | cons b bs =>
                rw [List.zipWith_cons_cons, List.sum_cons, ih bs, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [List.zipWith_cons_cons, List.sum_cons]
      exact hgen L L.tail
    have havg_eq : (List.zipWith (fun a b => (b - a) * costAt ((a + b) / 2)) L L.tail).sum =
          ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
            |u' x y - (htcEntry i x.val y.val : ℝ)| := by
      have h1 := hzip_sum (Finset.univ : Finset (Fin n)) (fun x θ =>
        ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
          |(⌈u' x y - θ⌉ : ℝ) - (htcEntry i x.val y.val : ℝ)|)
      change (List.zipWith (fun a b => (b - a) * ∑ x ∈ Finset.univ,
        ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
          |(⌈u' x y - (a + b) / 2⌉ : ℝ) - (htcEntry i x.val y.val : ℝ)|) L L.tail).sum = _
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 := hzip_sum (Finset.univ.filter (fun y : Fin n => x < y)) (fun y θ =>
        |(⌈u' x y - θ⌉ : ℝ) - (htcEntry i x.val y.val : ℝ)|)
      rw [h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hfm : Int.fract (u' x y) ∈ L :=
        (hmem_L _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩))
      have hstep := abs_ceil_sub_int_avg (u' x y) (htcEntry i x.val y.val) L
        hL_strict hL_ne hL_bdd (Or.inl hfm)
      rw [hstep, hL_head, hL_last]; have hf0 := Int.fract_nonneg (u' x y); have hf1 := Int.fract_lt_one (u' x y)
      split_ifs with h1 h2
      · have hf_eq : Int.fract (u' x y) = 0 := le_antisymm h1 hf0
        have := fract_interp_abs (u' x y) (htcEntry i x.val y.val)
        rw [hf_eq] at this; linarith
      · linarith
      · have := fract_interp_abs (u' x y) (htcEntry i x.val y.val)
        linarith
    -- Since weights `b - a > 0` sum to `1 - 0 = 1`, some midpoint `θ = (a + b) / 2 ∈ (0, 1)` has
    -- `costAt θ ≤ i.2`.
    have hweights_sum : (List.zipWith (fun a b => b - a) L L.tail).sum = 1 := by
      have htele : ∀ (xs : List ℝ) (hxs : xs ≠ []),
          (List.zipWith (fun a b => b - a) xs xs.tail).sum = xs.getLast hxs - xs.head hxs := by
        intro xs
        induction xs with
        | nil => intro h; exact absurd rfl h
        | cons a rest ih =>
            intro _
            cases rest with
            | nil => simp
            | cons b bs =>
                have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _; have htail := ih hne'
                simp only [List.head_cons] at htail; rw [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
                change (b - a) + (List.zipWith (fun a b => b - a) (b :: bs) (b :: bs).tail).sum =
                  (a :: b :: bs).getLast _ - (a :: b :: bs).head _
                rw [htail, List.head_cons, List.getLast_cons hne']; ring
      rw [htele L hL_ne, hL_head, hL_last]; ring
    have hex_mid : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ costAt θ ≤ (i.2 : ℝ) := by
      have hnn_all : ∀ (ys : List ℝ), ys.Pairwise (· < ·) →
          0 ≤ (List.zipWith (fun x y => y - x) ys ys.tail).sum := by
        intro ys
        induction ys with
        | nil => intro _; simp
        | cons u us ihu =>
            intro hpu
            cases us with
            | nil => simp
            | cons v vs =>
                have huv : u < v := List.rel_of_pairwise_cons hpu List.mem_cons_self
                have hrest := ihu (List.pairwise_cons.mp hpu).2
                rw [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
                change 0 ≤ (v - u) + (List.zipWith (fun x y => y - x) (v :: vs) (v :: vs).tail).sum
                linarith
      have hgen : ∀ (xs : List ℝ), xs.Pairwise (· < ·) → (∀ t ∈ xs, 0 ≤ t ∧ t ≤ 1) → ∀ (B : ℝ),
            (List.zipWith (fun a b => (b - a) * costAt ((a + b) / 2)) xs xs.tail).sum ≤
              B * (List.zipWith (fun a b => b - a) xs xs.tail).sum →
            (0 < (List.zipWith (fun a b => b - a) xs xs.tail).sum) → ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ costAt θ ≤ B := by
        intro xs
        induction xs with
        | nil => intro _ _ _ _ hpos; simp at hpos
        | cons a rest ih =>
            intro hp hbdd B hle hpos
            cases rest with
            | nil => simp at hpos
            | cons b bs =>
                have hle' : (b - a) * costAt ((a + b) / 2) +
                    (List.zipWith (fun x y => (y - x) * costAt ((x + y) / 2))
                      (b :: bs) (b :: bs).tail).sum ≤
                    B * ((b - a) + (List.zipWith (fun x y => y - x) (b :: bs) (b :: bs).tail).sum) := by
                  simpa only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons] using hle
                have hab : a < b := List.rel_of_pairwise_cons hp List.mem_cons_self
                have ha0 : 0 ≤ a := (hbdd a List.mem_cons_self).1
                have hb1 : b ≤ 1 := (hbdd b (List.mem_cons_of_mem _ List.mem_cons_self)).2
                by_cases hfirst : costAt ((a + b) / 2) ≤ B
                · exact ⟨(a + b) / 2, by linarith, by linarith, hfirst⟩
                · have hfirst' : B < costAt ((a + b) / 2) := lt_of_not_ge hfirst
                  have hpw' : (b :: bs).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
                  have hrest_nonneg : 0 ≤ (List.zipWith (fun x y => y - x) (b :: bs) (b :: bs).tail).sum :=
                    hnn_all (b :: bs) hpw'
                  have hprod_gt : B * (b - a) < (b - a) * costAt ((a + b) / 2) := by nlinarith
                  have hrest_le : (List.zipWith (fun x y => (y - x) * costAt ((x + y) / 2))
                        (b :: bs) (b :: bs).tail).sum ≤
                        B * (List.zipWith (fun x y => y - x) (b :: bs) (b :: bs).tail).sum := by
                    linarith
                  have hrest_pos : 0 < (List.zipWith (fun x y => y - x) (b :: bs) (b :: bs).tail).sum := by
                    cases bs with
                    | nil =>
                        simp only [List.tail_cons, List.zipWith_nil_right, List.sum_nil, add_zero] at hle'
                        linarith
                    | cons c cs =>
                        have hbc : b < c := List.rel_of_pairwise_cons hpw' List.mem_cons_self
                        have hnn'' := hnn_all (c :: cs) (List.pairwise_cons.mp hpw').2
                        rw [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
                        change 0 < (c - b) + (List.zipWith (fun x y => y - x) (c :: cs) (c :: cs).tail).sum
                        linarith
                  exact ih hpw' (fun t ht => hbdd t (List.mem_cons_of_mem _ ht)) B hrest_le hrest_pos
      exact hgen L hL_strict hL_bdd (i.2 : ℝ)
        (by rw [havg_eq, hweights_sum, mul_one]; exact hu'_cost)
        (by rw [hweights_sum]; norm_num)
    rcases hex_mid with ⟨θ, hθ0, hθ1, hcostθ⟩
    refine ⟨roundU θ, hround_ultra θ hθ0 hθ1, ?_, ?_⟩
    · intro x y
      by_cases hxy : x = y
      · subst hxy; simp [roundU]
      · exact (hround_val θ hθ0 hθ1 x y hxy).2.1
    · have hcast : (htcNatCost i (roundU θ) : ℝ) = costAt θ := by
        unfold htcNatCost; dsimp only [costAt]; push_cast
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
        have hxy : x ≠ y := ne_of_lt (Finset.mem_filter.mp hy).2; have hv := (hround_val θ hθ0 hθ1 x y hxy).2.2
        rw [← hv]
        have hnat : ((Int.natAbs ((roundU θ x y : ℤ) - (htcEntry i x.val y.val : ℤ)) : ℕ) : ℝ) =
            |((roundU θ x y : ℕ) : ℝ) - ((htcEntry i x.val y.val : ℕ) : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
        exact hnat
      have hleR : (htcNatCost i (roundU θ) : ℝ) ≤ (i.2 : ℝ) := by rw [hcast]; exact hcostθ
      exact_mod_cast hleR
  · rintro ⟨u, hu, _, hcost⟩
    refine ⟨fun x y => (u x y : ℝ), ?_, ?_⟩
    · refine ⟨fun x => by simp [hu.1 x],
        fun x y hne => Nat.cast_pos.mpr (hu.2.1 x y hne),
        fun x y => congrArg (fun k : ℕ => (k : ℝ)) (hu.2.2.1 x y),
        fun x y z => by dsimp only; exact_mod_cast hu.2.2.2 x y z⟩
    · have hcast : (htcNatCost i u : ℝ) =
          ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
            |(u x y : ℝ) - (htcEntry i x.val y.val : ℝ)| := by
        unfold htcNatCost; push_cast
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
      rw [← hcast]; exact_mod_cast hcost

/-- **Soundness & Completeness of `checkHTCCert` (`hierarchicalTreeClustering_in_NP`):**
Discharges the `HIERARCHICAL-TREE CLUSTERING ∈ NP` half of `HierarchicalTreeClusteringWanted.lean`. -/
theorem hierarchicalTreeClustering_in_NP (i : HierarchicalTreeClusteringInstance)
    (hWF : HierarchicalTreeClusteringWellFormed i) :
    HierarchicalTreeClusteringFeasible i ↔ ∃ u : Fin i.1.length → Fin i.1.length → ℕ, checkHTCCert i u = true := by
  rw [htc_exact_integrality i hWF]
  constructor
  · rintro ⟨u, hu, hbdd, hcost⟩
    refine ⟨u, ?_⟩
    unfold checkHTCCert
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨⟨⟨hu.1, fun x y => ⟨⟨?_, hu.2.2.1 x y⟩, hbdd x y⟩⟩, hu.2.2.2⟩, hcost⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (hu.2.1 x y hxy)
  · rintro ⟨u, hchk⟩
    unfold checkHTCCert at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hchk
    refine ⟨u, ⟨hchk.1.1.1, ?_, fun x y => (hchk.1.1.2 x y).1.2, hchk.1.2⟩, fun x y => (hchk.1.1.2 x y).2, hchk.2⟩
    intro x y hne
    rcases (hchk.1.1.2 x y).1.1 with heq | hpos
    · exact absurd heq hne
    · exact hpos

/-! ### `{1, 2}`-Dissimilarity Equivalence with Cluster Editing & Diamond-Free Triangles -/

/-- A Boolean equivalence relation (cluster partition) on `Fin n`. -/
def IsBoolEquiv {n : ℕ} (eqv : Fin n → Fin n → Bool) : Prop :=
  (∀ x, eqv x x = true) ∧ (∀ x y, eqv x y = eqv y x) ∧ (∀ x y z, eqv x y = true → eqv y z = true → eqv x z = true)

/-- Cluster Editing cost of partition `eqv` on graph `G`: cut edges (`G.adj = true, eqv = false`)
plus filled non-edges (`G.adj = false, eqv = true`) over unordered pairs `x < y`. -/
def clusterEditCost {n : ℕ} (G : SimpleGraphSpec n) (eqv : Fin n → Fin n → Bool) : ℕ :=
  ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
    if G.adj x y != eqv x y then 1 else 0

/-- `{1, 2}`-dissimilarity matrix of a simple graph `G`: `0` on diagonal, `1` on edges, `2` on
non-edges. -/
def graphToOneTwoRows {n : ℕ} (G : SimpleGraphSpec n) : List (List ℕ) :=
  (List.finRange n).map fun x =>
    (List.finRange n).map fun y =>
      if x = y then 0 else if G.adj x y then 1 else 2

/-- Entry lookup lemma for `graphToOneTwoRows G`. -/
theorem htcEntry_graphToOneTwoRows {n : ℕ} (G : SimpleGraphSpec n) (K : ℕ) (x y : Fin n) :
    htcEntry (graphToOneTwoRows G, K) x.val y.val = if x = y then 0 else if G.adj x y then 1 else 2 := by
  have hrow : (graphToOneTwoRows G).getD x.val [] =
      (List.finRange n).map fun y => if x = y then 0 else if G.adj x y then 1 else 2 := by
    dsimp only [graphToOneTwoRows]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [x.isLt])]
    simp
  dsimp only [htcEntry]
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [y.isLt])]
  simp

/-- `graphToOneTwoRows G` paired with any `0 < K` is a well-formed `HierarchicalTreeClusteringInstance`. -/
theorem graphToOneTwo_wellFormed {n : ℕ} (G : SimpleGraphSpec n) {K : ℕ} (hK : 0 < K) :
    HierarchicalTreeClusteringWellFormed (graphToOneTwoRows G, K) := by
  have hlen : (graphToOneTwoRows G).length = n := by simp [graphToOneTwoRows]
  refine ⟨?_, ?_, hK⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨x, _, rfl⟩
    simp [hlen]
  · intro a ha b hb; rw [hlen] at ha hb; have he := htcEntry_graphToOneTwoRows G K ⟨a, ha⟩ ⟨b, hb⟩
    have he' := htcEntry_graphToOneTwoRows G K ⟨b, hb⟩ ⟨a, ha⟩; rw [he, he']
    constructor
    · by_cases hab : (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩
      · have h : a = b := congrArg Fin.val hab; simp [h]
      · have h : a ≠ b := fun h' => hab (Fin.ext h')
        cases G.adj ⟨a, ha⟩ ⟨b, hb⟩ <;> simp [hab, h]
    · by_cases hab : (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩
      · have h : a = b := congrArg Fin.val hab; subst h; simp
      · have hba : (⟨b, hb⟩ : Fin n) ≠ ⟨a, ha⟩ := Ne.symm hab
        simp only [hab, hba, ↓reduceIte, G.symm ⟨a, ha⟩ ⟨b, hb⟩]

/-- **Exact `{1, 2}`-Ultrametric `↔` Cluster Editing Equivalence (`htc_oneTwo_iff_clusterEdit`):**
For every simple graph `G` and `0 < K`, `HierarchicalTreeClusteringFeasible (graphToOneTwoRows G, K)`
holds if and only if `G` admits a partition `eqv` with `clusterEditCost G eqv ≤ K`. -/
theorem htc_oneTwo_iff_clusterEdit {n : ℕ} (G : SimpleGraphSpec n) {K : ℕ} (hK : 0 < K) :
    HierarchicalTreeClusteringFeasible (graphToOneTwoRows G, K) ↔
      ∃ eqv : Fin n → Fin n → Bool, IsBoolEquiv eqv ∧ clusterEditCost G eqv ≤ K := by
  have hWF := graphToOneTwo_wellFormed G hK; rw [htc_exact_integrality _ hWF]
  have hlen : (graphToOneTwoRows G).length = n := by simp [graphToOneTwoRows]
  have hmax : max 1 (htcMaxEntry (graphToOneTwoRows G, K)) ≤ 2 := by
    apply max_le (by omega)
    have hgen : ∀ (M : List (List ℕ)) (acc : ℕ), acc ≤ 2 →
        (∀ row ∈ M, ∀ v ∈ row, v ≤ 2) → M.foldl (fun c r => r.foldl max c) acc ≤ 2 := by
      intro M
      induction M with
      | nil => intro acc hacc _; exact hacc
      | cons r rs ih =>
          intro acc hacc hall; simp only [List.foldl_cons]
          have hr : r.foldl max acc ≤ 2 := by
            have h1 : ∀ (L : List ℕ) (c : ℕ), c ≤ 2 → (∀ v ∈ L, v ≤ 2) → L.foldl max c ≤ 2 := by
              intro L; induction L with
              | nil => intro c hc _; exact hc
              | cons a as iha =>
                  intro c hc ha; simp only [List.foldl_cons]
                  exact iha (max c a) (max_le hc (ha a List.mem_cons_self))
                    (fun v hv => ha v (List.mem_cons_of_mem _ hv))
            exact h1 r acc hacc (hall r List.mem_cons_self)
          exact ih _ hr (fun row hrow => hall row (List.mem_cons_of_mem _ hrow))
    apply hgen (graphToOneTwoRows G) 0 (by omega); intro row hrow v hv
    rcases List.mem_map.mp hrow with ⟨x, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, _, rfl⟩
    split_ifs <;> omega
  constructor
  · rintro ⟨u, hu, hbdd, hcost⟩
    let eqv : Fin n → Fin n → Bool := fun x y =>
      decide (u (Fin.cast hlen.symm x) (Fin.cast hlen.symm y) ≤ 1)
    have heqv : IsBoolEquiv eqv := by
      refine ⟨fun x => by simp [eqv, hu.1], fun x y => by simp [eqv, hu.2.2.1], ?_⟩
      intro x y z hxy hyz; simp only [eqv, decide_eq_true_eq] at hxy hyz ⊢
      exact le_trans (hu.2.2.2 _ _ _) (max_le hxy hyz)
    refine ⟨eqv, heqv, ?_⟩
    have hcost_eq : clusterEditCost G eqv = htcNatCost (graphToOneTwoRows G, K) u := by
      unfold clusterEditCost htcNatCost
      refine Fintype.sum_equiv (Fin.castOrderIso hlen.symm).toEquiv _ _ fun x => ?_
      have hfil : (Finset.univ.filter fun y : Fin (graphToOneTwoRows G).length =>
            (Fin.castOrderIso hlen.symm).toEquiv x < y) =
          (Finset.univ.filter fun y : Fin n => x < y).map
            (Fin.castOrderIso hlen.symm).toEquiv.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
        constructor
        · intro hlt
          refine ⟨Fin.cast hlen y, ?_, by ext; rfl⟩
          exact hlt
        · rintro ⟨z, hz, rfl⟩; exact hz
      rw [hfil, Finset.sum_map]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : x ≠ y := ne_of_lt (Finset.mem_filter.mp hy).2
      have hxy' : Fin.cast hlen.symm x ≠ Fin.cast hlen.symm y := fun h =>
        hxy (Fin.ext (by simpa using congrArg Fin.val h))
      have hu_pos := hu.2.1 _ _ hxy'
      have hu_le2 : u (Fin.cast hlen.symm x) (Fin.cast hlen.symm y) ≤ 2 := le_trans (hbdd _ _) hmax
      have he := htcEntry_graphToOneTwoRows G K x y
      simp only [RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply, Fin.castOrderIso_apply, Fin.val_cast]
      rw [he]; simp only [hxy, ↓reduceIte, eqv]
      cases hadj : G.adj x y <;>
        have hcases : u (Fin.cast hlen.symm x) (Fin.cast hlen.symm y) = 1 ∨
            u (Fin.cast hlen.symm x) (Fin.cast hlen.symm y) = 2 := by omega
      · rcases hcases with h1 | h1 <;> simp [h1]
      · rcases hcases with h1 | h1 <;> simp [h1]
    rw [hcost_eq]; exact hcost
  · rintro ⟨eqv, heqv, hcost⟩
    rw [← htc_exact_integrality _ hWF]
    let u : Fin (graphToOneTwoRows G).length → Fin (graphToOneTwoRows G).length → ℝ :=
      fun x y => if x = y then 0 else if eqv (Fin.cast hlen x) (Fin.cast hlen y) then 1 else 2
    refine ⟨u, ?_, ?_⟩
    · refine ⟨fun x => by simp [u],
        fun x y hne => by simp only [u, hne, ↓reduceIte]; split_ifs <;> norm_num,
        ?_, ?_⟩
      · intro x y
        by_cases hxy : x = y
        · subst hxy; simp [u]
        · have hyx : y ≠ x := Ne.symm hxy; simp only [u, hxy, hyx, ↓reduceIte, heqv.2.1]
      · intro x y z
        by_cases hxz : x = z
        · subst hxz; simp only [u, ↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp only [hxy, ↓reduceIte]
            split_ifs <;> exact le_trans (by norm_num) (le_max_left _ _)
        · by_cases hxy : x = y
          · subst hxy; exact le_max_right _ _
          · by_cases hyz : y = z
            · subst hyz; exact le_max_left _ _
            · simp only [u, hxz, hxy, hyz, ↓reduceIte]
              cases h1 : eqv (Fin.cast hlen x) (Fin.cast hlen y) <;>
              cases h2 : eqv (Fin.cast hlen y) (Fin.cast hlen z)
              · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
              · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
              · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
              · have h3 := heqv.2.2 _ _ _ h1 h2; simp [h3]
    · have hsum_eq :
          ∑ x : Fin (graphToOneTwoRows G).length,
            ∑ y ∈ Finset.univ.filter (fun y : Fin (graphToOneTwoRows G).length => x < y),
              |u x y - (htcEntry (graphToOneTwoRows G, K) x.val y.val : ℝ)| =
          (clusterEditCost G eqv : ℝ) := by
        unfold clusterEditCost; push_cast; symm
        refine Fintype.sum_equiv (Fin.castOrderIso hlen.symm).toEquiv _ _ fun x => ?_
        have hfil : (Finset.univ.filter fun y : Fin (graphToOneTwoRows G).length =>
              (Fin.castOrderIso hlen.symm).toEquiv x < y) =
            (Finset.univ.filter fun y : Fin n => x < y).map
              (Fin.castOrderIso hlen.symm).toEquiv.toEmbedding := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
          constructor
          · intro hlt; exact ⟨Fin.cast hlen y, hlt, by ext; rfl⟩
          · rintro ⟨z, hz, rfl⟩; exact hz
        rw [hfil, Finset.sum_map]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hxy : x ≠ y := ne_of_lt (Finset.mem_filter.mp hy).2
        have hxy' : Fin.cast hlen.symm x ≠ Fin.cast hlen.symm y := fun h =>
          hxy (Fin.ext (by simpa using congrArg Fin.val h))
        simp only [RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply, Fin.castOrderIso_apply,
          Fin.val_cast, u, hxy', ↓reduceIte, Fin.cast_cast, Fin.cast_eq_self]
        rw [htcEntry_graphToOneTwoRows G K x y]; simp only [hxy, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (G.adj x y) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (eqv x y) with h2 | h2 <;>
          simp [h1, h2] <;> norm_num
      rw [hsum_eq]; exact_mod_cast hcost

/-! ### Diamond-Free Cluster Editing `↔` Triangle Partition & `3-SAT → HTC` Reduction -/

/-- Number of undirected edges `{x, y}` (`x < y`) in a simple graph `G`. -/
def graphEdgeCount {n : ℕ} (G : SimpleGraphSpec n) : ℕ :=
  ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
    if G.adj x y then 1 else 0

/-- Number of undirected edges `{x, y}` (`x < y`) induced by a vertex subset `C ⊆ Fin n`. -/
def inducedEdges {n : ℕ} (G : SimpleGraphSpec n) (C : Finset (Fin n)) : ℕ :=
  ∑ x ∈ C, ∑ y ∈ C.filter (fun y => x < y), if G.adj x y then 1 else 0

/-- Number of unordered pairs `{x, y}` (`x < y`) inside a vertex subset `C`. -/
def subsetPairCount {n : ℕ} (C : Finset (Fin n)) : ℕ :=
  ∑ x ∈ C, ∑ _y ∈ C.filter (fun y => x < y), (1 : ℕ)

/-- A simple graph `G` is diamond-free (`(K_4 - e)`-free) iff every edge lies in at most one
triangle. -/
def IsDiamondFree {n : ℕ} (G : SimpleGraphSpec n) : Prop :=
  ∀ x y u w : Fin n, G.adj x y = true → G.adj x u = true → G.adj y u = true →
    G.adj x w = true → G.adj y w = true → u = w

/-- A simple graph `G` admits a partition into vertex-disjoint triangles (`K_3`) iff there is a
Boolean equivalence relation whose classes all have size `3` and induce `3` edges. -/
def HasTrianglePartition {n : ℕ} (G : SimpleGraphSpec n) : Prop :=
  ∃ eqv : Fin n → Fin n → Bool, IsBoolEquiv eqv ∧ ∀ x : Fin n,
      (Finset.univ.filter fun y => eqv x y = true).card = 3 ∧
      inducedEdges G (Finset.univ.filter fun y => eqv x y = true) = 3

private theorem two_mul_subsetPairCount {n : ℕ} (C : Finset (Fin n)) :
    2 * subsetPairCount C = C.card * (C.card - 1) := by
  have hsplit :
      (∑ x ∈ C, ∑ y ∈ C.filter (fun y => x < y), (1 : ℕ)) + (∑ x ∈ C, ∑ y ∈ C.filter (fun y => y < x), (1 : ℕ)) =
      ∑ x ∈ C, ∑ y ∈ C.filter (fun y => x ≠ y), (1 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hy, hlt⟩ | ⟨hy, hgt⟩)
        · exact ⟨hy, ne_of_lt hlt⟩
        · exact ⟨hy, ne_of_gt hgt⟩
      · rintro ⟨hy, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
    · rw [Finset.disjoint_left]
      intro y hy1 hy2; have h1 := (Finset.mem_filter.mp hy1).2; have h2 := (Finset.mem_filter.mp hy2).2
      exact absurd (lt_trans h1 h2) (lt_irrefl x)
  have hsym : (∑ x ∈ C, ∑ y ∈ C.filter (fun y => y < x), (1 : ℕ)) =
      (∑ x ∈ C, ∑ y ∈ C.filter (fun y => x < y), (1 : ℕ)) := by
    have h1 : ∀ P : Fin n → Fin n → Prop, [DecidableRel P] →
        (∑ x ∈ C, ∑ y ∈ C.filter (fun y => P x y), (1 : ℕ)) = ∑ x ∈ C, ∑ y ∈ C, if P x y then 1 else 0 := fun P _ =>
      Finset.sum_congr rfl fun x _ => by rw [Finset.sum_filter]
    rw [h1 (fun x y => y < x), h1 (fun x y => x < y), Finset.sum_comm]
  have hneq : (∑ x ∈ C, ∑ y ∈ C.filter (fun y => x ≠ y), (1 : ℕ)) = C.card * (C.card - 1) := by
    have hinner : ∀ x ∈ C, (∑ y ∈ C.filter (fun y => x ≠ y), (1 : ℕ)) = C.card - 1 := by
      intro x hx; rw [Finset.sum_const, smul_eq_mul, mul_one]
      have heq : C.filter (fun y => x ≠ y) = C.erase x := by ext y; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [heq, Finset.card_erase_of_mem hx]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  unfold subsetPairCount; omega

private theorem two_mul_inducedEdges {n : ℕ} (G : SimpleGraphSpec n) (C : Finset (Fin n)) :
    2 * inducedEdges G C = ∑ x ∈ C, (C.filter fun y => G.adj x y = true).card := by
  have h1 : ∀ P : Fin n → Fin n → Prop, [DecidableRel P] →
      (∑ x ∈ C, ∑ y ∈ C.filter (fun y => P x y), if G.adj x y then 1 else 0) =
      ∑ x ∈ C, ∑ y ∈ C, if P x y ∧ G.adj x y = true then 1 else 0 := by
    intro P _
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hP : P x y <;> cases G.adj x y <;> simp [hP]
  have hsym : (∑ x ∈ C, ∑ y ∈ C.filter (fun y => y < x), if G.adj x y then 1 else 0) = inducedEdges G C := by
    unfold inducedEdges
    rw [h1 (fun x y => y < x), h1 (fun x y => x < y), Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [G.symm y x]
  have hadd : inducedEdges G C + (∑ x ∈ C, ∑ y ∈ C.filter (fun y => y < x), if G.adj x y then 1 else 0) =
      ∑ x ∈ C, (C.filter fun y => G.adj x y = true).card := by
    unfold inducedEdges
    rw [h1 (fun x y => x < y), h1 (fun x y => y < x), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp [G.irrefl x]
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hnot : ¬ y < x := not_lt.mpr (le_of_lt hlt)
        cases G.adj x y <;> simp [hlt, hnot]
      · have hnot : ¬ x < y := not_lt.mpr (le_of_lt hgt)
        cases G.adj x y <;> simp [hgt, hnot]
  omega

/-- **Diamond-Free Induced Edge Bound (`diamondFree_cluster_bound`):**
In any diamond-free simple graph `G`, every nonempty vertex subset `C` satisfies
`4 * inducedEdges G C ≤ C.card * (C.card + 1)`, with equality **if and only if** `C` is a
triangle (`C.card = 3 ∧ inducedEdges G C = 3`). -/
theorem diamondFree_cluster_bound {n : ℕ} (G : SimpleGraphSpec n) (hDF : IsDiamondFree G)
    (C : Finset (Fin n)) (hne : C.Nonempty) :
    4 * inducedEdges G C ≤ C.card * (C.card + 1) ∧
      (4 * inducedEdges G C = C.card * (C.card + 1) ↔ C.card = 3 ∧ inducedEdges G C = 3) := by
  let s := C.card
  let e := inducedEdges G C
  let N (x : Fin n) : Finset (Fin n) := C.filter fun y => G.adj x y = true
  have hs_pos : 1 ≤ s := Finset.one_le_card.mpr hne
  have hhand : ∑ x ∈ C, (N x).card = 2 * e := (two_mul_inducedEdges G C).symm
  have he_le_pairs : e ≤ subsetPairCount C := by
    unfold e inducedEdges subsetPairCount
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs <;> omega
  have h2e_le : 2 * e ≤ s * (s - 1) := by
    have hp := two_mul_subsetPairCount C; change 2 * subsetPairCount C = s * (s - 1) at hp; omega
  -- Small cardinalities `s = 1, 2, 3` follow directly from `2 * e ≤ s * (s - 1)`.
  by_cases hs3 : s ≤ 3
  · change 4 * e ≤ s * (s + 1) ∧ (4 * e = s * (s + 1) ↔ s = 3 ∧ e = 3)
    interval_cases hs_val : s
    · refine ⟨by omega, ⟨by omega, by omega⟩⟩
    · refine ⟨by omega, ⟨by omega, by omega⟩⟩
    · refine ⟨by omega, ⟨fun h => ⟨rfl, by omega⟩, fun ⟨_, he3⟩ => by omega⟩⟩
  · -- For `s ≥ 4`, prove the strict inequality `4 * e < s * (s + 1)`.
    have hs4 : 4 ≤ s := by omega
    -- Every edge `(x, y)` inside `C` satisfies `(N x).card + (N y).card ≤ s + 1`.
    have hedge_deg : ∀ x ∈ C, ∀ y ∈ C, G.adj x y = true → (N x).card + (N y).card ≤ s + 1 := by
      intro x _ y _ hadj
      have hinter_le : (N x ∩ N y).card ≤ 1 := by
        rw [Finset.card_le_one]; intro u hu w hw
        have hxu : G.adj x u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
        have hyu : G.adj y u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        have hxw : G.adj x w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
        have hyw : G.adj y w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
        exact hDF x y u w hadj hxu hyu hxw hyw
      have hunion_le : (N x ∪ N y).card ≤ s := by
        apply Finset.card_le_card; intro z hz
        rcases Finset.mem_union.mp hz with h | h
        · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      have hcard := Finset.card_union_add_card_inter (N x) (N y); omega
    -- Sum `deg(x) + deg(y) ≤ s + 1` over all ordered edges `(x, y)` in `C`.
    have hsum_deg_sq : ∑ x ∈ C, (N x).card * (N x).card ≤ e * (s + 1) := by
      have hdouble : ∑ x ∈ C, ∑ y ∈ N x, ((N x).card + (N y).card) ≤ ∑ x ∈ C, ∑ y ∈ N x, (s + 1) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        have hy' := Finset.mem_filter.mp hy; exact hedge_deg x hx y hy'.1 hy'.2
      have hrhs : ∑ x ∈ C, ∑ _y ∈ N x, (s + 1) = 2 * e * (s + 1) := by
        simp only [Finset.sum_const, smul_eq_mul]; rw [← Finset.sum_mul, hhand]
      have hlhs1 : ∑ x ∈ C, ∑ _y ∈ N x, (N x).card = ∑ x ∈ C, (N x).card * (N x).card := by
        refine Finset.sum_congr rfl fun x _ => by simp
      have hlhs2 : ∑ x ∈ C, ∑ y ∈ N x, (N y).card = ∑ x ∈ C, (N x).card * (N x).card := by
        have hrew : ∀ f : Fin n → Fin n → ℕ,
            ∑ x ∈ C, ∑ y ∈ N x, f x y = ∑ x ∈ C, ∑ y ∈ C, if G.adj x y = true then f x y else 0 := fun f =>
          Finset.sum_congr rfl fun x _ => by rw [Finset.sum_filter]
        rw [hrew (fun _ y => (N y).card), Finset.sum_comm]
        have : ∑ y ∈ C, ∑ x ∈ C, (if G.adj x y = true then (N y).card else 0) = ∑ y ∈ C, ∑ x ∈ N y, (N y).card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by rw [G.symm x y]
        rw [this]; exact hlhs1
      have hlhs : ∑ x ∈ C, ∑ y ∈ N x, ((N x).card + (N y).card) = 2 * ∑ x ∈ C, (N x).card * (N x).card := by
        have hadd : ∀ x ∈ C, ∑ y ∈ N x, ((N x).card + (N y).card) =
            (∑ _y ∈ N x, (N x).card) + ∑ y ∈ N x, (N y).card := fun x _ =>
          Finset.sum_add_distrib
        rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, hlhs1, hlhs2]; ring
      have hmul : 2 * e * (s + 1) = 2 * (e * (s + 1)) := by ring
      omega
    -- Cauchy–Schwarz in `ℤ`: `2 * s * ∑ d_x^2 - 2 * (∑ d_x)^2 = ∑_{x,y ∈ C} (d_x - d_y)^2 ≥ 0`.
    have hcs_id : (∑ x ∈ C, ∑ y ∈ C, (((N x).card : ℤ) - ((N y).card : ℤ)) ^ 2) =
          2 * (s : ℤ) * (∑ x ∈ C, ((N x).card : ℤ) ^ 2) -
            2 * (∑ x ∈ C, ((N x).card : ℤ)) ^ 2 := by
      have hexp : ∀ x ∈ C, ∑ y ∈ C, (((N x).card : ℤ) - ((N y).card : ℤ)) ^ 2 = (s : ℤ) * ((N x).card : ℤ) ^ 2 -
            2 * ((N x).card : ℤ) * (∑ y ∈ C, ((N y).card : ℤ)) + ∑ y ∈ C, ((N y).card : ℤ) ^ 2 := by
        intro x _
        have h1 : ∀ y : Fin n, (((N x).card : ℤ) - ((N y).card : ℤ)) ^ 2 =
            ((N x).card : ℤ) ^ 2 + ((N y).card : ℤ) ^ 2 -
              2 * ((N x).card : ℤ) * ((N y).card : ℤ) := fun y => by ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl hexp]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      have h2sum : (∑ x ∈ C, 2 * ((N x).card : ℤ)) = 2 * ∑ x ∈ C, ((N x).card : ℤ) :=
        (Finset.mul_sum C (fun x => ((N x).card : ℤ)) 2).symm
      rw [h2sum]
      change (s : ℤ) * (∑ i ∈ C, ((N i).card : ℤ) ^ 2) -
          2 * (∑ i ∈ C, ((N i).card : ℤ)) * (∑ y ∈ C, ((N y).card : ℤ)) +
          (s : ℤ) * (∑ i ∈ C, ((N i).card : ℤ) ^ 2) = _
      ring
    have hcs_nonneg : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, (((N x).card : ℤ) - ((N y).card : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    have hsum_sq_cast : (∑ x ∈ C, ((N x).card : ℤ) ^ 2) = ((∑ x ∈ C, (N x).card * (N x).card : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun x _ => by ring
    have hcs_nat : (2 * e) * (2 * e) ≤ s * ∑ x ∈ C, (N x).card * (N x).card := by
      have hhandZ : (∑ x ∈ C, ((N x).card : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hhand
      have hZ : (2 * (e : ℤ)) ^ 2 ≤ (s : ℤ) * ((∑ x ∈ C, (N x).card * (N x).card : ℕ) : ℤ) := by
        rw [← hsum_sq_cast, ← hhandZ]; linarith
      exact_mod_cast (by nlinarith : (2 * (e : ℤ)) * (2 * (e : ℤ)) ≤
        (s : ℤ) * ((∑ x ∈ C, (N x).card * (N x).card : ℕ) : ℤ))
    have h4e_le : 4 * e ≤ s * (s + 1) := by
      by_cases he0 : e = 0
      · rw [he0]; omega
      · have hprod : 4 * e * e ≤ s * (s + 1) * e := by
          calc 4 * e * e = (2 * e) * (2 * e) := by ring
            _ ≤ s * ∑ x ∈ C, (N x).card * (N x).card := hcs_nat
            _ ≤ s * (e * (s + 1)) := Nat.mul_le_mul_left s hsum_deg_sq
            _ = s * (s + 1) * e := by ring
        exact Nat.le_of_mul_le_mul_right hprod (Nat.pos_of_ne_zero he0)
    -- Show equality `4 * e = s * (s + 1)` is impossible for `s ≥ 4` (forces a diamond).
    have h4e_ne : 4 * e ≠ s * (s + 1) := by
      intro heq
      have he_pos : 0 < e := by nlinarith
      -- Equality in Cauchy–Schwarz forces constant degree `d` on `C`.
      have hsq_eq : s * ∑ x ∈ C, (N x).card * (N x).card = (2 * e) * (2 * e) := by
        have h1 : s * ∑ x ∈ C, (N x).card * (N x).card ≤ s * (e * (s + 1)) := Nat.mul_le_mul_left s hsum_deg_sq
        have h2 : s * (e * (s + 1)) = (2 * e) * (2 * e) := by nlinarith
        omega
      have hcs_zero : ∑ x ∈ C, ∑ y ∈ C, (((N x).card : ℤ) - ((N y).card : ℤ)) ^ 2 = 0 := by
        have hhandZ : (∑ x ∈ C, ((N x).card : ℤ)) = 2 * (e : ℤ) := by exact_mod_cast hhand
        have hsqZ : (s : ℤ) * ((∑ x ∈ C, (N x).card * (N x).card : ℕ) : ℤ) = (2 * (e : ℤ)) ^ 2 := by
          have : (s : ℤ) * ((∑ x ∈ C, (N x).card * (N x).card : ℕ) : ℤ) =
              (2 * (e : ℤ)) * (2 * (e : ℤ)) := by exact_mod_cast hsq_eq
          linarith
        rw [hcs_id, hsum_sq_cast, hhandZ]; linarith
      have hreg : ∀ x ∈ C, ∀ y ∈ C, (N x).card = (N y).card := by
        intro x hx y hy
        have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg (((N a).card : ℤ) - ((N b).card : ℤ))).mp hcs_zero
        have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          sq_nonneg (((N x).card : ℤ) - ((N b).card : ℤ))).mp (houter x hx)
        have hzero := hinner y hy; have hdiff : ((N x).card : ℤ) - ((N y).card : ℤ) = 0 := sq_eq_zero_iff.mp hzero
        omega
      obtain ⟨v, hv⟩ := hne
      let d := (N v).card
      have hdeg_all : ∀ x ∈ C, (N x).card = d := fun x hx => hreg x hx v hv
      have hsd : s * d = 2 * e := by
        have h1 : ∑ x ∈ C, (N x).card = ∑ _x ∈ C, d := Finset.sum_congr rfl fun x hx => hdeg_all x hx
        rw [Finset.sum_const, smul_eq_mul, hhand] at h1; change s * d = 2 * e; exact h1.symm
      have h2d : 2 * d = s + 1 := by nlinarith
      have hd3 : 3 ≤ d := by omega
      -- Every edge `(x, y)` in `C` has `N x ∪ N y = C` and `|N x ∩ N y| = 1`.
      have hedge_tight : ∀ x ∈ C, ∀ y ∈ C, G.adj x y = true → N x ∪ N y = C ∧ (N x ∩ N y).card = 1 := by
        intro x hx y hy hadj
        have hinter_le : (N x ∩ N y).card ≤ 1 := by
          rw [Finset.card_le_one]; intro u hu w hw; exact hDF x y u w hadj
            (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
        have hsub : N x ∪ N y ⊆ C := by
          intro z hz
          rcases Finset.mem_union.mp hz with h | h
          · exact (Finset.mem_filter.mp h).1
          · exact (Finset.mem_filter.mp h).1
        have hunion_le : (N x ∪ N y).card ≤ s := Finset.card_le_card hsub
        have hcard := Finset.card_union_add_card_inter (N x) (N y); have hdx := hdeg_all x hx
        have hdy := hdeg_all y hy
        have hunion_eq : (N x ∪ N y).card = s := by omega
        exact ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega⟩
      -- Pick `a ∈ N v` and `b ∈ N v ∩ N a`; outside `{v} ∪ N v` there is `w` adjacent to `a, b`.
      have hNv_ne : (N v).Nonempty := Finset.card_pos.mp (by omega); obtain ⟨a, ha_mem⟩ := hNv_ne
      have haC : a ∈ C := (Finset.mem_filter.mp ha_mem).1
      have hva : G.adj v a = true := (Finset.mem_filter.mp ha_mem).2; have htight_va := hedge_tight v hv a haC hva
      obtain ⟨b, hb_inter⟩ := Finset.card_pos.mp (by omega : 0 < (N v ∩ N a).card)
      have hb_Nv : b ∈ N v := (Finset.mem_inter.mp hb_inter).1
      have hb_Na : b ∈ N a := (Finset.mem_inter.mp hb_inter).2; have hbC : b ∈ C := (Finset.mem_filter.mp hb_Nv).1
      have hvb : G.adj v b = true := (Finset.mem_filter.mp hb_Nv).2
      have hab : G.adj a b = true := (Finset.mem_filter.mp hb_Na).2; have htight_vb := hedge_tight v hv b hbC hvb
      let W : Finset (Fin n) := C \ (insert v (N v))
      have hv_not_Nv : v ∉ N v := by
        intro hmem; have := (Finset.mem_filter.mp hmem).2
        rw [G.irrefl v] at this; cases this
      have hsub_ins : insert v (N v) ⊆ C := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | h
        · exact hv
        · exact (Finset.mem_filter.mp h).1
      have hW_card : W.card = s - (d + 1) := by
        rw [Finset.card_sdiff_of_subset hsub_ins, Finset.card_insert_of_notMem hv_not_Nv]
      obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card); have hwC : w ∈ C := (Finset.mem_sdiff.mp hwW).1
      have hw_not_ins : w ∉ insert v (N v) := (Finset.mem_sdiff.mp hwW).2
      have hw_ne_v : w ≠ v := fun h => hw_not_ins (Finset.mem_insert.mpr (Or.inl h))
      have hw_not_Nv : w ∉ N v := fun h => hw_not_ins (Finset.mem_insert.mpr (Or.inr h))
      have hw_Na : w ∈ N a := by
        have : w ∈ N v ∪ N a := by rw [htight_va.1]; exact hwC
        exact (Finset.mem_union.mp this).resolve_left hw_not_Nv
      have hw_Nb : w ∈ N b := by
        have : w ∈ N v ∪ N b := by rw [htight_vb.1]; exact hwC
        exact (Finset.mem_union.mp this).resolve_left hw_not_Nv
      have haw : G.adj a w = true := (Finset.mem_filter.mp hw_Na).2
      have hbw : G.adj b w = true := (Finset.mem_filter.mp hw_Nb).2
      have hav : G.adj a v = true := by rw [G.symm]; exact hva
      have hbv : G.adj b v = true := by rw [G.symm]; exact hvb
      exact hw_ne_v (hDF a b w v hab haw hbw hav hbv)
    exact ⟨h4e_le, ⟨fun h => absurd h h4e_ne, fun ⟨h3, _⟩ => by omega⟩⟩

/-- **Diamond-Free Cluster Editing `↔` Triangle Partition (`diamondFree_clusterEdit_iff_trianglePart`):**
For every diamond-free simple graph `G` on `n` vertices and every equivalence relation `eqv`,
`graphEdgeCount G ≤ clusterEditCost G eqv + n`, with equality iff `eqv` partitions `Fin n` into
vertex-disjoint triangles (`K_3`). -/
theorem diamondFree_clusterEdit_iff_trianglePart {n : ℕ} (G : SimpleGraphSpec n)
    (hDF : IsDiamondFree G) :
    (∀ eqv : Fin n → Fin n → Bool, IsBoolEquiv eqv → graphEdgeCount G ≤ clusterEditCost G eqv + n) ∧
    (∀ eqv : Fin n → Fin n → Bool, IsBoolEquiv eqv → (clusterEditCost G eqv + n = graphEdgeCount G ↔
        ∀ x : Fin n,
          (Finset.univ.filter fun y => eqv x y = true).card = 3 ∧
          inducedEdges G (Finset.univ.filter fun y => eqv x y = true) = 3)) := by
  -- Express `2 * (clusterEditCost G eqv + n - graphEdgeCount G)` as a sum over classes.
  have hcls_id : ∀ eqv : Fin n → Fin n → Bool, IsBoolEquiv eqv → 2 * (clusterEditCost G eqv + n) +
        ∑ C ∈ Finset.univ.image (fun x : Fin n => Finset.univ.filter fun y => eqv x y = true),
          4 * inducedEdges G C =
        2 * graphEdgeCount G +
        ∑ C ∈ Finset.univ.image (fun x : Fin n => Finset.univ.filter fun y => eqv x y = true),
          C.card * (C.card + 1) ∧
      (∀ C ∈ Finset.univ.image (fun x : Fin n => Finset.univ.filter fun y => eqv x y = true), C.Nonempty) := by
    intro eqv heqv
    let cls (x : Fin n) : Finset (Fin n) := Finset.univ.filter fun y => eqv x y = true
    let classes : Finset (Finset (Fin n)) := Finset.univ.image cls
    have hmem_self : ∀ x : Fin n, x ∈ cls x := fun x => by simp [cls, heqv.1 x]
    have hcls_ne : ∀ C ∈ classes, C.Nonempty := by
      intro C hC; rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩; exact ⟨x, hmem_self x⟩
    have hcls_eq : ∀ x y : Fin n, eqv x y = true → cls x = cls y := by
      intro x y hxy; ext z; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hxz => heqv.2.2 y x z (by rw [heqv.2.1]; exact hxy) hxz, fun hyz => heqv.2.2 x y z hxy hyz⟩
    have hcls_disj : Set.PairwiseDisjoint (classes : Set (Finset (Fin n))) id := by
      intro C₁ hC₁ C₂ hC₂ hne; rw [Function.onFun, id, id, Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
      have h1 : eqv x₁ z = true := (Finset.mem_filter.mp hz1).2
      have h2 : eqv x₂ z = true := (Finset.mem_filter.mp hz2).2
      have h12 : eqv x₁ x₂ = true := heqv.2.2 x₁ z x₂ h1 (by rw [heqv.2.1]; exact h2); exact hne (hcls_eq x₁ x₂ h12)
    have hbiUnion : classes.biUnion id = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
      exact ⟨cls x, Finset.mem_image_of_mem cls (Finset.mem_univ x), hmem_self x⟩
    have hsum_card : ∑ C ∈ classes, C.card = n := by
      have h := Finset.card_biUnion (s := classes) (t := id) hcls_disj
      rw [hbiUnion, Finset.card_univ, Fintype.card_fin] at h
      simpa using h.symm
    have hsum_f : ∀ f : Fin n → Fin n → ℕ,
        ∑ C ∈ classes, ∑ x ∈ C, ∑ y ∈ C.filter (fun y => x < y), f x y =
          ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
            if eqv x y = true then f x y else 0 := by
      intro f
      have hstep : ∀ C ∈ classes, ∀ x ∈ C,
          C.filter (fun y => x < y) = Finset.univ.filter (fun y => x < y ∧ eqv x y = true) := by
        intro C hC x hx
        rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
        have hax : eqv a x = true := (Finset.mem_filter.mp hx).2; have hca : cls a = cls x := hcls_eq a x hax
        rw [hca]; ext y; simp [cls, and_comm]
      have h1 : ∑ C ∈ classes, ∑ x ∈ C, ∑ y ∈ C.filter (fun y => x < y), f x y = ∑ C ∈ classes, ∑ x ∈ C,
            ∑ y ∈ Finset.univ.filter (fun y => x < y ∧ eqv x y = true), f x y := by
        refine Finset.sum_congr rfl fun C hC => Finset.sum_congr rfl fun x hx => ?_
        rw [hstep C hC x hx]
      have hbu := (Finset.sum_biUnion (s := classes) (t := id)
        (f := fun x => ∑ y ∈ Finset.univ.filter (fun y => x < y ∧ eqv x y = true), f x y)
        hcls_disj).symm
      simp only [id, hbiUnion] at hbu; rw [h1, hbu]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.filter_filter]
    have hsum_pairs :
        ∑ C ∈ classes, subsetPairCount C = ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
            if eqv x y = true then 1 else 0 := hsum_f (fun _ _ => 1)
    have hsum_ind :
        ∑ C ∈ classes, inducedEdges G C = ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
            if eqv x y = true then (if G.adj x y then 1 else 0) else 0 :=
      hsum_f (fun x y => if G.adj x y then 1 else 0)
    have hptwise : clusterEditCost G eqv + 2 * ∑ C ∈ classes, inducedEdges G C =
          graphEdgeCount G + ∑ C ∈ classes, subsetPairCount C := by
      rw [hsum_pairs, hsum_ind]; unfold clusterEditCost graphEdgeCount
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases G.adj x y <;> cases eqv x y <;> simp
    have h2pairs : ∑ C ∈ classes, 2 * subsetPairCount C + 2 * ∑ C ∈ classes, C.card =
        ∑ C ∈ classes, C.card * (C.card + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hpos : 1 ≤ C.card := Finset.one_le_card.mpr (hcls_ne C hC); have hp := two_mul_subsetPairCount C
      have hcard_id : C.card * (C.card - 1) + 2 * C.card = C.card * (C.card + 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos; rw [hk]; simp only [Nat.add_sub_cancel]; ring
      omega
    have h4ind : ∑ C ∈ classes, 4 * inducedEdges G C = 4 * ∑ C ∈ classes, inducedEdges G C :=
      (Finset.mul_sum _ _ _).symm
    have h2p : ∑ C ∈ classes, 2 * subsetPairCount C = 2 * ∑ C ∈ classes, subsetPairCount C :=
      (Finset.mul_sum _ _ _).symm
    rw [hsum_card] at h2pairs
    refine ⟨?_, hcls_ne⟩
    change 2 * (clusterEditCost G eqv + n) + ∑ C ∈ classes, 4 * inducedEdges G C =
      2 * graphEdgeCount G + ∑ C ∈ classes, C.card * (C.card + 1)
    omega
  constructor
  · intro eqv heqv; obtain ⟨hid, hne⟩ := hcls_id eqv heqv; have hsum_le :
        ∑ C ∈ Finset.univ.image (fun x : Fin n => Finset.univ.filter fun y => eqv x y = true),
          4 * inducedEdges G C ≤
        ∑ C ∈ Finset.univ.image (fun x : Fin n => Finset.univ.filter fun y => eqv x y = true),
          C.card * (C.card + 1) :=
      Finset.sum_le_sum fun C hC => (diamondFree_cluster_bound G hDF C (hne C hC)).1
    omega
  · intro eqv heqv; obtain ⟨hid, hne⟩ := hcls_id eqv heqv
    let cls (x : Fin n) : Finset (Fin n) := Finset.univ.filter fun y => eqv x y = true
    let classes : Finset (Finset (Fin n)) := Finset.univ.image cls
    have hid' : 2 * (clusterEditCost G eqv + n) + ∑ C ∈ classes, 4 * inducedEdges G C =
        2 * graphEdgeCount G + ∑ C ∈ classes, C.card * (C.card + 1) := hid
    have hle_each : ∀ C ∈ classes, 4 * inducedEdges G C ≤ C.card * (C.card + 1) :=
      fun C hC => (diamondFree_cluster_bound G hDF C (hne C hC)).1
    constructor
    · intro heq
      have hsum_eq : ∑ C ∈ classes, 4 * inducedEdges G C = ∑ C ∈ classes, C.card * (C.card + 1) := by omega
      have hall_eq : ∀ C ∈ classes, 4 * inducedEdges G C = C.card * (C.card + 1) := by
        intro C hC
        by_contra hneq
        have hlt : 4 * inducedEdges G C < C.card * (C.card + 1) := lt_of_le_of_ne (hle_each C hC) hneq
        have hlt_sum : ∑ D ∈ classes, 4 * inducedEdges G D < ∑ D ∈ classes, D.card * (D.card + 1) :=
          Finset.sum_lt_sum hle_each ⟨C, hC, hlt⟩
        omega
      intro x
      exact (diamondFree_cluster_bound G hDF (cls x) (hne (cls x)
        (Finset.mem_image_of_mem cls (Finset.mem_univ x)))).2.mp
        (hall_eq (cls x) (Finset.mem_image_of_mem cls (Finset.mem_univ x)))
    · intro hall
      have hsum_eq : ∑ C ∈ classes, 4 * inducedEdges G C = ∑ C ∈ classes, C.card * (C.card + 1) := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
        exact (diamondFree_cluster_bound G hDF (cls x) (hne (cls x) hC)).2.mpr (hall x)
      omega

/-! ### 12-Vertex `3DM → Diamond-Free Partition into Triangles` Gadget -/

/-- Fixed `12`-vertex local gadget adjacency (`0..8` private vertices `a_0,b_0,a_1,b_1,a_2,b_2,c_0,c_1,c_2`,
`9 = w`, `10 = x`, `11 = y`), formed from `7` edge-disjoint triangles (`4` outer+center, `3` inner). -/
def gadget12Adj (u v : Fin 12) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) || (a == 0 && b == 9) || (a == 1 && b == 9) ||
  (a == 2 && b == 3) || (a == 2 && b == 10) || (a == 3 && b == 10) ||
  (a == 4 && b == 5) || (a == 4 && b == 11) || (a == 5 && b == 11) ||
  (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 6 && b == 8) ||
  (a == 1 && b == 2) || (a == 1 && b == 6) || (a == 2 && b == 6) ||
  (a == 3 && b == 4) || (a == 3 && b == 7) || (a == 4 && b == 7) ||
  (a == 0 && b == 5) || (a == 5 && b == 8) || (a == 0 && b == 8)

private def gadget12PropsCheck : Bool :=
  (List.finRange 12).all (fun u => !gadget12Adj u u) &&
  (List.finRange 12).all (fun u => (List.finRange 12).all fun v =>
    gadget12Adj u v == gadget12Adj v u) &&
  (List.finRange 12).all (fun u => (List.finRange 12).all fun v =>
    !gadget12Adj u v || (List.finRange 12).all fun a =>
      !(gadget12Adj u a && gadget12Adj v a) || (List.finRange 12).all fun b =>
        !(gadget12Adj u b && gadget12Adj v b) || (a == b)) &&
  (List.finRange 12).all (fun u => (List.finRange 12).all fun v =>
    decide (u.val < 9) || decide (v.val < 9) || !gadget12Adj u v) &&
  (List.finRange 12).all (fun u => (List.finRange 12).all fun v =>
    !decide (u < v) || (List.finRange 12).all fun w =>
      !decide (v < w) || !(gadget12Adj u v && gadget12Adj u w && gadget12Adj v w) ||
      ((u == 0 && v == 1 && w == 9) || (u == 2 && v == 3 && w == 10) ||
       (u == 4 && v == 5 && w == 11) || (u == 6 && v == 7 && w == 8) ||
       (u == 1 && v == 2 && w == 6) || (u == 3 && v == 4 && w == 7) ||
       (u == 0 && v == 5 && w == 8)))

private theorem gadget12PropsCheck_true : gadget12PropsCheck = true := by decide

private theorem gadget12Adj_props :
    (∀ u : Fin 12, gadget12Adj u u = false) ∧ (∀ u v : Fin 12, gadget12Adj u v = gadget12Adj v u) ∧
    (∀ u v a b : Fin 12, gadget12Adj u v = true → gadget12Adj u a = true → gadget12Adj v a = true →
      gadget12Adj u b = true → gadget12Adj v b = true → a = b) ∧
    (∀ u v : Fin 12, 9 ≤ u.val → 9 ≤ v.val → gadget12Adj u v = false) ∧ (∀ u v w : Fin 12, u < v → v < w →
      gadget12Adj u v = true → gadget12Adj u w = true → gadget12Adj v w = true →
      (u = 0 ∧ v = 1 ∧ w = 9) ∨ (u = 2 ∧ v = 3 ∧ w = 10) ∨ (u = 4 ∧ v = 5 ∧ w = 11) ∨
      (u = 6 ∧ v = 7 ∧ w = 8) ∨ (u = 1 ∧ v = 2 ∧ w = 6) ∨ (u = 3 ∧ v = 4 ∧ w = 7) ∨ (u = 0 ∧ v = 5 ∧ w = 8)) := by
  have h := gadget12PropsCheck_true; unfold gadget12PropsCheck at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, ?_, ?_, ?_⟩
  · intro u v a b huv hua hva hub hvb
    rcases h.1.1.2 u v with hfalse | h2
    · rw [huv] at hfalse; cases hfalse
    · rcases h2 a with hfalse | h3
      · rw [hua] at hfalse; simp [hva] at hfalse
      · rcases h3 b with hfalse | heq
        · simp [hub, hvb] at hfalse
        · exact heq
  · intro u v hu hv; rcases h.1.2 u v with (h1 | h2) | h3
    · omega
    · omega
    · exact h3
  · intro u v w huv hvw hab hac hbc
    rcases h.2 u v with h1 | h2
    · exact absurd huv (by simpa using h1)
    · rcases h2 w with (h3 | h4) | h5
      · exact absurd hvw (by simpa using h3)
      · exfalso; simp [hab, hac, hbc] at h4
      · simp only [and_assoc, or_assoc] at h5; exact h5

private theorem gadget12Adj_edgeCount :
    (∑ u : Fin 12, ∑ v ∈ Finset.univ.filter (fun v : Fin 12 => u < v), if gadget12Adj u v then 1 else 0) = 21 := by
  decide

/-- Vertex count `3 * m + 9 * T` of the diamond-free `3DM` triangle-partition gadget graph. -/
def threeDMGraphVerts (inst : ThreeDMInst) : ℕ := 3 * inst.m + 9 * inst.triples.length

/-- Local-to-global vertex map for triple `j : Fin inst.triples.length`: `0..8` map to the `9`
private vertices of triple `j`, and `9, 10, 11` map to global vertices `w_j, m + x_j, 2m + y_j`. -/
def threeDMLocalVert (inst : ThreeDMInst) (j : Fin inst.triples.length) (k : Fin 12) :
    Fin (threeDMGraphVerts inst) :=
  let t := inst.triples[j.val]
  if hk : k.val < 9 then ⟨3 * inst.m + 9 * j.val + k.val, by unfold threeDMGraphVerts; have := j.isLt; omega⟩
  else if k.val = 9 then ⟨t.1.val, by unfold threeDMGraphVerts; have := t.1.isLt; omega⟩
  else if k.val = 10 then ⟨inst.m + t.2.1.val, by unfold threeDMGraphVerts; have := t.2.1.isLt; omega⟩
  else ⟨2 * inst.m + t.2.2.val, by unfold threeDMGraphVerts; have := t.2.2.isLt; omega⟩

private theorem threeDMLocalVert_val_priv (inst : ThreeDMInst) (j : Fin inst.triples.length) (k : Fin 12)
    (hk : k.val < 9) : (threeDMLocalVert inst j k).val = 3 * inst.m + 9 * j.val + k.val := by
  unfold threeDMLocalVert; simp [hk]

private theorem threeDMLocalVert_val_9 (inst : ThreeDMInst) (j : Fin inst.triples.length) :
    (threeDMLocalVert inst j 9).val = (inst.triples[j.val]).1.val := rfl

private theorem threeDMLocalVert_val_10 (inst : ThreeDMInst) (j : Fin inst.triples.length) :
    (threeDMLocalVert inst j 10).val = inst.m + (inst.triples[j.val]).2.1.val := rfl

private theorem threeDMLocalVert_val_11 (inst : ThreeDMInst) (j : Fin inst.triples.length) :
    (threeDMLocalVert inst j 11).val = 2 * inst.m + (inst.triples[j.val]).2.2.val := rfl

private theorem threeDMLocalVert_injective (inst : ThreeDMInst) (j : Fin inst.triples.length) :
    Function.Injective (threeDMLocalVert inst j) := by
  intro k₁ k₂ h; have hv := congrArg Fin.val h; unfold threeDMLocalVert at hv
  have h1 := (inst.triples[j.val]).1.isLt; have h2 := (inst.triples[j.val]).2.1.isLt
  have h3 := (inst.triples[j.val]).2.2.isLt
  fin_cases k₁ <;> fin_cases k₂ <;> simp at hv ⊢ <;> omega

/-- Adjacency predicate of `threeDMToDiamondFreeGraph inst`. -/
def threeDMGadgetAdj (inst : ThreeDMInst)
    (u v : Fin (threeDMGraphVerts inst)) : Bool :=
  let gm := 3 * inst.m
  if hu : gm ≤ u.val then
    let j : Fin inst.triples.length := ⟨(u.val - gm) / 9, by
      have := u.isLt; unfold threeDMGraphVerts at this; omega⟩
    let ru : Fin 12 := ⟨(u.val - gm) % 9, by omega⟩
    if hv : gm ≤ v.val then
      if (u.val - gm) / 9 == (v.val - gm) / 9 then
        gadget12Adj ru ⟨(v.val - gm) % 9, by omega⟩
      else false
    else
      let t := inst.triples[j.val]
      if v.val == t.1.val then gadget12Adj ru 9
      else if v.val == inst.m + t.2.1.val then gadget12Adj ru 10
      else if v.val == 2 * inst.m + t.2.2.val then gadget12Adj ru 11
      else false
  else if hv : gm ≤ v.val then
    let j : Fin inst.triples.length := ⟨(v.val - gm) / 9, by
      have := v.isLt; unfold threeDMGraphVerts at this; omega⟩
    let rv : Fin 12 := ⟨(v.val - gm) % 9, by omega⟩
    let t := inst.triples[j.val]
    if u.val == t.1.val then gadget12Adj 9 rv
    else if u.val == inst.m + t.2.1.val then gadget12Adj 10 rv
    else if u.val == 2 * inst.m + t.2.2.val then gadget12Adj 11 rv
    else false
  else false

/-- Diamond-free `3DM` triangle-partition reduction graph on `3 * m + 9 * T` vertices. -/
def threeDMToDiamondFreeGraph (inst : ThreeDMInst) :
    SimpleGraphSpec (threeDMGraphVerts inst) where
  adj := threeDMGadgetAdj inst
  symm u v := by
    unfold threeDMGadgetAdj
    by_cases hu : 3 * inst.m ≤ u.val <;> by_cases hv : 3 * inst.m ≤ v.val
    · simp only [hu, hv, ↓reduceDIte]
      by_cases hj : (u.val - 3 * inst.m) / 9 = (v.val - 3 * inst.m) / 9
      · rw [beq_iff_eq.mpr hj, beq_iff_eq.mpr hj.symm]; simp only [↓reduceIte]; exact gadget12Adj_props.2.1 _ _
      · rw [beq_eq_false_iff_ne.mpr hj, beq_eq_false_iff_ne.mpr (Ne.symm hj)]
        simp
    · simp only [hu, hv, ↓reduceDIte]
      have hju : (u.val - 3 * inst.m) / 9 < inst.triples.length := by
        have := u.isLt; unfold threeDMGraphVerts at this; omega
      let t := inst.triples[(u.val - 3 * inst.m) / 9]'hju
      change (if v.val == t.1.val then gadget12Adj _ 9
        else if v.val == inst.m + t.2.1.val then gadget12Adj _ 10
        else if v.val == 2 * inst.m + t.2.2.val then gadget12Adj _ 11
        else false) = (if v.val == t.1.val then gadget12Adj 9 _
        else if v.val == inst.m + t.2.1.val then gadget12Adj 10 _
        else if v.val == 2 * inst.m + t.2.2.val then gadget12Adj 11 _
        else false)
      cases h1 : (v.val == t.1.val)
      · cases h2 : (v.val == inst.m + t.2.1.val)
        · cases h3 : (v.val == 2 * inst.m + t.2.2.val)
          · rfl
          · exact gadget12Adj_props.2.1 _ _
        · exact gadget12Adj_props.2.1 _ _
      · exact gadget12Adj_props.2.1 _ _
    · simp only [hu, hv, ↓reduceDIte]
      have hjv : (v.val - 3 * inst.m) / 9 < inst.triples.length := by
        have := v.isLt; unfold threeDMGraphVerts at this; omega
      let t := inst.triples[(v.val - 3 * inst.m) / 9]'hjv
      change (if u.val == t.1.val then gadget12Adj 9 _
        else if u.val == inst.m + t.2.1.val then gadget12Adj 10 _
        else if u.val == 2 * inst.m + t.2.2.val then gadget12Adj 11 _
        else false) = (if u.val == t.1.val then gadget12Adj _ 9
        else if u.val == inst.m + t.2.1.val then gadget12Adj _ 10
        else if u.val == 2 * inst.m + t.2.2.val then gadget12Adj _ 11
        else false)
      cases h1 : (u.val == t.1.val)
      · cases h2 : (u.val == inst.m + t.2.1.val)
        · cases h3 : (u.val == 2 * inst.m + t.2.2.val)
          · rfl
          · exact gadget12Adj_props.2.1 _ _
        · exact gadget12Adj_props.2.1 _ _
      · exact gadget12Adj_props.2.1 _ _
    · simp [hu, hv]
  irrefl u := by
    unfold threeDMGadgetAdj
    by_cases hu : 3 * inst.m ≤ u.val
    · simp only [hu, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]; exact gadget12Adj_props.1 _
    · simp [hu]

private theorem threeDMGadget_adj_iff (inst : ThreeDMInst)
    (u v : Fin (threeDMGraphVerts inst)) :
    (threeDMToDiamondFreeGraph inst).adj u v = true ↔ ∃ (j : Fin inst.triples.length) (a b : Fin 12),
        threeDMLocalVert inst j a = u ∧ threeDMLocalVert inst j b = v ∧ gadget12Adj a b = true := by
  change threeDMGadgetAdj inst u v = true ↔ _
  constructor
  · intro hadj; unfold threeDMGadgetAdj at hadj
    by_cases hu : 3 * inst.m ≤ u.val
    · simp only [hu, ↓reduceDIte] at hadj
      let j : Fin inst.triples.length := ⟨(u.val - 3 * inst.m) / 9, by
        have := u.isLt; unfold threeDMGraphVerts at this; omega⟩
      let ru : Fin 12 := ⟨(u.val - 3 * inst.m) % 9, by omega⟩
      have hu_eq : threeDMLocalVert inst j ru = u := by
        apply Fin.ext; unfold threeDMLocalVert; have hr : ru.val < 9 := Nat.mod_lt _ (by omega)
        simp only [hr, ↓reduceDIte]; dsimp only [j, ru]; omega
      by_cases hv : 3 * inst.m ≤ v.val
      · simp only [hv, ↓reduceDIte] at hadj
        by_cases hj : ((u.val - 3 * inst.m) / 9 == (v.val - 3 * inst.m) / 9) = true
        · simp only [hj, ↓reduceIte] at hadj
          have hjeq : (u.val - 3 * inst.m) / 9 = (v.val - 3 * inst.m) / 9 := beq_iff_eq.mp hj
          let rv : Fin 12 := ⟨(v.val - 3 * inst.m) % 9, by omega⟩
          have hv_eq : threeDMLocalVert inst j rv = v := by
            apply Fin.ext; unfold threeDMLocalVert; have hr : rv.val < 9 := Nat.mod_lt _ (by omega)
            simp only [hr, ↓reduceDIte]; dsimp only [j, rv]; omega
          exact ⟨j, ru, rv, hu_eq, hv_eq, hadj⟩
        · simp [hj] at hadj
      · simp only [hv, ↓reduceDIte] at hadj
        split_ifs at hadj with h9 h10 h11
        · refine ⟨j, ru, 9, hu_eq, ?_, hadj⟩
          apply Fin.ext; rw [threeDMLocalVert_val_9]; exact (beq_iff_eq.mp h9).symm
        · refine ⟨j, ru, 10, hu_eq, ?_, hadj⟩
          apply Fin.ext; rw [threeDMLocalVert_val_10]; exact (beq_iff_eq.mp h10).symm
        · refine ⟨j, ru, 11, hu_eq, ?_, hadj⟩
          apply Fin.ext; rw [threeDMLocalVert_val_11]; exact (beq_iff_eq.mp h11).symm
    · simp only [hu, ↓reduceDIte] at hadj
      by_cases hv : 3 * inst.m ≤ v.val
      · simp only [hv, ↓reduceDIte] at hadj
        let j : Fin inst.triples.length := ⟨(v.val - 3 * inst.m) / 9, by
          have := v.isLt; unfold threeDMGraphVerts at this; omega⟩
        let rv : Fin 12 := ⟨(v.val - 3 * inst.m) % 9, by omega⟩
        have hv_eq : threeDMLocalVert inst j rv = v := by
          apply Fin.ext; unfold threeDMLocalVert; have hr : rv.val < 9 := Nat.mod_lt _ (by omega)
          simp only [hr, ↓reduceDIte]; dsimp only [j, rv]; omega
        split_ifs at hadj with h9 h10 h11
        · refine ⟨j, 9, rv, ?_, hv_eq, hadj⟩
          apply Fin.ext; rw [threeDMLocalVert_val_9]; exact (beq_iff_eq.mp h9).symm
        · refine ⟨j, 10, rv, ?_, hv_eq, hadj⟩
          apply Fin.ext; rw [threeDMLocalVert_val_10]; exact (beq_iff_eq.mp h10).symm
        · refine ⟨j, 11, rv, ?_, hv_eq, hadj⟩
          apply Fin.ext; rw [threeDMLocalVert_val_11]; exact (beq_iff_eq.mp h11).symm
      · simp [hv] at hadj
  · rintro ⟨j, a, b, rfl, rfl, hab⟩
    have hpriv_glob : ∀ (a b : Fin 12), a.val < 9 → ¬ b.val < 9 → gadget12Adj a b = true →
        threeDMGadgetAdj inst (threeDMLocalVert inst j a) (threeDMLocalVert inst j b) = true := by
      intro a b ha hb hab; unfold threeDMGadgetAdj; have hva := threeDMLocalVert_val_priv inst j a ha
      have hu : 3 * inst.m ≤ (threeDMLocalVert inst j a).val := by omega
      have hdiv_a : ((threeDMLocalVert inst j a).val - 3 * inst.m) / 9 = j.val := by omega
      have hmod_a : (⟨((threeDMLocalVert inst j a).val - 3 * inst.m) % 9, by omega⟩ : Fin 12) = a :=
        Fin.ext (by dsimp only; omega)
      have hb_cases : b = 9 ∨ b = 10 ∨ b = 11 := by have := b.isLt; fin_cases b <;> simp at hb ⊢
      rcases hb_cases with rfl | rfl | rfl
      · have hvb := threeDMLocalVert_val_9 inst j; have hv : ¬ 3 * inst.m ≤ (inst.triples[j.val]).1.val := by omega
        simp only [hu, ↓reduceDIte, hdiv_a, hmod_a, hvb, hv, beq_self_eq_true, ↓reduceIte]; exact hab
      · have hvb := threeDMLocalVert_val_10 inst j
        have hv : ¬ 3 * inst.m ≤ inst.m + (inst.triples[j.val]).2.1.val := by omega
        have hne9 : (inst.m + (inst.triples[j.val]).2.1.val == (inst.triples[j.val]).1.val) = false :=
          beq_eq_false_iff_ne.mpr (by omega)
        simp only [hu, ↓reduceDIte, hdiv_a, hmod_a, hvb, hv, hne9, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte]; exact hab
      · have hvb := threeDMLocalVert_val_11 inst j
        have hv : ¬ 3 * inst.m ≤ 2 * inst.m + (inst.triples[j.val]).2.2.val := by omega
        have hne9 : (2 * inst.m + (inst.triples[j.val]).2.2.val == (inst.triples[j.val]).1.val) = false :=
          beq_eq_false_iff_ne.mpr (by omega)
        have hne10 : (2 * inst.m + (inst.triples[j.val]).2.2.val ==
            inst.m + (inst.triples[j.val]).2.1.val) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hu, ↓reduceDIte, hdiv_a, hmod_a, hvb, hv, hne9, hne10, Bool.false_eq_true,
          beq_self_eq_true, ↓reduceIte]; exact hab
    by_cases ha : a.val < 9 <;> by_cases hb : b.val < 9
    · unfold threeDMGadgetAdj
      have hva := threeDMLocalVert_val_priv inst j a ha; have hvb := threeDMLocalVert_val_priv inst j b hb
      have hu : 3 * inst.m ≤ (threeDMLocalVert inst j a).val := by omega
      have hv : 3 * inst.m ≤ (threeDMLocalVert inst j b).val := by omega
      have hdiv_a : ((threeDMLocalVert inst j a).val - 3 * inst.m) / 9 = j.val := by omega
      have hdiv_b : ((threeDMLocalVert inst j b).val - 3 * inst.m) / 9 = j.val := by omega
      have hmod_a : (⟨((threeDMLocalVert inst j a).val - 3 * inst.m) % 9, by omega⟩ : Fin 12) = a :=
        Fin.ext (by dsimp only; omega)
      have hmod_b : (⟨((threeDMLocalVert inst j b).val - 3 * inst.m) % 9, by omega⟩ : Fin 12) = b :=
        Fin.ext (by dsimp only; omega)
      simp only [hu, hv, ↓reduceDIte, hdiv_a, hdiv_b, beq_self_eq_true, ↓reduceIte, hmod_a, hmod_b]; exact hab
    · exact hpriv_glob a b ha hb hab
    · have hsym := (threeDMToDiamondFreeGraph inst).symm (threeDMLocalVert inst j a) (threeDMLocalVert inst j b)
      change threeDMGadgetAdj inst _ _ = threeDMGadgetAdj inst _ _ at hsym
      rw [hsym]; exact hpriv_glob b a hb ha (by rw [gadget12Adj_props.2.1]; exact hab)
    · exfalso; have := gadget12Adj_props.2.2.2.1 a b (by omega) (by omega); rw [this] at hab; cases hab

private theorem threeDMLocalVert_priv_unique (inst : ThreeDMInst)
    {j₁ j₂ : Fin inst.triples.length} {k₁ k₂ : Fin 12}
    (hk₁ : k₁.val < 9) (heq : threeDMLocalVert inst j₁ k₁ = threeDMLocalVert inst j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hv := congrArg Fin.val heq; unfold threeDMLocalVert at hv; simp only [hk₁, ↓reduceDIte] at hv
  have h1 := (inst.triples[j₂.val]).1.isLt; have h2 := (inst.triples[j₂.val]).2.1.isLt
  have h3 := (inst.triples[j₂.val]).2.2.isLt
  by_cases hk₂ : k₂.val < 9
  · simp only [hk₂, ↓reduceDIte] at hv; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · simp only [hk₂, ↓reduceDIte] at hv
    split_ifs at hv <;> simp only at hv <;> omega

private theorem threeDM_common_loc (inst : ThreeDMInst)
    {j : Fin inst.triples.length} {a b : Fin 12} (hab : gadget12Adj a b = true)
    {z : Fin (threeDMGraphVerts inst)}
    (haz : (threeDMToDiamondFreeGraph inst).adj (threeDMLocalVert inst j a) z = true)
    (hbz : (threeDMToDiamondFreeGraph inst).adj (threeDMLocalVert inst j b) z = true) :
    ∃ c : Fin 12, threeDMLocalVert inst j c = z ∧ gadget12Adj a c = true ∧ gadget12Adj b c = true := by
  have hleft : ∀ {x y : Fin 12}, x.val < 9 →
      (threeDMToDiamondFreeGraph inst).adj (threeDMLocalVert inst j x) z = true →
      (threeDMToDiamondFreeGraph inst).adj (threeDMLocalVert inst j y) z = true →
      ∃ c : Fin 12, threeDMLocalVert inst j c = z ∧ gadget12Adj x c = true ∧ gadget12Adj y c = true := by
    intro x y hx9 hxz hyz; obtain ⟨j1, x1, c1, hx1, hc1, hxc1⟩ := (threeDMGadget_adj_iff inst _ z).mp hxz
    obtain ⟨j2, y2, c2, hy2, hc2, hyc2⟩ := (threeDMGadget_adj_iff inst _ z).mp hyz
    obtain ⟨hj1, hx_eq⟩ := threeDMLocalVert_priv_unique inst hx9 hx1.symm; subst hj1; subst hx_eq
    by_cases hy9 : y.val < 9
    · obtain ⟨hj2, hy_eq⟩ := threeDMLocalVert_priv_unique inst hy9 hy2.symm
      subst hj2; subst hy_eq; have hc_eq : c1 = c2 := threeDMLocalVert_injective inst j (hc1.trans hc2.symm)
      subst hc_eq; exact ⟨c1, hc1, hxc1, hyc2⟩
    · have hc2_9 : c2.val < 9 := by
        by_contra h
        have := gadget12Adj_props.2.2.2.1 y2 c2 (by
          by_contra hy2_lt; have := threeDMLocalVert_priv_unique inst (by omega : y2.val < 9) hy2; omega) (by omega)
        rw [this] at hyc2; cases hyc2
      obtain ⟨hj12, hc12⟩ := threeDMLocalVert_priv_unique inst hc2_9 (hc2.trans hc1.symm)
      rcases hj12 with rfl; subst hc12
      have hy_eq : y2 = y := threeDMLocalVert_injective inst j2 hy2; subst hy_eq; exact ⟨c2, hc2, hxc1, hyc2⟩
  by_cases ha9 : a.val < 9
  · exact hleft ha9 haz hbz
  · have hb9 : b.val < 9 := by
      by_contra hb; have := gadget12Adj_props.2.2.2.1 a b (by omega) (by omega); rw [this] at hab; cases hab
    obtain ⟨c, hc, hbc, hac⟩ := hleft hb9 hbz haz; exact ⟨c, hc, hac, hbc⟩

private theorem threeDMToDiamondFreeGraph_isDiamondFree (inst : ThreeDMInst) :
    IsDiamondFree (threeDMToDiamondFreeGraph inst) := by
  intro x y u w hxy hxu hyu hxw hyw; obtain ⟨j, a, b, rfl, rfl, hab⟩ := (threeDMGadget_adj_iff inst x y).mp hxy
  obtain ⟨cu, rfl, hau, hbu⟩ := threeDM_common_loc inst hab hxu hyu
  obtain ⟨cw, rfl, haw, hbw⟩ := threeDM_common_loc inst hab hxw hyw
  exact congrArg (threeDMLocalVert inst j) (gadget12Adj_props.2.2.1 a b cu cw hab hau hbu haw hbw)

private theorem threeDMToDiamondFreeGraph_edgeCount (inst : ThreeDMInst) :
    graphEdgeCount (threeDMToDiamondFreeGraph inst) = 21 * inst.triples.length := by
  -- Express `2 * graphEdgeCount` as sum of degrees, grouped by each triple `j : Fin T`.
  have h2e : 2 * graphEdgeCount (threeDMToDiamondFreeGraph inst) = ∑ u : Fin (threeDMGraphVerts inst),
        ∑ v : Fin (threeDMGraphVerts inst),
          if (threeDMToDiamondFreeGraph inst).adj u v then 1 else 0 := by
    have h := two_mul_inducedEdges (threeDMToDiamondFreeGraph inst) Finset.univ; unfold graphEdgeCount
    change 2 * inducedEdges (threeDMToDiamondFreeGraph inst) Finset.univ = _; rw [h]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
  -- Every ordered edge `(u, v)` corresponds to a unique `(j, a, b)` with `gadget12Adj a b = true`.
  have hbij : (∑ u : Fin (threeDMGraphVerts inst), ∑ v : Fin (threeDMGraphVerts inst),
        if (threeDMToDiamondFreeGraph inst).adj u v then 1 else 0) =
      ∑ j : Fin inst.triples.length, ∑ a : Fin 12, ∑ b : Fin 12,
        if gadget12Adj a b then 1 else 0 := by
    let S₁ : Finset (Fin (threeDMGraphVerts inst) × Fin (threeDMGraphVerts inst)) :=
      Finset.univ.filter fun p => (threeDMToDiamondFreeGraph inst).adj p.1 p.2 = true
    let S₂ : Finset (Fin inst.triples.length × Fin 12 × Fin 12) :=
      Finset.univ.filter fun q => gadget12Adj q.2.1 q.2.2 = true
    have hc1 : (∑ u : Fin (threeDMGraphVerts inst), ∑ v : Fin (threeDMGraphVerts inst),
        if (threeDMToDiamondFreeGraph inst).adj u v then 1 else 0) = S₁.card := by
      rw [← Fintype.sum_prod_type', Finset.card_filter]
    have hc2 : (∑ j : Fin inst.triples.length, ∑ a : Fin 12, ∑ b : Fin 12,
        if gadget12Adj a b then 1 else 0) = S₂.card := by
      rw [Finset.card_filter]; symm; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => by rw [Fintype.sum_prod_type]
    rw [hc1, hc2]; symm
    refine Finset.card_bij (fun q _ => (threeDMLocalVert inst q.1 q.2.1, threeDMLocalVert inst q.1 q.2.2))
      ?_ ?_ ?_
    · intro q hq; have hgad := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (threeDMGadget_adj_iff inst _ _).mpr ⟨q.1, q.2.1, q.2.2, rfl, rfl, hgad⟩⟩
    · intro q₁ hq₁ q₂ hq₂ heq; have h1 := (Finset.mem_filter.mp hq₁).2
      have hp1 : q₁.2.1.val < 9 ∨ q₁.2.2.val < 9 := by
        by_contra h
        have := gadget12Adj_props.2.2.2.1 q₁.2.1 q₁.2.2 (by omega) (by omega)
        rw [this] at h1; cases h1
      have heq1 : threeDMLocalVert inst q₁.1 q₁.2.1 = threeDMLocalVert inst q₂.1 q₂.2.1 := congrArg Prod.fst heq
      have heq2 : threeDMLocalVert inst q₁.1 q₁.2.2 = threeDMLocalVert inst q₂.1 q₂.2.2 := congrArg Prod.snd heq
      rcases hp1 with ha | hb
      · obtain ⟨hj, ha'⟩ := threeDMLocalVert_priv_unique inst ha heq1
        rcases q₁ with ⟨j1, a1, b1⟩; rcases q₂ with ⟨j2, a2, b2⟩
        dsimp only at hj ha' heq2; subst hj; subst ha'; have hb' := threeDMLocalVert_injective inst j1 heq2
        subst hb'; rfl
      · obtain ⟨hj, hb'⟩ := threeDMLocalVert_priv_unique inst hb heq2
        rcases q₁ with ⟨j1, a1, b1⟩; rcases q₂ with ⟨j2, a2, b2⟩
        dsimp only at hj hb' heq1; subst hj; subst hb'; have ha' := threeDMLocalVert_injective inst j1 heq1
        subst ha'; rfl
    · intro p hp
      obtain ⟨j, a, b, ha, hb, hab⟩ := (threeDMGadget_adj_iff inst p.1 p.2).mp (Finset.mem_filter.mp hp).2
      exact ⟨(j, a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext ha hb⟩
  have h12_42 : (∑ a : Fin 12, ∑ b : Fin 12, if gadget12Adj a b then 1 else 0) = 42 := by
    decide
  rw [hbij] at h2e
  simp_rw [h12_42, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2e
  omega

private def gadget12Part (sel : Bool) (k : Fin 12) : Fin 12 × Fin 12 × Fin 12 :=
  if sel then
    if k == 0 || k == 1 || k == 9 then (0, 1, 9)
    else if k == 2 || k == 3 || k == 10 then (2, 3, 10)
    else if k == 4 || k == 5 || k == 11 then (4, 5, 11)
    else (6, 7, 8)
  else
    if k == 1 || k == 2 || k == 6 then (1, 2, 6)
    else if k == 3 || k == 4 || k == 7 then (3, 4, 7)
    else (0, 5, 8)

private def gadget12PartCheck : Bool :=
  [false, true].all fun sel =>
    (List.finRange 12).all fun k =>
      (!sel && !(decide (k.val < 9))) ||
      let t := gadget12Part sel k
      gadget12Adj t.1 t.2.1 && gadget12Adj t.1 t.2.2 && gadget12Adj t.2.1 t.2.2 &&
      (k == t.1 || k == t.2.1 || k == t.2.2) &&
      (gadget12Part sel t.1 == t) && (gadget12Part sel t.2.1 == t) && (gadget12Part sel t.2.2 == t) &&
      (sel || (decide (t.1.val < 9) && decide (t.2.1.val < 9) && decide (t.2.2.val < 9)))

private theorem gadget12PartCheck_true : gadget12PartCheck = true := by decide

private theorem gadget12Part_props (sel : Bool) (k : Fin 12) (h : sel = true ∨ k.val < 9) :
    gadget12Adj (gadget12Part sel k).1 (gadget12Part sel k).2.1 = true ∧
    gadget12Adj (gadget12Part sel k).1 (gadget12Part sel k).2.2 = true ∧
    gadget12Adj (gadget12Part sel k).2.1 (gadget12Part sel k).2.2 = true ∧
    (k = (gadget12Part sel k).1 ∨ k = (gadget12Part sel k).2.1 ∨ k = (gadget12Part sel k).2.2) ∧
    gadget12Part sel (gadget12Part sel k).1 = gadget12Part sel k ∧
    gadget12Part sel (gadget12Part sel k).2.1 = gadget12Part sel k ∧
    gadget12Part sel (gadget12Part sel k).2.2 = gadget12Part sel k ∧ (sel = false → (gadget12Part sel k).1.val < 9 ∧
      (gadget12Part sel k).2.1.val < 9 ∧ (gadget12Part sel k).2.2.val < 9) := by
  have hc := gadget12PartCheck_true; unfold gadget12PartCheck at hc
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq] at hc
  cases sel
  · have h1 := hc false (Or.inl rfl) k
    rcases h1 with ⟨_, hkn⟩ | hok
    · rcases h with hs | hk
      · cases hs
      · exact absurd hk hkn
    · rcases hok with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hmem⟩, hp1⟩, hp2⟩, hp3⟩, hlt⟩
      refine ⟨h1, h2, h3, ?_, hp1, hp2, hp3, ?_⟩
      · rcases hmem with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · intro _
        rcases hlt with hst | ⟨⟨ha, hb⟩, hc⟩
        · cases hst
        · exact ⟨ha, hb, hc⟩
  · have h1 := hc true (Or.inr rfl) k
    rcases h1 with ⟨hsf, _⟩ | hok
    · cases hsf
    · rcases hok with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hmem⟩, hp1⟩, hp2⟩, hp3⟩, _⟩
      refine ⟨h1, h2, h3, ?_, hp1, hp2, hp3, fun hsf => by cases hsf⟩
      rcases hmem with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

private theorem finset_triple_perm {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} ∧ ({b, a, c} : Finset α) = {a, b, c} ∧
    ({b, c, a} : Finset α) = {a, b, c} ∧ ({c, a, b} : Finset α) = {a, b, c} ∧
    ({c, b, a} : Finset α) = {a, b, c} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private theorem threeDM_localTri_K3 (inst : ThreeDMInst) (j : Fin inst.triples.length)
    (a b c : Fin 12) (hab : gadget12Adj a b = true) (hac : gadget12Adj a c = true)
    (hbc : gadget12Adj b c = true) :
    let va := threeDMLocalVert inst j a
    let vb := threeDMLocalVert inst j b
    let vc := threeDMLocalVert inst j c
    ({va, vb, vc} : Finset _).card = 3 ∧ inducedEdges (threeDMToDiamondFreeGraph inst) {va, vb, vc} = 3 := by
  intro va vb vc
  have hne_ab : va ≠ vb := fun h => by
    have := threeDMLocalVert_injective inst j h; subst this
    rw [gadget12Adj_props.1] at hab; cases hab
  have hne_ac : va ≠ vc := fun h => by
    have := threeDMLocalVert_injective inst j h; subst this
    rw [gadget12Adj_props.1] at hac; cases hac
  have hne_bc : vb ≠ vc := fun h => by
    have := threeDMLocalVert_injective inst j h; subst this
    rw [gadget12Adj_props.1] at hbc; cases hbc
  have hcard : ({va, vb, vc} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
  let G := threeDMToDiamondFreeGraph inst
  have hadj_ab : G.adj va vb = true := (threeDMGadget_adj_iff inst _ _).mpr ⟨j, a, b, rfl, rfl, hab⟩
  have hadj_ac : G.adj va vc = true := (threeDMGadget_adj_iff inst _ _).mpr ⟨j, a, c, rfl, rfl, hac⟩
  have hadj_bc : G.adj vb vc = true := (threeDMGadget_adj_iff inst _ _).mpr ⟨j, b, c, rfl, rfl, hbc⟩
  have hdeg : ∀ u v w : Fin (threeDMGraphVerts inst), u ≠ v → u ≠ w → v ≠ w → G.adj u v = true → G.adj u w = true →
      (({u, v, w} : Finset _).filter fun y => G.adj u y = true).card = 2 := by
    intro u v w _ _ hvw huv huw
    have : (({u, v, w} : Finset _).filter fun y => G.adj u y = true) = {v, w} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl | rfl, h⟩; rw [G.irrefl] at h; cases h; exact Or.inl rfl; exact Or.inr rfl,
        by rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), huv⟩; exact ⟨Or.inr (Or.inr rfl), huw⟩⟩
    rw [this, Finset.card_pair hvw]
  have h2e := two_mul_inducedEdges G {va, vb, vc}
  rw [Finset.sum_insert (by simp [hne_ab, hne_ac]),
      Finset.sum_insert (by simp [hne_bc]), Finset.sum_singleton] at h2e
  have hperm := finset_triple_perm va vb vc; have hd1 := hdeg va vb vc hne_ab hne_ac hne_bc hadj_ab hadj_ac
  have hd2 : (({va, vb, vc} : Finset _).filter fun y => G.adj vb y = true).card = 2 := by
    rw [← hperm.2.1]; exact hdeg vb va vc hne_ab.symm hne_bc hne_ac
      (by rw [G.symm]; exact hadj_ab) hadj_bc
  have hd3 : (({va, vb, vc} : Finset _).filter fun y => G.adj vc y = true).card = 2 := by
    rw [← hperm.2.2.2.1]; exact hdeg vc va vb hne_ac.symm hne_bc.symm hne_ab
      (by rw [G.symm]; exact hadj_ac) (by rw [G.symm]; exact hadj_bc)
  dsimp only [G] at h2e hd1 hd2 hd3
  exact ⟨hcard, by omega⟩

private theorem threeDM_cls_canon (inst : ThreeDMInst)
    (eqv : Fin (threeDMGraphVerts inst) → Fin (threeDMGraphVerts inst) → Bool)
    (_heqv : IsBoolEquiv eqv)
    (htri : ∀ u, (Finset.univ.filter fun v => eqv u v = true).card = 3 ∧
      inducedEdges (threeDMToDiamondFreeGraph inst) (Finset.univ.filter fun v => eqv u v = true) = 3)
    (u : Fin (threeDMGraphVerts inst)) :
    ∃ (j : Fin inst.triples.length) (a b c : Fin 12),
      ((a = 0 ∧ b = 1 ∧ c = 9) ∨ (a = 2 ∧ b = 3 ∧ c = 10) ∨ (a = 4 ∧ b = 5 ∧ c = 11) ∨
       (a = 6 ∧ b = 7 ∧ c = 8) ∨ (a = 1 ∧ b = 2 ∧ c = 6) ∨ (a = 3 ∧ b = 4 ∧ c = 7) ∨ (a = 0 ∧ b = 5 ∧ c = 8)) ∧
      (Finset.univ.filter fun v => eqv u v = true) =
        {threeDMLocalVert inst j a, threeDMLocalVert inst j b, threeDMLocalVert inst j c} := by
  let G := threeDMToDiamondFreeGraph inst
  let C := Finset.univ.filter fun v => eqv u v = true
  have hclique : ∀ x y, x ∈ C → y ∈ C → x ≠ y → G.adj x y = true := by
    intro x y hx hy hne; have hc : C.card = 3 := (htri u).1; have he : inducedEdges G C = 3 := (htri u).2
    have h2e := two_mul_inducedEdges G C
    have hle2 : ∀ z ∈ C, (C.filter fun w => G.adj z w = true).card ≤ 2 := by
      intro z hz
      have hsub : C.filter (fun w => G.adj z w = true) ⊆ C.erase z := fun w hw => by
        have hwf := Finset.mem_filter.mp hw; exact Finset.mem_erase.mpr
          ⟨(fun h => by subst h; rw [G.irrefl] at hwf; cases hwf.2), hwf.1⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hz] at this; omega
    have hdeg2 : (C.filter fun w => G.adj x w = true).card = 2 := by
      by_contra hneq
      have hsum_lt : ∑ z ∈ C, (C.filter fun w => G.adj z w = true).card < ∑ _z ∈ C, 2 :=
        Finset.sum_lt_sum hle2 ⟨x, hx, lt_of_le_of_ne (hle2 x hx) hneq⟩
      rw [Finset.sum_const, smul_eq_mul] at hsum_lt; omega
    have hsub : C.filter (fun w => G.adj x w = true) ⊆ C.erase x := fun w hw => by
      have hwf := Finset.mem_filter.mp hw; exact Finset.mem_erase.mpr
        ⟨(fun h => by subst h; rw [G.irrefl] at hwf; cases hwf.2), hwf.1⟩
    have heq_set : C.filter (fun w => G.adj x w = true) = C.erase x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx]; omega)
    have hy_er : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
    rw [← heq_set] at hy_er; exact (Finset.mem_filter.mp hy_er).2
  obtain ⟨v1, v2, v3, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp (htri u).1
  have hv1 : v1 ∈ C := by dsimp only [C]; rw [hset]; simp
  have hv2 : v2 ∈ C := by dsimp only [C]; rw [hset]; simp
  have hv3 : v3 ∈ C := by dsimp only [C]; rw [hset]; simp
  have ha12 := hclique v1 v2 hv1 hv2 h12; have ha13 := hclique v1 v3 hv1 hv3 h13
  have ha23 := hclique v2 v3 hv2 hv3 h23
  obtain ⟨j, k1, k2, rfl, rfl, hk12⟩ := (threeDMGadget_adj_iff inst v1 v2).mp ha12
  obtain ⟨k3, rfl, hk13, hk23⟩ := threeDM_common_loc inst hk12 ha13 ha23
  have hne12 : k1 ≠ k2 := fun h => h12 (congrArg _ h)
  have hne13 : k1 ≠ k3 := fun h => h13 (congrArg _ h)
  have hne23 : k2 ≠ k3 := fun h => h23 (congrArg _ h)
  have hperm := finset_triple_perm (threeDMLocalVert inst j k1)
    (threeDMLocalVert inst j k2) (threeDMLocalVert inst j k3)
  have hsort : ∃ a b c : Fin 12, a < b ∧ b < c ∧
      gadget12Adj a b = true ∧ gadget12Adj a c = true ∧ gadget12Adj b c = true ∧
      ({threeDMLocalVert inst j k1, threeDMLocalVert inst j k2, threeDMLocalVert inst j k3} : Finset _) =
      {threeDMLocalVert inst j a, threeDMLocalVert inst j b, threeDMLocalVert inst j c} := by
    have hs := gadget12Adj_props.2.1
    rcases lt_or_gt_of_ne hne12 with h12' | h21'
    · rcases lt_or_gt_of_ne hne23 with h23' | h32'
      · exact ⟨k1, k2, k3, h12', h23', hk12, hk13, hk23, rfl⟩
      · rcases lt_or_gt_of_ne hne13 with h13' | h31'
        · exact ⟨k1, k3, k2, h13', h32', hk13, hk12, by rw [hs]; exact hk23, hperm.1.symm⟩
        · exact ⟨k3, k1, k2, h31', h12', by rw [hs]; exact hk13, by rw [hs]; exact hk23, hk12,
            hperm.2.2.2.1.symm⟩
    · rcases lt_or_gt_of_ne hne13 with h13' | h31'
      · exact ⟨k2, k1, k3, h21', h13', by rw [hs]; exact hk12, hk23, hk13, hperm.2.1.symm⟩
      · rcases lt_or_gt_of_ne hne23 with h23' | h32'
        · exact ⟨k2, k3, k1, h23', h31', hk23, by rw [hs]; exact hk12, by rw [hs]; exact hk13,
            hperm.2.2.1.symm⟩
        · exact ⟨k3, k2, k1, h32', h21', by rw [hs]; exact hk23, by rw [hs]; exact hk13,
            by rw [hs]; exact hk12, hperm.2.2.2.2.symm⟩
  obtain ⟨a, b, c, hab, hbc, h1, h2, h3, hset2⟩ := hsort
  exact ⟨j, a, b, c, gadget12Adj_props.2.2.2.2 a b c hab hbc h1 h2 h3, hset.trans hset2⟩

/-- **Exact `3DM ↔ Triangle Partition` Equivalence (`threeDMToDiamondFree_iff`):**
A `3DM` instance `inst` is a YES-instance iff `threeDMToDiamondFreeGraph inst` admits a partition
into vertex-disjoint triangles (`K_3`). -/
theorem threeDMToDiamondFree_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ HasTrianglePartition (threeDMToDiamondFreeGraph inst) := by
  constructor
  · rintro ⟨f, g, hf, hg, hmem⟩
    have hidx_ex : ∀ w : Fin inst.m,
        ∃ j : Fin inst.triples.length, inst.triples[j.val] = (w, f w, g w) := fun w => by
      obtain ⟨i, hi, hv⟩ := List.getElem_of_mem (hmem w); exact ⟨⟨i, hi⟩, hv⟩
    classical
    choose selIdx hselIdx using hidx_ex
    have hsel_inj : Function.Injective selIdx := fun w₁ w₂ heq => by
      have h1 := hselIdx w₁; have h2 := hselIdx w₂; rw [heq] at h1; exact congrArg Prod.fst (h1.symm.trans h2)
    let finv := Function.surjInv hf.2
    let ginv := Function.surjInv hg.2
    have hfinv_l : ∀ w, finv (f w) = w := fun w => hf.1 (Function.surjInv_eq hf.2 (f w))
    have hginv_l : ∀ w, ginv (g w) = w := fun w => hg.1 (Function.surjInv_eq hg.2 (g w))
    let isSel (j : Fin inst.triples.length) : Bool := decide (∃ w : Fin inst.m, selIdx w = j)
    let triKey (u : Fin (threeDMGraphVerts inst)) : Fin inst.triples.length × Fin 12 × Fin 12 × Fin 12 :=
      if hu : 3 * inst.m ≤ u.val then
        let j : Fin inst.triples.length := ⟨(u.val - 3 * inst.m) / 9, by
          have := u.isLt; unfold threeDMGraphVerts at this; omega⟩
        let r : Fin 12 := ⟨(u.val - 3 * inst.m) % 9, by omega⟩
        (j, gadget12Part (isSel j) r)
      else if hw : u.val < inst.m then
        (selIdx ⟨u.val, hw⟩, gadget12Part true 9)
      else if hx : u.val < 2 * inst.m then
        (selIdx (finv ⟨u.val - inst.m, by omega⟩), gadget12Part true 10)
      else
        (selIdx (ginv ⟨u.val - 2 * inst.m, by omega⟩), gadget12Part true 11)
    let triSet (u : Fin (threeDMGraphVerts inst)) : Finset (Fin (threeDMGraphVerts inst)) := let q := triKey u
      {threeDMLocalVert inst q.1 q.2.1, threeDMLocalVert inst q.1 q.2.2.1, threeDMLocalVert inst q.1 q.2.2.2}
    have hkey_loc : ∀ (j : Fin inst.triples.length) (k : Fin 12),
        (isSel j = true ∨ k.val < 9) → triKey (threeDMLocalVert inst j k) = (j, gadget12Part (isSel j) k) := by
      intro j k hok
      by_cases hk : k.val < 9
      · have hv := threeDMLocalVert_val_priv inst j k hk
        have hge : 3 * inst.m ≤ (threeDMLocalVert inst j k).val := by omega
        have hd : (⟨((threeDMLocalVert inst j k).val - 3 * inst.m) / 9, by
          have := (threeDMLocalVert inst j k).isLt; unfold threeDMGraphVerts at this; omega⟩ :
            Fin inst.triples.length) = j := Fin.ext (by dsimp only; omega)
        have hm : (⟨((threeDMLocalVert inst j k).val - 3 * inst.m) % 9, by omega⟩ : Fin 12) = k :=
          Fin.ext (by dsimp only; omega)
        unfold triKey; simp only [hge, ↓reduceDIte, hd, hm]
      · have hsel : isSel j = true := hok.resolve_right hk
        obtain ⟨w, rfl⟩ := of_decide_eq_true hsel; have ht := hselIdx w
        have hk_cases : k = 9 ∨ k = 10 ∨ k = 11 := by have := k.isLt; fin_cases k <;> simp at hk ⊢
        rcases hk_cases with rfl | rfl | rfl
        · have hv := threeDMLocalVert_val_9 inst (selIdx w)
          have h1 : (inst.triples[(selIdx w).val]).1 = w := congrArg Prod.fst ht
          have hlt3 : ¬ 3 * inst.m ≤ (threeDMLocalVert inst (selIdx w) 9).val := by
            rw [hv, h1]; have := w.isLt; omega
          have hlt1 : (threeDMLocalVert inst (selIdx w) 9).val < inst.m := by rw [hv, h1]; exact w.isLt
          unfold triKey; simp only [hlt3, hlt1, ↓reduceDIte, hsel]
          have hwe : (⟨(threeDMLocalVert inst (selIdx w) 9).val, hlt1⟩ : Fin inst.m) = w :=
            Fin.ext (by dsimp only; rw [hv, h1])
          rw [hwe]
        · have hv := threeDMLocalVert_val_10 inst (selIdx w)
          have h2 : (inst.triples[(selIdx w).val]).2.1 = f w := congrArg (fun p => p.2.1) ht
          have hlt3 : ¬ 3 * inst.m ≤ (threeDMLocalVert inst (selIdx w) 10).val := by
            rw [hv, h2]; have := (f w).isLt; omega
          have hlt1 : ¬ (threeDMLocalVert inst (selIdx w) 10).val < inst.m := by rw [hv, h2]; omega
          have hlt2 : (threeDMLocalVert inst (selIdx w) 10).val < 2 * inst.m := by
            rw [hv, h2]; have := (f w).isLt; omega
          unfold triKey; simp only [hlt3, hlt1, hlt2, ↓reduceDIte, hsel]
          have hfe : (⟨(threeDMLocalVert inst (selIdx w) 10).val - inst.m, by omega⟩ : Fin inst.m) = f w :=
            Fin.ext (by dsimp only; rw [hv, h2]; omega)
          exact Prod.ext (congrArg selIdx (by rw [hfe, hfinv_l])) rfl
        · have hv := threeDMLocalVert_val_11 inst (selIdx w)
          have h3 : (inst.triples[(selIdx w).val]).2.2 = g w := congrArg (fun p => p.2.2) ht
          have hlt3 : ¬ 3 * inst.m ≤ (threeDMLocalVert inst (selIdx w) 11).val := by
            rw [hv, h3]; have := (g w).isLt; omega
          have hlt1 : ¬ (threeDMLocalVert inst (selIdx w) 11).val < inst.m := by rw [hv, h3]; omega
          have hlt2 : ¬ (threeDMLocalVert inst (selIdx w) 11).val < 2 * inst.m := by rw [hv, h3]; omega
          unfold triKey; simp only [hlt3, hlt1, hlt2, ↓reduceDIte, hsel]
          have hge : (⟨(threeDMLocalVert inst (selIdx w) 11).val - 2 * inst.m, by omega⟩ : Fin inst.m) = g w :=
            Fin.ext (by dsimp only; rw [hv, h3]; omega)
          exact Prod.ext (congrArg selIdx (by rw [hge, hginv_l])) rfl
    have hu_loc : ∀ u : Fin (threeDMGraphVerts inst),
        ∃ (j : Fin inst.triples.length) (k : Fin 12),
          (isSel j = true ∨ k.val < 9) ∧ threeDMLocalVert inst j k = u := by
      intro u
      by_cases hu : 3 * inst.m ≤ u.val
      · let j : Fin inst.triples.length := ⟨(u.val - 3 * inst.m) / 9, by
          have := u.isLt; unfold threeDMGraphVerts at this; omega⟩
        let k : Fin 12 := ⟨(u.val - 3 * inst.m) % 9, by omega⟩
        have hk : k.val < 9 := Nat.mod_lt _ (by omega)
        refine ⟨j, k, Or.inr hk, Fin.ext ?_⟩
        rw [threeDMLocalVert_val_priv inst j k hk]; dsimp only [j, k]; omega
      · by_cases hw : u.val < inst.m
        · let w : Fin inst.m := ⟨u.val, hw⟩
          refine ⟨selIdx w, 9, Or.inl (decide_eq_true ⟨w, rfl⟩), Fin.ext ?_⟩
          rw [threeDMLocalVert_val_9, congrArg Prod.fst (hselIdx w)]
        · by_cases hx : u.val < 2 * inst.m
          · let x : Fin inst.m := ⟨u.val - inst.m, by omega⟩
            refine ⟨selIdx (finv x), 10, Or.inl (decide_eq_true ⟨finv x, rfl⟩), Fin.ext ?_⟩
            rw [threeDMLocalVert_val_10, congrArg (fun p => p.2.1) (hselIdx (finv x)),
                Function.surjInv_eq hf.2 x]; dsimp only [x]; omega
          · let y : Fin inst.m := ⟨u.val - 2 * inst.m, by omega⟩
            refine ⟨selIdx (ginv y), 11, Or.inl (decide_eq_true ⟨ginv y, rfl⟩), Fin.ext ?_⟩
            rw [threeDMLocalVert_val_11, congrArg (fun p => p.2.2) (hselIdx (ginv y)),
                Function.surjInv_eq hg.2 y]; dsimp only [y]; omega
    have hmem_self : ∀ u, u ∈ triSet u := by
      intro u; obtain ⟨j, k, hok, rfl⟩ := hu_loc u; have hp := gadget12Part_props (isSel j) k hok
      simp only [triSet, hkey_loc j k hok, Finset.mem_insert, Finset.mem_singleton]
      rcases hp.2.2.2.1 with h | h | h
      · exact Or.inl (congrArg _ h)
      · exact Or.inr (Or.inl (congrArg _ h))
      · exact Or.inr (Or.inr (congrArg _ h))
    have hmem_eq : ∀ u v, v ∈ triSet u → triKey v = triKey u := by
      intro u v hv; obtain ⟨j, k, hok, rfl⟩ := hu_loc u; have hp := gadget12Part_props (isSel j) k hok
      rw [hkey_loc j k hok]; simp only [triSet, hkey_loc j k hok, Finset.mem_insert, Finset.mem_singleton] at hv
      have hsub_ok : ∀ r : Fin 12, (isSel j = false → r.val < 9) → isSel j = true ∨ r.val < 9 := by
        intro r hr
        cases hs : isSel j
        · exact Or.inr (hr hs)
        · exact Or.inl rfl
      rcases hv with rfl | rfl | rfl
      · rw [hkey_loc j _ (hsub_ok _ fun h => (hp.2.2.2.2.2.2.2 h).1), hp.2.2.2.2.1]
      · rw [hkey_loc j _ (hsub_ok _ fun h => (hp.2.2.2.2.2.2.2 h).2.1), hp.2.2.2.2.2.1]
      · rw [hkey_loc j _ (hsub_ok _ fun h => (hp.2.2.2.2.2.2.2 h).2.2), hp.2.2.2.2.2.2.1]
    have hset_of_key : ∀ {u v}, triKey u = triKey v → triSet u = triSet v := by intro u v h; unfold triSet; rw [h]
    let eqv : Fin (threeDMGraphVerts inst) → Fin (threeDMGraphVerts inst) → Bool := fun u v => decide (v ∈ triSet u)
    have heqv : IsBoolEquiv eqv := by
      refine ⟨fun x => decide_eq_true (hmem_self x), ?_, ?_⟩
      · intro x y
        cases h : eqv x y
        · symm
          simp only [eqv, decide_eq_false_iff_not] at h ⊢; intro hyx; have hse := hset_of_key (hmem_eq y x hyx)
          exact h (by rw [hse]; exact hmem_self y)
        · symm; simp only [eqv, decide_eq_true_eq] at h ⊢; have hse := hset_of_key (hmem_eq x y h)
          rw [hse]; exact hmem_self x
      · intro x y z hxy hyz
        simp only [eqv, decide_eq_true_eq] at hxy hyz ⊢; have hse := hset_of_key (hmem_eq x y hxy)
        rw [← hse]; exact hyz
    refine ⟨eqv, heqv, fun u => ?_⟩
    have hfilt : (Finset.univ.filter fun v => eqv u v = true) = triSet u := by ext v; simp [eqv]
    rw [hfilt]; obtain ⟨j, k, hok, rfl⟩ := hu_loc u; have hp := gadget12Part_props (isSel j) k hok
    simp only [triSet, hkey_loc j k hok]; exact threeDM_localTri_K3 inst j _ _ _ hp.1 hp.2.1 hp.2.2.1
  · rintro ⟨eqv, heqv, htri⟩
    let cls (u : Fin (threeDMGraphVerts inst)) := Finset.univ.filter fun v => eqv u v = true
    have hcls_eq : ∀ u v, v ∈ cls u → cls u = cls v := fun u v hv => by
      have huv : eqv u v = true := (Finset.mem_filter.mp hv).2
      ext z; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun huz => heqv.2.2 v u z (by rw [heqv.2.1]; exact huv) huz, fun hvz => heqv.2.2 u v z huv hvz⟩
    have hpriv_cls : ∀ (j : Fin inst.triples.length) (k : Fin 12), k.val < 9 → ∃ a b c : Fin 12,
          ((a = 0 ∧ b = 1 ∧ c = 9) ∨ (a = 2 ∧ b = 3 ∧ c = 10) ∨ (a = 4 ∧ b = 5 ∧ c = 11) ∨
           (a = 6 ∧ b = 7 ∧ c = 8) ∨ (a = 1 ∧ b = 2 ∧ c = 6) ∨ (a = 3 ∧ b = 4 ∧ c = 7) ∨ (a = 0 ∧ b = 5 ∧ c = 8)) ∧
          (k = a ∨ k = b ∨ k = c) ∧ cls (threeDMLocalVert inst j k) =
            {threeDMLocalVert inst j a, threeDMLocalVert inst j b, threeDMLocalVert inst j c} := by
      intro j k hk
      obtain ⟨j', a, b, c, hmem, hset⟩ := threeDM_cls_canon inst eqv heqv htri (threeDMLocalVert inst j k)
      have hself : threeDMLocalVert inst j k ∈ cls (threeDMLocalVert inst j k) := by simp [cls, heqv.1]
      dsimp only [cls] at hself; rw [hset] at hself; simp only [Finset.mem_insert, Finset.mem_singleton] at hself
      rcases hself with h | h | h
      · obtain ⟨rfl, rfl⟩ := threeDMLocalVert_priv_unique inst hk h; exact ⟨k, b, c, hmem, Or.inl rfl, hset⟩
      · obtain ⟨rfl, rfl⟩ := threeDMLocalVert_priv_unique inst hk h
        exact ⟨a, k, c, hmem, Or.inr (Or.inl rfl), hset⟩
      · obtain ⟨rfl, rfl⟩ := threeDMLocalVert_priv_unique inst hk h
        exact ⟨a, b, k, hmem, Or.inr (Or.inr rfl), hset⟩
    -- Coupling: if `cls (local j 0) = {0, 1, 9}` then `cls (local j 2) = {2, 3, 10}` & `cls (local j 4) = {4, 5, 11}`.
    have hcouple : ∀ (j : Fin inst.triples.length),
        cls (threeDMLocalVert inst j 0) =
          {threeDMLocalVert inst j 0, threeDMLocalVert inst j 1, threeDMLocalVert inst j 9} →
        cls (threeDMLocalVert inst j 2) =
          {threeDMLocalVert inst j 2, threeDMLocalVert inst j 3, threeDMLocalVert inst j 10} ∧
        cls (threeDMLocalVert inst j 4) =
          {threeDMLocalVert inst j 4, threeDMLocalVert inst j 5, threeDMLocalVert inst j 11} := by
      intro j h0; have hinj := threeDMLocalVert_injective inst j
      have hnot_share : ∀ {x z : Fin 12} (y : Fin 12) {S : Finset _},
          cls (threeDMLocalVert inst j x) = S → threeDMLocalVert inst j y ∈ S →
          threeDMLocalVert inst j y ∈ cls (threeDMLocalVert inst j z) →
          threeDMLocalVert inst j z ∈ S := fun {x z} y {S} hS hyS hyz => by
        have hxz : cls (threeDMLocalVert inst j x) = cls (threeDMLocalVert inst j z) :=
          (hcls_eq _ _ (by rw [hS]; exact hyS)).trans (hcls_eq _ _ hyz).symm
        rw [← hS, hxz]; simp [cls, heqv.1]
      have h6 : cls (threeDMLocalVert inst j 6) =
          {threeDMLocalVert inst j 6, threeDMLocalVert inst j 7, threeDMLocalVert inst j 8} := by
        obtain ⟨a, b, c, hmem, h6in, hset⟩ := hpriv_cls j 6 (by decide)
        rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        all_goals try (rcases h6in with h | h | h <;> cases h)
        · exact hset
        · exfalso; have h6in0 := hnot_share 1 h0 (by simp) (by rw [hset]; simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h6in0
          rcases h6in0 with h | h | h <;> exact absurd (hinj h) (by decide)
      have h2 : cls (threeDMLocalVert inst j 2) =
          {threeDMLocalVert inst j 2, threeDMLocalVert inst j 3, threeDMLocalVert inst j 10} := by
        obtain ⟨a, b, c, hmem, h2in, hset⟩ := hpriv_cls j 2 (by decide)
        rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        all_goals try (rcases h2in with h | h | h <;> cases h)
        · exact hset
        · exfalso; have h2in6 := hnot_share 6 h6 (by simp) (by rw [hset]; simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2in6
          rcases h2in6 with h | h | h <;> exact absurd (hinj h) (by decide)
      have h4 : cls (threeDMLocalVert inst j 4) =
          {threeDMLocalVert inst j 4, threeDMLocalVert inst j 5, threeDMLocalVert inst j 11} := by
        obtain ⟨a, b, c, hmem, h4in, hset⟩ := hpriv_cls j 4 (by decide)
        rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        all_goals try (rcases h4in with h | h | h <;> cases h)
        · exact hset
        · exfalso; have h4in6 := hnot_share 7 h6 (by simp) (by rw [hset]; simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h4in6
          rcases h4in6 with h | h | h <;> exact absurd (hinj h) (by decide)
      exact ⟨h2, h4⟩
    have hw_cov : ∀ w : Fin inst.m, ∃ j : Fin inst.triples.length,
        (inst.triples[j.val]).1 = w ∧ cls (threeDMLocalVert inst j 0) =
          {threeDMLocalVert inst j 0, threeDMLocalVert inst j 1, threeDMLocalVert inst j 9} := by
      intro w
      let vw : Fin (threeDMGraphVerts inst) := ⟨w.val, by unfold threeDMGraphVerts; have := w.isLt; omega⟩
      obtain ⟨j, a, b, c, hmem, hset⟩ := threeDM_cls_canon inst eqv heqv htri vw
      have hself : vw ∈ cls vw := by simp [cls, heqv.1]
      dsimp only [cls] at hself; rw [hset] at hself; simp only [Finset.mem_insert, Finset.mem_singleton] at hself
      have hne_k : ∀ k : Fin 12, k ≠ 9 → vw ≠ threeDMLocalVert inst j k := fun k hk heq => by
        have hv := congrArg Fin.val heq; have hwlt := w.isLt
        by_cases h9 : k.val < 9
        · rw [threeDMLocalVert_val_priv inst j k h9] at hv; dsimp only [vw] at hv; omega
        · have hk1011 : k = 10 ∨ k = 11 := by have := k.isLt; fin_cases k <;> simp at h9 hk ⊢
          rcases hk1011 with rfl | rfl
          · rw [threeDMLocalVert_val_10] at hv; dsimp only [vw] at hv; omega
          · rw [threeDMLocalVert_val_11] at hv; dsimp only [vw] at hv; omega
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hvw9 : vw = threeDMLocalVert inst j 9 := by
          rcases hself with h | h | h
          · exact absurd h (hne_k 0 (by decide))
          · exact absurd h (hne_k 1 (by decide))
          · exact h
        have hw_eq : (inst.triples[j.val]).1 = w := Fin.ext (by
          have := congrArg Fin.val hvw9; rw [threeDMLocalVert_val_9] at this; exact this.symm)
        exact ⟨j, hw_eq, (hcls_eq vw _ (by dsimp only [cls]; rw [hset]; simp)).symm.trans hset⟩
      all_goals
        exfalso; rcases hself with h | h | h <;> exact hne_k _ (by decide) h
    classical
    choose jOfW hjW_fst hjW_cls using hw_cov
    have hinj_coord : ∀ (k0 k1 kg : Fin 12) (_ : k0.val < 9),
        (∀ w, cls (threeDMLocalVert inst (jOfW w) k0) =
          {threeDMLocalVert inst (jOfW w) k0, threeDMLocalVert inst (jOfW w) k1,
           threeDMLocalVert inst (jOfW w) kg}) →
        ∀ w₁ w₂, threeDMLocalVert inst (jOfW w₁) kg = threeDMLocalVert inst (jOfW w₂) kg → w₁ = w₂ := by
      intro k0 k1 kg hk0 hcls_k w₁ w₂ heq
      have hsame : cls (threeDMLocalVert inst (jOfW w₁) k0) = cls (threeDMLocalVert inst (jOfW w₂) k0) :=
        (hcls_eq _ _ (by rw [hcls_k w₁]; simp)).trans
          ((by rw [heq] : cls (threeDMLocalVert inst (jOfW w₁) kg) = cls (threeDMLocalVert inst (jOfW w₂) kg)).trans
            (hcls_eq _ _ (by rw [hcls_k w₂]; simp)).symm)
      have hm : threeDMLocalVert inst (jOfW w₁) k0 ∈ cls (threeDMLocalVert inst (jOfW w₂) k0) := by
        rw [← hsame]; simp [cls, heqv.1]
      rw [hcls_k w₂] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hj_eq : jOfW w₁ = jOfW w₂ := by
        rcases hm with h | h | h <;> exact (threeDMLocalVert_priv_unique inst hk0 h).1
      rw [← hjW_fst w₁, ← hjW_fst w₂, hj_eq]
    let f : Fin inst.m → Fin inst.m := fun w => (inst.triples[(jOfW w).val]).2.1
    let g : Fin inst.m → Fin inst.m := fun w => (inst.triples[(jOfW w).val]).2.2
    have hf_inj : Function.Injective f := fun w₁ w₂ hfeq =>
      hinj_coord 2 3 10 (by decide) (fun w => (hcouple (jOfW w) (hjW_cls w)).1) w₁ w₂ (Fin.ext (by
        rw [threeDMLocalVert_val_10, threeDMLocalVert_val_10]
        exact congrArg (fun x : Fin inst.m => inst.m + x.val) hfeq))
    have hg_inj : Function.Injective g := fun w₁ w₂ hgeq =>
      hinj_coord 4 5 11 (by decide) (fun w => (hcouple (jOfW w) (hjW_cls w)).2) w₁ w₂ (Fin.ext (by
        rw [threeDMLocalVert_val_11, threeDMLocalVert_val_11]
        exact congrArg (fun y : Fin inst.m => 2 * inst.m + y.val) hgeq))
    refine ⟨f, g, ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩,
      ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩, fun w => ?_⟩
    have htr : (w, f w, g w) = inst.triples[(jOfW w).val] := by
      rcases h : inst.triples[(jOfW w).val] with ⟨w', x', y'⟩
      have hw' : w' = w := by have := hjW_fst w; rw [h] at this; exact this
      subst hw'; simp [f, g, h]
    rw [htr]; exact List.getElem_mem (jOfW w).isLt

/-- Canonical `K_3` graph on `Fin 3` (sentinel YES instance for degenerate `m = 0` `3DM`). -/
def k3SimpleGraph : SimpleGraphSpec 3 where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  irrefl u := by simp

/-- Canonical two-disjoint-`P_3` graph on `Fin 6` (edges `0-1, 1-2, 3-4, 4-5`; every cluster
partition pays cost `≥ 2 > 1`, serving as sentinel NO instance when `T < m`). -/
def twoP3SimpleGraph : SimpleGraphSpec 6 where
  adj u v := (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
    (u.val == 3 && v.val == 4) || (u.val == 4 && v.val == 3) ||
    (u.val == 4 && v.val == 5) || (u.val == 5 && v.val == 4)
  symm u v := by fin_cases u <;> fin_cases v <;> rfl
  irrefl u := by fin_cases u <;> rfl

private theorem twoP3SimpleGraph_cost_ge_two (eqv : Fin 6 → Fin 6 → Bool) (heqv : IsBoolEquiv eqv) :
    2 ≤ clusterEditCost twoP3SimpleGraph eqv := by
  have hp3 : ∀ a b c : Fin 6, a < b → b < c → twoP3SimpleGraph.adj a b = true → twoP3SimpleGraph.adj b c = true →
      twoP3SimpleGraph.adj a c = false → 1 ≤ (if twoP3SimpleGraph.adj a b != eqv a b then 1 else 0) +
          (if twoP3SimpleGraph.adj a c != eqv a c then 1 else 0) +
          (if twoP3SimpleGraph.adj b c != eqv b c then 1 else 0) := by
    intro a b c _ _ hab hbc hac; rw [hab, hbc, hac]
    cases h1 : eqv a b <;> cases h2 : eqv b c <;> cases h3 : eqv a c
    all_goals try simp
    have := heqv.2.2 a b c h1 h2
    rw [this] at h3; cases h3
  have h012 := hp3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h345 := hp3 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide); have hexp :
      clusterEditCost twoP3SimpleGraph eqv = ∑ x : Fin 6, ∑ y ∈ Finset.univ.filter (fun y : Fin 6 => x < y),
          if twoP3SimpleGraph.adj x y != eqv x y then 1 else 0 := rfl
  rw [hexp, Fin.sum_univ_six]
  have h0 : (Finset.univ.filter fun y : Fin 6 => (0 : Fin 6) < y) = {1, 2, 3, 4, 5} := by decide
  have h1 : (Finset.univ.filter fun y : Fin 6 => (1 : Fin 6) < y) = {2, 3, 4, 5} := by decide
  have h3 : (Finset.univ.filter fun y : Fin 6 => (3 : Fin 6) < y) = {4, 5} := by decide
  have h4 : (Finset.univ.filter fun y : Fin 6 => (4 : Fin 6) < y) = {5} := by decide
  rw [h0, h1, h3, h4]
  simp only [Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton]
  omega

/-- Constructive many-one reduction from `3DM` to `HIERARCHICAL-TREE CLUSTERING`. -/
def reduce3DMToHTC (inst : ThreeDMInst) : HierarchicalTreeClusteringInstance :=
  if inst.m = 0 then (graphToOneTwoRows k3SimpleGraph, 1)
  else if inst.triples.length < inst.m then (graphToOneTwoRows twoP3SimpleGraph, 1)
  else (graphToOneTwoRows (threeDMToDiamondFreeGraph inst), 12 * inst.triples.length - 3 * inst.m)

/-- Well-formedness of `reduce3DMToHTC inst` for every `3DM` instance. -/
theorem reduce3DMToHTC_wellFormed (inst : ThreeDMInst) :
    HierarchicalTreeClusteringWellFormed (reduce3DMToHTC inst) := by
  unfold reduce3DMToHTC
  split_ifs with hm hlt
  · exact graphToOneTwo_wellFormed k3SimpleGraph (by omega)
  · exact graphToOneTwo_wellFormed twoP3SimpleGraph (by omega)
  · exact graphToOneTwo_wellFormed (threeDMToDiamondFreeGraph inst) (by omega)

/-- **Bidirectional `3DM → HIERARCHICAL-TREE CLUSTERING` Reduction (`reduce3DMToHTC_iff`):** -/
theorem reduce3DMToHTC_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ HierarchicalTreeClusteringFeasible (reduce3DMToHTC inst) := by
  unfold reduce3DMToHTC
  split_ifs with hm hlt
  · rw [htc_oneTwo_iff_clusterEdit k3SimpleGraph (by omega)]
    constructor
    · intro _
      refine ⟨fun _ _ => true, ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩, ?_⟩
      decide
    · intro _
      exact ⟨id, id, Function.bijective_id, Function.bijective_id, fun w => by have := w.isLt; omega⟩
  · rw [htc_oneTwo_iff_clusterEdit twoP3SimpleGraph (by omega)]
    constructor
    · rintro ⟨f, g, _, _, hmem⟩
      exfalso
      have hidx : ∀ w : Fin inst.m, ∃ i : Fin inst.triples.length,
          inst.triples[i.val] = (w, f w, g w) := fun w => by
        obtain ⟨i, hi, hv⟩ := List.getElem_of_mem (hmem w); exact ⟨⟨i, hi⟩, hv⟩
      classical
      choose φ hφ using hidx
      have hinj : Function.Injective φ := fun w₁ w₂ heq => by
        have h1 := hφ w₁; have h2 := hφ w₂; rw [heq] at h1; exact congrArg Prod.fst (h1.symm.trans h2)
      have hcard := Fintype.card_le_of_injective φ hinj; simp only [Fintype.card_fin] at hcard; omega
    · rintro ⟨eqv, heqv, hcost⟩
      have := twoP3SimpleGraph_cost_ge_two eqv heqv; omega
  · have hK : 0 < 12 * inst.triples.length - 3 * inst.m := by omega
    rw [htc_oneTwo_iff_clusterEdit (threeDMToDiamondFreeGraph inst) hK, threeDMToDiamondFree_iff inst]
    have hDF := threeDMToDiamondFreeGraph_isDiamondFree inst; have hE := threeDMToDiamondFreeGraph_edgeCount inst
    have hV : threeDMGraphVerts inst = 3 * inst.m + 9 * inst.triples.length := rfl
    have hchar := diamondFree_clusterEdit_iff_trianglePart (threeDMToDiamondFreeGraph inst) hDF
    constructor
    · rintro ⟨eqv, heqv, htri⟩
      have heq := (hchar.2 eqv heqv).mpr htri
      exact ⟨eqv, heqv, by omega⟩
    · rintro ⟨eqv, heqv, hcost⟩
      have hlb := hchar.1 eqv heqv
      have heq : clusterEditCost (threeDMToDiamondFreeGraph inst) eqv +
          threeDMGraphVerts inst = graphEdgeCount (threeDMToDiamondFreeGraph inst) := by omega
      exact ⟨eqv, heqv, (hchar.2 eqv heqv).mp heq⟩

/-- **Constructive `3-SAT → HIERARCHICAL-TREE CLUSTERING` Reduction (`reduce3SATToHTC`):**
Composes `GJ78ThreePartitionReductionCore.reduce3SATTo3DM` with `reduce3DMToHTC`. -/
def reduce3SATToHTC (φ : Formula3SAT) : HierarchicalTreeClusteringInstance :=
  reduce3DMToHTC (reduce3SATTo3DM φ)

/-- Well-formedness of `reduce3SATToHTC φ`. -/
theorem reduce3SATToHTC_wellFormed (φ : Formula3SAT) :
    HierarchicalTreeClusteringWellFormed (reduce3SATToHTC φ) :=
  reduce3DMToHTC_wellFormed (reduce3SATTo3DM φ)

/-- **Křivánek–Morávek (1986) `NP`-Hardness Discharging `HierarchicalTreeClusteringWanted.lean`
(`reduce3SATToHTC_iff`):** `φ` is satisfiable iff `reduce3SATToHTC φ` is a feasible
`HIERARCHICAL-TREE CLUSTERING` (`ℓ_1` ultrametric fitting) instance. -/
theorem reduce3SATToHTC_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ HierarchicalTreeClusteringFeasible (reduce3SATToHTC φ) :=
  (reduce3SATTo3DM_iff φ).trans (reduce3DMToHTC_iff (reduce3SATTo3DM φ))

/-! ## Section 4: `WCT '99` `NP`-Completeness Discharging `MinimumUltrametricTreeWanted.lean` -/

/-- Exact `atlas-lean` (`Splits.lean`) hierarchy predicate: laminar family of nonempty subsets
containing every singleton `{x}` and `Finset.univ`. -/
def IsHierarchy {α : Type*} [Fintype α] [DecidableEq α] (H : Finset (Finset α)) : Prop :=
  (∀ C ∈ H, C.Nonempty) ∧ (∀ x : α, ({x} : Finset α) ∈ H) ∧
  (Finset.univ : Finset α) ∈ H ∧ (∀ C₁ ∈ H, ∀ C₂ ∈ H, Disjoint C₁ C₂ ∨ C₁ ⊆ C₂ ∨ C₂ ⊆ C₁)

/-- Immediate-parent map property for a hierarchy `H`. -/
def IsParentMap {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) (par : Finset α → Finset α) : Prop :=
  ∀ C ∈ H, C ≠ Finset.univ → par C ∈ H ∧ C ⊂ par C ∧ ∀ D ∈ H, C ⊂ D → par C ⊆ D

/-- Children of cluster `D` under parent map `par` in hierarchy `H`. -/
def hierarchyChildren {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) (par : Finset α → Finset α) (D : Finset α) : Finset (Finset α) :=
  (H.erase Finset.univ).filter fun C => par C = D

/-- Instance of `MINIMUM ULTRAMETRIC TREE` (`WCT '99`, `doi:10.1023/A:1009885610075`), matching
`MetaMathlibExt.Complexity.NPComplete.MinimumUltrametricTree.MinimumUltrametricTreeInstance`. -/
abbrev MinimumUltrametricTreeInstance := List (List ℕ) × ℕ

/-- Well-formedness of a `MinimumUltrametricTreeInstance`: nonempty square symmetric strict integer
metric matrix with positive weight budget `0 < K`. -/
def MinimumUltrametricTreeWellFormed (i : MinimumUltrametricTreeInstance) : Prop :=
  0 < i.1.length ∧ (∀ row ∈ i.1, row.length = i.1.length) ∧ (∀ a < i.1.length, ∀ b < i.1.length,
    (htcEntry i a b = 0 ↔ a = b) ∧ htcEntry i a b = htcEntry i b a) ∧
  (∀ a < i.1.length, ∀ b < i.1.length, ∀ c < i.1.length, htcEntry i a c ≤ htcEntry i a b + htcEntry i b c) ∧ 0 < i.2

/-- Exact `atlas-lean` feasibility predicate for `MINIMUM ULTRAMETRIC TREE`: there exists a strictly
dated hierarchy `(H, par, h)` dominating `M` with total edge weight
`∑_{C ∈ H \ {univ}} (h (par C) - h C) / 2 ≤ K`. -/
def MinimumUltrametricTreeFeasible (i : MinimumUltrametricTreeInstance) : Prop :=
  ∃ (H : Finset (Finset (Fin i.1.length)))
    (par : Finset (Fin i.1.length) → Finset (Fin i.1.length))
    (h : Finset (Fin i.1.length) → ℝ),
    IsHierarchy H ∧ IsParentMap H par ∧ (∀ x : Fin i.1.length, h {x} = 0) ∧
    (∀ C ∈ H, C ≠ Finset.univ → h C < h (par C)) ∧
    (∀ x y : Fin i.1.length, ∀ C ∈ H, x ∈ C → y ∈ C → (htcEntry i x.val y.val : ℝ) ≤ h C) ∧
    ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) / 2 ≤ (i.2 : ℝ)

private theorem card_filter_add_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using h

private theorem hierarchy_exists_child_containing {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} {par : Finset α → Finset α}
    (hH : IsHierarchy H) (hpar : IsParentMap H par)
    {D : Finset α} (hD : D ∈ H) {x : α} (hx : x ∈ D) (hD2 : 2 ≤ D.card) :
    ∃ C ∈ hierarchyChildren H par D, x ∈ C := by
  let S := H.filter fun C => x ∈ C ∧ C ⊂ D
  have hS_ne : S.Nonempty := ⟨{x}, Finset.mem_filter.mpr ⟨hH.2.1 x, Finset.mem_singleton_self x,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hx, fun h => by rw [← h] at hD2; simp at hD2⟩⟩⟩
  obtain ⟨C, hCS, hmax⟩ := Finset.exists_max_image S Finset.card hS_ne; have hCf := Finset.mem_filter.mp hCS
  have hCne : C ≠ Finset.univ := fun h => by
    have := hCf.2.2; rw [h] at this; exact absurd (Finset.subset_univ D) this.2
  have hp := hpar C hCf.1 hCne
  have hpeq : par C = D := by
    by_contra hne
    have hpmem : par C ∈ S := Finset.mem_filter.mpr
      ⟨hp.1, hp.2.1.1 hCf.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨hp.2.2 D hD hCf.2.2, hne⟩⟩
    have := Finset.card_lt_card hp.2.1; have := hmax (par C) hpmem; omega
  exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hCne, hCf.1⟩, hpeq⟩, hCf.2.1⟩

/-- Every non-singleton cluster `D ∈ H` has at least `2` children in `H`. -/
theorem hierarchyChildren_card_ge_two {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} {par : Finset α → Finset α}
    (hH : IsHierarchy H) (hpar : IsParentMap H par)
    {D : Finset α} (hD : D ∈ H) (hD2 : 2 ≤ D.card) :
    2 ≤ (hierarchyChildren H par D).card := by
  obtain ⟨x, hx⟩ := hH.1 D hD; obtain ⟨C₁, hC₁, hx₁⟩ := hierarchy_exists_child_containing hH hpar hD hx hD2
  have hC₁_ss : C₁ ⊂ D := by
    have hf := Finset.mem_filter.mp hC₁
    have hp := hpar C₁ (Finset.mem_erase.mp hf.1).2 (Finset.mem_erase.mp hf.1).1; rw [hf.2] at hp; exact hp.2.1
  obtain ⟨y, hyD, hyC₁⟩ := Finset.exists_of_ssubset hC₁_ss
  obtain ⟨C₂, hC₂, hy₂⟩ := hierarchy_exists_child_containing hH hpar hD hyD hD2
  exact Finset.one_lt_card.mpr ⟨C₁, hC₁, C₂, hC₂, fun h => hyC₁ (h ▸ hy₂)⟩

/-- **Exact Telescoping Weight Identity (`hierarchy_two_mul_weight_eq`):**
For any dated hierarchy `(H, par, h)` with zero leaf dates (`h {x} = 0`), twice the tree weight
equals `h univ + ∑_{D ∈ H, 2 ≤ D.card} (deg D - 1) * h D`. -/
theorem hierarchy_two_mul_weight_eq {α : Type*} [Fintype α] [DecidableEq α]
    {H : Finset (Finset α)} {par : Finset α → Finset α} {h : Finset α → ℝ}
    (hH : IsHierarchy H) (hpar : IsParentMap H par) (hleaf : ∀ x : α, h {x} = 0) :
    2 * ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) / 2 = h Finset.univ + ∑ D ∈ H.filter (fun D => 2 ≤ D.card),
        (((hierarchyChildren H par D).card : ℝ) - 1) * h D := by
  have h2mul : 2 * ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) / 2 =
      (∑ C ∈ H.erase Finset.univ, h (par C)) - ∑ C ∈ H.erase Finset.univ, h C := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun C _ => by ring
  let Hint := H.filter fun D => 2 ≤ D.card
  have hpar_maps : ∀ C ∈ H.erase Finset.univ, par C ∈ Hint := fun C hC => by
    have hp := hpar C (Finset.mem_erase.mp hC).2 (Finset.mem_erase.mp hC).1
    have hpos := Finset.one_le_card.mpr (hH.1 C (Finset.mem_erase.mp hC).2); have hlt := Finset.card_lt_card hp.2.1
    exact Finset.mem_filter.mpr ⟨hp.1, by omega⟩
  have hsum_par : ∑ C ∈ H.erase Finset.univ, h (par C) =
      ∑ D ∈ Hint, ((hierarchyChildren H par D).card : ℝ) * h D := by
    rw [← Finset.sum_fiberwise_of_maps_to hpar_maps]
    refine Finset.sum_congr rfl fun D _ => ?_
    change ∑ C ∈ hierarchyChildren H par D, h (par C) = _
    rw [Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_filter.mp hC).2], Finset.sum_const, nsmul_eq_mul]
  have hsum_self : ∑ C ∈ H.erase Finset.univ, h C = (∑ D ∈ Hint, h D) - h Finset.univ := by
    have hfull : ∑ C ∈ H, h C = ∑ D ∈ Hint, h D := by
      rw [← Finset.sum_filter_add_sum_filter_not H (fun D => 2 ≤ D.card)]
      have hsing : ∑ D ∈ H.filter (fun D => ¬ 2 ≤ D.card), h D = 0 := Finset.sum_eq_zero fun D hD => by
          have hf := Finset.mem_filter.mp hD; have hpos := Finset.one_le_card.mpr (hH.1 D hf.1)
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1); exact hleaf x
      linarith
    have her := Finset.add_sum_erase H h hH.2.2.1; linarith
  have hsub : ∑ D ∈ Hint, (((hierarchyChildren H par D).card : ℝ) - 1) * h D =
      (∑ D ∈ Hint, ((hierarchyChildren H par D).card : ℝ) * h D) - ∑ D ∈ Hint, h D := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun D _ => by ring
  linarith

/-- Discrete certificate verifier for `MINIMUM ULTRAMETRIC TREE` (`∈ NP`): checks that `(H, par, h)`
is a strictly-dated integer hierarchy with dates `≤ htcMaxEntry i` dominating `M` and integer
twice-weight `≤ 2 * i.2`. -/
def checkMUTCert (i : MinimumUltrametricTreeInstance)
    (H : Finset (Finset (Fin i.1.length)))
    (par : Finset (Fin i.1.length) → Finset (Fin i.1.length))
    (h : Finset (Fin i.1.length) → ℕ) : Prop :=
  IsHierarchy H ∧ IsParentMap H par ∧ (∀ x : Fin i.1.length, h {x} = 0) ∧ (∀ C ∈ H, h C ≤ htcMaxEntry i) ∧
  (∀ C ∈ H, C ≠ Finset.univ → h C < h (par C)) ∧
  (∀ x y : Fin i.1.length, ∀ C ∈ H, x ∈ C → y ∈ C → htcEntry i x.val y.val ≤ h C) ∧
  ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) ≤ 2 * i.2

private theorem hierarchy_card_le {n : ℕ}
    (H : Finset (Finset (Fin n))) (par : Finset (Fin n) → Finset (Fin n))
    (hH : IsHierarchy H) (hpar : IsParentMap H par) : H.card ≤ 2 * n := by
  let Hint := H.filter fun D => 2 ≤ D.card
  have hpar_maps : ∀ C ∈ H.erase Finset.univ, par C ∈ Hint := fun C hC => by
    have hp := hpar C (Finset.mem_erase.mp hC).2 (Finset.mem_erase.mp hC).1
    have hpos := Finset.one_le_card.mpr (hH.1 C (Finset.mem_erase.mp hC).2)
    have hlt := Finset.card_lt_card hp.2.1; exact Finset.mem_filter.mpr ⟨hp.1, by omega⟩
  have hsum_deg : ∑ D ∈ Hint, (hierarchyChildren H par D).card = (H.erase Finset.univ).card := by
    have := Finset.sum_card_fiberwise_eq_card_filter (H.erase Finset.univ) Hint par
    rw [Finset.filter_true_of_mem hpar_maps] at this; exact this
  have h2ge : 2 * Hint.card ≤ ∑ D ∈ Hint, (hierarchyChildren H par D).card :=
    calc 2 * Hint.card = ∑ _D ∈ Hint, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ D ∈ Hint, (hierarchyChildren H par D).card := Finset.sum_le_sum fun D hD =>
        hierarchyChildren_card_ge_two hH hpar (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2
  have hsing_le : (H.filter fun D => ¬ 2 ≤ D.card).card ≤ n := by
    have hsub : H.filter (fun D => ¬ 2 ≤ D.card) ⊆ (Finset.univ : Finset (Fin n)).image fun x => {x} :=
      fun D hD => by
        have hf := Finset.mem_filter.mp hD; have hpos := Finset.one_le_card.mpr (hH.1 D hf.1)
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
  have hpart := card_filter_add_not H (fun D => 2 ≤ D.card)
  change Hint.card + (H.filter fun D => ¬ 2 ≤ D.card).card = H.card at hpart
  have her := Finset.card_erase_of_mem hH.2.2.1; omega

/-- **Exact Integer-Date Optimality & `NP` Membership (`minimumUltrametricTree_in_NP`):**
For every well-formed `MinimumUltrametricTreeInstance`, real-date feasibility is equivalent to
discrete bounded integer-date feasibility (`checkMUTCert`), with `H.card ≤ 2 * n`. Discharges
the `∈ NP` half of `MinimumUltrametricTreeWanted.lean`. -/
theorem minimumUltrametricTree_in_NP (i : MinimumUltrametricTreeInstance)
    (hWF : MinimumUltrametricTreeWellFormed i) :
    MinimumUltrametricTreeFeasible i ↔ ∃ H par h, checkMUTCert i H par h ∧ H.card ≤ 2 * i.1.length := by
  let n := i.1.length
  constructor
  · rintro ⟨H, par, h, hH, hpar, hleaf, _, hdom, hwt⟩
    let h0 (D : Finset (Fin n)) : ℕ := D.sup fun x => D.sup fun y => htcEntry i x.val y.val
    have hh0_le_h : ∀ D ∈ H, (h0 D : ℝ) ≤ h D := fun D hD => by
      obtain ⟨x, hxD, hx_eq⟩ := Finset.exists_mem_eq_sup D (hH.1 D hD)
        (fun x => D.sup fun y => htcEntry i x.val y.val)
      obtain ⟨y, hyD, hy_eq⟩ := Finset.exists_mem_eq_sup D (hH.1 D hD)
        (fun y => htcEntry i x.val y.val)
      have heq : h0 D = htcEntry i x.val y.val := by dsimp only [h0]; rw [hx_eq, hy_eq]
      rw [heq]; exact hdom x y D hD hxD hyD
    have hh0_le_max : ∀ D : Finset (Fin n), h0 D ≤ htcMaxEntry i := fun D =>
      Finset.sup_le fun x _ => Finset.sup_le fun y _ => by
        have hrow : (i.1.getD x.val []).length = n := hWF.2.1 _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x.isLt]
          exact List.getElem_mem x.isLt)
        exact htcEntry_le_maxEntry i x.isLt (by rw [hrow]; exact y.isLt)
    have hh0_leaf : ∀ x : Fin n, h0 {x} = 0 := fun x => by
      simp [h0, (hWF.2.2.1 x.val x.isLt x.val x.isLt).1.mpr rfl]
    have hh0_dom : ∀ (x y : Fin n) (C : Finset (Fin n)), x ∈ C → y ∈ C →
        htcEntry i x.val y.val ≤ h0 C := fun x y C hx hy => by
      dsimp only [h0]
      exact le_trans (Finset.le_sup (s := C) (f := fun y => htcEntry i x.val y.val) hy)
        (Finset.le_sup (s := C) (f := fun x => C.sup fun y => htcEntry i x.val y.val) hx)
    have hh0_mono : ∀ (C D : Finset (Fin n)), C ⊆ D → h0 C ≤ h0 D := fun C D hCD =>
      Finset.sup_le fun x hx => Finset.sup_le fun y hy => hh0_dom x y D (hCD hx) (hCD hy)
    let H' := H.filter fun C => C = Finset.univ ∨ h0 C < h0 (par C)
    have hH'_sub : H' ⊆ H := Finset.filter_subset _ _
    have hH'_is : IsHierarchy H' := by
      refine ⟨fun C hC => hH.1 C (hH'_sub hC), ?_, Finset.mem_filter.mpr ⟨hH.2.2.1, Or.inl rfl⟩,
        fun C₁ h₁ C₂ h₂ => hH.2.2.2 C₁ (hH'_sub h₁) C₂ (hH'_sub h₂)⟩
      intro x; refine Finset.mem_filter.mpr ⟨hH.2.1 x, ?_⟩
      by_cases hxu : ({x} : Finset (Fin n)) = Finset.univ
      · exact Or.inl hxu
      · right; have hp := hpar {x} (hH.2.1 x) hxu; obtain ⟨y, hyP, hyx⟩ := Finset.exists_of_ssubset hp.2.1
        have hpos : 0 < htcEntry i x.val y.val := Nat.pos_of_ne_zero fun hz =>
          hyx (by simp [Fin.ext ((hWF.2.2.1 x.val x.isLt y.val y.isLt).1.mp hz)])
        have hle := hh0_dom x y (par {x}) (hp.2.1.1 (Finset.mem_singleton_self x)) hyP; rw [hh0_leaf x]; omega
    have hex_par' : ∀ C ∈ H', C ≠ Finset.univ → ∃ P ∈ H', C ⊂ P ∧ ∀ D ∈ H', C ⊂ D → P ⊆ D := by
      intro C hC hne
      let S := H'.filter fun D => C ⊂ D
      obtain ⟨P, hPS, hmin⟩ := Finset.exists_min_image S Finset.card
        ⟨Finset.univ, Finset.mem_filter.mpr
          ⟨hH'_is.2.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hne⟩⟩⟩
      have hPf := Finset.mem_filter.mp hPS
      refine ⟨P, hPf.1, hPf.2, fun D hD hCD => ?_⟩
      rcases hH'_is.2.2.2 P hPf.1 D hD with hdisj | hPD | hDP
      · exfalso; obtain ⟨x, hx⟩ := hH'_is.1 C hC; exact Finset.disjoint_left.mp hdisj (hPf.2.1 hx) (hCD.1 hx)
      · exact hPD
      · exact (Finset.eq_of_subset_of_card_le hDP (hmin D (Finset.mem_filter.mpr ⟨hD, hCD⟩))).symm.subset
    classical
    let par' : Finset (Fin n) → Finset (Fin n) := fun C =>
      if hC : C ∈ H' ∧ C ≠ Finset.univ then Classical.choose (hex_par' C hC.1 hC.2) else Finset.univ
    have hpar' : IsParentMap H' par' := fun C hC hne => by
      have hpeq : par' C = Classical.choose (hex_par' C hC hne) := by
        dsimp only [par']
        split_ifs with h
        · rfl
        · exact absurd ⟨hC, hne⟩ h
      rw [hpeq]; exact Classical.choose_spec (hex_par' C hC hne)
    have hclimb : ∀ (k : ℕ) (D P : Finset (Fin n)), D ∈ H → P ∈ H' → D ⊆ P →
        (∀ E ∈ H', D ⊆ E → P ⊆ E) → P.card - D.card ≤ k → h0 P = h0 D := by
      intro k; induction k with
      | zero => intro D P _ _ hDP _ hle; rw [Finset.eq_of_subset_of_card_le hDP (by omega)]
      | succ k ih =>
          intro D P hDH hPH' hDP hmin hle
          by_cases hDeq : D = P
          · rw [hDeq]
          · have hDss : D ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hDP, hDeq⟩
            have hDne : D ≠ Finset.univ := fun h => by
              rw [h] at hDss; exact absurd (Finset.subset_univ P) hDss.2
            have hDnot : D ∉ H' := fun hDH' =>
              hDeq (Finset.Subset.antisymm hDP (hmin D hDH' (Finset.Subset.refl D)))
            have hpD := hpar D hDH hDne
            have h0eq : h0 (par D) = h0 D := by
              have := hh0_mono D (par D) hpD.2.1.1
              have : ¬ h0 D < h0 (par D) := fun hlt => hDnot (Finset.mem_filter.mpr ⟨hDH, Or.inr hlt⟩)
              omega
            have hlt := Finset.card_lt_card hpD.2.1; have := ih (par D) P hpD.1 hPH' (hpD.2.2 P (hH'_sub hPH') hDss)
              (fun E hE hpE => hmin E hE (Finset.Subset.trans hpD.2.1.1 hpE)) (by omega)
            omega
    have hpar'_h0 : ∀ C ∈ H'.erase Finset.univ, h0 (par' C) = h0 (par C) := fun C hC => by
      have hCH' := (Finset.mem_erase.mp hC).2; have hCne := (Finset.mem_erase.mp hC).1
      have hp := hpar C (hH'_sub hCH') hCne; have hp' := hpar' C hCH' hCne
      exact hclimb n (par C) (par' C) hp.1 hp'.1 (hp.2.2 (par' C) (hH'_sub hp'.1) hp'.2.1)
        (fun E hE hpE => hp'.2.2 E hE (lt_of_lt_of_le hp.2.1 hpE))
        (by have := Finset.card_le_univ (par' C); simp at this; omega)
    have hwt0_le : (∑ C ∈ H'.erase Finset.univ, (h0 (par' C) - h0 C) : ℕ) ≤ 2 * i.2 := by
      have hcast1 : ((∑ C ∈ H'.erase Finset.univ, (h0 (par' C) - h0 C) : ℕ) : ℝ) =
          ∑ C ∈ H.erase Finset.univ, ((h0 (par C) : ℝ) - (h0 C : ℝ)) := by
        rw [Finset.sum_congr rfl fun C hC => by rw [hpar'_h0 C hC]]
        have hstep2 : ∑ C ∈ H'.erase Finset.univ, (h0 (par C) - h0 C) =
            ∑ C ∈ H.erase Finset.univ, (h0 (par C) - h0 C) :=
          Finset.sum_subset (Finset.erase_subset_erase _ hH'_sub) fun C hC hnot => by
            have hCH := (Finset.mem_erase.mp hC).2; have hCne := (Finset.mem_erase.mp hC).1
            have := hh0_mono C (par C) (hpar C hCH hCne).2.1.1
            have : ¬ h0 C < h0 (par C) := fun hlt =>
              hnot (Finset.mem_erase.mpr ⟨hCne, Finset.mem_filter.mpr ⟨hCH, Or.inr hlt⟩⟩)
            omega
        rw [hstep2, Nat.cast_sum]
        exact Finset.sum_congr rfl fun C hC =>
          Nat.cast_sub (hh0_mono C (par C) (hpar C (Finset.mem_erase.mp hC).2 (Finset.mem_erase.mp hC).1).2.1.1)
      have htele0 := hierarchy_two_mul_weight_eq hH hpar (fun x => by exact_mod_cast hh0_leaf x)
        (h := fun D => (h0 D : ℝ))
      have htele := hierarchy_two_mul_weight_eq hH hpar hleaf
      have h2_eq : 2 * ∑ C ∈ H.erase Finset.univ, ((h0 (par C) : ℝ) - (h0 C : ℝ)) / 2 =
          ∑ C ∈ H.erase Finset.univ, ((h0 (par C) : ℝ) - (h0 C : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by ring
      have hcomp : (h0 Finset.univ : ℝ) + ∑ D ∈ H.filter (fun D => 2 ≤ D.card),
            (((hierarchyChildren H par D).card : ℝ) - 1) * (h0 D : ℝ) ≤
          h Finset.univ + ∑ D ∈ H.filter (fun D => 2 ≤ D.card),
            (((hierarchyChildren H par D).card : ℝ) - 1) * h D :=
        add_le_add (hh0_le_h Finset.univ hH.2.2.1) (Finset.sum_le_sum fun D hD => by
          have hge2 := hierarchyChildren_card_ge_two hH hpar
            (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2
          have h2R : (2 : ℝ) ≤ ((hierarchyChildren H par D).card : ℝ) := by exact_mod_cast hge2
          exact mul_le_mul_of_nonneg_left (hh0_le_h D (Finset.mem_filter.mp hD).1) (by linarith))
      exact_mod_cast (by linarith : ((∑ C ∈ H'.erase Finset.univ, (h0 (par' C) - h0 C) : ℕ) : ℝ) ≤ 2 * (i.2 : ℝ))
    refine ⟨H', par', h0, ⟨hH'_is, hpar', hh0_leaf, fun C _ => hh0_le_max C, ?_,
      fun x y C _ hx hy => hh0_dom x y C hx hy, hwt0_le⟩, hierarchy_card_le H' par' hH'_is hpar'⟩
    intro C hC hne; rw [hpar'_h0 C (Finset.mem_erase.mpr ⟨hne, hC⟩)]
    exact (Finset.mem_filter.mp hC).2.resolve_left hne
  · rintro ⟨H, par, h, ⟨hH, hpar, hleaf, _, hstrict, hdom, hwt⟩, _⟩
    refine ⟨H, par, fun D => (h D : ℝ), hH, hpar, fun x => by dsimp only; exact_mod_cast hleaf x,
      fun C hC hne => by dsimp only; exact_mod_cast hstrict C hC hne,
      fun x y C hC hx hy => by dsimp only; exact_mod_cast hdom x y C hC hx hy, ?_⟩
    have hsum_eq : 2 * ∑ C ∈ H.erase Finset.univ, (((h (par C) : ℝ) - (h C : ℝ)) / 2) =
        ((∑ C ∈ H.erase Finset.univ, (h (par C) - h C) : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [Nat.cast_sub (le_of_lt (hstrict C (Finset.mem_erase.mp hC).2 (Finset.mem_erase.mp hC).1))]; ring
    have hwtR : ((∑ C ∈ H.erase Finset.univ, (h (par C) - h C) : ℕ) : ℝ) ≤ 2 * (i.2 : ℝ) := by exact_mod_cast hwt
    linarith

/-! ### `WCT '99` `{2, 4}`-Metric Reduction `3-COLORING ↔ MINIMUM ULTRAMETRIC TREE` -/

/-- `{2, 4}`-metric matrix of a simple graph `G`: `0` on diagonal, `4` on edges, `2` on non-edges. -/
def graphToMUTRows {n : ℕ} (G : SimpleGraphSpec n) : List (List ℕ) :=
  (List.finRange n).map fun x =>
    (List.finRange n).map fun y => if x = y then 0 else if G.adj x y then 4 else 2

/-- Constructive `WCT '99` `3-COLORING → MINIMUM ULTRAMETRIC TREE` instance `(M_G, n + 3)`. -/
def graphToMUTInstance {n : ℕ} (G : SimpleGraphSpec n) : MinimumUltrametricTreeInstance :=
  (graphToMUTRows G, n + 3)

private theorem htcEntry_graphToMUTInstance {n : ℕ} (G : SimpleGraphSpec n) (x y : Fin n) :
    htcEntry (graphToMUTInstance G) x.val y.val = if x = y then 0 else if G.adj x y then 4 else 2 := by
  have hrow : (graphToMUTRows G).getD x.val [] =
      (List.finRange n).map fun y => if x = y then 0 else if G.adj x y then 4 else 2 := by
    dsimp only [graphToMUTRows]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [x.isLt])]; simp
  dsimp only [htcEntry, graphToMUTInstance]
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [y.isLt])]; simp

/-- Every `graphToMUTInstance G` (`n > 0`) is a well-formed strict integer metric instance. -/
theorem graphToMUTInstance_wellFormed {n : ℕ} (hn : 0 < n) (G : SimpleGraphSpec n) :
    MinimumUltrametricTreeWellFormed (graphToMUTInstance G) := by
  have hlen : (graphToMUTInstance G).1.length = n := by simp [graphToMUTInstance, graphToMUTRows]
  refine ⟨by rw [hlen]; exact hn, ?_, ?_, ?_, by dsimp only [graphToMUTInstance]; omega⟩
  · intro row hrow
    rcases List.mem_map.mp hrow with ⟨x, _, rfl⟩; simp [hlen]
  · intro a ha b hb; rw [hlen] at ha hb
    rw [htcEntry_graphToMUTInstance G ⟨a, ha⟩ ⟨b, hb⟩, htcEntry_graphToMUTInstance G ⟨b, hb⟩ ⟨a, ha⟩]
    constructor
    · by_cases hab : (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩
      · have h : a = b := congrArg Fin.val hab; subst h; simp
      · have h : a ≠ b := fun h' => hab (Fin.ext h')
        cases G.adj ⟨a, ha⟩ ⟨b, hb⟩ <;> simp [hab, h]
    · by_cases hab : (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩
      · have h : a = b := congrArg Fin.val hab; subst h; simp
      · simp only [hab, Ne.symm hab, ↓reduceIte, G.symm ⟨a, ha⟩ ⟨b, hb⟩]
  · intro a ha b hb c hc; rw [hlen] at ha hb hc
    rw [htcEntry_graphToMUTInstance G ⟨a, ha⟩ ⟨c, hc⟩, htcEntry_graphToMUTInstance G ⟨a, ha⟩ ⟨b, hb⟩,
        htcEntry_graphToMUTInstance G ⟨b, hb⟩ ⟨c, hc⟩]
    by_cases hac : (⟨a, ha⟩ : Fin n) = ⟨c, hc⟩
    · simp [hac]
    · by_cases hab : (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩
      · have h : a = b := congrArg Fin.val hab; subst h; simp [hac]
      · by_cases hbc : (⟨b, hb⟩ : Fin n) = ⟨c, hc⟩
        · have h : b = c := congrArg Fin.val hbc; subst h; simp [hac]
        · simp only [hac, hab, hbc, ↓reduceIte]
          cases G.adj ⟨a, ha⟩ ⟨c, hc⟩ <;> cases G.adj ⟨a, ha⟩ ⟨b, hb⟩ <;>
            cases G.adj ⟨b, hb⟩ ⟨c, hc⟩ <;> decide

/-- **Wu–Chao–Tang (1999) `{2, 4}`-Metric Reduction (`threeColor_iff_mut`,
`doi:10.1023/A:1009885610075`):** For every graph `G` on `n > 0` vertices, `G` is properly
`3`-colorable iff `graphToMUTInstance G` (`(M_G, n + 3)`) is a feasible `MINIMUM ULTRAMETRIC TREE`
instance. -/
theorem threeColor_iff_mut {n : ℕ} (hn : 0 < n) (G : SimpleGraphSpec n) :
    IsKColorable G 3 ↔ MinimumUltrametricTreeFeasible (graphToMUTInstance G) := by
  have hlen : (graphToMUTInstance G).1.length = n := by simp [graphToMUTInstance, graphToMUTRows]
  let m := (graphToMUTInstance G).1.length
  let eFin : Fin m ≃ Fin n := (Fin.castOrderIso hlen).toEquiv
  have hM : ∀ x y : Fin m, htcEntry (graphToMUTInstance G) x.val y.val =
      if x = y then 0 else if G.adj (eFin x) (eFin y) then 4 else 2 := fun x y => by
    have h := htcEntry_graphToMUTInstance G (eFin x) (eFin y)
    have hx : (eFin x).val = x.val := rfl; have hy : (eFin y).val = y.val := rfl; rw [hx, hy] at h; rw [h]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  constructor
  · -- Unified integer hierarchy construction (`H = {univ} ∪ mid ∪ singletons`, `2 * W ≤ 2 * (n + 3)`).
    rintro ⟨χ0, hχ0⟩
    classical
    let hasEdge : Bool := decide (∃ x y : Fin m, G.adj (eFin x) (eFin y) = true)
    let χ : Fin n → Fin 3 := if hasEdge then χ0 else fun _ => 0
    have hχ : IsProperKColoring G 3 χ := fun u v hadj => by
      have he : hasEdge = true := decide_eq_true ⟨eFin.symm u, eFin.symm v, by simpa using hadj⟩
      simpa [χ, he] using hχ0 u v hadj
    let cls (c : Fin 3) : Finset (Fin m) := Finset.univ.filter fun v => χ (eFin v) = c
    let mid : Finset (Finset (Fin m)) :=
      ((Finset.univ : Finset (Fin 3)).image cls).filter fun C => 2 ≤ C.card ∧ C ≠ Finset.univ
    let singletons : Finset (Finset (Fin m)) := Finset.univ.image fun x => {x}
    let H : Finset (Finset (Fin m)) := insert Finset.univ (mid ∪ singletons)
    let rootDate : ℕ := if hasEdge then 4 else 2
    let hNat : Finset (Fin m) → ℕ := fun C =>
      if C.card ≤ 1 then 0 else if C = Finset.univ then rootDate else 2
    let par : Finset (Fin m) → Finset (Fin m) := fun C =>
      if C ∈ mid then Finset.univ
      else if hne : C.Nonempty then
        let K := cls (χ (eFin hne.choose)); if K ∈ mid then K else Finset.univ
      else Finset.univ
    have hcls_disj : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → Disjoint (cls c₁) (cls c₂) := fun c₁ c₂ hne =>
      Finset.disjoint_left.mpr fun x h₁ h₂ =>
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hmid_edge : ∀ C ∈ mid, hasEdge = true := fun C hC => by
      cases he : hasEdge
      · exfalso
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨c, _, rfl⟩
        have h2 := (Finset.mem_filter.mp hC).2.1; have hne := (Finset.mem_filter.mp hC).2.2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (cls c).card)
        have hc0 : c = 0 := by have := (Finset.mem_filter.mp hx).2; simp [χ, he] at this; exact this.symm
        subst hc0; apply hne; ext v; simp [cls, χ, he]
      · rfl
    have hH_is : IsHierarchy H := by
      refine ⟨?_, fun x => Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ x))), Finset.mem_insert_self _ _, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hm
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        · rcases Finset.mem_union.mp hm with hcm | hsg
          · exact Finset.card_pos.mp (by have := (Finset.mem_filter.mp hcm).2.1; omega)
          · rcases Finset.mem_image.mp hsg with ⟨x, _, rfl⟩; exact Finset.singleton_nonempty x
      · intro C₁ h₁ C₂ h₂
        rcases Finset.mem_insert.mp h₁ with rfl | hm₁
        · exact Or.inr (Or.inr (Finset.subset_univ _))
        · rcases Finset.mem_insert.mp h₂ with rfl | hm₂
          · exact Or.inr (Or.inl (Finset.subset_univ _))
          · rcases Finset.mem_union.mp hm₁ with hc₁ | hs₁ <;> rcases Finset.mem_union.mp hm₂ with hc₂ | hs₂
            · rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₁).1 with ⟨c₁, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₂).1 with ⟨c₂, _, rfl⟩
              by_cases he : c₁ = c₂; · subst he; exact Or.inr (Or.inl (Finset.Subset.refl _))
              · exact Or.inl (hcls_disj c₁ c₂ he)
            · rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₁).1 with ⟨c₁, _, rfl⟩
              rcases Finset.mem_image.mp hs₂ with ⟨x, _, rfl⟩
              by_cases hm : x ∈ cls c₁; · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hm))
              · exact Or.inl (Finset.disjoint_singleton_right.mpr hm)
            · rcases Finset.mem_image.mp hs₁ with ⟨x, _, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hc₂).1 with ⟨c₂, _, rfl⟩
              by_cases hm : x ∈ cls c₂; · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hm))
              · exact Or.inl (Finset.disjoint_singleton_left.mpr hm)
            · rcases Finset.mem_image.mp hs₁ with ⟨x, _, rfl⟩
              rcases Finset.mem_image.mp hs₂ with ⟨y, _, rfl⟩
              by_cases he : x = y; · subst he; exact Or.inr (Or.inl (Finset.Subset.refl _))
              · exact Or.inl (Finset.disjoint_singleton.mpr he)
    have hpar_ok : IsParentMap H par := by
      intro C hC hne
      rcases Finset.mem_insert.mp hC with rfl | hm
      · exact absurd rfl hne
      · by_cases hc : C ∈ mid
        · simp only [par, hc, ↓reduceIte]
          refine ⟨Finset.mem_insert_self _ _,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ C, hne⟩, fun D hD hCD => ?_⟩
          rcases Finset.mem_insert.mp hD with rfl | hmD
          · exact Finset.Subset.refl _
          · exfalso
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).1 with ⟨c₁, _, rfl⟩
            rcases Finset.mem_union.mp hmD with hcD | hsD
            · rcases Finset.mem_image.mp (Finset.mem_filter.mp hcD).1 with ⟨c₂, _, rfl⟩
              by_cases he : c₁ = c₂
              · subst he; exact hCD.2 (Finset.Subset.refl _)
              · obtain ⟨x, hx⟩ := hH_is.1 _ hC; exact Finset.disjoint_left.mp (hcls_disj c₁ c₂ he) hx (hCD.1 hx)
            · rcases Finset.mem_image.mp hsD with ⟨x, _, rfl⟩
              have h1 := (Finset.mem_filter.mp hc).2.1; have h2 := Finset.card_lt_card hCD
              simp only [Finset.card_singleton] at h2; omega
        · rcases Finset.mem_image.mp ((Finset.mem_union.mp hm).resolve_left hc) with ⟨x, _, rfl⟩
          have hxne : ({x} : Finset (Fin m)).Nonempty := Finset.singleton_nonempty x
          have hch : hxne.choose = x := Finset.mem_singleton.mp hxne.choose_spec
          simp only [par, hc, ↓reduceIte, hxne, ↓reduceDIte, hch]
          by_cases hK : cls (χ (eFin x)) ∈ mid
          · simp only [hK, ↓reduceIte]
            have hxs : ({x} : Finset (Fin m)) ⊆ cls (χ (eFin x)) :=
              Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            have h2 := (Finset.mem_filter.mp hK).2.1
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hK),
              Finset.ssubset_iff_subset_ne.mpr ⟨hxs, fun he => by rw [← he] at h2; simp at h2⟩,
              fun D hD hCD => ?_⟩
            rcases Finset.mem_insert.mp hD with rfl | hmD
            · exact Finset.subset_univ _
            · rcases Finset.mem_union.mp hmD with hcD | hsD
              · rcases Finset.mem_image.mp (Finset.mem_filter.mp hcD).1 with ⟨c₂, _, rfl⟩
                rw [(Finset.mem_filter.mp (hCD.1 (Finset.mem_singleton_self x))).2]
              · exfalso; rcases Finset.mem_image.mp hsD with ⟨y, _, rfl⟩
                have := Finset.card_lt_card hCD; simp at this
          · simp only [hK, ↓reduceIte]
            refine ⟨Finset.mem_insert_self _ _,
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩, fun D hD hCD => ?_⟩
            rcases Finset.mem_insert.mp hD with rfl | hmD
            · exact Finset.Subset.refl _
            · exfalso
              rcases Finset.mem_union.mp hmD with hcD | hsD
              · rcases Finset.mem_image.mp (Finset.mem_filter.mp hcD).1 with ⟨c₂, _, rfl⟩
                have hceq : χ (eFin x) = c₂ := (Finset.mem_filter.mp (hCD.1 (Finset.mem_singleton_self x))).2
                exact hK (hceq ▸ hcD)
              · rcases Finset.mem_image.mp hsD with ⟨y, _, rfl⟩
                have := Finset.card_lt_card hCD; simp at this
    have hltNat_all : ∀ C ∈ H, C ≠ Finset.univ → hNat C < hNat (par C) := by
      intro C hC hne; have hp := hpar_ok C hC hne; have hpos := Finset.one_le_card.mpr (hH_is.1 C hC)
      have hltc := Finset.card_lt_card hp.2.1
      rcases Finset.mem_insert.mp hC with rfl | hm
      · exact absurd rfl hne
      · by_cases hc : C ∈ mid
        · have he := hmid_edge C hc; have h2 := (Finset.mem_filter.mp hc).2.1
          have huniv2 : 2 ≤ (Finset.univ : Finset (Fin m)).card := by
            rw [Finset.card_univ]; have := Finset.card_le_univ C; omega
          simp only [par, hc, ↓reduceIte, hNat, hne, rootDate, he, not_le.mpr (by omega : 1 < C.card),
            not_le.mpr (by omega : 1 < (Finset.univ : Finset (Fin m)).card)]
          omega
        · rcases Finset.mem_image.mp ((Finset.mem_union.mp hm).resolve_left hc) with ⟨x, _, rfl⟩
          have hpar_ge2 : 2 ≤ (par {x}).card := by simp at hltc; omega
          simp only [hNat, Finset.card_singleton, le_refl, ↓reduceIte, not_le.mpr (by omega : 1 < (par {x}).card)]
          by_cases hu : par {x} = Finset.univ
          · simp only [hu, ↓reduceIte, rootDate]; split_ifs <;> omega
          · simp only [hu, ↓reduceIte]; omega
    refine ⟨H, par, fun C => (hNat C : ℝ), hH_is, hpar_ok, fun x => by simp [hNat],
      fun C hC hne => by dsimp only; exact_mod_cast hltNat_all C hC hne, ?_, ?_⟩
    · intro x y C hC hx hy
      have hleNat : htcEntry (graphToMUTInstance G) x.val y.val ≤ hNat C := by
        rw [hM x y]
        by_cases hxy : x = y
        · subst hxy; simp [hNat]
        · have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
          simp only [hxy, ↓reduceIte, hNat, not_le.mpr (by omega : 1 < C.card)]
          by_cases hCu : C = Finset.univ
          · simp only [hCu, ↓reduceIte]
            cases hadj : G.adj (eFin x) (eFin y)
            · simp [rootDate]; split_ifs <;> omega
            · have he : hasEdge = true := decide_eq_true ⟨x, y, hadj⟩; simp [rootDate, he]
          · simp only [hCu, ↓reduceIte]
            rcases Finset.mem_insert.mp hC with rfl | hm
            · exact absurd rfl hCu
            · rcases Finset.mem_union.mp hm with hc | hs
              · rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).1 with ⟨c, _, rfl⟩
                have hadj : G.adj (eFin x) (eFin y) = false := by
                  by_contra ht
                  exact hχ (eFin x) (eFin y) (Bool.eq_true_of_not_eq_false ht)
                    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
                simp [hadj]
              · exfalso; rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
                exact hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
      dsimp only; exact_mod_cast hleNat
    · -- Exact `ℕ` weight bound `∑_{C ∈ H \ {univ}} (hNat (par C) - hNat C) ≤ 2 * (n + 3)`.
      have hwtNat : ∑ C ∈ H.erase Finset.univ, (hNat (par C) - hNat C) ≤ 2 * (n + 3) := by
        by_cases hm1 : m ≤ 1
        · have hH_eq : H.erase Finset.univ = ∅ := by
            ext C; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]; intro hne hCH
            have hpos := Finset.one_le_card.mpr (hH_is.1 C hCH)
            have : (Finset.univ : Finset (Fin m)).card ≤ 1 := by simp; omega
            exact hne (Finset.eq_of_subset_of_card_le (Finset.subset_univ C) (by omega))
          rw [hH_eq]; simp
        · have hm2 : 2 ≤ (Finset.univ : Finset (Fin m)).card := by simp; omega
          have her : H.erase Finset.univ = mid ∪ singletons := by
            ext C; simp only [H, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
            refine ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun h => ⟨?_, Or.inr h⟩⟩
            rcases h with hc | hs
            · exact (Finset.mem_filter.mp hc).2.2
            · rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
              intro he; rw [← he] at hm2; simp at hm2
          have hdisj_ms : Disjoint mid singletons := Finset.disjoint_left.mpr fun C h1 h2 => by
            rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
            have := (Finset.mem_filter.mp h1).2.1; simp at this
          rw [her, Finset.sum_union hdisj_ms]
          have hsum_mid : ∑ C ∈ mid, (hNat (par C) - hNat C) = 2 * mid.card := by
            have hpt : ∀ C ∈ mid, hNat (par C) - hNat C = 2 := fun C hC => by
              have he := hmid_edge C hC; have h2 := (Finset.mem_filter.mp hC).2.1
              have hne := (Finset.mem_filter.mp hC).2.2
              simp [par, hC, hNat, hne, rootDate, he, hm1, not_le.mpr (by omega : 1 < C.card)]
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
          have hsum_sg : ∑ C ∈ singletons, (hNat (par C) - hNat C) =
              ∑ x : Fin m, if cls (χ (eFin x)) ∈ mid then 2 else rootDate := by
            rw [Finset.sum_image (fun x _ y _ h => Finset.singleton_injective h)]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hx_not : ({x} : Finset (Fin m)) ∉ mid := fun hm => by
              have := (Finset.mem_filter.mp hm).2.1; simp at this
            have hxne : ({x} : Finset (Fin m)).Nonempty := Finset.singleton_nonempty x
            have hch : hxne.choose = x := Finset.mem_singleton.mp hxne.choose_spec
            simp only [par, hx_not, ↓reduceIte, hxne, ↓reduceDIte, hch, hNat,
              Finset.card_singleton, le_refl, Nat.sub_zero]
            by_cases hK : cls (χ (eFin x)) ∈ mid
            · have h2 := (Finset.mem_filter.mp hK).2.1; have hne := (Finset.mem_filter.mp hK).2.2
              simp [hK, hne, not_le.mpr (by omega : 1 < (cls (χ (eFin x))).card)]
            · simp [hK, hm1]
          rw [hsum_mid, hsum_sg]
          cases he : hasEdge
          · have hmid0 : mid.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
              fun C hC => by have := hmid_edge C hC; rw [he] at this; cases this)
            have hpt : ∀ x : Fin m, (if cls (χ (eFin x)) ∈ mid then 2 else rootDate) = 2 := fun x => by
              simp [Finset.card_eq_zero.mp hmid0, rootDate, he]
            rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, hmid0]; omega
          · let S_solo := Finset.univ.filter fun x : Fin m => cls (χ (eFin x)) ∉ mid
            have hsplit_sg : (∑ x : Fin m, if cls (χ (eFin x)) ∈ mid then 2 else rootDate) =
                2 * m + 2 * S_solo.card := by
              have hrew : ∀ x : Fin m, (if cls (χ (eFin x)) ∈ mid then 2 else rootDate) =
                  2 + if cls (χ (eFin x)) ∉ mid then 2 else 0 := fun x => by
                by_cases h : cls (χ (eFin x)) ∈ mid <;> simp [h, rootDate, he]
              simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              change m * 2 + S_solo.card * 2 = _; omega
            -- Both `mid` (`card ≥ 2`) and `S_solo` (`card = 1`) inject into disjoint subsets of `Fin 3`!
            have hsum_le3 : mid.card + S_solo.card ≤ 3 := by
              let C_mid := (Finset.univ : Finset (Fin 3)).filter fun c => cls c ∈ mid
              let C_solo := (Finset.univ : Finset (Fin 3)).filter fun c => (cls c).card = 1
              have hdisj_c : Disjoint C_mid C_solo := Finset.disjoint_left.mpr fun c h1 h2 => by
                have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2.1
                have := (Finset.mem_filter.mp h2).2; omega
              have hmid_le : mid.card ≤ C_mid.card := by
                have hsub : mid ⊆ C_mid.image cls := fun C hC => by
                  rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨c, _, rfl⟩
                  exact Finset.mem_image_of_mem cls (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hC⟩)
                exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
              have hsolo_le : S_solo.card ≤ C_solo.card := by
                have hne_u : ∀ c : Fin 3, cls c ≠ Finset.univ := fun c hu => by
                  obtain ⟨u, v, huv⟩ := of_decide_eq_true he; exact hχ (eFin u) (eFin v) huv
                    ((Finset.mem_filter.mp (hu.symm ▸ Finset.mem_univ u)).2.trans
                     (Finset.mem_filter.mp (hu.symm ▸ Finset.mem_univ v)).2.symm)
                refine Finset.card_le_card_of_injOn (fun x => χ (eFin x))
                  (fun x hx => ?_) (fun x hx y _ hxy => ?_)
                · have hnot := (Finset.mem_filter.mp hx).2
                  have hlt2 : ¬ 2 ≤ (cls (χ (eFin x))).card := fun h2 =>
                    hnot (Finset.mem_filter.mpr
                      ⟨Finset.mem_image_of_mem cls (Finset.mem_univ _), h2, hne_u _⟩)
                  have hpos : 0 < (cls (χ (eFin x))).card :=
                    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
                  dsimp only [C_solo]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                · have hnot := (Finset.mem_filter.mp hx).2
                  have hle1 : (cls (χ (eFin x))).card ≤ 1 := by
                    by_contra hgt
                    exact hnot (Finset.mem_filter.mpr
                      ⟨Finset.mem_image_of_mem cls (Finset.mem_univ _), by omega, hne_u _⟩)
                  exact Finset.card_le_one.mp hle1
                    x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
                    y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm⟩)
              have hunion_le : (C_mid ∪ C_solo).card ≤ 3 := le_trans (Finset.card_le_univ _) (by simp)
              rw [Finset.card_union_of_disjoint hdisj_c] at hunion_le; omega
            rw [hsplit_sg]; omega
      have h2sum : 2 * ∑ C ∈ H.erase Finset.univ, (((hNat (par C) : ℝ) - (hNat C : ℝ)) / 2) =
          ((∑ C ∈ H.erase Finset.univ, (hNat (par C) - hNat C) : ℕ) : ℝ) := by
        rw [Finset.mul_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Nat.cast_sub (le_of_lt (hltNat_all C (Finset.mem_erase.mp hC).2 (Finset.mem_erase.mp hC).1))]; ring
      have hwtR : ((∑ C ∈ H.erase Finset.univ, (hNat (par C) - hNat C) : ℕ) : ℝ) ≤
          2 * ((graphToMUTInstance G).2 : ℝ) := by
        dsimp only [graphToMUTInstance]; exact_mod_cast hwtNat
      linarith
  · -- Backward direction: from a feasible dated hierarchy of weight `≤ n + 3`, extract a proper
    -- `3`-coloring of `G` via the cut `P = {C ∈ H \ {univ} | h C < 4 ∧ 4 ≤ h (par C)}`.
    rintro ⟨H, par, h, hH, hpar, hleaf, hstrict, hdom, hwt⟩
    by_cases hroot4 : h Finset.univ < 4
    · refine ⟨fun _ => 0, fun u v hadj => ?_⟩
      exfalso
      have hne : eFin.symm u ≠ eFin.symm v := fun he => by
        have huv : u = v := by simpa using congrArg eFin he
        subst huv; rw [G.irrefl] at hadj; cases hadj
      have hd := hdom (eFin.symm u) (eFin.symm v) Finset.univ hH.2.2.1
        (Finset.mem_univ _) (Finset.mem_univ _)
      rw [hM] at hd; simp only [hne, ↓reduceIte, Equiv.apply_symm_apply, hadj, Nat.cast_ofNat] at hd; linarith
    · have hroot_ge4 : 4 ≤ h Finset.univ := le_of_not_gt hroot4
      let U := H.filter fun D => 4 ≤ h D
      let L := H.filter fun D => h D < 4
      let L_int := L.filter fun D => 2 ≤ D.card
      let P := (H.erase Finset.univ).filter fun C => h C < 4 ∧ 4 ≤ h (par C)
      have hU_sub : U ⊆ H.filter (fun D => 2 ≤ D.card) := fun D hD => by
        have hf := Finset.mem_filter.mp hD
        refine Finset.mem_filter.mpr ⟨hf.1, ?_⟩
        by_contra hlt
        have hpos := Finset.one_le_card.mpr (hH.1 D hf.1)
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1); rw [hleaf x] at hf; linarith
      have hdegU : ∑ D ∈ U, (hierarchyChildren H par D).card = U.card - 1 + P.card := by
        have hfib := Finset.sum_card_fiberwise_eq_card_filter (H.erase Finset.univ) U par
        have hfilt : (H.erase Finset.univ).filter (fun C => par C ∈ U) = (U.erase Finset.univ) ∪ P := by
          ext C; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union, U, P]
          constructor
          · rintro ⟨⟨hne, hCH⟩, ⟨_, hp4⟩⟩
            by_cases hC4 : 4 ≤ h C; · exact Or.inl ⟨hne, hCH, hC4⟩
            · exact Or.inr ⟨⟨hne, hCH⟩, lt_of_not_ge hC4, hp4⟩
          · rintro (⟨hne, hCH, hC4⟩ | ⟨⟨hne, hCH⟩, _, hp4⟩)
            · exact ⟨⟨hne, hCH⟩, (hpar C hCH hne).1, by linarith [hstrict C hCH hne]⟩
            · exact ⟨⟨hne, hCH⟩, (hpar C hCH hne).1, hp4⟩
        have hdisj : Disjoint (U.erase Finset.univ) P := Finset.disjoint_left.mpr fun C h1 h2 =>
          by linarith [(Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2, (Finset.mem_filter.mp h2).2.1]
        rw [hfilt, Finset.card_union_of_disjoint hdisj,
            Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hH.2.2.1, hroot_ge4⟩)] at hfib
        exact hfib
      have hdegL : ∑ D ∈ L_int, (hierarchyChildren H par D).card + P.card = n + L_int.card := by
        have hfib := Finset.sum_card_fiberwise_eq_card_filter (H.erase Finset.univ) L_int par
        have hfilt : (H.erase Finset.univ).filter (fun C => par C ∈ L_int) = L \ P := by
          ext C; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, L_int, L, P]
          constructor
          · rintro ⟨⟨hne, hCH⟩, ⟨⟨_, hp4⟩, _⟩⟩
            exact ⟨⟨hCH, by linarith [hstrict C hCH hne]⟩, fun ⟨_, _, hpge⟩ => by linarith⟩
          · rintro ⟨⟨hCH, hC4⟩, hnotP⟩
            have hne : C ≠ Finset.univ := fun he => by rw [he] at hC4; linarith
            have hp := hpar C hCH hne
            have hp4 : h (par C) < 4 := lt_of_not_ge fun hge => hnotP ⟨⟨hne, hCH⟩, hC4, hge⟩
            have hpos := Finset.one_le_card.mpr (hH.1 C hCH); have hltc := Finset.card_lt_card hp.2.1
            exact ⟨⟨hne, hCH⟩, ⟨hp.1, hp4⟩, by omega⟩
        have hP_sub_L : P ⊆ L := fun C hC => Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hC).1).2, (Finset.mem_filter.mp hC).2.1⟩
        have hL_card : L.card = n + L_int.card := by
          have hsplit := card_filter_add_not L (fun D => 2 ≤ D.card)
          have hsing : (L.filter fun D => ¬ 2 ≤ D.card) = (Finset.univ : Finset (Fin m)).image fun x => {x} := by
            ext D; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, L]
            refine ⟨fun ⟨⟨hDH, _⟩, hlt⟩ => ?_, fun ⟨x, hx⟩ => hx ▸ ⟨⟨hH.2.1 x, by rw [hleaf x]; norm_num⟩, by simp⟩⟩
            have hpos := Finset.one_le_card.mpr (hH.1 D hDH)
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : D.card = 1); exact ⟨x, rfl⟩
          have hsg_card : (L.filter fun D => ¬ 2 ≤ D.card).card = n := by
            rw [hsing, Finset.card_image_of_injective _ Finset.singleton_injective]; simp [m, hlen]
          change L_int.card + (L.filter fun D => ¬ 2 ≤ D.card).card = L.card at hsplit; omega
        rw [hfilt, Finset.card_sdiff_of_subset hP_sub_L] at hfib
        change ∑ D ∈ L_int, (hierarchyChildren H par D).card = L.card - P.card at hfib
        have := Finset.card_le_card hP_sub_L; omega
      have hP_le3 : P.card ≤ 3 := by
        have htele := hierarchy_two_mul_weight_eq hH hpar hleaf
        have hunion_int : H.filter (fun D => 2 ≤ D.card) = U ∪ L_int := by
          ext D; simp only [Finset.mem_filter, Finset.mem_union, U, L_int, L]
          refine ⟨fun ⟨hDH, h2⟩ => if h4 : 4 ≤ h D then Or.inl ⟨hDH, h4⟩ else Or.inr ⟨⟨hDH, lt_of_not_ge h4⟩, h2⟩,
            fun h => h.elim (fun ⟨hDH, h4⟩ => Finset.mem_filter.mp (hU_sub (Finset.mem_filter.mpr ⟨hDH, h4⟩)))
              (fun ⟨⟨hDH, _⟩, h2⟩ => ⟨hDH, h2⟩)⟩
        have hdisj_UL : Disjoint U L_int := Finset.disjoint_left.mpr fun D h1 h2 =>
          by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2]
        rw [hunion_int, Finset.sum_union hdisj_UL] at htele
        have hsumU : 4 * ((P.card : ℝ) - 1) ≤ ∑ D ∈ U, (((hierarchyChildren H par D).card : ℝ) - 1) * h D := by
          have h1 : ∑ D ∈ U, (((hierarchyChildren H par D).card : ℝ) - 1) * (4 : ℝ) ≤
              ∑ D ∈ U, (((hierarchyChildren H par D).card : ℝ) - 1) * h D := Finset.sum_le_sum fun D hD => by
            have hge2 := hierarchyChildren_card_ge_two hH hpar (Finset.mem_filter.mp hD).1
              (Finset.mem_filter.mp (hU_sub hD)).2
            have h2R : (2 : ℝ) ≤ ((hierarchyChildren H par D).card : ℝ) := by exact_mod_cast hge2
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hD).2 (by linarith)
          have h2 : ∑ D ∈ U, (((hierarchyChildren H par D).card : ℝ) - 1) * (4 : ℝ) = 4 * ((P.card : ℝ) - 1) := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hdegR : (∑ D ∈ U, ((hierarchyChildren H par D).card : ℝ)) =
                ((U.card - 1 + P.card : ℕ) : ℝ) := by exact_mod_cast hdegU
            have hUpos : 1 ≤ U.card := Finset.card_pos.mpr
              ⟨Finset.univ, Finset.mem_filter.mpr ⟨hH.2.2.1, hroot_ge4⟩⟩
            rw [hdegR, Nat.cast_add, Nat.cast_sub hUpos]; push_cast; ring
          linarith
        have hsumL : 2 * ((n : ℝ) - (P.card : ℝ)) ≤
            ∑ D ∈ L_int, (((hierarchyChildren H par D).card : ℝ) - 1) * h D := by
          have h1 : ∑ D ∈ L_int, (((hierarchyChildren H par D).card : ℝ) - 1) * (2 : ℝ) ≤
              ∑ D ∈ L_int, (((hierarchyChildren H par D).card : ℝ) - 1) * h D := Finset.sum_le_sum fun D hD => by
            have hD2 := (Finset.mem_filter.mp hD).2
            have hDH := (Finset.mem_filter.mp (Finset.mem_filter.mp hD).1).1
            have hge2 := hierarchyChildren_card_ge_two hH hpar hDH hD2
            have h2R : (2 : ℝ) ≤ ((hierarchyChildren H par D).card : ℝ) := by exact_mod_cast hge2
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < D.card)
            have h2h : (2 : ℝ) ≤ h D := by
              have hd := hdom x y D hDH hx hy; rw [hM x y] at hd; simp only [hxy, ↓reduceIte] at hd
              cases hga : G.adj (eFin x) (eFin y) <;>
                rw [hga] at hd <;> norm_num at hd <;> linarith
            exact mul_le_mul_of_nonneg_left h2h (by linarith)
          have h2 : ∑ D ∈ L_int, (((hierarchyChildren H par D).card : ℝ) - 1) * (2 : ℝ) =
              2 * ((n : ℝ) - (P.card : ℝ)) := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hdegR : (∑ D ∈ L_int, ((hierarchyChildren H par D).card : ℝ)) + (P.card : ℝ) =
                (n : ℝ) + (L_int.card : ℝ) := by exact_mod_cast hdegL
            linarith
          linarith
        have hwt' : ∑ C ∈ H.erase Finset.univ, (h (par C) - h C) / 2 ≤ (n : ℝ) + 3 := by
          dsimp only [graphToMUTInstance] at hwt; push_cast at hwt; exact hwt
        exact_mod_cast (by linarith : (P.card : ℝ) ≤ 3)
      have hcov : ∀ v : Fin m, ∃ C ∈ P, v ∈ C := fun v => by
        have hclimb : ∀ (k : ℕ) (C : Finset (Fin m)), C ∈ H → h C < 4 → v ∈ C →
            n - C.card ≤ k → ∃ D ∈ P, v ∈ D := by
          intro k; induction k with
          | zero =>
              intro C _ hC4 _ hle
              have hfull : C = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ C)
                (by simp [m, hlen]; omega)
              rw [hfull] at hC4; linarith
          | succ k ih =>
              intro C hCH hC4 hvC hle
              have hne : C ≠ Finset.univ := fun he => by rw [he] at hC4; linarith
              by_cases hp4 : 4 ≤ h (par C)
              · exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hCH⟩, hC4, hp4⟩, hvC⟩
              · have hp := hpar C hCH hne; have hlt := Finset.card_lt_card hp.2.1
                exact ih (par C) hp.1 (lt_of_not_ge hp4) (hp.2.1.1 hvC) (by omega)
        exact hclimb n {v} (hH.2.1 v) (by rw [hleaf v]; norm_num) (Finset.mem_singleton_self v) (by omega)
      let L_P := P.toList
      have hLP_len : L_P.length ≤ 3 := by dsimp only [L_P]; rw [Finset.length_toList]; exact hP_le3
      have hex_idx : ∀ u : Fin n, ∃ idx : Fin 3, ∃ hlt : idx.val < L_P.length,
          eFin.symm u ∈ L_P[idx.val]'hlt := fun u => by
        obtain ⟨C, hCP, huC⟩ := hcov (eFin.symm u)
        obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hCP)
        have hidx' : idx < L_P.length := hidx
        exact ⟨⟨idx, by omega⟩, hidx', hval ▸ huC⟩
      classical
      choose χ hχ_lt hχ_mem using hex_idx
      refine ⟨χ, fun u v hadj heq => ?_⟩
      have hne : eFin.symm u ≠ eFin.symm v := fun he => by
        have huv : u = v := by simpa using congrArg eFin he
        subst huv; rw [G.irrefl] at hadj; cases hadj
      have hCP : L_P[(χ u).val]'(hχ_lt u) ∈ P := Finset.mem_toList.mp (List.getElem_mem (hχ_lt u))
      have hCH := (Finset.mem_erase.mp (Finset.mem_filter.mp hCP).1).2; have hC4 := (Finset.mem_filter.mp hCP).2.1
      have hv_in : eFin.symm v ∈ L_P[(χ u).val]'(hχ_lt u) := by
        have hv' := hχ_mem v
        have : L_P[(χ v).val]'(hχ_lt v) = L_P[(χ u).val]'(hχ_lt u) := by congr 1; exact congrArg Fin.val heq.symm
        exact this ▸ hv'
      have hd := hdom (eFin.symm u) (eFin.symm v) _ hCH (hχ_mem u) hv_in; rw [hM] at hd
      simp only [hne, ↓reduceIte, Equiv.apply_symm_apply, hadj, Nat.cast_ofNat] at hd; linarith

/-- Constructive `3-SAT → MINIMUM ULTRAMETRIC TREE` reduction composing `threeSATTo3Color` with
`graphToMUTInstance`. -/
def reduce3SATToMUT {n : ℕ} (φ : GJS3SAT n) : MinimumUltrametricTreeInstance := graphToMUTInstance (threeSATTo3Color φ)

/-- Well-formedness of `reduce3SATToMUT φ`. -/
theorem reduce3SATToMUT_wellFormed {n : ℕ} (φ : GJS3SAT n) :
    MinimumUltrametricTreeWellFormed (reduce3SATToMUT φ) :=
  graphToMUTInstance_wellFormed (by unfold threeSATTo3ColorVerts; omega) (threeSATTo3Color φ)

/-- **Wu–Chao–Tang (1999) `3-SAT → MINIMUM ULTRAMETRIC TREE` Equivalence (`reduce3SATToMUT_iff`):**
Discharges the `NP`-hardness half of `MinimumUltrametricTreeWanted.lean` from `3-SAT`. -/
theorem reduce3SATToMUT_iff {n : ℕ} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ MinimumUltrametricTreeFeasible (reduce3SATToMUT φ) :=
  (threeSATTo3Color_iff φ).trans (threeColor_iff_mut (by unfold threeSATTo3ColorVerts; omega) (threeSATTo3Color φ))

/-- Constructive `CNF-SAT → MINIMUM ULTRAMETRIC TREE` reduction composing `cnfTo3SAT` with
`reduce3SATToMUT`. -/
def reduceCNFToMUT (φ : Fortune79.CNFFormula) : MinimumUltrametricTreeInstance := reduce3SATToMUT (cnfTo3SAT φ).2

/-- Well-formedness of `reduceCNFToMUT φ`. -/
theorem reduceCNFToMUT_wellFormed (φ : Fortune79.CNFFormula) :
    MinimumUltrametricTreeWellFormed (reduceCNFToMUT φ) := reduce3SATToMUT_wellFormed (cnfTo3SAT φ).2

/-- **End-to-End `CNF-SAT → MINIMUM ULTRAMETRIC TREE` Equivalence (`reduceCNFToMUT_iff`):** -/
theorem reduceCNFToMUT_iff {φ : Fortune79.CNFFormula} (hWF : Fortune79.WellFormedCNF φ) :
    Fortune79.IsSat φ ↔ MinimumUltrametricTreeFeasible (reduceCNFToMUT φ) :=
  (cnfTo3SAT_iff hWF).trans (reduce3SATToMUT_iff (cnfTo3SAT φ).2)

end PNP.FKW95KM86WCT99LInfVsL1UltrametricCore
