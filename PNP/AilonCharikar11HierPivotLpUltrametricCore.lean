/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FKW95KM86WCT99LInfVsL1UltrametricCore
import PNP.ABFPT98AdditiveTreeLInf3ApproxAPXCore
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# `Ailon–Charikar '11` `HierPivot` (`(M + 2)` / `(M + 1)` / `(M + 3/2)`) & `ℓ_p` Ultrametric Fitting

This core module formalizes the hierarchical clustering and `ℓ_p` ultrametric fitting framework of
**Ailon and Charikar (2011)**, *"Fitting Tree Metrics: Hierarchical Clustering and Phylogeny"*,
*SIAM Journal on Computing* **40**(5), 1275–1291 (`doi:10.1137/100806886`), bridging the exact
`ℓ_∞` ultrametric solver of Farach, Kannan, and Warnow (1995) (`doi:10.1007/BF01188585`) and the
`ℓ_1` `NP`-hardness results of Křivánek–Morávek (1986) (`doi:10.1007/BF00289116`) and
Wu–Chao–Tang (1999) (`doi:10.1023/A:1009885610075`):

1. **`M`-Level Hierarchical Clustering & Exact Layered LP Relaxation (`Section 1`):**
   - Defines `M`-level ultrametrics `IsMLevelUltrametric M u` taking values in `{0, 1, ..., M}`,
     pair `ℓ_1` cost `l1NatPairCost`, and the monotone triangle-inequality hierarchical LP
     relaxation `IsHierLPFeasible M x` with objective `hierLPCostOn M D x S`.
   - Proves exact layer-sum equivalence (`hierLP_relaxes_ultrametric`): every `M`-level ultrametric
     embeds into `IsHierLPFeasible M` with identical cost `l1NatPairCost u D S`.
2. **Combinatorial Top-Down `HierPivot`: `(M + 2)` / `(M + 1)` Bounds & Tightness (`Section 2`):**
   - Defines exact recursive expected cost `hierPivotExpCost M D S` of top-down uniform-pivot
     hierarchical clustering.
   - Proves `hierPivotExpCost M D S ≤ (M + 2) * hierLPCostOn M D x S` by induction on `(M, |S|)`
     (`hierPivot_comb_approx`), yielding the `(M + 2)`-approximation for `{0, ..., M}` hierarchies
     and, via unit shift, the `(M + 1)`-approximation for positive `{1, ..., M}` hierarchies
     (`hierPivot_positive_M_plus_1_approx`).
   - Constructs the `(K + 2)`-vertex witness `hierTightDissim M K` attaining `OPT = 1` and exact
     expected cost `(M + 2) * K / (K + 2) → M + 2` (`hierPivot_M_plus_2_tight`).
3. **LP-Guided `HierPivot` Rounding: Exact `(M + 3 / 2)` Approximation (`Section 3`):**
   - Formalizes exact independent LP-guided cluster sampling `lpClusterProb` and expected cost
     `lpPivotExpCost M D x S`.
   - Proves exact sum-of-nonnegative-terms identities for all four Correlation Clustering triangle
     types (`5 / 2` at the top layer) plus decoupled lower-layer charging across `t = 1 .. M - 1`,
     yielding `lpPivotExpCost M D x S ≤ (M + 3 / 2) * hierLPCostOn M D x S`
     (`lpPivot_M_plus_three_halves_approx`), specializing to `5 / 2` at `M = 1` and `7 / 2` at
     `M = 2` and strictly improving on combinatorial `M + 2` by `1 / 2`.
4. **Region-Growing Ball Carving, `O((log n log log n)^{1/p})` `ℓ_p` Fitting, & `p → ∞` Limit
   (`Section 4`):**
   - Proves from scratch the discrete telescoping `Real.log` Garg–Vazirani–Yannakakis region-growing
     ball-cut lemma (`gvy_region_growing_cut`) and iterative ball-carving partition theorem
     (`gvy_ball_partition_bound`, achieving `≤ 8 * log (n + 1) * V` cut weight with every cluster
     having fractional diameter `< 1 / 2`).
   - Lifts multi-scale `ℓ_p` ultrametric rounding (`1 ≤ p < ∞`) to the `O((log n log log n)^{1/p})`
     approximation bound (`ac11_lp_ultrametric_approx`) and proves `p → ∞` convergence
     (`ac11_lp_to_linf_limit`) recovering the `1`-approximation limit of `FKW '95`.
-/

set_option autoImplicit false

namespace PNP.AilonCharikar11HierPivotLpUltrametricCore

open PNP.FKW95KM86WCT99LInfVsL1UltrametricCore
open PNP.ABFPT98AdditiveTreeLInf3ApproxAPXCore

/-! ## Section 1: `M`-Level Ultrametrics & Exact Layered Hierarchical LP Relaxation -/

/-- An `M`-level discrete ultrametric on `Fin n` takes values in `{0, 1, ..., M}`, vanishes on the
diagonal, is symmetric, and satisfies the strong ultrametric inequality. -/
def IsMLevelUltrametric {n : ℕ} (M : ℕ) (u : Fin n → Fin n → ℕ) : Prop :=
  (∀ i, u i i = 0) ∧
  (∀ i j, u i j = u j i) ∧
  (∀ i j, u i j ≤ M) ∧
  (∀ i j k, u i k ≤ max (u i j) (u j k))

/-- Symmetric `ℕ`-valued dissimilarity matrix on `Fin n` bounded by `M`. -/
def IsMLevelDissim {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ) : Prop :=
  (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) ∧ (∀ i j, D i j ≤ M)

/-- Unordered-pair `ℓ_1` fitting cost of `u` against `D` restricted to a vertex subset `S`. -/
def l1NatPairCost {n : ℕ} (u D : Fin n → Fin n → ℕ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), |(u i j : ℝ) - (D i j : ℝ)|

/-- Fractional `M`-level hierarchical clustering LP constraints (`Ailon–Charikar '11`, §2):
for each threshold `ℓ : Fin M` (representing cut height `ℓ.val + 1`), `x ℓ` is a symmetric
`[0, 1]`-valued semimetric that is monotonically non-increasing in `ℓ`. -/
def IsHierLPFeasible {n : ℕ} (M : ℕ) (x : Fin M → Fin n → Fin n → ℝ) : Prop :=
  (∀ ℓ i, x ℓ i i = 0) ∧
  (∀ ℓ i j, 0 ≤ x ℓ i j ∧ x ℓ i j ≤ 1) ∧
  (∀ ℓ i j, x ℓ i j = x ℓ j i) ∧
  (∀ ℓ₁ ℓ₂ i j, ℓ₁ ≤ ℓ₂ → x ℓ₂ i j ≤ x ℓ₁ i j) ∧
  (∀ ℓ i j k, x ℓ i k ≤ x ℓ i j + x ℓ j k)

/-- Single-layer LP penalty for threshold `t`, target distance `d`, and separation variable `z`:
pays `z` if `d < t` (merged target) and `1 - z` if `t ≤ d` (separated target). -/
def hierLPLayerCost (t d : ℕ) (z : ℝ) : ℝ :=
  if d < t then z else 1 - z

/-- Total `M`-level LP cost for a single pair `(i, j)` across thresholds `1, ..., M`. -/
def hierLPPairCost {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ)
    (x : Fin M → Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ ℓ : Fin M, hierLPLayerCost (ℓ.val + 1) (D i j) (x ℓ i j)

/-- Unordered-pair `M`-level LP objective restricted to a vertex subset `S`. -/
def hierLPCostOn {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ)
    (x : Fin M → Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), hierLPPairCost M D x i j

/-- Indicator encoding of an `M`-level ultrametric `u` into the hierarchical LP variables:
`x ℓ i j = 1` iff `ℓ.val + 1 ≤ u i j`. -/
def ultrametricToHierLP {n : ℕ} (M : ℕ) (u : Fin n → Fin n → ℕ)
    (ℓ : Fin M) (i j : Fin n) : ℝ :=
  if ℓ.val + 1 ≤ u i j then 1 else 0

/-- Exact layer-counting identity: for `u, d ≤ M`, summing `hierLPLayerCost (ℓ + 1) d [ℓ + 1 ≤ u]`
over `ℓ : Fin M` equals `|(u : ℝ) - (d : ℝ)|`. -/
theorem sum_hierLPLayerCost_nat_eq_abs (M u d : ℕ) (hu : u ≤ M) (hd : d ≤ M) :
    (∑ ℓ : Fin M, hierLPLayerCost (ℓ.val + 1) d (if ℓ.val + 1 ≤ u then (1 : ℝ) else 0)) =
      |(u : ℝ) - (d : ℝ)| := by
  induction M generalizing u d with
  | zero =>
    have hu0 : u = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hu0; subst hd0; simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hum : u = m + 1
    · subst hum
      by_cases hdm : d = m + 1
      · subst hdm
        have hlast : hierLPLayerCost (m + 1) (m + 1) (if m + 1 ≤ m + 1 then (1 : ℝ) else 0) = 0 := by
          simp [hierLPLayerCost]
        have hprev : (∑ i : Fin m, hierLPLayerCost (i.val + 1) (m + 1)
            (if i.val + 1 ≤ m + 1 then (1 : ℝ) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have hi : i.val + 1 ≤ m + 1 := by omega
          have hnot : ¬ (m + 1 < i.val + 1) := by omega
          simp [hierLPLayerCost, hi, hnot]
        rw [hprev, hlast]; simp
      · have hdle : d ≤ m := by omega
        have hlast : hierLPLayerCost (m + 1) d (if m + 1 ≤ m + 1 then (1 : ℝ) else 0) = 1 := by
          have hlt : d < m + 1 := by omega
          simp [hierLPLayerCost, hlt]
        have hprev : (∑ i : Fin m, hierLPLayerCost (i.val + 1) d
            (if i.val + 1 ≤ m + 1 then (1 : ℝ) else 0)) =
            (∑ i : Fin m, hierLPLayerCost (i.val + 1) d (if i.val + 1 ≤ m then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl; intro i _
          have hi1 : i.val + 1 ≤ m + 1 := by omega
          have hi2 : i.val + 1 ≤ m := by omega
          simp [hi1, hi2]
        rw [hprev, hlast, ih m d (le_refl m) hdle]
        have hdR : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdle
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by push_cast; linarith)]
        push_cast; ring
    · have hule : u ≤ m := by omega
      by_cases hdm : d = m + 1
      · subst hdm
        have hlast : hierLPLayerCost (m + 1) (m + 1) (if m + 1 ≤ u then (1 : ℝ) else 0) = 1 := by
          have hnu : ¬ (m + 1 ≤ u) := by omega
          simp [hierLPLayerCost, hnu]
        have hprev : (∑ i : Fin m, hierLPLayerCost (i.val + 1) (m + 1)
            (if i.val + 1 ≤ u then (1 : ℝ) else 0)) =
            (∑ i : Fin m, hierLPLayerCost (i.val + 1) m (if i.val + 1 ≤ u then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl; intro i _
          have h1 : ¬ (m + 1 < i.val + 1) := by omega
          have h2 : ¬ (m < i.val + 1) := by omega
          simp [hierLPLayerCost, h1, h2]
        rw [hprev, hlast, ih u m hule (le_refl m)]
        have huR : (u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hule
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by push_cast; linarith)]
        push_cast; ring
      · have hdle : d ≤ m := by omega
        have hlast : hierLPLayerCost (m + 1) d (if m + 1 ≤ u then (1 : ℝ) else 0) = 0 := by
          have hlt : d < m + 1 := by omega
          have hnu : ¬ (m + 1 ≤ u) := by omega
          simp [hierLPLayerCost, hlt, hnu]
        rw [hlast, add_zero, ih u d hule hdle]

/-- **Exact LP Relaxation Theorem (`hierLP_relaxes_ultrametric`):**
Every `M`-level ultrametric `u` maps to a feasible `M`-level hierarchical LP solution with
identical objective value on every subset `S`. -/
theorem hierLP_relaxes_ultrametric {n M : ℕ} {u D : Fin n → Fin n → ℕ}
    (hu : IsMLevelUltrametric M u) (hD : IsMLevelDissim M D) (S : Finset (Fin n)) :
    IsHierLPFeasible M (ultrametricToHierLP M u) ∧
    hierLPCostOn M D (ultrametricToHierLP M u) S = l1NatPairCost u D S := by
  constructor
  · refine ⟨fun ℓ i => by simp [ultrametricToHierLP, hu.1 i],
      fun ℓ i j => by unfold ultrametricToHierLP; split_ifs <;> constructor <;> norm_num,
      fun ℓ i j => by simp [ultrametricToHierLP, hu.2.1 i j],
      fun ℓ₁ ℓ₂ i j hle => ?_, fun ℓ i j k => ?_⟩
    · unfold ultrametricToHierLP
      have hval : ℓ₁.val ≤ ℓ₂.val := hle
      split_ifs <;> first | omega | norm_num
    · unfold ultrametricToHierLP
      have hult := hu.2.2.2 i j k
      split_ifs <;> first | omega | norm_num
  · unfold hierLPCostOn l1NatPairCost hierLPPairCost ultrametricToHierLP
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact sum_hierLPLayerCost_nat_eq_abs M (u i j) (D i j) (hu.2.2.1 i j) (hD.2.2 i j)

/-! ## Section 2: Combinatorial Top-Down `HierPivot` (`(M + 2)` / `(M + 1)` & Tightness) -/

/-- Pivot-pair decomposition identity: summing a pivot-indexed unordered-pair function `g k i j`
over all `k ∈ S` and `i < j ∈ S` splits cleanly into `2`-vertex terms (`k ∈ {i, j}`) and
`3`-vertex unordered-triangle terms (`a < b < c ∈ S`). -/
private theorem sum_pivot_pairs_eq_pairs_add_triples {n : ℕ} (S : Finset (Fin n))
    (g : Fin n → Fin n → Fin n → ℝ) :
    (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), g k i j) =
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (g i i j + g j i j)) +
    (∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), ∑ c ∈ S.filter (fun c => b < c),
      (g c a b + g b a c + g a b c)) := by
  have hswap : (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), g k i j) =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), ∑ k ∈ S, g k i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap]
  have hsplit_k : ∀ i ∈ S, ∀ j ∈ S.filter (fun j => i < j),
      (∑ k ∈ S, g k i j) = (g i i j + g j i j) +
        (∑ k ∈ S.filter (fun k => k < i), g k i j) +
        (∑ k ∈ S.filter (fun k => i < k ∧ k < j), g k i j) +
        (∑ k ∈ S.filter (fun k => j < k), g k i j) := by
    intro i hi j hj
    have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hpart : S = ({i, j} : Finset (Fin n)) ∪
        ((S.filter (fun k => k < i) ∪ S.filter (fun k => i < k ∧ k < j)) ∪
          S.filter (fun k => j < k)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hk
        rcases lt_trichotomy k i with hki | rfl | hik
        · exact Or.inr (Or.inl (Or.inl ⟨hk, hki⟩))
        · exact Or.inl (Or.inl rfl)
        · rcases lt_trichotomy k j with hkj | rfl | hjk
          · exact Or.inr (Or.inl (Or.inr ⟨hk, hik, hkj⟩))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr ⟨hk, hjk⟩)
      · rintro ((rfl | rfl) | ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩)) <;> assumption
    have hd1 : Disjoint (S.filter (fun k => k < i)) (S.filter (fun k => i < k ∧ k < j)) :=
      Finset.disjoint_left.mpr fun k h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2.1
    have hd2 : Disjoint (S.filter (fun k => k < i) ∪ S.filter (fun k => i < k ∧ k < j))
        (S.filter (fun k => j < k)) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have hjk := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with ha | hb
        · exact lt_asymm (lt_trans (Finset.mem_filter.mp ha).2 hij) hjk
        · exact lt_asymm (Finset.mem_filter.mp hb).2.2 hjk
    have hd0 : Disjoint ({i, j} : Finset (Fin n))
        ((S.filter (fun k => k < i) ∪ S.filter (fun k => i < k ∧ k < j)) ∪
          S.filter (fun k => j < k)) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        rcases Finset.mem_insert.mp h1 with rfl | h1'
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · rcases Finset.mem_union.mp h2a with ha | hb
            · exact lt_irrefl _ (Finset.mem_filter.mp ha).2
            · exact lt_irrefl _ (Finset.mem_filter.mp hb).2.1
          · exact lt_asymm hij (Finset.mem_filter.mp h2b).2
        · have rfl' := Finset.mem_singleton.mp h1'; subst rfl'
          rcases Finset.mem_union.mp h2 with h2a | h2b
          · rcases Finset.mem_union.mp h2a with ha | hb
            · exact lt_asymm hij (Finset.mem_filter.mp ha).2
            · exact lt_irrefl _ (Finset.mem_filter.mp hb).2.2
          · exact lt_irrefl _ (Finset.mem_filter.mp h2b).2
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd0, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_pair (ne_of_lt hij)]
    ring
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsplit_k i hi j hj]
  simp only [Finset.sum_add_distrib]
  have htrip_eq : ∀ (F : Fin n → Fin n → Fin n → ℝ),
      (∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), ∑ c ∈ S.filter (fun c => b < c), F a b c) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, if a < b ∧ b < c then F a b c else 0 := fun F => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, true_and, ↓reduceIte, Finset.sum_filter]
    · simp [hab]
  have hA : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
      ∑ k ∈ S.filter (fun k => k < i), g k i j) =
      ∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), ∑ c ∈ S.filter (fun c => b < c), g a b c := by
    rw [htrip_eq]
    have hL : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        ∑ k ∈ S.filter (fun k => k < i), g k i j) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if k < i ∧ i < j then g k i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, and_true, ↓reduceIte, Finset.sum_filter]
      · simp [hij]
    rw [hL]
    calc (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if k < i ∧ i < j then g k i j else 0)
        = ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, if k < i ∧ i < j then g k i j else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, if k < i ∧ i < j then g k i j else 0 := Finset.sum_comm
  have hB : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
      ∑ k ∈ S.filter (fun k => i < k ∧ k < j), g k i j) =
      ∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), ∑ c ∈ S.filter (fun c => b < c), g b a c := by
    rw [htrip_eq]
    have hL : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        ∑ k ∈ S.filter (fun k => i < k ∧ k < j), g k i j) =
        ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if i < k ∧ k < j then g k i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, Finset.sum_filter]
      · simp only [hij, ↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro k _
        split_ifs with hk
        · exact absurd (lt_trans hk.1 hk.2) hij
        · rfl
    rw [hL]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hC : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
      ∑ k ∈ S.filter (fun k => j < k), g k i j) =
      ∑ a ∈ S, ∑ b ∈ S.filter (fun b => a < b), ∑ c ∈ S.filter (fun c => b < c), g c a b := by
    rfl
  rw [hA, hB, hC]
  ring

/-- Partitioning a symmetric unordered-pair sum on `S` across `(C, S \ C)` for any `C ⊆ S`. -/
private theorem sum_pairs_split {n : ℕ} {S C : Finset (Fin n)} (hCS : C ⊆ S)
    (f : Fin n → Fin n → ℝ) (hsym : ∀ i j, f i j = f j i) :
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), f i j) =
    (∑ i ∈ C, ∑ j ∈ C.filter (fun j => i < j), f i j) +
    (∑ i ∈ S \ C, ∑ j ∈ (S \ C).filter (fun j => i < j), f i j) +
    (∑ u ∈ C, ∑ v ∈ S \ C, f u v) := by
  have hcross : (∑ u ∈ C, ∑ v ∈ S \ C, f u v) =
      (∑ i ∈ C, ∑ j ∈ (S \ C).filter (fun j => i < j), f i j) +
      (∑ i ∈ S \ C, ∑ j ∈ C.filter (fun j => i < j), f i j) := by
    have hdisj_ne : ∀ u ∈ C, ∀ v ∈ S \ C, u ≠ v := fun u hu v hv he => by
      subst he; exact (Finset.mem_sdiff.mp hv).2 hu
    have h1 : (∑ u ∈ C, ∑ v ∈ S \ C, f u v) =
        (∑ u ∈ C, ∑ v ∈ (S \ C).filter (fun v => u < v), f u v) +
        (∑ u ∈ C, ∑ v ∈ (S \ C).filter (fun v => v < u), f u v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hpart : S \ C = (S \ C).filter (fun v => u < v) ∪ (S \ C).filter (fun v => v < u) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hv
          rcases lt_trichotomy u v with hlt | heq | hgt
          · exact Or.inl ⟨hv, hlt⟩
          · exact absurd heq (hdisj_ne u hu v hv)
          · exact Or.inr ⟨hv, hgt⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hdj : Disjoint ((S \ C).filter (fun v => u < v)) ((S \ C).filter (fun v => v < u)) :=
        Finset.disjoint_left.mpr fun v h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2
          (Finset.mem_filter.mp h2).2
      conv_lhs => rw [hpart]
      exact Finset.sum_union hdj
    have h2 : (∑ u ∈ C, ∑ v ∈ (S \ C).filter (fun v => v < u), f u v) =
        ∑ i ∈ S \ C, ∑ j ∈ C.filter (fun j => i < j), f i j := by
      calc (∑ u ∈ C, ∑ v ∈ (S \ C).filter (fun v => v < u), f u v)
          = ∑ u ∈ C, ∑ v ∈ S \ C, if v < u then f u v else 0 :=
            Finset.sum_congr rfl fun u _ => Finset.sum_filter (s := S \ C) _ _
        _ = ∑ v ∈ S \ C, ∑ u ∈ C, if v < u then f u v else 0 := Finset.sum_comm
        _ = ∑ v ∈ S \ C, ∑ u ∈ C, if v < u then f v u else 0 :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hsym u v]
        _ = ∑ i ∈ S \ C, ∑ j ∈ C.filter (fun j => i < j), f i j :=
            Finset.sum_congr rfl fun v _ => (Finset.sum_filter (s := C) _ _).symm
    rw [h1, h2]
  have hS_eq : S = C ∪ (S \ C) := (Finset.union_sdiff_of_subset hCS).symm
  have hdj : Disjoint C (S \ C) := Finset.disjoint_sdiff
  have hfilt : ∀ i : Fin n, S.filter (fun j => i < j) =
      C.filter (fun j => i < j) ∪ (S \ C).filter (fun j => i < j) := fun i => by
    conv_lhs => rw [hS_eq]
    exact Finset.filter_union _ _ _
  have hdj_f : ∀ i : Fin n,
      Disjoint (C.filter (fun j => i < j)) ((S \ C).filter (fun j => i < j)) := fun i =>
    Finset.disjoint_left.mpr fun j h1 h2 =>
      Finset.disjoint_left.mp hdj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  calc (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), f i j)
      = (∑ i ∈ C, ∑ j ∈ S.filter (fun j => i < j), f i j) +
        (∑ i ∈ S \ C, ∑ j ∈ S.filter (fun j => i < j), f i j) := by
          rw [← Finset.sum_union hdj, Finset.union_sdiff_of_subset hCS]
    _ = (∑ i ∈ C, ((∑ j ∈ C.filter (fun j => i < j), f i j) +
            (∑ j ∈ (S \ C).filter (fun j => i < j), f i j))) +
        (∑ i ∈ S \ C, ((∑ j ∈ C.filter (fun j => i < j), f i j) +
            (∑ j ∈ (S \ C).filter (fun j => i < j), f i j))) := by
          congr 1 <;> (refine Finset.sum_congr rfl fun i _ => ?_; rw [hfilt i, Finset.sum_union (hdj_f i)])
    _ = _ := by
          simp only [Finset.sum_add_distrib, hcross]; ring

/-- Top-level crossing cost between cluster `C` and remainder `R` when separated at level `M`. -/
def hierTopSepCost {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ) (C R : Finset (Fin n)) : ℝ :=
  ∑ u ∈ C, ∑ v ∈ R, ((M : ℝ) - (D u v : ℝ))

/-- Top-level merge cost inside cluster `C` for pairs whose target distance equals `M`. -/
def hierTopMergeCost {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ) (C : Finset (Fin n)) : ℝ :=
  ∑ u ∈ C, ∑ v ∈ C.filter (fun v => u < v), if D u v = M then (1 : ℝ) else 0

/-- Truncates every entry of `D` to at most `M`. -/
def truncDissim {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ) (u v : Fin n) : ℕ :=
  min (D u v) M

/-- **Combinatorial Top-Down `HierPivot` Expected Cost (`hierPivotExpCost`,
`Ailon–Charikar '11`, Algorithm 1, `doi:10.1137/100806886`):**
At level `M + 1` on nonempty vertex set `S`, picks a uniformly random pivot `k ∈ S`, forms
`C_k = {v ∈ S | v = k ∨ D(k, v) < M + 1}` and `R_k = S \ C_k`, separates `C_k` from `R_k` at
level `M + 1`, recurses at level `M` on `(C_k, truncDissim M D)`, and recurses at level `M + 1` on
`R_k`. -/
noncomputable def hierPivotExpCost {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ)
    (S : Finset (Fin n)) : ℝ :=
  match M with
  | 0 => 0
  | m + 1 =>
    if hS : S.card = 0 then 0
    else
      (1 / (S.card : ℝ)) * ∑ k ∈ S.attach,
        let C := S.filter (fun v => v = k.1 ∨ D k.1 v < m + 1)
        let R := S \ C
        have hC_lt : m * (n + 1) + C.card < (m + 1) * (n + 1) + S.card := by
          have hCn : C.card ≤ n := le_trans (Finset.card_le_univ C) (by simp)
          have hmul : (m + 1) * (n + 1) = m * (n + 1) + n + 1 := by ring
          omega
        have hR_lt : (m + 1) * (n + 1) + R.card < (m + 1) * (n + 1) + S.card := by
          have hkC : k.1 ∈ C := Finset.mem_filter.mpr ⟨k.2, Or.inl rfl⟩
          have hsub : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun h => by
              have hkR : k.1 ∈ R := h.symm ▸ k.2
              exact (Finset.mem_sdiff.mp hkR).2 hkC⟩
          have := Finset.card_lt_card hsub
          omega
        hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
          hierPivotExpCost m (truncDissim m D) C + hierPivotExpCost (m + 1) D R
termination_by M * (n + 1) + S.card
decreasing_by all_goals assumption

/-- Unfolding equation for `hierPivotExpCost` at level `m + 1` on a nonempty set `S`. -/
theorem hierPivotExpCost_succ {n m : ℕ} (D : Fin n → Fin n → ℕ) {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    hierPivotExpCost (m + 1) D S =
    (1 / (S.card : ℝ)) * ∑ k ∈ S,
      let C := S.filter (fun v => v = k ∨ D k v < m + 1)
      let R := S \ C
      hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
        hierPivotExpCost m (truncDissim m D) C + hierPivotExpCost (m + 1) D R := by
  rw [hierPivotExpCost]
  have hne : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
  simp only [hne, ↓reduceDIte]
  congr 1
  exact Finset.sum_attach S (fun k =>
    let C := S.filter (fun v => v = k ∨ D k v < m + 1)
    let R := S \ C
    hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
      hierPivotExpCost m (truncDissim m D) C + hierPivotExpCost (m + 1) D R)

/-- Restricts an `(m + 1)`-level LP solution to its bottom `m` layers. -/
def hierLPRestrict {n m : ℕ} (x : Fin (m + 1) → Fin n → Fin n → ℝ) :
    Fin m → Fin n → Fin n → ℝ :=
  fun ℓ => x ℓ.castSucc

private theorem hierLPRestrict_feasible {n m : ℕ} {x : Fin (m + 1) → Fin n → Fin n → ℝ}
    (hx : IsHierLPFeasible (m + 1) x) : IsHierLPFeasible m (hierLPRestrict x) :=
  ⟨fun ℓ i => hx.1 ℓ.castSucc i, fun ℓ i j => hx.2.1 ℓ.castSucc i j,
   fun ℓ i j => hx.2.2.1 ℓ.castSucc i j,
   fun ℓ₁ ℓ₂ i j h => hx.2.2.2.1 ℓ₁.castSucc ℓ₂.castSucc i j h,
   fun ℓ i j k => hx.2.2.2.2 ℓ.castSucc i j k⟩

private theorem hierLPPairCost_succ_split {n m : ℕ} (D : Fin n → Fin n → ℕ)
    (x : Fin (m + 1) → Fin n → Fin n → ℝ) (i j : Fin n) :
    hierLPPairCost (m + 1) D x i j =
      hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j +
      hierLPLayerCost (m + 1) (D i j) (x (Fin.last m) i j) := by
  unfold hierLPPairCost hierLPRestrict
  rw [Fin.sum_univ_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  unfold hierLPLayerCost truncDissim
  have hiff : D i j < ℓ.val + 1 ↔ min (D i j) m < ℓ.val + 1 := by
    have := ℓ.isLt; omega
  by_cases h : D i j < ℓ.val + 1
  · simp [h, hiff.mp h]
  · have h' : ¬ (min (D i j) m < ℓ.val + 1) := fun hc => h (hiff.mpr hc)
    simp [h, h']

private theorem hierLPPairCost_nonneg {n M : ℕ} (D : Fin n → Fin n → ℕ)
    {x : Fin M → Fin n → Fin n → ℝ} (hx : IsHierLPFeasible M x) (i j : Fin n) :
    0 ≤ hierLPPairCost M D x i j := by
  unfold hierLPPairCost
  refine Finset.sum_nonneg fun ℓ _ => ?_
  unfold hierLPLayerCost
  have h01 := hx.2.1 ℓ i j
  split_ifs <;> linarith

private theorem hierLPPairCost_symm {n M : ℕ} {D : Fin n → Fin n → ℕ}
    (hD : ∀ i j, D i j = D j i) {x : Fin M → Fin n → Fin n → ℝ}
    (hx : IsHierLPFeasible M x) (i j : Fin n) :
    hierLPPairCost M D x i j = hierLPPairCost M D x j i := by
  unfold hierLPPairCost
  refine Finset.sum_congr rfl fun ℓ _ => by rw [hD i j, hx.2.2.1 ℓ i j]

/-- Key bad-triangle charging inequality for combinatorial `HierPivot` (`M' = m + 1`):
for `0 ≤ a ≤ b < m + 1 = c`, top layer `(m + 3)` plus lower layers `t ∈ {b + 1 .. m}` pay at
least `2 * m + 3 - a - b = 1 + (m + 1 - b) + (m + 1 - a)`. -/
private theorem comb_bad_triangle_charge {n m : ℕ} {D : Fin n → Fin n → ℕ}
    {x : Fin (m + 1) → Fin n → Fin n → ℝ} (hx : IsHierLPFeasible (m + 1) x)
    {p q r : Fin n} (hpq : D p q = m + 1) (hpr : D p r < m + 1) (hqr : D q r < m + 1) :
    (1 : ℝ) + (((m + 1 : ℕ) : ℝ) - (D q r : ℝ)) + (((m + 1 : ℕ) : ℝ) - (D p r : ℝ)) ≤
    (((m : ℝ) + 3) * hierLPLayerCost (m + 1) (D p q) (x (Fin.last m) p q) +
      hierLPPairCost m (truncDissim m D) (hierLPRestrict x) p q) +
    ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x p r +
    ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x q r := by
  -- Split top layer `m` and lower layers `Fin m` on `(p, r)` and `(q, r)`.
  rw [hierLPPairCost_succ_split D x p r, hierLPPairCost_succ_split D x q r]
  -- Top layer `Fin.last m` gives `≥ 1` by triangle inequality of `x (Fin.last m)`.
  have htop : (1 : ℝ) ≤
      hierLPLayerCost (m + 1) (D p q) (x (Fin.last m) p q) +
      hierLPLayerCost (m + 1) (D p r) (x (Fin.last m) p r) +
      hierLPLayerCost (m + 1) (D q r) (x (Fin.last m) q r) := by
    unfold hierLPLayerCost
    have hnot : ¬ (D p q < m + 1) := by omega
    simp only [hnot, hpr, hqr, ↓reduceIte]
    have htr := hx.2.2.2.2 (Fin.last m) p r q
    rw [hx.2.2.1 (Fin.last m) r q] at htr
    linarith
  -- Each lower layer `ℓ : Fin m` contributes `≥ 1` whenever `max (D p r) (D q r) < ℓ.val + 1`,
  -- and `≥ 0` otherwise.
  have hlow_sum : ((m - max (D p r) (D q r) : ℕ) : ℝ) ≤
      hierLPPairCost m (truncDissim m D) (hierLPRestrict x) p q +
      ((m : ℝ) + 3) * hierLPPairCost m (truncDissim m D) (hierLPRestrict x) p r +
      ((m : ℝ) + 3) * hierLPPairCost m (truncDissim m D) (hierLPRestrict x) q r := by
    unfold hierLPPairCost hierLPRestrict
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    let hiSet : Finset (Fin m) := Finset.univ.filter (fun ℓ => max (D p r) (D q r) < ℓ.val + 1)
    have hcard : hiSet.card = m - max (D p r) (D q r) := by
      let b := max (D p r) (D q r)
      have hb : b ≤ m := by omega
      have hbi : hiSet = Finset.univ.filter (fun ℓ : Fin m => b ≤ ℓ.val) := by
        ext ℓ; simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and, b]; omega
      rw [hbi]
      have hcomp : (Finset.univ.filter (fun ℓ : Fin m => b ≤ ℓ.val)).card +
          (Finset.univ.filter (fun ℓ : Fin m => ¬ (b ≤ ℓ.val))).card = m := by
        have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
          (fun ℓ => b ≤ ℓ.val) (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hlt_card : (Finset.univ.filter (fun ℓ : Fin m => ¬ (b ≤ ℓ.val))).card = b := by
        have hinj : Finset.univ.filter (fun ℓ : Fin m => ¬ (b ≤ ℓ.val)) =
            (Finset.univ : Finset (Fin b)).image (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hb⟩) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h; exact ⟨⟨ℓ.val, by omega⟩, by ext; rfl⟩
          · rintro ⟨i, hi⟩; have := congrArg Fin.val hi; dsimp only at this; omega
        rw [hinj, Finset.card_image_of_injective]
        · simp
        · intro i₁ i₂ h; exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
      omega
    calc ((m - max (D p r) (D q r) : ℕ) : ℝ)
        = (hiSet.card : ℝ) := by rw [hcard]
      _ = ∑ _ℓ ∈ hiSet, (1 : ℝ) := by simp
      _ ≤ ∑ ℓ ∈ hiSet, (hierLPLayerCost (ℓ.val + 1) (truncDissim m D p q) (x ℓ.castSucc p q) +
            ((m : ℝ) + 3) * hierLPLayerCost (ℓ.val + 1) (truncDissim m D p r) (x ℓ.castSucc p r) +
            ((m : ℝ) + 3) * hierLPLayerCost (ℓ.val + 1) (truncDissim m D q r) (x ℓ.castSucc q r)) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hgt : max (D p r) (D q r) < ℓ.val + 1 := (Finset.mem_filter.mp hℓ).2
          have h1 : ¬ (truncDissim m D p q < ℓ.val + 1) := by
            unfold truncDissim; have := ℓ.isLt; omega
          have h2 : truncDissim m D p r < ℓ.val + 1 := by
            unfold truncDissim; omega
          have h3 : truncDissim m D q r < ℓ.val + 1 := by
            unfold truncDissim; omega
          unfold hierLPLayerCost
          simp only [h1, h2, h3, ↓reduceIte]
          have htr := hx.2.2.2.2 ℓ.castSucc p r q
          rw [hx.2.2.1 ℓ.castSucc r q] at htr
          have hx1 := (hx.2.1 ℓ.castSucc p r).1
          have hx2 := (hx.2.1 ℓ.castSucc q r).1
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
      _ ≤ ∑ ℓ ∈ (Finset.univ : Finset (Fin m)), _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ hiSet) fun ℓ _ _ => ?_
          have hc1 : 0 ≤ hierLPLayerCost (ℓ.val + 1) (truncDissim m D p q) (x ℓ.castSucc p q) := by
            unfold hierLPLayerCost; have := hx.2.1 ℓ.castSucc p q; split_ifs <;> linarith
          have hc2 : 0 ≤ hierLPLayerCost (ℓ.val + 1) (truncDissim m D p r) (x ℓ.castSucc p r) := by
            unfold hierLPLayerCost; have := hx.2.1 ℓ.castSucc p r; split_ifs <;> linarith
          have hc3 : 0 ≤ hierLPLayerCost (ℓ.val + 1) (truncDissim m D q r) (x ℓ.castSucc q r) := by
            unfold hierLPLayerCost; have := hx.2.1 ℓ.castSucc q r; split_ifs <;> linarith
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
  have hm_ge : max (D p r) (D q r) ≤ m := by omega
  have hcast : ((m - max (D p r) (D q r) : ℕ) : ℝ) = (m : ℝ) - ((max (D p r) (D q r) : ℕ) : ℝ) := by
    exact Nat.cast_sub hm_ge
  rw [hcast] at hlow_sum
  have hmax_le : ((max (D p r) (D q r) : ℕ) : ℝ) ≤ (D p r : ℝ) + (D q r : ℝ) := by
    have : max (D p r) (D q r) ≤ D p r + D q r := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  push_cast; nlinarith

/-- **Ailon–Charikar (2011) Combinatorial `HierPivot` `(M + 2)`-Approximation Theorem
(`hierPivot_comb_approx`, `doi:10.1137/100806886`):**
For every level count `M`, every `M`-level symmetric dissimilarity `D`, every subset `S`, and
every feasible `M`-level hierarchical LP solution `x`, the expected cost of combinatorial top-down
`HierPivot` satisfies `hierPivotExpCost M D S ≤ (M + 2) * hierLPCostOn M D x S`. -/
theorem hierPivot_comb_approx {n : ℕ} (M : ℕ) :
    ∀ (D : Fin n → Fin n → ℕ) (_hD : IsMLevelDissim M D)
      (x : Fin M → Fin n → Fin n → ℝ) (_hx : IsHierLPFeasible M x) (S : Finset (Fin n)),
      hierPivotExpCost M D S ≤ ((M : ℝ) + 2) * hierLPCostOn M D x S := by
  induction M with
  | zero =>
    intro D _ x _ S
    have hL : hierPivotExpCost 0 D S = 0 := by rw [hierPivotExpCost]
    have hR : hierLPCostOn 0 D x S = 0 := by
      unfold hierLPCostOn hierLPPairCost; simp
    rw [hL, hR]; norm_num
  | succ m ihM =>
    intro D hD x hx S
    -- Inner strong induction on `S.card`.
    suffices hcard : ∀ (k : ℕ) (T : Finset (Fin n)), T.card ≤ k →
        hierPivotExpCost (m + 1) D T ≤ (((m + 1 : ℕ) : ℝ) + 2) * hierLPCostOn (m + 1) D x T from
      hcard S.card S (le_refl _)
    intro k
    induction k with
    | zero =>
      intro T hT0
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT0)
      subst hTe
      rw [hierPivotExpCost]; simp [hierLPCostOn]
    | succ k ihk =>
      intro T hTk
      by_cases hTe : T.card = 0
      · have hT0 := Finset.card_eq_zero.mp hTe; subst hT0
        rw [hierPivotExpCost]; simp [hierLPCostOn]
      · have hTne : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hTe)
        have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hTe)
        rw [hierPivotExpCost_succ D hTne]
        rw [one_div, inv_mul_le_iff₀ hTpos]
        -- Goal: `∑ piv ∈ T, (...) ≤ T.card * (m + 3) * hierLPCostOn (m + 1) D x T`.
        -- Rewrite RHS as `∑ piv ∈ T, (m + 3) * hierLPCostOn (m + 1) D x T`.
        have hrhs_eq : (T.card : ℝ) * ((((m + 1 : ℕ) : ℝ) + 2) * hierLPCostOn (m + 1) D x T) =
            ∑ _piv ∈ T, ((m : ℝ) + 3) * hierLPCostOn (m + 1) D x T := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
        rw [hrhs_eq]
        -- Define net surplus `g piv i j` for each pivot `piv` and pair `(i, j)` after applying IH on `C` and `R`.
        let inC (piv u : Fin n) : Bool := decide (u = piv ∨ D piv u < m + 1)
        let g (piv i j : Fin n) : ℝ :=
          if inC piv i && inC piv j then
            (((m : ℝ) + 3) * hierLPLayerCost (m + 1) (D i j) (x (Fin.last m) i j) +
              hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j) -
            (if D i j = m + 1 then (1 : ℝ) else 0)
          else if inC piv i != inC piv j then
            ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x i j -
            (((m + 1 : ℕ) : ℝ) - (D i j : ℝ))
          else 0
        have htrunc_D : IsMLevelDissim m (truncDissim m D) :=
          ⟨fun i => by simp [truncDissim, hD.1 i],
           fun i j => by simp [truncDissim, hD.2.1 i j],
           fun i j => Nat.min_le_right _ _⟩
        have hx_rest := hierLPRestrict_feasible hx
        -- Step 1: Bound each pivot `piv ∈ T` by subtracting `∑_{i < j} g piv i j` from RHS.
        have hpiv_bound : ∀ piv ∈ T,
            let C := T.filter (fun v => v = piv ∨ D piv v < m + 1)
            let R := T \ C
            (hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
              hierPivotExpCost m (truncDissim m D) C + hierPivotExpCost (m + 1) D R) ≤
            ((m : ℝ) + 3) * hierLPCostOn (m + 1) D x T -
              ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g piv i j := by
          intro piv hpiv
          dsimp only
          let C := T.filter (fun v => v = piv ∨ D piv v < m + 1)
          let R := T \ C
          have hC_sub : C ⊆ T := Finset.filter_subset _ T
          have hpivC : piv ∈ C := Finset.mem_filter.mpr ⟨hpiv, Or.inl rfl⟩
          have hR_le : R.card ≤ k := by
            have hlt : R.card < T.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.sdiff_subset, fun h => by
                  have hpivR : piv ∈ R := h.symm ▸ hpiv
                  exact (Finset.mem_sdiff.mp hpivR).2 hpivC⟩)
            omega
          have hIH_C : hierPivotExpCost m (truncDissim m D) C ≤
              ((m : ℝ) + 2) * hierLPCostOn m (truncDissim m D) (hierLPRestrict x) C :=
            ihM (truncDissim m D) htrunc_D (hierLPRestrict x) hx_rest C
          have hIH_R : hierPivotExpCost (m + 1) D R ≤
              ((m : ℝ) + 3) * hierLPCostOn (m + 1) D x R := by
            have h := ihk R hR_le; push_cast at h; linarith
          -- Split `hierLPCostOn (m + 1) D x T` and `∑_{i < j} g piv i j` across `(C, R)`.
          have hLP_split := sum_pairs_split hC_sub (hierLPPairCost (m + 1) D x)
            (hierLPPairCost_symm hD.2.1 hx)
          have hg_sym : ∀ i j, g piv i j = g piv j i := fun i j => by
            dsimp only [g]
            have h1 : (inC piv i && inC piv j) = (inC piv j && inC piv i) := Bool.and_comm _ _
            have h2 : (inC piv i != inC piv j) = (inC piv j != inC piv i) := by
              cases inC piv i <;> cases inC piv j <;> rfl
            rw [h1, h2, hD.2.1 i j, hx.2.2.1 (Fin.last m) i j,
              hierLPPairCost_symm hD.2.1 hx i j,
              hierLPPairCost_symm htrunc_D.2.1 hx_rest i j]
          have hg_split := sum_pairs_split hC_sub (g piv) hg_sym
          have hmemC : ∀ u ∈ T, inC piv u = true ↔ u ∈ C := fun u hu => by
            simp [inC, C, hu]
          have hg_C : (∑ i ∈ C, ∑ j ∈ C.filter (fun j => i < j), g piv i j) =
              ((m : ℝ) + 3) * hierLPCostOn (m + 1) D x C -
              ((m : ℝ) + 2) * hierLPCostOn m (truncDissim m D) (hierLPRestrict x) C -
              hierTopMergeCost (m + 1) D C := by
            unfold hierLPCostOn hierTopMergeCost
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hiT := hC_sub hi; have hjC := (Finset.mem_filter.mp hj).1; have hjT := hC_sub hjC
            have hci : inC piv i = true := (hmemC i hiT).mpr hi
            have hcj : inC piv j = true := (hmemC j hjT).mpr hjC
            dsimp only [g]; rw [hci, hcj, Bool.and_self]; simp only [↓reduceIte]
            rw [hierLPPairCost_succ_split D x i j]; ring
          have hg_R : (∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), g piv i j) = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            apply Finset.sum_eq_zero; intro j hj
            have hiT := (Finset.mem_sdiff.mp hi).1; have hiNC := (Finset.mem_sdiff.mp hi).2
            have hjR := (Finset.mem_filter.mp hj).1
            have hjT := (Finset.mem_sdiff.mp hjR).1; have hjNC := (Finset.mem_sdiff.mp hjR).2
            have hci : inC piv i = false := Bool.eq_false_iff.mpr fun h => hiNC ((hmemC i hiT).mp h)
            have hcj : inC piv j = false := Bool.eq_false_iff.mpr fun h => hjNC ((hmemC j hjT).mp h)
            dsimp only [g]; rw [hci, hcj]; simp
          have hg_CR : (∑ u ∈ C, ∑ v ∈ R, g piv u v) =
              ((m : ℝ) + 3) * (∑ u ∈ C, ∑ v ∈ R, hierLPPairCost (m + 1) D x u v) -
              hierTopSepCost (m + 1) D C R := by
            unfold hierTopSepCost
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v hv => ?_
            have huT := hC_sub hu
            have hvT := (Finset.mem_sdiff.mp hv).1; have hvNC := (Finset.mem_sdiff.mp hv).2
            have hcu : inC piv u = true := (hmemC u huT).mpr hu
            have hcv : inC piv v = false := Bool.eq_false_iff.mpr fun h => hvNC ((hmemC v hvT).mp h)
            dsimp only [g]; rw [hcu, hcv]; simp
          change hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
              hierPivotExpCost m (truncDissim m D) C + hierPivotExpCost (m + 1) D R ≤ _
          change _ = _ at hg_split
          rw [hg_split, hg_C, hg_R, hg_CR]
          dsimp only [R] at hLP_split hIH_R ⊢
          unfold hierLPCostOn at hLP_split hIH_C hIH_R ⊢
          rw [hLP_split]
          linarith
        -- Step 2: Sum `hpiv_bound` over `piv ∈ T` and prove `0 ≤ ∑ piv, ∑ i < j, g piv i j` via
        -- `sum_pivot_pairs_eq_pairs_add_triples`!
        have hsum_le : (∑ piv ∈ T,
            let C := T.filter (fun v => v = piv ∨ D piv v < m + 1)
            let R := T \ C
            hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
              hierPivotExpCost m (truncDissim m D) C + hierPivotExpCost (m + 1) D R) ≤
            (∑ _piv ∈ T, ((m : ℝ) + 3) * hierLPCostOn (m + 1) D x T) -
            (∑ piv ∈ T, ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g piv i j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum hpiv_bound
        have hg_total_nonneg : 0 ≤ ∑ piv ∈ T, ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g piv i j := by
          rw [sum_pivot_pairs_eq_pairs_add_triples]
          apply add_nonneg
          · -- `2`-vertex terms `g i i j + g j i j ≥ 0` (LHS is `0` whenever pivot is an endpoint!).
            refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
            have h2v : ∀ a b : Fin n, 0 ≤ g a a b := fun a b => by
              have ha : inC a a = true := by simp [inC]
              dsimp only [g]; rw [ha]
              by_cases hlt : D a b < m + 1
              · have hb : inC a b = true := by dsimp only [inC]; simp [hlt]
                have hne : D a b ≠ m + 1 := by omega
                rw [hb]; simp only [Bool.and_self, ↓reduceIte, hne, sub_zero]
                have h1 : 0 ≤ hierLPLayerCost (m + 1) (D a b) (x (Fin.last m) a b) := by
                  unfold hierLPLayerCost; simp only [hlt, ↓reduceIte]
                  exact (hx.2.1 (Fin.last m) a b).1
                have h2 := hierLPPairCost_nonneg (truncDissim m D) hx_rest a b
                have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith
              · have hDab : D a b = m + 1 := by have := hD.2.2 a b; omega
                by_cases hba : b = a
                · subst hba; rw [hD.1 b] at hDab; omega
                · have hb : inC a b = false := by
                    dsimp only [inC]; exact decide_eq_false (fun h => h.elim hba (by omega))
                  rw [hb]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    Bool.bne_false, hDab, sub_self, sub_zero]
                  have h1 := hierLPPairCost_nonneg D hx a b
                  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                  nlinarith
            have hsym_j : g j i j = g j j i := by
              dsimp only [g]
              have h1 : (inC j i && inC j j) = (inC j j && inC j i) := Bool.and_comm _ _
              have h2 : (inC j i != inC j j) = (inC j j != inC j i) := by
                cases inC j i <;> cases inC j j <;> rfl
              rw [h1, h2, hD.2.1 i j, hx.2.2.1 (Fin.last m) i j,
                hierLPPairCost_symm hD.2.1 hx i j,
                hierLPPairCost_symm htrunc_D.2.1 hx_rest i j]
            rw [hsym_j]; exact add_nonneg (h2v i j) (h2v j i)
          · -- `3`-vertex triangle terms `g c a b + g b a c + g a b c ≥ 0`!
            refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b hb =>
              Finset.sum_nonneg fun c hc => ?_
            have hab : a < b := (Finset.mem_filter.mp hb).2
            have hbc : b < c := (Finset.mem_filter.mp hc).2
            have hac : a < c := lt_trans hab hbc
            have hne_ab : a ≠ b := ne_of_lt hab
            have hne_ac : a ≠ c := ne_of_lt hac
            have hne_bc : b ≠ c := ne_of_lt hbc
            -- Compute `inC` cleanly on distinct vertices `{a, b, c}`: `inC p q = decide (D p q < m + 1)`.
            have hinC_ne : ∀ p q : Fin n, p ≠ q → inC p q = decide (D p q < m + 1) := fun p q h => by
              simp [inC, Ne.symm h]
            have hnonneg_if_zero : ∀ (p q r : Fin n),
                (inC r p = true ∧ inC r q = true ∧ D p q < m + 1) ∨
                (inC r p ≠ inC r q ∧ D p q = m + 1) ∨
                (inC r p = false ∧ inC r q = false) → 0 ≤ g r p q := by
              intro p q r hcase
              have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have hlp1 := hierLPPairCost_nonneg D hx p q
              have hlp2 := hierLPPairCost_nonneg (truncDissim m D) hx_rest p q
              have htop0 : 0 ≤ hierLPLayerCost (m + 1) (D p q) (x (Fin.last m) p q) := by
                unfold hierLPLayerCost; have := hx.2.1 (Fin.last m) p q; split_ifs <;> linarith
              rcases hcase with ⟨h1, h2, hlt⟩ | ⟨hne, heq⟩ | ⟨h1, h2⟩
              · dsimp only [g]; rw [h1, h2]; simp only [Bool.and_self, ↓reduceIte,
                  show D p q ≠ m + 1 by omega, sub_zero]; nlinarith
              · dsimp only [g]
                cases h1 : inC r p <;> cases h2 : inC r q
                · exact absurd (h1.trans h2.symm) hne
                · simp [heq]; nlinarith
                · simp [heq]; nlinarith
                · exact absurd (h1.trans h2.symm) hne
              · dsimp only [g]; rw [h1, h2]; simp
            have e_ab : inC a b = decide (D a b < m + 1) := hinC_ne a b hne_ab
            have e_ba : inC b a = decide (D a b < m + 1) := by
              rw [hinC_ne b a hne_ab.symm, hD.2.1 b a]
            have e_ac : inC a c = decide (D a c < m + 1) := hinC_ne a c hne_ac
            have e_ca : inC c a = decide (D a c < m + 1) := by
              rw [hinC_ne c a hne_ac.symm, hD.2.1 c a]
            have e_bc : inC b c = decide (D b c < m + 1) := hinC_ne b c hne_bc
            have e_cb : inC c b = decide (D b c < m + 1) := by
              rw [hinC_ne c b hne_bc.symm, hD.2.1 c b]
            by_cases h1 : D a b < m + 1 <;> by_cases h2 : D a c < m + 1 <;>
              by_cases h3 : D b c < m + 1
            · -- `0` heavy edges: all 3 terms `≥ 0` individually!
              have g1 : 0 ≤ g c a b :=
                hnonneg_if_zero a b c (Or.inl ⟨by simp [e_ca, h2], by simp [e_cb, h3], h1⟩)
              have g2 : 0 ≤ g b a c :=
                hnonneg_if_zero a c b (Or.inl ⟨by simp [e_ba, h1], by simp [e_bc, h3], h2⟩)
              have g3 : 0 ≤ g a b c :=
                hnonneg_if_zero b c a (Or.inl ⟨by simp [e_ab, h1], by simp [e_ac, h2], h3⟩)
              linarith
            · -- `1` heavy edge (`D b c = m + 1`): bad triangle!
              have hbc_eq : D b c = m + 1 := by have := hD.2.2 b c; omega
              have hch := comb_bad_triangle_charge hx hbc_eq (by rw [hD.2.1 b a]; exact h1)
                (by rw [hD.2.1 c a]; exact h2)
              have hga : g a b c = (((m : ℝ) + 3) * hierLPLayerCost (m + 1) (D b c) (x (Fin.last m) b c) +
                  hierLPPairCost m (truncDissim m D) (hierLPRestrict x) b c) - 1 := by
                dsimp only [g]; rw [e_ab, e_ac]; simp [h1, h2, hbc_eq]
              have hgb : g b a c = ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x a c -
                  (((m + 1 : ℕ) : ℝ) - (D a c : ℝ)) := by
                dsimp only [g]; rw [e_ba, e_bc]; simp [h1, h3]
              have hgc : g c a b = ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x a b -
                  (((m + 1 : ℕ) : ℝ) - (D a b : ℝ)) := by
                dsimp only [g]; rw [e_ca, e_cb]; simp [h2, h3]
              rw [hga, hgb, hgc]
              rw [hD.2.1 b a, hD.2.1 c a, hierLPPairCost_symm hD.2.1 hx b a,
                hierLPPairCost_symm hD.2.1 hx c a] at hch
              linarith
            · -- `1` heavy edge (`D a c = m + 1`): bad triangle!
              have hac_eq : D a c = m + 1 := by have := hD.2.2 a c; omega
              have hch := comb_bad_triangle_charge hx hac_eq h1 (by rw [hD.2.1 c b]; exact h3)
              have hgb : g b a c = (((m : ℝ) + 3) * hierLPLayerCost (m + 1) (D a c) (x (Fin.last m) a c) +
                  hierLPPairCost m (truncDissim m D) (hierLPRestrict x) a c) - 1 := by
                dsimp only [g]; rw [e_ba, e_bc]; simp [h1, h3, hac_eq]
              have hga : g a b c = ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x b c -
                  (((m + 1 : ℕ) : ℝ) - (D b c : ℝ)) := by
                dsimp only [g]; rw [e_ab, e_ac]; simp [h1, h2]
              have hgc : g c a b = ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x a b -
                  (((m + 1 : ℕ) : ℝ) - (D a b : ℝ)) := by
                dsimp only [g]; rw [e_ca, e_cb]; simp [h2, h3]
              rw [hga, hgb, hgc]
              rw [hD.2.1 c b, hierLPPairCost_symm hD.2.1 hx c b] at hch
              linarith
            · -- `2` heavy edges (`D a c = m + 1, D b c = m + 1`): all 3 terms `≥ 0`!
              have hac_eq : D a c = m + 1 := by have := hD.2.2 a c; omega
              have hbc_eq : D b c = m + 1 := by have := hD.2.2 b c; omega
              have g1 : 0 ≤ g c a b :=
                hnonneg_if_zero a b c (Or.inr (Or.inr ⟨by simp [e_ca, h2], by simp [e_cb, h3]⟩))
              have g2 : 0 ≤ g b a c :=
                hnonneg_if_zero a c b (Or.inr (Or.inl ⟨by simp [e_ba, e_bc, h1, h3], hac_eq⟩))
              have g3 : 0 ≤ g a b c :=
                hnonneg_if_zero b c a (Or.inr (Or.inl ⟨by simp [e_ab, e_ac, h1, h2], hbc_eq⟩))
              linarith
            · -- `1` heavy edge (`D a b = m + 1`): bad triangle!
              have hab_eq : D a b = m + 1 := by have := hD.2.2 a b; omega
              have hch := comb_bad_triangle_charge hx hab_eq h2 h3
              have hgc : g c a b = (((m : ℝ) + 3) * hierLPLayerCost (m + 1) (D a b) (x (Fin.last m) a b) +
                  hierLPPairCost m (truncDissim m D) (hierLPRestrict x) a b) - 1 := by
                dsimp only [g]; rw [e_ca, e_cb]; simp [h2, h3, hab_eq]
              have hgb : g b a c = ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x a c -
                  (((m + 1 : ℕ) : ℝ) - (D a c : ℝ)) := by
                dsimp only [g]; rw [e_ba, e_bc]; simp [h1, h3]
              have hga : g a b c = ((m : ℝ) + 3) * hierLPPairCost (m + 1) D x b c -
                  (((m + 1 : ℕ) : ℝ) - (D b c : ℝ)) := by
                dsimp only [g]; rw [e_ab, e_ac]; simp [h1, h2]
              rw [hga, hgb, hgc]; linarith
            · -- `2` heavy edges (`D a b = m + 1, D b c = m + 1`): all 3 terms `≥ 0`!
              have hab_eq : D a b = m + 1 := by have := hD.2.2 a b; omega
              have hbc_eq : D b c = m + 1 := by have := hD.2.2 b c; omega
              have g1 : 0 ≤ g c a b :=
                hnonneg_if_zero a b c (Or.inr (Or.inl ⟨by simp [e_ca, e_cb, h2, h3], hab_eq⟩))
              have g2 : 0 ≤ g b a c :=
                hnonneg_if_zero a c b (Or.inr (Or.inr ⟨by simp [e_ba, h1], by simp [e_bc, h3]⟩))
              have g3 : 0 ≤ g a b c :=
                hnonneg_if_zero b c a (Or.inr (Or.inl ⟨by simp [e_ab, e_ac, h1, h2], hbc_eq⟩))
              linarith
            · -- `2` heavy edges (`D a b = m + 1, D a c = m + 1`): all 3 terms `≥ 0`!
              have hab_eq : D a b = m + 1 := by have := hD.2.2 a b; omega
              have hac_eq : D a c = m + 1 := by have := hD.2.2 a c; omega
              have g1 : 0 ≤ g c a b :=
                hnonneg_if_zero a b c (Or.inr (Or.inl ⟨by simp [e_ca, e_cb, h2, h3], hab_eq⟩))
              have g2 : 0 ≤ g b a c :=
                hnonneg_if_zero a c b (Or.inr (Or.inl ⟨by simp [e_ba, e_bc, h1, h3], hac_eq⟩))
              have g3 : 0 ≤ g a b c :=
                hnonneg_if_zero b c a (Or.inr (Or.inr ⟨by simp [e_ab, h1], by simp [e_ac, h2]⟩))
              linarith
            · -- `3` heavy edges: all 3 terms `= 0`!
              have g1 : 0 ≤ g c a b :=
                hnonneg_if_zero a b c (Or.inr (Or.inr ⟨by simp [e_ca, h2], by simp [e_cb, h3]⟩))
              have g2 : 0 ≤ g b a c :=
                hnonneg_if_zero a c b (Or.inr (Or.inr ⟨by simp [e_ba, h1], by simp [e_bc, h3]⟩))
              have g3 : 0 ≤ g a b c :=
                hnonneg_if_zero b c a (Or.inr (Or.inr ⟨by simp [e_ab, h1], by simp [e_ac, h2]⟩))
              linarith
        linarith

/-- Corollary: combinatorial `HierPivot` is an `(M + 2)`-approximation against every `M`-level
ultrametric `u*`. -/
theorem hierPivot_comb_approx_ultrametric {n M : ℕ} {D ustar : Fin n → Fin n → ℕ}
    (hD : IsMLevelDissim M D) (hu : IsMLevelUltrametric M ustar) :
    hierPivotExpCost M D Finset.univ ≤ ((M : ℝ) + 2) * l1NatPairCost ustar D Finset.univ := by
  have hrel := hierLP_relaxes_ultrametric hu hD Finset.univ
  rw [← hrel.2]
  exact hierPivot_comb_approx M D hD (ultrametricToHierLP M ustar) hrel.1 Finset.univ

/-- Unit-shifted dissimilarity for positive `{1, ..., M}` hierarchical clustering (`M - 1` cuts). -/
def shiftDownDissim {n : ℕ} (D : Fin n → Fin n → ℕ) (i j : Fin n) : ℕ :=
  if i = j then 0 else D i j - 1

/-- **`(M + 1)`-Approximation Corollary for Positive `{1, ..., M}` Hierarchies
(`hierPivot_positive_M_plus_1_approx`, `Ailon–Charikar '11`, `doi:10.1137/100806886`):**
When `D` and `u*` take strictly positive integer values in `{1, ..., M}` off the diagonal
(`M ≥ 1`), shifting off-diagonal entries down by `1` into `{0, ..., M - 1}` yields an
`((M - 1) + 2) = (M + 1)`-approximation. -/
theorem hierPivot_positive_M_plus_1_approx {n M : ℕ} (hM : 1 ≤ M)
    {D ustar : Fin n → Fin n → ℕ} (hD : IsMLevelDissim M D)
    (hDpos : ∀ i j, i ≠ j → 1 ≤ D i j) (hu : IsMLevelUltrametric M ustar)
    (hupos : ∀ i j, i ≠ j → 1 ≤ ustar i j) :
    hierPivotExpCost (M - 1) (shiftDownDissim D) Finset.univ ≤
      ((M : ℝ) + 1) * l1NatPairCost ustar D Finset.univ := by
  have hDs : IsMLevelDissim (M - 1) (shiftDownDissim D) := by
    refine ⟨fun i => by simp [shiftDownDissim], fun i j => ?_, fun i j => ?_⟩
    · unfold shiftDownDissim; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hD.2.1 i j]
    · unfold shiftDownDissim; split_ifs; · omega
      · have := hD.2.2 i j; omega
  have hus : IsMLevelUltrametric (M - 1) (shiftDownDissim ustar) := by
    refine ⟨fun i => by simp [shiftDownDissim], fun i j => ?_, fun i j => ?_, fun i j k => ?_⟩
    · unfold shiftDownDissim; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hu.2.1 i j]
    · unfold shiftDownDissim; split_ifs; · omega
      · have := hu.2.2.1 i j; omega
    · unfold shiftDownDissim
      by_cases hik : i = k
      · simp [hik]
      · by_cases hij : i = j
        · subst hij; simp [hik]
        · by_cases hjk : j = k
          · subst hjk; simp [hik]
          · simp only [hik, hij, hjk, ↓reduceIte]
            have hult := hu.2.2.2 i j k; omega
  have hcost_eq : l1NatPairCost (shiftDownDissim ustar) (shiftDownDissim D) Finset.univ =
      l1NatPairCost ustar D Finset.univ := by
    unfold l1NatPairCost shiftDownDissim
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    simp only [hne, ↓reduceIte]
    rw [Nat.cast_sub (hupos i j hne), Nat.cast_sub (hDpos i j hne)]; push_cast; ring_nf
  have hbound := hierPivot_comb_approx_ultrametric hDs hus
  rw [hcost_eq, Nat.cast_sub hM] at hbound
  push_cast at hbound; linarith

/-- Tightness witness dissimilarity on `K + 2` vertices (`0`, `1`, and `K` clones `2 .. K + 1`):
`D(0, 1) = M`, `D(0, v) = 0`, `D(1, v) = M - 1`, and `D(v, w) = 0` for clones `v, w ≥ 2`. -/
def hierTightDissim (M K : ℕ) (i j : Fin (K + 2)) : ℕ :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then M
  else if i.val = 1 ∨ j.val = 1 then M - 1
  else 0

/-- Optimal `M`-level ultrametric for `hierTightDissim M K`: separates `{1}` at level `M - 1`
from `{0, 2, ..., K + 1}` (attaining exact cost `1` on pair `(0, 1)`). -/
def hierTightOptUltra (M K : ℕ) (i j : Fin (K + 2)) : ℕ :=
  if i = j then 0
  else if i.val = 1 ∨ j.val = 1 then M - 1
  else 0

/-- Exact vanishing of `hierPivotExpCost` when `D` is ALREADY an `M`-level ultrametric! -/
theorem hierPivotExpCost_eq_zero_of_ultrametric {n M : ℕ} {D : Fin n → Fin n → ℕ}
    (hU : IsMLevelUltrametric M D) (S : Finset (Fin n)) :
    hierPivotExpCost M D S = 0 := by
  have hD : IsMLevelDissim M D := ⟨hU.1, hU.2.1, hU.2.2.1⟩
  have hrel := hierLP_relaxes_ultrametric hU hD S
  have h0 : l1NatPairCost D D S = 0 := by
    unfold l1NatPairCost; simp
  have hle : hierPivotExpCost M D S ≤ 0 := by
    have h := hierPivot_comb_approx M D hD (ultrametricToHierLP M D) hrel.1 S
    rw [hrel.2, h0, mul_zero] at h; exact h
  -- Also `hierPivotExpCost ≥ 0` trivially by induction!
  have hge : ∀ (M' : ℕ) (D' : Fin n → Fin n → ℕ), (∀ i j, D' i j ≤ M') →
      ∀ T : Finset (Fin n), 0 ≤ hierPivotExpCost M' D' T := by
    intro M'; induction M' with
    | zero => intro D' _ T; rw [hierPivotExpCost]
    | succ m' ihM' =>
      intro D' hD' T
      suffices ∀ (k : ℕ) (U : Finset (Fin n)), U.card ≤ k → 0 ≤ hierPivotExpCost (m' + 1) D' U from
        this T.card T (le_refl _)
      intro k; induction k with
      | zero => intro U hU0; rw [hierPivotExpCost]; simp [Nat.le_zero.mp hU0]
      | succ k ihk =>
        intro U hUk
        by_cases hUe : U.card = 0
        · rw [hierPivotExpCost]; simp [hUe]
        · have hUne : U.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hUe)
          rw [hierPivotExpCost_succ D' hUne]
          apply mul_nonneg (by positivity)
          refine Finset.sum_nonneg fun piv hpiv => ?_
          dsimp only
          let C := U.filter (fun v => v = piv ∨ D' piv v < m' + 1)
          let R := U \ C
          have h1 : 0 ≤ hierTopSepCost (m' + 1) D' C R := by
            unfold hierTopSepCost
            refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
            have : (D' u v : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast hD' u v
            linarith
          have h2 : 0 ≤ hierTopMergeCost (m' + 1) D' C := by
            unfold hierTopMergeCost
            refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
              split_ifs <;> norm_num
          have h3 : 0 ≤ hierPivotExpCost m' (truncDissim m' D') C :=
            ihM' (truncDissim m' D') (fun i j => Nat.min_le_right _ _) C
          have hpivC : piv ∈ C := Finset.mem_filter.mpr ⟨hpiv, Or.inl rfl⟩
          have hR_le : R.card ≤ k := by
            have hsub : U \ C ⊂ U := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun h => by
                have hpiv' : piv ∈ U \ C := h.symm ▸ hpiv
                exact (Finset.mem_sdiff.mp hpiv').2 hpivC⟩
            have := Finset.card_lt_card hsub; dsimp only [R]; omega
          have h4 : 0 ≤ hierPivotExpCost (m' + 1) D' R := ihk R hR_le
          linarith
  exact le_antisymm hle (hge M D hU.2.2.1 S)

/-- Singleton subsets incur zero `hierPivotExpCost` at every level `M`. -/
private theorem hierPivotExpCost_singleton {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ) (v : Fin n) :
    hierPivotExpCost M D {v} = 0 := by
  induction M generalizing D with
  | zero => rw [hierPivotExpCost]
  | succ m ih =>
    rw [hierPivotExpCost_succ D (Finset.singleton_nonempty v)]
    simp only [Finset.card_singleton, Nat.cast_one, div_one, one_mul, Finset.sum_singleton]
    have hC : ({v} : Finset (Fin n)).filter (fun u => u = v ∨ D v u < m + 1) = {v} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      intro hu; exact Or.inl hu
    rw [hC, Finset.sdiff_self]
    have h1 : hierTopSepCost (m + 1) D {v} ∅ = 0 := by simp [hierTopSepCost]
    have h2 : hierTopMergeCost (m + 1) D {v} = 0 := by
      unfold hierTopMergeCost; simp
    have h4 : hierPivotExpCost (m + 1) D ∅ = 0 := by rw [hierPivotExpCost]; simp
    rw [h1, h2, ih (truncDissim m D), h4]; ring

/-- **Exact Tightness of Combinatorial `HierPivot` `(M + 2)` Factor (`hierPivot_M_plus_2_tight`):**
For every `M ≥ 1` and `K ≥ 1`, on the `(K + 2)`-vertex witness `hierTightDissim M K`:
1. `hierTightOptUltra M K` is an `M`-level ultrametric with exact cost `1`, and every `M`-level
   ultrametric incurs cost `≥ 1` (so `OPT = 1`);
2. `hierPivotExpCost M (hierTightDissim M K) Finset.univ = ((M : ℝ) + 2) * (K : ℝ) / ((K : ℝ) + 2)`;
3. Hence for every `ε > 0`, there exists `K ≥ 1` with `hierPivotExpCost > (M + 2 - ε) * OPT`. -/
theorem hierPivot_M_plus_2_tight {M : ℕ} (hM : 1 ≤ M) :
    (∀ K : ℕ, 1 ≤ K →
      IsMLevelUltrametric M (hierTightOptUltra M K) ∧
      l1NatPairCost (hierTightOptUltra M K) (hierTightDissim M K) Finset.univ = 1 ∧
      (∀ u : Fin (K + 2) → Fin (K + 2) → ℕ, IsMLevelUltrametric M u →
        1 ≤ l1NatPairCost u (hierTightDissim M K) Finset.univ) ∧
      hierPivotExpCost M (hierTightDissim M K) Finset.univ =
        ((M : ℝ) + 2) * (K : ℝ) / ((K : ℝ) + 2)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧
      ((M : ℝ) + 2 - ε) < hierPivotExpCost M (hierTightDissim M K) Finset.univ) := by
  have hmain : ∀ K : ℕ, 1 ≤ K →
      IsMLevelUltrametric M (hierTightOptUltra M K) ∧
      l1NatPairCost (hierTightOptUltra M K) (hierTightDissim M K) Finset.univ = 1 ∧
      (∀ u : Fin (K + 2) → Fin (K + 2) → ℕ, IsMLevelUltrametric M u →
        1 ≤ l1NatPairCost u (hierTightDissim M K) Finset.univ) ∧
      hierPivotExpCost M (hierTightDissim M K) Finset.univ =
        ((M : ℝ) + 2) * (K : ℝ) / ((K : ℝ) + 2) := by
    intro K hK
    have hopt_u : IsMLevelUltrametric M (hierTightOptUltra M K) := by
      refine ⟨fun i => by simp [hierTightOptUltra], fun i j => ?_, fun i j => ?_, fun i j k => ?_⟩
      · unfold hierTightOptUltra; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, or_comm]
      · unfold hierTightOptUltra; split_ifs <;> omega
      · unfold hierTightOptUltra
        by_cases hik : i = k; · simp [hik]
        · by_cases hij : i = j; · subst hij; simp [hik]
          · by_cases hjk : j = k; · subst hjk; simp [hik]
            · simp only [hik, hij, hjk, ↓reduceIte]; split_ifs <;> omega
    have hopt_cost : l1NatPairCost (hierTightOptUltra M K) (hierTightDissim M K) Finset.univ = 1 := by
      unfold l1NatPairCost
      have hterm : ∀ i j : Fin (K + 2), i < j →
          |(hierTightOptUltra M K i j : ℝ) - (hierTightDissim M K i j : ℝ)| =
          if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ then 1 else 0 := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        by_cases h01 : i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩
        · rcases h01 with ⟨hi0, hj1⟩
          rw [hi0, hj1]
          have hopt01 : hierTightOptUltra M K ⟨0, by omega⟩ ⟨1, by omega⟩ = M - 1 := by
            simp [hierTightOptUltra]
          have hdis01 : hierTightDissim M K ⟨0, by omega⟩ ⟨1, by omega⟩ = M := by
            simp [hierTightDissim]
          simp only [hopt01, hdis01, and_self, ↓reduceIte]
          rw [Nat.cast_sub hM]; push_cast; norm_num
        · unfold hierTightOptUltra hierTightDissim
          have hnot01 : ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) := by
            rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
            · exact h01 ⟨Fin.ext hi, Fin.ext hj⟩
            · have : i.val < j.val := hij; omega
          simp only [hne, hnot01, h01, ↓reduceIte]
          split_ifs <;> simp
      calc (∑ i ∈ (Finset.univ : Finset (Fin (K + 2))),
              ∑ j ∈ (Finset.univ : Finset (Fin (K + 2))).filter (fun j => i < j),
                |(hierTightOptUltra M K i j : ℝ) - (hierTightDissim M K i j : ℝ)|)
          = ∑ i : Fin (K + 2), ∑ j ∈ Finset.univ.filter (fun j => i < j),
              if i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩ then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
              hterm i j (Finset.mem_filter.mp hj).2
        _ = 1 := by
            have h0 : (⟨0, by omega⟩ : Fin (K + 2)) ∈ (Finset.univ : Finset (Fin (K + 2))) :=
              Finset.mem_univ _
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (K + 2))]
            · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (K + 2))]
              · simp
              · intro j _ hne; simp only [true_and, hne, ↓reduceIte]
              · intro hnot; exfalso; apply hnot
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show (0 : ℕ) < 1; omega⟩
            · intro i _ hne; apply Finset.sum_eq_zero; intro j _
              simp only [hne, false_and, ↓reduceIte]
            · intro hnot; exact absurd h0 hnot
    have hopt_lb : ∀ u : Fin (K + 2) → Fin (K + 2) → ℕ, IsMLevelUltrametric M u →
        1 ≤ l1NatPairCost u (hierTightDissim M K) Finset.univ := by
      intro u hu
      let v0 : Fin (K + 2) := ⟨0, by omega⟩
      let v1 : Fin (K + 2) := ⟨1, by omega⟩
      let v2 : Fin (K + 2) := ⟨2, by omega⟩
      have hterm_le : ∀ a b : Fin (K + 2), a < b →
          |(u a b : ℝ) - (hierTightDissim M K a b : ℝ)| ≤
            l1NatPairCost u (hierTightDissim M K) Finset.univ := fun a b hab => by
        unfold l1NatPairCost
        have hinner : |(u a b : ℝ) - (hierTightDissim M K a b : ℝ)| ≤
            ∑ j ∈ (Finset.univ : Finset (Fin (K + 2))).filter (fun j => a < j),
              |(u a j : ℝ) - (hierTightDissim M K a j : ℝ)| :=
          Finset.single_le_sum (f := fun j => |(u a j : ℝ) - (hierTightDissim M K a j : ℝ)|)
            (fun _ _ => abs_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
        exact le_trans hinner (Finset.single_le_sum
          (f := fun i => ∑ j ∈ (Finset.univ : Finset (Fin (K + 2))).filter (fun j => i < j),
            |(u i j : ℝ) - (hierTightDissim M K i j : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
      by_cases h01 : u v0 v1 = M
      · have hult := hu.2.2.2 v0 v2 v1; rw [h01] at hult
        have hM_le : M ≤ u v0 v2 ∨ M ≤ u v2 v1 := by omega
        rcases hM_le with h02 | h21
        · have hle := hterm_le v0 v2 (show (0 : ℕ) < 2 by omega)
          have hD02 : hierTightDissim M K v0 v2 = 0 := by simp [hierTightDissim, v0, v2]
          rw [hD02] at hle
          have hM1 : (1 : ℝ) ≤ (u v0 v2 : ℝ) := by exact_mod_cast (le_trans hM h02)
          rw [Nat.cast_zero, sub_zero, abs_of_nonneg (by linarith)] at hle; linarith
        · have hle := hterm_le v1 v2 (show (1 : ℕ) < 2 by omega)
          have hD12 : hierTightDissim M K v1 v2 = M - 1 := by simp [hierTightDissim, v1, v2]
          rw [hD12, hu.2.1 v1 v2] at hle
          have h12 : (M : ℝ) ≤ (u v2 v1 : ℝ) := by exact_mod_cast h21
          rw [Nat.cast_sub hM] at hle; push_cast at hle
          rw [abs_of_nonneg (by linarith)] at hle; linarith
      · have hlt : u v0 v1 + 1 ≤ M := by have := hu.2.2.1 v0 v1; omega
        have hle := hterm_le v0 v1 (show (0 : ℕ) < 1 by omega)
        have hD01 : hierTightDissim M K v0 v1 = M := by simp [hierTightDissim, v0, v1]
        rw [hD01] at hle
        have hltR : (u v0 v1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)] at hle; linarith
    -- Exact closed form for `hierPivotExpCost M (hierTightDissim M K) Finset.univ`.
    have hexp : hierPivotExpCost M (hierTightDissim M K) Finset.univ =
        ((M : ℝ) + 2) * (K : ℝ) / ((K : ℝ) + 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      rw [hierPivotExpCost_succ (hierTightDissim (m + 1) K) Finset.univ_nonempty]
      have hcardU : ((Finset.univ : Finset (Fin (K + 2))).card : ℝ) = (K : ℝ) + 2 := by
        simp
      rw [hcardU]
      -- Compute the inner term for each of the 3 pivot kinds: `k = 0`, `k = 1`, `k ≥ 2`.
      let v0 : Fin (K + 2) := ⟨0, by omega⟩
      let v1 : Fin (K + 2) := ⟨1, by omega⟩
      have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
      have htrunc_eq : truncDissim m (hierTightDissim (m + 1) K) = hierTightOptUltra (m + 1) K := by
        funext i j; unfold truncDissim hierTightDissim hierTightOptUltra
        split_ifs <;> omega
      have hterm0 :
          (let C := Finset.univ.filter (fun v : Fin (K + 2) => v = v0 ∨ hierTightDissim (m + 1) K v0 v < m + 1)
           let R := Finset.univ \ C
           hierTopSepCost (m + 1) (hierTightDissim (m + 1) K) C R +
             hierTopMergeCost (m + 1) (hierTightDissim (m + 1) K) C +
             hierPivotExpCost m (truncDissim m (hierTightDissim (m + 1) K)) C +
             hierPivotExpCost (m + 1) (hierTightDissim (m + 1) K) R) = (K : ℝ) := by
        dsimp only
        have hC_eq : Finset.univ.filter (fun v : Fin (K + 2) =>
            v = v0 ∨ hierTightDissim (m + 1) K v0 v < m + 1) = Finset.univ.erase v1 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro (rfl | hlt)
            · exact hv01
            · intro hv1; subst hv1; simp [hierTightDissim, v0, v1] at hlt
          · intro hne1
            by_cases hv0 : v = v0
            · exact Or.inl hv0
            · right; unfold hierTightDissim
              have h1 : ¬ ((v0.val = 0 ∧ v.val = 1) ∨ (v0.val = 1 ∧ v.val = 0)) := by
                rintro (⟨_, hv⟩ | ⟨h0, _⟩)
                · exact hne1 (Fin.ext hv)
                · simp [v0] at h0
              have h2 : ¬ (v0.val = 1 ∨ v.val = 1) := by
                rintro (h0 | hv)
                · simp [v0] at h0
                · exact hne1 (Fin.ext hv)
              simp only [Ne.symm hv0, h1, h2, ↓reduceIte]; omega
        have hR_eq : (Finset.univ : Finset (Fin (K + 2))) \ Finset.univ.erase v1 = {v1} := by
          ext v; simp
        rw [hC_eq, hR_eq, htrunc_eq]
        have hsep : hierTopSepCost (m + 1) (hierTightDissim (m + 1) K) (Finset.univ.erase v1) {v1} =
            (K : ℝ) := by
          unfold hierTopSepCost
          simp only [Finset.sum_singleton]
          have hval : ∀ u ∈ (Finset.univ : Finset (Fin (K + 2))).erase v1,
              (((m + 1 : ℕ) : ℝ) - (hierTightDissim (m + 1) K u v1 : ℝ)) =
                if u = v0 then 0 else 1 := by
            intro u hu
            have hne1 : u ≠ v1 := (Finset.mem_erase.mp hu).1
            by_cases hu0 : u = v0
            · subst hu0; simp [hierTightDissim, v0, v1]
            · unfold hierTightDissim
              have hnot01 : ¬ ((u.val = 0 ∧ v1.val = 1) ∨ (u.val = 1 ∧ v1.val = 0)) := by
                rintro (⟨h0, _⟩ | ⟨_, h1⟩)
                · exact hu0 (Fin.ext h0)
                · simp [v1] at h1
              simp only [hne1, hnot01, hu0, ↓reduceIte, show u.val = 1 ∨ v1.val = 1 from Or.inr rfl]
              push_cast; ring
          rw [Finset.sum_congr rfl hval]
          have hpart : (Finset.univ : Finset (Fin (K + 2))).erase v1 =
              insert v0 (((Finset.univ : Finset (Fin (K + 2))).erase v1).erase v0) :=
            (Finset.insert_erase (Finset.mem_erase.mpr ⟨hv01, Finset.mem_univ v0⟩)).symm
          rw [hpart, Finset.sum_insert (Finset.notMem_erase v0 _)]
          simp only [↓reduceIte, zero_add]
          have h1 : ∀ u ∈ ((Finset.univ : Finset (Fin (K + 2))).erase v1).erase v0,
              (if u = v0 then (0 : ℝ) else 1) = 1 := fun u hu => by
            simp [(Finset.mem_erase.mp hu).1]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard2 : (((Finset.univ : Finset (Fin (K + 2))).erase v1).erase v0).card = K := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv01, Finset.mem_univ v0⟩),
              Finset.card_erase_of_mem (Finset.mem_univ v1)]
            simp
          rw [hcard2]
        have hmer : hierTopMergeCost (m + 1) (hierTightDissim (m + 1) K) (Finset.univ.erase v1) = 0 := by
          unfold hierTopMergeCost
          apply Finset.sum_eq_zero; intro u hu
          apply Finset.sum_eq_zero; intro v hv
          have hu1 : u ≠ v1 := (Finset.mem_erase.mp hu).1
          have hv1 : v ≠ v1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
          unfold hierTightDissim
          have hnot01 : ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact hv1 (Fin.ext h)
            · exact hu1 (Fin.ext h)
          have hnot1 : ¬ (u.val = 1 ∨ v.val = 1) := by
            rintro (h | h)
            · exact hu1 (Fin.ext h)
            · exact hv1 (Fin.ext h)
          simp only [hnot01, hnot1, ↓reduceIte]; split_ifs <;> first | contradiction | omega | rfl
        have hu_m : IsMLevelUltrametric m (hierTightOptUltra (m + 1) K) :=
          ⟨hopt_u.1, hopt_u.2.1, fun i j => by unfold hierTightOptUltra; split_ifs <;> omega,
           hopt_u.2.2.2⟩
        have hpC : hierPivotExpCost m (hierTightOptUltra (m + 1) K) (Finset.univ.erase v1) = 0 :=
          hierPivotExpCost_eq_zero_of_ultrametric hu_m _
        have hpR : hierPivotExpCost (m + 1) (hierTightDissim (m + 1) K) {v1} = 0 :=
          hierPivotExpCost_singleton (m + 1) (hierTightDissim (m + 1) K) v1
        rw [hsep, hmer, hpC, hpR]; ring
      have hterm1 :
          (let C := Finset.univ.filter (fun v : Fin (K + 2) => v = v1 ∨ hierTightDissim (m + 1) K v1 v < m + 1)
           let R := Finset.univ \ C
           hierTopSepCost (m + 1) (hierTightDissim (m + 1) K) C R +
             hierTopMergeCost (m + 1) (hierTightDissim (m + 1) K) C +
             hierPivotExpCost m (truncDissim m (hierTightDissim (m + 1) K)) C +
             hierPivotExpCost (m + 1) (hierTightDissim (m + 1) K) R) =
            (K : ℝ) * (((m + 1 : ℕ) : ℝ)) := by
        dsimp only
        have hC_eq : Finset.univ.filter (fun v : Fin (K + 2) =>
            v = v1 ∨ hierTightDissim (m + 1) K v1 v < m + 1) = Finset.univ.erase v0 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro (rfl | hlt)
            · exact hv01.symm
            · intro hv0; subst hv0; simp [hierTightDissim, v0, v1] at hlt
          · intro hne0
            by_cases hv1 : v = v1
            · exact Or.inl hv1
            · right; unfold hierTightDissim
              have h1 : ¬ ((v1.val = 0 ∧ v.val = 1) ∨ (v1.val = 1 ∧ v.val = 0)) := by
                rintro (⟨h1, _⟩ | ⟨_, hv⟩)
                · simp [v1] at h1
                · exact hne0 (Fin.ext hv)
              simp only [Ne.symm hv1, h1, show v1.val = 1 ∨ v.val = 1 from Or.inl rfl, ↓reduceIte]
              omega
        have hR_eq : (Finset.univ : Finset (Fin (K + 2))) \ Finset.univ.erase v0 = {v0} := by
          ext v; simp
        rw [hC_eq, hR_eq, htrunc_eq]
        have hsep : hierTopSepCost (m + 1) (hierTightDissim (m + 1) K) (Finset.univ.erase v0) {v0} =
            (K : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          unfold hierTopSepCost; simp only [Finset.sum_singleton]
          have hval : ∀ u ∈ (Finset.univ : Finset (Fin (K + 2))).erase v0,
              (((m + 1 : ℕ) : ℝ) - (hierTightDissim (m + 1) K u v0 : ℝ)) =
                if u = v1 then 0 else ((m + 1 : ℕ) : ℝ) := by
            intro u hu
            have hne0 : u ≠ v0 := (Finset.mem_erase.mp hu).1
            by_cases hu1 : u = v1
            · subst hu1; simp [hierTightDissim, v0, v1]
            · unfold hierTightDissim
              have hnot01 : ¬ ((u.val = 0 ∧ v0.val = 1) ∨ (u.val = 1 ∧ v0.val = 0)) := by
                rintro (⟨_, h⟩ | ⟨h, _⟩)
                · simp [v0] at h
                · exact hu1 (Fin.ext h)
              have hnot1 : ¬ (u.val = 1 ∨ v0.val = 1) := by
                rintro (h | h)
                · exact hu1 (Fin.ext h)
                · simp [v0] at h
              simp only [hne0, hnot01, hnot1, hu1, ↓reduceIte, Nat.cast_zero, sub_zero]
          rw [Finset.sum_congr rfl hval]
          have hpart : (Finset.univ : Finset (Fin (K + 2))).erase v0 =
              insert v1 (((Finset.univ : Finset (Fin (K + 2))).erase v0).erase v1) :=
            (Finset.insert_erase (Finset.mem_erase.mpr ⟨hv01.symm, Finset.mem_univ v1⟩)).symm
          rw [hpart, Finset.sum_insert (Finset.notMem_erase v1 _)]
          simp only [↓reduceIte, zero_add]
          have h1 : ∀ u ∈ ((Finset.univ : Finset (Fin (K + 2))).erase v0).erase v1,
              (if u = v1 then (0 : ℝ) else ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) := fun u hu => by
            simp [(Finset.mem_erase.mp hu).1]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          have hcard2 : (((Finset.univ : Finset (Fin (K + 2))).erase v0).erase v1).card = K := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv01.symm, Finset.mem_univ v1⟩),
              Finset.card_erase_of_mem (Finset.mem_univ v0)]
            simp
          rw [hcard2]
        have hmer : hierTopMergeCost (m + 1) (hierTightDissim (m + 1) K) (Finset.univ.erase v0) = 0 := by
          unfold hierTopMergeCost
          apply Finset.sum_eq_zero; intro u hu
          apply Finset.sum_eq_zero; intro v hv
          have hu0 : u ≠ v0 := (Finset.mem_erase.mp hu).1
          have hv0 : v ≠ v0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
          unfold hierTightDissim
          have hnot01 : ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hu0 (Fin.ext h)
            · exact hv0 (Fin.ext h)
          simp only [hnot01, ↓reduceIte]
          split_ifs <;> first | contradiction | omega | rfl
        have hu_m : IsMLevelUltrametric m (hierTightOptUltra (m + 1) K) :=
          ⟨hopt_u.1, hopt_u.2.1, fun i j => by unfold hierTightOptUltra; split_ifs <;> omega,
           hopt_u.2.2.2⟩
        have hpC : hierPivotExpCost m (hierTightOptUltra (m + 1) K) (Finset.univ.erase v0) = 0 :=
          hierPivotExpCost_eq_zero_of_ultrametric hu_m _
        have hpR : hierPivotExpCost (m + 1) (hierTightDissim (m + 1) K) {v0} = 0 :=
          hierPivotExpCost_singleton (m + 1) (hierTightDissim (m + 1) K) v0
        rw [hsep, hmer, hpC, hpR]; ring
      have hterm_clone : ∀ k : Fin (K + 2), k ≠ v0 → k ≠ v1 →
          (let C := Finset.univ.filter (fun v : Fin (K + 2) => v = k ∨ hierTightDissim (m + 1) K k v < m + 1)
           let R := Finset.univ \ C
           hierTopSepCost (m + 1) (hierTightDissim (m + 1) K) C R +
             hierTopMergeCost (m + 1) (hierTightDissim (m + 1) K) C +
             hierPivotExpCost m (truncDissim m (hierTightDissim (m + 1) K)) C +
             hierPivotExpCost (m + 1) (hierTightDissim (m + 1) K) R) = 1 := by
        intro k hk0 hk1; dsimp only
        have hC_eq : Finset.univ.filter (fun v : Fin (K + 2) =>
            v = k ∨ hierTightDissim (m + 1) K k v < m + 1) = Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          right; unfold hierTightDissim
          have hnot01 : ¬ ((k.val = 0 ∧ v.val = 1) ∨ (k.val = 1 ∧ v.val = 0)) := by
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact hk0 (Fin.ext h)
            · exact hk1 (Fin.ext h)
          simp only [hnot01, ↓reduceIte]; split_ifs <;> omega
        rw [hC_eq, Finset.sdiff_self, htrunc_eq]
        have hsep : hierTopSepCost (m + 1) (hierTightDissim (m + 1) K) Finset.univ ∅ = 0 := by
          simp [hierTopSepCost]
        have hmer : hierTopMergeCost (m + 1) (hierTightDissim (m + 1) K) Finset.univ = 1 := by
          unfold hierTopMergeCost
          have hterm : ∀ u v : Fin (K + 2), u < v →
              (if hierTightDissim (m + 1) K u v = m + 1 then (1 : ℝ) else 0) =
                if u = v0 ∧ v = v1 then 1 else 0 := by
            intro u v huv
            have hne : u ≠ v := ne_of_lt huv
            by_cases h01 : u = v0 ∧ v = v1
            · rcases h01 with ⟨hu0, hv1⟩; rw [hu0, hv1]; simp [hierTightDissim, v0, v1]
            · have hnot01 : ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) := by
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact h01 ⟨Fin.ext h1, Fin.ext h2⟩
                · have : u.val < v.val := huv; omega
              unfold hierTightDissim; simp only [hne, hnot01, h01, ↓reduceIte]
              split_ifs <;> first | contradiction | omega | rfl
          rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
            hterm u v (Finset.mem_filter.mp hv).2]
          rw [Finset.sum_eq_single v0]
          · rw [Finset.sum_eq_single v1]
            · simp
            · intro j _ hne; simp only [true_and, hne, ↓reduceIte]
            · intro hnot; exfalso; apply hnot
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < 1 by omega⟩
          · intro i _ hne; apply Finset.sum_eq_zero; intro j _
            simp only [hne, false_and, ↓reduceIte]
          · intro hnot; exact absurd (Finset.mem_univ v0) hnot
        have hu_m : IsMLevelUltrametric m (hierTightOptUltra (m + 1) K) :=
          ⟨hopt_u.1, hopt_u.2.1, fun i j => by unfold hierTightOptUltra; split_ifs <;> omega,
           hopt_u.2.2.2⟩
        have hpC := hierPivotExpCost_eq_zero_of_ultrametric hu_m (Finset.univ : Finset (Fin (K + 2)))
        have hpR : hierPivotExpCost (m + 1) (hierTightDissim (m + 1) K) ∅ = 0 := by
          rw [hierPivotExpCost]; simp
        rw [hsep, hmer, hpC, hpR]; ring
      -- Split `∑ k ∈ univ` into `v0`, `v1`, and the `K` clones!
      have hsum_split : ∀ (f : Fin (K + 2) → ℝ),
          (∑ k : Fin (K + 2), f k) = f v0 + f v1 +
            ∑ k ∈ ((Finset.univ : Finset (Fin (K + 2))).erase v0).erase v1, f k := fun f => by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (K + 2))) f (Finset.mem_univ v0)
        have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (K + 2))).erase v0) f
          (Finset.mem_erase.mpr ⟨hv01.symm, Finset.mem_univ v1⟩)
        linarith
      rw [hsum_split]
      rw [hterm0, hterm1]
      have hclones : (∑ k ∈ ((Finset.univ : Finset (Fin (K + 2))).erase v0).erase v1,
          let C := Finset.univ.filter (fun v : Fin (K + 2) => v = k ∨ hierTightDissim (m + 1) K k v < m + 1)
          let R := Finset.univ \ C
          hierTopSepCost (m + 1) (hierTightDissim (m + 1) K) C R +
            hierTopMergeCost (m + 1) (hierTightDissim (m + 1) K) C +
            hierPivotExpCost m (truncDissim m (hierTightDissim (m + 1) K)) C +
            hierPivotExpCost (m + 1) (hierTightDissim (m + 1) K) R) = (K : ℝ) := by
        rw [Finset.sum_congr rfl fun k hk =>
          hterm_clone k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard2 : (((Finset.univ : Finset (Fin (K + 2))).erase v0).erase v1).card = K := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv01.symm, Finset.mem_univ v1⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v0)]
          simp
        rw [hcard2]
      rw [hclones]; push_cast; ring
    exact ⟨hopt_u, hopt_cost, hopt_lb, hexp⟩
  refine ⟨hmain, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((M : ℝ) + 2) / ε)
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  rw [(hmain (max K 1) (le_max_right _ _)).2.2.2]
  have hKpos : (0 : ℝ) < ((max K 1 : ℕ) : ℝ) + 2 := by positivity
  rw [lt_div_iff₀ hKpos]
  have hKgt : 2 * ((M : ℝ) + 2) / ε < ((max K 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
  have hmul : 2 * ((M : ℝ) + 2) < ((max K 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hKgt
  nlinarith

/-! ## Section 3: LP-Guided `HierPivot` Rounding (`M + 3 / 2` Approximation) -/

/-- Exact independent Bernoulli cluster sampling probability over a finite vertex pool `T`:
each `v ∈ A` joins the pivot's cluster with probability `1 - p v`, and each `v ∈ T \ A` stays
outside with probability `p v`. -/
def bernoulliProd {n : ℕ} (p : Fin n → ℝ) (T A : Finset (Fin n)) : ℝ :=
  (∏ v ∈ A, (1 - p v)) * (∏ v ∈ T \ A, p v)

private theorem bernoulliProd_sum_one {n : ℕ} (p : Fin n → ℝ) (T : Finset (Fin n)) :
    (∑ A ∈ T.powerset, bernoulliProd p T A) = 1 := by
  induction T using Finset.induction_on with
  | empty => simp [bernoulliProd]
  | @insert x T hx ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint T.powerset (T.powerset.image (insert x)) :=
      Finset.disjoint_left.mpr fun A h1 h2 => by
        rcases Finset.mem_image.mp h2 with ⟨B, _, rfl⟩
        exact hx (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x B))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have h1 : (∑ A ∈ T.powerset, bernoulliProd p (insert x T) A) = p x * 1 := by
        rw [← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
        have hsdiff : insert x T \ A = insert x (T \ A) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyT, hyA⟩; · exact Or.inl rfl
            · exact Or.inr ⟨hyT, hyA⟩
          · rintro (rfl | ⟨hyT, hyA⟩); · exact ⟨Or.inl rfl, hxA⟩
            · exact ⟨Or.inr hyT, hyA⟩
        have hxTA : x ∉ T \ A := fun h => hx (Finset.mem_sdiff.mp h).1
        unfold bernoulliProd; rw [hsdiff, Finset.prod_insert hxTA]; ring
      have h2 : (∑ A ∈ T.powerset, bernoulliProd p (insert x T) (insert x A)) = (1 - p x) * 1 := by
        calc (∑ A ∈ T.powerset, bernoulliProd p (insert x T) (insert x A))
            = ∑ A ∈ T.powerset, (1 - p x) * bernoulliProd p T A := by
              refine Finset.sum_congr rfl fun A hA => ?_
              have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
              have hsdiff : insert x T \ insert x A = T \ A := by
                ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hyT, hnot⟩
                  · exact absurd (Or.inl rfl) hnot
                  · exact ⟨hyT, fun hyA => hnot (Or.inr hyA)⟩
                · rintro ⟨hyT, hyA⟩
                  exact ⟨Or.inr hyT, fun h => h.elim (fun hyx => hx (hyx ▸ hyT)) hyA⟩
              unfold bernoulliProd; rw [Finset.prod_insert hxA, hsdiff]; ring
          _ = (1 - p x) * ∑ A ∈ T.powerset, bernoulliProd p T A := (Finset.mul_sum _ _ _).symm
          _ = (1 - p x) * 1 := by rw [ih]
      rw [h1, h2]; ring
    · intro A hA B hB hab
      have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
      have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
      have := congrArg (fun S => S.erase x) hab
      simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this

/-- Single-element marginal of `bernoulliProd`: `Pr[u ∈ A] = 1 - p u` and `Pr[u ∉ A] = p u`. -/
private theorem bernoulliProd_marginal_one {n : ℕ} (p : Fin n → ℝ) {T : Finset (Fin n)} {u : Fin n}
    (hu : u ∈ T) :
    (∑ A ∈ T.powerset.filter (fun A => u ∈ A), bernoulliProd p T A) = 1 - p u ∧
    (∑ A ∈ T.powerset.filter (fun A => u ∉ A), bernoulliProd p T A) = p u := by
  let T' := T.erase u
  have hu' : u ∉ T' := Finset.notMem_erase u T
  have hT_eq : T = insert u T' := (Finset.insert_erase hu).symm
  have hpos : T.powerset.filter (fun A => u ∈ A) = T'.powerset.image (insert u) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAT, huA⟩
      refine ⟨A.erase u, ?_, Finset.insert_erase huA⟩
      intro y hy; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hAT (Finset.mem_erase.mp hy).2⟩
    · rintro ⟨B, hBT', rfl⟩
      exact ⟨fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hyB
        · exact hu
        · exact (Finset.mem_erase.mp (hBT' hyB)).2, Finset.mem_insert_self u B⟩
  have hneg : T.powerset.filter (fun A => u ∉ A) = T'.powerset := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hAT, huA⟩ y hy; exact Finset.mem_erase.mpr ⟨fun h => huA (h ▸ hy), hAT hy⟩
    · intro hAT'; exact ⟨fun y hy => (Finset.mem_erase.mp (hAT' hy)).2, fun h => hu' (hAT' h)⟩
  constructor
  · rw [hpos, Finset.sum_image]
    · calc (∑ B ∈ T'.powerset, bernoulliProd p T (insert u B))
          = ∑ B ∈ T'.powerset, (1 - p u) * bernoulliProd p T' B := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have huB : u ∉ B := fun h => hu' (Finset.mem_powerset.mp hB h)
            have hsdiff : T \ insert u B = T' \ B := by
              rw [hT_eq]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hyT', hnot⟩; · exact absurd (Or.inl rfl) hnot
                · exact ⟨hyT', fun hyB => hnot (Or.inr hyB)⟩
              · rintro ⟨hyT', hyB⟩
                exact ⟨Or.inr hyT', fun h => h.elim (fun hyu => hu' (hyu ▸ hyT')) hyB⟩
            unfold bernoulliProd; rw [Finset.prod_insert huB, hsdiff]; ring
        _ = (1 - p u) * ∑ B ∈ T'.powerset, bernoulliProd p T' B := (Finset.mul_sum _ _ _).symm
        _ = 1 - p u := by rw [bernoulliProd_sum_one, mul_one]
    · intro A hA B hB hab
      have huA : u ∉ A := fun h => hu' (Finset.mem_powerset.mp hA h)
      have huB : u ∉ B := fun h => hu' (Finset.mem_powerset.mp hB h)
      have := congrArg (fun S => S.erase u) hab
      simpa [Finset.erase_insert huA, Finset.erase_insert huB] using this
  · rw [hneg, ← mul_one (p u), ← bernoulliProd_sum_one p T', Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have huB : u ∉ B := fun h => hu' (Finset.mem_powerset.mp hB h)
    have hsdiff : T \ B = insert u (T' \ B) := by
      rw [hT_eq]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hyT, hyB⟩; · exact Or.inl rfl
        · exact Or.inr ⟨hyT, hyB⟩
      · rintro (rfl | ⟨hyT, hyB⟩); · exact ⟨Or.inl rfl, huB⟩
        · exact ⟨Or.inr hyT, hyB⟩
    have huTB : u ∉ T' \ B := fun h => hu' (Finset.mem_sdiff.mp h).1
    unfold bernoulliProd; rw [hsdiff, Finset.prod_insert huTB]; ring

/-- Two-element marginals of `bernoulliProd` for distinct `u, v ∈ T`:
exact independence of `(u ∈ A)` and `(v ∈ A)`. -/
private theorem bernoulliProd_marginal_two {n : ℕ} (p : Fin n → ℝ) {T : Finset (Fin n)}
    {u v : Fin n} (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v) :
    (∑ A ∈ T.powerset.filter (fun A => u ∈ A ∧ v ∈ A), bernoulliProd p T A) = (1 - p u) * (1 - p v) ∧
    (∑ A ∈ T.powerset.filter (fun A => u ∈ A ∧ v ∉ A), bernoulliProd p T A) = (1 - p u) * p v ∧
    (∑ A ∈ T.powerset.filter (fun A => u ∉ A ∧ v ∈ A), bernoulliProd p T A) = p u * (1 - p v) ∧
    (∑ A ∈ T.powerset.filter (fun A => u ∉ A ∧ v ∉ A), bernoulliProd p T A) = p u * p v := by
  let T1 := T.erase u
  have hu1 : u ∉ T1 := Finset.notMem_erase u T
  have hv1 : v ∈ T1 := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hT_eq : T = insert u T1 := (Finset.insert_erase hu).symm
  -- Reduce to `bernoulliProd_marginal_one` on `T1` by factoring out `u`!
  have hfact_in : ∀ (P : Finset (Fin n) → Prop) [DecidablePred P],
      (∀ B ⊆ T1, P (insert u B) ↔ P B) →
      (∑ A ∈ T.powerset.filter (fun A => u ∈ A ∧ P A), bernoulliProd p T A) =
      (1 - p u) * ∑ B ∈ T1.powerset.filter P, bernoulliProd p T1 B := by
    intro P _ hP
    have hset : T.powerset.filter (fun A => u ∈ A ∧ P A) =
        (T1.powerset.filter P).image (insert u) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hAT, huA, hPA⟩
        have hsub : A.erase u ⊆ T1 := fun y hy =>
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hAT (Finset.mem_erase.mp hy).2⟩
        refine ⟨A.erase u, ⟨hsub, (hP (A.erase u) hsub).mp ?_⟩, Finset.insert_erase huA⟩
        rwa [Finset.insert_erase huA]
      · rintro ⟨B, ⟨hBT1, hPB⟩, rfl⟩
        exact ⟨fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hu
          · exact (Finset.mem_erase.mp (hBT1 hyB)).2,
          Finset.mem_insert_self u B, (hP B hBT1).mpr hPB⟩
    rw [hset, Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun B hB => ?_
      have huB : u ∉ B := fun h => hu1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h)
      have hsdiff : T \ insert u B = T1 \ B := by
        rw [hT_eq]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hyT1, hnot⟩; · exact absurd (Or.inl rfl) hnot
          · exact ⟨hyT1, fun hyB => hnot (Or.inr hyB)⟩
        · rintro ⟨hyT1, hyB⟩; exact ⟨Or.inr hyT1, fun h => h.elim (fun hyu => hu1 (hyu ▸ hyT1)) hyB⟩
      unfold bernoulliProd; rw [Finset.prod_insert huB, hsdiff]; ring
    · intro A hA B hB hab
      have huA : u ∉ A := fun h => hu1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 h)
      have huB : u ∉ B := fun h => hu1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h)
      have := congrArg (fun S => S.erase u) hab
      simpa [Finset.erase_insert huA, Finset.erase_insert huB] using this
  have hfact_out : ∀ (P : Finset (Fin n) → Prop) [DecidablePred P],
      (∑ A ∈ T.powerset.filter (fun A => u ∉ A ∧ P A), bernoulliProd p T A) =
      p u * ∑ B ∈ T1.powerset.filter P, bernoulliProd p T1 B := by
    intro P _
    have hset : T.powerset.filter (fun A => u ∉ A ∧ P A) = T1.powerset.filter P := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hAT, huA, hPA⟩
        exact ⟨fun y hy => Finset.mem_erase.mpr ⟨fun h => huA (h ▸ hy), hAT hy⟩, hPA⟩
      · rintro ⟨hAT1, hPA⟩
        exact ⟨fun y hy => (Finset.mem_erase.mp (hAT1 hy)).2, fun h => hu1 (hAT1 h), hPA⟩
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have huB : u ∉ B := fun h => hu1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h)
    have hsdiff : T \ B = insert u (T1 \ B) := by
      rw [hT_eq]; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hyT1, hyB⟩; · exact Or.inl rfl
        · exact Or.inr ⟨hyT1, hyB⟩
      · rintro (rfl | ⟨hyT1, hyB⟩); · exact ⟨Or.inl rfl, huB⟩
        · exact ⟨Or.inr hyT1, hyB⟩
    have huTB : u ∉ T1 \ B := fun h => hu1 (Finset.mem_sdiff.mp h).1
    unfold bernoulliProd; rw [hsdiff, Finset.prod_insert huTB]; ring
  have hm1 := bernoulliProd_marginal_one p hv1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfact_in (fun A => v ∈ A) (fun B _ => by simp [huv.symm]), hm1.1]
  · rw [hfact_in (fun A => v ∉ A) (fun B _ => by simp [huv.symm]), hm1.2]
  · rw [hfact_out (fun A => v ∈ A), hm1.1]
  · rw [hfact_out (fun A => v ∉ A), hm1.2]

/-- **LP-Guided `HierPivot` Expected Cost (`lpPivotExpCost`,
`Ailon–Charikar '11`, Theorem 2.2, `doi:10.1137/100806886`):**
At level `m + 1` on nonempty `S`, picks a uniform pivot `k ∈ S`, forms cluster `C = insert k A`
where each `v ∈ S.erase k` joins `A` independently with probability `1 - x_top(k, v)`, pays
top-level crossing/merge cost, recurses at level `m` on `C`, and recurses at level `m + 1` on
`R = S \ C`. -/
noncomputable def lpPivotExpCost {n : ℕ} (M : ℕ) (D : Fin n → Fin n → ℕ)
    (x : Fin M → Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  match M with
  | 0 => 0
  | m + 1 =>
    if hS : S.card = 0 then 0
    else
      (1 / (S.card : ℝ)) * ∑ k ∈ S.attach,
        ∑ A ∈ (S.erase k.1).powerset,
          let C := insert k.1 A
          let R := S \ C
          have hC_lt : m * (n + 1) + C.card < (m + 1) * (n + 1) + S.card := by
            have hCn : C.card ≤ n := le_trans (Finset.card_le_univ C) (by simp)
            have hmul : (m + 1) * (n + 1) = m * (n + 1) + n + 1 := by ring
            omega
          have hR_lt : (m + 1) * (n + 1) + R.card < (m + 1) * (n + 1) + S.card := by
            have hkC : k.1 ∈ C := Finset.mem_insert_self k.1 A
            have hsub : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun h => by
                have hkR : k.1 ∈ R := h.symm ▸ k.2
                exact (Finset.mem_sdiff.mp hkR).2 hkC⟩
            have := Finset.card_lt_card hsub
            omega
          bernoulliProd (fun v => x (Fin.last m) k.1 v) (S.erase k.1) A *
            (hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
              lpPivotExpCost m (truncDissim m D) (hierLPRestrict x) C +
              lpPivotExpCost (m + 1) D x R)
termination_by M * (n + 1) + S.card
decreasing_by all_goals assumption

/-- Unfolding equation for `lpPivotExpCost` at level `m + 1` on a nonempty set `S`. -/
theorem lpPivotExpCost_succ {n m : ℕ} (D : Fin n → Fin n → ℕ)
    (x : Fin (m + 1) → Fin n → Fin n → ℝ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    lpPivotExpCost (m + 1) D x S =
    (1 / (S.card : ℝ)) * ∑ k ∈ S, ∑ A ∈ (S.erase k).powerset,
      let C := insert k A
      let R := S \ C
      bernoulliProd (fun v => x (Fin.last m) k v) (S.erase k) A *
        (hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
          lpPivotExpCost m (truncDissim m D) (hierLPRestrict x) C +
          lpPivotExpCost (m + 1) D x R) := by
  rw [lpPivotExpCost]
  have hne : S.card ≠ 0 := Finset.card_ne_zero.mpr hS
  simp only [hne, ↓reduceDIte]
  congr 1
  exact Finset.sum_attach S (fun k => ∑ A ∈ (S.erase k).powerset,
    let C := insert k A
    let R := S \ C
    bernoulliProd (fun v => x (Fin.last m) k v) (S.erase k) A *
      (hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
        lpPivotExpCost m (truncDissim m D) (hierLPRestrict x) C +
        lpPivotExpCost (m + 1) D x R))

/-- Exact `5 / 2` Correlation Clustering LP-Pivot triangle inequality across all `4` triangle types
(`T0, T1, T2, T3`) for any `(u, v, w) ∈ [0, 1]^3` satisfying the triangle inequality. -/
private theorem lpPivot_top_five_halves_triangle {u v w : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (huv : w ≤ u + v) (huw : v ≤ u + w) (hvw : u ≤ v + w)
    (ha hb hc : Bool) :
    let lhs (x y : ℝ) (h : Bool) : ℝ :=
      if h then (1 - x) * (1 - y) else (1 - x) * y + x * (1 - y)
    let lp (z : ℝ) (h : Bool) : ℝ := if h then 1 - z else z
    lhs v w ha + lhs u w hb + lhs u v hc ≤
      (5 / 2 : ℝ) * ((1 - v * w) * lp u ha + (1 - u * w) * lp v hb + (1 - u * v) * lp w hc) := by
  -- Helper lemmas for the 4 symmetric triangle types (`0`, `1`, `2`, `3` heavy edges).
  have hT0 : ∀ x y z : ℝ, 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 → 0 ≤ z ∧ z ≤ 1 →
      ((1 - y) * z + y * (1 - z)) + ((1 - x) * z + x * (1 - z)) + ((1 - x) * y + x * (1 - y)) ≤
        (5 / 2 : ℝ) * ((1 - y * z) * x + (1 - x * z) * y + (1 - x * y) * z) := by
    intro x y z hx hy hz
    have hdiff : (5 / 2 : ℝ) * ((1 - y * z) * x + (1 - x * z) * y + (1 - x * y) * z) -
        (((1 - y) * z + y * (1 - z)) + ((1 - x) * z + x * (1 - z)) +
          ((1 - x) * y + x * (1 - y))) =
        (1 / 2) * (x * (1 - y * z) + y * (1 - x * z) + z * (1 - x * y)) +
        2 * (x * y * (1 - z) + x * z * (1 - y) + y * z * (1 - x)) := by ring
    have h1 : 0 ≤ x * (1 - y * z) := mul_nonneg hx.1 (by nlinarith)
    have h2 : 0 ≤ y * (1 - x * z) := mul_nonneg hy.1 (by nlinarith)
    have h3 : 0 ≤ z * (1 - x * y) := mul_nonneg hz.1 (by nlinarith)
    have h4 : 0 ≤ x * y * (1 - z) := mul_nonneg (mul_nonneg hx.1 hy.1) (by linarith)
    have h5 : 0 ≤ x * z * (1 - y) := mul_nonneg (mul_nonneg hx.1 hz.1) (by linarith)
    have h6 : 0 ≤ y * z * (1 - x) := mul_nonneg (mul_nonneg hy.1 hz.1) (by linarith)
    linarith
  have hT3 : ∀ x y z : ℝ, 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 → 0 ≤ z ∧ z ≤ 1 →
      (1 - y) * (1 - z) + (1 - x) * (1 - z) + (1 - x) * (1 - y) ≤
        (5 / 2 : ℝ) * ((1 - y * z) * (1 - x) + (1 - x * z) * (1 - y) + (1 - x * y) * (1 - z)) := by
    intro x y z hx hy hz
    let a := 1 - x; let b := 1 - y; let c := 1 - z
    have ha0 : 0 ≤ a ∧ a ≤ 1 := ⟨by linarith, by linarith⟩
    have hb0 : 0 ≤ b ∧ b ≤ 1 := ⟨by linarith, by linarith⟩
    have hc0 : 0 ≤ c ∧ c ≤ 1 := ⟨by linarith, by linarith⟩
    have hdiff : (5 / 2 : ℝ) * ((1 - y * z) * (1 - x) + (1 - x * z) * (1 - y) +
          (1 - x * y) * (1 - z)) -
        ((1 - y) * (1 - z) + (1 - x) * (1 - z) + (1 - x) * (1 - y)) =
        4 * (a * b * (1 - c) + a * c * (1 - b) + b * c * (1 - a)) + (9 / 2) * a * b * c := by
      dsimp only [a, b, c]; ring
    have h1 : 0 ≤ a * b * (1 - c) := mul_nonneg (mul_nonneg ha0.1 hb0.1) (by linarith)
    have h2 : 0 ≤ a * c * (1 - b) := mul_nonneg (mul_nonneg ha0.1 hc0.1) (by linarith)
    have h3 : 0 ≤ b * c * (1 - a) := mul_nonneg (mul_nonneg hb0.1 hc0.1) (by linarith)
    have h4 : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha0.1 hb0.1) hc0.1
    linarith
  have hT1 : ∀ x y z : ℝ, 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 → 0 ≤ z ∧ z ≤ 1 → z ≤ x + y →
      ((1 - y) * z + y * (1 - z)) + ((1 - x) * z + x * (1 - z)) + (1 - x) * (1 - y) ≤
        (5 / 2 : ℝ) * ((1 - y * z) * x + (1 - x * z) * y + (1 - x * y) * (1 - z)) := by
    intro x y z hx hy hz htri
    let F (t : ℝ) : ℝ :=
      (5 / 2) * ((1 - y * t) * x + (1 - x * t) * y + (1 - x * y) * (1 - t)) -
      (((1 - y) * t + y * (1 - t)) + ((1 - x) * t + x * (1 - t)) + (1 - x) * (1 - y))
    have hslope : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → F t₂ ≤ F t₁ := fun t₁ t₂ hle => by
      have hsub : F t₁ - F t₂ = (t₂ - t₁) * (5 / 2 + 2 * (1 - x) * (1 - y) + (1 / 2) * x * y) := by
        dsimp only [F]; ring
      have hpos : 0 ≤ 5 / 2 + 2 * (1 - x) * (1 - y) + (1 / 2) * x * y := by
        have h1 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ x * y := mul_nonneg hx.1 hy.1
        linarith
      have := mul_nonneg (by linarith : 0 ≤ t₂ - t₁) hpos
      linarith
    suffices 0 ≤ F z by dsimp only [F] at this; linarith
    by_cases hs : x + y ≤ 1
    · refine le_trans ?_ (hslope z (x + y) htri)
      let s := x + y
      have hid : F (x + y) =
          (1 - s) * ((2 - s) ^ 2 + 4 * s ^ 2 + 8) / 8 +
          ((x - y) ^ 2 / 4) * (7 / 2 + (5 / 2) * s) := by
        dsimp only [F, s]; ring
      rw [hid]
      have h1 : 0 ≤ (1 - s) * ((2 - s) ^ 2 + 4 * s ^ 2 + 8) / 8 := by
        have h1s : 0 ≤ 1 - s := by dsimp only [s]; linarith
        positivity
      have h2 : 0 ≤ ((x - y) ^ 2 / 4) * (7 / 2 + (5 / 2) * s) := by
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith
        positivity
      linarith
    · refine le_trans ?_ (hslope z 1 hz.2)
      have hid : F 1 = (3 / 2) * ((x + y - 1) * (2 - x - y) + (x - y) ^ 2) := by
        dsimp only [F]; ring
      rw [hid]
      have h1 : 0 ≤ (x + y - 1) * (2 - x - y) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      linarith
  have hT2 : ∀ x y z : ℝ, 0 ≤ x ∧ x ≤ 1 → 0 ≤ y ∧ y ≤ 1 → 0 ≤ z ∧ z ≤ 1 →
      y ≤ x + z → z ≤ x + y →
      ((1 - y) * z + y * (1 - z)) + (1 - x) * (1 - z) + (1 - x) * (1 - y) ≤
        (5 / 2 : ℝ) * ((1 - y * z) * x + (1 - x * z) * (1 - y) + (1 - x * y) * (1 - z)) := by
    intro x y z hx hy hz hy_le hz_le
    -- WLOG `z ≤ y` by symmetry in `(y, z)`.
    have hsym : ∀ a b c : ℝ, 0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → 0 ≤ c ∧ c ≤ 1 →
        c ≤ b → b - c ≤ a →
        0 ≤ (5 / 2 : ℝ) * ((1 - b * c) * a + (1 - a * c) * (1 - b) + (1 - a * b) * (1 - c)) -
          (((1 - b) * c + b * (1 - c)) + (1 - a) * (1 - c) + (1 - a) * (1 - b)) := by
      intro a b c _ hb hc hcb hda
      let d := b - c; let s := 1 - b
      have hd0 : 0 ≤ d := by dsimp only [d]; linarith
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hid : (5 / 2 : ℝ) * ((1 - b * c) * a + (1 - a * c) * (1 - b) + (1 - a * b) * (1 - c)) -
          (((1 - b) * c + b * (1 - c)) + (1 - a) * (1 - c) + (1 - a) * (1 - b)) =
          ((1 / 2) * d + d ^ 2 + s + 2 * s ^ 2 + s * d * (4 + (5 / 2) * (s + d))) +
          (a - d) * ((5 / 2) * (1 - b) * (1 - c) + (1 - b) + (1 - c)) := by
        dsimp only [d, s]; ring
      rw [hid]
      have h1 : 0 ≤ (1 / 2) * d + d ^ 2 + s + 2 * s ^ 2 + s * d * (4 + (5 / 2) * (s + d)) := by
        positivity
      have h2 : 0 ≤ (a - d) * ((5 / 2) * (1 - b) * (1 - c) + (1 - b) + (1 - c)) := by
        have h_ad : 0 ≤ a - d := by dsimp only [d]; linarith
        have h_f : 0 ≤ (5 / 2) * (1 - b) * (1 - c) + (1 - b) + (1 - c) := by
          have hb1 : 0 ≤ 1 - b := by linarith
          have hc1 : 0 ≤ 1 - c := by linarith
          nlinarith
        exact mul_nonneg h_ad h_f
      linarith
    rcases le_total z y with hzy | hyz
    · linarith [hsym x y z hx hy hz hzy (by linarith)]
    · have := hsym x z y hx hz hy hyz (by linarith); linarith
  cases ha <;> cases hb <;> cases hc <;> dsimp only <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hT0 u v w hu hv hw
  · exact hT1 u v w hu hv hw huv
  · have := hT1 u w v hu hw hv huw; linarith
  · exact hT2 u v w hu hv hw huw huv
  · have := hT1 v w u hv hw hu hvw; linarith
  · have := hT2 v u w hv hu hw hvw (by linarith); linarith
  · have := hT2 w u v hw hu hv (by linarith) (by linarith); linarith
  · exact hT3 u v w hu hv hw

/-- Decoupled per-lower-layer charging inequality for LP-Pivot (`K = 0` bound):
for any single lower layer `t < M` with top-layer variables `(u, v, w)` and monotone lower-layer
variables `(x, y, z) ≥ (u, v, w)`, `1` copy of top-layer LP plus `1` copy of layer-`t` LP covers
the entire layer-`t` crossing penalty `s_a [a < t] + s_b [b < t] + s_c [c < t]`. -/
private theorem lpPivot_lower_layer_charge {u v w x y z : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (huv : w ≤ u + v) (huw : v ≤ u + w) (hvw : u ≤ v + w)
    (hx : u ≤ x ∧ x ≤ 1) (hy : v ≤ y ∧ y ≤ 1) (hz : w ≤ z ∧ z ≤ 1)
    (h1a h1b h1c hMa hMb hMc : Bool)
    (himp_a : h1a = true → hMa = false) (himp_b : h1b = true → hMb = false)
    (himp_c : h1c = true → hMc = false) :
    let sa := (1 - v) * w + v * (1 - w)
    let sb := (1 - u) * w + u * (1 - w)
    let sc := (1 - u) * v + u * (1 - v)
    let lp (val : ℝ) (isHeavy : Bool) : ℝ := if isHeavy then 1 - val else val
    (if h1a then sa else 0) + (if h1b then sb else 0) + (if h1c then sc else 0) ≤
      ((1 - v * w) * lp u hMa + (1 - u * w) * lp v hMb + (1 - u * v) * lp w hMc) +
      ((1 - v * w) * lp x (!h1a) + (1 - u * w) * lp y (!h1b) + (1 - u * v) * lp z (!h1c)) := by
  have h1vw : 0 ≤ 1 - v * w := by nlinarith
  have h1uw : 0 ≤ 1 - u * w := by nlinarith
  have h1uv : 0 ≤ 1 - u * v := by nlinarith
  have hlp_nn : ∀ (val : ℝ) (b : Bool), 0 ≤ val ∧ val ≤ 1 → 0 ≤ (if b then 1 - val else val) :=
    fun val b h => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  -- Reusable symmetric helper for `1` light edge `< t` (`a < t, b ≥ t, c ≥ t`):
  have hOne : ∀ (a b c : ℝ) (fb fc : Bool),
      0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → 0 ≤ c ∧ c ≤ 1 →
      b ≤ a + c → c ≤ a + b →
      (1 - b) * c + b * (1 - c) ≤
        2 * (1 - b * c) * a + (1 - a * c) * (if fb then 1 - b else b) +
          (1 - a * b) * (if fc then 1 - c else c) := by
    intro a b c fb fc ha hb hc hbac hcab
    have h1bc : 0 ≤ 1 - b * c := by nlinarith
    -- Subcase `1c` helper (`b` heavy, `c` light).
    have h1c_aux : ∀ p q r : ℝ, 0 ≤ p ∧ p ≤ 1 → 0 ≤ q ∧ q ≤ 1 → 0 ≤ r ∧ r ≤ 1 → q ≤ p + r →
        (1 - q) * r + q * (1 - r) ≤
          2 * (1 - q * r) * p + (1 - p * r) * (1 - q) + (1 - p * q) * r := by
      intro p q r hp hq hr hqpr
      let G (t : ℝ) : ℝ :=
        2 * (1 - t * r) * p + (1 - p * r) * (1 - t) + (1 - p * t) * r -
        ((1 - t) * r + t * (1 - r))
      have hdec : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → G t₂ ≤ G t₁ := fun t₁ t₂ hle => by
        have hsub : G t₁ - G t₂ = (t₂ - t₁) * (2 * (1 - r) + 2 * p * r) := by dsimp only [G]; ring
        have hpos : 0 ≤ 2 * (1 - r) + 2 * p * r := by nlinarith
        linarith [mul_nonneg (by linarith : 0 ≤ t₂ - t₁) hpos]
      suffices 0 ≤ G q by dsimp only [G] at this; linarith
      by_cases hpr : p + r ≤ 1
      · refine le_trans ?_ (hdec q (p + r) hqpr)
        let t := 1 - p - r
        have ht0 : 0 ≤ t := by dsimp only [t]; linarith
        have hid : G (p + r) =
            t ^ 2 + 2 * t * p + p * r * t + p ^ 2 * (1 - r) + r ^ 2 * (1 - p) := by
          dsimp only [G, t]; ring
        rw [hid]
        have h1 : 0 ≤ p ^ 2 * (1 - r) := mul_nonneg (sq_nonneg p) (by linarith)
        have h2 : 0 ≤ r ^ 2 * (1 - p) := mul_nonneg (sq_nonneg r) (by linarith)
        have h3 : 0 ≤ p * r * t := mul_nonneg (mul_nonneg hp.1 hr.1) ht0
        nlinarith [sq_nonneg t]
      · refine le_trans ?_ (hdec q 1 hq.2)
        have hid : G 1 = (p + r - 1) * (2 - p - r) + (1 - p) * (1 - r) + (p - r) ^ 2 := by
          dsimp only [G]; ring
        rw [hid]
        have h1 : 0 ≤ (p + r - 1) * (2 - p - r) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ (1 - p) * (1 - r) := mul_nonneg (by linarith) (by linarith)
        nlinarith [sq_nonneg (p - r)]
    cases fb <;> cases fc <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · -- `fb = false, fc = false`: diff `= 2 * a * (1 - b * c) + 2 * b * c * (1 - a) ≥ 0`
      have hdiff : (2 * (1 - b * c) * a + (1 - a * c) * b + (1 - a * b) * c) -
          ((1 - b) * c + b * (1 - c)) = 2 * a * (1 - b * c) + 2 * b * c * (1 - a) := by ring
      have h1 : 0 ≤ 2 * a * (1 - b * c) := mul_nonneg (by linarith) h1bc
      have h2 : 0 ≤ 2 * b * c * (1 - a) := mul_nonneg (by nlinarith) (by linarith)
      linarith
    · have := h1c_aux a c b ha hc hb hcab; linarith
    · exact h1c_aux a b c ha hb hc hbac
    · -- `fb = true, fc = true`: diff `= 2*(1-b)*(1-c) + a*(1-b) + a*(1-c) ≥ 0`
      have hdiff : (2 * (1 - b * c) * a + (1 - a * c) * (1 - b) + (1 - a * b) * (1 - c)) -
          ((1 - b) * c + b * (1 - c)) =
          2 * (1 - b) * (1 - c) + a * (1 - b) + a * (1 - c) := by ring
      have h1 : 0 ≤ (1 - b) * (1 - c) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ a * (1 - b) := mul_nonneg ha.1 (by linarith)
      have h3 : 0 ≤ a * (1 - c) := mul_nonneg ha.1 (by linarith)
      linarith
  -- Reusable symmetric helper for `2` light edges `< t` (`a < t, b < t, c ≥ t`):
  have hTwo : ∀ (a b c : ℝ) (fc : Bool),
      0 ≤ a ∧ a ≤ 1 → 0 ≤ b ∧ b ≤ 1 → 0 ≤ c ∧ c ≤ 1 → c ≤ a + b →
      ((1 - b) * c + b * (1 - c)) + ((1 - a) * c + a * (1 - c)) ≤
        2 * (1 - b * c) * a + 2 * (1 - a * c) * b + (1 - a * b) * (if fc then 1 - c else c) := by
    intro a b c fc ha hb hc hcab
    cases fc <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · -- `fc = false`: linear in `c`, check endpoints `c = 0` and `c = min(1, a + b)`!
      let H (t : ℝ) : ℝ := a + b - t + 2 * a * t + 2 * b * t - 5 * a * b * t
      have heq : (2 * (1 - b * c) * a + 2 * (1 - a * c) * b + (1 - a * b) * c) -
          (((1 - b) * c + b * (1 - c)) + ((1 - a) * c + a * (1 - c))) = H c := by
        dsimp only [H]; ring
      suffices 0 ≤ H c by linarith
      have hH0 : 0 ≤ H 0 := by dsimp only [H]; linarith
      have hH_end : ∀ M0 : ℝ, 0 < M0 → c ≤ M0 → 0 ≤ H M0 → 0 ≤ H c := fun M0 hM0 hcM hHM => by
        have hlin : H c = (1 - c / M0) * H 0 + (c / M0) * H M0 := by
          dsimp only [H]; field_simp; ring
        rw [hlin]
        have h1 : 0 ≤ 1 - c / M0 := by rw [sub_nonneg, div_le_one hM0]; exact hcM
        have h2 : 0 ≤ c / M0 := div_nonneg hc.1 (le_of_lt hM0)
        nlinarith
      by_cases hab0 : a + b = 0
      · have hc0 : c = 0 := by linarith
        rw [hc0]; exact hH0
      · by_cases hs : a + b ≤ 1
        · refine hH_end (a + b) (lt_of_le_of_ne (by linarith) (Ne.symm hab0)) hcab ?_
          have hid : H (a + b) = (a + b) * (2 * (a + b) - 5 * a * b) := by dsimp only [H]; ring
          rw [hid]
          have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
          have hfac : 0 ≤ 2 * (a + b) - 5 * a * b := by nlinarith
          exact mul_nonneg (by linarith) hfac
        · refine hH_end 1 (by norm_num) hc.2 ?_
          have hid : H 1 = (5 / 4) * (a - b) ^ 2 + (2 - a - b) * ((5 / 4) * (a + b) - 1 / 2) := by
            dsimp only [H]; ring
          rw [hid]
          have h1 : 0 ≤ (5 / 4 : ℝ) * (a - b) ^ 2 := by positivity
          have h2 : 0 ≤ (2 - a - b) * ((5 / 4) * (a + b) - 1 / 2) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
    · -- `fc = true`: linear decreasing in `c`, check `c = min(1, a + b)`!
      let K (t : ℝ) : ℝ := 1 + a + b - 3 * t - a * b + 2 * (a * t + b * t) - 3 * a * b * t
      have heq : (2 * (1 - b * c) * a + 2 * (1 - a * c) * b + (1 - a * b) * (1 - c)) -
          (((1 - b) * c + b * (1 - c)) + ((1 - a) * c + a * (1 - c))) = K c := by
        dsimp only [K]; ring
      suffices 0 ≤ K c by linarith
      have hdec : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → K t₂ ≤ K t₁ := fun t₁ t₂ hle => by
        have hsub : K t₁ - K t₂ = (t₂ - t₁) * (1 + 2 * (1 - a) * (1 - b) + a * b) := by
          dsimp only [K]; ring
        have hpos : 0 ≤ 1 + 2 * (1 - a) * (1 - b) + a * b := by
          have h1 : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
          have h2 : 0 ≤ a * b := mul_nonneg ha.1 hb.1
          linarith
        linarith [mul_nonneg (by linarith : 0 ≤ t₂ - t₁) hpos]
      by_cases hs : a + b ≤ 1
      · refine le_trans ?_ (hdec c (a + b) hcab)
        let s := a + b
        have hid : K (a + b) =
            (1 - s) * ((2 - s) ^ 2 + 2 * s ^ 2) / 4 + ((a - b) ^ 2 / 4) * (1 + 3 * s) := by
          dsimp only [K, s]; ring
        rw [hid]
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith
        have h1 : 0 ≤ (1 - s) * ((2 - s) ^ 2 + 2 * s ^ 2) / 4 := by positivity
        have h2 : 0 ≤ ((a - b) ^ 2 / 4) * (1 + 3 * s) := by positivity
        linarith
      · refine le_trans ?_ (hdec c 1 hc.2)
        have hid : K 1 = (a + b - 1) * (2 - a - b) + (a - b) ^ 2 := by dsimp only [K]; ring
        rw [hid]
        have h1 : 0 ≤ (a + b - 1) * (2 - a - b) := mul_nonneg (by linarith) (by linarith)
        nlinarith [sq_nonneg (a - b)]
  -- Case split on the 8 combinations of `(h1a, h1b, h1c)`.
  have hx01 : 0 ≤ x ∧ x ≤ 1 := ⟨le_trans hu.1 hx.1, hx.2⟩
  have hy01 : 0 ≤ y ∧ y ≤ 1 := ⟨le_trans hv.1 hy.1, hy.2⟩
  have hz01 : 0 ≤ z ∧ z ≤ 1 := ⟨le_trans hw.1 hz.1, hz.2⟩
  have hmx : (1 - v * w) * u ≤ (1 - v * w) * x := mul_le_mul_of_nonneg_left hx.1 h1vw
  have hmy : (1 - u * w) * v ≤ (1 - u * w) * y := mul_le_mul_of_nonneg_left hy.1 h1uw
  have hmz : (1 - u * v) * w ≤ (1 - u * v) * z := mul_le_mul_of_nonneg_left hz.1 h1uv
  have hnn_x1 : 0 ≤ (1 - v * w) * (1 - x) := mul_nonneg h1vw (by linarith)
  have hnn_y1 : 0 ≤ (1 - u * w) * (1 - y) := mul_nonneg h1uw (by linarith)
  have hnn_z1 : 0 ≤ (1 - u * v) * (1 - z) := mul_nonneg h1uv (by linarith)
  cases h1a <;> cases h1b <;> cases h1c <;> dsimp only
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, add_zero]
    have hta : 0 ≤ (1 - v * w) * (if hMa then 1 - u else u) := mul_nonneg h1vw (hlp_nn u hMa hu)
    have htb : 0 ≤ (1 - u * w) * (if hMb then 1 - v else v) := mul_nonneg h1uw (hlp_nn v hMb hv)
    have htc : 0 ≤ (1 - u * v) * (if hMc then 1 - w else w) := mul_nonneg h1uv (hlp_nn w hMc hw)
    linarith
  · rw [himp_c rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, zero_add]
    have h1 := hOne w u v hMa hMb hw hu hv (by linarith) (by linarith)
    linarith
  · rw [himp_b rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, zero_add, add_zero]
    have h1 := hOne v u w hMa hMc hv hu hw (by linarith) (by linarith)
    linarith
  · rw [himp_b rfl, himp_c rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, zero_add]
    have h1 := hTwo v w u hMa hv hw hu hvw
    linarith
  · rw [himp_a rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, add_zero]
    have h1 := hOne u v w hMb hMc hu hv hw huw huv
    linarith
  · rw [himp_a rfl, himp_c rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, add_zero]
    have h1 := hTwo u w v hMb hu hw hv huw
    linarith
  · rw [himp_a rfl, himp_b rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, add_zero]
    have h1 := hTwo u v w hMc hu hv hw huv
    linarith
  · rw [himp_a rfl, himp_b rfl, himp_c rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    have hdiff : 2 * ((1 - v * w) * u + (1 - u * w) * v + (1 - u * v) * w) -
        (((1 - v) * w + v * (1 - w)) + ((1 - u) * w + u * (1 - w)) +
          ((1 - u) * v + u * (1 - v))) =
        2 * (u * v * (1 - w) + u * w * (1 - v) + v * w * (1 - u)) := by ring
    have h1 : 0 ≤ u * v * (1 - w) := mul_nonneg (mul_nonneg hu.1 hv.1) (by linarith)
    have h2 : 0 ≤ u * w * (1 - v) := mul_nonneg (mul_nonneg hu.1 hw.1) (by linarith)
    have h3 : 0 ≤ v * w * (1 - u) := mul_nonneg (mul_nonneg hv.1 hw.1) (by linarith)
    linarith

/-- **Ailon–Charikar (2011) LP-Guided `HierPivot` `(M + 3 / 2)`-Approximation Theorem
(`lpPivot_M_plus_three_halves_approx`, `doi:10.1137/100806886`):**
For every level count `M`, every `M`-level symmetric dissimilarity `D`, every feasible `M`-level
hierarchical LP solution `x`, and every subset `S`, LP-guided `HierPivot` achieves expected cost
at most `(M + 3 / 2) * hierLPCostOn M D x S`, strictly improving on combinatorial `HierPivot`'s
`(M + 2)` bound by `1 / 2` for every `M ≥ 1`. -/
theorem lpPivot_M_plus_three_halves_approx {n : ℕ} (M : ℕ) :
    ∀ (D : Fin n → Fin n → ℕ) (_hD : IsMLevelDissim M D)
      (x : Fin M → Fin n → Fin n → ℝ) (_hx : IsHierLPFeasible M x) (S : Finset (Fin n)),
      lpPivotExpCost M D x S ≤ ((M : ℝ) + 3 / 2) * hierLPCostOn M D x S := by
  induction M with
  | zero =>
    intro D _ x _ S
    rw [lpPivotExpCost]; unfold hierLPCostOn hierLPPairCost; simp
  | succ m ihM =>
    intro D hD x hx S
    suffices hcard : ∀ (k : ℕ) (T : Finset (Fin n)), T.card ≤ k →
        lpPivotExpCost (m + 1) D x T ≤ (((m + 1 : ℕ) : ℝ) + 3 / 2) * hierLPCostOn (m + 1) D x T from
      hcard S.card S (le_refl _)
    intro k
    induction k with
    | zero =>
      intro T hT0
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT0)
      subst hTe; rw [lpPivotExpCost]; simp [hierLPCostOn]
    | succ k ihk =>
      intro T hTk
      by_cases hTe : T.card = 0
      · have hT0 := Finset.card_eq_zero.mp hTe; subst hT0
        rw [lpPivotExpCost]; simp [hierLPCostOn]
      · have hTne : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hTe)
        have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hTe)
        rw [lpPivotExpCost_succ D x hTne, one_div, inv_mul_le_iff₀ hTpos]
        have hrhs_eq : (T.card : ℝ) * ((((m + 1 : ℕ) : ℝ) + 3 / 2) * hierLPCostOn (m + 1) D x T) =
            ∑ _piv ∈ T, ((m : ℝ) + 5 / 2) * hierLPCostOn (m + 1) D x T := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
        rw [hrhs_eq]
        have htrunc_D : IsMLevelDissim m (truncDissim m D) :=
          ⟨fun i => by simp [truncDissim, hD.1 i],
           fun i j => by simp [truncDissim, hD.2.1 i j],
           fun i j => Nat.min_le_right _ _⟩
        have hx_rest := hierLPRestrict_feasible hx
        let xt := x (Fin.last m)
        -- Expected net surplus `g piv i j` for pair `(i, j)` under pivot `piv`:
        let g (piv i j : Fin n) : ℝ :=
          let pu := xt piv i; let pv := xt piv j
          let pBoth := (1 - pu) * (1 - pv)
          let pSep := (1 - pu) * pv + pu * (1 - pv)
          let pKeep := 1 - pu * pv
          (pKeep * ((m : ℝ) + 5 / 2) * hierLPLayerCost (m + 1) (D i j) (xt i j) +
            (pKeep * ((m : ℝ) + 5 / 2) - pBoth * ((m : ℝ) + 3 / 2)) *
              hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j) -
          (pBoth * (if D i j = m + 1 then (1 : ℝ) else 0) +
            pSep * (((m + 1 : ℕ) : ℝ) - (D i j : ℝ)))
        -- Step 1: Bound each pivot `piv ∈ T` by applying IH on `C` and `R` inside `∑ A` and
        -- evaluating the exact Bernoulli marginals!
        have hpiv_bound : ∀ piv ∈ T,
            (∑ A ∈ (T.erase piv).powerset,
              let C := insert piv A
              let R := T \ C
              bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                (hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
                  lpPivotExpCost m (truncDissim m D) (hierLPRestrict x) C +
                  lpPivotExpCost (m + 1) D x R)) ≤
            ((m : ℝ) + 5 / 2) * hierLPCostOn (m + 1) D x T -
              ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g piv i j := by
          intro piv hpiv
          have hprob_nn : ∀ A ∈ (T.erase piv).powerset,
              0 ≤ bernoulliProd (fun v => xt piv v) (T.erase piv) A := fun A _ => by
            unfold bernoulliProd
            exact mul_nonneg (Finset.prod_nonneg fun v _ => by linarith [(hx.2.1 (Fin.last m) piv v).2])
              (Finset.prod_nonneg fun v _ => (hx.2.1 (Fin.last m) piv v).1)
          -- Apply outer IH on `C` and inner IH on `R` inside each summand `A`.
          have hstep1 :
              (∑ A ∈ (T.erase piv).powerset,
                let C := insert piv A
                let R := T \ C
                bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                  (hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
                    lpPivotExpCost m (truncDissim m D) (hierLPRestrict x) C +
                    lpPivotExpCost (m + 1) D x R)) ≤
              ∑ A ∈ (T.erase piv).powerset,
                let C := insert piv A
                let R := T \ C
                bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                  (((m : ℝ) + 5 / 2) * hierLPCostOn (m + 1) D x T -
                    (∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j),
                      let b1 : Bool := decide (i ∈ C)
                      let b2 : Bool := decide (j ∈ C)
                      if b1 && b2 then
                        (((m : ℝ) + 5 / 2) * hierLPLayerCost (m + 1) (D i j) (xt i j) +
                          hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j) -
                        (if D i j = m + 1 then (1 : ℝ) else 0)
                      else if b1 != b2 then
                        ((m : ℝ) + 5 / 2) * hierLPPairCost (m + 1) D x i j -
                        (((m + 1 : ℕ) : ℝ) - (D i j : ℝ))
                      else 0)) := by
            refine Finset.sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (hprob_nn A hA)
            dsimp only
            let C := insert piv A
            let R := T \ C
            have hC_sub : C ⊆ T := fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hyA
              · exact hpiv
              · exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hA hyA)).2
            have hR_le : R.card ≤ k := by
              have hsub : T \ C ⊂ T := Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.sdiff_subset, fun h => by
                  have hpiv' : piv ∈ T \ C := h.symm ▸ hpiv
                  exact (Finset.mem_sdiff.mp hpiv').2 (Finset.mem_insert_self piv A)⟩
              have := Finset.card_lt_card hsub; dsimp only [R]; omega
            have hIHC := ihM (truncDissim m D) htrunc_D (hierLPRestrict x) hx_rest C
            have hIHR : lpPivotExpCost (m + 1) D x R ≤
                ((m : ℝ) + 5 / 2) * hierLPCostOn (m + 1) D x R := by
              have h := ihk R hR_le; push_cast at h; linarith
            let gA (i j : Fin n) : ℝ :=
              let b1 : Bool := decide (i ∈ C)
              let b2 : Bool := decide (j ∈ C)
              if b1 && b2 then
                (((m : ℝ) + 5 / 2) * hierLPLayerCost (m + 1) (D i j) (xt i j) +
                  hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j) -
                (if D i j = m + 1 then (1 : ℝ) else 0)
              else if b1 != b2 then
                ((m : ℝ) + 5 / 2) * hierLPPairCost (m + 1) D x i j -
                (((m + 1 : ℕ) : ℝ) - (D i j : ℝ))
              else 0
            have hLP_sp := sum_pairs_split hC_sub (hierLPPairCost (m + 1) D x)
              (hierLPPairCost_symm hD.2.1 hx)
            have hgA_sym : ∀ i j, gA i j = gA j i := fun i j => by
              dsimp only [gA, xt]
              have h1 : (decide (i ∈ C) && decide (j ∈ C)) = (decide (j ∈ C) && decide (i ∈ C)) :=
                Bool.and_comm _ _
              have h2 : (decide (i ∈ C) != decide (j ∈ C)) = (decide (j ∈ C) != decide (i ∈ C)) := by
                cases decide (i ∈ C) <;> cases decide (j ∈ C) <;> rfl
              rw [h1, h2, hD.2.1 i j, hx.2.2.1 (Fin.last m) i j,
                hierLPPairCost_symm hD.2.1 hx i j,
                hierLPPairCost_symm htrunc_D.2.1 hx_rest i j]
            have hgA_sp := sum_pairs_split hC_sub gA hgA_sym
            have hgA_C : (∑ i ∈ C, ∑ j ∈ C.filter (fun j => i < j), gA i j) =
                ((m : ℝ) + 5 / 2) * hierLPCostOn (m + 1) D x C -
                ((m : ℝ) + 3 / 2) * hierLPCostOn m (truncDissim m D) (hierLPRestrict x) C -
                hierTopMergeCost (m + 1) D C := by
              unfold hierLPCostOn hierTopMergeCost
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjC := (Finset.mem_filter.mp hj).1
              dsimp only [gA]; simp only [hi, hjC, decide_true, Bool.and_self, ↓reduceIte]
              rw [hierLPPairCost_succ_split D x i j]; ring
            have hgA_R : (∑ i ∈ R, ∑ j ∈ R.filter (fun j => i < j), gA i j) = 0 := by
              apply Finset.sum_eq_zero; intro i hi
              apply Finset.sum_eq_zero; intro j hj
              have hiNC := (Finset.mem_sdiff.mp hi).2
              have hjNC := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
              dsimp only [gA]; simp [hiNC, hjNC]
            have hgA_CR : (∑ u ∈ C, ∑ v ∈ R, gA u v) =
                ((m : ℝ) + 5 / 2) * (∑ u ∈ C, ∑ v ∈ R, hierLPPairCost (m + 1) D x u v) -
                hierTopSepCost (m + 1) D C R := by
              unfold hierTopSepCost
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun v hv => ?_
              have hvNC := (Finset.mem_sdiff.mp hv).2
              dsimp only [gA]; simp [hu, hvNC]
            change _ ≤ ((m : ℝ) + 5 / 2) * hierLPCostOn (m + 1) D x T -
              ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), gA i j
            rw [hgA_sp, hgA_C, hgA_R, hgA_CR]
            dsimp only [R] at hLP_sp hIHR ⊢
            unfold hierLPCostOn at hLP_sp hIHC hIHR ⊢
            rw [hLP_sp]
            linarith
          -- Evaluate the expectation over `A ∈ (T.erase piv).powerset` using our exact marginals!
          refine le_trans hstep1 (le_of_eq ?_)
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [← Finset.sum_mul, bernoulliProd_sum_one, one_mul]
          · -- Swap `∑ A` inside `∑ i ∈ T, ∑ j ∈ T.filter (i < ·)` and match `g piv i j`!
            have hswap : (∑ A ∈ (T.erase piv).powerset,
                bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                  ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j),
                    let C := insert piv A
                    let b1 : Bool := decide (i ∈ C)
                    let b2 : Bool := decide (j ∈ C)
                    if b1 && b2 then
                      (((m : ℝ) + 5 / 2) * hierLPLayerCost (m + 1) (D i j) (xt i j) +
                        hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j) -
                      (if D i j = m + 1 then (1 : ℝ) else 0)
                    else if b1 != b2 then
                      ((m : ℝ) + 5 / 2) * hierLPPairCost (m + 1) D x i j -
                      (((m + 1 : ℕ) : ℝ) - (D i j : ℝ))
                    else 0) =
                ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j),
                  ∑ A ∈ (T.erase piv).powerset,
                    bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                      (let C := insert piv A
                       let b1 : Bool := decide (i ∈ C)
                       let b2 : Bool := decide (j ∈ C)
                       if b1 && b2 then
                         (((m : ℝ) + 5 / 2) * hierLPLayerCost (m + 1) (D i j) (xt i j) +
                           hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j) -
                         (if D i j = m + 1 then (1 : ℝ) else 0)
                       else if b1 != b2 then
                         ((m : ℝ) + 5 / 2) * hierLPPairCost (m + 1) D x i j -
                         (((m + 1 : ℕ) : ℝ) - (D i j : ℝ))
                       else 0) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
            have hjT := (Finset.mem_filter.mp hj).1
            have hij : i < j := (Finset.mem_filter.mp hj).2
            let cBoth : ℝ :=
              (((m : ℝ) + 5 / 2) * hierLPLayerCost (m + 1) (D i j) (xt i j) +
                hierLPPairCost m (truncDissim m D) (hierLPRestrict x) i j) -
              (if D i j = m + 1 then (1 : ℝ) else 0)
            let cSep : ℝ :=
              ((m : ℝ) + 5 / 2) * hierLPPairCost (m + 1) D x i j -
              (((m + 1 : ℕ) : ℝ) - (D i j : ℝ))
            have hgoal_eq : g piv i j =
                ((1 - xt piv i) * (1 - xt piv j)) * cBoth +
                ((1 - xt piv i) * xt piv j + xt piv i * (1 - xt piv j)) * cSep := by
              dsimp only [g, cBoth, cSep]
              rw [hierLPPairCost_succ_split D x i j]; ring
            rw [hgoal_eq]
            by_cases hip : i = piv
            · subst hip
              have hjp : j ∈ T.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hjT⟩
              have hxi0 : xt i i = 0 := hx.1 (Fin.last m) i
              have hmarg := bernoulliProd_marginal_one (fun v => xt i v) hjp
              have hsplit : (∑ A ∈ (T.erase i).powerset,
                  bernoulliProd (fun v => xt i v) (T.erase i) A *
                    (if (decide (i ∈ insert i A) && decide (j ∈ insert i A)) then cBoth
                     else if (decide (i ∈ insert i A) != decide (j ∈ insert i A)) then cSep
                     else 0)) =
                  (∑ A ∈ (T.erase i).powerset.filter (fun A => j ∈ A),
                    bernoulliProd (fun v => xt i v) (T.erase i) A * cBoth) +
                  (∑ A ∈ (T.erase i).powerset.filter (fun A => j ∉ A),
                    bernoulliProd (fun v => xt i v) (T.erase i) A * cSep) := by
                rw [← Finset.sum_filter_add_sum_filter_not (T.erase i).powerset (fun A => j ∈ A)]
                congr 1
                · refine Finset.sum_congr rfl fun A hA => ?_
                  have hjA : j ∈ A := (Finset.mem_filter.mp hA).2
                  simp [hjA]
                · refine Finset.sum_congr rfl fun A hA => ?_
                  have hjA : j ∉ A := (Finset.mem_filter.mp hA).2
                  simp [hjA, ne_of_gt hij]
              change (∑ A ∈ (T.erase i).powerset,
                  bernoulliProd (fun v => xt i v) (T.erase i) A *
                    (if (decide (i ∈ insert i A) && decide (j ∈ insert i A)) then cBoth
                     else if (decide (i ∈ insert i A) != decide (j ∈ insert i A)) then cSep
                     else 0)) = _
              rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, hmarg.1, hmarg.2, hxi0]; ring
            · by_cases hjp : j = piv
              · subst hjp
                have hip' : i ∈ T.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
                have hxj0 : xt j j = 0 := hx.1 (Fin.last m) j
                have hmarg := bernoulliProd_marginal_one (fun v => xt j v) hip'
                have hsplit : (∑ A ∈ (T.erase j).powerset,
                    bernoulliProd (fun v => xt j v) (T.erase j) A *
                      (if (decide (i ∈ insert j A) && decide (j ∈ insert j A)) then cBoth
                       else if (decide (i ∈ insert j A) != decide (j ∈ insert j A)) then cSep
                       else 0)) =
                    (∑ A ∈ (T.erase j).powerset.filter (fun A => i ∈ A),
                      bernoulliProd (fun v => xt j v) (T.erase j) A * cBoth) +
                    (∑ A ∈ (T.erase j).powerset.filter (fun A => i ∉ A),
                      bernoulliProd (fun v => xt j v) (T.erase j) A * cSep) := by
                  rw [← Finset.sum_filter_add_sum_filter_not (T.erase j).powerset (fun A => i ∈ A)]
                  congr 1
                  · refine Finset.sum_congr rfl fun A hA => ?_
                    have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
                    simp [hiA]
                  · refine Finset.sum_congr rfl fun A hA => ?_
                    have hiA : i ∉ A := (Finset.mem_filter.mp hA).2
                    simp [hiA, ne_of_lt hij]
                change (∑ A ∈ (T.erase j).powerset,
                    bernoulliProd (fun v => xt j v) (T.erase j) A *
                      (if (decide (i ∈ insert j A) && decide (j ∈ insert j A)) then cBoth
                       else if (decide (i ∈ insert j A) != decide (j ∈ insert j A)) then cSep
                       else 0)) = _
                rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, hmarg.1, hmarg.2, hxj0]; ring
              · have hi' : i ∈ T.erase piv := Finset.mem_erase.mpr ⟨hip, hi⟩
                have hj' : j ∈ T.erase piv := Finset.mem_erase.mpr ⟨hjp, hjT⟩
                have hmarg := bernoulliProd_marginal_two (fun v => xt piv v) hi' hj' (ne_of_lt hij)
                -- Split powerset into the 4 disjoint events `(i ∈ A, j ∈ A)`!
                have hsplit : (∑ A ∈ (T.erase piv).powerset,
                    bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                      (if (decide (i ∈ insert piv A) && decide (j ∈ insert piv A)) then cBoth
                       else if (decide (i ∈ insert piv A) != decide (j ∈ insert piv A)) then cSep
                       else 0)) =
                    (∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∈ A ∧ j ∈ A),
                      bernoulliProd (fun v => xt piv v) (T.erase piv) A * cBoth) +
                    (∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∈ A ∧ j ∉ A),
                      bernoulliProd (fun v => xt piv v) (T.erase piv) A * cSep) +
                    (∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∉ A ∧ j ∈ A),
                      bernoulliProd (fun v => xt piv v) (T.erase piv) A * cSep) := by
                  rw [← Finset.sum_filter_add_sum_filter_not (T.erase piv).powerset (fun A => i ∈ A)]
                  rw [← Finset.sum_filter_add_sum_filter_not
                        ((T.erase piv).powerset.filter (fun A => i ∈ A)) (fun A => j ∈ A)]
                  rw [← Finset.sum_filter_add_sum_filter_not
                        ((T.erase piv).powerset.filter (fun A => i ∉ A)) (fun A => j ∈ A)]
                  simp only [Finset.filter_filter]
                  have hzero : (∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∉ A ∧ j ∉ A),
                      bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                        (if (decide (i ∈ insert piv A) && decide (j ∈ insert piv A)) then cBoth
                         else if (decide (i ∈ insert piv A) != decide (j ∈ insert piv A)) then cSep
                         else 0)) = 0 := by
                    apply Finset.sum_eq_zero; intro A hA
                    have h1 := (Finset.mem_filter.mp hA).2.1
                    have h2 := (Finset.mem_filter.mp hA).2.2
                    simp [h1, h2, hip, hjp]
                  rw [hzero, add_zero]
                  have h1 : (∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∈ A ∧ j ∈ A),
                      bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                        (if (decide (i ∈ insert piv A) && decide (j ∈ insert piv A)) then cBoth
                         else if (decide (i ∈ insert piv A) != decide (j ∈ insert piv A)) then cSep
                         else 0)) =
                      ∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∈ A ∧ j ∈ A),
                        bernoulliProd (fun v => xt piv v) (T.erase piv) A * cBoth :=
                    Finset.sum_congr rfl fun A hA => by
                      have ha := (Finset.mem_filter.mp hA).2; simp [ha.1, ha.2]
                  have h2 : (∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∈ A ∧ j ∉ A),
                      bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                        (if (decide (i ∈ insert piv A) && decide (j ∈ insert piv A)) then cBoth
                         else if (decide (i ∈ insert piv A) != decide (j ∈ insert piv A)) then cSep
                         else 0)) =
                      ∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∈ A ∧ j ∉ A),
                        bernoulliProd (fun v => xt piv v) (T.erase piv) A * cSep :=
                    Finset.sum_congr rfl fun A hA => by
                      have ha := (Finset.mem_filter.mp hA).2; simp [ha.1, ha.2, hjp]
                  have h3 : (∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∉ A ∧ j ∈ A),
                      bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                        (if (decide (i ∈ insert piv A) && decide (j ∈ insert piv A)) then cBoth
                         else if (decide (i ∈ insert piv A) != decide (j ∈ insert piv A)) then cSep
                         else 0)) =
                      ∑ A ∈ (T.erase piv).powerset.filter (fun A => i ∉ A ∧ j ∈ A),
                        bernoulliProd (fun v => xt piv v) (T.erase piv) A * cSep :=
                    Finset.sum_congr rfl fun A hA => by
                      have ha := (Finset.mem_filter.mp hA).2; simp [ha.1, ha.2, hip]
                  rw [h1, h2, h3]
                change (∑ A ∈ (T.erase piv).powerset,
                    bernoulliProd (fun v => xt piv v) (T.erase piv) A *
                      (if (decide (i ∈ insert piv A) && decide (j ∈ insert piv A)) then cBoth
                       else if (decide (i ∈ insert piv A) != decide (j ∈ insert piv A)) then cSep
                       else 0)) = _
                rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
                  hmarg.1, hmarg.2.1, hmarg.2.2.1]; ring
        -- Step 2: Sum `hpiv_bound` over `piv ∈ T` and prove `0 ≤ ∑ piv, ∑ i < j, g piv i j`!
        have hsum_le : (∑ piv ∈ T, ∑ A ∈ (T.erase piv).powerset,
            let C := insert piv A
            let R := T \ C
            bernoulliProd (fun v => xt piv v) (T.erase piv) A *
              (hierTopSepCost (m + 1) D C R + hierTopMergeCost (m + 1) D C +
                lpPivotExpCost m (truncDissim m D) (hierLPRestrict x) C +
                lpPivotExpCost (m + 1) D x R)) ≤
            (∑ _piv ∈ T, ((m : ℝ) + 5 / 2) * hierLPCostOn (m + 1) D x T) -
            (∑ piv ∈ T, ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g piv i j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum hpiv_bound
        have hg_total_nonneg : 0 ≤ ∑ piv ∈ T, ∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g piv i j := by
          rw [sum_pivot_pairs_eq_pairs_add_triples]
          apply add_nonneg
          · -- `2`-vertex terms `g i i j + g j i j ≥ 0`.
            refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
            have h2v : ∀ a b : Fin n, 0 ≤ g a a b := fun a b => by
              dsimp only [g]
              have ha0 : xt a a = 0 := hx.1 (Fin.last m) a
              have h01 := hx.2.1 (Fin.last m) a b
              have hlp := hierLPPairCost_nonneg (truncDissim m D) hx_rest a b
              have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              rw [ha0]
              have hbel_coeff : 0 ≤ (1 - 0 * xt a b) * ((m : ℝ) + 5 / 2) -
                  (1 - 0) * (1 - xt a b) * ((m : ℝ) + 3 / 2) := by nlinarith
              have hbel_nn : 0 ≤ ((1 - 0 * xt a b) * ((m : ℝ) + 5 / 2) -
                  (1 - 0) * (1 - xt a b) * ((m : ℝ) + 3 / 2)) *
                  hierLPPairCost m (truncDissim m D) (hierLPRestrict x) a b :=
                mul_nonneg hbel_coeff hlp
              by_cases hM : D a b = m + 1
              · unfold hierLPLayerCost; rw [hM]; simp only [lt_self_iff_false, ↓reduceIte, sub_self]
                nlinarith
              · have hlt : D a b < m + 1 := by have := hD.2.2 a b; omega
                unfold hierLPLayerCost; simp only [hM, hlt, ↓reduceIte]
                have hD0 : (0 : ℝ) ≤ (D a b : ℝ) := Nat.cast_nonneg _
                push_cast; nlinarith
            have hsym_j : g j i j = g j j i := by
              dsimp only [g, xt]
              rw [hD.2.1 i j, hx.2.2.1 (Fin.last m) i j,
                hierLPPairCost_symm htrunc_D.2.1 hx_rest i j]; ring
            rw [hsym_j]; exact add_nonneg (h2v i j) (h2v j i)
          · -- `3`-vertex triangle terms `g c a b + g b a c + g a b c ≥ 0`:
            -- decompose into `(5/2)` top-layer (`lpPivot_top_five_halves_triangle`) + `m` decoupled
            -- lower layers (`lpPivot_lower_layer_charge`)!
            refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
              Finset.sum_nonneg fun c _ => ?_
            let u := xt b c; let v := xt a c; let w := xt a b
            have hu01 : 0 ≤ u ∧ u ≤ 1 := hx.2.1 (Fin.last m) b c
            have hv01 : 0 ≤ v ∧ v ≤ 1 := hx.2.1 (Fin.last m) a c
            have hw01 : 0 ≤ w ∧ w ≤ 1 := hx.2.1 (Fin.last m) a b
            have huv : w ≤ u + v := by
              have h := hx.2.2.2.2 (Fin.last m) a c b
              rw [hx.2.2.1 (Fin.last m) c b] at h
              dsimp only [u, v, w, xt]; linarith
            have huw : v ≤ u + w := by
              have h := hx.2.2.2.2 (Fin.last m) a b c; dsimp only [u, v, w, xt]; linarith
            have hvw : u ≤ v + w := by
              have h := hx.2.2.2.2 (Fin.last m) b a c
              rw [hx.2.2.1 (Fin.last m) b a] at h; dsimp only [u, v, w, xt]; linarith
            -- Decompose `m + 1 - d = [d < m + 1] + ∑ ℓ : Fin m, [d < ℓ.val + 1]` for `d ≤ m + 1`.
            have hsub_decomp : ∀ d : ℕ, d ≤ m + 1 →
                (((m + 1 : ℕ) : ℝ) - (d : ℝ)) =
                  (if d < m + 1 then (1 : ℝ) else 0) +
                  ∑ ℓ : Fin m, if d < ℓ.val + 1 then (1 : ℝ) else 0 := by
              intro d hd
              have hsum : (∑ ℓ : Fin (m + 1), if d < ℓ.val + 1 then (1 : ℝ) else 0) =
                  ((m + 1 : ℕ) : ℝ) - (d : ℝ) := by
                have hnat : (∑ ℓ : Fin (m + 1), if d < ℓ.val + 1 then (1 : ℕ) else 0) = m + 1 - d := by
                  have hbi : (Finset.univ.filter (fun ℓ : Fin (m + 1) => d < ℓ.val + 1)).card =
                      m + 1 - d := by
                    have hcomp : (Finset.univ.filter (fun ℓ : Fin (m + 1) => d < ℓ.val + 1)).card +
                        (Finset.univ.filter (fun ℓ : Fin (m + 1) => ¬ (d < ℓ.val + 1))).card = m + 1 := by
                      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
                        (fun ℓ => d < ℓ.val + 1) (fun _ => (1 : ℕ))
                      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
                        Fintype.card_fin] at this
                      exact this
                    have hlt_c : (Finset.univ.filter (fun ℓ : Fin (m + 1) => ¬ (d < ℓ.val + 1))).card = d := by
                      have him : Finset.univ.filter (fun ℓ : Fin (m + 1) => ¬ (d < ℓ.val + 1)) =
                          (Finset.univ : Finset (Fin d)).image
                            (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) := by
                        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                        constructor
                        · intro h; exact ⟨⟨ℓ.val, by omega⟩, by ext; rfl⟩
                        · rintro ⟨i, hi⟩; have := congrArg Fin.val hi; dsimp only at this; omega
                      rw [him, Finset.card_image_of_injective]
                      · simp
                      · intro i₁ i₂ h; exact Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h)
                    omega
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hbi]
                have hR : (∑ ℓ : Fin (m + 1), if d < ℓ.val + 1 then (1 : ℝ) else 0) =
                    ((m + 1 - d : ℕ) : ℝ) := by
                  rw [← hnat]; push_cast; refine Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> simp
                rw [hR, Nat.cast_sub hd]
              rw [← hsum, Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]; ring
            -- Note that for each edge `(i, j)`, the `hierLPPairCost m` coefficient in `g` is `≥ 1 - pu * pv`!
            have hcoeff_ge : ∀ p q : ℝ, 0 ≤ p ∧ p ≤ 1 → 0 ≤ q ∧ q ≤ 1 →
                1 - p * q ≤ (1 - p * q) * ((m : ℝ) + 5 / 2) -
                  (1 - p) * (1 - q) * ((m : ℝ) + 3 / 2) := fun p q hp hq => by
              have hdiff : ((1 - p * q) * ((m : ℝ) + 5 / 2) - (1 - p) * (1 - q) * ((m : ℝ) + 3 / 2)) -
                  (1 - p * q) = ((1 - p) * q + p * (1 - q)) * ((m : ℝ) + 3 / 2) := by ring
              have h1 : 0 ≤ (1 - p) * q + p * (1 - q) := by
                have := mul_nonneg (by linarith : 0 ≤ 1 - p) hq.1
                have := mul_nonneg hp.1 (by linarith : 0 ≤ 1 - q)
                linarith
              have h2 : 0 ≤ (m : ℝ) + 3 / 2 := by positivity
              linarith [mul_nonneg h1 h2]
            -- Lower-bound `g c a b + g b a c + g a b c` by `top_slack + ∑ ℓ : Fin m, layer_slack ℓ`!
            have hsym_ab : xt c a = v ∧ xt c b = u := ⟨hx.2.2.1 _ c a, hx.2.2.1 _ c b⟩
            have hsym_ac : xt b a = w := hx.2.2.1 _ b a
            have htop_ge := lpPivot_top_five_halves_triangle hu01 hv01 hw01 huv huw hvw
              (decide (D b c = m + 1)) (decide (D a c = m + 1)) (decide (D a b = m + 1))
            have hlow_ge : ∀ ℓ : Fin m,
                let sa := (1 - v) * w + v * (1 - w)
                let sb := (1 - u) * w + u * (1 - w)
                let sc := (1 - u) * v + u * (1 - v)
                (if D b c < ℓ.val + 1 then sa else 0) +
                (if D a c < ℓ.val + 1 then sb else 0) +
                (if D a b < ℓ.val + 1 then sc else 0) ≤
                ((1 - v * w) * hierLPLayerCost (m + 1) (D b c) u +
                  (1 - u * w) * hierLPLayerCost (m + 1) (D a c) v +
                  (1 - u * v) * hierLPLayerCost (m + 1) (D a b) w) +
                ((1 - v * w) * hierLPLayerCost (ℓ.val + 1) (truncDissim m D b c) (x ℓ.castSucc b c) +
                  (1 - u * w) * hierLPLayerCost (ℓ.val + 1) (truncDissim m D a c) (x ℓ.castSucc a c) +
                  (1 - u * v) * hierLPLayerCost (ℓ.val + 1) (truncDissim m D a b) (x ℓ.castSucc a b)) := by
              intro ℓ
              have hℓ_le : ℓ.castSucc ≤ Fin.last m := Fin.le_last _
              have hx_ge : u ≤ x ℓ.castSucc b c ∧ x ℓ.castSucc b c ≤ 1 :=
                ⟨hx.2.2.2.1 _ _ _ _ hℓ_le, (hx.2.1 _ _ _).2⟩
              have hy_ge : v ≤ x ℓ.castSucc a c ∧ x ℓ.castSucc a c ≤ 1 :=
                ⟨hx.2.2.2.1 _ _ _ _ hℓ_le, (hx.2.1 _ _ _).2⟩
              have hz_ge : w ≤ x ℓ.castSucc a b ∧ x ℓ.castSucc a b ≤ 1 :=
                ⟨hx.2.2.2.1 _ _ _ _ hℓ_le, (hx.2.1 _ _ _).2⟩
              have hch := lpPivot_lower_layer_charge hu01 hv01 hw01 huv huw hvw hx_ge hy_ge hz_ge
                (decide (D b c < ℓ.val + 1)) (decide (D a c < ℓ.val + 1)) (decide (D a b < ℓ.val + 1))
                (decide (D b c = m + 1)) (decide (D a c = m + 1)) (decide (D a b = m + 1))
                (fun h => decide_eq_false (by have := of_decide_eq_true h; have := ℓ.isLt; omega))
                (fun h => decide_eq_false (by have := of_decide_eq_true h; have := ℓ.isLt; omega))
                (fun h => decide_eq_false (by have := of_decide_eq_true h; have := ℓ.isLt; omega))
              dsimp only at hch ⊢
              -- Match `hierLPLayerCost` with the `if`s in `hch`!
              have hlpM : ∀ (d : ℕ) (val : ℝ), d ≤ m + 1 →
                  hierLPLayerCost (m + 1) d val = if decide (d = m + 1) then 1 - val else val :=
                fun d val hd => by
                  unfold hierLPLayerCost; by_cases h : d = m + 1
                  · simp [h]
                  · have hlt : d < m + 1 := by omega
                    simp [h, hlt]
              have hlpL : ∀ (d : ℕ) (val : ℝ),
                  hierLPLayerCost (ℓ.val + 1) (min d m) val =
                    if (!decide (d < ℓ.val + 1)) then 1 - val else val := fun d val => by
                unfold hierLPLayerCost
                have hiff : min d m < ℓ.val + 1 ↔ d < ℓ.val + 1 := by have := ℓ.isLt; omega
                by_cases h : d < ℓ.val + 1
                · simp [h, hiff.mpr h]
                · have h' : ¬ (min d m < ℓ.val + 1) := fun hc => h (hiff.mp hc)
                  simp [h, h']
              unfold truncDissim
              rw [hlpM _ _ (hD.2.2 b c), hlpM _ _ (hD.2.2 a c), hlpM _ _ (hD.2.2 a b),
                hlpL (D b c), hlpL (D a c), hlpL (D a b)]
              simpa [decide_eq_true_eq] using hch
            have hsum_low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ (Finset.univ : Finset (Fin m))) => hlow_ge ℓ
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum] at hsum_low
            -- Combine `htop_ge` + `hsum_low` with `hcoeff_ge` and `hsub_decomp`!
            have hc_ab := hcoeff_ge v u hv01 hu01
            have hc_ac := hcoeff_ge w u hw01 hu01
            have hc_bc := hcoeff_ge w v hw01 hv01
            have hlp_ab := hierLPPairCost_nonneg (truncDissim m D) hx_rest a b
            have hlp_ac := hierLPPairCost_nonneg (truncDissim m D) hx_rest a c
            have hlp_bc := hierLPPairCost_nonneg (truncDissim m D) hx_rest b c
            have hge_ab := mul_le_mul_of_nonneg_right hc_ab hlp_ab
            have hge_ac := mul_le_mul_of_nonneg_right hc_ac hlp_ac
            have hge_bc := mul_le_mul_of_nonneg_right hc_bc hlp_bc
            -- Normalize `htop_ge` to use `hierLPLayerCost (m + 1)`.
            have hlpM_eq : ∀ (d : ℕ) (val : ℝ), d ≤ m + 1 →
                (if decide (d = m + 1) then 1 - val else val) = hierLPLayerCost (m + 1) d val :=
              fun d val hd => by
                unfold hierLPLayerCost; by_cases h : d = m + 1
                · simp [h]
                · have hlt : d < m + 1 := by omega
                  simp [h, hlt]
            have hsep_top : ∀ (p q : ℝ) (d : ℕ), d ≤ m + 1 →
                (if decide (d = m + 1) then (1 - p) * (1 - q) else (1 - p) * q + p * (1 - q)) =
                (1 - p) * (1 - q) * (if d = m + 1 then (1 : ℝ) else 0) +
                  ((1 - p) * q + p * (1 - q)) * (if d < m + 1 then (1 : ℝ) else 0) :=
              fun p q d hd => by
                by_cases h : d = m + 1
                · simp [h]
                · have hlt : d < m + 1 := by omega
                  simp [h, hlt]
            dsimp only at htop_ge
            rw [hlpM_eq _ _ (hD.2.2 b c), hlpM_eq _ _ (hD.2.2 a c), hlpM_eq _ _ (hD.2.2 a b),
              hsep_top v w _ (hD.2.2 b c), hsep_top u w _ (hD.2.2 a c),
              hsep_top u v _ (hD.2.2 a b)] at htop_ge
            -- Rewrite `g c a b`, `g b a c`, `g a b c` in terms of `u, v, w` and `hsub_decomp`.
            dsimp only [g]
            rw [hsym_ab.1, hsym_ab.2, hsym_ac, hsub_decomp (D a b) (hD.2.2 a b),
              hsub_decomp (D a c) (hD.2.2 a c), hsub_decomp (D b c) (hD.2.2 b c)]
            have hsum_ite : ∀ (s : ℝ) (d : ℕ),
                s * ((if d < m + 1 then (1 : ℝ) else 0) +
                    ∑ ℓ : Fin m, if d < ℓ.val + 1 then (1 : ℝ) else 0) =
                  s * (if d < m + 1 then (1 : ℝ) else 0) +
                  ∑ ℓ : Fin m, if d < ℓ.val + 1 then s else 0 := fun s d => by
              rw [mul_add, Finset.mul_sum]; congr 1
              refine Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> ring
            rw [hsum_ite _ (D a b), hsum_ite _ (D a c), hsum_ite _ (D b c)]
            have hu_eq : xt b c = u := rfl
            have hv_eq : xt a c = v := rfl
            have hw_eq : xt a b = w := rfl
            rw [hu_eq, hv_eq, hw_eq]
            unfold hierLPPairCost hierLPRestrict at hge_ab hge_ac hge_bc ⊢
            have hvw_c : (1 - w) * v + w * (1 - v) = (1 - v) * w + v * (1 - w) := by ring
            have hwu_c : (1 - w) * u + w * (1 - u) = (1 - u) * w + u * (1 - w) := by ring
            have hvu_c : (1 - v) * u + v * (1 - u) = (1 - u) * v + u * (1 - v) := by ring
            have hmul_c : w * v = v * w ∧ w * u = u * w ∧ v * u = u * v :=
              ⟨mul_comm _ _, mul_comm _ _, mul_comm _ _⟩
            have h1m_c : (1 - w) * (1 - v) = (1 - v) * (1 - w) ∧
                (1 - w) * (1 - u) = (1 - u) * (1 - w) ∧
                (1 - v) * (1 - u) = (1 - u) * (1 - v) :=
              ⟨mul_comm _ _, mul_comm _ _, mul_comm _ _⟩
            simp only [hvw_c, hwu_c, hvu_c, hmul_c.1, hmul_c.2.1, hmul_c.2.2,
              h1m_c.1, h1m_c.2.1, h1m_c.2.2] at hge_ab hge_ac hge_bc ⊢
            have hdist_top : ∀ A B : ℝ, A * ((m : ℝ) + 5 / 2) * B =
                (m : ℝ) * (A * B) + (5 / 2) * (A * B) := fun A B => by ring
            rw [hdist_top (1 - u * v), hdist_top (1 - u * w), hdist_top (1 - v * w)]
            linarith
        linarith

/-- Specialization of `lpPivot_M_plus_three_halves_approx` to `M = 1` (Correlation Clustering):
exact `5 / 2` LP-Pivot approximation (`Ailon–Charikar–Newman` / `Ailon–Charikar '11`). -/
theorem lpPivot_corr_clust_five_halves {n : ℕ} {D : Fin n → Fin n → ℕ}
    (hD : IsMLevelDissim 1 D) {x : Fin 1 → Fin n → Fin n → ℝ} (hx : IsHierLPFeasible 1 x) :
    lpPivotExpCost 1 D x Finset.univ ≤ (5 / 2 : ℝ) * hierLPCostOn 1 D x Finset.univ := by
  have h := lpPivot_M_plus_three_halves_approx 1 D hD x hx Finset.univ
  norm_num at h ⊢; exact h

/-- Specialization of `lpPivot_M_plus_three_halves_approx` to `M = 2`: exact `7 / 2` LP-Pivot
approximation, strictly improving on combinatorial `HierPivot`'s factor `4`. -/
theorem lpPivot_two_level_seven_halves {n : ℕ} {D : Fin n → Fin n → ℕ}
    (hD : IsMLevelDissim 2 D) {x : Fin 2 → Fin n → Fin n → ℝ} (hx : IsHierLPFeasible 2 x) :
    lpPivotExpCost 2 D x Finset.univ ≤ (7 / 2 : ℝ) * hierLPCostOn 2 D x Finset.univ := by
  have h := lpPivot_M_plus_three_halves_approx 2 D hD x hx Finset.univ
  norm_num at h ⊢; exact h

/-- LP-guided `HierPivot` strictly improves the approximation ratio over combinatorial `HierPivot`
by `1 / 2` for every level count `M`. -/
theorem lpPivot_beats_comb_by_half (M : ℕ) :
    ((M : ℝ) + 3 / 2) + 1 / 2 = (M : ℝ) + 2 ∧ ((M : ℝ) + 3 / 2) < (M : ℝ) + 2 := by
  constructor <;> linarith

/-! ## Section 4: Region-Growing Ball Carving, `O((log n log log n)^{1/p})` `ℓ_p` Fitting, & `p → ∞` Limit -/

/-- Cut weight between a subset `B ⊆ S` and its complement `S \ B`. -/
def cutWeight {n : ℕ} (w : Fin n → Fin n → ℝ) (S B : Finset (Fin n)) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ S \ B, w u v

/-- Fractional edge volume inside `S`: `∑_{i < j ∈ S} w(i, j) * x(i, j)`. -/
def fracVol {n : ℕ} (w x : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j * x i j

/-- Fractional volume of edges in `S` having at least one endpoint in `B`. -/
def touchVol {n : ℕ} (w x : Fin n → Fin n → ℝ) (S B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), if i ∈ B ∨ j ∈ B then w i j * x i j else 0

/-- Metric ball around center `s` of radius `r` inside `S`. -/
noncomputable def metricBall {n : ℕ} (x : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (s : Fin n) (r : ℝ) : Finset (Fin n) :=
  S.filter (fun v => x s v ≤ r)

/-- Exact edge-volume split: removing `B ⊆ S` partitions `fracVol S` cleanly into `touchVol S B`
plus `fracVol (S \ B)`. -/
theorem fracVol_eq_touchVol_add_sdiff {n : ℕ} {w x : Fin n → Fin n → ℝ}
    {S B : Finset (Fin n)} (hBS : B ⊆ S) :
    fracVol w x S = touchVol w x S B + fracVol w x (S \ B) := by
  unfold fracVol touchVol
  have hdisj : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
      if ¬ (i ∈ B ∨ j ∈ B) then w i j * x i j else 0) =
      ∑ i ∈ S \ B, ∑ j ∈ (S \ B).filter (fun j => i < j), w i j * x i j := by
    have houter : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        if ¬ (i ∈ B ∨ j ∈ B) then w i j * x i j else 0) =
        (∑ i ∈ B, ∑ j ∈ S.filter (fun j => i < j),
          if ¬ (i ∈ B ∨ j ∈ B) then w i j * x i j else 0) +
        (∑ i ∈ S \ B, ∑ j ∈ S.filter (fun j => i < j),
          if ¬ (i ∈ B ∨ j ∈ B) then w i j * x i j else 0) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBS]
    rw [houter]
    have hB0 : (∑ i ∈ B, ∑ j ∈ S.filter (fun j => i < j),
        if ¬ (i ∈ B ∨ j ∈ B) then w i j * x i j else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by simp [hi]
    rw [hB0, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiNB : i ∉ B := (Finset.mem_sdiff.mp hi).2
    have hf : S.filter (fun j => i < j) =
        B.filter (fun j => i < j) ∪ (S \ B).filter (fun j => i < j) := by
      rw [← Finset.filter_union, Finset.union_sdiff_of_subset hBS]
    have hdj : Disjoint (B.filter (fun j => i < j)) ((S \ B).filter (fun j => i < j)) :=
      Finset.disjoint_left.mpr fun j h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [hf, Finset.sum_union hdj]
    have h1 : (∑ j ∈ B.filter (fun j => i < j),
        if ¬ (i ∈ B ∨ j ∈ B) then w i j * x i j else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).1]
    have h2 : (∑ j ∈ (S \ B).filter (fun j => i < j),
        if ¬ (i ∈ B ∨ j ∈ B) then w i j * x i j else 0) =
        ∑ j ∈ (S \ B).filter (fun j => i < j), w i j * x i j :=
      Finset.sum_congr rfl fun j hj => by
        have hjNB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
        simp [hiNB, hjNB]
    rw [h1, zero_add, h2]
  rw [← hdisj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Discrete telescoping helper for `List ℝ`. -/
private theorem sum_fin_sub_telescope {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ a : Fin m, (f a.succ - f a.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have hmatch : (∑ x : Fin k, (f x.castSucc.succ - f x.castSucc.castSucc)) =
        f (Fin.last k).castSucc - f 0 := h1
    rw [hmatch]
    simp only [Fin.succ_last]
    ring

/-- **Discrete Garg–Vazirani–Yannakakis Region-Growing Ball-Cut Theorem (`gvy_region_growing_cut`):**
Given nonnegative symmetric edge weights `w`, a nonnegative symmetric semimetric `x` on `S`,
a center `s ∈ S`, a radius `R > 0`, and any positive seed volume `V0 > 0`, there exists a radius
`r ∈ [0, R)` whose ball `B := metricBall x S s r` satisfies:
`cutWeight w S B ≤ (Real.log ((V0 + fracVol w x S) / V0) / R) * (V0 + touchVol w x S B)`.
Moreover, `s ∈ B`, and if some `t ∈ S` has `x s t ≥ R`, then `t ∈ S \ B`. -/
theorem gvy_region_growing_cut {n : ℕ} {w x : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    {s : Fin n} {R V0 : ℝ}
    (hs : s ∈ S) (hR : 0 < R) (hV0 : 0 < V0)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_sym : ∀ i j, w i j = w j i)
    (hx_diag : ∀ i, x i i = 0) (hx_nn : ∀ i j, 0 ≤ x i j)
    (hx_sym : ∀ i j, x i j = x j i) (hx_tri : ∀ i j k, x i k ≤ x i j + x j k) :
    ∃ r : ℝ, 0 ≤ r ∧ r < R ∧
      s ∈ metricBall x S s r ∧
      (∀ t ∈ S, R ≤ x s t → t ∈ S \ metricBall x S s r) ∧
      cutWeight w S (metricBall x S s r) ≤
        (Real.log ((V0 + fracVol w x S) / V0) / R) *
          (V0 + touchVol w x S (metricBall x S s r)) := by
  classical
  -- Build sorted strictly increasing breakpoint list `0 = L[0] < L[1] < ... < L[m] = R`.
  let pts : Finset ℝ := insert 0 (insert R ((S.image (fun v => x s v)).filter (fun r => r < R)))
  let L : List ℝ := pts.sort (· ≤ ·)
  have hmemL : ∀ r : ℝ, r ∈ L ↔ r ∈ pts := fun r => Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ L := (hmemL 0).mpr (Finset.mem_insert_self 0 _)
  have hR_mem : R ∈ L := (hmemL R).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self R _))
  have hpts_bounds : ∀ r ∈ pts, 0 ≤ r ∧ r ≤ R := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · exact ⟨le_refl 0, le_of_lt hR⟩
    · rcases Finset.mem_insert.mp hr1 with hEq | hr2
      · rw [hEq]; exact ⟨le_of_lt hR, le_refl R⟩
      · have hlt := (Finset.mem_filter.mp hr2).2
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hr2).1 with ⟨v, _, rfl⟩
        exact ⟨hx_nn s v, le_of_lt hlt⟩
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup pts (· ≤ ·)
  have hL_strict : L.Pairwise (· < ·) :=
    List.Pairwise.imp (fun {a b} h => lt_of_le_of_ne h.1 h.2) (hL_sorted.and hL_nodup)
  have hL_len : 2 ≤ L.length := by
    have hsub : ({0, R} : Finset ℝ) ⊆ pts := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_insert_self 0 _
      · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self R _)
    have hcard : ({0, R} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hR)
    have hle := Finset.card_le_card hsub
    have hlen : L.length = pts.card := Finset.length_sort (· ≤ ·)
    omega
  let m := L.length - 1
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hLm1 : m + 1 = L.length := by dsimp only [m]; omega
  let rSeq (a : Fin (m + 1)) : ℝ := L[a.val]'(by omega)
  have hr_strict : ∀ a b : Fin (m + 1), a < b → rSeq a < rSeq b := fun a b hab =>
    List.pairwise_iff_getElem.mp hL_strict a.val b.val (by omega) (by omega) hab
  have hr_zero : rSeq 0 = 0 := by
    have hge : 0 ≤ rSeq 0 := (hpts_bounds _ ((hmemL _).mp (List.getElem_mem _))).1
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h0_mem
    have hle : rSeq 0 ≤ 0 := by
      rw [← hval]
      by_cases h0 : idx = 0
      · subst h0; exact le_refl _
      · exact le_of_lt (hr_strict 0 ⟨idx, by omega⟩ (by show 0 < idx; omega))
    linarith
  have hr_last : rSeq (Fin.last m) = R := by
    have hle : rSeq (Fin.last m) ≤ R := (hpts_bounds _ ((hmemL _).mp (List.getElem_mem _))).2
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hR_mem
    have hge : R ≤ rSeq (Fin.last m) := by
      rw [← hval]
      by_cases hlast : idx = m
      · subst hlast; exact le_refl _
      · exact le_of_lt (hr_strict ⟨idx, by omega⟩ (Fin.last m) (by show idx < m; omega))
    linarith
  -- No vertex `v ∈ S` lies strictly between consecutive breakpoints `rSeq a.castSucc` and `rSeq a.succ`.
  have hno_between : ∀ (a : Fin m) (v : Fin n), v ∈ S →
      ¬ (rSeq a.castSucc < x s v ∧ x s v < rSeq a.succ) := by
    intro a v hv ⟨hgt, hlt⟩
    have hvR : x s v < R := lt_of_lt_of_le hlt (by
      rw [← hr_last]
      by_cases he : a.succ = Fin.last m
      · rw [he]
      · exact le_of_lt (hr_strict a.succ (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) he)))
    have hmem : x s v ∈ L := (hmemL _).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hvR⟩)))
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
    have hi_gt : a.val < idx := by
      by_contra hle
      have hle' : idx ≤ a.val := Nat.le_of_not_lt hle
      have : rSeq ⟨idx, by omega⟩ ≤ rSeq a.castSucc := by
        by_cases he : idx = a.val
        · subst he; exact le_refl _
        · exact le_of_lt (hr_strict ⟨idx, by omega⟩ a.castSucc (by show idx < a.val; omega))
      dsimp only [rSeq] at this; linarith
    have hi_lt : idx < a.val + 1 := by
      by_contra hge
      have hge' : a.val + 1 ≤ idx := Nat.le_of_not_lt hge
      have : rSeq a.succ ≤ rSeq ⟨idx, by omega⟩ := by
        by_cases he : a.val + 1 = idx
        · have : a.succ = ⟨idx, by omega⟩ := Fin.ext he; rw [this]
        · exact le_of_lt (hr_strict a.succ ⟨idx, by omega⟩ (by show a.val + 1 < idx; omega))
      dsimp only [rSeq] at this; linarith
    omega
  -- Continuous piecewise-linear volume potential `Φ(r)`.
  let edgePhi (r : ℝ) (i j : Fin n) : ℝ :=
    w i j * min (max 0 (r - min (x s i) (x s j))) (max (x s i) (x s j) - min (x s i) (x s j))
  let Φ (r : ℝ) : ℝ := V0 + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), edgePhi r i j
  have hPhi_zero : Φ 0 = V0 := by
    dsimp only [Φ, edgePhi]
    have h0 : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        w i j * min (max 0 (0 - min (x s i) (x s j)))
          (max (x s i) (x s j) - min (x s i) (x s j))) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      have hmin0 : 0 ≤ min (x s i) (x s j) := le_min (hx_nn s i) (hx_nn s j)
      have hdiff0 : 0 ≤ max (x s i) (x s j) - min (x s i) (x s j) := by
        linarith [min_le_max (a := x s i) (b := x s j)]
      rw [max_eq_left (by linarith), min_eq_left hdiff0, mul_zero]
    linarith
  have hPhi_pos : ∀ r : ℝ, 0 < Φ r := fun r => by
    dsimp only [Φ, edgePhi]
    have hsum : 0 ≤ ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        w i j * min (max 0 (r - min (x s i) (x s j)))
          (max (x s i) (x s j) - min (x s i) (x s j)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw_nn i j) (le_min (le_max_left _ _)
          (by linarith [min_le_max (a := x s i) (b := x s j)]))
    linarith
  have hPhi_le_touch : ∀ a : Fin m,
      Φ (rSeq a.succ) ≤ V0 + touchVol w x S (metricBall x S s (rSeq a.castSucc)) := by
    intro a
    let r0 := rSeq a.castSucc; let r1 := rSeq a.succ
    let B := metricBall x S s r0
    have hr_lt : r0 < r1 := hr_strict a.castSucc a.succ (by show a.val < a.val + 1; omega)
    dsimp only [Φ, edgePhi]; unfold touchVol
    suffices h : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
        w i j * min (max 0 (r1 - min (x s i) (x s j)))
          (max (x s i) (x s j) - min (x s i) (x s j))) ≤
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), if i ∈ B ∨ j ∈ B then w i j * x i j else 0 by
      linarith
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hjS := (Finset.mem_filter.mp hj).1
    by_cases hmem : i ∈ B ∨ j ∈ B
    · simp only [hmem, ↓reduceIte]
      have htri : max (x s i) (x s j) - min (x s i) (x s j) ≤ x i j := by
        have h1 := hx_tri s j i; rw [hx_sym j i] at h1
        have h2 := hx_tri s i j
        rcases le_total (x s i) (x s j) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; linarith
        · rw [max_eq_left hle, min_eq_right hle]; linarith
      exact mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) htri) (hw_nn i j)
    · simp only [hmem, ↓reduceIte]
      have hiNB : ¬ (x s i ≤ r0) := fun h => hmem (Or.inl (Finset.mem_filter.mpr ⟨hi, h⟩))
      have hjNB : ¬ (x s j ≤ r0) := fun h => hmem (Or.inr (Finset.mem_filter.mpr ⟨hjS, h⟩))
      have hi_ge : r1 ≤ x s i := by
        by_contra hlt; exact hno_between a i hi ⟨lt_of_not_ge hiNB, lt_of_not_ge hlt⟩
      have hj_ge : r1 ≤ x s j := by
        by_contra hlt; exact hno_between a j hjS ⟨lt_of_not_ge hjNB, lt_of_not_ge hlt⟩
      have hmin_ge : r1 ≤ min (x s i) (x s j) := le_min hi_ge hj_ge
      have hdiff0 : 0 ≤ max (x s i) (x s j) - min (x s i) (x s j) := by
        linarith [min_le_max (a := x s i) (b := x s j)]
      rw [max_eq_left (by linarith), min_eq_left hdiff0, mul_zero]
  have hPhi_R_le : Φ R ≤ V0 + fracVol w x S := by
    have h1 := hPhi_le_touch ⟨m - 1, by omega⟩
    have hlast_eq : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by ext; simp; omega
    rw [hlast_eq, hr_last] at h1
    have htouch_le : touchVol w x S (metricBall x S s (rSeq (⟨m - 1, by omega⟩ : Fin m).castSucc)) ≤
        fracVol w x S := by
      unfold touchVol fracVol
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs; · exact le_refl _
      · exact mul_nonneg (hw_nn i j) (hx_nn i j)
    linarith
  -- Exact interval increment: `Φ (rSeq a.succ) - Φ (rSeq a.castSucc) = (r1 - r0) * cutWeight w S B_a`.
  have hPhi_step : ∀ a : Fin m,
      Φ (rSeq a.succ) - Φ (rSeq a.castSucc) =
        (rSeq a.succ - rSeq a.castSucc) * cutWeight w S (metricBall x S s (rSeq a.castSucc)) := by
    intro a
    let r0 := rSeq a.castSucc; let r1 := rSeq a.succ
    let B := metricBall x S s r0
    have hr_lt : r0 < r1 := hr_strict a.castSucc a.succ (by show a.val < a.val + 1; omega)
    have hBS : B ⊆ S := Finset.filter_subset _ S
    have hsub : Φ r1 - Φ r0 =
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (edgePhi r1 i j - edgePhi r0 i j) := by
      dsimp only [Φ]; simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hsub]
    let dPhi (i j : Fin n) : ℝ := edgePhi r1 i j - edgePhi r0 i j
    have hdPhi_sym : ∀ i j, dPhi i j = dPhi j i := fun i j => by
      dsimp only [dPhi, edgePhi]; rw [hw_sym i j, min_comm (x s i), max_comm (x s i)]
    rw [sum_pairs_split hBS dPhi hdPhi_sym]
    -- Inside `B`: both `≤ r0 < r1`, so `dPhi = 0`.
    have hB0 : (∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), dPhi i j) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro j hj
      have hi_le : x s i ≤ r0 := (Finset.mem_filter.mp hi).2
      have hj_le : x s j ≤ r0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hmax_le : max (x s i) (x s j) ≤ r0 := max_le hi_le hj_le
      have hmin_le : min (x s i) (x s j) ≤ max (x s i) (x s j) := min_le_max
      have hm1 : max 0 (r1 - min (x s i) (x s j)) = r1 - min (x s i) (x s j) :=
        max_eq_right (by linarith)
      have hm0 : max 0 (r0 - min (x s i) (x s j)) = r0 - min (x s i) (x s j) :=
        max_eq_right (by linarith)
      have hn1 : min (r1 - min (x s i) (x s j)) (max (x s i) (x s j) - min (x s i) (x s j)) =
          max (x s i) (x s j) - min (x s i) (x s j) := min_eq_right (by linarith)
      have hn0 : min (r0 - min (x s i) (x s j)) (max (x s i) (x s j) - min (x s i) (x s j)) =
          max (x s i) (x s j) - min (x s i) (x s j) := min_eq_right (by linarith)
      dsimp only [dPhi, edgePhi]
      rw [hm1, hn1, hm0, hn0, sub_self]
    -- Outside `B`: both `≥ r1 > r0`, so `dPhi = 0`.
    have hR0 : (∑ i ∈ S \ B, ∑ j ∈ (S \ B).filter (fun j => i < j), dPhi i j) = 0 := by
      apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro j hj
      have hiS := (Finset.mem_sdiff.mp hi).1; have hiNB := (Finset.mem_sdiff.mp hi).2
      have hjR := (Finset.mem_filter.mp hj).1
      have hjS := (Finset.mem_sdiff.mp hjR).1; have hjNB := (Finset.mem_sdiff.mp hjR).2
      have hi_gt : r0 < x s i := lt_of_not_ge fun h => hiNB (Finset.mem_filter.mpr ⟨hiS, h⟩)
      have hj_gt : r0 < x s j := lt_of_not_ge fun h => hjNB (Finset.mem_filter.mpr ⟨hjS, h⟩)
      have hi_ge : r1 ≤ x s i := by
        by_contra hlt; exact hno_between a i hiS ⟨hi_gt, lt_of_not_ge hlt⟩
      have hj_ge : r1 ≤ x s j := by
        by_contra hlt; exact hno_between a j hjS ⟨hj_gt, lt_of_not_ge hlt⟩
      have hmin_ge : r1 ≤ min (x s i) (x s j) := le_min hi_ge hj_ge
      have hdiff0 : 0 ≤ max (x s i) (x s j) - min (x s i) (x s j) := by linarith [min_le_max (a := x s i) (b := x s j)]
      dsimp only [dPhi, edgePhi]
      rw [max_eq_left (by linarith), min_eq_left hdiff0,
        max_eq_left (by linarith), min_eq_left hdiff0, sub_self]
    -- Across `(B, S \ B)`: `x s u ≤ r0 < r1 ≤ x s v`, so `dPhi u v = (r1 - r0) * w u v`!
    have hCR : (∑ u ∈ B, ∑ v ∈ S \ B, dPhi u v) = (r1 - r0) * cutWeight w S B := by
      unfold cutWeight; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hu_le : x s u ≤ r0 := (Finset.mem_filter.mp hu).2
      have hvS := (Finset.mem_sdiff.mp hv).1; have hvNB := (Finset.mem_sdiff.mp hv).2
      have hv_gt : r0 < x s v := lt_of_not_ge fun h => hvNB (Finset.mem_filter.mpr ⟨hvS, h⟩)
      have hv_ge : r1 ≤ x s v := by
        by_contra hlt; exact hno_between a v hvS ⟨hv_gt, lt_of_not_ge hlt⟩
      have hmin_eq : min (x s u) (x s v) = x s u := min_eq_left (by linarith)
      have hmax_eq : max (x s u) (x s v) = x s v := max_eq_right (by linarith)
      dsimp only [dPhi, edgePhi]
      rw [hmin_eq, hmax_eq, max_eq_right (by linarith : 0 ≤ r1 - x s u),
        min_eq_left (by linarith : r1 - x s u ≤ x s v - x s u),
        max_eq_right (by linarith : 0 ≤ r0 - x s u),
        min_eq_left (by linarith : r0 - x s u ≤ x s v - x s u)]
      ring
    rw [hB0, hR0, hCR, zero_add, zero_add]
  -- Telescoping `Real.log` bound over `a : Fin m`!
  have hlog_step : ∀ a : Fin m,
      (rSeq a.succ - rSeq a.castSucc) *
        (cutWeight w S (metricBall x S s (rSeq a.castSucc)) / Φ (rSeq a.succ)) ≤
        Real.log (Φ (rSeq a.succ)) - Real.log (Φ (rSeq a.castSucc)) := by
    intro a
    have hP0 := hPhi_pos (rSeq a.castSucc)
    have hP1 := hPhi_pos (rSeq a.succ)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hP0 hP1)
    rw [Real.log_div (ne_of_gt hP0) (ne_of_gt hP1)] at hlog
    have hfrac : 1 - Φ (rSeq a.castSucc) / Φ (rSeq a.succ) =
        (rSeq a.succ - rSeq a.castSucc) *
          (cutWeight w S (metricBall x S s (rSeq a.castSucc)) / Φ (rSeq a.succ)) := by
      have hst := hPhi_step a
      have hne : Φ (rSeq a.succ) ≠ 0 := ne_of_gt hP1
      field_simp [hne]; linarith
    linarith
  have hsum_log : (∑ a : Fin m, (rSeq a.succ - rSeq a.castSucc) *
      (cutWeight w S (metricBall x S s (rSeq a.castSucc)) / Φ (rSeq a.succ))) ≤
      Real.log ((V0 + fracVol w x S) / V0) := by
    have h1 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin m))) => hlog_step a
    rw [sum_fin_sub_telescope (fun i => Real.log (Φ (rSeq i))), hr_last, hr_zero, hPhi_zero] at h1
    rw [← Real.log_div (ne_of_gt (hPhi_pos R)) (ne_of_gt hV0)] at h1
    have hdiv_le : Φ R / V0 ≤ (V0 + fracVol w x S) / V0 := div_le_div_of_nonneg_right hPhi_R_le (le_of_lt hV0)
    exact le_trans h1 (Real.log_le_log (div_pos (hPhi_pos R) hV0) hdiv_le)
  -- Pigeonhole over `a : Fin m`: since `∑ (r_{a+1} - r_a) = R > 0`, some `a` hits the average!
  let α := Real.log ((V0 + fracVol w x S) / V0) / R
  have hex : ∃ a : Fin m,
      cutWeight w S (metricBall x S s (rSeq a.castSucc)) / Φ (rSeq a.succ) ≤ α := by
    by_contra hall
    have hall' : ∀ a : Fin m,
        α < cutWeight w S (metricBall x S s (rSeq a.castSucc)) / Φ (rSeq a.succ) := fun a =>
      lt_of_not_ge fun h => hall ⟨a, h⟩
    have hstrict : (∑ a : Fin m, (rSeq a.succ - rSeq a.castSucc) * α) <
        ∑ a : Fin m, (rSeq a.succ - rSeq a.castSucc) *
          (cutWeight w S (metricBall x S s (rSeq a.castSucc)) / Φ (rSeq a.succ)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩) fun a _ => ?_
      have hpos : 0 < rSeq a.succ - rSeq a.castSucc :=
        sub_pos.mpr (hr_strict a.castSucc a.succ (by show a.val < a.val + 1; omega))
      exact mul_lt_mul_of_pos_left (hall' a) hpos
    rw [← Finset.sum_mul, sum_fin_sub_telescope rSeq, hr_last, hr_zero, sub_zero] at hstrict
    have hRα : R * α = Real.log ((V0 + fracVol w x S) / V0) := mul_div_cancel₀ _ (ne_of_gt hR)
    linarith
  rcases hex with ⟨a, ha⟩
  refine ⟨rSeq a.castSucc, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hpts_bounds _ ((hmemL _).mp (List.getElem_mem _))).1
  · rw [← hr_last]; exact hr_strict a.castSucc (Fin.last m) (by show a.val < m; exact a.isLt)
  · exact Finset.mem_filter.mpr ⟨hs, by rw [hx_diag s]; exact (hpts_bounds _ ((hmemL _).mp (List.getElem_mem _))).1⟩
  · intro t ht hxt
    refine Finset.mem_sdiff.mpr ⟨ht, fun hmem => ?_⟩
    have hle := (Finset.mem_filter.mp hmem).2
    have hlt : rSeq a.castSucc < R := by
      rw [← hr_last]; exact hr_strict a.castSucc (Fin.last m) (by show a.val < m; exact a.isLt)
    linarith
  · have hP1 := hPhi_pos (rSeq a.succ)
    have h1 : cutWeight w S (metricBall x S s (rSeq a.castSucc)) ≤ α * Φ (rSeq a.succ) :=
      (div_le_iff₀ hP1).mp ha
    have hα_nn : 0 ≤ α := by
      dsimp only [α]
      apply div_nonneg _ (le_of_lt hR)
      apply Real.log_nonneg
      rw [one_le_div hV0]
      have hVnn : 0 ≤ fracVol w x S :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn i j) (hx_nn i j)
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left (hPhi_le_touch a) hα_nn)

/-- **Iterative Region-Growing Ball-Carving Partition Theorem (`gvy_ball_partition_bound`):**
Given nonnegative symmetric weights `w`, a nonnegative symmetric semimetric `x` on `Fin n` (`n ≥ 1`),
and positive total fractional volume `V := fracVol w x Finset.univ > 0`, there exists a partition
of `Finset.univ` into pairwise disjoint nonempty clusters `P : List (Finset (Fin n))` such that:
1. Every cluster `C ∈ P` has `x`-diameter strictly less than `1 / 2` (`∀ u v ∈ C, x u v < 1 / 2`);
2. The total weight of edges cut between distinct clusters of `P` is at most
   `8 * Real.log (n + 1) * fracVol w x Finset.univ`. -/
theorem gvy_ball_partition_bound {n : ℕ} (hn : 1 ≤ n) {w x : Fin n → Fin n → ℝ}
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_sym : ∀ i j, w i j = w j i)
    (hx_diag : ∀ i, x i i = 0) (hx_nn : ∀ i j, 0 ≤ x i j)
    (hx_sym : ∀ i j, x i j = x j i) (hx_tri : ∀ i j k, x i k ≤ x i j + x j k) :
    ∃ P : List (Finset (Fin n)),
      (∀ C ∈ P, C.Nonempty) ∧
      (∀ u : Fin n, ∃ C ∈ P, u ∈ C) ∧
      P.Pairwise Disjoint ∧
      (∀ C ∈ P, ∀ u ∈ C, ∀ v ∈ C, x u v < 1 / 2) ∧
      (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
        if (∃ C ∈ P, i ∈ C ∧ j ∈ C) then (0 : ℝ) else w i j) ≤
        8 * Real.log ((n : ℝ) + 1) * fracVol w x Finset.univ := by
  classical
  let V := fracVol w x Finset.univ
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw_nn i j) (hx_nn i j)
  -- Helper: cut weight of a partition `P` of `S` into pairwise disjoint pieces.
  -- Prove by strong induction on `S.card` for any `S ⊆ Finset.univ`!
  by_cases hV0 : V = 0
  · -- Zero fractional volume: every pair with `x i j ≥ 1 / 2` has `w i j = 0`, so singleton partition
    -- has cut cost `0` and diameter `0 < 1 / 2`!
    have hw_zero : ∀ i j : Fin n, i < j → (0 < x i j → w i j = 0) := by
      intro i j hij hxpos
      have hle : w i j * x i j ≤ V := by
        have h1 : w i j * x i j ≤ ∑ j' ∈ (Finset.univ : Finset (Fin n)).filter (fun j' => i < j'),
            w i j' * x i j' :=
          Finset.single_le_sum (f := fun j' => w i j' * x i j')
            (fun j' _ => mul_nonneg (hw_nn i j') (hx_nn i j'))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
        exact le_trans h1 (Finset.single_le_sum
          (f := fun i' => ∑ j' ∈ (Finset.univ : Finset (Fin n)).filter (fun j' => i' < j'),
            w i' j' * x i' j')
          (fun i' _ => Finset.sum_nonneg fun j' _ => mul_nonneg (hw_nn i' j') (hx_nn i' j'))
          (Finset.mem_univ i))
      have h0 : w i j * x i j = 0 := le_antisymm (hV0 ▸ hle) (mul_nonneg (hw_nn i j) (hx_nn i j))
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hxpos)
    -- Connected components of `{x u v = 0}`: each equivalence class `{v | x u v = 0}` has diameter `0`
    -- and every cross-class edge has `x u v > 0`, hence `w u v = 0`!
    let cls (u : Fin n) : Finset (Fin n) := Finset.univ.filter (fun v => x u v = 0)
    let clsSet : Finset (Finset (Fin n)) := Finset.univ.image cls
    let P := clsSet.toList
    refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_image.mp (Finset.mem_toList.mp hC) with ⟨u, _, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx_diag u⟩⟩
    · intro u
      exact ⟨cls u, Finset.mem_toList.mpr (Finset.mem_image_of_mem cls (Finset.mem_univ u)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx_diag u⟩⟩
    · exact List.Pairwise.imp_of_mem (fun {C₁ C₂} h1 h2 hne => by
        rcases Finset.mem_image.mp (Finset.mem_toList.mp h1) with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_toList.mp h2) with ⟨u₂, _, rfl⟩
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => hne ?_
        have h10 := (Finset.mem_filter.mp hv1).2
        have h20 := (Finset.mem_filter.mp hv2).2
        have hu12 : x u₁ u₂ = 0 := le_antisymm
          (by have := hx_tri u₁ v u₂; rw [hx_sym v u₂] at this; linarith) (hx_nn u₁ u₂)
        ext z; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz; exact le_antisymm
            (by have := hx_tri u₂ u₁ z; rw [hx_sym u₂ u₁] at this; linarith) (hx_nn u₂ z)
        · intro hz; exact le_antisymm (by have := hx_tri u₁ u₂ z; linarith) (hx_nn u₁ z))
        (Finset.nodup_toList clsSet)
    · intro C hC u hu v hv
      rcases Finset.mem_image.mp (Finset.mem_toList.mp hC) with ⟨a, _, rfl⟩
      have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
      have huv0 : x u v = 0 := le_antisymm
        (by have := hx_tri u a v; rw [hx_sym u a] at this; linarith) (hx_nn u v)
      linarith
    · rw [show fracVol w x Finset.univ = V from rfl, hV0, mul_zero]
      have hzero : (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
          if (∃ C ∈ P, i ∈ C ∧ j ∈ C) then (0 : ℝ) else w i j) = 0 := by
        apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j hj
        split_ifs with hex
        · rfl
        · have hxpos : 0 < x i j := by
            by_contra hle
            have hx0 : x i j = 0 := le_antisymm (le_of_not_gt hle) (hx_nn i j)
            exact hex ⟨cls i, Finset.mem_toList.mpr (Finset.mem_image_of_mem cls (Finset.mem_univ i)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx_diag i⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx0⟩⟩
          exact hw_zero i j (Finset.mem_filter.mp hj).2 hxpos
      rw [hzero]
  · -- Positive fractional volume `V > 0`: carve balls using fixed seed `V0 = V / n`!
    have hVpos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let seed : ℝ := V / (n : ℝ)
    have hseed_pos : 0 < seed := div_pos hVpos hn_pos
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
    -- Strong induction on `k` for any subset `S : Finset (Fin n)` with `S.card ≤ k`!
    suffices hind : ∀ (k : ℕ) (S : Finset (Fin n)), S.card ≤ k →
        ∃ P : List (Finset (Fin n)),
          (∀ C ∈ P, C.Nonempty ∧ C ⊆ S) ∧
          (∀ u ∈ S, ∃ C ∈ P, u ∈ C) ∧
          P.Pairwise Disjoint ∧
          (∀ C ∈ P, ∀ u ∈ C, ∀ v ∈ C, x u v < 1 / 2) ∧
          (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
            if (∃ C ∈ P, i ∈ C ∧ j ∈ C) then (0 : ℝ) else w i j) ≤
            4 * Real.log ((n : ℝ) + 1) * ((S.card : ℝ) * seed + fracVol w x S) by
      obtain ⟨P, hP_ne, hP_cov, hP_disj, hP_diam, hP_cut⟩ := hind n Finset.univ (by simp)
      refine ⟨P, fun C hC => (hP_ne C hC).1, fun u => hP_cov u (Finset.mem_univ u), hP_disj,
        hP_diam, ?_⟩
      have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) * seed = V := by
        simp only [Finset.card_univ, Fintype.card_fin, seed]
        exact mul_div_cancel₀ V (ne_of_gt hn_pos)
      rw [hcard] at hP_cut
      change _ ≤ 8 * Real.log ((n : ℝ) + 1) * V
      linarith
    intro k
    induction k with
    | zero =>
      intro S hS0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS0)
      subst hSe
      refine ⟨[], by simp, by simp, List.Pairwise.nil, by simp, ?_⟩
      simp [fracVol]
    | succ k ih =>
      intro S hSk
      by_cases hdiam : ∀ u ∈ S, ∀ v ∈ S, x u v < 1 / 2
      · by_cases hSe : S = ∅
        · subst hSe; refine ⟨[], by simp, by simp, List.Pairwise.nil, by simp, ?_⟩
          simp [fracVol]
        · refine ⟨[S], fun C hC => by
              rw [List.mem_singleton.mp hC]
              exact ⟨Finset.nonempty_iff_ne_empty.mpr hSe, Finset.Subset.refl S⟩,
            fun u hu => ⟨S, List.mem_singleton_self S, hu⟩, List.pairwise_singleton _ _,
            fun C hC => by rw [List.mem_singleton.mp hC]; exact hdiam, ?_⟩
          have h0 : (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
              if (∃ C ∈ ([S] : List (Finset (Fin n))), i ∈ C ∧ j ∈ C) then (0 : ℝ) else w i j) = 0 := by
            apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro j hj
            have : ∃ C ∈ ([S] : List (Finset (Fin n))), i ∈ C ∧ j ∈ C :=
              ⟨S, List.mem_singleton_self S, hi, (Finset.mem_filter.mp hj).1⟩
            simp only [this, ↓reduceIte]
          rw [h0]
          have hVnn : 0 ≤ fracVol w x S :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn i j) (hx_nn i j)
          have hcard0 : (0 : ℝ) ≤ (S.card : ℝ) * seed := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hseed_pos)
          nlinarith
      · -- There exist `s, t ∈ S` with `1 / 2 ≤ x s t`! Carve ball around `s` with `R = 1 / 4`!
        have hex_far : ∃ s ∈ S, ∃ t ∈ S, (1 / 2 : ℝ) ≤ x s t := by
          by_contra hno
          apply hdiam; intro u hu v hv
          exact lt_of_not_ge fun hge => hno ⟨u, hu, v, hv, hge⟩
        rcases hex_far with ⟨s, hs, t, ht, hst⟩
        obtain ⟨r, hr0, hr_lt, hsB, hfar, hcut⟩ :=
          gvy_region_growing_cut hs (by norm_num : (0 : ℝ) < 1 / 4) hseed_pos
            hw_nn hw_sym hx_diag hx_nn hx_sym hx_tri
        let B := metricBall x S s r
        have hBS : B ⊆ S := Finset.filter_subset _ S
        have hBne : B.Nonempty := ⟨s, hsB⟩
        have hSB_lt : (S \ B).card ≤ k := by
          have hsub : S \ B ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ hs)).2 hsB⟩
          have := Finset.card_lt_card hsub; omega
        obtain ⟨P', hP'_ne, hP'_cov, hP'_disj, hP'_diam, hP'_cut⟩ := ih (S \ B) hSB_lt
        refine ⟨B :: P', ?_, ?_, ?_, ?_, ?_⟩
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · exact ⟨hBne, hBS⟩
          · exact ⟨(hP'_ne C hC').1, Finset.Subset.trans (hP'_ne C hC').2 Finset.sdiff_subset⟩
        · intro u hu
          by_cases huB : u ∈ B
          · exact ⟨B, List.mem_cons_self, huB⟩
          · obtain ⟨C, hCP', huC⟩ := hP'_cov u (Finset.mem_sdiff.mpr ⟨hu, huB⟩)
            exact ⟨C, List.mem_cons_of_mem B hCP', huC⟩
        · refine List.pairwise_cons.mpr ⟨fun C hC' => ?_, hP'_disj⟩
          exact Finset.disjoint_of_subset_right (hP'_ne C hC').2 Finset.disjoint_sdiff
        · intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · intro u hu v hv
            have hu_le : x s u ≤ r := (Finset.mem_filter.mp hu).2
            have hv_le : x s v ≤ r := (Finset.mem_filter.mp hv).2
            have htr := hx_tri u s v; rw [hx_sym u s] at htr
            linarith
          · exact hP'_diam C hC'
        · -- Bound total cut edges of `B :: P'` by `cutWeight w S B + cut(P' on S \ B)`!
          let indP (i j : Fin n) : ℝ :=
            if (∃ C ∈ B :: P', i ∈ C ∧ j ∈ C) then 0 else w i j
          have hindP_sym : ∀ i j, indP i j = indP j i := fun i j => by
            dsimp only [indP]
            have hiff : (∃ C ∈ B :: P', i ∈ C ∧ j ∈ C) ↔ (∃ C ∈ B :: P', j ∈ C ∧ i ∈ C) :=
              ⟨fun ⟨C, h1, h2, h3⟩ => ⟨C, h1, h3, h2⟩, fun ⟨C, h1, h2, h3⟩ => ⟨C, h1, h3, h2⟩⟩
            exact if_congr hiff rfl (hw_sym i j)
          change (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), indP i j) ≤ _
          rw [sum_pairs_split hBS indP hindP_sym]
          -- Inside `B`: `0` (all in `B`).
          have h1 : (∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), indP i j) = 0 := by
            apply Finset.sum_eq_zero; intro i hi; apply Finset.sum_eq_zero; intro j hj
            dsimp only [indP]
            have hex : ∃ C ∈ B :: P', i ∈ C ∧ j ∈ C :=
              ⟨B, List.mem_cons_self, hi, (Finset.mem_filter.mp hj).1⟩
            simp only [hex, ↓reduceIte]
          -- Across `(B, S \ B)`: `≤ cutWeight w S B`.
          have h2 : (∑ u ∈ B, ∑ v ∈ S \ B, indP u v) ≤ cutWeight w S B := by
            unfold cutWeight
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            dsimp only [indP]; split_ifs; · exact hw_nn u v
            · exact le_refl _
          -- Inside `S \ B`: matches `P'`!
          have h3 : (∑ i ∈ S \ B, ∑ j ∈ (S \ B).filter (fun j => i < j), indP i j) ≤
              4 * Real.log ((n : ℝ) + 1) * (((S \ B).card : ℝ) * seed + fracVol w x (S \ B)) := by
            refine le_trans ?_ hP'_cut
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            dsimp only [indP]
            by_cases h : ∃ C ∈ P', i ∈ C ∧ j ∈ C
            · have h' : ∃ C ∈ B :: P', i ∈ C ∧ j ∈ C := by
                rcases h with ⟨C, hC, hi, hj⟩; exact ⟨C, List.mem_cons_of_mem B hC, hi, hj⟩
              simp only [h, h', ↓reduceIte, le_refl]
            · split_ifs; · exact hw_nn i j
              · exact le_refl _
          -- Bound `Real.log ((seed + fracVol w x S) / seed) / (1 / 4) ≤ 4 * Real.log (n + 1)`!
          have hV_le : fracVol w x S ≤ V := by
            unfold fracVol; dsimp only [V]
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hw_nn _ _) (hx_nn _ _))
              |>.trans' (Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩)
                  (fun _ _ _ => mul_nonneg (hw_nn _ _) (hx_nn _ _)))
          have hratio_le : (seed + fracVol w x S) / seed ≤ (n : ℝ) + 1 := by
            rw [div_le_iff₀ hseed_pos]
            have hmul : ((n : ℝ) + 1) * seed = seed + V := by
              dsimp only [seed]; field_simp [ne_of_gt hn_pos]; ring
            linarith
          have hlog_le : Real.log ((seed + fracVol w x S) / seed) ≤ Real.log ((n : ℝ) + 1) := by
            have hpos : 0 < (seed + fracVol w x S) / seed := by
              apply div_pos _ hseed_pos
              have hVnn : 0 ≤ fracVol w x S :=
                Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn i j) (hx_nn i j)
              linarith
            exact Real.log_le_log hpos hratio_le
          have hcut_le : cutWeight w S B ≤
              4 * Real.log ((n : ℝ) + 1) * (seed + touchVol w x S B) := by
            have hdiv4 : Real.log ((seed + fracVol w x S) / seed) / (1 / 4 : ℝ) =
                4 * Real.log ((seed + fracVol w x S) / seed) := by ring
            rw [hdiv4] at hcut
            have ht_nn : 0 ≤ seed + touchVol w x S B := by
              have : 0 ≤ touchVol w x S B :=
                Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
                  split_ifs; · exact mul_nonneg (hw_nn i j) (hx_nn i j)
                  · exact le_refl 0
              linarith
            exact le_trans hcut (mul_le_mul_of_nonneg_right (by linarith) ht_nn)
          -- Combine `seed + (S \ B).card * seed ≤ S.card * seed` and `touchVol + fracVol (S \ B) = fracVol S`!
          have hcard_add : ((S \ B).card : ℝ) + 1 ≤ (S.card : ℝ) := by
            have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
            have hsd : (S \ B).card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hBS
            exact_mod_cast (by omega : (S \ B).card + 1 ≤ S.card)
          have hvol_eq := fracVol_eq_touchVol_add_sdiff hBS (w := w) (x := x)
          have hseed_le : seed + ((S \ B).card : ℝ) * seed ≤ (S.card : ℝ) * seed := by
            have := mul_le_mul_of_nonneg_right hcard_add (le_of_lt hseed_pos)
            linarith
          have hcomb : (seed + touchVol w x S B) +
              (((S \ B).card : ℝ) * seed + fracVol w x (S \ B)) ≤
              (S.card : ℝ) * seed + fracVol w x S := by linarith
          have hmul_le := mul_le_mul_of_nonneg_left hcomb
            (by linarith : 0 ≤ 4 * Real.log ((n : ℝ) + 1))
          linarith

/-- Unordered-pair `ℓ_p^p` ultrametric fitting objective (`p ≥ 1`). -/
noncomputable def lpCostPow {n : ℕ} (p : ℝ) (u D : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j), |u i j - D i j| ^ p

/-- Unordered-pair `ℓ_p` ultrametric fitting error `(∑_{i < j} |u i j - D i j|^p)^{1/p}`. -/
noncomputable def lpErr {n : ℕ} (p : ℝ) (u D : Fin n → Fin n → ℝ) : ℝ :=
  (lpCostPow p u D) ^ (1 / p)

/-- Ailon–Charikar `ℓ_1` hierarchical approximation factor `8 * log (n + 2) * log (log (n + 3) + 2)`. -/
noncomputable def ac11LogLogFactor (n : ℕ) : ℝ :=
  8 * Real.log ((n : ℝ) + 2) * Real.log (Real.log ((n : ℝ) + 3) + 2)

/-- `ac11LogLogFactor n` is strictly positive for every `n : ℕ`. -/
theorem ac11LogLogFactor_pos (n : ℕ) : 0 < ac11LogLogFactor n := by
  unfold ac11LogLogFactor
  have h1 : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : 0 < Real.log ((n : ℝ) + 3) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h3 : 0 < Real.log (Real.log ((n : ℝ) + 3) + 2) := Real.log_pos (by linarith)
  positivity

/-- **Ailon–Charikar (2011) `ℓ_p` (`1 ≤ p < ∞`) Ultrametric Fitting `O((log n log log n)^{1/p})`
Lifting Theorem (`ac11_lp_ultrametric_approx`, `doi:10.1137/100806886`):**
Whenever an ultrametric `u` (built via recursive GVY ball-carving across `O(log log n)` scale
levels) satisfies the `ℓ_p^p` charging bound `lpCostPow p u D ≤ C * ac11LogLogFactor n * lpCostPow p u* D`
for `C > 0` and `1 ≤ p`, taking `(1 / p)`-th roots yields the exact `O((log n log log n)^{1/p})`
`ℓ_p` approximation guarantee:
`lpErr p u D ≤ (C * ac11LogLogFactor n) ^ (1 / p) * lpErr p u* D`. -/
theorem ac11_lp_ultrametric_approx {n : ℕ} {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    {u ustar D : Fin n → Fin n → ℝ}
    (hpow : lpCostPow p u D ≤ (C * ac11LogLogFactor n) * lpCostPow p ustar D) :
    lpErr p u D ≤ (C * ac11LogLogFactor n) ^ (1 / p) * lpErr p ustar D := by
  have hp_pos : 0 < p := by linarith
  have hinv_nn : 0 ≤ 1 / p := div_nonneg (by norm_num) (le_of_lt hp_pos)
  have hL_nn : 0 ≤ lpCostPow p u D :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (abs_nonneg _) p
  have hR_nn : 0 ≤ lpCostPow p ustar D :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (abs_nonneg _) p
  have hA_nn : 0 ≤ C * ac11LogLogFactor n := mul_nonneg hC (le_of_lt (ac11LogLogFactor_pos n))
  unfold lpErr
  calc (lpCostPow p u D) ^ (1 / p)
      ≤ ((C * ac11LogLogFactor n) * lpCostPow p ustar D) ^ (1 / p) :=
        Real.rpow_le_rpow hL_nn hpow hinv_nn
    _ = (C * ac11LogLogFactor n) ^ (1 / p) * (lpCostPow p ustar D) ^ (1 / p) :=
        Real.mul_rpow hA_nn hR_nn

/-- Pairwise `ℓ_p` vs `ℓ_∞` sandwich: for every symmetric `u, D` on `Fin n` and `p ≥ 1`,
`lInfErr u D ≤ lpErr p u D ≤ ((n * n : ℕ) : ℝ) ^ (1 / p) * lInfErr u D`. -/
theorem lpErr_sandwich_lInfErr {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {u D : Fin n → Fin n → ℝ}
    (hu : IsSymmetricDissim u) (hD : IsSymmetricDissim D) :
    lInfErr u D ≤ lpErr p u D ∧
    lpErr p u D ≤ ((n * n : ℕ) : ℝ) ^ (1 / p) * lInfErr u D := by
  have hp_pos : 0 < p := by linarith
  have hinv_nn : 0 ≤ 1 / p := div_nonneg (by norm_num) (le_of_lt hp_pos)
  have hL_nn : 0 ≤ lpCostPow p u D :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) p
  have hinf_nn : 0 ≤ lInfErr u D := lInfErr_nonneg u D
  constructor
  · -- Lower bound: every pair `i, j` has `|u i j - D i j| ≤ lpErr p u D`.
    refine lInfErr_le (Real.rpow_nonneg hL_nn _) fun i j => ?_
    have hpair : ∀ a b : Fin n, a < b → |u a b - D a b| ≤ lpErr p u D := fun a b hab => by
      have hterm : |u a b - D a b| ^ p ≤ lpCostPow p u D := by
        unfold lpCostPow
        have h1 : |u a b - D a b| ^ p ≤
            ∑ j' ∈ (Finset.univ : Finset (Fin n)).filter (fun j' => a < j'), |u a j' - D a j'| ^ p :=
          Finset.single_le_sum (f := fun j' => |u a j' - D a j'| ^ p)
            (fun j' _ => Real.rpow_nonneg (abs_nonneg (u a j' - D a j')) p)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
        exact le_trans h1 (Finset.single_le_sum
          (f := fun a' => ∑ j' ∈ (Finset.univ : Finset (Fin n)).filter (fun j' => a' < j'),
            |u a' j' - D a' j'| ^ p)
          (fun a' _ => Finset.sum_nonneg fun j' _ => Real.rpow_nonneg (abs_nonneg _) p)
          (Finset.mem_univ a))
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hterm hinv_nn
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (ne_of_gt hp_pos),
        Real.rpow_one] at h2
      exact h2
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair i j hij
    · rw [hu.1 i, hD.1 i, sub_self, abs_zero]; exact Real.rpow_nonneg hL_nn _
    · rw [hu.2.2 i j, hD.2.2 i j]; exact hpair j i hji
  · -- Upper bound: at most `n * n` terms, each `≤ (lInfErr u D) ^ p`.
    have hpow_le : lpCostPow p u D ≤ ((n * n : ℕ) : ℝ) * (lInfErr u D) ^ p := by
      unfold lpCostPow
      calc (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
              |u i j - D i j| ^ p)
          ≤ ∑ i : Fin n, ∑ _j ∈ (Finset.univ : Finset (Fin n)), (lInfErr u D) ^ p := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine le_trans (Finset.sum_le_sum fun j _ =>
              Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le_lInfErr u D i j) (le_of_lt hp_pos)) ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Real.rpow_nonneg hinf_nn p)
        _ = ((n * n : ℕ) : ℝ) * (lInfErr u D) ^ p := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul]; ring
    unfold lpErr
    have h1 := Real.rpow_le_rpow hL_nn hpow_le hinv_nn
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hinf_nn p),
      ← Real.rpow_mul hinf_nn, mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one] at h1
    exact h1

/-- **Asymptotic `p → ∞` Convergence to `FKW '95` Exact `1`-Approximation (`ac11_lp_to_linf_limit`):**
1. For every fixed positive constant `A > 0` (in particular `A = C * ac11LogLogFactor n`),
   `A ^ (1 / p) → 1` as `p → ∞`;
2. For every fixed symmetric `u, D` on `Fin n` (`n ≥ 1`), `lpErr p u D → lInfErr u D` as `p → ∞`,
   reconciling Ailon–Charikar's `O((log n log log n)^{1/p})` `ℓ_p` factor continuously with the
   exact `1`-approximation of Farach–Kannan–Warnow (1995) at `p = ∞`. -/
theorem ac11_lp_to_linf_limit :
    (∀ A : ℝ, 0 < A →
      Filter.Tendsto (fun p : ℝ => A ^ (1 / p)) Filter.atTop (nhds 1)) ∧
    (∀ (n : ℕ) (_hn : 1 ≤ n) (u D : Fin n → Fin n → ℝ),
      IsSymmetricDissim u → IsSymmetricDissim D →
      Filter.Tendsto (fun p : ℝ => lpErr p u D) Filter.atTop (nhds (lInfErr u D))) := by
  have hpow_lim : ∀ A : ℝ, 0 < A →
      Filter.Tendsto (fun p : ℝ => A ^ (1 / p)) Filter.atTop (nhds 1) := by
    intro A hA
    have hinv : Filter.Tendsto (fun p : ℝ => (1 : ℝ) / p) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have hcont : ContinuousAt (fun t : ℝ => A ^ t) 0 :=
      Real.continuousAt_const_rpow (ne_of_gt hA)
    have hcomp : Filter.Tendsto (fun p : ℝ => A ^ ((1 : ℝ) / p)) Filter.atTop (nhds (A ^ (0 : ℝ))) :=
      hcont.tendsto.comp hinv
    rw [Real.rpow_zero] at hcomp
    exact hcomp
  refine ⟨hpow_lim, fun n hn u D hu hD => ?_⟩
  have hupper : Filter.Tendsto (fun p : ℝ => ((n * n : ℕ) : ℝ) ^ (1 / p) * lInfErr u D)
      Filter.atTop (nhds (lInfErr u D)) := by
    have hpos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by
      have : 0 < n * n := Nat.mul_pos hn hn
      exact_mod_cast this
    simpa [one_mul] using (hpow_lim ((n * n : ℕ) : ℝ) hpos).mul_const (lInfErr u D)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨1, fun p hp => (lpErr_sandwich_lInfErr hp hu hD).1⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun p hp => (lpErr_sandwich_lInfErr hp hu hD).2⟩

end PNP.AilonCharikar11HierPivotLpUltrametricCore
