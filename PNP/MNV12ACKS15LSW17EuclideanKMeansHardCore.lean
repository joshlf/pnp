/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kanungo04KMeansLocalSearchNineGapCore
import PNP.GJS76ReductionAndBrooksCore
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Euclidean `k`-Means Hardness Core: `ADHP '09`, `MNV '12` Planar Discharge, & `ACKS '15` / `LSW '17`

Establishes all three foundational hardness pillars for Euclidean sum-of-squares (`k`-means)
clustering with full constructive reductions from `3-SAT`:

1. **`Aloise–Deshpande–Hansen–Popat '09` (`Section 1`, `doi:10.1007/s10994-009-5103-0`):**
   Exact reduction `SIMPLE MAX-CUT ≤_p Euclidean 2-Means` in general dimension `d = |E| + 1`
   (`adhp09_simpleMaxCut_to_euclidean2Means_iff`), composing with `GJS '76`
   (`threeSATToMax2SAT_iff`, `max2SATToSimpleMaxCut_iff`) for `3-SAT ≤_p Euclidean 2-Means`.
2. **`Mahajan–Nimbhorkar–Varadarajan '12` (`Section 2`, `doi:10.1016/j.tcs.2010.05.034`) —
   Direct Discharge of `PlanarKMeansWanted.lean`:**
   Matches the exact `RatCode`, `PlanarKMeansInstance`, `EuclideanSpace ℝ (Fin 2)` `point`,
   `WellFormed`, and `PlanarKMeansFeasible` specification of
   `WantedExt/Complexity/NPComplete/PlanarKMeansWanted.lean` from
   https://github.com/facebookresearch/atlas-lean/tree/fa4d5f05 (crediting
   `PaperLib/Computability/Complexity/EuclideanKMeans.lean` from
   https://github.com/google-deepmind/formal-papers/tree/91adefe6 for `NP`-membership and the
   centroid identity):
   - Exact rational certificate verifier `checkPlanarKMeansCert` (`planarKMeans_np_cert_iff`);
   - Multiplicity-`M` cycle-and-clause matching rigidity (`cycleClauseSystem_iff_planarKMeans`);
   - Complete tiled `S = 114` planar embedding of arbitrary `GJS3SAT` via verified `PASS_THROUGH`,
     `TAP_POS`, `TAP_NEG`, `18`-clause `CROSSOVER` (512-state truth-table certified), and
     `TOP_3CLAUSE_CAP` tiles (`mnv12_planarKMeans_wanted_discharge`).
3. **`ACKS '15` / `Lee–Schmidt–Wright '17` (`Section 3`, `doi:10.1016/j.ipl.2016.11.009` and
   SoCG '15 proceedings: https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-34 ):**
   Edge-indicator embedding `x_e = e_u + e_v`, exact cluster cost `2|S| - (1/|S|) ∑ d_S(v)²`,
   concrete `K₃` zero-excess failure guard, tight `P₄` (`2 / 3`) and `C₄` (`1`) witnesses, the
   general triangle-free `Δ ≤ 4` vertex-cover excess bound `cost(S) ≥ (|S| - 1) + (1 / 2)(vc(S) - 1)`,
   `1.0013` gap transfer, and pairwise Johnson–Lindenstrauss `k`-means cost preservation.
-/

set_option autoImplicit false

namespace PNP.MNV12ACKS15LSW17EuclideanKMeansHardCore

open BigOperators
open PNP.Kanungo04KMeansLocalSearchNineGapCore
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76ReducePlanarityCore
open PNP.GJS76ReductionAndBrooksCore

/-! ## Section 1: `Aloise–Deshpande–Hansen–Popat '09` — General-`d` Euclidean `2`-Means `NP`-Hardness -/

/-- Decision predicate `HasEuclidean2Means P R`: there exist `2` centers `c₀, c₁ ∈ ℝ^d` whose total
squared Euclidean `2`-means clustering cost on `P : Fin N → Vec d` is at most `R`. -/
def HasEuclidean2Means {N d : ℕ} (P : Fin N → Vec d) (R : ℝ) : Prop :=
  ∃ c₀ c₁ : Vec d, ∑ i : Fin N, min (sqDist (P i) c₀) (sqDist (P i) c₁) ≤ R

private theorem fin_card_interval (N a b : ℕ) (hab : a ≤ b) (hbN : b ≤ N) :
    (Finset.univ.filter fun i : Fin N => a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [← Finset.card_range (b - a)]
  exact Finset.card_bij (fun (i : Fin N) _ => i.val - a)
    (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
    (fun i₁ hi₁ i₂ hi₂ heq => Fin.ext (by
      have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega))
    (fun k hk => ⟨⟨a + k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hk; omega⟩, by dsimp; omega⟩)
private theorem fin_filter_card_eq_list_filter_length {α : Type} (L : List α) (p : α → Bool) :
    (Finset.univ.filter fun k : Fin L.length => p L[k.val] = true).card = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    let L' := x :: xs
    have hsum : (Finset.univ.filter fun k : Fin L'.length => p L'[k.val] = true).card =
        ∑ k : Fin (xs.length + 1), if p L'[k.val] = true then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; rfl
    have hih : (Finset.univ.filter fun k : Fin xs.length => p xs[k.val] = true).card =
        ∑ k : Fin xs.length, if p xs[k.val] = true then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum, Fin.sum_univ_succ]
    simp only [L', Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [← hih, ih, List.filter_cons]; by_cases hpx : p x = true <;> simp [hpx, Nat.add_comm]

/-- Edge-coordinate scaling factor `A = 2 n + 2` in our `ADHP '09` `SIMPLE MAX-CUT → 2-Means`
reduction. -/
def adhp09Scale (n : ℕ) : ℕ :=
  2 * n + 2

/-- Anchor multiplicity `M` for the `(+1, 0, ..., 0)` and `(-1, 0, ..., 0)` balanced anchor groups
in the `ADHP '09` `SIMPLE MAX-CUT → 2-Means` reduction. -/
def adhp09AnchorCount (n m : ℕ) : ℕ :=
  8 * (adhp09Scale n) ^ 2 * (m + 1) + 4 * n ^ 2 * (m + 1) + 20

/-- The `n + 2 M` Euclidean points in `ℝ^(m + 1)` produced by the `ADHP '09` reduction from
`G : GJSGraph n` (where `m = (orderedEdges G).length`). -/
def adhp09Points {n : ℕ} (G : GJSGraph n) :
    Fin (n + 2 * adhp09AnchorCount n (orderedEdges G).length) →
      Vec ((orderedEdges G).length + 1) :=
  fun i r =>
    let A : ℝ := (adhp09Scale n : ℝ)
    let M : ℕ := adhp09AnchorCount n (orderedEdges G).length
    if hr : r.val = 0 then
      if i.val < n then 0 else if i.val < n + M then 1 else -1
    else if i.val < n then
      let es := orderedEdges G
      let e := es[r.val - 1]'(by dsimp only [es]; omega)
      if i.val = e.1.val then A else if i.val = e.2.val then -A else 0
    else 0

/-- Exact cost threshold `R(G, K)` for the `ADHP '09` `SIMPLE MAX-CUT → 2-Means` reduction. -/
noncomputable def adhp09Threshold {n : ℕ} (G : GJSGraph n) (K : ℕ) : ℝ :=
  let m := (orderedEdges G).length
  let A : ℝ := (adhp09Scale n : ℝ)
  let M : ℝ := (adhp09AnchorCount n m : ℝ)
  (2 * M + 2 * (m : ℝ) * A ^ 2) -
    (((n : ℝ) + 2 * M) / (M ^ 2 + M * (n : ℝ) + (n : ℝ) ^ 2)) * (M ^ 2 + A ^ 2 * (K : ℝ))
private theorem adhp09Points_edge_coord {n : ℕ} (G : GJSGraph n)
    (r : Fin ((orderedEdges G).length + 1)) (hr : r.val ≠ 0) :
    let es := orderedEdges G; let M := adhp09AnchorCount n es.length; let A : ℝ := (adhp09Scale n : ℝ)
    let e := es[r.val - 1]'(by dsimp only [es]; omega)
    let i1 : Fin (n + 2 * M) := ⟨e.1.val, by omega⟩
    let i2 : Fin (n + 2 * M) := ⟨e.2.val, by omega⟩
    i1 ≠ i2 ∧ ∀ i : Fin (n + 2 * M),
      adhp09Points G i r = (if i = i1 then A else 0) + (if i = i2 then -A else 0) := by
  intro es M A e i1 i2
  have he_lt : e.1.val < e.2.val := ((mem_orderedEdges_iff G e.1 e.2).mp (List.getElem_mem (by omega))).1
  have hne : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
  refine ⟨hne, fun i => ?_⟩
  unfold adhp09Points; simp only [hr, ↓reduceDIte]
  change (if i.val < n then if i.val = e.1.val then A else if i.val = e.2.val then -A else 0 else 0) = _
  by_cases h1 : i = i1
  · subst h1; simp [i1, e.1.isLt, hne]
  · by_cases h2 : i = i2
    · subst h2
      have hnv : e.2.val ≠ e.1.val := by omega
      simp [i2, e.2.isLt, hnv, Ne.symm hne]
    · have hv1 : i.val ≠ e.1.val := fun h => h1 (Fin.ext h)
      have hv2 : i.val ≠ e.2.val := fun h => h2 (Fin.ext h)
      by_cases hlt : i.val < n <;> simp [hlt, hv1, hv2, h1, h2]
private theorem adhp09Points_sum_zero {n : ℕ} (G : GJSGraph n)
    (r : Fin ((orderedEdges G).length + 1)) :
    ∑ i : Fin (n + 2 * adhp09AnchorCount n (orderedEdges G).length), adhp09Points G i r = 0 := by
  let M := adhp09AnchorCount n (orderedEdges G).length; by_cases hr : r.val = 0
  · have hpt : ∀ i : Fin (n + 2 * M), adhp09Points G i r =
        (if n ≤ i.val ∧ i.val < n + M then (1 : ℝ) else 0) -
        (if n + M ≤ i.val ∧ i.val < n + 2 * M then (1 : ℝ) else 0) := fun i => by
      unfold adhp09Points; simp only [hr, ↓reduceDIte]
      change (if i.val < n then (0 : ℝ) else if i.val < n + M then 1 else -1) = _
      have hi := i.isLt; by_cases h1 : i.val < n
      · simp [h1, show ¬ (n ≤ i.val) by omega, show ¬ (n + M ≤ i.val) by omega]
      · by_cases h2 : i.val < n + M
        · simp [h1, h2, show n ≤ i.val by omega, show ¬ (n + M ≤ i.val) by omega]
        · simp [h1, h2, show n + M ≤ i.val by omega, hi]
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, fin_card_interval (n + 2 * M) n (n + M) (by omega) (by omega),
      fin_card_interval (n + 2 * M) (n + M) (n + 2 * M) (by omega) (le_refl _),
      show n + M - n = M by omega, show n + 2 * M - (n + M) = M by omega]; simp
  · obtain ⟨_, hpt⟩ := adhp09Points_edge_coord G r hr
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
private theorem adhp09Points_sqNorm_sum {n : ℕ} (G : GJSGraph n) :
    ∑ i : Fin (n + 2 * adhp09AnchorCount n (orderedEdges G).length), sqNorm (adhp09Points G i) =
      2 * (adhp09AnchorCount n (orderedEdges G).length : ℝ) +
        2 * ((orderedEdges G).length : ℝ) * (adhp09Scale n : ℝ) ^ 2 := by
  let es := orderedEdges G; let M := adhp09AnchorCount n es.length; let A : ℝ := (adhp09Scale n : ℝ)
  unfold sqNorm; rw [Finset.sum_comm]; let r0 : Fin (es.length + 1) := ⟨0, Nat.succ_pos _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
  have hr0 : ∑ i : Fin (n + 2 * M), (adhp09Points G i r0) ^ 2 = 2 * (M : ℝ) := by
    have hpt : ∀ i : Fin (n + 2 * M), (adhp09Points G i r0) ^ 2 =
        if n ≤ i.val ∧ i.val < n + 2 * M then (1 : ℝ) else 0 := fun i => by
      unfold adhp09Points; simp only [r0, ↓reduceDIte]
      change (if i.val < n then (0 : ℝ) else if i.val < n + M then 1 else -1) ^ 2 = _
      have hi := i.isLt; by_cases h1 : i.val < n
      · simp [h1, show ¬ (n ≤ i.val) by omega]
      · simp only [h1, show n ≤ i.val by omega, hi, and_self, ↓reduceIte]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.sum_filter, Finset.sum_const,
      fin_card_interval (n + 2 * M) n (n + 2 * M) (by omega) (le_refl _), nsmul_eq_mul,
      show n + 2 * M - n = 2 * M by omega]; push_cast; ring
  have hrest : ∀ r ∈ (Finset.univ : Finset (Fin (es.length + 1))).erase r0,
      ∑ i : Fin (n + 2 * M), (adhp09Points G i r) ^ 2 = 2 * A ^ 2 := fun r hr => by
    have hr0' : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
    obtain ⟨hne, hpt⟩ := adhp09Points_edge_coord G r hr0'; let e := es[r.val - 1]'(by dsimp only [es]; omega)
    let i1 : Fin (n + 2 * M) := ⟨e.1.val, by omega⟩; let i2 : Fin (n + 2 * M) := ⟨e.2.val, by omega⟩
    have hne' : i1 ≠ i2 := hne
    have hsq : ∀ i : Fin (n + 2 * M),
        (adhp09Points G i r) ^ 2 = (if i = i1 then A ^ 2 else 0) + (if i = i2 then A ^ 2 else 0) := fun i => by
      rw [hpt i]; change ((if i = i1 then A else 0) + (if i = i2 then -A else 0)) ^ 2 = _
      by_cases h1 : i = i1
      · subst h1; simp [hne']
      · by_cases h2 : i = i2 <;> [ (subst h2; simp [Ne.symm hne']) ; simp [h1, h2] ]
    rw [Finset.sum_congr rfl fun i _ => hsq i, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
    ring
  rw [hr0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show es.length + 1 - 1 = es.length by omega]
  dsimp only [M, A, es]; ring
private theorem adhp09Points_subset_sqNorm {n : ℕ} (G : GJSGraph n)
    (S : Finset (Fin (n + 2 * adhp09AnchorCount n (orderedEdges G).length))) :
    let M := adhp09AnchorCount n (orderedEdges G).length; let a := (S.filter fun i => n ≤ i.val ∧ i.val < n + M).card
    let b := (S.filter fun i => n + M ≤ i.val).card
    let f : Fin n → Bool := fun v => decide ((⟨v.val, by omega⟩ : Fin (n + 2 * M)) ∈ S)
    sqNorm (fun r => ∑ i ∈ S, adhp09Points G i r) =
      ((a : ℝ) - (b : ℝ)) ^ 2 + (adhp09Scale n : ℝ) ^ 2 * (cutSize G f : ℝ) := by
  intro M a b f; let es := orderedEdges G; let A : ℝ := (adhp09Scale n : ℝ); unfold sqNorm
  let r0 : Fin (es.length + 1) := ⟨0, Nat.succ_pos _⟩; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
  have h0 : (∑ i ∈ S, adhp09Points G i r0) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
    have hpt : ∀ i ∈ S, adhp09Points G i r0 =
        (if n ≤ i.val ∧ i.val < n + M then (1 : ℝ) else 0) - (if n + M ≤ i.val then 1 else 0) := fun i _ => by
      unfold adhp09Points; simp only [r0, ↓reduceDIte]
      change (if i.val < n then (0 : ℝ) else if i.val < n + M then 1 else -1) = _
      by_cases h1 : i.val < n
      · simp [h1, show ¬ (n ≤ i.val) by omega, show ¬ (n + M ≤ i.val) by omega]
      · by_cases h2 : i.val < n + M
        · simp [h1, h2, show n ≤ i.val by omega, show ¬ (n + M ≤ i.val) by omega]
        · simp [h1, h2, show n + M ≤ i.val by omega]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; dsimp only [a, b]; ring
  have hbij : ∑ r ∈ (Finset.univ : Finset (Fin (es.length + 1))).erase r0, (∑ i ∈ S, adhp09Points G i r) ^ 2 =
      ∑ k : Fin es.length, if f es[k.val].1 != f es[k.val].2 then A ^ 2 else 0 := by
    refine Finset.sum_bij (fun r hr => ⟨r.val - 1, by
        have : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h); omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun r₁ hr₁ r₂ hr₂ heq => Fin.ext (by
        have : r₁.val ≠ 0 := fun h => (Finset.mem_erase.mp hr₁).1 (Fin.ext h)
        have : r₂.val ≠ 0 := fun h => (Finset.mem_erase.mp hr₂).1 (Fin.ext h)
        have := congrArg Fin.val heq; dsimp only at this; omega))
      (fun k _ => ⟨⟨k.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; dsimp only [r0] at this; omega, Finset.mem_univ _⟩, Fin.ext (by simp)⟩) ?_
    intro r hr; have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
    obtain ⟨_, hpt⟩ := adhp09Points_edge_coord G r hr0
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    let e := es[r.val - 1]'(by dsimp only [es]; omega)
    change ((if (⟨e.1.val, by omega⟩ : Fin (n + 2 * M)) ∈ S then A else 0) +
        (if (⟨e.2.val, by omega⟩ : Fin (n + 2 * M)) ∈ S then -A else 0)) ^ 2 =
      if f e.1 != f e.2 then A ^ 2 else 0
    dsimp only [f]; by_cases hm1 : (⟨e.1.val, by omega⟩ : Fin (n + 2 * M)) ∈ S <;>
      by_cases hm2 : (⟨e.2.val, by omega⟩ : Fin (n + 2 * M)) ∈ S <;> simp [hm1, hm2]
  rw [h0, hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 2
  exact_mod_cast fin_filter_card_eq_list_filter_length es (fun e => f e.1 != f e.2)
private theorem adhp09_prod_bounds {s t M n : ℝ} (h1 : M ≤ s) (h2 : s ≤ M + n)
    (h3 : s + t = n + 2 * M) :
    M ^ 2 + M * n ≤ s * t ∧ s * t ≤ M ^ 2 + M * n + n ^ 2 := by
  have ht : t = n + 2 * M - s := by linarith
  rw [ht]
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)],
         by nlinarith [sq_nonneg (s - M - n / 2), sq_nonneg n]⟩
private theorem adhp09_misalign_contra {M A m n K c u s t : ℝ}
    (_hA : A = 2 * n + 2) (hM : M = 8 * A ^ 2 * (m + 1) + 4 * n ^ 2 * (m + 1) + 20)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hK : 0 ≤ K) (hc : c ≤ m)
    (hu0 : 0 ≤ u) (huM : u ≤ M - 1) (hsu : u ≤ s) (htu : u ≤ t)
    (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hst : s + t = 2 * M + n)
    (hCross : (M ^ 2 + A ^ 2 * K) * (s * t) ≤ (u ^ 2 + A ^ 2 * c) * (M ^ 2 + M * n + n ^ 2)) :
    False := by
  have hMpos : 20 ≤ M := by
    have h1 : 0 ≤ A ^ 2 * (m + 1) := by positivity
    have h2 : 0 ≤ n ^ 2 * (m + 1) := by positivity
    linarith only [hM, h1, h2]
  have hMgt0 : 0 < M := by linarith only [hMpos]
  have hst0 : s + t - 2 * M - n = 0 := by linarith only [hst]
  have hst_u : u * (2 * M + n - u) ≤ s * t := by
    have h1 := mul_nonneg (by linarith only [hsu] : 0 ≤ s - u) (by linarith only [htu] : 0 ≤ t - u)
    have h2 : s * t - u * (2 * M + n - u) = (s - u) * (t - u) := by linear_combination u * hst0
    linarith only [h1, h2]
  have hst_1 : 2 * M + n - 1 ≤ s * t := by
    have h1 := mul_nonneg (by linarith only [hs1] : 0 ≤ s - 1) (by linarith only [ht1] : 0 ≤ t - 1)
    have h2 : s * t - (2 * M + n - 1) = (s - 1) * (t - 1) := by linear_combination hst0
    linarith only [h1, h2]
  have hLHS : M ^ 2 * (s * t) ≤ (u ^ 2 + A ^ 2 * m) * (M ^ 2 + M * n + n ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right (show M ^ 2 ≤ M ^ 2 + A ^ 2 * K by
      have : 0 ≤ A ^ 2 * K := by positivity
      linarith only [this]) (mul_nonneg (by linarith only [hs1]) (by linarith only [ht1]))
    have h2 := mul_le_mul_of_nonneg_right (show u ^ 2 + A ^ 2 * c ≤ u ^ 2 + A ^ 2 * m by
      have := mul_le_mul_of_nonneg_left hc (sq_nonneg A); linarith only [this])
      (show 0 ≤ M ^ 2 + M * n + n ^ 2 by positivity)
    linarith only [h1, h2, hCross]
  have h4n2 : 4 * n ^ 2 + 20 ≤ M := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith only [hm] : (1 : ℝ) ≤ m + 1) (by positivity : 0 ≤ 4 * n ^ 2)
    have h2 : 0 ≤ 8 * A ^ 2 * (m + 1) := by positivity
    linarith only [hM, h1, h2]
  have hMn_le : n ≤ M / 4 := by
    have h1 : 0 ≤ (2 * n - 1) ^ 2 := sq_nonneg _; linarith only [h1, h4n2]
  have hden : M ^ 2 + M * n + n ^ 2 ≤ 2 * M ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hMn_le (le_of_lt hMgt0)
    have h2 := mul_le_mul hMn_le hMn_le hn (by linarith only [hMpos])
    have hb1 : M * (M / 4) = M ^ 2 / 4 := by ring
    have hb2 : n * n = n ^ 2 := (sq n).symm
    have hb3 : (M / 4) * (M / 4) = M ^ 2 / 16 := by ring
    have hM20 : 0 ≤ M ^ 2 := sq_nonneg M; linarith only [h1, h2, hb1, hb2, hb3, hM20]
  have hAm_le : 8 * A ^ 2 * m + 20 ≤ M := by
    have h1 : 0 ≤ 8 * A ^ 2 := by positivity
    have h2 : 0 ≤ 4 * n ^ 2 * (m + 1) := by positivity
    linarith only [hM, h1, h2]
  by_cases h0 : u < 1
  · have h1 : u ^ 2 ≤ 1 := by
      have ha := mul_le_mul (le_of_lt h0) (le_of_lt h0) hu0 zero_le_one; rw [← sq] at ha; linarith only [ha]
    have h2 := mul_le_mul (by linarith only [h1] : u ^ 2 + A ^ 2 * m ≤ 1 + A ^ 2 * m) hden
      (by positivity) (by positivity)
    have ha := le_trans (mul_le_mul_of_nonneg_left hst_1 (sq_nonneg M)) (le_trans hLHS h2)
    have hb : (1 + A ^ 2 * m) * (2 * M ^ 2) = M ^ 2 * (2 * (1 + A ^ 2 * m)) := by ring
    have h4 := le_of_mul_le_mul_left (show M ^ 2 * (2 * M + n - 1) ≤ M ^ 2 * (2 * (1 + A ^ 2 * m)) by
      linarith only [ha, hb]) (sq_pos_of_pos hMgt0)
    linarith only [h4, hAm_le, hn, hMpos]
  · push Not at h0; by_cases hus : 2 * u ≤ M
    · have hu2 : u ^ 2 ≤ u * M / 2 := by
        have ha := mul_le_mul_of_nonneg_left hus hu0
        have hb : u * (2 * u) = 2 * u ^ 2 := by ring
        linarith only [ha, hb]
      have hst_u2 :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith only [hus, hn] : 3 * M / 2 ≤ 2 * M + n - u) hu0) hst_u
      have ha := mul_le_mul_of_nonneg_left hst_u2 (sq_nonneg M)
      have hb := mul_le_mul (by linarith only [hu2] : u ^ 2 + A ^ 2 * m ≤ u * M / 2 + A ^ 2 * m) hden
        (by positivity) (by positivity)
      have hc' : (u * M / 2 + A ^ 2 * m) * (2 * M ^ 2) = M ^ 2 * (2 * (u * M / 2 + A ^ 2 * m)) := by ring
      have h2 := le_of_mul_le_mul_left (show M ^ 2 * (u * (3 * M / 2)) ≤ M ^ 2 * (2 * (u * M / 2 + A ^ 2 * m)) by
        linarith only [le_trans ha (le_trans hLHS hb), hc']) (sq_pos_of_pos hMgt0)
      have h3 := mul_le_mul_of_nonneg_right h0 (by linarith only [hMpos] : 0 ≤ M / 2)
      linarith only [h2, h3, hAm_le, hMpos]
    · push Not at hus
      have hMn2 := mul_le_mul_of_nonneg_left (by linarith only [h4n2, sq_nonneg n] : n ^ 2 ≤ M) (le_of_lt hMgt0)
      have hgap : M ^ 2 ≤ M ^ 2 * (2 * M + n - u) - u * (M ^ 2 + M * n + n ^ 2) := by
        have hlin : M ^ 2 * (2 * M + n - u) - u * (M ^ 2 + M * n + n ^ 2) =
            2 * M ^ 3 + M ^ 2 * n - u * (2 * M ^ 2 + M * n + n ^ 2) := by ring
        have hsub := mul_le_mul_of_nonneg_right huM (by positivity : 0 ≤ 2 * M ^ 2 + M * n + n ^ 2)
        have hM2_le : (M - 1) * (2 * M ^ 2 + M * n + n ^ 2) =
            2 * M ^ 3 + M ^ 2 * n + M * n ^ 2 - 2 * M ^ 2 - M * n - n ^ 2 := by ring
        have hMn0 : 0 ≤ M * n := by positivity
        have hn20 : 0 ≤ n ^ 2 := sq_nonneg n; have hMsq : M * M = M ^ 2 := (sq M).symm
        linarith only [hlin, hsub, hMn0, hn20, hM2_le, hMn2, hMsq]
      have h1 := mul_le_mul_of_nonneg_left hgap hu0
      have h2 := le_trans (mul_le_mul_of_nonneg_left hst_u (sq_nonneg M)) hLHS
      have h3 : u * M ^ 2 ≤ A ^ 2 * m * (M ^ 2 + M * n + n ^ 2) := by
        have hr1 : u * (M ^ 2 * (2 * M + n - u) - u * (M ^ 2 + M * n + n ^ 2)) =
            M ^ 2 * (u * (2 * M + n - u)) - u ^ 2 * (M ^ 2 + M * n + n ^ 2) := by ring
        have hr2 : (u ^ 2 + A ^ 2 * m) * (M ^ 2 + M * n + n ^ 2) =
            u ^ 2 * (M ^ 2 + M * n + n ^ 2) + A ^ 2 * m * (M ^ 2 + M * n + n ^ 2) := by ring
        linarith only [h1, h2, hr1, hr2]
      have ha := le_trans h3 (mul_le_mul_of_nonneg_left hden (by positivity))
      have hb : A ^ 2 * m * (2 * M ^ 2) = (2 * A ^ 2 * m) * M ^ 2 := by ring
      have h5 := le_of_mul_le_mul_right (show u * M ^ 2 ≤ (2 * A ^ 2 * m) * M ^ 2 by
        linarith only [ha, hb]) (sq_pos_of_pos hMgt0)
      linarith only [h5, hus, hAm_le, hMpos]
private theorem adhp09_cut_contra {M A m n K c s t : ℝ}
    (hA : A = 2 * n + 2) (hM : M = 8 * A ^ 2 * (m + 1) + 4 * n ^ 2 * (m + 1) + 20)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hK0 : 0 ≤ K) (hcK : c + 1 ≤ K) (hKm : K ≤ m)
    (hs1 : M ≤ s) (hs2 : s ≤ M + n) (hst : s + t = n + 2 * M)
    (hCross : (M ^ 2 + A ^ 2 * K) * (s * t) ≤ (M ^ 2 + A ^ 2 * c) * (M ^ 2 + M * n + n ^ 2)) :
    False := by
  have hApos : 2 ≤ A := by linarith
  have hMpos : 20 ≤ M := by
    have : 0 ≤ A ^ 2 * (m + 1) := by positivity
    have : 0 ≤ n ^ 2 * (m + 1) := by positivity
    linarith
  have hst_lb : M ^ 2 + M * n ≤ s * t := (adhp09_prod_bounds hs1 hs2 hst).1
  have hLHS : (M ^ 2 + A ^ 2 * K) * (M ^ 2 + M * n) ≤
      (M ^ 2 + A ^ 2 * (K - 1)) * (M ^ 2 + M * n + n ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hst_lb (by positivity : 0 ≤ M ^ 2 + A ^ 2 * K)
    have h2 := mul_le_mul_of_nonneg_right (show M ^ 2 + A ^ 2 * c ≤ M ^ 2 + A ^ 2 * (K - 1) by
      nlinarith [sq_nonneg A]) (by positivity : 0 ≤ M ^ 2 + M * n + n ^ 2)
    linarith
  have hDiff : (M ^ 2 + A ^ 2 * K) * (M ^ 2 + M * n) -
      (M ^ 2 + A ^ 2 * (K - 1)) * (M ^ 2 + M * n + n ^ 2) =
      (A ^ 2 - n ^ 2) * M ^ 2 + A ^ 2 * M * n - A ^ 2 * (K - 1) * n ^ 2 := by ring
  have hA2 : (3 / 4 : ℝ) * A ^ 2 ≤ A ^ 2 - n ^ 2 := by nlinarith
  have hKbd : 4 * (K - 1) ≤ M := by
    have h1 : 8 * A ^ 2 * (m + 1) ≤ M := by nlinarith [mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ m + 1)]
    have h2 : 4 ≤ A ^ 2 := by nlinarith
    nlinarith
  have hn2 : n ^ 2 < 3 * M := by
    have : 4 * n ^ 2 ≤ 4 * n ^ 2 * (m + 1) := by nlinarith [sq_nonneg n]
    have : 0 ≤ 8 * A ^ 2 * (m + 1) := by positivity
    linarith
  have hP1 : A ^ 2 * (K - 1) * n ^ 2 ≤ A ^ 2 * M * n ^ 2 / 4 := by
    have := mul_le_mul_of_nonneg_right (by linarith : K - 1 ≤ M / 4) (by positivity : 0 ≤ A ^ 2 * n ^ 2); linarith
  have hP2 : A ^ 2 * M * n ^ 2 / 4 < (A ^ 2 - n ^ 2) * M ^ 2 := by
    have h1 : A ^ 2 * M * n ^ 2 / 4 < A ^ 2 * M * (3 * M) / 4 := by
      have : 0 < A ^ 2 * M := by positivity
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg M); linarith
  have hMn0 : 0 ≤ A ^ 2 * M * n := by positivity
  linarith

/-- **Flagship `ADHP '09` `SIMPLE MAX-CUT ≤_p Euclidean 2-Means` Reduction
(`adhp09_simpleMaxCut_to_euclidean2Means_iff`):**
For every `G : GJSGraph n` and target `K ≤ (orderedEdges G).length`, `HasSimpleMaxCut G K` holds
iff `HasEuclidean2Means (adhp09Points G) (adhp09Threshold G K)`
(`Aloise–Deshpande–Hansen–Popat '09`, `doi:10.1007/s10994-009-5103-0`). -/
theorem adhp09_simpleMaxCut_to_euclidean2Means_iff {n : ℕ} (G : GJSGraph n) (K : ℕ)
    (hK : K ≤ (orderedEdges G).length) :
    HasSimpleMaxCut G K ↔ HasEuclidean2Means (adhp09Points G) (adhp09Threshold G K) := by
  let m := (orderedEdges G).length; let M := adhp09AnchorCount n m; let A := adhp09Scale n; let N := n + 2 * M
  have hM_def : M = 8 * A ^ 2 * (m + 1) + 4 * n ^ 2 * (m + 1) + 20 := rfl; have hA_def : A = 2 * n + 2 := rfl
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDen_pos : (0 : ℝ) < (M : ℝ) ^ 2 + (M : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 := by positivity
  have hNcast : (N : ℝ) = (n : ℝ) + 2 * (M : ℝ) := by exact_mod_cast rfl
  constructor
  · rintro ⟨f, hf⟩
    let S : Finset (Fin N) := Finset.univ.filter fun i =>
      if hi : i.val < n then f ⟨i.val, hi⟩ = true else i.val < n + M
    have hS_ne : S.Nonempty := ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp [show n < n + M by omega]⟩⟩
    have hSc_ne : Sᶜ.Nonempty := ⟨⟨n + M, by omega⟩, Finset.mem_compl.mpr fun hm => by
      have h := (Finset.mem_filter.mp hm).2; simp only [show ¬ (n + M < n) by omega, ↓reduceDIte] at h; omega⟩
    refine ⟨clusterCentroid (adhp09Points G) S, clusterCentroid (adhp09Points G) Sᶜ, ?_⟩
    have hle_p : ∑ i : Fin N, min (sqDist (adhp09Points G i) (clusterCentroid (adhp09Points G) S))
          (sqDist (adhp09Points G i) (clusterCentroid (adhp09Points G) Sᶜ)) ≤
        clusterCost (adhp09Points G) S (clusterCentroid (adhp09Points G) S) +
          clusterCost (adhp09Points G) Sᶜ (clusterCentroid (adhp09Points G) Sᶜ) := by
      rw [← Finset.sum_add_sum_compl S]
      exact add_le_add (Finset.sum_le_sum fun _ _ => min_le_left _ _) (Finset.sum_le_sum fun _ _ => min_le_right _ _)
    refine le_trans hle_p ?_
    rw [two_cluster_zero_sum_cost_eq (adhp09Points G) (adhp09Points_sum_zero G) S hS_ne hSc_ne,
      adhp09Points_sqNorm_sum G, adhp09Points_subset_sqNorm G S]
    have ha_eq : (S.filter fun i => n ≤ i.val ∧ i.val < n + M).card = M := by
      have heq : (S.filter fun i => n ≤ i.val ∧ i.val < n + M) =
          Finset.univ.filter (fun i : Fin N => n ≤ i.val ∧ i.val < n + M) := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by simp [show ¬ (i.val < n) by omega, h.2], h⟩⟩
      rw [heq, fin_card_interval N n (n + M) (by omega) (by omega)]; omega
    have hb_eq : (S.filter fun i => n + M ≤ i.val).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; have h2 := (Finset.mem_filter.mp hi).2
      simp only [show ¬ (i.val < n) by omega, ↓reduceDIte] at h1; omega
    have hf_eq : (fun v : Fin n => decide ((⟨v.val, by omega⟩ : Fin N) ∈ S)) = f := by
      funext v; dsimp only [S]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, v.isLt, ↓reduceDIte]
      cases f v <;> rfl
    rw [ha_eq, hb_eq, hf_eq]; have hS_lo : M ≤ S.card := ha_eq ▸ Finset.card_le_card (Finset.filter_subset _ S)
    have hS_hi : S.card ≤ n + M := by
      have hle := Finset.card_le_card (show S ⊆ Finset.univ.filter (fun i : Fin N => 0 ≤ i.val ∧ i.val < n + M) by
        intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩
        have h := (Finset.mem_filter.mp hi).2; by_cases hlt : i.val < n
        · omega
        · simp only [hlt, ↓reduceDIte] at h; exact h)
      rw [fin_card_interval N 0 (n + M) (by omega) (by omega)] at hle; omega
    have hst_nat : S.card + Sᶜ.card = N := by
      have h := Finset.card_add_card_compl S; simp only [Fintype.card_fin] at h; exact h
    have hst_ub : (S.card : ℝ) * (Sᶜ.card : ℝ) ≤ (M : ℝ) ^ 2 + (M : ℝ) * (n : ℝ) + (n : ℝ) ^ 2 :=
      (adhp09_prod_bounds (by exact_mod_cast hS_lo) (by exact_mod_cast (show S.card ≤ M + n by omega))
        (by exact_mod_cast hst_nat)).2
    have hst_pos : (0 : ℝ) < (S.card : ℝ) * (Sᶜ.card : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)) (Nat.cast_pos.mpr (Finset.card_pos.mpr hSc_ne))
    have hcut_r : (K : ℝ) ≤ (cutSize G f : ℝ) := by exact_mod_cast hf
    have hnum_ge : (M : ℝ) ^ 2 + (A : ℝ) ^ 2 * (K : ℝ) ≤
        ((M : ℝ) - (0 : ℝ)) ^ 2 + (A : ℝ) ^ 2 * (cutSize G f : ℝ) := by
      rw [sub_zero]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut_r (sq_nonneg _))
    have hdiv_ge := div_le_div_of_nonneg_left (le_of_lt hNr_pos) hst_pos hst_ub
    have hprod_ge := le_trans (mul_le_mul_of_nonneg_right hdiv_ge (by positivity))
      (mul_le_mul_of_nonneg_left hnum_ge (div_nonneg (le_of_lt hNr_pos) (le_of_lt hst_pos)))
    unfold adhp09Threshold; dsimp only; rw [← hNcast]; simp only [Nat.cast_zero]; exact sub_le_sub_left hprod_ge _
  · rintro ⟨c₀, c₁, hcost⟩
    let S : Finset (Fin N) := Finset.univ.filter fun i =>
      sqDist (adhp09Points G i) c₀ ≤ sqDist (adhp09Points G i) c₁
    have hcent_le : ∀ (T : Finset (Fin N)) (c : Vec (m + 1)),
        clusterCost (adhp09Points G) T (clusterCentroid (adhp09Points G) T) ≤ clusterCost (adhp09Points G) T c := by
      intro T c; rcases T.eq_empty_or_nonempty with rfl | hne
      · simp [clusterCost]
      · exact centroid_minimizes_clusterCost (adhp09Points G) T hne c
    have hcost_ge : clusterCost (adhp09Points G) S (clusterCentroid (adhp09Points G) S) +
        clusterCost (adhp09Points G) Sᶜ (clusterCentroid (adhp09Points G) Sᶜ) ≤ adhp09Threshold G K := by
      have h1 := hcent_le S c₀; have h2 := hcent_le Sᶜ c₁
      have h3 : clusterCost (adhp09Points G) S c₀ + clusterCost (adhp09Points G) Sᶜ c₁ =
          ∑ i : Fin N, min (sqDist (adhp09Points G i) c₀) (sqDist (adhp09Points G i) c₁) := by
        rw [← Finset.sum_add_sum_compl S]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => (min_eq_left (Finset.mem_filter.mp hi).2).symm)
          (Finset.sum_congr rfl fun i hi => ?_)
        have hnot := Finset.mem_compl.mp hi; rw [Finset.mem_filter] at hnot; push Not at hnot
        exact (min_eq_right (le_of_lt (hnot (Finset.mem_univ i)))).symm
      linarith
    have hnot_deg : ∀ T : Finset (Fin N), T = ∅ →
        clusterCost (adhp09Points G) T (clusterCentroid (adhp09Points G) T) +
          clusterCost (adhp09Points G) Tᶜ (clusterCentroid (adhp09Points G) Tᶜ) > adhp09Threshold G K := by
      intro T hTe
      have hcent0 : clusterCentroid (adhp09Points G) Finset.univ = fun _ => 0 := by
        funext r; unfold clusterCentroid; rw [adhp09Points_sum_zero G r, zero_div]
      have htot : clusterCost (adhp09Points G) Finset.univ (fun _ => 0) = 2 * (M : ℝ) + 2 * (m : ℝ) * (A : ℝ) ^ 2 := by
        rw [← adhp09Points_sqNorm_sum G]; unfold clusterCost sqDist sqNorm
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hTe, Finset.compl_empty, hcent0, htot]
      have h0 : clusterCost (adhp09Points G) ∅ (clusterCentroid (adhp09Points G) ∅) = 0 := by unfold clusterCost; simp
      unfold adhp09Threshold
      have hpos : 0 < (((n : ℝ) + 2 * (M : ℝ)) / ((M : ℝ) ^ 2 + (M : ℝ) * (n : ℝ) + (n : ℝ) ^ 2)) *
          ((M : ℝ) ^ 2 + (A : ℝ) ^ 2 * (K : ℝ)) := by positivity
      linarith
    have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by linarith [hnot_deg S h]
    have hSc_ne : Sᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
      have hbad := hnot_deg Sᶜ h; rw [compl_compl] at hbad; linarith
    rw [two_cluster_zero_sum_cost_eq (adhp09Points G) (adhp09Points_sum_zero G) S hS_ne hSc_ne,
      adhp09Points_sqNorm_sum G, adhp09Points_subset_sqNorm G S] at hcost_ge
    set a := (S.filter fun i => n ≤ i.val ∧ i.val < n + M).card; set b := (S.filter fun i => n + M ≤ i.val).card
    set f : Fin n → Bool := fun v => decide ((⟨v.val, by omega⟩ : Fin N) ∈ S)
    unfold adhp09Threshold at hcost_ge; dsimp only at hcost_ge; rw [← hNcast] at hcost_ge
    have hst_pos : (0 : ℝ) < (S.card : ℝ) * (Sᶜ.card : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)) (Nat.cast_pos.mpr (Finset.card_pos.mpr hSc_ne))
    have hCross : ((M : ℝ) ^ 2 + (A : ℝ) ^ 2 * (K : ℝ)) * ((S.card : ℝ) * (Sᶜ.card : ℝ)) ≤
        (((a : ℝ) - (b : ℝ)) ^ 2 + (A : ℝ) ^ 2 * (cutSize G f : ℝ)) *
          ((M : ℝ) ^ 2 + (M : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) := by
      have hrat : ((M : ℝ) ^ 2 + (A : ℝ) ^ 2 * (K : ℝ)) / ((M : ℝ) ^ 2 + (M : ℝ) * (n : ℝ) + (n : ℝ) ^ 2) ≤
          (((a : ℝ) - (b : ℝ)) ^ 2 + (A : ℝ) ^ 2 * (cutSize G f : ℝ)) / ((S.card : ℝ) * (Sᶜ.card : ℝ)) := by
        apply le_of_mul_le_mul_left _ hNr_pos
        simpa only [mul_div_assoc', div_mul_eq_mul_div] using (show ((N : ℝ) / ((M : ℝ) ^ 2 + (M : ℝ) * (n : ℝ) +
            (n : ℝ) ^ 2)) * ((M : ℝ) ^ 2 + (A : ℝ) ^ 2 * (K : ℝ)) ≤ ((N : ℝ) / ((S.card : ℝ) * (Sᶜ.card : ℝ))) *
            (((a : ℝ) - (b : ℝ)) ^ 2 + (A : ℝ) ^ 2 * (cutSize G f : ℝ)) by linarith)
      linarith [(div_le_div_iff₀ hDen_pos hst_pos).mp hrat]
    have ha_le : a ≤ M := by
      have h := Finset.card_le_card (Finset.filter_subset_filter
        (fun i : Fin N => n ≤ i.val ∧ i.val < n + M) (Finset.subset_univ S))
      rw [fin_card_interval N n (n + M) (by omega) (by omega)] at h; omega
    have hb_le : b ≤ M := by
      have h := Finset.card_le_card (show S.filter (fun i => n + M ≤ i.val) ⊆
          Finset.univ.filter (fun i : Fin N => n + M ≤ i.val ∧ i.val < n + 2 * M) from
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, i.isLt⟩)
      rw [fin_card_interval N (n + M) (n + 2 * M) (by omega) (le_refl _)] at h; omega
    have hS_decomp : a + b ≤ S.card ∧ S.card ≤ a + b + n := by
      let S_v := S.filter fun i => i.val < n; let S_p := S.filter fun i => n ≤ i.val ∧ i.val < n + M
      let S_m := S.filter fun i => n + M ≤ i.val
      have hd1 : Disjoint S_p S_m := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd2 : Disjoint (S_p ∪ S_m) S_v := Finset.disjoint_left.mpr fun i h1 h2 => by
        have hv := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hp | hm <;> [ (have := (Finset.mem_filter.mp hp).2; omega) ;
          (have := (Finset.mem_filter.mp hm).2; omega) ]
      have hu : (S_p ∪ S_m) ∪ S_v = S := by
        ext i; simp only [S_p, S_m, S_v, Finset.mem_union, Finset.mem_filter]
        refine ⟨by rintro ((h | h) | h) <;> exact h.1, fun hi => ?_⟩
        by_cases h1 : i.val < n
        · exact Or.inr ⟨hi, h1⟩
        · by_cases h2 : i.val < n + M <;>
          [ exact Or.inl (Or.inl ⟨hi, by omega⟩) ; exact Or.inl (Or.inr ⟨hi, by omega⟩) ]
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hc
      change a + b + S_v.card = S.card at hc
      have hSv_le : S_v.card ≤ n := by
        have h := Finset.card_le_card (show S_v ⊆ Finset.univ.filter (fun i : Fin N => 0 ≤ i.val ∧ i.val < n) from
          fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, (Finset.mem_filter.mp hi).2⟩)
        rw [fin_card_interval N 0 n (by omega) (by omega)] at h; omega
      omega
    have hst_nat : S.card + Sᶜ.card = N := by
      have h := Finset.card_add_card_compl S; simp only [Fintype.card_fin] at h; exact h
    have hcut_r : (cutSize G f : ℝ) ≤ (m : ℝ) := by exact_mod_cast (List.length_filter_le _ _ : cutSize G f ≤ m)
    have hA_r : (A : ℝ) = 2 * (n : ℝ) + 2 := by exact_mod_cast hA_def
    have hM_r : (M : ℝ) = 8 * (A : ℝ) ^ 2 * ((m : ℝ) + 1) + 4 * (n : ℝ) ^ 2 * ((m : ℝ) + 1) + 20 := by
      exact_mod_cast hM_def
    have hn_r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; have hm_r : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hAlign : (a = M ∧ b = 0) ∨ (a = 0 ∧ b = M) := by
      by_contra hMis; let u : ℕ := if b ≤ a then a - b else b - a
      have hu_le : u ≤ M - 1 := by dsimp only [u]; split_ifs <;> omega
      have hu_sq : ((a : ℝ) - (b : ℝ)) ^ 2 = (u : ℝ) ^ 2 := by
        dsimp only [u]; split_ifs with hba
        · rw [Nat.cast_sub hba]
        · rw [Nat.cast_sub (by omega : a ≤ b)]; ring
      rw [hu_sq] at hCross
      have hu_r : (u : ℝ) ≤ (M : ℝ) - 1 := by
        have h1 : ((u + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega); push_cast at h1; linarith
      exact adhp09_misalign_contra hA_r hM_r hn_r hm_r (Nat.cast_nonneg K) hcut_r (Nat.cast_nonneg u) hu_r
        (by exact_mod_cast (show u ≤ S.card by dsimp [u]; split_ifs <;> omega))
        (by exact_mod_cast (show u ≤ Sᶜ.card by dsimp [u]; split_ifs <;> omega))
        (by exact_mod_cast Finset.card_pos.mpr hS_ne) (by exact_mod_cast Finset.card_pos.mpr hSc_ne)
        (by exact_mod_cast (show S.card + Sᶜ.card = 2 * M + n by omega)) hCross
    refine ⟨f, ?_⟩; by_contra hlt
    have hsq_M : ((a : ℝ) - (b : ℝ)) ^ 2 = (M : ℝ) ^ 2 := by rcases hAlign with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
    rw [hsq_M] at hCross; have hab_eq : a + b = M := by rcases hAlign with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    exact adhp09_cut_contra hA_r hM_r hn_r hm_r (Nat.cast_nonneg K)
      (by exact_mod_cast (show cutSize G f + 1 ≤ K by omega)) (by exact_mod_cast hK)
      (by exact_mod_cast (show M ≤ S.card by omega)) (by exact_mod_cast (show S.card ≤ M + n by omega))
      (by exact_mod_cast hst_nat) hCross

/-- **End-to-End `3-SAT ≤_p Euclidean 2-Means` Reduction (`adhp09_threeSAT_to_euclidean2Means_iff`):**
Composes `threeSATToMax2SAT_iff`, `max2SATToSimpleMaxCut_iff`, and
`adhp09_simpleMaxCut_to_euclidean2Means_iff` for every `φ : GJS3SAT n`. -/
theorem adhp09_threeSAT_to_euclidean2Means_iff {n : ℕ} (φ : GJS3SAT n) :
    let ψ := threeSATToMax2SAT φ; let G := max2SATToSimpleMaxCut ψ; let K := max2SATToCutTarget ψ (7 * φ.length)
    IsSat3SAT φ ↔ HasEuclidean2Means (adhp09Points G) (adhp09Threshold G K) := by
  intro ψ G K
  have hK_le : K ≤ (orderedEdges G).length := by
    have hsn := max2SATCutEdges_sorted_nodup ψ
    have hord_eq : (orderedEdges G).length = (max2SATCutEdges ψ).length := by
      rw [← List.toFinset_card_of_nodup (orderedEdges_nodup G), ← List.toFinset_card_of_nodup hsn.2]
      congr 1; ext ⟨u, v⟩; simp only [List.mem_toFinset, mem_orderedEdges_iff]; constructor
      · rintro ⟨hlt, hadj⟩; unfold G max2SATToSimpleMaxCut graphFromEdges at hadj
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_map,
          Bool.or_eq_true, beq_iff_eq] at hadj
        rcases hadj.2 with ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hx : x = u := Fin.ext h1; have hy : y = v := Fin.ext h2; subst hx; subst hy; exact hxy
        · have := hsn.1 (x, y) hxy; omega
      · intro hmem; refine ⟨hsn.1 (u, v) hmem, ?_⟩
        unfold G max2SATToSimpleMaxCut graphFromEdges; have hne : u.val ≠ v.val := Nat.ne_of_lt (hsn.1 (u, v) hmem)
        simp only [ne_eq, hne, not_false_eq_true, decide_true, Bool.true_and, List.any_eq_true,
          List.mem_map, Bool.or_eq_true]
        exact ⟨(u.val, v.val), ⟨(u, v), hmem, rfl⟩, Or.inl (by simp)⟩
    have hflat : ∀ {α β : Type} (L : List α) (g : α → List β) (c : ℕ),
        (∀ x ∈ L, (g x).length = c) → (L.flatMap g).length = L.length * c := by
      intro α β L g c hc; induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, hc x List.mem_cons_self,
          ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)), List.length_cons]; ring
    rw [hord_eq]; unfold max2SATCutEdges; rw [List.length_append]
    have h1 : ((List.finRange (n + φ.length + 1)).flatMap (cutBicliqueEdges ψ)).length =
        (n + φ.length + 1) * (max2SATCutBlock ψ) ^ 2 := by
      rw [hflat _ _ ((max2SATCutBlock ψ) ^ 2) (fun idx _ => by
        unfold cutBicliqueEdges
        rw [hflat _ _ (max2SATCutBlock ψ) (fun _ _ => by simp), List.length_finRange]; ring),
        List.length_finRange]
    have h2 : ((List.finRange ψ.length).flatMap (cutClauseEdges ψ)).length = 5 * ψ.length := by
      rw [hflat _ _ 5 (fun _ _ => rfl), List.length_finRange]; ring
    have hψ_len : ψ.length = 10 * φ.length := threeSATToMax2SAT_length φ
    dsimp only [K]; unfold max2SATToCutTarget; rw [h1, h2]; omega
  exact (threeSATToMax2SAT_iff φ).trans
    ((max2SATToSimpleMaxCut_iff ψ (7 * φ.length)).trans
      (adhp09_simpleMaxCut_to_euclidean2Means_iff G K hK_le))

/-! ## Section 2: `MNV '12` Planar Euclidean `k`-Means `NP`-Completeness & `PlanarKMeansWanted.lean` Discharge -/

/-! ### 2.1 Exact `PlanarKMeansWanted.lean` Specification & `NP` Certificate Verifier -/

/-- Rational number encoding `(pos, neg, denom)` matching `PlanarKMeansWanted.lean` verbatim. -/
abbrev RatCode := (ℕ × ℕ) × ℕ

/-- Rational value `((pos : ℤ) - (neg : ℤ)) / (denom : ℚ)` of a `RatCode`. -/
def RatCode.val (q : RatCode) : ℚ :=
  ((q.1.1 : ℤ) - (q.1.2 : ℤ) : ℤ) / (q.2 : ℚ)

/-- Canonical `RatCode` encoding an integer `z : ℤ` with denominator `1`. -/
def intRatCode (z : ℤ) : RatCode :=
  if 0 ≤ z then ((z.toNat, 0), 1) else ((0, (-z).toNat), 1)

/-- `intRatCode z` evaluates to `(z : ℚ)` and has denominator `1`. -/
theorem intRatCode_val_and_den (z : ℤ) :
    (intRatCode z).val = (z : ℚ) ∧ (intRatCode z).2 = 1 := by
  unfold intRatCode RatCode.val
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.cast_one, div_one]
    exact ⟨by rw [Int.toNat_of_nonneg hz], trivial⟩
  · simp only [hz, ↓reduceIte, Nat.cast_zero, zero_sub, Nat.cast_one, div_one]
    exact ⟨by rw [Int.toNat_of_nonneg (by omega), neg_neg], trivial⟩

/-- Canonical `RatCode × RatCode` encoding of an integer lattice point `p : ℤ × ℤ`. -/
def intPt (p : ℤ × ℤ) : RatCode × RatCode :=
  (intRatCode p.1, intRatCode p.2)

/-- Planar `k`-means decision instance `(points, k, R)` matching `PlanarKMeansWanted.lean`
verbatim. -/
abbrev PlanarKMeansInstance := List (RatCode × RatCode) × ℕ × RatCode

/-- Planar point embedding `planarPoint p : EuclideanSpace ℝ (Fin 2)` matching
`PlanarKMeansWanted.lean`'s `point` verbatim. -/
noncomputable def planarPoint (p : RatCode × RatCode) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1.val : ℝ), (p.2.val : ℝ)]

/-- Well-formedness of a `PlanarKMeansInstance` matching `PlanarKMeansWanted.lean` verbatim. -/
def PlanarKMeansWellFormed (i : PlanarKMeansInstance) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ 1 ≤ i.2.1 ∧ 0 < i.2.2.2

/-- Feasibility predicate `PlanarKMeansFeasible` matching `PlanarKMeansWanted.lean` verbatim. -/
def PlanarKMeansFeasible (i : PlanarKMeansInstance) : Prop :=
  ∃ c : Fin i.2.1 → EuclideanSpace ℝ (Fin 2),
    (i.1.map fun p => ⨅ j, dist (planarPoint p) (c j) ^ 2).sum ≤ (i.2.2.val : ℝ)

/-- Exact squared Euclidean distance formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarPoint_dist_sq (p : RatCode × RatCode) (c : EuclideanSpace ℝ (Fin 2)) :
    dist (planarPoint p) c ^ 2 = ((p.1.val : ℝ) - c 0) ^ 2 + ((p.2.val : ℝ) - c 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; unfold planarPoint; simp only [Real.dist_eq, sq_abs]; rfl

/-- Exact rational centroid sum-of-squared-errors of cluster `j`. -/
def planarClusterCostQ (pts : List (RatCode × RatCode)) (assign : List ℕ) (j : ℕ) : ℚ :=
  let C := ((pts.zip assign).filter (fun pa => pa.2 == j)).map Prod.fst
  if C.length = 0 then 0
  else
    let sx := (C.map fun p => p.1.val).sum
    let sy := (C.map fun p => p.2.val).sum
    let s2 := (C.map fun p => p.1.val ^ 2 + p.2.val ^ 2).sum
    s2 - (sx ^ 2 + sy ^ 2) / (C.length : ℚ)

/-- Computable polynomial-time `NP` certificate verifier for `PlanarKMeansInstance`. -/
def checkPlanarKMeansCert (i : PlanarKMeansInstance) (assign : List ℕ) : Bool :=
  i.1.all (fun p => decide (0 < p.1.2 ∧ 0 < p.2.2)) &&
    decide (1 ≤ i.2.1 ∧ 0 < i.2.2.2) &&
    decide (assign.length = i.1.length) &&
    assign.all (fun a => decide (a < i.2.1)) &&
    decide (((List.range i.2.1).map (planarClusterCostQ i.1 assign)).sum ≤ i.2.2.val)
private theorem list_rat_sum_cast (L : List ℚ) :
    (L.sum : ℝ) = (L.map fun q : ℚ => (q : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]
private theorem planar_list_sse_expand (C : List (RatCode × RatCode)) (c : EuclideanSpace ℝ (Fin 2)) :
    (C.map fun p => dist (planarPoint p) c ^ 2).sum =
      (((C.map fun p => p.1.val ^ 2 + p.2.val ^ 2).sum : ℚ) : ℝ) -
        2 * c 0 * (((C.map fun p => p.1.val).sum : ℚ) : ℝ) -
        2 * c 1 * (((C.map fun p => p.2.val).sum : ℚ) : ℝ) +
        (C.length : ℝ) * (c 0 ^ 2 + c 1 ^ 2) := by
  induction C with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_pow]
    rw [planarPoint_dist_sq, ih]; ring
private theorem planar_list_centroid_props (C : List (RatCode × RatCode)) (hC : C.length ≠ 0) :
    let sx : ℝ := ((C.map fun p => p.1.val).sum : ℚ)
    let sy : ℝ := ((C.map fun p => p.2.val).sum : ℚ)
    let μ : EuclideanSpace ℝ (Fin 2) := !₂[sx / (C.length : ℝ), sy / (C.length : ℝ)]
    (C.map fun p => dist (planarPoint p) μ ^ 2).sum =
      (((C.map fun p => p.1.val ^ 2 + p.2.val ^ 2).sum -
        ((C.map fun p => p.1.val).sum ^ 2 + (C.map fun p => p.2.val).sum ^ 2) /
          (C.length : ℚ) : ℚ) : ℝ) ∧
    ∀ c : EuclideanSpace ℝ (Fin 2),
      (C.map fun p => dist (planarPoint p) μ ^ 2).sum ≤
        (C.map fun p => dist (planarPoint p) c ^ 2).sum := by
  intro sx sy μ; have hne : (C.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC; have hμ0 : μ 0 = sx / (C.length : ℝ) := rfl
  have hμ1 : μ 1 = sy / (C.length : ℝ) := rfl; constructor
  · rw [planar_list_sse_expand C μ, hμ0, hμ1, Rat.cast_sub, Rat.cast_div, Rat.cast_add,
      Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast]
    dsimp only [sx, sy]; field_simp [hne]; ring
  · intro c; rw [planar_list_sse_expand C μ, planar_list_sse_expand C c, hμ0, hμ1]
    have hnn : 0 ≤ (C.length : ℝ) *
        ((c 0 - sx / (C.length : ℝ)) ^ 2 + (c 1 - sy / (C.length : ℝ)) ^ 2) := by positivity
    have hdiff :
        ((((C.map fun p => p.1.val ^ 2 + p.2.val ^ 2).sum : ℚ) : ℝ) -
          2 * c 0 * sx - 2 * c 1 * sy + (C.length : ℝ) * (c 0 ^ 2 + c 1 ^ 2)) -
        ((((C.map fun p => p.1.val ^ 2 + p.2.val ^ 2).sum : ℚ) : ℝ) -
          2 * (sx / (C.length : ℝ)) * sx - 2 * (sy / (C.length : ℝ)) * sy +
          (C.length : ℝ) * ((sx / (C.length : ℝ)) ^ 2 + (sy / (C.length : ℝ)) ^ 2)) =
        (C.length : ℝ) *
          ((c 0 - sx / (C.length : ℝ)) ^ 2 + (c 1 - sy / (C.length : ℝ)) ^ 2) := by
      field_simp [hne]; ring
    dsimp only [sx, sy] at hdiff hnn ⊢; linarith
private theorem list_sum_partition_range {α : Type*} (L : List (α × ℕ)) (f : (α × ℕ) → ℝ) :
    ∀ k : ℕ, (∀ p ∈ L, p.2 < k) →
      ((List.range k).map fun j => ((L.filter fun p => p.2 == j).map f).sum).sum =
        (L.map f).sum := by
  intro k hlt
  induction L with
  | nil =>
    simp only [List.filter_nil, List.map_nil, List.sum_nil]
    clear hlt; induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih (fun p hp => hlt p (List.mem_cons_of_mem _ hp))]
    have hsplit : ∀ (R : List ℕ), R.Nodup →
        (R.map fun j => (((x :: xs).filter fun p => p.2 == j).map f).sum).sum =
        (if x.2 ∈ R then f x else 0) +
          (R.map fun j => ((xs.filter fun p => p.2 == j).map f).sum).sum := by
      intro R hnd; induction R with
      | nil => simp
      | cons j js ihR =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihR hnd.2]
        by_cases hxj : x.2 = j
        · subst hxj; simp [hnd.1]; ring
        · simp [beq_false_of_ne hxj, hxj]; ring
    rw [hsplit (List.range k) List.nodup_range]; simp [List.mem_range.mpr (hlt x List.mem_cons_self)]
private theorem planarClusterCostQ_map_eq (pts : List (RatCode × RatCode)) (assign : List ℕ)
    (k j : ℕ) (hjlt : j < k) (c : Fin k → EuclideanSpace ℝ (Fin 2)) :
    (((pts.zip assign).filter fun pa => pa.2 == j).map fun pa =>
      if h : pa.2 < k then dist (planarPoint pa.1) (c ⟨pa.2, h⟩) ^ 2 else 0) =
    (((pts.zip assign).filter fun pa => pa.2 == j).map Prod.fst).map
      fun p => dist (planarPoint p) (c ⟨j, hjlt⟩) ^ 2 := by
  rw [List.map_map]; refine List.map_congr_left fun pa hpa => ?_
  have hpa_eq : pa.2 = j := beq_iff_eq.mp (List.mem_filter.mp hpa).2
  have hpalt : pa.2 < k := by omega
  simp only [hpalt, ↓reduceDIte, Function.comp]; congr 3; exact Fin.ext hpa_eq

/-- **`PLANAR k-MEANS ∈ NP` Certificate Equivalence (`planarKMeans_np_cert_iff`):**
Discharges Spec 1 of `PlanarKMeansWanted.lean` (`facebookresearch/atlas-lean@fa4d5f05`). -/
theorem planarKMeans_np_cert_iff (i : PlanarKMeansInstance) :
    (PlanarKMeansWellFormed i ∧ PlanarKMeansFeasible i) ↔
      ∃ assign : List ℕ, assign.length = i.1.length ∧ checkPlanarKMeansCert i assign = true := by
  constructor
  · rintro ⟨hwf, ⟨c, hcost⟩⟩; have hk_pos : 0 < i.2.1 := hwf.2.1; have : Nonempty (Fin i.2.1) := ⟨⟨0, hk_pos⟩⟩
    have hex : ∀ p : RatCode × RatCode, ∃ j : Fin i.2.1,
        dist (planarPoint p) (c j) ^ 2 = ⨅ l : Fin i.2.1, dist (planarPoint p) (c l) ^ 2 := fun p => by
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
        (fun l : Fin i.2.1 => dist (planarPoint p) (c l) ^ 2) ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      exact ⟨j, le_antisymm (le_ciInf fun l => hj l (Finset.mem_univ l)) (ciInf_le (Set.finite_range _).bddBelow j)⟩
    let bestJ (p : RatCode × RatCode) : Fin i.2.1 := Classical.choose (hex p)
    let assign : List ℕ := i.1.map fun p => (bestJ p).val
    refine ⟨assign, List.length_map .., ?_⟩
    unfold checkPlanarKMeansCert; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hwf.1, ⟨hwf.2.1, hwf.2.2⟩⟩, List.length_map ..⟩, fun a ha => by
      rcases List.mem_map.mp ha with ⟨p, _, rfl⟩; exact (bestJ p).isLt⟩, ?_⟩
    have hzip_eq : i.1.zip assign = i.1.map fun p => (p, (bestJ p).val) := by
      dsimp only [assign]; generalize i.1 = L; induction L with | nil => rfl | cons x xs ih => simp [ih]
    have hzip_lt : ∀ pa ∈ i.1.zip assign, pa.2 < i.2.1 := fun pa hpa => by
      rw [hzip_eq] at hpa; rcases List.mem_map.mp hpa with ⟨p, _, rfl⟩; exact (bestJ p).isLt
    have hml : ∀ (L : List ℕ) (f g : ℕ → ℝ), (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hfg; induction L with
      | nil => simp
      | cons x xs ih => exact add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
    have hQ_le : ((((List.range i.2.1).map (planarClusterCostQ i.1 assign)).sum : ℚ) : ℝ) ≤ (i.2.2.val : ℝ) := by
      rw [list_rat_sum_cast, List.map_map]
      have hsum_le : ((List.range i.2.1).map fun j => ((planarClusterCostQ i.1 assign j : ℚ) : ℝ)).sum ≤
          ((List.range i.2.1).map fun j => (((i.1.zip assign).filter fun pa => pa.2 == j).map fun pa =>
            if h : pa.2 < i.2.1 then dist (planarPoint pa.1) (c ⟨pa.2, h⟩) ^ 2 else 0).sum).sum := by
        refine hml (List.range i.2.1) _ _ fun j hj => ?_
        have hjlt := List.mem_range.mp hj; rw [planarClusterCostQ_map_eq i.1 assign i.2.1 j hjlt c]
        unfold planarClusterCostQ; set C := ((i.1.zip assign).filter fun pa => pa.2 == j).map Prod.fst
        by_cases hC0 : C.length = 0
        · simp [List.eq_nil_of_length_eq_zero hC0]
        · simp only [hC0, ↓reduceIte]; have hp := planar_list_centroid_props C hC0
          rw [← hp.1]; exact hp.2 (c ⟨j, hjlt⟩)
      rw [list_sum_partition_range (i.1.zip assign) _ i.2.1 hzip_lt] at hsum_le
      have hzip_sum : ((i.1.zip assign).map fun pa =>
            if h : pa.2 < i.2.1 then dist (planarPoint pa.1) (c ⟨pa.2, h⟩) ^ 2 else 0).sum =
          (i.1.map fun p => ⨅ l, dist (planarPoint p) (c l) ^ 2).sum := by
        rw [hzip_eq, List.map_map]; congr 1; refine List.map_congr_left fun p _ => ?_
        dsimp only [Function.comp]; simp only [(bestJ p).isLt, ↓reduceDIte, Fin.eta]
        exact Classical.choose_spec (hex p)
      change ((List.range i.2.1).map fun j => ((planarClusterCostQ i.1 assign j : ℚ) : ℝ)).sum ≤ (i.2.2.val : ℝ)
      linarith
    exact_mod_cast hQ_le
  · rintro ⟨assign, hlen, hchk⟩; unfold checkPlanarKMeansCert at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hden, ⟨hk1, hRden⟩⟩, _⟩, hlt_k⟩, hle_R⟩
    have : Nonempty (Fin i.2.1) := ⟨⟨0, hk1⟩⟩; refine ⟨⟨hden, hk1, hRden⟩, ?_⟩
    let c : Fin i.2.1 → EuclideanSpace ℝ (Fin 2) := fun j =>
      let C := ((i.1.zip assign).filter fun pa => pa.2 == j.val).map Prod.fst
      if C.length = 0 then !₂[0, 0]
      else !₂[(((C.map fun p => p.1.val).sum : ℚ) : ℝ) / (C.length : ℝ),
              (((C.map fun p => p.2.val).sum : ℚ) : ℝ) / (C.length : ℝ)]
    refine ⟨c, ?_⟩
    have hzip_lt : ∀ pa ∈ i.1.zip assign, pa.2 < i.2.1 := fun pa hpa => hlt_k pa.2 (List.of_mem_zip hpa).2
    have hgo : ∀ (ps : List (RatCode × RatCode)) (as : List ℕ), as.length = ps.length → (∀ a ∈ as, a < i.2.1) →
        (ps.map fun p => ⨅ j, dist (planarPoint p) (c j) ^ 2).sum ≤
        ((ps.zip as).map fun pa => if h : pa.2 < i.2.1 then dist (planarPoint pa.1) (c ⟨pa.2, h⟩) ^ 2 else 0).sum := by
      intro ps; induction ps with
      | nil => intro as hl _; cases as <;> simp at hl ⊢
      | cons p ps ih =>
        intro as hl ha; cases as with
        | nil => simp at hl
        | cons a as =>
          simp only [List.length_cons, Nat.succ.injEq] at hl; have ha0 := ha a List.mem_cons_self
          simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ha0, ↓reduceDIte]
          exact add_le_add (ciInf_le (Set.finite_range fun j => dist (planarPoint p) (c j) ^ 2).bddBelow ⟨a, ha0⟩)
            (ih as hl fun b hb => ha b (List.mem_cons_of_mem _ hb))
    have hinf_le := hgo i.1 assign hlen hlt_k
    rw [← list_sum_partition_range (i.1.zip assign) _ i.2.1 hzip_lt] at hinf_le
    have hpart_eq : ((List.range i.2.1).map fun j => (((i.1.zip assign).filter fun pa => pa.2 == j).map fun pa =>
            if h : pa.2 < i.2.1 then dist (planarPoint pa.1) (c ⟨pa.2, h⟩) ^ 2 else 0).sum).sum =
        ((((List.range i.2.1).map (planarClusterCostQ i.1 assign)).sum : ℚ) : ℝ) := by
      rw [list_rat_sum_cast, List.map_map]; congr 1; refine List.map_congr_left fun j hj => ?_
      have hjlt := List.mem_range.mp hj; rw [planarClusterCostQ_map_eq i.1 assign i.2.1 j hjlt c]
      dsimp only [Function.comp]; unfold planarClusterCostQ
      set C := ((i.1.zip assign).filter fun pa => pa.2 == j).map Prod.fst
      by_cases hC0 : C.length = 0
      · simp [List.eq_nil_of_length_eq_zero hC0]
      · simp only [hC0, ↓reduceIte]
        have hc_eq : c ⟨j, hjlt⟩ = !₂[(((C.map fun p => p.1.val).sum : ℚ) : ℝ) / (C.length : ℝ),
            (((C.map fun p => p.2.val).sum : ℚ) : ℝ) / (C.length : ℝ)] := by
          change (if C.length = 0 then !₂[0, 0] else !₂[(((C.map fun p => p.1.val).sum : ℚ) : ℝ) / (C.length : ℝ),
            (((C.map fun p => p.2.val).sum : ℚ) : ℝ) / (C.length : ℝ)]) = _
          simp only [hC0, ↓reduceIte]
        rw [hc_eq]; exact (planar_list_centroid_props C hC0).1
    have hR_real : ((((List.range i.2.1).map (planarClusterCostQ i.1 assign)).sum : ℚ) : ℝ) ≤ (i.2.2.val : ℝ) := by
      exact_mod_cast hle_R
    linarith

/-! ### 2.2 Multiplicity-`M` Cycle-and-Clause Rigidity Engine (`CycleClauseSystem`) -/

/-- A planar cycle-and-clause incidence system: pairwise separated `GridLoop`s (`sqDistZ ≥ 8`
between distinct loops) and clause points at `sqDist4x = 196` (`d² = 49`) to active literal
midpoints and `≥ 212` (`d² ≥ 53`) to all non-matching midpoints. -/
structure CycleClauseSystem where
  -- List of variable / wire / gadget loops.
  loops : List GridLoop
  -- Nonempty loop family (ensuring `k = N ≥ 3 ≥ 1`).
  loops_nonempty : 0 < loops.length
  -- Distinct loops are pairwise separated by squared distance at least `8`.
  inter_sep : ∀ ℓ₁ ℓ₂ : Fin loops.length, ℓ₁ ≠ ℓ₂ →
    ∀ p ∈ loops[ℓ₁.val].pts, ∀ q ∈ loops[ℓ₂.val].pts, 8 ≤ sqDistZ p q
  -- List of integer clause points.
  clauses : List (ℤ × ℤ)
  -- Satisfying `(loop, parity)` literals associated with each clause point.
  clauseLits : Fin clauses.length → List (Fin loops.length × Bool)
  -- Every satisfying literal `(ℓ, par)` has a matching-parity edge on loop `ℓ` at `sqDist4x = 196`.
  clause_hit : ∀ (c : Fin clauses.length) (lp : Fin loops.length × Bool), lp ∈ clauseLits c →
    ∃ i : Fin loops[lp.1.val].pts.length,
      decide (i.val % 2 = 1) = lp.2 ∧
      sqDist4x clauses[c.val] loops[lp.1.val].pts[i.val] (loops[lp.1.val].nextPt i) = 196
  -- Every loop edge midpoint has `sqDist4x ≥ 196`, and `≥ 212` when not a literal of `c`.
  clause_miss : ∀ (c : Fin clauses.length) (ℓ : Fin loops.length)
      (i : Fin loops[ℓ.val].pts.length),
    let d4 := sqDist4x clauses[c.val] loops[ℓ.val].pts[i.val] (loops[ℓ.val].nextPt i)
    196 ≤ d4 ∧ ((ℓ, decide (i.val % 2 = 1)) ∉ clauseLits c → 212 ≤ d4)

/-- Total number of cluster centers `N = ∑_ℓ |L_ℓ| / 2` for a `CycleClauseSystem`. -/
def CycleClauseSystem.numClusters (S : CycleClauseSystem) : ℕ :=
  (S.loops.map fun L => L.pts.length / 2).sum

/-- Multiplicity `M = 7 C² + 50 C + 10` of every loop vertex in `S.toPlanarKMeans`. -/
def CycleClauseSystem.mult (S : CycleClauseSystem) : ℕ :=
  7 * S.clauses.length ^ 2 + 50 * S.clauses.length + 10

/-- Satisfiability of a `CycleClauseSystem`: Boolean matching parity assignment `b` satisfying
every clause. -/
def CycleClauseSystem.IsSat (S : CycleClauseSystem) : Prop :=
  ∃ b : Fin S.loops.length → Bool,
    ∀ c : Fin S.clauses.length, ∃ lp ∈ S.clauseLits c, b lp.1 = lp.2

/-- Translates a `CycleClauseSystem` into a `PlanarKMeansInstance` with multiplicity `M = S.mult`,
`k = S.numClusters`, and threshold `R = 2 * M * N + 49 * C`. -/
def CycleClauseSystem.toPlanarKMeans (S : CycleClauseSystem) : PlanarKMeansInstance :=
  let M := S.mult; let N := S.numClusters; let C := S.clauses.length
  let heavyPts := S.loops.flatMap fun L => L.pts.flatMap fun p => List.replicate M (intPt p)
  (heavyPts ++ S.clauses.map intPt, N, intRatCode (2 * (M : ℤ) * (N : ℤ) + 49 * (C : ℤ)))
private theorem cycleClause_numClusters_pos (S : CycleClauseSystem) : 1 ≤ S.numClusters := by
  unfold CycleClauseSystem.numClusters
  cases hL : S.loops with
  | nil => have := S.loops_nonempty; rw [hL] at this; simp at this
  | cons L Ls => simp only [List.map_cons, List.sum_cons]; have := L.len_ge_six; omega
private theorem cycleClause_two_mul_numClusters (S : CycleClauseSystem) :
    2 * S.numClusters = (S.loops.map fun L => L.pts.length).sum := by
  unfold CycleClauseSystem.numClusters; generalize S.loops = Ls
  induction Ls with
  | nil => simp
  | cons L Ls ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]; have := L.len_even; omega
private theorem even_cycle_matching_parity {k : ℕ} (hk : 3 ≤ k)
    (partner : Fin (2 * k) → Fin (2 * k)) (hInv : ∀ i, partner (partner i) = i)
    (hAdj : ∀ i : Fin (2 * k),
      (i.val + 1) % (2 * k) = (partner i).val ∨ ((partner i).val + 1) % (2 * k) = i.val) :
    (∃ b : Bool, ∀ i : Fin (2 * k), ∃ e : Fin (2 * k), decide (e.val % 2 = 1) = b ∧
      ({i, partner i} : Finset (Fin (2 * k))) =
        {e, ⟨(e.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩}) := by
  have hStep : ∀ a b : Fin (2 * k), (a.val + 1) % (2 * k) = b.val →
      b.val = a.val + 1 ∨ (a.val = 2 * k - 1 ∧ b.val = 0) := fun a b h => by
    by_cases hw : a.val + 1 = 2 * k
    · rw [hw, Nat.mod_self] at h; exact Or.inr ⟨by omega, h.symm⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at h; exact Or.inl h.symm
  have hFwd : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hm2 : m + 1 < 2 * k) →
      (partner ⟨m - 1, by omega⟩).val ≠ m → partner ⟨m, by omega⟩ = ⟨m + 1, hm2⟩ := by
    intro m hm1 hm2 hne
    rcases hAdj ⟨m, by omega⟩ with hf | hb
    · rcases hStep _ _ hf with h | ⟨h1, _⟩
      · exact Fin.ext (by dsimp only at h ⊢; omega)
      · dsimp only at h1; omega
    · exfalso
      have hp : partner ⟨m, by omega⟩ = ⟨m - 1, by omega⟩ := by
        rcases hStep _ _ hb with h | ⟨_, h2⟩
        · exact Fin.ext (by dsimp only at h ⊢; omega)
        · dsimp only at h2; omega
      have hc := congrArg (fun x => (partner x).val) hp
      rw [hInv] at hc; exact hne hc.symm
  rcases hAdj ⟨0, by omega⟩ with h01 | h0last
  · have h01v : (partner ⟨0, by omega⟩).val = 1 := by
      dsimp only at h01; rw [Nat.mod_eq_of_lt (by omega)] at h01; exact h01.symm
    have hEv : ∀ t : ℕ, (ht : 2 * t + 1 < 2 * k) → partner ⟨2 * t, by omega⟩ = ⟨2 * t + 1, ht⟩ := by
      intro t; induction t with
      | zero => intro _; exact Fin.ext h01v
      | succ t ih =>
        intro ht; have hpinv : partner ⟨2 * t + 1, by omega⟩ = ⟨2 * t, by omega⟩ := by rw [← ih (by omega), hInv]
        exact hFwd (2 * (t + 1)) (by omega) ht (by
          have : (⟨2 * (t + 1) - 1, by omega⟩ : Fin (2 * k)) = ⟨2 * t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, hpinv]; dsimp; omega)
    refine ⟨false, fun i => ?_⟩
    by_cases hm : i.val % 2 = 0
    · have hp := hEv (i.val / 2) (by omega)
      rw [show (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * k)) = i from Fin.ext (by dsimp; omega)] at hp
      have hnx : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * k)) =
          ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      exact ⟨i, by simp [show i.val % 2 ≠ 1 by omega], by rw [hp, hnx]⟩
    · have hpinv : partner ⟨2 * (i.val / 2) + 1, by omega⟩ = ⟨2 * (i.val / 2), by omega⟩ := by
        rw [← hEv (i.val / 2) (by omega), hInv]
      rw [show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * k)) = i from Fin.ext (by dsimp; omega)] at hpinv
      let e : Fin (2 * k) := ⟨2 * (i.val / 2), by omega⟩
      have hnx : (⟨(e.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i :=
        Fin.ext (by dsimp [e]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      exact ⟨e, by simp [e], by rw [hpinv, hnx, Finset.pair_comm]⟩
  · have h0eq : partner ⟨0, by omega⟩ = ⟨2 * k - 1, by omega⟩ := Fin.ext (by
      rcases hStep _ _ h0last with h | ⟨h1, _⟩ <;> [ (dsimp only at h; omega) ; exact h1 ])
    have hOdd : ∀ t : ℕ, (ht : 2 * t + 2 < 2 * k) → partner ⟨2 * t + 1, by omega⟩ = ⟨2 * t + 2, ht⟩ := by
      intro t; induction t with
      | zero => intro ht; exact hFwd 1 (by omega) ht (by rw [h0eq]; dsimp; omega)
      | succ t ih =>
        intro ht; have hpinv : partner ⟨2 * t + 2, by omega⟩ = ⟨2 * t + 1, by omega⟩ := by rw [← ih (by omega), hInv]
        exact hFwd (2 * (t + 1) + 1) (by omega) ht (by
          have : (⟨2 * (t + 1) + 1 - 1, by omega⟩ : Fin (2 * k)) = ⟨2 * t + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, hpinv]; dsimp; omega)
    refine ⟨true, fun i => ?_⟩
    by_cases h0 : i.val = 0
    · let e : Fin (2 * k) := ⟨2 * k - 1, by omega⟩; have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hnx : (⟨(e.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i :=
        Fin.ext (by dsimp [e]; rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]; omega)
      exact ⟨e, by simp [e, show (2 * k - 1) % 2 = 1 by omega], by rw [hi0, h0eq, ← hi0, hnx, Finset.pair_comm]⟩
    · by_cases hlast : i.val = 2 * k - 1
      · have hpi : partner i = ⟨0, by omega⟩ := by
          have hi : i = ⟨2 * k - 1, by omega⟩ := Fin.ext hlast; rw [hi, ← h0eq, hInv]
        have hnx : (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [show i.val + 1 = 2 * k by omega, Nat.mod_self])
        exact ⟨i, by simp [show i.val % 2 = 1 by omega], by rw [hpi, hnx]⟩
      · by_cases hm : i.val % 2 = 1
        · have hp := hOdd (i.val / 2) (by omega)
          rw [show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * k)) = i from Fin.ext (by dsimp; omega)] at hp
          have hnx : (⟨2 * (i.val / 2) + 2, by omega⟩ : Fin (2 * k)) =
              ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          exact ⟨i, by simp [hm], by rw [hp, hnx]⟩
        · have hpinv : partner ⟨2 * (i.val / 2 - 1) + 2, by omega⟩ = ⟨2 * (i.val / 2 - 1) + 1, by omega⟩ := by
            rw [← hOdd (i.val / 2 - 1) (by omega), hInv]
          rw [show (⟨2 * (i.val / 2 - 1) + 2, by omega⟩ : Fin (2 * k)) = i from Fin.ext (by dsimp; omega)] at hpinv
          let e : Fin (2 * k) := ⟨2 * (i.val / 2 - 1) + 1, by omega⟩
          have hnx : (⟨(e.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = i :=
            Fin.ext (by dsimp [e]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          exact ⟨e, by simp [e, show (2 * (i.val / 2 - 1) + 1) % 2 = 1 by omega],
            by rw [hpinv, hnx, Finset.pair_comm]⟩
private theorem pair_shift_cauchy_bound (α a₁ a₂ b₁ b₂ : ℝ) (hα : 0 < α) :
    (α / (α + 1)) * ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) ≤
      α * (a₁ ^ 2 + a₂ ^ 2) + (b₁ ^ 2 + b₂ ^ 2) := by
  have hden : 0 < α + 1 := by linarith
  have hdiff : (α * (a₁ ^ 2 + a₂ ^ 2) + (b₁ ^ 2 + b₂ ^ 2)) * (α + 1) -
      α * ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) = (α * a₁ + b₁) ^ 2 + (α * a₂ + b₂) ^ 2 := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith [sq_nonneg (α * a₁ + b₁), sq_nonneg (α * a₂ + b₂)]
private theorem planar_mid_dist_le {x1 y1 x2 y2 : ℝ} (h : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = 4) :
    (x1 - (x1 + x2) / 2) ^ 2 + (y1 - (y1 + y2) / 2) ^ 2 ≤ 1 ∧
    (x2 - (x1 + x2) / 2) ^ 2 + (y2 - (y1 + y2) / 2) ^ 2 ≤ 1 :=
  ⟨by linarith [show (x1 - (x1 + x2) / 2) ^ 2 + (y1 - (y1 + y2) / 2) ^ 2 =
      ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) / 4 by ring],
   by linarith [show (x2 - (x1 + x2) / 2) ^ 2 + (y2 - (y1 + y2) / 2) ^ 2 =
      ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) / 4 by ring]⟩
private theorem planar_clause_dist_le {qx qy x1 y1 x2 y2 : ℝ}
    (h : (2 * qx - x1 - x2) ^ 2 + (2 * qy - y1 - y2) ^ 2 = 196) :
    (qx - (x1 + x2) / 2) ^ 2 + (qy - (y1 + y2) / 2) ^ 2 ≤ 49 := by
  linarith [show (qx - (x1 + x2) / 2) ^ 2 + (qy - (y1 + y2) / 2) ^ 2 =
      ((2 * qx - x1 - x2) ^ 2 + (2 * qy - y1 - y2) ^ 2) / 4 by ring]
private theorem cycleClause_distInt (p : ℤ × ℤ) (c : EuclideanSpace ℝ (Fin 2)) :
    dist (planarPoint (intPt p)) c ^ 2 = ((p.1 : ℝ) - c 0) ^ 2 + ((p.2 : ℝ) - c 1) ^ 2 := by
  rw [planarPoint_dist_sq]; dsimp only [intPt]
  rw [(intRatCode_val_and_den p.1).1, (intRatCode_val_and_den p.2).1]; simp
private theorem cycleClause_V_card (S : CycleClauseSystem) :
    Fintype.card (Σ ℓ : Fin S.loops.length, Fin S.loops[ℓ.val].pts.length) = 2 * S.numClusters := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  have hgo : ∀ Ls : List GridLoop, ∑ ℓ : Fin Ls.length, Ls[ℓ.val].pts.length = (Ls.map fun L => L.pts.length).sum := by
    intro Ls; induction Ls with
    | nil => simp
    | cons L Ls ih =>
      let Ls' := L :: Ls
      have hs : (∑ ℓ : Fin Ls'.length, Ls'[ℓ.val].pts.length) =
          ∑ ℓ : Fin (Ls.length + 1), Ls'[ℓ.val].pts.length := rfl
      rw [hs, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
      simp only [Ls', Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
  rw [hgo S.loops, cycleClause_two_mul_numClusters S]
private theorem cycleClause_heavy_sum (S : CycleClauseSystem) (f : (RatCode × RatCode) → ℝ) :
    ((S.loops.flatMap fun L => L.pts.flatMap fun p => List.replicate S.mult (intPt p)).map f).sum =
      (S.mult : ℝ) * ∑ v : (Σ ℓ : Fin S.loops.length, Fin S.loops[ℓ.val].pts.length),
        f (intPt S.loops[v.1.val].pts[v.2.val]) := by
  have hpts : ∀ ps : List (ℤ × ℤ),
      ((ps.flatMap fun p => List.replicate S.mult (intPt p)).map f).sum =
        (S.mult : ℝ) * ∑ i : Fin ps.length, f (intPt ps[i.val]) := by
    intro ps; induction ps with
    | nil => simp
    | cons p ps ih =>
      let ps' := p :: ps
      have hs : (∑ i : Fin ps'.length, f (intPt ps'[i.val])) =
          ∑ i : Fin (ps.length + 1), f (intPt ps'[i.val]) := rfl
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, ih, hs, Fin.sum_univ_succ]
      simp only [ps', Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, mul_add]
  have hls : ∀ Ls : List GridLoop,
      ((Ls.flatMap fun L => L.pts.flatMap fun p => List.replicate S.mult (intPt p)).map f).sum =
        (S.mult : ℝ) * ∑ ℓ : Fin Ls.length, ∑ i : Fin Ls[ℓ.val].pts.length, f (intPt Ls[ℓ.val].pts[i.val]) := by
    intro Ls; induction Ls with
    | nil => simp
    | cons L Ls ih =>
      let Ls' := L :: Ls
      have hs : (∑ ℓ : Fin Ls'.length, ∑ i : Fin Ls'[ℓ.val].pts.length, f (intPt Ls'[ℓ.val].pts[i.val])) =
          ∑ ℓ : Fin (Ls.length + 1), ∑ i : Fin Ls'[ℓ.val].pts.length, f (intPt Ls'[ℓ.val].pts[i.val]) := rfl
      rw [List.flatMap_cons, List.map_append, List.sum_append, hpts L.pts, ih, hs, Fin.sum_univ_succ]
      simp only [Ls', Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, mul_add]; rfl
  rw [hls S.loops, Fintype.sum_sigma]
private theorem cycleClause_clause_sum (S : CycleClauseSystem) (f : (RatCode × RatCode) → ℝ) :
    ((S.clauses.map intPt).map f).sum = ∑ c : Fin S.clauses.length, f (intPt S.clauses[c.val]) := by
  have hgo : ∀ cs : List (ℤ × ℤ), ((cs.map intPt).map f).sum = ∑ c : Fin cs.length, f (intPt cs[c.val]) := by
    intro cs; induction cs with
    | nil => simp
    | cons q qs ih =>
      let cs' := q :: qs
      have hs : (∑ c : Fin cs'.length, f (intPt cs'[c.val])) =
          ∑ c : Fin (qs.length + 1), f (intPt cs'[c.val]) := rfl
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, hs, Fin.sum_univ_succ]
      simp only [cs', Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  exact hgo S.clauses
private theorem cycleClauseSystem_complete (S : CycleClauseSystem) :
    S.IsSat → PlanarKMeansFeasible S.toPlanarKMeans := by
  classical
  let M := S.mult; let N := S.numClusters; let C := S.clauses.length
  let V := Σ ℓ : Fin S.loops.length, Fin S.loops[ℓ.val].pts.length
  let posZ (v : V) : ℤ × ℤ := S.loops[v.1.val].pts[v.2.val]
  have hR_val : (((S.toPlanarKMeans).2.2.val : ℚ) : ℝ) = 2 * (M : ℝ) * (N : ℝ) + 49 * (C : ℝ) := by
    dsimp only [CycleClauseSystem.toPlanarKMeans]; rw [(intRatCode_val_and_den _).1]; push_cast; ring
  rintro ⟨b, hb⟩
  let edgeMidIdx (L : GridLoop) (idx : Fin L.pts.length) : EuclideanSpace ℝ (Fin 2) :=
    let p1 := L.pts[idx.val]; let p2 := L.nextPt idx
    !₂[(((p1.1 : ℝ) + (p2.1 : ℝ)) / 2), (((p1.2 : ℝ) + (p2.2 : ℝ)) / 2)]
  let edgeMid (L : GridLoop) (par : Bool) (t : Fin (L.pts.length / 2)) : EuclideanSpace ℝ (Fin 2) :=
    edgeMidIdx L ⟨if par then 2 * t.val + 1 else 2 * t.val, by have := L.len_even; split_ifs <;> omega⟩
  let centerList : List (EuclideanSpace ℝ (Fin 2)) :=
    (List.finRange S.loops.length).flatMap fun (ℓ : Fin S.loops.length) =>
      (List.finRange (S.loops[ℓ.val].pts.length / 2)).map fun t => edgeMid S.loops[ℓ.val] (b ℓ) t
  have hclen : centerList.length = N := by
    have hfm : ∀ {α β : Type} (xs : List α) (g : α → List β),
        (xs.flatMap g).length = (xs.map fun x => (g x).length).sum := by
      intro α β xs g; induction xs with
      | nil => simp
      | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
    dsimp only [centerList, N]; rw [hfm]; unfold CycleClauseSystem.numClusters; congr 1
    apply List.ext_getElem <;> simp
  let centers : Fin N → EuclideanSpace ℝ (Fin 2) := fun j => centerList[j.val]'(by omega)
  have hMemC : ∀ (ℓ : Fin S.loops.length) (t : Fin (S.loops[ℓ.val].pts.length / 2)),
      ∃ j : Fin N, centers j = edgeMid S.loops[ℓ.val] (b ℓ) t := fun ℓ t => by
    have hmem : edgeMid S.loops[ℓ.val] (b ℓ) t ∈ centerList :=
      List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange _, List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
    exact ⟨⟨idx, by omega⟩, heq⟩
  refine ⟨centers, ?_⟩; rw [hR_val]; dsimp only [CycleClauseSystem.toPlanarKMeans]
  rw [List.map_append, List.sum_append, cycleClause_heavy_sum S, cycleClause_clause_sum S]
  have hEachH : ∀ v : V, (⨅ j : Fin N, dist (planarPoint (intPt (posZ v))) (centers j) ^ 2) ≤ 1 := by
    intro ⟨ℓ, i⟩; let L := S.loops[ℓ.val]; have h6 : 6 ≤ L.pts.length := L.len_ge_six
    have hev : L.pts.length % 2 = 0 := L.len_even; have hilt : i.val < L.pts.length := i.isLt
    let idx : ℕ := if b ℓ then (if i.val = 0 then L.pts.length - 1 else if i.val % 2 = 1 then i.val else i.val - 1)
      else (if i.val % 2 = 0 then i.val else i.val - 1)
    let t : Fin (L.pts.length / 2) := ⟨idx / 2, by dsimp [idx]; split_ifs <;> omega⟩
    obtain ⟨j, hj⟩ := hMemC ℓ t; refine le_trans (ciInf_le (Set.finite_range _).bddBelow j) ?_
    rw [hj, cycleClause_distInt]
    let idxF : Fin L.pts.length := ⟨idx, by dsimp [idx]; split_ifs <;> omega⟩
    have hmid_eq : edgeMid L (b ℓ) t = edgeMidIdx L idxF :=
      congrArg (edgeMidIdx L) (Fin.ext (by dsimp [t, idx, idxF]; cases b ℓ <;> split_ifs <;> omega))
    change ((L.pts[i.val].1 : ℝ) - (edgeMid L (b ℓ) t) 0) ^ 2 +
      ((L.pts[i.val].2 : ℝ) - (edgeMid L (b ℓ) t) 1) ^ 2 ≤ 1
    rw [hmid_eq]; dsimp only [edgeMidIdx]
    have hne : idxF ≠ ⟨(idxF.val + 1) % L.pts.length, Nat.mod_lt _ (by omega)⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases hw : idxF.val + 1 = L.pts.length
      · rw [hw, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hadj := L.adj_sqDist idxF ⟨(idxF.val + 1) % L.pts.length, Nat.mod_lt _ (by omega)⟩
    simp only [hne, ↓reduceIte, true_or] at hadj
    have hsq4 : ((L.pts[idxF.val].1 : ℝ) - ((L.nextPt idxF).1 : ℝ)) ^ 2 +
        ((L.pts[idxF.val].2 : ℝ) - ((L.nextPt idxF).2 : ℝ)) ^ 2 = 4 := by
      unfold GridLoop.nextPt; unfold sqDistZ at hadj; exact_mod_cast hadj
    have hcase : i.val = idxF.val ∨ i.val = (idxF.val + 1) % L.pts.length := by
      dsimp only [idxF, idx]; cases b ℓ
      · by_cases h0 : i.val % 2 = 0
        · left; simp [h0]
        · right; simp only [Bool.false_eq_true, ↓reduceIte, h0]
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hilt]
      · by_cases h0 : i.val = 0
        · right; simp [h0, show L.pts.length - 1 + 1 = L.pts.length by omega]
        · by_cases h1 : i.val % 2 = 1
          · left; simp [h0, h1]
          · right; simp only [↓reduceIte, h0, h1]; rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hilt]
    rcases hcase with h1 | h2
    · simp only [h1]; exact (planar_mid_dist_le hsq4).1
    · rw [show L.pts[i.val] = L.nextPt idxF by unfold GridLoop.nextPt; simp [h2]]; exact (planar_mid_dist_le hsq4).2
  have hEachC : ∀ c : Fin C, (⨅ j : Fin N, dist (planarPoint (intPt S.clauses[c.val])) (centers j) ^ 2) ≤ 49 := by
    intro c; obtain ⟨⟨ℓ, par⟩, hlp_mem, hpar_eq⟩ := hb c; obtain ⟨i, hi_par, hsq4x⟩ := S.clause_hit c (ℓ, par) hlp_mem
    have hev : S.loops[ℓ.val].pts.length % 2 = 0 := S.loops[ℓ.val].len_even
    have hilt : i.val < S.loops[ℓ.val].pts.length := i.isLt
    let t : Fin (S.loops[ℓ.val].pts.length / 2) := ⟨i.val / 2, by omega⟩
    obtain ⟨j, hj⟩ := hMemC ℓ t; refine le_trans (ciInf_le (Set.finite_range _).bddBelow j) ?_
    rw [hj, cycleClause_distInt]
    have hfin_eq : (⟨if b ℓ then 2 * t.val + 1 else 2 * t.val, by split_ifs <;> omega⟩ :
        Fin S.loops[ℓ.val].pts.length) = i := Fin.ext (by
      dsimp only [t]; dsimp only at hpar_eq hi_par; rw [hpar_eq, ← hi_par]
      by_cases hm : i.val % 2 = 1
      · simp only [hm, decide_true, ↓reduceIte]; omega
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega)
    unfold edgeMid
    rw [congrArg (edgeMidIdx S.loops[ℓ.val]) hfin_eq]
    have hsq_r : (2 * (S.clauses[c.val].1 : ℝ) - (S.loops[ℓ.val].pts[i.val].1 : ℝ) -
        ((S.loops[ℓ.val].nextPt i).1 : ℝ)) ^ 2 + (2 * (S.clauses[c.val].2 : ℝ) -
        (S.loops[ℓ.val].pts[i.val].2 : ℝ) - ((S.loops[ℓ.val].nextPt i).2 : ℝ)) ^ 2 = 196 := by
      unfold sqDist4x at hsq4x; exact_mod_cast hsq4x
    exact planar_clause_dist_le hsq_r
  have hH : (M : ℝ) * ∑ v : V, (⨅ j : Fin N, dist (planarPoint (intPt (posZ v))) (centers j) ^ 2) ≤
      2 * (M : ℝ) * (N : ℝ) := by
    have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hEachH v
    rw [Finset.sum_const, Finset.card_univ, cycleClause_V_card S, nsmul_eq_mul] at hs; push_cast at hs
    have := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) M); linarith
  have hC : ∑ c : Fin C, (⨅ j : Fin N, dist (planarPoint (intPt S.clauses[c.val])) (centers j) ^ 2) ≤ 49 * (C : ℝ) := by
    have hs := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hEachC c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs; linarith
  exact add_le_add hH hC
private abbrev ccVert (S : CycleClauseSystem) : Type :=
  Σ ℓ : Fin S.loops.length, Fin S.loops[ℓ.val].pts.length
private def ccPosZ (S : CycleClauseSystem) (v : ccVert S) : ℤ × ℤ :=
  S.loops[v.1.val].pts[v.2.val]
private def ccPosR (S : CycleClauseSystem) (v : ccVert S) : Vec 2 :=
  fun r => if r.val = 0 then ((ccPosZ S v).1 : ℝ) else ((ccPosZ S v).2 : ℝ)
private def ccAdj (S : CycleClauseSystem) (u v : ccVert S) : Prop :=
  ∃ hℓ : u.1 = v.1, (u.2.val + 1) % S.loops[u.1.val].pts.length = v.2.val ∨
    (v.2.val + 1) % S.loops[u.1.val].pts.length = u.2.val
open scoped Classical in
private theorem ccAdj_props (S : CycleClauseSystem) :
    (∀ u v, ccAdj S u v → ccAdj S v u) ∧ (∀ u, ¬ ccAdj S u u) ∧
    (∀ u v w, ccAdj S u v → ccAdj S v w → ¬ ccAdj S u w) ∧
    (∀ u, (Finset.univ.filter fun v => ccAdj S u v).card ≤ 2) ∧
    (∀ u v, u ≠ v → (ccAdj S u v → sqDist (ccPosR S u) (ccPosR S v) = 4) ∧
      (¬ ccAdj S u v → 8 ≤ sqDist (ccPosR S u) (ccPosR S v))) := by
  classical
  have hst : ∀ {nL : ℕ}, 6 ≤ nL → ∀ a b : Fin nL, (a.val + 1) % nL = b.val →
      a.val + 1 = b.val ∨ (a.val = nL - 1 ∧ b.val = 0) := fun {nL} h6 a b h => by
    by_cases hw : a.val + 1 = nL
    · rw [hw, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  refine ⟨fun ⟨ℓ₁, _⟩ ⟨ℓ₂, _⟩ ⟨hℓ, h⟩ => by dsimp at hℓ h; subst hℓ; exact ⟨rfl, h.symm⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ℓ, i⟩ ⟨_, h | h⟩ <;> {
      have h6 := S.loops[ℓ.val].len_ge_six; have := hst h6 i i h; omega }
  · rintro ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩ ⟨ℓ₃, i₃⟩ ⟨h12, huv⟩ ⟨h23, hvw⟩ ⟨_, huw⟩
    dsimp at h12 h23 huv hvw huw; subst h12; subst h23; have h6 := S.loops[ℓ₁.val].len_ge_six
    have h12' : i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val ∨ (i₁.val = S.loops[ℓ₁.val].pts.length - 1 ∧ i₂.val = 0) ∨
        (i₂.val = S.loops[ℓ₁.val].pts.length - 1 ∧ i₁.val = 0) := by
      rcases huv with h | h <;> [ have := hst h6 i₁ i₂ h ; have := hst h6 i₂ i₁ h ] <;> omega
    have h23' : i₂.val + 1 = i₃.val ∨ i₃.val + 1 = i₂.val ∨ (i₂.val = S.loops[ℓ₁.val].pts.length - 1 ∧ i₃.val = 0) ∨
        (i₃.val = S.loops[ℓ₁.val].pts.length - 1 ∧ i₂.val = 0) := by
      rcases hvw with h | h <;> [ have := hst h6 i₂ i₃ h ; have := hst h6 i₃ i₂ h ] <;> omega
    have h13' : i₁.val + 1 = i₃.val ∨ i₃.val + 1 = i₁.val ∨ (i₁.val = S.loops[ℓ₁.val].pts.length - 1 ∧ i₃.val = 0) ∨
        (i₃.val = S.loops[ℓ₁.val].pts.length - 1 ∧ i₁.val = 0) := by
      rcases huw with h | h <;> [ have := hst h6 i₁ i₃ h ; have := hst h6 i₃ i₁ h ] <;> omega
    omega
  · intro ⟨ℓ, i⟩; let nL := S.loops[ℓ.val].pts.length; have h6 : 6 ≤ nL := S.loops[ℓ.val].len_ge_six
    let v1 : ccVert S := ⟨ℓ, ⟨(i.val + 1) % nL, Nat.mod_lt _ (by omega)⟩⟩
    let v2 : ccVert S := ⟨ℓ, ⟨(i.val + nL - 1) % nL, Nat.mod_lt _ (by omega)⟩⟩
    have hsub : (Finset.univ.filter fun v : ccVert S => ccAdj S ⟨ℓ, i⟩ v) ⊆ {v1, v2} := by
      intro ⟨ℓ', j⟩ hj; rcases (Finset.mem_filter.mp hj).2 with ⟨hℓ, h | h⟩
      · dsimp at hℓ h; subst hℓ
        rw [show (⟨ℓ, j⟩ : ccVert S) = v1 from Sigma.ext rfl (heq_of_eq (Fin.ext h.symm))]
        exact Finset.mem_insert_self _ _
      · dsimp at hℓ h; subst hℓ
        have hj_eq : j.val = (i.val + nL - 1) % nL := by
          rcases hst h6 j i h with h' | ⟨h1, h2⟩
          · rw [show i.val + nL - 1 = nL + j.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
          · rw [h2]; simp [Nat.mod_eq_of_lt (by omega : nL - 1 < nL), h1]
        rw [show (⟨ℓ, j⟩ : ccVert S) = v2 from Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
  · intro ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩ hne
    rw [show sqDist (ccPosR S ⟨ℓ₁, i₁⟩) (ccPosR S ⟨ℓ₂, i₂⟩) =
        (sqDistZ (ccPosZ S ⟨ℓ₁, i₁⟩) (ccPosZ S ⟨ℓ₂, i₂⟩) : ℝ) by
      unfold sqDist sqDistZ ccPosR; rw [Fin.sum_univ_two]; simp]
    by_cases hℓ : ℓ₁ = ℓ₂
    · subst hℓ; have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      have ha := S.loops[ℓ₁.val].adj_sqDist i₁ i₂; simp only [hi, ↓reduceIte] at ha
      exact ⟨fun ⟨_, h⟩ => by dsimp at h; simp only [h, ↓reduceIte] at ha; exact_mod_cast ha,
        fun hna => by
          have hn : ¬ ((i₁.val + 1) % S.loops[ℓ₁.val].pts.length = i₂.val ∨
              (i₂.val + 1) % S.loops[ℓ₁.val].pts.length = i₁.val) := fun h => hna ⟨rfl, h⟩
          simp only [hn, ↓reduceIte] at ha; exact_mod_cast ha⟩
    · exact ⟨fun ⟨h, _⟩ => absurd h hℓ,
        fun _ => by exact_mod_cast S.inter_sep ℓ₁ ℓ₂ hℓ _ (List.getElem_mem _) _ (List.getElem_mem _)⟩
open scoped Classical in
private theorem cc_cost_bounds (S : CycleClauseSystem) :
    let V := ccVert S
    (∀ B : Finset V, 1 ≤ B.card →
      (8 * (B.card : ℝ) * ((B.card : ℝ) - 1) -
        4 * (((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card : ℝ)) / (2 * (B.card : ℝ)) ≤
        finsetCost (ccPosR S) B (finsetCent (ccPosR S) B)) ∧
    (∀ B : Finset V, ((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card ≤ 2 * B.card) ∧
    (∀ B : Finset V, B.card = 3 → ((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card ≤ 4) ∧
    (∀ B : Finset V, (if B.card = 0 then (0 : ℝ) else 2 * ((B.card : ℝ) - 1)) ≤
      finsetCost (ccPosR S) B (finsetCent (ccPosR S) B)) := by
  classical
  obtain ⟨hAdj_symm, hAdj_irrefl, hAdj_triFree, hAdj_deg2, hDistV⟩ := ccAdj_props S; intro V
  have hPairLB : ∀ (B : Finset V), 1 ≤ B.card →
      (8 * (B.card : ℝ) * ((B.card : ℝ) - 1) -
        4 * (((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card : ℝ)) / (2 * (B.card : ℝ)) ≤
        finsetCost (ccPosR S) B (finsetCent (ccPosR S) B) := by
    intro B hB1; rw [finsetCost_eq_half_pairwise (ccPosR S) B (Finset.card_pos.mp hB1)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := Finset.sum_le_sum fun u (_ : u ∈ B) => Finset.sum_le_sum fun v (_ : v ∈ B) =>
      (show (if u = v then (0 : ℝ) else 8) - (if ccAdj S u v then 4 else 0) ≤ sqDist (ccPosR S u) (ccPosR S v) by
        by_cases huv : u = v
        · subst huv; simp [sqDist_self, hAdj_irrefl]
        · by_cases ha : ccAdj S u v <;> simp only [huv, ha, ↓reduceIte]
          · linarith [(hDistV u v huv).1 ha]
          · linarith [(hDistV u v huv).2 ha])
    simp_rw [Finset.sum_sub_distrib] at h1
    have h8 : ∑ u ∈ B, ∑ v ∈ B, (if u = v then (0 : ℝ) else 8) = 8 * (B.card : ℝ) * ((B.card : ℝ) - 1) := by
      have hi : ∀ u ∈ B, ∑ v ∈ B, (if u = v then (0 : ℝ) else 8) = 8 * ((B.card : ℝ) - 1) := fun u hu => by
        rw [← Finset.add_sum_erase _ _ hu]; simp only [↓reduceIte, zero_add]
        have hconst : ∑ v ∈ B.erase u, (if u = v then (0 : ℝ) else 8) = ∑ _v ∈ B.erase u, (8 : ℝ) :=
          Finset.sum_congr rfl fun v hv => by simp only [Ne.symm (Finset.mem_erase.mp hv).1, ↓reduceIte]
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul, Nat.cast_sub hB1, Nat.cast_one]; ring
      rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]; ring
    have h4 : ∑ u ∈ B, ∑ v ∈ B, (if ccAdj S u v then (4 : ℝ) else 0) =
        4 * (((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card : ℝ) := by
      rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    linarith only [h1, h8, h4]
  have hEB_deg : ∀ B : Finset V, ((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card ≤ 2 * B.card := fun B => by
    have heq : ((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card = ∑ u ∈ B, (B.filter fun v => ccAdj S u v).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [heq]; calc _ ≤ ∑ u ∈ B, (Finset.univ.filter fun v => ccAdj S u v).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ ∑ _u ∈ B, 2 := Finset.sum_le_sum fun u _ => hAdj_deg2 u
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hEB_tri3 : ∀ B : Finset V, B.card = 3 → ((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card ≤ 4 := by
    intro B h3; rcases Finset.card_eq_three.mp h3 with ⟨u, v, w, huv, huw, hvw, rfl⟩
    let T : Finset V := {u, v, w}; have hT3 : T.card = 3 := Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
    let D := T.image (fun x => (x, x)); let S6 := (T ×ˢ T) \ D
    have hD_sub : D ⊆ T ×ˢ T := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact Finset.mem_product.mpr ⟨hx, hx⟩
    have hD3 : D.card = 3 := by rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hT3]
    have hS6_card : S6.card = 6 := by rw [Finset.card_sdiff_of_subset hD_sub, Finset.card_product, hT3, hD3]
    have hsub : (T ×ˢ T).filter (fun p => ccAdj S p.1 p.2) ⊆ S6 := fun p hp =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1, fun hD => by
        rcases Finset.mem_image.mp hD with ⟨x, _, rfl⟩; exact hAdj_irrefl x (Finset.mem_filter.mp hp).2⟩
    have hdrop : ∃ a b : V, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ ¬ ccAdj S a b ∧ ¬ ccAdj S b a := by
      by_cases h1 : ccAdj S u v
      · by_cases h2 : ccAdj S v w
        · have h3 := hAdj_triFree u v w h1 h2
          exact ⟨u, w, by simp [T], by simp [T], huw, h3, fun h => h3 (hAdj_symm _ _ h)⟩
        · exact ⟨v, w, by simp [T], by simp [T], hvw, h2, fun h => h2 (hAdj_symm _ _ h)⟩
      · exact ⟨u, v, by simp [T], by simp [T], huv, h1, fun h => h1 (hAdj_symm _ _ h)⟩
    rcases hdrop with ⟨a, b, ha, hb, hab, hnab, hnba⟩
    have hsub4 : (T ×ˢ T).filter (fun p => ccAdj S p.1 p.2) ⊆ (S6.erase (a, b)).erase (b, a) := fun p hp =>
      Finset.mem_erase.mpr ⟨fun h => by rw [h] at hp; exact hnba (Finset.mem_filter.mp hp).2,
        Finset.mem_erase.mpr ⟨fun h => by rw [h] at hp; exact hnab (Finset.mem_filter.mp hp).2, hsub hp⟩⟩
    have hm1 : (a, b) ∈ S6 := Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, fun h => by
      rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; injection hx with h1 h2; exact hab (h1.symm.trans h2)⟩
    have hm2 : (b, a) ∈ S6.erase (a, b) := Finset.mem_erase.mpr ⟨fun h => hab (Prod.mk.inj h).1.symm,
      Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, fun h => by
        rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; injection hx with h1 h2; exact hab (h2.symm.trans h1)⟩⟩
    have hle := Finset.card_le_card hsub4
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, hS6_card] at hle; exact le_trans hle (by omega)
  have hBaseLB : ∀ B : Finset V, (if B.card = 0 then (0 : ℝ) else 2 * ((B.card : ℝ) - 1)) ≤
      finsetCost (ccPosR S) B (finsetCent (ccPosR S) B) := by
    intro B; by_cases h0 : B.card = 0
    · simp only [h0, ↓reduceIte]; rw [Finset.card_eq_zero.mp h0]; simp [finsetCost]
    · simp only [h0, ↓reduceIte]; have hpb := hPairLB B (by omega)
      by_cases h1 : B.card = 1
      · rw [h1]; simp; exact Finset.sum_nonneg fun _ _ => sqDist_nonneg _ _
      · by_cases h2 : B.card = 2
        · have hE2 : ((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card ≤ 2 := by
            rcases Finset.card_eq_two.mp h2 with ⟨u, v, huv, rfl⟩
            have hsub : (({u, v} : Finset V) ×ˢ ({u, v} : Finset V)).filter (fun p => ccAdj S p.1 p.2) ⊆
                ({(u, v), (v, u)} : Finset (V × V)) := by
              intro ⟨x, y⟩ hxy; have hm := (Finset.mem_filter.mp hxy).1; have ha := (Finset.mem_filter.mp hxy).2
              simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact absurd ha (hAdj_irrefl _) | exact Or.inl rfl |
                exact Or.inr rfl
            exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
          have hE2r : (((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card : ℝ) ≤ 2 := by exact_mod_cast hE2
          rw [h2] at hpb ⊢; push_cast at hpb ⊢; linarith only [hpb, hE2r]
        · by_cases h3 : B.card = 3
          · have hE4r : (((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card : ℝ) ≤ 4 := by
              exact_mod_cast hEB_tri3 B h3
            rw [h3] at hpb ⊢; push_cast at hpb ⊢; linarith only [hpb, hE4r]
          · have hge4 : (4 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (show 4 ≤ B.card by omega)
            have hEr : (((B ×ˢ B).filter fun p => ccAdj S p.1 p.2).card : ℝ) ≤ 2 * (B.card : ℝ) := by
              exact_mod_cast hEB_deg B
            have hmul := mul_le_mul_of_nonneg_left hge4 (by linarith only [hge4] : 0 ≤ (B.card : ℝ))
            exact le_trans ((le_div_iff₀ (by linarith only [hge4])).mpr (by linarith only [hmul, hEr, hge4])) hpb
  exact ⟨hPairLB, hEB_deg, hEB_tri3, hBaseLB⟩
open scoped Classical in
private theorem cc_sound_pairs (S : CycleClauseSystem) (A : Fin S.numClusters → Finset (ccVert S))
    (hV_sum : ∑ j : Fin S.numClusters, (A j).card = 2 * S.numClusters)
    (hHeavyTotal_le : (S.mult : ℝ) * ∑ j : Fin S.numClusters,
        finsetCost (ccPosR S) (A j) (finsetCent (ccPosR S) (A j)) ≤
      2 * (S.mult : ℝ) * (S.numClusters : ℝ) + 49 * (S.clauses.length : ℝ)) :
    ∀ j : Fin S.numClusters, (A j).card = 2 ∧ ∃ u v : ccVert S, A j = {u, v} ∧ ccAdj S u v := by
  let M := S.mult; let N := S.numClusters; let C := S.clauses.length
  have hN1 : 1 ≤ N := cycleClause_numClusters_pos S; have hM_def : M = 7 * C ^ 2 + 50 * C + 10 := rfl
  obtain ⟨hAdj_symm, hAdj_irrefl, _, _, _⟩ := ccAdj_props S
  obtain ⟨hPairLB, hEB_deg, hEB_tri3, hBaseLB⟩ := cc_cost_bounds S
  have hM_big : 49 * (C : ℝ) < (4 / 3 : ℝ) * (M : ℝ) := by
    have hr : (3 * 49 * C : ℝ) < (4 * M : ℝ) := by exact_mod_cast (show 3 * 49 * C < 4 * M by omega)
    linarith only [hr]
  have hA_r : ∑ j : Fin N, ((A j).card : ℝ) = 2 * (N : ℝ) := by simpa using congrArg (Nat.cast (R := ℝ)) hV_sum
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hNonempty : ∀ j : Fin N, 1 ≤ (A j).card := by
    intro j₀; by_contra h0; have hj0 : (A j₀).card = 0 := by omega
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      (show 2 * ((A j).card : ℝ) - (if j = j₀ then 0 else 2) ≤
          finsetCost (ccPosR S) (A j) (finsetCent (ccPosR S) (A j)) by
        have hb := hBaseLB (A j); by_cases hj : j = j₀
        · subst hj; simp only [hj0, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero] at hb ⊢; exact hb
        · simp only [hj, ↓reduceIte]; by_cases hc0 : (A j).card = 0
          · simp only [hc0, ↓reduceIte, Nat.cast_zero] at hb ⊢; linarith only [hb]
          · simp only [hc0, ↓reduceIte] at hb; linarith only [hb])
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA_r] at hsum
    have hsub : ∑ j : Fin N, (if j = j₀ then (0 : ℝ) else 2) = 2 * (N : ℝ) - 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp only [↓reduceIte, zero_add]
      have h2c : ∑ j ∈ (Finset.univ : Finset (Fin N)).erase j₀, (if j = j₀ then (0 : ℝ) else 2) =
          ∑ _j ∈ (Finset.univ : Finset (Fin N)).erase j₀, (2 : ℝ) :=
        Finset.sum_congr rfl fun j hj => by simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
      rw [h2c, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN1, Nat.cast_one]; ring
    have hMge : (M : ℝ) * (2 * (N : ℝ) + 2) ≤
        (M : ℝ) * ∑ j : Fin N, finsetCost (ccPosR S) (A j) (finsetCent (ccPosR S) (A j)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsum, hsub]) (Nat.cast_nonneg (α := ℝ) M)
    linarith only [hHeavyTotal_le, hM_big, hMge, hM1]
  have hLeTwo : ∀ j : Fin N, (A j).card ≤ 2 := by
    intro j₀; by_contra hgt; have hge3 : 3 ≤ (A j₀).card := by omega
    have hExc : 2 * (((A j₀).card : ℝ) - 1) + (4 / 3 : ℝ) ≤
        finsetCost (ccPosR S) (A j₀) (finsetCent (ccPosR S) (A j₀)) := by
      have hpb := hPairLB (A j₀) (by omega); by_cases h3 : (A j₀).card = 3
      · have hE4r : ((((A j₀) ×ˢ (A j₀)).filter fun p => ccAdj S p.1 p.2).card : ℝ) ≤ 4 := by
          exact_mod_cast hEB_tri3 (A j₀) h3
        rw [h3] at hpb ⊢; push_cast at hpb ⊢; linarith only [hpb, hE4r]
      · have hge4 : (4 : ℝ) ≤ ((A j₀).card : ℝ) := by exact_mod_cast (show 4 ≤ (A j₀).card by omega)
        have hEr : ((((A j₀) ×ˢ (A j₀)).filter fun p => ccAdj S p.1 p.2).card : ℝ) ≤ 2 * ((A j₀).card : ℝ) := by
          exact_mod_cast hEB_deg (A j₀)
        have hmul := mul_le_mul_of_nonneg_left hge4 (by linarith only [hge4] : 0 ≤ ((A j₀).card : ℝ))
        exact le_trans ((le_div_iff₀ (by linarith only [hge4])).mpr (by linarith only [hmul, hEr, hge4])) hpb
    have hbase : ∑ j : Fin N, 2 * (((A j).card : ℝ) - 1) = 2 * (N : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hA_r, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have hrest : ∑ j ∈ (Finset.univ : Finset (Fin N)).erase j₀, 2 * (((A j).card : ℝ) - 1) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin N)).erase j₀, finsetCost (ccPosR S) (A j) (finsetCent (ccPosR S) (A j)) :=
      Finset.sum_le_sum fun j _ => by
        have hb := hBaseLB (A j); simp only [Nat.ne_of_gt (hNonempty j), ↓reduceIte] at hb; exact hb
    have hsum_all : 2 * (N : ℝ) + (4 / 3 : ℝ) ≤
        ∑ j : Fin N, finsetCost (ccPosR S) (A j) (finsetCent (ccPosR S) (A j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hbase ⊢; linarith only [hbase, hExc, hrest]
    have hm := mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg (α := ℝ) M)
    linarith only [hm, hHeavyTotal_le, hM_big]
  have hEqTwo : ∀ j : Fin N, (A j).card = 2 := fun j₀ => by
    by_contra hne2
    have hlt := Finset.sum_lt_sum (fun j _ => hLeTwo j) ⟨j₀, Finset.mem_univ _, by have := hLeTwo j₀; omega⟩
    rw [hV_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt; omega
  intro j₀; refine ⟨hEqTwo j₀, ?_⟩
  rcases Finset.card_eq_two.mp (hEqTwo j₀) with ⟨u, v, _, hAj0⟩; refine ⟨u, v, hAj0, ?_⟩; by_contra hna
  have hE0 : (((A j₀) ×ˢ (A j₀)).filter fun p => ccAdj S p.1 p.2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro ⟨x, y⟩ hxy
    rw [hAj0] at hxy; have hm := (Finset.mem_filter.mp hxy).1; have ha := (Finset.mem_filter.mp hxy).2
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with ⟨rfl | rfl, rfl | rfl⟩ <;> first | exact hAdj_irrefl _ ha | exact hna ha |
      exact hna (hAdj_symm _ _ ha)
  have hpb := hPairLB (A j₀) (by rw [hEqTwo j₀]; omega); rw [hEqTwo j₀, hE0] at hpb; push_cast at hpb
  have hRest : ∑ j ∈ (Finset.univ : Finset (Fin N)).erase j₀, (2 : ℝ) ≤
      ∑ j ∈ (Finset.univ : Finset (Fin N)).erase j₀, finsetCost (ccPosR S) (A j) (finsetCent (ccPosR S) (A j)) :=
    Finset.sum_le_sum fun j _ => by have hb := hBaseLB (A j); rw [hEqTwo j] at hb; push_cast at hb; linarith only [hb]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN1, Nat.cast_one] at hRest
  have hTot : 2 * (N : ℝ) + 2 ≤ ∑ j : Fin N, finsetCost (ccPosR S) (A j) (finsetCent (ccPosR S) (A j)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; linarith only [hpb, hRest]
  have hm := mul_le_mul_of_nonneg_left hTot (Nat.cast_nonneg (α := ℝ) M)
  linarith only [hm, hHeavyTotal_le, hM_big, hM1]
private theorem pair_center_cost_eq {x1 y1 x2 y2 cx cy : ℝ}
    (h : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = 4) :
    ((x1 - cx) ^ 2 + (y1 - cy) ^ 2) + ((x2 - cx) ^ 2 + (y2 - cy) ^ 2) =
      2 + 2 * (((x1 + x2) / 2 - cx) ^ 2 + ((y1 + y2) / 2 - cy) ^ 2) := by
  have hid : ((x1 - cx) ^ 2 + (y1 - cy) ^ 2) + ((x2 - cx) ^ 2 + (y2 - cy) ^ 2) -
      2 * (((x1 + x2) / 2 - cx) ^ 2 + ((y1 + y2) / 2 - cy) ^ 2) =
      ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) / 2 := by ring
  linarith only [hid, h]
private theorem alpha_frac_le {M q C : ℝ} (hM : 0 < M) (hq : 0 < q) (hqC : q ≤ C) :
    (2 * M) / (2 * M + C) ≤ ((2 * M) / q) / ((2 * M) / q + 1) := by
  have h1 : ((2 * M) / q) / ((2 * M) / q + 1) = (2 * M) / (2 * M + q) := by field_simp [ne_of_gt hq]
  rw [h1]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hqC])
private theorem alpha_split_eq {M q X : ℝ} (hq : 0 < q) :
    M * (2 * X) = q * (((2 * M) / q) * X) := by
  field_simp [ne_of_gt hq]
open scoped Classical in
private theorem cc_loop_parity (S : CycleClauseSystem) (assignV : ccVert S → Fin S.numClusters)
    (hAllAdjPair : ∀ j : Fin S.numClusters,
      (Finset.univ.filter fun v : ccVert S => assignV v = j).card = 2 ∧
      ∃ u v : ccVert S, (Finset.univ.filter fun w : ccVert S => assignV w = j) = {u, v} ∧ ccAdj S u v) :
    ∀ ℓ : Fin S.loops.length,
      ∃ bℓ : Bool, ∀ j : Fin S.numClusters, ∀ u v : ccVert S,
        (Finset.univ.filter fun w : ccVert S => assignV w = j) = {u, v} → u.1 = ℓ →
          ∃ i : Fin S.loops[ℓ.val].pts.length, decide (i.val % 2 = 1) = bℓ ∧
            ({ccPosZ S u, ccPosZ S v} : Finset (ℤ × ℤ)) =
              {S.loops[ℓ.val].pts[i.val], S.loops[ℓ.val].nextPt i} := by
  let V := ccVert S; let A (j : Fin S.numClusters) : Finset V := Finset.univ.filter fun w => assignV w = j
  obtain ⟨hAdj_symm, hAdj_irrefl, _, _, _⟩ := ccAdj_props S
  have hPartnerEx : ∀ u : V, ∃ v : V, v ≠ u ∧ assignV v = assignV u ∧ ccAdj S u v := fun u => by
    obtain ⟨_, x, y, hAeq, hxy⟩ := hAllAdjPair (assignV u)
    have hu : u ∈ A (assignV u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    dsimp only [A] at hu; rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · have hy : y ∈ A (assignV u) := by dsimp only [A]; rw [hAeq]; simp
      exact ⟨y, fun h => hAdj_irrefl u (h ▸ hxy), (Finset.mem_filter.mp hy).2, hxy⟩
    · have hx : x ∈ A (assignV u) := by dsimp only [A]; rw [hAeq]; simp
      exact ⟨x, fun h => hAdj_irrefl u (h.symm ▸ hxy), (Finset.mem_filter.mp hx).2, hAdj_symm _ _ hxy⟩
  let partnerV (u : V) : V := Classical.choose (hPartnerEx u)
  have hPS : ∀ u, partnerV u ≠ u ∧ assignV (partnerV u) = assignV u ∧ ccAdj S u (partnerV u) :=
    fun u => Classical.choose_spec (hPartnerEx u)
  have hPInv : ∀ u, partnerV (partnerV u) = u := fun u => by
    obtain ⟨_, x, y, hAeq, _⟩ := hAllAdjPair (assignV u)
    have h1 : u ∈ ({x, y} : Finset V) := hAeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h2 : partnerV u ∈ ({x, y} : Finset V) := hAeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPS u).2.1⟩
    have h3 : partnerV (partnerV u) ∈ ({x, y} : Finset V) :=
      hAeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPS (partnerV u)).2.1.trans (hPS u).2.1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals first | exact absurd h2 (hPS _).1 | exact absurd h3 (hPS _).1 | exact h3 |
      exact absurd (h3.trans h2.symm) (hPS _).1
  intro ℓ; let kL := S.loops[ℓ.val].pts.length / 2
  have hlen : S.loops[ℓ.val].pts.length = 2 * kL := by have := S.loops[ℓ.val].len_even; omega
  have hk3 : 3 ≤ kL := by have := S.loops[ℓ.val].len_ge_six; omega
  let lift (i : Fin (2 * kL)) : V := ⟨ℓ, ⟨i.val, by have := i.isLt; omega⟩⟩
  let pL (i : Fin (2 * kL)) : Fin (2 * kL) := ⟨(partnerV (lift i)).2.val, by
    have hℓ1 : (partnerV (lift i)).1 = ℓ := (hPS (lift i)).2.2.1.symm
    have hlt : (partnerV (lift i)).2.val < S.loops[ℓ.val].pts.length := by
      cases hpu : partnerV (lift i) with
      | mk ℓ' j' =>
        have hℓ' : ℓ' = ℓ := by rw [hpu] at hℓ1; exact hℓ1
        subst hℓ'; exact j'.isLt
    omega⟩
  have hpL_lift : ∀ i, lift (pL i) = partnerV (lift i) := fun i => by
    have hℓ1 : (partnerV (lift i)).1 = ℓ := (hPS (lift i)).2.2.1.symm
    cases hpu : partnerV (lift i) with
    | mk ℓ' j' =>
      have hℓ' : ℓ' = ℓ := by rw [hpu] at hℓ1; exact hℓ1
      subst hℓ'
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only [lift, pL]; rw [hpu]
  have hpL_inv : ∀ i, pL (pL i) = i := fun i => Fin.ext (by
    have h := congrArg (fun x : V => x.2.val) (by rw [hpL_lift, hpL_lift, hPInv] : lift (pL (pL i)) = lift i)
    simpa [lift] using h)
  have hpL_adj : ∀ i : Fin (2 * kL), (i.val + 1) % (2 * kL) = (pL i).val ∨ ((pL i).val + 1) % (2 * kL) = i.val :=
    fun i => by simpa [pL, lift, hlen] using (hPS (lift i)).2.2.2
  obtain ⟨bℓ, hbℓ⟩ := even_cycle_matching_parity hk3 pL hpL_inv hpL_adj; refine ⟨bℓ, fun j u v hAj hu1 => ?_⟩
  have huA : u ∈ A j := by dsimp only [A]; rw [hAj]; simp
  have hja : assignV u = j := (Finset.mem_filter.mp huA).2
  have hp_eq : partnerV u = v := by
    have hm : partnerV u ∈ A j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPS u).2.1.trans hja⟩
    dsimp only [A] at hm; rw [hAj, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.resolve_left (hPS u).1
  cases u with | mk ℓu iu =>
  dsimp at hu1; rcases hu1 with rfl
  obtain ⟨e, he_par, he_pair⟩ := hbℓ ⟨iu.val, by have := iu.isLt; omega⟩
  refine ⟨⟨e.val, by have := e.isLt; omega⟩, he_par, ?_⟩
  have himg := congrArg (Finset.image (fun x : Fin (2 * kL) => ccPosZ S (lift x))) he_pair
  simp only [Finset.image_insert, Finset.image_singleton] at himg
  have hl1 : lift ⟨iu.val, by have := iu.isLt; omega⟩ = ⟨ℓu, iu⟩ := rfl
  have hl2 : lift (pL ⟨iu.val, by have := iu.isLt; omega⟩) = v := by rw [hpL_lift, hl1, hp_eq]
  rw [hl1, hl2] at himg; rw [himg]; unfold GridLoop.nextPt ccPosZ lift; simp [hlen]

/-- **Generic `MNV '12` Planar Cycle-Clause Bridge (`cycleClauseSystem_iff_planarKMeans`):**
Every `CycleClauseSystem` produces a `PlanarKMeansWellFormed` instance whose `PlanarKMeansFeasible`
decision predicate is equivalent to `S.IsSat`. -/
theorem cycleClauseSystem_iff_planarKMeans (S : CycleClauseSystem) :
    PlanarKMeansWellFormed S.toPlanarKMeans ∧
      (S.IsSat ↔ PlanarKMeansFeasible S.toPlanarKMeans) := by
  classical
  let M := S.mult; let N := S.numClusters; let C := S.clauses.length
  have hN1 : 1 ≤ N := cycleClause_numClusters_pos S; have hM_def : M = 7 * C ^ 2 + 50 * C + 10 := rfl
  have hM_pos : 0 < M := by omega
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hWF : PlanarKMeansWellFormed S.toPlanarKMeans := by
    refine ⟨fun p hp => ?_, hN1, (intRatCode_val_and_den _).2 ▸ Nat.zero_lt_one⟩
    dsimp only [CycleClauseSystem.toPlanarKMeans] at hp; rcases List.mem_append.mp hp with hH | hC
    · rcases List.mem_flatMap.mp hH with ⟨L, _, hL⟩; rcases List.mem_flatMap.mp hL with ⟨q, _, hq⟩
      rw [List.eq_of_mem_replicate hq]
      exact ⟨(intRatCode_val_and_den q.1).2 ▸ Nat.zero_lt_one, (intRatCode_val_and_den q.2).2 ▸ Nat.zero_lt_one⟩
    · rcases List.mem_map.mp hC with ⟨q, _, rfl⟩
      exact ⟨(intRatCode_val_and_den q.1).2 ▸ Nat.zero_lt_one, (intRatCode_val_and_den q.2).2 ▸ Nat.zero_lt_one⟩
  refine ⟨hWF, cycleClauseSystem_complete S, ?_⟩
  let V := ccVert S; let posZ := ccPosZ S; let posR := ccPosR S; let isAdj := ccAdj S
  have hV_card : Fintype.card V = 2 * N := cycleClause_V_card S; have hHeavy_sum := cycleClause_heavy_sum S
  have hClause_sum := cycleClause_clause_sum S; have hDistInt := cycleClause_distInt
  have hR_val : (((S.toPlanarKMeans).2.2.val : ℚ) : ℝ) = 2 * (M : ℝ) * (N : ℝ) + 49 * (C : ℝ) := by
    dsimp only [CycleClauseSystem.toPlanarKMeans]; rw [(intRatCode_val_and_den _).1]; push_cast; ring
  obtain ⟨hAdj_symm, hAdj_irrefl, _, _, hDistV⟩ := ccAdj_props S
  rintro ⟨(centers : Fin N → EuclideanSpace ℝ (Fin 2)), hcost⟩
  rw [hR_val] at hcost; dsimp only [CycleClauseSystem.toPlanarKMeans] at hcost
  rw [List.map_append, List.sum_append, hHeavy_sum, hClause_sum] at hcost
  have hexMin : ∀ q : ℤ × ℤ, ∃ j : Fin N, dist (planarPoint (intPt q)) (centers j) ^ 2 =
      ⨅ l : Fin N, dist (planarPoint (intPt q)) (centers l) ^ 2 := fun q => by
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun l : Fin N => dist (planarPoint (intPt q)) (centers l) ^ 2) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨j, le_antisymm (le_ciInf fun l => hj l (Finset.mem_univ l)) (ciInf_le (Set.finite_range _).bddBelow j)⟩
  let assignV (v : V) : Fin N := Classical.choose (hexMin (posZ v))
  let assignC (c : Fin C) : Fin N := Classical.choose (hexMin S.clauses[c.val])
  let A (j : Fin N) : Finset V := Finset.univ.filter fun v => assignV v = j
  let Q (j : Fin N) : Finset (Fin C) := Finset.univ.filter fun c => assignC c = j
  have hV_sum : ∑ j : Fin N, (A j).card = 2 * N := by
    simpa [A, hV_card] using Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin N))) (g := assignV)
  have hHeavy_part : ∑ v : V, (⨅ l : Fin N, dist (planarPoint (intPt (posZ v))) (centers l) ^ 2) =
      ∑ j : Fin N, ∑ v ∈ A j, dist (planarPoint (intPt (posZ v))) (centers j) ^ 2 := by
    rw [Finset.sum_congr rfl fun v _ => (Classical.choose_spec (hexMin (posZ v))).symm,
      ← Finset.sum_fiberwise_of_maps_to (g := assignV) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v hv =>
      congrArg (fun l => dist (planarPoint (intPt (posZ v))) (centers l) ^ 2) (Finset.mem_filter.mp hv).2
  have hClause_part : ∑ c : Fin C, (⨅ l : Fin N, dist (planarPoint (intPt S.clauses[c.val])) (centers l) ^ 2) =
      ∑ j : Fin N, ∑ c ∈ Q j, dist (planarPoint (intPt S.clauses[c.val])) (centers j) ^ 2 := by
    rw [Finset.sum_congr rfl fun c _ => (Classical.choose_spec (hexMin S.clauses[c.val])).symm,
      ← Finset.sum_fiberwise_of_maps_to (g := assignC) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c hc =>
      congrArg (fun l => dist (planarPoint (intPt S.clauses[c.val])) (centers l) ^ 2) (Finset.mem_filter.mp hc).2
  have hClusterCost : ∀ (B : Finset V) (c : EuclideanSpace ℝ (Fin 2)),
      (∑ v ∈ B, dist (planarPoint (intPt (posZ v))) c ^ 2) =
        finsetCost posR B (fun r => if r.val = 0 then c 0 else c 1) := fun B c => by
    unfold finsetCost sqDist; refine Finset.sum_congr rfl fun v _ => ?_
    rw [hDistInt, Fin.sum_univ_two]; simp [posR, ccPosR, posZ]
  have hHeavyTotal_le : (M : ℝ) * ∑ j : Fin N, finsetCost posR (A j) (finsetCent posR (A j)) ≤
      2 * (M : ℝ) * (N : ℝ) + 49 * (C : ℝ) := by
    have hC_nn : 0 ≤ ∑ c : Fin C, (⨅ l : Fin N, dist (planarPoint (intPt S.clauses[c.val])) (centers l) ^ 2) :=
      Finset.sum_nonneg fun _ _ => le_ciInf fun _ => sq_nonneg _
    have hH_ge : ∑ j : Fin N, finsetCost posR (A j) (finsetCent posR (A j)) ≤
        ∑ v : V, (⨅ l : Fin N, dist (planarPoint (intPt (posZ v))) (centers l) ^ 2) := by
      rw [hHeavy_part]
      exact Finset.sum_le_sum fun j _ => by rw [hClusterCost]; exact finsetCost_cent_le posR (A j) _
    have hm := mul_le_mul_of_nonneg_left hH_ge (Nat.cast_nonneg (α := ℝ) M)
    have hcost' : (M : ℝ) * ∑ v : V, (⨅ l : Fin N, dist (planarPoint (intPt (posZ v))) (centers l) ^ 2) +
        ∑ c : Fin C, (⨅ l : Fin N, dist (planarPoint (intPt S.clauses[c.val])) (centers l) ^ 2) ≤
        2 * (M : ℝ) * (N : ℝ) + 49 * (C : ℝ) := hcost
    linarith only [hm, hC_nn, hcost']
  have hAllAdjPair := cc_sound_pairs S A hV_sum hHeavyTotal_le
  have hLoopPar := cc_loop_parity S assignV hAllAdjPair
  let b : Fin S.loops.length → Bool := fun ℓ => Classical.choose (hLoopPar ℓ)
  have hb_spec := fun ℓ => Classical.choose_spec (hLoopPar ℓ)
  refine ⟨b, ?_⟩; by_contra hUnsat; push Not at hUnsat; obtain ⟨cBad, hcBad⟩ := hUnsat
  have hPerJ : ∀ j : Fin N,
      2 * (M : ℝ) + ((2 * (M : ℝ)) / (2 * (M : ℝ) + (C : ℝ))) * (∑ c ∈ Q j, if c = cBad then (53 : ℝ) else 49) ≤
      (M : ℝ) * (∑ v ∈ A j, dist (planarPoint (intPt (posZ v))) (centers j) ^ 2) +
        ∑ c ∈ Q j, dist (planarPoint (intPt S.clauses[c.val])) (centers j) ^ 2 := by
    intro j; obtain ⟨_, u, v, hAj, huv_adj⟩ := hAllAdjPair j
    have huv_ne : u ≠ v := fun h => hAdj_irrefl u (h ▸ huv_adj)
    obtain ⟨i, hi_par, hpair⟩ := hb_spec u.1 j u v hAj rfl
    let L := S.loops[u.1.val]; let p1 := L.pts[i.val]; let p2 := L.nextPt i
    have hEdge4 : ((p1.1 : ℝ) - (p2.1 : ℝ)) ^ 2 + ((p1.2 : ℝ) - (p2.2 : ℝ)) ^ 2 = 4 := by
      have h6 : 6 ≤ L.pts.length := L.len_ge_six; have hilt : i.val < L.pts.length := i.isLt
      have hne_i : i ≠ ⟨(i.val + 1) % L.pts.length, Nat.mod_lt _ (by omega)⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv
        by_cases hw : i.val + 1 = L.pts.length
        · rw [hw, Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have ha := L.adj_sqDist i ⟨(i.val + 1) % L.pts.length, Nat.mod_lt _ (by omega)⟩
      simp only [hne_i, ↓reduceIte, true_or] at ha; unfold p1 p2 GridLoop.nextPt; unfold sqDistZ at ha
      exact_mod_cast ha
    have hPairEq : (posZ u = p1 ∧ posZ v = p2) ∨ (posZ u = p2 ∧ posZ v = p1) := by
      have h1 : posZ u ∈ ({p1, p2} : Finset (ℤ × ℤ)) := hpair ▸ Finset.mem_insert_self _ _
      have h2 : posZ v ∈ ({p1, p2} : Finset (ℤ × ℤ)) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hne_z : posZ u ≠ posZ v := fun heq => by
        have hd4 := (hDistV u v huv_ne).1 huv_adj; unfold sqDist ccPosR at hd4; rw [Fin.sum_univ_two] at hd4
        dsimp only [posZ] at heq; rw [heq] at hd4; norm_num at hd4
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        first | exact absurd (h1.trans h2.symm) hne_z | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
    let mx : ℝ := ((p1.1 : ℝ) + (p2.1 : ℝ)) / 2; let my : ℝ := ((p1.2 : ℝ) + (p2.2 : ℝ)) / 2
    have hHExp : ∑ v' ∈ A j, dist (planarPoint (intPt (posZ v'))) (centers j) ^ 2 =
        2 + 2 * ((mx - centers j 0) ^ 2 + (my - centers j 1) ^ 2) := by
      rw [hAj, Finset.sum_pair huv_ne, hDistInt, hDistInt]
      rcases hPairEq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; exact pair_center_cost_eq hEdge4
      · rw [hu, hv, add_comm]; exact pair_center_cost_eq hEdge4
    rw [hHExp]; by_cases hQ0 : (Q j).card = 0
    · rw [Finset.card_eq_zero.mp hQ0, Finset.sum_empty, Finset.sum_empty, mul_zero, add_zero, add_zero]
      have hmul := mul_nonneg (Nat.cast_nonneg (α := ℝ) M)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤
          2) (add_nonneg (sq_nonneg (mx - centers j 0)) (sq_nonneg (my - centers j 1))))
      linarith only [hmul]
    · have hQr_pos : (0 : ℝ) < ((Q j).card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hQr_le : ((Q j).card : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Q j) |>.trans_eq (Fintype.card_fin C))
      have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos; let α : ℝ := (2 * (M : ℝ)) / ((Q j).card : ℝ)
      have hFrac := alpha_frac_le hMr_pos hQr_pos hQr_le
      have hM_split : (M : ℝ) * (2 * ((mx - centers j 0) ^ 2 + (my - centers j 1) ^ 2)) =
          ∑ _c ∈ Q j, α * ((mx - centers j 0) ^ 2 + (my - centers j 1) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact alpha_split_eq hQr_pos
      have hsum := Finset.sum_le_sum fun c (_ : c ∈ Q j) =>
        (show ((2 * (M : ℝ)) / (2 * (M : ℝ) + (C : ℝ))) * (if c = cBad then (53 : ℝ) else 49) ≤
            α * ((mx - centers j 0) ^ 2 + (my - centers j 1) ^ 2) +
              dist (planarPoint (intPt S.clauses[c.val])) (centers j) ^ 2 by
          rw [hDistInt]
          have hcs := pair_shift_cauchy_bound α (mx - centers j 0) (my - centers j 1)
            ((S.clauses[c.val].1 : ℝ) - centers j 0) ((S.clauses[c.val].2 : ℝ) - centers j 1)
            (div_pos (by positivity) hQr_pos)
          have hsq : ((mx - centers j 0) - ((S.clauses[c.val].1 : ℝ) - centers j 0)) ^ 2 +
              ((my - centers j 1) - ((S.clauses[c.val].2 : ℝ) - centers j 1)) ^ 2 =
              (sqDist4x S.clauses[c.val] p1 p2 : ℝ) / 4 := by unfold sqDist4x; dsimp [mx, my]; push_cast; ring
          rw [hsq] at hcs; have hcm := S.clause_miss c u.1 i
          have hbd : (if c = cBad then (53 : ℝ) else 49) ≤ (sqDist4x S.clauses[c.val] p1 p2 : ℝ) / 4 := by
            by_cases hcb : c = cBad
            · subst hcb; simp only [↓reduceIte]
              have h212 : (212 : ℝ) ≤ (sqDist4x S.clauses[c.val] p1 p2 : ℝ) := by
                exact_mod_cast hcm.2 (fun hm => hcBad _ hm hi_par.symm)
              linarith only [h212]
            · simp only [hcb, ↓reduceIte]
              have h196 : (196 : ℝ) ≤ (sqDist4x S.clauses[c.val] p1 p2 : ℝ) := by exact_mod_cast hcm.1
              linarith only [h196]
          have hsq_nn : 0 ≤ (sqDist4x S.clauses[c.val] p1 p2 : ℝ) / 4 := by unfold sqDist4x; push_cast; positivity
          exact le_trans (mul_le_mul_of_nonneg_left hbd (by positivity))
            (le_trans (mul_le_mul_of_nonneg_right hFrac hsq_nn) hcs))
      rw [Finset.sum_add_distrib, ← hM_split, ← Finset.mul_sum] at hsum; linarith only [hsum]
  have hAll := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hPerJ j
  have hConst : ∑ _j : Fin N, 2 * (M : ℝ) = 2 * (M : ℝ) * (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hM_pull : ∑ j : Fin N, (M : ℝ) * ∑ v ∈ A j, dist (planarPoint (intPt (posZ v))) (centers j) ^ 2 =
      (M : ℝ) * ∑ j : Fin N, ∑ v ∈ A j, dist (planarPoint (intPt (posZ v))) (centers j) ^ 2 := (Finset.mul_sum ..).symm
  have hSumQ : ∑ j : Fin N, ∑ c ∈ Q j, (if c = cBad then (53 : ℝ) else 49) = 49 * (C : ℝ) + 4 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := assignC) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      Finset.sum_congr rfl (fun c _ => show (if c = cBad then (53 : ℝ) else 49) = 49 + (if c = cBad then 4 else 0) by
        split_ifs <;> norm_num),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq']
    simp; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hConst, ← Finset.mul_sum, hM_pull,
    ← hHeavy_part, ← hClause_part, hSumQ] at hAll
  have hStrict : 49 * (C : ℝ) < ((2 * (M : ℝ)) / (2 * (M : ℝ) + (C : ℝ))) * (49 * (C : ℝ) + 4) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have h8Mr : 49 * (C : ℝ) ^ 2 < 8 * (M : ℝ) := by exact_mod_cast (show 49 * C ^ 2 < 8 * M by omega)
    have hring : 49 * (C : ℝ) * (2 * (M : ℝ) + (C : ℝ)) = 2 * (M : ℝ) * (49 * (C : ℝ)) + 49 * (C : ℝ) ^ 2 := by ring
    linarith only [h8Mr, hring]
  have hcost' : (M : ℝ) * ∑ v : V, (⨅ l : Fin N, dist (planarPoint (intPt (posZ v))) (centers l) ^ 2) +
      ∑ c : Fin C, (⨅ l : Fin N, dist (planarPoint (intPt S.clauses[c.val])) (centers l) ^ 2) ≤
      2 * (M : ℝ) * (N : ℝ) + 49 * (C : ℝ) := hcost
  linarith only [hAll, hStrict, hcost']

/-! ### 2.3 Symbolic Rectangles, Five Verified `S = 114` Tiles, & `3-SAT → PlanarKMeansWanted` -/

private def xAlH : List (ℕ × ℕ) := rotH 1 (polyPtsH
  [(15,32),(16,32),(16,28),(18,28),(18,33),(25,33),(25,42),(23,42),(23,46),(21,46),(21,42),(17,42),(17,46),(15,46)])
private def xBeH : List (ℕ × ℕ) := polyPtsH
  [(32,32),(36,32),(36,28),(38,28),(38,33),(42,33),(42,46),(40,46),(40,42),(36,42),(36,46),(34,46),(34,42),(32,42)]
private def xGaH : List (ℕ × ℕ) := rotH 1 (polyPtsH
  [(33,15),(46,15),(46,17),(42,17),(42,23),(46,23),(46,25),(33,25)])
private def xDeH : List (ℕ × ℕ) := rotH 1 (polyPtsH
  [(11,15),(26,15),(26,25),(11,25),(11,23),(15,23),(15,17),(11,17)])
private def xXiH : List (ℕ × ℕ) := rotH 1 (polyPtsH [(27,26),(31,26),(31,31),(27,31)])
private theorem xInner_loops_ok :
    (xAlH.length % 2 = 0 ∧ 6 ≤ xAlH.length ∧ chkAllH xAlH.length xAlH = true) ∧
    (xBeH.length % 2 = 0 ∧ 6 ≤ xBeH.length ∧ chkAllH xBeH.length xBeH = true) ∧
    (xGaH.length % 2 = 0 ∧ 6 ≤ xGaH.length ∧ chkAllH xGaH.length xGaH = true) ∧
    (xDeH.length % 2 = 0 ∧ 6 ≤ xDeH.length ∧ chkAllH xDeH.length xDeH = true) ∧
    (xXiH.length % 2 = 0 ∧ 6 ≤ xXiH.length ∧ chkAllH xXiH.length xXiH = true) := by
  decide
private def xAlLoop : GridLoop := mkHalfLoop xAlH xInner_loops_ok.1.1 xInner_loops_ok.1.2.1 xInner_loops_ok.1.2.2
private def xBeLoop : GridLoop := mkHalfLoop xBeH xInner_loops_ok.2.1.1 xInner_loops_ok.2.1.2.1 xInner_loops_ok.2.1.2.2
private def xGaLoop : GridLoop :=
  mkHalfLoop xGaH xInner_loops_ok.2.2.1.1 xInner_loops_ok.2.2.1.2.1 xInner_loops_ok.2.2.1.2.2
private def xDeLoop : GridLoop :=
  mkHalfLoop xDeH xInner_loops_ok.2.2.2.1.1 xInner_loops_ok.2.2.2.1.2.1 xInner_loops_ok.2.2.2.1.2.2
private def xXiLoop : GridLoop :=
  mkHalfLoop xXiH xInner_loops_ok.2.2.2.2.1 xInner_loops_ok.2.2.2.2.2.1 xInner_loops_ok.2.2.2.2.2.2
private theorem xInner_bboxes :
    checkInBBoxH xAlH 15 25 28 46 = true ∧ checkInBBoxH xBeH 32 42 28 46 = true ∧
    checkInBBoxH xGaH 33 46 15 25 = true ∧ checkInBBoxH xDeH 11 26 15 25 = true ∧
    checkInBBoxH xXiH 27 31 26 31 = true ∧
    xBeH.all (fun p => xXiH.all fun q => Nat.ble 2 (manhH p q)) = true := by
  decide
-- The 5 verified local tile tables (CROSSOVER, PASS_THROUGH, TAP_POS, TAP_NEG, TOP_3CLAUSE_CAP)
private def xClauses : List ((ℤ × ℤ) × List (Fin 9 × Bool)) :=
  [ ((23, 91), [(4, true), (0, false), (2, false)]), ((23, 89), [(4, false), (0, true)]),
    ((53, 91), [(4, false), (2, true)]), ((91, 91), [(5, true), (1, true), (2, false)]),
    ((91, 69), [(5, false), (1, false)]), ((61, 91), [(5, false), (2, true)]),
    ((91, 23), [(6, true), (1, true), (3, true)]), ((91, 57), [(6, false), (1, false)]),
    ((69, 23), [(6, false), (3, false)]), ((23, 23), [(7, true), (0, false), (3, true)]),
    ((23, 57), [(7, false), (0, true)]), ((25, 23), [(7, false), (3, false)]),
    ((57, 71), [(4, false), (5, false)]), ((83, 57), [(5, false), (6, false)]),
    ((59, 43), [(6, false), (7, false)]), ((43, 57), [(7, false), (4, false)]),
    ((57, 69), [(4, true), (5, true), (8, false)]), ((59, 45), [(8, true), (6, true), (7, true)]) ]
private def passClauses : List ((ℤ × ℤ) × List (Fin 6 × Bool)) :=
  [ ((23, 31), [(0, false), (4, true)]), ((23, 33), [(0, true), (4, false)]),
    ((55, 33), [(4, false), (5, false)]), ((55, 31), [(4, true), (5, true)]),
    ((91, 33), [(5, false), (1, false)]), ((91, 31), [(5, true), (1, true)]) ]
private def tapPosClauses : List ((ℤ × ℤ) × List (Fin 6 × Bool)) :=
  passClauses ++ [((63, 91), [(5, false), (2, false)]), ((65, 91), [(5, true), (2, true)])]
private def tapNegClauses : List ((ℤ × ℤ) × List (Fin 6 × Bool)) :=
  passClauses ++ [((31, 91), [(4, false), (2, false)]), ((33, 91), [(4, true), (2, true)])]
private def capClauses : List ((ℤ × ℤ) × List (Fin 8 × Bool)) :=
  [ ((25, 23), [(0, false), (3, false)]), ((27, 23), [(0, true), (3, true)]),
    ((25, 51), [(3, false), (6, false)]), ((27, 51), [(3, true), (6, true)]),
    ((143, 23), [(1, false), (4, true)]), ((141, 23), [(1, true), (4, false)]),
    ((265, 23), [(2, false), (5, true)]), ((263, 23), [(2, true), (5, false)]),
    ((263, 51), [(5, false), (7, false)]), ((265, 51), [(5, true), (7, true)]),
    ((171, 61), [(6, true), (4, false), (7, false)]) ]
private def tapRectSpec (k : Fin 6) : ℤ × ℤ × ℕ × ℕ :=
  match k.val with
  | 0 => (-16, 22, 16, 35) | 1 => (98, 22, 16, 35) | 2 => (22, 98, 35, 16)
  | 3 => (22, -16, 35, 16) | 4 => (30, 30, 9, 27) | _ => (62, 30, 11, 27)
private def capRectSpec (k : Fin 8) : ℤ × ℤ × ℕ × ℕ :=
  match k.val with
  | 0 => (22, -16, 35, 16) | 1 => (136, -16, 35, 16) | 2 => (250, -16, 35, 16) | 3 => (24, 30, 28, 7)
  | 4 => (140, 30, 31, 12) | 5 => (262, 30, 28, 7) | 6 => (24, 58, 70, 8) | _ => (178, 58, 70, 8)
private def xInnerH (k : Fin 5) : List (ℕ × ℕ) :=
  match k.val with | 0 => xAlH | 1 => xBeH | 2 => xGaH | 3 => xDeH | _ => xXiH
private def xInnerLoop (k : Fin 5) : GridLoop :=
  match k.val with | 0 => xAlLoop | 1 => xBeLoop | 2 => xGaLoop | 3 => xDeLoop | _ => xXiLoop
private theorem xInnerLoop_pts (k : Fin 5) : (xInnerLoop k).pts = (xInnerH k).map liftHalf := by
  fin_cases k <;> rfl
private theorem all_tiles_geometry_and_truth_tables :
    (xClauses.all fun cl => (List.finRange 4).all fun p =>
      let s := tapRectSpec ⟨p.val, by omega⟩; let lid : Fin 9 := ⟨p.val, by omega⟩
      rectClauseCheck s.1 s.2.1 s.2.2.1 s.2.2.2 cl.1
        (cl.2.any fun lp => lp.1 == lid && lp.2 == false) (cl.2.any fun lp => lp.1 == lid && lp.2 == true)) = true ∧
    ((List.finRange 5).all fun k => let hs := xInnerH k; let lid : Fin 9 := ⟨k.val + 4, by omega⟩
      xClauses.all fun cl => checkClauseHalf cl.1 hs
        (cl.2.any fun lp => lp.1 == lid && lp.2 == false) (cl.2.any fun lp => lp.1 == lid && lp.2 == true)) = true ∧
    ((passClauses ++ tapPosClauses ++ tapNegClauses).all fun cl => (List.finRange 6).all fun k =>
      let s := tapRectSpec k
      rectClauseCheck s.1 s.2.1 s.2.2.1 s.2.2.2 cl.1
        (cl.2.any fun lp => lp.1 == k && lp.2 == false) (cl.2.any fun lp => lp.1 == k && lp.2 == true)) = true ∧
    (capClauses.all fun cl => (List.finRange 8).all fun k =>
      let s := capRectSpec k
      rectClauseCheck s.1 s.2.1 s.2.2.1 s.2.2.2 cl.1
        (cl.2.any fun lp => lp.1 == k && lp.2 == false) (cl.2.any fun lp => lp.1 == k && lp.2 == true)) = true ∧
    ((passClauses ++ tapPosClauses ++ tapNegClauses).all fun cl =>
      decide (23 ≤ cl.1.1 ∧ cl.1.1 ≤ 91 ∧ 23 ≤ cl.1.2 ∧ cl.1.2 ≤ 91) && cl.2.all fun x => x.1 != 3) = true ∧
    (passClauses.all fun cl => cl.2.all fun x => x.1 != 2) = true ∧
    (xClauses.all fun cl => decide (23 ≤ cl.1.1 ∧ cl.1.1 ≤ 91 ∧ 23 ≤ cl.1.2 ∧ cl.1.2 ≤ 91)) = true ∧
    (capClauses.all fun cl => decide (25 ≤ cl.1.1 ∧ cl.1.1 ≤ 265 ∧ 23 ≤ cl.1.2 ∧ cl.1.2 ≤ 61)) = true := by
  decide
private def env6 (a1 a2 b1 b2 h1 h2 : Bool) (k : Fin 6) : Bool :=
  match k.val with | 0 => a1 | 1 => a2 | 2 => b1 | 3 => b2 | 4 => h1 | _ => h2
private def env8 (l0 l1 l2 p0 p1 p2 a0 a2 : Bool) (k : Fin 8) : Bool :=
  match k.val with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => p0 | 4 => p1 | 5 => p2 | 6 => a0 | _ => a2
private def env9 (a1 a2 b1 b2 al be ga de xi : Bool) (k : Fin 9) : Bool :=
  match k.val with | 0 => a1 | 1 => a2 | 2 => b1 | 3 => b2 | 4 => al | 5 => be | 6 => ga | 7 => de | _ => xi
private theorem all_tiles_truth_tables :
    (∀ a1 b1 : Bool, ∃ al be ga de xi : Bool,
      let env := env9 a1 a1 b1 b1 al be ga de xi
      xClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true) ∧
    (∀ a1 a2 b1 b2 al be ga de xi : Bool,
      let env := env9 a1 a2 b1 b2 al be ga de xi
      xClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true → a2 = a1 ∧ b2 = b1) ∧
    (∀ b : Bool,
      let env := env6 b b false false b (!b)
      passClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true) ∧
    (∀ b neg : Bool,
      let cs := if neg then tapNegClauses else tapPosClauses
      let env := env6 b b (if neg then !b else b) false b (!b)
      cs.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true) ∧
    (∀ a1 a2 b1 b2 h1 h2 : Bool,
      let env := env6 a1 a2 b1 b2 h1 h2
      (passClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true → a2 = a1) ∧
      (tapPosClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true → a2 = a1 ∧ b1 = a1) ∧
      (tapNegClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true → a2 = a1 ∧ b1 = !a1)) ∧
    (∀ l0 l1 l2 : Bool, (l0 = true ∨ l1 = false ∨ l2 = true) →
      ∃ p0 p1 p2 a0 a2 : Bool,
        let env := env8 l0 l1 l2 p0 p1 p2 a0 a2
        capClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true) ∧
    (∀ l0 l1 l2 p0 p1 p2 a0 a2 : Bool,
      let env := env8 l0 l1 l2 p0 p1 p2 a0 a2
      capClauses.all (fun cl => cl.2.any fun lp => env lp.1 == lp.2) = true → (l0 = true ∨ l1 = false ∨ l2 = true)) :=
        by
  decide
private def colLit {n : ℕ} (φ : GJS3SAT n) (c : Fin (3 * φ.length)) : GJS2Lit n :=
  let cl := φ[c.val / 3]'(by omega)
  if c.val % 3 = 0 then cl.1 else if c.val % 3 = 1 then cl.2.1 else cl.2.2
private def colWantNeg {n : ℕ} (φ : GJS3SAT n) (c : Fin (3 * φ.length)) : Bool :=
  let ℓ := colLit φ c; if c.val % 3 = 1 then !ℓ.neg else ℓ.neg
private inductive GridLoopTag (n m : ℕ) where
  | hPort (r : Fin n) (c : Fin (3 * m + 1))
  | vPort (r : Fin n) (c : Fin (3 * m))
  | tileTap (r : Fin n) (c : Fin (3 * m)) (k : Fin 2)
  | tileCross (r : Fin n) (c : Fin (3 * m)) (k : Fin 5)
  | cap (j : Fin m) (k : Fin 5)
  deriving DecidableEq
private def tagBBox {n : ℕ} (m : ℕ) : GridLoopTag n m → ℤ × ℤ × ℤ × ℤ
  | .hPort r c => shiftBBox (114 * (c.val : ℤ)) (114 * (r.val : ℤ)) (-16, 16, 22, 92)
  | .vPort r c => shiftBBox (114 * (c.val : ℤ)) (114 * ((r.val + 1 : ℕ) : ℤ)) (22, 92, -16, 16)
  | .tileTap r c k =>
    let dx : ℤ := 114 * (c.val : ℤ); let dy : ℤ := 114 * (r.val : ℤ)
    match k.val with | 0 => shiftBBox dx dy (30, 48, 30, 84) | _ => shiftBBox dx dy (62, 84, 30, 84)
  | .tileCross r c k =>
    let dx : ℤ := 114 * (c.val : ℤ); let dy : ℤ := 114 * (r.val : ℤ)
    match k.val with
    | 0 => shiftBBox dx dy (30, 50, 56, 92) | 1 => shiftBBox dx dy (64, 84, 56, 92)
    | 2 => shiftBBox dx dy (66, 92, 30, 50) | 3 => shiftBBox dx dy (22, 52, 30, 50)
    | _ => shiftBBox dx dy (54, 62, 52, 62)
  | .cap j k =>
    let dx : ℤ := 342 * (j.val : ℤ); let dy : ℤ := 114 * (n : ℤ)
    let s := capRectSpec ⟨k.val + 3, by omega⟩
    shiftBBox dx dy (s.1, s.1 + 2 * (s.2.2.1 : ℤ), s.2.1, s.2.1 + 2 * (s.2.2.2 : ℤ))
private def tileLoopOfTag {n : ℕ} (m : ℕ) : GridLoopTag n m → GridLoop × (ℤ × ℤ × ℤ × ℤ)
  | t@(.hPort r c) =>
    (mkRectLoop (-16 + 114 * (c.val : ℤ)) (22 + 114 * (r.val : ℤ)) 16 35 (by omega) (by omega), tagBBox m t)
  | t@(.vPort r c) =>
    (mkRectLoop (22 + 114 * (c.val : ℤ)) (-16 + 114 * ((r.val + 1 : ℕ) : ℤ)) 35 16 (by omega) (by omega), tagBBox m t)
  | t@(.tileTap r c k) =>
    let dx : ℤ := 114 * (c.val : ℤ); let dy : ℤ := 114 * (r.val : ℤ)
    (match k.val with
     | 0 => mkRectLoop (30 + dx) (30 + dy) 9 27 (by omega) (by omega)
     | _ => mkRectLoop (62 + dx) (30 + dy) 11 27 (by omega) (by omega), tagBBox m t)
  | t@(.tileCross r c k) =>
    ((xInnerLoop k).shift (114 * (c.val : ℤ)) (114 * (r.val : ℤ)), tagBBox m t)
  | t@(.cap j k) =>
    let dx : ℤ := 342 * (j.val : ℤ); let dy : ℤ := 114 * (n : ℤ)
    let s := capRectSpec ⟨k.val + 3, by omega⟩
    (mkRectLoop (s.1 + dx) (s.2.1 + dy) s.2.2.1 s.2.2.2
      (by fin_cases k <;> decide) (by fin_cases k <;> decide), tagBBox m t)
private theorem tileLoopOfTag_inBBox {n : ℕ} (m : ℕ) (t : GridLoopTag n m) :
    ∀ p ∈ (tileLoopOfTag m t).1.pts, inBBox p (tagBBox m t) := by
  have hsh : ∀ (dx dy : ℤ) (L : GridLoop) (bb : ℤ × ℤ × ℤ × ℤ),
      (∀ p ∈ L.pts, inBBox p bb) → ∀ p ∈ (L.shift dx dy).pts, inBBox p (shiftBBox dx dy bb) := by
    intro dx dy L bb hL p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have := hL q hq; simp only [inBBox, shiftBBox] at this ⊢; omega
  have hrb : ∀ (x0 y0 dx dy : ℤ) (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h),
      ∀ p ∈ (mkRectLoop (x0 + dx) (y0 + dy) w h hw hh).pts,
        inBBox p (shiftBBox dx dy (x0, x0 + 2 * (w : ℤ), y0, y0 + 2 * (h : ℤ))) := by
    intro x0 y0 dx dy w h hw hh p hp
    have := rectPts_inBBox (x0 + dx) (y0 + dy) w h p hp; simp only [inBBox, shiftBBox] at this ⊢; omega
  cases t with
  | hPort r c => exact hrb (-16) 22 _ _ 16 35 (by omega) (by omega)
  | vPort r c => exact hrb 22 (-16) _ _ 35 16 (by omega) (by omega)
  | tileTap r c k =>
    fin_cases k
    · exact hrb 30 30 _ _ 9 27 (by omega) (by omega)
    · exact hrb 62 30 _ _ 11 27 (by omega) (by omega)
  | tileCross r c k =>
    fin_cases k
    · exact hsh _ _ _ _ (checkInBBoxH_sound _ 15 25 28 46 xInner_bboxes.1)
    · exact hsh _ _ _ _ (checkInBBoxH_sound _ 32 42 28 46 xInner_bboxes.2.1)
    · exact hsh _ _ _ _ (checkInBBoxH_sound _ 33 46 15 25 xInner_bboxes.2.2.1)
    · exact hsh _ _ _ _ (checkInBBoxH_sound _ 11 26 15 25 xInner_bboxes.2.2.2.1)
    · exact hsh _ _ _ _ (checkInBBoxH_sound _ 27 31 26 31 xInner_bboxes.2.2.2.2.1)
  | cap j k => exact hrb _ _ _ _ _ _ (by fin_cases k <;> decide) (by fin_cases k <;> decide)
private def activeTags {n : ℕ} (φ : GJS3SAT n) : List (GridLoopTag n φ.length) :=
  let m := φ.length
  ((List.finRange n).flatMap fun r => (List.finRange (3 * m + 1)).map fun c => GridLoopTag.hPort r c) ++
  ((List.finRange n).flatMap fun r => (List.finRange (3 * m)).map fun c => GridLoopTag.vPort r c) ++
  ((List.finRange n).flatMap fun r => (List.finRange (3 * m)).flatMap fun c =>
    if r.val ≤ (colLit φ c).var.val then (List.finRange 2).map fun k => GridLoopTag.tileTap r c k
    else (List.finRange 5).map fun k => GridLoopTag.tileCross r c k) ++
  ((List.finRange m).flatMap fun j => (List.finRange 5).map fun k => GridLoopTag.cap j k)
private def tagInActive {n : ℕ} (φ : GJS3SAT n) : GridLoopTag n φ.length → Prop
  | .hPort _ _ => True | .vPort _ _ => True | .cap _ _ => True
  | .tileTap r c _ => r.val ≤ (colLit φ c).var.val
  | .tileCross r c _ => (colLit φ c).var.val < r.val
private theorem mem_activeTags_iff {n : ℕ} (φ : GJS3SAT n) (t : GridLoopTag n φ.length) :
    t ∈ activeTags φ ↔ tagInActive φ t := by
  unfold activeTags tagInActive
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  cases t with
  | hPort r c => exact ⟨fun _ => trivial, fun _ => Or.inl (Or.inl (Or.inl ⟨r, c, rfl⟩))⟩
  | vPort r c => exact ⟨fun _ => trivial, fun _ => Or.inl (Or.inl (Or.inr ⟨r, c, rfl⟩))⟩
  | cap j k => exact ⟨fun _ => trivial, fun _ => Or.inr ⟨j, k, rfl⟩⟩
  | tileTap r c k =>
    constructor
    · rintro (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨r', c', h⟩) | ⟨_, _, h⟩)
      · cases h
      · cases h
      · split_ifs at h with hle
        · rcases List.mem_map.mp h with ⟨_, _, heq⟩; injection heq with hr hc _; subst hr; subst hc; exact hle
        · rcases List.mem_map.mp h with ⟨_, _, heq⟩; cases heq
      · cases h
    · intro hle; exact Or.inl (Or.inr ⟨r, c, by simp [hle]⟩)
  | tileCross r c k =>
    constructor
    · rintro (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨r', c', h⟩) | ⟨_, _, h⟩)
      · cases h
      · cases h
      · split_ifs at h with hle
        · rcases List.mem_map.mp h with ⟨_, _, heq⟩; cases heq
        · rcases List.mem_map.mp h with ⟨_, _, heq⟩; injection heq with hr hc _; subst hr; subst hc; omega
      · cases h
    · intro hgt; exact Or.inl (Or.inr ⟨r, c, by simp [show ¬ (r.val ≤ (colLit φ c).var.val) by omega]⟩)
private theorem activeTags_nodup {n : ℕ} (φ : GJS3SAT n) : (activeTags φ).Nodup := by
  have hfm : ∀ {α β : Type} (xs : List α) (g : α → List β),
      xs.Nodup → (∀ x ∈ xs, (g x).Nodup) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z, z ∈ g x → z ∉ g y) → (xs.flatMap g).Nodup := by
    intro α β xs g hnd hi hd; induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hi x List.mem_cons_self, ih hnd.2 (fun y hy => hi y (List.mem_cons_of_mem _ hy))
        (fun y hy z hz hne w hw => hd y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz) hne w hw),
        fun a ha b hb heq => by
          subst heq; rcases List.mem_flatMap.mp hb with ⟨y, hy, hay⟩
          exact hd x List.mem_cons_self y (List.mem_cons_of_mem _ hy) (fun h => hnd.1 (h ▸ hy)) a ha hay⟩
  unfold activeTags
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact hfm _ _ (List.nodup_finRange n) (fun _ _ => (List.nodup_finRange _).map fun _ _ h => by injection h)
      (fun _ _ _ _ hne _ h1 h2 =>
        by rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _,
          h⟩; injection h with hr; exact hne hr.symm)
  · exact hfm _ _ (List.nodup_finRange n) (fun _ _ => (List.nodup_finRange _).map fun _ _ h => by injection h)
      (fun _ _ _ _ hne _ h1 h2 =>
        by rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _,
          h⟩; injection h with hr; exact hne hr.symm)
  · intro a h1 b h2 heq; subst heq; rcases List.mem_flatMap.mp h1 with ⟨_, _, hm1⟩
    rcases List.mem_map.mp hm1 with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp h2 with ⟨_, _, hm2⟩; rcases List.mem_map.mp hm2 with ⟨_, _, h⟩; cases h
  · exact hfm _ _ (List.nodup_finRange n)
      (fun r _ => hfm _ _ (List.nodup_finRange _)
        (fun c _ => by split_ifs <;> exact (List.nodup_finRange _).map fun _ _ h => by injection h)
        (fun _ _ _ _ hne _ h1 h2 => by
          split_ifs at h1 h2
          · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _, h⟩
            injection h with _ hc _; exact hne hc.symm
          · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _, h⟩; cases h
          · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _, h⟩; cases h
          · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _, h⟩
            injection h with _ hc _; exact hne hc.symm))
      (fun _ _ _ _ hne _ h1 h2 => by
        rcases List.mem_flatMap.mp h1 with ⟨_, _, hm1⟩; rcases List.mem_flatMap.mp h2 with ⟨_, _, hm2⟩
        split_ifs at hm1 hm2
        · rcases List.mem_map.mp hm1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hm2 with ⟨_, _, h⟩
          injection h with hr _ _; exact hne hr.symm
        · rcases List.mem_map.mp hm1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hm2 with ⟨_, _, h⟩; cases h
        · rcases List.mem_map.mp hm1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hm2 with ⟨_, _, h⟩; cases h
        · rcases List.mem_map.mp hm1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hm2 with ⟨_, _, h⟩
          injection h with hr _ _; exact hne hr.symm)
  · intro a h1 b h2 heq; subst heq; rcases List.mem_flatMap.mp h2 with ⟨_, _, hm2⟩
    rcases List.mem_flatMap.mp hm2 with ⟨_, _, hm3⟩
    rcases List.mem_append.mp h1 with ha | ha <;>
      (rcases List.mem_flatMap.mp ha with ⟨_, _, h⟩; rcases List.mem_map.mp h with ⟨_, _, rfl⟩;
       split_ifs at hm3 <;> (rcases List.mem_map.mp hm3 with ⟨_, _, heq⟩; cases heq))
  · exact hfm _ _ (List.nodup_finRange φ.length) (fun _ _ => (List.nodup_finRange 5).map fun _ _ h => by injection h)
      (fun _ _ _ _ hne _ h1 h2 =>
        by rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp h2 with ⟨_, _,
          h⟩; injection h with hj; exact hne hj.symm)
  · intro a h1 b h2 heq; subst heq; rcases List.mem_flatMap.mp h2 with ⟨_, _, hm2⟩
    rcases List.mem_map.mp hm2 with ⟨_, _, rfl⟩
    rcases List.mem_append.mp h1 with ha | hc
    · rcases List.mem_append.mp ha with h | h <;>
        (rcases List.mem_flatMap.mp h with ⟨_, _, hm⟩; rcases List.mem_map.mp hm with ⟨_, _, heq⟩; cases heq)
    · rcases List.mem_flatMap.mp hc with ⟨_, _, hm⟩; rcases List.mem_flatMap.mp hm with ⟨_, _, hm'⟩
      split_ifs at hm' <;> (rcases List.mem_map.mp hm' with ⟨_, _, heq⟩; cases heq)
private theorem activeTags_inter_sep {n : ℕ} (φ : GJS3SAT n)
    (t₁ t₂ : GridLoopTag n φ.length) (h1 : tagInActive φ t₁) (h2 : tagInActive φ t₂) (hne : t₁ ≠ t₂) :
    ∀ p ∈ (tileLoopOfTag φ.length t₁).1.pts, ∀ q ∈ (tileLoopOfTag φ.length t₂).1.pts, 8 ≤ sqDistZ p q := by
  intro p hp q hq; have hb1 := tileLoopOfTag_inBBox φ.length t₁ p hp
  have hb2 := tileLoopOfTag_inBBox φ.length t₂ q hq; let go := @sqDistZ_ge_of_bbox_gap p q _ _ hb1 hb2
  cases t₁ with
  | hPort r₁ c₁ => cases t₂ with
    | hPort r₂ c₂ =>
      have h' : r₁.val ≠ r₂.val ∨ c₁.val ≠ c₂.val := by
        by_contra h; push Not at h; exact hne (by rw [Fin.ext h.1, Fin.ext h.2])
      exact go (by simp only [tagBBox, shiftBBox]; rcases h' with h | h <;> omega)
    | vPort _ _ => exact go (by simp only [tagBBox, shiftBBox]; omega)
    | tileTap _ _ k₂ => fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | tileCross _ _ k₂ => fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | cap _ k₂ => have := r₁.isLt; fin_cases k₂ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
  | vPort r₁ c₁ => cases t₂ with
    | hPort _ _ => exact go (by simp only [tagBBox, shiftBBox]; omega)
    | vPort r₂ c₂ =>
      have h' : r₁.val ≠ r₂.val ∨ c₁.val ≠ c₂.val := by
        by_contra h; push Not at h; exact hne (by rw [Fin.ext h.1, Fin.ext h.2])
      exact go (by simp only [tagBBox, shiftBBox]; rcases h' with h | h <;> omega)
    | tileTap _ _ k₂ => fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | tileCross _ _ k₂ => fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | cap _ k₂ => have := r₁.isLt; fin_cases k₂ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
  | tileTap r₁ c₁ k₁ => cases t₂ with
    | hPort _ _ => fin_cases k₁ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | vPort _ _ => fin_cases k₁ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | tileTap r₂ c₂ k₂ =>
      have h' : r₁.val ≠ r₂.val ∨ c₁.val ≠ c₂.val ∨ k₁.val ≠ k₂.val := by
        by_contra h; push Not at h; exact hne (by rw [Fin.ext h.1, Fin.ext h.2.1, Fin.ext h.2.2])
      fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; rcases h' with h | h | h <;> omega)
    | tileCross r₂ c₂ k₂ =>
      have h' : r₁.val ≠ r₂.val ∨ c₁.val ≠ c₂.val := by
        by_contra h; push Not at h; have h1' : r₁.val ≤ (colLit φ c₁).var.val := h1
        have h2' : (colLit φ c₂).var.val < r₂.val := h2; rw [Fin.ext h.2] at h1'; omega
      fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; rcases h' with h | h <;> omega)
    | cap _ k₂ =>
      have := r₁.isLt
      fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
  | tileCross r₁ c₁ k₁ => cases t₂ with
    | hPort _ _ => fin_cases k₁ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | vPort _ _ => fin_cases k₁ <;> exact go (by simp only [tagBBox, shiftBBox]; omega)
    | tileTap r₂ c₂ k₂ =>
      have h' : r₁.val ≠ r₂.val ∨ c₁.val ≠ c₂.val := by
        by_contra h; push Not at h; have h1' : (colLit φ c₁).var.val < r₁.val := h1
        have h2' : r₂.val ≤ (colLit φ c₂).var.val := h2; rw [Fin.ext h.2] at h1'; omega
      fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; rcases h' with h | h <;> omega)
    | tileCross r₂ c₂ k₂ =>
      by_cases hs : r₁ = r₂ ∧ c₁ = c₂
      · rcases hs with ⟨rfl, rfl⟩; have hk : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
        fin_cases k₁ <;> fin_cases k₂
        all_goals first
          | exact absurd rfl hk | exact go (by simp only [tagBBox, shiftBBox]; omega)
          | ( simp only [tileLoopOfTag, GridLoop.shift, xInnerLoop, xBeLoop, xXiLoop, mkHalfLoop] at hp hq
              rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
              rcases List.mem_map.mp hp0 with ⟨ph, hph, rfl⟩; rcases List.mem_map.mp hq0 with ⟨qh, hqh, rfl⟩
              have hsh : sqDistZ ((liftHalf ph).1 + 114 * (c₁.val : ℤ), (liftHalf ph).2 + 114 * (r₁.val : ℤ))
                  ((liftHalf qh).1 + 114 * (c₁.val : ℤ), (liftHalf qh).2 + 114 * (r₁.val : ℤ)) =
                  sqDistZ (liftHalf ph) (liftHalf qh) := by unfold sqDistZ; ring
              rw [hsh]; first
                | exact (sqDistZ_liftHalf_of_manh ph qh).2 (Nat.le_of_ble_eq_true
                    (List.all_eq_true.mp (List.all_eq_true.mp xInner_bboxes.2.2.2.2.2 ph hph) qh hqh))
                | ( have h := (sqDistZ_liftHalf_of_manh qh ph).2 (Nat.le_of_ble_eq_true
                      (List.all_eq_true.mp (List.all_eq_true.mp xInner_bboxes.2.2.2.2.2 qh hqh) ph hph))
                    unfold sqDistZ at h ⊢; linarith ) )
      · have h' : r₁.val ≠ r₂.val ∨ c₁.val ≠ c₂.val := by
          by_contra h; push Not at h; exact hs ⟨Fin.ext h.1, Fin.ext h.2⟩
        fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, shiftBBox]; rcases h' with h | h <;> omega)
    | cap _ k₂ =>
      have := r₁.isLt
      fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
  | cap j₁ k₁ => cases t₂ with
    | hPort r₂ _ => have := r₂.isLt; fin_cases k₁ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
    | vPort r₂ _ => have := r₂.isLt; fin_cases k₁ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
    | tileTap r₂ _ k₂ =>
      have := r₂.isLt
      fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
    | tileCross r₂ _ k₂ =>
      have := r₂.isLt
      fin_cases k₁ <;> fin_cases k₂ <;> exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; omega)
    | cap j₂ k₂ =>
      have h' : j₁.val ≠ j₂.val ∨ k₁.val ≠ k₂.val := by
        by_contra h; push Not at h; exact hne (by rw [Fin.ext h.1, Fin.ext h.2])
      fin_cases k₁ <;> fin_cases k₂ <;>
        exact go (by simp only [tagBBox, capRectSpec, shiftBBox]; rcases h' with h | h <;> omega)
private def tileTapTag {n : ℕ} (φ : GJS3SAT n) (r : Fin n) (c : Fin (3 * φ.length)) (k : Fin 6) :
    GridLoopTag n φ.length :=
  match k with
  | ⟨0, _⟩ => .hPort r ⟨c.val, by omega⟩ | ⟨1, _⟩ => .hPort r ⟨c.val + 1, by omega⟩
  | ⟨2, _⟩ => .vPort r c | ⟨3, _⟩ => .vPort ⟨r.val - 1, by omega⟩ c
  | ⟨4, _⟩ => .tileTap r c ⟨0, by omega⟩ | ⟨5, _⟩ => .tileTap r c ⟨1, by omega⟩
private def tileCrossTag {n : ℕ} (φ : GJS3SAT n) (r : Fin n) (c : Fin (3 * φ.length)) (k : Fin 9) :
    GridLoopTag n φ.length :=
  match k with
  | ⟨0, _⟩ => .hPort r ⟨c.val, by omega⟩ | ⟨1, _⟩ => .hPort r ⟨c.val + 1, by omega⟩
  | ⟨2, _⟩ => .vPort r c | ⟨3, _⟩ => .vPort ⟨r.val - 1, by omega⟩ c
  | ⟨4, _⟩ => .tileCross r c ⟨0, by omega⟩ | ⟨5, _⟩ => .tileCross r c ⟨1, by omega⟩
  | ⟨6, _⟩ => .tileCross r c ⟨2, by omega⟩ | ⟨7, _⟩ => .tileCross r c ⟨3, by omega⟩
  | ⟨8, _⟩ => .tileCross r c ⟨4, by omega⟩
private def capTag {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) (j : Fin φ.length) (k : Fin 8) :
    GridLoopTag n φ.length :=
  match k with
  | ⟨0, _⟩ => .vPort ⟨n - 1, by omega⟩ ⟨3 * j.val, by omega⟩
  | ⟨1, _⟩ => .vPort ⟨n - 1, by omega⟩ ⟨3 * j.val + 1, by omega⟩
  | ⟨2, _⟩ => .vPort ⟨n - 1, by omega⟩ ⟨3 * j.val + 2, by omega⟩
  | ⟨3, _⟩ => .cap j ⟨0, by omega⟩ | ⟨4, _⟩ => .cap j ⟨1, by omega⟩
  | ⟨5, _⟩ => .cap j ⟨2, by omega⟩ | ⟨6, _⟩ => .cap j ⟨3, by omega⟩
  | ⟨7, _⟩ => .cap j ⟨4, by omega⟩
private def tapCellClauses {n : ℕ} (φ : GJS3SAT n) (r : Fin n) (c : Fin (3 * φ.length)) :
    List ((ℤ × ℤ) × List (Fin 6 × Bool)) :=
  if r.val < (colLit φ c).var.val then passClauses
  else if colWantNeg φ c then tapNegClauses else tapPosClauses
private def activeClauseSpecs {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) :
    List ((ℤ × ℤ) × List (GridLoopTag n φ.length × Bool)) :=
  ((List.finRange n).flatMap fun r => (List.finRange (3 * φ.length)).flatMap fun c =>
    let dx : ℤ := 114 * (c.val : ℤ); let dy : ℤ := 114 * (r.val : ℤ)
    if r.val ≤ (colLit φ c).var.val then
      (tapCellClauses φ r c).map fun cl => ((cl.1.1 + dx, cl.1.2 + dy), cl.2.map fun lp =>
        (tileTapTag φ r c lp.1, lp.2))
    else
      xClauses.map fun cl => ((cl.1.1 + dx, cl.1.2 + dy), cl.2.map fun lp => (tileCrossTag φ r c lp.1, lp.2))) ++
  ((List.finRange φ.length).flatMap fun j =>
    let dx : ℤ := 342 * (j.val : ℤ); let dy : ℤ := 114 * (n : ℤ)
    capClauses.map fun cl => ((cl.1.1 + dx, cl.1.2 + dy), cl.2.map fun lp => (capTag hn φ j lp.1, lp.2)))
private theorem shift_clause_incidence (dx dy : ℤ) (q0 : ℤ × ℤ) (L0 : GridLoop) (wantF wantT : Bool)
    (h0 : (wantF = true → ∃ i : Fin L0.pts.length, decide (i.val % 2 = 1) = false ∧
      sqDist4x q0 L0.pts[i.val] (L0.nextPt i) = 196) ∧
      (wantT = true → ∃ i : Fin L0.pts.length, decide (i.val % 2 = 1) = true ∧
        sqDist4x q0 L0.pts[i.val] (L0.nextPt i) = 196) ∧
      (∀ i : Fin L0.pts.length, 196 ≤ sqDist4x q0 L0.pts[i.val] (L0.nextPt i) ∧
        ((if decide (i.val % 2 = 1) then wantT else wantF) = false → 212 ≤ sqDist4x q0 L0.pts[i.val] (L0.nextPt i)))) :
    let L := L0.shift dx dy; let q := (q0.1 + dx, q0.2 + dy)
    (wantF = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = false ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (wantT = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = true ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length, 196 ≤ sqDist4x q L.pts[i.val] (L.nextPt i) ∧
      ((if decide (i.val % 2 = 1) then wantT else wantF) = false → 212 ≤ sqDist4x q L.pts[i.val] (L.nextPt i))) := by
  intro L q
  have hlen : L.pts.length = L0.pts.length := List.length_map ..
  have hsq : ∀ i : Fin L.pts.length,
      sqDist4x q L.pts[i.val] (L.nextPt i) = sqDist4x q0 L0.pts[i.val] (L0.nextPt ⟨i.val, hlen ▸ i.isLt⟩) := by
    intro i; unfold GridLoop.nextPt L GridLoop.shift sqDist4x; simp only [List.getElem_map, List.length_map]
    dsimp only [q]; ring
  exact ⟨fun hf => by obtain ⟨i, hp, h196⟩ := h0.1 hf; exact ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, hp, by rw [hsq]; exact h196⟩,
         fun ht => by
           obtain ⟨i, hp, h196⟩ := h0.2.1 ht
           exact ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, hp, by rw [hsq]; exact h196⟩,
         fun i => by rw [hsq i]; exact h0.2.2 ⟨i.val, hlen ▸ i.isLt⟩⟩

-- Unified local-loop identity lemmas using mkRectLoop_shift (zero boilerplate!)
private theorem tileTap_loop_eq {n : ℕ} (φ : GJS3SAT n) (r : Fin n) (c : Fin (3 * φ.length)) (k : Fin 6)
    (hk3 : k.val = 3 → 1 ≤ r.val) :
    (tileLoopOfTag φ.length (tileTapTag φ r c k)).1 =
      (mkRectLoop (tapRectSpec k).1 (tapRectSpec k).2.1 (tapRectSpec k).2.2.1 (tapRectSpec k).2.2.2
        (by fin_cases k <;> decide) (by fin_cases k <;> decide)).shift (114 * (c.val : ℤ)) (114 * (r.val : ℤ)) := by
  rw [mkRectLoop_shift]
  fin_cases k
  · rfl
  · simp only [tileLoopOfTag, tileTapTag, tapRectSpec]; congr 1; push_cast; ring
  · simp only [tileLoopOfTag, tileTapTag, tapRectSpec]; congr 1; push_cast; ring
  · have hr1 := hk3 rfl
    have hsub : ((r.val - 1 + 1 : ℕ) : ℤ) = (r.val : ℤ) := by exact_mod_cast (by omega : r.val - 1 + 1 = r.val)
    simp only [tileLoopOfTag, tileTapTag, tapRectSpec]; congr 1; rw [hsub]
  · rfl
  · rfl
private theorem tileCross_port_eq {n : ℕ} (φ : GJS3SAT n) (r : Fin n) (c : Fin (3 * φ.length))
    (hr1 : 1 ≤ r.val) (p : Fin 4) :
    (tileLoopOfTag φ.length (tileCrossTag φ r c ⟨p.val, by omega⟩)).1 =
      (mkRectLoop (tapRectSpec ⟨p.val, by omega⟩).1 (tapRectSpec ⟨p.val, by omega⟩).2.1
        (tapRectSpec ⟨p.val, by omega⟩).2.2.1 (tapRectSpec ⟨p.val, by omega⟩).2.2.2
        (by fin_cases p <;> simp [tapRectSpec]) (by fin_cases p <;>
          simp [tapRectSpec])).shift (114 * (c.val : ℤ)) (114 * (r.val : ℤ)) := by
  have heq : tileCrossTag φ r c ⟨p.val, by omega⟩ = tileTapTag φ r c ⟨p.val, by omega⟩ := by fin_cases p <;> rfl
  rw [heq]; exact tileTap_loop_eq φ r c ⟨p.val, by omega⟩ (fun _ => hr1)
private theorem cap_loop_eq {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) (j : Fin φ.length) (k : Fin 8) :
    (tileLoopOfTag φ.length (capTag hn φ j k)).1 =
      (mkRectLoop (capRectSpec k).1 (capRectSpec k).2.1 (capRectSpec k).2.2.1 (capRectSpec k).2.2.2
        (by fin_cases k <;> decide) (by fin_cases k <;> decide)).shift (342 * (j.val : ℤ)) (114 * (n : ℤ)) := by
  rw [mkRectLoop_shift]
  have hn1 : ((n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
  fin_cases k
  · simp only [tileLoopOfTag, capTag, capRectSpec]; congr 1
    · push_cast; ring
    · rw [hn1]
  · simp only [tileLoopOfTag, capTag, capRectSpec]; congr 1
    · push_cast; ring
    · rw [hn1]
  · simp only [tileLoopOfTag, capTag, capRectSpec]; congr 1
    · push_cast; ring
    · rw [hn1]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

-- Unified clause-incidence theorem for EVERY clause cl ∈ activeClauseSpecs and EVERY active tag t!
private theorem activeClauseSpecs_valid_lits {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) :
    ∀ cl ∈ activeClauseSpecs hn φ, ∀ lp ∈ cl.2, tagInActive φ lp.1 := by
  intro cl hcl lp hlp; unfold activeClauseSpecs at hcl
  rcases List.mem_append.mp hcl with ht | hc
  · rcases List.mem_flatMap.mp ht with ⟨r, _, hr⟩; rcases List.mem_flatMap.mp hr with ⟨c, _, hc'⟩
    split_ifs at hc' with hle
    · rcases List.mem_map.mp hc' with ⟨_, _, rfl⟩; rcases List.mem_map.mp hlp with ⟨⟨k, _⟩, _, rfl⟩
      fin_cases k <;> simp [tileTapTag, tagInActive, hle]
    · rcases List.mem_map.mp hc' with ⟨_, _, rfl⟩; rcases List.mem_map.mp hlp with ⟨⟨k, _⟩, _, rfl⟩
      fin_cases k <;> simp [tileCrossTag, tagInActive, show (colLit φ c).var.val < r.val by omega]
  · rcases List.mem_flatMap.mp hc with ⟨j, _, hj⟩; rcases List.mem_map.mp hj with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hlp with ⟨⟨k, _⟩, _, rfl⟩; fin_cases k <;> trivial
private theorem tapRectSpec_ge_two (k : Fin 6) : 2 ≤ (tapRectSpec k).2.2.1 ∧ 2 ≤ (tapRectSpec k).2.2.2 := by
  fin_cases k <;> decide
private theorem clause_from_shift {n φ_len K : ℕ} (dx dy : ℤ) (q0 : ℤ × ℤ) (lits0 : List (Fin K × Bool))
    (tagOf : Fin K → GridLoopTag n φ_len) (k0 : Fin K) (L0 L : GridLoop)
    (t : GridLoopTag n φ_len) (cl : (ℤ × ℤ) × List (GridLoopTag n φ_len × Bool))
    (hcl_eq : cl = ((q0.1 + dx, q0.2 + dy), lits0.map fun lp => (tagOf lp.1, lp.2)))
    (ht_eq : t = tagOf k0) (hL_eq : L = L0.shift dx dy)
    (hinj : ∀ k₁ p₁, (k₁, p₁) ∈ lits0 → tagOf k₁ = tagOf k0 → k₁ = k0)
    (h0 : ((lits0.any fun lp => lp.1 == k0 && lp.2 == false) = true →
        ∃ i : Fin L0.pts.length, decide (i.val % 2 = 1) = false ∧ sqDist4x q0 L0.pts[i.val] (L0.nextPt i) = 196) ∧
      ((lits0.any fun lp => lp.1 == k0 && lp.2 == true) = true →
        ∃ i : Fin L0.pts.length, decide (i.val % 2 = 1) = true ∧ sqDist4x q0 L0.pts[i.val] (L0.nextPt i) = 196) ∧
      (∀ i : Fin L0.pts.length, 196 ≤ sqDist4x q0 L0.pts[i.val] (L0.nextPt i) ∧
        ((if decide (i.val % 2 = 1) then lits0.any fun lp => lp.1 == k0 && lp.2 == true
          else lits0.any fun lp => lp.1 == k0 && lp.2 == false) = false →
          212 ≤ sqDist4x q0 L0.pts[i.val] (L0.nextPt i)))) :
    (∀ par : Bool, (t, par) ∈ cl.2 → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = par ∧
      sqDist4x cl.1 L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length, 196 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i) ∧
      ((t, decide (i.val % 2 = 1)) ∉ cl.2 → 212 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i))) := by
  subst hcl_eq; subst hL_eq; have hsh := shift_clause_incidence dx dy q0 L0 _ _ h0
  refine ⟨fun par hmem => ?_, fun i => ⟨(hsh.2.2 i).1, fun hnot => (hsh.2.2 i).2 ?_⟩⟩
  · rcases List.mem_map.mp hmem with ⟨⟨k1, p1⟩, hm1, hpair⟩
    injection hpair with hk hp; subst hp
    have hk1 : k1 = k0 := hinj k1 p1 hm1 (hk.trans ht_eq); subst hk1
    have hw : (lits0.any fun lp => lp.1 == k1 && lp.2 == p1) = true := List.any_eq_true.mpr ⟨(k1, p1), hm1, by simp⟩
    cases p1
    · exact hsh.1 hw
    · exact hsh.2.1 hw
  · by_cases hp : i.val % 2 = 1
    · simp only [hp, decide_true, ↓reduceIte]; rw [Bool.eq_false_iff]; intro ha
      rcases List.any_eq_true.mp ha with ⟨⟨k1, p1⟩, hm1, heq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact hnot (List.mem_map.mpr ⟨(k1, true), hm1, Prod.ext ht_eq.symm (by simp [hp])⟩)
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [Bool.eq_false_iff]; intro ha
      rcases List.any_eq_true.mp ha with ⟨⟨k1, p1⟩, hm1, heq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, rfl⟩
      exact hnot (List.mem_map.mpr ⟨(k1, false), hm1, Prod.ext ht_eq.symm (by simp [hp])⟩)
private theorem clause_from_bbox {n m : ℕ} (t : GridLoopTag n m) (cl : (ℤ × ℤ) × List (GridLoopTag n m × Bool))
    (hgap : (tagBBox m t).2.1 + 8 ≤ cl.1.1 ∨ cl.1.1 + 8 ≤ (tagBBox m t).1 ∨
      (tagBBox m t).2.2.2 + 8 ≤ cl.1.2 ∨ cl.1.2 + 8 ≤ (tagBBox m t).2.2.1)
    (hnm : ∀ par, (t, par) ∉ cl.2) :
    let L := (tileLoopOfTag m t).1
    (∀ par : Bool, (t, par) ∈ cl.2 → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = par ∧
      sqDist4x cl.1 L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length, 196 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i) ∧
      ((t, decide (i.val % 2 = 1)) ∉ cl.2 → 212 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i))) := by
  intro L; refine ⟨fun par hm => absurd hm (hnm par), fun i => ?_⟩
  have h1 := tileLoopOfTag_inBBox m t L.pts[i.val] (List.getElem_mem i.isLt)
  have h2 := tileLoopOfTag_inBBox m t (L.nextPt i) (List.getElem_mem _)
  have h212 := sqDist4x_ge_of_bbox_gap (q := cl.1) h1 h2 hgap; exact ⟨by omega, fun _ => h212⟩
private theorem activeClauseSpecs_incidence_tap {n : ℕ} (φ : GJS3SAT n)
    (r : Fin n) (col : Fin (3 * φ.length)) (hle : r.val ≤ (colLit φ col).var.val)
    (cl0 : (ℤ × ℤ) × List (Fin 6 × Bool)) (hcl0 : cl0 ∈ tapCellClauses φ r col)
    (t : GridLoopTag n φ.length) (ht : tagInActive φ t) :
    let cl := ((cl0.1.1 + 114 * (col.val : ℤ), cl0.1.2 + 114 * (r.val : ℤ)),
      cl0.2.map fun lp => (tileTapTag φ r col lp.1, lp.2))
    let L := (tileLoopOfTag φ.length t).1
    (∀ par : Bool, (t, par) ∈ cl.2 → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = par ∧
      sqDist4x cl.1 L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length, 196 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i) ∧
      ((t, decide (i.val % 2 = 1)) ∉ cl.2 → 212 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i))) := by
  intro cl L
  have hcl0_in : cl0 ∈ passClauses ++ tapPosClauses ++ tapNegClauses := by
    unfold tapCellClauses at hcl0; split_ifs at hcl0
    · exact List.mem_append_left _ (List.mem_append_left _ hcl0)
    · exact List.mem_append_right _ hcl0
    · exact List.mem_append_left _ (List.mem_append_right _ hcl0)
  have hmeta := List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.2.1 cl0 hcl0_in
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hmeta; have hqbox := hmeta.1
  by_cases hloc : ∃ k0 : Fin 6, t = tileTapTag φ r col k0 ∧ (k0.val = 3 → 1 ≤ r.val)
  · rcases hloc with ⟨k0, hteq, hk3⟩
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.1 cl0 hcl0_in)
      k0 (List.mem_finRange k0)
    have hloc_s := rectClauseCheck_sound _ _ (tapRectSpec_ge_two k0).1 (tapRectSpec_ge_two k0).2 cl0.1 _ _ hchk
    have hinj : ∀ k₁ p₁, (k₁, p₁) ∈ cl0.2 → tileTapTag φ r col k₁ = tileTapTag φ r col k0 → k₁ = k0 := by
      intro k₁ p₁ hm1 h; have hk1ne3 : k₁ ≠ 3 := hmeta.2 (k₁, p₁) hm1
      fin_cases k₁ <;> fin_cases k0 <;> simp [tileTapTag] at h ⊢
      · have hr1 := hk3 rfl; have := congrArg Fin.val h; dsimp at this; omega
      · exact absurd rfl hk1ne3
    exact clause_from_shift _ _ cl0.1 cl0.2 (tileTapTag φ r col) k0 _ L t cl rfl hteq
      ((congrArg (fun x => (tileLoopOfTag φ.length x).1) hteq).trans (tileTap_loop_eq φ r col k0 hk3)) hinj hloc_s
  · apply clause_from_bbox t cl
    · dsimp only [cl]; cases t with
      | hPort r' c' =>
        have hne : r'.val ≠ r.val ∨ (c'.val ≠ col.val ∧ c'.val ≠ col.val + 1) := by
          by_contra h; push Not at h; rcases (show c'.val = col.val ∨ c'.val = col.val + 1 by omega) with hc | hc <;>
            [ exact hloc ⟨0, by simp [tileTapTag]; exact ⟨Fin.ext h.1, Fin.ext hc⟩, by omega⟩ ;
              exact hloc ⟨1, by simp [tileTapTag]; exact ⟨Fin.ext h.1, Fin.ext hc⟩, by omega⟩ ]
        simp only [tagBBox, shiftBBox]; rcases hne with h | ⟨h1, h2⟩ <;> omega
      | vPort r' c' =>
        have hne : c'.val ≠ col.val ∨ (r'.val ≠ r.val ∧ r'.val + 1 ≠ r.val) := by
          by_contra h; push Not at h; rcases (show r'.val = r.val ∨ r'.val + 1 = r.val by omega) with hr' | hr' <;>
            [ exact hloc ⟨2, by simp [tileTapTag]; exact ⟨Fin.ext hr', Fin.ext h.1⟩, by omega⟩ ;
              exact hloc ⟨3, by simp [tileTapTag]; exact ⟨Fin.ext (by dsimp; omega), Fin.ext h.1⟩, by omega⟩ ]
        simp only [tagBBox, shiftBBox]; rcases hne with h | ⟨h1, h2⟩ <;> omega
      | tileTap r' c' k' =>
        have hne : r'.val ≠ r.val ∨ c'.val ≠ col.val := by
          by_contra h; push Not at h; fin_cases k' <;>
            [ exact hloc ⟨4, by simp [tileTapTag]; exact ⟨Fin.ext h.1, Fin.ext h.2⟩, by omega⟩ ;
              exact hloc ⟨5, by simp [tileTapTag]; exact ⟨Fin.ext h.1, Fin.ext h.2⟩, by omega⟩ ]
        fin_cases k' <;> (simp only [tagBBox, shiftBBox]; rcases hne with h | h <;> omega)
      | tileCross r' c' k' =>
        have hne : r'.val ≠ r.val ∨ c'.val ≠ col.val := by
          by_contra h; push Not at h; have hgt : (colLit φ c').var.val < r'.val := ht; rw [Fin.ext h.2] at hgt; omega
        fin_cases k' <;> (simp only [tagBBox, shiftBBox]; rcases hne with h | h <;> omega)
      | cap _ k' => have := r.isLt; fin_cases k' <;> (simp only [tagBBox, capRectSpec, shiftBBox]; omega)
    · intro par hmem; rcases List.mem_map.mp hmem with ⟨⟨k1, _⟩, hm1, hpair⟩; injection hpair with htag _
      exact hloc ⟨k1, htag.symm, fun h => absurd h (fun h' => hmeta.2 (k1, _) hm1 (Fin.ext h'))⟩
private theorem activeClauseSpecs_incidence_cross {n : ℕ} (φ : GJS3SAT n)
    (r : Fin n) (col : Fin (3 * φ.length)) (hgt : (colLit φ col).var.val < r.val)
    (cl0 : (ℤ × ℤ) × List (Fin 9 × Bool)) (hcl0 : cl0 ∈ xClauses)
    (t : GridLoopTag n φ.length) (ht : tagInActive φ t) :
    let cl := ((cl0.1.1 + 114 * (col.val : ℤ), cl0.1.2 + 114 * (r.val : ℤ)),
      cl0.2.map fun lp => (tileCrossTag φ r col lp.1, lp.2))
    let L := (tileLoopOfTag φ.length t).1
    (∀ par : Bool, (t, par) ∈ cl.2 → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = par ∧
      sqDist4x cl.1 L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length, 196 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i) ∧
      ((t, decide (i.val % 2 = 1)) ∉ cl.2 → 212 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i))) := by
  intro cl L; have hr1 : 1 ≤ r.val := by omega
  have hqbox := decide_eq_true_eq.mp (List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.2.2.2.1 cl0 hcl0)
  by_cases hloc : ∃ k0 : Fin 9, t = tileCrossTag φ r col k0
  · rcases hloc with ⟨k0, hteq⟩
    have hinj : ∀ k₁ p₁, (k₁, p₁) ∈ cl0.2 → tileCrossTag φ r col k₁ = tileCrossTag φ r col k0 → k₁ = k0 := by
      intro k₁ _ _ h; fin_cases k₁ <;> fin_cases k0 <;> simp [tileCrossTag] at h ⊢ <;>
        (have := congrArg Fin.val h; dsimp at this; omega)
    by_cases hk4 : k0.val < 4
    · let p0 : Fin 4 := ⟨k0.val, hk4⟩
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp all_tiles_geometry_and_truth_tables.1 cl0 hcl0)
        p0 (List.mem_finRange p0)
      have hloc_s := rectClauseCheck_sound _ _ (tapRectSpec_ge_two ⟨p0.val, by omega⟩).1
        (tapRectSpec_ge_two ⟨p0.val, by omega⟩).2 cl0.1 _ _ hchk
      have hpid : (⟨p0.val, by omega⟩ : Fin 9) = k0 := Fin.ext rfl; rw [hpid] at hloc_s
      have hteq' : t = tileCrossTag φ r col ⟨p0.val, by omega⟩ := hteq.trans (congrArg _ hpid.symm)
      exact clause_from_shift _ _ cl0.1 cl0.2 (tileCrossTag φ r col) k0 _ L t cl rfl hteq
        ((congrArg (fun x => (tileLoopOfTag φ.length x).1) hteq').trans (tileCross_port_eq φ r col hr1 p0)) hinj hloc_s
    · let q0 : Fin 5 := ⟨k0.val - 4, by omega⟩
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.1 q0
        (List.mem_finRange q0)) cl0 hcl0
      have hloc_s := checkClauseHalf_sound cl0.1 (xInnerH q0) (xInnerLoop q0) (xInnerLoop_pts q0) _ _ hchk
      have hqid : (⟨q0.val + 4, by omega⟩ : Fin 9) = k0 := Fin.ext (by dsimp [q0]; omega); rw [hqid] at hloc_s
      have hL_eq : L = (xInnerLoop q0).shift (114 * (col.val : ℤ)) (114 * (r.val : ℤ)) :=
        (congrArg (fun x => (tileLoopOfTag φ.length x).1) hteq).trans (by
          fin_cases k0; all_goals first | (exfalso; dsimp only at hk4; omega) | simp [tileCrossTag, tileLoopOfTag, q0])
      exact clause_from_shift _ _ cl0.1 cl0.2 (tileCrossTag φ r col) k0 _ L t cl rfl hteq hL_eq hinj hloc_s
  · apply clause_from_bbox t cl
    · dsimp only [cl]; cases t with
      | hPort r' c' =>
        have hne : r'.val ≠ r.val ∨ (c'.val ≠ col.val ∧ c'.val ≠ col.val + 1) := by
          by_contra h; push Not at h; rcases (show c'.val = col.val ∨ c'.val = col.val + 1 by omega) with hc | hc <;>
            [ exact hloc ⟨0, by simp [tileCrossTag]; exact ⟨Fin.ext h.1, Fin.ext hc⟩⟩ ;
              exact hloc ⟨1, by simp [tileCrossTag]; exact ⟨Fin.ext h.1, Fin.ext hc⟩⟩ ]
        simp only [tagBBox, shiftBBox]; rcases hne with h | ⟨h1, h2⟩ <;> omega
      | vPort r' c' =>
        have hne : c'.val ≠ col.val ∨ (r'.val ≠ r.val ∧ r'.val + 1 ≠ r.val) := by
          by_contra h; push Not at h; rcases (show r'.val = r.val ∨ r'.val + 1 = r.val by omega) with hr' | hr' <;>
            [ exact hloc ⟨2, by simp [tileCrossTag]; exact ⟨Fin.ext hr', Fin.ext h.1⟩⟩ ;
              exact hloc ⟨3, by simp [tileCrossTag]; exact ⟨Fin.ext (by dsimp; omega), Fin.ext h.1⟩⟩ ]
        simp only [tagBBox, shiftBBox]; rcases hne with h | ⟨h1, h2⟩ <;> omega
      | tileTap r' c' k' =>
        have hne : r'.val ≠ r.val ∨ c'.val ≠ col.val := by
          by_contra h; push Not at h; have hle' : r'.val ≤ (colLit φ c').var.val := ht; rw [Fin.ext h.2] at hle'; omega
        fin_cases k' <;> (simp only [tagBBox, shiftBBox]; rcases hne with h | h <;> omega)
      | tileCross r' c' k' =>
        have hne : r'.val ≠ r.val ∨ c'.val ≠ col.val := by
          by_contra h; push Not at h
          exact hloc ⟨⟨k'.val + 4, by omega⟩, by fin_cases k' <;> simp [tileCrossTag, Fin.ext h.1, Fin.ext h.2]⟩
        fin_cases k' <;> (simp only [tagBBox, shiftBBox]; rcases hne with h | h <;> omega)
      | cap _ k' => have := r.isLt; fin_cases k' <;> (simp only [tagBBox, capRectSpec, shiftBBox]; omega)
    · intro par hmem; rcases List.mem_map.mp hmem with ⟨⟨k1, _⟩, _, hpair⟩; injection hpair with htag _
      exact hloc ⟨k1, htag.symm⟩
private theorem activeClauseSpecs_incidence_cap {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n)
    (j : Fin φ.length) (cl0 : (ℤ × ℤ) × List (Fin 8 × Bool)) (hcl0 : cl0 ∈ capClauses)
    (t : GridLoopTag n φ.length) :
    let cl := ((cl0.1.1 + 342 * (j.val : ℤ), cl0.1.2 + 114 * (n : ℤ)),
      cl0.2.map fun lp => (capTag hn φ j lp.1, lp.2))
    let L := (tileLoopOfTag φ.length t).1
    (∀ par : Bool, (t, par) ∈ cl.2 → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = par ∧
      sqDist4x cl.1 L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length, 196 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i) ∧
      ((t, decide (i.val % 2 = 1)) ∉ cl.2 → 212 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i))) := by
  intro cl L
  have hqbox := decide_eq_true_eq.mp (List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.2.2.2.2 cl0 hcl0)
  by_cases hloc : ∃ k0 : Fin 8, t = capTag hn φ j k0
  · rcases hloc with ⟨k0, hteq⟩
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.1 cl0 hcl0)
      k0 (List.mem_finRange k0)
    have hloc_s := rectClauseCheck_sound _ _ (by fin_cases k0 <;> decide) (by fin_cases k0 <;> decide) cl0.1 _ _ hchk
    have hinj : ∀ k₁ p₁, (k₁, p₁) ∈ cl0.2 → capTag hn φ j k₁ = capTag hn φ j k0 → k₁ = k0 := by
      intro k₁ _ _ h; fin_cases k₁ <;> fin_cases k0 <;> simp [capTag] at h ⊢
    exact clause_from_shift _ _ cl0.1 cl0.2 (capTag hn φ j) k0 _ L t cl rfl hteq
      ((congrArg (fun x => (tileLoopOfTag φ.length x).1) hteq).trans (cap_loop_eq hn φ j k0)) hinj hloc_s
  · apply clause_from_bbox t cl
    · dsimp only [cl]; cases t with
      | hPort r' _ => have := r'.isLt; simp only [tagBBox, shiftBBox]; omega
      | vPort r' c' =>
        have hne : r'.val < n - 1 ∨ c'.val + 1 ≤ 3 * j.val ∨ 3 * j.val + 3 ≤ c'.val := by
          have := r'.isLt; by_contra h; push Not at h
          rcases (show c'.val = 3 * j.val ∨ c'.val = 3 * j.val + 1 ∨ c'.val = 3 * j.val + 2 by omega) with
            hc | hc | hc <;>
            [ exact hloc ⟨0, by simp [capTag]; exact ⟨Fin.ext (by dsimp; omega), Fin.ext hc⟩⟩ ;
              exact hloc ⟨1, by simp [capTag]; exact ⟨Fin.ext (by dsimp; omega), Fin.ext hc⟩⟩ ;
              exact hloc ⟨2, by simp [capTag]; exact ⟨Fin.ext (by dsimp; omega), Fin.ext hc⟩⟩ ]
        simp only [tagBBox, shiftBBox]; rcases hne with h | h | h <;> omega
      | tileTap r' _ k' => have := r'.isLt; fin_cases k' <;> (simp only [tagBBox, shiftBBox]; omega)
      | tileCross r' _ k' => have := r'.isLt; fin_cases k' <;> (simp only [tagBBox, shiftBBox]; omega)
      | cap j' k' =>
        have hjne : j'.val ≠ j.val := fun heq =>
          hloc ⟨⟨k'.val + 3, by omega⟩, by fin_cases k' <;> simp [capTag, Fin.ext heq]⟩
        fin_cases k' <;> (simp only [tagBBox, capRectSpec, shiftBBox]; omega)
    · intro par hmem; rcases List.mem_map.mp hmem with ⟨⟨k1, _⟩, _, hpair⟩; injection hpair with htag _
      exact hloc ⟨k1, htag.symm⟩
private theorem activeClauseSpecs_incidence {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n)
    (cl : (ℤ × ℤ) × List (GridLoopTag n φ.length × Bool)) (hcl : cl ∈ activeClauseSpecs hn φ)
    (t : GridLoopTag n φ.length) (ht : tagInActive φ t) :
    let L := (tileLoopOfTag φ.length t).1
    (∀ par : Bool, (t, par) ∈ cl.2 → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = par ∧
      sqDist4x cl.1 L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length, 196 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i) ∧
      ((t, decide (i.val % 2 = 1)) ∉ cl.2 → 212 ≤ sqDist4x cl.1 L.pts[i.val] (L.nextPt i))) := by
  unfold activeClauseSpecs at hcl
  rcases List.mem_append.mp hcl with ht_tile | hc_cap
  · rcases List.mem_flatMap.mp ht_tile with ⟨r, _, hr⟩; rcases List.mem_flatMap.mp hr with ⟨col, _, hcol⟩
    split_ifs at hcol with hle
    · rcases List.mem_map.mp hcol with ⟨cl0, hcl0, rfl⟩
      exact activeClauseSpecs_incidence_tap φ r col hle cl0 hcl0 t ht
    · rcases List.mem_map.mp hcol with ⟨cl0, hcl0, rfl⟩
      exact activeClauseSpecs_incidence_cross φ r col (by omega) cl0 hcl0 t ht
  · rcases List.mem_flatMap.mp hc_cap with ⟨j, _, hj⟩; rcases List.mem_map.mp hj with ⟨cl0, hcl0, rfl⟩
    exact activeClauseSpecs_incidence_cap hn φ j cl0 hcl0 t
private def buildTiledLoops {n : ℕ} (φ : GJS3SAT n) : List GridLoop :=
  (activeTags φ).map fun t => (tileLoopOfTag φ.length t).1
private def buildTiledCpts {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) : List (ℤ × ℤ) :=
  (activeClauseSpecs hn φ).map Prod.fst
private def buildTiledClauseLits {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n)
    (c : Fin (buildTiledCpts hn φ).length) :
    List (Fin (buildTiledLoops φ).length × Bool) :=
  let specs := activeClauseSpecs hn φ
  let cl := specs[c.val]'(by simpa [buildTiledCpts] using c.isLt)
  cl.2.pmap (fun lp hlp =>
    have hact := activeClauseSpecs_valid_lits hn φ cl (List.getElem_mem _) lp hlp
    (⟨(activeTags φ).idxOf lp.1,
      by dsimp [buildTiledLoops]; rw [List.length_map]; exact List.idxOf_lt_length_iff.mpr ((mem_activeTags_iff φ
        lp.1).mpr hact)⟩, lp.2)) (fun _ h => h)
private theorem buildTiled_clause_hit {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n)
    (c : Fin (buildTiledCpts hn φ).length) (lp : Fin (buildTiledLoops φ).length × Bool)
    (hlp : lp ∈ buildTiledClauseLits hn φ c) :
    let L := (buildTiledLoops φ).get lp.1
    ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = lp.2 ∧
      sqDist4x ((buildTiledCpts hn φ).get c) L.pts[i.val] (L.nextPt i) = 196 := by
  let tags := activeTags φ; let specs := activeClauseSpecs hn φ
  let cl := specs[c.val]'(by simpa [buildTiledCpts] using c.isLt); dsimp only [buildTiledClauseLits] at hlp
  rcases List.mem_pmap.mp hlp with ⟨lp0, hlp0, rfl⟩
  have hact := activeClauseSpecs_valid_lits hn φ cl (List.getElem_mem _) lp0 hlp0
  have hlt : tags.idxOf lp0.1 < tags.length := List.idxOf_lt_length_iff.mpr ((mem_activeTags_iff φ lp0.1).mpr hact)
  have hget : tags[tags.idxOf lp0.1]'hlt = lp0.1 := List.getElem_idxOf hlt
  have hinc := (activeClauseSpecs_incidence hn φ cl (List.getElem_mem _) lp0.1 hact).1 lp0.2 hlp0
  have hLeq : (buildTiledLoops φ).get ⟨tags.idxOf lp0.1, by dsimp [buildTiledLoops]; rw [List.length_map]; exact hlt⟩ =
      (tileLoopOfTag φ.length lp0.1).1 := by
    simp only [buildTiledLoops, List.get_eq_getElem, List.getElem_map]
    exact congrArg (fun x => (tileLoopOfTag φ.length x).1) hget
  have hQeq : (buildTiledCpts hn φ).get c = cl.1 := by
    rw [List.get_eq_getElem]; dsimp [buildTiledCpts]; exact List.getElem_map _
  have htr : ∀ (L1 L2 : GridLoop) (q1 q2 : ℤ × ℤ), L1 = L2 → q1 = q2 →
      (∃ i : Fin L2.pts.length, decide (i.val % 2 = 1) = lp0.2 ∧ sqDist4x q2 L2.pts[i.val] (L2.nextPt i) = 196) →
      (∃ i : Fin L1.pts.length, decide (i.val % 2 = 1) = lp0.2 ∧ sqDist4x q1 L1.pts[i.val] (L1.nextPt i) = 196) := by
    rintro _ _ _ _ rfl rfl h; exact h
  exact htr _ _ _ _ hLeq hQeq hinc
private theorem buildTiled_clause_miss {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n)
    (c : Fin (buildTiledCpts hn φ).length) (ℓ : Fin (buildTiledLoops φ).length)
    (i : Fin ((buildTiledLoops φ).get ℓ).pts.length) :
    let L := (buildTiledLoops φ).get ℓ
    196 ≤ sqDist4x ((buildTiledCpts hn φ).get c) L.pts[i.val] (L.nextPt i) ∧
      ((ℓ, decide (i.val % 2 = 1)) ∉ buildTiledClauseLits hn φ c →
        212 ≤ sqDist4x ((buildTiledCpts hn φ).get c) L.pts[i.val] (L.nextPt i)) := by
  let tags := activeTags φ; let specs := activeClauseSpecs hn φ
  let cl := specs[c.val]'(by simpa [buildTiledCpts] using c.isLt)
  have hlen : (buildTiledLoops φ).length = tags.length := by dsimp [buildTiledLoops]; exact List.length_map ..
  let t := tags[ℓ.val]'(hlen ▸ ℓ.isLt)
  have hact : tagInActive φ t := (mem_activeTags_iff φ t).mp (List.getElem_mem _)
  have hLeq : (buildTiledLoops φ).get ℓ = (tileLoopOfTag φ.length t).1 := by
    rw [List.get_eq_getElem]; dsimp [buildTiledLoops]; exact List.getElem_map _
  have hQeq : (buildTiledCpts hn φ).get c = cl.1 := by
    rw [List.get_eq_getElem]; dsimp [buildTiledCpts]; exact List.getElem_map _
  have hinc := (activeClauseSpecs_incidence hn φ cl (List.getElem_mem _) t hact).2 ⟨i.val, hLeq ▸ i.isLt⟩
  have hidx : tags.idxOf t = ℓ.val := by
    have hlt : tags.idxOf t < tags.length := List.idxOf_lt_length_iff.mpr ((mem_activeTags_iff φ t).mpr hact)
    exact (List.Nodup.getElem_inj_iff (activeTags_nodup φ)).mp (List.getElem_idxOf hlt)
  have htr_miss : ∀ (L1 L2 : GridLoop) (q1 q2 : ℤ × ℤ) (i1 : Fin L1.pts.length) (i2 : Fin L2.pts.length),
      L1 = L2 → q1 = q2 → i1.val = i2.val →
      sqDist4x q1 L1.pts[i1.val] (L1.nextPt i1) = sqDist4x q2 L2.pts[i2.val] (L2.nextPt i2) := by
    rintro _ _ _ _ ⟨a, _⟩ ⟨b, _⟩ rfl rfl h; dsimp at h; subst h; rfl
  change 196 ≤ sqDist4x ((buildTiledCpts hn φ).get c) _ _ ∧ _
  rw [htr_miss _ _ _ _ i ⟨i.val, hLeq ▸ i.isLt⟩ hLeq hQeq rfl]
  refine ⟨hinc.1, fun hnot => hinc.2 fun hmem => hnot ?_⟩
  dsimp only [buildTiledClauseLits]
  exact List.mem_pmap.mpr ⟨(t, decide (i.val % 2 = 1)), hmem, Prod.ext (Fin.ext hidx) rfl⟩
private def buildTiledSystem {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) : CycleClauseSystem where
  loops := buildTiledLoops φ
  loops_nonempty := by
    dsimp [buildTiledLoops]; rw [List.length_map]
    exact List.length_pos_of_mem ((mem_activeTags_iff φ (.hPort ⟨0, by omega⟩ ⟨0, by omega⟩)).mpr trivial)
  inter_sep ℓ₁ ℓ₂ hne p hp q hq := by
    let tags := activeTags φ
    have hlen : (buildTiledLoops φ).length = tags.length := by dsimp [buildTiledLoops]; exact List.length_map ..
    have h1 : ℓ₁.val < tags.length := hlen ▸ ℓ₁.isLt
    have h2 : ℓ₂.val < tags.length := hlen ▸ ℓ₂.isLt
    have htne : tags[ℓ₁.val]'h1 ≠ tags[ℓ₂.val]'h2 := fun heq =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff (activeTags_nodup φ)).mp heq))
    simp only [buildTiledLoops, List.getElem_map] at hp hq
    exact activeTags_inter_sep φ _ _ ((mem_activeTags_iff φ _).mp (List.getElem_mem h1))
      ((mem_activeTags_iff φ _).mp (List.getElem_mem h2)) htne p hp q hq
  clauses := buildTiledCpts hn φ
  clauseLits := buildTiledClauseLits hn φ
  clause_hit := buildTiled_clause_hit hn φ
  clause_miss := buildTiled_clause_miss hn φ
private theorem colLit_eval {n : ℕ} (φ : GJS3SAT n) (a : Fin n → Bool) (j : Fin φ.length) :
    (if colWantNeg φ ⟨3 * j.val, by omega⟩ then !(a (colLit φ ⟨3 * j.val, by omega⟩).var) else a (colLit φ ⟨3 * j.val,
      by omega⟩).var) = evalGJS2Lit a φ[j.val].1 ∧
    (if colWantNeg φ ⟨3 * j.val + 1, by omega⟩ then !(a (colLit φ ⟨3 * j.val + 1,
      by omega⟩).var) else a (colLit φ ⟨3 * j.val + 1, by omega⟩).var) = !(evalGJS2Lit a φ[j.val].2.1) ∧
    (if colWantNeg φ ⟨3 * j.val + 2, by omega⟩ then !(a (colLit φ ⟨3 * j.val + 2,
      by omega⟩).var) else a (colLit φ ⟨3 * j.val + 2, by omega⟩).var) = evalGJS2Lit a φ[j.val].2.2 := by
  unfold colWantNeg colLit evalGJS2Lit; refine ⟨?_, ?_, ?_⟩
  · simp only [show (3 * j.val) / 3 = j.val by omega, show (3 * j.val) % 3 =
    0 by omega, ↓reduceIte, show (0 : ℕ) ≠ 1 by omega]
  · simp only [show (3 * j.val + 1) / 3 = j.val by omega, show (3 * j.val + 1) % 3 =
    1 by omega, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
    cases φ[j.val].2.1.neg <;> simp
  · simp only [show (3 * j.val + 2) / 3 = j.val by omega, show (3 * j.val + 2) % 3 =
    2 by omega, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
private theorem buildTiledSystem_complete {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) :
    IsSat3SAT φ → ∃ val : GridLoopTag n φ.length → Bool,
      ∀ cl ∈ activeClauseSpecs hn φ, ∃ lp ∈ cl.2, val lp.1 = lp.2 := by
  classical
  rintro ⟨a, ha⟩
  let vVal (c : Fin (3 * φ.length)) : Bool := if colWantNeg φ c then !(a (colLit φ c).var) else a (colLit φ c).var
  have hCapWit (j : Fin φ.length) := all_tiles_truth_tables.2.2.2.2.2.1
    (vVal ⟨3 * j.val, by omega⟩) (vVal ⟨3 * j.val + 1, by omega⟩) (vVal ⟨3 * j.val + 2, by omega⟩) (by
      have hj := ha φ[j.val] (List.getElem_mem j.isLt); unfold evalGJS3Clause at hj
      rcases colLit_eval φ a j with ⟨h0, h1, h2⟩; dsimp only [vVal]; rw [h0, h1, h2]; revert hj
      cases evalGJS2Lit a φ[j.val].1 <;> cases evalGJS2Lit a φ[j.val].2.1 <;>
        cases evalGJS2Lit a φ[j.val].2.2 <;> simp)
  have hXWit (r : Fin n) (c : Fin (3 * φ.length)) := all_tiles_truth_tables.1 (a r) (vVal c)
  let val : GridLoopTag n φ.length → Bool
    | .hPort r _ => a r
    | .vPort r c => if (colLit φ c).var.val ≤ r.val then vVal c else false
    | .tileTap r _ k => if k.val = 0 then a r else !(a r)
    | .tileCross r c k => match k with
      | ⟨0, _⟩ => (hXWit r c).choose | ⟨1, _⟩ => (hXWit r c).choose_spec.choose
      | ⟨2, _⟩ => (hXWit r c).choose_spec.choose_spec.choose
      | ⟨3, _⟩ => (hXWit r c).choose_spec.choose_spec.choose_spec.choose
      | ⟨4, _⟩ => (hXWit r c).choose_spec.choose_spec.choose_spec.choose_spec.choose
    | .cap j k => match k with
      | ⟨0, _⟩ => (hCapWit j).choose | ⟨1, _⟩ => (hCapWit j).choose_spec.choose
      | ⟨2, _⟩ => (hCapWit j).choose_spec.choose_spec.choose
      | ⟨3, _⟩ => (hCapWit j).choose_spec.choose_spec.choose_spec.choose
      | ⟨4, _⟩ => (hCapWit j).choose_spec.choose_spec.choose_spec.choose_spec.choose
  refine ⟨val, fun cl hcl => ?_⟩; unfold activeClauseSpecs at hcl
  rcases List.mem_append.mp hcl with ht | hc
  · rcases List.mem_flatMap.mp ht with ⟨r, _, hr⟩; rcases List.mem_flatMap.mp hr with ⟨c, _, hc'⟩
    split_ifs at hc' with hle
    · rcases List.mem_map.mp hc' with ⟨cl0, hcl0, rfl⟩
      by_cases hlt : r.val < (colLit φ c).var.val
      · unfold tapCellClauses at hcl0; simp only [hlt, ↓reduceIte] at hcl0
        rcases List.any_eq_true.mp (List.all_eq_true.mp (all_tiles_truth_tables.2.2.1 (a r)) cl0 hcl0) with
          ⟨⟨k0, p0⟩, hm, hs⟩
        have hs' := beq_iff_eq.mp hs; refine ⟨(tileTapTag φ r c k0, p0), List.mem_map.mpr ⟨(k0, p0), hm, rfl⟩, ?_⟩
        fin_cases k0
        · exact hs'
        · exact hs'
        · exfalso; have h2 := List.all_eq_true.mp
            (List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.2.2.1 cl0 hcl0) (2, p0) hm; simp at h2
        · exfalso; have h3 := List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.2.1 cl0
            (List.mem_append_left _ (List.mem_append_left _ hcl0))
          simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h3; exact h3.2 (3, p0) hm rfl
        · simp only [val, tileTapTag, ↓reduceIte]; exact hs'
        · simp only [val, tileTapTag]; exact hs'
      · unfold tapCellClauses at hcl0; simp only [hlt, ↓reduceIte] at hcl0
        have heq : (colLit φ c).var = r := Fin.ext (by omega)
        rcases List.any_eq_true.mp (List.all_eq_true.mp (all_tiles_truth_tables.2.2.2.1 (a r) (colWantNeg φ c))
          cl0 hcl0) with ⟨⟨k0, p0⟩, hm, hs⟩
        have hs' := beq_iff_eq.mp hs; refine ⟨(tileTapTag φ r c k0, p0), List.mem_map.mpr ⟨(k0, p0), hm, rfl⟩, ?_⟩
        fin_cases k0
        · exact hs'
        · exact hs'
        · dsimp only [val, tileTapTag, vVal]; rw [heq]; simp only [le_refl, ↓reduceIte]; exact hs'
        · exfalso; have hin : cl0 ∈ passClauses ++ tapPosClauses ++ tapNegClauses := by
            split_ifs at hcl0
            · exact List.mem_append_right _ hcl0
            · exact List.mem_append_left _ (List.mem_append_right _ hcl0)
          have h3 := List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.2.1 cl0 hin
          simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h3; exact h3.2 (3, p0) hm rfl
        · simp only [val, tileTapTag, ↓reduceIte]; exact hs'
        · simp only [val, tileTapTag]; exact hs'
    · rcases List.mem_map.mp hc' with ⟨cl0, hcl0, rfl⟩
      have hsat_x := (hXWit r c).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      rcases List.any_eq_true.mp (List.all_eq_true.mp hsat_x cl0 hcl0) with ⟨⟨k0, p0⟩, hm, hs⟩
      have hs' := beq_iff_eq.mp hs; refine ⟨(tileCrossTag φ r c k0, p0), List.mem_map.mpr ⟨(k0, p0), hm, rfl⟩, ?_⟩
      fin_cases k0
      all_goals first
        | exact hs'
        | (dsimp only [val, tileCrossTag]; simp only [show (colLit φ c).var.val ≤
          r.val by omega, ↓reduceIte]; exact hs')
        | (dsimp only [val, tileCrossTag]; simp only [show (colLit φ c).var.val ≤
          r.val - 1 by omega, ↓reduceIte]; exact hs')
  · rcases List.mem_flatMap.mp hc with ⟨j, _, hj⟩; rcases List.mem_map.mp hj with ⟨cl0, hcl0, rfl⟩
    have hsat_c := (hCapWit j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    rcases List.any_eq_true.mp (List.all_eq_true.mp hsat_c cl0 hcl0) with ⟨⟨k0, p0⟩, hm, hs⟩
    have hs' := beq_iff_eq.mp hs; refine ⟨(capTag hn φ j k0, p0), List.mem_map.mpr ⟨(k0, p0), hm, rfl⟩, ?_⟩
    fin_cases k0
    all_goals first
      | exact hs'
      | (dsimp only [val, capTag]; split_ifs with hlt
         · exact hs'
         · exfalso; exact hlt (Nat.le_sub_one_of_lt (Fin.isLt _)))
private theorem buildTiledSystem_isSat_iff {n : ℕ} (hn : 1 ≤ n) (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ (buildTiledSystem hn φ).IsSat := by
  classical
  let tags := activeTags φ; let specs := activeClauseSpecs hn φ
  have hLlen : (buildTiledSystem hn φ).loops.length = tags.length := List.length_map ..
  have hClen : (buildTiledSystem hn φ).clauses.length = specs.length := List.length_map ..
  have hSat_tag : (buildTiledSystem hn φ).IsSat ↔
      ∃ val : GridLoopTag n φ.length → Bool, ∀ cl ∈ specs, ∃ lp ∈ cl.2, val lp.1 = lp.2 := by
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨fun t => if ht : tagInActive φ t then b ⟨tags.idxOf t, hLlen.symm ▸
        List.idxOf_lt_length_iff.mpr ((mem_activeTags_iff φ t).mpr ht)⟩ else false, fun cl hcl => ?_⟩
      rcases List.mem_iff_getElem.mp hcl with ⟨idx, hidx, rfl⟩
      obtain ⟨⟨ℓ, par⟩, hmem, hbℓ⟩ := hb ⟨idx, hClen.symm ▸ hidx⟩
      dsimp only [buildTiledSystem, buildTiledClauseLits] at hmem
      rcases List.mem_pmap.mp hmem with ⟨lp0, hlp0, heq⟩; injection heq with hℓ hpeq; subst hpeq
      have hact := activeClauseSpecs_valid_lits hn φ _ (List.getElem_mem hidx) lp0 hlp0
      refine ⟨lp0, hlp0, ?_⟩; simp only [hact, ↓reduceDIte]
      rw [show (⟨tags.idxOf lp0.1, _⟩ : Fin (buildTiledSystem hn φ).loops.length) =
        ℓ from Fin.ext (congrArg Fin.val hℓ)]
      exact hbℓ
    · rintro ⟨val, hval⟩; refine ⟨fun ℓ => val (tags[ℓ.val]'(hLlen ▸ ℓ.isLt)), fun c => ?_⟩
      let cl := specs[c.val]'(hClen ▸ c.isLt); obtain ⟨lp0, hlp0, hsat⟩ := hval cl (List.getElem_mem _)
      have hact := activeClauseSpecs_valid_lits hn φ cl (List.getElem_mem _) lp0 hlp0
      have hlt : tags.idxOf lp0.1 < tags.length := List.idxOf_lt_length_iff.mpr ((mem_activeTags_iff φ lp0.1).mpr hact)
      exact ⟨(⟨tags.idxOf lp0.1, hLlen.symm ▸ hlt⟩, lp0.2), List.mem_pmap.mpr ⟨lp0, hlp0, rfl⟩,
        by simp only [List.getElem_idxOf hlt]; exact hsat⟩
  rw [hSat_tag]; refine ⟨buildTiledSystem_complete hn φ, ?_⟩; rintro ⟨val, hval⟩
  let a : Fin n → Bool := fun r => val (.hPort r ⟨0, by omega⟩)
  have hTapCon : ∀ (r : Fin n) (c : Fin (3 * φ.length)), r.val ≤ (colLit φ c).var.val →
      val (.hPort r ⟨c.val + 1, by omega⟩) = val (.hPort r ⟨c.val, by omega⟩) ∧
      (r.val = (colLit φ c).var.val → val (.vPort r c) =
        if colWantNeg φ c then !(val (.hPort r ⟨c.val, by omega⟩)) else val (.hPort r ⟨c.val, by omega⟩)) := by
    intro r c hle
    have hsat_all : (tapCellClauses φ r c).all (fun cl0 => cl0.2.any fun lp =>
        (env6 (val (.hPort r ⟨c.val, by omega⟩)) (val (.hPort r ⟨c.val + 1, by omega⟩)) (val (.vPort r c)) false
          (val (.tileTap r c ⟨0, by omega⟩)) (val (.tileTap r c ⟨1, by omega⟩))) lp.1 == lp.2) = true := by
      rw [List.all_eq_true]; intro cl0 hcl0
      have hmG : ((cl0.1.1 + 114 * (c.val : ℤ), cl0.1.2 + 114 * (r.val : ℤ)),
          cl0.2.map fun lp => (tileTapTag φ r c lp.1, lp.2)) ∈ activeClauseSpecs hn φ :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_flatMap.mpr ⟨c,
          List.mem_finRange _,
          by simp only [hle, ↓reduceIte]; exact List.mem_map.mpr ⟨cl0, hcl0, rfl⟩⟩⟩)
      obtain ⟨lp, hlp, hs⟩ := hval _ hmG; rcases List.mem_map.mp hlp with ⟨⟨k0, p0⟩, hm0, rfl⟩
      refine List.any_eq_true.mpr ⟨(k0, p0), hm0, beq_iff_eq.mpr ?_⟩
      fin_cases k0 <;> try (simpa [tileTapTag, env6] using hs)
      · exfalso; have hin : cl0 ∈ passClauses ++ tapPosClauses ++ tapNegClauses := by
          unfold tapCellClauses at hcl0; split_ifs at hcl0
          · exact List.mem_append_left _ (List.mem_append_left _ hcl0)
          · exact List.mem_append_right _ hcl0
          · exact List.mem_append_left _ (List.mem_append_right _ hcl0)
        have h3 := List.all_eq_true.mp all_tiles_geometry_and_truth_tables.2.2.2.2.1 cl0 hin
        simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h3; exact h3.2 (3, p0) hm0 rfl
    have hTT := all_tiles_truth_tables.2.2.2.2.1 (val (.hPort r ⟨c.val, by omega⟩))
      (val (.hPort r ⟨c.val + 1, by omega⟩)) (val (.vPort r c)) false
      (val (.tileTap r c ⟨0, by omega⟩)) (val (.tileTap r c ⟨1, by omega⟩))
    unfold tapCellClauses at hsat_all; split_ifs at hsat_all with hlt hwn
    · exact ⟨hTT.1 hsat_all, fun h => absurd h (Nat.ne_of_lt hlt)⟩
    · have h := hTT.2.2 hsat_all; exact ⟨h.1, fun _ => by simp [hwn, h.2]⟩
    · have h := hTT.2.1 hsat_all; exact ⟨h.1, fun _ => by simp [hwn, h.2]⟩
  have hCrossCon : ∀ (r : Fin n) (c : Fin (3 * φ.length)), (colLit φ c).var.val < r.val →
      val (.hPort r ⟨c.val + 1, by omega⟩) = val (.hPort r ⟨c.val, by omega⟩) ∧
      val (.vPort ⟨r.val - 1, by omega⟩ c) = val (.vPort r c) := by
    intro r c hgt
    refine all_tiles_truth_tables.2.1 (val (.hPort r ⟨c.val, by omega⟩)) (val (.hPort r ⟨c.val + 1, by omega⟩))
      (val (.vPort r c)) (val (.vPort ⟨r.val - 1, by omega⟩ c)) (val (.tileCross r c ⟨0, by omega⟩))
      (val (.tileCross r c ⟨1, by omega⟩)) (val (.tileCross r c ⟨2, by omega⟩))
      (val (.tileCross r c ⟨3, by omega⟩)) (val (.tileCross r c ⟨4, by omega⟩)) ?_
    rw [List.all_eq_true]; intro cl0 hcl0
    have hmG : ((cl0.1.1 + 114 * (c.val : ℤ), cl0.1.2 + 114 * (r.val : ℤ)),
        cl0.2.map fun lp => (tileCrossTag φ r c lp.1, lp.2)) ∈ activeClauseSpecs hn φ :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_flatMap.mpr ⟨c,
        List.mem_finRange _,
        by simp only [show ¬ (r.val ≤ (colLit φ c).var.val) by omega, ↓reduceIte]
           exact List.mem_map.mpr ⟨cl0, hcl0, rfl⟩⟩⟩)
    obtain ⟨lp, hlp, hs⟩ := hval _ hmG; rcases List.mem_map.mp hlp with ⟨⟨k0, p0⟩, hm0, rfl⟩
    refine List.any_eq_true.mpr ⟨(k0, p0), hm0, beq_iff_eq.mpr ?_⟩
    fin_cases k0 <;> simpa [tileCrossTag, env9] using hs
  have hHAll : ∀ (r : Fin n) (c : Fin (3 * φ.length + 1)), val (.hPort r c) = a r := by
    intro r ⟨cv, hcv⟩; induction cv with
    | zero => rfl
    | succ k ih =>
      have hstep : val (.hPort r ⟨k + 1, hcv⟩) = val (.hPort r ⟨k, by omega⟩) := by
        by_cases hle : r.val ≤ (colLit φ ⟨k, by omega⟩).var.val
        · exact (hTapCon r ⟨k, by omega⟩ hle).1
        · exact (hCrossCon r ⟨k, by omega⟩ (by omega)).1
      exact hstep.trans (ih (by omega))
  have hVAll : ∀ (c : Fin (3 * φ.length)) (r : ℕ) (hr : r < n), (colLit φ c).var.val ≤ r →
      val (.vPort ⟨r, hr⟩ c) = if colWantNeg φ c then !(a (colLit φ c).var) else a (colLit φ c).var := by
    intro c r; induction r with
    | zero => intro hr hle; rw [show (colLit φ c).var = ⟨0, hr⟩ from Fin.ext (by dsimp; omega),
        (hTapCon ⟨0, hr⟩ c (by dsimp; omega)).2 (by dsimp; omega), hHAll]
    | succ k ih =>
      intro hr hle; by_cases heq : (colLit φ c).var.val = k + 1
      · rw [show (colLit φ c).var = ⟨k + 1, hr⟩ from Fin.ext heq,
          (hTapCon ⟨k + 1, hr⟩ c (by dsimp; omega)).2 (by dsimp; omega), hHAll]
      · rw [← (hCrossCon ⟨k + 1, hr⟩ c (by dsimp; omega)).2]; exact ih (by omega) (by omega)
  refine ⟨a, fun cl hcl => ?_⟩; rcases List.mem_iff_getElem.mp hcl with ⟨j, hj, rfl⟩; let jf : Fin φ.length := ⟨j, hj⟩
  have hdisj := all_tiles_truth_tables.2.2.2.2.2.2
    (val (.vPort ⟨n - 1, by omega⟩ ⟨3 * j, by omega⟩)) (val (.vPort ⟨n - 1, by omega⟩ ⟨3 * j + 1, by omega⟩))
    (val (.vPort ⟨n - 1, by omega⟩ ⟨3 * j + 2, by omega⟩)) (val (.cap jf ⟨0, by omega⟩))
    (val (.cap jf ⟨1, by omega⟩)) (val (.cap jf ⟨2, by omega⟩)) (val (.cap jf ⟨3, by omega⟩))
    (val (.cap jf ⟨4, by omega⟩)) (by
      rw [List.all_eq_true]; intro cl0 hcl0
      have hmG : ((cl0.1.1 + 342 * (j : ℤ), cl0.1.2 + 114 * (n : ℤ)),
          cl0.2.map fun lp => (capTag hn φ jf lp.1, lp.2)) ∈ activeClauseSpecs hn φ :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨jf, List.mem_finRange _, List.mem_map.mpr ⟨cl0, hcl0, rfl⟩⟩)
      obtain ⟨lp, hlp, hs⟩ := hval _ hmG; rcases List.mem_map.mp hlp with ⟨⟨k0, p0⟩, hm0, rfl⟩
      refine List.any_eq_true.mpr ⟨(k0, p0), hm0, beq_iff_eq.mpr ?_⟩
      fin_cases k0 <;> simpa [capTag, env8] using hs)
  rw [hVAll ⟨3 * j, by omega⟩ (n - 1) (by omega) (Nat.le_sub_one_of_lt (Fin.isLt _)),
      hVAll ⟨3 * j + 1, by omega⟩ (n - 1) (by omega) (Nat.le_sub_one_of_lt (Fin.isLt _)),
      hVAll ⟨3 * j + 2, by omega⟩ (n - 1) (by omega) (Nat.le_sub_one_of_lt (Fin.isLt _))] at hdisj
  rcases colLit_eval φ a jf with ⟨h0, h1, h2⟩; rw [h0, h1, h2] at hdisj; unfold evalGJS3Clause
  rcases hdisj with h | h | h <;> dsimp only [jf] at h
  · simp [h]
  · have h1' : evalGJS2Lit a φ[j].2.1 = true := by simpa using h
    simp [h1']
  · simp [h]

/-- End-to-end computable many-one reduction from `GJS3SAT n` to `PlanarKMeansInstance` matching
`PlanarKMeansWanted.lean` (`facebookresearch/atlas-lean@fa4d5f05`). -/
def reduce3SATToPlanarKMeansWanted {n : ℕ} (φ : GJS3SAT n) : PlanarKMeansInstance :=
  if hn : 1 ≤ n then (buildTiledSystem hn φ).toPlanarKMeans else ([intPt (0, 0)], 1, intRatCode 0)

/-- **Flagship `MNV '12` `PlanarKMeansWanted.lean` Complete Discharge Theorem
(`mnv12_planarKMeans_wanted_discharge`):**
Simultaneously discharges both specifications of `planarKMeans_npComplete` from
`WantedExt/Complexity/NPComplete/PlanarKMeansWanted.lean` in
https://github.com/facebookresearch/atlas-lean/tree/fa4d5f05
(`Mahajan–Nimbhorkar–Varadarajan '12`, `doi:10.1016/j.tcs.2010.05.034`). -/
theorem mnv12_planarKMeans_wanted_discharge :
    (∀ i : PlanarKMeansInstance,
      (PlanarKMeansWellFormed i ∧ PlanarKMeansFeasible i) ↔
        ∃ assign : List ℕ, assign.length = i.1.length ∧ checkPlanarKMeansCert i assign = true) ∧
    (∀ {n : ℕ} (φ : GJS3SAT n),
      PlanarKMeansWellFormed (reduce3SATToPlanarKMeansWanted φ) ∧
      (IsSat3SAT φ ↔ PlanarKMeansFeasible (reduce3SATToPlanarKMeansWanted φ))) := by
  refine ⟨planarKMeans_np_cert_iff, fun {n} φ => ?_⟩
  unfold reduce3SATToPlanarKMeansWanted
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte]; have hsys := cycleClauseSystem_iff_planarKMeans (buildTiledSystem hn φ)
    exact ⟨hsys.1, (buildTiledSystem_isSat_iff hn φ).trans hsys.2⟩
  · simp only [hn, ↓reduceDIte]
    have h0 : n = 0 := by omega
    subst h0
    refine ⟨⟨fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        exact ⟨(intRatCode_val_and_den 0).2 ▸ Nat.zero_lt_one, (intRatCode_val_and_den 0).2 ▸ Nat.zero_lt_one⟩,
      le_refl 1, (intRatCode_val_and_den 0).2 ▸ Nat.zero_lt_one⟩,
      ⟨fun _ => ⟨fun _ => !₂[0, 0], by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [(intRatCode_val_and_den 0).1]
        refine le_trans (ciInf_le (Set.finite_range _).bddBelow ⟨0, Nat.zero_lt_one⟩) ?_
        rw [planarPoint_dist_sq]; dsimp [intPt]; rw [(intRatCode_val_and_den 0).1]; norm_num⟩,
       fun _ => ⟨fun i => Fin.elim0 i, fun cl _ => Fin.elim0 cl.1.var⟩⟩⟩

/-! ## Section 3: `ACKS '15` / `LSW '17` — `1.0013` Euclidean `k`-Means APX-Hardness in `O(log n)` Dimensions -/

/-- **`ACKS '15` Johnson–Lindenstrauss `k`-Means Cost Preservation (`acks15_jl_kmeans_cost_preservation`):**
Any `(1 ± ε)` pairwise squared-distance preserving projection `f : Vec d → Vec d'` preserves every
cluster's optimal `1`-means cost and every `k`-partition's total `k`-means cost within `(1 ± ε)`
(`Awasthi–Charikar–Krishnaswamy–Sinop '15`, *SoCG '15*,
https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-34). -/
theorem acks15_jl_kmeans_cost_preservation {N d d' : ℕ} (P : Fin N → Vec d) (f : Vec d → Vec d')
    {ε : ℝ} (_hε0 : 0 ≤ ε) (_hε1 : ε < 1)
    (hJL : ∀ i j : Fin N, (1 - ε) * sqDist (P i) (P j) ≤ sqDist (f (P i)) (f (P j)) ∧
      sqDist (f (P i)) (f (P j)) ≤ (1 + ε) * sqDist (P i) (P j)) :
    (∀ Q : Finset (Fin N), Q.Nonempty →
      (1 - ε) * clusterCost P Q (clusterCentroid P Q) ≤
        clusterCost (f ∘ P) Q (clusterCentroid (f ∘ P) Q) ∧
      clusterCost (f ∘ P) Q (clusterCentroid (f ∘ P) Q) ≤
        (1 + ε) * clusterCost P Q (clusterCentroid P Q)) ∧
    (∀ (k : ℕ) (part : Fin N → Fin k),
      (1 - ε) * (∑ j : Fin k, clusterCost P (Finset.univ.filter fun i => part i = j)
          (clusterCentroid P (Finset.univ.filter fun i => part i = j))) ≤
        (∑ j : Fin k, clusterCost (f ∘ P) (Finset.univ.filter fun i => part i = j)
          (clusterCentroid (f ∘ P) (Finset.univ.filter fun i => part i = j))) ∧
      (∑ j : Fin k, clusterCost (f ∘ P) (Finset.univ.filter fun i => part i = j)
          (clusterCentroid (f ∘ P) (Finset.univ.filter fun i => part i = j))) ≤
        (1 + ε) * (∑ j : Fin k, clusterCost P (Finset.univ.filter fun i => part i = j)
          (clusterCentroid P (Finset.univ.filter fun i => part i = j)))) := by
  have hOne : ∀ Q : Finset (Fin N), Q.Nonempty →
      (1 - ε) * clusterCost P Q (clusterCentroid P Q) ≤
        clusterCost (f ∘ P) Q (clusterCentroid (f ∘ P) Q) ∧
      clusterCost (f ∘ P) Q (clusterCentroid (f ∘ P) Q) ≤
        (1 + ε) * clusterCost P Q (clusterCentroid P Q) := fun Q hQ => by
    have hpos : (0 : ℝ) < 2 * (Q.card : ℝ) := by
      have : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ); linarith
    have hP := clusterCost_eq_half_pairwise P Q hQ; have hfP := clusterCost_eq_half_pairwise (f ∘ P) Q hQ
    have hlo : (1 - ε) * (2 * (Q.card : ℝ) * clusterCost P Q (clusterCentroid P Q)) ≤
        2 * (Q.card : ℝ) * clusterCost (f ∘ P) Q (clusterCentroid (f ∘ P) Q) := by
      rw [hP, hfP, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hJL i j).1
    have hhi : 2 * (Q.card : ℝ) * clusterCost (f ∘ P) Q (clusterCentroid (f ∘ P) Q) ≤
        (1 + ε) * (2 * (Q.card : ℝ) * clusterCost P Q (clusterCentroid P Q)) := by
      rw [hP, hfP, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hJL i j).2
    exact ⟨le_of_mul_le_mul_left (by linarith) hpos, le_of_mul_le_mul_left (by linarith) hpos⟩
  refine ⟨hOne, fun k part => ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j _ => ?_, Finset.sum_le_sum fun j _ => ?_⟩ <;> {
    rcases (Finset.univ.filter fun i => part i = j).eq_empty_or_nonempty with hE | hNE
    · simp [hE, clusterCost]
    · first | exact (hOne _ hNE).1 | exact (hOne _ hNE).2 }

/-- `k`-th ordered edge `(u, v)` (`u < v`) of `G : GJSGraph n`. -/
abbrev lswEdgeAt {n : ℕ} (G : GJSGraph n) (k : Fin (orderedEdges G).length) : Fin n × Fin n :=
  (orderedEdges G).get k

/-- `LSW '17` edge-incidence point `e_k ∈ {0, 1}^n` for the `k`-th ordered edge of `G : GJSGraph n`. -/
def lswEdgePoint {n : ℕ} (G : GJSGraph n) (k : Fin (orderedEdges G).length) : Vec n :=
  fun v => if v = (lswEdgeAt G k).1 ∨ v = (lswEdgeAt G k).2 then 1 else 0

/-- Triangle-freeness predicate for simple graphs `G : GJSGraph n`. -/
def IsTriangleFree {n : ℕ} (G : GJSGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w ≠ true

/-- Degree of vertex `v` in an edge subset `S` of `orderedEdges G`. -/
def lswSubDeg {n : ℕ} (G : GJSGraph n) (S : Finset (Fin (orderedEdges G).length)) (v : Fin n) : ℕ :=
  (S.filter fun k => (lswEdgeAt G k).1 = v ∨ (lswEdgeAt G k).2 = v).card

/-- Vertex subset `U` covers every edge in edge subset `S`. -/
def IsEdgeSubsetVC {n : ℕ} (G : GJSGraph n) (S : Finset (Fin (orderedEdges G).length))
    (U : Finset (Fin n)) : Prop :=
  ∀ k ∈ S, (lswEdgeAt G k).1 ∈ U ∨ (lswEdgeAt G k).2 ∈ U

/-- Vertex cover predicate on all ordered edges of `G : GJSGraph n`. -/
def IsGraphVertexCover {n : ℕ} (G : GJSGraph n) (U : Finset (Fin n)) : Prop :=
  IsEdgeSubsetVC G Finset.univ U
private theorem lswEdgeAt_prop {n : ℕ} (G : GJSGraph n) (k : Fin (orderedEdges G).length) :
    (lswEdgeAt G k).1.val < (lswEdgeAt G k).2.val ∧ G.adj (lswEdgeAt G k).1 (lswEdgeAt G k).2 = true :=
  (mem_orderedEdges_iff G _ _).mp (List.get_mem (orderedEdges G) k)
private theorem lswSubDeg_sum {n : ℕ} (G : GJSGraph n) (S : Finset (Fin (orderedEdges G).length)) :
    ∑ v : Fin n, lswSubDeg G S v = 2 * S.card := by
  have h1 : ∀ v : Fin n, lswSubDeg G S v =
      ∑ k ∈ S, if (lswEdgeAt G k).1 = v ∨ (lswEdgeAt G k).2 = v then 1 else 0 := fun v => by
    unfold lswSubDeg; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
  have h2 : ∀ k ∈ S, (∑ v : Fin n, if (lswEdgeAt G k).1 = v ∨ (lswEdgeAt G k).2 = v then 1 else 0) = 2 := by
    intro k _; set p := lswEdgeAt G k with hp
    have hlt : p.1.val < p.2.val := hp ▸ (lswEdgeAt_prop G k).1
    have hne : p.1 ≠ p.2 := fun h => by have := congrArg Fin.val h; omega
    have hsp : ∀ v : Fin n, (if p.1 = v ∨ p.2 = v then 1 else 0) =
        (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0) := fun v => by
      by_cases ha : v = p.1
      · subst ha; simp [hne]
      · by_cases hb : v = p.2
        · subst hb; simp [ha]
        · simp [ha, hb, Ne.symm]
    rw [Finset.sum_congr rfl fun v _ => hsp v, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; ring

/-- Exact `1`-means centroid cost identity for edge-incidence vectors:
`cost(S) = 2 |S| - (∑_v d_S(v)²) / |S|`. -/
theorem lsw_cluster_cost_eq {n : ℕ} (G : GJSGraph n)
    (S : Finset (Fin (orderedEdges G).length)) (hS : S.Nonempty) :
    clusterCost (lswEdgePoint G) S (clusterCentroid (lswEdgePoint G) S) =
      2 * (S.card : ℝ) - (∑ v : Fin n, (lswSubDeg G S v : ℝ) ^ 2) / (S.card : ℝ) := by
  have hs0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  unfold clusterCost clusterCentroid sqDist; rw [Finset.sum_comm]
  have hcoord : ∀ v : Fin n, ∑ k ∈ S,
      (lswEdgePoint G k v - (∑ j ∈ S, lswEdgePoint G j v) / (S.card : ℝ)) ^ 2 =
      (lswSubDeg G S v : ℝ) - (lswSubDeg G S v : ℝ) ^ 2 / (S.card : ℝ) := fun v => by
    have hsum : ∑ k ∈ S, lswEdgePoint G k v = (lswSubDeg G S v : ℝ) := by
      unfold lswEdgePoint lswSubDeg
      have : ∀ k ∈ S, (if v = (lswEdgeAt G k).1 ∨ v = (lswEdgeAt G k).2 then (1 : ℝ) else 0) =
          if (lswEdgeAt G k).1 = v ∨ (lswEdgeAt G k).2 = v then 1 else 0 := fun _ _ => by
        congr 1; exact propext (or_congr eq_comm eq_comm)
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsq : ∑ k ∈ S, (lswEdgePoint G k v) ^ 2 = (lswSubDeg G S v : ℝ) := by
      rw [← hsum]; exact Finset.sum_congr rfl fun k _ => by unfold lswEdgePoint; split_ifs <;> norm_num
    set μ : ℝ := (lswSubDeg G S v : ℝ) / (S.card : ℝ); rw [hsum]
    rw [Finset.sum_congr rfl (fun k _ => show (lswEdgePoint G k v - μ) ^ 2 =
          (lswEdgePoint G k v) ^ 2 - 2 * μ * lswEdgePoint G k v + μ ^ 2 by ring),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsq, hsum]
    dsimp only [μ]; field_simp [hs0]; ring
  rw [Finset.sum_congr rfl fun v _ => hcoord v, Finset.sum_sub_distrib, ← Finset.sum_div,
    show ∑ v : Fin n, (lswSubDeg G S v : ℝ) = 2 * (S.card : ℝ) by exact_mod_cast lswSubDeg_sum G S]
private theorem lswSubDeg_star_le_one {n : ℕ} (G : GJSGraph n)
    (I : Finset (Fin (orderedEdges G).length)) (u v : Fin n) (hvu : v ≠ u)
    (hstar : ∀ k ∈ I, (lswEdgeAt G k).1 = u ∨ (lswEdgeAt G k).2 = u) : lswSubDeg G I v ≤ 1 := by
  unfold lswSubDeg; refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
  have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
  have hu1 := hstar k₁ (Finset.mem_filter.mp hk₁).1; have hu2 := hstar k₂ (Finset.mem_filter.mp hk₂).1
  have hlt1 := (lswEdgeAt_prop G k₁).1; have hlt2 := (lswEdgeAt_prop G k₂).1
  let es := orderedEdges G
  have heq : es[k₁.val] = es[k₂.val] := by
    change lswEdgeAt G k₁ = lswEdgeAt G k₂
    rcases hu1 with ha | ha <;> rcases h1 with hb | hb <;> rcases hu2 with hc | hc <;> rcases h2 with hd | hd
    all_goals first | exact absurd (hb.symm.trans ha) hvu | exact absurd (hd.symm.trans hc) hvu |
      exact Prod.ext (ha.trans hc.symm) (hb.trans hd.symm) | exact Prod.ext (hb.trans hd.symm) (ha.trans hc.symm) |
      (exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb;
       have := congrArg Fin.val hc; have := congrArg Fin.val hd; omega)
  exact Fin.ext ((List.Nodup.getElem_inj_iff (orderedEdges_nodup G)).mp heq)
private theorem lsw_star_cost {n : ℕ} (G : GJSGraph n) (A : Finset (Fin (orderedEdges G).length))
    (hAne : A.Nonempty) (u : Fin n) (hu : ∀ e ∈ A, (lswEdgeAt G e).1 = u ∨ (lswEdgeAt G e).2 = u) :
    clusterCost (lswEdgePoint G) A (clusterCentroid (lswEdgePoint G) A) = (A.card : ℝ) - 1 := by
  rw [lsw_cluster_cost_eq G A hAne]
  have hdu : lswSubDeg G A u = A.card := by unfold lswSubDeg; rw [Finset.filter_true_of_mem fun e he => hu e he]
  have hsq : ∑ v : Fin n, (lswSubDeg G A v : ℝ) ^ 2 = (A.card : ℝ) ^ 2 + (A.card : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdu]
    have h1 : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G A v : ℝ) ^ 2 =
        ∑ v ∈ Finset.univ.erase u, (lswSubDeg G A v : ℝ) := Finset.sum_congr rfl fun v hv => by
      have := lswSubDeg_star_le_one G A u v (Finset.mem_erase.mp hv).1 hu; interval_cases lswSubDeg G A v <;> norm_num
    have h2 := lswSubDeg_sum G A; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdu] at h2
    have h2r : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G A v : ℝ) = (A.card : ℝ) := by
      exact_mod_cast (by omega : ∑ v ∈ Finset.univ.erase u, lswSubDeg G A v = A.card)
    rw [h1, h2r]
  have hA0 : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hAne).ne'
  rw [hsq]; field_simp [hA0]; ring

/-- **`LSW '17` Triangle-Free Single-Cluster Vertex-Cover Lower Bound
(`lsw17_triangleFree_cluster_vc_bound`):**
In any triangle-free simple graph `G : GJSGraph n`, every nonempty edge cluster `S` admits a nonempty
vertex cover `U` of `S` with `cost(S) ≥ (|S| - 1) + (1 / 2) * (|U| - 1)`
(`Lee–Schmidt–Wright '17`, *IPL '17*, `doi:10.1016/j.ipl.2016.11.009`). -/
theorem lsw17_triangleFree_cluster_vc_bound {n : ℕ} (G : GJSGraph n) (hTF : IsTriangleFree G)
    (S : Finset (Fin (orderedEdges G).length)) (hS : S.Nonempty) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ IsEdgeSubsetVC G S U ∧
      ((S.card : ℝ) - 1) + (1 / 2 : ℝ) * ((U.card : ℝ) - 1) ≤
        clusterCost (lswEdgePoint G) S (clusterCentroid (lswEdgePoint G) S) := by
  classical
  obtain ⟨k0, hk0⟩ := hS
  have hVne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨(lswEdgeAt G k0).1, Finset.mem_univ _⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (lswSubDeg G S) hVne
  set s := S.card; set d₀ := lswSubDeg G S u; have hs1 : 1 ≤ s := Finset.card_pos.mpr ⟨k0, hk0⟩
  have hd0_pos : 1 ≤ d₀ := le_trans (Finset.card_pos.mpr ⟨k0, Finset.mem_filter.mpr ⟨hk0, Or.inl rfl⟩⟩)
    (hu_max _ (Finset.mem_univ _))
  have hd0_le : d₀ ≤ s := Finset.card_le_card (Finset.filter_subset _ S)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hd1 : d₀ = 1
  · rw [lsw_cluster_cost_eq G S ⟨k0, hk0⟩]; let U : Finset (Fin n) := S.image fun k => (lswEdgeAt G k).1
    refine ⟨U, ⟨_, Finset.mem_image.mpr ⟨k0, hk0, rfl⟩⟩, fun k hk => Or.inl (Finset.mem_image.mpr ⟨k, hk, rfl⟩), ?_⟩
    have hUle : (U.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast Finset.card_image_le
    have hsq : ∑ v : Fin n, (lswSubDeg G S v : ℝ) ^ 2 ≤ 2 * (s : ℝ) := by
      have hsum : ∑ v : Fin n, (lswSubDeg G S v : ℝ) = 2 * (s : ℝ) := by exact_mod_cast lswSubDeg_sum G S
      refine le_trans (Finset.sum_le_sum fun v _ => ?_) (le_of_eq hsum)
      have hle : (lswSubDeg G S v : ℝ) ≤ 1 := by exact_mod_cast hd1 ▸ hu_max v (Finset.mem_univ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) (lswSubDeg G S v)]
    have hdiv : (∑ v : Fin n, (lswSubDeg G S v : ℝ) ^ 2) / (s : ℝ) ≤ 2 := (div_le_iff₀ hs_pos).mpr (by linarith)
    have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  · by_cases hds : d₀ = s
    · have hSstar : ∀ k ∈ S, (lswEdgeAt G k).1 = u ∨ (lswEdgeAt G k).2 = u := by
        have hcle : S.card ≤ (S.filter fun k => (lswEdgeAt G k).1 = u ∨ (lswEdgeAt G k).2 = u).card := by
          change s ≤ d₀; omega
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset
          (fun k => (lswEdgeAt G k).1 = u ∨ (lswEdgeAt G k).2 = u) S) hcle
        intro k hk; rw [← heq] at hk; exact (Finset.mem_filter.mp hk).2
      refine ⟨{u}, Finset.singleton_nonempty u, fun k hk => by simpa using hSstar k hk, ?_⟩
      rw [lsw_star_cost G S ⟨k0, hk0⟩ u hSstar]
      simp only [Finset.card_singleton, Nat.cast_one, sub_self, mul_zero, add_zero]
      exact le_refl _
    · rw [lsw_cluster_cost_eq G S ⟨k0, hk0⟩]
      let Iu := S.filter fun k => (lswEdgeAt G k).1 = u ∨ (lswEdgeAt G k).2 = u
      let R := S \ Iu; set r := R.card; have hIu_sub : Iu ⊆ S := Finset.filter_subset _ S
      have hr_eq : d₀ + r = s := by
        have h1 : R.card = S.card - Iu.card := Finset.card_sdiff_of_subset hIu_sub
        have h2 : Iu.card = d₀ := rfl
        have h3 : S.card = s := rfl
        omega
      have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
      have hR_no_u : ∀ k ∈ R, (lswEdgeAt G k).1 ≠ u ∧ (lswEdgeAt G k).2 ≠ u := fun k hk => by
        have hni := (Finset.mem_sdiff.mp hk).2
        exact ⟨fun h => hni (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk).1, Or.inl h⟩),
               fun h => hni (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk).1, Or.inr h⟩)⟩
      have hdeg_add : ∀ v : Fin n, lswSubDeg G S v = lswSubDeg G Iu v + lswSubDeg G R v := fun v => by
        unfold lswSubDeg; rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
          ← Finset.filter_union, Finset.union_sdiff_of_subset hIu_sub]
      have hIu_le1 : ∀ v : Fin n, v ≠ u → lswSubDeg G Iu v ≤ 1 := fun v hvu =>
        lswSubDeg_star_le_one G Iu u v hvu (fun k hk => (Finset.mem_filter.mp hk).2)
      have hIu_adj : ∀ v : Fin n, v ≠ u → 1 ≤ lswSubDeg G Iu v → G.adj u v = true := fun v hvu hpos => by
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        have h1 := (Finset.mem_filter.mp hk).2; have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hadj := (lswEdgeAt_prop G k).2; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.symm.trans h2) hvu
        · rw [← h1, ← h2, G.symm]; exact hadj
        · rw [← h1, ← h2]; exact hadj
        · exact absurd (h1.symm.trans h2) hvu
      have hCross_le : ∑ v ∈ Finset.univ.erase u, lswSubDeg G Iu v * lswSubDeg G R v ≤ r := by
        have h1 : ∀ v ∈ Finset.univ.erase u, lswSubDeg G Iu v * lswSubDeg G R v =
            ∑ k ∈ R, if (lswEdgeAt G k).1 = v ∨ (lswEdgeAt G k).2 = v then lswSubDeg G Iu v else 0 := fun v _ => by
          unfold lswSubDeg; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine le_trans (Finset.sum_le_sum (g := fun _ => 1) fun k hk => ?_) (by simp [r])
        set p := lswEdgeAt G k with hp
        have hlt : p.1.val < p.2.val := hp ▸ (lswEdgeAt_prop G k).1
        have hne : p.1 ≠ p.2 := fun h => by have := congrArg Fin.val h; omega
        have hnou : p.1 ≠ u ∧ p.2 ≠ u := hR_no_u k hk
        have hsp : ∀ v ∈ Finset.univ.erase u,
            (if p.1 = v ∨ p.2 = v then lswSubDeg G Iu v else 0) =
            (if v = p.1 then lswSubDeg G Iu v else 0) +
            (if v = p.2 then lswSubDeg G Iu v else 0) := fun v _ => by
          by_cases ha : v = p.1
          · subst ha; simp [hne]
          · by_cases hb : v = p.2
            · subst hb; simp [ha]
            · simp [ha, hb, Ne.symm]
        rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have hm1 : p.1 ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hnou.1, Finset.mem_univ _⟩
        have hm2 : p.2 ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hnou.2, Finset.mem_univ _⟩
        simp only [hm1, hm2, ↓reduceIte]
        have hb1 := hIu_le1 p.1 hnou.1; have hb2 := hIu_le1 p.2 hnou.2; by_contra hgt
        exact hTF u p.1 p.2 (hIu_adj p.1 hnou.1 (by omega)) (hp ▸ (lswEdgeAt_prop G k).2)
          (hIu_adj p.2 hnou.2 (by omega))
      obtain ⟨w, _, hw_max⟩ := Finset.exists_max_image Finset.univ (lswSubDeg G R) hVne
      set d₁ := lswSubDeg G R w
      have hd1_pos : 1 ≤ d₁ := by
        obtain ⟨kr, hkr⟩ := hR_ne
        exact le_trans (Finset.card_pos.mpr ⟨kr, Finset.mem_filter.mpr ⟨hkr, Or.inl rfl⟩⟩)
          (hw_max _ (Finset.mem_univ _))
      have hd1_le_r : d₁ ≤ r := Finset.card_le_card (Finset.filter_subset _ R)
      have hd1_le_d0 : d₁ ≤ d₀ := le_trans (by rw [hdeg_add w]; omega) (hu_max w (Finset.mem_univ _))
      have hRu0 : lswSubDeg G R u = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k hk => by
        have := hR_no_u k hk; push Not; exact this)
      have hSumSq_le : ∑ v : Fin n, (lswSubDeg G S v : ℝ) ^ 2 ≤
          (d₀ : ℝ) ^ 2 + (d₀ : ℝ) + 2 * (r : ℝ) + 2 * (r : ℝ) * (d₁ : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hIu_u : lswSubDeg G Iu u = d₀ := by unfold lswSubDeg Iu; rw [Finset.filter_filter]; simp [d₀, lswSubDeg]
        have hIu_rest : ∑ v ∈ Finset.univ.erase u, lswSubDeg G Iu v = d₀ := by
          have h := lswSubDeg_sum G Iu; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hIu_u] at h
          have hc : Iu.card = d₀ := rfl; omega
        have hIu_sq : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G Iu v : ℝ) ^ 2 ≤ (d₀ : ℝ) := by
          have hIur : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G Iu v : ℝ) = (d₀ : ℝ) := by exact_mod_cast hIu_rest
          refine le_trans (Finset.sum_le_sum fun v hv => ?_) (le_of_eq hIur)
          have hle : (lswSubDeg G Iu v : ℝ) ≤ 1 := by exact_mod_cast hIu_le1 v (Finset.mem_erase.mp hv).1
          nlinarith [Nat.cast_nonneg (α := ℝ) (lswSubDeg G Iu v)]
        have hR_sq : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G R v : ℝ) ^ 2 ≤ 2 * (r : ℝ) * (d₁ : ℝ) := by
          have h := lswSubDeg_sum G R; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hRu0, zero_add] at h
          have hr2 : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G R v : ℝ) = 2 * (r : ℝ) := by exact_mod_cast h
          calc _ ≤ ∑ v ∈ Finset.univ.erase u, (d₁ : ℝ) * (lswSubDeg G R v : ℝ) := Finset.sum_le_sum fun v _ => by
                have hle : (lswSubDeg G R v : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hw_max v (Finset.mem_univ _)
                nlinarith [Nat.cast_nonneg (α := ℝ) (lswSubDeg G R v)]
            _ = (d₁ : ℝ) * ∑ v ∈ Finset.univ.erase u, (lswSubDeg G R v : ℝ) := (Finset.mul_sum ..).symm
            _ = 2 * (r : ℝ) * (d₁ : ℝ) := by rw [hr2]; ring
        have hexp : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G S v : ℝ) ^ 2 =
            (∑ v ∈ Finset.univ.erase u, (lswSubDeg G Iu v : ℝ) ^ 2) +
            2 * (∑ v ∈ Finset.univ.erase u, (lswSubDeg G Iu v : ℝ) * (lswSubDeg G R v : ℝ)) +
            (∑ v ∈ Finset.univ.erase u, (lswSubDeg G R v : ℝ) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by rw [hdeg_add v]; push_cast; ring
        have hcr : ∑ v ∈ Finset.univ.erase u, (lswSubDeg G Iu v : ℝ) * (lswSubDeg G R v : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hCross_le
        rw [hexp]; linarith
      let Rrest := R.filter fun k => ¬ ((lswEdgeAt G k).1 = w ∨ (lswEdgeAt G k).2 = w)
      let U : Finset (Fin n) := insert u (insert w (Rrest.image fun k => (lswEdgeAt G k).1))
      refine ⟨U, ⟨u, Finset.mem_insert_self ..⟩, fun k hk => ?_, ?_⟩
      · by_cases hiu : k ∈ Iu
        · rcases (Finset.mem_filter.mp hiu).2 with h | h
          · exact Or.inl (by rw [h]; simp [U])
          · exact Or.inr (by rw [h]; simp [U])
        · have hkr : k ∈ R := Finset.mem_sdiff.mpr ⟨hk, hiu⟩
          by_cases hw : (lswEdgeAt G k).1 = w ∨ (lswEdgeAt G k).2 = w
          · rcases hw with h | h
            · exact Or.inl (by rw [h]; simp [U])
            · exact Or.inr (by rw [h]; simp [U])
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkr, hw⟩, rfl⟩)))
      · have hRrest : Rrest.card = r - d₁ := by
          let Rw := R.filter fun k => (lswEdgeAt G k).1 = w ∨ (lswEdgeAt G k).2 = w
          have hEq : Rrest = R \ Rw := by ext k; simp only [Rrest, Rw, Finset.mem_filter, Finset.mem_sdiff]; tauto
          rw [hEq, Finset.card_sdiff_of_subset (Finset.filter_subset _ R)]; rfl
        have hU_le : U.card ≤ 2 + (r - d₁) := by
          have h1 : U.card ≤ (insert w (Rrest.image fun k => (lswEdgeAt G k).1)).card + 1 :=
            Finset.card_insert_le u _
          have h2 : (insert w (Rrest.image fun k => (lswEdgeAt G k).1)).card ≤
              (Rrest.image fun k => (lswEdgeAt G k).1).card + 1 := Finset.card_insert_le w _
          have h3 : (Rrest.image fun k => (lswEdgeAt G k).1).card ≤ Rrest.card := Finset.card_image_le
          omega
        have hUr : (U.card : ℝ) ≤ 2 + (r : ℝ) - (d₁ : ℝ) := by
          have h1 : (U.card : ℝ) ≤ ((2 + (r - d₁) : ℕ) : ℝ) := by exact_mod_cast hU_le
          rw [Nat.cast_add, Nat.cast_sub hd1_le_r, Nat.cast_ofNat] at h1; linarith
        have hsr : (s : ℝ) = (d₀ : ℝ) + (r : ℝ) := by exact_mod_cast hr_eq.symm
        have hd0r : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (show 2 ≤ d₀ by omega)
        have hd1r : (1 : ℝ) ≤ (d₁ : ℝ) ∧ (d₁ : ℝ) ≤ (d₀ : ℝ) ∧ (d₁ : ℝ) ≤ (r : ℝ) :=
          ⟨by exact_mod_cast hd1_pos, by exact_mod_cast hd1_le_d0, by exact_mod_cast hd1_le_r⟩
        have hAlg : 0 ≤ (r : ℝ) * ((r : ℝ) + 3 * ((d₀ : ℝ) - (d₁ : ℝ)) - 3) + (d₀ : ℝ) * ((d₁ : ℝ) - 1) := by
          by_cases h1 : r = 1
          · have : d₁ = 1 := by omega
            rw [h1, this]; push_cast; nlinarith
          · by_cases h2 : r = 2
            · rw [h2]; push_cast; nlinarith
            · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
              nlinarith
        have hDiv := div_le_div_of_nonneg_right hSumSq_le (le_of_lt hs_pos)
        have hKey : ((d₀ : ℝ) ^ 2 + (d₀ : ℝ) + 2 * (r : ℝ) + 2 * (r : ℝ) * (d₁ : ℝ)) / (s : ℝ) ≤
            2 * (s : ℝ) - (((s : ℝ) - 1) + (1 / 2 : ℝ) * (1 + (r : ℝ) - (d₁ : ℝ))) := by
          rw [div_le_iff₀ hs_pos]; nlinarith [hsr, hAlg]
        linarith

/-- Concrete triangle-freeness guard (`K₃`) and `P₄`/`C₄` excess witnesses
(`lsw_k3_guard_and_p4_c4_excess_witnesses`):
1. On `K₃` (`3` edges), `cost = 2 = |E| - 1` yet every vertex cover has size `≥ 2`, proving
   triangle-freeness is strictly required in `lsw17_triangleFree_cluster_vc_bound`;
2. On `P₄` (`3` edges, triangle-free), `cost = 8 / 3 = (3 - 1) + 2 / 3`;
3. On `C₄` (`4` edges, triangle-free), `cost = 4 = (4 - 1) + 1`. -/
theorem lsw_k3_guard_and_p4_c4_excess_witnesses :
    let K3 : GJSGraph 3 := graphFromEdges 3 [(0, 1), (1, 2), (0, 2)]
    let P4 : GJSGraph 4 := graphFromEdges 4 [(0, 1), (1, 2), (2, 3)]
    let C4 : GJSGraph 4 := graphFromEdges 4 [(0, 1), (1, 2), (2, 3), (3, 0)]
    (clusterCost (lswEdgePoint K3) Finset.univ (clusterCentroid (lswEdgePoint K3) Finset.univ) = 2 ∧
      ∀ U : Finset (Fin 3), IsGraphVertexCover K3 U → 2 ≤ U.card) ∧
    (IsTriangleFree P4 ∧
      clusterCost (lswEdgePoint P4) Finset.univ (clusterCentroid (lswEdgePoint P4) Finset.univ) = 8 / 3) ∧
    (IsTriangleFree C4 ∧
      clusterCost (lswEdgePoint C4) Finset.univ (clusterCentroid (lswEdgePoint C4) Finset.univ) = 4) := by
  intro K3 P4 C4
  have hK3len : (orderedEdges K3).length = 3 := by decide
  have hP4len : (orderedEdges P4).length = 3 := by decide
  have hC4len : (orderedEdges C4).length = 4 := by decide
  refine ⟨⟨?_, fun U hU => ?_⟩, ⟨by unfold IsTriangleFree; decide, ?_⟩, ⟨by unfold IsTriangleFree; decide, ?_⟩⟩
  · rw [lsw_cluster_cost_eq K3 Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)]
    have hd : ∀ v : Fin 3, lswSubDeg K3 Finset.univ v = 2 := by decide
    simp [hd, hK3len]; norm_num
  · by_contra hlt
    have hcm : 2 ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ U).card)
    have hpair : ∃ a b : Fin 3, a.val < b.val ∧ a ∉ U ∧ b ∉ U := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
      · exact ⟨x, y, h, (Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2⟩
      · exact ⟨y, x, h, (Finset.mem_sdiff.mp hy).2, (Finset.mem_sdiff.mp hx).2⟩
    rcases hpair with ⟨a, b, hab, ha, hb⟩
    have hadj : K3.adj a b = true := by fin_cases a <;> fin_cases b <;> first | omega | decide
    rcases List.mem_iff_getElem.mp ((mem_orderedEdges_iff K3 a b).mpr ⟨hab, hadj⟩) with ⟨idx, hidx, heq⟩
    have hcov := hU ⟨idx, hidx⟩ (Finset.mem_univ _); unfold lswEdgeAt at hcov
    rw [List.get_eq_getElem, heq] at hcov; exact hcov.elim ha hb
  · rw [lsw_cluster_cost_eq P4 Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)]
    have hsum : ∑ v : Fin 4, (lswSubDeg P4 Finset.univ v : ℝ) ^ 2 = 10 := by
      have h0 : lswSubDeg P4 Finset.univ 0 = 1 := by decide
      have h1 : lswSubDeg P4 Finset.univ 1 = 2 := by decide
      have h2 : lswSubDeg P4 Finset.univ 2 = 2 := by decide
      have h3 : lswSubDeg P4 Finset.univ 3 = 1 := by decide
      rw [Fin.sum_univ_four, h0, h1, h2, h3]; norm_num
    rw [hsum, Finset.card_univ, Fintype.card_fin, hP4len]; norm_num
  · rw [lsw_cluster_cost_eq C4 Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)]
    have hd : ∀ v : Fin 4, lswSubDeg C4 Finset.univ v = 2 := by decide
    simp [hd, hC4len]; norm_num

/-- **Global `LSW '17` `k`-Means ↔ Vertex-Cover Gap (`lsw17_global_kmeans_vc_gap`):**
For any triangle-free `G : GJSGraph n` with `m = (orderedEdges G).length` and `1 ≤ k ≤ m`:
1. *(Completeness)* Every vertex cover `U` of size `≤ k` yields a `k`-means clustering of cost `≤ m - k`;
2. *(Soundness)* Every `k`-means clustering with `k` centers has cost at least
   `(m - k) + (1 / 2) * (vc - k)` for every lower bound `vc` on vertex-cover size
   (`Lee–Schmidt–Wright '17`, `doi:10.1016/j.ipl.2016.11.009`). -/
theorem lsw17_global_kmeans_vc_gap {n k : ℕ} (G : GJSGraph n) (hTF : IsTriangleFree G)
    (hk1 : 1 ≤ k) (hkm : k ≤ (orderedEdges G).length) :
    (∀ U : Finset (Fin n), IsGraphVertexCover G U → U.card ≤ k →
      ∃ part : Fin (orderedEdges G).length → Fin k,
        (∑ j : Fin k, clusterCost (lswEdgePoint G) (Finset.univ.filter fun e => part e = j)
          (clusterCentroid (lswEdgePoint G) (Finset.univ.filter fun e => part e = j))) ≤
        ((orderedEdges G).length : ℝ) - (k : ℝ)) ∧
    (∀ (vc : ℕ) (_hvc : ∀ U : Finset (Fin n), IsGraphVertexCover G U → vc ≤ U.card)
       (c : Fin k → Vec n),
      (((orderedEdges G).length : ℝ) - (k : ℝ)) + (1 / 2 : ℝ) * ((vc : ℝ) - (k : ℝ)) ≤
        ∑ e : Fin (orderedEdges G).length, ⨅ j : Fin k, sqDist (lswEdgePoint G e) (c j)) := by
  classical
  set m := (orderedEdges G).length; refine ⟨fun U hU hUk => ?_, fun vc hvc c => ?_⟩
  · let F := U.powerset.filter (IsGraphVertexCover G)
    obtain ⟨U', hU'mem, hU'min⟩ := Finset.exists_min_image F Finset.card
      ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U), hU⟩⟩
    have hU'vc : IsGraphVertexCover G U' := (Finset.mem_filter.mp hU'mem).2
    have hU'le : U'.card ≤ k := le_trans (hU'min U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.Subset.refl U), hU⟩)) hUk
    have hPriv : ∀ u ∈ U', ∃ e : Fin m, ((lswEdgeAt G e).1 = u ∧ (lswEdgeAt G e).2 ∉ U') ∨
        ((lswEdgeAt G e).2 = u ∧ (lswEdgeAt G e).1 ∉ U') := fun u hu => by
      by_contra hall; push Not at hall
      have hvc' : IsGraphVertexCover G (U'.erase u) := fun e _ => by
        rcases hU'vc e (Finset.mem_univ _) with h1 | h2
        · by_cases h1u : (lswEdgeAt G e).1 = u
          · have h2in : (lswEdgeAt G e).2 ∈ U' := (hall e).1 h1u
            have hne : (lswEdgeAt G e).2 ≠ u := fun h => by
              have := (lswEdgeAt_prop G e).1; have := congrArg Fin.val (h1u.trans h.symm); omega
            exact Or.inr (Finset.mem_erase.mpr ⟨hne, h2in⟩)
          · exact Or.inl (Finset.mem_erase.mpr ⟨h1u, h1⟩)
        · by_cases h2u : (lswEdgeAt G e).2 = u
          · have h1in : (lswEdgeAt G e).1 ∈ U' := (hall e).2 h2u
            have hne : (lswEdgeAt G e).1 ≠ u := fun h => by
              have := (lswEdgeAt_prop G e).1; have := congrArg Fin.val (h.trans h2u.symm); omega
            exact Or.inl (Finset.mem_erase.mpr ⟨hne, h1in⟩)
          · exact Or.inr (Finset.mem_erase.mpr ⟨h2u, h2⟩)
      have hmem' : U'.erase u ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset ..)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hU'mem).1)), hvc'⟩
      have hle := hU'min _ hmem'; rw [Finset.card_erase_of_mem hu] at hle
      have := Finset.card_pos.mpr ⟨u, hu⟩; omega
    let privE (u : Fin n) : Fin m := if hu : u ∈ U' then Classical.choose (hPriv u hu) else ⟨0, by omega⟩
    have hPriv_inj : Set.InjOn privE U' := fun u₁ hu₁ u₂ hu₂ heq => by
      have hu₁' : u₁ ∈ U' := hu₁; have hu₂' : u₂ ∈ U' := hu₂
      have h1 : ((lswEdgeAt G (privE u₁)).1 = u₁ ∧ (lswEdgeAt G (privE u₁)).2 ∉ U') ∨
          ((lswEdgeAt G (privE u₁)).2 = u₁ ∧ (lswEdgeAt G (privE u₁)).1 ∉ U') := by
        simp only [privE, hu₁', ↓reduceDIte]; exact Classical.choose_spec (hPriv u₁ hu₁')
      have h2 : ((lswEdgeAt G (privE u₁)).1 = u₂ ∧ (lswEdgeAt G (privE u₁)).2 ∉ U') ∨
          ((lswEdgeAt G (privE u₁)).2 = u₂ ∧ (lswEdgeAt G (privE u₁)).1 ∉ U') := by
        rw [heq]; simp only [privE, hu₂', ↓reduceDIte]; exact Classical.choose_spec (hPriv u₂ hu₂')
      rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact a1.symm.trans a2
      · exact absurd (a2 ▸ hu₂') b1
      · exact absurd (a1.symm ▸ hu₁') b2
      · exact a1.symm.trans a2
    let Pcore := U'.image privE
    have hPcard : Pcore.card = U'.card := Finset.card_image_of_injOn hPriv_inj
    have hRestCard : k - U'.card ≤ (Finset.univ \ Pcore).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hPcard]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hRestCard
    let uL := U'.toList; let tL := T.toList
    have huLen : uL.length = U'.card := Finset.length_toList U'
    have htLen : tL.length = k - U'.card := by rw [Finset.length_toList, hTcard]
    have hPick : ∀ e : Fin m, ∃ j : Fin U'.card, (lswEdgeAt G e).1 = uL[j.val]'(by omega) ∨
        (lswEdgeAt G e).2 = uL[j.val]'(by omega) := fun e => by
      rcases hU'vc e (Finset.mem_univ _) with h | h
      · rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr h) with ⟨idx, hidx, heq⟩
        exact ⟨⟨idx, by change idx < uL.length at hidx; omega⟩, Or.inl heq.symm⟩
      · rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr h) with ⟨idx, hidx, heq⟩
        exact ⟨⟨idx, by change idx < uL.length at hidx; omega⟩, Or.inr heq.symm⟩
    let part : Fin m → Fin k := fun e =>
      if hT : e ∈ T then ⟨U'.card + tL.idxOf e, by
        have hlt : tL.idxOf e < tL.length := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hT); omega⟩
      else ⟨(Classical.choose (hPick e)).val, by have := (Classical.choose (hPick e)).isLt; omega⟩
    refine ⟨part, ?_⟩
    have hClust : ∀ j : Fin k, (Finset.univ.filter fun e => part e = j).Nonempty ∧
        ∃ u : Fin n, ∀ e ∈ Finset.univ.filter fun e => part e = j,
          (lswEdgeAt G e).1 = u ∨ (lswEdgeAt G e).2 = u := fun j => by
      by_cases hj : j.val < U'.card
      · let u := uL[j.val]'(by omega)
        have hu : u ∈ U' := Finset.mem_toList.mp (List.getElem_mem _)
        have hpe : privE u ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        have hpe_eq : part (privE u) = j := by
          dsimp only [part]; simp only [hpe, ↓reduceDIte]
          have hsp := Classical.choose_spec (hPick (privE u))
          have hp : ((lswEdgeAt G (privE u)).1 = u ∧ (lswEdgeAt G (privE u)).2 ∉ U') ∨
              ((lswEdgeAt G (privE u)).2 = u ∧ (lswEdgeAt G (privE u)).1 ∉ U') := by
            simp only [privE, hu, ↓reduceDIte]; exact Classical.choose_spec (hPriv u hu)
          have hcj_u : uL[(Classical.choose (hPick (privE u))).val]'(by omega) = u := by
            have hmem : uL[(Classical.choose (hPick (privE u))).val]'(by omega) ∈ U' :=
              Finset.mem_toList.mp (List.getElem_mem _)
            rcases hsp with hs | hs <;> rcases hp with ⟨a, b⟩ | ⟨a, b⟩
            · exact hs.symm.trans a
            · exact absurd (hs ▸ hmem) b
            · exact absurd (hs ▸ hmem) b
            · exact hs.symm.trans a
          have hidx := (List.Nodup.getElem_inj_iff (Finset.nodup_toList U')).mp hcj_u; exact Fin.ext hidx
        refine ⟨⟨privE u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe_eq⟩⟩, u, fun e he => ?_⟩
        have hpe' := (Finset.mem_filter.mp he).2; dsimp only [part] at hpe'
        split_ifs at hpe' with hT'
        · have := congrArg Fin.val hpe'; dsimp at this; omega
        · have hveq := congrArg Fin.val hpe'; dsimp at hveq
          have hsp := Classical.choose_spec (hPick e)
          rcases hsp with h | h <;> [exact Or.inl (by simpa [u, hveq] using h);
            exact Or.inr (by simpa [u, hveq] using h)]
      · let e0 := tL[j.val - U'.card]'(by omega)
        have he0 : e0 ∈ T := Finset.mem_toList.mp (List.getElem_mem _)
        have hpe0 : part e0 = j := by
          dsimp only [part]; simp only [he0, ↓reduceDIte]
          have hidx : tL.idxOf e0 = j.val - U'.card := List.Nodup.idxOf_getElem (Finset.nodup_toList T) _ _
          exact Fin.ext (by dsimp; omega)
        refine ⟨⟨e0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpe0⟩⟩, (lswEdgeAt G e0).1, fun e he => ?_⟩
        have hpe' := (Finset.mem_filter.mp he).2; dsimp only [part] at hpe'
        split_ifs at hpe' with hT'
        · have hveq := congrArg Fin.val hpe'; dsimp at hveq
          have hlt := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hT')
          have heq : e = e0 := by
            have hget := List.getElem_idxOf hlt
            have hidx : tL.idxOf e = j.val - U'.card := by omega
            have hget' : tL[j.val - U'.card]'(by omega) = e := by simp only [← hidx]; exact hget
            exact hget'.symm
          rw [heq]; exact Or.inl rfl
        · have hveq := congrArg Fin.val hpe'; have hlt := (Classical.choose (hPick e)).isLt
          dsimp at hveq; omega
    have hsum_eq : ∑ j : Fin k, clusterCost (lswEdgePoint G) (Finset.univ.filter fun e => part e = j)
        (clusterCentroid (lswEdgePoint G) (Finset.univ.filter fun e => part e = j)) =
        ∑ j : Fin k, (((Finset.univ.filter fun e => part e = j).card : ℝ) - 1) :=
      Finset.sum_congr rfl fun j _ => by obtain ⟨hne, u, hu⟩ := hClust j; exact lsw_star_cost G _ hne u hu
    have htot_nat : ∑ j : Fin k, (Finset.univ.filter fun e => part e = j).card = m := by
      simpa [Fintype.card_fin] using Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ) (g := part)
    have htot : ∑ j : Fin k, ((Finset.univ.filter fun e => part e = j).card : ℝ) = (m : ℝ) := by
      exact_mod_cast htot_nat
    rw [hsum_eq, Finset.sum_sub_distrib, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  · have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hex : ∀ e : Fin m, ∃ j : Fin k,
        sqDist (lswEdgePoint G e) (c j) = ⨅ l, sqDist (lswEdgePoint G e) (c l) := fun e => by
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun l => sqDist (lswEdgePoint G e) (c l))
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact ⟨j, le_antisymm (le_ciInf fun l => hj l (Finset.mem_univ l)) (ciInf_le (Set.finite_range _).bddBelow j)⟩
    let assign (e : Fin m) : Fin k := Classical.choose (hex e)
    let A (j : Fin k) : Finset (Fin m) := Finset.univ.filter fun e => assign e = j
    let NE := Finset.univ.filter fun j : Fin k => (A j).Nonempty
    have hNEsub : NE ⊆ Finset.univ := Finset.filter_subset _ _
    have hPart : ∑ e : Fin m, (⨅ l : Fin k, sqDist (lswEdgePoint G e) (c l)) =
        ∑ j ∈ NE, clusterCost (lswEdgePoint G) (A j) (c j) := by
      rw [Finset.sum_congr rfl fun e _ => (Classical.choose_spec (hex e)).symm,
        ← Finset.sum_fiberwise_of_maps_to (g := assign) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
        ← Finset.sum_subset hNEsub]
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => by
          change sqDist (lswEdgePoint G e) (c (assign e)) = sqDist (lswEdgePoint G e) (c j)
          rw [(Finset.mem_filter.mp he).2]
      · intro j _ hne
        have hne' : ¬ (A j).Nonempty := fun h => hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hAe : A j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        change ∑ i ∈ A j, _ = 0; rw [hAe]; exact Finset.sum_empty
    have hBnd : ∀ j ∈ NE, ∃ Uj : Finset (Fin n), Uj.Nonempty ∧ IsEdgeSubsetVC G (A j) Uj ∧
        (((A j).card : ℝ) - 1) + (1 / 2 : ℝ) * ((Uj.card : ℝ) - 1) ≤ clusterCost (lswEdgePoint G) (A j) (c j) := by
      intro j hj; have hne := (Finset.mem_filter.mp hj).2
      obtain ⟨Uj, hUne, hUvc, hUle⟩ := lsw17_triangleFree_cluster_vc_bound G hTF (A j) hne
      exact ⟨Uj, hUne, hUvc, le_trans hUle (centroid_minimizes_clusterCost (lswEdgePoint G) (A j) hne (c j))⟩
    let Uj (j : Fin k) : Finset (Fin n) := if hj : j ∈ NE then Classical.choose (hBnd j hj) else ∅
    have hUall : IsGraphVertexCover G (NE.biUnion Uj) := fun e _ => by
      have hj : assign e ∈ NE := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      have hUj : Uj (assign e) = Classical.choose (hBnd (assign e) hj) := by simp only [Uj, hj, ↓reduceDIte]
      rcases (Classical.choose_spec (hBnd (assign e) hj)).2.1 e
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) with h | h
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨assign e, hj, hUj.symm ▸ h⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨assign e, hj, hUj.symm ▸ h⟩)
    have hvc_le : (vc : ℝ) ≤ ∑ j ∈ NE, ((Uj j).card : ℝ) := by
      exact_mod_cast le_trans (hvc _ hUall) Finset.card_biUnion_le
    have hCard_sum : ∑ j ∈ NE, ((A j).card : ℝ) = (m : ℝ) := by
      have h1 : ∑ j : Fin k, (A j).card = m := by
        simpa [A, Fintype.card_fin] using Finset.sum_card_fiberwise_eq_card_filter
          (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ) (g := assign)
      exact_mod_cast (Finset.sum_subset hNEsub fun j _ hne => by
        have hne' : ¬ (A j).Nonempty := fun h => hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne')).trans h1
    have hNE_le : (NE.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.card_le_univ NE |>.trans_eq (Fintype.card_fin k))
    have hsum : ∑ j ∈ NE, ((((A j).card : ℝ) - 1) + (1 / 2 : ℝ) * (((Uj j).card : ℝ) - 1)) ≤
        ∑ j ∈ NE, clusterCost (lswEdgePoint G) (A j) (c j) :=
      Finset.sum_le_sum fun j hj => by
        have hsp := (Classical.choose_spec (hBnd j hj)).2.2
        have hUj : Uj j = Classical.choose (hBnd j hj) := by simp only [Uj, hj, ↓reduceDIte]
        rw [hUj]; exact hsp
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hCard_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    rw [hPart]; linarith

/-- **Flagship `ACKS '15` / `LSW '17` Constant `1.0013` APX-Hardness Transfer in `O(log n)`
Dimensions (`lsw17_constant_apx_gap_1_0013`):**
Composes `lsw17_global_kmeans_vc_gap` (`doi:10.1016/j.ipl.2016.11.009`) with
`acks15_jl_kmeans_cost_preservation` (https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-34):
on any triangle-free `4`-regular (`m = 2 n`) instance with `n / 2 ≤ k ≤ 2 n` and VC-soundness gap
`vc - k ≥ n / 250` (`250 * (vc - k) ≥ n`), even after a `(1 ± 10⁻⁵)` Johnson–Lindenstrauss
projection `f : Vec n → Vec d'` into `O(log n)` dimensions, the ratio of projected soundness cost
to projected completeness cost strictly exceeds **`1.0013`**! -/
theorem lsw17_constant_apx_gap_1_0013 {n k d' : ℕ} (G : GJSGraph n) (hTF : IsTriangleFree G)
    (hm2n : (orderedEdges G).length = 2 * n) (hk1 : 1 ≤ k) (hk_lo : n ≤ 2 * k) (hk_hi : k ≤ 2 * n)
    (vc : ℕ) (hvc_gap : n ≤ 250 * (vc - k)) (hk_le_vc : k ≤ vc)
    (f : Vec n → Vec d')
    (hJL : ∀ i j : Fin (orderedEdges G).length,
      (1 - (1 : ℝ) / 100000) * sqDist (lswEdgePoint G i) (lswEdgePoint G j) ≤
        sqDist (f (lswEdgePoint G i)) (f (lswEdgePoint G j)) ∧
      sqDist (f (lswEdgePoint G i)) (f (lswEdgePoint G j)) ≤
        (1 + (1 : ℝ) / 100000) * sqDist (lswEdgePoint G i) (lswEdgePoint G j)) :
    let m := (orderedEdges G).length
    let compUB : ℝ := (1 + (1 : ℝ) / 100000) * ((m : ℝ) - (k : ℝ))
    let soundLB : ℝ := (1 - (1 : ℝ) / 100000) * (((m : ℝ) - (k : ℝ)) + (1 / 2 : ℝ) * ((vc : ℝ) - (k : ℝ)))
    (10013 : ℝ) / 10000 * compUB < soundLB ∧
    (∀ U : Finset (Fin n), IsGraphVertexCover G U → U.card ≤ k →
      ∃ part : Fin m → Fin k,
        (∑ j : Fin k, clusterCost (f ∘ lswEdgePoint G) (Finset.univ.filter fun e => part e = j)
          (clusterCentroid (f ∘ lswEdgePoint G) (Finset.univ.filter fun e => part e = j))) ≤ compUB) ∧
    (∀ (_hvc : ∀ U : Finset (Fin n), IsGraphVertexCover G U → vc ≤ U.card) (part : Fin m → Fin k),
      soundLB ≤ ∑ j : Fin k, clusterCost (f ∘ lswEdgePoint G) (Finset.univ.filter fun e => part e = j)
        (clusterCentroid (f ∘ lswEdgePoint G) (Finset.univ.filter fun e => part e = j))) := by
  intro m compUB soundLB
  have hn_pos : 1 ≤ n := by omega
  have hkm : k ≤ m := by omega
  have hgap := lsw17_global_kmeans_vc_gap G hTF hk1 hkm
  have hjl := (acks15_jl_kmeans_cost_preservation (lswEdgePoint G) f (by norm_num) (by norm_num) hJL).2
  refine ⟨?_, fun U hU hUk => ?_, fun hvc part => ?_⟩
  · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hmr : (m : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hm2n
    have hkr : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk_lo
    have hvr : (n : ℝ) ≤ 250 * ((vc : ℝ) - (k : ℝ)) := by
      have h1 : (n : ℝ) ≤ 250 * ((vc - k : ℕ) : ℝ) := by exact_mod_cast hvc_gap
      rw [Nat.cast_sub hk_le_vc] at h1; exact h1
    dsimp only [compUB, soundLB]; linarith
  · obtain ⟨part, hpart⟩ := hgap.1 U hU hUk
    exact ⟨part, le_trans (hjl k part).2 (mul_le_mul_of_nonneg_left hpart (by norm_num))⟩
  · refine le_trans ?_ (hjl k part).1
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let c : Fin k → Vec n := fun j => clusterCentroid (lswEdgePoint G) (Finset.univ.filter fun e => part e = j)
    refine le_trans (hgap.2 vc hvc c) ?_
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := part) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun e _ =>
      ciInf_le (Set.finite_range _).bddBelow j

end PNP.MNV12ACKS15LSW17EuclideanKMeansHardCore
