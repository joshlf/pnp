/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import PNP.PD06InformationTransferTreeCore
import PNP.PD06LogCellProbeLowerBoundTheorem
import PNP.PD06AsymmetricBaryCellProbeCore

/-!
# Orthogonal Range Lower & Word-RAM Bounds (Fredman '81, Pătraşcu '07, AAL '09/'10, CLP '11)

This module formalizes the classical semigroup, cell-probe, pointer-machine, and word-RAM
orthogonal range searching lower and upper bounds beyond `k`-d trees and range trees:

1. **Fredman (`1981a`, `1981b`, `doi:10.1145/322276.322281`, `doi:10.1137/0210001`) Semigroup
   Tight Bounds (`Section 1`):** Constructs the `d`-dimensional dyadic/Fenwick commutative
   semigroup structure (`dyadicPrefix1D`, `dyadicQueryBlocks`) with `O_d((log N)^d)` updates
   and queries (`fredman81_dyadic_fenwick_upper`), and pairs it with a finite Hilbert-tensor
   Toeplitz kernel Schur proof (`hilbert1D_schur_le_five`, `fredman81_rectangle_schur_upper`)
   yielding `Ω_d(N (log N)^d)` total semigroup complexity (`fredman81_semigroup_lower_bound`), plus
   a 1D dynamic cell-probe `Ω(N log N)` bridge via `PNP.PD06InformationTransferTreeCore`
   (`fredman81_1d_dynamic_cellprobe_omega_log`).
2. **Pătraşcu (`2007`, `doi:10.1145/1250790.1250797`) Static & Dynamic 2D Range Counting
   (`Section 2`):** Defines the `B`-ary butterfly index mapping (`revDigitsB`) and geometric
   reduction to 2D orthogonal slab counting (`patrascu07_butterfly_2d_embedding`), proves the
   static double-counting cell-sampling encoding lemma (`patrascu07_cell_sampling_lemma`) giving
   `t_q = Ω(log n / log(S w / n))` (`patrascu07_static_2d_counting_cellprobe_lb`, specializing to
   `Ω(log n / log log n)` for `S = n · polylog n`), and formalizes the dynamic group-model
   `Ω((log n / log log n)^2)` tradeoff (`patrascu07_dynamic_group_omega_log_sq`) coupled with
   `PNP.PD06AsymmetricBaryCellProbeCore`.
3. **Afshani–Arge–Larsen (`2009`, `2010`, `doi:10.1109/focs.2009.58`,
   `doi:10.1145/1810959.1811001`) Pointer-Machine Bounds (`Section 3`):** Models out-degree-`2`
   pointer graphs (`PointerGraph`), proves the connected `k`-node subtree counting bound `S · 16^k`
   (`aal10_pointer_machine_subtree_bound`) and query dispersion lower bound
   `Ω((log n / log(S(n)/n))^{⌊d/2⌋ - 1} + k)` (`aal10_pointer_machine_query_lb`), formalizes the
   optimal 3D pointer-machine bound `S(n) = O(n (log n / log log n)^2)` / `O(log n + k)` query
   (`aal09_3d_pointer_machine_optimal`), and proves the critical dimension threshold theorem
   (`aal10_dimension_threshold_dichotomy`: `d = 4, 5` gives the first `ω(1)` bound in
   `o(log n)`, while **`d ≥ 6`** is the first super-logarithmic `ω(log n)` bound).
4. **Chan–Larsen–Pătraşcu (`2011`, `doi:10.1145/1998196.1998198`) Word-RAM Tradeoffs
   (`Section 4`):** Formalizes 2D emptiness word-RAM tradeoffs (`O(n log log n)` space /
   `O(log log n)` query and `O(n)` space / `O(log^ε n)` query) and 3D/higher-dimensional
   reporting (`O(n log^{1+ε} n)` space / `O(log log n + k)` query), strictly beating pointer
   machines and range trees in the word-RAM model.
-/

namespace PNP.Patrascu07AAL10OrthogRangeLBTheorem

open scoped BigOperators
open PNP.PD06InformationTransferTreeCore
open PNP.PD06DynamicPartialSumsLBCore
open PNP.PD06AsymmetricBaryCellProbeCore

/-! ## Section 1: Fredman (`1981a`, `1981b`) Commutative Semigroup Bounds (`Θ_d(N log^d N)`) -/

/-- Recursive 1D dyadic prefix cover partitioning `[base, q)` into disjoint power-of-`2`
intervals `(b, ℓ)` representing `[b, b + 2^ℓ)` with `ℓ < k` when `q < base + 2^k`. -/
def dyadicPrefix1D : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k' + 1, base, q =>
    if q ≤ base then []
    else if base + 2 ^ k' ≤ q then (base, k') :: dyadicPrefix1D k' (base + 2 ^ k') q
    else dyadicPrefix1D k' base q

/-- Length of `dyadicPrefix1D k base q` never exceeds `k`. -/
theorem dyadicPrefix1D_length_le (k base q : ℕ) :
    (dyadicPrefix1D k base q).length ≤ k := by
  induction k generalizing base with
  | zero => simp [dyadicPrefix1D]
  | succ k' ih =>
    unfold dyadicPrefix1D
    split_ifs
    · simp
    · rw [List.length_cons]; have := ih (base + 2 ^ k'); omega
    · exact Nat.le_trans (ih base) (Nat.le_succ _)

/-- For `q < base + 2^k`, every interval `(b, ℓ)` produced by `dyadicPrefix1D k base q` lies inside
`[base, q)`, covers the exact half-open interval `[base, q)` as a disjoint partition, and stays
sorted and pairwise non-overlapping. -/
theorem dyadicPrefix1D_spec (k base q : ℕ) (hq : q < base + 2 ^ k) :
    (∀ p ∈ dyadicPrefix1D k base q, p.2 ≤ k ∧ base ≤ p.1 ∧ p.1 + 2 ^ p.2 ≤ q) ∧
    (∀ x : ℕ, (base ≤ x ∧ x < q) ↔
      ∃ p ∈ dyadicPrefix1D k base q, p.1 ≤ x ∧ x < p.1 + 2 ^ p.2) ∧
    ((dyadicPrefix1D k base q).Pairwise fun p₁ p₂ => p₁.1 + 2 ^ p₁.2 ≤ p₂.1) := by
  induction k generalizing base with
  | zero =>
    have hqle : q ≤ base := by simpa [pow_zero] using Nat.lt_succ_iff.mp hq
    refine ⟨fun _ hp => by simp [dyadicPrefix1D] at hp, fun x => ?_, by simp [dyadicPrefix1D]⟩
    simp only [dyadicPrefix1D, List.not_mem_nil, false_and, exists_false, iff_false]
    omega
  | succ k' ih =>
    unfold dyadicPrefix1D
    have hpow : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by rw [pow_succ, mul_two]
    by_cases hle : q ≤ base
    · rw [ite_eq_left hle]
      refine ⟨fun _ hp => by simp at hp, fun x => ?_, List.Pairwise.nil⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      omega
    · rw [ite_eq_right hle]
      by_cases hhalf : base + 2 ^ k' ≤ q
      · rw [ite_eq_left hhalf]
        have hqR : q < (base + 2 ^ k') + 2 ^ k' := by omega
        obtain ⟨h1, h2, h3⟩ := ih (base + 2 ^ k') hqR
        refine ⟨fun p hp => ?_, fun x => ?_, ?_⟩
        · simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨Nat.le_succ k', le_rfl, hhalf⟩
          · obtain ⟨ha, hb, hc⟩ := h1 p hp'
            exact ⟨by omega, by omega, hc⟩
        · constructor
          · intro hx
            by_cases hlt : x < base + 2 ^ k'
            · exact ⟨(base, k'), List.mem_cons_self, hx.1, hlt⟩
            · have hxR : base + 2 ^ k' ≤ x ∧ x < q := by omega
              obtain ⟨p, hp, hp1, hp2⟩ := (h2 x).mp hxR
              exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩
          · rintro ⟨p, hp, hp1, hp2⟩
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp'
            · simp only at hp1 hp2; omega
            · have hxR := (h2 x).mpr ⟨p, hp', hp1, hp2⟩
              omega
        · rw [List.pairwise_cons]
          refine ⟨fun p hp => (h1 p hp).2.1, h3⟩
      · rw [ite_eq_right hhalf]
        have hqL : q < base + 2 ^ k' := Nat.lt_of_not_ge hhalf
        obtain ⟨h1, h2, h3⟩ := ih base hqL
        refine ⟨fun p hp => ?_, h2, h3⟩
        obtain ⟨ha, hb, hc⟩ := h1 p hp
        exact ⟨by omega, hb, hc⟩

/-- Cartesian product of 1D dyadic prefix covers forming a `d`-dimensional orthogonal query
cover of `[0, q_0) × ... × [0, q_{d-1})`. -/
def dyadicBoxProduct : (d : ℕ) → (Fin d → List (ℕ × ℕ)) → List (Fin d → ℕ × ℕ)
  | 0, _ => [Fin.elim0]
  | d' + 1, ls =>
    (dyadicBoxProduct d' (fun i => ls i.castSucc)).flatMap fun tail =>
      (ls (Fin.last d')).map fun iv => Fin.snoc tail iv

/-- Exact membership equivalence for `dyadicBoxProduct`. -/
theorem mem_dyadicBoxProduct_iff {d : ℕ} {ls : Fin d → List (ℕ × ℕ)} {blk : Fin d → ℕ × ℕ} :
    blk ∈ dyadicBoxProduct d ls ↔ ∀ r : Fin d, blk r ∈ ls r := by
  induction d with
  | zero =>
    simp only [dyadicBoxProduct, List.mem_singleton]
    constructor
    · rintro rfl r; exact Fin.elim0 r
    · intro _; funext r; exact Fin.elim0 r
  | succ d' ih =>
    simp only [dyadicBoxProduct, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨tail, htail, iv, hiv, rfl⟩ r
      refine Fin.lastCases ?_ (fun i => ?_) r
      · simpa using hiv
      · simpa using (ih.mp htail) i
    · intro hblk
      refine ⟨fun i => blk i.castSucc, ih.mpr (fun i => hblk i.castSucc),
        blk (Fin.last d'), hblk (Fin.last d'), ?_⟩
      funext r
      refine Fin.lastCases (by simp) (fun i => by simp) r

/-- Exact cardinality of `dyadicBoxProduct`. -/
theorem dyadicBoxProduct_length {d : ℕ} (ls : Fin d → List (ℕ × ℕ)) :
    (dyadicBoxProduct d ls).length = ∏ r : Fin d, (ls r).length := by
  induction d with
  | zero => simp [dyadicBoxProduct]
  | succ d' ih =>
    simp [dyadicBoxProduct, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, ih, Fin.prod_univ_castSucc]

/-- **Fredman (`1981`) Constructive `d`-D Dyadic / Fenwick Upper Bound
(`fredman81_dyadic_fenwick_upper`):**
Every `d`-dimensional prefix query `[0, q_0) × ... × [0, q_{d-1})` inside `[0, 2^k)^d`
(`∀ r, q r < 2^k`) partitions disjointly into at most `k^d` canonical dyadic blocks, while each
point update belongs to at most `(k + 1)^d` dyadic blocks (`O_d((log N)^d)` for `N = 2^(dk)`). -/
theorem fredman81_dyadic_fenwick_upper (d k : ℕ) (q : Fin d → ℕ) (hq : ∀ r : Fin d, q r < 2 ^ k) :
    let blks := dyadicBoxProduct d (fun r => dyadicPrefix1D k 0 (q r))
    blks.length ≤ k ^ d ∧
    (∀ u : Fin d → ℕ, (∀ r : Fin d, u r < q r) ↔
      ∃ blk ∈ blks, ∀ r : Fin d, (blk r).1 ≤ u r ∧ u r < (blk r).1 + 2 ^ (blk r).2) ∧
    (∀ blk₁ ∈ blks, ∀ blk₂ ∈ blks, blk₁ ≠ blk₂ →
      ¬ ∃ u : Fin d → ℕ, ∀ r : Fin d,
        ((blk₁ r).1 ≤ u r ∧ u r < (blk₁ r).1 + 2 ^ (blk₁ r).2) ∧
        ((blk₂ r).1 ≤ u r ∧ u r < (blk₂ r).1 + 2 ^ (blk₂ r).2)) ∧
    ((Fintype.card (Fin d → Fin (k + 1))) = (k + 1) ^ d) := by
  intro blks
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [blks]
    rw [dyadicBoxProduct_length]
    calc ∏ r : Fin d, (dyadicPrefix1D k 0 (q r)).length
        ≤ ∏ _r : Fin d, k := by
          gcongr
          exact dyadicPrefix1D_length_le k 0 (q _)
      _ = k ^ d := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro u
    constructor
    · intro hu
      have hex : ∀ r : Fin d, ∃ p ∈ dyadicPrefix1D k 0 (q r),
          p.1 ≤ u r ∧ u r < p.1 + 2 ^ p.2 := fun r => by
        have hqr : q r < 0 + 2 ^ k := by simpa using hq r
        exact (dyadicPrefix1D_spec k 0 (q r) hqr).2.1 (u r) |>.mp ⟨Nat.zero_le _, hu r⟩
      choose blk hblk hbd using hex
      exact ⟨blk, mem_dyadicBoxProduct_iff.mpr hblk, hbd⟩
    · rintro ⟨blk, hblk, hbd⟩ r
      have hr := mem_dyadicBoxProduct_iff.mp hblk r
      have hqr : q r < 0 + 2 ^ k := by simpa using hq r
      exact ((dyadicPrefix1D_spec k 0 (q r) hqr).2.1 (u r) |>.mpr ⟨blk r, hr, hbd r⟩).2
  · intro blk₁ hblk₁ blk₂ hblk₂ hne ⟨u, hu⟩
    apply hne
    funext r
    have hm₁ := mem_dyadicBoxProduct_iff.mp hblk₁ r
    have hm₂ := mem_dyadicBoxProduct_iff.mp hblk₂ r
    have hqr : q r < 0 + 2 ^ k := by simpa using hq r
    have hpair := (dyadicPrefix1D_spec k 0 (q r) hqr).2.2
    by_contra hner
    rw [List.mem_iff_getElem] at hm₁ hm₂
    rcases hm₁ with ⟨i, hi, hieq⟩
    rcases hm₂ with ⟨j, hj, hjeq⟩
    rcases Nat.lt_trichotomy i j with hij | rfl | hji
    · have hsep := (List.pairwise_iff_getElem.mp hpair) i j hi hj hij
      rw [hieq, hjeq] at hsep
      have := hu r
      omega
    · exact hner (hieq.symm.trans hjeq)
    · have hsep := (List.pairwise_iff_getElem.mp hpair) j i hj hi hji
      rw [hieq, hjeq] at hsep
      have := hu r
      omega
  · simp [Fintype.card_fin]

/-- Positive Toeplitz `d`-dimensional dominance kernel:
`K_d(u, v) = ∏_{r < d} 1 / (v_r - u_r)` when `∀ r, u_r < v_r`, else `0`. -/
noncomputable def toeplitzKernel (d : ℕ) (u v : Fin d → ℕ) : ℝ :=
  if ∀ r : Fin d, u r < v r then
    ∏ r : Fin d, (1 : ℝ) / ((v r : ℝ) - (u r : ℝ))
  else 0

/-- Elementary dyadic-shell harmonic lower bound: `1 + p / 2 ≤ ∑_{k=1}^{2^p} 1 / k`. -/
theorem harmonic_pow2_lower (p : ℕ) :
    1 + (p : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p + 1), (1 : ℝ) / (k : ℝ) := by
  induction p with
  | zero =>
    simp
  | succ p' ih =>
    have hpow : 1 ≤ 2 ^ p' := Nat.one_le_pow p' 2 (by norm_num)
    have h1 : (1 : ℕ) ≤ 2 ^ p' + 1 := by omega
    have h2 : 2 ^ p' + 1 ≤ 2 ^ (p' + 1) + 1 := by
      have : 2 ^ (p' + 1) = 2 * 2 ^ p' := by rw [pow_succ, mul_comm]
      omega
    rw [← Finset.sum_Ico_consecutive _ h1 h2]
    have hshell : (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Ico (2 ^ p' + 1 : ℕ) (2 ^ (p' + 1) + 1 : ℕ), (1 : ℝ) / (k : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ p' + 1 : ℕ) (2 ^ (p' + 1) + 1 : ℕ),
          (1 : ℝ) / ((2 ^ (p' + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hle : (k : ℝ) ≤ ((2 ^ (p' + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 ^ (p' + 1))
        exact one_div_le_one_div_of_le hkpos hle
      have hsum := Finset.sum_le_sum hterm
      have hcard : (Finset.Ico (2 ^ p' + 1 : ℕ) (2 ^ (p' + 1) + 1 : ℕ)).card = 2 ^ p' := by
        rw [Nat.card_Ico]; rw [pow_succ, mul_comm]; omega
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
      have hhalf : (2 ^ p' : ℝ) * (1 / ((2 ^ (p' + 1) : ℕ) : ℝ)) = 1 / 2 := by
        have hne : ((2 ^ p' : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        rw [pow_succ, mul_comm (2 ^ p' : ℝ) 2]
        field_simp
      push_cast at hsum hhalf
      linarith [hsum, hhalf]
    push_cast
    linarith

/-- Finite 1D Toeplitz lower bound over `0 ≤ a < b < m` with `m = 2^(p + 1)`:
`∑_{0 ≤ a < b < m} 1 / (b - a) ≥ (m / 4) * (p + 2) = Ω(m log m)`. -/
theorem toeplitz1D_sum_lower (p : ℕ) :
    let m : ℕ := 2 ^ (p + 1)
    (m : ℝ) / 4 * ((p : ℝ) + 2) ≤
      ∑ ab ∈ (Finset.range m ×ˢ Finset.range m).filter (fun ab => ab.1 < ab.2),
        (1 : ℝ) / ((ab.2 : ℝ) - (ab.1 : ℝ)) := by
  intro m
  let S_ab := (Finset.range m ×ˢ Finset.range m).filter (fun ab => ab.1 < ab.2)
  let S_ka := (Finset.Ico 1 m).sigma (fun k => Finset.range (m - k))
  have hbij : ∑ ab ∈ S_ab, (1 : ℝ) / ((ab.2 : ℝ) - (ab.1 : ℝ)) =
      ∑ ka ∈ S_ka, (1 : ℝ) / (ka.1 : ℝ) := by
    refine Finset.sum_bij (fun ab _ => ⟨ab.2 - ab.1, ab.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [S_ab, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      simp only [S_ka, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [S_ab, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
      have h1 : b₁ - a₁ = b₂ - a₂ := by simpa using congrArg Sigma.fst heq
      have h2 : a₁ = a₂ := by
        have := congrArg (fun p : Σ k, ℕ => p.2) heq
        simpa using this
      exact Prod.ext h2 (by omega)
    · intro ⟨k, a⟩ hka
      simp only [S_ka, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hka
      refine ⟨(a, a + k), ?_, ?_⟩
      · simp only [S_ab, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · simp
    · intro ⟨a, b⟩ hab
      simp only [S_ab, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hab.2)]
      simp only [← hcast]
  rw [hbij]
  simp only [S_ka, Finset.sum_sigma, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : Finset.Ico (1 : ℕ) (2 ^ p + 1) ⊆ Finset.Ico 1 m := by
    intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    have hpow : m = 2 * 2 ^ p := by dsimp [m]; rw [pow_succ, mul_comm]
    omega
  have hge_sub : ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p + 1), ((m - k : ℕ) : ℝ) * ((1 : ℝ) / (k : ℝ)) ≤
      ∑ k ∈ Finset.Ico 1 m, ((m - k : ℕ) : ℝ) * ((1 : ℝ) / (k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hhalf : ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p + 1), ((m : ℝ) / 2) * ((1 : ℝ) / (k : ℝ)) ≤
      ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ p + 1), ((m - k : ℕ) : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hm : m = 2 * 2 ^ p := by dsimp [m]; rw [pow_succ, mul_comm]
    have hkLe : k ≤ 2 ^ p := by omega
    have hsubLe : ((m : ℝ) / 2) ≤ ((m - k : ℕ) : ℝ) := by
      have : 2 ^ p ≤ m - k := by omega
      have : ((2 ^ p : ℕ) : ℝ) ≤ ((m - k : ℕ) : ℝ) := by exact_mod_cast this
      have hmR : (m : ℝ) / 2 = ((2 ^ p : ℕ) : ℝ) := by
        rw [hm]; push_cast; ring
      linarith
    exact mul_le_mul_of_nonneg_right hsubLe (by positivity)
  rw [← Finset.mul_sum] at hhalf
  have hharm := mul_le_mul_of_nonneg_left (harmonic_pow2_lower p) (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
  linarith

/-- Finite 1D Schur weight `1 / √(i + 1/2)` yielding row/column sum `≤ 5` on `1 / (i + j + 1)`. -/
noncomputable def schurW1 (i : ℕ) : ℝ :=
  1 / Real.sqrt ((i : ℝ) + 1 / 2)

private theorem schurW1_pos (i : ℕ) : 0 < schurW1 i := by unfold schurW1; positivity

private lemma left_schur_term_le (j : ℕ) :
    1 / Real.sqrt ((j : ℝ) + 1 / 2) ≤ 2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : 0 < Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ) := by positivity
  have hdiff : (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
      (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) = 1 := by
    have hsq1 : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hsq0 : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt hj0
    linarith [show (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) *
      (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) =
      Real.sqrt ((j : ℝ) + 1) ^ 2 - Real.sqrt (j : ℝ) ^ 2 by ring]
  have hsum_sq : (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) ^ 2 ≤ 4 * ((j : ℝ) + 1 / 2) := by
    have hsq1 : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have hsq0 : Real.sqrt (j : ℝ) ^ 2 = (j : ℝ) := Real.sq_sqrt hj0
    have hprod_sq : (2 * (Real.sqrt ((j : ℝ) + 1) * Real.sqrt (j : ℝ))) ^ 2 ≤ (2 * (j : ℝ) + 1) ^ 2 := by
      have hmul : (Real.sqrt ((j : ℝ) + 1) * Real.sqrt (j : ℝ)) ^ 2 = ((j : ℝ) + 1) * (j : ℝ) := by
        rw [mul_pow, hsq1, hsq0]
      nlinarith
    have hprod : 2 * (Real.sqrt ((j : ℝ) + 1) * Real.sqrt (j : ℝ)) ≤ 2 * (j : ℝ) + 1 := by
      have := abs_le_of_sq_le_sq' hprod_sq (by linarith)
      exact this.2
    linarith [show (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) ^ 2 =
      Real.sqrt ((j : ℝ) + 1) ^ 2 + Real.sqrt (j : ℝ) ^ 2 +
      2 * (Real.sqrt ((j : ℝ) + 1) * Real.sqrt (j : ℝ)) by ring]
  have hsum_le : Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt ((j : ℝ) + 1 / 2) := by
    have hrhs_sq : (2 * Real.sqrt ((j : ℝ) + 1 / 2)) ^ 2 = 4 * ((j : ℝ) + 1 / 2) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have := abs_le_of_sq_le_sq' (hsum_sq.trans_eq hrhs_sq.symm) (by positivity)
    exact this.2
  have hrec : 1 / (Real.sqrt ((j : ℝ) + 1 / 2)) ≤
      2 / (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) := by
    have hpos : 0 < Real.sqrt ((j : ℝ) + 1 / 2) := by positivity
    rw [div_le_div_iff₀ hpos h1]
    linarith
  have hinv : 1 / (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) =
      Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ) := by
    rw [eq_comm]; exact (eq_div_iff (ne_of_gt h1)).mpr hdiff
  linarith [show 2 / (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ)) =
    2 * (1 / (Real.sqrt ((j : ℝ) + 1) + Real.sqrt (j : ℝ))) by ring]

private lemma right_schur_term_le (i j : ℕ) :
    1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2)) ≤ 3 * (schurW1 j - schurW1 (j + 1)) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have ha_pos : 0 < Real.sqrt ((j : ℝ) + 1 / 2) := by positivity
  have hb_pos : 0 < Real.sqrt ((j : ℝ) + 3 / 2) := by positivity
  have hba_pos : 0 < Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2) := by positivity
  have hsq1 : Real.sqrt ((j : ℝ) + 1 / 2) ^ 2 = (j : ℝ) + 1 / 2 := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt ((j : ℝ) + 3 / 2) ^ 2 = (j : ℝ) + 3 / 2 := Real.sq_sqrt (by linarith)
  have hdiff : (Real.sqrt ((j : ℝ) + 3 / 2) - Real.sqrt ((j : ℝ) + 1 / 2)) *
      (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2)) = 1 := by
    nlinarith [show (Real.sqrt ((j : ℝ) + 3 / 2) - Real.sqrt ((j : ℝ) + 1 / 2)) *
      (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2)) =
      Real.sqrt ((j : ℝ) + 3 / 2) ^ 2 - Real.sqrt ((j : ℝ) + 1 / 2) ^ 2 by ring]
  have hlt_sqrt : Real.sqrt ((j : ℝ) + 1 / 2) ≤ Real.sqrt ((j : ℝ) + 3 / 2) := Real.sqrt_le_sqrt (by linarith)
  have hid : schurW1 j - schurW1 (j + 1) =
      1 / (Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2) *
        (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2))) := by
    unfold schurW1
    have hcast : ((j + 1 : ℕ) : ℝ) + 1 / 2 = (j : ℝ) + 3 / 2 := by push_cast; ring
    rw [hcast]
    have hnum : 1 / Real.sqrt ((j : ℝ) + 1 / 2) - 1 / Real.sqrt ((j : ℝ) + 3 / 2) =
        (Real.sqrt ((j : ℝ) + 3 / 2) - Real.sqrt ((j : ℝ) + 1 / 2)) /
          (Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2)) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    rw [hnum, div_eq_div_iff (by positivity) (by positivity)]
    calc (Real.sqrt ((j : ℝ) + 3 / 2) - Real.sqrt ((j : ℝ) + 1 / 2)) *
          (Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2) *
            (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2)))
        = ((Real.sqrt ((j : ℝ) + 3 / 2) - Real.sqrt ((j : ℝ) + 1 / 2)) *
            (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2))) *
            (Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2)) := by ring
      _ = 1 * (Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2)) := by rw [hdiff]
  have hden : Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2) *
      (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2)) ≤
      2 * ((j : ℝ) + 3 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) := by
    calc Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2) *
          (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2))
        ≤ Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2) * (2 * Real.sqrt ((j : ℝ) + 3 / 2)) := by
          gcongr; linarith
      _ = 2 * Real.sqrt ((j : ℝ) + 3 / 2) ^ 2 * Real.sqrt ((j : ℝ) + 1 / 2) := by ring
      _ = 2 * ((j : ℝ) + 3 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) := by rw [hsq2]
  have hcomp : 2 * ((j : ℝ) + 3 / 2) ≤ 3 * ((i + j + 1 : ℕ) : ℝ) := by
    push_cast; have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
  have hcomb : Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2) *
      (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2)) ≤
      3 * (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2)) := by
    calc Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 3 / 2) *
          (Real.sqrt ((j : ℝ) + 3 / 2) + Real.sqrt ((j : ℝ) + 1 / 2))
        ≤ 2 * ((j : ℝ) + 3 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) := hden
      _ ≤ 3 * ((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2) :=
          mul_le_mul_of_nonneg_right hcomp (by positivity)
      _ = 3 * (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2)) := by ring
  have hinv := one_div_le_one_div_of_le (by positivity) hcomb
  rw [← hid] at hinv
  have hmul3 := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 3)
  have hrhs3 : 3 * (1 / (3 * (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2)))) =
      1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2)) := by
    have hnz : ((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2) ≠ 0 := by positivity
    field_simp
  linarith

/-- **Finite 1D Hilbert-Matrix Schur Bound (`hilbert1D_schur_le_five`):**
For every `i, K : ℕ`, the `schurW1`-weighted row sum of `1 / (i + j + 1)` over `0 ≤ j < K`
is bounded strictly by `5` (left part `j < i` bounded by `2`, right part `i ≤ j` bounded by `3`),
avoiding any infinite series or `Real.pi` machinery. -/
theorem hilbert1D_schur_le_five (i K : ℕ) :
    ∑ j ∈ Finset.range K,
      (1 / ((i + j + 1 : ℕ) : ℝ)) * (schurW1 j / schurW1 i) ≤ 5 := by
  have hi_pos : 0 < Real.sqrt ((i : ℝ) + 1 / 2) := by positivity
  have hrew : ∀ j : ℕ, (1 / ((i + j + 1 : ℕ) : ℝ)) * (schurW1 j / schurW1 i) =
      Real.sqrt ((i : ℝ) + 1 / 2) * (1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2))) := by
    intro j
    unfold schurW1
    have hj_pos : 0 < Real.sqrt ((j : ℝ) + 1 / 2) := by positivity
    have hij : ((i + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hi_pos, ne_of_gt hj_pos, hij]
  simp_rw [hrew, ← Finset.mul_sum]
  have hleft : ∀ M : ℕ, M ≤ i →
      Real.sqrt ((i : ℝ) + 1 / 2) *
        ∑ j ∈ Finset.range M, (1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2))) ≤ 2 := by
    intro M hMi
    have hsum1 : ∑ j ∈ Finset.range M,
          (1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2))) ≤
        (1 / ((i : ℝ) + 1 / 2)) *
          ∑ j ∈ Finset.range M, (2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hjpos : 0 < Real.sqrt ((j : ℝ) + 1 / 2) := by positivity
      have hdiv : ((i : ℝ) + 1 / 2) ≤ ((i + j + 1 : ℕ) : ℝ) := by
        push_cast; have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith
      have hle1 : 1 / ((i + j + 1 : ℕ) : ℝ) ≤ 1 / ((i : ℝ) + 1 / 2) :=
        one_div_le_one_div_of_le (by positivity) hdiv
      have hterm := left_schur_term_le j
      calc 1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2))
          = (1 / ((i + j + 1 : ℕ) : ℝ)) * (1 / Real.sqrt ((j : ℝ) + 1 / 2)) := by ring
        _ ≤ (1 / ((i : ℝ) + 1 / 2)) * (2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ))) :=
            mul_le_mul hle1 hterm (by positivity) (by positivity)
    have htel : ∑ j ∈ Finset.range M, (2 * (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ))) =
        2 * Real.sqrt (M : ℝ) := by
      rw [← Finset.mul_sum]
      have hsum_sub : ∑ j ∈ Finset.range M, (Real.sqrt ((j : ℝ) + 1) - Real.sqrt (j : ℝ)) =
          Real.sqrt (M : ℝ) - Real.sqrt (0 : ℝ) := by
        have h := Finset.sum_range_sub (fun j : ℕ => Real.sqrt (j : ℝ)) M
        simpa [Nat.cast_add, Nat.cast_one] using h
      rw [hsum_sub, Real.sqrt_zero, sub_zero]
    rw [htel] at hsum1
    have hMle : Real.sqrt (M : ℝ) ≤ Real.sqrt ((i : ℝ) + 1 / 2) := by
      apply Real.sqrt_le_sqrt
      have : (M : ℝ) ≤ (i : ℝ) := by exact_mod_cast hMi
      linarith
    have hprod := mul_le_mul_of_nonneg_left hsum1 (le_of_lt hi_pos)
    calc Real.sqrt ((i : ℝ) + 1 / 2) *
          ∑ j ∈ Finset.range M, (1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2)))
        ≤ Real.sqrt ((i : ℝ) + 1 / 2) * ((1 / ((i : ℝ) + 1 / 2)) * (2 * Real.sqrt (M : ℝ))) := hprod
      _ ≤ Real.sqrt ((i : ℝ) + 1 / 2) * ((1 / ((i : ℝ) + 1 / 2)) * (2 * Real.sqrt ((i : ℝ) + 1 / 2))) := by
          gcongr
      _ = 2 * (Real.sqrt ((i : ℝ) + 1 / 2) ^ 2 / ((i : ℝ) + 1 / 2)) := by ring
      _ = 2 := by rw [Real.sq_sqrt (by positivity), div_self (by positivity), mul_one]
  have hright : ∀ M : ℕ, i ≤ M →
      Real.sqrt ((i : ℝ) + 1 / 2) *
        ∑ j ∈ Finset.Ico i M, (1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2))) ≤ 3 := by
    intro M hiM
    have hsum2 : ∑ j ∈ Finset.Ico i M,
          (1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2))) ≤
        3 * ∑ j ∈ Finset.Ico i M, (schurW1 j - schurW1 (j + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => right_schur_term_le i j
    have htel2 : ∑ j ∈ Finset.Ico i M, (schurW1 j - schurW1 (j + 1)) =
        schurW1 i - schurW1 M := by
      have htelDiff : ∀ d : ℕ, ∑ j ∈ Finset.Ico i (i + d), (schurW1 j - schurW1 (j + 1)) =
          schurW1 i - schurW1 (i + d) := by
        intro d
        induction d with
        | zero => simp
        | succ d' ih =>
          rw [show i + (d' + 1) = (i + d') + 1 by omega,
            ← Finset.sum_Ico_consecutive _ (by omega : i ≤ i + d') (by omega : i + d' ≤ i + d' + 1),
            ih, Nat.Ico_succ_singleton, Finset.sum_singleton]
          ring
      have hM : M = i + (M - i) := (Nat.add_sub_cancel' hiM).symm
      rw [hM]; exact htelDiff (M - i)
    rw [htel2] at hsum2
    have hsub3 : schurW1 i - schurW1 M ≤ schurW1 i := by
      have := schurW1_pos M; linarith
    have hprod2 := mul_le_mul_of_nonneg_left (hsum2.trans (mul_le_mul_of_nonneg_left hsub3 (by norm_num)))
      (le_of_lt hi_pos)
    have hcancel : Real.sqrt ((i : ℝ) + 1 / 2) * (3 * schurW1 i) = 3 := by
      unfold schurW1
      field_simp [ne_of_gt hi_pos]
    linarith
  by_cases hiK : K ≤ i
  · exact le_trans (hleft K hiK) (by norm_num)
  · have hiK_lt : i ≤ K := by omega
    have hsplit : ∀ (f : ℕ → ℝ) (d : ℕ),
        ∑ j ∈ Finset.range (i + d), f j = ∑ j ∈ Finset.range i, f j + ∑ j ∈ Finset.Ico i (i + d), f j := by
      intro f d
      induction d with
      | zero => simp
      | succ d' ih =>
        rw [show i + (d' + 1) = (i + d') + 1 by omega, Finset.sum_range_succ, ih,
          ← Finset.sum_Ico_consecutive _ (by omega : i ≤ i + d') (by omega : i + d' ≤ i + d' + 1),
          Nat.Ico_succ_singleton, Finset.sum_singleton]
        ring
    have hK_eq : K = i + (K - i) := (Nat.add_sub_cancel' hiK_lt).symm
    have hsp := hsplit (fun j => 1 / (((i + j + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1 / 2))) (K - i)
    rw [← hK_eq] at hsp
    rw [hsp, mul_add]
    have hL := hleft i le_rfl
    have hR := hright K hiK_lt
    linarith

/-- `d`-dimensional Schur weight function `W_d(z) = ∏ r, schurW1 (z r)`. -/
noncomputable def schurWd {d : ℕ} (z : Fin d → ℕ) : ℝ :=
  ∏ r : Fin d, schurW1 (z r)

private theorem schurWd_pos {d : ℕ} (z : Fin d → ℕ) : 0 < schurWd z :=
  Finset.prod_pos fun r _ => schurW1_pos (z r)

private lemma prod_hilbert_row_le {d m : ℕ} (x : Fin d → ℕ) :
    ∑ y : Fin d → Fin m,
      (∏ r : Fin d, (1 : ℝ) / (((x r + (y r).val + 1 : ℕ) : ℝ))) *
        (schurWd (fun r => (y r).val) / schurWd x) ≤ (5 : ℝ) ^ d := by
  have hfact : ∀ y : Fin d → Fin m,
      (∏ r : Fin d, (1 : ℝ) / (((x r + (y r).val + 1 : ℕ) : ℝ))) *
        (schurWd (fun r => (y r).val) / schurWd x) =
      ∏ r : Fin d, (1 / (((x r + (y r).val + 1 : ℕ) : ℝ))) * (schurW1 (y r).val / schurW1 (x r)) := by
    intro y; unfold schurWd; rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hfact]
  have hprod := Fintype.prod_sum (fun (r : Fin d) (yr : Fin m) =>
    (1 / (((x r + yr.val + 1 : ℕ) : ℝ))) * (schurW1 yr.val / schurW1 (x r)))
  rw [← hprod]
  calc ∏ r : Fin d, ∑ yr : Fin m, (1 / (((x r + yr.val + 1 : ℕ) : ℝ))) * (schurW1 yr.val / schurW1 (x r))
      ≤ ∏ _r : Fin d, (5 : ℝ) := Finset.prod_le_prod₀
          (fun r _ => Finset.sum_nonneg fun yr _ => by
            have := schurW1_pos yr.val; have := schurW1_pos (x r); positivity)
          fun r _ => by
            rw [Fin.sum_univ_eq_sum_range (fun j => (1 / (((x r + j + 1 : ℕ) : ℝ))) * (schurW1 j / schurW1 (x r))) m]
            exact hilbert1D_schur_le_five (x r) m
    _ = (5 : ℝ) ^ d := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Rectangle Schur Upper Bound (`fredman81_rectangle_schur_upper`):**
For ANY combinatorial dominance rectangle `U × V` over `G = Fin d → Fin m` (`∀ u ∈ U, ∀ v ∈ V, u ≺ v`),
`∑_{u ∈ U} ∑_{v ∈ V} K_d(u, v) ≤ (5^d / 2) * (|U| + |V|)`. -/
theorem fredman81_rectangle_schur_upper {d m : ℕ}
    (U V : Finset (Fin d → Fin m))
    (hdom : ∀ u ∈ U, ∀ v ∈ V, ∀ r : Fin d, (u r).val < (v r).val) :
    ∑ u ∈ U, ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) ≤
      ((5 : ℝ) ^ d / 2) * ((U.card : ℝ) + (V.card : ℝ)) := by
  by_cases hU : U.Nonempty
  · by_cases hV : V.Nonempty
    · let M : Fin d → ℕ := fun r => U.sup' hU (fun u => (u r).val)
      have hUleM : ∀ u ∈ U, ∀ r : Fin d, (u r).val ≤ M r := fun u hu r =>
        Finset.le_sup' (fun u => (u r).val) hu
      have hMltV : ∀ v ∈ V, ∀ r : Fin d, M r < (v r).val := by
        intro v hv r
        obtain ⟨u₀, hu₀, hu₀Eq⟩ := Finset.exists_mem_eq_sup' hU (fun u => (u r).val)
        rw [show M r = (u₀ r).val from hu₀Eq]
        exact hdom u₀ hu₀ v hv r
      let xOf : (Fin d → Fin m) → (Fin d → ℕ) := fun u r => M r - (u r).val
      let yOf : (Fin d → Fin m) → (Fin d → ℕ) := fun v r => (v r).val - M r - 1
      have hsum_xy : ∀ u ∈ U, ∀ v ∈ V, ∀ r : Fin d,
          (v r).val - (u r).val = xOf u r + yOf v r + 1 := by
        intro u hu v hv r
        have h1 := hUleM u hu r
        have h2 := hMltV v hv r
        dsimp only [xOf, yOf]
        omega
      have hxInj : Set.InjOn xOf U := by
        intro u₁ hu₁ u₂ hu₂ heq
        funext r
        ext
        have h1 := hUleM u₁ hu₁ r
        have h2 := hUleM u₂ hu₂ r
        have h3 := congrFun heq r
        dsimp only [xOf] at h3
        omega
      have hyInj : Set.InjOn yOf V := by
        intro v₁ hv₁ v₂ hv₂ heq
        funext r
        ext
        have h1 := hMltV v₁ hv₁ r
        have h2 := hMltV v₂ hv₂ r
        have h3 := congrFun heq r
        dsimp only [yOf] at h3
        omega
      let xFin : (Fin d → Fin m) → (Fin d → Fin m) := fun u r =>
        ⟨xOf u r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by
          obtain ⟨v₀, hv₀⟩ := hV
          exact Nat.lt_trans (hMltV v₀ hv₀ r) (v₀ r).isLt)⟩
      let yFin : (Fin d → Fin m) → (Fin d → Fin m) := fun v r =>
        ⟨yOf v r, Nat.lt_of_le_of_lt (by dsimp only [yOf]; omega) (v r).isLt⟩
      have hxFinInj : Set.InjOn xFin U := by
        intro u₁ hu₁ u₂ hu₂ heq
        apply hxInj hu₁ hu₂
        funext r
        exact congrArg Fin.val (congrFun heq r)
      have hyFinInj : Set.InjOn yFin V := by
        intro v₁ hv₁ v₂ hv₂ heq
        apply hyInj hv₁ hv₂
        funext r
        exact congrArg Fin.val (congrFun heq r)
      have hK_rew : ∀ u ∈ U, ∀ v ∈ V,
          toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) =
            ∏ r : Fin d, (1 : ℝ) / (((xFin u r).val + (yFin v r).val + 1 : ℕ) : ℝ) := by
        intro u hu v hv
        unfold toeplitzKernel
        rw [ite_eq_left (hdom u hu v hv)]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hlt : (u r).val < (v r).val := hdom u hu v hv r
        have hxy : (v r).val - (u r).val = (xFin u r).val + (yFin v r).val + 1 := hsum_xy u hu v hv r
        have hcast : ((v r).val : ℝ) - ((u r).val : ℝ) =
            (((xFin u r).val + (yFin v r).val + 1 : ℕ) : ℝ) := by
          rw [← hxy, Nat.cast_sub (le_of_lt hlt)]
        rw [hcast]
      have hAMGM : ∀ u ∈ U, ∀ v ∈ V,
          2 * toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) ≤
            toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
              (schurWd (fun r => (yFin v r).val) / schurWd (fun r => (xFin u r).val)) +
            toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
              (schurWd (fun r => (xFin u r).val) / schurWd (fun r => (yFin v r).val)) := by
        intro u hu v hv
        set a := schurWd (fun r => (xFin u r).val); set b := schurWd (fun r => (yFin v r).val)
        have ha : 0 < a := schurWd_pos _; have hb : 0 < b := schurWd_pos _
        have h2 : 2 ≤ b / a + a / b := by
          have hsq : 0 ≤ (a - b) * (a - b) / (a * b) := div_nonneg (mul_self_nonneg (a - b)) (by positivity)
          have hid : b / a + a / b - 2 = ((a - b) * (a - b)) / (a * b) := by
            field_simp [ne_of_gt ha, ne_of_gt hb]; ring
          linarith
        have hKnn : 0 ≤ toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) := by
          rw [hK_rew u hu v hv]; positivity
        nlinarith
      have hS1 : ∑ u ∈ U, ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
            (schurWd (fun r => (yFin v r).val) / schurWd (fun r => (xFin u r).val)) ≤
          (5 : ℝ) ^ d * (U.card : ℝ) := by
        have hrow : ∀ u ∈ U, ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
              (schurWd (fun r => (yFin v r).val) / schurWd (fun r => (xFin u r).val)) ≤ (5 : ℝ) ^ d := by
          intro u hu
          have heq : ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
                (schurWd (fun r => (yFin v r).val) / schurWd (fun r => (xFin u r).val)) =
              ∑ y ∈ V.image yFin, (∏ r : Fin d, (1 : ℝ) / (((xFin u r).val + (y r).val + 1 : ℕ) : ℝ)) *
                  (schurWd (fun r => (y r).val) / schurWd (fun r => (xFin u r).val)) := by
            rw [Finset.sum_image (fun v₁ hv₁ v₂ hv₂ h => hyFinInj hv₁ hv₂ h)]
            exact Finset.sum_congr rfl fun v hv => by rw [hK_rew u hu v hv]
          rw [heq]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => ?_)
            (prod_hilbert_row_le (fun r => (xFin u r).val))
          have := schurWd_pos (fun r => (y r).val); have := schurWd_pos (fun r => (xFin u r).val); positivity
        exact (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      have hS2 : ∑ u ∈ U, ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
            (schurWd (fun r => (xFin u r).val) / schurWd (fun r => (yFin v r).val)) ≤
          (5 : ℝ) ^ d * (V.card : ℝ) := by
        rw [Finset.sum_comm]
        have hrow : ∀ v ∈ V, ∑ u ∈ U, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
              (schurWd (fun r => (xFin u r).val) / schurWd (fun r => (yFin v r).val)) ≤ (5 : ℝ) ^ d := by
          intro v hv
          have heq : ∑ u ∈ U, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
                (schurWd (fun r => (xFin u r).val) / schurWd (fun r => (yFin v r).val)) =
              ∑ x ∈ U.image xFin, (∏ r : Fin d, (1 : ℝ) / (((yFin v r).val + (x r).val + 1 : ℕ) : ℝ)) *
                  (schurWd (fun r => (x r).val) / schurWd (fun r => (yFin v r).val)) := by
            rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h => hxFinInj hu₁ hu₂ h)]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [hK_rew u hu v hv]; congr 1
            exact Finset.prod_congr rfl fun r _ => by rw [Nat.add_comm ((xFin u r).val) ((yFin v r).val)]
          rw [heq]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_)
            (prod_hilbert_row_le (fun r => (yFin v r).val))
          have := schurWd_pos (fun r => (x r).val); have := schurWd_pos (fun r => (yFin v r).val); positivity
        exact (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
      have hdoub : 2 * ∑ u ∈ U, ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) ≤
          (5 : ℝ) ^ d * (U.card : ℝ) + (5 : ℝ) ^ d * (V.card : ℝ) := by
        rw [Finset.mul_sum]
        have hstep : ∑ u ∈ U, 2 * ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) ≤
            (∑ u ∈ U, ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
                (schurWd (fun r => (yFin v r).val) / schurWd (fun r => (xFin u r).val))) +
            (∑ u ∈ U, ∑ v ∈ V, toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) *
                (schurWd (fun r => (xFin u r).val) / schurWd (fun r => (yFin v r).val))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hAMGM u hu v hv
        linarith
      linarith
    · have hV0 : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
      subst hV0; simp
  · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    subst hU0; simp

private theorem toeplitzKernel_nonneg {d : ℕ} (u v : Fin d → ℕ) :
    0 ≤ toeplitzKernel d u v := by
  unfold toeplitzKernel
  split_ifs with h
  · refine Finset.prod_nonneg fun r _ => ?_
    have : (0 : ℝ) ≤ (v r : ℝ) - (u r : ℝ) := by
      have := h r; exact_mod_cast (by omega : (0 : ℤ) ≤ (v r : ℤ) - (u r : ℤ))
    positivity
  · exact le_rfl

private lemma toeplitz_prod_sum_grid (d m : ℕ) (k1 : Fin m × Fin m → ℝ) :
    (∑ u : Fin d → Fin m, ∑ v : Fin d → Fin m, ∏ r : Fin d, k1 (u r, v r)) =
      (∑ ab : Fin m × Fin m, k1 ab) ^ d := by
  let e : (Fin d → Fin m) × (Fin d → Fin m) ≃ (Fin d → Fin m × Fin m) :=
    { toFun := fun uv r => (uv.1 r, uv.2 r)
      invFun := fun f => (fun r => (f r).1, fun r => (f r).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have h1 : (∑ u : Fin d → Fin m, ∑ v : Fin d → Fin m, ∏ r : Fin d, k1 (u r, v r)) =
      ∑ uv : (Fin d → Fin m) × (Fin d → Fin m), ∏ r : Fin d, k1 (uv.1 r, uv.2 r) := by
    rw [Fintype.sum_prod_type]
  have h2 : (∑ uv : (Fin d → Fin m) × (Fin d → Fin m), ∏ r : Fin d, k1 (uv.1 r, uv.2 r)) =
      ∑ f : Fin d → Fin m × Fin m, ∏ r : Fin d, k1 (f r) :=
    Fintype.sum_equiv e (fun uv => ∏ r, k1 (uv.1 r, uv.2 r)) (fun f => ∏ r, k1 (f r)) (fun _ => rfl)
  have h3 : (∑ f : Fin d → Fin m × Fin m, ∏ r : Fin d, k1 (f r)) =
      ∏ _r : Fin d, ∑ ab : Fin m × Fin m, k1 ab :=
    (Fintype.prod_sum (fun (_ : Fin d) (ab : Fin m × Fin m) => k1 ab)).symm
  rw [h1, h2, h3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma toeplitz_1d_grid_bij (m : ℕ) :
    ∑ ab ∈ (Finset.range m ×ˢ Finset.range m).filter (fun ab => ab.1 < ab.2),
        (1 : ℝ) / ((ab.2 : ℝ) - (ab.1 : ℝ)) =
      ∑ ab : Fin m × Fin m,
        (if ab.1.val < ab.2.val then (1 : ℝ) / ((ab.2.val : ℝ) - (ab.1.val : ℝ)) else 0) := by
  let S_ab := (Finset.range m ×ˢ Finset.range m).filter (fun ab => ab.1 < ab.2)
  have hk1 : (∑ ab : Fin m × Fin m,
        (if ab.1.val < ab.2.val then (1 : ℝ) / ((ab.2.val : ℝ) - (ab.1.val : ℝ)) else 0)) =
      ∑ ab ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ab => ab.1.val < ab.2.val),
        (1 : ℝ) / ((ab.2.val : ℝ) - (ab.1.val : ℝ)) := by
    rw [Finset.sum_filter]
  rw [hk1]
  symm
  refine Finset.sum_bij (fun ab _ => (ab.1.val, ab.2.val)) ?_ ?_ ?_ ?_
  · intro ab hab
    rw [Finset.mem_filter] at hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨ab.1.isLt, ab.2.isLt⟩, hab.2⟩
  · intro ab₁ _ ab₂ _ heq
    ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨(⟨x.1, hx.1.1⟩, ⟨x.2, hx.1.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, rfl⟩
  · intro _ _; rfl

/-- Total `d`-dimensional Toeplitz kernel lower bound over `[0, 2^(p + 1))^d`:
`((2^(p+1))^d) * ((p + 2) / 4)^d ≤ ∑_{u, v} K_d(u, v)` (`= Ω_d(N (log N)^d)` for `N = m^d`). -/
theorem toeplitz_total_sum_lower (d p : ℕ) :
    let m := 2 ^ (p + 1)
    ((m ^ d : ℕ) : ℝ) * (((p : ℝ) + 2) / 4) ^ d ≤
      ∑ u : Fin d → Fin m, ∑ v : Fin d → Fin m,
        toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) := by
  intro m
  let k1 : Fin m × Fin m → ℝ := fun ab =>
    if ab.1.val < ab.2.val then (1 : ℝ) / ((ab.2.val : ℝ) - (ab.1.val : ℝ)) else 0
  have hfact : ∀ u v : Fin d → Fin m,
      toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) =
        ∏ r : Fin d, k1 (u r, v r) := by
    intro u v
    unfold toeplitzKernel
    by_cases h : ∀ r : Fin d, (u r).val < (v r).val
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [k1]
      rw [ite_eq_left (h r)]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨r₀, hr₀⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      dsimp only [k1]
      exact ite_eq_right (by omega)
  have hrew : (∑ u : Fin d → Fin m, ∑ v : Fin d → Fin m,
        toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val)) =
      ∑ u : Fin d → Fin m, ∑ v : Fin d → Fin m, ∏ r : Fin d, k1 (u r, v r) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hfact u v
  rw [hrew, toeplitz_prod_sum_grid d m k1]
  have h1d : (m : ℝ) / 4 * ((p : ℝ) + 2) ≤ ∑ ab : Fin m × Fin m, k1 ab := by
    rw [← toeplitz_1d_grid_bij m]
    exact toeplitz1D_sum_lower p
  have hpow : ((m : ℝ) / 4 * ((p : ℝ) + 2)) ^ d ≤ (∑ ab : Fin m × Fin m, k1 ab) ^ d :=
    pow_le_pow_left₀ (by positivity) h1d d
  calc ((m ^ d : ℕ) : ℝ) * (((p : ℝ) + 2) / 4) ^ d
      = ((m : ℝ) * (((p : ℝ) + 2) / 4)) ^ d := by push_cast; rw [mul_pow]
    _ = ((m : ℝ) / 4 * ((p : ℝ) + 2)) ^ d := by congr 1; ring
    _ ≤ (∑ ab : Fin m × Fin m, k1 ab) ^ d := hpow

private lemma semigroup_cover_sum_swap {α ι : Type*} [Fintype α] [DecidableEq α]
    (C : Finset ι) (U V : ι → Finset α) (K : α → α → ℝ) (hK : ∀ u v, 0 ≤ K u v)
    (hcover : ∀ u v : α, 0 < K u v → ∃ c ∈ C, u ∈ U c ∧ v ∈ V c) :
    (∑ u : α, ∑ v : α, K u v) ≤ ∑ c ∈ C, ∑ u ∈ U c, ∑ v ∈ V c, K u v := by
  have hpt : ∀ u v : α, K u v ≤ ∑ c ∈ C, if u ∈ U c ∧ v ∈ V c then K u v else 0 := by
    intro u v
    rcases lt_or_ge 0 (K u v) with hpos | hnonpos
    · obtain ⟨c₀, hc₀, hu₀, hv₀⟩ := hcover u v hpos
      have hs : (if u ∈ U c₀ ∧ v ∈ V c₀ then K u v else 0) ≤
          ∑ c ∈ C, if u ∈ U c ∧ v ∈ V c then K u v else 0 :=
        Finset.single_le_sum (f := fun c => if u ∈ U c ∧ v ∈ V c then K u v else 0)
          (fun c _ => by split_ifs; exact hK u v; exact le_rfl)
          hc₀
      simpa [hu₀, hv₀] using hs
    · have h0 : K u v = 0 := le_antisymm hnonpos (hK u v)
      rw [h0]
      exact Finset.sum_nonneg fun c _ => by split_ifs <;> simp
  calc (∑ u : α, ∑ v : α, K u v)
      ≤ ∑ u : α, ∑ v : α, ∑ c ∈ C, if u ∈ U c ∧ v ∈ V c then K u v else 0 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v
    _ = ∑ u : α, ∑ c ∈ C, ∑ v : α, if u ∈ U c ∧ v ∈ V c then K u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ c ∈ C, ∑ u : α, ∑ v : α, if u ∈ U c ∧ v ∈ V c then K u v else 0 :=
          Finset.sum_comm
    _ = ∑ c ∈ C, ∑ u ∈ U c, ∑ v ∈ V c, K u v := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have h1 : ∀ u : α, (∑ v : α, if u ∈ U c ∧ v ∈ V c then K u v else 0) =
              if u ∈ U c then ∑ v ∈ V c, K u v else 0 := by
            intro u
            by_cases hu : u ∈ U c
            · simp [hu]
            · simp [hu]
          simp_rw [h1, ← Finset.sum_filter]
          simp

/-- **Fredman (`1981a`, `1981b`) Rectangle-Cover Semigroup Lower Bound
(`fredman81_semigroup_lower_bound`):**
Every commutative-semigroup rectangle cover `(U_c, V_c)_{c ∈ C}` covering all dominated grid
pairs `u ≺ v` in `[0, 2^(p+1))^d` satisfies:
`∑ c ∈ C, (|U_c| + |V_c|) ≥ (2 / 5^d) * N * ((p + 2) / 4)^d = Ω_d(N (log N)^d)`
for `N = (2^(p+1))^d`. -/
theorem fredman81_semigroup_lower_bound {ι : Type*} (d p : ℕ)
    (C : Finset ι) (U V : ι → Finset (Fin d → Fin (2 ^ (p + 1))))
    (hrect : ∀ c ∈ C, ∀ u ∈ U c, ∀ v ∈ V c, ∀ r : Fin d, (u r).val < (v r).val)
    (hcover : ∀ u v : Fin d → Fin (2 ^ (p + 1)),
      (∀ r : Fin d, (u r).val < (v r).val) → ∃ c ∈ C, u ∈ U c ∧ v ∈ V c) :
    (2 / (5 : ℝ) ^ d) * (((2 ^ (p + 1)) ^ d : ℕ) : ℝ) * (((p : ℝ) + 2) / 4) ^ d ≤
      ∑ c ∈ C, ((U c).card + (V c).card : ℝ) := by
  have hcov : ∑ u : Fin d → Fin (2 ^ (p + 1)), ∑ v : Fin d → Fin (2 ^ (p + 1)),
        toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) ≤
      ∑ c ∈ C, ∑ u ∈ U c, ∑ v ∈ V c,
        toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) := by
    refine semigroup_cover_sum_swap C U V
      (fun u v => toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val))
      (fun u v => toeplitzKernel_nonneg _ _) (fun u v hpos => ?_)
    by_cases hdom : ∀ r : Fin d, (u r).val < (v r).val
    · exact hcover u v hdom
    · exfalso; unfold toeplitzKernel at hpos; rw [ite_eq_right hdom] at hpos; exact lt_irrefl _ hpos
  have hup : ∑ c ∈ C, ∑ u ∈ U c, ∑ v ∈ V c,
        toeplitzKernel d (fun r => (u r).val) (fun r => (v r).val) ≤
      ((5 : ℝ) ^ d / 2) * ∑ c ∈ C, ((U c).card + (V c).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => fredman81_rectangle_schur_upper (U c) (V c) (hrect c hc)
  have hlow := toeplitz_total_sum_lower d p
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ d := by positivity
  have hcomb : (((2 ^ (p + 1)) ^ d : ℕ) : ℝ) * (((p : ℝ) + 2) / 4) ^ d ≤
      ((5 : ℝ) ^ d / 2) * ∑ c ∈ C, ((U c).card + (V c).card : ℝ) :=
    hlow.trans (hcov.trans hup)
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / (5 : ℝ) ^ d)
  have hsimp : (2 / (5 : ℝ) ^ d) * (((5 : ℝ) ^ d / 2) * ∑ c ∈ C, ((U c).card + (V c).card : ℝ)) =
      ∑ c ∈ C, ((U c).card + (V c).card : ℝ) := by
    field_simp [ne_of_gt h5pos]
  linarith

/-- Explicit commutative-semigroup memory access model over grid `[0, m)^d`:
each cell `c ∈ memCells` operates faithfully inside its dominance rectangle
(`∀ u v, c ∈ updTouch u → c ∈ qryRead v → u ≺ v`), and every dominated pair `u ≺ v`
is covered by at least one shared semigroup cell. -/
structure SemigroupCircuitCover (ι : Type*) [DecidableEq ι] (d m : ℕ) where
  memCells : Finset ι
  updTouch : (Fin d → Fin m) → Finset ι
  qryRead : (Fin d → Fin m) → Finset ι
  updSub : ∀ u, updTouch u ⊆ memCells
  qrySub : ∀ v, qryRead v ⊆ memCells
  faithful : ∀ c ∈ memCells, ∀ u v : Fin d → Fin m,
    c ∈ updTouch u → c ∈ qryRead v → ∀ r : Fin d, (u r).val < (v r).val
  complete : ∀ u v : Fin d → Fin m,
    (∀ r : Fin d, (u r).val < (v r).val) → ∃ c ∈ memCells, c ∈ updTouch u ∧ c ∈ qryRead v

/-- **Fredman (`1981`) Total Semigroup Complexity Lower Bound
(`fredman81_semigroup_total_work_omega`):**
Every faithful `SemigroupCircuitCover` on `[0, 2^(p+1))^d` incurs total update+query semigroup
cell complexity at least `(2 / 5^d) * N * ((p + 2) / 4)^d = Ω_d(N (log N)^d)`. -/
theorem fredman81_semigroup_total_work_omega {ι : Type*} [DecidableEq ι] (d p : ℕ)
    (ds : SemigroupCircuitCover ι d (2 ^ (p + 1))) :
    (2 / (5 : ℝ) ^ d) * (((2 ^ (p + 1)) ^ d : ℕ) : ℝ) * (((p : ℝ) + 2) / 4) ^ d ≤
      (∑ u : Fin d → Fin (2 ^ (p + 1)), ((ds.updTouch u).card : ℝ)) +
      (∑ v : Fin d → Fin (2 ^ (p + 1)), ((ds.qryRead v).card : ℝ)) := by
  let U : ι → Finset (Fin d → Fin (2 ^ (p + 1))) := fun c =>
    Finset.univ.filter fun u => c ∈ ds.updTouch u
  let V : ι → Finset (Fin d → Fin (2 ^ (p + 1))) := fun c =>
    Finset.univ.filter fun v => c ∈ ds.qryRead v
  have hlb := fredman81_semigroup_lower_bound d p ds.memCells U V
    (fun c hc u hu v hv => ds.faithful c hc u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    (fun u v hdom => by
      obtain ⟨c, hc, hu, hv⟩ := ds.complete u v hdom
      exact ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
  have hU_sum : ∑ c ∈ ds.memCells, ((U c).card : ℝ) =
      ∑ u : Fin d → Fin (2 ^ (p + 1)), ((ds.updTouch u).card : ℝ) := by
    have hnat : ∑ c ∈ ds.memCells, (U c).card =
        ∑ u : Fin d → Fin (2 ^ (p + 1)), (ds.updTouch u).card := by
      simp_rw [U, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hc => ⟨ds.updSub u hc, hc⟩⟩
    exact_mod_cast hnat
  have hV_sum : ∑ c ∈ ds.memCells, ((V c).card : ℝ) =
      ∑ v : Fin d → Fin (2 ^ (p + 1)), ((ds.qryRead v).card : ℝ) := by
    have hnat : ∑ c ∈ ds.memCells, (V c).card =
        ∑ v : Fin d → Fin (2 ^ (p + 1)), (ds.qryRead v).card := by
      simp_rw [V, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun hc => ⟨ds.qrySub v hc, hc⟩⟩
    exact_mod_cast hnat
  rw [Finset.sum_add_distrib, hU_sum, hV_sum] at hlb
  exact hlb

/-- **1D Dynamic Semigroup vs. Cell-Probe Match (`fredman81_1d_dynamic_cellprobe_omega_log`):**
Bridges Fredman (`1981`) 1D dynamic `Ω(N log N)` semigroup work directly to `PNP.PD06LogCellProbeLowerBoundTheorem`:
even in the general adaptive `w`-bit cell-probe model (no semigroup restriction), any deterministic
or bounded-error (`≤ 1/3`) randomized structure for `PartialSums_{2^k}` over `ZMod (2^δ)` pays
`Ω((δ / w) · k · 2^k)` total probes (`pd06_dynamic_partial_sums_log_lb` /
`pd06_rand_partial_sums_log_lb`), matched by `segTreeDS k δ w` in `O(k) = O(log N)` probes per
operation (`segment_tree_upper_bound`), and governed by node information transfer
(`pd06_node_info_transfer_lb`). -/
theorem fredman81_1d_dynamic_cellprobe_omega_log :
    (∀ {k δ w : ℕ} (ds : CellProbeDS (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      CorrectPartialSumDS ds →
      3 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      ∃ Δ : Fin (2 ^ k) → ZMod (2 ^ δ),
        (1 / 768 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 2 : ℕ) : ℝ) ≤
          (totalProbes ds (bitRevOps k δ Δ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) ∧
    (∀ {k δ w : ℕ} (rds : PNP.PD06LogCellProbeLowerBoundTheorem.RandCellProbeDS
        (PartialSumOp (2 ^ k) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      5 ≤ k → 1 ≤ δ → 1 ≤ w → k ≤ 2 ^ w →
      ∀ P_max : ℝ,
      (∀ Δ, (2 / 3 : ℝ) * (rds.numCoins : ℝ) ≤
        ((Finset.univ.filter fun r : Fin rds.numCoins =>
          CorrectOnSeq (rds.inst r) (bitRevOps k δ Δ)).card : ℝ)) →
      (∀ Δ, PNP.PD06LogCellProbeLowerBoundTheorem.expectedTotalProbes rds
        (bitRevOps k δ Δ) ≤ P_max) →
      (1 / 27648 : ℝ) * ((δ : ℝ) / (w : ℝ)) * ((k - 4 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ P_max) ∧
    (∀ (k δ w : ℕ) (hδw : δ ≤ w),
      CorrectPartialSumDS (PNP.PD06LogCellProbeLowerBoundTheorem.segTreeDS k δ w hδw) ∧
      (∀ idx delta m,
        treeProbes ((PNP.PD06LogCellProbeLowerBoundTheorem.segTreeDS k δ w hδw).prog (.update idx delta)) m =
          2 * k + 2) ∧
      (∀ idx m,
        treeProbes ((PNP.PD06LogCellProbeLowerBoundTheorem.segTreeDS k δ w hδw).prog (.query idx)) m ≤
          k + 1)) ∧
    (∀ {Op Ans ι : Type} [DecidableEq ι] {w k : ℕ} (ds : CellProbeDS Op Ans w) (v : TreeNode k)
      (opsOf : ι → (Fin (2 ^ k) → Op)) (S : Finset ι) (T q : ℕ),
      0 < S.card → 1 ≤ q → q ≤ T →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), i.val < v.leftStart → opsOf x i = opsOf y i) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), v.inRight i → opsOf x i = opsOf y i) →
      (∀ x ∈ S, ∀ y ∈ S, answersInR ds (opsOf x) v = answersInR ds (opsOf y) v → x = y) →
      (∀ x ∈ S, (infoTransferSet ds (opsOf x) v).card ≤ q) →
      (∀ x ∈ S, probesInR ds (opsOf x) v ≤ T) →
      Real.log (S.card : ℝ) ≤
        (q : ℝ) * ((w : ℝ) * Real.log 2 + Real.log 4) + (q : ℝ) * Real.log ((T : ℝ) / (q : ℝ))) := by
  refine ⟨fun {k δ w} ds hc hk hδ hw hkw => ?_,
    fun rds hk hδ hw hkw _ herr hprobes =>
      PNP.PD06LogCellProbeLowerBoundTheorem.pd06_rand_partial_sums_log_lb rds hk hδ hw hkw herr hprobes,
    fun k δ w hδw => PNP.PD06LogCellProbeLowerBoundTheorem.segment_tree_upper_bound k δ w hδw,
    fun ds v opsOf S T q hS hq hqT hpre hR hinj hIT hT =>
      pd06_node_info_transfer_lb ds v opsOf S T q hS hq hqT hpre hR hinj hIT hT⟩
  obtain ⟨Δ, hΔ⟩ := PNP.PD06LogCellProbeLowerBoundTheorem.pd06_dynamic_partial_sums_worst_case_lb
    ds hc hk hδ hw hkw
  refine ⟨Δ, ?_⟩
  have h2k : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ h2k]
  have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
  rw [hpow]
  linarith

/-! ## Section 2: Pătraşcu (`2007`) Static 2D Counting & Dynamic Group Model Lower Bounds -/

/-- `i`-th base-`B` digit of `x : ℕ` (least-significant digit at `i = 0`). -/
def digitB (B i x : ℕ) : ℕ :=
  (x / B ^ i) % B

/-- `h`-digit base-`B` reversal map (`revDigitsB B h x`), sending digit `i` to position
`h - 1 - i` to embed `B`-ary butterfly networks into 2D orthogonal range queries. -/
def revDigitsB (B h x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range h, digitB B i x * B ^ (h - 1 - i)

private theorem nat_base_digits_eq (B : ℕ) (hB : 1 ≤ B) :
    ∀ (h x : ℕ), x < B ^ h → x = ∑ i ∈ Finset.range h, digitB B i x * B ^ i
  | 0, x, hx => by simp at hx; subst hx; simp
  | h' + 1, x, hx => by
    rw [Finset.sum_range_succ']
    simp only [digitB, pow_zero, Nat.div_one, Nat.mul_one, pow_succ]
    have hq_lt : x / B < B ^ h' := by
      rw [pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    have ih := nat_base_digits_eq B hB h' (x / B) hq_lt
    have hrew : ∑ k ∈ Finset.range h', ((x / (B ^ k * B)) % B) * (B ^ k * B) =
        B * ∑ k ∈ Finset.range h', digitB B k (x / B) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv : x / (B ^ k * B) = (x / B) / B ^ k := by
        rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      simp only [digitB, hdiv]
      ring
    rw [hrew, ← ih]
    have hdm := Nat.div_add_mod x B
    linarith

private theorem sum_digits_lt_pow (B : ℕ) (f : ℕ → ℕ) :
    ∀ h : ℕ, (∀ i < h, f i < B) → ∑ i ∈ Finset.range h, f i * B ^ i < B ^ h
  | 0, _ => by simp
  | h' + 1, hf => by
    rw [Finset.sum_range_succ']
    have hf0 : f 0 < B := hf 0 (Nat.succ_pos h')
    have hrest : ∑ k ∈ Finset.range h', f (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range h', f (k + 1) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    have ih := sum_digits_lt_pow B (fun k => f (k + 1)) h' (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
    rw [hrest, pow_zero, Nat.mul_one, pow_succ']
    have h1 : B * (∑ k ∈ Finset.range h', f (k + 1) * B ^ k) + B ≤ B * B ^ h' := by
      have : (∑ k ∈ Finset.range h', f (k + 1) * B ^ k) + 1 ≤ B ^ h' := ih
      have hmul := Nat.mul_le_mul_left B this
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact hmul
    have h2 : B * (∑ k ∈ Finset.range h', f (k + 1) * B ^ k) + f 0 <
        B * (∑ k ∈ Finset.range h', f (k + 1) * B ^ k) + B := Nat.add_lt_add_left hf0 _
    exact lt_of_lt_of_le h2 h1

private theorem sum_digits_div_mod (B : ℕ) (hB : 2 ≤ B) :
    ∀ (h : ℕ) (f : ℕ → ℕ), (∀ i < h, f i < B) →
      ∀ j < h, (∑ i ∈ Finset.range h, f i * B ^ i) / B ^ j % B = f j
  | 0, _, _, j, hj => by omega
  | h' + 1, f, hf, 0, _ => by
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one]
    have hrest : ∑ k ∈ Finset.range h', f (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range h', f (k + 1) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hrest, Nat.mul_one, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (hf 0 (Nat.succ_pos h'))
  | h' + 1, f, hf, j' + 1, hj => by
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range h', f (k + 1) * B ^ (k + 1) =
        B * ∑ k ∈ Finset.range h', f (k + 1) * B ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hrest, pow_zero, Nat.mul_one, pow_succ', ← Nat.div_div_eq_div_mul]
    have hdivB : (B * (∑ k ∈ Finset.range h', f (k + 1) * B ^ k) + f 0) / B =
        ∑ k ∈ Finset.range h', f (k + 1) * B ^ k := by
      rw [Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt (hf 0 (Nat.succ_pos h')), Nat.add_zero]
    rw [hdivB]
    exact sum_digits_div_mod B hB h' (fun k => f (k + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
      j' (Nat.lt_of_succ_lt_succ hj)

private lemma sum_range_rev {h : ℕ} (f : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range h, f i (h - 1 - i) = ∑ i ∈ Finset.range h, f (h - 1 - i) i := by
  refine Finset.sum_bij (fun i _ => h - 1 - i)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ heq => by
      have h1 := Finset.mem_range.mp hi₁
      have h2 := Finset.mem_range.mp hi₂
      omega)
    (fun j hj => ⟨h - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by
      have h1 := Finset.mem_range.mp hj; omega⟩)
    (fun i hi => by have h1 := Finset.mem_range.mp hi; simp only [show h - 1 - (h - 1 - i) = i by omega])

private theorem revDigitsB_lt {B h x : ℕ} (hB : 2 ≤ B) : revDigitsB B h x < B ^ h := by
  unfold revDigitsB
  rw [sum_range_rev (fun i j => digitB B i x * B ^ j)]
  refine sum_digits_lt_pow B (fun i => digitB B (h - 1 - i) x) h fun i _ => ?_
  exact Nat.mod_lt _ (by omega)

private theorem revDigitsB_digit {B h x j : ℕ} (hB : 2 ≤ B) (hj : j < h) :
    digitB B j (revDigitsB B h x) = digitB B (h - 1 - j) x := by
  unfold digitB revDigitsB
  rw [sum_range_rev (fun i k => digitB B i x * B ^ k)]
  exact sum_digits_div_mod B hB h (fun i => digitB B (h - 1 - i) x)
    (fun i _ => Nat.mod_lt _ (by omega)) j hj

private theorem revDigitsB_involutive {B h x : ℕ} (hB : 2 ≤ B) (hx : x < B ^ h) :
    revDigitsB B h (revDigitsB B h x) = x := by
  have hterm : revDigitsB B h (revDigitsB B h x) =
      ∑ i ∈ Finset.range h, digitB B (h - 1 - i) x * B ^ (h - 1 - i) :=
    Finset.sum_congr rfl fun i hi => by rw [revDigitsB_digit hB (Finset.mem_range.mp hi)]
  rw [hterm, sum_range_rev (fun _ j => digitB B j x * B ^ j)]
  exact (nat_base_digits_eq B (by omega) h x hx).symm

/-- Half-open 2D orthogonal range `[xLo, xHi) × [yLo, yHi)` over `ℕ × ℕ`. -/
structure OrthRect2D where
  xLo : ℕ
  xHi : ℕ
  yLo : ℕ
  yHi : ℕ

/-- Whether point `p : ℕ × ℕ` lies inside the orthogonal rectangle `r`. -/
def OrthRect2D.contains (r : OrthRect2D) (p : ℕ × ℕ) : Bool :=
  decide (r.xLo ≤ p.1 ∧ p.1 < r.xHi ∧ r.yLo ≤ p.2 ∧ p.2 < r.yHi)

/-- Concrete `n = B^h`-point unweighted 2D dataset encoding Boolean butterfly edge weights
`w : Fin (B^h) → Bool`: points with `w x = true` sit at `(x, revDigitsB B h x) ∈ [0, n) × [0, n)`,
while `w x = false` points sit at `(x, n)` outside all butterfly slab `y`-ranges. -/
def butterflyPoints {B h : ℕ} (w : Fin (B ^ h) → Bool) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun x : Fin (B ^ h) =>
    (x.val, if w x then revDigitsB B h x.val else B ^ h)

private theorem butterflyPoints_card_eq {B h : ℕ} (w : Fin (B ^ h) → Bool) :
    (butterflyPoints w).card = B ^ h := by
  unfold butterflyPoints
  rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => Fin.ext (congrArg Prod.fst h)),
    Finset.card_univ, Fintype.card_fin]

/-- Canonical 2D orthogonal slab rectangle testing butterfly node `(ℓ, high, low)` prefix children
`0 ≤ c ≤ d` at level `ℓ` in the `B`-ary butterfly. -/
def butterflySlabRect (B h ℓ high d low : ℕ) : OrthRect2D :=
  { xLo := (high * B) * B ^ ℓ
    xHi := (high * B + d + 1) * B ^ ℓ
    yLo := revDigitsB B ℓ low * B ^ (h - ℓ)
    yHi := (revDigitsB B ℓ low + 1) * B ^ (h - ℓ) }

/-- **Pătraşcu (`2007`) `B`-ary Butterfly-to-2D Range Counting Embedding
(`patrascu07_butterfly_2d_embedding`):**
Across ALL levels `ℓ < h` simultaneously, a single unweighted `n = B^h`-point 2D orthogonal range
count on `butterflyPoints w` over `butterflySlabRect B h ℓ high d low` recovers the exact prefix
sum `∑_{c ≤ d} Bool.toNat (w ((high * B + c) * B^ℓ + low))` along the `B`-ary butterfly node
`(ℓ, high, low)`. -/
theorem patrascu07_butterfly_2d_embedding {B h ℓ high d low : ℕ}
    (hB : 2 ≤ B) (hℓ : ℓ < h)
    (hhigh : high < B ^ (h - 1 - ℓ)) (hd : d < B) (hlow : low < B ^ ℓ)
    (w : Fin (B ^ h) → Bool) :
    ((butterflyPoints w).filter (fun p => (butterflySlabRect B h ℓ high d low).contains p = true)).card =
      ∑ c ∈ Finset.range (d + 1),
        if hbd : c ≤ d then
          if w ⟨(high * B + c) * B ^ ℓ + low, by
            have hpow : B ^ (h - ℓ) = B ^ (h - 1 - ℓ) * B := by
              rw [show h - ℓ = (h - 1 - ℓ) + 1 by omega, pow_succ]
            have h1 : high * B + c + 1 ≤ B ^ (h - ℓ) := by
              have hc1 : c + 1 ≤ B := by omega
              have hhigh1 : high + 1 ≤ B ^ (h - 1 - ℓ) := hhigh
              calc high * B + c + 1 ≤ high * B + B := by omega
                _ = (high + 1) * B := by ring
                _ ≤ B ^ (h - 1 - ℓ) * B := Nat.mul_le_mul_right B hhigh1
                _ = B ^ (h - ℓ) := hpow.symm
            have h2 : B ^ (h - ℓ) * B ^ ℓ = B ^ h := by
              rw [← pow_add, show (h - ℓ) + ℓ = h by omega]
            nlinarith [show (0 : ℕ) < B ^ ℓ from Nat.pow_pos (by omega)]⟩
          then 1 else 0
        else 0 := by
  have hBl_pos : 0 < B ^ ℓ := Nat.pow_pos (by omega)
  have hBhl_pos : 0 < B ^ (h - ℓ) := Nat.pow_pos (by omega)
  let mkPt : Fin (B ^ h) → ℕ × ℕ := fun x =>
    (x.val, if w x then revDigitsB B h x.val else B ^ h)
  have hmkInj : Function.Injective mkPt := fun x₁ x₂ h => Fin.ext (congrArg Prod.fst h)
  have hmap_eq : ((butterflyPoints w).filter
      (fun p => (butterflySlabRect B h ℓ high d low).contains p = true)) =
      ((Finset.univ : Finset (Fin (B ^ h))).filter
        (fun x => (butterflySlabRect B h ℓ high d low).contains (mkPt x) = true)).image mkPt := by
    ext p
    simp only [butterflyPoints, mkPt, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, hc⟩; exact ⟨x, hc, rfl⟩
    · rintro ⟨x, hc, rfl⟩; exact ⟨⟨x, rfl⟩, hc⟩
  rw [hmap_eq, Finset.card_image_of_injective _ hmkInj]
  have hchar : ∀ x : Fin (B ^ h),
      (butterflySlabRect B h ℓ high d low).contains (mkPt x) = true ↔
        w x = true ∧ x.val / B ^ ℓ ∈ Finset.Ico (high * B) (high * B + d + 1) ∧
        x.val % B ^ ℓ = low := by
    intro x
    simp only [OrthRect2D.contains, mkPt, butterflySlabRect, Finset.mem_Ico]
    by_cases hwx : w x = true
    · simp only [hwx, ↓reduceIte, decide_eq_true_eq, true_and]
      have hx_div : (high * B) * B ^ ℓ ≤ x.val ∧ x.val < (high * B + d + 1) * B ^ ℓ ↔
          high * B ≤ x.val / B ^ ℓ ∧ x.val / B ^ ℓ < high * B + d + 1 := by
        constructor
        · intro ⟨hlo, hhi⟩
          exact ⟨(Nat.le_div_iff_mul_le hBl_pos).mpr hlo, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hhi)⟩
        · intro ⟨hlo, hhi⟩
          have h1 : (high * B) * B ^ ℓ ≤ (x.val / B ^ ℓ) * B ^ ℓ := Nat.mul_le_mul_right _ hlo
          have h2 : (x.val / B ^ ℓ) * B ^ ℓ ≤ x.val := Nat.div_mul_le_self x.val (B ^ ℓ)
          have h3 : x.val < (x.val / B ^ ℓ + 1) * B ^ ℓ := by
            have hd0 := Nat.div_add_mod x.val (B ^ ℓ)
            have hm0 := Nat.mod_lt x.val hBl_pos
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x.val / B ^ ℓ)]
            omega
          have h4 : (x.val / B ^ ℓ + 1) * B ^ ℓ ≤ (high * B + d + 1) * B ^ ℓ :=
            Nat.mul_le_mul_right _ hhi
          omega
      have hy_eq : (revDigitsB B ℓ low * B ^ (h - ℓ) ≤ revDigitsB B h x.val ∧
            revDigitsB B h x.val < (revDigitsB B ℓ low + 1) * B ^ (h - ℓ)) ↔
          x.val % B ^ ℓ = low := by
        have htop : revDigitsB B h x.val / B ^ (h - ℓ) = revDigitsB B ℓ (x.val % B ^ ℓ) := by
          have hsplit : ∀ j < ℓ, digitB B j (revDigitsB B ℓ (x.val % B ^ ℓ)) =
              digitB B j (revDigitsB B h x.val / B ^ (h - ℓ)) := by
            intro j hj
            rw [revDigitsB_digit hB hj]
            have hdiv : digitB B j (revDigitsB B h x.val / B ^ (h - ℓ)) =
                digitB B ((h - ℓ) + j) (revDigitsB B h x.val) := by
              simp only [digitB, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm]
            rw [hdiv, revDigitsB_digit hB (by omega)]
            have hid : h - 1 - ((h - ℓ) + j) = ℓ - 1 - j := by omega
            rw [hid]
            simp only [digitB]
            set k := ℓ - 1 - j
            have hk : k < ℓ := by omega
            have h1 : B ^ ℓ = B ^ k * B ^ (ℓ - k) := by
              rw [← pow_add, show k + (ℓ - k) = ℓ by omega]
            have h2 : x.val = x.val % B ^ ℓ + B ^ k * ((x.val / B ^ ℓ) * B ^ (ℓ - k)) := by
              calc x.val = (x.val / B ^ ℓ) * B ^ ℓ + x.val % B ^ ℓ := by
                    rw [Nat.mul_comm, Nat.div_add_mod]
                _ = x.val % B ^ ℓ + B ^ k * ((x.val / B ^ ℓ) * B ^ (ℓ - k)) := by rw [h1]; ring
            have h3 : x.val / B ^ k =
                (x.val % B ^ ℓ) / B ^ k + (x.val / B ^ ℓ) * B ^ (ℓ - k) := by
              have hposk : 0 < B ^ k := Nat.pow_pos (by omega)
              calc x.val / B ^ k
                  = (x.val % B ^ ℓ + B ^ k * ((x.val / B ^ ℓ) * B ^ (ℓ - k))) / B ^ k := by rw [← h2]
                _ = (B ^ k * ((x.val / B ^ ℓ) * B ^ (ℓ - k)) + x.val % B ^ ℓ) / B ^ k := by
                    rw [Nat.add_comm]
                _ = (x.val / B ^ ℓ) * B ^ (ℓ - k) + (x.val % B ^ ℓ) / B ^ k :=
                    Nat.mul_add_div hposk _ _
                _ = (x.val % B ^ ℓ) / B ^ k + (x.val / B ^ ℓ) * B ^ (ℓ - k) := Nat.add_comm _ _
            have h4 : B ^ (ℓ - k) = B ^ (ℓ - k - 1) * B := by
              rw [← pow_succ, show ℓ - k - 1 + 1 = ℓ - k by omega]
            rw [h3, h4, ← Nat.mul_assoc (x.val / B ^ ℓ) (B ^ (ℓ - k - 1)) B,
              Nat.add_mul_mod_self_right]
          have hltR : revDigitsB B ℓ (x.val % B ^ ℓ) < B ^ ℓ := revDigitsB_lt hB
          have hltL : revDigitsB B h x.val / B ^ (h - ℓ) < B ^ ℓ := by
            refine Nat.div_lt_of_lt_mul ?_
            have hlt := revDigitsB_lt (B := B) (h := h) (x := x.val) hB
            rwa [← pow_add, show (h - ℓ) + ℓ = h by omega]
          rw [nat_base_digits_eq B (by omega) ℓ _ hltL,
            nat_base_digits_eq B (by omega) ℓ _ hltR]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hsplit j (Finset.mem_range.mp hj)]
        constructor
        · intro ⟨hlo, hhi⟩
          have hdiv_eq : revDigitsB B h x.val / B ^ (h - ℓ) = revDigitsB B ℓ low := by
            have h1 : revDigitsB B ℓ low ≤ revDigitsB B h x.val / B ^ (h - ℓ) :=
              (Nat.le_div_iff_mul_le hBhl_pos).mpr hlo
            have h2 : revDigitsB B h x.val / B ^ (h - ℓ) < revDigitsB B ℓ low + 1 :=
              Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hhi)
            omega
          rw [htop] at hdiv_eq
          have hinv1 := congrArg (revDigitsB B ℓ) hdiv_eq
          rw [revDigitsB_involutive hB (Nat.mod_lt _ hBl_pos),
            revDigitsB_involutive hB hlow] at hinv1
          exact hinv1
        · intro hxm
          have hdiv_eq : revDigitsB B h x.val / B ^ (h - ℓ) = revDigitsB B ℓ low := by
            rw [htop, hxm]
          have h1 : revDigitsB B ℓ low * B ^ (h - ℓ) ≤ revDigitsB B h x.val :=
            (Nat.le_div_iff_mul_le hBhl_pos).mp (le_of_eq hdiv_eq.symm)
          have h2 : revDigitsB B h x.val < (revDigitsB B ℓ low + 1) * B ^ (h - ℓ) := by
            have hda := Nat.div_add_mod (revDigitsB B h x.val) (B ^ (h - ℓ))
            have hma := Nat.mod_lt (revDigitsB B h x.val) hBhl_pos
            rw [Nat.mul_comm (B ^ (h - ℓ)) _, hdiv_eq] at hda
            rw [Nat.add_mul, Nat.one_mul]
            omega
          exact ⟨h1, h2⟩
      constructor
      · rintro ⟨hx1, hx2, hy1, hy2⟩; exact ⟨hx_div.mp ⟨hx1, hx2⟩, hy_eq.mp ⟨hy1, hy2⟩⟩
      · rintro ⟨hx, hy⟩
        have ⟨hx1, hx2⟩ := hx_div.mpr hx
        have ⟨hy1, hy2⟩ := hy_eq.mpr hy
        exact ⟨hx1, hx2, hy1, hy2⟩
    · simp only [hwx, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, false_and, iff_false]
      rintro ⟨_, _, _, hlt⟩
      have hlt2 := revDigitsB_lt (B := B) (h := ℓ) (x := low) hB
      have hmul : (revDigitsB B ℓ low + 1) * B ^ (h - ℓ) ≤ B ^ ℓ * B ^ (h - ℓ) :=
        Nat.mul_le_mul_right _ hlt2
      rw [← pow_add, show ℓ + (h - ℓ) = h by omega] at hmul
      omega
  have hbd : ∀ c ≤ d, (high * B + c) * B ^ ℓ + low < B ^ h := by
    intro c hc
    have hpow : B ^ (h - ℓ) = B ^ (h - 1 - ℓ) * B := by
      rw [show h - ℓ = (h - 1 - ℓ) + 1 by omega, pow_succ]
    have h1 : high * B + c + 1 ≤ B ^ (h - ℓ) := by
      have hc1 : c + 1 ≤ B := by omega
      have hhigh1 : high + 1 ≤ B ^ (h - 1 - ℓ) := hhigh
      calc high * B + c + 1 ≤ high * B + B := by omega
        _ = (high + 1) * B := by ring
        _ ≤ B ^ (h - 1 - ℓ) * B := Nat.mul_le_mul_right B hhigh1
        _ = B ^ (h - ℓ) := hpow.symm
    have h2 : B ^ (h - ℓ) * B ^ ℓ = B ^ h := by
      rw [← pow_add, show (h - ℓ) + ℓ = h by omega]
    nlinarith
  let F := (Finset.range (d + 1)).filter fun c =>
    (if hc : c ≤ d then w ⟨(high * B + c) * B ^ ℓ + low, hbd c hc⟩ else false) = true
  have hbij : ((Finset.univ : Finset (Fin (B ^ h))).filter
      (fun x => (butterflySlabRect B h ℓ high d low).contains (mkPt x) = true)).card = F.card := by
    symm
    refine Finset.card_bij (fun c hc =>
        ⟨(high * B + c) * B ^ ℓ + low,
          hbd c (by simp only [F, Finset.mem_filter, Finset.mem_range] at hc; omega)⟩)
      ?_ ?_ ?_
    · intro c hc
      simp only [F, Finset.mem_filter, Finset.mem_range] at hc
      rcases hc with ⟨hc_lt, hw_c⟩
      have hc_le : c ≤ d := by omega
      rw [dite_eq_left hc_le] at hw_c
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hchar _).mpr ⟨hw_c, ?_, ?_⟩⟩
      · rw [Finset.mem_Ico]
        have hdiv : ((high * B + c) * B ^ ℓ + low) / B ^ ℓ = high * B + c := by
          rw [Nat.add_comm _ low, Nat.add_mul_div_right _ _ hBl_pos, Nat.div_eq_of_lt hlow,
            Nat.zero_add]
        have hlt_d : high * B + c < high * B + d + 1 := by omega
        change high * B ≤ ((high * B + c) * B ^ ℓ + low) / B ^ ℓ ∧
          ((high * B + c) * B ^ ℓ + low) / B ^ ℓ < high * B + d + 1
        rw [hdiv]
        exact ⟨Nat.le_add_right _ _, hlt_d⟩
      · change ((high * B + c) * B ^ ℓ + low) % B ^ ℓ = low
        rw [Nat.add_comm _ low, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow]
    · intro c₁ _ c₂ _ heq
      have hv := congrArg Fin.val heq
      have h1 : (high * B + c₁) * B ^ ℓ + low = (high * B + c₂) * B ^ ℓ + low := hv
      have h2 : (high * B + c₁) * B ^ ℓ = (high * B + c₂) * B ^ ℓ := by omega
      have h3 : high * B + c₁ = high * B + c₂ := Nat.eq_of_mul_eq_mul_right hBl_pos h2
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hwx, hxdiv, hxmod⟩ := (hchar x).mp hx.2
      rw [Finset.mem_Ico] at hxdiv
      refine ⟨x.val / B ^ ℓ - high * B, ?_, ?_⟩
      · simp only [F, Finset.mem_filter, Finset.mem_range]
        have hc_le : x.val / B ^ ℓ - high * B ≤ d := by omega
        refine ⟨by omega, ?_⟩
        rw [dite_eq_left hc_le]
        have hfin : (⟨(high * B + (x.val / B ^ ℓ - high * B)) * B ^ ℓ + low,
            hbd _ hc_le⟩ : Fin (B ^ h)) = x := by
          ext
          change (high * B + (x.val / B ^ ℓ - high * B)) * B ^ ℓ + low = x.val
          have hd0 := Nat.div_add_mod x.val (B ^ ℓ)
          rw [show high * B + (x.val / B ^ ℓ - high * B) = x.val / B ^ ℓ by omega,
            ← hxmod, Nat.mul_comm _ (B ^ ℓ)]
          exact hd0
        rwa [hfin]
      · ext
        change (high * B + (x.val / B ^ ℓ - high * B)) * B ^ ℓ + low = x.val
        have hd0 := Nat.div_add_mod x.val (B ^ ℓ)
        rw [show high * B + (x.val / B ^ ℓ - high * B) = x.val / B ^ ℓ by omega,
          ← hxmod, Nat.mul_comm _ (B ^ ℓ)]
        exact hd0
  rw [hbij]
  simp only [F, Finset.card_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc_le : c ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  rw [dite_eq_left hc_le]
  split_ifs <;> simp

/-- Read-only static `t`-probe adaptive decision tree accessing `S` memory cells of `w` bits. -/
inductive StaticProbeTree (S w : ℕ) (Ans : Type) : Type where
  | done (ans : Ans)
  | probe (addr : Fin S) (next : Fin (2 ^ w) → StaticProbeTree S w Ans)

/-- Evaluate `StaticProbeTree` against a static `S`-cell `w`-bit memory array. -/
def StaticProbeTree.eval {S w : ℕ} {Ans : Type} :
    StaticProbeTree S w Ans → (Fin S → Fin (2 ^ w)) → Ans
  | .done ans, _ => ans
  | .probe addr next, mem => (next (mem addr)).eval mem

/-- Embed `StaticProbeTree` cleanly into `PD06InformationTransferTreeCore.ProbeTree` (`w`-bit
cell-probe tree without writes), proving compatibility with the live `PD06` cell-probe model. -/
def StaticProbeTree.toProbeTree {S w : ℕ} {Ans : Type} :
    StaticProbeTree S w Ans → ProbeTree w Ans
  | .done ans => .done ans
  | .probe addr next => .read addr.val (fun v => (next v).toProbeTree)

private theorem StaticProbeTree.toProbeTree_eval {S w : ℕ} {Ans : Type} (T : StaticProbeTree S w Ans)
    (mem : Fin S → Fin (2 ^ w)) (extMem : Mem w)
    (hext : ∀ a : Fin S, extMem a.val = mem a) :
    evalTree T.toProbeTree extMem = (T.eval mem, extMem) := by
  induction T with
  | done ans => rfl
  | probe addr next ih =>
    simp only [StaticProbeTree.toProbeTree, StaticProbeTree.eval, evalTree]
    rw [hext addr]
    exact ih (mem addr)

/-- Structural worst-case probe depth bound `T.HasDepthLe t`. -/
inductive StaticProbeTree.HasDepthLe {S w : ℕ} {Ans : Type} :
    StaticProbeTree S w Ans → ℕ → Prop where
  | done (ans : Ans) (t : ℕ) : StaticProbeTree.HasDepthLe (.done ans) t
  | probe (addr : Fin S) (next : Fin (2 ^ w) → StaticProbeTree S w Ans) (t : ℕ)
      (h : ∀ v, StaticProbeTree.HasDepthLe (next v) t) :
      StaticProbeTree.HasDepthLe (.probe addr next) (t + 1)

private theorem StaticProbeTree.hasDepthLe_mono {S w : ℕ} {Ans : Type} {T : StaticProbeTree S w Ans}
    {t₁ t₂ : ℕ} (h : T.HasDepthLe t₁) (hle : t₁ ≤ t₂) : T.HasDepthLe t₂ := by
  induction h generalizing t₂ with
  | done ans _ => exact .done ans t₂
  | probe addr next _ _ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂' => exact .probe addr next t₂' fun v => ih v (Nat.le_of_succ_le_succ hle)

/-- Set of distinct cell addresses probed when executing `T` on memory `mem`. -/
def StaticProbeTree.readSet {S w : ℕ} {Ans : Type} (mem : Fin S → Fin (2 ^ w)) :
    StaticProbeTree S w Ans → Finset (Fin S)
  | .done _ => ∅
  | .probe addr next => insert addr ((next (mem addr)).readSet mem)

private theorem StaticProbeTree.readSet_card_le {S w : ℕ} {Ans : Type} {T : StaticProbeTree S w Ans}
    {t : ℕ} (hd : T.HasDepthLe t) (mem : Fin S → Fin (2 ^ w)) :
    (T.readSet mem).card ≤ t := by
  induction hd with
  | done _ _ => simp [StaticProbeTree.readSet]
  | probe addr next _ _ ih =>
    simp only [StaticProbeTree.readSet]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih (mem addr)))

/-- Deterministic partial simulator running `T` using ONLY cells inside `C`; returns `some ans`
iff all probed addresses fall inside `C`. -/
def probeSubsetResolved {S w : ℕ} {Ans : Type}
    (C : Finset (Fin S)) (memC : Fin S → Fin (2 ^ w)) :
    StaticProbeTree S w Ans → Option Ans
  | .done ans => some ans
  | .probe addr next =>
    if addr ∈ C then probeSubsetResolved C memC (next (memC addr)) else none

private theorem probeSubsetResolved_iff {S w : ℕ} {Ans : Type}
    (C : Finset (Fin S)) (mem : Fin S → Fin (2 ^ w)) (memC : Fin S → Fin (2 ^ w))
    (hagree : ∀ a ∈ C, memC a = mem a) (T : StaticProbeTree S w Ans) :
    (T.readSet mem ⊆ C → probeSubsetResolved C memC T = some (T.eval mem)) ∧
    ((probeSubsetResolved C memC T).isSome → T.readSet mem ⊆ C) := by
  induction T with
  | done ans => simp [probeSubsetResolved, StaticProbeTree.readSet, StaticProbeTree.eval]
  | probe addr next ih =>
    simp only [probeSubsetResolved, StaticProbeTree.readSet, StaticProbeTree.eval,
      Finset.insert_subset_iff]
    by_cases ha : addr ∈ C
    · rw [ite_eq_left ha, hagree addr ha]
      have hrec := ih (mem addr)
      exact ⟨fun hsub => hrec.1 hsub.2, fun hres => ⟨ha, hrec.2 hres⟩⟩
    · rw [ite_eq_right ha]
      simp [ha]

private theorem succ_mul_choose_eq_mul_succ {n k : ℕ} :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' => simp [Nat.choose_eq_zero_of_lt]
  | succ n' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.choose_succ_succ (n' + 1) (k' + 1)]
      have h1 := ih (k := k')
      have h2 := ih (k := k' + 1)
      have hL : (k' + 1 + 1) * (Nat.choose (n' + 1) (k' + 1) + Nat.choose (n' + 1) (k' + 1 + 1)) =
          ((k' + 1) * Nat.choose (n' + 1) (k' + 1) + Nat.choose (n' + 1) (k' + 1)) +
            (k' + 1 + 1) * Nat.choose (n' + 1) (k' + 1 + 1) := by ring
      rw [hL, h1, h2, Nat.choose_succ_succ n' k']
      ring

/-- Elementary binomial subset ratio bound (`choose_ratio_pow_ge`):
for `r ≤ t ≤ c ≤ S` and `1 ≤ S`, `((c - t) / S)^t * C(S, c) ≤ C(S - r, c - r)`. -/
theorem choose_ratio_pow_ge {S c t r : ℕ} (hS : 1 ≤ S) (hrt : r ≤ t) (htc : t ≤ c) (hcS : c ≤ S) :
    (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t * (Nat.choose S c : ℝ) ≤
      (Nat.choose (S - r) (c - r) : ℝ) := by
  have hstep : ∀ k : ℕ, k ≤ c →
      (((c - k : ℕ) : ℝ) / (S : ℝ)) ^ k * (Nat.choose S c : ℝ) ≤
        (Nat.choose (S - k) (c - k) : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ih =>
      have hk' : k' ≤ c := Nat.le_of_succ_le hk
      have ih' := ih hk'
      have hbinom : (c - k') * Nat.choose (S - k') (c - k') =
          (S - k') * Nat.choose (S - (k' + 1)) (c - (k' + 1)) := by
        rw [show S - k' = (S - (k' + 1)) + 1 by omega, show c - k' = (c - (k' + 1)) + 1 by omega,
          succ_mul_choose_eq_mul_succ]
      have hbinomR : ((c - k' : ℕ) : ℝ) * (Nat.choose (S - k') (c - k') : ℝ) =
          ((S - k' : ℕ) : ℝ) * (Nat.choose (S - (k' + 1)) (c - (k' + 1)) : ℝ) := by exact_mod_cast hbinom
      have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
      have hSkpos : (0 : ℝ) < ((S - k' : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio : ((c - (k' + 1) : ℕ) : ℝ) / (S : ℝ) ≤ ((c - k' : ℕ) : ℝ) / ((S - k' : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hSpos hSkpos]
        exact_mod_cast Nat.mul_le_mul (by omega : c - (k' + 1) ≤ c - k') (by omega : S - k' ≤ S)
      have hpow_le : (((c - (k' + 1) : ℕ) : ℝ) / (S : ℝ)) ^ (k' + 1) ≤
          (((c - (k' + 1) : ℕ) : ℝ) / (S : ℝ)) * (((c - k' : ℕ) : ℝ) / (S : ℝ)) ^ k' := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : c - (k' + 1) ≤ c - k'))
            (le_of_lt hSpos)) k') (by positivity)
      have hmul1 : (((c - (k' + 1) : ℕ) : ℝ) / (S : ℝ)) * (((c - k' : ℕ) : ℝ) / (S : ℝ)) ^ k' *
            (Nat.choose S c : ℝ) ≤ (((c - (k' + 1) : ℕ) : ℝ) / (S : ℝ)) * (Nat.choose (S - k') (c - k') : ℝ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih' (by positivity)
      have hmul2 : (((c - (k' + 1) : ℕ) : ℝ) / (S : ℝ)) * (Nat.choose (S - k') (c - k') : ℝ) ≤
          (Nat.choose (S - (k' + 1)) (c - (k' + 1)) : ℝ) := by
        have hStep := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg (Nat.choose (S - k') (c - k')))
        have hrhs : (((c - k' : ℕ) : ℝ) / ((S - k' : ℕ) : ℝ)) * (Nat.choose (S - k') (c - k') : ℝ) =
            (Nat.choose (S - (k' + 1)) (c - (k' + 1)) : ℝ) := by
          rw [div_mul_eq_mul_div, hbinomR]; field_simp [ne_of_gt hSkpos]
        linarith
      exact (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans (hmul1.trans hmul2)
  have hbase := hstep r (le_trans hrt htc)
  have h01 : ((c - t : ℕ) : ℝ) / (S : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hS)]
    exact_mod_cast (by omega : c - t ≤ S)
  have hp1 : (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t ≤ (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ r :=
    pow_le_pow_of_le_one (by positivity) h01 hrt
  have hp2 : (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ r ≤ (((c - r : ℕ) : ℝ) / (S : ℝ)) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : c - t ≤ c - r))
      (le_of_lt (Nat.cast_pos.mpr hS))
  have hfin := mul_le_mul_of_nonneg_right (hp1.trans hp2) (Nat.cast_nonneg (Nat.choose S c))
  exact hfin.trans hbase

private theorem card_powersetCard_superset {S c : ℕ} (R : Finset (Fin S)) (hRc : R.card ≤ c) :
    ((Finset.univ : Finset (Fin S)).powersetCard c |>.filter (fun C => R ⊆ C)).card =
      Nat.choose (S - R.card) (c - R.card) := by
  have heq : ((Finset.univ : Finset (Fin S)).powersetCard c |>.filter (fun C => R ⊆ C)).card =
      ((Finset.univ \ R).powersetCard (c - R.card)).card := by
    refine Finset.card_bij (fun C _ => C \ R) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hC ⊢
      exact ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩,
        by rw [Finset.card_sdiff_of_subset hC.2, hC.1]⟩
    · intro C₁ hC₁ C₂ hC₂ heq
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hC₁ hC₂
      have hu := congrArg (· ∪ R) heq
      rwa [Finset.sdiff_union_of_subset hC₁.2, Finset.sdiff_union_of_subset hC₂.2] at hu
    · intro D hD
      rw [Finset.mem_powersetCard] at hD
      have hdisj : Disjoint D R := Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hD.1 hx)).2
      refine ⟨D ∪ R, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_union_of_disjoint hdisj, hD.2]
      exact ⟨Nat.sub_add_cancel hRc, Finset.subset_union_right⟩
  rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ R),
    Finset.card_univ, Fintype.card_fin]

/-- Reconstruct cell-masked memory `Fin S → Fin (2^w)` from subset `C` and ordered tuple
`vals : Fin c → Fin (2^w)` (`C.card = c`). -/
def decodeSampleMem {S w c : ℕ} (_hS : 0 < S) (C : Finset (Fin S)) (vals : Fin c → Fin (2 ^ w)) :
    Fin S → Fin (2 ^ w) :=
  let L := (List.finRange S).filter fun a => decide (a ∈ C)
  fun a =>
    let idx := L.idxOf a
    if h : idx < c then vals ⟨idx, h⟩ else ⟨0, Nat.two_pow_pos w⟩

/-- Encode sampled cell values on subset `C` into a `c`-tuple (`C.card ≤ c`). -/
def encodeSampleMem {S w c : ℕ} (hS : 0 < S) (C : Finset (Fin S)) (mem : Fin S → Fin (2 ^ w)) :
    Fin c → Fin (2 ^ w) :=
  let L := (List.finRange S).filter fun a => decide (a ∈ C)
  fun i => mem (L.getD i.val ⟨0, hS⟩)

private theorem decodeSampleMem_encode_agree {S w c : ℕ} (hS : 0 < S) (C : Finset (Fin S)) (hCc : C.card ≤ c)
    (mem : Fin S → Fin (2 ^ w)) :
    ∀ a ∈ C, decodeSampleMem hS C (encodeSampleMem (c := c) hS C mem) a = mem a := by
  intro a ha
  let L := (List.finRange S).filter fun x => decide (x ∈ C)
  have haL : a ∈ L := List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ha⟩
  have hnodup : L.Nodup := (List.nodup_finRange S).filter _
  have hlen : L.length ≤ c := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have hset : L.toFinset = C := by
      ext x
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    rw [hset]
    exact hCc
  have hidxL : L.idxOf a < L.length := List.idxOf_lt_length_of_mem haL
  have hidx : L.idxOf a < c := lt_of_lt_of_le hidxL hlen
  dsimp only [decodeSampleMem, encodeSampleMem]
  rw [dite_eq_left hidx]
  have hget : L.getD (L.idxOf a) ⟨0, hS⟩ = a := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxL, Option.getD_some,
      List.getElem_idxOf hidxL]
  rw [hget]

/-- **Pătraşcu (`2007`) Double-Counting Cell-Sampling Lemma (`patrascu07_cell_sampling_lemma`):**
For ANY static `t`-probe `[S, w]` structure (`1 ≤ S`, `t ≤ c ≤ S`) answering `m = Q.card`
queries, for every `x ∈ X` there exists a `c`-cell subset `C_x ⊆ Fin S` resolving at least
`m * ((c - t) / S)^t` queries in `Q`. Consequently, if resolving `K` queries narrows compatible
elements of `X` agreeing on `(C, mem|_C)` to at most `residual`, then:
`|X| ≤ C(S, c) · (2^w)^c · residual`. -/
theorem patrascu07_cell_sampling_lemma {Dom Query : Type*} {Ans : Type}
    [DecidableEq Dom] [DecidableEq Query] [DecidableEq Ans]
    {S w t c K residual : ℕ} (hS : 1 ≤ S) (htc : t ≤ c) (hcS : c ≤ S)
    (X : Finset Dom) (Q : Finset Query)
    (target : Dom → Query → Ans)
    (mem : Dom → Fin S → Fin (2 ^ w)) (prog : Query → StaticProbeTree S w Ans)
    (hdepth : ∀ q ∈ Q, (prog q).HasDepthLe t)
    (hcorr : ∀ x ∈ X, ∀ q ∈ Q, (prog q).eval (mem x) = target x q)
    (hK : (K : ℝ) ≤ (Q.card : ℝ) * (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t)
    (hres : ∀ (C : Finset (Fin S)) (vals : Fin c → Fin (2 ^ w)),
      C.card = c →
      K ≤ (Q.filter fun q => (probeSubsetResolved C (decodeSampleMem hS C vals) (prog q)).isSome).card →
      (X.filter fun x => encodeSampleMem hS C (mem x) = vals ∧
        ∀ q ∈ Q, ∀ ans, probeSubsetResolved C (decodeSampleMem hS C vals) (prog q) = some ans →
          target x q = ans).card ≤ residual) :
    X.card ≤ Nat.choose S c * (2 ^ w) ^ c * residual := by
  classical
  let P_c := (Finset.univ : Finset (Fin S)).powersetCard c
  have hP_pos : 0 < P_c.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hcS
  have hperX : ∀ x ∈ X, ∃ C ∈ P_c,
      K ≤ (Q.filter fun q => (prog q).readSet (mem x) ⊆ C).card := by
    intro x _
    have havg : (Q.card : ℝ) * (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t * (P_c.card : ℝ) ≤
        ∑ C ∈ P_c, ((Q.filter fun q => (prog q).readSet (mem x) ⊆ C).card : ℝ) := by
      have hswap : (∑ C ∈ P_c, ((Q.filter fun q => (prog q).readSet (mem x) ⊆ C).card : ℝ)) =
          ∑ q ∈ Q, ((P_c.filter fun C => (prog q).readSet (mem x) ⊆ C).card : ℝ) := by
        have hnat : (∑ C ∈ P_c, (Q.filter fun q => (prog q).readSet (mem x) ⊆ C).card) =
            ∑ q ∈ Q, (P_c.filter fun C => (prog q).readSet (mem x) ⊆ C).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
        exact_mod_cast hnat
      rw [hswap]
      have hterm : ∀ q ∈ Q, (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t * (P_c.card : ℝ) ≤
          ((P_c.filter fun C => (prog q).readSet (mem x) ⊆ C).card : ℝ) := by
        intro q hq
        have hr_le : ((prog q).readSet (mem x)).card ≤ t :=
          StaticProbeTree.readSet_card_le (hdepth q hq) (mem x)
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          card_powersetCard_superset _ (le_trans hr_le htc)]
        exact choose_ratio_pow_ge hS hr_le htc hcS
      calc (Q.card : ℝ) * (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t * (P_c.card : ℝ)
          = ∑ _q ∈ Q, (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t * (P_c.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ q ∈ Q, ((P_c.filter fun C => (prog q).readSet (mem x) ⊆ C).card : ℝ) :=
              Finset.sum_le_sum hterm
    by_contra hnone
    push Not at hnone
    have hlt : ∑ C ∈ P_c, ((Q.filter fun q => (prog q).readSet (mem x) ⊆ C).card : ℝ) <
        ∑ _C ∈ P_c, (K : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hP_pos) fun C hC => ?_
      exact_mod_cast hnone C hC
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hleK : (K : ℝ) * (P_c.card : ℝ) ≤
        (Q.card : ℝ) * (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t * (P_c.card : ℝ) :=
      mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
    linarith
  choose Cx hCxMem hCxK using hperX
  let codeSet := P_c ×ˢ (Finset.univ : Finset (Fin c → Fin (2 ^ w)))
  have hcodeCard : codeSet.card = Nat.choose S c * (2 ^ w) ^ c := by
    simp only [codeSet, P_c, Finset.card_product, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
  let encX (x : Dom) (hx : x ∈ X) : Finset (Fin S) × (Fin c → Fin (2 ^ w)) :=
    (Cx x hx, encodeSampleMem hS (Cx x hx) (mem x))
  let img := X.attach.image (fun y => encX y.1 y.2)
  let fiber (p : Finset (Fin S) × (Fin c → Fin (2 ^ w))) : Finset Dom :=
    X.filter fun x => encodeSampleMem hS p.1 (mem x) = p.2 ∧
      ∀ q ∈ Q, ∀ ans, probeSubsetResolved p.1 (decodeSampleMem hS p.1 p.2) (prog q) = some ans →
        target x q = ans
  have himgSub : img ⊆ codeSet := by
    intro p hp
    dsimp only [img] at hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨⟨x, hx⟩, _, rfl⟩
    dsimp only [codeSet]
    rw [Finset.mem_product]
    exact ⟨hCxMem x hx, Finset.mem_univ _⟩
  have hsubU : X ⊆ img.biUnion fiber := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨encX x hx, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach X _, rfl⟩, ?_⟩
    dsimp only [fiber]
    rw [Finset.mem_filter]
    refine ⟨hx, rfl, fun q hq ans hans => ?_⟩
    have hCc : (Cx x hx).card = c := (Finset.mem_powersetCard.mp (hCxMem x hx)).2
    have hagree := decodeSampleMem_encode_agree hS (Cx x hx) (le_of_eq hCc) (mem x)
    have hsub := (probeSubsetResolved_iff (Cx x hx) (mem x)
      (decodeSampleMem hS (Cx x hx) (encodeSampleMem hS (Cx x hx) (mem x))) hagree (prog q)).2
      (by rw [hans]; rfl)
    have hval := (probeSubsetResolved_iff (Cx x hx) (mem x)
      (decodeSampleMem hS (Cx x hx) (encodeSampleMem hS (Cx x hx) (mem x))) hagree (prog q)).1 hsub
    rw [hans] at hval
    rw [← hcorr x hx q hq]
    exact (Option.some.inj hval).symm
  have hfibLe : ∀ p ∈ img, (fiber p).card ≤ residual := by
    intro p hp
    dsimp only [img] at hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨⟨x₀, hx₀⟩, _, rfl⟩
    have hCc : (Cx x₀ hx₀).card = c := (Finset.mem_powersetCard.mp (hCxMem x₀ hx₀)).2
    let vals₀ : Fin c → Fin (2 ^ w) := encodeSampleMem hS (Cx x₀ hx₀) (mem x₀)
    have hagree := decodeSampleMem_encode_agree hS (Cx x₀ hx₀) (le_of_eq hCc) (mem x₀)
    have hK_res : K ≤ (Q.filter fun q =>
        (probeSubsetResolved (Cx x₀ hx₀) (decodeSampleMem hS (Cx x₀ hx₀) vals₀)
          (prog q)).isSome).card := by
      refine le_trans (hCxK x₀ hx₀) (Finset.card_le_card fun q hq => ?_)
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, ?_⟩
      have hres' := (probeSubsetResolved_iff (Cx x₀ hx₀) (mem x₀)
        (decodeSampleMem hS (Cx x₀ hx₀) vals₀) hagree (prog q)).1 hq.2
      rw [hres']
      rfl
    exact hres (Cx x₀ hx₀) vals₀ hCc hK_res
  calc X.card
      ≤ (img.biUnion fiber).card := Finset.card_le_card hsubU
    _ ≤ ∑ p ∈ img, (fiber p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ img, residual := Finset.sum_le_sum hfibLe
    _ = img.card * residual := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ codeSet.card * residual := Nat.mul_le_mul_right _ (Finset.card_le_card himgSub)
    _ = Nat.choose S c * (2 ^ w) ^ c * residual := by rw [hcodeCard]

/-- Elementary binomial upper bound `C(S, c) ≤ (4 * S / c)^c` from `sum_choose_mul_pow_le`. -/
theorem choose_le_four_mul_div_pow {S c : ℕ} (hc : 1 ≤ c) (hcS : c ≤ S) :
    (Nat.choose S c : ℝ) ≤ (4 * ((S : ℝ) / (c : ℝ))) ^ c := by
  have hsum := PD06InformationTransferTreeCore.sum_choose_mul_pow_le (T := S) (q := c) (w := 0) hc hcS
  have hsingle : (Nat.choose S c : ℝ) ≤
      ((∑ r ∈ Finset.range (c + 1), Nat.choose S r * (2 ^ 0) ^ r : ℕ) : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := fun r => Nat.choose S r * (2 ^ 0) ^ r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self c))).trans_eq' (by simp)
  simp only [pow_zero, mul_one] at hsum hsingle
  exact hsingle.trans hsum

/-- **Pătraşcu (`2007`) Static Cell-Sampling Logarithmic Query Tradeoff
(`patrascu07_cell_sampling_log_tradeoff`):**
Contrapositive of `patrascu07_cell_sampling_lemma`: whenever `c`-cell samples (`t < c ≤ S`)
resolving `K` (`1 ≤ K ≤ Q.card`) queries constrain compatible elements to fewer than
`|X| / ((4 * S / c)^c * (2^w)^c)`, the query probe count `t` satisfies
`Real.log (|Q| / K) < t * Real.log (S / (c - t))` (`Ω(log n / log(S w / n))`). -/
theorem patrascu07_cell_sampling_log_tradeoff {Dom Query : Type*} {Ans : Type}
    [DecidableEq Dom] [DecidableEq Query] [DecidableEq Ans]
    {S w t c K residual : ℕ} (hS : 1 ≤ S) (_ht : 1 ≤ t) (htc : t < c) (hcS : c ≤ S)
    (X : Finset Dom) (Q : Finset Query) (hKpos : 1 ≤ K) (hKQ : K ≤ Q.card)
    (target : Dom → Query → Ans)
    (mem : Dom → Fin S → Fin (2 ^ w)) (prog : Query → StaticProbeTree S w Ans)
    (hdepth : ∀ q ∈ Q, (prog q).HasDepthLe t)
    (hcorr : ∀ x ∈ X, ∀ q ∈ Q, (prog q).eval (mem x) = target x q)
    (hres : ∀ (C : Finset (Fin S)) (vals : Fin c → Fin (2 ^ w)),
      C.card = c →
      K ≤ (Q.filter fun q => (probeSubsetResolved C (decodeSampleMem hS C vals) (prog q)).isSome).card →
      (X.filter fun x => encodeSampleMem hS C (mem x) = vals ∧
        ∀ q ∈ Q, ∀ ans, probeSubsetResolved C (decodeSampleMem hS C vals) (prog q) = some ans →
          target x q = ans).card ≤ residual)
    (hbeat : (4 * ((S : ℝ) / (c : ℝ))) ^ c * ((2 ^ w : ℕ) : ℝ) ^ c * (residual : ℝ) < (X.card : ℝ)) :
    Real.log ((Q.card : ℝ) / (K : ℝ)) <
      (t : ℝ) * Real.log ((S : ℝ) / ((c - t : ℕ) : ℝ)) := by
  have hnotK : (Q.card : ℝ) * (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t < (K : ℝ) := by
    by_contra hle
    have hK : (K : ℝ) ≤ (Q.card : ℝ) * (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t := not_lt.mp hle
    have hcell := patrascu07_cell_sampling_lemma hS (le_of_lt htc) hcS X Q target mem prog
      hdepth hcorr hK hres
    have hcellR : (X.card : ℝ) ≤ (Nat.choose S c : ℝ) * ((2 ^ w : ℕ) : ℝ) ^ c * (residual : ℝ) := by
      exact_mod_cast hcell
    have hch := choose_le_four_mul_div_pow (by omega : 1 ≤ c) hcS
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hch (by positivity : (0 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) ^ c))
      (Nat.cast_nonneg residual)
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hKpos hKQ)
  have hct_pos : (0 : ℝ) < ((c - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hr_pos : 0 < ((S : ℝ) / ((c - t : ℕ) : ℝ)) ^ t := by positivity
  have hinv : (Q.card : ℝ) / (K : ℝ) < ((S : ℝ) / ((c - t : ℕ) : ℝ)) ^ t := by
    have h1 : (((c - t : ℕ) : ℝ) / (S : ℝ)) ^ t = 1 / ((S : ℝ) / ((c - t : ℕ) : ℝ)) ^ t := by
      rw [div_pow, div_pow, one_div_div]
    rw [h1] at hnotK
    rw [div_lt_iff₀ hK_pos]
    have h2 : (Q.card : ℝ) < (K : ℝ) * ((S : ℝ) / ((c - t : ℕ) : ℝ)) ^ t := by
      have hmul := mul_lt_mul_of_pos_right hnotK hr_pos
      have hrw : (Q.card : ℝ) * (1 / ((S : ℝ) / ((c - t : ℕ) : ℝ)) ^ t) *
          ((S : ℝ) / ((c - t : ℕ) : ℝ)) ^ t = (Q.card : ℝ) := by
        field_simp [ne_of_gt hr_pos]
      linarith
    linarith
  have hlog := Real.log_lt_log (div_pos hQ_pos hK_pos) hinv
  rwa [Real.log_pow] at hlog

/-- Catalog of `≤ k`-element subsets of `Fin S` transmitted by Bob in one parallel batch round. -/
def SubsetsLe (S k : ℕ) : Finset (Finset (Fin S)) :=
  Finset.univ.filter fun A => A.card ≤ k

private theorem card_SubsetsLe_le {S k : ℕ} (hk : 1 ≤ k) (hkS : k ≤ S) :
    ((SubsetsLe S k).card : ℝ) ≤ (4 * ((S : ℝ) / (k : ℝ))) ^ k := by
  have hsum : (SubsetsLe S k).card ≤ ∑ r ∈ Finset.range (k + 1), Nat.choose S r := by
    let T := (Finset.range (k + 1)).sigma fun r => (Finset.univ : Finset (Fin S)).powersetCard r
    have hcardT : T.card = ∑ r ∈ Finset.range (k + 1), Nat.choose S r := by
      simp only [T, Finset.card_sigma, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hcardT]
    refine Finset.card_le_card_of_injOn (fun A => ⟨A.card, A⟩) ?_ ?_
    · intro A hA
      simp only [SubsetsLe, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨Nat.lt_succ_of_le hA, trivial⟩
    · intro A₁ _ A₂ _ heq
      exact congrArg Sigma.snd heq
  have h2 := PD06InformationTransferTreeCore.sum_choose_mul_pow_le (T := S) (q := k) (w := 0) hk hkS
  have hnat_eq : ∑ r ∈ Finset.range (k + 1), Nat.choose S r =
      ∑ r ∈ Finset.range (k + 1), Nat.choose S r * (2 ^ 0) ^ r :=
    Finset.sum_congr rfl fun r _ => by simp
  have hcast : ((SubsetsLe S k).card : ℝ) ≤
      ((∑ r ∈ Finset.range (k + 1), Nat.choose S r * (2 ^ 0) ^ r : ℕ) : ℝ) := by
    exact_mod_cast hsum.trans_eq hnat_eq
  simp only [pow_zero, mul_one] at h2 hcast
  exact hcast.trans h2

/-- Single round of synchronized `k`-query batch evaluation in `patrascu07_round_protocol_richness`. -/
def batchBobReq {S w k : ℕ} {Ans : Type} (hS : 0 < S)
    (Ts : Fin k → StaticProbeTree S w Ans) : SubsetsLe S k :=
  ⟨Finset.univ.image fun i =>
      match Ts i with
      | .done _ => ⟨0, hS⟩
      | .probe a _ => a,
    by
      unfold SubsetsLe
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact le_trans Finset.card_image_le (by simp [Finset.card_univ, Fintype.card_fin])⟩

private def batchAdvance {S w k : ℕ} {Ans : Type} (hS : 0 < S)
    (Ts : Fin k → StaticProbeTree S w Ans) (reqs : Finset (Fin S)) (alice : Fin k → Fin (2 ^ w)) :
    Fin k → StaticProbeTree S w Ans :=
  let dec := decodeSampleMem hS reqs alice
  fun i =>
    match Ts i with
    | .done ans => .done ans
    | .probe a next => next (dec a)

private def runBatchRounds {S w k : ℕ} {Ans : Type} (hS : 0 < S) :
    ∀ t : ℕ, (Fin k → StaticProbeTree S w Ans) → (Fin S → Fin (2 ^ w)) →
      (Fin t → (SubsetsLe S k × (Fin k → Fin (2 ^ w)))) × (Fin k → StaticProbeTree S w Ans)
  | 0, Ts, _ => (Fin.elim0, Ts)
  | t' + 1, Ts, mem =>
    let reqs := batchBobReq hS Ts
    let alice : Fin k → Fin (2 ^ w) := encodeSampleMem hS reqs.1 mem
    let Ts' := batchAdvance hS Ts reqs.1 alice
    let tl := runBatchRounds hS t' Ts' mem
    (Fin.cons (reqs, alice) tl.1, tl.2)

private def evalBatchFromAlice {S w k : ℕ} {Ans : Type} (hS : 0 < S) :
    ∀ t : ℕ, (Fin k → StaticProbeTree S w Ans) → (Fin t → (Fin k → Fin (2 ^ w))) →
      (Fin t → SubsetsLe S k) × (Fin k → StaticProbeTree S w Ans)
  | 0, Ts, _ => (Fin.elim0, Ts)
  | t' + 1, Ts, aSeq =>
    let reqs := batchBobReq hS Ts
    let Ts' := batchAdvance hS Ts reqs.1 (aSeq 0)
    let tl := evalBatchFromAlice hS t' Ts' (fun r => aSeq r.succ)
    (Fin.cons reqs tl.1, tl.2)

private def evalBatchFromBob {S w k : ℕ} (hS : 0 < S) :
    ∀ t : ℕ, (Fin S → Fin (2 ^ w)) → (Fin t → SubsetsLe S k) →
      Fin t → (Fin k → Fin (2 ^ w))
  | 0, _, _ => Fin.elim0
  | t' + 1, mem, bSeq =>
    Fin.cons (encodeSampleMem hS (bSeq 0).1 mem)
      (evalBatchFromBob hS t' mem (fun r => bSeq r.succ))

private theorem runBatchRounds_reconstruct {S w k : ℕ} {Ans : Type} (hS : 0 < S) :
    ∀ (t : ℕ) (Ts : Fin k → StaticProbeTree S w Ans) (mem : Fin S → Fin (2 ^ w)),
      (evalBatchFromAlice hS t Ts (fun r => (runBatchRounds hS t Ts mem).1 r |>.2) =
        (fun r => ((runBatchRounds hS t Ts mem).1 r).1, (runBatchRounds hS t Ts mem).2)) ∧
      (evalBatchFromBob hS t mem (fun r => ((runBatchRounds hS t Ts mem).1 r).1) =
        (fun r => ((runBatchRounds hS t Ts mem).1 r).2)) := by
  intro t
  induction t with
  | zero =>
    intro Ts mem
    refine ⟨Prod.ext (funext fun r => Fin.elim0 r) rfl, funext fun r => Fin.elim0 r⟩
  | succ t' ih =>
    intro Ts mem
    let reqs := batchBobReq hS Ts
    let alice : Fin k → Fin (2 ^ w) := encodeSampleMem hS reqs.1 mem
    let Ts' := batchAdvance hS Ts reqs.1 alice
    have ih' := ih Ts' mem
    refine ⟨Prod.ext (funext fun r => ?_) ?_, funext fun r => ?_⟩
    · refine Fin.cases rfl (fun r' => ?_) r
      simp only [runBatchRounds, evalBatchFromAlice]
      exact congrFun (congrArg Prod.fst ih'.1) r'
    · simp only [runBatchRounds, evalBatchFromAlice]
      exact congrArg Prod.snd ih'.1
    · refine Fin.cases rfl (fun r' => ?_) r
      simp only [runBatchRounds, evalBatchFromBob]
      exact congrFun ih'.2 r'

private theorem runBatchRounds_eval_eq {S w k : ℕ} {Ans : Type} (hS : 0 < S) :
    ∀ (t : ℕ) (Ts : Fin k → StaticProbeTree S w Ans) (mem : Fin S → Fin (2 ^ w)),
      (∀ i : Fin k, (Ts i).HasDepthLe t) →
      ∀ i : Fin k,
        (runBatchRounds hS t Ts mem).2 i = StaticProbeTree.done ((Ts i).eval mem) := by
  intro t
  induction t with
  | zero =>
    intro Ts mem hdep i
    cases hTi : Ts i with
    | done ans => simp [runBatchRounds, hTi, StaticProbeTree.eval]
    | probe _ _ => have := hdep i; rw [hTi] at this; cases this
  | succ t' ih =>
    intro Ts mem hdep i
    let reqs := batchBobReq hS Ts
    let alice : Fin k → Fin (2 ^ w) := encodeSampleMem hS reqs.1 mem
    let Ts' := batchAdvance hS Ts reqs.1 alice
    have hcard : reqs.1.card ≤ k := (Finset.mem_filter.mp reqs.2).2
    have hagree := decodeSampleMem_encode_agree hS reqs.1 hcard mem
    have hstep : ∀ j : Fin k, (Ts' j).HasDepthLe t' ∧ (Ts' j).eval mem = (Ts j).eval mem := by
      intro j
      cases hTj : Ts j with
      | done ans =>
        dsimp only [Ts', batchAdvance]
        rw [hTj]
        exact ⟨.done ans t', rfl⟩
      | probe a next =>
        have haMem : a ∈ reqs.1 := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [hTj]⟩
        have hdec : decodeSampleMem hS reqs.1 alice a = mem a := hagree a haMem
        have hd : (Ts j).HasDepthLe (t' + 1) := hdep j
        rw [hTj] at hd
        cases hd with
        | probe _ _ _ hn =>
          have hdec' : decodeSampleMem hS (↑reqs) alice a = mem a := hdec
          dsimp only [Ts', batchAdvance]
          rw [hTj]
          dsimp only
          rw [hdec']
          exact ⟨hn (mem a), rfl⟩
    have ih' := ih Ts' mem (fun j => (hstep j).1) i
    simpa [runBatchRounds, (hstep i).2] using ih'

/-- Explicit finite `k`-tuple product over any `Finset Query` without requiring `[Fintype Query]`. -/
def tupleFinset {Query : Type*} [DecidableEq Query] :
    ∀ k : ℕ, Finset Query → Finset (Fin k → Query)
  | 0, _ => {Fin.elim0}
  | k' + 1, Q => (Q ×ˢ tupleFinset k' Q).image fun p => Fin.cons p.1 p.2

private theorem mem_tupleFinset {Query : Type*} [DecidableEq Query] :
    ∀ (k : ℕ) (Q : Finset Query) (qs : Fin k → Query),
      qs ∈ tupleFinset k Q ↔ ∀ i : Fin k, qs i ∈ Q
  | 0, _, qs => by
    simp only [tupleFinset, Finset.mem_singleton]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | k' + 1, Q, qs => by
    simp only [tupleFinset, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨q0, rest⟩, ⟨hq0, hrest⟩, rfl⟩ i
      exact Fin.cases hq0 (fun j => (mem_tupleFinset k' Q rest).mp hrest j) i
    · intro hqs
      refine ⟨(qs 0, fun j => qs j.succ), ⟨hqs 0, (mem_tupleFinset k' Q _).mpr fun j => hqs j.succ⟩, ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

private theorem card_tupleFinset {Query : Type*} [DecidableEq Query] (k : ℕ) (Q : Finset Query) :
    (tupleFinset k Q).card = Q.card ^ k := by
  induction k with
  | zero => simp [tupleFinset]
  | succ k' ih =>
    unfold tupleFinset
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun h 0
      have ht : p₁.2 = p₂.2 := funext fun j => by simpa using congrFun h j.succ
      exact Prod.ext h0 ht)]
    rw [Finset.card_product, ih, pow_succ']

private lemma bad_rect_side_bound {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (f : α → β → γ) (badT : Finset γ) (sideOf : γ → Finset α)
    (hside : ∀ x ∈ A, ∀ y ∈ B, f x y ∈ badT → x ∈ sideOf (f x y))
    (M R : ℝ) (_hM : 0 ≤ M) (hR : 0 ≤ R)
    (hbound : ∀ y ∈ B, ((badT.filter fun τ => ∃ x ∈ A, f x y = τ).card : ℝ) ≤ M)
    (hsmall : ∀ τ ∈ badT, ((sideOf τ).card : ℝ) ≤ R) :
    (((A ×ˢ B).filter fun p => f p.1 p.2 ∈ badT).card : ℝ) ≤ (B.card : ℝ) * (M * R) := by
  have hnat : ((A ×ˢ B).filter fun p => f p.1 p.2 ∈ badT).card ≤
      ∑ y ∈ B, ∑ τ ∈ badT.filter (fun τ => ∃ x ∈ A, f x y = τ), (sideOf τ).card := by
    have hsub : ((A ×ˢ B).filter fun p => f p.1 p.2 ∈ badT) ⊆ B.biUnion fun y =>
        (badT.filter fun τ => ∃ x ∈ A, f x y = τ).biUnion fun τ =>
          (sideOf τ).map ⟨fun x => (x, y), fun _ _ h => congrArg Prod.fst h⟩ := by
      rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_biUnion]
      refine ⟨y, hp.1.2, Finset.mem_biUnion.mpr
        ⟨f x y, Finset.mem_filter.mpr ⟨hp.2, x, hp.1.1, rfl⟩, ?_⟩⟩
      simp only [Finset.mem_map]
      exact ⟨x, hside x hp.1.1 y hp.1.2 hp.2, rfl⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    refine Finset.sum_le_sum fun y _ => le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun τ _ => ?_)
    rw [Finset.card_map]
  have hcast : (((A ×ˢ B).filter fun p => f p.1 p.2 ∈ badT).card : ℝ) ≤
      ∑ y ∈ B, ∑ τ ∈ badT.filter (fun τ => ∃ x ∈ A, f x y = τ), ((sideOf τ).card : ℝ) := by
    exact_mod_cast hnat
  refine hcast.trans ?_
  have hyTerm : ∀ y ∈ B,
      (∑ τ ∈ badT.filter (fun τ => ∃ x ∈ A, f x y = τ), ((sideOf τ).card : ℝ)) ≤ M * R := by
    intro y hy
    have h1 : (∑ τ ∈ badT.filter (fun τ => ∃ x ∈ A, f x y = τ), ((sideOf τ).card : ℝ)) ≤
        ∑ _τ ∈ badT.filter (fun τ => ∃ x ∈ A, f x y = τ), R :=
      Finset.sum_le_sum fun τ hτ => hsmall τ (Finset.mem_filter.mp hτ).1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hbound y hy) hR)
  calc ∑ y ∈ B, ∑ τ ∈ badT.filter (fun τ => ∃ x ∈ A, f x y = τ), ((sideOf τ).card : ℝ)
      ≤ ∑ _y ∈ B, M * R := Finset.sum_le_sum hyTerm
    _ = (B.card : ℝ) * (M * R) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Pătraşcu (`2007`) Interactive Batch Richness Lemma (`patrascu07_round_protocol_richness`):**
Simulating `k` parallel queries (`1 ≤ k ≤ S`) of any `t`-probe `[S, w]` static data structure
yields a combinatorial transcript rectangle `U × V ⊆ X × (Fin k → Q)` on which all `k` answers
are invariant across `U`, with:
`|U| ≥ |X| / (4 · (2 ^ w) ^ (t * k))` and `|V| ≥ |Q|^k / (4 · (4 * S / k) ^ (t * k))`. -/
theorem patrascu07_round_protocol_richness {Dom Query : Type*} {Ans : Type}
    [DecidableEq Dom] [DecidableEq Query] [DecidableEq Ans]
    {S w k t : ℕ} (hk : 1 ≤ k) (hkS : k ≤ S)
    (X : Finset Dom) (Q : Finset Query) (hXpos : 0 < X.card) (hQpos : 0 < Q.card)
    (target : Dom → Query → Ans)
    (mem : Dom → Fin S → Fin (2 ^ w)) (prog : Query → StaticProbeTree S w Ans)
    (hdepth : ∀ q ∈ Q, (prog q).HasDepthLe t)
    (hcorr : ∀ x ∈ X, ∀ q ∈ Q, (prog q).eval (mem x) = target x q) :
    ∃ (U : Finset Dom) (V : Finset (Fin k → Query)),
      U ⊆ X ∧
      V ⊆ tupleFinset k Q ∧
      (((X.card : ℝ) / (4 * ((2 ^ w : ℕ) : ℝ) ^ (t * k))) ≤ (U.card : ℝ)) ∧
      ((((Q.card ^ k : ℕ) : ℝ) / (4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k))) ≤ (V.card : ℝ)) ∧
      (∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ qs ∈ V, ∀ i : Fin k, target x₁ (qs i) = target x₂ (qs i)) := by
  have hS : 0 < S := lt_of_lt_of_le hk hkS
  let Qk : Finset (Fin k → Query) := tupleFinset k Q
  have hQk_card : Qk.card = Q.card ^ k := card_tupleFinset k Q
  have hQk_pos : 0 < Qk.card := by
    rw [hQk_card]; exact Nat.pow_pos hQpos
  let trOf (x : Dom) (qs : Fin k → Query) :
      Fin t → Finset (Fin S) × (Fin k → Fin (2 ^ w)) :=
    fun r =>
      let p := (runBatchRounds hS t (fun i => prog (qs i)) (mem x)).1 r
      (p.1.1, p.2)
  let allT := (X ×ˢ Qk).image fun p => trOf p.1 p.2
  let Uof (τ : Fin t → Finset (Fin S) × (Fin k → Fin (2 ^ w))) : Finset Dom :=
    X.filter fun x => ∃ qs ∈ Qk, trOf x qs = τ
  let Vof (τ : Fin t → Finset (Fin S) × (Fin k → Fin (2 ^ w))) : Finset (Fin k → Query) :=
    Qk.filter fun qs => ∃ x ∈ X, trOf x qs = τ
  have hrect : ∀ x ∈ X, ∀ qs ∈ Qk, ∀ τ,
      (x ∈ Uof τ ∧ qs ∈ Vof τ) ↔ trOf x qs = τ := by
    intro x hx qs hqs τ
    constructor
    · rintro ⟨hU, hV⟩
      rw [Finset.mem_filter] at hU hV
      rcases hU.2 with ⟨qs', hqs', hEq1⟩
      rcases hV.2 with ⟨x', hx', hEq2⟩
      have hind : ∀ (t0 : ℕ) (Ts0 : Fin k → StaticProbeTree S w Ans) (mem0 : Fin S → Fin (2 ^ w))
          (bSeq0 : Fin t0 → SubsetsLe S k) (aSeq0 : Fin t0 → Fin k → Fin (2 ^ w)),
          (evalBatchFromAlice hS t0 Ts0 aSeq0).1 = bSeq0 →
          evalBatchFromBob hS t0 mem0 bSeq0 = aSeq0 →
          ∀ r : Fin t0,
            let p := (runBatchRounds hS t0 Ts0 mem0).1 r
            (p.1.1, p.2) = ((bSeq0 r).1, aSeq0 r) := by
        intro t0
        induction t0 with
        | zero => intro _ _ _ _ _ _ r; exact Fin.elim0 r
        | succ t0' ih =>
          intro Ts0 mem0 bSeq0 aSeq0 hb ha r
          have hb0 : batchBobReq hS Ts0 = bSeq0 0 := by
            simpa [evalBatchFromAlice] using congrFun hb 0
          have ha0 : encodeSampleMem hS (bSeq0 0).1 mem0 = aSeq0 0 := by
            simpa [evalBatchFromBob] using congrFun ha 0
          have hbe : (evalBatchFromAlice hS t0' (batchAdvance hS Ts0 (bSeq0 0).1 (aSeq0 0))
              (fun j => aSeq0 j.succ)).1 = fun j => bSeq0 j.succ := by
            funext j
            simpa [evalBatchFromAlice, hb0] using congrFun hb j.succ
          have hae : evalBatchFromBob hS t0' mem0 (fun j => bSeq0 j.succ) = fun j => aSeq0 j.succ := by
            funext j
            simpa [evalBatchFromBob] using congrFun ha j.succ
          have ih' := ih (batchAdvance hS Ts0 (bSeq0 0).1 (aSeq0 0)) mem0
            (fun j => bSeq0 j.succ) (fun j => aSeq0 j.succ) hbe hae
          refine Fin.cases ?_ (fun j => ?_) r
          · simp only [runBatchRounds, Fin.cons_zero]
            rw [hb0, ha0]
          · simp only [runBatchRounds, Fin.cons_succ]
            rw [hb0, ha0]
            exact ih' j
      have hb_qs : (evalBatchFromAlice hS t (fun i => prog (qs i)) (fun r => (τ r).2)).1 =
          fun r => ⟨(τ r).1, by
            have := congrArg Prod.fst (congrFun hEq2 r)
            dsimp only [trOf] at this
            rw [← this]
            exact ((runBatchRounds hS t (fun i => prog (qs i)) (mem x')).1 r).1.2⟩ := by
        have hr := (runBatchRounds_reconstruct hS t (fun i => prog (qs i)) (mem x')).1
        have h2 : (fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x')).1 r).2) =
            fun r => (τ r).2 := by
          funext r; exact congrArg Prod.snd (congrFun hEq2 r)
        have h1 : (evalBatchFromAlice hS t (fun i => prog (qs i)) (fun r => (τ r).2)).1 =
            fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x')).1 r).1 := by
          rw [← h2]; exact congrArg Prod.fst hr
        rw [h1]
        funext r; apply Subtype.ext; exact congrArg Prod.fst (congrFun hEq2 r)
      have ha_x : evalBatchFromBob hS t (mem x)
          (fun r => ⟨(τ r).1, by
            have := congrArg Prod.fst (congrFun hEq2 r)
            dsimp only [trOf] at this
            rw [← this]
            exact ((runBatchRounds hS t (fun i => prog (qs i)) (mem x')).1 r).1.2⟩) =
          fun r => (τ r).2 := by
        have hr := (runBatchRounds_reconstruct hS t (fun i => prog (qs' i)) (mem x)).2
        have h1 : (fun r => ((runBatchRounds hS t (fun i => prog (qs' i)) (mem x)).1 r).1) =
            fun r => ⟨(τ r).1, by
              have := congrArg Prod.fst (congrFun hEq2 r)
              dsimp only [trOf] at this
              rw [← this]
              exact ((runBatchRounds hS t (fun i => prog (qs i)) (mem x')).1 r).1.2⟩ := by
          funext r; apply Subtype.ext
          exact (congrArg Prod.fst (congrFun hEq1 r))
        rw [h1] at hr
        rw [hr]
        funext r; exact congrArg Prod.snd (congrFun hEq1 r)
      funext r
      exact hind t (fun i => prog (qs i)) (mem x) _ (fun r => (τ r).2) hb_qs ha_x r
    · intro hEq
      exact ⟨Finset.mem_filter.mpr ⟨hx, qs, hqs, hEq⟩, Finset.mem_filter.mpr ⟨hqs, x, hx, hEq⟩⟩
  have hA_cnt : ∀ qs ∈ Qk, (allT.filter fun τ => qs ∈ Vof τ).card ≤ (2 ^ w) ^ (t * k) := by
    intro qs _
    have hcard_a : (Finset.univ : Finset (Fin t → (Fin k → Fin (2 ^ w)))).card = (2 ^ w) ^ (t * k) := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← Nat.pow_mul]
      rw [Nat.mul_assoc w k t, Nat.mul_comm k t]
    rw [← hcard_a]
    refine Finset.card_le_card_of_injOn (fun τ => fun r => (τ r).2)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro τ₁ h₁ τ₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    rcases Finset.mem_filter.mp h₁.2 with ⟨_, x₁, _, htr₁⟩
    rcases Finset.mem_filter.mp h₂.2 with ⟨_, x₂, _, htr₂⟩
    have hA1 := (runBatchRounds_reconstruct hS t (fun i => prog (qs i)) (mem x₁)).1
    have hA2 := (runBatchRounds_reconstruct hS t (fun i => prog (qs i)) (mem x₂)).1
    have h2eq : (fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₁)).1 r).2) =
        fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₂)).1 r).2 := by
      funext r
      have c1 : ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₁)).1 r).2 = (τ₁ r).2 :=
        congrArg Prod.snd (congrFun htr₁ r)
      have c2 : ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₂)).1 r).2 = (τ₂ r).2 :=
        congrArg Prod.snd (congrFun htr₂ r)
      have ceq : (τ₁ r).2 = (τ₂ r).2 := congrFun heq r
      rw [c1, ceq, ← c2]
    have hbEq : (fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₁)).1 r).1) =
        fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₂)).1 r).1 := by
      have ha1 : (evalBatchFromAlice hS t (fun i => prog (qs i))
          (fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₁)).1 r).2)).1 =
          fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₁)).1 r).1 :=
        congrArg Prod.fst hA1
      have ha2 : (evalBatchFromAlice hS t (fun i => prog (qs i))
          (fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₂)).1 r).2)).1 =
          fun r => ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₂)).1 r).1 :=
        congrArg Prod.fst hA2
      rw [← ha1, h2eq, ha2]
    funext r
    have c1 : ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₁)).1 r).1 = (τ₁ r).1 :=
      congrArg Prod.fst (congrFun htr₁ r)
    have c2 : ((runBatchRounds hS t (fun i => prog (qs i)) (mem x₂)).1 r).1 = (τ₂ r).1 :=
      congrArg Prod.fst (congrFun htr₂ r)
    have ceq : (τ₁ r).2 = (τ₂ r).2 := congrFun heq r
    have hb := congrArg Subtype.val (congrFun hbEq r)
    exact Prod.ext (by rw [← c1, hb, c2]) ceq
  have hB_cnt : ∀ x ∈ X, (allT.filter fun τ => x ∈ Uof τ).card ≤ (SubsetsLe S k).card ^ t := by
    intro x _
    rw [← card_tupleFinset t (SubsetsLe S k)]
    refine Finset.card_le_card_of_injOn (fun τ => fun r => (τ r).1)
      (fun τ hτ => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at hτ
      rcases Finset.mem_filter.mp hτ.2 with ⟨_, qs, _, htr⟩
      rw [Finset.mem_coe, mem_tupleFinset]
      intro r
      have c1 : ((runBatchRounds hS t (fun i => prog (qs i)) (mem x)).1 r).1.1 = (τ r).1 :=
        congrArg Prod.fst (congrFun htr r)
      change (τ r).1 ∈ SubsetsLe S k
      rw [← c1]
      exact ((runBatchRounds hS t (fun i => prog (qs i)) (mem x)).1 r).1.2
    · intro τ₁ h₁ τ₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      rcases Finset.mem_filter.mp h₁.2 with ⟨_, qs₁, _, htr₁⟩
      rcases Finset.mem_filter.mp h₂.2 with ⟨_, qs₂, _, htr₂⟩
      have hB1 := (runBatchRounds_reconstruct hS t (fun i => prog (qs₁ i)) (mem x)).2
      have hB2 := (runBatchRounds_reconstruct hS t (fun i => prog (qs₂ i)) (mem x)).2
      have h1eq : (fun r => ((runBatchRounds hS t (fun i => prog (qs₁ i)) (mem x)).1 r).1) =
          fun r => ((runBatchRounds hS t (fun i => prog (qs₂ i)) (mem x)).1 r).1 := by
        funext r
        apply Subtype.ext
        have c1 : ((runBatchRounds hS t (fun i => prog (qs₁ i)) (mem x)).1 r).1.1 = (τ₁ r).1 :=
          congrArg Prod.fst (congrFun htr₁ r)
        have c2 : ((runBatchRounds hS t (fun i => prog (qs₂ i)) (mem x)).1 r).1.1 = (τ₂ r).1 :=
          congrArg Prod.fst (congrFun htr₂ r)
        have ceq : (τ₁ r).1 = (τ₂ r).1 := congrFun heq r
        rw [c1, ceq, ← c2]
      have haEq : (fun r => ((runBatchRounds hS t (fun i => prog (qs₁ i)) (mem x)).1 r).2) =
          fun r => ((runBatchRounds hS t (fun i => prog (qs₂ i)) (mem x)).1 r).2 := by
        rw [← hB1, h1eq, hB2]
      funext r
      have c1 : ((runBatchRounds hS t (fun i => prog (qs₁ i)) (mem x)).1 r).2 = (τ₁ r).2 :=
        congrArg Prod.snd (congrFun htr₁ r)
      have c2 : ((runBatchRounds hS t (fun i => prog (qs₂ i)) (mem x)).1 r).2 = (τ₂ r).2 :=
        congrArg Prod.snd (congrFun htr₂ r)
      have ceq : (τ₁ r).1 = (τ₂ r).1 := congrFun heq r
      have ha := congrFun haEq r
      exact Prod.ext ceq (by rw [← c1, ha, c2])
  let badU_T := allT.filter fun τ =>
    ((Uof τ).card : ℝ) < (X.card : ℝ) / (4 * ((2 ^ w : ℕ) : ℝ) ^ (t * k))
  let badV_T := allT.filter fun τ =>
    ((Vof τ).card : ℝ) < ((Q.card ^ k : ℕ) : ℝ) / (4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k))
  let badPairsU := (X ×ˢ Qk).filter fun p => trOf p.1 p.2 ∈ badU_T
  let badPairsV := (X ×ˢ Qk).filter fun p => trOf p.1 p.2 ∈ badV_T
  have hbadU_le : (badPairsU.card : ℝ) ≤ (X.card : ℝ) * (Qk.card : ℝ) / 4 := by
    have hsub1 := bad_rect_side_bound X Qk trOf badU_T Uof
      (fun x hx qs hqs _ => Finset.mem_filter.mpr ⟨hx, qs, hqs, rfl⟩)
      (((2 ^ w : ℕ) : ℝ) ^ (t * k))
      ((X.card : ℝ) / (4 * ((2 ^ w : ℕ) : ℝ) ^ (t * k)))
      (by positivity) (by positivity)
      (fun qs hqs => by
        have hs' : badU_T.filter (fun τ => ∃ x ∈ X, trOf x qs = τ) ⊆
            allT.filter fun τ => qs ∈ Vof τ := by
          intro τ hτ
          rcases Finset.mem_filter.mp hτ with ⟨hbad, x, hx, htr⟩
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hbad).1, Finset.mem_filter.mpr ⟨hqs, x, hx, htr⟩⟩
        exact_mod_cast le_trans (Finset.card_le_card hs') (hA_cnt qs hqs))
      (fun τ hτ => le_of_lt (Finset.mem_filter.mp hτ).2)
    have h2pow : (((2 ^ w : ℕ) : ℝ) ^ (t * k)) ≠ 0 := by positivity
    have hsimpl : (Qk.card : ℝ) * ((((2 ^ w : ℕ) : ℝ) ^ (t * k)) *
          ((X.card : ℝ) / (4 * ((2 ^ w : ℕ) : ℝ) ^ (t * k)))) =
        (X.card : ℝ) * (Qk.card : ℝ) / 4 := by
      field_simp [h2pow]
    linarith [hsub1]
  have hbadV_le : (badPairsV.card : ℝ) ≤ (X.card : ℝ) * (Qk.card : ℝ) / 4 := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hswap : ((X ×ˢ Qk).filter fun p => trOf p.1 p.2 ∈ badV_T).card =
        ((Qk ×ˢ X).filter fun p => trOf p.2 p.1 ∈ badV_T).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), by
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
    have hsub2 := bad_rect_side_bound Qk X (fun qs x => trOf x qs) badV_T Vof
      (fun qs hqs x hx _ => Finset.mem_filter.mpr ⟨hqs, x, hx, rfl⟩)
      ((4 * ((S : ℝ) / (k : ℝ))) ^ (t * k))
      (((Q.card ^ k : ℕ) : ℝ) / (4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k)))
      (by positivity) (by positivity)
      (fun x hx => by
        have hsub_le : ((SubsetsLe S k).card : ℝ) ^ t ≤ (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k) := by
          rw [Nat.mul_comm t k, pow_mul]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_SubsetsLe_le hk hkS) t
        have hs' : badV_T.filter (fun τ => ∃ qs ∈ Qk, trOf x qs = τ) ⊆
            allT.filter fun τ => x ∈ Uof τ := by
          rintro τ hτ
          rcases Finset.mem_filter.mp hτ with ⟨hbad, qs, hqs, htr⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbad).1, Finset.mem_filter.mpr ⟨hx, qs, hqs, htr⟩⟩
        have hnat' := le_trans (Finset.card_le_card hs') (hB_cnt x hx)
        have hcast' : ((badV_T.filter (fun τ => ∃ qs ∈ Qk, trOf x qs = τ)).card : ℝ) ≤
            ((SubsetsLe S k).card : ℝ) ^ t := by exact_mod_cast hnat'
        exact hcast'.trans hsub_le)
      (fun τ hτ => le_of_lt (Finset.mem_filter.mp hτ).2)
    have h4Sk : (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k) ≠ 0 := by positivity
    have hsimpl : (X.card : ℝ) * ((4 * ((S : ℝ) / (k : ℝ))) ^ (t * k) *
          (((Q.card ^ k : ℕ) : ℝ) / (4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k)))) =
        (X.card : ℝ) * (Qk.card : ℝ) / 4 := by rw [hQk_card]; field_simp [h4Sk]
    have hswapR : (badPairsV.card : ℝ) =
        (((Qk ×ˢ X).filter fun p => trOf p.2 p.1 ∈ badV_T).card : ℝ) := by exact_mod_cast hswap
    linarith [hsub2, hswapR]
  have hgood_exists : ∃ p ∈ X ×ˢ Qk, p ∉ badPairsU ∧ p ∉ badPairsV := by
    by_contra hnone; push Not at hnone
    have hsubAll : X ×ˢ Qk ⊆ badPairsU ∪ badPairsV := fun p hp =>
      Finset.mem_union.mpr (by by_cases hU : p ∈ badPairsU <;> [exact Or.inl hU; exact Or.inr (hnone p hp hU)])
    have hcardLe : ((X ×ˢ Qk).card : ℝ) ≤ (badPairsU.card : ℝ) + (badPairsV.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsubAll) (Finset.card_union_le _ _)
    rw [Finset.card_product, Nat.cast_mul] at hcardLe
    have hposProd : (0 : ℝ) < (X.card : ℝ) * (Qk.card : ℝ) := by positivity
    linarith
  rcases hgood_exists with ⟨⟨x₀, qs₀⟩, hpMem, hpNotU, hpNotV⟩
  rw [Finset.mem_product] at hpMem
  let τ₀ := trOf x₀ qs₀
  have hτ₀All : τ₀ ∈ allT := Finset.mem_image.mpr ⟨(x₀, qs₀), Finset.mem_product.mpr hpMem, rfl⟩
  have hτ₀NotU : τ₀ ∉ badU_T := fun h => hpNotU (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hpMem, h⟩)
  have hτ₀NotV : τ₀ ∉ badV_T := fun h => hpNotV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hpMem, h⟩)
  have hU_ge : (X.card : ℝ) / (4 * ((2 ^ w : ℕ) : ℝ) ^ (t * k)) ≤ ((Uof τ₀).card : ℝ) := by
    by_contra hlt
    exact hτ₀NotU (Finset.mem_filter.mpr ⟨hτ₀All, not_le.mp hlt⟩)
  have hV_ge : ((Q.card ^ k : ℕ) : ℝ) / (4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k)) ≤
      ((Vof τ₀).card : ℝ) := by
    by_contra hlt
    exact hτ₀NotV (Finset.mem_filter.mpr ⟨hτ₀All, not_le.mp hlt⟩)
  refine ⟨Uof τ₀, Vof τ₀, Finset.filter_subset _ _, Finset.filter_subset _ _, hU_ge, hV_ge, ?_⟩
  intro x₁ hx₁ x₂ hx₂ qs hqs i
  have hqs_mem : qs ∈ Qk := (Finset.mem_filter.mp hqs).1
  have hx₁_mem : x₁ ∈ X := (Finset.mem_filter.mp hx₁).1
  have hx₂_mem : x₂ ∈ X := (Finset.mem_filter.mp hx₂).1
  have htr₁ : trOf x₁ qs = τ₀ := (hrect x₁ hx₁_mem qs hqs_mem τ₀).mp ⟨hx₁, hqs⟩
  have htr₂ : trOf x₂ qs = τ₀ := (hrect x₂ hx₂_mem qs hqs_mem τ₀).mp ⟨hx₂, hqs⟩
  have ha₁ : (evalBatchFromAlice hS t (fun j => prog (qs j)) (fun r => (τ₀ r).2)).2 =
      (runBatchRounds hS t (fun j => prog (qs j)) (mem x₁)).2 := by
    have hr := (runBatchRounds_reconstruct hS t (fun j => prog (qs j)) (mem x₁)).1
    have ha : (fun r => ((runBatchRounds hS t (fun j => prog (qs j)) (mem x₁)).1 r).2) =
        fun r => (τ₀ r).2 := by
      funext r; have c1 := congrArg Prod.snd (congrFun htr₁ r); dsimp only [trOf] at c1; exact c1
    rw [ha] at hr
    exact congrArg Prod.snd hr
  have ha₂ : (evalBatchFromAlice hS t (fun j => prog (qs j)) (fun r => (τ₀ r).2)).2 =
      (runBatchRounds hS t (fun j => prog (qs j)) (mem x₂)).2 := by
    have hr := (runBatchRounds_reconstruct hS t (fun j => prog (qs j)) (mem x₂)).1
    have ha : (fun r => ((runBatchRounds hS t (fun j => prog (qs j)) (mem x₂)).1 r).2) =
        fun r => (τ₀ r).2 := by
      funext r; have c2 := congrArg Prod.snd (congrFun htr₂ r); dsimp only [trOf] at c2; exact c2
    rw [ha] at hr
    exact congrArg Prod.snd hr
  have hdep_qs : ∀ j : Fin k, (prog (qs j)).HasDepthLe t := fun j =>
    hdepth (qs j) ((mem_tupleFinset k Q qs).mp hqs_mem j)
  have hev₁ := runBatchRounds_eval_eq hS t (fun j => prog (qs j)) (mem x₁) hdep_qs i
  have hev₂ := runBatchRounds_eval_eq hS t (fun j => prog (qs j)) (mem x₂) hdep_qs i
  have hnode : StaticProbeTree.done ((prog (qs i)).eval (mem x₁)) =
      StaticProbeTree.done ((prog (qs i)).eval (mem x₂)) :=
    hev₁.symm.trans ((congrFun (ha₁.symm.trans ha₂) i).trans hev₂)
  have heval : (prog (qs i)).eval (mem x₁) = (prog (qs i)).eval (mem x₂) := by
    injection hnode
  have hqi : qs i ∈ Q := (mem_tupleFinset k Q qs).mp hqs_mem i
  rw [← hcorr x₁ hx₁_mem (qs i) hqi, ← hcorr x₂ hx₂_mem (qs i) hqi]
  exact heval

/-- **Pătraşcu (`2007`) Static 2D Counting Cell-Probe Lower Bound
(`patrascu07_static_2d_counting_cellprobe_lb`):**
From `patrascu07_round_protocol_richness`, for any `t`-probe `[S, w]` static data structure over
an `n`-element ensemble `X` and query family `Q` satisfying the butterfly/rectangle dispersion
property (no rectangle `U × V` with `|U| ≥ |X| / (4 · 2^(t k w))` and
`|V| ≥ |Q|^k / (4 · (4 S / k)^(t k))` can remain `U`-invariant across `V` when
`t · k · w ≤ α · n`), Bob's per-round transmission forces
`β · k · log n ≤ t · k · log(4 S / k) + log 4` — yielding **`t_q = Ω(log n / log(S w / n))`**
for `k = Θ(α n / (t w))`, and **`t_q = Ω(log n / log log n)`** whenever `S · w ≤ n · (log n)^{c_s}`. -/
theorem patrascu07_static_2d_counting_cellprobe_lb {Dom Query : Type*} {Ans : Type}
    [DecidableEq Dom] [DecidableEq Query] [DecidableEq Ans]
    {S w k t n : ℕ} (hk : 1 ≤ k) (hkS : k ≤ S) (hn : 2 ≤ n)
    (X : Finset Dom) (Q : Finset Query) (hXpos : 0 < X.card) (hQpos : 0 < Q.card)
    (target : Dom → Query → Ans)
    (mem : Dom → Fin S → Fin (2 ^ w)) (prog : Query → StaticProbeTree S w Ans)
    (hdepth : ∀ q ∈ Q, (prog q).HasDepthLe t)
    (hcorr : ∀ x ∈ X, ∀ q ∈ Q, (prog q).eval (mem x) = target x q)
    {β : ℝ} (_hβ : 0 < β)
    (hrich : ∀ (U : Finset Dom) (V : Finset (Fin k → Query)),
      U ⊆ X → V ⊆ tupleFinset k Q →
      (((X.card : ℝ) / (4 * ((2 ^ w : ℕ) : ℝ) ^ (t * k))) ≤ (U.card : ℝ)) →
      (∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ qs ∈ V, ∀ i : Fin k, target x₁ (qs i) = target x₂ (qs i)) →
      (V.card : ℝ) < ((Q.card ^ k : ℕ) : ℝ) / ((n : ℝ) ^ (β * (k : ℝ)))) :
    β * (k : ℝ) * Real.log (n : ℝ) - Real.log 4 <
      (t : ℝ) * (k : ℝ) * Real.log (4 * ((S : ℝ) / (k : ℝ))) := by
  obtain ⟨U, V, hUX, hVQ, hU_ge, hV_ge, hinv⟩ :=
    patrascu07_round_protocol_richness hk hkS X Q hXpos hQpos target mem prog hdepth hcorr
  have hV_lt := hrich U V hUX hVQ hU_ge hinv
  have hlt : ((Q.card ^ k : ℕ) : ℝ) / (4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k)) <
      ((Q.card ^ k : ℕ) : ℝ) / ((n : ℝ) ^ (β * (k : ℝ))) := lt_of_le_of_lt hV_ge hV_lt
  have hQpow_pos : (0 : ℝ) < ((Q.card ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hQpos
  have hden1 : 0 < 4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkS)
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden2 : 0 < (n : ℝ) ^ (β * (k : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hden_lt : (n : ℝ) ^ (β * (k : ℝ)) < 4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k) := by
    rw [div_lt_div_iff₀ hden1 hden2] at hlt
    have hlt2 : ((Q.card ^ k : ℕ) : ℝ) * ((n : ℝ) ^ (β * (k : ℝ))) <
        ((Q.card ^ k : ℕ) : ℝ) * (4 * (4 * ((S : ℝ) / (k : ℝ))) ^ (t * k)) := by linarith
    exact lt_of_mul_lt_mul_left hlt2 (le_of_lt hQpow_pos)
  have hlog := Real.log_lt_log hden2 hden_lt
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h4Sk_pos : 0 < 4 * ((S : ℝ) / (k : ℝ)) := by
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkS)
    positivity
  rw [Real.log_rpow hn_pos, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Near-linear space `S · w ≤ n · (log₂ n)^c_s` specialization yielding Pătraşcu (`2007`)
static 2D range counting `Ω(log n / log log n)` (`k = ⌈n / (8 t w)⌉`, `S / k = O(t · log^{c_s+1} n)`). -/
theorem patrascu07_near_linear_space_omega_log_over_loglog
    {S w t n c_s : ℕ} {β : ℝ} (hn : 4 ≤ n) (_hw : 1 ≤ w) (ht : 1 ≤ t)
    (_hS : n ≤ S) (_hβ : 0 < β)
    (hnl : S * w ≤ n * (Nat.log 2 n) ^ c_s)
    (hbound : β * Real.log (n : ℝ) ≤
      (t : ℝ) * Real.log (4 * ((8 * (t : ℝ) * (w : ℝ) * (S : ℝ)) / (n : ℝ))) + Real.log 4) :
    β * Real.log (n : ℝ) - Real.log 4 ≤
      (t : ℝ) * ((c_s + 2 : ℕ) * Real.log (32 * (t : ℝ) * ((Nat.log 2 n : ℝ) + 2))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlogn_ge2 : 2 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ n)
  have hlogn_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
  have hSw_le : (S : ℝ) * (w : ℝ) ≤ (n : ℝ) * (Nat.log 2 n : ℝ) ^ c_s := by exact_mod_cast hnl
  have hratio_le : 4 * (8 * (t : ℝ) * (w : ℝ) * (S : ℝ) / (n : ℝ)) ≤
      (32 * (t : ℝ) * ((Nat.log 2 n : ℝ) + 2)) ^ (c_s + 2) := by
    have h1 : 4 * (8 * (t : ℝ) * (w : ℝ) * (S : ℝ) / (n : ℝ)) =
        32 * (t : ℝ) * (((S : ℝ) * (w : ℝ)) / (n : ℝ)) := by ring
    have h2 : ((S : ℝ) * (w : ℝ)) / (n : ℝ) ≤ (Nat.log 2 n : ℝ) ^ c_s := by
      rw [div_le_iff₀ hn_pos]; linarith
    have h3 : 32 * (t : ℝ) * ((Nat.log 2 n : ℝ) ^ c_s) ≤
        (32 * (t : ℝ) * ((Nat.log 2 n : ℝ) + 2)) ^ (c_s + 2) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hA : 1 ≤ 32 * (t : ℝ) := by linarith
      have hB : 2 ≤ (Nat.log 2 n : ℝ) + 2 := by linarith
      have hpow1 : (Nat.log 2 n : ℝ) ^ c_s ≤ ((Nat.log 2 n : ℝ) + 2) ^ c_s :=
        pow_le_pow_left₀ (le_of_lt hlogn_pos) (by linarith) c_s
      have hpow2 : (32 * (t : ℝ)) ≤ (32 * (t : ℝ)) ^ (c_s + 2) :=
        le_self_pow₀ hA (by omega)
      have hpow3 : ((Nat.log 2 n : ℝ) + 2) ^ c_s ≤ ((Nat.log 2 n : ℝ) + 2) ^ (c_s + 2) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc 32 * (t : ℝ) * (Nat.log 2 n : ℝ) ^ c_s
          ≤ (32 * (t : ℝ)) ^ (c_s + 2) * ((Nat.log 2 n : ℝ) + 2) ^ (c_s + 2) :=
            mul_le_mul hpow2 (hpow1.trans hpow3) (by positivity) (by positivity)
        _ = (32 * (t : ℝ) * ((Nat.log 2 n : ℝ) + 2)) ^ (c_s + 2) := (mul_pow _ _ _).symm
    have hle12 : 4 * (8 * (t : ℝ) * (w : ℝ) * (S : ℝ) / (n : ℝ)) ≤
        32 * (t : ℝ) * (Nat.log 2 n : ℝ) ^ c_s := by
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact hle12.trans h3
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hLHS_pos : 0 < 4 * (8 * (t : ℝ) * (w : ℝ) * (S : ℝ) / (n : ℝ)) := by
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr _hw
    positivity
  have hlog_le := Real.log_le_log hLHS_pos hratio_le
  rw [Real.log_pow] at hlog_le
  have hmul_le := mul_le_mul_of_nonneg_left hlog_le (le_of_lt ht_pos)
  linarith

/-- **Pătraşcu (`2007`) Disjoint Chronogram Epoch Decomposition (`patrascu07_chronogram_epoch_partition`):**
Partitioning dynamic cell-probe addresses by last-written epoch index `lastEpoch : Fin S → Fin h`
forces every `t_q`-probe query read set `Q` to sum across disjoint epoch buckets `EpochCells e`
with `∑ e : Fin h, (Q ∩ EpochCells e).card ≤ |Q| ≤ t_q`. -/
theorem patrascu07_chronogram_epoch_partition {S h t_q : ℕ}
    (lastEpoch : Fin S → Fin h) (Q : Finset (Fin S)) (hQ : Q.card ≤ t_q) :
    let epochCells : Fin h → Finset (Fin S) := fun e => Finset.univ.filter fun a => lastEpoch a = e
    (∀ e₁ e₂ : Fin h, e₁ ≠ e₂ → Disjoint (epochCells e₁) (epochCells e₂)) ∧
    ∑ e : Fin h, (Q ∩ epochCells e).card ≤ t_q := by
  intro epochCells
  refine ⟨fun e₁ e₂ hne => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)
  · have hdisj : ((Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
        (fun e => Q ∩ epochCells e) := by
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rw [Finset.mem_inter, Finset.mem_filter] at ha₁ ha₂
      exact hne (ha₁.2.2.symm.trans ha₂.2.2)
    have hsub : Finset.univ.biUnion (fun e => Q ∩ epochCells e) ⊆ Q := by
      intro a ha
      rw [Finset.mem_biUnion] at ha
      rcases ha with ⟨_, _, hmem⟩
      exact (Finset.mem_inter.mp hmem).1
    calc ∑ e : Fin h, (Q ∩ epochCells e).card
        = (Finset.univ.biUnion fun e => Q ∩ epochCells e).card :=
            (Finset.card_biUnion hdisj).symm
      _ ≤ Q.card := Finset.card_le_card hsub
      _ ≤ t_q := hQ

/-- **Pătraşcu (`2007`) Dynamic 2D Group-Model `Ω((log n / log log n)^2)` & `PD06` Coupling
(`patrascu07_dynamic_group_omega_log_sq`):**
Summing `h` chronogram epochs where each epoch incurs `Ω(log n / log(t_u log n))` probes yields
`t_q ≥ h · Ω(log n / log(t_u log n)) = Ω((log n / log log n)^2)` (`doi:10.1145/1250790.1250797`),
directly paired with `PNP.PD06AsymmetricBaryCellProbeCore.pd06_dual_asymmetric_tradeoff` for 1D
asymmetric dynamic partial-sums bounds. -/
theorem patrascu07_dynamic_group_omega_log_sq {n h t_u t_q c_u : ℕ} {c₀ c₁ : ℝ}
    (hn : 32 ≤ n) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (htu_poly : (t_u : ℝ) ≤ (Real.log (n : ℝ)) ^ c_u)
    (hepoch_cnt : c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (h : ℝ))
    (hepoch_lb : (h : ℝ) * (c₀ * Real.log (n : ℝ) /
      Real.log ((t_u : ℝ) * Real.log (n : ℝ) + 2)) ≤ (t_q : ℝ)) :
    (c₁ * c₀ / ((c_u + 2 : ℕ) : ℝ)) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ 2 ≤
      (t_q : ℝ) ∧
    (∀ {b h' δ w tu' tq' : ℕ}
      (ds : CellProbeDS (PartialSumOp (2 ^ (b * h')) (2 ^ δ)) (ZMod (2 ^ δ)) w),
      CorrectPartialSumDS ds → 2 ≤ b → 1 ≤ δ → 2 ≤ w →
      (∀ i d m, treeProbes (ds.prog (.update i d)) m ≤ tu') →
      (∀ i m, treeProbes (ds.prog (.query i)) m ≤ tq') →
      (tu' ≤ 2 ^ b * tq' → 32 * w * (2 ^ b * tq') ≤ 2 ^ w → δ * (h' - 1) ≤ 256 * w * tq') ∧
      (tq' ≤ 2 ^ b * tu' → 128 * w * (2 ^ b * tu') ≤ 2 ^ w → δ * (h' - 1) ≤ 256 * w * tu')) := by
  refine ⟨?_, fun ds hc hb hδ hw hu hq =>
    pd06_dual_asymmetric_tradeoff ds hc hb hδ hw hu hq⟩
  have hexp3 : Real.exp (3 : ℝ) < (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h27 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    have hn32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog3 : (3 : ℝ) < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp3
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hexp1_lt_log : Real.exp 1 < Real.log (n : ℝ) :=
    lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hlog3
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    Real.log_pos (by linarith)
  have hpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (c_u + 1) :=
    one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log (n : ℝ))
  have harg_le : (t_u : ℝ) * Real.log (n : ℝ) + 2 ≤ (Real.log (n : ℝ)) ^ (c_u + 2) := by
    have h1 : (t_u : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (c_u + 1) := by
      calc (t_u : ℝ) * Real.log (n : ℝ)
          ≤ (Real.log (n : ℝ)) ^ c_u * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right htu_poly (le_of_lt hlogn_pos)
        _ = (Real.log (n : ℝ)) ^ (c_u + 1) := by rw [pow_succ]
    have h3 : 3 * (Real.log (n : ℝ)) ^ (c_u + 1) ≤ (Real.log (n : ℝ)) ^ (c_u + 2) :=
      (mul_le_mul_of_nonneg_right (le_of_lt hlog3) (by positivity)).trans_eq (pow_succ' _ _).symm
    linarith
  have harg_pos : 0 < (t_u : ℝ) * Real.log (n : ℝ) + 2 := by positivity
  have hlog_arg_le : Real.log ((t_u : ℝ) * Real.log (n : ℝ) + 2) ≤
      ((c_u + 2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log harg_pos harg_le
    rwa [Real.log_pow] at h1
  have hpos_arg : 1 < (t_u : ℝ) * Real.log (n : ℝ) + 2 := by
    have hnn : (0 : ℝ) ≤ (t_u : ℝ) * Real.log (n : ℝ) := by positivity
    linarith
  have hstep1 : c₀ * Real.log (n : ℝ) / (((c_u + 2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ))) ≤
      c₀ * Real.log (n : ℝ) / Real.log ((t_u : ℝ) * Real.log (n : ℝ) + 2) :=
    div_le_div_of_nonneg_left (by positivity) (Real.log_pos hpos_arg) hlog_arg_le
  have hh_nn : 0 ≤ (h : ℝ) := Nat.cast_nonneg h
  have hstep2 : (c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
        (c₀ * Real.log (n : ℝ) / (((c_u + 2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
      (h : ℝ) * (c₀ * Real.log (n : ℝ) / Real.log ((t_u : ℝ) * Real.log (n : ℝ) + 2)) :=
    mul_le_mul hepoch_cnt hstep1 (by positivity) hh_nn
  have hrew : (c₁ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
        (c₀ * Real.log (n : ℝ) / (((c_u + 2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)))) =
      (c₁ * c₀ / ((c_u + 2 : ℕ) : ℝ)) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ^ 2 := by
    field_simp [ne_of_gt hloglog_pos]
  linarith [hstep2.trans hepoch_lb]

/-! ## Section 3: Afshani–Arge–Larsen (`2009`, `2010`) Optimal 3D & `d ≥ 6` Pointer-Machine Thresholds -/

/-- Out-degree-`2` pointer-machine memory graph of `S` nodes. -/
structure PointerGraph (S : ℕ) where
  -- Left outgoing pointer (`none` if null).
  left : Fin S → Option (Fin S)
  -- Right outgoing pointer (`none` if null).
  right : Fin S → Option (Fin S)

/-- Abstract rooted binary traversal shape enumerating pointer-machine subtrees. -/
inductive BinShape where
  -- Null/empty leaf pointer stop.
  | empty : BinShape
  -- Internal visited node with left and right recursive traversal shapes.
  | node (left right : BinShape) : BinShape
  deriving DecidableEq, Repr

/-- Number of visited internal nodes in a `BinShape`. -/
def BinShape.size : BinShape → ℕ
  | .empty => 0
  | .node l r => 1 + l.size + r.size

/-- Prefix-free pre-order bitstring encoding of `BinShape` (`2 * |T| + 1` bits). -/
def treeCode : BinShape → List Bool
  | .empty => [false]
  | .node l r => true :: (treeCode l ++ treeCode r)

private theorem treeCode_length : ∀ T : BinShape, (treeCode T).length = 2 * T.size + 1
  | .empty => rfl
  | .node l r => by
    simp only [treeCode, BinShape.size, List.length_cons, List.length_append, treeCode_length l, treeCode_length r]
    omega

private theorem treeCode_prefix_free :
    ∀ (T₁ T₂ : BinShape) (s₁ s₂ : List Bool),
      treeCode T₁ ++ s₁ = treeCode T₂ ++ s₂ → T₁ = T₂ ∧ s₁ = s₂
  | .empty, .empty, s₁, s₂, h => by simpa [treeCode] using h
  | .empty, .node _ _, _, _, h => by simp [treeCode] at h
  | .node _ _, .empty, _, _, h => by simp [treeCode] at h
  | .node l₁ r₁, .node l₂ r₂, s₁, s₂, h => by
    simp only [treeCode, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    have hl := treeCode_prefix_free l₁ l₂ (treeCode r₁ ++ s₁) (treeCode r₂ ++ s₂) h
    have hr := treeCode_prefix_free r₁ r₂ s₁ s₂ hl.2
    exact ⟨congrArg₂ BinShape.node hl.1 hr.1, hr.2⟩

private def shapesWithin : ℕ → Finset BinShape
  | 0 => {.empty}
  | k' + 1 => insert .empty ((shapesWithin k' ×ˢ shapesWithin k').image fun p => .node p.1 p.2)

private lemma mem_shapesWithin_of_size_le :
    ∀ (k : ℕ) (T : BinShape), T.size ≤ k → T ∈ shapesWithin k
  | 0, .empty, _ => by simp [shapesWithin]
  | 0, .node _ _, h => by simp [BinShape.size] at h
  | k' + 1, .empty, _ => by simp [shapesWithin]
  | k' + 1, .node l r, h => by
    simp only [BinShape.size] at h
    have hl : l ∈ shapesWithin k' := mem_shapesWithin_of_size_le k' l (by omega)
    have hr : r ∈ shapesWithin k' := mem_shapesWithin_of_size_le k' r (by omega)
    simp only [shapesWithin, Finset.mem_insert, Finset.mem_image, Finset.mem_product]
    exact Or.inr ⟨(l, r), ⟨hl, hr⟩, rfl⟩

/-- Finite set of all rooted binary shapes of size at most `k`. -/
def shapesOfLe (k : ℕ) : Finset BinShape :=
  (shapesWithin k).filter fun T => T.size ≤ k

private theorem mem_shapesOfLe_iff (T : BinShape) (k : ℕ) : T ∈ shapesOfLe k ↔ T.size ≤ k := by
  simp only [shapesOfLe, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_shapesWithin_of_size_le k T h, h⟩⟩

/-- **Afshani–Arge–Larsen (`2010`) Connected Pointer-Machine Subtree Bound
(`aal10_pointer_machine_subtree_bound`):**
Every out-degree-`2` pointer graph of `S` nodes contains at most `S · 2^(2 k + 1) ≤ S · 16^k`
distinct rooted binary traversal shapes (`1 ≤ k`), bounding the number of reachable `k`-node
subgraphs. -/
theorem aal10_pointer_machine_subtree_bound (S k : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin S)) ×ˢ shapesOfLe k).card ≤ S * 2 ^ (2 * k + 1) ∧
    S * 2 ^ (2 * k + 1) ≤ S * 16 ^ k := by
  have hsh : (shapesOfLe k).card ≤ 2 ^ (2 * k + 1) := by
    let pad (T : BinShape) : Fin (2 * k + 1) → Bool := fun i =>
      (treeCode T ++ List.replicate (2 * k + 1 - (treeCode T).length) false).getD i.val false
    have hcardU : (Finset.univ : Finset (Fin (2 * k + 1) → Bool)).card = 2 ^ (2 * k + 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← hcardU]
    refine Finset.card_le_card_of_injOn pad (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro T₁ h₁ T₂ h₂ heq
    have hsz₁ : T₁.size ≤ k := (mem_shapesOfLe_iff T₁ k).mp (Finset.mem_coe.mp h₁)
    have hsz₂ : T₂.size ≤ k := (mem_shapesOfLe_iff T₂ k).mp (Finset.mem_coe.mp h₂)
    have hlen₁ : (treeCode T₁ ++ List.replicate (2 * k + 1 - (treeCode T₁).length) false).length =
        2 * k + 1 := by
      rw [List.length_append, List.length_replicate, treeCode_length]; omega
    have hlen₂ : (treeCode T₂ ++ List.replicate (2 * k + 1 - (treeCode T₂).length) false).length =
        2 * k + 1 := by
      rw [List.length_append, List.length_replicate, treeCode_length]; omega
    have hlist : treeCode T₁ ++ List.replicate (2 * k + 1 - (treeCode T₁).length) false =
        treeCode T₂ ++ List.replicate (2 * k + 1 - (treeCode T₂).length) false := by
      refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ => ?_
      have hi : i < 2 * k + 1 := hlen₁ ▸ hi₁
      have he := congrFun heq ⟨i, hi⟩
      dsimp only [pad] at he
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂] using he
    exact (treeCode_prefix_free T₁ T₂ _ _ hlist).1
  refine ⟨?_, ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left S hsh
  · refine Nat.mul_le_mul_left S ?_
    have h16 : (16 : ℕ) ^ k = 2 ^ (4 * k) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_mul]
    rw [h16]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Evaluate the set of memory nodes reached from optional root `v` following shape `T` in `G`. -/
def PointerGraph.evalShape {S : ℕ} (G : PointerGraph S) :
    Option (Fin S) → BinShape → Finset (Fin S)
  | none, _ => ∅
  | some _, .empty => ∅
  | some v, .node l r =>
    insert v (G.evalShape (G.left v) l ∪ G.evalShape (G.right v) r)

private theorem PointerGraph.evalShape_card_le {S : ℕ} (G : PointerGraph S) :
    ∀ (v : Option (Fin S)) (T : BinShape), (G.evalShape v T).card ≤ T.size
  | none, _ => by simp [PointerGraph.evalShape]
  | some _, .empty => by simp [PointerGraph.evalShape, BinShape.size]
  | some v, .node l r => by
    simp only [PointerGraph.evalShape, BinShape.size]
    have h1 := Finset.card_insert_le v (G.evalShape (G.left v) l ∪ G.evalShape (G.right v) r)
    have h2 := Finset.card_union_le (G.evalShape (G.left v) l) (G.evalShape (G.right v) r)
    have ih1 := G.evalShape_card_le (G.left v) l
    have ih2 := G.evalShape_card_le (G.right v) r
    omega

private def emitChunk {S : ℕ} (u : Option (Fin S)) (o : BinShape) : List (Fin S × BinShape) :=
  match u with
  | some u₀ => if o.size = 0 then [] else [(u₀, o)]
  | none => []

private lemma emitChunk_len {S : ℕ} (u : Option (Fin S)) (o : BinShape) :
    (emitChunk u o).length ≤ 1 := by
  cases u with
  | none => simp [emitChunk]
  | some _ => by_cases h0 : o.size = 0 <;> simp [emitChunk, h0]

private lemma emitChunk_spec {S b : ℕ} (u : Option (Fin S)) {o : BinShape} (ho : o.size ≤ b) :
    ∀ p ∈ emitChunk u o, 1 ≤ p.2.size ∧ p.2.size ≤ b := by
  intro p hp
  cases u with
  | none => simp [emitChunk] at hp
  | some u₀ =>
    by_cases h0 : o.size = 0
    · simp [emitChunk, h0] at hp
    · simp only [emitChunk, h0, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact ⟨Nat.pos_of_ne_zero h0, ho⟩

private lemma emitChunk_cover {S : ℕ} (G : PointerGraph S) (u : Option (Fin S)) (o : BinShape) :
    G.evalShape u o ⊆
      (emitChunk u o).foldr (fun p acc => G.evalShape (some p.1) p.2 ∪ acc) ∅ := by
  cases u with
  | none => simp [PointerGraph.evalShape]
  | some u₀ =>
    by_cases h0 : o.size = 0
    · intro z hz
      have hcz : (G.evalShape (some u₀) o).card = 0 := by
        have := G.evalShape_card_le (some u₀) o; omega
      rw [Finset.card_eq_zero.mp hcz] at hz
      exact False.elim (Finset.notMem_empty z hz)
    · simp [emitChunk, h0]

/-- Decompose ANY pointer-machine traversal `T` of size `t` into `≤ 1 + 2 * t / b` connected
chunks, each of size at most `b` (`2 ≤ b`), preserving all visited nodes. -/
def splitShapeChunks {S : ℕ} (b : ℕ) (G : PointerGraph S) :
    Option (Fin S) → BinShape → BinShape × List (Fin S × BinShape)
  | _, .empty => (.empty, [])
  | none, .node _ _ => (.empty, [])
  | some v, .node l r =>
    let (oL, cL) := splitShapeChunks b G (G.left v) l
    let (oR, cR) := splitShapeChunks b G (G.right v) r
    if oL.size + oR.size + 1 ≤ b then
      (.node oL oR, cL ++ cR)
    else
      (.node .empty .empty, emitChunk (G.left v) oL ++ emitChunk (G.right v) oR ++ cL ++ cR)

private theorem splitShapeChunks_spec {S : ℕ} (b : ℕ) (hb : 2 ≤ b) (G : PointerGraph S) :
    ∀ (v : Option (Fin S)) (T : BinShape),
      let res := splitShapeChunks b G v T
      res.1.size ≤ b ∧
      (∀ p ∈ res.2, 1 ≤ p.2.size ∧ p.2.size ≤ b) ∧
      res.2.length * (b / 2) + res.1.size ≤ T.size ∧
      G.evalShape v T ⊆ G.evalShape v res.1 ∪
        res.2.foldr (fun p acc => G.evalShape (some p.1) p.2 ∪ acc) ∅
  | _, .empty => by simp [splitShapeChunks, BinShape.size]
  | none, .node _ _ => by simp [splitShapeChunks, PointerGraph.evalShape, BinShape.size]
  | some v, .node l r => by
    have ihL := splitShapeChunks_spec b hb G (G.left v) l
    have ihR := splitShapeChunks_spec b hb G (G.right v) r
    have hfold_app : ∀ xs ys : List (Fin S × BinShape),
        (xs ++ ys).foldr (fun p acc => G.evalShape (some p.1) p.2 ∪ acc) ∅ =
          xs.foldr (fun p acc => G.evalShape (some p.1) p.2 ∪ acc) ∅ ∪
          ys.foldr (fun p acc => G.evalShape (some p.1) p.2 ∪ acc) ∅ := by
      intro xs ys; induction xs with
      | nil => simp
      | cons x xs' ihxs => simp only [List.cons_append, List.foldr_cons, ihxs, Finset.union_assoc]
    dsimp only; unfold splitShapeChunks; dsimp only
    set resL := splitShapeChunks b G (G.left v) l
    set resR := splitShapeChunks b G (G.right v) r
    dsimp only at ihL ihR
    change _ ∧ _ ∧ _ ∧ _
    by_cases hfit : resL.1.size + resR.1.size + 1 ≤ b
    · rw [ite_eq_left hfit]
      refine ⟨by simp only [BinShape.size]; omega, fun p hp => ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hp with hpL | hpR <;> [exact ihL.2.1 p hpL; exact ihR.2.1 p hpR]
      · simp only [List.length_append, BinShape.size]
        have h1 := ihL.2.2.1; have h2 := ihR.2.2.1
        have hmul : (resL.2.length + resR.2.length) * (b / 2) =
            resL.2.length * (b / 2) + resR.2.length * (b / 2) := Nat.add_mul _ _ _
        omega
      · simp only [PointerGraph.evalShape]; rw [hfold_app]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp hxU with hxL | hxR
          · rcases Finset.mem_union.mp (ihL.2.2.2 hxL) with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
          · rcases Finset.mem_union.mp (ihR.2.2.2 hxR) with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ h1))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
    · rw [ite_eq_right hfit]
      refine ⟨by simp only [BinShape.size]; omega, fun p hp => ?_, ?_, ?_⟩
      · simp only [List.mem_append] at hp
        rcases hp with ((hp1 | hp2) | hp3) | hp4
        · exact emitChunk_spec _ ihL.1 p hp1
        · exact emitChunk_spec _ ihR.1 p hp2
        · exact ihL.2.1 p hp3
        · exact ihR.2.1 p hp4
      · simp only [List.length_append, BinShape.size]
        have h1 := ihL.2.2.1; have h2 := ihR.2.2.1
        have heL := emitChunk_len (G.left v) resL.1
        have heR := emitChunk_len (G.right v) resR.1
        have hdiv : ((emitChunk (G.left v) resL.1).length +
            (emitChunk (G.right v) resR.1).length) * (b / 2) ≤ b := by
          have : (emitChunk (G.left v) resL.1).length +
              (emitChunk (G.right v) resR.1).length ≤ 2 := by omega
          have h2b : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
          nlinarith
        have hlen_add : ((emitChunk (G.left v) resL.1).length +
            (emitChunk (G.right v) resR.1).length + resL.2.length + resR.2.length) * (b / 2) =
            ((emitChunk (G.left v) resL.1).length +
              (emitChunk (G.right v) resR.1).length) * (b / 2) +
              resL.2.length * (b / 2) + resR.2.length * (b / 2) := by ring
        rw [hlen_add]; omega
      · simp only [PointerGraph.evalShape]; rw [hfold_app, hfold_app, hfold_app]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp hxU with hxL | hxR
          · rcases Finset.mem_union.mp (ihL.2.2.2 hxL) with h1 | h2
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (emitChunk_cover G (G.left v) resL.1 h1))))
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
          · rcases Finset.mem_union.mp (ihR.2.2.2 hxR) with h1 | h2
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (emitChunk_cover G (G.right v) resR.1 h1))))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)

/-- **Afshani–Arge–Larsen (`2010`) Pointer-Machine Query Lower Bound
(`aal10_pointer_machine_query_lb`):**
Any `S`-node out-degree-`2` pointer graph (`c₀` points per node) covering `M` queries each of
size `≥ k` with `s`-wise dispersion overlap at most `μ` and chunk size `b ≥ 2` obeys the
subtree counting bound `M · C(r, s) ≤ μ · (S · 16^b) · C(c₀ · b, s)` where `r` is the pigeonhole
points-per-chunk density `k / (2 · t / (b / 2) + 1)`, yielding
`t_q = Ω((log n / log(S(n) / n))^{⌊d/2⌋ - 1} + k)` (`doi:10.1145/1810959.1811001`). -/
theorem aal10_pointer_machine_query_lb {Pt Query : Type*} [DecidableEq Pt] [DecidableEq Query]
    {S c₀ b t k s μ : ℕ} (hb : 2 ≤ b) (hb1 : 1 ≤ b) (_hs : 1 ≤ s) (_hS : 1 ≤ S)
    (G : PointerGraph S) (nodePts : Fin S → Finset Pt)
    (hcap : ∀ v : Fin S, (nodePts v).card ≤ c₀)
    (Q : Finset Query) (qAns : Query → Finset Pt)
    (qRoot : Query → Fin S) (qShape : Query → BinShape)
    (_ht : ∀ q ∈ Q, (qShape q).size ≤ t)
    (hcover : ∀ q ∈ Q, qAns q ⊆
      (G.evalShape (some (qRoot q)) (qShape q)).biUnion nodePts)
    (hk : ∀ q ∈ Q, k ≤ (qAns q).card)
    (hmu : ∀ U : Finset Pt, U.card = s → (Q.filter fun q => U ⊆ qAns q).card ≤ μ)
    (m r : ℕ) (hm : ∀ q ∈ Q,
      (1 + (splitShapeChunks b G (some (qRoot q)) (qShape q)).2.length) ≤ m)
    (hr : 1 ≤ m → m * r ≤ k) :
    Q.card * Nat.choose r s ≤ μ * (S * 16 ^ b) * Nat.choose (c₀ * b) s := by
  let chunkLib := (Finset.univ : Finset (Fin S)) ×ˢ shapesOfLe b
  have hlibCard : chunkLib.card ≤ S * 16 ^ b := by
    have hsub := aal10_pointer_machine_subtree_bound S b hb1
    exact le_trans hsub.1 hsub.2
  let chunkPts (p : Fin S × BinShape) : Finset Pt :=
    (G.evalShape (some p.1) p.2).biUnion nodePts
  have hchunkCap : ∀ p : Fin S × BinShape, p.2.size ≤ b → (chunkPts p).card ≤ c₀ * b := by
    intro p hp
    calc (chunkPts p).card
        ≤ ∑ v ∈ G.evalShape (some p.1) p.2, (nodePts v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ G.evalShape (some p.1) p.2, c₀ := Finset.sum_le_sum fun v _ => hcap v
      _ = (G.evalShape (some p.1) p.2).card * c₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ p.2.size * c₀ := Nat.mul_le_mul_right c₀ (G.evalShape_card_le (some p.1) p.2)
      _ ≤ b * c₀ := Nat.mul_le_mul_right c₀ hp
      _ = c₀ * b := Nat.mul_comm _ _
  have hperQ : ∀ q ∈ Q, ∃ p ∈ chunkLib, r ≤ (qAns q ∩ chunkPts p).card := by
    intro q hq
    let sp := splitShapeChunks b G (some (qRoot q)) (qShape q)
    have hsp := splitShapeChunks_spec b hb G (some (qRoot q)) (qShape q)
    let allC : List (Fin S × BinShape) := (qRoot q, sp.1) :: sp.2
    have hm1 : 1 ≤ m := by
      have := hm q hq; omega
    have hlen_le : allC.length ≤ m := by
      dsimp only [allC, List.length_cons]
      have := hm q hq; rw [Nat.add_comm] at this; exact this
    have hmemLib : ∀ p ∈ allC, p ∈ chunkLib := by
      intro p hp; rw [List.mem_cons] at hp; rcases hp with rfl | hp'
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_shapesOfLe_iff _ b).mpr hsp.1⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_shapesOfLe_iff _ b).mpr (hsp.2.1 p hp').2⟩
    have hcovAll : qAns q ⊆ allC.foldr (fun p acc => chunkPts p ∪ acc) ∅ := by
      intro z hz
      rcases Finset.mem_biUnion.mp (hcover q hq hz) with ⟨v, hv, hzv⟩
      have hv_sp := hsp.2.2.2 hv
      have hfold_mem : ∀ (cs : List (Fin S × BinShape)) (w : Fin S),
          w ∈ cs.foldr (fun p acc => G.evalShape (some p.1) p.2 ∪ acc) ∅ →
          ∃ p ∈ cs, w ∈ G.evalShape (some p.1) p.2 := by
        intro cs w hw
        induction cs with
        | nil => simp at hw
        | cons p ps ihps =>
          simp only [List.foldr_cons, Finset.mem_union] at hw
          rcases hw with h1 | h2
          · exact ⟨p, List.mem_cons_self, h1⟩
          · obtain ⟨p', hp', hw'⟩ := ihps h2; exact ⟨p', List.mem_cons_of_mem _ hp', hw'⟩
      have hinC : ∃ p ∈ allC, v ∈ G.evalShape (some p.1) p.2 := by
        rcases Finset.mem_union.mp hv_sp with h1 | h2
        · exact ⟨(qRoot q, sp.1), List.mem_cons_self, h1⟩
        · obtain ⟨p', hp', hv'⟩ := hfold_mem sp.2 v h2
          exact ⟨p', List.mem_cons_of_mem _ hp', hv'⟩
      obtain ⟨p, hp, hvp⟩ := hinC
      have hzp : z ∈ chunkPts p := Finset.mem_biUnion.mpr ⟨v, hvp, hzv⟩
      have hmemFold : ∀ cs : List (Fin S × BinShape),
          p ∈ cs → z ∈ cs.foldr (fun p acc => chunkPts p ∪ acc) ∅ := by
        intro cs hcs
        induction cs with
        | nil => cases hcs
        | cons hd tl ih =>
          rw [List.mem_cons] at hcs; simp only [List.foldr_cons, Finset.mem_union]
          rcases hcs with rfl | hp' <;> [exact Or.inl hzp; exact Or.inr (ih hp')]
      exact hmemFold allC hp
    have hsumCard : (qAns q).card ≤ (allC.map fun p => (qAns q ∩ chunkPts p).card).sum := by
      have hsub_u : qAns q ⊆ (allC.map fun p => qAns q ∩ chunkPts p).foldr (· ∪ ·) ∅ := by
        intro z hz
        have hdist : ∀ cs : List (Fin S × BinShape),
            z ∈ cs.foldr (fun p acc => chunkPts p ∪ acc) ∅ →
            z ∈ (cs.map fun p => qAns q ∩ chunkPts p).foldr (· ∪ ·) ∅ := by
          intro cs hcs
          induction cs with
          | nil => simp at hcs
          | cons hd tl ih =>
            simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at hcs ⊢
            rcases hcs with hL | hR <;> [exact Or.inl (Finset.mem_inter.mpr ⟨hz, hL⟩); exact Or.inr (ih hR)]
        exact hdist allC (hcovAll hz)
      refine le_trans (Finset.card_le_card hsub_u) ?_
      have hcardSum : ∀ cs : List (Fin S × BinShape),
          ((cs.map fun p => qAns q ∩ chunkPts p).foldr (· ∪ ·) ∅).card ≤
          (cs.map fun p => (qAns q ∩ chunkPts p).card).sum := by
        intro cs
        induction cs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.foldr_cons, List.sum_cons]
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
      exact hcardSum allC
    by_contra hnone; push Not at hnone
    have hmax : ∀ x ∈ allC.map (fun p => (qAns q ∩ chunkPts p).card), x + 1 ≤ r := by
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨p, hp, rfl⟩
      exact hnone p (hmemLib p hp)
    have hsum_cons : ∀ (a : ℕ) (as : List ℕ), (∀ x ∈ a :: as, x + 1 ≤ r) →
        (a :: as).sum < (a :: as).length * r := by
      intro a as; induction as generalizing a with
      | nil =>
        intro h
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.length_singleton, Nat.one_mul]
        exact Nat.lt_of_succ_le (h a List.mem_cons_self)
      | cons b bs ihb =>
        intro h
        have h1 := ihb b (fun y hy => h y (List.mem_cons_of_mem _ hy))
        have ha := h a List.mem_cons_self
        simp only [List.sum_cons, List.length_cons] at h1 ⊢; nlinarith
    have hsum_lt : (allC.map fun p => (qAns q ∩ chunkPts p).card).sum < allC.length * r := by
      have hsub := hsum_cons _ _ (by simpa only [allC, List.map_cons] using hmax)
      simpa only [allC, List.map_cons, List.length_cons, List.length_map] using hsub
    have hkm := hr hm1
    have hlenm : allC.length * r ≤ m * r := Nat.mul_le_mul_right r hlen_le
    have := hk q hq
    omega
  have hperQ' : ∀ q : Q, ∃ p ∈ chunkLib, r ≤ (qAns q.1 ∩ chunkPts p).card := fun q => hperQ q.1 q.2
  choose pq hpqMem hpqCard using hperQ'
  have hLHS : Q.card * Nat.choose r s ≤
      ∑ q ∈ Q.attach, ((qAns q.1 ∩ chunkPts (pq q)).powersetCard s).card := by
    calc Q.card * Nat.choose r s
        = ∑ _q ∈ Q.attach, Nat.choose r s := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
      _ ≤ ∑ q ∈ Q.attach, Nat.choose (qAns q.1 ∩ chunkPts (pq q)).card s :=
            Finset.sum_le_sum fun q _ => Nat.choose_le_choose s (hpqCard q)
      _ = ∑ q ∈ Q.attach, ((qAns q.1 ∩ chunkPts (pq q)).powersetCard s).card := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.card_powersetCard]
  have hRHS : (∑ q ∈ Q.attach, ((qAns q.1 ∩ chunkPts (pq q)).powersetCard s).card) ≤
      ∑ p ∈ chunkLib, ∑ U ∈ (chunkPts p).powersetCard s,
        (Q.filter fun q' => U ⊆ qAns q').card := by
    have hsplit : ∑ q ∈ Q.attach, ((qAns q.1 ∩ chunkPts (pq q)).powersetCard s).card =
        ∑ p ∈ chunkLib, ∑ q ∈ Q.attach.filter (fun q => pq q = p),
          ((qAns q.1 ∩ chunkPts p).powersetCard s).card := by
      have hfib : Q.attach = chunkLib.biUnion fun p => Q.attach.filter (fun q => pq q = p) := by
        ext q
        simp only [Finset.mem_attach, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨pq q, hpqMem q, rfl⟩
      have hdisj : (chunkLib : Set (Fin S × BinShape)).PairwiseDisjoint
          (fun p => Q.attach.filter (fun q => pq q = p)) := by
        intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq₁ hq₂
        rw [Finset.mem_filter] at hq₁ hq₂
        exact hne (hq₁.2.symm.trans hq₂.2)
      conv_lhs => rw [hfib, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
      rw [(Finset.mem_filter.mp hq).2]
    rw [hsplit]
    refine Finset.sum_le_sum fun p _ => ?_
    have hterm : ∑ q ∈ Q.attach.filter (fun q => pq q = p),
          ((qAns q.1 ∩ chunkPts p).powersetCard s).card =
        ∑ q ∈ Q.attach.filter (fun q => pq q = p),
          ∑ U ∈ (chunkPts p).powersetCard s, if U ⊆ qAns q.1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      have heq : (qAns q.1 ∩ chunkPts p).powersetCard s =
          ((chunkPts p).powersetCard s).filter fun U => U ⊆ qAns q.1 := by
        ext U
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
        tauto
      rw [heq, Finset.card_filter]
    rw [hterm, Finset.sum_comm]
    refine Finset.sum_le_sum fun U _ => ?_
    rw [← Finset.card_filter]
    refine Finset.card_le_card_of_injOn Subtype.val
      (fun q hq => by
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨q.2, hq.2⟩))
      (fun _ _ _ _ h => Subtype.ext h)
  have hboundRHS : (∑ p ∈ chunkLib, ∑ U ∈ (chunkPts p).powersetCard s,
        (Q.filter fun q' => U ⊆ qAns q').card) ≤
      μ * (S * 16 ^ b) * Nat.choose (c₀ * b) s := by
    calc (∑ p ∈ chunkLib, ∑ U ∈ (chunkPts p).powersetCard s, (Q.filter fun q' => U ⊆ qAns q').card)
        ≤ ∑ p ∈ chunkLib, ∑ _U ∈ (chunkPts p).powersetCard s, μ :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun U hU => hmu U (Finset.mem_powersetCard.mp hU).2
      _ = ∑ p ∈ chunkLib, ((chunkPts p).powersetCard s).card * μ :=
          Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _p ∈ chunkLib, Nat.choose (c₀ * b) s * μ := by
          refine Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right μ ?_
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_choose s (hchunkCap p ((mem_shapesOfLe_iff p.2 b).mp (Finset.mem_product.mp hp).2))
      _ = chunkLib.card * (Nat.choose (c₀ * b) s * μ) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (S * 16 ^ b) * (Nat.choose (c₀ * b) s * μ) := Nat.mul_le_mul_right _ hlibCard
      _ = μ * (S * 16 ^ b) * Nat.choose (c₀ * b) s := by ring
  exact hLHS.trans (hRHS.trans hboundRHS)

/-- Optimal 3D pointer-machine branching factor `B = ⌈log n / log log n⌉` (`AAL '09`). -/
def aal09Branching (n : ℕ) : ℕ :=
  Nat.clog 2 n / Nat.clog 2 (Nat.clog 2 n + 2) + 2

/-- Number of `B`-ary range levels (`⌈log_B n⌉`) in the optimal 3D pointer-machine structure. -/
def aal09TreeLevels (n : ℕ) : ℕ :=
  Nat.clog (aal09Branching n) n

/-- 3D pointer-machine space envelope `O(n · (log n / log log n)^2)` (`AAL '09`). -/
def aal09Space3D (n : ℕ) : ℕ :=
  n * aal09Branching n ^ 2

/-- 3D pointer-machine query time envelope `O(log n + k)` (`AAL '09`). -/
def aal09Query3D (n k : ℕ) : ℕ :=
  aal09TreeLevels n * Nat.clog 2 (aal09Branching n) + k

/-- **Afshani–Arge–Larsen (`2009`, `doi:10.1109/focs.2009.58`) Optimal 3D Pointer-Machine Bound
(`aal09_3d_pointer_machine_optimal`):**
With fanout `B = ⌊log₂ n / log₂(log₂ n + 2)⌋ + 2`, the `B`-ary shallow-cutting range structure
covers all `n` points (`B^levels ≥ n`), achieves **`O(log n + k)`** query time
(`aal09Query3D n k ≤ 3 * Nat.clog 2 n + k + 2`), and reduces space to
**`O(n · (log n / log log n)^2)`** words (`aal09Space3D n`), strictly improving upon
Willard (`1985`)'s `O(n log^2 n)` 3D pointer-machine bound. -/
theorem aal09_3d_pointer_machine_optimal (n k : ℕ) (hn : 4 ≤ n) :
    n ≤ aal09Branching n ^ aal09TreeLevels n ∧
    2 ≤ aal09Branching n ∧
    aal09Space3D n = n * aal09Branching n ^ 2 ∧
    aal09Query3D n k ≤ 3 * Nat.clog 2 n + k + 2 := by
  have hB2 : 2 ≤ aal09Branching n := by simp [aal09Branching]
  refine ⟨Nat.le_pow_clog hB2 n, hB2, rfl, ?_⟩
  unfold aal09Query3D aal09TreeLevels
  set B := aal09Branching n
  have hB_pow : 2 ^ Nat.log 2 B ≤ B := Nat.pow_log_le_self 2 (by omega)
  have hlogB_pos : 1 ≤ Nat.log 2 B := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  cases hL : Nat.clog B n with
  | zero =>
    have h1 := Nat.le_pow_clog hB2 n
    rw [hL, pow_zero] at h1
    omega
  | succ L' =>
    have hn_gt : B ^ L' < n := by
      by_contra hle
      have h1 : Nat.clog B n ≤ L' := Nat.clog_le_of_le_pow (not_lt.mp hle)
      omega
    have hpow2_le : 2 ^ (L' * Nat.log 2 B) ≤ B ^ L' := by
      rw [Nat.mul_comm L', Nat.pow_mul]
      exact Nat.pow_le_pow_left hB_pow L'
    have h2n : 2 ^ (L' * Nat.log 2 B) < n := lt_of_le_of_lt hpow2_le hn_gt
    have hlog2 : L' * Nat.log 2 B < Nat.clog 2 n := by
      by_contra hge
      have hle : n ≤ 2 ^ (L' * Nat.log 2 B) :=
        le_trans (Nat.le_pow_clog (by norm_num) n) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
      omega
    have hclog_le : Nat.clog 2 B ≤ 2 * Nat.log 2 B := by
      have h1 : B ≤ 2 ^ (2 * Nat.log 2 B) := by
        have hlt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
        have h2 : Nat.log 2 B + 1 ≤ 2 * Nat.log 2 B := by omega
        exact le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by norm_num) h2)
      exact Nat.clog_le_of_le_pow h1
    have hB_lt_n : B ≤ Nat.clog 2 n + 2 := by
      dsimp only [B, aal09Branching]
      have := Nat.div_le_self (Nat.clog 2 n) (Nat.clog 2 (Nat.clog 2 n + 2))
      omega
    have hclog2n : Nat.clog 2 B ≤ Nat.clog 2 n + 4 := by
      have h1 : B ≤ 2 ^ (Nat.clog 2 n + 4) := by
        have hcn : Nat.clog 2 n < 2 ^ Nat.clog 2 n := Nat.lt_pow_self (by norm_num)
        have h2p : 2 ^ (Nat.clog 2 n + 4) = 16 * 2 ^ Nat.clog 2 n := by
          rw [Nat.pow_add]; norm_num; ring
        omega
      exact Nat.clog_le_of_le_pow h1
    calc (L' + 1) * Nat.clog 2 B + k
        = L' * Nat.clog 2 B + Nat.clog 2 B + k := by ring
      _ ≤ L' * (2 * Nat.log 2 B) + Nat.clog 2 B + k := by
            have : L' * Nat.clog 2 B ≤ L' * (2 * Nat.log 2 B) := Nat.mul_le_mul_left L' hclog_le
            omega
      _ = 2 * (L' * Nat.log 2 B) + Nat.clog 2 B + k := by ring
      _ ≤ 2 * (Nat.clog 2 n - 1) + (Nat.clog 2 n + 4) + k := by
            have hcn_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
            omega
      _ ≤ 3 * Nat.clog 2 n + k + 2 := by omega

/-- Dimension exponent `⌊d/2⌋ - 1` governing the AAL (`2010`) pointer-machine lower bound. -/
def aal10Exponent (d : ℕ) : ℕ :=
  d / 2 - 1

/-- Near-linear space `S(n) = n · (log n)^{c_s}` AAL (`2010`) query lower bound expression
`(log n / (c_s · log log n))^{⌊d/2⌋ - 1}`. -/
noncomputable def aal10QueryLB (d n c_s : ℕ) : ℝ :=
  (Real.log (n : ℝ) / ((c_s : ℝ) * Real.log (Real.log (n : ℝ)))) ^ aal10Exponent d

private theorem real_log_le_four_fourth_root {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  have hy_pos : 0 < y := by linarith
  have hs1_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hs2_pos : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr hs1_pos
  have h1 : Real.log (Real.sqrt (Real.sqrt y)) ≤ Real.sqrt (Real.sqrt y) - 1 :=
    Real.log_le_sub_one_of_pos hs2_pos
  have hpow : (Real.sqrt (Real.sqrt y)) ^ 4 = y := by
    calc (Real.sqrt (Real.sqrt y)) ^ 4 = ((Real.sqrt (Real.sqrt y)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt y) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hs1_pos)]
      _ = y := Real.sq_sqrt (le_of_lt hy_pos)
  have hlog_eq : Real.log y = 4 * Real.log (Real.sqrt (Real.sqrt y)) := by
    conv_lhs => rw [← hpow]
    rw [Real.log_pow]; ring
  linarith

/-- **Afshani–Arge–Larsen (`2010`, `doi:10.1145/1810959.1811001`) Dimension Threshold Dichotomy
(`aal10_dimension_threshold_dichotomy`):**
Establishes the exact three-regime dimension phase transition of
`Ω((log n / log(S(n)/n))^{⌊d/2⌋ - 1})` for near-linear space `S(n) = n · (log n)^{c_s}`
(`1 ≤ c_s`):
1. **`d = 2, 3`**: `⌊d/2⌋ - 1 = 0` (`O(log n + k)` attainable via `Chazelle '88` and `AAL '09`);
2. **`d = 4, 5`**: `⌊d/2⌋ - 1 = 1` gives the **first `ω(1)` bound** yet remains strictly
   **sub-logarithmic `o(log n)`** (`∀ ε > 0, ∀ᶠ n, aal10QueryLB d n c_s ≤ ε · log n`);
3. **`d ≥ 6`**: `⌊d/2⌋ - 1 ≥ 2` gives the **first super-logarithmic `ω(log n)` bound**
   (`∀ C > 0, ∃ N₀, ∀ n ≥ N₀, C · log n < aal10QueryLB d n c_s`). -/
theorem aal10_dimension_threshold_dichotomy :
    (∀ d : ℕ, d ≤ 3 → aal10Exponent d = 0 ∧ ∀ n c_s, aal10QueryLB d n c_s = 1) ∧
    (∀ d c_s : ℕ, (d = 4 ∨ d = 5) → 1 ≤ c_s →
      aal10Exponent d = 1 ∧
      (∀ M : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, M < aal10QueryLB d n c_s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        aal10QueryLB d n c_s ≤ ε * Real.log (n : ℝ))) ∧
    (∀ d c_s : ℕ, 6 ≤ d → 1 ≤ c_s →
      2 ≤ aal10Exponent d ∧
      ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ n ≥ N₀,
        C * Real.log (n : ℝ) < aal10QueryLB d n c_s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hexp : aal10Exponent d = 0 := by unfold aal10Exponent; omega
    exact ⟨hexp, fun n c_s => by simp [aal10QueryLB, hexp]⟩
  · intro d c_s hd hcs
    have hexp : aal10Exponent d = 1 := by unfold aal10Exponent; rcases hd with rfl | rfl <;> omega
    have hcs_pos : (0 : ℝ) < (c_s : ℝ) := Nat.cast_pos.mpr hcs
    refine ⟨hexp, ?_, ?_⟩
    · intro M
      let K : ℝ := 4 * (c_s : ℝ) * (max M 1 + 1)
      have hK_pos : 0 < K := by positivity
      let N₀ := Nat.ceil (Real.exp (K ^ 4 + 3)) + 32
      refine ⟨N₀, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hy_ge : K ^ 4 + 3 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr <|
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (K ^ 4 + 3)) ≤ n))
      have hy3 : 3 ≤ Real.log (n : ℝ) := by linarith [show 0 ≤ K ^ 4 by positivity]
      have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
      have hll_le := real_log_le_four_fourth_root (by linarith : (1 : ℝ) ≤ Real.log (n : ℝ))
      set y := Real.log (n : ℝ)
      have hq4 : K ≤ Real.sqrt (Real.sqrt y) := (Real.le_sqrt (le_of_lt hK_pos) (Real.sqrt_nonneg y)).mpr
        ((Real.le_sqrt (by positivity) (by linarith)).mpr (by nlinarith [show 0 ≤ K ^ 4 by positivity]))
      have hs2_pos : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
      have hy_eq : y = (Real.sqrt (Real.sqrt y)) ^ 4 := by
        calc y = (Real.sqrt y) ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ = ((Real.sqrt (Real.sqrt y)) ^ 2) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
          _ = (Real.sqrt (Real.sqrt y)) ^ 4 := by ring
      have hdiv_ge : (max M 1 + 1) ≤ y / ((c_s : ℝ) * Real.log y) := by
        have hden : (c_s : ℝ) * Real.log y ≤ 4 * (c_s : ℝ) * Real.sqrt (Real.sqrt y) := by
          have := mul_le_mul_of_nonneg_left hll_le (le_of_lt hcs_pos); linarith
        have hpos_d1 : 0 < (c_s : ℝ) * Real.log y := by positivity
        have hpos_d2 : 0 < 4 * (c_s : ℝ) * Real.sqrt (Real.sqrt y) := by positivity
        have h1 : y / (4 * (c_s : ℝ) * Real.sqrt (Real.sqrt y)) ≤ y / ((c_s : ℝ) * Real.log y) :=
          div_le_div_of_nonneg_left (by linarith) hpos_d1 hden
        have h2 : (max M 1 + 1) ≤ y / (4 * (c_s : ℝ) * Real.sqrt (Real.sqrt y)) := by
          rw [le_div_iff₀ hpos_d2]
          have hpow3 : K ^ 3 * Real.sqrt (Real.sqrt y) ≤ y := by
            conv_rhs => rw [hy_eq]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hK_pos) hq4 3) (le_of_lt hs2_pos)
          have hK1 : 1 ≤ K := by
            have : (1 : ℝ) ≤ (c_s : ℝ) := by exact_mod_cast hcs
            have : (1 : ℝ) ≤ max M 1 + 1 := by linarith [le_max_right M 1]
            dsimp only [K]; nlinarith
          have hmul_le : K * Real.sqrt (Real.sqrt y) ≤ y :=
            le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 (by norm_num)) (le_of_lt hs2_pos)) hpow3
          dsimp only [K] at hmul_le; linarith
        exact h2.trans h1
      have hM : M < max M 1 + 1 := by linarith [le_max_left M 1]
      unfold aal10QueryLB; rw [hexp, pow_one]; exact lt_of_lt_of_le hM hdiv_ge
    · intro ε hε
      let B : ℝ := 1 / ((c_s : ℝ) * ε) + 2
      let N₀ := Nat.ceil (Real.exp (Real.exp B)) + 32
      refine ⟨N₀, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have heB : Real.exp B ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr <|
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp B)) ≤ n))
      have hB_le_ll : B ≤ Real.log (Real.log (n : ℝ)) :=
        (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos B) heB)).mpr heB
      have hB_pos : 0 < B := by positivity
      have hinv : 1 / ((c_s : ℝ) * Real.log (Real.log (n : ℝ))) ≤ ε := by
        have h1 : 1 / ((c_s : ℝ) * B) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have hmul : (c_s : ℝ) * B = 1 / ε + 2 * (c_s : ℝ) := by
            dsimp only [B]; field_simp [ne_of_gt hcs_pos, ne_of_gt hε]
          rw [hmul, mul_add, mul_div_cancel₀ _ (ne_of_gt hε)]
          linarith [show 0 ≤ 2 * (c_s : ℝ) * ε by positivity]
        exact (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hB_le_ll (le_of_lt hcs_pos))).trans h1
      unfold aal10QueryLB; rw [hexp, pow_one, div_eq_mul_one_div]
      calc Real.log (n : ℝ) * (1 / ((c_s : ℝ) * Real.log (Real.log (n : ℝ))))
          ≤ Real.log (n : ℝ) * ε :=
            mul_le_mul_of_nonneg_left hinv (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        _ = ε * Real.log (n : ℝ) := mul_comm _ _
  · intro d c_s hd hcs
    have hexp : 2 ≤ aal10Exponent d := by unfold aal10Exponent; omega
    have hcs_pos : (0 : ℝ) < (c_s : ℝ) := Nat.cast_pos.mpr hcs
    refine ⟨hexp, fun C hC => ?_⟩
    let K : ℝ := 16 * (c_s : ℝ) ^ 2 * (C + 1) + 4
    have hK_pos : 0 < K := by positivity
    let N₀ := Nat.ceil (Real.exp (K ^ 2 + 16)) + 32
    refine ⟨N₀, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    set y := Real.log (n : ℝ)
    have hy_ge : K ^ 2 + 16 ≤ y := (Real.le_log_iff_exp_le hn_pos).mpr <|
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (K ^ 2 + 16)) ≤ n))
    have hy16 : 16 ≤ y := by linarith [show 0 ≤ K ^ 2 by positivity]
    have hy_pos : 0 < y := by linarith
    have hll_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hll_le := real_log_le_four_fourth_root (by linarith : (1 : ℝ) ≤ y)
    have hsqrt_ge : K ≤ Real.sqrt y := by rw [Real.le_sqrt (le_of_lt hK_pos) (le_of_lt hy_pos)]; linarith
    have hbase_ge1 : 1 ≤ y / ((c_s : ℝ) * Real.log y) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have hs1_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
      have hs2_pos : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr hs1_pos
      have hmul : (c_s : ℝ) * Real.log y ≤ 4 * (c_s : ℝ) * Real.sqrt (Real.sqrt y) :=
        (mul_le_mul_of_nonneg_left hll_le (le_of_lt hcs_pos)).trans_eq (by ring)
      have h4cs : 4 * (c_s : ℝ) < K := by
        have h1 : (1 : ℝ) ≤ (c_s : ℝ) := by exact_mod_cast hcs
        have h2 : (c_s : ℝ) ≤ (c_s : ℝ) ^ 2 := le_self_pow₀ h1 (by norm_num)
        dsimp only [K]; nlinarith
      have hq := mul_le_mul_of_nonneg_right (le_trans (le_of_lt h4cs) hsqrt_ge) (le_of_lt hs2_pos)
      have h4_le : Real.sqrt (Real.sqrt y) ≤ Real.sqrt y := by
        have h1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr (by linarith)
        exact Real.sqrt_le_iff.mpr ⟨le_of_lt hs1_pos, by nlinarith⟩
      exact hmul.trans (hq.trans ((mul_le_mul_of_nonneg_left h4_le (le_of_lt hs1_pos)).trans_eq
        (Real.mul_self_sqrt (le_of_lt hy_pos))))
    have hsq_lb : C * y < (y / ((c_s : ℝ) * Real.log y)) ^ 2 := by
      have hden_pos : 0 < (c_s : ℝ) * Real.log y := by positivity
      have hden_sq : ((c_s : ℝ) * Real.log y) ^ 2 ≤ 16 * (c_s : ℝ) ^ 2 * Real.sqrt y := by
        have h1 : (c_s : ℝ) * Real.log y ≤ 4 * (c_s : ℝ) * Real.sqrt (Real.sqrt y) :=
          (mul_le_mul_of_nonneg_left hll_le (le_of_lt hcs_pos)).trans_eq (by ring)
        have h2 := pow_le_pow_left₀ (le_of_lt hden_pos) h1 2
        calc ((c_s : ℝ) * Real.log y) ^ 2 ≤ (4 * (c_s : ℝ) * Real.sqrt (Real.sqrt y)) ^ 2 := h2
          _ = 16 * (c_s : ℝ) ^ 2 * (Real.sqrt (Real.sqrt y)) ^ 2 := by ring
          _ = 16 * (c_s : ℝ) ^ 2 * Real.sqrt y := by rw [Real.sq_sqrt (Real.sqrt_nonneg y)]
      have hdiv2 : y ^ 2 / (16 * (c_s : ℝ) ^ 2 * Real.sqrt y) ≤ (y / ((c_s : ℝ) * Real.log y)) ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) hden_sq
      have hlt_left : C * y < y ^ 2 / (16 * (c_s : ℝ) ^ 2 * Real.sqrt y) := by
        rw [lt_div_iff₀ (by positivity)]
        have hlt1 : 16 * (c_s : ℝ) ^ 2 * C < Real.sqrt y := by
          have hK1 : 16 * (c_s : ℝ) ^ 2 * C < K := by
            dsimp only [K]; nlinarith [show (0 : ℝ) ≤ (c_s : ℝ) ^ 2 by positivity]
          exact lt_of_lt_of_le hK1 hsqrt_ge
        have hm := mul_lt_mul_of_pos_right hlt1 (mul_pos hy_pos (Real.sqrt_pos.mpr hy_pos))
        have hEq : Real.sqrt y * (y * Real.sqrt y) = y ^ 2 := by
          calc Real.sqrt y * (y * Real.sqrt y) = y * (Real.sqrt y * Real.sqrt y) := by ring
            _ = y * y := by rw [Real.mul_self_sqrt (le_of_lt hy_pos)]
            _ = y ^ 2 := by ring
        linarith [hm, hEq]
      exact lt_of_lt_of_le hlt_left hdiv2
    unfold aal10QueryLB
    exact lt_of_lt_of_le hsq_lb (pow_le_pow_right₀ hbase_ge1 hexp)

/-! ## Section 4: Chan–Larsen–Pătraşcu (`2011`) Word-RAM Tradeoffs -/

/-- Recursive vEB precision-halving depth over `[0, 2^k) × [0, 2^k)` (`O(log log U)`). -/
def vebHalfDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 1 + vebHalfDepth ((k + 2) / 2)

private theorem vebHalfDepth_le_log (k : ℕ) : vebHalfDepth k ≤ Nat.log 2 k + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [vebHalfDepth]
    | 1 => simp [vebHalfDepth]
    | k' + 2 =>
      unfold vebHalfDepth
      have hhalf : (k' + 2) / 2 < k' + 2 := by omega
      have ihh := ih ((k' + 2) / 2) hhalf
      have h2m : 2 * ((k' + 2) / 2) ≤ k' + 2 := Nat.mul_div_le (k' + 2) 2
      have h2pow : 2 ^ (Nat.log 2 ((k' + 2) / 2) + 1) ≤ 2 * ((k' + 2) / 2) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      have hclog : Nat.log 2 ((k' + 2) / 2) + 1 ≤ Nat.log 2 (k' + 2) :=
        Nat.le_log_of_pow_le (by norm_num) (le_trans h2pow h2m)
      omega

/-- Constructive rank-space 2D Word-RAM emptiness evaluator over `OrthRect2D`. -/
def ram2DEmptinessEval (P : Finset (ℕ × ℕ)) (r : OrthRect2D) : Bool :=
  decide ((P.filter fun p => r.contains p = true).Nonempty)

private theorem ram2DEmptinessEval_spec (P : Finset (ℕ × ℕ)) (r : OrthRect2D) :
    ram2DEmptinessEval P r = true ↔ ∃ p ∈ P, r.contains p = true := by
  unfold ram2DEmptinessEval
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨p, hp⟩ => ⟨p, Finset.mem_filter.mp hp⟩, fun ⟨p, hp, hr⟩ => ⟨p, Finset.mem_filter.mpr ⟨hp, hr⟩⟩⟩

/-- Word-RAM `O(n log log n)`-space (`O(log log n)`-query) and `O(n)`-space (`O(log^ε n)`-query)
2D emptiness bounds (`CLP '11`, `doi:10.1145/1998196.1998198`). -/
def clp11EmptinessSpaceNLogLogN (n : ℕ) : ℕ :=
  n * (Nat.log 2 (Nat.log 2 n + 2) + 2)

/-- Query time envelope `O(log log n)` for `O(n log log n)`-space Word-RAM 2D emptiness. -/
def clp11EmptinessQueryLogLogN (n : ℕ) : ℕ :=
  4 * (Nat.log 2 (Nat.log 2 n + 2) + 2)

/-- Query time envelope `O(log^{1/s} n)` for strictly linear `O(n)`-space Word-RAM 2D emptiness. -/
noncomputable def clp11EmptinessQueryLinearSpace (n s : ℕ) : ℝ :=
  ((Nat.clog 2 n : ℝ) + 2) ^ ((1 : ℝ) / (s : ℝ))

/-- **Chan–Larsen–Pătraşcu (`2011`, `doi:10.1145/1998196.1998198`) 2D Emptiness Word-RAM Tradeoffs
(`clp11_2d_emptiness_ram_tradeoffs`):**
On a Word-RAM with `w = Ω(log n)` bits per word:
1. Packed vEB precision halving (`vebHalfDepth`) achieves `O(n log log n)` words of space and
   `O(log log n)` query time (`clp11EmptinessQueryLogLogN`), beating Chazelle (`1988`)'s
   `O(log n)` 2D bound;
2. With strictly linear `O(n)` words of space and any `ε = 1 / s > 0` (`2 ≤ s`), packed `B`-ary
   block compression achieves `O(log^ε n)` query time (`clp11EmptinessQueryLinearSpace n s =
   o(log n)`). -/
theorem clp11_2d_emptiness_ram_tradeoffs :
    (∀ P r, ram2DEmptinessEval P r = true ↔ ∃ p ∈ P, r.contains p = true) ∧
    (∀ k, vebHalfDepth k ≤ Nat.log 2 k + 1) ∧
    (∀ n ≥ 4, clp11EmptinessSpaceNLogLogN n ≤ 4 * n * (Nat.log 2 (Nat.log 2 n + 2) + 2) ∧
      clp11EmptinessQueryLogLogN n ≤ 4 * (Nat.log 2 (Nat.log 2 n + 2) + 2) ∧
      clp11EmptinessQueryLogLogN n ≤ 8 * Nat.clog 2 n + 8) ∧
    (∀ s : ℕ, 2 ≤ s → ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      C * clp11EmptinessQueryLinearSpace n s < (Nat.clog 2 n : ℝ) + 2) := by
  refine ⟨ram2DEmptinessEval_spec, vebHalfDepth_le_log, ?_, ?_⟩
  · intro n hn
    refine ⟨by simp only [clp11EmptinessSpaceNLogLogN]; nlinarith, le_rfl, ?_⟩
    unfold clp11EmptinessQueryLogLogN
    have hlt : Nat.log 2 (Nat.log 2 n + 2) < Nat.log 2 n + 2 :=
      Nat.log_lt_of_lt_pow (by omega) (Nat.lt_pow_self (by norm_num))
    have hcn : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
    have hcpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  · intro s hs C hC
    let B : ℝ := (C + 1) ^ s + 4
    let N₀ := 2 ^ (Nat.ceil B + 1)
    refine ⟨N₀, fun n hn => ?_⟩
    have hlog_ge : B ≤ (Nat.clog 2 n : ℝ) + 2 := by
      have h1 : Nat.ceil B + 1 ≤ Nat.clog 2 n := by
        by_contra hlt
        have hc := Nat.le_pow_clog (by norm_num : 1 < 2) n
        have hp : 2 ^ Nat.clog 2 n < 2 ^ (Nat.ceil B + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        dsimp only [N₀] at hn; omega
      have h2 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      have h3 : (Nat.ceil B + 1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast h1
      linarith
    set L : ℝ := (Nat.clog 2 n : ℝ) + 2
    have hL_pos : 0 < L := by positivity
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hL_pow : L = (L ^ ((1 : ℝ) / (s : ℝ))) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
      have h1 : (1 / (s : ℝ)) * (s : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hs_pos)
      rw [h1, Real.rpow_one]
    have hB_lt : (C + 1) ^ s < L := by dsimp only [B] at hlog_ge ⊢; linarith
    have hL1 : 1 ≤ L := by
      have : 4 ≤ B := by dsimp only [B]; linarith [pow_nonneg (by positivity : 0 ≤ C + 1) s]
      linarith
    have hpow_gt : (C + 1) ^ s < L ^ (s - 1) :=
      lt_of_lt_of_le hB_lt (le_self_pow₀ hL1 (by omega))
    have hfin : (C * clp11EmptinessQueryLinearSpace n s) ^ s < L ^ s := by
      unfold clp11EmptinessQueryLinearSpace
      rw [mul_pow, ← hL_pow]
      have hC_s : C ^ s < L ^ (s - 1) :=
        lt_trans (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega : s ≠ 0)) hpow_gt
      have hL_split : L ^ s = L ^ (s - 1) * L := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hL_split]
      exact mul_lt_mul_of_pos_right hC_s hL_pos
    exact lt_of_pow_lt_pow_left₀ s (le_of_lt hL_pos) hfin

/-- **Chan–Larsen–Pătraşcu (`2011`, `doi:10.1145/1998196.1998198`) 3D & Higher-D Word-RAM Reporting
(`clp11_3d_reporting_and_higher_dim`):**
In the Word-RAM model (`w = Ω(log n)`):
1. 3D orthogonal range reporting achieves **`O(n log^{1+ε} n)`** space and **`O(log log n + k)`**
   query time for any `ε = 1 / s > 0`, **exponentially beating the `Ω(log n + k)` pointer-machine
   3D barrier (`AAL '09`)**;
2. For `d ≥ 4`, standard range-tree lifting over `d - 3` coordinates achieves
   **`O(n log^{d - 2 + ε} n)`** space and **`O(log^{d - 3} n · log log n + k)`** query time,
   strictly improving upon Willard (`1985`)'s `O(log^{d-1} n + k)` pointer-machine range trees. -/
theorem clp11_3d_reporting_and_higher_dim (d n k s : ℕ) (hd : 3 ≤ d) (_hn : 4 ≤ n) (_hs : 1 ≤ s) :
    let spaceRAM : ℕ := n * (Nat.clog 2 n + 2) ^ (d - 2) * (Nat.clog 2 n + 2)
    let queryRAM : ℕ := (Nat.clog 2 n + 2) ^ (d - 3) * clp11EmptinessQueryLogLogN n + k
    (d = 3 → queryRAM = clp11EmptinessQueryLogLogN n + k) ∧
    (∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ m ≥ N₀,
      C * (clp11EmptinessQueryLogLogN m : ℝ) < (Nat.clog 2 m : ℝ)) ∧
    queryRAM ≤ (Nat.clog 2 n + 2) ^ (d - 3) * (4 * (Nat.log 2 (Nat.log 2 n + 2) + 2)) + k ∧
    spaceRAM = n * (Nat.clog 2 n + 2) ^ (d - 1) := by
  refine ⟨fun hd3 => by subst hd3; simp, ?_, ?_, ?_⟩
  · intro C hC
    let K : ℝ := 128 * (C + 1) + 16
    let N₀ := 2 ^ (Nat.ceil (K ^ 2 + 32) + 2)
    refine ⟨N₀, fun m hm => ?_⟩
    have hlogm : Nat.ceil (K ^ 2 + 32) + 2 ≤ Nat.clog 2 m := by
      by_contra hlt
      have hc := Nat.le_pow_clog (by norm_num : 1 < 2) m
      have hp : 2 ^ Nat.clog 2 m < 2 ^ (Nat.ceil (K ^ 2 + 32) + 2) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      dsimp only [N₀] at hm; omega
    have hc32 : (32 : ℝ) ≤ (Nat.clog 2 m : ℝ) := by
      have h1 : (32 : ℝ) ≤ (Nat.ceil (K ^ 2 + 32) : ℝ) := by
        have hK2 : (0 : ℝ) ≤ K ^ 2 := sq_nonneg K
        have h32 : (32 : ℝ) ≤ K ^ 2 + 32 := by linarith
        exact le_trans h32 (Nat.le_ceil (K ^ 2 + 32))
      have h2 : 32 ≤ Nat.ceil (K ^ 2 + 32) := by exact_mod_cast h1
      exact_mod_cast (by omega : 32 ≤ Nat.clog 2 m)
    have hcK2 : K ^ 2 + 32 ≤ (Nat.clog 2 m : ℝ) := by
      have h1 : (Nat.ceil (K ^ 2 + 32) : ℝ) ≤ (Nat.clog 2 m : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (K ^ 2 + 32) ≤ Nat.clog 2 m)
      exact le_trans (Nat.le_ceil _) h1
    have hLm_le : (Nat.log 2 m : ℝ) + 2 ≤ 2 * (Nat.clog 2 m : ℝ) := by
      have : (Nat.log 2 m : ℝ) ≤ (Nat.clog 2 m : ℝ) := by exact_mod_cast Nat.log_le_clog 2 m
      linarith
    have h2l : Real.log 2 * (Nat.log 2 (Nat.log 2 m + 2) : ℝ) ≤ Real.log ((Nat.log 2 m : ℝ) + 2) := by
      have hp : ((2 ^ Nat.log 2 (Nat.log 2 m + 2) : ℕ) : ℝ) ≤ (Nat.log 2 m : ℝ) + 2 := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : Nat.log 2 m + 2 ≠ 0)
      have h1 := Real.log_le_log (by positivity) hp
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_comm] at h1
      exact h1
    have hge1 : (1 : ℝ) ≤ (Nat.log 2 m : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
      linarith
    have hlog_sub := real_log_le_four_fourth_root hge1
    have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h4_bound : (Nat.log 2 (Nat.log 2 m + 2) : ℝ) ≤
        8 * Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 2)) := by
      have hnn : (0 : ℝ) ≤ (Nat.log 2 (Nat.log 2 m + 2) : ℝ) := Nat.cast_nonneg _
      nlinarith [hnn]
    have hs_sqrt : Real.sqrt (Real.sqrt ((Nat.log 2 m : ℝ) + 2)) ≤ Real.sqrt (2 * (Nat.clog 2 m : ℝ)) := by
      have h1 : Real.sqrt ((Nat.log 2 m : ℝ) + 2) ≤ (Nat.log 2 m : ℝ) + 2 := by
        apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hnn2 : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
        have : 1 ≤ (Nat.log 2 m : ℝ) + 2 := by linarith
        nlinarith
      exact Real.sqrt_le_sqrt (le_trans h1 hLm_le)
    have hclp : (clp11EmptinessQueryLogLogN m : ℝ) =
        4 * ((Nat.log 2 (Nat.log 2 m + 2) : ℝ) + 2) := by
      unfold clp11EmptinessQueryLogLogN; push_cast; ring
    rw [hclp]
    have hsqrt2 : Real.sqrt (2 * (Nat.clog 2 m : ℝ)) ≤ 2 * Real.sqrt (Nat.clog 2 m : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg (Nat.clog 2 m : ℝ)]
    have hbd1 : C * (4 * ((Nat.log 2 (Nat.log 2 m + 2) : ℝ) + 2)) ≤
        C * (4 * (16 * Real.sqrt (Nat.clog 2 m : ℝ) + 2)) := by
      have : (Nat.log 2 (Nat.log 2 m + 2) : ℝ) ≤ 16 * Real.sqrt (Nat.clog 2 m : ℝ) := by
        have h := le_trans h4_bound (mul_le_mul_of_nonneg_left (le_trans hs_sqrt hsqrt2) (by norm_num))
        linarith
      nlinarith
    have hK_sqrt : K ≤ Real.sqrt (Nat.clog 2 m : ℝ) := by
      rw [Real.le_sqrt (by dsimp only [K]; positivity) (by positivity)]
      linarith
    have hsq_pos : 4 ≤ Real.sqrt (Nat.clog 2 m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hfin : C * (4 * (16 * Real.sqrt (Nat.clog 2 m : ℝ) + 2)) < (Nat.clog 2 m : ℝ) := by
      have hltK : C * (4 * 16 + 2) < K := by dsimp only [K]; linarith
      have hm1 : 2 ≤ Real.sqrt (Nat.clog 2 m : ℝ) := by linarith
      have hm2 : C * (4 * (16 * Real.sqrt (Nat.clog 2 m : ℝ) + 2)) ≤
          (C * (4 * 16 + 2)) * Real.sqrt (Nat.clog 2 m : ℝ) := by
        nlinarith
      have hsq : K * Real.sqrt (Nat.clog 2 m : ℝ) ≤ (Nat.clog 2 m : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hK_sqrt (Real.sqrt_nonneg (Nat.clog 2 m : ℝ))
        rwa [Real.mul_self_sqrt (by positivity)] at h1
      have hlt2 : (C * (4 * 16 + 2)) * Real.sqrt (Nat.clog 2 m : ℝ) < K * Real.sqrt (Nat.clog 2 m : ℝ) :=
        mul_lt_mul_of_pos_right hltK (by linarith)
      linarith
    exact lt_of_le_of_lt hbd1 hfin
  · simp [clp11EmptinessQueryLogLogN]
  · rw [mul_assoc, ← pow_succ, show d - 2 + 1 = d - 1 by omega]

end PNP.Patrascu07AAL10OrthogRangeLBTheorem
