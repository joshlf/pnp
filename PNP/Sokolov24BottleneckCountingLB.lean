/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sokolov24TwoWidthTriangleDAGCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/-!
# Sokolov (STOC 2024) Algorithm 2 Subtriangle Covering Tree and Bottleneck-Counting Theorem 4.1

This module proves the deterministic bottleneck-counting lower bound (**Sokolov Theorem 4.1**) for
polymorphic triangle-DAGs (`TriangleDAGOver R` over any `[LinearOrder R]`), real-coefficient
semantic Cutting Planes (`SemCPProof`), and syntactic Cutting Planes (`CPProof`) on expanding CNFs
admitting a `δ`-good partition:

1. **Decreasing-`b_T` First-`y` Covering Lemma (Section 1):**
   - Over any `[LinearOrder R]`, choosing `y* ∈ Y_a` maximizing `T.b y` among active `y` guarantees
     that every `x ∈ X_a` with nonempty horizontal cut `T_a^x` satisfies `T.mem x y*`
     (`exists_max_b_covers_all_active_x`), without requiring explicit list sorting.

2. **Algorithm 2 Subtriangle Covering Tree `alg2Paths` and Strict `|S| = k` Distinctness
   (Section 2):**
   - Recursively builds the depth-`d` family `alg2Paths` of candidate clause-index paths of length
     `d` in the covering tree `L`, branching at each node on a minimum-cardinality covering `K ⊆ ψ`
     of `T_a^{y*}` and passing to `(X_a ∩ rectX i, Y_a \ rectY i)`.
   - Proves the four core invariants polymorphically over `[LinearOrder R]`:
     * **Branching count bound** (`alg2Paths_card_le`): `|alg2Paths d| ≤ B_deg ^ d` (in particular
       `≤ (2 * k) ^ k` when `twoWidthY ≤ 2 * k`);
     * **Strict pairwise distinctness** (`alg2Paths_spec`): restricting `ℳ` to canonical maximal
       clause rectangles `{R_i | i ∈ ψ}` forces `T_{a_i} ∩ R_i = ∅` on every descendant, so
       minimality of `K` guarantees `P.Nodup` and exact support size `P.toFinset.card = d`;
     * **High-width witness coverage** (`exists_alg2Path_of_twoWidthX_gt`): every `x ∈ X_a` with
       `twoWidthX > d` is falsified by all `d` clauses on some path `P ∈ alg2Paths d`;
     * **Counterexample contrast** (`non_maximal_subrect_distinctness_failure`): explicitly
       constructs two proper monochromatic subrectangles of a single clause witnessing why
       maximal clause rectangles are necessary for `|S| = k`.

3. **Bipartite Expander Projections and Symmetric Preimage Bounds (Section 3):**
   - Defines `(r, Δ, c_exp)`-bipartite expanders (`IsBipartiteExpander`), proves the exact
     `V_x`- and `V_y`-projection bounds `|N_x(S)| ≥ (δ / 2) * Δ * |S|` and
     `|N_y(S)| ≥ (δ / 2) * Δ * |S|` (`expander_projX_ge`, `expander_projY_ge`), and derives the
     Algorithm 1 preimage upper bounds on BOTH `X` (`peelEraseX_card_le`) and `Y`
     (`peelEraseY_card_le`, obtained via `OrderDual R` transposition `T.swap`).

4. **Deterministic Bottleneck-Counting Lower Bound — Sokolov Theorem 4.1 (Section 4):**
   - Divides `|Dom(μ)| ≥ (9 / 20) * 2 ^ min(|V_x|, |V_y|)` by the per-node preimage bound
     `2 * (2 * k) ^ k * 2 ^ max(|V_x|, |V_y|) * 2 ^ (-(δ / 2) * Δ * k)`, cancelling `m_0` and
     `M_0` into `M_0 - m_0 ≤ B` (`sokolov24_thm41_exact_ratio`).
   - Absorbs the `(9 / 40)` factor cleanly for `2 ≤ k ≤ 2 ^ (Δ * δ / 8)` and `16 ≤ Δ * δ` into:
     * General `B`-balance form `2 ^ (k * Δ * δ / 4 - B) ≤ D.size`
       (`sokolov24_thm41_general_balance`),
     * Sokolov's `B = 10 * √n` form `2 ^ (k * Δ * δ / 4 - 10 * √n) ≤ D.size`
       (`sokolov24_thm41_sqrt_balance`), and
     * Exact-balanced `B ≤ 1` form `2 ^ (k * Δ * δ / 4) ≤ D.size`
       (`sokolov24_thm41_unit_balance`),
     together with immediate corollaries for `SemCPProof` (`sokolov24_thm41_semCP_lb`) and live
     syntactic `CPProof` (`sokolov24_thm41_cp_lb`).

## Prior Art and Attribution

External Lean 4 formalizations of triangle-DAG communication protocols and Cutting Planes lower
bounds include `cslib-community/cslib-frontier` (`CuttingPlanes/SemanticLowerBound.lean`,
`RealWPluck/TriangleDAG.lean`, and `RealWPluck/HarnikRazTriangleDAG.lean`). This module is
self-contained over `PNP.Sokolov24TwoWidthTriangleDAGCore` and Mathlib.

## References

- Dmitry Sokolov (2024), *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)*,
  *STOC 2024*, pp. 2008–2015 (`https://doi.org/10.1145/3618260.3649636`); ECCC Report TR23-086.
- Armin Haken and Stephen A. Cook (1999), *An Exponential Lower Bound for the Size of Monotone Real
  Circuits*, *J. Comput. Syst. Sci.* 58(2), pp. 326–335 (`https://doi.org/10.1006/jcss.1998.1617`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Sokolov24BottleneckCountingLB

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.Sokolov24TwoWidthTriangleDAGCore

/-! ## Section 1: Decreasing-`b_T` First-`y` Covering Lemma -/

section ActiveY

open scoped Classical

/-- Active `Y`-coordinates of `T ∩ (X_a × Y_a)`: those `y ∈ Y_a` whose vertical cut in `X_a` is
nonempty. -/
noncomputable def activeY {R α β : Type} [LinearOrder R]
    (T : TriangleOver R α β) (X_a : Finset α) (Y_a : Finset β) : Finset β :=
  Y_a.filter (fun y => ∃ x ∈ X_a, T.mem x y)

/-- Membership characterization for `activeY`. -/
theorem mem_activeY_iff {R α β : Type} [LinearOrder R]
    (T : TriangleOver R α β) (X_a : Finset α) (Y_a : Finset β) (y : β) :
    y ∈ activeY T X_a Y_a ↔ y ∈ Y_a ∧ ∃ x ∈ X_a, T.mem x y := by
  simp [activeY]

/-- **Decreasing-`b_T` First-`y` Covering Lemma (`exists_max_b_covers_all_active_x`):**
Whenever `activeY T X_a Y_a` is nonempty, any `T.b`-maximizer `y* ∈ activeY T X_a Y_a` satisfies
`T.mem x y*` for EVERY `x ∈ X_a` whose horizontal cut in `Y_a` is nonempty. -/
theorem exists_max_b_covers_all_active_x {R α β : Type} [LinearOrder R]
    (T : TriangleOver R α β) (X_a : Finset α) (Y_a : Finset β)
    (hne : (activeY T X_a Y_a).Nonempty) :
    ∃ yStar ∈ Y_a, ∀ x ∈ X_a, (∃ y ∈ Y_a, T.mem x y) → T.mem x yStar := by
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := Finset.exists_max_image (activeY T X_a Y_a) T.b hne
  have hyStar_Y : yStar ∈ Y_a := (mem_activeY_iff T X_a Y_a yStar).mp hyStar_mem |>.1
  refine ⟨yStar, hyStar_Y, fun x hx ⟨y, hyY, hmem⟩ => ?_⟩
  have hy_act : y ∈ activeY T X_a Y_a := (mem_activeY_iff T X_a Y_a y).mpr ⟨hyY, x, hx, hmem⟩
  have hle : T.b y ≤ T.b yStar := hyStar_max y hy_act
  exact lt_of_lt_of_le hmem hle

end ActiveY

/-! ## Section 2: Algorithm 2 Subtriangle Covering Tree and Strict `|S| = k` Distinctness -/

/-- **Minimality Activity Lemma (`min_coverY_every_clause_active`):**
Every clause index `i` belonging to a minimum-cardinality covering `K` of `T^y ∩ (X_a × {y})`
must cover at least one point `(x, y)` of that vertical slice; in particular, `y ∈ rectY i`. -/
theorem min_coverY_every_clause_active {R α β : Type} [LinearOrder R] {m : Nat}
    {rectX : Fin m → Finset α} {rectY : Fin m → Finset β} {ψ : Finset (Fin m)}
    {T : TriangleOver R α β} {X_a : Finset α} {y : β} {K : Finset (Fin m)}
    (hcov : CoversSliceY rectX rectY ψ T X_a y K)
    (hmin : ∀ K' : Finset (Fin m), CoversSliceY rectX rectY ψ T X_a y K' → K.card ≤ K'.card)
    {i : Fin m} (hi : i ∈ K) :
    ∃ x ∈ X_a, T.mem x y ∧ x ∈ rectX i ∧ y ∈ rectY i := by
  by_contra hnone
  push Not at hnone
  have hcov_erase : CoversSliceY rectX rectY ψ T X_a y (K.erase i) := by
    refine ⟨Finset.Subset.trans (Finset.erase_subset i K) hcov.1, fun x hx hmem => ?_⟩
    rcases hcov.2 x hx hmem with ⟨j, hjK, hrx, hry⟩
    have hji : j ≠ i := by
      rintro rfl
      exact hnone x hx hmem hrx hry
    exact ⟨j, Finset.mem_erase.mpr ⟨hji, hjK⟩, hrx, hry⟩
  have hle := hmin (K.erase i) hcov_erase
  have hlt : (K.erase i).card < K.card := Finset.card_erase_lt_of_mem hi
  omega

section Alg2Tree

open scoped Classical

/-- Choice of `T.b`-maximizer `y* ∈ Y_a` when `activeY T X_a Y_a` is nonempty. -/
noncomputable def alg2ChooseY {R α β : Type} [LinearOrder R]
    (T : TriangleOver R α β) (X_a : Finset α) (Y_a : Finset β)
    (hne : (activeY T X_a Y_a).Nonempty) : β :=
  Classical.choose (exists_max_b_covers_all_active_x T X_a Y_a hne)

/-- Specification of `alg2ChooseY`: `y* ∈ Y_a` and `T.mem x y*` for all `x ∈ X_a` with active row. -/
theorem alg2ChooseY_spec {R α β : Type} [LinearOrder R]
    (T : TriangleOver R α β) (X_a : Finset α) (Y_a : Finset β)
    (hne : (activeY T X_a Y_a).Nonempty) :
    alg2ChooseY T X_a Y_a hne ∈ Y_a ∧
      ∀ x ∈ X_a, (∃ y ∈ Y_a, T.mem x y) → T.mem x (alg2ChooseY T X_a Y_a hne) :=
  Classical.choose_spec (exists_max_b_covers_all_active_x T X_a Y_a hne)

/-- Choice of a minimum-cardinality clause covering `K ⊆ ψ` of the vertical slice at `y`. -/
noncomputable def alg2ChooseCover {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (X_a : Finset α) (y : β)
    (hcov_all : CoversSliceY rectX rectY ψ T X_a y ψ) : Finset (Fin m) :=
  Classical.choose (exists_min_coverY hcov_all)

/-- Specification of `alg2ChooseCover`: minimum cardinality `twoWidthY`, covers `T^y`, and no
strictly smaller covering exists. -/
theorem alg2ChooseCover_spec {R α β : Type} [LinearOrder R] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (X_a : Finset α) (y : β)
    (hcov_all : CoversSliceY rectX rectY ψ T X_a y ψ) :
    (alg2ChooseCover rectX rectY ψ T X_a y hcov_all).card =
        twoWidthY rectX rectY ψ T X_a y ∧
      CoversSliceY rectX rectY ψ T X_a y (alg2ChooseCover rectX rectY ψ T X_a y hcov_all) ∧
      ∀ K' : Finset (Fin m), CoversSliceY rectX rectY ψ T X_a y K' →
        (alg2ChooseCover rectX rectY ψ T X_a y hcov_all).card ≤ K'.card :=
  Classical.choose_spec (exists_min_coverY hcov_all)

/-- **Algorithm 2 Candidate Covering Paths (`alg2Paths`):**
Recursively builds the set `𝒫` of root-to-depth-`d` clause paths in Sokolov's Algorithm 2 tree `L`.
At each step, picks the `T.b`-maximizer `y* ∈ Y_a`, picks a minimum-cardinality maximal-rectangle
covering `K ⊆ ψ` of `T_a^{y*}`, and branches to `(X_a ∩ rectX i, Y_a \ rectY i)` for each `i ∈ K`. -/
noncomputable def alg2Paths {R α β : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) : Nat → Finset α → Finset β → Finset (List (Fin m))
  | 0, _, _ => {[]}
  | d + 1, X_a, Y_a =>
      if hne : (activeY T X_a Y_a).Nonempty then
        let yStar := alg2ChooseY T X_a Y_a hne
        if hcov : CoversSliceY rectX rectY ψ T X_a yStar ψ then
          let K := alg2ChooseCover rectX rectY ψ T X_a yStar hcov
          K.biUnion fun i =>
            (alg2Paths rectX rectY ψ T d (X_a ∩ rectX i) (Y_a \ rectY i)).image (List.cons i)
        else ∅
      else ∅

/-- **Algorithm 2 Path-Count Bound (`alg2Paths_card_le`):**
If every `y ∈ Y_a` is covered by `ψ` with `twoWidthY ≤ B_deg`, then `|alg2Paths d X_a Y_a| ≤ B_deg ^ d`. -/
theorem alg2Paths_card_le {R α β : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (B_deg : Nat) :
    ∀ (d : Nat) (X_a : Finset α) (Y_a : Finset β),
      (∀ y ∈ Y_a, CoversSliceY rectX rectY ψ T X_a y ψ) →
      (∀ y ∈ Y_a, twoWidthY rectX rectY ψ T X_a y ≤ B_deg) →
      (alg2Paths rectX rectY ψ T d X_a Y_a).card ≤ B_deg ^ d := by
  intro d
  induction d with
  | zero =>
      intro X_a Y_a _ _
      simp [alg2Paths]
  | succ d ih =>
      intro X_a Y_a hcov_all hw_le
      unfold alg2Paths
      split_ifs with hne
      · dsimp only
        split_ifs with hcov
        · let yStar := alg2ChooseY T X_a Y_a hne
          let K := alg2ChooseCover rectX rectY ψ T X_a yStar hcov
          have hyStar_Y : yStar ∈ Y_a := (alg2ChooseY_spec T X_a Y_a hne).1
          have hK_card : K.card ≤ B_deg := by
            have hspec := alg2ChooseCover_spec rectX rectY ψ T X_a yStar hcov
            rw [hspec.1]
            exact hw_le yStar hyStar_Y
          have hbranch : ∀ i ∈ K,
              ((alg2Paths rectX rectY ψ T d (X_a ∩ rectX i) (Y_a \ rectY i)).image
                (List.cons i)).card ≤ B_deg ^ d := by
            intro i _
            refine le_trans Finset.card_image_le ?_
            apply ih
            · intro y hy
              have hyY : y ∈ Y_a := (Finset.mem_sdiff.mp hy).1
              exact ⟨Finset.Subset.refl _, fun x hx hmem =>
                (hcov_all y hyY).2 x (Finset.mem_inter.mp hx).1 hmem⟩
            · intro y hy
              have hyY : y ∈ Y_a := (Finset.mem_sdiff.mp hy).1
              exact le_trans
                (twoWidthY_mono_X Finset.inter_subset_left (hcov_all y hyY))
                (hw_le y hyY)
          calc (K.biUnion fun i =>
                  (alg2Paths rectX rectY ψ T d (X_a ∩ rectX i) (Y_a \ rectY i)).image
                    (List.cons i)).card
              ≤ ∑ i ∈ K, ((alg2Paths rectX rectY ψ T d (X_a ∩ rectX i) (Y_a \ rectY i)).image
                  (List.cons i)).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ K, B_deg ^ d := Finset.sum_le_sum hbranch
            _ = K.card * B_deg ^ d := by simp
            _ ≤ B_deg * B_deg ^ d := Nat.mul_le_mul_right _ hK_card
            _ = B_deg ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        · simp
      · simp

/-- **Algorithm 2 Structural Invariant and Strict `|S| = k` Distinctness (`alg2Paths_spec`):**
Every path `P ∈ alg2Paths rectX rectY ψ T d X_a Y_a` satisfies:
1. `P.length = d`;
2. every `i ∈ P` belongs to `ψ`;
3. every `i ∈ P` satisfies `∃ y ∈ Y_a, y ∈ rectY i`; and
4. **`P.Nodup`** (strict pairwise distinctness of clauses along the path, hence `P.toFinset.card = d`). -/
theorem alg2Paths_spec {R α β : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) :
    ∀ (d : Nat) (X_a : Finset α) (Y_a : Finset β) (P : List (Fin m)),
      P ∈ alg2Paths rectX rectY ψ T d X_a Y_a →
      P.length = d ∧ (∀ i ∈ P, i ∈ ψ) ∧ (∀ i ∈ P, ∃ y ∈ Y_a, y ∈ rectY i) ∧ P.Nodup := by
  intro d
  induction d with
  | zero =>
      intro X_a Y_a P hP
      simp only [alg2Paths, Finset.mem_singleton] at hP
      subst hP
      exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩
  | succ d ih =>
      intro X_a Y_a P hP
      unfold alg2Paths at hP
      split_ifs at hP with hne
      · dsimp only at hP
        split_ifs at hP with hcov
        · rcases Finset.mem_biUnion.mp hP with ⟨i, hiK, hPimg⟩
          rcases Finset.mem_image.mp hPimg with ⟨P', hP', rfl⟩
          obtain ⟨hlen', hsub', hy', hnd'⟩ := ih (X_a ∩ rectX i) (Y_a \ rectY i) P' hP'
          let yStar := alg2ChooseY T X_a Y_a hne
          have hyStar_Y : yStar ∈ Y_a := (alg2ChooseY_spec T X_a Y_a hne).1
          have hKspec := alg2ChooseCover_spec rectX rectY ψ T X_a yStar hcov
          have hiψ : i ∈ ψ := hKspec.2.1.1 hiK
          have hi_act := min_coverY_every_clause_active hKspec.2.1 hKspec.2.2 hiK
          have hyStar_ri : yStar ∈ rectY i := by
            rcases hi_act with ⟨_, _, _, _, hry⟩
            exact hry
          have hi_notin : i ∉ P' := by
            intro hiP'
            rcases hy' i hiP' with ⟨y', hy'_sdiff, hy'_ri⟩
            exact (Finset.mem_sdiff.mp hy'_sdiff).2 hy'_ri
          refine ⟨by simp [hlen'], ?_, ?_, List.nodup_cons.mpr ⟨hi_notin, hnd'⟩⟩
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hiψ
            · exact hsub' j hj'
          · intro j hj
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact ⟨yStar, hyStar_Y, hyStar_ri⟩
            · rcases hy' j hj' with ⟨y', hy'_sdiff, hy'_rj⟩
              exact ⟨y', (Finset.mem_sdiff.mp hy'_sdiff).1, hy'_rj⟩
        · simp at hP
      · simp at hP

/-- Corollary of `alg2Paths_spec`: every `P ∈ alg2Paths ... d X_a Y_a` has `P.toFinset.card = d`
and `P.toFinset ⊆ ψ`. -/
theorem alg2Paths_toFinset_card {R α β : Type} [LinearOrder R] [DecidableEq α] [DecidableEq β]
    {m : Nat} (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) {d : Nat} {X_a : Finset α} {Y_a : Finset β} {P : List (Fin m)}
    (hP : P ∈ alg2Paths rectX rectY ψ T d X_a Y_a) :
    P.toFinset.card = d ∧ P.toFinset ⊆ ψ := by
  obtain ⟨hlen, hsub, _, hnd⟩ := alg2Paths_spec rectX rectY ψ T d X_a Y_a P hP
  refine ⟨?_, fun i hi => hsub i (List.mem_toFinset.mp hi)⟩
  rw [List.toFinset_card_of_nodup hnd, hlen]

/-- **High-Width Witness Existence (`exists_alg2Path_of_twoWidthX_gt`):**
Whenever every `y ∈ Y_a` is covered by `ψ`, every `x ∈ X_a` satisfying `d < twoWidthX T Y_a x`
admits a path `P ∈ alg2Paths rectX rectY ψ T d X_a Y_a` such that `x ∈ rectX i` for all `i ∈ P`. -/
theorem exists_alg2Path_of_twoWidthX_gt {R α β : Type} [LinearOrder R]
    [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) :
    ∀ (d : Nat) (X_a : Finset α) (Y_a : Finset β),
      (∀ y ∈ Y_a, CoversSliceY rectX rectY ψ T X_a y ψ) →
      ∀ x ∈ X_a, d < twoWidthX rectX rectY ψ T Y_a x →
      ∃ P ∈ alg2Paths rectX rectY ψ T d X_a Y_a, ∀ i ∈ P, x ∈ rectX i := by
  intro d
  induction d with
  | zero =>
      intro X_a Y_a _ x _ _
      exact ⟨[], by simp [alg2Paths], fun _ h => by cases h⟩
  | succ d ih =>
      intro X_a Y_a hcov_all x hx hgt
      have hrow_ne : ∃ y ∈ Y_a, T.mem x y := by
        by_contra hempty
        push Not at hempty
        have h0 := twoWidthX_eq_zero_of_empty (rectX := rectX) (rectY := rectY) (ψ := ψ)
          (T := T) (Y_a := Y_a) (x := x) hempty
        omega
      rcases hrow_ne with ⟨y₀, hy₀, hmem₀⟩
      have hne : (activeY T X_a Y_a).Nonempty :=
        ⟨y₀, (mem_activeY_iff T X_a Y_a y₀).mpr ⟨hy₀, x, hx, hmem₀⟩⟩
      let yStar := alg2ChooseY T X_a Y_a hne
      have hyStar_spec := alg2ChooseY_spec T X_a Y_a hne
      have hcov : CoversSliceY rectX rectY ψ T X_a yStar ψ := hcov_all yStar hyStar_spec.1
      have hmem_star : T.mem x yStar := hyStar_spec.2 x hx ⟨y₀, hy₀, hmem₀⟩
      let K := alg2ChooseCover rectX rectY ψ T X_a yStar hcov
      have hKspec := alg2ChooseCover_spec rectX rectY ψ T X_a yStar hcov
      rcases hKspec.2.1.2 x hx hmem_star with ⟨i, hiK, hrx, _⟩
      have hiψ : i ∈ ψ := hKspec.2.1.1 hiK
      have hgt' : d < twoWidthX rectX rectY ψ T (Y_a \ rectY i) x := by
        by_contra hle
        push Not at hle
        have hcov_rem : CoversSliceX rectX rectY ψ T (Y_a \ rectY i) x ψ :=
          ⟨Finset.Subset.refl _, fun y hy hmem =>
            (hcov_all y (Finset.mem_sdiff.mp hy).1).2 x hx hmem⟩
        obtain ⟨K', hK'card, hK'cov, _⟩ := exists_min_coverX hcov_rem
        have hcov_ins : CoversSliceX rectX rectY ψ T Y_a x (insert i K') := by
          refine ⟨Finset.insert_subset_iff.mpr ⟨hiψ, hK'cov.1⟩, fun y hy hmem => ?_⟩
          by_cases hyri : y ∈ rectY i
          · exact ⟨i, Finset.mem_insert_self i K', hrx, hyri⟩
          · rcases hK'cov.2 y (Finset.mem_sdiff.mpr ⟨hy, hyri⟩) hmem with ⟨j, hjK', hrxj, hryj⟩
            exact ⟨j, Finset.mem_insert_of_mem hjK', hrxj, hryj⟩
        have hw_le : twoWidthX rectX rectY ψ T Y_a x ≤ (insert i K').card :=
          twoWidthX_le_of_cover hcov_ins
        have hins_le : (insert i K').card ≤ K'.card + 1 := Finset.card_insert_le i K'
        omega
      have hcov_all' : ∀ y ∈ Y_a \ rectY i, CoversSliceY rectX rectY ψ T (X_a ∩ rectX i) y ψ :=
        fun y hy => ⟨Finset.Subset.refl _, fun x' hx' hmem =>
          (hcov_all y (Finset.mem_sdiff.mp hy).1).2 x' (Finset.mem_inter.mp hx').1 hmem⟩
      obtain ⟨P', hP', hxP'⟩ := ih (X_a ∩ rectX i) (Y_a \ rectY i) hcov_all' x
        (Finset.mem_inter.mpr ⟨hx, hrx⟩) hgt'
      refine ⟨i :: P', ?_, ?_⟩
      · unfold alg2Paths
        simp only [hne, ↓reduceDIte]
        change i :: P' ∈ (if h : CoversSliceY rectX rectY ψ T X_a yStar ψ then
            (alg2ChooseCover rectX rectY ψ T X_a yStar h).biUnion fun j =>
              (alg2Paths rectX rectY ψ T d (X_a ∩ rectX j) (Y_a \ rectY j)).image (List.cons j)
          else ∅)
        simp only [hcov, ↓reduceDIte]
        exact Finset.mem_biUnion.mpr ⟨i, hiK, Finset.mem_image.mpr ⟨P', hP', rfl⟩⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hrx
        · exact hxP' j hj'

/-- Filter-to-`biUnion` inclusion: every `x ∈ X_a` with `twoWidthX > k` lies in the intersection
`⋂_{i ∈ P} rectX i` for some `P ∈ alg2Paths rectX rectY ψ T k X_a Y_a`. -/
theorem highWidthX_subset_biUnion_alg2Paths {R α β : Type} [LinearOrder R]
    [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (k : Nat) (X_a : Finset α) (Y_a : Finset β)
    (hcov_all : ∀ y ∈ Y_a, CoversSliceY rectX rectY ψ T X_a y ψ) :
    X_a.filter (fun x => k < twoWidthX rectX rectY ψ T Y_a x) ⊆
      (alg2Paths rectX rectY ψ T k X_a Y_a).biUnion
        (fun P => X_a.filter (fun x => ∀ i ∈ P, x ∈ rectX i)) := by
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hxX, hgt⟩
  obtain ⟨P, hP, hxP⟩ := exists_alg2Path_of_twoWidthX_gt rectX rectY ψ T k X_a Y_a hcov_all x hxX hgt
  exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨hxX, hxP⟩⟩

end Alg2Tree

/-- **Counterexample Demonstrating Necessity of Maximal Clause Rectangles:**
With arbitrary proper monochromatic subrectangles `M₁, M₂ ⊊ R_{C₀}` of a single clause `C₀`,
two disjoint `Y`-slices of `R_{C₀}` can be chosen on a length-2 Algorithm 2 path, yielding
distinct rectangles `M₁ ≠ M₂` yet only `|{C₀}| = 1 < 2` distinct underlying clauses. -/
theorem non_maximal_subrect_distinctness_failure :
    ∃ (X_a Y_a : Finset (Fin 2)) (M₁ M₂ : Finset (Fin 2) × Finset (Fin 2)),
      M₁ ≠ M₂ ∧
      M₁.1 ⊆ X_a ∧ M₁.2 ⊆ Y_a ∧ M₂.1 ⊆ X_a ∧ M₂.2 ⊆ Y_a ∧
      M₁.2.Nonempty ∧ M₂.2.Nonempty ∧
      Disjoint M₁.2 M₂.2 ∧
      (Finset.univ.image (fun _ : Fin 2 => (0 : Fin 1))).card = 1 := by
  refine ⟨Finset.univ, Finset.univ, (Finset.univ, {0}), (Finset.univ, {1}), ?_,
    Finset.Subset.refl _, Finset.subset_univ _, Finset.Subset.refl _, Finset.subset_univ _,
    Finset.singleton_nonempty 0, Finset.singleton_nonempty 1, by decide, by decide⟩
  intro h
  have h2 : ({0} : Finset (Fin 2)) = {1} := congrArg Prod.snd h
  have h0 : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := h2 ▸ Finset.mem_singleton_self 0
  simp at h0

/-! ## Section 3: Bipartite Expanders, Projections, and Preimage Upper Bounds -/

/-- A bipartite dependency graph of `φ : IndexedCNF n m` is an `(r, Δ, c_exp)`-expander if every
clause has at most `Δ` variables and every clause subset `S` with `|S| ≤ r` touches at least
`c_exp * |S|` distinct variables. -/
structure IsBipartiteExpander {n m : Nat} (φ : IndexedCNF n m) (r Δ : Nat) (c_exp : ℝ) : Prop where
  -- Left-degree bound: every clause contains at most `Δ` distinct variables.
  deg_le : ∀ i : Fin m, (clauseVars (φ i)).card ≤ Δ
  -- Boundary expansion for all clause sets of size at most `r`.
  expands : ∀ S : Finset (Fin m), S.card ≤ r →
    c_exp * (S.card : ℝ) ≤ ((S.biUnion (fun i => clauseVars (φ i))).card : ℝ)

/-- **Expander `V_x`-Projection Lower Bound (`expander_projX_ge`):**
For an `(r, Δ, (1 - δ / 2) * Δ)`-expander `φ` and a `δ`-good partition `G`, every clause subset
`S ⊆ G.ψ` with `|S| ≤ r` touches at least `(δ / 2) * Δ * |S|` distinct variables in `V_x`. -/
theorem expander_projX_ge {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B) {S : Finset (Fin m)}
    (hS_sub : S ⊆ G.ψ) (hS_le : S.card ≤ r) :
    (δ / 2) * (Δ : ℝ) * (S.card : ℝ) ≤
      ((S.biUnion (fun i => clauseVarsX G.side (φ i))).card : ℝ) := by
  let N := S.biUnion (fun i => clauseVars (φ i))
  let Nx := S.biUnion (fun i => clauseVarsX G.side (φ i))
  let Ny := S.biUnion (fun i => clauseVarsY G.side (φ i))
  have hdisj : Disjoint Nx Ny := by
    rw [Finset.disjoint_left]
    intro v hvx hvy
    rcases Finset.mem_biUnion.mp hvx with ⟨i, _, hvi⟩
    rcases Finset.mem_biUnion.mp hvy with ⟨j, _, hvj⟩
    have h1 := (Finset.mem_filter.mp hvi).2
    have h2 := (Finset.mem_filter.mp hvj).2
    rw [h1] at h2; cases h2
  have hunion : Nx ∪ Ny = N := by
    ext v
    simp only [Nx, Ny, N, Finset.mem_union, Finset.mem_biUnion, clauseVarsX, clauseVarsY,
      Finset.mem_filter]
    constructor
    · rintro (⟨i, hi, hv, _⟩ | ⟨i, hi, hv, _⟩) <;> exact ⟨i, hi, hv⟩
    · rintro ⟨i, hi, hv⟩
      cases G.side v
      · exact Or.inl ⟨i, hi, hv, rfl⟩
      · exact Or.inr ⟨i, hi, hv, rfl⟩
  have hsplit_card : (Nx.card : ℝ) + (Ny.card : ℝ) = (N.card : ℝ) := by
    have hnat : Nx.card + Ny.card = N.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hnat
  have hNy_le : (Ny.card : ℝ) ≤ (1 - δ) * (Δ : ℝ) * (S.card : ℝ) := by
    have hsubadd : (Ny.card : ℝ) ≤ ∑ i ∈ S, ((clauseVarsY G.side (φ i)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : Ny.card ≤ ∑ i ∈ S, (clauseVarsY G.side (φ i)).card)
    have hterm : ∀ i ∈ S, ((clauseVarsY G.side (φ i)).card : ℝ) ≤ (1 - δ) * (Δ : ℝ) := by
      intro i hiS
      have hdeg := hexp.deg_le i
      have hsum := card_clauseVarsX_add_Y G.side (φ i)
      have hXge := G.psi_x_deg i (hS_sub hiS)
      have hsum_r : ((clauseVarsX G.side (φ i)).card : ℝ) +
          ((clauseVarsY G.side (φ i)).card : ℝ) ≤ (Δ : ℝ) := by
        exact_mod_cast (hsum.trans_le hdeg)
      linarith
    calc (Ny.card : ℝ)
        ≤ ∑ i ∈ S, ((clauseVarsY G.side (φ i)).card : ℝ) := hsubadd
      _ ≤ ∑ _i ∈ S, (1 - δ) * (Δ : ℝ) := Finset.sum_le_sum hterm
      _ = (1 - δ) * (Δ : ℝ) * (S.card : ℝ) := by simp [mul_comm]
  have hN_ge : (1 - δ / 2) * (Δ : ℝ) * (S.card : ℝ) ≤ (N.card : ℝ) := hexp.expands S hS_le
  linarith

/-- **Expander `V_y`-Projection Lower Bound (`expander_projY_ge`):**
Symmetric to `expander_projX_ge` for the `V_y`-variable neighborhood `N_y(S)`. -/
theorem expander_projY_ge {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B) {S : Finset (Fin m)}
    (hS_sub : S ⊆ G.ψ) (hS_le : S.card ≤ r) :
    (δ / 2) * (Δ : ℝ) * (S.card : ℝ) ≤
      ((S.biUnion (fun i => clauseVarsY G.side (φ i))).card : ℝ) := by
  let N := S.biUnion (fun i => clauseVars (φ i))
  let Nx := S.biUnion (fun i => clauseVarsX G.side (φ i))
  let Ny := S.biUnion (fun i => clauseVarsY G.side (φ i))
  have hdisj : Disjoint Nx Ny := by
    rw [Finset.disjoint_left]
    intro v hvx hvy
    rcases Finset.mem_biUnion.mp hvx with ⟨i, _, hvi⟩
    rcases Finset.mem_biUnion.mp hvy with ⟨j, _, hvj⟩
    have h1 := (Finset.mem_filter.mp hvi).2
    have h2 := (Finset.mem_filter.mp hvj).2
    rw [h1] at h2; cases h2
  have hunion : Nx ∪ Ny = N := by
    ext v
    simp only [Nx, Ny, N, Finset.mem_union, Finset.mem_biUnion, clauseVarsX, clauseVarsY,
      Finset.mem_filter]
    constructor
    · rintro (⟨i, hi, hv, _⟩ | ⟨i, hi, hv, _⟩) <;> exact ⟨i, hi, hv⟩
    · rintro ⟨i, hi, hv⟩
      cases G.side v
      · exact Or.inl ⟨i, hi, hv, rfl⟩
      · exact Or.inr ⟨i, hi, hv, rfl⟩
  have hsplit_card : (Nx.card : ℝ) + (Ny.card : ℝ) = (N.card : ℝ) := by
    have hnat : Nx.card + Ny.card = N.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hnat
  have hNx_le : (Nx.card : ℝ) ≤ (1 - δ) * (Δ : ℝ) * (S.card : ℝ) := by
    have hsubadd : (Nx.card : ℝ) ≤ ∑ i ∈ S, ((clauseVarsX G.side (φ i)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : Nx.card ≤ ∑ i ∈ S, (clauseVarsX G.side (φ i)).card)
    have hterm : ∀ i ∈ S, ((clauseVarsX G.side (φ i)).card : ℝ) ≤ (1 - δ) * (Δ : ℝ) := by
      intro i hiS
      have hdeg := hexp.deg_le i
      have hsum := card_clauseVarsX_add_Y G.side (φ i)
      have hYge := G.psi_y_deg i (hS_sub hiS)
      have hsum_r : ((clauseVarsX G.side (φ i)).card : ℝ) +
          ((clauseVarsY G.side (φ i)).card : ℝ) ≤ (Δ : ℝ) := by
        exact_mod_cast (hsum.trans_le hdeg)
      linarith
    calc (Nx.card : ℝ)
        ≤ ∑ i ∈ S, ((clauseVarsX G.side (φ i)).card : ℝ) := hsubadd
      _ ≤ ∑ _i ∈ S, (1 - δ) * (Δ : ℝ) := Finset.sum_le_sum hterm
      _ = (1 - δ) * (Δ : ℝ) * (S.card : ℝ) := by simp [mul_comm]
  have hN_ge : (1 - δ / 2) * (Δ : ℝ) * (S.card : ℝ) ≤ (N.card : ℝ) := hexp.expands S hS_le
  linarith

/-- Generic `X`-side Algorithm 2 preimage bound: if every `y ∈ Y_a` is covered by `ψ` with
`twoWidthY ≤ 2 * k`, and every `k`-subset `S ⊆ ψ` has at most `C_path` falsifying `X`-assignments,
then `|{x ∈ X_a | twoWidthX > k}| ≤ (2 * k) ^ k * C_path`. -/
theorem highWidthX_card_le_of_path_bound {R α β : Type} [LinearOrder R]
    [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (k : Nat) (X_a : Finset α) (Y_a : Finset β) (C_path : ℝ)
    (hC_nn : 0 ≤ C_path)
    (hcov_all : ∀ y ∈ Y_a, CoversSliceY rectX rectY ψ T X_a y ψ)
    (hwY : ∀ y ∈ Y_a, twoWidthY rectX rectY ψ T X_a y ≤ 2 * k)
    (hpath_bound : ∀ S : Finset (Fin m), S ⊆ ψ → S.card = k →
      ((X_a.filter (fun x => ∀ i ∈ S, x ∈ rectX i)).card : ℝ) ≤ C_path) :
    ((X_a.filter (fun x => k < twoWidthX rectX rectY ψ T Y_a x)).card : ℝ) ≤
      ((2 * k : Nat) : ℝ) ^ k * C_path := by
  let paths := alg2Paths rectX rectY ψ T k X_a Y_a
  have hsub := highWidthX_subset_biUnion_alg2Paths rectX rectY ψ T k X_a Y_a hcov_all
  have hcard_nat : (X_a.filter (fun x => k < twoWidthX rectX rectY ψ T Y_a x)).card ≤
      ∑ P ∈ paths, (X_a.filter (fun x => ∀ i ∈ P, x ∈ rectX i)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard_r : ((X_a.filter (fun x => k < twoWidthX rectX rectY ψ T Y_a x)).card : ℝ) ≤
      ∑ P ∈ paths, ((X_a.filter (fun x => ∀ i ∈ P, x ∈ rectX i)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hterm : ∀ P ∈ paths, ((X_a.filter (fun x => ∀ i ∈ P, x ∈ rectX i)).card : ℝ) ≤ C_path := by
    intro P hP
    obtain ⟨hScard, hSsub⟩ := alg2Paths_toFinset_card rectX rectY ψ T hP
    have hfilt_eq : X_a.filter (fun x => ∀ i ∈ P, x ∈ rectX i) =
        X_a.filter (fun x => ∀ i ∈ P.toFinset, x ∈ rectX i) := by
      ext x; simp [List.mem_toFinset]
    rw [hfilt_eq]
    exact hpath_bound P.toFinset hSsub hScard
  have hpaths_le : (paths.card : ℝ) ≤ ((2 * k : Nat) : ℝ) ^ k := by
    exact_mod_cast alg2Paths_card_le rectX rectY ψ T (2 * k) k X_a Y_a hcov_all hwY
  calc ((X_a.filter (fun x => k < twoWidthX rectX rectY ψ T Y_a x)).card : ℝ)
      ≤ ∑ P ∈ paths, ((X_a.filter (fun x => ∀ i ∈ P, x ∈ rectX i)).card : ℝ) := hcard_r
    _ ≤ ∑ _P ∈ paths, C_path := Finset.sum_le_sum hterm
    _ = (paths.card : ℝ) * C_path := by simp
    _ ≤ ((2 * k : Nat) : ℝ) ^ k * C_path := mul_le_mul_of_nonneg_right hpaths_le hC_nn

/-- **Symmetric `Y`-side Algorithm 2 Preimage Bound via `OrderDual R` (`highWidthY_card_le_of_path_bound`):**
Obtained directly by applying `highWidthX_card_le_of_path_bound` to the transposed triangle
`T.swap : TriangleOver (OrderDual R) β α`. -/
theorem highWidthY_card_le_of_path_bound {R α β : Type} [LinearOrder R]
    [DecidableEq α] [DecidableEq β] {m : Nat}
    (rectX : Fin m → Finset α) (rectY : Fin m → Finset β) (ψ : Finset (Fin m))
    (T : TriangleOver R α β) (k : Nat) (X_a : Finset α) (Y_a : Finset β) (C_path : ℝ)
    (hC_nn : 0 ≤ C_path)
    (hcov_all : ∀ x ∈ X_a, CoversSliceX rectX rectY ψ T Y_a x ψ)
    (hwX : ∀ x ∈ X_a, twoWidthX rectX rectY ψ T Y_a x ≤ 2 * k)
    (hpath_bound : ∀ S : Finset (Fin m), S ⊆ ψ → S.card = k →
      ((Y_a.filter (fun y => ∀ i ∈ S, y ∈ rectY i)).card : ℝ) ≤ C_path) :
    ((Y_a.filter (fun y => k < twoWidthY rectX rectY ψ T X_a y)).card : ℝ) ≤
      ((2 * k : Nat) : ℝ) ^ k * C_path := by
  have hcov_swap : ∀ x ∈ X_a, CoversSliceY rectY rectX ψ T.swap Y_a x ψ := by
    intro x hx
    unfold CoversSliceY
    refine ⟨(hcov_all x hx).1, fun y hy hmem => ?_⟩
    rcases (hcov_all x hx).2 y hy hmem with ⟨i, hi, hrx, hry⟩
    exact ⟨i, hi, hry, hrx⟩
  have hw_swap : ∀ x ∈ X_a, twoWidthY rectY rectX ψ T.swap Y_a x ≤ 2 * k := by
    intro x hx
    have heq : twoWidthY rectY rectX ψ T.swap Y_a x = twoWidthX rectX rectY ψ T Y_a x := rfl
    rw [heq]
    exact hwX x hx
  exact highWidthX_card_le_of_path_bound rectY rectX ψ T.swap k Y_a X_a C_path hC_nn
    hcov_swap hw_swap hpath_bound

/-- **Algorithm 1 Per-Node Preimage Upper Bound (`peel_preimage_card_le`):**
For every node `t < D.nodes.length` of a `TriangleDAGOver R` solving `IndexedSearchRel φ G.side`,
when `φ` is an `(r, Δ, (1 - δ / 2) * Δ)`-expander, `G : DeltaGoodPartition φ Δ δ B`, and
`1 ≤ k ≤ r`, the total preimage `|μ^{-1}(t)| = |peelEraseX t| + |peelEraseY t|` is bounded by
`2 * (2 * k) ^ k * 2 ^ max(|V_x|, |V_y|) / 2 ^ ((δ / 2) * Δ * k)`. -/
theorem peel_preimage_card_le {R : Type} [LinearOrder R]
    {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B)
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
    {k : Nat} (hk1 : 1 ≤ k) (hkr : k ≤ r) {t : Nat} (ht : t < D.nodes.length) :
    let rectX := fun i : Fin m => clauseRectX G.side (φ i)
    let rectY := fun i : Fin m => clauseRectY G.side (φ i)
    ((peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) +
    ((peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) ≤
      2 * ((2 * k : Nat) : ℝ) ^ k *
        (2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) /
        (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) := by
  intro rectX rectY
  have hcov_all : ∀ idx, (hidx : idx < D.nodes.length) → ∀ x ∈ G.prunedX, ∀ y ∈ G.prunedY,
      (D.nodes[idx]'hidx).tri.mem x y → ∃ i ∈ G.ψ, x ∈ rectX i ∧ y ∈ rectY i :=
    pruned_dag_covered_by_psi G D
  have hleaf_cov : ∀ idx, (hidx : idx < D.nodes.length) →
      ∀ T c, D.nodes[idx]'hidx = .leaf T c →
      ∃ i₀ : Fin m, ∀ x ∈ G.prunedX, ∀ y ∈ G.prunedY, T.mem x y →
        i₀ ∈ G.ψ ∧ x ∈ rectX i₀ ∧ y ∈ rectY i₀ := by
    intro idx hidx T c hnd
    have hs := D.sound idx hidx
    rw [hnd] at hs
    exact ⟨c, fun x hx y hy hmem => pruned_falsified_mem_psi G hx hy (hs x y hmem)⟩
  have hpre := peel_pre_invariant rectX rectY G.ψ hk1 D G.prunedX G.prunedY hleaf_cov hcov_all ht
  have hsub_t := peelState_subset_init rectX rectY G.ψ k D G.prunedX G.prunedY t
  let X_t := (peelState rectX rectY G.ψ k D G.prunedX G.prunedY t).1
  let Y_t := (peelState rectX rectY G.ψ k D G.prunedX G.prunedY t).2
  let T_t := (D.nodes[t]'ht).tri
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) := by positivity
  -- X-side preimage bound:
  have hX_ub : ((peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) ≤
      ((2 * k : Nat) : ℝ) ^ k *
        ((2 : ℝ) ^ (xVars G.side).card / (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) := by
    have heq : peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t =
        X_t.filter (fun x => k < twoWidthX rectX rectY G.ψ T_t Y_t x) := by
      simp [peelEraseX, ht, X_t, Y_t, T_t]
    rw [heq]
    apply highWidthX_card_le_of_path_bound rectX rectY G.ψ T_t k X_t Y_t
      ((2 : ℝ) ^ (xVars G.side).card / (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) (by positivity)
    · intro y hy
      exact ⟨Finset.Subset.refl _, fun x hx hmem =>
        hcov_all t ht x (hsub_t.1 hx) y (hsub_t.2 hy) hmem⟩
    · exact hpre.2
    · intro S hSsub hScard
      have hproj := expander_projX_ge hexp G hSsub (by omega)
      rw [hScard] at hproj
      have hinj := card_falsifying_set_X_le φ G.side S
      have hfilt_le : (X_t.filter (fun x => ∀ i ∈ S, x ∈ rectX i)).card ≤
          (Finset.univ.filter (fun x : XDom G.side => ∀ i ∈ S, x ∈ rectX i)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hmul_r : (2 : ℝ) ^ (S.biUnion (fun i => clauseVarsX G.side (φ i))).card *
          ((X_t.filter (fun x => ∀ i ∈ S, x ∈ rectX i)).card : ℝ) ≤
          (2 : ℝ) ^ (xVars G.side).card := by
        exact_mod_cast le_trans (Nat.mul_le_mul_left _ hfilt_le) hinj
      have hpow_le : (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) ≤
          (2 : ℝ) ^ (S.biUnion (fun i => clauseVarsX G.side (φ i))).card := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hproj
      have hmul2 : (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) *
          ((X_t.filter (fun x => ∀ i ∈ S, x ∈ rectX i)).card : ℝ) ≤
          (2 : ℝ) ^ (xVars G.side).card :=
        le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hmul_r
      rw [le_div_iff₀ h2pos]
      linarith
  -- Y-side preimage bound via `OrderDual R` symmetry:
  have hY_ub : ((peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) ≤
      ((2 * k : Nat) : ℝ) ^ k *
        ((2 : ℝ) ^ (yVars G.side).card / (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) := by
    have hsubY := peelEraseY_subset_pre rectX rectY G.ψ k D G.prunedX G.prunedY hcov_all ht
    have hle_pre : ((peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) ≤
        ((Y_t.filter (fun y => k < twoWidthY rectX rectY G.ψ T_t X_t y)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubY
    refine le_trans hle_pre ?_
    apply highWidthY_card_le_of_path_bound rectX rectY G.ψ T_t k X_t Y_t
      ((2 : ℝ) ^ (yVars G.side).card / (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) (by positivity)
    · intro x hx
      exact ⟨Finset.Subset.refl _, fun y hy hmem =>
        hcov_all t ht x (hsub_t.1 hx) y (hsub_t.2 hy) hmem⟩
    · exact hpre.1
    · intro S hSsub hScard
      have hproj := expander_projY_ge hexp G hSsub (by omega)
      rw [hScard] at hproj
      have hinj := card_falsifying_set_Y_le φ G.side S
      have hfilt_le : (Y_t.filter (fun y => ∀ i ∈ S, y ∈ rectY i)).card ≤
          (Finset.univ.filter (fun y : YDom G.side => ∀ i ∈ S, y ∈ rectY i)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hmul_r : (2 : ℝ) ^ (S.biUnion (fun i => clauseVarsY G.side (φ i))).card *
          ((Y_t.filter (fun y => ∀ i ∈ S, y ∈ rectY i)).card : ℝ) ≤
          (2 : ℝ) ^ (yVars G.side).card := by
        exact_mod_cast le_trans (Nat.mul_le_mul_left _ hfilt_le) hinj
      have hpow_le : (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) ≤
          (2 : ℝ) ^ (S.biUnion (fun i => clauseVarsY G.side (φ i))).card := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hproj
      have hmul2 : (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) *
          ((Y_t.filter (fun y => ∀ i ∈ S, y ∈ rectY i)).card : ℝ) ≤
          (2 : ℝ) ^ (yVars G.side).card :=
        le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hmul_r
      rw [le_div_iff₀ h2pos]
      linarith
  have hXpow : (2 : ℝ) ^ (xVars G.side).card ≤
      (2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) :=
    pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hYpow : (2 : ℝ) ^ (yVars G.side).card ≤
      (2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have hfac_nn : (0 : ℝ) ≤ ((2 * k : Nat) : ℝ) ^ k := by positivity
  have hX2 : ((2 * k : Nat) : ℝ) ^ k *
      ((2 : ℝ) ^ (xVars G.side).card / (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) ≤
      ((2 * k : Nat) : ℝ) ^ k *
        ((2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) /
          (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hXpow (le_of_lt h2pos)) hfac_nn
  have hY2 : ((2 * k : Nat) : ℝ) ^ k *
      ((2 : ℝ) ^ (yVars G.side).card / (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) ≤
      ((2 * k : Nat) : ℝ) ^ k *
        ((2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) /
          (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hYpow (le_of_lt h2pos)) hfac_nn
  have hcomb :
      ((peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) +
      ((peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) ≤
        2 * (((2 * k : Nat) : ℝ) ^ k *
          ((2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) /
            (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)))) := by
    linarith
  calc ((peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) +
       ((peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ)
      ≤ 2 * (((2 * k : Nat) : ℝ) ^ k *
          ((2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) /
            (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)))) := hcomb
    _ = 2 * ((2 * k : Nat) : ℝ) ^ k *
          (2 : ℝ) ^ (max (xVars G.side).card (yVars G.side).card) /
          (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) := by ring

/-! ## Section 4: Sokolov Theorem 4.1 (Exact Ratio, `10√n`, and Balanced Forms) -/

private theorem max_sub_min_le_abs_diff (a b : Nat) :
    ((max a b : Nat) : ℝ) - ((min a b : Nat) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, min_eq_left h]
    have hr : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
    rw [abs_of_nonpos (by linarith)]
    ring
  · have hlt : b ≤ a := Nat.le_of_not_ge h
    rw [max_eq_left hlt, min_eq_right hlt]
    have hr : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hlt
    rw [abs_of_nonneg (by linarith)]

private theorem two_mul_k_pow_eq_rpow {k : Nat} (hk1 : 1 ≤ k) :
    ((2 * k : Nat) : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * (Real.logb 2 (k : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hbase : ((2 * k : Nat) : ℝ) = (2 : ℝ) ^ (Real.logb 2 (k : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hkpos]
    ring
  rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- **Sokolov Theorem 4.1(a) — Exact Ratio Form (`sokolov24_thm41_exact_ratio`):**
For any `[LinearOrder R]`, `(r, Δ, (1 - δ / 2) * Δ)`-expander `φ`, `δ`-good partition `G` with
balance bound `B : ℝ`, and `1 ≤ k ≤ r` satisfying `20 * k ≤ 9 * 2 ^ (δ * Δ)`, every
`TriangleDAGOver R` solving `IndexedSearchRel φ G.side` satisfies:
1. `(9 / 40) * 2 ^ ((δ / 2) * Δ * k - B) / (2 * k) ^ k ≤ D.size`; and
2. `(9 / 40) * 2 ^ (k * (Δ * δ / 2 - log₂ k - 1) - B) ≤ D.size`. -/
theorem sokolov24_thm41_exact_ratio {R : Type} [LinearOrder R]
    {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B)
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
    {k : Nat} (hk1 : 1 ≤ k) (hkr : k ≤ r)
    (hk_small : 20 * (k : ℝ) ≤ 9 * (2 : ℝ) ^ (δ * (Δ : ℝ))) :
    (9 / 40 : ℝ) * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) / ((2 * k : Nat) : ℝ) ^ k ≤
        (D.size : ℝ) ∧
    (9 / 40 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * ((Δ : ℝ) * δ / 2 - Real.logb 2 (k : ℝ) - 1) - B) ≤
        (D.size : ℝ) := by
  let rectX := fun i : Fin m => clauseRectX G.side (φ i)
  let rectY := fun i : Fin m => clauseRectY G.side (φ i)
  let m₀ := min (xVars G.side).card (yVars G.side).card
  let M₀ := max (xVars G.side).card (yVars G.side).card
  have hdom := peel_domain_real_lb G D hk_small
  have hsum_ub :
      (∑ t ∈ Finset.range D.nodes.length,
        (((peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) +
         ((peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ))) ≤
      (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * (2 : ℝ) ^ M₀ /
        (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) := by
    calc (∑ t ∈ Finset.range D.nodes.length,
            (((peelEraseX rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ) +
             ((peelEraseY rectX rectY G.ψ k D G.prunedX G.prunedY t).card : ℝ)))
        ≤ ∑ _t ∈ Finset.range D.nodes.length,
            (2 * ((2 * k : Nat) : ℝ) ^ k * (2 : ℝ) ^ M₀ /
              (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) := by
          apply Finset.sum_le_sum
          intro t ht
          exact peel_preimage_card_le hexp G D hk1 hkr (Finset.mem_range.mp ht)
      _ = (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * (2 : ℝ) ^ M₀ /
            (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) := by
          simp [TriangleDAGOver.size]
  have hcomb : (9 / 20 : ℝ) * (2 : ℝ) ^ m₀ ≤
      (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * (2 : ℝ) ^ M₀ /
        (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) := le_trans hdom hsum_ub
  have hM_sub : (M₀ : ℝ) - (m₀ : ℝ) ≤ B := by
    dsimp only [M₀, m₀]
    rw [max_sub_min_le_abs_diff]
    exact G.balance
  have hpow_ratio : (2 : ℝ) ^ M₀ ≤ (2 : ℝ) ^ m₀ * (2 : ℝ) ^ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m₀ := by positivity
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) := by positivity
  have h2k_pos : (0 : ℝ) < ((2 * k : Nat) : ℝ) ^ k := by positivity
  have hcomb2 : (9 / 20 : ℝ) * (2 : ℝ) ^ m₀ ≤
      (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * ((2 : ℝ) ^ m₀ * (2 : ℝ) ^ B) /
        (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) := by
    refine le_trans hcomb ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_right _ (le_of_lt h2e_pos)
    have hnn : (0 : ℝ) ≤ 2 * ((2 * k : Nat) : ℝ) ^ k := by positivity
    exact mul_le_mul_of_nonneg_left hpow_ratio hnn
  have hpart1 :
      (9 / 40 : ℝ) * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) / ((2 * k : Nat) : ℝ) ^ k ≤
        (D.size : ℝ) := by
    have hsub_pow : (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) =
        (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) / (2 : ℝ) ^ B :=
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _
    rw [hsub_pow, div_le_iff₀ h2k_pos]
    have hmul : (9 / 20 : ℝ) * (2 : ℝ) ^ m₀ * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) ≤
        (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * ((2 : ℝ) ^ m₀ * (2 : ℝ) ^ B)) := by
      have h1 := mul_le_mul_of_nonneg_right hcomb2 (le_of_lt h2e_pos)
      have hrhs : (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * ((2 : ℝ) ^ m₀ * (2 : ℝ) ^ B) /
            (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ))) *
          (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) =
          (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * ((2 : ℝ) ^ m₀ * (2 : ℝ) ^ B)) := by
        field_simp [ne_of_gt h2e_pos]
      linarith
    have hcancel : (9 / 40 : ℝ) * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) ≤
        (D.size : ℝ) * ((2 * k : Nat) : ℝ) ^ k * (2 : ℝ) ^ B := by
      have hdiv : (9 / 20 : ℝ) * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) ≤
          (D.size : ℝ) * (2 * ((2 * k : Nat) : ℝ) ^ k * (2 : ℝ) ^ B) := by
        nlinarith [h2m_pos]
      linarith
    have hdivB : (9 / 40 : ℝ) * ((2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ)) / (2 : ℝ) ^ B) ≤
        (D.size : ℝ) * ((2 * k : Nat) : ℝ) ^ k := by
      rw [mul_div_assoc', div_le_iff₀ h2B_pos]
      linarith
    exact hdivB
  refine ⟨hpart1, ?_⟩
  have hlog_eq :
      (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) / ((2 * k : Nat) : ℝ) ^ k =
      (2 : ℝ) ^ ((k : ℝ) * ((Δ : ℝ) * δ / 2 - Real.logb 2 (k : ℝ) - 1) - B) := by
    rw [two_mul_k_pow_eq_rpow hk1, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [← hlog_eq, ← mul_div_assoc]
  exact hpart1

private theorem twenty_k_le_nine_two_pow {k : Nat} {X : ℝ}
    (hX : 16 ≤ X) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (X / 8)) :
    20 * (k : ℝ) ≤ 9 * (2 : ℝ) ^ X := by
  have hpow : (2 : ℝ) ^ (X / 8) * (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ X := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h4] at hpow
  nlinarith

private theorem absorb_const_factor {k : Nat} {X : ℝ}
    (hk2 : 2 ≤ k) (hX : 16 ≤ X) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (X / 8)) :
    80 * ((2 * k : Nat) : ℝ) ^ k ≤ 9 * (2 : ℝ) ^ ((k : ℝ) * X / 4) := by
  by_cases hk4 : 4 ≤ k
  · have h2k : ((2 * k : Nat) : ℝ) ≤ (2 : ℝ) ^ (1 + X / 8) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      linarith
    have h2k_pow : ((2 * k : Nat) : ℝ) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) * (1 + X / 8)) := by
      have h1 : ((2 * k : Nat) : ℝ) ^ k ≤ ((2 : ℝ) ^ (1 + X / 8)) ^ k :=
        pow_le_pow_left₀ (by positivity) h2k k
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + X / 8)) k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      simpa [mul_comm] using h1
    have hexp_ge4 : (4 : ℝ) ≤ (k : ℝ) * (X / 8 - 1) := by
      have hk4r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have h1 : (1 : ℝ) ≤ X / 8 - 1 := by linarith
      nlinarith
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (X / 8 - 1)) := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h24]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge4
    have h80 : (80 : ℝ) ≤ 9 * (2 : ℝ) ^ ((k : ℝ) * (X / 8 - 1)) := by linarith
    calc 80 * ((2 * k : Nat) : ℝ) ^ k
        ≤ (9 * (2 : ℝ) ^ ((k : ℝ) * (X / 8 - 1))) * (2 : ℝ) ^ ((k : ℝ) * (1 + X / 8)) :=
          mul_le_mul h80 h2k_pow (by positivity) (by positivity)
      _ = 9 * ((2 : ℝ) ^ ((k : ℝ) * (X / 8 - 1)) * (2 : ℝ) ^ ((k : ℝ) * (1 + X / 8))) := by ring
      _ = 9 * (2 : ℝ) ^ ((k : ℝ) * (X / 8 - 1) + (k : ℝ) * (1 + X / 8)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = 9 * (2 : ℝ) ^ ((k : ℝ) * X / 4) := by congr 2; ring
  · have hk_cases : k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl
    · have hpow : (256 : ℝ) ≤ (2 : ℝ) ^ (((2 : Nat) : ℝ) * X / 4) := by
        have h28 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
        rw [h28]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
      norm_num at hpow ⊢
      linarith
    · have hpow : (4096 : ℝ) ≤ (2 : ℝ) ^ (((3 : Nat) : ℝ) * X / 4) := by
        have h212 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) := by norm_num
        rw [h212]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
      norm_num at hpow ⊢
      linarith

/-- **Sokolov Theorem 4.1(b) — Absorbed Constant Form for Arbitrary Balance `B`
(`sokolov24_thm41_general_balance`):**
When `2 ≤ k ≤ r`, `(k : ℝ) ≤ 2 ^ (Δ * δ / 8)`, and `16 ≤ Δ * δ`, the `(9 / 40)` factor is
absorbed completely, yielding `2 ^ (k * Δ * δ / 4 - B) ≤ D.size` (and `2 ^ (k * Δ * δ / 4) ≤ D.size`
whenever `B ≤ 1`). -/
theorem sokolov24_thm41_general_balance {R : Type} [LinearOrder R]
    {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B)
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
    {k : Nat} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (hΔδ : 16 ≤ (Δ : ℝ) * δ)
    (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) :
    (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) ≤ (D.size : ℝ) := by
  have hk_small : 20 * (k : ℝ) ≤ 9 * (2 : ℝ) ^ (δ * (Δ : ℝ)) := by
    rw [mul_comm δ (Δ : ℝ)]
    exact twenty_k_le_nine_two_pow hΔδ hk_le
  have hbase := (sokolov24_thm41_exact_ratio hexp G D (by omega) hkr hk_small).1
  have habs := absorb_const_factor hk2 hΔδ hk_le
  have h2k_pos : (0 : ℝ) < ((2 * k : Nat) : ℝ) ^ k := by positivity
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hsplit : (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) =
      (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) * (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hstep : (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) ≤
      (9 / 40 : ℝ) * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) / ((2 * k : Nat) : ℝ) ^ k := by
    rw [hsplit, le_div_iff₀ h2k_pos]
    have h40 : 40 * ((2 * k : Nat) : ℝ) ^ k ≤ 9 * (2 : ℝ) ^ ((k : ℝ) * ((Δ : ℝ) * δ) / 4) := by
      linarith [h2k_pos]
    have h40' : ((2 * k : Nat) : ℝ) ^ k ≤ (9 / 40 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) := by
      have heq : (k : ℝ) * ((Δ : ℝ) * δ) / 4 = (k : ℝ) * (Δ : ℝ) * δ / 4 := by ring
      rw [heq] at h40
      linarith
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) := by positivity
    calc (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) * ((2 * k : Nat) : ℝ) ^ k
        ≤ (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) *
            ((9 / 40 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4)) :=
          mul_le_mul_of_nonneg_left h40' hnn
      _ = (9 / 40 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) *
            (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B)) := by ring
  exact le_trans hstep hbase

/-- **Exact-Balanced `B ≤ 1` Theorem 4.1 (`sokolov24_thm41_unit_balance`):**
When the `δ`-good partition has balance `||V_x| - |V_y|| ≤ 1` (achieved by exact-balanced
partitions `|V_x| = ⌊n / 2⌋`), the `2 ^ (-1)` balance factor is ALSO absorbed into `(9 / 80)`,
giving the clean unpenalized lower bound `2 ^ (k * Δ * δ / 4) ≤ D.size`! -/
theorem sokolov24_thm41_unit_balance {R : Type} [LinearOrder R]
    {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ} (hB1 : B ≤ 1)
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B)
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
    {k : Nat} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (hΔδ : 16 ≤ (Δ : ℝ) * δ)
    (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) :
    (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) ≤ (D.size : ℝ) := by
  have hk_small : 20 * (k : ℝ) ≤ 9 * (2 : ℝ) ^ (δ * (Δ : ℝ)) := by
    rw [mul_comm δ (Δ : ℝ)]
    exact twenty_k_le_nine_two_pow hΔδ hk_le
  have hbase := (sokolov24_thm41_exact_ratio hexp G D (by omega) hkr hk_small).1
  have habs := absorb_const_factor hk2 hΔδ hk_le
  have h2k_pos : (0 : ℝ) < ((2 * k : Nat) : ℝ) ^ k := by positivity
  have hsplit : (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) ≥
      (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) * ((2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) / 2) := by
    have h1 : (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) * ((2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) / 2) =
        (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - 1) := by
      have hdiv2 : (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) / 2 =
          (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - 1) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [hdiv2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hstep : (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) ≤
      (9 / 40 : ℝ) * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) / ((2 * k : Nat) : ℝ) ^ k := by
    rw [le_div_iff₀ h2k_pos]
    have h80' : ((2 * k : Nat) : ℝ) ^ k ≤
        (9 / 40 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) / 2) := by
      have heq : (k : ℝ) * ((Δ : ℝ) * δ) / 4 = (k : ℝ) * (Δ : ℝ) * δ / 4 := by ring
      rw [heq] at habs
      linarith
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) := by positivity
    calc (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) * ((2 * k : Nat) : ℝ) ^ k
        ≤ (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) *
            ((9 / 40 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) / 2)) :=
          mul_le_mul_of_nonneg_left h80' hnn
      _ = (9 / 40 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) *
            ((2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) / 2)) := by ring
      _ ≤ (9 / 40 : ℝ) * (2 : ℝ) ^ ((δ / 2) * (Δ : ℝ) * (k : ℝ) - B) :=
          mul_le_mul_of_nonneg_left hsplit (by norm_num)
  exact le_trans hstep hbase

/-- **Sokolov Theorem 4.1(c) — Original `10 * √n` Balance Statement (`sokolov24_thm41_sqrt_balance`):**
Instantiation at `B = 10 * Real.sqrt n`, giving both the exact ratio bound and Sokolov's headline
`2 ^ (k * Δ * δ / 4 - 10 * √n) ≤ D.size`. -/
theorem sokolov24_thm41_sqrt_balance {R : Type} [LinearOrder R]
    {n m r Δ : Nat} {φ : IndexedCNF n m} {δ : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ (10 * Real.sqrt (n : ℝ)))
    (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m) (IndexedSearchRel φ G.side))
    {k : Nat} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (hΔδ : 16 ≤ (Δ : ℝ) * δ)
    (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) :
    (9 / 40 : ℝ) *
        (2 : ℝ) ^ ((k : ℝ) * ((Δ : ℝ) * δ / 2 - Real.logb 2 (k : ℝ) - 1) - 10 * Real.sqrt (n : ℝ)) ≤
      (D.size : ℝ) ∧
    (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - 10 * Real.sqrt (n : ℝ)) ≤ (D.size : ℝ) := by
  have hk_small : 20 * (k : ℝ) ≤ 9 * (2 : ℝ) ^ (δ * (Δ : ℝ)) := by
    rw [mul_comm δ (Δ : ℝ)]
    exact twenty_k_le_nine_two_pow hΔδ hk_le
  exact ⟨(sokolov24_thm41_exact_ratio hexp G D (by omega) hkr hk_small).2,
    sokolov24_thm41_general_balance hexp G D hk2 hkr hΔδ hk_le⟩

/-- **Semantic Cutting Planes Deterministic Lower Bound (`sokolov24_thm41_semCP_lb`):**
Combining Sokolov Lemma A.3 (`semCPProof_to_indexedTriangleDAGOver`) with Theorem 4.1 gives both
the general `B`-balance and exact-balanced `B ≤ 1` lower bounds on every `SemCPProof φ.toCNF`. -/
theorem sokolov24_thm41_semCP_lb {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B)
    {k : Nat} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (hΔδ : 16 ≤ (Δ : ℝ) * δ)
    (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8))
    (π : SemCPProof φ.toCNF) :
    (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) ≤ (π.size : ℝ) ∧
    (B ≤ 1 → (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) ≤ (π.size : ℝ)) := by
  obtain ⟨D, hsz⟩ := semCPProof_to_indexedTriangleDAGOver φ π G.side
  rw [← hsz]
  exact ⟨sokolov24_thm41_general_balance hexp G D hk2 hkr hΔδ hk_le,
    fun hB1 => sokolov24_thm41_unit_balance hB1 hexp G D hk2 hkr hΔδ hk_le⟩

/-- **Syntactic Cutting Planes Deterministic Lower Bound (`sokolov24_thm41_cp_lb`):**
Direct bridge to live `PNP.BoundedDepthFregeAndInterpolation.CPProof φ.toCNF`. -/
theorem sokolov24_thm41_cp_lb {n m r Δ : Nat} {φ : IndexedCNF n m} {δ B : ℝ}
    (hexp : IsBipartiteExpander φ r Δ ((1 - δ / 2) * (Δ : ℝ)))
    (G : DeltaGoodPartition φ Δ δ B)
    {k : Nat} (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (hΔδ : 16 ≤ (Δ : ℝ) * δ)
    (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8))
    (ρ : CPProof φ.toCNF) :
    (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4 - B) ≤ (ρ.size : ℝ) ∧
    (B ≤ 1 → (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) ≤ (ρ.size : ℝ)) := by
  have h := sokolov24_thm41_semCP_lb hexp G hk2 hkr hΔδ hk_le (cpProofToSemCPProof ρ)
  simpa [cpProofToSemCPProof_size] using h

end PNP.Sokolov24BottleneckCountingLB
