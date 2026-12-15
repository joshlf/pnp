/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FioriniP13FlowPathEFCore

/-!
# Matching Extended Formulation Bounds and `[FP13-E2..E3]` (Fiorini & Pashkovich 2013/2015)

This module formalizes Sections 4.1 and 4.2 of Samuel Fiorini and Kanstantsin Pashkovich,
*"Uncapacitated flow-based extended formulations"*, *Mathematical Programming* **153**(2):331–346
(2015, `doi:10.1007/s10107-015-0862-9`, `arXiv:1306.3119`), entirely over `ℚ` and `ℕ`:

1. **Matching Polytopes & `0/1` Vertex Realization (`Section 1`):**
   - `bipPMPoly n` (bipartite perfect matching polytope of `K_{n,n}`) and `pmPoly n` (complete
     graph perfect matching polytope of `K_n`), plus `convexHull_face_eq_filter` and
     `stPath_realizes_binary_vertex`.
2. **Bipartite `K_{n,n}` Lower & Upper Bounds (`Section 2`, Theorem 6, `[FP13-E2]`):**
   - `thm6_bipartite_pm_lower_bound`: every uncapacitated flow-based extended formulation of
     `bipPMPoly n` (`n ≥ 1`) uses at least `n.choose (n / 2)` arcs (hence `≥ 2^n / (n + 1)`).
   - `thm6_bipartite_pm_upper_bound`: explicit subset network `bipUBNet n` realizing `bipPMPoly n`
     with `n * 2 ^ (n - 1)` arcs.
   - `fp13_e2_bipartite_erratum_witness`: explicit `[FP13-E2]` witness refuting the literal
     crossing-arc bound `(n₁/2)! ((2n-n₁)/2)!` at `(n, n₁, n₂) = (4, 2, 4)` (`6 > 4`) and showing
     odd-`n` parity (`n = 3`) empties middle-layer nodes while crossing arcs stay bounded.
3. **Complete `K_{2m}` Lower & Upper Bounds (`Section 3`, Theorem 7, `[FP13-E3]`):**
   - `thm7_complete_pm_lower_bound`: face reduction (`Lemma 5`) + projection onto `K_{m,m}` gives
     `|A| ≥ m.choose (m / 2)` (`≥ 2^m / (m + 1)`) for any flow-based EF of `pmPoly (2 * m)`.
   - `thm7_complete_pm_upper_bound`: explicit `fib (2 * m + 1)`-node subset network with at most
     `(2 * m)^2 * fib (2 * m + 1)` arcs and pure-`ℕ` bound `(fib (n + 1))^200 ≤ 2^(139 * n)`.
   - `fp13_e3_odd_and_bounds_witness`: explicit `[FP13-E3]` witness for odd-`n` empty polytopes
     (`pmPoly (2 * m + 1) = ∅`) and pure-`ℕ` bounds.
-/

namespace PNP.FioriniP13MatchingEFBoundsCore

open scoped Matrix BigOperators
open PNP.FioriniP13FlowPathEFCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Matching Polytopes, Face Filtering, and `0/1` Realization -/

section MatchingPolytopes

/-- Explicit coordinate bijection `(Fin n × Fin n) ≃ Fin (n * n)`. -/
def bipIdx (n : ℕ) : (Fin n × Fin n) ≃ Fin (n * n) :=
  match n with
  | 0 =>
    { toFun := fun p => p.1.elim0
      invFun := fun k => k.elim0
      left_inv := fun p => p.1.elim0
      right_inv := fun k => k.elim0 }
  | m + 1 =>
    { toFun := fun p => ⟨p.1.val * (m + 1) + p.2.val, by
        have h1 : p.1.val + 1 ≤ m + 1 := p.1.isLt
        have h2 : p.1.val * (m + 1) + (m + 1) = (p.1.val + 1) * (m + 1) := by ring
        nlinarith [p.2.isLt, Nat.mul_le_mul_right (m + 1) h1]⟩
      invFun := fun k =>
        (⟨k.val / (m + 1), Nat.div_lt_of_lt_mul k.isLt⟩,
         ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
      left_inv := fun p => by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only
          rw [Nat.mul_comm p.1.val (m + 1), Nat.mul_add_div (Nat.succ_pos m),
            Nat.div_eq_of_lt p.2.isLt, add_zero]
        · dsimp only
          rw [Nat.mul_comm p.1.val (m + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      right_inv := fun k => Fin.ext (by
        dsimp only
        rw [Nat.mul_comm (k.val / (m + 1)) (m + 1), Nat.div_add_mod]) }

/-- Characteristic vector of a permutation `σ : Equiv.Perm (Fin n)` as a `K_{n,n}` PM. -/
def chiBipPM {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n * n) → ℚ :=
  fun k => if ((bipIdx n).symm k).2 = σ ((bipIdx n).symm k).1 then 1 else 0

/-- Evaluation of `chiBipPM σ` at coordinate `bipIdx n (u, w)`. -/
@[simp]
theorem chiBipPM_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (u w : Fin n) :
    chiBipPM σ (bipIdx n (u, w)) = if w = σ u then 1 else 0 := by
  simp only [chiBipPM, Equiv.symm_apply_apply]

/-- Distinct permutations give distinct characteristic vectors `chiBipPM`. -/
theorem chiBipPM_inj {n : ℕ} : Function.Injective (chiBipPM (n := n)) := by
  intro σ₁ σ₂ h
  ext u
  have hval := congrFun h (bipIdx n (u, σ₂ u))
  simp only [chiBipPM_apply, ↓reduceIte] at hval
  by_contra hne
  have hne' : σ₂ u ≠ σ₁ u := fun hc => hne (congrArg Fin.val hc).symm
  simp [hne'] at hval

/-- Bipartite perfect matching polytope of `K_{n,n}` in `ℚ^{n^2}`. -/
def bipPMPoly (n : ℕ) : Set (Fin (n * n) → ℚ) :=
  convexHull ℚ (Set.range (chiBipPM (n := n)))

/-- Helper: `{x : Fin d → ℚ | ∀ j, 0 ≤ x j ∧ x j ≤ 1}` is convex. -/
private theorem unitCube_convex (d : ℕ) : Convex ℚ {x : Fin d → ℚ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := by
  intro x hx y hy a b ha hb hab j
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1)
  · calc a * x j + b * y j ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha)
          (mul_le_mul_of_nonneg_left (hy j).2 hb)
      _ = 1 := by linarith

/-- Every point in `bipPMPoly n` lies in `[0, 1]^{n^2}`. -/
theorem bipPMPoly_le_one (n : ℕ) :
    ∀ x ∈ bipPMPoly n, ∀ j : Fin (n * n), 0 ≤ x j ∧ x j ≤ 1 := by
  refine convexHull_min ?_ (unitCube_convex (n * n))
  rintro _ ⟨σ, rfl⟩ j
  dsimp only [chiBipPM]; split_ifs <;> norm_num

/-- Nonnegativity of `bipPMPoly n`. -/
theorem bipPMPoly_nonneg (n : ℕ) : ∀ x ∈ bipPMPoly n, ∀ j : Fin (n * n), 0 ≤ x j :=
  fun x hx j => (bipPMPoly_le_one n x hx j).1

/-- Boundedness of `bipPMPoly n`. -/
theorem bipPMPoly_bounded (n : ℕ) : IsBounded (bipPMPoly n) :=
  ⟨1, fun x hx j => abs_le.mpr ⟨by linarith [(bipPMPoly_le_one n x hx j).1],
    (bipPMPoly_le_one n x hx j).2⟩⟩

/-- Nonemptiness of `bipPMPoly n` (witnessed by `Equiv.refl (Fin n)`). -/
theorem bipPMPoly_nonempty (n : ℕ) : (bipPMPoly n).Nonempty :=
  ⟨chiBipPM (Equiv.refl (Fin n)), subset_convexHull ℚ _ ⟨Equiv.refl _, rfl⟩⟩

/-- Undirected simple edge in the complete graph `K_n` (non-diagonal unordered pair). -/
abbrev KEdge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Injecting `KEdge n` into `Fin n × Fin n` via `(min', max')`, yielding `|KEdge n| ≤ n^2`. -/
theorem card_kEdge_le (n : ℕ) : Fintype.card (KEdge n) ≤ n * n := by
  let f : KEdge n → Fin n × Fin n := fun e => by
    have hne : e.1.toFinset.Nonempty := by
      refine Sym2.ind (fun a b => ?_) e.1
      exact ⟨a, by simp⟩
    exact (e.1.toFinset.min' hne, e.1.toFinset.max' hne)
  have hf : Function.Injective f := by
    intro e₁ e₂ h
    apply Subtype.ext
    have hrec : ∀ e : KEdge n, s((f e).1, (f e).2) = e.1 := fun e => by
      rcases e with ⟨e_sym, he_nd⟩
      induction e_sym using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.IsDiag] using he_nd
        have hmem1 : (f ⟨s(a, b), he_nd⟩).1 = a ∨ (f ⟨s(a, b), he_nd⟩).1 = b := by
          have := Finset.min'_mem s(a, b).toFinset (⟨a, by simp⟩)
          simpa using this
        have hmem2 : (f ⟨s(a, b), he_nd⟩).2 = a ∨ (f ⟨s(a, b), he_nd⟩).2 = b := by
          have := Finset.max'_mem s(a, b).toFinset (⟨a, by simp⟩)
          simpa using this
        have hlt : (f ⟨s(a, b), he_nd⟩).1 < (f ⟨s(a, b), he_nd⟩).2 := by
          rcases lt_or_gt_of_ne hab with h1 | h2
          · have ha_le : (f ⟨s(a, b), he_nd⟩).1 ≤ a := Finset.min'_le _ a (by simp)
            have hb_ge : b ≤ (f ⟨s(a, b), he_nd⟩).2 := Finset.le_max' _ b (by simp)
            exact lt_of_le_of_lt ha_le (lt_of_lt_of_le h1 hb_ge)
          · have hb_le : (f ⟨s(a, b), he_nd⟩).1 ≤ b := Finset.min'_le _ b (by simp)
            have ha_ge : a ≤ (f ⟨s(a, b), he_nd⟩).2 := Finset.le_max' _ a (by simp)
            exact lt_of_le_of_lt hb_le (lt_of_lt_of_le h2 ha_ge)
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exfalso; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
        · dsimp only; rw [h1, h2]
        · dsimp only; rw [h1, h2, Sym2.eq_swap]
        · exfalso; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
    rw [← hrec e₁, ← hrec e₂, h]
  calc Fintype.card (KEdge n)
      ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective f hf
    _ = n * n := by simp [Fintype.card_prod]

private theorem kEdge_toFinset_card {n : ℕ} (e : KEdge n) : e.1.toFinset.card = 2 := by
  rcases e with ⟨es, hnd⟩
  induction es using Sym2.ind with
  | _ x y =>
    rw [show s(x, y).toFinset = ({x, y} : Finset (Fin n)) from by ext z; simp]
    exact Finset.card_pair (by simpa [Sym2.IsDiag] using hnd : x ≠ y)

/-- Predicate for a perfect matching `M : Finset (KEdge n)` on `K_n`. -/
def IsPerfectMatching {n : ℕ} (M : Finset (KEdge n)) : Prop :=
  ∀ u : Fin n, ∃! e ∈ M, u ∈ e.1

/-- Characteristic vector of a perfect matching `M` on `K_n`. -/
noncomputable def chiPM {n : ℕ} (M : Finset (KEdge n)) : Fin (Fintype.card (KEdge n)) → ℚ :=
  fun j => if (Fintype.equivFin (KEdge n)).symm j ∈ M then 1 else 0

/-- Perfect matching polytope `pmPoly n` of `K_n` in `ℚ^{|E(K_n)|}`. -/
def pmPoly (n : ℕ) : Set (Fin (Fintype.card (KEdge n)) → ℚ) :=
  convexHull ℚ {x : Fin (Fintype.card (KEdge n)) → ℚ |
    ∃ M : Finset (KEdge n), IsPerfectMatching M ∧ x = chiPM M}

/-- Every point in `pmPoly n` lies in `[0, 1]^{|E|}`. -/
theorem pmPoly_le_one (n : ℕ) :
    ∀ x ∈ pmPoly n, ∀ j : Fin (Fintype.card (KEdge n)), 0 ≤ x j ∧ x j ≤ 1 := by
  refine convexHull_min ?_ (unitCube_convex _)
  rintro _ ⟨M, _, rfl⟩ j
  dsimp only [chiPM]; split_ifs <;> norm_num

/-- Nonnegativity of `pmPoly n`. -/
theorem pmPoly_nonneg (n : ℕ) :
    ∀ x ∈ pmPoly n, ∀ j : Fin (Fintype.card (KEdge n)), 0 ≤ x j :=
  fun x hx j => (pmPoly_le_one n x hx j).1

/-- Boundedness of `pmPoly n`. -/
theorem pmPoly_bounded (n : ℕ) : IsBounded (pmPoly n) :=
  ⟨1, fun x hx j => abs_le.mpr ⟨by linarith [(pmPoly_le_one n x hx j).1],
    (pmPoly_le_one n x hx j).2⟩⟩

/-- Every even `K_{2m}` has a nonempty perfect matching polytope. -/
theorem pmPoly_nonempty_even (m : ℕ) : (pmPoly (2 * m)).Nonempty := by
  let mkEdge : Fin m → KEdge (2 * m) := fun i =>
    ⟨s(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩),
     by simp [Sym2.IsDiag, Fin.ext_iff]⟩
  let M : Finset (KEdge (2 * m)) := Finset.univ.image mkEdge
  refine ⟨chiPM M, subset_convexHull ℚ _ ⟨M, fun u => ?_, rfl⟩⟩
  let iu : Fin m := ⟨u.val / 2, by omega⟩
  refine ⟨mkEdge iu, ⟨Finset.mem_image.mpr ⟨iu, Finset.mem_univ iu, rfl⟩, ?_⟩, ?_⟩
  · dsimp only [iu]; simp only [mkEdge, Sym2.mem_iff, Fin.ext_iff]
    omega
  · intro e ⟨heM, hue⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heM
    simp only [mkEdge, Sym2.mem_iff, Fin.ext_iff] at hue
    congr 1; exact Fin.ext (by dsimp only [iu]; omega)

/-- Exposing a face `{x ∈ convexHull ℚ S | c ⬝ᵥ x = δ}` equals `convexHull ℚ {s ∈ S | c ⬝ᵥ s = δ}`
whenever `c ⬝ᵥ s ≤ δ` for all `s ∈ S`. -/
theorem convexHull_face_eq_filter {d : ℕ} (S : Set (Fin d → ℚ)) (c : Fin d → ℚ) (δ : ℚ)
    (hvalid : ∀ s ∈ S, c ⬝ᵥ s ≤ δ) :
    {x ∈ convexHull ℚ S | c ⬝ᵥ x = δ} = convexHull ℚ {s ∈ S | c ⬝ᵥ s = δ} := by
  apply Set.Subset.antisymm
  · intro x ⟨hx, hcx⟩
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
    have hcm : t.centerMass w z = ∑ i ∈ t, w i • z i := by
      simp [Finset.centerMass, hw1]
    rw [hcm] at hcx ⊢
    have hnonneg : ∀ i ∈ t, 0 ≤ w i * (δ - c ⬝ᵥ z i) := fun i hi =>
      mul_nonneg (hw0 i hi) (by linarith [hvalid (z i) (hzS i hi)])
    have hsum0 : ∑ i ∈ t, w i * (δ - c ⬝ᵥ z i) = 0 := by
      have hdot : ∑ i ∈ t, w i * (c ⬝ᵥ z i) = δ := by
        calc ∑ i ∈ t, w i * (c ⬝ᵥ z i)
            = c ⬝ᵥ (∑ i ∈ t, w i • z i) := by
              rw [dotProduct_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
          _ = δ := hcx
      calc ∑ i ∈ t, w i * (δ - c ⬝ᵥ z i)
          = (∑ i ∈ t, w i) * δ - ∑ i ∈ t, w i * (c ⬝ᵥ z i) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 1 * δ - δ := by rw [hw1, hdot]
        _ = 0 := by ring
    have hzero := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum0
    let t' := t.filter fun i => w i ≠ 0
    have ht'_sum1 : ∑ i ∈ t', w i = 1 := by
      rw [← hw1, Finset.sum_filter_of_ne]; intro i _ h0; exact h0
    have hcm' : ∑ i ∈ t, w i • z i = ∑ i ∈ t', w i • z i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
      have hwi : w i = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hi, hne⟩)
      simp [hwi]
    rw [hcm']
    refine (convex_convexHull ℚ _).sum_mem (fun i hi => hw0 i (Finset.mem_filter.mp hi).1)
      ht'_sum1 (fun i hi => subset_convexHull ℚ _ ?_)
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hti : i ∈ t := (Finset.mem_filter.mp hi).1
    have hmul0 := hzero i hti
    rcases mul_eq_zero.mp hmul0 with hw_zero | hsub_zero
    · exact absurd hw_zero hwi
    · exact ⟨hzS i hti, by linarith⟩
  · refine convexHull_min (fun s ⟨hs, hcs⟩ => ⟨subset_convexHull ℚ _ hs, hcs⟩) ?_
    refine Convex.inter (convex_convexHull ℚ S) fun x hx y hy a b ha hb hab => ?_
    change c ⬝ᵥ (a • x + b • y) = δ
    change c ⬝ᵥ x = δ at hx
    change c ⬝ᵥ y = δ at hy
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx, hy]
    calc a * δ + b * δ = (a + b) * δ := by ring
      _ = δ := by rw [hab, one_mul]

/-- Any `0/1` point `v ∈ P ⊆ [0, 1]^d` with an acyclic `s-t` path extension `(N, π)` is
realized by a single simple `s-t` path `σ` (`π (chiWalk σ) = v`). -/
theorem stPath_realizes_binary_vertex {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP01 : ∀ x ∈ P, ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1)
    {N : DiNet V A} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)}
    (hEF : IsSTPathEF P N π) {v : Fin d → ℚ} (hv : v ∈ P)
    (hv01 : ∀ j : Fin d, v j = 0 ∨ v j = 1) :
    ∃ σ : List A, IsDirWalk N N.source N.sink σ ∧ σ.Nodup ∧
      (∀ a ∈ σ, N.head a ≠ N.source ∧ N.tail a ≠ N.sink) ∧ π (chiWalk σ) = v := by
  have hv_img := hv
  rw [← hEF.2] at hv_img
  rcases hv_img with ⟨φ, hφ, hπφ⟩
  obtain ⟨pc, cc, ps, lam, cs, _, hps, hlam, hlsum, hcs, _, hdecomp⟩ :=
    flow_decomp_paths_cycles N (2 * Fintype.card A + 1) φ hφ.1 hφ.2.1
      (by rw [hφ.2.2]; norm_num)
      (by have := Finset.card_le_univ (Finset.univ.filter fun a => φ a ≠ 0)
          split_ifs <;> omega)
  have hcc0 : cc = 0 := by
    by_contra hne
    obtain ⟨w, hw_ne, hw_walk⟩ := hcs ⟨0, Nat.pos_of_ne_zero hne⟩
    exact hEF.1 (cs ⟨0, Nat.pos_of_ne_zero hne⟩) w hw_ne hw_walk
  subst hcc0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hdecomp
  rw [hφ.2.2] at hlsum
  have hpc_pos : 0 < pc := by
    by_contra h0
    have hpc0 : pc = 0 := by omega
    subst hpc0
    simp at hlsum
  let j₀ : Fin pc := ⟨0, hpc_pos⟩
  have hy_mem : ∀ j : Fin pc, π (chiWalk (ps j)) ∈ P := fun j => by
    rw [← hEF.2]; exact ⟨chiWalk (ps j), chiWalk_mem_flowPoly (hps j).1, rfl⟩
  refine ⟨ps j₀, (hps j₀).1, (hps j₀).2.1, (hps j₀).2.2, ?_⟩
  ext e
  have hdot_e : ∑ j : Fin pc, lam j * π (chiWalk (ps j)) e = v e := by
    have hπ_sum := congrFun hπφ e
    rw [hdecomp, map_sum] at hπ_sum
    simpa [Finset.sum_apply, map_smul, smul_eq_mul] using hπ_sum
  rcases hv01 e with hv0 | hv1
  · rw [hv0] at hdot_e ⊢
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin pc)), 0 ≤ lam j * π (chiWalk (ps j)) e :=
      fun j _ => mul_nonneg (le_of_lt (hlam j)) (hP01 _ (hy_mem j) e).1
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot_e j₀ (Finset.mem_univ j₀)
    rcases mul_eq_zero.mp hzero with hl0 | hy0
    · exact absurd hl0 (ne_of_gt (hlam j₀))
    · exact hy0
  · rw [hv1] at hdot_e ⊢
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin pc)),
        0 ≤ lam j * (1 - π (chiWalk (ps j)) e) := fun j _ =>
      mul_nonneg (le_of_lt (hlam j)) (by linarith [(hP01 _ (hy_mem j) e).2])
    have hsum0 : ∑ j : Fin pc, lam j * (1 - π (chiWalk (ps j)) e) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hlsum, hdot_e, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j₀ (Finset.mem_univ j₀)
    rcases mul_eq_zero.mp hzero with hl0 | hsub0
    · exact absurd hl0 (ne_of_gt (hlam j₀))
    · linarith

end MatchingPolytopes

/-! ## Section 2: Bipartite `K_{n,n}` Lower & Upper Bounds (`Theorem 6`, `[FP13-E2]`) -/

section Theorem6

/-- Vertex-degree linear functional `degVec n x` on `K_{n,n}` (`x : Fin n ⊕ Fin n`). -/
def degVec (n : ℕ) (x : Fin n ⊕ Fin n) : Fin (n * n) → ℚ :=
  fun k => match x with
  | Sum.inl u => if ((bipIdx n).symm k).1 = u then 1 else 0
  | Sum.inr w => if ((bipIdx n).symm k).2 = w then 1 else 0

/-- Every vertex in `K_{n,n}` has degree `1` in every bipartite perfect matching. -/
theorem degVec_dot_bipPMPoly (n : ℕ) (x : Fin n ⊕ Fin n) :
    ∀ y ∈ bipPMPoly n, degVec n x ⬝ᵥ y = 1 := by
  refine convexHull_min ?_ (fun a ha b hb s t hs ht hst => ?_)
  · rintro _ ⟨σ, rfl⟩
    change ∑ i, degVec n x i * chiBipPM σ i = 1
    rw [← Equiv.sum_comp (bipIdx n)]
    cases x with
    | inl u =>
      simp only [degVec, chiBipPM, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single (σ u)]
        · simp
        · intro w _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u' _ hu'; exact Finset.sum_eq_zero fun w _ => by simp [hu']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | inr w =>
      simp only [degVec, chiBipPM, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single w]
      · rw [Finset.sum_eq_single (σ.symm w)]
        · simp
        · intro u _ hu
          have hne : w ≠ σ u := fun heq => hu (by rw [heq, Equiv.symm_apply_apply])
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro w' _ hw'; exact Finset.sum_eq_zero fun u _ => by simp [hw']
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · change degVec n x ⬝ᵥ (s • a + t • b) = 1
    change degVec n x ⬝ᵥ a = 1 at ha
    change degVec n x ⬝ᵥ b = 1 at hb
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ha, hb]
    calc s * 1 + t * 1 = s + t := by ring
      _ = 1 := hst

/-- Counting lemma for permutations stabilizing `(S₁, T₁)`, `(S₂, T₂)` (`S₁ ⊆ S₂`) and
fixing `S₂ \ S₁`: at most `|S₁|! * (n - |S₂|)!` permutations satisfy these conditions. -/
theorem card_perm_stabilizing {n : ℕ} (S₁ S₂ T₁ T₂ : Finset (Fin n)) (f₀ : Fin n → Fin n)
    (_hS₁₂ : S₁ ⊆ S₂) (F : Finset (Equiv.Perm (Fin n)))
    (hF : ∀ σ ∈ F, (∀ u, u ∈ S₁ ↔ σ u ∈ T₁) ∧ (∀ u, u ∈ S₂ ↔ σ u ∈ T₂) ∧
      (∀ u ∈ S₂ \ S₁, σ u = f₀ u)) :
    F.card ≤ S₁.card.factorial * (n - S₂.card).factorial := by
  by_cases hEmpty : F = ∅
  · simp [hEmpty]
  obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let P₁ := Equiv.Perm {u : Fin n // u ∈ S₁}
  let P₂ := Equiv.Perm {u : Fin n // u ∉ S₂}
  have hstab : ∀ σ ∈ F, (∀ u, u ∈ S₁ ↔ (σ₀⁻¹ * σ) u ∈ S₁) ∧
      (∀ u, u ∈ S₂ ↔ (σ₀⁻¹ * σ) u ∈ S₂) ∧ (∀ u ∈ S₂ \ S₁, (σ₀⁻¹ * σ) u = u) := by
    intro σ hσ
    have hσ₀_s := hF σ₀ hσ₀
    have hσ_s := hF σ hσ
    refine ⟨fun u => ?_, fun u => ?_, fun u hu => ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      have hinv : σ₀ (σ₀⁻¹ (σ u)) = σ u := by simp
      rw [hσ_s.1 u, hσ₀_s.1 (σ₀⁻¹ (σ u)), hinv]
    · simp only [Equiv.Perm.mul_apply]
      have hinv : σ₀ (σ₀⁻¹ (σ u)) = σ u := by simp
      rw [hσ_s.2.1 u, hσ₀_s.2.1 (σ₀⁻¹ (σ u)), hinv]
    · simp only [Equiv.Perm.mul_apply]
      rw [hσ_s.2.2 u hu, ← hσ₀_s.2.2 u hu]
      simp
  let mkPerm₁ : ∀ σ ∈ F, P₁ := fun σ hσ =>
    let π := σ₀⁻¹ * σ
    { toFun := fun u => ⟨π u.1, ((hstab σ hσ).1 u.1).mp u.2⟩
      invFun := fun u => ⟨π⁻¹ u.1, by
        have h := ((hstab σ hσ).1 (π⁻¹ u.1)).mpr
        have hpi : ∀ (f : Equiv.Perm (Fin n)) (x : Fin n), f (f⁻¹ x) = x := fun f x => by simp
        rw [hpi] at h
        exact h u.2⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }
  let mkPerm₂ : ∀ σ ∈ F, P₂ := fun σ hσ =>
    let π := σ₀⁻¹ * σ
    { toFun := fun u => ⟨π u.1, mt ((hstab σ hσ).2.1 u.1).mpr u.2⟩
      invFun := fun u => ⟨π⁻¹ u.1, fun hc => u.2 (by
        have h := ((hstab σ hσ).2.1 (π⁻¹ u.1)).mp hc
        have hpi : ∀ (f : Equiv.Perm (Fin n)) (x : Fin n), f (f⁻¹ x) = x := fun f x => by simp
        rw [hpi] at h
        exact h)⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }
  let g : {σ : Equiv.Perm (Fin n) // σ ∈ F} → P₁ × P₂ :=
    fun σ => (mkPerm₁ σ.1 σ.2, mkPerm₂ σ.1 σ.2)
  have hginj : Function.Injective g := by
    intro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq
    apply Subtype.ext
    have hmul : σ₀⁻¹ * σ₁ = σ₀⁻¹ * σ₂ := by
      refine Equiv.ext fun u => ?_
      by_cases hu₁ : u ∈ S₁
      · have he1 := congrArg (fun p : P₁ × P₂ => (p.1 ⟨u, hu₁⟩).1) heq
        dsimp only [g, mkPerm₁] at he1
        exact he1
      · by_cases hu₂ : u ∈ S₂
        · have hu12 : u ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr ⟨hu₂, hu₁⟩
          have h1 := (hstab σ₁ hσ₁).2.2 u hu12
          have h2 := (hstab σ₂ hσ₂).2.2 u hu12
          exact h1.trans h2.symm
        · have he2 := congrArg (fun p : P₁ × P₂ => (p.2 ⟨u, hu₂⟩).1) heq
          dsimp only [g, mkPerm₂] at he2
          exact he2
    exact mul_left_cancel hmul
  have hcard1 : Fintype.card P₁ = S₁.card.factorial := by
    rw [Fintype.card_perm, Fintype.card_coe]
  have hcard2 : Fintype.card P₂ = (n - S₂.card).factorial := by
    rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  calc F.card
      = Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ F} := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (P₁ × P₂) := Fintype.card_le_of_injective g hginj
    _ = Fintype.card P₁ * Fintype.card P₂ := Fintype.card_prod _ _
    _ = S₁.card.factorial * (n - S₂.card).factorial := by rw [hcard1, hcard2]

/-- **Theorem 6 Lower Bound (Fiorini–Pashkovich 2013/2015, `§4.1`, `[FP13-E2]`):** Any
uncapacitated flow-based extended formulation of `bipPMPoly n` (`n ≥ 1`) has at least
`n.choose (n / 2)` arcs. -/
theorem thm6_bipartite_pm_lower_bound {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (n : ℕ) (hn : 1 ≤ n)
    {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (n * n) → ℚ)}
    (hEF : IsUncapFlowEF (bipPMPoly n) N k π) :
    n.choose (n / 2) ≤ Fintype.card A := by
  classical
  obtain ⟨V', A', _, _, _, _, N', π', hST, hnn, _, _, hcard_le⟩ :=
    lemma3_acyclic_extension (bipPMPoly_nonneg n) (bipPMPoly_nonempty n)
      (bipPMPoly_bounded n) hEF
  let canSink : V' → Prop := fun v => ∃ q : List A', IsDirWalk N' v N'.sink q
  have hpot_ex : ∃ pot : V' → (Fin n ⊕ Fin n) → ℚ,
      ∀ (v : V'), canSink v → ∀ (p : List A'), IsDirWalk N' N'.source v p →
        ∀ x : Fin n ⊕ Fin n, degVec n x ⬝ᵥ π' (chiWalk p) = pot v x := by
    have hx : ∀ (x : Fin n ⊕ Fin n) (v : V'), ∃ ε : ℚ,
        canSink v → ∀ (p : List A'), IsDirWalk N' N'.source v p →
          degVec n x ⬝ᵥ π' (chiWalk p) = ε := fun x v => by
      by_cases hv : canSink v
      · obtain ⟨ε, hε⟩ := lemma4_path_potential hST (degVec_dot_bipPMPoly n x) hv
        exact ⟨ε, fun _ => hε⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose pot hpot using hx
    exact ⟨fun v x => pot x v, fun v hv p hp x => hpot x v hv p hp⟩
  obtain ⟨pot, hpot⟩ := hpot_ex
  let suppL : V' → Finset (Fin n) := fun v => Finset.univ.filter fun u => 0 < pot v (Sum.inl u)
  let suppR : V' → Finset (Fin n) := fun v => Finset.univ.filter fun w => 0 < pot v (Sum.inr w)
  let suppSz : V' → ℕ := fun v => (suppL v).card + (suppR v).card
  have hrealize : ∀ σ : Equiv.Perm (Fin n),
      ∃ p : List A', IsDirWalk N' N'.source N'.sink p ∧ p.Nodup ∧
        π' (chiWalk p) = chiBipPM σ := fun σ => by
    obtain ⟨p, hp, hnd, _, hπp⟩ := stPath_realizes_binary_vertex (bipPMPoly_le_one n) hST
      (subset_convexHull ℚ _ ⟨σ, rfl⟩) (fun j => by dsimp [chiBipPM]; split_ifs <;> simp)
    exact ⟨p, hp, hnd, hπp⟩
  have hcan_src : canSink N'.source := by
    obtain ⟨p, hp, _⟩ := hrealize (Equiv.refl (Fin n))
    exact ⟨p, hp⟩
  have hpot_src : ∀ x, pot N'.source x = 0 := fun x => by
    rw [← hpot N'.source hcan_src [] rfl x, chiWalk_nil, map_zero, dotProduct_zero]
  have hsupp_src : suppSz N'.source = 0 := by
    have hL0 : suppL N'.source = ∅ := Finset.eq_empty_of_forall_notMem fun u hu => by
      simp [suppL, hpot_src] at hu
    have hR0 : suppR N'.source = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by
      simp [suppR, hpot_src] at hw
    simp [suppSz, hL0, hR0]
  have hpot_sink : ∀ x, pot N'.sink x = 1 := fun x => by
    obtain ⟨p, hp, _, hπp⟩ := hrealize (Equiv.refl (Fin n))
    rw [← hpot N'.sink ⟨[], rfl⟩ p hp x, hπp]
    exact degVec_dot_bipPMPoly n x _ (subset_convexHull ℚ _ ⟨Equiv.refl _, rfl⟩)
  have hsupp_sink : suppSz N'.sink = 2 * n := by
    have hLu : suppL N'.sink = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u => by
      simp [suppL, hpot_sink]
    have hRu : suppR N'.sink = Finset.univ := Finset.eq_univ_iff_forall.mpr fun w => by
      simp [suppR, hpot_sink]
    simp [suppSz, hLu, hRu, Fintype.card_fin]; omega
  have hsplit_eq : ∀ {σ : Equiv.Perm (Fin n)} {p₁ p₂ : List A'} {v : V'},
      IsDirWalk N' N'.source v p₁ → IsDirWalk N' v N'.sink p₂ →
      π' (chiWalk (p₁ ++ p₂)) = chiBipPM σ →
      (∀ x, 0 ≤ pot v x) ∧ (∀ u : Fin n, pot v (Sum.inl u) = pot v (Sum.inr (σ u))) := by
    intro σ p₁ p₂ v hp₁ hp₂ hπ_tot
    have hcan : canSink v := ⟨p₂, hp₂⟩
    have hle_tot : ∀ k : Fin (n * n), 0 ≤ π' (chiWalk p₁) k ∧
        π' (chiWalk p₁) k ≤ chiBipPM σ k := fun k => by
      have hp1_nn := nonneg_of_isNonnegProj hnn (chiWalk_nonneg p₁) k
      have hp2_nn := nonneg_of_isNonnegProj hnn (chiWalk_nonneg p₂) k
      have hadd : π' (chiWalk p₁) k + π' (chiWalk p₂) k = chiBipPM σ k := by
        have htot := congrFun hπ_tot k
        rw [chiWalk_append, map_add, Pi.add_apply] at htot
        exact htot
      exact ⟨hp1_nn, by linarith⟩
    refine ⟨fun x => ?_, fun u => ?_⟩
    · rw [← hpot v hcan p₁ hp₁ x]
      exact Finset.sum_nonneg fun k _ => mul_nonneg
        (by cases x <;> dsimp [degVec] <;> split_ifs <;> norm_num) (hle_tot k).1
    · rw [← hpot v hcan p₁ hp₁ (Sum.inl u), ← hpot v hcan p₁ hp₁ (Sum.inr (σ u))]
      simp only [dotProduct, degVec]
      simp_rw [← Equiv.sum_comp (bipIdx n), Equiv.symm_apply_apply]
      have hsumL : ∑ p : Fin n × Fin n,
          (if p.1 = u then (1 : ℚ) else 0) * π' (chiWalk p₁) (bipIdx n p) =
          π' (chiWalk p₁) (bipIdx n (u, σ u)) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (σ u)]
          · simp
          · intro w _ hw
            have h0 := (hle_tot (bipIdx n (u, w))).1
            have h1 := (hle_tot (bipIdx n (u, w))).2
            rw [chiBipPM_apply, ite_eq_right_iff.mpr (fun h => absurd h hw)] at h1
            simp [le_antisymm h1 h0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro u' _ hu'; exact Finset.sum_eq_zero fun w _ => by simp [hu']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsumR : ∑ p : Fin n × Fin n,
          (if p.2 = σ u then (1 : ℚ) else 0) * π' (chiWalk p₁) (bipIdx n p) =
          π' (chiWalk p₁) (bipIdx n (u, σ u)) := by
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (σ u)]
        · rw [Finset.sum_eq_single u]
          · simp
          · intro u' _ hu'
            have h0 := (hle_tot (bipIdx n (u', σ u))).1
            have h1 := (hle_tot (bipIdx n (u', σ u))).2
            have hne : σ u ≠ σ u' := fun heq => hu' (σ.injective heq.symm)
            rw [chiBipPM_apply, ite_eq_right_iff.mpr (fun h => absurd h hne)] at h1
            simp [le_antisymm h1 h0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro w _ hw; exact Finset.sum_eq_zero fun u' _ => by simp [hw]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact hsumL.trans hsumR.symm
  let goodArc : A' → Prop := fun a =>
    (∃ p₁, IsDirWalk N' N'.source (N'.tail a) p₁) ∧ canSink (N'.head a) ∧
    (suppSz (N'.tail a) = n ∨ (suppSz (N'.tail a) < n ∧ n < suppSz (N'.head a)))
  let pass : A' → Finset (Equiv.Perm (Fin n)) := fun a =>
    Finset.univ.filter fun σ =>
      ∃ p : List A', IsDirWalk N' N'.source N'.sink p ∧ π' (chiWalk p) = chiBipPM σ ∧ a ∈ p
  have hcover : ∀ σ : Equiv.Perm (Fin n), ∃ a : A', goodArc a ∧ σ ∈ pass a := by
    intro σ
    obtain ⟨p, hp, _, hπp⟩ := hrealize σ
    have hnodes : ∃ i : ℕ, ∃ hi : i ≤ p.length, ∃ v : V',
        IsDirWalk N' N'.source v (p.take i) ∧ IsDirWalk N' v N'.sink (p.drop i) ∧
        suppSz v ≥ n := by
      refine ⟨p.length, le_refl _, N'.sink, by simpa using hp,
        by simp; rfl, by rw [hsupp_sink]; omega⟩
    let idx := Nat.find hnodes
    have hidx_spec := Nat.find_spec hnodes
    obtain ⟨hidx_le, v, hv_pre, hv_suf, hv_ge⟩ := hidx_spec
    have hidx_pos : 0 < idx := by
      by_contra h0
      have h0' : idx = 0 := by omega
      have h0_find : Nat.find hnodes = 0 := h0'
      rw [h0_find, List.take_zero] at hv_pre
      cases hv_pre
      rw [hsupp_src] at hv_ge
      omega
    have hprev_lt : idx - 1 < p.length := by omega
    let a := p[idx - 1]'hprev_lt
    have ha_mem : a ∈ p := List.getElem_mem hprev_lt
    obtain ⟨u_prev, hu_pre, hu_suf⟩ : ∃ u_prev : V',
        IsDirWalk N' N'.source u_prev (p.take (idx - 1)) ∧
        IsDirWalk N' u_prev N'.sink (p.drop (idx - 1)) := by
      have : ∀ {m} (hm : m ≤ p.length), ∃ x, IsDirWalk N' N'.source x (p.take m) ∧
          IsDirWalk N' x N'.sink (p.drop m) := fun {m} hm => by
        induction m with
        | zero => exact ⟨N'.source, rfl, hp⟩
        | succ k ih =>
          obtain ⟨x, hx1, hx2⟩ := ih (by omega)
          have hk : k < p.length := by omega
          rw [List.drop_eq_getElem_cons hk] at hx2
          exact ⟨N'.head p[k], by
            rw [List.take_add_one, List.getElem?_eq_getElem hk]
            exact isDirWalk_append hx1 ⟨hx2.1, rfl⟩, hx2.2⟩
      exact this (by omega)
    have hdrop1 : p.drop (idx - 1) = a :: p.drop idx := by
      have h := List.drop_eq_getElem_cons hprev_lt
      simpa [a, Nat.sub_add_cancel hidx_pos] using h
    rw [hdrop1] at hu_suf
    have htail_eq : N'.tail a = u_prev := hu_suf.1
    have hhead_eq : N'.head a = v := by
      have htake_eq : p.take idx = p.take (idx - 1) ++ [a] := by
        have h := List.take_add_one (i := idx - 1) (l := p)
        rw [Nat.sub_add_cancel hidx_pos, List.getElem?_eq_getElem hprev_lt] at h
        exact h
      rw [htake_eq] at hv_pre
      have ha_step : IsDirWalk N' u_prev (N'.head a) [a] := ⟨htail_eq, rfl⟩
      have hd := isDirWalk_append hu_pre ha_step
      have hdet : ∀ (s u v : V') (w : List A'),
          IsDirWalk N' s u w → IsDirWalk N' s v w → u = v := by
        intro s u v w h1 h2
        induction w generalizing s with
        | nil => exact h1.symm.trans h2
        | cons _ _ ih => exact ih _ h1.2 h2.2
      exact hdet N'.source (N'.head a) v (p.take (idx - 1) ++ [a]) hd hv_pre
    have hu_lt : suppSz u_prev < n := by
      by_contra hge
      have hmin := Nat.find_min hnodes (m := idx - 1) (by omega)
      exact hmin ⟨by omega, u_prev, hu_pre, by rw [hdrop1]; exact hu_suf, by omega⟩
    rcases eq_or_lt_of_le hv_ge with hv_eq | hv_gt
    · have hv_ne_sink : v ≠ N'.sink := fun hc => by
        rw [hc, hsupp_sink] at hv_eq; omega
      have hp_suf_ne : p.drop idx ≠ [] := by
        intro hemp
        rw [hemp] at hv_suf
        exact hv_ne_sink hv_suf
      obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hp_suf_ne
      rw [hbs] at hv_suf
      have hb_mem : b ∈ p := by
        have : b ∈ p.drop idx := by rw [hbs]; exact List.mem_cons_self
        exact List.mem_of_mem_drop this
      exact ⟨b, ⟨⟨p.take idx, hv_suf.1 ▸ hv_pre⟩, ⟨bs, hv_suf.2⟩,
        Or.inl (by rw [hv_suf.1, ← hv_eq])⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hπp, hb_mem⟩⟩
    · exact ⟨a, ⟨⟨p.take (idx - 1), htail_eq ▸ hu_pre⟩, ⟨p.drop idx, hhead_eq ▸ hv_suf⟩,
        Or.inr ⟨by rw [htail_eq]; exact hu_lt, by rw [hhead_eq]; exact hv_gt⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hπp, ha_mem⟩⟩
  have hpass_bound : ∀ a : A', goodArc a →
      (pass a).card ≤ (n / 2).factorial * (n - n / 2).factorial := by
    intro a ⟨⟨p₁_ex, hp₁_ex⟩, hcan_hd, hcase⟩
    by_cases hEmpty : pass a = ∅
    · simp [hEmpty]
    obtain ⟨σ₀, hσ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hcross_eq : ∀ σ ∈ pass a,
        (∀ u, u ∈ suppL (N'.tail a) ↔ σ u ∈ suppR (N'.tail a)) ∧
        (∀ u, u ∈ suppL (N'.head a) ↔ σ u ∈ suppR (N'.head a)) ∧
        (∀ u ∈ suppL (N'.head a) \ suppL (N'.tail a), σ u = σ₀ u) := by
      intro σ hσ
      obtain ⟨p, hp, hπp, ha_mem⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨p₁, p₂, hp_app⟩ := List.append_of_mem ha_mem
      have hp_split : ∀ {u v : V'} {l₁ l₂ : List A'}, IsDirWalk N' u v (l₁ ++ l₂) →
          ∃ z, IsDirWalk N' u z l₁ ∧ IsDirWalk N' z v l₂ := by
        intro u v l₁ l₂ hl
        induction l₁ generalizing u with
        | nil => exact ⟨u, rfl, hl⟩
        | cons b bs ih => obtain ⟨z, hz1, hz2⟩ := ih hl.2; exact ⟨z, ⟨hl.1, hz1⟩, hz2⟩
      obtain ⟨z, hz1, hz2⟩ := hp_split (hp_app ▸ hp)
      have hz_tail : z = N'.tail a := hz2.1.symm
      subst hz_tail
      have htot' : π' (chiWalk (p₁ ++ a :: p₂)) = chiBipPM σ := by rw [← hp_app]; exact hπp
      have hsp1 := hsplit_eq hz1 hz2 htot'
      have hsp2 := hsplit_eq (isDirWalk_append hz1 (show IsDirWalk N' (N'.tail a) (N'.head a) [a]
          from ⟨rfl, rfl⟩)) hz2.2
        (by rwa [List.append_assoc, List.singleton_append])
      have hL1 : ∀ u, u ∈ suppL (N'.tail a) ↔ σ u ∈ suppR (N'.tail a) := fun u => by
        simp [suppL, suppR, hsp1.2 u]
      have hL2 : ∀ u, u ∈ suppL (N'.head a) ↔ σ u ∈ suppR (N'.head a) := fun u => by
        simp [suppL, suppR, hsp2.2 u]
      refine ⟨hL1, hL2, fun u hu => ?_⟩
      obtain ⟨hu2, hu1⟩ := Finset.mem_sdiff.mp hu
      have hpot1_0 : pot (N'.tail a) (Sum.inl u) = 0 := by
        have hge0 := hsp1.1 (Sum.inl u)
        by_contra hne
        exact hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hge0 (Ne.symm hne)⟩)
      have hpot2_pos : 0 < pot (N'.head a) (Sum.inl u) := (Finset.mem_filter.mp hu2).2
      have hdiff_pos : 0 < degVec n (Sum.inl u) ⬝ᵥ π' (Pi.single a 1) := by
        have h1 := hpot (N'.tail a) ⟨a :: p₂, hz2⟩ p₁ hz1 (Sum.inl u)
        have h2 := hpot (N'.head a) hcan_hd (p₁ ++ [a]) (isDirWalk_append hz1 ⟨rfl, rfl⟩) (Sum.inl u)
        rw [chiWalk_append, chiWalk_singleton, map_add, dotProduct_add, h1] at h2
        linarith
      obtain ⟨p₀, hp₀, hπp₀, ha₀_mem⟩ := (Finset.mem_filter.mp hσ₀).2
      have hle_σ₀ : ∀ k, 0 ≤ π' (Pi.single a 1) k ∧ π' (Pi.single a 1) k ≤ chiBipPM σ₀ k :=
        fun k => by
          have ha_cnt : (1 : ℚ) ≤ chiWalk p₀ a := by
            have := List.count_pos_iff.mpr ha₀_mem
            simpa [chiWalk] using (Nat.cast_le (α := ℚ)).mpr this
          have hk0 : 0 ≤ π' (Pi.single a 1) k :=
            nonneg_of_isNonnegProj hnn (fun b => by rw [Pi.single_apply]; split_ifs <;> norm_num) k
          have hle_w : π' (Pi.single a 1) k ≤ π' (chiWalk p₀) k := by
            rw [proj_apply_eq_sum, proj_apply_eq_sum]
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases hb : b = a
            · subst hb; simp only [Pi.single_eq_same, mul_one]
              exact le_mul_of_one_le_right (hnn _ _) ha_cnt
            · simp [Pi.single_eq_of_ne hb]
              exact mul_nonneg (hnn _ _) (chiWalk_nonneg _ _)
          rw [hπp₀] at hle_w
          exact ⟨hk0, hle_w⟩
      have hdot_σ₀ : degVec n (Sum.inl u) ⬝ᵥ π' (Pi.single a 1) =
          π' (Pi.single a 1) (bipIdx n (u, σ₀ u)) := by
        simp only [dotProduct, degVec]
        rw [← Equiv.sum_comp (bipIdx n), Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (σ₀ u)]
          · simp
          · intro w _ hw
            have h0 := (hle_σ₀ (bipIdx n (u, w))).1
            have h1 := (hle_σ₀ (bipIdx n (u, w))).2
            rw [chiBipPM_apply, ite_eq_right_iff.mpr (fun h => absurd h hw)] at h1
            simp [le_antisymm h1 h0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro u' _ hu'; exact Finset.sum_eq_zero fun w _ => by simp [hu']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have ha_pos_entry : 0 < π' (Pi.single a 1) (bipIdx n (u, σ₀ u)) := by linarith
      have ha_cnt_p : (1 : ℚ) ≤ chiWalk p a := by
        have := List.count_pos_iff.mpr ha_mem
        simpa [chiWalk] using (Nat.cast_le (α := ℚ)).mpr this
      have hle_σ : π' (Pi.single a 1) (bipIdx n (u, σ₀ u)) ≤ chiBipPM σ (bipIdx n (u, σ₀ u)) := by
        rw [← hπp, proj_apply_eq_sum, proj_apply_eq_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : b = a
        · subst hb; simp only [Pi.single_eq_same, mul_one]
          exact le_mul_of_one_le_right (hnn _ _) ha_cnt_p
        · simp [Pi.single_eq_of_ne hb]; exact mul_nonneg (hnn _ _) (chiWalk_nonneg _ _)
      have hpos_χ : 0 < chiBipPM σ (bipIdx n (u, σ₀ u)) := lt_of_lt_of_le ha_pos_entry hle_σ
      rw [chiBipPM_apply] at hpos_χ
      by_contra hne
      simp only [Ne.symm hne, ↓reduceIte] at hpos_χ
      norm_num at hpos_χ
    obtain ⟨p₀, hp₀, hπp₀, ha₀_mem⟩ := (Finset.mem_filter.mp hσ₀).2
    obtain ⟨p₀₁, p₀₂, hp₀_app⟩ := List.append_of_mem ha₀_mem
    have hp_split₀ : ∀ {u v : V'} {l₁ l₂ : List A'}, IsDirWalk N' u v (l₁ ++ l₂) →
        ∃ z, IsDirWalk N' u z l₁ ∧ IsDirWalk N' z v l₂ := by
      intro u v l₁ l₂ hl
      induction l₁ generalizing u with
      | nil => exact ⟨u, rfl, hl⟩
      | cons b bs ih => obtain ⟨z, hz1, hz2⟩ := ih hl.2; exact ⟨z, ⟨hl.1, hz1⟩, hz2⟩
    obtain ⟨z₀, hz₀1, hz₀2⟩ := hp_split₀ (hp₀_app ▸ hp₀)
    have hz₀_tail : z₀ = N'.tail a := hz₀2.1.symm
    subst hz₀_tail
    have htot₀ : π' (chiWalk (p₀₁ ++ a :: p₀₂)) = chiBipPM σ₀ := by rw [← hp₀_app]; exact hπp₀
    have hsp₀1 := hsplit_eq hz₀1 hz₀2 htot₀
    have hsp₀2 := hsplit_eq (isDirWalk_append hz₀1
        (show IsDirWalk N' (N'.tail a) (N'.head a) [a] from ⟨rfl, rfl⟩)) hz₀2.2
      (by rwa [List.append_assoc, List.singleton_append])
    have hcard_tail : (suppL (N'.tail a)).card = (suppR (N'.tail a)).card :=
      Finset.card_bij (fun u _ => σ₀ u)
        (fun u hu => by simpa [suppL, suppR, hsp₀1.2 u] using hu)
        (fun _ _ _ _ h => σ₀.injective h)
        (fun w hw => ⟨σ₀.symm w, by simpa [suppL, suppR, hsp₀1.2 (σ₀.symm w)] using hw,
          Equiv.apply_symm_apply _ _⟩)
    have hcard_head : (suppL (N'.head a)).card = (suppR (N'.head a)).card :=
      Finset.card_bij (fun u _ => σ₀ u)
        (fun u hu => by simpa [suppL, suppR, hsp₀2.2 u] using hu)
        (fun _ _ _ _ h => σ₀.injective h)
        (fun w hw => ⟨σ₀.symm w, by simpa [suppL, suppR, hsp₀2.2 (σ₀.symm w)] using hw,
          Equiv.apply_symm_apply _ _⟩)
    have hL_sub : suppL (N'.tail a) ⊆ suppL (N'.head a) := fun u hu => by
      simp only [suppL, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have h1 := hpot (N'.tail a) ⟨a :: p₀₂, hz₀2⟩ p₀₁ hz₀1 (Sum.inl u)
      have h2 := hpot (N'.head a) hcan_hd (p₀₁ ++ [a]) (isDirWalk_append hz₀1 ⟨rfl, rfl⟩) (Sum.inl u)
      have hnn_step : 0 ≤ degVec n (Sum.inl u) ⬝ᵥ π' (Pi.single a 1) :=
        Finset.sum_nonneg fun k _ => by
          dsimp [degVec]; split_ifs
          · rw [one_mul]
            exact nonneg_of_isNonnegProj hnn (fun b => by rw [Pi.single_apply]; split_ifs <;> norm_num) k
          · simp
      rw [chiWalk_append, chiWalk_singleton, map_add, dotProduct_add, h1] at h2
      linarith
    rcases hcase with hSz1 | ⟨hSz1_lt, hSz2_gt⟩
    · have hS1_eq : (suppL (N'.tail a)).card = n / 2 := by
        have : suppSz (N'.tail a) = 2 * (suppL (N'.tail a)).card := by
          dsimp [suppSz]; rw [hcard_tail]; ring
        omega
      have hS1_le : n - (suppL (N'.head a)).card ≤ n - n / 2 := by
        have := Finset.card_le_card hL_sub
        omega
      calc (pass a).card
          ≤ (suppL (N'.tail a)).card.factorial * (n - (suppL (N'.head a)).card).factorial :=
            card_perm_stabilizing _ _ _ _ σ₀ hL_sub (pass a) hcross_eq
        _ ≤ (n / 2).factorial * (n - n / 2).factorial :=
            Nat.mul_le_mul (Nat.factorial_le hS1_eq.le) (Nat.factorial_le hS1_le)
    · have hS1_le : (suppL (N'.tail a)).card ≤ n / 2 := by
        have : suppSz (N'.tail a) = 2 * (suppL (N'.tail a)).card := by
          dsimp [suppSz]; rw [hcard_tail]; ring
        omega
      have hS2_le : n - (suppL (N'.head a)).card ≤ n - n / 2 := by
        have : suppSz (N'.head a) = 2 * (suppL (N'.head a)).card := by
          dsimp [suppSz]; rw [hcard_head]; ring
        omega
      calc (pass a).card
          ≤ (suppL (N'.tail a)).card.factorial * (n - (suppL (N'.head a)).card).factorial :=
            card_perm_stabilizing _ _ _ _ σ₀ hL_sub (pass a) hcross_eq
        _ ≤ (n / 2).factorial * (n - n / 2).factorial :=
            Nat.mul_le_mul (Nat.factorial_le hS1_le) (Nat.factorial_le hS2_le)
  have hcov_card : n.factorial ≤
      ∑ a ∈ Finset.univ.filter goodArc, (pass a).card := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆
        (Finset.univ.filter goodArc).biUnion pass := fun σ _ => by
      obtain ⟨a, ha, hσ⟩ := hcover σ
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hσ⟩
    calc n.factorial
        = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
      _ = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := (Finset.card_univ).symm
      _ ≤ ((Finset.univ.filter goodArc).biUnion pass).card := Finset.card_le_card huniv
      _ ≤ ∑ a ∈ Finset.univ.filter goodArc, (pass a).card := Finset.card_biUnion_le
  have htot_bound : n.factorial ≤
      (n / 2).factorial * (n - n / 2).factorial * Fintype.card A' := by
    calc n.factorial
        ≤ ∑ a ∈ Finset.univ.filter goodArc, (pass a).card := hcov_card
      _ ≤ ∑ _a ∈ Finset.univ.filter goodArc,
            ((n / 2).factorial * (n - n / 2).factorial) :=
          Finset.sum_le_sum fun a ha => hpass_bound a (Finset.mem_filter.mp ha).2
      _ = (Finset.univ.filter goodArc).card * ((n / 2).factorial * (n - n / 2).factorial) := by
          simp
      _ ≤ Fintype.card A' * ((n / 2).factorial * (n - n / 2).factorial) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = (n / 2).factorial * (n - n / 2).factorial * Fintype.card A' := Nat.mul_comm _ _
  have hden_pos : 0 < (n / 2).factorial * (n - n / 2).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hchoose_eq : n.choose (n / 2) * ((n / 2).factorial * (n - n / 2).factorial) = n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
    linarith [h]
  have hle_A' : n.choose (n / 2) ≤ Fintype.card A' := by
    nlinarith [hchoose_eq, htot_bound, hden_pos]
  exact le_trans hle_A' hcard_le

/-- Pure-`ℕ` bound `2 ^ n ≤ (n + 1) * n.choose (n / 2)`. -/
theorem two_pow_le_succ_mul_centralBinom (n : ℕ) :
    2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose n]
  calc ∑ m ∈ Finset.range (n + 1), n.choose m
      ≤ ∑ _m ∈ Finset.range (n + 1), n.choose (n / 2) :=
        Finset.sum_le_sum fun m _ => Nat.choose_le_middle m n
    _ = (n + 1) * n.choose (n / 2) := by simp

/-- Exponential form of Theorem 6 (`2 ^ n ≤ (n + 1) * |A|`) for `bipPMPoly n`. -/
theorem thm6_bipartite_pm_pow_lower_bound {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (n : ℕ) (hn : 1 ≤ n)
    {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (n * n) → ℚ)}
    (hEF : IsUncapFlowEF (bipPMPoly n) N k π) :
    2 ^ n ≤ (n + 1) * Fintype.card A :=
  le_trans (two_pow_le_succ_mul_centralBinom n)
    (Nat.mul_le_mul_left (n + 1) (thm6_bipartite_pm_lower_bound n hn hEF))

/-- Arc type of the `n * 2 ^ (n - 1)` subset network for `bipPMPoly n`. -/
abbrev BipUBArc (n : ℕ) : Type := {p : Finset (Fin n) × Fin n // p.2 ∉ p.1}

/-- Subset DAG `bipUBNet n` for `bipPMPoly n` (`n ≥ 1`). -/
def bipUBNet (n : ℕ) (hn : 1 ≤ n) : DiNet (Finset (Fin n)) (BipUBArc n) where
  tail a := a.1.1
  head a := insert a.1.2 a.1.1
  source := ∅
  sink := Finset.univ
  source_ne_sink := by
    intro h
    have h0 : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := by rw [h]; exact Finset.mem_univ _
    exact Finset.notMem_empty _ h0

/-- Linear projection from `bipUBNet n` flows to `ℚ^{n^2}`. -/
def bipUBProj (n : ℕ) : (BipUBArc n → ℚ) →ₗ[ℚ] (Fin (n * n) → ℚ) where
  toFun φ k :=
    let p := (bipIdx n).symm k
    ∑ a : BipUBArc n, if a.1.1.card = p.1.val ∧ a.1.2 = p.2 then φ a else 0
  map_add' φ₁ φ₂ := by
    ext k; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  map_smul' c φ := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

private theorem bipUBNet_isAcyclic (n : ℕ) (hn : 1 ≤ n) : IsAcyclic (bipUBNet n hn) := by
  have hwalk : ∀ {u v : Finset (Fin n)} {w : List (BipUBArc n)},
      IsDirWalk (bipUBNet n hn) u v w → u.card + w.length = v.card := by
    intro u v w hw
    induction w generalizing u with
    | nil => cases hw; simp
    | cons a rest ih =>
      have hcard : ((bipUBNet n hn).head a).card = a.1.1.card + 1 :=
        Finset.card_insert_of_notMem a.2
      have hu : u.card = a.1.1.card := congrArg Finset.card hw.1.symm
      have h2 := ih hw.2
      rw [hcard] at h2
      simp only [List.length_cons]; omega
  intro w v hw_ne hw
  have h := hwalk hw
  cases w with
  | nil => exact absurd rfl hw_ne
  | cons _ _ => simp at h

/-- **Theorem 6 Upper Bound (Fiorini–Pashkovich 2013/2015, `§4.1`):** `bipPMPoly n` (`n ≥ 1`)
admits an `s-t` path extended formulation with exactly `n * 2 ^ (n - 1)` arcs. -/
theorem thm6_bipartite_pm_upper_bound (n : ℕ) (hn : 1 ≤ n) :
    IsSTPathEF (bipPMPoly n) (bipUBNet n hn) (bipUBProj n) ∧
    Fintype.card (BipUBArc n) = n * 2 ^ (n - 1) := by
  have hcard : Fintype.card (BipUBArc n) = n * 2 ^ (n - 1) := by
    have heq : BipUBArc n ≃ Σ w : Fin n, Finset {u : Fin n // u ≠ w} :=
      { toFun := fun a => ⟨a.1.2, Finset.univ.filter fun u => u.1 ∈ a.1.1⟩
        invFun := fun p => ⟨(p.2.map ⟨Subtype.val, Subtype.val_injective⟩, p.1), by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          rintro ⟨⟨u, hu⟩, _, he⟩; exact hu he⟩
        left_inv := fun ⟨⟨S, w⟩, hw⟩ => by
          apply Subtype.ext; simp only [Prod.mk.injEq, and_true]
          ext u; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨⟨v, _⟩, hvS, hveq⟩ => hveq ▸ hvS,
            fun huS => ⟨⟨u, fun h => hw (h ▸ huS)⟩, huS, rfl⟩⟩
        right_inv := fun ⟨w, R⟩ => by
          ext; rfl; simp only [heq_iff_eq]
          ext ⟨u, hu⟩
          simp }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
    have hsub : ∀ w : Fin n, Fintype.card (Finset {u : Fin n // u ≠ w}) = 2 ^ (n - 1) := fun w => by
      rw [Fintype.card_finset, Fintype.card_subtype_compl, Fintype.card_fin]
      have huniq : Fintype.card {x : Fin n // x = w} = 1 := Fintype.card_unique
      rw [huniq]
    simp [hsub]
  refine ⟨⟨bipUBNet_isAcyclic n hn, ?_⟩, hcard⟩
  rw [bipPMPoly, flowPoly_eq_conv_stPaths (bipUBNet_isAcyclic n hn),
    LinearMap.image_convexHull, Set.image_image]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hcard_walk : ∀ {u v : Finset (Fin n)} {w : List (BipUBArc n)},
        IsDirWalk (bipUBNet n hn) u v w → u.card + w.length = v.card ∧
        ∀ k (hk : k < w.length), (w[k]).1.1.card = u.card + k := by
      intro u v w hw
      induction w generalizing u with
      | nil => cases hw; exact ⟨rfl, fun k hk => by simp at hk⟩
      | cons a rest ih =>
        have hinc : ((bipUBNet n hn).head a).card = a.1.1.card + 1 :=
          Finset.card_insert_of_notMem a.2
        obtain ⟨h1, h2⟩ := ih hw.2
        have hua : u = a.1.1 := hw.1.symm
        refine ⟨by rw [hinc, ← hua] at h1; simp only [List.length_cons]; omega, fun k hk => ?_⟩
        cases k with
        | zero => simp [hua]
        | succ k =>
          have h2' := h2 k (by simpa using hk)
          rw [hinc, ← hua] at h2'
          simp only [List.getElem_cons_succ]; omega
    obtain ⟨hlen_add, hcard_k⟩ := hcard_walk hσ
    have hlen_σ : σ.length = n := by
      simp [bipUBNet, Fintype.card_fin] at hlen_add; exact hlen_add
    have hnd_σ := nodup_of_isDirWalk_of_isAcyclic (bipUBNet_isAcyclic n hn) hσ
    let f : Fin n → Fin n := fun i => (σ[i.val]'(by rw [hlen_σ]; exact i.isLt)).1.2
    have hfinj : Function.Injective f := by
      have hmono : ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ σ.length) (hk₂ : k₂ ≤ σ.length), k₁ ≤ k₂ →
          ∀ {z₁ z₂ : Finset (Fin n)},
            IsDirWalk (bipUBNet n hn) ∅ z₁ (σ.take k₁) →
            IsDirWalk (bipUBNet n hn) ∅ z₂ (σ.take k₂) → z₁ ⊆ z₂ := by
        intro k₁ k₂ hk₁ hk₂ hle
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction d with
        | zero =>
          intro z₁ z₂ h1 h2
          clear hcard_k hlen_add hnd_σ
          have heq : z₁ = z₂ := by
            have hgen : ∀ (u : Finset (Fin n)) (l : List (BipUBArc n)) {a b},
                IsDirWalk (bipUBNet n hn) u a l →
                IsDirWalk (bipUBNet n hn) u b l → a = b := by
              intro u l; induction l generalizing u with
              | nil => intro _ _ ha hb; exact ha.symm.trans hb
              | cons c cs ihc =>
                intro a b ha hb
                exact ihc ((bipUBNet n hn).head c) ha.2 hb.2
            exact hgen ∅ (σ.take k₁) h1 h2
          rw [heq]
        | succ d ih =>
          intro z₁ z₂ h1 h2
          have hkd : k₁ + d < σ.length := by omega
          have htake : σ.take (k₁ + (d + 1)) = σ.take (k₁ + d) ++ [σ[k₁ + d]'hkd] := by
            rw [← add_assoc, List.take_add_one, List.getElem?_eq_getElem hkd]; rfl
          rw [htake] at h2
          have hsplit : ∀ {u v : Finset (Fin n)} {l₁ l₂ : List (BipUBArc n)},
              IsDirWalk (bipUBNet n hn) u v (l₁ ++ l₂) →
              ∃ z, IsDirWalk (bipUBNet n hn) u z l₁ ∧ IsDirWalk (bipUBNet n hn) z v l₂ := by
            intro u v l₁ l₂ hl
            induction l₁ generalizing u with
            | nil => exact ⟨u, rfl, hl⟩
            | cons b bs ihs => obtain ⟨z, hz1, hz2⟩ := ihs hl.2; exact ⟨z, ⟨hl.1, hz1⟩, hz2⟩
          obtain ⟨zm, hzm1, hzm2⟩ := hsplit h2
          have hsub_step : zm ⊆ z₂ := by
            rw [← hzm2.1, ← hzm2.2]
            exact Finset.subset_insert _ _
          exact Finset.Subset.trans (ih (by omega) (by omega) h1 hzm1) hsub_step
      have hlt_inj : ∀ i j : Fin n, i.val < j.val → f i = f j → False := fun i j hlt hij => by
        have hi_lt : i.val < σ.length := by rw [hlen_σ]; exact i.isLt
        have hj_lt : j.val < σ.length := by rw [hlen_σ]; exact j.isLt
        have hdrop : ∀ {m} (hm : m ≤ σ.length), ∃ z,
            IsDirWalk (bipUBNet n hn) ∅ z (σ.take m) ∧
            IsDirWalk (bipUBNet n hn) z Finset.univ (σ.drop m) := fun {m} hm => by
          induction m with
          | zero => exact ⟨∅, rfl, hσ⟩
          | succ k ih =>
            obtain ⟨z, hz1, hz2⟩ := ih (by omega)
            have hk : k < σ.length := by omega
            rw [List.drop_eq_getElem_cons hk] at hz2
            exact ⟨(bipUBNet n hn).head (σ[k]'hk), by
              rw [List.take_add_one, List.getElem?_eq_getElem hk]
              exact isDirWalk_append hz1 ⟨hz2.1, rfl⟩, hz2.2⟩
        obtain ⟨zi, hzi1, hzi2⟩ := hdrop (Nat.le_of_lt hi_lt)
        obtain ⟨zj, hzj1, hzj2⟩ := hdrop (Nat.le_of_lt hj_lt)
        rw [List.drop_eq_getElem_cons hi_lt] at hzi2
        rw [List.drop_eq_getElem_cons hj_lt] at hzj2
        have hzi1' : IsDirWalk (bipUBNet n hn) ∅ ((bipUBNet n hn).head (σ[i.val]'hi_lt))
            (σ.take (i.val + 1)) := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi_lt]
          exact isDirWalk_append hzi1 ⟨hzi2.1, rfl⟩
        have hsub_ij : (bipUBNet n hn).head (σ[i.val]'hi_lt) ⊆ zj := by
          apply hmono
          all_goals try exact hzi1'
          all_goals try exact hzj1
          all_goals try exact hlt
          all_goals try exact Nat.succ_le_of_lt hi_lt
          all_goals try exact Nat.le_of_lt hj_lt
        have hmem_head : f i ∈ (bipUBNet n hn).head (σ[i.val]'hi_lt) := by
          simp [bipUBNet, f]
        have hmem_zj : f j ∈ zj := by rw [← hij]; exact hsub_ij hmem_head
        rw [← hzj2.1] at hmem_zj
        exact (σ[j.val]'hj_lt).2 hmem_zj
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd hij (fun h => hlt_inj i j hlt h)
      · exact Fin.ext heq
      · exact absurd hij.symm (fun h => hlt_inj j i hgt h)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨τ, ?_⟩
    ext k
    rcases hpair : (bipIdx n).symm k with ⟨u, w⟩
    have hk_eq : k = bipIdx n (u, w) := by rw [← hpair, Equiv.apply_symm_apply]
    rw [hk_eq, chiBipPM_apply]
    simp only [bipUBProj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
    have hu_mem : σ[u.val]'(by rw [hlen_σ]; exact u.isLt) ∈ σ := List.getElem_mem _
    have hcard_u : (σ[u.val]'(by rw [hlen_σ]; exact u.isLt)).1.1.card = u.val := by
      simpa [bipUBNet] using hcard_k u.val (by rw [hlen_σ]; exact u.isLt)
    rw [Finset.sum_eq_single (σ[u.val]'(by rw [hlen_σ]; exact u.isLt))]
    · simp only [hcard_u, true_and, chiWalk_of_nodup hnd_σ, hu_mem, ↓reduceIte]
      have hτu : τ u = (σ[u.val]'(by rw [hlen_σ]; exact u.isLt)).1.2 := rfl
      rw [hτu]
      by_cases hw_eq : (σ[u.val]'(by rw [hlen_σ]; exact u.isLt)).1.2 = w
      · simp [hw_eq]
      · simp [hw_eq, Ne.symm hw_eq]
    · intro a _ hne
      split_ifs with hc
      · by_cases ha_mem : a ∈ σ
        · exfalso
          obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem ha_mem
          have hcard_j : (σ[j]'hj_lt).1.1.card = j := by
            simpa [bipUBNet] using hcard_k j hj_lt
          rw [hj_eq, hc.1] at hcard_j
          have hj_u : j = u.val := hcard_j.symm
          subst hj_u; exact hne hj_eq.symm
        · rw [chiWalk_of_nodup hnd_σ]; simp [ha_mem]
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rintro ⟨τ, rfl⟩
    let pref' : ℕ → Finset (Fin n) := fun k =>
      (Finset.univ.filter fun j : Fin n => j.val < k).image τ
    have hpref_ins : ∀ (k : ℕ) (hk : k < n),
        pref' (k + 1) = insert (τ ⟨k, hk⟩) (pref' k) := fun k hk => by
      ext y; simp only [pref', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr ⟨j, hlt, rfl⟩
        · exact Or.inl (congrArg τ (Fin.ext heq))
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    have hnot_mem : ∀ (k : ℕ) (hk : k < n), τ ⟨k, hk⟩ ∉ pref' k := fun k hk hc => by
      simp only [pref', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨j, hj, heq⟩ := hc
      have hval : j.val = k := congrArg Fin.val (τ.injective heq)
      omega
    let harcs : ∀ (k : ℕ) (hk : k < n), BipUBArc n := fun k hk =>
      ⟨(pref' k, τ ⟨k, hk⟩), hnot_mem k hk⟩
    let σ : List (BipUBArc n) := List.ofFn fun i : Fin n => harcs i.val i.isLt
    have hwalk : ∀ (m k : ℕ) (hk : k ≤ n), k + m = n →
        IsDirWalk (bipUBNet n hn) (pref' k) Finset.univ (σ.drop k) := by
      intro m
      induction m with
      | zero =>
        intro k hk hsum
        have hkn : k = n := by omega
        rw [List.drop_of_length_le (by simp [σ, hkn])]
        ext w
        simp only [pref', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨τ.symm w, by rw [hkn]; exact (τ.symm w).isLt, Equiv.apply_symm_apply _ _⟩
      | succ m ih =>
        intro k hk hsum
        have hk_lt : k < n := by omega
        have hdrop : σ.drop k = harcs k hk_lt :: σ.drop (k + 1) := by
          have hlen : k < σ.length := by simp [σ]; exact hk_lt
          simpa [σ] using List.drop_eq_getElem_cons hlen
        rw [hdrop]
        refine ⟨rfl, ?_⟩
        have hhead : (bipUBNet n hn).head (harcs k hk_lt) = pref' (k + 1) :=
          (hpref_ins k hk_lt).symm
        rw [hhead]
        exact ih (k + 1) (by omega) (by omega)
    have hσ_walk : IsDirWalk (bipUBNet n hn) (bipUBNet n hn).source (bipUBNet n hn).sink σ := by
      have h0 : pref' 0 = ∅ := by ext y; simp [pref']
      simpa [bipUBNet, h0] using hwalk n 0 (Nat.zero_le n) (zero_add n)
    have hnd_σ := nodup_of_isDirWalk_of_isAcyclic (bipUBNet_isAcyclic n hn) hσ_walk
    have hcard_pref : ∀ (k : ℕ) (hk : k ≤ n), (pref' k).card = k := fun k hk => by
      dsimp only [pref']
      rw [Finset.card_image_of_injective _ τ.injective]
      have hflt : (Finset.univ.filter fun j : Fin n => j.val < k) =
          Finset.univ.filter (fun j : Fin n => j.val < k) := rfl
      have hbij : (Finset.univ.filter fun j : Fin n => j.val < k).card = k := by
        conv_rhs => rw [← Finset.card_fin k]
        refine Finset.card_bij (fun j _ => ⟨j.val, by simp at *; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      exact hbij
    refine ⟨σ, hσ_walk, ?_⟩
    ext idx
    rcases hpair : (bipIdx n).symm idx with ⟨u, w⟩
    have hidx_eq : idx = bipIdx n (u, w) := by rw [← hpair, Equiv.apply_symm_apply]
    rw [hidx_eq, chiBipPM_apply]
    simp only [bipUBProj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
    have hu_mem : harcs u.val u.isLt ∈ σ := List.mem_ofFn.mpr ⟨u, rfl⟩
    have hcu : (harcs u.val u.isLt).1.1.card = u.val := hcard_pref u.val (Nat.le_of_lt u.isLt)
    rw [Finset.sum_eq_single (harcs u.val u.isLt)]
    · simp only [harcs, hcu, true_and, chiWalk_of_nodup hnd_σ, hu_mem, ↓reduceIte]
      by_cases hweq : w = τ u
      · simp [hweq]
      · simp [hweq, Ne.symm hweq]
    · intro a _ hne
      split_ifs with hc
      · by_cases ha_mem : a ∈ σ
        · exfalso
          obtain ⟨j, hj⟩ := List.mem_ofFn.mp ha_mem
          have hcj := hcard_pref j.val (Nat.le_of_lt j.isLt)
          have hca : a.1.1.card = j.val := by rw [← hj]; exact hcj
          rw [hc.1] at hca
          have hju : j = u := Fin.ext hca.symm
          subst hju; exact hne hj.symm
        · rw [chiWalk_of_nodup hnd_σ]; simp [ha_mem]
      · rfl
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **`[FP13-E2]` Erratum Witness (`§4.1` crossing-arc typo & odd-`n` parity):**
1. The literal paper expression `(n₁/2)! ((2n-n₁)/2)!` at `(n, n₁, n₂) = (4, 2, 4)` evaluates
   to `6 > 4 = (n/2)!^2`, whereas the repaired bound `(n₁/2)! ((2n-n₂)/2)!` evaluates to `2 ≤ 4`;
2. When `n = 3` (odd), no middle node satisfies `|supp(ε_v)| = n` (`2 * k ≠ 3`), while every
   crossing arc still obeys `k₁ ! * (3 - k₂)! ≤ (3/2)! * (3 - 3/2)! = 2`. -/
theorem fp13_e2_bipartite_erratum_witness :
    let n := 4
    let n₁ := 2
    let n₂ := 4
    (n₁ / 2).factorial * ((2 * n - n₁) / 2).factorial = 6 ∧
    (n / 2).factorial * (n - n / 2).factorial = 4 ∧
    (n₁ / 2).factorial * ((2 * n - n₂) / 2).factorial ≤
      (n / 2).factorial * (n - n / 2).factorial ∧
    (∀ k : ℕ, 2 * k ≠ 3) ∧
    (∀ k₁ k₂ : ℕ, 2 * k₁ < 3 → 3 < 2 * k₂ → k₂ ≤ 3 →
      k₁.factorial * (3 - k₂).factorial ≤ (3 / 2).factorial * (3 - 3 / 2).factorial) := by
  refine ⟨by decide, by decide, by decide, fun k => by omega, fun k₁ k₂ hk₁ hk₂ hk₂le => ?_⟩
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.factorial_le (by omega))

end Theorem6

/-! ## Section 3: Complete `K_{2m}` Lower & Upper Bounds (`Theorem 7`, `[FP13-E3]`) -/

section Theorem7

/-- **Theorem 7 Lower Bound (Fiorini–Pashkovich 2013/2015, `§4.2`, `[FP13-E3]`):** Every
uncapacitated flow-based extended formulation of `pmPoly (2 * m)` (`m ≥ 1`) uses at least
`m.choose (m / 2)` arcs. -/
theorem thm7_complete_pm_lower_bound {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (m : ℕ) (hm : 1 ≤ m)
    {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (2 * m))) → ℚ)}
    (hEF : IsUncapFlowEF (pmPoly (2 * m)) N k π) :
    m.choose (m / 2) ≤ Fintype.card A := by
  classical
  obtain ⟨V', A', _, _, _, _, N', π', hST, _, _, _, hcard_le⟩ :=
    lemma3_acyclic_extension (pmPoly_nonneg (2 * m)) (pmPoly_nonempty_even m)
      (pmPoly_bounded (2 * m)) hEF
  let eE := Fintype.equivFin (KEdge (2 * m))
  let badEdge : KEdge (2 * m) → Prop := fun e =>
    (∀ u ∈ e.1, u.val < m) ∨ (∀ u ∈ e.1, m ≤ u.val)
  let cBad : Fin (Fintype.card (KEdge (2 * m))) → ℚ := fun j =>
    if badEdge (eE.symm j) then -1 else 0
  have hvalid : ∀ x ∈ pmPoly (2 * m), cBad ⬝ᵥ x ≤ 0 := fun x hx => by
    refine Finset.sum_nonpos fun j _ => ?_
    have hj := pmPoly_nonneg (2 * m) x hx j
    dsimp only [cBad]; split_ifs
    · linarith
    · rw [zero_mul]
  let F_bip : Set (Fin (Fintype.card (KEdge (2 * m))) → ℚ) :=
    {x ∈ pmPoly (2 * m) | cBad ⬝ᵥ x = 0}
  have hface : IsFace (pmPoly (2 * m)) F_bip :=
    ⟨fun _ hx => hx.1, Or.inr ⟨cBad, 0, hvalid, rfl⟩⟩
  let crossEdge : Fin m → Fin m → KEdge (2 * m) := fun u w =>
    ⟨s(⟨u.val, by omega⟩, ⟨m + w.val, by omega⟩), by
      simp [Fin.ext_iff]; omega⟩
  let matchOfPerm : Equiv.Perm (Fin m) → Finset (KEdge (2 * m)) := fun σ =>
    Finset.univ.image fun u : Fin m => crossEdge u (σ u)
  have hmatch_pm : ∀ σ : Equiv.Perm (Fin m), IsPerfectMatching (matchOfPerm σ) := by
    intro σ x
    by_cases hx : x.val < m
    · let u : Fin m := ⟨x.val, hx⟩
      refine ⟨crossEdge u (σ u), ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
      · simp [crossEdge, Sym2.mem_iff, Fin.ext_iff, u]
      · intro e ⟨heM, hxe⟩
        obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp heM
        simp only [crossEdge, Sym2.mem_iff, Fin.ext_iff] at hxe
        rcases hxe with h1 | h2
        · have hu' : u' = u := Fin.ext h1.symm
          rw [hu']
        · exfalso; omega
    · let w : Fin m := ⟨x.val - m, by omega⟩
      let u := σ.symm w
      refine ⟨crossEdge u (σ u), ⟨Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
      · simp [crossEdge, Sym2.mem_iff, Fin.ext_iff, u, w]; omega
      · intro e ⟨heM, hxe⟩
        obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp heM
        simp only [crossEdge, Sym2.mem_iff, Fin.ext_iff] at hxe
        rcases hxe with h1 | h2
        · exfalso; omega
        · have hσu : σ u' = w := Fin.ext (by dsimp only [w]; omega)
          have hu' : u' = u := by simp [u, ← hσu]
          rw [hu']
  have hmatch_F : ∀ σ : Equiv.Perm (Fin m), chiPM (matchOfPerm σ) ∈ F_bip := fun σ => by
    refine ⟨subset_convexHull ℚ _ ⟨matchOfPerm σ, hmatch_pm σ, rfl⟩, ?_⟩
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only [cBad]; split_ifs with hbad
    · have hnot : eE.symm j ∉ matchOfPerm σ := fun hc => by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp hc
        rw [← heq] at hbad
        rcases hbad with hl | hr
        · have := hl ⟨m + (σ u).val, by omega⟩ (by simp [crossEdge])
          dsimp only at this; omega
        · have := hr ⟨u.val, by omega⟩ (by simp [crossEdge])
          dsimp only at this; omega
      dsimp only [eE] at hnot
      simp [chiPM, hnot]
    · simp
  have hF_ne : F_bip.Nonempty := ⟨chiPM (matchOfPerm (Equiv.refl _)), hmatch_F _⟩
  obtain ⟨Keep, hEF_F_all, _, _, _, hcard_F_all⟩ := lemma5_face_stPath_ef hST hface hF_ne
  let decKeep : DecidablePred Keep := Classical.decPred Keep
  have hEF_F := hEF_F_all decKeep
  let coordProj : (Fin (Fintype.card (KEdge (2 * m))) → ℚ) →ₗ[ℚ] (Fin (m * m) → ℚ) :=
    { toFun := fun x k =>
        let p := (bipIdx m).symm k
        x (eE (crossEdge p.1 p.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have himg : coordProj '' F_bip = bipPMPoly m := by
    have hF_conv : F_bip = convexHull ℚ {s ∈ {x : Fin (Fintype.card (KEdge (2 * m))) → ℚ |
        ∃ M : Finset (KEdge (2 * m)), IsPerfectMatching M ∧ x = chiPM M} | cBad ⬝ᵥ s = 0} :=
      convexHull_face_eq_filter _ cBad 0 fun s hs => by
        rcases hs with ⟨M, _, rfl⟩
        refine Finset.sum_nonpos fun j _ => ?_
        dsimp only [cBad, chiPM]; split_ifs <;> norm_num
    rw [hF_conv, bipPMPoly, LinearMap.image_convexHull]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨⟨M, hM, rfl⟩, hcM⟩, rfl⟩
      have hbad0 : ∀ e ∈ M, ¬ badEdge e := fun e he hbad => by
        have hj := Finset.single_le_sum (f := fun j => -(cBad j * chiPM M j))
          (fun j _ => by dsimp only [cBad, chiPM]; split_ifs <;> norm_num) (Finset.mem_univ (eE e))
        have hdot0 : ∑ j, -(cBad j * chiPM M j) = 0 := by
          simp only [Finset.sum_neg_distrib]; exact neg_eq_zero.mpr hcM
        rw [hdot0] at hj
        simp only [cBad, chiPM, eE, Equiv.symm_apply_apply] at hj
        simp [hbad, he] at hj; norm_num at hj
      have h_partner : ∀ u : Fin m, ∃ w : Fin m, crossEdge u w ∈ M := fun u => by
        obtain ⟨e, ⟨heM, hue⟩, _⟩ := hM ⟨u.val, by omega⟩
        have hnotbad := hbad0 e heM
        rcases e with ⟨es, hnd⟩
        induction es using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hue
          have hab : ∀ z : Fin (2 * m), z ∈ s(a, b) → z.val < m ∨ m ≤ z.val := fun z _ =>
            lt_or_ge z.val m
          have hcross_ab : (a.val < m ∧ m ≤ b.val) ∨ (b.val < m ∧ m ≤ a.val) := by
            by_contra hno
            apply hnotbad
            rcases lt_or_ge a.val m with ha | ha <;> rcases lt_or_ge b.val m with hb | hb
            · exact Or.inl fun z hz => by
                simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
            · exact absurd (Or.inl ⟨ha, hb⟩) hno
            · exact absurd (Or.inr ⟨hb, ha⟩) hno
            · exact Or.inr fun z hz => by
                simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
          rcases hue with rfl | rfl
          · rcases hcross_ab with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · refine ⟨⟨b.val - m, by omega⟩, ?_⟩
              have heq : crossEdge u ⟨b.val - m, by omega⟩ = ⟨s(⟨u.val, by omega⟩, b), hnd⟩ := by
                apply Subtype.ext; dsimp only [crossEdge]; congr 1
                exact Fin.ext (by dsimp only; omega)
              rwa [heq]
            · exfalso; have := u.isLt; dsimp only at ha; omega
          · rcases hcross_ab with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · exfalso; have := u.isLt; dsimp only at hb; omega
            · refine ⟨⟨a.val - m, by omega⟩, ?_⟩
              have heq : crossEdge u ⟨a.val - m, by omega⟩ = ⟨s(a, ⟨u.val, by omega⟩), hnd⟩ := by
                apply Subtype.ext; dsimp only [crossEdge]; rw [Sym2.eq_swap]; congr 1
                exact Fin.ext (by dsimp only; omega)
              rwa [heq]
      choose f hf using h_partner
      have hfinj : Function.Injective f := fun u₁ u₂ heq => by
        let w := f u₁
        have hu₁ : crossEdge u₁ w ∈ M := hf u₁
        have hu₂ : crossEdge u₂ w ∈ M := by dsimp only [w]; rw [heq]; exact hf u₂
        obtain ⟨e, he, huniq⟩ := hM ⟨m + w.val, by omega⟩
        have e1 := huniq (crossEdge u₁ w) ⟨hu₁, by simp [crossEdge]⟩
        have e2 := huniq (crossEdge u₂ w) ⟨hu₂, by simp [crossEdge]⟩
        have hs : (crossEdge u₁ w).1 = (crossEdge u₂ w).1 := congrArg Subtype.val (e1.trans e2.symm)
        have hmem : (⟨u₁.val, by omega⟩ : Fin (2 * m)) ∈ (crossEdge u₂ w).1 := by
          rw [← hs]; simp [crossEdge]
        simp only [crossEdge, Sym2.mem_iff, Fin.ext_iff] at hmem
        rcases hmem with h1 | h2
        · exact Fin.ext h1
        · exfalso; omega
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨σ, ?_⟩
      ext k
      rcases hpair : (bipIdx m).symm k with ⟨u, w⟩
      have hk_eq : k = bipIdx m (u, w) := by rw [← hpair, Equiv.apply_symm_apply]
      rw [hk_eq, chiBipPM_apply]
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, chiPM]
      dsimp only [eE]; rw [Equiv.symm_apply_apply]
      by_cases hw : w = σ u
      · have hmem : crossEdge u w ∈ M := hw ▸ hf u
        split_ifs; rfl
      · have hnot : crossEdge u w ∉ M := fun hc => by
          obtain ⟨e, _, huniq⟩ := hM ⟨u.val, by omega⟩
          have e1 := huniq (crossEdge u (σ u)) ⟨hf u, by simp [crossEdge]⟩
          have e2 := huniq (crossEdge u w) ⟨hc, by simp [crossEdge]⟩
          have hs : (crossEdge u (σ u)).1 = (crossEdge u w).1 :=
            congrArg Subtype.val (e1.trans e2.symm)
          have hmem : (⟨m + (σ u).val, by omega⟩ : Fin (2 * m)) ∈ (crossEdge u w).1 := by
            rw [← hs]; simp [crossEdge]
          simp only [crossEdge, Sym2.mem_iff, Fin.ext_iff] at hmem
          rcases hmem with h1 | h2
          · omega
          · exact hw (Fin.ext (by omega)).symm
        split_ifs; rfl
    · rintro ⟨σ, rfl⟩
      have hσ := hmatch_F σ
      refine ⟨chiPM (matchOfPerm σ), ⟨⟨matchOfPerm σ, hmatch_pm σ, rfl⟩, hσ.2⟩, ?_⟩
      ext k
      rcases hpair : (bipIdx m).symm k with ⟨u, w⟩
      have hk_eq : k = bipIdx m (u, w) := by rw [← hpair, Equiv.apply_symm_apply]
      rw [hk_eq, chiBipPM_apply]
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, chiPM]
      dsimp only [eE]; rw [Equiv.symm_apply_apply]
      by_cases hw : w = σ u
      · have hmem : crossEdge u w ∈ matchOfPerm σ :=
          Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by rw [hw]⟩
        split_ifs; rfl
      · have hnot : crossEdge u w ∉ matchOfPerm σ := fun hc => by
          obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hc
          have hs : (crossEdge u' (σ u')).1 = (crossEdge u w).1 := congrArg Subtype.val heq
          have hmem : (⟨u'.val, by omega⟩ : Fin (2 * m)) ∈ (crossEdge u w).1 := by
            rw [← hs]; simp [crossEdge]
          simp only [crossEdge, Sym2.mem_iff, Fin.ext_iff] at hmem
          rcases hmem with h1 | h2
          · have hu' : u' = u := Fin.ext h1
            subst hu'
            have hmem2 : (⟨m + (σ u').val, by omega⟩ : Fin (2 * m)) ∈ (crossEdge u' w).1 := by
              rw [← hs]; simp [crossEdge]
            simp only [crossEdge, Sym2.mem_iff, Fin.ext_iff] at hmem2
            rcases hmem2 with h3 | h4 <;> [omega; exact hw (Fin.ext (by omega)).symm]
          · omega
        split_ifs; rfl
  have hEF_bip : IsSTPathEF (bipPMPoly m) (restrictNet N' Keep) (coordProj.comp (restrictProj Keep π')) :=
    ⟨hEF_F.1, by rw [LinearMap.coe_comp, Set.image_comp, hEF_F.2, himg]⟩
  have hlb := thm6_bipartite_pm_lower_bound m hm ⟨zero_lt_one, hEF_bip.2⟩
  exact le_trans hlb (le_trans (hcard_F_all decKeep) hcard_le)

/-- Exponential form of Theorem 7 (`2 ^ m ≤ (m + 1) * |A|`) for `pmPoly (2 * m)`. -/
theorem thm7_complete_pm_pow_lower_bound {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (m : ℕ) (hm : 1 ≤ m)
    {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (2 * m))) → ℚ)}
    (hEF : IsUncapFlowEF (pmPoly (2 * m)) N k π) :
    2 ^ m ≤ (m + 1) * Fintype.card A :=
  le_trans (two_pow_le_succ_mul_centralBinom m)
    (Nat.mul_le_mul_left (m + 1) (thm7_complete_pm_lower_bound m hm hEF))

/-- Elementary Fibonacci sequence over `ℕ` (`fib 0 = 0`, `fib 1 = 1`). -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Binomial diagonal sum equals `fib (n + 1)`. -/
theorem sum_choose_eq_fib : ∀ n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), (n - k).choose k = fib (n + 1)
  | 0 => by simp [fib]
  | 1 => by simp [fib]
  | n + 2 => by
    have ih1 := sum_choose_eq_fib (n + 1)
    have ih2 := sum_choose_eq_fib n
    have hstep : ∑ k ∈ Finset.range ((n + 2) / 2 + 1), (n + 2 - k).choose k =
        (∑ k ∈ Finset.range ((n + 1) / 2 + 1), (n + 1 - k).choose k) +
        (∑ k ∈ Finset.range (n / 2 + 1), (n - k).choose k) := by
      have hsplit1 : ∑ k ∈ Finset.range ((n + 2) / 2 + 1), (n + 2 - k).choose k =
          1 + ∑ k ∈ Finset.range ((n + 2) / 2), (n + 2 - (k + 1)).choose (k + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right]
        ring
      have hpas : ∀ k ∈ Finset.range ((n + 2) / 2),
          (n + 2 - (k + 1)).choose (k + 1) =
            (n + 1 - (k + 1)).choose (k + 1) + (n - k).choose k := fun k hk => by
        have hk_lt : k < (n + 2) / 2 := Finset.mem_range.mp hk
        have h1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
        rw [h1, Nat.choose_succ_succ, add_comm]
        congr 1
        by_cases hle : k + 1 ≤ n
        · rw [show n + 1 - (k + 1) = n - k by omega]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      have hsplit2 : ∑ k ∈ Finset.range ((n + 1) / 2 + 1), (n + 1 - k).choose k =
          1 + ∑ k ∈ Finset.range ((n + 1) / 2), (n + 1 - (k + 1)).choose (k + 1) := by
        rw [Finset.sum_range_succ']; simp [Nat.choose_zero_right]; ring
      have hid1 : (∑ k ∈ Finset.range ((n + 2) / 2), (n + 2 - (k + 1)).choose (k + 1)) =
          (∑ k ∈ Finset.range ((n + 2) / 2), (n + 1 - (k + 1)).choose (k + 1)) +
          ∑ k ∈ Finset.range ((n + 2) / 2), (n - k).choose k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hpas
      have h_eq1 : (∑ k ∈ Finset.range ((n + 2) / 2), (n + 1 - (k + 1)).choose (k + 1)) =
          ∑ k ∈ Finset.range ((n + 1) / 2), (n + 1 - (k + 1)).choose (k + 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h1 : (m + m + 2) / 2 = m + 1 := by omega
          have h2 : (m + m + 1) / 2 = m := by omega
          rw [h1, h2, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), add_zero]
        · have h1 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
          have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          rw [h1, h2]
      have h_eq2 : (∑ k ∈ Finset.range ((n + 2) / 2), (n - k).choose k) =
          ∑ k ∈ Finset.range (n / 2 + 1), (n - k).choose k := by
        have h1 : (n + 2) / 2 = n / 2 + 1 := by omega
        rw [h1]
      rw [hsplit1, hid1, h_eq1, h_eq2, hsplit2]
      ring
    rw [hstep, ih1, ih2]; rfl

/-- Pure-`ℕ` bound `55 ^ n * fib (n + 1) ≤ 89 ^ n` (using `55 * 89 + 55^2 ≤ 89^2`). -/
private theorem pow55_mul_fib_le_pow89 : ∀ n : ℕ, 55 ^ n * fib (n + 1) ≤ 89 ^ n
  | 0 => by simp [fib]
  | 1 => by simp [fib]
  | n + 2 => by
    have ih1 := pow55_mul_fib_le_pow89 (n + 1)
    have ih2 := pow55_mul_fib_le_pow89 n
    have hfib : fib (n + 3) = fib (n + 2) + fib (n + 1) := rfl
    rw [hfib, mul_add]
    calc 55 ^ (n + 2) * fib (n + 2) + 55 ^ (n + 2) * fib (n + 1)
        = 55 * (55 ^ (n + 1) * fib (n + 2)) + 55 * 55 * (55 ^ n * fib (n + 1)) := by ring
      _ ≤ 55 * 89 ^ (n + 1) + 55 * 55 * 89 ^ n :=
          add_le_add (Nat.mul_le_mul_left _ ih1) (Nat.mul_le_mul_left _ ih2)
      _ = (55 * 89 + 55 * 55) * 89 ^ n := by ring
      _ ≤ 89 * 89 * 89 ^ n := Nat.mul_le_mul_right _ (by decide)
      _ = 89 ^ (n + 2) := by ring

/-- Pure-`ℕ` bound `(fib (n + 1)) ^ 200 ≤ 2 ^ (139 * n)` replacing real logs (`0`-Real). -/
theorem fib_pow_le_two_pow (n : ℕ) : (fib (n + 1)) ^ 200 ≤ 2 ^ (139 * n) := by
  have h55_mul : 55 ^ (200 * n) * (fib (n + 1)) ^ 200 ≤
      55 ^ (200 * n) * 2 ^ (139 * n) := by
    have hpow := Nat.pow_le_pow_left (pow55_mul_fib_le_pow89 n) 200
    rw [mul_pow, ← pow_mul, mul_comm n 200] at hpow
    have hpow89 : (89 ^ n) ^ 200 = 89 ^ (200 * n) := by rw [← pow_mul, mul_comm n 200]
    rw [hpow89] at hpow
    have hbase : 89 ^ 200 ≤ 55 ^ 200 * 2 ^ 139 := by decide
    have hpow2 := Nat.pow_le_pow_left hbase n
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hpow2
    calc 55 ^ (200 * n) * (fib (n + 1)) ^ 200
        ≤ 89 ^ (200 * n) := hpow
      _ ≤ 55 ^ (200 * n) * 2 ^ (139 * n) := hpow2
  exact Nat.le_of_mul_le_mul_left h55_mul (pow_pos (by decide) _)

/-- Node type of the Fibonacci-bounded `s-t` path network `compUBNet m` for `K_{2m}`. -/
abbrev CompUBNode (m : ℕ) : Type :=
  {S : Finset (Fin (2 * m)) // ∃ k ≤ m, S.card = 2 * k ∧ ∀ i : Fin (2 * m), i.val < k → i ∈ S}

/-- Arc type of `compUBNet m`, matching disjoint edge `e` and covering the next prefix index. -/
abbrev CompUBArc (m : ℕ) : Type :=
  {p : CompUBNode m × KEdge (2 * m) //
    (∀ u ∈ p.2.1, u ∉ p.1.1) ∧
    ∀ i : Fin (2 * m), i.val < p.1.1.card / 2 + 1 → i ∈ p.1.1 ∨ i ∈ p.2.1}

private theorem compUBNode_head_cond {m : ℕ} (a : CompUBArc m) :
    ∃ k ≤ m, (a.1.1.1 ∪ a.1.2.1.toFinset).card = 2 * k ∧
      ∀ i : Fin (2 * m), i.val < k → i ∈ a.1.1.1 ∪ a.1.2.1.toFinset := by
  obtain ⟨k, hk_le, hk_card, _⟩ := a.1.1.2
  have h2 : a.1.2.1.toFinset.card = 2 := kEdge_toFinset_card a.1.2
  have hdisj : Disjoint a.1.1.1 a.1.2.1.toFinset := Finset.disjoint_left.mpr fun u hu he =>
    a.2.1 u (Sym2.mem_toFinset.mp he) hu
  have hcard_union : (a.1.1.1 ∪ a.1.2.1.toFinset).card = 2 * (k + 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hk_card, h2]; ring
  have hk1_le : k + 1 ≤ m := by
    have hle := Finset.card_le_univ (a.1.1.1 ∪ a.1.2.1.toFinset)
    simp [Fintype.card_fin] at hle; omega
  refine ⟨k + 1, hk1_le, hcard_union, fun i hi => ?_⟩
  have hi' : i.val < a.1.1.1.card / 2 + 1 := by rw [hk_card]; omega
  rcases a.2.2 i hi' with h1 | h2
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Sym2.mem_toFinset.mpr h2)

/-- Subset DAG `compUBNet m` (`m ≥ 1`) for `pmPoly (2 * m)`. -/
def compUBNet (m : ℕ) (hm : 1 ≤ m) : DiNet (CompUBNode m) (CompUBArc m) where
  tail a := a.1.1
  head a := ⟨a.1.1.1 ∪ a.1.2.1.toFinset, compUBNode_head_cond a⟩
  source := ⟨∅, 0, Nat.zero_le m, rfl, fun i hi => by omega⟩
  sink := ⟨Finset.univ, m, le_refl m, by simp [Fintype.card_fin], fun _ _ => Finset.mem_univ _⟩
  source_ne_sink := by
    intro h
    have h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ (∅ : Finset (Fin (2 * m))) := by
      have hset := congrArg (fun S : CompUBNode m => S.1) h
      dsimp only at hset
      rw [hset]; exact Finset.mem_univ _
    exact Finset.notMem_empty _ h0

/-- Linear projection from `compUBNet m` flows to `ℚ^{|E(K_{2m})|}`. -/
noncomputable def compUBProj (m : ℕ) :
    (CompUBArc m → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (2 * m))) → ℚ) where
  toFun φ j :=
    let e := (Fintype.equivFin (KEdge (2 * m))).symm j
    ∑ a : CompUBArc m, if a.1.2 = e then φ a else 0
  map_add' φ₁ φ₂ := by
    ext j; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  map_smul' c φ := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

private theorem compUBNet_isAcyclic (m : ℕ) (hm : 1 ≤ m) : IsAcyclic (compUBNet m hm) := by
  have hwalk : ∀ {u v : CompUBNode m} {w : List (CompUBArc m)},
      IsDirWalk (compUBNet m hm) u v w → u.1.card + 2 * w.length = v.1.card := by
    intro u v w hw
    induction w generalizing u with
    | nil => cases hw; simp
    | cons a rest ih =>
      obtain ⟨k, _, hk_card, _⟩ := a.1.1.2
      obtain ⟨k', _, hk'_card, _⟩ := compUBNode_head_cond a
      have h2 : a.1.2.1.toFinset.card = 2 := kEdge_toFinset_card a.1.2
      have hdisj : Disjoint a.1.1.1 a.1.2.1.toFinset := Finset.disjoint_left.mpr fun z hz he =>
        a.2.1 z (Sym2.mem_toFinset.mp he) hz
      have hinc : ((compUBNet m hm).head a).1.card = a.1.1.1.card + 2 := by
        dsimp only [compUBNet]
        rw [Finset.card_union_of_disjoint hdisj, h2]
      have hu : u.1.card = a.1.1.1.card := congrArg (fun x => x.1.card) hw.1.symm
      have hih := ih hw.2
      rw [hinc, ← hu] at hih
      simp only [List.length_cons]; omega
  intro w v hw_ne hw
  have h := hwalk hw
  cases w with
  | nil => exact absurd rfl hw_ne
  | cons _ _ => simp at h

private theorem card_compUBNode_le (m : ℕ) : Fintype.card (CompUBNode m) ≤ fib (2 * m + 1) := by
  let Target := Σ k : Fin (m + 1), {R : Finset (Fin (2 * m - k.val)) // R.card = k.val}
  let enc : CompUBNode m → Target := fun ⟨S, hS⟩ =>
    let k := S.card / 2
    have hk_le : k ≤ m := by obtain ⟨k₀, h1, h2, _⟩ := hS; omega
    have hk_card : S.card = 2 * k := by obtain ⟨k₀, h1, h2, _⟩ := hS; omega
    have hk_pref : ∀ i : Fin (2 * m), i.val < k → i ∈ S := by
      obtain ⟨k₀, h1, h2, h3⟩ := hS; intro i hi; exact h3 i (by omega)
    let R : Finset (Fin (2 * m - k)) :=
      Finset.univ.filter fun j => (⟨k + j.val, by omega⟩ : Fin (2 * m)) ∈ S
    have hR_card : R.card = k := by
      let prefS : Finset (Fin (2 * m)) := Finset.univ.filter fun i => i.val < k
      let sufS : Finset (Fin (2 * m)) := Finset.univ.filter fun i => k ≤ i.val ∧ i ∈ S
      have hpart : S = prefS ∪ sufS := by
        ext i; simp only [prefS, sufS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hi; rcases lt_or_ge i.val k with hlt | hge; exact Or.inl hlt; exact Or.inr ⟨hge, hi⟩
        · rintro (hlt | ⟨_, hi⟩); exact hk_pref i hlt; exact hi
      have hdisj : Disjoint prefS sufS := Finset.disjoint_left.mpr fun i h1 h2 => by
        simp only [prefS, sufS, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hpref_card : prefS.card = k := by
        rw [← Finset.card_fin k]
        exact Finset.card_bij (fun i _ => ⟨i.val, by simp [prefS] at *; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      have hsuf_eq : sufS.card = R.card := by
        refine Finset.card_bij (fun i hi => ⟨i.val - k, by
            simp only [sufS, Finset.mem_filter] at hi; omega⟩)
          (fun i hi => by
            simp only [sufS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            convert hi.2 using 1; ext; dsimp; omega)
          (fun i₁ hi₁ i₂ hi₂ heq => by
            simp only [sufS, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            ext; have := congrArg Fin.val heq; dsimp at this; omega)
          (fun j hj => by
            have hjlt := j.isLt
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨k + j.val, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right k j.val, hj⟩,
              Fin.ext (by dsimp; omega)⟩)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [← hpart, hpref_card, hsuf_eq, hk_card] at hsum; omega
    ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ⟨R, hR_card⟩⟩
  have henc_inj : Function.Injective enc := fun ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq => by
    apply Subtype.ext
    have hk_eq : S₁.card / 2 = S₂.card / 2 := congrArg (fun p => p.1.val) heq
    have hk₁ : ∀ i : Fin (2 * m), i.val < S₁.card / 2 → i ∈ S₁ := by
      obtain ⟨k₀, _, h2, h3⟩ := hS₁; intro i hi; exact h3 i (by omega)
    have hk₂ : ∀ i : Fin (2 * m), i.val < S₂.card / 2 → i ∈ S₂ := by
      obtain ⟨k₀, _, h2, h3⟩ := hS₂; intro i hi; exact h3 i (by omega)
    have hpair : ∀ (a b : Target), a = b →
        ∀ (j : ℕ) (h1 : j < 2 * m - a.1.val) (h2 : j < 2 * m - b.1.val),
          ((⟨j, h1⟩ : Fin (2 * m - a.1.val)) ∈ a.2.1 ↔
           (⟨j, h2⟩ : Fin (2 * m - b.1.val)) ∈ b.2.1) := by
      rintro _ _ rfl _ _ _; rfl
    have hR_eq : ∀ j : Fin (2 * m - S₁.card / 2),
        ((⟨S₁.card / 2 + j.val, by omega⟩ : Fin (2 * m)) ∈ S₁) ↔
        ((⟨S₂.card / 2 + j.val, by omega⟩ : Fin (2 * m)) ∈ S₂) := fun j => by
      have hj1 : j.val < 2 * m - (enc ⟨S₁, hS₁⟩).1.val := j.isLt
      have hj2 : j.val < 2 * m - (enc ⟨S₂, hS₂⟩).1.val := by dsimp [enc]; omega
      have hiff := hpair _ _ heq j.val hj1 hj2
      simpa [enc] using hiff
    ext i
    rcases lt_or_ge i.val (S₁.card / 2) with hlt | hge
    · exact ⟨fun _ => hk₂ i (by omega), fun _ => hk₁ i hlt⟩
    · have hj := hR_eq ⟨i.val - S₁.card / 2, by omega⟩
      have hi1 : (⟨S₁.card / 2 + (i.val - S₁.card / 2), by omega⟩ : Fin (2 * m)) = i :=
        Fin.ext (by dsimp; omega)
      have hi2 : (⟨S₂.card / 2 + (i.val - S₁.card / 2), by omega⟩ : Fin (2 * m)) = i :=
        Fin.ext (by dsimp; omega)
      rwa [hi1, hi2] at hj
  have hcard_target : Fintype.card Target = fib (2 * m + 1) := by
    rw [Fintype.card_sigma, ← sum_choose_eq_fib (2 * m)]
    have hm_div : (2 * m) / 2 + 1 = m + 1 := by omega
    rw [hm_div, Fin.sum_univ_eq_sum_range (fun k =>
        Fintype.card {R : Finset (Fin (2 * m - k)) // R.card = k})]
    exact Finset.sum_congr rfl fun k _ => by rw [Fintype.card_finset_len, Fintype.card_fin]
  exact le_trans (Fintype.card_le_of_injective enc henc_inj) hcard_target.le

/-- **Theorem 7 Upper Bound (Fiorini–Pashkovich 2013/2015, `§4.2`, `[FP13-E3]`):** `pmPoly (2 * m)`
(`m ≥ 1`) admits an `s-t` path extended formulation of size at most `(2 * m)^2 * fib (2 * m + 1)`
(and `(size)^200 ≤ ((2 * m)^2)^200 * 2 ^ (139 * (2 * m))`). -/
theorem thm7_complete_pm_upper_bound (m : ℕ) (hm : 1 ≤ m) :
    IsSTPathEF (pmPoly (2 * m)) (compUBNet m hm) (compUBProj m) ∧
    Fintype.card (CompUBArc m) ≤ (2 * m) ^ 2 * fib (2 * m + 1) ∧
    (Fintype.card (CompUBArc m)) ^ 200 ≤ ((2 * m) ^ 2) ^ 200 * 2 ^ (139 * (2 * m)) := by
  have hcard : Fintype.card (CompUBArc m) ≤ (2 * m) ^ 2 * fib (2 * m + 1) := by
    calc Fintype.card (CompUBArc m)
        ≤ Fintype.card (CompUBNode m × KEdge (2 * m)) := Fintype.card_subtype_le _
      _ = Fintype.card (CompUBNode m) * Fintype.card (KEdge (2 * m)) := Fintype.card_prod _ _
      _ ≤ fib (2 * m + 1) * ((2 * m) * (2 * m)) :=
          Nat.mul_le_mul (card_compUBNode_le m) (card_kEdge_le (2 * m))
      _ = (2 * m) ^ 2 * fib (2 * m + 1) := by ring
  have hpow : (Fintype.card (CompUBArc m)) ^ 200 ≤
      ((2 * m) ^ 2) ^ 200 * 2 ^ (139 * (2 * m)) := by
    calc (Fintype.card (CompUBArc m)) ^ 200
        ≤ ((2 * m) ^ 2 * fib (2 * m + 1)) ^ 200 := Nat.pow_le_pow_left hcard 200
      _ = ((2 * m) ^ 2) ^ 200 * (fib (2 * m + 1)) ^ 200 := mul_pow _ _ _
      _ ≤ ((2 * m) ^ 2) ^ 200 * 2 ^ (139 * (2 * m)) :=
          Nat.mul_le_mul_left _ (fib_pow_le_two_pow (2 * m))
  refine ⟨⟨compUBNet_isAcyclic m hm, ?_⟩, hcard, hpow⟩
  rw [pmPoly, flowPoly_eq_conv_stPaths (compUBNet_isAcyclic m hm),
    LinearMap.image_convexHull, Set.image_image]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hnd_σ := nodup_of_isDirWalk_of_isAcyclic (compUBNet_isAcyclic m hm) hσ
    have hwalk_prop : ∀ {u v : CompUBNode m} {w : List (CompUBArc m)},
        IsDirWalk (compUBNet m hm) u v w →
        v.1 = u.1 ∪ w.toFinset.biUnion (fun a => a.1.2.1.toFinset) ∧
        (∀ z ∈ u.1, ∀ a ∈ w, z ∉ a.1.2.1) ∧
        (∀ a ∈ w, ∀ b ∈ w, a ≠ b → Disjoint a.1.2.1.toFinset b.1.2.1.toFinset) := by
      intro u v w hw
      induction w generalizing u with
      | nil =>
        cases hw; exact ⟨by simp, fun _ _ _ hc => by simp at hc,
          fun _ ha => by simp at ha⟩
      | cons a rest ih =>
        obtain ⟨hcov_r, hdisj_u_r, hpair_r⟩ := ih hw.2
        have hua : u = a.1.1 := hw.1.symm
        have ha_head : (compUBNet m hm).head a =
            ⟨a.1.1.1 ∪ a.1.2.1.toFinset, compUBNode_head_cond a⟩ := rfl
        have hdisj_a_r : ∀ z ∈ a.1.2.1.toFinset, ∀ b ∈ rest, z ∉ b.1.2.1 := fun z hz b hb =>
          hdisj_u_r z (by simp [ha_head, Sym2.mem_toFinset.mp hz]) b hb
        refine ⟨?_, ?_, ?_⟩
        · rw [hcov_r, ha_head, List.toFinset_cons, Finset.biUnion_insert, hua, Finset.union_assoc]
        · intro z hzu b hb
          rcases List.mem_cons.mp hb with rfl | hb_r
          · exact fun hc => b.2.1 z hc (hua ▸ hzu)
          · exact hdisj_u_r z (by simp [ha_head]; exact Or.inl (hua ▸ hzu)) b hb_r
        · intro b₁ hb₁ b₂ hb₂ hne
          rcases List.mem_cons.mp hb₁ with rfl | hb₁_r <;>
            rcases List.mem_cons.mp hb₂ with rfl | hb₂_r
          · exact absurd rfl hne
          · exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
              hdisj_a_r z hz1 b₂ hb₂_r (Sym2.mem_toFinset.mp hz2)
          · exact Finset.disjoint_right.mpr fun z hz2 hz1 =>
              hdisj_a_r z hz2 b₁ hb₁_r (Sym2.mem_toFinset.mp hz1)
          · exact hpair_r b₁ hb₁_r b₂ hb₂_r hne
    obtain ⟨hcov, _, hpair⟩ := hwalk_prop hσ
    let M : Finset (KEdge (2 * m)) := σ.toFinset.image fun a => a.1.2
    have hM_pm : IsPerfectMatching M := fun u => by
      have hu_cov : u ∈ (Finset.univ : Finset (Fin (2 * m))) := Finset.mem_univ u
      have hsink : (compUBNet m hm).sink.1 = Finset.univ := rfl
      rw [← hsink, hcov] at hu_cov
      simp only [compUBNet, Finset.empty_union, Finset.mem_biUnion, List.mem_toFinset,
        Sym2.mem_toFinset] at hu_cov
      obtain ⟨a, ha_mem, hua⟩ := hu_cov
      refine ⟨a.1.2, ⟨Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha_mem, rfl⟩, hua⟩, ?_⟩
      rintro e ⟨heM, hue⟩
      obtain ⟨b, hb_mem, rfl⟩ := Finset.mem_image.mp heM
      by_cases hab : b = a
      · rw [hab]
      · exfalso
        exact Finset.disjoint_left.mp (hpair b (List.mem_toFinset.mp hb_mem) a ha_mem hab)
          (Sym2.mem_toFinset.mpr hue) (Sym2.mem_toFinset.mpr hua)
    refine ⟨M, hM_pm, ?_⟩
    ext j
    let e := (Fintype.equivFin (KEdge (2 * m))).symm j
    simp only [compUBProj, LinearMap.coe_mk, AddHom.coe_mk, chiPM]
    by_cases heM : e ∈ M
    · obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.mem_image.mp heM
      have ha₀_σ : a₀ ∈ σ := List.mem_toFinset.mp ha₀_mem
      rw [Finset.sum_eq_single a₀]
      · rw [chiWalk_of_nodup hnd_σ, ha₀_eq]
        simp [e, ha₀_σ, heM]
      · intro a _ hne
        split_ifs with he_eq
        · by_cases ha_σ : a ∈ σ
          · exfalso
            have hdisj := hpair a ha_σ a₀ ha₀_σ hne
            have hmem_e : ∃ z, z ∈ e.1 := by
              rcases e with ⟨es, _⟩
              induction es using Sym2.ind with | _ x _ => exact ⟨x, by simp⟩
            obtain ⟨z, hz⟩ := hmem_e
            have hz1 : z ∈ a.1.2.1.toFinset := Sym2.mem_toFinset.mpr (he_eq ▸ hz)
            have hz2 : z ∈ a₀.1.2.1.toFinset := Sym2.mem_toFinset.mpr (ha₀_eq ▸ hz)
            exact Finset.disjoint_left.mp hdisj hz1 hz2
          · rw [chiWalk_of_nodup hnd_σ]; simp [ha_σ]
        · rfl
      · intro hm_univ; exact absurd (Finset.mem_univ _) hm_univ
    · have h0 : ∀ a : CompUBArc m, (if a.1.2 = e then chiWalk σ a else 0) = 0 := fun a => by
        split_ifs with he_eq
        · by_cases ha_σ : a ∈ σ
          · exfalso; exact heM (Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha_σ, he_eq⟩)
          · rw [chiWalk_of_nodup hnd_σ]; simp [ha_σ]
        · rfl
      rw [Finset.sum_eq_zero fun a _ => h0 a]
      split_ifs with h1
      · exact absurd h1 heM
      · rfl
  · rintro ⟨M, hM, rfl⟩
    have hbuild : ∀ k (hk : k ≤ m),
        ∃ (S : CompUBNode m) (w : List (CompUBArc m)),
          IsDirWalk (compUBNet m hm) (compUBNet m hm).source S w ∧
          S.1.card = 2 * k ∧
          (∀ a ∈ w, a.1.2 ∈ M) ∧
          (∀ a ∈ w, ∀ b ∈ w, a ≠ b → a.1.2 ≠ b.1.2) ∧
          ∀ z : Fin (2 * m), z ∈ S.1 ↔ ∃ a ∈ w, z ∈ a.1.2.1 := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨(compUBNet m hm).source, [], rfl, rfl, fun _ hc => by simp at hc,
          fun _ hc => by simp at hc, fun z => by simp [compUBNet]⟩
      | succ k ih =>
        intro hk
        obtain ⟨S_k, w_k, hw_k, hcard_k, hsubM_k, he_inj_k, hcov_k⟩ := ih (by omega)
        have hcomp_ne : (Finset.univ \ S_k.1).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have hle := Finset.card_le_card hemp
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
        let z₀ : Fin (2 * m) := (Finset.univ \ S_k.1).min' hcomp_ne
        have hz₀_out : z₀ ∉ S_k.1 :=
          (Finset.mem_sdiff.mp (Finset.min'_mem _ hcomp_ne)).2
        obtain ⟨e₀, ⟨he₀M, hz₀e⟩, huniq_z₀⟩ := hM z₀
        have he₀_disj : ∀ u ∈ e₀.1, u ∉ S_k.1 := fun u hue huS => by
          obtain ⟨a', ha'_mem, hua'⟩ := (hcov_k u).mp huS
          have hne : e₀ ≠ a'.1.2 := fun heq => hz₀_out ((hcov_k z₀).mpr ⟨a', ha'_mem, heq ▸ hz₀e⟩)
          obtain ⟨_, _, huniq_u⟩ := hM u
          exact hne ((huniq_u e₀ ⟨he₀M, hue⟩).trans
            (huniq_u a'.1.2 ⟨hsubM_k a' ha'_mem, hua'⟩).symm)
        have he₀_cov : ∀ i : Fin (2 * m), i.val < S_k.1.card / 2 + 1 →
            i ∈ S_k.1 ∨ i ∈ e₀.1 := fun i hi => by
          by_cases hiS : i ∈ S_k.1
          · exact Or.inl hiS
          · have hmin_z₀ : z₀ ≤ i := Finset.min'_le _ i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩)
            obtain ⟨k₀, _, hk₀_card, hk₀_pref⟩ := S_k.2
            have hz₀_ge : k ≤ z₀.val := by
              by_contra hlt
              exact hz₀_out (hk₀_pref z₀ (by omega))
            have hiz₀ : i = z₀ := Fin.ext (by omega)
            exact Or.inr (hiz₀ ▸ hz₀e)
        let a_new : CompUBArc m := ⟨(S_k, e₀), he₀_disj, he₀_cov⟩
        let S_next : CompUBNode m := (compUBNet m hm).head a_new
        have he₀_not_in_w : ∀ b ∈ w_k, b.1.2 ≠ e₀ := fun b hb heq =>
          he₀_disj z₀ hz₀e ((hcov_k z₀).mpr ⟨b, hb, heq.symm ▸ hz₀e⟩)
        refine ⟨S_next, w_k ++ [a_new], isDirWalk_append hw_k ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
        · have hdisj : Disjoint S_k.1 e₀.1.toFinset := Finset.disjoint_left.mpr fun u hu he =>
            he₀_disj u (Sym2.mem_toFinset.mp he) hu
          have h2 : e₀.1.toFinset.card = 2 := kEdge_toFinset_card e₀
          dsimp only [S_next, compUBNet]
          rw [Finset.card_union_of_disjoint hdisj, hcard_k, h2]; ring
        · intro a ha
          rcases List.mem_append.mp ha with ha_w | ha_new
          · exact hsubM_k a ha_w
          · simp only [List.mem_singleton] at ha_new; rwa [ha_new]
        · intro a ha b hb hne
          rcases List.mem_append.mp ha with ha_w | ha_new <;>
            rcases List.mem_append.mp hb with hb_w | hb_new
          · exact he_inj_k a ha_w b hb_w hne
          · simp only [List.mem_singleton] at hb_new; subst hb_new; exact he₀_not_in_w a ha_w
          · simp only [List.mem_singleton] at ha_new; subst ha_new; exact (he₀_not_in_w b hb_w).symm
          · simp only [List.mem_singleton] at ha_new hb_new; exact absurd (ha_new.trans hb_new.symm) hne
        · intro z
          simp only [S_next, compUBNet, Finset.mem_union, Sym2.mem_toFinset,
            List.mem_append, List.mem_singleton]
          constructor
          · rintro (hzS | hze)
            · obtain ⟨b, hb, hzb⟩ := (hcov_k z).mp hzS
              exact ⟨b, Or.inl hb, hzb⟩
            · exact ⟨a_new, Or.inr rfl, hze⟩
          · rintro ⟨b, (hb | rfl), hzb⟩
            · exact Or.inl ((hcov_k z).mpr ⟨b, hb, hzb⟩)
            · exact Or.inr hzb
    obtain ⟨S_m, w_m, hw_m, hcard_m, hsubM_m, he_inj_m, hcov_m⟩ := hbuild m (le_refl m)
    have hSm_sink : S_m = (compUBNet m hm).sink := by
      apply Subtype.ext
      apply Finset.eq_univ_of_card
      simp [Fintype.card_fin, hcard_m]
    have hwalk_m : IsDirWalk (compUBNet m hm) (compUBNet m hm).source (compUBNet m hm).sink w_m :=
      hSm_sink ▸ hw_m
    have hnd_w := nodup_of_isDirWalk_of_isAcyclic (compUBNet_isAcyclic m hm) hwalk_m
    refine ⟨w_m, hwalk_m, ?_⟩
    ext j
    let e := (Fintype.equivFin (KEdge (2 * m))).symm j
    simp only [compUBProj, LinearMap.coe_mk, AddHom.coe_mk, chiPM]
    by_cases heM : e ∈ M
    · have he_w : ∃ a₀ ∈ w_m, a₀.1.2 = e := by
        have hz_ex : ∃ z, z ∈ e.1 := by
          rcases e with ⟨es, _⟩
          induction es using Sym2.ind with | _ x _ => exact ⟨x, by simp⟩
        obtain ⟨z, hz⟩ := hz_ex
        obtain ⟨a₀, ha₀_w, hza₀⟩ := (hcov_m z).mp (by rw [hSm_sink]; exact Finset.mem_univ z)
        obtain ⟨_, _, huniq⟩ := hM z
        exact ⟨a₀, ha₀_w, (huniq a₀.1.2 ⟨hsubM_m a₀ ha₀_w, hza₀⟩).trans (huniq e ⟨heM, hz⟩).symm⟩
      obtain ⟨a₀, ha₀_w, ha₀_eq⟩ := he_w
      rw [Finset.sum_eq_single a₀]
      · simp [e, ha₀_eq, chiWalk_of_nodup hnd_w, ha₀_w, heM]
      · intro a _ hne
        split_ifs with he_eq
        · by_cases ha_w : a ∈ w_m
          · exact absurd (he_eq.trans ha₀_eq.symm) (he_inj_m a ha_w a₀ ha₀_w hne)
          · rw [chiWalk_of_nodup hnd_w]; simp [ha_w]
        · rfl
      · intro hm_univ; exact absurd (Finset.mem_univ _) hm_univ
    · have h0 : ∀ a : CompUBArc m, (if a.1.2 = e then chiWalk w_m a else 0) = 0 := fun a => by
        split_ifs with he_eq
        · by_cases ha_w : a ∈ w_m
          · exact absurd (he_eq ▸ hsubM_m a ha_w) heM
          · rw [chiWalk_of_nodup hnd_w]; simp [ha_w]
        · rfl
      rw [Finset.sum_eq_zero fun a _ => h0 a]
      simp [e, heM]

/-- **`[FP13-E3]` Witness:** For odd `n = 2 * m + 1`, `pmPoly (2 * m + 1) = ∅`, while for even
`n = 2 * m` (`m ≥ 1`), the pure-`ℕ` bounds `89^200 < 55^200 * 2^139`, `2^m ≤ (m + 1) * C(m, m/2)`,
and `(fib (2 * m + 1))^200 ≤ 2^(139 * (2 * m))` hold without real arithmetic. -/
theorem fp13_e3_odd_and_bounds_witness (m : ℕ) :
    pmPoly (2 * m + 1) = ∅ ∧
    89 ^ 200 < 55 ^ 200 * 2 ^ 139 ∧
    2 ^ m ≤ (m + 1) * m.choose (m / 2) ∧
    (fib (2 * m + 1)) ^ 200 ≤ 2 ^ (139 * (2 * m)) := by
  refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, by decide,
    two_pow_le_succ_mul_centralBinom m, fib_pow_le_two_pow (2 * m)⟩
  have hodd_empty : ∀ M : Finset (KEdge (2 * m + 1)), ¬ IsPerfectMatching M := by
    intro M hM
    have hcov : (Finset.univ : Finset (Fin (2 * m + 1))) = M.biUnion (fun e => e.1.toFinset) := by
      ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, Sym2.mem_toFinset, true_iff]
      obtain ⟨e, ⟨heM, hue⟩, _⟩ := hM u
      exact ⟨e, heM, hue⟩
    have hdisj : (M : Set (KEdge (2 * m + 1))).PairwiseDisjoint (fun e => e.1.toFinset) := by
      intro e₁ he₁ e₂ he₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro u hu₁ hu₂
      obtain ⟨e, _, huniq⟩ := hM u
      exact hne ((huniq e₁ ⟨he₁, Sym2.mem_toFinset.mp hu₁⟩).trans
        (huniq e₂ ⟨he₂, Sym2.mem_toFinset.mp hu₂⟩).symm)
    have h2 : ∀ e ∈ M, e.1.toFinset.card = 2 := fun e _ => kEdge_toFinset_card e
    have hcard := congrArg Finset.card hcov
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at hcard
    have heven : ∑ e ∈ M, e.1.toFinset.card = 2 * M.card := by
      rw [Finset.sum_congr rfl h2]; simp [mul_comm]
    omega
  have hset_empty : {x : Fin (Fintype.card (KEdge (2 * m + 1))) → ℚ |
      ∃ M : Finset (KEdge (2 * m + 1)), IsPerfectMatching M ∧ x = chiPM M} = ∅ := by
    ext y; exact ⟨fun ⟨M, hM, _⟩ => hodd_empty M hM, fun h => False.elim h⟩
  rw [pmPoly, hset_empty, convexHull_empty] at hx
  exact Set.notMem_empty x hx

end Theorem7

end PNP.FioriniP13MatchingEFBoundsCore
