/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FioriniP13MatchingEFBoundsCore

/-!
# Fiorini–Pashkovich (2013/2015) Section 4.3: TSP Face Reduction & Held–Karp Path EF

Formalization of Section 4.3 of Fiorini & Pashkovich (*"Uncapacitated flow-based extended
formulations"*, *Math. Program.* 153(2):331–346, 2015 / `arXiv:1306.3119`):

1. **TSP Polytope (`tspPoly n`):** Hamiltonian cycles on `K_n` (`n ≥ 3`) defined constructively via
   single-cycle permutations `IsSingleCycle p`, degree-2 characterization `hamCycle_deg_two`, and
   list-to-single-cycle construction `singleCycleOfNodupList`.
2. **Theorem 8 (`thm8_tsp_lower_bound`):** Every uncapacitated flow EF of `tspPoly (4 * k + r)`
   (`1 ≤ k`, `r ≤ 3`) has size at least `C(k, ⌊k/2⌋)` (and `2^k ≤ (k + 1) * |A|`), proved by
   exposing a face `F_tsp` forcing `2 * k` spoke edges plus an `r`-edge tail chain and forbidding
   all other cross edges between `U` (`2 * k` vertices) and `W` (`2 * k + r` vertices), projecting
   onto `pmPoly (2 * k)` via `Lemma 5` + `Theorem 7`.
3. **Held–Karp `s-t` Path EF (`held_karp_st_path_ef`) & `[FP13-E4]` Witness:** Acyclic DP network
   `hkNet n` (`n ≥ 3`) of size at most `n^2 * 2^n`, plus `[FP13-E4]` witnesses (`k = 1` valid
   `M' = M` cycle, Held–Karp `(u_1, {u_1})` swap check, and `tspPoly 1 = ∅` unreachability).

Constructive finite formalization entirely over `ℚ` and `ℕ` using standard axioms only.
-/

namespace PNP.FioriniP13TSPHKReductionTheorem

open PNP.FioriniP13FlowPathEFCore
open PNP.FioriniP13MatchingEFBoundsCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Hamiltonian Cycles and the TSP Polytope -/

section HamCycleAndPolytope

/-- A permutation `p : Equiv.Perm (Fin n)` forms a single cycle if every vertex `v` is reachable
from every vertex `u` by iterating `p` fewer than `n` times. -/
def IsSingleCycle {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ u v : Fin n, ∃ k : ℕ, k < n ∧ (p ^ k) u = v

/-- Helper: in a single-cycle permutation on `Fin n`, powers `(p ^ k) u` for `k < n` are
pairwise distinct. -/
theorem isSingleCycle_pow_inj {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : IsSingleCycle p)
    (u : Fin n) {k₁ k₂ : ℕ} (hk₁ : k₁ < k₂) (hk₂ : k₂ < n) :
    (p ^ k₁) u ≠ (p ^ k₂) u := by
  intro heq
  let d := k₂ - k₁
  have hd_pos : 0 < d := by omega
  have hd_lt : d < n := by omega
  have hmul : (p ^ k₁) ((p ^ d) u) = (p ^ k₁) u := by
    have hk2 : k₁ + d = k₂ := by omega
    rw [← Equiv.Perm.mul_apply, ← pow_add, hk2, heq]
  have hpd : (p ^ d) u = u := (p ^ k₁).injective hmul
  have hpow_mul : ∀ q : ℕ, (p ^ (d * q)) u = u := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpd, ih]
  have hmod : ∀ m : ℕ, (p ^ m) u = (p ^ (m % d)) u := fun m => by
    have hdiv := Nat.div_add_mod m d
    conv_lhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hpow_mul (m / d)]
  have hsurj : Finset.univ ⊆ Finset.image (fun t : Fin d => (p ^ t.val) u) Finset.univ := by
    intro v _
    obtain ⟨m, _, rfl⟩ := hp u v
    rw [hmod m]
    exact Finset.mem_image.mpr ⟨⟨m % d, Nat.mod_lt m hd_pos⟩, Finset.mem_univ _, rfl⟩
  have hcard := Finset.card_le_card hsurj
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have himg_le := Finset.card_image_le (f := fun t : Fin d => (p ^ t.val) u) (s := Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at himg_le
  omega

/-- For `n ≥ 3`, a single-cycle permutation has `p u ≠ u` and `p (p u) ≠ u`. -/
theorem isSingleCycle_step_ne {n : ℕ} (hn : 3 ≤ n) {p : Equiv.Perm (Fin n)} (hp : IsSingleCycle p)
    (u : Fin n) : p u ≠ u ∧ p (p u) ≠ u := by
  have h1 : (p ^ 0) u ≠ (p ^ 1) u := isSingleCycle_pow_inj hp u (by omega) (by omega)
  have h2 : (p ^ 0) u ≠ (p ^ 2) u := isSingleCycle_pow_inj hp u (by omega) (by omega)
  simp only [pow_zero, pow_one, pow_two, Equiv.Perm.one_apply, Equiv.Perm.mul_apply] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- A Hamiltonian cycle `C` in `K_n` (`n ≥ 3`) is the edge set `{s(u, p u) | u : Fin n}` of a
single-cycle permutation `p : Equiv.Perm (Fin n)`. -/
def IsHamCycle {n : ℕ} (C : Finset (KEdge n)) : Prop :=
  3 ≤ n ∧ ∃ p : Equiv.Perm (Fin n), IsSingleCycle p ∧
    ∀ e : KEdge n, e ∈ C ↔ ∃ u : Fin n, e.1 = s(u, p u)

/-- Characteristic vector `chiHam C ∈ ℚ^{|E(K_n)|}` of an edge subset `C : Finset (KEdge n)`. -/
noncomputable def chiHam {n : ℕ} (C : Finset (KEdge n)) :
    Fin (Fintype.card (KEdge n)) → ℚ :=
  fun j => if (Fintype.equivFin (KEdge n)).symm j ∈ C then 1 else 0

/-- Evaluation of `chiHam C` at `Fintype.equivFin (KEdge n) e`. -/
theorem chiHam_apply {n : ℕ} (C : Finset (KEdge n)) (e : KEdge n) :
    chiHam C (Fintype.equivFin (KEdge n) e) = if e ∈ C then 1 else 0 := by
  simp only [chiHam, Equiv.symm_apply_apply]

/-- Symmetric TSP polytope `tspPoly n` in `ℚ^{|E(K_n)|}` as the convex hull of `chiHam C`
over Hamiltonian cycles `C` of `K_n`. -/
noncomputable def tspPoly (n : ℕ) : Set (Fin (Fintype.card (KEdge n)) → ℚ) :=
  convexHull ℚ {x | ∃ C : Finset (KEdge n), IsHamCycle C ∧ x = chiHam C}

/-- Every point in `tspPoly n` lies in the unit hypercube `[0, 1]^{|E(K_n)|}`. -/
theorem tspPoly_le_one (n : ℕ) :
    ∀ x ∈ tspPoly n, ∀ j : Fin (Fintype.card (KEdge n)), 0 ≤ x j ∧ x j ≤ 1 := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨C, _, rfl⟩ j
    dsimp only [chiHam]; split_ifs <;> norm_num
  · intro x hx y hy a b ha hb hab j
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · exact add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1)
    · calc a * x j + b * y j ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx j).2 ha)
            (mul_le_mul_of_nonneg_left (hy j).2 hb)
        _ = 1 := by linarith

/-- Nonnegativity of `tspPoly n`. -/
theorem tspPoly_nonneg (n : ℕ) :
    ∀ x ∈ tspPoly n, ∀ j : Fin (Fintype.card (KEdge n)), 0 ≤ x j :=
  fun x hx j => (tspPoly_le_one n x hx j).1

/-- Boundedness of `tspPoly n`. -/
theorem tspPoly_bounded (n : ℕ) : IsBounded (tspPoly n) :=
  ⟨1, fun x hx j => abs_le.mpr ⟨by linarith [(tspPoly_le_one n x hx j).1],
    (tspPoly_le_one n x hx j).2⟩⟩

/-- Every vertex `u : Fin n` has exact degree `2` in any Hamiltonian cycle `C`. -/
theorem hamCycle_deg_two {n : ℕ} {C : Finset (KEdge n)} (hC : IsHamCycle C) (u : Fin n) :
    (C.filter fun e : KEdge n => u ∈ e.1).card = 2 := by
  rcases hC with ⟨hn, p, hp, hmem⟩
  have hne := isSingleCycle_step_ne hn hp u
  have hne_prev := isSingleCycle_step_ne hn hp (p⁻¹ u)
  let ePlus : KEdge n := ⟨s(u, p u), by simp [hne.1.symm]⟩
  let eMinus : KEdge n := ⟨s(p⁻¹ u, u), by
    have hp_inv : p (p⁻¹ u) = u := by simp
    intro hd
    simp only [Sym2.mk_isDiag_iff] at hd
    have hpu : p u = u := by conv_lhs => rw [← hd]; exact hp_inv
    exact hne.1 hpu⟩
  have hdiff : ePlus ≠ eMinus := by
    intro heq
    have hs : s(u, p u) = s(p⁻¹ u, u) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact hne.1 h2
    · have hp2 : p (p u) = u := by rw [h2]; simp
      exact hne.2 hp2
  have hflt : C.filter (fun e : KEdge n => u ∈ e.1) = {ePlus, eMinus} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨heC, hue⟩
      obtain ⟨v, hev⟩ := (hmem e).mp heC
      rw [hev, Sym2.mem_iff] at hue
      rcases hue with rfl | rfl
      · exact Or.inl (Subtype.ext hev)
      · refine Or.inr (Subtype.ext ?_)
        dsimp only [eMinus]; rw [hev]; simp
    · rintro (rfl | rfl)
      · exact ⟨(hmem _).mpr ⟨u, rfl⟩, by simp [ePlus]⟩
      · refine ⟨(hmem _).mpr ⟨p⁻¹ u, ?_⟩, by simp [eMinus]⟩
        simp [eMinus]
  rw [hflt, Finset.card_pair hdiff]

private theorem getElem_congr_list {α : Type} {l₁ l₂ : List α} (hl : l₁ = l₂) {i j : ℕ}
    (hij : i = j) (h₁ : i < l₁.length) (h₂ : j < l₂.length) :
    l₁[i]'h₁ = l₂[j]'h₂ := by
  subst hl; subst hij; rfl

/-- Construct a single-cycle permutation `p` from a nodup list `L` of length `n` (`n ≥ 3`). -/
theorem singleCycleOfNodupList {n : ℕ} (hn : 3 ≤ n) (L : List (Fin n)) (hlen : L.length = n)
    (hnd : L.Nodup) :
    ∃ C : Finset (KEdge n), IsHamCycle C ∧
      ∀ e : KEdge n, e ∈ C ↔ ∃ i : Fin n,
        e.1 = s(L[i.val]'(by rw [hlen]; exact i.isLt),
                L[(i.val + 1) % n]'(by rw [hlen]; exact Nat.mod_lt _ (by omega))) := by
  have : NeZero n := ⟨by omega⟩
  let idxMap : Fin n → Fin n := fun i => L[i.val]'(by rw [hlen]; exact i.isLt)
  have hinj : Function.Injective idxMap := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective idxMap (Finite.injective_iff_bijective.mp hinj)
  let shift : Equiv.Perm (Fin n) := Equiv.addRight (1 : Fin n)
  let p : Equiv.Perm (Fin n) := τ.symm.trans (shift.trans τ)
  let mkFin : ℕ → Fin n := fun k => ⟨k % n, Nat.mod_lt k (by omega)⟩
  have hmk1 : mkFin 1 = (1 : Fin n) := Fin.ext rfl
  have hmk_add : ∀ k : ℕ, mkFin k + (1 : Fin n) = mkFin (k + 1) := fun k => Fin.ext (by
    rw [Fin.val_add]; dsimp [mkFin]; exact (Nat.add_mod k 1 n).symm)
  have hpow : ∀ (k : ℕ) (i : Fin n), (p ^ k) (τ i) = τ (i + mkFin k) := fun k i => by
    induction k with
    | zero =>
      have h0 : mkFin 0 = (0 : Fin n) := Fin.ext (Nat.zero_mod n)
      simp [h0]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change τ (τ.symm (τ (i + mkFin k)) + 1) = τ (i + mkFin (k + 1))
      rw [Equiv.symm_apply_apply, add_assoc, hmk_add]
  have hp_cycle : IsSingleCycle p := fun u v => by
    let i := τ.symm u
    let j := τ.symm v
    refine ⟨(j - i).val, (j - i).isLt, ?_⟩
    have hu : u = τ i := (Equiv.apply_symm_apply τ u).symm
    have hmk_ji : mkFin (j - i).val = j - i := Fin.ext (Nat.mod_eq_of_lt (j - i).isLt)
    rw [hu, hpow, hmk_ji, add_sub_cancel]
    exact Equiv.apply_symm_apply τ v
  have hp_step : ∀ i : Fin n, p (τ i) = τ (i + 1) := fun i => by
    have := hpow 1 i
    simpa only [pow_one, hmk1] using this
  let C : Finset (KEdge n) := Finset.univ.filter fun e => ∃ u : Fin n, e.1 = s(u, p u)
  refine ⟨C, ⟨hn, p, hp_cycle, fun e => by simp [C]⟩, fun e => ?_⟩
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, heq⟩
    refine ⟨τ.symm u, ?_⟩
    have hτu : L[(τ.symm u).val]'(by rw [hlen]; exact (τ.symm u).isLt) = u := by
      change τ (τ.symm u) = u; exact Equiv.apply_symm_apply τ u
    have hsucc : ((τ.symm u + 1 : Fin n).val) = ((τ.symm u).val + 1) % n := by
      rw [Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hτnext : L[((τ.symm u).val + 1) % n]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = p u := by
      have h1 : L[((τ.symm u).val + 1) % n]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) =
          L[(τ.symm u + 1 : Fin n).val]'(by rw [hlen]; exact (τ.symm u + 1).isLt) :=
        getElem_congr_list rfl hsucc.symm _ _
      rw [h1]
      change τ (τ.symm u + 1) = p u
      conv_rhs => rw [← Equiv.apply_symm_apply τ u, hp_step]
    rw [heq, hτu, hτnext]
  · rintro ⟨i, heq⟩
    refine ⟨τ i, ?_⟩
    have hsucc : ((i + 1 : Fin n).val) = (i.val + 1) % n := by
      rw [Fin.val_add, Fin.val_one']
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hτnext : p (τ i) = L[(i.val + 1) % n]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) := by
      rw [hp_step]
      exact getElem_congr_list rfl hsucc _ _
    rw [heq, hτnext]; rfl

end HamCycleAndPolytope

/-- Nonemptiness of `tspPoly n` for `n ≥ 3` (witnessed by the canonical vertex-order cycle). -/
theorem tspPoly_nonempty {n : ℕ} (hn : 3 ≤ n) : (tspPoly n).Nonempty := by
  obtain ⟨C, hC, _⟩ := singleCycleOfNodupList hn (List.finRange n) List.length_finRange
    (List.nodup_finRange n)
  exact ⟨chiHam C, subset_convexHull ℚ _ ⟨C, hC, rfl⟩⟩

/-! ## Section 2: Theorem 8 — TSP Lower Bound via Face Projection to `pmPoly (2 * k)` -/

section Theorem8TSPLowerBound

private theorem kEdge_ordered_endpoints {m : ℕ} (e : KEdge m) :
    ∃ a b : Fin m, a < b ∧ e.1 = s(a, b) := by
  rcases e with ⟨es, hnd⟩
  induction es using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := by simpa [Sym2.IsDiag] using hnd
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact ⟨x, y, hlt, rfl⟩
    · exact absurd heq hne
    · exact ⟨y, x, hgt, Sym2.eq_swap⟩

private theorem kEdge_other_endpoint {m : ℕ} (e : KEdge m) (x : Fin m) (hx : x ∈ e.1) :
    ∃ y : Fin m, y ≠ x ∧ e.1 = s(x, y) := by
  rcases e with ⟨es, hnd⟩
  induction es using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := by simpa [Sym2.IsDiag] using hnd
    simp only [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨b, hne.symm, rfl⟩
    · exact ⟨a, hne, Sym2.eq_swap⟩

private theorem kEdge_toFinset_card' {m : ℕ} (e : KEdge m) : e.1.toFinset.card = 2 := by
  rcases e with ⟨es, hnd⟩
  induction es using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.IsDiag] using hnd
    rw [← Finset.card_pair huv]
    congr 1
    ext x
    simp

private theorem flatten_ofFn_length_4 {α : Type} {k : ℕ} (g : Fin k → List α)
    (hlen : ∀ s : Fin k, (g s).length = 4) :
    (List.ofFn g).flatten.length = 4 * k := by
  rw [List.length_flatten]
  have hmap : (List.ofFn g).map List.length = List.replicate k 4 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp only [List.length_map, List.length_ofFn] at h1
      simp [hlen ⟨i, h1⟩]
  rw [hmap, List.sum_replicate, smul_eq_mul]; ring

private theorem flatten_ofFn_getElem_4 {α : Type} {k : ℕ} (g : Fin k → List α)
    (hlen : ∀ s : Fin k, (g s).length = 4) (s : Fin k) (j : Fin 4)
    (h : 4 * s.val + j.val < (List.ofFn g).flatten.length) :
    (List.ofFn g).flatten[4 * s.val + j.val]'h = (g s)[j.val]'(by rw [hlen s]; exact j.isLt) := by
  induction k with
  | zero => exact Fin.elim0 s
  | succ k ih =>
    cases s using Fin.cases with
    | zero =>
      let bs := (List.ofFn (fun i : Fin k => g i.succ)).flatten
      have h0 : (List.ofFn g).flatten = g 0 ++ bs := by
        rw [List.ofFn_succ, List.flatten_cons]
      have hl : 4 * (0 : Fin (k + 1)).val + j.val < (g 0).length := by
        rw [hlen 0]; simp only [Fin.val_zero, mul_zero, zero_add]; exact j.isLt
      have hidx0 : 4 * (0 : Fin (k + 1)).val + j.val = j.val := by simp
      have hlt_app : 4 * (0 : Fin (k + 1)).val + j.val < (g 0 ++ bs).length := by
        rw [← h0]; exact h
      have h1 : (List.ofFn g).flatten[4 * (0 : Fin (k + 1)).val + j.val]'h =
          (g 0 ++ bs)[4 * (0 : Fin (k + 1)).val + j.val]'hlt_app :=
        getElem_congr_list h0 rfl h hlt_app
      have h2 : (g 0 ++ bs)[4 * (0 : Fin (k + 1)).val + j.val]'hlt_app =
          (g 0)[4 * (0 : Fin (k + 1)).val + j.val]'hl :=
        List.getElem_append_left hl
      have h3 : (g 0)[4 * (0 : Fin (k + 1)).val + j.val]'hl =
          (g 0)[j.val]'(by rw [hlen 0]; exact j.isLt) :=
        getElem_congr_list rfl hidx0 hl _
      exact h1.trans (h2.trans h3)
    | succ s' =>
      let bs := (List.ofFn (fun i : Fin k => g i.succ)).flatten
      have h0 : (List.ofFn g).flatten = g 0 ++ bs := by
        rw [List.ofFn_succ, List.flatten_cons]
      have hr : (g 0).length ≤ 4 * s'.succ.val + j.val := by rw [hlen 0]; simp; omega
      have hsub : 4 * s'.succ.val + j.val - (g 0).length = 4 * s'.val + j.val := by
        rw [hlen 0]; simp; omega
      have hlt' : 4 * s'.val + j.val < bs.length := by
        dsimp [bs]; rw [flatten_ofFn_length_4 _ (fun i => hlen i.succ)]; omega
      have hlt_app : 4 * s'.succ.val + j.val < (g 0 ++ bs).length := by
        rw [List.length_append]; omega
      have hget : (g 0 ++ bs)[4 * s'.succ.val + j.val]'hlt_app =
          bs[4 * s'.succ.val + j.val - (g 0).length]'_ :=
        List.getElem_append_right hr
      have hih := ih (fun i => g i.succ) (fun i => hlen i.succ) s' hlt'
      exact (getElem_congr_list h0 rfl h hlt_app).trans
        (hget.trans ((getElem_congr_list rfl hsub _ _).trans hih))

/-- **Theorem 8 (Fiorini–Pashkovich 2013/2015, `§4.3`, `[FP13-E4]`):** For `1 ≤ k` and `r ≤ 3`,
every uncapacitated flow extended formulation `(N, q, π)` of the TSP polytope `tspPoly (4 * k + r)`
has arc count at least `k.choose (k / 2)`. -/
theorem thm8_tsp_lower_bound {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ 3)
    {N : DiNet V A} {q : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (4 * k + r))) → ℚ)}
    (hEF : IsUncapFlowEF (tspPoly (4 * k + r)) N q π) :
    k.choose (k / 2) ≤ Fintype.card A := by
  let n := 4 * k + r
  have hn3 : 3 ≤ n := by omega
  obtain ⟨V', A', _, _, _, _, N', π', hST, _, _, _, hcard_le⟩ :=
    lemma3_acyclic_extension (tspPoly_nonneg n) (tspPoly_nonempty hn3)
      (tspPoly_bounded n) hEF
  let eN := Fintype.equivFin (KEdge n)
  let eM := Fintype.equivFin (KEdge (2 * k))
  let uVertex : Fin (2 * k) → Fin n := fun i => ⟨i.val, by omega⟩
  let wVertex : Fin (2 * k + r) → Fin n := fun j => ⟨2 * k + j.val, by omega⟩
  let uEdge : KEdge (2 * k) → KEdge n := fun e =>
    ⟨e.1.map uVertex, by
      rcases e with ⟨es, hnd⟩
      induction es using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := by simpa [Sym2.IsDiag] using hnd
        intro hd
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, uVertex, Fin.ext_iff] at hd
        exact hne (Fin.ext hd)⟩
  have huEdge_inj : Function.Injective uEdge := fun ⟨es1, _⟩ ⟨es2, _⟩ heq => by
    apply Subtype.ext
    dsimp only
    induction es1 using Sym2.ind with
    | _ a₁ b₁ =>
      induction es2 using Sym2.ind with
      | _ a₂ b₂ =>
        have h1 := congrArg Subtype.val heq
        simp only [uEdge, Sym2.map_mk, Sym2.eq_iff, uVertex, Fin.ext_iff] at h1
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : a₁ = a₂ := Fin.ext ha
          have hb' : b₁ = b₂ := Fin.ext hb
          rw [ha', hb']
        · have ha' : a₁ = b₂ := Fin.ext ha
          have hb' : b₁ = a₂ := Fin.ext hb
          rw [ha', hb', Sym2.eq_swap]
  let spokes : Fin (2 * k) → KEdge n := fun i =>
    ⟨s(uVertex i, wVertex ⟨i.val, by omega⟩), by simp [uVertex, wVertex, Fin.ext_iff]; omega⟩
  let chainEdge : Fin r → KEdge n := fun t =>
    ⟨s(wVertex ⟨2 * k - 1 + t.val, by omega⟩, wVertex ⟨2 * k + t.val, by omega⟩), by
      simp [wVertex, Fin.ext_iff]; omega⟩
  let forcedEdge : KEdge n → Prop := fun e =>
    (∃ i : Fin (2 * k), e = spokes i) ∨ (∃ t : Fin r, e = chainEdge t)
  let crossBad : KEdge n → Prop := fun e =>
    ¬ forcedEdge e ∧ ∃ i : Fin (2 * k), ∃ j : Fin (2 * k + r), e.1 = s(uVertex i, wVertex j)
  let cTsp : Fin (Fintype.card (KEdge n)) → ℚ := fun idx =>
    let e := eN.symm idx
    if forcedEdge e then 1 else if crossBad e then -1 else 0
  have hspokes_inj : Function.Injective spokes := fun i₁ i₂ heq => by
    have hs := congrArg (fun e : KEdge n => uVertex i₁ ∈ e.1) heq
    have hmem : uVertex i₁ ∈ (spokes i₁).1 := by simp [spokes]
    rw [hs] at hmem
    simp only [spokes, Sym2.mem_iff, uVertex, wVertex, Fin.ext_iff] at hmem
    rcases hmem with h1 | h2
    · exact Fin.ext h1
    · exfalso; omega
  have hchain_inj : Function.Injective chainEdge := fun t₁ t₂ heq => by
    have hs : wVertex ⟨2 * k + t₁.val, by omega⟩ ∈ (chainEdge t₁).1 := by simp [chainEdge]
    rw [heq] at hs
    simp only [chainEdge, Sym2.mem_iff, wVertex, Fin.ext_iff] at hs
    have hother : wVertex ⟨2 * k - 1 + t₁.val, by omega⟩ ∈ (chainEdge t₂).1 := by
      rw [← heq]; simp [chainEdge]
    simp only [chainEdge, Sym2.mem_iff, wVertex, Fin.ext_iff] at hother
    rcases hs with h1 | h2 <;> rcases hother with h3 | h4 <;> exact Fin.ext (by omega)
  have hforced_disj : Disjoint (Finset.univ.image spokes) (Finset.univ.image chainEdge) := by
    rw [Finset.disjoint_left]
    rintro e h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h2
    have hm : uVertex i ∈ (chainEdge t).1 := by rw [heq]; simp [spokes]
    simp only [chainEdge, Sym2.mem_iff, uVertex, wVertex, Fin.ext_iff] at hm
    rcases hm with h | h <;> omega
  let forcedSet : Finset (KEdge n) := Finset.univ.image spokes ∪ Finset.univ.image chainEdge
  have hforcedSet_mem : ∀ e : KEdge n, e ∈ forcedSet ↔ forcedEdge e := fun e => by
    simp only [forcedSet, forcedEdge, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact or_congr ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
      ⟨fun ⟨t, h⟩ => ⟨t, h.symm⟩, fun ⟨t, h⟩ => ⟨t, h.symm⟩⟩
  have hforcedSet_card : forcedSet.card = 2 * k + r := by
    dsimp only [forcedSet]
    rw [Finset.card_union_of_disjoint hforced_disj,
      Finset.card_image_of_injective _ hspokes_inj,
      Finset.card_image_of_injective _ hchain_inj,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hub : ∑ e : KEdge n, (if forcedEdge e then (1 : ℚ) else 0) = (2 * k + r : ℚ) := by
    have : (∑ e : KEdge n, if forcedEdge e then (1 : ℚ) else 0) = (forcedSet.card : ℚ) := by
      rw [← Finset.sum_filter (p := forcedEdge) (f := fun _ => (1 : ℚ))]
      have hflt : Finset.univ.filter forcedEdge = forcedSet := by
        ext e; simp [hforcedSet_mem]
      rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [this, hforcedSet_card]; push_cast; rfl
  have hdot_le : ∀ C : Finset (KEdge n), cTsp ⬝ᵥ chiHam C ≤ (2 * k + r : ℚ) := fun C => by
    rw [← hub, dotProduct, ← Equiv.sum_comp eN]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [cTsp, chiHam, Equiv.symm_apply_apply]
    split_ifs <;> norm_num
  have hvalid : ∀ x ∈ tspPoly n, cTsp ⬝ᵥ x ≤ (2 * k + r : ℚ) := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨C, _, rfl⟩; exact hdot_le C
    · intro x hx y hy a b ha hb hab
      change cTsp ⬝ᵥ (a • x + b • y) ≤ (2 * k + r : ℚ)
      change cTsp ⬝ᵥ x ≤ (2 * k + r : ℚ) at hx
      change cTsp ⬝ᵥ y ≤ (2 * k + r : ℚ) at hy
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc a * (cTsp ⬝ᵥ x) + b * (cTsp ⬝ᵥ y)
          ≤ a * (2 * k + r : ℚ) + b * (2 * k + r : ℚ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (2 * k + r : ℚ) := by rw [← add_mul, hab, one_mul]
  let coordProj : (Fin (Fintype.card (KEdge n)) → ℚ) →ₗ[ℚ]
      (Fin (Fintype.card (KEdge (2 * k))) → ℚ) :=
    { toFun := fun x idx => x (eN (uEdge (eM.symm idx)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hback : ∀ M : Finset (KEdge (2 * k)), IsPerfectMatching M →
      ∃ C : Finset (KEdge n), IsHamCycle C ∧ cTsp ⬝ᵥ chiHam C = (2 * k + r : ℚ) ∧
        coordProj (chiHam C) = chiPM M := fun M hM => by
    have hM_card : M.card = k := by
      have hcov : (Finset.univ : Finset (Fin (2 * k))) = M.biUnion fun e => e.1.toFinset := by
        ext u; simp only [Finset.mem_univ, Finset.mem_biUnion, Sym2.mem_toFinset, true_iff]
        obtain ⟨e, ⟨heM, hue⟩, _⟩ := hM u; exact ⟨e, heM, hue⟩
      have hdisj : (M : Set (KEdge (2 * k))).PairwiseDisjoint fun e => e.1.toFinset := by
        intro e₁ he₁ e₂ he₂ hne; dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro u hu₁ hu₂
        obtain ⟨_, _, huniq⟩ := hM u
        exact hne ((huniq e₁ ⟨he₁, Sym2.mem_toFinset.mp hu₁⟩).trans
          (huniq e₂ ⟨he₂, Sym2.mem_toFinset.mp hu₂⟩).symm)
      have h2 : ∀ e ∈ M, e.1.toFinset.card = 2 := fun e _ => kEdge_toFinset_card' e
      have hcard := congrArg Finset.card hcov
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj,
        Finset.sum_congr rfl h2] at hcard
      simp only [Finset.sum_const, smul_eq_mul, mul_comm] at hcard
      omega
    let lastIdx : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
    obtain ⟨eLast, ⟨heLastM, hLastMem⟩, _⟩ := hM lastIdx
    obtain ⟨aLast, haLast_ne, haLast_eq⟩ := kEdge_other_endpoint eLast lastIdx hLastMem
    let M' := M.erase eLast
    have hM'_card : M'.card = k - 1 := by rw [Finset.card_erase_of_mem heLastM, hM_card]
    let eM' : Fin (k - 1) ≃ M' :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM'_card]) |>.symm
    let edgeAt : Fin k → KEdge (2 * k) := fun s =>
      if hs : s.val < k - 1 then (eM' ⟨s.val, hs⟩).1 else eLast
    let pairAt : Fin k → Fin (2 * k) × Fin (2 * k) := fun s =>
      if hs : s.val < k - 1 then
        let ex := kEdge_ordered_endpoints (eM' ⟨s.val, hs⟩).1
        (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
      else (aLast, lastIdx)
    have hpair_spec : ∀ s : Fin k,
        (pairAt s).1 ≠ (pairAt s).2 ∧ (edgeAt s).1 = s((pairAt s).1, (pairAt s).2) := fun s => by
      by_cases hs : s.val < k - 1
      · simp only [pairAt, edgeAt, hs, ↓reduceDIte]
        have h := Classical.choose_spec (Classical.choose_spec
          (kEdge_ordered_endpoints (eM' ⟨s.val, hs⟩).1))
        exact ⟨ne_of_lt h.1, h.2⟩
      · simp only [pairAt, edgeAt, hs, ↓reduceDIte]
        exact ⟨haLast_ne, haLast_eq.trans Sym2.eq_swap⟩
    have hedgeAt_mem : ∀ s : Fin k, edgeAt s ∈ M := fun s => by
      by_cases hs : s.val < k - 1
      · simp only [edgeAt, hs, ↓reduceDIte]
        exact Finset.mem_of_mem_erase (eM' ⟨s.val, hs⟩).2
      · simp only [edgeAt, hs, ↓reduceDIte]; exact heLastM
    have hedgeAt_surj : ∀ e ∈ M, ∃ s : Fin k, edgeAt s = e := fun e he => by
      by_cases heq : e = eLast
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        simp only [edgeAt, lt_self_iff_false, ↓reduceDIte, heq]
      · have heM' : e ∈ M' := Finset.mem_erase.mpr ⟨heq, he⟩
        let t := eM'.symm ⟨e, heM'⟩
        refine ⟨⟨t.val, by omega⟩, ?_⟩
        have hlt : t.val < k - 1 := t.isLt
        simp only [edgeAt, hlt, ↓reduceDIte]
        exact congrArg Subtype.val (eM'.apply_symm_apply ⟨e, heM'⟩)
    let mkBlk : Fin k → List (Fin n) := fun s =>
      [wVertex ⟨(pairAt s).1.val, by omega⟩,
       uVertex (pairAt s).1,
       uVertex (pairAt s).2,
       wVertex ⟨(pairAt s).2.val, by omega⟩]
    let blocks : List (List (Fin n)) := List.ofFn mkBlk
    let tailW : List (Fin n) := List.ofFn fun t : Fin r => wVertex ⟨2 * k + t.val, by omega⟩
    let L : List (Fin n) := blocks.flatten ++ tailW
    have hblk4 : ∀ s : Fin k, (mkBlk s).length = 4 := fun _ => rfl
    have hblocks_len : blocks.flatten.length = 4 * k := flatten_ofFn_length_4 mkBlk hblk4
    have hL_len : L.length = n := by
      rw [List.length_append, hblocks_len, List.length_ofFn]
    have hblock_mem : ∀ s : Fin k,
        wVertex ⟨(pairAt s).1.val, by omega⟩ ∈ L ∧ uVertex (pairAt s).1 ∈ L ∧
        uVertex (pairAt s).2 ∈ L ∧ wVertex ⟨(pairAt s).2.val, by omega⟩ ∈ L := fun s => by
      have hmem_blk : mkBlk s ∈ blocks := List.mem_ofFn.mpr ⟨s, rfl⟩
      have hin : ∀ z ∈ mkBlk s, z ∈ L := fun z hz =>
        List.mem_append.mpr (Or.inl (List.mem_flatten.mpr ⟨_, hmem_blk, hz⟩))
      exact ⟨hin _ (by simp [mkBlk]), hin _ (by simp [mkBlk]),
        hin _ (by simp [mkBlk]), hin _ (by simp [mkBlk])⟩
    have hL_surj : ∀ v : Fin n, v ∈ L := fun v => by
      by_cases hv1 : v.val < 2 * k
      · let i : Fin (2 * k) := ⟨v.val, hv1⟩
        obtain ⟨e, ⟨heM, hie⟩, _⟩ := hM i
        obtain ⟨s, rfl⟩ := hedgeAt_surj e heM
        rw [(hpair_spec s).2, Sym2.mem_iff] at hie
        rcases hie with hi | hi
        · have hv_eq : v = uVertex (pairAt s).1 := Fin.ext (by dsimp [uVertex, i] at *; rw [← hi])
          rw [hv_eq]; exact (hblock_mem s).2.1
        · have hv_eq : v = uVertex (pairAt s).2 := Fin.ext (by dsimp [uVertex, i] at *; rw [← hi])
          rw [hv_eq]; exact (hblock_mem s).2.2.1
      · by_cases hv2 : v.val < 4 * k
        · let i : Fin (2 * k) := ⟨v.val - 2 * k, by omega⟩
          obtain ⟨e, ⟨heM, hie⟩, _⟩ := hM i
          obtain ⟨s, rfl⟩ := hedgeAt_surj e heM
          rw [(hpair_spec s).2, Sym2.mem_iff] at hie
          rcases hie with hi | hi
          · have hv_eq : v = wVertex ⟨(pairAt s).1.val, by omega⟩ :=
              Fin.ext (by dsimp [wVertex]; rw [← hi]; dsimp [i]; omega)
            rw [hv_eq]; exact (hblock_mem s).1
          · have hv_eq : v = wVertex ⟨(pairAt s).2.val, by omega⟩ :=
              Fin.ext (by dsimp [wVertex]; rw [← hi]; dsimp [i]; omega)
            rw [hv_eq]; exact (hblock_mem s).2.2.2
        · let t : Fin r := ⟨v.val - 4 * k, by omega⟩
          have hv_eq : v = wVertex ⟨2 * k + t.val, by omega⟩ :=
            Fin.ext (by dsimp [wVertex, t]; omega)
          rw [hv_eq]
          exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨t, rfl⟩))
    have hL_inj : Function.Injective (fun i : Fin n => L[i.val]'(by rw [hL_len]; exact i.isLt)) :=
      (Finite.surjective_iff_bijective.mp fun v => by
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hL_surj v)
        exact ⟨⟨j, by rw [← hL_len]; exact hj⟩, hjeq⟩).1
    have hL_nd : L.Nodup := List.pairwise_iff_getElem.mpr fun i j hi hj hlt heq => by
      have hij_eq := hL_inj (a₁ := ⟨i, hL_len ▸ hi⟩) (a₂ := ⟨j, hL_len ▸ hj⟩) heq
      exact Nat.ne_of_lt hlt (congrArg Fin.val hij_eq)
    have hL_congr : ∀ {a b : ℕ} {ha : a < L.length} (hb : b < L.length), a = b →
        L[a]'ha = L[b]'hb := fun _ hab => by subst hab; rfl
    obtain ⟨C, hC_ham, hC_edge⟩ := singleCycleOfNodupList hn3 L hL_len hL_nd
    have hL_get_blk : ∀ (s : Fin k) (j : Fin 4),
        L[4 * s.val + j.val]'(by rw [hL_len]; omega) =
          (mkBlk s)[j.val]'(by rw [hblk4 s]; exact j.isLt) := fun s j => by
      have hidx_lt : 4 * s.val + j.val < blocks.flatten.length := by rw [hblocks_len]; omega
      rw [List.getElem_append_left hidx_lt]
      exact flatten_ofFn_getElem_4 mkBlk hblk4 s j hidx_lt
    have hL_get_tail : ∀ t : Fin r,
        L[4 * k + t.val]'(by rw [hL_len]; omega) = wVertex ⟨2 * k + t.val, by omega⟩ := fun t => by
      have hge : blocks.flatten.length ≤ 4 * k + t.val := by rw [hblocks_len]; omega
      rw [List.getElem_append_right hge]
      have hsub : 4 * k + t.val - blocks.flatten.length = t.val := by rw [hblocks_len]; omega
      exact (getElem_congr_list rfl hsub _ (by simp [tailW])).trans (by simp [tailW])
    have hspokes_in : ∀ i : Fin (2 * k), spokes i ∈ C := fun i => by
      obtain ⟨e, ⟨heM, hie⟩, _⟩ := hM i
      obtain ⟨s, rfl⟩ := hedgeAt_surj e heM
      rw [(hpair_spec s).2, Sym2.mem_iff] at hie
      rcases hie with rfl | rfl
      · refine (hC_edge _).mpr ⟨⟨4 * s.val, by omega⟩, ?_⟩
        have hmod : (4 * s.val + 1) % n = 4 * s.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h0 := hL_get_blk s ⟨0, by omega⟩
        have h1 := hL_get_blk s ⟨1, by omega⟩
        dsimp [mkBlk] at h0 h1
        rw [hL_congr (by rw [hL_len]; omega) hmod, h0, h1]
        dsimp only [spokes]; rw [Sym2.eq_swap]
      · refine (hC_edge _).mpr ⟨⟨4 * s.val + 2, by omega⟩, ?_⟩
        have hmod : (4 * s.val + 2 + 1) % n = 4 * s.val + 3 := Nat.mod_eq_of_lt (by omega)
        have h2 := hL_get_blk s ⟨2, by omega⟩
        have h3 := hL_get_blk s ⟨3, by omega⟩
        dsimp [mkBlk] at h2 h3
        rw [hL_congr (by rw [hL_len]; omega) hmod, h2, h3]
    have hchain_in : ∀ t : Fin r, chainEdge t ∈ C := fun t => by
      by_cases ht0 : t.val = 0
      · refine (hC_edge _).mpr ⟨⟨4 * (k - 1) + 3, by omega⟩, ?_⟩
        have hmod : (4 * (k - 1) + 3 + 1) % n = 4 * k := by
          have : 4 * (k - 1) + 3 + 1 = 4 * k := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hs_last : (pairAt ⟨k - 1, by omega⟩).2 = lastIdx := by
          simp [pairAt, lt_self_iff_false]
        have h3 := hL_get_blk ⟨k - 1, by omega⟩ ⟨3, by omega⟩
        have ht := hL_get_tail ⟨0, by omega⟩
        dsimp [mkBlk] at h3
        have hv_last : (pairAt ⟨k - 1, by omega⟩).2.val = lastIdx.val :=
          congrArg Fin.val hs_last
        have hfin_last :
            (⟨(pairAt ⟨k - 1, by omega⟩).2.val, by omega⟩ : Fin (2 * k + r)) =
              ⟨lastIdx.val, by omega⟩ := Fin.ext hv_last
        have h3' : L[4 * (k - 1) + 3]'(by rw [hL_len]; omega) =
            wVertex ⟨lastIdx.val, by omega⟩ := h3.trans (congrArg wVertex hfin_last)
        have ht' : L[4 * k]'(by rw [hL_len]; omega) = wVertex ⟨2 * k, by omega⟩ := ht
        rw [hL_congr (by rw [hL_len]; omega) hmod, h3', ht']
        dsimp only [chainEdge]
        exact congrArg₂ (fun x y : Fin n => s(x, y))
          (Fin.ext (by dsimp [wVertex, lastIdx]; omega))
          (Fin.ext (by dsimp [wVertex]; omega))
      · refine (hC_edge _).mpr ⟨⟨4 * k + (t.val - 1), by omega⟩, ?_⟩
        have ht_lt : 4 * k + (t.val - 1) + 1 < n := by have := t.isLt; omega
        have hmod : (4 * k + (t.val - 1) + 1) % n = 4 * k + t.val := by
          rw [Nat.mod_eq_of_lt ht_lt]; omega
        have ha := hL_get_tail ⟨t.val - 1, by omega⟩
        have hb := hL_get_tail t
        rw [hL_congr (by rw [hL_len]; omega) hmod, ha, hb]
        dsimp only [chainEdge]
        exact congrArg₂ (fun x y : Fin n => s(x, y))
          (Fin.ext (by dsimp [wVertex]; omega)) rfl
    have hM_edge_in : ∀ s : Fin k, uEdge (edgeAt s) ∈ C := fun s => by
      refine (hC_edge _).mpr ⟨⟨4 * s.val + 1, by omega⟩, ?_⟩
      have hmod : (4 * s.val + 1 + 1) % n = 4 * s.val + 2 := Nat.mod_eq_of_lt (by omega)
      have h1 := hL_get_blk s ⟨1, by omega⟩
      have h2 := hL_get_blk s ⟨2, by omega⟩
      dsimp [mkBlk] at h1 h2
      rw [hL_congr (by rw [hL_len]; omega) hmod, h1, h2]
      simp only [uEdge, (hpair_spec s).2, Sym2.map_mk]
    have hforced_in : ∀ e : KEdge n, forcedEdge e → e ∈ C := by
      rintro e (⟨i, rfl⟩ | ⟨t, rfl⟩)
      · exact hspokes_in i
      · exact hchain_in t
    have hno_bad : ∀ e ∈ C, ¬ crossBad e := fun e he hbad => by
      obtain ⟨idx, hidx⟩ := (hC_edge e).mp he
      have hnot_forced : ¬ forcedEdge e := hbad.1
      have hstep_case : ∀ i : Fin n,
          e.1 = s(L[i.val]'(by rw [hL_len]; exact i.isLt),
                  L[(i.val + 1) % n]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) →
          forcedEdge e ∨ (∃ s : Fin k, e = uEdge (edgeAt s)) ∨
          (∃ j₁ j₂ : Fin (2 * k + r), e.1 = s(wVertex j₁, wVertex j₂)) := fun i hi => by
        by_cases hil : i.val < 4 * k
        · let s : Fin k := ⟨i.val / 4, by omega⟩
          have hdiv := Nat.div_add_mod i.val 4
          rcases Nat.mod_lt i.val (by omega : 0 < 4) with hm4
          interval_cases hm_val : i.val % 4
          · have his : i.val = 4 * s.val := by dsimp [s]; omega
            have hmod : (i.val + 1) % n = 4 * s.val + 1 := by
              rw [his]; exact Nat.mod_eq_of_lt (by dsimp [n]; omega)
            have h0 := hL_get_blk s ⟨0, by omega⟩; have h1 := hL_get_blk s ⟨1, by omega⟩
            dsimp [mkBlk] at h0 h1
            left; left; refine ⟨(pairAt s).1, Subtype.ext ?_⟩
            rw [hi, hL_congr (by rw [hL_len]; omega) his,
              hL_congr (by rw [hL_len]; omega) hmod, h0, h1]
            dsimp only [spokes]; rw [Sym2.eq_swap]
          · have his : i.val = 4 * s.val + 1 := by dsimp [s]; omega
            have hmod : (i.val + 1) % n = 4 * s.val + 2 := by
              rw [his]; exact Nat.mod_eq_of_lt (by dsimp [n]; omega)
            have h1 := hL_get_blk s ⟨1, by omega⟩; have h2 := hL_get_blk s ⟨2, by omega⟩
            dsimp [mkBlk] at h1 h2
            right; left; refine ⟨s, Subtype.ext ?_⟩
            rw [hi, hL_congr (by rw [hL_len]; omega) his,
              hL_congr (by rw [hL_len]; omega) hmod, h1, h2]
            simp only [uEdge, (hpair_spec s).2, Sym2.map_mk]
          · have his : i.val = 4 * s.val + 2 := by dsimp [s]; omega
            have hmod : (i.val + 1) % n = 4 * s.val + 3 := by
              rw [his]; exact Nat.mod_eq_of_lt (by dsimp [n]; omega)
            have h2 := hL_get_blk s ⟨2, by omega⟩; have h3 := hL_get_blk s ⟨3, by omega⟩
            dsimp [mkBlk] at h2 h3
            left; left; refine ⟨(pairAt s).2, Subtype.ext ?_⟩
            rw [hi, hL_congr (by rw [hL_len]; omega) his,
              hL_congr (by rw [hL_len]; omega) hmod, h2, h3]
          · have his : i.val = 4 * s.val + 3 := by dsimp [s]; omega
            have h3 := hL_get_blk s ⟨3, by omega⟩
            dsimp [mkBlk] at h3
            by_cases hs_last : s.val + 1 < k
            · have hmod : (i.val + 1) % n = 4 * (s.val + 1) := by
                rw [his]; exact Nat.mod_eq_of_lt (by omega)
              have h0 := hL_get_blk ⟨s.val + 1, hs_last⟩ ⟨0, by omega⟩
              dsimp [mkBlk] at h0
              right; right; refine ⟨⟨(pairAt s).2.val, by omega⟩,
                ⟨(pairAt ⟨s.val + 1, hs_last⟩).1.val, by omega⟩, ?_⟩
              rw [hi, hL_congr (by rw [hL_len]; omega) his,
                hL_congr (by rw [hL_len]; omega) hmod, h3, h0]
            · have his_end : i.val + 1 = 4 * k := by omega
              by_cases hr0 : r = 0
              · have hmod : (i.val + 1) % n = 0 := by rw [his_end]; simp [n, hr0]
                have h0 := hL_get_blk ⟨0, by omega⟩ ⟨0, by omega⟩
                dsimp [mkBlk] at h0
                right; right; refine ⟨⟨(pairAt s).2.val, by omega⟩,
                  ⟨(pairAt ⟨0, by omega⟩).1.val, by omega⟩, ?_⟩
                rw [hi, hL_congr (by rw [hL_len]; omega) his,
                  hL_congr (by rw [hL_len]; omega) hmod, h3, h0]
              · have hmod : (i.val + 1) % n = 4 * k := by
                  rw [his_end]; exact Nat.mod_eq_of_lt (by omega)
                have ht := hL_get_tail ⟨0, by omega⟩
                have hs_eq : s = ⟨k - 1, by omega⟩ := by
                  have hslt : i.val / 4 < k := s.isLt
                  have hsge : ¬ (i.val / 4 + 1 < k) := hs_last
                  exact Fin.ext (by dsimp [s]; omega)
                have hpair_last : (pairAt s).2 = lastIdx := by simp [hs_eq, pairAt]
                have hv_last : (pairAt s).2.val = lastIdx.val := congrArg Fin.val hpair_last
                have hfin_last :
                    (⟨(pairAt s).2.val, by omega⟩ : Fin (2 * k + r)) =
                      ⟨lastIdx.val, by omega⟩ := Fin.ext hv_last
                have h3' : L[4 * s.val + 3]'(by rw [hL_len]; omega) =
                    wVertex ⟨lastIdx.val, by omega⟩ :=
                  h3.trans (congrArg wVertex hfin_last)
                have ht' : L[4 * k]'(by rw [hL_len]; omega) = wVertex ⟨2 * k, by omega⟩ := ht
                left; right; refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
                rw [hi, hL_congr (by rw [hL_len]; omega) his,
                  hL_congr (by rw [hL_len]; omega) hmod, h3', ht']
                dsimp only [chainEdge]
                exact congrArg₂ (fun x y : Fin n => s(x, y)) rfl rfl
        · let t : Fin r := ⟨i.val - 4 * k, by omega⟩
          have his : i.val = 4 * k + t.val := by dsimp [t]; omega
          have h1 := hL_get_tail t
          by_cases ht_last : t.val + 1 < r
          · have hmod : (i.val + 1) % n = 4 * k + (t.val + 1) := by
              rw [his]; exact Nat.mod_eq_of_lt (by dsimp [n]; have := t.isLt; omega)
            have h2 := hL_get_tail ⟨t.val + 1, ht_last⟩
            left; right; refine ⟨⟨t.val + 1, ht_last⟩, Subtype.ext ?_⟩
            rw [hi, hL_congr (by rw [hL_len]; omega) his,
              hL_congr (by rw [hL_len]; omega) hmod, h1, h2]
            dsimp only [chainEdge]
            exact congrArg₂ (fun x y : Fin n => s(x, y))
              (Fin.ext (by dsimp [wVertex]; omega)) rfl
          · have hmod : (i.val + 1) % n = 0 := by
              have : i.val + 1 = n := by omega
              rw [this, Nat.mod_self]
            have h0 := hL_get_blk ⟨0, by omega⟩ ⟨0, by omega⟩
            dsimp [mkBlk] at h0
            right; right; refine ⟨⟨2 * k + t.val, by omega⟩,
              ⟨(pairAt ⟨0, by omega⟩).1.val, by omega⟩, ?_⟩
            rw [hi, hL_congr (by rw [hL_len]; omega) his,
              hL_congr (by rw [hL_len]; omega) hmod, h1, h0]
      rcases hstep_case idx hidx with hf | ⟨s, rfl⟩ | ⟨j₁, j₂, hw_eq⟩
      · exact hnot_forced hf
      · obtain ⟨i₀, j₀, hbad_eq⟩ := hbad.2
        have hm2 : wVertex j₀ ∈ (uEdge (edgeAt s)).1 := by rw [hbad_eq]; simp
        simp only [uEdge, (hpair_spec s).2, Sym2.map_mk, Sym2.mem_iff, uVertex, wVertex,
          Fin.ext_iff] at hm2
        rcases hm2 with h | h <;> omega
      · obtain ⟨i₀, j₀, hbad_eq⟩ := hbad.2
        have hm : uVertex i₀ ∈ s(wVertex j₁, wVertex j₂) := by rw [← hw_eq, hbad_eq]; simp
        simp only [Sym2.mem_iff, uVertex, wVertex, Fin.ext_iff] at hm
        rcases hm with h | h <;> omega
    refine ⟨C, hC_ham, ?_, ?_⟩
    · rw [← hub, dotProduct, ← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [cTsp, chiHam, eN, Equiv.symm_apply_apply]
      by_cases hf : forcedEdge e
      · have heC := hforced_in e hf
        simp only [hf, heC, ↓reduceIte, mul_one]
      · by_cases hb : crossBad e
        · have heC : e ∉ C := fun hc => hno_bad e hc hb
          simp only [hf, hb, heC, ↓reduceIte, mul_zero]
        · by_cases heC : e ∈ C <;> simp only [hf, hb, heC, ↓reduceIte, zero_mul]
    · ext idx
      let e := eM.symm idx
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, chiHam, eN, Equiv.symm_apply_apply,
        chiPM]
      by_cases heM : e ∈ M
      · obtain ⟨s, hs_eq⟩ := hedgeAt_surj e heM
        have heC : uEdge e ∈ C := hs_eq ▸ hM_edge_in s
        change (if uEdge e ∈ C then (1 : ℚ) else 0) = if e ∈ M then 1 else 0
        simp only [heC, heM, ↓reduceIte]
      · have heC : uEdge e ∉ C := fun hc => by
          obtain ⟨i, hiu⟩ := (hC_edge (uEdge e)).mp hc
          have hfu : ¬ forcedEdge (uEdge e) := by
            rintro (⟨i₀, heq⟩ | ⟨t₀, heq⟩)
            · have hm : wVertex ⟨i₀.val, by omega⟩ ∈ (uEdge e).1 := by rw [heq]; simp [spokes]
              rcases e with ⟨es, _⟩; induction es using Sym2.ind with
              | _ a b =>
                simp only [uEdge, Sym2.map_mk, Sym2.mem_iff, uVertex, wVertex,
                  Fin.ext_iff] at hm
                rcases hm with h | h <;> omega
            · have hm : wVertex ⟨2 * k + t₀.val, by omega⟩ ∈ (uEdge e).1 := by
                rw [heq]; simp [chainEdge]
              rcases e with ⟨es, _⟩; induction es using Sym2.ind with
              | _ a b =>
                simp only [uEdge, Sym2.map_mk, Sym2.mem_iff, uVertex, wVertex,
                  Fin.ext_iff] at hm
                rcases hm with h | h <;> omega
          have hstep : ∃ s : Fin k, uEdge e = uEdge (edgeAt s) := by
            by_cases hil : i.val < 4 * k
            · let s : Fin k := ⟨i.val / 4, by omega⟩
              rcases Nat.mod_lt i.val (by omega : 0 < 4) with hm4
              interval_cases hm_val : i.val % 4
              · exfalso; apply hfu; left; refine ⟨(pairAt s).1, Subtype.ext ?_⟩
                have his : i.val = 4 * s.val := by dsimp [s]; omega
                have hmod : (i.val + 1) % n = 4 * s.val + 1 := by
                  rw [his]; exact Nat.mod_eq_of_lt (by dsimp [n]; omega)
                have h0 := hL_get_blk s ⟨0, by omega⟩; have h1 := hL_get_blk s ⟨1, by omega⟩
                dsimp [mkBlk] at h0 h1
                rw [hiu, hL_congr (by rw [hL_len]; omega) his,
                  hL_congr (by rw [hL_len]; omega) hmod, h0, h1]
                dsimp only [spokes]; rw [Sym2.eq_swap]
              · refine ⟨s, Subtype.ext ?_⟩
                have his : i.val = 4 * s.val + 1 := by dsimp [s]; omega
                have hmod : (i.val + 1) % n = 4 * s.val + 2 := by
                  rw [his]; exact Nat.mod_eq_of_lt (by dsimp [n]; omega)
                have h1 := hL_get_blk s ⟨1, by omega⟩; have h2 := hL_get_blk s ⟨2, by omega⟩
                dsimp [mkBlk] at h1 h2
                rw [hiu, hL_congr (by rw [hL_len]; omega) his,
                  hL_congr (by rw [hL_len]; omega) hmod, h1, h2]
                simp only [uEdge, (hpair_spec s).2, Sym2.map_mk]
              · exfalso; apply hfu; left; refine ⟨(pairAt s).2, Subtype.ext ?_⟩
                have his : i.val = 4 * s.val + 2 := by dsimp [s]; omega
                have hmod : (i.val + 1) % n = 4 * s.val + 3 := by
                  rw [his]; exact Nat.mod_eq_of_lt (by dsimp [n]; omega)
                have h2 := hL_get_blk s ⟨2, by omega⟩; have h3 := hL_get_blk s ⟨3, by omega⟩
                dsimp [mkBlk] at h2 h3
                rw [hiu, hL_congr (by rw [hL_len]; omega) his,
                  hL_congr (by rw [hL_len]; omega) hmod, h2, h3]
              · exfalso
                have his : i.val = 4 * s.val + 3 := by dsimp [s]; omega
                have h3 := hL_get_blk s ⟨3, by omega⟩; dsimp [mkBlk] at h3
                have hm : L[i.val]'(by rw [hL_len]; exact i.isLt) ∈ (uEdge e).1 := by
                  rw [hiu]; simp
                rw [hL_congr (by rw [hL_len]; omega) his, h3] at hm
                rcases e with ⟨es, _⟩; induction es using Sym2.ind with
                | _ a b =>
                  simp only [uEdge, Sym2.map_mk, Sym2.mem_iff, uVertex, wVertex,
                    Fin.ext_iff] at hm
                  rcases hm with h | h <;> omega
            · exfalso
              have hm : L[i.val]'(by rw [hL_len]; exact i.isLt) ∈ (uEdge e).1 := by
                rw [hiu]; simp
              have his : i.val = 4 * k + (i.val - 4 * k) := by omega
              have ht := hL_get_tail ⟨i.val - 4 * k, by omega⟩
              rw [hL_congr (by rw [hL_len]; omega) his, ht] at hm
              rcases e with ⟨es, _⟩; induction es using Sym2.ind with
              | _ a b =>
                simp only [uEdge, Sym2.map_mk, Sym2.mem_iff, uVertex, wVertex,
                  Fin.ext_iff] at hm
                rcases hm with h | h <;> omega
          obtain ⟨s, hs⟩ := hstep
          have heq : e = edgeAt s := huEdge_inj hs
          exact heM (heq ▸ hedgeAt_mem s)
        split_ifs <;> first | rfl | exact absurd ‹_› heM | exact absurd ‹_› heC
  let M₀ : Finset (KEdge (2 * k)) := Finset.univ.image fun s : Fin k =>
    ⟨s(⟨2 * s.val, by omega⟩, ⟨2 * s.val + 1, by omega⟩), by simp [Fin.ext_iff]⟩
  have hM₀_pm : IsPerfectMatching M₀ := fun u => by
    let s : Fin k := ⟨u.val / 2, by omega⟩
    let e₀ : KEdge (2 * k) := ⟨s(⟨2 * s.val, by omega⟩, ⟨2 * s.val + 1, by omega⟩), by
      simp [Fin.ext_iff]⟩
    refine ⟨e₀, ⟨Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · simp only [e₀, Sym2.mem_iff, Fin.ext_iff, s]; omega
    · rintro e ⟨heM, hue⟩
      obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp heM
      simp only [Sym2.mem_iff, Fin.ext_iff] at hue
      have hs' : s' = s := Fin.ext (by dsimp [s]; omega)
      subst hs'; rfl
  obtain ⟨C₀, hC₀_ham, hC₀_val, _⟩ := hback M₀ hM₀_pm
  let F_tsp : Set (Fin (Fintype.card (KEdge n)) → ℚ) :=
    {x | x ∈ tspPoly n ∧ cTsp ⬝ᵥ x = (2 * k + r : ℚ)}
  have hface : IsFace (tspPoly n) F_tsp :=
    ⟨fun _ hx => hx.1, Or.inr ⟨cTsp, (2 * k + r : ℚ), hvalid, rfl⟩⟩
  have hF_ne : F_tsp.Nonempty :=
    ⟨chiHam C₀, ⟨subset_convexHull ℚ _ ⟨C₀, hC₀_ham, rfl⟩, hC₀_val⟩⟩
  obtain ⟨Keep, hEF_F_all, _, _, _, hcard_F_all⟩ := lemma5_face_stPath_ef hST hface hF_ne
  let decKeep : DecidablePred Keep := Classical.decPred Keep
  have hEF_F := hEF_F_all decKeep
  have himg : coordProj '' F_tsp = pmPoly (2 * k) := by
    have hF_conv : F_tsp = convexHull ℚ {s ∈ {x : Fin (Fintype.card (KEdge n)) → ℚ |
        ∃ C : Finset (KEdge n), IsHamCycle C ∧ x = chiHam C} |
        cTsp ⬝ᵥ s = (2 * k + r : ℚ)} :=
      convexHull_face_eq_filter _ cTsp (2 * k + r : ℚ) fun s hs => by
        rcases hs with ⟨C, _, rfl⟩; exact hdot_le C
    rw [hF_conv, pmPoly, LinearMap.image_convexHull]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨⟨C, hC, rfl⟩, hdot⟩, rfl⟩
      have heq_sum : ∑ e : KEdge n, ((if forcedEdge e then (1 : ℚ) else 0) -
          if e ∈ C then (if forcedEdge e then 1 else if crossBad e then -1 else 0) else 0) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hsum_c : ∑ e : KEdge n,
            (if e ∈ C then (if forcedEdge e then (1 : ℚ) else if crossBad e then -1 else 0)
              else 0) = (2 * k + r : ℚ) := by
          rw [← hdot, dotProduct, ← Equiv.sum_comp eN]
          exact Finset.sum_congr rfl fun e _ => by
            dsimp only [cTsp, chiHam, eN]; simp only [Equiv.symm_apply_apply]
            split_ifs <;> ring
        linarith
      have hterm0 : ∀ e : KEdge n, ((if forcedEdge e then (1 : ℚ) else 0) -
          if e ∈ C then (if forcedEdge e then 1 else if crossBad e then -1 else 0) else 0) = 0 :=
        fun e => (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => by split_ifs <;> norm_num)).mp
          heq_sum e (Finset.mem_univ _)
      have hsp_in : ∀ i : Fin (2 * k), spokes i ∈ C := fun i => by
        have ht := hterm0 (spokes i)
        have hf : forcedEdge (spokes i) := Or.inl ⟨i, rfl⟩
        by_contra hnot
        simp [hf, hnot] at ht
      have hbd_out : ∀ e ∈ C, ¬ crossBad e := fun e he hb => by
        have ht := hterm0 e
        have hf : ¬ forcedEdge e := hb.1
        simp [hf, hb, he] at ht
      let M : Finset (KEdge (2 * k)) := Finset.univ.filter fun e => uEdge e ∈ C
      have hM_pm : IsPerfectMatching M := fun i => by
        have hdeg := hamCycle_deg_two hC (uVertex i)
        let flt := C.filter fun e : KEdge n => uVertex i ∈ e.1
        have hsp_flt : spokes i ∈ flt :=
          Finset.mem_filter.mpr ⟨hsp_in i, by simp [spokes]⟩
        have hcard_er : (flt.erase (spokes i)).card = 1 := by
          rw [Finset.card_erase_of_mem hsp_flt, hdeg]
        obtain ⟨e₁, he₁_eq⟩ := Finset.card_eq_one.mp hcard_er
        have he₁_flt : e₁ ∈ flt := Finset.mem_of_mem_erase (by rw [he₁_eq]; simp)
        have he₁_ne : e₁ ≠ spokes i := Finset.ne_of_mem_erase (by rw [he₁_eq]; simp)
        have he₁_C : e₁ ∈ C := (Finset.mem_filter.mp he₁_flt).1
        have he₁_u : uVertex i ∈ e₁.1 := (Finset.mem_filter.mp he₁_flt).2
        obtain ⟨y, hy_ne, hy_eq⟩ := kEdge_other_endpoint e₁ (uVertex i) he₁_u
        have hy_lt : y.val < 2 * k := by
          by_contra hy_ge
          let j : Fin (2 * k + r) := ⟨y.val - 2 * k, by omega⟩
          have hy_w : y = wVertex j := Fin.ext (by dsimp [wVertex, j]; omega)
          have hb_or_sp : forcedEdge e₁ ∨ crossBad e₁ := by
            by_cases hf : forcedEdge e₁
            · exact Or.inl hf
            · exact Or.inr ⟨hf, i, j, hy_eq.trans (by rw [hy_w])⟩
          rcases hb_or_sp with hf | hb
          · rcases hf with ⟨i₀, hi₀⟩ | ⟨t₀, ht₀⟩
            · have hui : uVertex i ∈ (spokes i₀).1 := by rw [← hi₀]; exact he₁_u
              simp only [spokes, Sym2.mem_iff, uVertex, wVertex, Fin.ext_iff] at hui
              rcases hui with h1 | h2
              · exact he₁_ne (hi₀.trans (congrArg spokes (Fin.ext h1.symm)))
              · omega
            · have hui : uVertex i ∈ (chainEdge t₀).1 := by rw [← ht₀]; exact he₁_u
              simp only [chainEdge, Sym2.mem_iff, uVertex, wVertex, Fin.ext_iff] at hui
              rcases hui with h1 | h2 <;> omega
          · exact hbd_out e₁ he₁_C hb
        let i' : Fin (2 * k) := ⟨y.val, hy_lt⟩
        have hy_u : y = uVertex i' := Fin.ext rfl
        have hne_i : i' ≠ i := fun hc => hy_ne (by rw [hy_u, hc])
        let eM0 : KEdge (2 * k) := ⟨s(i, i'), by simp [hne_i.symm]⟩
        have heM0_u : uEdge eM0 = e₁ := Subtype.ext (by
          simp only [eM0, uEdge, Sym2.map_mk, ← hy_u, ← hy_eq])
        refine ⟨eM0, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heM0_u ▸ he₁_C⟩,
            by simp [eM0]⟩, ?_⟩
        rintro e' ⟨he'M, hie'⟩
        have he'C : uEdge e' ∈ C := (Finset.mem_filter.mp he'M).2
        have he'u : uVertex i ∈ (uEdge e').1 := by
          rcases e' with ⟨es, _⟩; induction es using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hie'
            simp only [uEdge, Sym2.map_mk, Sym2.mem_iff]
            rcases hie' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
        have he'ne : uEdge e' ≠ spokes i := fun hc => by
          have hm : wVertex ⟨i.val, by omega⟩ ∈ (uEdge e').1 := by rw [hc]; simp [spokes]
          rcases e' with ⟨es, _⟩; induction es using Sym2.ind with
          | _ a b =>
            simp only [uEdge, Sym2.map_mk, Sym2.mem_iff, uVertex, wVertex,
              Fin.ext_iff] at hm
            rcases hm with h | h <;> omega
        have he'_mem : uEdge e' ∈ flt.erase (spokes i) :=
          Finset.mem_erase.mpr ⟨he'ne, Finset.mem_filter.mpr ⟨he'C, he'u⟩⟩
        rw [he₁_eq, Finset.mem_singleton] at he'_mem
        have he_eq : e' = eM0 := huEdge_inj (he'_mem.trans heM0_u.symm)
        exact he_eq
      refine ⟨M, hM_pm, ?_⟩
      ext idx
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, chiHam, chiPM, eN, eM,
        Equiv.symm_apply_apply, M, Finset.mem_filter, Finset.mem_univ, true_and]
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨C, hC_ham, hC_val, hC_proj⟩ := hback M hM
      exact ⟨chiHam C, ⟨⟨C, hC_ham, rfl⟩, hC_val⟩, hC_proj⟩
  have hEF_pm : IsSTPathEF (pmPoly (2 * k)) (restrictNet N' Keep)
      (coordProj.comp (restrictProj Keep π')) :=
    ⟨hEF_F.1, by rw [LinearMap.coe_comp, Set.image_comp, hEF_F.2, himg]⟩
  have hlb := thm7_complete_pm_lower_bound k hk ⟨zero_lt_one, hEF_pm.2⟩
  exact le_trans hlb (le_trans (hcard_F_all decKeep) hcard_le)

/-- Exponential form of Theorem 8 (`2 ^ k ≤ (k + 1) * |A|`) for `tspPoly (4 * k + r)`. -/
theorem thm8_tsp_pow_lower_bound {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ 3)
    {N : DiNet V A} {q : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge (4 * k + r))) → ℚ)}
    (hEF : IsUncapFlowEF (tspPoly (4 * k + r)) N q π) :
    2 ^ k ≤ (k + 1) * Fintype.card A :=
  le_trans (two_pow_le_succ_mul_centralBinom k)
    (Nat.mul_le_mul_left (k + 1) (thm8_tsp_lower_bound k r hk hr hEF))

end Theorem8TSPLowerBound

/-! ## Section 3: Held–Karp `s-t` Path Extended Formulation and `[FP13-E4]` Witnesses -/

section HeldKarpAndWitness

/-- Node type of the Held–Karp dynamic programming `s-t` path network for `K_n`: `some (S, u)`
records visited vertex set `S` (`0 ∈ S`, endpoint `u ∈ S`, `{0}` iff `u = 0`), and `none` is the
sink closing back to vertex `0`. -/
abbrev HKNode (n : ℕ) : Type :=
  Option {p : Finset (Fin n) × Fin n //
    (∀ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ p.1) ∧ p.2 ∈ p.1 ∧
    (∀ h : 0 < n, p.1 = {⟨0, h⟩} ↔ p.2.val = 0)}

/-- Arc type of the Held–Karp `s-t` path network: either a step `(S, u) → (insert v S, v)` for
`v ∉ S`, or a closing arc `(Finset.univ, u) → sink` for `u.val ≠ 0`. -/
inductive HKArc (n : ℕ) : Type
  | step (S : Finset (Fin n)) (u v : Fin n) (h0 : ∀ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ S)
      (hu : u ∈ S) (hiff : ∀ h : 0 < n, S = {⟨0, h⟩} ↔ u.val = 0) (hv : v ∉ S) : HKArc n
  | close (u : Fin n) (hu : u.val ≠ 0) : HKArc n
  deriving DecidableEq

-- `Fintype` instance for `HKArc n` via explicit equivalence with a subtype of
-- `Finset (Fin n) × Fin n × Fin n`.
noncomputable instance instFintypeHKArc (n : ℕ) : Fintype (HKArc n) := by
  let Target := {t : Finset (Fin n) × Fin n × Fin n //
    (∀ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ t.1) ∧ t.2.1 ∈ t.1 ∧
    (∀ h : 0 < n, t.1 = {⟨0, h⟩} ↔ t.2.1.val = 0) ∧
    (t.2.2 ∉ t.1 ∨ (t.1 = Finset.univ ∧ t.2.1.val ≠ 0 ∧ t.2.2.val = 0))}
  let toT : HKArc n → Target
    | .step S u v h0 hu hiff hv => ⟨(S, u, v), h0, hu, hiff, Or.inl hv⟩
    | .close u hu => ⟨(Finset.univ, u, ⟨0, Nat.zero_lt_of_lt u.isLt⟩),
        fun _ => Finset.mem_univ _, Finset.mem_univ _,
        fun h => ⟨fun heq => absurd (congrArg Finset.card heq) (by
          rw [Finset.card_univ, Finset.card_singleton, Fintype.card_fin]
          by_contra h1; exact hu (by have := u.isLt; omega)), fun hval => absurd hval hu⟩,
        Or.inr ⟨rfl, hu, rfl⟩⟩
  let ofT : Target → HKArc n := fun ⟨⟨S, u, v⟩, h0, hu, hiff, hor⟩ =>
    if hv : v ∉ S then HKArc.step S u v h0 hu hiff hv
    else HKArc.close u (fun hu0 => by
      rcases hor with h | ⟨_, hu_ne, _⟩
      · exact hv h
      · exact hu_ne hu0)
  have hlinv : ∀ a : HKArc n, ofT (toT a) = a := fun a => by
    cases a with
    | step S u v h0 hu hiff hv => simp [toT, ofT, hv]
    | close u hu => simp [toT, ofT]
  have hrinv : ∀ t : Target, toT (ofT t) = t := fun ⟨⟨S, u, v⟩, h0, hu, hiff, hor⟩ => by
    by_cases hv : v ∉ S
    · simp [ofT, hv, toT]
    · rcases hor with h | ⟨hU, _, hv0⟩
      · exact absurd h hv
      · simp only [ofT, hv, ↓reduceDIte, toT]
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        exact ⟨hU.symm, Fin.ext (by dsimp; exact hv0.symm)⟩
  exact Fintype.ofEquiv Target ⟨ofT, toT, hrinv, hlinv⟩

/-- Cardinality of `HKArc n` is at most `n^2 * 2^n`. -/
theorem card_hkArc_le (n : ℕ) : Fintype.card (HKArc n) ≤ n ^ 2 * 2 ^ n := by
  let f : HKArc n → Finset (Fin n) × Fin n × Fin n
    | .step S u v _ _ _ _ => (S, u, v)
    | .close u _ => (Finset.univ, u, ⟨0, Nat.zero_lt_of_lt u.isLt⟩)
  have hinj : Function.Injective f := fun a₁ a₂ heq => by
    cases a₁ <;> cases a₂ <;> simp only [f, Prod.mk.injEq] at heq
    · rcases heq with ⟨rfl, rfl, rfl⟩; rfl
    · exfalso; rcases heq with ⟨rfl, _, hv⟩
      have hmem : (⟨0, Nat.zero_lt_of_lt ‹Fin n›.isLt⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
        Finset.mem_univ _
      rw [← hv] at hmem
      exact ‹_ ∉ Finset.univ› hmem
    · exfalso; rcases heq with ⟨rfl, _, hv⟩
      have hmem : (⟨0, Nat.zero_lt_of_lt ‹Fin n›.isLt⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
        Finset.mem_univ _
      rw [hv] at hmem
      exact ‹_ ∉ _› hmem
    · rcases heq with ⟨_, rfl, _⟩; rfl
  calc Fintype.card (HKArc n)
      ≤ Fintype.card (Finset (Fin n) × Fin n × Fin n) := Fintype.card_le_of_injective f hinj
    _ = n ^ 2 * 2 ^ n := by
        simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]; ring

private theorem insert_ne_singleton_zero {n : ℕ} {S : Finset (Fin n)} {v : Fin n}
    (h0 : ∀ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ S) (hv : v ∉ S) :
    (∀ h : 0 < n, insert v S ≠ {⟨0, h⟩}) ∧ v.val ≠ 0 := by
  have hv0 : v.val ≠ 0 := fun hval => by
    have hv_eq : v = ⟨0, Nat.zero_lt_of_lt v.isLt⟩ := Fin.ext hval
    exact hv (hv_eq ▸ h0 (Nat.zero_lt_of_lt v.isLt))
  refine ⟨fun h heq => ?_, hv0⟩
  have hmem : v ∈ ({⟨0, h⟩} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self v S
  exact hv0 (congrArg Fin.val (Finset.mem_singleton.mp hmem))

/-- Directed network `hkNet n hn` (`3 ≤ n`) for the Held–Karp `s-t` path extended formulation. -/
def hkNet (n : ℕ) (hn : 3 ≤ n) : DiNet (HKNode n) (HKArc n) where
  tail
    | .step S u _ h0 hu hiff _ => some ⟨(S, u), h0, hu, hiff⟩
    | .close u hu => some ⟨(Finset.univ, u), fun _ => Finset.mem_univ _, Finset.mem_univ _,
        fun h => ⟨fun heq => absurd (congrArg Finset.card heq) (by
          rw [Finset.card_univ, Finset.card_singleton, Fintype.card_fin]; omega),
         fun hval => absurd hval hu⟩⟩
  head
    | .step S _ v h0 _ _ hv => some ⟨(insert v S, v), fun h => Finset.mem_insert_of_mem (h0 h),
        Finset.mem_insert_self v S,
        fun h => ⟨fun heq => absurd heq ((insert_ne_singleton_zero h0 hv).1 h),
         fun hval => absurd hval (insert_ne_singleton_zero h0 hv).2⟩⟩
    | .close _ _ => none
  source := some ⟨({⟨0, by omega⟩}, ⟨0, by omega⟩), fun _ => Finset.mem_singleton_self _,
    Finset.mem_singleton_self _, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  sink := none
  source_ne_sink := by simp

private def hkRank {n : ℕ} : HKNode n → ℕ
  | some ⟨(S, _), _⟩ => S.card
  | none => n + 1

private theorem hkNet_isAcyclic (n : ℕ) (hn : 3 ≤ n) : IsAcyclic (hkNet n hn) := by
  have hwalk : ∀ {u v : HKNode n} {w : List (HKArc n)},
      IsDirWalk (hkNet n hn) u v w → hkRank u + w.length = hkRank v := by
    intro u v w hw
    induction w generalizing u with
    | nil => cases hw; simp
    | cons a rest ih =>
      have hinc : hkRank ((hkNet n hn).head a) = hkRank ((hkNet n hn).tail a) + 1 := by
        cases a with
        | step S u v h0 hu hiff hv => simp [hkNet, hkRank, Finset.card_insert_of_notMem hv]
        | close u hu => simp [hkNet, hkRank, Fintype.card_fin]
      have hu := congrArg hkRank hw.1.symm
      have hih := ih hw.2
      rw [hinc, ← hu] at hih
      simp only [List.length_cons]; omega
  intro w v hw_ne hw
  have h := hwalk hw
  cases w with
  | nil => exact absurd rfl hw_ne
  | cons _ _ => simp at h

private def hkArcEdge {n : ℕ} : HKArc n → KEdge n
  | .step _ u v _ hu _ hv =>
    ⟨s(u, v), by intro h; simp only [Sym2.mk_isDiag_iff] at h; exact hv (h ▸ hu)⟩
  | .close u hu =>
    ⟨s(u, ⟨0, Nat.zero_lt_of_lt u.isLt⟩), by simp [Fin.ext_iff, hu]⟩

/-- Linear projection `hkProj n hn` mapping Held–Karp arc flows onto `ℚ^{|E(K_n)|}`. -/
noncomputable def hkProj (n : ℕ) (_hn : 3 ≤ n) :
    (HKArc n → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge n)) → ℚ) where
  toFun φ idx :=
    let e := (Fintype.equivFin (KEdge n)).symm idx
    ∑ a : HKArc n, if hkArcEdge a = e then φ a else 0
  map_add' φ₁ φ₂ := by
    ext j; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  map_smul' c φ := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

/-- **Held–Karp `s-t` Path Extended Formulation (`n ≥ 3`):** `tspPoly n` admits an `s-t` path
extended formulation `(hkNet n hn, hkProj n hn)` using at most `n^2 * 2^n` arcs. -/
theorem held_karp_st_path_ef (n : ℕ) (hn : 3 ≤ n) :
    IsSTPathEF (tspPoly n) (hkNet n hn) (hkProj n hn) ∧
    Fintype.card (HKArc n) ≤ n ^ 2 * 2 ^ n := by
  refine ⟨⟨hkNet_isAcyclic n hn, ?_⟩, card_hkArc_le n⟩
  rw [tspPoly, flowPoly_eq_conv_stPaths (hkNet_isAcyclic n hn),
    LinearMap.image_convexHull, Set.image_image]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hnd_σ := nodup_of_isDirWalk_of_isAcyclic (hkNet_isAcyclic n hn) hσ
    have hrank_walk : ∀ {u v : HKNode n} {w : List (HKArc n)},
        IsDirWalk (hkNet n hn) u v w → hkRank u + w.length = hkRank v := by
      intro u v w hw
      induction w generalizing u with
      | nil => cases hw; simp
      | cons a rest ih =>
        have hinc : hkRank ((hkNet n hn).head a) = hkRank ((hkNet n hn).tail a) + 1 := by
          cases a with
          | step S u v h0 hu hiff hv => simp [hkNet, hkRank, Finset.card_insert_of_notMem hv]
          | close u hu => simp [hkNet, hkRank, Fintype.card_fin]
        have hu := congrArg hkRank hw.1.symm
        have hih := ih hw.2
        rw [hinc, ← hu] at hih
        simp only [List.length_cons]; omega
    have hlen_σ : σ.length = n := by
      have h := hrank_walk hσ
      simp only [hkNet, hkRank, Finset.card_singleton] at h
      omega
    have hwalk_split : ∀ {u v : HKNode n} {l₁ l₂ : List (HKArc n)},
        IsDirWalk (hkNet n hn) u v (l₁ ++ l₂) →
        ∃ z, IsDirWalk (hkNet n hn) u z l₁ ∧ IsDirWalk (hkNet n hn) z v l₂ := by
      intro u v l₁ l₂ hl
      induction l₁ generalizing u with
      | nil => exact ⟨u, rfl, hl⟩
      | cons b bs ihs => obtain ⟨z, hz1, hz2⟩ := ihs hl.2; exact ⟨z, ⟨hl.1, hz1⟩, hz2⟩
    have hwalk_det : ∀ {u v₁ v₂ : HKNode n} {w : List (HKArc n)},
        IsDirWalk (hkNet n hn) u v₁ w → IsDirWalk (hkNet n hn) u v₂ w → v₁ = v₂ := by
      intro u v₁ v₂ w h1 h2
      induction w generalizing u with
      | nil => exact h1.symm.trans h2
      | cons _ _ ihw => exact ihw h1.2 h2.2
    have hpref_node : ∀ (k : ℕ) (hk : k < n),
        ∃ node : {p : Finset (Fin n) × Fin n //
            (∀ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ p.1) ∧ p.2 ∈ p.1 ∧
            (∀ h : 0 < n, p.1 = {⟨0, h⟩} ↔ p.2.val = 0)},
          IsDirWalk (hkNet n hn) (hkNet n hn).source (some node) (σ.take k) ∧
          node.1.1.card = k + 1 ∧
          (∀ (hk_lt : k < σ.length), (hkNet n hn).tail (σ[k]'hk_lt) = some node) := by
      intro k hk
      have htake_drop : σ = σ.take k ++ σ.drop k := (List.take_append_drop k σ).symm
      rw [htake_drop] at hσ
      obtain ⟨z, hz1, hz2⟩ := hwalk_split hσ
      have hrank_z := hrank_walk hz1
      simp only [hkNet, hkRank, Finset.card_singleton, List.length_take, hlen_σ,
        min_eq_left (Nat.le_of_lt hk)] at hrank_z
      cases z with
      | none =>
        exfalso
        change 1 + k = n + 1 at hrank_z
        omega
      | some node =>
        refine ⟨node, hz1, ?_, fun hks => ?_⟩
        · change 1 + k = node.1.1.card at hrank_z
          rw [← hrank_z, add_comm]
        · rw [List.drop_eq_getElem_cons hks] at hz2
          exact hz2.1
    have : NeZero n := ⟨by omega⟩
    let arcVtx : HKArc n → Fin n
      | .step _ _ v _ _ _ _ => v
      | .close u _ => u
    let L : List (Fin n) := List.ofFn fun i : Fin n =>
      if hi : i.val = 0 then 0 else
        arcVtx (σ[i.val - 1]'(by rw [hlen_σ]; omega))
    have hL_len : L.length = n := by simp [L]
    have hL_step_prop : ∀ (k : ℕ) (hk : k < n),
        ∃ node : {p : Finset (Fin n) × Fin n //
            (∀ h : 0 < n, (⟨0, h⟩ : Fin n) ∈ p.1) ∧ p.2 ∈ p.1 ∧
            (∀ h : 0 < n, p.1 = {⟨0, h⟩} ↔ p.2.val = 0)},
          IsDirWalk (hkNet n hn) (hkNet n hn).source (some node) (σ.take k) ∧
          node.1.2 = L[k]'(by rw [hL_len]; exact hk) ∧
          (∀ (j : ℕ) (hj : j ≤ k), L[j]'(by rw [hL_len]; omega) ∈ node.1.1) ∧
          (∀ (j : ℕ) (hj : j < k),
            L[j]'(by rw [hL_len]; omega) ≠ L[k]'(by rw [hL_len]; exact hk)) := by
      intro k hk
      induction k with
      | zero =>
        obtain ⟨node, hwalk, _, _⟩ := hpref_node 0 (by omega)
        have hwalk0 := hwalk
        simp only [List.take_zero] at hwalk0
        have hnd : node.1.2 = 0 := by
          have h1 : some node = (hkNet n hn).source := hwalk0.symm
          simp only [hkNet, Option.some.injEq] at h1
          exact (congrArg (fun x => x.1.2) h1).trans (Fin.ext rfl)
        have hmem0 : (0 : Fin n) ∈ node.1.1 := by
          have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
          exact h0 ▸ node.2.1 (by omega)
        refine ⟨node, hwalk, ?_, ?_, fun j hj => by omega⟩
        · simp [L, hnd]
        · intro j hj
          have heq : L[j]'(by rw [hL_len]; omega) = L[0]'(by rw [hL_len]; omega) := by
            cases hj; rfl
          have hL0 : L[0]'(by rw [hL_len]; omega) = 0 := by simp [L]
          rw [heq, hL0]; exact hmem0
      | succ k ih =>
        obtain ⟨node_prev, hprev_walk, _, hprev_in, _⟩ := ih (by omega)
        obtain ⟨node, hwalk, _, _⟩ := hpref_node (k + 1) hk
        have hk_lt : k < σ.length := by rw [hlen_σ]; omega
        obtain ⟨node', hwalk', _, htail⟩ := hpref_node k (by omega)
        have hdet : node' = node_prev := Option.some.inj (hwalk_det hwalk' hprev_walk)
        have htail_eq := htail hk_lt
        rw [hdet] at htail_eq
        have hstep_walk : IsDirWalk (hkNet n hn) (some node_prev) (some node) [σ[k]'hk_lt] := by
          have htake1 : σ.take (k + 1) = σ.take k ++ [σ[k]'hk_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
          rw [htake1] at hwalk
          obtain ⟨z, hz1, hz2⟩ := hwalk_split hwalk
          have hz_eq : z = some node_prev := hwalk_det hz1 hprev_walk
          exact hz_eq ▸ hz2
        have hhead_eq : (hkNet n hn).head (σ[k]'hk_lt) = some node := hstep_walk.2
        cases ha : σ[k]'hk_lt with
        | close u hu =>
          rw [ha] at hhead_eq; simp [hkNet] at hhead_eq
        | step S u v h0 hu hiff hv =>
          rw [ha] at htail_eq hhead_eq
          simp only [hkNet, Option.some.injEq] at htail_eq hhead_eq
          have hS : S = node_prev.1.1 := congrArg (fun x => x.1.1) htail_eq
          have hins : node.1.1 = insert v S := congrArg (fun x => x.1.1) hhead_eq.symm
          have hv_eq : node.1.2 = v := congrArg (fun x => x.1.2) hhead_eq.symm
          have hLk1 : L[k + 1]'(by rw [hL_len]; exact hk) = v := by simp [L, ha, arcVtx]
          refine ⟨node, hwalk, hv_eq.trans hLk1.symm, ?_, ?_⟩
          · intro j hj
            rw [hins]
            rcases Nat.lt_or_eq_of_le hj with hlt | rfl
            · exact Finset.mem_insert_of_mem (hS ▸ hprev_in j (Nat.le_of_lt_succ hlt))
            · rw [hLk1]; exact Finset.mem_insert_self v S
          · intro j hj heq
            rw [← hLk1, ← heq] at hv
            exact hv (hS ▸ hprev_in j (Nat.lt_succ_iff.mp hj))
    have hL_nd : L.Nodup := List.pairwise_iff_getElem.mpr fun i j hi hj hlt => by
      obtain ⟨_, _, _, _, hne⟩ := hL_step_prop j (by rw [← hL_len]; exact hj)
      exact hne i hlt
    obtain ⟨C, hC_ham, hC_edge⟩ := singleCycleOfNodupList hn L hL_len hL_nd
    have hedge : ∀ k (hk : k < n),
        (hkArcEdge (σ[k]'(by rw [hlen_σ]; exact hk))).1 =
          s(L[k]'(by rw [hL_len]; exact hk),
            L[(k + 1) % n]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega))) := by
      intro k hk
      have hk_lt : k < σ.length := by rw [hlen_σ]; exact hk
      by_cases hk_last : k + 1 < n
      · obtain ⟨node, hwalk, hcard, htail⟩ := hpref_node k hk
        obtain ⟨node', hwalk', hnode'_u, _, _⟩ := hL_step_prop k hk
        have htail_eq := htail hk_lt
        have hwalk_eq : node = node' := Option.some.inj (hwalk_det hwalk hwalk')
        cases ha : σ[k]'hk_lt with
        | close u hu =>
          exfalso
          rw [ha] at htail_eq; simp only [hkNet, Option.some.injEq] at htail_eq
          have hcard_u : node.1.1.card = n := by
            have hS := congrArg (fun x => x.1.1) htail_eq.symm
            rw [hS, Finset.card_univ, Fintype.card_fin]
          omega
        | step S u v h0 hu hiff hv =>
          rw [ha] at htail_eq; simp only [hkNet, Option.some.injEq] at htail_eq
          have hu_eq : u = L[k]'(by rw [hL_len]; exact hk) :=
            (congrArg (fun x => x.1.2) htail_eq).trans (hwalk_eq ▸ hnode'_u)
          have hv_eq : v = L[(k + 1) % n]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega)) := by
            have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt hk_last
            simp only [hmod, L, List.getElem_ofFn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceDIte, Nat.add_sub_cancel, ha, arcVtx]
          simp [hkArcEdge, hu_eq, hv_eq]
      · obtain ⟨node, hwalk, hnode_u, _, _⟩ := hL_step_prop k hk
        obtain ⟨node', hwalk', _, htail⟩ := hpref_node k hk
        have htail_eq := htail hk_lt
        have hwalk_eq : node' = node := Option.some.inj (hwalk_det hwalk' hwalk)
        cases ha : σ[k]'hk_lt with
        | step S u v h0 hu hiff hv =>
          exfalso
          have hlast_walk : IsDirWalk (hkNet n hn) (some node) none [σ[k]'hk_lt] := by
            have hσ_eq : σ.take (k + 1) = σ := List.take_of_length_le (by omega)
            have hstep : σ.take (k + 1) = σ.take k ++ [σ[k]'hk_lt] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
            have htake1 : σ = σ.take k ++ [σ[k]'hk_lt] := hσ_eq.symm.trans hstep
            have hσ_copy := hσ
            rw [htake1] at hσ_copy
            obtain ⟨z, hz1, hz2⟩ := hwalk_split hσ_copy
            have hz_eq : z = some node := hwalk_det hz1 hwalk
            exact hz_eq ▸ hz2
          have hhd := hlast_walk.2
          change (hkNet n hn).head (σ[k]'hk_lt) = none at hhd
          rw [ha] at hhd; simp [hkNet] at hhd
        | close u hu =>
          rw [ha] at htail_eq; simp only [hkNet, Option.some.injEq] at htail_eq
          have hu_eq : u = L[k]'(by rw [hL_len]; exact hk) :=
            (congrArg (fun x => x.1.2) htail_eq).trans (hwalk_eq ▸ hnode_u)
          have h0_eq : (0 : Fin n) =
              L[(k + 1) % n]'(by rw [hL_len]; exact Nat.mod_lt _ (by omega)) := by
            have hmod : (k + 1) % n = 0 := by rw [show k + 1 = n by omega, Nat.mod_self]
            simp [hmod, L]
          simp only [hkArcEdge, hu_eq, ← h0_eq]
          rfl
    have harc_mem : ∀ k (hk : k < n),
        ∃ e ∈ C, hkArcEdge (σ[k]'(by rw [hlen_σ]; exact hk)) = e := fun k hk =>
      ⟨hkArcEdge (σ[k]'(by rw [hlen_σ]; exact hk)),
        (hC_edge _).mpr ⟨⟨k, hk⟩, hedge k hk⟩, rfl⟩
    have hL_inj : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
        L[i]'hi = L[j]'hj → i = j := fun {i j} hi hj heq => by
      have hp := List.pairwise_iff_getElem.mp hL_nd
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (hp i j hi hj hlt)
      · rfl
      · exact absurd heq.symm (hp j i hj hi hgt)
    have harc_inj : ∀ k₁ k₂ (hk₁ : k₁ < n) (hk₂ : k₂ < n),
        hkArcEdge (σ[k₁]'(by rw [hlen_σ]; exact hk₁)) =
        hkArcEdge (σ[k₂]'(by rw [hlen_σ]; exact hk₂)) → k₁ = k₂ := by
      intro k₁ k₂ hk₁ hk₂ heq
      have hs := (hedge k₁ hk₁).symm.trans (congrArg Subtype.val heq |>.trans (hedge k₂ hk₂))
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hL_inj (by rw [hL_len]; exact hk₁) (by rw [hL_len]; exact hk₂) h1
      · have hmod1 : (k₁ + 1) % n = k₂ :=
          hL_inj (by rw [hL_len]; exact Nat.mod_lt _ (by omega)) (by rw [hL_len]; exact hk₂)
            h2
        have hmod2 : (k₂ + 1) % n = k₁ :=
          hL_inj (by rw [hL_len]; exact Nat.mod_lt _ (by omega)) (by rw [hL_len]; exact hk₁)
            h1.symm
        exfalso
        by_cases hlt1 : k₁ + 1 < n <;> by_cases hlt2 : k₂ + 1 < n
        · rw [Nat.mod_eq_of_lt hlt1] at hmod1
          rw [Nat.mod_eq_of_lt hlt2] at hmod2
          omega
        · have hk2n : k₂ + 1 = n := by omega
          rw [hk2n, Nat.mod_self] at hmod2
          rw [Nat.mod_eq_of_lt hlt1] at hmod1
          omega
        · have hk1n : k₁ + 1 = n := by omega
          rw [hk1n, Nat.mod_self] at hmod1
          rw [Nat.mod_eq_of_lt hlt2] at hmod2
          omega
        · have hk1n : k₁ + 1 = n := by omega
          rw [hk1n, Nat.mod_self] at hmod1
          omega
    refine ⟨C, hC_ham, ?_⟩
    ext idx
    let e := (Fintype.equivFin (KEdge n)).symm idx
    simp only [hkProj, LinearMap.coe_mk, AddHom.coe_mk, chiHam]
    by_cases heC : e ∈ C
    · obtain ⟨i, hi⟩ := (hC_edge e).mp heC
      have ha₀ : σ[i.val]'(by rw [hlen_σ]; exact i.isLt) ∈ σ := List.getElem_mem _
      have he_eq₀ : hkArcEdge (σ[i.val]'(by rw [hlen_σ]; exact i.isLt)) = e :=
        Subtype.ext ((hedge i.val i.isLt).trans hi.symm)
      rw [Finset.sum_eq_single (σ[i.val]'(by rw [hlen_σ]; exact i.isLt))]
      · rw [chiWalk_of_nodup hnd_σ]; simp [e, he_eq₀, ha₀, heC]
      · intro a _ hne
        split_ifs with ha_eq
        · by_cases ha_σ : a ∈ σ
          · exfalso
            obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem ha_σ
            have hj_n : j < n := by omega
            have hj_i := harc_inj j i.val hj_n i.isLt (by rw [hj_eq, ha_eq, he_eq₀])
            subst hj_i; exact hne hj_eq.symm
          · rw [chiWalk_of_nodup hnd_σ]; simp [ha_σ]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have h0 : ∀ a : HKArc n, (if hkArcEdge a = e then chiWalk σ a else 0) = 0 := fun a => by
        split_ifs with ha_eq
        · by_cases ha_σ : a ∈ σ
          · exfalso
            obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem ha_σ
            obtain ⟨e₀, he₀C, he₀_eq⟩ := harc_mem j (by omega)
            rw [hj_eq, ha_eq] at he₀_eq
            exact heC (he₀_eq ▸ he₀C)
          · rw [chiWalk_of_nodup hnd_σ]; simp [ha_σ]
        · rfl
      rw [Finset.sum_eq_zero fun a _ => h0 a]
      simp [e, heC]
  · rintro ⟨C, ⟨_, p, hp_cycle, hp_mem⟩, rfl⟩
    have : NeZero n := ⟨by omega⟩
    let prefS : ℕ → Finset (Fin n) := fun k =>
      (Finset.univ.filter fun j : Fin n => j.val < k + 1).image fun j => (p ^ j.val) 0
    have hpref_card : ∀ (k : ℕ) (hk : k < n), (prefS k).card = k + 1 := fun k hk => by
      dsimp only [prefS]
      rw [Finset.card_image_of_injOn]
      · have hbij : (Finset.univ.filter fun j : Fin n => j.val < k + 1).card = k + 1 := by
          conv_rhs => rw [← Finset.card_fin (k + 1)]
          exact Finset.card_bij (fun j _ => ⟨j.val, by simp at *; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k + 1)) h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
              rfl⟩)
        exact hbij
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        rcases lt_trichotomy j₁.val j₂.val with hlt | he | hgt
        · exact absurd heq (isSingleCycle_pow_inj hp_cycle 0 hlt (by omega))
        · exact Fin.ext he
        · exact absurd heq.symm (isSingleCycle_pow_inj hp_cycle 0 hgt (by omega))
    have hpref_0 : ∀ k, 0 ∈ prefS k := fun k => Finset.mem_image.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.val_zero]; exact Nat.zero_lt_succ k⟩,
        by simp⟩
    have hpref_end : ∀ k (hk : k < n), (p ^ k) 0 ∈ prefS k := fun k hk => Finset.mem_image.mpr
      ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k⟩, rfl⟩
    have hpref0 : ∀ (h : 0 < n), prefS 0 = {⟨0, h⟩} := fun h => by
      ext y
      simp only [prefS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨j, hj, hy⟩
        have hj0 : j.val = 0 := by omega
        have hj_eq : j = 0 := Fin.ext hj0
        subst hj_eq
        simpa using hy.symm
      · intro hy
        refine ⟨0, Nat.zero_lt_one, ?_⟩
        simpa using hy.symm
    have hpref_iff : ∀ k (hk : k < n) (h : 0 < n), prefS k = {⟨0, h⟩} ↔ ((p ^ k) 0).val = 0 :=
      fun k hk h => by
      constructor
      · intro heq
        have hmem : (p ^ k) 0 ∈ ({⟨0, h⟩} : Finset (Fin n)) := heq ▸ hpref_end k hk
        exact congrArg Fin.val (Finset.mem_singleton.mp hmem)
      · intro heq
        have h0_eq : (p ^ k) 0 = 0 := Fin.ext heq
        by_cases hk0 : k = 0
        · subst hk0; exact hpref0 h
        · exfalso
          exact (isSingleCycle_pow_inj hp_cycle 0 (by omega : 0 < k) hk) (by simpa using h0_eq.symm)
    have hpref_next_not : ∀ k (hk : k + 1 < n), (p ^ (k + 1)) 0 ∉ prefS k := fun k hk hc => by
      simp only [prefS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨j, hj, heq⟩ := hc
      exact (isSingleCycle_pow_inj hp_cycle 0 hj hk) heq
    have hpref_ins : ∀ k (hk : k + 1 < n),
        prefS (k + 1) = insert ((p ^ (k + 1)) 0) (prefS k) := fun k hk => by
      ext y; simp only [prefS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inr ⟨j, hlt, rfl⟩
        · exact Or.inl (congrArg (fun m => (p ^ m) 0) heq)
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨⟨k + 1, hk⟩, Nat.lt_succ_self _, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    have hpref_univ : prefS (n - 1) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hpref_card (n - 1) (by omega), Fintype.card_fin]; omega
    let mkArc : ∀ k (hk : k < n), HKArc n := fun k hk =>
      if hlt : k + 1 < n then
        HKArc.step (prefS k) ((p ^ k) 0) ((p ^ (k + 1)) 0)
          (fun _ => hpref_0 k) (hpref_end k hk) (hpref_iff k hk) (hpref_next_not k hlt)
      else
        HKArc.close ((p ^ k) 0) (fun heq =>
          isSingleCycle_pow_inj hp_cycle 0 (by omega : 0 < k) hk (by simpa using (Fin.ext heq).symm))
    let σ : List (HKArc n) := List.ofFn fun i : Fin n => mkArc i.val i.isLt
    have hwalk : ∀ (m k : ℕ) (hk : k < n), k + m = n - 1 →
        IsDirWalk (hkNet n hn) (some ⟨(prefS k, (p ^ k) 0), fun _ => hpref_0 k, hpref_end k hk,
          hpref_iff k hk⟩) none (σ.drop k) := by
      intro m
      induction m with
      | zero =>
        intro k hk hsum
        have hkn : k = n - 1 := by omega
        have hk_lt : k < σ.length := by simp [σ]; exact hk
        have hdrop : σ.drop k = [mkArc k hk] := by
          rw [List.drop_eq_getElem_cons hk_lt, List.drop_of_length_le (by simp [σ]; omega)]
          simp [σ]
        rw [hdrop]
        have hnot : ¬ (k + 1 < n) := by omega
        have htail_eq : (hkNet n hn).tail (mkArc k hk) =
            some ⟨(prefS k, (p ^ k) 0), fun _ => hpref_0 k, hpref_end k hk, hpref_iff k hk⟩ := by
          simp only [mkArc, hnot, ↓reduceDIte, hkNet, Option.some.injEq]
          apply Subtype.ext; apply Prod.ext
          · dsimp only; rw [hkn]; exact hpref_univ.symm
          · rfl
        have hhead_eq : (hkNet n hn).head (mkArc k hk) = none := by
          simp only [mkArc, hnot, ↓reduceDIte, hkNet]
        exact ⟨htail_eq, hhead_eq⟩
      | succ m ih =>
        intro k hk hsum
        have hk1 : k + 1 < n := by omega
        have hk_lt : k < σ.length := by simp [σ]; exact hk
        have hdrop : σ.drop k = mkArc k hk :: σ.drop (k + 1) := by
          rw [List.drop_eq_getElem_cons hk_lt]; simp [σ]
        rw [hdrop]
        refine ⟨?_, ?_⟩
        · simp only [mkArc, hk1, ↓reduceDIte, hkNet]
        · have hhead : (hkNet n hn).head (mkArc k hk) =
              some ⟨(prefS (k + 1), (p ^ (k + 1)) 0), fun _ => hpref_0 (k + 1),
                hpref_end (k + 1) hk1, hpref_iff (k + 1) hk1⟩ := by
            simp only [mkArc, hk1, ↓reduceDIte, hkNet, Option.some.injEq]
            apply Subtype.ext; apply Prod.ext
            · dsimp only; exact (hpref_ins k hk1).symm
            · rfl
          rw [hhead]
          exact ih (k + 1) hk1 (by omega)
    have hσ_walk : IsDirWalk (hkNet n hn) (hkNet n hn).source (hkNet n hn).sink σ := by
      have hsrc : some ⟨(prefS 0, (p ^ 0) 0), fun _ => hpref_0 0, hpref_end 0 (by omega),
          hpref_iff 0 (by omega)⟩ = (hkNet n hn).source := by
        apply congrArg some; apply Subtype.ext; apply Prod.ext
        · dsimp only; exact hpref0 (by omega)
        · exact Fin.ext (by simp)
      rw [← hsrc]
      exact hwalk (n - 1) 0 (by omega) (zero_add _)
    have hnd_σ := nodup_of_isDirWalk_of_isAcyclic (hkNet_isAcyclic n hn) hσ_walk
    have hedge_mk : ∀ k (hk : k < n),
        (hkArcEdge (mkArc k hk)).1 = s((p ^ k) 0, p ((p ^ k) 0)) := fun k hk => by
      by_cases hlt : k + 1 < n
      · simp only [mkArc, hlt, ↓reduceDIte, hkArcEdge]
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      · have hpn : (p ^ n) 0 = 0 := by
          by_contra hne
          have hsurj : Function.Surjective (fun t : Fin n => (p ^ t.val) 0) := fun v => by
            obtain ⟨m, hm, rfl⟩ := hp_cycle 0 v
            exact ⟨⟨m, hm⟩, rfl⟩
          obtain ⟨t, ht⟩ := hsurj ((p ^ n) 0)
          rcases Nat.eq_zero_or_pos t.val with ht0 | ht_pos
          · exact hne (by dsimp only at ht; rw [← ht, ht0, pow_zero, Equiv.Perm.one_apply])
          · have hper : (p ^ (n - t.val)) 0 = 0 := by
              apply (p ^ t.val).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt t.isLt)]
              exact ht.symm
            exact (isSingleCycle_pow_inj hp_cycle 0 (by omega : 0 < n - t.val) (by omega))
              (by simpa using hper.symm)
        have hp_last : p ((p ^ k) 0) = 0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', show k + 1 = n by omega, hpn]
        simp only [mkArc, hlt, ↓reduceDIte, hkArcEdge, hp_last]
        rfl
    have hinj_mk : ∀ k₁ k₂ (hk₁ : k₁ < n) (hk₂ : k₂ < n),
        hkArcEdge (mkArc k₁ hk₁) = hkArcEdge (mkArc k₂ hk₂) → k₁ = k₂ := fun k₁ k₂ hk₁ hk₂ heq => by
      have hs := (hedge_mk k₁ hk₁).symm.trans (congrArg Subtype.val heq |>.trans (hedge_mk k₂ hk₂))
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact isSingleCycle_pow_inj hp_cycle 0 hlt hk₂ h1
        · exact isSingleCycle_pow_inj hp_cycle 0 hgt hk₁ h1.symm
      · exfalso
        have hstep1 : p ((p ^ k₁) 0) = (p ^ k₂) 0 := h2
        have hstep2 : (p ^ k₁) 0 = p ((p ^ k₂) 0) := h1
        have hp2 : (p ^ 2) ((p ^ k₁) 0) = (p ^ k₁) 0 := by
          rw [pow_two, Equiv.Perm.mul_apply, hstep1, ← hstep2]
        have hper : (p ^ 2) 0 = 0 := (p ^ k₁).injective (by
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply] at hp2
          exact hp2)
        exact (isSingleCycle_step_ne hn hp_cycle 0).2 (by simpa [pow_two] using hper)
    refine ⟨σ, hσ_walk, ?_⟩
    ext idx
    let e := (Fintype.equivFin (KEdge n)).symm idx
    simp only [hkProj, LinearMap.coe_mk, AddHom.coe_mk, chiHam]
    by_cases heC : e ∈ C
    · obtain ⟨u, hu_eq⟩ := (hp_mem e).mp heC
      obtain ⟨k₀, hk₀, hk₀_eq⟩ := hp_cycle 0 u
      have ha₀ : mkArc k₀ hk₀ ∈ σ := List.mem_ofFn.mpr ⟨⟨k₀, hk₀⟩, rfl⟩
      have he_eq₀ : hkArcEdge (mkArc k₀ hk₀) = e := Subtype.ext (by
        rw [hedge_mk k₀ hk₀, hk₀_eq, ← hu_eq])
      rw [Finset.sum_eq_single (mkArc k₀ hk₀)]
      · rw [chiWalk_of_nodup hnd_σ]; simp [e, he_eq₀, ha₀, heC]
      · intro a _ hne
        split_ifs with ha_eq
        · by_cases ha_σ : a ∈ σ
          · exfalso
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha_σ
            have hi := hinj_mk i.val k₀ i.isLt hk₀ (ha_eq.trans he_eq₀.symm)
            exact hne (by subst hi; rfl)
          · rw [chiWalk_of_nodup hnd_σ]; simp [ha_σ]
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have h0 : ∀ a : HKArc n, (if hkArcEdge a = e then chiWalk σ a else 0) = 0 := fun a => by
        split_ifs with ha_eq
        · by_cases ha_σ : a ∈ σ
          · exfalso
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha_σ
            have he_in : e ∈ C := (hp_mem e).mpr ⟨(p ^ i.val) 0,
              (congrArg Subtype.val ha_eq).symm.trans (hedge_mk i.val i.isLt)⟩
            exact heC he_in
          · rw [chiWalk_of_nodup hnd_σ]; simp [ha_σ]
        · rfl
      rw [Finset.sum_eq_zero fun a _ => h0 a]
      simp [e, heC]

/-- **`[FP13-E4]` Witness:** (1) For `k = 1, r = 0`, `M' = M` extends cleanly to the valid 4-cycle
`[w₀, u₀, u₁, w₁]` on `K_4`; (2) Held–Karp swap `(S \ {v})` vs `{0}` preserves disjointness
(`(Fin 4)` swap example `{0, 1}` vs `{0}`); (3) for `n = 1` (`tspPoly 1`), `IsHamCycle` is
unreachable (`tspPoly 1 = ∅`). -/
theorem fp13_e4_witness :
    (∃ C : Finset (KEdge 4), IsHamCycle C) ∧
    ({0, (1 : Fin 4)} ≠ ({0} : Finset (Fin 4)) ∧ (1 : Fin 4) ≠ 0) ∧
    tspPoly 1 = ∅ := by
  refine ⟨?_, ⟨by decide, by decide⟩, ?_⟩
  · obtain ⟨C, hC, _⟩ := singleCycleOfNodupList (n := 4) (by omega)
      [⟨2, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩] rfl (by decide)
    exact ⟨C, hC⟩
  · apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hset : {y : Fin (Fintype.card (KEdge 1)) → ℚ |
        ∃ C : Finset (KEdge 1), IsHamCycle C ∧ y = chiHam C} = ∅ := by
      ext y; exact ⟨fun ⟨_, ⟨h3, _⟩, _⟩ => absurd h3 (by omega), False.elim⟩
    rw [tspPoly, hset, convexHull_empty] at hx
    exact Set.notMem_empty x hx

end HeldKarpAndWitness

end PNP.FioriniP13TSPHKReductionTheorem
