/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Luks (1982) Permutation-Group Stabilizer Towers, Strong Generating Sets, & Schreier's Lemma

This module formalizes the permutation-group data structures and polynomial-size generating-set
machinery underlying Eugene M. Luks's polynomial-time bounded-valence Graph Isomorphism algorithm
(*Journal of Computer and System Sciences* 25(1):42–65, 1982, `doi:10.1016/0022-0000(82)90009-5`;
preliminary version in *FOCS 1980*, pp. 42–49, `doi:10.1109/sfcs.1980.24`), building on Sims's
pointwise-stabilizer chain and Schreier's subgroup-generator lemma:

1. **Pointwise-Stabilizer Chain (`ptStabChain`) & Basic Orbits (`basicOrbit`):**
   - For any subgroup `G ≤ Equiv.Perm (Fin n)`, the descending chain
     `G = G^(0) ≥ G^(1) ≥ ⋯ ≥ G^(n) = ⊥` where `ptStabChain G k = {g ∈ G | ∀ i < k, g i = i}`.
   - Basic orbits `basicOrbit G k = {g k | g ∈ G^(k)}` satisfy `1 ≤ |Δ_k| ≤ n - k`,
     `[G^(k) : G^(k+1)] = |Δ_k|`, and the exact tower product formula
     `Nat.card G = ∏ k : Fin n, (basicOrbit G k).card` (`card_eq_prod_basicOrbit`).
2. **Strong Generating Tables (`StrongGeneratingTable`) & Unique Coset Factorization:**
   - Every `G ≤ Equiv.Perm (Fin n)` admits a `StrongGeneratingTable G` whose nontrivial transversal
     representatives `T.sgsFinset` form a Strong Generating Set (`sgsAtLevel_closure_eq`,
     `sgs_closure_eq`) of cardinality at most `n * (n - 1) / 2` (`sims_sgs_card_le`).
   - Every `g ∈ G` factors uniquely as `u_0 * u_1 * ⋯ * u_{n-1}` with `u_k` a level-`k`
     transversal representative (`unique_transversal_factorization`).
3. **Sims's Sift Algorithm (`siftSGS`) & Membership Testing in `O(n²)` Applications:**
   - Executable membership test `siftSGS T g` deciding `g ∈ G` (`siftSGS_mem_iff`) in at most `n`
     permutation multiplications (`siftSGSMultSteps_le`) and at most `n²` point evaluations
     (`siftSGSPointEvals_le`).
4. **Executable Sims Filter (`simsFilter`) — Polynomial-Size Generating-Set Reduction:**
   - Reduces any finite list `gens` of permutations on `Fin n` to an equivalent generating set of
     cardinality `≤ n * (n - 1) / 2` (`simsFilter_closure_eq`, `simsFilter_card_le`) in at most
     `gens.length * n` sift steps (`simsFilterSteps_le`).
5. **Schreier's Lemma (`schreier_generators_generate_stab`) & Bounded-Index Tower Closure:**
   - For any group `G`, subgroup `H ≤ G`, generating set `S` of `G`, and right-coset transversal
     `T` of `H` in `G`, the Schreier generators `{t * s * (rep (t * s))⁻¹ | t ∈ T, s ∈ S}` generate
     `H` with cardinality at most `[G : H] * |S|` (`schreier_generators_card_le`).
   - Composing Schreier's lemma with `simsFilter` keeps generating sets of bounded-index subgroups
     compressed to size `≤ n * (n - 1) / 2` (`schreier_simsFilter_poly_bound`).
-/

set_option autoImplicit false

namespace PNP.Luks82PermutationGroupTowerCore

open scoped Classical

/-! ## Section 1: Pointwise-Stabilizer Chain -/

/-- The `k`-th pointwise stabilizer `G^(k) = {g ∈ G | ∀ i < k, g i = i}` in the Sims tower of a
permutation group `G ≤ Equiv.Perm (Fin n)`. -/
def ptStabChain {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {g | g ∈ G ∧ ∀ i : Fin n, i.val < k → g i = i}
  mul_mem' := by
    intro a b ha hb
    refine ⟨G.mul_mem ha.1 hb.1, fun i hi => ?_⟩
    simp only [Equiv.Perm.mul_apply, hb.2 i hi, ha.2 i hi]
  one_mem' := ⟨G.one_mem, fun _ _ => rfl⟩
  inv_mem' := by
    intro a ha
    refine ⟨G.inv_mem ha.1, fun i hi => ?_⟩
    calc
      a⁻¹ i = a⁻¹ (a i) := by rw [ha.2 i hi]
      _ = i := a.symm_apply_apply i

/-- Membership characterization for `ptStabChain G k`. -/
@[simp]
theorem mem_ptStabChain_iff {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ)
    (g : Equiv.Perm (Fin n)) :
    g ∈ ptStabChain G k ↔ g ∈ G ∧ ∀ i : Fin n, i.val < k → g i = i :=
  Iff.rfl

/-- At level `0`, the pointwise stabilizer is the full group `G`. -/
@[simp]
theorem ptStabChain_zero {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ptStabChain G 0 = G := by
  ext g
  simp

/-- At any level `k ≥ n`, the pointwise stabilizer is the trivial subgroup `⊥`. -/
theorem ptStabChain_eq_bot {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {k : ℕ} (hk : n ≤ k) :
    ptStabChain G k = ⊥ := by
  ext g
  simp only [mem_ptStabChain_iff, Subgroup.mem_bot]
  constructor
  · intro ⟨_, hfix⟩
    exact Equiv.ext fun i => hfix i (lt_of_lt_of_le i.isLt hk)
  · rintro rfl
    exact ⟨G.one_mem, fun _ _ => rfl⟩

/-- At level `n`, the pointwise stabilizer is `⊥`. -/
@[simp]
theorem ptStabChain_self {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ptStabChain G n = ⊥ :=
  ptStabChain_eq_bot G le_rfl

/-- The pointwise-stabilizer chain is antitone (`k₁ ≤ k₂ → G^(k₂) ≤ G^(k₁)`). -/
theorem ptStabChain_le_of_le {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) :
    ptStabChain G k₂ ≤ ptStabChain G k₁ :=
  fun _ hg => ⟨hg.1, fun i hi => hg.2 i (lt_of_lt_of_le hi h)⟩

/-- `ptStabChain G` is an antitone map `ℕ → Subgroup (Equiv.Perm (Fin n))`. -/
theorem ptStabChain_antitone {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    Antitone (ptStabChain G) :=
  fun _ _ h => ptStabChain_le_of_le G h

/-- Every level of the pointwise-stabilizer chain is a subgroup of `G`. -/
theorem ptStabChain_le {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : ℕ) :
    ptStabChain G k ≤ G :=
  fun _ hg => hg.1

/-- One step down the chain fixes the single additional base point `k`. -/
theorem mem_ptStabChain_succ_iff {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n)
    (g : Equiv.Perm (Fin n)) :
    g ∈ ptStabChain G (k.val + 1) ↔ g ∈ ptStabChain G k.val ∧ g k = k := by
  simp only [mem_ptStabChain_iff]
  constructor
  · intro ⟨hg, hfix⟩
    exact ⟨⟨hg, fun i hi => hfix i (Nat.lt_succ_of_lt hi)⟩, hfix k (Nat.lt_succ_self k.val)⟩
  · intro ⟨⟨hg, hfix⟩, hgk⟩
    refine ⟨hg, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact hfix i hlt
    · have hik : i = k := Fin.ext heq
      rw [hik, hgk]

/-! ## Section 2: Basic Orbits and the Tower Product Formula -/

/-- The `k`-th basic orbit `Δ_k = {g k | g ∈ G^(k)}` of base point `k : Fin n`. -/
noncomputable def basicOrbit {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun y => ∃ g ∈ ptStabChain G k.val, g k = y)

/-- Membership characterization for `basicOrbit G k`. -/
@[simp]
theorem mem_basicOrbit_iff {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k y : Fin n) :
    y ∈ basicOrbit G k ↔ ∃ g ∈ ptStabChain G k.val, g k = y := by
  simp [basicOrbit]

/-- The base point `k` always lies in its own basic orbit `Δ_k`. -/
theorem self_mem_basicOrbit {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    k ∈ basicOrbit G k :=
  (mem_basicOrbit_iff G k k).mpr ⟨1, (ptStabChain G k.val).one_mem, rfl⟩

/-- Every basic orbit is nonempty. -/
theorem basicOrbit_nonempty {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    (basicOrbit G k).Nonempty :=
  ⟨k, self_mem_basicOrbit G k⟩

/-- Every basic orbit has positive cardinality. -/
theorem basicOrbit_card_pos {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    0 < (basicOrbit G k).card :=
  Finset.card_pos.mpr (basicOrbit_nonempty G k)

/-- Every point `y` in the `k`-th basic orbit satisfies `k ≤ y`, because elements of `G^(k)` fix
all points strictly less than `k`. -/
theorem le_of_mem_basicOrbit {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {k y : Fin n}
    (hy : y ∈ basicOrbit G k) :
    k.val ≤ y.val := by
  obtain ⟨g, hg, hgk⟩ := (mem_basicOrbit_iff G k y).mp hy
  by_contra hlt
  have hyk : y.val < k.val := Nat.lt_of_not_ge hlt
  have hgy : g y = y := hg.2 y hyk
  have heq : k = y := g.injective (hgk.trans hgy.symm)
  omega

/-- The `k`-th basic orbit has cardinality at most `n - k`. -/
theorem basicOrbit_card_le {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    (basicOrbit G k).card ≤ n - k.val := by
  have hsub : basicOrbit G k ⊆ Finset.univ.filter (fun y : Fin n => k.val ≤ y.val) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_of_mem_basicOrbit G hy⟩
  have hcard : (Finset.univ.filter (fun y : Fin n => k.val ≤ y.val)).card = n - k.val := by
    have hbij :
        Finset.univ.filter (fun y : Fin n => k.val ≤ y.val) =
          (Finset.Ico k.val n).attach.map
            ⟨fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩, by
              intro a b hab
              exact Subtype.ext (congrArg Fin.val hab)⟩ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach]
      constructor
      · intro hky
        exact ⟨⟨y.val, Finset.mem_Ico.mpr ⟨hky, y.isLt⟩⟩, rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩
        exact (Finset.mem_Ico.mp hv).1
    rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)

/-- Explicit bijection `Δ_k × G^(k+1) ≃ G^(k)` induced by choosing one transversal representative
in `G^(k)` for each point in `Δ_k`. -/
noncomputable def ptStabChainSuccEquivProd {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    {y : Fin n // y ∈ basicOrbit G k} × ptStabChain G (k.val + 1) ≃ ptStabChain G k.val := by
  let rep : {y : Fin n // y ∈ basicOrbit G k} → ptStabChain G k.val :=
    fun y =>
      let h := (mem_basicOrbit_iff G k y.1).mp y.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hrep : ∀ y, (rep y : Equiv.Perm (Fin n)) k = y.1 :=
    fun y => (Classical.choose_spec ((mem_basicOrbit_iff G k y.1).mp y.2)).2
  exact
    { toFun := fun p =>
        ⟨(rep p.1 : Equiv.Perm (Fin n)) * (p.2 : Equiv.Perm (Fin n)),
          (ptStabChain G k.val).mul_mem (rep p.1).2
            (ptStabChain_le_of_le G (Nat.le_succ k.val) p.2.2)⟩
      invFun := fun g =>
        let y : {y : Fin n // y ∈ basicOrbit G k} :=
          ⟨g.1 k, (mem_basicOrbit_iff G k (g.1 k)).mpr ⟨g.1, g.2, rfl⟩⟩
        let h : Equiv.Perm (Fin n) := (rep y : Equiv.Perm (Fin n))⁻¹ * g.1
        have hh_k : h ∈ ptStabChain G k.val :=
          (ptStabChain G k.val).mul_mem ((ptStabChain G k.val).inv_mem (rep y).2) g.2
        have hh_fix : h k = k := by
          change ((rep y : Equiv.Perm (Fin n))⁻¹ * g.1) k = k
          rw [Equiv.Perm.mul_apply]
          change (rep y : Equiv.Perm (Fin n))⁻¹ y.1 = k
          rw [← hrep y, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        (y, ⟨h, (mem_ptStabChain_succ_iff G k h).mpr ⟨hh_k, hh_fix⟩⟩)
      left_inv := by
        rintro ⟨y, h⟩
        dsimp only
        have hprod_mem : (rep y : Equiv.Perm (Fin n)) * h.1 ∈ ptStabChain G k.val :=
          (ptStabChain G k.val).mul_mem (rep y).2
            (ptStabChain_le_of_le G (Nat.le_succ k.val) h.2)
        have hy : ((rep y : Equiv.Perm (Fin n)) * h.1) k = y.1 := by
          rw [Equiv.Perm.mul_apply, ((mem_ptStabChain_succ_iff G k h.1).mp h.2).2, hrep y]
        have hy_eq : (⟨((rep y : Equiv.Perm (Fin n)) * h.1) k,
            (mem_basicOrbit_iff G k _).mpr ⟨_, hprod_mem, rfl⟩⟩ :
            {z : Fin n // z ∈ basicOrbit G k}) = y :=
          Subtype.ext hy
        apply Prod.ext
        · exact hy_eq
        · apply Subtype.ext
          change (rep ⟨((rep y : Equiv.Perm (Fin n)) * h.1) k, _⟩ : Equiv.Perm (Fin n))⁻¹ *
              ((rep y : Equiv.Perm (Fin n)) * h.1) = h.1
          rw [hy_eq]
          group
      right_inv := by
        intro g
        dsimp only
        apply Subtype.ext
        change (rep _ : Equiv.Perm (Fin n)) * ((rep _ : Equiv.Perm (Fin n))⁻¹ * g.1) = g.1
        group }

/-- Orbit-stabilizer cardinality recurrence at level `k`: `|G^(k)| = |Δ_k| · |G^(k+1)|`. -/
theorem card_ptStabChain_succ {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    Nat.card (ptStabChain G k.val) =
      (basicOrbit G k).card * Nat.card (ptStabChain G (k.val + 1)) := by
  rw [← Nat.card_congr (ptStabChainSuccEquivProd G k), Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The subgroup index `[G^(k) : G^(k+1)]` equals the cardinality of the `k`-th basic orbit. -/
theorem ptStabChain_succ_relIndex_eq_basicOrbit_card {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (k : Fin n) :
    ((ptStabChain G (k.val + 1)).subgroupOf (ptStabChain G k.val)).index =
      (basicOrbit G k).card := by
  have hmul := Subgroup.card_mul_index
    ((ptStabChain G (k.val + 1)).subgroupOf (ptStabChain G k.val))
  have hsub :
      Nat.card ((ptStabChain G (k.val + 1)).subgroupOf (ptStabChain G k.val)) =
        Nat.card (ptStabChain G (k.val + 1)) := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, ptStabChain_le_of_le G (Nat.le_succ k.val) y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hsub, card_ptStabChain_succ G k] at hmul
  have hpos : 0 < Nat.card (ptStabChain G (k.val + 1)) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)

/-- Partial tower product formula: `|G^(k)| = ∏_{i ≥ k} |Δ_i|` for every `k ≤ n`. -/
theorem card_ptStabChain_eq_prod {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ∀ d : ℕ, d ≤ n →
      Nat.card (ptStabChain G (n - d)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => n - d ≤ i.val), (basicOrbit G i).card
  | 0, _ => by
      simp only [Nat.sub_zero, ptStabChain_self, Nat.card_unique]
      have hemp : Finset.univ.filter (fun i : Fin n => n ≤ i.val) = ∅ := by
        ext i
        simp [Nat.not_le.mpr i.isLt]
      rw [hemp, Finset.prod_empty]
  | d + 1, hd => by
      have hk_lt : n - (d + 1) < n := by omega
      let k : Fin n := ⟨n - (d + 1), hk_lt⟩
      have hk_succ : k.val + 1 = n - d := by
        show n - (d + 1) + 1 = n - d
        omega
      have hcard := card_ptStabChain_succ G k
      rw [hk_succ] at hcard
      have ih := card_ptStabChain_eq_prod G d (Nat.le_of_succ_le hd)
      have hsplit :
          Finset.univ.filter (fun i : Fin n => n - (d + 1) ≤ i.val) =
            insert k (Finset.univ.filter (fun i : Fin n => n - d ≤ i.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.eq_or_lt_of_le hi with heq | hlt
          · left; exact Fin.ext heq.symm
          · right; omega
        · rintro (rfl | hi)
          · exact le_rfl
          · omega
      have hk_not_mem : k ∉ Finset.univ.filter (fun i : Fin n => n - d ≤ i.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        show n - (d + 1) < n - d
        omega
      rw [hsplit, Finset.prod_insert hk_not_mem, ← ih]
      exact hcard

/-- **Sims Tower Product Formula:** The order of every permutation group `G ≤ Equiv.Perm (Fin n)`
equals the product of the sizes of its basic orbits `∏ k : Fin n, |Δ_k|`. -/
theorem card_eq_prod_basicOrbit {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    Nat.card G = ∏ k : Fin n, (basicOrbit G k).card := by
  have h := card_ptStabChain_eq_prod G n le_rfl
  simp only [Nat.sub_self, ptStabChain_zero, Nat.zero_le, Finset.filter_true] at h
  exact h

/-! ## Section 3: Strong Generating Tables, Unique Factorization, and the `n(n-1)/2` Bound -/

/-- A transversal table (Sims strong generating table) for `G ≤ Equiv.Perm (Fin n)`:
entry `rep k y` is `some u` with `u ∈ G^(k)` and `u k = y` whenever `y ∈ Δ_k`, `some 1` on the
diagonal `y = k`, and `none` outside `Δ_k`. -/
structure StrongGeneratingTable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) where
  -- Coset representative lookup at level `k` for target point `y`.
  rep : Fin n → Fin n → Option (Equiv.Perm (Fin n))
  -- `rep k y` is populated if and only if `y` lies in the `k`-th basic orbit `Δ_k`.
  rep_some_iff : ∀ k y : Fin n, (rep k y).isSome ↔ y ∈ basicOrbit G k
  -- Every populated representative at level `k` belongs to `G^(k)`.
  rep_mem : ∀ k y : Fin n, ∀ u : Equiv.Perm (Fin n), rep k y = some u → u ∈ ptStabChain G k.val
  -- Every populated representative `u` at `(k, y)` maps `k` to `y`.
  rep_apply : ∀ k y : Fin n, ∀ u : Equiv.Perm (Fin n), rep k y = some u → u k = y
  -- The diagonal entry `(k, k)` is always the identity permutation `1`.
  rep_diag : ∀ k : Fin n, rep k k = some 1

/-- Every subgroup `G ≤ Equiv.Perm (Fin n)` admits a `StrongGeneratingTable G`. -/
theorem exists_strongGeneratingTable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    Nonempty (StrongGeneratingTable G) := by
  refine ⟨{
    rep := fun k y =>
      if hky : y = k then some 1
      else if hy : y ∈ basicOrbit G k then
        some (Classical.choose ((mem_basicOrbit_iff G k y).mp hy))
      else none
    rep_some_iff := fun k y => by
      by_cases hky : y = k
      · subst hky
        simp only [dite_true, Option.isSome_some, true_iff]
        exact self_mem_basicOrbit G y
      · by_cases hy : y ∈ basicOrbit G k
        · simp [hky, hy]
        · simp [hky, hy]
    rep_mem := fun k y u hu => by
      by_cases hky : y = k
      · simp only [hky, dite_true, Option.some.injEq] at hu
        rw [← hu]
        exact (ptStabChain G k.val).one_mem
      · by_cases hy : y ∈ basicOrbit G k
        · simp only [hky, dite_false, hy, dite_true, Option.some.injEq] at hu
          rw [← hu]
          exact (Classical.choose_spec ((mem_basicOrbit_iff G k y).mp hy)).1
        · simp [hky, hy] at hu
    rep_apply := fun k y u hu => by
      by_cases hky : y = k
      · subst hky
        simp only [dite_true, Option.some.injEq] at hu
        rw [← hu]
        rfl
      · by_cases hy : y ∈ basicOrbit G k
        · simp only [hky, dite_false, hy, dite_true, Option.some.injEq] at hu
          rw [← hu]
          exact (Classical.choose_spec ((mem_basicOrbit_iff G k y).mp hy)).2
        · simp [hky, hy] at hu
    rep_diag := fun k => by simp
  }⟩

/-- Every populated off-diagonal entry `T.rep k y = some u` satisfies `k ≤ y`. -/
theorem StrongGeneratingTable.le_of_rep_eq_some {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) {k y : Fin n} {u : Equiv.Perm (Fin n)}
    (hu : T.rep k y = some u) :
    k.val ≤ y.val :=
  le_of_mem_basicOrbit G ((T.rep_some_iff k y).mp (by simp [hu]))

/-- The set of strict upper-triangular pairs `{(i, j) : Fin n × Fin n | i < j}`. -/
def strictUpperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < p.2.val)

/-- There are exactly `n * (n - 1) / 2` strict upper-triangular pairs in `Fin n × Fin n`. -/
theorem strictUpperPairs_card (n : ℕ) :
    (strictUpperPairs n).card = n * (n - 1) / 2 := by
  induction n with
  | zero =>
      simp [strictUpperPairs]
  | succ m ih =>
      have hsplit :
          strictUpperPairs (m + 1) =
            (strictUpperPairs m).map
              ⟨fun p => (p.1.castSucc, p.2.castSucc), by
                intro a b hab
                have h1 := congrArg (fun q : Fin (m + 1) × Fin (m + 1) => q.1.val) hab
                have h2 := congrArg (fun q : Fin (m + 1) × Fin (m + 1) => q.2.val) hab
                exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩ ∪
            Finset.univ.map
              ⟨fun i : Fin m => (i.castSucc, Fin.last m), by
                intro a b hab
                have h1 := congrArg (fun q : Fin (m + 1) × Fin (m + 1) => q.1.val) hab
                exact Fin.ext h1⟩ := by
        ext ⟨a, b⟩
        simp only [strictUpperPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map]
        constructor
        · intro hab
          by_cases hb : b.val < m
          · left
            refine ⟨(⟨a.val, lt_trans hab hb⟩, ⟨b.val, hb⟩), hab, ?_⟩
            exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
          · right
            have hbm : b.val = m := by omega
            refine ⟨⟨a.val, by omega⟩, ?_⟩
            exact Prod.ext (Fin.ext rfl) (Fin.ext hbm.symm)
        · rintro (⟨⟨a', b'⟩, hab', heq⟩ | ⟨a', heq⟩)
          · cases heq
            exact hab'
          · cases heq
            exact a'.isLt
      have hdisj :
          Disjoint
            ((strictUpperPairs m).map
              ⟨fun p => (p.1.castSucc, p.2.castSucc), by
                intro a b hab
                have h1 := congrArg (fun q : Fin (m + 1) × Fin (m + 1) => q.1.val) hab
                have h2 := congrArg (fun q : Fin (m + 1) × Fin (m + 1) => q.2.val) hab
                exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩)
            (Finset.univ.map
              ⟨fun i : Fin m => (i.castSucc, Fin.last m), by
                intro a b hab
                have h1 := congrArg (fun q : Fin (m + 1) × Fin (m + 1) => q.1.val) hab
                exact Fin.ext h1⟩) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨⟨_, b'⟩, _, rfl⟩ := hp1
        obtain ⟨_, _, hlast⟩ := hp2
        have hb : b'.val = m := (congrArg (fun q : Fin (m + 1) × Fin (m + 1) => q.2.val) hlast).symm
        exact Nat.ne_of_lt b'.isLt hb
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, ih,
        Finset.card_univ, Fintype.card_fin]
      cases m with
      | zero => simp
      | succ k =>
          have h2 : ∃ q : ℕ, (k + 1) * k = 2 * q := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(t + t + 1) * t, by ring⟩
            · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          obtain ⟨q, hq⟩ := h2
          have h3 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          simp only [Nat.add_sub_cancel]
          rw [h3, hq]
          omega

/-- The nontrivial transversal representatives at levels `≥ k` in a `StrongGeneratingTable G`. -/
noncomputable def StrongGeneratingTable.sgsAtLevel {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  ((strictUpperPairs n).filter (fun p => k ≤ p.1.val ∧ (T.rep p.1 p.2).isSome)).image
    (fun p => (T.rep p.1 p.2).getD 1)

/-- The full Strong Generating Set `T.sgsFinset` of nontrivial transversal representatives. -/
noncomputable def StrongGeneratingTable.sgsFinset {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) : Finset (Equiv.Perm (Fin n)) :=
  T.sgsAtLevel 0

/-- Every element of `T.sgsAtLevel k` belongs to the `k`-th pointwise stabilizer `G^(k)`. -/
theorem StrongGeneratingTable.sgsAtLevel_subset_ptStab {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (k : ℕ) {u : Equiv.Perm (Fin n)}
    (hu : u ∈ T.sgsAtLevel k) :
    u ∈ ptStabChain G k := by
  simp only [sgsAtLevel, Finset.mem_image, Finset.mem_filter] at hu
  obtain ⟨⟨i, j⟩, ⟨_, hik, hsome⟩, rfl⟩ := hu
  cases hrep : T.rep i j with
  | none => simp [hrep] at hsome
  | some w =>
      simp only [Option.getD_some]
      exact ptStabChain_le_of_le G hik (T.rep_mem i j w hrep)

/-- Every element of `T.sgsFinset` belongs to `G`. -/
theorem StrongGeneratingTable.sgsFinset_subset_group {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) {u : Equiv.Perm (Fin n)} (hu : u ∈ T.sgsFinset) :
    u ∈ G := by
  simpa using T.sgsAtLevel_subset_ptStab 0 hu

/-- **Sims SGS Size Bound (`≤ n(n-1)/2`):** The Strong Generating Set extracted from any
`StrongGeneratingTable G` contains at most `n * (n - 1) / 2` permutations. -/
theorem sims_sgs_card_le {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) :
    T.sgsFinset.card ≤ n * (n - 1) / 2 := by
  calc
    T.sgsFinset.card ≤
        ((strictUpperPairs n).filter (fun p => 0 ≤ p.1.val ∧ (T.rep p.1 p.2).isSome)).card :=
      Finset.card_image_le
    _ ≤ (strictUpperPairs n).card := Finset.card_filter_le _ _
    _ = n * (n - 1) / 2 := strictUpperPairs_card n

/-- Ordered product `u_k * u_{k+1} * ⋯ * u_{n-1}` of a tuple of level representatives starting from
level `k`. -/
def prodFromLevel {n : ℕ} (u : Fin n → Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) :=
  (((List.finRange n).drop k).map u).prod

/-- `prodFromLevel` at any `k ≥ n` is the identity `1`. -/
theorem prodFromLevel_eq_one {n : ℕ} (u : Fin n → Equiv.Perm (Fin n)) {k : ℕ} (hk : n ≤ k) :
    prodFromLevel u k = 1 := by
  have hlen : (List.finRange n).length ≤ k := by simpa using hk
  simp [prodFromLevel, List.drop_eq_nil_of_le hlen]

/-- One-step unfolding of `prodFromLevel` at `k : Fin n`. -/
theorem prodFromLevel_step {n : ℕ} (u : Fin n → Equiv.Perm (Fin n)) (k : Fin n) :
    prodFromLevel u k.val = u k * prodFromLevel u (k.val + 1) := by
  have hk : k.val < (List.finRange n).length := by simp
  have hdrop :
      (List.finRange n).drop k.val = k :: (List.finRange n).drop (k.val + 1) := by
    rw [List.drop_eq_getElem_cons hk]
    simp
  simp [prodFromLevel, hdrop]

/-- A tuple `u : Fin n → Equiv.Perm (Fin n)` is a valid transversal tuple for `T` if each `u k`
is a populated level-`k` representative of `T`. -/
def IsTransversalTuple {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (u : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, ∃ y : Fin n, T.rep k y = some (u k)

/-- Every suffix product `prodFromLevel u k` of a transversal tuple belongs to `G^(k)`. -/
theorem prodFromLevel_mem_ptStab {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) {u : Fin n → Equiv.Perm (Fin n)} (hu : IsTransversalTuple T u) :
    ∀ d : ℕ, d ≤ n → prodFromLevel u (n - d) ∈ ptStabChain G (n - d)
  | 0, _ => by
      simp [prodFromLevel_eq_one u le_rfl]
  | d + 1, hd => by
      have hk_lt : n - (d + 1) < n := by omega
      let k : Fin n := ⟨n - (d + 1), hk_lt⟩
      have hk_succ : k.val + 1 = n - d := by
        show n - (d + 1) + 1 = n - d
        omega
      rw [show n - (d + 1) = k.val from rfl, prodFromLevel_step u k, hk_succ]
      obtain ⟨y, hy⟩ := hu k
      have huk : u k ∈ ptStabChain G k.val := T.rep_mem k y (u k) hy
      have hrest : prodFromLevel u (n - d) ∈ ptStabChain G k.val :=
        ptStabChain_le_of_le G (by omega) (prodFromLevel_mem_ptStab T hu d (Nat.le_of_succ_le hd))
      exact (ptStabChain G k.val).mul_mem huk hrest

/-- Every suffix product `prodFromLevel u k` of a transversal tuple lies in `closure (T.sgsAtLevel k)`. -/
theorem prodFromLevel_mem_closure_sgsAtLevel {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) {u : Fin n → Equiv.Perm (Fin n)} (hu : IsTransversalTuple T u) :
    ∀ d : ℕ, d ≤ n →
      prodFromLevel u (n - d) ∈
        Subgroup.closure (T.sgsAtLevel (n - d) : Set (Equiv.Perm (Fin n)))
  | 0, _ => by
      rw [Nat.sub_zero, prodFromLevel_eq_one u le_rfl]
      exact Subgroup.one_mem _
  | d + 1, hd => by
      have hk_lt : n - (d + 1) < n := by omega
      let k : Fin n := ⟨n - (d + 1), hk_lt⟩
      have hk_succ : k.val + 1 = n - d := by
        show n - (d + 1) + 1 = n - d
        omega
      rw [show n - (d + 1) = k.val from rfl, prodFromLevel_step u k, hk_succ]
      obtain ⟨y, hy⟩ := hu k
      have huk_mem :
          u k ∈ Subgroup.closure (T.sgsAtLevel k.val : Set (Equiv.Perm (Fin n))) := by
        by_cases hky : k = y
        · subst hky
          rw [T.rep_diag k] at hy
          injection hy with h1
          rw [← h1]
          exact Subgroup.one_mem _
        · have hlt : k.val < y.val :=
            lt_of_le_of_ne (T.le_of_rep_eq_some hy) (fun h => hky (Fin.ext h))
          apply Subgroup.subset_closure
          simp only [Finset.mem_coe, StrongGeneratingTable.sgsAtLevel, Finset.mem_image,
            Finset.mem_filter, strictUpperPairs, Finset.mem_univ, true_and]
          refine ⟨(k, y), ⟨hlt, le_rfl, by simp [hy]⟩, ?_⟩
          simp [hy]
      have hmono :
          Subgroup.closure (T.sgsAtLevel (n - d) : Set (Equiv.Perm (Fin n))) ≤
            Subgroup.closure (T.sgsAtLevel k.val : Set (Equiv.Perm (Fin n))) := by
        apply Subgroup.closure_mono
        intro x hx
        simp only [Finset.mem_coe, StrongGeneratingTable.sgsAtLevel, Finset.mem_image,
          Finset.mem_filter] at hx ⊢
        obtain ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩ := hx
        exact ⟨p, ⟨hp1, le_trans (by omega) hp2, hp3⟩, rfl⟩
      exact Subgroup.mul_mem _ huk_mem
        (hmono (prodFromLevel_mem_closure_sgsAtLevel T hu d (Nat.le_of_succ_le hd)))

/-- Existence of a transversal factorization starting at level `k` for every `g ∈ G^(k)`. -/
private theorem exists_transversal_factorization_from {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} (T : StrongGeneratingTable G) :
    ∀ d : ℕ, d ≤ n → ∀ g ∈ ptStabChain G (n - d),
      ∃ u : Fin n → Equiv.Perm (Fin n),
        IsTransversalTuple T u ∧
        (∀ i : Fin n, i.val < n - d → u i = 1) ∧
        prodFromLevel u (n - d) = g
  | 0, _, g, hg => by
      simp only [Nat.sub_zero, ptStabChain_self, Subgroup.mem_bot] at hg
      subst hg
      refine ⟨fun _ => 1, fun k => ⟨k, T.rep_diag k⟩, fun _ _ => rfl, ?_⟩
      exact prodFromLevel_eq_one _ le_rfl
  | d + 1, hd, g, hg => by
      have hk_lt : n - (d + 1) < n := by omega
      let k : Fin n := ⟨n - (d + 1), hk_lt⟩
      have hk_succ : k.val + 1 = n - d := by
        show n - (d + 1) + 1 = n - d
        omega
      have hy_mem : g k ∈ basicOrbit G k :=
        (mem_basicOrbit_iff G k (g k)).mpr ⟨g, hg, rfl⟩
      have hsome : (T.rep k (g k)).isSome := (T.rep_some_iff k (g k)).mpr hy_mem
      cases hrep : T.rep k (g k) with
      | none => simp [hrep] at hsome
      | some uk =>
          have huk_mem : uk ∈ ptStabChain G k.val := T.rep_mem k (g k) uk hrep
          have huk_app : uk k = g k := T.rep_apply k (g k) uk hrep
          have hrem_k : uk⁻¹ * g ∈ ptStabChain G k.val :=
            (ptStabChain G k.val).mul_mem ((ptStabChain G k.val).inv_mem huk_mem) hg
          have hrem_fix : (uk⁻¹ * g) k = k := by
            rw [Equiv.Perm.mul_apply, ← huk_app, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          have hrem_succ : uk⁻¹ * g ∈ ptStabChain G (n - d) := by
            rw [← hk_succ]
            exact (mem_ptStabChain_succ_iff G k (uk⁻¹ * g)).mpr ⟨hrem_k, hrem_fix⟩
          obtain ⟨u, hu_tup, hu_lt, hu_prod⟩ :=
            exists_transversal_factorization_from T d (Nat.le_of_succ_le hd) (uk⁻¹ * g) hrem_succ
          let u' : Fin n → Equiv.Perm (Fin n) := fun i => if i = k then uk else u i
          refine ⟨u', ?_, ?_, ?_⟩
          · intro i
            by_cases hik : i = k
            · rw [hik]
              simp only [u', ite_true]
              exact ⟨g k, hrep⟩
            · simp only [u', hik, ite_false]
              exact hu_tup i
          · intro i hi
            have hik : i ≠ k := fun h => by
              have : i.val = n - (d + 1) := congrArg Fin.val h
              omega
            simp only [u', hik, ite_false]
            exact hu_lt i (by omega)
          · have hrest_eq : prodFromLevel u' (n - d) = prodFromLevel u (n - d) := by
              unfold prodFromLevel
              congr 1
              apply List.map_congr_left
              intro i hi
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi
              have hget : (((List.finRange n).drop (n - d))[idx]).val = n - d + idx := by
                simp [List.getElem_drop]
              have hne : ((List.finRange n).drop (n - d))[idx] ≠ k := by
                intro heq
                have hval := congrArg Fin.val heq
                rw [hget] at hval
                change n - d + idx = n - (d + 1) at hval
                omega
              simp only [u', hne, ite_false]
            rw [show n - (d + 1) = k.val from rfl, prodFromLevel_step u' k, hk_succ, hrest_eq,
              hu_prod]
            simp [u']

/-- Uniqueness of transversal tuples starting from level `n - d`. -/
private theorem transversal_tuple_unique_from {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) {u v : Fin n → Equiv.Perm (Fin n)}
    (hu : IsTransversalTuple T u) (hv : IsTransversalTuple T v) :
    ∀ d : ℕ, d ≤ n →
      prodFromLevel u (n - d) = prodFromLevel v (n - d) →
      ∀ i : Fin n, n - d ≤ i.val → u i = v i
  | 0, _, _, i, hi => by
      have := i.isLt
      omega
  | d + 1, hd, heq, i, hi => by
      have hk_lt : n - (d + 1) < n := by omega
      let k : Fin n := ⟨n - (d + 1), hk_lt⟩
      have hk_succ : k.val + 1 = n - d := by
        show n - (d + 1) + 1 = n - d
        omega
      rw [show n - (d + 1) = k.val from rfl, prodFromLevel_step u k, prodFromLevel_step v k,
        hk_succ] at heq
      have hu_rest := prodFromLevel_mem_ptStab T hu d (Nat.le_of_succ_le hd)
      have hv_rest := prodFromLevel_mem_ptStab T hv d (Nat.le_of_succ_le hd)
      have hu_fix : prodFromLevel u (n - d) k = k := hu_rest.2 k (by omega)
      have hv_fix : prodFromLevel v (n - d) k = k := hv_rest.2 k (by omega)
      have h_app : u k k = v k k := by
        have h1 := congrArg (fun p : Equiv.Perm (Fin n) => p k) heq
        simpa [Equiv.Perm.mul_apply, hu_fix, hv_fix] using h1
      obtain ⟨yu, hyu⟩ := hu k
      obtain ⟨yv, hyv⟩ := hv k
      have hy_eq : yu = yv := by
        rw [← T.rep_apply k yu (u k) hyu, ← T.rep_apply k yv (v k) hyv, h_app]
      subst hy_eq
      have huk_eq : u k = v k := by
        have : some (u k) = some (v k) := hyu.symm.trans hyv
        exact Option.some.inj this
      rw [huk_eq] at heq
      have hrest_eq : prodFromLevel u (n - d) = prodFromLevel v (n - d) :=
        mul_left_cancel heq
      rcases Nat.eq_or_lt_of_le hi with heqi | hlti
      · have hik : i = k := Fin.ext heqi.symm
        rw [hik, huk_eq]
      · exact transversal_tuple_unique_from T hu hv d (Nat.le_of_succ_le hd) hrest_eq i (by omega)

/-- **Unique Transversal / Coset Factorization:** Every `g ∈ G` factors uniquely as
`u_0 * u_1 * ⋯ * u_{n-1}` where each `u_k` is a level-`k` transversal representative in `T`. -/
theorem unique_transversal_factorization {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) :
    ∃! u : Fin n → Equiv.Perm (Fin n), IsTransversalTuple T u ∧ prodFromLevel u 0 = g := by
  have hg0 : g ∈ ptStabChain G (n - n) := by simpa using hg
  obtain ⟨u, hu_tup, _, hu_prod⟩ := exists_transversal_factorization_from T n le_rfl g hg0
  rw [Nat.sub_self] at hu_prod
  refine ⟨u, ⟨hu_tup, hu_prod⟩, ?_⟩
  rintro v ⟨hv_tup, hv_prod⟩
  funext i
  have heq : prodFromLevel v (n - n) = prodFromLevel u (n - n) := by
    rw [Nat.sub_self, hv_prod, hu_prod]
  exact transversal_tuple_unique_from T hv_tup hu_tup n le_rfl heq i (by omega)

/-- **Strong Generating Property at Every Level:** For every `k ≤ n`, `T.sgsAtLevel k` generates
the `k`-th pointwise stabilizer `ptStabChain G k`. -/
theorem sgsAtLevel_closure_eq {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (k : ℕ) :
    Subgroup.closure (T.sgsAtLevel k : Set (Equiv.Perm (Fin n))) = ptStabChain G k := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro u hu
    exact T.sgsAtLevel_subset_ptStab k hu
  · intro g hg
    by_cases hk : k ≤ n
    · have hkd : n - (n - k) = k := Nat.sub_sub_self hk
      have hg' : g ∈ ptStabChain G (n - (n - k)) := by rwa [hkd]
      obtain ⟨u, hu_tup, _, hu_prod⟩ :=
        exists_transversal_factorization_from T (n - k) (Nat.sub_le n k) g hg'
      have hmem := prodFromLevel_mem_closure_sgsAtLevel T hu_tup (n - k) (Nat.sub_le n k)
      rw [hu_prod, hkd] at hmem
      exact hmem
    · have hbot : ptStabChain G k = ⊥ := ptStabChain_eq_bot G (Nat.le_of_not_ge hk)
      rw [hbot, Subgroup.mem_bot] at hg
      subst hg
      exact Subgroup.one_mem _

/-- `T.sgsFinset` generates the full permutation group `G`. -/
theorem sgs_closure_eq {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) :
    Subgroup.closure (T.sgsFinset : Set (Equiv.Perm (Fin n))) = G := by
  simpa [StrongGeneratingTable.sgsFinset] using sgsAtLevel_closure_eq T 0

/-- **Unconditional Sims SGS Existence Theorem:** Every subgroup `G ≤ Equiv.Perm (Fin n)` admits
a Strong Generating Set `S` of cardinality `≤ n * (n - 1) / 2` such that `S ∩ G^(k)` generates
`G^(k)` for every level `k`. -/
theorem exists_sims_sgs_card_le {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ∃ S : Finset (Equiv.Perm (Fin n)),
      S.card ≤ n * (n - 1) / 2 ∧
      Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = G ∧
      ∀ k : ℕ,
        Subgroup.closure ((S.filter (fun g => g ∈ ptStabChain G k)) : Set (Equiv.Perm (Fin n))) =
          ptStabChain G k := by
  obtain ⟨T⟩ := exists_strongGeneratingTable G
  refine ⟨T.sgsFinset, sims_sgs_card_le T, sgs_closure_eq T, fun k => ?_⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    exact (Finset.mem_filter.mp hg).2
  · calc
      ptStabChain G k = Subgroup.closure (T.sgsAtLevel k : Set (Equiv.Perm (Fin n))) :=
        (sgsAtLevel_closure_eq T k).symm
      _ ≤ Subgroup.closure
            ((T.sgsFinset.filter (fun g => g ∈ ptStabChain G k)) : Set (Equiv.Perm (Fin n))) := by
        apply Subgroup.closure_mono
        intro g hg
        simp only [Finset.mem_coe, Finset.mem_filter]
        refine ⟨?_, T.sgsAtLevel_subset_ptStab k (Finset.mem_coe.mp hg)⟩
        have hg' : g ∈ T.sgsAtLevel k := Finset.mem_coe.mp hg
        simp only [StrongGeneratingTable.sgsFinset, StrongGeneratingTable.sgsAtLevel,
          Finset.mem_image, Finset.mem_filter] at hg' ⊢
        obtain ⟨p, ⟨hp1, _, hp3⟩, rfl⟩ := hg'
        exact ⟨p, ⟨hp1, Nat.zero_le _, hp3⟩, rfl⟩

/-! ## Section 4: Sims's Sift Algorithm and `O(n²)` Membership Decision -/

/-- Recursive loop for Sims's sift algorithm over a remaining list of base points `ks`, returning
`(accepted, multSteps)`. -/
def siftSGSList {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) :
    List (Fin n) → Equiv.Perm (Fin n) → Bool × ℕ
  | [], cur => (decide (cur = 1), 0)
  | k :: ks, cur =>
      match T.rep k (cur k) with
      | none => (false, 1)
      | some u =>
          let res := siftSGSList T ks (u⁻¹ * cur)
          (res.1, res.2 + 1)

/-- Sims's sift membership decision procedure `siftSGS T g` for `g : Equiv.Perm (Fin n)`. -/
def siftSGS {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (g : Equiv.Perm (Fin n)) : Bool :=
  (siftSGSList T (List.finRange n) g).1

/-- Number of permutation multiplications / table probes executed by `siftSGS T g`. -/
def siftSGSMultSteps {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (g : Equiv.Perm (Fin n)) : ℕ :=
  (siftSGSList T (List.finRange n) g).2

/-- Total point-evaluation work (`n` evaluations per permutation multiplication) of `siftSGS T g`. -/
def siftSGSPointEvals {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (g : Equiv.Perm (Fin n)) : ℕ :=
  n * siftSGSMultSteps T g

/-- Upper bound on the multiplication step count of `siftSGSList`. -/
private theorem siftSGSList_steps_le {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) :
    ∀ (ks : List (Fin n)) (cur : Equiv.Perm (Fin n)),
      (siftSGSList T ks cur).2 ≤ ks.length
  | [], _ => by simp [siftSGSList]
  | k :: ks, cur => by
      simp only [siftSGSList, List.length_cons]
      cases hrep : T.rep k (cur k) with
      | none => simp
      | some u =>
          dsimp only
          have ih := siftSGSList_steps_le T ks (u⁻¹ * cur)
          omega

/-- `siftSGS` performs at most `n` permutation multiplications. -/
theorem siftSGSMultSteps_le {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (g : Equiv.Perm (Fin n)) :
    siftSGSMultSteps T g ≤ n := by
  simpa [siftSGSMultSteps] using siftSGSList_steps_le T (List.finRange n) g

/-- `siftSGS` performs at most `n²` point evaluations (`O(n²)` permutation applications). -/
theorem siftSGSPointEvals_le {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (g : Equiv.Perm (Fin n)) :
    siftSGSPointEvals T g ≤ n ^ 2 := by
  calc
    siftSGSPointEvals T g = n * siftSGSMultSteps T g := rfl
    _ ≤ n * n := Nat.mul_le_mul_left n (siftSGSMultSteps_le T g)
    _ = n ^ 2 := (sq n).symm

/-- Soundness and completeness invariant of `siftSGSList` on suffixes `(List.finRange n).drop (n - d)`. -/
private theorem siftSGSList_drop_iff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) :
    ∀ d : ℕ, d ≤ n → ∀ cur : Equiv.Perm (Fin n),
      (∀ i : Fin n, i.val < n - d → cur i = i) →
      ((siftSGSList T ((List.finRange n).drop (n - d)) cur).1 = true ↔
        cur ∈ ptStabChain G (n - d))
  | 0, _, cur, hfix => by
      have hnil : (List.finRange n).drop (n - 0) = [] := by
        simp [List.drop_eq_nil_of_le]
      rw [hnil]
      simp only [siftSGSList, decide_eq_true_eq, Nat.sub_zero, ptStabChain_self, Subgroup.mem_bot]
  | d + 1, hd, cur, hfix => by
      have hk_lt : n - (d + 1) < n := by omega
      let k : Fin n := ⟨n - (d + 1), hk_lt⟩
      have hk_succ : k.val + 1 = n - d := by
        show n - (d + 1) + 1 = n - d
        omega
      have hdrop :
          (List.finRange n).drop (n - (d + 1)) = k :: (List.finRange n).drop (n - d) := by
        have hlen : n - (d + 1) < (List.finRange n).length := by simpa using hk_lt
        rw [List.drop_eq_getElem_cons hlen]
        simp [k, hk_succ]
      rw [hdrop]
      simp only [siftSGSList]
      cases hrep : T.rep k (cur k) with
      | none =>
          simp only [Bool.false_eq_true, false_iff]
          intro hmem
          have horb : cur k ∈ basicOrbit G k :=
            (mem_basicOrbit_iff G k (cur k)).mpr ⟨cur, hmem, rfl⟩
          have hsome := (T.rep_some_iff k (cur k)).mpr horb
          simp [hrep] at hsome
      | some u =>
          have hu_mem : u ∈ ptStabChain G k.val := T.rep_mem k (cur k) u hrep
          have hu_app : u k = cur k := T.rep_apply k (cur k) u hrep
          have hfix_next : ∀ i : Fin n, i.val < n - d → (u⁻¹ * cur) i = i := by
            intro i hi
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i.val < k.val + 1)) with
              hlt | heq
            · have hui : u i = i := hu_mem.2 i hlt
              rw [Equiv.Perm.mul_apply, hfix i hlt]
              calc
                u⁻¹ i = u⁻¹ (u i) := by rw [hui]
                _ = i := u.symm_apply_apply i
            · have hik : i = k := Fin.ext heq
              subst hik
              rw [Equiv.Perm.mul_apply, ← hu_app, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          have ih := siftSGSList_drop_iff T d (Nat.le_of_succ_le hd) (u⁻¹ * cur) hfix_next
          rw [ih]
          constructor
          · intro hrem
            have hrem_k : u⁻¹ * cur ∈ ptStabChain G k.val :=
              ptStabChain_le_of_le G (by omega) hrem
            have hprod : cur ∈ ptStabChain G k.val := by
              have hm := (ptStabChain G k.val).mul_mem hu_mem hrem_k
              simpa [mul_assoc] using hm
            exact hprod
          · intro hcur
            have hprod : u⁻¹ * cur ∈ ptStabChain G k.val :=
              (ptStabChain G k.val).mul_mem ((ptStabChain G k.val).inv_mem hu_mem) hcur
            have hfix_k : (u⁻¹ * cur) k = k := by
              rw [Equiv.Perm.mul_apply, ← hu_app, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            rw [← hk_succ]
            exact (mem_ptStabChain_succ_iff G k (u⁻¹ * cur)).mpr ⟨hprod, hfix_k⟩

/-- **Sims Sift Membership Theorem:** `siftSGS T g = true` if and only if `g ∈ G`. -/
theorem siftSGS_mem_iff {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (T : StrongGeneratingTable G) (g : Equiv.Perm (Fin n)) :
    siftSGS T g = true ↔ g ∈ G := by
  have h := siftSGSList_drop_iff T n le_rfl g (fun i hi => by omega)
  simpa [siftSGS, Nat.sub_self] using h

/-! ## Section 5: Executable Sims Filter (`simsFilter`) — Polynomial Generating-Set Reduction -/

/-- Partial upper-triangular table used by `simsFilter`: `tbl i j` stores at most one permutation
fixing `< i` and sending `i ↦ j` (with `i < j`). -/
abbrev SimsTable (n : ℕ) := Fin n → Fin n → Option (Equiv.Perm (Fin n))

/-- The empty Sims filter table. -/
def emptySimsTable (n : ℕ) : SimsTable n := fun _ _ => none

/-- Invariant for a valid partial `SimsTable n`. -/
def SimsTableValid {n : ℕ} (tbl : SimsTable n) : Prop :=
  ∀ i j : Fin n, ∀ u : Equiv.Perm (Fin n),
    tbl i j = some u →
    (∀ a : Fin n, a.val < i.val → u a = a) ∧ u i = j ∧ i.val < j.val

/-- The finite set of all permutations stored in strict upper-triangular slots of `tbl`. -/
noncomputable def simsTableEntries {n : ℕ} (tbl : SimsTable n) : Finset (Equiv.Perm (Fin n)) :=
  ((strictUpperPairs n).filter (fun p => (tbl p.1 p.2).isSome)).image
    (fun p => (tbl p.1 p.2).getD 1)

/-- Every `SimsTable n` stores at most `n * (n - 1) / 2` permutations. -/
theorem simsTableEntries_card_le {n : ℕ} (tbl : SimsTable n) :
    (simsTableEntries tbl).card ≤ n * (n - 1) / 2 := by
  calc
    (simsTableEntries tbl).card ≤
        ((strictUpperPairs n).filter (fun p => (tbl p.1 p.2).isSome)).card :=
      Finset.card_image_le
    _ ≤ (strictUpperPairs n).card := Finset.card_filter_le _ _
    _ = n * (n - 1) / 2 := strictUpperPairs_card n

/-- Monotonicity of `SimsTable` extension: every slot populated in `tbl₁` remains identical in `tbl₂`. -/
def SimsTableExtends {n : ℕ} (tbl₁ tbl₂ : SimsTable n) : Prop :=
  ∀ i j : Fin n, ∀ u : Equiv.Perm (Fin n), tbl₁ i j = some u → tbl₂ i j = some u

/-- If `tbl₂` extends `tbl₁`, every entry of `tbl₁` remains an entry of `tbl₂`. -/
theorem simsTableEntries_subset_of_extends {n : ℕ} {tbl₁ tbl₂ : SimsTable n}
    (h : SimsTableExtends tbl₁ tbl₂) :
    simsTableEntries tbl₁ ⊆ simsTableEntries tbl₂ := by
  intro x hx
  simp only [simsTableEntries, Finset.mem_image, Finset.mem_filter] at hx ⊢
  obtain ⟨⟨i, j⟩, ⟨hp, hsome⟩, rfl⟩ := hx
  cases h1 : tbl₁ i j with
  | none => simp [h1] at hsome
  | some u =>
      have h2 := h i j u h1
      exact ⟨(i, j), ⟨hp, by simp [h2]⟩, by simp [h2]⟩

/-- Insert one permutation `g` into a `SimsTable n` by scanning levels `ks`, returning the updated
table and the number of level steps performed. -/
def simsInsertList {n : ℕ} :
    List (Fin n) → SimsTable n → Equiv.Perm (Fin n) → SimsTable n × ℕ
  | [], tbl, _ => (tbl, 0)
  | k :: ks, tbl, g =>
      if g k = k then
        let res := simsInsertList ks tbl g
        (res.1, res.2 + 1)
      else
        match tbl k (g k) with
        | none =>
            (fun i j => if i = k ∧ j = g k then some g else tbl i j, 1)
        | some h =>
            let res := simsInsertList ks tbl (h⁻¹ * g)
            (res.1, res.2 + 1)

/-- Insert one permutation `g` into a `SimsTable n` from level `0`. -/
def simsInsert {n : ℕ} (tbl : SimsTable n) (g : Equiv.Perm (Fin n)) : SimsTable n × ℕ :=
  simsInsertList (List.finRange n) tbl g

/-- Fold `simsInsert` over a list of generators, tracking total sift steps. -/
def simsFilterRun {n : ℕ} : List (Equiv.Perm (Fin n)) → SimsTable n × ℕ
  | [] => (emptySimsTable n, 0)
  | g :: gs =>
      let prev := simsFilterRun gs
      let ins := simsInsert prev.1 g
      (ins.1, prev.2 + ins.2)

/-- **Sims Filter (`simsFilter`):** Compresses any list of generators `gens` of a permutation group
on `Fin n` to a `Finset` of cardinality `≤ n * (n - 1) / 2` generating the exact same subgroup. -/
noncomputable def simsFilter {n : ℕ} (gens : List (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin n)) :=
  simsTableEntries (simsFilterRun gens).1

/-- Total sift steps executed by `simsFilter gens`. -/
def simsFilterSteps {n : ℕ} (gens : List (Equiv.Perm (Fin n))) : ℕ :=
  (simsFilterRun gens).2

/-- Step-count bound for `simsInsertList`. -/
private theorem simsInsertList_steps_le {n : ℕ} :
    ∀ (ks : List (Fin n)) (tbl : SimsTable n) (g : Equiv.Perm (Fin n)),
      (simsInsertList ks tbl g).2 ≤ ks.length
  | [], _, _ => by simp [simsInsertList]
  | k :: ks, tbl, g => by
      simp only [simsInsertList, List.length_cons]
      split_ifs with hgk
      · have ih := simsInsertList_steps_le ks tbl g
        omega
      · cases tbl k (g k) with
        | none => simp
        | some h =>
            dsimp only
            have ih := simsInsertList_steps_le ks tbl (h⁻¹ * g)
            omega

/-- Correctness invariants of `simsInsertList` on suffixes `(List.finRange n).drop (n - d)`. -/
private theorem simsInsertList_spec {n : ℕ} :
    ∀ d : ℕ, d ≤ n → ∀ (tbl : SimsTable n) (g : Equiv.Perm (Fin n)),
      SimsTableValid tbl →
      (∀ a : Fin n, a.val < n - d → g a = a) →
      let tbl' := (simsInsertList ((List.finRange n).drop (n - d)) tbl g).1
      SimsTableValid tbl' ∧
      SimsTableExtends tbl tbl' ∧
      g ∈ Subgroup.closure (simsTableEntries tbl' : Set (Equiv.Perm (Fin n))) ∧
      Subgroup.closure (simsTableEntries tbl' : Set (Equiv.Perm (Fin n))) ≤
        Subgroup.closure (insert g (simsTableEntries tbl : Set (Equiv.Perm (Fin n))))
  | 0, _, tbl, g, hval, hfix => by
      have hnil : (List.finRange n).drop (n - 0) = [] := by
        simp [List.drop_eq_nil_of_le]
      rw [hnil]
      simp only [simsInsertList]
      have hg1 : g = 1 := Equiv.ext fun a => hfix a (by omega)
      subst hg1
      refine ⟨hval, fun _ _ _ h => h, Subgroup.one_mem _, ?_⟩
      apply Subgroup.closure_mono
      exact Set.subset_insert 1 _
  | d + 1, hd, tbl, g, hval, hfix => by
      have hk_lt : n - (d + 1) < n := by omega
      let k : Fin n := ⟨n - (d + 1), hk_lt⟩
      have hk_succ : k.val + 1 = n - d := by
        show n - (d + 1) + 1 = n - d
        omega
      have hdrop :
          (List.finRange n).drop (n - (d + 1)) = k :: (List.finRange n).drop (n - d) := by
        have hlen : n - (d + 1) < (List.finRange n).length := by simpa using hk_lt
        rw [List.drop_eq_getElem_cons hlen]
        simp [k, hk_succ]
      rw [hdrop]
      simp only [simsInsertList]
      by_cases hgk : g k = k
      · simp only [hgk, ite_true]
        have hfix' : ∀ a : Fin n, a.val < n - d → g a = a := by
          intro a ha
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : a.val < k.val + 1)) with
            hlt | heq
          · exact hfix a hlt
          · have hak : a = k := Fin.ext heq
            rw [hak, hgk]
        exact simsInsertList_spec d (Nat.le_of_succ_le hd) tbl g hval hfix'
      · simp only [hgk, ite_false]
        have hlt_kg : k.val < (g k).val := by
          by_contra hge
          have hle : (g k).val ≤ k.val := Nat.le_of_not_gt hge
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · have hg_fix := hfix (g k) hlt
            exact hgk (g.injective hg_fix.symm).symm
          · exact hgk (Fin.ext heq)
        cases hslot : tbl k (g k) with
        | none =>
            let tbl' : SimsTable n :=
              fun i j => if i = k ∧ j = g k then some g else tbl i j
            have hval' : SimsTableValid tbl' := by
              intro i j u hu
              dsimp only [tbl'] at hu
              split_ifs at hu with hij
              · obtain ⟨rfl, rfl⟩ := hij
                injection hu with hgu
                rw [← hgu]
                exact ⟨hfix, rfl, hlt_kg⟩
              · exact hval i j u hu
            have hext' : SimsTableExtends tbl tbl' := by
              intro i j u hu
              dsimp only [tbl']
              split_ifs with hij
              · obtain ⟨rfl, rfl⟩ := hij
                simp [hslot] at hu
              · exact hu
            have hg_mem' :
                g ∈ Subgroup.closure (simsTableEntries tbl' : Set (Equiv.Perm (Fin n))) := by
              apply Subgroup.subset_closure
              simp only [Finset.mem_coe, simsTableEntries, Finset.mem_image, Finset.mem_filter,
                strictUpperPairs, Finset.mem_univ, true_and]
              refine ⟨(k, g k), ⟨hlt_kg, ?_⟩, ?_⟩
              · simp [tbl']
              · simp [tbl']
            have hsub' :
                Subgroup.closure (simsTableEntries tbl' : Set (Equiv.Perm (Fin n))) ≤
                  Subgroup.closure (insert g (simsTableEntries tbl : Set (Equiv.Perm (Fin n)))) := by
              rw [Subgroup.closure_le]
              intro u hu
              simp only [Finset.mem_coe, simsTableEntries, Finset.mem_image, Finset.mem_filter] at hu
              obtain ⟨⟨i, j⟩, ⟨hp, hsome⟩, rfl⟩ := hu
              by_cases hij : i = k ∧ j = g k
              · have hget : (tbl' i j).getD 1 = g := by
                  simp [tbl', hij.1, hij.2]
                rw [hget]
                exact Subgroup.subset_closure (Set.mem_insert g _)
              · have hsame : tbl' i j = tbl i j := by simp [tbl', hij]
                rw [hsame] at hsome ⊢
                apply Subgroup.subset_closure
                right
                simp only [Finset.mem_coe, simsTableEntries, Finset.mem_image, Finset.mem_filter]
                exact ⟨(i, j), ⟨hp, hsome⟩, rfl⟩
            exact ⟨hval', hext', hg_mem', hsub'⟩
        | some h =>
            have ⟨hh_fix, hh_app, hh_lt⟩ := hval k (g k) h hslot
            have hh_mem_tbl : h ∈ simsTableEntries tbl := by
              simp only [simsTableEntries, Finset.mem_image, Finset.mem_filter, strictUpperPairs,
                Finset.mem_univ, true_and]
              exact ⟨(k, g k), ⟨hh_lt, by simp [hslot]⟩, by simp [hslot]⟩
            have hfix_next : ∀ a : Fin n, a.val < n - d → (h⁻¹ * g) a = a := by
              intro a ha
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : a.val < k.val + 1)) with
                hlt | heq
              · rw [Equiv.Perm.mul_apply, hfix a hlt]
                calc
                  h⁻¹ a = h⁻¹ (h a) := by rw [hh_fix a hlt]
                  _ = a := h.symm_apply_apply a
              · have hak : a = k := Fin.ext heq
                subst hak
                rw [Equiv.Perm.mul_apply, ← hh_app, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            obtain ⟨hval', hext', hrem_mem, hsub'⟩ :=
              simsInsertList_spec d (Nat.le_of_succ_le hd) tbl (h⁻¹ * g) hval hfix_next
            refine ⟨hval', hext', ?_, ?_⟩
            · have hh_mem' :
                  h ∈ Subgroup.closure (simsTableEntries
                    (simsInsertList ((List.finRange n).drop (n - d)) tbl (h⁻¹ * g)).1 :
                    Set (Equiv.Perm (Fin n))) :=
                Subgroup.subset_closure (simsTableEntries_subset_of_extends hext' hh_mem_tbl)
              have hmul := Subgroup.mul_mem _ hh_mem' hrem_mem
              simpa [mul_assoc] using hmul
            · refine le_trans hsub' ?_
              rw [Subgroup.closure_le]
              intro u hu
              rcases Set.mem_insert_iff.mp hu with rfl | hu_tbl
              · exact Subgroup.mul_mem _
                  (Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem g hh_mem_tbl)))
                  (Subgroup.subset_closure (Set.mem_insert g _))
              · exact Subgroup.subset_closure (Set.mem_insert_of_mem g hu_tbl)

/-- Invariant summary for `simsFilterRun`. -/
private theorem simsFilterRun_spec {n : ℕ} (gens : List (Equiv.Perm (Fin n))) :
    SimsTableValid (simsFilterRun gens).1 ∧
    Subgroup.closure (simsTableEntries (simsFilterRun gens).1 : Set (Equiv.Perm (Fin n))) =
      Subgroup.closure {g | g ∈ gens} ∧
    (simsFilterRun gens).2 ≤ gens.length * n := by
  induction gens with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ _ h
        simp [simsFilterRun, emptySimsTable] at h
      · have hemp : simsTableEntries (emptySimsTable n) = ∅ := by
          ext x
          simp [simsTableEntries, emptySimsTable]
        simp [simsFilterRun, hemp]
      · simp [simsFilterRun]
  | cons g gs ih =>
      obtain ⟨hval, hcl, hsteps⟩ := ih
      have hins :=
        simsInsertList_spec n le_rfl (simsFilterRun gs).1 g hval (fun _ hi => by omega)
      rw [Nat.sub_self, List.drop_zero] at hins
      obtain ⟨hval', hext', hg_mem, hsub'⟩ := hins
      have hstep_ins : (simsInsert (simsFilterRun gs).1 g).2 ≤ n := by
        simpa [simsInsert] using simsInsertList_steps_le (List.finRange n) (simsFilterRun gs).1 g
      refine ⟨hval', ?_, ?_⟩
      · apply le_antisymm
        · refine le_trans hsub' ?_
          rw [Subgroup.closure_le]
          intro u hu
          rcases Set.mem_insert_iff.mp hu with rfl | hu_prev
          · exact Subgroup.subset_closure (by simp)
          · have hu_cl : u ∈ Subgroup.closure {x | x ∈ gs} := by
              rw [← hcl]
              exact Subgroup.subset_closure hu_prev
            exact Subgroup.closure_mono (fun x hx => List.mem_cons_of_mem g hx) hu_cl
        · rw [Subgroup.closure_le]
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu_gs
          · exact hg_mem
          · have hu_prev : u ∈ Subgroup.closure
                (simsTableEntries (simsFilterRun gs).1 : Set (Equiv.Perm (Fin n))) := by
              rw [hcl]
              exact Subgroup.subset_closure hu_gs
            exact Subgroup.closure_mono (simsTableEntries_subset_of_extends hext') hu_prev
      · simp only [simsFilterRun, List.length_cons]
        calc
          (simsFilterRun gs).2 + (simsInsert (simsFilterRun gs).1 g).2
              ≤ gs.length * n + n := Nat.add_le_add hsteps hstep_ins
          _ = (gs.length + 1) * n := by ring

/-- **Sims Filter Soundness & Completeness:** `simsFilter gens` generates the exact same subgroup
as `gens`. -/
theorem simsFilter_closure_eq {n : ℕ} (gens : List (Equiv.Perm (Fin n))) :
    Subgroup.closure (simsFilter gens : Set (Equiv.Perm (Fin n))) =
      Subgroup.closure {g | g ∈ gens} :=
  (simsFilterRun_spec gens).2.1

/-- **Sims Filter Size Bound:** `simsFilter gens` always has cardinality at most `n * (n - 1) / 2`. -/
theorem simsFilter_card_le {n : ℕ} (gens : List (Equiv.Perm (Fin n))) :
    (simsFilter gens).card ≤ n * (n - 1) / 2 :=
  simsTableEntries_card_le (simsFilterRun gens).1

/-- **Sims Filter Step Bound:** `simsFilter gens` runs in at most `gens.length * n` sift steps. -/
theorem simsFilterSteps_le {n : ℕ} (gens : List (Equiv.Perm (Fin n))) :
    simsFilterSteps gens ≤ gens.length * n :=
  (simsFilterRun_spec gens).2.2

/-! ## Section 6: Schreier's Lemma and Bounded-Index Tower Closure -/

/-- A right-coset transversal of a subgroup `H ≤ G`: `reps` contains `1` and exactly one
representative `rep g` for each right coset `H · g`. -/
structure RightCosetTransversal {G : Type*} [Group G] (H : Subgroup G) where
  -- Finite set of right-coset representatives.
  reps : Finset G
  -- Canonical right-coset representative map `G → reps`.
  rep : G → G
  -- The identity represents the trivial coset `H · 1 = H`.
  one_mem : (1 : G) ∈ reps
  -- Every `rep g` lies in `reps`.
  rep_mem : ∀ g : G, rep g ∈ reps
  -- `g` and `rep g` lie in the same right coset (`g * (rep g)⁻¹ ∈ H`).
  mul_rep_inv_mem : ∀ g : G, g * (rep g)⁻¹ ∈ H
  -- Elements in the same right coset receive the same representative.
  rep_eq_of_mul_inv_mem : ∀ g₁ g₂ : G, g₁ * g₂⁻¹ ∈ H → rep g₁ = rep g₂
  -- `rep` is the identity on `reps`.
  rep_of_mem_reps : ∀ t ∈ reps, rep t = t

/-- If `h ∈ H`, then `T.rep h = 1`. -/
theorem RightCosetTransversal.rep_eq_one_of_mem {G : Type*} [Group G] {H : Subgroup G}
    (T : RightCosetTransversal H) {h : G} (hh : h ∈ H) :
    T.rep h = 1 := by
  have h1 : h * (1 : G)⁻¹ ∈ H := by simpa using hh
  rw [T.rep_eq_of_mul_inv_mem h 1 h1, T.rep_of_mem_reps 1 T.one_mem]

/-- The cardinality of a right-coset transversal equals the subgroup index `[G : H]`. -/
theorem RightCosetTransversal.card_eq_index {G : Type*} [Group G] {H : Subgroup G}
    (T : RightCosetTransversal H) :
    T.reps.card = H.index := by
  rw [Subgroup.index_eq_card]
  have heq : Nat.card (G ⧸ H) = Nat.card {t : G // t ∈ T.reps} := by
    apply Nat.card_congr
    refine
      { toFun := fun q =>
          Quotient.liftOn' q (fun g => ⟨T.rep g⁻¹, T.rep_mem g⁻¹⟩) (by
            intro a b hab
            apply Subtype.ext
            rw [QuotientGroup.leftRel_apply] at hab
            have hinv : a⁻¹ * (b⁻¹)⁻¹ ∈ H := by simpa using hab
            exact T.rep_eq_of_mul_inv_mem a⁻¹ b⁻¹ hinv)
        invFun := fun t => (t.1⁻¹ : G)
        left_inv := fun q => by
          refine Quotient.inductionOn' q (fun g => ?_)
          change (QuotientGroup.mk ((T.rep g⁻¹)⁻¹) : G ⧸ H) = QuotientGroup.mk g
          rw [QuotientGroup.eq]
          have h := T.mul_rep_inv_mem g⁻¹
          have h' : T.rep g⁻¹ * g ∈ H := by
            simpa [mul_inv_rev] using H.inv_mem h
          simpa [inv_inv] using h'
        right_inv := fun t => by
          apply Subtype.ext
          change T.rep (t.1⁻¹)⁻¹ = t.1
          rw [inv_inv]
          exact T.rep_of_mem_reps t.1 t.2 }
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Every subgroup `H` of a finite group `G` admits a `RightCosetTransversal H`. -/
theorem exists_rightCosetTransversal {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    Nonempty (RightCosetTransversal H) := by
  let repFn : G → G := fun g =>
    if g ∈ H then 1
    else
      Classical.choose (show ∃ t : G, t ∈ (Finset.univ.filter (fun x : G => g * x⁻¹ ∈ H)) from
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, by simp⟩⟩)
  have hrep_same_set : ∀ g₁ g₂ : G, g₁ * g₂⁻¹ ∈ H →
      Finset.univ.filter (fun x : G => g₁ * x⁻¹ ∈ H) =
        Finset.univ.filter (fun x : G => g₂ * x⁻¹ ∈ H) := by
    intro g₁ g₂ h12
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1
      have := H.mul_mem (H.inv_mem h12) h1
      simpa [mul_assoc] using this
    · intro h2
      have := H.mul_mem h12 h2
      simpa [mul_assoc] using this
  have hrep_eq : ∀ g₁ g₂ : G, g₁ * g₂⁻¹ ∈ H → repFn g₁ = repFn g₂ := by
    intro g₁ g₂ h12
    have hmem_iff : g₁ ∈ H ↔ g₂ ∈ H := by
      constructor
      · intro h1
        have := H.mul_mem (H.inv_mem h12) h1
        simpa [mul_assoc] using this
      · intro h2
        have := H.mul_mem h12 h2
        simpa [mul_assoc] using this
    dsimp only [repFn]
    by_cases h1 : g₁ ∈ H
    · have h2 : g₂ ∈ H := hmem_iff.mp h1
      simp [h1, h2]
    · have h2 : g₂ ∉ H := mt hmem_iff.mpr h1
      simp only [h1, ite_false, h2]
      have hset := hrep_same_set g₁ g₂ h12
      congr 1
      · funext x
        have hx := Finset.ext_iff.mp hset x
        simpa using hx
  have hrep_mul : ∀ g : G, g * (repFn g)⁻¹ ∈ H := by
    intro g
    dsimp only [repFn]
    by_cases hg : g ∈ H
    · simp [hg]
    · simp only [hg, ite_false]
      have hspec := Classical.choose_spec
        (show ∃ t : G, t ∈ Finset.univ.filter (fun x : G => g * x⁻¹ ∈ H) from
          ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, by simp⟩⟩)
      exact (Finset.mem_filter.mp hspec).2
  let reps : Finset G := Finset.univ.image repFn
  refine ⟨{
    reps := reps
    rep := repFn
    one_mem := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp [repFn]⟩
    rep_mem := fun g => Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
    mul_rep_inv_mem := hrep_mul
    rep_eq_of_mul_inv_mem := hrep_eq
    rep_of_mem_reps := fun t ht => by
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ht
      exact (hrep_eq g (repFn g) (hrep_mul g)).symm
  }⟩

/-- The finite set of Schreier generators `{t * s * (rep (t * s))⁻¹ | t ∈ T.reps, s ∈ S}`
associated with a right-coset transversal `T` of `H` and a generating set `S` of `G`. -/
noncomputable def schreierGenerators {G : Type*} [Group G] {H : Subgroup G}
    (T : RightCosetTransversal H) (S : Finset G) : Finset G :=
  (T.reps ×ˢ S).image (fun p => p.1 * p.2 * (T.rep (p.1 * p.2))⁻¹)

/-- Every Schreier generator lies in the target subgroup `H`. -/
theorem schreierGenerators_subset {G : Type*} [Group G] {H : Subgroup G}
    (T : RightCosetTransversal H) (S : Finset G) {x : G}
    (hx : x ∈ schreierGenerators T S) :
    x ∈ H := by
  simp only [schreierGenerators, Finset.mem_image, Finset.mem_product] at hx
  obtain ⟨⟨t, s⟩, _, rfl⟩ := hx
  exact T.mul_rep_inv_mem (t * s)

/-- Cardinality bound for Schreier generators: `|Schreier(T, S)| ≤ [G : H] * |S|`. -/
theorem schreier_generators_card_le {G : Type*} [Group G] {H : Subgroup G}
    (T : RightCosetTransversal H) (S : Finset G) :
    (schreierGenerators T S).card ≤ H.index * S.card := by
  calc
    (schreierGenerators T S).card ≤ (T.reps ×ˢ S).card := Finset.card_image_le
    _ = T.reps.card * S.card := Finset.card_product T.reps S
    _ = H.index * S.card := by rw [T.card_eq_index]

/-- **Schreier's Lemma (`schreier_generators_generate_stab`):** If `S` generates `G`, then the
Schreier generators `{t * s * (rep (t * s))⁻¹ | t ∈ T.reps, s ∈ S}` generate `H`. -/
theorem schreier_generators_generate_stab {G : Type*} [Group G] {H : Subgroup G}
    (T : RightCosetTransversal H) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure (schreierGenerators T S : Set G) = H := by
  let K : Subgroup G := Subgroup.closure (schreierGenerators T S : Set G)
  have hKH : K ≤ H := by
    rw [Subgroup.closure_le]
    intro x hx
    exact schreierGenerators_subset T S hx
  apply le_antisymm hKH
  have hreach : ∀ g : G, g * (T.rep g)⁻¹ ∈ K := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set G) := by
      rw [hS]
      trivial
    refine Subgroup.closure_induction
      (p := fun x _ => ∀ t ∈ T.reps, t * x * (T.rep (t * x))⁻¹ ∈ K)
      ?_ ?_ ?_ ?_ hg 1 T.one_mem |> fun h => by simpa using h
    · intro s hs t ht
      apply Subgroup.subset_closure
      simp only [Finset.mem_coe, schreierGenerators, Finset.mem_image, Finset.mem_product]
      exact ⟨(t, s), ⟨ht, hs⟩, rfl⟩
    · intro t ht
      rw [mul_one, T.rep_of_mem_reps t ht, mul_inv_cancel]
      exact K.one_mem
    · intro x y _ _ ihx ihy t ht
      let t₁ := T.rep (t * x)
      have ht₁ : t₁ ∈ T.reps := T.rep_mem (t * x)
      have h1 : t * x * t₁⁻¹ ∈ K := ihx t ht
      have h2 : t₁ * y * (T.rep (t₁ * y))⁻¹ ∈ K := ihy t₁ ht₁
      have hrep_eq : T.rep (t₁ * y) = T.rep (t * (x * y)) := by
        apply T.rep_eq_of_mul_inv_mem
        have htx : (t * x) * t₁⁻¹ ∈ H := T.mul_rep_inv_mem (t * x)
        have hinv : t₁ * (t * x)⁻¹ ∈ H := by
          simpa [mul_inv_rev] using H.inv_mem htx
        have hcalc : (t₁ * y) * (t * (x * y))⁻¹ = t₁ * (t * x)⁻¹ := by group
        rw [hcalc]
        exact hinv
      have hprod := K.mul_mem h1 h2
      have hcalc : (t * x * t₁⁻¹) * (t₁ * y * (T.rep (t₁ * y))⁻¹) =
          t * (x * y) * (T.rep (t * (x * y)))⁻¹ := by
        rw [hrep_eq]
        group
      rwa [hcalc] at hprod
    · intro x _ ihx t ht
      let t' := T.rep (t * x⁻¹)
      have ht' : t' ∈ T.reps := T.rep_mem (t * x⁻¹)
      have htx_rep : T.rep (t' * x) = t := by
        have h1 : (t * x⁻¹) * t'⁻¹ ∈ H := T.mul_rep_inv_mem (t * x⁻¹)
        have h2 : (t' * x) * t⁻¹ ∈ H := by
          have := H.inv_mem h1
          simpa [mul_inv_rev, mul_assoc] using this
        rw [T.rep_eq_of_mul_inv_mem (t' * x) t h2, T.rep_of_mem_reps t ht]
      have hmem : t' * x * (T.rep (t' * x))⁻¹ ∈ K := ihx t' ht'
      rw [htx_rep] at hmem
      have hinv := K.inv_mem hmem
      have hcalc : (t' * x * t⁻¹)⁻¹ = t * x⁻¹ * t'⁻¹ := by group
      rwa [hcalc] at hinv
  intro h hh
  have h1 := hreach h
  rw [T.rep_eq_one_of_mem hh, inv_one, mul_one] at h1
  exact h1

/-- **Polynomial Subgroup-Tower Maintenance (`schreier_simsFilter_poly_bound`):**
Given a subgroup `H ≤ G ≤ Equiv.Perm (Fin n)` of index `[G : H] ≤ M` and a generating set `S` of
`G` with `|S| ≤ n * (n - 1) / 2`, Schreier's lemma followed by `simsFilter` yields a generating set
`S_H` of `H` with `|S_H| ≤ n * (n - 1) / 2` in at most `M * (n * (n - 1) / 2) * n` sift steps. -/
theorem schreier_simsFilter_poly_bound {n M : ℕ}
    {G H : Subgroup (Equiv.Perm (Fin n))} (hHG : H ≤ G)
    {S : Finset (Equiv.Perm (Fin n))}
    (hSG : Subgroup.closure (S : Set (Equiv.Perm (Fin n))) = G)
    (hScard : S.card ≤ n * (n - 1) / 2)
    (hIdx : (H.subgroupOf G).index ≤ M) :
    ∃ gensH : List (Equiv.Perm (Fin n)),
      gensH.length ≤ M * (n * (n - 1) / 2) ∧
      (simsFilter gensH).card ≤ n * (n - 1) / 2 ∧
      simsFilterSteps gensH ≤ M * (n * (n - 1) / 2) * n ∧
      Subgroup.closure (simsFilter gensH : Set (Equiv.Perm (Fin n))) = H := by
  have hSsub : ∀ s ∈ S, s ∈ G := by
    intro s hs
    rw [← hSG]
    exact Subgroup.subset_closure hs
  let S_G : Finset G := S.attach.image (fun s => ⟨s.1, hSsub s.1 s.2⟩)
  have hS_G_card : S_G.card ≤ S.card := by
    calc
      S_G.card ≤ S.attach.card := Finset.card_image_le
      _ = S.card := Finset.card_attach
  have hS_G_top : Subgroup.closure (S_G : Set G) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : (g : Equiv.Perm (Fin n)) ∈ Subgroup.closure (S : Set (Equiv.Perm (Fin n))) := by
      rw [hSG]
      exact g.2
    have hmap : (Subgroup.closure (S_G : Set G)).map G.subtype = G := by
      rw [MonoidHom.map_closure]
      have himg : (G.subtype '' (S_G : Set G)) = (S : Set (Equiv.Perm (Fin n))) := by
        ext x
        simp only [Set.mem_image, Finset.mem_coe, S_G, Finset.mem_image, Finset.mem_attach,
          true_and, Subgroup.coe_subtype]
        constructor
        · rintro ⟨_, ⟨⟨s, hs⟩, rfl⟩, rfl⟩
          exact hs
        · intro hx
          exact ⟨⟨x, hSsub x hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      rw [himg, hSG]
    have hg_in : (g : Equiv.Perm (Fin n)) ∈ (Subgroup.closure (S_G : Set G)).map G.subtype := by
      rw [hmap]
      exact g.2
    obtain ⟨g', hg', hval⟩ := Subgroup.mem_map.mp hg_in
    have : g' = g := Subtype.ext hval
    rwa [← this]
  obtain ⟨T⟩ := exists_rightCosetTransversal (H.subgroupOf G)
  let schG : Finset G := schreierGenerators T S_G
  have hsch_gen : Subgroup.closure (schG : Set G) = H.subgroupOf G :=
    schreier_generators_generate_stab T hS_G_top
  let schP : Finset (Equiv.Perm (Fin n)) := schG.image (fun g : G => (g : Equiv.Perm (Fin n)))
  let gensH : List (Equiv.Perm (Fin n)) := schP.toList
  have hlen : gensH.length ≤ M * (n * (n - 1) / 2) := by
    calc
      gensH.length = schP.card := Finset.length_toList schP
      _ ≤ schG.card := Finset.card_image_le
      _ ≤ (H.subgroupOf G).index * S_G.card := schreier_generators_card_le T S_G
      _ ≤ M * S.card := Nat.mul_le_mul hIdx hS_G_card
      _ ≤ M * (n * (n - 1) / 2) := Nat.mul_le_mul_left M hScard
  refine ⟨gensH, hlen, simsFilter_card_le gensH, ?_, ?_⟩
  · exact le_trans (simsFilterSteps_le gensH) (Nat.mul_le_mul_right n hlen)
  · rw [simsFilter_closure_eq]
    have hset : {g | g ∈ gensH} = (schP : Set (Equiv.Perm (Fin n))) := by
      ext x
      simp [gensH]
    rw [hset]
    have hmap : (Subgroup.closure (schG : Set G)).map G.subtype =
        Subgroup.closure (schP : Set (Equiv.Perm (Fin n))) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext x
      simp [schP]
    rw [← hmap, hsch_gen]
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hx
      exact ⟨⟨x, hHG hx⟩, hx, rfl⟩

end PNP.Luks82PermutationGroupTowerCore
