/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DashD21LatticeSplitClosuresCore

/-!
# Cropped-Cube Exact Ranks, Tseitin Polytopes, `𝔽₂` Lemmas 3–4, & Universal Certificate Trees

This module builds on `PNP.DashD21LatticeSplitClosuresCore` to establish the polytope families,
`𝔽₂` linear-algebraic lemmas, and universal `{0, 1/2}`-certificate-tree framework of Sanjeeb Dash
and Yatharth Dubey, *"On Polytopes with Linear Rank with respect to Generalizations of the Split
Closure"* (`arXiv:2110.04344v2 [math.OC]`, *Discrete Optimization* **51**, 2024,
`doi:10.1016/j.disopt.2023.100821`):

1. **Cropped Cube `P_n`, Theorem 4, Corollary 3, & Exact `1KC` Rank `n` (`Section 1`):**
   - Formalizes the `n`-dimensional cropped cube `croppedCube n` (Definition 7), its rational
     polyhedrality (`2n + 2^n` facets), empty integer hull, and half-integral membership.
   - Proves exact `tLC`-rank `= ⌈n / t⌉` (Theorem 4), exact `tSC`-rank `= ⌈n / t⌉` (Corollary 3),
     and exact `1KC`-rank `= n` (for all `n ≥ 1`, `t ≥ 1`).
2. **Finite Undirected Graphs & `0/1` Tseitin Polytope `P_{TS(G)}` (`Section 2`):**
   - Defines loopless finite undirected graphs `FinGraph`, simple-graph predicate `IsSimple`,
     edge boundaries `edgeBoundary`, rational edge expansion `HasRatEdgeExpansion` (Definition 5),
     and the Tseitin polytope `tseitinPolytope G` (Definition 1).
   - Proves rational polyhedrality with explicit facet count
     `2 |E| + ∑_u (if deg(u) = 0 then 1 else 2^{deg(u) - 1})`, equivalence of `0/1` points with
     odd-parity equations (Definition 4), empty integer hull for odd `|V|`, and the sufficient
     half-integral membership conditions (6) and (7).
3. **Lemma 3 — `𝔽₂` Kernel Involution Averaging (`Section 3`):**
   - Proves that if a nonempty affine solution set `S ⊆ 𝔽₂^n` of `A x = b` attains both `0` and
     `1` on every coordinate, then the rational average of `S` is `(1/2) · 1` (and lifts this to
     partial extensions on `E_U ⊆ E(x)` for blue certificate-tree branching).
4. **Lemma 4 — `𝔽₂` Incidence Surjectivity with Nonempty-Subset Guard (`Section 4`):**
   - Proves edge-subset and whole-graph parity solvability via elementary `𝔽₂` character
     orthogonality under the repaired nonempty-subset guard `∅ ≠ X ⊆ U`, together with the
     negative control showing `e(∅, V) = 0`.
5. **Universal `∀`-Path `{0, 1/2}`-Certificate Trees & Blue-Leaf Deletion (`Section 5`):**
   - Formalizes `HalfIntTree`, universal minimum red-depth `minRedCount`, existential maximum
     red-depth `maxRedCount`, valid trees `IsValidCertTree` (with `1 ≤ |J| ≤ t`), auxiliary
     trees `IsAuxCertTree`, blue-leaf pruning `pruneBlueLeaves`, and soundness
     `certTree_root_mem_iterClosure`.
   - Refutes the paper's existential-path wording (`existential_path_certTree_unsound` on
     `[0, 1] × P_2`) and verifies the exact Figure 1 tree has `minRedCount = 1 < 2 = maxRedCount`.
-/

set_option autoImplicit false

open scoped Matrix BigOperators
open PNP.RationalPolyhedronBitSizeCore
open PNP.DashD21LatticeSplitClosuresCore

namespace PNP.DashD21CroppedCubeAndTseitinCertCore

/-! ## Section 1: Cropped Cube `P_n`, Theorem 4, Corollary 3, & Exact `1KC` Rank `n` -/

/-- **Definition 7 (`n`-dimensional cropped cube `P_n`):** Points `x ∈ [0, 1]^n` satisfying
`∑_{i ∈ J} x_i + ∑_{i ∉ J} (1 - x_i) ≥ 1 / 2` for every subset `J ⊆ Fin n`. -/
def croppedCube (n : ℕ) : Set (Fin n → ℚ) :=
  {x ∈ unitCube n | ∀ J : Finset (Fin n),
    (1 / 2 : ℚ) ≤ (∑ i ∈ J, x i) + (∑ i ∈ Jᶜ, (1 - x i))}

/-- `croppedCube n` is contained in `[0, 1]^n`. -/
theorem croppedCube_subset_unitCube (n : ℕ) : croppedCube n ⊆ unitCube n :=
  fun _ hx => hx.1

/-- `croppedCube n` is a rational polyhedron defined by `2 * n + 2 ^ n` inequalities. -/
theorem croppedCube_isRationalPolyhedron (n : ℕ) : IsRationalPolyhedron (croppedCube n) := by
  classical
  let e : Finset (Fin n) ≃ Fin (Fintype.card (Finset (Fin n))) := Fintype.equivFin (Finset (Fin n))
  let m : ℕ := 2 * n + Fintype.card (Finset (Fin n))
  let A : Matrix (Fin m) (Fin n) ℚ := fun r i =>
    if h1 : r.val < n then
      if i.val = r.val then -1 else 0
    else if h2 : r.val < 2 * n then
      if i.val = r.val - n then 1 else 0
    else
      let J := e.symm ⟨r.val - 2 * n, by omega⟩
      if i ∈ J then -1 else 1
  let b : Fin m → ℚ := fun r =>
    if _h1 : r.val < n then 0
    else if _h2 : r.val < 2 * n then 1
    else
      let J := e.symm ⟨r.val - 2 * n, by omega⟩
      (Jᶜ.card : ℚ) - (1 / 2 : ℚ)
  refine ⟨m, A, b, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Pi.le_def, croppedCube, unitCube]
  constructor
  · rintro ⟨hcube, hcut⟩ r
    change (∑ i : Fin n, A r i * x i) ≤ b r
    by_cases h1 : r.val < n
    · let idx : Fin n := ⟨r.val, h1⟩
      have hsum : ∑ i : Fin n, A r i * x i = -x idx := by
        rw [Finset.sum_eq_single idx]
        · simp [A, h1, idx]
        · intro i _ hi
          have hne : i.val ≠ r.val := fun h => hi (Fin.ext h)
          simp [A, h1, hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))
      rw [hsum]
      simp only [b, h1, ↓reduceDIte]
      linarith [(hcube idx).1]
    · by_cases h2 : r.val < 2 * n
      · let idx : Fin n := ⟨r.val - n, by omega⟩
        have hsum : ∑ i : Fin n, A r i * x i = x idx := by
          rw [Finset.sum_eq_single idx]
          · simp [A, h1, h2, idx]
          · intro i _ hi
            have hne : i.val ≠ r.val - n := fun h => hi (Fin.ext h)
            simp [A, h1, h2, hne]
          · intro h; exact False.elim (h (Finset.mem_univ idx))
        rw [hsum]
        simp only [b, h1, h2, ↓reduceDIte]
        exact (hcube idx).2
      · let J : Finset (Fin n) := e.symm ⟨r.val - 2 * n, by omega⟩
        have hJ := hcut J
        have hsum : ∑ i : Fin n, A r i * x i = (∑ i ∈ Jᶜ, x i) - (∑ i ∈ J, x i) := by
          have hsplit := (Finset.sum_add_sum_compl J (fun i => A r i * x i)).symm
          rw [hsplit]
          have hA1 : ∑ i ∈ J, A r i * x i = -(∑ i ∈ J, x i) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [A, h1, h2, J, hi]
          have hA2 : ∑ i ∈ Jᶜ, A r i * x i = ∑ i ∈ Jᶜ, x i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hni : i ∉ J := Finset.mem_compl.mp hi
            simp [A, h1, h2, J, hni]
          rw [hA1, hA2]
          ring
        have hcompl : ∑ i ∈ Jᶜ, (1 - x i) = (Jᶜ.card : ℚ) - ∑ i ∈ Jᶜ, x i := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum]
        simp only [b, h1, h2, ↓reduceDIte]
        change (∑ i ∈ Jᶜ, x i) - ∑ i ∈ J, x i ≤ (Jᶜ.card : ℚ) - 1 / 2
        linarith
  · intro hle
    refine ⟨fun idx => ⟨?_, ?_⟩, fun J => ?_⟩
    · let r : Fin m := ⟨idx.val, by omega⟩
      have hr : (A *ᵥ x) r ≤ b r := hle r
      have h1 : r.val < n := idx.isLt
      have hsum : (A *ᵥ x) r = -x idx := by
        change ∑ i : Fin n, A r i * x i = -x idx
        rw [Finset.sum_eq_single idx]
        · simp [A, h1, r]
        · intro i _ hi
          have hne : i.val ≠ r.val := fun h => hi (Fin.ext h)
          simp [A, h1, hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))
      rw [hsum] at hr
      simp only [b, h1, ↓reduceDIte] at hr
      linarith
    · let r : Fin m := ⟨n + idx.val, by omega⟩
      have hr : (A *ᵥ x) r ≤ b r := hle r
      have h1 : ¬ r.val < n := by change ¬ (n + idx.val < n); omega
      have h2 : r.val < 2 * n := by change n + idx.val < 2 * n; omega
      have hsub : r.val - n = idx.val := by change (n + idx.val) - n = idx.val; omega
      have hsum : (A *ᵥ x) r = x idx := by
        change ∑ i : Fin n, A r i * x i = x idx
        rw [Finset.sum_eq_single idx]
        · simp [A, h1, h2, hsub]
        · intro i _ hi
          have hne : i.val ≠ r.val - n := fun h => hi (Fin.ext (by omega))
          simp [A, h1, h2, hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))
      rw [hsum] at hr
      simp only [b, h1, h2, ↓reduceDIte] at hr
      exact hr
    · let idx := e J
      let r : Fin m := ⟨2 * n + idx.val, by omega⟩
      have hr : (A *ᵥ x) r ≤ b r := hle r
      have h1 : ¬ r.val < n := by change ¬ (2 * n + idx.val < n); omega
      have h2 : ¬ r.val < 2 * n := by change ¬ (2 * n + idx.val < 2 * n); omega
      have hJeq : e.symm ⟨r.val - 2 * n, by omega⟩ = J := by
        have hfin : (⟨r.val - 2 * n, by omega⟩ : Fin (Fintype.card (Finset (Fin n)))) = idx := by
          apply Fin.ext
          change 2 * n + idx.val - 2 * n = idx.val
          omega
        rw [hfin]
        exact e.symm_apply_apply J
      have hsum : (A *ᵥ x) r = (∑ i ∈ Jᶜ, x i) - (∑ i ∈ J, x i) := by
        change ∑ i : Fin n, A r i * x i = _
        have hsplit := (Finset.sum_add_sum_compl J (fun i => A r i * x i)).symm
        rw [hsplit]
        have hA1 : ∑ i ∈ J, A r i * x i = -(∑ i ∈ J, x i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [A, h1, h2, ↓reduceDIte, hJeq, hi, ↓reduceIte]
          ring
        have hA2 : ∑ i ∈ Jᶜ, A r i * x i = ∑ i ∈ Jᶜ, x i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hni : i ∉ J := Finset.mem_compl.mp hi
          simp only [A, h1, h2, ↓reduceDIte, hJeq, hni, ↓reduceIte, one_mul]
        rw [hA1, hA2]
        ring
      have hb : b r = (Jᶜ.card : ℚ) - (1 / 2 : ℚ) := by
        simp only [b, h1, h2, ↓reduceDIte, hJeq]
      have hcompl : ∑ i ∈ Jᶜ, (1 - x i) = (Jᶜ.card : ℚ) - ∑ i ∈ Jᶜ, x i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum, hb] at hr
      linarith

/-- `croppedCube n` is convex over `ℚ`. -/
theorem croppedCube_convex (n : ℕ) : Convex ℚ (croppedCube n) :=
  isRationalPolyhedron_convex (croppedCube_isRationalPolyhedron n)

/-- The cropped cube has empty integer hull (`(P_n)_I = ∅`) for every `n`. -/
theorem croppedCube_integerHull_empty (n : ℕ) : integerHull (croppedCube n) = ∅ := by
  rw [integerHull_eq_convexHull_boolCube (croppedCube_subset_unitCube n)]
  have hemp : croppedCube n ∩ boolCube n = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxP hxB
    let J : Finset (Fin n) := Finset.univ.filter fun i => x i = 0
    have hcut := hxP.2 J
    have h1 : ∑ i ∈ J, x i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ Jᶜ, (1 - x i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne0 : x i ≠ 0 := by
        intro h0
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
      have hx1 : x i = 1 := (hxB i).resolve_left hne0
      rw [hx1]
      ring
    linarith
  rw [hemp, convexHull_empty]

/-- Any half-integral vector with at least one `1/2` coordinate lies in `croppedCube n`. -/
theorem mem_croppedCube_of_halfIntegral_pos {n : ℕ} {x : Fin n → ℚ}
    (hx : IsHalfIntegral x) (hpos : 1 ≤ (fracSupport x).card) : x ∈ croppedCube n := by
  refine ⟨hx.mem_unitCube, fun J => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (fracSupport x).card)
  have hxi₀ : x i₀ = (1 / 2 : ℚ) := mem_fracSupport.mp hi₀
  have hnonneg1 : ∀ i ∈ J, (0 : ℚ) ≤ x i := fun i _ => (hx.mem_unitCube i).1
  have hnonneg2 : ∀ i ∈ Jᶜ, (0 : ℚ) ≤ 1 - x i := fun i _ =>
    sub_nonneg.mpr (hx.mem_unitCube i).2
  have hs1 : (0 : ℚ) ≤ ∑ i ∈ J, x i := Finset.sum_nonneg hnonneg1
  have hs2 : (0 : ℚ) ≤ ∑ i ∈ Jᶜ, (1 - x i) := Finset.sum_nonneg hnonneg2
  by_cases hmem : i₀ ∈ J
  · have hge : x i₀ ≤ ∑ i ∈ J, x i := Finset.single_le_sum hnonneg1 hmem
    linarith
  · have hge : 1 - x i₀ ≤ ∑ i ∈ Jᶜ, (1 - x i) :=
      Finset.single_le_sum hnonneg2 (Finset.mem_compl.mpr hmem)
    linarith

/-- General cropped-cube lower-bound induction for any `t`-rounding closure operator `C`:
every half-integral point with at least `k * t + 1` fractional coordinates lies in `C^k(P_n)`. -/
theorem mem_iterClosure_croppedCube_of_hasTRounding {n t : ℕ}
    {C : Set (Fin n → ℚ) → Set (Fin n → ℚ)}
    (hround : HasTRounding t C)
    (hprops : ∀ k, iterClosure C k (croppedCube n) ⊆ unitCube n ∧
      Convex ℚ (iterClosure C k (croppedCube n)))
    (k : ℕ) {x : Fin n → ℚ} (hx : IsHalfIntegral x)
    (hcard : k * t + 1 ≤ (fracSupport x).card) :
    x ∈ iterClosure C k (croppedCube n) := by
  induction k generalizing x with
  | zero => exact mem_croppedCube_of_halfIntegral_pos hx (by simpa using hcard)
  | succ k ih =>
      have ht_le : t ≤ (fracSupport x).card := by
        have : (k + 1) * t = k * t + t := by ring
        omega
      refine hround (iterClosure C k (croppedCube n)) (hprops k).1 (hprops k).2 x hx ht_le ?_
      intro J hJ _ hJle
      have hcard_sdiff : k * t + 1 ≤ (fracSupport x \ J).card := by
        rw [Finset.card_sdiff_of_subset hJ]
        have : (k + 1) * t = k * t + t := by ring
        omega
      constructor
      · refine ih (roundDown_isHalfIntegral hx J) ?_
        rw [fracSupport_roundDown]
        exact hcard_sdiff
      · refine ih (roundUp_isHalfIntegral hx J) ?_
        rw [fracSupport_roundUp]
        exact hcard_sdiff

/-- **Theorem 4 (Exact `tLC` Rank of the Cropped Cube):** For all `n ≥ 1` and `t ≥ 1`,
`allHalf n ∈ tLC^{⌈n / t⌉ - 1}(P_n)` and `closureRank (tLatticeClosure t) (croppedCube n) = ⌈n / t⌉`. -/
theorem theorem4_croppedCube_tLatticeRank_eq {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    allHalf n ∈ iterClosure (tLatticeClosure t) (ceilDiv n t - 1) (croppedCube n) ∧
    closureRank (tLatticeClosure t) (croppedCube n) = ceilDiv n t := by
  have hpos : 1 ≤ ceilDiv n t := ceilDiv_pos (by omega) (by omega)
  have hlt : (ceilDiv n t - 1) * t < n :=
    (lt_ceilDiv_iff (by omega)).mp (by omega)
  have hmem : allHalf n ∈ iterClosure (tLatticeClosure t) (ceilDiv n t - 1) (croppedCube n) := by
    refine mem_iterClosure_croppedCube_of_hasTRounding
      (theorem3_tLatticeClosure_hasTRounding ht)
      (fun k =>
        let p := iterClosure_tLatticeClosure_props t (croppedCube_subset_unitCube n)
          (croppedCube_convex n) k
        ⟨p.2.2.1, p.1⟩)
      (ceilDiv n t - 1) (allHalf_isHalfIntegral n) ?_
    rw [fracSupport_allHalf, Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨hmem, ?_⟩
  refine closureRank_eq_of_bounds
    (iterClosure_tLatticeClosure_step t (croppedCube_subset_unitCube n) (croppedCube_convex n))
    hpos
    (theorem2_tLatticeClosure_iter_eq_integerHull ht (croppedCube_subset_unitCube n)
      (croppedCube_convex n))
    hmem ?_
  rw [croppedCube_integerHull_empty]
  exact Set.notMem_empty _

/-- **Corollary 3 (Exact `tSC` Rank of the Cropped Cube):** For all `n ≥ 1` and `t ≥ 1`,
`closureRank (tSplitClosure t) (croppedCube n) = ⌈n / t⌉`. -/
theorem corollary3_croppedCube_tSplitRank_eq {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    closureRank (tSplitClosure t) (croppedCube n) = ceilDiv n t := by
  have hL := (theorem4_croppedCube_tLatticeRank_eq hn ht).2
  have hU := theorem2_rank_le_ceilDiv ht (croppedCube_subset_unitCube n) (croppedCube_convex n)
  omega

/-- Inductive cut invariant for `1KC^k(P_n)`: for `1 ≤ k ≤ n`, every point `x ∈ 1KC^k(P_n)`
satisfies `∑_{i ∈ J} x_i + ∑_{i ∈ S \ J} (1 - x_i) ≥ 1` for every `S` of size `n + 1 - k` and
every `J ⊆ S`. -/
theorem iterClosure_oneKnapsackClosure_croppedCube_ineq {n : ℕ} :
    ∀ k, 1 ≤ k → k ≤ n →
      ∀ x ∈ iterClosure (oneKnapsackClosure (n := n)) k (croppedCube n),
      ∀ (S : Finset (Fin n)), S.card = n + 1 - k → ∀ J ⊆ S,
        (1 : ℚ) ≤ (∑ i ∈ J, x i) + (∑ i ∈ S \ J, (1 - x i)) := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
      -- Helper: if `2 * (∑_{i ∈ J} y_i + ∑_{i ∈ S \ J} (1 - y_i)) ≥ 1` holds on `Q`, then
      -- `∑_{i ∈ J} x_i + ∑_{i ∈ S \ J} (1 - x_i) ≥ 1` holds on `1KC(Q)`.
      have hkc_step : ∀ (Q : Set (Fin n → ℚ)) (S J : Finset (Fin n)), J ⊆ S →
          (∀ y ∈ Q, (1 : ℚ) ≤ 2 * ((∑ i ∈ J, y i) + (∑ i ∈ S \ J, (1 - y i)))) →
          ∀ x ∈ oneKnapsackClosure Q,
            (1 : ℚ) ≤ (∑ i ∈ J, x i) + (∑ i ∈ S \ J, (1 - x i)) := by
        intro Q S J hJS hQ x hx
        let π : Fin n → ℤ := fun i => if i ∈ J then -2 else if i ∈ S then 2 else 0
        let π₀ : ℤ := 2 * ((S \ J).card : ℤ) - 1
        have hdot_eq : ∀ y : Fin n → ℚ,
            intDot π y = 2 * ((S \ J).card : ℚ) -
              2 * ((∑ i ∈ J, y i) + (∑ i ∈ S \ J, (1 - y i))) := by
          intro y
          have hdisj : Disjoint J (S \ J) := Finset.disjoint_sdiff
          have hunion : J ∪ (S \ J) = S := Finset.union_sdiff_of_subset hJS
          have hsum_all : intDot π y =
              (∑ i ∈ J, (π i : ℚ) * y i) + (∑ i ∈ S \ J, (π i : ℚ) * y i) := by
            calc
              intDot π y = ∑ i ∈ S, (π i : ℚ) * y i := by
                unfold intDot
                refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
                intro i _ hiS
                have hniJ : i ∉ J := fun h => hiS (hJS h)
                simp [π, hniJ, hiS]
              _ = ∑ i ∈ J ∪ (S \ J), (π i : ℚ) * y i := by rw [hunion]
              _ = (∑ i ∈ J, (π i : ℚ) * y i) + (∑ i ∈ S \ J, (π i : ℚ) * y i) :=
                  Finset.sum_union hdisj
          have h1 : ∑ i ∈ J, (π i : ℚ) * y i = -2 * ∑ i ∈ J, y i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            simp [π, hi]
          have h2 : ∑ i ∈ S \ J, (π i : ℚ) * y i = 2 * ∑ i ∈ S \ J, y i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
            have hniJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
            simp [π, hniJ, hiS]
          have h3 : ∑ i ∈ S \ J, (1 - y i) = ((S \ J).card : ℚ) - ∑ i ∈ S \ J, y i := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_all, h1, h2, h3]
          ring
        have hvalid : IsValidIntIneq Q π π₀ := by
          intro y hy
          rw [hdot_eq y]
          have hQy := hQ y hy
          simp only [π₀]
          push_cast
          linarith
        -- Now evaluate `x ∈ oneKnapsackClosure Q` at `(π, π₀)`.
        have hx' : x ∈ convexHull ℚ {y ∈ boolCube n | intDot π y ≤ (π₀ : ℚ)} := by
          have h1 := (Set.mem_iInter.mp hx) (fun _ => π)
          have h2 := (Set.mem_iInter.mp h1) (fun _ => π₀)
          have h3 := (Set.mem_iInter.mp h2) (fun _ => hvalid)
          refine convexHull_mono ?_ h3
          rintro y ⟨hyB, hyI⟩
          exact ⟨hyB, hyI 0⟩
        -- On `{0, 1}^n`, `intDot π y ≤ π₀` implies `intDot (π / 2) y ≤ |S \ J| - 1`, i.e., sum `≥ 1`.
        let π' : Fin n → ℤ := fun i => if i ∈ J then -1 else if i ∈ S then 1 else 0
        let π₀' : ℤ := ((S \ J).card : ℤ) - 1
        have hdot2 : ∀ y : Fin n → ℚ, intDot π y = 2 * intDot π' y := by
          intro y
          simp only [intDot, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hiJ : i ∈ J
          · simp [π, π', hiJ]
          · by_cases hiS : i ∈ S
            · simp [π, π', hiJ, hiS]
            · simp [π, π', hiJ, hiS]
        have hsub : {y ∈ boolCube n | intDot π y ≤ (π₀ : ℚ)} ⊆
            {y | intDot π' y ≤ (π₀' : ℚ)} := by
          rintro y ⟨hyB, hyI⟩
          have hyInt : y ∈ unitCube n ∩ integerPoints n := by
            rw [← boolCube_eq_unitCube_inter_integerPoints n]; exact hyB
          rcases isIntVal_intDot_of_mem_integerPoints π' hyInt.2 with ⟨z, hz⟩
          rw [hdot2 y, hz] at hyI
          have hleZ : 2 * z ≤ 2 * ((S \ J).card : ℤ) - 1 := by
            have : ((2 * z : ℤ) : ℚ) ≤ ((2 * ((S \ J).card : ℤ) - 1 : ℤ) : ℚ) := by
              push_cast; simpa [π₀] using hyI
            exact_mod_cast this
          have hzle : z ≤ π₀' := by dsimp only [π₀']; omega
          change intDot π' y ≤ (π₀' : ℚ)
          rw [hz]
          exact_mod_cast hzle
        have hxle : intDot π' x ≤ (π₀' : ℚ) :=
          convexHull_min hsub (convex_intHalfspace π' π₀') hx'
        have hdotx := hdot_eq x
        rw [hdot2 x] at hdotx
        simp only [π₀'] at hxle
        push_cast at hxle
        linarith
      by_cases hk0 : k = 0
      · subst hk0
        intro x hx S hScard J hJS
        have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
        subst hSuniv
        have hcompl : Finset.univ \ J = Jᶜ := by ext i; simp
        rw [hcompl]
        refine hkc_step (croppedCube n) Finset.univ J hJS ?_ x hx
        intro y hy
        rw [hcompl]
        linarith [hy.2 J]
      · have hk1' : 1 ≤ k := by omega
        have hkn' : k ≤ n := by omega
        intro x hx S hScard J hJS
        have hne_compl : Sᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
          omega
        rcases hne_compl with ⟨e, he⟩
        have hneS : e ∉ S := Finset.mem_compl.mp he
        have hneJ : e ∉ J := fun h => hneS (hJS h)
        let S' : Finset (Fin n) := insert e S
        have hS'card : S'.card = n + 1 - k := by
          rw [Finset.card_insert_of_notMem hneS, hScard]
          omega
        refine hkc_step (iterClosure (oneKnapsackClosure (n := n)) k (croppedCube n)) S J hJS
          ?_ x hx
        intro y hy
        have h_in := ih hk1' hkn' y hy S' hS'card (insert e J)
          (Finset.insert_subset_insert e hJS)
        have h_out := ih hk1' hkn' y hy S' hS'card J
          (Finset.Subset.trans hJS (Finset.subset_insert e S))
        have hsdiff1 : S' \ insert e J = S \ J := by
          ext i
          simp only [S', Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hiS, hni⟩
            · exact False.elim (hni (Or.inl rfl))
            · exact ⟨hiS, fun h => hni (Or.inr h)⟩
          · rintro ⟨hiS, hniJ⟩
            refine ⟨Or.inr hiS, ?_⟩
            rintro (rfl | hiJ)
            · exact hneS hiS
            · exact hniJ hiJ
        have hsdiff2 : S' \ J = insert e (S \ J) := by
          ext i
          simp only [S', Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hiS, hniJ⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hiS, hniJ⟩
          · rintro (rfl | ⟨hiS, hniJ⟩)
            · exact ⟨Or.inl rfl, hneJ⟩
            · exact ⟨Or.inr hiS, hniJ⟩
        have hneSJ : e ∉ S \ J := fun h => hneS (Finset.mem_sdiff.mp h).1
        rw [Finset.sum_insert hneJ, hsdiff1] at h_in
        rw [hsdiff2, Finset.sum_insert hneSJ] at h_out
        linarith

/-- For every `n ≥ 1`, `1KC^n(P_n) = ∅ = integerHull (P_n)`. -/
theorem iterClosure_oneKnapsackClosure_croppedCube_eq_integerHull {n : ℕ} (hn : 1 ≤ n) :
    iterClosure (oneKnapsackClosure (n := n)) n (croppedCube n) = integerHull (croppedCube n) := by
  rw [croppedCube_integerHull_empty]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  let e : Fin n := ⟨0, by omega⟩
  have h1 := iterClosure_oneKnapsackClosure_croppedCube_ineq n hn le_rfl x hx {e}
    (by simp) {e} Finset.Subset.rfl
  have h0 := iterClosure_oneKnapsackClosure_croppedCube_ineq n hn le_rfl x hx {e}
    (by simp) ∅ (Finset.empty_subset _)
  simp at h1 h0
  linarith

/-- **Exact `1KC` Rank of the Cropped Cube (Theorem 5 Consequence):** For every `n ≥ 1`,
`closureRank oneKnapsackClosure (croppedCube n) = n`. -/
theorem croppedCube_oneKnapsackRank_eq {n : ℕ} (hn : 1 ≤ n) :
    closureRank (oneKnapsackClosure (n := n)) (croppedCube n) = n := by
  have hmem : allHalf n ∈ iterClosure (oneKnapsackClosure (n := n)) (n - 1) (croppedCube n) := by
    refine mem_iterClosure_croppedCube_of_hasTRounding
      theorem5_oneKnapsackClosure_hasTRounding
      (fun k =>
        let p := iterClosure_tKnapsackClosure_props (t := 1) le_rfl
          (croppedCube_subset_unitCube n) (croppedCube_isRationalPolyhedron n) k
        ⟨p.2.2.1, p.1⟩)
      (n - 1) (allHalf_isHalfIntegral n) ?_
    rw [fracSupport_allHalf, Finset.card_univ, Fintype.card_fin]
    omega
  refine closureRank_eq_of_bounds
    (fun k => (iterClosure_tKnapsackClosure_props (t := 1) le_rfl
      (croppedCube_subset_unitCube n) (croppedCube_isRationalPolyhedron n) k).2.2.2.2)
    hn
    (iterClosure_oneKnapsackClosure_croppedCube_eq_integerHull hn)
    hmem ?_
  rw [croppedCube_integerHull_empty]
  exact Set.notMem_empty _

/-! ## Section 2: Finite Undirected Graphs & `0/1` Tseitin Polytope `P_{TS(G)}` -/

/-- A finite undirected loopless graph `G = (V, E)` over vertex set `Fin numV` and edge set
`Fin numE`. -/
structure FinGraph where
  -- Number of vertices `|V|`.
  numV : ℕ
  -- Number of edges `|E|`.
  numE : ℕ
  -- Endpoints of each edge `e : Fin numE`.
  endpoints : Fin numE → Fin numV × Fin numV
  -- Looplessness: every edge connects two distinct vertices.
  no_loop : ∀ e : Fin numE, (endpoints e).1 ≠ (endpoints e).2

/-- Predicate stating that edge `e` is incident to vertex `v` in `G`. -/
abbrev FinGraph.incident (G : FinGraph) (v : Fin G.numV) (e : Fin G.numE) : Prop :=
  (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v

/-- The set of edges incident to vertex `v` in `G`. -/
def FinGraph.incEdges (G : FinGraph) (v : Fin G.numV) : Finset (Fin G.numE) :=
  Finset.univ.filter fun e => G.incident v e

/-- Membership characterization for `FinGraph.incEdges`. -/
@[simp]
theorem FinGraph.mem_incEdges (G : FinGraph) (v : Fin G.numV) (e : Fin G.numE) :
    e ∈ G.incEdges v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  simp [FinGraph.incEdges, FinGraph.incident]

/-- Degree of vertex `v` in `G`. -/
def FinGraph.degree (G : FinGraph) (v : Fin G.numV) : ℕ :=
  (G.incEdges v).card

/-- `G` has maximum degree at most `d`. -/
def FinGraph.IsBoundedDeg (G : FinGraph) (d : ℕ) : Prop :=
  ∀ v : Fin G.numV, G.degree v ≤ d

/-- `G` is `d`-regular: every vertex has degree exactly `d`. -/
def FinGraph.IsRegular (G : FinGraph) (d : ℕ) : Prop :=
  ∀ v : Fin G.numV, G.degree v = d

/-- `G` is simple: distinct edges have distinct unordered endpoint pairs. -/
def FinGraph.IsSimple (G : FinGraph) : Prop :=
  ∀ e₁ e₂ : Fin G.numE,
    ({(G.endpoints e₁).1, (G.endpoints e₁).2} : Finset (Fin G.numV)) =
      {(G.endpoints e₂).1, (G.endpoints e₂).2} → e₁ = e₂

/-- **Handshaking Lemma:** `∑ v, G.degree v = 2 * G.numE`. -/
theorem FinGraph.sum_degrees_eq_two_mul_numE (G : FinGraph) :
    ∑ v : Fin G.numV, G.degree v = 2 * G.numE := by
  have h1 :
      ∑ v : Fin G.numV, G.degree v =
        ∑ v : Fin G.numV, ∑ e : Fin G.numE, if G.incident v e then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [FinGraph.degree, FinGraph.incEdges, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ e : Fin G.numE,
      (∑ v : Fin G.numV, if G.incident v e then (1 : ℕ) else 0) = 2 := by
    intro e
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun v : Fin G.numV => G.incident v e) =
        {(G.endpoints e).1, (G.endpoints e).2} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinGraph.incident,
        Finset.mem_insert, Finset.mem_singleton, eq_comm]
    rw [hset, Finset.card_pair (G.no_loop e)]
  simp [h2, mul_comm]

/-- A graph of maximum degree at most `d` satisfies `2 * |E| ≤ d * |V|`. -/
theorem FinGraph.two_mul_numE_le_of_isBoundedDeg {G : FinGraph} {d : ℕ} (h : G.IsBoundedDeg d) :
    2 * G.numE ≤ d * G.numV := by
  rw [← G.sum_degrees_eq_two_mul_numE]
  calc
    ∑ v : Fin G.numV, G.degree v ≤ ∑ _v : Fin G.numV, d :=
      Finset.sum_le_sum fun v _ => h v
    _ = d * G.numV := by simp [mul_comm]

/-- A `d`-regular graph satisfies `2 * |E| = d * |V|`. -/
theorem FinGraph.two_mul_numE_eq_of_isRegular {G : FinGraph} {d : ℕ} (h : G.IsRegular d) :
    2 * G.numE = d * G.numV := by
  rw [← G.sum_degrees_eq_two_mul_numE]
  have hsum : ∑ v : Fin G.numV, G.degree v = ∑ _v : Fin G.numV, d :=
    Finset.sum_congr rfl fun v _ => h v
  rw [hsum]
  simp [mul_comm]

/-- Edge boundary `∂(U)` of a vertex subset `U ⊆ V`: edges with exactly one endpoint in `U`. -/
def FinGraph.edgeBoundary (G : FinGraph) (U : Finset (Fin G.numV)) : Finset (Fin G.numE) :=
  Finset.univ.filter fun e =>
    ((G.endpoints e).1 ∈ U ∧ (G.endpoints e).2 ∉ U) ∨
      ((G.endpoints e).1 ∉ U ∧ (G.endpoints e).2 ∈ U)

/-- Membership characterization for `FinGraph.edgeBoundary`. -/
@[simp]
theorem FinGraph.mem_edgeBoundary (G : FinGraph) (U : Finset (Fin G.numV)) (e : Fin G.numE) :
    e ∈ G.edgeBoundary U ↔
      ((G.endpoints e).1 ∈ U ∧ (G.endpoints e).2 ∉ U) ∨
        ((G.endpoints e).1 ∉ U ∧ (G.endpoints e).2 ∈ U) := by
  simp [FinGraph.edgeBoundary]

/-- Edge boundary of the empty vertex set is empty. -/
@[simp]
theorem FinGraph.edgeBoundary_empty (G : FinGraph) : G.edgeBoundary ∅ = ∅ := by
  ext e; simp

/-- Edge boundary of a singleton `{v}` equals `incEdges v`. -/
theorem FinGraph.edgeBoundary_singleton (G : FinGraph) (v : Fin G.numV) :
    G.edgeBoundary {v} = G.incEdges v := by
  ext e
  simp only [FinGraph.mem_edgeBoundary, Finset.mem_singleton, FinGraph.mem_incEdges]
  have hne := G.no_loop e
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · left; exact ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
    · right; exact ⟨fun h1 => hne (h1.trans h2.symm), h2⟩

/-- Complement symmetry of `FinGraph.edgeBoundary`: `∂(Uᶜ) = ∂(U)`. -/
theorem FinGraph.edgeBoundary_compl (G : FinGraph) (U : Finset (Fin G.numV)) :
    G.edgeBoundary Uᶜ = G.edgeBoundary U := by
  ext e
  simp only [FinGraph.mem_edgeBoundary, Finset.mem_compl]
  tauto

/-- **Definition 5 (Rational Edge Expansion):** `G` has edge expansion at least `c : ℚ` if
`e_G(S, V \ S) ≥ c * |S|` for every vertex subset `S` with `|S| ≤ |V| / 2`. -/
def HasRatEdgeExpansion (G : FinGraph) (c : ℚ) : Prop :=
  ∀ S : Finset (Fin G.numV), 2 * S.card ≤ G.numV →
    c * (S.card : ℚ) ≤ ((G.edgeBoundary S).card : ℚ)

/-- **Definition 1 (Tseitin Polytope `P_{TS(G)}`):** Points `x ∈ [0, 1]^E` satisfying
`∑_{e ∈ δ(u) \ F} x_e + ∑_{e ∈ F} (1 - x_e) ≥ 1` for every vertex `u` and every even-sized
subset `F ⊆ δ(u)`. -/
def tseitinPolytope (G : FinGraph) : Set (Fin G.numE → ℚ) :=
  {x ∈ unitCube G.numE | ∀ (u : Fin G.numV) (F : Finset (Fin G.numE)),
    F ⊆ G.incEdges u → Even F.card →
      (1 : ℚ) ≤ (∑ e ∈ G.incEdges u \ F, x e) + (∑ e ∈ F, (1 - x e))}

/-- `tseitinPolytope G` is contained in `[0, 1]^E`. -/
theorem tseitinPolytope_subset_unitCube (G : FinGraph) :
    tseitinPolytope G ⊆ unitCube G.numE :=
  fun _ hx => hx.1

/-- Number of even-cardinality subsets of a finite set `I`: `1` if `I = ∅` and `2^{|I| - 1}`
otherwise. -/
theorem card_powerset_even {α : Type*} [DecidableEq α] (I : Finset α) :
    (I.powerset.filter fun F => Even F.card).card =
      if I.card = 0 then 1 else 2 ^ (I.card - 1) := by
  classical
  by_cases h0 : I.card = 0
  · have hI : I = ∅ := Finset.card_eq_zero.mp h0
    subst hI
    have hfilt : (({∅} : Finset (Finset α)).filter fun F => Even F.card) = {∅} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro h; exact h.1
      · intro h; subst h; exact ⟨rfl, by simp⟩
    simp [hfilt]
  · simp only [h0, ↓reduceIte]
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    let E := I.powerset.filter fun F => Even F.card
    let O := I.powerset.filter fun F => ¬ Even F.card
    let toggle : Finset α → Finset α := fun F => if e₀ ∈ F then F.erase e₀ else insert e₀ F
    have hcard_EO : E.card = O.card := by
      refine Finset.card_bij (fun F _ => toggle F) ?_ ?_ ?_
      · intro F hF
        have hFI : F ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
        have hFe : Even F.card := (Finset.mem_filter.mp hF).2
        rw [Finset.mem_filter, Finset.mem_powerset]
        unfold toggle
        split_ifs with h
        · refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hFI, ?_⟩
          have hc : (F.erase e₀).card = F.card - 1 := Finset.card_erase_of_mem h
          have hpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨e₀, h⟩
          rcases hFe with ⟨k, hk⟩
          intro ⟨m, hm⟩
          omega
        · refine ⟨Finset.insert_subset he₀ hFI, ?_⟩
          rw [Finset.card_insert_of_notMem h]
          rcases hFe with ⟨k, hk⟩
          intro ⟨m, hm⟩
          omega
      · intro F₁ _ F₂ _ h
        ext a
        by_cases ha : a = e₀
        · rw [ha]
          have hmem : e₀ ∈ toggle F₁ ↔ e₀ ∈ toggle F₂ := by rw [h]
          unfold toggle at hmem
          by_cases h1 : e₀ ∈ F₁ <;> by_cases h2 : e₀ ∈ F₂ <;> simp_all
        · have hmem : a ∈ toggle F₁ ↔ a ∈ toggle F₂ := by rw [h]
          unfold toggle at hmem
          by_cases h1 : e₀ ∈ F₁ <;> by_cases h2 : e₀ ∈ F₂ <;> simp_all
      · intro F hF
        have hFI : F ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
        have hFo : ¬ Even F.card := (Finset.mem_filter.mp hF).2
        refine ⟨toggle F, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          unfold toggle
          split_ifs with h
          · refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hFI, ?_⟩
            have hc : (F.erase e₀).card = F.card - 1 := Finset.card_erase_of_mem h
            have hpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨e₀, h⟩
            rw [Nat.not_even_iff_odd] at hFo
            rcases hFo with ⟨k, hk⟩
            exact ⟨k, by omega⟩
          · refine ⟨Finset.insert_subset he₀ hFI, ?_⟩
            rw [Finset.card_insert_of_notMem h]
            rw [Nat.not_even_iff_odd] at hFo
            rcases hFo with ⟨k, hk⟩
            exact ⟨k + 1, by omega⟩
        · ext a
          unfold toggle
          by_cases h : e₀ ∈ F
          · simp only [h, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
              Finset.mem_insert]
            by_cases ha : a = e₀ <;> simp [ha, h]
          · simp only [h, ↓reduceIte, Finset.mem_insert, true_or, Finset.mem_erase]
            by_cases ha : a = e₀ <;> simp [ha, h]
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro F h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : E ∪ O = I.powerset := by
      ext F
      simp only [E, O, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsum : E.card + O.card = 2 ^ I.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
    have hpow : 2 * 2 ^ (I.card - 1) = 2 ^ I.card := by
      have hs : I.card = (I.card - 1) + 1 := by omega
      conv_rhs => rw [hs, pow_succ, mul_comm]
    change E.card = 2 ^ (I.card - 1)
    omega

/-- Explicit facet budget of `tseitinPolytope G`:
`2 * |E| + ∑_u (if deg(u) = 0 then 1 else 2^{deg(u) - 1})`. -/
def tseitinFacetCount (G : FinGraph) : ℕ :=
  2 * G.numE + ∑ u : Fin G.numV, if G.degree u = 0 then 1 else 2 ^ (G.degree u - 1)

/-- If `G` has maximum degree at most `Δ` (`Δ ≥ 1`), then `tseitinFacetCount G ≤ 2|E| + |V| 2^{Δ-1}`. -/
theorem tseitinFacetCount_le_of_isBoundedDeg {G : FinGraph} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : G.IsBoundedDeg Δ) :
    tseitinFacetCount G ≤ 2 * G.numE + G.numV * 2 ^ (Δ - 1) := by
  unfold tseitinFacetCount
  have hsum : (∑ u : Fin G.numV, if G.degree u = 0 then 1 else 2 ^ (G.degree u - 1)) ≤
      G.numV * 2 ^ (Δ - 1) := by
    calc
      (∑ u : Fin G.numV, if G.degree u = 0 then 1 else 2 ^ (G.degree u - 1))
          ≤ ∑ _u : Fin G.numV, 2 ^ (Δ - 1) := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs with h0
            · exact Nat.one_le_pow _ _ (by omega)
            · exact Nat.pow_le_pow_right (by omega) (by have := hdeg u; omega)
      _ = G.numV * 2 ^ (Δ - 1) := by simp
  omega

/-- `tseitinPolytope G` is a rational polyhedron defined by exactly `tseitinFacetCount G`
rational inequalities. -/
theorem tseitinPolytope_has_explicit_facets (G : FinGraph) :
    ∃ (A : Matrix (Fin (tseitinFacetCount G)) (Fin G.numE) ℚ)
      (b : Fin (tseitinFacetCount G) → ℚ),
      tseitinPolytope G = {x | A *ᵥ x ≤ b} := by
  classical
  let evenSets : Fin G.numV → Finset (Finset (Fin G.numE)) :=
    fun u => (G.incEdges u).powerset.filter fun F => Even F.card
  let pairs : Finset (Σ u : Fin G.numV, Finset (Fin G.numE)) :=
    Finset.univ.sigma evenSets
  have hpairs_card : pairs.card =
      ∑ u : Fin G.numV, if G.degree u = 0 then 1 else 2 ^ (G.degree u - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact card_powerset_even (G.incEdges u)
  let eqv : {p : Σ u : Fin G.numV, Finset (Fin G.numE) // p ∈ pairs} ≃ Fin pairs.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe pairs)
  let m : ℕ := tseitinFacetCount G
  have hm : m = 2 * G.numE + pairs.card := by
    dsimp only [m, tseitinFacetCount]
    omega
  let A : Matrix (Fin m) (Fin G.numE) ℚ := fun r e =>
    if h1 : r.val < G.numE then
      if e.val = r.val then -1 else 0
    else if h2 : r.val < 2 * G.numE then
      if e.val = r.val - G.numE then 1 else 0
    else
      let p := (eqv.symm ⟨r.val - 2 * G.numE, by omega⟩).1
      let u := p.1
      let F := p.2
      if e ∈ G.incEdges u then (if e ∈ F then 1 else -1) else 0
  let b : Fin m → ℚ := fun r =>
    if _h1 : r.val < G.numE then 0
    else if _h2 : r.val < 2 * G.numE then 1
    else
      let p := (eqv.symm ⟨r.val - 2 * G.numE, by omega⟩).1
      (p.2.card : ℚ) - 1
  refine ⟨A, b, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Pi.le_def, tseitinPolytope, unitCube]
  constructor
  · rintro ⟨hcube, hts⟩ r
    change (∑ e : Fin G.numE, A r e * x e) ≤ b r
    by_cases h1 : r.val < G.numE
    · let idx : Fin G.numE := ⟨r.val, h1⟩
      have hsum : ∑ e : Fin G.numE, A r e * x e = -x idx := by
        rw [Finset.sum_eq_single idx]
        · simp [A, h1, idx]
        · intro e _ he
          have hne : e.val ≠ r.val := fun h => he (Fin.ext h)
          simp [A, h1, hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))
      rw [hsum]
      simp only [b, h1, ↓reduceDIte]
      linarith [(hcube idx).1]
    · by_cases h2 : r.val < 2 * G.numE
      · let idx : Fin G.numE := ⟨r.val - G.numE, by omega⟩
        have hsum : ∑ e : Fin G.numE, A r e * x e = x idx := by
          rw [Finset.sum_eq_single idx]
          · simp [A, h1, h2, idx]
          · intro e _ he
            have hne : e.val ≠ r.val - G.numE := fun h => he (Fin.ext h)
            simp [A, h1, h2, hne]
          · intro h; exact False.elim (h (Finset.mem_univ idx))
        rw [hsum]
        simp only [b, h1, h2, ↓reduceDIte]
        exact (hcube idx).2
      · let pSub := eqv.symm ⟨r.val - 2 * G.numE, by omega⟩
        let u := pSub.1.1
        let F := pSub.1.2
        have hpMem : pSub.1 ∈ pairs := pSub.2
        have hFE : F ∈ evenSets u := (Finset.mem_sigma.mp hpMem).2
        have hFsub : F ⊆ G.incEdges u := Finset.mem_powerset.mp (Finset.mem_filter.mp hFE).1
        have hFeven : Even F.card := (Finset.mem_filter.mp hFE).2
        have hineq := hts u F hFsub hFeven
        have hdisj : Disjoint (G.incEdges u \ F) F := Finset.sdiff_disjoint
        have hunion : (G.incEdges u \ F) ∪ F = G.incEdges u := Finset.sdiff_union_of_subset hFsub
        have hsum : ∑ e : Fin G.numE, A r e * x e =
            (∑ e ∈ F, x e) - (∑ e ∈ G.incEdges u \ F, x e) := by
          have hA1 : ∑ e ∈ G.incEdges u \ F, A r e * x e = -(∑ e ∈ G.incEdges u \ F, x e) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e he => ?_
            have heI : e ∈ G.incEdges u := (Finset.mem_sdiff.mp he).1
            have hneF : e ∉ F := (Finset.mem_sdiff.mp he).2
            simp only [A, h1, h2, ↓reduceDIte, pSub, u, F, heI, ↓reduceIte, hneF]
            ring
          have hA2 : ∑ e ∈ F, A r e * x e = ∑ e ∈ F, x e := by
            refine Finset.sum_congr rfl fun e he => ?_
            have heI : e ∈ G.incEdges u := hFsub he
            simp only [A, h1, h2, ↓reduceDIte, pSub, u, F, heI, ↓reduceIte, he, one_mul]
          calc
            ∑ e : Fin G.numE, A r e * x e = ∑ e ∈ G.incEdges u, A r e * x e := by
              refine (Finset.sum_subset (Finset.subset_univ (G.incEdges u)) ?_).symm
              intro e _ hneI
              simp only [A, h1, h2, ↓reduceDIte, pSub, u, hneI, ↓reduceIte, zero_mul]
            _ = ∑ e ∈ (G.incEdges u \ F) ∪ F, A r e * x e := by rw [hunion]
            _ = (∑ e ∈ G.incEdges u \ F, A r e * x e) + ∑ e ∈ F, A r e * x e :=
                Finset.sum_union hdisj
            _ = (∑ e ∈ F, x e) - ∑ e ∈ G.incEdges u \ F, x e := by rw [hA1, hA2]; ring
        have hFsum : ∑ e ∈ F, (1 - x e) = (F.card : ℚ) - ∑ e ∈ F, x e := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum]
        simp only [b, h1, h2, ↓reduceDIte]
        change (∑ e ∈ F, x e) - ∑ e ∈ G.incEdges u \ F, x e ≤ (F.card : ℚ) - 1
        linarith
  · intro hle
    refine ⟨fun idx => ⟨?_, ?_⟩, fun u F hFsub hFeven => ?_⟩
    · let r : Fin m := ⟨idx.val, by omega⟩
      have hr : (A *ᵥ x) r ≤ b r := hle r
      have h1 : r.val < G.numE := idx.isLt
      have hsum : (A *ᵥ x) r = -x idx := by
        change ∑ e : Fin G.numE, A r e * x e = -x idx
        rw [Finset.sum_eq_single idx]
        · simp [A, h1, r]
        · intro e _ he
          have hne : e.val ≠ r.val := fun h => he (Fin.ext h)
          simp [A, h1, hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))
      rw [hsum] at hr
      simp only [b, h1, ↓reduceDIte] at hr
      linarith
    · let r : Fin m := ⟨G.numE + idx.val, by omega⟩
      have hr : (A *ᵥ x) r ≤ b r := hle r
      have h1 : ¬ r.val < G.numE := by change ¬ (G.numE + idx.val < G.numE); omega
      have h2 : r.val < 2 * G.numE := by change G.numE + idx.val < 2 * G.numE; omega
      have hsub : r.val - G.numE = idx.val := by
        change (G.numE + idx.val) - G.numE = idx.val; omega
      have hsum : (A *ᵥ x) r = x idx := by
        change ∑ e : Fin G.numE, A r e * x e = x idx
        rw [Finset.sum_eq_single idx]
        · simp [A, h1, h2, hsub]
        · intro e _ he
          have hne : e.val ≠ r.val - G.numE := fun h => he (Fin.ext (by omega))
          simp [A, h1, h2, hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))
      rw [hsum] at hr
      simp only [b, h1, h2, ↓reduceDIte] at hr
      exact hr
    · have hpMem : (⟨u, F⟩ : Σ v : Fin G.numV, Finset (Fin G.numE)) ∈ pairs :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ u,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFsub, hFeven⟩⟩
      let idx : Fin pairs.card := eqv ⟨⟨u, F⟩, hpMem⟩
      let r : Fin m := ⟨2 * G.numE + idx.val, by omega⟩
      have hr : (A *ᵥ x) r ≤ b r := hle r
      have h1 : ¬ r.val < G.numE := by change ¬ (2 * G.numE + idx.val < G.numE); omega
      have h2 : ¬ r.val < 2 * G.numE := by change ¬ (2 * G.numE + idx.val < 2 * G.numE); omega
      have hpeq : (eqv.symm ⟨r.val - 2 * G.numE, by omega⟩).1 = ⟨u, F⟩ := by
        have hfin : (⟨r.val - 2 * G.numE, by omega⟩ : Fin pairs.card) = idx := by
          apply Fin.ext
          change 2 * G.numE + idx.val - 2 * G.numE = idx.val
          omega
        rw [hfin]
        exact congrArg Subtype.val (eqv.symm_apply_apply ⟨⟨u, F⟩, hpMem⟩)
      have hdisj : Disjoint (G.incEdges u \ F) F := Finset.sdiff_disjoint
      have hunion : (G.incEdges u \ F) ∪ F = G.incEdges u := Finset.sdiff_union_of_subset hFsub
      have hsum : (A *ᵥ x) r = (∑ e ∈ F, x e) - (∑ e ∈ G.incEdges u \ F, x e) := by
        have hA1 : ∑ e ∈ G.incEdges u \ F, A r e * x e = -(∑ e ∈ G.incEdges u \ F, x e) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e he => ?_
          have heI : e ∈ G.incEdges u := (Finset.mem_sdiff.mp he).1
          have hneF : e ∉ F := (Finset.mem_sdiff.mp he).2
          simp only [A, h1, h2, ↓reduceDIte, hpeq, heI, ↓reduceIte, hneF]
          ring
        have hA2 : ∑ e ∈ F, A r e * x e = ∑ e ∈ F, x e := by
          refine Finset.sum_congr rfl fun e he => ?_
          have heI : e ∈ G.incEdges u := hFsub he
          simp only [A, h1, h2, ↓reduceDIte, hpeq, heI, ↓reduceIte, he, one_mul]
        calc
          (A *ᵥ x) r = ∑ e : Fin G.numE, A r e * x e := rfl
          _ = ∑ e ∈ G.incEdges u, A r e * x e := by
            refine (Finset.sum_subset (Finset.subset_univ (G.incEdges u)) ?_).symm
            intro e _ hneI
            simp only [A, h1, h2, ↓reduceDIte, hpeq, hneI, ↓reduceIte, zero_mul]
          _ = ∑ e ∈ (G.incEdges u \ F) ∪ F, A r e * x e := by rw [hunion]
          _ = (∑ e ∈ G.incEdges u \ F, A r e * x e) + ∑ e ∈ F, A r e * x e :=
              Finset.sum_union hdisj
          _ = (∑ e ∈ F, x e) - ∑ e ∈ G.incEdges u \ F, x e := by rw [hA1, hA2]; ring
      have hb : b r = (F.card : ℚ) - 1 := by
        simp only [b, h1, h2, ↓reduceDIte, hpeq]
      have hFsum : ∑ e ∈ F, (1 - x e) = (F.card : ℚ) - ∑ e ∈ F, x e := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum, hb] at hr
      linarith

/-- `tseitinPolytope G` is a rational polyhedron. -/
theorem tseitinPolytope_isRationalPolyhedron (G : FinGraph) :
    IsRationalPolyhedron (tseitinPolytope G) := by
  obtain ⟨A, b, heq⟩ := tseitinPolytope_has_explicit_facets G
  exact ⟨tseitinFacetCount G, A, b, heq⟩

/-- `tseitinPolytope G` is convex over `ℚ`. -/
theorem tseitinPolytope_convex (G : FinGraph) : Convex ℚ (tseitinPolytope G) :=
  isRationalPolyhedron_convex (tseitinPolytope_isRationalPolyhedron G)

/-- **Definition 4 Equivalence:** A Boolean vector `x ∈ {0, 1}^E` lies in `P_{TS(G)}` iff every
vertex `u` has an odd number of incident `1`-edges. -/
theorem mem_tseitinPolytope_boolCube_iff (G : FinGraph) {x : Fin G.numE → ℚ}
    (hx : x ∈ boolCube G.numE) :
    x ∈ tseitinPolytope G ↔
      ∀ u : Fin G.numV, Odd ((G.incEdges u).filter fun e => x e = 1).card := by
  classical
  constructor
  · intro hxP u
    let F : Finset (Fin G.numE) := (G.incEdges u).filter fun e => x e = 1
    by_contra hnotOdd
    have hEven : Even F.card := by
      rw [← Nat.not_odd_iff_even]
      exact hnotOdd
    have hineq := hxP.2 u F (Finset.filter_subset _ _) hEven
    have h1 : ∑ e ∈ G.incEdges u \ F, x e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have heI : e ∈ G.incEdges u := (Finset.mem_sdiff.mp he).1
      have hneF : e ∉ F := (Finset.mem_sdiff.mp he).2
      have hne1 : x e ≠ 1 := fun h => hneF (Finset.mem_filter.mpr ⟨heI, h⟩)
      exact (hx e).resolve_right hne1
    have h2 : ∑ e ∈ F, (1 - x e) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
      ring
    linarith
  · intro hodd
    refine ⟨boolCube_subset_unitCube G.numE hx, fun u F hFsub hFeven => ?_⟩
    let O : Finset (Fin G.numE) := (G.incEdges u).filter fun e => x e = 1
    have hne : O ≠ F := by
      intro heq
      have h1 : Odd F.card := heq ▸ hodd u
      rcases h1 with ⟨k, hk⟩
      rcases hFeven with ⟨m, hm⟩
      omega
    have hnonneg1 : ∀ e ∈ G.incEdges u \ F, (0 : ℚ) ≤ x e := fun e _ =>
      (boolCube_subset_unitCube G.numE hx e).1
    have hnonneg2 : ∀ e ∈ F, (0 : ℚ) ≤ 1 - x e := fun e _ =>
      sub_nonneg.mpr (boolCube_subset_unitCube G.numE hx e).2
    have hs1 : (0 : ℚ) ≤ ∑ e ∈ G.incEdges u \ F, x e := Finset.sum_nonneg hnonneg1
    have hs2 : (0 : ℚ) ≤ ∑ e ∈ F, (1 - x e) := Finset.sum_nonneg hnonneg2
    by_cases hsub : O ⊆ F
    · have hex : ∃ e ∈ F, e ∉ O := by
        by_contra hnone
        push Not at hnone
        exact hne (Finset.Subset.antisymm hsub hnone)
      rcases hex with ⟨e, heF, hneO⟩
      have hne1 : x e ≠ 1 := fun h => hneO (Finset.mem_filter.mpr ⟨hFsub heF, h⟩)
      have hx0 : x e = 0 := (hx e).resolve_right hne1
      have hge : 1 - x e ≤ ∑ e' ∈ F, (1 - x e') := Finset.single_le_sum hnonneg2 heF
      linarith
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨e, heO, hneF⟩
      have heI : e ∈ G.incEdges u := (Finset.mem_filter.mp heO).1
      have hx1 : x e = 1 := (Finset.mem_filter.mp heO).2
      have hge : x e ≤ ∑ e' ∈ G.incEdges u \ F, x e' :=
        Finset.single_le_sum hnonneg1 (Finset.mem_sdiff.mpr ⟨heI, hneF⟩)
      linarith

/-- **Odd-`|V|` Integer Infeasibility:** Whenever `G` has an odd number of vertices, the integer
hull of `tseitinPolytope G` is empty (`(P_{TS(G)})_I = ∅`). -/
theorem tseitinPolytope_integerHull_empty_of_odd {G : FinGraph} (hodd : Odd G.numV) :
    integerHull (tseitinPolytope G) = ∅ := by
  classical
  rw [integerHull_eq_convexHull_boolCube (tseitinPolytope_subset_unitCube G)]
  have hemp : tseitinPolytope G ∩ boolCube G.numE = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxP hxB
    have hdeg := (mem_tseitinPolytope_boolCube_iff G hxB).mp hxP
    let f : Fin G.numE → ZMod 2 := fun e => if x e = 1 then 1 else 0
    have hrow : ∀ u : Fin G.numV, ∑ e ∈ G.incEdges u, f e = 1 := by
      intro u
      have hsum : ∑ e ∈ G.incEdges u, f e =
          (((G.incEdges u).filter fun e => x e = 1).card : ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : x e = 1 <;> simp [f, h]
      rw [hsum]
      rcases hdeg u with ⟨k, hk⟩
      rw [hk]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    have hlhs : ∑ u : Fin G.numV, ∑ e ∈ G.incEdges u, f e = 1 := by
      have hconst : ∑ u : Fin G.numV, ∑ e ∈ G.incEdges u, f e = (G.numV : ZMod 2) := by
        simp [hrow]
      rw [hconst]
      rcases hodd with ⟨k, hk⟩
      rw [hk]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    have hrhs : ∑ u : Fin G.numV, ∑ e ∈ G.incEdges u, f e = 0 := by
      have hrew : ∑ u : Fin G.numV, ∑ e ∈ G.incEdges u, f e =
          ∑ u : Fin G.numV, ∑ e : Fin G.numE, if G.incident u e then f e else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold FinGraph.incEdges
        rw [Finset.sum_filter]
      rw [hrew, Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hpair : ∑ u : Fin G.numV, (if G.incident u e then f e else 0) =
          ∑ u ∈ ({(G.endpoints e).1, (G.endpoints e).2} : Finset (Fin G.numV)), f e := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinGraph.incident,
          Finset.mem_insert, Finset.mem_singleton, eq_comm]
      rw [hpair, Finset.sum_pair (G.no_loop e), zmod2_add_self]
    rw [hlhs] at hrhs
    exact one_ne_zero hrhs
  rw [hemp, convexHull_empty]

/-- Active vertices `V(x) = V(H(x))`: vertices incident to at least one `1/2`-edge of `x`. -/
def fracVerts (G : FinGraph) (x : Fin G.numE → ℚ) : Finset (Fin G.numV) :=
  Finset.univ.filter fun v => ∃ e ∈ G.incEdges v, e ∈ fracSupport x

/-- Membership characterization for `fracVerts`. -/
@[simp]
theorem mem_fracVerts (G : FinGraph) (x : Fin G.numE → ℚ) (v : Fin G.numV) :
    v ∈ fracVerts G x ↔ ∃ e ∈ G.incEdges v, e ∈ fracSupport x := by
  simp [fracVerts]

/-- The `1/2`-edges incident to vertex `v` in `H(x)`. -/
def fracIncEdges (G : FinGraph) (x : Fin G.numE → ℚ) (v : Fin G.numV) : Finset (Fin G.numE) :=
  (G.incEdges v).filter fun e => e ∈ fracSupport x

/-- The `1/2`-edges crossing a vertex subset `U`: `e_x(U, V(x) \ U)`. -/
def fracCut (G : FinGraph) (x : Fin G.numE → ℚ) (U : Finset (Fin G.numV)) : Finset (Fin G.numE) :=
  (fracSupport x).filter fun e => e ∈ G.edgeBoundary U

/-- For a singleton `{v}`, `fracCut G x {v} = fracIncEdges G x v`. -/
theorem fracCut_singleton (G : FinGraph) (x : Fin G.numE → ℚ) (v : Fin G.numV) :
    fracCut G x {v} = fracIncEdges G x v := by
  ext e
  simp only [fracCut, fracIncEdges, Finset.mem_filter, G.edgeBoundary_singleton]
  tauto

/-- **Sufficient Conditions (6) and (7) for `x ∈ P_{TS(G)}`:** A half-integral vector `x` belongs
to `P_{TS(G)}` if every vertex in `V(x)` is incident to at least two `1/2`-edges and every vertex
outside `V(x)` is incident to an odd number of `1`-edges. -/
theorem mem_tseitinPolytope_of_halfIntegral_conds {G : FinGraph} {x : Fin G.numE → ℚ}
    (hx : IsHalfIntegral x)
    (h6 : ∀ v ∈ fracVerts G x, 2 ≤ (fracIncEdges G x v).card)
    (h7 : ∀ v, v ∉ fracVerts G x → Odd ((G.incEdges v).filter fun e => x e = 1).card) :
    x ∈ tseitinPolytope G := by
  classical
  refine ⟨hx.mem_unitCube, fun u F hFsub hFeven => ?_⟩
  have hnonneg1 : ∀ e ∈ G.incEdges u \ F, (0 : ℚ) ≤ x e := fun e _ => (hx.mem_unitCube e).1
  have hnonneg2 : ∀ e ∈ F, (0 : ℚ) ≤ 1 - x e := fun e _ =>
    sub_nonneg.mpr (hx.mem_unitCube e).2
  by_cases hu : u ∈ fracVerts G x
  · -- Each `1/2`-edge incident to `u` contributes `1/2` to the LHS, and there are at least `2`.
    let I := fracIncEdges G x u
    have hIsub : I ⊆ G.incEdges u := Finset.filter_subset _ _
    have hdisj : Disjoint (I \ F) (I ∩ F) :=
      Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hunion : (I \ F) ∪ (I ∩ F) = I := by
      ext e
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hcard : (I \ F).card + (I ∩ F).card = I.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsub1 : I \ F ⊆ G.incEdges u \ F := Finset.sdiff_subset_sdiff hIsub Finset.Subset.rfl
    have hsub2 : I ∩ F ⊆ F := Finset.inter_subset_right
    have hge1 : ((I \ F).card : ℚ) * (1 / 2 : ℚ) ≤ ∑ e ∈ G.incEdges u \ F, x e := by
      calc
        ((I \ F).card : ℚ) * (1 / 2 : ℚ)
            = ∑ _e ∈ I \ F, (1 / 2 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ e ∈ I \ F, x e := Finset.sum_congr rfl fun e he =>
            (mem_fracSupport.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2).symm
        _ ≤ ∑ e ∈ G.incEdges u \ F, x e := Finset.sum_le_sum_of_subset_of_nonneg hsub1
            fun e he _ => hnonneg1 e he
    have hge2 : ((I ∩ F).card : ℚ) * (1 / 2 : ℚ) ≤ ∑ e ∈ F, (1 - x e) := by
      calc
        ((I ∩ F).card : ℚ) * (1 / 2 : ℚ)
            = ∑ _e ∈ I ∩ F, (1 / 2 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ e ∈ I ∩ F, (1 - x e) := Finset.sum_congr rfl fun e he => by
            have hxh : x e = (1 / 2 : ℚ) :=
              mem_fracSupport.mp (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
            rw [hxh]; ring
        _ ≤ ∑ e ∈ F, (1 - x e) := Finset.sum_le_sum_of_subset_of_nonneg hsub2
            fun e he _ => hnonneg2 e he
    have hI2 : (2 : ℚ) ≤ (I.card : ℚ) := by exact_mod_cast h6 u hu
    have hcardQ : ((I \ F).card : ℚ) + ((I ∩ F).card : ℚ) = (I.card : ℚ) := by
      exact_mod_cast hcard
    linarith
  · -- Outside `V(x)`, every incident edge is `0/1` and the `1`-edges have odd cardinality `≠ |F|`.
    have hbool : ∀ e ∈ G.incEdges u, x e = 0 ∨ x e = 1 := by
      intro e he
      rcases hx e with h0 | hh | h1
      · exact Or.inl h0
      · exact False.elim (hu ((mem_fracVerts G x u).mpr ⟨e, he, mem_fracSupport.mpr hh⟩))
      · exact Or.inr h1
    let O : Finset (Fin G.numE) := (G.incEdges u).filter fun e => x e = 1
    have hne : O ≠ F := by
      intro heq
      have h1 : Odd F.card := heq ▸ h7 u hu
      rcases h1 with ⟨k, hk⟩
      rcases hFeven with ⟨m, hm⟩
      omega
    have hs1 : (0 : ℚ) ≤ ∑ e ∈ G.incEdges u \ F, x e := Finset.sum_nonneg hnonneg1
    have hs2 : (0 : ℚ) ≤ ∑ e ∈ F, (1 - x e) := Finset.sum_nonneg hnonneg2
    by_cases hsub : O ⊆ F
    · have hex : ∃ e ∈ F, e ∉ O := by
        by_contra hnone
        push Not at hnone
        exact hne (Finset.Subset.antisymm hsub hnone)
      rcases hex with ⟨e, heF, hneO⟩
      have hne1 : x e ≠ 1 := fun h => hneO (Finset.mem_filter.mpr ⟨hFsub heF, h⟩)
      have hx0 : x e = 0 := (hbool e (hFsub heF)).resolve_right hne1
      have hge : 1 - x e ≤ ∑ e' ∈ F, (1 - x e') := Finset.single_le_sum hnonneg2 heF
      linarith
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨e, heO, hneF⟩
      have heI : e ∈ G.incEdges u := (Finset.mem_filter.mp heO).1
      have hx1 : x e = 1 := (Finset.mem_filter.mp heO).2
      have hge : x e ≤ ∑ e' ∈ G.incEdges u \ F, x e' :=
        Finset.single_le_sum hnonneg1 (Finset.mem_sdiff.mpr ⟨heI, hneF⟩)
      linarith

/-- On a graph with odd `|V|`, any half-integral vector satisfying condition (7) must have
nonempty `fracVerts G x`. -/
theorem fracVerts_nonempty_of_odd_cond7 {G : FinGraph} (hodd : Odd G.numV)
    {x : Fin G.numE → ℚ} (hx : IsHalfIntegral x)
    (h7 : ∀ v, v ∉ fracVerts G x → Odd ((G.incEdges v).filter fun e => x e = 1).card) :
    (fracVerts G x).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hxB : x ∈ boolCube G.numE := by
    intro e
    rcases hx e with h0 | hh | h1
    · exact Or.inl h0
    · exfalso
      have hv : (G.endpoints e).1 ∈ fracVerts G x :=
        (mem_fracVerts G x _).mpr ⟨e, (G.mem_incEdges _ e).mpr (Or.inl rfl), mem_fracSupport.mpr hh⟩
      rw [hemp] at hv
      exact Finset.notMem_empty _ hv
    · exact Or.inr h1
  have hxP : x ∈ tseitinPolytope G :=
    (mem_tseitinPolytope_boolCube_iff G hxB).mpr fun v => h7 v (by rw [hemp]; simp)
  have hxInt : x ∈ unitCube G.numE ∩ integerPoints G.numE := by
    rw [← boolCube_eq_unitCube_inter_integerPoints]; exact hxB
  have hmem : x ∈ integerHull (tseitinPolytope G) :=
    subset_convexHull ℚ _ ⟨hxP, hxInt.2⟩
  rw [tseitinPolytope_integerHull_empty_of_odd hodd] at hmem
  exact Set.notMem_empty _ hmem

/-! ## Section 3: Lemma 3 — `𝔽₂` Kernel Involution Averaging -/

/-- Canonical embedding `ZMod 2 → ℚ` sending `0 ↦ 0` and `1 ↦ 1`. -/
def zmod2ToRat (a : ZMod 2) : ℚ :=
  if a = 1 then 1 else 0

/-- Helper: every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- **Lemma 3 (Coordinatewise Sum Form over `𝔽₂`):** Let `S` be the finite set of solutions in
`𝔽₂^β` to a linear system `A x = b` over `ZMod 2`. If every coordinate `j : β` takes both `0` and
`1` on `S`, then `∑ x ∈ S, zmod2ToRat (x j) = (S.card : ℚ) * (1 / 2)` for all `j`. -/
theorem lemma3_f2_solutions_sum_eq_half {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : α → β → ZMod 2) (b : α → ZMod 2) (S : Finset (β → ZMod 2))
    (hS : ∀ x : β → ZMod 2, x ∈ S ↔ ∀ i, ∑ j, A i j * x j = b i)
    (hboth : ∀ j : β, (∃ y ∈ S, y j = 0) ∧ (∃ y' ∈ S, y' j = 1)) :
    ∀ j : β, ∑ x ∈ S, zmod2ToRat (x j) = (S.card : ℚ) * (1 / 2 : ℚ) := by
  classical
  intro j
  obtain ⟨⟨y, hyS, hyj⟩, ⟨y', hy'S, hy'j⟩⟩ := hboth j
  let d : β → ZMod 2 := fun k => y k + y' k
  have hd_ker : ∀ i : α, ∑ k : β, A i k * d k = 0 := by
    intro i
    have hy := (hS y).mp hyS i
    have hy' := (hS y').mp hy'S i
    calc
      ∑ k : β, A i k * (y k + y' k)
          = (∑ k : β, A i k * y k) + (∑ k : β, A i k * y' k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
      _ = b i + b i := by rw [hy, hy']
      _ = 0 := zmod2_add_self (b i)
  have hdj : d j = 1 := by simp [d, hyj, hy'j]
  let S₀ := S.filter fun x => x j = 0
  let S₁ := S.filter fun x => x j = 1
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun x _ => fun k => x k + d k) ?_ ?_ ?_
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxj : x j = 0 := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      refine ⟨(hS _).mpr fun i => ?_, ?_⟩
      · calc
          ∑ k : β, A i k * (x k + d k)
              = (∑ k : β, A i k * x k) + ∑ k : β, A i k * d k := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
          _ = b i + 0 := by rw [(hS x).mp hxS i, hd_ker i]
          _ = b i := add_zero _
      · simp [hxj, hdj]
    · intro x₁ _ x₂ _ h
      funext k
      have hk : x₁ k + d k = x₂ k + d k := congrFun h k
      calc
        x₁ k = (x₁ k + d k) + d k := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (x₂ k + d k) + d k := by rw [hk]
        _ = x₂ k := by rw [add_assoc, zmod2_add_self, add_zero]
    · intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxj : x j = 1 := (Finset.mem_filter.mp hx).2
      refine ⟨fun k => x k + d k, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨(hS _).mpr fun i => ?_, ?_⟩
        · calc
            ∑ k : β, A i k * (x k + d k)
                = (∑ k : β, A i k * x k) + ∑ k : β, A i k * d k := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
            _ = b i + 0 := by rw [(hS x).mp hxS i, hd_ker i]
            _ = b i := add_zero _
        · simp [hxj, hdj, zmod2_add_self]
      · funext k
        rw [add_assoc, zmod2_add_self, add_zero]
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    have h0' := (Finset.mem_filter.mp h0).2
    have h1' := (Finset.mem_filter.mp h1).2
    rw [h0'] at h1'
    exact zero_ne_one h1'
  have hunion : S₀ ∪ S₁ = S := by
    ext x
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases zmod2_eq_zero_or_one (x j) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard_eq : S.card = 2 * S₁.card := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hbij] at this
    omega
  have hsum : ∑ x ∈ S, zmod2ToRat (x j) = (S₁.card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x j = 1 <;> simp [zmod2ToRat, h]
  rw [hsum, hcard_eq]
  push_cast
  ring

/-- **Lemma 3 (Convex-Hull Form on `ℚ^n`):** Under the hypotheses of Lemma 3 on `Fin n`,
`allHalf n` lies in the convex hull of the rational `0/1` solutions. -/
theorem lemma3_f2_solutions_average_half {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (S : Finset (Fin n → ZMod 2))
    (hS : ∀ x : Fin n → ZMod 2, x ∈ S ↔ ∀ i, ∑ j, A i j * x j = b i)
    (hS_ne : S.Nonempty)
    (hboth : ∀ j : Fin n, (∃ y ∈ S, y j = 0) ∧ (∃ y' ∈ S, y' j = 1)) :
    let Y : Finset (Fin n → ℚ) := S.image fun x j => zmod2ToRat (x j)
    allHalf n ∈ convexHull ℚ (Y : Set (Fin n → ℚ)) := by
  classical
  intro Y
  have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast hS_ne.card_pos
  have hsum_avg := lemma3_f2_solutions_sum_eq_half A b S hS hboth
  let w : (Fin n → ZMod 2) → ℚ := fun _ => (1 : ℚ) / (S.card : ℚ)
  let emb : (Fin n → ZMod 2) → (Fin n → ℚ) := fun x j => zmod2ToRat (x j)
  have hw_nonneg : ∀ x ∈ S, (0 : ℚ) ≤ w x := fun _ _ => div_nonneg (by norm_num) hSpos.le
  have hw_sum : ∑ x ∈ S, w x = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hSpos]
  have hcenter : S.centerMass w emb = allHalf n := by
    rw [Finset.centerMass_eq_of_sum_1 S emb hw_sum]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, emb, allHalf]
    rw [← Finset.mul_sum, hsum_avg j]
    field_simp [ne_of_gt hSpos]
  rw [← hcenter]
  exact Convex.centerMass_mem (convex_convexHull ℚ _) hw_nonneg (by rw [hw_sum]; norm_num)
    fun x hx => subset_convexHull ℚ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem emb hx))

/-- **Lemma 3 (Partial-Extension Form for Blue Branching):** If `E_U ⊆ fracSupport x` and `S` is
a nonempty `𝔽₂`-affine solution set on `E_U` attaining both `0` and `1` at every `e ∈ E_U`, then
`x` lies in the convex hull of the partial extensions `ext w` (`w ∈ S`); moreover, when
`E_U.Nonempty`, `x` itself is not among those extensions. -/
theorem lemma3_partial_extension_mem_convexHull {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → ℚ) (EU : Finset (Fin n)) (hEU : EU ⊆ fracSupport x)
    (A : α → {e : Fin n // e ∈ EU} → ZMod 2) (b : α → ZMod 2)
    (S : Finset ({e : Fin n // e ∈ EU} → ZMod 2))
    (hS : ∀ w : {e : Fin n // e ∈ EU} → ZMod 2, w ∈ S ↔ ∀ i, ∑ j, A i j * w j = b i)
    (hS_ne : S.Nonempty)
    (hboth : ∀ j : {e : Fin n // e ∈ EU}, (∃ w ∈ S, w j = 0) ∧ (∃ w' ∈ S, w' j = 1)) :
    let ext : ({e : Fin n // e ∈ EU} → ZMod 2) → (Fin n → ℚ) :=
      fun w e => if h : e ∈ EU then zmod2ToRat (w ⟨e, h⟩) else x e
    let Y : Finset (Fin n → ℚ) := S.image ext
    x ∈ convexHull ℚ (Y : Set (Fin n → ℚ)) ∧ (EU.Nonempty → x ∉ Y) := by
  classical
  intro ext Y
  have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast hS_ne.card_pos
  have hsum_avg := lemma3_f2_solutions_sum_eq_half A b S hS hboth
  let c : ({e : Fin n // e ∈ EU} → ZMod 2) → ℚ := fun _ => (1 : ℚ) / (S.card : ℚ)
  have hc_nonneg : ∀ w ∈ S, (0 : ℚ) ≤ c w := fun _ _ => div_nonneg (by norm_num) hSpos.le
  have hc_sum : ∑ w ∈ S, c w = 1 := by
    simp only [c, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hSpos]
  have hcenter : S.centerMass c ext = x := by
    rw [Finset.centerMass_eq_of_sum_1 S ext hc_sum]
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, ext]
    by_cases he : e ∈ EU
    · simp only [he, ↓reduceDIte]
      rw [← Finset.mul_sum, hsum_avg ⟨e, he⟩, mem_fracSupport.mp (hEU he)]
      field_simp [ne_of_gt hSpos]
    · simp only [he, ↓reduceDIte]
      rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      field_simp [ne_of_gt hSpos]
  constructor
  · rw [← hcenter]
    exact Convex.centerMass_mem (convex_convexHull ℚ _) hc_nonneg (by rw [hc_sum]; norm_num)
      fun w hw => subset_convexHull ℚ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem ext hw))
  · intro hEUne hxY
    rcases hEUne with ⟨e₀, he₀⟩
    rcases Finset.mem_image.mp hxY with ⟨w, _, hwEq⟩
    have heq : ext w e₀ = x e₀ := congrFun hwEq e₀
    have hhalf : x e₀ = (1 / 2 : ℚ) := mem_fracSupport.mp (hEU he₀)
    simp only [ext, he₀, ↓reduceDIte, zmod2ToRat] at heq
    rw [hhalf] at heq
    split_ifs at heq <;> norm_num at heq

/-! ## Section 4: Lemma 4 — `𝔽₂` Incidence Surjectivity with Nonempty-Subset Guard -/

/-- Additive character `χ : ZMod 2 → ℚ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def zmod2Char (a : ZMod 2) : ℚ :=
  if a = 0 then 1 else -1

/-- Multiplicativity of the `ZMod 2` additive character: `χ(a + b) = χ(a) * χ(b)`. -/
theorem zmod2Char_add (a b : ZMod 2) : zmod2Char (a + b) = zmod2Char a * zmod2Char b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [zmod2Char, h11]

/-- Character orthogonality over `𝔽₂^α`: `∑ x, χ(v · x)` equals `2^|α|` if `v = 0` and `0`
otherwise. -/
theorem sum_zmod2Char_dot {α : Type*} [Fintype α] [DecidableEq α] (v : α → ZMod 2) :
    (∑ x : α → ZMod 2, zmod2Char (∑ a : α, v a * x a)) =
      if v = 0 then (2 ^ Fintype.card α : ℚ) else 0 := by
  classical
  by_cases hv : v = 0
  · subst hv
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zmod2Char, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ a₀ : α, v a₀ = 1 := by
      by_contra hnone
      push Not at hnone
      apply hv
      funext a
      exact (zmod2_eq_zero_or_one (v a)).resolve_right (hnone a)
    rcases hex with ⟨a₀, ha₀⟩
    let flip : (α → ZMod 2) → (α → ZMod 2) := fun x a => if a = a₀ then x a + 1 else x a
    have hflip_inv : ∀ x, flip (flip x) = x := by
      intro x; funext a
      by_cases ha : a = a₀
      · simp [flip, ha, add_assoc, zmod2_add_self]
      · simp [flip, ha]
    have hflip_neg : ∀ x : α → ZMod 2,
        zmod2Char (∑ a : α, v a * flip x a) = -zmod2Char (∑ a : α, v a * x a) := by
      intro x
      have hsum_eq : (∑ a : α, v a * flip x a) = (∑ a : α, v a * x a) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have hrest : (∑ a ∈ Finset.univ.erase a₀, v a * flip x a) =
            ∑ a ∈ Finset.univ.erase a₀, v a * x a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          simp [flip, (Finset.mem_erase.mp ha).1]
        rw [hrest]
        simp only [flip, ↓reduceIte, ha₀, one_mul]
        ring
      rw [hsum_eq, zmod2Char_add]
      have h1 : zmod2Char (1 : ZMod 2) = -1 := by simp [zmod2Char]
      rw [h1]
      ring
    have hsum_neg : (∑ x : α → ZMod 2, zmod2Char (∑ a : α, v a * x a)) =
        -(∑ x : α → ZMod 2, zmod2Char (∑ a : α, v a * x a)) := by
      calc
        ∑ x : α → ZMod 2, zmod2Char (∑ a : α, v a * x a)
            = ∑ x : α → ZMod 2, zmod2Char (∑ a : α, v a * flip x a) := by
              refine Finset.sum_bij (fun x _ => flip x) (fun _ _ => Finset.mem_univ _)
                (fun x₁ _ x₂ _ h => by
                  have := congrArg flip h
                  simpa [hflip_inv] using this)
                (fun y _ => ⟨flip y, Finset.mem_univ _, hflip_inv y⟩)
                (fun x _ => by simp [hflip_inv])
        _ = ∑ x : α → ZMod 2, (-zmod2Char (∑ a : α, v a * x a)) :=
            Finset.sum_congr rfl fun x _ => hflip_neg x
        _ = -(∑ x : α → ZMod 2, zmod2Char (∑ a : α, v a * x a)) := by
            rw [Finset.sum_neg_distrib]
    linarith

/-- **Lemma 4 (Edge-Subset Form, with `[DD21-E3]` `∅ ≠ X ⊆ U` Guard):** Let `G : FinGraph`,
`U ⊆ V(G)`, and `E_avail ⊆ E(G)`. If every nonempty `X ⊆ U` has at least one boundary edge in
`E_avail`, then for every target `b : V(G) → ZMod 2` there exists `w : E(G) → ZMod 2` supported
on `E_avail` satisfying `∑_{e ∈ δ(u)} w(e) = b(u)` for all `u ∈ U`. -/
theorem lemma4_edge_subset_parity_solvable (G : FinGraph)
    (U : Finset (Fin G.numV)) (Eavail : Finset (Fin G.numE))
    (hcut : ∀ X : Finset (Fin G.numV), X.Nonempty → X ⊆ U →
      (Eavail ∩ G.edgeBoundary X).Nonempty)
    (b : Fin G.numV → ZMod 2) :
    ∃ w : Fin G.numE → ZMod 2,
      (∀ e, e ∉ Eavail → w e = 0) ∧
      (∀ u ∈ U, ∑ e ∈ G.incEdges u, w e = b u) := by
  classical
  let E := {e : Fin G.numE // e ∈ Eavail}
  let V := {u : Fin G.numV // u ∈ U}
  let inc : V → E → ZMod 2 := fun u e => if G.incident u.1 e.1 then 1 else 0
  let T : (E → ZMod 2) → (V → ZMod 2) := fun x u => ∑ e : E, inc u e * x e
  let Tt : (V → ZMod 2) → (E → ZMod 2) := fun c e => ∑ u : V, inc u e * c u
  -- Step 1: `Tt c = 0 → c = 0` via the cut-boundary identity.
  have hTt_inj : ∀ c : V → ZMod 2, Tt c = 0 → c = 0 := by
    intro c hc0
    let X : Finset (Fin G.numV) := U.filter fun u => ∃ hu : u ∈ U, c ⟨u, hu⟩ = 1
    have hXU : X ⊆ U := Finset.filter_subset _ _
    have hXemp : X = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := hcut X (Finset.nonempty_iff_ne_empty.mpr hne) hXU
      have heA : e ∈ Eavail := (Finset.mem_inter.mp he).1
      have heB : e ∈ G.edgeBoundary X := (Finset.mem_inter.mp he).2
      have hce : Tt c ⟨e, heA⟩ = 0 := congrFun hc0 ⟨e, heA⟩
      -- Show `Tt c ⟨e, heA⟩ = 1` because `e ∈ G.edgeBoundary X`.
      have hc_val : ∀ u : V, inc u ⟨e, heA⟩ * c u =
          if u.1 ∈ X ∧ G.incident u.1 e then 1 else 0 := by
        intro u
        by_cases hi : G.incident u.1 e
        · rcases zmod2_eq_zero_or_one (c u) with h0 | h1
          · have hnu : u.1 ∉ X := by
              intro huX
              rcases (Finset.mem_filter.mp huX).2 with ⟨hu', h1'⟩
              have heta : (⟨u.1, hu'⟩ : V) = u := Subtype.eta u hu'
              rw [heta, h0] at h1'
              exact zero_ne_one h1'
            simp [inc, hi, h0, hnu]
          · have huX : u.1 ∈ X := Finset.mem_filter.mpr ⟨u.2, ⟨u.2, h1⟩⟩
            simp [inc, hi, h1, huX]
        · simp [inc, hi]
      have hce1 : Tt c ⟨e, heA⟩ = 1 := by
        dsimp only [Tt]
        have hrew : (∑ u : V, inc u ⟨e, heA⟩ * c u) =
            ∑ u : V, if u.1 ∈ X ∧ G.incident u.1 e then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun u _ => hc_val u
        rw [hrew]
        rcases (G.mem_edgeBoundary X e).mp heB with ⟨h1X, h2nX⟩ | ⟨h1nX, h2X⟩
        · let u₀ : V := ⟨(G.endpoints e).1, hXU h1X⟩
          rw [Finset.sum_eq_single u₀]
          · simp [u₀, h1X, FinGraph.incident]
          · intro u _ hu_ne
            have hcond : ¬ (u.1 ∈ X ∧ G.incident u.1 e) := by
              rintro ⟨huX, h1 | h2⟩
              · exact hu_ne (Subtype.ext h1.symm)
              · exact h2nX (h2.symm ▸ huX)
            simp [hcond]
          · intro h; exact False.elim (h (Finset.mem_univ u₀))
        · let u₀ : V := ⟨(G.endpoints e).2, hXU h2X⟩
          rw [Finset.sum_eq_single u₀]
          · simp [u₀, h2X, FinGraph.incident]
          · intro u _ hu_ne
            have hcond : ¬ (u.1 ∈ X ∧ G.incident u.1 e) := by
              rintro ⟨huX, h1 | h2⟩
              · exact h1nX (h1.symm ▸ huX)
              · exact hu_ne (Subtype.ext h2.symm)
            simp [hcond]
          · intro h; exact False.elim (h (Finset.mem_univ u₀))
      rw [hce1] at hce
      exact one_ne_zero hce
    funext u
    rcases zmod2_eq_zero_or_one (c u) with h0 | h1
    · exact h0
    · exfalso
      have huX : u.1 ∈ X := Finset.mem_filter.mpr ⟨u.2, ⟨u.2, h1⟩⟩
      rw [hXemp] at huX
      exact Finset.notMem_empty _ huX
  -- Step 2: Character orthogonality double sum shows `#{x | T x = b|_U} > 0`.
  let bV : V → ZMod 2 := fun u => b u.1
  let S_sol : Finset (E → ZMod 2) := Finset.univ.filter fun x => T x = bV
  have hdouble1 :
      (∑ x : E → ZMod 2, ∑ c : V → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u))) =
        (S_sol.card : ℚ) * (2 ^ Fintype.card V : ℚ) := by
    have hinner : ∀ x : E → ZMod 2,
        (∑ c : V → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u))) =
          if T x = bV then (2 ^ Fintype.card V : ℚ) else 0 := by
      intro x
      have hcomm : (∑ c : V → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u))) =
          ∑ c : V → ZMod 2, zmod2Char (∑ u : V, (T x u + bV u) * c u) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      rw [hcomm, sum_zmod2Char_dot]
      have hiff : (fun u : V => T x u + bV u) = 0 ↔ T x = bV := by
        constructor
        · intro h
          funext u
          have hu : T x u + bV u = 0 := congrFun h u
          calc
            T x u = (T x u + bV u) + bV u := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = 0 + bV u := by rw [hu]
            _ = bV u := zero_add _
        · intro h
          funext u
          change T x u + bV u = 0
          rw [h, zmod2_add_self]
      by_cases h : T x = bV
      · have h0 : (fun u : V => T x u + bV u) = 0 := hiff.mpr h
        simp only [h0, ↓reduceIte]
        simp only [h, ↓reduceIte]
      · have hne : (fun u : V => T x u + bV u) ≠ 0 := fun h0 => h (hiff.mp h0)
        simp only [hne, ↓reduceIte]
        simp only [h, ↓reduceIte]
    calc
      (∑ x : E → ZMod 2, ∑ c : V → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u)))
          = ∑ x : E → ZMod 2, if T x = bV then (2 ^ Fintype.card V : ℚ) else 0 :=
            Finset.sum_congr rfl fun x _ => hinner x
      _ = ∑ _x ∈ S_sol, (2 ^ Fintype.card V : ℚ) := by
            dsimp only [S_sol]; rw [Finset.sum_filter]
      _ = (S_sol.card : ℚ) * (2 ^ Fintype.card V : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hdouble2 :
      (∑ c : V → ZMod 2, ∑ x : E → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u))) =
        (2 ^ Fintype.card E : ℚ) := by
    have hinner : ∀ c : V → ZMod 2,
        (∑ x : E → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u))) =
          if c = 0 then (2 ^ Fintype.card E : ℚ) else 0 := by
      intro c
      have hfac : ∀ x : E → ZMod 2,
          zmod2Char (∑ u : V, c u * (T x u + bV u)) =
            zmod2Char (∑ u : V, c u * bV u) * zmod2Char (∑ e : E, Tt c e * x e) := by
        intro x
        have hdot : (∑ u : V, c u * (T x u + bV u)) =
            (∑ u : V, c u * bV u) + (∑ e : E, Tt c e * x e) := by
          have h1 : (∑ u : V, c u * (T x u + bV u)) =
              (∑ u : V, c u * T x u) + ∑ u : V, c u * bV u := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => mul_add _ _ _
          have h2 : (∑ u : V, c u * T x u) = ∑ e : E, Tt c e * x e := by
            simp only [T, Tt, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => by ring
          rw [h1, h2, add_comm]
        rw [hdot, zmod2Char_add]
      calc
        (∑ x : E → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u)))
            = ∑ x : E → ZMod 2,
                zmod2Char (∑ u : V, c u * bV u) * zmod2Char (∑ e : E, Tt c e * x e) :=
              Finset.sum_congr rfl fun x _ => hfac x
        _ = zmod2Char (∑ u : V, c u * bV u) *
              (∑ x : E → ZMod 2, zmod2Char (∑ e : E, Tt c e * x e)) := (Finset.mul_sum ..).symm
        _ = zmod2Char (∑ u : V, c u * bV u) *
              (if Tt c = 0 then (2 ^ Fintype.card E : ℚ) else 0) := by
              rw [sum_zmod2Char_dot]
        _ = if c = 0 then (2 ^ Fintype.card E : ℚ) else 0 := by
              by_cases hc : c = 0
              · subst hc
                have hTt0 : Tt 0 = 0 := by funext e; simp [Tt]
                simp [hTt0, zmod2Char]
              · have hTtne : Tt c ≠ 0 := fun h0 => hc (hTt_inj c h0)
                simp [hc, hTtne]
    calc
      (∑ c : V → ZMod 2, ∑ x : E → ZMod 2, zmod2Char (∑ u : V, c u * (T x u + bV u)))
          = ∑ c : V → ZMod 2, if c = 0 then (2 ^ Fintype.card E : ℚ) else 0 :=
            Finset.sum_congr rfl fun c _ => hinner c
      _ = (2 ^ Fintype.card E : ℚ) := by
            rw [Finset.sum_ite_eq' Finset.univ (0 : V → ZMod 2)]
            simp
  have hcard_pos : 0 < S_sol.card := by
    by_contra h0
    have hcard0 : S_sol.card = 0 := by omega
    rw [Finset.sum_comm] at hdouble1
    rw [hdouble2, hcard0] at hdouble1
    simp only [Nat.cast_zero, zero_mul] at hdouble1
    have hpow : (0 : ℚ) < (2 ^ Fintype.card E : ℚ) := by positivity
    linarith
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp hcard_pos
  have hxEq : T x = bV := (Finset.mem_filter.mp hxS).2
  let w : Fin G.numE → ZMod 2 := fun e => if h : e ∈ Eavail then x ⟨e, h⟩ else 0
  refine ⟨w, fun e hne => by simp [w, hne], fun u hu => ?_⟩
  have huEq : T x ⟨u, hu⟩ = b u := congrFun hxEq ⟨u, hu⟩
  rw [← huEq]
  dsimp only [T, inc]
  have h1 : (∑ e : E, (if G.incident u e.1 then (1 : ZMod 2) else 0) * x e) =
      ∑ e ∈ Eavail, (if G.incident u e then (1 : ZMod 2) else 0) * w e := by
    rw [← Finset.sum_coe_sort Eavail]
    refine Finset.sum_congr rfl fun e _ => by simp [w, e.2]
  rw [h1]
  have h2 : ∑ e ∈ G.incEdges u, w e =
      ∑ e : Fin G.numE, if G.incident u e then w e else 0 := by
    unfold FinGraph.incEdges
    rw [Finset.sum_filter]
  rw [h2]
  have h3 : (∑ e ∈ Eavail, (if G.incident u e then (1 : ZMod 2) else 0) * w e) =
      ∑ e ∈ Eavail, if G.incident u e then w e else 0 := by
    refine Finset.sum_congr rfl fun e _ => by by_cases h : G.incident u e <;> simp [h]
  rw [h3]
  refine (Finset.sum_subset (Finset.subset_univ Eavail) fun e _ hne => ?_).symm
  by_cases h : G.incident u e <;> simp [w, hne, h]

/-- **Lemma 4 (Whole-Graph Form with `[DD21-E3]` `∅ ≠ X ⊆ U` Guard):** If every nonempty subset
`X ⊆ U` has `e_G(X, V \ X) > 0`, then `∑_{e ∈ δ(u)} w(e) = b(u)` (`∀ u ∈ U`) has a `0/1`
solution for every `b : V → ZMod 2`. -/
theorem lemma4_graph_parity_solvable (G : FinGraph) (U : Finset (Fin G.numV))
    (hcut : ∀ X : Finset (Fin G.numV), X.Nonempty → X ⊆ U → 0 < (G.edgeBoundary X).card)
    (b : Fin G.numV → ZMod 2) :
    ∃ w : Fin G.numE → ZMod 2, ∀ u ∈ U, ∑ e ∈ G.incEdges u, w e = b u := by
  obtain ⟨w, _, hsol⟩ := lemma4_edge_subset_parity_solvable G U Finset.univ
    (fun X hX hXU => by
      rw [Finset.univ_inter]
      exact Finset.card_pos.mp (hcut X hX hXU)) b
  exact ⟨w, hsol⟩

/-- **`[DD21-E3]` Negative Control:** For every graph `G` and every vertex subset `U`, omitting
`X ≠ ∅` makes `∀ X ⊆ U, 0 < |∂(X)|` false (witnessed at `X = ∅`). -/
theorem lemma4_empty_guard_necessary (G : FinGraph) (U : Finset (Fin G.numV)) :
    ¬ (∀ X : Finset (Fin G.numV), X ⊆ U → 0 < (G.edgeBoundary X).card) := by
  intro h
  have h0 := h ∅ (Finset.empty_subset U)
  simp at h0

/-! ## Section 5: Universal `∀`-Path `{0, 1/2}`-Certificate Trees & Blue-Leaf Deletion -/

/-- A finite rooted `{0, 1/2}`-certificate tree whose nodes are labeled by vectors in `ℚ^n`,
with `red` (`t`-rounding) and `blue` (convex-combination) internal nodes. -/
inductive HalfIntTree (n : ℕ) : Type
  | leaf (x : Fin n → ℚ)
  | red (x : Fin n → ℚ) (children : List (HalfIntTree n))
  | blue (x : Fin n → ℚ) (children : List (HalfIntTree n))

/-- The vector label at the root of a `HalfIntTree`. -/
def HalfIntTree.root {n : ℕ} : HalfIntTree n → (Fin n → ℚ)
  | .leaf x => x
  | .red x _ => x
  | .blue x _ => x

/-- Minimum number of red-child steps along **every** root-to-leaf path (universal `∀`-path
certificate depth, repairing the existential wording of Dash–Dubey p. 9 / Fig. 1). -/
def minRedCount {n : ℕ} : HalfIntTree n → ℕ
  | .leaf _ => 0
  | .red _ cs => 1 + minRedCountList cs
  | .blue _ cs => minRedCountList cs
where
  -- Minimum `minRedCount` across a list of child subtrees (`0` on empty list).
  minRedCountList : List (HalfIntTree n) → ℕ
    | [] => 0
    | [c] => minRedCount c
    | c :: d :: rest => min (minRedCount c) (minRedCountList (d :: rest))

/-- Maximum number of red-child steps along **some** root-to-leaf path (existential `∃`-path
red count, used to refute the paper's existential-path statement). -/
def maxRedCount {n : ℕ} : HalfIntTree n → ℕ
  | .leaf _ => 0
  | .red _ cs => 1 + maxRedCountList cs
  | .blue _ cs => maxRedCountList cs
where
  -- Maximum `maxRedCount` across a list of child subtrees.
  maxRedCountList : List (HalfIntTree n) → ℕ
    | [] => 0
    | c :: rest => max (maxRedCount c) (maxRedCountList rest)

/-- For every child `c` in a list `cs`, `minRedCountList cs ≤ minRedCount c`. -/
theorem minRedCountList_le_mem {n : ℕ} :
    ∀ (cs : List (HalfIntTree n)) {c : HalfIntTree n}, c ∈ cs →
      minRedCount.minRedCountList cs ≤ minRedCount c
  | [], _, h => by cases h
  | [a], c, h => by
      simp only [List.mem_singleton] at h
      subst h
      exact le_rfl
  | a :: b :: rest, c, h => by
      simp only [minRedCount.minRedCountList]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (minRedCountList_le_mem (b :: rest) hmem)

/-- If every child `c ∈ cs` satisfies `k ≤ minRedCount c` and `cs ≠ []`, then
`k ≤ minRedCountList cs`. -/
theorem le_minRedCountList {n : ℕ} {k : ℕ} :
    ∀ (cs : List (HalfIntTree n)), cs ≠ [] → (∀ c ∈ cs, k ≤ minRedCount c) →
      k ≤ minRedCount.minRedCountList cs
  | [], hne, _ => False.elim (hne rfl)
  | [a], _, hall => hall a (List.mem_singleton_self a)
  | a :: b :: rest, _, hall => by
      simp only [minRedCount.minRedCountList]
      exact le_min (hall a (List.mem_cons_self ..))
        (le_minRedCountList (b :: rest) (List.cons_ne_nil _ _)
          fun c hc => hall c (List.mem_cons_of_mem a hc))

/-- Validity predicate for a `{0, 1/2}`-certificate tree `T` for polytope `P` and parameter `t`:
every node is in `P ∩ {0, 1/2, 1}^n`, red nodes branch over all `J ⊆ E(x)` with `1 ≤ |J| ≤ t`,
and blue nodes satisfy `x ∈ conv(children.map root) \ children.map root`. -/
def IsValidCertTree {n : ℕ} (P : Set (Fin n → ℚ)) (t : ℕ) : HalfIntTree n → Prop
  | .leaf x => x ∈ P ∧ IsHalfIntegral x
  | .red x cs =>
      x ∈ P ∧ IsHalfIntegral x ∧ t ≤ (fracSupport x).card ∧
      (∀ c ∈ cs, IsValidCertTree P t c) ∧
      (∀ J : Finset (Fin n), J ⊆ fracSupport x → 1 ≤ J.card → J.card ≤ t →
        (∃ c ∈ cs, c.root = roundDown x J) ∧ (∃ c ∈ cs, c.root = roundUp x J))
  | .blue x cs =>
      x ∈ P ∧ IsHalfIntegral x ∧ cs ≠ [] ∧
      (∀ c ∈ cs, IsValidCertTree P t c) ∧
      x ∈ convexHull ℚ ((cs.map HalfIntTree.root).toFinset : Set (Fin n → ℚ)) ∧
      x ∉ cs.map HalfIntTree.root

/-- Auxiliary certificate tree `T_A` (as in Lemma 5): every non-leaf node lies in `P`, red nodes
never have leaf children, and blue leaves (`leaf y` directly under `blue x cs`) need not lie in
`P`. Pruning blue leaves turns every valid `IsAuxCertTree` into a valid `IsValidCertTree` with
identical `minRedCount`. -/
def IsAuxCertTree {n : ℕ} (P : Set (Fin n → ℚ)) (t : ℕ) : HalfIntTree n → Prop
  | .leaf _ => False
  | .red x cs =>
      x ∈ P ∧ IsHalfIntegral x ∧ t ≤ (fracSupport x).card ∧
      (∀ c ∈ cs, IsAuxCertTree P t c) ∧
      (∀ J : Finset (Fin n), J ⊆ fracSupport x → 1 ≤ J.card → J.card ≤ t →
        (∃ c ∈ cs, c.root = roundDown x J) ∧ (∃ c ∈ cs, c.root = roundUp x J))
  | .blue x cs =>
      x ∈ P ∧ IsHalfIntegral x ∧ cs ≠ [] ∧
      ((∀ c ∈ cs, ∃ y, c = .leaf y) ∨
        ((∀ c ∈ cs, IsAuxCertTree P t c) ∧
          x ∈ convexHull ℚ ((cs.map HalfIntTree.root).toFinset : Set (Fin n → ℚ)) ∧
          x ∉ cs.map HalfIntTree.root))

/-- Boolean leaf detector for `HalfIntTree`. -/
def HalfIntTree.isLeaf {n : ℕ} : HalfIntTree n → Bool
  | .leaf _ => true
  | _ => false

/-- **Blue-Leaf Deletion (`pruneBlueLeaves`):** Deletes all leaf children of blue nodes in an
auxiliary tree `T_A` (converting any `blue x cs` whose children are all leaves into `leaf x`). -/
def pruneBlueLeaves {n : ℕ} : HalfIntTree n → HalfIntTree n
  | .leaf x => .leaf x
  | .red x cs => .red x (pruneList cs)
  | .blue x cs => if cs.all HalfIntTree.isLeaf then .leaf x else .blue x (pruneList cs)
where
  -- Map `pruneBlueLeaves` over a child list.
  pruneList : List (HalfIntTree n) → List (HalfIntTree n)
    | [] => []
    | c :: rest => pruneBlueLeaves c :: pruneList rest

/-- `pruneList` equals `List.map pruneBlueLeaves`. -/
theorem pruneList_eq_map {n : ℕ} :
    ∀ cs : List (HalfIntTree n), pruneBlueLeaves.pruneList cs = cs.map pruneBlueLeaves
  | [] => rfl
  | c :: rest => by simp [pruneBlueLeaves.pruneList, pruneList_eq_map rest]

/-- `pruneBlueLeaves` preserves the root label of every tree. -/
theorem pruneBlueLeaves_root {n : ℕ} : ∀ T : HalfIntTree n, (pruneBlueLeaves T).root = T.root
  | .leaf _ => rfl
  | .red _ _ => rfl
  | .blue _ cs => by unfold pruneBlueLeaves; split_ifs <;> rfl

/-- Helper: `minRedCountList` is zero if all children are leaves. -/
theorem minRedCountList_eq_zero_of_all_leaves {n : ℕ} :
    ∀ (cs : List (HalfIntTree n)), (∀ c ∈ cs, ∃ y, c = .leaf y) →
      minRedCount.minRedCountList cs = 0
  | [], _ => rfl
  | [c], h => by
      rcases h c (List.mem_singleton_self c) with ⟨y, rfl⟩
      rfl
  | c :: d :: rest, h => by
      rcases h c (List.mem_cons_self ..) with ⟨y, rfl⟩
      simp [minRedCount.minRedCountList, minRedCount]

/-- `pruneBlueLeaves` preserves `minRedCount` on every auxiliary tree `T_A`. -/
theorem pruneBlueLeaves_minRedCount {n : ℕ} :
    ∀ T : HalfIntTree n, minRedCount (pruneBlueLeaves T) = minRedCount T
  | .leaf _ => rfl
  | .red x cs => by
      simp only [pruneBlueLeaves, minRedCount]
      congr 1
      exact pruneList_minRedCount cs
  | .blue x cs => by
      unfold pruneBlueLeaves
      split_ifs with hall
      · simp only [minRedCount]
        symm
        refine minRedCountList_eq_zero_of_all_leaves cs fun c hc => ?_
        have hleaf : c.isLeaf = true := List.all_eq_true.mp hall c hc
        cases c with
        | leaf y => exact ⟨y, rfl⟩
        | red _ _ => simp [HalfIntTree.isLeaf] at hleaf
        | blue _ _ => simp [HalfIntTree.isLeaf] at hleaf
      · simp only [minRedCount]
        exact pruneList_minRedCount cs
where
  -- List version of `pruneBlueLeaves_minRedCount`.
  pruneList_minRedCount : ∀ cs : List (HalfIntTree n),
      minRedCount.minRedCountList (pruneBlueLeaves.pruneList cs) = minRedCount.minRedCountList cs
    | [] => rfl
    | [c] => by
        simp only [pruneBlueLeaves.pruneList, minRedCount.minRedCountList]
        exact pruneBlueLeaves_minRedCount c
    | c :: d :: rest => by
        change min (minRedCount (pruneBlueLeaves c))
            (minRedCount.minRedCountList (pruneBlueLeaves.pruneList (d :: rest))) =
          min (minRedCount c) (minRedCount.minRedCountList (d :: rest))
        rw [pruneBlueLeaves_minRedCount c, pruneList_minRedCount (d :: rest)]

/-- **Blue-Leaf Deletion Soundness:** Every valid auxiliary tree `T_A` prunes to a valid
certificate tree `T = pruneBlueLeaves T_A` with every node in `P`. -/
theorem pruneBlueLeaves_valid {n : ℕ} {P : Set (Fin n → ℚ)} {t : ℕ} :
    ∀ T : HalfIntTree n, IsAuxCertTree P t T → IsValidCertTree P t (pruneBlueLeaves T)
  | .leaf _, h => by simp [IsAuxCertTree] at h
  | .red x cs, h => by
      simp only [IsAuxCertTree] at h
      rcases h with ⟨hxP, hxH, hcard, hchildren, hbranches⟩
      simp only [pruneBlueLeaves, IsValidCertTree, pruneList_eq_map]
      refine ⟨hxP, hxH, hcard, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        exact pruneBlueLeaves_valid c (hchildren c hc)
      · intro J hJ h1 hle
        obtain ⟨⟨c₀, hc₀, hr₀⟩, ⟨c₁, hc₁, hr₁⟩⟩ := hbranches J hJ h1 hle
        exact ⟨⟨pruneBlueLeaves c₀, List.mem_map_of_mem hc₀, by rw [pruneBlueLeaves_root, hr₀]⟩,
               ⟨pruneBlueLeaves c₁, List.mem_map_of_mem hc₁, by rw [pruneBlueLeaves_root, hr₁]⟩⟩
  | .blue x cs, h => by
      simp only [IsAuxCertTree] at h
      rcases h with ⟨hxP, hxH, hne, hcases⟩
      unfold pruneBlueLeaves
      rcases hcases with hleaves | ⟨haux, hconv, hnotmem⟩
      · have hall : cs.all HalfIntTree.isLeaf = true := by
          rw [List.all_eq_true]
          intro c hc
          rcases hleaves c hc with ⟨y, rfl⟩
          rfl
        simp only [hall, ↓reduceIte, IsValidCertTree]
        exact ⟨hxP, hxH⟩
      · have hnotall : cs.all HalfIntTree.isLeaf = false := by
          cases cs with
          | nil => exact False.elim (hne rfl)
          | cons c rest =>
              have haux_c := haux c (List.mem_cons_self ..)
              cases c with
              | leaf _ => simp [IsAuxCertTree] at haux_c
              | red _ _ => simp [HalfIntTree.isLeaf]
              | blue _ _ => simp [HalfIntTree.isLeaf]
        simp only [hnotall, Bool.false_eq_true, ↓reduceIte, IsValidCertTree, pruneList_eq_map]
        have hmap_root : (cs.map pruneBlueLeaves).map HalfIntTree.root =
            cs.map HalfIntTree.root := by
          rw [List.map_map]
          refine List.map_congr_left fun c _ => pruneBlueLeaves_root c
        refine ⟨hxP, hxH, by simpa using hne, ?_, ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
          exact pruneBlueLeaves_valid c (haux c hc)
        · rw [hmap_root]; exact hconv
        · rw [hmap_root]; exact hnotmem

/-- **Universal Certificate-Tree Soundness (Equations (4) and (5)):** For any `t`-rounding closure
operator `C` (`t ≥ 1`) whose iterates on `P` remain convex inside `[0, 1]^n` and contract step by
step, every valid certificate tree `T` certifies `T.root ∈ C^{minRedCount T}(P)`. -/
theorem certTree_root_mem_iterClosure {n t : ℕ} (ht : 1 ≤ t)
    {C : Set (Fin n → ℚ) → Set (Fin n → ℚ)} {P : Set (Fin n → ℚ)}
    (hround : HasTRounding t C)
    (hprops : ∀ k, iterClosure C k P ⊆ unitCube n ∧ Convex ℚ (iterClosure C k P))
    (hstep : ∀ k, iterClosure C (k + 1) P ⊆ iterClosure C k P) :
    ∀ T : HalfIntTree n, IsValidCertTree P t T →
      T.root ∈ iterClosure C (minRedCount T) P
  | .leaf x, h => by
      simp only [IsValidCertTree] at h
      exact h.1
  | .red x cs, h => by
      simp only [IsValidCertTree] at h
      rcases h with ⟨_, hxH, hcard, hchildren, hbranches⟩
      let m := minRedCount.minRedCountList cs
      change x ∈ iterClosure C (1 + m) P
      rw [Nat.add_comm]
      refine hround (iterClosure C m P) (hprops m).1 (hprops m).2 x hxH hcard ?_
      intro J hJ h1 hle
      obtain ⟨⟨c₀, hc₀, hr₀⟩, ⟨c₁, hc₁, hr₁⟩⟩ := hbranches J hJ h1 hle
      have hm₀ : m ≤ minRedCount c₀ := minRedCountList_le_mem cs hc₀
      have hm₁ : m ≤ minRedCount c₁ := minRedCountList_le_mem cs hc₁
      have hmem₀ := certTree_root_mem_iterClosure ht hround hprops hstep c₀ (hchildren c₀ hc₀)
      have hmem₁ := certTree_root_mem_iterClosure ht hround hprops hstep c₁ (hchildren c₁ hc₁)
      rw [hr₀] at hmem₀
      rw [hr₁] at hmem₁
      exact ⟨iterClosure_antitone hstep hm₀ hmem₀, iterClosure_antitone hstep hm₁ hmem₁⟩
  | .blue x cs, h => by
      simp only [IsValidCertTree] at h
      rcases h with ⟨_, _, _, hchildren, hconv, _⟩
      let m := minRedCount.minRedCountList cs
      change x ∈ iterClosure C m P
      refine convexHull_min ?_ (hprops m).2 hconv
      intro y hy
      have hyList : y ∈ cs.map HalfIntTree.root := List.mem_toFinset.mp (Finset.mem_coe.mp hy)
      rcases List.mem_map.mp hyList with ⟨c, hc, rfl⟩
      have hmc : m ≤ minRedCount c := minRedCountList_le_mem cs hc
      have hmem := certTree_root_mem_iterClosure ht hround hprops hstep c (hchildren c hc)
      exact iterClosure_antitone hstep hmc hmem

/-- Certificate-tree soundness specialized to `tLatticeClosure t` (`t ≥ 1`). -/
theorem certTree_root_mem_tLatticeClosure {n t : ℕ} (ht : 1 ≤ t) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P)
    {T : HalfIntTree n} (hT : IsValidCertTree P t T) :
    T.root ∈ iterClosure (tLatticeClosure t) (minRedCount T) P :=
  certTree_root_mem_iterClosure ht (theorem3_tLatticeClosure_hasTRounding ht)
    (fun k =>
      let p := iterClosure_tLatticeClosure_props t hPsub hPconv k
      ⟨p.2.2.1, p.1⟩)
    (iterClosure_tLatticeClosure_step t hPsub hPconv) T hT

/-- Certificate-tree soundness specialized to `tSplitClosure t` (`t ≥ 1`). -/
theorem certTree_root_mem_tSplitClosure {n t : ℕ} (ht : 1 ≤ t) {P : Set (Fin n → ℚ)}
    (hPsub : P ⊆ unitCube n) (hPconv : Convex ℚ P)
    {T : HalfIntTree n} (hT : IsValidCertTree P t T) :
    T.root ∈ iterClosure (tSplitClosure t) (minRedCount T) P :=
  iterClosure_tLatticeClosure_subset_tSplitClosure t (minRedCount T) P
    (certTree_root_mem_tLatticeClosure ht hPsub hPconv hT)

/-! ### `[DD21-E7]` Refutation of Existential-Path Wording & Figure 1 Witness -/

/-- Counterexample polytope `Q = [0, 1] × P_2 ⊆ [0, 1]^3` used to refute the existential-path
certificate-tree claim. -/
def cylCroppedCube2 : Set (Fin 3 → ℚ) :=
  {x ∈ unitCube 3 |
    (1 / 2 : ℚ) ≤ x 1 + x 2 ∧
    (1 / 2 : ℚ) ≤ x 1 + (1 - x 2) ∧
    (1 / 2 : ℚ) ≤ (1 - x 1) + x 2 ∧
    (1 / 2 : ℚ) ≤ (1 - x 1) + (1 - x 2)}

/-- `cylCroppedCube2` has empty second `1`-lattice closure (`1LC^2(Q) = ∅`). -/
theorem cylCroppedCube2_iter2_tLatticeClosure_empty :
    iterClosure (tLatticeClosure 1) 2 cylCroppedCube2 = ∅ := by
  -- Step 1: Every point in `1LC(Q)` satisfies `x 1 = 1/2` and `x 2 = 1/2`.
  have hstep1 : ∀ x ∈ tLatticeClosure 1 cylCroppedCube2,
      x 1 = (1 / 2 : ℚ) ∧ x 2 = (1 / 2 : ℚ) := by
    intro x hx
    -- Disjunction `π₁ = (0, 1, 1)`: on `Q`, `1/2 ≤ x 1 + x 2 ≤ 3/2`, so integer value forces `= 1`.
    let π₁ : Fin 1 → Fin 3 → ℤ := fun _ => ![0, 1, 1]
    have hx1 : x ∈ latticeDisjunction 1 cylCroppedCube2 π₁ := (Set.mem_iInter.mp hx) π₁
    have hsum1 : x 1 + x 2 = 1 := by
      have hconv : Convex ℚ {y : Fin 3 → ℚ | y 1 + y 2 = 1} := by
        intro u hu v hv a b _ _ hab
        change (a * u 1 + b * v 1) + (a * u 2 + b * v 2) = 1
        have hu' : u 1 + u 2 = 1 := hu
        have hv' : v 1 + v 2 = 1 := hv
        calc
          (a * u 1 + b * v 1) + (a * u 2 + b * v 2)
              = a * (u 1 + u 2) + b * (v 1 + v 2) := by ring
          _ = a * 1 + b * 1 := by rw [hu', hv']
          _ = 1 := by linarith
      refine convexHull_min ?_ hconv hx1
      rintro y ⟨hyQ, hyInt⟩
      rcases hyInt 0 with ⟨z, hz⟩
      have hdot : intDot (π₁ 0) y = y 1 + y 2 := by
        simp [intDot, π₁, Fin.sum_univ_three]
      rw [hdot] at hz
      have hlo : (1 / 2 : ℚ) ≤ (z : ℚ) := by rw [← hz]; exact hyQ.2.1
      have hhi : (z : ℚ) ≤ (3 / 2 : ℚ) := by rw [← hz]; linarith [hyQ.2.2.2.2]
      have hz1 : z = 1 := by
        have h1 : (1 : ℤ) ≤ 2 * z := by
          have : ((1 : ℤ) : ℚ) ≤ ((2 * z : ℤ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        have h2 : 2 * z ≤ (3 : ℤ) := by
          have : ((2 * z : ℤ) : ℚ) ≤ ((3 : ℤ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        omega
      change y 1 + y 2 = 1
      rw [hz, hz1]
      norm_num
    -- Disjunction `π₂ = (0, 1, -1)`: on `Q`, `-1/2 ≤ x 1 - x 2 ≤ 1/2`, so integer forces `= 0`.
    let π₂ : Fin 1 → Fin 3 → ℤ := fun _ => ![0, 1, -1]
    have hx2 : x ∈ latticeDisjunction 1 cylCroppedCube2 π₂ := (Set.mem_iInter.mp hx) π₂
    have hdiff0 : x 1 - x 2 = 0 := by
      have hconv : Convex ℚ {y : Fin 3 → ℚ | y 1 - y 2 = 0} := by
        intro u hu v hv a b _ _ _
        change (a * u 1 + b * v 1) - (a * u 2 + b * v 2) = 0
        have hu' : u 1 - u 2 = 0 := hu
        have hv' : v 1 - v 2 = 0 := hv
        calc
          (a * u 1 + b * v 1) - (a * u 2 + b * v 2)
              = a * (u 1 - u 2) + b * (v 1 - v 2) := by ring
          _ = 0 := by rw [hu', hv']; ring
      refine convexHull_min ?_ hconv hx2
      rintro y ⟨hyQ, hyInt⟩
      rcases hyInt 0 with ⟨z, hz⟩
      have hdot : intDot (π₂ 0) y = y 1 - y 2 := by
        simp [intDot, π₂, Fin.sum_univ_three]
        ring
      rw [hdot] at hz
      have hlo : -(1 / 2 : ℚ) ≤ (z : ℚ) := by rw [← hz]; linarith [hyQ.2.2.1]
      have hhi : (z : ℚ) ≤ (1 / 2 : ℚ) := by rw [← hz]; linarith [hyQ.2.2.2.1]
      have hz0 : z = 0 := by
        have h1 : (-1 : ℤ) ≤ 2 * z := by
          have : ((-1 : ℤ) : ℚ) ≤ ((2 * z : ℤ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        have h2 : 2 * z ≤ (1 : ℤ) := by
          have : ((2 * z : ℤ) : ℚ) ≤ ((1 : ℤ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        omega
      change y 1 - y 2 = 0
      rw [hz, hz0]
      norm_num
    constructor <;> linarith
  -- Step 2: Disjunction `π₃ = (0, 1, 0)` on `1LC(Q)` has empty feasible set since `y 1 = 1/2 ∉ ℤ`.
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  let π₃ : Fin 1 → Fin 3 → ℤ := fun _ => ![0, 1, 0]
  have hx3 : x ∈ latticeDisjunction 1 (tLatticeClosure 1 cylCroppedCube2) π₃ :=
    (Set.mem_iInter.mp hx) π₃
  have hemp : {y ∈ tLatticeClosure 1 cylCroppedCube2 |
      ∀ j : Fin 1, IsIntVal (intDot (π₃ j) y)} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy1 hyInt
    rcases hyInt 0 with ⟨z, hz⟩
    have hdot : intDot (π₃ 0) y = y 1 := by simp [intDot, π₃, Fin.sum_univ_three]
    rw [hdot, (hstep1 y hy1).1] at hz
    have h2 : (1 : ℤ) = 2 * z := by
      have : ((1 : ℤ) : ℚ) = ((2 * z : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  unfold latticeDisjunction at hx3
  rw [hemp, convexHull_empty] at hx3
  exact Set.notMem_empty _ hx3

/-- Explicit valid `t = 1` certificate tree on `Q = [0, 1] × P_2` rooted at `(1/2, 1/2, 1/2)`
having a root-to-leaf path with `2` red steps (`maxRedCount = 2`) while `minRedCount = 1`. -/
def existentialCounterexampleTree : HalfIntTree 3 :=
  .red (allHalf 3)
    [ .red ![0, 1 / 2, 1 / 2]
        [ .leaf ![0, 0, 1 / 2], .leaf ![0, 1, 1 / 2],
          .leaf ![0, 1 / 2, 0], .leaf ![0, 1 / 2, 1] ],
      .leaf ![1, 1 / 2, 1 / 2],
      .leaf ![1 / 2, 0, 1 / 2],
      .leaf ![1 / 2, 1, 1 / 2],
      .leaf ![1 / 2, 1 / 2, 0],
      .leaf ![1 / 2, 1 / 2, 1] ]

/-- **`[DD21-E7]` Refutation of Existential-Path Certificate-Tree Wording:**
`existentialCounterexampleTree` is a valid `t = 1` certificate tree for `Q = [0, 1] × P_2` rooted
at `(1/2, 1/2, 1/2)` with `maxRedCount = 2` (so there EXISTS a root-to-leaf path with `2` red
steps), yet `minRedCount = 1` and `(1/2, 1/2, 1/2) ∉ 1LC^2(Q)` (indeed `1LC^2(Q) = ∅`). -/
theorem existential_path_certTree_unsound :
    IsValidCertTree cylCroppedCube2 1 existentialCounterexampleTree ∧
    maxRedCount existentialCounterexampleTree = 2 ∧
    minRedCount existentialCounterexampleTree = 1 ∧
    allHalf 3 ∉ iterClosure (tLatticeClosure 1) 2 cylCroppedCube2 := by
  have hmemQ : ∀ v : Fin 3 → ℚ,
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      (1 / 2 : ℚ) ≤ v 1 + v 2 →
      (1 / 2 : ℚ) ≤ v 1 + (1 - v 2) →
      (1 / 2 : ℚ) ≤ (1 - v 1) + v 2 →
      (1 / 2 : ℚ) ≤ (1 - v 1) + (1 - v 2) →
      v ∈ cylCroppedCube2 := fun v h0 h1 h2 h3 h4 => ⟨h0, h1, h2, h3, h4⟩
  have hhalf_vec : ∀ a b c : ℚ,
      (a = 0 ∨ a = 1 / 2 ∨ a = 1) →
      (b = 0 ∨ b = 1 / 2 ∨ b = 1) →
      (c = 0 ∨ c = 1 / 2 ∨ c = 1) →
      IsHalfIntegral ![a, b, c] := by
    intro a b c ha hb hc i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hvalid : IsValidCertTree cylCroppedCube2 1 existentialCounterexampleTree := by
    unfold existentialCounterexampleTree
    simp only [IsValidCertTree]
    refine ⟨?_, allHalf_isHalfIntegral 3, ?_, ?_, ?_⟩
    · refine hmemQ _ (allHalf_isHalfIntegral 3).mem_unitCube ?_ ?_ ?_ ?_ <;>
        simp [allHalf] <;> norm_num
    · rw [fracSupport_allHalf, Finset.card_univ, Fintype.card_fin]; omega
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · -- Inner red node `![0, 1/2, 1/2]`
        simp only [IsValidCertTree]
        have hH0 : IsHalfIntegral (![0, 1 / 2, 1 / 2] : Fin 3 → ℚ) :=
          hhalf_vec 0 (1 / 2) (1 / 2) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
        have hE0 : fracSupport (![0, 1 / 2, 1 / 2] : Fin 3 → ℚ) = {1, 2} := by
          ext i
          fin_cases i <;> simp [mem_fracSupport]
        refine ⟨hmemQ _ hH0.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num),
          hH0, by rw [hE0]; decide, ?_, ?_⟩
        · intro d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · simp only [IsValidCertTree]
            have hH := hhalf_vec 0 0 (1 / 2) (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
            exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num),
              hH⟩
          · simp only [IsValidCertTree]
            have hH := hhalf_vec 0 1 (1 / 2) (Or.inl rfl) (Or.inr (Or.inr rfl))
              (Or.inr (Or.inl rfl))
            exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num),
              hH⟩
          · simp only [IsValidCertTree]
            have hH := hhalf_vec 0 (1 / 2) 0 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)
            exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num),
              hH⟩
          · simp only [IsValidCertTree]
            have hH := hhalf_vec 0 (1 / 2) 1 (Or.inl rfl) (Or.inr (Or.inl rfl))
              (Or.inr (Or.inr rfl))
            exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num),
              hH⟩
        · intro J hJ h1 hle
          have hcard1 : J.card = 1 := by omega
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
          have hj : j ∈ ({1, 2} : Finset (Fin 3)) := hE0 ▸ hJ (Finset.mem_singleton_self j)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · constructor
            · refine ⟨.leaf ![0, 0, 1 / 2], by simp, ?_⟩
              funext i; fin_cases i <;> simp [HalfIntTree.root, roundDown]
            · refine ⟨.leaf ![0, 1, 1 / 2], by simp, ?_⟩
              funext i; fin_cases i <;> simp [HalfIntTree.root, roundUp]
          · constructor
            · refine ⟨.leaf ![0, 1 / 2, 0], by simp, ?_⟩
              funext i; fin_cases i <;> simp [HalfIntTree.root, roundDown]
            · refine ⟨.leaf ![0, 1 / 2, 1], by simp, ?_⟩
              funext i; fin_cases i <;> simp [HalfIntTree.root, roundUp]
      · simp only [IsValidCertTree]
        have hH := hhalf_vec 1 (1 / 2) (1 / 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
          (Or.inr (Or.inl rfl))
        exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num), hH⟩
      · simp only [IsValidCertTree]
        have hH := hhalf_vec (1 / 2) 0 (1 / 2) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          (Or.inr (Or.inl rfl))
        exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num), hH⟩
      · simp only [IsValidCertTree]
        have hH := hhalf_vec (1 / 2) 1 (1 / 2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          (Or.inr (Or.inl rfl))
        exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num), hH⟩
      · simp only [IsValidCertTree]
        have hH := hhalf_vec (1 / 2) (1 / 2) 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
          (Or.inl rfl)
        exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num), hH⟩
      · simp only [IsValidCertTree]
        have hH := hhalf_vec (1 / 2) (1 / 2) 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr rfl))
        exact ⟨hmemQ _ hH.mem_unitCube (by norm_num) (by norm_num) (by norm_num) (by norm_num), hH⟩
    · intro J _ h1 hle
      have hcard1 : J.card = 1 := by omega
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
      fin_cases j
      · constructor
        · refine ⟨.red ![0, 1 / 2, 1 / 2]
            [ .leaf ![0, 0, 1 / 2], .leaf ![0, 1, 1 / 2],
              .leaf ![0, 1 / 2, 0], .leaf ![0, 1 / 2, 1] ], by simp, ?_⟩
          funext i; fin_cases i <;> simp [HalfIntTree.root, roundDown, allHalf]
        · refine ⟨.leaf ![1, 1 / 2, 1 / 2], by simp, ?_⟩
          funext i; fin_cases i <;> simp [HalfIntTree.root, roundUp, allHalf]
      · constructor
        · refine ⟨.leaf ![1 / 2, 0, 1 / 2], by simp, ?_⟩
          funext i; fin_cases i <;> simp [HalfIntTree.root, roundDown, allHalf]
        · refine ⟨.leaf ![1 / 2, 1, 1 / 2], by simp, ?_⟩
          funext i; fin_cases i <;> simp [HalfIntTree.root, roundUp, allHalf]
      · constructor
        · refine ⟨.leaf ![1 / 2, 1 / 2, 0], by simp, ?_⟩
          funext i; fin_cases i <;> simp [HalfIntTree.root, roundDown, allHalf]
        · refine ⟨.leaf ![1 / 2, 1 / 2, 1], by simp, ?_⟩
          funext i; fin_cases i <;> simp [HalfIntTree.root, roundUp, allHalf]
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · decide
  · decide
  · rw [cylCroppedCube2_iter2_tLatticeClosure_empty]
    exact Set.notMem_empty _

/-- Exact 4D tree depicted in Dash–Dubey Figure 1 (p. 10), rooted at `(1/2, 1/2, 1/2, 1/2)`
with three blue children `(1, 0, 1/2, 1/2)`, `(0, 1, 1, 1/2)`, and `(0, 1, 0, 1/2)`. -/
def fig1Tree : HalfIntTree 4 :=
  .blue (allHalf 4)
    [ .red ![1, 0, 1 / 2, 1 / 2]
        [ .red ![1, 0, 0, 1 / 2] [.leaf ![1, 0, 0, 0], .leaf ![1, 0, 0, 1]],
          .leaf ![1, 0, 1, 1 / 2],
          .leaf ![1, 0, 1 / 2, 0],
          .red ![1, 0, 1 / 2, 1] [.leaf ![1, 0, 0, 1], .leaf ![1, 0, 1, 1]] ],
      .red ![0, 1, 1, 1 / 2] [.leaf ![0, 1, 1, 0], .leaf ![0, 1, 1, 1]],
      .red ![0, 1, 0, 1 / 2] [.leaf ![0, 1, 0, 0], .leaf ![0, 1, 0, 1]] ]

/-- **`[DD21-E7]` Figure 1 Depth Audit:** The tree in Dash–Dubey Figure 1 has `maxRedCount = 2`
(along `(1/2,1/2,1/2,1/2) → (1,0,1/2,1/2) → (1,0,0,1/2) → (1,0,0,0)`), but `minRedCount = 1`
(along `(1/2,1/2,1/2,1/2) → (0,1,1,1/2) → (0,1,1,0)`), so it only certifies `prank ≥ 1`, not `2`. -/
theorem fig1Tree_minRedCount_eq_one_and_maxRedCount_eq_two :
    minRedCount fig1Tree = 1 ∧ maxRedCount fig1Tree = 2 := by
  constructor <;> decide

end PNP.DashD21CroppedCubeAndTseitinCertCore
