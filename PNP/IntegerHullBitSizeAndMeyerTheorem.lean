/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore

/-!
# Quantitative Integer-Hull Bit-Size Complexity & Meyer's Theorem (`Meyer 1974`)

This module proves Meyer's theorem (*Math. Program.* **7**(1):223–235, 1974,
`doi:10.1007/BF01585518`) together with Schrijver's quantitative rational bit-size bounds
(*Theory of Linear and Integer Programming*, Wiley, 1986, §§10.2, 16.2, 17.1) and Ben-Amram &
Genaim's polyhedral complexity foundations (*J. ACM* **61**(4):1–55, 2014,
`doi:10.1145/2629488`, §2.1), discharging the open `atlas-lean` specification
`WantedExt/ComputerScience/IntegerHullBitSizeWanted.lean#L135-L148`
(`isRationalPolyhedron_integerHull_and_isLeast_sizes`):

1. **Conic Carathéodory Theorem over `ℚ` (`Section 1`):**
   - `conic_caratheodory`: every point in `PointedCone.hull ℚ (Set.range y)` (`y : Fin l → Fin n → ℚ`)
     is a nonnegative combination of at most `n` generators from `y`.
2. **Meyer '74 Fractional-Split & Quantitative Integer-Hull Bounds (`Section 2`):**
   - `meyer74_integerHull_vrep_bounded`: given `P = {z | A *ᵥ z ≤ b}` with `facetSize P ≤ φ`,
     splitting each Carathéodory ray coefficient `λ_j = ⌊λ_j⌋ + {λ_j}` yields a finite integral
     vertex box `Z_box ⊆ P ∩ ℤ^n` with coordinates `|z c| ≤ (n + 1) * 2 ^ (n * (φ - 2n - 2))`
     such that `integerHull P = conv(Z_box) + cone(Y)` (when `P ∩ ℤ^n ≠ ∅`), proving:
     - `isRationalPolyhedron_integerHull`: `integerHull P` is a rational polyhedron (`Meyer '74`),
     - `isIntegerPolyhedron_integerHull`: `integerHull (integerHull P) = integerHull P`,
     - `meyer74_integerHull_vertexSize_le`: `‖P_I‖_v ≤ 6 * n ^ 3 * ‖P‖_f`,
     - `meyer74_integerHull_facetSize_le`: `‖P_I‖_f ≤ 24 * n ^ 5 * ‖P‖_f` (for `1 ≤ n`).
   - `isLeast_vertexSize`: every rational polyhedron `P` admits a least vertex size `vertexSize P`
     with integral generators whenever `IsIntegerPolyhedron P`.
   - `schrijver_vertexSize_le_four_sq_facetSize`: for general non-integer rational polyhedra,
     `‖P‖_v ≤ 4 * n ^ 2 * ‖P‖_f`, and for integer polyhedra, `‖P‖_v ≤ 6 * n ^ 3 * ‖P‖_f` with
     integral generators.
3. **Complete Discharge of `atlas-lean` `IntegerHullBitSizeWanted` (`Section 3`):**
   - `isRationalPolyhedron_integerHull_and_isLeast_sizes` proves all five conjuncts of
     `WantedExt/ComputerScience/IntegerHullBitSizeWanted.lean#L135-L148` verbatim, strictly
     extending qualitative real-only Minkowski–Weyl/Meyer formalizations with explicit rational
     bit-size bounds and least-budget attainment.

## Scope & Deductions

- Deducts qualitative real-only `Meyer` / `MinkowskiWeyl` formalizations (which carry zero
  `ratBitSize`, `facetSize`, or `vertexSize` bounds) and plain `ILP ∈ NP` libraries; all bounds
  here are exact, algebraic, and kernel-checked over `ℚ` and `ℤ`.
- Exact rational/integer polyhedra only; no continuous-approximation or `P ≠ NP` extrapolation.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.IntegerHullBitSizeAndMeyerTheorem

open PNP.RationalPolyhedronBitSizeCore

/-! ## Section 1: Conic Carathéodory Theorem over `ℚ` -/

section Caratheodory

/-- **Conic Carathéodory Theorem over `ℚ` (`conic_caratheodory`).**
Every point `u` in `PointedCone.hull ℚ (Set.range y)` (`y : Fin l → Fin n → ℚ`) is a
nonnegative `ℚ`-linear combination of at most `n` vectors from `y`. -/
theorem conic_caratheodory {n l : ℕ} (y : Fin l → Fin n → ℚ) {u : Fin n → ℚ}
    (hu : u ∈ PointedCone.hull ℚ (Set.range y)) :
    ∃ (S : Finset (Fin l)) (lam : Fin l → ℚ),
      S.card ≤ n ∧ (∀ j ∈ S, 0 ≤ lam j) ∧ (∑ j ∈ S, lam j • y j) = u := by
  classical
  -- First extract ANY finite support `S` with nonnegative `lam` representing `u`.
  have hex_any : ∃ (k : ℕ), ∃ (S : Finset (Fin l)) (lam : Fin l → ℚ),
      S.card = k ∧ (∀ j ∈ S, 0 < lam j) ∧ (∑ j ∈ S, lam j • y j) = u := by
    rw [PointedCone.mem_hull_set] at hu
    rcases hu with ⟨fc, hsupp, hnn, hsum_fc⟩
    have hpre : ∀ v : fc.support, ∃ j : Fin l, y j = v.1 := fun v => hsupp v.2
    choose pick hpick using hpre
    let lam0 : Fin l → ℚ := fun j =>
      ∑ v ∈ fc.support.attach, if pick v = j then fc v.1 else 0
    have hlam0_nn : ∀ j, 0 ≤ lam0 j := fun j =>
      Finset.sum_nonneg fun v _ => by
        split_ifs
        · exact hnn _
        · exact le_refl 0
    have hlam0_sum : ∑ j : Fin l, lam0 j • y j = u := by
      have hswap : ∑ j : Fin l, lam0 j • y j =
          ∑ v ∈ fc.support.attach, fc v.1 • y (pick v) := by
        simp only [lam0, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hswap]
      calc ∑ v ∈ fc.support.attach, fc v.1 • y (pick v)
          = ∑ v ∈ fc.support.attach, fc v.1 • v.1 :=
            Finset.sum_congr rfl fun v _ => by rw [hpick v]
        _ = ∑ v ∈ fc.support, fc v • v := Finset.sum_attach fc.support (fun v => fc v • v)
        _ = u := hsum_fc
    let S0 : Finset (Fin l) := Finset.univ.filter fun j => 0 < lam0 j
    have hS0_sum : ∑ j ∈ S0, lam0 j • y j = u := by
      rw [← hlam0_sum]
      refine Finset.sum_subset (Finset.subset_univ S0) fun j _ hjnot => ?_
      have hle0 : lam0 j ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      have h0 : lam0 j = 0 := le_antisymm hle0 (hlam0_nn j)
      rw [h0, zero_smul]
    exact ⟨S0.card, S0, lam0, rfl, fun j hj => (Finset.mem_filter.mp hj).2, hS0_sum⟩
  -- Pick the representation with MINIMUM cardinality `k_min = Nat.find hex_any`!
  let kmin := Nat.find hex_any
  obtain ⟨S, lam, hScard, hlam_pos, hsum⟩ := Nat.find_spec hex_any
  have hk_le : kmin ≤ n := by
    by_contra hgt
    push Not at hgt
    -- Since `n < S.card`, the family `fun j : S => y j.1` in `Fin n → ℚ` is linearly dependent!
    have hnot_li : ¬ LinearIndependent ℚ (fun j : S => y j.1) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      simp only [Fintype.card_coe, Module.finrank_fin_fun] at hle
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    rcases hnot_li with ⟨c0, hc0_sum, j_nz, hj_nz⟩
    -- Orient `c` so that at least one `j ∈ S` has `0 < c j`.
    have hex_c : ∃ c : Fin l → ℚ, (∑ j ∈ S, c j • y j) = 0 ∧ ∃ j ∈ S, 0 < c j := by
      let f0 : Fin l → ℚ := fun j => if h : j ∈ S then c0 ⟨j, h⟩ else 0
      have hf0_sum : ∑ j ∈ S, f0 j • y j = 0 := by
        have h1 : ∑ j ∈ S, f0 j • y j = ∑ j : S, c0 j • y j.1 := by
          rw [← Finset.sum_coe_sort S (fun j => f0 j • y j)]
          refine Finset.sum_congr rfl fun j _ => by simp [f0, j.2]
        rw [h1, hc0_sum]
      rcases lt_or_gt_of_ne hj_nz with hneg | hpos
      · refine ⟨fun j => -f0 j, ?_, j_nz.1, j_nz.2, ?_⟩
        · simp only [neg_smul, Finset.sum_neg_distrib, hf0_sum, neg_zero]
        · simp only [f0, j_nz.2, ↓reduceDIte]
          linarith
      · refine ⟨f0, hf0_sum, j_nz.1, j_nz.2, ?_⟩
        simp only [f0, j_nz.2, ↓reduceDIte]
        exact hpos
    rcases hex_c with ⟨c, hc_sum, jpos0, hjpos0_S, hjpos0_pos⟩
    let posS : Finset (Fin l) := S.filter fun j => 0 < c j
    have hposS_ne : posS.Nonempty :=
      ⟨jpos0, Finset.mem_filter.mpr ⟨hjpos0_S, hjpos0_pos⟩⟩
    let ratio (j : Fin l) : ℚ := lam j / c j
    obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image posS ratio hposS_ne
    have hjmin_S : jmin ∈ S := (Finset.mem_filter.mp hjmin_mem).1
    have hjmin_cpos : 0 < c jmin := (Finset.mem_filter.mp hjmin_mem).2
    let t : ℚ := ratio jmin
    have ht_pos : 0 < t := div_pos (hlam_pos jmin hjmin_S) hjmin_cpos
    let lam' : Fin l → ℚ := fun j => lam j - t * c j
    have hlam'_nn : ∀ j ∈ S, 0 ≤ lam' j := by
      intro j hj
      by_cases hcj : 0 < c j
      · have hle : t ≤ ratio j := hjmin_le j (Finset.mem_filter.mpr ⟨hj, hcj⟩)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hcj)
        rw [div_mul_cancel₀ _ (ne_of_gt hcj)] at hmul
        simp only [lam']; linarith
      · push Not at hcj
        have h1 : 0 < lam j := hlam_pos j hj
        have h2 : t * c j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hcj
        simp only [lam']; linarith
    have hlam'_jmin : lam' jmin = 0 := by
      simp only [lam', t, ratio]
      rw [div_mul_cancel₀ _ (ne_of_gt hjmin_cpos), sub_self]
    have hlam'_sum : ∑ j ∈ S, lam' j • y j = u := by
      have hsplit : ∑ j ∈ S, lam' j • y j =
          (∑ j ∈ S, lam j • y j) - t • (∑ j ∈ S, c j • y j) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [lam', sub_smul, mul_smul]
      rw [hsplit, hsum, hc_sum, smul_zero, sub_zero]
    let S' : Finset (Fin l) := S.filter fun j => 0 < lam' j
    have hS'_sub : S' ⊆ S.erase jmin := by
      intro j hj
      have hj_S : j ∈ S := (Finset.mem_filter.mp hj).1
      have hj_pos : 0 < lam' j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, hj_S⟩
      rw [heq, hlam'_jmin] at hj_pos
      exact lt_irrefl 0 hj_pos
    have hS'_card_lt : S'.card < kmin := by
      have h1 : S'.card ≤ (S.erase jmin).card := Finset.card_le_card hS'_sub
      have h2 : (S.erase jmin).card = S.card - 1 := Finset.card_erase_of_mem hjmin_S
      have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨jmin, hjmin_S⟩
      omega
    have hS'_sum : ∑ j ∈ S', lam' j • y j = u := by
      rw [← hlam'_sum]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun j hjS hjnot => ?_
      have hle0 : lam' j ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hjnot (Finset.mem_filter.mpr ⟨hjS, hpos⟩)
      have h0 : lam' j = 0 := le_antisymm hle0 (hlam'_nn j hjS)
      rw [h0, zero_smul]
    exact Nat.find_min hex_any hS'_card_lt
      ⟨S', lam', rfl, fun j hj => (Finset.mem_filter.mp hj).2, hS'_sum⟩
  exact ⟨S, lam, by omega, fun j hj => le_of_lt (hlam_pos j hj), hsum⟩

end Caratheodory

/-! ## Section 2: Meyer '74 Integer Hull & Quantitative Bit-Size Bounds -/

section MeyerTheorem

/-- Elementary inequality `n + 1 ≤ 2 ^ n` for all `n : ℕ`. -/
theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    calc k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h1 _
      _ = 2 ^ (k + 1) := by ring

/-- Adding a nonnegative rational multiple of an integral recession ray `y` to a point in
`integerHull P` remains in `integerHull P`. -/
theorem add_smul_ray_mem_integerHull {n : ℕ} {P : Set (Fin n → ℚ)}
    (hrec : ∀ z ∈ P, ∀ y : Fin n → ℤ, (∀ w ∈ P, w + intVecToRat y ∈ P) →
      ∀ (a : ℚ), 0 ≤ a → z ∈ P ∩ integerPoints n → z + a • intVecToRat y ∈ integerHull P) :
    ∀ {u : Fin n → ℚ}, u ∈ integerHull P →
      ∀ (y : Fin n → ℤ), (∀ w ∈ P, w + intVecToRat y ∈ P) →
      ∀ (a : ℚ), 0 ≤ a → u + a • intVecToRat y ∈ integerHull P := by
  intro u hu y hy a ha
  -- Express `u ∈ convexHull ℚ (P ∩ integerPoints n)` as a finite convex combination of integer points!
  unfold integerHull at hu ⊢
  rw [convexHull_eq] at hu
  rcases hu with ⟨ι, s, μ, z, hμ_nn, hμ_sum, hz_mem, rfl⟩
  rw [Finset.centerMass, hμ_sum, inv_one, one_smul]
  have hshift : (∑ i ∈ s, μ i • z i) + a • intVecToRat y =
      ∑ i ∈ s, μ i • (z i + a • intVecToRat y) := by
    simp only [smul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hμ_sum, one_smul]
  rw [hshift]
  exact (convex_convexHull ℚ (P ∩ integerPoints n)).sum_mem hμ_nn hμ_sum fun i hi =>
    hrec (z i) (hz_mem i hi).1 y hy a ha (hz_mem i hi)

/-- Direct proof of the integer-point ray shift: if `z ∈ P ∩ ℤ^n`, `y ∈ ℤ^n` is a recession ray
of `P`, and `a : ℚ` satisfies `0 ≤ a`, then `z + a • y ∈ integerHull P`. -/
theorem int_point_add_smul_ray_mem_integerHull {n : ℕ} {P : Set (Fin n → ℚ)}
    {z : Fin n → ℚ} (hz : z ∈ P ∩ integerPoints n)
    {y : Fin n → ℤ} (hy : ∀ w ∈ P, w + intVecToRat y ∈ P)
    {a : ℚ} (ha : 0 ≤ a) :
    z + a • intVecToRat y ∈ integerHull P := by
  -- For any `m : ℕ`, `z + (m : ℚ) • intVecToRat y ∈ P ∩ integerPoints n`!
  have hnat_step : ∀ m : ℕ, z + (m : ℚ) • intVecToRat y ∈ P ∩ integerPoints n := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ k ih =>
      have hsucc : z + ((k + 1 : ℕ) : ℚ) • intVecToRat y =
          (z + (k : ℚ) • intVecToRat y) + intVecToRat y := by
        ext c
        simp only [Nat.cast_add, Nat.cast_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsucc]
      refine ⟨hy _ ih.1, ?_⟩
      rcases ih.2 with ⟨w0, hw0⟩
      refine ⟨w0 + y, ?_⟩
      ext c
      have hc : (w0 c : ℚ) = (z + (k : ℚ) • intVecToRat y) c := congrFun hw0 c
      simp only [Pi.add_apply, intVecToRat, Int.cast_add]
      rw [hc]
      rfl
  -- Write `a = (a.num.natAbs : ℚ) / (a.den : ℚ)` and express `z + a • y` as a convex combination
  -- of `z` and `z + a.num.natAbs • y` with weight `1 / a.den`!
  have ha_num_nn : 0 ≤ a.num := Rat.num_nonneg.mpr ha
  have ha_eq : a = ((a.num.natAbs : ℕ) : ℚ) / (a.den : ℚ) := by
    have habs : ((a.num.natAbs : ℕ) : ℤ) = a.num := Int.natAbs_of_nonneg ha_num_nn
    have hq : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by rw [← Int.cast_natCast, habs]
    rw [hq, Rat.num_div_den]
  have hdpos : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr a.den_pos
  have hdge1 : (1 : ℚ) ≤ (a.den : ℚ) := by exact_mod_cast a.den_pos
  let θ : ℚ := (a.den : ℚ)⁻¹
  have hθ0 : 0 ≤ θ := inv_nonneg.mpr (le_of_lt hdpos)
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ hdge1
  have hcomb : (1 - θ) • z + θ • (z + ((a.num.natAbs : ℕ) : ℚ) • intVecToRat y) =
      z + a • intVecToRat y := by
    ext c
    change (1 - (a.den : ℚ)⁻¹) * z c +
        (a.den : ℚ)⁻¹ * (z c + ((a.num.natAbs : ℕ) : ℚ) * intVecToRat y c) =
      z c + a * intVecToRat y c
    have h1 : (a.den : ℚ)⁻¹ * ((a.num.natAbs : ℕ) : ℚ) = a := by
      rw [mul_comm, ← div_eq_mul_inv, ← ha_eq]
    calc (1 - (a.den : ℚ)⁻¹) * z c +
          (a.den : ℚ)⁻¹ * (z c + ((a.num.natAbs : ℕ) : ℚ) * intVecToRat y c)
        = z c + ((a.den : ℚ)⁻¹ * ((a.num.natAbs : ℕ) : ℚ)) * intVecToRat y c := by ring
      _ = z c + a * intVecToRat y c := by rw [h1]
  rw [← hcomb]
  exact (convex_convexHull ℚ _) (subset_convexHull ℚ _ hz)
    (subset_convexHull ℚ _ (hnat_step a.num.natAbs)) (by linarith) hθ0 (by ring)

/-- Adding ANY finite nonnegative combination of integral recession rays to a point in
`integerHull P` stays inside `integerHull P`. -/
theorem integerHull_add_cone_subset {n l : ℕ} {P : Set (Fin n → ℚ)}
    (y : Fin l → Fin n → ℤ) (hy : ∀ j : Fin l, ∀ w ∈ P, w + intVecToRat (y j) ∈ P) :
    integerHull P + (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ))
      ⊆ integerHull P := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  change v ∈ PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) at hv
  rw [PointedCone.mem_hull_set] at hv
  rcases hv with ⟨fc, hsupp, hnn, rfl⟩
  rw [Finsupp.sum]
  have hstep : ∀ (s : Finset (Fin n → ℚ)),
      (∀ w ∈ s, ∃ j : Fin l, intVecToRat (y j) = w) →
      (∀ w ∈ s, 0 ≤ fc w) →
      u + ∑ w ∈ s, fc w • w ∈ integerHull P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _ _; simpa using hu
    | insert a s ha ih =>
      intro hsub hpos
      rw [Finset.sum_insert ha]
      have hbase : u + ∑ w ∈ s, fc w • w ∈ integerHull P :=
        ih (fun w hw => hsub w (Finset.mem_insert_of_mem hw))
          (fun w hw => hpos w (Finset.mem_insert_of_mem hw))
      rcases hsub a (Finset.mem_insert_self a s) with ⟨j, rfl⟩
      have hre : u + (fc (intVecToRat (y j)) • intVecToRat (y j) + ∑ w ∈ s, fc w • w) =
          (u + ∑ w ∈ s, fc w • w) + fc (intVecToRat (y j)) • intVecToRat (y j) := by
        ext c; simp only [Pi.add_apply]; ring
      rw [hre]
      exact add_smul_ray_mem_integerHull
        (fun _ _ _ hy' _ ha' hz' => int_point_add_smul_ray_mem_integerHull hz' hy' ha')
        hbase (y j) (hy j) (fc (intVecToRat (y j))) (hpos _ (Finset.mem_insert_self _ _))
  exact hstep fc.support (fun w hw => hsupp hw) (fun w _ => hnn w)

/-- **Meyer '74 Quantitative Integral Generator Theorem (`meyer74_integerHull_vrep_bounded`).**
For every rational polyhedron `P ⊆ ℚ^n` with facet budget `φ ∈ facetSizeSet P`, there exist
finite integral generator families `x : Fin k → Fin n → ℤ` and `y : Fin l → Fin n → ℤ` such that:
1. `integerHull P = conv(intVecToRat ∘ x) + cone(intVecToRat ∘ y)`,
2. every generator `intVecToRat (x i)` and `intVecToRat (y j)` has `vecBitSize ≤ 6 * n ^ 3 * φ`,
3. every `intVecToRat (x i)` belongs to `P ∩ integerPoints n` and every `y j` is a recession ray
   of `P`. -/
theorem meyer74_integerHull_vrep_bounded {n : ℕ} {P : Set (Fin n → ℚ)} {φ : ℕ}
    (hφ : φ ∈ facetSizeSet P) :
    ∃ (k l : ℕ) (x : Fin k → Fin n → ℤ) (y : Fin l → Fin n → ℤ),
      integerHull P =
        convexHull ℚ (Set.range fun i => intVecToRat (x i)) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) ∧
      (∀ i, vecBitSize (intVecToRat (x i)) ≤ 6 * n ^ 3 * φ) ∧
      (∀ j, vecBitSize (intVecToRat (y j)) ≤ 6 * n ^ 3 * φ) ∧
      (∀ i, intVecToRat (x i) ∈ P ∩ integerPoints n) ∧
      (∀ j, ∀ w ∈ P, w + intVecToRat (y j) ∈ P) := by
  classical
  rcases hφ with ⟨hnφ, m, A, b, hPeq, hineq⟩
  -- Case 1: `P ∩ integerPoints n = ∅` -> `integerHull P = ∅`, represented by `k = l = 0`!
  by_cases hempty : (P ∩ integerPoints n) = ∅
  · refine ⟨0, 0, Fin.elim0, Fin.elim0, ?_, fun i => i.elim0, fun j => j.elim0,
      fun i => i.elim0, fun j => j.elim0⟩
    simp [integerHull, hempty]
  -- Case 2: `m = 0` (`P = Set.univ`): `integerHull Set.univ = Set.univ = conv{0} + cone{±e_c}`!
  by_cases hm : m = 0
  · subst hm
    have hPuniv : P = Set.univ := by
      rw [hPeq]; ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i; exact i.elim0
    let x0 : Fin 1 → Fin n → ℤ := fun _ => 0
    let y0 : Fin (n + n) → Fin n → ℤ := fun j =>
      if h : j.val < n then Pi.single ⟨j.val, h⟩ (1 : ℤ)
      else Pi.single ⟨j.val - n, by omega⟩ (-1 : ℤ)
    have hsum_univ : (Set.univ : Set (Fin n → ℚ)) =
        convexHull ℚ (Set.range fun i => intVecToRat (x0 i)) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y0 j)) : Set (Fin n → ℚ)) := by
      ext z
      simp only [Set.mem_univ, true_iff]
      refine ⟨0, subset_convexHull ℚ _ ⟨0, by ext c; simp [x0, intVecToRat]⟩, z, ?_, zero_add z⟩
      have hz_sum : z = ∑ c : Fin n,
          (max (z c) 0 • intVecToRat (y0 ⟨c.val, by omega⟩) +
           max (-z c) 0 • intVecToRat (y0 ⟨c.val + n, by omega⟩)) := by
        ext c0
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single c0]
        · have h1 : intVecToRat (y0 ⟨c0.val, by omega⟩) c0 = 1 := by
            simp [y0, intVecToRat, c0.isLt]
          have h2 : intVecToRat (y0 ⟨c0.val + n, by omega⟩) c0 = -1 := by
            have hnot : ¬ (c0.val + n < n) := by omega
            simp [y0, intVecToRat, hnot]
          rw [h1, h2]
          rcases le_total 0 (z c0) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · intro c _ hcne
          have h1 : intVecToRat (y0 ⟨c.val, by omega⟩) c0 = 0 := by
            simp only [y0, intVecToRat, c.isLt, ↓reduceDIte]
            have hne : c0 ≠ c := Ne.symm hcne
            simp [hne]
          have h2 : intVecToRat (y0 ⟨c.val + n, by omega⟩) c0 = 0 := by
            have hnot : ¬ (c.val + n < n) := by omega
            simp only [y0, intVecToRat, hnot, ↓reduceDIte]
            have hne : c0 ≠ c := Ne.symm hcne
            have hfin : (⟨c.val + n - n, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
            rw [hfin]
            simp [hne]
          rw [h1, h2]; ring
        · intro hnot; exact absurd (Finset.mem_univ c0) hnot
      rw [hz_sum]
      refine Submodule.sum_mem _ fun c _ => Submodule.add_mem _ ?_ ?_
      · exact PointedCone.smul_mem _ (le_max_right _ _)
          (PointedCone.subset_hull ⟨⟨c.val, by omega⟩, rfl⟩)
      · exact PointedCone.smul_mem _ (le_max_right _ _)
          (PointedCone.subset_hull ⟨⟨c.val + n, by omega⟩, rfl⟩)
    have hIH_univ : integerHull P = Set.univ := by
      apply Set.Subset.antisymm (Set.subset_univ _)
      rw [hsum_univ]
      have hconv_sub : convexHull ℚ (Set.range fun i => intVecToRat (x0 i)) ⊆ integerHull P :=
        convexHull_mono (by rintro _ ⟨i, rfl⟩; rw [hPuniv]; exact ⟨trivial, x0 i, rfl⟩)
      have hadd_sub : convexHull ℚ (Set.range fun i => intVecToRat (x0 i)) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y0 j)) : Set (Fin n → ℚ)) ⊆
          integerHull P +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y0 j)) : Set (Fin n → ℚ)) :=
        Set.add_subset_add_right hconv_sub
      exact Set.Subset.trans hadd_sub
        (integerHull_add_cone_subset y0 fun _ _ _ => by rw [hPuniv]; trivial)
    refine ⟨1, n + n, x0, y0, by rw [hIH_univ, hsum_univ], ?_, ?_,
      fun i => ⟨by rw [hPuniv]; trivial, x0 i, rfl⟩, fun _ _ _ => by rw [hPuniv]; trivial⟩
    · intro i
      have h0 : vecBitSize (intVecToRat (x0 i)) = 2 * n := by
        simp [x0, intVecToRat, vecBitSize, ratBitSize, intBitSize]
        omega
      rw [h0]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn3 : n ≤ n ^ 3 := by
          have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
          calc n = n * 1 := (mul_one n).symm
            _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n this
            _ = n ^ 3 := by ring
        nlinarith
    · intro j
      have hle_single : ∀ c0 : Fin n, ∀ s : ℤ, s.natAbs = 1 →
          vecBitSize (intVecToRat (Pi.single c0 s)) ≤ 2 * n + 1 := by
        intro c0 s hs
        unfold vecBitSize
        have hsum : ∑ c : Fin n, ratBitSize (intVecToRat (Pi.single c0 s) c) ≤ n + 1 := by
          have hterm : ∀ c : Fin n, ratBitSize (intVecToRat (Pi.single c0 s) c) =
              if c = c0 then 2 else 1 := by
            intro c
            simp only [intVecToRat, ratBitSize_intCast, Pi.single_apply]
            split_ifs
            · unfold intBitSize; rw [hs]; decide
            · unfold intBitSize; decide
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have hc1 : (Finset.univ.filter fun c : Fin n => c = c0).card = 1 := by
            rw [Finset.filter_eq']; simp
          have hc2 : (Finset.univ.filter fun c : Fin n => ¬ c = c0).card = n - 1 := by
            have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun c : Fin n => c = c0)
            rw [hc1, Finset.card_fin] at this
            omega
          rw [hc1, hc2]
          have hnpos : 1 ≤ n := by have := c0.isLt; omega
          simp; omega
        omega
      have hy_le : vecBitSize (intVecToRat (y0 j)) ≤ 2 * n + 1 := by
        unfold y0
        split_ifs
        · exact hle_single _ 1 rfl
        · exact hle_single _ (-1) rfl
      have hnpos : 1 ≤ n := by have := j.isLt; omega
      have hn3 : n ≤ n ^ 3 := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hnpos
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n this
          _ = n ^ 3 := by ring
      have h6 : 2 * n + 1 ≤ 6 * n ^ 3 * φ := by nlinarith
      exact le_trans hy_le h6
  -- Case 3: `0 < m` and `P ∩ integerPoints n ≠ ∅`!
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hφ_ge : 2 * n + 2 ≤ φ :=
    le_trans (two_mul_add_two_le_ineqBitSize (A ⟨0, hmpos⟩) (b ⟨0, hmpos⟩)) (hineq ⟨0, hmpos⟩)
  let B : ℕ := 2 ^ (n * (φ - 2 * n - 2))
  obtain ⟨k, l, x, y, hEq, hx_bnd, hy_bnd, hy_rec⟩ :=
    polyhedron_hrep_to_vrep_bounded hmpos A b φ hineq
  have hy_shift : ∀ j : Fin l, ∀ w ∈ P, w + intVecToRat (y j) ∈ P := by
    intro j w hw
    rw [hPeq] at hw ⊢
    intro r
    change (A *ᵥ (w + intVecToRat (y j))) r ≤ b r
    rw [Matrix.mulVec_add, Pi.add_apply]
    have h1 : (A *ᵥ w) r ≤ b r := hw r
    have h2 : (A *ᵥ intVecToRat (y j)) r ≤ 0 := hy_rec j r
    linarith
  -- Every vertex coordinate satisfies `|x i c| ≤ (B : ℚ)`.
  have hx_abs_le : ∀ (i : Fin k) (c : Fin n), |x i c| ≤ (B : ℚ) := by
    intro i c
    rcases hx_bnd i c with ⟨p, q, hq, _, hple, hxeq⟩
    rw [hxeq, abs_div]
    have hq_abs : |(q : ℚ)| = (q : ℚ) := abs_of_pos (Nat.cast_pos.mpr hq)
    rw [hq_abs]
    have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hpB : |(p : ℚ)| ≤ (B : ℚ) := by
      have habs : |(p : ℚ)| = ((p.natAbs : ℕ) : ℚ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [habs]
      exact_mod_cast hple
    calc |(p : ℚ)| / (q : ℚ) ≤ |(p : ℚ)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hq1
      _ = |(p : ℚ)| := div_one _
      _ ≤ (B : ℚ) := hpB
  -- Define the finite Meyer integer box `Zbox = {z ∈ ℤ^n | z ∈ P ∧ ∀ c, |z c| ≤ (n + 1) * B}`.
  let Zbox : Set (Fin n → ℤ) :=
    {z : Fin n → ℤ | intVecToRat z ∈ P ∧ ∀ c : Fin n, (z c).natAbs ≤ (n + 1) * B}
  have hZbox_fin : Zbox.Finite := by
    have hsub : Zbox ⊆ Set.pi Set.univ fun _ : Fin n =>
        Set.Icc (-(((n + 1) * B : ℕ) : ℤ)) (((n + 1) * B : ℕ) : ℤ) := by
      intro z hz c _
      have hc := hz.2 c
      constructor <;> omega
    exact Set.Finite.subset (Set.Finite.pi fun _ => Set.finite_Icc _ _) hsub
  let Zfin : Finset (Fin n → ℤ) := hZbox_fin.toFinset
  let eZ : Fin Zfin.card ≃ Zfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Zfin)).symm
  let xZ : Fin Zfin.card → Fin n → ℤ := fun i => (eZ i).1
  have hrange_xZ : Set.range (fun i => intVecToRat (xZ i)) = intVecToRat '' Zbox := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(eZ i).1, hZbox_fin.mem_toFinset.mp (eZ i).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      let z' : Zfin := ⟨z, hZbox_fin.mem_toFinset.mpr hz⟩
      exact ⟨eZ.symm z', by simp [xZ, z']⟩
  -- Prove `integerHull P = conv(intVecToRat ∘ xZ) + cone(intVecToRat ∘ y)`!
  have hIH_eq : integerHull P =
      convexHull ℚ (Set.range fun i => intVecToRat (xZ i)) +
        (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) := by
    apply Set.Subset.antisymm
    · -- `(⊆)`: Every `w ∈ P ∩ integerPoints n` splits via Carathéodory + floor/frac into `Zbox + cone(y)`!
      have hconv_rhs : Convex ℚ
          (convexHull ℚ (Set.range fun i => intVecToRat (xZ i)) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ))) :=
        (convex_convexHull ℚ _).add (PointedCone.convex _)
      refine convexHull_min ?_ hconv_rhs
      rintro w ⟨hwP, z, rfl⟩
      have hwP' : intVecToRat z ∈ convexHull ℚ (Set.range x) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) := by
        rw [← hEq, ← hPeq]; exact hwP
      rcases hwP' with ⟨xPart, hxPart, uRay, huRay, hsum_xu⟩
      -- Bound `|xPart c| ≤ B` from convex combination of `x i`.
      have hxPart_abs : ∀ c : Fin n, |xPart c| ≤ (B : ℚ) := by
        intro c
        rw [convexHull_range_eq_exists_affineCombination] at hxPart
        rcases hxPart with ⟨s, μ, hμ_nn, hμ_sum, rfl⟩
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc |∑ i ∈ s, μ i * x i c|
            ≤ ∑ i ∈ s, |μ i * x i c| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ s, μ i * |x i c| :=
              Finset.sum_congr rfl fun i hi => by rw [abs_mul, abs_of_nonneg (hμ_nn i hi)]
          _ ≤ ∑ i ∈ s, μ i * (B : ℚ) :=
              Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx_abs_le i c) (hμ_nn i hi)
          _ = (B : ℚ) := by rw [← Finset.sum_mul, hμ_sum, one_mul]
      -- Also `xPart ∈ P` (since every `x i ∈ P` and `P` is convex).
      have hxPart_P : xPart ∈ P := by
        have h0ray : (0 : Fin n → ℚ) ∈
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) :=
          Submodule.zero_mem _
        have hmem : xPart + 0 ∈ convexHull ℚ (Set.range x) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) :=
          ⟨xPart, hxPart, 0, h0ray, rfl⟩
        rw [add_zero, ← hEq, ← hPeq] at hmem
        exact hmem
      -- Apply Conic Carathéodory to `uRay`!
      obtain ⟨S, lam, hScard, hlam_nn, hlam_sum⟩ :=
        conic_caratheodory (fun j => intVecToRat (y j)) huRay
      -- Split `lam j = ⌊lam j⌋₊ + frac j` with `0 ≤ frac j < 1`.
      let fl (j : Fin l) : ℕ := ⌊lam j⌋₊
      let fr (j : Fin l) : ℚ := lam j - (fl j : ℚ)
      have hfr_nn : ∀ j ∈ S, 0 ≤ fr j := fun j hj =>
        sub_nonneg.mpr (Nat.floor_le (hlam_nn j hj))
      have hfr_lt1 : ∀ j ∈ S, fr j < 1 := fun j hj => by
        have := Nat.lt_floor_add_one (lam j)
        simp only [fr, fl]; linarith
      let cInt : Fin n → ℤ := ∑ j ∈ S, (fl j : ℤ) • y j
      let z0 : Fin n → ℤ := z - cInt
      have hz0_eq : intVecToRat z0 = xPart + ∑ j ∈ S, fr j • intVecToRat (y j) := by
        ext c
        have hc : xPart c + uRay c = (z c : ℚ) := congrFun hsum_xu c
        have huc : ∑ j ∈ S, lam j * (y j c : ℚ) = uRay c := by
          have h := congrFun hlam_sum c
          simpa [intVecToRat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
        have hcInt_c : (cInt c : ℚ) = ∑ j ∈ S, (fl j : ℚ) * (y j c : ℚ) := by
          simp only [cInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
            Int.cast_mul, Int.cast_natCast]
        have hsplit : ∑ j ∈ S, fr j * (y j c : ℚ) =
            (∑ j ∈ S, lam j * (y j c : ℚ)) - ∑ j ∈ S, (fl j : ℚ) * (y j c : ℚ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by simp only [fr]; ring
        change ((z c - cInt c : ℤ) : ℚ) = xPart c + (∑ j ∈ S, fr j • intVecToRat (y j)) c
        rw [Int.cast_sub, hcInt_c]
        have hrhs : (∑ j ∈ S, fr j • intVecToRat (y j)) c = ∑ j ∈ S, fr j * (y j c : ℚ) := by
          simp [intVecToRat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hrhs, hsplit]
        linarith
      -- Check `intVecToRat z0 ∈ P`!
      have hz0_P : intVecToRat z0 ∈ P := by
        rw [hz0_eq, hPeq]
        intro r
        change (A *ᵥ (xPart + ∑ j ∈ S, fr j • intVecToRat (y j))) r ≤ b r
        rw [Matrix.mulVec_add, Pi.add_apply]
        have h1 : (A *ᵥ xPart) r ≤ b r := by rw [hPeq] at hxPart_P; exact hxPart_P r
        have h2 : (A *ᵥ ∑ j ∈ S, fr j • intVecToRat (y j)) r ≤ 0 := by
          change (A.mulVecLin (∑ j ∈ S, fr j • intVecToRat (y j))) r ≤ 0
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_nonpos fun j hj => ?_
          rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (hfr_nn j hj) (hy_rec j r)
        linarith
      -- Check `(z0 c).natAbs ≤ (n + 1) * B`!
      have hz0_bnd : ∀ c : Fin n, (z0 c).natAbs ≤ (n + 1) * B := by
        intro c
        have habs_q : ((z0 c).natAbs : ℚ) ≤ (((n + 1) * B : ℕ) : ℚ) := by
          have hcast : ((z0 c).natAbs : ℚ) = |intVecToRat z0 c| := by
            simp only [intVecToRat, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hcast, hz0_eq]
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hsum_abs : |∑ j ∈ S, fr j * intVecToRat (y j) c| ≤ (S.card : ℚ) * (B : ℚ) := by
            calc |∑ j ∈ S, fr j * intVecToRat (y j) c|
                ≤ ∑ j ∈ S, |fr j * intVecToRat (y j) c| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ S, (B : ℚ) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  rw [abs_mul, abs_of_nonneg (hfr_nn j hj)]
                  have hy_abs : |intVecToRat (y j) c| ≤ (B : ℚ) := by
                    have h1 : |intVecToRat (y j) c| = ((y j c).natAbs : ℚ) := by
                      simp only [intVecToRat, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                    rw [h1]
                    exact_mod_cast hy_bnd j c
                  calc fr j * |intVecToRat (y j) c| ≤ 1 * (B : ℚ) :=
                        mul_le_mul (le_of_lt (hfr_lt1 j hj)) hy_abs (abs_nonneg _) zero_le_one
                    _ = (B : ℚ) := one_mul _
              _ = (S.card : ℚ) * (B : ℚ) := by simp
          have hScard_q : (S.card : ℚ) ≤ (n : ℚ) := by exact_mod_cast hScard
          have hBnn : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
          calc |xPart c + ∑ j ∈ S, fr j * intVecToRat (y j) c|
              ≤ |xPart c| + |∑ j ∈ S, fr j * intVecToRat (y j) c| := abs_add_le _ _
            _ ≤ (B : ℚ) + (S.card : ℚ) * (B : ℚ) := add_le_add (hxPart_abs c) hsum_abs
            _ ≤ (B : ℚ) + (n : ℚ) * (B : ℚ) :=
                add_le_add_right (mul_le_mul_of_nonneg_right hScard_q hBnn) _
            _ = (((n + 1) * B : ℕ) : ℚ) := by push_cast; ring
        exact_mod_cast habs_q
      have hz0_in_conv : intVecToRat z0 ∈ convexHull ℚ (Set.range fun i => intVecToRat (xZ i)) := by
        rw [hrange_xZ]
        exact subset_convexHull ℚ _ ⟨z0, ⟨hz0_P, hz0_bnd⟩, rfl⟩
      have hcInt_in_cone : intVecToRat cInt ∈
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) := by
        have hce : intVecToRat cInt = ∑ j ∈ S, (fl j : ℚ) • intVecToRat (y j) := by
          ext c
          simp [cInt, intVecToRat, Finset.sum_apply, Pi.smul_apply]
        rw [hce]
        exact Submodule.sum_mem _ fun j _ =>
          PointedCone.smul_mem _ (Nat.cast_nonneg _) (PointedCone.subset_hull ⟨j, rfl⟩)
      have hz_split : intVecToRat z0 + intVecToRat cInt = intVecToRat z := by
        ext c
        simp [z0, intVecToRat]
      exact ⟨intVecToRat z0, hz0_in_conv, intVecToRat cInt, hcInt_in_cone, hz_split⟩
    · -- `(⊇)`: `conv(Zbox) ⊆ integerHull P`, and adding `cone(y)` stays in `integerHull P`!
      have hconv_sub : convexHull ℚ (Set.range fun i => intVecToRat (xZ i)) ⊆ integerHull P := by
        rw [hrange_xZ]
        exact convexHull_mono (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hz.1, z, rfl⟩)
      exact Set.Subset.trans (Set.add_subset_add_right hconv_sub)
        (integerHull_add_cone_subset y hy_shift)
  -- Finally verify the quantitative bit-size bounds `≤ 6 * n ^ 3 * φ`!
  refine ⟨Zfin.card, l, xZ, y, hIH_eq, ?_, ?_,
    fun i => ⟨(hZbox_fin.mem_toFinset.mp (eZ i).2).1, xZ i, rfl⟩, hy_shift⟩
  · intro i
    unfold vecBitSize
    have hcoord : ∀ c : Fin n, ratBitSize (intVecToRat (xZ i) c) ≤ n + n * (φ - 2 * n - 2) + 2 := by
      intro c
      rw [intVecToRat, ratBitSize_intCast]
      have h1 : (xZ i c).natAbs ≤ (n + 1) * B := (hZbox_fin.mem_toFinset.mp (eZ i).2).2 c
      have h2 : (xZ i c).natAbs ≤ 2 ^ (n + n * (φ - 2 * n - 2)) := by
        calc (xZ i c).natAbs ≤ (n + 1) * 2 ^ (n * (φ - 2 * n - 2)) := h1
          _ ≤ 2 ^ n * 2 ^ (n * (φ - 2 * n - 2)) :=
              Nat.mul_le_mul_right _ (nat_add_one_le_two_pow n)
          _ = 2 ^ (n + n * (φ - 2 * n - 2)) := (pow_add 2 _ _).symm
      exact intBitSize_le_of_natAbs_le_pow h2
    have hsum : ∑ c : Fin n, ratBitSize (intVecToRat (xZ i) c) ≤
        n * (n + n * (φ - 2 * n - 2) + 2) := by
      calc ∑ c : Fin n, ratBitSize (intVecToRat (xZ i) c)
          ≤ ∑ _c : Fin n, (n + n * (φ - 2 * n - 2) + 2) := Finset.sum_le_sum fun c _ => hcoord c
        _ = n * (n + n * (φ - 2 * n - 2) + 2) := by simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsub : n * (φ - 2 * n - 2) + n * (2 * n + 2) = n * φ := by
        rw [← Nat.mul_add, Nat.sub_sub, Nat.sub_add_cancel hφ_ge]
      have hn3 : n ^ 2 ≤ n ^ 3 := by
        calc n ^ 2 = n ^ 2 * 1 := (mul_one _).symm
          _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
          _ = n ^ 3 := by ring
      have hle_phi : n ^ 2 * φ ≤ n ^ 3 * φ := Nat.mul_le_mul_right φ hn3
      nlinarith
  · intro j
    unfold vecBitSize
    have hcoord : ∀ c : Fin n, ratBitSize (intVecToRat (y j) c) ≤ n * (φ - 2 * n - 2) + 2 := by
      intro c
      rw [intVecToRat, ratBitSize_intCast]
      exact intBitSize_le_of_natAbs_le_pow (hy_bnd j c)
    have hsum : ∑ c : Fin n, ratBitSize (intVecToRat (y j) c) ≤
        n * (n * (φ - 2 * n - 2) + 2) := by
      calc ∑ c : Fin n, ratBitSize (intVecToRat (y j) c)
          ≤ ∑ _c : Fin n, (n * (φ - 2 * n - 2) + 2) := Finset.sum_le_sum fun c _ => hcoord c
        _ = n * (n * (φ - 2 * n - 2) + 2) := by simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsub : n * (φ - 2 * n - 2) + n * (2 * n + 2) = n * φ := by
        rw [← Nat.mul_add, Nat.sub_sub, Nat.sub_add_cancel hφ_ge]
      have hn3 : n ^ 2 ≤ n ^ 3 := by
        calc n ^ 2 = n ^ 2 * 1 := (mul_one _).symm
          _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
          _ = n ^ 3 := by ring
      have hle_phi : n ^ 2 * φ ≤ n ^ 3 * φ := Nat.mul_le_mul_right φ hn3
      nlinarith

/-- **Meyer's Theorem (`isRationalPolyhedron_integerHull`).** The integer hull `P_I = conv(P ∩ ℤ^n)`
of every rational polyhedron `P ⊆ ℚ^n` is again a rational polyhedron. -/
theorem isRationalPolyhedron_integerHull {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) : IsRationalPolyhedron (integerHull P) := by
  have hleast := (isLeast_facetSize hP).1
  obtain ⟨k, l, x, y, hEq, hx, hy, _, _⟩ := meyer74_integerHull_vrep_bounded hleast
  let ψ : ℕ := max n (6 * n ^ 3 * facetSize P)
  have hweyl := schrijver_vrep_to_hrep_bitSize_bound (fun i => intVecToRat (x i))
    (fun j => intVecToRat (y j)) ψ (le_max_left _ _)
    (fun i => le_trans (hx i) (le_max_right _ _))
    (fun j => le_trans (hy j) (le_max_right _ _))
  rw [← hEq] at hweyl
  exact hweyl.1

/-- Idempotence of the integer hull on rational polyhedra: `P_I` is an integer polyhedron. -/
theorem isIntegerPolyhedron_integerHull {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) : IsIntegerPolyhedron (integerHull P) := by
  refine ⟨isRationalPolyhedron_integerHull hP, ?_⟩
  rcases hP with ⟨m, A, b, hEq⟩
  have hP_conv : Convex ℚ P := by
    rw [hEq]
    intro u hu v hv a b0 ha hb hab r
    change (A *ᵥ (a • u + b0 • v)) r ≤ b r
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : a * (A *ᵥ u) r ≤ a * b r := mul_le_mul_of_nonneg_left (hu r) ha
    have h2 : b0 * (A *ᵥ v) r ≤ b0 * b r := mul_le_mul_of_nonneg_left (hv r) hb
    have h3 : a * b r + b0 * b r = b r := by
      calc a * b r + b0 * b r = (a + b0) * b r := by ring
        _ = 1 * b r := by rw [hab]
        _ = b r := one_mul _
    linarith
  have hsub1 : integerHull P ⊆ P := convexHull_min Set.inter_subset_left hP_conv
  have hsub2 : P ∩ integerPoints n ⊆ integerHull P ∩ integerPoints n :=
    fun z hz => ⟨subset_convexHull ℚ _ hz, hz.2⟩
  have hsub3 : integerHull P ∩ integerPoints n ⊆ P ∩ integerPoints n :=
    fun z hz => ⟨hsub1 hz.1, hz.2⟩
  have hinter : integerHull P ∩ integerPoints n = P ∩ integerPoints n :=
    Set.Subset.antisymm hsub3 hsub2
  exact congrArg (convexHull ℚ) hinter

/-- **Meyer '74 / Schrijver Theorem 17.1 Quantitative Vertex-Size Bound (`meyer74_integerHull_vertexSize_le`).**
For every rational polyhedron `P ⊆ ℚ^n`, the vertex complexity of its integer hull satisfies
`‖P_I‖_v ≤ 6 * n ^ 3 * ‖P‖_f` (with integral generators). -/
theorem meyer74_integerHull_vertexSize_le {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) :
    vertexSize (integerHull P) ≤ 6 * n ^ 3 * facetSize P := by
  have hleast := (isLeast_facetSize hP).1
  have hnφ : n ≤ facetSize P := hleast.1
  obtain ⟨k, l, x, y, hEq, hx, hy, _, _⟩ := meyer74_integerHull_vrep_bounded hleast
  have hn_le : n ≤ 6 * n ^ 3 * facetSize P := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn3 : n ≤ n ^ 3 := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n this
          _ = n ^ 3 := by ring
      nlinarith
  have hmem : 6 * n ^ 3 * facetSize P ∈ vertexSizeSet (integerHull P) :=
    ⟨hn_le, k, l, fun i => intVecToRat (x i), fun j => intVecToRat (y j), hEq, hx, hy,
      fun _ => ⟨fun i => intVecToRat_mem_integerPoints (x i),
                fun j => intVecToRat_mem_integerPoints (y j)⟩⟩
  exact Nat.sInf_le hmem

/-- **Meyer '74 / Schrijver Quantitative Facet-Size Bound (`meyer74_integerHull_facetSize_le`).**
For every rational polyhedron `P ⊆ ℚ^n` in positive dimension `1 ≤ n`, the facet complexity of
its integer hull satisfies `‖P_I‖_f ≤ 24 * n ^ 5 * ‖P‖_f`. -/
theorem meyer74_integerHull_facetSize_le {n : ℕ} (hn : 1 ≤ n) {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) :
    facetSize (integerHull P) ≤ 24 * n ^ 5 * facetSize P := by
  have hleast := (isLeast_facetSize hP).1
  have hnφ : n ≤ facetSize P := hleast.1
  obtain ⟨k, l, x, y, hEq, hx, hy, _, _⟩ := meyer74_integerHull_vrep_bounded hleast
  let ψ : ℕ := 6 * n ^ 3 * facetSize P
  have hn3 : n ≤ n ^ 3 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n this
      _ = n ^ 3 := by ring
  have hnψ : n ≤ ψ := by dsimp only [ψ]; nlinarith
  have hweyl := schrijver_vrep_to_hrep_bitSize_bound (fun i => intVecToRat (x i))
    (fun j => intVecToRat (y j)) ψ hnψ hx hy
  rw [← hEq] at hweyl
  by_cases hk : k = 0
  · have hle := hweyl.2.2 hk
    have h24 : 2 * n + 3 ≤ 24 * n ^ 5 * facetSize P := by
      have hpow : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
      have hn5 : n ≤ n ^ 5 := by
        calc n = n * 1 := (mul_one n).symm
          _ ≤ n * n ^ 4 := Nat.mul_le_mul_left n hpow
          _ = n ^ 5 := by ring
      have hphi1 : 1 ≤ facetSize P := le_trans hn hnφ
      have hprod : n ≤ n ^ 5 * facetSize P := by
        calc n ≤ n ^ 5 := hn5
          _ = n ^ 5 * 1 := (mul_one _).symm
          _ ≤ n ^ 5 * facetSize P := Nat.mul_le_mul_left _ hphi1
      have h24mul : 24 * n ≤ 24 * n ^ 5 * facetSize P := by
        calc 24 * n ≤ 24 * (n ^ 5 * facetSize P) := Nat.mul_le_mul_left 24 hprod
          _ = 24 * n ^ 5 * facetSize P := by ring
      omega
    exact le_trans hle h24
  · have hle := hweyl.2.1 (Nat.pos_of_ne_zero hk)
    have hmul : 4 * n ^ 2 * ψ = 24 * n ^ 5 * facetSize P := by
      dsimp only [ψ]; ring
    rwa [hmul] at hle

/-- **Least Vertex Size Existence (`isLeast_vertexSize`).**
Every rational polyhedron `P ⊆ ℚ^n` admits a least vertex bit-size budget `vertexSize P`, with
integral generators whenever `IsIntegerPolyhedron P`. -/
theorem isLeast_vertexSize {n : ℕ} {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P) :
    IsLeast (vertexSizeSet P) (vertexSize P) := by
  have hleast := (isLeast_facetSize hP).1
  have hnφ : n ≤ facetSize P := hleast.1
  have hne : (vertexSizeSet P).Nonempty := by
    by_cases hint : IsIntegerPolyhedron P
    · obtain ⟨k, l, x, y, hEq, hx, hy, _, _⟩ := meyer74_integerHull_vrep_bounded hleast
      rw [hint.2] at hEq
      have hn_le : n ≤ 6 * n ^ 3 * facetSize P := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hn3 : n ≤ n ^ 3 := by
            have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
            calc n = n * 1 := (mul_one n).symm
              _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n this
              _ = n ^ 3 := by ring
          nlinarith
      exact ⟨6 * n ^ 3 * facetSize P, hn_le, k, l, fun i => intVecToRat (x i),
        fun j => intVecToRat (y j), hEq, hx, hy,
        fun _ => ⟨fun i => intVecToRat_mem_integerPoints (x i),
                  fun j => intVecToRat_mem_integerPoints (y j)⟩⟩
    · obtain ⟨k, l, x, y, hEq, hx, hy, _⟩ := schrijver_rational_vrep_bitSize_bound hleast
      have hn_le : n ≤ 4 * n ^ 2 * facetSize P := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · nlinarith
      exact ⟨4 * n ^ 2 * facetSize P, hn_le, k, l, x, fun j => intVecToRat (y j), hEq, hx, hy,
        fun h => absurd h hint⟩
  exact ⟨Nat.sInf_mem hne, fun _ hb => Nat.sInf_le hb⟩

/-- **Schrijver Rational Polyhedron Complexity Bounds (`schrijver_vertexSize_bounds`).**
For every rational polyhedron `P ⊆ ℚ^n`:
- if `¬ IsIntegerPolyhedron P`, then `‖P‖_v ≤ 4 * n ^ 2 * ‖P‖_f`;
- unconditionally (including integral-generator integer polyhedra), `‖P‖_v ≤ 6 * n ^ 3 * ‖P‖_f`. -/
theorem schrijver_vertexSize_bounds {n : ℕ} {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P) :
    (¬ IsIntegerPolyhedron P → vertexSize P ≤ 4 * n ^ 2 * facetSize P) ∧
    vertexSize P ≤ 6 * n ^ 3 * facetSize P := by
  have hleast := (isLeast_facetSize hP).1
  have hnφ : n ≤ facetSize P := hleast.1
  have hnonint : ¬ IsIntegerPolyhedron P → vertexSize P ≤ 4 * n ^ 2 * facetSize P := by
    intro hnot
    obtain ⟨k, l, x, y, hEq, hx, hy, _⟩ := schrijver_rational_vrep_bitSize_bound hleast
    have hn_le : n ≤ 4 * n ^ 2 * facetSize P := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · nlinarith
    exact Nat.sInf_le ⟨hn_le, k, l, x, fun j => intVecToRat (y j), hEq, hx, hy,
      fun h => absurd h hnot⟩
  refine ⟨hnonint, ?_⟩
  by_cases hint : IsIntegerPolyhedron P
  · have h1 := meyer74_integerHull_vertexSize_le hP
    rwa [hint.2] at h1
  · have h1 := hnonint hint
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h1
    · have h2 : 4 * n ^ 2 * facetSize P ≤ 6 * n ^ 3 * facetSize P := by nlinarith
      exact le_trans h1 h2

end MeyerTheorem

/-! ## Section 3: Complete Discharge of `atlas-lean` `IntegerHullBitSizeWanted` -/

section AtlasDischarge

/-- **Complete Discharge of `atlas-lean` `IntegerHullBitSizeWanted.lean#L135-L148`
(`isRationalPolyhedron_integerHull_and_isLeast_sizes`).**
For every rational polyhedron `P ⊆ ℚ^n`:
1. `IsRationalPolyhedron (integerHull P)` (Meyer's theorem);
2. `∀ z : ℤ, ratBitSize (z : ℚ) = intBitSize z` (`r.den = 1` integer convention);
3. `∀ (p : ℤ) (q : ℕ), 2 ≤ q → p.natAbs.Coprime q → ratBitSize ((p : ℚ) / q) = 1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉`;
4. `IsLeast (facetSizeSet P) (facetSize P)`;
5. `IsLeast (vertexSizeSet P) (vertexSize P)` (with integral generators when `IsIntegerPolyhedron P`). -/
theorem isRationalPolyhedron_integerHull_and_isLeast_sizes {n : ℕ}
    (P : Set (Fin n → ℚ)) (hP : IsRationalPolyhedron P) :
    IsRationalPolyhedron (integerHull P) ∧
    (∀ z : ℤ, ratBitSize (z : ℚ) = intBitSize z) ∧
    (∀ (p : ℤ) (q : ℕ), 2 ≤ q → p.natAbs.Coprime q →
      ratBitSize ((p : ℚ) / q) = 1 + Nat.clog 2 (p.natAbs + 1) + Nat.clog 2 (q + 1)) ∧
    IsLeast {φ | n ≤ φ ∧ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        P = {x | A *ᵥ x ≤ b} ∧ ∀ i, ineqBitSize (A i) (b i) ≤ φ}
      (facetSize P) ∧
    IsLeast {ψ | n ≤ ψ ∧ ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ),
        P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ)) ∧
        (∀ i, vecBitSize (x i) ≤ ψ) ∧ (∀ j, vecBitSize (y j) ≤ ψ) ∧
        (IsIntegerPolyhedron P → (∀ i, x i ∈ integerPoints n) ∧ ∀ j, y j ∈ integerPoints n)}
      (vertexSize P) :=
  ⟨isRationalPolyhedron_integerHull hP,
   ratBitSize_intCast,
   ratBitSize_div_coprime,
   isLeast_facetSize hP,
   isLeast_vertexSize hP⟩

/-- **Quantitative Meyer '74 & Schrijver Synthesis (`meyer74_quantitative_integer_hull_synthesis`).**
Bundles the `atlas-lean` discharge together with the explicit polynomial bit-size bounds
`‖P_I‖_v ≤ 6 * n ^ 3 * ‖P‖_f`, `‖P_I‖_f ≤ 24 * n ^ 5 * ‖P‖_f` (`1 ≤ n`), and
`‖P‖_v ≤ 4 * n ^ 2 * ‖P‖_f` (for non-integer rational polyhedra). -/
theorem meyer74_quantitative_integer_hull_synthesis {n : ℕ} (hn : 1 ≤ n)
    (P : Set (Fin n → ℚ)) (hP : IsRationalPolyhedron P) :
    IsIntegerPolyhedron (integerHull P) ∧
    vertexSize (integerHull P) ≤ 6 * n ^ 3 * facetSize P ∧
    facetSize (integerHull P) ≤ 24 * n ^ 5 * facetSize P ∧
    (¬ IsIntegerPolyhedron P → vertexSize P ≤ 4 * n ^ 2 * facetSize P) ∧
    IsLeast (facetSizeSet P) (facetSize P) ∧
    IsLeast (vertexSizeSet P) (vertexSize P) :=
  ⟨isIntegerPolyhedron_integerHull hP,
   meyer74_integerHull_vertexSize_le hP,
   meyer74_integerHull_facetSize_le hn hP,
   (schrijver_vertexSize_bounds hP).1,
   isLeast_facetSize hP,
   isLeast_vertexSize hP⟩

end AtlasDischarge

end PNP.IntegerHullBitSizeAndMeyerTheorem
