/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DY22ExactHyperplaneCoverCore
import PNP.DY22DisjointnessCoveringTheorem
import PNP.BHMS18HyperplaneCoveringORLowerTheorem
import PNP.LRT22EntropyAndInfoTheoryCore

/-!
# Diamond-Yehudayoff Exact Hyperplane Cover Atlas (`BHMS18` & `LRT22` Integration)

This module packages the standalone `DY22` formalization of Benjamin E. Diamond and Amir
Yehudayoff, *"Explicit Exponential Lower Bounds for Exact Hyperplane Covers"*, *ECCC TR21-148*
(`https://eccc.weizmann.ac.il/report/2021/148/`) and *Discrete Mathematics* **345**(11):113114,
2022 (`https://doi.org/10.1016/j.disc.2022.113114`), and bridges it directly to
`PNP.BHMS18HyperplaneCoveringORLowerTheorem` and `PNP.LRT22EntropyAndInfoTheoryCore` with **zero**
direct Mathlib imports:

1. **`BHMS18` Hyperplane-Covering Polynomial Bridge (`Section 1`):**
   - Translates between real affine hyperplanes (`AffineHyperplane R n`) and homogeneous linear
     forms (`LinearForm n`), and between exact hyperplane covers of `{0, 1}^n \ {0^n}`
     (`orSupport n`) and exact hyperplane-covering polynomials (`HCPoly n`) computing `orReal n`.
   - Proves the exact Alon-Furedi identity `ec_R({0, 1}^n \ {0^n}) = n` (`dy22_bhms18_or_exact_cover_eq_n`)
     directly from `bhms18_prop2_1_and_2_3_exact_and_small_eps` and `exactSliceHCPoly_spec`.
   - Contrasts linear `OR_n` exact covers (`n`) and sublinear `BHMS18` probabilistic
     hyperplane-covering degree (`bhms18_thm1_3_hcpoly_or_lower_bound`) against the exponential
     `DY22` lower bound `2^(h / 15000) <= 2808 * |C|` for `D_{2h}`.
2. **`LRT22` Discrete Shannon Entropy Bridge (`Section 2`):**
   - Connects `LRT22`'s `binEntropy`, `entropyOf_uniform`, `entropy_pi_le_sum`, and
     `entropy_bool_eq_binEntropy` directly to `DY22`'s integer-power binary entropy witnesses
     (`binEntropy_17_div_25_gt`, `binEntropy_1_div_30_lt`), the zero-Stirling binomial lower bound
     (`log2_choose_ge_binEntropy_sub_log2`), and `Claim 2.5` (`dy22_claim2_5_good_part_x`,
     `dy22_claim2_5_good_part_y`).
3. **Finite Witnesses & Complete Atlas Package (`Sections 3-4`):**
   - Packages concrete finite witnesses (`|D_2| = 3`, `ec(D_2) = 2`, `GoodWeight 1` empty,
     `[DY22-E1]` refutation, `2^h` sharpness witness) and bundles all `DY22` theorems with the
     `BHMS18` and `LRT22` bridges into `DY22ExactHyperplaneCoverPackage`.
-/

set_option autoImplicit false

namespace PNP.DY22ExactHyperplaneCoverAtlas

open scoped BigOperators
open PNP.DY22ExactHyperplaneCoverCore
open PNP.DY22DisjointnessCoveringTheorem
open PNP.BHMS18HyperplaneCoveringAndORUpperCore
open PNP.BHMS18HyperplaneCoveringORLowerTheorem
open PNP.LRT22EntropyAndInfoTheoryCore

/-! ## Section 1: Exact Hyperplane Covers <-> `BHMS18` Hyperplane-Covering Polynomials -/

/-- Support `{0, 1}^n \ {0^n}` of the `n`-variable `OR_n` function on the Boolean cube. -/
def orSupport (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => ∃ i : Fin n, x i = true

/-- Membership characterization for `orSupport n`. -/
@[simp] theorem mem_orSupport {n : ℕ} {x : Fin n → Bool} :
    x ∈ orSupport n ↔ ∃ i : Fin n, x i = true := by
  simp [orSupport]

/-- All-false input `0^n` is not in `orSupport n`. -/
theorem all_false_not_mem_orSupport (n : ℕ) :
    (fun _ : Fin n => false) ∉ orSupport n := by
  simp [orSupport]

/-- Rescales a real affine hyperplane `H = {x | <a, x> = c}` into the `BHMS18` homogeneous linear
form `L_H(x) = sum_i (a_i / c) x_i`. -/
noncomputable def hyperplaneToLinearForm {n : ℕ} (H : AffineHyperplane ℝ n) : LinearForm n :=
  ⟨fun i => H.normal i / H.offset⟩

/-- Converts a `BHMS18` linear form `L` into the affine hyperplane `{x | L(x) = 1}`. -/
def linearFormToHyperplane {n : ℕ} (L : LinearForm n) : AffineHyperplane ℝ n :=
  ⟨L.coeff, 1⟩

/-- Evaluation identity for `hyperplaneToLinearForm`: `L_H(x) = H.evalBool x / H.offset`. -/
theorem hyperplaneToLinearForm_evalBool {n : ℕ} (H : AffineHyperplane ℝ n) (x : Fin n → Bool) :
    (hyperplaneToLinearForm H).evalBool x = H.evalBool x / H.offset := by
  unfold hyperplaneToLinearForm LinearForm.evalBool LinearForm.eval PNP.PaturiSymApprox.boolVec
    AffineHyperplane.evalBool
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- For any real hyperplane `H` with `H.offset != 0`, `L_H(x) = 1` iff `x in H`. -/
theorem hyperplaneToLinearForm_evalBool_eq_one_iff {n : ℕ} {H : AffineHyperplane ℝ n}
    (hoff : H.offset ≠ 0) (x : Fin n → Bool) :
    (hyperplaneToLinearForm H).evalBool x = 1 ↔ H.containsBool x := by
  rw [hyperplaneToLinearForm_evalBool, div_eq_one_iff_eq hoff]
  rfl

/-- Evaluation identity for `linearFormToHyperplane`. -/
theorem linearFormToHyperplane_evalBool {n : ℕ} (L : LinearForm n) (x : Fin n → Bool) :
    (linearFormToHyperplane L).evalBool x = L.evalBool x := by
  unfold linearFormToHyperplane AffineHyperplane.evalBool LinearForm.evalBool LinearForm.eval
    PNP.PaturiSymApprox.boolVec
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- Membership identity for `linearFormToHyperplane`: `x in H_L` iff `L(x) = 1`. -/
theorem linearFormToHyperplane_containsBool_iff {n : ℕ} (L : LinearForm n) (x : Fin n → Bool) :
    (linearFormToHyperplane L).containsBool x ↔ L.evalBool x = 1 := by
  unfold AffineHyperplane.containsBool
  rw [linearFormToHyperplane_evalBool]
  rfl

/-- Any hyperplane `H` contained in `orSupport n` has nonzero offset `H.offset != 0`. -/
theorem offset_ne_zero_of_containedIn_orSupport {n : ℕ} {H : AffineHyperplane ℝ n}
    (hH : H.ContainedIn (orSupport n)) : H.offset ≠ 0 := by
  intro h0
  have hmem : (fun _ : Fin n => false) ∈ orSupport n := by
    apply hH
    unfold AffineHyperplane.containsBool AffineHyperplane.evalBool
    simp [h0]
  exact all_false_not_mem_orSupport n hmem

/-- Compiles a list of real affine hyperplanes into a `BHMS18` hyperplane-covering polynomial
`P(x) = 1 - prod_{H in C} (1 - L_H(x))` of degree `C.length`. -/
noncomputable def exactCoverToHCPoly {n : ℕ} (C : List (AffineHyperplane ℝ n)) : HCPoly n :=
  ⟨C.map hyperplaneToLinearForm⟩

/-- Degree of `exactCoverToHCPoly C` equals `C.length`. -/
@[simp] theorem exactCoverToHCPoly_deg {n : ℕ} (C : List (AffineHyperplane ℝ n)) :
    (exactCoverToHCPoly C).deg = C.length := by
  simp [exactCoverToHCPoly, HCPoly.deg]

/-- Compiles any `BHMS18` hyperplane-covering polynomial `P` into a list of `P.deg` real affine
hyperplanes `{L_j(x) = 1}`. -/
def hcPolyToExactCover {n : ℕ} (P : HCPoly n) : List (AffineHyperplane ℝ n) :=
  P.forms.map linearFormToHyperplane

/-- Length of `hcPolyToExactCover P` equals `P.deg`. -/
@[simp] theorem hcPolyToExactCover_length {n : ℕ} (P : HCPoly n) :
    (hcPolyToExactCover P).length = P.deg := by
  simp [hcPolyToExactCover, HCPoly.deg]

/-- **Exact Cover -> `HCPoly` Soundness:** Every exact hyperplane cover `C` of `orSupport n` over
`R` compiles to a deterministic `HCPoly n` of degree `C.length` computing `orReal n` identically
on `{0, 1}^n`, witnessing `HasHCDeg (orReal n) 0 C.length`. -/
theorem exactCoverToHCPoly_computes_orReal {n : ℕ} {C : List (AffineHyperplane ℝ n)}
    (hC : IsExactHyperplaneCover C (orSupport n)) :
    (∀ x : Fin n → Bool, (exactCoverToHCPoly C).evalBool x = orReal n x) ∧
    HasHCDeg (orReal n) 0 C.length := by
  have heval : ∀ x : Fin n → Bool, (exactCoverToHCPoly C).evalBool x = orReal n x := by
    intro x
    by_cases hx : ∃ i : Fin n, x i = true
    · rw [orReal_eq_one_of_exists_true hx]
      unfold HCPoly.evalBool
      rw [HCPoly.eval_eq_one_iff]
      rcases (hC x).mp (mem_orSupport.mpr hx) with ⟨H, hHC, hHx⟩
      have hHsub : H.ContainedIn (orSupport n) := fun y hy => (hC y).mpr ⟨H, hHC, hy⟩
      have hoff : H.offset ≠ 0 := offset_ne_zero_of_containedIn_orSupport hHsub
      refine ⟨hyperplaneToLinearForm H, List.mem_map.mpr ⟨H, hHC, rfl⟩, ?_⟩
      exact (hyperplaneToLinearForm_evalBool_eq_one_iff hoff x).mpr hHx
    · have hall : ∀ i : Fin n, x i = false := fun i =>
        Bool.eq_false_iff.mpr fun ht => hx ⟨i, ht⟩
      have hx_eq : x = fun _ => false := funext hall
      rw [hx_eq, HCPoly.evalBool_all_false, orReal_eq_zero_of_all_false (fun _ => rfl)]
  refine ⟨heval, ⟨ProbHCPoly.point (exactCoverToHCPoly C), ?_, fun x => ?_⟩⟩
  · simp [ProbHCPoly.point]
  · classical
    unfold ProbHCPoly.errProb ProbHCPoly.point
    simp [heval x]

/-- **`HCPoly` -> Exact Cover Soundness:** Any deterministic `HCPoly n` computing `orReal n`
identically on `{0, 1}^n` yields an exact hyperplane cover of `orSupport n` of size `P.deg`. -/
theorem hcPolyToExactCover_isExactCover {n : ℕ} {P : HCPoly n}
    (hP : ∀ x : Fin n → Bool, P.evalBool x = orReal n x) :
    IsExactHyperplaneCover (hcPolyToExactCover P) (orSupport n) := by
  intro x
  constructor
  · intro hx
    have hP1 : P.evalBool x = 1 := (hP x).trans (orReal_eq_one_of_exists_true (mem_orSupport.mp hx))
    unfold HCPoly.evalBool at hP1
    rcases (HCPoly.eval_eq_one_iff P _).mp hP1 with ⟨L, hLP, hL1⟩
    exact ⟨linearFormToHyperplane L, List.mem_map.mpr ⟨L, hLP, rfl⟩,
      (linearFormToHyperplane_containsBool_iff L x).mpr hL1⟩
  · rintro ⟨H, hH, hx⟩
    rcases List.mem_map.mp hH with ⟨L, hLP, rfl⟩
    have hL1 : L.evalBool x = 1 := (linearFormToHyperplane_containsBool_iff L x).mp hx
    have hP1 : P.evalBool x = 1 := by
      unfold HCPoly.evalBool
      rw [HCPoly.eval_eq_one_iff]
      exact ⟨L, hLP, hL1⟩
    have hor1 : orReal n x = 1 := (hP x).symm.trans hP1
    by_contra hnot
    have hall : ∀ i : Fin n, x i = false := fun i =>
      Bool.eq_false_iff.mpr fun ht => hnot (mem_orSupport.mpr ⟨i, ht⟩)
    have hor0 : orReal n x = 0 := orReal_eq_zero_of_all_false hall
    linarith

/-- **Alon-Furedi Exact Cover Tightness (`ec_R({0, 1}^n \ {0^n}) = n`) via `BHMS18`:**
Combining `exactCoverToHCPoly_computes_orReal` with `bhms18_prop2_1_and_2_3_exact_and_small_eps`
and `exactSliceHCPoly_spec` proves both:
1. every exact hyperplane cover `C` of `orSupport n` over `R` has `n <= C.length`, and
2. `hcPolyToExactCover (exactSliceHCPoly n n)` is an explicit exact cover of size `n`. -/
theorem dy22_bhms18_or_exact_cover_eq_n (n : ℕ) :
    (∀ C : List (AffineHyperplane ℝ n), IsExactHyperplaneCover C (orSupport n) → n ≤ C.length) ∧
    (∃ C : List (AffineHyperplane ℝ n), C.length = n ∧ IsExactHyperplaneCover C (orSupport n)) := by
  refine ⟨fun C hC => ?_, ?_⟩
  · have hhc : HasHCDeg (orReal n) 0 C.length := (exactCoverToHCPoly_computes_orReal hC).2
    have hle : hcPDeg (orReal n) 0 ≤ C.length := Nat.sInf_le hhc
    rw [(bhms18_prop2_1_and_2_3_exact_and_small_eps n).1.2] at hle
    exact hle
  · refine ⟨hcPolyToExactCover (exactSliceHCPoly n n), ?_, ?_⟩
    · rw [hcPolyToExactCover_length, (exactSliceHCPoly_spec n n).1]
    · exact hcPolyToExactCover_isExactCover (exactSliceHCPoly_spec n n).2.2.2

/-- **Three-Way Hyperplane Covering Contrast (`OR_n` Exact vs `BHMS18` Probabilistic vs `DY22`
Disjointness):** Unites:
1. Exact hyperplane covering of `orSupport (2 * h)`: tight at `2 * h` hyperplanes (`[AF93]`).
2. Probabilistic hyperplane covering of `orReal n` (`BHMS18` Theorem 1.3): `hcPDeg (orReal n) eps`
   obeys `B <= 9720 * (log_2 B + 5)^2 * hcPDeg (orReal n) eps` for `B = log_2 binomSum n k`.
3. Exact hyperplane covering of `disjointSet h` (`DY22` Main Theorem): every exact cover over any
   commutative ring `R` satisfies `1 <= C.length` and `2^(h / 15000) <= 2808 * C.length`. -/
theorem dy22_bhms18_hyperplane_cover_contrast (h : ℕ) :
    (∀ C : List (AffineHyperplane ℝ (2 * h)),
      IsExactHyperplaneCover C (orSupport (2 * h)) → 2 * h ≤ C.length) ∧
    (∃ C : List (AffineHyperplane ℝ (2 * h)),
      C.length = 2 * h ∧ IsExactHyperplaneCover C (orSupport (2 * h))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 / 3 →
      let k := log2FloorInv ε
      let B := Nat.log 2 (binomSum n k)
      B ≤ 9720 * (Nat.log 2 B + 5) ^ 2 * hcPDeg (orReal n) ε) ∧
    (∀ (R : Type*) [CommRing R] [DecidableEq R] (C : List (AffineHyperplane R (2 * h))),
      IsExactHyperplaneCover C (disjointSet h) →
      1 ≤ C.length ∧ 2 ^ (h / 15000) ≤ 2808 * C.length) := by
  refine ⟨(dy22_bhms18_or_exact_cover_eq_n (2 * h)).1,
    (dy22_bhms18_or_exact_cover_eq_n (2 * h)).2,
    fun n hn ε hε0 hε3 => (bhms18_thm1_3_hcpoly_or_lower_bound hn hε0 hε3).1,
    fun R _ _ C hC => ⟨(dy22_exact_cover_exponential_lower_bound h C hC).1,
      (dy22_exact_cover_exponential_lower_bound h C hC).2.1⟩⟩

/-! ## Section 2: `LRT22` Discrete Shannon Entropy Bridge -/

/-- **Unified `DY22`-`LRT22` Discrete Entropy Bridge:** Connects `LRT22EntropyAndInfoTheoryCore`'s
uniform entropy (`entropyOf_uniform`), tuple subadditivity (`entropy_pi_le_sum`), and Boolean
binary-entropy identity (`entropy_bool_eq_binEntropy`) directly to `DY22`'s integer-power binary
entropy separation (`6/7 + (1/7) H_2(1/30) < 373/420 < 89/100 < 9/10 < H_2(17/25)`), zero-Stirling
binomial lower bound (`log2_choose_ge_binEntropy_sub_log2`), and `Claim 2.5`. -/
theorem dy22_lrt22_entropy_bridge :
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (D : Finset Ω) (hD : D.Nonempty),
      entropyOf (FinDist.uniform D hD) = log2 (D.card : ℝ)) ∧
    (∀ {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] (k : ℕ)
      (μ : FinDist Ω) (G : Ω → Fin k → α),
      entropy μ G ≤ ∑ j : Fin k, entropy μ (fun ω => G ω j)) ∧
    (∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (X : Ω → Bool),
      entropy μ X = binEntropy (μ.probEvent (fun ω => X ω = true))) ∧
    ((6 / 7 : ℝ) + (1 / 7 : ℝ) * binEntropy (1 / 30 : ℝ) < 89 / 100 ∧
      (9 / 10 : ℝ) < binEntropy (17 / 25 : ℝ)) ∧
    (∀ {m ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ m →
      ((m + 1 : ℕ) : ℝ) * binEntropy ((ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) - log2 ((m + 2 : ℕ) : ℝ) ≤
        log2 (Nat.choose (m + 1) ℓ : ℝ)) := by
  exact ⟨fun D hD => entropyOf_uniform D hD,
    fun k μ G => entropy_pi_le_sum k μ G,
    fun μ X => entropy_bool_eq_binEntropy μ X,
    ⟨binEntropy_1_div_30_lt.2.2.2.2, binEntropy_17_div_25_gt.2.2⟩,
    fun hℓ1 hℓm => log2_choose_ge_binEntropy_sub_log2 hℓ1 hℓm⟩

/-! ## Section 3: Kernel-Checked Finite Witnesses -/

/-- **Finite Witnesses for `DY22`:** Bundles concrete small-`n` and arithmetic witnesses:
1. `|D_2| = 3` and `ec_Z(D_2) = 2` (exact tightness at `h = 1`),
2. `GoodWeight 1` is empty (`n = 2` lies below the weight-concentration threshold),
3. exact integer-power entropy witnesses `17^34 * 8^16 * 2^45 < 25^50` and
   `30^60 < 29^58 * 2^13`,
4. `[DY22-E1]` refutation `not (0 >= (0 - u)(0 - u))` for every `u > 0`, and
5. `2^h`-point sharpness hyperplane inside `D_{2h}` over `Z` for every `h`. -/
theorem dy22_atlas_finite_witnesses :
    ((disjointSet 1).card = 3 ∧
      (∃ C : List (AffineHyperplane ℤ 2), C.length = 2 ∧ IsExactHyperplaneCover C (disjointSet 1)) ∧
      (∀ C : List (AffineHyperplane ℤ 2), IsExactHyperplaneCover C (disjointSet 1) → 2 ≤ C.length)) ∧
    (∀ ℓ : ℕ, ¬ GoodWeight 1 ℓ) ∧
    ((17 : ℕ) ^ 34 * 8 ^ 16 * 2 ^ 45 < 25 ^ 50 ∧ (30 : ℕ) ^ 60 < 29 ^ 58 * 2 ^ 13) ∧
    (∀ u : ℝ, 0 < u → ¬ ((0 : ℝ) ≥ (0 - u) * (0 - u))) ∧
    (∀ h : ℕ, ∃ H : AffineHyperplane ℤ (2 * h),
      H.ContainedIn (disjointSet h) ∧ H.cubePoints.card = 2 ^ h) := by
  refine ⟨⟨(disjointSet_two_exact_cover_eq_two ℤ).1,
      (disjointSet_two_exact_cover_eq_two ℤ).2.1,
      (disjointSet_two_exact_cover_eq_two ℤ).2.2.2⟩,
    dy22_small_n_and_threshold_witnesses.1,
    ⟨binEntropy_17_div_25_gt.1, binEntropy_1_div_30_lt.1⟩,
    fun u hu => (dy22_e1_unclamped_product_refutation hu).1,
    fun h => disjointSet_conjecture_sharpness_witness ℤ h⟩

/-! ## Section 4: Complete `DY22` Formalization Atlas Package -/

open Classical in
/-- Unified statement package collecting the core results, repairs, and cross-module bridges of
the Diamond-Yehudayoff exact hyperplane cover formalization. -/
structure DY22ExactHyperplaneCoverPackage : Prop where
  -- Claim 2.1: pure rational MGF weight concentration for disjoint pairs.
  claim2_1_weight_concentration :
    ∀ h : ℕ, ((badWeightPairs h).card : ℚ) ≤ 4 * (1 / 2 : ℚ) ^ (h / 15000) * (3 ^ h : ℚ)
  -- Claim 2.2: partition conditioning dependence on zx and zy.
  claim2_2_dependence :
    ∀ {m : ℕ} (A B : Finset (Finset (Fin (2 * m + 1)))) (ℓx ℓy : ℕ) (t₁ t₂ : BalancedPart m),
      (t₁.zy = t₂.zy → probX A ℓx t₁ = probX A ℓx t₂ ∧ probY0 B ℓy t₁ = probY0 B ℓy t₂) ∧
      (t₁.zx = t₂.zx → probY B ℓy t₁ = probY B ℓy t₂ ∧ probX0 A ℓx t₁ = probX0 A ℓx t₂)
  -- Claim 2.3: 25/8 ratio bound between probX0 and probX (and symmetrically for Y).
  claim2_3_ratio :
    ∀ {m ℓ : ℕ}, GoodWeight (2 * m + 1) ℓ →
      ∀ (A : Finset (Finset (Fin (2 * m + 1)))) (t : BalancedPart m),
        probX0 A ℓ t ≤ (25 / 8 : ℚ) * probX A ℓ t ∧
        probY0 A ℓ t ≤ (25 / 8 : ℚ) * probY A ℓ t
  -- Claim 2.5 (X and Y sides): < 1/7 bad partitions for m >= 3000 (via LRT22 entropy).
  claim2_5_good_part :
    ∀ {m ℓ : ℕ}, 3000 ≤ m → GoodWeight (2 * m + 1) ℓ →
      ∀ (A : Finset (Finset (Fin (2 * m + 1)))) (z : Finset (Fin (2 * m + 1))) (hz : z.card = m),
        (((Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ z} =>
            ¬ GoodPartX m A ℓ (BalancedPart.mkOfZy z hz i.1 i.2)).card : ℝ) / ((m + 1 : ℕ) : ℝ)) <
          1 / 7 ∧
        (((Finset.univ.filter fun i : {i : Fin (2 * m + 1) // i ∉ z} =>
            ¬ GoodPartY m A ℓ (BalancedPart.mkOfZy z hz i.1 i.2).swap).card : ℝ) / ((m + 1 : ℕ) : ℝ)) <
          1 / 7
  -- Claim 2.6: good partitions capture >= 1/10 of the probX0 * probY0 mass.
  claim2_6_good_expectation :
    ∀ {m ℓx ℓy : ℕ}, 3000 ≤ m → GoodWeight (2 * m + 1) ℓx → GoodWeight (2 * m + 1) ℓy →
      ∀ (A B : Finset (Finset (Fin (2 * m + 1)))),
        (1 / 10 : ℝ) * (∑ t : BalancedPart m, (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ)) ≤
          ∑ t : BalancedPart m,
            (probX0 A ℓx t : ℝ) * (probY0 B ℓy t : ℝ) *
              (if GoodPartX m A ℓx t then (1 : ℝ) else 0) *
              (if GoodPartY m B ℓy t then (1 : ℝ) else 0)
  -- [DY22-E1] refutation and clamped product repair.
  e1_refutation_and_repair :
    (∀ u : ℝ, 0 < u → ¬ ((0 : ℝ) ≥ (0 - u) * (0 - u))) ∧
    (∀ a b u : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ u → a * b - u * (a + b) ≤ max (a - u) 0 * max (b - u) 0)
  -- Main Lemma over arbitrary commutative rings / fields for all even n = 2h.
  main_lemma_all_rings :
    ∀ {R : Type*} [CommRing R] [DecidableEq R] (h : ℕ) (H : AffineHyperplane R (2 * h)),
      H.ContainedIn (disjointSet h) →
      H.cubePoints.card * 2 ^ (h / 15000) ≤ 2808 * 3 ^ h ∧
      (H.cubePoints.card : ℝ) ≤ 2808 * (1 / 2 : ℝ) ^ (h / 15000) * ((disjointSet h).card : ℝ)
  -- Main Theorem over arbitrary commutative rings / fields for all even n = 2h.
  main_theorem_all_rings :
    ∀ {R : Type*} [CommRing R] [DecidableEq R] (h : ℕ) (C : List (AffineHyperplane R (2 * h))),
      IsExactHyperplaneCover C (disjointSet h) →
      1 ≤ C.length ∧
      2 ^ (h / 15000) ≤ 2808 * C.length ∧
      (1 / 2808 : ℝ) * (2 : ℝ) ^ (h / 15000) ≤ (C.length : ℝ) ∧
      (360000 ≤ h → 2 ^ (h / 30000) ≤ C.length)
  -- Separation between symmetric functions (<= 2h + 1) and monotone depth-2 DNF disjointness.
  monotone_dnf_vs_symmetric :
    ∀ (R : Type*) [CommRing R] [CharZero R] [DecidableEq R] (h : ℕ),
      (∀ S : Finset (Fin (2 * h) → Bool),
        (∀ x y, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) →
        ∃ C : List (AffineHyperplane R (2 * h)), C.length ≤ 2 * h + 1 ∧ IsExactHyperplaneCover C S) ∧
      (∀ C : List (AffineHyperplane R (2 * h)),
        IsExactHyperplaneCover C (Finset.univ.filter fun z => disjointnessOrDNF h z = false) →
        1 ≤ C.length ∧ 2 ^ (h / 15000) ≤ 2808 * C.length)
  -- BHMS18 bridge: exact cover of {0, 1}^n \ {0^n} over R equals n (Alon-Furedi [AF93]).
  bhms18_or_exact_cover_tight :
    ∀ n : ℕ,
      (∀ C : List (AffineHyperplane ℝ n), IsExactHyperplaneCover C (orSupport n) → n ≤ C.length) ∧
      (∃ C : List (AffineHyperplane ℝ n), C.length = n ∧ IsExactHyperplaneCover C (orSupport n))
  -- LRT22 entropy bridge: binEntropy separation and zero-Stirling binomial lower bound.
  lrt22_entropy_gap :
    ((6 / 7 : ℝ) + (1 / 7 : ℝ) * binEntropy (1 / 30 : ℝ) < 89 / 100 ∧
      (9 / 10 : ℝ) < binEntropy (17 / 25 : ℝ)) ∧
    (∀ {m ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ m →
      ((m + 1 : ℕ) : ℝ) * binEntropy ((ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) - log2 ((m + 2 : ℕ) : ℝ) ≤
        log2 (Nat.choose (m + 1) ℓ : ℝ))

/-- **Master Theorem (`dy22_exact_hyperplane_cover_atlas`):** Assembles the complete verified
Diamond-Yehudayoff exact hyperplane cover package together with its `BHMS18` and `LRT22` bridges. -/
theorem dy22_exact_hyperplane_cover_atlas : DY22ExactHyperplaneCoverPackage := by
  refine
    { claim2_1_weight_concentration := dy22_claim2_1_weight_concentration
      claim2_2_dependence := dy22_claim2_2_dependence
      claim2_3_ratio := fun hg A t => dy22_claim2_3_ratio hg A t
      claim2_5_good_part := fun hm hg A z hz =>
        ⟨dy22_claim2_5_good_part_x hm hg A z hz, dy22_claim2_5_good_part_y hm hg A z hz⟩
      claim2_6_good_expectation := fun hm hgx hgy A B =>
        dy22_claim2_6_good_expectation hm hgx hgy A B
      e1_refutation_and_repair :=
        ⟨fun u hu => (dy22_e1_unclamped_product_refutation hu).1,
         fun a b u ha hb hu => max_sub_zero_mul_ge ha hb hu⟩
      main_lemma_all_rings := fun h H hH => dy22_hyperplane_disjointness_lemma h H hH
      main_theorem_all_rings := fun h C hC => dy22_exact_cover_exponential_lower_bound h C hC
      monotone_dnf_vs_symmetric := dy22_monotone_dnf_vs_symmetric_separation
      bhms18_or_exact_cover_tight := dy22_bhms18_or_exact_cover_eq_n
      lrt22_entropy_gap :=
        ⟨⟨binEntropy_1_div_30_lt.2.2.2.2, binEntropy_17_div_25_gt.2.2⟩,
         fun hℓ1 hℓm => log2_choose_ge_binEntropy_sub_log2 hℓ1 hℓm⟩ }

end PNP.DY22ExactHyperplaneCoverAtlas
