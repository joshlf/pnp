/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BB23HomogenizationAndBalasCore
import PNP.FioriniP13TSPHKReductionTheorem

/-!
# Steiner Tree Extended Formulation Lower-Bound Reduction (Feldmann & Rai, IPEC 2021, Section 4)

Formalization of Section 4 (Lemmas 9–11, Theorem 10, and Theorem 1) of Andreas Emil Feldmann and
Ashutosh Rai, *"On Extended Formulations For Parameterized Steiner Trees"*, IPEC 2021,
LIPIcs Vol. 214, Art. 18, pp. 18:1–18:16 (`doi:10.4230/LIPIcs.IPEC.2021.18`):

1. **Rational Extended Formulations, `xc`, and Balas Union (`Section 1`, Theorem 10):**
   Bounded rational extended formulations `HasExtForm P q` and extension complexity `xc P` defined
   directly over `BB23PolyhedralCircuitsCore.LinSys`, proving exact invariance under faces
   (`hasExtForm_face`), linear and affine embeddings (`hasExtForm_affine_embed`), finite-hull
   existence (`hasExtForm_finite_convexHull`), and Balas's union bound `theorem10_balas_uniform`
   by bridging directly to `BB23HomogenizationAndBalasCore.prop2_balas_compact`.
2. **Undirected Steiner Trees, Hamiltonian Paths, and Lemma 9 (`Section 2`):**
   Undirected subgraphs `IsSteinerTree G T H` and `IsHamPath G u v H` over `KEdge n`, proving
   `lemma9_st_card_iff_hp`, the exact face identity
   `hpPoly G u v = {x ∈ stPoly G {u, v} | 1 ⬝ᵥ x = n - 1}` via
   `FioriniP13MatchingEFBoundsCore.convexHull_face_eq_filter`, and
   `lemma9_xc_hp_le_st : xc (hpPoly G u v) ≤ xc (stPoly G {u, v})`.
3. **TSP Reduction Lemma 11 (`n ≥ 3`, `[FR21-E3]`) and Parametric Theorem 1 (`Section 3`, `[FR21-P2-2]`):**
   Exact edge count `Fintype.card (KEdge n) = n.choose 2`, bijective correspondence between
   Hamiltonian `u–v` paths in `K_n \ {uv}` and Hamiltonian cycles containing `uv` via
   `FioriniP13TSPHKReductionTheorem.singleCycleOfNodupList`, `Equiv.swap` edge symmetry,
   `lemma11_xc_tsp_le_hp`, the `tspPoly 2 = ∅` witness (`[FR21-E3]`), and the exact parametric
   reduction **`theorem1_tsp_to_steiner_ef_reduction`**:
   `xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀})`
   (plus its conditional contrapositive for any TSP extension-complexity lower bound).

**Import-cone note (`[FR21-P2-1]`):** This file uses strictly `ℚ` and `ℕ` in its own definitions
and proofs, while transitively importing `BB23HomogenizationAndBalasCore` and
`FioriniP13TSPHKReductionTheorem` (which pull in `RationalPolyhedronBitSizeCore`). All theorems
use standard Lean axioms `{propext, Classical.choice, Quot.sound}` only.
-/

set_option autoImplicit false

open scoped Matrix BigOperators
open PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore
open PNP.FioriniP13MatchingEFBoundsCore
open PNP.FioriniP13TSPHKReductionTheorem

namespace PNP.FeldmannRai21SteinerEFReductionTheorem

/-! ## Section 1: Rational Extended Formulations, `xc`, and Balas Union (Theorem 10) -/

section ExtendedFormulations

/-- A polytope `P ⊆ ℚ^n` admits a bounded rational extended formulation of size `q` (at most `q`
linear inequalities) if `P` is a linear image `y ↦ M *ᵥ y` of a bounded linear system `S.poly`
with `q` inequality rows. -/
def HasExtForm {n : ℕ} (P : Set (Fin n → ℚ)) (q : ℕ) : Prop :=
  ∃ (p d : ℕ) (S : LinSys p q d) (M : Matrix (Fin n) (Fin d) ℚ),
    IsBounded S.poly ∧ (fun y => M *ᵥ y) '' S.poly = P

/-- Rational extension complexity `xc P` of `P ⊆ ℚ^n`: the minimum number of inequality
constraints in any bounded rational extended formulation of `P`. -/
noncomputable def xc {n : ℕ} (P : Set (Fin n → ℚ)) : ℕ :=
  sInf {q : ℕ | HasExtForm P q}

/-- Upper bound on `xc P` from an explicit extended formulation of size `q`. -/
theorem xc_le_of_hasExtForm {n q : ℕ} {P : Set (Fin n → ℚ)} (h : HasExtForm P q) :
    xc P ≤ q :=
  Nat.sInf_le h

/-- Whenever `P` admits some bounded rational extended formulation, `xc P` is attained. -/
theorem hasExtForm_xc {n : ℕ} {P : Set (Fin n → ℚ)} (hex : ∃ q, HasExtForm P q) :
    HasExtForm P (xc P) :=
  Nat.sInf_mem hex

/-- Helper: linear image of a bounded set in `ℚ^d` is bounded in `ℚ^n`. -/
theorem isBounded_mulVec_image {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℚ)
    {S : Set (Fin d → ℚ)} (hS : IsBounded S) :
    IsBounded ((fun y => M *ᵥ y) '' S) := by
  obtain ⟨R, hR⟩ := hS
  let C : ℚ := ∑ i : Fin n, ∑ j : Fin d, |M i j|
  refine ⟨C * max R 0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ i
  have hrow : |∑ j : Fin d, M i j * y j| ≤ (∑ j : Fin d, |M i j|) * max R 0 := by
    calc |∑ j : Fin d, M i j * y j|
        ≤ ∑ j : Fin d, |M i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |M i j| * |y j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin d, |M i j| * max R 0 :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ((hR y hy j).trans (le_max_left R 0)) (abs_nonneg _)
      _ = (∑ j : Fin d, |M i j|) * max R 0 := (Finset.sum_mul ..).symm
  have hleC : ∑ j : Fin d, |M i j| ≤ C :=
    Finset.single_le_sum (f := fun i' => ∑ j : Fin d, |M i' j|)
      (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact hrow.trans (mul_le_mul_of_nonneg_right hleC (le_max_right R 0))

/-- Extended formulations are preserved under arbitrary linear images without adding inequalities. -/
theorem hasExtForm_linear_image {n m q : ℕ} {P : Set (Fin n → ℚ)}
    (L : Matrix (Fin m) (Fin n) ℚ) (hP : HasExtForm P q) :
    HasExtForm ((fun x => L *ᵥ x) '' P) q := by
  obtain ⟨p, d, S, M, hbdd, himg⟩ := hP
  refine ⟨p, d, S, L * M, hbdd, ?_⟩
  rw [← himg, Set.image_image]
  congr 1; funext y; exact (Matrix.mulVec_mulVec y L M).symm

/-- Extended formulations are preserved under affine maps `x ↦ L *ᵥ x + v₀` with zero extra
inequalities (by introducing one auxiliary coordinate `t = 1`). -/
theorem hasExtForm_affine_embed {n m q : ℕ} {P : Set (Fin n → ℚ)}
    (L : Matrix (Fin m) (Fin n) ℚ) (v₀ : Fin m → ℚ) (hP : HasExtForm P q) :
    HasExtForm ((fun x => L *ᵥ x + v₀) '' P) q := by
  obtain ⟨p, d, S, M, hbdd, himg⟩ := hP
  let S' : LinSys (p + 1) q (d + 1) :=
    { A := Matrix.of fun r c =>
        if hr : r.val < p then
          if hc : c.val < d then S.A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
        else
          if c.val = d then 1 else 0
      b := fun r => if hr : r.val < p then S.b ⟨r.val, hr⟩ else 1
      B := Matrix.of fun r c => if hc : c.val < d then S.B r ⟨c.val, hc⟩ else 0
      d := S.d }
  let M' : Matrix (Fin m) (Fin (d + 1)) ℚ := Matrix.of fun i c =>
    if hc : c.val < d then (L * M) i ⟨c.val, hc⟩ else v₀ i
  have hsplit_eq : ∀ z : Fin (d + 1) → ℚ,
      z ∈ S'.poly ↔ (fun j : Fin d => z (Fin.castSucc j)) ∈ S.poly ∧ z (Fin.last d) = 1 := by
    intro z
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨⟨funext fun a => ?_, fun r => ?_⟩, ?_⟩
      · have ha := congrFun hA (Fin.castSucc a)
        change (∑ c : Fin (d + 1), S'.A (Fin.castSucc a) c * z c) = S'.b (Fin.castSucc a) at ha
        rw [Fin.sum_univ_castSucc] at ha
        simpa [S', Matrix.mulVec, dotProduct, a.isLt] using ha
      · have hr := hB r
        change (∑ c : Fin (d + 1), S'.B r c * z c) ≤ S.d r at hr
        rw [Fin.sum_univ_castSucc] at hr
        simpa [S', Matrix.mulVec, dotProduct] using hr
      · have hl := congrFun hA (Fin.last p)
        change (∑ c : Fin (d + 1), S'.A (Fin.last p) c * z c) = S'.b (Fin.last p) at hl
        rw [Fin.sum_univ_castSucc] at hl
        have h0 : (∑ c : Fin d, S'.A (Fin.last p) (Fin.castSucc c) * z (Fin.castSucc c)) = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [S', c.isLt.ne]
        rw [h0, zero_add] at hl
        simpa [S'] using hl
    · rintro ⟨⟨hA, hB⟩, hlast⟩
      refine ⟨funext fun r => ?_, fun r => ?_⟩
      · change (∑ c : Fin (d + 1), S'.A r c * z c) = S'.b r
        rw [Fin.sum_univ_castSucc]
        by_cases hr : r.val < p
        · have h0 := congrFun hA ⟨r.val, hr⟩
          simpa [S', hr, Matrix.mulVec, dotProduct] using h0
        · have hsum0 : (∑ c : Fin d, S'.A r (Fin.castSucc c) * z (Fin.castSucc c)) = 0 :=
            Finset.sum_eq_zero fun c _ => by simp [S', hr, c.isLt.ne]
          rw [hsum0, zero_add]
          simpa [S', hr] using hlast
      · change (∑ c : Fin (d + 1), S'.B r c * z c) ≤ S.d r
        rw [Fin.sum_univ_castSucc]
        simpa [S', Matrix.mulVec, dotProduct] using hB r
  have hM'_eval : ∀ z : Fin (d + 1) → ℚ, z (Fin.last d) = 1 →
      M' *ᵥ z = L *ᵥ (M *ᵥ fun j : Fin d => z (Fin.castSucc j)) + v₀ := by
    intro z hlast
    ext i
    change (∑ c : Fin (d + 1), M' i c * z c) = _
    rw [Fin.sum_univ_castSucc, hlast]
    have hmul : (L *ᵥ (M *ᵥ fun j : Fin d => z (Fin.castSucc j))) i =
        ∑ j : Fin d, (L * M) i j * z (Fin.castSucc j) := by
      rw [Matrix.mulVec_mulVec]; rfl
    rw [Pi.add_apply, hmul]
    simp [M']
  refine ⟨p + 1, d + 1, S', M', ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hbdd
    refine ⟨max R 1, fun z hz c => ?_⟩
    obtain ⟨hy, hlast⟩ := (hsplit_eq z).mp hz
    by_cases hc : c.val < d
    · have hceq : c = Fin.castSucc ⟨c.val, hc⟩ := Fin.ext rfl
      rw [hceq]; exact (hR _ hy ⟨c.val, hc⟩).trans (le_max_left R 1)
    · have hceq : c = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hceq, hlast, abs_one]; exact le_max_right R 1
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hy, hlast⟩ := (hsplit_eq z).mp hz
      dsimp only
      rw [hM'_eval z hlast]
      exact ⟨M *ᵥ fun j : Fin d => z (Fin.castSucc j), himg ▸ ⟨_, hy, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← himg] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      let z : Fin (d + 1) → ℚ := fun c => if hc : c.val < d then y ⟨c.val, hc⟩ else 1
      have hz_cast : (fun j : Fin d => z (Fin.castSucc j)) = y :=
        funext fun j => by simp [z, j.isLt]
      have hz_last : z (Fin.last d) = 1 := by simp [z]
      have hz_mem : z ∈ S'.poly := (hsplit_eq z).mpr ⟨hz_cast ▸ hy, hz_last⟩
      exact ⟨z, hz_mem, by dsimp only; rw [hM'_eval z hz_last, hz_cast]⟩

/-- Intersecting a polytope with a hyperplane `{x ∈ P | c ⬝ᵥ x = δ}` adds one equality constraint
and zero inequality constraints (`xc` does not increase on faces). -/
theorem hasExtForm_face {n q : ℕ} {P : Set (Fin n → ℚ)} (c : Fin n → ℚ) (δ : ℚ)
    (hP : HasExtForm P q) :
    HasExtForm {x ∈ P | c ⬝ᵥ x = δ} q := by
  obtain ⟨p, d, S, M, hbdd, himg⟩ := hP
  let S' : LinSys (p + 1) q d :=
    { A := Matrix.of fun r j =>
        if hr : r.val < p then S.A ⟨r.val, hr⟩ j else (Mᵀ *ᵥ c) j
      b := fun r => if hr : r.val < p then S.b ⟨r.val, hr⟩ else δ
      B := S.B
      d := S.d }
  have hmem : ∀ y : Fin d → ℚ, y ∈ S'.poly ↔ y ∈ S.poly ∧ c ⬝ᵥ (M *ᵥ y) = δ := by
    intro y
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨⟨funext fun a => ?_, hB⟩, ?_⟩
      · have ha := congrFun hA (Fin.castSucc a)
        simpa [S', Matrix.mulVec, dotProduct, a.isLt] using ha
      · have hl := congrFun hA (Fin.last p)
        have hdot : (Mᵀ *ᵥ c) ⬝ᵥ y = δ := by simpa [S', Matrix.mulVec, dotProduct] using hl
        rwa [transpose_mulVec_dotProduct] at hdot
    · rintro ⟨⟨hA, hB⟩, hdot⟩
      refine ⟨funext fun r => ?_, hB⟩
      by_cases hr : r.val < p
      · simpa [S', hr, Matrix.mulVec, dotProduct] using congrFun hA ⟨r.val, hr⟩
      · simp only [S', Matrix.mulVec, dotProduct, Matrix.of_apply, hr, ↓reduceDIte]
        have htr := transpose_mulVec_dotProduct M c y
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using htr.trans hdot
  refine ⟨p + 1, d, S', M, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := hbdd
    exact ⟨R, fun y hy => hR y ((hmem y).mp hy).1⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyS, hdot⟩ := (hmem y).mp hy
      exact ⟨himg ▸ ⟨y, hyS, rfl⟩, hdot⟩
    · rintro ⟨hxP, hdot⟩
      rw [← himg] at hxP
      obtain ⟨y, hyS, rfl⟩ := hxP
      exact ⟨y, (hmem y).mpr ⟨hyS, hdot⟩, rfl⟩

/-- Extension complexity is monotone non-increasing on faces `{x ∈ P | c ⬝ᵥ x = δ}`. -/
theorem xc_face_le {n : ℕ} {P : Set (Fin n → ℚ)} (c : Fin n → ℚ) (δ : ℚ)
    (hex : ∃ q, HasExtForm P q) :
    xc {x ∈ P | c ⬝ᵥ x = δ} ≤ xc P :=
  xc_le_of_hasExtForm (hasExtForm_face c δ (hasExtForm_xc hex))

/-- Every nonempty finite convex hull `convexHull ℚ (V : Set (Fin n → ℚ))` admits a bounded
rational extended formulation (via the standard `|V|`-simplex). -/
theorem hasExtForm_finite_convexHull {n : ℕ} (V : Finset (Fin n → ℚ)) :
    HasExtForm (convexHull ℚ (V : Set (Fin n → ℚ))) V.card := by
  let m := V.card
  let eqv : {v // v ∈ V} ≃ Fin m := (Fintype.equivFin {v // v ∈ V}).trans
    (finCongr (Fintype.card_coe V))
  let vIdx : Fin m → Fin n → ℚ := fun j => (eqv.symm j).1
  let S : LinSys 1 m m :=
    { A := Matrix.of fun _ _ => 1
      b := fun _ => 1
      B := Matrix.of fun r c => if r = c then (-1) else 0
      d := 0 }
  let M : Matrix (Fin n) (Fin m) ℚ := Matrix.of fun i j => vIdx j i
  have hS_mem : ∀ lam : Fin m → ℚ, lam ∈ S.poly ↔ (∑ j : Fin m, lam j) = 1 ∧ ∀ j, 0 ≤ lam j := by
    intro lam
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨by simpa [S, Matrix.mulVec, dotProduct] using congrFun hA 0, fun j => ?_⟩
      have hj := hB j
      change (∑ c : Fin m, (if j = c then (-1 : ℚ) else 0) * lam c) ≤ 0 at hj
      rw [Finset.sum_eq_single j] at hj
      · simp at hj; linarith
      · intro c _ hne; simp [hne.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rintro ⟨hsum, hnn⟩
      refine ⟨funext fun r => ?_, fun j => ?_⟩
      · fin_cases r; simpa [S, Matrix.mulVec, dotProduct] using hsum
      · change (∑ c : Fin m, (if j = c then (-1 : ℚ) else 0) * lam c) ≤ 0
        rw [Finset.sum_eq_single j]
        · simp; linarith [hnn j]
        · intro c _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨1, m, S, M, ?_, ?_⟩
  · refine ⟨1, fun lam hlam j => ?_⟩
    obtain ⟨hsum, hnn⟩ := (hS_mem lam).mp hlam
    have hle : lam j ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
    rw [abs_of_nonneg (hnn j)]; exact hle
  · ext x
    constructor
    · rintro ⟨lam, hlam, rfl⟩
      obtain ⟨hsum, hnn⟩ := (hS_mem lam).mp hlam
      have hcm : M *ᵥ lam = Finset.univ.centerMass lam vIdx := by
        ext i
        simp [Finset.centerMass, hsum, Matrix.mulVec, dotProduct, M, mul_comm]
      dsimp only; rw [hcm]
      exact Finset.centerMass_mem_convexHull _ (fun j _ => hnn j) (by linarith)
        (fun j _ => (eqv.symm j).2)
    · intro hx
      rw [convexHull_eq] at hx
      rcases hx with ⟨ι, t, w, z, hw0, hw1, hzV, rfl⟩
      let lam : Fin m → ℚ := fun j => ∑ a ∈ t.filter (fun a => z a = vIdx j), w a
      have hlam_nn : ∀ j, 0 ≤ lam j := fun j =>
        Finset.sum_nonneg fun a ha => hw0 a (Finset.mem_filter.mp ha).1
      have hne_m : 0 < m := by
        obtain ⟨a₀, ha₀⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : ∑ a ∈ t, w a ≠ 0)
        exact Finset.card_pos.mpr ⟨z a₀, hzV a₀ ha₀⟩
      have hlam_sum : ∑ j : Fin m, lam j = 1 := by
        rw [← hw1]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := t) (t := (Finset.univ : Finset (Fin m)))
          (g := fun a => if ha : z a ∈ V then eqv ⟨z a, ha⟩ else ⟨0, hne_m⟩)
          (f := w) (fun _ _ => Finset.mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hat, hza⟩
          have hmem : z a ∈ V := hzV a hat
          simp only [hmem, ↓reduceDIte]
          exact ⟨hat, (eqv.eq_symm_apply).mp (Subtype.ext hza)⟩
        · rintro ⟨hat, heq⟩
          have hmem : z a ∈ V := hzV a hat
          simp only [hmem, ↓reduceDIte] at heq
          exact ⟨hat, congrArg Subtype.val ((eqv.eq_symm_apply).mpr heq)⟩
      refine ⟨lam, (hS_mem lam).mpr ⟨hlam_sum, hlam_nn⟩, ?_⟩
      ext i
      have hcm : t.centerMass w z i = ∑ a ∈ t, w a * z a i := by
        simp [Finset.centerMass, hw1]
      rw [hcm]
      change (∑ j : Fin m, vIdx j i * lam j) = _
      have hrew : ∑ j : Fin m, vIdx j i * lam j =
          ∑ j : Fin m, ∑ a ∈ t.filter (fun a => z a = vIdx j), w a * z a i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [lam]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2, mul_comm]
      rw [hrew]
      symm
      have hfib := Finset.sum_fiberwise_of_maps_to (s := t) (t := (Finset.univ : Finset (Fin m)))
        (g := fun a => if ha : z a ∈ V then eqv ⟨z a, ha⟩ else ⟨0, hne_m⟩)
        (f := fun a => w a * z a i) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hat, heq⟩
        have hmem : z a ∈ V := hzV a hat
        simp only [hmem, ↓reduceDIte] at heq
        exact ⟨hat, congrArg Subtype.val ((eqv.eq_symm_apply).mpr heq)⟩
      · rintro ⟨hat, hza⟩
        have hmem : z a ∈ V := hzV a hat
        simp only [hmem, ↓reduceDIte]
        exact ⟨hat, (eqv.eq_symm_apply).mp (Subtype.ext hza)⟩

/-- Lift a linear system `S : LinSys p q d` with projection `M : Matrix (Fin n) (Fin d) ℚ` and
pad dimensions to uniform `(Pmax, Dmax)` with zero extra inequality constraints (`q` unchanged),
so all components share the exact ambient dimension `n + Dmax` required by `balasSys`. -/
def liftPadSys {n p q d : ℕ} (Pmax Dmax : ℕ) (S : LinSys p q d) (M : Matrix (Fin n) (Fin d) ℚ) :
    LinSys (n + Pmax + Dmax) q (n + Dmax) where
  A := Matrix.of fun r c =>
    if hr1 : r.val < n then
      if c.val = r.val then 1
      else if hc : n ≤ c.val ∧ c.val - n < d then -M ⟨r.val, hr1⟩ ⟨c.val - n, hc.2⟩
      else 0
    else if hr2 : r.val - n < p then
      if hc : n ≤ c.val ∧ c.val - n < d then S.A ⟨r.val - n, hr2⟩ ⟨c.val - n, hc.2⟩
      else 0
    else if r.val ≥ n + Pmax then
      let j := r.val - (n + Pmax)
      if d ≤ j ∧ c.val = n + j then 1 else 0
    else 0
  b := fun r =>
    if r.val < n then 0
    else if hr2 : r.val - n < p then S.b ⟨r.val - n, hr2⟩
    else 0
  B := Matrix.of fun r c =>
    if hc : n ≤ c.val ∧ c.val - n < d then S.B r ⟨c.val - n, hc.2⟩ else 0
  d := S.d

/-- Membership characterization of `(liftPadSys Pmax Dmax S M).poly`. -/
theorem mem_liftPadSys_poly {n p q d Pmax Dmax : ℕ} (S : LinSys p q d)
    (M : Matrix (Fin n) (Fin d) ℚ) (hp : p ≤ Pmax) (hd : d ≤ Dmax)
    (z : Fin (n + Dmax) → ℚ) :
    z ∈ (liftPadSys Pmax Dmax S M).poly ↔
      (fun j : Fin d => z (Fin.natAdd n (Fin.castLE hd j))) ∈ S.poly ∧
      splitLeft z = M *ᵥ (fun j : Fin d => z (Fin.natAdd n (Fin.castLE hd j))) ∧
      ∀ j : Fin Dmax, d ≤ j.val → z (Fin.natAdd n j) = 0 := by
  let y : Fin d → ℚ := fun j => z (Fin.natAdd n (Fin.castLE hd j))
  have hsum_split : ∀ (f : Fin d → ℚ),
      (∑ j : Fin Dmax, (if hj : j.val < d then f ⟨j.val, hj⟩ else 0) * z (Fin.natAdd n j)) =
      ∑ j : Fin d, f j * y j := by
    intro f
    have hfilt : (∑ j : Fin Dmax, (if hj : j.val < d then f ⟨j.val, hj⟩ else 0) * z (Fin.natAdd n j)) =
        ∑ j ∈ (Finset.univ : Finset (Fin Dmax)).filter (fun j => j.val < d),
          (if hj : j.val < d then f ⟨j.val, hj⟩ else 0) * z (Fin.natAdd n j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_
      have hge : ¬ j.val < d := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hge]
    rw [hfilt]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq => Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq))
      (fun k _ => ⟨Fin.castLE hd k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => ?_)
    have hlt : j.val < d := (Finset.mem_filter.mp hj).2
    simp only [hlt, ↓reduceDIte, y]
    rfl
  have hB_eval : ∀ r : Fin q, ((liftPadSys Pmax Dmax S M).B *ᵥ z) r = (S.B *ᵥ y) r := fun r => by
    change (∑ c : Fin (n + Dmax), (liftPadSys Pmax Dmax S M).B r c * z c) =
      ∑ k : Fin d, S.B r k * y k
    rw [Fin.sum_univ_add]
    have hleft : (∑ k : Fin n, (liftPadSys Pmax Dmax S M).B r (Fin.castAdd Dmax k) *
        z (Fin.castAdd Dmax k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [liftPadSys, show ¬ n ≤ k.val by omega]
    rw [hleft, zero_add, ← hsum_split (fun k => S.B r k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < d <;> simp [liftPadSys, hlt]
  have hA_top : ∀ (r : Fin (n + Pmax + Dmax)) (hr1 : r.val < n),
      ((liftPadSys Pmax Dmax S M).A *ᵥ z) r = splitLeft z ⟨r.val, hr1⟩ - (M *ᵥ y) ⟨r.val, hr1⟩ := by
    intro r hr1
    let i : Fin n := ⟨r.val, hr1⟩
    change (∑ c : Fin (n + Dmax), (liftPadSys Pmax Dmax S M).A r c * z c) = _
    rw [Fin.sum_univ_add]
    have hleft : (∑ k : Fin n, (liftPadSys Pmax Dmax S M).A r (Fin.castAdd Dmax k) *
        z (Fin.castAdd Dmax k)) = splitLeft z i := by
      rw [Finset.sum_eq_single i]
      · simp [liftPadSys, hr1, i, splitLeft]
      · intro k _ hne
        have hne' : k.val ≠ r.val := fun h => hne (Fin.ext h)
        simp [liftPadSys, hr1, hne', show ¬ n ≤ k.val by omega]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hright : (∑ j : Fin Dmax, (liftPadSys Pmax Dmax S M).A r (Fin.natAdd n j) *
        z (Fin.natAdd n j)) = -(M *ᵥ y) i := by
      have hneg : ∑ k : Fin d, (-M i k) * y k = -(M *ᵥ y) i := by
        simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      rw [← hneg, ← hsum_split (fun k => -M i k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : n + j.val ≠ r.val := by omega
      by_cases hlt : j.val < d <;> simp [liftPadSys, hr1, hne, hlt, i]
    rw [hleft, hright, sub_eq_add_neg]
  have hA_mid : ∀ (r : Fin (n + Pmax + Dmax)) (hr1 : ¬ r.val < n) (hr2 : r.val - n < p),
      ((liftPadSys Pmax Dmax S M).A *ᵥ z) r = (S.A *ᵥ y) ⟨r.val - n, hr2⟩ := by
    intro r hr1 hr2
    change (∑ c : Fin (n + Dmax), (liftPadSys Pmax Dmax S M).A r c * z c) =
      ∑ k : Fin d, S.A ⟨r.val - n, hr2⟩ k * y k
    rw [Fin.sum_univ_add]
    have hleft : (∑ k : Fin n, (liftPadSys Pmax Dmax S M).A r (Fin.castAdd Dmax k) *
        z (Fin.castAdd Dmax k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [liftPadSys, hr1, hr2, show ¬ n ≤ k.val by omega]
    rw [hleft, zero_add, ← hsum_split (fun k => S.A ⟨r.val - n, hr2⟩ k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < d <;> simp [liftPadSys, hr1, hr2, hlt]
  have hA_bot : ∀ (r : Fin (n + Pmax + Dmax)) (hr1 : ¬ r.val < n) (hr2 : ¬ r.val - n < p)
      (hr3 : n + Pmax ≤ r.val),
      ((liftPadSys Pmax Dmax S M).A *ᵥ z) r =
        if d ≤ r.val - (n + Pmax) then z (Fin.natAdd n ⟨r.val - (n + Pmax), by omega⟩) else 0 := by
    intro r hr1 hr2 hr3
    let j : Fin Dmax := ⟨r.val - (n + Pmax), by omega⟩
    change (∑ c : Fin (n + Dmax), (liftPadSys Pmax Dmax S M).A r c * z c) = _
    rw [Fin.sum_univ_add]
    have hleft : (∑ k : Fin n, (liftPadSys Pmax Dmax S M).A r (Fin.castAdd Dmax k) *
        z (Fin.castAdd Dmax k)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hne : k.val ≠ n + (r.val - (n + Pmax)) := by omega
        simp [liftPadSys, hr1, hr2, hr3, hne]
    rw [hleft, zero_add]
    by_cases hj : d ≤ r.val - (n + Pmax)
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [liftPadSys, hr1, hr2, hr3, j, hj]
      · intro k _ hne
        have hne' : k.val ≠ r.val - (n + Pmax) := fun h => hne (Fin.ext (by simp [j, h]))
        simp [liftPadSys, hr1, hr2, hr3, hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ => by simp [liftPadSys, hr1, hr2, hr3, hj]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨funext fun a => ?_, fun r => (hB_eval r) ▸ hB r⟩, funext fun i => ?_, fun j hj => ?_⟩
    · let row : Fin (n + Pmax + Dmax) := ⟨n + a.val, by omega⟩
      have hr1 : ¬ row.val < n := by simp [row]
      have hr2 : row.val - n < p := by simp [row, a.isLt]
      have h := congrFun hA row
      rw [hA_mid row hr1 hr2] at h
      simpa [liftPadSys, row, hr1, hr2] using h
    · let row : Fin (n + Pmax + Dmax) := ⟨i.val, by omega⟩
      have h := congrFun hA row
      rw [hA_top row i.isLt] at h
      have hb0 : (liftPadSys Pmax Dmax S M).b row = 0 := by simp [liftPadSys, row, i.isLt]
      rw [hb0] at h; linarith
    · let row : Fin (n + Pmax + Dmax) := ⟨n + Pmax + j.val, by omega⟩
      have hr1 : ¬ row.val < n := by simp [row]; omega
      have hr2 : ¬ row.val - n < p := by simp [row]; omega
      have hr3 : n + Pmax ≤ row.val := by simp [row]
      have h := congrFun hA row
      rw [hA_bot row hr1 hr2 hr3] at h
      have hsub : row.val - (n + Pmax) = j.val := by simp [row]
      have hb0 : (liftPadSys Pmax Dmax S M).b row = 0 := by simp [liftPadSys, hr1, hr2]
      rw [hb0] at h
      simpa [hsub, hj] using h
  · rintro ⟨⟨hA, hB⟩, hsplit, hzero⟩
    refine ⟨funext fun r => ?_, fun r => (hB_eval r).symm ▸ hB r⟩
    by_cases hr1 : r.val < n
    · rw [hA_top r hr1, congrFun hsplit ⟨r.val, hr1⟩, sub_self]
      simp [liftPadSys, hr1]
    · by_cases hr2 : r.val - n < p
      · rw [hA_mid r hr1 hr2, congrFun hA ⟨r.val - n, hr2⟩]
        simp [liftPadSys, hr1, hr2]
      · by_cases hr3 : n + Pmax ≤ r.val
        · rw [hA_bot r hr1 hr2 hr3]
          have hb0 : (liftPadSys Pmax Dmax S M).b r = 0 := by simp [liftPadSys, hr1, hr2]
          rw [hb0]
          split_ifs with hj
          · exact hzero ⟨r.val - (n + Pmax), by omega⟩ hj
          · rfl
        · change (∑ c : Fin (n + Dmax), (liftPadSys Pmax Dmax S M).A r c * z c) = _
          have hb0 : (liftPadSys Pmax Dmax S M).b r = 0 := by simp [liftPadSys, hr1, hr2]
          rw [hb0]
          exact Finset.sum_eq_zero fun c _ => by simp [liftPadSys, hr1, hr2, hr3]

/-- **Theorem 10 (Balas 1985 / Feldmann & Rai IPEC 2021 — Uniform Union EF via Live
`BB23HomogenizationAndBalasCore.prop2_balas_compact`):**
If `k` nonempty polytopes `P : Fin k → Set (Fin n → ℚ)` each have a bounded rational extended
formulation of size `q`, then `convexHull ℚ (⋃ i, P i)` has a bounded rational extended
formulation of size `k * q + k` (equivalently `k + k * q`). -/
theorem theorem10_balas_uniform {k n q : ℕ} (P : Fin k → Set (Fin n → ℚ))
    (hne : ∀ i : Fin k, (P i).Nonempty) (hEF : ∀ i : Fin k, HasExtForm (P i) q) :
    HasExtForm (convexHull ℚ (⋃ i : Fin k, P i)) (k + k * q) := by
  -- Extract per-component systems and pad to uniform `(Pmax, Dmax)` with zero extra inequalities.
  let pOf : Fin k → ℕ := fun i => Classical.choose (hEF i)
  let dOf : Fin k → ℕ := fun i => Classical.choose (Classical.choose_spec (hEF i))
  let SOf : ∀ i : Fin k, LinSys (pOf i) q (dOf i) :=
    fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hEF i)))
  let MOf : ∀ i : Fin k, Matrix (Fin n) (Fin (dOf i)) ℚ :=
    fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEF i))))
  have hSpec : ∀ i : Fin k, IsBounded (SOf i).poly ∧ (fun y => MOf i *ᵥ y) '' (SOf i).poly = P i :=
    fun i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hEF i))))
  let Pmax : ℕ := Finset.univ.sup pOf
  let Dmax : ℕ := Finset.univ.sup dOf
  let hp : ∀ i : Fin k, pOf i ≤ Pmax := fun i => Finset.le_sup (Finset.mem_univ i)
  let hd : ∀ i : Fin k, dOf i ≤ Dmax := fun i => Finset.le_sup (Finset.mem_univ i)
  let SLift : Fin k → LinSys (n + Pmax + Dmax) q (n + Dmax) :=
    fun i => liftPadSys Pmax Dmax (SOf i) (MOf i)
  have hLift_img : ∀ i : Fin k, splitLeft '' (SLift i).poly = P i := fun i => by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hy, hsp, _⟩ := (mem_liftPadSys_poly (SOf i) (MOf i) (hp i) (hd i) z).mp hz
      rw [hsp, ← (hSpec i).2]; exact ⟨_, hy, rfl⟩
    · intro hx
      rw [← (hSpec i).2] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      let z : Fin (n + Dmax) → ℚ := fun c =>
        if hc : c.val < n then (MOf i *ᵥ y) ⟨c.val, hc⟩
        else if hlt : c.val - n < dOf i then y ⟨c.val - n, hlt⟩
        else 0
      have hz_y : (fun j : Fin (dOf i) => z (Fin.natAdd n (Fin.castLE (hd i) j))) = y := by
        ext j; simp [z, show ¬ n + j.val < n by omega, j.isLt]
      have hz_sp : splitLeft z = MOf i *ᵥ y := by
        ext r; simp [splitLeft, z, r.isLt]
      have hz_0 : ∀ j : Fin Dmax, dOf i ≤ j.val → z (Fin.natAdd n j) = 0 := fun j hj => by
        simp [z, show ¬ n + j.val < n by omega, show ¬ j.val < dOf i by omega]
      have hz_mem : z ∈ (SLift i).poly :=
        (mem_liftPadSys_poly (SOf i) (MOf i) (hp i) (hd i) z).mpr ⟨hz_y ▸ hy, hz_y.symm ▸ hz_sp, hz_0⟩
      exact ⟨z, hz_mem, hz_sp⟩
  have hLift_ne : ∀ i : Fin k, (SLift i).poly.Nonempty := fun i => by
    obtain ⟨x, hx⟩ := hne i
    rw [← hLift_img i] at hx
    obtain ⟨z, hz, _⟩ := hx
    exact ⟨z, hz⟩
  have hLift_bdd : ∀ i : Fin k, IsBounded (SLift i).poly := fun i => by
    obtain ⟨R₁, hR₁⟩ := (hSpec i).1
    obtain ⟨R₂, hR₂⟩ := isBounded_mulVec_image (MOf i) (hSpec i).1
    refine ⟨max (max R₁ R₂) 0, fun z hz c => ?_⟩
    obtain ⟨hy, hsp, h0⟩ := (mem_liftPadSys_poly (SOf i) (MOf i) (hp i) (hd i) z).mp hz
    by_cases hc : c.val < n
    · have hceq : z c = splitLeft z ⟨c.val, hc⟩ := rfl
      rw [hceq, hsp]
      exact (hR₂ _ ⟨_, hy, rfl⟩ ⟨c.val, hc⟩).trans ((le_max_right R₁ R₂).trans (le_max_left _ 0))
    · let j : Fin Dmax := ⟨c.val - n, by omega⟩
      have hceq : c = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
      rw [hceq]
      by_cases hlt : j.val < dOf i
      · have hjeq : j = Fin.castLE (hd i) ⟨j.val, hlt⟩ := Fin.ext rfl
        rw [hjeq]
        exact (hR₁ _ hy ⟨j.val, hlt⟩).trans ((le_max_left R₁ R₂).trans (le_max_left _ 0))
      · rw [h0 j (by omega), abs_zero]; exact le_max_right _ 0
  -- Invoke live `BB23HomogenizationAndBalasCore.prop2_balas_compact` directly!
  have hbalas := prop2_balas_compact SLift hLift_ne hLift_bdd
  have hpoly_eq := balasSys_poly SLift
  let Ntot : ℕ := n + Dmax
  let Bsys := balasSys SLift
  -- Reindex inequality count from `k * q + k` to `k + k * q`.
  let eqQ : Fin (k + k * q) ≃ Fin (k * q + k) := finCongr (Nat.add_comm k (k * q))
  let Sfinal : LinSys (Ntot + (1 + k * (n + Pmax + Dmax))) (k + k * q)
      (Ntot + (k * Ntot + k)) :=
    { A := Bsys.A
      b := Bsys.b
      B := Matrix.of fun r c => Bsys.B (eqQ r) c
      d := fun r => Bsys.d (eqQ r) }
  have hSfinal_poly : Sfinal.poly = balasPoly SLift := by
    rw [← hpoly_eq]
    ext z
    simp only [LinSys.poly, Set.mem_ofPred_eq, Sfinal]
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨hA, fun r => ?_⟩
      simpa [Matrix.mulVec, dotProduct] using hB (eqQ.symm r)
    · rintro ⟨hA, hB⟩
      refine ⟨hA, fun r => ?_⟩
      simpa [Matrix.mulVec, dotProduct] using hB (eqQ r)
  -- Linear projection matrix `Mproj` extracting `splitLeft (balasX z) : Fin n → ℚ`.
  let Mproj : Matrix (Fin n) (Fin (Ntot + (k * Ntot + k))) ℚ :=
    Matrix.of fun i c => if c.val = i.val then 1 else 0
  have hMproj_eval : ∀ z : Fin (Ntot + (k * Ntot + k)) → ℚ,
      Mproj *ᵥ z = splitLeft (balasX z) := fun z => by
    ext i
    change (∑ c : Fin (Ntot + (k * Ntot + k)), Mproj i c * z c) = _
    let c₀ : Fin (Ntot + (k * Ntot + k)) := Fin.castAdd (k * Ntot + k) (Fin.castAdd Dmax i)
    rw [Finset.sum_eq_single c₀]
    · simp only [Mproj, Matrix.of_apply, c₀, Fin.val_castAdd, ↓reduceIte, one_mul,
        splitLeft, balasX]
      rfl
    · intro c _ hne
      have hne' : c.val ≠ i.val := fun h => hne (Fin.ext (by simpa [c₀] using h))
      simp [Mproj, hne']
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨_, _, Sfinal, Mproj, hSfinal_poly ▸ hbalas.2.1, ?_⟩
  rw [hSfinal_poly]
  have hcomp : (fun z => Mproj *ᵥ z) '' balasPoly SLift =
      splitLeft '' (balasX '' balasPoly SLift) := by
    rw [Set.image_image]; congr 1; funext z; exact hMproj_eval z
  rw [hcomp, hbalas.2.2]
  let Lsplit : (Fin Ntot → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := splitLeft
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change Lsplit '' convexHull ℚ (⋃ i : Fin k, (SLift i).poly) = _
  rw [LinearMap.image_convexHull, Set.image_iUnion]
  congr 1; apply Set.iUnion_congr; intro i; exact hLift_img i

/-- Corollary of Theorem 10 directly on `xc`. -/
theorem xc_iUnion_le {k n q : ℕ} (P : Fin k → Set (Fin n → ℚ))
    (hne : ∀ i : Fin k, (P i).Nonempty) (hEF : ∀ i : Fin k, HasExtForm (P i) q) :
    xc (convexHull ℚ (⋃ i : Fin k, P i)) ≤ k + k * q :=
  xc_le_of_hasExtForm (theorem10_balas_uniform P hne hEF)

end ExtendedFormulations

/-! ## Section 2: Undirected Steiner Trees, Hamiltonian Paths, and Lemma 9 -/

section SteinerAndHamPath

/-- Vertex-list walk in an undirected simple subgraph `H : Finset (KEdge n)`. -/
inductive IsVWalk {n : ℕ} (H : Finset (KEdge n)) : List (Fin n) → Prop where
  -- Single-vertex trivial walk.
  | single (u : Fin n) : IsVWalk H [u]
  -- Prepending an adjacent edge `s(u, v) ∈ H` to a walk starting at `v`.
  | cons {u v : Fin n} {r : List (Fin n)} :
      (∃ e ∈ H, e.1 = s(u, v)) → IsVWalk H (v :: r) → IsVWalk H (u :: v :: r)

/-- Every `IsVWalk H L` is nonempty. -/
theorem IsVWalk.ne_nil {n : ℕ} {H : Finset (KEdge n)} {L : List (Fin n)} (h : IsVWalk H L) :
    L ≠ [] := by
  cases h <;> exact List.cons_ne_nil _ _

/-- Monotonicity of `IsVWalk` under edge inclusion. -/
theorem IsVWalk.mono {n : ℕ} {H₁ H₂ : Finset (KEdge n)} (hsub : H₁ ⊆ H₂) {L : List (Fin n)}
    (h : IsVWalk H₁ L) : IsVWalk H₂ L := by
  induction h with
  | single u => exact IsVWalk.single u
  | cons hadj _ ih =>
    obtain ⟨e, he, heq⟩ := hadj
    exact IsVWalk.cons ⟨e, hsub he, heq⟩ ih

/-- Concatenation of walks sharing the junction vertex `v`: `(L₁ ++ [v])` and `(v :: L₂)`. -/
theorem IsVWalk.append_mid {n : ℕ} {H : Finset (KEdge n)} {L₁ L₂ : List (Fin n)} {v : Fin n}
    (h₁ : IsVWalk H (L₁ ++ [v])) (h₂ : IsVWalk H (v :: L₂)) : IsVWalk H (L₁ ++ v :: L₂) := by
  induction L₁ with
  | nil => exact h₂
  | cons a r ih =>
    cases r with
    | nil =>
      cases h₁ with
      | cons hadj _ => exact IsVWalk.cons hadj h₂
    | cons b r' =>
      cases h₁ with
      | cons hadj hrest => exact IsVWalk.cons hadj (ih hrest)

/-- Reversing an undirected vertex walk. -/
theorem IsVWalk.reverse {n : ℕ} {H : Finset (KEdge n)} {L : List (Fin n)} (h : IsVWalk H L) :
    IsVWalk H L.reverse := by
  induction h with
  | single u => exact IsVWalk.single u
  | @cons u v r hadj _ ih =>
    obtain ⟨e, he, heq⟩ := hadj
    have hstep : IsVWalk H [v, u] := IsVWalk.cons ⟨e, he, heq.trans (Sym2.eq_swap)⟩ (IsVWalk.single u)
    have hrev : (u :: v :: r).reverse = r.reverse ++ v :: [u] := by simp [List.append_assoc]
    rw [hrev]
    exact IsVWalk.append_mid (by simpa using ih) hstep

/-- Splitting a walk `IsVWalk H L` at any vertex `x ∈ L` preserves the suffix walk to the same
endpoint. -/
theorem IsVWalk.drop_to_vertex {n : ℕ} {H : Finset (KEdge n)} {L : List (Fin n)}
    (h : IsVWalk H L) {x : Fin n} (hx : x ∈ L) :
    ∃ L' : List (Fin n), IsVWalk H L' ∧ L' <:+ L ∧
      ∃ hne : L' ≠ [], L'.head hne = x ∧ L'.getLast hne = L.getLast h.ne_nil := by
  induction h with
  | single u =>
    have hxu : x = u := List.mem_singleton.mp hx
    subst hxu
    exact ⟨[x], IsVWalk.single x, List.suffix_refl _, List.cons_ne_nil _ _, rfl, rfl⟩
  | @cons u v r hadj hr ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨x :: v :: r, IsVWalk.cons hadj hr, List.suffix_refl _, List.cons_ne_nil _ _, rfl, rfl⟩
    · obtain ⟨L', hL', hsuf, hne, hhd, hlast⟩ := ih hm
      refine ⟨L', hL', hsuf.trans (List.suffix_cons u (v :: r)), hne, hhd, ?_⟩
      simpa [List.getLast_cons (List.cons_ne_nil v r)] using hlast

/-- Undirected reachability between `u` and `v` in `H`. -/
def UndirReach {n : ℕ} (H : Finset (KEdge n)) (u v : Fin n) : Prop :=
  ∃ L : List (Fin n), IsVWalk H L ∧ ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v

/-- Reflexivity of `UndirReach`. -/
theorem UndirReach.refl {n : ℕ} (H : Finset (KEdge n)) (u : Fin n) : UndirReach H u u :=
  ⟨[u], IsVWalk.single u, List.cons_ne_nil _ _, rfl, rfl⟩

/-- Symmetry of `UndirReach`. -/
theorem UndirReach.symm {n : ℕ} {H : Finset (KEdge n)} {u v : Fin n} (h : UndirReach H u v) :
    UndirReach H v u := by
  obtain ⟨L, hL, hne, hhd, hlast⟩ := h
  refine ⟨L.reverse, hL.reverse, List.reverse_ne_nil_iff.mpr hne, ?_, ?_⟩
  · rw [List.head_reverse]; exact hlast
  · rw [List.getLast_reverse]; exact hhd

/-- Transitivity of `UndirReach`. -/
theorem UndirReach.trans {n : ℕ} {H : Finset (KEdge n)} {u v w : Fin n}
    (h₁ : UndirReach H u v) (h₂ : UndirReach H v w) : UndirReach H u w := by
  obtain ⟨L₁, hL₁, hne₁, hhd₁, hlast₁⟩ := h₁
  obtain ⟨L₂, hL₂, hne₂, hhd₂, hlast₂⟩ := h₂
  obtain ⟨p₁, rfl⟩ : ∃ p₁, L₁ = p₁ ++ [v] := by
    refine ⟨L₁.dropLast, ?_⟩
    conv_lhs => rw [← List.dropLast_append_getLast hne₁, hlast₁]
  cases L₂ with
  | nil => exact absurd rfl hne₂
  | cons v' r₂ =>
    simp only [List.head_cons] at hhd₂; subst v'
    refine ⟨p₁ ++ v :: r₂, hL₁.append_mid hL₂, by simp, ?_, ?_⟩
    · cases p₁ with
      | nil => simpa using hhd₁
      | cons a p₁' => simpa using hhd₁
    · simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v r₂)]
      exact hlast₂

/-- Every `UndirReach H u v` is witnessed by a vertex-simple (`Nodup`) walk `L`. -/
theorem exists_simple_vwalk {n : ℕ} {H : Finset (KEdge n)} {u v : Fin n}
    (h : UndirReach H u v) :
    ∃ L : List (Fin n), IsVWalk H L ∧ L.Nodup ∧
      ∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v := by
  suffices hgen : ∀ k (L : List (Fin n)) (hL : IsVWalk H L), L.length ≤ k →
      ∃ L' : List (Fin n), IsVWalk H L' ∧ L'.Nodup ∧
        ∃ hne : L' ≠ [], L'.head hne = L.head hL.ne_nil ∧
          L'.getLast hne = L.getLast hL.ne_nil by
    obtain ⟨L, hL, hne, hhd, hlast⟩ := h
    obtain ⟨L', hL', hnd, hne', hhd', hlast'⟩ := hgen L.length L hL le_rfl
    exact ⟨L', hL', hnd, hne', hhd'.trans hhd, hlast'.trans hlast⟩
  intro k
  induction k with
  | zero => intro L hL hlen; exact absurd (List.length_eq_zero_iff.mp (by omega)) hL.ne_nil
  | succ k ih =>
    intro L hL hlen
    cases hL with
    | single a => exact ⟨[a], IsVWalk.single a, List.nodup_singleton a, List.cons_ne_nil _ _, rfl, rfl⟩
    | @cons a b r hadj hr =>
      by_cases ha : a ∈ b :: r
      · obtain ⟨L₁, hL₁, hsuf₁, hne₁, hhd₁, hlast₁⟩ := hr.drop_to_vertex ha
        have hle_k : L₁.length ≤ k := by
          have h1 := hsuf₁.length_le; simp at hlen h1; omega
        obtain ⟨L', hL', hnd', hne', hhd', hlast'⟩ := ih L₁ hL₁ hle_k
        refine ⟨L', hL', hnd', hne', hhd'.trans hhd₁, hlast'.trans ?_⟩
        simpa [List.getLast_cons (List.cons_ne_nil b r)] using hlast₁
      · have hle_k : (b :: r).length ≤ k := by simp at hlen ⊢; omega
        obtain ⟨L', hL', hnd', hne', hhd', hlast'⟩ := ih (b :: r) hr hle_k
        cases L' with
        | nil => exact absurd rfl hne'
        | cons b' r' =>
          simp only [List.head_cons] at hhd'; subst b'
          by_cases ha' : a ∈ b :: r'
          · obtain ⟨L₂, hL₂, hsuf₂, hne₂, hhd₂, hlast₂⟩ := hL'.drop_to_vertex ha'
            refine ⟨L₂, hL₂, hnd'.sublist hsuf₂.sublist, hne₂, hhd₂, ?_⟩
            simpa [List.getLast_cons (List.cons_ne_nil b r)] using hlast₂.trans hlast'
          · refine ⟨a :: b :: r', IsVWalk.cons hadj hL', List.nodup_cons.mpr ⟨ha', hnd'⟩,
              List.cons_ne_nil _ _, rfl, ?_⟩
            simpa [List.getLast_cons (List.cons_ne_nil b r),
              List.getLast_cons (List.cons_ne_nil b r')] using hlast'

/-- Edge subset of `H` traversed consecutively by a vertex list `L`. -/
def pathEdges {n : ℕ} (H : Finset (KEdge n)) (L : List (Fin n)) : Finset (KEdge n) :=
  H.filter fun e => ∃ i : Fin (L.length - 1), e.1 = s(L[i.val]'(by omega), L[i.val + 1]'(by omega))

/-- Membership characterization of `pathEdges H L`. -/
theorem mem_pathEdges {n : ℕ} {H : Finset (KEdge n)} {L : List (Fin n)} {e : KEdge n} :
    e ∈ pathEdges H L ↔
      e ∈ H ∧ ∃ (i : ℕ) (hi : i + 1 < L.length), e.1 = s(L[i]'(by omega), L[i + 1]'hi) := by
  unfold pathEdges
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨heH, i, heq⟩; exact ⟨heH, i.val, by omega, heq⟩
  · rintro ⟨heH, i, hi, heq⟩; exact ⟨heH, ⟨i, by omega⟩, heq⟩

/-- A walk `IsVWalk H L` remains a walk in `pathEdges H L`. -/
theorem isVWalk_pathEdges {n : ℕ} {H : Finset (KEdge n)} {L : List (Fin n)} (h : IsVWalk H L) :
    IsVWalk (pathEdges H L) L := by
  suffices hgen : ∀ (k : ℕ) (p : List (Fin n)) (_hlen : k + p.length = L.length),
      (∀ (i : ℕ) (hi : i < p.length), p[i]'hi = L[k + i]'(by omega)) →
      IsVWalk H p → IsVWalk (pathEdges H L) p by
    exact hgen 0 L (by simp) (fun i hi => by simp) h
  intro k p
  induction p generalizing k with
  | nil => intro _ _ hp; exact absurd rfl hp.ne_nil
  | cons a r ih =>
    intro hlen hget hp
    cases hp with
    | single _ => exact IsVWalk.single a
    | @cons _ b r' hadj hr =>
      obtain ⟨e, heH, heq⟩ := hadj
      have hk1 : k + 1 < L.length := by simp at hlen; omega
      have h0 : a = L[k]'(by omega) := hget 0 (by simp)
      have h1 : b = L[k + 1]'hk1 := hget 1 (by simp)
      have he_mem : e ∈ pathEdges H L :=
        mem_pathEdges.mpr ⟨heH, k, hk1, heq.trans (by rw [h0, h1])⟩
      refine IsVWalk.cons ⟨e, he_mem, heq⟩ (ih (k + 1) (by simp at hlen ⊢; omega) ?_ hr)
      intro i hi
      have := hget (i + 1) (by simp at hi ⊢; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- Every simple walk `L` (`IsVWalk H L`, `L.Nodup`) traverses exactly `L.length - 1` edges. -/
theorem card_pathEdges_eq {n : ℕ} {H : Finset (KEdge n)} {L : List (Fin n)}
    (hL : IsVWalk H L) (hnd : L.Nodup) : (pathEdges H L).card = L.length - 1 := by
  have hstep : ∀ (i : ℕ) (hi : i + 1 < L.length),
      ∃ e ∈ H, e.1 = s(L[i]'(by omega), L[i + 1]'hi) := by
    clear hnd
    induction hL with
    | single _ => intro i hi; simp at hi
    | @cons a b r hadj hr ih =>
      intro i hi
      cases i with
      | zero => exact hadj
      | succ i' => exact ih i' (by simp at hi ⊢; omega)
  let mkE : Fin (L.length - 1) → KEdge n := fun i =>
    Classical.choose (hstep i.val (by have := hL.ne_nil; have := List.length_pos_of_ne_nil this; omega))
  have hmkE_spec : ∀ i : Fin (L.length - 1),
      mkE i ∈ H ∧ (mkE i).1 = s(L[i.val]'(by omega), L[i.val + 1]'(by
        have := List.length_pos_of_ne_nil hL.ne_nil; omega)) :=
    fun i => Classical.choose_spec (hstep i.val _)
  have hmkE_inj : Function.Injective mkE := by
    intro i j heq
    have hs : s(L[i.val]'(by omega), L[i.val + 1]'(by have := List.length_pos_of_ne_nil hL.ne_nil; omega)) =
        s(L[j.val]'(by omega), L[j.val + 1]'(by have := List.length_pos_of_ne_nil hL.ne_nil; omega)) :=
      (hmkE_spec i).2.symm.trans ((congrArg Subtype.val heq).trans (hmkE_spec j).2)
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
    · have hi1 := (List.Nodup.getElem_inj_iff hnd).mp h1
      have hi2 := (List.Nodup.getElem_inj_iff hnd).mp h2
      omega
  have hset : pathEdges H L = Finset.univ.image mkE := by
    ext e
    rw [mem_pathEdges, Finset.mem_image]
    constructor
    · rintro ⟨_, i, hi, heq⟩
      let idx : Fin (L.length - 1) := ⟨i, by omega⟩
      exact ⟨idx, Finset.mem_univ _, Subtype.ext ((hmkE_spec idx).2.trans heq.symm)⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨(hmkE_spec i).1, i.val, by have := List.length_pos_of_ne_nil hL.ne_nil; omega,
        (hmkE_spec i).2⟩
  rw [hset, Finset.card_image_of_injective _ hmkE_inj, Finset.card_univ, Fintype.card_fin]

/-- Edge subset `H` connects every pair of terminals in `T`. -/
def SpansTerms {n : ℕ} (T : Finset (Fin n)) (H : Finset (KEdge n)) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, UndirReach H u v

/-- Undirected Steiner tree for terminal set `T` in simple graph `G ⊆ E(K_n)`:
an inclusion-minimal edge subset `H ⊆ G` connecting all terminals in `T`. -/
def IsSteinerTree {n : ℕ} (G : Finset (KEdge n)) (T : Finset (Fin n))
    (H : Finset (KEdge n)) : Prop :=
  H ⊆ G ∧ SpansTerms T H ∧ ∀ H' : Finset (KEdge n), H' ⊂ H → ¬ SpansTerms T H'

/-- Hamiltonian `u–v` path in simple graph `G ⊆ E(K_n)`: edge set of a length-`n` vertex-simple
ordering `L` starting at `u` and ending at `v`. -/
def IsHamPath {n : ℕ} (G : Finset (KEdge n)) (u v : Fin n) (H : Finset (KEdge n)) : Prop :=
  H ⊆ G ∧ ∃ L : List (Fin n), L.length = n ∧ L.Nodup ∧
    (∃ hne : L ≠ [], L.head hne = u ∧ L.getLast hne = v) ∧
    ∀ e : KEdge n, e ∈ H ↔
      ∃ (i : ℕ) (hi : i + 1 < L.length), e.1 = s(L[i]'(by omega), L[i + 1]'hi)

/-- Steiner tree polytope `stPoly G T ⊆ ℚ^{|E(K_n)|}`: convex hull of characteristic vectors of
all Steiner trees for `T` in `G`. -/
noncomputable def stPoly {n : ℕ} (G : Finset (KEdge n)) (T : Finset (Fin n)) :
    Set (Fin (Fintype.card (KEdge n)) → ℚ) :=
  convexHull ℚ {x | ∃ H : Finset (KEdge n), IsSteinerTree G T H ∧ x = chiHam H}

/-- Hamiltonian `u–v` path polytope `hpPoly G u v ⊆ ℚ^{|E(K_n)|}`: convex hull of characteristic
vectors of all Hamiltonian `u–v` paths in `G`. -/
noncomputable def hpPoly {n : ℕ} (G : Finset (KEdge n)) (u v : Fin n) :
    Set (Fin (Fintype.card (KEdge n)) → ℚ) :=
  convexHull ℚ {x | ∃ H : Finset (KEdge n), IsHamPath G u v H ∧ x = chiHam H}

/-- Helper: `1 ⬝ᵥ chiHam H = (H.card : ℚ)`. -/
theorem ones_dot_chiHam {n : ℕ} (H : Finset (KEdge n)) :
    (fun _ : Fin (Fintype.card (KEdge n)) => (1 : ℚ)) ⬝ᵥ chiHam H = (H.card : ℚ) := by
  simp only [dotProduct, one_mul, chiHam]
  have hsum : (∑ j : Fin (Fintype.card (KEdge n)),
      if (Fintype.equivFin (KEdge n)).symm j ∈ H then (1 : ℚ) else 0) =
      ∑ e : KEdge n, if e ∈ H then (1 : ℚ) else 0 :=
    Fintype.sum_equiv (Fintype.equivFin (KEdge n)).symm _ _ (fun _ => rfl)
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Every Steiner tree for two terminals `{u, v}` has at most `n - 1` edges. -/
theorem st_two_card_le {n : ℕ} {G : Finset (KEdge n)} {u v : Fin n} {H : Finset (KEdge n)}
    (hH : IsSteinerTree G {u, v} H) : H.card ≤ n - 1 := by
  have huv : UndirReach H u v := hH.2.1 u (by simp) v (by simp)
  obtain ⟨L, hL, hnd, hne, hhd, hlast⟩ := exists_simple_vwalk huv
  have hsub : pathEdges H L ⊆ H := Finset.filter_subset _ _
  have hspan : SpansTerms {u, v} (pathEdges H L) := by
    have hreach : UndirReach (pathEdges H L) u v := ⟨L, isVWalk_pathEdges hL, hne, hhd, hlast⟩
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact UndirReach.refl _ _
    · exact hreach
    · exact hreach.symm
    · exact UndirReach.refl _ _
  have heq : pathEdges H L = H := by
    by_contra hneq
    exact hH.2.2 (pathEdges H L) (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩) hspan
  have hlen_le : L.length ≤ n := by
    have := hnd.length_le_card; simpa using this
  rw [← heq, card_pathEdges_eq hL hnd]; omega

/-- **Lemma 9 (Combinatorial Characterization):** A subgraph `H` is a Steiner tree for `{u, v}`
with `n - 1` edges if and only if `H` is a Hamiltonian `u–v` path. -/
theorem lemma9_st_card_iff_hp {n : ℕ} {G : Finset (KEdge n)} {u v : Fin n} {H : Finset (KEdge n)} :
    (IsSteinerTree G {u, v} H ∧ H.card = n - 1) ↔ IsHamPath G u v H := by
  constructor
  · rintro ⟨hH, hcard⟩
    have huv : UndirReach H u v := hH.2.1 u (by simp) v (by simp)
    obtain ⟨L, hL, hnd, hne, hhd, hlast⟩ := exists_simple_vwalk huv
    have hsub : pathEdges H L ⊆ H := Finset.filter_subset _ _
    have hspan : SpansTerms {u, v} (pathEdges H L) := by
      have hreach : UndirReach (pathEdges H L) u v := ⟨L, isVWalk_pathEdges hL, hne, hhd, hlast⟩
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact UndirReach.refl _ _
      · exact hreach
      · exact hreach.symm
      · exact UndirReach.refl _ _
    have heq : pathEdges H L = H := by
      by_contra hneq
      exact hH.2.2 (pathEdges H L) (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩) hspan
    have hlen_le : L.length ≤ n := by have := hnd.length_le_card; simpa using this
    have hlen_eq : L.length = n := by
      have hc := card_pathEdges_eq hL hnd
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
      rw [heq, hcard] at hc; omega
    refine ⟨hH.1, L, hlen_eq, hnd, ⟨hne, hhd, hlast⟩, fun e => ?_⟩
    constructor
    · intro he; rw [← heq] at he; exact (mem_pathEdges.mp he).2
    · rintro ⟨i, hi, he_eq⟩
      have hstep : ∀ {p : List (Fin n)}, IsVWalk H p →
          ∀ {j : ℕ} (hj : j + 1 < p.length),
            ∃ e₀ ∈ H, e₀.1 = s(p[j]'(by omega), p[j + 1]'hj) := by
        intro p hp
        induction hp with
        | single _ => intro j hj; simp at hj
        | @cons a b r hadj _ ih =>
          intro j hj
          cases j with
          | zero => exact hadj
          | succ j' => exact ih (by simp at hj ⊢; omega)
      obtain ⟨e₀, he₀H, he₀_eq⟩ := hstep hL hi
      have : e = e₀ := Subtype.ext (he_eq.trans he₀_eq.symm)
      exact this ▸ he₀H
  · rintro ⟨hHG, L, hlen, hnd, ⟨hne, hhd, hlast⟩, hmem⟩
    have hwalk : IsVWalk H L := by
      suffices hgen : ∀ (k : ℕ) (p : List (Fin n)) (_hlp : k + p.length = L.length),
          (∀ (i : ℕ) (hi : i < p.length), p[i]'hi = L[k + i]'(by omega)) →
          p ≠ [] → IsVWalk H p by
        exact hgen 0 L (by simp) (fun i hi => by simp) hne
      intro k p
      induction p generalizing k with
      | nil => intro _ _ hne'; exact absurd rfl hne'
      | cons a r ih =>
        intro hlp hget _
        cases r with
        | nil => exact IsVWalk.single a
        | cons b r' =>
          have hk1 : k + 1 < L.length := by simp at hlp; omega
          have h0 : a = L[k]'(by omega) := hget 0 (by simp)
          have h1 : b = L[k + 1]'hk1 := hget 1 (by simp)
          have hne_ab : a ≠ b := by
            rw [h0, h1]; intro heq
            have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
          let e : KEdge n := ⟨s(a, b), by simp [Sym2.IsDiag, hne_ab]⟩
          have heH : e ∈ H := (hmem e).mpr ⟨k, hk1, by simp [e, h0, h1]⟩
          refine IsVWalk.cons ⟨e, heH, rfl⟩
            (ih (k + 1) (by simp at hlp ⊢; omega) ?_ (List.cons_ne_nil b r'))
          intro i hi
          have := hget (i + 1) (by simp at hi ⊢; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    have hpe : pathEdges H L = H := by
      ext e; rw [mem_pathEdges, and_iff_left_iff_imp]
      exact (hmem e).mp
    have hcard : H.card = n - 1 := by
      rw [← hpe, card_pathEdges_eq hwalk hnd, hlen]
    have hspan : SpansTerms {u, v} H := by
      have hreach : UndirReach H u v := ⟨L, hwalk, hne, hhd, hlast⟩
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact UndirReach.refl _ _
      · exact hreach
      · exact hreach.symm
      · exact UndirReach.refl _ _
    refine ⟨⟨hHG, hspan, fun H' hss hspan' => ?_⟩, hcard⟩
    obtain ⟨e, heH, heNot⟩ := Finset.exists_of_ssubset hss
    obtain ⟨k, hk, hek⟩ := (hmem e).mp heH
    -- Cut `Left = {L[j] | j ≤ k}` separates `u = L[0]` from `v = L[n-1]` in `H'`.
    let inLeft : Fin n → Prop := fun x => ∃ (j : ℕ) (hj : j < L.length), j ≤ k ∧ L[j]'hj = x
    have hu_left : inLeft u := ⟨0, List.length_pos_of_ne_nil hne, Nat.zero_le k, by
      rw [← hhd, List.head_eq_getElem_zero]⟩
    have hv_not_left : ¬ inLeft v := by
      rintro ⟨j, hj, hjk, hjv⟩
      have hlast_eq : L[L.length - 1]'(by omega) = v := by
        rw [← hlast, List.getLast_eq_getElem]
      have := (List.Nodup.getElem_inj_iff hnd).mp (hjv.trans hlast_eq.symm)
      omega
    have hno_cross : ∀ x y : Fin n, inLeft x → (∃ e' ∈ H', e'.1 = s(x, y)) → inLeft y := by
      rintro x y ⟨jx, hjx, hjxk, rfl⟩ ⟨e', he'H', he'eq⟩
      obtain ⟨i, hi, hei⟩ := (hmem e').mp (hss.subset he'H')
      have hs : s(L[jx]'hjx, y) = s(L[i]'(by omega), L[i + 1]'hi) := he'eq.symm.trans hei
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have hji : jx = i := (List.Nodup.getElem_inj_iff hnd).mp h1
        have hine : i ≠ k := by
          intro hik; subst hik
          have : e' = e := Subtype.ext (hei.trans hek.symm)
          exact heNot (this ▸ he'H')
        exact ⟨i + 1, hi, by omega, rfl⟩
      · have hji : jx = i + 1 := (List.Nodup.getElem_inj_iff hnd).mp h1
        exact ⟨i, by omega, by omega, rfl⟩
    obtain ⟨q, hq, hqne, hqhd, hqlast⟩ := hspan' u (by simp) v (by simp)
    have hstay : ∀ {p : List (Fin n)} (hp : IsVWalk H' p),
        inLeft (p.head hp.ne_nil) → inLeft (p.getLast hp.ne_nil) := by
      intro p hp
      induction hp with
      | single _ => exact id
      | @cons a b r hadj hr ih =>
        intro ha
        have hb := hno_cross a b ha hadj
        simpa [List.getLast_cons (List.cons_ne_nil b r)] using ih hb
    exact hv_not_left (hqlast ▸ hstay hq (hqhd.symm ▸ hu_left))

/-- **Lemma 9 (Polyhedral Face Identity via Live `FioriniP13.convexHull_face_eq_filter`):**
For any simple graph `G ⊆ E(K_n)` and terminals `u, v : Fin n`, `hpPoly G u v` is the exact face
`{x ∈ stPoly G {u, v} | 1 ⬝ᵥ x = n - 1}`. -/
theorem lemma9_hp_eq_st_face {n : ℕ} (G : Finset (KEdge n)) (u v : Fin n) :
    hpPoly G u v =
      {x ∈ stPoly G {u, v} |
        (fun _ : Fin (Fintype.card (KEdge n)) => (1 : ℚ)) ⬝ᵥ x = ((n - 1 : ℕ) : ℚ)} := by
  unfold hpPoly stPoly
  rw [convexHull_face_eq_filter]
  · congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨H, hHP, rfl⟩
      obtain ⟨hST, hcard⟩ := lemma9_st_card_iff_hp.mpr hHP
      exact ⟨⟨H, hST, rfl⟩, by rw [ones_dot_chiHam, hcard]⟩
    · rintro ⟨⟨H, hST, rfl⟩, hdot⟩
      rw [ones_dot_chiHam] at hdot
      have hcard : H.card = n - 1 := Nat.cast_injective hdot
      exact ⟨H, lemma9_st_card_iff_hp.mp ⟨hST, hcard⟩, rfl⟩
  · rintro _ ⟨H, hST, rfl⟩
    rw [ones_dot_chiHam]
    exact Nat.cast_le.mpr (st_two_card_le hST)

/-- Every `stPoly G T` admits a finite bounded rational extended formulation. -/
theorem stPoly_exists_extForm {n : ℕ} (G : Finset (KEdge n)) (T : Finset (Fin n)) :
    ∃ q : ℕ, HasExtForm (stPoly G T) q := by
  classical
  let V : Finset (Fin (Fintype.card (KEdge n)) → ℚ) :=
    (G.powerset.filter fun H => IsSteinerTree G T H).image chiHam
  have hset : (V : Set (Fin (Fintype.card (KEdge n)) → ℚ)) =
      {x | ∃ H : Finset (KEdge n), IsSteinerTree G T H ∧ x = chiHam H} := by
    ext x
    simp only [V, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨H, ⟨_, hST⟩, rfl⟩; exact ⟨H, hST, rfl⟩
    · rintro ⟨H, hST, rfl⟩; exact ⟨H, ⟨hST.1, hST⟩, rfl⟩
  unfold stPoly
  rw [← hset]
  exact ⟨V.card, hasExtForm_finite_convexHull V⟩

/-- Every `hpPoly G u v` admits a finite bounded rational extended formulation. -/
theorem hpPoly_exists_extForm {n : ℕ} (G : Finset (KEdge n)) (u v : Fin n) :
    ∃ q : ℕ, HasExtForm (hpPoly G u v) q := by
  rw [lemma9_hp_eq_st_face]
  obtain ⟨q, hq⟩ := stPoly_exists_extForm G {u, v}
  exact ⟨q, hasExtForm_face _ _ hq⟩

/-- **Lemma 9 (Extension Complexity Inequality):**
`xc (hpPoly G u v) ≤ xc (stPoly G {u, v})`. -/
theorem lemma9_xc_hp_le_st {n : ℕ} (G : Finset (KEdge n)) (u v : Fin n) :
    xc (hpPoly G u v) ≤ xc (stPoly G {u, v}) := by
  rw [lemma9_hp_eq_st_face]
  exact xc_face_le _ _ (stPoly_exists_extForm G {u, v})

end SteinerAndHamPath

/-! ## Section 3: Lemma 11 (`n ≥ 3`, `[FR21-E3]`) and Parametric Theorem 1 (`[FR21-P2-2]`) -/

section TSPReductionAndTheorem1

/-- Complete graph `K_n` minus one edge `e`. -/
def knMinus {n : ℕ} (e : KEdge n) : Finset (KEdge n) :=
  Finset.univ.erase e

/-- Ordered pair `(a, b)` with `a < b` representing an undirected edge `e : KEdge n`. -/
noncomputable def kEdgeOrdered {n : ℕ} (e : KEdge n) :
    {p : Fin n × Fin n // p.1 < p.2 ∧ e.1 = s(p.1, p.2)} :=
  let hex : ∃ p : Fin n × Fin n, p.1 < p.2 ∧ e.1 = s(p.1, p.2) := by
    rcases e with ⟨es, hnd⟩
    induction es using Sym2.ind with
    | _ x y =>
      have hne : x ≠ y := by simpa [Sym2.IsDiag] using hnd
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact ⟨(x, y), hlt, rfl⟩
      · exact absurd heq hne
      · exact ⟨(y, x), hgt, Sym2.eq_swap⟩
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- Exact cardinality of `KEdge n`: `Fintype.card (KEdge n) = n.choose 2`. -/
theorem card_kEdge_eq_choose (n : ℕ) : Fintype.card (KEdge n) = n.choose 2 := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hbij : (Finset.univ : Finset (KEdge n)).card = P.card := by
    refine Finset.card_bij (fun e _ => (kEdgeOrdered e).1) ?_ ?_ ?_
    · intro e _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (kEdgeOrdered e).2.1⟩
    · intro e₁ _ e₂ _ heq
      exact Subtype.ext ((kEdgeOrdered e₁).2.2.trans (by rw [heq, ← (kEdgeOrdered e₂).2.2]))
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      let e : KEdge n := ⟨s(p.1, p.2), by simp [Sym2.IsDiag, hlt.ne]⟩
      refine ⟨e, Finset.mem_univ _, ?_⟩
      have hspec := (kEdgeOrdered e).2
      have heq_s : s(p.1, p.2) = s((kEdgeOrdered e).1.1, (kEdgeOrdered e).1.2) := hspec.2
      rw [Sym2.eq_iff] at heq_s
      rcases heq_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1.symm h2.symm
      · exfalso; have hlt' := hspec.1; rw [← h1, ← h2] at hlt'; exact lt_asymm hlt hlt'
  have hP_card : P.card = n.choose 2 := by
    have hsum : P.card = ∑ j : Fin n, j.val := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := P)
        (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt : (P.filter fun p => p.2 = j).card = (Finset.range j.val).card := by
        refine Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_
        · intro p hp
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have h2 := (Finset.mem_filter.mp hp).2
          exact Finset.mem_range.mpr (by rw [← h2]; exact h1)
        · intro p₁ h₁ p₂ h₂ heq
          exact Prod.ext (Fin.ext heq)
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        · intro k hk
          have hkj : k < j.val := Finset.mem_range.mp hk
          exact ⟨(⟨k, lt_trans hkj j.isLt⟩, j),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩, rfl⟩
      rw [hfilt, Finset.card_range]
    have hchoose : ∀ m : ℕ, (∑ j : Fin m, j.val) = m.choose 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last]
        simp only [Fin.val_castSucc]
        rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hsum, hchoose n]
  rw [← Finset.card_univ, hbij, hP_card]

/-- Ordered distinct endpoints `(a, b)` of an edge `e : KEdge n`. -/
noncomputable def kEdgeEndpoints {n : ℕ} (e : KEdge n) :
    {p : Fin n × Fin n // p.1 ≠ p.2 ∧ e.1 = s(p.1, p.2)} :=
  ⟨(kEdgeOrdered e).1, (kEdgeOrdered e).2.1.ne, (kEdgeOrdered e).2.2⟩

/-- Vertex permutation `τ : Equiv.Perm (Fin n)` induces an edge permutation on `KEdge n`. -/
def permKEdge {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (KEdge n) where
  toFun e := ⟨Sym2.map τ e.1, by
    rcases e with ⟨es, hnd⟩
    induction es using Sym2.ind with
    | _ x y =>
      change ¬ s(τ x, τ y).IsDiag
      simp only [Sym2.mk_isDiag_iff] at hnd ⊢
      exact fun h => hnd (τ.injective h)⟩
  invFun e := ⟨Sym2.map τ.symm e.1, by
    rcases e with ⟨es, hnd⟩
    induction es using Sym2.ind with
    | _ x y =>
      change ¬ s(τ.symm x, τ.symm y).IsDiag
      simp only [Sym2.mk_isDiag_iff] at hnd ⊢
      exact fun h => hnd (τ.symm.injective h)⟩
  left_inv e := Subtype.ext (by
    rcases e with ⟨es, _⟩
    induction es using Sym2.ind with | _ x y => simp)
  right_inv e := Subtype.ext (by
    rcases e with ⟨es, _⟩
    induction es using Sym2.ind with | _ x y => simp)

/-- Edge-index permutation on `Fin (Fintype.card (KEdge n))` induced by `τ : Equiv.Perm (Fin n)`. -/
noncomputable def permCoord {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (Fintype.card (KEdge n))) :=
  (Fintype.equivFin (KEdge n)).symm.trans ((permKEdge τ).trans (Fintype.equivFin (KEdge n)))

/-- Permutation matrix `M_σ` satisfying `(permMat σ *ᵥ x) i = x (σ.symm i)`. -/
def permMat {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j => if j = σ.symm i then 1 else 0

/-- Action of `permMat (permCoord τ)` on `chiHam H` equals `chiHam (H.image (permKEdge τ))`. -/
theorem permMat_chiHam {n : ℕ} (τ : Equiv.Perm (Fin n)) (H : Finset (KEdge n)) :
    permMat (permCoord τ) *ᵥ chiHam H = chiHam (H.image (permKEdge τ)) := by
  ext i
  change (∑ j : Fin (Fintype.card (KEdge n)), permMat (permCoord τ) i j * chiHam H j) = _
  rw [Finset.sum_eq_single ((permCoord τ).symm i)]
  · simp only [permMat, Matrix.of_apply, ↓reduceIte, one_mul, chiHam, permCoord,
      Equiv.symm_trans_apply, Equiv.symm_symm]
    have hiff : (permKEdge τ).symm ((Fintype.equivFin (KEdge n)).symm i) ∈ H ↔
        (Fintype.equivFin (KEdge n)).symm i ∈ H.image (permKEdge τ) := by
      simp only [Finset.mem_image]
      constructor
      · intro h; exact ⟨_, h, Equiv.apply_symm_apply _ _⟩
      · rintro ⟨e, he, heq⟩; rw [← heq, Equiv.symm_apply_apply]; exact he
    by_cases hm : (permKEdge τ).symm ((Fintype.equivFin (KEdge n)).symm i) ∈ H
    · have hm' := hiff.mp hm; simp [hm, hm']
    · have hm' : (Fintype.equivFin (KEdge n)).symm i ∉ H.image (permKEdge τ) := fun h => hm (hiff.mpr h)
      simp [hm, hm']
  · intro j _ hne; simp [permMat, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Given distinct pairs `(u₀, v₀)` and `(u, v)` in `Fin n`, there exists a vertex permutation
`τ : Equiv.Perm (Fin n)` with `τ u₀ = u` and `τ v₀ = v`. -/
theorem exists_perm_pair {n : ℕ} {u₀ v₀ u v : Fin n} (h0 : u₀ ≠ v₀) (h1 : u ≠ v) :
    ∃ τ : Equiv.Perm (Fin n), τ u₀ = u ∧ τ v₀ = v := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap u₀ u
  let v₀' : Fin n := τ₁ v₀
  have hv₀'_ne : v₀' ≠ u := by
    intro heq
    have : v₀ = u₀ := τ₁.injective (by simp [v₀', heq, τ₁])
    exact h0 this.symm
  let τ : Equiv.Perm (Fin n) := τ₁.trans (Equiv.swap v₀' v)
  refine ⟨τ, ?_, ?_⟩
  · simp [τ, τ₁, Equiv.swap_apply_of_ne_of_ne hv₀'_ne.symm h1]
  · simp [τ, v₀']

/-- `permKEdge τ` transports Hamiltonian paths in `knMinus e₀` bijectively to `knMinus (permKEdge τ e₀)`. -/
theorem isHamPath_image_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) (e₀ : KEdge n) (u₀ v₀ : Fin n)
    (H : Finset (KEdge n)) :
    IsHamPath (knMinus e₀) u₀ v₀ H ↔
      IsHamPath (knMinus (permKEdge τ e₀)) (τ u₀) (τ v₀) (H.image (permKEdge τ)) := by
  have hmap : ∀ (G : Finset (KEdge n)) (σ : Equiv.Perm (Fin n)) (a b : Fin n)
      (H' : Finset (KEdge n)),
      IsHamPath G a b H' →
      IsHamPath (G.image (permKEdge σ)) (σ a) (σ b) (H'.image (permKEdge σ)) := by
    intro G σ a b H' ⟨hsub, L, hlen, hnd, ⟨hne, hhd, hlast⟩, hmem⟩
    refine ⟨Finset.image_subset_image hsub, L.map σ, by simp [hlen], hnd.map σ.injective,
      ⟨mt List.map_eq_nil_iff.mp hne, by simp [List.head_map, hhd], by simp [List.getLast_map, hlast]⟩,
      fun e => ?_⟩
    simp only [Finset.mem_image, List.length_map, List.getElem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      obtain ⟨i, hi, he'eq⟩ := (hmem e').mp he'
      exact ⟨i, hi, by simp [permKEdge, he'eq]⟩
    · rintro ⟨i, hi, heeq⟩
      refine ⟨(permKEdge σ).symm e, (hmem _).mpr ⟨i, hi, ?_⟩, Equiv.apply_symm_apply _ _⟩
      simp [permKEdge, heeq]
  have himg_kn : (knMinus e₀).image (permKEdge τ) = knMinus (permKEdge τ e₀) := by
    ext e; simp only [knMinus, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨e', hne, rfl⟩; exact fun h => hne ((permKEdge τ).injective h)
    · intro hne
      refine ⟨(permKEdge τ).symm e, fun h => hne (by rw [← h, Equiv.apply_symm_apply]),
        Equiv.apply_symm_apply _ _⟩
  constructor
  · intro h; rw [← himg_kn]; exact hmap _ τ u₀ v₀ H h
  · intro h
    have hback := hmap _ τ.symm (τ u₀) (τ v₀) (H.image (permKEdge τ)) h
    have hH_eq : (H.image (permKEdge τ)).image (permKEdge τ.symm) = H := by
      ext e; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩
        have : permKEdge τ.symm (permKEdge τ e₁) = e₁ := Subtype.ext (by
          rcases e₁ with ⟨es, _⟩; induction es using Sym2.ind with | _ x y => simp [permKEdge])
        rwa [this]
      · intro he
        refine ⟨permKEdge τ e, ⟨e, he, rfl⟩, Subtype.ext (by
          rcases e with ⟨es, _⟩; induction es using Sym2.ind with | _ x y => simp [permKEdge])⟩
    have hG_eq : (knMinus (permKEdge τ e₀)).image (permKEdge τ.symm) = knMinus e₀ := by
      rw [← himg_kn]
      ext e; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩
        have : permKEdge τ.symm (permKEdge τ e₁) = e₁ := Subtype.ext (by
          rcases e₁ with ⟨es, _⟩; induction es using Sym2.ind with | _ x y => simp [permKEdge])
        rwa [this]
      · intro he
        refine ⟨permKEdge τ e, ⟨e, he, rfl⟩, Subtype.ext (by
          rcases e with ⟨es, _⟩; induction es using Sym2.ind with | _ x y => simp [permKEdge])⟩
    simpa [hH_eq, hG_eq] using hback

/-- Edge-symmetry of `hpPoly` across all edges of `K_n`. -/
theorem hpPoly_image_perm {n : ℕ} (τ : Equiv.Perm (Fin n)) (e₀ : KEdge n) (u₀ v₀ : Fin n) :
    (fun x => permMat (permCoord τ) *ᵥ x) '' hpPoly (knMinus e₀) u₀ v₀ =
      hpPoly (knMinus (permKEdge τ e₀)) (τ u₀) (τ v₀) := by
  let L : (Fin (Fintype.card (KEdge n)) → ℚ) →ₗ[ℚ] (Fin (Fintype.card (KEdge n)) → ℚ) :=
    Matrix.mulVecLin (permMat (permCoord τ))
  change L '' hpPoly (knMinus e₀) u₀ v₀ = _
  unfold hpPoly
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨H, hH, rfl⟩, rfl⟩
    exact ⟨H.image (permKEdge τ), (isHamPath_image_perm τ e₀ u₀ v₀ H).mp hH,
      permMat_chiHam τ H⟩
  · rintro ⟨H', hH', rfl⟩
    let H := H'.image (permKEdge τ.symm)
    have hH'_eq : H.image (permKEdge τ) = H' := by
      ext e; simp only [H, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨e₁, he₁, rfl⟩, rfl⟩
        have : permKEdge τ (permKEdge τ.symm e₁) = e₁ := Subtype.ext (by
          rcases e₁ with ⟨es, _⟩; induction es using Sym2.ind with | _ x y => simp [permKEdge])
        rwa [this]
      · intro he
        refine ⟨permKEdge τ.symm e, ⟨e, he, rfl⟩, Subtype.ext (by
          rcases e with ⟨es, _⟩; induction es using Sym2.ind with | _ x y => simp [permKEdge])⟩
    have hH : IsHamPath (knMinus e₀) u₀ v₀ H :=
      (isHamPath_image_perm τ e₀ u₀ v₀ H).mpr (hH'_eq.symm ▸ hH')
    exact ⟨chiHam H, ⟨H, hH, rfl⟩, by change permMat (permCoord τ) *ᵥ chiHam H = _; rw [permMat_chiHam, hH'_eq]⟩

/-- For any single-cycle permutation `p : Equiv.Perm (Fin n)`, `(p ^ n) u = u`. -/
theorem isSingleCycle_pow_card {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : IsSingleCycle p)
    (u : Fin n) : (p ^ n) u = u := by
  obtain ⟨k, hk, heq⟩ := hp u ((p ^ n) u)
  by_cases hk0 : k = 0
  · subst hk0; simpa using heq.symm
  · exfalso
    have hmul : (p ^ k) ((p ^ (n - k)) u) = (p ^ k) u := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk.le, ← heq]
    have h0 : (p ^ (n - k)) u = (p ^ 0) u := by
      simpa using (p ^ k).injective hmul
    exact isSingleCycle_pow_inj hp u (by omega : 0 < n - k) (by omega : n - k < n) h0.symm

/-- Inverse of a single-cycle permutation on `Fin n` is also a single cycle. -/
theorem isSingleCycle_inv {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : IsSingleCycle p) :
    IsSingleCycle p⁻¹ := by
  intro u v
  obtain ⟨k, hk, heq⟩ := hp v u
  by_cases hk0 : k = 0
  · subst hk0; exact ⟨0, by omega, by simpa using heq.symm⟩
  · refine ⟨k, hk, ?_⟩
    have hinv : (p⁻¹ ^ k) ((p ^ k) v) = v := by
      rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
    rwa [heq] at hinv

/-- Bijection between Hamiltonian `u–v` paths in `K_n \ {e}` and Hamiltonian cycles in `K_n`
containing `e = s(u, v)` (`n ≥ 3`, `[FR21-E3]`). -/
theorem isHamCycle_mem_iff_hamPath {n : ℕ} (hn : 3 ≤ n) {e : KEdge n} {u v : Fin n}
    (he_eq : e.1 = s(u, v)) (C : Finset (KEdge n)) :
    (IsHamCycle C ∧ e ∈ C) ↔
      ∃ H : Finset (KEdge n), IsHamPath (knMinus e) u v H ∧ C = insert e H := by
  constructor
  · rintro ⟨⟨_, p, hp, hCmem⟩, heC⟩
    obtain ⟨w, hwe⟩ := (hCmem e).mp heC
    have hs : s(u, v) = s(w, p w) := he_eq.symm.trans hwe
    rw [Sym2.eq_iff] at hs
    -- Choose direction `q ∈ {p, p⁻¹}` such that `q v = u` and `C = {s(x, q x)}`.
    have hq_ex : ∃ q : Equiv.Perm (Fin n), IsSingleCycle q ∧ q v = u ∧
        ∀ e' : KEdge n, e' ∈ C ↔ ∃ x : Fin n, e'.1 = s(x, q x) := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨p⁻¹, isSingleCycle_inv hp, by simp, fun e' => ?_⟩
        rw [hCmem e']
        constructor
        · rintro ⟨x, hx⟩; exact ⟨p x, by simp [hx, Sym2.eq_swap]⟩
        · rintro ⟨x, hx⟩; exact ⟨p⁻¹ x, by simp [hx, Sym2.eq_swap]⟩
      · exact ⟨p, hp, rfl, hCmem⟩
    obtain ⟨q, hq, hqvu, hC_q⟩ := hq_ex
    let L : List (Fin n) := (List.range n).map fun k => (q ^ k) u
    have hlen : L.length = n := by simp [L]
    have hnd : L.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only [L, List.getElem_map, List.getElem_range] at hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd hij (isSingleCycle_pow_inj hq u hlt (by simpa [L] using j.isLt))
      · exact Fin.ext heq
      · exact absurd hij.symm (isSingleCycle_pow_inj hq u hgt (by simpa [L] using i.isLt))
    have hneL : L ≠ [] := by intro h; have := congrArg List.length h; simp [L] at this; omega
    have hhd : L.head hneL = u := by
      rw [List.head_eq_getElem_zero]; simp [L]
    have hlast : L.getLast hneL = v := by
      rw [List.getLast_eq_getElem]
      simp only [L, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      have hqn : q ((q ^ (n - 1)) u) = u := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        exact isSingleCycle_pow_card hq u
      exact q.injective (hqn.trans hqvu.symm)
    let H : Finset (KEdge n) := C.erase e
    refine ⟨H, ⟨fun e' he' => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he').1, Finset.mem_univ _⟩,
      L, hlen, hnd, ⟨hneL, hhd, hlast⟩, fun e' => ?_⟩, (Finset.insert_erase heC).symm⟩
    simp only [H, Finset.mem_erase, hC_q e', L, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range]
    constructor
    · rintro ⟨hne', x, hx⟩
      obtain ⟨k, hk, rfl⟩ := hq u x
      have hk_lt : k + 1 < n := by
        by_contra hge
        have hkeq : k = n - 1 := by omega
        subst hkeq
        have hqk : (q ^ (n - 1)) u = v := by
          simpa [L, List.getLast_eq_getElem] using hlast
        rw [hqk, hqvu, Sym2.eq_swap, ← he_eq] at hx
        exact hne' (Subtype.ext hx)
      exact ⟨k, hk_lt, by simpa [pow_succ', Equiv.Perm.mul_apply] using hx⟩
    · rintro ⟨i, hi, hi_eq⟩
      refine ⟨fun heq_e => ?_, (q ^ i) u, by simpa [pow_succ', Equiv.Perm.mul_apply] using hi_eq⟩
      rw [heq_e, he_eq] at hi_eq
      have hqn : q ((q ^ (n - 1)) u) = u := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        exact isSingleCycle_pow_card hq u
      have hv_eq : v = (q ^ (n - 1)) u := q.injective (hqvu.trans hqn.symm)
      rw [hv_eq, Sym2.eq_iff] at hi_eq
      have h0 : u = (q ^ 0) u := by simp
      rcases hi_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi0 : i = 0 := by
          by_contra hne0
          exact isSingleCycle_pow_inj hq u (by omega : 0 < i) (by omega) (h0.symm.trans h1)
        subst hi0
        exact isSingleCycle_pow_inj hq u (by omega : 1 < n - 1) (by omega) h2.symm
      · have hi1 : i + 1 = 0 := by
          by_contra hne0
          exact isSingleCycle_pow_inj hq u (by omega : 0 < i + 1) (by omega) (h0.symm.trans h1)
        omega
  · rintro ⟨H, ⟨hHsub, L, hlen, hnd, ⟨hneL, hhd, hlast⟩, hHmem⟩, rfl⟩
    obtain ⟨C, hC, hCmem⟩ := singleCycleOfNodupList hn L hlen hnd
    have hC_eq : C = insert e H := by
      ext e'
      rw [hCmem e', Finset.mem_insert, hHmem e']
      constructor
      · rintro ⟨i, hi_eq⟩
        by_cases hlt : i.val + 1 < n
        · right
          have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt hlt
          refine ⟨i.val, by omega, ?_⟩
          simpa [hmod] using hi_eq
        · left
          have hilast : i.val = n - 1 := by omega
          have hmod : (i.val + 1) % n = 0 := by
            have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self]
          have h0 : L[(i.val + 1) % n]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = u := by
            have : L[0]'(by rw [hlen]; omega) = u := by rw [← hhd, List.head_eq_getElem_zero]
            simpa [hmod] using this
          have hl : L[i.val]'(by rw [hlen]; exact i.isLt) = v := by
            have : L[L.length - 1]'(by omega) = v := by rw [← hlast, List.getLast_eq_getElem]
            simpa [hlen, hilast] using this
          exact Subtype.ext (hi_eq.trans (by rw [hl, h0, Sym2.eq_swap, ← he_eq]))
      · rintro (rfl | ⟨i, hi, hi_eq⟩)
        · refine ⟨⟨n - 1, by omega⟩, ?_⟩
          have hmod : (n - 1 + 1) % n = 0 := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
          have h0 : L[(n - 1 + 1) % n]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) = u := by
            have : L[0]'(by rw [hlen]; omega) = u := by rw [← hhd, List.head_eq_getElem_zero]
            simpa [hmod] using this
          have hl : L[n - 1]'(by rw [hlen]; omega) = v := by
            have : L[L.length - 1]'(by omega) = v := by rw [← hlast, List.getLast_eq_getElem]
            simpa [hlen] using this
          rw [he_eq, h0, hl, Sym2.eq_swap]
        · refine ⟨⟨i, by omega⟩, ?_⟩
          have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmod] using hi_eq
    exact ⟨hC_eq ▸ hC, Finset.mem_insert_self e H⟩

/-- Nonemptiness of `hpPoly (knMinus e) u v` for `n ≥ 3` and `e.1 = s(u, v)`. -/
theorem hpPoly_knMinus_nonempty {n : ℕ} (hn : 3 ≤ n) (e : KEdge n) {u v : Fin n}
    (he_eq : e.1 = s(u, v)) : (hpPoly (knMinus e) u v).Nonempty := by
  obtain ⟨C₀, hC₀, _⟩ := singleCycleOfNodupList hn (List.finRange n) List.length_finRange
    (List.nodup_finRange n)
  -- Pick any edge `e₀ ∈ C₀` and transport `C₀` to a cycle containing `e` via `exists_perm_pair`.
  let v0 : Fin n := ⟨0, by omega⟩
  have hdeg := hamCycle_deg_two hC₀ v0
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < (C₀.filter fun e' : KEdge n => v0 ∈ e'.1).card)
  have he₀C : e₀ ∈ C₀ := (Finset.mem_filter.mp he₀).1
  have hu_ne_v : u ≠ v := by
    have hnd := e.2; rw [he_eq] at hnd; simpa [Sym2.IsDiag] using hnd
  let ep0 := kEdgeEndpoints e₀
  obtain ⟨τ, hτu, hτv⟩ := exists_perm_pair ep0.2.1 hu_ne_v
  have hpe_eq : permKEdge τ e₀ = e := Subtype.ext (by
    simp [permKEdge, ep0.2.2, hτu, hτv, he_eq])
  obtain ⟨H₀, hH₀, _⟩ := (isHamCycle_mem_iff_hamPath hn ep0.2.2 C₀).mp ⟨hC₀, he₀C⟩
  have hH : IsHamPath (knMinus e) u v (H₀.image (permKEdge τ)) := by
    have := (isHamPath_image_perm τ e₀ ep0.1.1 ep0.1.2 H₀).mp hH₀
    rwa [hpe_eq, hτu, hτv] at this
  exact ⟨chiHam (H₀.image (permKEdge τ)), subset_convexHull ℚ _ ⟨_, hH, rfl⟩⟩

/-- Characteristic vector of `insert e H` when `e ∉ H` equals `chiHam H + Pi.single (idx e) 1`. -/
theorem chiHam_insert_of_notMem {n : ℕ} {e : KEdge n} {H : Finset (KEdge n)} (hnot : e ∉ H) :
    chiHam (insert e H) = chiHam H + Pi.single (Fintype.equivFin (KEdge n) e) (1 : ℚ) := by
  ext j
  simp only [Pi.add_apply, chiHam, Finset.mem_insert, Pi.single_apply]
  by_cases hj : j = Fintype.equivFin (KEdge n) e
  · subst hj; simp [hnot]
  · have hne : (Fintype.equivFin (KEdge n)).symm j ≠ e := fun h =>
      hj ((Equiv.symm_apply_eq _).mp h)
    simp [hj, hne]

/-- **Lemma 11 (Feldmann & Rai, IPEC 2021, `n ≥ 3`, `[FR21-E3]`):**
For any `n ≥ 3` and any base edge `e₀ = s(u₀, v₀) ∈ E(K_n)`,
`xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (hpPoly (knMinus e₀) u₀ v₀)`. -/
theorem lemma11_xc_tsp_le_hp {n : ℕ} (hn : 3 ≤ n) (e₀ : KEdge n) {u₀ v₀ : Fin n}
    (he₀ : e₀.1 = s(u₀, v₀)) :
    xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (hpPoly (knMinus e₀) u₀ v₀) := by
  let k := Fintype.card (KEdge n)
  let eqE : Fin k ≃ KEdge n := (Fintype.equivFin (KEdge n)).symm
  let q := xc (hpPoly (knMinus e₀) u₀ v₀)
  have hEF₀ : HasExtForm (hpPoly (knMinus e₀) u₀ v₀) q :=
    hasExtForm_xc (hpPoly_exists_extForm (knMinus e₀) u₀ v₀)
  have hu₀_ne : u₀ ≠ v₀ := by
    have hnd := e₀.2; rw [he₀] at hnd; simpa [Sym2.IsDiag] using hnd
  -- For each edge `e = eqE i`, define the lifted Hamiltonian-path polytope `P i`.
  let P : Fin k → Set (Fin k → ℚ) := fun i =>
    let e := eqE i
    let ep := kEdgeEndpoints e
    (fun x => (1 : Matrix (Fin k) (Fin k) ℚ) *ᵥ x + Pi.single i (1 : ℚ)) ''
      hpPoly (knMinus e) ep.1.1 ep.1.2
  have hP_eq : ∀ i : Fin k,
      P i = convexHull ℚ {x | ∃ C : Finset (KEdge n), IsHamCycle C ∧ eqE i ∈ C ∧ x = chiHam C} := by
    intro i
    let e := eqE i
    let ep := kEdgeEndpoints e
    let aff : (Fin k → ℚ) →ᵃ[ℚ] (Fin k → ℚ) :=
      { toFun := fun x => (1 : Matrix (Fin k) (Fin k) ℚ) *ᵥ x + Pi.single i (1 : ℚ)
        linear := LinearMap.id
        map_vadd' := fun p v => by ext j; simp [Matrix.one_mulVec]; ring }
    have haff : P i = aff '' hpPoly (knMinus e) ep.1.1 ep.1.2 := rfl
    rw [haff, hpPoly, AffineMap.image_convexHull]
    congr 1
    ext x
    simp only [Set.mem_image, aff, AffineMap.coe_mk, Matrix.one_mulVec]
    constructor
    · rintro ⟨_, ⟨H, hH, rfl⟩, rfl⟩
      have hnot : e ∉ H := fun hm => (Finset.mem_erase.mp (hH.1 hm)).1 rfl
      have hC := (isHamCycle_mem_iff_hamPath hn ep.2.2 (insert e H)).mpr ⟨H, hH, rfl⟩
      refine ⟨insert e H, hC.1, hC.2, ?_⟩
      have hi_eq : Fintype.equivFin (KEdge n) e = i := Equiv.apply_symm_apply _ i
      rw [chiHam_insert_of_notMem hnot, hi_eq]
    · rintro ⟨C, hC, heC, rfl⟩
      obtain ⟨H, hH, rfl⟩ := (isHamCycle_mem_iff_hamPath hn ep.2.2 C).mp ⟨hC, heC⟩
      have hnot : e ∉ H := fun hm => (Finset.mem_erase.mp (hH.1 hm)).1 rfl
      have hi_eq : Fintype.equivFin (KEdge n) e = i := Equiv.apply_symm_apply _ i
      exact ⟨chiHam H, ⟨H, hH, rfl⟩, by rw [chiHam_insert_of_notMem hnot, hi_eq]⟩
  have hP_ne : ∀ i : Fin k, (P i).Nonempty := fun i => by
    obtain ⟨x, hx⟩ := hpPoly_knMinus_nonempty hn (eqE i) (kEdgeEndpoints (eqE i)).2.2
    exact ⟨_, ⟨x, hx, rfl⟩⟩
  have hP_EF : ∀ i : Fin k, HasExtForm (P i) q := fun i => by
    let e := eqE i
    let ep := kEdgeEndpoints e
    obtain ⟨τ, hτu, hτv⟩ := exists_perm_pair hu₀_ne ep.2.1
    have hpe : permKEdge τ e₀ = e := Subtype.ext (by simp [permKEdge, he₀, hτu, hτv, ep.2.2])
    have hhp_i : HasExtForm (hpPoly (knMinus e) ep.1.1 ep.1.2) q := by
      have himg := hpPoly_image_perm τ e₀ u₀ v₀
      rw [hpe, hτu, hτv] at himg
      rw [← himg]
      exact hasExtForm_linear_image (permMat (permCoord τ)) hEF₀
    exact hasExtForm_affine_embed (1 : Matrix (Fin k) (Fin k) ℚ) (Pi.single i (1 : ℚ)) hhp_i
  have htsp_eq : tspPoly n = convexHull ℚ (⋃ i : Fin k, P i) := by
    have hunion_base : {x : Fin k → ℚ | ∃ C : Finset (KEdge n), IsHamCycle C ∧ x = chiHam C} =
        ⋃ i : Fin k, {x | ∃ C : Finset (KEdge n), IsHamCycle C ∧ eqE i ∈ C ∧ x = chiHam C} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨C, hC, rfl⟩
        let v0 : Fin n := ⟨0, by omega⟩
        have hdeg := hamCycle_deg_two hC v0
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (C.filter fun e' : KEdge n => v0 ∈ e'.1).card)
        refine ⟨Fintype.equivFin (KEdge n) e, C, hC, ?_, rfl⟩
        simpa [eqE] using (Finset.mem_filter.mp he).1
      · rintro ⟨_, C, hC, _, rfl⟩; exact ⟨C, hC, rfl⟩
    unfold tspPoly
    rw [hunion_base]
    apply Set.Subset.antisymm
    · refine convexHull_mono (Set.iUnion_mono fun i => ?_)
      rw [hP_eq i]
      exact subset_convexHull ℚ _
    · refine convexHull_min (Set.iUnion_subset fun i => ?_) (convex_convexHull _ _)
      rw [hP_eq i]
      exact convexHull_mono (Set.subset_iUnion
        (fun j : Fin k => {x | ∃ C : Finset (KEdge n), IsHamCycle C ∧ eqE j ∈ C ∧ x = chiHam C}) i)
  have hxc_le : xc (tspPoly n) ≤ k + k * q := by
    rw [htsp_eq]
    exact xc_iUnion_le P hP_ne hP_EF
  simpa only [k, q, card_kEdge_eq_choose n] using hxc_le

/-- **Boundary Witness (`[FR21-E3]`):** `tspPoly 2 = ∅`, confirming that the `n ≥ 3` guard in
Lemma 11 and Theorem 1 is strictly necessary (no simple Hamiltonian cycle exists on `K_2`). -/
theorem tspPoly_two_eq_empty : tspPoly 2 = ∅ := by
  unfold tspPoly
  have hempty : {x : Fin (Fintype.card (KEdge 2)) → ℚ |
      ∃ C : Finset (KEdge 2), IsHamCycle C ∧ x = chiHam C} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨C, hC, _⟩; exact absurd hC.1 (by omega)
  rw [hempty, convexHull_empty]

/-- **Theorem 1 (Feldmann & Rai, IPEC 2021 — Honest Parametric EF Reduction, `[FR21-E3, P2-2]`):**
For every `n ≥ 3` and every edge `e₀ = s(u₀, v₀) ∈ E(K_n)`, the rational extension complexity of
the symmetric TSP polytope `tspPoly n` reduces linearly (up to the `n.choose 2` factor) to the
rational extension complexity of the 2-terminal Steiner tree polytope `stPoly (knMinus e₀) {u₀, v₀}`:
`xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀})`. -/
theorem theorem1_tsp_to_steiner_ef_reduction {n : ℕ} (hn : 3 ≤ n) (e₀ : KEdge n) {u₀ v₀ : Fin n}
    (he₀ : e₀.1 = s(u₀, v₀)) :
    xc (tspPoly n) ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀}) :=
  (lemma11_xc_tsp_le_hp hn e₀ he₀).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (lemma9_xc_hp_le_st (knMinus e₀) u₀ v₀)) _)

/-- **Conditional Lower-Bound Contrapositive of Theorem 1 (`[FR21-P2-2]`):**
Any lower bound `B ≤ xc (tspPoly n)` (e.g. an exponential lower bound on general rational EFs of
the symmetric TSP polytope) immediately forces
`B ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀})` for `k = 2` terminals. -/
theorem theorem1_contrapositive_lower_bound {n B : ℕ} (hn : 3 ≤ n) (e₀ : KEdge n) {u₀ v₀ : Fin n}
    (he₀ : e₀.1 = s(u₀, v₀)) (hB : B ≤ xc (tspPoly n)) :
    B ≤ n.choose 2 + n.choose 2 * xc (stPoly (knMinus e₀) {u₀, v₀}) :=
  hB.trans (theorem1_tsp_to_steiner_ef_reduction hn e₀ he₀)

end TSPReductionAndTheorem1

end PNP.FeldmannRai21SteinerEFReductionTheorem
