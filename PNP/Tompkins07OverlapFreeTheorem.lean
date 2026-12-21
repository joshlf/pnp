/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tompkins07LatinSquareTilingCore

/-!
# Overlap-Free Latin Square Thue-Morse Sequences (Tompkins 2007, Theorem 1, Corollaries, & Sharpness)

This module completes the zero-Mathlib, zero-black-box proof of Theorem 1, Remark 1, and all
sharpness necessity controls for:
- C. Robinson Tompkins, *"Latin Square Thue-Morse Sequences are Overlap-Free"*,
  *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 9 (2007), pp. 239-246,
  `doi:10.46298/dmtcs.400`.

## Main Components

1. **Tile Partition Predicates (`TailInG`, `HeadInG`) and Bijection Propagation (Sections 3.1.2-3.1.3):**
   - `TailInG`, `HeadInG`, `tailSet`, and the two exact bijection-transfer lemmas
     `headInG_of_tailInG_shift` and `tailInG_of_headInG_shift` propagating `G` and its complement
     across tiles without cardinality counting.
2. **Case 1 (`|cx| % n != 0`) Six-Case Classification and Refutation (Sections 3.1.1-3.1.4):**
   - `ResidueCase` and `classify_residue_six_cases` covering all six orderings of `(r1, r2, r3)`.
   - `case1_r1_lt_r2_propagation` (uniformly covering `q = 1` with zero intermediate tiles and
     `q >= 2`) and `case1_r2_lt_r1_propagation` (deriving `q >= 2` from `p >= n`), closing all
     six residue subcases including `n = 2` (`case1_no_overlap_not_dvd`).
3. **Case 2 (`|cx| % n = 0`) Contraction and Flagship Theorem 1 (Sections 3.1-3.2):**
   - `case2_shorter_overlap_of_dvd` (`p / n < p` using `2 <= n`), well-ordering induction via
     `Garg21.exists_min_nat` yielding `theorem1_latinWord_overlapFree`,
     `theorem1_fixedPoint_overlapFree`, and `theorem1_no_cxcxc_factor`.
4. **Classical Corollaries and Concrete Examples (Sections 1-2 & Remark 1):**
   - `cyclicLatinSquare` (`Z/nZ`) yielding Allouche-Shallit (`corollary_allouche_shallit_zn_overlapFree`),
     binary Thue-Morse (`corollary_thue_morse_overlapFree`, `thueMorse_prefix_16`), Frid's
     column-permuted `Z/nZ` morphisms (`corollary_frid_colPerm_zn_overlapFree`), and Tompkins's
     Section 2 `3 x 3` example (`tompkinsSec2Square3_overlapFree`, `tompkinsSec2Square3_prefix_18`).
5. **Remark 1 `6 x 6` Denes-Keedwell Non-Cayley Theorem:**
   - Pure-`Init` group structure `FinGroup`, general isotopism predicate `IsIsotopicToGroupCayley`,
     the Quadrangle Criterion (`quadrangle_criterion_of_isotopic_group`), and explicit witness
     `(0, 1, 2, 5, 0, 1, 1, 0)` proving `denesKeedwell6` is overlap-free yet not isotopic to any
     group Cayley table (`theorem_denesKeedwell6_overlapFree_nonCayley`).
6. **Three Kernel-Checked Sharpness Counterexamples:**
   - `n = 1` overlap (`sharpness_n1_overlap`), non-normalized `2 x 2` Latin square `[[1,0],[0,1]]`
     lacking prolongability and fixed points (`sharpness_nonNormalized_no_fixedPoint`), and
     non-Latin normalized `3 x 3` row-permutation table `[[0,1,2],[1,0,2],[2,0,1]]` exhibiting
     the overlap `[2,1,0,2,1,0,2]` at `(23, 3)` (`sharpness_nonLatin_rowPerm3_overlap`).
-/

set_option autoImplicit false

namespace PNP.Tompkins07OverlapFreeTheorem

open PNP.Garg21UniformMorphicWordsCore
open PNP.Tompkins07LatinSquareTilingCore

/-! ## Section 1: Tile Partition Predicates and Bijection Propagation Engine -/

/-- Predicate asserting that within tile `T_m` of `latinWord L t0`, the letter predicate `G`
occupies exactly the last `d` positions `[n - d, n)` and its complement occupies `[0, n - d)`. -/
def TailInG {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (m d : Nat)
    (G : Fin n -> Prop) : Prop :=
  forall u : Nat, u < n -> (G (latinWord L t0 (m * n + u)) <-> n - d <= u)

/-- Predicate asserting that within tile `T_m` of `latinWord L t0`, the letter predicate `G`
occupies exactly the first `d` positions `[0, d)` and its complement occupies `[d, n)`. -/
def HeadInG {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (m d : Nat)
    (G : Fin n -> Prop) : Prop :=
  forall u : Nat, u < n -> (G (latinWord L t0 (m * n + u)) <-> u < d)

/-- The set `G` consisting of the last `d` letters of tile `T_m` in `latinWord L t0`. -/
def tailSet {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (m d : Nat) : Fin n -> Prop :=
  fun x => Exists fun u : Nat => n - d <= u /\ u < n /\ latinWord L t0 (m * n + u) = x

/-- By definition and tile injectivity, `tailSet L t0 m d` satisfies `TailInG L t0 m d`. -/
theorem tailInG_tailSet {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (m d : Nat) :
    TailInG L t0 m d (tailSet L t0 m d) := by
  intro u hu
  constructor
  . intro hx
    cases hx with
    | intro u' hu' =>
      have heq : u' = u := latinWord_tile_inj L t0 m u' u hu'.2.1 hu hu'.2.2
      omega
  . intro hge
    exact Exists.intro u (And.intro hge (And.intro hu rfl))

/-- Whenever `0 < d <= n`, `tailSet L t0 m d` is nonempty (`G` contains at least one letter). -/
theorem tailSet_nonempty {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    (m d : Nat) (hd0 : 0 < d) (hdn : d <= n) :
    Exists fun x : Fin n => tailSet L t0 m d x :=
  Exists.intro (latinWord L t0 (m * n + (n - d)))
    (Exists.intro (n - d) (And.intro (Nat.le_refl _) (And.intro (by omega) rfl)))

/-- Bijection transfer (`TailInG -> HeadInG`): if `G` occupies the last `d` letters of tile `T_{mA}`
and the first `d` letters of tile `T_{mB}` match the last `d` letters of `T_{mA}`, then `G`
occupies exactly the first `d` letters of `T_{mB}`. -/
theorem headInG_of_tailInG_shift {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {mA mB d : Nat} {G : Fin n -> Prop} (hdn : d <= n)
    (hA : TailInG L t0 mA d G)
    (heq : forall v : Nat, v < d ->
      latinWord L t0 (mB * n + v) = latinWord L t0 (mA * n + (v + n - d))) :
    HeadInG L t0 mB d G := by
  intro v hv
  constructor
  . intro hGv
    cases latinWord_tile_surj L t0 mA (latinWord L t0 (mB * n + v)) with
    | intro u hu =>
      have hGu : G (latinWord L t0 (mA * n + u)) := by
        rw [hu.2]
        exact hGv
      have hu_ge : n - d <= u := (hA u hu.1).mp hGu
      let v' : Nat := u + d - n
      have hv'_lt : v' < d := by omega
      have hshift : v' + n - d = u := by omega
      have hmatch : latinWord L t0 (mB * n + v') = latinWord L t0 (mB * n + v) := by
        rw [heq v' hv'_lt, hshift, hu.2]
      have hveq : v' = v := latinWord_tile_inj L t0 mB v' v (by omega) hv hmatch
      omega
  . intro hv_lt
    rw [heq v hv_lt]
    exact (hA (v + n - d) (by omega)).mpr (by omega)

/-- Bijection transfer (`HeadInG -> TailInG`): if `G` occupies the first `d` letters of tile `T_{mA}`
and the first `n - d` letters of tile `T_{mB}` match the last `n - d` letters of `T_{mA}`, then
`G` occupies exactly the last `d` letters of `T_{mB}`. -/
theorem tailInG_of_headInG_shift {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {mA mB d : Nat} {G : Fin n -> Prop} (hdn : d <= n)
    (hA : HeadInG L t0 mA d G)
    (heq : forall u : Nat, u < n - d ->
      latinWord L t0 (mB * n + u) = latinWord L t0 (mA * n + (u + d))) :
    TailInG L t0 mB d G := by
  intro u hu
  constructor
  . intro hGu
    apply Classical.byContradiction
    intro hlt
    have hu_lt : u < n - d := by omega
    rw [heq u hu_lt] at hGu
    have hbad : u + d < d := (hA (u + d) (by omega)).mp hGu
    omega
  . intro hu_ge
    apply Classical.byContradiction
    intro hnotG
    cases latinWord_tile_surj L t0 mA (latinWord L t0 (mB * n + u)) with
    | intro v hv =>
      have hnotGv : Not (G (latinWord L t0 (mA * n + v))) := by
        rw [hv.2]
        exact hnotG
      have hv_ge : d <= v := by
        apply Classical.byContradiction
        intro hlt
        exact hnotGv ((hA v hv.1).mpr (by omega))
      let u' : Nat := v - d
      have hu'_lt : u' < n - d := by omega
      have hshift : u' + d = v := by omega
      have hmatch : latinWord L t0 (mB * n + u') = latinWord L t0 (mB * n + u) := by
        rw [heq u' hu'_lt, hshift, hv.2]
      have hueq : u' = u := latinWord_tile_inj L t0 mB u' u (by omega) hu hmatch
      omega

/-! ## Section 2: Section 3.1.1 Six Residue Cases and Complete Case 1 Refutation -/

/-- Exact six-case residue classification from Tompkins Section 3.1.1 (0-indexed tile offsets
`r1 = j1 % n`, `r2 = (j1 + p) % n`, `r3 = (j1 + 2 * p) % n` when `p % n != 0`). -/
inductive ResidueCase (n r1 r2 r3 : Nat) : Prop where
  -- Case 1 of 6: `r1 < r2 < r3` with `r3 + r1 = 2 * r2` (no wrap past `n`).
  | r1_lt_r2_lt_r3 : r1 < r2 -> r2 < r3 -> r3 < n -> r3 + r1 = 2 * r2 -> ResidueCase n r1 r2 r3
  -- Case 2 of 6: `r1 <= r3 < r2` with `r3 + n + r1 = 2 * r2` (wrap past `n`).
  | r1_le_r3_lt_r2 : r1 <= r3 -> r3 < r2 -> r2 < n -> r3 + n + r1 = 2 * r2 -> ResidueCase n r1 r2 r3
  -- Case 3 of 6: `r3 < r1 < r2` with `r3 + n + r1 = 2 * r2` (wrap past `n`).
  | r3_lt_r1_lt_r2 : r3 < r1 -> r1 < r2 -> r2 < n -> r3 + n + r1 = 2 * r2 -> ResidueCase n r1 r2 r3
  -- Case 4 of 6: `r3 < r2 < r1` with `r3 + r1 = 2 * r2` (no downward wrap).
  | r3_lt_r2_lt_r1 : r3 < r2 -> r2 < r1 -> r1 < n -> r3 + r1 = 2 * r2 -> ResidueCase n r1 r2 r3
  -- Case 5 of 6: `r2 < r1 <= r3` with `r3 + r1 = 2 * r2 + n` (downward wrap).
  | r2_lt_r1_le_r3 : r2 < r1 -> r1 <= r3 -> r3 < n -> r3 + r1 = 2 * r2 + n -> ResidueCase n r1 r2 r3
  -- Case 6 of 6: `r2 < r3 < r1` with `r3 + r1 = 2 * r2 + n` (downward wrap).
  | r2_lt_r3_lt_r1 : r2 < r3 -> r3 < r1 -> r1 < n -> r3 + r1 = 2 * r2 + n -> ResidueCase n r1 r2 r3

/-- Helper: adding `a < n` and `b < n` modulo `n` yields either `a + b` or `a + b - n`. -/
private theorem add_mod_eq_or_sub {a b n : Nat} (ha : a < n) (hb : b < n) :
    (a + b < n /\ (a + b) % n = a + b) \/ (n <= a + b /\ (a + b) % n = a + b - n) := by
  by_cases hlt : a + b < n
  . exact Or.inl (And.intro hlt (Nat.mod_eq_of_lt hlt))
  . have hge : n <= a + b := by omega
    have hsub : a + b - n < n := by omega
    have hmod : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    exact Or.inr (And.intro hge hmod)

/-- Section 3.1.1 residue trichotomy: whenever `p % n != 0` and `2 <= n`, the tile offsets
`(j1 % n, (j1 + p) % n, (j1 + 2 * p) % n)` fall into one of the six `ResidueCase` orderings. -/
theorem classify_residue_six_cases {n j1 p : Nat} (hn : 2 <= n) (hndiv : Ne (p % n) 0) :
    ResidueCase n (j1 % n) ((j1 + p) % n) ((j1 + 2 * p) % n) := by
  have hpos : 0 < n := by omega
  let r1 : Nat := j1 % n
  let rp : Nat := p % n
  let r2 : Nat := (j1 + p) % n
  let r3 : Nat := (j1 + 2 * p) % n
  have hr1 : r1 < n := Nat.mod_lt j1 hpos
  have hrp : rp < n := Nat.mod_lt p hpos
  have hrp0 : 0 < rp := Nat.pos_of_ne_zero hndiv
  have hr2_eq : r2 = (r1 + rp) % n := by
    dsimp only [r1, rp, r2]
    exact Nat.add_mod j1 p n
  have hr3_eq : r3 = (r2 + rp) % n := by
    have hsplit : j1 + 2 * p = (j1 + p) + p := by omega
    dsimp only [r2, rp, r3]
    rw [hsplit]
    exact Nat.add_mod (j1 + p) p n
  cases add_mod_eq_or_sub hr1 hrp with
  | inl h12 =>
    have hr2 : r2 = r1 + rp := by rw [hr2_eq, h12.2]
    have hr2_lt : r2 < n := by omega
    cases add_mod_eq_or_sub hr2_lt hrp with
    | inl h23 =>
      have hr3 : r3 = r2 + rp := by rw [hr3_eq, h23.2]
      exact ResidueCase.r1_lt_r2_lt_r3 (by omega) (by omega) (by omega) (by omega)
    | inr h23 =>
      have hr3 : r3 = r2 + rp - n := by rw [hr3_eq, h23.2]
      by_cases h13 : r1 <= r3
      . exact ResidueCase.r1_le_r3_lt_r2 h13 (by omega) hr2_lt (by omega)
      . exact ResidueCase.r3_lt_r1_lt_r2 (by omega) (by omega) hr2_lt (by omega)
  | inr h12 =>
    have hr2 : r2 = r1 + rp - n := by rw [hr2_eq, h12.2]
    have hr2_lt : r2 < n := by omega
    cases add_mod_eq_or_sub hr2_lt hrp with
    | inl h23 =>
      have hr3 : r3 = r2 + rp := by rw [hr3_eq, h23.2]
      by_cases h13 : r1 <= r3
      . exact ResidueCase.r2_lt_r1_le_r3 (by omega) h13 (by omega) (by omega)
      . exact ResidueCase.r2_lt_r3_lt_r1 (by omega) (by omega) hr1 (by omega)
    | inr h23 =>
      have hr3 : r3 = r2 + rp - n := by rw [hr3_eq, h23.2]
      exact ResidueCase.r3_lt_r2_lt_r1 (by omega) (by omega) hr1 (by omega)

/-- Case 1 (`r1 < r2`) inductive `G / Gbar` propagation (Sections 3.1.2-3.1.3):
handles both `q = 1` (zero intermediate tiles) and `q >= 2` uniformly, proving
`HeadInG (m2 + q) d G` and showing the suffix `[r2, n)` of `T_{m2}` lies outside `G`. -/
theorem case1_r1_lt_r2_propagation {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (h12 : j1 % n < (j1 + p) % n) :
    let m1 : Nat := j1 / n
    let m2 : Nat := (j1 + p) / n
    let r1 : Nat := j1 % n
    let r2 : Nat := (j1 + p) % n
    let d : Nat := r2 - r1
    let q : Nat := m2 - m1
    let G : Fin n -> Prop := tailSet L t0 m1 d
    (1 <= q /\ p = q * n + d /\ m2 = m1 + q) /\
    (forall k : Nat, k < q -> TailInG L t0 (m1 + k) d G /\ HeadInG L t0 (m2 + k + 1) d G) /\
    HeadInG L t0 (m2 + q) d G /\
    (forall v : Nat, r2 <= v -> v < n -> Not (G (latinWord L t0 (m2 * n + v)))) := by
  let m1 : Nat := j1 / n
  let m2 : Nat := (j1 + p) / n
  let r1 : Nat := j1 % n
  let r2 : Nat := (j1 + p) % n
  let d : Nat := r2 - r1
  let q : Nat := m2 - m1
  let G : Fin n -> Prop := tailSet L t0 m1 d
  have hr1 : r1 < n := Nat.mod_lt j1 L.pos
  have hr2 : r2 < n := Nat.mod_lt (j1 + p) L.pos
  have hd_pos : 0 < d := by omega
  have hd_lt : d < n := by omega
  have hdm1 : m1 * n + r1 = j1 := by
    have h := Nat.div_add_mod j1 n; rw [Nat.mul_comm] at h; exact h
  have hdm2 : m2 * n + r2 = j1 + p := by
    have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
  have hm1_le : m1 <= m2 := Nat.div_le_div_right (by omega)
  have hm2_eq : m2 = m1 + q := by omega
  have hp_eq : p = q * n + d := by
    have h1 : m2 * n = m1 * n + q * n := by
      rw [hm2_eq, Nat.add_mul]
    omega
  have hq_ge1 : 1 <= q := by
    by_cases h0 : q = 0
    . rw [h0, Nat.zero_mul, Nat.zero_add] at hp_eq
      omega
    . omega
  have hstep_fwd : forall k : Nat, k < q ->
      TailInG L t0 (m1 + k) d G -> HeadInG L t0 (m2 + k + 1) d G := by
    intro k hk htail
    apply headInG_of_tailInG_shift L t0 (Nat.le_of_lt hd_lt) htail
    intro v hv
    let idx : Nat := (m1 + k) * n + (v + n - d)
    have hlo : j1 <= idx := by
      have h1 : m1 * n <= (m1 + k) * n := Nat.mul_le_mul_right n (Nat.le_add_right m1 k)
      have h2 : r1 <= v + n - d := by omega
      dsimp only [idx]
      omega
    have hhi : idx <= j1 + p := by
      have hk1 : m1 + k + 1 <= m2 := by omega
      have hmul : (m1 + k + 1) * n <= m2 * n := Nat.mul_le_mul_right n hk1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have heq := hasOverlapAt_between hov hlo hhi
    have hidxp : idx + p = (m2 + k + 1) * n + v := by
      have hmul : (m2 + k + 1) * n = (m1 + k) * n + q * n + n := by
        rw [hm2_eq]
        have hsum : m1 + q + k + 1 = (m1 + k) + q + 1 := by omega
        rw [hsum, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      dsimp only [idx]
      omega
    rw [hidxp] at heq
    exact heq.symm
  have hstep_back : forall k : Nat, 1 <= k -> k < q ->
      HeadInG L t0 (m2 + k) d G -> TailInG L t0 (m1 + k) d G := by
    intro k hk1 hk hhead
    apply tailInG_of_headInG_shift L t0 (Nat.le_of_lt hd_lt) hhead
    intro u hu
    let idx : Nat := (m1 + k) * n + u
    have hlo : j1 <= idx := by
      have hmul : (m1 + 1) * n <= (m1 + k) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have hhi : idx <= j1 + p := by
      have hmul : (m1 + k + 1) * n <= m2 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have heq := hasOverlapAt_between hov hlo hhi
    have hidxp : idx + p = (m2 + k) * n + (u + d) := by
      have hmul : (m2 + k) * n = (m1 + k) * n + q * n := by
        rw [hm2_eq]
        have hsum : m1 + q + k = (m1 + k) + q := by omega
        rw [hsum, Nat.add_mul]
      dsimp only [idx]
      omega
    rw [hidxp] at heq
    exact heq
  have hind : forall k : Nat, k < q ->
      TailInG L t0 (m1 + k) d G /\ HeadInG L t0 (m2 + k + 1) d G := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : TailInG L t0 (m1 + 0) d G := by
        rw [Nat.add_zero]
        exact tailInG_tailSet L t0 m1 d
      exact And.intro h0 (hstep_fwd 0 hk h0)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have htail : TailInG L t0 (m1 + (k + 1)) d G :=
        hstep_back (k + 1) (by omega) hk hprev.2
      exact And.intro htail (hstep_fwd (k + 1) hk htail)
  have hhead_end : HeadInG L t0 (m2 + q) d G := by
    have hlast := (hind (q - 1) (by omega)).2
    have heq_idx : m2 + (q - 1) + 1 = m2 + q := by omega
    rw [heq_idx] at hlast
    exact hlast
  have htail_m2 : forall v : Nat, r2 <= v -> v < n ->
      Not (G (latinWord L t0 (m2 * n + v))) := by
    intro v hv_lo hv_hi hGv
    let u : Nat := v - d
    have hu_lo : r1 <= u := by omega
    have hu_hi : u < n - d := by omega
    let idx : Nat := m1 * n + u
    have hlo : j1 <= idx := by dsimp only [idx]; omega
    have hhi : idx <= j1 + p := by
      have hmul : (m1 + 1) * n <= m2 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have heq := hasOverlapAt_between hov hlo hhi
    have hidxp : idx + p = m2 * n + v := by
      have hmul : m2 * n = m1 * n + q * n := by rw [hm2_eq, Nat.add_mul]
      dsimp only [idx, u]
      omega
    rw [hidxp] at heq
    rw [<- heq] at hGv
    have hbad : n - d <= u := (tailInG_tailSet L t0 m1 d u (by omega)).mp hGv
    omega
  exact And.intro (And.intro hq_ge1 (And.intro hp_eq hm2_eq))
    (And.intro hind (And.intro hhead_end htail_m2))

/-- Case 1 subcase `r1 < r2 < r3` (Section 3.1.4): `G` cannot occur anywhere in `T_{m2}`,
contradicting `G` nonempty. -/
theorem case1_subcase_r1_lt_r2_lt_r3 {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (h12 : j1 % n < (j1 + p) % n)
    (hnowrap : (j1 + p) % n + ((j1 + p) % n - j1 % n) < n) : False := by
  have hprop := case1_r1_lt_r2_propagation L t0 hov hp_ge h12
  let m1 : Nat := j1 / n
  let m2 : Nat := (j1 + p) / n
  let r1 : Nat := j1 % n
  let r2 : Nat := (j1 + p) % n
  let d : Nat := r2 - r1
  let q : Nat := m2 - m1
  let G : Fin n -> Prop := tailSet L t0 m1 d
  have hr1 : r1 < n := Nat.mod_lt j1 L.pos
  have hr2 : r2 < n := Nat.mod_lt (j1 + p) L.pos
  have hdm1 : m1 * n + r1 = j1 := by
    have h := Nat.div_add_mod j1 n; rw [Nat.mul_comm] at h; exact h
  have hdm2 : m2 * n + r2 = j1 + p := by
    have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
  have hq_ge1 : 1 <= q := hprop.1.1
  have hp_eq : p = q * n + d := hprop.1.2.1
  have hm2_eq : m2 = m1 + q := hprop.1.2.2
  have hhead_end : HeadInG L t0 (m2 + q) d G := hprop.2.2.1
  have htail_m2 : forall v : Nat, r2 <= v -> v < n -> Not (G (latinWord L t0 (m2 * n + v))) :=
    hprop.2.2.2
  have hnone_m2 : forall u : Nat, u < n -> Not (G (latinWord L t0 (m2 * n + u))) := by
    intro u hu
    by_cases hlt : u < r2
    . let idx : Nat := m2 * n + u
      have hlo : j1 <= idx := by
        have hmul : (m1 + 1) * n <= m2 * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        dsimp only [idx]
        omega
      have hhi : idx <= j1 + p := by dsimp only [idx]; omega
      have heq := hasOverlapAt_between hov hlo hhi
      have hidxp : idx + p = (m2 + q) * n + (u + d) := by
        rw [Nat.add_mul]
        dsimp only [idx]
        omega
      rw [hidxp] at heq
      intro hGu
      rw [heq] at hGu
      have hbad : u + d < d := (hhead_end (u + d) (by omega)).mp hGu
      omega
    . exact htail_m2 u (by omega) hu
  cases tailSet_nonempty L t0 m1 d (by omega) (by omega) with
  | intro x hx =>
    cases latinWord_tile_surj L t0 m2 x with
    | intro u hu =>
      apply hnone_m2 u hu.1
      rw [hu.2]
      exact hx

/-- Case 1 subcases `r1 <= r3 < r2` and `r3 < r1 < r2` (Section 3.1.4, covering `n = 2` and `q = 1`):
equating the prefix `[0, n - d)` of `T_{m2}` with `[d, n)` of `T_{m2 + q}` places `c = w j2`
in both `G` and `Gbar`, yielding a tile collision in `T_{m2}`. -/
theorem case1_subcase_r1_lt_r2_wrap {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (h12 : j1 % n < (j1 + p) % n)
    (hwrap : n <= (j1 + p) % n + ((j1 + p) % n - j1 % n)) : False := by
  have hprop := case1_r1_lt_r2_propagation L t0 hov hp_ge h12
  let m1 : Nat := j1 / n
  let m2 : Nat := (j1 + p) / n
  let r1 : Nat := j1 % n
  let r2 : Nat := (j1 + p) % n
  let d : Nat := r2 - r1
  let q : Nat := m2 - m1
  let G : Fin n -> Prop := tailSet L t0 m1 d
  have hr1 : r1 < n := Nat.mod_lt j1 L.pos
  have hr2 : r2 < n := Nat.mod_lt (j1 + p) L.pos
  have hdm1 : m1 * n + r1 = j1 := by
    have h := Nat.div_add_mod j1 n; rw [Nat.mul_comm] at h; exact h
  have hdm2 : m2 * n + r2 = j1 + p := by
    have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
  have hq_ge1 : 1 <= q := hprop.1.1
  have hp_eq : p = q * n + d := hprop.1.2.1
  have hm2_eq : m2 = m1 + q := hprop.1.2.2
  have hhead_end : HeadInG L t0 (m2 + q) d G := hprop.2.2.1
  have hnotGc : Not (G (latinWord L t0 (m2 * n + r2))) :=
    hprop.2.2.2 r2 (Nat.le_refl r2) hr2
  cases latinWord_tile_surj L t0 (m2 + q) (latinWord L t0 (m2 * n + r2)) with
  | intro v hv =>
    have hnotGv : Not (G (latinWord L t0 ((m2 + q) * n + v))) := by
      rw [hv.2]
      exact hnotGc
    have hv_ge : d <= v := by
      apply Classical.byContradiction
      intro hlt
      exact hnotGv ((hhead_end v hv.1).mpr (by omega))
    let u : Nat := v - d
    have hu_lt_r2 : u < r2 := by omega
    let idx : Nat := m2 * n + u
    have hlo : j1 <= idx := by
      have hmul : (m1 + 1) * n <= m2 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have hhi : idx <= j1 + p := by dsimp only [idx]; omega
    have heq := hasOverlapAt_between hov hlo hhi
    have hidxp : idx + p = (m2 + q) * n + v := by
      rw [Nat.add_mul]
      dsimp only [idx, u]
      omega
    rw [hidxp, hv.2] at heq
    have hueq : u = r2 := latinWord_tile_inj L t0 m2 u r2 (by omega) hr2 heq
    omega

/-- Case 1 (`r2 < r1`) inductive `G / Gbar` propagation (Sections 3.1.2-3.1.3):
uses `p >= n` to force `q = m2 - m1 >= 2`, puts `q' = q - 1 >= 1`, and proves
`TailInG (m2 + k) d G` for all `k <= q'` and `HeadInG (m1 + 1 + k) d G` for all `k < q'`. -/
theorem case1_r2_lt_r1_propagation {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (h21 : (j1 + p) % n < j1 % n) :
    let m1 : Nat := j1 / n
    let m2 : Nat := (j1 + p) / n
    let r1 : Nat := j1 % n
    let r2 : Nat := (j1 + p) % n
    let d : Nat := r1 - r2
    let q : Nat := m2 - m1
    let q' : Nat := q - 1
    let G : Fin n -> Prop := tailSet L t0 m2 d
    (2 <= q /\ 1 <= q' /\ m2 = m1 + q' + 1 /\ p = q' * n + (n - d)) /\
    (forall k : Nat, k <= q' -> TailInG L t0 (m2 + k) d G) /\
    (forall k : Nat, k < q' -> HeadInG L t0 (m1 + 1 + k) d G) /\
    (TailInG L t0 (m2 + q') d G /\ Not (G (latinWord L t0 (j1 + p)))) := by
  let m1 : Nat := j1 / n
  let m2 : Nat := (j1 + p) / n
  let r1 : Nat := j1 % n
  let r2 : Nat := (j1 + p) % n
  let d : Nat := r1 - r2
  let q : Nat := m2 - m1
  let q' : Nat := q - 1
  let G : Fin n -> Prop := tailSet L t0 m2 d
  have hr1 : r1 < n := Nat.mod_lt j1 L.pos
  have hr2 : r2 < n := Nat.mod_lt (j1 + p) L.pos
  have hd_pos : 0 < d := by omega
  have hd_lt : d < n := by omega
  have hdm1 : m1 * n + r1 = j1 := by
    have h := Nat.div_add_mod j1 n; rw [Nat.mul_comm] at h; exact h
  have hdm2 : m2 * n + r2 = j1 + p := by
    have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
  have hq_ge2 : 2 <= q := by
    have hm1_le : m1 <= m2 := Nat.div_le_div_right (by omega)
    have hmul : m2 * n = m1 * n + q * n := by
      have hm2q : m2 = m1 + q := by omega
      rw [hm2q, Nat.add_mul]
    by_cases h0 : q = 0
    . rw [h0, Nat.zero_mul, Nat.add_zero] at hmul
      omega
    . by_cases h1 : q = 1
      . rw [h1, Nat.one_mul] at hmul
        omega
      . omega
  have hq'_ge1 : 1 <= q' := by omega
  have hm2_eq : m2 = m1 + q' + 1 := by
    have hm1_le : m1 <= m2 := Nat.div_le_div_right (by omega)
    omega
  have hp_eq : p = q' * n + (n - d) := by
    have hmul : m2 * n = m1 * n + q' * n + n := by
      rw [hm2_eq, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hstep_to_head : forall k : Nat, k < q' ->
      TailInG L t0 (m2 + k) d G -> HeadInG L t0 (m1 + 1 + k) d G := by
    intro k hk htail
    apply headInG_of_tailInG_shift L t0 (Nat.le_of_lt hd_lt) htail
    intro u hu
    let idx : Nat := (m1 + 1 + k) * n + u
    have hlo : j1 <= idx := by
      have hmul : (m1 + 1) * n <= (m1 + 1 + k) * n :=
        Nat.mul_le_mul_right n (Nat.le_add_right (m1 + 1) k)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have hhi : idx <= j1 + p := by
      have hmul : (m1 + 1 + k + 1) * n <= m2 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have heq := hasOverlapAt_between hov hlo hhi
    have hidxp : idx + p = (m2 + k) * n + (u + n - d) := by
      have hmul : (m2 + k) * n = (m1 + 1 + k) * n + q' * n := by
        rw [hm2_eq]
        have hsum : m1 + q' + 1 + k = (m1 + 1 + k) + q' := by omega
        rw [hsum, Nat.add_mul]
      dsimp only [idx]
      omega
    rw [hidxp] at heq
    exact heq
  have hstep_to_tail : forall k : Nat, k < q' ->
      HeadInG L t0 (m1 + 1 + k) d G -> TailInG L t0 (m2 + k + 1) d G := by
    intro k hk hhead
    apply tailInG_of_headInG_shift L t0 (Nat.le_of_lt hd_lt) hhead
    intro v hv
    let idx : Nat := (m1 + 1 + k) * n + (v + d)
    have hlo : j1 <= idx := by
      have hmul : (m1 + 1) * n <= (m1 + 1 + k) * n :=
        Nat.mul_le_mul_right n (Nat.le_add_right (m1 + 1) k)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have hhi : idx <= j1 + p := by
      have hmul : (m1 + 1 + k + 1) * n <= m2 * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [idx]
      omega
    have heq := hasOverlapAt_between hov hlo hhi
    have hidxp : idx + p = (m2 + k + 1) * n + v := by
      have hmul : (m2 + k + 1) * n = (m1 + 1 + k) * n + q' * n + n := by
        rw [hm2_eq]
        have hsum : m1 + q' + 1 + k + 1 = (m1 + 1 + k) + q' + 1 := by omega
        rw [hsum, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      dsimp only [idx]
      omega
    rw [hidxp] at heq
    exact heq.symm
  have hind_tail : forall k : Nat, k <= q' -> TailInG L t0 (m2 + k) d G := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero]
      exact tailInG_tailSet L t0 m2 d
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hhead := hstep_to_head k (by omega) hprev
      exact hstep_to_tail k (by omega) hhead
  have hind_head : forall k : Nat, k < q' -> HeadInG L t0 (m1 + 1 + k) d G :=
    fun k hk => hstep_to_head k hk (hind_tail k (by omega))
  have htail_end : TailInG L t0 (m2 + q') d G := hind_tail q' (Nat.le_refl q')
  have hnotGc : Not (G (latinWord L t0 (j1 + p))) := by
    intro hGc
    rw [<- hdm2] at hGc
    have hbad : n - d <= r2 := (tailInG_tailSet L t0 m2 d r2 hr2).mp hGc
    omega
  exact And.intro (And.intro hq_ge2 (And.intro hq'_ge1 (And.intro hm2_eq hp_eq)))
    (And.intro hind_tail (And.intro hind_head (And.intro htail_end hnotGc)))

/-- Case 1 subcase `r3 < r2 < r1` (Section 3.1.4): `G` occurs at position `0` of `T_{m2}` while
also occupying the last `d` positions `[n - d, n)` of `T_{m2}`, contradicting `d < n`. -/
theorem case1_subcase_r3_lt_r2_lt_r1 {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (h21 : (j1 + p) % n < j1 % n)
    (hd_le_r2 : j1 % n - (j1 + p) % n <= (j1 + p) % n) : False := by
  have hprop := case1_r2_lt_r1_propagation L t0 hov hp_ge h21
  let m1 : Nat := j1 / n
  let m2 : Nat := (j1 + p) / n
  let r1 : Nat := j1 % n
  let r2 : Nat := (j1 + p) % n
  let d : Nat := r1 - r2
  let q : Nat := m2 - m1
  let q' : Nat := q - 1
  let G : Fin n -> Prop := tailSet L t0 m2 d
  have hr1 : r1 < n := Nat.mod_lt j1 L.pos
  have hr2 : r2 < n := Nat.mod_lt (j1 + p) L.pos
  have hd_pos : 0 < d := by omega
  have hd_lt : d < n := by omega
  have hdm1 : m1 * n + r1 = j1 := by
    have h := Nat.div_add_mod j1 n; rw [Nat.mul_comm] at h; exact h
  have hdm2 : m2 * n + r2 = j1 + p := by
    have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
  have hm2_eq : m2 = m1 + q' + 1 := hprop.1.2.2.1
  have hp_eq : p = q' * n + (n - d) := hprop.1.2.2.2
  have htail_end : TailInG L t0 (m2 + q') d G := hprop.2.2.2.1
  let idx : Nat := m2 * n + 0
  have hlo : j1 <= idx := by
    have hmul : (m1 + 1) * n <= m2 * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [idx]
    omega
  have hhi : idx <= j1 + p := by dsimp only [idx]; omega
  have heq := hasOverlapAt_between hov hlo hhi
  have hidxp : idx + p = (m2 + q') * n + (n - d) := by
    rw [Nat.add_mul]
    dsimp only [idx]
    omega
  rw [hidxp] at heq
  have hG0 : G (latinWord L t0 (m2 * n + 0)) := by
    rw [heq]
    exact (htail_end (n - d) (by omega)).mpr (Nat.le_refl _)
  have hbad : n - d <= 0 := (tailInG_tailSet L t0 m2 d 0 L.pos).mp hG0
  omega

/-- Case 1 subcases `r2 < r1 <= r3` and `r2 < r3 < r1` (Section 3.1.4, covering `n = 2`):
`j3` falls in the last `d` positions of `T_{m2 + q'}` (which lie in `G`), contradicting
`w j3 = w j2 = c notin G`. -/
theorem case1_subcase_r2_lt_r1_wrap {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (h21 : (j1 + p) % n < j1 % n)
    (hr2_lt_d : (j1 + p) % n < j1 % n - (j1 + p) % n) : False := by
  have hprop := case1_r2_lt_r1_propagation L t0 hov hp_ge h21
  let m1 : Nat := j1 / n
  let m2 : Nat := (j1 + p) / n
  let r1 : Nat := j1 % n
  let r2 : Nat := (j1 + p) % n
  let d : Nat := r1 - r2
  let q : Nat := m2 - m1
  let q' : Nat := q - 1
  let G : Fin n -> Prop := tailSet L t0 m2 d
  have hr1 : r1 < n := Nat.mod_lt j1 L.pos
  have hr2 : r2 < n := Nat.mod_lt (j1 + p) L.pos
  have hd_lt : d < n := by omega
  have hdm2 : m2 * n + r2 = j1 + p := by
    have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
  have hp_eq : p = q' * n + (n - d) := hprop.1.2.2.2
  have htail_end : TailInG L t0 (m2 + q') d G := hprop.2.2.2.1
  have hnotGc : Not (G (latinWord L t0 (j1 + p))) := hprop.2.2.2.2
  have hend := hasOverlapAt_endpoints hov
  have hj3_eq : j1 + 2 * p = (m2 + q') * n + (n - d + r2) := by
    rw [Nat.add_mul]
    omega
  have hGj3 : G (latinWord L t0 (j1 + 2 * p)) := by
    rw [hj3_eq]
    exact (htail_end (n - d + r2) (by omega)).mpr (by omega)
  rw [<- hend.2] at hGj3
  exact hnotGc hGj3

/-- Complete Case 1 refutation (Section 3.1): no overlap of period `p >= n` with `p % n != 0`
can occur in `latinWord L t0`. -/
theorem case1_no_overlap_not_dvd {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (hndiv : Ne (p % n) 0) : False := by
  cases classify_residue_six_cases L.hn hndiv with
  | r1_lt_r2_lt_r3 h12 h23 hr3 heq =>
    exact case1_subcase_r1_lt_r2_lt_r3 L t0 hov hp_ge h12 (by omega)
  | r1_le_r3_lt_r2 h13 h32 hr2 heq =>
    exact case1_subcase_r1_lt_r2_wrap L t0 hov hp_ge (by omega) (by omega)
  | r3_lt_r1_lt_r2 h31 h12 hr2 heq =>
    exact case1_subcase_r1_lt_r2_wrap L t0 hov hp_ge h12 (by omega)
  | r3_lt_r2_lt_r1 h32 h21 hr1 heq =>
    exact case1_subcase_r3_lt_r2_lt_r1 L t0 hov hp_ge h21 (by omega)
  | r2_lt_r1_le_r3 h21 h13 hr3 heq =>
    exact case1_subcase_r2_lt_r1_wrap L t0 hov hp_ge h21 (by omega)
  | r2_lt_r3_lt_r1 h23 h31 hr1 heq =>
    exact case1_subcase_r2_lt_r1_wrap L t0 hov hp_ge (by omega) (by omega)

/-! ## Section 3: Case 2 Strict Period Contraction and Flagship Theorem 1 -/

/-- Case 2 period contraction (Section 3.2): when `n <= p` and `p % n = 0`, decimating along
`i = j1 % n` and inverting the column permutation `pi_i = L.colPerm i` produces a strictly
shorter overlap of period `p / n < p` in `latinWord L t0`. -/
theorem case2_shorter_overlap_of_dvd {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) (hp_ge : n <= p)
    (hdvd : p % n = 0) :
    p / n < p /\ HasOverlapAt (latinWord L t0) (j1 / n) (p / n) := by
  have hdec : HasOverlapAt (decimate (j1 % n) n (latinWord L t0)) (j1 / n) (p / n) :=
    decimate_overlap_of_dvd L.pos hp_ge hdvd hov
  have hi : j1 % n < n := Nat.mod_lt j1 L.pos
  have hov' : HasOverlapAt (latinWord L t0) (j1 / n) (p / n) :=
    (hasOverlapAt_decimate_latinWord_iff L t0 (Fin.mk (j1 % n) hi) (j1 / n) (p / n)).mp hdec
  have hlt : p / n < p := by
    have hq_pos : 0 < p / n := hov'.1
    have hp_eq : (p / n) * n = p := by
      have h := Nat.div_add_mod p n
      rw [hdvd, Nat.add_zero, Nat.mul_comm] at h
      exact h
    have hn2 : 2 <= n := L.hn
    have hmul : (p / n) * 2 <= (p / n) * n := Nat.mul_le_mul_left (p / n) hn2
    omega
  exact And.intro hlt hov'

/-- **Theorem 1 (Tompkins 2007, repaired with explicit `2 <= n`):**
For every normalized Latin square `L` of order `n >= 2` and every initial letter `t0 : Fin n`,
the Latin square Thue-Morse sequence `l^omega(t0)` is overlap-free. -/
theorem theorem1_latinWord_overlapFree {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) :
    IsOverlapFree (latinWord L t0) := by
  intro hov
  have hexP : Exists fun p : Nat => Exists fun j1 : Nat => HasOverlapAt (latinWord L t0) j1 p := by
    cases hov with
    | intro j1 hj =>
      cases hj with
      | intro p hp => exact Exists.intro p (Exists.intro j1 hp)
  cases exists_min_nat (fun p => Exists fun j1 => HasOverlapAt (latinWord L t0) j1 p) hexP with
  | intro p hmin =>
    cases hmin.1 with
    | intro j1 hj1 =>
      have hp_ge : n <= p := overlap_period_ge_n L t0 hj1
      by_cases hdvd : p % n = 0
      . have hshort := case2_shorter_overlap_of_dvd L t0 hj1 hp_ge hdvd
        exact hmin.2 (p / n) hshort.1 (Exists.intro (j1 / n) hshort.2)
      . exact case1_no_overlap_not_dvd L t0 hj1 hp_ge hdvd

/-- Fixed-point form of Theorem 1: every infinite fixed point `w` of a normalized Latin square
morphism `L` (`2 <= n`) is overlap-free. -/
theorem theorem1_fixedPoint_overlapFree {n : Nat} (L : NormalizedLatinSquare n)
    (w : Nat -> Fin n) (hfp : IsFixedPointOf L.entry w) : IsOverlapFree w := by
  have heq : w = latinWord L (w 0) := funext (isFixedPoint_eq_latinWord L w hfp)
  rw [heq]
  exact theorem1_latinWord_overlapFree L (w 0)

/-- Explicit `c x c x c` factor form of Theorem 1: no word `[c] ++ x ++ [c] ++ x ++ [c]` occurs
as a factor of `latinWord L t0`. -/
theorem theorem1_no_cxcxc_factor {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    (c : Fin n) (x : List (Fin n)) :
    Not (IsFactorOf ([c] ++ x ++ [c] ++ x ++ [c]) (latinWord L t0)) := by
  intro hfac
  apply theorem1_latinWord_overlapFree L t0
  exact (hasOverlap_iff_isFactorOf_overlapWord (latinWord L t0)).mpr
    (Exists.intro ([c] ++ x ++ [c] ++ x ++ [c])
      (And.intro (Exists.intro c (Exists.intro x rfl)) hfac))

/-! ## Section 4: Classical Corollaries (`Z/nZ`, Binary Thue-Morse, Frid, and Section 2 Example) -/

/-- Decidable Boolean checker verifying injectivity of a function `f : Fin n -> Fin n`. -/
def checkFinInjBool {n : Nat} (f : Fin n -> Fin n) : Bool :=
  (List.finRange n).all (fun a => (List.finRange n).all (fun b => !(f a == f b) || (a == b)))

/-- Soundness of `checkFinInjBool`: `checkFinInjBool f = true` implies `IsFinInjective f`. -/
theorem isFinInjective_of_checkFinInjBool {n : Nat} {f : Fin n -> Fin n}
    (h : checkFinInjBool f = true) : IsFinInjective f := by
  intro a b hab
  unfold checkFinInjBool at h
  have ha := List.all_eq_true.mp h a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  cases Bool.or_eq_true_iff.mp hb with
  | inl hne =>
    have hbeq : (f a == f b) = true := beq_iff_eq.mpr hab
    rw [hbeq] at hne
    cases hne
  | inr heq => exact beq_iff_eq.mp heq

/-- Decidable Boolean checker verifying `IsRowInjective` for an `n x n` table. -/
def checkRowInjBool {n : Nat} (entry : Fin n -> Fin n -> Fin n) : Bool :=
  (List.finRange n).all (fun i => checkFinInjBool (fun c => entry i c))

/-- Soundness of `checkRowInjBool`. -/
theorem isRowInjective_of_checkRowInjBool {n : Nat} {entry : Fin n -> Fin n -> Fin n}
    (h : checkRowInjBool entry = true) : IsRowInjective entry := by
  intro i
  exact isFinInjective_of_checkFinInjBool (List.all_eq_true.mp h i (List.mem_finRange i))

/-- Decidable Boolean checker verifying `IsColInjective` for an `n x n` table. -/
def checkColInjBool {n : Nat} (entry : Fin n -> Fin n -> Fin n) : Bool :=
  (List.finRange n).all (fun j => checkFinInjBool (fun r => entry r j))

/-- Soundness of `checkColInjBool`. -/
theorem isColInjective_of_checkColInjBool {n : Nat} {entry : Fin n -> Fin n -> Fin n}
    (h : checkColInjBool entry = true) : IsColInjective entry := by
  intro j
  exact isFinInjective_of_checkFinInjBool (List.all_eq_true.mp h j (List.mem_finRange j))

/-- Decidable Boolean checker verifying `IsNormalizedTable` for an `n x n` table (`0 < n`). -/
def checkNormalizedBool {n : Nat} (hn : 0 < n) (entry : Fin n -> Fin n -> Fin n) : Bool :=
  (List.finRange n).all (fun i => entry i (Fin.mk 0 hn) == i)

/-- Soundness of `checkNormalizedBool`. -/
theorem isNormalizedTable_of_checkNormalizedBool {n : Nat} {hn : 0 < n}
    {entry : Fin n -> Fin n -> Fin n} (h : checkNormalizedBool hn entry = true) :
    IsNormalizedTable hn entry := by
  intro i
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))

/-- The Cayley table of the cyclic group `Z/nZ` (`entry i j = (i + j) % n`) as a normalized
Latin square for every `n >= 2` (Allouche-Shallit morphism `phi_n`). -/
def cyclicLatinSquare (n : Nat) (hn : 2 <= n) : NormalizedLatinSquare n where
  hn := hn
  entry := fun i j => Fin.mk ((i.val + j.val) % n) (Nat.mod_lt _ (by omega))
  firstCol := fun i => by
    apply Fin.ext
    simp only [Nat.add_zero]
    exact Nat.mod_eq_of_lt i.isLt
  rowInj := fun i c1 c2 h => by
    have hv : (i.val + c1.val) % n = (i.val + c2.val) % n := congrArg Fin.val h
    have h1 := add_mod_eq_or_sub i.isLt c1.isLt
    have h2 := add_mod_eq_or_sub i.isLt c2.isLt
    apply Fin.ext
    cases h1 with
    | inl ha =>
      cases h2 with
      | inl hb => omega
      | inr hb => omega
    | inr ha =>
      cases h2 with
      | inl hb => omega
      | inr hb => omega
  colInj := fun j r1 r2 h => by
    have hv : (r1.val + j.val) % n = (r2.val + j.val) % n := congrArg Fin.val h
    have h1 := add_mod_eq_or_sub r1.isLt j.isLt
    have h2 := add_mod_eq_or_sub r2.isLt j.isLt
    apply Fin.ext
    cases h1 with
    | inl ha =>
      cases h2 with
      | inl hb => omega
      | inr hb => omega
    | inr ha =>
      cases h2 with
      | inl hb => omega
      | inr hb => omega

/-- **Corollary (Allouche & Shallit 2000 [3]):**
For every `n >= 2` and every starting letter `t0 : Fin n`, the cyclic `Z/nZ` generalization
`phi_n^omega(t0)` of the Thue-Morse sequence is overlap-free. -/
theorem corollary_allouche_shallit_zn_overlapFree (n : Nat) (hn : 2 <= n) (t0 : Fin n) :
    IsOverlapFree (latinWord (cyclicLatinSquare n hn) t0) :=
  theorem1_latinWord_overlapFree (cyclicLatinSquare n hn) t0

/-- The classical `2 x 2` binary Thue-Morse Latin square (`0 -> 01`, `1 -> 10`). -/
def thueMorseSquare : NormalizedLatinSquare 2 :=
  cyclicLatinSquare 2 (by omega)

/-- **Corollary (Thue 1912 [7]):** Both fixed points `mu^omega(0)` and `mu^omega(1)` of the
binary Thue-Morse morphism are overlap-free. -/
theorem corollary_thue_morse_overlapFree :
    IsOverlapFree (latinWord thueMorseSquare (Fin.mk 0 (by omega))) /\
    IsOverlapFree (latinWord thueMorseSquare (Fin.mk 1 (by omega))) :=
  And.intro
    (theorem1_latinWord_overlapFree thueMorseSquare (Fin.mk 0 (by omega)))
    (theorem1_latinWord_overlapFree thueMorseSquare (Fin.mk 1 (by omega)))

/-- Helper evaluating a prefix of `latinWord L t0` via bounded `iterLetter` at exponent `e`. -/
private theorem factor_latinWord_eq_iterLetter_map {n : Nat} (L : NormalizedLatinSquare n)
    (t0 : Fin n) (e start len : Nat) (hbnd : start + len <= n ^ e) :
    (factor (latinWord L t0) start len).map Fin.val =
      (List.range len).map (fun k =>
        (iterLetter L.toUniformMorphism L.pos e t0 (start + k)).val) := by
  apply List.ext_getElem
  . simp [factor_length]
  . intro k h1 h2
    have hk : k < len := by simpa [factor_length] using h1
    rw [List.getElem_map, factor_getElem, List.getElem_map, List.getElem_range]
    have heq := morphicWord_eq_iterLetter L.toUniformMorphism L.hn t0
      (L.toUniformMorphism_prolongable t0) e (start + k) (by omega)
    exact congrArg Fin.val heq

/-- Explicit prefix verification of the binary Thue-Morse sequence (Tompkins p. 239-240):
the first 16 letters of `mu^omega(0)` are `0110100110010110`. -/
theorem thueMorse_prefix_16 :
    (factor (latinWord thueMorseSquare (Fin.mk 0 (by omega))) 0 16).map Fin.val =
      [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] := by
  rw [factor_latinWord_eq_iterLetter_map thueMorseSquare (Fin.mk 0 (by omega)) 4 0 16 (by decide)]
  decide

/-- **Corollary (Frid 2001 [6], Remark 1):**
Every morphism obtained by permuting columns `1, ..., n - 1` of the Cayley table of `Z/nZ`
(fixing column `0`) produces overlap-free fixed points for all `n >= 2`. -/
theorem corollary_frid_colPerm_zn_overlapFree (n : Nat) (hn : 2 <= n)
    (sigma : Fin n -> Fin n) (hinj : IsFinInjective sigma)
    (h0 : sigma (Fin.mk 0 (by omega)) = Fin.mk 0 (by omega)) (t0 : Fin n) :
    IsOverlapFree (latinWord ((cyclicLatinSquare n hn).permuteCols sigma hinj h0) t0) :=
  theorem1_latinWord_overlapFree ((cyclicLatinSquare n hn).permuteCols sigma hinj h0) t0

/-- Transposition of columns `1` and `2` on `Fin 3` (fixing column `0`). -/
def swapCol12Fin3 (c : Fin 3) : Fin 3 :=
  match c.val with
  | 0 => Fin.mk 0 (by omega)
  | 1 => Fin.mk 2 (by omega)
  | _ => Fin.mk 1 (by omega)

/-- Tompkins's Section 2 `3 x 3` Latin square `[[0,2,1],[1,0,2],[2,1,0]]` (1-indexed
`[[1,3,2],[2,1,3],[3,2,1]]`), obtained from `Z/3Z` by transposing the last two columns. -/
def tompkinsSec2Square3 : NormalizedLatinSquare 3 :=
  (cyclicLatinSquare 3 (by omega)).permuteCols swapCol12Fin3
    (isFinInjective_of_checkFinInjBool (by decide)) rfl

/-- Tompkins's Section 2 `3 x 3` Latin square yields overlap-free sequences for all starting
letters, and its first 18 letters starting from `0` match `132321213321213132` (0-indexed). -/
theorem tompkinsSec2Square3_overlapFree_and_prefix :
    (forall t0 : Fin 3, IsOverlapFree (latinWord tompkinsSec2Square3 t0)) /\
    (factor (latinWord tompkinsSec2Square3 (Fin.mk 0 (by omega))) 0 18).map Fin.val =
      [0, 2, 1, 2, 1, 0, 1, 0, 2, 2, 1, 0, 1, 0, 2, 0, 2, 1] := by
  refine And.intro (fun t0 => theorem1_latinWord_overlapFree tompkinsSec2Square3 t0) ?_
  rw [factor_latinWord_eq_iterLetter_map tompkinsSec2Square3 (Fin.mk 0 (by omega)) 3 0 18 (by decide)]
  decide

/-! ## Section 5: Remark 1 `6 x 6` Denes-Keedwell Non-Cayley Theorem -/

/-- Pure-`Init` group structure on a carrier type `G`. -/
structure FinGroup (G : Type) where
  -- Binary group multiplication.
  mul : G -> G -> G
  -- Two-sided identity element.
  one : G
  -- Two-sided group inverse operation.
  inv : G -> G
  -- Associativity of multiplication.
  mul_assoc : forall a b c : G, mul (mul a b) c = mul a (mul b c)
  -- Left identity law.
  one_mul : forall a : G, mul one a = a
  -- Right identity law.
  mul_one : forall a : G, mul a one = a
  -- Left inverse law.
  inv_mul_cancel : forall a : G, mul (inv a) a = one
  -- Right inverse law.
  mul_inv_cancel : forall a : G, mul a (inv a) = one

/-- An `n x n` table `entry` is isotopic to (or embeds isotopically into) a group Cayley table
when there exist a group `(G, mul)` and maps `alpha, beta, gamma : Fin n -> G` with `gamma`
injective such that `gamma (entry r c) = mul (alpha r) (beta c)` for all `r, c`. -/
def IsIsotopicToGroupCayley {n : Nat} (entry : Fin n -> Fin n -> Fin n) : Prop :=
  Exists fun G : Type =>
    Exists fun grp : FinGroup G =>
      Exists fun alpha : Fin n -> G =>
        Exists fun beta : Fin n -> G =>
          Exists fun gamma : Fin n -> G =>
            (forall x y : Fin n, gamma x = gamma y -> x = y) /\
            forall r c : Fin n, gamma (entry r c) = grp.mul (alpha r) (beta c)

/-- **Quadrangle Criterion (Denes & Keedwell 1974):**
Every table isotopic to any group Cayley table satisfies the quadrangle implication: if
`entry r1 c1 = entry r2 c2`, `entry r1 c3 = entry r2 c4`, and `entry r3 c1 = entry r4 c2`,
then `entry r3 c3 = entry r4 c4`. -/
theorem quadrangle_criterion_of_isotopic_group {n : Nat} {entry : Fin n -> Fin n -> Fin n}
    (hiso : IsIsotopicToGroupCayley entry)
    (r1 r2 r3 r4 c1 c2 c3 c4 : Fin n)
    (h1 : entry r1 c1 = entry r2 c2)
    (h2 : entry r1 c3 = entry r2 c4)
    (h3 : entry r3 c1 = entry r4 c2) :
    entry r3 c3 = entry r4 c4 := by
  cases hiso with
  | intro G hG =>
    cases hG with
    | intro grp hgrp =>
      cases hgrp with
      | intro alpha halpha =>
        cases halpha with
        | intro beta hbeta =>
          cases hbeta with
          | intro gamma hgamma =>
            have hginj := hgamma.1
            have htab := hgamma.2
            have he1 : grp.mul (alpha r1) (beta c1) = grp.mul (alpha r2) (beta c2) := by
              rw [<- htab r1 c1, <- htab r2 c2, h1]
            have he2 : grp.mul (alpha r1) (beta c3) = grp.mul (alpha r2) (beta c4) := by
              rw [<- htab r1 c3, <- htab r2 c4, h2]
            have he3 : grp.mul (alpha r3) (beta c1) = grp.mul (alpha r4) (beta c2) := by
              rw [<- htab r3 c1, <- htab r4 c2, h3]
            have hrel1 : grp.mul (grp.inv (alpha r1)) (alpha r2) =
                grp.mul (beta c1) (grp.inv (beta c2)) := by
              have hstep1 := congrArg (fun z => grp.mul (grp.inv (alpha r1)) z) he1
              have hstep2 := congrArg (fun z => grp.mul z (grp.inv (beta c2))) hstep1
              rw [<- grp.mul_assoc, grp.inv_mul_cancel, grp.one_mul] at hstep2
              rw [<- grp.mul_assoc, grp.mul_assoc (grp.inv (alpha r1)) (alpha r2) (beta c2)] at hstep2
              rw [grp.mul_assoc (grp.inv (alpha r1)) (grp.mul (alpha r2) (beta c2)) (grp.inv (beta c2))] at hstep2
              rw [grp.mul_assoc (alpha r2) (beta c2) (grp.inv (beta c2)),
                grp.mul_inv_cancel, grp.mul_one] at hstep2
              exact hstep2.symm
            have hbeta3 : beta c3 =
                grp.mul (grp.mul (beta c1) (grp.inv (beta c2))) (beta c4) := by
              have hstep := congrArg (fun z => grp.mul (grp.inv (alpha r1)) z) he2
              rw [<- grp.mul_assoc, grp.inv_mul_cancel, grp.one_mul, <- grp.mul_assoc, hrel1] at hstep
              exact hstep
            have he4 : grp.mul (alpha r3) (beta c3) = grp.mul (alpha r4) (beta c4) := by
              rw [hbeta3]
              rw [<- grp.mul_assoc, <- grp.mul_assoc, he3]
              rw [grp.mul_assoc (alpha r4) (beta c2) (grp.inv (beta c2)),
                grp.mul_inv_cancel, grp.mul_one]
            apply hginj
            rw [htab r3 c3, htab r4 c4]
            exact he4

/-- Entry function of the `6 x 6` Denes-Keedwell Latin square from Tompkins Remark 1
(0-indexed from Denes & Keedwell 1974, p. 27). -/
def denesKeedwell6Entry (r c : Fin 6) : Fin 6 :=
  match r.val, c.val with
  | 0, 0 => Fin.mk 0 (by omega)
  | 0, 1 => Fin.mk 1 (by omega)
  | 0, 2 => Fin.mk 2 (by omega)
  | 0, 3 => Fin.mk 3 (by omega)
  | 0, 4 => Fin.mk 4 (by omega)
  | 0, _ => Fin.mk 5 (by omega)
  | 1, 0 => Fin.mk 1 (by omega)
  | 1, 1 => Fin.mk 0 (by omega)
  | 1, 2 => Fin.mk 5 (by omega)
  | 1, 3 => Fin.mk 2 (by omega)
  | 1, 4 => Fin.mk 3 (by omega)
  | 1, _ => Fin.mk 4 (by omega)
  | 2, 0 => Fin.mk 2 (by omega)
  | 2, 1 => Fin.mk 3 (by omega)
  | 2, 2 => Fin.mk 4 (by omega)
  | 2, 3 => Fin.mk 1 (by omega)
  | 2, 4 => Fin.mk 5 (by omega)
  | 2, _ => Fin.mk 0 (by omega)
  | 3, 0 => Fin.mk 3 (by omega)
  | 3, 1 => Fin.mk 4 (by omega)
  | 3, 2 => Fin.mk 0 (by omega)
  | 3, 3 => Fin.mk 5 (by omega)
  | 3, 4 => Fin.mk 1 (by omega)
  | 3, _ => Fin.mk 2 (by omega)
  | 4, 0 => Fin.mk 4 (by omega)
  | 4, 1 => Fin.mk 5 (by omega)
  | 4, 2 => Fin.mk 3 (by omega)
  | 4, 3 => Fin.mk 0 (by omega)
  | 4, 4 => Fin.mk 2 (by omega)
  | 4, _ => Fin.mk 1 (by omega)
  | _, 0 => Fin.mk 5 (by omega)
  | _, 1 => Fin.mk 2 (by omega)
  | _, 2 => Fin.mk 1 (by omega)
  | _, 3 => Fin.mk 4 (by omega)
  | _, 4 => Fin.mk 0 (by omega)
  | _, _ => Fin.mk 3 (by omega)

/-- The `6 x 6` Denes-Keedwell Latin square bundled as a `NormalizedLatinSquare 6`. -/
def denesKeedwell6 : NormalizedLatinSquare 6 where
  hn := by omega
  entry := denesKeedwell6Entry
  firstCol := isNormalizedTable_of_checkNormalizedBool (by decide)
  rowInj := isRowInjective_of_checkRowInjBool (by decide)
  colInj := isColInjective_of_checkColInjBool (by decide)

/-- Explicit quadrangle violation `(r1,r2,r3,r4,c1,c2,c3,c4) = (0,1,2,5,0,1,1,0)` in `denesKeedwell6`:
`L(0,0) = L(1,1) = 0`, `L(0,1) = L(1,0) = 1`, `L(2,0) = L(5,1) = 2`, yet `L(2,1) = 3 != 5 = L(5,0)`. -/
theorem denesKeedwell6_quadrangle_violation :
    denesKeedwell6.entry (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) =
      denesKeedwell6.entry (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) /\
    denesKeedwell6.entry (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) =
      denesKeedwell6.entry (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) /\
    denesKeedwell6.entry (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega)) =
      denesKeedwell6.entry (Fin.mk 5 (by omega)) (Fin.mk 1 (by omega)) /\
    Ne (denesKeedwell6.entry (Fin.mk 2 (by omega)) (Fin.mk 1 (by omega)))
      (denesKeedwell6.entry (Fin.mk 5 (by omega)) (Fin.mk 0 (by omega))) := by
  refine And.intro rfl (And.intro rfl (And.intro rfl ?_))
  decide

/-- `denesKeedwell6` is NOT isotopic to the Cayley table of ANY group (Remark 1, Denes & Keedwell
1974, p. 27), proving Theorem 1 strictly extends beyond group Cayley tables and their isotopies. -/
theorem theorem_denesKeedwell6_not_isotopic_to_group :
    Not (IsIsotopicToGroupCayley denesKeedwell6.entry) := by
  intro hiso
  have hv := denesKeedwell6_quadrangle_violation
  exact hv.2.2.2 (quadrangle_criterion_of_isotopic_group hiso
    (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) (Fin.mk 5 (by omega))
    (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega))
    hv.1 hv.2.1 hv.2.2.1)

/-- Combined Remark 1 theorem: `denesKeedwell6` is not isotopic to any group Cayley table, yet
every fixed point `l^omega(t0)` (`t0 : Fin 6`) is overlap-free. -/
theorem theorem_denesKeedwell6_overlapFree_nonCayley :
    Not (IsIsotopicToGroupCayley denesKeedwell6.entry) /\
    forall t0 : Fin 6, IsOverlapFree (latinWord denesKeedwell6 t0) :=
  And.intro theorem_denesKeedwell6_not_isotopic_to_group
    (fun t0 => theorem1_latinWord_overlapFree denesKeedwell6 t0)

/-! ## Section 6: Three Kernel-Checked Sharpness Counterexamples -/

/-- Sharpness Control 1 table (`n = 1`): unique `1 x 1` normalized Latin square `[[0]]`. -/
def latinSquare1Entry (_ _ : Fin 1) : Fin 1 :=
  Fin.mk 0 (by omega)

/-- Constant fixed-point sequence `0^omega` of the `1 x 1` normalized Latin square. -/
def latinWord1 (_ : Nat) : Fin 1 :=
  Fin.mk 0 (by omega)

/-- **Sharpness Control 1 (`2 <= n` is strictly necessary):**
At `n = 1`, `latinSquare1Entry` is a normalized Latin square whose fixed point `0^omega` is
constant, non-growing, and immediately contains the overlap `000` at `(start = 0, p = 1)`. -/
theorem sharpness_n1_overlap :
    IsLatinTable latinSquare1Entry /\
    IsNormalizedTable (by omega : 0 < 1) latinSquare1Entry /\
    IsFixedPointOf latinSquare1Entry latinWord1 /\
    (factor latinWord1 0 3).map Fin.val = [0, 0, 0] /\
    HasOverlapAt latinWord1 0 1 /\
    Not (IsOverlapFree latinWord1) := by
  have hlat : IsLatinTable latinSquare1Entry :=
    And.intro (isRowInjective_of_checkRowInjBool (by decide))
      (isColInjective_of_checkColInjBool (by decide))
  have hnorm : IsNormalizedTable (by omega : 0 < 1) latinSquare1Entry :=
    isNormalizedTable_of_checkNormalizedBool (by decide)
  have hfp : IsFixedPointOf latinSquare1Entry latinWord1 := fun _ _ => rfl
  have hov : HasOverlapAt latinWord1 0 1 := And.intro (by omega) (fun _ _ => rfl)
  exact And.intro hlat (And.intro hnorm (And.intro hfp (And.intro rfl
    (And.intro hov (fun hf => hf (Exists.intro 0 (Exists.intro 1 hov)))))))

/-- Sharpness Control 2 table: non-normalized `2 x 2` Latin square `[[1, 0], [0, 1]]`. -/
def nonNormLatin2Entry (r c : Fin 2) : Fin 2 :=
  match r.val, c.val with
  | 0, 0 => Fin.mk 1 (by omega)
  | 0, _ => Fin.mk 0 (by omega)
  | _, 0 => Fin.mk 0 (by omega)
  | _, _ => Fin.mk 1 (by omega)

/-- The `2`-uniform morphism induced by the non-normalized `2 x 2` Latin square `[[1, 0], [0, 1]]`. -/
def nonNormLatin2Morph : UniformMorphism 2 2 where
  img := nonNormLatin2Entry

/-- **Sharpness Control 2 (first-column normalization / prolongability is strictly necessary):**
The `2 x 2` table `[[1, 0], [0, 1]]` is a genuine Latin square of order `2`, yet fails
normalization, fails `IsProlongableOn` on every letter, oscillates in prefix (`[1, 0]` vs
`[0, 1, 1, 0]`), and admits NO infinite fixed point at all. -/
theorem sharpness_nonNormalized_no_fixedPoint :
    IsLatinTable nonNormLatin2Entry /\
    Not (IsNormalizedTable (by omega : 0 < 2) nonNormLatin2Entry) /\
    (forall t : Fin 2, Not (IsProlongableOn nonNormLatin2Morph (by omega) t)) /\
    (iterApply nonNormLatin2Morph 1 [Fin.mk 0 (by omega)]).map Fin.val = [1, 0] /\
    (iterApply nonNormLatin2Morph 2 [Fin.mk 0 (by omega)]).map Fin.val = [0, 1, 1, 0] /\
    Not (Exists fun w : Nat -> Fin 2 => IsFixedPointOf nonNormLatin2Entry w) := by
  have hlat : IsLatinTable nonNormLatin2Entry :=
    And.intro (isRowInjective_of_checkRowInjBool (by decide))
      (isColInjective_of_checkColInjBool (by decide))
  have hnoProl : forall t : Fin 2, Not (IsProlongableOn nonNormLatin2Morph (by omega) t) := by
    intro t ht
    cases t with
    | mk v hv =>
      match v with
      | 0 =>
        have hval := congrArg Fin.val ht
        simp only [nonNormLatin2Morph, nonNormLatin2Entry] at hval
        omega
      | 1 =>
        have hval := congrArg Fin.val ht
        simp only [nonNormLatin2Morph, nonNormLatin2Entry] at hval
        omega
      | v + 2 => omega
  have hnoNorm : Not (IsNormalizedTable (by omega : 0 < 2) nonNormLatin2Entry) :=
    fun hn => hnoProl (Fin.mk 0 (by omega)) (hn (Fin.mk 0 (by omega)))
  have hnoFp : Not (Exists fun w : Nat -> Fin 2 => IsFixedPointOf nonNormLatin2Entry w) := by
    intro hex
    cases hex with
    | intro w hw =>
      have h0 := hw 0 (Fin.mk 0 (by omega))
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      exact hnoProl (w 0) h0.symm
  exact And.intro hlat (And.intro hnoNorm (And.intro hnoProl
    (And.intro (by decide) (And.intro (by decide) hnoFp))))

/-- Sharpness Control 3 table: normalized `3 x 3` row-permutation table
`M = [[0, 1, 2], [1, 0, 2], [2, 0, 1]]` whose rows are all permutations and whose first column
is `(0, 1, 2)`, failing ONLY column bijectivity (`M(0, 2) = 2 = M(1, 2)`). -/
def nonLatinRowPerm3Entry (r c : Fin 3) : Fin 3 :=
  match r.val, c.val with
  | 0, 0 => Fin.mk 0 (by omega)
  | 0, 1 => Fin.mk 1 (by omega)
  | 0, _ => Fin.mk 2 (by omega)
  | 1, 0 => Fin.mk 1 (by omega)
  | 1, 1 => Fin.mk 0 (by omega)
  | 1, _ => Fin.mk 2 (by omega)
  | _, 0 => Fin.mk 2 (by omega)
  | _, 1 => Fin.mk 0 (by omega)
  | _, _ => Fin.mk 1 (by omega)

/-- The `3`-uniform morphism induced by `nonLatinRowPerm3Entry`. -/
def nonLatinRowPerm3Morph : UniformMorphism 3 3 where
  img := nonLatinRowPerm3Entry

/-- Pure morphic fixed point `l^omega(0)` of the non-Latin normalized row-permutation table `M`. -/
def nonLatinRowPerm3Word : Nat -> Fin 3 :=
  morphicWord nonLatinRowPerm3Morph (by omega) (Fin.mk 0 (by omega))

/-- Every letter `t : Fin 3` is prolongable for `nonLatinRowPerm3Morph`. -/
theorem nonLatinRowPerm3Morph_prolongable (t : Fin 3) :
    IsProlongableOn nonLatinRowPerm3Morph (by omega) t :=
  isNormalizedTable_of_checkNormalizedBool (by decide) t

/-- **Sharpness Control 3 (column bijectivity of the Latin square is strictly necessary):**
The normalized `3 x 3` row-permutation table `M = [[0,1,2],[1,0,2],[2,0,1]]` has bijective rows
and normalized first column `(0, 1, 2)` (so every letter is prolongable and `M^omega(0)` is a
genuine fixed point), fails ONLY column bijectivity (`M(0,2) = M(1,2) = 2`), and its fixed point
`M^omega(0)` contains the overlap `[2, 1, 0, 2, 1, 0, 2]` at `(start = 23, p = 3)`. -/
theorem sharpness_nonLatin_rowPerm3_overlap :
    IsNormalizedTable (by omega : 0 < 3) nonLatinRowPerm3Entry /\
    IsRowInjective nonLatinRowPerm3Entry /\
    Not (IsColInjective nonLatinRowPerm3Entry) /\
    Not (IsLatinTable nonLatinRowPerm3Entry) /\
    IsFixedPointOf nonLatinRowPerm3Entry nonLatinRowPerm3Word /\
    (factor nonLatinRowPerm3Word 23 7).map Fin.val = [2, 1, 0, 2, 1, 0, 2] /\
    HasOverlapAt nonLatinRowPerm3Word 23 3 /\
    Not (IsOverlapFree nonLatinRowPerm3Word) := by
  have hnorm : IsNormalizedTable (by omega : 0 < 3) nonLatinRowPerm3Entry :=
    isNormalizedTable_of_checkNormalizedBool (by decide)
  have hrow : IsRowInjective nonLatinRowPerm3Entry :=
    isRowInjective_of_checkRowInjBool (by decide)
  have hnoCol : Not (IsColInjective nonLatinRowPerm3Entry) := by
    intro hcol
    have heq : Fin.mk 0 (by omega : 0 < 3) = Fin.mk 1 (by omega : 1 < 3) :=
      hcol (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) rfl
    have hval := congrArg Fin.val heq
    simp only at hval
    omega
  have hnoLat : Not (IsLatinTable nonLatinRowPerm3Entry) :=
    fun h => hnoCol h.2
  have hprol0 : IsProlongableOn nonLatinRowPerm3Morph (by omega) (Fin.mk 0 (by omega)) :=
    nonLatinRowPerm3Morph_prolongable (Fin.mk 0 (by omega))
  have hfp : IsFixedPointOf nonLatinRowPerm3Entry nonLatinRowPerm3Word :=
    fun q r => morphicWord_step nonLatinRowPerm3Morph (by omega) (Fin.mk 0 (by omega)) hprol0 q r.val r.isLt
  have hval_eval : forall k : Nat, k < 30 ->
      nonLatinRowPerm3Word k =
        iterLetter nonLatinRowPerm3Morph (by omega) 4 (Fin.mk 0 (by omega)) k :=
    fun k hk => morphicWord_eq_iterLetter nonLatinRowPerm3Morph (by omega)
      (Fin.mk 0 (by omega)) hprol0 4 k (by omega)
  have hfac : (factor nonLatinRowPerm3Word 23 7).map Fin.val = [2, 1, 0, 2, 1, 0, 2] := by
    have hlist : (factor nonLatinRowPerm3Word 23 7).map Fin.val =
        (List.range 7).map (fun k =>
          (iterLetter nonLatinRowPerm3Morph (by omega) 4 (Fin.mk 0 (by omega)) (23 + k)).val) := by
      apply List.ext_getElem
      . simp [factor_length]
      . intro k h1 h2
        have hk : k < 7 := by simpa [factor_length] using h1
        rw [List.getElem_map, factor_getElem, List.getElem_map, List.getElem_range]
        exact congrArg Fin.val (hval_eval (23 + k) (by omega))
    rw [hlist]
    decide
  have hov : HasOverlapAt nonLatinRowPerm3Word 23 3 := by
    refine And.intro (by omega) ?_
    intro t ht
    rw [hval_eval (23 + t) (by omega), hval_eval (23 + 3 + t) (by omega)]
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | t + 4 => omega
  exact And.intro hnorm (And.intro hrow (And.intro hnoCol (And.intro hnoLat
    (And.intro hfp (And.intro hfac (And.intro hov
      (fun hf => hf (Exists.intro 23 (Exists.intro 3 hov)))))))))

end PNP.Tompkins07OverlapFreeTheorem
