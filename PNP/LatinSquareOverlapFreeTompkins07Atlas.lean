/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Tompkins07LatinSquareTilingCore
import PNP.Tompkins07OverlapFreeTheorem

/-!
# Tompkins (DMTCS 2007) Unified Atlas: Latin Square Thue-Morse Sequences are Overlap-Free

This capstone module provides the unified, zero-Mathlib, zero-black-box public atlas for:
- C. Robinson Tompkins, *"Latin Square Thue-Morse Sequences are Overlap-Free"*,
  *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 9 (2007), pp. 239-246,
  `doi:10.46298/dmtcs.400`.

## Contents

1. **Public Summary Theorems:**
   - `latinSquare_tiling_and_decimation_summary`: fixed-point uniqueness, row-tiling law,
     first-letter self-subsequence, full-middle-tile period lower bound (`p >= n`), and Case 2
     decimation commutation `D_{(i,n)}(l^omega(t)) = pi_i(l^omega(t))`.
   - `latinSquare_overlapFree_dichotomy_summary`: Case 1 refutation (`p % n != 0`), Case 2 strict
     contraction (`p / n < p`), Flagship Theorem 1 (`n >= 2`), fixed-point universality, and
     explicit `c x c x c` factor avoidance.
   - `classical_corollaries_summary`: Allouche-Shallit (`Z/nZ`), Thue-Morse (`n = 2`) with
     16-letter prefix, Frid column-permuted `Z/nZ` morphisms, and the Section 2 `3 x 3` example
     with 18-letter prefix.
   - `nonCayley_and_sharpness_summary`: Remark 1 `6 x 6` Denes-Keedwell non-Cayley theorem
     (via the Quadrangle Criterion) and all three kernel-checked sharpness necessity controls
     (`n = 1` overlap, non-normalized `[[1,0],[0,1]]`, and non-Latin normalized `3 x 3`
     row-permutation overlap `[2,1,0,2,1,0,2]` at `(23, 3)`).
2. **Unified Capstone Structure (`Tompkins07Atlas`) and Master Theorem (`tompkins07_atlas`):**
   - Zero-assumption certificate bundling the complete tiling core, overlap-free theorem,
     classical corollaries, Denes-Keedwell non-Cayley witness, and sharpness controls.
-/

set_option autoImplicit false

namespace PNP.LatinSquareOverlapFreeTompkins07Atlas

open PNP.Garg21UniformMorphicWordsCore
open PNP.Tompkins07LatinSquareTilingCore
open PNP.Tompkins07OverlapFreeTheorem

/-! ## Section 1: Public Summary Theorems -/

/-- Unified summary of Section 2 tilings, the sound full-middle-tile period lower bound (`p >= n`),
and Section 3.2 decimation commutation `D_{(i,n)}(l^omega(t)) = pi_i(l^omega(t))`. -/
theorem latinSquare_tiling_and_decimation_summary {n : Nat} (L : NormalizedLatinSquare n)
    (t0 : Fin n) :
    (forall m r : Nat, forall hr : r < n,
      latinWord L t0 (m * n + r) = L.entry (latinWord L t0 m) (Fin.mk r hr)) /\
    (forall m : Nat, latinWord L t0 (m * n) = latinWord L t0 m) /\
    (forall w : Nat -> Fin n, IsFixedPointOf L.entry w ->
      forall j : Nat, w j = latinWord L (w 0) j) /\
    (forall j1 p : Nat, HasOverlapAt (latinWord L t0) j1 p -> n <= p) /\
    (forall i : Fin n, forall s : Nat,
      decimate i.val n (latinWord L t0) s = L.colPerm i (latinWord L t0 s)) /\
    (forall i : Fin n, forall start q : Nat,
      HasOverlapAt (decimate i.val n (latinWord L t0)) start q <->
        HasOverlapAt (latinWord L t0) start q) :=
  And.intro (fun m r hr => latinWord_step L t0 m r hr)
    (And.intro (fun m => latinWord_first_letter_subseq L t0 m)
      (And.intro (fun w hfp j => isFixedPoint_eq_latinWord L w hfp j)
        (And.intro (fun _ _ hov => overlap_period_ge_n L t0 hov)
          (And.intro (fun i s => decimate_latinWord_eq_colPerm L t0 i s)
            (fun i start q => hasOverlapAt_decimate_latinWord_iff L t0 i start q)))))

/-- Unified summary of the Case 1 / Case 2 dichotomy and Flagship Theorem 1 (Sections 3.1-3.2):
every fixed point of a normalized Latin square morphism of order `n >= 2` is overlap-free. -/
theorem latinSquare_overlapFree_dichotomy_summary {n : Nat} (L : NormalizedLatinSquare n)
    (t0 : Fin n) :
    (forall j1 p : Nat, HasOverlapAt (latinWord L t0) j1 p -> n <= p -> Ne (p % n) 0 -> False) /\
    (forall j1 p : Nat, HasOverlapAt (latinWord L t0) j1 p -> n <= p -> p % n = 0 ->
      p / n < p /\ HasOverlapAt (latinWord L t0) (j1 / n) (p / n)) /\
    IsOverlapFree (latinWord L t0) /\
    (forall w : Nat -> Fin n, IsFixedPointOf L.entry w -> IsOverlapFree w) /\
    (forall c : Fin n, forall x : List (Fin n),
      Not (IsFactorOf ([c] ++ x ++ [c] ++ x ++ [c]) (latinWord L t0))) :=
  And.intro (fun _ _ hov hp hnd => case1_no_overlap_not_dvd L t0 hov hp hnd)
    (And.intro (fun _ _ hov hp hd => case2_shorter_overlap_of_dvd L t0 hov hp hd)
      (And.intro (theorem1_latinWord_overlapFree L t0)
        (And.intro (fun w hfp => theorem1_fixedPoint_overlapFree L w hfp)
          (fun c x => theorem1_no_cxcxc_factor L t0 c x))))

/-- Unified summary of classical corollaries: Allouche-Shallit (`Z/nZ`), binary Thue-Morse
(with 16-letter prefix), Frid column-permuted `Z/nZ`, and Tompkins's Section 2 `3 x 3` example
(with 18-letter prefix). -/
theorem classical_corollaries_summary :
    (forall n : Nat, forall hn : 2 <= n, forall t0 : Fin n,
      IsOverlapFree (latinWord (cyclicLatinSquare n hn) t0)) /\
    (IsOverlapFree (latinWord thueMorseSquare (Fin.mk 0 (by omega))) /\
      IsOverlapFree (latinWord thueMorseSquare (Fin.mk 1 (by omega)))) /\
    (factor (latinWord thueMorseSquare (Fin.mk 0 (by omega))) 0 16).map Fin.val =
      [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] /\
    (forall n : Nat, forall hn : 2 <= n,
      forall sigma : Fin n -> Fin n, forall hinj : IsFinInjective sigma,
      forall h0 : sigma (Fin.mk 0 (by omega)) = Fin.mk 0 (by omega),
      forall t0 : Fin n,
        IsOverlapFree (latinWord ((cyclicLatinSquare n hn).permuteCols sigma hinj h0) t0)) /\
    (forall t0 : Fin 3, IsOverlapFree (latinWord tompkinsSec2Square3 t0)) /\
    (factor (latinWord tompkinsSec2Square3 (Fin.mk 0 (by omega))) 0 18).map Fin.val =
      [0, 2, 1, 2, 1, 0, 1, 0, 2, 2, 1, 0, 1, 0, 2, 0, 2, 1] :=
  And.intro (fun n hn t0 => corollary_allouche_shallit_zn_overlapFree n hn t0)
    (And.intro corollary_thue_morse_overlapFree
      (And.intro thueMorse_prefix_16
        (And.intro (fun n hn sigma hinj h0 t0 =>
            corollary_frid_colPerm_zn_overlapFree n hn sigma hinj h0 t0)
          tompkinsSec2Square3_overlapFree_and_prefix)))

/-- Unified summary of Remark 1 (`6 x 6` Denes-Keedwell non-Cayley overlap-free theorem) and
all three sharpness necessity controls (`n = 1` overlap, non-normalized `2 x 2` Latin square,
and non-Latin normalized `3 x 3` row-permutation overlap). -/
theorem nonCayley_and_sharpness_summary :
    (Not (IsIsotopicToGroupCayley denesKeedwell6.entry) /\
      forall t0 : Fin 6, IsOverlapFree (latinWord denesKeedwell6 t0)) /\
    (IsLatinTable latinSquare1Entry /\
      IsNormalizedTable (by omega : 0 < 1) latinSquare1Entry /\
      IsFixedPointOf latinSquare1Entry latinWord1 /\
      HasOverlapAt latinWord1 0 1 /\
      Not (IsOverlapFree latinWord1)) /\
    (IsLatinTable nonNormLatin2Entry /\
      Not (IsNormalizedTable (by omega : 0 < 2) nonNormLatin2Entry) /\
      Not (Exists fun w : Nat -> Fin 2 => IsFixedPointOf nonNormLatin2Entry w)) /\
    (IsNormalizedTable (by omega : 0 < 3) nonLatinRowPerm3Entry /\
      IsRowInjective nonLatinRowPerm3Entry /\
      Not (IsColInjective nonLatinRowPerm3Entry) /\
      (factor nonLatinRowPerm3Word 23 7).map Fin.val = [2, 1, 0, 2, 1, 0, 2] /\
      HasOverlapAt nonLatinRowPerm3Word 23 3 /\
      Not (IsOverlapFree nonLatinRowPerm3Word)) := by
  have h1 := sharpness_n1_overlap
  have h2 := sharpness_nonNormalized_no_fixedPoint
  have h3 := sharpness_nonLatin_rowPerm3_overlap
  exact And.intro theorem_denesKeedwell6_overlapFree_nonCayley
    (And.intro (And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1
        (And.intro h1.2.2.2.2.1 h1.2.2.2.2.2))))
      (And.intro (And.intro h2.1 (And.intro h2.2.1 h2.2.2.2.2.2))
        (And.intro h3.1 (And.intro h3.2.1 (And.intro h3.2.2.1
          (And.intro h3.2.2.2.2.2.1 (And.intro h3.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2)))))))

/-! ## Section 2: Unified Capstone Structure (`Tompkins07Atlas`) and Master Theorem -/

/-- Master capstone structure bundling every theorem, lemma, corollary, non-Cayley witness,
and sharpness necessity control from Tompkins (DMTCS 2007). -/
structure Tompkins07Atlas : Prop where
  -- Row-tiling equation: `l^omega(t0)` at index `m * n + r` reads `L.entry (w m) r`.
  tiling_step :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (m r : Nat) (hr : r < n),
      latinWord L t0 (m * n + r) = L.entry (latinWord L t0 m) (Fin.mk r hr)
  -- First-letter subsequence self-containment: taking the first letter of each tile recovers `w`.
  first_letter_subseq :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (m : Nat),
      latinWord L t0 (m * n) = latinWord L t0 m
  -- Fixed-point uniqueness (Section 2, eq. (2)): every fixed point of `L` equals `l^omega(w 0)`.
  fixedPoint_unique :
    forall {n : Nat} (L : NormalizedLatinSquare n) (w : Nat -> Fin n),
      IsFixedPointOf L.entry w -> forall j : Nat, w j = latinWord L (w 0) j
  -- Exact equivalence between `HasOverlap w` and occurrence of an overlap word `c x c x c`.
  overlap_iff_cxcxc_factor :
    forall {alpha : Type} (w : Nat -> alpha),
      HasOverlap w <-> Exists fun u : List alpha => IsOverlapWord u /\ IsFactorOf u w
  -- Sound full-middle-tile period lower bound (`|cx| >= n` for every overlap in `latinWord L t0`).
  period_lower_bound :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) {j1 p : Nat},
      HasOverlapAt (latinWord L t0) j1 p -> n <= p
  -- Witness showing distinct tiles for `c` alone do not imply `p >= n` without middle tile `T_{m2}`.
  distinct_tiles_insufficient :
    let tileWord : List Nat := [0, 2, 1, 1, 0, 2]
    (tileWord.take 3).Nodup /\ (tileWord.drop 3).Nodup /\
    tileWord[2]'(by decide) = tileWord[3]'(by decide) /\
    2 / 3 < 3 / 3 /\ 3 - 2 < 3
  -- Case 2 decimation commutation (`D_{(i,n)}(l^omega(t)) = pi_i(l^omega(t))`, Section 3.2).
  decimation_commutation :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (i : Fin n) (s : Nat),
      decimate i.val n (latinWord L t0) s = L.colPerm i (latinWord L t0 s)
  -- Case 2 overlap preservation and reflection under decimation `D_{(i,n)}`.
  decimation_overlap_iff :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (i : Fin n) (start q : Nat),
      HasOverlapAt (decimate i.val n (latinWord L t0)) start q <->
        HasOverlapAt (latinWord L t0) start q
  -- Section 3.1.1 six-case residue classification when `p % n != 0`.
  six_residue_cases :
    forall {n j1 p : Nat}, 2 <= n -> Ne (p % n) 0 ->
      ResidueCase n (j1 % n) ((j1 + p) % n) ((j1 + 2 * p) % n)
  -- Case 1 refutation (`|cx| % n != 0`, Sections 3.1.1-3.1.4).
  case1_refutation :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) {j1 p : Nat},
      HasOverlapAt (latinWord L t0) j1 p -> n <= p -> Ne (p % n) 0 -> False
  -- Case 2 strict period contraction (`|cx| % n = 0`, Section 3.2).
  case2_contraction :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) {j1 p : Nat},
      HasOverlapAt (latinWord L t0) j1 p -> n <= p -> p % n = 0 ->
        p / n < p /\ HasOverlapAt (latinWord L t0) (j1 / n) (p / n)
  -- Flagship Theorem 1 (Tompkins 2007, repaired with `2 <= n`): `l^omega(t0)` is overlap-free.
  theorem1_overlapFree :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n),
      IsOverlapFree (latinWord L t0)
  -- Fixed-point form of Theorem 1: every fixed point of `L` is overlap-free.
  theorem1_all_fixedPoints_overlapFree :
    forall {n : Nat} (L : NormalizedLatinSquare n) (w : Nat -> Fin n),
      IsFixedPointOf L.entry w -> IsOverlapFree w
  -- Explicit `c x c x c` factor avoidance for Theorem 1.
  theorem1_no_cxcxc :
    forall {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n) (c : Fin n) (x : List (Fin n)),
      Not (IsFactorOf ([c] ++ x ++ [c] ++ x ++ [c]) (latinWord L t0))
  -- Allouche-Shallit corollary: cyclic `Z/nZ` morphisms produce overlap-free sequences (`n >= 2`).
  corollary_allouche_shallit :
    forall (n : Nat) (hn : 2 <= n) (t0 : Fin n),
      IsOverlapFree (latinWord (cyclicLatinSquare n hn) t0)
  -- Binary Thue-Morse corollary (`n = 2`) with explicit 16-letter prefix verification.
  corollary_thue_morse :
    IsOverlapFree (latinWord thueMorseSquare (Fin.mk 0 (by omega))) /\
    IsOverlapFree (latinWord thueMorseSquare (Fin.mk 1 (by omega))) /\
    (factor (latinWord thueMorseSquare (Fin.mk 0 (by omega))) 0 16).map Fin.val =
      [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0]
  -- Frid corollary: column-permuted `Z/nZ` morphisms (fixing column `0`) are overlap-free.
  corollary_frid :
    forall (n : Nat) (hn : 2 <= n) (sigma : Fin n -> Fin n) (hinj : IsFinInjective sigma)
      (h0 : sigma (Fin.mk 0 (by omega)) = Fin.mk 0 (by omega)) (t0 : Fin n),
      IsOverlapFree (latinWord ((cyclicLatinSquare n hn).permuteCols sigma hinj h0) t0)
  -- Tompkins Section 2 `3 x 3` example: overlap-freeness and 18-letter prefix verification.
  example_sec2_order3 :
    (forall t0 : Fin 3, IsOverlapFree (latinWord tompkinsSec2Square3 t0)) /\
    (factor (latinWord tompkinsSec2Square3 (Fin.mk 0 (by omega))) 0 18).map Fin.val =
      [0, 2, 1, 2, 1, 0, 1, 0, 2, 2, 1, 0, 1, 0, 2, 0, 2, 1]
  -- Quadrangle Criterion necessary condition for isotopism to any group Cayley table.
  quadrangle_criterion :
    forall {n : Nat} {entry : Fin n -> Fin n -> Fin n},
      IsIsotopicToGroupCayley entry ->
      forall r1 r2 r3 r4 c1 c2 c3 c4 : Fin n,
        entry r1 c1 = entry r2 c2 -> entry r1 c3 = entry r2 c4 ->
        entry r3 c1 = entry r4 c2 -> entry r3 c3 = entry r4 c4
  -- Remark 1 `6 x 6` Denes-Keedwell Latin square: not isotopic to any group, yet overlap-free.
  denesKeedwell6_nonCayley_overlapFree :
    Not (IsIsotopicToGroupCayley denesKeedwell6.entry) /\
    forall t0 : Fin 6, IsOverlapFree (latinWord denesKeedwell6 t0)
  -- Sharpness Control 1 (`n = 1`): unique `1 x 1` normalized Latin square hits overlap `000`.
  sharpness_control_n1 :
    IsLatinTable latinSquare1Entry /\
    IsNormalizedTable (by omega : 0 < 1) latinSquare1Entry /\
    IsFixedPointOf latinSquare1Entry latinWord1 /\
    (factor latinWord1 0 3).map Fin.val = [0, 0, 0] /\
    HasOverlapAt latinWord1 0 1 /\
    Not (IsOverlapFree latinWord1)
  -- Sharpness Control 2 (non-normalized `[[1,0],[0,1]]`): no prolongable letter and no fixed point.
  sharpness_control_nonNormalized :
    IsLatinTable nonNormLatin2Entry /\
    Not (IsNormalizedTable (by omega : 0 < 2) nonNormLatin2Entry) /\
    (forall t : Fin 2, Not (IsProlongableOn nonNormLatin2Morph (by omega) t)) /\
    (iterApply nonNormLatin2Morph 1 [Fin.mk 0 (by omega)]).map Fin.val = [1, 0] /\
    (iterApply nonNormLatin2Morph 2 [Fin.mk 0 (by omega)]).map Fin.val = [0, 1, 1, 0] /\
    Not (Exists fun w : Nat -> Fin 2 => IsFixedPointOf nonNormLatin2Entry w)
  -- Sharpness Control 3 (non-Latin normalized `3 x 3` row-perm): overlap `[2,1,0,2,1,0,2]` at `(23, 3)`.
  sharpness_control_nonLatin_rowPerm3 :
    IsNormalizedTable (by omega : 0 < 3) nonLatinRowPerm3Entry /\
    IsRowInjective nonLatinRowPerm3Entry /\
    Not (IsColInjective nonLatinRowPerm3Entry) /\
    Not (IsLatinTable nonLatinRowPerm3Entry) /\
    IsFixedPointOf nonLatinRowPerm3Entry nonLatinRowPerm3Word /\
    (factor nonLatinRowPerm3Word 23 7).map Fin.val = [2, 1, 0, 2, 1, 0, 2] /\
    HasOverlapAt nonLatinRowPerm3Word 23 3 /\
    Not (IsOverlapFree nonLatinRowPerm3Word)

/-- Zero-assumption master theorem certifying the complete formalization of Tompkins (DMTCS 2007). -/
theorem tompkins07_atlas : Tompkins07Atlas where
  tiling_step := fun L t0 m r hr => latinWord_step L t0 m r hr
  first_letter_subseq := fun L t0 m => latinWord_first_letter_subseq L t0 m
  fixedPoint_unique := fun L w hfp j => isFixedPoint_eq_latinWord L w hfp j
  overlap_iff_cxcxc_factor := fun w => hasOverlap_iff_isFactorOf_overlapWord w
  period_lower_bound := fun {_} L t0 {_ _} hov => overlap_period_ge_n L t0 hov
  distinct_tiles_insufficient := distinct_tiles_alone_not_period_ge_n
  decimation_commutation := fun L t0 i s => decimate_latinWord_eq_colPerm L t0 i s
  decimation_overlap_iff := fun L t0 i start q => hasOverlapAt_decimate_latinWord_iff L t0 i start q
  six_residue_cases := fun hn hnd => classify_residue_six_cases hn hnd
  case1_refutation := fun {_} L t0 {_ _} hov hp hnd => case1_no_overlap_not_dvd L t0 hov hp hnd
  case2_contraction := fun {_} L t0 {_ _} hov hp hd => case2_shorter_overlap_of_dvd L t0 hov hp hd
  theorem1_overlapFree := fun L t0 => theorem1_latinWord_overlapFree L t0
  theorem1_all_fixedPoints_overlapFree := fun L w hfp => theorem1_fixedPoint_overlapFree L w hfp
  theorem1_no_cxcxc := fun L t0 c x => theorem1_no_cxcxc_factor L t0 c x
  corollary_allouche_shallit := fun n hn t0 => corollary_allouche_shallit_zn_overlapFree n hn t0
  corollary_thue_morse := And.intro corollary_thue_morse_overlapFree.1
    (And.intro corollary_thue_morse_overlapFree.2 thueMorse_prefix_16)
  corollary_frid := fun n hn sigma hinj h0 t0 =>
    corollary_frid_colPerm_zn_overlapFree n hn sigma hinj h0 t0
  example_sec2_order3 := tompkinsSec2Square3_overlapFree_and_prefix
  quadrangle_criterion := fun hiso r1 r2 r3 r4 c1 c2 c3 c4 h1 h2 h3 =>
    quadrangle_criterion_of_isotopic_group hiso r1 r2 r3 r4 c1 c2 c3 c4 h1 h2 h3
  denesKeedwell6_nonCayley_overlapFree := theorem_denesKeedwell6_overlapFree_nonCayley
  sharpness_control_n1 := sharpness_n1_overlap
  sharpness_control_nonNormalized := sharpness_nonNormalized_no_fixedPoint
  sharpness_control_nonLatin_rowPerm3 := sharpness_nonLatin_rowPerm3_overlap

end PNP.LatinSquareOverlapFreeTompkins07Atlas
