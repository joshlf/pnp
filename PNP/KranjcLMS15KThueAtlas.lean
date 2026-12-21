/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KranjcLMS15TernarySquareFreeCore
import PNP.KranjcLMS15KThueConstructionCore
import PNP.KranjcLMS15CyclicTwoThueTheorem

/-!
# Total Thue Colorings, Section 5 Remarks, and Unified Atlas (Kranjc et al. 2015)

This module completes the self-contained, zero-Mathlib, zero-black-box formalization of:
- Jaka Kranjc, Borut Luzar, Martina Mockovciakova, and Roman Sotak,
  *"On a generalization of Thue sequences"*,
  *The Electronic Journal of Combinatorics*, Vol. 22(2) (2015), Paper P2.33,
  `doi:10.37236/4817`.

## Main Components

1. **Section 4: Weak and Strong Total Thue Colorings of Paths `P_m` (Section 1):**
   - `TotalColoringPath`, forward and backward simple-path vertex/edge/alternating sequences,
     `IsWeakTotalThuePath`, `IsStrongTotalThuePath`, and exact equivalence
     `isStrongTotalThuePath_iff_twoThue` between strong total Thue colorings of `P_m` (`m >= 1`)
     and linear `2`-Thue colorings of the `(2 * m - 1)`-term alternating sequence.
   - Exact strong total Thue chromatic numbers for all paths (`path_totalThue_exact`):
     `pi_tau(P_1) = 1`, `pi_tau(P_2) = 3`, `pi_tau(P_3) = 3`, and `pi_tau(P_m) = 4` for all
     `m >= 4`, plus separation of weak vs. strong total Thue chromatic numbers on `P_2`.
2. **Section 4: Total Thue Colorings of Cycles `C_n`, NC5, and Repaired Corollary 15 (Section 2):**
   - `TotalColoringCycle`, clockwise and counterclockwise simple paths of length `0 <= r < n`,
     `IsWeakTotalThueCycle`, `IsStrongTotalThueCycle`, sufficiency of cyclic `2`-Thue sequences of
     length `2 * n` (`isStrongTotalThueCycle_of_cyclic2Thue`), and linear `2`-Thue extraction on
     maximal simple paths (`cyclePathAltCW_isKThueFin_two`).
   - Inline zero-black-box lower bound `pi_tau(C_n) >= 4` for `n >= 4` (replacing the external
     citation to Proposition 14 of Schreyer and Skrabulakova 2015 via `twoThue_threeSym_len_le_five`)
     and upper bound `pi_tau(C_n) <= 4` via `theorem13_cyclic2Thue`.
   - **Negative Control NC5 (`nc5_cor15_C3_three_total_thue`):** refutes the unguarded claim in
     Corollary 15 by exhibiting a strong total Thue `3`-coloring of `C_3` (`pi_tau(C_3) = 3 != 4`),
     while confirming that no `3`-symbol cyclic `2`-Thue sequence of length `6` exists.
   - **Repaired Corollary 15 (`corollary15_repaired`):** `pi_tau(C_3) = 3` and `pi_tau(C_n) = 4`
     for every `n >= 4`.
3. **Section 5: Discussion Remarks, Cyclic `2kn` Construction, Weak `k`-Thue, and `K`-Colorings (Section 3):**
   - Tightness of the `(2k + 1)`-symbol lower bound for cyclic `k`-Thue sequences of length
     `2k + 1` (`section5_cyclic_twoKPlusOne_exact`), combining `cyclicKThue_twoKPlusOne_min_symbols`
     with the identity witness.
   - General `2kn`-length cyclic `k`-Thue construction on `2k` symbols (`k >= 3`) from any cyclic
     ternary Thue sequence of length `n >= 1` (`section5_cyclic_2kn_of_cyclicThue`), instantiated
     with an explicit length-`6` cyclic ternary Thue witness (`section5_cyclic_12k_exists`).
   - Weak `k`-Thue sequences (`IsWeakKThueInf`, `IsWeakKThueFin`), equivalence with `2`-Thue at
     `k = 2`, strict separation at `k = 3`, equivalence with `K`-nonrepetitive colorings for
     `K = {1, k}`, and bi-infinite extension proving `pi(K) <= 2 * k` on `Int` for every `k >= 2`
     and every difference set `K` bounded above by `k` (`section5_piK_upper_bound_int`).
4. **Unified Errata/Guards Ledger and Master Capstone Atlas (Section 4):**
   - `KranjcLMS15ErrataAndGuards`, `kranjcLMS15_errata_and_guards`, `KranjcLMS15Atlas`, and
     `kranjcLMS15_atlas` bundling Section 1, Theorem 3, Lemma 7, Lemma 8, Repaired Lemma 9,
     Properties 1 and 2, Theorem 10, Repaired Theorem 13, Repaired Corollary 15, Section 5, and
     all five negative controls `NC1..NC5`.
-/

set_option autoImplicit false

namespace PNP.KranjcLMS15KThueAtlas

open PNP.KranjcLMS15TernarySquareFreeCore
open PNP.KranjcLMS15KThueConstructionCore
open PNP.KranjcLMS15CyclicTwoThueTheorem

/-! ## Section 1: Weak and Strong Total Thue Colorings of Paths P_m -/

/-- A total coloring of the `m`-vertex path `P_m` assigning colors in `C` to the `m` vertices
`0, ..., m - 1` and the `m - 1` edges `e_i = {i, i + 1}`. -/
structure TotalColoringPath (m : Nat) (C : Type) where
  -- Vertex coloring `vCol : Fin m -> C` on the `m` vertices of `P_m`.
  vCol : Fin m -> C
  -- Edge coloring `eCol : Fin (m - 1) -> C`, where edge `i` connects vertices `i` and `i + 1`.
  eCol : Fin (m - 1) -> C

/-- Vertex color sequence along the forward simple subpath of `P_m` from vertex `a` to `a + r`. -/
def pathSubVertFW {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) : Fin (r + 1) -> C :=
  fun t => col.vCol (Fin.mk (a + t.val) (by have := t.isLt; omega))

/-- Edge color sequence along the forward simple subpath of `P_m` from vertex `a` to `a + r`. -/
def pathSubEdgeFW {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) : Fin r -> C :=
  fun t => col.eCol (Fin.mk (a + t.val) (by have := t.isLt; omega))

/-- Alternating vertex-edge color sequence `(v_a, e_a, ..., e_{a+r-1}, v_{a+r})` along the forward
simple subpath of `P_m` from vertex `a` to `a + r`. -/
def pathSubAltFW {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) : Fin (2 * r + 1) -> C :=
  fun p =>
    if h : p.val % 2 = 0 then
      col.vCol (Fin.mk (a + p.val / 2) (by have := p.isLt; omega))
    else
      col.eCol (Fin.mk (a + p.val / 2) (by have := p.isLt; omega))

/-- Vertex color sequence along the backward simple subpath of `P_m` from vertex `a + r` to `a`. -/
def pathSubVertBW {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) : Fin (r + 1) -> C :=
  fun t => col.vCol (Fin.mk (a + r - t.val) (by have := t.isLt; omega))

/-- Edge color sequence along the backward simple subpath of `P_m` from vertex `a + r` to `a`. -/
def pathSubEdgeBW {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) : Fin r -> C :=
  fun t => col.eCol (Fin.mk (a + r - 1 - t.val) (by have := t.isLt; omega))

/-- Alternating vertex-edge color sequence along the backward simple subpath of `P_m` from vertex
`a + r` to `a`. -/
def pathSubAltBW {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) : Fin (2 * r + 1) -> C :=
  fun p =>
    if h : p.val % 2 = 0 then
      col.vCol (Fin.mk (a + r - p.val / 2) (by have := p.isLt; omega))
    else
      col.eCol (Fin.mk (a + r - 1 - p.val / 2) (by have := p.isLt; omega))

/-- Backward subpath vertex sequence equals the reversal of the forward vertex sequence. -/
theorem pathSubVertBW_eq_reverse {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) :
    pathSubVertBW col a r hr = reverseFin (pathSubVertFW col a r hr) := by
  funext t
  simp only [pathSubVertBW, pathSubVertFW, reverseFin]
  have ht := t.isLt
  exact congrArg col.vCol (Fin.ext (by dsimp only; omega))

/-- Backward subpath edge sequence equals the reversal of the forward edge sequence. -/
theorem pathSubEdgeBW_eq_reverse {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) :
    pathSubEdgeBW col a r hr = reverseFin (pathSubEdgeFW col a r hr) := by
  funext t
  simp only [pathSubEdgeBW, pathSubEdgeFW, reverseFin]
  have ht := t.isLt
  exact congrArg col.eCol (Fin.ext (by dsimp only; omega))

/-- Backward subpath alternating sequence equals the reversal of the forward alternating sequence. -/
theorem pathSubAltBW_eq_reverse {m : Nat} {C : Type} (col : TotalColoringPath m C)
    (a r : Nat) (hr : a + r < m) :
    pathSubAltBW col a r hr = reverseFin (pathSubAltFW col a r hr) := by
  funext p
  simp only [pathSubAltBW, pathSubAltFW, reverseFin]
  have hp := p.isLt
  by_cases hev : p.val % 2 = 0
  . have hev2 : (2 * r + 1 - 1 - p.val) % 2 = 0 := by omega
    simp only [hev, hev2, dite_true]
    exact congrArg col.vCol (Fin.ext (by dsimp only; omega))
  . have hev2 : Not ((2 * r + 1 - 1 - p.val) % 2 = 0) := by omega
    simp only [hev, hev2, dite_false]
    exact congrArg col.eCol (Fin.ext (by dsimp only; omega))

/-- A total coloring of `P_m` is weak total Thue if the alternating vertex-edge color sequence of
every simple path in `P_m` (both forward and backward) is nonrepetitive. -/
def IsWeakTotalThuePath {m : Nat} {C : Type} (col : TotalColoringPath m C) : Prop :=
  forall a r (hr : a + r < m),
    IsThueFin (pathSubAltFW col a r hr) /\ IsThueFin (pathSubAltBW col a r hr)

/-- A total coloring of `P_m` is (strong) total Thue if it is weak total Thue and the induced
vertex-color and edge-color sequences of every simple path in `P_m` are also nonrepetitive. -/
def IsStrongTotalThuePath {m : Nat} {C : Type} (col : TotalColoringPath m C) : Prop :=
  IsWeakTotalThuePath col /\
  forall a r (hr : a + r < m),
    IsThueFin (pathSubVertFW col a r hr) /\ IsThueFin (pathSubVertBW col a r hr) /\
    IsThueFin (pathSubEdgeFW col a r hr) /\ IsThueFin (pathSubEdgeBW col a r hr)

/-- Every strong total Thue coloring of `P_m` is a weak total Thue coloring. -/
theorem isWeakTotalThuePath_of_strong {m : Nat} {C : Type} {col : TotalColoringPath m C}
    (h : IsStrongTotalThuePath col) : IsWeakTotalThuePath col :=
  h.1

/-- The `(2 * m - 1)`-term alternating sequence `(v_0, e_0, v_1, ..., e_{m-2}, v_{m-1})` of a
total coloring of `P_m`. -/
def pathInterleave {m : Nat} {C : Type} (col : TotalColoringPath m C) :
    Fin (2 * m - 1) -> C :=
  fun p =>
    if h : p.val % 2 = 0 then
      col.vCol (Fin.mk (p.val / 2) (by have := p.isLt; omega))
    else
      col.eCol (Fin.mk (p.val / 2) (by have := p.isLt; omega))

/-- Construct a total coloring of `P_m` from a `(2 * m - 1)`-term sequence `w`. -/
def pathColoringOfSeq {m : Nat} {C : Type} (w : Fin (2 * m - 1) -> C) :
    TotalColoringPath m C :=
  { vCol := fun i => w (Fin.mk (2 * i.val) (by have := i.isLt; omega))
    eCol := fun i => w (Fin.mk (2 * i.val + 1) (by have := i.isLt; omega)) }

/-- Interleaving `pathColoringOfSeq w` recovers `w` identically. -/
theorem pathInterleave_pathColoringOfSeq {m : Nat} {C : Type} (w : Fin (2 * m - 1) -> C) :
    pathInterleave (pathColoringOfSeq w) = w := by
  funext p
  have hp := p.isLt
  simp only [pathInterleave, pathColoringOfSeq]
  by_cases hev : p.val % 2 = 0
  . simp only [hev, dite_true]
    exact congrArg w (Fin.ext (by dsimp only; omega))
  . simp only [hev, dite_false]
    exact congrArg w (Fin.ext (by dsimp only; omega))

/-- Helper: any contiguous slice of a finite `k`-Thue sequence is `k`-Thue. -/
theorem isKThueFin_slice {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (hw : IsKThueFin k w) {s len : Nat} (hsl : s + len <= n) :
    IsKThueFin k (fun p : Fin len => w (Fin.mk (s + p.val) (by have := p.isLt; omega))) := by
  intro j hj1 hjk hrep
  apply hw j hj1 hjk
  cases hrep with
  | intro i h1 =>
    cases h1 with
    | intro t ht =>
      refine Exists.intro (s + i) (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
      intro u hu h1' h2'
      have hle1 : u * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
      have hle2 : (t + u) * j <= (2 * t - 1) * j := Nat.mul_le_mul_right j (by omega)
      have heq := ht.2.2 u hu (by omega) (by omega)
      dsimp only at heq
      rw [show Fin.mk (s + i + u * j) h1' = Fin.mk (s + (i + u * j)) (by omega) from
          Fin.ext (by dsimp only; omega),
          show Fin.mk (s + i + (t + u) * j) h2' = Fin.mk (s + (i + (t + u) * j)) (by omega) from
          Fin.ext (by dsimp only; omega)]
      exact heq

/-- Helper: a linear `2`-Thue word of odd length `2 * r + 1` has Thue alternating sequence,
Thue even-indexed subsequence (length `r + 1`), and Thue odd-indexed subsequence (length `r`). -/
theorem isKThueFin_two_odd_parts {C : Type} {r : Nat} {w : Fin (2 * r + 1) -> C}
    (hw : IsKThueFin 2 w) :
    IsThueFin w /\
    IsThueFin (fun t : Fin (r + 1) => w (Fin.mk (2 * t.val) (by have := t.isLt; omega))) /\
    IsThueFin (fun t : Fin r => w (Fin.mk (2 * t.val + 1) (by have := t.isLt; omega))) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact (isKThueFin_one_iff w).mp (fun j hj1 hj2 => hw j hj1 (by omega))
  . intro hrep
    cases hrep with
    | intro i h1 =>
      cases h1 with
      | intro t ht =>
        apply hw 2 (by omega) (by omega)
        refine Exists.intro (2 * i) (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
        intro u hu h1' h2'
        have heq := ht.2.2 u hu (by omega) (by omega)
        dsimp only at heq
        rw [show Fin.mk (2 * i + u * 2) h1' = Fin.mk (2 * (i + u)) (by omega) from
            Fin.ext (by dsimp only; omega),
            show Fin.mk (2 * i + (t + u) * 2) h2' = Fin.mk (2 * (i + t + u)) (by omega) from
            Fin.ext (by dsimp only; omega)]
        exact heq
  . intro hrep
    cases hrep with
    | intro i h1 =>
      cases h1 with
      | intro t ht =>
        apply hw 2 (by omega) (by omega)
        refine Exists.intro (2 * i + 1) (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
        intro u hu h1' h2'
        have heq := ht.2.2 u hu (by omega) (by omega)
        dsimp only at heq
        rw [show Fin.mk (2 * i + 1 + u * 2) h1' = Fin.mk (2 * (i + u) + 1) (by omega) from
            Fin.ext (by dsimp only; omega),
            show Fin.mk (2 * i + 1 + (t + u) * 2) h2' = Fin.mk (2 * (i + t + u) + 1) (by omega) from
            Fin.ext (by dsimp only; omega)]
        exact heq

/-- Helper: conversely, a word `w : Fin (2 * r + 1) -> C` whose alternating sequence, even
subsequence, and odd subsequence are all Thue is linear `2`-Thue (`IsKThueFin 2 w`). -/
theorem isKThueFin_two_of_odd_parts {C : Type} {r : Nat} {w : Fin (2 * r + 1) -> C}
    (halt : IsThueFin w)
    (heven : IsThueFin (fun t : Fin (r + 1) => w (Fin.mk (2 * t.val) (by have := t.isLt; omega))))
    (hodd : IsThueFin (fun t : Fin r => w (Fin.mk (2 * t.val + 1) (by have := t.isLt; omega)))) :
    IsKThueFin 2 w := by
  intro j hj1 hj2
  rcases (show j = 1 \/ j = 2 by omega) with rfl | rfl
  . exact (isKThueFin_one_iff w).mpr halt 1 (Nat.le_refl 1) (Nat.le_refl 1)
  . intro hrep
    cases hrep with
    | intro i h1 =>
      cases h1 with
      | intro t ht =>
        by_cases hev : i % 2 = 0
        . apply heven
          refine Exists.intro (i / 2) (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
          intro u hu h1' h2'
          have heq := ht.2.2 u hu (by omega) (by omega)
          dsimp only
          rw [show Fin.mk (2 * (i / 2 + u)) (by omega) = Fin.mk (i + u * 2) (by omega) from
              Fin.ext (by dsimp only; omega),
              show Fin.mk (2 * (i / 2 + t + u)) (by omega) = Fin.mk (i + (t + u) * 2) (by omega) from
              Fin.ext (by dsimp only; omega)]
          exact heq
        . apply hodd
          refine Exists.intro (i / 2) (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
          intro u hu h1' h2'
          have heq := ht.2.2 u hu (by omega) (by omega)
          dsimp only
          rw [show Fin.mk (2 * (i / 2 + u) + 1) (by omega) = Fin.mk (i + u * 2) (by omega) from
              Fin.ext (by dsimp only; omega),
              show Fin.mk (2 * (i / 2 + t + u) + 1) (by omega) = Fin.mk (i + (t + u) * 2) (by omega) from
              Fin.ext (by dsimp only; omega)]
          exact heq

/-- **Exact characterization for paths (`m >= 1`):** a total coloring of `P_m` is strong total Thue
if and only if its `(2 * m - 1)`-term interleaved sequence `pathInterleave col` is linear
`2`-Thue. -/
theorem isStrongTotalThuePath_iff_twoThue {m : Nat} (hm : 1 <= m) {C : Type}
    (col : TotalColoringPath m C) :
    IsStrongTotalThuePath col <-> IsKThueFin 2 (pathInterleave col) := by
  constructor
  . intro hstrong
    have hfull : 0 + (m - 1) < m := by omega
    have hfw_alt : IsThueFin (pathSubAltFW col 0 (m - 1) hfull) := (hstrong.1 0 (m - 1) hfull).1
    have hfw_vert : IsThueFin (pathSubVertFW col 0 (m - 1) hfull) := (hstrong.2 0 (m - 1) hfull).1
    have hfw_edge : IsThueFin (pathSubEdgeFW col 0 (m - 1) hfull) := (hstrong.2 0 (m - 1) hfull).2.2.1
    have hlen : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    have htwo : IsKThueFin 2 (pathSubAltFW col 0 (m - 1) hfull) := by
      apply isKThueFin_two_of_odd_parts hfw_alt
      . have heq : (fun t : Fin (m - 1 + 1) =>
            pathSubAltFW col 0 (m - 1) hfull (Fin.mk (2 * t.val) (by have := t.isLt; omega))) =
            pathSubVertFW col 0 (m - 1) hfull := by
          funext t
          have ht := t.isLt
          simp only [pathSubAltFW, pathSubVertFW, Nat.mul_mod_right, dite_true]
          exact congrArg col.vCol (Fin.ext (by dsimp only; omega))
        rw [heq]; exact hfw_vert
      . have heq : (fun t : Fin (m - 1) =>
            pathSubAltFW col 0 (m - 1) hfull (Fin.mk (2 * t.val + 1) (by have := t.isLt; omega))) =
            pathSubEdgeFW col 0 (m - 1) hfull := by
          funext t
          have ht := t.isLt
          have hodd : Not ((2 * t.val + 1) % 2 = 0) := by omega
          simp only [pathSubAltFW, pathSubEdgeFW, hodd, dite_false]
          exact congrArg col.eCol (Fin.ext (by dsimp only; omega))
        rw [heq]; exact hfw_edge
    intro j hj1 hj2 hrep
    apply htwo j hj1 hj2
    cases hrep with
    | intro i h1 =>
      cases h1 with
      | intro t ht =>
        refine Exists.intro i (Exists.intro t (And.intro ht.1 (And.intro (by omega) ?_)))
        intro u hu h1' h2'
        have heq := ht.2.2 u hu (by omega) (by omega)
        have hagree : forall p (hp1 : p < 2 * (m - 1) + 1) (hp2 : p < 2 * m - 1),
            pathSubAltFW col 0 (m - 1) hfull (Fin.mk p hp1) =
              pathInterleave col (Fin.mk p hp2) := by
          intro p hp1 hp2
          simp only [pathSubAltFW, pathInterleave, Nat.zero_add]
        rw [hagree _ h1' (by omega), hagree _ h2' (by omega)]
        exact heq
  . intro htwo
    have hsub : forall a r (hr : a + r < m), IsKThueFin 2 (pathSubAltFW col a r hr) := by
      intro a r hr
      have hsl := isKThueFin_slice htwo (s := 2 * a) (len := 2 * r + 1) (by omega)
      have heq : (fun p : Fin (2 * r + 1) =>
          pathInterleave col (Fin.mk (2 * a + p.val) (by have := p.isLt; omega))) =
          pathSubAltFW col a r hr := by
        funext p
        have hp := p.isLt
        simp only [pathInterleave, pathSubAltFW]
        by_cases hev : p.val % 2 = 0
        . have hev2 : (2 * a + p.val) % 2 = 0 := by omega
          simp only [hev, hev2, dite_true]
          exact congrArg col.vCol (Fin.ext (by dsimp only; omega))
        . have hev2 : Not ((2 * a + p.val) % 2 = 0) := by omega
          simp only [hev, hev2, dite_false]
          exact congrArg col.eCol (Fin.ext (by dsimp only; omega))
      rw [<- heq]; exact hsl
    constructor
    . intro a r hr
      have hparts := isKThueFin_two_odd_parts (hsub a r hr)
      refine And.intro hparts.1 ?_
      rw [pathSubAltBW_eq_reverse]
      exact isThueFin_reverse hparts.1
    . intro a r hr
      have hparts := isKThueFin_two_odd_parts (hsub a r hr)
      have hveq : (fun t : Fin (r + 1) =>
          pathSubAltFW col a r hr (Fin.mk (2 * t.val) (by have := t.isLt; omega))) =
          pathSubVertFW col a r hr := by
        funext t
        have ht := t.isLt
        simp only [pathSubAltFW, pathSubVertFW, Nat.mul_mod_right, dite_true]
        exact congrArg col.vCol (Fin.ext (by dsimp only; omega))
      have heeq : (fun t : Fin r =>
          pathSubAltFW col a r hr (Fin.mk (2 * t.val + 1) (by have := t.isLt; omega))) =
          pathSubEdgeFW col a r hr := by
        funext t
        have ht := t.isLt
        have hodd : Not ((2 * t.val + 1) % 2 = 0) := by omega
        simp only [pathSubAltFW, pathSubEdgeFW, hodd, dite_false]
        exact congrArg col.eCol (Fin.ext (by dsimp only; omega))
      have hv : IsThueFin (pathSubVertFW col a r hr) := by rw [<- hveq]; exact hparts.2.1
      have he : IsThueFin (pathSubEdgeFW col a r hr) := by rw [<- heeq]; exact hparts.2.2
      refine And.intro hv (And.intro ?_ (And.intro he ?_))
      . rw [pathSubVertBW_eq_reverse]; exact isThueFin_reverse hv
      . rw [pathSubEdgeBW_eq_reverse]; exact isThueFin_reverse he

/-- `k` is the (strong) total Thue chromatic number `pi_tau(P_m)` of the `m`-vertex path `P_m`. -/
def IsTotalThueChromaticNumberPath (m k : Nat) : Prop :=
  (Exists fun col : TotalColoringPath m (Fin k) => IsStrongTotalThuePath col) /\
  (forall c, c < k -> Not (Exists fun col : TotalColoringPath m (Fin c) => IsStrongTotalThuePath col))

/-- The strong total Thue chromatic number of `P_m` is unique. -/
theorem isTotalThueChromaticNumberPath_unique {m k1 k2 : Nat}
    (h1 : IsTotalThueChromaticNumberPath m k1) (h2 : IsTotalThueChromaticNumberPath m k2) :
    k1 = k2 := by
  cases Nat.lt_or_ge k1 k2 with
  | inl hlt => exact False.elim (h2.2 k1 hlt h1.1)
  | inr hge =>
    cases Nat.lt_or_ge k2 k1 with
    | inl hlt => exact False.elim (h1.2 k2 hlt h2.1)
    | inr hge2 => omega

/-- Exact strong total Thue chromatic number of `P_1`: `pi_tau(P_1) = 1`. -/
theorem path_totalThue_one : IsTotalThueChromaticNumberPath 1 1 := by
  constructor
  . refine Exists.intro (pathColoringOfSeq (fun _ : Fin 1 => Fin.mk 0 (by omega))) ?_
    rw [isStrongTotalThuePath_iff_twoThue (by omega), pathInterleave_pathColoringOfSeq]
    intro j hj1 hj2 hrep
    cases hrep with
    | intro i h1 =>
      cases h1 with
      | intro t ht =>
        have hmul : 1 * 1 <= (2 * t - 1) * j := Nat.mul_le_mul (by omega) hj1
        omega
  . intro c hc hex
    cases hex with
    | intro col _ =>
      have h0 := (col.vCol (Fin.mk 0 (by omega))).isLt
      omega

/-- Helper: any linear `2`-Thue sequence of length at least `3` requires at least `3` symbols. -/
theorem twoThue_len_ge_three_min_symbols {n c : Nat} (hn : 3 <= n) (hc : c < 3)
    (w : Fin n -> Fin c) (hw : IsKThueFin 2 w) : False := by
  have h01 := kThue_distinct_within_k hw (p := Fin.mk 0 (by omega)) (q := Fin.mk 1 (by omega))
    (by dsimp only; omega) (by dsimp only; omega)
  have h02 := kThue_distinct_within_k hw (p := Fin.mk 0 (by omega)) (q := Fin.mk 2 (by omega))
    (by dsimp only; omega) (by dsimp only; omega)
  have h12 := kThue_distinct_within_k hw (p := Fin.mk 1 (by omega)) (q := Fin.mk 2 (by omega))
    (by dsimp only; omega) (by dsimp only; omega)
  have h0 := (w (Fin.mk 0 (by omega))).isLt
  have h1 := (w (Fin.mk 1 (by omega))).isLt
  have h2 := (w (Fin.mk 2 (by omega))).isLt
  have hv01 : Not ((w (Fin.mk 0 (by omega))).val = (w (Fin.mk 1 (by omega))).val) :=
    fun h => h01 (Fin.ext h)
  have hv02 : Not ((w (Fin.mk 0 (by omega))).val = (w (Fin.mk 2 (by omega))).val) :=
    fun h => h02 (Fin.ext h)
  have hv12 : Not ((w (Fin.mk 1 (by omega))).val = (w (Fin.mk 2 (by omega))).val) :=
    fun h => h12 (Fin.ext h)
  omega

/-- Helper: any linear `2`-Thue sequence of length at least `6` requires at least `4` symbols. -/
theorem twoThue_len_ge_six_min_symbols {n c : Nat} (hn : 6 <= n) (hc : c < 4)
    (w : Fin n -> Fin c) (hw : IsKThueFin 2 w) : False := by
  let emb : Fin c -> Fin 3 := fun x => Fin.mk x.val (by have := x.isLt; omega)
  have hemb : forall x y : Fin c, emb x = emb y -> x = y :=
    fun _ _ h => Fin.ext (by simpa [emb] using Fin.val_eq_of_eq h)
  have hw3 : IsKThueFin 2 (fun i => emb (w i)) := isKThueFin_comp_inj hemb hw
  have hle := twoThue_threeSym_len_le_five (fun i => emb (w i)) hw3
  omega

/-- Exact strong total Thue chromatic number of `P_2`: `pi_tau(P_2) = 3`. -/
theorem path_totalThue_two : IsTotalThueChromaticNumberPath 2 3 := by
  constructor
  . let w : Fin 3 -> Fin 3 := fun i => i
    refine Exists.intro (pathColoringOfSeq w) ?_
    rw [isStrongTotalThuePath_iff_twoThue (by omega), pathInterleave_pathColoringOfSeq]
    exact (isKThueFinBool_eq_true_iff 2 w).mp (by decide)
  . intro c hc hex
    cases hex with
    | intro col hstrong =>
      have htwo := (isStrongTotalThuePath_iff_twoThue (by omega) col).mp hstrong
      exact twoThue_len_ge_three_min_symbols (by omega) hc (pathInterleave col) htwo

/-- Exact strong total Thue chromatic number of `P_3`: `pi_tau(P_3) = 3`. -/
theorem path_totalThue_three : IsTotalThueChromaticNumberPath 3 3 := by
  constructor
  . let w : Fin 5 -> Fin 3 := listToFin [Fin.mk 0 (by omega), Fin.mk 1 (by omega),
      Fin.mk 2 (by omega), Fin.mk 0 (by omega), Fin.mk 1 (by omega)]
    refine Exists.intro (pathColoringOfSeq w) ?_
    rw [isStrongTotalThuePath_iff_twoThue (by omega), pathInterleave_pathColoringOfSeq]
    exact (isKThueFinBool_eq_true_iff 2 w).mp (by decide)
  . intro c hc hex
    cases hex with
    | intro col hstrong =>
      have htwo := (isStrongTotalThuePath_iff_twoThue (by omega) col).mp hstrong
      exact twoThue_len_ge_three_min_symbols (by omega) hc (pathInterleave col) htwo

/-- Exact strong total Thue chromatic number of `P_m` for every `m >= 4`: `pi_tau(P_m) = 4`
(Section 4, proved inline from Theorem 10 and `twoThue_threeSym_len_le_five`). -/
theorem path_totalThue_ge_four {m : Nat} (hm : 4 <= m) : IsTotalThueChromaticNumberPath m 4 := by
  constructor
  . have hinf : IsKThueInf 2 (fun p => sym4ToFin (tau2 p)) :=
      isKThueInf_comp_inj sym4ToFin_inj theorem10_tau2_twoThue
    let w : Fin (2 * m - 1) -> Fin 4 := fun i => sym4ToFin (tau2 i.val)
    refine Exists.intro (pathColoringOfSeq w) ?_
    rw [isStrongTotalThuePath_iff_twoThue (by omega), pathInterleave_pathColoringOfSeq]
    exact isKThueFin_prefix_of_inf hinf (2 * m - 1)
  . intro c hc hex
    cases hex with
    | intro col hstrong =>
      have htwo := (isStrongTotalThuePath_iff_twoThue (by omega) col).mp hstrong
      exact twoThue_len_ge_six_min_symbols (by omega) hc (pathInterleave col) htwo

/-- Complete classification of the strong total Thue chromatic number `pi_tau(P_m)` for all
`m >= 1`. -/
theorem path_totalThue_exact :
    IsTotalThueChromaticNumberPath 1 1 /\
    IsTotalThueChromaticNumberPath 2 3 /\
    IsTotalThueChromaticNumberPath 3 3 /\
    (forall m, 4 <= m -> IsTotalThueChromaticNumberPath m 4) :=
  And.intro path_totalThue_one
    (And.intro path_totalThue_two
      (And.intro path_totalThue_three (fun _ hm => path_totalThue_ge_four hm)))

/-- Separation between weak and strong total Thue chromatic numbers on `P_2`: `P_2` admits a
`2`-color weak total Thue coloring `(0, 1, 0)`, whereas no `2`-color strong total Thue coloring
of `P_2` exists (`pi_{tau_w}(P_2) <= 2 < 3 = pi_tau(P_2)`). -/
theorem weak_strictly_weaker_than_strong_P2 :
    (Exists fun col : TotalColoringPath 2 (Fin 2) => IsWeakTotalThuePath col) /\
    Not (Exists fun col : TotalColoringPath 2 (Fin 2) => IsStrongTotalThuePath col) := by
  refine And.intro ?_ (path_totalThue_two.2 2 (by omega))
  let w : Fin 3 -> Fin 2 := listToFin [Fin.mk 0 (by omega), Fin.mk 1 (by omega), Fin.mk 0 (by omega)]
  refine Exists.intro (pathColoringOfSeq w) ?_
  have hw_thue : IsThueFin w :=
    (isKThueFin_one_iff w).mp ((isKThueFinBool_eq_true_iff 1 w).mp (by decide))
  intro a r hr
  have hfw : IsThueFin (pathSubAltFW (pathColoringOfSeq w) a r hr) := by
    have hsl := isKThueFin_slice ((isKThueFin_one_iff w).mpr hw_thue)
      (s := 2 * a) (len := 2 * r + 1) (by omega)
    have heq : (fun p : Fin (2 * r + 1) =>
        w (Fin.mk (2 * a + p.val) (by have := p.isLt; omega))) =
        pathSubAltFW (pathColoringOfSeq w) a r hr := by
      funext p
      have hp := p.isLt
      simp only [pathSubAltFW, pathColoringOfSeq]
      by_cases hev : p.val % 2 = 0
      . simp only [hev, dite_true]; exact congrArg w (Fin.ext (by dsimp only; omega))
      . simp only [hev, dite_false]; exact congrArg w (Fin.ext (by dsimp only; omega))
    rw [<- heq]
    exact (isKThueFin_one_iff _).mp hsl
  refine And.intro hfw ?_
  rw [pathSubAltBW_eq_reverse]
  exact isThueFin_reverse hfw

/-! ## Section 2: Total Thue Colorings of Cycles C_n, NC5, and Repaired Corollary 15 -/

/-- A total coloring of the `n`-vertex cycle `C_n` assigning colors in `C` to the `n` vertices
`0, ..., n - 1` and the `n` edges `e_i = {i, (i + 1) % n}`. -/
structure TotalColoringCycle (n : Nat) (C : Type) where
  -- Vertex coloring `vCol : Fin n -> C` on the `n` vertices of `C_n`.
  vCol : Fin n -> C
  -- Edge coloring `eCol : Fin n -> C`, where edge `i` joins vertex `i` and vertex `(i + 1) % n`.
  eCol : Fin n -> C

/-- Vertex color sequence along the clockwise simple path in `C_n` starting at vertex `s` of `r`
edges (`r < n`, visiting `r + 1` distinct vertices). -/
def cyclePathVertCW {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) : Fin (r + 1) -> C :=
  fun t => col.vCol (Fin.mk ((s + t.val) % n) (Nat.mod_lt _ (by omega)))

/-- Edge color sequence along the clockwise simple path in `C_n` starting at vertex `s` of `r`
edges (`r < n`). -/
def cyclePathEdgeCW {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) : Fin r -> C :=
  fun t => col.eCol (Fin.mk ((s + t.val) % n) (Nat.mod_lt _ (by omega)))

/-- Alternating vertex-edge color sequence along the clockwise simple path in `C_n` starting at
vertex `s` of `r` edges (`r < n`). -/
def cyclePathAltCW {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) : Fin (2 * r + 1) -> C :=
  fun p =>
    if p.val % 2 = 0 then
      col.vCol (Fin.mk ((s + p.val / 2) % n) (Nat.mod_lt _ (by omega)))
    else
      col.eCol (Fin.mk ((s + p.val / 2) % n) (Nat.mod_lt _ (by omega)))

/-- Vertex color sequence along the counterclockwise simple path in `C_n` starting at vertex `s`
of `r` edges (`r < n`). -/
def cyclePathVertCCW {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) : Fin (r + 1) -> C :=
  fun t => col.vCol (Fin.mk ((s + n - t.val) % n) (Nat.mod_lt _ (by omega)))

/-- Edge color sequence along the counterclockwise simple path in `C_n` starting at vertex `s` of
`r` edges (`r < n`), where step `t` traverses edge `(s + n - 1 - t) % n`. -/
def cyclePathEdgeCCW {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) : Fin r -> C :=
  fun t => col.eCol (Fin.mk ((s + n - 1 - t.val) % n) (Nat.mod_lt _ (by omega)))

/-- Alternating vertex-edge color sequence along the counterclockwise simple path in `C_n` starting
at vertex `s` of `r` edges (`r < n`). -/
def cyclePathAltCCW {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) : Fin (2 * r + 1) -> C :=
  fun p =>
    if p.val % 2 = 0 then
      col.vCol (Fin.mk ((s + n - p.val / 2) % n) (Nat.mod_lt _ (by omega)))
    else
      col.eCol (Fin.mk ((s + n - 1 - p.val / 2) % n) (Nat.mod_lt _ (by omega)))

/-- Every counterclockwise cycle simple-path vertex sequence is the reversal of a clockwise simple
path vertex sequence starting at `(s + n - r) % n`. -/
theorem cyclePathVertCCW_eq_reverse {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) :
    cyclePathVertCCW col s r hr = reverseFin (cyclePathVertCW col ((s + n - r) % n) r hr) := by
  funext t
  have ht := t.isLt
  simp only [cyclePathVertCCW, cyclePathVertCW, reverseFin]
  apply congrArg col.vCol
  apply Fin.ext
  dsimp only
  rw [mod_step_add]
  exact congrArg (fun x => x % n) (by omega)

/-- Every counterclockwise cycle simple-path edge sequence is the reversal of a clockwise simple
path edge sequence starting at `(s + n - r) % n`. -/
theorem cyclePathEdgeCCW_eq_reverse {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) :
    cyclePathEdgeCCW col s r hr = reverseFin (cyclePathEdgeCW col ((s + n - r) % n) r hr) := by
  funext t
  have ht := t.isLt
  simp only [cyclePathEdgeCCW, cyclePathEdgeCW, reverseFin]
  apply congrArg col.eCol
  apply Fin.ext
  dsimp only
  rw [mod_step_add]
  exact congrArg (fun x => x % n) (by omega)

/-- Every counterclockwise cycle simple-path alternating sequence is the reversal of a clockwise
simple-path alternating sequence starting at `(s + n - r) % n`. -/
theorem cyclePathAltCCW_eq_reverse {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) :
    cyclePathAltCCW col s r hr = reverseFin (cyclePathAltCW col ((s + n - r) % n) r hr) := by
  funext p
  have hp := p.isLt
  simp only [cyclePathAltCCW, cyclePathAltCW, reverseFin]
  by_cases hev : p.val % 2 = 0
  . have hev2 : (2 * r + 1 - 1 - p.val) % 2 = 0 := by omega
    simp only [hev, hev2, ite_true]
    apply congrArg col.vCol; apply Fin.ext; dsimp only
    rw [mod_step_add]
    exact congrArg (fun x => x % n) (by omega)
  . have hev2 : Not ((2 * r + 1 - 1 - p.val) % 2 = 0) := by omega
    simp only [hev, hev2, ite_false]
    apply congrArg col.eCol; apply Fin.ext; dsimp only
    rw [mod_step_add]
    exact congrArg (fun x => x % n) (by omega)

/-- A total coloring of `C_n` is weak total Thue if the alternating vertex-edge color sequence of
every simple path in `C_n` (clockwise or counterclockwise, `0 <= r < n`) is nonrepetitive. -/
def IsWeakTotalThueCycle {n : Nat} {C : Type} (col : TotalColoringCycle n C) : Prop :=
  forall s r, s < n -> forall (hr : r < n),
    IsThueFin (cyclePathAltCW col s r hr) /\ IsThueFin (cyclePathAltCCW col s r hr)

/-- A total coloring of `C_n` is (strong) total Thue if it is weak total Thue and the induced
vertex-color and edge-color sequences of every simple path in `C_n` are also nonrepetitive. -/
def IsStrongTotalThueCycle {n : Nat} {C : Type} (col : TotalColoringCycle n C) : Prop :=
  IsWeakTotalThueCycle col /\
  forall s r, s < n -> forall (hr : r < n),
    IsThueFin (cyclePathVertCW col s r hr) /\ IsThueFin (cyclePathVertCCW col s r hr) /\
    IsThueFin (cyclePathEdgeCW col s r hr) /\ IsThueFin (cyclePathEdgeCCW col s r hr)

/-- Every strong total Thue coloring of `C_n` is a weak total Thue coloring. -/
theorem isWeakTotalThueCycle_of_strong {n : Nat} {C : Type} {col : TotalColoringCycle n C}
    (h : IsStrongTotalThueCycle col) : IsWeakTotalThueCycle col :=
  h.1

/-- The `2 * n`-term cyclic alternating sequence `(v_0, e_0, v_1, e_1, ..., v_{n-1}, e_{n-1})`
associated to a total coloring of `C_n`. -/
def cycleInterleave {n : Nat} {C : Type} (col : TotalColoringCycle n C) :
    Fin (2 * n) -> C :=
  fun p =>
    if p.val % 2 = 0 then
      col.vCol (Fin.mk (p.val / 2) (by have := p.isLt; omega))
    else
      col.eCol (Fin.mk (p.val / 2) (by have := p.isLt; omega))

/-- Construct a total coloring of `C_n` from a `2 * n`-term sequence `w`. -/
def cycleColoringOfSeq {n : Nat} {C : Type} (w : Fin (2 * n) -> C) :
    TotalColoringCycle n C :=
  { vCol := fun i => w (Fin.mk (2 * i.val) (by have := i.isLt; omega))
    eCol := fun i => w (Fin.mk (2 * i.val + 1) (by have := i.isLt; omega)) }

/-- Interleaving `cycleColoringOfSeq w` recovers `w` identically. -/
theorem cycleInterleave_cycleColoringOfSeq {n : Nat} {C : Type} (w : Fin (2 * n) -> C) :
    cycleInterleave (cycleColoringOfSeq w) = w := by
  funext p
  have hp := p.isLt
  simp only [cycleInterleave, cycleColoringOfSeq]
  by_cases hev : p.val % 2 = 0
  . simp only [hev, ite_true]; exact congrArg w (Fin.ext (by dsimp only; omega))
  . simp only [hev, ite_false]; exact congrArg w (Fin.ext (by dsimp only; omega))

/-- Modular arithmetic helper: `(2 * a) % (2 * n) = 2 * (a % n)`. -/
theorem two_mul_mod_two_mul (a n : Nat) : (2 * a) % (2 * n) = 2 * (a % n) := by
  exact Nat.mul_mod_mul_left 2 a n

/-- Modular arithmetic helper: for `0 < n`, `(2 * a + 1) % (2 * n) = 2 * (a % n) + 1`. -/
theorem two_mul_add_one_mod_two_mul {a n : Nat} (hn : 0 < n) :
    (2 * a + 1) % (2 * n) = 2 * (a % n) + 1 := by
  have hdiv := Nat.div_add_mod a n
  have hlt : 2 * (a % n) + 1 < 2 * n := by have := Nat.mod_lt a hn; omega
  have heq : 2 * a + 1 = (2 * n) * (a / n) + (2 * (a % n) + 1) := by
    have h1 : 2 * (n * (a / n) + a % n) = 2 * a := congrArg (fun x => 2 * x) hdiv
    rw [Nat.mul_add, <- Nat.mul_assoc] at h1
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- A clockwise simple path's alternating sequence is a prefix of the cyclic rotation
`rotateFin (2 * s) (cycleInterleave col)`. -/
theorem cyclePathAltCW_eq_rotate_prefix {n : Nat} {C : Type} (col : TotalColoringCycle n C)
    (s r : Nat) (hr : r < n) (p : Fin (2 * r + 1)) :
    cyclePathAltCW col s r hr p =
      rotateFin (2 * s) (cycleInterleave col) (Fin.mk p.val (by have := p.isLt; omega)) := by
  have hp := p.isLt
  have hn : 0 < n := by omega
  simp only [cyclePathAltCW, rotateFin, cycleInterleave]
  by_cases hev : p.val % 2 = 0
  . have hsum : 2 * s + p.val = 2 * (s + p.val / 2) := by omega
    have hmod : (2 * s + p.val) % (2 * n) = 2 * ((s + p.val / 2) % n) := by
      rw [hsum, two_mul_mod_two_mul]
    have hev2 : ((2 * s + p.val) % (2 * n)) % 2 = 0 := by rw [hmod]; omega
    simp only [hev, hev2, ite_true]
    exact congrArg col.vCol (Fin.ext (by dsimp only; rw [hmod]; omega))
  . have hsum : 2 * s + p.val = 2 * (s + p.val / 2) + 1 := by omega
    have hmod : (2 * s + p.val) % (2 * n) = 2 * ((s + p.val / 2) % n) + 1 := by
      rw [hsum, two_mul_add_one_mod_two_mul hn]
    have hev2 : Not (((2 * s + p.val) % (2 * n)) % 2 = 0) := by rw [hmod]; omega
    simp only [hev, hev2, ite_false]
    exact congrArg col.eCol (Fin.ext (by dsimp only; rw [hmod]; omega))

/-- **Cycle characterization (CW-only reduction):** a total coloring of `C_n` is strong total Thue
if every clockwise simple path's alternating sequence is linear `2`-Thue. -/
theorem isStrongTotalThueCycle_of_cw_twoThue {n : Nat} {C : Type} {col : TotalColoringCycle n C}
    (hcw : forall s r, s < n -> forall (hr : r < n), IsKThueFin 2 (cyclePathAltCW col s r hr)) :
    IsStrongTotalThueCycle col := by
  have hcw_parts : forall s r, s < n -> forall (hr : r < n),
      IsThueFin (cyclePathAltCW col s r hr) /\
      IsThueFin (cyclePathVertCW col s r hr) /\
      IsThueFin (cyclePathEdgeCW col s r hr) := by
    intro s r hs hr
    have hparts := isKThueFin_two_odd_parts (hcw s r hs hr)
    have hveq : (fun t : Fin (r + 1) =>
        cyclePathAltCW col s r hr (Fin.mk (2 * t.val) (by have := t.isLt; omega))) =
        cyclePathVertCW col s r hr := by
      funext t
      simp only [cyclePathAltCW, cyclePathVertCW, Nat.mul_mod_right, ite_true]
      exact congrArg col.vCol (Fin.ext (by simp))
    have heeq : (fun t : Fin r =>
        cyclePathAltCW col s r hr (Fin.mk (2 * t.val + 1) (by have := t.isLt; omega))) =
        cyclePathEdgeCW col s r hr := by
      funext t
      have hodd : Not ((2 * t.val + 1) % 2 = 0) := by omega
      simp only [cyclePathAltCW, cyclePathEdgeCW, hodd, ite_false]
      exact congrArg col.eCol (Fin.ext (by simp [show (2 * t.val + 1) / 2 = t.val by omega]))
    refine And.intro hparts.1 (And.intro ?_ ?_)
    . rw [<- hveq]; exact hparts.2.1
    . rw [<- heeq]; exact hparts.2.2
  constructor
  . intro s r hs hr
    have hp1 := hcw_parts s r hs hr
    have hp2 := hcw_parts ((s + n - r) % n) r (Nat.mod_lt _ (by omega)) hr
    refine And.intro hp1.1 ?_
    rw [cyclePathAltCCW_eq_reverse]
    exact isThueFin_reverse hp2.1
  . intro s r hs hr
    have hp1 := hcw_parts s r hs hr
    have hp2 := hcw_parts ((s + n - r) % n) r (Nat.mod_lt _ (by omega)) hr
    refine And.intro hp1.2.1 (And.intro ?_ (And.intro hp1.2.2 ?_))
    . rw [cyclePathVertCCW_eq_reverse]; exact isThueFin_reverse hp2.2.1
    . rw [cyclePathEdgeCCW_eq_reverse]; exact isThueFin_reverse hp2.2.2

/-- **Sufficiency of cyclic `2`-Thue sequences for cycles:** if `cycleInterleave col` is cyclic
`2`-Thue of length `2 * n`, then `col` is a strong total Thue coloring of `C_n`. -/
theorem isStrongTotalThueCycle_of_cyclic2Thue {n : Nat} {C : Type} {col : TotalColoringCycle n C}
    (hcyc : IsCyclicKThueFin 2 (cycleInterleave col)) :
    IsStrongTotalThueCycle col := by
  apply isStrongTotalThueCycle_of_cw_twoThue
  intro s r hs hr
  have hlin : IsKThueFin 2 (rotateFin (2 * s) (cycleInterleave col)) :=
    isCyclicKThueFin_implies_linear (isCyclicKThueFin_rotate (2 * s) hcyc)
  have hsl := isKThueFin_slice hlin (s := 0) (len := 2 * r + 1) (by omega)
  have heq : (fun p : Fin (2 * r + 1) =>
      rotateFin (2 * s) (cycleInterleave col) (Fin.mk (0 + p.val) (by have := p.isLt; omega))) =
      cyclePathAltCW col s r hr := by
    funext p
    rw [cyclePathAltCW_eq_rotate_prefix]
    exact congrArg (rotateFin (2 * s) (cycleInterleave col)) (Fin.ext (by dsimp only; omega))
  rw [<- heq]; exact hsl

/-- **Simple-path `2`-Thue extraction on cycles:** in any strong total Thue coloring of `C_n`,
every clockwise simple path's alternating sequence is linear `2`-Thue. -/
theorem cyclePathAltCW_isKThueFin_two {n : Nat} {C : Type} {col : TotalColoringCycle n C}
    (hstrong : IsStrongTotalThueCycle col) {s r : Nat} (hs : s < n) (hr : r < n) :
    IsKThueFin 2 (cyclePathAltCW col s r hr) := by
  apply isKThueFin_two_of_odd_parts (hstrong.1 s r hs hr).1
  . have heq : (fun t : Fin (r + 1) =>
        cyclePathAltCW col s r hr (Fin.mk (2 * t.val) (by have := t.isLt; omega))) =
        cyclePathVertCW col s r hr := by
      funext t
      simp only [cyclePathAltCW, cyclePathVertCW, Nat.mul_mod_right, ite_true]
      exact congrArg col.vCol (Fin.ext (by simp))
    rw [heq]; exact (hstrong.2 s r hs hr).1
  . have heq : (fun t : Fin r =>
        cyclePathAltCW col s r hr (Fin.mk (2 * t.val + 1) (by have := t.isLt; omega))) =
        cyclePathEdgeCW col s r hr := by
      funext t
      have hodd : Not ((2 * t.val + 1) % 2 = 0) := by omega
      simp only [cyclePathAltCW, cyclePathEdgeCW, hodd, ite_false]
      exact congrArg col.eCol (Fin.ext (by simp [show (2 * t.val + 1) / 2 = t.val by omega]))
    rw [heq]; exact (hstrong.2 s r hs hr).2.2.1

/-- `k` is the (strong) total Thue chromatic number `pi_tau(C_n)` of the `n`-vertex cycle `C_n`. -/
def IsTotalThueChromaticNumberCycle (n k : Nat) : Prop :=
  (Exists fun col : TotalColoringCycle n (Fin k) => IsStrongTotalThueCycle col) /\
  (forall c, c < k -> Not (Exists fun col : TotalColoringCycle n (Fin c) => IsStrongTotalThueCycle col))

/-- The strong total Thue chromatic number of `C_n` is unique. -/
theorem isTotalThueChromaticNumberCycle_unique {n k1 k2 : Nat}
    (h1 : IsTotalThueChromaticNumberCycle n k1) (h2 : IsTotalThueChromaticNumberCycle n k2) :
    k1 = k2 := by
  cases Nat.lt_or_ge k1 k2 with
  | inl hlt => exact False.elim (h2.2 k1 hlt h1.1)
  | inr hge =>
    cases Nat.lt_or_ge k2 k1 with
    | inl hlt => exact False.elim (h1.2 k2 hlt h2.1)
    | inr hge2 => omega

/-- Lower bound `pi_tau(C_n) >= 3` for every `n >= 2`. -/
theorem cycle_totalThue_lb_three {n c : Nat} (hn : 2 <= n) (hc : c < 3) :
    Not (Exists fun col : TotalColoringCycle n (Fin c) => IsStrongTotalThueCycle col) := by
  intro hex
  cases hex with
  | intro col hstrong =>
    have htwo := cyclePathAltCW_isKThueFin_two hstrong (s := 0) (r := 1) (by omega) (by omega)
    exact twoThue_len_ge_three_min_symbols (by omega) hc _ htwo

/-- Inline zero-black-box lower bound `pi_tau(C_n) >= 4` for every `n >= 4` (replacing the
external Proposition 14 citation via `twoThue_threeSym_len_le_five` on a length-`7` simple path). -/
theorem cycle_totalThue_lb_four {n c : Nat} (hn : 4 <= n) (hc : c < 4) :
    Not (Exists fun col : TotalColoringCycle n (Fin c) => IsStrongTotalThueCycle col) := by
  intro hex
  cases hex with
  | intro col hstrong =>
    have htwo := cyclePathAltCW_isKThueFin_two hstrong (s := 0) (r := 3) (by omega) (by omega)
    exact twoThue_len_ge_six_min_symbols (by omega) hc _ htwo

/-- Upper bound `pi_tau(C_n) <= 4` for every `n >= 4`, via Repaired Theorem 13 at even length
`2 * n >= 8`. -/
theorem cycle_totalThue_ub_four {n : Nat} (hn : 4 <= n) :
    Exists fun col : TotalColoringCycle n (Fin 4) => IsStrongTotalThueCycle col := by
  have hex := theorem13_cyclic2Thue (l := 2 * n) (by omega) (by omega) (by omega) (by omega)
  cases hex with
  | intro w hw =>
    refine Exists.intro (cycleColoringOfSeq w) ?_
    apply isStrongTotalThueCycle_of_cyclic2Thue
    rw [cycleInterleave_cycleColoringOfSeq]
    exact hw

/-- Exact strong total Thue chromatic number of `C_n` for every `n >= 4`: `pi_tau(C_n) = 4`. -/
theorem cycle_totalThue_ge_four {n : Nat} (hn : 4 <= n) :
    IsTotalThueChromaticNumberCycle n 4 :=
  And.intro (cycle_totalThue_ub_four hn) (fun _ hc => cycle_totalThue_lb_four hn hc)

/-- Explicit `3`-color strong total Thue coloring of `C_3` with `vCol = (0, 2, 1)` and
`eCol = (1, 0, 2)`, whose cyclic alternating sequence is `[0, 1, 2, 0, 1, 2]`. -/
def c3TotalColoring : TotalColoringCycle 3 (Fin 3) :=
  { vCol := listToFin [Fin.mk 0 (by omega), Fin.mk 2 (by omega), Fin.mk 1 (by omega)]
    eCol := listToFin [Fin.mk 1 (by omega), Fin.mk 0 (by omega), Fin.mk 2 (by omega)] }

/-- `c3TotalColoring` is a strong total Thue `3`-coloring of `C_3`. -/
theorem c3TotalColoring_strong : IsStrongTotalThueCycle c3TotalColoring := by
  have hmax : forall s (hs : s < 3),
      IsKThueFin 2 (cyclePathAltCW c3TotalColoring s 2 (by omega)) := by
    intro s hs
    have hcase : s = 0 \/ s = 1 \/ s = 2 := by omega
    rcases hcase with rfl | rfl | rfl
    . exact (isKThueFinBool_eq_true_iff 2 _).mp (by decide)
    . exact (isKThueFinBool_eq_true_iff 2 _).mp (by decide)
    . exact (isKThueFinBool_eq_true_iff 2 _).mp (by decide)
  apply isStrongTotalThueCycle_of_cw_twoThue
  intro s r hs hr
  have hsl := isKThueFin_slice (hmax s hs) (s := 0) (len := 2 * r + 1) (by omega)
  have heq : (fun p : Fin (2 * r + 1) =>
      cyclePathAltCW c3TotalColoring s 2 (by omega) (Fin.mk (0 + p.val) (by have := p.isLt; omega))) =
      cyclePathAltCW c3TotalColoring s r hr := by
    funext p
    have hp := p.isLt
    simp only [cyclePathAltCW, Nat.zero_add]
  rw [<- heq]; exact hsl

/-- Exact strong total Thue chromatic number of `C_3`: `pi_tau(C_3) = 3`. -/
theorem cycle_totalThue_three : IsTotalThueChromaticNumberCycle 3 3 :=
  And.intro (Exists.intro c3TotalColoring c3TotalColoring_strong)
    (fun _ hc => cycle_totalThue_lb_three (by omega) hc)

/-- **Negative Control NC5 (Corollary 15 guard necessity):** the triangle `C_3` has exact strong
total Thue chromatic number `pi_tau(C_3) = 3 != 4`, falsifying the paper's unguarded Corollary 15
("For every cycle `C_n` it holds `pi_tau(C_n) = 4`"). In contrast, no `3`-symbol cyclic `2`-Thue
sequence of length `6` exists, and `cycleInterleave c3TotalColoring = [0, 1, 2, 0, 1, 2]` fails
cyclic `2`-Thue only at the full-cycle length-`6` square `(0 1 2)^2`, which never occurs on a
simple path of `C_3` (at most `5` alternating terms). -/
theorem nc5_cor15_C3_three_total_thue :
    IsTotalThueChromaticNumberCycle 3 3 /\
    Not (IsTotalThueChromaticNumberCycle 3 4) /\
    (forall w : Fin 6 -> Fin 3, Not (IsCyclicKThueFin 2 w)) /\
    Not (IsCyclicKThueFin 2 (cycleInterleave c3TotalColoring)) := by
  have hne4 : Not (IsTotalThueChromaticNumberCycle 3 4) := fun h4 => by
    have h34 := isTotalThueChromaticNumberCycle_unique cycle_totalThue_three h4
    omega
  have hno6 : forall w : Fin 6 -> Fin 3, Not (IsCyclicKThueFin 2 w) := fun w hw => by
    have hle := twoThue_threeSym_len_le_five w (isCyclicKThueFin_implies_linear hw)
    omega
  exact And.intro cycle_totalThue_three
    (And.intro hne4 (And.intro hno6 (hno6 (cycleInterleave c3TotalColoring))))

/-- **Repaired Corollary 15:** `pi_tau(C_3) = 3`, and `pi_tau(C_n) = 4` for every `n >= 4`. -/
theorem corollary15_repaired :
    IsTotalThueChromaticNumberCycle 3 3 /\
    forall n, 4 <= n -> IsTotalThueChromaticNumberCycle n 4 :=
  And.intro cycle_totalThue_three (fun _ hn => cycle_totalThue_ge_four hn)

/-! ## Section 3: Section 5 Remarks, Cyclic 2kn Construction, Weak k-Thue, and K-Colorings -/

/-- Any injective finite word `w : Fin n -> alpha` is cyclic `k`-Thue for every `k`. -/
theorem isCyclicKThueFin_of_inj {alpha : Type} {n k : Nat} {w : Fin n -> alpha}
    (hinj : forall x y : Fin n, w x = w y -> x = y) : IsCyclicKThueFin k w := by
  intro j _ _ hrep
  cases hrep with
  | intro hn h1 =>
    cases h1 with
    | intro i h2 =>
      cases h2 with
      | intro t ht =>
        have heq0 := ht.2.2 0 ht.1
        have hpos := hinj _ _ heq0
        have hval : (i + 0 * j) % n = (i + (t + 0) * j) % n := Fin.val_eq_of_eq hpos
        have h0t := ht.2.1 0 t (by omega) (by omega) (by simpa [Nat.add_zero] using hval)
        omega

/-- **Section 5 exact `(2k + 1)`-symbol threshold for length `2k + 1`:** every cyclic `k`-Thue
sequence of length `2k + 1` on `Fin m` satisfies `2k + 1 <= m`, and the identity word attains
equality for every `k`. -/
theorem section5_cyclic_twoKPlusOne_exact :
    (forall (k m : Nat) (w : Fin (2 * k + 1) -> Fin m), IsCyclicKThueFin k w -> 2 * k + 1 <= m) /\
    (forall k : Nat, IsCyclicKThueFin k (fun x : Fin (2 * k + 1) => x)) :=
  And.intro (fun _ _ w hw => cyclicKThue_twoKPlusOne_min_symbols w hw)
    (fun _ => isCyclicKThueFin_of_inj (fun _ _ h => h))

/-- Helper: if `i % (2 * k) < k` and `tauKOf w k hk i = tauKOf w k hk j`, then
`i % (2 * k) = j % (2 * k)`. -/
theorem tauKOf_a_eq_mod_local {w : Nat -> Tri} {k : Nat} (hk : 0 < k) {i j : Nat}
    (hi : i % (2 * k) < k) (heq : tauKOf w k hk i = tauKOf w k hk j) :
    i % (2 * k) = j % (2 * k) := by
  have hj : j % (2 * k) < k := by
    have h := congrArg isASym heq
    rw [tauKOf_isASym, tauKOf_isASym, decide_eq_true hi] at h
    exact of_decide_eq_true h.symm
  simp only [tauKOf, hi, hj, dite_true] at heq
  injection heq with hfin
  exact Fin.val_eq_of_eq hfin

/-- Pure combinatorial lemma for cyclic `1`-Thue sequences: a cyclic Thue word `c : Fin n -> alpha`
(`0 < n`) cannot exhibit a periodic block equality `forall u < d, c ((q + u) % n) = c ((q + d + u) % n)`
for any positive `d` not divisible by `n`. -/
theorem cyclicThue_no_periodic_rep {alpha : Type} {n : Nat} (hn : 0 < n)
    {c : Fin n -> alpha} (hc : IsCyclicKThueFin 1 c)
    {q d : Nat} (hd : 0 < d) (hndiv : Not (d % n = 0))
    (hrep : forall u, u < d ->
      c (Fin.mk ((q + u) % n) (Nat.mod_lt _ hn)) =
      c (Fin.mk ((q + d + u) % n) (Nat.mod_lt _ hn))) : False := by
  have hmake : forall start t : Nat, 0 < t -> 2 * t <= n ->
      (forall u, u < t ->
        c (Fin.mk ((start + u) % n) (Nat.mod_lt _ hn)) =
        c (Fin.mk ((start + t + u) % n) (Nat.mod_lt _ hn))) -> False := by
    intro start t ht h2t heq
    apply hc 1 (Nat.le_refl 1) (Nat.le_refl 1)
    refine Exists.intro hn (Exists.intro start (Exists.intro t (And.intro ht (And.intro ?_ ?_))))
    . exact (cyclic_step1_inj_iff hn start).mpr h2t
    . intro u hu
      have h1 : start + u * 1 = start + u := by omega
      have h2 : start + (t + u) * 1 = start + t + u := by omega
      rw [show Fin.mk ((start + u * 1) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((start + u) % n) (Nat.mod_lt _ hn) from Fin.ext (by rw [h1]),
          show Fin.mk ((start + (t + u) * 1) % n) (Nat.mod_lt _ hn) =
          Fin.mk ((start + t + u) % n) (Nat.mod_lt _ hn) from Fin.ext (by rw [h2])]
      exact heq u hu
  cases Nat.lt_or_ge n (2 * d) with
  | inr hle => exact hmake q d hd hle hrep
  | inl h2d =>
    cases Nat.lt_or_ge d n with
    | inl hdlt =>
      let p := n - d
      let t := d - p
      have hp_pos : 0 < p := by omega
      have ht_pos : 0 < t := by omega
      cases Nat.lt_or_ge t p with
      | inr hpt =>
        apply hmake q p hp_pos (by omega)
        intro u hu
        have h1 := hrep (u + p) (by omega)
        have hmod : (q + d + (u + p)) % n = (q + u) % n := by
          rw [show q + d + (u + p) = (q + u) + n by omega, Nat.add_mod_right]
        have h2 : (q + (u + p)) % n = (q + p + u) % n := congrArg (fun x => x % n) (by omega)
        rw [show Fin.mk ((q + u) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((q + d + (u + p)) % n) (Nat.mod_lt _ hn) from Fin.ext hmod.symm,
            show Fin.mk ((q + p + u) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((q + (u + p)) % n) (Nat.mod_lt _ hn) from Fin.ext h2.symm]
        exact h1.symm
      | inl htp =>
        apply hmake (q + p) t ht_pos (by omega)
        intro u hu
        have h1 := hrep (u + p) (by omega)
        have h2 := hrep u (by omega)
        have hm1 : (q + d + (u + p)) % n = (q + u) % n := by
          rw [show q + d + (u + p) = (q + u) + n by omega, Nat.add_mod_right]
        have hm2 : (q + p + u) % n = (q + (u + p)) % n := congrArg (fun x => x % n) (by omega)
        have hm3 : (q + p + t + u) % n = (q + d + u) % n := congrArg (fun x => x % n) (by omega)
        rw [show Fin.mk ((q + p + u) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((q + (u + p)) % n) (Nat.mod_lt _ hn) from Fin.ext hm2,
            show Fin.mk ((q + p + t + u) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((q + d + u) % n) (Nat.mod_lt _ hn) from Fin.ext hm3]
        calc
          c (Fin.mk ((q + (u + p)) % n) (Nat.mod_lt _ hn))
            = c (Fin.mk ((q + d + (u + p)) % n) (Nat.mod_lt _ hn)) := h1
          _ = c (Fin.mk ((q + u) % n) (Nat.mod_lt _ hn)) := congrArg c (Fin.ext hm1)
          _ = c (Fin.mk ((q + d + u) % n) (Nat.mod_lt _ hn)) := h2
    | inr hnge =>
      let r := d % n
      have hr_pos : 0 < r := by omega
      have hr_lt : r < n := Nat.mod_lt d hn
      have hshift : forall x, x < n ->
          c (Fin.mk ((q + x) % n) (Nat.mod_lt _ hn)) =
          c (Fin.mk ((q + r + x) % n) (Nat.mod_lt _ hn)) := by
        intro x hx
        have h1 := hrep x (by omega)
        have hm : (q + d + x) % n = (q + r + x) % n := by
          have hdiv := Nat.div_add_mod d n
          rw [show q + d + x = (q + r + x) + (d / n) * n by
              have hc' := Nat.mul_comm n (d / n); omega,
              Nat.add_mul_mod_self_right]
        exact h1.trans (congrArg c (Fin.ext hm))
      cases Nat.lt_or_ge n (2 * r) with
      | inr hle =>
        exact hmake q r hr_pos hle (fun u hu => hshift u (by omega))
      | inl h2r =>
        let p := n - r
        have hp_pos : 0 < p := by omega
        apply hmake q p hp_pos (by omega)
        intro u hu
        have h1 := hshift (p + u) (by omega)
        have hm : (q + r + (p + u)) % n = (q + u) % n := by
          rw [show q + r + (p + u) = (q + u) + n by omega, Nat.add_mod_right]
        have hm2 : (q + (p + u)) % n = (q + p + u) % n := congrArg (fun x => x % n) (by omega)
        rw [show Fin.mk ((q + u) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((q + r + (p + u)) % n) (Nat.mod_lt _ hn) from Fin.ext hm.symm,
            show Fin.mk ((q + p + u) % n) (Nat.mod_lt _ hn) =
            Fin.mk ((q + (p + u)) % n) (Nat.mod_lt _ hn) from Fin.ext hm2.symm]
        exact h1.symm

/-- Periodic extension of a finite word `c : Fin n -> alpha` (`0 < n`) to `Nat -> alpha`. -/
def periodicOfFin {alpha : Type} {n : Nat} (hn : 0 < n) (c : Fin n -> alpha) (q : Nat) : alpha :=
  c (Fin.mk (q % n) (Nat.mod_lt _ hn))

/-- Section 5 cyclic `2kn`-length construction on `Sym2k k` obtained by applying the Theorem 3
block substitution to a cyclic ternary word `c : Fin n -> Tri` (`0 < n`, `0 < k`). -/
def cyclicTauKOf {n : Nat} (hn : 0 < n) (c : Fin n -> Tri) (k : Nat) (hk : 0 < k) :
    Fin (2 * k * n) -> Sym2k k :=
  fun p => tauKOf (periodicOfFin hn c) k hk p.val

/-- Periodicity identity: evaluating `cyclicTauKOf` modulo `2 * k * n` agrees with `tauKOf` on
the periodic ternary word `periodicOfFin hn c`. -/
theorem cyclicTauKOf_mod_eq {n : Nat} (hn : 0 < n) (c : Fin n -> Tri) (k : Nat) (hk : 0 < k)
    (x : Nat) :
    cyclicTauKOf hn c k hk (Fin.mk (x % (2 * k * n)) (Nat.mod_lt _ (by
      have h2k : 0 < 2 * k := by omega
      exact Nat.mul_pos h2k hn))) =
    tauKOf (periodicOfFin hn c) k hk x := by
  have h2k : 0 < 2 * k := by omega
  have hdivN : 2 * k * n * (x / (2 * k * n)) + x % (2 * k * n) = x :=
    Nat.div_add_mod x (2 * k * n)
  have hmod2k : (x % (2 * k * n)) % (2 * k) = x % (2 * k) := by
    conv => rhs; rw [<- hdivN]
    rw [show 2 * k * n * (x / (2 * k * n)) + x % (2 * k * n) =
        x % (2 * k * n) + (n * (x / (2 * k * n))) * (2 * k) by
        rw [Nat.mul_assoc, Nat.mul_comm (2 * k), Nat.add_comm],
        Nat.add_mul_mod_self_right]
  have hdiv2k : ((x % (2 * k * n)) / (2 * k)) % n = (x / (2 * k)) % n := by
    have h1 : x / (2 * k) = (x % (2 * k * n)) / (2 * k) + (x / (2 * k * n)) * n := by
      conv => lhs; rw [<- hdivN]
      rw [show 2 * k * n * (x / (2 * k * n)) + x % (2 * k * n) =
          x % (2 * k * n) + ((x / (2 * k * n)) * n) * (2 * k) by
          rw [Nat.mul_assoc, Nat.mul_comm (2 * k), Nat.mul_comm n, Nat.add_comm],
          Nat.add_mul_div_right _ _ h2k]
    rw [h1, Nat.add_mul_mod_self_right]
  simp only [cyclicTauKOf, tauKOf, periodicOfFin]
  by_cases hlt : (x % (2 * k * n)) % (2 * k) < k
  . have hlt2 : x % (2 * k) < k := by rw [<- hmod2k]; exact hlt
    simp only [hlt, hlt2, dite_true]
    exact congrArg Sym2k.a (Fin.ext hmod2k)
  . have hlt2 : Not (x % (2 * k) < k) := by rw [<- hmod2k]; exact hlt
    simp only [hlt, hlt2, dite_false]
    apply congrArg Sym2k.b
    apply Fin.ext
    dsimp only
    rw [hmod2k, show Fin.mk (((x % (2 * k * n)) / (2 * k)) % n) (Nat.mod_lt _ hn) =
        Fin.mk ((x / (2 * k)) % n) (Nat.mod_lt _ hn) from Fin.ext hdiv2k]

/-- **Section 5 cyclic `2kn` remark (proved inline, zero black boxes):** for every `k >= 3` and
every cyclic ternary Thue word `c : Fin n -> Tri` (`n >= 1`), `cyclicTauKOf` yields a cyclic
`k`-Thue sequence of length `2 * k * n` using `2 * k` symbols. -/
theorem section5_cyclic_2kn_of_cyclicThue {n k : Nat} (hn : 0 < n) (hk : 3 <= k)
    {c : Fin n -> Tri} (hc : IsCyclicKThueFin 1 c) :
    IsCyclicKThueFin k (fun p : Fin (2 * k * n) => sym2kToFin (cyclicTauKOf hn c k (by omega) p)) := by
  have hk_pos : 0 < k := by omega
  have h2k : 0 < 2 * k := by omega
  have hN : 0 < 2 * k * n := Nat.mul_pos h2k hn
  apply isCyclicKThueFin_comp_inj sym2kToFin_inj
  intro j hj1 hjk hrep
  cases hrep with
  | intro _ h1 =>
    cases h1 with
    | intro i0 h2 =>
      cases h2 with
      | intro r hr =>
        let w := periodicOfFin hn c
        have hrep0 : forall m, m < r ->
            tauKOf w k hk_pos (i0 + m * j) = tauKOf w k hk_pos (i0 + (r + m) * j) := by
          intro m hm
          have heq := hr.2.2 m hm
          rw [cyclicTauKOf_mod_eq, cyclicTauKOf_mod_eq] at heq
          exact heq
        have ha_rep : Exists fun i1 =>
            isASym (tauKOf w k hk_pos i1) = true /\
            forall m, m < r ->
              tauKOf w k hk_pos (i1 + m * j) = tauKOf w k hk_pos (i1 + (r + m) * j) := by
          cases ha0 : isASym (tauKOf w k hk_pos i0) with
          | true => exact Exists.intro i0 (And.intro ha0 hrep0)
          | false => exact claim6_b_to_a_start hk hj1 hjk hr.1 ha0 hrep0
        cases ha_rep with
        | intro i1 hi1 =>
          have hlt1 : i1 % (2 * k) < k := by
            have h := hi1.1; rw [tauKOf_isASym] at h; exact of_decide_eq_true h
          let s1 : Fin k := Fin.mk (i1 % (2 * k)) hlt1
          have hstart1 : tauKOf w k hk_pos i1 = Sym2k.a s1 := by
            simp only [tauKOf, hlt1, dite_true, s1]
          cases claim5_reduce_a_start hk_pos hj1 hjk hr.1 s1.val i1 s1 (Nat.le_refl _) hstart1 hi1.2 with
          | intro i hi =>
            cases hi with
            | intro s hs =>
              have hlt_i : i % (2 * k) < k := by
                have h := congrArg isASym hs.2.1
                rw [tauKOf_isASym] at h
                exact of_decide_eq_true h
              have hmod_i : i % (2 * k) = s.val := by
                have h := hs.2.1
                simp only [tauKOf, hlt_i, dite_true] at h
                injection h with hfin
                exact Fin.val_eq_of_eq hfin
              have h0 : tauKOf w k hk_pos i = tauKOf w k hk_pos (i + r * j) := by
                simpa [Nat.zero_mul, Nat.add_zero] using hs.2.2 0 hr.1
              have hmod_rj : (i + r * j) % (2 * k) = i % (2 * k) :=
                (tauKOf_a_eq_mod_local hk_pos hlt_i h0).symm
              have hdiff : i / (2 * k) < (i + r * j) / (2 * k) :=
                tauKOf_eq_imp_diff_block hk_pos hj1 hjk hr.1 h0
              let q0 := i / (2 * k)
              let d := (i + r * j) / (2 * k) - q0
              have hd_pos : 0 < d := by omega
              have hrj_eq : r * j = d * (2 * k) := by
                have hdi := Nat.div_add_mod i (2 * k)
                have hdj := Nat.div_add_mod (i + r * j) (2 * k)
                have hmul : 2 * k * (q0 + d) = 2 * k * q0 + d * (2 * k) := by
                  rw [Nat.mul_add, Nat.mul_comm (2 * k) d]
                have hq : (i + r * j) / (2 * k) = q0 + d := by omega
                rw [hq, hmul] at hdj
                have hdi' : 2 * k * q0 + i % (2 * k) = i := hdi
                omega
              have hndiv : Not (d % n = 0) := by
                intro hdiv0
                have hd_mul : d = n * (d / n) := by
                  have := Nat.div_add_mod d n; omega
                have hrj_mod : (r * j) % (2 * k * n) = 0 := by
                  have hrearr : n * (d / n) * (2 * k) = (2 * k * n) * (d / n) := by
                    rw [Nat.mul_comm n (d / n), Nat.mul_assoc, Nat.mul_comm (d / n),
                        Nat.mul_comm n (2 * k)]
                  rw [hrj_eq, hd_mul, hrearr, Nat.mul_mod_right]
                have hcol : (i0 + 0 * j) % (2 * k * n) = (i0 + r * j) % (2 * k * n) := by
                  rw [mod_add_left_cancel_iff hN, Nat.zero_mul, Nat.zero_mod, hrj_mod]
                have h0r := hr.2.1 0 r (by omega) (by omega) hcol
                omega
              apply cyclicThue_no_periodic_rep hn hc (q := q0) (d := d) hd_pos hndiv
              intro u hu
              let target := (q0 + u) * (2 * k) + k
              have hdi := Nat.div_add_mod i (2 * k)
              have hi_lt_target : i < target := by
                have hle : 2 * k * (i / (2 * k)) <= (q0 + u) * (2 * k) := by
                  rw [Nat.mul_comm]
                  exact Nat.mul_le_mul_right (2 * k) (by omega)
                omega
              let m := (target - 1 - i) / j
              have hm_le : i + m * j < target := by
                have hmul : m * j <= target - 1 - i := Nat.div_mul_le_self (target - 1 - i) j
                omega
              have hm1_ge : target <= i + (m + 1) * j := by
                have hdiv : j * m + (target - 1 - i) % j = target - 1 - i :=
                  Nat.div_add_mod (target - 1 - i) j
                have hmod_lt := Nat.mod_lt (target - 1 - i) (by omega : 0 < j)
                have hmul : (m + 1) * j = j * m + j := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                omega
              have hm_ge_blk : (q0 + u) * (2 * k) <= i + m * j := by
                have hmul : (m + 1) * j = m * j + j := by rw [Nat.add_mul, Nat.one_mul]
                omega
              have hm1_lt_next : i + (m + 1) * j < (q0 + u + 1) * (2 * k) := by
                have h1' : (q0 + u + 1) * (2 * k) = (q0 + u) * (2 * k) + 2 * k := by
                  rw [Nat.add_mul, Nat.one_mul]
                have hmul : (m + 1) * j = m * j + j := by rw [Nat.add_mul, Nat.one_mul]
                omega
              have hm1_lt_r : m + 1 < r := by
                have hle : (q0 + u + 1) * (2 * k) <= (q0 + d) * (2 * k) :=
                  Nat.mul_le_mul_right _ (by omega)
                have htot : i + r * j = (q0 + d) * (2 * k) + s.val := by
                  have h1' : (q0 + d) * (2 * k) = q0 * (2 * k) + d * (2 * k) :=
                    Nat.add_mul q0 d (2 * k)
                  have hc' : 2 * k * q0 = q0 * (2 * k) := Nat.mul_comm (2 * k) q0
                  have hdi' : q0 * (2 * k) + s.val = i := by
                    rw [<- hc', <- hmod_i]; exact hdi
                  rw [hrj_eq, h1']; omega
                exact Nat.lt_of_mul_lt_mul_right (by omega : (m + 1) * j < r * j)
              have hlt_rem1 : i + m * j - (q0 + u) * (2 * k) < 2 * k := by omega
              have hm_div : (i + m * j) / (2 * k) = q0 + u := by
                have hrem : i + m * j = 2 * k * (q0 + u) + (i + m * j - (q0 + u) * (2 * k)) := by
                  have hc' := Nat.mul_comm (2 * k) (q0 + u); omega
                conv => lhs; rw [hrem]
                rw [Nat.mul_add_div h2k, Nat.div_eq_of_lt hlt_rem1, Nat.add_zero]
              have hm_mod : (i + m * j) % (2 * k) < k := by
                have hrem : i + m * j = 2 * k * (q0 + u) + (i + m * j - (q0 + u) * (2 * k)) := by
                  have hc' := Nat.mul_comm (2 * k) (q0 + u); omega
                conv => lhs; rw [hrem]
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem1]
                omega
              have hm1_mod : Not ((i + m * j + j) % (2 * k) < k) := by
                have hstep : i + m * j + j = i + (m + 1) * j := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
                rw [hstep]
                have h1' : (q0 + u + 1) * (2 * k) = (q0 + u) * (2 * k) + 2 * k := by
                  rw [Nat.add_mul, Nat.one_mul]
                have hlt_rem2 : i + (m + 1) * j - (q0 + u) * (2 * k) < 2 * k := by omega
                have hrem : i + (m + 1) * j =
                    2 * k * (q0 + u) + (i + (m + 1) * j - (q0 + u) * (2 * k)) := by
                  have hc' := Nat.mul_comm (2 * k) (q0 + u); omega
                rw [hrem, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem2]
                omega
              have hab := claim4_ab_determines_block hk hj1 hjk
                (p1 := i + m * j) (p2 := i + (r + m) * j)
                (by rw [tauKOf_isASym]; exact decide_eq_true hm_mod)
                (by rw [tauKOf_isASym]; exact decide_eq_false hm1_mod)
                (hs.2.2 m (by omega))
                (by
                  have h1' : i + m * j + j = i + (m + 1) * j := by
                    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
                  have h2' : i + (r + m) * j + j = i + (r + (m + 1)) * j := by
                    have ha : r + (m + 1) = (r + m) + 1 := by omega
                    rw [ha, Nat.add_mul (r + m) 1 j, Nat.one_mul, Nat.add_assoc]
                  rw [h1', h2']; exact hs.2.2 (m + 1) hm1_lt_r)
              have hdiv_rm : (i + (r + m) * j) / (2 * k) = q0 + d + u := by
                have h1' : i + (r + m) * j = (i + m * j) + 2 * k * d := by
                  rw [Nat.add_mul, hrj_eq, Nat.mul_comm d (2 * k)]; omega
                rw [h1', Nat.add_mul_div_left _ _ h2k, hm_div]
                omega
              have hres := hab.2.2.2
              rw [hm_div, hdiv_rm] at hres
              exact hres

/-- Explicit length-`6` cyclic ternary Thue word `[alpha, beta, gamma, alpha, gamma, beta]`. -/
def cyclicTriLen6 : Fin 6 -> Tri :=
  listToFin [Tri.alpha, Tri.beta, Tri.gamma, Tri.alpha, Tri.gamma, Tri.beta]

/-- `cyclicTriLen6` is cyclic `1`-Thue. -/
theorem cyclicTriLen6_isCyclicThue : IsCyclicKThueFin 1 cyclicTriLen6 := by
  rw [isCyclicKThueFin_one_iff_conjugates]
  intro i
  have hrot : rotateFin i cyclicTriLen6 = rotateFin (i % 6) cyclicTriLen6 := by
    funext p
    simp only [rotateFin]
    exact congrArg cyclicTriLen6 (Fin.ext (by dsimp only; exact (mod_step_add 6 i p.val).symm))
  rw [hrot]
  have hlt : i % 6 < 6 := Nat.mod_lt i (by omega)
  have hcases : i % 6 = 0 \/ i % 6 = 1 \/ i % 6 = 2 \/ i % 6 = 3 \/ i % 6 = 4 \/ i % 6 = 5 := by
    omega
  rcases hcases with h | h | h | h | h | h <;> rw [h] <;>
    exact (isKThueFin_one_iff _).mp ((isKThueFinBool_eq_true_iff 1 _).mp (by decide))

/-- Concrete instantiation of the Section 5 `2kn` cyclic construction: for every `k >= 3`, there
exists a cyclic `k`-Thue sequence of length `12 * k` (`n = 6`) on `2 * k` symbols. -/
theorem section5_cyclic_12k_exists {k : Nat} (hk : 3 <= k) :
    Exists fun w : Fin (2 * k * 6) -> Fin (2 * k) => IsCyclicKThueFin k w :=
  Exists.intro _ (section5_cyclic_2kn_of_cyclicThue (by omega) hk cyclicTriLen6_isCyclicThue)

/-- An infinite sequence `S : Nat -> alpha` is weak `k`-Thue (Section 5) if `S` is Thue and every
`k`-subsequence of `S` is Thue. -/
def IsWeakKThueInf {alpha : Type} (k : Nat) (S : Nat -> alpha) : Prop :=
  IsThueInf S /\ forall i, IsThueInf (subseqInf S i k)

/-- A finite sequence `w : Fin n -> alpha` is weak `k`-Thue if `w` is Thue and has no repetition
in any `k`-subsequence. -/
def IsWeakKThueFin {alpha : Type} {n : Nat} (k : Nat) (w : Fin n -> alpha) : Prop :=
  IsThueFin w /\ Not (HasJRepetitionFin k w)

/-- Every infinite `k`-Thue sequence (`k >= 1`) is weak `k`-Thue. -/
theorem isWeakKThueInf_of_isKThueInf {alpha : Type} {k : Nat} (hk : 1 <= k) {S : Nat -> alpha}
    (hS : IsKThueInf k S) : IsWeakKThueInf k S :=
  And.intro ((isKThueInf_one_iff S).mp (fun j hj1 hj2 => hS j hj1 (by omega)))
    (hS k hk (Nat.le_refl k))

/-- Every finite `k`-Thue sequence (`k >= 1`) is weak `k`-Thue. -/
theorem isWeakKThueFin_of_isKThueFin {alpha : Type} {n k : Nat} (hk : 1 <= k) {w : Fin n -> alpha}
    (hw : IsKThueFin k w) : IsWeakKThueFin k w :=
  And.intro ((isKThueFin_one_iff w).mp (fun j hj1 hj2 => hw j hj1 (by omega)))
    (hw k hk (Nat.le_refl k))

/-- Any finite prefix of an infinite weak `k`-Thue sequence is finite weak `k`-Thue. -/
theorem isWeakKThueFin_prefix_of_inf {alpha : Type} {k : Nat} {S : Nat -> alpha}
    (hS : IsWeakKThueInf k S) (L : Nat) :
    IsWeakKThueFin k (fun i : Fin L => S i.val) := by
  constructor
  . exact (isKThueFin_one_iff _).mp
      (isKThueFin_prefix_of_inf ((isKThueInf_one_iff S).mpr hS.1) L)
  . intro hrep
    cases hrep with
    | intro i h1 =>
      cases h1 with
      | intro t ht =>
        apply hS.2 i
        refine Exists.intro 0 (Exists.intro t (And.intro ht.1 ?_))
        intro m hm
        have hle1 : m * k <= (2 * t - 1) * k := Nat.mul_le_mul_right k (by omega)
        have hle2 : (t + m) * k <= (2 * t - 1) * k := Nat.mul_le_mul_right k (by omega)
        have heq := ht.2.2 m hm (by omega) (by omega)
        simpa [subseqInf, Nat.zero_add] using heq

/-- Section 5 remark: for infinite sequences, weak `2`-Thue is equivalent to `2`-Thue. -/
theorem isWeakKThueInf_two_iff {alpha : Type} (S : Nat -> alpha) :
    IsWeakKThueInf 2 S <-> IsKThueInf 2 S := by
  constructor
  . intro hw j hj1 hj2
    rcases (show j = 1 \/ j = 2 by omega) with rfl | rfl
    . exact (isKThueInf_one_iff S).mpr hw.1 1 (Nat.le_refl 1) (Nat.le_refl 1)
    . exact hw.2
  . exact isWeakKThueInf_of_isKThueInf (by omega)

/-- Section 5 remark: for finite sequences, weak `2`-Thue is equivalent to `2`-Thue. -/
theorem isWeakKThueFin_two_iff {alpha : Type} {n : Nat} (w : Fin n -> alpha) :
    IsWeakKThueFin 2 w <-> IsKThueFin 2 w := by
  constructor
  . intro hw j hj1 hj2
    rcases (show j = 1 \/ j = 2 by omega) with rfl | rfl
    . exact (isKThueFin_one_iff w).mpr hw.1 1 (Nat.le_refl 1) (Nat.le_refl 1)
    . exact hw.2
  . exact isWeakKThueFin_of_isKThueFin (by omega)

/-- On `3` symbols, every finite weak `2`-Thue sequence has length at most `5`. -/
theorem weak2Thue_threeSym_len_le_five {n : Nat} (w : Fin n -> Fin 3) (hw : IsWeakKThueFin 2 w) :
    n <= 5 :=
  twoThue_threeSym_len_le_five w ((isWeakKThueFin_two_iff w).mp hw)

/-- Strict separation at `k = 3`: `a b a c d b` is weak `3`-Thue yet neither `2`-Thue nor
`3`-Thue, while `a b c a d b` is `2`-Thue yet not weak `3`-Thue. -/
theorem weak3Thue_separates_from_2Thue_and_3Thue :
    let w1 : Fin 6 -> Fin 4 := listToFin [0, 1, 0, 2, 3, 1]
    let w2 : Fin 6 -> Fin 4 := listToFin [0, 1, 2, 0, 3, 1]
    IsWeakKThueFin 3 w1 /\ Not (IsKThueFin 2 w1) /\ Not (IsKThueFin 3 w1) /\
    IsKThueFin 2 w2 /\ Not (IsWeakKThueFin 3 w2) := by
  intro w1 w2
  have hw1_1 : IsThueFin w1 :=
    (isKThueFin_one_iff w1).mp ((isKThueFinBool_eq_true_iff 1 w1).mp (by decide))
  have hw1_3 : Not (HasJRepetitionFin 3 w1) :=
    (isJThueBool_eq_true_iff (by omega) w1).mp (by decide)
  have hw1_n2 : Not (IsKThueFin 2 w1) := fun h => by
    have ht := (isKThueFinBool_eq_true_iff 2 w1).mpr h
    have hf : isKThueFinBool 2 w1 = false := by decide
    rw [hf] at ht; cases ht
  have hw1_n3 : Not (IsKThueFin 3 w1) := fun h =>
    hw1_n2 (fun j hj1 hj2 => h j hj1 (by omega))
  have hw2 := section1_example_abcadb
  have hw2_nw3 : Not (IsWeakKThueFin 3 w2) := fun h => by
    apply hw2.2
    intro j hj1 hj3
    rcases (show j = 1 \/ j = 2 \/ j = 3 by omega) with rfl | rfl | rfl
    . exact hw2.1 1 (by omega) (by omega)
    . exact hw2.1 2 (by omega) (by omega)
    . exact h.2
  exact And.intro (And.intro hw1_1 hw1_3)
    (And.intro hw1_n2 (And.intro hw1_n3 (And.intro hw2.1 hw2_nw3)))

/-- `K`-nonrepetitive coloring of `Nat` (Grytczuk et al. 2011; Section 5): every arithmetic
progression with common difference `j` satisfying `K j` is nonrepetitive. -/
def IsKSetNonrepNat {alpha : Type} (K : Nat -> Prop) (S : Nat -> alpha) : Prop :=
  forall j, K j -> forall i, IsThueInf (subseqInf S i j)

/-- `K`-nonrepetitive coloring of `Int` (`Z`, Section 5): every arithmetic progression
`z + m * j` (`z : Int`, `K j`) is nonrepetitive. -/
def IsKSetNonrepInt {alpha : Type} (K : Nat -> Prop) (f : Int -> alpha) : Prop :=
  forall j, K j -> forall z : Int, IsThueInf (fun m : Nat => f (z + Int.ofNat (m * j)))

/-- Section 5 remark: for `1 <= k`, weak `k`-Thue sequences are identically `{1, k}`-nonrepetitive
sequences on `Nat`. -/
theorem isWeakKThueInf_iff_kSetNonrepNat {alpha : Type} (k : Nat) (S : Nat -> alpha) :
    IsWeakKThueInf k S <-> IsKSetNonrepNat (fun j => j = 1 \/ j = k) S := by
  constructor
  . intro hw j hj
    cases hj with
    | inl h1 =>
      subst h1
      exact (isKThueInf_one_iff S).mpr hw.1 1 (Nat.le_refl 1) (Nat.le_refl 1)
    | inr hk => subst hk; exact hw.2
  . intro hK
    constructor
    . exact (isKThueInf_one_iff S).mp (fun j hj1 hj2 => by
        have hj : j = 1 := by omega
        subst hj; exact hK 1 (Or.inl rfl))
    . exact hK k (Or.inr rfl)

/-- Every infinite `k`-Thue sequence is `K`-nonrepetitive on `Nat` for any `K` bounded in
`[1, k]`. -/
theorem isKSetNonrepNat_of_isKThueInf {alpha : Type} {k : Nat} {K : Nat -> Prop}
    (hK : forall j, K j -> 1 <= j /\ j <= k) {S : Nat -> alpha} (hS : IsKThueInf k S) :
    IsKSetNonrepNat K S :=
  fun j hj => hS j (hK j hj).1 (hK j hj).2

/-- Standard bijection `Nat -> Int`: `0, 1, -1, 2, -2, ...`. -/
def natToInt (n : Nat) : Int :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

/-- Inverse bijection `Int -> Nat`. -/
def intToNat : Int -> Nat
  | Int.ofNat k => 2 * k
  | Int.negSucc k => 2 * k + 1

/-- Left inverse `intToNat (natToInt n) = n`. -/
theorem intToNat_natToInt (n : Nat) : intToNat (natToInt n) = n := by
  simp only [natToInt]
  by_cases h : n % 2 = 0
  . simp only [h, ite_true, intToNat]; omega
  . simp only [h, ite_false, intToNat]; omega

/-- Right inverse `natToInt (intToNat z) = z`. -/
theorem natToInt_intToNat (z : Int) : natToInt (intToNat z) = z := by
  cases z with
  | ofNat k =>
    have h0 : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
    have hdiv : (2 * k) / 2 = k := by omega
    simp only [intToNat, natToInt, h0, ite_true, hdiv]
  | negSucc k =>
    have h1 : Not ((2 * k + 1) % 2 = 0) := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [intToNat, natToInt, h1, ite_false, hdiv]

/-- Shifted natural-number index `(Int.ofNat d + z).toNat`. -/
def shiftIndex (d : Nat) (z : Int) : Nat := (Int.ofNat d + z).toNat

/-- Nonnegativity of `Int.ofNat d + natToInt i` whenever `i <= d`. -/
theorem int_shift_nonneg {d i : Nat} (h : i <= d) : 0 <= Int.ofNat d + natToInt i := by
  simp only [natToInt]
  by_cases hev : i % 2 = 0
  . simp only [hev, ite_true]
    exact Int.natCast_nonneg (d + i / 2)
  . simp only [hev, ite_false]
    have h1 : Int.ofNat d + Int.negSucc (i / 2) = Int.ofNat (d - (i / 2 + 1)) := by
      change (d : Int) + Int.negSucc (i / 2) = ((d - (i / 2 + 1) : Nat) : Int)
      rw [Int.negSucc_eq]; omega
    rw [h1]
    exact Int.natCast_nonneg _

/-- Additive shift identity for `shiftIndex` when `0 <= Int.ofNat d + z`. -/
theorem shiftIndex_add {d : Nat} {z : Int} (hnn : 0 <= Int.ofNat d + z) (a : Nat) :
    shiftIndex d (z + Int.ofNat a) = shiftIndex d z + a := by
  simp only [shiftIndex]
  rw [<- Int.add_assoc]
  cases hdz : Int.ofNat d + z with
  | ofNat k => rfl
  | negSucc k => rw [hdz] at hnn; cases hnn

/-- A finite list `xs : List (Fin m)` matches `S : Nat -> Fin m` at shift `d` along
`natToInt 0, ..., natToInt (xs.length - 1)`. -/
def MatchesAt {m : Nat} (S : Nat -> Fin m) (d : Nat) (xs : List (Fin m)) : Prop :=
  forall i (hi : i < xs.length), S (shiftIndex d (natToInt i)) = xs[i]'hi

/-- A finite prefix `xs : List (Fin m)` occurs at arbitrarily large shifts `d` of `S`. -/
def IsFreqPrefix {m : Nat} (S : Nat -> Fin m) (xs : List (Fin m)) : Prop :=
  forall M : Nat, Exists fun d : Nat => M <= d /\ MatchesAt S d xs

/-- Helper: uniform bound over the first `r` symbols of `Fin m` when each extension fails to be
frequent. -/
theorem uniform_nonfreq_bound {m : Nat} {S : Nat -> Fin m} {xs : List (Fin m)}
    (hfail : forall c : Fin m, Not (IsFreqPrefix S (xs ++ [c]))) :
    forall r, Exists fun M : Nat =>
      forall c : Fin m, c.val < r -> forall d, M <= d -> Not (MatchesAt S d (xs ++ [c])) := by
  intro r
  induction r with
  | zero =>
    refine Exists.intro 0 (fun c hc => by omega)
  | succ r ih =>
    cases ih with
    | intro M1 hM1 =>
      by_cases hrm : r < m
      . let c0 : Fin m := Fin.mk r hrm
        have hnot : Not (IsFreqPrefix S (xs ++ [c0])) := hfail c0
        have hex : Exists fun M2 : Nat =>
            forall d, M2 <= d -> Not (MatchesAt S d (xs ++ [c0])) := by
          cases Classical.em (Exists fun M2 : Nat =>
              forall d, M2 <= d -> Not (MatchesAt S d (xs ++ [c0]))) with
          | inl h => exact h
          | inr hno =>
            exfalso; apply hnot; intro M
            cases Classical.em (Exists fun d => M <= d /\ MatchesAt S d (xs ++ [c0])) with
            | inl h => exact h
            | inr hno2 =>
              exact False.elim
                (hno (Exists.intro M (fun d hd hm => hno2 (Exists.intro d (And.intro hd hm)))))
        cases hex with
        | intro M2 hM2 =>
          refine Exists.intro (max M1 M2) (fun c hc d hd => ?_)
          cases Nat.lt_or_ge c.val r with
          | inl hlt => exact hM1 c hlt d (Nat.le_trans (Nat.le_max_left M1 M2) hd)
          | inr hge =>
            have hceq : c = c0 := Fin.ext (by dsimp only [c0]; omega)
            rw [hceq]
            exact hM2 d (Nat.le_trans (Nat.le_max_right M1 M2) hd)
      . refine Exists.intro M1 (fun c hc d hd => ?_)
        have hlt : c.val < r := by have := c.isLt; omega
        exact hM1 c hlt d hd

/-- Finite pigeonhole step (Koenig tree extension): every frequent prefix `xs` on `Fin m`
admits a frequent one-symbol extension `xs ++ [c]`. -/
theorem isFreqPrefix_extend {m : Nat} {S : Nat -> Fin m} {xs : List (Fin m)}
    (hfreq : IsFreqPrefix S xs) :
    Exists fun c : Fin m => IsFreqPrefix S (xs ++ [c]) := by
  cases Classical.em (Exists fun c : Fin m => IsFreqPrefix S (xs ++ [c])) with
  | inl hex => exact hex
  | inr hno =>
    exfalso
    have hfail : forall c : Fin m, Not (IsFreqPrefix S (xs ++ [c])) :=
      fun c hc => hno (Exists.intro c hc)
    cases uniform_nonfreq_bound hfail m with
    | intro M hM =>
      cases hfreq M with
      | intro d hd =>
        let c : Fin m := S (shiftIndex d (natToInt xs.length))
        apply hM c c.isLt d hd.1
        intro i hi
        have hlen : (xs ++ [c]).length = xs.length + 1 := by simp
        cases Nat.lt_or_ge i xs.length with
        | inl hlt =>
          rw [List.getElem_append_left hlt]
          exact hd.2 i hlt
        | inr hge =>
          have hieq : i = xs.length := by omega
          subst hieq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp [c]

/-- **Bi-infinite compactness transfer (`Nat -> Int`):** every `K`-nonrepetitive coloring of `Nat`
on a finite alphabet `Fin m` induces a `K`-nonrepetitive coloring of `Int`. -/
theorem twoSided_of_oneSided_kSetNonrep {m : Nat} {K : Nat -> Prop}
    {S : Nat -> Fin m} (hS : IsKSetNonrepNat K S) :
    Exists fun f : Int -> Fin m => IsKSetNonrepInt K f := by
  let tower : (n : Nat) -> Subtype fun xs : List (Fin m) => xs.length = n /\ IsFreqPrefix S xs :=
    Nat.rec
      (Subtype.mk [] (And.intro rfl (fun M => Exists.intro M (And.intro (Nat.le_refl M)
        (fun _ hi => by cases hi)))))
      (fun _ prev =>
        let hex := isFreqPrefix_extend prev.property.2
        Subtype.mk (prev.val ++ [Classical.choose hex])
          (And.intro (by simp [prev.property.1]) (Classical.choose_spec hex)))
  have hcoh : forall {n1 n2 i : Nat}, n1 <= n2 ->
      forall (hi1 : i < (tower n1).val.length) (hi2 : i < (tower n2).val.length),
        (tower n2).val[i]'hi2 = (tower n1).val[i]'hi1 := by
    intro n1 n2 i h12 hi1 hi2
    induction n2 with
    | zero =>
      have hn1 : n1 = 0 := by omega
      subst hn1; rfl
    | succ n2 ih =>
      cases Nat.lt_or_ge n1 (n2 + 1) with
      | inr hge =>
        have heq : n1 = n2 + 1 := by omega
        subst heq; rfl
      | inl hlt =>
        have hlen2 : (tower n2).val.length = n2 := (tower n2).property.1
        have hlen1 : (tower n1).val.length = n1 := (tower n1).property.1
        have hi_mid : i < (tower n2).val.length := by omega
        have hstep : (tower (n2 + 1)).val[i]'hi2 = (tower n2).val[i]'hi_mid := by
          exact List.getElem_append_left hi_mid
        exact hstep.trans (ih (by omega) hi_mid)
  let f : Int -> Fin m := fun z =>
    (tower (intToNat z + 1)).val[intToNat z]'(by
      rw [(tower (intToNat z + 1)).property.1]; omega)
  refine Exists.intro f ?_
  intro j hj z hrep
  cases hrep with
  | intro i h1 =>
    cases h1 with
    | intro t ht =>
      have hbound : forall r : Nat, Exists fun N : Nat =>
          forall u, u < r -> intToNat (z + Int.ofNat ((i + u) * j)) < N := by
        intro r
        induction r with
        | zero => exact Exists.intro 0 (fun _ hu => by omega)
        | succ r ih =>
          cases ih with
          | intro N hN =>
            refine Exists.intro (max N (intToNat (z + Int.ofNat ((i + r) * j)) + 1)) (fun u hu => ?_)
            cases Nat.lt_or_ge u r with
            | inl hlt => exact Nat.lt_of_lt_of_le (hN u hlt) (Nat.le_max_left _ _)
            | inr hge =>
              have hueq : u = r := by omega
              subst hueq
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      cases hbound (2 * t) with
      | intro N hN =>
        let z0 : Int := z + Int.ofNat (i * j)
        let M : Nat := N + intToNat z0 + 1
        cases (tower N).property.2 M with
        | intro d hd =>
          have hnn_z0 : 0 <= Int.ofNat d + z0 := by
            have h1' := int_shift_nonneg (d := d) (i := intToNat z0) (by omega)
            rwa [natToInt_intToNat] at h1'
          apply hS j hj (shiftIndex d z0)
          refine Exists.intro 0 (Exists.intro t (And.intro ht.1 ?_))
          intro u hu
          have hval_u : forall v, v < 2 * t ->
              f (z + Int.ofNat ((i + v) * j)) = S (shiftIndex d z0 + v * j) := by
            intro v hv
            let idx := intToNat (z + Int.ofNat ((i + v) * j))
            have hidx_lt : idx < N := hN v hv
            have hlenN : (tower N).val.length = N := (tower N).property.1
            have hf_eq : f (z + Int.ofNat ((i + v) * j)) =
                (tower N).val[idx]'(by omega) := by
              exact (hcoh (n1 := idx + 1) (n2 := N) (by omega)
                (by rw [(tower (idx + 1)).property.1]; omega)
                (by omega)).symm
            have hmatch := hd.2 idx (by omega)
            rw [natToInt_intToNat] at hmatch
            have hshift : shiftIndex d (z + Int.ofNat ((i + v) * j)) = shiftIndex d z0 + v * j := by
              have harg : z + Int.ofNat ((i + v) * j) = z0 + Int.ofNat (v * j) := by
                have hadd : (i + v) * j = i * j + v * j := Nat.add_mul i v j
                have hof : Int.ofNat (i * j + v * j) = Int.ofNat (i * j) + Int.ofNat (v * j) := rfl
                rw [hadd, hof]; omega
              rw [harg]
              exact shiftIndex_add hnn_z0 (v * j)
            rw [hf_eq, <- hmatch, hshift]
          have heq := ht.2 u hu
          dsimp only at heq
          have hv1 := hval_u u (by omega)
          have hv2 := hval_u (t + u) (by omega)
          have h2' : i + t + u = i + (t + u) := by omega
          rw [h2'] at heq
          simp only [subseqInf, Nat.zero_add]
          rw [<- hv1, <- hv2]
          exact heq

/-- **Section 5 `pi(K)` upper bound on `Int` (Grytczuk et al. / Theorem 3 + Theorem 10):** for
every `k >= 2` and every difference set `K` contained in `[1, k]`, there exists a
`K`-nonrepetitive coloring of `Int` using `2 * k` colors (and `3` colors suffice for `k = 1`). -/
theorem section5_piK_upper_bound_int :
    (forall K : Nat -> Prop, (forall j, K j -> j = 1) ->
      Exists fun f : Int -> Fin 3 => IsKSetNonrepInt K f) /\
    (forall (k : Nat) (K : Nat -> Prop), 2 <= k -> (forall j, K j -> 1 <= j /\ j <= k) ->
      Exists fun f : Int -> Fin (2 * k) => IsKSetNonrepInt K f) := by
  constructor
  . intro K hK
    let triToFin : Tri -> Fin 3
      | Tri.alpha => Fin.mk 0 (by omega)
      | Tri.beta => Fin.mk 1 (by omega)
      | Tri.gamma => Fin.mk 2 (by omega)
    have hinj : forall x y, triToFin x = triToFin y -> x = y := by
      intro x y h; cases x <;> cases y <;> first | rfl | cases h
    have h1 : IsKThueInf 1 (fun n => triToFin (triWord n)) :=
      isKThueInf_comp_inj hinj ((isKThueInf_one_iff triWord).mpr triWord_isThueInf)
    exact twoSided_of_oneSided_kSetNonrep
      (isKSetNonrepNat_of_isKThueInf (fun j hj => by have := hK j hj; omega) h1)
  . intro k K hk hK
    cases Nat.lt_or_ge k 3 with
    | inl hlt =>
      have hk2 : k = 2 := by omega
      subst hk2
      have h2 : IsKThueInf 2 (fun n => sym4ToFin (tau2 n)) :=
        isKThueInf_comp_inj sym4ToFin_inj theorem10_tau2_twoThue
      exact twoSided_of_oneSided_kSetNonrep (isKSetNonrepNat_of_isKThueInf hK h2)
    | inr hge =>
      exact twoSided_of_oneSided_kSetNonrep
        (isKSetNonrepNat_of_isKThueInf hK (theorem3_kThue_2k_inf k hge))

/-! ## Section 4: Errata/Guards Ledger and Unified Capstone Atlas -/

/-- Bundled ledger of all five paper errata, necessity negative controls (`NC1..NC5`), and
guarded repairs identified and mechanized for Kranjc, Luzar, Mockovciakova, and Sotak (2015). -/
structure KranjcLMS15ErrataAndGuards : Prop where
  -- NC1: Theorem 3's `k >= 3` guard is sharp (`k = 2` collapses `alpha` and `gamma` blocks).
  nc1_theorem3_k2 :
    triShift Tri.alpha % 2 = triShift Tri.gamma % 2 /\
    Not (IsKThueInf 2 (tauK 2 (by omega)))
  -- Guarded Claim 5 prerequisite: every repetition in `tauKOf` has block length `r >= 2`.
  claim5_r_ge_two_guard :
    forall {w : Nat -> Tri} {k j i r : Nat} (hk : 0 < k),
      1 <= j -> j <= k -> 0 < r ->
      tauKOf w k hk i = tauKOf w k hk (i + r * j) -> 2 <= r
  -- Repaired Lemma 9 (full index range `{i + 1 .. i + 2k - 2}`).
  repaired_lemma9 :
    forall {u : Nat -> Quad}, IsThueInf u ->
      (forall i, isAG (u (i + 1)) = !(isAG (u i))) ->
      forall {k : Nat}, k % 2 = 1 -> Exists fun i => u i = u (i + (k - 1))
  -- NC2: Property 2's guard `u 0 in {alpha, gamma}` is sharp (`u 0 = beta` flips `cd`/`dc`).
  nc2_property2_beta_start :
    let u : Nat -> Quad := fun n => tau1 (n + 1)
    IsThueInf u /\ (forall i, isAG (u (i + 1)) = !(isAG (u i))) /\
    u 0 = Quad.beta /\ tau2Of u 2 = Sym4.d /\ tau2Of u 3 = Sym4.c
  -- Guarded Property 2: explicit `isAG (u 0) = true` hypothesis.
  guarded_property2 :
    forall {u : Nat -> Quad},
      (forall i, isAG (u (i + 1)) = !(isAG (u i))) -> isAG (u 0) = true ->
      forall p,
        (p % 8 = 2 -> tau2Of u p = Sym4.c /\ tau2Of u (p + 1) = Sym4.d) /\
        (p % 8 = 6 -> tau2Of u p = Sym4.d /\ tau2Of u (p + 1) = Sym4.c)
  -- NC3: Paper's original Figure 4 block `A_15 = cbadbcadcabcdba` fails cyclic `2`-Thue (`l = 43`).
  nc3_orig_A15_counterexample :
    nc3BadWord.length = 43 /\ Not (IsCyclicKThueFin 2 (listToFin nc3BadWord))
  -- NC4: Paper's page-10 claim on `A_13` `bc` successor is refuted when `B_1 = bacd` (both give `a`).
  nc4_A13_bc_refutation :
    let a13 := appendWord AppendKind.k13
    let pref := [Sym4.c, Sym4.b, Sym4.d, Sym4.c] ++ blockChoiceOpp true
    a13.getD 2 Sym4.a = Sym4.b /\ a13.getD 4 Sym4.a = Sym4.c /\ a13.getD 6 Sym4.a = Sym4.a /\
    pref.getD 1 Sym4.a = Sym4.b /\ pref.getD 3 Sym4.a = Sym4.c /\ pref.getD 5 Sym4.a = Sym4.a /\
    a13.getD 8 Sym4.a = Sym4.b /\ pref.getD 7 Sym4.a = Sym4.d
  -- NC5: Unguarded Corollary 15 fails at `C_3` (`pi_tau(C_3) = 3 != 4`), contrasting with length-`6`
  -- cyclic `2`-Thue sequences (which require `4` symbols).
  nc5_cor15_C3_exception :
    IsTotalThueChromaticNumberCycle 3 3 /\
    Not (IsTotalThueChromaticNumberCycle 3 4) /\
    (forall w : Fin 6 -> Fin 3, Not (IsCyclicKThueFin 2 w)) /\
    Not (IsCyclicKThueFin 2 (cycleInterleave c3TotalColoring))

/-- Witness theorem proving `KranjcLMS15ErrataAndGuards`. -/
theorem kranjcLMS15_errata_and_guards : KranjcLMS15ErrataAndGuards :=
  { nc1_theorem3_k2 := nc1_theorem3_k2_fails
    claim5_r_ge_two_guard := @tauKOf_rep_len_ge_two
    repaired_lemma9 := @lemma9_odd_equal_endpoints
    nc2_property2_beta_start := nc2_property2_fails_for_beta_start
    guarded_property2 := @property2_tau2Of_guarded
    nc3_orig_A15_counterexample := nc3_orig_A15_fails_BADCDAB
    nc4_A13_bc_refutation := nc4_line436_A13_bc_followed_by_a
    nc5_cor15_C3_exception := nc5_cor15_C3_three_total_thue }

/-- Master unified capstone atlas for Kranjc, Luzar, Mockovciakova, and Sotak (2015),
*"On a generalization of Thue sequences"*, Electronic Journal of Combinatorics 22(2) (2015),
Paper P2.33, bundling all main results across Sections 1-5 and all five negative controls
`NC1..NC5` with zero Mathlib dependencies and zero external black boxes. -/
structure KranjcLMS15Atlas : Prop where
  -- Section 1 examples (`a b d c b c` and `a b c a d b`).
  section1_examples :
    (let w : Fin 6 -> Fin 4 := listToFin [0, 1, 3, 2, 1, 2]; IsThueFin w /\ Not (IsKThueFin 2 w)) /\
    (let w : Fin 6 -> Fin 4 := listToFin [0, 1, 2, 0, 3, 1]; IsKThueFin 2 w /\ Not (IsKThueFin 3 w))
  -- Section 1 `(k + 1)`-symbol length bound (`<= 2 * k + 1`, so `>= k + 2` symbols for arbitrary length).
  section1_kPlusOne_bound :
    forall {n k : Nat}, 1 <= k -> forall w : Fin n -> Fin (k + 1), IsKThueFin k w -> n <= 2 * k + 1
  -- Section 1 `k = 2` three-symbol bound (`<= 5`) and unique length-`5` pattern.
  section1_twoThue_threeSym :
    (forall {n : Nat} (w : Fin n -> Fin 3), IsKThueFin 2 w -> n <= 5) /\
    (forall w : Fin 5 -> Fin 3, IsKThueFin 2 w ->
      Not (w (Fin.mk 0 (by omega)) = w (Fin.mk 1 (by omega))) /\
      Not (w (Fin.mk 0 (by omega)) = w (Fin.mk 2 (by omega))) /\
      Not (w (Fin.mk 1 (by omega)) = w (Fin.mk 2 (by omega))) /\
      w (Fin.mk 3 (by omega)) = w (Fin.mk 0 (by omega)) /\
      w (Fin.mk 4 (by omega)) = w (Fin.mk 1 (by omega)))
  -- Theorem 3 (Section 2): constructive infinite and arbitrary-length `k`-Thue on `2k` symbols (`k >= 3`).
  theorem3_2k_kThue :
    (forall k (hk : 3 <= k), IsKThueInf k (fun p => sym2kToFin (tauK k (by omega) p))) /\
    (forall k L, 3 <= k -> Exists fun w : Fin L -> Fin (2 * k) => IsKThueFin k w)
  -- Lemma 7 (Section 3): cyclic `2`-Thue exceptional lengths `5, 7, 11` require `5` symbols.
  lemma7_exceptions :
    (forall w : Fin 5 -> Fin 4, Not (IsCyclicKThueFin 2 w)) /\
    (forall w : Fin 7 -> Fin 4, Not (IsCyclicKThueFin 2 w)) /\
    (forall w : Fin 11 -> Fin 4, Not (IsCyclicKThueFin 2 w)) /\
    (Exists fun w : Fin 5 -> Fin 5 => IsCyclicKThueFin 2 w) /\
    (Exists fun w : Fin 7 -> Fin 5 => IsCyclicKThueFin 2 w) /\
    (Exists fun w : Fin 11 -> Fin 5 => IsCyclicKThueFin 2 w)
  -- Lemma 8 (Section 3, inline proof of Havet et al. 2010): disjoint-alphabet Thue interleaving.
  lemma8_interleaving :
    forall {alpha beta : Type} {as : List (List alpha)} {bs : List (List beta)},
      IsThueList as.flatten ->
      (forall a, Membership.mem as a -> Not (a = [])) ->
      (forall b, Membership.mem bs b -> IsThueList b) ->
      IsThueList (interleaveBlocks as bs)
  -- Repaired Lemma 9 (Section 3): odd-length equal-endpoint factors in strictly alternating Thue words.
  lemma9_equal_endpoints :
    forall {u : Nat -> Quad}, IsThueInf u ->
      (forall i, isAG (u (i + 1)) = !(isAG (u i))) ->
      forall {k : Nat}, k % 2 = 1 -> Exists fun i => u i = u (i + (k - 1))
  -- Properties 1 and 2 of `tau_2` (Section 3).
  properties_1_and_2 :
    (forall (u : Nat -> Quad) (p : Nat), sym4IsAB (tau2Of u p) = decide (p % 4 < 2)) /\
    (forall (p : Nat),
      (p % 8 = 2 -> tau2 p = Sym4.c /\ tau2 (p + 1) = Sym4.d) /\
      (p % 8 = 6 -> tau2 p = Sym4.d /\ tau2 (p + 1) = Sym4.c))
  -- Theorem 10 (Section 3): `tau_2` is an infinite `4`-symbol linear `2`-Thue sequence.
  theorem10_linear_twoThue : IsKThueInf 2 tau2
  -- Repaired Theorem 13 (Section 3): `4`-symbol cyclic `2`-Thue words for all `l >= 4`, `l != 5, 7, 11`.
  theorem13_cyclic_twoThue :
    forall {l : Nat}, 4 <= l -> Not (l = 5) -> Not (l = 7) -> Not (l = 11) ->
      Exists fun w : Fin l -> Fin 4 => IsCyclicKThueFin 2 w
  -- Section 4 paths: exact strong total Thue chromatic number `pi_tau(P_m)` for all `m >= 1`.
  section4_paths_totalThue :
    IsTotalThueChromaticNumberPath 1 1 /\
    IsTotalThueChromaticNumberPath 2 3 /\
    IsTotalThueChromaticNumberPath 3 3 /\
    (forall m, 4 <= m -> IsTotalThueChromaticNumberPath m 4)
  -- Repaired Corollary 15 (Section 4): exact strong total Thue chromatic number of cycles `C_n`.
  corollary15_cycles_totalThue :
    IsTotalThueChromaticNumberCycle 3 3 /\
    (forall n, 4 <= n -> IsTotalThueChromaticNumberCycle n 4)
  -- Section 5 cyclic `(2k + 1)` threshold + tightness witness.
  section5_cyclic_threshold :
    (forall (k m : Nat) (w : Fin (2 * k + 1) -> Fin m), IsCyclicKThueFin k w -> 2 * k + 1 <= m) /\
    (forall k : Nat, IsCyclicKThueFin k (fun x : Fin (2 * k + 1) => x))
  -- Section 5 cyclic `2kn`-length construction from cyclic ternary Thue words (`k >= 3`).
  section5_cyclic_2kn :
    forall {n k : Nat} (hn : 0 < n) (hk : 3 <= k) {c : Fin n -> Tri},
      IsCyclicKThueFin 1 c ->
        IsCyclicKThueFin k (fun p : Fin (2 * k * n) => sym2kToFin (cyclicTauKOf hn c k (by omega) p))
  -- Section 5 weak `k`-Thue equivalences (`k = 2` and `K = {1, k}`) and `k = 3` separation.
  section5_weak_kThue :
    (forall {alpha : Type} (S : Nat -> alpha), IsWeakKThueInf 2 S <-> IsKThueInf 2 S) /\
    (forall {alpha : Type} {n : Nat} (w : Fin n -> alpha), IsWeakKThueFin 2 w <-> IsKThueFin 2 w) /\
    (forall {alpha : Type} (k : Nat) (S : Nat -> alpha),
      IsWeakKThueInf k S <-> IsKSetNonrepNat (fun j => j = 1 \/ j = k) S) /\
    (let w1 : Fin 6 -> Fin 4 := listToFin [0, 1, 0, 2, 3, 1]
     let w2 : Fin 6 -> Fin 4 := listToFin [0, 1, 2, 0, 3, 1]
     IsWeakKThueFin 3 w1 /\ Not (IsKThueFin 2 w1) /\ Not (IsKThueFin 3 w1) /\
     IsKThueFin 2 w2 /\ Not (IsWeakKThueFin 3 w2))
  -- Section 5 `pi(K)` upper bound on `Int`: `3` for `K subset {1}`, `2k` for `K subset [1, k]` (`k >= 2`).
  section5_piK_int_bounds :
    (forall K : Nat -> Prop, (forall j, K j -> j = 1) ->
      Exists fun f : Int -> Fin 3 => IsKSetNonrepInt K f) /\
    (forall (k : Nat) (K : Nat -> Prop), 2 <= k -> (forall j, K j -> 1 <= j /\ j <= k) ->
      Exists fun f : Int -> Fin (2 * k) => IsKSetNonrepInt K f)
  -- Complete errata, guards, and five negative controls (`NC1..NC5`).
  errata_and_guards : KranjcLMS15ErrataAndGuards

/-- Master unified atlas theorem establishing `KranjcLMS15Atlas`. -/
theorem kranjcLMS15_atlas : KranjcLMS15Atlas :=
  { section1_examples := And.intro section1_example_abdc_bc section1_example_abcadb
    section1_kPlusOne_bound := @kThue_kPlusOne_sym_len_le
    section1_twoThue_threeSym :=
      And.intro @twoThue_threeSym_len_le_five twoThue_threeSym_len_five_unique
    theorem3_2k_kThue := And.intro theorem3_kThue_2k_inf (fun k L hk => theorem3_kThue_2k_fin k L hk)
    lemma7_exceptions := lemma7_cyclic2Thue_exceptions
    lemma8_interleaving := @lemma8_interleave_thue
    lemma9_equal_endpoints := @lemma9_odd_equal_endpoints
    properties_1_and_2 := And.intro property1_tau2Of property2_tau2
    theorem10_linear_twoThue := theorem10_tau2_twoThue
    theorem13_cyclic_twoThue := @theorem13_cyclic2Thue
    section4_paths_totalThue := path_totalThue_exact
    corollary15_cycles_totalThue := corollary15_repaired
    section5_cyclic_threshold := section5_cyclic_twoKPlusOne_exact
    section5_cyclic_2kn := @section5_cyclic_2kn_of_cyclicThue
    section5_weak_kThue :=
      And.intro @isWeakKThueInf_two_iff
        (And.intro @isWeakKThueFin_two_iff
          (And.intro @isWeakKThueInf_iff_kSetNonrepNat weak3Thue_separates_from_2Thue_and_3Thue))
    section5_piK_int_bounds := section5_piK_upper_bound_int
    errata_and_guards := kranjcLMS15_errata_and_guards }

end PNP.KranjcLMS15KThueAtlas
