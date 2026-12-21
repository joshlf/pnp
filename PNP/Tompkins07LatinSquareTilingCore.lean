/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Garg21UniformMorphicWordsCore

/-!
# Latin Square Tilings, Period Lower Bound, and Decimation Commutation (Tompkins 2007, Core)

This module establishes the zero-Mathlib, zero-black-box tiling foundations for:
- C. Robinson Tompkins, *"Latin Square Thue-Morse Sequences are Overlap-Free"*,
  *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 9 (2007), pp. 239-246,
  `doi:10.46298/dmtcs.400`.

## Main Components

1. **Finite Permutations on `Fin n`:**
   - Pure-`Init` equivalence between injectivity, surjectivity, and bijectivity on `Fin n`
     (`fin_surj_of_inj`, `fin_inj_of_surj`, `fin_bij_of_inj`), together with a computable
     two-sided inverse (`finInv`) constructed directly over `List.finRange n`.
2. **Normalized Latin Squares (`2 <= n`) and Row/Column Permutations:**
   - `IsRowInjective`, `IsColInjective`, `IsLatinTable`, `IsNormalizedTable`, and
     `NormalizedLatinSquare n` (carrying `2 <= n` explicitly so every Latin square morphism is
     strictly growing and prolongable on every letter).
   - `rowPerm`, `colPerm`, their computable inverses (`rowPermInv`, `colPermInv`), and column
     permutation closure (`permuteCols`) for permutations fixing column `0`.
3. **Bridge to `Garg21.UniformMorphism`, Fixed Points, and Row Tilings (Section 2):**
   - `toUniformMorphism`, `latinWord`, `latinWord_step`, `latinWord_tile`, `latinWord_tile_inj`,
     `latinWord_tile_surj`, `latinWord_first_letter_subseq`, and inline proof that every infinite
     fixed point of a normalized Latin square morphism equals `latinWord L (w 0)`
     (`isFixedPoint_eq_latinWord`).
4. **Overlaps (`c x c x c`) and Full-Middle-Tile Period Lower Bound (`p >= n`):**
   - `HasOverlapAt`, `HasOverlap`, `IsOverlapFree`, `IsOverlapWord`, exact factor equivalence
     (`hasOverlapAt_iff_factor_cxcxc`, `hasOverlap_iff_isFactorOf_overlapWord`), and the sound
     full-middle-tile `T_{m_2}` proof of `overlap_period_ge_n` (`n <= p`), together with a
     minimal witness (`distinct_tiles_alone_not_period_ge_n`) showing why distinct tiles for `c`
     alone do not imply `p >= n`.
5. **Case 2 Decimation Commutation (`D_{(i,n)}(l^omega(t)) = pi_i(l^omega(t))`, Section 3.2):**
   - `decimate`, overlap preservation and reflection under injective letter recodings
     (`hasOverlapAt_comp_of_inj_iff`), exact commutation `decimate_latinWord_eq_colPerm`, and
     period division `decimate_overlap_of_dvd`.
-/

set_option autoImplicit false

namespace PNP.Tompkins07LatinSquareTilingCore

open PNP.Garg21UniformMorphicWordsCore

/-! ## Section 1: Finite Permutations and Computable Inverses on `Fin n` -/

/-- A function `f : Fin n -> Fin n` is injective. -/
def IsFinInjective {n : Nat} (f : Fin n -> Fin n) : Prop :=
  forall a b : Fin n, f a = f b -> a = b

/-- A function `f : Fin n -> Fin n` is surjective. -/
def IsFinSurjective {n : Nat} (f : Fin n -> Fin n) : Prop :=
  forall y : Fin n, Exists fun x : Fin n => f x = y

/-- A function `f : Fin n -> Fin n` is bijective (both injective and surjective). -/
def IsFinBijective {n : Nat} (f : Fin n -> Fin n) : Prop :=
  IsFinInjective f /\ IsFinSurjective f

/-- Mapping an injective function over a duplicate-free list yields a duplicate-free list. -/
theorem nodup_map_of_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a b, f a = f b -> a = b) :
    forall L : List alpha, L.Nodup -> (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine And.intro ?_ (nodup_map_of_inj hinj as hcons.2)
    intro hmem
    cases List.mem_map.mp hmem with
    | intro x hx =>
      have hxa : x = a := hinj x a hx.2
      subst hxa
      exact hcons.1 hx.1

/-- `List.finRange n` is duplicate-free. -/
theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine And.intro ?_ (nodup_map_of_inj (fun a b h => Fin.succ_inj.mp h) (List.finRange n) ih)
    intro hmem
    cases List.mem_map.mp hmem with
    | intro x hx =>
      have hval := congrArg Fin.val hx.2
      simp only [Fin.val_succ, Fin.val_zero] at hval
      omega

/-- Every injective endofunction on `Fin n` is surjective. -/
theorem fin_surj_of_inj {n : Nat} {f : Fin n -> Fin n} (hinj : IsFinInjective f) :
    IsFinSurjective f := by
  intro y
  let imgs : List (Fin n) := (List.finRange n).map f
  have hnd : imgs.Nodup := nodup_map_of_inj hinj (List.finRange n) (nodup_finRange n)
  by_cases hmem : Membership.mem imgs y
  . cases List.mem_map.mp hmem with
    | intro x hx => exact Exists.intro x hx.2
  . exfalso
    have hnd' : (y :: imgs).Nodup := List.nodup_cons.mpr (And.intro hmem hnd)
    have hsub : forall z, Membership.mem (y :: imgs) z -> Membership.mem (List.finRange n) z :=
      fun z _ => List.mem_finRange z
    have hle := nodup_length_le_of_subset hnd' hsub
    simp only [imgs, List.length_cons, List.length_map, List.length_finRange] at hle
    omega

/-- Every surjective endofunction on `Fin n` is injective. -/
theorem fin_inj_of_surj {n : Nat} {f : Fin n -> Fin n} (hsurj : IsFinSurjective f) :
    IsFinInjective f := by
  intro a b hab
  have hsurjList : forall y, Membership.mem (List.finRange n) y ->
      Exists fun x => Membership.mem (List.finRange n) x /\ f x = y := by
    intro y _
    cases hsurj y with
    | intro x hx => exact Exists.intro x (And.intro (List.mem_finRange x) hx)
  exact inj_of_surj_nodup_eq_length (nodup_finRange n) rfl hsurjList a b
    (List.mem_finRange a) (List.mem_finRange b) hab

/-- Every injective endofunction on `Fin n` is bijective. -/
theorem fin_bij_of_inj {n : Nat} {f : Fin n -> Fin n} (hinj : IsFinInjective f) :
    IsFinBijective f :=
  And.intro hinj (fin_surj_of_inj hinj)

/-- Linear scan through a list of `Fin n` elements searching for a preimage of `y` under `f`. -/
def findPreimageInList {n : Nat} (f : Fin n -> Fin n) (y : Fin n) :
    List (Fin n) -> Option (Fin n)
  | [] => none
  | x :: xs => if f x = y then some x else findPreimageInList f y xs

/-- If `findPreimageInList f y L = some x`, then `f x = y`. -/
theorem findPreimageInList_some {n : Nat} (f : Fin n -> Fin n) (y x : Fin n) :
    forall L : List (Fin n), findPreimageInList f y L = some x -> f x = y
  | [], h => by cases h
  | a :: as, h => by
    simp only [findPreimageInList] at h
    by_cases hfa : f a = y
    . simp only [hfa, ite_true] at h
      have hax : a = x := Option.some.inj h
      subst hax
      exact hfa
    . simp only [hfa, ite_false] at h
      exact findPreimageInList_some f y x as h

/-- If `L` contains a preimage of `y` under `f`, then `findPreimageInList f y L` is not `none`. -/
theorem findPreimageInList_ne_none {n : Nat} (f : Fin n -> Fin n) (y x : Fin n) :
    forall L : List (Fin n), Membership.mem L x -> f x = y ->
      Ne (findPreimageInList f y L) none
  | [], hmem, _ => by cases hmem
  | a :: as, hmem, hfx => by
    simp only [findPreimageInList]
    by_cases hfa : f a = y
    . simp only [hfa, ite_true]
      intro hc
      cases hc
    . simp only [hfa, ite_false]
      cases List.mem_cons.mp hmem with
      | inl hxa =>
        subst hxa
        exact absurd hfx hfa
      | inr htail => exact findPreimageInList_ne_none f y x as htail hfx

/-- Helper: `findPreimageInList f y (List.finRange n)` returns `some x` whenever `f` is injective. -/
private theorem findPreimageInList_finRange_isSome {n : Nat} (f : Fin n -> Fin n)
    (hinj : IsFinInjective f) (y : Fin n) :
    (findPreimageInList f y (List.finRange n)).isSome = true := by
  cases hres : findPreimageInList f y (List.finRange n) with
  | some _ => rfl
  | none =>
    exfalso
    cases fin_surj_of_inj hinj y with
    | intro x hx =>
      exact findPreimageInList_ne_none f y x (List.finRange n) (List.mem_finRange x) hx hres

/-- Computable two-sided inverse of an injective function `f : Fin n -> Fin n`. -/
def finInv {n : Nat} (f : Fin n -> Fin n) (hinj : IsFinInjective f) (y : Fin n) : Fin n :=
  (findPreimageInList f y (List.finRange n)).get (findPreimageInList_finRange_isSome f hinj y)

/-- Right inverse law: `f (finInv f hinj y) = y`. -/
theorem finInv_right {n : Nat} (f : Fin n -> Fin n) (hinj : IsFinInjective f) (y : Fin n) :
    f (finInv f hinj y) = y := by
  unfold finInv
  have hsome : Exists fun x => findPreimageInList f y (List.finRange n) = some x := by
    cases hres : findPreimageInList f y (List.finRange n) with
    | some x => exact Exists.intro x rfl
    | none =>
      exfalso
      cases fin_surj_of_inj hinj y with
      | intro x hx =>
        exact findPreimageInList_ne_none f y x (List.finRange n) (List.mem_finRange x) hx hres
  cases hsome with
  | intro x hx =>
    simp only [hx, Option.get_some]
    exact findPreimageInList_some f y x (List.finRange n) hx

/-- Left inverse law: `finInv f hinj (f x) = x`. -/
theorem finInv_left {n : Nat} (f : Fin n -> Fin n) (hinj : IsFinInjective f) (x : Fin n) :
    finInv f hinj (f x) = x :=
  hinj _ _ (finInv_right f hinj (f x))

/-- The computable inverse `finInv f hinj` is itself injective. -/
theorem finInv_inj {n : Nat} (f : Fin n -> Fin n) (hinj : IsFinInjective f) :
    IsFinInjective (finInv f hinj) := by
  intro y1 y2 h
  have h1 := congrArg f h
  rw [finInv_right f hinj y1, finInv_right f hinj y2] at h1
  exact h1

/-! ## Section 2: Latin Squares, Normalization, and Row/Column Permutations -/

/-- Every row of an `n x n` table `entry` is injective (hence a permutation of `Fin n`). -/
def IsRowInjective {n : Nat} (entry : Fin n -> Fin n -> Fin n) : Prop :=
  forall i : Fin n, IsFinInjective (fun c => entry i c)

/-- Every column of an `n x n` table `entry` is injective (hence a permutation of `Fin n`). -/
def IsColInjective {n : Nat} (entry : Fin n -> Fin n -> Fin n) : Prop :=
  forall j : Fin n, IsFinInjective (fun r => entry r j)

/-- An `n x n` table is a Latin square when every row and every column is a permutation. -/
def IsLatinTable {n : Nat} (entry : Fin n -> Fin n -> Fin n) : Prop :=
  IsRowInjective entry /\ IsColInjective entry

/-- An `n x n` table (`0 < n`) is first-column normalized when column `0` is `(0, 1, ..., n - 1)`. -/
def IsNormalizedTable {n : Nat} (hn : 0 < n) (entry : Fin n -> Fin n -> Fin n) : Prop :=
  forall i : Fin n, entry i (Fin.mk 0 hn) = i

/-- A normalized Latin square of order `n >= 2` whose first column retains the natural order
`(0, 1, ..., n - 1)`. The explicit precondition `2 <= n` ensures the induced `n`-uniform
morphism is strictly growing and satisfies strict period contraction under decimation. -/
structure NormalizedLatinSquare (n : Nat) where
  -- Order lower bound `2 <= n` required for strictly growing prolongable morphisms.
  hn : 2 <= n
  -- Matrix entry `entry r c` at row `r` and column `c`.
  entry : Fin n -> Fin n -> Fin n
  -- First-column normalization: column `0` retains the natural order `entry i 0 = i`.
  firstCol : forall i : Fin n, entry i (Fin.mk 0 (Nat.lt_of_lt_of_le (by omega) hn)) = i
  -- Row Latin condition: each letter occurs at most once (hence exactly once) in each row.
  rowInj : IsRowInjective entry
  -- Column Latin condition: each letter occurs at most once (hence exactly once) in each column.
  colInj : IsColInjective entry

/-- Positivity `0 < n` derived from `L.hn : 2 <= n`. -/
theorem NormalizedLatinSquare.pos {n : Nat} (L : NormalizedLatinSquare n) : 0 < n := by
  have h := L.hn
  omega

/-- Every `NormalizedLatinSquare n` satisfies `IsLatinTable L.entry`. -/
theorem NormalizedLatinSquare.isLatin {n : Nat} (L : NormalizedLatinSquare n) :
    IsLatinTable L.entry :=
  And.intro L.rowInj L.colInj

/-- Every `NormalizedLatinSquare n` satisfies `IsNormalizedTable L.pos L.entry`. -/
theorem NormalizedLatinSquare.isNormalized {n : Nat} (L : NormalizedLatinSquare n) :
    IsNormalizedTable L.pos L.entry :=
  fun i => L.firstCol i

/-- The `t`-th row map `c |-> L.entry t c` of a normalized Latin square `L`. -/
def NormalizedLatinSquare.rowPerm {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    Fin n -> Fin n :=
  fun c => L.entry t c

/-- The `c`-th column map `pi_c : t |-> L.entry t c` of a normalized Latin square `L`
(mapping each first-column letter `t` to the `c`-th letter of its row, Section 3.2). -/
def NormalizedLatinSquare.colPerm {n : Nat} (L : NormalizedLatinSquare n) (c : Fin n) :
    Fin n -> Fin n :=
  fun t => L.entry t c

/-- Each row map `L.rowPerm t` is injective. -/
theorem NormalizedLatinSquare.rowPerm_inj {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    IsFinInjective (L.rowPerm t) :=
  L.rowInj t

/-- Each row map `L.rowPerm t` is surjective. -/
theorem NormalizedLatinSquare.rowPerm_surj {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    IsFinSurjective (L.rowPerm t) :=
  fin_surj_of_inj (L.rowPerm_inj t)

/-- Each row map `L.rowPerm t` is bijective. -/
theorem NormalizedLatinSquare.rowPerm_bij {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    IsFinBijective (L.rowPerm t) :=
  fin_bij_of_inj (L.rowPerm_inj t)

/-- Computable inverse of the `t`-th row permutation `L.rowPerm t`. -/
def NormalizedLatinSquare.rowPermInv {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    Fin n -> Fin n :=
  finInv (L.rowPerm t) (L.rowPerm_inj t)

/-- Right inverse identity for `L.rowPermInv t`. -/
theorem NormalizedLatinSquare.rowPerm_right_inv {n : Nat} (L : NormalizedLatinSquare n)
    (t x : Fin n) : L.rowPerm t (L.rowPermInv t x) = x :=
  finInv_right (L.rowPerm t) (L.rowPerm_inj t) x

/-- Left inverse identity for `L.rowPermInv t`. -/
theorem NormalizedLatinSquare.rowPerm_left_inv {n : Nat} (L : NormalizedLatinSquare n)
    (t c : Fin n) : L.rowPermInv t (L.rowPerm t c) = c :=
  finInv_left (L.rowPerm t) (L.rowPerm_inj t) c

/-- Each column map `L.colPerm c` is injective. -/
theorem NormalizedLatinSquare.colPerm_inj {n : Nat} (L : NormalizedLatinSquare n) (c : Fin n) :
    IsFinInjective (L.colPerm c) :=
  L.colInj c

/-- Each column map `L.colPerm c` is surjective. -/
theorem NormalizedLatinSquare.colPerm_surj {n : Nat} (L : NormalizedLatinSquare n) (c : Fin n) :
    IsFinSurjective (L.colPerm c) :=
  fin_surj_of_inj (L.colPerm_inj c)

/-- Each column map `L.colPerm c` is bijective (`pi_c in S_n`). -/
theorem NormalizedLatinSquare.colPerm_bij {n : Nat} (L : NormalizedLatinSquare n) (c : Fin n) :
    IsFinBijective (L.colPerm c) :=
  fin_bij_of_inj (L.colPerm_inj c)

/-- Computable inverse of the `c`-th column permutation `L.colPerm c`. -/
def NormalizedLatinSquare.colPermInv {n : Nat} (L : NormalizedLatinSquare n) (c : Fin n) :
    Fin n -> Fin n :=
  finInv (L.colPerm c) (L.colPerm_inj c)

/-- Right inverse identity for `L.colPermInv c`. -/
theorem NormalizedLatinSquare.colPerm_right_inv {n : Nat} (L : NormalizedLatinSquare n)
    (c x : Fin n) : L.colPerm c (L.colPermInv c x) = x :=
  finInv_right (L.colPerm c) (L.colPerm_inj c) x

/-- Left inverse identity for `L.colPermInv c`. -/
theorem NormalizedLatinSquare.colPerm_left_inv {n : Nat} (L : NormalizedLatinSquare n)
    (c t : Fin n) : L.colPermInv c (L.colPerm c t) = t :=
  finInv_left (L.colPerm c) (L.colPerm_inj c) t

/-- Column `0` permutation `L.colPerm 0` is the identity map. -/
theorem NormalizedLatinSquare.colPerm_zero {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    L.colPerm (Fin.mk 0 L.pos) t = t :=
  L.firstCol t

/-- The `t`-th row of `L` as a length-`n` list `L_t` (a single tile). -/
def NormalizedLatinSquare.rowList {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    List (Fin n) :=
  List.ofFn (L.rowPerm t)

/-- Length of `L.rowList t` is `n`. -/
theorem NormalizedLatinSquare.rowList_length {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    (L.rowList t).length = n := by
  simp [rowList]

/-- Indexing into `L.rowList t` reads `L.entry t (Fin.mk k _)`. -/
theorem NormalizedLatinSquare.rowList_getElem {n : Nat} (L : NormalizedLatinSquare n)
    (t : Fin n) (k : Nat) (hk : k < (L.rowList t).length) :
    (L.rowList t)[k]'hk = L.entry t (Fin.mk k (by simpa [rowList] using hk)) := by
  simp [rowList, rowPerm]

/-- Every row list `L.rowList t` is duplicate-free. -/
theorem NormalizedLatinSquare.rowList_nodup {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    (L.rowList t).Nodup := by
  have heq : L.rowList t = (List.finRange n).map (L.rowPerm t) := by
    apply List.ext_getElem
    . simp [rowList]
    . intro k h1 h2
      simp [rowList]
  rw [heq]
  exact nodup_map_of_inj (L.rowPerm_inj t) (List.finRange n) (nodup_finRange n)

/-- Every letter `x : Fin n` occurs in every row list `L.rowList t`. -/
theorem NormalizedLatinSquare.mem_rowList {n : Nat} (L : NormalizedLatinSquare n)
    (t x : Fin n) : Membership.mem (L.rowList t) x := by
  cases L.rowPerm_surj t x with
  | intro c hc =>
    rw [rowList, List.mem_ofFn]
    exact Exists.intro c hc

/-- Permuting the columns of a normalized Latin square by an injective map fixing column `0`
produces another normalized Latin square (used for Frid's column-permuted `Z/nZ` tables). -/
def NormalizedLatinSquare.permuteCols {n : Nat} (L : NormalizedLatinSquare n)
    (sigma : Fin n -> Fin n) (hinj : IsFinInjective sigma)
    (h0 : sigma (Fin.mk 0 L.pos) = Fin.mk 0 L.pos) : NormalizedLatinSquare n where
  hn := L.hn
  entry := fun r c => L.entry r (sigma c)
  firstCol := fun i => by
    change L.entry i (sigma (Fin.mk 0 L.pos)) = i
    rw [h0]
    exact L.firstCol i
  rowInj := fun i c1 c2 h => hinj c1 c2 (L.rowInj i (sigma c1) (sigma c2) h)
  colInj := fun j r1 r2 h => L.colInj (sigma j) r1 r2 h

/-! ## Section 3: Bridge to `Garg21.UniformMorphism`, Fixed Points, and Tilings -/

/-- The `n`-uniform morphism `l(t) = L_t` induced by a normalized Latin square `L`. -/
def NormalizedLatinSquare.toUniformMorphism {n : Nat} (L : NormalizedLatinSquare n) :
    UniformMorphism n n where
  img := L.entry

/-- Every letter `t : Fin n` is prolongable for `L.toUniformMorphism` by first-column normalization. -/
theorem NormalizedLatinSquare.toUniformMorphism_prolongable {n : Nat}
    (L : NormalizedLatinSquare n) (t : Fin n) :
    IsProlongableOn L.toUniformMorphism L.pos t :=
  L.firstCol t

/-- Every normalized Latin square morphism is injective on letters. -/
theorem NormalizedLatinSquare.toUniformMorphism_injective {n : Nat}
    (L : NormalizedLatinSquare n) :
    IsInjectiveMorphism L.toUniformMorphism := by
  intro a b hab
  have h0 := hab (Fin.mk 0 L.pos)
  simp only [toUniformMorphism] at h0
  rw [L.firstCol a, L.firstCol b] at h0
  exact h0

/-- The Latin square Thue-Morse sequence `l^omega(t)` built via `Garg21.morphicWord`. -/
def latinWord {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) : Nat -> Fin n :=
  morphicWord L.toUniformMorphism L.hn t

/-- Initial letter identity: `latinWord L t 0 = t`. -/
theorem latinWord_zero {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    latinWord L t 0 = t :=
  morphicWord_zero L.toUniformMorphism L.hn t

/-- Fundamental tiling law: position `m * n + r` (`r < n`) lies in tile `T_m = L_{w_m}` at offset `r`. -/
theorem latinWord_step {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n)
    (m r : Nat) (hr : r < n) :
    latinWord L t (m * n + r) = L.entry (latinWord L t m) (Fin.mk r hr) :=
  morphicWord_step L.toUniformMorphism L.hn t (L.toUniformMorphism_prolongable t) m r hr

/-- Division-remainder form of the tiling law for arbitrary index `j : Nat`. -/
theorem latinWord_div_mod {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) (j : Nat) :
    latinWord L t j = L.entry (latinWord L t (j / n)) (Fin.mk (j % n) (Nat.mod_lt j L.pos)) := by
  have hdm : (j / n) * n + j % n = j := by
    have h := Nat.div_add_mod j n
    rw [Nat.mul_comm] at h
    exact h
  have hstep := latinWord_step L t (j / n) (j % n) (Nat.mod_lt j L.pos)
  rw [hdm] at hstep
  exact hstep

/-- Every length-`n` tile `factor (latinWord L t) (m * n) n` equals row `L_{w_m}`. -/
theorem latinWord_tile {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) (m : Nat) :
    factor (latinWord L t) (m * n) n = L.rowList (latinWord L t m) := by
  apply List.ext_getElem
  . rw [factor_length, L.rowList_length]
  . intro k h1 h2
    have hk : k < n := by rw [factor_length] at h1; exact h1
    rw [factor_getElem, L.rowList_getElem, latinWord_step L t m k hk]

/-- Distinct offsets within a single tile `T_m` carry distinct letters (`rowInj` on tiles). -/
theorem latinWord_tile_inj {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n)
    (m u v : Nat) (hu : u < n) (hv : v < n)
    (heq : latinWord L t (m * n + u) = latinWord L t (m * n + v)) : u = v := by
  rw [latinWord_step L t m u hu, latinWord_step L t m v hv] at heq
  exact congrArg Fin.val (L.rowInj (latinWord L t m) (Fin.mk u hu) (Fin.mk v hv) heq)

/-- Every letter `x : Fin n` occurs in every tile `T_m` (`rowSurj` on tiles). -/
theorem latinWord_tile_surj {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n)
    (m : Nat) (x : Fin n) :
    Exists fun u => u < n /\ latinWord L t (m * n + u) = x := by
  cases L.rowPerm_surj (latinWord L t m) x with
  | intro c hc =>
    refine Exists.intro c.val (And.intro c.isLt ?_)
    rw [latinWord_step L t m c.val c.isLt]
    exact hc

/-- Taking the first letter of each tile recovers the original sequence: `w (m * n) = w m`. -/
theorem latinWord_first_letter_subseq {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n)
    (m : Nat) : latinWord L t (m * n) = latinWord L t m := by
  have h := latinWord_step L t m 0 L.pos
  rw [Nat.add_zero] at h
  rw [h, L.firstCol]

/-- An infinite word `w : Nat -> Fin n` is a fixed point of an `n x n` table morphism `entry`
when `w (q * n + r) = entry (w q) r` for all `q : Nat` and `r : Fin n`. -/
def IsFixedPointOf {n : Nat} (entry : Fin n -> Fin n -> Fin n) (w : Nat -> Fin n) : Prop :=
  forall q : Nat, forall r : Fin n, w (q * n + r.val) = entry (w q) r

/-- Every `latinWord L t` is a fixed point of `L.entry`. -/
theorem latinWord_isFixedPoint {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n) :
    IsFixedPointOf L.entry (latinWord L t) :=
  fun q r => latinWord_step L t q r.val r.isLt

/-- Every fixed point `w` of a normalized Latin square morphism `L` is of the form `l^omega(w 0)`
(Section 2, equation (2), proved inline by strong induction on index `j`). -/
theorem isFixedPoint_eq_latinWord {n : Nat} (L : NormalizedLatinSquare n)
    (w : Nat -> Fin n) (hfp : IsFixedPointOf L.entry w) :
    forall j : Nat, w j = latinWord L (w 0) j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j = 0
    . subst hj
      rw [latinWord_zero]
    . have hpos : 0 < n := L.pos
      have hdiv_lt : j / n < j := by
        have hn2 : 2 <= n := L.hn
        have hmul : (j / n) * n <= j := by
          have h := Nat.div_add_mod j n
          rw [Nat.mul_comm] at h
          omega
        have h2 : (j / n) * 2 <= (j / n) * n := Nat.mul_le_mul_left (j / n) hn2
        omega
      have hdm : (j / n) * n + j % n = j := by
        have h := Nat.div_add_mod j n
        rw [Nat.mul_comm] at h
        exact h
      have hrem : j % n < n := Nat.mod_lt j hpos
      have hw : w j = L.entry (w (j / n)) (Fin.mk (j % n) hrem) := by
        have hstep := hfp (j / n) (Fin.mk (j % n) hrem)
        simpa only [hdm] using hstep
      rw [hw, ih (j / n) hdiv_lt]
      exact (latinWord_div_mod L (w 0) j).symm

/-- Applying `L.toUniformMorphism` once to a factor of `latinWord L t` produces the exact
aligned length-`len * n` factor (equation `l(l^omega(t)) = l^omega(t)` on finite factors). -/
theorem latinWord_apply_factor {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n)
    (q len : Nat) :
    factor (latinWord L t) (q * n) (len * n) =
      applyWord L.toUniformMorphism (factor (latinWord L t) q len) := by
  have h := morphicWord_iter_factor L.toUniformMorphism L.hn t
    (L.toUniformMorphism_prolongable t) 1 q len
  simpa only [Nat.pow_one, iterApply, latinWord] using h

/-- Iterated block alignment for `latinWord L t`: aligned length-`n^k` blocks equal `l^k(w q)`. -/
theorem latinWord_iter_block {n : Nat} (L : NormalizedLatinSquare n) (t : Fin n)
    (k q : Nat) :
    factor (latinWord L t) (q * n ^ k) (n ^ k) =
      iterApply L.toUniformMorphism k [latinWord L t q] :=
  morphicWord_iter_block L.toUniformMorphism L.hn t (L.toUniformMorphism_prolongable t) k q

/-! ## Section 4: Overlaps (`c x c x c`) and Full-Middle-Tile Period Lower Bound -/

/-- An infinite word `w` has an overlap of period `p = |cx| >= 1` starting at index `start`
when `w (start + t) = w (start + p + t)` for all `0 <= t <= p` (representing `c x c x c`). -/
def HasOverlapAt {alpha : Type} (w : Nat -> alpha) (start p : Nat) : Prop :=
  0 < p /\ forall t : Nat, t <= p -> w (start + t) = w (start + p + t)

/-- An infinite word `w` contains an overlap at some start index and positive period. -/
def HasOverlap {alpha : Type} (w : Nat -> alpha) : Prop :=
  Exists fun start => Exists fun p => HasOverlapAt w start p

/-- An infinite word `w` is overlap-free when it contains no overlap. -/
def IsOverlapFree {alpha : Type} (w : Nat -> alpha) : Prop :=
  Not (HasOverlap w)

/-- A finite word `u` is an overlap word when it has the form `c x c x c` for a letter `c`
and a possibly empty finite word `x`. -/
def IsOverlapWord {alpha : Type} (u : List alpha) : Prop :=
  Exists fun c => Exists fun x => u = [c] ++ x ++ [c] ++ x ++ [c]

/-- Convenience reindexing of `HasOverlapAt`: every index `idx` in `[start, start + p]` satisfies
`w idx = w (idx + p)`. -/
theorem hasOverlapAt_between {alpha : Type} {w : Nat -> alpha} {start p : Nat}
    (hov : HasOverlapAt w start p) {idx : Nat} (hlo : start <= idx) (hhi : idx <= start + p) :
    w idx = w (idx + p) := by
  have ht : idx - start <= p := by omega
  have heq := hov.2 (idx - start) ht
  have h1 : start + (idx - start) = idx := by omega
  have h2 : start + p + (idx - start) = idx + p := by omega
  rw [h1, h2] at heq
  exact heq

/-- The three `c` positions of an overlap satisfy `w start = w (start + p) = w (start + 2 * p)`. -/
theorem hasOverlapAt_endpoints {alpha : Type} {w : Nat -> alpha} {start p : Nat}
    (hov : HasOverlapAt w start p) :
    w start = w (start + p) /\ w (start + p) = w (start + 2 * p) := by
  have h0 := hov.2 0 (Nat.zero_le p)
  have hp := hov.2 p (Nat.le_refl p)
  have h2p : start + p + p = start + 2 * p := by omega
  rw [Nat.add_zero] at h0
  rw [h2p] at hp
  exact And.intro h0 hp

/-- Exact equivalence between `HasOverlapAt w start p` and occurrence of `c x c x c` as a factor
of length `2 * p + 1` at `start` with `|cx| = p`. -/
theorem hasOverlapAt_iff_factor_cxcxc {alpha : Type} (w : Nat -> alpha) (start p : Nat) :
    HasOverlapAt w start p <->
      Exists fun c : alpha => Exists fun x : List alpha =>
        x.length + 1 = p /\ factor w start (2 * p + 1) = [c] ++ x ++ [c] ++ x ++ [c] := by
  constructor
  . intro hov
    refine Exists.intro (w start) (Exists.intro (factor w (start + 1) (p - 1)) (And.intro ?_ ?_))
    . rw [factor_length]
      have hp := hov.1
      omega
    . have hlenR : ([w start] ++ factor w (start + 1) (p - 1) ++ [w start] ++
          factor w (start + 1) (p - 1) ++ [w start]).length = 2 * p + 1 := by
        simp only [List.length_append, List.length_singleton, factor_length]
        have hp := hov.1
        omega
      have hdecomp : factor w start (2 * p + 1) =
          factor w start 1 ++ factor w (start + 1) (p - 1) ++
          factor w (start + p) 1 ++ factor w (start + p + 1) (p - 1) ++
          factor w (start + 2 * p) 1 := by
        have hp := hov.1
        have h1 : 2 * p + 1 = (1 + (p - 1) + 1 + (p - 1)) + 1 := by omega
        rw [h1, factor_append, factor_append, factor_append, factor_append]
        have ha : start + 1 + (p - 1) = start + p := by omega
        have hb : start + (1 + (p - 1)) = start + p := by omega
        have hc : start + (1 + (p - 1) + 1) = start + p + 1 := by omega
        have hd : start + (1 + (p - 1) + 1 + (p - 1)) = start + 2 * p := by omega
        rw [hb, hc, hd]
      rw [hdecomp]
      have hend := hasOverlapAt_endpoints hov
      have hf1 : factor w start 1 = [w start] := rfl
      have hf2 : factor w (start + p) 1 = [w start] := by
        change [w (start + p)] = [w start]
        rw [hend.1]
      have hf3 : factor w (start + 2 * p) 1 = [w start] := by
        change [w (start + 2 * p)] = [w start]
        rw [<- hend.2, hend.1]
      have hfx : factor w (start + p + 1) (p - 1) = factor w (start + 1) (p - 1) := by
        rw [factor_eq_iff]
        intro t ht
        have hstep := hov.2 (1 + t) (by omega)
        have hL : start + (1 + t) = start + 1 + t := by omega
        have hR : start + p + (1 + t) = start + p + 1 + t := by omega
        rw [hL, hR] at hstep
        exact hstep.symm
      rw [hf1, hf2, hf3, hfx]
  . intro h
    cases h with
    | intro c hcx =>
      cases hcx with
      | intro x hx =>
        have hp : 0 < p := by omega
        refine And.intro hp ?_
        intro t ht
        have hlen : ([c] ++ x ++ [c] ++ x ++ [c]).length = 2 * p + 1 := by
          simp only [List.length_append, List.length_singleton]
          omega
        have ht1 : t < (factor w start (2 * p + 1)).length := by
          rw [factor_length]; omega
        have ht2 : p + t < (factor w start (2 * p + 1)).length := by
          rw [factor_length]; omega
        have hw1 : w (start + t) = (factor w start (2 * p + 1))[t]'ht1 :=
          (factor_getElem w start (2 * p + 1) t ht1).symm
        have hw2 : w (start + p + t) = (factor w start (2 * p + 1))[p + t]'ht2 := by
          have hadd : start + (p + t) = start + p + t := by omega
          rw [<- hadd]
          exact (factor_getElem w start (2 * p + 1) (p + t) ht2).symm
        rw [hw1, hw2]
        let cx : List alpha := c :: x
        have hcx_len : cx.length = p := by simp only [cx, List.length_cons]; omega
        have hshape : [c] ++ x ++ [c] ++ x ++ [c] = cx ++ (cx ++ [c]) := by
          simp only [cx, List.singleton_append, List.append_assoc]
        have hfac : factor w start (2 * p + 1) = cx ++ (cx ++ [c]) := by
          rw [hx.2, hshape]
        have ht1' : t < (cx ++ (cx ++ [c])).length := by rw [<- hfac]; exact ht1
        have ht2' : p + t < (cx ++ (cx ++ [c])).length := by rw [<- hfac]; exact ht2
        have heq1 : (factor w start (2 * p + 1))[t]'ht1 = (cx ++ (cx ++ [c]))[t]'ht1' := by
          simp only [hfac]
        have heq2 : (factor w start (2 * p + 1))[p + t]'ht2 = (cx ++ (cx ++ [c]))[p + t]'ht2' := by
          simp only [hfac]
        rw [heq1, heq2]
        by_cases hlt : t < p
        . have hlt' : t < cx.length := by omega
          have hge' : cx.length <= p + t := by omega
          have hlt2 : p + t - cx.length < cx.length := by omega
          rw [List.getElem_append_left hlt', List.getElem_append_right hge',
            List.getElem_append_left hlt2]
          congr 1
          omega
        . have htp : t = p := by omega
          have hge1 : cx.length <= t := by omega
          have hlt1 : t - cx.length < cx.length := by omega
          have hge2 : cx.length <= p + t := by omega
          have hge3 : cx.length <= p + t - cx.length := by omega
          rw [List.getElem_append_right hge1, List.getElem_append_left hlt1,
            List.getElem_append_right hge2, List.getElem_append_right hge3]
          have hz1 : t - cx.length = 0 := by omega
          have hz2 : p + t - cx.length - cx.length = 0 := by omega
          simp only [hz1, hz2, cx, List.getElem_cons_zero]

/-- Exact equivalence between `HasOverlap w` and `w` containing an overlap word `c x c x c`
as a factor (`Garg21.IsFactorOf`). -/
theorem hasOverlap_iff_isFactorOf_overlapWord {alpha : Type} (w : Nat -> alpha) :
    HasOverlap w <-> Exists fun u : List alpha => IsOverlapWord u /\ IsFactorOf u w := by
  constructor
  . intro h
    cases h with
    | intro start hs =>
      cases hs with
      | intro p hov =>
        cases (hasOverlapAt_iff_factor_cxcxc w start p).mp hov with
        | intro c hcx =>
          cases hcx with
          | intro x hx =>
            let u : List alpha := [c] ++ x ++ [c] ++ x ++ [c]
            have hulen : u.length = 2 * p + 1 := by
              simp only [u, List.length_append, List.length_singleton]
              omega
            refine Exists.intro u (And.intro (Exists.intro c (Exists.intro x rfl)) ?_)
            refine Exists.intro start ?_
            rw [hulen]
            exact hx.2
  . intro h
    cases h with
    | intro u hu =>
      cases hu.1 with
      | intro c hcx =>
        cases hcx with
        | intro x hux =>
          cases hu.2 with
          | intro start hfac =>
            let p : Nat := x.length + 1
            have hulen : u.length = 2 * p + 1 := by
              rw [hux]
              simp only [p, List.length_append, List.length_singleton]
              omega
            rw [hulen, hux] at hfac
            exact Exists.intro start (Exists.intro p
              ((hasOverlapAt_iff_factor_cxcxc w start p).mpr
                (Exists.intro c (Exists.intro x (And.intro rfl hfac)))))

/-- No two of the three copies of `c` in an overlap of `latinWord L t0` can occupy the same tile:
`j1 / n < (j1 + p) / n < (j1 + 2 * p) / n`. -/
theorem hasOverlapAt_distinct_tiles {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) :
    j1 / n < (j1 + p) / n /\ (j1 + p) / n < (j1 + 2 * p) / n := by
  have hp : 0 < p := hov.1
  have hend := hasOverlapAt_endpoints hov
  have h1 : j1 / n < (j1 + p) / n := by
    have hle : j1 / n <= (j1 + p) / n := Nat.div_le_div_right (by omega)
    by_cases heq : j1 / n = (j1 + p) / n
    . exfalso
      have hdm1 : (j1 / n) * n + j1 % n = j1 := by
        have h := Nat.div_add_mod j1 n; rw [Nat.mul_comm] at h; exact h
      have hdm2 : ((j1 + p) / n) * n + (j1 + p) % n = j1 + p := by
        have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
      rw [<- heq] at hdm2
      have hweq : latinWord L t0 ((j1 / n) * n + j1 % n) =
          latinWord L t0 ((j1 / n) * n + (j1 + p) % n) := by
        rw [hdm1, hdm2]
        exact hend.1
      have hmod := latinWord_tile_inj L t0 (j1 / n) (j1 % n) ((j1 + p) % n)
        (Nat.mod_lt j1 L.pos) (Nat.mod_lt (j1 + p) L.pos) hweq
      omega
    . omega
  have h2 : (j1 + p) / n < (j1 + 2 * p) / n := by
    have hle : (j1 + p) / n <= (j1 + 2 * p) / n := Nat.div_le_div_right (by omega)
    by_cases heq : (j1 + p) / n = (j1 + 2 * p) / n
    . exfalso
      have hdm1 : ((j1 + p) / n) * n + (j1 + p) % n = j1 + p := by
        have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
      have hdm2 : ((j1 + 2 * p) / n) * n + (j1 + 2 * p) % n = j1 + 2 * p := by
        have h := Nat.div_add_mod (j1 + 2 * p) n; rw [Nat.mul_comm] at h; exact h
      rw [<- heq] at hdm2
      have hweq : latinWord L t0 (((j1 + p) / n) * n + (j1 + p) % n) =
          latinWord L t0 (((j1 + p) / n) * n + (j1 + 2 * p) % n) := by
        rw [hdm1, hdm2]
        exact hend.2
      have hmod := latinWord_tile_inj L t0 ((j1 + p) / n) ((j1 + p) % n) ((j1 + 2 * p) % n)
        (Nat.mod_lt (j1 + p) L.pos) (Nat.mod_lt (j1 + 2 * p) L.pos) hweq
      omega
    . omega
  exact And.intro h1 h2

/-- Sound full-middle-tile period lower bound (`|cx| >= n`): every overlap in `latinWord L t0`
has period `p >= n`.

Rather than relying solely on distinct tiles for the three copies of `c`, the proof evaluates
the overlap at the left boundary `k = m2 * n` of the middle tile `T_{m2}` (where `m2 = (j1 + p) / n`):
since `m1 < m2`, we have `j1 < k <= j2`, so if `p < n` then `k + p = m2 * n + p` also lies in
`T_{m2}` and `w k = w (k + p)` contradicts row injectivity of `T_{m2}`. -/
theorem overlap_period_ge_n {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    {j1 p : Nat} (hov : HasOverlapAt (latinWord L t0) j1 p) : n <= p := by
  apply Classical.byContradiction
  intro hlt
  have hpn : p < n := by omega
  have hp0 : 0 < p := hov.1
  have htiles := hasOverlapAt_distinct_tiles L t0 hov
  let m1 : Nat := j1 / n
  let m2 : Nat := (j1 + p) / n
  have hm12 : m1 + 1 <= m2 := htiles.1
  have hj1_lt_k : j1 < m2 * n := by
    have hdm1 : m1 * n + j1 % n = j1 := by
      have h := Nat.div_add_mod j1 n; rw [Nat.mul_comm] at h; exact h
    have hmod1 : j1 % n < n := Nat.mod_lt j1 L.pos
    have hmul : (m1 + 1) * n <= m2 * n := Nat.mul_le_mul_right n hm12
    rw [Nat.succ_mul] at hmul
    omega
  have hk_le_j2 : m2 * n <= j1 + p := by
    have hdm2 : m2 * n + (j1 + p) % n = j1 + p := by
      have h := Nat.div_add_mod (j1 + p) n; rw [Nat.mul_comm] at h; exact h
    omega
  have hweq : latinWord L t0 (m2 * n + 0) = latinWord L t0 (m2 * n + p) := by
    have h := hasOverlapAt_between hov (Nat.le_of_lt hj1_lt_k) hk_le_j2
    simpa only [Nat.add_zero] using h
  have h0p : 0 = p := latinWord_tile_inj L t0 m2 0 p L.pos hpn hweq
  omega

/-- Sharpness witness for the middle-tile argument: in two adjacent `3`-tiles `[0, 2, 1] | [1, 0, 2]`,
each tile is a permutation of `{0, 1, 2}` and `c = 1` occurs at positions `2` and `3` in distinct
tiles (`2 / 3 = 0 < 1 = 3 / 3`), yet `3 - 2 = 1 < 3`. Thus distinct tiles for `c` alone do not
force `p >= n` without invoking the full middle tile `T_{m2}`. -/
theorem distinct_tiles_alone_not_period_ge_n :
    let tileWord : List Nat := [0, 2, 1, 1, 0, 2]
    (tileWord.take 3).Nodup /\ (tileWord.drop 3).Nodup /\
    tileWord[2]'(by decide) = tileWord[3]'(by decide) /\
    2 / 3 < 3 / 3 /\ 3 - 2 < 3 := by
  decide

/-! ## Section 5: Case 2 Decimation Commutation and Overlap Preservation -/

/-- Decimation operator `D_{(i,n)}(w)`: extracts the subsequence `s |-> w (s * n + i)`
(0-indexed equivalent of Tompkins's `d_{(i,n)}(m) = (m - 1) * n + i`). -/
def decimate {alpha : Type} (i n : Nat) (w : Nat -> alpha) : Nat -> alpha :=
  fun s => w (s * n + i)

/-- Applying an injective letter map preserves and reflects overlaps at every `(start, p)`. -/
theorem hasOverlapAt_comp_of_inj_iff {alpha beta : Type} {pi : alpha -> beta}
    (hinj : forall a b, pi a = pi b -> a = b) (w : Nat -> alpha) (start p : Nat) :
    HasOverlapAt (fun s => pi (w s)) start p <-> HasOverlapAt w start p := by
  constructor
  . intro h
    exact And.intro h.1 (fun t ht => hinj _ _ (h.2 t ht))
  . intro h
    exact And.intro h.1 (fun t ht => congrArg pi (h.2 t ht))

/-- Applying an injective letter map preserves and reflects `HasOverlap`. -/
theorem hasOverlap_comp_of_inj_iff {alpha beta : Type} {pi : alpha -> beta}
    (hinj : forall a b, pi a = pi b -> a = b) (w : Nat -> alpha) :
    HasOverlap (fun s => pi (w s)) <-> HasOverlap w := by
  constructor
  . intro h
    cases h with
    | intro start hs =>
      cases hs with
      | intro p hp =>
        exact Exists.intro start (Exists.intro p
          ((hasOverlapAt_comp_of_inj_iff hinj w start p).mp hp))
  . intro h
    cases h with
    | intro start hs =>
      cases hs with
      | intro p hp =>
        exact Exists.intro start (Exists.intro p
          ((hasOverlapAt_comp_of_inj_iff hinj w start p).mpr hp))

/-- Applying an injective letter map preserves and reflects `IsOverlapFree`. -/
theorem isOverlapFree_comp_of_inj_iff {alpha beta : Type} {pi : alpha -> beta}
    (hinj : forall a b, pi a = pi b -> a = b) (w : Nat -> alpha) :
    IsOverlapFree (fun s => pi (w s)) <-> IsOverlapFree w := by
  constructor
  . intro h hov
    exact h ((hasOverlap_comp_of_inj_iff hinj w).mpr hov)
  . intro h hov
    exact h ((hasOverlap_comp_of_inj_iff hinj w).mp hov)

/-- Case 2 decimation commutation (Section 3.2, pointwise): taking column `i` of every tile in
`l^omega(t0)` equals applying the column permutation `pi_i = L.colPerm i` to `l^omega(t0)`. -/
theorem decimate_latinWord_eq_colPerm {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    (i : Fin n) (s : Nat) :
    decimate i.val n (latinWord L t0) s = L.colPerm i (latinWord L t0 s) := by
  unfold decimate NormalizedLatinSquare.colPerm
  exact latinWord_step L t0 s i.val i.isLt

/-- Case 2 decimation commutation (functional equality form):
`D_{(i,n)}(l^omega(t0)) = pi_i o l^omega(t0)`. -/
theorem decimate_latinWord_eq_comp {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    (i : Fin n) :
    decimate i.val n (latinWord L t0) = fun s => L.colPerm i (latinWord L t0 s) :=
  funext (fun s => decimate_latinWord_eq_colPerm L t0 i s)

/-- `D_{(i,n)}(l^omega(t0))` has an overlap at `(start, q)` iff `l^omega(t0)` does (Section 3.2). -/
theorem hasOverlapAt_decimate_latinWord_iff {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    (i : Fin n) (start q : Nat) :
    HasOverlapAt (decimate i.val n (latinWord L t0)) start q <->
      HasOverlapAt (latinWord L t0) start q := by
  rw [decimate_latinWord_eq_comp L t0 i]
  exact hasOverlapAt_comp_of_inj_iff (L.colPerm_inj i) (latinWord L t0) start q

/-- `D_{(i,n)}(l^omega(t0))` is overlap-free iff `l^omega(t0)` is overlap-free. -/
theorem isOverlapFree_decimate_latinWord_iff {n : Nat} (L : NormalizedLatinSquare n) (t0 : Fin n)
    (i : Fin n) :
    IsOverlapFree (decimate i.val n (latinWord L t0)) <-> IsOverlapFree (latinWord L t0) := by
  rw [decimate_latinWord_eq_comp L t0 i]
  exact isOverlapFree_comp_of_inj_iff (L.colPerm_inj i) (latinWord L t0)

/-- Decimating an overlap whose period `p >= n` is divisible by `n` along residue `j1 % n`
produces an overlap of contracted period `p / n` starting at `j1 / n`. -/
theorem decimate_overlap_of_dvd {alpha : Type} {w : Nat -> alpha} {n j1 p : Nat}
    (hn : 0 < n) (hp_ge : n <= p) (hdvd : p % n = 0) (hov : HasOverlapAt w j1 p) :
    HasOverlapAt (decimate (j1 % n) n w) (j1 / n) (p / n) := by
  have hp_eq : (p / n) * n = p := by
    have h := Nat.div_add_mod p n
    rw [hdvd, Nat.add_zero, Nat.mul_comm] at h
    exact h
  have hj1_eq : (j1 / n) * n + j1 % n = j1 := by
    have h := Nat.div_add_mod j1 n
    rw [Nat.mul_comm] at h
    exact h
  have hq_pos : 0 < p / n := by
    by_cases h0 : p / n = 0
    . rw [h0, Nat.zero_mul] at hp_eq
      omega
    . exact Nat.pos_of_ne_zero h0
  refine And.intro hq_pos ?_
  intro t ht
  unfold decimate
  have htn : t * n <= p := by
    calc
      t * n <= (p / n) * n := Nat.mul_le_mul_right n ht
      _ = p := hp_eq
  have h1 : (j1 / n + t) * n + j1 % n = j1 + t * n := by
    rw [Nat.add_mul]
    omega
  have h2 : (j1 / n + p / n + t) * n + j1 % n = j1 + p + t * n := by
    rw [Nat.add_mul, Nat.add_mul, hp_eq]
    omega
  rw [h1, h2]
  exact hov.2 (t * n) htn

end PNP.Tompkins07LatinSquareTilingCore
