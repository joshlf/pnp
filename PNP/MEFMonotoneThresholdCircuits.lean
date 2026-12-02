/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneSequentMLKCore
import PNP.BatcherMonotoneThresholdProofs

/-!
# Polynomial-Size Monotone Extended Frege (`MEF`) Threshold Circuits

This module implements the shared polynomial-size monotone circuit realization of the
divide-and-conquer threshold predicates `TH_k(x)` and punctured threshold predicates
`TH_k(x_{-i})` inside Monotone Extended Frege (`MEF`), together with strictly polynomial-size
`MLK` derivations (from the monotone extension axioms) of every threshold counting and
slice-duality axiom used by Atserias, Galesi, and Pudlák (*J. Comput. System Sci.*
65(4):626–638, 2002, `doi:10.1016/S0022-0000(02)00020-X`; preliminary *CCC 2001* /
*ECCC* TR00-087).

## Architecture

- **Flat level-strided shared binary tree (`treeAllDefs`):** allocates `O(n log n)` monotone
  extension variables (`treeWire base h d b k`, each a single formula of size `1`) for all
  `d ≤ h`, `b < 2 ^ (h - d)`, `k ≤ 2 ^ d`, defined bottom-up by
  `e(d+1, b, k) ↔ ⋁_{i+j=k} (e(d, 2b, i) ∧ e(d, 2b+1, j))`.
- **Shared punctured paths (`punctPathDefs`):** for each `idx < 2 ^ h`, allocates only the
  `h + 1` nodes on the unique root-to-leaf path containing `idx`, reusing the unpunctured
  `treeWire` directly for every off-path sibling. Total extension size across the unpunctured
  tree and all `2 ^ h` punctured paths is `≤ 128 * (2 ^ h) ^ 4` (strictly polynomial).
- **Polynomial-width `MEF` threshold derivations:** because every threshold wire has size `1`,
  unfolding any node via `monoExtHyps` produces sequents of width `≤ mefTHWidth h = 16 * 2 ^ h + 32`,
  yielding `O((2 ^ h) ^ 3)`-line, `O((2 ^ h) ^ 4)`-symbol derivations of boundary (`⊢ TH_0`,
  `TH_{2^h+1} ⊢`), monotonicity (`TH_{k+1} ⊢ TH_k`), positive slice-duality
  (`x_i, TH_k(x_{-i}) ⊢ TH_{k+1}`), negative slice-duality
  (`TH_k ⊢ x_i, TH_k(x_{-i})`), and slice-partition completeness.
-/

namespace PNP.MEFMonotoneThreshold

open PNP.MonotoneSequentMLK
open PNP.BatcherMonotoneThreshold

/-! ## Section 1: Flat Level-Strided Monotone Threshold Circuit Encoding -/

/-- Uniform per-level variable stride `2 ^ (h + 1)` for a height-`h` threshold tree. -/
def treeLevelStride (h : Nat) : Nat :=
  2 ^ (h + 1)

/-- Total extension variables allocated for the unpunctured height-`h` threshold tree:
`(h + 1) * 2 ^ (h + 1)`. -/
def treeVarCount (h : Nat) : Nat :=
  (h + 1) * treeLevelStride h

/-- Variable index for node `(d, b, k)` in the unpunctured height-`h` threshold tree starting
at `base`. -/
def treeNodeIdx (base h d b k : Nat) : Nat :=
  base + d * treeLevelStride h + (b * (2 ^ d + 1) + k)

/-- Monotone wire formula (always of size `1`) representing `TH_k` on block `b` at level `d`
of the unpunctured tree. Out-of-range thresholds (`k > 2 ^ d`) evaluate to `.bot`. -/
def treeWire (base h d b k : Nat) : MonoForm :=
  if k ≤ 2 ^ d then .var (treeNodeIdx base h d b k) else .bot

/-- Every `treeWire` has formula size `1`. -/
@[simp] theorem treeWire_size (base h d b k : Nat) :
    (treeWire base h d b k).size = 1 := by
  unfold treeWire; split <;> rfl

/-- Slot index bound: for `d ≤ h`, `b < 2 ^ (h - d)`, `k ≤ 2 ^ d`, the local slot
`b * (2 ^ d + 1) + k` is strictly less than `treeLevelStride h = 2 ^ (h + 1)`. -/
theorem treeNode_slot_lt {h d b k : Nat} (hd : d ≤ h) (hb : b < 2 ^ (h - d)) (hk : k ≤ 2 ^ d) :
    b * (2 ^ d + 1) + k < treeLevelStride h := by
  have h1 : b * (2 ^ d + 1) + k < (b + 1) * (2 ^ d + 1) := by
    have : (b + 1) * (2 ^ d + 1) = b * (2 ^ d + 1) + (2 ^ d + 1) := by ring
    omega
  have h2 : (b + 1) * (2 ^ d + 1) ≤ 2 ^ (h - d) * (2 ^ d + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hpow : 2 ^ (h - d) * 2 ^ d = 2 ^ h := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hd]
  have hle : 2 ^ (h - d) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (Nat.sub_le h d)
  have h3 : 2 ^ (h - d) * (2 ^ d + 1) = 2 ^ h + 2 ^ (h - d) := by
    rw [Nat.mul_add, Nat.mul_one, hpow]
  have h4 : treeLevelStride h = 2 ^ h + 2 ^ h := by
    dsimp only [treeLevelStride]; rw [Nat.pow_succ]; omega
  omega

/-- Variable upper bound for `treeWire base h d b k` when `d ≤ h` and `b < 2 ^ (h - d)`. -/
theorem treeWire_maxVarSucc_le {base h d b k : Nat}
    (hd : d ≤ h) (hb : b < 2 ^ (h - d)) :
    (treeWire base h d b k).maxVarSucc ≤ base + (d + 1) * treeLevelStride h := by
  unfold treeWire
  split
  · rename_i hk
    have hslot := treeNode_slot_lt hd hb hk
    simp only [MonoForm.maxVarSucc, treeNodeIdx]
    have hmul : (d + 1) * treeLevelStride h = d * treeLevelStride h + treeLevelStride h := by ring
    omega
  · simp [MonoForm.maxVarSucc]

/-- Defining monotone formula for node `(d, b, k)` in the unpunctured height-`h` tree over
input leaves `inputLeaf n`. -/
def treeNodeDef (n base h : Nat) : Nat → Nat → Nat → MonoForm
  | 0, _, 0 => .top
  | 0, b, 1 => inputLeaf n b
  | 0, _, _ + 2 => .bot
  | d + 1, b, k =>
      if k ≤ 2 ^ (d + 1) then
        let m := min k (2 ^ d)
        MonoForm.bigOr ((List.range (m + 1)).map fun i =>
          MonoForm.and (treeWire base h d (2 * b) i)
            (treeWire base h d (2 * b + 1) (k - i)))
      else
        .bot

/-- Helper: `MonoForm.listSize` bound when every formula in `fs` has size `≤ B`. -/
private theorem listSize_le_of_forall {fs : List MonoForm} {B : Nat}
    (h : ∀ φ ∈ fs, φ.size ≤ B) : MonoForm.listSize fs ≤ fs.length * B := by
  induction fs with
  | nil => simp [MonoForm.listSize]
  | cons φ rest ih =>
      simp only [MonoForm.listSize, List.length_cons]
      have h1 := h φ List.mem_cons_self
      have h2 := ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))
      have hmul : (rest.length + 1) * B = B + rest.length * B := by ring
      omega

/-- Helper: `MonoForm.listMaxVarSucc` bound when every formula in `fs` has `maxVarSucc ≤ B`. -/
private theorem listMaxVarSucc_le_of_forall {fs : List MonoForm} {B : Nat}
    (h : ∀ φ ∈ fs, φ.maxVarSucc ≤ B) : MonoForm.listMaxVarSucc fs ≤ B := by
  induction fs with
  | nil => simp [MonoForm.listMaxVarSucc]
  | cons φ rest ih =>
      simp only [MonoForm.listMaxVarSucc]
      exact Nat.max_le.mpr ⟨h φ List.mem_cons_self,
        ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

/-- Size bound for `treeNodeDef`: every node definition has size `≤ 4 * 2 ^ h + 5`. -/
theorem treeNodeDef_size_le (n base h d b k : Nat) (hd : d ≤ h) :
    (treeNodeDef n base h d b k).size ≤ 4 * 2 ^ h + 5 := by
  cases d with
  | zero =>
      cases k with
      | zero => simp [treeNodeDef, MonoForm.size]
      | succ k' =>
          cases k' with
          | zero =>
              have hl := (inputLeaf_size_maxVar n b).1
              simp only [treeNodeDef, hl]; omega
          | succ _ => simp [treeNodeDef, MonoForm.size]
  | succ d' =>
      dsimp only [treeNodeDef]
      split
      · set m := min k (2 ^ d')
        set ts := (List.range (m + 1)).map fun i =>
          MonoForm.and (treeWire base h d' (2 * b) i)
            (treeWire base h d' (2 * b + 1) (k - i))
        have hlen : ts.length = m + 1 := by simp [ts]
        have hsz : MonoForm.listSize ts ≤ ts.length * 3 := listSize_le_of_forall fun φ hφ => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
          simp [MonoForm.size, treeWire_size]
        have hbig := MonoForm.size_bigOr_le ts
        have hm : m ≤ 2 ^ d' := Nat.min_le_right _ _
        have hpow : 2 ^ d' ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
        rw [hlen] at hsz hbig
        omega
      · simp [MonoForm.size]

/-- Variable freshness bound for `treeNodeDef`: every variable appearing in
`treeNodeDef n base h d b k` is strictly below `base + d * treeLevelStride h`. -/
theorem treeNodeDef_maxVarSucc_le {n base h d b k : Nat}
    (hnb : n ≤ base) (hd : d ≤ h) (hb : b < 2 ^ (h - d)) :
    (treeNodeDef n base h d b k).maxVarSucc ≤ base + d * treeLevelStride h := by
  cases d with
  | zero =>
      cases k with
      | zero => simp [treeNodeDef, MonoForm.maxVarSucc]
      | succ k' =>
          cases k' with
          | zero =>
              have hl := (inputLeaf_size_maxVar n b).2
              simp only [treeNodeDef]; omega
          | succ _ => simp [treeNodeDef, MonoForm.maxVarSucc]
  | succ d' =>
      dsimp only [treeNodeDef]
      split
      · refine Nat.le_trans (MonoForm.maxVarSucc_bigOr_le _)
          (listMaxVarSucc_le_of_forall fun φ hφ => ?_)
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
        have hpow_sub : 2 ^ (h - d') = 2 * 2 ^ (h - (d' + 1)) := by
          have heq : h - d' = (h - (d' + 1)) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        have hbL : 2 * b < 2 ^ (h - d') := by omega
        have hbR : 2 * b + 1 < 2 ^ (h - d') := by omega
        have h1 := treeWire_maxVarSucc_le (base := base) (h := h) (d := d') (b := 2 * b) (k := i)
          (by omega) hbL
        have h2 := treeWire_maxVarSucc_le (base := base) (h := h) (d := d') (b := 2 * b + 1)
          (k := k - i) (by omega) hbR
        simp only [MonoForm.maxVarSucc]
        exact Nat.max_le.mpr ⟨h1, h2⟩
      · simp [MonoForm.maxVarSucc]

/-- Flat list of `treeLevelStride h` extension definitions for level `d` of the unpunctured
threshold tree. Unused padding slots default to `.top`. -/
def treeLevelDefs (n base h d : Nat) : List MonoForm :=
  (List.range (treeLevelStride h)).map fun slot =>
    let b := slot / (2 ^ d + 1)
    let k := slot % (2 ^ d + 1)
    if b < 2 ^ (h - d) then treeNodeDef n base h d b k else .top

/-- Length of `treeLevelDefs n base h d` is `treeLevelStride h`. -/
@[simp] theorem treeLevelDefs_length (n base h d : Nat) :
    (treeLevelDefs n base h d).length = treeLevelStride h := by
  simp [treeLevelDefs]

/-- Complete list of `(h + 1) * 2 ^ (h + 1)` monotone extension definitions for the unpunctured
height-`h` threshold tree. -/
def treeAllDefs (n base h : Nat) : List MonoForm :=
  (List.range (h + 1)).flatMap fun d => treeLevelDefs n base h d

/-- Helper: length of `flatMap` when every inner list has constant length `L`. -/
private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (L : Nat)
    (hL : ∀ x ∈ xs, (f x).length = L) :
    (xs.flatMap f).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hL a List.mem_cons_self, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
      ring

/-- Total number of extension definitions in `treeAllDefs n base h`. -/
@[simp] theorem treeAllDefs_length (n base h : Nat) :
    (treeAllDefs n base h).length = treeVarCount h := by
  unfold treeAllDefs treeVarCount
  rw [length_flatMap_const _ _ (treeLevelStride h) (fun d _ => treeLevelDefs_length n base h d)]
  simp

/-- Helper: if every formula `D ∈ ds` satisfies `D.maxVarSucc ≤ base`, then `monoExtValid base ds`. -/
theorem monoExtValid_of_forall_le {base : Nat} {ds : List MonoForm}
    (h : ∀ D ∈ ds, D.maxVarSucc ≤ base) : monoExtValid base ds := by
  induction ds generalizing base with
  | nil => trivial
  | cons D rest ih =>
      refine ⟨h D List.mem_cons_self, ih (fun D' hD' => ?_)⟩
      have := h D' (List.mem_cons_of_mem _ hD')
      omega

/-- Helper: `monoExtValid` across `flatMap` of fixed-length blocks `L`. -/
private theorem monoExtValid_flatMap_range {base L : Nat} {f : Nat → List MonoForm} :
    ∀ (m : Nat),
      (∀ j < m, (f j).length = L) →
      (∀ j < m, monoExtValid (base + j * L) (f j)) →
      monoExtValid base ((List.range m).flatMap f)
  | 0, _, _ => by simp [monoExtValid]
  | m + 1, hlen, hval => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, monoExtValid_append]
      have hlen_pref : ((List.range m).flatMap f).length = m * L := by
        rw [length_flatMap_const _ _ L (fun j hj => hlen j (by have := List.mem_range.mp hj; omega))]
        simp
      refine ⟨monoExtValid_flatMap_range m (fun j hj => hlen j (by omega))
        (fun j hj => hval j (by omega)), ?_⟩
      rw [hlen_pref]
      exact hval m (by omega)

/-- Acyclicity (`monoExtValid`) of the unpunctured threshold tree definitions. -/
theorem monoExtValid_treeAllDefs {n base h : Nat} (hnb : n ≤ base) :
    monoExtValid base (treeAllDefs n base h) := by
  unfold treeAllDefs
  refine monoExtValid_flatMap_range (L := treeLevelStride h) (h + 1)
    (fun d _ => treeLevelDefs_length n base h d) ?_
  intro d hd
  refine monoExtValid_of_forall_le fun D hD => ?_
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hD
  dsimp only
  split
  · rename_i hb
    exact treeNodeDef_maxVarSucc_le hnb (by omega) hb
  · simp [MonoForm.maxVarSucc]

/-- Helper: `monoExtSize` upper bound when every formula in `ds` has size `≤ B`. -/
theorem monoExtSize_le_of_forall {base B : Nat} {ds : List MonoForm}
    (h : ∀ D ∈ ds, D.size ≤ B) :
    monoExtSize base ds ≤ ds.length * ((B + 2) * 2) := by
  induction ds generalizing base with
  | nil => simp [monoExtSize]
  | cons D rest ih =>
      simp only [monoExtSize, List.length_cons]
      have h1 := h D List.mem_cons_self
      have h2 := ih (base := base + 1) (fun D' hD' => h D' (List.mem_cons_of_mem _ hD'))
      have hmul : (rest.length + 1) * ((B + 2) * 2) =
          (B + 2) * 2 + rest.length * ((B + 2) * 2) := by ring
      omega

/-- Helper: membership of `ds[j]`'s defining sequents in `monoExtHyps base ds`. -/
theorem mem_monoExtHyps_of_getElem {base j : Nat} {ds : List MonoForm} (hj : j < ds.length) :
    ⟨[.var (base + j)], [ds[j]]⟩ ∈ monoExtHyps base ds ∧
    ⟨[ds[j]], [.var (base + j)]⟩ ∈ monoExtHyps base ds := by
  induction ds generalizing base j with
  | nil => cases hj
  | cons D rest ih =>
      cases j with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, monoExtHyps]
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | succ j' =>
          have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
          have hsub := ih (base := base + 1) hj'
          have hadd : base + 1 + j' = base + (j' + 1) := by omega
          rw [hadd] at hsub
          simp only [List.getElem_cons_succ, monoExtHyps]
          exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsub.1),
                 List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsub.2)⟩

/-- Helper: element lookup in `(List.range m).flatMap f` when every `f j` has length `L`. -/
private theorem getElem_flatMap_range_const {α : Type} {f : Nat → List α} {m L idx slot : Nat}
    (hL : ∀ j < m, (f j).length = L) (hidx : idx < m) (hslot : slot < L) :
    let xs := (List.range m).flatMap f
    let fx := f idx
    xs[idx * L + slot]'(by
      dsimp only [xs]
      rw [length_flatMap_const _ _ L (fun j hj => hL j (List.mem_range.mp hj)), List.length_range]
      have h1 : (idx + 1) * L ≤ m * L := Nat.mul_le_mul_right L (by omega)
      have h2 : (idx + 1) * L = idx * L + L := by ring
      omega) = fx[slot]'(by dsimp only [fx]; rw [hL idx hidx]; exact hslot) := by
  induction m with
  | zero => omega
  | succ m' ih =>
      have hsplit : (List.range (m' + 1)).flatMap f = (List.range m').flatMap f ++ f m' := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
      have hlen_pref : ((List.range m').flatMap f).length = m' * L := by
        rw [length_flatMap_const _ _ L (fun j hj => hL j (by have := List.mem_range.mp hj; omega))]
        simp
      dsimp only
      by_cases hlt : idx < m'
      · have hpos : idx * L + slot < ((List.range m').flatMap f).length := by
          rw [hlen_pref]
          have h1 : (idx + 1) * L ≤ m' * L := Nat.mul_le_mul_right L (by omega)
          have h2 : (idx + 1) * L = idx * L + L := by ring
          omega
        simp only [hsplit]
        rw [List.getElem_append_left hpos]
        exact ih (fun j hj => hL j (by omega)) hlt
      · have heq : idx = m' := by omega
        subst heq
        have hge : ((List.range idx).flatMap f).length ≤ idx * L + slot := by
          rw [hlen_pref]; omega
        simp only [hsplit]
        rw [List.getElem_append_right hge]
        congr 1
        rw [hlen_pref]; omega

/-- Both defining sequents `treeWire ↔ treeNodeDef` for any valid node `(d, b, k)` belong
to `monoExtHyps base (treeAllDefs n base h)`. -/
theorem treeNodeDef_mem_monoExtHyps {n base h d b k : Nat}
    (hd : d ≤ h) (hb : b < 2 ^ (h - d)) (hk : k ≤ 2 ^ d) :
    ⟨[treeWire base h d b k], [treeNodeDef n base h d b k]⟩ ∈
      monoExtHyps base (treeAllDefs n base h) ∧
    ⟨[treeNodeDef n base h d b k], [treeWire base h d b k]⟩ ∈
      monoExtHyps base (treeAllDefs n base h) := by
  set slot := b * (2 ^ d + 1) + k
  have hslot : slot < treeLevelStride h := treeNode_slot_lt hd hb hk
  set j := d * treeLevelStride h + slot
  set all := treeAllDefs n base h
  have hj : j < all.length := by
    dsimp only [all]; rw [treeAllDefs_length]; dsimp only [treeVarCount]
    have h1 : (d + 1) * treeLevelStride h ≤ (h + 1) * treeLevelStride h :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (d + 1) * treeLevelStride h = d * treeLevelStride h + treeLevelStride h := by ring
    omega
  have hget : all[j]'hj = treeNodeDef n base h d b k := by
    have h1 := getElem_flatMap_range_const (f := fun d' => treeLevelDefs n base h d')
      (m := h + 1) (L := treeLevelStride h) (idx := d) (slot := slot)
      (fun d' _ => treeLevelDefs_length n base h d') (by omega) hslot
    dsimp only at h1
    let lvl := treeLevelDefs n base h d
    trans lvl[slot]'(by dsimp only [lvl]; rw [treeLevelDefs_length]; exact hslot)
    · exact h1
    · simp only [lvl, treeLevelDefs, List.getElem_map, List.getElem_range]
      have hdiv : slot / (2 ^ d + 1) = b := by
        dsimp only [slot]
        rw [Nat.mul_comm b, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (by omega),
          Nat.add_zero]
      have hmod : slot % (2 ^ d + 1) = k := by
        dsimp only [slot]
        rw [Nat.mul_comm b, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hdiv, hmod, hb, ↓reduceIte]
  have hmem := mem_monoExtHyps_of_getElem (base := base) hj
  rw [hget] at hmem
  have hwire : treeWire base h d b k = .var (base + j) := by
    simp only [treeWire, hk, ↓reduceIte, treeNodeIdx, j, slot, Nat.add_assoc]
  rwa [← hwire] at hmem

/-! ## Section 2: Punctured Root-to-Leaf Paths Reusing Unpunctured Off-Path Siblings -/

/-- Per-level variable stride `2 ^ h + 1` along a single punctured root-to-leaf path. -/
def pathLevelStride (h : Nat) : Nat :=
  2 ^ h + 1

/-- Total extension variables allocated for one punctured path `idx`: `(h + 1) * (2 ^ h + 1)`. -/
def pathVarCount (h : Nat) : Nat :=
  (h + 1) * pathLevelStride h

/-- Starting variable index for the punctured path of leaf `idx` (placed after `treeAllDefs`). -/
def punctBase (base h idx : Nat) : Nat :=
  base + treeVarCount h + idx * pathVarCount h

/-- Variable index for level `d`, threshold `k` along the punctured path of leaf `idx`. -/
def punctNodeIdx (base h idx d k : Nat) : Nat :=
  punctBase base h idx + d * pathLevelStride h + k

/-- Monotone wire formula (always size `1`) for `TH_k(x_{-idx})` on the unique level-`d` block
containing `idx` (namely block `idx / 2 ^ d`). -/
def punctWire (base h idx d k : Nat) : MonoForm :=
  if k ≤ 2 ^ d then .var (punctNodeIdx base h idx d k) else .bot

/-- Every `punctWire` has formula size `1`. -/
@[simp] theorem punctWire_size (base h idx d k : Nat) :
    (punctWire base h idx d k).size = 1 := by
  unfold punctWire; split <;> rfl

/-- Variable upper bound for `punctWire base h idx d k` when `d ≤ h`. -/
theorem punctWire_maxVarSucc_le {base h idx d k : Nat} (hd : d ≤ h) :
    (punctWire base h idx d k).maxVarSucc ≤ punctBase base h idx + (d + 1) * pathLevelStride h := by
  unfold punctWire
  split
  · rename_i hk
    have hpow : 2 ^ d ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hd
    simp only [MonoForm.maxVarSucc, punctNodeIdx, pathLevelStride]
    have hmul : (d + 1) * (2 ^ h + 1) = d * (2 ^ h + 1) + (2 ^ h + 1) := by ring
    omega
  · simp [MonoForm.maxVarSucc]

/-- Defining monotone formula for level `d`, threshold `k` on the punctured path of `idx`.
At level `0`, the punctured leaf is `.bot`, so `TH_0 = ⊤` and `TH_{k+1} = ⊥`.
At level `d + 1`, the on-path child uses `punctWire` and the off-path sibling reuses the
unpunctured `treeWire` directly! -/
def punctNodeDef (base h idx : Nat) : Nat → Nat → MonoForm
  | 0, 0 => .top
  | 0, _ + 1 => .bot
  | d + 1, k =>
      if k ≤ 2 ^ (d + 1) then
        let b := idx / 2 ^ (d + 1)
        let m := min k (2 ^ d)
        if (idx / 2 ^ d) % 2 = 0 then
          MonoForm.bigOr ((List.range (m + 1)).map fun i =>
            MonoForm.and (punctWire base h idx d i)
              (treeWire base h d (2 * b + 1) (k - i)))
        else
          MonoForm.bigOr ((List.range (m + 1)).map fun i =>
            MonoForm.and (treeWire base h d (2 * b) i)
              (punctWire base h idx d (k - i)))
      else
        .bot

/-- Size bound for `punctNodeDef`: every punctured node definition has size `≤ 4 * 2 ^ h + 5`. -/
theorem punctNodeDef_size_le (base h idx d k : Nat) (hd : d ≤ h) :
    (punctNodeDef base h idx d k).size ≤ 4 * 2 ^ h + 5 := by
  cases d with
  | zero => cases k <;> simp [punctNodeDef, MonoForm.size]
  | succ d' =>
      dsimp only [punctNodeDef]
      split
      · set m := min k (2 ^ d')
        have hm : m ≤ 2 ^ d' := Nat.min_le_right _ _
        have hpow : 2 ^ d' ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
        split
        · set ts := (List.range (m + 1)).map fun i =>
            MonoForm.and (punctWire base h idx d' i)
              (treeWire base h d' (2 * (idx / 2 ^ (d' + 1)) + 1) (k - i))
          have hsz : MonoForm.listSize ts ≤ ts.length * 3 := listSize_le_of_forall fun φ hφ => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
            simp [MonoForm.size, punctWire_size, treeWire_size]
          have hbig := MonoForm.size_bigOr_le ts
          have hlen : ts.length = m + 1 := by simp [ts]
          rw [hlen] at hsz hbig
          omega
        · set ts := (List.range (m + 1)).map fun i =>
            MonoForm.and (treeWire base h d' (2 * (idx / 2 ^ (d' + 1))) i)
              (punctWire base h idx d' (k - i))
          have hsz : MonoForm.listSize ts ≤ ts.length * 3 := listSize_le_of_forall fun φ hφ => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
            simp [MonoForm.size, punctWire_size, treeWire_size]
          have hbig := MonoForm.size_bigOr_le ts
          have hlen : ts.length = m + 1 := by simp [ts]
          rw [hlen] at hsz hbig
          omega
      · simp [MonoForm.size]

/-- Variable freshness bound for `punctNodeDef`: every variable appearing in
`punctNodeDef base h idx d k` (for `idx < 2 ^ h`, `d ≤ h`) is strictly below
`punctBase base h idx + d * pathLevelStride h`. -/
theorem punctNodeDef_maxVarSucc_le {base h idx d k : Nat}
    (hidx : idx < 2 ^ h) (hd : d ≤ h) :
    (punctNodeDef base h idx d k).maxVarSucc ≤ punctBase base h idx + d * pathLevelStride h := by
  cases d with
  | zero => cases k <;> simp [punctNodeDef, MonoForm.maxVarSucc]
  | succ d' =>
      have htree_le : base + (d' + 1) * treeLevelStride h ≤ punctBase base h idx := by
        dsimp only [punctBase, treeVarCount]
        have : (d' + 1) * treeLevelStride h ≤ (h + 1) * treeLevelStride h :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hb_lt : idx / 2 ^ (d' + 1) < 2 ^ (h - (d' + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        rw [← Nat.pow_add, Nat.sub_add_cancel hd]
        exact hidx
      have hpow_sub : 2 ^ (h - d') = 2 * 2 ^ (h - (d' + 1)) := by
        have heq : h - d' = (h - (d' + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hbL : 2 * (idx / 2 ^ (d' + 1)) < 2 ^ (h - d') := by omega
      have hbR : 2 * (idx / 2 ^ (d' + 1)) + 1 < 2 ^ (h - d') := by omega
      dsimp only [punctNodeDef]
      split
      · split
        · refine Nat.le_trans (MonoForm.maxVarSucc_bigOr_le _)
            (listMaxVarSucc_le_of_forall fun φ hφ => ?_)
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
          have h1 := punctWire_maxVarSucc_le (base := base) (h := h) (idx := idx) (d := d') (k := i)
            (by omega)
          have h2 := treeWire_maxVarSucc_le (base := base) (h := h) (d := d')
            (b := 2 * (idx / 2 ^ (d' + 1)) + 1) (k := k - i) (by omega) hbR
          simp only [MonoForm.maxVarSucc]
          exact Nat.max_le.mpr ⟨h1, by omega⟩
        · refine Nat.le_trans (MonoForm.maxVarSucc_bigOr_le _)
            (listMaxVarSucc_le_of_forall fun φ hφ => ?_)
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
          have h1 := treeWire_maxVarSucc_le (base := base) (h := h) (d := d')
            (b := 2 * (idx / 2 ^ (d' + 1))) (k := i) (by omega) hbL
          have h2 := punctWire_maxVarSucc_le (base := base) (h := h) (idx := idx) (d := d')
            (k := k - i) (by omega)
          simp only [MonoForm.maxVarSucc]
          exact Nat.max_le.mpr ⟨by omega, h2⟩
      · simp [MonoForm.maxVarSucc]

/-- Extension definitions for level `d` along punctured path `idx`. -/
def punctLevelDefs (base h idx d : Nat) : List MonoForm :=
  (List.range (pathLevelStride h)).map fun k =>
    if k ≤ 2 ^ d then punctNodeDef base h idx d k else .top

/-- Length of `punctLevelDefs base h idx d` is `pathLevelStride h`. -/
@[simp] theorem punctLevelDefs_length (base h idx d : Nat) :
    (punctLevelDefs base h idx d).length = pathLevelStride h := by
  simp [punctLevelDefs]

/-- Complete list of `(h + 1) * (2 ^ h + 1)` extension definitions for punctured path `idx`. -/
def punctPathDefs (base h idx : Nat) : List MonoForm :=
  (List.range (h + 1)).flatMap fun d => punctLevelDefs base h idx d

/-- Length of `punctPathDefs base h idx` is `pathVarCount h`. -/
@[simp] theorem punctPathDefs_length (base h idx : Nat) :
    (punctPathDefs base h idx).length = pathVarCount h := by
  unfold punctPathDefs pathVarCount
  rw [length_flatMap_const _ _ (pathLevelStride h) (fun d _ => punctLevelDefs_length base h idx d)]
  simp

/-- Acyclicity of `punctPathDefs base h idx` starting at `punctBase base h idx`. -/
theorem monoExtValid_punctPathDefs {base h idx : Nat} (hidx : idx < 2 ^ h) :
    monoExtValid (punctBase base h idx) (punctPathDefs base h idx) := by
  unfold punctPathDefs
  refine monoExtValid_flatMap_range (L := pathLevelStride h) (h + 1)
    (fun d _ => punctLevelDefs_length base h idx d) ?_
  intro d hd
  refine monoExtValid_of_forall_le fun D hD => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hD
  split
  · exact punctNodeDef_maxVarSucc_le hidx (by omega)
  · simp [MonoForm.maxVarSucc]

/-- Combined polynomial-size monotone extension table `mefTHDefs n base h`: the unpunctured
threshold tree followed by all `2 ^ h` punctured root-to-leaf paths. -/
def mefTHDefs (n base h : Nat) : List MonoForm :=
  treeAllDefs n base h ++ (List.range (2 ^ h)).flatMap fun idx => punctPathDefs base h idx

/-- Exact number of extension variables in `mefTHDefs n base h`. -/
theorem mefTHDefs_length (n base h : Nat) :
    (mefTHDefs n base h).length = treeVarCount h + 2 ^ h * pathVarCount h := by
  unfold mefTHDefs
  rw [List.length_append, treeAllDefs_length,
    length_flatMap_const _ _ (pathVarCount h) (fun idx _ => punctPathDefs_length base h idx),
    List.length_range]

/-- Acyclicity (`monoExtValid`) of the combined threshold circuit table `mefTHDefs n base h`. -/
theorem monoExtValid_mefTHDefs {n base h : Nat} (hnb : n ≤ base) :
    monoExtValid base (mefTHDefs n base h) := by
  unfold mefTHDefs
  rw [monoExtValid_append, treeAllDefs_length]
  refine ⟨monoExtValid_treeAllDefs hnb, ?_⟩
  refine monoExtValid_flatMap_range (base := base + treeVarCount h) (L := pathVarCount h) (2 ^ h)
    (fun idx _ => punctPathDefs_length base h idx) ?_
  intro idx hidx
  exact monoExtValid_punctPathDefs hidx

/-- Helper: `h + 1 ≤ 2 * 2 ^ h` for all `h : Nat`. -/
private theorem succ_le_two_mul_pow2 : ∀ h : Nat, h + 1 ≤ 2 * 2 ^ h
  | 0 => by decide
  | h + 1 => by
      have ih := succ_le_two_mul_pow2 h
      have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ h := Nat.pow_pos (by decide)
      omega

/-- Strictly polynomial symbol-size bound for the entire `MEF` threshold circuit table:
`monoExtSize base (mefTHDefs n base h) ≤ 128 * (2 ^ h) ^ 4`! -/
theorem monoExtSize_mefTHDefs_le (n base h : Nat) :
    monoExtSize base (mefTHDefs n base h) ≤ 128 * (2 ^ h) ^ 4 := by
  have hall_sz : ∀ D ∈ mefTHDefs n base h, D.size ≤ 4 * 2 ^ h + 5 := by
    intro D hD
    unfold mefTHDefs at hD
    rcases List.mem_append.mp hD with hT | hP
    · obtain ⟨d, hd_rng, hD_lvl⟩ := List.mem_flatMap.mp hT
      have hd : d ≤ h := by have := List.mem_range.mp hd_rng; omega
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hD_lvl
      dsimp only
      split
      · exact treeNodeDef_size_le n base h d _ _ hd
      · simp [MonoForm.size]
    · obtain ⟨idx, _, hD_path⟩ := List.mem_flatMap.mp hP
      obtain ⟨d, hd_rng, hD_lvl⟩ := List.mem_flatMap.mp hD_path
      have hd : d ≤ h := by have := List.mem_range.mp hd_rng; omega
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hD_lvl
      split
      · exact punctNodeDef_size_le base h idx d k hd
      · simp [MonoForm.size]
  have h1 := monoExtSize_le_of_forall (base := base) hall_sz
  rw [mefTHDefs_length] at h1
  dsimp only [treeVarCount, treeLevelStride, pathVarCount, pathLevelStride] at h1
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at h1
  have hh : h + 1 ≤ 2 * 2 ^ h := succ_le_two_mul_pow2 h
  set N := 2 ^ h
  have hN : 1 ≤ N := Nat.pow_pos (by decide)
  have hlen : (h + 1) * (2 * N) + N * ((h + 1) * (N + 1)) ≤ 2 * N * (2 * N) + N * (2 * N * (N + 1)) := by
    have ha : (h + 1) * (2 * N) ≤ 2 * N * (2 * N) := Nat.mul_le_mul_right _ hh
    have hb : (h + 1) * (N + 1) ≤ 2 * N * (N + 1) := Nat.mul_le_mul_right _ hh
    have hc : N * ((h + 1) * (N + 1)) ≤ N * (2 * N * (N + 1)) := Nat.mul_le_mul_left _ hb
    omega
  have hprod : ((h + 1) * (2 * N) + N * ((h + 1) * (N + 1))) * ((4 * N + 5 + 2) * 2) ≤
      (2 * N * (2 * N) + N * (2 * N * (N + 1))) * ((4 * N + 7) * 2) :=
    Nat.mul_le_mul_right _ hlen
  have hexp : (2 * N * (2 * N) + N * (2 * N * (N + 1))) * ((4 * N + 7) * 2) =
      16 * N ^ 4 + 76 * N ^ 3 + 84 * N ^ 2 := by ring
  have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
  have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
  have hN4 : N ^ 3 ≤ N ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
  have hN2_4 : N ^ 2 ≤ N ^ 4 := Nat.le_trans hN3 hN4
  -- Note: at N = 1, 16 + 76 + 84 = 176 > 128! Check directly for N = 1 vs N ≥ 2:
  by_cases hN1 : N = 1
  · have hh0 : h = 0 := by
      cases h with
      | zero => rfl
      | succ h' =>
          have : 2 ≤ 2 ^ (h' + 1) := by
            rw [Nat.pow_succ]; have : 1 ≤ 2 ^ h' := Nat.pow_pos (by decide); omega
          omega
    subst hh0
    have heval : (0 + 1) * (2 * 1) + 1 * ((0 + 1) * (1 + 1)) = 4 := by decide
    have h4 : 4 * ((4 * 1 + 5 + 2) * 2) = 88 := by decide
    omega
  · have hNge2 : 2 ≤ N := by omega
    have hN3_2 : 2 * N ^ 3 ≤ N ^ 4 := by
      have hmul : N ^ 3 * 2 ≤ N ^ 3 * N := Nat.mul_le_mul_left (N ^ 3) hNge2
      have h4 : N ^ 4 = N ^ 3 * N := by ring
      omega
    have hN2_4' : 4 * N ^ 2 ≤ N ^ 4 := by
      have h4 : 4 ≤ N * N := Nat.mul_le_mul hNge2 hNge2
      have hmul : N ^ 2 * 4 ≤ N ^ 2 * (N * N) := Nat.mul_le_mul_left (N ^ 2) h4
      have hpow4 : N ^ 4 = N ^ 2 * (N * N) := by ring
      omega
    omega

/-- Both defining sequents of any unpunctured node `(d, b, k)` belong to
`monoExtHyps base (mefTHDefs n base h)`. -/
theorem treeNodeDef_mem_mefTHHyps {n base h d b k : Nat}
    (hd : d ≤ h) (hb : b < 2 ^ (h - d)) (hk : k ≤ 2 ^ d) :
    ⟨[treeWire base h d b k], [treeNodeDef n base h d b k]⟩ ∈
      monoExtHyps base (mefTHDefs n base h) ∧
    ⟨[treeNodeDef n base h d b k], [treeWire base h d b k]⟩ ∈
      monoExtHyps base (mefTHDefs n base h) := by
  unfold mefTHDefs
  rw [monoExtHyps_append]
  have hmem := treeNodeDef_mem_monoExtHyps (n := n) (base := base) hd hb hk
  exact ⟨List.mem_append_left _ hmem.1, List.mem_append_left _ hmem.2⟩

/-- Both defining sequents of any punctured node `(idx, d, k)` belong to
`monoExtHyps base (mefTHDefs n base h)`. -/
theorem punctNodeDef_mem_mefTHHyps {n base h idx d k : Nat}
    (hidx : idx < 2 ^ h) (hd : d ≤ h) (hk : k ≤ 2 ^ d) :
    ⟨[punctWire base h idx d k], [punctNodeDef base h idx d k]⟩ ∈
      monoExtHyps base (mefTHDefs n base h) ∧
    ⟨[punctNodeDef base h idx d k], [punctWire base h idx d k]⟩ ∈
      monoExtHyps base (mefTHDefs n base h) := by
  unfold mefTHDefs
  rw [monoExtHyps_append, treeAllDefs_length]
  set rest := (List.range (2 ^ h)).flatMap fun i => punctPathDefs base h i
  have hk_lt : k < pathLevelStride h := by
    have : 2 ^ d ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hd
    dsimp only [pathLevelStride]; omega
  set inner := d * pathLevelStride h + k
  have hinner_lt : inner < pathVarCount h := by
    dsimp only [inner, pathVarCount]
    have h1 : (d + 1) * pathLevelStride h ≤ (h + 1) * pathLevelStride h :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (d + 1) * pathLevelStride h = d * pathLevelStride h + pathLevelStride h := by ring
    omega
  set j := idx * pathVarCount h + inner
  have hj : j < rest.length := by
    dsimp only [rest, j]
    rw [length_flatMap_const _ _ (pathVarCount h) (fun i _ => punctPathDefs_length base h i),
      List.length_range]
    have h1 : (idx + 1) * pathVarCount h ≤ 2 ^ h * pathVarCount h :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (idx + 1) * pathVarCount h = idx * pathVarCount h + pathVarCount h := by ring
    omega
  have hget : rest[j]'hj = punctNodeDef base h idx d k := by
    have h1 := getElem_flatMap_range_const (f := fun i => punctPathDefs base h i)
      (m := 2 ^ h) (L := pathVarCount h) (idx := idx) (slot := inner)
      (fun i _ => punctPathDefs_length base h i) hidx hinner_lt
    dsimp only at h1
    have h2 := getElem_flatMap_range_const (f := fun d' => punctLevelDefs base h idx d')
      (m := h + 1) (L := pathLevelStride h) (idx := d) (slot := k)
      (fun d' _ => punctLevelDefs_length base h idx d') (by omega) hk_lt
    dsimp only at h2
    let pth := punctPathDefs base h idx
    let lvl := punctLevelDefs base h idx d
    trans pth[inner]'(by dsimp only [pth]; rw [punctPathDefs_length]; exact hinner_lt)
    · exact h1
    · trans lvl[k]'(by dsimp only [lvl]; rw [punctLevelDefs_length]; exact hk_lt)
      · exact h2
      · simp only [lvl, punctLevelDefs, List.getElem_map, List.getElem_range, hk, ↓reduceIte]
  have hmem := mem_monoExtHyps_of_getElem (base := base + treeVarCount h) hj
  rw [hget] at hmem
  have hwire : punctWire base h idx d k = .var (base + treeVarCount h + j) := by
    simp only [punctWire, hk, ↓reduceIte, punctNodeIdx, punctBase, j, inner, Nat.add_assoc]
  rw [← hwire] at hmem
  exact ⟨List.mem_append_right _ hmem.1, List.mem_append_right _ hmem.2⟩

/-! ## Section 3: Polynomial-Width `MEF` Proofs of All AGP Threshold & Slice Axioms -/

/-- Root-level unpunctured threshold wire `mefTH base h k` (`TH_k(x)` of size `1`). -/
abbrev mefTH (base h k : Nat) : MonoForm :=
  treeWire base h h 0 k

/-- Root-level punctured threshold wire `mefTHDel base h idx k` (`TH_k(x_{-idx})` of size `1`). -/
abbrev mefTHDel (base h idx k : Nat) : MonoForm :=
  punctWire base h idx h k

/-- Linear sequent-width budget `mefTHWidth h := 16 * 2 ^ h + 32` for all `MEF` threshold
circuit proofs (replacing the quasi-polynomial `thWidth h` of formula-only `MLK`). -/
def mefTHWidth (h : Nat) : Nat :=
  16 * 2 ^ h + 32

/-- Helper: lift `⟨[φ], [ψ]⟩` to `⟨[φ₁], [ψ₁]⟩` via two `cut`s against defining sequents in `hyps`. -/
private theorem mlk_wrap_ext_def {hyps avail : List MonoSequent} {w s : Nat}
    {eL dL eR dR : MonoForm} {Γ Δ : List MonoForm}
    (hL_def : ⟨[eL], [dL]⟩ ∈ hyps)
    (hR_def : ⟨[dR], [eR]⟩ ∈ hyps)
    (hbody : MLKDerives hyps avail w ⟨dL :: Γ, dR :: Δ⟩ s)
    (hw1 : (⟨eL :: Γ, dR :: Δ⟩ : MonoSequent).size ≤ w)
    (hw2 : (⟨eL :: Γ, eR :: Δ⟩ : MonoSequent).size ≤ w)
    (hwL : (⟨eL :: Γ, dL :: (dR :: Δ)⟩ : MonoSequent).size ≤ w)
    (hwR : (⟨dR :: (eL :: Γ), eR :: Δ⟩ : MonoSequent).size ≤ w)
    (hw_extL : (⟨[eL], [dL]⟩ : MonoSequent).size ≤ w)
    (hw_extR : (⟨[dR], [eR]⟩ : MonoSequent).size ≤ w) :
    MLKDerives hyps avail w ⟨eL :: Γ, eR :: Δ⟩ (s + 8) := by
  have h1 := MLKDerives.hyp (avail := avail) hL_def hw_extL
  have h1w := MLKDerives.struct (Γ' := eL :: Γ) (Δ' := dL :: (dR :: Δ)) h1
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) hwL
  have hbodyw := MLKDerives.struct (Γ' := dL :: (eL :: Γ)) (Δ' := dR :: Δ) hbody
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
    (fun x hx => hx) (by
      simp only [MonoSequent.size, MonoForm.listSize] at hwL hw1 ⊢; omega)
  have hcut1 := MLKDerives.cut dL h1w hbodyw hw1
  have h2 := MLKDerives.hyp (avail := avail) hR_def hw_extR
  have h2w := MLKDerives.struct (Γ' := dR :: (eL :: Γ)) (Δ' := eR :: Δ) h2
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) hwR
  have hcut1w := MLKDerives.struct (Γ' := eL :: Γ) (Δ' := dR :: (eR :: Δ)) hcut1
    (fun x hx => hx)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
    (by simp only [MonoSequent.size, MonoForm.listSize] at hwR ⊢; omega)
  have hcut2 := MLKDerives.cut dR hcut1w h2w hw2
  exact hcut2.mono (Nat.le_refl _) (by omega)

/-- Helper: lift two derivations `φ₁, Γ ⊢ ψ₁` and `φ₂, Γ ⊢ ψ₂` to `φ₁ ∧ φ₂, Γ ⊢ ψ₁ ∧ ψ₂`. -/
private theorem mef_and_mono_ctx {hyps avail : List MonoSequent} {w s₁ s₂ : Nat}
    {φ₁ φ₂ ψ₁ ψ₂ : MonoForm} {Γ : List MonoForm}
    (h1 : MLKDerives hyps avail w ⟨φ₁ :: Γ, [ψ₁]⟩ s₁)
    (h2 : MLKDerives hyps avail w ⟨φ₂ :: Γ, [ψ₂]⟩ s₂)
    (hw : φ₁.size + φ₂.size + ψ₁.size + ψ₂.size + MonoForm.listSize Γ + 4 ≤ w) :
    MLKDerives hyps avail w ⟨(φ₁.and φ₂) :: Γ, [ψ₁.and ψ₂]⟩ (s₁ + s₂ + 3) := by
  have hL1 := MLKDerives.andL1 (ψ := φ₂) h1 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  have hL2 := MLKDerives.andL2 (φ := φ₁) h2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  exact (MLKDerives.andR hL1 hL2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)).mono
    (Nat.le_refl _) (by omega)

/-- Helper: lift two derivations `φ₁ ⊢ ψ₁, Δ` and `φ₂ ⊢ ψ₂, Δ` to `φ₁ ∧ φ₂ ⊢ ψ₁ ∧ ψ₂, Δ`. -/
private theorem mef_and_mono_rhs_ctx {hyps avail : List MonoSequent} {w s₁ s₂ : Nat}
    {φ₁ φ₂ ψ₁ ψ₂ : MonoForm} {Δ : List MonoForm}
    (h1 : MLKDerives hyps avail w ⟨[φ₁], ψ₁ :: Δ⟩ s₁)
    (h2 : MLKDerives hyps avail w ⟨[φ₂], ψ₂ :: Δ⟩ s₂)
    (hw : φ₁.size + φ₂.size + ψ₁.size + ψ₂.size + MonoForm.listSize Δ + 4 ≤ w) :
    MLKDerives hyps avail w ⟨[φ₁.and φ₂], (ψ₁.and ψ₂) :: Δ⟩ (s₁ + s₂ + 3) := by
  have hL1 := MLKDerives.andL1 (ψ := φ₂) h1 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  have hL2 := MLKDerives.andL2 (φ := φ₁) h2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)
  exact (MLKDerives.andR hL1 hL2 (by
    simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size]; omega)).mono
    (Nat.le_refl _) (by omega)

/-- **Boundary 0 in `MEF` (`⊢ treeWire base h d b 0`):** proved bottom-up in `≤ 8 * 2 ^ d - 4`
lines and linear width `≤ mefTHWidth h`. -/
theorem mef_tree_zero {n base h : Nat} {hyps avail : List MonoSequent}
    (hhyps : ∀ S ∈ monoExtHyps base (mefTHDefs n base h), S ∈ hyps) :
    ∀ (d b : Nat), d ≤ h → b < 2 ^ (h - d) →
      MLKDerives hyps avail (mefTHWidth h) ⟨[], [treeWire base h d b 0]⟩ (8 * 2 ^ d - 4)
  | 0, b, hd, hb => by
      have hdef := hhyps _ (treeNodeDef_mem_mefTHHyps (n := n) (base := base) hd hb (Nat.zero_le _)).2
      dsimp only [treeNodeDef] at hdef
      have htop := MLKDerives.topR (hyps := hyps) (avail := avail) (w := mefTHWidth h)
        (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, mefTHWidth])
      have htopw := MLKDerives.struct (Γ' := []) (Δ' := [.top, treeWire base h 0 b 0]) htop
        (fun _ h => nomatch h) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, treeWire_size, mefTHWidth])
      have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdef
        (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, treeWire_size, mefTHWidth])
      exact (MLKDerives.cut .top htopw hhy
        (by simp [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth])).mono
        (Nat.le_refl _) (by decide)
  | d + 1, b, hd, hb => by
      have hbL : 2 * b < 2 ^ (h - d) := by
        have heq : h - d = (h - (d + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; omega
      have hbR : 2 * b + 1 < 2 ^ (h - d) := by
        have heq : h - d = (h - (d + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ]; omega
      have ihL := mef_tree_zero (avail := avail) hhyps d (2 * b) (by omega) hbL
      have ihR := mef_tree_zero (avail := avail) hhyps d (2 * b + 1) (by omega) hbR
      have hand := MLKDerives.andR ihL ihR (by
        simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, treeWire_size, mefTHWidth])
      have hdef := hhyps _ (treeNodeDef_mem_mefTHHyps (n := n) (base := base) hd hb (Nat.zero_le _)).2
      have hdef_eq : treeNodeDef n base h (d + 1) b 0 =
          MonoForm.and (treeWire base h d (2 * b) 0) (treeWire base h d (2 * b + 1) 0) := by
        simp [treeNodeDef, MonoForm.bigOr]
      rw [hdef_eq] at hdef
      have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdef (by
        simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, treeWire_size, mefTHWidth])
      have handw := MLKDerives.struct (Γ' := [])
        (Δ' := [MonoForm.and (treeWire base h d (2 * b) 0) (treeWire base h d (2 * b + 1) 0),
          treeWire base h (d + 1) b 0]) hand
        (fun _ h => nomatch h) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, treeWire_size, mefTHWidth])
      have hcut := MLKDerives.cut _ handw hhy (by
        simp [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth])
      refine hcut.mono (Nat.le_refl _) ?_
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
      omega

/-- **Boundary 0 for Punctured Paths in `MEF` (`⊢ punctWire base h idx d 0`):** proved in
`≤ 8 * 2 ^ d - 4` lines and linear width `≤ mefTHWidth h`. -/
theorem mef_punct_zero {n base h idx : Nat} {hyps avail : List MonoSequent}
    (hhyps : ∀ S ∈ monoExtHyps base (mefTHDefs n base h), S ∈ hyps)
    (hidx : idx < 2 ^ h) :
    ∀ (d : Nat), d ≤ h →
      MLKDerives hyps avail (mefTHWidth h) ⟨[], [punctWire base h idx d 0]⟩ (8 * 2 ^ d - 4)
  | 0, hd => by
      have hdef := hhyps _ (punctNodeDef_mem_mefTHHyps (n := n) (base := base) hidx hd (Nat.zero_le _)).2
      dsimp only [punctNodeDef] at hdef
      have htop := MLKDerives.topR (hyps := hyps) (avail := avail) (w := mefTHWidth h)
        (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, mefTHWidth])
      have htopw := MLKDerives.struct (Γ' := []) (Δ' := [.top, punctWire base h idx 0 0]) htop
        (fun _ h => nomatch h) (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size, mefTHWidth])
      have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdef
        (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size, mefTHWidth])
      exact (MLKDerives.cut .top htopw hhy
        (by simp [MonoSequent.size, MonoForm.listSize, punctWire_size, mefTHWidth])).mono
        (Nat.le_refl _) (by decide)
  | d + 1, hd => by
      have hb_lt : idx / 2 ^ (d + 1) < 2 ^ (h - (d + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        rw [← Nat.pow_add, Nat.sub_add_cancel hd]
        exact hidx
      have hpow_sub : 2 ^ (h - d) = 2 * 2 ^ (h - (d + 1)) := by
        have heq : h - d = (h - (d + 1)) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hbL : 2 * (idx / 2 ^ (d + 1)) < 2 ^ (h - d) := by omega
      have hbR : 2 * (idx / 2 ^ (d + 1)) + 1 < 2 ^ (h - d) := by omega
      have ihP := mef_punct_zero (avail := avail) hhyps hidx d (by omega)
      have hdef := hhyps _ (punctNodeDef_mem_mefTHHyps (n := n) (base := base) hidx hd (Nat.zero_le _)).2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
      by_cases hpar : (idx / 2 ^ d) % 2 = 0
      · have ihT := mef_tree_zero (avail := avail) hhyps d (2 * (idx / 2 ^ (d + 1)) + 1) (by omega) hbR
        have hand := MLKDerives.andR ihP ihT (by
          simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size, treeWire_size,
            mefTHWidth])
        have hdef_eq : punctNodeDef base h idx (d + 1) 0 =
            MonoForm.and (punctWire base h idx d 0)
              (treeWire base h d (2 * (idx / 2 ^ (d + 1)) + 1) 0) := by
          simp [punctNodeDef, hpar, MonoForm.bigOr]
        rw [hdef_eq] at hdef
        have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdef (by
          simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size, treeWire_size,
            mefTHWidth])
        have handw := MLKDerives.struct (Γ' := [])
          (Δ' := [MonoForm.and (punctWire base h idx d 0)
            (treeWire base h d (2 * (idx / 2 ^ (d + 1)) + 1) 0),
            punctWire base h idx (d + 1) 0]) hand
          (fun _ h => nomatch h)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size,
            treeWire_size, mefTHWidth])
        exact (MLKDerives.cut _ handw hhy (by
          simp [MonoSequent.size, MonoForm.listSize, punctWire_size, mefTHWidth])).mono
          (Nat.le_refl _) (by omega)
      · have ihT := mef_tree_zero (avail := avail) hhyps d (2 * (idx / 2 ^ (d + 1))) (by omega) hbL
        have hand := MLKDerives.andR ihT ihP (by
          simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size, treeWire_size,
            mefTHWidth])
        have hdef_eq : punctNodeDef base h idx (d + 1) 0 =
            MonoForm.and (treeWire base h d (2 * (idx / 2 ^ (d + 1))) 0)
              (punctWire base h idx d 0) := by
          simp [punctNodeDef, hpar, MonoForm.bigOr]
        rw [hdef_eq] at hdef
        have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdef (by
          simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size, treeWire_size,
            mefTHWidth])
        have handw := MLKDerives.struct (Γ' := [])
          (Δ' := [MonoForm.and (treeWire base h d (2 * (idx / 2 ^ (d + 1))) 0)
            (punctWire base h idx d 0), punctWire base h idx (d + 1) 0]) hand
          (fun _ h => nomatch h)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size,
            treeWire_size, mefTHWidth])
        exact (MLKDerives.cut _ handw hhy (by
          simp [MonoSequent.size, MonoForm.listSize, punctWire_size, mefTHWidth])).mono
          (Nat.le_refl _) (by omega)

/-- **Boundary Overflow in `MEF` (`treeWire base h d b k ⊢` for `k > 2 ^ d`):** 1 line (`botL`). -/
theorem mef_tree_gt {base h d b k : Nat} {hyps avail : List MonoSequent} (hk : 2 ^ d < k) :
    MLKDerives hyps avail (mefTHWidth h) ⟨[treeWire base h d b k], []⟩ 1 := by
  have hbot : treeWire base h d b k = .bot := by simp [treeWire, Nat.not_le.mpr hk]
  rw [hbot]
  exact MLKDerives.botL (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, mefTHWidth])

/-- **Boundary Overflow for Punctured Paths (`punctWire base h idx d k ⊢` for `k > 2 ^ d`):**
1 line (`botL`). -/
theorem mef_punct_gt {base h idx d k : Nat} {hyps avail : List MonoSequent} (hk : 2 ^ d < k) :
    MLKDerives hyps avail (mefTHWidth h) ⟨[punctWire base h idx d k], []⟩ 1 := by
  have hbot : punctWire base h idx d k = .bot := by simp [punctWire, Nat.not_le.mpr hk]
  rw [hbot]
  exact MLKDerives.botL (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, mefTHWidth])

/-- Positive slice-duality targets at level `d` on the punctured path of `idx`:
`x_idx, punctWire(d, k) ⊢ treeWire(d, idx / 2^d, k + 1)` for `k = 0 .. 2 ^ d`. -/
def mefSlicePosTargets (n base h idx d : Nat) : List MonoSequent :=
  (List.range (2 ^ d + 1)).map fun k =>
    ⟨[inputLeaf n idx, punctWire base h idx d k],
     [treeWire base h d (idx / 2 ^ d) (k + 1)]⟩

/-- Negative slice-duality targets at level `d` on the punctured path of `idx`:
`treeWire(d, idx / 2^d, k + 1) ⊢ x_idx, punctWire(d, k + 1)` for `k = 0 .. 2 ^ d - 1`. -/
def mefSliceNegTargets (n base h idx d : Nat) : List MonoSequent :=
  (List.range (2 ^ d)).map fun k =>
    ⟨[treeWire base h d (idx / 2 ^ d) (k + 1)],
     [inputLeaf n idx, punctWire base h idx d (k + 1)]⟩

/-- Polynomial line budget for `MEF` slice-duality path induction: `128 * (2 ^ d) ^ 3`. -/
def mefSlicePathSteps (d : Nat) : Nat :=
  128 * (2 ^ d) ^ 3

/-- Helper: child block index arithmetic along the binary path of `idx`. -/
private theorem div_pow2_child_left {idx d : Nat} (hpar : (idx / 2 ^ d) % 2 = 0) :
    idx / 2 ^ d = 2 * (idx / 2 ^ (d + 1)) := by
  have h1 : idx / 2 ^ (d + 1) = (idx / 2 ^ d) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  omega

/-- Helper: right-child block index arithmetic along the binary path of `idx`. -/
private theorem div_pow2_child_right {idx d : Nat} (hpar : (idx / 2 ^ d) % 2 ≠ 0) :
    idx / 2 ^ d = 2 * (idx / 2 ^ (d + 1)) + 1 := by
  have h1 : idx / 2 ^ (d + 1) = (idx / 2 ^ d) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  omega

/-- **Simultaneous Positive Slice-Duality in `MEF` (`x_i, TH_k(x_{-i}) ⊢ TH_{k+1}(x)`):**
derives every target in `mefSlicePosTargets n base h idx d` in `≤ 128 * (2 ^ d) ^ 3` lines
and linear width `≤ mefTHWidth h`! -/
theorem mef_slice_duality_pos_all {n base h idx : Nat} {hyps avail : List MonoSequent}
    (hhyps : ∀ S ∈ monoExtHyps base (mefTHDefs n base h), S ∈ hyps)
    (hidx : idx < 2 ^ h) :
    ∀ (d : Nat), d ≤ h →
      MLKDerivesAll hyps avail (mefTHWidth h) (mefSlicePosTargets n base h idx d)
        (mefSlicePathSteps d)
  | 0, hd => by
      have hleaf_sz := (inputLeaf_size_maxVar n idx).1
      -- `k = 0`: `x_idx, punctWire(0, 0) ⊢ treeWire(0, idx, 1)` via `x_idx ⊢ x_idx` + `treeNodeDef`
      have hk0 : MLKDerives hyps avail (mefTHWidth h)
          ⟨[inputLeaf n idx, punctWire base h idx 0 0],
           [treeWire base h 0 idx 1]⟩ 5 := by
        have hdefR := hhyps _ (treeNodeDef_mem_mefTHHyps (n := n) (base := base) hd
          (by simpa using hidx) (by decide : 1 ≤ 2 ^ 0)).2
        dsimp only [treeNodeDef] at hdefR
        have hax := MLKDerives.ax (hyps := hyps) (avail := avail) (w := mefTHWidth h)
          (inputLeaf n idx) (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, mefTHWidth])
        have haxw := MLKDerives.struct
          (Γ' := [inputLeaf n idx, punctWire base h idx 0 0])
          (Δ' := [inputLeaf n idx, treeWire base h 0 idx 1]) hax
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])
        have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdefR
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size, mefTHWidth])
        have hhyw := MLKDerives.struct
          (Γ' := [inputLeaf n idx, inputLeaf n idx, punctWire base h idx 0 0])
          (Δ' := [treeWire base h 0 idx 1]) hhy
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun x hx => hx)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])
        exact (MLKDerives.cut (inputLeaf n idx) haxw hhyw (by
          simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])).mono (Nat.le_refl _) (by decide)
      -- `k = 1`: `x_idx, punctWire(0, 1) ⊢ treeWire(0, idx, 2) = ⊥` via `punctNodeDef(0, 1) = ⊥`
      have hk1 : MLKDerives hyps avail (mefTHWidth h)
          ⟨[inputLeaf n idx, punctWire base h idx 0 1],
           [treeWire base h 0 idx 2]⟩ 5 := by
        have hdefL := hhyps _ (punctNodeDef_mem_mefTHHyps (n := n) (base := base) hidx hd
          (by decide : 1 ≤ 2 ^ 0)).1
        dsimp only [punctNodeDef] at hdefL
        have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdefL
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, punctWire_size, mefTHWidth])
        have hhyw := MLKDerives.struct
          (Γ' := [inputLeaf n idx, punctWire base h idx 0 1])
          (Δ' := [.bot, treeWire base h 0 idx 2]) hhy
          (fun x hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz, punctWire_size,
            treeWire_size, mefTHWidth])
        have hbot := MLKDerives.botL (hyps := hyps) (avail := avail) (w := mefTHWidth h)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, mefTHWidth])
        have hbotw := MLKDerives.struct
          (Γ' := [.bot, inputLeaf n idx, punctWire base h idx 0 1])
          (Δ' := [treeWire base h 0 idx 2]) hbot
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (fun _ h => nomatch h)
          (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz, punctWire_size,
            treeWire_size, mefTHWidth])
        exact (MLKDerives.cut .bot hhyw hbotw (by
          simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])).mono (Nat.le_refl _) (by decide)
      have hall := MLKDerivesAll.of_forall (s := 5) (mefSlicePosTargets n base h idx 0) (fun T hT => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
        have hkl : k < 2 := by simpa using List.mem_range.mp hk
        simp only [Nat.pow_zero, Nat.div_one]
        match k, hkl with
        | 0, _ => exact hk0
        | 1, _ => exact hk1)
      exact hall.mono (Nat.le_refl _) (by simp [mefSlicePosTargets, mefSlicePathSteps])
  | d + 1, hd => by
      have hleaf_sz := (inputLeaf_size_maxVar n idx).1
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hpow_le : 2 ^ d ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
      have hb_lt : idx / 2 ^ (d + 1) < 2 ^ (h - (d + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        rw [← Nat.pow_add, Nat.sub_add_cancel hd]
        exact hidx
      have ih := mef_slice_duality_pos_all (avail := avail) hhyps hidx d (by omega)
      set avail' := mefSlicePosTargets n base h idx d ++ avail
      have hstep_one : ∀ T ∈ mefSlicePosTargets n base h idx (d + 1),
          MLKDerives hyps avail' (mefTHWidth h) T ((2 ^ d + 1) * (2 ^ d + 11) + 12) := by
        intro T hT
        obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hT
        have hk_le : k ≤ 2 ^ (d + 1) := by have := List.mem_range.mp hk_rng; omega
        set b := idx / 2 ^ (d + 1)
        have hdefL := hhyps _ (punctNodeDef_mem_mefTHHyps (n := n) (base := base) hidx hd hk_le).1
        have hsz_dL : (punctNodeDef base h idx (d + 1) k).size ≤ 4 * 2 ^ h + 5 :=
          punctNodeDef_size_le base h idx (d + 1) k hd
        -- Derive `punctNodeDef(d+1, k), x_idx ⊢ treeWire(d+1, b, k+1)` first, then cut with `hdefL`!
        have hbody : MLKDerives hyps avail' (mefTHWidth h)
            ⟨[punctNodeDef base h idx (d + 1) k, inputLeaf n idx],
             [treeWire base h (d + 1) b (k + 1)]⟩ ((2 ^ d + 1) * (2 ^ d + 11) + 6) := by
          -- Split on whether `k + 1 ≤ 2^(d+1)` (normal) or `k = 2^(d+1)` (`treeWire = .bot`)!
          by_cases hgt : 2 ^ (d + 1) < k + 1
          · have hkeq : k = 2 ^ (d + 1) := by omega
            subst hkeq
            have hR_bot : treeWire base h (d + 1) b (2 ^ (d + 1) + 1) = .bot := by
              simp [treeWire]
            rw [hR_bot]
            set m := min (2 ^ (d + 1)) (2 ^ d)
            by_cases hpar : (idx / 2 ^ d) % 2 = 0
            · have hchild := div_pow2_child_left hpar
              set terms := (List.range (m + 1)).map fun i =>
                MonoForm.and (punctWire base h idx d i)
                  (treeWire base h d (2 * b + 1) (2 ^ (d + 1) - i))
              have hL_eq : punctNodeDef base h idx (d + 1) (2 ^ (d + 1)) = MonoForm.bigOr terms := by
                simp [punctNodeDef, hpar, terms, m, b]
              have hterm : ∀ φ ∈ terms,
                  MLKDerives hyps avail' (mefTHWidth h) ⟨[φ, inputLeaf n idx], [.bot]⟩ 5 := by
                intro φ hφ
                obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
                have hi_le : i ≤ 2 ^ d := by have := List.mem_range.mp hi_rng; dsimp only [m] at this; omega
                by_cases hilt : i < 2 ^ d
                · have hbot := mef_tree_gt (base := base) (h := h) (d := d) (b := 2 * b + 1)
                    (k := 2 ^ (d + 1) - i) (hyps := hyps) (avail := avail') (by omega)
                  have hand := MLKDerives.andL2 (φ := punctWire base h idx d i)
                    (Γ := [inputLeaf n idx]) (Δ := [.bot])
                    (MLKDerives.struct hbot
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (fun _ h => nomatch h)
                      (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        treeWire_size, mefTHWidth]))
                    (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                      punctWire_size, treeWire_size, mefTHWidth])
                  exact hand.mono (Nat.le_refl _) (by omega)
                · have hieq : i = 2 ^ d := by omega
                  subst hieq
                  have hm_av : (⟨[inputLeaf n idx, punctWire base h idx d (2 ^ d)],
                      [treeWire base h d (idx / 2 ^ d) (2 ^ d + 1)]⟩ : MonoSequent) ∈ avail' :=
                    List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                  have hbot_eq : treeWire base h d (idx / 2 ^ d) (2 ^ d + 1) = .bot := by
                    simp [treeWire]
                  rw [hbot_eq] at hm_av
                  have hsw := MLKDerives.struct
                    (Γ' := [punctWire base h idx d (2 ^ d), inputLeaf n idx]) (Δ' := [.bot])
                    (MLKDerives.of_mem (hyps := hyps) (w := mefTHWidth h) hm_av)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                    (fun x hx => hx)
                    (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                      punctWire_size, mefTHWidth])
                  exact (MLKDerives.andL1
                    (ψ := treeWire base h d (2 * b + 1) (2 ^ (d + 1) - 2 ^ d)) hsw
                    (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                      punctWire_size, treeWire_size, mefTHWidth])).mono (Nat.le_refl _) (by omega)
              rw [hL_eq]
              have hbigL := MLKDerives.bigOrL terms hterm (by
                rw [← hL_eq]
                simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz, mefTHWidth]
                omega)
              have hlen : terms.length ≤ 2 ^ d + 1 := by simp [terms, m]
              refine hbigL.mono (Nat.le_refl _) ?_
              have hmul : terms.length * (5 + 1) ≤ (2 ^ d + 1) * (2 ^ d + 11) :=
                Nat.mul_le_mul hlen (by omega)
              omega
            · have hchild := div_pow2_child_right hpar
              set terms := (List.range (m + 1)).map fun i =>
                MonoForm.and (treeWire base h d (2 * b) i)
                  (punctWire base h idx d (2 ^ (d + 1) - i))
              have hL_eq : punctNodeDef base h idx (d + 1) (2 ^ (d + 1)) = MonoForm.bigOr terms := by
                simp [punctNodeDef, hpar, terms, m, b]
              have hterm : ∀ φ ∈ terms,
                  MLKDerives hyps avail' (mefTHWidth h) ⟨[φ, inputLeaf n idx], [.bot]⟩ 5 := by
                intro φ hφ
                obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
                have hi_le : i ≤ 2 ^ d := by have := List.mem_range.mp hi_rng; dsimp only [m] at this; omega
                by_cases hilt : i < 2 ^ d
                · have hbot := mef_punct_gt (base := base) (h := h) (idx := idx) (d := d)
                    (k := 2 ^ (d + 1) - i) (hyps := hyps) (avail := avail') (by omega)
                  have hand := MLKDerives.andL2 (φ := treeWire base h d (2 * b) i)
                    (Γ := [inputLeaf n idx]) (Δ := [.bot])
                    (MLKDerives.struct hbot
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (fun _ h => nomatch h)
                      (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        punctWire_size, mefTHWidth]))
                    (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                      punctWire_size, treeWire_size, mefTHWidth])
                  exact hand.mono (Nat.le_refl _) (by omega)
                · have hieq : i = 2 ^ d := by omega
                  subst hieq
                  have hdiff : 2 ^ (d + 1) - 2 ^ d = 2 ^ d := by
                    rw [hpow]; exact Nat.add_sub_cancel _ _
                  rw [hdiff]
                  have hm_av : (⟨[inputLeaf n idx, punctWire base h idx d (2 ^ d)],
                      [treeWire base h d (idx / 2 ^ d) (2 ^ d + 1)]⟩ : MonoSequent) ∈ avail' :=
                    List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                  have hbot_eq : treeWire base h d (idx / 2 ^ d) (2 ^ d + 1) = .bot := by
                    simp [treeWire]
                  rw [hbot_eq] at hm_av
                  have hsw := MLKDerives.struct
                    (Γ' := [punctWire base h idx d (2 ^ d), inputLeaf n idx]) (Δ' := [.bot])
                    (MLKDerives.of_mem (hyps := hyps) (w := mefTHWidth h) hm_av)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                    (fun x hx => hx)
                    (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                      punctWire_size, mefTHWidth])
                  exact (MLKDerives.andL2 (φ := treeWire base h d (2 * b) (2 ^ d)) hsw
                    (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                      punctWire_size, treeWire_size, mefTHWidth])).mono (Nat.le_refl _) (by omega)
              rw [hL_eq]
              have hbigL := MLKDerives.bigOrL terms hterm (by
                rw [← hL_eq]
                simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz, mefTHWidth]
                omega)
              have hlen : terms.length ≤ 2 ^ d + 1 := by simp [terms, m]
              refine hbigL.mono (Nat.le_refl _) ?_
              have hmul : terms.length * (5 + 1) ≤ (2 ^ d + 1) * (2 ^ d + 11) :=
                Nat.mul_le_mul hlen (by omega)
              omega
          · -- Normal case: `k + 1 ≤ 2 ^ (d + 1)`, so we derive `punctNodeDef ⊢ treeNodeDef`
            -- and cut with `treeNodeDef ⊢ treeWire`!
            have hkle1 : k + 1 ≤ 2 ^ (d + 1) := by omega
            have hdefR := hhyps _ (treeNodeDef_mem_mefTHHyps (n := n) (base := base) hd hb_lt hkle1).2
            have hsz_dR : (treeNodeDef n base h (d + 1) b (k + 1)).size ≤ 4 * 2 ^ h + 5 :=
              treeNodeDef_size_le n base h (d + 1) b (k + 1) hd
            set m0 := min k (2 ^ d)
            set m1 := min (k + 1) (2 ^ d)
            set terms1 := (List.range (m1 + 1)).map fun i =>
              MonoForm.and (treeWire base h d (2 * b) i)
                (treeWire base h d (2 * b + 1) (k + 1 - i))
            have hR_eq : treeNodeDef n base h (d + 1) b (k + 1) = MonoForm.bigOr terms1 := by
              simp [treeNodeDef, hkle1, terms1, m1]
            have hlen1 : terms1.length ≤ 2 ^ d + 1 := by simp [terms1, m1]
            have hsz_bigR : (MonoForm.bigOr terms1).size ≤ 4 * 2 ^ h + 5 := by
              rw [← hR_eq]; exact hsz_dR
            have hmain : MLKDerives hyps avail' (mefTHWidth h)
                ⟨[punctNodeDef base h idx (d + 1) k, inputLeaf n idx],
                 [MonoForm.bigOr terms1]⟩ ((2 ^ d + 1) * (2 ^ d + 11) + 2) := by
              by_cases hpar : (idx / 2 ^ d) % 2 = 0
              · have hchild := div_pow2_child_left hpar
                set terms0 := (List.range (m0 + 1)).map fun i =>
                  MonoForm.and (punctWire base h idx d i)
                    (treeWire base h d (2 * b + 1) (k - i))
                have hL_eq : punctNodeDef base h idx (d + 1) k = MonoForm.bigOr terms0 := by
                  simp [punctNodeDef, hk_le, hpar, terms0, m0, b]
                have hterm : ∀ φ ∈ terms0,
                    MLKDerives hyps avail' (mefTHWidth h)
                      ⟨[φ, inputLeaf n idx], [MonoForm.bigOr terms1]⟩ (2 ^ d + 10) := by
                  intro φ hφ
                  obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
                  have hi_le : i ≤ m0 := by have := List.mem_range.mp hi_rng; omega
                  have hi_pow : i ≤ 2 ^ d := by dsimp only [m0] at hi_le; omega
                  by_cases hilt : i < 2 ^ d
                  · have hm_av : (⟨[inputLeaf n idx, punctWire base h idx d i],
                        [treeWire base h d (idx / 2 ^ d) (i + 1)]⟩ : MonoSequent) ∈ avail' :=
                      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                    rw [hchild] at hm_av
                    have hL1 := MLKDerives.struct
                      (Γ' := [punctWire base h idx d i, inputLeaf n idx])
                      (Δ' := [treeWire base h d (2 * b) (i + 1)])
                      (MLKDerives.of_mem (hyps := hyps) (w := mefTHWidth h) hm_av)
                      (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                      (fun x hx => hx)
                      (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
                        treeWire_size, mefTHWidth])
                    have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := mefTHWidth h)
                      (treeWire base h d (2 * b + 1) (k - i))
                      (by simp [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth])
                    have hR1 := MLKDerives.struct
                      (Γ' := [treeWire base h d (2 * b + 1) (k - i), inputLeaf n idx])
                      (Δ' := [treeWire base h d (2 * b + 1) (k - i)]) hax
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (fun x hx => hx)
                      (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size,
                        mefTHWidth])
                    have hand := mef_and_mono_ctx hL1 hR1 (by
                      simp [MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size, mefTHWidth])
                    have hi1_le : i + 1 ≤ m1 := by dsimp only [m0, m1] at hi_le ⊢; omega
                    have hsub_eq : k + 1 - (i + 1) = k - i := by omega
                    have hmem1 : MonoForm.and (treeWire base h d (2 * b) (i + 1))
                        (treeWire base h d (2 * b + 1) (k - i)) ∈ terms1 := by
                      rw [← hsub_eq]
                      exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
                    have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
                      simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        punctWire_size, treeWire_size, mefTHWidth]; omega)
                    exact hbigR.mono (Nat.le_refl _) (by omega)
                  · have hieq : i = 2 ^ d := by omega
                    subst hieq
                    have hm_av : (⟨[inputLeaf n idx, punctWire base h idx d (2 ^ d)],
                        [treeWire base h d (idx / 2 ^ d) (2 ^ d + 1)]⟩ : MonoSequent) ∈ avail' :=
                      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                    have hbot_eq : treeWire base h d (idx / 2 ^ d) (2 ^ d + 1) = .bot := by
                      simp [treeWire]
                    rw [hbot_eq] at hm_av
                    have hsw := MLKDerives.struct
                      (Γ' := [punctWire base h idx d (2 ^ d), inputLeaf n idx])
                      (Δ' := [.bot, MonoForm.bigOr terms1])
                      (MLKDerives.of_mem (hyps := hyps) (w := mefTHWidth h) hm_av)
                      (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        punctWire_size, mefTHWidth]; omega)
                    have hbotL := MLKDerives.botL (hyps := hyps) (avail := avail')
                      (w := mefTHWidth h)
                      (by simp [MonoSequent.size, MonoForm.listSize, MonoForm.size, mefTHWidth])
                    have hbotw := MLKDerives.struct
                      (Γ' := [.bot, punctWire base h idx d (2 ^ d), inputLeaf n idx])
                      (Δ' := [MonoForm.bigOr terms1]) hbotL
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (fun _ h => nomatch h)
                      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        punctWire_size, mefTHWidth]; omega)
                    have hcut := MLKDerives.cut .bot hsw hbotw (by
                      simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
                        mefTHWidth]; omega)
                    exact (MLKDerives.andL1 (ψ := treeWire base h d (2 * b + 1) (k - 2 ^ d)) hcut
                      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        punctWire_size, treeWire_size, mefTHWidth]; omega)).mono
                      (Nat.le_refl _) (by omega)
                rw [hL_eq]
                have hbigL := MLKDerives.bigOrL terms0 hterm (by
                  rw [← hL_eq]
                  simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, mefTHWidth]; omega)
                have hlen0 : terms0.length ≤ 2 ^ d + 1 := by simp [terms0, m0]
                refine hbigL.mono (Nat.le_refl _) ?_
                have hmul : terms0.length * (2 ^ d + 10 + 1) ≤ (2 ^ d + 1) * (2 ^ d + 11) :=
                  Nat.mul_le_mul_right _ hlen0
                omega
              · have hchild := div_pow2_child_right hpar
                set terms0 := (List.range (m0 + 1)).map fun i =>
                  MonoForm.and (treeWire base h d (2 * b) i)
                    (punctWire base h idx d (k - i))
                have hL_eq : punctNodeDef base h idx (d + 1) k = MonoForm.bigOr terms0 := by
                  simp [punctNodeDef, hk_le, hpar, terms0, m0, b]
                have hterm : ∀ φ ∈ terms0,
                    MLKDerives hyps avail' (mefTHWidth h)
                      ⟨[φ, inputLeaf n idx], [MonoForm.bigOr terms1]⟩ (2 ^ d + 10) := by
                  intro φ hφ
                  obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
                  have hi_le : i ≤ m0 := by have := List.mem_range.mp hi_rng; omega
                  have hi_k : i ≤ k := by dsimp only [m0] at hi_le; omega
                  by_cases hki_gt : 2 ^ d < k - i
                  · have hbot := mef_punct_gt (base := base) (h := h) (idx := idx) (d := d)
                      (k := k - i) (hyps := hyps) (avail := avail') hki_gt
                    have hand := MLKDerives.andL2 (φ := treeWire base h d (2 * b) i)
                      (Γ := [inputLeaf n idx]) (Δ := [MonoForm.bigOr terms1])
                      (MLKDerives.struct hbot
                        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                        (fun _ h => nomatch h)
                        (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz,
                          punctWire_size, mefTHWidth]; omega))
                      (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        punctWire_size, treeWire_size, mefTHWidth]; omega)
                    exact hand.mono (Nat.le_refl _) (by omega)
                  · have hR_eq_sub : k + 1 - i = (k - i) + 1 := by omega
                    have hm_av : (⟨[inputLeaf n idx, punctWire base h idx d (k - i)],
                        [treeWire base h d (idx / 2 ^ d) ((k - i) + 1)]⟩ : MonoSequent) ∈ avail' :=
                      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                    rw [hchild, ← hR_eq_sub] at hm_av
                    have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := mefTHWidth h)
                      (treeWire base h d (2 * b) i)
                      (by simp [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth])
                    have hL1 := MLKDerives.struct
                      (Γ' := [treeWire base h d (2 * b) i, inputLeaf n idx])
                      (Δ' := [treeWire base h d (2 * b) i]) hax
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (fun x hx => hx)
                      (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size,
                        mefTHWidth])
                    have hR1 := MLKDerives.struct
                      (Γ' := [punctWire base h idx d (k - i), inputLeaf n idx])
                      (Δ' := [treeWire base h d (2 * b + 1) (k + 1 - i)])
                      (MLKDerives.of_mem (hyps := hyps) (w := mefTHWidth h) hm_av)
                      (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                      (fun x hx => hx)
                      (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
                        treeWire_size, mefTHWidth])
                    have hand := mef_and_mono_ctx hL1 hR1 (by
                      simp [MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size, mefTHWidth])
                    have hi_le1 : i ≤ m1 := by dsimp only [m0, m1] at hi_le ⊢; omega
                    have hmem1 : MonoForm.and (treeWire base h d (2 * b) i)
                        (treeWire base h d (2 * b + 1) (k + 1 - i)) ∈ terms1 :=
                      List.mem_map_of_mem (List.mem_range.mpr (by omega))
                    have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
                      simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                        punctWire_size, treeWire_size, mefTHWidth]; omega)
                    exact hbigR.mono (Nat.le_refl _) (by omega)
                rw [hL_eq]
                have hbigL := MLKDerives.bigOrL terms0 hterm (by
                  rw [← hL_eq]
                  simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, mefTHWidth]; omega)
                have hlen0 : terms0.length ≤ 2 ^ d + 1 := by simp [terms0, m0]
                refine hbigL.mono (Nat.le_refl _) ?_
                have hmul : terms0.length * (2 ^ d + 10 + 1) ≤ (2 ^ d + 1) * (2 ^ d + 11) :=
                  Nat.mul_le_mul_right _ hlen0
                omega
            rw [hR_eq] at hdefR
            have hhyR := MLKDerives.hyp (avail := avail') (w := mefTHWidth h) hdefR (by
              simp only [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth]; omega)
            have hmainw := MLKDerives.struct
              (Γ' := [punctNodeDef base h idx (d + 1) k, inputLeaf n idx])
              (Δ' := [MonoForm.bigOr terms1, treeWire base h (d + 1) b (k + 1)]) hmain
              (fun x hx => hx)
              (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
              (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size,
                mefTHWidth]; omega)
            have hhyRw := MLKDerives.struct
              (Γ' := [MonoForm.bigOr terms1, punctNodeDef base h idx (d + 1) k, inputLeaf n idx])
              (Δ' := [treeWire base h (d + 1) b (k + 1)]) hhyR
              (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
              (fun x hx => hx)
              (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size,
                mefTHWidth]; omega)
            exact (MLKDerives.cut (MonoForm.bigOr terms1) hmainw hhyRw (by
              simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size,
                mefTHWidth]; omega)).mono (Nat.le_refl _) (by omega)
        -- Now cut `punctWire(d+1, k) ⊢ punctNodeDef(d+1, k)` (`hdefL`) with `hbody`!
        have hhyL := MLKDerives.hyp (avail := avail') (w := mefTHWidth h) hdefL (by
          simp only [MonoSequent.size, MonoForm.listSize, punctWire_size, mefTHWidth]; omega)
        have hhyLw := MLKDerives.struct
          (Γ' := [inputLeaf n idx, punctWire base h idx (d + 1) k])
          (Δ' := [punctNodeDef base h idx (d + 1) k, treeWire base h (d + 1) b (k + 1)]) hhyL
          (fun x hx => by
            rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
            treeWire_size, mefTHWidth]; omega)
        have hbodyw := MLKDerives.struct
          (Γ' := [punctNodeDef base h idx (d + 1) k, inputLeaf n idx,
                  punctWire base h idx (d + 1) k])
          (Δ' := [treeWire base h (d + 1) b (k + 1)]) hbody
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun x hx => hx)
          (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
            treeWire_size, mefTHWidth]; omega)
        exact (MLKDerives.cut (punctNodeDef base h idx (d + 1) k) hhyLw hbodyw (by
          simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])).mono (Nat.le_refl _) (by omega)
      have hall_top := MLKDerivesAll.of_forall (mefSlicePosTargets n base h idx (d + 1)) hstep_one
      have hcomb := MLKDerivesAll.append ih hall_top
      have hfin : MLKDerivesAll hyps avail (mefTHWidth h)
          (mefSlicePosTargets n base h idx (d + 1))
          (mefSlicePathSteps d +
            (mefSlicePosTargets n base h idx (d + 1)).length *
              ((2 ^ d + 1) * (2 ^ d + 11) + 12)) := by
        intro b hb
        obtain ⟨b', hm, hl, hp, hs⟩ := hcomb b hb
        exact ⟨b', fun T hT => hm T (List.mem_append_right _ hT), hl, hp, hs⟩
      refine hfin.mono (Nat.le_refl _) ?_
      have hlen_top : (mefSlicePosTargets n base h idx (d + 1)).length = 2 ^ (d + 1) + 1 := by
        simp [mefSlicePosTargets]
      rw [hlen_top]
      dsimp only [mefSlicePathSteps]
      have hpow' : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow']
      set N := 2 ^ d
      have hN : 1 ≤ N := Nat.pow_pos (by decide)
      have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
      have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
      have h1_N3 : 1 ≤ N ^ 3 := Nat.le_trans hN (Nat.le_trans hN2 hN3)
      have hN_N3 : N ≤ N ^ 3 := Nat.le_trans hN2 hN3
      have hlhs : 128 * N ^ 3 + (2 * N + 1) * ((N + 1) * (N + 11) + 12) =
          130 * N ^ 3 + 25 * N ^ 2 + 58 * N + 23 := by ring
      have hrhs : 128 * (2 * N) ^ 3 = 1024 * N ^ 3 := by ring
      omega

/-- **AGP Positive Slice-Duality in `MEF` (`x_i, mefTHDel(i, k) ⊢ mefTH(k + 1)`):**
strictly polynomial line count `≤ 128 * (2 ^ h) ^ 3` and linear width `≤ mefTHWidth h`! -/
theorem mef_slice_duality_pos {n base h idx k : Nat} {hyps avail : List MonoSequent}
    (hhyps : ∀ S ∈ monoExtHyps base (mefTHDefs n base h), S ∈ hyps)
    (hidx : idx < 2 ^ h) :
    MLKDerives hyps avail (mefTHWidth h)
      ⟨[inputLeaf n idx, mefTHDel base h idx k], [mefTH base h (k + 1)]⟩
      (mefSlicePathSteps h) := by
  by_cases hk : k ≤ 2 ^ h
  · have hdiv : idx / 2 ^ h = 0 := Nat.div_eq_of_lt hidx
    have hm : (⟨[inputLeaf n idx, mefTHDel base h idx k],
        [mefTH base h (k + 1)]⟩ : MonoSequent) ∈ mefSlicePosTargets n base h idx h := by
      dsimp only [mefSlicePosTargets, mefTHDel, mefTH]
      rw [← hdiv]
      exact List.mem_map_of_mem (List.mem_range.mpr (by omega))
    exact MLKDerivesAll.extract (mef_slice_duality_pos_all hhyps hidx h (Nat.le_refl _)) hm
  · have hbot := mef_punct_gt (base := base) (h := h) (idx := idx) (d := h) (k := k)
      (hyps := hyps) (avail := avail) (by omega)
    have hleaf_sz := (inputLeaf_size_maxVar n idx).1
    have hpos : 2 ≤ mefSlicePathSteps h := by
      have : 1 ≤ (2 ^ h) ^ 3 := Nat.pow_pos (Nat.pow_pos (by decide))
      dsimp only [mefSlicePathSteps]; omega
    exact (MLKDerives.struct hbot
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => nomatch h)
      (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
        mefTHWidth])).mono (Nat.le_refl _) hpos

/-- **Simultaneous Negative Slice-Duality in `MEF` (`TH_{k+1}(x) ⊢ x_i, TH_{k+1}(x_{-i})`):**
derives every target in `mefSliceNegTargets n base h idx d` in `≤ 128 * (2 ^ d) ^ 3` lines
and linear width `≤ mefTHWidth h`! -/
theorem mef_slice_duality_neg_all {n base h idx : Nat} {hyps avail : List MonoSequent}
    (hhyps : ∀ S ∈ monoExtHyps base (mefTHDefs n base h), S ∈ hyps)
    (hidx : idx < 2 ^ h) :
    ∀ (d : Nat), d ≤ h →
      MLKDerivesAll hyps avail (mefTHWidth h) (mefSliceNegTargets n base h idx d)
        (mefSlicePathSteps d)
  | 0, hd => by
      have hleaf_sz := (inputLeaf_size_maxVar n idx).1
      -- Only `k = 0`: `treeWire(0, idx, 1) ⊢ x_idx, punctWire(0, 1)` via `treeNodeDef(0, idx, 1) = x_idx`
      have hk0 : MLKDerives hyps avail (mefTHWidth h)
          ⟨[treeWire base h 0 idx 1],
           [inputLeaf n idx, punctWire base h idx 0 1]⟩ 4 := by
        have hdefL := hhyps _ (treeNodeDef_mem_mefTHHyps (n := n) (base := base) hd
          (by simpa using hidx) (by decide : 1 ≤ 2 ^ 0)).1
        dsimp only [treeNodeDef] at hdefL
        have hhy := MLKDerives.hyp (avail := avail) (w := mefTHWidth h) hdefL
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size, mefTHWidth])
        exact (MLKDerives.struct hhy (fun x hx => hx)
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])).mono (Nat.le_refl _) (by decide)
      have hall := MLKDerivesAll.of_forall (s := 4) (mefSliceNegTargets n base h idx 0) (fun T hT => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
        have hkl : k = 0 := by simpa using List.mem_range.mp hk
        subst hkl
        simpa [Nat.pow_zero, Nat.div_one] using hk0)
      exact hall.mono (Nat.le_refl _) (by simp [mefSliceNegTargets, mefSlicePathSteps])
  | d + 1, hd => by
      have hleaf_sz := (inputLeaf_size_maxVar n idx).1
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hb_lt : idx / 2 ^ (d + 1) < 2 ^ (h - (d + 1)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
        rw [← Nat.pow_add, Nat.sub_add_cancel hd]
        exact hidx
      have ih := mef_slice_duality_neg_all (avail := avail) hhyps hidx d (by omega)
      set avail' := mefSliceNegTargets n base h idx d ++ avail
      have hstep_one : ∀ T ∈ mefSliceNegTargets n base h idx (d + 1),
          MLKDerives hyps avail' (mefTHWidth h) T ((2 ^ d + 1) * (9 * 2 ^ d + 12) + 12) := by
        intro T hT
        obtain ⟨k, hk_rng, rfl⟩ := List.mem_map.mp hT
        have hk_lt : k < 2 ^ (d + 1) := List.mem_range.mp hk_rng
        have hkle1 : k + 1 ≤ 2 ^ (d + 1) := by omega
        set b := idx / 2 ^ (d + 1)
        have hdefL := hhyps _ (treeNodeDef_mem_mefTHHyps (n := n) (base := base) hd hb_lt hkle1).1
        have hdefR := hhyps _ (punctNodeDef_mem_mefTHHyps (n := n) (base := base) hidx hd hkle1).2
        have hsz_dL : (treeNodeDef n base h (d + 1) b (k + 1)).size ≤ 4 * 2 ^ h + 5 :=
          treeNodeDef_size_le n base h (d + 1) b (k + 1) hd
        have hsz_dR : (punctNodeDef base h idx (d + 1) (k + 1)).size ≤ 4 * 2 ^ h + 5 :=
          punctNodeDef_size_le base h idx (d + 1) (k + 1) hd
        set m := min (k + 1) (2 ^ d)
        set terms0 := (List.range (m + 1)).map fun i =>
          MonoForm.and (treeWire base h d (2 * b) i)
            (treeWire base h d (2 * b + 1) (k + 1 - i))
        have hL_eq : treeNodeDef n base h (d + 1) b (k + 1) = MonoForm.bigOr terms0 := by
          simp [treeNodeDef, hkle1, terms0, m]
        have hbody : MLKDerives hyps avail' (mefTHWidth h)
            ⟨[treeNodeDef n base h (d + 1) b (k + 1)],
             [punctNodeDef base h idx (d + 1) (k + 1), inputLeaf n idx]⟩
            ((2 ^ d + 1) * (9 * 2 ^ d + 12) + 2) := by
          by_cases hpar : (idx / 2 ^ d) % 2 = 0
          · have hchild := div_pow2_child_left hpar
            set terms1 := (List.range (m + 1)).map fun i =>
              MonoForm.and (punctWire base h idx d i)
                (treeWire base h d (2 * b + 1) (k + 1 - i))
            have hR_eq : punctNodeDef base h idx (d + 1) (k + 1) = MonoForm.bigOr terms1 := by
              simp [punctNodeDef, hkle1, hpar, terms1, m, b]
            have hsz_bigR : (MonoForm.bigOr terms1).size ≤ 4 * 2 ^ h + 5 := by
              rw [← hR_eq]; exact hsz_dR
            have hlen1 : terms1.length ≤ 2 ^ d + 1 := by simp [terms1, m]
            have hterm : ∀ φ ∈ terms0,
                MLKDerives hyps avail' (mefTHWidth h)
                  ⟨[φ], [MonoForm.bigOr terms1, inputLeaf n idx]⟩ (9 * 2 ^ d + 11) := by
              intro φ hφ
              obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
              have hi_le : i ≤ m := by have := List.mem_range.mp hi_rng; omega
              have hi_pow : i ≤ 2 ^ d := by dsimp only [m] at hi_le; omega
              have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := mefTHWidth h)
                (treeWire base h d (2 * b + 1) (k + 1 - i))
                (by simp [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth])
              have hR1 := MLKDerives.struct
                (Γ' := [treeWire base h d (2 * b + 1) (k + 1 - i)])
                (Δ' := [treeWire base h d (2 * b + 1) (k + 1 - i), inputLeaf n idx]) hax
                (fun x hx => hx)
                (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size, mefTHWidth])
              have hL1 : MLKDerives hyps avail' (mefTHWidth h)
                  ⟨[treeWire base h d (2 * b) i],
                   [punctWire base h idx d i, inputLeaf n idx]⟩ (8 * 2 ^ d + 2) := by
                cases i with
                | zero =>
                    have hz := mef_punct_zero hhyps hidx (avail := avail') d (by omega)
                    exact (MLKDerives.struct
                      (Γ' := [treeWire base h d (2 * b) 0])
                      (Δ' := [punctWire base h idx d 0, inputLeaf n idx]) hz
                      (fun _ h => nomatch h)
                      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                      (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
                        treeWire_size, mefTHWidth])).mono (Nat.le_refl _) (by omega)
                | succ i' =>
                    have hm_av : (⟨[treeWire base h d (idx / 2 ^ d) (i' + 1)],
                        [inputLeaf n idx, punctWire base h idx d (i' + 1)]⟩ : MonoSequent) ∈
                        avail' :=
                      List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                    rw [hchild] at hm_av
                    exact (MLKDerives.struct
                      (Γ' := [treeWire base h d (2 * b) (i' + 1)])
                      (Δ' := [punctWire base h idx d (i' + 1), inputLeaf n idx])
                      (MLKDerives.of_mem (hyps := hyps) (w := mefTHWidth h) hm_av)
                      (fun x hx => hx)
                      (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                      (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
                        treeWire_size, mefTHWidth])).mono (Nat.le_refl _) (by omega)
              have hand := mef_and_mono_rhs_ctx hL1 hR1 (by
                simp [MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size, mefTHWidth])
              have hmem1 : MonoForm.and (punctWire base h idx d i)
                  (treeWire base h d (2 * b + 1) (k + 1 - i)) ∈ terms1 :=
                List.mem_map_of_mem (List.mem_range.mpr (by omega))
              have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
                simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                  treeWire_size, mefTHWidth]; omega)
              exact hbigR.mono (Nat.le_refl _) (by omega)
            rw [hL_eq, hR_eq]
            have hbigL := MLKDerives.bigOrL terms0 hterm (by
              rw [← hL_eq]
              simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, mefTHWidth]; omega)
            have hlen0 : terms0.length ≤ 2 ^ d + 1 := by simp [terms0, m]
            refine hbigL.mono (Nat.le_refl _) ?_
            have hmul : terms0.length * (9 * 2 ^ d + 11 + 1) ≤ (2 ^ d + 1) * (9 * 2 ^ d + 12) :=
              Nat.mul_le_mul_right _ hlen0
            omega
          · have hchild := div_pow2_child_right hpar
            set terms1 := (List.range (m + 1)).map fun i =>
              MonoForm.and (treeWire base h d (2 * b) i)
                (punctWire base h idx d (k + 1 - i))
            have hR_eq : punctNodeDef base h idx (d + 1) (k + 1) = MonoForm.bigOr terms1 := by
              simp [punctNodeDef, hkle1, hpar, terms1, m, b]
            have hsz_bigR : (MonoForm.bigOr terms1).size ≤ 4 * 2 ^ h + 5 := by
              rw [← hR_eq]; exact hsz_dR
            have hlen1 : terms1.length ≤ 2 ^ d + 1 := by simp [terms1, m]
            have hterm : ∀ φ ∈ terms0,
                MLKDerives hyps avail' (mefTHWidth h)
                  ⟨[φ], [MonoForm.bigOr terms1, inputLeaf n idx]⟩ (9 * 2 ^ d + 11) := by
              intro φ hφ
              obtain ⟨i, hi_rng, rfl⟩ := List.mem_map.mp hφ
              have hi_le : i ≤ m := by have := List.mem_range.mp hi_rng; omega
              by_cases hgtR : 2 ^ d < k + 1 - i
              · have hbot := mef_tree_gt (base := base) (h := h) (d := d) (b := 2 * b + 1)
                  (k := k + 1 - i) (hyps := hyps) (avail := avail') hgtR
                have hand := MLKDerives.andL2 (φ := treeWire base h d (2 * b) i)
                  (Γ := []) (Δ := [MonoForm.bigOr terms1, inputLeaf n idx])
                  (MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h) (by
                    simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size,
                      mefTHWidth]; omega))
                  (by simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                    treeWire_size, mefTHWidth]; omega)
                exact hand.mono (Nat.le_refl _) (by omega)
              · have hax := MLKDerives.ax (hyps := hyps) (avail := avail') (w := mefTHWidth h)
                  (treeWire base h d (2 * b) i)
                  (by simp [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth])
                have hL1 := MLKDerives.struct
                  (Γ' := [treeWire base h d (2 * b) i])
                  (Δ' := [treeWire base h d (2 * b) i, inputLeaf n idx]) hax
                  (fun x hx => hx)
                  (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                  (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size,
                    mefTHWidth])
                have hR1 : MLKDerives hyps avail' (mefTHWidth h)
                    ⟨[treeWire base h d (2 * b + 1) (k + 1 - i)],
                     [punctWire base h idx d (k + 1 - i), inputLeaf n idx]⟩ (8 * 2 ^ d + 2) := by
                  generalize hj : k + 1 - i = j at hgtR ⊢
                  cases j with
                  | zero =>
                      have hz := mef_punct_zero hhyps hidx (avail := avail') d (by omega)
                      exact (MLKDerives.struct
                        (Γ' := [treeWire base h d (2 * b + 1) 0])
                        (Δ' := [punctWire base h idx d 0, inputLeaf n idx]) hz
                        (fun _ h => nomatch h)
                        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
                        (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
                          treeWire_size, mefTHWidth])).mono (Nat.le_refl _) (by omega)
                  | succ j' =>
                      have hm_av : (⟨[treeWire base h d (idx / 2 ^ d) (j' + 1)],
                          [inputLeaf n idx, punctWire base h idx d (j' + 1)]⟩ : MonoSequent) ∈
                          avail' :=
                        List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
                      rw [hchild] at hm_av
                      exact (MLKDerives.struct
                        (Γ' := [treeWire base h d (2 * b + 1) (j' + 1)])
                        (Δ' := [punctWire base h idx d (j' + 1), inputLeaf n idx])
                        (MLKDerives.of_mem (hyps := hyps) (w := mefTHWidth h) hm_av)
                        (fun x hx => hx)
                        (fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
                        (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size,
                          treeWire_size, mefTHWidth])).mono (Nat.le_refl _) (by omega)
                have hand := mef_and_mono_rhs_ctx hL1 hR1 (by
                  simp [MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size, mefTHWidth])
                have hmem1 : MonoForm.and (treeWire base h d (2 * b) i)
                    (punctWire base h idx d (k + 1 - i)) ∈ terms1 :=
                  List.mem_map_of_mem (List.mem_range.mpr (by omega))
                have hbigR := MLKDerives.bigOrR terms1 hmem1 hand (by
                  simp only [MonoSequent.size, MonoForm.listSize, MonoForm.size, hleaf_sz,
                    treeWire_size, mefTHWidth]; omega)
                exact hbigR.mono (Nat.le_refl _) (by omega)
            rw [hL_eq, hR_eq]
            have hbigL := MLKDerives.bigOrL terms0 hterm (by
              rw [← hL_eq]
              simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, mefTHWidth]; omega)
            have hlen0 : terms0.length ≤ 2 ^ d + 1 := by simp [terms0, m]
            refine hbigL.mono (Nat.le_refl _) ?_
            have hmul : terms0.length * (9 * 2 ^ d + 11 + 1) ≤ (2 ^ d + 1) * (9 * 2 ^ d + 12) :=
              Nat.mul_le_mul_right _ hlen0
            omega
        have hwrap := mlk_wrap_ext_def hdefL hdefR hbody
          (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size, mefTHWidth]; omega)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])
          (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, treeWire_size, mefTHWidth]; omega)
          (by simp only [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth]; omega)
          (by simp only [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth]; omega)
          (by simp only [MonoSequent.size, MonoForm.listSize, punctWire_size, mefTHWidth]; omega)
        have hsw := MLKDerives.struct
          (Γ' := [treeWire base h (d + 1) b (k + 1)])
          (Δ' := [inputLeaf n idx, punctWire base h idx (d + 1) (k + 1)]) hwrap
          (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])
        exact hsw.mono (Nat.le_refl _) (by omega)
      have hall_top := MLKDerivesAll.of_forall (mefSliceNegTargets n base h idx (d + 1)) hstep_one
      have hcomb := MLKDerivesAll.append ih hall_top
      have hfin : MLKDerivesAll hyps avail (mefTHWidth h)
          (mefSliceNegTargets n base h idx (d + 1))
          (mefSlicePathSteps d +
            (mefSliceNegTargets n base h idx (d + 1)).length *
              ((2 ^ d + 1) * (9 * 2 ^ d + 12) + 12)) := by
        intro b hb
        obtain ⟨b', hm, hl, hp, hs⟩ := hcomb b hb
        exact ⟨b', fun T hT => hm T (List.mem_append_right _ hT), hl, hp, hs⟩
      refine hfin.mono (Nat.le_refl _) ?_
      have hlen_top : (mefSliceNegTargets n base h idx (d + 1)).length = 2 ^ (d + 1) := by
        simp [mefSliceNegTargets]
      rw [hlen_top]
      dsimp only [mefSlicePathSteps]
      have hpow' : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow']
      set N := 2 ^ d
      have hN : 1 ≤ N := Nat.pow_pos (by decide)
      have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
      have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
      have hN_N3 : N ≤ N ^ 3 := Nat.le_trans hN2 hN3
      have hlhs : 128 * N ^ 3 + 2 * N * ((N + 1) * (9 * N + 12) + 12) =
          146 * N ^ 3 + 42 * N ^ 2 + 48 * N := by ring
      have hrhs : 128 * (2 * N) ^ 3 = 1024 * N ^ 3 := by ring
      omega

/-- **AGP Negative Slice-Duality in `MEF` (`mefTH(k) ⊢ x_i, mefTHDel(i, k)` for any `k : Nat`):**
strictly polynomial line count `≤ 128 * (2 ^ h) ^ 3` and linear width `≤ mefTHWidth h`! -/
theorem mef_slice_duality_neg_any {n base h idx k : Nat} {hyps avail : List MonoSequent}
    (hhyps : ∀ S ∈ monoExtHyps base (mefTHDefs n base h), S ∈ hyps)
    (hidx : idx < 2 ^ h) :
    MLKDerives hyps avail (mefTHWidth h)
      ⟨[mefTH base h k], [inputLeaf n idx, mefTHDel base h idx k]⟩
      (mefSlicePathSteps h) := by
  have hleaf_sz := (inputLeaf_size_maxVar n idx).1
  cases k with
  | zero =>
      have hz := mef_punct_zero hhyps hidx (avail := avail) h (Nat.le_refl _)
      have hstep : 8 * 2 ^ h - 4 + 1 ≤ mefSlicePathSteps h := by
        dsimp only [mefSlicePathSteps]
        set N := 2 ^ h
        have hN : 1 ≤ N := Nat.pow_pos (by decide)
        have hN2 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left N hN
        have hN3 : N ^ 2 ≤ N ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hN
        omega
      exact (MLKDerives.struct hz (fun _ h => nomatch h)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
          mefTHWidth])).mono (Nat.le_refl _) hstep
  | succ k' =>
      by_cases hk : k' < 2 ^ h
      · have hdiv : idx / 2 ^ h = 0 := Nat.div_eq_of_lt hidx
        have hm : (⟨[mefTH base h (k' + 1)],
            [inputLeaf n idx, mefTHDel base h idx (k' + 1)]⟩ : MonoSequent) ∈
            mefSliceNegTargets n base h idx h := by
          dsimp only [mefSliceNegTargets, mefTH, mefTHDel]
          rw [← hdiv]
          exact List.mem_map_of_mem (List.mem_range.mpr hk)
        exact MLKDerivesAll.extract (mef_slice_duality_neg_all hhyps hidx h (Nat.le_refl _)) hm
      · have hbot := mef_tree_gt (base := base) (h := h) (d := h) (b := 0) (k := k' + 1)
          (hyps := hyps) (avail := avail) (by omega)
        have hpos : 2 ≤ mefSlicePathSteps h := by
          have : 1 ≤ (2 ^ h) ^ 3 := Nat.pow_pos (Nat.pow_pos (by decide))
          dsimp only [mefSlicePathSteps]; omega
        exact (MLKDerives.struct hbot (fun x hx => hx) (fun _ h => nomatch h)
          (by simp [MonoSequent.size, MonoForm.listSize, hleaf_sz, punctWire_size, treeWire_size,
            mefTHWidth])).mono (Nat.le_refl _) hpos

/-- **AGP Slice-Partition Completeness in `MEF`:** given `MEF` derivations of
`mefTH(k), Γ ⊢ Δ, mefTH(k + 1)` for every `k ∈ {0, ..., 2 ^ h}` of line count `≤ s` and
width `≤ w` (with `mefTHWidth h + S.size + 4 ≤ w`), chaining all `2 ^ h + 1` slices with
`mef_tree_zero` and `mef_tree_gt` eliminates the threshold wires completely and derives `S`
in `≤ (2 ^ h + 1) * (s + 4) + 8 * 2 ^ h + 6` lines! -/
theorem mef_slice_partition_complete {n base h s w : Nat} (S : MonoSequent)
    {hyps avail : List MonoSequent}
    (hhyps : ∀ T ∈ monoExtHyps base (mefTHDefs n base h), T ∈ hyps)
    (hw : mefTHWidth h + S.size + 4 ≤ w)
    (hslices : ∀ k ≤ 2 ^ h,
      MLKDerives hyps avail w
        ⟨mefTH base h k :: S.lhs, S.rhs ++ [mefTH base h (k + 1)]⟩ s) :
    MLKDerives hyps avail w S ((2 ^ h + 1) * (s + 4) + 8 * 2 ^ h + 6) := by
  have hW_le : mefTHWidth h ≤ w := by omega
  have hchain : ∀ m ≤ 2 ^ h + 1,
      MLKDerives hyps avail w ⟨S.lhs, S.rhs ++ [mefTH base h m]⟩
        (8 * 2 ^ h + 2 + m * (s + 4)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hz := (mef_tree_zero hhyps (avail := avail) h 0 (Nat.le_refl _) (by simp)).mono
          hW_le (Nat.le_refl _)
        have hsw := MLKDerives.struct (Γ' := S.lhs) (Δ' := S.rhs ++ [mefTH base h 0]) hz
          (fun _ h => nomatch h)
          (fun x hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_append_right _ List.mem_cons_self)
          (by
            simp only [MonoSequent.size, MonoForm.listSize_append, MonoForm.listSize,
              treeWire_size, mefTHWidth] at hw ⊢; omega)
        exact hsw.mono (Nat.le_refl _) (by omega)
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep := hslices m (by omega)
        have hprev' := MLKDerives.struct
          (Γ' := S.lhs) (Δ' := mefTH base h m :: (S.rhs ++ [mefTH base h (m + 1)])) hprev
          (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_append.mp hx with hxL | hxR
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ hxL)
            · rw [List.mem_singleton.mp hxR]; exact List.mem_cons_self)
          (by
            simp only [MonoSequent.size, MonoForm.listSize_append, MonoForm.listSize,
              treeWire_size, mefTHWidth] at hw ⊢; omega)
        have hcut := MLKDerives.cut (mefTH base h m) hprev' hstep (by
          simp only [MonoSequent.size, MonoForm.listSize_append, MonoForm.listSize,
            treeWire_size, mefTHWidth] at hw ⊢; omega)
        exact hcut.mono (Nat.le_refl _) (by
          have : (m + 1) * (s + 4) = m * (s + 4) + (s + 4) := by ring
          omega)
  have hall := hchain (2 ^ h + 1) (Nat.le_refl _)
  have hgt := (mef_tree_gt (base := base) (h := h) (d := h) (b := 0) (k := 2 ^ h + 1)
    (hyps := hyps) (avail := avail) (by omega)).mono hW_le (Nat.le_refl _)
  have hall' := MLKDerives.struct
    (Γ' := S.lhs) (Δ' := mefTH base h (2 ^ h + 1) :: S.rhs) hall (fun x hx => hx)
    (fun x hx => by
      rcases List.mem_append.mp hx with hxL | hxR
      · exact List.mem_cons_of_mem _ hxL
      · rw [List.mem_singleton.mp hxR]; exact List.mem_cons_self)
    (by simp only [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth] at hw ⊢; omega)
  have hgt' := MLKDerives.struct
    (Γ' := mefTH base h (2 ^ h + 1) :: S.lhs) (Δ' := S.rhs) hgt
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
    (fun _ h => nomatch h)
    (by simp only [MonoSequent.size, MonoForm.listSize, treeWire_size, mefTHWidth] at hw ⊢; omega)
  exact (MLKDerives.cut (mefTH base h (2 ^ h + 1)) hall' hgt' (by
    simp only [MonoSequent.size, mefTHWidth] at hw ⊢; omega)).mono (Nat.le_refl _) (by omega)

end PNP.MEFMonotoneThreshold
