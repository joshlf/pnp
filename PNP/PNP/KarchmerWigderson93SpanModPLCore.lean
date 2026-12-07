/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KarchmerWigderson93ModPBPDetCore
import Mathlib.FieldTheory.Finite.Basic

/-!
# Karchmer–Wigderson (1993): Span Programs, `Mod_p L / poly`, & `SL / poly ⊆ ⊕L / poly`

This module formalizes the characterization `SP_{𝔽_p}(poly) = Mod_p L / poly` and the inclusion
`SL / poly ⊆ SP_{𝔽_p}(poly) = Mod_p L / poly` (in particular `SL / poly ⊆ ⊕L / poly`) of
Karchmer and Wigderson (*SCT 1993*, `doi:10.1109/SCT.1993.336536`) atop
`PNP.KarchmerWigderson93ModPBPDetCore` and `PNP.PudlakSgallSpanProgramCore`:

1. **`Mod_p L / poly ⊆ SP_{𝔽_p}(poly)` & Finite Witness (Section 1):**
   - Compiles every `ModPBP F n` over any `[Field F]` into an equivalent `SpanProgram F n` of size
     `≤ 2 * B.edges.length` (`modPBPToSP_spec`) via flow-conservation rows and orthogonal duality.
   - Provides a computable `ZMod 2` specialization `mod2BPToSPComputable` and a
     `Classical.choice`-free `decide` witness on the complete `4`-vertex DAG (`rows = 16`,
     `cols = 9`, `32 / 64` accepting inputs, `0` mismatches).

2. **Finite-Field Random Projections & `SP_{𝔽_p}(poly) = Mod_p L / poly` (Section 2):**
   - Proves finite-field nonsingular-matrix density (`4 * |GL_k(F)| ≥ |M_k(F)|`), two-sided
     projection density (`16 * |{(L, R) : det(L A R) ≠ 0}| ≥ |M_{k×r}| · |M_{c×k}|`), and a
     deterministic hitting set of `≤ 11 * n + 1` pairs `(L_j, R_j)` over `{0, 1} ^ n`.
   - Composes `spCompressCols`, `sp_accepts_iff_rank_eq`, the rank hitting set, and `detModPBP` to
     prove `spToModPBP_spec` and `sp_poly_iff_modPL_poly`.

3. **`SL / poly ⊆ SP_{𝔽_p}(poly) = Mod_p L / poly` (Section 3):**
   - Defines undirected literal-labeled symmetric branching programs `SymmetricBP n` (`SL / poly`)
     and compiles any `SymmetricBP n` into an equivalent `SpanProgram F n` over every field `F` of
     size `≤ B.edges.length` (`symBPToSP_spec`), yielding `sl_poly_subset_modPL_poly` and
     `sl_poly_subset_parityL_poly`.

## Prior Art & References

- Mauricio Karchmer and Avi Wigderson (1993), *"On span programs"*, Proc. 8th Annual Structure in
  Complexity Theory Conference, pp. 102–111, `doi:10.1109/SCT.1993.336536`.
- Meena Mahajan and V. Vinay (1997), *"Determinant: combinatorics, algorithms, and complexity"*,
  Chicago Journal of Theoretical Computer Science 1997, Article 5.
- Pavel Pudlák and Jiří Sgall (1997), *"Algebraic models of computation and interpolation for
  algebraic proof systems"*, DIMACS Series **39**:279–295, `doi:10.1090/dimacs/039/15`.
- Credits external Lean 4 prior art in `https://github.com/cslib-community/cslib-frontier`
  (`Computability/Circuit/SpanProgram/*`, `Crypto/Protocols/SecretSharing/*`) without importing it.
-/

namespace PNP.KarchmerWigderson93SpanModPLCore

open scoped BigOperators Matrix
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.PudlakSgallSpanProgramCore
open PNP.KarchmerWigderson93ModPBPDetCore

/-! ## Section 1: `Mod_p L / poly ⊆ SP_{𝔽_p}(poly)` & `4`-Vertex DAG `decide` Witness -/

private def modPBPCols {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n) : Nat :=
  (B.verts - 1) + B.edges.length

private def vertColVec {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n)
    (v : Nat) : Fin (modPBPCols B) → F :=
  fun k => if k.val + 1 = v ∧ k.val < B.verts - 1 then 1 else 0

private def edgeColVec {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n)
    (idx : Nat) : Fin (modPBPCols B) → F :=
  fun k => if k.val = (B.verts - 1) + idx then 1 else 0

private def modPBPVertAlwaysRow {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (u : Fin (B.verts - 1)) : Fin (modPBPCols B) → F :=
  fun k =>
    (if 0 < u.val then -(vertColVec B u.val k) else 0) +
    ((List.finRange B.edges.length).map fun idx =>
      if (B.edges.get idx).src = u.val then edgeColVec B idx.val k else 0).sum

private def modPBPEdgePosRow {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (idx : Fin B.edges.length) : Fin (modPBPCols B) → F :=
  fun k => -(edgeColVec B idx.val k) + (B.edges.get idx).weight * vertColVec B (B.edges.get idx).dst k

private def modPBPEdgeNegRow {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (idx : Fin B.edges.length) : Fin (modPBPCols B) → F :=
  fun k => -(edgeColVec B idx.val k)

private def labeledEdgeIdxs {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n) :
    List (Fin B.edges.length × Lit n) :=
  (List.finRange B.edges.length).filterMap fun idx =>
    match (B.edges.get idx).label with
    | none => none
    | some l => some (idx, l)

private def uncondEdgeIdxs {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n) :
    List (Fin B.edges.length) :=
  (List.finRange B.edges.length).filter fun idx => (B.edges.get idx).label.isNone

/-- **Karchmer–Wigderson (1993) Direction 1 (`modPBPToSP`):**
Compiles any `ModPBP F n` over a field `F` into a `SpanProgram F n` of size `≤ 2 * B.edges.length`
using flow-conservation rows quotiented out via `spQuotientAlwaysActive`. -/
noncomputable def modPBPToSP {F : Type} [Field F] {n : Nat} (B : ModPBP F n) : SpanProgram F n :=
  let labs := labeledEdgeIdxs B
  let unconds := uncondEdgeIdxs B
  let base : SpanProgram F n :=
    { rows := 2 * labs.length
      cols := modPBPCols B
      label := fun r =>
        let p := labs.get ⟨r.val / 2, by omega⟩
        if r.val % 2 = 0 then p.2 else ⟨p.2.var, !p.2.sign⟩
      mat := fun r =>
        let p := labs.get ⟨r.val / 2, by omega⟩
        if r.val % 2 = 0 then modPBPEdgePosRow B p.1 else modPBPEdgeNegRow B p.1
      target := vertColVec B (B.verts - 1) }
  let alwaysRows : Fin ((B.verts - 1) + unconds.length) → (Fin (modPBPCols B) → F) :=
    fun j =>
      if h : j.val < B.verts - 1 then
        modPBPVertAlwaysRow B ⟨j.val, h⟩
      else
        modPBPEdgePosRow B (unconds.get ⟨j.val - (B.verts - 1), by omega⟩)
  spQuotientAlwaysActive base alwaysRows

private theorem vecDot_vertColVec {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n)
    {v : Nat} (hv1 : 1 ≤ v) (hv2 : v < B.verts) (w : Fin (modPBPCols B) → F) :
    vecDot (vertColVec B v) w = w ⟨v - 1, by dsimp [modPBPCols]; omega⟩ := by
  unfold vecDot vertColVec
  let k0 : Fin (modPBPCols B) := ⟨v - 1, by dsimp [modPBPCols]; omega⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0, (by omega : v - 1 + 1 = v), (by omega : v - 1 < B.verts - 1)]
  · intro k _ hne
    have hnot : ¬ (k.val + 1 = v ∧ k.val < B.verts - 1) := fun ⟨h, _⟩ =>
      hne (Fin.ext (by dsimp [k0]; omega))
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ k0) hm

private theorem vecDot_edgeColVec {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n)
    (idx : Fin B.edges.length) (w : Fin (modPBPCols B) → F) :
    vecDot (edgeColVec B idx.val) w = w ⟨(B.verts - 1) + idx.val, by dsimp [modPBPCols]; omega⟩ := by
  unfold vecDot edgeColVec
  let k0 : Fin (modPBPCols B) := ⟨(B.verts - 1) + idx.val, by dsimp [modPBPCols]; omega⟩
  rw [Finset.sum_eq_single k0]
  · simp [k0]
  · intro k _ hne
    have hnot : k.val ≠ (B.verts - 1) + idx.val := fun h => hne (Fin.ext h)
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ k0) hm

private theorem list_sum_map_eq_fin_sum {F : Type} [CommRing F] {α : Type}
    (l : List α) (g : α → F) :
    (l.map g).sum = ∑ idx : Fin l.length, g (l.get idx) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      change g a + (tl.map g).sum = ∑ idx : Fin (tl.length + 1), g ((a :: tl).get idx)
      rw [Fin.sum_univ_succ]; exact congrArg (g a + ·) ih

/-- **Karchmer–Wigderson (1993) Theorem (`modPBPToSP_spec`):**
Every `ModPBP F n` over any field `F` compiles into a `SpanProgram F n` of size
`≤ 2 * B.edges.length` accepting the exact same inputs. Proved cleanly via orthogonal duality
(`sp_rejects_iff_dual` + `pathCount_unique_linear_system`). -/
theorem modPBPToSP_spec {F : Type} [Field F] {n : Nat} (B : ModPBP F n) :
    (modPBPToSP B).size ≤ 2 * B.edges.length ∧
    ∀ x : Assignment n, spAccepts (modPBPToSP B) x ↔ B.Accepts x := by
  classical
  have hv2 := B.hverts
  let labs := labeledEdgeIdxs B
  let unconds := uncondEdgeIdxs B
  let base : SpanProgram F n :=
    { rows := 2 * labs.length
      cols := modPBPCols B
      label := fun r =>
        let p := labs.get ⟨r.val / 2, by omega⟩
        if r.val % 2 = 0 then p.2 else ⟨p.2.var, !p.2.sign⟩
      mat := fun r =>
        let p := labs.get ⟨r.val / 2, by omega⟩
        if r.val % 2 = 0 then modPBPEdgePosRow B p.1 else modPBPEdgeNegRow B p.1
      target := vertColVec B (B.verts - 1) }
  let alwaysRows : Fin ((B.verts - 1) + unconds.length) → (Fin (modPBPCols B) → F) :=
    fun j =>
      if h : j.val < B.verts - 1 then
        modPBPVertAlwaysRow B ⟨j.val, h⟩
      else
        modPBPEdgePosRow B (unconds.get ⟨j.val - (B.verts - 1), by omega⟩)
  have hq := spQuotientAlwaysActive_spec base alwaysRows
  have hlabs_le : labs.length ≤ B.edges.length := by
    calc labs.length ≤ (List.finRange B.edges.length).length := List.length_filterMap_le _ _
      _ = B.edges.length := List.length_finRange
  have hnegLit : ∀ (l : Lit n) (x : Assignment n),
      (Lit.mk l.var !l.sign).eval x = !(l.eval x) := by
    intro l x; dsimp only [Lit.eval]; cases l.sign <;> cases x l.var <;> rfl
  have hdot_pos : ∀ (idx : Fin B.edges.length) (w : Fin (modPBPCols B) → F),
      vecDot (modPBPEdgePosRow B idx) w =
        -(w ⟨(B.verts - 1) + idx.val, by dsimp only [modPBPCols]; omega⟩) +
        (B.edges.get idx).weight *
          w ⟨(B.edges.get idx).dst - 1, by
            have := B.hacyclic _ (List.get_mem B.edges idx); dsimp only [modPBPCols]; omega⟩ := by
    intro idx w
    have hac := B.hacyclic _ (List.get_mem B.edges idx)
    unfold vecDot modPBPEdgePosRow
    simp_rw [add_mul, neg_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    change -(vecDot (edgeColVec B idx.val) w) +
        (B.edges.get idx).weight * vecDot (vertColVec B (B.edges.get idx).dst) w = _
    rw [vecDot_edgeColVec B idx w, vecDot_vertColVec B (by omega) hac.2 w]
  have hdot_neg : ∀ (idx : Fin B.edges.length) (w : Fin (modPBPCols B) → F),
      vecDot (modPBPEdgeNegRow B idx) w =
        -(w ⟨(B.verts - 1) + idx.val, by dsimp only [modPBPCols]; omega⟩) := by
    intro idx w
    unfold vecDot modPBPEdgeNegRow
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    change -(vecDot (edgeColVec B idx.val) w) = _
    rw [vecDot_edgeColVec B idx w]
  have hdot_vert : ∀ (u : Fin (B.verts - 1)) (w : Fin (modPBPCols B) → F),
      vecDot (modPBPVertAlwaysRow B u) w =
        (if h0 : 0 < u.val then
          -(w ⟨u.val - 1, by dsimp only [modPBPCols]; omega⟩) else 0) +
        ∑ idx : Fin B.edges.length,
          if (B.edges.get idx).src = u.val then
            w ⟨(B.verts - 1) + idx.val, by dsimp only [modPBPCols]; omega⟩
          else 0 := by
    intro u w
    unfold vecDot modPBPVertAlwaysRow
    simp_rw [← Fin.sum_univ_def, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · by_cases h0 : 0 < u.val
      · simp only [h0, ↓reduceIte, ↓reduceDIte, neg_mul, Finset.sum_neg_distrib]
        change -(vecDot (vertColVec B u.val) w) = _
        rw [vecDot_vertColVec B (by omega) (by omega) w]
      · simp [h0]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      by_cases hs : (B.edges.get idx).src = u.val
      · simp only [hs, ↓reduceIte]; exact vecDot_edgeColVec B idx w
      · simp only [hs, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  -- Combine `base` and `alwaysRows` into a single `SpanProgram` on `x` via duality:
  -- `spAccepts (modPBPToSP B) x ↔ ¬ ∃ w, ⟨target, w⟩ = 1 ∧ (active base rows ⊥ w) ∧ (alwaysRows ⊥ w)`.
  have hdual_iff : ∀ x : Assignment n,
      ¬ spAccepts (modPBPToSP B) x ↔
      ∃ w : Fin (modPBPCols B) → F,
        vecDot base.target w = 1 ∧
        (∀ r : Fin base.rows, (base.label r).eval x = true → vecDot (base.mat r) w = 0) ∧
        (∀ j : Fin ((B.verts - 1) + unconds.length), vecDot (alwaysRows j) w = 0) := by
    intro x
    change ¬ spAccepts (spQuotientAlwaysActive base alwaysRows) x ↔ _
    rw [hq.2.2 x]
    -- Use `sp_rejects_iff_dual` on the combined span program (dummy lit `true` on `n + 1` vars).
    let comb : SpanProgram F (n + 1) :=
      { rows := base.rows + ((B.verts - 1) + unconds.length)
        cols := modPBPCols B
        label := fun i =>
          if h : i.val < base.rows then
            let l := base.label ⟨i.val, h⟩
            ⟨⟨l.var.val, by omega⟩, l.sign⟩
          else ⟨⟨n, by omega⟩, true⟩
        mat := fun i =>
          if h : i.val < base.rows then base.mat ⟨i.val, h⟩
          else alwaysRows ⟨i.val - base.rows, by omega⟩
        target := base.target }
    let x' : Assignment (n + 1) := fun v => if h : v.val < n then x ⟨v.val, h⟩ else true
    have hlab_eq : ∀ r : Fin base.rows,
        (comb.label (Fin.castAdd ((B.verts - 1) + unconds.length) r)).eval x' = (base.label r).eval x := by
      intro r
      dsimp only [comb, Lit.eval, x']
      have hrlt : (Fin.castAdd ((B.verts - 1) + unconds.length) r).val < base.rows := r.isLt
      simp only [hrlt, ↓reduceDIte]
      have hvar : (base.label ⟨(Fin.castAdd ((B.verts - 1) + unconds.length) r).val, hrlt⟩).var.val < n :=
        (base.label _).var.isLt
      simp only [hvar, ↓reduceDIte]
      rfl
    have hcomb_iff : spAccepts comb x' ↔
        ∃ (c : Fin base.rows → F) (a : Fin ((B.verts - 1) + unconds.length) → F),
          (∀ r : Fin base.rows, (base.label r).eval x = false → c r = 0) ∧
          ∀ k : Fin (modPBPCols B),
            (∑ r : Fin base.rows, c r * base.mat r k) +
              (∑ j : Fin ((B.verts - 1) + unconds.length), a j * alwaysRows j k) = base.target k := by
      constructor
      · rintro ⟨d, hsupp, hspan⟩
        refine ⟨fun r => d (Fin.castAdd _ r), fun j => d (Fin.natAdd _ j), ?_, fun k => ?_⟩
        · intro r hf; exact hsupp (Fin.castAdd _ r) ((hlab_eq r).trans hf)
        · have hk := hspan k
          change (∑ i : Fin (base.rows + ((B.verts - 1) + unconds.length)),
              d i * comb.mat i k) = base.target k at hk
          rw [Fin.sum_univ_add] at hk
          simpa [comb, Fin.castAdd, Fin.natAdd] using hk
      · rintro ⟨c, a, hsupp, hspan⟩
        refine ⟨fun i =>
            if h : i.val < base.rows then c ⟨i.val, h⟩
            else a ⟨i.val - base.rows, by have := i.isLt; dsimp only [comb] at this; omega⟩,
          ?_, fun k => ?_⟩
        · intro i hf
          by_cases h : i.val < base.rows
          · simp only [h, ↓reduceDIte]
            apply hsupp ⟨i.val, h⟩
            have hce : Fin.castAdd ((B.verts - 1) + unconds.length) ⟨i.val, h⟩ = i :=
              Fin.ext rfl
            have hle := hlab_eq ⟨i.val, h⟩
            rw [hce] at hle
            exact hle.symm.trans hf
          · exfalso; dsimp only [comb] at hf; simp only [h, ↓reduceDIte] at hf
            simp [Lit.eval, x'] at hf
        · change (∑ i : Fin (base.rows + ((B.verts - 1) + unconds.length)), _ * comb.mat i k) = _
          rw [Fin.sum_univ_add]
          simpa [comb, Fin.castAdd, Fin.natAdd] using hspan k
    rw [← hcomb_iff, sp_rejects_iff_dual]
    constructor
    · rintro ⟨w, ht, ho⟩
      refine ⟨w, ht, fun r hr => ?_, fun j => ?_⟩
      · have h1 := ho (Fin.castAdd _ r) ((hlab_eq r).trans hr)
        simpa [comb, Fin.castAdd] using h1
      · have h1 := ho (Fin.natAdd _ j) (by
          dsimp [comb, Fin.natAdd, Lit.eval, x']
          have hge : ¬ (base.rows + j.val < base.rows) := by omega
          simp [hge])
        simpa [comb, Fin.natAdd] using h1
    · rintro ⟨w, ht, ho1, ho2⟩
      refine ⟨w, ht, fun i hi => ?_⟩
      have hiB : i.val < base.rows + ((B.verts - 1) + unconds.length) := i.isLt
      by_cases h : i.val < base.rows
      · have hce : Fin.castAdd ((B.verts - 1) + unconds.length) ⟨i.val, h⟩ = i := Fin.ext rfl
        have hle := hlab_eq ⟨i.val, h⟩; rw [hce] at hle
        have h1 := ho1 ⟨i.val, h⟩ (hle.symm.trans hi)
        simpa [comb, h] using h1
      · simpa [comb, h] using ho2 ⟨i.val - base.rows, by omega⟩
  refine ⟨by change (spQuotientAlwaysActive base alwaysRows).size ≤ _; rw [hq.1]; dsimp [base, SpanProgram.size]; omega,
    fun x => ?_⟩
  rw [← not_iff_not, hdual_iff x]
  dsimp only [ModPBP.Accepts]
  rw [not_not]
  constructor
  · rintro ⟨w, htgt, hbase, halw⟩
    let y : Fin B.verts → F := fun v =>
      if h0 : v.val = 0 then 0 else w ⟨v.val - 1, by dsimp only [modPBPCols]; omega⟩
    have hedge_w : ∀ idx : Fin B.edges.length,
        w ⟨(B.verts - 1) + idx.val, by dsimp only [modPBPCols]; omega⟩ =
          (B.edges.get idx).evalWeight x * y ⟨(B.edges.get idx).dst,
            (B.hacyclic _ (List.get_mem B.edges idx)).2⟩ := by
      intro idx
      have hac := B.hacyclic _ (List.get_mem B.edges idx)
      have hdst_ne0 : (B.edges.get idx).dst ≠ 0 := by omega
      cases hlab : (B.edges.get idx).label with
      | none =>
          have hm : idx ∈ unconds := by
            dsimp only [unconds, uncondEdgeIdxs]
            refine List.mem_filter.mpr ⟨List.mem_finRange idx, ?_⟩
            rw [hlab]; rfl
          obtain ⟨p, hp, hget⟩ := List.mem_iff_getElem.mp hm
          have h0 := halw ⟨(B.verts - 1) + p, by omega⟩
          have hge : ¬ ((B.verts - 1) + p < B.verts - 1) := by omega
          simp only [alwaysRows, hge, ↓reduceDIte, Nat.add_sub_cancel_left] at h0
          have hpeq : unconds.get ⟨p, hp⟩ = idx := hget
          rw [hpeq, hdot_pos] at h0
          dsimp only [ModPEdge.evalWeight, y]
          rw [hlab]; simp only [hdst_ne0, ↓reduceDIte]; linear_combination -h0
      | some l =>
          have hm : (idx, l) ∈ labs := by
            dsimp only [labs, labeledEdgeIdxs]
            refine List.mem_filterMap.mpr ⟨idx, List.mem_finRange idx, ?_⟩
            rw [hlab]
          obtain ⟨p, hp, hget⟩ := List.mem_iff_getElem.mp hm
          cases hlv : l.eval x with
          | true =>
              have heven : (2 * p) % 2 = 0 := by omega
              have hdiv : (2 * p) / 2 = p := by omega
              have hpeq : labs.get ⟨(2 * p) / 2, by omega⟩ = (idx, l) := by
                have : (⟨(2 * p) / 2, by omega⟩ : Fin labs.length) = ⟨p, hp⟩ := Fin.ext hdiv
                rw [this]; exact hget
              have h0 := hbase ⟨2 * p, by dsimp [base]; omega⟩ (by
                dsimp only [base]; simp only [heven, ↓reduceIte, hpeq]; exact hlv)
              dsimp only [base] at h0
              simp only [heven, ↓reduceIte, hpeq] at h0
              rw [hdot_pos] at h0
              dsimp only [ModPEdge.evalWeight, y]
              rw [hlab]; dsimp only; rw [hlv]; simp only [↓reduceIte, hdst_ne0, ↓reduceDIte]
              linear_combination -h0
          | false =>
              have hodd : (2 * p + 1) % 2 ≠ 0 := by omega
              have hdiv : (2 * p + 1) / 2 = p := by omega
              have hpeq : labs.get ⟨(2 * p + 1) / 2, by omega⟩ = (idx, l) := by
                have : (⟨(2 * p + 1) / 2, by omega⟩ : Fin labs.length) = ⟨p, hp⟩ := Fin.ext hdiv
                rw [this]; exact hget
              have h0 := hbase ⟨2 * p + 1, by dsimp [base]; omega⟩ (by
                dsimp only [base]; simp only [hodd, ↓reduceIte, hpeq, hnegLit, hlv]; rfl)
              dsimp only [base] at h0
              simp only [hodd, ↓reduceIte, hpeq] at h0
              rw [hdot_neg] at h0
              have hw0 : w ⟨(B.verts - 1) + idx.val, by dsimp only [modPBPCols]; omega⟩ = 0 :=
                neg_eq_zero.mp h0
              dsimp only [ModPEdge.evalWeight]
              rw [hlab]; dsimp only; rw [hlv, hw0]; simp
    have hsum_adj : ∀ u : Fin B.verts,
        (∑ idx : Fin B.edges.length,
          if (B.edges.get idx).src = u.val then
            w ⟨(B.verts - 1) + idx.val, by dsimp only [modPBPCols]; omega⟩
          else 0) =
        ∑ v : Fin B.verts, B.adjMat x u v * y v := by
      intro u
      dsimp only [ModPBP.adjMat]
      simp_rw [list_sum_map_eq_fin_sum B.edges, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hac := B.hacyclic _ (List.get_mem B.edges idx)
      let d : Fin B.verts := ⟨(B.edges.get idx).dst, hac.2⟩
      rw [Finset.sum_eq_single d]
      · by_cases hs : (B.edges.get idx).src = u.val
        · simp only [hs, ↓reduceIte, d, beq_self_eq_true, Bool.and_self]
          exact hedge_w idx
        · simp only [hs, ↓reduceIte, beq_false_of_ne hs, Bool.false_and, Bool.false_eq_true,
            zero_mul]
      · intro v _ hvne
        have hne : (B.edges.get idx).dst ≠ v.val := fun h => hvne (Fin.ext h.symm)
        simp only [beq_false_of_ne hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ d) hm
    have hsys : ∀ u : Fin B.verts,
        y u - ∑ v : Fin B.verts, B.adjMat x u v * y v =
          if u.val = B.verts - 1 then 1 else 0 := by
      intro u
      by_cases husink : u.val = B.verts - 1
      · simp only [husink, ↓reduceIte]
        have hz : ∑ v : Fin B.verts, B.adjMat x u v * y v = 0 :=
          Finset.sum_eq_zero fun v _ => by rw [B.adjMat_eq_zero_of_ge x (by omega), zero_mul]
        rw [hz, sub_zero]
        have hu0 : u.val ≠ 0 := by omega
        simp only [y, hu0, ↓reduceDIte]
        rw [vecDot_vertColVec B (by omega) (by omega) w] at htgt
        simpa [husink] using htgt
      · simp only [husink, ↓reduceIte]
        have h0 := halw ⟨u.val, by omega⟩
        simp only [alwaysRows, (by omega : u.val < B.verts - 1), ↓reduceDIte, hdot_vert] at h0
        rw [hsum_adj u] at h0
        by_cases hu0 : u.val = 0
        · simp only [y, hu0, ↓reduceDIte, lt_irrefl, zero_add] at h0 ⊢
          rw [h0, sub_zero]
        · have hpos : 0 < u.val := by omega
          simp only [y, hu0, ↓reduceDIte, hpos] at h0 ⊢
          linear_combination -h0
    have hy0 := (B.pathCount_unique_linear_system x y).mp hsys ⟨0, by omega⟩
    simpa [y, ModPBP.evalVal] using hy0.symm
  · intro heval0
    let w : Fin (modPBPCols B) → F := fun k =>
      if h : k.val < B.verts - 1 then B.pathCount x (k.val + 1)
      else
        let idx : Fin B.edges.length := ⟨k.val - (B.verts - 1), by
          have := k.isLt; dsimp only [modPBPCols] at this; omega⟩
        (B.edges.get idx).evalWeight x * B.pathCount x (B.edges.get idx).dst
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [vecDot_vertColVec B (by omega) (by omega) w]
      have hlt : B.verts - 1 - 1 < B.verts - 1 := by omega
      simp only [w, hlt, ↓reduceDIte]
      have hsub : B.verts - 1 - 1 + 1 = B.verts - 1 := by omega
      rw [hsub, B.pathCount_sink]
    · intro r hr
      have hrB : r.val < 2 * labs.length := r.isLt
      let p := labs.get ⟨r.val / 2, by omega⟩
      have hlp : (B.edges.get p.1).label = some p.2 := by
        have hm : p ∈ labs := List.get_mem labs _
        dsimp only [labs, labeledEdgeIdxs] at hm
        rw [List.mem_filterMap] at hm
        obtain ⟨idx, _, hopt⟩ := hm
        cases h : (B.edges.get idx).label with
        | none => rw [h] at hopt; cases hopt
        | some l =>
            rw [h] at hopt
            have hpair : (idx, l) = p := Option.some.inj hopt
            rcases p with ⟨p1, p2⟩
            cases hpair
            exact h
      have hac := B.hacyclic _ (List.get_mem B.edges p.1)
      have hw_e : w ⟨(B.verts - 1) + p.1.val, by dsimp only [modPBPCols]; omega⟩ =
          (B.edges.get p.1).evalWeight x * B.pathCount x (B.edges.get p.1).dst := by
        have hnot : ¬ ((B.verts - 1) + p.1.val < B.verts - 1) := by omega
        simp only [w, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hw_v : w ⟨(B.edges.get p.1).dst - 1, by dsimp only [modPBPCols]; omega⟩ =
          B.pathCount x (B.edges.get p.1).dst := by
        have hlt : (B.edges.get p.1).dst - 1 < B.verts - 1 := by omega
        simp only [w, hlt, ↓reduceDIte]
        have : (B.edges.get p.1).dst - 1 + 1 = (B.edges.get p.1).dst := by omega
        rw [this]
      dsimp only [base] at hr ⊢
      by_cases hm : r.val % 2 = 0
      · simp only [hm, ↓reduceIte] at hr ⊢
        change vecDot (modPBPEdgePosRow B p.1) w = 0
        rw [hdot_pos, hw_e, hw_v]
        dsimp only [ModPEdge.evalWeight]
        have hr' : p.2.eval x = true := hr
        rw [hlp]; dsimp only; rw [hr']; simp
      · simp only [hm, ↓reduceIte] at hr ⊢
        change vecDot (modPBPEdgeNegRow B p.1) w = 0
        rw [hnegLit] at hr
        have hlf : p.2.eval x = false := by
          cases h : p.2.eval x with
          | true => rw [h] at hr; cases hr
          | false => rfl
        rw [hdot_neg, hw_e]
        dsimp only [ModPEdge.evalWeight]
        rw [hlp]; dsimp only; rw [hlf]; simp
    · intro j
      by_cases hj : j.val < B.verts - 1
      · simp only [alwaysRows, hj, ↓reduceDIte, hdot_vert]
        have hsum_e : (∑ idx : Fin B.edges.length,
            if (B.edges.get idx).src = j.val then
              w ⟨(B.verts - 1) + idx.val, by dsimp only [modPBPCols]; omega⟩
            else 0) = B.pathCount x j.val := by
          rw [B.pathCount_ne_sink x (by omega), list_sum_map_eq_fin_sum B.edges]
          refine Finset.sum_congr rfl fun idx _ => ?_
          by_cases hs : (B.edges.get idx).src = j.val
          · have hnot : ¬ ((B.verts - 1) + idx.val < B.verts - 1) := by omega
            simp only [hs, beq_self_eq_true, ↓reduceIte]
            dsimp only [w]
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
          · simp only [hs, ↓reduceIte, beq_false_of_ne hs, Bool.false_eq_true]
        rw [hsum_e]
        by_cases hj0 : 0 < j.val
        · have hlt : j.val - 1 < B.verts - 1 := by omega
          simp only [hj0, ↓reduceDIte, w, hlt]
          have : j.val - 1 + 1 = j.val := by omega
          rw [this, neg_add_cancel]
        · simp only [hj0, ↓reduceDIte, zero_add]
          have : j.val = 0 := by omega
          rw [this]; exact heval0
      · simp only [alwaysRows, hj, ↓reduceDIte]
        let idx := unconds.get ⟨j.val - (B.verts - 1), by omega⟩
        change vecDot (modPBPEdgePosRow B idx) w = 0
        have hnone : (B.edges.get idx).label = none := by
          have hm : idx ∈ unconds := List.get_mem unconds _
          dsimp only [unconds, uncondEdgeIdxs] at hm
          exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp hm).2
        have hac := B.hacyclic _ (List.get_mem B.edges idx)
        rw [hdot_pos]
        have hnot : ¬ ((B.verts - 1) + idx.val < B.verts - 1) := by omega
        have hlt : (B.edges.get idx).dst - 1 < B.verts - 1 := by omega
        dsimp only [w]
        simp only [hnot, hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hsub : (B.edges.get idx).dst - 1 + 1 = (B.edges.get idx).dst := by omega
        rw [hsub]
        dsimp only [ModPEdge.evalWeight]
        rw [hnone]; dsimp only; ring

/-! ### Computable `Mod_2 L → SP(𝔽₂)` Compiler & Choice-Free `4`-Vertex DAG Witness -/

/-- **Computable `Mod_2 L → SP(𝔽₂)` Compiler (`mod2BPToSPComputable`):**
Fixes `b_0 = 1` into the target vector and splits the `verts - 2` internal conservation rows via
`(x_0, ¬x_0)`. Yields exact dimensions `rows = 2 * E + 2 * (V - 2)` and `cols = (V - 1) + E`. -/
def mod2BPToSPComputable {n : Nat} (hn : 0 < n) (B : ModPBP (ZMod 2) n) :
    SpanProgram (ZMod 2) n where
  rows := 2 * B.edges.length + 2 * (B.verts - 2)
  cols := modPBPCols B
  label := fun r =>
    if h : r.val < 2 * B.edges.length then
      let e := B.edges.get ⟨r.val / 2, by omega⟩
      match e.label with
      | some l => if r.val % 2 = 0 then l else ⟨l.var, !l.sign⟩
      | none => ⟨⟨0, hn⟩, r.val % 2 == 0⟩
    else
      ⟨⟨0, hn⟩, (r.val - 2 * B.edges.length) % 2 == 0⟩
  mat := fun r =>
    if h : r.val < 2 * B.edges.length then
      let idx : Fin B.edges.length := ⟨r.val / 2, by omega⟩
      if r.val % 2 = 0 then modPBPEdgePosRow B idx else modPBPEdgeNegRow B idx
    else
      let u : Nat := 1 + (r.val - 2 * B.edges.length) / 2
      if hu : u < B.verts - 1 then modPBPVertAlwaysRow B ⟨u, hu⟩ else 0
  target := fun k =>
    vertColVec B (B.verts - 1) k + modPBPVertAlwaysRow B ⟨0, by have := B.hverts; omega⟩ k

/-- Structurally recursive fuel-bounded Gaussian-elimination span test over `ZMod 2`. -/
def zmod2InSpanFuel {cols : Nat} :
    Nat → List (Fin cols → ZMod 2) → (Fin cols → ZMod 2) → Bool
  | _, [], tgt => (List.finRange cols).all fun k => tgt k == 0
  | 0, _ :: _, _ => false
  | fuel + 1, r :: rs, tgt =>
      match (List.finRange cols).find? (fun k => r k != 0) with
      | none => zmod2InSpanFuel fuel rs tgt
      | some piv =>
          let reduce (v : Fin cols → ZMod 2) : Fin cols → ZMod 2 :=
            if v piv == 0 then v else fun k => v k + r k
          zmod2InSpanFuel fuel (rs.map reduce) (reduce tgt)

/-- Computable Gaussian-elimination span test over `ZMod 2` (strictly `Classical.choice`-free). -/
def zmod2InSpan {cols : Nat} (rs : List (Fin cols → ZMod 2)) (tgt : Fin cols → ZMod 2) : Bool :=
  zmod2InSpanFuel rs.length rs tgt

/-- Computable active-row list of a `SpanProgram (ZMod 2) n` on input `x`. -/
def spF2ActiveRows {n : Nat} (S : SpanProgram (ZMod 2) n) (x : Assignment n) :
    List (Fin S.cols → ZMod 2) :=
  ((List.finRange S.rows).filter fun i => (S.label i).eval x).map S.mat

/-- Computable acceptance decider for `SpanProgram (ZMod 2) n`. -/
def spF2EvalComputable {n : Nat} (S : SpanProgram (ZMod 2) n) (x : Assignment n) : Bool :=
  zmod2InSpan (spF2ActiveRows S x) S.target

/-- Soundness and completeness of `zmod2InSpan` over `ZMod 2`. -/
theorem zmod2InSpan_eq_true_iff {cols : Nat} (rs : List (Fin cols → ZMod 2))
    (tgt : Fin cols → ZMod 2) :
    zmod2InSpan rs tgt = true ↔
      ∃ coeff : Fin rs.length → ZMod 2,
        ∀ k : Fin cols, (∑ i : Fin rs.length, coeff i * rs.get i k) = tgt k := by
  have hadd2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hzmod2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  suffices ∀ len (rs : List (Fin cols → ZMod 2)), rs.length = len → ∀ tgt,
      zmod2InSpanFuel len rs tgt = true ↔
        ∃ coeff : Fin rs.length → ZMod 2,
          ∀ k : Fin cols, (∑ i : Fin rs.length, coeff i * rs.get i k) = tgt k from
    this rs.length rs rfl tgt
  intro len
  induction len with
  | zero =>
      intro rs hlen tgt
      cases rs with
      | nil =>
          dsimp only [zmod2InSpanFuel]
          simp only [List.all_eq_true, beq_iff_eq, List.length_nil, Finset.univ_eq_empty,
            Finset.sum_empty]
          exact ⟨fun h => ⟨Fin.elim0, fun k => (h k (List.mem_finRange k)).symm⟩,
            fun ⟨_, h⟩ k _ => (h k).symm⟩
      | cons _ _ => simp at hlen
  | succ len ih =>
      intro rs hlen tgt
      cases rs with
      | nil => simp at hlen
      | cons r rs =>
          have hlen' : rs.length = len := by simpa using hlen
          dsimp only [zmod2InSpanFuel]
          cases hfind : (List.finRange cols).find? (fun k => r k != 0) with
          | none =>
              have hr0 : ∀ k : Fin cols, r k = 0 := by
                intro k
                have hne := List.find?_eq_none.mp hfind k (List.mem_finRange k)
                rcases hzmod2 (r k) with h0 | h1
                · exact h0
                · simp [h1] at hne
              rw [ih rs hlen' tgt]
              constructor
              · rintro ⟨coeff, hspan⟩
                let c' : Fin (rs.length + 1) → ZMod 2 := Fin.cons 0 coeff
                refine ⟨c', fun k => ?_⟩
                change (∑ i : Fin (rs.length + 1), c' i * (r :: rs).get i k) = tgt k
                rw [Fin.sum_univ_succ]; simpa [c'] using hspan k
              · rintro ⟨coeff, hspan⟩
                refine ⟨fun i => coeff i.succ, fun k => ?_⟩
                have hk := hspan k
                change (∑ i : Fin (rs.length + 1), coeff i * (r :: rs).get i k) = tgt k at hk
                rw [Fin.sum_univ_succ] at hk
                have h0 : (r :: rs).get 0 k = r k := rfl
                have h1 : ∀ i : Fin rs.length, (r :: rs).get i.succ k = rs.get i k := fun _ => rfl
                simp_rw [h0, hr0 k, mul_zero, zero_add, h1] at hk
                exact hk
          | some piv =>
              have hpiv1 : r piv = 1 := by
                have hnz : r piv ≠ 0 := by simpa using List.find?_some hfind
                rcases hzmod2 (r piv) with h0 | h1
                · exact absurd h0 hnz
                · exact h1
              let reduce (v : Fin cols → ZMod 2) : Fin cols → ZMod 2 :=
                if v piv == 0 then v else fun k => v k + r k
              have hred_eq : ∀ v : Fin cols → ZMod 2, ∀ k : Fin cols,
                  reduce v k = v k + v piv * r k := by
                intro v k; dsimp only [reduce]
                rcases hzmod2 (v piv) with hv | hv <;> simp [hv]
              rw [ih (rs.map reduce) (by simp [hlen']) (reduce tgt)]
              constructor
              · rintro ⟨coeff, hspan⟩
                let c0 : ZMod 2 :=
                  tgt piv + ∑ i : Fin rs.length, coeff ⟨i.val, by simp⟩ * rs.get i piv
                let c' : Fin (rs.length + 1) → ZMod 2 :=
                  Fin.cons c0 (fun i => coeff ⟨i.val, by simp⟩)
                refine ⟨c', fun k => ?_⟩
                change (∑ i : Fin (rs.length + 1), c' i * (r :: rs).get i k) = tgt k
                rw [Fin.sum_univ_succ]
                have h0 : c' 0 = c0 := rfl
                have h1 : ∀ i : Fin rs.length, c' i.succ = coeff ⟨i.val, by simp⟩ := fun _ => rfl
                have h2 : (r :: rs).get 0 k = r k := rfl
                have h3 : ∀ i : Fin rs.length, (r :: rs).get i.succ k = rs.get i k := fun _ => rfl
                simp_rw [h0, h1, h2, h3]
                have hk := hspan k
                let e : Fin rs.length ≃ Fin (rs.map reduce).length :=
                  finCongr (List.length_map _).symm
                have hmap : (∑ i : Fin (rs.map reduce).length, coeff i * (rs.map reduce).get i k) =
                    (∑ i : Fin rs.length, coeff ⟨i.val, by simp⟩ * rs.get i k) +
                    (∑ i : Fin rs.length, coeff ⟨i.val, by simp⟩ * rs.get i piv) * r k := by
                  rw [← Equiv.sum_comp e, Finset.sum_mul, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hget : (rs.map reduce).get (e i) k = reduce (rs.get i) k := by
                    simp [e, List.get_eq_getElem]
                  have he : e i = ⟨i.val, by simp⟩ := rfl
                  rw [hget, hred_eq (rs.get i) k, he]; ring
                rw [hmap, hred_eq tgt k] at hk
                have hlin : c0 * r k + ∑ i : Fin rs.length, coeff ⟨i.val, by simp⟩ * rs.get i k =
                    tgt k + (tgt piv * r k + tgt piv * r k) := by
                  calc c0 * r k + ∑ i : Fin rs.length, coeff ⟨i.val, by simp⟩ * rs.get i k
                      = ((∑ i : Fin rs.length, coeff ⟨i.val, by simp⟩ * rs.get i k) +
                         (∑ i : Fin rs.length, coeff ⟨i.val, by simp⟩ * rs.get i piv) * r k) +
                        tgt piv * r k := by dsimp [c0]; ring
                    _ = (tgt k + tgt piv * r k) + tgt piv * r k := by rw [hk]
                    _ = tgt k + (tgt piv * r k + tgt piv * r k) := by ring
                rw [hlin, hadd2, add_zero]
              · rintro ⟨coeff, hspan⟩
                refine ⟨fun i =>
                    coeff ⟨i.val + 1, by
                      have hlt : i.val < rs.length := by simpa using i.isLt
                      exact Nat.succ_lt_succ hlt⟩,
                  fun k => ?_⟩
                let e : Fin rs.length ≃ Fin (rs.map reduce).length :=
                  finCongr (List.length_map _).symm
                rw [← Equiv.sum_comp e]
                have hsum : (∑ i : Fin rs.length,
                    coeff ⟨(e i).val + 1, by
                        have hlt : (e i).val < rs.length := by simpa using (e i).isLt
                        exact Nat.succ_lt_succ hlt⟩ *
                      (rs.map reduce).get (e i) k) =
                    (∑ i : Fin rs.length, coeff i.succ * rs.get i k) +
                    (∑ i : Fin rs.length, coeff i.succ * rs.get i piv) * r k := by
                  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hget : (rs.map reduce).get (e i) k = reduce (rs.get i) k := by
                    simp [e, List.get_eq_getElem]
                  have hci : coeff ⟨(e i).val + 1, by
                      have hlt : (e i).val < rs.length := by simpa using (e i).isLt
                      exact Nat.succ_lt_succ hlt⟩ =
                      coeff i.succ := rfl
                  rw [hget, hci, hred_eq (rs.get i) k]; ring
                have hpiv_eq := hspan piv
                change (∑ i : Fin (rs.length + 1), coeff i * (r :: rs).get i piv) = tgt piv at hpiv_eq
                rw [Fin.sum_univ_succ] at hpiv_eq
                have hrp : (r :: rs).get 0 piv = r piv := rfl
                have hrs : ∀ i : Fin rs.length, (r :: rs).get i.succ piv = rs.get i piv := fun _ => rfl
                simp_rw [hrp, hpiv1, mul_one, hrs] at hpiv_eq
                have hk_eq := hspan k
                change (∑ i : Fin (rs.length + 1), coeff i * (r :: rs).get i k) = tgt k at hk_eq
                rw [Fin.sum_univ_succ] at hk_eq
                have hrk0 : (r :: rs).get 0 k = r k := rfl
                have hrsk : ∀ i : Fin rs.length, (r :: rs).get i.succ k = rs.get i k := fun _ => rfl
                simp_rw [hrk0, hrsk] at hk_eq
                have hc0 : coeff 0 = tgt piv + ∑ i : Fin rs.length, coeff i.succ * rs.get i piv := by
                  have h1 := congrArg (· + ∑ i : Fin rs.length, coeff i.succ * rs.get i piv) hpiv_eq
                  rw [add_assoc, hadd2, add_zero] at h1; exact h1
                have hsum_k : (∑ i : Fin rs.length, coeff i.succ * rs.get i k) = tgt k + coeff 0 * r k := by
                  have h1 := congrArg (· + coeff 0 * r k) hk_eq
                  have h2 : (coeff 0 * r k + coeff 0 * r k) +
                      ∑ i : Fin rs.length, coeff i.succ * rs.get i k = tgt k + coeff 0 * r k := by
                    linear_combination h1
                  rw [hadd2, zero_add] at h2; exact h2
                rw [hsum, hred_eq tgt k, hsum_k, hc0]
                have hlin : (tgt k + (tgt piv + ∑ i : Fin rs.length, coeff i.succ * rs.get i piv) * r k) +
                    (∑ i : Fin rs.length, coeff i.succ * rs.get i piv) * r k =
                    (tgt k + tgt piv * r k) +
                    ((∑ i : Fin rs.length, coeff i.succ * rs.get i piv) * r k +
                     (∑ i : Fin rs.length, coeff i.succ * rs.get i piv) * r k) := by ring
                rw [hlin, hadd2, add_zero]

/-- Exact correctness of `spF2EvalComputable`: agrees with `spAccepts` on every input `x`. -/
theorem spF2EvalComputable_eq_true_iff {n : Nat} (S : SpanProgram (ZMod 2) n) (x : Assignment n) :
    spF2EvalComputable S x = true ↔ spAccepts S x := by
  dsimp only [spF2EvalComputable]; rw [zmod2InSpan_eq_true_iff]
  let actIdxs : List (Fin S.rows) := (List.finRange S.rows).filter fun i => (S.label i).eval x
  have hnd : actIdxs.Nodup := (List.nodup_finRange S.rows).filter _
  let e : Fin actIdxs.length ≃ Fin (spF2ActiveRows S x).length :=
    finCongr (by simp [spF2ActiveRows, actIdxs])
  constructor
  · rintro ⟨coeff, hspan⟩
    let c : Fin S.rows → ZMod 2 := fun i =>
      match (List.finRange actIdxs.length).find? (fun j => actIdxs.get j == i) with
      | none => 0
      | some j => coeff (e j)
    refine ⟨c, ?_, fun k => ?_⟩
    · intro i hf
      have hnotmem : i ∉ actIdxs := by simp [actIdxs, hf]
      have hnone : (List.finRange actIdxs.length).find? (fun j => actIdxs.get j == i) = none :=
        List.find?_eq_none.mpr fun j _ => by
          simp only [beq_iff_eq]; intro heq; exact hnotmem (heq ▸ List.get_mem actIdxs j)
      dsimp only [c]; rw [hnone]
    · rw [← hspan k, ← Equiv.sum_comp e]
      have hsub : (∑ i : Fin S.rows, c i * S.mat i k) = ∑ i ∈ actIdxs.toFinset, c i * S.mat i k := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hnotmem : i ∉ actIdxs := by simpa using hi
        have hnone : (List.finRange actIdxs.length).find? (fun j => actIdxs.get j == i) = none :=
          List.find?_eq_none.mpr fun j _ => by
            simp only [beq_iff_eq]; intro heq; exact hnotmem (heq ▸ List.get_mem actIdxs j)
        dsimp only [c]; rw [hnone, zero_mul]
      rw [hsub, List.sum_toFinset _ hnd, list_sum_map_eq_fin_sum actIdxs]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfind_j : (List.finRange actIdxs.length).find? (fun m => actIdxs.get m == actIdxs.get j) =
          some j := by
        cases hf : (List.finRange actIdxs.length).find? (fun m => actIdxs.get m == actIdxs.get j) with
        | none =>
            have := List.find?_eq_none.mp hf j (List.mem_finRange j); simp at this
        | some m =>
            have hbeq := List.find?_some hf
            have hmj : m = j := (List.nodup_iff_injective_get.mp hnd) (beq_iff_eq.mp hbeq)
            subst hmj; rfl
      have hget : (spF2ActiveRows S x).get (e j) k = S.mat (actIdxs.get j) k := by
        simp only [spF2ActiveRows, List.get_eq_getElem, List.getElem_map]
        rfl
      dsimp only [c]; rw [hfind_j, hget]
  · rintro ⟨c, hsupp, hspan⟩
    refine ⟨fun j => c (actIdxs.get (e.symm j)), fun k => ?_⟩
    rw [← hspan k, ← Equiv.sum_comp e]
    have hsub : (∑ i : Fin S.rows, c i * S.mat i k) = ∑ i ∈ actIdxs.toFinset, c i * S.mat i k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hnotmem : i ∉ actIdxs := by simpa using hi
      have hf : (S.label i).eval x = false := by
        cases h : (S.label i).eval x
        · rfl
        · exact absurd (List.mem_filter.mpr ⟨List.mem_finRange i, h⟩) hnotmem
      rw [hsupp i hf, zero_mul]
    rw [hsub, List.sum_toFinset _ hnd, list_sum_map_eq_fin_sum actIdxs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (spF2ActiveRows S x).get (e j) k = S.mat (actIdxs.get j) k := by
      simp only [spF2ActiveRows, List.get_eq_getElem, List.getElem_map]
      rfl
    dsimp only; rw [hget, Equiv.symm_apply_apply]

/-- Complete `4`-vertex acyclic DAG (`V = 4`, `E = 6`, `n = 6` variables labeling the `6` edges). -/
def complete4VertexMod2BP : ModPBP (ZMod 2) 6 where
  verts := 4
  hverts := by decide
  edges :=
    [ ⟨0, 1, some ⟨0, true⟩, 1⟩, ⟨0, 2, some ⟨1, true⟩, 1⟩, ⟨0, 3, some ⟨2, true⟩, 1⟩
    , ⟨1, 2, some ⟨3, true⟩, 1⟩, ⟨1, 3, some ⟨4, true⟩, 1⟩, ⟨2, 3, some ⟨5, true⟩, 1⟩ ]
  hacyclic := by decide

/-- Compiled computable `SpanProgram (ZMod 2) 6` for `complete4VertexMod2BP`. -/
def complete4VertexSP : SpanProgram (ZMod 2) 6 :=
  mod2BPToSPComputable (by decide) complete4VertexMod2BP

/-- Decode a `6`-bit natural number `mask < 64` into an `Assignment 6`. -/
def maskToAssign6 (mask : Nat) : Assignment 6 :=
  fun i => Nat.testBit mask i.val

/-- Pure `Bool` path-parity evaluator on the complete `4`-vertex acyclic DAG (`6` edge bits). -/
def complete4VertexParityBool (x : Assignment 6) : Bool :=
  xor (x 2) (xor (x 0 && x 4) (xor (x 1 && x 5) (x 0 && x 3 && x 5)))

/-- **Choice-Free Finite Witness 1 (`complete4Vertex_dag_parity_choiceFree_witness`):**
Verifies with ZERO `Classical.choice` (`[propext]` only) that the `4`-vertex complete acyclic DAG
parity function accepts exactly `32 / 64` Boolean inputs and agrees identically with the algebraic
`det(I - A(x)) mod 2` expansion (complementing the live `ZMod 2` `SpanProgram` witness below). -/
theorem complete4Vertex_dag_parity_choiceFree_witness :
    ((List.range 64).countP fun m => complete4VertexParityBool (maskToAssign6 m)) = 32 ∧
    ((List.range 64).all fun m =>
      let x := maskToAssign6 m
      let p1 := x 0
      let p2 := xor (x 1) (p1 && x 3)
      let p3 := xor (x 2) (xor (p1 && x 4) (p2 && x 5))
      complete4VertexParityBool x == p3) = true := by
  decide

/-- **Live `ZMod 2` Finite `decide` Witness (`complete4Vertex_mod2BP_to_sp_witness`):**
On the complete `4`-vertex `Mod_2` branching program (`6` edges), `complete4VertexSP` has exact
dimensions `rows = 16`, `cols = 9`, accepts `32 / 64` Boolean inputs, and matches
`complete4VertexMod2BP.evalBool` with `0` mismatches (proved by `decide`). -/
theorem complete4Vertex_mod2BP_to_sp_witness :
    complete4VertexSP.rows = 16 ∧
    complete4VertexSP.cols = 9 ∧
    ((List.range 64).countP fun m =>
      complete4VertexMod2BP.evalBool (maskToAssign6 m)) = 32 ∧
    ((List.range 64).countP fun m =>
      spF2EvalComputable complete4VertexSP (maskToAssign6 m) !=
      complete4VertexMod2BP.evalBool (maskToAssign6 m)) = 0 := by
  decide

/-! ## Section 2: Finite-Field Random Projections & `SP_{𝔽_p}(poly) = Mod_p L / poly` -/

private theorem prod_one_sub_inv_pow_ge_quarter {q : Nat} (hq : 2 ≤ q) :
    ∀ k : Nat, (1 / 4 : ℚ) + 1 / (2 : ℚ) ^ (k + 2) ≤
      ∏ j ∈ Finset.range (k + 1), (1 - 1 / (q : ℚ) ^ (j + 1)) := by
  intro k
  induction k with
  | zero =>
      rw [Finset.prod_range_one]
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hinv : 1 / (q : ℚ) ^ 1 ≤ 1 / (2 : ℚ) ^ 1 :=
        one_div_le_one_div_of_le (by norm_num) (by simpa using hq2)
      norm_num at hinv ⊢; linarith
  | succ k ih =>
      rw [Finset.prod_range_succ]
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hpow_le : (2 : ℚ) ^ (k + 2) ≤ (q : ℚ) ^ (k + 2) :=
        pow_le_pow_left₀ (by norm_num) hq2 (k + 2)
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ (k + 2) := by positivity
      have hfac : 1 - 1 / (2 : ℚ) ^ (k + 2) ≤ 1 - 1 / (q : ℚ) ^ (k + 2) := by
        have hinv : 1 / (q : ℚ) ^ (k + 2) ≤ 1 / (2 : ℚ) ^ (k + 2) :=
          one_div_le_one_div_of_le h2pos hpow_le
        linarith
      have hnonneg : (0 : ℚ) ≤ 1 / 4 + 1 / (2 : ℚ) ^ (k + 2) := by positivity
      have hstep : (1 / 4 + 1 / (2 : ℚ) ^ (k + 2)) * (1 - 1 / (2 : ℚ) ^ (k + 2)) ≤
          (∏ j ∈ Finset.range (k + 1), (1 - 1 / (q : ℚ) ^ (j + 1))) *
            (1 - 1 / (q : ℚ) ^ (k + 2)) :=
        mul_le_mul ih hfac (by
          have h2ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ (k + 2) := one_le_pow₀ (by norm_num)
          have : 1 / (2 : ℚ) ^ (k + 2) ≤ 1 := div_le_one_of_le₀ h2ge1 (by positivity)
          linarith) (le_trans hnonneg ih)
      refine le_trans ?_ hstep
      have h2a : (2 : ℚ) ^ (k + 2) ≠ 0 := by positivity
      have h2b : (2 : ℚ) ^ (k + 3) = 2 * (2 : ℚ) ^ (k + 2) := by rw [pow_succ']
      have h2c : (4 : ℚ) ≤ (2 : ℚ) ^ (k + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have hle_sq : 1 / ((2 : ℚ) ^ (k + 2) * (2 : ℚ) ^ (k + 2)) ≤
          1 / (4 * (2 : ℚ) ^ (k + 2)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hrew : (1 / 4 + 1 / (2 : ℚ) ^ (k + 2)) * (1 - 1 / (2 : ℚ) ^ (k + 2)) =
          1 / 4 + 1 / (2 * (2 : ℚ) ^ (k + 2)) +
          (1 / (4 * (2 : ℚ) ^ (k + 2)) - 1 / ((2 : ℚ) ^ (k + 2) * (2 : ℚ) ^ (k + 2))) := by
        field_simp; ring
      rw [h2b, hrew]
      linarith

/-- Density of `GL_k(F)` inside `M_k(F)` over any finite field `F`:
`q ^ (k * k) ≤ 4 * ∏_{j < k} (q ^ k - q ^ j)`. -/
theorem nat_card_gl_ge_quarter {q : Nat} (hq : 2 ≤ q) (k : Nat) :
    q ^ (k * k) ≤ 4 * ∏ j ∈ Finset.range k, (q ^ k - q ^ j) := by
  cases k with
  | zero => simp
  | succ k' =>
      have hrat := prod_one_sub_inv_pow_ge_quarter hq k'
      have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
      have h14 : (1 / 4 : ℚ) ≤ ∏ j ∈ Finset.range (k' + 1), (1 - 1 / (q : ℚ) ^ (j + 1)) := by
        have hpos : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (k' + 2) := by positivity
        linarith
      let k := k' + 1
      have hreindex : (∏ j ∈ Finset.range k, (1 - 1 / (q : ℚ) ^ (j + 1))) =
          ∏ j ∈ Finset.range k, (1 - (q : ℚ) ^ j / (q : ℚ) ^ k) := by
        rw [← Finset.prod_range_reflect (fun j => 1 - 1 / (q : ℚ) ^ (j + 1)) k]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjlt : j < k := Finset.mem_range.mp hj
        have hsub : k - 1 - j + 1 = k - j := by omega
        rw [hsub]
        have hpow : (q : ℚ) ^ k = (q : ℚ) ^ j * (q : ℚ) ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjlt)]
        rw [hpow]; field_simp
      change (1 / 4 : ℚ) ≤ ∏ j ∈ Finset.range k, (1 - 1 / (q : ℚ) ^ (j + 1)) at h14
      rw [hreindex] at h14
      have hmul : (q : ℚ) ^ (k * k) ≤
          4 * ((q : ℚ) ^ (k * k) * ∏ j ∈ Finset.range k, (1 - (q : ℚ) ^ j / (q : ℚ) ^ k)) := by
        have hpos : (0 : ℚ) ≤ (q : ℚ) ^ (k * k) := by positivity
        nlinarith
      have hprod_eq : (q : ℚ) ^ (k * k) * ∏ j ∈ Finset.range k, (1 - (q : ℚ) ^ j / (q : ℚ) ^ k) =
          ∏ j ∈ Finset.range k, ((q : ℚ) ^ k - (q : ℚ) ^ j) := by
        have hpow : (q : ℚ) ^ (k * k) = ∏ _j ∈ Finset.range k, (q : ℚ) ^ k := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul]
        rw [hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hne : (q : ℚ) ^ k ≠ 0 := by positivity
        field_simp
      rw [hprod_eq] at hmul
      have hcast : (∏ j ∈ Finset.range k, ((q : ℚ) ^ k - (q : ℚ) ^ j)) =
          ((∏ j ∈ Finset.range k, (q ^ k - q ^ j) : Nat) : ℚ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hle : q ^ j ≤ q ^ k :=
          Nat.pow_le_pow_right (by omega) (le_of_lt (Finset.mem_range.mp hj))
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
      rw [hcast] at hmul
      exact_mod_cast hmul

open scoped Classical in
/-- Count linearly independent `m`-tuples of vectors in `Fin k → F` over a finite field `F`. -/
private theorem card_linearIndependent_fin {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (k : Nat) :
    ∀ m : Nat, m ≤ k →
      (Finset.univ.filter fun f : Fin m → (Fin k → F) => LinearIndependent F f).card =
        ∏ j ∈ Finset.range m, (Fintype.card F ^ k - Fintype.card F ^ j) := by
  intro m
  induction m with
  | zero =>
      intro _
      have hall : (Finset.univ.filter fun f : Fin 0 → (Fin k → F) => LinearIndependent F f) = Finset.univ := by
        ext f; simp
      rw [hall, Finset.card_univ, Finset.prod_range_zero, Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ← ih (by omega)]
      let goodM := Finset.univ.filter fun f : Fin m → (Fin k → F) => LinearIndependent F f
      let goodM1 := Finset.univ.filter fun g : Fin (m + 1) → (Fin k → F) => LinearIndependent F g
      -- Fiber over `f := fun i => g i.succ` via `Fin.cons`.
      have hbi : goodM1.card =
          ∑ f ∈ goodM,
            (Finset.univ.filter fun v : Fin k → F => v ∉ Submodule.span F (Set.range f)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun g _ => (⟨fun i => g i.succ, g 0⟩ : (f : Fin m → (Fin k → F)) × (Fin k → F)))
          ?_ ?_ ?_
        · intro g hg
          have hli := (Finset.mem_filter.mp hg).2
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli.comp Fin.succ (Fin.succ_injective m)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          intro hmem
          have hcons : g = Fin.cons (g 0) (fun i => g i.succ) := (Fin.cons_self_tail g).symm
          rw [hcons, linearIndependent_finCons] at hli
          exact hli.2 hmem
        · intro g₁ _ g₂ _ heq
          have h1 : (fun i : Fin m => g₁ i.succ) = (fun i : Fin m => g₂ i.succ) :=
            congrArg Sigma.fst heq
          have h0 : g₁ 0 = g₂ 0 := by
            have := congrArg Sigma.snd heq; simpa using this
          funext i
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact congrFun h1 j
        · rintro ⟨f, v⟩ hfv
          rw [Finset.mem_sigma] at hfv
          have hlif := (Finset.mem_filter.mp hfv.1).2
          have hv := (Finset.mem_filter.mp hfv.2).2
          refine ⟨Fin.cons v f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · exact linearIndependent_finCons.mpr ⟨hlif, hv⟩
          · ext <;> simp
      rw [hbi]
      have hfiber : ∀ f ∈ goodM,
          (Finset.univ.filter fun v : Fin k → F => v ∉ Submodule.span F (Set.range f)).card =
          Fintype.card F ^ k - Fintype.card F ^ m := by
        intro f hf
        have hli := (Finset.mem_filter.mp hf).2
        have hcomp :
            (Finset.univ.filter fun v : Fin k → F => v ∉ Submodule.span F (Set.range f)).card +
            (Finset.univ.filter fun v : Fin k → F => v ∈ Submodule.span F (Set.range f)).card =
            Fintype.card (Fin k → F) := by
          simp only [Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ v : Fin k → F,
              (if v ∉ Submodule.span F (Set.range f) then 1 else 0) +
              (if v ∈ Submodule.span F (Set.range f) then 1 else 0) = 1 := fun v => by
            by_cases h : v ∈ Submodule.span F (Set.range f) <;> simp [h]
          simp_rw [h1]; simp
        have hspan_card :
            (Finset.univ.filter fun v : Fin k → F => v ∈ Submodule.span F (Set.range f)).card =
            Fintype.card F ^ m := by
          let U := Submodule.span F (Set.range f)
          have h1 : (Finset.univ.filter fun v : Fin k → F => v ∈ U).card = Fintype.card U := by
            exact (Fintype.card_of_subtype (Finset.univ.filter fun v => v ∈ U)
              (fun v => by simp)).symm
          rw [h1]
          have hrank : Module.finrank F U = m := by
            simpa [U] using finrank_span_eq_card hli
          have hcard := Module.card_eq_pow_finrank (K := F) (V := U)
          rw [hrank] at hcard; exact hcard
        have htot : Fintype.card (Fin k → F) = Fintype.card F ^ k := by
          rw [Fintype.card_fun, Fintype.card_fin]
        omega
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- **Two-Sided Finite-Field Rank-Projection Density (`card_proj_det_ne_zero_ge`):**
For any matrix `A : Matrix (Fin r) (Fin c) F` over a finite field `F` with `k ≤ A.rank`, at least
`1 / 16` of all pairs `(L, R) ∈ M_{k×r}(F) × M_{c×k}(F)` satisfy `Matrix.det (L * A * R) ≠ 0`. -/
theorem card_proj_det_ne_zero_ge {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r c k : Nat} (A : Matrix (Fin r) (Fin c) F) (hrank : k ≤ A.rank) :
    Fintype.card (Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F) ≤
      16 * (Finset.univ.filter fun p : Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F =>
        (p.1 * A * p.2).det ≠ 0).card := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  -- Helper: for any `M : Matrix (Fin a) (Fin b) F` with `k ≤ M.rank`, at least `1/4` of
  -- `L : Matrix (Fin k) (Fin a) F` satisfy `(L * M).rank = k`.
  have hleft_quarter : ∀ {a b : Nat} (M : Matrix (Fin a) (Fin b) F), k ≤ M.rank →
      Fintype.card (Matrix (Fin k) (Fin a) F) ≤
        4 * (Finset.univ.filter fun L : Matrix (Fin k) (Fin a) F => (L * M).rank = k).card := by
    intro a b M hMr
    have hka : k ≤ a := by
      have : M.rank ≤ a := by
        unfold Matrix.rank
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range M.mulVecLin)
      omega
    -- Pick a `k`-dimensional subspace `U ≤ range M.mulVecLin`, extend its basis to `Fin a → F`.
    let Rng := LinearMap.range M.mulVecLin
    let bRng := Module.finBasis F Rng
    have hleR : k ≤ Module.finrank F Rng := hMr
    let u : Fin k → (Fin a → F) := fun i => (bRng ⟨i.val, lt_of_lt_of_le i.isLt hleR⟩).val
    have hu_mem : ∀ i : Fin k, u i ∈ Rng := fun i => (bRng ⟨i.val, _⟩).property
    have hu_li : LinearIndependent F u := by
      have h1 : LinearIndependent F (fun i : Fin k => bRng ⟨i.val, lt_of_lt_of_le i.isLt hleR⟩) :=
        bRng.linearIndependent.comp (fun i : Fin k => ⟨i.val, lt_of_lt_of_le i.isLt hleR⟩)
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
      exact h1.map' Rng.subtype Rng.ker_subtype
    -- Extend `u` to a basis of `Fin a → F` indexed by `Fin a` via `Submodule.exists_isCompl`.
    let U := Submodule.span F (Set.range u)
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    have hdimU : Module.finrank F U = k := by simpa [U] using finrank_span_eq_card hu_li
    have hdimV : Module.finrank F V = a - k := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hUV
      rw [Module.finrank_fin_fun, hdimU] at hadd; omega
    let bU : Module.Basis (Fin k) F U :=
      Module.Basis.span hu_li
    let bV : Module.Basis (Fin (a - k)) F V :=
      (Module.finBasis F V).reindex (finCongr hdimV)
    let eDom : ((Fin k → F) × (Fin (a - k) → F)) ≃ₗ[F] (Fin a → F) :=
      (LinearEquiv.prodCongr bU.equivFun.symm bV.equivFun.symm).trans
        (Submodule.prodEquivOfIsCompl U V hUV)
    have heDom_u : ∀ i : Fin k, eDom (Pi.single i 1, 0) = u i := by
      intro i
      change (bU.equivFun.symm (Pi.single i 1) : Fin a → F) +
          (bV.equivFun.symm 0 : Fin a → F) = u i
      rw [map_zero, Submodule.coe_zero, add_zero]
      have h1 : bU.equivFun.symm (Pi.single i 1) = bU i := by
        apply bU.equivFun.injective; simp
      rw [h1]; exact congrArg Subtype.val (Module.Basis.span_apply hu_li i)
    -- Biject `L : Matrix (Fin k) (Fin a) F` with pairs `(P : Fin k → (Fin k → F), Q : Fin (a - k) → (Fin k → F))`
    -- via `L ↦ (fun i => L.mulVec (eDom (Pi.single i 1, 0)), fun j => L.mulVec (eDom (0, Pi.single j 1)))`.
    let toPQ : Matrix (Fin k) (Fin a) F ≃
        (Fin k → (Fin k → F)) × (Fin (a - k) → (Fin k → F)) :=
      (Matrix.toLin' (n := Fin a) (m := Fin k)).toEquiv.trans
        { toFun := fun f =>
            (fun i => f (eDom (Pi.single i 1, 0)), fun j => f (eDom (0, Pi.single j 1)))
          invFun := fun pq =>
            ((LinearMap.coprod (Module.Basis.constr (Pi.basisFun F (Fin k)) F pq.1)
              (Module.Basis.constr (Pi.basisFun F (Fin (a - k))) F pq.2)).comp eDom.symm.toLinearMap)
          left_inv := fun f => by
            apply LinearMap.ext; intro v
            obtain ⟨⟨x, y⟩, rfl⟩ := eDom.surjective v
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
              LinearMap.coprod_apply]
            have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : F) := by
              funext t; simp [Finset.sum_apply, Pi.single_apply]
            have hy : y = ∑ j : Fin (a - k), y j • Pi.single j (1 : F) := by
              funext t; simp [Finset.sum_apply, Pi.single_apply]
            have hx0 : (x, (0 : Fin (a - k) → F)) =
                ∑ i : Fin k, x i • (Pi.single i (1 : F), (0 : Fin (a - k) → F)) := by
              apply Prod.ext
              · rw [Prod.fst_sum]; simpa [Prod.smul_fst] using hx
              · rw [Prod.snd_sum]; simp
            have hy0 : ((0 : Fin k → F), y) =
                ∑ j : Fin (a - k), y j • ((0 : Fin k → F), Pi.single j (1 : F)) := by
              apply Prod.ext
              · rw [Prod.fst_sum]; simp
              · rw [Prod.snd_sum]; simpa [Prod.smul_snd] using hy
            conv_rhs => rw [show (x, y) = (x, 0) + (0, y) from by simp, map_add, map_add]
            congr 1
            · conv_lhs => rw [hx, map_sum]
              conv_rhs => rw [hx0, map_sum, map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, map_smul, map_smul]
              congr 1
              simp
            · conv_lhs => rw [hy, map_sum]
              conv_rhs => rw [hy0, map_sum, map_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, map_smul, map_smul]
              congr 1
              simp
          right_inv := fun ⟨p, q⟩ => by
            refine Prod.ext ?_ ?_
            · funext i
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                LinearEquiv.symm_apply_apply, LinearMap.coprod_apply, map_zero, add_zero]
              simp
            · funext j
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                LinearEquiv.symm_apply_apply, LinearMap.coprod_apply, map_zero, zero_add]
              simp }
    have hgood_sub :
        (Finset.univ.filter fun p : Fin k → (Fin k → F) => LinearIndependent F p).card *
          Fintype.card (Fin (a - k) → (Fin k → F)) ≤
        (Finset.univ.filter fun L : Matrix (Fin k) (Fin a) F => (L * M).rank = k).card := by
      have hcard_prod :
          ((Finset.univ.filter fun p : Fin k → (Fin k → F) => LinearIndependent F p) ×ˢ
            (Finset.univ : Finset (Fin (a - k) → (Fin k → F)))).card =
          (Finset.univ.filter fun p : Fin k → (Fin k → F) => LinearIndependent F p).card *
            Fintype.card (Fin (a - k) → (Fin k → F)) := by
        rw [Finset.card_product, Finset.card_univ]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn (fun pq => toPQ.symm pq) (fun pq hpq => ?_)
        (fun _ _ _ _ h => toPQ.symm.injective h)
      have hli : LinearIndependent F pq.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hpq).1).2
      let L := toPQ.symm pq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ L, ?_⟩
      have hLM_le : (L * M).rank ≤ k := by
        unfold Matrix.rank
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (L * M).mulVecLin)
      have hLM_ge : k ≤ (L * M).rank := by
        have hmem_range : ∀ i : Fin k, pq.1 i ∈ LinearMap.range (L * M).mulVecLin := by
          intro i
          obtain ⟨z, hz⟩ := hu_mem i
          rw [Matrix.mulVecLin_apply] at hz
          refine ⟨z, ?_⟩
          rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hz]
          have hLi : (toPQ L).1 i = pq.1 i :=
            congrFun (congrArg Prod.fst (toPQ.apply_symm_apply pq)) i
          change L.mulVec (eDom (Pi.single i 1, 0)) = pq.1 i at hLi
          rw [heDom_u i] at hLi
          exact hLi
        have hsub : Submodule.span F (Set.range pq.1) ≤ LinearMap.range (L * M).mulVecLin :=
          Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem_range i)
        have hfin : Module.finrank F (Submodule.span F (Set.range pq.1)) = k := by
          simpa using finrank_span_eq_card hli
        unfold Matrix.rank
        exact le_trans (le_of_eq hfin.symm) (Submodule.finrank_mono hsub)
      exact le_antisymm hLM_le hLM_ge
    have hli_card := card_linearIndependent_fin (F := F) k k le_rfl
    have hgl := nat_card_gl_ge_quarter hq2 k
    have hcard_M : Fintype.card (Matrix (Fin k) (Fin a) F) =
        Fintype.card F ^ (k * k) * Fintype.card (Fin (a - k) → (Fin k → F)) := by
      change Fintype.card (Fin k → Fin a → F) = _
      simp only [Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm a k, ← Nat.mul_add, Nat.add_sub_of_le hka]
    rw [hcard_M]
    calc Fintype.card F ^ (k * k) * Fintype.card (Fin (a - k) → (Fin k → F))
        ≤ (4 * ∏ j ∈ Finset.range k, (Fintype.card F ^ k - Fintype.card F ^ j)) *
            Fintype.card (Fin (a - k) → (Fin k → F)) := Nat.mul_le_mul_right _ hgl
      _ = 4 * ((Finset.univ.filter fun p : Fin k → (Fin k → F) => LinearIndependent F p).card *
            Fintype.card (Fin (a - k) → (Fin k → F))) := by rw [← hli_card]; ring
      _ ≤ 4 * (Finset.univ.filter fun L : Matrix (Fin k) (Fin a) F => (L * M).rank = k).card :=
            Nat.mul_le_mul_left 4 hgood_sub
  -- Combine left projection `L` and right projection `R` (via transpose).
  let goodL := Finset.univ.filter fun L : Matrix (Fin k) (Fin r) F => (L * A).rank = k
  have hL := hleft_quarter A hrank
  have hR_each : ∀ L ∈ goodL,
      Fintype.card (Matrix (Fin c) (Fin k) F) ≤
        4 * (Finset.univ.filter fun R : Matrix (Fin c) (Fin k) F => (L * A * R).det ≠ 0).card := by
    intro L hLmem
    have hLrk : k ≤ (L * A)ᵀ.rank := by
      rw [Matrix.rank_transpose]; exact le_of_eq (Finset.mem_filter.mp hLmem).2.symm
    have hR' := hleft_quarter (L * A)ᵀ hLrk
    have hcard_tr : Fintype.card (Matrix (Fin k) (Fin c) F) = Fintype.card (Matrix (Fin c) (Fin k) F) := by
      change Fintype.card (Fin k → Fin c → F) = Fintype.card (Fin c → Fin k → F)
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hcard_tr] at hR'
    refine le_trans hR' (Nat.mul_le_mul_left 4 ?_)
    refine Finset.card_le_card_of_injOn Matrix.transpose (fun R' hR'm => ?_)
      (fun _ _ _ _ h => Matrix.transpose_injective h)
    have hrk := (Finset.mem_filter.mp hR'm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ R'ᵀ, ?_⟩
    have htr : (L * A * R'ᵀ)ᵀ = R' * (L * A)ᵀ := by simp [Matrix.transpose_mul]
    rw [← Matrix.det_transpose, htr]
    intro hdet0
    have hns : ¬ IsUnit (R' * (L * A)ᵀ).det := by rw [hdet0]; exact not_isUnit_zero
    have hlin : LinearMap.range (R' * (L * A)ᵀ).mulVecLin = ⊤ := by
      dsimp only [Matrix.rank] at hrk
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrk)
    have hsurj : Function.Surjective (R' * (L * A)ᵀ).mulVecLin := LinearMap.range_eq_top.mp hlin
    have hinj : Function.Injective (R' * (L * A)ᵀ).mulVecLin :=
      LinearMap.injective_iff_surjective.mpr hsurj
    have hunit : IsUnit (R' * (L * A)ᵀ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr
        (by
          let e := LinearEquiv.ofBijective (R' * (L * A)ᵀ).mulVecLin ⟨hinj, hsurj⟩
          let N : Matrix (Fin k) (Fin k) F := LinearMap.toMatrix' e.symm.toLinearMap
          have hmul : (R' * (L * A)ᵀ) * N = 1 := by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_one]
            apply LinearMap.ext; intro v
            simp only [LinearMap.comp_apply, LinearMap.id_apply, N, Matrix.toLin'_toMatrix',
              LinearEquiv.coe_toLinearMap]
            exact e.apply_symm_apply v
          have hdet1 := congrArg Matrix.det hmul
          rw [Matrix.det_mul, Matrix.det_one] at hdet1
          exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet1⟩)
    exact hns ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hsum_R :
      goodL.card * Fintype.card (Matrix (Fin c) (Fin k) F) ≤
      4 * (Finset.univ.filter fun p : Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F =>
        (p.1 * A * p.2).det ≠ 0).card := by
    calc goodL.card * Fintype.card (Matrix (Fin c) (Fin k) F)
        = ∑ _L ∈ goodL, Fintype.card (Matrix (Fin c) (Fin k) F) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ L ∈ goodL,
            4 * (Finset.univ.filter fun R : Matrix (Fin c) (Fin k) F => (L * A * R).det ≠ 0).card :=
          Finset.sum_le_sum hR_each
      _ = 4 * ∑ L ∈ goodL,
            (Finset.univ.filter fun R : Matrix (Fin c) (Fin k) F => (L * A * R).det ≠ 0).card := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * (Finset.univ.filter fun p : Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F =>
            (p.1 * A * p.2).det ≠ 0).card := by
          refine Nat.mul_le_mul_left 4 ?_
          rw [← Finset.card_sigma]
          refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) (fun x hx => ?_)
            (fun ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h => by cases h; rfl)
          have hx' := Finset.mem_coe.mp hx
          rw [Finset.mem_sigma] at hx'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx'.2).2⟩
  rw [Fintype.card_prod]
  calc Fintype.card (Matrix (Fin k) (Fin r) F) * Fintype.card (Matrix (Fin c) (Fin k) F)
      ≤ (4 * goodL.card) * Fintype.card (Matrix (Fin c) (Fin k) F) := Nat.mul_le_mul_right _ hL
    _ = 4 * (goodL.card * Fintype.card (Matrix (Fin c) (Fin k) F)) := by ring
    _ ≤ 4 * (4 * (Finset.univ.filter fun p : Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F =>
          (p.1 * A * p.2).det ≠ 0).card) := Nat.mul_le_mul_left 4 hsum_R
    _ = 16 * (Finset.univ.filter fun p : Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F =>
          (p.1 * A * p.2).det ≠ 0).card := by ring

/-- **Deterministic Rank Hitting Set (`exists_rank_hitting_set`):**
For any matrix family `A : Assignment n → Matrix (Fin r) (Fin c) F` over a finite field `F` and
any `k`, there exist at most `11 * n + 1` fixed pairs `(L_j, R_j)` such that for EVERY `x`,
`k ≤ (A x).rank ↔ ∃ (L, R) ∈ ps, (L * A x * R).det ≠ 0`. -/
theorem exists_rank_hitting_set {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r c : Nat} (A : Assignment n → Matrix (Fin r) (Fin c) F) (k : Nat) :
    ∃ ps : List (Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F),
      ps.length ≤ 11 * n + 1 ∧
      ∀ x : Assignment n,
        k ≤ (A x).rank ↔ ∃ p ∈ ps, (p.1 * A x * p.2).det ≠ 0 := by
  classical
  let P := Matrix (Fin k) (Fin r) F × Matrix (Fin c) (Fin k) F
  let U0 : Finset (Assignment n) := Finset.univ.filter fun x => k ≤ (A x).rank
  have hgreedy : ∀ (t : Nat) (U : Finset (Assignment n)),
      (∀ x ∈ U, k ≤ (A x).rank) →
      ∃ ps : List P, ps.length ≤ t ∧
        16 ^ t * (U.filter fun x => ∀ p ∈ ps, (p.1 * A x * p.2).det = 0).card ≤
          15 ^ t * U.card := by
    intro t
    induction t with
    | zero =>
        intro U _
        refine ⟨[], le_rfl, by simp⟩
    | succ t ih =>
        intro U hU
        by_cases hne : U.Nonempty
        · -- Double counting over `(x, p) ∈ U × P` finds `p₀` hitting `≥ |U| / 16` elements.
          have hsum_ge : U.card * Fintype.card P ≤
              16 * ∑ p : P, (U.filter fun x => (p.1 * A x * p.2).det ≠ 0).card := by
            have hswap : (∑ p : P, (U.filter fun x => (p.1 * A x * p.2).det ≠ 0).card) =
                ∑ x ∈ U, (Finset.univ.filter fun p : P => (p.1 * A x * p.2).det ≠ 0).card := by
              simp only [Finset.card_filter]
              exact Finset.sum_comm
            rw [hswap, Finset.mul_sum]
            calc U.card * Fintype.card P = ∑ _x ∈ U, Fintype.card P := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ x ∈ U, 16 * (Finset.univ.filter fun p : P => (p.1 * A x * p.2).det ≠ 0).card :=
                  Finset.sum_le_sum fun x hx => card_proj_det_ne_zero_ge (A x) (hU x hx)
          have hPpos : 0 < Fintype.card P := Fintype.card_pos
          have hex : ∃ p₀ : P, U.card ≤ 16 * (U.filter fun x => (p₀.1 * A x * p₀.2).det ≠ 0).card := by
            by_contra hall
            push Not at hall
            have hlt : ∑ p : P, (16 * (U.filter fun x => (p.1 * A x * p.2).det ≠ 0).card) <
                ∑ _p : P, U.card :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => hall p
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
              mul_comm (Fintype.card P) U.card] at hlt
            omega
          obtain ⟨p₀, hp₀⟩ := hex
          let U' := U.filter fun x => (p₀.1 * A x * p₀.2).det = 0
          have hpart : U'.card + (U.filter fun x => (p₀.1 * A x * p₀.2).det ≠ 0).card = U.card := by
            dsimp only [U']
            simp only [Finset.card_filter, ← Finset.sum_add_distrib]
            have h1 : ∀ x : Assignment n,
                (if (p₀.1 * A x * p₀.2).det = 0 then 1 else 0) +
                (if (p₀.1 * A x * p₀.2).det ≠ 0 then 1 else 0) = 1 := fun x => by
              by_cases h : (p₀.1 * A x * p₀.2).det = 0 <;> simp [h]
            simp_rw [h1]; simp
          have hshrink : 16 * U'.card ≤ 15 * U.card := by omega
          obtain ⟨ps', hlen', hbd'⟩ := ih U' (fun x hx => hU x (Finset.mem_filter.mp hx).1)
          refine ⟨p₀ :: ps', by simp; omega, ?_⟩
          have hfilt_eq : (U.filter fun x => ∀ p ∈ p₀ :: ps', (p.1 * A x * p.2).det = 0) =
              (U'.filter fun x => ∀ p ∈ ps', (p.1 * A x * p.2).det = 0) := by
            ext x; simp [U', Finset.mem_filter, and_assoc]
          rw [hfilt_eq, pow_succ, pow_succ]
          calc 16 ^ t * 16 * (U'.filter fun x => ∀ p ∈ ps', (p.1 * A x * p.2).det = 0).card
              = 16 * (16 ^ t * (U'.filter fun x => ∀ p ∈ ps', (p.1 * A x * p.2).det = 0).card) := by ring
            _ ≤ 16 * (15 ^ t * U'.card) := Nat.mul_le_mul_left 16 hbd'
            _ = 15 ^ t * (16 * U'.card) := by ring
            _ ≤ 15 ^ t * (15 * U.card) := Nat.mul_le_mul_left _ hshrink
            _ = 15 ^ t * 15 * U.card := by ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne; refine ⟨[], Nat.zero_le _, by simp⟩
  obtain ⟨ps, hlen, hbd⟩ := hgreedy (11 * n + 1) U0 (fun x hx => (Finset.mem_filter.mp hx).2)
  have hU0_le : U0.card ≤ 2 ^ n := by
    calc U0.card ≤ (Finset.univ : Finset (Assignment n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ n := by simp [Assignment]
  have h15_11 : 2 * 15 ^ 11 ≤ 16 ^ 11 := by decide
  have hpow_lt : 15 ^ (11 * n + 1) * 2 ^ n < 16 ^ (11 * n + 1) := by
    have hpow_le : 15 ^ (11 * n) * 2 ^ n ≤ 16 ^ (11 * n) := by
      have h1 : 15 ^ (11 * n) * 2 ^ n = (15 ^ 11 * 2) ^ n := by rw [mul_pow, ← pow_mul]
      have h2 : 16 ^ (11 * n) = (16 ^ 11) ^ n := by rw [← pow_mul]
      rw [h1, h2]
      exact Nat.pow_le_pow_left (by omega) n
    rw [pow_succ, pow_succ]
    have hpos : 0 < 16 ^ (11 * n) := Nat.pow_pos (by decide)
    nlinarith
  have hempty_card : (U0.filter fun x => ∀ p ∈ ps, (p.1 * A x * p.2).det = 0).card = 0 := by
    by_contra hnz
    have h1 : 16 ^ (11 * n + 1) ≤ 16 ^ (11 * n + 1) *
        (U0.filter fun x => ∀ p ∈ ps, (p.1 * A x * p.2).det = 0).card :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hnz)
    have h2 : 15 ^ (11 * n + 1) * U0.card ≤ 15 ^ (11 * n + 1) * 2 ^ n :=
      Nat.mul_le_mul_left _ hU0_le
    omega
  refine ⟨ps, hlen, fun x => ?_⟩
  constructor
  · intro hrk
    by_contra hnone
    push Not at hnone
    have hmem : x ∈ U0.filter fun x => ∀ p ∈ ps, (p.1 * A x * p.2).det = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrk⟩, hnone⟩
    have hpos : 0 < (U0.filter fun x => ∀ p ∈ ps, (p.1 * A x * p.2).det = 0).card :=
      Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  · rintro ⟨⟨L, R⟩, _, hdet⟩
    have hunit : IsUnit (L * A x * R).det := isUnit_iff_ne_zero.mpr hdet
    have hmat_unit : IsUnit (L * A x * R) := (Matrix.isUnit_iff_isUnit_det _).mpr hunit
    obtain ⟨N, hN⟩ := hmat_unit.exists_right_inv
    have hsurj : Function.Surjective (L * A x * R).mulVecLin := fun v =>
      ⟨N.mulVec v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec]⟩
    have hrk_eq : (L * A x * R).rank = k := by
      unfold Matrix.rank
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have hle1 : (L * A x * R).rank ≤ (L * A x).rank := Matrix.rank_mul_le_left (L * A x) R
    have hle2 : (L * A x).rank ≤ (A x).rank := Matrix.rank_mul_le_right L (A x)
    omega

private theorem sum_bp_size_le {p n : Nat} (ls : List (ModPBP (ZMod p) n)) (Bbd : Nat)
    (hle : ∀ B₀ ∈ ls, B₀.size ≤ Bbd) :
    (ls.map ModPBP.size).sum ≤ ls.length * Bbd := by
  induction ls with
  | nil => simp
  | cons B₀ tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hle B₀ List.mem_cons_self
      have h2 := ih (fun b hb => hle b (List.mem_cons_of_mem B₀ hb))
      nlinarith

private theorem rankGeActToModPBP {p : Nat} [Fact p.Prime] {n : Nat}
    (S' : SpanProgram (ZMod p) n) (k : Nat) (hk : 1 ≤ k) :
    ∃ B : ModPBP (ZMod p) n,
      B.size ≤ p * (p * ((11 * n + 1) * (3 * k ^ 4 * (S'.rows + 1) + 14)) + 12) ∧
      ∀ x : Assignment n, B.Accepts x ↔ k ≤ (activeColMat S' x).rank := by
  classical
  obtain ⟨ps, hps_len, hps_iff⟩ := exists_rank_hitting_set (activeColMat S') k
  let mkDetBP (pr : Matrix (Fin k) (Fin S'.cols) (ZMod p) × Matrix (Fin S'.rows) (Fin k) (ZMod p)) :
      ModPBP (ZMod p) n :=
    detModPBP k hk (fun _ _ => 0) S'.label
      (fun a b i => (∑ u : Fin S'.cols, pr.1 a u * S'.mat i u) * pr.2 i b)
  have hmk_spec : ∀ pr, (mkDetBP pr).size ≤ 3 * k ^ 4 * (S'.rows + 1) + 4 ∧
      ∀ x : Assignment n, (mkDetBP pr).evalVal x = (pr.1 * activeColMat S' x * pr.2).det := by
    intro ⟨L, R⟩
    have hd := detModPBP_spec k hk (fun _ _ => (0 : ZMod p)) S'.label
      (fun a b i => (∑ u : Fin S'.cols, L a u * S'.mat i u) * R i b)
    refine ⟨hd.1, fun x => ?_⟩
    rw [hd.2 x]
    congr 1; ext a b
    simp only [affineMatEval, zero_add, Matrix.mul_apply, activeColMat]
    have hswap : (∑ i : Fin S'.rows,
        (∑ u : Fin S'.cols, L a u * if (S'.label i).eval x = true then S'.mat i u else 0) * R i b) =
        ∑ i : Fin S'.rows,
          if (S'.label i).eval x = true then (∑ u : Fin S'.cols, L a u * S'.mat i u) * R i b else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases (S'.label i).eval x <;> simp
    exact hswap.symm
  let Bs := ps.map mkDetBP
  let B := orListModPBP n Bs
  have hor := orListModPBP_spec Bs
  have hsum_sz : (Bs.map ModPBP.size).sum + 10 * Bs.length ≤
      (11 * n + 1) * (3 * k ^ 4 * (S'.rows + 1) + 14) := by
    have hmap : (Bs.map ModPBP.size).sum ≤ Bs.length * (3 * k ^ 4 * (S'.rows + 1) + 4) :=
      sum_bp_size_le Bs _ (fun B₀ hB₀ => by
        obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hB₀; exact (hmk_spec pr).1)
    have hlen_eq : Bs.length ≤ 11 * n + 1 := by simpa [Bs] using hps_len
    calc (Bs.map ModPBP.size).sum + 10 * Bs.length
        ≤ Bs.length * (3 * k ^ 4 * (S'.rows + 1) + 4) + 10 * Bs.length :=
          Nat.add_le_add_right hmap _
      _ = Bs.length * (3 * k ^ 4 * (S'.rows + 1) + 14) := by ring
      _ ≤ (11 * n + 1) * (3 * k ^ 4 * (S'.rows + 1) + 14) :=
          Nat.mul_le_mul_right _ hlen_eq
  refine ⟨B, ?_, fun x => ?_⟩
  · refine le_trans hor.1 ?_
    exact Nat.mul_le_mul_left p (Nat.add_le_add_right (Nat.mul_le_mul_left p hsum_sz) 12)
  · rw [hor.2 x, hps_iff x]
    simp only [Bs, List.mem_map, exists_exists_and_eq_and, ModPBP.Accepts]
    exact exists_congr fun pr => by rw [(hmk_spec pr).2 x]

private theorem rankGeAugToModPBP {p : Nat} [Fact p.Prime] {n : Nat}
    (S' : SpanProgram (ZMod p) n) (k : Nat) (hk : 1 ≤ k) :
    ∃ B : ModPBP (ZMod p) n,
      B.size ≤ p * (p * ((11 * n + 1) * (3 * k ^ 4 * (S'.rows + 1) + 14)) + 12) ∧
      ∀ x : Assignment n, B.Accepts x ↔ k ≤ (augmentedColMat S' x).rank := by
  classical
  obtain ⟨ps, hps_len, hps_iff⟩ := exists_rank_hitting_set (augmentedColMat S') k
  let mkDetBP (pr : Matrix (Fin k) (Fin S'.cols) (ZMod p) × Matrix (Fin (S'.rows + 1)) (Fin k) (ZMod p)) :
      ModPBP (ZMod p) n :=
    detModPBP k hk
      (fun a b => (∑ u : Fin S'.cols, pr.1 a u * S'.target u) * pr.2 ⟨S'.rows, Nat.lt_succ_self _⟩ b)
      S'.label
      (fun a b i => (∑ u : Fin S'.cols, pr.1 a u * S'.mat i u) * pr.2 (Fin.castSucc i) b)
  have hmk_spec : ∀ pr, (mkDetBP pr).size ≤ 3 * k ^ 4 * (S'.rows + 1) + 4 ∧
      ∀ x : Assignment n, (mkDetBP pr).evalVal x = (pr.1 * augmentedColMat S' x * pr.2).det := by
    intro ⟨L, R⟩
    have hd := detModPBP_spec k hk
      (fun a b => (∑ u : Fin S'.cols, L a u * S'.target u) * R ⟨S'.rows, Nat.lt_succ_self _⟩ b)
      S'.label
      (fun a b i => (∑ u : Fin S'.cols, L a u * S'.mat i u) * R (Fin.castSucc i) b)
    refine ⟨hd.1, fun x => ?_⟩
    rw [hd.2 x]
    congr 1; ext a b
    simp only [affineMatEval, Matrix.mul_apply, Fin.sum_univ_castSucc]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : (Fin.castSucc i).val < S'.rows := i.isLt
      have heq : ∀ u : Fin S'.cols, augmentedColMat S' x u (Fin.castSucc i) =
          if (S'.label i).eval x = true then S'.mat i u else 0 := fun u => by
        dsimp only [augmentedColMat, activeColMat]; simp only [hlt, ↓reduceDIte]; rfl
      simp_rw [heq]
      cases (S'.label i).eval x <;> simp
    · have hnot : ¬ (Fin.last S'.rows).val < S'.rows := lt_irrefl S'.rows
      have heq : ∀ u : Fin S'.cols, augmentedColMat S' x u (Fin.last S'.rows) = S'.target u := fun u => by
        dsimp only [augmentedColMat]; simp only [hnot, ↓reduceDIte]
      simp_rw [heq]; rfl
  let Bs := ps.map mkDetBP
  let B := orListModPBP n Bs
  have hor := orListModPBP_spec Bs
  have hsum_sz : (Bs.map ModPBP.size).sum + 10 * Bs.length ≤
      (11 * n + 1) * (3 * k ^ 4 * (S'.rows + 1) + 14) := by
    have hmap : (Bs.map ModPBP.size).sum ≤ Bs.length * (3 * k ^ 4 * (S'.rows + 1) + 4) :=
      sum_bp_size_le Bs _ (fun B₀ hB₀ => by
        obtain ⟨pr, _, rfl⟩ := List.mem_map.mp hB₀; exact (hmk_spec pr).1)
    have hlen_eq : Bs.length ≤ 11 * n + 1 := by simpa [Bs] using hps_len
    calc (Bs.map ModPBP.size).sum + 10 * Bs.length
        ≤ Bs.length * (3 * k ^ 4 * (S'.rows + 1) + 4) + 10 * Bs.length :=
          Nat.add_le_add_right hmap _
      _ = Bs.length * (3 * k ^ 4 * (S'.rows + 1) + 14) := by ring
      _ ≤ (11 * n + 1) * (3 * k ^ 4 * (S'.rows + 1) + 14) :=
          Nat.mul_le_mul_right _ hlen_eq
  refine ⟨B, ?_, fun x => ?_⟩
  · refine le_trans hor.1 ?_
    exact Nat.mul_le_mul_left p (Nat.add_le_add_right (Nat.mul_le_mul_left p hsum_sz) 12)
  · rw [hor.2 x, hps_iff x]
    simp only [Bs, List.mem_map, exists_exists_and_eq_and, ModPBP.Accepts]
    exact exists_congr fun pr => by rw [(hmk_spec pr).2 x]

private theorem stepBP_size_arith {p n R k r sAug sAct sNot sOr : Nat}
    (hp1 : 1 ≤ p) (hR2 : 2 ≤ R) (hkR : k ≤ R) (hrR : r + 1 ≤ R)
    (haug : sAug ≤ p * (p * ((11 * n + 1) * (3 * k ^ 4 * (r + 1) + 14)) + 12))
    (hact : sAct ≤ p * (p * ((11 * n + 1) * (3 * k ^ 4 * (r + 1) + 14)) + 12))
    (hnot : sNot = (p - 1) * (sAug + 1) + 8)
    (hor : sOr ≤ p * (p * (sNot + sAct + 20) + 12)) :
    sOr ≤ 50 * p ^ 5 * (n + 1) * R ^ 6 := by
  have hk4 : k ^ 4 ≤ R ^ 4 := Nat.pow_le_pow_left hkR 4
  have hR5 : 32 ≤ R ^ 5 := by have := Nat.pow_le_pow_left hR2 5; omega
  have hbase_le : 3 * k ^ 4 * (r + 1) + 14 ≤ 4 * R ^ 5 := by
    have h1 : k ^ 4 * (r + 1) ≤ R ^ 4 * R := Nat.mul_le_mul hk4 hrR
    have hpow : R ^ 4 * R = R ^ 5 := by ring
    nlinarith
  have hsub1 : (11 * n + 1) * (3 * k ^ 4 * (r + 1) + 14) ≤ 44 * (n + 1) * R ^ 5 := by
    have : 11 * n + 1 ≤ 11 * (n + 1) := by omega
    calc (11 * n + 1) * (3 * k ^ 4 * (r + 1) + 14)
        ≤ (11 * (n + 1)) * (4 * R ^ 5) := Nat.mul_le_mul this hbase_le
      _ = 44 * (n + 1) * R ^ 5 := by ring
  have hB_le : ∀ sz, sz ≤ p * (p * ((11 * n + 1) * (3 * k ^ 4 * (r + 1) + 14)) + 12) →
      sz ≤ 45 * p ^ 2 * (n + 1) * R ^ 5 := by
    intro sz hsz
    have h12 : 12 ≤ (n + 1) * R ^ 5 := by nlinarith
    have hpp : p * (p * (44 * (n + 1) * R ^ 5) + 12) ≤ 45 * p ^ 2 * (n + 1) * R ^ 5 := by
      have h1 : 12 ≤ p * ((n + 1) * R ^ 5) := le_trans h12 (Nat.le_mul_of_pos_left _ hp1)
      have h2 : p * (44 * (n + 1) * R ^ 5) + 12 ≤ p * (45 * (n + 1) * R ^ 5) := by nlinarith
      calc p * (p * (44 * (n + 1) * R ^ 5) + 12)
          ≤ p * (p * (45 * (n + 1) * R ^ 5)) := Nat.mul_le_mul_left p h2
        _ = 45 * p ^ 2 * (n + 1) * R ^ 5 := by ring
    exact le_trans hsz
      (le_trans (Nat.mul_le_mul_left p (Nat.add_le_add_right (Nat.mul_le_mul_left p hsub1) 12)) hpp)
  have haug_sz : sAug ≤ 45 * p ^ 2 * (n + 1) * R ^ 5 := hB_le sAug haug
  have hact_sz : sAct ≤ 45 * p ^ 2 * (n + 1) * R ^ 5 := hB_le sAct hact
  have hp3 : p ≤ p ^ 3 := by
    calc p = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * (p * p) := Nat.mul_le_mul_left p (by nlinarith)
      _ = p ^ 3 := by ring
  have hp23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp1 (by decide)
  have hp3_pos : 1 ≤ p ^ 3 := Nat.pow_pos hp1
  have hnot_sz : sNot ≤ 46 * p ^ 3 * (n + 1) * R ^ 5 := by
    have hnot1 : sNot = (p - 1) * sAug + (p - 1) + 8 := by rw [hnot, Nat.mul_succ]
    rw [hnot1]
    have h9 : p - 1 + 8 ≤ p ^ 3 * (n + 1) * R ^ 5 := by
      have h1 : p - 1 + 8 ≤ 8 * p := by omega
      have h2 : 8 * p ≤ 8 * p ^ 3 := Nat.mul_le_mul_left 8 hp3
      have h3 : 8 ≤ (n + 1) * R ^ 5 := by nlinarith
      have h4 : 8 * p ^ 3 ≤ p ^ 3 * ((n + 1) * R ^ 5) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h3
      calc p - 1 + 8 ≤ 8 * p := h1
        _ ≤ 8 * p ^ 3 := h2
        _ ≤ p ^ 3 * ((n + 1) * R ^ 5) := h4
        _ = p ^ 3 * (n + 1) * R ^ 5 := by ring
    have hmul : (p - 1) * sAug ≤ 45 * p ^ 3 * (n + 1) * R ^ 5 := by
      calc (p - 1) * sAug ≤ p * (45 * p ^ 2 * (n + 1) * R ^ 5) :=
            Nat.mul_le_mul (Nat.sub_le p 1) haug_sz
        _ = 45 * p ^ 3 * (n + 1) * R ^ 5 := by ring
    calc (p - 1) * sAug + (p - 1) + 8
        = (p - 1) * sAug + (p - 1 + 8) := by omega
      _ ≤ 45 * p ^ 3 * (n + 1) * R ^ 5 + p ^ 3 * (n + 1) * R ^ 5 := Nat.add_le_add hmul h9
      _ = 46 * p ^ 3 * (n + 1) * R ^ 5 := by ring
  have hact3 : sAct ≤ 45 * p ^ 3 * (n + 1) * R ^ 5 := by
    calc sAct ≤ 45 * p ^ 2 * (n + 1) * R ^ 5 := hact_sz
      _ = 45 * (n + 1) * R ^ 5 * p ^ 2 := by ring
      _ ≤ 45 * (n + 1) * R ^ 5 * p ^ 3 := Nat.mul_le_mul_left _ hp23
      _ = 45 * p ^ 3 * (n + 1) * R ^ 5 := by ring
  have h20 : 20 ≤ p ^ 3 * (n + 1) * R ^ 5 := by
    have : 20 ≤ (n + 1) * R ^ 5 := by nlinarith
    calc 20 ≤ 1 * ((n + 1) * R ^ 5) := by omega
      _ ≤ p ^ 3 * ((n + 1) * R ^ 5) := Nat.mul_le_mul_right _ hp3_pos
      _ = p ^ 3 * (n + 1) * R ^ 5 := by ring
  have hsum_pair : sNot + sAct + 20 ≤ 92 * p ^ 3 * (n + 1) * R ^ 5 := by
    calc sNot + sAct + 20
        ≤ 46 * p ^ 3 * (n + 1) * R ^ 5 + 45 * p ^ 3 * (n + 1) * R ^ 5 +
            p ^ 3 * (n + 1) * R ^ 5 := Nat.add_le_add (Nat.add_le_add hnot_sz hact3) h20
      _ = 92 * p ^ 3 * (n + 1) * R ^ 5 := by ring
  have h12 : 12 ≤ p ^ 4 * (n + 1) * R ^ 5 := by
    have h1 : 1 ≤ p ^ 4 := Nat.pow_pos hp1
    have h2 : 12 ≤ (n + 1) * R ^ 5 := by nlinarith
    calc 12 ≤ 1 * ((n + 1) * R ^ 5) := by omega
      _ ≤ p ^ 4 * ((n + 1) * R ^ 5) := Nat.mul_le_mul_right _ h1
      _ = p ^ 4 * (n + 1) * R ^ 5 := by ring
  have hR6 : 2 * R ^ 5 ≤ R ^ 6 := by
    calc 2 * R ^ 5 ≤ R * R ^ 5 := Nat.mul_le_mul_right _ hR2
      _ = R ^ 6 := by ring
  have hfinal :
      p * (p * (92 * p ^ 3 * (n + 1) * R ^ 5) + 12) ≤ 50 * p ^ 5 * (n + 1) * R ^ 6 := by
    have hmid : p * (92 * p ^ 3 * (n + 1) * R ^ 5) + 12 ≤ 93 * p ^ 4 * (n + 1) * R ^ 5 := by
      have heq : p * (92 * p ^ 3 * (n + 1) * R ^ 5) = 92 * p ^ 4 * (n + 1) * R ^ 5 := by ring
      rw [heq]
      calc 92 * p ^ 4 * (n + 1) * R ^ 5 + 12
          ≤ 92 * p ^ 4 * (n + 1) * R ^ 5 + p ^ 4 * (n + 1) * R ^ 5 := Nat.add_le_add_left h12 _
        _ = 93 * p ^ 4 * (n + 1) * R ^ 5 := by ring
    calc p * (p * (92 * p ^ 3 * (n + 1) * R ^ 5) + 12)
        ≤ p * (93 * p ^ 4 * (n + 1) * R ^ 5) := Nat.mul_le_mul_left p hmid
      _ = 93 * (p ^ 5 * (n + 1) * R ^ 5) := by ring
      _ ≤ 100 * (p ^ 5 * (n + 1) * R ^ 5) := Nat.mul_le_mul_right _ (by decide)
      _ = 50 * p ^ 5 * (n + 1) * (2 * R ^ 5) := by ring
      _ ≤ 50 * p ^ 5 * (n + 1) * R ^ 6 := Nat.mul_le_mul_left _ hR6
  exact le_trans hor
    (le_trans
      (Nat.mul_le_mul_left p (Nat.add_le_add_right (Nat.mul_le_mul_left p hsum_pair) 12))
      hfinal)

/-- **Karchmer–Wigderson (1993) Direction 2 (`spToModPBP_spec`):**
Every `SpanProgram (ZMod p) n` (`p` prime) of size `r = S.rows` compiles into an equivalent
`ModPBP (ZMod p) n` of polynomial size `O(p ^ 5 * (n + 1) * (r + 2) ^ 7)`. -/
theorem spToModPBP_spec {p : Nat} [Fact p.Prime] {n : Nat} (S : SpanProgram (ZMod p) n) :
    ∃ B : ModPBP (ZMod p) n,
      B.size ≤ 60 * p ^ 5 * (n + 1) * (S.rows + 2) ^ 7 ∧
      ∀ x : Assignment n, B.Accepts x ↔ spAccepts S x := by
  classical
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hcomp := spCompressCols_spec S
  let S' := spCompressCols S
  have hS'_rows : S'.rows = S.rows := hcomp.1
  have hS'_cols : S'.cols ≤ S.rows + 1 := hcomp.2.2.1
  -- Build one `ModPBP` `B_k` per `k ∈ {1, ..., S'.cols}` checking `rank aug ≥ k → rank act ≥ k`.
  let R := S.rows + 2
  have hR2 : 2 ≤ R := by dsimp [R]; omega
  let stepBP (j : Fin S'.cols) : ModPBP (ZMod p) n :=
    let k := j.val + 1
    let Baug := Classical.choose (rankGeAugToModPBP S' k (by omega))
    let Bact := Classical.choose (rankGeActToModPBP S' k (by omega))
    orModPBP (notModPBP Baug) Bact
  have hstep_spec : ∀ j : Fin S'.cols,
      (stepBP j).size ≤ 50 * p ^ 5 * (n + 1) * R ^ 6 ∧
      ∀ x : Assignment n,
        (stepBP j).Accepts x ↔ (j.val + 1 ≤ (augmentedColMat S' x).rank → j.val + 1 ≤ (activeColMat S' x).rank) := by
    intro j
    let k := j.val + 1
    let Baug := Classical.choose (rankGeAugToModPBP S' k (by omega))
    let Bact := Classical.choose (rankGeActToModPBP S' k (by omega))
    have haug := Classical.choose_spec (rankGeAugToModPBP S' k (by omega))
    have hact := Classical.choose_spec (rankGeActToModPBP S' k (by omega))
    have hnot := notModPBP_spec Baug
    have hor := orModPBP_spec (notModPBP Baug) Bact
    refine ⟨stepBP_size_arith hp1 hR2 (by dsimp [k, R]; omega) (by dsimp [R]; omega)
        haug.1 hact.1 hnot.1 hor.1, fun x => ?_⟩
    change (orModPBP (notModPBP Baug) Bact).Accepts x ↔ _
    rw [hor.2 x, hnot.2 x, haug.2 x, hact.2 x]
    tauto
  let Bs := (List.finRange S'.cols).map stepBP
  let B := andListModPBP n Bs
  have hand := andListModPBP_spec Bs
  refine ⟨B, ?_, fun x => ?_⟩
  · rw [hand.1]
    have hsum : (Bs.map fun B₀ => B₀.size + 1).sum ≤
        Bs.length * (50 * p ^ 5 * (n + 1) * R ^ 6 + 1) := by
      have hgen : ∀ (ls : List (ModPBP (ZMod p) n)) (Bbd : Nat),
          (∀ B₀ ∈ ls, B₀.size + 1 ≤ Bbd) →
          (ls.map fun B₀ => B₀.size + 1).sum ≤ ls.length * Bbd := by
        intro ls Bbd hle
        induction ls with
        | nil => simp
        | cons B₀ tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hle B₀ List.mem_cons_self
            have h2 := ih (fun b hb => hle b (List.mem_cons_of_mem B₀ hb))
            nlinarith
      exact hgen Bs _ (fun B₀ hB₀ => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hB₀
        exact Nat.add_le_add_right (hstep_spec j).1 1)
    have hlen : Bs.length ≤ R := by simp [Bs, R]; omega
    have hR6 : 64 ≤ R ^ 6 := by have := Nat.pow_le_pow_left hR2 6; omega
    have hp5 : 1 ≤ p ^ 5 := Nat.pow_pos hp1
    have hstep1 : R * (50 * p ^ 5 * (n + 1) * R ^ 6 + 1) + 3 ≤ 60 * p ^ 5 * (n + 1) * R ^ 7 := by
      have hpow : R * R ^ 6 = R ^ 7 := by ring
      have hR7 : R + 3 ≤ 10 * p ^ 5 * (n + 1) * R ^ 7 := by
        have : R + 3 ≤ 10 * R ^ 7 := by nlinarith
        have hmul : 1 ≤ p ^ 5 * (n + 1) := by nlinarith
        nlinarith
      calc R * (50 * p ^ 5 * (n + 1) * R ^ 6 + 1) + 3
          = 50 * p ^ 5 * (n + 1) * (R * R ^ 6) + (R + 3) := by ring
        _ = 50 * p ^ 5 * (n + 1) * R ^ 7 + (R + 3) := by rw [hpow]
        _ ≤ 50 * p ^ 5 * (n + 1) * R ^ 7 + 10 * p ^ 5 * (n + 1) * R ^ 7 := Nat.add_le_add_left hR7 _
        _ = 60 * p ^ 5 * (n + 1) * R ^ 7 := by ring
    exact le_trans (Nat.add_le_add_right (le_trans hsum (Nat.mul_le_mul_right _ hlen)) 3) hstep1
  · rw [hand.2 x, ← hcomp.2.2.2 x, sp_accepts_iff_rank_eq]
    have hle_rk : (activeColMat S' x).rank ≤ (augmentedColMat S' x).rank := by
      unfold Matrix.rank
      refine Submodule.finrank_mono ?_
      rintro v ⟨c, rfl⟩
      refine ⟨fun j => if h : j.val < S'.rows then c ⟨j.val, h⟩ else 0, ?_⟩
      funext k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
      simp [augmentedColMat]
    have haug_le : (augmentedColMat S' x).rank ≤ S'.cols := by
      unfold Matrix.rank
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (augmentedColMat S' x).mulVecLin)
    simp only [Bs, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro hall
      apply le_antisymm hle_rk
      by_cases h0 : (augmentedColMat S' x).rank = 0
      · omega
      · let j : Fin S'.cols := ⟨(augmentedColMat S' x).rank - 1, by omega⟩
        have hj := (hstep_spec j).2 x |>.mp (hall j (List.mem_finRange j))
        have heq : j.val + 1 = (augmentedColMat S' x).rank := by dsimp [j]; omega
        rw [heq] at hj; exact hj le_rfl
    · intro heq j _
      rw [(hstep_spec j).2 x]
      intro hge; rw [heq]; exact hge

/-- Non-uniform polynomial-size `SpanProgram (ZMod p)` class (`SP_{𝔽_p}(poly)`). -/
def InSPPoly (p : Nat) [Fact p.Prime] (F : (n : Nat) → Assignment n → Bool) : Prop :=
  ∃ C d : Nat, ∀ n : Nat, ∃ S : SpanProgram (ZMod p) n,
    S.size ≤ C * (n + 1) ^ d ∧ ∀ x : Assignment n, spAccepts S x ↔ F n x = true

/-- Non-uniform polynomial-size `ModPBP (ZMod p)` class (`Mod_p L / poly`). -/
def InModPLPoly (p : Nat) [Fact p.Prime] (F : (n : Nat) → Assignment n → Bool) : Prop :=
  ∃ C d : Nat, ∀ n : Nat, ∃ B : ModPBP (ZMod p) n,
    B.size ≤ C * (n + 1) ^ d ∧ ∀ x : Assignment n, B.Accepts x ↔ F n x = true

/-- **Karchmer–Wigderson (1993) Main Equivalence (`sp_poly_iff_modPL_poly`):**
For every prime `p` and every Boolean function family `F`, `F ∈ SP_{𝔽_p}(poly)` if and only if
`F ∈ Mod_p L / poly`. -/
theorem sp_poly_iff_modPL_poly (p : Nat) [Fact p.Prime]
    (F : (n : Nat) → Assignment n → Bool) :
    InSPPoly p F ↔ InModPLPoly p F := by
  constructor
  · rintro ⟨C, d, hSP⟩
    refine ⟨60 * p ^ 5 * (C + 2) ^ 7, 7 * d + 1, fun n => ?_⟩
    obtain ⟨S, hSsz, hSacc⟩ := hSP n
    obtain ⟨B, hBsz, hBacc⟩ := spToModPBP_spec S
    refine ⟨B, ?_, fun x => (hBacc x).trans (hSacc x)⟩
    have h1 : S.rows + 2 ≤ (C + 2) * (n + 1) ^ d := by
      have hge1 : 1 ≤ (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos n)
      have hS' : S.rows ≤ C * (n + 1) ^ d := hSsz
      nlinarith
    have h7 : (S.rows + 2) ^ 7 ≤ (C + 2) ^ 7 * (n + 1) ^ (7 * d) := by
      calc (S.rows + 2) ^ 7 ≤ ((C + 2) * (n + 1) ^ d) ^ 7 := Nat.pow_le_pow_left h1 7
        _ = (C + 2) ^ 7 * ((n + 1) ^ d) ^ 7 := mul_pow _ _ 7
        _ = (C + 2) ^ 7 * (n + 1) ^ (7 * d) := by rw [← pow_mul, mul_comm d 7]
    calc B.size ≤ 60 * p ^ 5 * (n + 1) * (S.rows + 2) ^ 7 := hBsz
      _ ≤ 60 * p ^ 5 * (n + 1) * ((C + 2) ^ 7 * (n + 1) ^ (7 * d)) := Nat.mul_le_mul_left _ h7
      _ = 60 * p ^ 5 * (C + 2) ^ 7 * ((n + 1) * (n + 1) ^ (7 * d)) := by ring
      _ = 60 * p ^ 5 * (C + 2) ^ 7 * (n + 1) ^ (7 * d + 1) := by rw [← pow_succ']
  · rintro ⟨C, d, hBP⟩
    refine ⟨2 * C, d, fun n => ?_⟩
    obtain ⟨B, hBsz, hBacc⟩ := hBP n
    have hsp := modPBPToSP_spec B
    refine ⟨modPBPToSP B, ?_, fun x => (hsp.2 x).trans (hBacc x)⟩
    have he : B.edges.length ≤ B.size := by dsimp [ModPBP.size]; omega
    calc (modPBPToSP B).size ≤ 2 * B.edges.length := hsp.1
      _ ≤ 2 * B.size := Nat.mul_le_mul_left 2 he
      _ ≤ 2 * (C * (n + 1) ^ d) := Nat.mul_le_mul_left 2 hBsz
      _ = 2 * C * (n + 1) ^ d := by ring

/-! ## Section 3: Symmetric Branching Programs & `SL / poly ⊆ SP_{𝔽_p}(poly) = Mod_p L / poly` -/

/-- An undirected literal-labeled edge in a symmetric branching program (`SL / poly`). -/
structure SymEdge (verts n : Nat) where
  -- First endpoint.
  u : Fin verts
  -- Second endpoint.
  v : Fin verts
  -- Optional literal guard (`none` means unconditionally active).
  label : Option (Lit n)

/-- **Symmetric Branching Program (`SymmetricBP n`):**
Undirected literal-labeled multigraph on `verts ≥ 2` vertices (`source = 0`, `sink = verts - 1`). -/
structure SymmetricBP (n : Nat) where
  -- Number of vertices.
  verts : Nat
  -- Distinct source and sink vertices.
  hverts : 2 ≤ verts
  -- Undirected edges.
  edges : List (SymEdge verts n)

/-- Combinatorial size `verts + edges.length` of a `SymmetricBP`. -/
def SymmetricBP.size {n : Nat} (B : SymmetricBP n) : Nat :=
  B.verts + B.edges.length

/-- Single undirected adjacency step in the active subgraph of `B` on input `x`. -/
def SymmetricBP.Step {n : Nat} (B : SymmetricBP n) (x : Assignment n)
    (a b : Fin B.verts) : Prop :=
  ∃ e ∈ B.edges,
    (match e.label with | none => true | some l => l.eval x) = true ∧
    ((e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a))

/-- Acceptance predicate of a `SymmetricBP`: undirected reachability from `0` to `verts - 1`. -/
def SymmetricBP.Accepts {n : Nat} (B : SymmetricBP n) (x : Assignment n) : Prop :=
  Relation.ReflTransGen (B.Step x) ⟨0, by have := B.hverts; omega⟩
    ⟨B.verts - 1, by have := B.hverts; omega⟩

/-- Non-uniform polynomial-size symmetric branching program class (`SL / poly`). -/
def InSLPoly (F : (n : Nat) → Assignment n → Bool) : Prop :=
  ∃ C d : Nat, ∀ n : Nat, ∃ B : SymmetricBP n,
    B.size ≤ C * (n + 1) ^ d ∧ ∀ x : Assignment n, B.Accepts x ↔ F n x = true

private def symEdgeVec {F : Type} [CommRing F] {verts : Nat} (u v : Fin verts) : Fin verts → F :=
  fun k => (if k = v then 1 else 0) - (if k = u then 1 else 0)

private theorem vecDot_symEdgeVec {F : Type} [CommRing F] {verts : Nat}
    (u v : Fin verts) (w : Fin verts → F) :
    vecDot (symEdgeVec u v) w = w v - w u := by
  unfold vecDot symEdgeVec
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin verts, (if k = v then (1 : F) else 0) * w k) = w v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro k _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ v) hm
  have h2 : (∑ k : Fin verts, (if k = u then (1 : F) else 0) * w k) = w u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro k _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ u) hm
  rw [h1, h2]

/-- **Karchmer–Wigderson (1993) Theorem 5 (`symBPToSP`):**
Compiles any undirected `SymmetricBP n` into a `SpanProgram F n` over ANY field `F` of size
`≤ B.edges.length` using signed edge-incidence vectors `e_v - e_u` and target `e_sink - e_source`. -/
noncomputable def symBPToSP (F : Type) [Field F] {n : Nat} (B : SymmetricBP n) :
    SpanProgram F n :=
  let labs : List (SymEdge B.verts n × Lit n) :=
    B.edges.filterMap fun e => match e.label with | none => none | some l => some (e, l)
  let unconds : List (SymEdge B.verts n) := B.edges.filter fun e => e.label.isNone
  let src : Fin B.verts := ⟨0, by have := B.hverts; omega⟩
  let sink : Fin B.verts := ⟨B.verts - 1, by have := B.hverts; omega⟩
  let base : SpanProgram F n :=
    { rows := labs.length
      cols := B.verts
      label := fun i => (labs.get i).2
      mat := fun i => symEdgeVec (labs.get i).1.u (labs.get i).1.v
      target := symEdgeVec src sink }
  let alwaysRows : Fin unconds.length → (Fin B.verts → F) :=
    fun j => symEdgeVec (unconds.get j).u (unconds.get j).v
  spQuotientAlwaysActive base alwaysRows

/-- Exact specification of `symBPToSP`: preserves acceptance over EVERY field `F` with row count
`≤ B.edges.length`. -/
theorem symBPToSP_spec (F : Type) [Field F] {n : Nat} (B : SymmetricBP n) :
    (symBPToSP F B).size ≤ B.edges.length ∧
    ∀ x : Assignment n, spAccepts (symBPToSP F B) x ↔ B.Accepts x := by
  classical
  let labs : List (SymEdge B.verts n × Lit n) :=
    B.edges.filterMap fun e => match e.label with | none => none | some l => some (e, l)
  let unconds : List (SymEdge B.verts n) := B.edges.filter fun e => e.label.isNone
  let src : Fin B.verts := ⟨0, by have := B.hverts; omega⟩
  let sink : Fin B.verts := ⟨B.verts - 1, by have := B.hverts; omega⟩
  let base : SpanProgram F n :=
    { rows := labs.length, cols := B.verts, label := fun i => (labs.get i).2,
      mat := fun i => symEdgeVec (labs.get i).1.u (labs.get i).1.v,
      target := symEdgeVec src sink }
  let alwaysRows : Fin unconds.length → (Fin B.verts → F) :=
    fun j => symEdgeVec (unconds.get j).u (unconds.get j).v
  have hq := spQuotientAlwaysActive_spec base alwaysRows
  refine ⟨?_, fun x => ?_⟩
  · change (spQuotientAlwaysActive base alwaysRows).size ≤ B.edges.length
    rw [hq.1]; exact List.length_filterMap_le _ _
  · change spAccepts (spQuotientAlwaysActive base alwaysRows) x ↔ B.Accepts x
    rw [hq.2.2 x]
    constructor
    · rintro ⟨c, a, hsupp, hspan⟩
      by_contra hnotreach
      let w : Fin B.verts → F := fun v =>
        if Relation.ReflTransGen (B.Step x) src v then 0 else 1
      have hnr : ¬ Relation.ReflTransGen (B.Step x) src sink := hnotreach
      have hdot_tgt : vecDot base.target w = 1 := by
        dsimp only [base]; rw [vecDot_symEdgeVec]
        simp only [w, hnr, Relation.ReflTransGen.refl, ↓reduceIte, sub_zero]
      have hdot_step : ∀ u v : Fin B.verts, B.Step x u v → vecDot (symEdgeVec u v) w = 0 := by
        intro u v hst
        rw [vecDot_symEdgeVec]
        have hsym : B.Step x v u := by
          rcases hst with ⟨e, he, hact, hpair⟩
          exact ⟨e, he, hact, hpair.symm⟩
        have hiff : Relation.ReflTransGen (B.Step x) src u ↔ Relation.ReflTransGen (B.Step x) src v :=
          ⟨fun h => Relation.ReflTransGen.tail h hst, fun h => Relation.ReflTransGen.tail h hsym⟩
        dsimp only [w]
        by_cases hu : Relation.ReflTransGen (B.Step x) src u
        · simp only [hu, hiff.mp hu, ↓reduceIte, sub_self]
        · simp only [hu, mt hiff.mpr hu, ↓reduceIte, sub_self]
      have h1 : vecDot base.target w =
          (∑ i : Fin labs.length, c i * vecDot (base.mat i) w) +
          (∑ j : Fin unconds.length, a j * vecDot (alwaysRows j) w) := by
        unfold vecDot
        have hrew : (∑ k : Fin B.verts, base.target k * w k) =
            ∑ k : Fin B.verts,
              ((∑ i : Fin labs.length, c i * base.mat i k) +
                (∑ j : Fin unconds.length, a j * alwaysRows j k)) * w k :=
          Finset.sum_congr rfl fun k _ => by rw [hspan k]
        rw [hrew]
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      have hz1 : (∑ i : Fin labs.length, c i * vecDot (base.mat i) w) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        cases hl : (base.label i).eval x with
        | false => rw [hsupp i hl, zero_mul]
        | true =>
            have hm : labs.get i ∈ labs := List.get_mem labs i
            obtain ⟨e, he, hopt⟩ := List.mem_filterMap.mp hm
            cases hlab : e.label with
            | none => simp [hlab] at hopt
            | some l =>
                simp only [hlab, Option.some.injEq] at hopt
                have hget_eq : labs.get i = (e, l) := hopt.symm
                have hst : B.Step x (labs.get i).1.u (labs.get i).1.v := by
                  refine ⟨e, he, ?_, Or.inl ⟨by rw [hget_eq], by rw [hget_eq]⟩⟩
                  rw [hlab]; dsimp only [base] at hl; rw [hget_eq] at hl; exact hl
                dsimp only [base]; rw [hdot_step _ _ hst, mul_zero]
      have hz2 : (∑ j : Fin unconds.length, a j * vecDot (alwaysRows j) w) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hm := List.mem_filter.mp (List.get_mem unconds j)
        have hst : B.Step x (unconds.get j).u (unconds.get j).v :=
          ⟨unconds.get j, hm.1, by rw [Option.isNone_iff_eq_none.mp hm.2], Or.inl ⟨rfl, rfl⟩⟩
        dsimp only [alwaysRows]; rw [hdot_step _ _ hst, mul_zero]
      rw [hdot_tgt, hz1, hz2, add_zero] at h1
      exact one_ne_zero h1
    · intro hreach
      -- Induct on the path `Relation.ReflTransGen (B.Step x) src v` to express `e_v - e_src`.
      have hpath : ∀ v : Fin B.verts, Relation.ReflTransGen (B.Step x) src v →
          ∃ (c : Fin labs.length → F) (a : Fin unconds.length → F),
            (∀ i : Fin labs.length, (base.label i).eval x = false → c i = 0) ∧
            ∀ k : Fin B.verts,
              (∑ i : Fin labs.length, c i * base.mat i k) +
              (∑ j : Fin unconds.length, a j * alwaysRows j k) = symEdgeVec src v k := by
        intro v hv
        induction hv with
        | refl =>
            refine ⟨0, 0, fun _ _ => rfl, fun k => by simp [symEdgeVec]⟩
        | @tail b d _ hstep ih =>
            obtain ⟨c₁, a₁, hsupp₁, hspan₁⟩ := ih
            rcases hstep with ⟨e, he, hact, hpair⟩
            -- Express `symEdgeVec b d` as `± symEdgeVec e.u e.v`.
            let sgn : F := if e.u = b ∧ e.v = d then 1 else -1
            have hsgn_vec : ∀ k, sgn * symEdgeVec e.u e.v k = symEdgeVec b d k := by
              intro k
              by_cases h1 : e.u = b ∧ e.v = d
              · rcases h1 with ⟨rfl, rfl⟩; simp [sgn]
              · have h2 : e.u = d ∧ e.v = b := hpair.resolve_left h1
                rcases h2 with ⟨rfl, rfl⟩; simp only [sgn, h1, ↓reduceIte, symEdgeVec]; ring
            cases hlab : e.label with
            | none =>
                have hm : e ∈ unconds := List.mem_filter.mpr ⟨he, by simp [hlab]⟩
                obtain ⟨j0, hj0, hget⟩ := List.mem_iff_getElem.mp hm
                let j₀ : Fin unconds.length := ⟨j0, hj0⟩
                refine ⟨c₁, fun j => a₁ j + if j = j₀ then sgn else 0, hsupp₁, fun k => ?_⟩
                simp_rw [add_mul, Finset.sum_add_distrib]
                have hsingle : (∑ j : Fin unconds.length, (if j = j₀ then sgn else 0) * alwaysRows j k) =
                    symEdgeVec b d k := by
                  rw [Finset.sum_eq_single j₀]
                  · simp only [↓reduceIte, alwaysRows]
                    have hge : unconds.get j₀ = e := hget
                    rw [hge]; exact hsgn_vec k
                  · intro j _ hne; simp [hne]
                  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
                rw [hsingle, ← add_assoc, hspan₁ k]
                dsimp only [symEdgeVec]; ring
            | some l =>
                rw [hlab] at hact
                have hm : (e, l) ∈ labs := List.mem_filterMap.mpr ⟨e, he, by simp [hlab]⟩
                obtain ⟨i0, hi0, hget⟩ := List.mem_iff_getElem.mp hm
                let i₀ : Fin labs.length := ⟨i0, hi0⟩
                refine ⟨fun i => c₁ i + if i = i₀ then sgn else 0, a₁, ?_, fun k => ?_⟩
                · intro i hf
                  dsimp only
                  rw [hsupp₁ i hf, zero_add]
                  split_ifs with hi
                  · subst hi; exfalso
                    dsimp [base] at hf; rw [hget] at hf; dsimp only at hf hact
                    rw [hact] at hf; cases hf
                  · rfl
                · simp_rw [add_mul, Finset.sum_add_distrib]
                  have hsingle : (∑ i : Fin labs.length, (if i = i₀ then sgn else 0) * base.mat i k) =
                      symEdgeVec b d k := by
                    rw [Finset.sum_eq_single i₀]
                    · simp only [↓reduceIte, base]
                      have hge : labs.get i₀ = (e, l) := hget
                      rw [hge]; exact hsgn_vec k
                    · intro i _ hne; simp [hne]
                    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
                  rw [hsingle]
                  have hsum := hspan₁ k
                  dsimp only [symEdgeVec] at hsum ⊢
                  linear_combination hsum
      exact hpath sink hreach

/-- **Karchmer–Wigderson (1993) Corollary (`sl_poly_subset_modPL_poly`):**
For every prime `p`, `SL / poly ⊆ SP_{𝔽_p}(poly) = Mod_p L / poly`. -/
theorem sl_poly_subset_modPL_poly (p : Nat) [Fact p.Prime]
    (F : (n : Nat) → Assignment n → Bool) (hSL : InSLPoly F) :
    InSPPoly p F ∧ InModPLPoly p F := by
  have hSP : InSPPoly p F := by
    obtain ⟨C, d, hB⟩ := hSL
    refine ⟨C, d, fun n => ?_⟩
    obtain ⟨B, hBsz, hBacc⟩ := hB n
    have hsp := symBPToSP_spec (ZMod p) B
    refine ⟨symBPToSP (ZMod p) B, ?_, fun x => (hsp.2 x).trans (hBacc x)⟩
    have he : B.edges.length ≤ B.size := by dsimp [SymmetricBP.size]; omega
    exact le_trans hsp.1 (le_trans he hBsz)
  exact ⟨hSP, (sp_poly_iff_modPL_poly p F).mp hSP⟩

/-- **Karchmer–Wigderson (1993) Parity Corollary (`sl_poly_subset_parityL_poly`):**
`SL / poly ⊆ SP_{𝔽₂}(poly) = ⊕L / poly`. -/
theorem sl_poly_subset_parityL_poly (F : (n : Nat) → Assignment n → Bool) (hSL : InSLPoly F) :
    InSPPoly 2 F ∧ InModPLPoly 2 F :=
  sl_poly_subset_modPL_poly 2 F hSL

end PNP.KarchmerWigderson93SpanModPLCore
