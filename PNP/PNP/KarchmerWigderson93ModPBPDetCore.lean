/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PudlakSgallSpanProgramCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Self-Contained Modular Branching Programs & Mahajan–Vinay Determinant DAG

This core module provides the self-contained modular branching program (`ModPBP`) model and the
Mahajan–Vinay (1997) clow-sequence determinant construction used by
`PNP.KarchmerWigderson93SpanModPLCore`:

1. **Self-Contained Modular Branching Programs (`ModPBP F n`, Section 1):**
   - Defines weighted acyclic branching programs `ModPBP F n` over any commutative ring `F` with
     `source = 0`, `sink = verts - 1` (`2 ≤ verts`), literal-labeled or unconditional directed
     edges (`src < dst < verts`), and backward-recursive path-count evaluation `ModPBP.evalVal`.
   - Proves exact equivalence between `ModPBP.pathCount`, the unique solution of
     `(1 - A_x) y = e_sink`, and the nilpotent power series `∑_{k < verts} (A_x) ^ k`.
   - Establishes algebraic and Boolean closure (`addModPBP`, `mulModPBP`, `scaleModPBP`,
     `powModPBP`, `notModPBP`, `orModPBP`, `andListModPBP`, `orListModPBP`) over `ZMod p` for
     every prime `p`.

2. **Mahajan–Vinay (1997) Clow-Sequence Determinant `ModPBP` (Section 2):**
   - Constructs a polynomial-size `ModPBP` computing `Matrix.det` for any `k × k` affine-literal
     matrix (`detModPBP_spec`, size `≤ 3 * k ^ 4 * (m + 1) + 4`) via the Mahajan–Vinay (1997)
     clow-sequence DAG, proved exact over every commutative ring `R` via the Samuelson–Berkowitz
     block-determinant recurrence in `PowerSeries R`.

## Prior Art & References

- Mauricio Karchmer and Avi Wigderson (1993), *"On span programs"*, Proc. 8th Annual Structure in
  Complexity Theory Conference, pp. 102–111, `doi:10.1109/SCT.1993.336536`.
- Meena Mahajan and V. Vinay (1997), *"Determinant: combinatorics, algorithms, and complexity"*,
  Chicago Journal of Theoretical Computer Science 1997, Article 5.
- Pavel Pudlák and Jiří Sgall (1997), *"Algebraic models of computation and interpolation for
  algebraic proof systems"*, DIMACS Series **39**:279–295, `doi:10.1090/dimacs/039/15`.
-/

namespace PNP.KarchmerWigderson93ModPBPDetCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.PudlakSgallSpanProgramCore

/-! ## Section 1: Self-Contained Modular Branching Programs (`ModPBP`) -/

/-- A directed weighted edge in a modular branching program over ring `F` on `n` Boolean inputs. -/
structure ModPEdge (F : Type) (n : Nat) where
  -- Source vertex index.
  src : Nat
  -- Target vertex index.
  dst : Nat
  -- Optional literal guard (`none` means unconditionally active).
  label : Option (Lit n)
  -- Ring weight contributed by traversing this edge.
  weight : F

/-- Evaluate the active ring weight of a `ModPEdge` on Boolean input `x`. -/
def ModPEdge.evalWeight {F : Type} [CommRing F] {n : Nat}
    (e : ModPEdge F n) (x : Assignment n) : F :=
  match e.label with
  | none => e.weight
  | some l => if l.eval x then e.weight else 0

/-- **Modular Branching Program (`ModPBP F n`):**
A topologically ordered weighted DAG on `verts ≥ 2` vertices (`source = 0`, `sink = verts - 1`)
where every directed edge satisfies `e.src < e.dst < verts`. -/
structure ModPBP (F : Type) [CommRing F] (n : Nat) where
  -- Number of vertices (`source = 0`, `sink = verts - 1`).
  verts : Nat
  -- Distinct source and sink vertices.
  hverts : 2 ≤ verts
  -- Directed literal-labeled weighted edges.
  edges : List (ModPEdge F n)
  -- Topological acyclicity invariant (`src < dst < verts`).
  hacyclic : ∀ e ∈ edges, e.src < e.dst ∧ e.dst < verts

/-- Total combinatorial size `verts + edges.length` of a `ModPBP`. -/
def ModPBP.size {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n) : Nat :=
  B.verts + B.edges.length

/-- Weighted adjacency matrix `A(x) : Matrix (Fin B.verts) (Fin B.verts) F` of `B` on input `x`. -/
def ModPBP.adjMat {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) : Matrix (Fin B.verts) (Fin B.verts) F :=
  fun u v =>
    (B.edges.map fun e =>
      if e.src == u.val && e.dst == v.val then e.evalWeight x else 0).sum

/-- Fuel-bounded backward path-count recursion on `ModPBP`. -/
def ModPBP.pathCountAux {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) : Nat → Nat → F
  | 0, u => if u == B.verts - 1 then 1 else 0
  | k + 1, u =>
      if u == B.verts - 1 then 1
      else
        (B.edges.map fun e =>
          if e.src == u then e.evalWeight x * B.pathCountAux x k e.dst else 0).sum

/-- Exact weighted path count from vertex `u` to `sink = B.verts - 1` on input `x`. -/
def ModPBP.pathCount {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) (u : Nat) : F :=
  B.pathCountAux x B.verts u

/-- Output ring value of `B` on input `x` (weighted sum over all `0 → sink` paths). -/
def ModPBP.evalVal {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) : F :=
  B.pathCount x 0

/-- Acceptance predicate of a `ModPBP`: accepts iff the `0 → sink` path weight is nonzero in `F`. -/
def ModPBP.Accepts {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) : Prop :=
  B.evalVal x ≠ 0

/-- Computable Boolean evaluation of a `ModPBP` over any ring with decidable equality. -/
def ModPBP.evalBool {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) : Bool :=
  decide (B.evalVal x ≠ 0)

/-- `ModPBP.evalBool B x = true ↔ B.Accepts x`. -/
theorem ModPBP.evalBool_eq_true_iff {F : Type} [CommRing F] [DecidableEq F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) :
    B.evalBool x = true ↔ B.Accepts x := by
  simp [ModPBP.evalBool, ModPBP.Accepts]

private theorem list_sum_map_congr {F : Type} [CommRing F] {α : Type}
    (l : List α) (f g : α → F) (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem list_sum_map_zero {F : Type} [CommRing F] {α : Type}
    (l : List α) : (l.map (fun _ => (0 : F))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp

private theorem list_sum_map_mul_left {F : Type} [CommRing F] {α : Type}
    (c : F) (l : List α) (f : α → F) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_sum_map_mul_right {F : Type} [CommRing F] {α : Type}
    (c : F) (l : List α) (f : α → F) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem list_sum_map_fin_swap {F : Type} [CommRing F] {α : Type} {m : Nat}
    (l : List α) (f : α → Fin m → F) :
    ∑ v : Fin m, (l.map fun a => f a v).sum = (l.map fun a => ∑ v : Fin m, f a v).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem pathCountAux_eq_of_ge {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) :
    ∀ k₁ k₂ u, B.verts - 1 ≤ u + k₁ → B.verts - 1 ≤ u + k₂ →
      B.pathCountAux x k₁ u = B.pathCountAux x k₂ u := by
  intro k₁
  induction k₁ with
  | zero =>
      intro k₂ u h1 h2
      by_cases hu : u = B.verts - 1
      · subst hu; cases k₂ <;> simp [ModPBP.pathCountAux]
      · cases k₂ with
        | zero => rfl
        | succ k₂' =>
            have hne : (u == B.verts - 1) = false := beq_false_of_ne hu
            simp only [ModPBP.pathCountAux, hne, Bool.false_eq_true, ↓reduceIte]
            symm
            rw [← list_sum_map_zero B.edges]
            refine list_sum_map_congr B.edges _ _ fun e he => ?_
            have hac := B.hacyclic e he
            simp [beq_false_of_ne (by omega : e.src ≠ u)]
  | succ k₁' ih =>
      intro k₂ u h1 h2
      cases k₂ with
      | zero =>
          by_cases hu : u = B.verts - 1
          · subst hu; simp [ModPBP.pathCountAux]
          · have hne : (u == B.verts - 1) = false := beq_false_of_ne hu
            simp only [ModPBP.pathCountAux, hne, Bool.false_eq_true, ↓reduceIte]
            rw [← list_sum_map_zero B.edges]
            refine list_sum_map_congr B.edges _ _ fun e he => ?_
            have hac := B.hacyclic e he
            simp [beq_false_of_ne (by omega : e.src ≠ u)]
      | succ k₂' =>
          by_cases hu : u = B.verts - 1
          · subst hu; simp [ModPBP.pathCountAux]
          · have hne : (u == B.verts - 1) = false := beq_false_of_ne hu
            simp only [ModPBP.pathCountAux, hne, Bool.false_eq_true, ↓reduceIte]
            refine list_sum_map_congr B.edges _ _ fun e he => ?_
            by_cases hsrc : e.src = u
            · have hac := B.hacyclic e he
              simp only [beq_iff_eq.mpr hsrc, ↓reduceIte]
              rw [ih k₂' e.dst (by omega) (by omega)]
            · simp [beq_false_of_ne hsrc]

/-- At the sink vertex `B.verts - 1`, `ModPBP.pathCount` equals `1`. -/
@[simp] theorem ModPBP.pathCount_sink {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) :
    B.pathCount x (B.verts - 1) = 1 := by
  have hv : 0 < B.verts := by have := B.hverts; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B.verts ≠ 0)
  simp [ModPBP.pathCount, hm, ModPBP.pathCountAux]

/-- Exact DAG recurrence for `ModPBP.pathCount` at any non-sink vertex `u ≠ B.verts - 1`. -/
theorem ModPBP.pathCount_ne_sink {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) {u : Nat} (hu : u ≠ B.verts - 1) :
    B.pathCount x u =
      (B.edges.map fun e =>
        if e.src == u then e.evalWeight x * B.pathCount x e.dst else 0).sum := by
  dsimp only [ModPBP.pathCount]
  rw [pathCountAux_eq_of_ge B x B.verts (B.verts + 1) u (by omega) (by omega)]
  simp only [ModPBP.pathCountAux, beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte]

/-- Exact matrix-vector form of the `ModPBP.pathCount` recurrence at any non-sink vertex `u`. -/
theorem ModPBP.pathCount_eq_adjMat_sum {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) (u : Fin B.verts) (hu : u.val ≠ B.verts - 1) :
    B.pathCount x u.val =
      ∑ v : Fin B.verts, B.adjMat x u v * B.pathCount x v.val := by
  rw [B.pathCount_ne_sink x hu]
  dsimp only [ModPBP.adjMat]
  have h1 : ∀ v : Fin B.verts,
      (B.edges.map fun e =>
        if e.src == u.val && e.dst == v.val then e.evalWeight x else 0).sum *
        B.pathCount x v.val =
      (B.edges.map fun e =>
        (if e.src == u.val && e.dst == v.val then e.evalWeight x else 0) *
          B.pathCount x v.val).sum := fun v =>
    (list_sum_map_mul_right (B.pathCount x v.val) B.edges _).symm
  simp_rw [h1]
  rw [list_sum_map_fin_swap B.edges]
  refine list_sum_map_congr B.edges _ _ fun e he => ?_
  have hac := B.hacyclic e he
  let d : Fin B.verts := ⟨e.dst, hac.2⟩
  rw [Finset.sum_eq_single d]
  · simp [d]
  · intro v _ hvne
    simp [beq_false_of_ne (fun h => hvne (Fin.ext h.symm) : e.dst ≠ v.val)]
  · intro h; exact absurd (Finset.mem_univ d) h

/-- The adjacency matrix of a `ModPBP` is strictly upper triangular (`v.val ≤ u.val → A u v = 0`). -/
theorem ModPBP.adjMat_eq_zero_of_ge {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) {u v : Fin B.verts} (h : v.val ≤ u.val) :
    B.adjMat x u v = 0 := by
  dsimp only [ModPBP.adjMat]
  rw [← list_sum_map_zero B.edges]
  refine list_sum_map_congr B.edges _ _ fun e he => ?_
  have hac := B.hacyclic e he
  by_cases hs : e.src = u.val
  · simp [beq_false_of_ne (by omega : e.dst ≠ v.val)]
  · simp [beq_false_of_ne hs]

/-- **Linear-System Characterization of `ModPBP.pathCount`:**
`y u = B.pathCount x u.val` is the unique solution to
`y u - ∑ v, B.adjMat x u v * y v = if u.val = B.verts - 1 then 1 else 0`. -/
theorem ModPBP.pathCount_unique_linear_system {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) (y : Fin B.verts → F) :
    (∀ u : Fin B.verts,
      y u - ∑ v : Fin B.verts, B.adjMat x u v * y v =
        if u.val = B.verts - 1 then 1 else 0) ↔
    (∀ u : Fin B.verts, y u = B.pathCount x u.val) := by
  constructor
  · intro hsys
    have hind : ∀ d (u : Fin B.verts), B.verts - 1 - u.val ≤ d →
        y u = B.pathCount x u.val := by
      intro d
      induction d with
      | zero =>
          intro u hu
          have husink : u.val = B.verts - 1 := by omega
          have hzero : ∑ v : Fin B.verts, B.adjMat x u v * y v = 0 :=
            Finset.sum_eq_zero fun v _ => by rw [B.adjMat_eq_zero_of_ge x (by omega), zero_mul]
          have hs := hsys u
          simp only [hzero, sub_zero, husink, ↓reduceIte] at hs
          rw [hs, husink, B.pathCount_sink]
      | succ d ih =>
          intro u hu
          by_cases husink : u.val = B.verts - 1
          · exact ih u (by omega)
          · have hs := hsys u
            simp only [husink, ↓reduceIte] at hs
            rw [sub_eq_zero.mp hs, B.pathCount_eq_adjMat_sum x u husink]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases huv : u.val < v.val
            · rw [ih v (by omega)]
            · rw [B.adjMat_eq_zero_of_ge x (by omega), zero_mul, zero_mul]
    intro u; exact hind (B.verts - 1) u (by omega)
  · intro hy u
    by_cases husink : u.val = B.verts - 1
    · have hzero : ∑ v : Fin B.verts, B.adjMat x u v * y v = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [B.adjMat_eq_zero_of_ge x (by omega), zero_mul]
      simp only [hzero, sub_zero, husink, ↓reduceIte, hy u, B.pathCount_sink]
    · simp only [husink, ↓reduceIte, hy u, B.pathCount_eq_adjMat_sum x u husink]
      have hsum : (∑ v : Fin B.verts, B.adjMat x u v * y v) =
          ∑ v : Fin B.verts, B.adjMat x u v * B.pathCount x v.val :=
        Finset.sum_congr rfl fun v _ => by rw [hy v]
      rw [hsum, sub_self]

private theorem adjMat_pow_eq_zero_of_le {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) :
    ∀ k (u v : Fin B.verts), v.val < u.val + k → ((B.adjMat x) ^ k) u v = 0 := by
  intro k
  induction k with
  | zero =>
      intro u v h
      simp [Matrix.one_apply_ne (fun heq => by subst heq; omega : u ≠ v)]
  | succ k ih =>
      intro u v h
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases huw : u.val < w.val
      · rw [ih w v (by omega), mul_zero]
      · rw [B.adjMat_eq_zero_of_ge x (by omega), zero_mul]

/-- The adjacency matrix of a `ModPBP` is nilpotent: `(B.adjMat x) ^ B.verts = 0`. -/
theorem ModPBP.adjMat_pow_verts_eq_zero {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) :
    (B.adjMat x) ^ B.verts = 0 := by
  ext u v; exact adjMat_pow_eq_zero_of_le B x B.verts u v (by omega)

/-- **Matrix Power-Series Identity:**
`B.pathCount x u.val` equals the `(u, sink)` entry of `∑_{k < B.verts} (B.adjMat x) ^ k`. -/
theorem ModPBP.pathCount_eq_pow_sum {F : Type} [CommRing F] {n : Nat}
    (B : ModPBP F n) (x : Assignment n) (u : Fin B.verts) :
    B.pathCount x u.val =
      (∑ k ∈ Finset.range B.verts, (B.adjMat x) ^ k) u
        ⟨B.verts - 1, by have := B.hverts; omega⟩ := by
  let sink : Fin B.verts := ⟨B.verts - 1, by have := B.hverts; omega⟩
  let S : Matrix (Fin B.verts) (Fin B.verts) F := ∑ k ∈ Finset.range B.verts, (B.adjMat x) ^ k
  have h1 : (1 - B.adjMat x) * S = 1 := by
    have hmul : B.adjMat x * S = ∑ k ∈ Finset.range B.verts, (B.adjMat x) ^ (k + 1) := by
      dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    have hsub : S - B.adjMat x * S = 1 - (B.adjMat x) ^ B.verts := by
      rw [hmul]; dsimp only [S]
      have ht := Finset.sum_range_sub' (fun k => (B.adjMat x) ^ k) B.verts
      rw [pow_zero] at ht
      rw [← Finset.sum_sub_distrib, ht]
    rw [sub_mul, one_mul, hsub, B.adjMat_pow_verts_eq_zero x, sub_zero]
  have hsys : ∀ w : Fin B.verts,
      S w sink - ∑ v : Fin B.verts, B.adjMat x w v * S v sink =
        if w.val = B.verts - 1 then 1 else 0 := by
    intro w
    have hentry := congrArg (fun M : Matrix (Fin B.verts) (Fin B.verts) F => M w sink) h1
    rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply] at hentry
    rw [hentry]
    by_cases hw : w.val = B.verts - 1
    · have hws : w = sink := Fin.ext hw
      simp only [hw, ↓reduceIte]
      rw [hws]
      exact Matrix.one_apply_eq (α := F) sink
    · have hws : w ≠ sink := fun h => hw (congrArg Fin.val h)
      simp [Matrix.one_apply_ne hws, hw]
  exact ((B.pathCount_unique_linear_system x (fun w => S w sink)).mp hsys u).symm

/-! ### Algebraic & Boolean Closure of `ModPBP` -/

/-- Constant `ModPBP` on `n` inputs outputting `c : F`. -/
def constModPBP {F : Type} [CommRing F] (c : F) (n : Nat) : ModPBP F n where
  verts := 2
  hverts := le_rfl
  edges := [⟨0, 1, none, c⟩]
  hacyclic := by intro e he; simp at he; subst he; exact ⟨Nat.zero_lt_one, Nat.lt_succ_self 1⟩

/-- Exact evaluation of `constModPBP c n`. -/
@[simp] theorem constModPBP_evalVal {F : Type} [CommRing F] (c : F) (n : Nat) (x : Assignment n) :
    (constModPBP c n).evalVal x = c := by
  dsimp only [ModPBP.evalVal]
  rw [(constModPBP c n).pathCount_ne_sink x (by dsimp [constModPBP]; omega)]
  have hs : (constModPBP c n).pathCount x 1 = 1 := (constModPBP c n).pathCount_sink x
  change (if (0 == 0) = true then c * (constModPBP c n).pathCount x 1 else 0) + 0 = c
  rw [hs]; simp

/-- Single-literal `ModPBP` outputting `1` if `l.eval x = true` and `0` otherwise. -/
def litModPBP (F : Type) [CommRing F] {n : Nat} (l : Lit n) : ModPBP F n where
  verts := 2
  hverts := le_rfl
  edges := [⟨0, 1, some l, 1⟩]
  hacyclic := by intro e he; simp at he; subst he; exact ⟨Nat.zero_lt_one, Nat.lt_succ_self 1⟩

/-- Exact evaluation of `litModPBP F l`. -/
@[simp] theorem litModPBP_evalVal (F : Type) [CommRing F] {n : Nat}
    (l : Lit n) (x : Assignment n) :
    (litModPBP F l).evalVal x = if l.eval x then 1 else 0 := by
  dsimp only [ModPBP.evalVal]
  rw [(litModPBP F l).pathCount_ne_sink x (by dsimp [litModPBP]; omega)]
  have hs : (litModPBP F l).pathCount x 1 = 1 := (litModPBP F l).pathCount_sink x
  change (if (0 == 0) = true then
      (if l.eval x = true then (1 : F) else 0) * (litModPBP F l).pathCount x 1 else 0) + 0 = _
  rw [hs]; cases hl : l.eval x <;> simp

/-- Scalar multiplication of a `ModPBP` by `c : F`. -/
def scaleModPBP {F : Type} [CommRing F] {n : Nat} (c : F) (B : ModPBP F n) : ModPBP F n where
  verts := B.verts
  hverts := B.hverts
  edges := B.edges.map fun e => if e.src == 0 then { e with weight := c * e.weight } else e
  hacyclic := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    split_ifs <;> exact B.hacyclic e₀ he₀

/-- Exact evaluation and size preservation of `scaleModPBP`. -/
theorem scaleModPBP_spec {F : Type} [CommRing F] {n : Nat} (c : F) (B : ModPBP F n) :
    (scaleModPBP c B).size = B.size ∧
    ∀ x : Assignment n, (scaleModPBP c B).evalVal x = c * B.evalVal x := by
  refine ⟨by simp [ModPBP.size, scaleModPBP], fun x => ?_⟩
  let y : Fin B.verts → F := fun u => if u.val = 0 then c * B.pathCount x 0 else B.pathCount x u.val
  have hsys : ∀ u : Fin B.verts,
      y u - ∑ v : Fin B.verts, (scaleModPBP c B).adjMat x u v * y v =
        if u.val = B.verts - 1 then 1 else 0 := by
    intro u
    have hadj : ∀ v : Fin B.verts,
        (scaleModPBP c B).adjMat x u v =
          if u.val = 0 then c * B.adjMat x u v else B.adjMat x u v := by
      intro v
      dsimp only [ModPBP.adjMat, scaleModPBP]
      rw [List.map_map]
      by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceIte]
        rw [← list_sum_map_mul_left]
        refine list_sum_map_congr B.edges _ _ fun e _ => ?_
        by_cases hes : e.src = 0
        · simp only [Function.comp_apply, beq_iff_eq.mpr hes, ↓reduceIte]
          by_cases hd : e.dst = v.val
          · simp only [beq_iff_eq.mpr hd, Bool.and_self, ↓reduceIte]
            cases hl : e.label with
            | none => simp [ModPEdge.evalWeight, hl]
            | some l => cases hle : l.eval x <;> simp [ModPEdge.evalWeight, hl, hle]
          · simp [beq_false_of_ne hd]
        · simp only [Function.comp_apply, beq_false_of_ne hes, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, mul_zero]
      · simp only [hu0, ↓reduceIte]
        refine list_sum_map_congr B.edges _ _ fun e _ => ?_
        by_cases hes : e.src = 0
        · have hne : e.src ≠ u.val := by omega
          simp only [Function.comp_apply, beq_iff_eq.mpr hes, ↓reduceIte,
            beq_false_of_ne hne, Bool.false_and, Bool.false_eq_true]
        · simp only [Function.comp_apply, beq_false_of_ne hes, Bool.false_eq_true, ↓reduceIte]
    have hsum : (∑ v : Fin B.verts, (scaleModPBP c B).adjMat x u v * y v) =
        (if u.val = 0 then c else 1) * ∑ v : Fin B.verts, B.adjMat x u v * B.pathCount x v.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hadj v]
      by_cases hv0 : v.val = 0
      · rw [B.adjMat_eq_zero_of_ge x (by omega : v.val ≤ u.val)]
        split_ifs <;> simp
      · dsimp only [y]; simp only [hv0, ↓reduceIte]
        split_ifs <;> ring
    rw [hsum]
    have horig := (B.pathCount_unique_linear_system x (fun w => B.pathCount x w.val)).mpr (fun _ => rfl) u
    by_cases hu0 : u.val = 0
    · have hne : u.val ≠ B.verts - 1 := by have := B.hverts; omega
      simp only [hne, ↓reduceIte] at horig ⊢
      dsimp only [y]; simp only [hu0, ↓reduceIte]
      rw [hu0] at horig
      linear_combination c * horig
    · dsimp only [y]; simp only [hu0, ↓reduceIte, one_mul]; exact horig
  have heq := (scaleModPBP c B |>.pathCount_unique_linear_system x y).mp hsys
    ⟨0, by dsimp [scaleModPBP]; have := B.hverts; omega⟩
  simpa [y, ModPBP.evalVal] using heq.symm

/-- Shift all vertex indices of a `ModPEdge` by `off`. -/
def ModPEdge.shift {F : Type} {n : Nat} (off : Nat) (e : ModPEdge F n) : ModPEdge F n :=
  { e with src := e.src + off, dst := e.dst + off }

/-- Parallel sum `B₁ + B₂` of two `ModPBP`s (`evalVal = B₁.evalVal + B₂.evalVal`). -/
def addModPBP {F : Type} [CommRing F] {n : Nat} (B₁ B₂ : ModPBP F n) : ModPBP F n where
  verts := B₁.verts + B₂.verts
  hverts := by have := B₁.hverts; have := B₂.hverts; omega
  edges :=
    B₁.edges ++
    [⟨B₁.verts - 1, B₁.verts + B₂.verts - 1, none, 1⟩, ⟨0, B₁.verts, none, 1⟩] ++
    B₂.edges.map (ModPEdge.shift B₁.verts)
  hacyclic := by
    have h1 := B₁.hverts; have h2 := B₂.hverts
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (he1 | (rfl | rfl)) | ⟨e₂, he₂, rfl⟩
    · have := B₁.hacyclic e he1; omega
    · dsimp only; omega
    · dsimp only; omega
    · have := B₂.hacyclic e₂ he₂; dsimp only [ModPEdge.shift]; omega

/-- Exact evaluation and linear size bound of `addModPBP`. -/
theorem addModPBP_spec {F : Type} [CommRing F] {n : Nat} (B₁ B₂ : ModPBP F n) :
    (addModPBP B₁ B₂).size = B₁.size + B₂.size + 2 ∧
    ∀ x : Assignment n, (addModPBP B₁ B₂).evalVal x = B₁.evalVal x + B₂.evalVal x := by
  have hv1 := B₁.hverts; have hv2 := B₂.hverts
  refine ⟨by simp [ModPBP.size, addModPBP]; omega, fun x => ?_⟩
  let B := addModPBP B₁ B₂
  let y : Fin B.verts → F := fun u =>
    if u.val = 0 then B₁.evalVal x + B₂.evalVal x
    else if u.val < B₁.verts then B₁.pathCount x u.val
    else B₂.pathCount x (u.val - B₁.verts)
  have hadj : ∀ u v : Fin B.verts,
      B.adjMat x u v =
        (if hu : u.val < B₁.verts then
          if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0) +
        (if u.val = B₁.verts - 1 ∧ v.val = B₁.verts + B₂.verts - 1 then 1 else 0) +
        (if u.val = 0 ∧ v.val = B₁.verts then 1 else 0) +
        (if hu : B₁.verts ≤ u.val then
          if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by have := u.isLt; dsimp [B, addModPBP] at this; omega⟩
              ⟨v.val - B₁.verts, by have := v.isLt; dsimp [B, addModPBP] at this; omega⟩
          else 0
        else 0) := by
    intro u v
    have huB : u.val < B₁.verts + B₂.verts := u.isLt
    have hvB : v.val < B₁.verts + B₂.verts := v.isLt
    conv_lhs => dsimp only [ModPBP.adjMat, B, addModPBP]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_map, add_zero]
    have h1 : (B₁.edges.map fun e => if e.src == u.val && e.dst == v.val then e.evalWeight x else 0).sum =
        if hu : u.val < B₁.verts then
          if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0 := by
      split_ifs with hu hv
      · rfl
      · rw [← list_sum_map_zero B₁.edges]
        exact list_sum_map_congr B₁.edges _ _ fun e he => by
          have := B₁.hacyclic e he; simp [beq_false_of_ne (by omega : e.dst ≠ v.val)]
      · rw [← list_sum_map_zero B₁.edges]
        exact list_sum_map_congr B₁.edges _ _ fun e he => by
          have := B₁.hacyclic e he; simp [beq_false_of_ne (by omega : e.src ≠ u.val)]
    have h2 : (B₂.edges.map ((fun e =>
        if e.src == u.val && e.dst == v.val then e.evalWeight x else 0) ∘ ModPEdge.shift B₁.verts)).sum =
        if hu : B₁.verts ≤ u.val then
          if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩ ⟨v.val - B₁.verts, by omega⟩
          else 0
        else 0 := by
      split_ifs with hu hv
      · dsimp only [ModPBP.adjMat]
        refine list_sum_map_congr B₂.edges _ _ fun e _ => ?_
        have hs : (e.src + B₁.verts == u.val) = (e.src == u.val - B₁.verts) := by
          by_cases h : e.src + B₁.verts = u.val
          · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega : e.src = u.val - B₁.verts)]
          · rw [beq_false_of_ne h, beq_false_of_ne (by omega : e.src ≠ u.val - B₁.verts)]
        have hd : (e.dst + B₁.verts == v.val) = (e.dst == v.val - B₁.verts) := by
          by_cases h : e.dst + B₁.verts = v.val
          · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega : e.dst = v.val - B₁.verts)]
          · rw [beq_false_of_ne h, beq_false_of_ne (by omega : e.dst ≠ v.val - B₁.verts)]
        simp only [Function.comp_apply, ModPEdge.shift, hs, hd]; rfl
      · trans (B₂.edges.map fun _ => (0 : F)).sum
        · exact list_sum_map_congr B₂.edges _ _ fun e _ => by
            simp only [Function.comp_apply, ModPEdge.shift,
              beq_false_of_ne (by omega : e.dst + B₁.verts ≠ v.val),
              Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · exact list_sum_map_zero B₂.edges
      · trans (B₂.edges.map fun _ => (0 : F)).sum
        · exact list_sum_map_congr B₂.edges _ _ fun e _ => by
            simp only [Function.comp_apply, ModPEdge.shift,
              beq_false_of_ne (by omega : e.src + B₁.verts ≠ u.val),
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · exact list_sum_map_zero B₂.edges
    have hm1 : (if ((B₁.verts - 1 == u.val) && (B₁.verts + B₂.verts - 1 == v.val)) then (1 : F) else 0) =
        if u.val = B₁.verts - 1 ∧ v.val = B₁.verts + B₂.verts - 1 then 1 else 0 := by
      by_cases h : u.val = B₁.verts - 1 ∧ v.val = B₁.verts + B₂.verts - 1
      · simp [h]
      · simp only [h, ↓reduceIte, ite_eq_right_iff, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨h1, h2⟩; exact absurd ⟨h1.symm, h2.symm⟩ h
    have hm2 : (if ((0 == u.val) && (B₁.verts == v.val)) then (1 : F) else 0) =
        if u.val = 0 ∧ v.val = B₁.verts then 1 else 0 := by
      by_cases h : u.val = 0 ∧ v.val = B₁.verts
      · simp [h]
      · simp only [h, ↓reduceIte, ite_eq_right_iff, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨h1, h2⟩; exact absurd ⟨h1.symm, h2.symm⟩ h
    rw [h1, h2]
    dsimp only [ModPEdge.evalWeight]
    rw [hm1, hm2]; ring
  have hsys : ∀ u : Fin B.verts,
      y u - ∑ v : Fin B.verts, B.adjMat x u v * y v =
        if u.val = B.verts - 1 then 1 else 0 := by
    intro u
    have huB : u.val < B₁.verts + B₂.verts := u.isLt
    simp_rw [hadj u, add_mul, Finset.sum_add_distrib]
    have hs1 : (∑ v : Fin B.verts,
        (if hu : u.val < B₁.verts then
          if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0) * y v) =
        if hu : u.val < B₁.verts then
          ∑ v : Fin B₁.verts, B₁.adjMat x ⟨u.val, hu⟩ v * B₁.pathCount x v.val
        else 0 := by
      by_cases hu : u.val < B₁.verts
      · simp only [hu, ↓reduceDIte]
        change ∑ v : Fin (B₁.verts + B₂.verts),
          (if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0) * y v = _
        rw [Fin.sum_univ_add]
        have hz : (∑ v : Fin B₂.verts,
            (if hv : (Fin.natAdd B₁.verts v).val < B₁.verts then
              B₁.adjMat x ⟨u.val, hu⟩ ⟨(Fin.natAdd B₁.verts v).val, hv⟩ else 0) *
              y (Fin.natAdd B₁.verts v)) = 0 :=
          Finset.sum_eq_zero fun v _ => by
            have hnot : ¬ (B₁.verts + v.val < B₁.verts) := by omega
            simp [Fin.natAdd, hnot]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hlt : (Fin.castAdd B₂.verts v).val < B₁.verts := v.isLt
        by_cases hv0 : v.val = 0
        · have hz0 : B₁.adjMat x ⟨u.val, hu⟩ v = 0 :=
            B₁.adjMat_eq_zero_of_ge x (by omega : v.val ≤ u.val)
          simp only [Fin.val_castAdd, v.isLt, ↓reduceDIte, Fin.eta, hz0, zero_mul]
        · simp [Fin.castAdd, v.isLt, y, hv0]
      · simp only [hu, ↓reduceDIte]
        exact Finset.sum_eq_zero fun v _ => by simp
    have hs2 : (∑ v : Fin B.verts,
        (if u.val = B₁.verts - 1 ∧ v.val = B₁.verts + B₂.verts - 1 then (1 : F) else 0) * y v) =
        if u.val = B₁.verts - 1 then 1 else 0 := by
      let sink : Fin B.verts := ⟨B₁.verts + B₂.verts - 1, by dsimp [B, addModPBP]; omega⟩
      rw [Finset.sum_eq_single sink]
      · by_cases hu : u.val = B₁.verts - 1
        · have hsub : sink.val - B₁.verts = B₂.verts - 1 := by dsimp [sink]; omega
          have hnot0 : sink.val ≠ 0 := by dsimp [sink]; omega
          have hnot1 : ¬ (sink.val < B₁.verts) := by dsimp [sink]; omega
          simp [sink, hu, y, hnot0, hnot1, hsub]
        · simp [hu]
      · intro v _ hne
        have hnv : v.val ≠ B₁.verts + B₂.verts - 1 := fun h => hne (Fin.ext h)
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ sink) hm
    have hs3 : (∑ v : Fin B.verts,
        (if u.val = 0 ∧ v.val = B₁.verts then (1 : F) else 0) * y v) =
        if u.val = 0 then B₂.evalVal x else 0 := by
      let s2 : Fin B.verts := ⟨B₁.verts, by dsimp [B, addModPBP]; omega⟩
      rw [Finset.sum_eq_single s2]
      · by_cases hu : u.val = 0
        · have hnot0 : s2.val ≠ 0 := by dsimp [s2]; omega
          simp [s2, hu, y, hnot0, ModPBP.evalVal]
        · simp [hu]
      · intro v _ hne
        have hnv : v.val ≠ B₁.verts := fun h => hne (Fin.ext h)
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ s2) hm
    have hs4 : (∑ v : Fin B.verts,
        (if hu : B₁.verts ≤ u.val then
          if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩
              ⟨v.val - B₁.verts, by have := v.isLt; dsimp [B, addModPBP] at this; omega⟩
          else 0
        else 0) * y v) =
        if hu : B₁.verts ≤ u.val then
          ∑ v : Fin B₂.verts,
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩ v * B₂.pathCount x v.val
        else 0 := by
      by_cases hu : B₁.verts ≤ u.val
      · simp only [hu, ↓reduceDIte]
        change ∑ v : Fin (B₁.verts + B₂.verts),
          (if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩ ⟨v.val - B₁.verts, by omega⟩ else 0) * y v = _
        rw [Fin.sum_univ_add]
        have hz : (∑ v : Fin B₁.verts,
            (if hv : B₁.verts ≤ (Fin.castAdd B₂.verts v).val then
              B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩
                ⟨(Fin.castAdd B₂.verts v).val - B₁.verts, by omega⟩ else 0) *
              y (Fin.castAdd B₂.verts v)) = 0 :=
          Finset.sum_eq_zero fun v _ => by
            have hnot : ¬ (B₁.verts ≤ v.val) := by omega
            simp [Fin.castAdd, hnot]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hB0 : B₁.verts ≠ 0 := by omega
        simp [Fin.natAdd, y, hB0]
      · simp only [hu, ↓reduceDIte]
        exact Finset.sum_eq_zero fun v _ => by simp
    rw [hs1, hs2, hs3, hs4]
    by_cases hu0 : u.val = 0
    · have h1 := (B₁.pathCount_unique_linear_system x (fun w => B₁.pathCount x w.val)).mpr
        (fun _ => rfl) ⟨0, by omega⟩
      simp only [show (0 : Nat) ≠ B₁.verts - 1 by omega, ↓reduceIte] at h1
      have hu_lt : u.val < B₁.verts := by omega
      have hu_ns : u.val ≠ B₁.verts - 1 := by omega
      have hu_nsB : u.val ≠ B.verts - 1 := by dsimp [B, addModPBP]; omega
      have hu_notge : ¬ (B₁.verts ≤ u.val) := by omega
      simp only [y, hu_lt, ↓reduceDIte, hu_ns, hu_notge, hu_nsB, ↓reduceIte, add_zero]
      have hidx : (⟨u.val, hu_lt⟩ : Fin B₁.verts) = ⟨0, by omega⟩ := Fin.ext hu0
      rw [hidx]; simp only [hu0, ↓reduceIte]; dsimp only [ModPBP.evalVal]
      linear_combination h1
    · by_cases hu1 : u.val < B₁.verts
      · have hu_nsB : u.val ≠ B.verts - 1 := by dsimp [B, addModPBP]; omega
        have hu_notge : ¬ (B₁.verts ≤ u.val) := by omega
        have h1 := (B₁.pathCount_unique_linear_system x (fun w => B₁.pathCount x w.val)).mpr
          (fun _ => rfl) ⟨u.val, hu1⟩
        simp only [y, hu0, ↓reduceIte, hu1, ↓reduceDIte, hu_notge, hu_nsB, add_zero]
        by_cases hus : u.val = B₁.verts - 1
        · simp only [hus, ↓reduceIte] at h1 ⊢; linear_combination h1
        · simp only [hus, ↓reduceIte, add_zero] at h1 ⊢; exact h1
      · have hu_ge : B₁.verts ≤ u.val := by omega
        have hu_ns : u.val ≠ B₁.verts - 1 := by omega
        have h2 := (B₂.pathCount_unique_linear_system x (fun w => B₂.pathCount x w.val)).mpr
          (fun _ => rfl) ⟨u.val - B₁.verts, by omega⟩
        simp only [y, hu0, ↓reduceIte, hu1, ↓reduceDIte, hu_ns, hu_ge, zero_add]
        have hiff : (u.val - B₁.verts = B₂.verts - 1) ↔ (u.val = B.verts - 1) := by
          dsimp [B, addModPBP]; omega
        simp only [hiff] at h2; exact h2
  have heq := (B.pathCount_unique_linear_system x y).mp hsys ⟨0, by dsimp [B, addModPBP]; omega⟩
  simpa [y, ModPBP.evalVal] using heq.symm

/-- Series product `B₁ * B₂` of two `ModPBP`s (`evalVal = B₁.evalVal * B₂.evalVal`). -/
def mulModPBP {F : Type} [CommRing F] {n : Nat} (B₁ B₂ : ModPBP F n) : ModPBP F n where
  verts := B₁.verts + B₂.verts
  hverts := by have := B₁.hverts; have := B₂.hverts; omega
  edges :=
    B₁.edges ++
    [⟨B₁.verts - 1, B₁.verts, none, 1⟩] ++
    B₂.edges.map (ModPEdge.shift B₁.verts)
  hacyclic := by
    have h1 := B₁.hverts; have h2 := B₂.hverts
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
    rcases he with (he1 | rfl) | ⟨e₂, he₂, rfl⟩
    · have := B₁.hacyclic e he1; omega
    · dsimp only; omega
    · have := B₂.hacyclic e₂ he₂; dsimp only [ModPEdge.shift]; omega

/-- Exact evaluation and linear size bound of `mulModPBP`. -/
theorem mulModPBP_spec {F : Type} [CommRing F] {n : Nat} (B₁ B₂ : ModPBP F n) :
    (mulModPBP B₁ B₂).size = B₁.size + B₂.size + 1 ∧
    ∀ x : Assignment n, (mulModPBP B₁ B₂).evalVal x = B₁.evalVal x * B₂.evalVal x := by
  have hv1 := B₁.hverts; have hv2 := B₂.hverts
  refine ⟨by simp [ModPBP.size, mulModPBP]; omega, fun x => ?_⟩
  let B := mulModPBP B₁ B₂
  let y : Fin B.verts → F := fun u =>
    if u.val < B₁.verts then B₁.pathCount x u.val * B₂.evalVal x
    else B₂.pathCount x (u.val - B₁.verts)
  have hadj : ∀ u v : Fin B.verts,
      B.adjMat x u v =
        (if hu : u.val < B₁.verts then
          if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0) +
        (if u.val = B₁.verts - 1 ∧ v.val = B₁.verts then 1 else 0) +
        (if hu : B₁.verts ≤ u.val then
          if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by have := u.isLt; dsimp [B, mulModPBP] at this; omega⟩
              ⟨v.val - B₁.verts, by have := v.isLt; dsimp [B, mulModPBP] at this; omega⟩
          else 0
        else 0) := by
    intro u v
    have huB : u.val < B₁.verts + B₂.verts := u.isLt
    have hvB : v.val < B₁.verts + B₂.verts := v.isLt
    conv_lhs => dsimp only [ModPBP.adjMat, B, mulModPBP]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_map, add_zero]
    have h1 : (B₁.edges.map fun e => if e.src == u.val && e.dst == v.val then e.evalWeight x else 0).sum =
        if hu : u.val < B₁.verts then
          if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0 := by
      split_ifs with hu hv
      · rfl
      · rw [← list_sum_map_zero B₁.edges]
        exact list_sum_map_congr B₁.edges _ _ fun e he => by
          have := B₁.hacyclic e he; simp [beq_false_of_ne (by omega : e.dst ≠ v.val)]
      · rw [← list_sum_map_zero B₁.edges]
        exact list_sum_map_congr B₁.edges _ _ fun e he => by
          have := B₁.hacyclic e he; simp [beq_false_of_ne (by omega : e.src ≠ u.val)]
    have h2 : (B₂.edges.map ((fun e =>
        if e.src == u.val && e.dst == v.val then e.evalWeight x else 0) ∘ ModPEdge.shift B₁.verts)).sum =
        if hu : B₁.verts ≤ u.val then
          if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩ ⟨v.val - B₁.verts, by omega⟩
          else 0
        else 0 := by
      split_ifs with hu hv
      · dsimp only [ModPBP.adjMat]
        refine list_sum_map_congr B₂.edges _ _ fun e _ => ?_
        have hs : (e.src + B₁.verts == u.val) = (e.src == u.val - B₁.verts) := by
          by_cases h : e.src + B₁.verts = u.val
          · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega : e.src = u.val - B₁.verts)]
          · rw [beq_false_of_ne h, beq_false_of_ne (by omega : e.src ≠ u.val - B₁.verts)]
        have hd : (e.dst + B₁.verts == v.val) = (e.dst == v.val - B₁.verts) := by
          by_cases h : e.dst + B₁.verts = v.val
          · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr (by omega : e.dst = v.val - B₁.verts)]
          · rw [beq_false_of_ne h, beq_false_of_ne (by omega : e.dst ≠ v.val - B₁.verts)]
        simp only [Function.comp_apply, ModPEdge.shift, hs, hd]; rfl
      · trans (B₂.edges.map fun _ => (0 : F)).sum
        · exact list_sum_map_congr B₂.edges _ _ fun e _ => by
            simp only [Function.comp_apply, ModPEdge.shift,
              beq_false_of_ne (by omega : e.dst + B₁.verts ≠ v.val),
              Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · exact list_sum_map_zero B₂.edges
      · trans (B₂.edges.map fun _ => (0 : F)).sum
        · exact list_sum_map_congr B₂.edges _ _ fun e _ => by
            simp only [Function.comp_apply, ModPEdge.shift,
              beq_false_of_ne (by omega : e.src + B₁.verts ≠ u.val),
              Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · exact list_sum_map_zero B₂.edges
    have hm : (if ((B₁.verts - 1 == u.val) && (B₁.verts == v.val)) then (1 : F) else 0) =
        if u.val = B₁.verts - 1 ∧ v.val = B₁.verts then 1 else 0 := by
      by_cases h : u.val = B₁.verts - 1 ∧ v.val = B₁.verts
      · simp [h]
      · simp only [h, ↓reduceIte, ite_eq_right_iff, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨h1, h2⟩; exact absurd ⟨h1.symm, h2.symm⟩ h
    rw [h1, h2]; dsimp only [ModPEdge.evalWeight]; rw [hm]
  have hsys : ∀ u : Fin B.verts,
      y u - ∑ v : Fin B.verts, B.adjMat x u v * y v =
        if u.val = B.verts - 1 then 1 else 0 := by
    intro u
    have huB : u.val < B₁.verts + B₂.verts := u.isLt
    simp_rw [hadj u, add_mul, Finset.sum_add_distrib]
    have hs1 : (∑ v : Fin B.verts,
        (if hu : u.val < B₁.verts then
          if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else 0) * y v) =
        if hu : u.val < B₁.verts then
          (∑ v : Fin B₁.verts, B₁.adjMat x ⟨u.val, hu⟩ v * B₁.pathCount x v.val) * B₂.evalVal x
        else 0 := by
      by_cases hu : u.val < B₁.verts
      · simp only [hu, ↓reduceDIte]
        change ∑ v : Fin (B₁.verts + B₂.verts),
          (if hv : v.val < B₁.verts then B₁.adjMat x ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0) * y v = _
        rw [Fin.sum_univ_add]
        have hz : (∑ v : Fin B₂.verts,
            (if hv : (Fin.natAdd B₁.verts v).val < B₁.verts then
              B₁.adjMat x ⟨u.val, hu⟩ ⟨(Fin.natAdd B₁.verts v).val, hv⟩ else 0) *
              y (Fin.natAdd B₁.verts v)) = 0 :=
          Finset.sum_eq_zero fun v _ => by
            have hnot : ¬ (B₁.verts + v.val < B₁.verts) := by omega
            simp [Fin.natAdd, hnot]
        rw [hz, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [Fin.castAdd, y, mul_assoc]
      · simp only [hu, ↓reduceDIte]; exact Finset.sum_eq_zero fun v _ => by simp
    have hs2 : (∑ v : Fin B.verts,
        (if u.val = B₁.verts - 1 ∧ v.val = B₁.verts then (1 : F) else 0) * y v) =
        if u.val = B₁.verts - 1 then B₂.evalVal x else 0 := by
      let s2 : Fin B.verts := ⟨B₁.verts, by dsimp [B, mulModPBP]; omega⟩
      rw [Finset.sum_eq_single s2]
      · by_cases hu : u.val = B₁.verts - 1
        · simp only [s2, hu, and_self, ↓reduceIte, one_mul, y, lt_irrefl,
            Nat.sub_self, ModPBP.evalVal]
        · simp [hu]
      · intro v _ hne
        have hnv : v.val ≠ B₁.verts := fun h => hne (Fin.ext h)
        simp [hnv]
      · intro hm; exact absurd (Finset.mem_univ s2) hm
    have hs3 : (∑ v : Fin B.verts,
        (if hu : B₁.verts ≤ u.val then
          if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩
              ⟨v.val - B₁.verts, by have := v.isLt; dsimp [B, mulModPBP] at this; omega⟩
          else 0
        else 0) * y v) =
        if hu : B₁.verts ≤ u.val then
          ∑ v : Fin B₂.verts,
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩ v * B₂.pathCount x v.val
        else 0 := by
      by_cases hu : B₁.verts ≤ u.val
      · simp only [hu, ↓reduceDIte]
        change ∑ v : Fin (B₁.verts + B₂.verts),
          (if hv : B₁.verts ≤ v.val then
            B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩ ⟨v.val - B₁.verts, by omega⟩ else 0) * y v = _
        rw [Fin.sum_univ_add]
        have hz : (∑ v : Fin B₁.verts,
            (if hv : B₁.verts ≤ (Fin.castAdd B₂.verts v).val then
              B₂.adjMat x ⟨u.val - B₁.verts, by omega⟩
                ⟨(Fin.castAdd B₂.verts v).val - B₁.verts, by omega⟩ else 0) *
              y (Fin.castAdd B₂.verts v)) = 0 :=
          Finset.sum_eq_zero fun v _ => by
            have hnot : ¬ (B₁.verts ≤ v.val) := by omega
            simp [Fin.castAdd, hnot]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [Fin.natAdd, y]
      · simp only [hu, ↓reduceDIte]; exact Finset.sum_eq_zero fun v _ => by simp
    rw [hs1, hs2, hs3]
    by_cases hu1 : u.val < B₁.verts
    · have hu_nsB : u.val ≠ B.verts - 1 := by dsimp [B, mulModPBP]; omega
      have hu_notge : ¬ (B₁.verts ≤ u.val) := by omega
      have h1 := (B₁.pathCount_unique_linear_system x (fun w => B₁.pathCount x w.val)).mpr
        (fun _ => rfl) ⟨u.val, hu1⟩
      simp only [y, hu1, ↓reduceIte, ↓reduceDIte, hu_notge, hu_nsB, add_zero]
      by_cases hus : u.val = B₁.verts - 1
      · simp only [hus, ↓reduceIte] at h1 ⊢; linear_combination h1 * B₂.evalVal x
      · simp only [hus, ↓reduceIte, add_zero] at h1 ⊢; linear_combination h1 * B₂.evalVal x
    · have hu_ge : B₁.verts ≤ u.val := by omega
      have hu_ns : u.val ≠ B₁.verts - 1 := by omega
      have h2 := (B₂.pathCount_unique_linear_system x (fun w => B₂.pathCount x w.val)).mpr
        (fun _ => rfl) ⟨u.val - B₁.verts, by omega⟩
      simp only [y, hu1, ↓reduceIte, hu_ns, hu_ge, ↓reduceDIte, zero_add]
      have hiff : (u.val - B₁.verts = B₂.verts - 1) ↔ (u.val = B.verts - 1) := by
        dsimp [B, mulModPBP]; omega
      simp only [hiff] at h2; exact h2
  have heq := (B.pathCount_unique_linear_system x y).mp hsys ⟨0, by dsimp [B, mulModPBP]; omega⟩
  simpa [y, ModPBP.evalVal, (by omega : 0 < B₁.verts)] using heq.symm

/-- Iterated product `B ^ k` of a `ModPBP`. -/
def powModPBP {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n) : Nat → ModPBP F n
  | 0 => constModPBP 1 n
  | k + 1 => mulModPBP B (powModPBP B k)

/-- Exact evaluation and linear size bound of `powModPBP`. -/
theorem powModPBP_spec {F : Type} [CommRing F] {n : Nat} (B : ModPBP F n) (k : Nat) :
    (powModPBP B k).size = k * (B.size + 1) + 3 ∧
    ∀ x : Assignment n, (powModPBP B k).evalVal x = (B.evalVal x) ^ k := by
  induction k with
  | zero => exact ⟨by simp [powModPBP, constModPBP, ModPBP.size], fun x => by simp [powModPBP]⟩
  | succ k ih =>
      have hm := mulModPBP_spec B (powModPBP B k)
      refine ⟨by dsimp [powModPBP]; rw [hm.1, ih.1]; ring, fun x => ?_⟩
      dsimp only [powModPBP]; rw [hm.2 x, ih.2 x, pow_succ']

/-- Fold-product of a list of `ModPBP`s. -/
def prodListModPBP {F : Type} [CommRing F] (n : Nat) : List (ModPBP F n) → ModPBP F n
  | [] => constModPBP 1 n
  | B :: Bs => mulModPBP B (prodListModPBP n Bs)

/-- Exact evaluation and additive size bound of `prodListModPBP`. -/
theorem prodListModPBP_spec {F : Type} [CommRing F] {n : Nat} (Bs : List (ModPBP F n)) :
    (prodListModPBP n Bs).size = (Bs.map fun B => B.size + 1).sum + 3 ∧
    ∀ x : Assignment n, (prodListModPBP n Bs).evalVal x = (Bs.map fun B => B.evalVal x).prod := by
  induction Bs with
  | nil => exact ⟨by simp [prodListModPBP, constModPBP, ModPBP.size], fun x => by simp [prodListModPBP]⟩
  | cons B Bs ih =>
      have hm := mulModPBP_spec B (prodListModPBP n Bs)
      refine ⟨by simp [prodListModPBP, hm.1, ih.1]; omega, fun x => ?_⟩
      simp [prodListModPBP, hm.2 x, ih.2 x]

/-- Fermat indicator `B ^ (p - 1)` over `ZMod p`: outputs `1` iff `B.Accepts x`, else `0`. -/
def indModPBP {p : Nat} [Fact p.Prime] {n : Nat} (B : ModPBP (ZMod p) n) : ModPBP (ZMod p) n :=
  powModPBP B (p - 1)

/-- Exact specification of `indModPBP` via Fermat's Little Theorem over `ZMod p`. -/
theorem indModPBP_spec {p : Nat} [Fact p.Prime] {n : Nat} (B : ModPBP (ZMod p) n) :
    (indModPBP B).size = (p - 1) * (B.size + 1) + 3 ∧
    ∀ x : Assignment n, (indModPBP B).evalVal x = if B.evalVal x = 0 then 0 else 1 := by
  have hp := powModPBP_spec B (p - 1)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨hp.1, fun x => ?_⟩
  dsimp only [indModPBP]; rw [hp.2 x]
  by_cases h0 : B.evalVal x = 0
  · have hne : p - 1 ≠ 0 := by omega
    simp only [h0, ↓reduceIte, zero_pow hne]
  · simp only [h0, ↓reduceIte]; exact ZMod.pow_card_sub_one_eq_one h0

/-- Boolean negation `1 - B ^ (p - 1)` of a `ModPBP` over `ZMod p`. -/
def notModPBP {p : Nat} [Fact p.Prime] {n : Nat} (B : ModPBP (ZMod p) n) : ModPBP (ZMod p) n :=
  addModPBP (constModPBP 1 n) (scaleModPBP (-1) (indModPBP B))

/-- Exact acceptance complementation and linear size bound of `notModPBP`. -/
theorem notModPBP_spec {p : Nat} [Fact p.Prime] {n : Nat} (B : ModPBP (ZMod p) n) :
    (notModPBP B).size = (p - 1) * (B.size + 1) + 8 ∧
    ∀ x : Assignment n, (notModPBP B).Accepts x ↔ ¬ B.Accepts x := by
  have ha := addModPBP_spec (constModPBP 1 n) (scaleModPBP (-1) (indModPBP B))
  have hs := scaleModPBP_spec (-1 : ZMod p) (indModPBP B)
  have hi := indModPBP_spec B
  refine ⟨by dsimp [notModPBP]; rw [ha.1, hs.1, hi.1]; dsimp [constModPBP, ModPBP.size]; omega,
    fun x => ?_⟩
  dsimp only [ModPBP.Accepts, notModPBP]
  rw [ha.2 x, constModPBP_evalVal, hs.2 x, hi.2 x]
  by_cases h0 : B.evalVal x = 0 <;> simp [h0]

/-- Conjunction of a list of `ModPBP`s over `ZMod p`. -/
def andListModPBP {p : Nat} [Fact p.Prime] (n : Nat)
    (Bs : List (ModPBP (ZMod p) n)) : ModPBP (ZMod p) n :=
  prodListModPBP n Bs

/-- Exact semantics of `andListModPBP` over `ZMod p`. -/
theorem andListModPBP_spec {p : Nat} [Fact p.Prime] {n : Nat} (Bs : List (ModPBP (ZMod p) n)) :
    (andListModPBP n Bs).size = (Bs.map fun B => B.size + 1).sum + 3 ∧
    ∀ x : Assignment n, (andListModPBP n Bs).Accepts x ↔ ∀ B ∈ Bs, B.Accepts x := by
  have hp := prodListModPBP_spec Bs
  refine ⟨hp.1, fun x => ?_⟩
  dsimp only [ModPBP.Accepts, andListModPBP]
  rw [hp.2 x, ne_eq, List.prod_eq_zero_iff]
  simp only [List.mem_map, not_exists, not_and]

/-- Disjunction of a list of `ModPBP`s over `ZMod p` via De Morgan's law. -/
def orListModPBP {p : Nat} [Fact p.Prime] (n : Nat)
    (Bs : List (ModPBP (ZMod p) n)) : ModPBP (ZMod p) n :=
  notModPBP (andListModPBP n (Bs.map notModPBP))

/-- Exact semantics and polynomial size bound of `orListModPBP` over `ZMod p`. -/
theorem orListModPBP_spec {p : Nat} [Fact p.Prime] {n : Nat} (Bs : List (ModPBP (ZMod p) n)) :
    (orListModPBP n Bs).size ≤
      p * (p * ((Bs.map ModPBP.size).sum + 10 * Bs.length) + 12) ∧
    ∀ x : Assignment n, (orListModPBP n Bs).Accepts x ↔ ∃ B ∈ Bs, B.Accepts x := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hsum : ((Bs.map notModPBP).map fun B => B.size + 1).sum ≤
      p * ((Bs.map ModPBP.size).sum + 10 * Bs.length) := by
    induction Bs with
    | nil => simp
    | cons B tl ih =>
        have hnb := (notModPBP_spec B).1
        simp only [List.map_cons, List.sum_cons, List.length_cons, hnb]
        have h1 : (p - 1) * (B.size + 1) + 8 + 1 ≤ p * (B.size + 10) := by
          have : (p - 1) * (B.size + 1) ≤ p * (B.size + 1) :=
            Nat.mul_le_mul_right _ (Nat.sub_le p 1)
          have h9 : 9 ≤ p * 9 := Nat.le_mul_of_pos_left 9 hp1
          nlinarith
        calc ((p - 1) * (B.size + 1) + 8 + 1) +
              ((tl.map notModPBP).map fun B => B.size + 1).sum
            ≤ p * (B.size + 10) + p * ((tl.map ModPBP.size).sum + 10 * tl.length) :=
              Nat.add_le_add h1 ih
          _ = p * (B.size + (tl.map ModPBP.size).sum + 10 * (tl.length + 1)) := by ring
  have hnot := notModPBP_spec (andListModPBP n (Bs.map notModPBP))
  have hand := andListModPBP_spec (Bs.map notModPBP)
  refine ⟨?_, fun x => ?_⟩
  · dsimp only [orListModPBP]; rw [hnot.1, hand.1]
    have hle1 : (p - 1) * (((Bs.map notModPBP).map fun B => B.size + 1).sum + 3 + 1) ≤
        p * (p * ((Bs.map ModPBP.size).sum + 10 * Bs.length) + 4) :=
      Nat.mul_le_mul (Nat.sub_le p 1) (by omega)
    have h8 : 8 ≤ p * 8 := Nat.le_mul_of_pos_left 8 hp1
    calc (p - 1) * (((Bs.map notModPBP).map fun B => B.size + 1).sum + 3 + 1) + 8
        ≤ p * (p * ((Bs.map ModPBP.size).sum + 10 * Bs.length) + 4) + p * 8 :=
          Nat.add_le_add hle1 h8
      _ = p * (p * ((Bs.map ModPBP.size).sum + 10 * Bs.length) + 12) := by ring
  · dsimp only [orListModPBP]; rw [hnot.2 x, hand.2 x]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h; by_contra hnone; apply h; intro B hB
      exact (notModPBP_spec B).2 x |>.mpr fun hacc => hnone ⟨B, hB, hacc⟩
    · rintro ⟨B, hB, hacc⟩ hall; exact ((notModPBP_spec B).2 x |>.mp (hall B hB)) hacc

/-- Binary disjunction `B₁ ∨ B₂` of two `ModPBP`s over `ZMod p`. -/
def orModPBP {p : Nat} [Fact p.Prime] {n : Nat}
    (B₁ B₂ : ModPBP (ZMod p) n) : ModPBP (ZMod p) n :=
  orListModPBP n [B₁, B₂]

/-- Exact semantics of `orModPBP`. -/
theorem orModPBP_spec {p : Nat} [Fact p.Prime] {n : Nat}
    (B₁ B₂ : ModPBP (ZMod p) n) :
    (orModPBP B₁ B₂).size ≤ p * (p * (B₁.size + B₂.size + 20) + 12) ∧
    ∀ x : Assignment n, (orModPBP B₁ B₂).Accepts x ↔ B₁.Accepts x ∨ B₂.Accepts x := by
  have h := orListModPBP_spec [B₁, B₂]
  exact ⟨by simpa [orModPBP] using h.1, fun x => by simpa [orModPBP] using h.2 x⟩

/-! ## Section 2: Mahajan–Vinay (1997) Clow-Sequence Determinant `ModPBP` -/

/-- Build the `k`-step Mahajan–Vinay clow-sequence `ModPBP` for an affine-literal `k × k` matrix
`M(x)_{a, b} = constM a b + ∑ i : Fin m, if (lab i).eval x then linW a b i else 0`. -/
def detModPBP {F : Type} [CommRing F] {n m : Nat}
    (k : Nat) (hk : 1 ≤ k)
    (constM : Fin k → Fin k → F) (lab : Fin m → Lit n)
    (linW : Fin k → Fin k → Fin m → F) : ModPBP F n :=
  let stateIdx (t h u : Nat) : Nat := 1 + t * (k * k) + h * k + u
  let sinkIdx : Nat := 1 + k * k * k
  let entryEdges (srcIdx dstIdx : Nat) (u v : Fin k) (sgn : F) : List (ModPEdge F n) :=
    ⟨srcIdx, dstIdx, none, sgn * constM u v⟩ ::
    (List.finRange m).map fun i => ⟨srcIdx, dstIdx, some (lab i), sgn * linW u v i⟩
  let startEdges : List (ModPEdge F n) :=
    (List.finRange k).map fun h => ⟨0, stateIdx 0 h.val h.val, none, 1⟩
  let midEdges : List (ModPEdge F n) :=
    ((List.finRange (k - 1)).map fun t =>
      ((List.finRange k).map fun h =>
        ((List.finRange k).map fun u =>
          (((List.finRange k).filter fun v => h.val < v.val).map fun v =>
            entryEdges (stateIdx t.val h.val u.val) (stateIdx (t.val + 1) h.val v.val) u v (-1)).flatten ++
          (((List.finRange k).filter fun h' => h.val < h'.val).map fun h' =>
            entryEdges (stateIdx t.val h.val u.val) (stateIdx (t.val + 1) h'.val h'.val) u h 1).flatten
        ).flatten).flatten).flatten
  let endEdges : List (ModPEdge F n) :=
    ((List.finRange k).map fun h =>
      ((List.finRange k).map fun u =>
        entryEdges (stateIdx (k - 1) h.val u.val) sinkIdx u h 1).flatten).flatten
  { verts := sinkIdx + 1
    hverts := by
      dsimp only [sinkIdx]
      have h1 : 1 ≤ k * k := by nlinarith
      have h2 : 1 ≤ k * k * k := by nlinarith
      omega
    edges := startEdges ++ midEdges ++ endEdges
    hacyclic := by
      have hmem_flat : ∀ {α β : Type} {l : List α} {f : α → List β} {b : β},
          b ∈ (l.map f).flatten ↔ ∃ a ∈ l, b ∈ f a := by
        intro α β l f b
        simp only [List.mem_flatten, List.mem_map]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hb⟩ => ⟨a, ha, hb⟩, fun ⟨a, ha, hb⟩ => ⟨f a, ⟨a, ha, rfl⟩, hb⟩⟩
      intro e he
      simp only [List.mem_append] at he
      rcases he with (hs | hm) | hfin
      · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hs
        dsimp only [stateIdx, sinkIdx]
        have hkk : h.val * k + h.val < k * k := by nlinarith [h.isLt]
        have hkkk : k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ hk
        omega
      · simp only [midEdges, hmem_flat, List.mem_append, List.mem_filter, decide_eq_true_eq] at hm
        rcases hm with ⟨t, _, h, _, u, _, hbranch⟩
        have hkk : h.val * k + u.val < k * k := by nlinarith [h.isLt, u.isLt]
        have ht1 : t.val + 1 < k := by omega
        rcases hbranch with ⟨v, _, he'⟩ | ⟨h', _, he'⟩
        · simp only [entryEdges, List.mem_cons, List.mem_map] at he'
          have hdst_lt : stateIdx (t.val + 1) h.val v.val < sinkIdx := by
            dsimp only [stateIdx, sinkIdx]
            have : h.val * k + v.val < k * k := by nlinarith [h.isLt, v.isLt]
            have : (t.val + 1) * (k * k) + (h.val * k + v.val) < k * (k * k) := by nlinarith
            have hmul : k * (k * k) = k * k * k := by ring
            omega
          have hsrc_lt : stateIdx t.val h.val u.val < stateIdx (t.val + 1) h.val v.val := by
            dsimp only [stateIdx]; nlinarith [h.isLt, u.isLt, v.isLt]
          rcases he' with rfl | ⟨_, _, rfl⟩ <;> exact ⟨hsrc_lt, by dsimp only; omega⟩
        · simp only [entryEdges, List.mem_cons, List.mem_map] at he'
          have hdst_lt : stateIdx (t.val + 1) h'.val h'.val < sinkIdx := by
            dsimp only [stateIdx, sinkIdx]
            have : h'.val * k + h'.val < k * k := by nlinarith [h'.isLt]
            have : (t.val + 1) * (k * k) + (h'.val * k + h'.val) < k * (k * k) := by nlinarith
            have hmul : k * (k * k) = k * k * k := by ring
            omega
          have hsrc_lt : stateIdx t.val h.val u.val < stateIdx (t.val + 1) h'.val h'.val := by
            dsimp only [stateIdx]; nlinarith [h.isLt, u.isLt, h'.isLt]
          rcases he' with rfl | ⟨_, _, rfl⟩ <;> exact ⟨hsrc_lt, by dsimp only; omega⟩
      · simp only [endEdges, hmem_flat] at hfin
        rcases hfin with ⟨h, _, u, _, he'⟩
        simp only [entryEdges, List.mem_cons, List.mem_map] at he'
        have hsrc_lt : stateIdx (k - 1) h.val u.val < sinkIdx := by
          dsimp only [stateIdx, sinkIdx]
          have hkk : h.val * k + u.val < k * k := by nlinarith [h.isLt, u.isLt]
          have hk_eq : k = (k - 1) + 1 := by omega
          have h1 : (k - 1) * (k * k) + (h.val * k + u.val) < k * (k * k) := by
            calc (k - 1) * (k * k) + (h.val * k + u.val)
                < (k - 1) * (k * k) + k * k := by omega
              _ = ((k - 1) + 1) * (k * k) := by ring
              _ = k * (k * k) := by rw [← hk_eq]
          have hmul : k * (k * k) = k * k * k := by ring
          omega
        rcases he' with rfl | ⟨_, _, rfl⟩ <;> exact ⟨hsrc_lt, by dsimp only; omega⟩ }

/-- Evaluate the affine-literal `k × k` matrix encoded in `detModPBP`. -/
def affineMatEval {F : Type} [CommRing F] {n m k : Nat}
    (constM : Fin k → Fin k → F) (lab : Fin m → Lit n) (linW : Fin k → Fin k → Fin m → F)
    (x : Assignment n) : Matrix (Fin k) (Fin k) F :=
  fun u v => constM u v + ∑ i : Fin m, if (lab i).eval x then linW u v i else 0

/-- Polynomial size bound of `detModPBP`: `≤ 3 * k ^ 4 * (m + 1) + 4`. -/
theorem detModPBP_size_le {F : Type} [CommRing F] {n m : Nat}
    (k : Nat) (hk : 1 ≤ k) (constM : Fin k → Fin k → F) (lab : Fin m → Lit n)
    (linW : Fin k → Fin k → Fin m → F) :
    (detModPBP k hk constM lab linW).size ≤ 3 * k ^ 4 * (m + 1) + 4 := by
  have hfb : ∀ {α β : Type} (l : List α) (f : α → List β) (B : Nat),
      (∀ a ∈ l, (f a).length ≤ B) → (l.map f).flatten.length ≤ l.length * B := by
    intro α β l f B hB
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have h1 := hB a List.mem_cons_self
        have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
        nlinarith
  dsimp only [ModPBP.size, detModPBP]
  simp only [List.length_append, List.length_map, List.length_finRange]
  have hmid :
      (((List.finRange (k - 1)).map fun t =>
        ((List.finRange k).map fun h =>
          ((List.finRange k).map fun u =>
            (((List.finRange k).filter fun v => h.val < v.val).map fun v =>
              (⟨1 + t.val * (k * k) + h.val * k + u.val,
                1 + (t.val + 1) * (k * k) + h.val * k + v.val, none, (-1) * constM u v⟩ :
                  ModPEdge F n) ::
              (List.finRange m).map fun i =>
                ⟨1 + t.val * (k * k) + h.val * k + u.val,
                 1 + (t.val + 1) * (k * k) + h.val * k + v.val, some (lab i), (-1) * linW u v i⟩).flatten ++
            (((List.finRange k).filter fun h' => h.val < h'.val).map fun h' =>
              (⟨1 + t.val * (k * k) + h.val * k + u.val,
                1 + (t.val + 1) * (k * k) + h'.val * k + h'.val, none, 1 * constM u h⟩ :
                  ModPEdge F n) ::
              (List.finRange m).map fun i =>
                ⟨1 + t.val * (k * k) + h.val * k + u.val,
                 1 + (t.val + 1) * (k * k) + h'.val * k + h'.val, some (lab i), 1 * linW u h i⟩).flatten
          ).flatten).flatten).flatten).length ≤ (k - 1) * (k * (k * (2 * k * (m + 1)))) := by
    refine le_trans (hfb _ _ (k * (k * (2 * k * (m + 1)))) fun t _ => ?_) (by simp)
    refine le_trans (hfb _ _ (k * (2 * k * (m + 1))) fun h _ => ?_) (by simp)
    refine le_trans (hfb _ _ (2 * k * (m + 1)) fun u _ => ?_) (by simp)
    rw [List.length_append]
    have h1 := hfb ((List.finRange k).filter fun v => h.val < v.val)
      (fun v => (⟨1 + t.val * (k * k) + h.val * k + u.val,
        1 + (t.val + 1) * (k * k) + h.val * k + v.val, none, (-1) * constM u v⟩ :
          ModPEdge F n) ::
        (List.finRange m).map fun i =>
          ⟨1 + t.val * (k * k) + h.val * k + u.val,
           1 + (t.val + 1) * (k * k) + h.val * k + v.val, some (lab i), (-1) * linW u v i⟩)
      (m + 1) (fun _ _ => by simp only [List.length_cons, List.length_map, List.length_finRange]; omega)
    have h2 := hfb ((List.finRange k).filter fun h' => h.val < h'.val)
      (fun h' => (⟨1 + t.val * (k * k) + h.val * k + u.val,
        1 + (t.val + 1) * (k * k) + h'.val * k + h'.val, none, 1 * constM u h⟩ :
          ModPEdge F n) ::
        (List.finRange m).map fun i =>
          ⟨1 + t.val * (k * k) + h.val * k + u.val,
           1 + (t.val + 1) * (k * k) + h'.val * k + h'.val, some (lab i), 1 * linW u h i⟩)
      (m + 1) (fun _ _ => by simp only [List.length_cons, List.length_map, List.length_finRange]; omega)
    have hf1 : ((List.finRange k).filter fun v => h.val < v.val).length ≤ k :=
      le_trans (List.length_filter_le _ _) (by simp)
    have hf2 : ((List.finRange k).filter fun h' => h.val < h'.val).length ≤ k :=
      le_trans (List.length_filter_le _ _) (by simp)
    nlinarith
  have hend :
      (((List.finRange k).map fun h =>
        ((List.finRange k).map fun u =>
          (⟨1 + (k - 1) * (k * k) + h.val * k + u.val, 1 + k * k * k, none, 1 * constM u h⟩ :
              ModPEdge F n) ::
          (List.finRange m).map fun i =>
            ⟨1 + (k - 1) * (k * k) + h.val * k + u.val, 1 + k * k * k, some (lab i),
              1 * linW u h i⟩).flatten).flatten).length ≤ k * (k * (m + 1)) :=
    le_trans (hfb _ _ (k * (m + 1)) fun h _ => le_trans (hfb _ _ (m + 1) fun _ _ => by simp) (by simp))
      (by simp)
  have htight : 2 * (k - 1) * k ^ 3 + k ^ 2 + k ^ 3 + k ≤ 3 * k ^ 4 := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2'
    · decide
    · have h1 : (k - 1) + 1 = k := by omega
      have h2 : 2 * (k - 1) * k ^ 3 + 2 * k ^ 3 = 2 * k ^ 4 := by
        calc 2 * (k - 1) * k ^ 3 + 2 * k ^ 3 = 2 * ((k - 1) + 1) * k ^ 3 := by ring
          _ = 2 * k * k ^ 3 := by rw [h1]
          _ = 2 * k ^ 4 := by ring
      have h3 : k ^ 2 + k ≤ k ^ 3 + k ^ 4 := by nlinarith
      nlinarith
  have hrew1 : (k - 1) * (k * (k * (2 * k * (m + 1)))) = 2 * (k - 1) * k ^ 3 * (m + 1) := by ring
  have hrew2 : k * (k * (m + 1)) = k ^ 2 * (m + 1) := by ring
  have hrew3 : k * k * k = k ^ 3 := by ring
  have hmul : (2 * (k - 1) * k ^ 3 + k ^ 2 + k ^ 3 + k) * (m + 1) ≤ 3 * k ^ 4 * (m + 1) :=
    Nat.mul_le_mul_right _ htight
  have hk3m : k ^ 3 + k ≤ (k ^ 3 + k) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  linarith [hmid, hend, hrew1, hrew2, hrew3, hmul, hk3m]

/-- Dynamic-programming clow-walk recurrence matching `detModPBP.pathCount` on any matrix `M`. -/
def clowDP {R : Type} [CommRing R] {k : Nat} (M : Matrix (Fin k) (Fin k) R) :
    Nat → Fin k → Fin k → R
  | 0, h, u => M u h
  | rem + 1, h, u =>
      (∑ v ∈ Finset.univ.filter (fun v : Fin k => h.val < v.val),
        (-M u v) * clowDP M rem h v) +
      (∑ h' ∈ Finset.univ.filter (fun h' : Fin k => h.val < h'.val),
        M u h * clowDP M rem h' h')

/-- Total clow-walk sum for a `k × k` matrix `M` (`k ≥ 1`). -/
def clowTotal {R : Type} [CommRing R] {k : Nat} (M : Matrix (Fin k) (Fin k) R) : R :=
  ∑ h : Fin k, clowDP M (k - 1) h h

private theorem detModPBP_evalVal_eq_clowTotal {F : Type} [CommRing F] {n m : Nat}
    (k : Nat) (hk : 1 ≤ k) (constM : Fin k → Fin k → F) (lab : Fin m → Lit n)
    (linW : Fin k → Fin k → Fin m → F) (x : Assignment n) :
    (detModPBP k hk constM lab linW).evalVal x =
      clowTotal (affineMatEval constM lab linW x) := by
  let B := detModPBP k hk constM lab linW
  let M := affineMatEval constM lab linW x
  let stateIdx (t h u : Nat) : Nat := 1 + t * (k * k) + h * k + u
  let sinkIdx : Nat := 1 + k * k * k
  let entryE (srcIdx dstIdx : Nat) (u v : Fin k) (sgn : F) : List (ModPEdge F n) :=
    ⟨srcIdx, dstIdx, none, sgn * constM u v⟩ ::
    (List.finRange m).map fun i => ⟨srcIdx, dstIdx, some (lab i), sgn * linW u v i⟩
  let startE : List (ModPEdge F n) :=
    (List.finRange k).map fun h => ⟨0, stateIdx 0 h.val h.val, none, 1⟩
  let midE : List (ModPEdge F n) :=
    ((List.finRange (k - 1)).map fun t =>
      ((List.finRange k).map fun h =>
        ((List.finRange k).map fun u =>
          (((List.finRange k).filter fun v => h.val < v.val).map fun v =>
            entryE (stateIdx t.val h.val u.val) (stateIdx (t.val + 1) h.val v.val) u v (-1)).flatten ++
          (((List.finRange k).filter fun h' => h.val < h'.val).map fun h' =>
            entryE (stateIdx t.val h.val u.val) (stateIdx (t.val + 1) h'.val h'.val) u h 1).flatten
        ).flatten).flatten).flatten
  let endE : List (ModPEdge F n) :=
    ((List.finRange k).map fun h =>
      ((List.finRange k).map fun u =>
        entryE (stateIdx (k - 1) h.val u.val) sinkIdx u h 1).flatten).flatten
  have hedges : B.edges = startE ++ midE ++ endE := rfl
  have hstate_inj : ∀ {t₁ t₂ h₁ h₂ u₁ u₂ : Nat},
      h₁ < k → u₁ < k → h₂ < k → u₂ < k →
      stateIdx t₁ h₁ u₁ = stateIdx t₂ h₂ u₂ → t₁ = t₂ ∧ h₁ = h₂ ∧ u₁ = u₂ := by
    intro t₁ t₂ h₁ h₂ u₁ u₂ hh1 hu1 hh2 hu2 heq
    dsimp only [stateIdx] at heq
    have hkk1 : h₁ * k + u₁ < k * k := by nlinarith
    have hkk2 : h₂ * k + u₂ < k * k := by nlinarith
    have ht : t₁ = t₂ := by
      have hdiv := congrArg (fun z => (z - 1) / (k * k)) heq
      have h1 : (1 + t₁ * (k * k) + h₁ * k + u₁ - 1) = (h₁ * k + u₁) + t₁ * (k * k) := by omega
      have h2 : (1 + t₂ * (k * k) + h₂ * k + u₂ - 1) = (h₂ * k + u₂) + t₂ * (k * k) := by omega
      rw [h1, h2, Nat.add_mul_div_right _ _ (by nlinarith), Nat.add_mul_div_right _ _ (by nlinarith),
        Nat.div_eq_of_lt hkk1, Nat.div_eq_of_lt hkk2, Nat.zero_add, Nat.zero_add] at hdiv
      exact hdiv
    subst ht
    have hhu : h₁ * k + u₁ = h₂ * k + u₂ := by omega
    have hh : h₁ = h₂ := by
      have hdiv := congrArg (fun z => z / k) hhu
      have h1 : h₁ * k + u₁ = u₁ + h₁ * k := by omega
      have h2 : h₂ * k + u₂ = u₂ + h₂ * k := by omega
      rw [h1, h2, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2, Nat.zero_add, Nat.zero_add] at hdiv
      exact hdiv
    subst hh; exact ⟨rfl, rfl, by omega⟩
  have hflat_sum : ∀ {α : Type} (l : List α) (g : α → List (ModPEdge F n)) (w : ModPEdge F n → F),
      ((l.map g).flatten.map w).sum = (l.map fun a => ((g a).map w).sum).sum := by
    intro α l g w
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
          List.sum_cons, ih]
  have hflat_zero : ∀ {α : Type} (l : List α) (g : α → List (ModPEdge F n)) (w : ModPEdge F n → F),
      (∀ a ∈ l, ((g a).map w).sum = 0) → ((l.map g).flatten.map w).sum = 0 := by
    intro α l g w h0; rw [hflat_sum, ← list_sum_map_zero l]; exact list_sum_map_congr l _ _ h0
  have hentry_sum : ∀ (srcIdx dstIdx : Nat) (u v : Fin k) (sgn : F) (val : Nat → F),
      ((entryE srcIdx dstIdx u v sgn).map fun e =>
        if e.src == srcIdx then e.evalWeight x * val e.dst else 0).sum = sgn * M u v * val dstIdx := by
    intro srcIdx dstIdx u v sgn val
    dsimp only [entryE]
    simp only [List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte, List.map_map]
    have htail : (((List.finRange m).map fun i =>
        (if (lab i).eval x then sgn * linW u v i else 0) * val dstIdx).sum) =
        sgn * (∑ i : Fin m, if (lab i).eval x then linW u v i else 0) * val dstIdx := by
      rw [Fin.sum_univ_def, ← list_sum_map_mul_left sgn, ← list_sum_map_mul_right (val dstIdx)]
      refine list_sum_map_congr (List.finRange m) _ _ fun i _ => ?_
      cases (lab i).eval x <;> simp [mul_assoc]
    have hmap : ((List.finRange m).map ((fun e : ModPEdge F n =>
        if e.src == srcIdx then e.evalWeight x * val e.dst else 0) ∘
        fun i => ⟨srcIdx, dstIdx, some (lab i), sgn * linW u v i⟩)).sum =
        ((List.finRange m).map fun i =>
          (if (lab i).eval x then sgn * linW u v i else 0) * val dstIdx).sum :=
      list_sum_map_congr (List.finRange m) _ _ fun i _ => by
        simp [Function.comp_apply, ModPEdge.evalWeight]
    rw [hmap, htail]; dsimp only [M, affineMatEval, ModPEdge.evalWeight]; ring
  have hentry_ne : ∀ {srcIdx src' dstIdx : Nat} (hne : srcIdx ≠ src')
      (u v : Fin k) (sgn : F) (val : Nat → F),
      ((entryE srcIdx dstIdx u v sgn).map fun e =>
        if e.src == src' then e.evalWeight x * val e.dst else 0).sum = 0 := by
    intro srcIdx src' dstIdx hne u v sgn val
    have hbf : (srcIdx == src') = false := beq_false_of_ne hne
    dsimp only [entryE]
    simp only [List.map_cons, List.sum_cons, hbf, Bool.false_eq_true, ↓reduceIte, zero_add,
      List.map_map]
    trans ((List.finRange m).map fun _ => (0 : F)).sum
    · exact list_sum_map_congr (List.finRange m) _ _ fun i _ => by
        simp only [Function.comp_apply, hbf, Bool.false_eq_true, ↓reduceIte]
    · exact list_sum_map_zero (List.finRange m)
  -- Evaluate `B.pathCount` directly by backward induction on `rem < k`.
  have hdp : ∀ rem, rem < k → ∀ (h u : Fin k),
      B.pathCount x (stateIdx (k - 1 - rem) h.val u.val) = clowDP M rem h u := by
    intro rem
    induction rem with
    | zero =>
        intro _ h u
        rw [Nat.sub_zero]
        have hne_sink : stateIdx (k - 1) h.val u.val ≠ B.verts - 1 := by
          dsimp only [B, detModPBP, stateIdx, sinkIdx]
          have hkk : h.val * k + u.val < k * k := by nlinarith [h.isLt, u.isLt]
          have hk_eq : k = (k - 1) + 1 := by omega
          have h1 : (k - 1) * (k * k) + (h.val * k + u.val) < k * (k * k) := by
            calc (k - 1) * (k * k) + (h.val * k + u.val) < (k - 1) * (k * k) + k * k := by omega
              _ = ((k - 1) + 1) * (k * k) := by ring
              _ = k * (k * k) := by rw [← hk_eq]
          have hmul : k * (k * k) = k * k * k := by ring
          omega
        rw [B.pathCount_ne_sink x hne_sink, hedges]
        simp only [List.map_append, List.sum_append]
        have hz1 : (startE.map fun e =>
            if e.src == stateIdx (k - 1) h.val u.val then
              e.evalWeight x * B.pathCount x e.dst else 0).sum = 0 := by
          dsimp only [startE]; rw [List.map_map]
          trans ((List.finRange k).map fun _ => (0 : F)).sum
          · exact list_sum_map_congr (List.finRange k) _ _ fun _ _ => by
              simp only [Function.comp_apply,
                beq_false_of_ne (by dsimp [stateIdx]; omega : 0 ≠ stateIdx (k - 1) h.val u.val),
                Bool.false_eq_true, ↓reduceIte]
          · exact list_sum_map_zero (List.finRange k)
        have hz2 : (midE.map fun e =>
            if e.src == stateIdx (k - 1) h.val u.val then
              e.evalWeight x * B.pathCount x e.dst else 0).sum = 0 :=
          hflat_zero _ _ _ fun t _ => hflat_zero _ _ _ fun h0 _ => hflat_zero _ _ _ fun u0 _ => by
            rw [List.map_append, List.sum_append]
            have hne : stateIdx t.val h0.val u0.val ≠ stateIdx (k - 1) h.val u.val := fun heq => by
              have := (hstate_inj h0.isLt u0.isLt h.isLt u.isLt heq).1; omega
            rw [hflat_zero _ _ _ fun v _ => hentry_ne hne u0 v (-1) _,
              hflat_zero _ _ _ fun h' _ => hentry_ne hne u0 h0 1 _, add_zero]
        rw [hz1, hz2, zero_add, zero_add]
        dsimp only [endE]
        rw [hflat_sum, ← Fin.sum_univ_def, Finset.sum_eq_single h]
        · rw [hflat_sum, ← Fin.sum_univ_def, Finset.sum_eq_single u]
          · rw [hentry_sum]
            have hs : B.pathCount x sinkIdx = 1 := B.pathCount_sink x
            rw [hs]; simp [clowDP]
          · intro u0 _ hne
            exact hentry_ne
              (fun heq => hne (Fin.ext (hstate_inj h.isLt u0.isLt h.isLt u.isLt heq).2.2)) u0 h 1 _
          · intro hm; exact absurd (Finset.mem_univ u) hm
        · intro h0 _ hne; exact hflat_zero _ _ _ fun u0 _ =>
            hentry_ne (fun heq => hne (Fin.ext (hstate_inj h0.isLt u0.isLt h.isLt u.isLt heq).2.1)) u0 h0 1 _
        · intro hm; exact absurd (Finset.mem_univ h) hm
    | succ rem ih =>
        intro hrem h u
        let t0 : Fin (k - 1) := ⟨k - 1 - (rem + 1), by omega⟩
        have ht0_succ : t0.val + 1 = k - 1 - rem := by dsimp [t0]; omega
        have hne_sink : stateIdx t0.val h.val u.val ≠ B.verts - 1 := by
          dsimp only [B, detModPBP, stateIdx, sinkIdx]
          have hkk : h.val * k + u.val < k * k := by nlinarith [h.isLt, u.isLt]
          have ht0 : t0.val + 1 ≤ k := by have := t0.isLt; omega
          have h1 : t0.val * (k * k) + (h.val * k + u.val) < k * (k * k) := by nlinarith
          have hmul : k * (k * k) = k * k * k := by ring
          omega
        change B.pathCount x (stateIdx t0.val h.val u.val) = clowDP M (rem + 1) h u
        rw [B.pathCount_ne_sink x hne_sink, hedges]
        simp only [List.map_append, List.sum_append]
        have hz1 : (startE.map fun e =>
            if e.src == stateIdx t0.val h.val u.val then
              e.evalWeight x * B.pathCount x e.dst else 0).sum = 0 := by
          dsimp only [startE]; rw [List.map_map]
          trans ((List.finRange k).map fun _ => (0 : F)).sum
          · exact list_sum_map_congr (List.finRange k) _ _ fun _ _ => by
              simp only [Function.comp_apply,
                beq_false_of_ne (by dsimp [stateIdx]; omega : 0 ≠ stateIdx t0.val h.val u.val),
                Bool.false_eq_true, ↓reduceIte]
          · exact list_sum_map_zero (List.finRange k)
        have hz3 : (endE.map fun e =>
            if e.src == stateIdx t0.val h.val u.val then
              e.evalWeight x * B.pathCount x e.dst else 0).sum = 0 :=
          hflat_zero _ _ _ fun h0 _ => hflat_zero _ _ _ fun u0 _ =>
            hentry_ne (fun heq => by have := (hstate_inj h0.isLt u0.isLt h.isLt u.isLt heq).1; omega) u0 h0 1 _
        rw [hz1, hz3, zero_add, add_zero]
        dsimp only [midE]
        rw [hflat_sum, ← Fin.sum_univ_def, Finset.sum_eq_single t0]
        · rw [hflat_sum, ← Fin.sum_univ_def, Finset.sum_eq_single h]
          · rw [hflat_sum, ← Fin.sum_univ_def, Finset.sum_eq_single u]
            · rw [List.map_append, List.sum_append, hflat_sum, hflat_sum]
              dsimp only [clowDP]; congr 1
              · rw [← List.sum_toFinset _ ((List.nodup_finRange k).filter _)]
                have hfs : ((List.finRange k).filter fun v => decide (h.val < v.val)).toFinset =
                    Finset.univ.filter (fun v : Fin k => h.val < v.val) := by ext v; simp
                rw [hfs]; refine Finset.sum_congr rfl fun v _ => ?_
                rw [hentry_sum, ht0_succ, ih (by omega) h v]; ring
              · rw [← List.sum_toFinset _ ((List.nodup_finRange k).filter _)]
                have hfs : ((List.finRange k).filter fun h' => decide (h.val < h'.val)).toFinset =
                    Finset.univ.filter (fun h' : Fin k => h.val < h'.val) := by ext h'; simp
                rw [hfs]; refine Finset.sum_congr rfl fun h' _ => ?_
                rw [hentry_sum, ht0_succ, ih (by omega) h' h']; ring
            · intro u0 _ hne; rw [List.map_append, List.sum_append]
              have hne' : stateIdx t0.val h.val u0.val ≠ stateIdx t0.val h.val u.val :=
                fun heq => hne (Fin.ext (hstate_inj h.isLt u0.isLt h.isLt u.isLt heq).2.2)
              rw [hflat_zero _ _ _ fun v _ => hentry_ne hne' u0 v (-1) _,
                hflat_zero _ _ _ fun h' _ => hentry_ne hne' u0 h 1 _, add_zero]
            · intro hm; exact absurd (Finset.mem_univ u) hm
          · intro h0 _ hne; exact hflat_zero _ _ _ fun u0 _ => by
              rw [List.map_append, List.sum_append]
              have hne' : stateIdx t0.val h0.val u0.val ≠ stateIdx t0.val h.val u.val :=
                fun heq => hne (Fin.ext (hstate_inj h0.isLt u0.isLt h.isLt u.isLt heq).2.1)
              rw [hflat_zero _ _ _ fun v _ => hentry_ne hne' u0 v (-1) _,
                hflat_zero _ _ _ fun h' _ => hentry_ne hne' u0 h0 1 _, add_zero]
          · intro hm; exact absurd (Finset.mem_univ h) hm
        · intro t _ hne; exact hflat_zero _ _ _ fun h0 _ => hflat_zero _ _ _ fun u0 _ => by
            rw [List.map_append, List.sum_append]
            have hne' : stateIdx t.val h0.val u0.val ≠ stateIdx t0.val h.val u.val :=
              fun heq => hne (Fin.ext (hstate_inj h0.isLt u0.isLt h.isLt u.isLt heq).1)
            rw [hflat_zero _ _ _ fun v _ => hentry_ne hne' u0 v (-1) _,
              hflat_zero _ _ _ fun h' _ => hentry_ne hne' u0 h0 1 _, add_zero]
        · intro hm; exact absurd (Finset.mem_univ t0) hm
  -- Evaluate at source `0`.
  dsimp only [ModPBP.evalVal]
  have h0ne : (0 : Nat) ≠ B.verts - 1 := by
    dsimp only [B, detModPBP, sinkIdx]
    have h1 : 1 ≤ k * k := by nlinarith
    have h2 : 1 ≤ k * k * k := by nlinarith
    omega
  rw [B.pathCount_ne_sink x h0ne, hedges]
  simp only [List.map_append, List.sum_append]
  have hz2 : (midE.map fun e =>
      if e.src == 0 then e.evalWeight x * B.pathCount x e.dst else 0).sum = 0 :=
    hflat_zero _ _ _ fun t _ => hflat_zero _ _ _ fun h0 _ => hflat_zero _ _ _ fun u0 _ => by
      rw [List.map_append, List.sum_append]
      have hne : stateIdx t.val h0.val u0.val ≠ 0 := by dsimp [stateIdx]; omega
      rw [hflat_zero _ _ _ fun v _ => hentry_ne hne u0 v (-1) _,
        hflat_zero _ _ _ fun h' _ => hentry_ne hne u0 h0 1 _, add_zero]
  have hz3 : (endE.map fun e =>
      if e.src == 0 then e.evalWeight x * B.pathCount x e.dst else 0).sum = 0 :=
    hflat_zero _ _ _ fun h0 _ => hflat_zero _ _ _ fun u0 _ =>
      hentry_ne (by dsimp [stateIdx]; omega) u0 h0 1 _
  rw [hz2, hz3, add_zero, add_zero]
  dsimp only [startE]; rw [List.map_map]
  dsimp only [clowTotal]; rw [Fin.sum_univ_def]
  refine list_sum_map_congr (List.finRange k) _ _ fun h _ => ?_
  have h1 := hdp (k - 1) (by omega) h h
  rw [Nat.sub_self] at h1
  simpa [Function.comp_apply, ModPEdge.evalWeight] using h1

/-! ### Samuelson–Berkowitz `PowerSeries` Proof of `clowTotal hk M = M.det` -/

private def clowStepSum {R : Type} [CommRing R] {k : Nat}
    (M : Matrix (Fin k) (Fin k) R) (h : Fin k) : Nat → Fin k → R
  | 0, u => M u h
  | j + 1, u =>
      ∑ v ∈ Finset.univ.filter (fun v : Fin k => h.val < v.val), (-M u v) * clowStepSum M h j v

private def clowSuffixTotal {R : Type} [CommRing R] {k : Nat}
    (M : Matrix (Fin k) (Fin k) R) (s : Nat) : Nat → R
  | 0 => 1
  | r + 1 => ∑ h ∈ Finset.univ.filter (fun h : Fin k => s ≤ h.val), clowDP M r h h

private theorem clowDP_eq_stepSum_conv {R : Type} [CommRing R] {k : Nat}
    (M : Matrix (Fin k) (Fin k) R) :
    ∀ (rem : Nat) (h u : Fin k),
      clowDP M rem h u =
        ∑ j ∈ Finset.range (rem + 1),
          clowStepSum M h j u * clowSuffixTotal M (h.val + 1) (rem - j) := by
  intro rem
  induction rem with
  | zero => intro h u; simp [clowDP, clowStepSum, clowSuffixTotal]
  | succ rem ih =>
      intro h u
      dsimp only [clowDP]; rw [Finset.sum_range_succ']
      have h0 : clowStepSum M h 0 u * clowSuffixTotal M (h.val + 1) (rem + 1 - 0) =
          ∑ h' ∈ Finset.univ.filter (fun h' : Fin k => h.val < h'.val),
            M u h * clowDP M rem h' h' := by
        simp only [Nat.sub_zero, clowStepSum, clowSuffixTotal, Finset.mul_sum]
        exact Finset.sum_congr
          (by ext h'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          fun _ _ => rfl
      rw [h0]; congr 1
      have h1 : (∑ v ∈ Finset.univ.filter (fun v : Fin k => h.val < v.val),
          (-M u v) * clowDP M rem h v) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin k => h.val < v.val),
            ∑ j ∈ Finset.range (rem + 1),
              ((-M u v) * clowStepSum M h j v) * clowSuffixTotal M (h.val + 1) (rem - j) :=
        Finset.sum_congr rfl fun v _ => by
          rw [ih h v, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [Nat.succ_sub_succ_eq_sub, clowStepSum, Finset.sum_mul]

private def tailSubmat {R : Type} [CommRing R] {k : Nat}
    (M : Matrix (Fin k) (Fin k) R) (s : Nat) (hs : s ≤ k) :
    Matrix (Fin (k - s)) (Fin (k - s)) R :=
  fun i j => M ⟨s + i.val, by omega⟩ ⟨s + j.val, by omega⟩

private theorem clowStepSum_eq_pow {R : Type} [CommRing R] {k : Nat}
    (M : Matrix (Fin k) (Fin k) R) (h : Fin k) :
    ∀ (j : Nat) (u : Fin k),
      clowStepSum M h j u =
        match j with
        | 0 => M u h
        | j' + 1 =>
            (-1 : R) ^ (j' + 1) *
              ∑ v : Fin (k - (h.val + 1)),
                ∑ w : Fin (k - (h.val + 1)),
                  M u ⟨h.val + 1 + v.val, by omega⟩ *
                  ((tailSubmat M (h.val + 1) (by omega)) ^ j') v w *
                  M ⟨h.val + 1 + w.val, by omega⟩ h := by
  intro j
  induction j with
  | zero => intro u; rfl
  | succ j ih =>
      intro u; dsimp only [clowStepSum]
      have hfilt : ∀ (g : Fin k → R),
          (∑ v ∈ Finset.univ.filter (fun v : Fin k => h.val < v.val), g v) =
          ∑ v : Fin (k - (h.val + 1)), g ⟨h.val + 1 + v.val, by omega⟩ := fun g =>
        Finset.sum_bij (fun v hv => ⟨v.val - (h.val + 1), by have := (Finset.mem_filter.mp hv).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun v₁ hv₁ v₂ hv₂ heq => by
            have := (Finset.mem_filter.mp hv₁).2; have := (Finset.mem_filter.mp hv₂).2
            have hval : v₁.val - (h.val + 1) = v₂.val - (h.val + 1) := congrArg Fin.val heq
            exact Fin.ext (by omega))
          (fun b _ => ⟨⟨h.val + 1 + b.val, by omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext; simp⟩)
          (fun v hv => by
            have := (Finset.mem_filter.mp hv).2; congr 1
            exact Fin.ext (by dsimp only; omega))
      rw [hfilt]
      cases j with
      | zero =>
          simp only [ih, pow_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single v]
          · simp [Matrix.one_apply_eq]
          · intro w _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
          · intro hm; exact absurd (Finset.mem_univ v) hm
      | succ j' =>
          have hstep : ∀ v : Fin (k - (h.val + 1)),
              (-M u ⟨h.val + 1 + v.val, by omega⟩) *
                clowStepSum M h (j' + 1) ⟨h.val + 1 + v.val, by omega⟩ =
              (-1 : R) ^ (j' + 2) *
                ∑ w : Fin (k - (h.val + 1)),
                  M u ⟨h.val + 1 + v.val, by omega⟩ *
                  ((tailSubmat M (h.val + 1) (by omega)) ^ (j' + 1)) v w *
                  M ⟨h.val + 1 + w.val, by omega⟩ h := by
            intro v
            rw [ih ⟨h.val + 1 + v.val, by omega⟩]
            let T := tailSubmat M (h.val + 1) (by omega)
            change (-M u ⟨h.val + 1 + v.val, by omega⟩) *
              ((-1 : R) ^ (j' + 1) * ∑ x : Fin (k - (h.val + 1)), ∑ w : Fin (k - (h.val + 1)),
                T v x * (T ^ j') x w * M ⟨h.val + 1 + w.val, by omega⟩ h) =
              (-1 : R) ^ (j' + 2) * ∑ w : Fin (k - (h.val + 1)),
                M u ⟨h.val + 1 + v.val, by omega⟩ * ((T ^ (j' + 1)) v w) *
                M ⟨h.val + 1 + w.val, by omega⟩ h
            rw [Finset.mul_sum, Finset.mul_sum]
            have h1 : ∀ x : Fin (k - (h.val + 1)),
                (-M u ⟨h.val + 1 + v.val, by omega⟩) * ((-1 : R) ^ (j' + 1) *
                  ∑ w : Fin (k - (h.val + 1)),
                    T v x * (T ^ j') x w * M ⟨h.val + 1 + w.val, by omega⟩ h) =
                ∑ w : Fin (k - (h.val + 1)),
                  (-1 : R) ^ (j' + 2) *
                    (M u ⟨h.val + 1 + v.val, by omega⟩ * (T v x * (T ^ j') x w) *
                      M ⟨h.val + 1 + w.val, by omega⟩ h) := fun x => by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by rw [pow_succ']; ring
            simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [pow_succ' T j', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          simp_rw [hstep, ← Finset.mul_sum]

private noncomputable def invOneSubX {R : Type} [CommRing R] {m : Nat} (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) (PowerSeries R) :=
  fun i j => PowerSeries.mk fun n => (A ^ n) i j

private noncomputable def oneSubXMat {R : Type} [CommRing R] {m : Nat} (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) (PowerSeries R) :=
  fun i j =>
    (if i = j then (1 : PowerSeries R) else 0) - PowerSeries.X * PowerSeries.C (A i j)

private theorem invOneSubX_mul_oneSubXMat {R : Type} [CommRing R] {m : Nat}
    (A : Matrix (Fin m) (Fin m) R) :
    invOneSubX A * oneSubXMat A = 1 := by
  ext i j n
  rw [Matrix.mul_apply, map_sum]
  cases n with
  | zero =>
      have h1 : ∀ w : Fin m,
          PowerSeries.coeff 0 (invOneSubX A i w * oneSubXMat A w j) =
          if w = j then (if i = w then (1 : R) else 0) else 0 := fun w => by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        dsimp only [oneSubXMat, invOneSubX]
        rw [map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero,
          PowerSeries.constantCoeff_mk, pow_zero]
        by_cases hwj : w = j <;> simp [hwj, Matrix.one_apply]
      simp_rw [h1]
      rw [Finset.sum_eq_single j]
      · by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      · intro w _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
  | succ n =>
      have h1 : ∀ w : Fin m,
          PowerSeries.coeff (n + 1) (invOneSubX A i w * oneSubXMat A w j) =
          (if w = j then (A ^ (n + 1)) i w else 0) - (A ^ n) i w * A w j := fun w => by
        dsimp only [oneSubXMat, invOneSubX]; rw [mul_sub, map_sub]; congr 1
        · by_cases hwj : w = j <;> simp [hwj]
        · rw [mul_comm PowerSeries.X (PowerSeries.C (A w j)), ← mul_assoc,
            mul_comm (_ * PowerSeries.C (A w j)) PowerSeries.X,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
      simp_rw [h1]; rw [Finset.sum_sub_distrib]
      have hleft : (∑ w : Fin m, if w = j then (A ^ (n + 1)) i w else 0) = (A ^ (n + 1)) i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro w _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hright : (∑ w : Fin m, (A ^ n) i w * A w j) = (A ^ (n + 1)) i j := by
        rw [pow_succ, Matrix.mul_apply]
      rw [hleft, hright, sub_self]
      by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hij]

private theorem det_oneSubXMat_succ {R : Type} [CommRing R] {m : Nat}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    let a : R := A 0 0
    let row : Fin m → R := fun j => A 0 j.succ
    let col : Fin m → R := fun i => A i.succ 0
    let B : Matrix (Fin m) (Fin m) R := fun i j => A i.succ j.succ
    let schur : PowerSeries R :=
      1 - PowerSeries.X * PowerSeries.C a -
        PowerSeries.X * PowerSeries.X *
          (∑ v : Fin m, ∑ w : Fin m,
            PowerSeries.C (row v) * invOneSubX B v w * PowerSeries.C (col w))
    (oneSubXMat A).det = schur * (oneSubXMat B).det := by
  intro a row col B schur
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := fun s => match s with | .inl _ => 0 | .inr i => i.succ
      invFun := fun i => if h : i.val = 0 then .inl 0 else .inr ⟨i.val - 1, by omega⟩
      left_inv := fun s => by cases s with | inl z => fin_cases z; simp | inr i => simp [Fin.succ]
      right_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h]; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; apply Fin.ext; simp only [Fin.val_succ]; omega }
  let Mblk : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) (PowerSeries R) :=
    Matrix.reindex e.symm e.symm (oneSubXMat A)
  have hdet_eq : (oneSubXMat A).det = Mblk.det :=
    (Matrix.det_reindex_self e.symm (oneSubXMat A)).symm
  let rM : Matrix (Fin 1) (Fin m) (PowerSeries R) := fun _ j => PowerSeries.X * PowerSeries.C (row j)
  let cM : Matrix (Fin m) (Fin 1) (PowerSeries R) := fun i _ => PowerSeries.X * PowerSeries.C (col i)
  let A11 : Matrix (Fin 1) (Fin 1) (PowerSeries R) := fun _ _ => 1 - PowerSeries.X * PowerSeries.C a
  let S11 : Matrix (Fin 1) (Fin 1) (PowerSeries R) := fun _ _ => schur
  let L : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) (PowerSeries R) :=
    Matrix.fromBlocks 1 (rM * invOneSubX B) 0 1
  have hLdet : L.det = 1 := by
    dsimp [L]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hMblk : Mblk = Matrix.fromBlocks A11 (-rM) (-cM) (oneSubXMat B) := by
    apply Matrix.ext; intro i j
    cases i with
    | inl i0 =>
        fin_cases i0
        cases j with
        | inl j0 =>
            fin_cases j0
            simp [Mblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, e,
              oneSubXMat, A11, a]
        | inr j1 =>
            rw [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
            simp [Mblk, Matrix.reindex_apply, Matrix.submatrix_apply, e, oneSubXMat, rM, row,
              (Fin.succ_ne_zero j1).symm]
    | inr i1 =>
        cases j with
        | inl j0 =>
            fin_cases j0
            rw [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
            simp [Mblk, Matrix.reindex_apply, Matrix.submatrix_apply, e, oneSubXMat, cM, col,
              Fin.succ_ne_zero i1]
        | inr j1 =>
            simp [Mblk, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, e,
              oneSubXMat, B, Fin.succ_inj]
  have hprod : L * Mblk = Matrix.fromBlocks S11 0 (-cM) (oneSubXMat B) := by
    rw [hMblk]; dsimp only [L]; rw [Matrix.fromBlocks_multiply]; congr 1
    · rw [Matrix.one_mul, Matrix.mul_neg]
      apply Matrix.ext; intro i0 j0; fin_cases i0; fin_cases j0
      rw [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      dsimp only [A11, S11, rM, cM, schur]
      have hsum : (∑ w : Fin m, (∑ v : Fin m, PowerSeries.X * PowerSeries.C (row v) * invOneSubX B v w) *
          (PowerSeries.X * PowerSeries.C (col w))) =
          PowerSeries.X * PowerSeries.X *
            ∑ v : Fin m, ∑ w : Fin m,
              PowerSeries.C (row v) * invOneSubX B v w * PowerSeries.C (col w) := by
        rw [Finset.mul_sum]
        have h1 : ∀ w : Fin m,
            (∑ v : Fin m, PowerSeries.X * PowerSeries.C (row v) * invOneSubX B v w) *
              (PowerSeries.X * PowerSeries.C (col w)) =
            ∑ v : Fin m,
              PowerSeries.X * PowerSeries.X *
                (PowerSeries.C (row v) * invOneSubX B v w * PowerSeries.C (col w)) := fun w => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
        simp_rw [h1]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      rw [hsum]; ring
    · rw [Matrix.one_mul, Matrix.mul_assoc, invOneSubX_mul_oneSubXMat B, Matrix.mul_one, neg_add_cancel]
    · simp
    · simp
  have hdet_mul := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one] at hdet_mul
  rw [hdet_eq, hdet_mul]

private theorem coeff_det_oneSubXMat_eq_clowSuffix {R : Type} [CommRing R] {k : Nat}
    (M : Matrix (Fin k) (Fin k) R) :
    ∀ (d : Nat) (s : Nat) (hs : s ≤ k), k - s = d →
      ∀ r : Nat,
        PowerSeries.coeff r (oneSubXMat (tailSubmat M s hs)).det =
          (-1 : R) ^ r * clowSuffixTotal M s r := by
  intro d
  induction d with
  | zero =>
      intro s hs hks r
      have hseq : s = k := by omega
      have hdet1 : (oneSubXMat (tailSubmat M s hs)).det = 1 :=
        Matrix.det_eq_one_of_card_eq_zero (by simp [hks])
      rw [hdet1]
      cases r with
      | zero => simp [clowSuffixTotal]
      | succ r' =>
          simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, clowSuffixTotal]
          have hempty : Finset.univ.filter (fun h : Fin k => s ≤ h.val) = ∅ := by
            ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hempty, Finset.sum_empty, mul_zero]
  | succ d ih =>
      intro s hs hks r
      have hslt : s < k := by omega
      let h0 : Fin k := ⟨s, hslt⟩
      let e : Fin (d + 1) ≃ Fin (k - s) := finCongr hks.symm
      let A : Matrix (Fin (d + 1)) (Fin (d + 1)) R := Matrix.reindex e.symm e.symm (tailSubmat M s hs)
      have hdetA : (oneSubXMat (tailSubmat M s hs)).det = (oneSubXMat A).det := by
        have hre : oneSubXMat A = Matrix.reindex e.symm e.symm (oneSubXMat (tailSubmat M s hs)) := by
          ext i j; simp [oneSubXMat, A, Matrix.reindex_apply]
        rw [hre, Matrix.det_reindex_self]
      rw [hdetA, det_oneSubXMat_succ A]
      let B : Matrix (Fin d) (Fin d) R := fun i j => A i.succ j.succ
      let eB : Fin d ≃ Fin (k - (s + 1)) := finCongr (by omega)
      have hB_eq : B = Matrix.reindex eB.symm eB.symm (tailSubmat M (s + 1) (by omega)) := by
        ext i j
        simp only [B, A, tailSubmat, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, e, eB, finCongr_apply]
        congr 1 <;> apply Fin.ext <;> simp only [Fin.val_cast, Fin.val_succ] <;> omega
      have hdetB : ∀ t : Nat,
          PowerSeries.coeff t (oneSubXMat B).det = (-1 : R) ^ t * clowSuffixTotal M (s + 1) t := fun t => by
        have hre : oneSubXMat B =
            Matrix.reindex eB.symm eB.symm (oneSubXMat (tailSubmat M (s + 1) (by omega))) := by
          rw [hB_eq]; ext i j; simp [oneSubXMat, Matrix.reindex_apply]
        rw [hre, Matrix.det_reindex_self]
        exact ih (s + 1) (by omega) (by omega) t
      let schur : PowerSeries R :=
        1 - PowerSeries.X * PowerSeries.C (A 0 0) -
          PowerSeries.X * PowerSeries.X *
            (∑ v : Fin d, ∑ w : Fin d,
              PowerSeries.C (A 0 v.succ) * invOneSubX B v w * PowerSeries.C (A w.succ 0))
      have hschur_coeff : ∀ j : Nat,
          PowerSeries.coeff j schur =
            match j with
            | 0 => 1
            | j' + 1 => -((-1 : R) ^ j' * clowStepSum M h0 j' h0) := by
        intro j
        cases j with
        | zero => dsimp [schur]; rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp
        | succ j' =>
            cases j' with
            | zero =>
                dsimp only [schur]
                rw [map_sub, map_sub, mul_assoc, PowerSeries.coeff_one,
                  PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
                simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff,
                  PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X, zero_mul,
                  sub_zero, zero_sub, pow_zero, one_mul, clowStepSum]
                congr 1
            | succ j'' =>
                dsimp only [schur]
                rw [map_sub, map_sub, PowerSeries.coeff_one]
                simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_succ_X_mul,
                  PowerSeries.coeff_C, sub_zero, zero_sub]
                rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, map_sum]
                simp_rw [map_sum, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul]
                dsimp only [invOneSubX]; simp_rw [PowerSeries.coeff_mk]
                rw [clowStepSum_eq_pow M h0 (j'' + 1) h0]
                have hpow : -((-1 : R) ^ (j'' + 1) * (-1 : R) ^ (j'' + 1)) = -1 := by
                  rw [← mul_pow]; norm_num
                have heq_sum :
                    (∑ v : Fin d, ∑ w : Fin d, A 0 v.succ * (B ^ j'') v w * A w.succ 0) =
                    ∑ v : Fin (k - (h0.val + 1)), ∑ w : Fin (k - (h0.val + 1)),
                      M h0 ⟨h0.val + 1 + v.val, by omega⟩ *
                      ((tailSubmat M (h0.val + 1) (by omega)) ^ j'') v w *
                      M ⟨h0.val + 1 + w.val, by omega⟩ h0 := by
                  have hBpow : ∀ v w : Fin d,
                      (B ^ j'') v w = ((tailSubmat M (s + 1) (by omega)) ^ j'') (eB v) (eB w) := by
                    have hBm : B ^ j'' =
                        Matrix.reindex eB.symm eB.symm ((tailSubmat M (s + 1) (by omega)) ^ j'') := by
                      rw [hB_eq]; exact ((Matrix.reindexAlgEquiv R _ eB.symm).map_pow _ j'').symm
                    intro v w; rw [hBm, Matrix.reindex_apply, Equiv.symm_symm]; rfl
                  rw [← Equiv.sum_comp eB]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [← Equiv.sum_comp eB]
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [hBpow v w]
                  have hh0 : h0.val = s := rfl
                  have hAv : A 0 v.succ = M h0 ⟨h0.val + 1 + (eB v).val, by omega⟩ := by
                    simp only [A, tailSubmat, Matrix.reindex_apply, Matrix.submatrix_apply,
                      Equiv.symm_symm, e, eB, finCongr_apply, h0]
                    congr 1; apply Fin.ext; simp only [Fin.val_cast, Fin.val_succ]; omega
                  have hAw : A w.succ 0 = M ⟨h0.val + 1 + (eB w).val, by omega⟩ h0 := by
                    simp only [A, tailSubmat, Matrix.reindex_apply, Matrix.submatrix_apply,
                      Equiv.symm_symm, e, eB, finCongr_apply, h0]
                    congr 1; apply Fin.ext; simp only [Fin.val_cast, Fin.val_succ]; omega
                  rw [hAv, hAw]
                rw [heq_sum]
                calc -(∑ v : Fin (k - (h0.val + 1)), ∑ w : Fin (k - (h0.val + 1)),
                      M h0 ⟨h0.val + 1 + v.val, by omega⟩ *
                      ((tailSubmat M (h0.val + 1) (by omega)) ^ j'') v w *
                      M ⟨h0.val + 1 + w.val, by omega⟩ h0)
                    = (-((-1 : R) ^ (j'' + 1) * (-1 : R) ^ (j'' + 1))) *
                        (∑ v : Fin (k - (h0.val + 1)), ∑ w : Fin (k - (h0.val + 1)),
                          M h0 ⟨h0.val + 1 + v.val, by omega⟩ *
                          ((tailSubmat M (h0.val + 1) (by omega)) ^ j'') v w *
                          M ⟨h0.val + 1 + w.val, by omega⟩ h0) := by rw [hpow, neg_one_mul]
                  _ = _ := by ring
      change PowerSeries.coeff r (schur * (oneSubXMat B).det) = (-1 : R) ^ r * clowSuffixTotal M s r
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a schur * PowerSeries.coeff b (oneSubXMat B).det) r]
      cases r with
      | zero => simp [hschur_coeff, hdetB, clowSuffixTotal]
      | succ r' =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, hschur_coeff, one_mul, hdetB, Nat.succ_sub_succ_eq_sub]
          have htail :
              (∑ j ∈ Finset.range (r' + 1),
                -((-1 : R) ^ j * clowStepSum M h0 j h0) *
                  ((-1 : R) ^ (r' - j) * clowSuffixTotal M (s + 1) (r' - j))) =
              (-1 : R) ^ (r' + 1) * clowDP M r' h0 h0 := by
            rw [clowDP_eq_stepSum_conv M r' h0 h0, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjle : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hpow : -((-1 : R) ^ j * (-1 : R) ^ (r' - j)) = (-1 : R) ^ (r' + 1) := by
              rw [← pow_add, Nat.add_sub_of_le hjle, pow_succ']; ring
            change -((-1 : R) ^ j * clowStepSum M h0 j h0) *
                ((-1 : R) ^ (r' - j) * clowSuffixTotal M (s + 1) (r' - j)) = _
            calc -((-1 : R) ^ j * clowStepSum M h0 j h0) *
                  ((-1 : R) ^ (r' - j) * clowSuffixTotal M (s + 1) (r' - j))
                = (-((-1 : R) ^ j * (-1 : R) ^ (r' - j))) *
                    (clowStepSum M h0 j h0 * clowSuffixTotal M (s + 1) (r' - j)) := by ring
              _ = (-1 : R) ^ (r' + 1) *
                    (clowStepSum M h0 j h0 * clowSuffixTotal M (s + 1) (r' - j)) := by rw [hpow]
          rw [htail, ← mul_add]; congr 1
          dsimp only [clowSuffixTotal]
          have hsplit : Finset.univ.filter (fun h : Fin k => s ≤ h.val) =
              insert h0 (Finset.univ.filter (fun h : Fin k => s + 1 ≤ h.val)) := by
            ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun hle => if heq : h.val = s then Or.inl (Fin.ext heq) else Or.inr (by omega),
              fun h => h.elim (fun he => he ▸ le_rfl) (by omega)⟩
          rw [hsplit, Finset.sum_insert (by simp [h0]), add_comm]

private theorem coeff_k_det_oneSubXMat {R : Type} [CommRing R] {k : Nat}
    (M : Matrix (Fin k) (Fin k) R) :
    PowerSeries.coeff k (oneSubXMat M).det = (-1 : R) ^ k * M.det := by
  rw [Matrix.det_apply, Matrix.det_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∀ (S : Finset (Fin k)),
      (∀ n, S.card < n → PowerSeries.coeff n (∏ i ∈ S, oneSubXMat M (σ i) i) = 0) ∧
      PowerSeries.coeff S.card (∏ i ∈ S, oneSubXMat M (σ i) i) =
        (-1 : R) ^ S.card * ∏ i ∈ S, M (σ i) i := by
    intro S
    induction S using Finset.induction with
    | empty =>
        refine ⟨fun n hn => ?_, by simp⟩
        simp only [Finset.card_empty] at hn
        rw [Finset.prod_empty, PowerSeries.coeff_one]
        simp only [show n ≠ 0 by omega, ↓reduceIte]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hlin : ∀ n, 1 < n → PowerSeries.coeff n (oneSubXMat M (σ a) a) = 0 := fun n hn => by
          dsimp only [oneSubXMat]; rw [map_sub]
          have h1 : PowerSeries.coeff n (if σ a = a then (1 : PowerSeries R) else 0) = 0 := by
            have hn0 : n ≠ 0 := by omega
            split_ifs <;> simp [PowerSeries.coeff_one, hn0]
          have h2 : PowerSeries.coeff n (PowerSeries.X * PowerSeries.C (M (σ a) a)) = 0 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
            rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
            simp only [show m ≠ 0 by omega, ↓reduceIte]
          rw [h1, h2, sub_self]
        have hlin1 : PowerSeries.coeff 1 (oneSubXMat M (σ a) a) = -M (σ a) a := by
          dsimp only [oneSubXMat]; rw [map_sub]
          have h1 : PowerSeries.coeff 1 (if σ a = a then (1 : PowerSeries R) else 0) = 0 := by
            split_ifs <;> simp [PowerSeries.coeff_one]
          rw [h1, zero_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.constantCoeff_C]
        constructor
        · intro n hn
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hsum := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : 1 < p.1
          · rw [hlin p.1 hp1, zero_mul]
          · rw [ih.1 p.2 (by omega), mul_zero]
        · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, s.card)]
          · rw [hlin1, ih.2, Finset.prod_insert ha, pow_succ']; ring
          · intro p hp hne
            have hsum := Finset.mem_antidiagonal.mp hp
            by_cases hp1 : 1 < p.1
            · rw [hlin p.1 hp1, zero_mul]
            · have hp1' : p.1 = 0 := by
                rcases p with ⟨p1, p2⟩; dsimp at hp1 hsum hne ⊢
                by_contra h0; apply hne; ext <;> omega
              rw [ih.1 p.2 (by omega), mul_zero]
          · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
  have hfin := (hprod Finset.univ).2
  rw [Finset.card_fin] at hfin
  rw [Units.smul_def, Units.smul_def, map_zsmul, hfin, zsmul_eq_mul, zsmul_eq_mul]
  ring

/-- **Mahajan–Vinay (1997) Exact Determinant Identity (`clowTotal_eq_det`):**
Over every commutative ring `R`, the `k`-step clow-walk DP equals `Matrix.det M`. -/
theorem clowTotal_eq_det {R : Type} [CommRing R] {k : Nat} (hk : 1 ≤ k)
    (M : Matrix (Fin k) (Fin k) R) :
    clowTotal M = M.det := by
  have h1 := coeff_det_oneSubXMat_eq_clowSuffix M k 0 (Nat.zero_le k) (Nat.sub_zero k) k
  let e : Fin k ≃ Fin (k - 0) := finCongr (Nat.sub_zero k).symm
  have hre : oneSubXMat M = Matrix.reindex e.symm e.symm (oneSubXMat (tailSubmat M 0 (Nat.zero_le k))) := by
    ext i j; simp [oneSubXMat, tailSubmat, Matrix.reindex_apply, e]
  have hdet_eq : (oneSubXMat (tailSubmat M 0 (Nat.zero_le k))).det = (oneSubXMat M).det := by
    rw [hre, Matrix.det_reindex_self]
  rw [hdet_eq, coeff_k_det_oneSubXMat M] at h1
  have hcancel : (-1 : R) ^ k * ((-1 : R) ^ k * M.det) =
      (-1 : R) ^ k * ((-1 : R) ^ k * clowSuffixTotal M 0 k) := congrArg ((-1 : R) ^ k * ·) h1
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, ← mul_assoc, hsq, one_mul, one_mul] at hcancel
  have hclow : clowSuffixTotal M 0 k = clowTotal M := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hstep : clowSuffixTotal M 0 k = clowSuffixTotal M 0 ((k - 1) + 1) :=
      congrArg (clowSuffixTotal M 0) hk1
    rw [hstep]
    dsimp only [clowSuffixTotal, clowTotal]
    have hall : Finset.univ.filter (fun h : Fin k => 0 ≤ h.val) = Finset.univ := by ext h; simp
    rw [hall]
  rw [← hclow, hcancel]

/-- **Mahajan–Vinay (1997) Determinant `ModPBP` Specification (`detModPBP_spec`):**
Over every commutative ring `F`, `detModPBP` has polynomial size `≤ 3 * k ^ 4 * (m + 1) + 4` and
evaluates to `Matrix.det (affineMatEval constM lab linW x)` on every input `x`. -/
theorem detModPBP_spec {F : Type} [CommRing F] {n m : Nat}
    (k : Nat) (hk : 1 ≤ k) (constM : Fin k → Fin k → F) (lab : Fin m → Lit n)
    (linW : Fin k → Fin k → Fin m → F) :
    (detModPBP k hk constM lab linW).size ≤ 3 * k ^ 4 * (m + 1) + 4 ∧
    ∀ x : Assignment n,
      (detModPBP k hk constM lab linW).evalVal x =
        (affineMatEval constM lab linW x).det :=
  ⟨detModPBP_size_le k hk constM lab linW, fun x =>
    (detModPBP_evalVal_eq_clowTotal k hk constM lab linW x).trans (clowTotal_eq_det hk _)⟩

end PNP.KarchmerWigderson93ModPBPDetCore
