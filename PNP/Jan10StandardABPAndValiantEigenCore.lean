/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.FractionRing
import PNP.WeaklySkewAndABPEquivCore
import PNP.MahajanVinayDetCore
import PNP.PlanarBipartiteMatchingsCore
import PNP.StrassenHomogenizationCore
import PNP.StrassenTruncatedSeriesInversionCore
import PNP.SchwartzZippelAndPITCore

/-!
# Jansen (2010) Core 1: Standard-Form ABPs, Exact ABP Division, & Valiant Eigenvalue Pencil

Formalizes Sections 2–3 and the Section 4.3 adjugate eigenvalue operator of Maurice Jansen,
*"Extracting Roots of Arithmetic Circuits by Adapting Numerical Methods"*, *ECCC* TR10-118 Rev. 2
(`https://eccc.weizmann.ac.il/report/2010/118/`): `ABP` combinators & `2`-edge affine shifts,
`Lemma 3` homogeneous slicing & `Lemma 2` inline exact `ABP` division, `Proposition 2` & adjugate
eigenvalue operator `P, g, M = -det(A) • adj(P) = g • M_rat`, and `Definition 1` / `Figure 1` /
`Proposition 1` / `Lemma 5` (including the `deg q = 0` cofactor refutation).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.Jan10StandardABPAndValiantEigenCore

open scoped BigOperators Matrix Ring
open Matrix MvPolynomial
open PNP.WeaklySkewAndABPEquivCore PNP.MahajanVinayDetCore PNP.PlanarBipartiteMatchingsCore
open PNP.StrassenHomogenizationCore PNP.StrassenTruncatedSeriesInversionCore PNP.SchwartzZippelPIT

/-! ## Section 1: ABP Combinators & `2`-Parallel-Edge Affine Shifts -/

section ABPCombinators

private theorem evalABPVerts_len {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ k : Nat, (evalABPVerts src edges φ x k).length = k
  | 0 => rfl | k + 1 => by simp [evalABPVerts, evalABPVerts_len src edges φ x k]

/-- Unpack `ABP.WellFormed = true` into source, sink, and edge bounds. -/
theorem wf_unpack {F : Type} {n : Nat} {A : ABP F n} (h : A.WellFormed = true) :
    A.src < A.numVerts ∧ A.snk < A.numVerts ∧ ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := by
  simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Prefix invariance of `evalABPVerts` when incoming edges below `M` agree. -/
theorem evalABPVerts_prefix_eq {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (e₁ e₂ : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) (M : Nat)
    (hflt : ∀ k < M, e₁.filter (fun e => e.v == k) = e₂.filter (fun e => e.v == k)) :
    evalABPVerts src e₁ φ x M = evalABPVerts src e₂ φ x M := by
  induction M with
  | zero => rfl
  | succ m ih =>
      dsimp only [evalABPVerts]; rw [ih fun k hk => hflt k (Nat.lt_succ_of_lt hk)]
      congr 2; dsimp only [stepABPVal]; rw [evalABPVerts_len, hflt m (Nat.lt_succ_self m)]

/-- `getD k 0` on `evalABPVerts ... N` agrees with any prefix length `M` with `k < M ≤ N`. -/
theorem evalABPVerts_getD_prefix {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) {k M N : Nat}
    (hk : k < M) (hMN : M ≤ N) :
    (evalABPVerts src edges φ x N).getD k 0 = (evalABPVerts src edges φ x M).getD k 0 := by
  induction N with
  | zero => omega
  | succ m ih =>
      by_cases hEq : M = m + 1
      · subst hEq; rfl
      · dsimp only [evalABPVerts]
        rw [List.getD, List.getElem?_append_left (by rw [evalABPVerts_len]; omega)]; exact ih (by omega)

/-- Offset-subprogram embedding lemma scaling all vertex values of `B` by `scale`. -/
theorem evalABPVerts_offset_embed {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (srcC : Nat) (edgesC : List (ABPEdge F n)) (hCu : ∀ e ∈ edgesC, e.u < e.v)
    (φ : F →+* R) (x : Fin n → R) (N off : Nat) (B : ABP F n) (hB : B.WellFormed = true)
    (hN : off + B.numVerts ≤ N) (hsrc_ne : ∀ k < B.numVerts, off + k ≠ srcC) (scale : R)
    (hin : ∀ k < B.numVerts,
      ((edgesC.filter fun e => e.v == off + k).map fun e =>
        (evalABPVerts srcC edgesC φ x N).getD e.u 0 * e.label.eval φ x).sum =
      (if k = B.src then scale else 0) + ((B.edges.filter fun e => e.v == k).map fun e =>
        (evalABPVerts srcC edgesC φ x N).getD (off + e.u) 0 * e.label.eval φ x).sum) :
    ∀ k < B.numVerts, (evalABPVerts srcC edgesC φ x N).getD (off + k) 0 =
        scale * (evalABPVerts B.src B.edges φ x B.numVerts).getD k 0 := by
  obtain ⟨_, _, hBe⟩ := wf_unpack hB; intro k hk; induction k using Nat.strong_induction_on with
  | h k ih =>
      rw [evalABPVerts_getD_step_of_wf srcC edgesC hCu φ x (m := N) (k := off + k) (by omega)]
      simp only [hsrc_ne k hk, ↓reduceIte, zero_add]
      rw [hin k hk, evalABPVerts_getD_step_of_wf B.src B.edges (fun e he => (hBe e he).1) φ x hk, mul_add]
      congr 1
      · split_ifs <;> ring
      · have hms : ∀ l : List R, scale * l.sum = (l.map (scale * ·)).sum := fun l => by
          induction l with | nil => simp | cons a as ihl => simp [mul_add, ihl]
        rw [hms, List.map_map]; congr 1; refine List.map_congr_left fun e he => ?_
        simp only [List.mem_filter, beq_iff_eq] at he; have hlt : e.u < k := he.2 ▸ (hBe e he.1).1
        simp only [Function.comp_apply]; rw [ih e.u hlt (Nat.lt_trans hlt hk), mul_assoc]

/-- Evaluation of `A.toMvPoly` under `MvPolynomial.eval₂Hom φ x` equals `A.evalRing φ x`. -/
theorem abp_eval₂Hom_toMvPoly {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (A : ABP F n) (hA : A.WellFormed = true) (φ : F →+* R) (x : Fin n → R) :
    MvPolynomial.eval₂Hom φ x A.toMvPoly = A.evalRing φ x := by
  obtain ⟨_, hsnk, he⟩ := wf_unpack hA; have hAu : ∀ e ∈ A.edges, e.u < e.v := fun e m => (he e m).1
  suffices h : ∀ v < A.numVerts, MvPolynomial.eval₂Hom φ x
      ((evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD v 0) =
      (evalABPVerts A.src A.edges φ x A.numVerts).getD v 0 from h A.snk hsnk
  intro v hv; induction v using Nat.strong_induction_on with
  | h v ih =>
      rw [evalABPVerts_getD_step_of_wf A.src A.edges hAu _ _ hv,
        evalABPVerts_getD_step_of_wf A.src A.edges hAu _ _ hv, map_add]; congr 1
      · by_cases hvs : v = A.src <;> simp [hvs]
      · rw [map_list_sum, List.map_map]; congr 1; refine List.map_congr_left fun e hm => ?_
        simp only [List.mem_filter, beq_iff_eq] at hm; have hlt : e.u < v := hm.2 ▸ (he e hm.1).1
        simp only [Function.comp_apply, map_mul, ih e.u hlt (Nat.lt_trans hlt hv)]
        congr 1; cases e.label <;> simp [ABPLabel.eval]

private def shiftE {F : Type} {n : Nat} (off : Nat) (l : List (ABPEdge F n)) : List (ABPEdge F n) :=
  l.map fun e => { u := off + e.u, v := off + e.v, label := e.label }

private theorem filter_shift_same {F : Type} {n : Nat} (off k : Nat) (l : List (ABPEdge F n)) :
    (shiftE off l).filter (fun e => e.v == off + k) = shiftE off (l.filter fun e => e.v == k) := by
  dsimp [shiftE]; rw [List.filter_map]; congr 2; funext e; simp [beq_iff_eq]

private theorem filter_v_nil {F : Type} {n : Nat} (l : List (ABPEdge F n)) (t : Nat)
    (hne : ∀ e ∈ l, e.v ≠ t) : l.filter (fun e => e.v == t) = [] := by
  rw [List.filter_eq_nil_iff]; intro e he; simp [beq_iff_eq, hne e he]

private theorem filter_shift_disj {F : Type} {n : Nat} (off V t : Nat) (l : List (ABPEdge F n))
    (hl : ∀ e ∈ l, e.v < V) (hd : t < off ∨ off + V ≤ t) : (shiftE off l).filter (fun e => e.v == t) = [] :=
  filter_v_nil _ t fun e hm => by
    simp only [shiftE, List.mem_map] at hm; rcases hm with ⟨e', he', rfl⟩; have := hl e' he'; dsimp; omega

private theorem filter_range_eq (m k : Nat) :
    (List.range m).filter (fun j => j == k) = if k < m then [k] else [] := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.filter_append, ih]; simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
      by_cases hkm : k = m
      · subst hkm; simp
      · by_cases hlt : k < m <;> simp [hkm, Ne.symm hkm, hlt, show k < m + 1 ↔ k < m by omega]

/-- Two-vertex constant `ABP F n` computing `c : F`. -/
def abpConst {F : Type} (n : Nat) (c : F) : ABP F n :=
  { numVerts := 2, src := 0, snk := 1, edges := [{ u := 0, v := 1, label := .const c }] }

/-- Specification of `abpConst`. -/
theorem abpConst_spec {F : Type} [CommRing F] (n : Nat) (c : F) :
    (abpConst n c).WellFormed = true ∧ (abpConst n c).size = 4 ∧ (abpConst n c).toMvPoly = MvPolynomial.C c :=
  ⟨by simp [abpConst, ABP.WellFormed], rfl,
   by simp [abpConst, ABP.toMvPoly, ABP.evalRing, evalABPVerts, stepABPVal, ABPLabel.eval, List.getD]⟩

/-- Two-vertex variable `ABP F n` computing `X_i`. -/
def abpVar {F : Type} {n : Nat} (i : Fin n) : ABP F n :=
  { numVerts := 2, src := 0, snk := 1, edges := [{ u := 0, v := 1, label := .var i }] }

/-- Specification of `abpVar`. -/
theorem abpVar_spec {F : Type} [CommRing F] {n : Nat} (i : Fin n) :
    (abpVar (F := F) i).WellFormed = true ∧ (abpVar (F := F) i).size = 4 ∧
    (abpVar (F := F) i).toMvPoly = MvPolynomial.X i :=
  ⟨by simp [abpVar, ABP.WellFormed], rfl,
   by simp [abpVar, ABP.toMvPoly, ABP.evalRing, evalABPVerts, stepABPVal, ABPLabel.eval, List.getD]⟩

/-- Series multiplication `A * B` of two `ABP F n`s connecting `A.snk` to `B.src` with weight `1`. -/
def abpMul {F : Type} [One F] {n : Nat} (A B : ABP F n) : ABP F n :=
  { numVerts := A.numVerts + B.numVerts, src := A.src, snk := A.numVerts + B.snk
    edges := A.edges ++ [{ u := A.snk, v := A.numVerts + B.src, label := .const 1 }] ++ shiftE A.numVerts B.edges }

/-- Specification of `abpMul`. -/
theorem abpMul_spec {F : Type} [CommRing F] {n : Nat} (A B : ABP F n)
    (hA : A.WellFormed = true) (hB : B.WellFormed = true) :
    (abpMul A B).WellFormed = true ∧ (abpMul A B).size = A.size + B.size ∧
    (abpMul A B).toMvPoly = A.toMvPoly * B.toMvPoly := by
  obtain ⟨hAsrc, hAsnk, hAe⟩ := wf_unpack hA; obtain ⟨hBsrc, hBsnk, hBe⟩ := wf_unpack hB
  have hwf : (abpMul A B).WellFormed = true := by
    dsimp only [abpMul, shiftE]; simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_append, List.mem_singleton, List.mem_map]
    refine ⟨⟨by omega, by omega⟩, fun e hm => ?_⟩
    rcases hm with (he | rfl) | ⟨e', he', rfl⟩
    · have := hAe e he; omega
    · dsimp; omega
    · have := hBe e' he'; dsimp; omega
  refine ⟨hwf, by simp [abpMul, shiftE, ABP.size]; omega, ?_⟩
  have hCu : ∀ e ∈ (abpMul A B).edges, e.u < e.v := fun e he => ((wf_unpack hwf).2.2 e he).1
  have hAv : (evalABPVerts A.src (abpMul A B).edges MvPolynomial.C MvPolynomial.X
      (A.numVerts + B.numVerts)).getD A.snk 0 = A.toMvPoly := by
    rw [evalABPVerts_getD_prefix _ _ _ _ hAsnk (Nat.le_add_right _ _), evalABPVerts_prefix_eq A.src _ A.edges _ _ _
      fun k hk => by
        dsimp only [abpMul]; rw [List.filter_append, List.filter_append, filter_v_nil [_] k (by simp; omega),
        filter_shift_disj _ B.numVerts k _ (fun e m => (hBe e m).2) (Or.inl hk), List.append_nil, List.append_nil]]; rfl
  refine evalABPVerts_offset_embed A.src (abpMul A B).edges hCu MvPolynomial.C MvPolynomial.X
    (A.numVerts + B.numVerts) A.numVerts B hB (le_refl _) (fun _ _ => by omega) A.toMvPoly (fun k _ => by
      dsimp only [abpMul]; rw [List.filter_append, List.filter_append,
        filter_v_nil A.edges _ (fun e he => by have := (hAe e he).2; omega),
        List.nil_append, List.map_append, List.sum_append, filter_shift_same]; congr 1
      · by_cases hs : k = B.src
        · subst hs; simp only [List.filter_singleton, beq_self_eq_true, Bool.cond_true,
            List.map_singleton, List.sum_singleton, ABPLabel.eval, map_one, mul_one]; exact hAv
        · simp [hs, Ne.symm hs, show A.numVerts + B.src ≠ A.numVerts + k by omega]
      · dsimp [shiftE]; rw [List.map_map]; rfl) B.snk hBsnk

/-- Scalar multiplication `c • A` of an `ABP F n`. -/
def abpScale {F : Type} [One F] {n : Nat} (c : F) (A : ABP F n) : ABP F n := abpMul (abpConst n c) A

/-- Specification of `abpScale`. -/
theorem abpScale_spec {F : Type} [CommRing F] {n : Nat} (c : F) (A : ABP F n) (hA : A.WellFormed = true) :
    (abpScale c A).WellFormed = true ∧ (abpScale c A).size = A.size + 4 ∧
    (abpScale c A).toMvPoly = MvPolynomial.C c * A.toMvPoly := by
  obtain ⟨hc1, _, hc3⟩ := abpConst_spec n c; obtain ⟨hm1, hm2, hm3⟩ := abpMul_spec (abpConst n c) A hc1 hA
  exact ⟨hm1, by dsimp [abpScale]; omega, by dsimp [abpScale]; rw [hm3, hc3]⟩

private def abpAttachSink {F : Type} {n : Nat} (src N : Nat) (baseE : List (ABPEdge F n))
    (taps : List (Nat × F)) : ABP F n :=
  { numVerts := N + 1, src := src, snk := N
    edges := baseE ++ taps.map fun p => { u := p.1, v := N, label := .const p.2 } }

private theorem abpAttachSink_spec {F : Type} [CommRing F] {n : Nat}
    (src N : Nat) (baseE : List (ABPEdge F n)) (taps : List (Nat × F))
    (hsrc : src < N) (hbase : ∀ e ∈ baseE, e.u < e.v ∧ e.v < N) (htaps : ∀ p ∈ taps, p.1 < N) :
    let C := abpAttachSink src N baseE taps
    C.WellFormed = true ∧ C.edges.length = baseE.length + taps.length ∧
    C.toMvPoly = (taps.map fun p =>
      (evalABPVerts src baseE MvPolynomial.C MvPolynomial.X N).getD p.1 0 * MvPolynomial.C p.2).sum := by
  intro C; have hwf : C.WellFormed = true := by
    dsimp only [C, abpAttachSink]; simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_append, List.mem_map]
    refine ⟨⟨by omega, by omega⟩, fun e hm => ?_⟩
    rcases hm with hb | ⟨p, hp, rfl⟩
    · have := hbase e hb; omega
    · exact ⟨htaps p hp, by dsimp; omega⟩
  refine ⟨hwf, by simp [C, abpAttachSink], ?_⟩
  let tE : List (ABPEdge F n) := taps.map fun p => { u := p.1, v := N, label := .const p.2 }
  have hpref : evalABPVerts src (baseE ++ tE) MvPolynomial.C MvPolynomial.X N =
      evalABPVerts src baseE MvPolynomial.C MvPolynomial.X N :=
    evalABPVerts_prefix_eq src _ _ _ _ N fun k hk => by
      rw [List.filter_append, filter_v_nil tE k (by
        intro e he; simp only [tE, List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; dsimp; omega), List.append_nil]
  have hge : (evalABPVerts src baseE MvPolynomial.C MvPolynomial.X N).length ≤ N := by rw [evalABPVerts_len]
  change ((evalABPVerts src (baseE ++ tE) MvPolynomial.C MvPolynomial.X N) ++
    [stepABPVal src (baseE ++ tE) MvPolynomial.C MvPolynomial.X
      (evalABPVerts src (baseE ++ tE) MvPolynomial.C MvPolynomial.X N)]).getD N 0 = _
  rw [hpref]; simp only [List.getD, List.getElem?_append_right hge, evalABPVerts_len, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, stepABPVal, show N ≠ src by omega, ↓reduceIte, zero_add,
    List.filter_append, filter_v_nil baseE N (fun e he => by have := (hbase e he).2; omega), List.nil_append]
  rw [List.filter_eq_self.mpr (by
    intro e he; simp only [tE, List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; simp), List.map_map]; rfl

/-- Parallel addition `A + B` of two `ABP F n`s via a fresh source `0` and fresh sink. -/
def abpAdd {F : Type} [One F] {n : Nat} (A B : ABP F n) : ABP F n :=
  let offB := 1 + A.numVerts
  abpAttachSink 0 (offB + B.numVerts)
    ([{ u := 0, v := 1 + A.src, label := .const 1 }, { u := 0, v := offB + B.src, label := .const 1 }] ++
      shiftE 1 A.edges ++ shiftE offB B.edges) [(1 + A.snk, 1), (offB + B.snk, 1)]

/-- Specification of `abpAdd`. -/
theorem abpAdd_spec {F : Type} [CommRing F] {n : Nat} (A B : ABP F n)
    (hA : A.WellFormed = true) (hB : B.WellFormed = true) :
    (abpAdd A B).WellFormed = true ∧ (abpAdd A B).size = A.size + B.size + 5 ∧
    (abpAdd A B).toMvPoly = A.toMvPoly + B.toMvPoly := by
  obtain ⟨hAsrc, hAsnk, hAe⟩ := wf_unpack hA; obtain ⟨hBsrc, hBsnk, hBe⟩ := wf_unpack hB
  let offB := 1 + A.numVerts; let N := offB + B.numVerts
  let sE : List (ABPEdge F n) :=
    [{ u := 0, v := 1 + A.src, label := .const 1 }, { u := 0, v := offB + B.src, label := .const 1 }]
  let bE := sE ++ shiftE 1 A.edges ++ shiftE offB B.edges
  have hb : ∀ e ∈ bE, e.u < e.v ∧ e.v < N := fun e hm => by
    simp only [bE, sE, shiftE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
    rcases hm with ((rfl | rfl) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
    · dsimp [N, offB]; omega
    · dsimp [N, offB]; omega
    · have := hAe e' he'; dsimp [N, offB]; omega
    · have := hBe e' he'; dsimp [N, offB]; omega
  obtain ⟨hwf, hlen, hpoly⟩ := abpAttachSink_spec 0 N bE [(1 + A.snk, 1), (offB + B.snk, 1)]
    (by dsimp [N, offB]; omega) hb (by intro p hp; rcases List.mem_cons.mp hp with rfl | h'
                                       · dsimp [N, offB]; omega
                                       · rcases List.mem_singleton.mp h' with rfl; dsimp [N, offB]; omega)
  refine ⟨hwf, by dsimp [abpAdd, abpAttachSink, ABP.size, bE, sE, shiftE] at hlen ⊢
                  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen ⊢
                  omega, ?_⟩
  have hCu : ∀ e ∈ bE, e.u < e.v := fun e he => (hb e he).1
  have h0 : (evalABPVerts 0 bE MvPolynomial.C MvPolynomial.X N).getD 0 0 = 1 := by
    rw [evalABPVerts_getD_step_of_wf 0 bE hCu _ _ (by dsimp [N, offB]; omega),
      filter_v_nil bE 0 (fun e he => by have := hCu e he; omega)]; simp
  have hbr : ∀ (off : Nat) (D : ABP F n) (hDw : D.WellFormed = true), 1 ≤ off → off + D.numVerts ≤ N →
      (∀ k < D.numVerts, (bE.filter fun e => e.v == off + k) =
        (if k = D.src then [{ u := 0, v := off + D.src, label := .const 1 }] else []) ++
        shiftE off (D.edges.filter fun e => e.v == k)) →
      (evalABPVerts 0 bE MvPolynomial.C MvPolynomial.X N).getD (off + D.snk) 0 = D.toMvPoly :=
    fun off D hDw _ hN hfl => by
      simpa [ABP.toMvPoly, ABP.evalRing] using evalABPVerts_offset_embed 0 bE hCu MvPolynomial.C MvPolynomial.X
        N off D hDw hN (fun _ _ => by omega) 1 (fun k hk => by
          rw [hfl k hk, List.map_append, List.sum_append]; congr 1
          · by_cases hs : k = D.src
            · subst hs; simp only [↓reduceIte, List.map_singleton, List.sum_singleton, ABPLabel.eval,
                map_one, mul_one]; exact h0
            · simp [hs]
          · dsimp [shiftE]; rw [List.map_map]; rfl) D.snk (wf_unpack hDw).2.1
  have hAv := hbr 1 A hA (le_refl 1) (by dsimp [N, offB]; omega) fun k hk => by
    dsimp only [bE]; rw [List.filter_append, List.filter_append,
      filter_shift_disj offB B.numVerts (1 + k) _ (fun e m => (hBe e m).2) (Or.inl (by dsimp [offB]; omega)),
      List.append_nil, filter_shift_same]; congr 1
    dsimp [sE]; simp only [List.filter_cons, List.filter_nil, beq_iff_eq,
      show offB + B.src ≠ 1 + k by dsimp [offB]; omega, ↓reduceIte]
    by_cases hs : k = A.src
    · subst hs; simp
    · simp [hs, Ne.symm hs, show 1 + A.src ≠ 1 + k by omega]
  have hBv := hbr offB B hB (by dsimp [offB]; omega) (le_refl N) fun k hk => by
    dsimp only [bE]; rw [List.filter_append, List.filter_append,
      filter_shift_disj 1 A.numVerts (offB + k) _ (fun e m => (hAe e m).2) (Or.inr (by dsimp [offB]; omega)),
      List.append_nil, filter_shift_same]; congr 1
    dsimp [sE]; simp only [List.filter_cons, List.filter_nil, beq_iff_eq,
      show 1 + A.src ≠ offB + k by dsimp [offB]; omega, ↓reduceIte]
    by_cases hs : k = B.src
    · subst hs; simp
    · simp [hs, Ne.symm hs, show offB + B.src ≠ offB + k by omega]
  change (abpAttachSink 0 N bE [(1 + A.snk, 1), (offB + B.snk, 1)]).toMvPoly = _
  rw [hpoly]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, mul_one, hAv, hBv]

/-- Translate an `ABPEdge F n` under `X_k ↦ X_k + a_k` using at most `2` parallel edges. -/
def shiftABPEdge {F : Type} [Mul F] {n : Nat} (a : Fin n → F) (e : ABPEdge F n) : List (ABPEdge F n) :=
  match e.label with
  | .const c => [{ u := e.u, v := e.v, label := .const c }]
  | .var k => [{ u := e.u, v := e.v, label := .var k }, { u := e.u, v := e.v, label := .const (a k) }]
  | .scaleVar c k =>
      [{ u := e.u, v := e.v, label := .scaleVar c k }, { u := e.u, v := e.v, label := .const (c * a k) }]

/-- Affine coordinate-shifted `ABP F n` computing `A(X + a)` via `2` parallel edges per variable edge. -/
def abpShift {F : Type} [Mul F] {n : Nat} (a : Fin n → F) (A : ABP F n) : ABP F n :=
  { numVerts := A.numVerts, src := A.src, snk := A.snk, edges := A.edges.flatMap (shiftABPEdge a) }

/-- Specification of `abpShift`: preserves `numVerts`, at most doubles edges, and computes `shiftPoly a`. -/
theorem abpShift_spec {F : Type} [CommRing F] {n : Nat} (a : Fin n → F) (A : ABP F n) (hA : A.WellFormed = true) :
    (abpShift a A).WellFormed = true ∧ (abpShift a A).numVerts = A.numVerts ∧
    (abpShift a A).size ≤ 2 * A.size ∧ (abpShift a A).toMvPoly = shiftPoly a A.toMvPoly := by
  obtain ⟨hsrc, hsnk, he⟩ := wf_unpack hA
  have hwf : (abpShift a A).WellFormed = true := by
    dsimp only [abpShift]; simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_flatMap]
    refine ⟨⟨hsrc, hsnk⟩, fun e' ⟨e, hm, hsh⟩ => ?_⟩
    cases hlbl : e.label <;> simp only [shiftABPEdge, hlbl, List.mem_cons, List.not_mem_nil, or_false] at hsh
    · exact hsh ▸ he e hm
    · rcases hsh with rfl | rfl <;> exact he e hm
    · rcases hsh with rfl | rfl <;> exact he e hm
  have hlen : (abpShift a A).edges.length ≤ 2 * A.edges.length := by
    dsimp only [abpShift]; induction A.edges with
    | nil => simp
    | cons hd tl ih =>
        have hhd : (shiftABPEdge a hd).length ≤ 2 := by dsimp [shiftABPEdge]; cases hd.label <;> simp
        simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  refine ⟨hwf, rfl, by dsimp [ABP.size, abpShift] at hlen ⊢; omega, ?_⟩
  unfold shiftPoly shiftPolyHom; rw [abp_eval₂Hom_toMvPoly A hA]; unfold ABP.toMvPoly ABP.evalRing abpShift
  suffices h : ∀ m : Nat, evalABPVerts A.src (A.edges.flatMap (shiftABPEdge a)) MvPolynomial.C MvPolynomial.X m =
      evalABPVerts A.src A.edges MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (a i)) m by
    rw [h A.numVerts]
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [evalABPVerts]; rw [ih]; congr 2; dsimp only [stepABPVal]; rw [evalABPVerts_len]; congr 1
      suffices hf : ∀ (l : List (ABPEdge F n)) (vs : List (MvPolynomial (Fin n) F)),
          (((l.flatMap (shiftABPEdge a)).filter fun e => e.v == m).map fun e =>
            vs.getD e.u 0 * e.label.eval MvPolynomial.C MvPolynomial.X).sum =
          ((l.filter fun e => e.v == m).map fun e => vs.getD e.u 0 *
            e.label.eval MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (a i))).sum from hf A.edges _
      intro l vs; induction l with
      | nil => simp
      | cons hd tl ihL =>
          simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, List.filter_cons]
          rw [ihL]; by_cases hvm : hd.v = m <;> cases hlbl : hd.label <;>
            simp [shiftABPEdge, hlbl, hvm, ABPLabel.eval, mul_add, map_mul, mul_assoc, add_assoc]

end ABPCombinators

/-! ## Section 2: `Lemma 3` Degree-Layered Homogeneous Slicing & `Lemma 2` Exact `ABP` Division -/

section HomogAndExactDiv

private def labelDegStep {F : Type} {n : Nat} : ABPLabel F n → Nat | .const _ => 0 | _ => 1

/-- Map a single `ABPEdge F n` across degree layers `0 .. D` for `Lemma 3` vertex splitting. -/
def homogSplitEdge {F : Type} {n : Nat} (D : Nat) (e : ABPEdge F n) : List (ABPEdge F n) :=
  let s := labelDegStep e.label
  (List.range (D + 1 - s)).map fun d => { u := e.u * (D + 1) + d, v := e.v * (D + 1) + (d + s), label := e.label }

/-- **`Lemma 3` Exact-Degree Homogeneous Slice (`abpHomogEq D deg A`).** -/
def abpHomogEq {F : Type} {n : Nat} (D deg : Nat) (A : ABP F n) : ABP F n :=
  { numVerts := A.numVerts * (D + 1), src := A.src * (D + 1), snk := A.snk * (D + 1) + deg
    edges := A.edges.flatMap (homogSplitEdge D) }

private theorem homogSplit_wf_edges {F : Type} {n : Nat} (D : Nat) (A : ABP F n)
    (he : ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts) :
    (∀ e' ∈ A.edges.flatMap (homogSplitEdge D), e'.u < e'.v ∧ e'.v < A.numVerts * (D + 1)) ∧
    (A.edges.flatMap (homogSplitEdge D)).length ≤ (D + 1) * A.edges.length := by
  refine ⟨fun e' hm => ?_, ?_⟩
  · simp only [List.mem_flatMap, homogSplitEdge, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨e, hme, d, hd, rfl⟩; obtain ⟨huv, hv⟩ := he e hme
    have h1 := Nat.mul_le_mul_right (D + 1) huv; have h2 := Nat.mul_le_mul_right (D + 1) hv
    have hs : labelDegStep e.label ≤ 1 := by cases e.label <;> simp [labelDegStep]
    have hds : d + labelDegStep e.label < D + 1 := by omega
    exact ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩
  · induction A.edges with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, homogSplitEdge, List.length_map,
          List.length_range]; have := Nat.sub_le (D + 1) (labelDegStep hd.label); nlinarith

private theorem homogComp_mul_label {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (lbl : ABPLabel F n) (d : Nat) :
    homogComp d (p * lbl.eval MvPolynomial.C MvPolynomial.X) =
      if labelDegStep lbl ≤ d then
        homogComp (d - labelDegStep lbl) p * lbl.eval MvPolynomial.C MvPolynomial.X else 0 := by
  have hX : ∀ (q : MvPolynomial (Fin n) F) (i : Fin n),
      homogComp d (q * MvPolynomial.X i) = if 1 ≤ d then homogComp (d - 1) q * MvPolynomial.X i else 0 := fun q i => by
    rw [homogComp_mul]; cases d with
    | zero => simp [homogComp_X]
    | succ k =>
        simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]; rw [Finset.sum_eq_single k]
        · simp [homogComp_X]
        · intro b hb _; have := Finset.mem_range.mp hb; simp [homogComp_X, show k + 1 - b ≠ 1 by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  cases lbl with
  | const c => simp only [labelDegStep, Nat.zero_le, ↓reduceIte, Nat.sub_zero, ABPLabel.eval]
               rw [mul_comm p, homogComp_C_mul, mul_comm]
  | var i => exact hX p i
  | scaleVar c i =>
      simp only [labelDegStep, ABPLabel.eval]
      rw [show p * (MvPolynomial.C c * MvPolynomial.X i) = MvPolynomial.C c * (p * MvPolynomial.X i) by ring,
        homogComp_C_mul, hX p i]; by_cases h1 : 1 ≤ d
      · simp [h1]; ring
      · simp [h1]

private theorem homogSplit_vert_val {F : Type} [CommRing F] {n : Nat} (D : Nat) (A : ABP F n)
    (hA : A.WellFormed = true) :
    let valsH := evalABPVerts (A.src * (D + 1)) (A.edges.flatMap (homogSplitEdge D))
      MvPolynomial.C MvPolynomial.X (A.numVerts * (D + 1))
    let valsA := evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts
    ∀ v < A.numVerts, ∀ d ≤ D, valsH.getD (v * (D + 1) + d) 0 = homogComp d (valsA.getD v 0) := by
  obtain ⟨_, _, he⟩ := wf_unpack hA
  have hHu : ∀ e' ∈ A.edges.flatMap (homogSplitEdge D), e'.u < e'.v :=
    fun e' hm => ((homogSplit_wf_edges D A he).1 e' hm).1
  have hAu : ∀ e ∈ A.edges, e.u < e.v := fun e hm => (he e hm).1
  intro valsH valsA v hv; induction v using Nat.strong_induction_on with
  | h v ih =>
    intro d hd; have hltN : v * (D + 1) + d < A.numVerts * (D + 1) := by
      have := Nat.mul_le_mul_right (D + 1) hv; nlinarith
    rw [evalABPVerts_getD_step_of_wf (A.src * (D + 1)) _ hHu _ _ hltN,
      evalABPVerts_getD_step_of_wf A.src _ hAu _ _ hv, homogComp_add]; congr 1
    · by_cases hvs : v = A.src
      · subst hvs; by_cases hd0 : d = 0
        · subst hd0; simp [homogComp_one]
        · simp [hd0, homogComp_one, show A.src * (D + 1) + d ≠ A.src * (D + 1) by omega]
      · have hne : v * (D + 1) + d ≠ A.src * (D + 1) := fun heq => by
          rcases lt_trichotomy v A.src with h | h | h
          · have := Nat.mul_le_mul_right (D + 1) h; nlinarith
          · exact hvs h
          · have := Nat.mul_le_mul_right (D + 1) h; nlinarith
        simp [hne, hvs, homogComp_zero]
    · have hsh : ∀ l : List (MvPolynomial (Fin n) F), homogComp d l.sum = (l.map (homogComp d)).sum :=
        fun l => by induction l with | nil => simp [homogComp_zero] | cons a as ihl => simp [homogComp_add, ihl]
      rw [hsh, List.map_map]
      suffices hfl : ∀ l : List (ABPEdge F n), (∀ e ∈ l, e.u < e.v ∧ e.v < A.numVerts) →
          (((l.flatMap (homogSplitEdge D)).filter fun e' => e'.v == v * (D + 1) + d).map fun e' =>
            valsH.getD e'.u 0 * e'.label.eval MvPolynomial.C MvPolynomial.X).sum =
          ((l.filter fun e => e.v == v).map fun e =>
            homogComp d (valsA.getD e.u 0 * e.label.eval MvPolynomial.C MvPolynomial.X)).sum from hfl A.edges he
      intro l hl; induction l with
      | nil => simp
      | cons e tl ihL =>
          simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, List.filter_cons]
          rw [ihL fun e' hm => hl e' (List.mem_cons_of_mem _ hm)]
          have heb := hl e (List.mem_cons_self ..)
          have hsl : labelDegStep e.label ≤ 1 := by cases e.label <;> simp [labelDegStep]
          dsimp only [homogSplitEdge]; rw [List.filter_map]
          by_cases hev : e.v = v
          · subst hev; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            congr 1; rw [homogComp_mul_label]
            by_cases hsd : labelDegStep e.label ≤ d
            · have hp : ((fun e' : ABPEdge F n => e'.v == e.v * (D + 1) + d) ∘ fun k =>
                  ({ u := e.u * (D + 1) + k, v := e.v * (D + 1) + (k + labelDegStep e.label), label := e.label } :
                    ABPEdge F n)) = fun k => k == d - labelDegStep e.label := by
                funext k; apply Bool.eq_iff_iff.mpr; simp only [Function.comp_apply, beq_iff_eq]; omega
              rw [hp, filter_range_eq]
              simp only [hsd, show d - labelDegStep e.label < D + 1 - labelDegStep e.label by omega,
                ↓reduceIte, List.map_singleton, List.sum_singleton]
              rw [ih e.u heb.1 (Nat.lt_trans heb.1 hv) (d - labelDegStep e.label) (by omega)]
            · rw [List.filter_eq_nil_iff.mpr fun k _ => by
                simp only [Function.comp_apply, beq_iff_eq]; omega]; simp [hsd]
          · rw [List.filter_eq_nil_iff.mpr fun k hk => by
              simp only [List.mem_range] at hk; have hks : k + labelDegStep e.label < D + 1 := by omega
              simp only [Function.comp_apply, beq_iff_eq]; intro heq
              rcases lt_trichotomy e.v v with h | h | h
              · have := Nat.mul_le_mul_right (D + 1) h; nlinarith
              · exact hev h
              · have := Nat.mul_le_mul_right (D + 1) h; nlinarith]
            simp [hev, beq_eq_false_iff_ne.mpr hev]

/-- **`Lemma 3` Specification (`abpHomogEq_spec`).** -/
theorem abpHomogEq_spec {F : Type} [CommRing F] {n : Nat} (D deg : Nat) (hdeg : deg ≤ D)
    (A : ABP F n) (hA : A.WellFormed = true) : (abpHomogEq D deg A).WellFormed = true ∧
    (abpHomogEq D deg A).size ≤ (D + 1) * A.size ∧ (abpHomogEq D deg A).toMvPoly = homogComp deg A.toMvPoly := by
  obtain ⟨hsrc, hsnk, he⟩ := wf_unpack hA; obtain ⟨hwfE, hlenE⟩ := homogSplit_wf_edges D A he
  have h1 := Nat.mul_le_mul_right (D + 1) hsrc; have h2 := Nat.mul_le_mul_right (D + 1) hsnk
  exact ⟨by dsimp [abpHomogEq]; simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            exact ⟨⟨by nlinarith, by nlinarith⟩, hwfE⟩,
    by dsimp [abpHomogEq, ABP.size]; nlinarith, homogSplit_vert_val D A hA A.snk hsnk deg hdeg⟩

/-- **`Lemma 3` Bounded-Degree Slice (`abpHomogLe D A`).** -/
def abpHomogLe {F : Type} [One F] {n : Nat} (D : Nat) (A : ABP F n) : ABP F n :=
  abpAttachSink (A.src * (D + 1)) (A.numVerts * (D + 1)) (A.edges.flatMap (homogSplitEdge D))
    ((List.range (D + 1)).map fun d => (A.snk * (D + 1) + d, 1))

/-- **`Lemma 3` Bounded-Degree Specification (`abpHomogLe_spec`).** -/
theorem abpHomogLe_spec {F : Type} [CommRing F] {n : Nat} (D : Nat) (A : ABP F n) (hA : A.WellFormed = true) :
    (abpHomogLe D A).WellFormed = true ∧ (abpHomogLe D A).size ≤ (D + 2) * A.size ∧
    (abpHomogLe D A).toMvPoly = ∑ k ∈ Finset.range (D + 1), homogComp k A.toMvPoly := by
  obtain ⟨hsrc, hsnk, he⟩ := wf_unpack hA; obtain ⟨hwfE, hlenE⟩ := homogSplit_wf_edges D A he
  have h1 := Nat.mul_le_mul_right (D + 1) hsrc; have h2 := Nat.mul_le_mul_right (D + 1) hsnk
  obtain ⟨hwf, hlen, hpoly⟩ := abpAttachSink_spec (A.src * (D + 1)) (A.numVerts * (D + 1))
    (A.edges.flatMap (homogSplitEdge D)) ((List.range (D + 1)).map fun d => (A.snk * (D + 1) + d, (1 : F)))
    (by nlinarith) hwfE (by
      intro p hp; simp only [List.mem_map, List.mem_range] at hp; rcases hp with ⟨_, _, rfl⟩; nlinarith)
  refine ⟨hwf, by dsimp [abpHomogLe, abpAttachSink, ABP.size] at hlen ⊢
                  simp only [List.length_map, List.length_range] at hlen; nlinarith, ?_⟩
  change (abpAttachSink _ _ _ _).toMvPoly = _; rw [hpoly, List.map_map]
  suffices hs : ∀ m ≤ D + 1, ((List.range m).map (fun d => (evalABPVerts (A.src * (D + 1))
      (A.edges.flatMap (homogSplitEdge D)) MvPolynomial.C MvPolynomial.X (A.numVerts * (D + 1))).getD
      (A.snk * (D + 1) + d) 0 * MvPolynomial.C (1 : F))).sum = ∑ k ∈ Finset.range m, homogComp k A.toMvPoly from
    hs (D + 1) (le_refl _)
  intro m hm; induction m with
  | zero => simp
  | succ m ihm =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ihm (by omega)]
      simp only [List.map_singleton, List.sum_singleton, map_one, mul_one,
        homogSplit_vert_val D A hA A.snk hsnk m (by omega)]; rfl

/-- **`Lemma 3` Upper-Tail Homogeneous Slice (`abpHomogGe d A`).** -/
def abpHomogGe {F : Type} [CommRing F] {n : Nat} (d : Nat) (A : ABP F n) : ABP F n :=
  match d with | 0 => A | k + 1 => abpAdd A (abpScale (-1) (abpHomogLe k A))

/-- **`Lemma 3` Upper-Tail Specification (`abpHomogGe_spec`).** -/
theorem abpHomogGe_spec {F : Type} [CommRing F] {n : Nat} (d : Nat) (A : ABP F n) (hA : A.WellFormed = true) :
    (abpHomogGe d A).WellFormed = true ∧ (abpHomogGe d A).size ≤ (d + 3) * A.size + 9 ∧
    (abpHomogGe d A).toMvPoly = A.toMvPoly - ∑ j ∈ Finset.range d, homogComp j A.toMvPoly := by
  cases d with
  | zero => exact ⟨hA, by dsimp [abpHomogGe]; nlinarith, by simp [abpHomogGe]⟩
  | succ k =>
      obtain ⟨hwfL, hszL, hpL⟩ := abpHomogLe_spec k A hA; obtain ⟨hwfS, hszS, hpS⟩ := abpScale_spec (-1 : F) _ hwfL
      obtain ⟨hwfA, hszA, hpA⟩ := abpAdd_spec A _ hA hwfS
      exact ⟨hwfA, by dsimp [abpHomogGe]; rw [hszA, hszS]; nlinarith,
        by dsimp only [abpHomogGe]; rw [hpA, hpS, hpL]; simp [sub_eq_add_neg]⟩

/-- Horner geometric-series chain `∑_{m=0}^D H^m` chaining `D` copies of `H : ABP F n`. -/
def hornerGeomABP {F : Type} [One F] {n : Nat} (H : ABP F n) : Nat → ABP F n
  | 0 => abpConst n 1 | k + 1 => abpAdd (abpConst n 1) (abpMul H (hornerGeomABP H k))

/-- Specification of `hornerGeomABP`: computes `∑_{m=0}^D H.toMvPoly ^ m` in `≤ (D + 1) * (H.size + 9)`. -/
theorem hornerGeomABP_spec {F : Type} [CommRing F] {n : Nat} (H : ABP F n) (hH : H.WellFormed = true) (D : Nat) :
    (hornerGeomABP H D).WellFormed = true ∧ (hornerGeomABP H D).size ≤ (D + 1) * (H.size + 9) ∧
    (hornerGeomABP H D).toMvPoly = ∑ m ∈ Finset.range (D + 1), H.toMvPoly ^ m := by
  induction D with
  | zero => obtain ⟨hwf, _, hp⟩ := abpConst_spec n (1 : F)
            exact ⟨hwf, by dsimp [hornerGeomABP]; omega, by dsimp [hornerGeomABP]; rw [hp]; simp⟩
  | succ k ih =>
      obtain ⟨hwfK, hszK, hpK⟩ := ih; obtain ⟨hwfC, hszC, hpC⟩ := abpConst_spec n (1 : F)
      obtain ⟨hwfM, hszM, hpM⟩ := abpMul_spec H (hornerGeomABP H k) hH hwfK
      obtain ⟨hwfA, hszA, hpA⟩ := abpAdd_spec (abpConst n 1) _ hwfC hwfM
      refine ⟨hwfA, by dsimp [hornerGeomABP]; rw [hszA, hszC, hszM]; nlinarith, ?_⟩
      dsimp only [hornerGeomABP]; rw [hpA, hpC, hpM, hpK, map_one, Finset.mul_sum,
        Finset.sum_range_succ' _ (k + 1), pow_zero, add_comm]
      congr 1; exact Finset.sum_congr rfl fun m _ => by rw [pow_succ']

/-- **`Lemma 2` Inline Zero-Black-Box Exact `ABP` Division at Shift Point `a` (`abpExactDivAt`).** -/
def abpExactDivAt {F : Type} [Field F] {n : Nat} (Ap Aq : ABP F n) (a : Fin n → F) (D : Nat) : ABP F n :=
  let c : F := Aq.evalRing (RingHom.id F) a
  abpShift (-a) (abpHomogLe D (abpMul (abpScale c⁻¹ (abpShift a Ap))
    (hornerGeomABP (abpAdd (abpConst n 1) (abpScale (-c⁻¹) (abpShift a Aq))) D)))

/-- **`Lemma 2` Pointwise Exact `ABP` Division Theorem (`jan10_lem2_abpExactDiv_at_point`).** -/
theorem jan10_lem2_abpExactDiv_at_point {F : Type} [Field F] {n : Nat}
    (Ap Aq : ABP F n) (a : Fin n → F) (D : Nat) (hAp : Ap.WellFormed = true) (hAq : Aq.WellFormed = true)
    (ha : MvPolynomial.eval a Aq.toMvPoly ≠ 0) {f : MvPolynomial (Fin n) F}
    (heq : Ap.toMvPoly = Aq.toMvPoly * f) (hdeg : f.totalDegree ≤ D) :
    let Q := abpExactDivAt Ap Aq a D
    Q.WellFormed = true ∧ Q.size ≤ 8 * (D + 2) ^ 2 * (Aq.size + 10) + 8 * (D + 2) * Ap.size ∧ Q.toMvPoly = f := by
  intro Q; have hc_eq : Aq.evalRing (RingHom.id F) a = MvPolynomial.eval a Aq.toMvPoly := by
    rw [← abp_eval₂Hom_toMvPoly Aq hAq]; rfl
  let c : F := Aq.evalRing (RingHom.id F) a; have hc : c ≠ 0 := by dsimp [c]; rw [hc_eq]; exact ha
  obtain ⟨hwfSq, _, hszSq, hpSq⟩ := abpShift_spec a Aq hAq
  obtain ⟨hwfScq, hszScq, hpScq⟩ := abpScale_spec (-c⁻¹) _ hwfSq; obtain ⟨hwfC1, hszC1, hpC1⟩ := abpConst_spec n (1 : F)
  let H := abpAdd (abpConst n 1) (abpScale (-c⁻¹) (abpShift a Aq))
  obtain ⟨hwfH, hszH, hpH⟩ := abpAdd_spec (abpConst n 1) _ hwfC1 hwfScq
  obtain ⟨hwfG, hszG, hpG⟩ := hornerGeomABP_spec H hwfH D; obtain ⟨hwfSp, _, hszSp, hpSp⟩ := abpShift_spec a Ap hAp
  obtain ⟨hwfScp, hszScp, hpScp⟩ := abpScale_spec c⁻¹ _ hwfSp
  let prod := abpMul (abpScale c⁻¹ (abpShift a Ap)) (hornerGeomABP H D)
  obtain ⟨hwfPr, hszPr, hpPr⟩ := abpMul_spec _ _ hwfScp hwfG
  obtain ⟨hwfLe, hszLe, hpLe⟩ := abpHomogLe_spec D prod hwfPr
  obtain ⟨hwfQ, _, hszQ, hpQ⟩ := abpShift_spec (-a) (abpHomogLe D prod) hwfLe
  have hQd : Q = abpShift (-a) (abpHomogLe D prod) := rfl
  refine ⟨hQd ▸ hwfQ, ?_, ?_⟩
  · rw [hQd]; have hH_le : H.size + 9 ≤ 2 * Aq.size + 22 := by dsimp [H] at hszH ⊢; rw [hszH, hszC1, hszScq]; omega
    have hG_le := le_trans hszG (Nat.mul_le_mul_left (D + 1) hH_le)
    have hPr_le : prod.size ≤ 2 * Ap.size + 4 + (D + 1) * (2 * Aq.size + 22) := by
      dsimp [prod] at hszPr ⊢; rw [hszPr, hszScp]; omega
    have hLe_le := le_trans hszLe (Nat.mul_le_mul_left (D + 2) hPr_le); nlinarith
  · rw [hQd, hpQ, hpLe]
    let p_a := shiftPoly a Ap.toMvPoly; let q_a := shiftPoly a Aq.toMvPoly; let f_a := shiftPoly a f
    have hqa0 : q_a.coeff 0 = c := by dsimp [q_a, c]; rw [coeff_zero_shiftPoly, hc_eq]
    have hpa : p_a = q_a * f_a := by dsimp [p_a, q_a, f_a]; rw [heq, shiftPoly_mul]
    obtain ⟨_, hsum_fa⟩ := sumTrunc_truncFrac_of_eq_poly (d := D) (hqa0.symm ▸ hc) hpa
      (le_trans (totalDegree_shiftPoly_le a f) hdeg)
    have hv0 : (truncPolyHom D q_a).comp 0 = MvPolynomial.C c := by
      rw [← hqa0]; exact homogComp_zero_eq_C_coeff_zero q_a
    have hgeom := seriesInv_eq_geomSeries (d := D) hv0 hc
    have hH_p : H.toMvPoly = 1 - MvPolynomial.C c⁻¹ * q_a := by
      dsimp [H, q_a]; rw [hpH, hpC1, hpScq, hpSq, map_one, map_neg]; ring
    have hPr_p : prod.toMvPoly =
        MvPolynomial.C c⁻¹ * p_a * ∑ m ∈ Finset.range (D + 1), (1 - MvPolynomial.C c⁻¹ * q_a) ^ m := by
      dsimp [prod, p_a]; rw [hpPr, hpScp, hpSp, hpG, hH_p]
    have htr : truncPolyHom D prod.toMvPoly = truncFracPair D p_a q_a := by
      unfold truncFracPair; rw [hqa0, hgeom, hPr_p, map_mul, map_mul, map_sum]
      have htc : ∀ x : F, truncPolyHom D (MvPolynomial.C x : MvPolynomial (Fin n) F) = truncC D x := fun x => by
        apply TruncSeries.ext; intro k; change homogComp k.val (MvPolynomial.C x) = _; rw [homogComp_C]; rfl
      simp_rw [map_pow, map_sub, map_one, map_mul, htc]; ring
    have hs : ∑ k ∈ Finset.range (D + 1), homogComp k prod.toMvPoly = sumTrunc (truncPolyHom D prod.toMvPoly) := by
      unfold sumTrunc; rw [← Fin.sum_univ_eq_sum_range (fun k => homogComp k prod.toMvPoly) (D + 1)]; rfl
    rw [hs, htr, hsum_fa]; exact shiftPoly_neg_cancel a f

/-- **`Lemma 2` Characteristic-Zero Exact `ABP` Division (`jan10_lem2_abpExactDiv_charZero`).** -/
theorem jan10_lem2_abpExactDiv_charZero {F : Type} [Field F] [CharZero F] {n : Nat}
    (Ap Aq : ABP F n) (D : Nat) (hAp : Ap.WellFormed = true) (hAq : Aq.WellFormed = true)
    (hq_ne : Aq.toMvPoly ≠ 0) {f : MvPolynomial (Fin n) F} (heq : Ap.toMvPoly = Aq.toMvPoly * f)
    (hdeg : f.totalDegree ≤ D) :
    ∃ Q : ABP F n, Q.WellFormed = true ∧
      Q.size ≤ 8 * (D + 2) ^ 2 * (Aq.size + 10) + 8 * (D + 2) * Ap.size ∧ Q.toMvPoly = f := by
  have : DecidableEq F := Classical.decEq F; obtain ⟨a, _, ha_nz⟩ := schwartz_zippel_charZero_exists hq_ne
  exact ⟨abpExactDivAt Ap Aq a D, jan10_lem2_abpExactDiv_at_point Ap Aq a D hAp hAq ha_nz heq hdeg⟩

end HomogAndExactDiv

/-! ## Section 3: `Proposition 2`, `Convention 1` Projections, & Adjugate Eigenvalue Operator -/

section ValiantEigenAndAdjugate

private theorem totalDegree_neg_le {F : Type} [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F) :
    (-p).totalDegree ≤ p.totalDegree := by
  rw [show -p = MvPolynomial.C (-1 : F) * p by simp]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; rw [MvPolynomial.totalDegree_C, zero_add]

/-- Matrix `M[i₀, j₀]` replacing row `i₀` and column `j₀` by `1` at `(i₀, j₀)` and `0` elsewhere. -/
def replaceRowCol {m R : Type} [DecidableEq m] [Zero R] [One R] (M : Matrix m m R) (i₀ j₀ : m) :
    Matrix m m R := fun i j => if i = i₀ then (if j = j₀ then 1 else 0) else (if j = j₀ then 0 else M i j)

/-- `det(M[i₀, j₀])` equals `det(M.updateRow i₀ (Pi.single j₀ 1))` and `M.adjugate j₀ i₀`. -/
theorem det_replaceRowCol_eq_adjugate {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (i₀ j₀ : m) :
    (replaceRowCol M i₀ j₀).det = (M.updateRow i₀ (Pi.single j₀ 1)).det ∧
    (replaceRowCol M i₀ j₀).det = M.adjugate j₀ i₀ := by
  have heq : (replaceRowCol M i₀ j₀).det = (M.updateRow i₀ (Pi.single j₀ 1)).det := by
    rw [Matrix.det_apply', Matrix.det_apply']; refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ j₀ = i₀
    · congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = j₀
      · subst hi; simp [replaceRowCol, Matrix.updateRow_apply, hσ]
      · simp [replaceRowCol, Matrix.updateRow_apply, hi, show σ i ≠ i₀ from fun h => hi (σ.injective (h.trans hσ.symm))]
    · have hinv : σ.symm i₀ ≠ j₀ := fun h => hσ (by rw [← h, σ.apply_symm_apply])
      rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) (by simp [replaceRowCol, hinv]),
        Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) (by simp [Matrix.updateRow_apply, Pi.single_eq_of_ne hinv])]
  exact ⟨heq, heq.trans (Matrix.adjugate_apply M j₀ i₀).symm⟩

/-- **`Proposition 2` (`jan10_prop2_singular_nullvec`):** `M.det = 0 → M *ᵥ (fun j => det(M[i₀, j])) = 0`. -/
theorem jan10_prop2_singular_nullvec {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (hdet : M.det = 0) (i₀ : m) : M *ᵥ (fun j => (replaceRowCol M i₀ j).det) = 0 := by
  rw [show (fun j => (replaceRowCol M i₀ j).det) = fun j => M.adjugate j i₀ from
    funext fun j => (det_replaceRowCol_eq_adjugate M i₀ j).2]
  ext k; change (M * M.adjugate) k i₀ = 0; rw [Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_apply]

/-- Row-wise total-degree bound on `M.det` over `MvPolynomial (Fin n) F`. -/
theorem det_totalDegree_le_sum_rows {F : Type} [CommRing F] {n s : Nat}
    (M : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F)) (b : Fin s → Nat)
    (hb : ∀ i j, (M i j).totalDegree ≤ b i) : M.det.totalDegree ≤ ∑ i : Fin s, b i := by
  rw [Matrix.det_apply']; refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun σ _ => ?_)
  have hu : ((↑↑σ.sign : MvPolynomial (Fin n) F) * ∏ i : Fin s, M (σ i) i).totalDegree ≤
      (∏ i : Fin s, M (σ i) i).totalDegree := by
    rcases Int.units_eq_one_or σ.sign with hs | hs <;> rw [hs] <;> [simp; simpa using totalDegree_neg_le _]
  refine le_trans hu (le_trans ?_ (le_of_eq (Equiv.sum_comp σ b)))
  suffices hp : ∀ S : Finset (Fin s), (∏ i ∈ S, M (σ i) i).totalDegree ≤ ∑ i ∈ S, b (σ i) from hp Finset.univ
  intro S; induction S using Finset.cons_induction with
  | empty => simp
  | cons a S _ ih => rw [Finset.prod_cons, Finset.sum_cons]
                     exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hb (σ a) a) ih)

/-- Cofactor total-degree bound `(M.updateRow j₀ (Pi.single i₀ 1)).det.totalDegree ≤ (s - 1) * d`. -/
theorem cofactor_totalDegree_le {F : Type} [CommRing F] {n s : Nat}
    (M : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F)) (d : Nat) (hd : ∀ i j, (M i j).totalDegree ≤ d)
    (i₀ j₀ : Fin s) : (M.updateRow j₀ (Pi.single i₀ 1)).det.totalDegree ≤ (s - 1) * d := by
  refine le_trans (det_totalDegree_le_sum_rows _ (fun i => if i = j₀ then 0 else d) fun i j => ?_) ?_
  · by_cases hi : i = j₀
    · subst hi; by_cases hj : j = i₀ <;> simp [Matrix.updateRow_apply, hj]
    · simp [Matrix.updateRow_apply, hi, hd i j]
  · have he : ∑ i ∈ Finset.univ.erase j₀, (if i = j₀ then 0 else d) = ∑ _ ∈ Finset.univ.erase j₀, d :=
      Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀), he]
    simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]

/-- **`Convention 1` Projection `Π` (`valiantProj s r`):** projects onto coordinates `1 .. r` (`a_1 .. a_r`). -/
def valiantProj {R : Type} [Zero R] [One R] (s r : Nat) : Matrix (Fin s) (Fin s) R :=
  Matrix.diagonal fun i => if 1 ≤ i.val ∧ i.val ≤ r then 1 else 0

/-- When `s = r + 1`, `1 - valiantProj (r + 1) r = Matrix.single 0 0 1` (`I_{1,1}` in 1-indexed notation). -/
theorem valiantCompProj_eq_single_zero {R : Type} [CommRing R] (r : Nat) :
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) - valiantProj (r + 1) r = Matrix.single 0 0 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi0 : i = 0
    · subst hi0; simp [valiantProj]
    · have h1 : 1 ≤ i.val ∧ i.val ≤ r := ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0), Nat.le_of_lt_succ i.isLt⟩
      simp [valiantProj, Matrix.single_apply, hi0, Ne.symm hi0, h1]
  · simp only [Matrix.sub_apply, Matrix.one_apply, valiantProj, Matrix.diagonal_apply_ne _ hij, sub_zero,
      Matrix.single_apply, hij, ↓reduceIte]
    by_cases h0 : 0 = i ∧ 0 = j <;> [exact absurd (h0.1.symm.trans h0.2) hij; simp [h0]]

/-- Idempotence `Π * Π = Π` of `valiantProj s r`. -/
theorem valiantProj_idem {R : Type} [CommRing R] (s r : Nat) :
    valiantProj s r * valiantProj s r = (valiantProj s r : Matrix (Fin s) (Fin s) R) := by
  unfold valiantProj; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp

/-- **`Convention 1` Cyclic Left Shift `Σ` (`valiantShift s`):** `(Σ *ᵥ x)_i = x_{(i + 1) mod s}`. -/
def valiantShift {R : Type} [Zero R] [One R] (s : Nat) : Matrix (Fin s) (Fin s) R :=
  fun i j => if j.val = (i.val + 1) % s then 1 else 0

/-- **`Proposition 1` `y`-Coefficient Matrix `B` (`stdValiantB s r`):** `-1` on `(j, j + 1)` for `0 ≤ j < r`. -/
def stdValiantB {R : Type} [CommRing R] (s r : Nat) : Matrix (Fin s) (Fin s) R :=
  fun i j => if i.val < r ∧ j.val = i.val + 1 then -1 else 0

/-- **`Proposition 1` Factorization (`stdValiantB_neg_eq_shift_proj`):** `-B = Σ * Π` whenever `r + 2 ≤ s`. -/
theorem stdValiantB_neg_eq_shift_proj {R : Type} [CommRing R] (s r : Nat) (hs : r + 2 ≤ s) :
    -(stdValiantB s r : Matrix (Fin s) (Fin s) R) = valiantShift s * valiantProj s r := by
  ext i j; simp only [Matrix.neg_apply, stdValiantB, Matrix.mul_apply, valiantShift, valiantProj, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hi : i.val < r
    · have hm : (i.val + 1) % s = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases hj : j.val = i.val + 1 <;> simp [hi, hj, hm, show 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r by omega]
    · by_cases hj : j.val = (i.val + 1) % s
      · have hnot : ¬ (1 ≤ (i.val + 1) % s ∧ (i.val + 1) % s ≤ r) := by
          by_cases his : i.val + 1 < s <;>
            [rw [Nat.mod_eq_of_lt his]; rw [show i.val + 1 = s by omega, Nat.mod_self]] <;> omega
        simp [hi, hj, hnot]
      · simp [hi, hj]
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Section 4.3 Nonsingular Adjugate Operator `P` (`valiantEigenP`):** `P = (1 - Π) + Π * adj(A) * Σ * Π`. -/
def valiantEigenP {R : Type} [CommRing R] (s r : Nat) (A : Matrix (Fin s) (Fin s) R) : Matrix (Fin s) (Fin s) R :=
  (1 - valiantProj s r) + valiantProj s r * A.adjugate * valiantShift s * valiantProj s r

/-- **Section 4.3 Scalar Polynomial `g = det(P)` (`valiantEigenG`).** -/
def valiantEigenG {R : Type} [CommRing R] (s r : Nat) (A : Matrix (Fin s) (Fin s) R) : R := (valiantEigenP s r A).det

/-- **Section 4.3 Denominator-Cleared Eigenvalue Matrix `M = -det(A) • adj(P)` (`valiantEigenM`).** -/
def valiantEigenM {R : Type} [CommRing R] (s r : Nat) (A : Matrix (Fin s) (Fin s) R) : Matrix (Fin s) (Fin s) R :=
  - A.det • (valiantEigenP s r A).adjugate

/-- **`Proposition 4` & `Lemma 9` Algebraic Eigenvalue Law (`jan10_adjugate_eigen_law`).** -/
theorem jan10_adjugate_eigen_law {R : Type} [CommRing R] (s r : Nat) (hs : r + 2 ≤ s)
    (A : Matrix (Fin s) (Fin s) R) (q : R) (v : Fin s → R) (hnull : (A - q • stdValiantB s r) *ᵥ v = 0) :
    let w := valiantProj (R := R) s r *ᵥ v
    q • (valiantEigenP s r A *ᵥ w) = - A.det • w ∧ valiantEigenM s r A *ᵥ w = (valiantEigenG s r A * q) • w ∧
    ∀ t : Fin s, (t.val = 0 ∨ r + 1 ≤ t.val) → valiantEigenP s r A *ᵥ (Pi.single t 1) = Pi.single t 1 := by
  intro w
  have hAv : A *ᵥ v = -(q • (valiantShift (R := R) s *ᵥ w)) := by
    have h1 : A *ᵥ v - (q • stdValiantB s r) *ᵥ v = 0 := by rw [← Matrix.sub_mulVec]; exact hnull
    have h2 : A *ᵥ v = q • (stdValiantB s r *ᵥ v) := by rw [sub_eq_zero.mp h1, Matrix.smul_mulVec]
    have hb := congrArg (fun X => X *ᵥ v) (stdValiantB_neg_eq_shift_proj (R := R) s r hs)
    simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec] at hb; rw [h2, neg_eq_iff_eq_neg.mp hb, smul_neg]
  have hadjA : A.det • v = -(q • ((A.adjugate * valiantShift (R := R) s) *ᵥ w)) := by
    have h := congrArg (A.adjugate *ᵥ ·) hAv
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h
  have hPw_p : valiantProj (R := R) s r *ᵥ w = w := by dsimp [w]; rw [Matrix.mulVec_mulVec, valiantProj_idem]
  have hPw : q • (valiantEigenP s r A *ᵥ w) = - A.det • w := by
    unfold valiantEigenP; rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPw_p, sub_self, zero_add,
      ← Matrix.mulVec_mulVec, hPw_p]
    have h := congrArg (valiantProj (R := R) s r *ᵥ ·) hadjA
    rw [Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at h
    rw [neg_smul, h, neg_neg]
  have hMw : valiantEigenM s r A *ᵥ w = (valiantEigenG s r A * q) • w := by
    have h := congrArg ((valiantEigenP s r A).adjugate *ᵥ ·) hPw
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, mul_comm q, neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul] at h
    unfold valiantEigenM valiantEigenG; rw [Matrix.smul_mulVec, neg_smul, ← h]
  refine ⟨hPw, hMw, fun t ht => ?_⟩
  have hPt : valiantProj (R := R) s r *ᵥ (Pi.single t (1 : R)) = 0 := by
    ext i; simp only [valiantProj, Matrix.mulVec_diagonal, Pi.zero_apply, Pi.single_apply]
    by_cases hit : i = t
    · subst hit; simp [show ¬ (1 ≤ i.val ∧ i.val ≤ r) by omega]
    · simp [hit]
  unfold valiantEigenP; rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hPt, sub_zero,
    ← Matrix.mulVec_mulVec, hPt, Matrix.mulVec_zero, add_zero]

/-- Rational matrix identity `M = g • M_rat` over `FractionRing (MvPolynomial (Fin n) F)` when `g ≠ 0`. -/
theorem jan10_eigen_rat_eq {F : Type} [Field F] {n : Nat} (s r : Nat)
    (A : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F)) (hg : valiantEigenG s r A ≠ 0) :
    let K := FractionRing (MvPolynomial (Fin n) F); let φ := algebraMap (MvPolynomial (Fin n) F) K
    let M_rat : Matrix (Fin s) (Fin s) K := - φ A.det • ((valiantEigenP s r A).map φ)⁻¹
    (valiantEigenM s r A).map φ = φ (valiantEigenG s r A) • M_rat := by
  intro K φ M_rat
  have hgK : φ (valiantEigenG s r A) ≠ 0 :=
    fun h => hg ((injective_iff_map_eq_zero φ).mp (IsFractionRing.injective _ _) _ h)
  dsimp only [M_rat]
  simp_rw [Matrix.inv_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate,
    RingHom.mapMatrix_apply]
  change (valiantEigenM s r A).map φ =
    φ (valiantEigenG s r A) • (- φ A.det • ((φ (valiantEigenG s r A))⁻¹ʳ • ((valiantEigenP s r A).adjugate.map φ)))
  rw [Ring.inverse_eq_inv', smul_smul, smul_smul,
    show φ (valiantEigenG s r A) * - φ A.det * (φ (valiantEigenG s r A))⁻¹ = - φ A.det by
      rw [mul_comm (φ (valiantEigenG s r A)), mul_assoc, mul_inv_cancel₀ hgK, mul_one]]
  ext i j; simp [valiantEigenM]; ring

end ValiantEigenAndAdjugate

/-! ## Section 4: `Definition 1`, `Figure 1`, `Proposition 1`, & `Lemma 5` -/

section StandardFormValiant

private def liftXLabel {F : Type} {n : Nat} : ABPLabel F n → ABPLabel F (n + 1)
  | .const c => .const c | .var i => .var i.castSucc | .scaleVar c i => .scaleVar c i.castSucc

private def liftXABP {F : Type} {n : Nat} (A : ABP F n) : ABP F (n + 1) :=
  { numVerts := A.numVerts, src := A.src, snk := A.snk
    edges := A.edges.map fun e => { u := e.u, v := e.v, label := liftXLabel e.label } }

private theorem liftXABP_spec {F : Type} [CommRing F] {n : Nat} (A : ABP F n) (hA : A.WellFormed = true) :
    (liftXABP A).WellFormed = true ∧ (liftXABP A).size = A.size ∧
    (liftXABP A).toMvPoly = MvPolynomial.rename Fin.castSucc A.toMvPoly := by
  obtain ⟨hsrc, hsnk, he⟩ := wf_unpack hA
  refine ⟨by dsimp [liftXABP]; simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
               List.all_eq_true, List.mem_map]; exact ⟨⟨hsrc, hsnk⟩, fun _ ⟨e, m, h⟩ => h ▸ he e m⟩,
    by simp [liftXABP, ABP.size], ?_⟩
  rw [show MvPolynomial.rename Fin.castSucc A.toMvPoly =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i.castSucc) A.toMvPoly by
    simp [MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]; rfl,
    abp_eval₂Hom_toMvPoly A hA]; unfold ABP.toMvPoly ABP.evalRing liftXABP
  suffices h : ∀ m : Nat, evalABPVerts A.src (A.edges.map fun e => { u := e.u, v := e.v, label := liftXLabel e.label })
      MvPolynomial.C MvPolynomial.X m =
      evalABPVerts A.src A.edges MvPolynomial.C (fun i => MvPolynomial.X i.castSucc) m by
    rw [h A.numVerts]
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [evalABPVerts]; rw [ih]; congr 2; dsimp only [stepABPVal]
      rw [evalABPVerts_len, List.filter_map, List.map_map]; congr 1; congr 1
      refine List.map_congr_left fun e _ => ?_; simp only [Function.comp_apply]
      congr 1; cases e.label <;> simp [liftXLabel, ABPLabel.eval]

/-- **`Definition 1` & `Figure 1` Standard-Form `ABP` (`stdFormABP r Ψ`):**
Computes `∑_{i=0}^r C_i(X) y^i` over `i = 0 .. r` with strictly `r` `y`-edges (`Fin.last n`) and linear size. -/
def stdFormABP {F : Type} [One F] {n : Nat} : ∀ r : Nat, (Fin (r + 1) → ABP F n) → ABP F (n + 1)
  | 0, Ψ => liftXABP (Ψ 0)
  | r + 1, Ψ => abpAdd (liftXABP (Ψ 0)) (abpMul (stdFormABP r (fun i => Ψ i.succ)) (abpVar (Fin.last n)))

/-- **`Definition 1`, `Figure 1`, & `Lemma 4` Standard-Form Specification (`stdFormABP_spec`).** -/
theorem stdFormABP_spec {F : Type} [CommRing F] {n : Nat} :
    ∀ (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (_ : ∀ i, (Ψ i).WellFormed = true),
    let Φ := stdFormABP r Ψ
    Φ.WellFormed = true ∧ Φ.size ≤ 9 * (r + 1) + ∑ i : Fin (r + 1), (Ψ i).size ∧
    (Φ.edges.filter fun e => match e.label with | .var j => j == Fin.last n | _ => false).length = r ∧
    Φ.toMvPoly = ∑ i : Fin (r + 1),
      MvPolynomial.rename Fin.castSucc (Ψ i).toMvPoly * MvPolynomial.X (Fin.last n) ^ i.val
  | 0, Ψ, hΨ => by
      obtain ⟨hwf, hsz, hp⟩ := liftXABP_spec (Ψ 0) (hΨ 0)
      refine ⟨hwf, by simp [stdFormABP, hsz], ?_, by simp [stdFormABP, hp]⟩
      dsimp only [stdFormABP, liftXABP]; rw [List.filter_eq_nil_iff.mpr]; rfl
      intro e hm; simp only [List.mem_map] at hm; rcases hm with ⟨e', _, rfl⟩
      cases e'.label <;> simp [liftXLabel, Fin.castSucc_ne_last]
  | r + 1, Ψ, hΨ => by
      obtain ⟨hwf0, hsz0, hp0⟩ := liftXABP_spec (Ψ 0) (hΨ 0)
      obtain ⟨hwfR, hszR, hyR, hpR⟩ := stdFormABP_spec r (fun i => Ψ i.succ) (fun i => hΨ i.succ)
      obtain ⟨hwfV, hszV, hpV⟩ := abpVar_spec (F := F) (Fin.last n)
      obtain ⟨hwfM, hszM, hpM⟩ := abpMul_spec _ _ hwfR hwfV
      obtain ⟨hwfA, hszA, hpA⟩ := abpAdd_spec _ _ hwf0 hwfM
      refine ⟨hwfA, by dsimp [stdFormABP]; rw [hszA, hsz0, hszM, hszV, Fin.sum_univ_succ]; omega, ?_, ?_⟩
      · have hfilt_sh : ∀ (off : Nat) (l : List (ABPEdge F (n + 1))),
            ((shiftE off l).filter fun e => match e.label with | .var j => j == Fin.last n | _ => false).length =
            (l.filter fun e => match e.label with | .var j => j == Fin.last n | _ => false).length := fun off l => by
          dsimp [shiftE]; rw [List.filter_map, List.length_map]; rfl
        have hnil0 : ((liftXABP (Ψ 0)).edges.filter fun e =>
            match e.label with | .var j => j == Fin.last n | _ => false).length = 0 := by
          rw [List.filter_eq_nil_iff.mpr]; rfl
          intro e hm; simp only [liftXABP, List.mem_map] at hm; rcases hm with ⟨e', _, rfl⟩
          cases e'.label <;> simp [liftXLabel, Fin.castSucc_ne_last]
        dsimp only [stdFormABP, abpAdd, abpAttachSink, abpMul, abpVar]
        simp only [List.filter_append, List.length_append, hfilt_sh, hnil0, hyR]; simp
      · dsimp only [stdFormABP]; rw [hpA, hp0, hpM, hpR, hpV, Finset.sum_mul]
        symm; rw [Fin.sum_univ_succ]; symm
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]; congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]

noncomputable section ValiantMatrix

private def abpW {F : Type} [CommRing F] {n : Nat} (A : ABP F n) (u v : Nat) : MvPolynomial (Fin n) F :=
  (((A.edges.filter fun e => e.u == u && e.v == v).map fun e => e.label.eval MvPolynomial.C MvPolynomial.X).sum)

private theorem abpW_eval_eq {F : Type} [CommRing F] {n : Nat} (A : ABP F n) (hA : A.WellFormed = true)
    (W : Nat) (hW : A.numVerts ≤ W) :
    (∀ u v : Nat, v ≤ u → abpW A u v = 0) ∧
    (∀ v : Fin W, (evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X W).getD v.val 0 -
      ∑ u : Fin W, (evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X W).getD u.val 0 *
        abpW A u.val v.val = if v.val = A.src then 1 else 0) := by
  obtain ⟨_, _, he⟩ := wf_unpack hA; have hAu : ∀ e ∈ A.edges, e.u < e.v := fun e m => (he e m).1
  refine ⟨fun u v hvu => by
    dsimp [abpW]; rw [List.filter_eq_nil_iff.mpr fun e m => by
      have := hAu e m; simp only [Bool.and_eq_true, beq_iff_eq]; omega]; simp, fun v => ?_⟩
  let vs := evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X W
  have hstep := evalABPVerts_getD_step_of_wf A.src A.edges hAu MvPolynomial.C MvPolynomial.X v.isLt
  have hpart : ∀ l : List (ABPEdge F n), (∀ e ∈ l, e.u < W) →
      ((l.filter fun e => e.v == v.val).map fun e => vs.getD e.u 0 * e.label.eval MvPolynomial.C MvPolynomial.X).sum =
      ∑ u : Fin W, vs.getD u.val 0 * (((l.filter fun e => e.u == u.val && e.v == v.val).map fun e =>
        e.label.eval MvPolynomial.C MvPolynomial.X).sum) := fun l hl => by
    induction l with
    | nil => simp
    | cons e tl ih =>
        have heb := hl e (List.mem_cons_self ..); simp only [List.filter_cons]
        by_cases hvv : e.v = v.val
        · simp only [hvv, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            ih fun e' m => hl e' (List.mem_cons_of_mem _ m)]
          have ht : ∀ u : Fin W, vs.getD u.val 0 * (((if (e.u == u.val && true) = true then
                e :: tl.filter fun e' => e'.u == u.val && e'.v == v.val
                else tl.filter fun e' => e'.u == u.val && e'.v == v.val).map fun e' =>
                  e'.label.eval MvPolynomial.C MvPolynomial.X).sum) =
              (if u = ⟨e.u, heb⟩ then vs.getD e.u 0 * e.label.eval MvPolynomial.C MvPolynomial.X else 0) +
                vs.getD u.val 0 * (((tl.filter fun e' => e'.u == u.val && e'.v == v.val).map fun e' =>
                  e'.label.eval MvPolynomial.C MvPolynomial.X).sum) := fun u => by
            by_cases hu : u = ⟨e.u, heb⟩
            · subst hu; simp [mul_add]
            · simp [hu, show e.u ≠ u.val from fun h => hu (Fin.ext h.symm)]
          rw [Finset.sum_congr rfl fun u _ => ht u, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
        · simp only [beq_eq_false_iff_ne.mpr hvv, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
            ih fun e' m => hl e' (List.mem_cons_of_mem _ m)]
  change vs.getD v.val 0 = _ at hstep; rw [hstep, hpart A.edges fun e m => by have := he e m; omega]; dsimp [abpW]; ring

private def stdStride {F : Type} {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) : Nat :=
  1 + ∑ i : Fin (r + 1), (Ψ i).numVerts

/-- Matrix order `s = (r + 2) + (r + 1) * stdStride r Ψ` of the `Convention 1` Valiant matrix. -/
def stdValiantDim {F : Type} {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) : Nat :=
  (r + 2) + (r + 1) * stdStride r Ψ

/-- Canonical index embedding `Fin (r + 2) → Fin (stdValiantDim r Ψ)` for the top block `a_0..a_r, σ`. -/
def stdValiantIdx {F : Type} {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (a : Fin (r + 2)) :
    Fin (stdValiantDim r Ψ) := finSumFinEquiv (Sum.inl a)

private def stdEquiv {F : Type} {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) :
    Fin (r + 2) ⊕ (Fin (r + 1) × Fin (stdStride r Ψ)) ≃ Fin (stdValiantDim r Ψ) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def blkA11 {R : Type} [Zero R] [One R] (r : Nat) : Matrix (Fin (r + 2)) (Fin (r + 2)) R := fun a b =>
  if a.val = r + 1 then 0 else if a.val = r then (if b.val = r + 1 then 1 else 0) else if b.val = a.val then 1 else 0

private def blkA12 {F : Type} [CommRing F] {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) :
    Matrix (Fin (r + 2)) (Fin (r + 1) × Fin (stdStride r Ψ)) (MvPolynomial (Fin n) F) :=
  fun a p => if a.val = r + 1 ∧ p.2.val = (Ψ p.1).src then -1 else 0

private def blkA21 {F : Type} [CommRing F] {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) :
    Matrix (Fin (r + 1) × Fin (stdStride r Ψ)) (Fin (r + 2)) (MvPolynomial (Fin n) F) := fun p b =>
  if b.val = r - p.1.val ∧ p.2.val = (Ψ p.1).snk then (-1 : MvPolynomial (Fin n) F) ^ (p.1.val + 1) else 0

private def blkA22 {F : Type} [CommRing F] {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) :
    Matrix (Fin (r + 1) × Fin (stdStride r Ψ)) (Fin (r + 1) × Fin (stdStride r Ψ)) (MvPolynomial (Fin n) F) :=
  fun p q => if p.1 = q.1 then (if p.2 = q.2 then 1 else if p.2 < q.2 then -abpW (Ψ p.1) p.2.val q.2.val else 0) else 0

/-- **`Convention 1` & `Proposition 1` `X`-Matrix `A` (`stdValiantA r Ψ`).** -/
def stdValiantA {F : Type} [CommRing F] {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) :
    Matrix (Fin (stdValiantDim r Ψ)) (Fin (stdValiantDim r Ψ)) (MvPolynomial (Fin n) F) :=
  (Matrix.fromBlocks (blkA11 r) (blkA12 r Ψ) (blkA21 r Ψ) (blkA22 r Ψ)).reindex (stdEquiv r Ψ) (stdEquiv r Ψ)

/-- **`Proposition 1` (`jan10_prop1_valiant_pencil`):** `-B = Σ * Π` and `deg(A_{i,j}) ≤ 1`. -/
theorem jan10_prop1_valiant_pencil {F : Type} [CommRing F] {n : Nat} (r : Nat) (Ψ : Fin (r + 1) → ABP F n) :
    let s := stdValiantDim r Ψ
    r + 2 ≤ s ∧
    -(stdValiantB s r : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F)) = valiantShift s * valiantProj s r ∧
    ∀ i j : Fin s, (stdValiantA r Ψ i j).totalDegree ≤ 1 := by
  intro s; have hs : r + 2 ≤ s := by dsimp [s, stdValiantDim]; omega
  refine ⟨hs, stdValiantB_neg_eq_shift_proj s r hs, fun i j => ?_⟩
  have hXle : ∀ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) F).totalDegree ≤ 1 := fun k => by
    simpa [MvPolynomial.X] using le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single k 1) (1 : F)) (by simp)
  have hlist : ∀ l : List (ABPEdge F n),
      ((l.map fun e : ABPEdge F n => e.label.eval MvPolynomial.C MvPolynomial.X).sum).totalDegree ≤ 1 := by
    intro l; induction l with
    | nil => simp
    | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons]; refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ih)
        cases e.label with
        | const _ => simp [ABPLabel.eval]
        | var k => exact hXle k
        | scaleVar _ k => refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; simp [hXle k]
  have hpow : ∀ m : Nat, ((-1 : MvPolynomial (Fin n) F) ^ m).totalDegree ≤ 1 := fun m => by
    rw [show (-1 : MvPolynomial (Fin n) F) = MvPolynomial.C (-1 : F) by simp, ← map_pow,
      MvPolynomial.totalDegree_C]; omega
  dsimp only [stdValiantA, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (stdEquiv r Ψ).symm i with a | a <;> rcases (stdEquiv r Ψ).symm j with b | b
  · dsimp only [Matrix.fromBlocks_apply₁₁, blkA11]; split_ifs <;> simp
  · dsimp only [Matrix.fromBlocks_apply₁₂, blkA12]; split_ifs
    · exact le_trans (totalDegree_neg_le _) (by simp)
    · simp
  · dsimp only [Matrix.fromBlocks_apply₂₁, blkA21]; split_ifs
    · exact hpow _
    · simp
  · dsimp only [Matrix.fromBlocks_apply₂₂, blkA22]; split_ifs
    · simp
    · dsimp only [abpW]; exact le_trans (totalDegree_neg_le _) (hlist _)
    · simp
    · simp

private def schurH {R : Type} [CommRing R] (r : Nat) (C : Fin (r + 1) → R) (z : R) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) R := fun a b =>
  if a.val = r + 1 then if hb : b.val < r + 1 then (-1 : R) ^ (r - b.val + 1) * C ⟨r - b.val, by omega⟩ else 0
  else if a.val = r then (if b.val = r + 1 then 1 else 0)
  else if b.val = a.val then 1 else if b.val = a.val + 1 then z else 0

private def schurCore {R : Type} [CommRing R] (r : Nat) (z : R) (j : Fin r) : Matrix (Fin r) (Fin r) R := fun a b =>
  if b.val < j.val then (if a.val + 1 = r then 0 else if b.val = a.val then 1 else if b.val = a.val + 1 then z else 0)
  else if a.val + 1 = r then (if b.val + 1 = r then 1 else 0)
  else if b.val + 1 = a.val then 1 else if b.val = a.val then z else 0

private theorem det_schurCore {R : Type} [CommRing R] :
    ∀ (r : Nat) (z : R) (j : Fin r), (schurCore r z j).det = z ^ (r - (j.val + 1))
  | 0, _, j => Fin.elim0 j
  | r + 1, z, j => by
      cases j using Fin.cases with
      | zero =>
          rw [Matrix.det_of_isLowerTriangular _ (fun a b hab => by
            have hab' : a.val < b.val := hab; have ha := a.isLt; have hb := b.isLt
            dsimp [schurCore]; split_ifs <;> first | rfl | (exfalso; omega)), Fin.prod_univ_castSucc]
          have hlast : schurCore (r + 1) z 0 (Fin.last r) (Fin.last r) = 1 := by dsimp [schurCore]; simp
          have hcast : ∀ a : Fin r, schurCore (r + 1) z 0 a.castSucc a.castSucc = z := fun a => by
            have := a.isLt; dsimp [schurCore]; split_ifs <;> first | rfl | (exfalso; omega)
          simp [hlast, hcast]
      | succ j' =>
          rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
          · have h00 : schurCore (r + 1) z j'.succ 0 0 = 1 := by
              have := j'.isLt; unfold schurCore
              simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, zero_add,
                show (1 : Nat) ≠ r + 1 by omega]
            have hsub : (schurCore (r + 1) z j'.succ).submatrix Fin.succ Fin.succ = schurCore r z j' := by
              ext a b; dsimp [Matrix.submatrix_apply, schurCore]
              have := a.isLt; have := b.isLt; have := j'.isLt
              by_cases hbj : b.val < j'.val <;>
                simp [hbj, show (b.val + 1 < j'.val + 1) ↔ b.val < j'.val by omega]
            rw [Fin.succAbove_zero, h00, hsub, det_schurCore r z j']
            simp [show r + 1 - (j'.val + 1 + 1) = r - (j'.val + 1) by omega]
          · intro a _ ha0
            have ha0' : schurCore (r + 1) z j'.succ a 0 = 0 := by
              have : a.val ≠ 0 := Fin.val_ne_of_ne ha0; unfold schurCore
              simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
              split_ifs <;> first | rfl | (exfalso; omega)
            rw [ha0', mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ 0) h

private theorem det_schurH_minor0 {R : Type} [CommRing R] (r : Nat) (C : Fin (r + 1) → R) (z : R) (j : Fin r) :
    ((schurH r C z).submatrix Fin.succ (Fin.succAbove ⟨j.val + 1, by omega⟩)).det =
      - C (Fin.last r) * z ^ (r - (j.val + 1)) := by
  let M₁ := (schurH r C z).submatrix Fin.succ (Fin.succAbove ⟨j.val + 1, by omega⟩)
  have hcol0 : (⟨j.val + 1, by omega⟩ : Fin (r + 2)).succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt _ (0 : Fin (r + 1)) (by simp [Fin.lt_def])
  rw [Matrix.det_succ_column_zero M₁, Finset.sum_eq_single (Fin.last r)]
  · have hM1_last : M₁ (Fin.last r) 0 = (-1 : R) ^ (r + 1) * C (Fin.last r) := by
      dsimp only [M₁, Matrix.submatrix_apply]; rw [hcol0]; simp [schurH, Fin.last]
    rw [hM1_last, Fin.val_last, show (-1 : R) ^ r * ((-1 : R) ^ (r + 1) * C (Fin.last r)) = - C (Fin.last r) by
      rw [← mul_assoc, ← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_succ, pow_mul,
        show (-1 : R) ^ 2 = 1 by ring, one_pow]; ring]
    congr 1; rw [show M₁.submatrix (Fin.last r).succAbove Fin.succ = schurCore r z j by
      ext a b; dsimp only [M₁, Matrix.submatrix_apply]
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hj_lt := j.isLt
      have ha : ((Fin.last r).succAbove a).succ = ⟨a.val + 1, by omega⟩ := by ext; simp [Fin.succAbove_last]
      rw [ha]; by_cases hlt : b.val < j.val
      · have hb : (⟨j.val + 1, by omega⟩ : Fin (r + 2)).succAbove b.succ = ⟨b.val + 1, by omega⟩ := by
          ext; rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hlt])]; simp
        rw [hb]; dsimp [schurH, schurCore]; simp only [hlt, ↓reduceIte, show a.val + 1 ≠ r + 1 by omega]
        split_ifs <;> first | rfl | (exfalso; omega)
      · have hb : (⟨j.val + 1, by omega⟩ : Fin (r + 2)).succAbove b.succ = ⟨b.val + 2, by omega⟩ := by
          ext; rw [Fin.succAbove_of_le_castSucc _ _ (show (⟨j.val + 1, by omega⟩ : Fin (r + 2)) ≤ b.succ.castSucc by
            change j.val + 1 ≤ b.val + 1; omega)]; simp
        rw [hb]; dsimp [schurH, schurCore]; simp only [hlt, ↓reduceIte, show a.val + 1 ≠ r + 1 by omega]
        split_ifs <;> first | rfl | (exfalso; omega)]
    exact det_schurCore r z j
  · intro i _ hne; have hi0 : M₁ i 0 = 0 := by
      dsimp only [M₁, Matrix.submatrix_apply]; rw [hcol0]; dsimp only [schurH]
      have hi_lt := i.isLt; have hi_ne : i.val ≠ r := fun h => hne (Fin.ext h)
      simp only [Fin.val_succ, Fin.val_zero]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hi0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ (Fin.last r)) h

private theorem det_schurH {R : Type} [CommRing R] :
    ∀ (r : Nat) (C : Fin (r + 1) → R) (z : R), (schurH r C z).det = ∑ i : Fin (r + 1), C i * z ^ i.val
  | 0, C, z => by rw [Matrix.det_fin_two]; dsimp [schurH]; simp
  | r + 1, C, z => by
      rw [Matrix.det_succ_row_zero (schurH (r + 1) C z),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin (r + 3))),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr
          ⟨show (⟨1, by omega⟩ : Fin (r + 3)) ≠ 0 from fun h => by have := congrArg Fin.val h; simp at this,
           Finset.mem_univ _⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (r + 3))).erase ⟨1, by omega⟩,
          (-1 : R) ^ k.val * schurH (r + 1) C z 0 k * ((schurH (r + 1) C z).submatrix Fin.succ k.succAbove).det = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 := Finset.mem_erase.mp hk; have hk2 := Finset.mem_erase.mp hk1.2
          have h0 : schurH (r + 1) C z 0 k = 0 := by
            dsimp [schurH]; simp [hk2.1, Fin.val_ne_of_ne hk2.1, Fin.val_ne_of_ne hk1.1]
          rw [h0, mul_zero, zero_mul]
      have hsub0 : (schurH (r + 1) C z).submatrix Fin.succ (0 : Fin (r + 3)).succAbove =
          schurH r (fun i => C i.castSucc) z := by
        ext a b; dsimp only [Matrix.submatrix_apply, schurH]; simp only [Fin.succAbove_zero, Fin.val_succ]
        by_cases ha1 : a.val = r + 1
        · simp only [ha1, ↓reduceIte]
          by_cases hb1 : b.val < r + 1
          · simp only [hb1, Nat.succ_lt_succ hb1, ↓reduceDIte]
            exact congrArg₂ (· * ·) (congrArg ((-1 : R) ^ ·) (by omega)) (congrArg C (Fin.ext (by dsimp; omega)))
          · simp only [hb1, show ¬ b.val + 1 < r + 1 + 1 by omega, ↓reduceDIte]
        · simp only [ha1, show a.val + 1 ≠ r + 1 + 1 by omega, ↓reduceIte]
          by_cases har : a.val = r
          · simp [har]
          · simp only [har, show a.val + 1 ≠ r + 1 by omega, ↓reduceIte]
            by_cases hba : b.val = a.val
            · simp [hba]
            · simp only [hba, show b.val + 1 ≠ a.val + 1 by omega, ↓reduceIte]
              by_cases hba1 : b.val = a.val + 1 <;>
                simp [hba1, show (b.val + 1 = a.val + 1 + 1) ↔ b.val = a.val + 1 by omega]
      rw [hrest, zero_add, show schurH (r + 1) C z 0 0 = 1 by simp [schurH],
        show schurH (r + 1) C z 0 ⟨1, by omega⟩ = z by simp [schurH], hsub0,
        det_schurH r (fun i => C i.castSucc) z, det_schurH_minor0 (r + 1) C z ⟨0, Nat.zero_lt_succ r⟩]
      symm; rw [Fin.sum_univ_castSucc]; symm
      dsimp only; simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_last, zero_add, Nat.add_sub_cancel, pow_succ]; ring

private theorem schur_row0_reduction {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (φ : MvPolynomial (Fin n) F →+* R) (z : R) (r0 : Fin (stdValiantDim r Ψ) → R)
    (hr0 : ∀ p : Fin (r + 1) × Fin (stdStride r Ψ), r0 (stdEquiv r Ψ (Sum.inr p)) = 0) :
    (((stdValiantA r Ψ).map φ - z • stdValiantB (stdValiantDim r Ψ) r).updateRow (stdValiantIdx r Ψ 0) r0).det =
      ((schurH r (fun i => φ (Ψ i).toMvPoly) z).updateRow 0 (fun b => r0 (stdValiantIdx r Ψ b))).det := by
  let W := stdStride r Ψ
  have hW : ∀ i : Fin (r + 1), (Ψ i).numVerts ≤ W := fun i => by
    have := Finset.single_le_sum (f := fun k : Fin (r + 1) => (Ψ k).numVerts)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    dsimp [W, stdStride]; omega
  let B₁₁ : Matrix (Fin (r + 2)) (Fin (r + 2)) R :=
    (blkA11 (R := R) r - z • stdValiantB (r + 2) r).updateRow 0 (fun b => r0 (stdValiantIdx r Ψ b))
  let B₁₂ := (blkA12 r Ψ).map φ; let B₂₁ := (blkA21 r Ψ).map φ; let B₂₂ := (blkA22 r Ψ).map φ
  have hsub : (((stdValiantA r Ψ).map φ - z • stdValiantB (stdValiantDim r Ψ) r).updateRow
      (stdValiantIdx r Ψ 0) r0).submatrix (stdEquiv r Ψ) (stdEquiv r Ψ) = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    have hidx : ∀ a : Fin (r + 2), stdEquiv r Ψ (Sum.inl a) = stdValiantIdx r Ψ a := fun _ => rfl
    have hvalL : ∀ a : Fin (r + 2), (stdEquiv r Ψ (Sum.inl a)).val = a.val := fun a => by
      change (finSumFinEquiv (Sum.inl a)).val = _; rw [finSumFinEquiv_apply_left]; rfl
    have hvalR : ∀ p : Fin (r + 1) × Fin (stdStride r Ψ),
        (stdEquiv r Ψ (Sum.inr p)).val = (r + 2) + (finProdFinEquiv p).val := fun p => by
      change (finSumFinEquiv (Sum.inr (finProdFinEquiv p))).val = _; rw [finSumFinEquiv_apply_right]; rfl
    ext x y; rcases x with a | p <;> rcases y with b | q
    · dsimp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, B₁₁]
      by_cases ha0 : a = 0
      · subst ha0; rw [hidx 0, Matrix.updateRow_self, Matrix.updateRow_self]; rfl
      · have hne : stdEquiv r Ψ (Sum.inl a) ≠ stdValiantIdx r Ψ 0 :=
          fun h => ha0 (Sum.inl.inj ((stdEquiv r Ψ).injective h))
        simp only [Matrix.updateRow_apply, hne, ha0, ↓reduceIte]
        dsimp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, stdValiantA, Matrix.reindex_apply,
          Matrix.submatrix_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
        simp only [stdValiantB, hvalL]; congr 1; dsimp [blkA11]; split_ifs <;> simp
    · dsimp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, B₁₂]
      by_cases ha0 : a = 0
      · subst ha0; rw [hidx 0, Matrix.updateRow_self, hr0 q]; simp [blkA12]
      · have hne : stdEquiv r Ψ (Sum.inl a) ≠ stdValiantIdx r Ψ 0 :=
          fun h => ha0 (Sum.inl.inj ((stdEquiv r Ψ).injective h))
        simp only [Matrix.updateRow_apply, hne, ↓reduceIte]
        dsimp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, stdValiantA, Matrix.reindex_apply,
          Matrix.submatrix_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂]
        simp only [stdValiantB, hvalL, hvalR,
          show ¬ (a.val < r ∧ (r + 2) + (finProdFinEquiv q).val = a.val + 1) by omega, ↓reduceIte, smul_zero, sub_zero]
    · have hne : stdEquiv r Ψ (Sum.inr p) ≠ stdValiantIdx r Ψ 0 := fun h => Sum.inr_ne_inl ((stdEquiv r Ψ).injective h)
      dsimp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, B₂₁]
      simp only [Matrix.updateRow_apply, hne, ↓reduceIte]
      dsimp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, stdValiantA, Matrix.reindex_apply,
        Matrix.submatrix_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁]
      simp only [stdValiantB, hvalL, hvalR,
        show ¬ ((r + 2) + (finProdFinEquiv p).val < r ∧ b.val = (r + 2) + (finProdFinEquiv p).val + 1) by omega,
        ↓reduceIte, smul_zero, sub_zero]
    · have hne : stdEquiv r Ψ (Sum.inr p) ≠ stdValiantIdx r Ψ 0 := fun h => Sum.inr_ne_inl ((stdEquiv r Ψ).injective h)
      dsimp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, B₂₂]
      simp only [Matrix.updateRow_apply, hne, ↓reduceIte]
      dsimp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, stdValiantA, Matrix.reindex_apply,
        Matrix.submatrix_apply]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
      simp only [stdValiantB, hvalR, show ¬ ((r + 2) + (finProdFinEquiv p).val < r ∧
        (r + 2) + (finProdFinEquiv q).val = (r + 2) + (finProdFinEquiv p).val + 1) by omega,
        ↓reduceIte, smul_zero, sub_zero]
  rw [← Matrix.det_submatrix_equiv_self (stdEquiv r Ψ), hsub]
  have hB22 : B₂₂.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self finProdFinEquiv.symm, Matrix.det_of_isUpperTriangular (fun x y hyx => by
      dsimp only [Matrix.submatrix_apply, B₂₂, Matrix.map_apply, blkA22]
      by_cases h1 : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
      · have hlt : (finProdFinEquiv.symm y).2 < (finProdFinEquiv.symm x).2 := by
          have hyx' : y.val < x.val := hyx
          have hx := Nat.div_add_mod x.val W; have hy := Nat.div_add_mod y.val W
          have hdiv : x.val / W = y.val / W := by simpa [finProdFinEquiv_symm_apply, Fin.ext_iff] using h1
          rw [hdiv] at hx
          change y.val % W < x.val % W; omega
        simp only [h1, ne_of_gt hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, map_zero]
      · simp only [h1, ↓reduceIte, map_zero])]
    exact Finset.prod_eq_one fun _ _ => by dsimp [B₂₂, blkA22]; simp
  let valV : Fin (r + 1) → Fin W → MvPolynomial (Fin n) F := fun i v =>
    (evalABPVerts (Ψ i).src (Ψ i).edges MvPolynomial.C MvPolynomial.X W).getD v.val 0
  let E₁₂ : Matrix (Fin (r + 2)) (Fin (r + 1) × Fin W) R := fun a p => if a.val = r + 1 then φ (valV p.1 p.2) else 0
  let U := Matrix.fromBlocks (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) R) E₁₂ 0 (1 : Matrix (Fin (r + 1) × Fin W) _ R)
  have hkill : B₁₂ + E₁₂ * B₂₂ = 0 := by
    ext a ⟨i, v⟩; simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply]
    by_cases ha : a.val = r + 1
    · obtain ⟨hW0, hWeq⟩ := abpW_eval_eq (Ψ i) (hΨ i) W (hW i); rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · have hsum : ∑ u : Fin W, E₁₂ a (i, u) * B₂₂ (i, u) (i, v) =
            φ (valV i v) - ∑ u : Fin W, φ (valV i u) * φ (abpW (Ψ i) u.val v.val) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
          have h2 : ∑ u ∈ Finset.univ.erase v, E₁₂ a (i, u) * B₂₂ (i, u) (i, v) =
              - ∑ u ∈ Finset.univ.erase v, φ (valV i u) * φ (abpW (Ψ i) u.val v.val) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u hu => ?_
            dsimp [E₁₂, B₂₂, blkA22]; simp only [ha, ↓reduceIte, Finset.ne_of_mem_erase hu]
            by_cases hlt : u < v
            · simp [hlt]
            · simp [hlt, hW0 u.val v.val (Nat.le_of_not_lt (mt Fin.lt_def.mpr hlt))]
          rw [show E₁₂ a (i, v) * B₂₂ (i, v) (i, v) = φ (valV i v) by dsimp [E₁₂, B₂₂, blkA22]; simp [ha],
            h2, hW0 v.val v.val (le_refl _), map_zero, mul_zero, add_zero]; ring
        have hp := congrArg φ (hWeq v); simp only [map_sub, map_sum, map_mul, apply_ite φ, map_one, map_zero] at hp
        rw [hsum, hp]; dsimp [B₁₂, blkA12]; by_cases hs : v.val = (Ψ i).src <;> simp [ha, hs]
      · intro j _ hji; exact Finset.sum_eq_zero fun u _ => by dsimp [B₂₂, blkA22]; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    · dsimp [B₁₂, blkA12, E₁₂]; simp [ha]
  have hdet : (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).det = (B₁₁ + E₁₂ * B₂₁).det := by
    calc (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).det = U.det * (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).det := by
          simp [U, Matrix.det_fromBlocks_zero₂₁]
      _ = (U * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂).det := (Matrix.det_mul _ _).symm
      _ = (B₁₁ + E₁₂ * B₂₁).det := by
          dsimp only [U]; rw [Matrix.fromBlocks_multiply]
          simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, hkill, Matrix.det_fromBlocks_zero₁₂, hB22, mul_one]
  rw [hdet]; congr 1; ext a b
  by_cases ha0 : a = 0
  · subst ha0; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.updateRow_self, B₁₁]
    rw [Finset.sum_eq_zero fun _ _ => by dsimp [E₁₂]; simp, add_zero]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.updateRow_ne ha0, B₁₁]
    by_cases ha : a.val = r + 1
    · dsimp [schurH, blkA11, stdValiantB]; simp only [ha, ↓reduceIte,
        show ¬ (r + 1 < r ∧ b.val = r + 1 + 1) by omega, smul_zero, mul_zero, sub_zero, zero_add]
      by_cases hb : b.val < r + 1
      · let i : Fin (r + 1) := ⟨r - b.val, by omega⟩
        let v : Fin W := ⟨(Ψ i).snk, Nat.lt_of_lt_of_le (wf_unpack (hΨ i)).2.1 (hW i)⟩
        rw [Finset.sum_eq_single (i, v)]
        · have hv : valV i v = (Ψ i).toMvPoly := evalABPVerts_getD_prefix _ _ _ _ (wf_unpack (hΨ i)).2.1 (hW i)
          have hbi : b.val = r - i.val ∧ v.val = (Ψ i).snk := ⟨by dsimp [i]; omega, rfl⟩
          dsimp only [E₁₂, B₂₁, Matrix.map_apply, blkA21]
          rw [show (if a.val = r + 1 then φ (valV i v) else 0) = φ (valV i v) by simp [ha],
            show (if b.val = r - i.val ∧ v.val = (Ψ i).snk then (-1 : MvPolynomial (Fin n) F) ^ (i.val + 1) else 0) =
              (-1 : MvPolynomial (Fin n) F) ^ (i.val + 1) by simp [hbi.1, hbi.2], hv]
          simp only [hb, ↓reduceDIte, map_pow, map_neg, map_one]; dsimp only [i]; ring
        · intro p _ hp; dsimp only [E₁₂, B₂₁, Matrix.map_apply, blkA21]; split_ifs with hc
          · have hp1 : p.1 = i := Fin.ext (by dsimp [i]; omega)
            have hp2 : p.2 = v := Fin.ext (by dsimp [v]; rw [← hp1]; exact hc.2)
            exact absurd (Prod.ext hp1 hp2) hp
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hb, ↓reduceDIte]
        refine Finset.sum_eq_zero fun p _ => ?_
        dsimp only [E₁₂, B₂₁, Matrix.map_apply, blkA21]
        split_ifs <;> first | (simp; done) | (exfalso; have := p.1.isLt; omega)
    · rw [Finset.sum_eq_zero fun _ _ => by dsimp [E₁₂]; simp [ha], add_zero]
      dsimp [schurH, blkA11, stdValiantB]; simp only [ha, ↓reduceIte]
      by_cases har : a.val = r
      · simp [har, show ¬ (r < r ∧ b.val = r + 1) by omega]
      · simp only [har, ↓reduceIte, show a.val < r by omega, true_and]
        by_cases hba : b.val = a.val
        · simp [hba, show a.val ≠ a.val + 1 by omega]
        · by_cases hba1 : b.val = a.val + 1 <;> simp [hba, hba1]

/-- **Valiant Determinant Pencil Identity (`jan10_valiant_det_pencil`):**
`det(A.map φ - z • B) = ∑_{i=0}^r φ((Ψ i).toMvPoly) * z^i`. -/
theorem jan10_valiant_det_pencil {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (φ : MvPolynomial (Fin n) F →+* R) (z : R) :
    ((stdValiantA r Ψ).map φ - z • stdValiantB (stdValiantDim r Ψ) r).det =
      ∑ i : Fin (r + 1), φ (Ψ i).toMvPoly * z ^ i.val := by
  let M := (stdValiantA r Ψ).map φ - z • stdValiantB (stdValiantDim r Ψ) r
  have hval : ∀ c : Fin (r + 2), (stdValiantIdx r Ψ c).val = c.val := fun c => by
    simp [stdValiantIdx, finSumFinEquiv_apply_left]
  have hvalR : ∀ p : Fin (r + 1) × Fin (stdStride r Ψ),
      (stdEquiv r Ψ (Sum.inr p)).val = (r + 2) + (finProdFinEquiv p).val := fun p => by
    change (finSumFinEquiv (Sum.inr (finProdFinEquiv p))).val = _
    rw [finSumFinEquiv_apply_right]; rfl
  have hred := schur_row0_reduction r Ψ hΨ φ z (M (stdValiantIdx r Ψ 0)) fun p => by
    have hA12 : (stdValiantA r Ψ).map φ (stdValiantIdx r Ψ 0) (stdEquiv r Ψ (Sum.inr p)) = 0 := by
      have hi : stdValiantIdx r Ψ 0 = stdEquiv r Ψ (Sum.inl 0) := rfl
      dsimp [stdValiantA]; rw [hi]; simp [blkA12]
    dsimp only [M, Matrix.sub_apply, Matrix.smul_apply]; rw [hA12]
    simp only [stdValiantB, hval, hvalR, Fin.val_zero,
      show ¬ (0 < r ∧ (r + 2) + (finProdFinEquiv p).val = 0 + 1) by omega, ↓reduceIte, smul_zero, sub_zero]
  rw [Matrix.updateRow_eq_self] at hred; rw [hred]
  have hrow0 : (schurH r (fun i => φ (Ψ i).toMvPoly) z).updateRow 0
      (fun b => M (stdValiantIdx r Ψ 0) (stdValiantIdx r Ψ b)) = schurH r (fun i => φ (Ψ i).toMvPoly) z := by
    ext a b; by_cases ha0 : a = 0
    · subst ha0; rw [Matrix.updateRow_self]
      have hA0 : (stdValiantA r Ψ).map φ (stdValiantIdx r Ψ 0) (stdValiantIdx r Ψ b) = blkA11 r 0 b := by
        have hi : ∀ c : Fin (r + 2), stdValiantIdx r Ψ c = stdEquiv r Ψ (Sum.inl c) := fun _ => rfl
        dsimp [stdValiantA]; rw [hi 0, hi b]; simp [blkA11]; split_ifs <;> simp
      dsimp only [M, Matrix.sub_apply, Matrix.smul_apply]; rw [hA0]
      dsimp [schurH, blkA11, stdValiantB]; simp only [hval, Fin.val_zero, show (0 : Nat) ≠ r + 1 by omega, ↓reduceIte]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp only [Ne.symm hr0, ↓reduceIte, Nat.pos_of_ne_zero hr0, true_and]
        by_cases hb0 : b.val = 0
        · simp [hb0]
        · by_cases hb1 : b.val = 1 <;> simp [hb0, hb1]
    · exact congrFun (Matrix.updateRow_ne ha0 ..) b
  rw [hrow0]; exact det_schurH r (fun i => φ (Ψ i).toMvPoly) z

/-- **`Lemma 5` Closed-Form Valiant Eigenvector (`jan10_lem5_valiant_eigenvector`):**
For `N = A - q • B` with `∑_{i=0}^r C_i(X) q^i = 0` and `v_j = det(N[0, j])`: `N *ᵥ v = 0`,
`deg(det(N[i, j])) ≤ s * max 1 (deg q)` (safe at `deg q = 0`!), and
`∀ j : Fin r, v_{j + 1} = q^{r - (j + 1)} * (-1)^{j + 2} * C_r(X)`. -/
theorem jan10_lem5_valiant_eigenvector {F : Type} [CommRing F] {n : Nat}
    (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (q : MvPolynomial (Fin n) F) (hroot : ∑ i : Fin (r + 1), (Ψ i).toMvPoly * q ^ i.val = 0) :
    let N := stdValiantA r Ψ - q • stdValiantB (stdValiantDim r Ψ) r
    let v : Fin (stdValiantDim r Ψ) → MvPolynomial (Fin n) F := fun j => (replaceRowCol N (stdValiantIdx r Ψ 0) j).det
    N *ᵥ v = 0 ∧
    (∀ i j : Fin (stdValiantDim r Ψ), (replaceRowCol N i j).det.totalDegree ≤ stdValiantDim r Ψ * max 1 q.totalDegree) ∧
    (∀ j : Fin r, v (stdValiantIdx r Ψ ⟨j.val + 1, by omega⟩) =
      q ^ (r - (j.val + 1)) * (-1) ^ (j.val + 2) * (Ψ (Fin.last r)).toMvPoly) := by
  intro N v; have hmap : (stdValiantA r Ψ).map (RingHom.id _) = stdValiantA r Ψ := by ext; rfl
  have hN_det : N.det = 0 := by
    have hp := jan10_valiant_det_pencil r Ψ hΨ (RingHom.id _) q; rw [hmap] at hp; exact hp.trans hroot
  obtain ⟨_, _, hA_deg⟩ := jan10_prop1_valiant_pencil r Ψ
  have hN_deg : ∀ i j : Fin (stdValiantDim r Ψ), (N i j).totalDegree ≤ max 1 q.totalDegree := fun i j => by
    dsimp only [N]; rw [Matrix.sub_apply, sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (le_trans (hA_deg i j) (le_max_left _ _))
      (le_trans (totalDegree_neg_le _) ?_))
    simp only [Matrix.smul_apply, stdValiantB]; split_ifs
    · rw [smul_neg, smul_eq_mul, mul_one]; exact le_trans (totalDegree_neg_le q) (le_max_right _ _)
    · simp
  refine ⟨jan10_prop2_singular_nullvec N hN_det (stdValiantIdx r Ψ 0), fun i j => ?_, fun j => ?_⟩
  · rw [(det_replaceRowCol_eq_adjugate N i j).1]
    exact le_trans (cofactor_totalDegree_le N (max 1 q.totalDegree) hN_deg j i)
      (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
  · let j0 : Fin (r + 2) := ⟨j.val + 1, by omega⟩
    have hne_r : ∀ p : Fin (r + 1) × Fin (stdStride r Ψ), stdEquiv r Ψ (Sum.inr p) ≠ stdValiantIdx r Ψ j0 :=
      fun p h => Sum.inr_ne_inl ((stdEquiv r Ψ).injective h)
    have hinj : Function.Injective (stdValiantIdx r Ψ) := fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)
    dsimp only [v]; rw [(det_replaceRowCol_eq_adjugate N (stdValiantIdx r Ψ 0) (stdValiantIdx r Ψ j0)).1]
    have hred := schur_row0_reduction r Ψ hΨ (RingHom.id _) q
      (Pi.single (M := fun _ => MvPolynomial (Fin n) F) (stdValiantIdx r Ψ j0) 1)
      fun p => Pi.single_eq_of_ne (M := fun _ => MvPolynomial (Fin n) F) (hne_r p) 1
    rw [hmap] at hred; simp only [RingHom.id_apply] at hred; rw [hred]
    have hr0 : (fun b : Fin (r + 2) => Pi.single (M := fun _ => MvPolynomial (Fin n) F) (stdValiantIdx r Ψ j0) 1
        (stdValiantIdx r Ψ b)) = Pi.single (M := fun _ => MvPolynomial (Fin n) F) j0 1 := by
      funext b; by_cases hb : b = j0
      · subst hb; simp
      · rw [Pi.single_eq_of_ne (fun h => hb (hinj h)), Pi.single_eq_of_ne hb]
    rw [hr0, Matrix.det_succ_row_zero, Finset.sum_eq_single j0]
    · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
      have hsub : ((schurH r (fun i => (Ψ i).toMvPoly) q).updateRow 0 (Pi.single j0 1)).submatrix
          Fin.succ j0.succAbove = (schurH r (fun i => (Ψ i).toMvPoly) q).submatrix Fin.succ j0.succAbove := by
        ext a b; simp [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero a)]
      rw [hsub, det_schurH_minor0 r (fun i => (Ψ i).toMvPoly) q j, pow_succ]; ring
    · intro k _ hne; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Refutation of `s * deg(q)` at `deg(q) = 0` (`jan10_lem5_deg_zero_refutation`):**
For `r = 1`, `f = X_0 * (y - 1)`, and constant root `q = 1` (`deg(q) = 0`), `(v 1).totalDegree = 1 > 0`. -/
theorem jan10_lem5_deg_zero_refutation {F : Type} [CommRing F] [Nontrivial F] :
    ∃ (Ψ : Fin 2 → ABP F 1) (q : MvPolynomial (Fin 1) F),
      (∀ i, (Ψ i).WellFormed = true) ∧ q.totalDegree = 0 ∧ ∑ i : Fin 2, (Ψ i).toMvPoly * q ^ i.val = 0 ∧
      ¬ (((replaceRowCol (stdValiantA 1 Ψ - q • stdValiantB (stdValiantDim 1 Ψ) 1)
          (stdValiantIdx 1 Ψ 0) (stdValiantIdx 1 Ψ 1)).det).totalDegree ≤ stdValiantDim 1 Ψ * q.totalDegree) := by
  let Ψ : Fin 2 → ABP F 1 := ![abpScale (-1 : F) (abpVar 0), abpVar 0]
  have hΨ : ∀ i, (Ψ i).WellFormed = true := fun i => by
    fin_cases i
    · exact (abpScale_spec (-1 : F) (abpVar 0) (abpVar_spec 0).1).1
    · exact (abpVar_spec (F := F) 0).1
  have hroot : ∑ i : Fin 2, (Ψ i).toMvPoly * (1 : MvPolynomial (Fin 1) F) ^ i.val = 0 := by
    rw [Fin.sum_univ_two]; dsimp [Ψ]
    rw [(abpScale_spec (-1 : F) (abpVar 0) (abpVar_spec 0).1).2.2, (abpVar_spec (F := F) 0).2.2]; simp
  refine ⟨Ψ, 1, hΨ, MvPolynomial.totalDegree_one, hroot, ?_⟩
  obtain ⟨_, _, hv1⟩ := jan10_lem5_valiant_eigenvector 1 Ψ hΨ 1 hroot
  have hval := hv1 ⟨0, Nat.zero_lt_one⟩; dsimp only at hval
  have hΨ1 : (Ψ (Fin.last 1)).toMvPoly = MvPolynomial.X 0 := (abpVar_spec (F := F) 0).2.2
  rw [show (1 : Fin 3) = ⟨0 + 1, by omega⟩ from rfl, hval, hΨ1, MvPolynomial.totalDegree_one, mul_zero]
  simp only [Nat.sub_self, pow_zero, one_mul, show (-1 : MvPolynomial (Fin 1) F) ^ 2 = 1 by ring,
    MvPolynomial.totalDegree_X]; omega

end ValiantMatrix

end StandardFormValiant

end PNP.Jan10StandardABPAndValiantEigenCore
