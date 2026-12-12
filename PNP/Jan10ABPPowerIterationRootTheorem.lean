/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Vandermonde
import PNP.Jan10StandardABPAndValiantEigenCore

/-!
# Jansen (2010) Core 2: ABP Power-Iteration Root Extraction & `VBP` Degree-Dominant Root Closure

Formalizes Section 4 (`Theorem 1`, `Lemmas 6–12`, `Propositions 3–4`, `Remarks 1–2`, and
`Corollaries 1–2`) of Maurice Jansen, *"Extracting Roots of Arithmetic Circuits by Adapting
Numerical Methods"*, *ECCC* TR10-118 Rev. 2 (`https://eccc.weizmann.ac.il/report/2010/118/`):

1. **ABP Substitution, Determinant Compilation, `y`-Coefficient Extraction, & Layered `M^e u`:**
   - `abpSubst`, `abpMatrixDet` (via Mahajan–Vinay `mvDetABP` and `det_abp_eq_det`),
     `abpYCoeff` (`[y^d] Φ` via `y`-degree layering), `abpTotalDegree_le`, and linear-in-`e`
     layered multi-output `abpMatPowVec` for `(M ^ e) *ᵥ u`.
2. **Repaired FPS Newton–Girard (`Lemma 8`, `Proposition 3`), Hankel `det = Vandet²`, & `Lemma 7`:**
   - Proves `[w^i] E_rep(e_1..e_i, w) = -T_i / i` for all `i ≥ 1` where
     `E_rep(u, w) := -∑_{ℓ=1}^i (1/ℓ) (∑_{j=1}^i (-1)^{j-1} u_j w^j)^ℓ`, refutes the original
     double-sign formula (`+13/2 ≠ -5/2` at `r = 2, p = ![1, 2], i = 2`), proves
     `(hankelPowerSum r p).det = (Matrix.vandermonde p).det ^ 2`, and builds `ABP`s for `Vandet²`
     and `det(V')²`.
3. **Nonsingular `P, g, M` (`Lemma 9`), Starting Vector `u` (`Lemma 10`), & `Lemma 6`:**
   - Proves `g ≠ 0`, `M.det ≠ 0`, `deg(g), deg(M_{ij}) ≤ s²`, compiles `g, M` to `ABP`s, proves
     `det(V')² M e_{k+1} = ∑ a_i w_i` with `a_0 ≠ 0`, `deg(a_i) ≤ (2d' + 1)s²`, and completes the
     inhomogeneous power-iteration isolation `u''' = [M^e u / g^e]_{≥ κe} = a_0 p_0^e w_0` and
     exact division recovery `p_0 = (M u''')_ℓ / (g u'''_ℓ)`.
4. **Main Root Extraction (`Theorem 1`), `y`-Shift, `InVBP` Closure, & Equal-Degree Witness:**
   - Handles `r = 1` directly (`p_0 = -C_0 / C_1`), constructively strips `[y^r] f` and any `y`-factor
     (`p_k = 0`) while keeping nonzero constant roots intact (zero unfactored constant-root
     division), supports `y ← y + p_0(0)` shifts, derives `InVBP` closure, and exhibits the
     equal-degree non-isolation witness `p_0 = X_0, p_1 = -X_0`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.Jan10ABPPowerIterationRootTheorem

open scoped BigOperators Matrix Ring
open Matrix MvPolynomial
open PNP.IdealProofSystem PNP.AlgebraicNaturalProofsCore PNP.WeaklySkewAndABPEquivCore
open PNP.MahajanVinayDetCore PNP.PlanarBipartiteMatchingsCore
open PNP.StrassenHomogenizationCore PNP.Jan10StandardABPAndValiantEigenCore

/-! ## Section 1: ABP Substitution, Determinant Compilation, `y`-Extraction, & Layered `M^e u` -/

section ABPInfrastructure

private def shiftE {F : Type} {n : Nat} (off : Nat) (l : List (ABPEdge F n)) : List (ABPEdge F n) :=
  l.map fun e => { u := off + e.u, v := off + e.v, label := e.label }

private theorem filter_shift_same {F : Type} {n : Nat} (off k : Nat) (l : List (ABPEdge F n)) :
    (shiftE off l).filter (fun e => e.v == off + k) = shiftE off (l.filter fun e => e.v == k) := by
  dsimp [shiftE]; rw [List.filter_map]; congr 2; funext e; simp [beq_iff_eq]

private theorem filter_v_nil {F : Type} {n : Nat} (l : List (ABPEdge F n)) (t : Nat)
    (hne : ∀ e ∈ l, e.v ≠ t) : l.filter (fun e => e.v == t) = [] := by
  rw [List.filter_eq_nil_iff]; intro e he; simp [beq_iff_eq, hne e he]

private theorem filter_range_eq (m k : Nat) :
    (List.range m).filter (fun j => j == k) = if k < m then [k] else [] := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.filter_append, ih]; simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
      by_cases hkm : k = m
      · subst hkm; simp
      · by_cases hlt : k < m <;> simp [hkm, Ne.symm hkm, hlt, show k < m + 1 ↔ k < m by omega]

/-- Two-vertex `ABP F n` computing a single `ABPLabel F n`. -/
def abpOfLabel {F : Type} {n : Nat} (lbl : ABPLabel F n) : ABP F n :=
  { numVerts := 2, src := 0, snk := 1, edges := [{ u := 0, v := 1, label := lbl }] }

/-- Specification of `abpOfLabel`. -/
theorem abpOfLabel_spec {F : Type} [CommRing F] {n : Nat} (lbl : ABPLabel F n) :
    (abpOfLabel lbl).WellFormed = true ∧ (abpOfLabel lbl).size = 4 ∧
    (abpOfLabel lbl).toMvPoly = lbl.eval MvPolynomial.C MvPolynomial.X :=
  ⟨by simp [abpOfLabel, ABP.WellFormed], rfl,
   by simp [abpOfLabel, ABP.toMvPoly, ABP.evalRing, evalABPVerts, stepABPVal, List.getD]⟩

/-- Repeated multiplication `A ^ e` of an `ABP F n` in size `≤ 4 + e * A.size`. -/
def abpPow {F : Type} [One F] {n : Nat} (A : ABP F n) : Nat → ABP F n
  | 0 => abpConst n 1
  | e + 1 => abpMul A (abpPow A e)

/-- Specification of `abpPow`. -/
theorem abpPow_spec {F : Type} [CommRing F] {n : Nat} (A : ABP F n) (hA : A.WellFormed = true) :
    ∀ e : Nat, (abpPow A e).WellFormed = true ∧ (abpPow A e).size = 4 + e * A.size ∧
      (abpPow A e).toMvPoly = A.toMvPoly ^ e
  | 0 => by
      obtain ⟨h1, h2, h3⟩ := abpConst_spec n (1 : F)
      exact ⟨h1, by dsimp [abpPow]; omega, by dsimp [abpPow]; rw [h3]; simp⟩
  | e + 1 => by
      obtain ⟨h1, h2, h3⟩ := abpPow_spec A hA e
      obtain ⟨m1, m2, m3⟩ := abpMul_spec A (abpPow A e) hA h1
      exact ⟨m1, by dsimp [abpPow]; rw [m2, h2]; ring, by dsimp [abpPow]; rw [m3, h3, pow_succ']⟩

/-- Finite list sum of `ABP F n`s via `abpAdd`. -/
def abpSumList {F : Type} [Zero F] [One F] {n : Nat} : List (ABP F n) → ABP F n
  | [] => abpConst n 0
  | A :: As => abpAdd A (abpSumList As)

/-- Specification of `abpSumList`. -/
theorem abpSumList_spec {F : Type} [CommRing F] {n : Nat} :
    ∀ (l : List (ABP F n)) (_ : ∀ A ∈ l, A.WellFormed = true),
    (abpSumList l).WellFormed = true ∧
    (abpSumList l).size = 4 + 5 * l.length + (l.map ABP.size).sum ∧
    (abpSumList l).toMvPoly = (l.map ABP.toMvPoly).sum
  | [], _ => by
      obtain ⟨h1, h2, h3⟩ := abpConst_spec n (0 : F)
      exact ⟨h1, by simp [abpSumList, h2], by simp [abpSumList, h3]⟩
  | A :: As, hl => by
      have hA := hl A (List.mem_cons_self ..)
      obtain ⟨h1, h2, h3⟩ := abpSumList_spec As fun B hB => hl B (List.mem_cons_of_mem _ hB)
      obtain ⟨a1, a2, a3⟩ := abpAdd_spec A (abpSumList As) hA h1
      exact ⟨a1, by dsimp [abpSumList]; rw [a2, h2]; simp; omega,
        by dsimp [abpSumList]; rw [a3, h3]; simp⟩

/-- Finite `Fin m` sum `∑ i : Fin m, B i` of `ABP F n`s. -/
def abpFinSum {F : Type} [Zero F] [One F] {n m : Nat} (B : Fin m → ABP F n) : ABP F n :=
  abpSumList ((List.finRange m).map B)

/-- Specification of `abpFinSum`. -/
theorem abpFinSum_spec {F : Type} [CommRing F] {n m : Nat} (B : Fin m → ABP F n)
    (hB : ∀ i, (B i).WellFormed = true) :
    (abpFinSum B).WellFormed = true ∧
    (abpFinSum B).size = 4 + 5 * m + ∑ i : Fin m, (B i).size ∧
    (abpFinSum B).toMvPoly = ∑ i : Fin m, (B i).toMvPoly := by
  have hmem : ∀ A ∈ (List.finRange m).map B, A.WellFormed = true := fun A hA => by
    rcases List.mem_map.mp hA with ⟨i, _, rfl⟩; exact hB i
  obtain ⟨h1, h2, h3⟩ := abpSumList_spec ((List.finRange m).map B) hmem
  have hsum : ∀ {α : Type} [AddCommMonoid α] (f : Fin m → α),
      ((List.finRange m).map f).sum = ∑ i : Fin m, f i := fun f => by
    rw [← Fin.sum_univ_def]
  refine ⟨h1, ?_, ?_⟩
  · dsimp only [abpFinSum]; rw [h2, List.length_map, List.length_finRange, List.map_map]
    exact congrArg (4 + 5 * m + ·) (hsum fun i => (B i).size)
  · dsimp only [abpFinSum]; rw [h3, List.map_map]; exact hsum fun i => (B i).toMvPoly

/-- Lift an `ABP F n` into `ABP F (n + 1)` via `Fin.castSucc`. -/
def abpLiftX {F : Type} {n : Nat} (A : ABP F n) : ABP F (n + 1) :=
  { numVerts := A.numVerts, src := A.src, snk := A.snk
    edges := A.edges.map fun e =>
      { u := e.u, v := e.v
        label := match e.label with
          | .const c => .const c | .var i => .var i.castSucc | .scaleVar c i => .scaleVar c i.castSucc } }

/-- Specification of `abpLiftX`. -/
theorem abpLiftX_spec {F : Type} [CommRing F] {n : Nat} (A : ABP F n) (hA : A.WellFormed = true) :
    (abpLiftX A).WellFormed = true ∧ (abpLiftX A).size = A.size ∧
    (abpLiftX A).toMvPoly = MvPolynomial.rename Fin.castSucc A.toMvPoly := by
  obtain ⟨hsrc, hsnk, he⟩ := wf_unpack hA
  refine ⟨by dsimp [abpLiftX]; simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
               List.all_eq_true, List.mem_map]; exact ⟨⟨hsrc, hsnk⟩, fun _ ⟨e, m, h⟩ => h ▸ he e m⟩,
    by simp [abpLiftX, ABP.size], ?_⟩
  rw [show MvPolynomial.rename Fin.castSucc A.toMvPoly =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i.castSucc) A.toMvPoly by
    simp [MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]; rfl,
    abp_eval₂Hom_toMvPoly A hA]; unfold ABP.toMvPoly ABP.evalRing abpLiftX
  suffices h : ∀ m : Nat, evalABPVerts A.src (A.edges.map fun e =>
      { u := e.u, v := e.v
        label := match e.label with
          | .const c => .const c | .var i => .var i.castSucc | .scaleVar c i => .scaleVar c i.castSucc })
      MvPolynomial.C MvPolynomial.X m =
      evalABPVerts A.src A.edges MvPolynomial.C (fun i => MvPolynomial.X i.castSucc) m by
    rw [h A.numVerts]
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [evalABPVerts]; rw [ih]; congr 2; dsimp only [stepABPVal]
      have hlen : ∀ {R : Type} [CommRing R] {k : Nat} (s : Nat) (es : List (ABPEdge F k))
          (φ : F →+* R) (x : Fin k → R) (t : Nat), (evalABPVerts s es φ x t).length = t := by
        intro R _ k s es φ x t; induction t with | zero => rfl | succ t iht => simp [evalABPVerts, iht]
      rw [hlen, List.filter_map, List.map_map]; congr 1; congr 1
      refine List.map_congr_left fun e _ => ?_; simp only [Function.comp_apply]
      congr 1; cases e.label <;> simp [ABPLabel.eval]

/-- Total degree of any well-formed `ABP F n` is at most `A.numVerts`. -/
theorem abpTotalDegree_le {F : Type} [CommRing F] {n : Nat} (A : ABP F n) (hA : A.WellFormed = true) :
    A.toMvPoly.totalDegree ≤ A.numVerts := by
  obtain ⟨_, hsnk, he⟩ := wf_unpack hA; have hAu : ∀ e ∈ A.edges, e.u < e.v := fun e m => (he e m).1
  have hXle : ∀ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) F).totalDegree ≤ 1 := fun k => by
    simpa [MvPolynomial.X] using
      le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single k 1) (1 : F)) (by simp)
  have hlbl : ∀ lbl : ABPLabel F n, (lbl.eval MvPolynomial.C MvPolynomial.X).totalDegree ≤ 1 := fun lbl => by
    cases lbl with
    | const _ => simp [ABPLabel.eval]
    | var k => exact hXle k
    | scaleVar _ k => refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; simp [hXle k]
  suffices hv : ∀ v < A.numVerts,
      ((evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD v 0).totalDegree ≤ v from
    le_trans (hv A.snk hsnk) (Nat.le_of_lt hsnk)
  intro v hv; induction v using Nat.strong_induction_on with
  | h v ih =>
      rw [evalABPVerts_getD_step_of_wf A.src A.edges hAu _ _ hv]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by split_ifs <;> simp) ?_)
      have hl : ∀ l : List (ABPEdge F n), (∀ e ∈ l, e.u < v) →
          ((l.map fun e => (evalABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD e.u 0 *
            e.label.eval MvPolynomial.C MvPolynomial.X).sum).totalDegree ≤ v := fun l hl => by
        induction l with
        | nil => simp
        | cons e tl ihtl =>
            have heb := hl e (List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons]
            refine le_trans (MvPolynomial.totalDegree_add _ _)
              (max_le ?_ (ihtl fun e' m => hl e' (List.mem_cons_of_mem _ m)))
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            have h1 := ih e.u heb (Nat.lt_trans heb hv); have h2 := hlbl e.label; omega
      exact hl _ fun e hm => by simp only [List.mem_filter, beq_iff_eq] at hm; exact hm.2 ▸ (he e hm.1).1

private def foldMax {α : Type} (f : α → Nat) (base : Nat) : List α → Nat
  | [] => base
  | a :: as => max (f a) (foldMax f base as)

private theorem le_foldMax_base {α : Type} (f : α → Nat) (base : Nat) : ∀ l : List α, base ≤ foldMax f base l
  | [] => le_refl _
  | _ :: as => le_trans (le_foldMax_base f base as) (le_max_right _ _)

private theorem le_foldMax_mem {α : Type} (f : α → Nat) (base : Nat) :
    ∀ {l : List α} {a : α}, a ∈ l → f a ≤ foldMax f base l
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: bs, a, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · exact le_max_left _ _
      · exact le_trans (le_foldMax_mem f base hm) (le_max_right _ _)

private theorem foldMax_le {α : Type} (f : α → Nat) (base B : Nat) (hb : base ≤ B) :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ B) → foldMax f base l ≤ B
  | [], _ => hb
  | a :: _as, h =>
      max_le (h a (List.mem_cons_self ..)) (foldMax_le f base B hb fun x hx => h x (List.mem_cons_of_mem _ hx))

private def substEdge {F : Type} [One F] {m n : Nat} (S W idx : Nat)
    (G : Fin m → ABP F n) (e : ABPEdge F m) : List (ABPEdge F n) :=
  match e.label with
  | .const c => [{ u := e.u * S, v := e.v * S, label := .const c }]
  | .var j =>
      let off := e.u * S + 1 + idx * W
      [{ u := e.u * S, v := off + (G j).src, label := .const 1 }] ++
      shiftE off (G j).edges ++
      [{ u := off + (G j).snk, v := e.v * S, label := .const 1 }]
  | .scaleVar c j =>
      let off := e.u * S + 1 + idx * W
      [{ u := e.u * S, v := off + (G j).src, label := .const c }] ++
      shiftE off (G j).edges ++
      [{ u := off + (G j).snk, v := e.v * S, label := .const 1 }]

private def substEdges {F : Type} [One F] {m n : Nat} (S W : Nat) (G : Fin m → ABP F n) :
    Nat → List (ABPEdge F m) → List (ABPEdge F n)
  | _, [] => []
  | idx, e :: es => substEdge S W idx G e ++ substEdges S W G (idx + 1) es

/-- Variable substitution `A(G_0, ..., G_{m-1})` splicing private copies of `G j` into each edge of `A`. -/
def abpSubst {F : Type} [One F] {m n : Nat} (A : ABP F m) (G : Fin m → ABP F n) : ABP F n :=
  let W := foldMax (fun j : Fin m => (G j).numVerts) 1 (List.finRange m)
  let S := 1 + A.edges.length * W
  { numVerts := A.numVerts * S, src := A.src * S, snk := A.snk * S
    edges := substEdges S W G 0 A.edges }

/-- Exact polynomial and size specification of `abpSubst`. -/
theorem abpSubst_spec {F : Type} [CommRing F] {m n : Nat} (A : ABP F m) (G : Fin m → ABP F n)
    (hA : A.WellFormed = true) (hG : ∀ j, (G j).WellFormed = true) (M : Nat) (hM : ∀ j, (G j).size ≤ M) :
    (abpSubst A G).WellFormed = true ∧
    (abpSubst A G).size ≤ 2 * A.size ^ 2 * (M + 2) ∧
    (abpSubst A G).toMvPoly = MvPolynomial.eval₂Hom MvPolynomial.C (fun j => (G j).toMvPoly) A.toMvPoly := by
  obtain ⟨hAsrc, hAsnk, hAe⟩ := wf_unpack hA
  dsimp only [abpSubst]
  have hW1 : 1 ≤ foldMax (fun j : Fin m => (G j).numVerts) 1 (List.finRange m) :=
    le_foldMax_base (fun j : Fin m => (G j).numVerts) 1 _
  have hWj : ∀ j : Fin m, (G j).numVerts ≤ foldMax (fun j : Fin m => (G j).numVerts) 1 (List.finRange m) :=
    fun j => le_foldMax_mem (fun j : Fin m => (G j).numVerts) 1 (List.mem_finRange j)
  have hWM : foldMax (fun j : Fin m => (G j).numVerts) 1 (List.finRange m) ≤ M + 1 :=
    foldMax_le (fun j : Fin m => (G j).numVerts) 1 (M + 1) (by omega) fun j _ => by
      have := hM j; dsimp [ABP.size] at this; omega
  generalize foldMax (fun j : Fin m => (G j).numVerts) 1 (List.finRange m) = W at hW1 hWj hWM ⊢
  set S := 1 + A.edges.length * W with hS_def
  have hS1 : 1 ≤ S := by omega
  have hEdgeWf : ∀ (idx : Nat) (e : ABPEdge F m), e.u < e.v → e.v < A.numVerts → idx < A.edges.length →
      ∀ e' ∈ substEdge S W idx G e, e'.u < e'.v ∧ e'.v < A.numVerts * S := by
    intro idx e huv hv hidx e' he'
    have hstep : e.u * S + S ≤ e.v * S := by
      have : (e.u + 1) * S ≤ e.v * S := Nat.mul_le_mul_right S huv; linarith
    have hvS : e.v * S < A.numVerts * S := Nat.mul_lt_mul_of_pos_right hv hS1
    have hidxW : idx * W + W ≤ A.edges.length * W := by
      have := Nat.mul_le_mul_right W hidx; linarith
    cases hlbl : e.label with
    | const c =>
        simp only [substEdge, hlbl, List.mem_singleton] at he'; subst he'
        exact ⟨Nat.mul_lt_mul_of_pos_right huv hS1, hvS⟩
    | var j =>
        obtain ⟨hjs, hjk, hje⟩ := wf_unpack (hG j); have hjw := hWj j
        simp only [substEdge, hlbl, shiftE, List.mem_append, List.mem_singleton, List.mem_map] at he'
        rcases he' with (rfl | ⟨e0, he0, rfl⟩) | rfl
        · dsimp; omega
        · have := hje e0 he0; dsimp; omega
        · dsimp; omega
    | scaleVar c j =>
        obtain ⟨hjs, hjk, hje⟩ := wf_unpack (hG j); have hjw := hWj j
        simp only [substEdge, hlbl, shiftE, List.mem_append, List.mem_singleton, List.mem_map] at he'
        rcases he' with (rfl | ⟨e0, he0, rfl⟩) | rfl
        · dsimp; omega
        · have := hje e0 he0; dsimp; omega
        · dsimp; omega
  have hListWf : ∀ (idx : Nat) (es : List (ABPEdge F m)),
      (∀ e ∈ es, e.u < e.v ∧ e.v < A.numVerts) → idx + es.length ≤ A.edges.length →
      (∀ e' ∈ substEdges S W G idx es, e'.u < e'.v ∧ e'.v < A.numVerts * S) ∧
      (substEdges S W G idx es).length ≤ es.length * (M + 2) := by
    intro idx es; induction es generalizing idx with
    | nil => intro _ _; exact ⟨fun _ h => absurd h List.not_mem_nil, by simp [substEdges]⟩
    | cons e es ih =>
        intro hes hlen
        have he0 := hes e (List.mem_cons_self ..)
        obtain ⟨hwfR, hlenR⟩ := ih (idx + 1) (fun x hx => hes x (List.mem_cons_of_mem _ hx)) (by simp at hlen; omega)
        refine ⟨fun e' hm => ?_, ?_⟩
        · rcases List.mem_append.mp hm with hL | hR
          · exact hEdgeWf idx e he0.1 he0.2 (by simp at hlen; omega) e' hL
          · exact hwfR e' hR
        · have hse : (substEdge S W idx G e).length ≤ M + 2 := by
            cases hlbl : e.label with
            | const c => simp [substEdge, hlbl]
            | var j => have := hM j; simp [substEdge, hlbl, shiftE, ABP.size] at this ⊢; omega
            | scaleVar c j => have := hM j; simp [substEdge, hlbl, shiftE, ABP.size] at this ⊢; omega
          simp only [substEdges, List.length_append, List.length_cons]; nlinarith
  obtain ⟨hEwf, hElen⟩ := hListWf 0 A.edges hAe (by omega)
  have hwf : (ABP.mk (A.numVerts * S) (A.src * S) (A.snk * S)
      (substEdges S W G 0 A.edges)).WellFormed = true := by
    simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨Nat.mul_lt_mul_of_pos_right hAsrc hS1, Nat.mul_lt_mul_of_pos_right hAsnk hS1⟩, hEwf⟩
  refine ⟨hwf, ?_, ?_⟩
  · change A.numVerts * S + (substEdges S W G 0 A.edges).length + 1 ≤ 2 * A.size ^ 2 * (M + 2)
    have hAsz : A.size = A.numVerts + A.edges.length + 1 := rfl
    have h1 : A.numVerts * S ≤ A.numVerts + A.numVerts * A.edges.length * (M + 1) := by
      rw [hS_def, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hWM) _
    have h2 : A.numVerts * A.edges.length ≤ A.size ^ 2 := by rw [hAsz]; nlinarith
    have h3 : A.numVerts + A.edges.length + 1 ≤ A.size ^ 2 := by rw [hAsz]; nlinarith
    have h4 := Nat.mul_le_mul_right (M + 1) h2
    have h5 : A.edges.length * (M + 2) ≤ A.size ^ 2 * (M + 2) :=
      Nat.mul_le_mul_right (M + 2) (by rw [hAsz]; nlinarith)
    have h6 : A.numVerts + 1 ≤ A.size ^ 2 := by rw [hAsz]; nlinarith
    nlinarith
  · let Eall := substEdges S W G 0 A.edges
    have hCu : ∀ e' ∈ Eall, e'.u < e'.v := fun e' hm => (hEwf e' hm).1
    let N := A.numVerts * S
    let valC := evalABPVerts (A.src * S) Eall MvPolynomial.C MvPolynomial.X N
    have hnotMulS : ∀ (u idx k : Nat), idx < A.edges.length → k < W → ∀ v : Nat, u * S + 1 + idx * W + k ≠ v * S := by
      intro u idx k hidx hk v heq
      have hlt : 1 + idx * W + k < S := by
        have h1 := Nat.mul_le_mul_right W hidx; rw [Nat.succ_mul] at h1; omega
      rcases lt_trichotomy u v with h | rfl | h
      · have h1 := Nat.mul_le_mul_right S h; rw [Nat.succ_mul] at h1; omega
      · omega
      · have h1 := Nat.mul_le_mul_right S h; rw [Nat.succ_mul] at h1; omega
    have hslotInj : ∀ (u₁ u₂ idx₁ idx₂ k₁ k₂ : Nat),
        idx₁ < A.edges.length → idx₂ < A.edges.length → k₁ < W → k₂ < W →
        u₁ * S + 1 + idx₁ * W + k₁ = u₂ * S + 1 + idx₂ * W + k₂ → idx₁ = idx₂ := by
      intro u₁ u₂ idx₁ idx₂ k₁ k₂ h1 h2 hk1 hk2 heq
      have hb1 : 1 + idx₁ * W + k₁ < S := by
        have hm := Nat.mul_le_mul_right W h1; rw [Nat.succ_mul] at hm; omega
      have hb2 : 1 + idx₂ * W + k₂ < S := by
        have hm := Nat.mul_le_mul_right W h2; rw [Nat.succ_mul] at hm; omega
      have hu : u₁ = u₂ := by
        rcases lt_trichotomy u₁ u₂ with h | rfl | h
        · have hm := Nat.mul_le_mul_right S h; rw [Nat.succ_mul] at hm; omega
        · rfl
        · have hm := Nat.mul_le_mul_right S h; rw [Nat.succ_mul] at hm; omega
      subst hu
      rcases lt_trichotomy idx₁ idx₂ with h | rfl | h
      · have hm := Nat.mul_le_mul_right W h; rw [Nat.succ_mul] at hm; omega
      · rfl
      · have hm := Nat.mul_le_mul_right W h; rw [Nat.succ_mul] at hm; omega
    have hfiltSlot : ∀ (u₀ idx₀ k₀ : Nat) (hk₀ : k₀ < W) (hidx₀ : idx₀ < A.edges.length)
        (idx : Nat) (es : List (ABPEdge F m)) (_ : idx + es.length ≤ A.edges.length),
        ((substEdges S W G idx es).filter fun e' => e'.v == u₀ * S + 1 + idx₀ * W + k₀) =
        if h : idx ≤ idx₀ ∧ idx₀ < idx + es.length then
          (substEdge S W idx₀ G (es[idx₀ - idx]'(by omega))).filter fun e' => e'.v == u₀ * S + 1 + idx₀ * W + k₀
        else [] := by
      intro u₀ idx₀ k₀ hk₀ hidx₀ idx es hlen
      induction es generalizing idx with
      | nil => simp [substEdges]
      | cons e es ih =>
          simp only [substEdges, List.filter_append]
          have hdisj : ∀ (i1 : Nat) (e1 : ABPEdge F m), i1 < A.edges.length → i1 ≠ idx₀ →
              ((substEdge S W i1 G e1).filter fun e' => e'.v == u₀ * S + 1 + idx₀ * W + k₀) = [] := by
            intro i1 e1 hi1 hne
            refine filter_v_nil _ _ fun e' hm => ?_
            cases hlbl : e1.label with
            | const c =>
                simp only [substEdge, hlbl, List.mem_singleton] at hm; subst hm
                exact (hnotMulS u₀ idx₀ k₀ hidx₀ hk₀ e1.v).symm
            | var j =>
                obtain ⟨hjs, _, hje⟩ := wf_unpack (hG j); have hjw := hWj j
                simp only [substEdge, hlbl, shiftE, List.mem_append, List.mem_singleton, List.mem_map] at hm
                rcases hm with (rfl | ⟨e0, he0, rfl⟩) | rfl
                · intro heq; exact hne (hslotInj _ _ _ _ _ _ hi1 hidx₀ (by omega) hk₀ heq)
                · have := (hje e0 he0).2; intro heq; exact hne (hslotInj _ _ _ _ _ _ hi1 hidx₀ (by omega) hk₀ heq)
                · exact (hnotMulS u₀ idx₀ k₀ hidx₀ hk₀ e1.v).symm
            | scaleVar c j =>
                obtain ⟨hjs, _, hje⟩ := wf_unpack (hG j); have hjw := hWj j
                simp only [substEdge, hlbl, shiftE, List.mem_append, List.mem_singleton, List.mem_map] at hm
                rcases hm with (rfl | ⟨e0, he0, rfl⟩) | rfl
                · intro heq; exact hne (hslotInj _ _ _ _ _ _ hi1 hidx₀ (by omega) hk₀ heq)
                · have := (hje e0 he0).2; intro heq; exact hne (hslotInj _ _ _ _ _ _ hi1 hidx₀ (by omega) hk₀ heq)
                · exact (hnotMulS u₀ idx₀ k₀ hidx₀ hk₀ e1.v).symm
          have ih' := ih (idx + 1) (by simp at hlen; omega)
          by_cases hEq : idx = idx₀
          · subst hEq
            have hnot : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + es.length) := by omega
            have hyes : idx ≤ idx ∧ idx < idx + (e :: es).length := by simp
            rw [ih']
            simp only [hnot, hyes, and_self, ↓reduceDIte, List.append_nil, Nat.sub_self, List.getElem_cons_zero]
          · rw [hdisj idx e (by simp at hlen; omega) hEq, List.nil_append, ih']
            by_cases h1 : idx + 1 ≤ idx₀ ∧ idx₀ < idx + 1 + es.length
            · have h2 : idx ≤ idx₀ ∧ idx₀ < idx + (e :: es).length := by simp; omega
              simp only [h1, h2, ↓reduceDIte]
              have hidx_eq : idx₀ - idx = (idx₀ - (idx + 1)) + 1 := by omega
              let l := e :: es
              have hel : l[idx₀ - idx]'(by dsimp [l]; simp; omega) = es[idx₀ - (idx + 1)]'(by omega) := by
                dsimp [l]; simp [hidx_eq]
              exact congrArg (fun x => (substEdge S W idx₀ G x).filter fun e' =>
                e'.v == u₀ * S + 1 + idx₀ * W + k₀) hel.symm
            · have h2 : ¬ (idx ≤ idx₀ ∧ idx₀ < idx + (e :: es).length) := by simp; omega
              simp only [h1, h2, ↓reduceDIte]
    have hEmbed : ∀ (idx : Nat) (hidx : idx < A.edges.length) (j : Fin m) (c : F)
        (hlbl : (A.edges[idx]'hidx).label = .var j ∧ c = 1 ∨ (A.edges[idx]'hidx).label = .scaleVar c j),
        valC.getD ((A.edges[idx]'hidx).u * S + 1 + idx * W + (G j).snk) 0 =
          valC.getD ((A.edges[idx]'hidx).u * S) 0 * MvPolynomial.C c * (G j).toMvPoly := by
      intro idx hidx j c hlbl
      let e := A.edges[idx]'hidx
      have he_mem : e ∈ A.edges := List.getElem_mem hidx
      have he_b := hAe e he_mem
      let off := e.u * S + 1 + idx * W
      have hN_le : off + (G j).numVerts ≤ N := by
        have hjw := hWj j
        have h1 := Nat.mul_le_mul_right W hidx; rw [Nat.succ_mul] at h1
        have h2 := Nat.mul_le_mul_right S he_b.1; rw [Nat.succ_mul] at h2
        have h3 := Nat.mul_le_mul_right S he_b.2; rw [Nat.succ_mul] at h3
        dsimp [off, N]; omega
      refine evalABPVerts_offset_embed (A.src * S) Eall hCu MvPolynomial.C MvPolynomial.X N off (G j) (hG j)
        hN_le (fun k hk => hnotMulS e.u idx k hidx (Nat.lt_of_lt_of_le hk (hWj j)) A.src)
        (valC.getD (e.u * S) 0 * MvPolynomial.C c) (fun k hk => ?_) (G j).snk (wf_unpack (hG j)).2.1
      have hfl := hfiltSlot e.u idx k (Nat.lt_of_lt_of_le hk (hWj j)) hidx 0 A.edges (by omega)
      simp only [Nat.zero_le, Nat.zero_add, hidx, and_self, ↓reduceDIte, Nat.sub_zero] at hfl
      change ((Eall.filter fun e' => e'.v == off + k).map _).sum = _
      rw [hfl]
      have hmain : ∀ (c0 : F),
          ((([({ u := e.u * S, v := off + (G j).src, label := .const c0 } : ABPEdge F n)] ++ shiftE off (G j).edges ++
            [({ u := off + (G j).snk, v := e.v * S, label := .const 1 } : ABPEdge F n)]).filter
              fun e' => e'.v == off + k).map fun e' =>
                valC.getD e'.u 0 * e'.label.eval MvPolynomial.C MvPolynomial.X).sum =
          (if k = (G j).src then valC.getD (e.u * S) 0 * MvPolynomial.C c0 else 0) +
          (((G j).edges.filter fun e' => e'.v == k).map fun e' =>
            valC.getD (off + e'.u) 0 * e'.label.eval MvPolynomial.C MvPolynomial.X).sum := fun c0 => by
        rw [List.filter_append, List.filter_append, filter_shift_same,
          filter_v_nil [({ u := off + (G j).snk, v := e.v * S, label := .const 1 } : ABPEdge F n)] (off + k)
            (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
                exact (hnotMulS e.u idx k hidx (Nat.lt_of_lt_of_le hk (hWj j)) e.v).symm),
          List.append_nil, List.map_append, List.sum_append]
        congr 1
        · by_cases hks : k = (G j).src
          · subst hks; simp [ABPLabel.eval]
          · simp only [hks, ↓reduceIte, List.filter_singleton,
              beq_eq_false_iff_ne.mpr (show off + (G j).src ≠ off + k by omega),
              Bool.cond_false, List.map_nil, List.sum_nil]
        · dsimp [shiftE]; rw [List.map_map]; rfl
      rcases hlbl with ⟨hl, rfl⟩ | hl
      · change (((substEdge S W idx G e).filter fun e' => e'.v == off + k).map _).sum = _
        dsimp only [substEdge]; rw [hl]; exact hmain 1
      · change (((substEdge S W idx G e).filter fun e' => e'.v == off + k).map _).sum = _
        dsimp only [substEdge]; rw [hl]; exact hmain c
    have hfiltOrig : ∀ (v : Nat) (idx : Nat) (es : List (ABPEdge F m))
        (hlen : idx + es.length ≤ A.edges.length)
        (hagree : ∀ t (ht : t < es.length), es[t]'ht = A.edges[idx + t]'(by omega)),
        ((substEdges S W G idx es).filter fun e' => e'.v == v * S).map
            (fun e' => valC.getD e'.u 0 * e'.label.eval MvPolynomial.C MvPolynomial.X) =
        ((es.filter fun e => e.v == v).map fun e =>
          valC.getD (e.u * S) 0 * e.label.eval MvPolynomial.C (fun j => (G j).toMvPoly)) := by
      intro v idx es hlen hagree
      induction es generalizing idx with
      | nil => simp [substEdges]
      | cons e es ih =>
          have hhead : e = A.edges[idx]'(by simp at hlen; omega) := by
            have h0 := hagree 0 (by simp); simpa using h0
          have htail := ih (idx + 1) (by simp at hlen; omega) fun t ht => by
            have := hagree (t + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
          simp only [substEdges, List.filter_append, List.map_append, List.filter_cons, htail]
          have h1 : (((substEdge S W idx G e).filter fun e' => e'.v == v * S).map
                fun e' => valC.getD e'.u 0 * e'.label.eval MvPolynomial.C MvPolynomial.X) =
              if (e.v == v) = true then
                [valC.getD (e.u * S) 0 * e.label.eval MvPolynomial.C (fun j => (G j).toMvPoly)]
              else [] := by
            have hidx_lt : idx < A.edges.length := by simp at hlen; omega
            cases hlbl : e.label with
            | const c =>
                simp only [substEdge, hlbl, List.filter_singleton, beq_iff_eq, ABPLabel.eval]
                by_cases hvv : e.v = v
                · subst hvv; simp
                · have hne : e.v * S ≠ v * S := fun h => hvv (Nat.eq_of_mul_eq_mul_right hS1 h)
                  simp [hvv, hne]
            | var j =>
                obtain ⟨hjs, _, hje⟩ := wf_unpack (hG j); have hjw := hWj j
                simp only [substEdge, hlbl, List.filter_append]
                rw [filter_v_nil
                  [({ u := e.u * S, v := e.u * S + 1 + idx * W + (G j).src, label := .const 1 } : ABPEdge F n)]
                    (v * S) (by intro y hy; simp only [List.mem_singleton] at hy; subst hy
                                exact hnotMulS e.u idx (G j).src hidx_lt (Nat.lt_of_lt_of_le hjs hjw) v),
                  filter_v_nil (shiftE (e.u * S + 1 + idx * W) (G j).edges) (v * S)
                    (by intro y hy; simp only [shiftE, List.mem_map] at hy; rcases hy with ⟨e0, he0, rfl⟩
                        exact hnotMulS e.u idx e0.v hidx_lt (Nat.lt_of_lt_of_le (hje e0 he0).2 hjw) v)]
                simp only [List.nil_append, List.filter_singleton, beq_iff_eq, ABPLabel.eval]
                by_cases hvv : e.v = v
                · subst hvv
                  simp only [beq_self_eq_true, Bool.cond_true, ↓reduceIte, List.map_singleton,
                    ABPLabel.eval, map_one, mul_one]
                  have hemb := hEmbed idx hidx_lt j 1 (Or.inl ⟨by rw [← hhead]; exact hlbl, rfl⟩)
                  simp only [← hhead, map_one, mul_one] at hemb; exact congrArg (· :: []) hemb
                · have hne : e.v * S ≠ v * S := fun h => hvv (Nat.eq_of_mul_eq_mul_right hS1 h)
                  simp [hvv, hne, beq_eq_false_iff_ne.mpr hne]
            | scaleVar c j =>
                obtain ⟨hjs, _, hje⟩ := wf_unpack (hG j); have hjw := hWj j
                simp only [substEdge, hlbl, List.filter_append]
                rw [filter_v_nil
                  [({ u := e.u * S, v := e.u * S + 1 + idx * W + (G j).src, label := .const c } : ABPEdge F n)]
                    (v * S) (by intro y hy; simp only [List.mem_singleton] at hy; subst hy
                                exact hnotMulS e.u idx (G j).src hidx_lt (Nat.lt_of_lt_of_le hjs hjw) v),
                  filter_v_nil (shiftE (e.u * S + 1 + idx * W) (G j).edges) (v * S)
                    (by intro y hy; simp only [shiftE, List.mem_map] at hy; rcases hy with ⟨e0, he0, rfl⟩
                        exact hnotMulS e.u idx e0.v hidx_lt (Nat.lt_of_lt_of_le (hje e0 he0).2 hjw) v)]
                simp only [List.nil_append, List.filter_singleton, beq_iff_eq, ABPLabel.eval]
                by_cases hvv : e.v = v
                · subst hvv
                  simp only [beq_self_eq_true, Bool.cond_true, ↓reduceIte, List.map_singleton,
                    ABPLabel.eval, map_one, mul_one]
                  have hemb := hEmbed idx hidx_lt j c (Or.inr (by rw [← hhead]; exact hlbl))
                  simp only [← hhead] at hemb; rw [hemb, mul_assoc]
                · have hne : e.v * S ≠ v * S := fun h => hvv (Nat.eq_of_mul_eq_mul_right hS1 h)
                  simp [hvv, hne, beq_eq_false_iff_ne.mpr hne]
          rw [h1]; by_cases hvv : (e.v == v) = true <;> simp [hvv]
    rw [abp_eval₂Hom_toMvPoly A hA]
    suffices hv : ∀ v < A.numVerts, valC.getD (v * S) 0 =
        (evalABPVerts A.src A.edges MvPolynomial.C (fun j => (G j).toMvPoly) A.numVerts).getD v 0 from
      hv A.snk hAsnk
    intro v hv; induction v using Nat.strong_induction_on with
    | h v ih =>
        rw [evalABPVerts_getD_step_of_wf (A.src * S) Eall hCu _ _ (Nat.mul_lt_mul_of_pos_right hv hS1),
          evalABPVerts_getD_step_of_wf A.src A.edges (fun e he => (hAe e he).1) _ _ hv]
        congr 1
        · by_cases hvs : v = A.src
          · subst hvs; simp
          · have hne : v * S ≠ A.src * S := fun h => hvs (Nat.eq_of_mul_eq_mul_right hS1 h)
            simp [hvs, hne]
        · congr 1
          change ((Eall.filter fun e' => e'.v == v * S).map fun e' =>
              valC.getD e'.u 0 * e'.label.eval MvPolynomial.C MvPolynomial.X) = _
          rw [hfiltOrig v 0 A.edges (by omega) (fun t ht => by simp)]
          refine List.map_congr_left fun e hm => ?_
          simp only [List.mem_filter, beq_iff_eq] at hm; have hlt : e.u < v := hm.2 ▸ (hAe e hm.1).1
          rw [ih e.u hlt (Nat.lt_trans hlt hv)]

/-- Inverse of `flatMatIdx` mapping `Fin (m * m) → Fin m × Fin m`. -/
def unflatMatIdx {m : Nat} (k : Fin (m * m)) : Fin m × Fin m :=
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 k
  (⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩, ⟨k.val % m, Nat.mod_lt _ hm⟩)

/-- `unflatMatIdx (flatMatIdx i j) = (i, j)`. -/
theorem unflatMatIdx_flatMatIdx {m : Nat} (i j : Fin m) : unflatMatIdx (flatMatIdx i j) = (i, j) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp [unflatMatIdx, flatMatIdx]
    rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
  · dsimp [unflatMatIdx, flatMatIdx]
    rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Compile the determinant of an `m × m` matrix of `ABP F n`s into a single `ABP F n` via `mvDetABP`. -/
def abpMatrixDet {F : Type} [CommRing F] {n : Nat} (m : Nat) (M : Fin m → Fin m → ABP F n) : ABP F n :=
  abpSubst (mvDetABP F m) (fun k => let p := unflatMatIdx k; M p.1 p.2)

/-- Specification of `abpMatrixDet`: exact determinant in polynomial size `≤ 32 * (m + 2)^8 * (B + 2)`. -/
theorem abpMatrixDet_spec {F : Type} [CommRing F] {n : Nat} (m : Nat) (M : Fin m → Fin m → ABP F n)
    (hM : ∀ i j, (M i j).WellFormed = true) (B : Nat) (hB : ∀ i j, (M i j).size ≤ B) :
    (abpMatrixDet m M).WellFormed = true ∧
    (abpMatrixDet m M).size ≤ 32 * (m + 2) ^ 8 * (B + 2) ∧
    (abpMatrixDet m M).toMvPoly = (Matrix.of fun i j : Fin m => (M i j).toMvPoly).det := by
  let G : Fin (m * m) → ABP F n := fun k => let p := unflatMatIdx k; M p.1 p.2
  obtain ⟨hwf, hsz, hp⟩ := abpSubst_spec (mvDetABP F m) G (mvDetABP_wellFormed F m)
    (fun k => hM (unflatMatIdx k).1 (unflatMatIdx k).2) B (fun k => hB (unflatMatIdx k).1 (unflatMatIdx k).2)
  have hmv := mvDetABP_size_le F m
  refine ⟨hwf, ?_, ?_⟩
  · have hsq : (mvDetABP F m).size ^ 2 ≤ 16 * (m + 2) ^ 8 := by
      have := Nat.pow_le_pow_left hmv 2; ring_nf at this ⊢; exact this
    exact le_trans hsz (by nlinarith)
  · dsimp only [abpMatrixDet]; rw [hp, abp_eval₂Hom_toMvPoly _ (mvDetABP_wellFormed F m), det_abp_eq_det]
    congr 1; ext i j; simp [G, unflatMatIdx_flatMatIdx]

private def yLabelStep {F : Type} {n : Nat} : ABPLabel F (n + 1) → Nat
  | .const _ => 0
  | .var j => if j = Fin.last n then 1 else 0
  | .scaleVar _ j => if j = Fin.last n then 1 else 0

private def stripYLabel {F : Type} [One F] {n : Nat} : ABPLabel F (n + 1) → ABPLabel F n
  | .const c => .const c
  | .var j => if h : j.val < n then .var ⟨j.val, h⟩ else .const 1
  | .scaleVar c j => if h : j.val < n then .scaleVar c ⟨j.val, h⟩ else .const c

private def finLastOptionEquiv (n : Nat) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.lastCases none some
  invFun := Option.elim' (Fin.last n) Fin.castSucc
  left_inv := Fin.lastCases (by simp [Fin.lastCases_last, Option.elim'])
    (fun i => by simp [Fin.lastCases_castSucc, Option.elim'])
  right_inv := fun o => by cases o <;> simp [Option.elim', Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Algebra equivalence isolating `Fin.last n` (`y`) as the univariate indeterminate. -/
noncomputable def finSuccEquivLast (F : Type) [CommRing F] (n : Nat) :
    MvPolynomial (Fin (n + 1)) F ≃ₐ[F] Polynomial (MvPolynomial (Fin n) F) :=
  (MvPolynomial.renameEquiv F (finLastOptionEquiv n)).trans (MvPolynomial.optionEquivLeft F (Fin n))

/-- `finSuccEquivLast` on constants. -/
theorem finSuccEquivLast_C {F : Type} [CommRing F] {n : Nat} (c : F) :
    finSuccEquivLast F n (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [finSuccEquivLast, MvPolynomial.optionEquivLeft_C]

/-- `finSuccEquivLast` on `X (Fin.last n)`. -/
theorem finSuccEquivLast_X_last {F : Type} [CommRing F] {n : Nat} :
    finSuccEquivLast F n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  simp [finSuccEquivLast, finLastOptionEquiv, Fin.lastCases_last, MvPolynomial.optionEquivLeft_X_none]

/-- `finSuccEquivLast` on `X i.castSucc`. -/
theorem finSuccEquivLast_X_castSucc {F : Type} [CommRing F] {n : Nat} (i : Fin n) :
    finSuccEquivLast F n (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [finSuccEquivLast, finLastOptionEquiv, Fin.lastCases_castSucc, MvPolynomial.optionEquivLeft_X_some]

/-- `finSuccEquivLast` on `rename Fin.castSucc p`. -/
theorem finSuccEquivLast_rename_castSucc {F : Type} [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F) :
    finSuccEquivLast F n (MvPolynomial.rename Fin.castSucc p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [finSuccEquivLast_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, finSuccEquivLast_X_castSucc]

private theorem finSuccEquivLast_coeff_mul_label {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin (n + 1)) F) (lbl : ABPLabel F (n + 1)) (d : Nat) :
    (finSuccEquivLast F n (p * lbl.eval MvPolynomial.C MvPolynomial.X)).coeff d =
      if yLabelStep lbl ≤ d then
        (finSuccEquivLast F n p).coeff (d - yLabelStep lbl) *
          (stripYLabel lbl).eval MvPolynomial.C MvPolynomial.X
      else 0 := by
  rw [map_mul]
  cases lbl with
  | const c =>
      simp only [ABPLabel.eval, yLabelStep, stripYLabel, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
        finSuccEquivLast_C, Polynomial.coeff_mul_C]
  | var j =>
      cases j using Fin.lastCases with
      | last =>
          simp only [ABPLabel.eval, yLabelStep, stripYLabel, ↓reduceIte, lt_irrefl, ↓reduceDIte,
            finSuccEquivLast_X_last, map_one, mul_one]
          cases d <;> simp [Polynomial.coeff_mul_X]
      | cast i =>
          have hi : i.castSucc.val < n := i.isLt
          have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
          simp only [ABPLabel.eval, yLabelStep, stripYLabel, hne, ↓reduceIte, Nat.zero_le, Nat.sub_zero,
            hi, ↓reduceDIte, finSuccEquivLast_X_castSucc, Polynomial.coeff_mul_C]; rfl
  | scaleVar c j =>
      cases j using Fin.lastCases with
      | last =>
          simp only [ABPLabel.eval, yLabelStep, stripYLabel, ↓reduceIte, lt_irrefl, ↓reduceDIte,
            map_mul, finSuccEquivLast_C, finSuccEquivLast_X_last]
          rw [show (finSuccEquivLast F n p) * (Polynomial.C (MvPolynomial.C c) * Polynomial.X) =
              ((finSuccEquivLast F n p) * Polynomial.X) * Polynomial.C (MvPolynomial.C c) by ring,
            Polynomial.coeff_mul_C]
          cases d <;> simp [Polynomial.coeff_mul_X]
      | cast i =>
          have hi : i.castSucc.val < n := i.isLt
          have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
          simp only [ABPLabel.eval, yLabelStep, stripYLabel, hne, ↓reduceIte, Nat.zero_le, Nat.sub_zero,
            hi, ↓reduceDIte, map_mul, finSuccEquivLast_C, finSuccEquivLast_X_castSucc]
          rw [← Polynomial.C_mul, Polynomial.coeff_mul_C]; rfl

private def ySplitEdge {F : Type} [One F] {n : Nat} (D : Nat) (e : ABPEdge F (n + 1)) : List (ABPEdge F n) :=
  let s := yLabelStep e.label
  (List.range (D + 1 - s)).map fun k =>
    { u := e.u * (D + 1) + k, v := e.v * (D + 1) + (k + s), label := stripYLabel e.label }

/-- **`Remark 2` & `Lemma 4` `y`-Coefficient Extractor (`abpYCoeff D d Φ`):**
Computes `[y^d] Φ` (`y = Fin.last n`) in size `≤ (D + 1) * Φ.size` for any `d ≤ D`. -/
def abpYCoeff {F : Type} [One F] {n : Nat} (D d : Nat) (Φ : ABP F (n + 1)) : ABP F n :=
  { numVerts := Φ.numVerts * (D + 1), src := Φ.src * (D + 1), snk := Φ.snk * (D + 1) + d
    edges := Φ.edges.flatMap (ySplitEdge D) }

/-- Specification of `abpYCoeff`: exact `[y^d]` extraction in size `≤ (D + 1) * Φ.size`. -/
theorem abpYCoeff_spec {F : Type} [CommRing F] {n : Nat} (D d : Nat) (hd : d ≤ D)
    (Φ : ABP F (n + 1)) (hΦ : Φ.WellFormed = true) :
    (abpYCoeff D d Φ).WellFormed = true ∧ (abpYCoeff D d Φ).size ≤ (D + 1) * Φ.size ∧
    (abpYCoeff D d Φ).toMvPoly = (finSuccEquivLast F n Φ.toMvPoly).coeff d := by
  obtain ⟨hsrc, hsnk, he⟩ := wf_unpack hΦ
  have hys : ∀ lbl : ABPLabel F (n + 1), yLabelStep lbl ≤ 1 := fun lbl => by
    cases lbl <;> dsimp [yLabelStep] <;> first | omega | (split_ifs <;> omega)
  have hEwf : ∀ e' ∈ Φ.edges.flatMap (ySplitEdge D), e'.u < e'.v ∧ e'.v < Φ.numVerts * (D + 1) := by
    intro e' hm; simp only [List.mem_flatMap, ySplitEdge, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨e, hem, k, hk, rfl⟩; have heb := he e hem; have hs := hys e.label
    have h1 := Nat.mul_le_mul_right (D + 1) heb.1; rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right (D + 1) heb.2; rw [Nat.succ_mul] at h2
    exact ⟨by dsimp; omega, by dsimp; omega⟩
  have hElen : (Φ.edges.flatMap (ySplitEdge D)).length ≤ (D + 1) * Φ.edges.length := by
    have hgo : ∀ l : List (ABPEdge F (n + 1)), (l.flatMap (ySplitEdge D)).length ≤ (D + 1) * l.length := fun l => by
      induction l with
      | nil => simp
      | cons e tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons,
            ySplitEdge, List.length_map, List.length_range]
          have : D + 1 - yLabelStep e.label ≤ D + 1 := Nat.sub_le _ _
          nlinarith
    exact hgo Φ.edges
  have h1 := Nat.mul_le_mul_right (D + 1) hsrc; rw [Nat.succ_mul] at h1
  have h2 := Nat.mul_le_mul_right (D + 1) hsnk; rw [Nat.succ_mul] at h2
  refine ⟨by dsimp [abpYCoeff]; simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
             exact ⟨⟨by omega, by omega⟩, hEwf⟩,
    by dsimp [abpYCoeff, ABP.size]; nlinarith, ?_⟩
  have hCu : ∀ e' ∈ Φ.edges.flatMap (ySplitEdge D), e'.u < e'.v := fun e' m => (hEwf e' m).1
  suffices hv : ∀ v < Φ.numVerts, ∀ k ≤ D,
      (evalABPVerts (Φ.src * (D + 1)) (Φ.edges.flatMap (ySplitEdge D)) MvPolynomial.C MvPolynomial.X
        (Φ.numVerts * (D + 1))).getD (v * (D + 1) + k) 0 =
      (finSuccEquivLast F n
        ((evalABPVerts Φ.src Φ.edges MvPolynomial.C MvPolynomial.X Φ.numVerts).getD v 0)).coeff k from
    hv Φ.snk hsnk d hd
  intro v hv; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro k hk
      have hvv := Nat.mul_le_mul_right (D + 1) hv; rw [Nat.succ_mul] at hvv
      rw [evalABPVerts_getD_step_of_wf (Φ.src * (D + 1)) _ hCu _ _ (by omega),
        evalABPVerts_getD_step_of_wf Φ.src Φ.edges (fun e m => (he e m).1) _ _ hv,
        map_add, Polynomial.coeff_add]
      congr 1
      · by_cases hvs : v = Φ.src
        · subst hvs; by_cases hk0 : k = 0 <;> simp [hk0, Polynomial.coeff_one]
        · have hne : v * (D + 1) + k ≠ Φ.src * (D + 1) := by
            rcases lt_trichotomy v Φ.src with h | h | h
            · have := Nat.mul_le_mul_right (D + 1) h; rw [Nat.succ_mul] at this; omega
            · exact absurd h hvs
            · have := Nat.mul_le_mul_right (D + 1) h; rw [Nat.succ_mul] at this; omega
          simp [hvs, hne]
      · revert k hk
        suffices hl : ∀ l : List (ABPEdge F (n + 1)), (∀ e ∈ l, e.v = v → e.u < v) → ∀ k ≤ D,
            (((l.flatMap (ySplitEdge D)).filter fun e' => e'.v == v * (D + 1) + k).map fun e' =>
              (evalABPVerts (Φ.src * (D + 1)) (Φ.edges.flatMap (ySplitEdge D)) MvPolynomial.C MvPolynomial.X
                (Φ.numVerts * (D + 1))).getD e'.u 0 * e'.label.eval MvPolynomial.C MvPolynomial.X).sum =
            (((l.filter fun e => e.v == v).map fun e =>
              (finSuccEquivLast F n
                ((evalABPVerts Φ.src Φ.edges MvPolynomial.C MvPolynomial.X Φ.numVerts).getD e.u 0 *
                  e.label.eval MvPolynomial.C MvPolynomial.X)).coeff k).sum) by
          intro k hk
          have hco : ∀ ls : List (MvPolynomial (Fin (n + 1)) F),
              (finSuccEquivLast F n ls.sum).coeff k =
              (ls.map fun p => (finSuccEquivLast F n p).coeff k).sum := fun ls => by
            induction ls with | nil => simp | cons a as ihl => simp [map_add, Polynomial.coeff_add, ihl]
          rw [hco, List.map_map]; exact hl Φ.edges (fun e m hev => hev ▸ (he e m).1) k hk
        intro l hl k hk; induction l with
        | nil => simp
        | cons e tl ihtl =>
            simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, List.filter_cons]
            rw [ihtl fun e' m => hl e' (List.mem_cons_of_mem _ m)]
            have hsl := hys e.label
            dsimp only [ySplitEdge]; rw [List.filter_map]
            by_cases hev : e.v = v
            · subst hev; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              congr 1; rw [finSuccEquivLast_coeff_mul_label]
              by_cases hsd : yLabelStep e.label ≤ k
              · have hp : ((fun e' : ABPEdge F n => e'.v == e.v * (D + 1) + k) ∘ fun t =>
                    ({ u := e.u * (D + 1) + t, v := e.v * (D + 1) + (t + yLabelStep e.label),
                       label := stripYLabel e.label } : ABPEdge F n)) = fun t => t == k - yLabelStep e.label := by
                  funext t; apply Bool.eq_iff_iff.mpr; simp only [Function.comp_apply, beq_iff_eq]; omega
                rw [hp, filter_range_eq]
                simp only [hsd, show k - yLabelStep e.label < D + 1 - yLabelStep e.label by omega,
                  ↓reduceIte, List.map_singleton, List.sum_singleton]
                have heb := hl e (List.mem_cons_self ..) rfl
                rw [ih e.u heb (Nat.lt_trans heb hv) (k - yLabelStep e.label) (by omega)]
              · rw [List.filter_eq_nil_iff.mpr fun t _ => by
                  simp only [Function.comp_apply, beq_iff_eq]; omega]; simp [hsd]
            · rw [List.filter_eq_nil_iff.mpr fun t ht => by
                simp only [List.mem_range] at ht; have hts : t + yLabelStep e.label < D + 1 := by omega
                simp only [Function.comp_apply, beq_iff_eq]; intro heq
                rcases lt_trichotomy e.v v with h | h | h
                · have := Nat.mul_le_mul_right (D + 1) h; rw [Nat.succ_mul] at this; omega
                · exact hev h
                · have := Nat.mul_le_mul_right (D + 1) h; rw [Nat.succ_mul] at this; omega]
              simp [hev, beq_eq_false_iff_ne.mpr hev]

private def matStepLayer {F : Type} [One F] {n s : Nat} (baseN : Nat) (outs : Fin s → Nat)
    (M : Fin s → Fin s → ABP F n) (W : Nat) : List (ABPEdge F n) :=
  (List.finRange s).flatMap fun i =>
    (List.finRange s).flatMap fun j =>
      let off := baseN + (i.val * s + j.val) * W
      [{ u := outs j, v := off + (M i j).src, label := .const 1 }] ++
      shiftE off (M i j).edges ++
      [{ u := off + (M i j).snk, v := baseN + s * s * W + i.val, label := .const 1 }]

private def matPowBuild {F : Type} [One F] {n s : Nat} (u : Fin s → ABP F n)
    (M : Fin s → Fin s → ABP F n) (Wu Wm : Nat) : Nat → Nat × List (ABPEdge F n) × (Fin s → Nat)
  | 0 =>
      let edges0 := (List.finRange s).flatMap fun i =>
        let off := 1 + i.val * Wu
        [{ u := 0, v := off + (u i).src, label := .const 1 }] ++ shiftE off (u i).edges
      (1 + s * Wu, edges0, fun i => 1 + i.val * Wu + (u i).snk)
  | e + 1 =>
      let (N, E, outs) := matPowBuild u M Wu Wm e
      (N + s * s * Wm + s, E ++ matStepLayer N outs M Wm, fun i => N + s * s * Wm + i.val)

/-- **`Lemma 12` Layered Multi-Output `ABP` for `(M ^ e *ᵥ u)_target` (`abpMatPowVec`):**
Size grows **linearly** in `e` (`O(s * Bu + e * s^2 * Bm)`), avoiding exponential `s^e` blowup. -/
def abpMatPowVec {F : Type} [One F] {n s : Nat} (u : Fin s → ABP F n)
    (M : Fin s → Fin s → ABP F n) (e : Nat) (target : Fin s) : ABP F n :=
  let Wu := foldMax (fun i : Fin s => (u i).numVerts) 1 (List.finRange s)
  let Wm := foldMax (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts)
    1 (List.finRange (s * s))
  let (N, E, outs) := matPowBuild u M Wu Wm e
  { numVerts := N, src := 0, snk := outs target, edges := E }

/-- Exact vector and linear-in-`e` size specification of `abpMatPowVec`. -/
theorem abpMatPowVec_spec {F : Type} [CommRing F] {n s : Nat} (u : Fin s → ABP F n)
    (M : Fin s → Fin s → ABP F n) (hu : ∀ i, (u i).WellFormed = true) (hM : ∀ i j, (M i j).WellFormed = true)
    (Bu Bm : Nat) (hBu : ∀ i, (u i).size ≤ Bu) (hBm : ∀ i j, (M i j).size ≤ Bm) (e : Nat) (target : Fin s) :
    (abpMatPowVec u M e target).WellFormed = true ∧
    (abpMatPowVec u M e target).size ≤ 2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s) ∧
    (abpMatPowVec u M e target).toMvPoly =
      ((Matrix.of fun i j => (M i j).toMvPoly) ^ e *ᵥ fun i => (u i).toMvPoly) target := by
  dsimp only [abpMatPowVec]
  have hWu1 : 1 ≤ foldMax (fun i : Fin s => (u i).numVerts) 1 (List.finRange s) :=
    le_foldMax_base (fun i : Fin s => (u i).numVerts) 1 _
  have hWm1 : 1 ≤ foldMax (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts)
      1 (List.finRange (s * s)) :=
    le_foldMax_base (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts) 1 _
  have hWui : ∀ i : Fin s, (u i).numVerts ≤ foldMax (fun i : Fin s => (u i).numVerts) 1 (List.finRange s) :=
    fun i => le_foldMax_mem (fun i : Fin s => (u i).numVerts) 1 (List.mem_finRange i)
  have hWmij : ∀ i j : Fin s, (M i j).numVerts ≤
      foldMax (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts)
        1 (List.finRange (s * s)) := fun i j => by
    have := le_foldMax_mem (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts)
      1 (List.mem_finRange (flatMatIdx i j))
    simpa [unflatMatIdx_flatMatIdx] using this
  have hWuB : foldMax (fun i : Fin s => (u i).numVerts) 1 (List.finRange s) ≤ Bu + 1 :=
    foldMax_le (fun i : Fin s => (u i).numVerts) 1 (Bu + 1) (by omega) fun i _ => by
      have := hBu i; dsimp [ABP.size] at this; omega
  have hWmB : foldMax (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts)
      1 (List.finRange (s * s)) ≤ Bm + 1 :=
    foldMax_le (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts)
      1 (Bm + 1) (by omega) fun p _ => by
      have := hBm (unflatMatIdx p).1 (unflatMatIdx p).2; dsimp [ABP.size] at this; omega
  generalize foldMax (fun i : Fin s => (u i).numVerts) 1 (List.finRange s) = Wu at hWu1 hWui hWuB ⊢
  generalize foldMax (fun p : Fin (s * s) => (M (unflatMatIdx p).1 (unflatMatIdx p).2).numVerts)
      1 (List.finRange (s * s)) = Wm at hWm1 hWmij hWmB ⊢
  let Mmat : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F) := Matrix.of fun i j => (M i j).toMvPoly
  let uvec : Fin s → MvPolynomial (Fin n) F := fun i => (u i).toMvPoly
  suffices hinv : ∀ t : Nat,
      let r := matPowBuild u M Wu Wm t
      1 ≤ r.1 ∧ (∀ i, r.2.2 i < r.1) ∧ (∀ e' ∈ r.2.1, e'.u < e'.v ∧ e'.v < r.1) ∧
      r.1 ≤ 1 + s * (Bu + 1) + t * (s * s * (Bm + 1) + s) ∧
      r.2.1.length ≤ s * (Bu + 1) + t * s * s * (Bm + 2) ∧
      ∀ i : Fin s, (evalABPVerts 0 r.2.1 MvPolynomial.C MvPolynomial.X r.1).getD (r.2.2 i) 0 =
        (Mmat ^ t *ᵥ uvec) i by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv e
    refine ⟨?_, ?_, h6 target⟩
    · simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨h1, h2 target⟩, h3⟩
    · dsimp only [ABP.size]; nlinarith
  intro t; induction t with
  | zero =>
      dsimp only [matPowBuild]
      have hwf0 : ∀ e' ∈ (List.finRange s).flatMap (fun i =>
          [({ u := 0, v := 1 + i.val * Wu + (u i).src, label := .const 1 } : ABPEdge F n)] ++
          shiftE (1 + i.val * Wu) (u i).edges), e'.u < e'.v ∧ e'.v < 1 + s * Wu := by
        intro e' hm; simp only [List.mem_flatMap, List.mem_append, List.mem_singleton, shiftE, List.mem_map] at hm
        rcases hm with ⟨i, _, rfl | ⟨e0, he0, rfl⟩⟩
        · obtain ⟨hs, _, _⟩ := wf_unpack (hu i); have := hWui i; have := Nat.mul_le_mul_right Wu i.isLt
          exact ⟨by dsimp; omega, by dsimp; linarith⟩
        · obtain ⟨_, _, he⟩ := wf_unpack (hu i); have := he e0 he0; have := hWui i
          have := Nat.mul_le_mul_right Wu i.isLt; exact ⟨by dsimp; omega, by dsimp; linarith⟩
      have hlen0 : ((List.finRange s).flatMap fun i =>
          [({ u := 0, v := 1 + i.val * Wu + (u i).src, label := .const 1 } : ABPEdge F n)] ++
          shiftE (1 + i.val * Wu) (u i).edges).length ≤ s * (Bu + 1) := by
        have hgo : ∀ l : List (Fin s), (l.flatMap fun i =>
            [({ u := 0, v := 1 + i.val * Wu + (u i).src, label := .const 1 } : ABPEdge F n)] ++
            shiftE (1 + i.val * Wu) (u i).edges).length ≤ l.length * (Bu + 1) := fun l => by
          induction l with
          | nil => simp
          | cons i tl ih =>
              have hbi := hBu i; dsimp [ABP.size] at hbi
              have hsh : (shiftE (1 + i.val * Wu) (u i).edges).length = (u i).edges.length :=
                List.length_map ..
              rw [List.flatMap_cons, List.length_append, List.length_append, List.length_singleton,
                hsh, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        simpa using hgo (List.finRange s)
      refine ⟨by omega, fun i => by
        have := (wf_unpack (hu i)).2.1; have := hWui i
        have h1 := Nat.mul_le_mul_right Wu i.isLt; rw [Nat.succ_mul] at h1; omega,
        hwf0, by have := Nat.mul_le_mul_left s hWuB; simp only [Nat.zero_mul, Nat.add_zero]; omega,
        by simp only [Nat.zero_mul, Nat.add_zero]; exact hlen0, fun i => ?_⟩
      let E0 : List (ABPEdge F n) := (List.finRange s).flatMap fun j =>
        [{ u := 0, v := 1 + j.val * Wu + (u j).src, label := .const 1 }] ++ shiftE (1 + j.val * Wu) (u j).edges
      have h0 : (evalABPVerts 0 E0 MvPolynomial.C MvPolynomial.X (1 + s * Wu)).getD 0 0 = 1 := by
        rw [evalABPVerts_getD_step_of_wf 0 E0 (fun e' m => (hwf0 e' m).1) _ _ (by omega),
          filter_v_nil E0 0 (fun e' m => by have := (hwf0 e' m).1; omega)]; simp
      have hval := evalABPVerts_offset_embed 0 E0 (fun e' m => (hwf0 e' m).1) MvPolynomial.C MvPolynomial.X
        (1 + s * Wu) (1 + i.val * Wu) (u i) (hu i)
        (by have := hWui i; have h1 := Nat.mul_le_mul_right Wu i.isLt; rw [Nat.succ_mul] at h1; omega)
        (fun _ _ => by omega) 1 (fun k hk => by
          have hfl : (E0.filter fun e' => e'.v == 1 + i.val * Wu + k) =
              (if k = (u i).src then [({ u := 0, v := 1 + i.val * Wu + (u i).src, label := .const 1 } : ABPEdge F n)]
                else []) ++ shiftE (1 + i.val * Wu) ((u i).edges.filter fun e' => e'.v == k) := by
            have hdisj : ∀ j : Fin s, j ≠ i →
                (([({ u := 0, v := 1 + j.val * Wu + (u j).src, label := .const 1 } : ABPEdge F n)] ++
                  shiftE (1 + j.val * Wu) (u j).edges).filter fun e' => e'.v == 1 + i.val * Wu + k) = [] := by
              intro j hne; refine filter_v_nil _ _ fun e' hm => ?_
              have hjw := hWui j; have hiw := hWui i
              rcases List.mem_append.mp hm with h1 | h2
              · simp only [List.mem_singleton] at h1; subst h1; have hjs := (wf_unpack (hu j)).1
                dsimp; rcases lt_trichotomy j.val i.val with h | h | h
                · have hm := Nat.mul_le_mul_right Wu h; rw [Nat.succ_mul] at hm; omega
                · exact absurd (Fin.ext h) hne
                · have hm := Nat.mul_le_mul_right Wu h; rw [Nat.succ_mul] at hm; omega
              · simp only [shiftE, List.mem_map] at h2; rcases h2 with ⟨e0, he0, rfl⟩
                have := ((wf_unpack (hu j)).2.2 e0 he0).2; dsimp
                rcases lt_trichotomy j.val i.val with h | h | h
                · have hm := Nat.mul_le_mul_right Wu h; rw [Nat.succ_mul] at hm; omega
                · exact absurd (Fin.ext h) hne
                · have hm := Nat.mul_le_mul_right Wu h; rw [Nat.succ_mul] at hm; omega
            have hgo : ∀ l : List (Fin s), l.Nodup → i ∈ l →
                ((l.flatMap fun j => [({ u := 0, v := 1 + j.val * Wu + (u j).src, label := .const 1 } : ABPEdge F n)] ++
                  shiftE (1 + j.val * Wu) (u j).edges).filter fun e' => e'.v == 1 + i.val * Wu + k) =
                (([({ u := 0, v := 1 + i.val * Wu + (u i).src, label := .const 1 } : ABPEdge F n)] ++
                  shiftE (1 + i.val * Wu) (u i).edges).filter fun e' => e'.v == 1 + i.val * Wu + k) := by
              intro l hnd hmem; induction l with
              | nil => exact absurd hmem List.not_mem_nil
              | cons a as ihl =>
                  simp only [List.nodup_cons] at hnd
                  rw [List.flatMap_cons, List.filter_append]
                  rcases List.mem_cons.mp hmem with rfl | hmem'
                  · have hrest : ((as.flatMap fun j =>
                        [({ u := 0, v := 1 + j.val * Wu + (u j).src, label := .const 1 } : ABPEdge F n)] ++
                        shiftE (1 + j.val * Wu) (u j).edges).filter fun e' => e'.v == 1 + i.val * Wu + k) = [] := by
                      rw [List.filter_eq_nil_iff]; intro e' he'
                      simp only [List.mem_flatMap] at he'; rcases he' with ⟨j, hj, hje⟩
                      have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
                      have hnil := hdisj j hne; rw [List.filter_eq_nil_iff] at hnil; exact hnil e' hje
                    rw [hrest, List.append_nil]
                  · have hne : a ≠ i := fun h => hnd.1 (h ▸ hmem')
                    rw [hdisj a hne, List.nil_append, ihl hnd.2 hmem']
            rw [hgo (List.finRange s) (List.nodup_finRange s) (List.mem_finRange i),
              List.filter_append, filter_shift_same]; congr 1
            by_cases hks : k = (u i).src
            · subst hks; simp only [↓reduceIte, List.filter_singleton, beq_self_eq_true, Bool.cond_true]
            · simp only [hks, ↓reduceIte, List.filter_singleton,
                beq_eq_false_iff_ne.mpr (show 1 + i.val * Wu + (u i).src ≠ 1 + i.val * Wu + k by omega),
                Bool.cond_false]
          rw [hfl, List.map_append, List.sum_append]; congr 1
          · by_cases hks : k = (u i).src
            · subst hks
              simp only [↓reduceIte, List.map_singleton, List.sum_singleton, ABPLabel.eval, map_one, mul_one]
              exact h0
            · simp [hks]
          · dsimp [shiftE]; rw [List.map_map]; rfl) (u i).snk (wf_unpack (hu i)).2.1
      rw [one_mul] at hval
      change (evalABPVerts 0 E0 MvPolynomial.C MvPolynomial.X (1 + s * Wu)).getD (1 + i.val * Wu + (u i).snk) 0 = _
      rw [hval]; simp [Mmat, uvec, pow_zero, Matrix.one_mulVec, ABP.toMvPoly, ABP.evalRing]
  | succ t ih =>
      rcases hprev : matPowBuild u M Wu Wm t with ⟨N, E, outs⟩
      simp only [hprev] at ih
      obtain ⟨hN1, houts, hEwf, hNle, hElen, hval⟩ := ih
      let L := matStepLayer N outs M Wm
      set N' := N + s * s * Wm + s with hN'_def
      have hpair_lt : ∀ i j : Fin s, (i.val * s + j.val) + 1 ≤ s * s := fun i j => by
        have hi : i.val + 1 ≤ s := i.isLt; have hj : j.val < s := j.isLt; nlinarith
      have hLwf : ∀ e' ∈ L, e'.u < e'.v ∧ e'.v < N' ∧ N ≤ e'.v := by
        intro e' hm; simp only [L, matStepLayer, List.mem_flatMap, List.mem_append, List.mem_singleton,
          shiftE, List.mem_map] at hm
        rcases hm with ⟨i, _, j, _, (rfl | ⟨e0, he0, rfl⟩) | rfl⟩
        · obtain ⟨hs, _, _⟩ := wf_unpack (hM i j); have := houts j; have := hWmij i j
          have hm := Nat.mul_le_mul_right Wm (hpair_lt i j); rw [Nat.succ_mul] at hm; dsimp; omega
        · obtain ⟨_, _, he⟩ := wf_unpack (hM i j); have := he e0 he0; have := hWmij i j
          have hm := Nat.mul_le_mul_right Wm (hpair_lt i j); rw [Nat.succ_mul] at hm; dsimp; omega
        · obtain ⟨_, hk, _⟩ := wf_unpack (hM i j); have := hWmij i j
          have hm := Nat.mul_le_mul_right Wm (hpair_lt i j); rw [Nat.succ_mul] at hm; have := i.isLt; dsimp; omega
      have hLlen : L.length ≤ s * s * (Bm + 2) := by
        have hgo2 : ∀ (i : Fin s) (l : List (Fin s)),
            (l.flatMap fun j =>
              [({ u := outs j, v := N + (i.val * s + j.val) * Wm + (M i j).src, label := .const 1 } : ABPEdge F n)] ++
              shiftE (N + (i.val * s + j.val) * Wm) (M i j).edges ++
              [({ u := N + (i.val * s + j.val) * Wm + (M i j).snk, v := N + s * s * Wm + i.val,
                  label := .const 1 } : ABPEdge F n)]).length ≤ l.length * (Bm + 2) := fun i l => by
          induction l with
          | nil => simp
          | cons j tl iht =>
              have hbm := hBm i j; dsimp [ABP.size] at hbm
              have hsh : (shiftE (N + (i.val * s + j.val) * Wm) (M i j).edges).length = (M i j).edges.length :=
                List.length_map ..
              rw [List.flatMap_cons, List.length_append, List.length_append, List.length_append,
                List.length_singleton, List.length_singleton, hsh, List.length_cons, Nat.add_mul, Nat.one_mul]
              omega
        have hgo1 : ∀ l : List (Fin s), (l.flatMap fun i => (List.finRange s).flatMap fun j =>
            [({ u := outs j, v := N + (i.val * s + j.val) * Wm + (M i j).src, label := .const 1 } : ABPEdge F n)] ++
              shiftE (N + (i.val * s + j.val) * Wm) (M i j).edges ++
              [({ u := N + (i.val * s + j.val) * Wm + (M i j).snk, v := N + s * s * Wm + i.val,
                  label := .const 1 } : ABPEdge F n)]).length ≤ l.length * (s * (Bm + 2)) := fun l => by
          induction l with
          | nil => simp
          | cons i tl iht =>
              have := hgo2 i (List.finRange s); simp only [List.flatMap_cons, List.length_append,
                List.length_cons, List.length_finRange] at this iht ⊢
              rw [Nat.add_mul, Nat.one_mul]; omega
        have h1 := hgo1 (List.finRange s); simp only [List.length_finRange] at h1
        dsimp [L, matStepLayer]; exact (Nat.mul_assoc s s (Bm + 2)) ▸ h1
      have hE'wf : ∀ e' ∈ E ++ L, e'.u < e'.v ∧ e'.v < N' := fun e' hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · have := hEwf e' h1; exact ⟨this.1, by omega⟩
        · exact ⟨(hLwf e' h2).1, (hLwf e' h2).2.1⟩
      dsimp only [matPowBuild]; rw [hprev]; dsimp only
      refine ⟨by omega, fun i => by have := i.isLt; omega, hE'wf,
        by have := Nat.mul_le_mul_left (s * s) hWmB; nlinarith,
        by rw [List.length_append]; nlinarith, fun i => ?_⟩
      let val' := evalABPVerts 0 (E ++ L) MvPolynomial.C MvPolynomial.X N'
      have hCu : ∀ e' ∈ E ++ L, e'.u < e'.v := fun e' m => (hE'wf e' m).1
      have hpref : ∀ j : Fin s, val'.getD (outs j) 0 = (Mmat ^ t *ᵥ uvec) j := fun j => by
        rw [evalABPVerts_getD_prefix 0 (E ++ L) _ _ (houts j) (by omega),
          evalABPVerts_prefix_eq 0 (E ++ L) E _ _ N (fun k hk => by
            rw [List.filter_append, filter_v_nil L k (fun e' m => by have := (hLwf e' m).2.2; omega),
              List.append_nil])]
        exact hval j
      have hslot : ∀ i0 j0 : Fin s, val'.getD (N + (i0.val * s + j0.val) * Wm + (M i0 j0).snk) 0 =
          (Mmat ^ t *ᵥ uvec) j0 * (M i0 j0).toMvPoly := fun i0 j0 => by
        let off := N + (i0.val * s + j0.val) * Wm
        have hNle' : off + (M i0 j0).numVerts ≤ N' := by
          have := hWmij i0 j0; have hm := Nat.mul_le_mul_right Wm (hpair_lt i0 j0); rw [Nat.succ_mul] at hm
          dsimp [off]; omega
        refine evalABPVerts_offset_embed 0 (E ++ L) hCu MvPolynomial.C MvPolynomial.X N' off (M i0 j0) (hM i0 j0)
          hNle' (fun _ _ => by dsimp [off]; omega) ((Mmat ^ t *ᵥ uvec) j0) (fun k hk => ?_)
          (M i0 j0).snk (wf_unpack (hM i0 j0)).2.1
        have hflE : (E.filter fun e' => e'.v == off + k) = [] :=
          filter_v_nil E _ fun e' m => by have := (hEwf e' m).2; dsimp [off]; omega
        have hblk : ∀ (a b : Fin s),
            (([({ u := outs b, v := N + (a.val * s + b.val) * Wm + (M a b).src, label := .const 1 } : ABPEdge F n)] ++
              shiftE (N + (a.val * s + b.val) * Wm) (M a b).edges ++
              [({ u := N + (a.val * s + b.val) * Wm + (M a b).snk, v := N + s * s * Wm + a.val,
                  label := .const 1 } : ABPEdge F n)]).filter fun e' => e'.v == off + k) =
            if a = i0 ∧ b = j0 then
              (if k = (M i0 j0).src then
                [({ u := outs j0, v := off + (M i0 j0).src, label := .const 1 } : ABPEdge F n)] else []) ++
              shiftE off ((M i0 j0).edges.filter fun e' => e'.v == k)
            else [] := fun a b => by
          have hkW : k < Wm := Nat.lt_of_lt_of_le hk (hWmij i0 j0)
          have hExitNe : N + s * s * Wm + a.val ≠ off + k := by
            have hm := Nat.mul_le_mul_right Wm (hpair_lt i0 j0); rw [Nat.succ_mul] at hm; dsimp [off]; omega
          by_cases hab : a = i0 ∧ b = j0
          · rcases hab with ⟨rfl, rfl⟩
            let exitEdge : ABPEdge F n :=
              ABPEdge.mk (N + (a.val * s + b.val) * Wm + (M a b).snk) (N + s * s * Wm + a.val) (.const 1)
            have hExitNil : ([exitEdge].filter fun e' => e'.v == off + k) = [] :=
              filter_v_nil [exitEdge] (off + k)
                (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hExitNe)
            simp only [and_self, ↓reduceIte, List.filter_append]
            change _ ++ _ ++ ([exitEdge].filter fun e' => e'.v == off + k) = _
            rw [hExitNil, List.append_nil]; dsimp only [off]; rw [filter_shift_same]; congr 1
            by_cases hks : k = (M a b).src
            · subst hks; simp only [↓reduceIte, List.filter_singleton, beq_self_eq_true, Bool.cond_true]
            · simp only [hks, ↓reduceIte, List.filter_singleton,
                beq_eq_false_iff_ne.mpr (show N + (a.val * s + b.val) * Wm + (M a b).src ≠
                  N + (a.val * s + b.val) * Wm + k by omega), Bool.cond_false]
          · simp only [hab, ↓reduceIte]; refine filter_v_nil _ _ fun e' hm => ?_
            have hidxNe : a.val * s + b.val ≠ i0.val * s + j0.val := fun heq => by
              have h1 : a.val = i0.val := by
                rcases lt_trichotomy a.val i0.val with h | h | h
                · have hm := Nat.mul_le_mul_right s h; rw [Nat.succ_mul] at hm; have := b.isLt; have := j0.isLt; omega
                · exact h
                · have hm := Nat.mul_le_mul_right s h; rw [Nat.succ_mul] at hm; have := b.isLt; have := j0.isLt; omega
              exact hab ⟨Fin.ext h1, Fin.ext (by nlinarith)⟩
            have hdisj : ∀ t < Wm, N + (a.val * s + b.val) * Wm + t ≠ off + k := fun t ht => by
              dsimp [off]; rcases lt_trichotomy (a.val * s + b.val) (i0.val * s + j0.val) with h | h | h
              · have hm := Nat.mul_le_mul_right Wm h; rw [Nat.succ_mul] at hm; omega
              · exact absurd h hidxNe
              · have hm := Nat.mul_le_mul_right Wm h; rw [Nat.succ_mul] at hm; omega
            simp only [List.mem_append, List.mem_singleton, shiftE, List.mem_map] at hm
            rcases hm with (rfl | ⟨e0, he0, rfl⟩) | rfl
            · exact hdisj (M a b).src (Nat.lt_of_lt_of_le (wf_unpack (hM a b)).1 (hWmij a b))
            · exact hdisj e0.v (Nat.lt_of_lt_of_le ((wf_unpack (hM a b)).2.2 e0 he0).2 (hWmij a b))
            · exact hExitNe
        have hflL : (L.filter fun e' => e'.v == off + k) =
            (if k = (M i0 j0).src then
              [({ u := outs j0, v := off + (M i0 j0).src, label := .const 1 } : ABPEdge F n)] else []) ++
            shiftE off ((M i0 j0).edges.filter fun e' => e'.v == k) := by
          have hflat : ∀ {α : Type} (l : List α) (f : α → List (ABPEdge F n)) (x : α), l.Nodup → x ∈ l →
              (∀ y ∈ l, y ≠ x → (f y).filter (fun e' => e'.v == off + k) = []) →
              ((l.flatMap f).filter fun e' => e'.v == off + k) = (f x).filter fun e' => e'.v == off + k := by
            intro α l f x hnd hmem hzero; induction l with
            | nil => exact absurd hmem List.not_mem_nil
            | cons y ys ihl =>
                simp only [List.nodup_cons] at hnd; simp only [List.flatMap_cons, List.filter_append]
                rcases List.mem_cons.mp hmem with rfl | hm
                · rw [show ((ys.flatMap f).filter fun e' => e'.v == off + k) = [] by
                    rw [List.filter_eq_nil_iff]; intro e' he'
                    rcases List.mem_flatMap.mp he' with ⟨z, hz, hze⟩
                    have := hzero z (List.mem_cons_of_mem _ hz) (fun h => hnd.1 (h ▸ hz))
                    rw [List.filter_eq_nil_iff] at this; exact this e' hze, List.append_nil]
                · rw [hzero y (List.mem_cons_self ..) (fun h => hnd.1 (h ▸ hm)), List.nil_append]
                  exact ihl hnd.2 hm fun z hz hne => hzero z (List.mem_cons_of_mem _ hz) hne
          dsimp only [L, matStepLayer]
          rw [hflat (List.finRange s) _ i0 (List.nodup_finRange s) (List.mem_finRange i0) (fun a _ hne => by
            rw [List.filter_eq_nil_iff]; intro e' he'; rcases List.mem_flatMap.mp he' with ⟨b, _, hbe⟩
            have hb := hblk a b; simp only [hne, false_and, ↓reduceIte] at hb
            rw [List.filter_eq_nil_iff] at hb; exact hb e' hbe)]
          rw [hflat (List.finRange s) _ j0 (List.nodup_finRange s) (List.mem_finRange j0) (fun b _ hne => by
            have hb := hblk i0 b; simp only [hne, and_false, ↓reduceIte] at hb; exact hb)]
          have hb := hblk i0 j0; simp only [and_self, ↓reduceIte] at hb; exact hb
        rw [List.filter_append, hflE, List.nil_append, hflL, List.map_append, List.sum_append]; congr 1
        · by_cases hks : k = (M i0 j0).src
          · subst hks
            simp only [↓reduceIte, List.map_singleton, List.sum_singleton, ABPLabel.eval, map_one, mul_one]
            exact hpref j0
          · simp [hks]
        · dsimp [shiftE]; rw [List.map_map]; rfl
      -- Evaluate output vertex `N + s * s * Wm + i.val`
      rw [evalABPVerts_getD_step_of_wf 0 (E ++ L) hCu _ _ (show N + s * s * Wm + i.val < N' by have := i.isLt; omega)]
      simp only [show N + s * s * Wm + i.val ≠ 0 by omega, ↓reduceIte, zero_add]
      rw [List.filter_append, filter_v_nil E _ (fun e' m => by have := (hEwf e' m).2; omega), List.nil_append]
      let cell : Fin s → Fin s → List (ABPEdge F n) := fun a b =>
        [{ u := outs b, v := N + (a.val * s + b.val) * Wm + (M a b).src, label := .const 1 }] ++
        shiftE (N + (a.val * s + b.val) * Wm) (M a b).edges ++
        [{ u := N + (a.val * s + b.val) * Wm + (M a b).snk, v := N + s * s * Wm + a.val, label := .const 1 }]
      have hflOut : (L.filter fun e' => e'.v == N + s * s * Wm + i.val) =
          (List.finRange s).map fun j =>
            { u := N + (i.val * s + j.val) * Wm + (M i j).snk, v := N + s * s * Wm + i.val, label := .const 1 } := by
        have hblk2 : ∀ a b : Fin s,
            ((cell a b).filter fun e' => e'.v == N + s * s * Wm + i.val) =
            if a = i then [{ u := N + (i.val * s + b.val) * Wm + (M i b).snk,
                             v := N + s * s * Wm + i.val, label := .const 1 }] else [] := fun a b => by
          have hpair := Nat.mul_le_mul_right Wm (hpair_lt a b); rw [Nat.add_mul, Nat.one_mul] at hpair
          have hwm := hWmij a b
          dsimp only [cell]
          rw [List.filter_append, List.filter_append,
            filter_v_nil [_] _ (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
                                   have := (wf_unpack (hM a b)).1; dsimp; omega),
            filter_v_nil (shiftE _ _) _ (by intro x hx; simp only [shiftE, List.mem_map] at hx
                                            rcases hx with ⟨e0, he0, rfl⟩
                                            have := ((wf_unpack (hM a b)).2.2 e0 he0).2; dsimp; omega),
            List.nil_append, List.nil_append]
          by_cases hai : a = i
          · subst hai; simp
          · have hne : a.val ≠ i.val := Fin.val_ne_of_ne hai; simp [hai, hne]
        have hrow : ∀ a : Fin s,
            (((List.finRange s).flatMap fun b => cell a b).filter fun e' => e'.v == N + s * s * Wm + i.val) =
            if a = i then (List.finRange s).map fun b =>
              { u := N + (i.val * s + b.val) * Wm + (M i b).snk, v := N + s * s * Wm + i.val, label := .const 1 }
            else [] := fun a => by
          have hgo : ∀ l : List (Fin s),
              ((l.flatMap fun b => cell a b).filter fun e' => e'.v == N + s * s * Wm + i.val) =
              if a = i then l.map fun b =>
                { u := N + (i.val * s + b.val) * Wm + (M i b).snk, v := N + s * s * Wm + i.val, label := .const 1 }
              else [] := fun l => by
            induction l with
            | nil => split_ifs <;> simp
            | cons b bs ihb =>
                rw [List.flatMap_cons, List.filter_append, hblk2 a b, ihb]
                by_cases hai : a = i <;> simp [hai]
          exact hgo (List.finRange s)
        have hgo1 : ∀ l : List (Fin s), l.Nodup → i ∈ l →
            ((l.flatMap fun a => (List.finRange s).flatMap fun b => cell a b).filter
                fun e' => e'.v == N + s * s * Wm + i.val) =
            (List.finRange s).map fun b =>
              { u := N + (i.val * s + b.val) * Wm + (M i b).snk, v := N + s * s * Wm + i.val, label := .const 1 } := by
          intro l hnd hmem; induction l with
          | nil => exact absurd hmem List.not_mem_nil
          | cons a as iha =>
              simp only [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.filter_append, hrow a]
              rcases List.mem_cons.mp hmem with rfl | hm
              · simp only [↓reduceIte]
                have hnil : ((as.flatMap fun a' => (List.finRange s).flatMap fun b => cell a' b).filter
                      fun e' => e'.v == N + s * s * Wm + i.val) = [] := by
                  rw [List.filter_eq_nil_iff]; intro e' he'
                  rcases List.mem_flatMap.mp he' with ⟨a', ha', he''⟩
                  have hne : a' ≠ i := fun h => hnd.1 (h ▸ ha')
                  have hr := hrow a'; simp only [hne, ↓reduceIte] at hr
                  rw [List.filter_eq_nil_iff] at hr; exact hr e' he''
                rw [hnil, List.append_nil]
              · have hne : a ≠ i := fun h => hnd.1 (h ▸ hm)
                simp only [hne, ↓reduceIte, List.nil_append]; exact iha hnd.2 hm
        exact hgo1 (List.finRange s) (List.nodup_finRange s) (List.mem_finRange i)
      rw [hflOut, List.map_map]
      have hsum : ((List.finRange s).map fun j => (Mmat ^ t *ᵥ uvec) j * (M i j).toMvPoly).sum =
          ∑ j : Fin s, (Mmat ^ t *ᵥ uvec) j * (M i j).toMvPoly := by
        rw [← Fin.sum_univ_def]
      have hmap : ((List.finRange s).map ((fun e' : ABPEdge F n =>
          val'.getD e'.u 0 * e'.label.eval MvPolynomial.C MvPolynomial.X) ∘ fun j =>
          { u := N + (i.val * s + j.val) * Wm + (M i j).snk, v := N + s * s * Wm + i.val, label := .const 1 })) =
          (List.finRange s).map fun j => (Mmat ^ t *ᵥ uvec) j * (M i j).toMvPoly := by
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp_apply, ABPLabel.eval, map_one, mul_one]; exact hslot i j
      rw [hmap, hsum, pow_succ', ← Matrix.mulVec_mulVec]; dsimp [Matrix.mulVec, dotProduct, Mmat]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end ABPInfrastructure

/-! ## Section 2: Repaired FPS Newton–Girard (`Lem 8`, `Prop 3`), Hankel = `Vandet²`, & `Lem 7` -/

section NewtonGirardAndHankel

/-- Elementary symmetric polynomial `e_j(p_0, ..., p_{r-1})`. -/
def elemSymm {R : Type} [CommRing R] (r : Nat) (p : Fin r → R) (j : Nat) : R :=
  ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j, ∏ k ∈ S, p k

/-- Power-sum symmetric polynomial `T_k(p_0, ..., p_{r-1}) = ∑_{i=0}^{r-1} p_i^k`. -/
def powerSum {R : Type} [CommRing R] (r : Nat) (p : Fin r → R) (k : Nat) : R :=
  ∑ i : Fin r, p i ^ k

/-- Vieta expansion `coeff_j (∏ (1 - p_k X)) = (-1)^j e_j(p)`. -/
theorem prod_one_sub_C_mul_X_coeff {R : Type} [CommRing R] (r : Nat) (p : Fin r → R) (j : Nat) :
    (∏ k : Fin r, (1 - Polynomial.C (p k) * Polynomial.X)).coeff j = (-1 : R) ^ j * elemSymm r p j := by
  have h1 : ∏ k : Fin r, (1 - Polynomial.C (p k) * Polynomial.X) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        Polynomial.C ((-1 : R) ^ S.card * ∏ k ∈ S, p k) * Polynomial.X ^ S.card := by
    have hadd : ∀ k : Fin r, 1 - Polynomial.C (p k) * Polynomial.X =
        (- Polynomial.C (p k) * Polynomial.X) + 1 := fun k => by ring
    simp_rw [hadd, Finset.prod_add]; refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one, show ∀ k : Fin r, -Polynomial.C (p k) * Polynomial.X =
      Polynomial.C (-p k) * Polynomial.X by intro k; simp, Finset.prod_mul_distrib,
      Finset.prod_const, ← map_prod, Finset.prod_neg]
  rw [h1, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq_of_mem_powersetCard_aux]
  · simp [elemSymm, Finset.mul_sum]
where
  Finset.sum_ite_eq_of_mem_powersetCard_aux :
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        (if j = S.card then (-1 : R) ^ S.card * ∏ k ∈ S, p k else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard j, (-1 : R) ^ j * ∏ k ∈ S, p k := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun S hS => by
      have hc := (Finset.mem_powersetCard.mp hS).2; rw [hc]
    ext S; simp [Finset.mem_powersetCard, eq_comm]

/-- Monic Vieta expansion `coeff_j (∏ (X - p_k)) = (-1)^{r-j} e_{r-j}(p)` for `j ≤ r`. -/
theorem prod_X_sub_C_coeff {R : Type} [CommRing R] (r : Nat) (p : Fin r → R) (j : Nat) :
    (∏ k : Fin r, (Polynomial.X - Polynomial.C (p k))).coeff j =
      if j ≤ r then (-1 : R) ^ (r - j) * elemSymm r p (r - j) else 0 := by
  have h1 : ∏ k : Fin r, (Polynomial.X - Polynomial.C (p k)) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        Polynomial.C ((-1 : R) ^ S.card * ∏ k ∈ S, p k) * Polynomial.X ^ (r - S.card) := by
    have hadd : ∀ k : Fin r, Polynomial.X - Polynomial.C (p k) = Polynomial.C (-p k) + Polynomial.X := fun k => by
      simp [sub_eq_add_neg, add_comm]
    simp_rw [hadd, Finset.prod_add]; refine Finset.sum_congr rfl fun S _ => ?_
    rw [← map_prod, Finset.prod_neg, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  rw [h1, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ r
  · simp only [hj, ↓reduceIte, elemSymm, Finset.mul_sum]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hcard : S.card ≤ r := by simpa using Finset.card_le_univ S
    omega
  · simp only [hj, ↓reduceIte]; refine Finset.sum_eq_zero fun S _ => ?_
    have hcard : S.card ≤ r := by simpa using Finset.card_le_univ S
    simp [show j ≠ r - S.card by omega]

/-- **Repaired `Proposition 3` Newton–Girard Polynomial (`jan10ERep`):**
`E_rep(u_1..u_i, w) := -∑_{ℓ=1}^i (1/ℓ) (∑_{j=1}^i (-1)^{j-1} u_j w^j)^ℓ`. -/
noncomputable def jan10ERep (F : Type) [Field F] {R : Type} [CommRing R] [Algebra F R]
    (i : Nat) (u : Fin i → R) : Polynomial R :=
  - ∑ ℓ : Fin i, Polynomial.C (algebraMap F R ((ℓ.val + 1 : F)⁻¹)) *
      (∑ j : Fin i, Polynomial.C ((-1 : R) ^ j.val * u j) * Polynomial.X ^ (j.val + 1)) ^ (ℓ.val + 1)

/-- **Original (Double-Sign) `Proposition 3` Polynomial (`jan10EOrig`):**
`E_orig(u_1..u_i, w) := ∑_{ℓ=1}^i (1/ℓ) (∑_{j=1}^i (-1)^j u_j w^j)^ℓ`. -/
noncomputable def jan10EOrig (F : Type) [Field F] {R : Type} [CommRing R] [Algebra F R]
    (i : Nat) (u : Fin i → R) : Polynomial R :=
  ∑ ℓ : Fin i, Polynomial.C (algebraMap F R ((ℓ.val + 1 : F)⁻¹)) *
    (∑ j : Fin i, Polynomial.C ((-1 : R) ^ (j.val + 1) * u j) * Polynomial.X ^ (j.val + 1)) ^ (ℓ.val + 1)

/-- **Repaired `Lemma 8` FPS Newton–Girard Identity (`jan10_lem8_fps_newton_girard`):**
Over `[Field F] [CharZero F]` and any `[CommRing R] [Algebra F R]`, for every `i ≥ 1` and every
`p : Fin r → R`, `[w^i] jan10ERep F i (e_1..e_i) = - (i : F)⁻¹ • T_i(p)`. -/
theorem jan10_lem8_fps_newton_girard {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R]
    (r i : Nat) (hi : 1 ≤ i) (p : Fin r → R) :
    (jan10ERep F i (fun j : Fin i => elemSymm r p (j.val + 1))).coeff i =
      - algebraMap F R ((i : F)⁻¹) * powerSum r p i := by
  let P : Polynomial R := ∏ k : Fin r, (1 - Polynomial.C (p k) * Polynomial.X)
  let V : Polynomial R :=
    ∑ j : Fin i, Polynomial.C ((-1 : R) ^ j.val * elemSymm r p (j.val + 1)) * Polynomial.X ^ (j.val + 1)
  let L : Polynomial R := jan10ERep F i (fun j : Fin i => elemSymm r p (j.val + 1))
  let S : Polynomial R :=
    - ∑ m : Fin i, Polynomial.C (algebraMap F R ((m.val + 1 : F)⁻¹) * powerSum r p (m.val + 1)) *
        Polynomial.X ^ (m.val + 1)
  have hP0 : P.coeff 0 = 1 := by
    dsimp [P]; rw [prod_one_sub_C_mul_X_coeff]; simp [elemSymm]
  have hV0 : V.coeff 0 = 0 := by
    dsimp [V]; rw [Polynomial.finsetSum_coeff]; exact Finset.sum_eq_zero fun j _ => by
      rw [Polynomial.coeff_C_mul_X_pow]; simp
  have hV_eq : ∀ m ≤ i, (1 - V).coeff m = P.coeff m := fun m hm => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, prod_one_sub_C_mul_X_coeff]
    cases m with
    | zero => simp [hV0, elemSymm]
    | succ k =>
        have hk : k < i := by omega
        dsimp [V]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨k, hk⟩ : Fin i)]
        · rw [Polynomial.coeff_C_mul_X_pow]; simp only [↓reduceIte, zero_sub, pow_succ']; ring
        · intro j _ hne
          have hne0 : k ≠ j.val := fun h => hne (Fin.ext h.symm)
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hne0, Ne.symm hne0]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hX_dvd_V : Polynomial.X ∣ V := Polynomial.X_dvd_iff.mpr hV0
  have hL_deriv : (1 - V) * Polynomial.derivative L = - Polynomial.derivative V + V ^ i * Polynomial.derivative V := by
    have hd : Polynomial.derivative L = - ∑ ℓ : Fin i, V ^ ℓ.val * Polynomial.derivative V := by
      dsimp only [L, jan10ERep]; rw [map_neg, map_sum]; congr 1
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      have hinv : algebraMap F R ((ℓ.val + 1 : F)⁻¹) * ((ℓ.val + 1 : Nat) : R) = 1 := by
        rw [show ((ℓ.val + 1 : Nat) : R) = algebraMap F R ((ℓ.val : F) + 1) by simp, ← map_mul]
        have hne : ((ℓ.val : F) + 1) ≠ 0 := by
          have : ((ℓ.val + 1 : Nat) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          simpa using this
        rw [inv_mul_cancel₀ hne, map_one]
      have hcast : Polynomial.C (algebraMap F R ((ℓ.val + 1 : F)⁻¹)) * ((ℓ.val + 1 : Nat) : Polynomial R) = 1 := by
        rw [show ((ℓ.val + 1 : Nat) : Polynomial R) = Polynomial.C ((ℓ.val + 1 : Nat) : R) by simp,
          ← map_mul, hinv, map_one]
      calc Polynomial.C (algebraMap F R ((ℓ.val + 1 : F)⁻¹)) *
            (((ℓ.val + 1 : Nat) : Polynomial R) * V ^ ℓ.val * Polynomial.derivative V)
          = (Polynomial.C (algebraMap F R ((ℓ.val + 1 : F)⁻¹)) * ((ℓ.val + 1 : Nat) : Polynomial R)) *
            (V ^ ℓ.val * Polynomial.derivative V) := by ring
        _ = V ^ ℓ.val * Polynomial.derivative V := by rw [hcast, one_mul]
    rw [hd, mul_neg, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun t => V ^ t) i]
    have hgeom : (1 - V) * ∑ t ∈ Finset.range i, V ^ t = 1 - V ^ i := by
      rw [mul_comm]; exact geom_sum_mul_neg V i
    rw [← mul_assoc, hgeom]; ring
  have hS_deriv_eq : Polynomial.derivative S =
      - ∑ m ∈ Finset.range i, Polynomial.C (powerSum r p (m + 1)) * Polynomial.X ^ m := by
    dsimp only [S]; rw [map_neg, map_sum]
    rw [Fin.sum_univ_eq_sum_range (fun m => Polynomial.derivative
      (Polynomial.C (algebraMap F R ((m + 1 : F)⁻¹) * powerSum r p (m + 1)) * Polynomial.X ^ (m + 1))) i]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hinv : algebraMap F R ((m + 1 : F)⁻¹) * ((m + 1 : Nat) : R) = 1 := by
      rw [show ((m + 1 : Nat) : R) = algebraMap F R ((m : F) + 1) by simp, ← map_mul]
      have hne : ((m : F) + 1) ≠ 0 := by
        have : ((m + 1 : Nat) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        simpa using this
      rw [inv_mul_cancel₀ hne, map_one]
    calc Polynomial.C (algebraMap F R ((m + 1 : F)⁻¹) * powerSum r p (m + 1)) *
          (Polynomial.C ((m + 1 : Nat) : R) * Polynomial.X ^ m)
        = Polynomial.C ((algebraMap F R ((m + 1 : F)⁻¹) * ((m + 1 : Nat) : R)) * powerSum r p (m + 1)) *
          Polynomial.X ^ m := by rw [← mul_assoc, ← Polynomial.C_mul]; congr 2; ring
      _ = Polynomial.C (powerSum r p (m + 1)) * Polynomial.X ^ m := by rw [hinv, one_mul]
  have hP_deriv : Polynomial.derivative P =
      ∑ k : Fin r, (∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (p j) * Polynomial.X)) * (- Polynomial.C (p k)) := by
    have hdp : ∀ (T : Finset (Fin r)) (f : Fin r → Polynomial R),
        Polynomial.derivative (∏ k ∈ T, f k) =
          ∑ k ∈ T, (∏ j ∈ T.erase k, f j) * Polynomial.derivative (f k) := by
      intro T f; induction T using Finset.cons_induction with
      | empty => simp
      | cons a T ha ih =>
          rw [Finset.prod_cons, Polynomial.derivative_mul, ih, Finset.sum_cons,
            Finset.erase_cons, Finset.mul_sum, mul_comm (Polynomial.derivative (f a))]
          congr 1; refine Finset.sum_congr rfl fun k hk => ?_
          have hne : a ≠ k := fun h => ha (h ▸ hk)
          rw [Finset.erase_cons_of_ne ha hne, Finset.prod_cons, mul_assoc]
    dsimp only [P]; rw [hdp Finset.univ]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sub, Polynomial.derivative_one, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      mul_one, zero_sub]
  have hPS_mod : ∀ t < i, (P * Polynomial.derivative S).coeff t = (Polynomial.derivative P).coeff t := fun t ht => by
    have hfac : P * Polynomial.derivative S =
        Polynomial.derivative P + Polynomial.X ^ i *
          ∑ k : Fin r, (∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (p j) * Polynomial.X)) *
            Polynomial.C (p k ^ (i + 1)) := by
      rw [hS_deriv_eq, hP_deriv, mul_neg, Finset.mul_sum]
      have hswap : ∑ m ∈ Finset.range i, P * (Polynomial.C (powerSum r p (m + 1)) * Polynomial.X ^ m) =
          ∑ k : Fin r, (∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (p j) * Polynomial.X)) *
            ((1 - Polynomial.C (p k) * Polynomial.X) *
              ∑ m ∈ Finset.range i, Polynomial.C (p k ^ (m + 1)) * Polynomial.X ^ m) := by
        calc ∑ m ∈ Finset.range i, P * (Polynomial.C (powerSum r p (m + 1)) * Polynomial.X ^ m)
            = ∑ m ∈ Finset.range i, ∑ k : Fin r, P * (Polynomial.C (p k ^ (m + 1)) * Polynomial.X ^ m) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                simp only [powerSum, map_sum, Finset.sum_mul, Finset.mul_sum]
          _ = ∑ k : Fin r, ∑ m ∈ Finset.range i, P * (Polynomial.C (p k ^ (m + 1)) * Polynomial.X ^ m) :=
                Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.mul_sum]
                have hPfac : P = (∏ j ∈ Finset.univ.erase k, (1 - Polynomial.C (p j) * Polynomial.X)) *
                    (1 - Polynomial.C (p k) * Polynomial.X) := by
                  dsimp [P]
                  exact (Finset.prod_erase_mul Finset.univ
                    (fun j => 1 - Polynomial.C (p j) * Polynomial.X) (Finset.mem_univ k)).symm
                rw [hPfac, mul_assoc]
      rw [hswap, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hgeom : (1 - Polynomial.C (p k) * Polynomial.X) *
          ∑ m ∈ Finset.range i, Polynomial.C (p k ^ (m + 1)) * Polynomial.X ^ m =
          Polynomial.C (p k) - Polynomial.C (p k ^ (i + 1)) * Polynomial.X ^ i := by
        have htr : ∑ m ∈ Finset.range i, Polynomial.C (p k ^ (m + 1)) * Polynomial.X ^ m =
            Polynomial.C (p k) * ∑ m ∈ Finset.range i, (Polynomial.C (p k) * Polynomial.X) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, pow_succ']
        rw [htr, mul_left_comm, mul_comm (1 - _), geom_sum_mul_neg (Polynomial.C (p k) * Polynomial.X) i]
        rw [mul_pow, ← map_pow]; simp only [mul_sub, mul_one, ← mul_assoc, ← map_mul, pow_succ']
      rw [hgeom]; ring
    rw [hfac, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h => absurd h (by omega)), add_zero]
  have hPL_mod : ∀ t < i, (P * Polynomial.derivative L).coeff t = (Polynomial.derivative P).coeff t := fun t ht => by
    have hEqP : (P * Polynomial.derivative L).coeff t = ((1 - V) * Polynomial.derivative L).coeff t := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have ha : ab.1 ≤ i := by have := Finset.mem_antidiagonal.mp hab; omega
      rw [hV_eq ab.1 ha]
    rw [hEqP, hL_deriv, Polynomial.coeff_add]
    have hzero : (V ^ i * Polynomial.derivative V).coeff t = 0 := by
      rcases hX_dvd_V with ⟨Q, hQ⟩
      rw [hQ, mul_pow, mul_assoc, Polynomial.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    rw [hzero, add_zero, Polynomial.coeff_neg, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    have := hV_eq (t + 1) (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_one,
      ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero t)), zero_sub] at this
    rw [← this]; ring
  have hderiv_eq : ∀ t < i, (Polynomial.derivative L).coeff t = (Polynomial.derivative S).coeff t := by
    intro t ht; induction t using Nat.strong_induction_on with
    | h t iht =>
        have hzero : (P * (Polynomial.derivative L - Polynomial.derivative S)).coeff t = 0 := by
          rw [mul_sub, Polynomial.coeff_sub, hPL_mod t ht, hPS_mod t ht, sub_self]
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, t)] at hzero
        · rw [hP0, one_mul, Polynomial.coeff_sub] at hzero; exact sub_eq_zero.mp hzero
        · intro ab hab hne
          have hsum := Finset.mem_antidiagonal.mp hab
          have hblt : ab.2 < t := by
            rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
            · exfalso; exact hne (Prod.ext h0 (by omega))
            · omega
          rw [Polynomial.coeff_sub, iht ab.2 hblt (Nat.lt_trans hblt ht), sub_self, mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add t)) h
  have hlast := hderiv_eq (i - 1) (by omega)
  rw [Polynomial.coeff_derivative, hS_deriv_eq, Polynomial.coeff_neg, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single (i - 1)] at hlast
  · simp only [show i - 1 + 1 = i by omega, Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hlast
    have hcast_i : ((i - 1 : Nat) : R) + 1 = (i : R) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hi]
    rw [hcast_i] at hlast
    have hinv : algebraMap F R ((i : F)⁻¹) * (i : R) = 1 := by
      rw [show (i : R) = algebraMap F R (i : F) by simp, ← map_mul]
      have hne : (i : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_mul_cancel₀ hne, map_one]
    calc L.coeff i = (algebraMap F R ((i : F)⁻¹) * (i : R)) * L.coeff i := by rw [hinv, one_mul]
      _ = algebraMap F R ((i : F)⁻¹) * (L.coeff i * (i : R)) := by ring
      _ = - algebraMap F R ((i : F)⁻¹) * powerSum r p i := by rw [hlast]; ring
  · intro m hm hne; rw [Polynomial.coeff_C_mul_X_pow]; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Refutation of Original Double-Sign `Proposition 3` (`jan10_prop3_double_sign_refutation`):**
At `r = 2, p = ![1, 2], i = 2`, `[w^2] E_orig = 13/2 ≠ -5/2 = -T_2/2`, while `[w^2] E_rep = -5/2`. -/
theorem jan10_prop3_double_sign_refutation {F : Type} [Field F] [CharZero F] :
    let p : Fin 2 → F := ![1, 2]
    let u : Fin 2 → F := fun j => elemSymm 2 p (j.val + 1)
    (jan10EOrig F 2 u).coeff 2 = (13 : F) / 2 ∧
    (jan10ERep F 2 u).coeff 2 = -(5 : F) / 2 ∧
    (jan10EOrig F 2 u).coeff 2 ≠ -((2 : F)⁻¹) * powerSum 2 p 2 := by
  intro p u
  have hu0 : u 0 = 3 := by
    have hs : ((Finset.univ : Finset (Fin 2)).powersetCard 1) = {{0}, {1}} := by decide
    dsimp [u, elemSymm]; rw [hs]; simp [p]; norm_num
  have hu1 : u 1 = 2 := by
    have hs : ((Finset.univ : Finset (Fin 2)).powersetCard 2) = {Finset.univ} := by decide
    dsimp [u, elemSymm]; rw [hs]; simp [Fin.prod_univ_two, p]
  have hT2 : powerSum 2 p 2 = 5 := by dsimp [powerSum]; rw [Fin.sum_univ_two]; simp [p]; norm_num
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have horig : (jan10EOrig F 2 u).coeff 2 = (13 : F) / 2 := by
    have hpoly : jan10EOrig F 2 u =
        Polynomial.C (-3 : F) * Polynomial.X + Polynomial.C (13 / 2 : F) * Polynomial.X ^ 2 +
        Polynomial.C (-6 : F) * Polynomial.X ^ 3 + Polynomial.C (2 : F) * Polynomial.X ^ 4 := by
      dsimp only [jan10EOrig]; rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Algebra.algebraMap_self, RingHom.id_apply, hu0, hu1]
      have h1 : Polynomial.C ((2 : F)⁻¹) *
            (Polynomial.C (-3 : F) * Polynomial.X + Polynomial.C (2 : F) * Polynomial.X ^ 2) ^ 2 =
          Polynomial.C (9 / 2 : F) * Polynomial.X ^ 2 + Polynomial.C (-6 : F) * Polynomial.X ^ 3 +
          Polynomial.C (2 : F) * Polynomial.X ^ 4 := by
        have h9 : (2 : F)⁻¹ * 9 = 9 / 2 := by field_simp [h2ne]
        have h12 : (2 : F)⁻¹ * (-12) = -6 := by field_simp [h2ne]; ring
        have h4 : (2 : F)⁻¹ * 4 = 2 := by field_simp [h2ne]; ring
        calc _ = Polynomial.C ((2 : F)⁻¹ * 9) * Polynomial.X ^ 2 +
              Polynomial.C ((2 : F)⁻¹ * (-12)) * Polynomial.X ^ 3 +
              Polynomial.C ((2 : F)⁻¹ * 4) * Polynomial.X ^ 4 := by
                simp only [map_mul, map_ofNat, map_neg]; ring
          _ = _ := by rw [h9, h12, h4]
      have h213 : (2 : F) + 9 / 2 = 13 / 2 := by field_simp [h2ne]; ring
      calc _ = Polynomial.C (-3 : F) * Polynomial.X + Polynomial.C (2 : F) * Polynomial.X ^ 2 +
            Polynomial.C ((2 : F)⁻¹) *
              (Polynomial.C (-3 : F) * Polynomial.X + Polynomial.C (2 : F) * Polynomial.X ^ 2) ^ 2 := by
                simp only [pow_zero, pow_one, show (-1 : F) ^ 2 = 1 by ring, one_mul, neg_one_mul,
                  Nat.cast_zero, zero_add, inv_one, Nat.cast_one,
                  show (1 : F) + 1 = 2 by norm_num, map_one, map_neg, map_ofNat]
        _ = Polynomial.C (-3 : F) * Polynomial.X + Polynomial.C ((2 : F) + 9 / 2) * Polynomial.X ^ 2 +
            Polynomial.C (-6 : F) * Polynomial.X ^ 3 + Polynomial.C (2 : F) * Polynomial.X ^ 4 := by
              rw [h1, map_add]; ring
        _ = _ := by rw [h213]
    rw [hpoly]; simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hrep : (jan10ERep F 2 u).coeff 2 = -(5 : F) / 2 := by
    have h := jan10_lem8_fps_newton_girard (F := F) (R := F) 2 2 (by omega) p
    simpa [u, hT2, div_eq_mul_inv, mul_comm] using h
  refine ⟨horig, hrep, ?_⟩
  rw [horig, hT2]; intro heq
  have h18 : (18 : F) = 0 := by
    have hmul := congrArg (· * (2 : F)) heq
    have hL : (13 : F) / 2 * 2 = 13 := div_mul_cancel₀ 13 h2ne
    have hR : -(2 : F)⁻¹ * 5 * 2 = -5 := by
      rw [mul_assoc, mul_comm (5 : F) 2, ← mul_assoc, neg_mul, inv_mul_cancel₀ h2ne]; ring
    rw [hL, hR] at hmul; linear_combination hmul
  exact (by norm_num : (18 : F) ≠ 0) h18

/-- Constructive `ABP F (n + 1)` computing `jan10ERep F i (U_0..U_{i-1})` with `w = Fin.last n`. -/
def jan10ERepABP {F : Type} [Field F] {n : Nat} (i : Nat) (U : Fin i → ABP F n) : ABP F (n + 1) :=
  let V := abpFinSum fun j : Fin i =>
    abpScale ((-1 : F) ^ j.val) (abpMul (abpLiftX (U j)) (abpPow (abpVar (Fin.last n)) (j.val + 1)))
  abpScale (-1 : F) (abpFinSum fun ℓ : Fin i => abpScale ((ℓ.val + 1 : F)⁻¹) (abpPow V (ℓ.val + 1)))

/-- **`Proposition 3` Power-Sum `ABP` Compilation (`jan10_prop3_power_sum_abp`):**
Given `ABP F n`s `E` computing `e_1(p)..e_r(p)` (size `≤ B`), builds an `ABP F n` computing
`T_k(p)` for ANY `k : Nat` in polynomial size `≤ 30 * (k + 2)^4 * (r * B + k^2 + 20)`. -/
def jan10PowerSumABP {F : Type} [Field F] {n r : Nat} (E : Fin r → ABP F n) (k : Nat) : ABP F n :=
  match k with
  | 0 => abpConst n (r : F)
  | m + 1 =>
      let U : Fin (m + 1) → ABP F n := fun j => if h : j.val < r then E ⟨j.val, h⟩ else abpConst n 0
      abpScale (-((m + 1 : Nat) : F)) (abpYCoeff (m + 1) (m + 1) (jan10ERepABP (m + 1) U))

/-- Specification of `jan10PowerSumABP`. -/
theorem jan10_prop3_power_sum_abp {F : Type} [Field F] [CharZero F] {n r : Nat}
    (p : Fin r → MvPolynomial (Fin n) F) (E : Fin r → ABP F n) (hE : ∀ j, (E j).WellFormed = true)
    (hE_eq : ∀ j : Fin r, (E j).toMvPoly = elemSymm r p (j.val + 1)) (B : Nat) (hB : ∀ j, (E j).size ≤ B) (k : Nat) :
    (jan10PowerSumABP E k).WellFormed = true ∧
    (jan10PowerSumABP E k).size ≤ 30 * (k + 2) ^ 4 * (r * B + k ^ 2 + 20) ∧
    (jan10PowerSumABP E k).toMvPoly = powerSum r p k := by
  cases k with
  | zero =>
      obtain ⟨h1, h2, h3⟩ := abpConst_spec n (r : F)
      exact ⟨h1, by dsimp [jan10PowerSumABP]; rw [h2]; have := Nat.zero_le (r * B); omega,
        by dsimp [jan10PowerSumABP, powerSum]; rw [h3]; simp⟩
  | succ m =>
      let U : Fin (m + 1) → ABP F n := fun j => if h : j.val < r then E ⟨j.val, h⟩ else abpConst n 0
      have hU_wf : ∀ j, (U j).WellFormed = true := fun j => by
        dsimp [U]; split_ifs with h; exact hE ⟨j.val, h⟩; exact (abpConst_spec n 0).1
      have hU_eq : ∀ j : Fin (m + 1), (U j).toMvPoly = elemSymm r p (j.val + 1) := fun j => by
        dsimp [U]; split_ifs with h
        · exact hE_eq ⟨j.val, h⟩
        · rw [(abpConst_spec n (0 : F)).2.2, map_zero]; dsimp [elemSymm]
          rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
      let termV : Fin (m + 1) → ABP F (n + 1) := fun j =>
        abpScale ((-1 : F) ^ j.val) (abpMul (abpLiftX (U j)) (abpPow (abpVar (Fin.last n)) (j.val + 1)))
      have htv : ∀ j : Fin (m + 1), (termV j).WellFormed = true ∧
          (termV j).size = (U j).size + 4 * (j.val + 1) + 8 ∧
          (termV j).toMvPoly = MvPolynomial.C ((-1 : F) ^ j.val) *
            (MvPolynomial.rename Fin.castSucc (U j).toMvPoly * MvPolynomial.X (Fin.last n) ^ (j.val + 1)) := fun j => by
        obtain ⟨l1, l2, l3⟩ := abpLiftX_spec (U j) (hU_wf j)
        obtain ⟨v1, v2, v3⟩ := abpVar_spec (F := F) (Fin.last n)
        obtain ⟨p1, p2, p3⟩ := abpPow_spec _ v1 (j.val + 1)
        obtain ⟨m1, m2, m3⟩ := abpMul_spec _ _ l1 p1
        obtain ⟨s1, s2, s3⟩ := abpScale_spec ((-1 : F) ^ j.val) _ m1
        exact ⟨s1, by dsimp [termV]; rw [s2, m2, l2, p2, v2]; omega, by dsimp [termV]; rw [s3, m3, l3, p3, v3]⟩
      let V := abpFinSum termV
      obtain ⟨hVwf, hVsz, hVp⟩ := abpFinSum_spec termV fun j => (htv j).1
      let termL : Fin (m + 1) → ABP F (n + 1) := fun ℓ =>
        abpScale ((ℓ.val + 1 : F)⁻¹) (abpPow V (ℓ.val + 1))
      have htl : ∀ ℓ : Fin (m + 1), (termL ℓ).WellFormed = true ∧
          (termL ℓ).size = 8 + (ℓ.val + 1) * V.size ∧
          (termL ℓ).toMvPoly = MvPolynomial.C ((ℓ.val + 1 : F)⁻¹) * V.toMvPoly ^ (ℓ.val + 1) := fun ℓ => by
        obtain ⟨p1, p2, p3⟩ := abpPow_spec V hVwf (ℓ.val + 1)
        obtain ⟨s1, s2, s3⟩ := abpScale_spec ((ℓ.val + 1 : F)⁻¹) _ p1
        exact ⟨s1, by dsimp [termL]; rw [s2, p2]; omega, by dsimp [termL]; rw [s3, p3]⟩
      obtain ⟨hLwf, hLsz, hLp⟩ := abpFinSum_spec termL fun ℓ => (htl ℓ).1
      obtain ⟨hEwf, hEsz, hEp⟩ := abpScale_spec (-1 : F) (abpFinSum termL) hLwf
      obtain ⟨hYwf, hYsz, hYp⟩ := abpYCoeff_spec (m + 1) (m + 1) (le_refl _) (jan10ERepABP (m + 1) U) hEwf
      obtain ⟨hFwf, hFsz, hFp⟩ := abpScale_spec (-((m + 1 : Nat) : F)) _ hYwf
      refine ⟨hFwf, ?_, ?_⟩
      · have hUs : ∑ j : Fin (m + 1), (U j).size ≤ r * B + 4 * (m + 1) := by
          have h1 : ∀ j : Fin (m + 1), (U j).size ≤ (if j.val < r then B else 0) + 4 := fun j => by
            dsimp [U]; split_ifs with h
            · have := hB ⟨j.val, h⟩; omega
            · rw [(abpConst_spec n (0 : F)).2.1]
          refine le_trans (Finset.sum_le_sum fun j _ => h1 j) ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_comm (m + 1) 4]
          have h2 : ∑ j : Fin (m + 1), (if j.val < r then B else 0) ≤ r * B := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right B ?_
            have hinj : ∀ a ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < r),
                a.val ∈ Finset.range r := fun a ha =>
              Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
            simpa using Finset.card_le_card_of_injOn Fin.val hinj (fun _ _ _ _ h => Fin.ext h)
          omega
        have hVle : V.size ≤ r * B + 4 * (m + 1) ^ 2 + 17 * (m + 1) + 4 := by
          have hs1 : ∑ j : Fin (m + 1), (termV j).size ≤
              ∑ j : Fin (m + 1), (U j).size + (m + 1) * (4 * (m + 1) + 8) := by
            calc ∑ j : Fin (m + 1), (termV j).size
                = ∑ j : Fin (m + 1), ((U j).size + 4 * (j.val + 1) + 8) := Finset.sum_congr rfl fun j _ => (htv j).2.1
              _ ≤ ∑ j : Fin (m + 1), ((U j).size + (4 * (m + 1) + 8)) := Finset.sum_le_sum fun j _ => by omega
              _ = ∑ j : Fin (m + 1), (U j).size + (m + 1) * (4 * (m + 1) + 8) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have hsq : (m + 1) * (4 * (m + 1) + 8) = 4 * (m + 1) ^ 2 + 8 * (m + 1) := by ring
          dsimp [V] at hVsz ⊢; omega
        have hLle : (jan10ERepABP (m + 1) U).size ≤ 8 + 13 * (m + 1) + (m + 1) ^ 2 * V.size := by
          change (abpScale (-1 : F) (abpFinSum termL)).size ≤ _
          have hs2 : ∑ ℓ : Fin (m + 1), (termL ℓ).size ≤ (m + 1) * (8 + (m + 1) * V.size) := by
            calc ∑ ℓ : Fin (m + 1), (termL ℓ).size
                = ∑ ℓ : Fin (m + 1), (8 + (ℓ.val + 1) * V.size) := Finset.sum_congr rfl fun ℓ _ => (htl ℓ).2.1
              _ ≤ ∑ _ : Fin (m + 1), (8 + (m + 1) * V.size) :=
                  Finset.sum_le_sum fun ℓ _ => Nat.add_le_add_left (Nat.mul_le_mul_right V.size ℓ.isLt) 8
              _ = (m + 1) * (8 + (m + 1) * V.size) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have hsq : (m + 1) * (8 + (m + 1) * V.size) = 8 * (m + 1) + (m + 1) ^ 2 * V.size := by ring
          omega
        have hsz0 : (jan10PowerSumABP E (m + 1)).size =
            (abpYCoeff (m + 1) (m + 1) (jan10ERepABP (m + 1) U)).size + 4 := hFsz
        have hV2 : V.size ≤ 22 * (r * B + (m + 1) ^ 2 + 20) := by
          have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by omega) _; omega
        have hL2 : (jan10ERepABP (m + 1) U).size ≤ 25 * (m + 1) ^ 2 * (r * B + (m + 1) ^ 2 + 20) := by
          have h1 := Nat.mul_le_mul_left ((m + 1) ^ 2) hV2
          have h2 : 8 + 13 * (m + 1) ≤ 3 * (m + 1) ^ 2 * (r * B + (m + 1) ^ 2 + 20) := by
            have : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
            have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by omega) _
            have : 20 ≤ r * B + (m + 1) ^ 2 + 20 := by omega
            nlinarith
          have heq : (m + 1) ^ 2 * (22 * (r * B + (m + 1) ^ 2 + 20)) + 3 * (m + 1) ^ 2 * (r * B + (m + 1) ^ 2 + 20) =
              25 * (m + 1) ^ 2 * (r * B + (m + 1) ^ 2 + 20) := by ring
          omega
        have hY2 : (abpYCoeff (m + 1) (m + 1) (jan10ERepABP (m + 1) U)).size ≤
            25 * (m + 3) ^ 4 * (r * B + (m + 1) ^ 2 + 20) := by
          have h1 := le_trans hYsz (Nat.mul_le_mul_left (m + 2) hL2)
          have hpow : (m + 2) * (m + 1) ^ 2 ≤ (m + 3) ^ 4 := by
            calc (m + 2) * (m + 1) ^ 2 ≤ (m + 3) * (m + 3) ^ 2 :=
                  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
              _ = (m + 3) ^ 3 := by ring
              _ ≤ (m + 3) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          have heq1 : (m + 2) * (25 * (m + 1) ^ 2 * (r * B + (m + 1) ^ 2 + 20)) =
              25 * ((m + 2) * (m + 1) ^ 2) * (r * B + (m + 1) ^ 2 + 20) := by ring
          rw [heq1] at h1
          exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 25 hpow))
        have h4 : 4 ≤ 5 * (m + 3) ^ 4 * (r * B + (m + 1) ^ 2 + 20) := by
          have : 1 ≤ (m + 3) ^ 4 := Nat.one_le_pow _ _ (by omega)
          have : 1 ≤ r * B + (m + 1) ^ 2 + 20 := by omega
          nlinarith
        have hsum30 : 25 * (m + 3) ^ 4 * (r * B + (m + 1) ^ 2 + 20) + 5 * (m + 3) ^ 4 * (r * B + (m + 1) ^ 2 + 20) =
            30 * (m + 3) ^ 4 * (r * B + (m + 1) ^ 2 + 20) := by ring
        have hm3 : m + 1 + 2 = m + 3 := by omega
        rw [hsz0, hm3]; omega
      · dsimp only [jan10PowerSumABP]; rw [hFp, hYp]
        have hEqPoly : finSuccEquivLast F n (jan10ERepABP (m + 1) U).toMvPoly =
            jan10ERep F (m + 1) (fun j => elemSymm r p (j.val + 1)) := by
          change finSuccEquivLast F n (abpScale (-1 : F) (abpFinSum termL)).toMvPoly = _
          rw [hEp, hLp, map_mul, finSuccEquivLast_C, map_sum]
          dsimp only [jan10ERep]
          simp only [map_neg, map_one]
          rw [show (-1 : Polynomial (MvPolynomial (Fin n) F)) *
              ∑ x, (finSuccEquivLast F n) (termL x).toMvPoly =
              - ∑ x, (finSuccEquivLast F n) (termL x).toMvPoly by ring]
          have hVpoly : finSuccEquivLast F n V.toMvPoly =
              ∑ j : Fin (m + 1),
                Polynomial.C ((-1 : MvPolynomial (Fin n) F) ^ j.val * elemSymm r p (j.val + 1)) *
                  Polynomial.X ^ (j.val + 1) := by
            rw [hVp, map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [(htv j).2.2, map_mul, map_mul, finSuccEquivLast_C,
              finSuccEquivLast_rename_castSucc, map_pow (finSuccEquivLast F n), finSuccEquivLast_X_last,
              hU_eq j, ← mul_assoc, ← Polynomial.C_mul, map_pow, map_neg, map_one]
          congr 1; refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [(htl ℓ).2.2, map_mul, finSuccEquivLast_C, map_pow, hVpoly, ← MvPolynomial.algebraMap_eq]
        rw [hEqPoly, jan10_lem8_fps_newton_girard (F := F) (R := MvPolynomial (Fin n) F) r (m + 1) (by omega) p,
          MvPolynomial.algebraMap_eq, map_neg, neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one, one_mul]

/-- Hankel power-sum matrix `(T_{a+b}(p))_{0 ≤ a, b < r}` (`Equation 2`). -/
def hankelPowerSum {R : Type} [CommRing R] (r : Nat) (p : Fin r → R) : Matrix (Fin r) (Fin r) R :=
  fun a b => powerSum r p (a.val + b.val)

/-- **Equation (2) Hankel Identity (`jan10_prop4_hankel_eq_vandet_sq`):**
`det(T_{a+b}(p)) = Vandet(p)^2`. -/
theorem jan10_prop4_hankel_eq_vandet_sq {R : Type} [CommRing R] (r : Nat) (p : Fin r → R) :
    (hankelPowerSum r p).det = (Matrix.vandermonde p).det ^ 2 := by
  have hmul : hankelPowerSum r p = (Matrix.vandermonde p)ᵀ * Matrix.vandermonde p := by
    ext a b; simp [hankelPowerSum, powerSum, Matrix.mul_apply, Matrix.vandermonde_apply, pow_add]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose, sq]

/-- **`Lemma 7` Projected Eigenbasis Matrix `V'` (`valiantBasisV'`):**
Places `w_k = Π v_k` in columns `1 .. r` and `e_t` in columns `0, r + 1 .. s - 1`. -/
noncomputable def valiantBasisV' {F : Type} [CommRing F] {n : Nat}
    (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (p : Fin r → MvPolynomial (Fin n) F) :
    Matrix (Fin (stdValiantDim r Ψ)) (Fin (stdValiantDim r Ψ)) (MvPolynomial (Fin n) F) :=
  let s := stdValiantDim r Ψ
  fun i t =>
    if h : 1 ≤ t.val ∧ t.val ≤ r then
      let k : Fin r := ⟨t.val - 1, by omega⟩
      let N := stdValiantA r Ψ - p k • stdValiantB s r
      (valiantProj s r *ᵥ fun j => (replaceRowCol N (stdValiantIdx r Ψ 0) j).det) i
    else if i = t then 1 else 0

private theorem valiantBasisV'_det_sq {F : Type} [Field F] {n : Nat}
    (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (p : Fin r → MvPolynomial (Fin n) F)
    (hroot : ∀ k : Fin r, ∑ i : Fin (r + 1), (Ψ i).toMvPoly * p k ^ i.val = 0) :
    (valiantBasisV' r Ψ p).det ^ 2 = (Ψ (Fin.last r)).toMvPoly ^ (2 * r) * (Matrix.vandermonde p).det ^ 2 ∧
    ((Ψ (Fin.last r)).toMvPoly ≠ 0 → Function.Injective p → (valiantBasisV' r Ψ p).det ≠ 0) := by
  have hs : r + 2 ≤ stdValiantDim r Ψ := (jan10_prop1_valiant_pencil r Ψ).1
  let R := MvPolynomial (Fin n) F
  let Cr : R := (Ψ (Fin.last r)).toMvPoly
  let isMid : Fin (stdValiantDim r Ψ) → Prop := fun i => 1 ≤ i.val ∧ i.val ≤ r
  let eqvMid : Fin r ≃ { i : Fin (stdValiantDim r Ψ) // isMid i } :=
    { toFun := fun k => ⟨⟨k.val + 1, by omega⟩, by dsimp [isMid]; omega⟩
      invFun := fun x => ⟨x.1.val - 1, by have := x.2; dsimp [isMid] at this; omega⟩
      left_inv := fun k => by ext; simp
      right_inv := fun x => by ext; have := x.2; dsimp [isMid] at this; simp; omega }
  let eqvAll : Fin r ⊕ { i : Fin (stdValiantDim r Ψ) // ¬ isMid i } ≃ Fin (stdValiantDim r Ψ) :=
    (Equiv.sumCongr eqvMid (Equiv.refl _)).trans (Equiv.sumCompl isMid)
  let Wsub : Matrix (Fin r) (Fin r) R := fun a b => p b ^ (r - (a.val + 1)) * (-1) ^ (a.val + 2) * Cr
  have hsub : (valiantBasisV' r Ψ p).submatrix eqvAll eqvAll = Matrix.fromBlocks Wsub 0 0 1 := by
    have hidx : ∀ a : Fin r, (stdValiantIdx r Ψ ⟨a.val + 1, by omega⟩ : Fin (stdValiantDim r Ψ)) =
        ⟨a.val + 1, by omega⟩ := fun a => by
      ext; change (finSumFinEquiv (Sum.inl (⟨a.val + 1, by omega⟩ : Fin (r + 2)))).val = a.val + 1
      rw [finSumFinEquiv_apply_left]; rfl
    apply Matrix.ext; intro x y; rcases x with a | a <;> rcases y with b | b
    · change valiantBasisV' r Ψ p ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ = Wsub a b
      unfold valiantBasisV'
      have hbin : 1 ≤ b.val + 1 ∧ b.val + 1 ≤ r := by omega
      have hain : 1 ≤ a.val + 1 ∧ a.val + 1 ≤ r := by omega
      split_ifs with h1
      · simp only [Nat.add_sub_cancel, Fin.eta, valiantProj, Matrix.mulVec_diagonal,
          hain, and_self, ↓reduceIte, one_mul]
        rw [← hidx a]; exact (jan10_lem5_valiant_eigenvector r Ψ hΨ (p b) (hroot b)).2.2 a
      · exact absurd hbin h1
    · change valiantBasisV' r Ψ p ⟨a.val + 1, by omega⟩ b.1 = 0
      unfold valiantBasisV'; have hnb : ¬ (1 ≤ b.1.val ∧ b.1.val ≤ r) := b.2
      have hne : (⟨a.val + 1, by omega⟩ : Fin (stdValiantDim r Ψ)) ≠ b.1 :=
        fun h => hnb (by rw [← h]; dsimp; omega)
      simp only [hnb, hne, ↓reduceDIte, ↓reduceIte]
    · change valiantBasisV' r Ψ p a.1 ⟨b.val + 1, by omega⟩ = 0
      unfold valiantBasisV'; have hna : ¬ (1 ≤ a.1.val ∧ a.1.val ≤ r) := a.2
      have hbin : 1 ≤ b.val + 1 ∧ b.val + 1 ≤ r := by omega
      split_ifs with h1
      · simp only [valiantProj, Matrix.mulVec_diagonal, hna, ↓reduceIte, zero_mul]
      · exact absurd hbin h1
    · change valiantBasisV' r Ψ p a.1 b.1 = if a = b then 1 else 0
      unfold valiantBasisV'; have hnb : ¬ (1 ≤ b.1.val ∧ b.1.val ≤ r) := b.2
      simp only [hnb, ↓reduceDIte]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, show a.1 ≠ b.1 from fun h => hab (Subtype.ext h)]
  have hdet_sq : (valiantBasisV' r Ψ p).det ^ 2 = Cr ^ (2 * r) * (Matrix.vandermonde p).det ^ 2 := by
    have hVdet : (valiantBasisV' r Ψ p).det = Wsub.det := by
      rw [← Matrix.det_submatrix_equiv_self eqvAll (valiantBasisV' r Ψ p), hsub,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    let rev : Equiv.Perm (Fin r) := Fin.revPerm
    have hWfac : Wsub = (Matrix.diagonal fun a : Fin r => (-1 : R) ^ (a.val + 2) * Cr) *
        ((Matrix.vandermonde p)ᵀ.submatrix rev id) := by
      apply Matrix.ext; intro a b
      simp only [Wsub, Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply, rev, Fin.revPerm_apply, Fin.val_rev, id_eq]
      rw [show r - (a.val + 1) = r - 1 - a.val by omega]; ring
    rw [hVdet, hWfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute, Matrix.det_transpose]
    have hprod_sq : (∏ a : Fin r, ((-1 : R) ^ (a.val + 2) * Cr)) ^ 2 = Cr ^ (2 * r) := by
      rw [← Finset.prod_pow]; simp only [mul_pow, ← pow_mul, show ∀ k : Nat, (-1 : R) ^ (k * 2) = 1 by
        intro k; rw [mul_comm, pow_mul]; norm_num, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul]
    have hsign_sq : (↑↑rev.sign : R) ^ 2 = 1 := by
      rcases Int.units_eq_one_or rev.sign with h | h <;> rw [h] <;> simp
    calc ((∏ a : Fin r, (-1 : R) ^ (a.val + 2) * Cr) * ((↑↑rev.sign : R) * (Matrix.vandermonde p).det)) ^ 2
        = (∏ a : Fin r, (-1 : R) ^ (a.val + 2) * Cr) ^ 2 * (↑↑rev.sign : R) ^ 2 *
            (Matrix.vandermonde p).det ^ 2 := by ring
      _ = Cr ^ (2 * r) * (Matrix.vandermonde p).det ^ 2 := by rw [hprod_sq, hsign_sq, mul_one]
  refine ⟨hdet_sq, fun hCr hinj hzero => ?_⟩
  have hv0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hsq0 : (valiantBasisV' r Ψ p).det ^ 2 = 0 := by rw [hzero]; simp
  rw [hdet_sq] at hsq0
  exact mul_ne_zero (pow_ne_zero (2 * r) hCr) (pow_ne_zero 2 hv0) hsq0

/-- **`Lemma 7` & `Remark 1` Projected Eigenbasis Theorem (`jan10_lem7_projected_eigenbasis`):**
Proves `det(V')^2 = C_r^{2r} * Vandet(p)^2`, `V'.det ≠ 0` when `C_r ≠ 0` and `p` is injective,
entry degree bound `≤ s * max 1 d`, and compiles `det(V')^2` to a polynomial-size `ABP`. -/
theorem jan10_lem7_projected_eigenbasis {F : Type} [Field F] [CharZero F] {n : Nat}
    (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (p : Fin r → MvPolynomial (Fin n) F)
    (hroot : ∀ k : Fin r, ∑ i : Fin (r + 1), (Ψ i).toMvPoly * p k ^ i.val = 0)
    (E : Fin r → ABP F n) (hE : ∀ j, (E j).WellFormed = true)
    (hE_eq : ∀ j : Fin r, (E j).toMvPoly = elemSymm r p (j.val + 1)) (B : Nat) (hB : ∀ j, (E j).size ≤ B) :
    let s := stdValiantDim r Ψ
    let V' := valiantBasisV' r Ψ p
    V'.det ^ 2 = (Ψ (Fin.last r)).toMvPoly ^ (2 * r) * (Matrix.vandermonde p).det ^ 2 ∧
    ((Ψ (Fin.last r)).toMvPoly ≠ 0 → Function.Injective p → V'.det ≠ 0) ∧
    (∀ d : Nat, (∀ k : Fin r, (p k).totalDegree ≤ d) →
      ∀ i t : Fin s, (V' i t).totalDegree ≤ s * max 1 d) ∧
    ∃ D_abp : ABP F n, D_abp.WellFormed = true ∧
      D_abp.size ≤ 4 + 2 * r * (Ψ (Fin.last r)).size +
        32 * (r + 2) ^ 8 * (30 * (2 * r + 2) ^ 4 * (r * B + (2 * r) ^ 2 + 20) + 2) ∧
      D_abp.toMvPoly = V'.det ^ 2 := by
  obtain ⟨hdet_sq, hV'_ne⟩ := valiantBasisV'_det_sq r Ψ hΨ p hroot
  refine ⟨hdet_sq, hV'_ne, fun d hd i t => ?_, ?_⟩
  · unfold valiantBasisV'; split_ifs with h
    · let k : Fin r := ⟨t.val - 1, by omega⟩
      simp only [valiantProj, Matrix.mulVec_diagonal]; split_ifs
      · rw [one_mul]
        have hlem := (jan10_lem5_valiant_eigenvector r Ψ hΨ (p k) (hroot k)).2.1 (stdValiantIdx r Ψ 0) i
        exact le_trans hlem (Nat.mul_le_mul_left (stdValiantDim r Ψ) (max_le_max_left 1 (hd k)))
      · simp
    · simp
    · simp
  · let Hmat : Fin r → Fin r → ABP F n := fun a b => jan10PowerSumABP E (a.val + b.val)
    let Mmax := 30 * (2 * r + 2) ^ 4 * (r * B + (2 * r) ^ 2 + 20)
    have hHwf : ∀ a b : Fin r, (Hmat a b).WellFormed = true := fun a b =>
      (jan10_prop3_power_sum_abp p E hE hE_eq B hB (a.val + b.val)).1
    have hHsz : ∀ a b : Fin r, (Hmat a b).size ≤ Mmax := fun a b => by
      have h1 := (jan10_prop3_power_sum_abp p E hE hE_eq B hB (a.val + b.val)).2.1
      have hab : a.val + b.val ≤ 2 * r := by omega
      have hp1 : (a.val + b.val + 2) ^ 4 ≤ (2 * r + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hp2 : (a.val + b.val) ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left hab 2
      exact le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left 30 hp1) (by omega))
    obtain ⟨hd1, hd2, hd3⟩ := abpMatrixDet_spec r Hmat hHwf Mmax hHsz
    obtain ⟨hp1, hp2, hp3⟩ := abpPow_spec (Ψ (Fin.last r)) (hΨ (Fin.last r)) (2 * r)
    obtain ⟨hm1, hm2, hm3⟩ := abpMul_spec _ _ hp1 hd1
    refine ⟨abpMul (abpPow (Ψ (Fin.last r)) (2 * r)) (abpMatrixDet r Hmat), hm1, ?_, ?_⟩
    · rw [hm2, hp2]; dsimp [Mmax] at hd2; omega
    · rw [hm3, hp3, hd3, hdet_sq, ← jan10_prop4_hankel_eq_vandet_sq]
      congr 1; congr 1; apply Matrix.ext; intro a b
      exact (jan10_prop3_power_sum_abp p E hE hE_eq B hB (a.val + b.val)).2.2

end NewtonGirardAndHankel

/-! ## Section 3: Nonsingular `P, g, M` (`Lem 9`), Starting Vector `u` (`Lem 10`), & `Lem 6` -/

section PowerIterationCore

private def replaceRowColABP {F : Type} [Zero F] [One F] {n s : Nat}
    (M : Fin s → Fin s → ABP F n) (i₀ j₀ : Fin s) : Fin s → Fin s → ABP F n :=
  fun i j => if i = i₀ then (if j = j₀ then abpConst n 1 else abpConst n 0)
             else (if j = j₀ then abpConst n 0 else M i j)

private theorem replaceRowColABP_spec {F : Type} [CommRing F] {n s : Nat}
    (M : Fin s → Fin s → ABP F n) (hM : ∀ i j, (M i j).WellFormed = true)
    (B : Nat) (hB : ∀ i j, (M i j).size ≤ B) (i₀ j₀ : Fin s) :
    (∀ i j, (replaceRowColABP M i₀ j₀ i j).WellFormed = true) ∧
    (∀ i j, (replaceRowColABP M i₀ j₀ i j).size ≤ max B 4) ∧
    (Matrix.of fun i j => (replaceRowColABP M i₀ j₀ i j).toMvPoly) =
      replaceRowCol (Matrix.of fun i j => (M i j).toMvPoly) i₀ j₀ := by
  refine ⟨fun i j => by dsimp [replaceRowColABP]; split_ifs <;> first | exact (abpConst_spec n _).1 | exact hM i j,
    fun i j => by
      dsimp [replaceRowColABP]; split_ifs
      · rw [(abpConst_spec n (1 : F)).2.1]; exact le_max_right _ _
      · rw [(abpConst_spec n (0 : F)).2.1]; exact le_max_right _ _
      · rw [(abpConst_spec n (0 : F)).2.1]; exact le_max_right _ _
      · exact le_trans (hB i j) (le_max_left _ _),
    by apply Matrix.ext; intro i j; dsimp [replaceRowColABP, replaceRowCol]; split_ifs <;>
         simp [(abpConst_spec n (1 : F)).2.2, (abpConst_spec n (0 : F)).2.2]⟩

private noncomputable def abpOfDegLeOne {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) : ABP F n :=
  { numVerts := 2, src := 0, snk := 1
    edges := { u := 0, v := 1, label := .const (p.coeff 0) } ::
      (List.finRange n).map fun k =>
        { u := 0, v := 1, label := .scaleVar (p.coeff (Finsupp.single k 1)) k } }

private theorem abpOfDegLeOne_spec {F : Type} [CommRing F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (hp : p.totalDegree ≤ 1) :
    (abpOfDegLeOne p).WellFormed = true ∧ (abpOfDegLeOne p).size = n + 4 ∧
    (abpOfDegLeOne p).toMvPoly = p := by
  have hwf : (abpOfDegLeOne p).WellFormed = true := by
    simp [abpOfDegLeOne, ABP.WellFormed]
  have hsz : (abpOfDegLeOne p).size = n + 4 := by
    simp [abpOfDegLeOne, ABP.size]; omega
  refine ⟨hwf, hsz, ?_⟩
  have heval : (abpOfDegLeOne p).toMvPoly = MvPolynomial.C (p.coeff 0) +
      ∑ k : Fin n, MvPolynomial.C (p.coeff (Finsupp.single k 1)) * MvPolynomial.X k := by
    have hflt : (abpOfDegLeOne p).edges.filter (fun e => e.v == 1) = (abpOfDegLeOne p).edges := by
      rw [List.filter_eq_self]; intro e he
      dsimp only [abpOfDegLeOne] at he
      rcases List.mem_cons.mp he with rfl | he'
      · rfl
      · rcases List.mem_map.mp he' with ⟨k, _, rfl⟩; rfl
    have hCu : ∀ e ∈ (abpOfDegLeOne p).edges, e.u < e.v := fun e he => (wf_unpack hwf).2.2 e he |>.1
    have h0 : (evalABPVerts 0 (abpOfDegLeOne p).edges MvPolynomial.C MvPolynomial.X 2).getD 0 0 = 1 := by
      rw [evalABPVerts_getD_step_of_wf 0 _ hCu _ _ (by omega),
        filter_v_nil _ 0 (fun e he => by have := hCu e he; omega)]; simp
    rw [ABP.toMvPoly, ABP.evalRing]
    change (evalABPVerts 0 (abpOfDegLeOne p).edges MvPolynomial.C MvPolynomial.X 2).getD 1 0 = _
    rw [evalABPVerts_getD_step_of_wf 0 _ hCu _ _ (by omega)]
    simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, zero_add, hflt]
    conv_lhs => arg 1; arg 2; dsimp only [abpOfDegLeOne]
    rw [List.map_cons, List.sum_cons, List.map_map]
    simp only [h0, one_mul, ABPLabel.eval]
    congr 1
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, ABPLabel.eval, h0, one_mul]
  rw [heval]; apply MvPolynomial.ext; intro m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  change (MvPolynomial.C (p.coeff 0)).coeff m +
      (∑ k : Fin n, MvPolynomial.C (p.coeff (Finsupp.single k 1)) * MvPolynomial.X k).coeff m = p.coeff m
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C]
  simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte, add_eq_left]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : Finsupp.single k (1 : Nat) ≠ 0 := by simp
    simp [this]
  · simp only [show (0 : Fin n →₀ Nat) ≠ m from Ne.symm hm0, ↓reduceIte, zero_add]
    have hsum_pos : 1 ≤ m.sum fun _ e => e := by
      have hex : ∃ k, m k ≠ 0 := by
        by_contra hall; push Not at hall; exact hm0 (Finsupp.ext hall)
      rcases hex with ⟨k, hk⟩
      have hmem : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
      have hle : m k ≤ m.sum fun _ e => e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    by_cases hsum1 : m.sum (fun _ e => e) = 1
    · have hex : ∃ k : Fin n, m = Finsupp.single k 1 := by
        have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
        rcases hne with ⟨k, hk⟩
        have hmk : 1 ≤ m k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have hle : m k ≤ m.sum fun _ e => e := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
        have hmk1 : m k = 1 := by omega
        refine ⟨k, Finsupp.ext fun j => ?_⟩
        by_cases hjk : j = k
        · subst hjk; simp [hmk1]
        · simp only [Finsupp.single_apply, show k ≠ j from Ne.symm hjk, ↓reduceIte]
          by_contra hmj
          have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
          have hpair : m k + m j ≤ m.sum fun _ e => e := by
            have hsub : ({k, j} : Finset (Fin n)) ⊆ m.support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x) hsub
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hjk)] at hs; exact hs
          omega
      rcases hex with ⟨k₀, rfl⟩
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hne
        have : Finsupp.single k (1 : Nat) ≠ Finsupp.single k₀ 1 := fun h => hne (by
          have := congrArg (fun f : Fin n →₀ Nat => f k) h
          simp [Finsupp.single_eq_of_ne hne] at this)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · have hge2 : 2 ≤ m.sum fun _ e => e := by omega
      have hzero : p.coeff m = 0 := by
        by_contra hne
        have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : m.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hmem
        omega
      rw [hzero]; refine Finset.sum_eq_zero fun k _ => ?_
      have hne : Finsupp.single k (1 : Nat) ≠ m := fun h => by
        rw [← h, Finsupp.sum_single_index rfl] at hge2; omega
      simp [hne]

private def abpMatAdjugateEntry {F : Type} [CommRing F] {n s : Nat}
    (M : Fin s → Fin s → ABP F n) (i j : Fin s) : ABP F n :=
  abpMatrixDet s (replaceRowColABP M j i)

private theorem abpMatAdjugateEntry_spec {F : Type} [CommRing F] {n s : Nat}
    (M : Fin s → Fin s → ABP F n) (hM : ∀ a b, (M a b).WellFormed = true)
    (B : Nat) (hB : ∀ a b, (M a b).size ≤ B) (i j : Fin s) :
    (abpMatAdjugateEntry M i j).WellFormed = true ∧
    (abpMatAdjugateEntry M i j).size ≤ 32 * (s + 2) ^ 8 * (max B 4 + 2) ∧
    (abpMatAdjugateEntry M i j).toMvPoly = (Matrix.of fun a b => (M a b).toMvPoly).adjugate i j := by
  obtain ⟨r1, r2, r3⟩ := replaceRowColABP_spec M hM B hB j i
  obtain ⟨d1, d2, d3⟩ := abpMatrixDet_spec s _ r1 (max B 4) r2
  exact ⟨d1, d2, by dsimp only [abpMatAdjugateEntry]; rw [d3, r3, (det_replaceRowCol_eq_adjugate _ j i).2]⟩

private theorem valiantEigenP_entry {R : Type} [CommRing R] (s r : Nat) (_hs : r + 2 ≤ s)
    (A : Matrix (Fin s) (Fin s) R) (i j : Fin s) :
    valiantEigenP s r A i j =
      if h : 1 ≤ i.val ∧ i.val ≤ r ∧ 1 ≤ j.val ∧ j.val ≤ r then
        A.adjugate i ⟨j.val - 1, by omega⟩
      else if i = j then 1 else 0 := by
  unfold valiantEigenP
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  have h1 : (valiantProj (R := R) s r * A.adjugate * valiantShift (R := R) s * valiantProj (R := R) s r) i j =
      (if 1 ≤ i.val ∧ i.val ≤ r then 1 else 0) * (A.adjugate * valiantShift (R := R) s) i j *
      (if 1 ≤ j.val ∧ j.val ≤ r then 1 else 0) := by
    rw [Matrix.mul_assoc (valiantProj (R := R) s r) A.adjugate (valiantShift (R := R) s)]
    simp only [valiantProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [h1]
  simp only [valiantProj, Matrix.diagonal_apply]
  by_cases hj : 1 ≤ j.val ∧ j.val ≤ r
  · have hmul : (A.adjugate * valiantShift (R := R) s) i j = A.adjugate i ⟨j.val - 1, by omega⟩ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp [valiantShift, Nat.sub_add_cancel hj.1, Nat.mod_eq_of_lt (show j.val < s by omega)]
      · intro k _ hne; simp only [valiantShift]
        have hnm : j.val ≠ (k.val + 1) % s := fun heq => by
          by_cases hk : k.val + 1 < s
          · rw [Nat.mod_eq_of_lt hk] at heq; exact hne (Fin.ext (by dsimp; omega))
          · rw [show k.val + 1 = s by omega, Nat.mod_self] at heq; omega
        simp [hnm]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_cases hi : 1 ≤ i.val ∧ i.val ≤ r
    · simp only [hi, hj, and_self, ↓reduceDIte, ↓reduceIte, mul_one, one_mul, hmul]
      by_cases hij : i = j <;> simp [hij]
    · have hni : ¬ (1 ≤ i.val ∧ i.val ≤ r ∧ 1 ≤ j.val ∧ j.val ≤ r) := fun h => hi ⟨h.1, h.2.1⟩
      simp only [hni, ↓reduceDIte]
      simp only [hi, hj, ↓reduceIte, zero_mul, add_zero, sub_zero]
      by_cases hij : i = j
      · subst hij; exact absurd hj hi
      · simp only [hij, ↓reduceIte, sub_self]
  · simp only [hj, and_false, ↓reduceDIte, ↓reduceIte, mul_zero, add_zero]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]

/-- **`Lemma 9` Nonsingular Operator `P, g, M`, Degree Bounds, & `ABP` Compilation (`jan10_lem9_eigen_operator`).** -/
theorem jan10_lem9_eigen_operator {F : Type} [Field F] {n : Nat}
    (r : Nat) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (p : Fin r → MvPolynomial (Fin n) F)
    (hroot : ∀ k : Fin r, ∑ i : Fin (r + 1), (Ψ i).toMvPoly * p k ^ i.val = 0)
    (hCr : (Ψ (Fin.last r)).toMvPoly ≠ 0) (hC0 : (Ψ 0).toMvPoly ≠ 0) (hp_inj : Function.Injective p) :
    let s := stdValiantDim r Ψ
    let A := stdValiantA r Ψ
    let g := valiantEigenG s r A; let M := valiantEigenM s r A
    g ≠ 0 ∧ M.det ≠ 0 ∧ g.totalDegree ≤ s ^ 2 ∧ (∀ i j, (M i j).totalDegree ≤ s ^ 2) ∧
    (∀ k : Fin r, M *ᵥ (valiantProj s r *ᵥ fun j =>
      (replaceRowCol (A - p k • stdValiantB s r) (stdValiantIdx r Ψ 0) j).det) =
      (g * p k) • (valiantProj s r *ᵥ fun j =>
        (replaceRowCol (A - p k • stdValiantB s r) (stdValiantIdx r Ψ 0) j).det)) ∧
    ∃ (g_abp : ABP F n) (M_abp : Fin s → Fin s → ABP F n),
      g_abp.WellFormed = true ∧ (∀ i j, (M_abp i j).WellFormed = true) ∧
      g_abp.size ≤ 32 * (s + 2) ^ 8 * (32 * (s + 2) ^ 8 * (n + 6) + 2) ∧
      (∀ i j, (M_abp i j).size ≤ 4 + 32 * (s + 2) ^ 8 * (n + 6) +
        32 * (s + 2) ^ 8 * (32 * (s + 2) ^ 8 * (n + 6) + 6)) ∧
      g_abp.toMvPoly = g ∧ (∀ i j, (M_abp i j).toMvPoly = M i j) := by
  intro s A g M
  let P := valiantEigenP s r A
  have hs : r + 2 ≤ s := (jan10_prop1_valiant_pencil r Ψ).1
  have hAdeg := (jan10_prop1_valiant_pencil r Ψ).2.2
  have hAdet : A.det = (Ψ 0).toMvPoly := by
    have h0 := jan10_valiant_det_pencil r Ψ hΨ (RingHom.id _) 0
    have hmap : A.map (RingHom.id _) = A := by apply Matrix.ext; intro i j; rfl
    rw [hmap, zero_smul, sub_zero] at h0; rw [h0, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow (Fin.val_ne_of_ne hi)]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hAdet_ne : A.det ≠ 0 := hAdet ▸ hC0
  have heig : ∀ k : Fin r,
      let w := valiantProj s r *ᵥ fun j =>
        (replaceRowCol (A - p k • stdValiantB s r) (stdValiantIdx r Ψ 0) j).det
      p k • (P *ᵥ w) = - A.det • w ∧ M *ᵥ w = (g * p k) • w := fun k => by
    have hnull := (jan10_lem5_valiant_eigenvector r Ψ hΨ (p k) (hroot k)).1
    have hlaw := jan10_adjugate_eigen_law s r hs A (p k) _ hnull
    exact ⟨hlaw.1, hlaw.2.1⟩
  let V' := valiantBasisV' r Ψ p
  have hV'_ne : V'.det ≠ 0 := (valiantBasisV'_det_sq r Ψ hΨ p hroot).2 hCr hp_inj
  let Dp : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F) :=
    Matrix.diagonal fun t => if h : 1 ≤ t.val ∧ t.val ≤ r then p ⟨t.val - 1, by omega⟩ else 1
  let DA : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F) :=
    Matrix.diagonal fun t => if 1 ≤ t.val ∧ t.val ≤ r then - A.det else 1
  have hPV : P * V' * Dp = V' * DA := by
    apply Matrix.ext; intro i t
    dsimp only [Dp, DA]
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.mul_apply]
    by_cases ht : 1 ≤ t.val ∧ t.val ≤ r
    · simp only [ht, and_self, ↓reduceDIte, ↓reduceIte]
      have hcol : (fun j => V' j t) = valiantProj s r *ᵥ fun j =>
          (replaceRowCol (A - p ⟨t.val - 1, by omega⟩ • stdValiantB s r) (stdValiantIdx r Ψ 0) j).det := by
        funext j; dsimp only [V', valiantBasisV']
        split_ifs with h1
        · rfl
        · exact absurd ht h1
      have h1 : (p ⟨t.val - 1, by omega⟩ • (P *ᵥ fun j => V' j t)) i =
          ((- A.det) • (fun j => V' j t)) i := by
        rw [hcol]; exact congrFun (heig ⟨t.val - 1, by omega⟩).1 i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h1
      rw [mul_comm, h1]; ring
    · simp only [ht, ↓reduceDIte, ↓reduceIte, mul_one]
      have hcol : (fun j => V' j t) = Pi.single t 1 := by
        funext j; dsimp only [V', valiantBasisV']
        simp only [ht, ↓reduceDIte, Pi.single_apply, eq_comm]
      have hlaw := (jan10_adjugate_eigen_law s r hs A 0 (fun _ => 0)
        (by change _ *ᵥ 0 = 0; exact Matrix.mulVec_zero _)).2.2 t (by omega)
      have h1 := congrFun hlaw i
      rw [← hcol] at h1
      simp only [Matrix.mulVec, dotProduct] at h1; exact h1
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hdet := congrArg Matrix.det hPV
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at hdet
    change g * V'.det * Dp.det = V'.det * DA.det at hdet
    rw [hg0, zero_mul, zero_mul] at hdet
    have hDA_ne : DA.det ≠ 0 := by
      rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
      split_ifs; exact neg_ne_zero.mpr hAdet_ne; exact one_ne_zero
    exact mul_ne_zero hV'_ne hDA_ne hdet.symm
  have hMdet_ne : M.det ≠ 0 := by
    have hMP : M * P = (- A.det * g) • (1 : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F)) := by
      dsimp only [M, valiantEigenM, g, valiantEigenG]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    have hd := congrArg Matrix.det hMP
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
    intro hM0; rw [hM0, zero_mul] at hd
    exact pow_ne_zero s (mul_ne_zero (neg_ne_zero.mpr hAdet_ne) hg_ne) hd.symm
  have hPdeg : ∀ i j : Fin s, (P i j).totalDegree ≤ s - 1 := fun i j => by
    dsimp only [P]; rw [valiantEigenP_entry s r hs A i j]; split_ifs
    · rw [Matrix.adjugate_apply]
      have h := cofactor_totalDegree_le A 1 hAdeg i ⟨j.val - 1, by omega⟩
      rw [Nat.mul_one] at h; exact h
    · simp
    · simp
  have hg_deg : g.totalDegree ≤ s ^ 2 := by
    have h1 := det_totalDegree_le_sum_rows P (fun _ => s - 1) hPdeg
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    refine le_trans h1 ?_
    rw [sq]; exact Nat.mul_le_mul_left s (Nat.sub_le s 1)
  have hM_deg : ∀ i j : Fin s, (M i j).totalDegree ≤ s ^ 2 := fun i j => by
    dsimp only [M, valiantEigenM]; rw [Matrix.smul_apply, smul_eq_mul]
    have hAd : (- A.det).totalDegree ≤ s := by
      have h1 : A.det.totalDegree ≤ s := by
        have h := det_totalDegree_le_sum_rows A (fun _ => 1) hAdeg
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
        exact h
      rw [show - A.det = MvPolynomial.C (-1 : F) * A.det by simp]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add]; exact h1)
    have hPadj : (P.adjugate i j).totalDegree ≤ (s - 1) * (s - 1) := by
      rw [Matrix.adjugate_apply]; exact cofactor_totalDegree_le P (s - 1) hPdeg i j
    have hmul := MvPolynomial.totalDegree_mul (- A.det) (P.adjugate i j)
    have hsq : s + (s - 1) * (s - 1) ≤ s ^ 2 := by
      have hs1 : 1 ≤ s := by omega
      clear * - hs1; zify [hs1]; nlinarith
    change (- A.det * P.adjugate i j).totalDegree ≤ s ^ 2
    omega
  -- ABP compilation of `A`, `adj A`, `P`, `g`, `M` via `abpOfDegLeOne` and `abpMatAdjugateEntry`
  let A_abp : Fin s → Fin s → ABP F n := fun i j => abpOfDegLeOne (A i j)
  have hAwf : ∀ i j, (A_abp i j).WellFormed = true := fun i j => (abpOfDegLeOne_spec (A i j) (hAdeg i j)).1
  have hAsz : ∀ i j, (A_abp i j).size ≤ n + 4 := fun i j => le_of_eq (abpOfDegLeOne_spec (A i j) (hAdeg i j)).2.1
  have hAp : (Matrix.of fun i j => (A_abp i j).toMvPoly) = A := by
    apply Matrix.ext; intro i j; exact (abpOfDegLeOne_spec (A i j) (hAdeg i j)).2.2
  let Adet_abp : ABP F n := abpMatrixDet s A_abp
  obtain ⟨hAd1, hAd2, hAd3⟩ := abpMatrixDet_spec s A_abp hAwf (n + 4) hAsz
  let P_abp : Fin s → Fin s → ABP F n := fun i j =>
    if h : 1 ≤ i.val ∧ i.val ≤ r ∧ 1 ≤ j.val ∧ j.val ≤ r then
      abpMatAdjugateEntry A_abp i ⟨j.val - 1, by omega⟩
    else if i = j then abpConst n 1 else abpConst n 0
  let B_P := 32 * (s + 2) ^ 8 * (n + 6)
  have hPwf : ∀ i j, (P_abp i j).WellFormed = true := fun i j => by
    dsimp [P_abp]; split_ifs
    · exact (abpMatAdjugateEntry_spec A_abp hAwf (n + 4) hAsz i ⟨j.val - 1, by omega⟩).1
    · exact (abpConst_spec n 1).1
    · exact (abpConst_spec n 0).1
  have hPsz : ∀ i j, (P_abp i j).size ≤ B_P := fun i j => by
    dsimp [P_abp]; split_ifs
    · have h1 := (abpMatAdjugateEntry_spec A_abp hAwf (n + 4) hAsz i ⟨j.val - 1, by omega⟩).2.1
      have hm : max (n + 4) 4 + 2 = n + 6 := by omega
      rw [hm] at h1; exact h1
    · rw [(abpConst_spec n (1 : F)).2.1]; dsimp [B_P]
      have h1 : 1 ≤ (s + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
      have h2 : 4 ≤ 32 * (s + 2) ^ 8 := by omega
      exact le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
    · rw [(abpConst_spec n (0 : F)).2.1]; dsimp [B_P]
      have h1 : 1 ≤ (s + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
      have h2 : 4 ≤ 32 * (s + 2) ^ 8 := by omega
      exact le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
  have hPp : (Matrix.of fun i j => (P_abp i j).toMvPoly) = P := by
    apply Matrix.ext; intro i j; dsimp only [Matrix.of_apply, P]
    rw [valiantEigenP_entry s r hs A i j]; dsimp only [P_abp]; split_ifs
    · rw [(abpMatAdjugateEntry_spec A_abp hAwf (n + 4) hAsz i ⟨j.val - 1, by omega⟩).2.2, hAp]
    · exact (abpConst_spec n (1 : F)).2.2
    · rw [(abpConst_spec n (0 : F)).2.2]; simp
  let g_abp := abpMatrixDet s P_abp
  obtain ⟨hg1, hg2, hg3⟩ := abpMatrixDet_spec s P_abp hPwf B_P hPsz
  let M_abp : Fin s → Fin s → ABP F n := fun i j =>
    abpMul (abpScale (-1 : F) Adet_abp) (abpMatAdjugateEntry P_abp i j)
  refine ⟨hg_ne, hMdet_ne, hg_deg, hM_deg, fun k => (heig k).2, g_abp, M_abp, hg1, fun i j => ?_, hg2,
    fun i j => ?_, by rw [hg3, hPp]; rfl, fun i j => ?_⟩
  · exact (abpMul_spec _ _ (abpScale_spec (-1 : F) Adet_abp hAd1).1
      (abpMatAdjugateEntry_spec P_abp hPwf B_P hPsz i j).1).1
  · obtain ⟨s1, s2, _⟩ := abpScale_spec (-1 : F) Adet_abp hAd1
    obtain ⟨d1, d2, _⟩ := abpMatAdjugateEntry_spec P_abp hPwf B_P hPsz i j
    obtain ⟨_, m2, _⟩ := abpMul_spec _ _ s1 d1
    have hAd2' : Adet_abp.size ≤ 32 * (s + 2) ^ 8 * (n + 6) := by
      simpa only [show n + 4 + 2 = n + 6 by omega] using hAd2
    have hmb : max B_P 4 + 2 ≤ B_P + 6 := by omega
    have h1 : (abpMatAdjugateEntry P_abp i j).size ≤
        32 * (s + 2) ^ 8 * (32 * (s + 2) ^ 8 * (n + 6) + 6) :=
      le_trans d2 (Nat.mul_le_mul_left (32 * (s + 2) ^ 8) hmb)
    dsimp [M_abp]; rw [m2, s2]; omega
  · obtain ⟨s1, _, s3⟩ := abpScale_spec (-1 : F) Adet_abp hAd1
    obtain ⟨d1, _, d3⟩ := abpMatAdjugateEntry_spec P_abp hPwf B_P hPsz i j
    obtain ⟨_, _, m3⟩ := abpMul_spec _ _ s1 d1
    dsimp [M_abp, M, valiantEigenM]; rw [m3, s3, hAd3, hAp, d3, hPp]; dsimp only [P]; simp

/-- **`Lemma 10` Denominator-Cleared Starting Vector (`jan10_lem10_starting_vector`):**
There exists `k : Fin r` such that `det(V')² • (M *ᵥ e_{k+1}) = ∑ i : Fin r, a i • w i` with
`a 0 ≠ 0` and `(a i).totalDegree ≤ (2 * d' + 1) * s²` (`d' = max 1 d`). -/
theorem jan10_lem10_starting_vector {F : Type} [Field F] {n : Nat}
    (r : Nat) (hr : 1 ≤ r) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (p : Fin r → MvPolynomial (Fin n) F)
    (hroot : ∀ k : Fin r, ∑ i : Fin (r + 1), (Ψ i).toMvPoly * p k ^ i.val = 0)
    (hCr : (Ψ (Fin.last r)).toMvPoly ≠ 0) (hC0 : (Ψ 0).toMvPoly ≠ 0) (hp_inj : Function.Injective p)
    (d : Nat) (hd : ∀ k : Fin r, (p k).totalDegree ≤ d) :
    let s := stdValiantDim r Ψ
    let A := stdValiantA r Ψ; let M := valiantEigenM s r A; let V' := valiantBasisV' r Ψ p
    let w : Fin r → Fin s → MvPolynomial (Fin n) F := fun i =>
      valiantProj s r *ᵥ fun j => (replaceRowCol (A - p i • stdValiantB s r) (stdValiantIdx r Ψ 0) j).det
    ∃ (k : Fin r) (a : Fin r → MvPolynomial (Fin n) F),
      a ⟨0, hr⟩ ≠ 0 ∧
      (∀ i : Fin r, (a i).totalDegree ≤ (2 * max 1 d + 1) * s ^ 2) ∧
      V'.det ^ 2 • (M *ᵥ Pi.single ⟨k.val + 1, by have := (jan10_prop1_valiant_pencil r Ψ).1; omega⟩ 1) =
        ∑ i : Fin r, a i • w i := by
  intro s A M V' w
  have hs : r + 2 ≤ s := (jan10_prop1_valiant_pencil r Ψ).1
  let P := valiantEigenP s r A; let g := valiantEigenG s r A
  obtain ⟨hg_ne, hMdet_ne, _, hMdeg, _, _, _, _, _, _, _, _, _⟩ :=
    jan10_lem9_eigen_operator r Ψ hΨ p hroot hCr hC0 hp_inj
  have hV'_ne : V'.det ≠ 0 := (valiantBasisV'_det_sq r Ψ hΨ p hroot).2 hCr hp_inj
  -- For `c ∉ {1..r}` and `t ∈ {1..r}`, `M c t = 0` and `(V'.adjugate * M) ⟨1, _⟩ c = 0`
  have hP_row_out : ∀ c : Fin s, ¬ (1 ≤ c.val ∧ c.val ≤ r) → ∀ j : Fin s, P c j = if c = j then 1 else 0 :=
    fun c hc j => by
      dsimp only [P]; rw [valiantEigenP_entry s r hs A c j]
      have hnc : ¬ (1 ≤ c.val ∧ c.val ≤ r ∧ 1 ≤ j.val ∧ j.val ≤ r) := fun h => hc ⟨h.1, h.2.1⟩
      simp only [hnc, ↓reduceDIte]
  have hM_out_in : ∀ c t : Fin s, ¬ (1 ≤ c.val ∧ c.val ≤ r) → (1 ≤ t.val ∧ t.val ≤ r) → M c t = 0 := by
    intro c t hc ht
    have hPM : (P * M) c t = 0 := by
      have h1 : P * M = (- A.det * g) • (1 : Matrix (Fin s) (Fin s) (MvPolynomial (Fin n) F)) := by
        dsimp only [M, valiantEigenM, g, valiantEigenG]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
      have hct : c ≠ t := fun h => hc (h ▸ ht)
      rw [h1, Matrix.smul_apply, Matrix.one_apply]; simp only [hct, ↓reduceIte, smul_zero]
    rw [Matrix.mul_apply, Finset.sum_eq_single c] at hPM
    · rw [hP_row_out c hc c] at hPM; simp only [↓reduceIte, one_mul] at hPM; exact hPM
    · intro j _ hjc; rw [hP_row_out c hc j]
      simp only [show (c = j) ↔ False from iff_false_intro (Ne.symm hjc), ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c) h
  have hV_out_col : ∀ t : Fin s, ¬ (1 ≤ t.val ∧ t.val ≤ r) → V' *ᵥ Pi.single t 1 = Pi.single t 1 := fun t ht => by
    funext i; rw [Matrix.mulVec_single]
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply]
    dsimp only [V', valiantBasisV']
    simp only [ht, ↓reduceDIte, Pi.single_apply, eq_comm]
  have hP_out_col : ∀ t : Fin s, ¬ (1 ≤ t.val ∧ t.val ≤ r) → P *ᵥ Pi.single t 1 = Pi.single t 1 := fun t ht =>
    (jan10_adjugate_eigen_law s r hs A 0 (fun _ => 0)
      (by change _ *ᵥ 0 = 0; exact Matrix.mulVec_zero _)).2.2 t (by omega)
  have hAM_out : ∀ t : Fin s, ¬ (1 ≤ t.val ∧ t.val ≤ r) →
      (V'.adjugate * M) ⟨1, by omega⟩ t = 0 := fun t ht => by
    have hMt : M *ᵥ Pi.single t 1 = (- A.det * g) • Pi.single t 1 := by
      have h := congrArg (M *ᵥ ·) (hP_out_col t ht)
      rw [Matrix.mulVec_mulVec, show M * P = (- A.det * g) • 1 by
        dsimp only [M, valiantEigenM, g, valiantEigenG]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul],
        Matrix.smul_mulVec, Matrix.one_mulVec] at h; exact h.symm
    have hVt : V'.adjugate *ᵥ Pi.single t 1 = V'.det • Pi.single t 1 := by
      have h := congrArg (V'.adjugate *ᵥ ·) (hV_out_col t ht)
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h; exact h.symm
    have hcol : ((V'.adjugate * M) *ᵥ Pi.single t 1) ⟨1, by omega⟩ = (V'.adjugate * M) ⟨1, by omega⟩ t := by
      simp [Matrix.mulVec_single]
    rw [← hcol, ← Matrix.mulVec_mulVec, hMt, Matrix.mulVec_smul, hVt, Pi.smul_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (show (⟨1, by omega⟩ : Fin s) ≠ t from fun h => ht (by rw [← h]; dsimp; omega))]
    simp
  -- Row `⟨1, _⟩` of `V'.adjugate * M` is nonzero since `det(V'.adjugate * M) ≠ 0`
  have hrow_ne : ∃ t : Fin s, (V'.adjugate * M) ⟨1, by omega⟩ t ≠ 0 := by
    by_contra hall; push Not at hall
    have hdet0 : (V'.adjugate * M).det = 0 := Matrix.det_eq_zero_of_row_eq_zero ⟨1, by omega⟩ hall
    have hprod : V' * (V'.adjugate * M) = V'.det • M := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    have hd := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_smul, Fintype.card_fin] at hd
    exact mul_ne_zero (pow_ne_zero s hV'_ne) hMdet_ne hd.symm
  rcases hrow_ne with ⟨t₀, ht₀⟩
  have ht₀_in : 1 ≤ t₀.val ∧ t₀.val ≤ r := by
    by_contra hout; exact ht₀ (hAM_out t₀ hout)
  let k : Fin r := ⟨t₀.val - 1, by omega⟩
  have hk_eq : (⟨k.val + 1, by omega⟩ : Fin s) = t₀ := by ext; simp [k]; omega
  let aVec : Fin s → MvPolynomial (Fin n) F := V'.det • ((V'.adjugate * M) *ᵥ Pi.single t₀ 1)
  let a : Fin r → MvPolynomial (Fin n) F := fun i => aVec ⟨i.val + 1, by omega⟩
  -- Degree bound on `aVec`
  have hVdeg : ∀ i j : Fin s, (V' i j).totalDegree ≤ s * max 1 d := fun i j => by
    dsimp only [V', valiantBasisV']; split_ifs
    · simp only [valiantProj, Matrix.mulVec_diagonal]; split_ifs
      · rw [one_mul]
        exact le_trans ((jan10_lem5_valiant_eigenvector r Ψ hΨ (p ⟨j.val - 1, by omega⟩)
          (hroot ⟨j.val - 1, by omega⟩)).2.1 (stdValiantIdx r Ψ 0) i)
          (Nat.mul_le_mul_left s (max_le_max_left 1 (hd _)))
      · simp
    · simp
    · simp
  have hVdet_deg : V'.det.totalDegree ≤ max 1 d * s ^ 2 := by
    have h1 := det_totalDegree_le_sum_rows V' (fun _ => s * max 1 d) hVdeg
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [show s * (s * max 1 d) = max 1 d * s ^ 2 by ring] at h1; exact h1
  have hVadj_deg : ∀ i j : Fin s, (V'.adjugate i j).totalDegree ≤ max 1 d * s ^ 2 := fun i j => by
    rw [Matrix.adjugate_apply]
    have h1 := cofactor_totalDegree_le V' (s * max 1 d) hVdeg i j
    have h2 : (s - 1) * (s * max 1 d) ≤ s * (s * max 1 d) := Nat.mul_le_mul_right _ (Nat.sub_le s 1)
    rw [show s * (s * max 1 d) = max 1 d * s ^ 2 by ring] at h2
    exact le_trans h1 h2
  have ha_deg : ∀ i : Fin r, (a i).totalDegree ≤ (2 * max 1 d + 1) * s ^ 2 := fun i => by
    let i1 : Fin s := ⟨i.val + 1, by omega⟩
    dsimp only [a, aVec]; rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single]
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply]
    change (V'.det * (V'.adjugate * M) i1 t₀).totalDegree ≤ (2 * max 1 d + 1) * s ^ 2
    rw [Matrix.mul_apply]
    have hsum : (∑ j : Fin s, V'.adjugate i1 j * M j t₀).totalDegree ≤ (max 1 d + 1) * s ^ 2 := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have h1 := hVadj_deg i1 j
      have h2 : (M j t₀).totalDegree ≤ s ^ 2 := hMdeg j t₀
      have heq : max 1 d * s ^ 2 + s ^ 2 = (max 1 d + 1) * s ^ 2 := by ring
      omega
    have heq2 : max 1 d * s ^ 2 + (max 1 d + 1) * s ^ 2 = (2 * max 1 d + 1) * s ^ 2 := by ring
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (le_trans (Nat.add_le_add hVdet_deg hsum) (le_of_eq heq2))
  -- Show `aVec c = 0` for `c ∉ {1..r}` and `V' *ᵥ aVec = V'.det^2 • (M *ᵥ e_{t₀})`
  have hVa : V' *ᵥ aVec = V'.det ^ 2 • (M *ᵥ Pi.single t₀ 1) := by
    dsimp only [aVec]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, smul_smul, sq]
  have ha_out : ∀ c : Fin s, ¬ (1 ≤ c.val ∧ c.val ≤ r) → aVec c = 0 := fun c hc => by
    have hrowV : ∀ j : Fin s, V' c j = if c = j then 1 else 0 := fun j => by
      dsimp only [V', valiantBasisV']
      by_cases hj : 1 ≤ j.val ∧ j.val ≤ r
      · have hcj : c ≠ j := fun h => hc (h ▸ hj)
        simp only [hj, and_self, ↓reduceDIte, hcj, ↓reduceIte, valiantProj, Matrix.mulVec_diagonal, hc, zero_mul]
      · simp only [hj, ↓reduceDIte]
    have h1 := congrFun hVa c
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c] at h1
    · rw [hrowV c] at h1
      simp only [↓reduceIte, one_mul, Pi.smul_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
        Matrix.col_apply, hM_out_in c t₀ hc ht₀_in, smul_zero] at h1; exact h1
    · intro j _ hjc; rw [hrowV j]
      simp only [show (c = j) ↔ False from iff_false_intro (Ne.symm hjc), ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ c) h
  refine ⟨k, a, ?_, ha_deg, ?_⟩
  · dsimp only [a, aVec]; rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single]
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply]
    exact mul_ne_zero hV'_ne ht₀
  · rw [hk_eq, ← hVa]; funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun i : Fin r => (⟨i.val + 1, by omega⟩ : Fin s)))]
    · rw [Finset.sum_image (fun x _ y _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcol : V' j ⟨i.val + 1, by omega⟩ = w i j := by
        dsimp only [V', valiantBasisV', w, s, A]
        have hi1 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r := by omega
        simp only [hi1, and_self, ↓reduceDIte]
        rfl
      rw [hcol, mul_comm]
    · intro c _ hnot
      have hc : ¬ (1 ≤ c.val ∧ c.val ≤ r) := fun h => hnot (Finset.mem_image.mpr
        ⟨⟨c.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      rw [ha_out c hc, mul_zero]

/-- Minimum nonzero homogeneous degree `minDeg p` of a multivariate polynomial (`0` for `p = 0`). -/
noncomputable def minDeg {F : Type} [CommRing F] {n : Nat} (p : MvPolynomial (Fin n) F) : Nat := by
  classical
  exact if h : ∃ d, homogComp d p ≠ 0 then Nat.find h else 0

/-- For `p ≠ 0`, `homogComp (minDeg p) p ≠ 0` and all lower homogeneous components vanish. -/
theorem minDeg_spec {F : Type} [CommRing F] {n : Nat} {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    homogComp (minDeg p) p ≠ 0 ∧ ∀ d < minDeg p, homogComp d p = 0 := by
  have hex : ∃ d, homogComp d p ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum := sum_homogComp_range_eq (d := p.totalDegree) (le_refl _)
    rw [Finset.sum_eq_zero fun k _ => hall k] at hsum; exact hp hsum.symm
  classical
  have h1 : homogComp (Nat.find hex) p ≠ 0 := Nat.find_spec hex
  have h2 : ∀ d < Nat.find hex, homogComp d p = 0 := fun d hd => by
    by_contra hne; exact Nat.find_min hex hd hne
  simpa [minDeg, hex] using And.intro h1 h2

/-- In an integral domain, `minDeg (p * q) = minDeg p + minDeg q` for `p, q ≠ 0`. -/
theorem minDeg_mul {F : Type} [Field F] {n : Nat} {p q : MvPolynomial (Fin n) F} (hp : p ≠ 0) (hq : q ≠ 0) :
    minDeg (p * q) = minDeg p + minDeg q := by
  obtain ⟨hp1, hp0⟩ := minDeg_spec hp; obtain ⟨hq1, hq0⟩ := minDeg_spec hq
  have hlt : ∀ k < minDeg p + minDeg q, homogComp k (p * q) = 0 := fun k hk => by
    rw [homogComp_mul]; refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    by_cases h1 : i < minDeg p
    · rw [hp0 i h1, zero_mul]
    · rw [hq0 (k - i) (by omega), mul_zero]
  have heq : homogComp (minDeg p + minDeg q) (p * q) = homogComp (minDeg p) p * homogComp (minDeg q) q := by
    rw [homogComp_mul, Finset.sum_eq_single (minDeg p)]
    · rw [Nat.add_sub_cancel_left]
    · intro i hi hne
      have hi' : i < minDeg p + minDeg q + 1 := Finset.mem_range.mp hi
      by_cases h1 : i < minDeg p
      · rw [hp0 i h1, zero_mul]
      · rw [hq0 (minDeg p + minDeg q - i) (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hne : homogComp (minDeg p + minDeg q) (p * q) ≠ 0 := by rw [heq]; exact mul_ne_zero hp1 hq1
  obtain ⟨hpq1, hpq0⟩ := minDeg_spec (mul_ne_zero hp hq)
  by_contra hneq; rcases lt_trichotomy (minDeg (p * q)) (minDeg p + minDeg q) with h | h | h
  · exact hpq1 (hlt _ h)
  · exact hneq h
  · exact hne (hpq0 _ h)

/-- In an integral domain, `minDeg (p ^ e) = e * minDeg p` for `p ≠ 0`. -/
theorem minDeg_pow {F : Type} [Field F] {n : Nat} {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    ∀ e : Nat, minDeg (p ^ e) = e * minDeg p
  | 0 => by
      have h0 : homogComp 0 (1 : MvPolynomial (Fin n) F) ≠ 0 := by rw [homogComp_one]; simp
      obtain ⟨_, hmin⟩ := minDeg_spec (one_ne_zero (α := MvPolynomial (Fin n) F))
      by_contra hne; exact h0 (hmin 0 (by simpa [Nat.pos_iff_ne_zero] using hne))
  | e + 1 => by rw [pow_succ, minDeg_mul (pow_ne_zero e hp) hp, minDeg_pow hp e, Nat.succ_mul]

/-- Upper-tail slice `f - ∑_{j < m} homogComp j f` annihilates polynomials of `totalDegree < m`. -/
theorem upperTail_eq_zero_of_totalDegree_lt {F : Type} [CommRing F] {n : Nat} {m : Nat}
    {f : MvPolynomial (Fin n) F} (h : f.totalDegree < m) :
    f - ∑ j ∈ Finset.range m, homogComp j f = 0 := by
  have hm : m = (m - 1) + 1 := by omega
  rw [hm, sum_homogComp_range_eq (by omega), sub_self]

/-- Upper-tail slice preserves `f` when every component `< m` vanishes. -/
theorem upperTail_eq_self_of_lt_zero {F : Type} [CommRing F] {n : Nat} {m : Nat}
    {f : MvPolynomial (Fin n) F} (h : ∀ j < m, homogComp j f = 0) :
    f - ∑ j ∈ Finset.range m, homogComp j f = f := by
  rw [Finset.sum_eq_zero fun j hj => h j (Finset.mem_range.mp hj), sub_zero]

private theorem lem6_coarse_stage1
    (s r d' BΨ BE n gsz ΨlastSz S2 D2 BB : Nat)
    (hr : 1 ≤ r) (hs : r + 2 ≤ s) (hd' : 1 ≤ d') (hΨlast : ΨlastSz ≤ BΨ)
    (hS2 : S2 = s + 2) (hD2 : D2 = d' + 2) (hBB : BB = BΨ + BE + n + 2)
    (hgsz : gsz ≤ 32 * S2 ^ 8 * (32 * S2 ^ 8 * (n + 6) + 2)) :
    let B := (2 * d' + 1) * s ^ 2 + s * d'
    let e := B + 1
    let Du'' := B + e * d'
    let Bm := 4 + 32 * S2 ^ 8 * (n + 6) + 32 * S2 ^ 8 * (32 * S2 ^ 8 * (n + 6) + 6)
    let Bu := 4 + 2 * r * ΨlastSz +
      32 * (r + 2) ^ 8 * (30 * (2 * r + 2) ^ 4 * (r * BE + (2 * r) ^ 2 + 20) + 2) + Bm
    let ge_sz := 4 + e * gsz
    let u'_sz := 2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s)
    e ≤ 5 * (D2 * S2 ^ 2) ∧ Du'' + 2 ≤ 10 * (D2 ^ 2 * S2 ^ 2) ∧
    Bm ≤ 10000 * (S2 ^ 16 * BB) ∧ gsz ≤ 10000 * (S2 ^ 16 * BB) ∧
    ge_sz + 10 ≤ 55000 * (D2 * S2 ^ 18 * BB) ∧ u'_sz ≤ 200000 * (D2 * S2 ^ 20 * BB) := by
  intro B e Du'' Bm Bu ge_sz u'_sz
  have hS5 : 5 ≤ S2 := by omega
  have hD2' : 3 ≤ D2 := by omega
  have hBB' : 2 ≤ BB := by omega
  have h1S : ∀ k : Nat, 1 ≤ S2 ^ k := fun k => Nat.one_le_pow k S2 (by omega)
  have hB_le : B ≤ 4 * (D2 * S2 ^ 2) := by
    have h1 : (2 * d' + 1) * s ^ 2 ≤ 3 * (D2 * S2 ^ 2) := by
      have hm := Nat.mul_le_mul (show 2 * d' + 1 ≤ 3 * D2 by omega) (Nat.pow_le_pow_left (show s ≤ S2 by omega) 2)
      rw [mul_assoc] at hm; exact hm
    have h2 : s * d' ≤ D2 * S2 ^ 2 := by
      have hs2 : s ≤ S2 ^ 2 := le_trans (show s ≤ S2 by omega) (Nat.le_self_pow (by omega) S2)
      have hm := Nat.mul_le_mul (show d' ≤ D2 by omega) hs2
      rw [mul_comm] at hm; exact hm
    dsimp only [B]; omega
  have he_le : e ≤ 5 * (D2 * S2 ^ 2) := by
    have : 1 ≤ D2 * S2 ^ 2 := Nat.mul_pos (by omega) (h1S 2); dsimp only [e]; omega
  have hDu_le : Du'' + 2 ≤ 10 * (D2 ^ 2 * S2 ^ 2) := by
    have h1 : e * d' ≤ 5 * (D2 ^ 2 * S2 ^ 2) := by
      have hm := Nat.mul_le_mul he_le (show d' ≤ D2 by omega)
      rw [show 5 * (D2 * S2 ^ 2) * D2 = 5 * (D2 ^ 2 * S2 ^ 2) by ring] at hm; exact hm
    have h2 : B ≤ 4 * (D2 ^ 2 * S2 ^ 2) := le_trans hB_le
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) D2)))
    have h3 : 2 ≤ D2 ^ 2 * S2 ^ 2 := le_trans (by omega : 2 ≤ 3 * 1)
      (Nat.mul_le_mul (le_trans hD2' (Nat.le_self_pow (by omega) D2)) (h1S 2))
    dsimp only [Du'']; omega
  have hBm_le : Bm ≤ 10000 * (S2 ^ 16 * BB) := by
    have h1 : 32 * S2 ^ 8 * (n + 6) ≤ 288 * (S2 ^ 8 * BB) := by
      have hm := Nat.mul_le_mul_left (32 * S2 ^ 8) (show n + 6 ≤ 9 * BB by omega)
      rw [show 32 * S2 ^ 8 * (9 * BB) = 288 * (S2 ^ 8 * BB) by ring] at hm; exact hm
    have h2 : 32 * S2 ^ 8 * (n + 6) + 6 ≤ 294 * (S2 ^ 8 * BB) := by
      have : 1 ≤ S2 ^ 8 * BB := Nat.mul_pos (h1S 8) (by omega); omega
    have h3 : 32 * S2 ^ 8 * (32 * S2 ^ 8 * (n + 6) + 6) ≤ 9408 * (S2 ^ 16 * BB) := by
      have hm := Nat.mul_le_mul_left (32 * S2 ^ 8) h2
      rw [show 32 * S2 ^ 8 * (294 * (S2 ^ 8 * BB)) = 9408 * (S2 ^ 16 * BB) by ring] at hm; exact hm
    have h4 : 288 * (S2 ^ 8 * BB) ≤ 288 * (S2 ^ 16 * BB) :=
      Nat.mul_le_mul_left 288 (Nat.mul_le_mul_right BB (Nat.pow_le_pow_right (by omega) (by omega)))
    have h5 : 1 ≤ S2 ^ 16 * BB := Nat.mul_pos (h1S 16) (by omega)
    dsimp only [Bm]; omega
  have hg_le : gsz ≤ 10000 * (S2 ^ 16 * BB) := by
    have h1 : 32 * S2 ^ 8 * (n + 6) + 2 ≤ 290 * (S2 ^ 8 * BB) := by
      have hm := Nat.mul_le_mul_left (32 * S2 ^ 8) (show n + 6 ≤ 9 * BB by omega)
      rw [show 32 * S2 ^ 8 * (9 * BB) = 288 * (S2 ^ 8 * BB) by ring] at hm
      have : 1 ≤ S2 ^ 8 * BB := Nat.mul_pos (h1S 8) (by omega); omega
    have h2 : 32 * S2 ^ 8 * (32 * S2 ^ 8 * (n + 6) + 2) ≤ 9280 * (S2 ^ 16 * BB) := by
      have hm := Nat.mul_le_mul_left (32 * S2 ^ 8) h1
      rw [show 32 * S2 ^ 8 * (290 * (S2 ^ 8 * BB)) = 9280 * (S2 ^ 16 * BB) by ring] at hm; exact hm
    omega
  have hBu_le2 : Bu ≤ 50000 * (S2 ^ 16 * BB) := by
    have hp8 : (r + 2) ^ 8 ≤ S2 ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have hp4 : (2 * r + 2) ^ 4 ≤ 16 * S2 ^ 4 :=
      le_trans (Nat.pow_le_pow_left (show 2 * r + 2 ≤ 2 * S2 by omega) 4) (le_of_eq (by ring))
    have hinner : r * BE + (2 * r) ^ 2 + 20 ≤ 5 * (S2 ^ 2 * BB) := by
      have h1 : r * BE ≤ S2 ^ 2 * BB :=
        Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) S2)) (by omega)
      have h2 : (2 * r) ^ 2 ≤ 2 * (S2 ^ 2 * BB) := by
        have ha : (2 * r) ^ 2 ≤ 4 * S2 ^ 2 :=
          le_trans (Nat.pow_le_pow_left (show 2 * r ≤ 2 * S2 by omega) 2) (le_of_eq (by ring))
        have hb := Nat.mul_le_mul_left (2 * S2 ^ 2) hBB'
        rw [show 2 * S2 ^ 2 * 2 = 4 * S2 ^ 2 by ring, show 2 * S2 ^ 2 * BB = 2 * (S2 ^ 2 * BB) by ring] at hb
        exact le_trans ha hb
      have h20 : 20 ≤ 2 * (S2 ^ 2 * BB) := by
        have h25 : 25 ≤ S2 ^ 2 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_left hS5 2)
        have := Nat.mul_le_mul h25 hBB'; omega
      omega
    have hprod : 32 * (r + 2) ^ 8 * (30 * (2 * r + 2) ^ 4 * (r * BE + (2 * r) ^ 2 + 20) + 2) ≤
        35000 * (S2 ^ 16 * BB) := by
      have hmid : 30 * (2 * r + 2) ^ 4 * (r * BE + (2 * r) ^ 2 + 20) + 2 ≤ 2500 * (S2 ^ 6 * BB) := by
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 30 hp4) hinner
        rw [show 30 * (16 * S2 ^ 4) * (5 * (S2 ^ 2 * BB)) = 2400 * (S2 ^ 6 * BB) by ring] at h1
        have : 1 ≤ S2 ^ 6 * BB := Nat.mul_pos (h1S 6) (by omega); omega
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hp8) hmid
      rw [show 32 * S2 ^ 8 * (2500 * (S2 ^ 6 * BB)) = 80000 * (S2 ^ 14 * BB) by ring] at h4
      have hsq : 25 ≤ S2 ^ 2 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_left hS5 2)
      have h25 := Nat.mul_le_mul_right (S2 ^ 14) hsq
      rw [show S2 ^ 2 * S2 ^ 14 = S2 ^ 16 by ring] at h25
      have hsc := Nat.mul_le_mul_right BB (Nat.mul_le_mul_left 3200 h25)
      rw [show 3200 * (25 * S2 ^ 14) * BB = 80000 * (S2 ^ 14 * BB) by ring,
        show 3200 * S2 ^ 16 * BB = 3200 * (S2 ^ 16 * BB) by ring] at hsc; omega
    have h2rB : 4 + 2 * r * ΨlastSz ≤ 10 * (S2 ^ 16 * BB) := by
      have h1 : 2 * r * ΨlastSz ≤ 2 * (S2 ^ 16 * BB) := by
        have hr16 : r ≤ S2 ^ 16 := le_trans (show r ≤ S2 by omega) (Nat.le_self_pow (by omega) S2)
        have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr16) (show ΨlastSz ≤ BB by omega)
        rw [mul_assoc 2 (S2 ^ 16) BB] at hm; exact hm
      have : 1 ≤ S2 ^ 16 * BB := Nat.mul_pos (h1S 16) (by omega); omega
    dsimp only [Bu]; omega
  have hge_le : ge_sz + 10 ≤ 55000 * (D2 * S2 ^ 18 * BB) := by
    have h1 := Nat.mul_le_mul he_le hg_le
    rw [show 5 * (D2 * S2 ^ 2) * (10000 * (S2 ^ 16 * BB)) = 50000 * (D2 * S2 ^ 18 * BB) by ring] at h1
    have : 1 ≤ D2 * S2 ^ 18 * BB := Nat.mul_pos (Nat.mul_pos (by omega) (h1S 18)) (by omega)
    dsimp only [ge_sz]; omega
  have hu'_le : u'_sz ≤ 200000 * (D2 * S2 ^ 20 * BB) := by
    have h2 : 2 * s * (Bu + 2) ≤ 100004 * (S2 ^ 17 * BB) := by
      have : 1 ≤ S2 ^ 16 * BB := Nat.mul_pos (h1S 16) (by omega)
      have hm := Nat.mul_le_mul (show 2 * s ≤ 2 * S2 by omega) (show Bu + 2 ≤ 50002 * (S2 ^ 16 * BB) by omega)
      rw [show 2 * S2 * (50002 * (S2 ^ 16 * BB)) = 100004 * (S2 ^ 17 * BB) by ring] at hm; exact hm
    have h3 : 2 * e * (s * s * (Bm + 2) + s) ≤ 100100 * (D2 * S2 ^ 20 * BB) := by
      have hbm2 : s * s * (Bm + 2) + s ≤ 10010 * (S2 ^ 18 * BB) := by
        have : 1 ≤ S2 ^ 16 * BB := Nat.mul_pos (h1S 16) (by omega)
        have hss : s * s ≤ S2 ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have hm := Nat.mul_le_mul hss (show Bm + 2 ≤ 10002 * (S2 ^ 16 * BB) by omega)
        rw [show S2 ^ 2 * (10002 * (S2 ^ 16 * BB)) = 10002 * (S2 ^ 18 * BB) by ring] at hm
        have hs18 : s ≤ S2 ^ 18 * BB := le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) S2))
          (Nat.le_mul_of_pos_right _ (by omega))
        omega
      have hm2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 he_le) hbm2
      rw [show 2 * (5 * (D2 * S2 ^ 2)) * (10010 * (S2 ^ 18 * BB)) = 100100 * (D2 * S2 ^ 20 * BB) by ring] at hm2
      exact hm2
    have h4 : 2 + 100004 * (S2 ^ 17 * BB) ≤ 99900 * (D2 * S2 ^ 20 * BB) := by
      have h125 : 125 ≤ S2 ^ 3 := le_trans (by decide : 125 ≤ 5 ^ 3) (Nat.pow_le_pow_left hS5 3)
      have h375 : 375 ≤ D2 * S2 ^ 3 := le_trans (by omega : 375 ≤ 3 * 125) (Nat.mul_le_mul hD2' h125)
      have hsc := Nat.mul_le_mul_right (S2 ^ 17 * BB) h375
      rw [show D2 * S2 ^ 3 * (S2 ^ 17 * BB) = D2 * S2 ^ 20 * BB by ring] at hsc
      have hmul := Nat.mul_le_mul_left 300 hsc
      rw [show 300 * (375 * (S2 ^ 17 * BB)) = 112500 * (S2 ^ 17 * BB) by ring] at hmul
      have : 1 ≤ S2 ^ 17 * BB := Nat.mul_pos (h1S 17) (by omega); omega
    dsimp only [u'_sz]; omega
  exact ⟨he_le, hDu_le, hBm_le, hg_le, hge_le, hu'_le⟩

private theorem lem6_coarse_stage2
    (s κ gsz e Du'' Bm ge_sz u'_sz S2 D2 BB : Nat)
    (hS5 : 5 ≤ S2) (hD2 : 3 ≤ D2) (hBB : 2 ≤ BB) (hsS : s ≤ S2) (hκD : κ ≤ D2)
    (he_le : e ≤ 5 * (D2 * S2 ^ 2)) (hDu_le : Du'' + 2 ≤ 10 * (D2 ^ 2 * S2 ^ 2))
    (hBm_le : Bm ≤ 10000 * (S2 ^ 16 * BB)) (hg_le : gsz ≤ 10000 * (S2 ^ 16 * BB))
    (hge_le : ge_sz + 10 ≤ 55000 * (D2 * S2 ^ 18 * BB))
    (hu'_le : u'_sz ≤ 200000 * (D2 * S2 ^ 20 * BB)) :
    let u''_sz := 8 * (Du'' + 2) ^ 2 * (ge_sz + 10) + 8 * (Du'' + 2) * u'_sz
    let u'''_sz := (κ * e + 3) * u''_sz + 9
    let den_sz := gsz + u'''_sz
    let num_sz := 4 + 5 * s + s * (Bm + u'''_sz)
    8 * D2 ^ 2 * (den_sz + 10) + 8 * D2 * num_sz ≤ 10 ^ 6 * D2 ^ 10 * S2 ^ 32 * BB ^ 2 := by
  intro u''_sz u'''_sz den_sz num_sz
  have h1S : ∀ k : Nat, 1 ≤ S2 ^ k := fun k => Nat.one_le_pow k S2 (by omega)
  have h1D : ∀ k : Nat, 1 ≤ D2 ^ k := fun k => Nat.one_le_pow k D2 (by omega)
  have hu''_le : u''_sz ≤ 6 * 10 ^ 7 * (D2 ^ 5 * S2 ^ 22 * BB) := by
    have hDu2 : (Du'' + 2) ^ 2 ≤ 100 * (D2 ^ 4 * S2 ^ 4) :=
      le_trans (Nat.pow_le_pow_left hDu_le 2) (le_of_eq (by ring))
    have ha : 8 * (Du'' + 2) ^ 2 * (ge_sz + 10) ≤ 44000000 * (D2 ^ 5 * S2 ^ 22 * BB) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hDu2) hge_le
      rw [show 8 * (100 * (D2 ^ 4 * S2 ^ 4)) * (55000 * (D2 * S2 ^ 18 * BB)) =
        44000000 * (D2 ^ 5 * S2 ^ 22 * BB) by ring] at hm; exact hm
    have hb : 8 * (Du'' + 2) * u'_sz ≤ 16000000 * (D2 ^ 5 * S2 ^ 22 * BB) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hDu_le) hu'_le
      rw [show 8 * (10 * (D2 ^ 2 * S2 ^ 2)) * (200000 * (D2 * S2 ^ 20 * BB)) =
        16000000 * (D2 ^ 3 * S2 ^ 22 * BB) by ring] at hm
      exact le_trans hm (Nat.mul_le_mul_left 16000000 (Nat.mul_le_mul_right BB
        (Nat.mul_le_mul_right (S2 ^ 22) (Nat.pow_le_pow_right (by omega) (by omega)))))
    dsimp only [u''_sz]; omega
  have hu'''_le : u'''_sz ≤ 4 * 10 ^ 8 * (D2 ^ 7 * S2 ^ 24 * BB) := by
    have hke : κ * e + 3 ≤ 6 * (D2 ^ 2 * S2 ^ 2) := by
      have hm := Nat.mul_le_mul hκD he_le
      rw [show D2 * (5 * (D2 * S2 ^ 2)) = 5 * (D2 ^ 2 * S2 ^ 2) by ring] at hm
      have : 3 ≤ D2 ^ 2 * S2 ^ 2 := le_trans (by omega : 3 ≤ 3 * 1)
        (Nat.mul_le_mul (le_trans hD2 (Nat.le_self_pow (by omega) D2)) (h1S 2))
      omega
    have hm := Nat.mul_le_mul hke hu''_le
    rw [show 6 * (D2 ^ 2 * S2 ^ 2) * (6 * 10 ^ 7 * (D2 ^ 5 * S2 ^ 22 * BB)) =
      36 * 10 ^ 7 * (D2 ^ 7 * S2 ^ 24 * BB) by ring] at hm
    have : 1 ≤ D2 ^ 7 * S2 ^ 24 * BB := Nat.mul_pos (Nat.mul_pos (h1D 7) (h1S 24)) (by omega)
    dsimp only [u'''_sz]; omega
  have hden_le : den_sz + 10 ≤ 5 * 10 ^ 8 * (D2 ^ 7 * S2 ^ 24 * BB) := by
    have hg2 : gsz ≤ 10000 * (D2 ^ 7 * S2 ^ 24 * BB) := le_trans hg_le
      (Nat.mul_le_mul_left 10000 (Nat.mul_le_mul_right BB
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_left _ (h1D 7)))))
    have : 1 ≤ D2 ^ 7 * S2 ^ 24 * BB := Nat.mul_pos (Nat.mul_pos (h1D 7) (h1S 24)) (by omega)
    dsimp only [den_sz]; omega
  have hnum_le : num_sz ≤ 5 * 10 ^ 8 * (D2 ^ 7 * S2 ^ 25 * BB) := by
    have hbm2 : Bm ≤ 10000 * (D2 ^ 7 * S2 ^ 24 * BB) := le_trans hBm_le
      (Nat.mul_le_mul_left 10000 (Nat.mul_le_mul_right BB
        (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_left _ (h1D 7)))))
    have hm := Nat.mul_le_mul hsS (show Bm + u'''_sz ≤ 45 * 10 ^ 7 * (D2 ^ 7 * S2 ^ 24 * BB) by omega)
    rw [show S2 * (45 * 10 ^ 7 * (D2 ^ 7 * S2 ^ 24 * BB)) = 45 * 10 ^ 7 * (D2 ^ 7 * S2 ^ 25 * BB) by ring] at hm
    have hs25 : s ≤ D2 ^ 7 * S2 ^ 25 * BB := le_trans (le_trans hsS (Nat.le_self_pow (by omega) S2))
      (le_trans (Nat.le_mul_of_pos_left _ (h1D 7)) (Nat.le_mul_of_pos_right _ (by omega)))
    have : 1 ≤ D2 ^ 7 * S2 ^ 25 * BB := Nat.mul_pos (Nat.mul_pos (h1D 7) (h1S 25)) (by omega)
    dsimp only [num_sz]; omega
  have hQ1 : 8 * D2 ^ 2 * (den_sz + 10) ≤ 4 * 10 ^ 9 * (D2 ^ 9 * S2 ^ 24 * BB) := by
    have hm := Nat.mul_le_mul_left (8 * D2 ^ 2) hden_le
    rw [show 8 * D2 ^ 2 * (5 * 10 ^ 8 * (D2 ^ 7 * S2 ^ 24 * BB)) =
      4 * 10 ^ 9 * (D2 ^ 9 * S2 ^ 24 * BB) by ring] at hm; exact hm
  have hQ2 : 8 * D2 * num_sz ≤ 4 * 10 ^ 9 * (D2 ^ 8 * S2 ^ 25 * BB) := by
    have hm := Nat.mul_le_mul_left (8 * D2) hnum_le
    rw [show 8 * D2 * (5 * 10 ^ 8 * (D2 ^ 7 * S2 ^ 25 * BB)) =
      4 * 10 ^ 9 * (D2 ^ 8 * S2 ^ 25 * BB) by ring] at hm; exact hm
  have hS7_big : 78125 ≤ S2 ^ 7 := le_trans (by decide : 78125 ≤ 5 ^ 7) (Nat.pow_le_pow_left hS5 7)
  have hS8_big : 390625 ≤ S2 ^ 8 := le_trans (by decide : 390625 ≤ 5 ^ 8) (Nat.pow_le_pow_left hS5 8)
  have hpow1 : 4 * 10 ^ 9 * (D2 ^ 9 * S2 ^ 24 * BB) ≤ 5 * 10 ^ 5 * (D2 ^ 10 * S2 ^ 32 * BB ^ 2) := by
    have hc : 4 * 10 ^ 9 ≤ 5 * 10 ^ 5 * (D2 * S2 ^ 8 * BB) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hD2 hS8_big) hBB; omega
    have hm := Nat.mul_le_mul_right (D2 ^ 9 * S2 ^ 24 * BB) hc
    rw [show 5 * 10 ^ 5 * (D2 * S2 ^ 8 * BB) * (D2 ^ 9 * S2 ^ 24 * BB) =
      5 * 10 ^ 5 * (D2 ^ 10 * S2 ^ 32 * BB ^ 2) by ring] at hm; exact hm
  have hpow2 : 4 * 10 ^ 9 * (D2 ^ 8 * S2 ^ 25 * BB) ≤ 5 * 10 ^ 5 * (D2 ^ 10 * S2 ^ 32 * BB ^ 2) := by
    have hD2sq : 9 ≤ D2 ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hD2 2)
    have hc : 4 * 10 ^ 9 ≤ 5 * 10 ^ 5 * (D2 ^ 2 * S2 ^ 7 * BB) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hD2sq hS7_big) hBB; omega
    have hm := Nat.mul_le_mul_right (D2 ^ 8 * S2 ^ 25 * BB) hc
    rw [show 5 * 10 ^ 5 * (D2 ^ 2 * S2 ^ 7 * BB) * (D2 ^ 8 * S2 ^ 25 * BB) =
      5 * 10 ^ 5 * (D2 ^ 10 * S2 ^ 32 * BB ^ 2) by ring] at hm; exact hm
  rw [show 10 ^ 6 * D2 ^ 10 * S2 ^ 32 * BB ^ 2 = 10 ^ 6 * (D2 ^ 10 * S2 ^ 32 * BB ^ 2) by ring]
  omega

private theorem lem6_coarse_size_bound
    (s r d' BΨ BE n κ gsz ΨlastSz : Nat)
    (hr : 1 ≤ r) (hs : r + 2 ≤ s) (hd' : 1 ≤ d') (hκ_le : κ ≤ d') (hΨlast : ΨlastSz ≤ BΨ)
    (hgsz : gsz ≤ 32 * (s + 2) ^ 8 * (32 * (s + 2) ^ 8 * (n + 6) + 2)) :
    let B := (2 * d' + 1) * s ^ 2 + s * d'
    let e := B + 1
    let Du'' := B + e * d'
    let Bm := 4 + 32 * (s + 2) ^ 8 * (n + 6) + 32 * (s + 2) ^ 8 * (32 * (s + 2) ^ 8 * (n + 6) + 6)
    let Bu := 4 + 2 * r * ΨlastSz +
      32 * (r + 2) ^ 8 * (30 * (2 * r + 2) ^ 4 * (r * BE + (2 * r) ^ 2 + 20) + 2) + Bm
    let ge_sz := 4 + e * gsz
    let u'_sz := 2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s)
    let u''_sz := 8 * (Du'' + 2) ^ 2 * (ge_sz + 10) + 8 * (Du'' + 2) * u'_sz
    let u'''_sz := (κ * e + 3) * u''_sz + 9
    let den_sz := gsz + u'''_sz
    let num_sz := 4 + 5 * s + s * (Bm + u'''_sz)
    8 * (d' + 2) ^ 2 * (den_sz + 10) + 8 * (d' + 2) * num_sz ≤
      10 ^ 6 * (d' + 2) ^ 10 * (s + 2) ^ 32 * (BΨ + BE + n + 2) ^ 2 := by
  intro B e Du'' Bm Bu ge_sz u'_sz u''_sz u'''_sz den_sz num_sz
  obtain ⟨he_le, hDu_le, hBm_le, hg_le, hge_le, hu'_le⟩ :=
    lem6_coarse_stage1 s r d' BΨ BE n gsz ΨlastSz (s + 2) (d' + 2) (BΨ + BE + n + 2)
      hr hs hd' hΨlast rfl rfl rfl hgsz
  exact lem6_coarse_stage2 s κ gsz e Du'' Bm ge_sz u'_sz (s + 2) (d' + 2) (BΨ + BE + n + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) he_le hDu_le hBm_le hg_le hge_le hu'_le

/-- **`Lemma 6` Inhomogeneous Power-Iteration Root Extraction (`jan10_lem6_power_iteration_root`):**
Given `r ≥ 1`, standard-form coefficient `ABP`s `Ψ`, elementary symmetric `ABP`s `E`, distinct
nonzero roots `p : Fin r → MvPolynomial (Fin n) F` with `minDeg (p 0) ≥ 1` and
`∀ i ≠ 0, (p i).totalDegree < minDeg (p 0)`, constructs a polynomial-size `ABP F n` computing `p 0`. -/
theorem jan10_lem6_power_iteration_root {F : Type} [Field F] [CharZero F] {n : Nat}
    (r : Nat) (hr : 1 ≤ r) (Ψ : Fin (r + 1) → ABP F n) (hΨ : ∀ i, (Ψ i).WellFormed = true)
    (p : Fin r → MvPolynomial (Fin n) F)
    (hroot : ∀ k : Fin r, ∑ i : Fin (r + 1), (Ψ i).toMvPoly * p k ^ i.val = 0)
    (hCr : (Ψ (Fin.last r)).toMvPoly ≠ 0) (hC0 : (Ψ 0).toMvPoly ≠ 0) (hp_inj : Function.Injective p)
    (hp0_ne : p ⟨0, hr⟩ ≠ 0) (_hκ_pos : 1 ≤ minDeg (p ⟨0, hr⟩))
    (hdom : ∀ i : Fin r, i ≠ ⟨0, hr⟩ → (p i).totalDegree < minDeg (p ⟨0, hr⟩))
    (E : Fin r → ABP F n) (hE : ∀ j, (E j).WellFormed = true)
    (hE_eq : ∀ j : Fin r, (E j).toMvPoly = elemSymm r p (j.val + 1))
    (d BΨ BE : Nat) (hd : ∀ k : Fin r, (p k).totalDegree ≤ d)
    (hBΨ : ∀ k, (Ψ k).size ≤ BΨ) (hBE : ∀ j, (E j).size ≤ BE) :
    ∃ Q : ABP F n, Q.WellFormed = true ∧ Q.toMvPoly = p ⟨0, hr⟩ ∧
      ∃ (C_sz : Nat), Q.size ≤ C_sz ∧
        C_sz ≤ 10 ^ 6 * (max 1 d + 2) ^ 10 * (stdValiantDim r Ψ + 2) ^ 32 * (BΨ + BE + n + 2) ^ 2 := by
  let s := stdValiantDim r Ψ
  let A := stdValiantA r Ψ; let g := valiantEigenG s r A; let M := valiantEigenM s r A
  let V' := valiantBasisV' r Ψ p; let d' := max 1 d
  have hs : r + 2 ≤ s := (jan10_prop1_valiant_pencil r Ψ).1
  have hr_le_s : r ≤ s := by omega
  obtain ⟨_, _, _, D_abp, hDwf, hDsz, hDp⟩ :=
    jan10_lem7_projected_eigenbasis r Ψ hΨ p hroot E hE hE_eq BE hBE
  obtain ⟨hg_ne, _, hg_deg, hM_deg, hMeig, g_abp, M_abp, hg_wf, hM_wf, hg_sz, hM_sz, hg_p, hM_p⟩ :=
    jan10_lem9_eigen_operator r Ψ hΨ p hroot hCr hC0 hp_inj
  obtain ⟨k₀, a, ha0_ne, ha_deg, hu_eq⟩ :=
    jan10_lem10_starting_vector r hr Ψ hΨ p hroot hCr hC0 hp_inj d hd
  let t₀ : Fin s := ⟨k₀.val + 1, by omega⟩
  let u_abp : Fin s → ABP F n := fun i => abpMul D_abp (M_abp i t₀)
  have hu_wf : ∀ i, (u_abp i).WellFormed = true := fun i => (abpMul_spec _ _ hDwf (hM_wf i t₀)).1
  have hu_p : ∀ i, (u_abp i).toMvPoly = (V'.det ^ 2 • (M *ᵥ Pi.single t₀ 1)) i := fun i => by
    dsimp only [u_abp]
    rw [(abpMul_spec _ _ hDwf (hM_wf i t₀)).2.2, hDp, hM_p i t₀]
    change V'.det ^ 2 * M i t₀ = _
    simp [Matrix.mulVec_single]
  let B := (2 * d' + 1) * s ^ 2 + s * d'
  let e := B + 1
  let κ := minDeg (p ⟨0, hr⟩)
  -- Eigenvector powers: `M^e *ᵥ w_i = (g * p i)^e • w_i`
  let w : Fin r → Fin s → MvPolynomial (Fin n) F := fun i =>
    valiantProj s r *ᵥ fun j => (replaceRowCol (A - p i • stdValiantB s r) (stdValiantIdx r Ψ 0) j).det
  have hMe_w : ∀ (i : Fin r) (t : Nat), (M ^ t) *ᵥ w i = (g * p i) ^ t • w i := fun i t => by
    induction t with
    | zero => simp
    | succ t iht =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, iht, Matrix.mulVec_smul, hMeig i, smul_smul, pow_succ]
  have hu'_eq : (M ^ e) *ᵥ (fun j => (u_abp j).toMvPoly) =
      g ^ e • (∑ i : Fin r, (a i * p i ^ e) • w i) := by
    have hu_fun : (fun j => (u_abp j).toMvPoly) = ∑ i : Fin r, a i • w i := by
      funext j; rw [hu_p j, hu_eq]
    rw [hu_fun, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul, hMe_w, mul_pow, smul_smul]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, show g ^ e * (a i * p i ^ e) = a i * (g ^ e * p i ^ e) by ring]
  let u'' : Fin s → MvPolynomial (Fin n) F := ∑ i : Fin r, (a i * p i ^ e) • w i
  -- Degree bound on `u''`
  have hw_deg : ∀ (i : Fin r) (c : Fin s), (w i c).totalDegree ≤ s * d' := fun i c => by
    dsimp only [w, valiantProj]; rw [Matrix.mulVec_diagonal]; split_ifs
    · rw [one_mul]; exact le_trans ((jan10_lem5_valiant_eigenvector r Ψ hΨ (p i) (hroot i)).2.1
        (stdValiantIdx r Ψ 0) c) (Nat.mul_le_mul_left s (max_le_max_left 1 (hd i)))
    · simp
  have hu''_deg : ∀ c : Fin s, (u'' c).totalDegree ≤ B + e * d' := fun c => by
    dsimp only [u'']; rw [Finset.sum_apply]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := MvPolynomial.totalDegree_mul (a i * p i ^ e) (w i c)
    have h2 := MvPolynomial.totalDegree_mul (a i) (p i ^ e)
    have h3 := le_trans (MvPolynomial.totalDegree_pow (p i) e)
      (Nat.mul_le_mul_left e (le_trans (hd i) (le_max_right 1 d)))
    have h4 := ha_deg i; have h5 := hw_deg i c
    dsimp only [B, d', s] at h4 h5 ⊢; omega
  -- Compile `u'_abp`, `ge_abp`, `u''_abp` via `jan10_lem2_abpExactDiv_charZero`, and `u'''_abp` via `abpHomogGe`
  let Bm := 4 + 32 * (s + 2) ^ 8 * (n + 6) + 32 * (s + 2) ^ 8 * (32 * (s + 2) ^ 8 * (n + 6) + 6)
  let Bu := 4 + 2 * r * (Ψ (Fin.last r)).size +
    32 * (r + 2) ^ 8 * (30 * (2 * r + 2) ^ 4 * (r * BE + (2 * r) ^ 2 + 20) + 2) + Bm
  have hBu_le : ∀ i, (u_abp i).size ≤ Bu := fun i => by
    have h1 := (abpMul_spec D_abp (M_abp i t₀) hDwf (hM_wf i t₀)).2.1
    have h2 := hM_sz i t₀
    dsimp only [u_abp, Bu, Bm, s] at h1 h2 hDsz ⊢; omega
  let u'_abp : Fin s → ABP F n := fun c => abpMatPowVec u_abp M_abp e c
  let ge_abp : ABP F n := abpPow g_abp e
  obtain ⟨hge_wf, hge_sz, hge_p⟩ := abpPow_spec g_abp hg_wf e
  have hge_ne : ge_abp.toMvPoly ≠ 0 := by rw [hge_p, hg_p]; exact pow_ne_zero e hg_ne
  let Du'' := B + e * d'
  have hu''_ex : ∀ c : Fin s, ∃ Q : ABP F n, Q.WellFormed = true ∧
      Q.size ≤ 8 * (Du'' + 2) ^ 2 * (ge_abp.size + 10) + 8 * (Du'' + 2) * (u'_abp c).size ∧
      Q.toMvPoly = u'' c := fun c => by
    obtain ⟨h1, _, h3⟩ := abpMatPowVec_spec u_abp M_abp hu_wf hM_wf Bu Bm hBu_le hM_sz e c
    have heq : (u'_abp c).toMvPoly = ge_abp.toMvPoly * u'' c := by
      rw [h3, show (Matrix.of fun i j => (M_abp i j).toMvPoly) = M by apply Matrix.ext; intro i j; exact hM_p i j,
        hu'_eq, hge_p, hg_p]; rfl
    exact jan10_lem2_abpExactDiv_charZero (u'_abp c) ge_abp Du'' h1 hge_wf hge_ne heq (hu''_deg c)
  choose u''_abp hu''_wf hu''_sz hu''_p using hu''_ex
  let u'''_abp : Fin s → ABP F n := fun c => abpHomogGe (κ * e) (u''_abp c)
  -- Isolation identity: `(u'''_abp c).toMvPoly = (a 0 * p 0 ^ e) * w 0 c`
  have hu'''_p : ∀ c : Fin s, (u'''_abp c).toMvPoly = (a ⟨0, hr⟩ * p ⟨0, hr⟩ ^ e) * w ⟨0, hr⟩ c := fun c => by
    rw [(abpHomogGe_spec (κ * e) (u''_abp c) (hu''_wf c)).2.2, hu''_p c]
    dsimp only [u'']; rw [Finset.sum_apply, show ∑ j ∈ Finset.range (κ * e),
        homogComp j (∑ i : Fin r, ((a i * p i ^ e) • w i) c) =
        ∑ i : Fin r, ∑ j ∈ Finset.range (κ * e), homogComp j (((a i * p i ^ e) • w i) c) by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show homogComp j (∑ i : Fin r, ((a i * p i ^ e) • w i) c) =
        ∑ i : Fin r, homogComp j (((a i * p i ^ e) • w i) c) by
          dsimp [homogComp]; exact map_sum _ _ _]]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨0, hr⟩]
    · simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hwc : w ⟨0, hr⟩ c = 0
      · simp [hwc, homogComp_zero]
      · refine upperTail_eq_self_of_lt_zero fun j hj => ?_
        have hnz : a ⟨0, hr⟩ * p ⟨0, hr⟩ ^ e * w ⟨0, hr⟩ c ≠ 0 :=
          mul_ne_zero (mul_ne_zero ha0_ne (pow_ne_zero e hp0_ne)) hwc
        have hmd : κ * e ≤ minDeg (a ⟨0, hr⟩ * p ⟨0, hr⟩ ^ e * w ⟨0, hr⟩ c) := by
          rw [minDeg_mul (mul_ne_zero ha0_ne (pow_ne_zero e hp0_ne)) hwc,
            minDeg_mul ha0_ne (pow_ne_zero e hp0_ne), minDeg_pow hp0_ne e]
          dsimp [κ]; rw [Nat.mul_comm e]; omega
        exact (minDeg_spec hnz).2 j (Nat.lt_of_lt_of_le hj hmd)
    · intro i _ hne; simp only [Pi.smul_apply, smul_eq_mul]
      refine upperTail_eq_zero_of_totalDegree_lt ?_
      have hpi : (p i).totalDegree + 1 ≤ κ := hdom i hne
      have hdeg_i : (a i * p i ^ e * w i c).totalDegree ≤ B + e * (p i).totalDegree := by
        have h1 := MvPolynomial.totalDegree_mul (a i * p i ^ e) (w i c)
        have h2 := MvPolynomial.totalDegree_mul (a i) (p i ^ e)
        have h3 := MvPolynomial.totalDegree_pow (p i) e
        have h4 := ha_deg i; have h5 := hw_deg i c
        dsimp only [B, d', s] at h4 h5 ⊢; omega
      have hlt_κ : B + e * (p i).totalDegree < κ * e := by
        have hm := Nat.mul_le_mul_left e hpi
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm e κ] at hm
        dsimp only [e] at hm ⊢; omega
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Explicit nonzero coordinate `ℓ = ⟨r, _⟩` where `w 0 ℓ = (-1)^(r+1) * C_r ≠ 0`
  let ℓ : Fin s := stdValiantIdx r Ψ ⟨r, by omega⟩
  have hℓ_val : ℓ.val = r := by
    change (finSumFinEquiv (Sum.inl (⟨r, by omega⟩ : Fin (r + 2)))).val = r
    rw [finSumFinEquiv_apply_left]; rfl
  have hw0_ℓ : w ⟨0, hr⟩ ℓ = (-1 : MvPolynomial (Fin n) F) ^ (r + 1) * (Ψ (Fin.last r)).toMvPoly := by
    dsimp only [w, valiantProj]; rw [Matrix.mulVec_diagonal]
    have hℓin : 1 ≤ ℓ.val ∧ ℓ.val ≤ r := by rw [hℓ_val]; omega
    simp only [hℓin, and_self, ↓reduceIte, one_mul]
    have hlem := (jan10_lem5_valiant_eigenvector r Ψ hΨ (p ⟨0, hr⟩) (hroot ⟨0, hr⟩)).2.2 ⟨r - 1, by omega⟩
    have hidx_eq : (⟨(⟨r - 1, by omega⟩ : Fin r).val + 1, by omega⟩ : Fin (r + 2)) = ⟨r, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx_eq] at hlem
    change (replaceRowCol (A - p ⟨0, hr⟩ • stdValiantB s r) (stdValiantIdx r Ψ 0) ℓ).det = _ at hlem
    rw [hlem, show r - (r - 1 + 1) = 0 by omega, show r - 1 + 2 = r + 1 by omega]
    simp
  have hu'''_ℓ_ne : (u'''_abp ℓ).toMvPoly ≠ 0 := by
    rw [hu'''_p ℓ, hw0_ℓ]
    exact mul_ne_zero (mul_ne_zero ha0_ne (pow_ne_zero e hp0_ne)) (mul_ne_zero (pow_ne_zero _ (by simp)) hCr)
  -- Recover `p 0 = (M *ᵥ u''') ℓ / (g * u''' ℓ)`
  let num_abp : ABP F n := abpFinSum fun j : Fin s => abpMul (M_abp ℓ j) (u'''_abp j)
  let den_abp : ABP F n := abpMul g_abp (u'''_abp ℓ)
  have hnum_wf : num_abp.WellFormed = true := (abpFinSum_spec _ fun j =>
    (abpMul_spec _ _ (hM_wf ℓ j) (abpHomogGe_spec (κ * e) _ (hu''_wf j)).1).1).1
  have hden_wf : den_abp.WellFormed = true :=
    (abpMul_spec _ _ hg_wf (abpHomogGe_spec (κ * e) _ (hu''_wf ℓ)).1).1
  have hden_ne : den_abp.toMvPoly ≠ 0 := by
    rw [(abpMul_spec _ _ hg_wf (abpHomogGe_spec (κ * e) _ (hu''_wf ℓ)).1).2.2, hg_p]
    exact mul_ne_zero hg_ne hu'''_ℓ_ne
  have hdiv_eq : num_abp.toMvPoly = den_abp.toMvPoly * p ⟨0, hr⟩ := by
    rw [(abpFinSum_spec _ fun j =>
          (abpMul_spec _ _ (hM_wf ℓ j) (abpHomogGe_spec (κ * e) _ (hu''_wf j)).1).1).2.2,
      (abpMul_spec _ _ hg_wf (abpHomogGe_spec (κ * e) _ (hu''_wf ℓ)).1).2.2, hg_p]
    have hsum : ∑ j : Fin s, (abpMul (M_abp ℓ j) (u'''_abp j)).toMvPoly =
        (M *ᵥ fun j => (u'''_abp j).toMvPoly) ℓ := by
      dsimp [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [(abpMul_spec _ _ (hM_wf ℓ j) (abpHomogGe_spec (κ * e) _ (hu''_wf j)).1).2.2, hM_p ℓ j]
    rw [hsum, show (fun j => (u'''_abp j).toMvPoly) = (a ⟨0, hr⟩ * p ⟨0, hr⟩ ^ e) • w ⟨0, hr⟩ by
      funext j; exact hu'''_p j, Matrix.mulVec_smul, hMeig ⟨0, hr⟩, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hu'''_p ℓ]; ring
  obtain ⟨Q, hQwf, hQsz, hQp⟩ :=
    jan10_lem2_abpExactDiv_charZero num_abp den_abp d' hnum_wf hden_wf hden_ne hdiv_eq
      (le_trans (hd ⟨0, hr⟩) (le_max_right 1 d))
  refine ⟨Q, hQwf, hQp, Q.size, le_refl _, ?_⟩
  -- Delegate pure arithmetic upper bound to `lem6_coarse_size_bound`
  have hκ_le : κ ≤ d' := by
    have h1 : (p ⟨0, hr⟩).totalDegree ≤ d' := le_trans (hd ⟨0, hr⟩) (le_max_right 1 d)
    have h2 : homogComp κ (p ⟨0, hr⟩) ≠ 0 := (minDeg_spec hp0_ne).1
    by_contra hgt; exact h2 (homogComp_eq_zero_of_totalDegree_lt (by omega))
  have hmain_bd := lem6_coarse_size_bound s r d' BΨ BE n κ g_abp.size (Ψ (Fin.last r)).size
    hr hs (le_max_left 1 d) hκ_le (hBΨ (Fin.last r)) hg_sz
  have hu'_le : ∀ c : Fin s, (u'_abp c).size ≤ 2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s) := fun c =>
    (abpMatPowVec_spec u_abp M_abp hu_wf hM_wf Bu Bm hBu_le hM_sz e c).2.1
  have hu''_le : ∀ c : Fin s, (u''_abp c).size ≤
      8 * (Du'' + 2) ^ 2 * (4 + e * g_abp.size + 10) +
        8 * (Du'' + 2) * (2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s)) := fun c => by
    have h1 := hu''_sz c; rw [hge_sz] at h1
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hu'_le c)) _)
  have hu'''_le : ∀ c : Fin s, (u'''_abp c).size ≤
      (κ * e + 3) * (8 * (Du'' + 2) ^ 2 * (4 + e * g_abp.size + 10) +
        8 * (Du'' + 2) * (2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s))) + 9 := fun c => by
    have h1 := (abpHomogGe_spec (κ * e) (u''_abp c) (hu''_wf c)).2.1
    exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hu''_le c)) 9)
  have hden_le : den_abp.size ≤ g_abp.size +
      ((κ * e + 3) * (8 * (Du'' + 2) ^ 2 * (4 + e * g_abp.size + 10) +
        8 * (Du'' + 2) * (2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s))) + 9) := by
    rw [(abpMul_spec g_abp (u'''_abp ℓ) hg_wf (abpHomogGe_spec (κ * e) _ (hu''_wf ℓ)).1).2.1]
    exact Nat.add_le_add_left (hu'''_le ℓ) _
  have hnum_le : num_abp.size ≤ 4 + 5 * s + s * (Bm +
      ((κ * e + 3) * (8 * (Du'' + 2) ^ 2 * (4 + e * g_abp.size + 10) +
        8 * (Du'' + 2) * (2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s))) + 9)) := by
    have hsp := (abpFinSum_spec (fun j : Fin s => abpMul (M_abp ℓ j) (u'''_abp j)) fun j =>
      (abpMul_spec _ _ (hM_wf ℓ j) (abpHomogGe_spec (κ * e) _ (hu''_wf j)).1).1).2.1
    have hsum : ∑ j : Fin s, (abpMul (M_abp ℓ j) (u'''_abp j)).size ≤ s * (Bm +
        ((κ * e + 3) * (8 * (Du'' + 2) ^ 2 * (4 + e * g_abp.size + 10) +
          8 * (Du'' + 2) * (2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s))) + 9)) := by
      have hterm : ∀ j : Fin s, (abpMul (M_abp ℓ j) (u'''_abp j)).size ≤ Bm +
          ((κ * e + 3) * (8 * (Du'' + 2) ^ 2 * (4 + e * g_abp.size + 10) +
            8 * (Du'' + 2) * (2 + 2 * s * (Bu + 2) + 2 * e * (s * s * (Bm + 2) + s))) + 9) := fun j => by
        rw [(abpMul_spec _ _ (hM_wf ℓ j) (abpHomogGe_spec (κ * e) _ (hu''_wf j)).1).2.1]
        exact Nat.add_le_add (hM_sz ℓ j) (hu'''_le j)
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s))) fun j _ => hterm j
      simpa [Finset.sum_const, smul_eq_mul] using h1
    dsimp only [num_abp]; rw [hsp]; exact Nat.add_le_add_left hsum _
  exact le_trans hQsz (le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left (8 * (d' + 2) ^ 2) (Nat.add_le_add_right hden_le 10))
    (Nat.mul_le_mul_left (8 * (d' + 2)) hnum_le)) hmain_bd)

end PowerIterationCore

/-! ## Section 4: `Theorem 1` Root Extraction, `y`-Shift, `InVBP` Closure, & Sharpness Witness -/

section MainTheoremAndVBPClosure

private theorem finSuccEquivLast_prod_linear {F : Type} [CommRing F] {n r : Nat}
    (Cr : MvPolynomial (Fin n) F) (p : Fin r → MvPolynomial (Fin n) F) (j : Nat) :
    (finSuccEquivLast F n
      (MvPolynomial.rename Fin.castSucc Cr *
        ∏ k : Fin r, (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc (p k)))).coeff j =
      if j ≤ r then Cr * ((-1 : MvPolynomial (Fin n) F) ^ (r - j) * elemSymm r p (r - j)) else 0 := by
  rw [map_mul, finSuccEquivLast_rename_castSucc, map_prod, Polynomial.coeff_C_mul]
  have hprod : ∏ k : Fin r, finSuccEquivLast F n
      (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc (p k)) =
      ∏ k : Fin r, (Polynomial.X - Polynomial.C (p k)) :=
    Finset.prod_congr rfl fun k _ => by
      rw [map_sub, finSuccEquivLast_X_last, finSuccEquivLast_rename_castSucc]
  rw [hprod, prod_X_sub_C_coeff]; split_ifs <;> simp

private theorem elemSymm_totalDegree_le {F : Type} [CommRing F] {n r : Nat}
    (p : Fin r → MvPolynomial (Fin n) F) (d : Nat) (hd : ∀ k, (p k).totalDegree ≤ d) (j : Nat) :
    (elemSymm r p j).totalDegree ≤ r * d := by
  dsimp only [elemSymm]; refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun S hS => ?_)
  have hcard : S.card ≤ r := by simpa using Finset.card_le_univ S
  suffices h : ∀ T : Finset (Fin r), (∏ k ∈ T, p k).totalDegree ≤ T.card * d from
    le_trans (h S) (Nat.mul_le_mul_right d hcard)
  intro T; induction T using Finset.cons_induction with
  | empty => simp
  | cons a T ha ih =>
      rw [Finset.prod_cons, Finset.card_cons]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by nlinarith [hd a])

private theorem pow_combine_thm1 (d r f : Nat) :
    d ^ 9 * r ^ 4 * d ^ 10 * (d ^ 5 * r ^ 6 * f) ^ 32 * (d ^ 6 * r ^ 4 * f) ^ 2 =
      d ^ 191 * r ^ 204 * f ^ 34 := by
  rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [show 5 * 32 = 160 by rfl, show 6 * 32 = 192 by rfl, show 6 * 2 = 12 by rfl, show 4 * 2 = 8 by rfl]
  have hre : d ^ 9 * r ^ 4 * d ^ 10 * (d ^ 160 * r ^ 192 * f ^ 32) * (d ^ 12 * r ^ 8 * f ^ 2) =
      (d ^ 9 * d ^ 10 * d ^ 160 * d ^ 12) * (r ^ 4 * r ^ 192 * r ^ 8) * (f ^ 32 * f ^ 2) := by ac_rfl
  rw [hre, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]

private theorem pow_merge_mid (a b c p q r : Nat) :
    a ^ p * b ^ q * (b ^ r * c ^ r) = a ^ p * b ^ (q + r) * c ^ r := by
  have hre : a ^ p * b ^ q * (b ^ r * c ^ r) = a ^ p * (b ^ q * b ^ r) * c ^ r := by ac_rfl
  rw [hre, ← pow_add]

private theorem pow_triple_poly_merge (a b c x p q r kp kq kr : Nat) :
    (a * x ^ kp) ^ p * (b * x ^ kq) ^ q * (c * x ^ kr) ^ r =
      a ^ p * b ^ q * c ^ r * x ^ (p * kp + q * kq + r * kr) := by
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm kp p, mul_comm kq q, mul_comm kr r]
  have hre : a ^ p * x ^ (p * kp) * (b ^ q * x ^ (q * kq)) * (c ^ r * x ^ (r * kr)) =
      a ^ p * b ^ q * c ^ r * (x ^ (p * kp) * x ^ (q * kq) * x ^ (r * kr)) := by ac_rfl
  rw [hre, ← pow_add, ← pow_add]

private theorem jan10_thm1_all_nonzero {F : Type} [Field F] [CharZero F] {n : Nat}
    (r : Nat) (hr : 1 ≤ r) (Ψ_raw : Fin (r + 1) → ABP F n) (hΨ_raw : ∀ j, (Ψ_raw j).WellFormed = true)
    (Cr : MvPolynomial (Fin n) F) (hCr : Cr ≠ 0) (p : Fin r → MvPolynomial (Fin n) F)
    (hraw_eq : ∀ j : Fin (r + 1), (Ψ_raw j).toMvPoly =
      Cr * ((-1 : MvPolynomial (Fin n) F) ^ (r - j.val) * elemSymm r p (r - j.val)))
    (hp_inj : Function.Injective p) (hp_nz : ∀ k : Fin r, p k ≠ 0)
    (hκ_pos : 1 ≤ minDeg (p ⟨0, hr⟩))
    (hdom : ∀ i : Fin r, i ≠ ⟨0, hr⟩ → (p i).totalDegree < minDeg (p ⟨0, hr⟩))
    (d B_raw : Nat) (hd : ∀ k : Fin r, (p k).totalDegree ≤ d) (hB_raw : ∀ j, (Ψ_raw j).size ≤ B_raw) :
    ∃ Q : ABP F n, Q.WellFormed = true ∧ Q.toMvPoly = p ⟨0, hr⟩ ∧
      Q.size ≤ (max 1 d + 2) ^ 200 * (r + 2) ^ 210 * (B_raw + n + 2) ^ 35 := by
  let Cr_abp := Ψ_raw (Fin.last r)
  have hCr_wf : Cr_abp.WellFormed = true := hΨ_raw (Fin.last r)
  have hCr_eq : Cr_abp.toMvPoly = Cr := by rw [hraw_eq (Fin.last r)]; simp [elemSymm]
  have hCr_ne : Cr_abp.toMvPoly ≠ 0 := hCr_eq.symm ▸ hCr
  let d' := max 1 d
  have hΨ_ex : ∀ j : Fin (r + 1), ∃ A : ABP F n, A.WellFormed = true ∧
      A.size ≤ 16 * (r * d' + 2) ^ 2 * (B_raw + 10) ∧
      A.toMvPoly = (-1 : MvPolynomial (Fin n) F) ^ (r - j.val) * elemSymm r p (r - j.val) := fun j => by
    have heq : (Ψ_raw j).toMvPoly =
        Cr_abp.toMvPoly * ((-1 : MvPolynomial (Fin n) F) ^ (r - j.val) * elemSymm r p (r - j.val)) := by
      rw [hraw_eq j, hCr_eq]
    have hdeg : ((-1 : MvPolynomial (Fin n) F) ^ (r - j.val) * elemSymm r p (r - j.val)).totalDegree ≤ r * d' := by
      have h1 : ((-1 : MvPolynomial (Fin n) F) ^ (r - j.val)).totalDegree = 0 := by
        rw [show (-1 : MvPolynomial (Fin n) F) = MvPolynomial.C (-1 : F) by simp, ← map_pow, MvPolynomial.totalDegree_C]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [h1, zero_add]; exact elemSymm_totalDegree_le p d' (fun k => le_trans (hd k) (le_max_right 1 d)) _
    obtain ⟨A, hA1, hA2, hA3⟩ :=
      jan10_lem2_abpExactDiv_charZero (Ψ_raw j) Cr_abp (r * d') (hΨ_raw j) hCr_wf hCr_ne heq hdeg
    refine ⟨A, hA1, ?_, hA3⟩
    have hle1 : Cr_abp.size + 10 ≤ B_raw + 10 := by
      have := hB_raw (Fin.last r); dsimp only [Cr_abp]; omega
    have hle2 : (Ψ_raw j).size ≤ B_raw + 10 := by have := hB_raw j; omega
    have h12 : r * d' + 2 ≤ (r * d' + 2) ^ 2 := Nat.le_self_pow (by omega) _
    have ha := Nat.mul_le_mul_left (8 * (r * d' + 2) ^ 2) hle1
    have hb := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h12) hle2
    have hsum : 8 * (r * d' + 2) ^ 2 * (B_raw + 10) + 8 * (r * d' + 2) ^ 2 * (B_raw + 10) =
        16 * (r * d' + 2) ^ 2 * (B_raw + 10) := by ring
    omega
  choose Ψ hΨ_wf hΨ_sz hΨ_p using hΨ_ex
  let BΨ := 16 * (r * d' + 2) ^ 2 * (B_raw + 10)
  let E : Fin r → ABP F n := fun j => abpScale ((-1 : F) ^ (j.val + 1)) (Ψ ⟨r - (j.val + 1), by omega⟩)
  have hE_wf : ∀ j, (E j).WellFormed = true := fun j => (abpScale_spec _ _ (hΨ_wf _)).1
  have hE_sz : ∀ j, (E j).size ≤ BΨ + 4 := fun j => by
    dsimp [E]; rw [(abpScale_spec _ _ (hΨ_wf _)).2.1]; have := hΨ_sz ⟨r - (j.val + 1), by omega⟩; omega
  have hE_eq : ∀ j : Fin r, (E j).toMvPoly = elemSymm r p (j.val + 1) := fun j => by
    dsimp [E]; rw [(abpScale_spec _ _ (hΨ_wf _)).2.2, hΨ_p, show r - (r - (j.val + 1)) = j.val + 1 by omega]
    rw [show MvPolynomial.C ((-1 : F) ^ (j.val + 1)) = (-1 : MvPolynomial (Fin n) F) ^ (j.val + 1) by
      simp [map_pow], ← mul_assoc, ← pow_add, show (j.val + 1) + (j.val + 1) = 2 * (j.val + 1) by omega,
      pow_mul, show (-1 : MvPolynomial (Fin n) F) ^ 2 = 1 by ring, one_pow, one_mul]
  have hroot : ∀ k : Fin r, ∑ i : Fin (r + 1), (Ψ i).toMvPoly * p k ^ i.val = 0 := fun k => by
    have hpe : (∏ m : Fin r, (Polynomial.X - Polynomial.C (p m))).eval (p k) = 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [Polynomial.eval_eq_sum_range' (n := r + 1) (by
      refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
      simp [Polynomial.natDegree_X_sub_C])] at hpe
    rw [← Fin.sum_univ_eq_sum_range] at hpe
    rw [← hpe]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ_p i, prod_X_sub_C_coeff]; simp only [Nat.le_of_lt_succ i.isLt, ↓reduceIte]
  have hΨlast : (Ψ (Fin.last r)).toMvPoly ≠ 0 := by rw [hΨ_p]; simp [elemSymm]
  have hΨ0 : (Ψ 0).toMvPoly ≠ 0 := by
    rw [hΨ_p]; simp only [Fin.val_zero, Nat.sub_zero, elemSymm]
    have hpc : (Finset.univ : Finset (Fin r)).powersetCard r = {Finset.univ} := by
      ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_univ_of_card S (by simpa using h), fun h => by rw [h]; simp⟩
    rw [hpc, Finset.sum_singleton]
    exact mul_ne_zero (pow_ne_zero r (by simp)) (Finset.prod_ne_zero_iff.mpr fun k _ => hp_nz k)
  obtain ⟨Q, hQwf, hQp, C_sz, hQsz, hCsz⟩ :=
    jan10_lem6_power_iteration_root r hr Ψ hΨ_wf p hroot hΨlast hΨ0 hp_inj (hp_nz ⟨0, hr⟩)
      hκ_pos hdom E hE_wf hE_eq d BΨ (BΨ + 4) hd hΨ_sz hE_sz
  refine ⟨Q, hQwf, hQp, le_trans hQsz (le_trans hCsz ?_)⟩
  set D2 := d' + 2; set R2 := r + 2; set F2 := B_raw + n + 2
  have hD2 : 3 ≤ D2 := by omega
  have hR2 : 3 ≤ R2 := by omega
  have hF2 : 2 ≤ F2 := by omega
  have hBΨ_le : BΨ ≤ 160 * (D2 ^ 2 * R2 ^ 2 * F2) := by
    have h1 : r * d' + 2 ≤ R2 * D2 := by
      have heq : R2 * D2 = r * d' + 2 * r + 2 * d' + 4 := by dsimp [R2, D2]; ring
      omega
    have h2 : (r * d' + 2) ^ 2 ≤ R2 ^ 2 * D2 ^ 2 := by
      calc (r * d' + 2) ^ 2 ≤ (R2 * D2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = R2 ^ 2 * D2 ^ 2 := mul_pow R2 D2 2
    have h3 : B_raw + 10 ≤ 10 * F2 := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 h2) h3
    have heq : 16 * (R2 ^ 2 * D2 ^ 2) * (10 * F2) = 160 * (D2 ^ 2 * R2 ^ 2 * F2) := by
      rw [show (160 : Nat) = 16 * 10 by rfl]; ac_rfl
    rw [heq] at hm; exact hm
  have hs_le : stdValiantDim r Ψ + 2 ≤ D2 ^ 5 * R2 ^ 6 * F2 := by
    have hsum : ∑ i : Fin (r + 1), (Ψ i).numVerts ≤ (r + 1) * BΨ := by
      have hnv : ∀ i : Fin (r + 1), (Ψ i).numVerts ≤ BΨ := fun i => by
        have := hΨ_sz i; dsimp [ABP.size] at this; omega
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (r + 1)))) fun i _ => hnv i
      simpa [Finset.sum_const, smul_eq_mul] using h1
    have hdim0 : stdValiantDim r Ψ = (r + 2) + (r + 1) * (1 + ∑ i : Fin (r + 1), (Ψ i).numVerts) := rfl
    have hdim : stdValiantDim r Ψ + 2 = (r + 4) + (r + 1) * (1 + ∑ i : Fin (r + 1), (Ψ i).numVerts) := by
      rw [hdim0]; omega
    have hstep : (r + 1) * (1 + ∑ i : Fin (r + 1), (Ψ i).numVerts) ≤ (r + 1) + (r + 1) * (r + 1) * BΨ :=
      calc (r + 1) * (1 + ∑ i : Fin (r + 1), (Ψ i).numVerts)
          ≤ (r + 1) * (1 + (r + 1) * BΨ) := Nat.mul_le_mul_left (r + 1) (Nat.add_le_add_left hsum 1)
        _ = (r + 1) + (r + 1) * (r + 1) * BΨ := by rw [Nat.mul_add, Nat.mul_one, ← mul_assoc]
    have hmul : (r + 1) * (r + 1) * BΨ ≤ 160 * (D2 ^ 2 * R2 ^ 4 * F2) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (show r + 1 ≤ R2 by omega) (show r + 1 ≤ R2 by omega)) hBΨ_le
      have h4 : R2 * R2 * R2 ^ 2 = R2 ^ 4 := by rw [← sq, ← pow_add]
      have heq : R2 * R2 * (160 * (D2 ^ 2 * R2 ^ 2 * F2)) = 160 * (D2 ^ 2 * R2 ^ 4 * F2) := by rw [← h4]; ac_rfl
      rw [heq] at hm; exact hm
    have hsm : (r + 4) + (r + 1) ≤ 10 * (D2 ^ 2 * R2 ^ 4 * F2) := by
      have hR : R2 ≤ D2 ^ 2 * R2 ^ 4 * F2 := le_trans (Nat.le_self_pow (by omega) R2)
        (le_trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega)))
          (Nat.le_mul_of_pos_right _ (by omega)))
      omega
    have h243 : 170 ≤ D2 ^ 3 * R2 ^ 2 := by
      have hA : 27 ≤ D2 ^ 3 := le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left hD2 3)
      have hB : 9 ≤ R2 ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hR2 2)
      have := Nat.mul_le_mul hA hB; omega
    have h170 := Nat.mul_le_mul_right (D2 ^ 2 * R2 ^ 4 * F2) h243
    have hD5 : D2 ^ 3 * D2 ^ 2 = D2 ^ 5 := by rw [← pow_add]
    have hR6 : R2 ^ 2 * R2 ^ 4 = R2 ^ 6 := by rw [← pow_add]
    have heq2 : D2 ^ 3 * R2 ^ 2 * (D2 ^ 2 * R2 ^ 4 * F2) = D2 ^ 5 * R2 ^ 6 * F2 := by
      rw [← hD5, ← hR6]; ac_rfl
    rw [heq2] at h170; omega
  have hBB_le : BΨ + (BΨ + 4) + n + 2 ≤ D2 ^ 6 * R2 ^ 4 * F2 := by
    have h729 : 330 ≤ D2 ^ 4 * R2 ^ 2 := by
      have hA : 81 ≤ D2 ^ 4 := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_left hD2 4)
      have hB : 9 ≤ R2 ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hR2 2)
      have := Nat.mul_le_mul hA hB; omega
    have hF1 : F2 ≤ D2 ^ 2 * R2 ^ 2 * F2 :=
      Nat.le_mul_of_pos_left F2 (Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)))
    have h1 : BΨ + (BΨ + 4) + n + 2 ≤ 330 * (D2 ^ 2 * R2 ^ 2 * F2) := by omega
    have h2 := Nat.mul_le_mul_right (D2 ^ 2 * R2 ^ 2 * F2) h729
    have hD6 : D2 ^ 4 * D2 ^ 2 = D2 ^ 6 := by rw [← pow_add]
    have hR4 : R2 ^ 2 * R2 ^ 2 = R2 ^ 4 := by rw [← pow_add]
    have heq : D2 ^ 4 * R2 ^ 2 * (D2 ^ 2 * R2 ^ 2 * F2) = D2 ^ 6 * R2 ^ 4 * F2 := by
      rw [← hD6, ← hR4]; ac_rfl
    rw [heq] at h2; omega
  have h106 : 10 ^ 6 ≤ D2 ^ 9 * R2 ^ 4 := by
    have hA : 19683 ≤ D2 ^ 9 := le_trans (by decide : 19683 ≤ 3 ^ 9) (Nat.pow_le_pow_left hD2 9)
    have hB : 81 ≤ R2 ^ 4 := le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_left hR2 4)
    have := Nat.mul_le_mul hA hB; omega
  have hp1 : (stdValiantDim r Ψ + 2) ^ 32 ≤ (D2 ^ 5 * R2 ^ 6 * F2) ^ 32 := Nat.pow_le_pow_left hs_le 32
  have hp2 : (BΨ + (BΨ + 4) + n + 2) ^ 2 ≤ (D2 ^ 6 * R2 ^ 4 * F2) ^ 2 := Nat.pow_le_pow_left hBB_le 2
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (D2 ^ 10) h106) hp1) hp2
  rw [pow_combine_thm1 D2 R2 F2] at hprod
  have hmono : D2 ^ 191 * R2 ^ 204 * F2 ^ 34 ≤ D2 ^ 200 * R2 ^ 210 * F2 ^ 35 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right (by omega) (by omega))
  exact le_trans hprod hmono

/-- **`Theorem 1` Degree-Dominant `ABP` Root Extraction (`jan10_thm1_abp_degree_dominant_root`):**
Over `[Field F] [CharZero F]`, let `Φ : ABP F (n + 1)` compute
`C_r(X) * ∏_{k : Fin r} (y - p_k(X))` (`r ≥ 1`, `C_r ≠ 0`, `p` pairwise distinct, `deg(p_k) ≤ d`),
where for `r ≥ 2`, `∀ k ≠ 0, deg(p_k) < minDeg(p_0)` (for `r = 1`, `p_0` is arbitrary).
Handles `r = 1` directly (`p_0 = -([y^0]f)/([y^1]f)`), constructively strips `[y^r] f` and any
single zero root `p_{k₀} = 0` via `y`-coefficient downshift while keeping all nonzero constant
roots intact (zero unfactored constant-root division), and returns a polynomial-size `ABP F n` for `p_0`. -/
theorem jan10_thm1_abp_degree_dominant_root {F : Type} [Field F] [CharZero F] {n : Nat}
    (r : Nat) (hr : 1 ≤ r) (Φ : ABP F (n + 1)) (hΦ : Φ.WellFormed = true)
    (Cr : MvPolynomial (Fin n) F) (hCr : Cr ≠ 0) (p : Fin r → MvPolynomial (Fin n) F)
    (hf : Φ.toMvPoly = MvPolynomial.rename Fin.castSucc Cr *
      ∏ k : Fin r, (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc (p k)))
    (hp_inj : Function.Injective p)
    (hdom : ∀ i : Fin r, i ≠ ⟨0, hr⟩ → (p i).totalDegree < minDeg (p ⟨0, hr⟩))
    (d : Nat) (hd : ∀ k : Fin r, (p k).totalDegree ≤ d) :
    ∃ Q : ABP F n, Q.WellFormed = true ∧ Q.toMvPoly = p ⟨0, hr⟩ ∧
      Q.size ≤ (max 1 d + 2) ^ 200 * (r + 2) ^ 245 * (Φ.size + n + 2) ^ 35 := by
  set d' := max 1 d; set D2 := d' + 2; set R2 := r + 2; set F2 := Φ.size + n + 2
  have hD2 : 3 ≤ D2 := by omega
  have hR2 : 3 ≤ R2 := by omega
  have hF2 : 2 ≤ F2 := by omega
  have hRawBound : ((r + 1) * Φ.size + n + 2) ^ 35 ≤ R2 ^ 35 * F2 ^ 35 := by
    have h1 : (r + 1) * Φ.size + n + 2 ≤ R2 * F2 := by
      have hA : (r + 1) * Φ.size ≤ R2 * Φ.size := Nat.mul_le_mul_right _ (by omega)
      have hB : n + 2 ≤ R2 * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
      have heq : R2 * F2 = R2 * Φ.size + R2 * (n + 2) := by dsimp [F2]; ring
      omega
    calc ((r + 1) * Φ.size + n + 2) ^ 35 ≤ (R2 * F2) ^ 35 := Nat.pow_le_pow_left h1 35
      _ = R2 ^ 35 * F2 ^ 35 := mul_pow R2 F2 35
  -- Helper for `r = 1` from two coefficient ABPs `C0_abp = -Cr * p0`, `C1_abp = Cr`
  have hBase1 : ∀ (C0_abp C1_abp : ABP F n), C0_abp.WellFormed = true → C1_abp.WellFormed = true →
      C0_abp.size ≤ (r + 1) * Φ.size → C1_abp.size ≤ (r + 1) * Φ.size →
      C1_abp.toMvPoly = Cr → C0_abp.toMvPoly = - (Cr * p ⟨0, hr⟩) →
      ∃ Q : ABP F n, Q.WellFormed = true ∧ Q.toMvPoly = p ⟨0, hr⟩ ∧
        Q.size ≤ D2 ^ 200 * R2 ^ 245 * F2 ^ 35 := by
    intro C0_abp C1_abp h0w h1w h0s h1s hC1 hC0
    obtain ⟨hsw, hss, hsp⟩ := abpScale_spec (-1 : F) C0_abp h0w
    have heq : (abpScale (-1 : F) C0_abp).toMvPoly = C1_abp.toMvPoly * p ⟨0, hr⟩ := by
      rw [hsp, hC0, hC1]; simp
    obtain ⟨Q, hQw, hQs, hQp⟩ := jan10_lem2_abpExactDiv_charZero _ C1_abp d' hsw h1w
      (hC1.symm ▸ hCr) heq (le_trans (hd ⟨0, hr⟩) (le_max_right 1 d))
    refine ⟨Q, hQw, hQp, le_trans hQs ?_⟩
    have hsz : 8 * D2 ^ 2 * (C1_abp.size + 10) + 8 * D2 * (abpScale (-1 : F) C0_abp).size ≤
        100 * (D2 ^ 2 * R2 * F2) := by
      have hRF : (r + 1) * Φ.size + 10 ≤ 5 * (R2 * F2) := by
        have hA : (r + 1) * Φ.size ≤ R2 * F2 := Nat.mul_le_mul (by omega) (by omega)
        have hB : 10 ≤ 4 * (R2 * F2) := by have := Nat.mul_le_mul hR2 hF2; omega
        omega
      have hDsq : D2 ≤ D2 ^ 2 := Nat.le_self_pow (by omega) D2
      have h1 : 8 * D2 ^ 2 * (C1_abp.size + 10) ≤ 40 * (D2 ^ 2 * R2 * F2) := by
        have hm := Nat.mul_le_mul_left (8 * D2 ^ 2) (le_trans (by omega : C1_abp.size + 10 ≤ (r + 1) * Φ.size + 10) hRF)
        have heq1 : 8 * D2 ^ 2 * (5 * (R2 * F2)) = 40 * (D2 ^ 2 * R2 * F2) := by
          rw [show (40 : Nat) = 8 * 5 by rfl]; ac_rfl
        rw [heq1] at hm; exact hm
      have h2 : 8 * D2 * (abpScale (-1 : F) C0_abp).size ≤ 40 * (D2 ^ 2 * R2 * F2) := by
        rw [hss]
        have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hDsq)
          (le_trans (by omega : C0_abp.size + 4 ≤ (r + 1) * Φ.size + 10) hRF)
        have heq1 : 8 * D2 ^ 2 * (5 * (R2 * F2)) = 40 * (D2 ^ 2 * R2 * F2) := by
          rw [show (40 : Nat) = 8 * 5 by rfl]; ac_rfl
        rw [heq1] at hm; exact hm
      omega
    have hbig : 100 ≤ R2 ^ 5 := le_trans (by decide : 100 ≤ 3 ^ 5) (Nat.pow_le_pow_left hR2 5)
    have hD_le : D2 ^ 2 ≤ D2 ^ 200 := Nat.pow_le_pow_right (by omega) (by omega)
    have hR_le : 100 * R2 ≤ R2 ^ 245 := by
      have h1 : 100 * R2 ≤ R2 ^ 5 * R2 := Nat.mul_le_mul_right R2 hbig
      have h2 : R2 ^ 5 * R2 = R2 ^ 6 := by rw [← pow_succ]
      rw [h2] at h1
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hF_le : F2 ≤ F2 ^ 35 := Nat.le_self_pow (by omega) F2
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul hD_le hR_le) hF_le
    have heq1 : D2 ^ 2 * (100 * R2) * F2 = 100 * (D2 ^ 2 * R2 * F2) := by ac_rfl
    rw [heq1] at hmul; exact le_trans hsz hmul
  -- Case 1: `r = 1` direct base case `p_0 = -([y^0] Φ) / ([y^1] Φ)`
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨h0w, h0s, h0p⟩ := abpYCoeff_spec 1 0 (by omega) Φ hΦ
    obtain ⟨h1w, h1s, h1p⟩ := abpYCoeff_spec 1 1 (by omega) Φ hΦ
    have hC1 : (abpYCoeff 1 1 Φ).toMvPoly = Cr := by
      rw [h1p, hf, finSuccEquivLast_prod_linear]; simp [elemSymm]
    have hC0 : (abpYCoeff 1 0 Φ).toMvPoly = - (Cr * p ⟨0, hr⟩) := by
      rw [h0p, hf, finSuccEquivLast_prod_linear]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_one]
      have hpc : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by decide
      rw [elemSymm, hpc, Finset.sum_singleton]; simp
    exact hBase1 (abpYCoeff 1 0 Φ) (abpYCoeff 1 1 Φ) h0w h1w h0s h1s hC1 hC0
  -- Case 2: `r ≥ 2`, so `minDeg (p 0) ≥ 1` and `p 0 ≠ 0` automatically
  · have hr2 : 2 ≤ r := by omega
    have hκ_pos : 1 ≤ minDeg (p ⟨0, hr⟩) := by
      have := hdom ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this); omega
    have hp0_nz : p ⟨0, hr⟩ ≠ 0 := by
      intro hz; have : minDeg (0 : MvPolynomial (Fin n) F) = 0 := by
        unfold minDeg; simp [homogComp_zero]
      rw [hz, this] at hκ_pos; omega
    -- Subcase 2a: All roots nonzero -> apply `jan10_thm1_all_nonzero` directly
    by_cases hall : ∀ k : Fin r, p k ≠ 0
    · let Ψ_raw : Fin (r + 1) → ABP F n := fun j => abpYCoeff r j.val Φ
      obtain ⟨Q, hQw, hQp, hQs⟩ := jan10_thm1_all_nonzero r hr Ψ_raw
        (fun j => (abpYCoeff_spec r j.val (Nat.le_of_lt_succ j.isLt) Φ hΦ).1)
        Cr hCr p
        (fun j => by rw [(abpYCoeff_spec r j.val (Nat.le_of_lt_succ j.isLt) Φ hΦ).2.2, hf,
          finSuccEquivLast_prod_linear]; simp only [Nat.le_of_lt_succ j.isLt, ↓reduceIte])
        hp_inj hall hκ_pos hdom d ((r + 1) * Φ.size) hd
        (fun j => (abpYCoeff_spec r j.val (Nat.le_of_lt_succ j.isLt) Φ hΦ).2.1)
      refine ⟨Q, hQw, hQp, le_trans hQs ?_⟩
      have h1 := Nat.mul_le_mul_left (D2 ^ 200 * R2 ^ 210) hRawBound
      have h2 : D2 ^ 200 * R2 ^ 210 * (R2 ^ 35 * F2 ^ 35) = D2 ^ 200 * R2 ^ 245 * F2 ^ 35 := by
        simpa only [show 210 + 35 = 245 by rfl] using pow_merge_mid D2 R2 F2 200 210 35
      rw [h2] at h1; exact h1
    -- Subcase 2b: Unique zero root `p k₀ = 0` (`k₀ ≠ 0`) -> strip `y`-factor by `y`-coefficient downshift
    · push Not at hall; rcases hall with ⟨k₀, hk₀⟩
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hr' : 1 ≤ r' := by omega
      have hk₀_ne : k₀ ≠ ⟨0, hr⟩ := fun h => hp0_nz (h ▸ hk₀)
      let p' : Fin r' → MvPolynomial (Fin n) F := fun j => p (k₀.succAbove j)
      have hp'0 : p' ⟨0, hr'⟩ = p ⟨0, hr⟩ := by
        dsimp [p']; congr 1
        rw [Fin.succAbove_of_castSucc_lt _ _ (by
          change (0 : Nat) < k₀.val; exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk₀_ne))]; rfl
      have hf_y : Φ.toMvPoly = MvPolynomial.X (Fin.last n) *
          (MvPolynomial.rename Fin.castSucc Cr *
            ∏ j : Fin r', (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc (p' j))) := by
        rw [hf, Fin.prod_univ_succAbove _ k₀, hk₀, map_zero, sub_zero]; ring
      have hcoeff_shift : ∀ j : Fin (r' + 1),
          (abpYCoeff (r' + 1) (j.val + 1) Φ).toMvPoly =
            Cr * ((-1 : MvPolynomial (Fin n) F) ^ (r' - j.val) * elemSymm r' p' (r' - j.val)) := fun j => by
        rw [(abpYCoeff_spec (r' + 1) (j.val + 1) (by omega) Φ hΦ).2.2, hf_y, map_mul,
          finSuccEquivLast_X_last, Polynomial.coeff_X_mul, finSuccEquivLast_prod_linear]
        simp only [Nat.le_of_lt_succ j.isLt, ↓reduceIte]
      by_cases hr'1 : r' = 1
      · subst hr'1
        have hC1 : (abpYCoeff 2 2 Φ).toMvPoly = Cr := by
          have := hcoeff_shift ⟨1, by omega⟩; simpa [elemSymm] using this
        have hC0 : (abpYCoeff 2 1 Φ).toMvPoly = - (Cr * p ⟨0, hr⟩) := by
          have h0 := hcoeff_shift ⟨0, by omega⟩
          have hpc : (Finset.univ : Finset (Fin 1)).powersetCard 1 = {Finset.univ} := by decide
          dsimp only [elemSymm] at h0
          rw [show 1 - (⟨0, by omega⟩ : Fin 2).val = 1 by rfl, hpc, Finset.sum_singleton] at h0
          have hp'0' : p' 0 = p ⟨0, hr⟩ := hp'0
          simpa [hp'0'] using h0
        exact hBase1 (abpYCoeff 2 1 Φ) (abpYCoeff 2 2 Φ)
          (abpYCoeff_spec 2 1 (by omega) Φ hΦ).1 (abpYCoeff_spec 2 2 (by omega) Φ hΦ).1
          (abpYCoeff_spec 2 1 (by omega) Φ hΦ).2.1 (abpYCoeff_spec 2 2 (by omega) Φ hΦ).2.1 hC1 hC0
      · let Ψ_raw : Fin (r' + 1) → ABP F n := fun j => abpYCoeff (r' + 1) (j.val + 1) Φ
        have hp'_inj : Function.Injective p' := hp_inj.comp k₀.succAbove_right_injective
        have hp'_nz : ∀ j : Fin r', p' j ≠ 0 := fun j hz =>
          Fin.succAbove_ne k₀ j (hp_inj (hz.trans hk₀.symm))
        have hdom' : ∀ i : Fin r', i ≠ ⟨0, hr'⟩ → (p' i).totalDegree < minDeg (p' ⟨0, hr'⟩) := fun i hi => by
          rw [hp'0]; refine hdom (k₀.succAbove i) fun h0 => hi ?_
          have h0' : k₀.succAbove ⟨0, hr'⟩ = ⟨0, hr⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by
              change (0 : Nat) < k₀.val; exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk₀_ne))]; rfl
          exact k₀.succAbove_right_injective (h0.trans h0'.symm)
        obtain ⟨Q, hQw, hQp, hQs⟩ := jan10_thm1_all_nonzero r' hr' Ψ_raw
          (fun j => (abpYCoeff_spec (r' + 1) (j.val + 1) (by omega) Φ hΦ).1)
          Cr hCr p' hcoeff_shift hp'_inj hp'_nz (hp'0.symm ▸ hκ_pos) hdom'
          d ((r' + 1 + 1) * Φ.size) (fun j => hd (k₀.succAbove j))
          (fun j => (abpYCoeff_spec (r' + 1) (j.val + 1) (by omega) Φ hΦ).2.1)
        refine ⟨Q, hQw, hQp.trans hp'0, le_trans hQs ?_⟩
        have hr_le : (r' + 2) ^ 210 ≤ R2 ^ 210 := Nat.pow_le_pow_left (by omega) 210
        have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left (D2 ^ 200) hr_le) hRawBound
        have h2 : D2 ^ 200 * R2 ^ 210 * (R2 ^ 35 * F2 ^ 35) = D2 ^ 200 * R2 ^ 245 * F2 ^ 35 := by
          simpa only [show 210 + 35 = 245 by rfl] using pow_merge_mid D2 R2 F2 200 210 35
        rw [h2] at h1; exact h1

/-- **`Theorem 1` `y`-Shift Generalization (`jan10_thm1_y_shifted_root`):**
When `p 0` has nonzero constant term `c = p 0 (0) ≠ 0` and the shifted root `q 0 = p 0 - C c`
is strictly degree-dominant over `q k = p k - C c`, shifting `y ← y + c` via `abpShift` recovers `p 0`. -/
theorem jan10_thm1_y_shifted_root {F : Type} [Field F] [CharZero F] {n : Nat}
    (r : Nat) (hr : 1 ≤ r) (Φ : ABP F (n + 1)) (hΦ : Φ.WellFormed = true)
    (Cr : MvPolynomial (Fin n) F) (hCr : Cr ≠ 0) (p : Fin r → MvPolynomial (Fin n) F)
    (hf : Φ.toMvPoly = MvPolynomial.rename Fin.castSucc Cr *
      ∏ k : Fin r, (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc (p k)))
    (hp_inj : Function.Injective p)
    (c : F) (hdom : ∀ i : Fin r, i ≠ ⟨0, hr⟩ →
      (p i - MvPolynomial.C c).totalDegree < minDeg (p ⟨0, hr⟩ - MvPolynomial.C c))
    (d : Nat) (hd : ∀ k : Fin r, (p k).totalDegree ≤ d) :
    ∃ Q : ABP F n, Q.WellFormed = true ∧ Q.toMvPoly = p ⟨0, hr⟩ ∧
      Q.size ≤ (max 1 d + 2) ^ 200 * (r + 2) ^ 245 * (2 * Φ.size + n + 2) ^ 35 + 9 := by
  let a : Fin (n + 1) → F := Pi.single (Fin.last n) c
  let Φ' := abpShift a Φ
  obtain ⟨hΦ'w, _, hΦ's, hΦ'p⟩ := abpShift_spec a Φ hΦ
  let q : Fin r → MvPolynomial (Fin n) F := fun k => p k - MvPolynomial.C c
  have hsh_ren : ∀ g : MvPolynomial (Fin n) F, shiftPoly a (MvPolynomial.rename Fin.castSucc g) =
      MvPolynomial.rename Fin.castSucc g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C r0 => simp [shiftPoly, shiftPolyHom]
    | add p1 p2 h1 h2 => rw [map_add, shiftPoly_add, h1, h2]
    | mul_X p1 i h1 =>
        rw [map_mul, MvPolynomial.rename_X, shiftPoly_mul, h1]; congr 1
        simp [shiftPoly, shiftPolyHom, a, Pi.single_eq_of_ne (Fin.castSucc_ne_last i)]
  have hf' : Φ'.toMvPoly = MvPolynomial.rename Fin.castSucc Cr *
      ∏ k : Fin r, (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc (q k)) := by
    rw [hΦ'p, hf, shiftPoly_mul, hsh_ren]; congr 1
    change shiftPolyHom a _ = _; rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub]
    change shiftPoly a (MvPolynomial.X (Fin.last n)) - shiftPoly a (MvPolynomial.rename Fin.castSucc (p k)) = _
    rw [hsh_ren, show shiftPoly a (MvPolynomial.X (Fin.last n)) =
        MvPolynomial.X (Fin.last n) + MvPolynomial.C c by simp [shiftPoly, shiftPolyHom, a]]
    simp [q, map_sub, map_C]; ring
  have hq_inj : Function.Injective q := fun i j h => hp_inj (sub_left_inj.mp h)
  have hq_deg : ∀ k : Fin r, (q k).totalDegree ≤ d := fun k => by
    dsimp [q]; rw [sub_eq_add_neg]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hd k) (by
      rw [show - MvPolynomial.C c = MvPolynomial.C (-c) by simp, MvPolynomial.totalDegree_C]; omega))
  obtain ⟨Q0, hQ0w, hQ0p, hQ0s⟩ :=
    jan10_thm1_abp_degree_dominant_root r hr Φ' hΦ'w Cr hCr q hf' hq_inj hdom d hq_deg
  obtain ⟨hCw, hCs, hCp⟩ := abpConst_spec n c
  obtain ⟨hAw, hAs, hAp⟩ := abpAdd_spec Q0 (abpConst n c) hQ0w hCw
  refine ⟨abpAdd Q0 (abpConst n c), hAw, by rw [hAp, hQ0p, hCp]; dsimp [q]; ring, ?_⟩
  rw [hAs, hCs]
  have hpow : (Φ'.size + n + 2) ^ 35 ≤ (2 * Φ.size + n + 2) ^ 35 :=
    Nat.pow_le_pow_left (by dsimp only [Φ']; omega) 35
  have h1 := Nat.mul_le_mul_left ((max 1 d + 2) ^ 200 * (r + 2) ^ 245) hpow
  omega

private theorem abp_cast_spec {F : Type} [CommRing F] {m k : Nat} (h : m = k) (A : ABP F m) :
    (cast (congrArg (ABP F) h) A).WellFormed = A.WellFormed ∧
    (cast (congrArg (ABP F) h) A).size = A.size ∧
    (cast (congrArg (ABP F) h) A).toMvPoly =
      cast (congrArg (fun d => MvPolynomial (Fin d) F) h) A.toMvPoly := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- **`Corollary` (`InVBP` Closure under Degree-Dominant Roots, `jan10_cor1_vbp_closed_under_degree_dominant_roots`):**
If `F_fam ∈ VBP` splits over `y` as `C_r(X) ∏ (y - p_k(X))` with polynomially bounded `y`-degree `r(n)`
and root degrees `d(n)`, and `P.poly n = p_0(X)` is strictly degree-dominant among the roots, then `P ∈ VBP`. -/
theorem jan10_cor1_vbp_closed_under_degree_dominant_roots {F : Type} [Field F] [CharZero F]
    (P F_fam : PolyFamily F) (hVBP : InVBP F F_fam)
    (hvars : ∀ n, F_fam.numVars n = P.numVars n + 1)
    (r d : Nat → Nat) (hr_pos : ∀ n, 1 ≤ r n) (hr_poly : IsPolyBounded r) (hd_poly : IsPolyBounded d)
    (hsplit : ∀ n : Nat, ∃ (Cr : MvPolynomial (Fin (P.numVars n)) F)
        (roots : Fin (r n) → MvPolynomial (Fin (P.numVars n)) F),
      Cr ≠ 0 ∧ Function.Injective roots ∧
      roots ⟨0, hr_pos n⟩ = P.evalHom MvPolynomial.C n MvPolynomial.X ∧
      (∀ i : Fin (r n), i ≠ ⟨0, hr_pos n⟩ → (roots i).totalDegree < minDeg (roots ⟨0, hr_pos n⟩)) ∧
      (∀ k : Fin (r n), (roots k).totalDegree ≤ d n) ∧
      (cast (congrArg (fun m => MvPolynomial (Fin m) F) (hvars n))
        (F_fam.evalHom MvPolynomial.C n MvPolynomial.X)) =
        MvPolynomial.rename Fin.castSucc Cr *
          ∏ k : Fin (r n), (MvPolynomial.X (Fin.last (P.numVars n)) - MvPolynomial.rename Fin.castSucc (roots k))) :
    InVBP F P := by
  obtain ⟨hFv_poly, A_fam, cA, kA, hAwf, hAsz, hAev⟩ := hVBP
  obtain ⟨cV, kV, hV⟩ := hFv_poly; obtain ⟨cr, kr, hrB⟩ := hr_poly; obtain ⟨cd, kd, hdB⟩ := hd_poly
  have hPv_poly : IsPolyBounded P.numVars := ⟨cV, kV, fun n => by have := hV n; have := hvars n; omega⟩
  have hex : ∀ n : Nat, ∃ Q : ABP F (P.numVars n), Q.WellFormed = true ∧
      Q.size ≤ (max 1 (d n) + 2) ^ 200 * (r n + 2) ^ 245 * ((A_fam n).size + P.numVars n + 2) ^ 35 ∧
      Q.toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X := fun n => by
    obtain ⟨Cr, roots, hCr, hinj, hroot0, hdom, hdeg, hfeq⟩ := hsplit n
    let Φ : ABP F (P.numVars n + 1) := cast (congrArg (ABP F) (hvars n)) (A_fam n)
    obtain ⟨hΦwf_eq, hΦsz, hΦp_eq⟩ := abp_cast_spec (hvars n) (A_fam n)
    have hΦwf : Φ.WellFormed = true := hΦwf_eq.trans (hAwf n)
    have hΦp : Φ.toMvPoly = MvPolynomial.rename Fin.castSucc Cr *
        ∏ k : Fin (r n), (MvPolynomial.X (Fin.last (P.numVars n)) - MvPolynomial.rename Fin.castSucc (roots k)) := by
      rw [← hfeq]; change (cast (congrArg (ABP F) (hvars n)) (A_fam n)).toMvPoly = _
      rw [hΦp_eq]; congr 1; exact hAev MvPolynomial.C n MvPolynomial.X
    obtain ⟨Q, hQw, hQp, hQs⟩ :=
      jan10_thm1_abp_degree_dominant_root (r n) (hr_pos n) Φ hΦwf Cr hCr roots hΦp hinj hdom (d n) hdeg
    exact ⟨Q, hQw, hΦsz ▸ hQs, hQp.trans hroot0⟩
  choose Q_fam hQwf hQsz hQp using hex
  let kAV := max kA kV
  refine ⟨hPv_poly, Q_fam, (cd + 3) ^ 200 * (cr + 2) ^ 245 * (cA + cV + 2) ^ 35,
    200 * kd + 245 * kr + 35 * kAV, hQwf, fun n => ?_, fun {S} _ ι n x => ?_⟩
  · have h1 : max 1 (d n) + 2 ≤ (cd + 3) * (n + 2) ^ kd := by
      have hdn := hdB n; have hp : 1 ≤ (n + 2) ^ kd := Nat.one_le_pow _ _ (by omega)
      have heq : (cd + 3) * (n + 2) ^ kd = cd * (n + 2) ^ kd + 3 * (n + 2) ^ kd := by ring
      omega
    have h2 : r n + 2 ≤ (cr + 2) * (n + 2) ^ kr := by
      have hrn := hrB n; have hp : 1 ≤ (n + 2) ^ kr := Nat.one_le_pow _ _ (by omega)
      have heq : (cr + 2) * (n + 2) ^ kr = cr * (n + 2) ^ kr + 2 * (n + 2) ^ kr := by ring
      omega
    have h3 : (A_fam n).size + P.numVars n + 2 ≤ (cA + cV + 2) * (n + 2) ^ kAV := by
      have hA1 : (A_fam n).size ≤ cA * (n + 2) ^ kAV :=
        le_trans (hAsz n) (Nat.mul_le_mul_left cA (Nat.pow_le_pow_right (by omega) (le_max_left kA kV)))
      have hV1 : P.numVars n ≤ cV * (n + 2) ^ kAV :=
        le_trans (by have := hV n; have := hvars n; omega)
          (Nat.mul_le_mul_left cV (Nat.pow_le_pow_right (by omega) (le_max_right kA kV)))
      have hp : 1 ≤ (n + 2) ^ kAV := Nat.one_le_pow _ _ (by omega)
      have heq : (cA + cV + 2) * (n + 2) ^ kAV =
          cA * (n + 2) ^ kAV + cV * (n + 2) ^ kAV + 2 * (n + 2) ^ kAV := by ring
      omega
    calc (Q_fam n).size
        ≤ (max 1 (d n) + 2) ^ 200 * (r n + 2) ^ 245 * ((A_fam n).size + P.numVars n + 2) ^ 35 := hQsz n
      _ ≤ ((cd + 3) * (n + 2) ^ kd) ^ 200 * ((cr + 2) * (n + 2) ^ kr) ^ 245 *
            ((cA + cV + 2) * (n + 2) ^ kAV) ^ 35 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h1 200) (Nat.pow_le_pow_left h2 245))
            (Nat.pow_le_pow_left h3 35)
      _ = (cd + 3) ^ 200 * (cr + 2) ^ 245 * (cA + cV + 2) ^ 35 *
            (n + 2) ^ (200 * kd + 245 * kr + 35 * kAV) :=
          pow_triple_poly_merge (cd + 3) (cr + 2) (cA + cV + 2) (n + 2) 200 245 35 kd kr kAV
  · rw [← abp_eval₂Hom_toMvPoly (Q_fam n) (hQwf n) ι x, hQp n]
    have hmap := P.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) n MvPolynomial.X
    have hcomp : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by ext c; simp
    have hX : (fun v => MvPolynomial.eval₂Hom ι x (MvPolynomial.X v)) = x := by funext v; simp
    rw [hcomp, hX] at hmap; exact hmap

/-- **Equal-Degree Non-Isolation Sharpness Witness (`jan10_equal_degree_non_isolation_witness`):**
For `p_0 = X_0` and `p_1 = -X_0` over `[Field F] [CharZero F]`, `minDeg(p_0) = deg(p_1) = 1`
(violating strict degree dominance), and at every power `e : Nat`, `p_0^e` and `p_1^e` share
exact homogeneous degree `e` so upper-tail slicing at `κ * e = e` retains BOTH terms identically. -/
theorem jan10_equal_degree_non_isolation_witness {F : Type} [Field F] [CharZero F] :
    let p₀ : MvPolynomial (Fin 1) F := MvPolynomial.X 0
    let p₁ : MvPolynomial (Fin 1) F := - MvPolynomial.X 0
    p₀ ≠ p₁ ∧ minDeg p₀ = 1 ∧ p₁.totalDegree = 1 ∧
    ∀ e : Nat,
      (p₀ ^ e - ∑ j ∈ Finset.range (minDeg p₀ * e), homogComp j (p₀ ^ e)) = p₀ ^ e ∧
      (p₁ ^ e - ∑ j ∈ Finset.range (minDeg p₀ * e), homogComp j (p₁ ^ e)) = p₁ ^ e ∧
      p₁ ^ e ≠ 0 := by
  intro p₀ p₁
  have hXne : p₀ ≠ 0 := MvPolynomial.X_ne_zero 0
  have hne : p₀ ≠ p₁ := fun h => by
    have h2 : MvPolynomial.C (2 : F) * p₀ = 0 := by
      have : p₀ + p₀ = 0 := by rw [← sub_neg_eq_add]; exact sub_eq_zero.mpr h
      simpa [two_mul] using this
    have hc2 : MvPolynomial.C (2 : F) ≠ (0 : MvPolynomial (Fin 1) F) := by
      intro hz; have := congrArg (fun q : MvPolynomial (Fin 1) F => q.coeff 0) hz; simp at this
    exact mul_ne_zero hc2 hXne h2
  have hmd0 : minDeg p₀ = 1 := by
    have h0 : homogComp 0 p₀ = 0 := by dsimp [p₀]; rw [homogComp_X]; simp
    have h1 : homogComp 1 p₀ ≠ 0 := by dsimp [p₀]; rw [homogComp_X]; simp [hXne]
    obtain ⟨hm1, hm0⟩ := minDeg_spec hXne
    by_contra hneq; rcases lt_trichotomy (minDeg p₀) 1 with h | h | h
    · have : minDeg p₀ = 0 := by omega
      rw [this] at hm1; exact hm1 h0
    · exact hneq h
    · exact h1 (hm0 1 h)
  have hmd1 : minDeg p₁ = 1 := by
    have h1 : p₁ = MvPolynomial.C (-1 : F) * p₀ := by dsimp [p₀, p₁]; simp
    have hne1 : p₁ ≠ 0 := neg_ne_zero.mpr hXne
    have h0 : homogComp 0 p₁ = 0 := by
      rw [h1, homogComp_C_mul, show homogComp 0 p₀ = 0 by simp [p₀, homogComp_X], mul_zero]
    have h1' : homogComp 1 p₁ ≠ 0 := by
      rw [h1, homogComp_C_mul, show homogComp 1 p₀ = p₀ by simp [p₀, homogComp_X], ← h1]; exact hne1
    obtain ⟨hm1, hm0⟩ := minDeg_spec hne1
    by_contra hneq; rcases lt_trichotomy (minDeg p₁) 1 with h | h | h
    · have : minDeg p₁ = 0 := by omega
      rw [this] at hm1; exact hm1 h0
    · exact hneq h
    · exact h1' (hm0 1 h)
  have hd1 : p₁.totalDegree = 1 := by
    have hle : p₁.totalDegree ≤ 1 := by
      rw [show p₁ = MvPolynomial.C (-1 : F) * p₀ by simp [p₀, p₁]]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [p₀])
    have hge : 1 ≤ p₁.totalDegree := by
      by_contra hlt
      have hz : homogComp 1 p₁ = 0 := homogComp_eq_zero_of_totalDegree_lt (k := 1) (p := p₁) (by omega)
      have hz' : homogComp (minDeg p₁) p₁ = 0 := by rw [hmd1]; exact hz
      exact (minDeg_spec (neg_ne_zero.mpr hXne)).1 hz'
    omega
  refine ⟨hne, hmd0, hd1, fun e => ⟨?_, ?_, pow_ne_zero e (neg_ne_zero.mpr hXne)⟩⟩
  · refine upperTail_eq_self_of_lt_zero fun j hj => ?_
    have := (minDeg_spec (pow_ne_zero e hXne)).2 j
    rw [minDeg_pow hXne, hmd0] at this; rw [hmd0] at hj; exact this (by omega)
  · refine upperTail_eq_self_of_lt_zero fun j hj => ?_
    have hne1 := neg_ne_zero.mpr hXne
    have := (minDeg_spec (pow_ne_zero e hne1)).2 j
    rw [minDeg_pow hne1, hmd1] at this; rw [hmd0] at hj; exact this (by omega)

end MainTheoremAndVBPClosure

end PNP.Jan10ABPPowerIterationRootTheorem
