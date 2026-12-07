/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CanonicalGraphWidthFamilies
import PNP.MonotoneAlgebraicCore

/-!
# Monotone Homomorphism Hierarchy (`KPR '22/'23`: `mVF ⊊ mVBP ⊊ mVP`)

This module formalizes the monotone algebraic complexity hierarchy and homomorphism polynomial
separations of Komarath, Pandey, and Rahul (*Algorithmica* 2023,
`doi:10.1007/s00453-023-01108-0`, `arXiv:2011.04778`):

1. **Monotone Algebraic Complexity Classes (`Section 1`):**
   - Formalizes monotone algebraic formulas (`MonoAlgFormula N`, class `InMVF`) and monotone
     topological Algebraic Branching Programs (`MonoABP N`, class `InMVBP`), together with
     constructive linear-size embeddings `imvf_subset_imvbp` (`mVF ⊆ mVBP`), `imvbp_subset_imvp`
     (`mVBP ⊆ mVP`), and `mvp_subset_vp` (`mVP ⊆ VP` from `PNP.MonotoneAlgebraicCore`).
2. **Pattern Graph Decomposition Widths & Finite Witness Catalog (`Section 2`):**
   - Formalizes pattern graphs (`PatternGraph`), path decompositions (`PathDecomp`, `pw`),
     elimination trees (`ElimTree`, `td`), path graphs `P_1..P_8` (`td(P_m) = ⌊log_2 m⌋ + 1`),
     and Scheffler complete ternary trees `T_0..T_3` (`tw ≤ 1`, `pw(T_h) ≥ h`), certified via
     choice-free `decide` witnesses together with the general `ternaryTree_edgeSweep_bottleneck`
     theorem for all heights `h`.
3. **Strict Monotone Separations `mVF ⊊ mVBP ⊊ mVP` (`Section 3`):**
   - **`mVF ⊊ mVBP`:** Formalizes layered path homomorphism polynomials `lhomPathFamily`
     (`LHom_{P_{n+1}, n+2}`), proves `lhomPathFamily_inMVBP`, and proves `lhomPathFamily_not_inMVF`
     via the constructive `n^{⌊log_2(n+1)⌋}` monotone formula lower bound
     `monoFormula_lhom_lower_bound`.
   - **`mVBP ⊊ mVP`:** Formalizes layered ternary-tree homomorphism polynomials
     `lhomTernaryTreeFamily` (`LHom_{T_3(h(n)), n+2}`), proves `lhomTernaryTreeFamily_inMVP` via
     bottom-up tree DP, and proves `lhomTernaryTreeFamily_not_inMVBP` via the `T_3(h)` edge-sweep
     bottleneck and ABP walk decomposition.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.MonotoneHomomorphismHierarchyCore

open scoped BigOperators
open PNP.MonotoneAlgebraicCore

/-! ## Section 1: Monotone Algebraic Formulas (`mVF`) & Monotone ABPs (`mVBP`) -/

/-- Monotone algebraic formula tree over `N` variables with non-negative `Nat` constants. -/
inductive MonoAlgFormula (N : Nat) where
  | constNat (c : Nat)
  | var (i : Fin N)
  | add (a b : MonoAlgFormula N)
  | mul (a b : MonoAlgFormula N)
  deriving DecidableEq, Repr

/-- Node count of a `MonoAlgFormula N`. -/
def MonoAlgFormula.size {N : Nat} : MonoAlgFormula N → Nat
  | .constNat _ => 1
  | .var _ => 1
  | .add a b => 1 + a.size + b.size
  | .mul a b => 1 + a.size + b.size

/-- Evaluate a `MonoAlgFormula N` on `x : Fin N → S` in any commutative semiring `S`. -/
def MonoAlgFormula.eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) : MonoAlgFormula N → S
  | .constNat c => (c : S)
  | .var i => x i
  | .add a b => a.eval x + b.eval x
  | .mul a b => a.eval x * b.eval x

/-- Formal non-negative polynomial `MonoFormalPoly N` computed by a `MonoAlgFormula N`. -/
def MonoAlgFormula.formalPoly {N : Nat} : MonoAlgFormula N → MonoFormalPoly N
  | .constNat c => MonoFormalPoly.constPoly c
  | .var i => MonoFormalPoly.varPoly i
  | .add a b => MonoFormalPoly.addPoly a.formalPoly b.formalPoly
  | .mul a b => MonoFormalPoly.mulPoly a.formalPoly b.formalPoly

/-- Every `MonoAlgFormula N` produces a valid zero-cancellation-free `MonoFormalPoly N`. -/
theorem MonoAlgFormula.formalPoly_valid {N : Nat} :
    ∀ Φ : MonoAlgFormula N, Φ.formalPoly.Valid
  | .constNat c => MonoFormalPoly.valid_const c
  | .var i => MonoFormalPoly.valid_var i
  | .add a b => MonoFormalPoly.valid_add a.formalPoly_valid b.formalPoly_valid
  | .mul a b => MonoFormalPoly.valid_mul a.formalPoly_valid b.formalPoly_valid

/-- Formal polynomial evaluation agrees identically with `MonoAlgFormula.eval`. -/
theorem MonoAlgFormula.formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) : ∀ Φ : MonoAlgFormula N, Φ.formalPoly.eval x = Φ.eval x
  | .constNat c => MonoFormalPoly.eval_const c x
  | .var i => MonoFormalPoly.eval_var i x
  | .add a b => by
      dsimp only [MonoAlgFormula.formalPoly, MonoAlgFormula.eval]
      rw [MonoFormalPoly.eval_add a.formalPoly_valid b.formalPoly_valid,
        a.formalPoly_eval, b.formalPoly_eval]
  | .mul a b => by
      dsimp only [MonoAlgFormula.formalPoly, MonoAlgFormula.eval]
      rw [MonoFormalPoly.eval_mul, a.formalPoly_eval, b.formalPoly_eval]

/-- Monotone algebraic formula complexity class `mVF` (`InMVF`). -/
def InMVF (F : PolyFamily) : Prop :=
  IsPolyBounded F.numVars ∧
    IsPolyBounded F.degree ∧
    ∃ Φ : (n : Nat) → MonoAlgFormula (F.numVars n),
      IsPolyBounded (fun n => (Φ n).size) ∧
      ∀ (n : Nat) (x : Fin (F.numVars n) → Int), (Φ n).eval x = F.eval n x

/-- Edge label in a monotone Algebraic Branching Program `MonoABP N`. -/
inductive MonoABPLabel (N : Nat) where
  | constNat (c : Nat)
  | var (i : Fin N)
  | scaleVar (c : Nat) (i : Fin N)
  deriving DecidableEq, Repr

/-- Evaluate a `MonoABPLabel N` in any commutative semiring `S`. -/
def MonoABPLabel.eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) : MonoABPLabel N → S
  | .constNat c => (c : S)
  | .var i => x i
  | .scaleVar c i => (c : S) * x i

/-- Convert a `MonoABPLabel N` into its formal polynomial `MonoFormalPoly N`. -/
def MonoABPLabel.formalPoly {N : Nat} : MonoABPLabel N → MonoFormalPoly N
  | .constNat c => MonoFormalPoly.constPoly c
  | .var i => MonoFormalPoly.varPoly i
  | .scaleVar c i => MonoFormalPoly.mulPoly (MonoFormalPoly.constPoly c) (MonoFormalPoly.varPoly i)

private theorem MonoABPLabel.formalPoly_valid {N : Nat} (lbl : MonoABPLabel N) :
    lbl.formalPoly.Valid := by
  cases lbl with
  | constNat c => exact MonoFormalPoly.valid_const c
  | var i => exact MonoFormalPoly.valid_var i
  | scaleVar c i =>
      exact MonoFormalPoly.valid_mul (MonoFormalPoly.valid_const c) (MonoFormalPoly.valid_var i)

private theorem MonoABPLabel.formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (lbl : MonoABPLabel N) :
    lbl.formalPoly.eval x = lbl.eval x := by
  cases lbl with
  | constNat c => exact MonoFormalPoly.eval_const c x
  | var i => exact MonoFormalPoly.eval_var i x
  | scaleVar c i =>
      dsimp only [MonoABPLabel.formalPoly, MonoABPLabel.eval]
      rw [MonoFormalPoly.eval_mul, MonoFormalPoly.eval_const, MonoFormalPoly.eval_var]

/-- Directed topological edge in a monotone ABP `MonoABP N`. -/
structure MonoABPEdge (N : Nat) where
  u : Nat
  v : Nat
  label : MonoABPLabel N
  deriving DecidableEq, Repr

/-- Topological DAG-ordered monotone Algebraic Branching Program (`MonoABP N`) from source `0`
to sink `numVerts - 1`. -/
structure MonoABP (N : Nat) where
  numVerts : Nat
  hV : 2 ≤ numVerts
  edges : List (MonoABPEdge N)
  wf : ∀ e ∈ edges, e.u < e.v ∧ e.v < numVerts

/-- Total vertex + edge size of a `MonoABP N`. -/
def MonoABP.size {N : Nat} (A : MonoABP N) : Nat :=
  A.numVerts + A.edges.length

/-- Evaluate the sum of weights of paths from vertex `0` to vertex `v` in `edges` by recursion on `v`. -/
def monoABPEvalVert {N : Nat} {S : Type*} [CommSemiring S]
    (edges : List (MonoABPEdge N)) (x : Fin N → S) : Nat → S
  | 0 => 1
  | v + 1 =>
      (edges.map fun e =>
        if e.v = v + 1 ∧ e.u < v + 1 then
          monoABPEvalVert edges x e.u * e.label.eval x
        else 0).sum

/-- Evaluate a `MonoABP N` from source `0` to sink `A.numVerts - 1`. -/
def MonoABP.eval {N : Nat} {S : Type*} [CommSemiring S]
    (A : MonoABP N) (x : Fin N → S) : S :=
  monoABPEvalVert A.edges x (A.numVerts - 1)

/-- Monotone Algebraic Branching Program complexity class `mVBP` (`InMVBP`). -/
def InMVBP (F : PolyFamily) : Prop :=
  IsPolyBounded F.numVars ∧
    IsPolyBounded F.degree ∧
    ∃ A : (n : Nat) → MonoABP (F.numVars n),
      IsPolyBounded (fun n => (A n).size) ∧
      ∀ (n : Nat) (x : Fin (F.numVars n) → Int), (A n).eval x = F.eval n x

private theorem monoABPEvalVert_eq_of_lt {N : Nat} {S : Type*} [CommSemiring S]
    (e₁ e₂ : List (MonoABPEdge N)) (x : Fin N → S) (bound : Nat)
    (h₂ : ∀ e ∈ e₂, bound < e.v) :
    ∀ v : Nat, v ≤ bound → monoABPEvalVert (e₁ ++ e₂) x v = monoABPEvalVert e₁ x v
  | 0, _ => by rw [monoABPEvalVert, monoABPEvalVert]
  | v + 1, hv => by
      rw [monoABPEvalVert, monoABPEvalVert, List.map_append, List.sum_append]
      have hzero : (e₂.map fun e =>
          if e.v = v + 1 ∧ e.u < v + 1 then
            monoABPEvalVert (e₁ ++ e₂) x e.u * e.label.eval x
          else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro s hs
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        have hlt := h₂ e he
        have hne : e.v ≠ v + 1 := by omega
        simp [hne]
      rw [hzero, add_zero]
      congr 1
      apply List.map_congr_left
      intro e _
      by_cases hc : e.v = v + 1 ∧ e.u < v + 1
      · rw [ite_eq_left hc, ite_eq_left hc,
          monoABPEvalVert_eq_of_lt e₁ e₂ x bound h₂ e.u (by omega)]
      · rw [ite_eq_right hc, ite_eq_right hc]

private theorem monoABPEvalVert_add_left_zero {N : Nat} {S : Type*} [CommSemiring S]
    (e₁ e₂ : List (MonoABPEdge N)) (x : Fin N → S) (offset : Nat)
    (h₁ : ∀ e ∈ e₁, e.v ≤ offset) (h₂ : ∀ e ∈ e₂, offset < e.v ∧ offset ≤ e.u) :
    ∀ w : Nat,
      monoABPEvalVert (e₁ ++ e₂) x (offset + w) =
        monoABPEvalVert e₁ x offset * monoABPEvalVert (e₂.map fun e =>
          ⟨e.u - offset, e.v - offset, e.label⟩) x w
  | 0 => by
      rw [Nat.add_zero, monoABPEvalVert, mul_one]
      have hdrop : ∀ e ∈ e₂, offset < e.v := fun e he => (h₂ e he).1
      exact monoABPEvalVert_eq_of_lt e₁ e₂ x offset hdrop offset le_rfl
  | w + 1 => by
      have hsum_add : ∀ (l : List (MonoABPEdge N)) (c : S) (f : MonoABPEdge N → S),
          c * (l.map f).sum = (l.map fun e => c * f e).sum := by
        intro l c f
        induction l with
        | nil => simp
        | cons hd tl ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, ih]
      have hhead_zero : (e₁.map fun e =>
          if e.v = offset + w + 1 ∧ e.u < offset + w + 1 then
            monoABPEvalVert (e₁ ++ e₂) x e.u * e.label.eval x
          else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro s hs
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        have hle := h₁ e he
        have hne : e.v ≠ offset + w + 1 := by omega
        simp [hne]
      change monoABPEvalVert (e₁ ++ e₂) x (offset + w + 1) = _
      rw [monoABPEvalVert, List.map_append, List.sum_append, hhead_zero, zero_add]
      conv_rhs => rw [monoABPEvalVert]
      rw [List.map_map, hsum_add]
      congr 1
      apply List.map_congr_left
      intro e he
      have hbounds := h₂ e he
      dsimp only [Function.comp_def]
      by_cases hc : e.v = offset + w + 1 ∧ e.u < offset + w + 1
      · have hc' : e.v - offset = w + 1 ∧ e.u - offset < w + 1 := by omega
        rw [ite_eq_left hc, ite_eq_left hc']
        have hu_eq : offset + (e.u - offset) = e.u := by omega
        have hev := monoABPEvalVert_add_left_zero e₁ e₂ x offset h₁ h₂ (e.u - offset)
        rw [hu_eq] at hev
        rw [hev, mul_assoc]
      · have hc' : ¬ (e.v - offset = w + 1 ∧ e.u - offset < w + 1) := by omega
        rw [ite_eq_right hc, ite_eq_right hc', mul_zero]

private def shiftABPEdge {N : Nat} (δ : Nat) (e : MonoABPEdge N) : MonoABPEdge N :=
  ⟨e.u + δ, e.v + δ, e.label⟩

/-- Atomic constant-`c` monotone ABP of `2` vertices and `1` edge. -/
def MonoABP.constNat {N : Nat} (c : Nat) : MonoABP N where
  numVerts := 2
  hV := le_rfl
  edges := [⟨0, 1, .constNat c⟩]
  wf := by
    intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨Nat.zero_lt_one, by dsimp; omega⟩

private theorem MonoABP.constNat_eval {N : Nat} {S : Type*} [CommSemiring S]
    (c : Nat) (x : Fin N → S) : (MonoABP.constNat (N := N) c).eval x = (c : S) := by
  dsimp only [MonoABP.eval, MonoABP.constNat]
  rw [show (2 - 1 : Nat) = 0 + 1 from rfl, monoABPEvalVert]
  simp [MonoABPLabel.eval, monoABPEvalVert]

/-- Atomic variable-`x_i` monotone ABP of `2` vertices and `1` edge. -/
def MonoABP.var {N : Nat} (i : Fin N) : MonoABP N where
  numVerts := 2
  hV := le_rfl
  edges := [⟨0, 1, .var i⟩]
  wf := by
    intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨Nat.zero_lt_one, by dsimp; omega⟩

private theorem MonoABP.var_eval {N : Nat} {S : Type*} [CommSemiring S]
    (i : Fin N) (x : Fin N → S) : (MonoABP.var i).eval x = x i := by
  dsimp only [MonoABP.eval, MonoABP.var]
  rw [show (2 - 1 : Nat) = 0 + 1 from rfl, monoABPEvalVert]
  simp [MonoABPLabel.eval, monoABPEvalVert]

/-- Series concatenation of two monotone ABPs (zero extra edges). -/
def MonoABP.mul {N : Nat} (A B : MonoABP N) : MonoABP N where
  numVerts := A.numVerts + B.numVerts - 1
  hV := by have := A.hV; have := B.hV; omega
  edges := A.edges ++ B.edges.map (shiftABPEdge (A.numVerts - 1))
  wf := by
    intro e he
    have hA := A.hV
    have hB := B.hV
    rcases List.mem_append.mp he with heA | heB
    · have := A.wf e heA; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp heB
      have := B.wf e' he'
      dsimp only [shiftABPEdge]
      omega

private theorem MonoABP.mul_eval {N : Nat} {S : Type*} [CommSemiring S]
    (A B : MonoABP N) (x : Fin N → S) :
    (A.mul B).eval x = A.eval x * B.eval x := by
  have hA := A.hV
  have hB := B.hV
  dsimp only [MonoABP.eval, MonoABP.mul]
  have hsink : A.numVerts + B.numVerts - 1 - 1 = (A.numVerts - 1) + (B.numVerts - 1) := by omega
  rw [hsink]
  have h₁ : ∀ e ∈ A.edges, e.v ≤ A.numVerts - 1 := by
    intro e he; have := A.wf e he; omega
  have h₂ : ∀ e ∈ B.edges.map (shiftABPEdge (A.numVerts - 1)),
      A.numVerts - 1 < e.v ∧ A.numVerts - 1 ≤ e.u := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have := B.wf e' he'
    dsimp only [shiftABPEdge]
    omega
  rw [monoABPEvalVert_add_left_zero A.edges _ x (A.numVerts - 1) h₁ h₂ (B.numVerts - 1)]
  congr 2
  rw [List.map_map]
  have hmap : B.edges.map ((fun e => (⟨e.u - (A.numVerts - 1),
      e.v - (A.numVerts - 1), e.label⟩ : MonoABPEdge N)) ∘
      shiftABPEdge (A.numVerts - 1)) = B.edges := by
    induction B.edges with
    | nil => rfl
    | cons hd tl ih =>
        rw [List.map_cons]
        refine congrArg₂ List.cons ?_ ih
        cases hd
        simp [shiftABPEdge]
  rw [hmap]

private theorem sum_map_zero_of_ne {N : Nat} {S : Type*} [CommSemiring S]
    (es : List (MonoABPEdge N)) (f : MonoABPEdge N → S) (tgt : Nat)
    (h : ∀ e ∈ es, e.v ≠ tgt) :
    (es.map fun e => if e.v = tgt ∧ e.u < tgt then f e else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  simp [h e he]

/-- Parallel direct-sum of two monotone ABPs (`4` bridge edges). -/
def MonoABP.add {N : Nat} (A B : MonoABP N) : MonoABP N where
  numVerts := 2 + A.numVerts + B.numVerts
  hV := by omega
  edges :=
    [⟨0, 1, .constNat 1⟩, ⟨0, 1 + A.numVerts, .constNat 1⟩,
     ⟨A.numVerts, 1 + A.numVerts + B.numVerts, .constNat 1⟩,
     ⟨A.numVerts + B.numVerts, 1 + A.numVerts + B.numVerts, .constNat 1⟩] ++
    A.edges.map (shiftABPEdge 1) ++ B.edges.map (shiftABPEdge (1 + A.numVerts))
  wf := by
    intro e he
    have hA := A.hV
    have hB := B.hV
    rcases List.mem_append.mp he with he1 | heB
    · rcases List.mem_append.mp he1 with heBr | heA
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at heBr
        rcases heBr with rfl | rfl | rfl | rfl <;> (dsimp; omega)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp heA
        have := A.wf e' he'; dsimp only [shiftABPEdge]; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp heB
      have := B.wf e' he'; dsimp only [shiftABPEdge]; omega

private theorem MonoABP.add_eval {N : Nat} {S : Type*} [CommSemiring S]
    (A B : MonoABP N) (x : Fin N → S) :
    (A.add B).eval x = A.eval x + B.eval x := by
  have hA := A.hV
  have hB := B.hV
  let bridges : List (MonoABPEdge N) :=
    [⟨0, 1, .constNat 1⟩, ⟨0, 1 + A.numVerts, .constNat 1⟩,
     ⟨A.numVerts, 1 + A.numVerts + B.numVerts, .constNat 1⟩,
     ⟨A.numVerts + B.numVerts, 1 + A.numVerts + B.numVerts, .constNat 1⟩]
  let A' := A.edges.map (shiftABPEdge 1)
  let B' := B.edges.map (shiftABPEdge (1 + A.numVerts))
  let allE := bridges ++ A' ++ B'
  have hleft : ∀ k < A.numVerts,
      monoABPEvalVert allE x (1 + k) = monoABPEvalVert A.edges x k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        cases k with
        | zero =>
            change monoABPEvalVert allE x (0 + 1) = monoABPEvalVert A.edges x 0
            rw [monoABPEvalVert, monoABPEvalVert]
            have hA' : ∀ e ∈ A', e.v ≠ 1 := by
              intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
              have := A.wf e' he'; dsimp only [shiftABPEdge]; omega
            have hB' : ∀ e ∈ B', e.v ≠ 1 := by
              intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
              have := B.wf e' he'; dsimp only [shiftABPEdge]; omega
            simp only [allE, List.map_append, List.sum_append,
              sum_map_zero_of_ne _ _ 1 hA', sum_map_zero_of_ne _ _ 1 hB', add_zero]
            simp only [bridges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            have hn2 : (1 + A.numVerts : Nat) ≠ 1 := by omega
            have hn3 : (1 + A.numVerts + B.numVerts : Nat) ≠ 1 := by omega
            simp only [↓reduceIte, hn2, hn3, false_and, add_zero]
            rw [monoABPEvalVert]
            simp [MonoABPLabel.eval]
        | succ m =>
            have hstep : 1 + (m + 1) = (1 + m) + 1 := by omega
            rw [hstep, monoABPEvalVert, monoABPEvalVert]
            have hBr : ∀ e ∈ bridges, e.v ≠ 1 + m + 1 := by
              intro e he
              simp only [bridges, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl <;> (dsimp; omega)
            have hB' : ∀ e ∈ B', e.v ≠ 1 + m + 1 := by
              intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
              have := B.wf e' he'; dsimp only [shiftABPEdge]; omega
            simp only [allE, List.map_append, List.sum_append,
              sum_map_zero_of_ne _ _ (1 + m + 1) hBr,
              sum_map_zero_of_ne _ _ (1 + m + 1) hB', zero_add, add_zero]
            dsimp only [A']
            rw [List.map_map]
            congr 1
            apply List.map_congr_left
            intro e he
            have hwf := A.wf e he
            dsimp only [Function.comp_def]
            by_cases hc : (shiftABPEdge 1 e).v = 1 + m + 1 ∧ (shiftABPEdge 1 e).u < 1 + m + 1
            · have hc' : e.v = m + 1 ∧ e.u < m + 1 := by dsimp [shiftABPEdge] at hc; omega
              rw [ite_eq_left hc, ite_eq_left hc']
              dsimp only [shiftABPEdge]
              rw [show e.u + 1 = 1 + e.u from by omega, ih e.u (by omega) (by omega)]
            · have hc' : ¬ (e.v = m + 1 ∧ e.u < m + 1) := by dsimp [shiftABPEdge] at hc; omega
              rw [ite_eq_right hc, ite_eq_right hc']
  have hright : ∀ k < B.numVerts,
      monoABPEvalVert allE x (1 + A.numVerts + k) = monoABPEvalVert B.edges x k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        cases k with
        | zero =>
            rw [Nat.add_zero]
            conv_lhs => arg 3; rw [Nat.add_comm]
            rw [monoABPEvalVert, monoABPEvalVert]
            have hA' : ∀ e ∈ A', e.v ≠ A.numVerts + 1 := by
              intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
              have := A.wf e' he'; dsimp only [shiftABPEdge]; omega
            have hB' : ∀ e ∈ B', e.v ≠ A.numVerts + 1 := by
              intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
              have := B.wf e' he'; dsimp only [shiftABPEdge]; omega
            simp only [allE, List.map_append, List.sum_append,
              sum_map_zero_of_ne _ _ (A.numVerts + 1) hA',
              sum_map_zero_of_ne _ _ (A.numVerts + 1) hB', add_zero]
            simp only [bridges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            have hn1 : (1 : Nat) ≠ A.numVerts + 1 := by omega
            have hlt : 0 < A.numVerts + 1 := Nat.zero_lt_succ _
            have heq : (1 + A.numVerts : Nat) = A.numVerts + 1 := by omega
            have hn3 : A.numVerts + 1 + B.numVerts ≠ A.numVerts + 1 := by omega
            simp only [hn1, false_and, ↓reduceIte, heq, hlt, and_self, zero_add, add_zero]
            simp only [hn3, false_and, ↓reduceIte, add_zero]
            rw [monoABPEvalVert]
            simp [MonoABPLabel.eval]
        | succ m =>
            have hstep : 1 + A.numVerts + (m + 1) = (1 + A.numVerts + m) + 1 := by omega
            rw [hstep, monoABPEvalVert, monoABPEvalVert]
            have hBr : ∀ e ∈ bridges, e.v ≠ 1 + A.numVerts + m + 1 := by
              intro e he
              simp only [bridges, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl | rfl <;> (dsimp; omega)
            have hA' : ∀ e ∈ A', e.v ≠ 1 + A.numVerts + m + 1 := by
              intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
              have := A.wf e' he'; dsimp only [shiftABPEdge]; omega
            simp only [allE, List.map_append, List.sum_append,
              sum_map_zero_of_ne _ _ (1 + A.numVerts + m + 1) hBr,
              sum_map_zero_of_ne _ _ (1 + A.numVerts + m + 1) hA', zero_add, add_zero]
            dsimp only [B']
            rw [List.map_map]
            congr 1
            apply List.map_congr_left
            intro e he
            have hwf := B.wf e he
            dsimp only [Function.comp_def]
            by_cases hc : (shiftABPEdge (1 + A.numVerts) e).v = 1 + A.numVerts + m + 1 ∧
                (shiftABPEdge (1 + A.numVerts) e).u < 1 + A.numVerts + m + 1
            · have hc' : e.v = m + 1 ∧ e.u < m + 1 := by dsimp [shiftABPEdge] at hc; omega
              rw [ite_eq_left hc, ite_eq_left hc']
              dsimp only [shiftABPEdge]
              rw [show e.u + (1 + A.numVerts) = 1 + A.numVerts + e.u from by omega,
                ih e.u (by omega) (by omega)]
            · have hc' : ¬ (e.v = m + 1 ∧ e.u < m + 1) := by dsimp [shiftABPEdge] at hc; omega
              rw [ite_eq_right hc, ite_eq_right hc']
  dsimp only [MonoABP.eval, MonoABP.add]
  have hsink : 2 + A.numVerts + B.numVerts - 1 = (A.numVerts + B.numVerts) + 1 := by omega
  change monoABPEvalVert allE x (2 + A.numVerts + B.numVerts - 1) = _
  rw [hsink, monoABPEvalVert]
  have hA' : ∀ e ∈ A', e.v ≠ A.numVerts + B.numVerts + 1 := by
    intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have := A.wf e' he'; dsimp only [shiftABPEdge]; omega
  have hB' : ∀ e ∈ B', e.v ≠ A.numVerts + B.numVerts + 1 := by
    intro e he; obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have := B.wf e' he'; dsimp only [shiftABPEdge]; omega
  simp only [allE, List.map_append, List.sum_append,
    sum_map_zero_of_ne _ _ (A.numVerts + B.numVerts + 1) hA',
    sum_map_zero_of_ne _ _ (A.numVerts + B.numVerts + 1) hB', add_zero]
  simp only [bridges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hn1 : (1 : Nat) ≠ A.numVerts + B.numVerts + 1 := by omega
  have hn2 : (1 + A.numVerts : Nat) ≠ A.numVerts + B.numVerts + 1 := by omega
  have heq_sink : (1 + A.numVerts + B.numVerts : Nat) = A.numVerts + B.numVerts + 1 := by omega
  have hlt1 : A.numVerts < A.numVerts + B.numVerts + 1 := by omega
  have hlt2 : A.numVerts + B.numVerts < A.numVerts + B.numVerts + 1 := by omega
  have hall_eq : allE =
      [{ u := 0, v := 1, label := .constNat 1 },
       { u := 0, v := 1 + A.numVerts, label := .constNat 1 },
       { u := A.numVerts, v := A.numVerts + B.numVerts + 1, label := .constNat 1 },
       { u := A.numVerts + B.numVerts, v := A.numVerts + B.numVerts + 1,
         label := .constNat 1 }] ++ A' ++ B' := by
    dsimp only [allE, bridges]
    rw [heq_sink]
  simp only [hn1, hn2, false_and, ↓reduceIte, heq_sink, hlt1, hlt2, and_self, zero_add, add_zero,
    MonoABPLabel.eval, Nat.cast_one, mul_one]
  rw [← hall_eq]
  have hL : monoABPEvalVert allE x A.numVerts = monoABPEvalVert A.edges x (A.numVerts - 1) := by
    conv_lhs => arg 3; rw [show A.numVerts = 1 + (A.numVerts - 1) from by omega]
    exact hleft (A.numVerts - 1) (by omega)
  have hR : monoABPEvalVert allE x (A.numVerts + B.numVerts) =
      monoABPEvalVert B.edges x (B.numVerts - 1) := by
    conv_lhs =>
      arg 3
      rw [show A.numVerts + B.numVerts = 1 + A.numVerts + (B.numVerts - 1) from by omega]
    exact hright (B.numVerts - 1) (by omega)
  rw [hL, hR]

/-- Convert a `MonoAlgFormula N` into a monotone ABP `MonoABP N` of size `≤ 6 * Φ.size`. -/
def MonoAlgFormula.toABP {N : Nat} : MonoAlgFormula N → MonoABP N
  | .constNat c => MonoABP.constNat c
  | .var i => MonoABP.var i
  | .add a b => a.toABP.add b.toABP
  | .mul a b => a.toABP.mul b.toABP

private theorem MonoAlgFormula.toABP_size_le {N : Nat} :
    ∀ Φ : MonoAlgFormula N, Φ.toABP.size ≤ 6 * Φ.size
  | .constNat _ => by
      simp [MonoAlgFormula.toABP, MonoABP.constNat, MonoABP.size, MonoAlgFormula.size]
  | .var _ => by
      simp [MonoAlgFormula.toABP, MonoABP.var, MonoABP.size, MonoAlgFormula.size]
  | .add a b => by
      have ha := a.toABP_size_le
      have hb := b.toABP_size_le
      dsimp only [MonoABP.size] at ha hb
      dsimp only [MonoAlgFormula.toABP, MonoABP.add, MonoABP.size, MonoAlgFormula.size]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
  | .mul a b => by
      have ha := a.toABP_size_le
      have hb := b.toABP_size_le
      dsimp only [MonoABP.size] at ha hb
      dsimp only [MonoAlgFormula.toABP, MonoABP.mul, MonoABP.size, MonoAlgFormula.size]
      simp only [List.length_append, List.length_map]
      omega

private theorem MonoAlgFormula.toABP_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) : ∀ Φ : MonoAlgFormula N, Φ.toABP.eval x = Φ.eval x
  | .constNat c => MonoABP.constNat_eval c x
  | .var i => MonoABP.var_eval i x
  | .add a b => by
      dsimp only [MonoAlgFormula.toABP, MonoAlgFormula.eval]
      rw [MonoABP.add_eval, a.toABP_eval x, b.toABP_eval x]
  | .mul a b => by
      dsimp only [MonoAlgFormula.toABP, MonoAlgFormula.eval]
      rw [MonoABP.mul_eval, a.toABP_eval x, b.toABP_eval x]

/-- **Constructive Inclusion `mVF ⊆ mVBP` (`imvf_subset_imvbp`):** every monotone algebraic
formula family converts cleanly into a monotone ABP family of at most `6 * size`. -/
theorem imvf_subset_imvbp {F : PolyFamily} (h : InMVF F) : InMVBP F := by
  obtain ⟨hvars, hdeg, Φ, ⟨c, k, hsz⟩, heval⟩ := h
  refine ⟨hvars, hdeg, fun n => (Φ n).toABP, ⟨6 * c, k, fun n => ?_⟩, fun n x => ?_⟩
  · have h1 := (Φ n).toABP_size_le
    have h2 := hsz n
    calc ((Φ n).toABP).size ≤ 6 * (Φ n).size := h1
    _ ≤ 6 * (c * (n + 1) ^ k) := Nat.mul_le_mul_left 6 h2
    _ = (6 * c) * (n + 1) ^ k := by ring
  · rw [MonoAlgFormula.toABP_eval, heval n x]

private def compileVertFold {N : Nat} (ws : List (MonoAlgWire N))
    (gs : List (MonoAlgGate N)) (accW : MonoAlgWire N) :
    List (MonoABPEdge N) → List (MonoAlgGate N) × MonoAlgWire N
  | [] => (gs, accW)
  | e :: es =>
      let uW := ws.getD e.u (.const 0)
      match e.label with
      | .constNat c =>
          let gs1 := gs ++ [.mul uW (.const c)]
          let gs2 := gs1 ++ [.add accW (.gate gs.length)]
          compileVertFold ws gs2 (.gate gs1.length) es
      | .var i =>
          let gs1 := gs ++ [.mul uW (.var i)]
          let gs2 := gs1 ++ [.add accW (.gate gs.length)]
          compileVertFold ws gs2 (.gate gs1.length) es
      | .scaleVar c i =>
          let gs0 := gs ++ [.mul (.const c) (.var i)]
          let gs1 := gs0 ++ [.mul uW (.gate gs.length)]
          let gs2 := gs1 ++ [.add accW (.gate gs0.length)]
          compileVertFold ws gs2 (.gate gs1.length) es

private theorem monoAlgWire_valid_mono {N : Nat} {a b : Nat} (hab : a ≤ b) :
    ∀ w : MonoAlgWire N, w.valid a = true → w.valid b = true
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .gate idx, h => by
      simp only [MonoAlgWire.valid, decide_eq_true_eq] at h ⊢
      omega

private theorem monoAlgGate_valid_mono {N : Nat} {a b : Nat} (hab : a ≤ b) :
    ∀ g : MonoAlgGate N, g.valid a = true → g.valid b = true
  | .add l r, h => by
      simp only [MonoAlgGate.valid, Bool.and_eq_true] at h ⊢
      exact ⟨monoAlgWire_valid_mono hab l h.1, monoAlgWire_valid_mono hab r h.2⟩
  | .mul l r, h => by
      simp only [MonoAlgGate.valid, Bool.and_eq_true] at h ⊢
      exact ⟨monoAlgWire_valid_mono hab l h.1, monoAlgWire_valid_mono hab r h.2⟩

private theorem evalMonoAlgGates_length {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List S),
      (evalMonoAlgGates x gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | g :: gs, acc => by
      dsimp only [evalMonoAlgGates]
      rw [List.foldl_cons]
      have ih := evalMonoAlgGates_length x gs (acc ++ [g.eval x acc])
      dsimp only [evalMonoAlgGates] at ih
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalMonoAlgGates_prefix_getD {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List S) (idx : Nat),
      idx < acc.length → (evalMonoAlgGates x gs acc).getD idx 0 = acc.getD idx 0
  | [], _, _, _ => rfl
  | g :: gs, acc, idx, hidx => by
      dsimp only [evalMonoAlgGates]
      rw [List.foldl_cons]
      have hidx' : idx < (acc ++ [g.eval x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      have ih := evalMonoAlgGates_prefix_getD x gs (acc ++ [g.eval x acc]) idx hidx'
      dsimp only [evalMonoAlgGates] at ih
      rw [ih]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

private theorem evalMonoAlgGates_append_at {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (gs₁ : List (MonoAlgGate N)) (g : MonoAlgGate N)
    (suf : List (MonoAlgGate N)) :
    (evalMonoAlgGates x (gs₁ ++ g :: suf) []).getD gs₁.length 0 =
      g.eval x (evalMonoAlgGates x gs₁ []) := by
  have h1 : evalMonoAlgGates x (gs₁ ++ g :: suf) [] =
      evalMonoAlgGates x suf (evalMonoAlgGates x gs₁ [] ++
        [g.eval x (evalMonoAlgGates x gs₁ [])]) := by
    unfold evalMonoAlgGates
    rw [List.foldl_append, List.foldl_cons]
  have hlen : (evalMonoAlgGates x gs₁ []).length = gs₁.length := by
    rw [evalMonoAlgGates_length, List.length_nil, Nat.zero_add]
  have hlt : gs₁.length < (evalMonoAlgGates x gs₁ [] ++
      [g.eval x (evalMonoAlgGates x gs₁ [])]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  rw [h1, evalMonoAlgGates_prefix_getD x suf _ gs₁.length hlt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le,
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem monoAlgWire_gate_eval {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (l : List S) (idx : Nat) :
    (MonoAlgWire.gate idx : MonoAlgWire N).eval x l = l.getD idx 0 := rfl

private theorem wire_eval_append_stable {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (gs suf : List (MonoAlgGate N)) (w : MonoAlgWire N)
    (hw : w.valid gs.length = true) :
    w.eval x (evalMonoAlgGates x (gs ++ suf) []) =
      w.eval x (evalMonoAlgGates x gs []) := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      simp only [MonoAlgWire.valid, decide_eq_true_eq] at hw
      simp only [MonoAlgWire.eval]
      have h1 : evalMonoAlgGates x (gs ++ suf) [] =
          evalMonoAlgGates x suf (evalMonoAlgGates x gs []) := by
        unfold evalMonoAlgGates; rw [List.foldl_append]
      have hlen : (evalMonoAlgGates x gs []).length = gs.length := by
        rw [evalMonoAlgGates_length, List.length_nil, Nat.zero_add]
      rw [h1, evalMonoAlgGates_prefix_getD x suf _ idx (hlen ▸ hw)]

private theorem compileVertFold_spec {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (ws : List (MonoAlgWire N)) :
    ∀ (gs : List (MonoAlgGate N)) (accW : MonoAlgWire N) (es : List (MonoABPEdge N)),
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      accW.valid gs.length = true →
      (∀ w ∈ ws, w.valid gs.length = true) →
      (∀ e ∈ es, e.u < ws.length) →
      let res := compileVertFold ws gs accW es
      gs.length ≤ res.1.length ∧
      res.1.length ≤ gs.length + 3 * es.length ∧
      (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
      res.2.valid res.1.length = true ∧
      (∃ suf : List (MonoAlgGate N), res.1 = gs ++ suf) ∧
      (∀ suf : List (MonoAlgGate N),
        res.2.eval x (evalMonoAlgGates x (res.1 ++ suf) []) =
          accW.eval x (evalMonoAlgGates x gs []) +
          (es.map fun e => (ws.getD e.u (.const 0)).eval x (evalMonoAlgGates x gs []) *
            e.label.eval x).sum)
  | gs, accW, [], hgs_wf, haccW, _, _ =>
      ⟨le_rfl, Nat.le_refl _, hgs_wf, haccW, ⟨[], (List.append_nil gs).symm⟩, fun suf => by
        simp [compileVertFold, wire_eval_append_stable x gs suf accW haccW]⟩
  | gs, accW, e :: es, hgs_wf, haccW, hws_cur, heu => by
      have heu_hd : e.u < ws.length := heu e List.mem_cons_self
      have heu_tl : ∀ e' ∈ es, e'.u < ws.length := fun e' he' => heu e' (List.mem_cons_of_mem e he')
      have huW_mem : ws.getD e.u (.const 0) ∈ ws := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem heu_hd, Option.getD_some]
        exact List.getElem_mem heu_hd
      have huW_val : (ws.getD e.u (.const 0)).valid gs.length = true := hws_cur _ huW_mem
      let uW := ws.getD e.u (.const 0)
      dsimp only [compileVertFold]
      cases hlbl : e.label with
      | constNat c =>
          dsimp only
          let gs1 := gs ++ [.mul uW (.const c)]
          let gs2 := gs1 ++ [.add accW (.gate gs.length)]
          have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
          have hgs2_len : gs2.length = gs.length + 2 := by simp [gs2, gs1]
          have hgs2_wf : ∀ i (hi : i < gs2.length), gs2[i].valid i = true := by
            intro i hi
            by_cases h1 : i < gs.length
            · have hget : gs2[i] = gs[i] := by
                simp only [gs2, gs1, List.append_assoc]
                exact List.getElem_append_left h1
              rw [hget]; exact hgs_wf i h1
            · by_cases h2 : i = gs.length
              · subst h2
                have hget : gs2[gs.length] = .mul uW (.const c) := by
                  simp only [gs2, gs1, List.append_assoc, List.getElem_append_right le_rfl,
                    Nat.sub_self, List.cons_append, List.nil_append, List.getElem_cons_zero]
                rw [hget]
                have huW' : uW.valid gs.length = true := huW_val
                rw [MonoAlgGate.valid, huW']; rfl
              · have h3 : i = gs.length + 1 := by omega
                subst h3
                have hget : gs2[gs.length + 1] = .add accW (.gate gs.length) := by
                  simp only [gs2, gs1, List.append_assoc]
                  rw [List.getElem_append_right (by omega : gs.length ≤ gs.length + 1)]
                  simp [show gs.length + 1 - gs.length = 1 from by omega]
                rw [hget]
                have hacc' : accW.valid (gs.length + 1) = true :=
                  monoAlgWire_valid_mono (by omega : gs.length ≤ gs.length + 1) accW haccW
                have hg' : (MonoAlgWire.gate (N := N) gs.length).valid (gs.length + 1) = true := by
                  simp [MonoAlgWire.valid]
                simp [MonoAlgGate.valid, hacc', hg']
          have hacc2 : (.gate gs1.length : MonoAlgWire N).valid gs2.length = true := by
            simp [MonoAlgWire.valid, hgs1_len, hgs2_len]
          have hws2 : ∀ w ∈ ws, w.valid gs2.length = true :=
            fun w hw => monoAlgWire_valid_mono (by omega : gs.length ≤ gs2.length) w (hws_cur w hw)
          have ih := compileVertFold_spec x ws gs2 (.gate gs1.length) es hgs2_wf hacc2 hws2 heu_tl
          rcases ih with ⟨ih1, ih2, ih3, ih4, ⟨suf0, hsuf0⟩, ih6⟩
          dsimp only [gs2, gs1, uW] at ih1 ih2 ih3 ih4 hsuf0 hgs2_len
          refine ⟨by omega, by simp only [List.length_cons]; omega, ih3, ih4, ?_, ?_⟩
          · refine ⟨[.mul uW (.const c), .add accW (.gate gs.length)] ++ suf0, ?_⟩
            dsimp only [uW]; rw [hsuf0]; simp [List.append_assoc]
          · intro suf
            rw [ih6 suf]
            have hstep1 : (.gate gs1.length : MonoAlgWire N).eval x (evalMonoAlgGates x gs2 []) =
                accW.eval x (evalMonoAlgGates x gs []) +
                  uW.eval x (evalMonoAlgGates x gs []) * (c : S) := by
              have hgs2_eq : gs2 = gs1 ++ [.add accW (.gate gs.length)] := rfl
              rw [monoAlgWire_gate_eval, hgs2_eq,
                evalMonoAlgGates_append_at x gs1 (.add accW (.gate gs.length)) []]
              dsimp only [MonoAlgGate.eval]
              have h1 : gs1 = gs ++ [.mul uW (.const c)] := rfl
              rw [h1, wire_eval_append_stable x gs [.mul uW (.const c)] accW haccW]
              have hgate : (.gate gs.length : MonoAlgWire N).eval x
                  (evalMonoAlgGates x (gs ++ [.mul uW (.const c)]) []) =
                  uW.eval x (evalMonoAlgGates x gs []) * (c : S) := by
                rw [monoAlgWire_gate_eval, evalMonoAlgGates_append_at x gs (.mul uW (.const c)) []]
                rfl
              rw [hgate]
            have hsum_tl : (es.map fun e' => (ws.getD e'.u (.const 0)).eval x
                (evalMonoAlgGates x gs2 []) * e'.label.eval x).sum =
                (es.map fun e' => (ws.getD e'.u (.const 0)).eval x
                  (evalMonoAlgGates x gs []) * e'.label.eval x).sum := by
              congr 1
              apply List.map_congr_left
              intro e' he'
              have he'_u : e'.u < ws.length := heu_tl e' he'
              have hmem' : ws.getD e'.u (.const 0) ∈ ws := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he'_u, Option.getD_some]
                exact List.getElem_mem he'_u
              have hw' := hws_cur _ hmem'
              rw [show gs2 = gs ++ [.mul uW (.const c), .add accW (.gate gs.length)] from by
                simp [gs2, gs1, List.append_assoc],
                wire_eval_append_stable x gs _ _ hw']
            rw [hstep1, hsum_tl, List.map_cons, List.sum_cons, hlbl, MonoABPLabel.eval]
            dsimp only [uW]
            ring
      | var i =>
          dsimp only
          let gs1 := gs ++ [.mul uW (.var i)]
          let gs2 := gs1 ++ [.add accW (.gate gs.length)]
          have hgs1_len : gs1.length = gs.length + 1 := by simp [gs1]
          have hgs2_len : gs2.length = gs.length + 2 := by simp [gs2, gs1]
          have hgs2_wf : ∀ idx (hi : idx < gs2.length), gs2[idx].valid idx = true := by
            intro idx hi
            by_cases h1 : idx < gs.length
            · have hget : gs2[idx] = gs[idx] := by
                simp only [gs2, gs1, List.append_assoc]
                exact List.getElem_append_left h1
              rw [hget]; exact hgs_wf idx h1
            · by_cases h2 : idx = gs.length
              · subst h2
                have hget : gs2[gs.length] = .mul uW (.var i) := by
                  simp only [gs2, gs1, List.append_assoc, List.getElem_append_right le_rfl,
                    Nat.sub_self, List.cons_append, List.nil_append, List.getElem_cons_zero]
                rw [hget]
                have huW' : uW.valid gs.length = true := huW_val
                rw [MonoAlgGate.valid, huW']; rfl
              · have h3 : idx = gs.length + 1 := by omega
                subst h3
                have hget : gs2[gs.length + 1] = .add accW (.gate gs.length) := by
                  simp only [gs2, gs1, List.append_assoc]
                  rw [List.getElem_append_right (by omega : gs.length ≤ gs.length + 1)]
                  simp [show gs.length + 1 - gs.length = 1 from by omega]
                rw [hget]
                have hacc' : accW.valid (gs.length + 1) = true :=
                  monoAlgWire_valid_mono (by omega : gs.length ≤ gs.length + 1) accW haccW
                have hg' : (MonoAlgWire.gate (N := N) gs.length).valid (gs.length + 1) = true := by
                  simp [MonoAlgWire.valid]
                simp [MonoAlgGate.valid, hacc', hg']
          have hacc2 : (.gate gs1.length : MonoAlgWire N).valid gs2.length = true := by
            simp [MonoAlgWire.valid, hgs1_len, hgs2_len]
          have hws2 : ∀ w ∈ ws, w.valid gs2.length = true :=
            fun w hw => monoAlgWire_valid_mono (by omega : gs.length ≤ gs2.length) w (hws_cur w hw)
          have ih := compileVertFold_spec x ws gs2 (.gate gs1.length) es hgs2_wf hacc2 hws2 heu_tl
          rcases ih with ⟨ih1, ih2, ih3, ih4, ⟨suf0, hsuf0⟩, ih6⟩
          dsimp only [gs2, gs1, uW] at ih1 ih2 ih3 ih4 hsuf0 hgs2_len
          refine ⟨by omega, by simp only [List.length_cons]; omega, ih3, ih4, ?_, ?_⟩
          · refine ⟨[.mul uW (.var i), .add accW (.gate gs.length)] ++ suf0, ?_⟩
            dsimp only [uW]; rw [hsuf0]; simp [List.append_assoc]
          · intro suf
            rw [ih6 suf]
            have hstep1 : (.gate gs1.length : MonoAlgWire N).eval x (evalMonoAlgGates x gs2 []) =
                accW.eval x (evalMonoAlgGates x gs []) +
                  uW.eval x (evalMonoAlgGates x gs []) * x i := by
              have hgs2_eq : gs2 = gs1 ++ [.add accW (.gate gs.length)] := rfl
              rw [monoAlgWire_gate_eval, hgs2_eq,
                evalMonoAlgGates_append_at x gs1 (.add accW (.gate gs.length)) []]
              dsimp only [MonoAlgGate.eval]
              have h1 : gs1 = gs ++ [.mul uW (.var i)] := rfl
              rw [h1, wire_eval_append_stable x gs [.mul uW (.var i)] accW haccW]
              have hgate : (.gate gs.length : MonoAlgWire N).eval x
                  (evalMonoAlgGates x (gs ++ [.mul uW (.var i)]) []) =
                  uW.eval x (evalMonoAlgGates x gs []) * x i := by
                rw [monoAlgWire_gate_eval, evalMonoAlgGates_append_at x gs (.mul uW (.var i)) []]
                rfl
              rw [hgate]
            have hsum_tl : (es.map fun e' => (ws.getD e'.u (.const 0)).eval x
                (evalMonoAlgGates x gs2 []) * e'.label.eval x).sum =
                (es.map fun e' => (ws.getD e'.u (.const 0)).eval x
                  (evalMonoAlgGates x gs []) * e'.label.eval x).sum := by
              congr 1
              apply List.map_congr_left
              intro e' he'
              have he'_u : e'.u < ws.length := heu_tl e' he'
              have hmem' : ws.getD e'.u (.const 0) ∈ ws := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he'_u, Option.getD_some]
                exact List.getElem_mem he'_u
              have hw' := hws_cur _ hmem'
              rw [show gs2 = gs ++ [.mul uW (.var i), .add accW (.gate gs.length)] from by
                simp [gs2, gs1, List.append_assoc],
                wire_eval_append_stable x gs _ _ hw']
            rw [hstep1, hsum_tl, List.map_cons, List.sum_cons, hlbl, MonoABPLabel.eval]
            dsimp only [uW]
            ring
      | scaleVar c i =>
          dsimp only
          let gs0 := gs ++ [.mul (.const c) (.var i)]
          let gs1 := gs0 ++ [.mul uW (.gate gs.length)]
          let gs2 := gs1 ++ [.add accW (.gate gs0.length)]
          have hgs0_len : gs0.length = gs.length + 1 := by simp [gs0]
          have hgs1_len : gs1.length = gs.length + 2 := by simp [gs1, gs0]
          have hgs2_len : gs2.length = gs.length + 3 := by simp [gs2, gs1, gs0]
          have hgs2_wf : ∀ idx (hi : idx < gs2.length), gs2[idx].valid idx = true := by
            intro idx hi
            by_cases h1 : idx < gs.length
            · have hget : gs2[idx] = gs[idx] := by
                simp only [gs2, gs1, gs0, List.append_assoc]
                exact List.getElem_append_left h1
              rw [hget]; exact hgs_wf idx h1
            · by_cases h2 : idx = gs.length
              · subst h2
                have hget : gs2[gs.length] = .mul (.const c) (.var i) := by
                  simp only [gs2, gs1, gs0, List.append_assoc, List.getElem_append_right le_rfl,
                    Nat.sub_self, List.cons_append, List.nil_append, List.getElem_cons_zero]
                rw [hget]
                simp [MonoAlgGate.valid, MonoAlgWire.valid]
              · by_cases h3 : idx = gs.length + 1
                · subst h3
                  have hget : gs2[gs.length + 1] = .mul uW (.gate gs.length) := by
                    simp only [gs2, gs1, gs0, List.append_assoc]
                    rw [List.getElem_append_right (by omega : gs.length ≤ gs.length + 1)]
                    simp [show gs.length + 1 - gs.length = 1 from by omega]
                  rw [hget]
                  have hu' : uW.valid (gs.length + 1) = true :=
                    monoAlgWire_valid_mono (by omega : gs.length ≤ gs.length + 1) uW huW_val
                  have hg' : (MonoAlgWire.gate (N := N) gs.length).valid (gs.length + 1) = true := by
                    simp [MonoAlgWire.valid]
                  simp [MonoAlgGate.valid, hu', hg']
                · have h4 : idx = gs.length + 2 := by omega
                  subst h4
                  have hget : gs2[gs.length + 2] = .add accW (.gate gs0.length) := by
                    simp only [gs2, gs1, gs0, List.append_assoc]
                    rw [List.getElem_append_right (by omega : gs.length ≤ gs.length + 2)]
                    simp [show gs.length + 2 - gs.length = 2 from by omega]
                  rw [hget]
                  have hacc' : accW.valid (gs.length + 2) = true :=
                    monoAlgWire_valid_mono (by omega : gs.length ≤ gs.length + 2) accW haccW
                  have hg' : (MonoAlgWire.gate (N := N) gs0.length).valid (gs.length + 2) = true := by
                    simp [MonoAlgWire.valid, hgs0_len]
                  simp [MonoAlgGate.valid, hacc', hg']
          have hacc2 : (.gate gs1.length : MonoAlgWire N).valid gs2.length = true := by
            simp [MonoAlgWire.valid, hgs1_len, hgs2_len]
          have hws2 : ∀ w ∈ ws, w.valid gs2.length = true :=
            fun w hw => monoAlgWire_valid_mono (by omega : gs.length ≤ gs2.length) w (hws_cur w hw)
          have ih := compileVertFold_spec x ws gs2 (.gate gs1.length) es hgs2_wf hacc2 hws2 heu_tl
          rcases ih with ⟨ih1, ih2, ih3, ih4, ⟨suf0, hsuf0⟩, ih6⟩
          dsimp only [gs2, gs1, gs0, uW] at ih1 ih2 ih3 ih4 hsuf0 hgs2_len
          refine ⟨by omega, by simp only [List.length_cons]; omega, ih3, ih4, ?_, ?_⟩
          · refine ⟨[.mul (.const c) (.var i), .mul uW (.gate gs.length),
              .add accW (.gate gs0.length)] ++ suf0, ?_⟩
            dsimp only [gs0, uW]; rw [hsuf0]; simp [List.append_assoc]
          · intro suf
            rw [ih6 suf]
            have hstep1 : (.gate gs1.length : MonoAlgWire N).eval x (evalMonoAlgGates x gs2 []) =
                accW.eval x (evalMonoAlgGates x gs []) +
                  uW.eval x (evalMonoAlgGates x gs []) * ((c : S) * x i) := by
              have hgs0_eq : gs0 = gs ++ [.mul (.const c) (.var i)] := rfl
              have hgs1_eq : gs1 = gs0 ++ [.mul uW (.gate gs.length)] := rfl
              have hgs2_eq : gs2 = gs1 ++ [.add accW (.gate gs0.length)] := rfl
              have hlbl_gate : (.gate gs.length : MonoAlgWire N).eval x
                  (evalMonoAlgGates x gs0 []) = (c : S) * x i := by
                rw [monoAlgWire_gate_eval, hgs0_eq,
                  evalMonoAlgGates_append_at x gs (.mul (.const c) (.var i)) []]
                rfl
              have hgate : (.gate gs0.length : MonoAlgWire N).eval x
                  (evalMonoAlgGates x gs1 []) =
                  uW.eval x (evalMonoAlgGates x gs []) * ((c : S) * x i) := by
                rw [monoAlgWire_gate_eval, hgs1_eq,
                  evalMonoAlgGates_append_at x gs0 (.mul uW (.gate gs.length)) []]
                dsimp only [MonoAlgGate.eval]
                rw [hgs0_eq, wire_eval_append_stable x gs [.mul (.const c) (.var i)] uW huW_val,
                  ← hgs0_eq, hlbl_gate]
              rw [monoAlgWire_gate_eval, hgs2_eq,
                evalMonoAlgGates_append_at x gs1 (.add accW (.gate gs0.length)) []]
              dsimp only [MonoAlgGate.eval]
              rw [hgate]
              have h1 : gs1 = gs ++ [.mul (.const c) (.var i), .mul uW (.gate gs.length)] := by
                simp [gs1, gs0, List.append_assoc]
              rw [h1, wire_eval_append_stable x gs _ accW haccW]
            have hsum_tl : (es.map fun e' => (ws.getD e'.u (.const 0)).eval x
                (evalMonoAlgGates x gs2 []) * e'.label.eval x).sum =
                (es.map fun e' => (ws.getD e'.u (.const 0)).eval x
                  (evalMonoAlgGates x gs []) * e'.label.eval x).sum := by
              congr 1
              apply List.map_congr_left
              intro e' he'
              have he'_u : e'.u < ws.length := heu_tl e' he'
              have hmem' : ws.getD e'.u (.const 0) ∈ ws := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he'_u, Option.getD_some]
                exact List.getElem_mem he'_u
              have hw' := hws_cur _ hmem'
              rw [show gs2 = gs ++ [.mul (.const c) (.var i), .mul uW (.gate gs.length),
                .add accW (.gate gs0.length)] from by simp [gs2, gs1, gs0, List.append_assoc],
                wire_eval_append_stable x gs _ _ hw']
            rw [hstep1, hsum_tl, List.map_cons, List.sum_cons, hlbl, MonoABPLabel.eval]
            dsimp only [uW]
            ring

private def compileABPVerts {N : Nat} (edges : List (MonoABPEdge N)) :
    Nat → List (MonoAlgGate N) × List (MonoAlgWire N)
  | 0 => ([], [])
  | 1 => ([], [.const 1])
  | v + 2 =>
      let st := compileABPVerts edges (v + 1)
      let inE := edges.filter fun e => decide (e.v = v + 1 ∧ e.u < v + 1)
      let res := compileVertFold st.2 st.1 (.const 0) inE
      (res.1, st.2 ++ [res.2])

private theorem filter_disjoint_add_le {α : Type*} (l : List α) (p q r : α → Bool)
    (hpq : ∀ a ∈ l, !(p a && q a) = true)
    (hpr : ∀ a ∈ l, p a = true → r a = true)
    (hqr : ∀ a ∈ l, q a = true → r a = true) :
    (l.filter p).length + (l.filter q).length ≤ (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      have ih' := ih (fun x hx => hpq x (List.mem_cons_of_mem a hx))
        (fun x hx => hpr x (List.mem_cons_of_mem a hx))
        (fun x hx => hqr x (List.mem_cons_of_mem a hx))
      have hd_pq := hpq a List.mem_cons_self
      have hd_pr := hpr a List.mem_cons_self
      have hd_qr := hqr a List.mem_cons_self
      simp only [List.filter_cons]
      by_cases hp : p a = true
      · by_cases hq : q a = true
        · exfalso; have := hd_pq; simp [hp, hq] at this
        · have hr : r a = true := hd_pr hp
          simp [hp, hq, hr, List.length_cons]; omega
      · by_cases hq : q a = true
        · have hr : r a = true := hd_qr hq
          simp [hp, hq, hr, List.length_cons]; omega
        · by_cases hr : r a = true <;> simp [hp, hq, hr, List.length_cons] <;> omega

private theorem sum_filter_eq_sum_ite {α S : Type*} [CommSemiring S]
    (l : List α) (p : α → Bool) (f g : α → S)
    (hfg : ∀ a ∈ l, p a = true → f a = g a) :
    ((l.filter p).map f).sum = (l.map fun a => if p a = true then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      have iht := ih fun a ha => hfg a (List.mem_cons_of_mem hd ha)
      simp only [List.filter_cons]
      cases hp : p hd
      · simp [iht, hp]
      · simp [List.map_cons, List.sum_cons, hfg hd List.mem_cons_self hp, iht, hp]

private theorem compileABPVerts_spec {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (edges : List (MonoABPEdge N)) :
    ∀ k : Nat, 1 ≤ k →
      let st := compileABPVerts edges k
      st.2.length = k ∧
      st.1.length ≤ 3 * (edges.filter fun e => decide (e.v < k)).length ∧
      (∀ i (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ w ∈ st.2, w.valid st.1.length = true) ∧
      (∀ u < k, (st.2.getD u (.const 0)).eval x (evalMonoAlgGates x st.1 []) =
        monoABPEvalVert edges x u)
  | 0, hk => absurd hk (by decide)
  | 1, _ => by
      refine ⟨rfl, Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _), ?_, ?_⟩
      · intro w hw; simp only [compileABPVerts, List.mem_singleton] at hw; subst hw; rfl
      · intro u hu
        have hu0 : u = 0 := by omega
        subst hu0
        dsimp only [compileABPVerts]
        simp [MonoAlgWire.eval, monoABPEvalVert]
  | v + 2, _ => by
      have ih := compileABPVerts_spec x edges (v + 1) (Nat.le_add_left 1 v)
      rcases ih with ⟨ih_len, ih_sz, ih_wf, ih_ws, ih_eval⟩
      let st := compileABPVerts edges (v + 1)
      let inE := edges.filter fun e => decide (e.v = v + 1 ∧ e.u < v + 1)
      have heu : ∀ e ∈ inE, e.u < st.2.length := by
        intro e he
        simp only [inE, List.mem_filter, decide_eq_true_eq] at he
        rw [ih_len]; exact he.2.2
      have hfold := compileVertFold_spec x st.2 st.1 (.const 0) inE ih_wf rfl ih_ws heu
      rcases hfold with ⟨hf_ge, hf_sz, hf_wf, hf_w, ⟨suf, hsuf⟩, hf_eval⟩
      dsimp only [compileABPVerts]
      refine ⟨by rw [List.length_append, List.length_singleton]; exact congrArg (· + 1) ih_len,
        ?_, hf_wf, ?_, ?_⟩
      · have hfilt := filter_disjoint_add_le edges
          (fun e => decide (e.v < v + 1))
          (fun e => decide (e.v = v + 1 ∧ e.u < v + 1))
          (fun e => decide (e.v < v + 2))
          (fun e _ => by
            cases hc1 : decide (e.v < v + 1) <;> cases hc2 : decide (e.v = v + 1 ∧ e.u < v + 1) <;>
              simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc1 hc2 <;> simp; omega)
          (fun e _ h => by simp only [decide_eq_true_eq] at h ⊢; omega)
          (fun e _ h => by simp only [decide_eq_true_eq] at h ⊢; omega)
        dsimp only [inE, st] at hfilt hf_sz ⊢
        omega
      · intro w hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact monoAlgWire_valid_mono hf_ge w (ih_ws w hw1)
        · rw [List.mem_singleton.mp hw2]; exact hf_w
      · intro u hu
        by_cases hul : u < v + 1
        · have hlt' : u < st.2.length := ih_len.symm ▸ hul
          have hget : (st.2 ++ [(compileVertFold st.2 st.1 (.const 0) inE).2]).getD u (.const 0) =
              st.2.getD u (.const 0) := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt']
          have hmem : st.2.getD u (.const 0) ∈ st.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
            exact List.getElem_mem hlt'
          rw [hget, hsuf, wire_eval_append_stable x st.1 suf _ (ih_ws _ hmem)]
          exact ih_eval u hul
        · have hu_eq : u = v + 1 := by omega
          subst hu_eq
          have hle' : st.2.length ≤ v + 1 := ih_len.le
          have hget : (st.2 ++ [(compileVertFold st.2 st.1 (.const 0) inE).2]).getD (v + 1)
              (.const 0) = (compileVertFold st.2 st.1 (.const 0) inE).2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle',
              ih_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget]
          have hev := hf_eval []
          rw [List.append_nil] at hev
          rw [hev]
          have hzero : (MonoAlgWire.const (N := N) 0).eval x (evalMonoAlgGates x st.1 []) = 0 := by
            simp [MonoAlgWire.eval]
          rw [hzero, zero_add, monoABPEvalVert]
          have hmap_eq := sum_filter_eq_sum_ite edges
            (fun e => decide (e.v = v + 1 ∧ e.u < v + 1))
            (fun e => (st.2.getD e.u (.const 0)).eval x (evalMonoAlgGates x st.1 []) *
              e.label.eval x)
            (fun e => monoABPEvalVert edges x e.u * e.label.eval x)
            (fun e _ hp => by
              simp only [decide_eq_true_eq] at hp
              rw [ih_eval e.u hp.2])
          dsimp only [inE]
          rw [hmap_eq]
          simp [decide_eq_true_eq]

/-- Convert a `MonoABP N` into a `MonotoneAlgCirc N` of size `≤ 3 * A.edges.length`. -/
def MonoABP.toMonoCirc {N : Nat} (A : MonoABP N) : MonotoneAlgCirc N :=
  let st := compileABPVerts A.edges A.numVerts
  { gates := st.1
    output := st.2.getD (A.numVerts - 1) (.const 0) }

private theorem MonoABP.toMonoCirc_wf {N : Nat} (A : MonoABP N) : A.toMonoCirc.WellFormed := by
  have hV : 1 ≤ A.numVerts := Nat.le_trans (by decide : 1 ≤ 2) A.hV
  have hspec := compileABPVerts_spec (fun _ : Fin N => (0 : Nat)) A.edges A.numVerts hV
  rcases hspec with ⟨hlen, _, hwf, hws, _⟩
  have hsink_lt : A.numVerts - 1 < (compileABPVerts A.edges A.numVerts).2.length := by omega
  have hout_mem : (compileABPVerts A.edges A.numVerts).2.getD (A.numVerts - 1) (.const 0) ∈
      (compileABPVerts A.edges A.numVerts).2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsink_lt, Option.getD_some]
    exact List.getElem_mem hsink_lt
  exact ⟨hws _ hout_mem, hwf⟩

private theorem MonoABP.toMonoCirc_size_le {N : Nat} (A : MonoABP N) :
    A.toMonoCirc.size ≤ 3 * A.size := by
  have hV : 1 ≤ A.numVerts := Nat.le_trans (by decide : 1 ≤ 2) A.hV
  have hspec := compileABPVerts_spec (fun _ : Fin N => (0 : Nat)) A.edges A.numVerts hV
  have hflt : (A.edges.filter fun e => decide (e.v < A.numVerts)).length ≤ A.edges.length :=
    List.length_filter_le _ _
  dsimp only [MonoABP.toMonoCirc, MonotoneAlgCirc.size, MonoABP.size]
  omega

private theorem MonoABP.toMonoCirc_eval {N : Nat} {S : Type*} [CommSemiring S]
    (A : MonoABP N) (x : Fin N → S) : evalMonotone A.toMonoCirc x = A.eval x := by
  have hV : 1 ≤ A.numVerts := Nat.le_trans (by decide : 1 ≤ 2) A.hV
  exact (compileABPVerts_spec x A.edges A.numVerts hV).2.2.2.2 (A.numVerts - 1) (by omega)

/-- **Constructive Inclusion `mVBP ⊆ mVP` (`imvbp_subset_imvp`):** every monotone ABP converts
cleanly into a well-formed monotone algebraic circuit of size `≤ 3 * A.size`. -/
theorem imvbp_subset_imvp {F : PolyFamily} (h : InMVBP F) : InMVP F := by
  obtain ⟨hvars, hdeg, A, ⟨c, k, hsz⟩, heval⟩ := h
  refine ⟨hvars, hdeg, fun n => (A n).toMonoCirc, fun n => (A n).toMonoCirc_wf,
    ⟨3 * c, k, fun n => ?_⟩, fun n x => ?_⟩
  · have h1 := (A n).toMonoCirc_size_le
    have h2 := hsz n
    calc (A n).toMonoCirc.size ≤ 3 * (A n).size := h1
    _ ≤ 3 * (c * (n + 1) ^ k) := Nat.mul_le_mul_left 3 h2
    _ = (3 * c) * (n + 1) ^ k := by ring
  · rw [(A n).toMonoCirc_eval x, heval n x]

/-! ## Section 2: Pattern Graph Widths, Finite Witness Catalog (`P_1..P_8`, `T_0..T_3`), & `T_3(h)` Bottleneck -/

/-- Simple undirected pattern graph on vertices `0 .. numV - 1` with strictly oriented edges
`u < v` and duplicate-free edge list. -/
structure PatternGraph where
  numV : Nat
  edges : List (Nat × Nat)
  wf : ∀ e ∈ edges, e.1 < numV ∧ e.2 < numV ∧ e.1 < e.2
  nodup : edges.Nodup

/-- Lift a `PatternGraph` to a `TseitinGraph` from `PNP.DAGResolutionWidthSize`. -/
def patternToTseitin (G : PatternGraph) : PNP.DAGResolutionWidthSize.TseitinGraph where
  numV := G.numV
  numE := G.edges.length
  endpoints e :=
    let p := G.edges[e]
    (⟨p.1, (G.wf p (List.getElem_mem e.isLt)).1⟩,
     ⟨p.2, (G.wf p (List.getElem_mem e.isLt)).2.1⟩)
  no_self_loop e := by
    intro he
    have hlt := (G.wf (G.edges[e]) (List.getElem_mem e.isLt)).2.2
    have hval := congrArg Fin.val he
    dsimp only at hval
    omega

/-- Pattern path graph `P_m` (`m` vertices `0 .. m-1` and `m - 1` edges `(i, i + 1)`). -/
def patternPath (m : Nat) : PatternGraph where
  numV := m
  edges := match m with
    | 0 => []
    | k + 1 => (List.range k).map fun i => (i, i + 1)
  wf := by
    intro e he
    cases m with
    | zero => cases he
    | succ k =>
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
        rw [List.mem_range] at hi
        exact ⟨by omega, by omega, by omega⟩
  nodup := by
    cases m with
    | zero => exact List.nodup_nil
    | succ k =>
        exact (List.nodup_range).map fun _ _ h => (Prod.mk.inj h).1

/-- Elimination tree (`td`) with explicit structural children list. -/
inductive ElimTree where
  | node (root : Nat) (children : List ElimTree)
  deriving Repr

mutual
  /-- Height (vertex count on longest root-to-leaf path) of an `ElimTree`. -/
  def ElimTree.height : ElimTree → Nat
    | .node _ cs => 1 + ElimTree.listMaxHeight cs

  /-- Maximum height across a list of child `ElimTree`s. -/
  def ElimTree.listMaxHeight : List ElimTree → Nat
    | [] => 0
    | t :: ts => max t.height (ElimTree.listMaxHeight ts)
end

mutual
  /-- Flat list of vertex labels stored across an `ElimTree`. -/
  def ElimTree.verts : ElimTree → List Nat
    | .node r cs => r :: ElimTree.listVerts cs

  /-- Flattened vertex labels across a list of child `ElimTree`s. -/
  def ElimTree.listVerts : List ElimTree → List Nat
    | [] => []
    | t :: ts => t.verts ++ ElimTree.listVerts ts
end

mutual
  /-- True iff `{u, v}` forms an ancestor-descendant pair in the `ElimTree`. -/
  def ElimTree.isAncDesc (u v : Nat) : ElimTree → Bool
    | .node r cs =>
        (r == u && decide (v ∈ ElimTree.listVerts cs)) ||
        (r == v && decide (u ∈ ElimTree.listVerts cs)) ||
        ElimTree.listIsAncDesc u v cs

  /-- Check `isAncDesc u v` in some child subtree. -/
  def ElimTree.listIsAncDesc (u v : Nat) : List ElimTree → Bool
    | [] => false
    | t :: ts => t.isAncDesc u v || ElimTree.listIsAncDesc u v ts
end

/-- Boolean validity check for an `ElimTree` as a treedepth witness on `G : PatternGraph`. -/
def ElimTree.validOn (G : PatternGraph) (t : ElimTree) : Bool :=
  t.verts.Nodup &&
    (List.range G.numV).all (fun v => decide (v ∈ t.verts)) &&
    G.edges.all (fun e => t.isAncDesc e.1 e.2)

/-- Structural fuel-bounded balanced midpoint elimination tree for contiguous `[lo, lo + len)`. -/
def balElimTreeFuel : Nat → Nat → Nat → ElimTree
  | 0, lo, _ => .node lo []
  | _ + 1, lo, 0 => .node lo []
  | _ + 1, lo, 1 => .node lo []
  | fuel + 1, lo, len + 2 =>
      let half := (len + 2) / 2
      let mid := lo + half
      let left := if 0 < half then [balElimTreeFuel fuel lo half] else []
      let rightLen := len + 2 - half - 1
      let right := if 0 < rightLen then [balElimTreeFuel fuel (mid + 1) rightLen] else []
      .node mid (left ++ right)

/-- Canonical balanced elimination tree for `P_m` (`m ≥ 1`). -/
def balElimTreePath (m : Nat) : ElimTree :=
  balElimTreeFuel m 0 m

private theorem ElimTree.height_pos (t : ElimTree) : 1 ≤ t.height := by
  cases t with
  | node _ cs => dsimp only [ElimTree.height]; omega

private theorem ElimTree.listMaxHeight_ge {t : ElimTree} {cs : List ElimTree}
    (ht : t ∈ cs) : t.height ≤ ElimTree.listMaxHeight cs := by
  induction cs with
  | nil => cases ht
  | cons c cs ih =>
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private theorem ElimTree.mem_listVerts_iff (v : Nat) :
    ∀ cs : List ElimTree, v ∈ ElimTree.listVerts cs ↔ ∃ c ∈ cs, v ∈ c.verts
  | [] => by simp [ElimTree.listVerts]
  | c :: cs => by
      dsimp only [ElimTree.listVerts]
      rw [List.mem_append, ElimTree.mem_listVerts_iff v cs]
      constructor
      · rintro (hc | ⟨c', hc', hv⟩)
        · exact ⟨c, List.mem_cons_self, hc⟩
        · exact ⟨c', List.mem_cons_of_mem c hc', hv⟩
      · rintro ⟨c', hc', hv⟩
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Or.inl hv
        · exact Or.inr ⟨c', hc', hv⟩

private theorem ElimTree.listVerts_nodup_disjoint :
    ∀ {cs : List ElimTree}, (ElimTree.listVerts cs).Nodup →
      ∀ {c₁ c₂ : ElimTree}, c₁ ∈ cs → c₂ ∈ cs → c₁ ≠ c₂ →
        ∀ v, v ∈ c₁.verts → v ∉ c₂.verts
  | [], _, _, _, h1, _, _, _, _, _ => absurd h1 (List.not_mem_nil)
  | c :: cs, hnd, c₁, c₂, h1, h2, hne, v, hv1, hv2 => by
      dsimp only [ElimTree.listVerts] at hnd
      obtain ⟨hc_nd, hcs_nd, hdisj⟩ := List.nodup_append'.mp hnd
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hne rfl
        · exact hdisj hv1 ((ElimTree.mem_listVerts_iff v cs).mpr ⟨c₂, h2', hv2⟩)
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hdisj hv2 ((ElimTree.mem_listVerts_iff v cs).mpr ⟨c₁, h1', hv1⟩)
        · exact ElimTree.listVerts_nodup_disjoint hcs_nd h1' h2' hne v hv1 hv2

private theorem ElimTree.listIsAncDesc_eq_true (u v : Nat) :
    ∀ l : List ElimTree,
      ElimTree.listIsAncDesc u v l = true ↔ ∃ c ∈ l, c.isAncDesc u v = true
  | [] => by simp [ElimTree.listIsAncDesc]
  | t :: ts => by
      dsimp only [ElimTree.listIsAncDesc]
      rw [Bool.or_eq_true, ElimTree.listIsAncDesc_eq_true u v ts]
      constructor
      · rintro (ht | ⟨c, hc, hct⟩)
        · exact ⟨t, List.mem_cons_self, ht⟩
        · exact ⟨c, List.mem_cons_of_mem _ hc, hct⟩
      · rintro ⟨c, hc, hct⟩
        rcases List.mem_cons.mp hc with rfl | hts
        · exact Or.inl hct
        · exact Or.inr ⟨c, hts, hct⟩

private theorem ElimTree.nodup_child_of_listVerts {c : ElimTree} :
    ∀ {l : List ElimTree}, (ElimTree.listVerts l).Nodup → c ∈ l → c.verts.Nodup
  | [], _, hc => absurd hc List.not_mem_nil
  | hd :: tl, hl, hc => by
      dsimp only [ElimTree.listVerts] at hl
      obtain ⟨hhd, htl, _⟩ := List.nodup_append'.mp hl
      rcases List.mem_cons.mp hc with rfl | htl_m
      · exact hhd
      · exact ElimTree.nodup_child_of_listVerts htl htl_m

private theorem ElimTree.isAncDesc_sub (u v : Nat) (t : ElimTree)
    (hnd : t.verts.Nodup) (h : t.isAncDesc u v = true) :
    u ∈ t.verts ∧ v ∈ t.verts ∧ u ≠ v := by
  match t with
  | .node r cs =>
      simp only [ElimTree.isAncDesc, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at h
      dsimp only [ElimTree.verts] at hnd ⊢
      obtain ⟨hr_nin, hcs_nd⟩ := List.nodup_cons.mp hnd
      rcases h with (⟨rfl, hv⟩ | ⟨rfl, hu⟩) | hcs
      · refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ hv, ?_⟩
        intro hEq; subst hEq; exact hr_nin hv
      · refine ⟨List.mem_cons_of_mem _ hu, List.mem_cons_self, ?_⟩
        intro hEq; subst hEq; exact hr_nin hu
      · obtain ⟨c, hc, hce⟩ := (ElimTree.listIsAncDesc_eq_true u v cs).mp hcs
        have hc_nd := ElimTree.nodup_child_of_listVerts hcs_nd hc
        have hc_size : sizeOf c < sizeOf (ElimTree.node r cs) := by
          have := List.sizeOf_lt_of_mem hc
          simp +arith at *
          omega
        obtain ⟨hu, hv, hne⟩ := ElimTree.isAncDesc_sub u v c hc_nd hce
        exact ⟨List.mem_cons_of_mem _ ((ElimTree.mem_listVerts_iff u cs).mpr ⟨c, hc, hu⟩),
          List.mem_cons_of_mem _ ((ElimTree.mem_listVerts_iff v cs).mpr ⟨c, hc, hv⟩), hne⟩
termination_by sizeOf t

private theorem ElimTree.isAncDesc_child {u v r : Nat} {cs : List ElimTree}
    (hnd : (ElimTree.node r cs).verts.Nodup)
    (h : (ElimTree.node r cs).isAncDesc u v = true)
    (hur : u ≠ r) (hvr : v ≠ r) :
    ∃ c ∈ cs, c.isAncDesc u v = true ∧ u ∈ c.verts ∧ v ∈ c.verts := by
  simp only [ElimTree.isAncDesc, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  dsimp only [ElimTree.verts] at hnd
  obtain ⟨_, hcs_nd⟩ := List.nodup_cons.mp hnd
  rcases h with (⟨rfl, _⟩ | ⟨rfl, _⟩) | hcs
  · exact absurd rfl hur
  · exact absurd rfl hvr
  · obtain ⟨c, hc, hce⟩ := (ElimTree.listIsAncDesc_eq_true u v cs).mp hcs
    have hc_nd := ElimTree.nodup_child_of_listVerts hcs_nd hc
    obtain ⟨hu, hv, _⟩ := ElimTree.isAncDesc_sub u v c hc_nd hce
    exact ⟨c, hc, hce, hu, hv⟩

private theorem ElimTree.pathInterval_in_child (r : Nat) (cs : List ElimTree)
    (hnd : (ElimTree.node r cs).verts.Nodup)
    (lo len : Nat) (hlen : 1 ≤ len)
    (hcov : ∀ v, lo ≤ v → v < lo + len → v ∈ ElimTree.listVerts cs)
    (hedg : ∀ i, lo ≤ i → i + 1 < lo + len → (ElimTree.node r cs).isAncDesc i (i + 1) = true) :
    ∃ c ∈ cs, (∀ v, lo ≤ v → v < lo + len → v ∈ c.verts) ∧
      ∀ i, lo ≤ i → i + 1 < lo + len → c.isAncDesc i (i + 1) = true := by
  have hlo_mem := hcov lo (le_rfl) (by omega)
  obtain ⟨c, hc_mem, hlo_c⟩ := (ElimTree.mem_listVerts_iff lo cs).mp hlo_mem
  dsimp only [ElimTree.verts] at hnd
  obtain ⟨hr_nin, hcs_nd⟩ := List.nodup_cons.mp hnd
  have hstep : ∀ k, k < len → lo + k ∈ c.verts ∧
      ∀ j, j < k → c.isAncDesc (lo + j) (lo + j + 1) = true := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hlo_c, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk
        obtain ⟨hk_c, hk_anc⟩ := ih (by omega)
        have hlt_len : lo + k + 1 < lo + len := by omega
        have h1_mem := hcov (lo + k) (by omega) (by omega)
        have h2_mem := hcov (lo + k + 1) (by omega) hlt_len
        have hne1 : lo + k ≠ r := fun he => hr_nin (he ▸ h1_mem)
        have hne2 : lo + k + 1 ≠ r := fun he => hr_nin (he ▸ h2_mem)
        have had := hedg (lo + k) (by omega) hlt_len
        obtain ⟨c', hc', had', hu', hv'⟩ :=
          ElimTree.isAncDesc_child (by dsimp only [ElimTree.verts]; exact hnd) had hne1 hne2
        have heq_c : c' = c := by
          by_contra hne_c
          exact ElimTree.listVerts_nodup_disjoint hcs_nd hc_mem hc' (Ne.symm hne_c)
            (lo + k) hk_c hu'
        subst heq_c
        refine ⟨hv', fun j hj => ?_⟩
        by_cases hjk : j < k
        · exact hk_anc j hjk
        · have hj_eq : j = k := by omega
          subst hj_eq
          exact had'
  refine ⟨c, hc_mem, fun v hv1 hv2 => ?_, fun i hi1 hi2 => ?_⟩
  · have hmem := (hstep (v - lo) (by omega)).1
    rwa [show lo + (v - lo) = v from by omega] at hmem
  · have := (hstep (len - 1) (by omega)).2 (i - lo) (by omega)
    rwa [show lo + (i - lo) = i from by omega, show i + 1 = i + 1 from rfl] at this

private theorem nat_log2_mono : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b
  | a, b, h => by
      by_cases ha : 2 ≤ a
      · have hb : 2 ≤ b := Nat.le_trans ha h
        rw [Nat.log2_def, ite_eq_left ha]
        conv_rhs => rw [Nat.log2_def, ite_eq_left hb]
        exact Nat.succ_le_succ (nat_log2_mono (Nat.div_le_div_right h))
      · have ha0 : Nat.log2 a = 0 := by rw [Nat.log2_def, ite_eq_right ha]
        rw [ha0]; exact Nat.zero_le _
termination_by _ b _ => b
decreasing_by omega

/-- General treedepth lower bound `⌊log₂ m⌋ + 1 ≤ td(P_m)` for every valid elimination tree
covering a path interval `[lo, lo + len)`. -/
theorem elimTree_path_height_ge (t : ElimTree) (lo len : Nat) (hlen : 1 ≤ len)
    (hnd : t.verts.Nodup) (hcov : ∀ v, lo ≤ v → v < lo + len → v ∈ t.verts)
    (hedg : ∀ i, lo ≤ i → i + 1 < lo + len → t.isAncDesc i (i + 1) = true) :
    Nat.log2 len + 1 ≤ t.height := by
  match t with
  | .node r cs =>
      by_cases h1 : len = 1
      · subst h1
        rw [show Nat.log2 1 = 0 from rfl, Nat.zero_add]
        exact (ElimTree.node r cs).height_pos
      · have hlen2 : 2 ≤ len := by omega
        by_cases hr_in : lo ≤ r ∧ r < lo + len
        · have hlog_half : Nat.log2 (len / 2) + 1 = Nat.log2 len := by
            have hodd : ∀ x : Nat, 0 < x → Nat.log2 (2 * x + 1) = Nat.log2 x + 1 := by
              intro x hx
              rw [Nat.log2_def (2 * x + 1), ite_eq_left (by omega : 2 ≤ 2 * x + 1),
                show (2 * x + 1) / 2 = x from by omega, Nat.add_comm]
            rcases Nat.even_or_odd len with ⟨k, hk⟩ | ⟨k, hk⟩
            · have hkpos : 0 < k := by omega
              have hk' : len = 2 * k := by omega
              rw [hk', show (2 * k) / 2 = k from by omega, Nat.log2_two_mul hkpos.ne']
            · have hkpos : 0 < k := by omega
              have hk' : len = 2 * k + 1 := by omega
              rw [hk', show (2 * k + 1) / 2 = k from by omega, hodd k hkpos]
          by_cases hside : len / 2 ≤ r - lo
          · let len' := r - lo
            have hlen'_ge : len / 2 ≤ len' := hside
            have hlen'_pos : 1 ≤ len' := by omega
            have hcov' : ∀ v, lo ≤ v → v < lo + len' → v ∈ ElimTree.listVerts cs := by
              intro v hv1 hv2
              have hv_in := hcov v hv1 (by omega)
              rcases List.mem_cons.mp hv_in with hvr | hvcs
              · omega
              · exact hvcs
            obtain ⟨c, hc_mem, hc_cov, hc_edg⟩ :=
              ElimTree.pathInterval_in_child r cs hnd lo len' hlen'_pos hcov'
                (fun i hi1 hi2 => hedg i hi1 (by omega))
            obtain ⟨_, hcs_nd⟩ := List.nodup_cons.mp hnd
            have hc_nd := ElimTree.nodup_child_of_listVerts hcs_nd hc_mem
            have ihc := elimTree_path_height_ge c lo len' hlen'_pos hc_nd hc_cov hc_edg
            have hlog_le : Nat.log2 (len / 2) ≤ Nat.log2 len' := nat_log2_mono hlen'_ge
            have hmax := ElimTree.listMaxHeight_ge hc_mem
            dsimp only [ElimTree.height]
            omega
          · let lo' := r + 1
            let len' := lo + len - (r + 1)
            have hlen'_ge : len / 2 ≤ len' := by omega
            have hlen'_pos : 1 ≤ len' := by omega
            have hcov' : ∀ v, lo' ≤ v → v < lo' + len' → v ∈ ElimTree.listVerts cs := by
              intro v hv1 hv2
              have hv_in := hcov v (by omega) (by omega)
              rcases List.mem_cons.mp hv_in with hvr | hvcs
              · omega
              · exact hvcs
            obtain ⟨c, hc_mem, hc_cov, hc_edg⟩ :=
              ElimTree.pathInterval_in_child r cs hnd lo' len' hlen'_pos hcov'
                (fun i hi1 hi2 => hedg i (by omega) (by omega))
            obtain ⟨_, hcs_nd⟩ := List.nodup_cons.mp hnd
            have hc_nd := ElimTree.nodup_child_of_listVerts hcs_nd hc_mem
            have ihc := elimTree_path_height_ge c lo' len' hlen'_pos hc_nd hc_cov hc_edg
            have hlog_le : Nat.log2 (len / 2) ≤ Nat.log2 len' := nat_log2_mono hlen'_ge
            have hmax := ElimTree.listMaxHeight_ge hc_mem
            dsimp only [ElimTree.height]
            omega
        · have hcov' : ∀ v, lo ≤ v → v < lo + len → v ∈ ElimTree.listVerts cs := by
            intro v hv1 hv2
            have hv_in := hcov v hv1 hv2
            rcases List.mem_cons.mp hv_in with hvr | hvcs
            · exfalso; apply hr_in; omega
            · exact hvcs
          obtain ⟨c, hc_mem, hc_cov, hc_edg⟩ :=
            ElimTree.pathInterval_in_child r cs hnd lo len hlen hcov' hedg
          obtain ⟨_, hcs_nd⟩ := List.nodup_cons.mp hnd
          have hc_nd := ElimTree.nodup_child_of_listVerts hcs_nd hc_mem
          have ihc := elimTree_path_height_ge c lo len hlen hc_nd hc_cov hc_edg
          have hmax := ElimTree.listMaxHeight_ge hc_mem
          dsimp only [ElimTree.height]
          omega
termination_by t.height
decreasing_by all_goals (have := ElimTree.listMaxHeight_ge hc_mem; dsimp only [ElimTree.height]; omega)

/-- Any valid elimination tree on `patternPath m` (`m ≥ 1`) has height `≥ Nat.log2 m + 1`. -/
theorem patternPath_td_lower (m : Nat) (hm : 1 ≤ m) (t : ElimTree)
    (hvalid : t.validOn (patternPath m) = true) : Nat.log2 m + 1 ≤ t.height := by
  simp only [ElimTree.validOn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨hnd, hcov⟩, hedg⟩
  refine elimTree_path_height_ge t 0 m hm hnd ?_ ?_
  · intro v _ hv
    have hv' : v < (patternPath m).numV := by simpa [patternPath] using hv
    exact hcov v (List.mem_range.mpr hv')
  · intro i hi1 hi2
    cases m with
    | zero => omega
    | succ k =>
        have hin : (i, i + 1) ∈ (patternPath (k + 1)).edges := by
          dsimp only [patternPath]
          exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
        exact hedg (i, i + 1) hin

/-- Path decomposition represented as a sequence of integer vertex bags. -/
abbrev PathDecomp := List (List Nat)

/-- Running-intersection state machine checking that vertex `v` occupies a single contiguous
subinterval of bags in `pd` (`phase 0`: unseen, `1`: active, `2`: exited). -/
def pathDecompRIAux (v : Nat) : Nat → PathDecomp → Bool
  | _, [] => true
  | 0, b :: bs => pathDecompRIAux v (if v ∈ b then 1 else 0) bs
  | 1, b :: bs => pathDecompRIAux v (if v ∈ b then 1 else 2) bs
  | _, b :: bs => !(decide (v ∈ b)) && pathDecompRIAux v 2 bs

/-- Running-intersection Boolean check for vertex `v` across `pd`. -/
def pathDecompRI (pd : PathDecomp) (v : Nat) : Bool :=
  pathDecompRIAux v 0 pd

/-- Width of a path decomposition `pd` (`maxBagLen - 1`). -/
def PathDecomp.width (pd : PathDecomp) : Nat :=
  pd.foldl (fun m b => max m b.length) 0 - 1

/-- Boolean validity check of `pd : PathDecomp` of width `≤ w` for `G : PatternGraph`. -/
def PathDecomp.validOn (G : PatternGraph) (pd : PathDecomp) (w : Nat) : Bool :=
  pd.all (fun b => b.all (· < G.numV) && b.Nodup && b.length ≤ w + 1) &&
    (List.range G.numV).all (fun v => pd.any (fun b => decide (v ∈ b))) &&
    G.edges.all (fun e => pd.any (fun b => decide (e.1 ∈ b ∧ e.2 ∈ b))) &&
    (List.range G.numV).all (fun v => pathDecompRI pd v)

/-- Canonical width-`≤ 1` path decomposition for `patternPath m`. -/
def canonPathDecomp : Nat → PathDecomp
  | 0 => []
  | 1 => [[0]]
  | k + 2 => [0, 1] :: (List.range k).map fun i => [i + 1, i + 2]

/-- Vertex count `(3^(h + 1) - 1) / 2` of the complete ternary tree `T_3(h)`. -/
def ternaryVertCount : Nat → Nat
  | 0 => 1
  | h + 1 => 1 + 3 * ternaryVertCount h

/-- Edge count `ternaryVertCount h - 1` of `T_3(h)`. -/
def ternaryEdgeCount : Nat → Nat
  | 0 => 0
  | h + 1 => 3 + 3 * ternaryEdgeCount h

/-- Relation `ternaryEdgeCount h + 1 = ternaryVertCount h` for all `h`. -/
theorem ternaryEdgeCount_add_one : ∀ h : Nat, ternaryEdgeCount h + 1 = ternaryVertCount h
  | 0 => rfl
  | h + 1 => by
      have ih := ternaryEdgeCount_add_one h
      dsimp only [ternaryEdgeCount, ternaryVertCount]
      omega

/-- Edge list of the complete ternary tree `T_3(h)` with root `0` and three disjoint subtrees
at vertex offsets `1`, `1 + n`, `1 + 2 * n`. -/
def ternaryTreeEdges : Nat → List (Nat × Nat)
  | 0 => []
  | h + 1 =>
      let n := ternaryVertCount h
      let sub := ternaryTreeEdges h
      [(0, 1), (0, 1 + n), (0, 1 + 2 * n)] ++
        sub.map (fun e => (e.1 + 1, e.2 + 1)) ++
        sub.map (fun e => (e.1 + 1 + n, e.2 + 1 + n)) ++
        sub.map (fun e => (e.1 + 1 + 2 * n, e.2 + 1 + 2 * n))

private theorem ternaryTreeEdges_length : ∀ h : Nat, (ternaryTreeEdges h).length = ternaryEdgeCount h
  | 0 => rfl
  | h + 1 => by
      have ih := ternaryTreeEdges_length h
      dsimp only [ternaryTreeEdges, ternaryEdgeCount]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, ih]
      omega

private theorem ternaryTreeEdges_wf :
    ∀ h : Nat, ∀ e ∈ ternaryTreeEdges h,
      e.1 < ternaryVertCount h ∧ e.2 < ternaryVertCount h ∧ e.1 < e.2
  | 0, e, he => by cases he
  | h + 1, e, he => by
      have ih := ternaryTreeEdges_wf h
      have hpos : 1 ≤ ternaryVertCount h := by
        rw [← ternaryEdgeCount_add_one h]; exact Nat.le_add_left 1 _
      dsimp only [ternaryTreeEdges] at he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
      rcases he with (((rfl | rfl | rfl) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
      · dsimp only [ternaryVertCount]; exact ⟨by omega, by omega, by omega⟩
      · dsimp only [ternaryVertCount]; exact ⟨by omega, by omega, by omega⟩
      · dsimp only [ternaryVertCount]; exact ⟨by omega, by omega, by omega⟩
      · have hw := ih e' he'; exact ⟨by dsimp [ternaryVertCount]; omega,
          by dsimp [ternaryVertCount]; omega, by omega⟩
      · have hw := ih e' he'; exact ⟨by dsimp [ternaryVertCount]; omega,
          by dsimp [ternaryVertCount]; omega, by omega⟩
      · have hw := ih e' he'; exact ⟨by dsimp [ternaryVertCount]; omega,
          by dsimp [ternaryVertCount]; omega, by omega⟩

private theorem ternaryTreeEdges_nodup : ∀ h : Nat, (ternaryTreeEdges h).Nodup
  | 0 => List.nodup_nil
  | h + 1 => by
      have ih := ternaryTreeEdges_nodup h
      have hwf := ternaryTreeEdges_wf h
      have hpos : 1 ≤ ternaryVertCount h := by
        rw [← ternaryEdgeCount_add_one h]; exact Nat.le_add_left 1 _
      let n := ternaryVertCount h
      let sub := ternaryTreeEdges h
      let b0 : List (Nat × Nat) := [(0, 1), (0, 1 + n), (0, 1 + 2 * n)]
      let s1 := sub.map (fun e : Nat × Nat => (e.1 + 1, e.2 + 1))
      let s2 := sub.map (fun e : Nat × Nat => (e.1 + 1 + n, e.2 + 1 + n))
      let s3 := sub.map (fun e : Nat × Nat => (e.1 + 1 + 2 * n, e.2 + 1 + 2 * n))
      have hb0 : b0.Nodup := by
        simp only [b0, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          Prod.mk.injEq, not_false_eq_true, and_true, not_or]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hs1 : s1.Nodup := ih.map (fun _ _ hp => Prod.ext (by simp_all) (by simp_all))
      have hs2 : s2.Nodup := ih.map (fun _ _ hp => Prod.ext (by simp_all) (by simp_all))
      have hs3 : s3.Nodup := ih.map (fun _ _ hp => Prod.ext (by simp_all) (by simp_all))
      dsimp only [ternaryTreeEdges]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hb0, hs1, ?_⟩,
        hs2, ?_⟩, hs3, ?_⟩
      · intro e h1 e' h2 heq; subst heq
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
        rcases h1 with ⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hL, _⟩ <;> omega
      · intro e h1 e' h2 heq; subst heq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
        have ha_w := hwf a ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, Prod.mk.injEq] at h1
        rcases h1 with (⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hL, _⟩) | ⟨b, hb, hEq⟩
        · omega
        · omega
        · omega
        · have hb_w := hwf b hb; omega
      · intro e h1 e' h2 heq; subst heq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
        have ha_w := hwf a ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, Prod.mk.injEq] at h1
        rcases h1 with ((⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hL, _⟩) | ⟨b, hb, hEq⟩) | ⟨b, hb, hEq⟩
        · omega
        · omega
        · omega
        · have hb_w := hwf b hb; omega
        · have hb_w := hwf b hb; omega

/-- Complete ternary tree pattern graph `T_3(h)` of height `h`. -/
def ternaryTreeGraph (h : Nat) : PatternGraph where
  numV := ternaryVertCount h
  edges := ternaryTreeEdges h
  wf := ternaryTreeEdges_wf h
  nodup := ternaryTreeEdges_nodup h

/-- Explicit recursive width-`≤ h` path decomposition for `T_3(h)`. -/
def ternaryTreePathDecomp : Nat → PathDecomp
  | 0 => [[0]]
  | h + 1 =>
      let n := ternaryVertCount h
      let sub := ternaryTreePathDecomp h
      (sub.map (fun b => 0 :: b.map (· + 1))) ++
      (sub.map (fun b => 0 :: b.map (· + 1 + n))) ++
      (sub.map (fun b => 0 :: b.map (· + 1 + 2 * n)))

/-- Explicit `P_1..P_8` (`td(P_m) = Nat.log2 m + 1`, `pw ≤ 1`) and `T_0..T_3` (`pw ≤ h`)
verified by choice-free `decide` witness! -/
theorem kpr_finite_width_catalog_decide :
    ([1, 2, 3, 4, 5, 6, 7, 8].all fun m =>
      (balElimTreePath m).validOn (patternPath m) &&
      decide ((balElimTreePath m).height = Nat.log2 m + 1) &&
      (canonPathDecomp m).validOn (patternPath m) (if m ≤ 1 then 0 else 1)) = true ∧
    ([0, 1, 2, 3].all fun h =>
      (ternaryTreePathDecomp h).validOn (ternaryTreeGraph h) h) = true := by
  constructor <;> decide

/-- Active vertex boundary of an edge subset `A ⊆ E(G)` in a `PatternGraph`:
vertices incident to at least one edge inside `A` and at least one edge outside `A`. -/
def patternBoundaryVerts (G : PatternGraph) (A : Finset (Fin G.edges.length)) :
    Finset (Fin G.numV) :=
  Finset.univ.filter fun v =>
    (∃ e ∈ A, v.val = (G.edges[e]).1 ∨ v.val = (G.edges[e]).2) ∧
    (∃ e : Fin G.edges.length, e ∉ A ∧ (v.val = (G.edges[e]).1 ∨ v.val = (G.edges[e]).2))

/-- Indexed edge lookup in `ternaryTreeEdges h` without parenthesized-bracket syntax. -/
private abbrev tEdgeAt (h idx : Nat) (hi : idx < (ternaryTreeEdges h).length) : Nat × Nat :=
  let es := ternaryTreeEdges h
  es[idx]'hi

private theorem ternaryTreeEdges_getElem_branch (h : Nat) (k : Fin 3)
    (i : Fin (ternaryTreeEdges h).length)
    (hi : 3 + k.val * (ternaryTreeEdges h).length + i.val < (ternaryTreeEdges (h + 1)).length) :
    tEdgeAt (h + 1) (3 + k.val * (ternaryTreeEdges h).length + i.val) hi =
      ((tEdgeAt h i.val i.isLt).1 + (1 + k.val * ternaryVertCount h),
       (tEdgeAt h i.val i.isLt).2 + (1 + k.val * ternaryVertCount h)) := by
  let n := ternaryVertCount h
  let sub := ternaryTreeEdges h
  let b0 : List (Nat × Nat) := [(0, 1), (0, 1 + n), (0, 1 + 2 * n)]
  let s1 := sub.map (fun e => (e.1 + 1, e.2 + 1))
  let s2 := sub.map (fun e => (e.1 + 1 + n, e.2 + 1 + n))
  let s3 := sub.map (fun e => (e.1 + 1 + 2 * n, e.2 + 1 + 2 * n))
  let b12 := b0 ++ s1
  let b123 := b12 ++ s2
  let b1234 := b123 ++ s3
  have hb0 : b0.length = 3 := rfl
  have hlen1 : s1.length = (ternaryTreeEdges h).length := List.length_map _
  have hlen2 : s2.length = (ternaryTreeEdges h).length := List.length_map _
  have hlen3 : s3.length = (ternaryTreeEdges h).length := List.length_map _
  have h12 : b12.length = 3 + (ternaryTreeEdges h).length := by
    dsimp only [b12]; rw [List.length_append, hb0, hlen1]
  have h123 : b123.length = 3 + 2 * (ternaryTreeEdges h).length := by
    dsimp only [b123]; rw [List.length_append, h12, hlen2]; omega
  let es1 := ternaryTreeEdges (h + 1)
  have hdef : es1 = b1234 := rfl
  fin_cases k
  · have hi0 : 3 + i.val < (ternaryTreeEdges (h + 1)).length := by
      simpa only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] using hi
    have hlt_a : 3 + i.val < b123.length := by
      have hi_sub := i.isLt; rw [h123]; omega
    have hlt_b : 3 + i.val < b12.length := by
      have hi_sub := i.isLt; rw [h12]; omega
    have hlt_c : b0.length ≤ 3 + i.val := by rw [hb0]; omega
    have hi_lt : 3 + i.val < b1234.length := hdef ▸ hi0
    have hsr : 3 + i.val - b0.length < s1.length := by
      rw [hlen1, hb0]; have hi_sub := i.isLt; omega
    change es1[3 + 0 * (ternaryTreeEdges h).length + i.val]'hi =
      ((sub[i.val]'i.isLt).1 + (1 + 0 * n), (sub[i.val]'i.isLt).2 + (1 + 0 * n))
    simp only [Nat.zero_mul, Nat.add_zero]
    calc es1[3 + i.val]'hi0
        = b1234[3 + i.val]'hi_lt := rfl
      _ = b123[3 + i.val]'hlt_a := List.getElem_append_left hlt_a
      _ = b12[3 + i.val]'hlt_b := List.getElem_append_left hlt_b
      _ = s1[3 + i.val - b0.length]'hsr := List.getElem_append_right hlt_c
      _ = ((sub[i.val]'i.isLt).1 + 1, (sub[i.val]'i.isLt).2 + 1) := by
            have hidx : 3 + i.val - b0.length = i.val := by rw [hb0]; omega
            simp only [hidx, s1, List.getElem_map]
  · have hi1 : 3 + (ternaryTreeEdges h).length + i.val < (ternaryTreeEdges (h + 1)).length := by
      simpa only [Fin.val_one, Nat.one_mul] using hi
    have hlt_a : 3 + (ternaryTreeEdges h).length + i.val < b123.length := by
      have hi_sub := i.isLt; rw [h123]; omega
    have hlt_b : b12.length ≤ 3 + (ternaryTreeEdges h).length + i.val := by rw [h12]; omega
    have hi_lt : 3 + (ternaryTreeEdges h).length + i.val < b1234.length := hdef ▸ hi1
    have hsr : 3 + (ternaryTreeEdges h).length + i.val - b12.length < s2.length := by
      rw [hlen2, h12]; have hi_sub := i.isLt; omega
    change es1[3 + 1 * (ternaryTreeEdges h).length + i.val]'hi =
      ((sub[i.val]'i.isLt).1 + (1 + 1 * n), (sub[i.val]'i.isLt).2 + (1 + 1 * n))
    simp only [Nat.one_mul]
    calc es1[3 + (ternaryTreeEdges h).length + i.val]'hi1
        = b1234[3 + (ternaryTreeEdges h).length + i.val]'hi_lt := rfl
      _ = b123[3 + (ternaryTreeEdges h).length + i.val]'hlt_a := List.getElem_append_left hlt_a
      _ = s2[3 + (ternaryTreeEdges h).length + i.val - b12.length]'hsr :=
            List.getElem_append_right hlt_b
      _ = ((sub[i.val]'i.isLt).1 + (1 + n), (sub[i.val]'i.isLt).2 + (1 + n)) := by
            have hidx : 3 + (ternaryTreeEdges h).length + i.val - b12.length = i.val := by
              rw [h12]; omega
            simp only [hidx, s2, List.getElem_map]
            exact Prod.ext (by omega) (by omega)
  · have hi2 : 3 + 2 * (ternaryTreeEdges h).length + i.val <
        (ternaryTreeEdges (h + 1)).length := by
      simpa using hi
    have hlt_a : b123.length ≤ 3 + 2 * (ternaryTreeEdges h).length + i.val := by
      rw [h123]; omega
    have hi_lt : 3 + 2 * (ternaryTreeEdges h).length + i.val < b1234.length := hdef ▸ hi2
    have hsr : 3 + 2 * (ternaryTreeEdges h).length + i.val - b123.length < s3.length := by
      rw [hlen3, h123]; have hi_sub := i.isLt; omega
    change es1[3 + 2 * (ternaryTreeEdges h).length + i.val]'hi2 =
      ((sub[i.val]'i.isLt).1 + (1 + 2 * n), (sub[i.val]'i.isLt).2 + (1 + 2 * n))
    calc es1[3 + 2 * (ternaryTreeEdges h).length + i.val]'hi2
        = b1234[3 + 2 * (ternaryTreeEdges h).length + i.val]'hi_lt := rfl
      _ = s3[3 + 2 * (ternaryTreeEdges h).length + i.val - b123.length]'hsr :=
            List.getElem_append_right hlt_a
      _ = ((sub[i.val]'i.isLt).1 + (1 + 2 * n), (sub[i.val]'i.isLt).2 + (1 + 2 * n)) := by
            have hidx : 3 + 2 * (ternaryTreeEdges h).length + i.val - b123.length = i.val := by
              rw [h123]; omega
            simp only [hidx, s3, List.getElem_map]
            exact Prod.ext (by omega) (by omega)

private theorem ternaryTreeEdges_getElem_bridge (h : Nat) (k : Fin 3)
    (hk : k.val < (ternaryTreeEdges (h + 1)).length) :
    tEdgeAt (h + 1) k.val hk = (0, 1 + k.val * ternaryVertCount h) := by
  let n := ternaryVertCount h
  let sub := ternaryTreeEdges h
  let b0 : List (Nat × Nat) := [(0, 1), (0, 1 + n), (0, 1 + 2 * n)]
  let s1 := sub.map (fun e => (e.1 + 1, e.2 + 1))
  let s2 := sub.map (fun e => (e.1 + 1 + n, e.2 + 1 + n))
  let s3 := sub.map (fun e => (e.1 + 1 + 2 * n, e.2 + 1 + 2 * n))
  let b12 := b0 ++ s1
  let b123 := b12 ++ s2
  let b1234 := b123 ++ s3
  have hb0 : b0.length = 3 := rfl
  have h12 : b12.length = 3 + (ternaryTreeEdges h).length := by
    dsimp only [b12]; rw [List.length_append, hb0, List.length_map]
  have h123 : b123.length = 3 + 2 * (ternaryTreeEdges h).length := by
    dsimp only [b123]; rw [List.length_append, h12, List.length_map]
    change 3 + (ternaryTreeEdges h).length + (ternaryTreeEdges h).length =
      3 + 2 * (ternaryTreeEdges h).length
    omega
  let es1 := ternaryTreeEdges (h + 1)
  have hdef : es1 = b1234 := rfl
  fin_cases k
  · have hlt0 : 0 < b0.length := by rw [hb0]; decide
    have hlt12 : 0 < b12.length := by rw [h12]; omega
    have hlt123 : 0 < b123.length := by rw [h123]; omega
    have hk0 : 0 < (ternaryTreeEdges (h + 1)).length := by simpa using hk
    change es1[0]'hk0 = (0, 1 + 0 * n)
    calc es1[0]'hk0
        = b1234[0]'(hdef ▸ hk0) := rfl
      _ = b123[0]'hlt123 := List.getElem_append_left hlt123
      _ = b12[0]'hlt12 := List.getElem_append_left hlt12
      _ = b0[0]'hlt0 := List.getElem_append_left hlt0
      _ = (0, 1 + 0 * n) := by
            simp only [b0, List.getElem_cons_zero, Nat.zero_mul, Nat.add_zero]
  · have hlt0 : 1 < b0.length := by rw [hb0]; decide
    have hlt12 : 1 < b12.length := by rw [h12]; omega
    have hlt123 : 1 < b123.length := by rw [h123]; omega
    have hk1 : 1 < (ternaryTreeEdges (h + 1)).length := by simpa using hk
    change es1[1]'hk1 = (0, 1 + 1 * n)
    calc es1[1]'hk1
        = b1234[1]'(hdef ▸ hk1) := rfl
      _ = b123[1]'hlt123 := List.getElem_append_left hlt123
      _ = b12[1]'hlt12 := List.getElem_append_left hlt12
      _ = b0[1]'hlt0 := List.getElem_append_left hlt0
      _ = (0, 1 + 1 * n) := by
            simp only [b0, List.getElem_cons_succ, List.getElem_cons_zero, Nat.one_mul]
  · have hlt0 : 2 < b0.length := by rw [hb0]; decide
    have hlt12 : 2 < b12.length := by rw [h12]; omega
    have hlt123 : 2 < b123.length := by rw [h123]; omega
    have hk2 : 2 < (ternaryTreeEdges (h + 1)).length := by simpa using hk
    change es1[2]'hk2 = (0, 1 + 2 * n)
    calc es1[2]'hk2
        = b1234[2]'(hdef ▸ hk2) := rfl
      _ = b123[2]'hlt123 := List.getElem_append_left hlt123
      _ = b12[2]'hlt12 := List.getElem_append_left hlt12
      _ = b0[2]'hlt0 := List.getElem_append_left hlt0
      _ = (0, 1 + 2 * n) := by
            simp only [b0, List.getElem_cons_succ, List.getElem_cons_zero]

/-- Monochromatic tree-propagation lemma on `T_3(h)` with an external root-bridge bit `rootBit`:
if no vertex in `T_3(h)` has an edge incident with bit `true` and an edge incident with bit `false`
(counting `rootBit` on vertex `0`), then every edge in `T_3(h)` has bit equal to `rootBit`. -/
private theorem ternary_no_active_forces_const :
    ∀ (h : Nat) (bit : Fin (ternaryTreeEdges h).length → Bool) (rootBit : Bool),
      (∀ v : Fin (ternaryVertCount h),
        ¬ ((rootBit = true ∧ v.val = 0 ∨
              ∃ e, bit e = true ∧
                (v.val = (tEdgeAt h e.val e.isLt).1 ∨
                 v.val = (tEdgeAt h e.val e.isLt).2)) ∧
           (rootBit = false ∧ v.val = 0 ∨
              ∃ e, bit e = false ∧
                (v.val = (tEdgeAt h e.val e.isLt).1 ∨
                 v.val = (tEdgeAt h e.val e.isLt).2)))) →
      ∀ e : Fin (ternaryTreeEdges h).length, bit e = rootBit
  | 0, bit, _, _, e => Fin.elim0 (e.cast (by rfl))
  | h + 1, bit, rootBit, hno, e => by
      have hlen : (ternaryTreeEdges (h + 1)).length = 3 + 3 * (ternaryTreeEdges h).length := by
        rw [ternaryTreeEdges_length, ternaryTreeEdges_length]; rfl
      let b0 := bit ⟨0, by omega⟩
      let b1 := bit ⟨1, by omega⟩
      let b2 := bit ⟨2, by omega⟩
      have hroot_no := hno ⟨0, by dsimp [ternaryVertCount]; omega⟩
      have he0 : tEdgeAt (h + 1) 0 (by omega) = (0, 1) := by
        simpa using ternaryTreeEdges_getElem_bridge h 0 (by omega)
      have he1 : tEdgeAt (h + 1) 1 (by omega) = (0, 1 + ternaryVertCount h) := by
        simpa using ternaryTreeEdges_getElem_bridge h 1 (by omega)
      have he2 : tEdgeAt (h + 1) 2 (by omega) = (0, 1 + 2 * ternaryVertCount h) := by
        simpa using ternaryTreeEdges_getElem_bridge h 2 (by omega)
      have he0_fst : (tEdgeAt (h + 1) 0 (by omega)).1 = 0 := congrArg Prod.fst he0
      have he1_fst : (tEdgeAt (h + 1) 1 (by omega)).1 = 0 := congrArg Prod.fst he1
      have he2_fst : (tEdgeAt (h + 1) 2 (by omega)).1 = 0 := congrArg Prod.fst he2
      have hb0_eq : b0 = rootBit := by
        by_contra hne
        cases hr : rootBit <;> cases hb : b0
        · exact hne (hr.symm ▸ hb)
        · exact hroot_no ⟨Or.inr ⟨⟨0, by omega⟩, hb, Or.inl he0_fst⟩, Or.inl ⟨hr, rfl⟩⟩
        · exact hroot_no ⟨Or.inl ⟨hr, rfl⟩, Or.inr ⟨⟨0, by omega⟩, hb, Or.inl he0_fst⟩⟩
        · exact hne (hr.symm ▸ hb)
      have hb1_eq : b1 = rootBit := by
        by_contra hne
        cases hr : rootBit <;> cases hb : b1
        · exact hne (hr.symm ▸ hb)
        · exact hroot_no ⟨Or.inr ⟨⟨1, by omega⟩, hb, Or.inl he1_fst⟩, Or.inl ⟨hr, rfl⟩⟩
        · exact hroot_no ⟨Or.inl ⟨hr, rfl⟩, Or.inr ⟨⟨1, by omega⟩, hb, Or.inl he1_fst⟩⟩
        · exact hne (hr.symm ▸ hb)
      have hb2_eq : b2 = rootBit := by
        by_contra hne
        cases hr : rootBit <;> cases hb : b2
        · exact hne (hr.symm ▸ hb)
        · exact hroot_no ⟨Or.inr ⟨⟨2, by omega⟩, hb, Or.inl he2_fst⟩, Or.inl ⟨hr, rfl⟩⟩
        · exact hroot_no ⟨Or.inl ⟨hr, rfl⟩, Or.inr ⟨⟨2, by omega⟩, hb, Or.inl he2_fst⟩⟩
        · exact hne (hr.symm ▸ hb)
      have hpos_v : 1 ≤ ternaryVertCount h := by
        rw [← ternaryEdgeCount_add_one h]; exact Nat.le_add_left 1 _
      have he0_snd : (tEdgeAt (h + 1) 0 (by omega)).2 = 1 := congrArg Prod.snd he0
      have he1_snd : (tEdgeAt (h + 1) 1 (by omega)).2 = 1 + ternaryVertCount h :=
        congrArg Prod.snd he1
      have he2_snd : (tEdgeAt (h + 1) 2 (by omega)).2 = 1 + 2 * ternaryVertCount h :=
        congrArg Prod.snd he2
      have subNo : ∀ (off : Nat) (hoff : off + ternaryVertCount h ≤ ternaryVertCount (h + 1))
          (edgeOff : Nat) (hedgeOff : edgeOff + (ternaryTreeEdges h).length ≤ (ternaryTreeEdges (h + 1)).length),
          (∀ k (hk : k < (ternaryTreeEdges h).length),
            tEdgeAt (h + 1) (edgeOff + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk edgeOff) hedgeOff) =
              ((tEdgeAt h k hk).1 + off, (tEdgeAt h k hk).2 + off)) →
          ∀ (bRootIdx : Nat) (hbRootIdx : bRootIdx < (ternaryTreeEdges (h + 1)).length),
            bit ⟨bRootIdx, hbRootIdx⟩ = rootBit →
            (tEdgeAt (h + 1) bRootIdx hbRootIdx).2 = off →
            ∀ f : Fin (ternaryTreeEdges h).length,
              bit ⟨edgeOff + f.val,
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left f.isLt edgeOff) hedgeOff⟩ = rootBit := by
        intro off hoff edgeOff hedgeOff hshift bRootIdx hbRootIdx hbRootVal hbRootEnd
        exact ternary_no_active_forces_const h
          (fun f => bit ⟨edgeOff + f.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left f.isLt edgeOff) hedgeOff⟩)
          rootBit (by
          intro v ⟨hT, hF⟩
          have hv_lt : v.val + off < ternaryVertCount (h + 1) := by
            have := v.isLt; omega
          refine hno ⟨v.val + off, hv_lt⟩ ⟨?_, ?_⟩
          · rcases hT with ⟨hrT, hv0⟩ | ⟨f, hfB, hfv⟩
            · refine Or.inr ⟨⟨bRootIdx, hbRootIdx⟩, ?_, Or.inr ?_⟩
              · rw [hbRootVal, hrT]
              · exact show v.val + off = (tEdgeAt (h + 1) bRootIdx hbRootIdx).2 by
                  rw [hv0, Nat.zero_add, hbRootEnd]
            · have hf_lt : edgeOff + f.val < (ternaryTreeEdges (h + 1)).length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left f.isLt edgeOff) hedgeOff
              refine Or.inr ⟨⟨edgeOff + f.val, hf_lt⟩, hfB, ?_⟩
              have hs := hshift f.val f.isLt
              rcases hfv with h1 | h2
              · exact Or.inl (by rw [congrArg Prod.fst hs, ← h1])
              · exact Or.inr (by rw [congrArg Prod.snd hs, ← h2])
          · rcases hF with ⟨hrF, hv0⟩ | ⟨f, hfB, hfv⟩
            · refine Or.inr ⟨⟨bRootIdx, hbRootIdx⟩, ?_, Or.inr ?_⟩
              · rw [hbRootVal, hrF]
              · exact show v.val + off = (tEdgeAt (h + 1) bRootIdx hbRootIdx).2 by
                  rw [hv0, Nat.zero_add, hbRootEnd]
            · have hf_lt : edgeOff + f.val < (ternaryTreeEdges (h + 1)).length :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left f.isLt edgeOff) hedgeOff
              refine Or.inr ⟨⟨edgeOff + f.val, hf_lt⟩, hfB, ?_⟩
              have hs := hshift f.val f.isLt
              rcases hfv with h1 | h2
              · exact Or.inl (by rw [congrArg Prod.fst hs, ← h1])
              · exact Or.inr (by rw [congrArg Prod.snd hs, ← h2]))
      have hget1 : ∀ k (hk : k < (ternaryTreeEdges h).length),
          tEdgeAt (h + 1) (3 + k) (by omega) =
            ((tEdgeAt h k hk).1 + 1, (tEdgeAt h k hk).2 + 1) :=
        fun k hk => by simpa using ternaryTreeEdges_getElem_branch h 0 ⟨k, hk⟩ (by omega)
      have hget2 : ∀ k (hk : k < (ternaryTreeEdges h).length),
          tEdgeAt (h + 1) (3 + (ternaryTreeEdges h).length + k) (by omega) =
            ((tEdgeAt h k hk).1 + (1 + ternaryVertCount h),
             (tEdgeAt h k hk).2 + (1 + ternaryVertCount h)) :=
        fun k hk => by
          simpa [Nat.add_assoc] using ternaryTreeEdges_getElem_branch h 1 ⟨k, hk⟩ (by omega)
      have hget3 : ∀ k (hk : k < (ternaryTreeEdges h).length),
          tEdgeAt (h + 1) (3 + 2 * (ternaryTreeEdges h).length + k) (by omega) =
            ((tEdgeAt h k hk).1 + (1 + 2 * ternaryVertCount h),
             (tEdgeAt h k hk).2 + (1 + 2 * ternaryVertCount h)) :=
        fun k hk => by
          simpa [Nat.add_assoc] using ternaryTreeEdges_getElem_branch h 2 ⟨k, hk⟩ (by omega)
      have ih1 := subNo 1 (by dsimp [ternaryVertCount]; omega) 3 (by omega) hget1 0 (by omega)
        hb0_eq he0_snd
      have ih2 := subNo (1 + ternaryVertCount h) (by dsimp [ternaryVertCount]; omega)
        (3 + (ternaryTreeEdges h).length) (by omega) hget2 1 (by omega) hb1_eq he1_snd
      have ih3 := subNo (1 + 2 * ternaryVertCount h) (by dsimp [ternaryVertCount]; omega)
        (3 + 2 * (ternaryTreeEdges h).length) (by omega) hget3 2 (by omega) hb2_eq he2_snd
      rcases e with ⟨idx, hidx⟩
      by_cases hi0 : idx = 0
      · subst hi0; exact hb0_eq
      · by_cases hi1 : idx = 1
        · subst hi1; exact hb1_eq
        · by_cases hi2 : idx = 2
          · subst hi2; exact hb2_eq
          · by_cases hs1 : idx < 3 + (ternaryTreeEdges h).length
            · have := ih1 ⟨idx - 3, by omega⟩
              simpa [show 3 + (idx - 3) = idx from by omega] using this
            · by_cases hs2 : idx < 3 + 2 * (ternaryTreeEdges h).length
              · have := ih2 ⟨idx - (3 + (ternaryTreeEdges h).length), by omega⟩
                simpa [show 3 + (ternaryTreeEdges h).length +
                  (idx - (3 + (ternaryTreeEdges h).length)) = idx from by omega] using this
              · have := ih3 ⟨idx - (3 + 2 * (ternaryTreeEdges h).length), by omega⟩
                simpa [show 3 + 2 * (ternaryTreeEdges h).length +
                  (idx - (3 + 2 * (ternaryTreeEdges h).length)) = idx from by omega] using this

private theorem firstHit_monotone_sweep {α : Type*} [Fintype α] [DecidableEq α]
    (S : Nat → Finset α) (L : Nat)
    (h0 : S 0 = ∅) (hmono : ∀ t < L, S t ⊆ S (t + 1))
    (hstep : ∀ t < L, (S (t + 1) \ S t).card ≤ 1)
    (P : Finset α → Prop) (hP0 : ¬ P ∅) (hPL : P (S L)) :
    ∃ t ≤ L, t ≥ 1 ∧ ¬ P (S (t - 1)) ∧ P (S t) ∧ (S t \ S (t - 1)).card = 1 := by
  classical
  have hex : ∃ t, t ≤ L ∧ P (S t) := ⟨L, le_rfl, hPL⟩
  let t := Nat.find hex
  have ht_spec : t ≤ L ∧ P (S t) := Nat.find_spec hex
  have ht_pos : 1 ≤ t := by
    by_contra hlt
    have ht0 : t = 0 := by omega
    rw [ht0, h0] at ht_spec
    exact hP0 ht_spec.2
  have ht_prev : ¬ P (S (t - 1)) := by
    intro hprev
    have := Nat.find_min hex (by omega : t - 1 < t)
    exact this ⟨by omega, hprev⟩
  have hsub : S (t - 1) ⊆ S t := by
    have := hmono (t - 1) (by omega)
    rwa [show t - 1 + 1 = t from by omega] at this
  have hcard_le : (S t \ S (t - 1)).card ≤ 1 := by
    have := hstep (t - 1) (by omega)
    rwa [show t - 1 + 1 = t from by omega] at this
  have hcard_pos : 1 ≤ (S t \ S (t - 1)).card := by
    refine Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr ?_))
    intro hle
    have heq : S t = S (t - 1) := Finset.Subset.antisymm hle hsub
    exact ht_prev (heq ▸ ht_spec.2)
  exact ⟨t, ht_spec.1, ht_pos, ht_prev, ht_spec.2, Nat.le_antisymm hcard_le hcard_pos⟩

private theorem fin3_exists_mid_branch (s f : Fin 3 → Nat)
    (hs_inj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → s k₁ ≠ s k₂)
    (hf_inj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → f k₁ ≠ f k₂) :
    ∃ a b c : Fin 3, b ≠ a ∧ b ≠ c ∧ s a < s b ∧ f b < f c ∧
      (∀ k, s a ≤ s k) ∧ (∀ k, f k ≤ f c) := by
  let a : Fin 3 :=
    if s 0 ≤ s 1 then (if s 0 ≤ s 2 then 0 else 2) else (if s 1 ≤ s 2 then 1 else 2)
  let c : Fin 3 :=
    if f 1 ≤ f 0 then (if f 2 ≤ f 0 then 0 else 2) else (if f 2 ≤ f 1 then 1 else 2)
  have ha_le : ∀ k : Fin 3, s a ≤ s k := by
    intro k
    have hs01 : s a ≤ s 0 ∧ s a ≤ s 1 ∧ s a ≤ s 2 := by
      dsimp only [a]; split_ifs <;> omega
    rcases k with ⟨kv, hkv⟩
    interval_cases kv
    · exact hs01.1
    · exact hs01.2.1
    · exact hs01.2.2
  have hc_ge : ∀ k : Fin 3, f k ≤ f c := by
    intro k
    have hf01 : f 0 ≤ f c ∧ f 1 ≤ f c ∧ f 2 ≤ f c := by
      dsimp only [c]; split_ifs <;> omega
    rcases k with ⟨kv, hkv⟩
    interval_cases kv
    · exact hf01.1
    · exact hf01.2.1
    · exact hf01.2.2
  have hpick : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by
    intro x y
    fin_cases x <;> fin_cases y <;> first
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  obtain ⟨b, hba, hbc⟩ := hpick a c
  have hsab : s a < s b := Nat.lt_of_le_of_ne (ha_le b) (hs_inj a b (Ne.symm hba))
  have hfbc : f b < f c := Nat.lt_of_le_of_ne (hc_ge b) (hf_inj b c hbc)
  exact ⟨a, b, c, hba, hbc, hsab, hfbc, ha_le, hc_ge⟩

private theorem ternaryBranch_force_const (H : Nat)
    (A : Finset (Fin (ternaryTreeGraph (H + 1)).edges.length)) (k : Fin 3)
    (hkno : ¬ ∃ v : Fin (ternaryVertCount H),
      (⟨1 + k.val * ternaryVertCount H + v.val, by
        have hk' : k.val ≤ 2 := Nat.le_of_lt_succ k.isLt
        have hv : v.val < ternaryVertCount H := v.isLt
        change 1 + k.val * ternaryVertCount H + v.val < 1 + 3 * ternaryVertCount H
        nlinarith⟩ : Fin (ternaryTreeGraph (H + 1)).numV) ∈
        patternBoundaryVerts (ternaryTreeGraph (H + 1)) A) :
    have hlen : (ternaryTreeGraph (H + 1)).edges.length = 3 + 3 * (ternaryTreeEdges H).length := by
      change (ternaryTreeEdges (H + 1)).length = 3 + 3 * (ternaryTreeEdges H).length
      rw [ternaryTreeEdges_length, ternaryTreeEdges_length]; rfl
    let bE : Fin (ternaryTreeGraph (H + 1)).edges.length := ⟨k.val, by have := k.isLt; omega⟩
    let sE (i : Fin (ternaryTreeEdges H).length) : Fin (ternaryTreeGraph (H + 1)).edges.length :=
      ⟨3 + k.val * (ternaryTreeEdges H).length + i.val, by
        have hk' : k.val ≤ 2 := Nat.le_of_lt_succ k.isLt
        have hi : i.val < (ternaryTreeEdges H).length := i.isLt
        have : k.val * (ternaryTreeEdges H).length ≤ 2 * (ternaryTreeEdges H).length :=
          Nat.mul_le_mul_right _ hk'
        omega⟩
    ∀ i : Fin (ternaryTreeEdges H).length, (sE i ∈ A ↔ bE ∈ A) := by
  intro hlen bE sE i
  let rootBit : Bool := decide (bE ∈ A)
  let bit (i' : Fin (ternaryTreeEdges H).length) : Bool := decide (sE i' ∈ A)
  have hno_k : ∀ v : Fin (ternaryVertCount H),
      ¬ ((rootBit = true ∧ v.val = 0 ∨
            ∃ e : Fin (ternaryTreeEdges H).length, bit e = true ∧
              (v.val = (tEdgeAt H e.val e.isLt).1 ∨
               v.val = (tEdgeAt H e.val e.isLt).2)) ∧
         (rootBit = false ∧ v.val = 0 ∨
            ∃ e : Fin (ternaryTreeEdges H).length, bit e = false ∧
              (v.val = (tEdgeAt H e.val e.isLt).1 ∨
               v.val = (tEdgeAt H e.val e.isLt).2))) := by
    intro v ⟨hT, hF⟩
    apply hkno
    refine ⟨v, ?_⟩
    rw [patternBoundaryVerts, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rcases hT with ⟨hrT, _⟩ | ⟨e, heT, hev⟩
      · refine ⟨bE, of_decide_eq_true hrT, Or.inr ?_⟩
        have hbr := ternaryTreeEdges_getElem_bridge H k bE.isLt
        have hb_eq : (ternaryTreeGraph (H + 1)).edges[bE] =
            tEdgeAt (H + 1) k.val bE.isLt := rfl
        change 1 + k.val * ternaryVertCount H + v.val =
          ((ternaryTreeGraph (H + 1)).edges[bE]).2
        rw [hb_eq, hbr]
        omega
      · refine ⟨sE e, of_decide_eq_true heT, ?_⟩
        have hsh := ternaryTreeEdges_getElem_branch H k e (sE e).isLt
        have hs_eq : (ternaryTreeGraph (H + 1)).edges[sE e] =
            tEdgeAt (H + 1) (3 + k.val * (ternaryTreeEdges H).length + e.val) (sE e).isLt :=
          rfl
        change 1 + k.val * ternaryVertCount H + v.val =
            ((ternaryTreeGraph (H + 1)).edges[sE e]).1 ∨
          1 + k.val * ternaryVertCount H + v.val =
            ((ternaryTreeGraph (H + 1)).edges[sE e]).2
        rw [hs_eq, hsh]
        rcases hev with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · rcases hF with ⟨hrF, _⟩ | ⟨e, heF, hev⟩
      · refine ⟨bE, of_decide_eq_false hrF, Or.inr ?_⟩
        have hbr := ternaryTreeEdges_getElem_bridge H k bE.isLt
        have hb_eq : (ternaryTreeGraph (H + 1)).edges[bE] =
            tEdgeAt (H + 1) k.val bE.isLt := rfl
        change 1 + k.val * ternaryVertCount H + v.val =
          ((ternaryTreeGraph (H + 1)).edges[bE]).2
        rw [hb_eq, hbr]
        omega
      · refine ⟨sE e, of_decide_eq_false heF, ?_⟩
        have hsh := ternaryTreeEdges_getElem_branch H k e (sE e).isLt
        have hs_eq : (ternaryTreeGraph (H + 1)).edges[sE e] =
            tEdgeAt (H + 1) (3 + k.val * (ternaryTreeEdges H).length + e.val) (sE e).isLt :=
          rfl
        change 1 + k.val * ternaryVertCount H + v.val =
            ((ternaryTreeGraph (H + 1)).edges[sE e]).1 ∨
          1 + k.val * ternaryVertCount H + v.val =
            ((ternaryTreeGraph (H + 1)).edges[sE e]).2
        rw [hs_eq, hsh]
        rcases hev with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have heqB := ternary_no_active_forces_const H bit rootBit hno_k i
  dsimp only [bit, rootBit] at heqB
  simp only [decide_eq_decide] at heqB
  exact heqB

private theorem ternaryTree_step_combine (H : Nat)
    (A : Finset (Fin (ternaryTreeGraph (H + 1)).edges.length))
    (Sb : Finset (Fin (ternaryTreeGraph H).edges.length))
    (a b c : Fin 3) (hba : b ≠ a) (hbc : b ≠ c)
    (htH : H ≤ (patternBoundaryVerts (ternaryTreeGraph H) Sb).card)
    (hSb_eq : ∀ i : Fin (ternaryTreeEdges H).length,
      (⟨i.val, by change i.val < (ternaryTreeEdges H).length; exact i.isLt⟩ :
        Fin (ternaryTreeGraph H).edges.length) ∈ Sb ↔
      (⟨3 + b.val * (ternaryTreeEdges H).length + i.val, by
        have hlt1 : (ternaryTreeEdges (H + 1)).length = 3 + 3 * (ternaryTreeEdges H).length := by
          rw [ternaryTreeEdges_length, ternaryTreeEdges_length]; rfl
        have hb : b.val ≤ 2 := Nat.le_of_lt_succ b.isLt
        have hi : i.val < (ternaryTreeEdges H).length := i.isLt
        have : b.val * (ternaryTreeEdges H).length ≤ 2 * (ternaryTreeEdges H).length :=
          Nat.mul_le_mul_right _ hb
        change 3 + b.val * (ternaryTreeEdges H).length + i.val < (ternaryTreeEdges (H + 1)).length
        omega⟩ : Fin (ternaryTreeGraph (H + 1)).edges.length) ∈ A)
    (hBa_nonempty : (A ∩ insert ⟨a.val, by
      change a.val < (ternaryTreeEdges (H + 1)).length
      rw [ternaryTreeEdges_length]; dsimp [ternaryEdgeCount]; have := a.isLt; omega⟩
      (Finset.univ.image fun i : Fin (ternaryTreeEdges H).length =>
        ⟨3 + a.val * (ternaryTreeEdges H).length + i.val, by
          have hlt1 : (ternaryTreeEdges (H + 1)).length = 3 + 3 * (ternaryTreeEdges H).length := by
            rw [ternaryTreeEdges_length, ternaryTreeEdges_length]; rfl
          have ha : a.val ≤ 2 := Nat.le_of_lt_succ a.isLt
          have hi : i.val < (ternaryTreeEdges H).length := i.isLt
          have : a.val * (ternaryTreeEdges H).length ≤ 2 * (ternaryTreeEdges H).length :=
            Nat.mul_le_mul_right _ ha
          change 3 + a.val * (ternaryTreeEdges H).length + i.val < (ternaryTreeEdges (H + 1)).length
          omega⟩)).Nonempty)
    (hBc_not_sub : ¬ insert ⟨c.val, by
      change c.val < (ternaryTreeEdges (H + 1)).length
      rw [ternaryTreeEdges_length]; dsimp [ternaryEdgeCount]; have := c.isLt; omega⟩
      (Finset.univ.image fun i : Fin (ternaryTreeEdges H).length =>
        ⟨3 + c.val * (ternaryTreeEdges H).length + i.val, by
          have hlt1 : (ternaryTreeEdges (H + 1)).length = 3 + 3 * (ternaryTreeEdges H).length := by
            rw [ternaryTreeEdges_length, ternaryTreeEdges_length]; rfl
          have hc : c.val ≤ 2 := Nat.le_of_lt_succ c.isLt
          have hi : i.val < (ternaryTreeEdges H).length := i.isLt
          have : c.val * (ternaryTreeEdges H).length ≤ 2 * (ternaryTreeEdges H).length :=
            Nat.mul_le_mul_right _ hc
          change 3 + c.val * (ternaryTreeEdges H).length + i.val < (ternaryTreeEdges (H + 1)).length
          omega⟩) ⊆ A) :
    H + 1 ≤ (patternBoundaryVerts (ternaryTreeGraph (H + 1)) A).card := by
  have hG_len : (ternaryTreeGraph (H + 1)).edges.length =
      3 + 3 * (ternaryTreeEdges H).length := by
    change (ternaryTreeEdges (H + 1)).length = 3 + 3 * (ternaryTreeEdges H).length
    rw [ternaryTreeEdges_length, ternaryTreeEdges_length]; rfl
  have hn_pos : 1 ≤ ternaryVertCount H := by
    rw [← ternaryEdgeCount_add_one H]; exact Nat.le_add_left 1 _
  let sE (k : Fin 3) (i : Fin (ternaryTreeEdges H).length) :
      Fin (ternaryTreeGraph (H + 1)).edges.length :=
    ⟨3 + k.val * (ternaryTreeEdges H).length + i.val, by
      have hk : k.val ≤ 2 := Nat.le_of_lt_succ k.isLt
      have hi : i.val < (ternaryTreeEdges H).length := i.isLt
      have : k.val * (ternaryTreeEdges H).length ≤ 2 * (ternaryTreeEdges H).length :=
        Nat.mul_le_mul_right _ hk
      omega⟩
  let bE (k : Fin 3) : Fin (ternaryTreeGraph (H + 1)).edges.length :=
    ⟨k.val, by have := k.isLt; omega⟩
  let Bvert (v : Fin (ternaryTreeGraph H).numV) : Fin (ternaryTreeGraph (H + 1)).numV :=
    ⟨1 + b.val * ternaryVertCount H + v.val, by
      have hv : v.val < ternaryVertCount H := v.isLt
      have hb : b.val ≤ 2 := Nat.le_of_lt_succ b.isLt
      change 1 + b.val * ternaryVertCount H + v.val < 1 + 3 * ternaryVertCount H
      nlinarith⟩
  have hBvert_inj : Function.Injective Bvert := by
    intro u v huv; ext; have := congrArg Fin.val huv; dsimp [Bvert] at this; omega
  let inB := (patternBoundaryVerts (ternaryTreeGraph H) Sb).image Bvert
  have hinB_sub : inB ⊆ patternBoundaryVerts (ternaryTreeGraph (H + 1)) A := by
    intro v' hv'
    rw [Finset.mem_image] at hv'
    obtain ⟨v, hv, rfl⟩ := hv'
    rw [patternBoundaryVerts, Finset.mem_filter] at hv ⊢
    obtain ⟨_, ⟨e₁, he₁S, he₁v⟩, ⟨e₂, he₂S, he₂v⟩⟩ := hv
    let e1' : Fin (ternaryTreeEdges H).length := ⟨e₁.val, e₁.isLt⟩
    let e2' : Fin (ternaryTreeEdges H).length := ⟨e₂.val, e₂.isLt⟩
    have he₁' : sE b e1' ∈ A := (hSb_eq e1').mp he₁S
    have he₂' : sE b e2' ∉ A := fun hm => he₂S ((hSb_eq e2').mpr hm)
    have hsh1 := ternaryTreeEdges_getElem_branch H b e1' (sE b e1').isLt
    have hsh2 := ternaryTreeEdges_getElem_branch H b e2' (sE b e2').isLt
    refine ⟨Finset.mem_univ _, ⟨sE b e1', he₁', ?_⟩, ⟨sE b e2', he₂', ?_⟩⟩
    · have he1_eq : (ternaryTreeGraph (H + 1)).edges[sE b e1'] =
          tEdgeAt (H + 1) (3 + b.val * (ternaryTreeEdges H).length + e₁.val) (sE b e1').isLt :=
        rfl
      change 1 + b.val * ternaryVertCount H + v.val =
          ((ternaryTreeGraph (H + 1)).edges[sE b e1']).1 ∨
        1 + b.val * ternaryVertCount H + v.val =
          ((ternaryTreeGraph (H + 1)).edges[sE b e1']).2
      rw [he1_eq, hsh1]
      change v.val = (tEdgeAt H e1'.val e1'.isLt).1 ∨
        v.val = (tEdgeAt H e1'.val e1'.isLt).2 at he₁v
      rcases he₁v with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    · have he2_eq : (ternaryTreeGraph (H + 1)).edges[sE b e2'] =
          tEdgeAt (H + 1) (3 + b.val * (ternaryTreeEdges H).length + e₂.val) (sE b e2').isLt :=
        rfl
      change 1 + b.val * ternaryVertCount H + v.val =
          ((ternaryTreeGraph (H + 1)).edges[sE b e2']).1 ∨
        1 + b.val * ternaryVertCount H + v.val =
          ((ternaryTreeGraph (H + 1)).edges[sE b e2']).2
      rw [he2_eq, hsh2]
      change v.val = (tEdgeAt H e2'.val e2'.isLt).1 ∨
        v.val = (tEdgeAt H e2'.val e2'.isLt).2 at he₂v
      rcases he₂v with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  have hcard_inB : H ≤ inB.card := by
    rw [Finset.card_image_of_injective _ hBvert_inj]; exact htH
  have houtB : ∃ w ∈ patternBoundaryVerts (ternaryTreeGraph (H + 1)) A, w ∉ inB := by
    have hnot_inB : ∀ (k : Fin 3), k ≠ b → ∀ (v : Fin (ternaryVertCount H)),
        (⟨1 + k.val * ternaryVertCount H + v.val, by
          have hk : k.val ≤ 2 := Nat.le_of_lt_succ k.isLt
          have hv : v.val < ternaryVertCount H := v.isLt
          change 1 + k.val * ternaryVertCount H + v.val < 1 + 3 * ternaryVertCount H
          nlinarith⟩ : Fin (ternaryTreeGraph (H + 1)).numV) ∉ inB := by
      intro k hkb v hm
      rw [Finset.mem_image] at hm
      obtain ⟨u, _, hu⟩ := hm
      have hv := congrArg Fin.val hu
      dsimp [Bvert] at hv
      have hu_lt : u.val < ternaryVertCount H := u.isLt
      have hv_lt : v.val < ternaryVertCount H := v.isLt
      have hne_val : k.val ≠ b.val := fun h => hkb (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hlt
      · have : k.val + 1 ≤ b.val := hlt; nlinarith
      · have : b.val + 1 ≤ k.val := hlt; nlinarith
    by_cases ha_act : ∃ v : Fin (ternaryVertCount H),
        (⟨1 + a.val * ternaryVertCount H + v.val, by
          have ha' : a.val ≤ 2 := Nat.le_of_lt_succ a.isLt
          have hv : v.val < ternaryVertCount H := v.isLt
          change 1 + a.val * ternaryVertCount H + v.val < 1 + 3 * ternaryVertCount H
          nlinarith⟩ : Fin (ternaryTreeGraph (H + 1)).numV) ∈
          patternBoundaryVerts (ternaryTreeGraph (H + 1)) A
    · obtain ⟨v, hv⟩ := ha_act
      exact ⟨_, hv, hnot_inB a (Ne.symm hba) v⟩
    · by_cases hc_act : ∃ v : Fin (ternaryVertCount H),
          (⟨1 + c.val * ternaryVertCount H + v.val, by
            have hc' : c.val ≤ 2 := Nat.le_of_lt_succ c.isLt
            have hv : v.val < ternaryVertCount H := v.isLt
            change 1 + c.val * ternaryVertCount H + v.val < 1 + 3 * ternaryVertCount H
            nlinarith⟩ : Fin (ternaryTreeGraph (H + 1)).numV) ∈
            patternBoundaryVerts (ternaryTreeGraph (H + 1)) A
      · obtain ⟨v, hv⟩ := hc_act
        exact ⟨_, hv, hnot_inB c (Ne.symm hbc) v⟩
      · have hba_in : bE a ∈ A := by
          by_contra hbn
          obtain ⟨e, he⟩ := hBa_nonempty
          rw [Finset.mem_inter] at he
          rcases Finset.mem_insert.mp he.2 with rfl | hsub
          · exact hbn he.1
          · rw [Finset.mem_image] at hsub
            obtain ⟨i, _, rfl⟩ := hsub
            exact hbn ((ternaryBranch_force_const H A a ha_act i).mp he.1)
        have hbc_out : bE c ∉ A := by
          intro hbin
          apply hBc_not_sub
          intro e he
          rcases Finset.mem_insert.mp he with rfl | hsub
          · exact hbin
          · rw [Finset.mem_image] at hsub
            obtain ⟨i, _, rfl⟩ := hsub
            exact (ternaryBranch_force_const H A c hc_act i).mpr hbin
        have hbr_a := ternaryTreeEdges_getElem_bridge H a (bE a).isLt
        have hbr_c := ternaryTreeEdges_getElem_bridge H c (bE c).isLt
        have hv0_act : (⟨0, by change 0 < 1 + 3 * ternaryVertCount H; omega⟩ :
            Fin (ternaryTreeGraph (H + 1)).numV) ∈
            patternBoundaryVerts (ternaryTreeGraph (H + 1)) A := by
          rw [patternBoundaryVerts, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ⟨bE a, hba_in, Or.inl ?_⟩, ⟨bE c, hbc_out, Or.inl ?_⟩⟩
          · have ha_eq : (ternaryTreeGraph (H + 1)).edges[bE a] =
                tEdgeAt (H + 1) a.val (bE a).isLt := rfl
            change 0 = ((ternaryTreeGraph (H + 1)).edges[bE a]).1
            rw [ha_eq, hbr_a]
          · have hc_eq : (ternaryTreeGraph (H + 1)).edges[bE c] =
                tEdgeAt (H + 1) c.val (bE c).isLt := rfl
            change 0 = ((ternaryTreeGraph (H + 1)).edges[bE c]).1
            rw [hc_eq, hbr_c]
        have hv0_nin : (⟨0, by change 0 < 1 + 3 * ternaryVertCount H; omega⟩ :
            Fin (ternaryTreeGraph (H + 1)).numV) ∉ inB := by
          intro hm
          rw [Finset.mem_image] at hm
          obtain ⟨u, _, hu⟩ := hm
          have := congrArg Fin.val hu
          dsimp [Bvert] at this
          omega
        exact ⟨_, hv0_act, hv0_nin⟩
  obtain ⟨w, hw_act, hw_nin⟩ := houtB
  have hsub_ins : insert w inB ⊆ patternBoundaryVerts (ternaryTreeGraph (H + 1)) A :=
    Finset.insert_subset_iff.mpr ⟨hw_act, hinB_sub⟩
  have hcard_ins : (insert w inB).card = inB.card + 1 := Finset.card_insert_of_notMem hw_nin
  have htot := Finset.card_le_card hsub_ins
  rw [hcard_ins] at htot
  omega

/-- **Scheffler / KPR Complete Ternary Tree Edge-Sweep Vertex-Boundary Bottleneck
(`ternaryTree_edgeSweep_bottleneck`):** for EVERY height `h : Nat` and EVERY gradual
monotone edge sweep of `T_3(h)` (`S_0 = ∅ ⊆ ... ⊆ S_L = E` adding `≤ 1` edge per step),
there exists a time `t ≤ L` with at least `h` active boundary vertices. -/
theorem ternaryTree_edgeSweep_bottleneck :
    ∀ (h L : Nat) (S : Nat → Finset (Fin (ternaryTreeGraph h).edges.length)),
      S 0 = ∅ →
      S L = Finset.univ →
      (∀ t < L, S t ⊆ S (t + 1)) →
      (∀ t < L, (S (t + 1) \ S t).card ≤ 1) →
      ∃ t ≤ L, h ≤ (patternBoundaryVerts (ternaryTreeGraph h) (S t)).card
  | 0, L, _, _, _, _, _ => ⟨0, Nat.zero_le L, Nat.zero_le _⟩
  | 1, L, S, h0, hL, hmono, hstep => by
      have hcard_all : (Finset.univ : Finset (Fin (ternaryTreeGraph 1).edges.length)).card = 3 := by
        have : (ternaryTreeGraph 1).edges.length = 3 := rfl
        rw [Finset.card_fin, this]
      obtain ⟨t, htL, ht1, ht_prev, hne, _⟩ := firstHit_monotone_sweep S L h0 hmono hstep
        (fun A => A.Nonempty) (by simp) (by
          rw [hL, Finset.nonempty_iff_ne_empty]
          intro hE
          have hc := congrArg Finset.card hE
          rw [hcard_all, Finset.card_empty] at hc
          exact absurd hc (by decide))
      have hp0 : S (t - 1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht_prev
      have hdiff : (S t \ S (t - 1)).card ≤ 1 := by
        simpa [show t - 1 + 1 = t from by omega] using hstep (t - 1) (by omega)
      rw [hp0, Finset.sdiff_empty] at hdiff
      have hsdiff_ne : (Finset.univ \ S t).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : S t ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_all]
        omega
      obtain ⟨e1, he1⟩ := hne
      obtain ⟨e2, he2⟩ := hsdiff_ne
      rw [Finset.mem_sdiff] at he2
      have hedg_root : ∀ e : Fin (ternaryTreeGraph 1).edges.length,
          ((ternaryTreeGraph 1).edges[e]).1 = 0 := fun ⟨idx, hidx⟩ => by
        have hlen1 : (ternaryTreeGraph 1).edges.length = 3 := rfl
        rw [hlen1] at hidx
        interval_cases idx <;> rfl
      have hv0 : (⟨0, by decide⟩ : Fin (ternaryTreeGraph 1).numV) ∈
          patternBoundaryVerts (ternaryTreeGraph 1) (S t) := by
        rw [patternBoundaryVerts, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          ⟨e1, he1, Or.inl (hedg_root e1).symm⟩,
          ⟨e2, he2.2, Or.inl (hedg_root e2).symm⟩⟩
      exact ⟨t, htL, Finset.card_pos.mpr ⟨_, hv0⟩⟩
  | h + 2, L, S, h0, hL, hmono, hstep => by
      let H := h + 1
      let G := ternaryTreeGraph (H + 1)
      let Gsub := ternaryTreeGraph H
      let sub := ternaryTreeEdges H
      let m := sub.length
      have hG_len : G.edges.length = 3 + 3 * m := by
        change (ternaryTreeEdges (H + 1)).length = 3 + 3 * sub.length
        rw [ternaryTreeEdges_length, ternaryTreeEdges_length]
        rfl
      have hm_ge3 : 3 ≤ m := by
        change 3 ≤ (ternaryTreeEdges (h + 1)).length
        rw [ternaryTreeEdges_length]
        dsimp [ternaryEdgeCount]
        omega
      let bEdge (k : Fin 3) : Fin G.edges.length := ⟨k.val, by omega⟩
      let sEdge (k : Fin 3) (i : Fin m) : Fin G.edges.length :=
        ⟨3 + k.val * m + i.val, by
          have hk : k.val ≤ 2 := Nat.le_of_lt_succ k.isLt
          have hi : i.val < m := i.isLt
          have : k.val * m ≤ 2 * m := Nat.mul_le_mul_right m hk
          omega⟩
      let SubSet (k : Fin 3) : Finset (Fin G.edges.length) := Finset.univ.image (sEdge k)
      let Bk (k : Fin 3) : Finset (Fin G.edges.length) := insert (bEdge k) (SubSet k)
      have hBk_ne : ∀ k, (Bk k).Nonempty := fun k => ⟨bEdge k, Finset.mem_insert_self _ _⟩
      have hSub_card : ∀ k, (SubSet k).card = m := fun k => by
        rw [Finset.card_image_of_injective _ (fun i j hij => by
          ext; have := congrArg Fin.val hij; dsimp [sEdge] at this; omega), Finset.card_fin]
      have hBk_card : ∀ k, 2 ≤ (Bk k).card := fun k => by
        have hb_nin : bEdge k ∉ SubSet k := by
          intro hm
          rw [Finset.mem_image] at hm
          obtain ⟨i, _, hi⟩ := hm
          have hv := congrArg Fin.val hi
          dsimp [sEdge, bEdge] at hv
          omega
        rw [Finset.card_insert_of_notMem hb_nin, hSub_card k]
        omega
      have hBk_disj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Disjoint (Bk k₁) (Bk k₂) := by
        intro k₁ k₂ hne
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_insert.mp he1 with rfl | h1
        · rcases Finset.mem_insert.mp he2 with hb | h2
          · exact hne (Fin.ext (by have := congrArg Fin.val hb; dsimp [bEdge] at this; omega))
          · rw [Finset.mem_image] at h2; obtain ⟨i, _, hi⟩ := h2
            have := congrArg Fin.val hi; dsimp [sEdge, bEdge] at this; omega
        · rw [Finset.mem_image] at h1; obtain ⟨i₁, _, rfl⟩ := h1
          rcases Finset.mem_insert.mp he2 with hb | h2
          · have := congrArg Fin.val hb; dsimp [sEdge, bEdge] at this; omega
          · rw [Finset.mem_image] at h2; obtain ⟨i₂, _, hi2⟩ := h2
            have hv := congrArg Fin.val hi2
            dsimp [sEdge] at hv
            have hlt1 := i₁.isLt; have hlt2 := i₂.isLt
            have hk_eq : k₁.val = k₂.val := by
              by_contra hkn
              rcases Nat.lt_or_gt_of_ne hkn with hlt | hlt
              · have : k₁.val + 1 ≤ k₂.val := hlt; nlinarith
              · have : k₂.val + 1 ≤ k₁.val := hlt; nlinarith
            exact hne (Fin.ext hk_eq)
      have hmono_le : ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → t₂ ≤ L → S t₁ ⊆ S t₂ := by
        intro t₁ t₂ hle ht2L
        suffices go : ∀ d, t₁ + d ≤ L → S t₁ ⊆ S (t₁ + d) by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
          exact go d ht2L
        intro d hd
        induction d with
        | zero => exact Finset.Subset.rfl
        | succ d ih => exact Finset.Subset.trans (ih (by omega)) (hmono (t₁ + d) (by omega))
      let sPick (k : Fin 3) := firstHit_monotone_sweep S L h0 hmono hstep
        (fun A => (A ∩ Bk k).Nonempty)
        (by simp)
        (by rw [hL, Finset.univ_inter]; exact hBk_ne k)
      let fPick (k : Fin 3) := firstHit_monotone_sweep S L h0 hmono hstep
        (fun A => Bk k ⊆ A)
        (by intro hsub; obtain ⟨x, hx⟩ := hBk_ne k; exact absurd (hsub hx) (Finset.notMem_empty x))
        (by rw [hL]; exact Finset.subset_univ _)
      let s (k : Fin 3) : Nat := (sPick k).choose
      let f (k : Fin 3) : Nat := (fPick k).choose
      have hs_spec : ∀ k, s k ≤ L ∧ s k ≥ 1 ∧ ¬ (S (s k - 1) ∩ Bk k).Nonempty ∧
          (S (s k) ∩ Bk k).Nonempty ∧ (S (s k) \ S (s k - 1)).card = 1 :=
        fun k => (sPick k).choose_spec
      have hf_spec : ∀ k, f k ≤ L ∧ f k ≥ 1 ∧ ¬ Bk k ⊆ S (f k - 1) ∧
          Bk k ⊆ S (f k) ∧ (S (f k) \ S (f k - 1)).card = 1 :=
        fun k => (fPick k).choose_spec
      have hs_inj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → s k₁ ≠ s k₂ := by
        intro k₁ k₂ hne heq
        obtain ⟨_, _, hprev1, hnow1, hd1⟩ := hs_spec k₁
        obtain ⟨_, _, hprev2, hnow2, _⟩ := hs_spec k₂
        rw [heq] at hprev1 hnow1 hd1
        obtain ⟨e₁, he₁⟩ := hnow1
        obtain ⟨e₂, he₂⟩ := hnow2
        rw [Finset.mem_inter] at he₁ he₂
        have he1_diff : e₁ ∈ S (s k₂) \ S (s k₂ - 1) :=
          Finset.mem_sdiff.mpr ⟨he₁.1, fun hp => hprev1 ⟨e₁, Finset.mem_inter.mpr ⟨hp, he₁.2⟩⟩⟩
        have he2_diff : e₂ ∈ S (s k₂) \ S (s k₂ - 1) :=
          Finset.mem_sdiff.mpr ⟨he₂.1, fun hp => hprev2 ⟨e₂, Finset.mem_inter.mpr ⟨hp, he₂.2⟩⟩⟩
        have he_eq := Finset.card_le_one.mp hd1.le e₁ he1_diff e₂ he2_diff
        subst he_eq
        exact (Finset.disjoint_left.mp (hBk_disj k₁ k₂ hne) he₁.2) he₂.2
      have hf_inj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → f k₁ ≠ f k₂ := by
        intro k₁ k₂ hne heq
        obtain ⟨_, _, hprev1, hnow1, hd1⟩ := hf_spec k₁
        obtain ⟨_, _, hprev2, hnow2, _⟩ := hf_spec k₂
        rw [heq] at hprev1 hnow1 hd1
        have hex1 : (Bk k₁ \ S (f k₂ - 1)).Nonempty := Finset.sdiff_nonempty.mpr hprev1
        have hex2 : (Bk k₂ \ S (f k₂ - 1)).Nonempty := Finset.sdiff_nonempty.mpr hprev2
        obtain ⟨e₁, he₁⟩ := hex1
        obtain ⟨e₂, he₂⟩ := hex2
        rw [Finset.mem_sdiff] at he₁ he₂
        have he1_diff : e₁ ∈ S (f k₂) \ S (f k₂ - 1) := Finset.mem_sdiff.mpr ⟨hnow1 he₁.1, he₁.2⟩
        have he2_diff : e₂ ∈ S (f k₂) \ S (f k₂ - 1) := Finset.mem_sdiff.mpr ⟨hnow2 he₂.1, he₂.2⟩
        have he_eq := Finset.card_le_one.mp hd1.le e₁ he1_diff e₂ he2_diff
        subst he_eq
        exact (Finset.disjoint_left.mp (hBk_disj k₁ k₂ hne) he₁.1) he₂.1
      have hsf_lt : ∀ k : Fin 3, s k < f k := by
        intro k
        obtain ⟨hsL, _, hprev, _, hdiff⟩ := hs_spec k
        obtain ⟨_, _, _, hf_sub, _⟩ := hf_spec k
        have hprev_eq : S (s k - 1) ∩ Bk k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hprev
        have hsub_diff : S (s k) ∩ Bk k ⊆ S (s k) \ S (s k - 1) := by
          intro e he
          rw [Finset.mem_inter] at he
          refine Finset.mem_sdiff.mpr ⟨he.1, fun hp => by
            have := Finset.mem_inter.mpr ⟨hp, he.2⟩
            rw [hprev_eq] at this
            exact Finset.notMem_empty e this⟩
        have hcard1 : (S (s k) ∩ Bk k).card ≤ 1 := (Finset.card_le_card hsub_diff).trans hdiff.le
        have hnot_sub : ¬ Bk k ⊆ S (s k) := by
          intro hsub
          have hinter : S (s k) ∩ Bk k = Bk k := Finset.inter_eq_right.mpr hsub
          rw [hinter] at hcard1
          have := hBk_card k
          omega
        by_contra hge
        exact hnot_sub (Finset.Subset.trans hf_sub (hmono_le (by omega) hsL))
      obtain ⟨a, b, c, hba, hbc, _, _, _, _⟩ :=
        fin3_exists_mid_branch s f hs_inj hf_inj
      let Sb (t : Nat) : Finset (Fin Gsub.edges.length) :=
        Finset.univ.filter fun i => sEdge b (i.cast (by rfl)) ∈ S t
      have hSb0 : Sb 0 = ∅ := by ext i; simp [Sb, h0]
      have hSbL : Sb L = Finset.univ := by ext i; simp [Sb, hL]
      have hSb_mono : ∀ t < L, Sb t ⊆ Sb (t + 1) := by
        intro t ht i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, hmono t ht hi.2⟩
      have hSb_step : ∀ t < L, (Sb (t + 1) \ Sb t).card ≤ 1 := by
        intro t ht
        refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi₁ hi₂
        have h1 : sEdge b (i₁.cast rfl) ∈ S (t + 1) \ S t :=
          Finset.mem_sdiff.mpr ⟨hi₁.1.2, fun h => hi₁.2 ⟨Finset.mem_univ _, h⟩⟩
        have h2 : sEdge b (i₂.cast rfl) ∈ S (t + 1) \ S t :=
          Finset.mem_sdiff.mpr ⟨hi₂.1.2, fun h => hi₂.2 ⟨Finset.mem_univ _, h⟩⟩
        have heq := Finset.card_le_one.mp (hstep t ht) _ h1 _ h2
        have hv := congrArg Fin.val heq
        dsimp only [sEdge] at hv
        exact Fin.ext (Nat.add_left_cancel hv)
      obtain ⟨t, htL, htH⟩ :=
        ternaryTree_edgeSweep_bottleneck H L Sb hSb0 hSbL hSb_mono hSb_step
      have hSb_ne : (Sb t).Nonempty := by
        by_contra hne
        have hE : Sb t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hB : patternBoundaryVerts Gsub (Sb t) = ∅ := by
          ext v; simp [patternBoundaryVerts, hE]
        rw [hB, Finset.card_empty] at htH
        omega
      have hSb_nu : Sb t ≠ Finset.univ := by
        by_contra hU
        have hB : patternBoundaryVerts Gsub (Sb t) = ∅ := by
          ext v; simp [patternBoundaryVerts, hU]
        rw [hB, Finset.card_empty] at htH
        omega
      have hsb_le_t : s b ≤ t := by
        by_contra hlt
        obtain ⟨i, hi⟩ := hSb_ne
        rw [Finset.mem_filter] at hi
        have hs_sub : s b - 1 ≤ L := by have := (hs_spec b).1; omega
        have hsub : S t ⊆ S (s b - 1) := hmono_le (by omega) hs_sub
        exact (hs_spec b).2.2.1 ⟨sEdge b (i.cast rfl), Finset.mem_inter.mpr
          ⟨hsub hi.2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
      have ht_lt_fb : t < f b := by
        have hsub_not : ¬ Bk b ⊆ S t := by
          intro hsub
          apply hSb_nu
          ext i
          simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        by_contra hge
        exact hsub_not (Finset.Subset.trans (hf_spec b).2.2.2.1 (hmono_le (by omega) htL))
      have hBa_nonempty : (S t ∩ Bk a).Nonempty := by
        obtain ⟨_, _, _, hnow, _⟩ := hs_spec a
        obtain ⟨e, he⟩ := hnow
        rw [Finset.mem_inter] at he
        exact ⟨e, Finset.mem_inter.mpr ⟨hmono_le (by omega) htL he.1, he.2⟩⟩
      have hBc_not_sub : ¬ Bk c ⊆ S t := by
        intro hsub
        have hfcL : f c - 1 ≤ L := by have := (hf_spec c).1; omega
        exact (hf_spec c).2.2.1 (Finset.Subset.trans hsub (hmono_le (by omega) hfcL))
      have hSb_eq : ∀ i : Fin sub.length,
          (⟨i.val, by change i.val < sub.length; exact i.isLt⟩ : Fin Gsub.edges.length) ∈ Sb t ↔
          (⟨3 + b.val * sub.length + i.val, by
            have hb' : b.val ≤ 2 := Nat.le_of_lt_succ b.isLt
            have hi' : i.val < sub.length := i.isLt
            have : b.val * sub.length ≤ 2 * sub.length := Nat.mul_le_mul_right _ hb'
            have : G.edges.length = 3 + 3 * sub.length := hG_len
            omega⟩ : Fin G.edges.length) ∈ S t := by
        intro i
        simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      exact ⟨t, htL, ternaryTree_step_combine H (S t) (Sb t) a b c hba hbc htH hSb_eq
        hBa_nonempty hBc_not_sub⟩

private theorem ternaryParentUnique :
    ∀ (h : Nat) (e₁ e₂ : Fin (ternaryTreeEdges h).length),
      (tEdgeAt h e₁.val e₁.isLt).2 = (tEdgeAt h e₂.val e₂.isLt).2 → e₁ = e₂
  | 0, e₁, _, _ => Fin.elim0 (e₁.cast (by rfl))
  | h + 1, e₁, e₂, heq => by
      have hwf := ternaryTreeEdges_wf h
      have hpos : 1 ≤ ternaryVertCount h := by
        rw [← ternaryEdgeCount_add_one h]; exact Nat.le_add_left 1 _
      have hlen : (ternaryTreeEdges (h + 1)).length = 3 + 3 * (ternaryTreeEdges h).length := by
        rw [ternaryTreeEdges_length, ternaryTreeEdges_length]; rfl
      have he_snd_lt : ∀ (idx : Fin (ternaryTreeEdges (h + 1)).length),
          (idx.val = 0 → (tEdgeAt (h + 1) idx.val idx.isLt).2 = 1) ∧
          (idx.val = 1 → (tEdgeAt (h + 1) idx.val idx.isLt).2 = 1 + ternaryVertCount h) ∧
          (idx.val = 2 → (tEdgeAt (h + 1) idx.val idx.isLt).2 = 1 + 2 * ternaryVertCount h) ∧
          (∀ k : Fin 3, ∀ i : Fin (ternaryTreeEdges h).length,
            idx.val = 3 + k.val * (ternaryTreeEdges h).length + i.val →
            (tEdgeAt (h + 1) idx.val idx.isLt).2 =
              (tEdgeAt h i.val i.isLt).2 + (1 + k.val * ternaryVertCount h) ∧
            1 ≤ (tEdgeAt h i.val i.isLt).2 ∧
            (tEdgeAt h i.val i.isLt).2 < ternaryVertCount h) := by
        intro idx
        refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun k i hi => ?_⟩
        · have hk := ternaryTreeEdges_getElem_bridge h 0 (by omega)
          have heidx : idx = ⟨0, by omega⟩ := Fin.ext h0
          rw [heidx]; simpa using congrArg Prod.snd hk
        · have hk := ternaryTreeEdges_getElem_bridge h 1 (by omega)
          have heidx : idx = ⟨1, by omega⟩ := Fin.ext h1
          rw [heidx]; simpa using congrArg Prod.snd hk
        · have hk := ternaryTreeEdges_getElem_bridge h 2 (by omega)
          have heidx : idx = ⟨2, by omega⟩ := Fin.ext h2
          rw [heidx]; simpa using congrArg Prod.snd hk
        · have hlt_es1 : 3 + k.val * (ternaryTreeEdges h).length + i.val <
              (ternaryTreeEdges (h + 1)).length := by
            have hk' : k.val ≤ 2 := Nat.le_of_lt_succ k.isLt
            have hi' : i.val < (ternaryTreeEdges h).length := i.isLt
            have : k.val * (ternaryTreeEdges h).length ≤ 2 * (ternaryTreeEdges h).length :=
              Nat.mul_le_mul_right _ hk'
            omega
          have hsh := ternaryTreeEdges_getElem_branch h k i hlt_es1
          have heidx : idx = ⟨3 + k.val * (ternaryTreeEdges h).length + i.val, hlt_es1⟩ :=
            Fin.ext hi
          have hwi := hwf (tEdgeAt h i.val i.isLt) (@List.getElem_mem _ (ternaryTreeEdges h) i.val i.isLt)
          rw [heidx]
          refine ⟨by simpa using congrArg Prod.snd hsh, by omega, hwi.2.1⟩
      have classify : ∀ idx : Fin (ternaryTreeEdges (h + 1)).length,
          idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨
            ∃ k : Fin 3, ∃ i : Fin (ternaryTreeEdges h).length,
              idx.val = 3 + k.val * (ternaryTreeEdges h).length + i.val := by
        intro idx
        have hidx_lt : idx.val < 3 + 3 * (ternaryTreeEdges h).length := hlen ▸ idx.isLt
        by_cases h0 : idx.val = 0
        · exact Or.inl h0
        · by_cases h1 : idx.val = 1
          · exact Or.inr (Or.inl h1)
          · by_cases h2 : idx.val = 2
            · exact Or.inr (Or.inr (Or.inl h2))
            · by_cases hs0 : idx.val < 3 + (ternaryTreeEdges h).length
              · exact Or.inr (Or.inr (Or.inr ⟨0, ⟨idx.val - 3, by omega⟩, by simp; omega⟩))
              · by_cases hs1 : idx.val < 3 + 2 * (ternaryTreeEdges h).length
                · exact Or.inr (Or.inr (Or.inr
                    ⟨1, ⟨idx.val - (3 + (ternaryTreeEdges h).length), by omega⟩, by simp; omega⟩))
                · exact Or.inr (Or.inr (Or.inr
                    ⟨2, ⟨idx.val - (3 + 2 * (ternaryTreeEdges h).length), by omega⟩, by simp; omega⟩))
      rcases classify e₁ with h10 | h11 | h12 | ⟨k₁, i₁, hk₁⟩ <;>
      rcases classify e₂ with h20 | h21 | h22 | ⟨k₂, i₂, hk₂⟩
      all_goals try (exact Fin.ext (by omega))
      · have a1 := (he_snd_lt e₁).1 h10; have a2 := (he_snd_lt e₂).2.1 h21; omega
      · have a1 := (he_snd_lt e₁).1 h10; have a2 := (he_snd_lt e₂).2.2.1 h22; omega
      · have a1 := (he_snd_lt e₁).1 h10
        obtain ⟨a2, alo, ahi⟩ := (he_snd_lt e₂).2.2.2 k₂ i₂ hk₂
        rcases k₂ with ⟨kv2, hkv2⟩; interval_cases kv2 <;> simp at a2 <;> omega
      · have a1 := (he_snd_lt e₁).2.1 h11; have a2 := (he_snd_lt e₂).1 h20; omega
      · have a1 := (he_snd_lt e₁).2.1 h11; have a2 := (he_snd_lt e₂).2.2.1 h22; omega
      · have a1 := (he_snd_lt e₁).2.1 h11
        obtain ⟨a2, alo, ahi⟩ := (he_snd_lt e₂).2.2.2 k₂ i₂ hk₂
        rcases k₂ with ⟨kv2, hkv2⟩; interval_cases kv2 <;> simp at a2 <;> omega
      · have a1 := (he_snd_lt e₁).2.2.1 h12; have a2 := (he_snd_lt e₂).1 h20; omega
      · have a1 := (he_snd_lt e₁).2.2.1 h12; have a2 := (he_snd_lt e₂).2.1 h21; omega
      · have a1 := (he_snd_lt e₁).2.2.1 h12
        obtain ⟨a2, alo, ahi⟩ := (he_snd_lt e₂).2.2.2 k₂ i₂ hk₂
        rcases k₂ with ⟨kv2, hkv2⟩; interval_cases kv2 <;> simp at a2 <;> omega
      · obtain ⟨a1, alo, ahi⟩ := (he_snd_lt e₁).2.2.2 k₁ i₁ hk₁
        have a2 := (he_snd_lt e₂).1 h20
        rcases k₁ with ⟨kv1, hkv1⟩; interval_cases kv1 <;> simp at a1 <;> omega
      · obtain ⟨a1, alo, ahi⟩ := (he_snd_lt e₁).2.2.2 k₁ i₁ hk₁
        have a2 := (he_snd_lt e₂).2.1 h21
        rcases k₁ with ⟨kv1, hkv1⟩; interval_cases kv1 <;> simp at a1 <;> omega
      · obtain ⟨a1, alo, ahi⟩ := (he_snd_lt e₁).2.2.2 k₁ i₁ hk₁
        have a2 := (he_snd_lt e₂).2.2.1 h22
        rcases k₁ with ⟨kv1, hkv1⟩; interval_cases kv1 <;> simp at a1 <;> omega
      · obtain ⟨a1, alo1, ahi1⟩ := (he_snd_lt e₁).2.2.2 k₁ i₁ hk₁
        obtain ⟨a2, alo2, ahi2⟩ := (he_snd_lt e₂).2.2.2 k₂ i₂ hk₂
        have hk_eq : k₁ = k₂ := by
          rcases k₁ with ⟨kv1, hkv1⟩; rcases k₂ with ⟨kv2, hkv2⟩
          interval_cases kv1 <;> interval_cases kv2 <;> simp at a1 a2 <;>
            first | rfl | exact absurd (by omega : False) id
        subst hk_eq
        have hi_eq : i₁ = i₂ := ternaryParentUnique h i₁ i₂ (by omega)
        subst hi_eq
        exact Fin.ext (by omega)

private theorem noBacktrackTrail_exists_verts {G : PNP.DAGResolutionWidthSize.TseitinGraph} :
    ∀ {es : List (Fin G.numE)} {u v : Fin G.numV},
      PNP.CanonicalGraphWidthFamilies.NoBacktrackTrail G es u v →
      ∃ vs : List (Fin G.numV),
        ∃ (hlen : vs.length = es.length + 1),
          (∀ h0 : 0 < vs.length, vs[0]'h0 = u) ∧
          (∀ hl : es.length < vs.length, vs[es.length]'hl = v) ∧
          ∀ p (hp : p < es.length),
            PNP.CanonicalGraphWidthFamilies.EdgeStep G (es[p]'hp)
              (vs[p]'(hlen ▸ Nat.lt_trans hp (Nat.lt_succ_self _)))
              (vs[p + 1]'(hlen ▸ Nat.succ_lt_succ hp))
  | _, _, v, .nil _ => by
      refine ⟨[v], rfl, fun _ => rfl, fun _ => rfl, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  | _, u, v, .cons e es' _ w _ hs _ tr => by
      obtain ⟨vs', hlen', hf', hl', hst'⟩ := noBacktrackTrail_exists_verts tr
      let vs := u :: vs'
      refine ⟨vs, by simp [vs, hlen'], fun _ => rfl, ?_, ?_⟩
      · intro hl
        dsimp only [vs, List.length_cons, List.getElem_cons_succ]
        exact hl' (by rw [hlen']; exact Nat.lt_succ_self _)
      · intro p hp
        cases p with
        | zero =>
            dsimp only [List.getElem_cons_zero]
            have h0lt : 0 < vs'.length := by omega
            have h1eq : vs[1]'(by simp [vs, hlen']) = vs'[0]'h0lt := rfl
            rw [h1eq, hf' h0lt]
            exact hs
        | succ p' =>
            dsimp only [List.getElem_cons_succ]
            exact hst' p' (by simpa [List.length_cons] using Nat.lt_of_succ_lt_succ hp)

private theorem noBacktrackTrail_adj_ne {G : PNP.DAGResolutionWidthSize.TseitinGraph} :
    ∀ {es : List (Fin G.numE)} {u v : Fin G.numV}
      (_tr : PNP.CanonicalGraphWidthFamilies.NoBacktrackTrail G es u v)
      (p : Nat) (hp : p + 1 < es.length),
      es[p]'(by omega) ≠ es[p + 1]'hp
  | _, _, _, .nil _, _, hp => absurd hp (by simp)
  | _, _, _, .cons _ es' _ _ _ _ hnb _tr, 0, hp => by
      cases es' with
      | nil => simp at hp
      | cons _ _ => exact hnb
  | _, _, _, .cons _ _ _ _ _ _ _ tr, p + 1, hp =>
      noBacktrackTrail_adj_ne tr p (by simpa [List.length_cons] using Nat.lt_of_succ_lt_succ hp)

private theorem noBacktrackTrail_dropLast {G : PNP.DAGResolutionWidthSize.TseitinGraph} :
    ∀ {es : List (Fin G.numE)} {u v : Fin G.numV}
      (_tr : PNP.CanonicalGraphWidthFamilies.NoBacktrackTrail G es u v) (hes : es ≠ []),
      ∃ w, PNP.CanonicalGraphWidthFamilies.EdgeStep G (es.getLast hes) w v ∧
        PNP.CanonicalGraphWidthFamilies.NoBacktrackTrail G es.dropLast u w
  | _, _, _, .nil _, hes => absurd rfl hes
  | _, u, _, .cons _ [] _ _ _ hs _ tr, _ => by
      cases tr with
      | nil => exact ⟨u, hs, .nil u⟩
  | _, u, _, .cons e (e' :: es') _ x _ hs hnb tr, _ => by
      obtain ⟨w, hlast, hdrop⟩ := noBacktrackTrail_dropLast tr (List.cons_ne_nil e' es')
      refine ⟨w, ?_, ?_⟩
      · simpa only [List.getLast_cons (List.cons_ne_nil e' es')] using hlast
      · rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil e' es')]
        refine .cons e (e' :: es').dropLast u x w hs ?_ hdrop
        cases es' with
        | nil => simp
        | cons e'' es'' =>
            rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil e'' es'')]
            exact hnb

private theorem ternaryTree_edgeStep_oriented (h : Nat) (e : Fin (ternaryTreeEdges h).length)
    (u v : Fin (ternaryVertCount h))
    (hs : PNP.CanonicalGraphWidthFamilies.EdgeStep
      (patternToTseitin (ternaryTreeGraph h)) e u v) :
    u ≠ v ∧ (u.val < v.val → (tEdgeAt h e.val e.isLt).2 = v.val) ∧
      (v.val < u.val → (tEdgeAt h e.val e.isLt).2 = u.val) := by
  let es := ternaryTreeEdges h
  have hwf := ternaryTreeEdges_wf h (es[e]) (List.getElem_mem e.isLt)
  change (es[e]).1 < ternaryVertCount h ∧ (es[e]).2 < ternaryVertCount h ∧ (es[e]).1 < (es[e]).2 at hwf
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu : u.val = (es[e]).1 := congrArg Fin.val h1.symm
    have hv : v.val = (es[e]).2 := congrArg Fin.val h2.symm
    refine ⟨fun heq => by have := congrArg Fin.val heq; omega, fun _ => hv.symm, fun hlt => by omega⟩
  · have hu : u.val = (es[e]).2 := congrArg Fin.val h1.symm
    have hv : v.val = (es[e]).1 := congrArg Fin.val h2.symm
    refine ⟨fun heq => by have := congrArg Fin.val heq; omega, fun hlt => by omega, fun _ => hu.symm⟩

private theorem ternaryTree_edgeStep_other_eq (h : Nat) (e : Fin (ternaryTreeEdges h).length)
    {u v₁ v₂ : Fin (ternaryVertCount h)}
    (hs1 : PNP.CanonicalGraphWidthFamilies.EdgeStep
      (patternToTseitin (ternaryTreeGraph h)) e u v₁)
    (hs2 : PNP.CanonicalGraphWidthFamilies.EdgeStep
      (patternToTseitin (ternaryTreeGraph h)) e v₂ u) : v₁ = v₂ := by
  let es := ternaryTreeEdges h
  have hwf := ternaryTreeEdges_wf h (es[e]) (List.getElem_mem e.isLt)
  change (es[e]).1 < ternaryVertCount h ∧ (es[e]).2 < ternaryVertCount h ∧ (es[e]).1 < (es[e]).2 at hwf
  rcases hs1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hs2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
  · have := congrArg Fin.val h11; have := congrArg Fin.val h22
    dsimp only [patternToTseitin, ternaryTreeGraph] at *; omega
  · exact Fin.ext (by
      have := congrArg Fin.val h12; have := congrArg Fin.val h21
      dsimp only [patternToTseitin, ternaryTreeGraph] at *; omega)
  · exact Fin.ext (by
      have := congrArg Fin.val h11; have := congrArg Fin.val h22
      dsimp only [patternToTseitin, ternaryTreeGraph] at *; omega)
  · have := congrArg Fin.val h11; have := congrArg Fin.val h21
    dsimp only [patternToTseitin, ternaryTreeGraph] at *; omega

private theorem ternaryTree_acyclic_aux (h : Nat) :
    ∀ (n : Nat)
      (es : List (Fin (patternToTseitin (ternaryTreeGraph h)).numE))
      (v : Fin (patternToTseitin (ternaryTreeGraph h)).numV),
      es.length = n → es ≠ [] →
      PNP.CanonicalGraphWidthFamilies.NoBacktrackTrail (patternToTseitin (ternaryTreeGraph h)) es v v →
      False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro es v hlen hes tr
      let G := patternToTseitin (ternaryTreeGraph h)
      cases es with
      | nil => exact hes rfl
      | cons e₀ es₁ =>
          cases es₁ with
          | nil =>
              cases tr with
              | cons _ _ _ _ _ hs _ tr1 =>
                  cases tr1 with
                  | nil =>
                      let f₀ : Fin (ternaryTreeEdges h).length := ⟨e₀.val, e₀.isLt⟩
                      exact ((ternaryTree_edgeStep_oriented h f₀ v v hs).1) rfl
          | cons e₁ es₂ =>
              cases es₂ with
              | nil =>
                  cases tr with
                  | cons _ _ _ w _ hs0 hnb0 tr1 =>
                      cases tr1 with
                      | cons _ _ _ _ _ hs1 _ tr2 =>
                          cases tr2 with
                          | nil =>
                              have hne01 : e₀ ≠ e₁ := hnb0
                              let f₀ : Fin (ternaryTreeEdges h).length := ⟨e₀.val, e₀.isLt⟩
                              let f₁ : Fin (ternaryTreeEdges h).length := ⟨e₁.val, e₁.isLt⟩
                              have ho0 := ternaryTree_edgeStep_oriented h f₀ v w hs0
                              have ho1 := ternaryTree_edgeStep_oriented h f₁ w v hs1
                              rcases Nat.lt_or_gt_of_ne (fun he => ho0.1 (Fin.ext he)) with hlt | hlt
                              · have hsnd : (tEdgeAt h f₀.val f₀.isLt).2 =
                                    (tEdgeAt h f₁.val f₁.isLt).2 := by
                                  rw [ho0.2.1 hlt, ho1.2.2 hlt]
                                exact hne01 (Fin.ext (congrArg Fin.val
                                  (ternaryParentUnique h f₀ f₁ hsnd)))
                              · have hsnd : (tEdgeAt h f₀.val f₀.isLt).2 =
                                    (tEdgeAt h f₁.val f₁.isLt).2 := by
                                  rw [ho0.2.2 hlt, ho1.2.1 hlt]
                                exact hne01 (Fin.ext (congrArg Fin.val
                                  (ternaryParentUnique h f₀ f₁ hsnd)))
              | cons e₂ es₃ =>
                  have hne_tail : (e₁ :: e₂ :: es₃) ≠ [] := List.cons_ne_nil _ _
                  cases tr with
                  | cons _ _ _ v₁ _ hs0 hnb0 tr1 =>
                      obtain ⟨vm1, hlast, trDrop⟩ := noBacktrackTrail_dropLast tr1 hne_tail
                      let elast := (e₁ :: e₂ :: es₃).getLast hne_tail
                      by_cases he_loop : e₀ = elast
                      · have hlast0 : PNP.CanonicalGraphWidthFamilies.EdgeStep G e₀ vm1 v :=
                          he_loop ▸ hlast
                        let f₀ : Fin (ternaryTreeEdges h).length := ⟨e₀.val, e₀.isLt⟩
                        have hv1_eq : v₁ = vm1 :=
                          ternaryTree_edgeStep_other_eq h f₀ hs0 hlast0
                        subst hv1_eq
                        have hne_mid : (e₁ :: e₂ :: es₃).dropLast ≠ [] := by
                          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil e₂ es₃)]
                          exact List.cons_ne_nil _ _
                        have hlt_len : ((e₁ :: e₂ :: es₃).dropLast).length < n := by
                          rw [List.length_dropLast]
                          simp only [List.length_cons] at hlen ⊢
                          omega
                        exact ih _ hlt_len _ v₁ rfl hne_mid trDrop
                      · let trAll : PNP.CanonicalGraphWidthFamilies.NoBacktrackTrail G
                            (e₀ :: e₁ :: e₂ :: es₃) v v := .cons e₀ (e₁ :: e₂ :: es₃) v v₁ v hs0 hnb0 tr1
                        let esAll := e₀ :: e₁ :: e₂ :: es₃
                        have hesAll_len : esAll.length = n := hlen
                        have hn_pos : 0 < n := by simp at hlen; omega
                        obtain ⟨verts, hv_len, hv_first, hv_last, hv_step⟩ :=
                          noBacktrackTrail_exists_verts trAll
                        rw [hesAll_len] at hv_len
                        obtain ⟨i, _, hi_max⟩ := Finset.univ.exists_max_image
                          (fun idx : Fin n => (verts[idx.val]'(by omega)).val)
                          ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
                        have hfirst : verts[0]'(by omega) = v := hv_first (by omega)
                        have hlast_v : verts[n]'(by omega) = v := by
                          simpa [hlen] using hv_last (by rw [hlen]; omega)
                        let vi := verts[i.val]'(by omega)
                        let prevE : Fin G.numE :=
                          if _h0 : i.val = 0 then elast else esAll[i.val - 1]'(by omega)
                        let prevV : Fin G.numV :=
                          if _h0 : i.val = 0 then verts[n - 1]'(by omega) else verts[i.val - 1]'(by omega)
                        let nextE : Fin G.numE := esAll[i.val]'(by omega)
                        let nextV : Fin G.numV := verts[i.val + 1]'(by omega)
                        have hprev_step : PNP.CanonicalGraphWidthFamilies.EdgeStep G prevE prevV vi := by
                          by_cases h0 : i.val = 0
                          · dsimp only [prevE, prevV]
                            rw [dite_eq_left h0, dite_eq_left h0]
                            have hvi0 : vi = v := by dsimp only [vi]; simp [h0, hfirst]
                            rw [hvi0, ← hlast_v]
                            have hm1 : n - 1 + 1 = n := by omega
                            have hl_raw : esAll[esAll.length - 1]'(by simp [esAll]) = elast := by
                              dsimp only [elast, esAll]
                              rw [← List.getLast_eq_getElem (List.cons_ne_nil e₀ (e₁ :: e₂ :: es₃))]
                              exact List.getLast_cons hne_tail
                            have hget_last : esAll[n - 1]'(by omega) = elast := by
                              simpa [hesAll_len] using hl_raw
                            dsimp only [esAll] at hget_last
                            have hst := hv_step (n - 1) (by omega)
                            simpa only [hm1, hget_last] using hst
                          · dsimp only [prevE, prevV, vi]
                            rw [dite_eq_right h0, dite_eq_right h0]
                            have hm1 : i.val - 1 + 1 = i.val := by omega
                            have hst := hv_step (i.val - 1) (by omega)
                            simpa only [hm1] using hst
                        have hnext_step : PNP.CanonicalGraphWidthFamilies.EdgeStep G nextE vi nextV := by
                          simpa only [nextE, nextV, vi] using hv_step i.val (by omega)
                        have hprev_ne_next : prevE ≠ nextE := by
                          by_cases h0 : i.val = 0
                          · dsimp only [prevE]
                            rw [dite_eq_left h0]
                            have hne0 : nextE = e₀ := by dsimp only [nextE, esAll]; simp [h0]
                            rw [hne0]
                            exact fun h => he_loop h.symm
                          · dsimp only [prevE, nextE]
                            rw [dite_eq_right h0]
                            have hm1 : i.val - 1 + 1 = i.val := by omega
                            have hadj := noBacktrackTrail_adj_ne trAll (i.val - 1) (by omega)
                            simpa only [hm1] using hadj
                        let fprev : Fin (ternaryTreeEdges h).length := ⟨prevE.val, prevE.isLt⟩
                        let fnext : Fin (ternaryTreeEdges h).length := ⟨nextE.val, nextE.isLt⟩
                        have hprev_lt : prevV.val < vi.val := by
                          have hne := (ternaryTree_edgeStep_oriented h fprev prevV vi hprev_step).1
                          have hle : prevV.val ≤ vi.val := by
                            by_cases h0 : i.val = 0
                            · dsimp only [prevV]; rw [dite_eq_left h0]
                              exact hi_max ⟨n - 1, by omega⟩ (Finset.mem_univ _)
                            · dsimp only [prevV]; rw [dite_eq_right h0]
                              exact hi_max ⟨i.val - 1, by omega⟩ (Finset.mem_univ _)
                          exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
                        have hnext_lt : nextV.val < vi.val := by
                          have hne := (ternaryTree_edgeStep_oriented h fnext vi nextV hnext_step).1
                          have hle : nextV.val ≤ vi.val := by
                            by_cases hi_end : i.val + 1 = n
                            · have hnv : nextV = v := by dsimp only [nextV]; simp [hi_end, hlast_v]
                              rw [hnv, ← hfirst]
                              exact hi_max ⟨0, hn_pos⟩ (Finset.mem_univ _)
                            · dsimp only [nextV]
                              exact hi_max ⟨i.val + 1, by omega⟩ (Finset.mem_univ _)
                          exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
                        have hsnd_eq : (tEdgeAt h fprev.val fprev.isLt).2 =
                            (tEdgeAt h fnext.val fnext.isLt).2 := by
                          have o1 := ternaryTree_edgeStep_oriented h fprev prevV vi hprev_step
                          have o2 := ternaryTree_edgeStep_oriented h fnext vi nextV hnext_step
                          rw [o1.2.1 hprev_lt, o2.2.2 hnext_lt]
                        exact hprev_ne_next (Fin.ext (congrArg Fin.val
                          (ternaryParentUnique h fprev fnext hsnd_eq)))

/-- Every complete ternary tree `T_3(h)` has treewidth at most `1` (`HasTreeWidth ... 1`). -/
theorem ternaryTree_tw_le_one (h : Nat) :
    PNP.GraphBranchWidthAndTreeWidthCore.HasTreeWidth
      (PNP.GraphBranchWidthAndTreeWidthCore.tseitinToHypergraph
        (patternToTseitin (ternaryTreeGraph h))) 1 :=
  PNP.CanonicalGraphWidthFamilies.forest_tw_le_one fun es v hes htr =>
    ternaryTree_acyclic_aux h es.length es v rfl hes htr

end PNP.MonotoneHomomorphismHierarchyCore
