/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BijectivePebbleGameAndCountingLogicCore
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Bilabelled Diagrams, Magic Unitaries, & Forward Quantum Intertwiners

This foundational module provides Sections 1–3 of the Mančinska–Roberson (`FOCS` 2020,
`doi:10.1109/FOCS46700.2020.00067`) quantum isomorphism framework, re-exported and completed
by `PNP.QuantumPermGroupPlanarIntertwinerCore`:

1. **Quantum Permutation Magic Unitaries & `QuantumIso G H` (`Section 1`):**
   - `isGraphHom`, `homCount`, `MagicUnitary`, `QuantumIso`, `FiniteDimQuantumIso`,
     `graphIso_implies_quantumIso`, `finiteDimQuantumIso_implies_quantumIso`, and the
     `decide`-verified non-commutative `S_4^+` witness `s4_plus_noncommutative_witness_decide`.
2. **Combinatorial Planar Maps (`Euler` Genus 0) & `K_5` / `K_{3,3}` Non-Planarity (`Section 2`).**
3. **Planar Bilabelled Diagrams `PlanarBilabelled k l`, Homomorphism Tensors, Forward
   Intertwiner Theorem (`quantumIso_implies_planar_hom_eq`), & Diagram Compilation
   (`planar_homTensor_eq_iff_simpleGraph_hom_eq`, `Section 3`).**

## Prior Art & References

- Laura Mančinska and David E. Roberson (2020), *Quantum isomorphism is equivalent to equality
  of homomorphism counts from planar graphs*, *FOCS* 2020 (`doi:10.1109/FOCS46700.2020.00067`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MagicSquare.lean`, `FiniteVariable/{CFI,WeisfeilerLeman}.lean`, `TwoProverGame/*`).
-/

namespace PNP.QuantumPermGroupPlanarIntertwinerCore

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore

/-! ## Section 1: Graph Homomorphism Counts, Magic Unitaries, & `QuantumIso` -/

/-- Decidable check that `φ : Fin m → Fin n` is a graph homomorphism from `F` to `G`. -/
def isGraphHom {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n)
    (φ : Fin m → Fin n) : Bool :=
  (List.finRange m).all fun u =>
    (List.finRange m).all fun v => !F.adj u v || G.adj (φ u) (φ v)

/-- Proposition-level characterization of `isGraphHom F G φ = true`. -/
theorem isGraphHom_iff {m n : Nat} {F : SimpleGraphSpec m} {G : SimpleGraphSpec n}
    {φ : Fin m → Fin n} :
    isGraphHom F G φ = true ↔ ∀ u v : Fin m, F.adj u v = true → G.adj (φ u) (φ v) = true := by
  simp only [isGraphHom, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h u v hadj
    rcases h u v with hf | hg
    · rw [hadj] at hf; cases hf
    · exact hg
  · intro h u v
    cases hf : F.adj u v
    · left; rfl
    · right; exact h u v hf

/-- Exact computable count of graph homomorphisms `F → G` over `allTuples n m`. -/
def homCount {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n) : Nat :=
  ((allTuples n m).filter (isGraphHom F G)).length

/-- Expression of `homCount F G` as a `Finset.univ` indicator sum over `Fin m → Fin n`. -/
theorem homCount_eq_sum {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n) :
    homCount F G = ∑ φ : Fin m → Fin n, if isGraphHom F G φ = true then 1 else 0 := by
  classical
  have hmem : ∀ φ : Fin m → Fin n, φ ∈ allTuples n m := fun φ => mem_allTuples φ
  have hnd : (allTuples n m).Nodup := nodup_allTuples m
  have hgen : ∀ (l : List (Fin m → Fin n)), l.Nodup →
      (l.filter (isGraphHom F G)).length =
        ∑ φ ∈ l.toFinset, if isGraphHom F G φ = true then 1 else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
      cases hgx : isGraphHom F G x
      · simp only [List.filter_cons, hgx, Bool.false_eq_true, ↓reduceIte, List.toFinset_cons,
          ih hxs]
        rw [Finset.sum_insert (List.mem_toFinset.not.mpr hx)]
        simp [hgx]
      · simp only [List.filter_cons, hgx, ↓reduceIte, List.length_cons, List.toFinset_cons,
          ih hxs]
        rw [Finset.sum_insert (List.mem_toFinset.not.mpr hx)]
        simp [hgx, Nat.add_comm]
  rw [homCount, hgen (allTuples n m) hnd]
  congr 1
  ext φ
  simp [hmem φ]

/-- Isomorphic target graphs `G ≅ H` have identical homomorphism counts from every `F`. -/
theorem homCount_iso_invariant {m n : Nat} (F : SimpleGraphSpec m) {G H : SimpleGraphSpec n}
    (e : GraphIso G H) : homCount F G = homCount F H := by
  classical
  rw [homCount_eq_sum, homCount_eq_sum]
  let eBij : Fin n ≃ Fin n := ⟨e.bij.toFun, e.bij.invFun, e.bij.left_inv, e.bij.right_inv⟩
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => eBij) _ _ fun φ => ?_
  have heq_fn : (Equiv.piCongrRight fun _ : Fin m => eBij) φ = fun x => e.bij.toFun (φ x) := rfl
  have hiff : isGraphHom F G φ = true ↔ isGraphHom F H (fun x => e.bij.toFun (φ x)) = true := by
    simp only [isGraphHom_iff]
    constructor
    · intro h u v huv
      rw [← e.map_adj (φ u) (φ v)]
      exact h u v huv
    · intro h u v huv
      rw [e.map_adj (φ u) (φ v)]
      exact h u v huv
  rw [heq_fn]
  by_cases h1 : isGraphHom F G φ = true
  · simp [h1, hiff.mp h1]
  · have h2 : isGraphHom F H (fun x => e.bij.toFun (φ x)) ≠ true := fun h => h1 (hiff.mpr h)
    simp [h1, h2]

/-- Standard `n × n` adjacency matrix of `G : SimpleGraphSpec n` over a ring `R`. -/
def adjMatrix (R : Type*) [Zero R] [One R] {n : Nat} (G : SimpleGraphSpec n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun u v => if G.adj u v = true then 1 else 0

/-- A magic unitary matrix `u` of size `n × n` over bounded linear operators on a complex
Hilbert space `H`: self-adjoint idempotent projections with every row and column summing to `1`. -/
structure MagicUnitary (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : Nat) where
  /- Entry `u i j` as a bounded linear operator on `H`. -/
  entry : Fin n → Fin n → (H →L[ℂ] H)
  /- Each entry is self-adjoint (`(u i j)† = u i j`). -/
  selfAdj : ∀ i j, ContinuousLinearMap.adjoint (entry i j) = entry i j
  /- Each entry is idempotent (`(u i j) * (u i j) = u i j`). -/
  idem : ∀ i j, entry i j * entry i j = entry i j
  /- Every row sums to the identity operator `1`. -/
  row_sum : ∀ i, (∑ j : Fin n, entry i j) = 1
  /- Every column sums to the identity operator `1`. -/
  col_sum : ∀ j, (∑ i : Fin n, entry i j) = 1

/-- In any Hilbert-space `MagicUnitary`, distinct entries in the same row are orthogonal. -/
theorem MagicUnitary.row_orthog {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : Nat} (U : MagicUnitary H n) (i : Fin n) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) : U.entry i j₁ * U.entry i j₂ = 0 := by
  have hsum : ∀ x : H, (∑ j : Fin n, ‖U.entry i j x‖ ^ 2) = ‖x‖ ^ 2 := by
    intro x
    have h1 : (∑ j : Fin n, (⟪x, U.entry i j x⟫_ℂ).re) = (⟪x, x⟫_ℂ).re := by
      have hs : (∑ j : Fin n, U.entry i j) x = x := by
        rw [U.row_sum i]; rfl
      have hlin : (∑ j : Fin n, ⟪x, U.entry i j x⟫_ℂ) = ⟪x, x⟫_ℂ := by
        rw [← inner_sum, ← sum_apply, hs]
      have hre := congrArg Complex.re hlin
      simpa only [Complex.re_sum] using hre
    have hterm : ∀ j : Fin n, (⟪x, U.entry i j x⟫_ℂ).re = ‖U.entry i j x‖ ^ 2 := by
      intro j
      have hsq : U.entry i j (U.entry i j x) = U.entry i j x := by
        have := congrArg (fun T : H →L[ℂ] H => T x) (U.idem i j)
        exact this
      have hadj : ⟪U.entry i j x, U.entry i j x⟫_ℂ = ⟪x, U.entry i j x⟫_ℂ := by
        calc ⟪U.entry i j x, U.entry i j x⟫_ℂ
            = ⟪x, ContinuousLinearMap.adjoint (U.entry i j) (U.entry i j x)⟫_ℂ := by
              rw [ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪x, U.entry i j (U.entry i j x)⟫_ℂ := by rw [U.selfAdj i j]
          _ = ⟪x, U.entry i j x⟫_ℂ := by rw [hsq]
      rw [← hadj]
      simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (E := H) (U.entry i j x))
    simp only [hterm] at h1
    simpa using h1.trans (inner_self_eq_norm_sq (𝕜 := ℂ) (E := H) x)
  ext v
  have hnorm := hsum (U.entry i j₂ v)
  have hsingle : ‖U.entry i j₂ (U.entry i j₂ v)‖ ^ 2 = ‖U.entry i j₂ v‖ ^ 2 := by
    have hsq : U.entry i j₂ (U.entry i j₂ v) = U.entry i j₂ v :=
      congrArg (fun T : H →L[ℂ] H => T v) (U.idem i j₂)
    rw [hsq]
  have hsplit : (∑ j : Fin n, ‖U.entry i j (U.entry i j₂ v)‖ ^ 2) =
      ‖U.entry i j₂ (U.entry i j₂ v)‖ ^ 2 +
      ∑ j ∈ Finset.univ.erase j₂, ‖U.entry i j (U.entry i j₂ v)‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₂)]
  rw [hsplit, hsingle] at hnorm
  have hrest_zero : (∑ j ∈ Finset.univ.erase j₂, ‖U.entry i j (U.entry i j₂ v)‖ ^ 2) = 0 := by
    linarith
  have hmem : j₁ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
  have hle : ‖U.entry i j₁ (U.entry i j₂ v)‖ ^ 2 ≤
      ∑ j ∈ Finset.univ.erase j₂, ‖U.entry i j (U.entry i j₂ v)‖ ^ 2 := by
    rw [← Finset.add_sum_erase (Finset.univ.erase j₂)
      (fun j => ‖U.entry i j (U.entry i j₂ v)‖ ^ 2) hmem]
    have hnonneg : 0 ≤ ∑ j ∈ (Finset.univ.erase j₂).erase j₁,
        ‖U.entry i j (U.entry i j₂ v)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hsq0 : ‖U.entry i j₁ (U.entry i j₂ v)‖ ^ 2 = 0 :=
    le_antisymm (hrest_zero ▸ hle) (sq_nonneg _)
  have hn0 : ‖U.entry i j₁ (U.entry i j₂ v)‖ = 0 := sq_eq_zero_iff.mp hsq0
  exact norm_eq_zero.mp hn0

/-- In any Hilbert-space `MagicUnitary`, distinct entries in the same column are orthogonal. -/
theorem MagicUnitary.col_orthog {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : Nat} (U : MagicUnitary H n) {i₁ i₂ : Fin n} (j : Fin n)
    (hne : i₁ ≠ i₂) : U.entry i₁ j * U.entry i₂ j = 0 := by
  let U_T : MagicUnitary H n :=
    { entry := fun a b => U.entry b a
      selfAdj := fun a b => U.selfAdj b a
      idem := fun a b => U.idem b a
      row_sum := U.col_sum
      col_sum := U.row_sum }
  exact U_T.row_orthog j hne

/-- Commuting-operator quantum graph isomorphism `G ≅_{qc} H`: existence of a nontrivial complex
Hilbert space `H` and a magic unitary `U` intertwining `A_G` and `A_H` (`A_G U = U A_H`). -/
structure QuantumIso {n : Nat} (G H : SimpleGraphSpec n) : Prop where
  /- Existence of a nontrivial Hilbert space and intertwining magic unitary. -/
  exists_magic : ∃ (Hilb : Type) (_ : NormedAddCommGroup Hilb) (_ : InnerProductSpace ℂ Hilb)
    (_ : CompleteSpace Hilb) (_ : Nontrivial Hilb) (U : MagicUnitary Hilb n),
    ∀ g h : Fin n,
      (∑ g' : Fin n, if G.adj g g' = true then U.entry g' h else 0) =
      (∑ h' : Fin n, if H.adj h' h = true then U.entry g h' else 0)

/-- Finite-dimensional `d × d` matrix quantum isomorphism `G ≅_q H` over `M_d(ℂ)`. -/
structure FiniteDimQuantumIso (d : Nat) {n : Nat} (G H : SimpleGraphSpec n) where
  /- Matrix-valued magic unitary entries `u i j ∈ M_d(ℂ)`. -/
  entry : Fin n → Fin n → Matrix (Fin d) (Fin d) ℂ
  /- Self-adjointness `(u i j)ᴴ = u i j`. -/
  selfAdj : ∀ i j, (entry i j)ᴴ = entry i j
  /- Idempotency `(u i j)^2 = u i j`. -/
  idem : ∀ i j, entry i j * entry i j = entry i j
  /- Row sum `∑_j u i j = I_d`. -/
  row_sum : ∀ i, (∑ j : Fin n, entry i j) = 1
  /- Column sum `∑_i u i j = I_d`. -/
  col_sum : ∀ j, (∑ i : Fin n, entry i j) = 1
  /- Adjacency intertwining `A_G U = U A_H`. -/
  intertwine : ∀ g h : Fin n,
    (∑ g' : Fin n, if G.adj g g' = true then entry g' h else 0) =
    (∑ h' : Fin n, if H.adj h' h = true then entry g h' else 0)

/-- Adjacency intertwining `A_G U = U A_H` in a Hilbert-space `MagicUnitary` implies
orthogonality `u g₁ h₁ * u g₂ h₂ = 0` whenever `G.adj g₁ g₂ ≠ H.adj h₁ h₂`. -/
theorem magicUnitary_adj_compat {Hilb : Type} [NormedAddCommGroup Hilb]
    [InnerProductSpace ℂ Hilb] [CompleteSpace Hilb] {n : Nat}
    {G H : SimpleGraphSpec n} (U : MagicUnitary Hilb n)
    (hcomm : ∀ g h : Fin n,
      (∑ g' : Fin n, if G.adj g g' = true then U.entry g' h else 0) =
      (∑ h' : Fin n, if H.adj h' h = true then U.entry g h' else 0))
    {g₁ g₂ h₁ h₂ : Fin n} (hne : G.adj g₁ g₂ ≠ H.adj h₁ h₂) :
    U.entry g₁ h₁ * U.entry g₂ h₂ = 0 := by
  have heq_mul : (if G.adj g₁ g₂ = true then U.entry g₁ h₁ * U.entry g₂ h₂ else 0) =
      (if H.adj h₁ h₂ = true then U.entry g₁ h₁ * U.entry g₂ h₂ else 0) := by
    have hmul := congrArg (fun T => U.entry g₁ h₁ * (T * U.entry g₂ h₂)) (hcomm g₁ h₂)
    have hLHS : U.entry g₁ h₁ *
        ((∑ g' : Fin n, if G.adj g₁ g' = true then U.entry g' h₂ else 0) * U.entry g₂ h₂) =
        if G.adj g₁ g₂ = true then U.entry g₁ h₁ * U.entry g₂ h₂ else 0 := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single g₂]
      · split_ifs
        · rw [← mul_assoc, mul_assoc (U.entry g₁ h₁), U.idem g₂ h₂]
        · simp
      · intro g' _ hne'
        split_ifs
        · rw [U.col_orthog h₂ hne', mul_zero]
        · simp
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hRHS : U.entry g₁ h₁ *
        ((∑ h' : Fin n, if H.adj h' h₂ = true then U.entry g₁ h' else 0) * U.entry g₂ h₂) =
        if H.adj h₁ h₂ = true then U.entry g₁ h₁ * U.entry g₂ h₂ else 0 := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single h₁]
      · split_ifs
        · rw [← mul_assoc, U.idem g₁ h₁]
        · simp
      · intro h' _ hne'
        split_ifs
        · rw [← mul_assoc, U.row_orthog g₁ hne'.symm, zero_mul]
        · simp
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hLHS, hRHS] at hmul
    exact hmul
  cases hg : G.adj g₁ g₂ <;> cases hh : H.adj h₁ h₂
  · exact absurd (hg.trans hh.symm) hne
  · simp only [hg, hh, Bool.false_eq_true, ↓reduceIte] at heq_mul; exact heq_mul.symm
  · simp only [hg, hh, Bool.false_eq_true, ↓reduceIte] at heq_mul; exact heq_mul
  · exact absurd (hg.trans hh.symm) hne

/-- Classical `GraphIso G H` embeds into `QuantumIso G H` over the 1D Hilbert space `ℂ`. -/
theorem graphIso_implies_quantumIso {n : Nat} {G H : SimpleGraphSpec n}
    (e : GraphIso G H) : QuantumIso G H := by
  refine ⟨⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩⟩
  · refine
      { entry := fun g h =>
          if e.bij.toFun g = h then (1 : ℂ →L[ℂ] ℂ) else 0
        selfAdj := fun g h => by
          split_ifs
          · exact ContinuousLinearMap.adjoint_one
          · simp
        idem := fun g h => by split_ifs <;> simp
        row_sum := fun g => by
          rw [Finset.sum_eq_single (e.bij.toFun g)]
          · simp
          · intro h _ hne; simp [Ne.symm hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        col_sum := fun h => by
          rw [Finset.sum_eq_single (e.bij.invFun h)]
          · simp only [e.bij.right_inv h, ↓reduceIte]
          · intro g _ hne
            have hne' : e.bij.toFun g ≠ h := fun heq =>
              hne (by rw [← heq, e.bij.left_inv g])
            simp only [hne', ↓reduceIte]
          · intro ha; exact absurd (Finset.mem_univ _) ha }
  · intro g h
    have hL : (∑ g' : Fin n,
        if G.adj g g' = true then
          (if e.bij.toFun g' = h then (1 : ℂ →L[ℂ] ℂ) else 0)
        else 0) =
        if G.adj g (e.bij.invFun h) = true then (1 : ℂ →L[ℂ] ℂ) else 0 := by
      rw [Finset.sum_eq_single (e.bij.invFun h)]
      · simp [e.bij.right_inv h]
      · intro g' _ hne
        have hne' : e.bij.toFun g' ≠ h := fun heq =>
          hne (by rw [← heq, e.bij.left_inv g'])
        simp only [hne', ↓reduceIte, ite_self]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hR : (∑ h' : Fin n,
        if H.adj h' h = true then
          (if e.bij.toFun g = h' then (1 : ℂ →L[ℂ] ℂ) else 0)
        else 0) =
        if H.adj (e.bij.toFun g) h = true then (1 : ℂ →L[ℂ] ℂ) else 0 := by
      rw [Finset.sum_eq_single (e.bij.toFun g)]
      · simp
      · intro h' _ hne
        simp only [hne.symm, ↓reduceIte, ite_self]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hL, hR]
    have hadj : G.adj g (e.bij.invFun h) = H.adj (e.bij.toFun g) h := by
      rw [e.map_adj g (e.bij.invFun h), e.bij.right_inv h]
    rw [hadj]

/-- Every finite-dimensional `FiniteDimQuantumIso d G H` (`0 < d`) embeds into `QuantumIso G H`
over the Euclidean Hilbert space `EuclideanSpace ℂ (Fin d)`. -/
theorem finiteDimQuantumIso_implies_quantumIso {d n : Nat} (hd : 0 < d)
    {G H : SimpleGraphSpec n} (Q : FiniteDimQuantumIso d G H) : QuantumIso G H := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin d)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun heq => ?_⟩⟩
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin d) => v ⟨0, hd⟩) heq
    simp at h0
  let toOp (M : Matrix (Fin d) (Fin d) ℂ) :
      EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  have htoOp_add : ∀ A B, toOp (A + B) = toOp A + toOp B := fun A B => by
    ext x i; simp [toOp, Matrix.toLpLin_apply]
  have htoOp_sum : ∀ (s : Finset (Fin n)) (f : Fin n → Matrix (Fin d) (Fin d) ℂ),
      toOp (∑ i ∈ s, f i) = ∑ i ∈ s, toOp (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => ext x i; simp [toOp]
    | insert a s ha ih => rw [Finset.sum_insert ha, htoOp_add, ih, Finset.sum_insert ha]
  have htoOp_one : toOp (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    ext x i; simp [toOp]
  have htoOp_mul : ∀ A B, toOp (A * B) = toOp A * toOp B := fun A B => by
    ext x i
    change (Matrix.toEuclideanLin (A * B) x) i = (toOp A (toOp B x)) i
    simp [toOp, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have htoOp_selfAdj : ∀ A : Matrix (Fin d) (Fin d) ℂ, Aᴴ = A →
      ContinuousLinearMap.adjoint (toOp A) = toOp A := fun A hA => by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff (toOp A) (toOp A)).mpr fun x y => ?_
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) x y
  refine ⟨⟨EuclideanSpace ℂ (Fin d), inferInstance, inferInstance, inferInstance, hnt,
    { entry := fun i j => toOp (Q.entry i j)
      selfAdj := fun i j => htoOp_selfAdj (Q.entry i j) (Q.selfAdj i j)
      idem := fun i j => by rw [← htoOp_mul, Q.idem i j]
      row_sum := fun i => by rw [← htoOp_sum, Q.row_sum i, htoOp_one]
      col_sum := fun j => by rw [← htoOp_sum, Q.col_sum j, htoOp_one] }, ?_⟩⟩
  intro g h
  have hL : (∑ g' : Fin n, if G.adj g g' = true then toOp (Q.entry g' h) else 0) =
      toOp (∑ g' : Fin n, if G.adj g g' = true then Q.entry g' h else 0) := by
    rw [htoOp_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    split_ifs
    · rfl
    · ext x i; simp [toOp]
  have hR : (∑ h' : Fin n, if H.adj h' h = true then toOp (Q.entry g h') else 0) =
      toOp (∑ h' : Fin n, if H.adj h' h = true then Q.entry g h' else 0) := by
    rw [htoOp_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    split_ifs
    · rfl
    · ext x i; simp [toOp]
  rw [hL, hR, Q.intertwine g h]

/-- Cleared-denominator `2 × 2` integer projection matrices `2 P₁ = diag(2, 0)` and
`2 P₂ = [[1, 1], [1, 1]]` demonstrating non-commutativity of `S_4^+` on `2K₂`. -/
def s4PlusBlockP1 : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of fun i j => match i.val, j.val with | 0, 0 => 2 | _, _ => 0

/-- Second non-commuting `2 × 2` integer projection `2 P₂ = [[1, 1], [1, 1]]` for `S_4^+`. -/
def s4PlusBlockP2 : Matrix (Fin 2) (Fin 2) Int :=
  Matrix.of fun _ _ => 1

/-- Two-edge graph `2 K_2` on `4` vertices (`0—1` and `2—3`). -/
def graphTwoK2 : SimpleGraphSpec 4 where
  adj u v := decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2))
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl u := by fin_cases u <;> decide

/-- Explicit `4 × 4` block magic unitary entry (scaled by `2`) on `M_2(ℤ)` for `S_4^+` over `2K₂`. -/
def s4PlusScaledEntry (i j : Fin 4) : Matrix (Fin 2) (Fin 2) Int :=
  match i.val, j.val with
  | 0, 0 | 1, 1 => s4PlusBlockP1
  | 0, 1 | 1, 0 => 2 • (1 : Matrix (Fin 2) (Fin 2) Int) - s4PlusBlockP1
  | 2, 2 | 3, 3 => s4PlusBlockP2
  | 2, 3 | 3, 2 => 2 • (1 : Matrix (Fin 2) (Fin 2) Int) - s4PlusBlockP2
  | _, _ => 0

/-- Concrete `decide` witness certifying that `S_4^+` has a genuine non-commutative `M_2(ℤ)`
quantum automorphism of `2K₂` (`u_{0,0}` and `u_{2,2}` do not commute, while every magic unitary
and adjacency-intertwining equation holds identically). -/
theorem s4_plus_noncommutative_witness_decide :
    (∀ i j : Fin 4, (s4PlusScaledEntry i j)ᵀ = s4PlusScaledEntry i j) ∧
    (∀ i j : Fin 4, s4PlusScaledEntry i j * s4PlusScaledEntry i j = 2 • s4PlusScaledEntry i j) ∧
    (∀ i : Fin 4, (∑ j : Fin 4, s4PlusScaledEntry i j) = 2 • 1) ∧
    (∀ j : Fin 4, (∑ i : Fin 4, s4PlusScaledEntry i j) = 2 • 1) ∧
    (∀ g h : Fin 4,
      (∑ g' : Fin 4, if graphTwoK2.adj g g' = true then s4PlusScaledEntry g' h else 0) =
      (∑ h' : Fin 4, if graphTwoK2.adj h' h = true then s4PlusScaledEntry g h' else 0)) ∧
    (s4PlusScaledEntry 0 0 * s4PlusScaledEntry 2 2 ≠
      s4PlusScaledEntry 2 2 * s4PlusScaledEntry 0 0) := by
  decide

/-! ## Section 2: Combinatorial Planar Maps (Euler Genus 0) & `K_5` / `K_{3,3}` Obstructions -/

/-- A combinatorial planar map on `V` vertices, `E` edges (`2 * E` darts), and `F` faces across
`C` connected components satisfying Euler's genus-`0` formula `V + F = E + 2 * C` and standard
face-size lower bounds (`3 * F ≤ 2 * E` for simple maps; `4 * F ≤ 2 * E` for bipartite maps). -/
structure CombinatorialPlanarMap where
  /- Number of vertices `V`. -/
  numV : Nat
  /- Number of edges `E`. -/
  numE : Nat
  /- Number of faces `F`. -/
  numF : Nat
  /- Number of connected components `C`. -/
  numC : Nat
  /- At least one connected component when nonempty. -/
  comp_pos : 1 ≤ numC
  /- At least three vertices when faces are simple (`3 ≤ numV`). -/
  verts_ge_three : 3 ≤ numV
  /- Euler's genus-`0` planar formula `V + F = E + 2 * C`. -/
  euler_genus_zero : numV + numF = numE + 2 * numC
  /- Every face in a simple planar map has boundary length at least `3` (`3 * F ≤ 2 * E`). -/
  simple_face_bound : 3 * numF ≤ 2 * numE

/-- Euler's simple planar edge bound: `numE ≤ 3 * numV - 6`. -/
theorem CombinatorialPlanarMap.simple_edge_le (M : CombinatorialPlanarMap) :
    M.numE + 6 ≤ 3 * M.numV := by
  have h1 := M.euler_genus_zero
  have h2 := M.simple_face_bound
  have h3 := M.comp_pos
  omega

/-- Euler's triangle-free (bipartite) planar edge bound: when `4 * numF ≤ 2 * numE`,
`numE ≤ 2 * numV - 4`. -/
theorem CombinatorialPlanarMap.bipartite_edge_le (M : CombinatorialPlanarMap)
    (hbip : 4 * M.numF ≤ 2 * M.numE) : M.numE + 4 ≤ 2 * M.numV := by
  have h1 := M.euler_genus_zero
  have h3 := M.comp_pos
  omega

/-- Non-planarity of `K_5` (`V = 5, E = 10 > 3 * 5 - 6 = 9`) and `K_{3,3}`
(`V = 6, E = 9 > 2 * 6 - 4 = 8` bipartite) verified directly from Euler genus `0`. -/
theorem k5_and_k33_nonplanar_euler_obstruction :
    (∀ M : CombinatorialPlanarMap, M.numV = 5 → M.numE ≠ 10) ∧
    (∀ M : CombinatorialPlanarMap, M.numV = 6 → 4 * M.numF ≤ 2 * M.numE → M.numE ≠ 9) := by
  refine ⟨fun M hv he => ?_, fun M hv hbip he => ?_⟩
  · have h := M.simple_edge_le; omega
  · have h := M.bipartite_edge_le hbip; omega

/-! ## Section 3: Planar Bilabelled Diagrams `PlanarBilabelled k l` & Forward Intertwiner Theorem -/

/-- Inductive syntax of `(k, l)`-planar bilabelled graph diagrams (Mančinska–Roberson 2020,
Section 4), generated by `id1`, `edge11`, `unit01`, `counit10`, `merge21`, `split12`, `cup02`,
`cap20`, parallel `tensor`, series `comp`, and boundary-index `cast`. -/
inductive PlanarBilabelled : Nat → Nat → Type where
  | empty00 : PlanarBilabelled 0 0
  | id1 : PlanarBilabelled 1 1
  | edge11 : PlanarBilabelled 1 1
  | unit01 : PlanarBilabelled 0 1
  | counit10 : PlanarBilabelled 1 0
  | merge21 : PlanarBilabelled 2 1
  | split12 : PlanarBilabelled 1 2
  | cup02 : PlanarBilabelled 0 2
  | cap20 : PlanarBilabelled 2 0
  | tensor {k₁ l₁ k₂ l₂ : Nat} :
      PlanarBilabelled k₁ l₁ → PlanarBilabelled k₂ l₂ → PlanarBilabelled (k₁ + k₂) (l₁ + l₂)
  | comp {k m l : Nat} :
      PlanarBilabelled k m → PlanarBilabelled m l → PlanarBilabelled k l
  | cast {k₁ l₁ k₂ l₂ : Nat} :
      k₁ = k₂ → l₁ = l₂ → PlanarBilabelled k₁ l₁ → PlanarBilabelled k₂ l₂

/-- Left slice of a concatenated tuple `Fin (k₁ + k₂) → α`. -/
def takeLeft {α : Type*} {k₁ k₂ : Nat} (u : Fin (k₁ + k₂) → α) : Fin k₁ → α :=
  fun i => u ⟨i.val, by omega⟩

/-- Right slice of a concatenated tuple `Fin (k₁ + k₂) → α`. -/
def takeRight {α : Type*} {k₁ k₂ : Nat} (u : Fin (k₁ + k₂) → α) : Fin k₂ → α :=
  fun j => u ⟨k₁ + j.val, by omega⟩

/-- Concatenation of two finite tuples `Fin k₁ → α` and `Fin k₂ → α`. -/
def joinTuples {α : Type*} {k₁ k₂ : Nat} (u₁ : Fin k₁ → α) (u₂ : Fin k₂ → α) :
    Fin (k₁ + k₂) → α :=
  fun i => if h : i.val < k₁ then u₁ ⟨i.val, h⟩ else u₂ ⟨i.val - k₁, by omega⟩

/-- `takeLeft (joinTuples u₁ u₂) = u₁`. -/
@[simp] theorem takeLeft_joinTuples {α : Type*} {k₁ k₂ : Nat} (u₁ : Fin k₁ → α) (u₂ : Fin k₂ → α) :
    takeLeft (joinTuples u₁ u₂) = u₁ := by
  funext i; simp [takeLeft, joinTuples, i.isLt]

/-- `takeRight (joinTuples u₁ u₂) = u₂`. -/
@[simp] theorem takeRight_joinTuples {α : Type*} {k₁ k₂ : Nat} (u₁ : Fin k₁ → α) (u₂ : Fin k₂ → α) :
    takeRight (joinTuples u₁ u₂) = u₂ := by
  funext j
  have hnot : ¬ (k₁ + j.val < k₁) := by omega
  simp [takeRight, joinTuples, hnot]

/-- `joinTuples (takeLeft u) (takeRight u) = u`. -/
@[simp] theorem joinTuples_takeLeft_takeRight {α : Type*} {k₁ k₂ : Nat} (u : Fin (k₁ + k₂) → α) :
    joinTuples (takeLeft u) (takeRight u) = u := by
  funext i
  dsimp only [joinTuples, takeLeft, takeRight]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp only; omega

/-- Homomorphism tensor matrix `homTensor D G : Matrix (Fin k → Fin n) (Fin l → Fin n) ℝ` of a
planar bilabelled diagram `D : PlanarBilabelled k l` into `G : SimpleGraphSpec n`. -/
noncomputable def homTensor {k l n : Nat} (D : PlanarBilabelled k l) (G : SimpleGraphSpec n) :
    Matrix (Fin k → Fin n) (Fin l → Fin n) ℝ :=
  match D with
  | .empty00 => Matrix.of fun _ _ => 1
  | .id1 => Matrix.of fun u v => if u 0 = v 0 then 1 else 0
  | .edge11 => Matrix.of fun u v => if G.adj (u 0) (v 0) = true then 1 else 0
  | .unit01 => Matrix.of fun _ _ => 1
  | .counit10 => Matrix.of fun _ _ => 1
  | .merge21 => Matrix.of fun u v => if u 0 = v 0 ∧ u 1 = v 0 then 1 else 0
  | .split12 => Matrix.of fun u v => if u 0 = v 0 ∧ u 0 = v 1 then 1 else 0
  | .cup02 => Matrix.of fun _ v => if v 0 = v 1 then 1 else 0
  | .cap20 => Matrix.of fun u _ => if u 0 = u 1 then 1 else 0
  | .tensor D₁ D₂ =>
      Matrix.of fun u v => homTensor D₁ G (takeLeft u) (takeLeft v) *
        homTensor D₂ G (takeRight u) (takeRight v)
  | .comp D₁ D₂ => homTensor D₁ G * homTensor D₂ G
  | .cast hk hl D₁ =>
      Matrix.of fun u v => homTensor D₁ G (fun i => u (Fin.cast hk i)) (fun j => v (Fin.cast hl j))

/-- Vertical (top-to-bottom) planar reflection `reflectV D : PlanarBilabelled l k`, realizing exact
matrix transpose. -/
def PlanarBilabelled.reflectV : {k l : Nat} → PlanarBilabelled k l → PlanarBilabelled l k
  | _, _, .empty00 => .empty00
  | _, _, .id1 => .id1
  | _, _, .edge11 => .edge11
  | _, _, .unit01 => .counit10
  | _, _, .counit10 => .unit01
  | _, _, .merge21 => .split12
  | _, _, .split12 => .merge21
  | _, _, .cup02 => .cap20
  | _, _, .cap20 => .cup02
  | _, _, .tensor D₁ D₂ => .tensor D₁.reflectV D₂.reflectV
  | _, _, .comp D₁ D₂ => .comp D₂.reflectV D₁.reflectV
  | _, _, .cast hk hl D₁ => .cast hl hk D₁.reflectV

/-- `homTensor (D.reflectV) G = (homTensor D G)ᵀ` for every planar bilabelled diagram `D`. -/
theorem homTensor_reflectV {k l n : Nat} (D : PlanarBilabelled k l) (G : SimpleGraphSpec n) :
    homTensor D.reflectV G = (homTensor D G)ᵀ := by
  induction D with
  | empty00 => ext u v; rfl
  | id1 => ext u v; simp [PlanarBilabelled.reflectV, homTensor, eq_comm]
  | edge11 => ext u v; simp [PlanarBilabelled.reflectV, homTensor, G.symm]
  | unit01 => ext u v; rfl
  | counit10 => ext u v; rfl
  | merge21 => ext u v; simp [PlanarBilabelled.reflectV, homTensor, eq_comm]
  | split12 => ext u v; simp [PlanarBilabelled.reflectV, homTensor, eq_comm]
  | cup02 => ext u v; simp [PlanarBilabelled.reflectV, homTensor]
  | cap20 => ext u v; simp [PlanarBilabelled.reflectV, homTensor]
  | tensor D₁ D₂ ih₁ ih₂ =>
      ext u v
      simp only [PlanarBilabelled.reflectV, homTensor, Matrix.transpose_apply, Matrix.of_apply]
      rw [ih₁, ih₂]; rfl
  | comp D₁ D₂ ih₁ ih₂ =>
      simp only [PlanarBilabelled.reflectV, homTensor, Matrix.transpose_mul, ih₁, ih₂]
  | cast hk hl D₁ ih =>
      ext u v
      simp only [PlanarBilabelled.reflectV, homTensor, Matrix.transpose_apply, Matrix.of_apply, ih]

/-- Identity diagram `idK k : PlanarBilabelled k k` on `k` parallel wires. -/
def PlanarBilabelled.idK : (k : Nat) → PlanarBilabelled k k
  | 0 => .empty00
  | k + 1 => .tensor (PlanarBilabelled.idK k) .id1

/-- `homTensor (idK k) G = 1` for every `k` and graph `G`. -/
theorem homTensor_idK {k n : Nat} (G : SimpleGraphSpec n) :
    homTensor (PlanarBilabelled.idK k) G = 1 := by
  induction k with
  | zero =>
      ext u v
      have huv : u = v := funext fun i => Fin.elim0 i
      subst huv; simp [PlanarBilabelled.idK, homTensor]
  | succ k ih =>
      ext u v
      simp only [PlanarBilabelled.idK, homTensor, Matrix.of_apply, ih, Matrix.one_apply]
      by_cases hL : takeLeft u = takeLeft v <;> by_cases hR : takeRight u = takeRight v
      · have heq : u = v := by
          rw [← joinTuples_takeLeft_takeRight u, ← joinTuples_takeLeft_takeRight v, hL, hR]
        have h0 : (takeRight u) 0 = (takeRight v) 0 := congrFun hR 0
        simp [heq]
      · have hne : u ≠ v := fun heq => hR (by subst heq; rfl)
        have h0 : (takeRight u) 0 ≠ (takeRight v) 0 := by
          intro he
          apply hR; funext j; fin_cases j; exact he
        simp [hne, h0]
      · have hne : u ≠ v := fun heq => hL (by subst heq; rfl)
        simp [hne, hL]
      · have hne : u ≠ v := fun heq => hL (by subst heq; rfl)
        simp [hne, hL]

/-- Trace closure `traceDiagram D : PlanarBilabelled 0 0` computing `Tr(homTensor D G)`. -/
def PlanarBilabelled.traceDiagram : {k : Nat} → PlanarBilabelled k k → PlanarBilabelled 0 0
  | 0, D => D
  | k + 1, D =>
      let D' : PlanarBilabelled ((k + 1) + 1) ((k + 1) + 1) := .tensor D .id1
      let openStep : PlanarBilabelled (k + 0) (k + 2) := .tensor (PlanarBilabelled.idK k) .cup02
      let closeStep : PlanarBilabelled (k + 2) (k + 0) := .tensor (PlanarBilabelled.idK k) .cap20
      let step : PlanarBilabelled k k :=
        .comp (.comp openStep (.cast (k₁ := (k + 1) + 1) (l₁ := (k + 1) + 1) (k₂ := k + 2)
          (l₂ := k + 2) rfl rfl D')) closeStep
      PlanarBilabelled.traceDiagram step

/-- Equivalence splitting a `(k + 1)`-tuple into its `k`-prefix and last coordinate. -/
def equivSnoc (k n : Nat) : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) where
  toFun p := joinTuples p.1 (fun _ => p.2)
  invFun u := (takeLeft u, u ⟨k, Nat.lt_succ_self k⟩)
  left_inv p := by
    ext i
    · dsimp only [takeLeft, joinTuples]; simp [i.isLt]
    · dsimp only [joinTuples]; simp
  right_inv u := by
    funext i
    dsimp only [joinTuples, takeLeft]
    split_ifs with hi
    · rfl
    · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := by
        ext; dsimp only; omega
      rw [hik]

/-- `homTensor (traceDiagram D) G () () = (homTensor D G).trace`. -/
theorem homTensor_traceDiagram {k n : Nat} (D : PlanarBilabelled k k) (G : SimpleGraphSpec n) :
    homTensor (PlanarBilabelled.traceDiagram D) G Fin.elim0 Fin.elim0 = (homTensor D G).trace := by
  induction k with
  | zero =>
      simp only [PlanarBilabelled.traceDiagram, Matrix.trace, Matrix.diag]
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin n)
        (fun b _ hne => absurd (funext fun i => Fin.elim0 i) hne)
        (fun ha => absurd (Finset.mem_univ _) ha)]
  | succ k ih =>
      simp only [PlanarBilabelled.traceDiagram]
      rw [ih]
      simp only [homTensor, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        homTensor_idK, Matrix.one_apply]
      have hstep : ∀ w : Fin k → Fin n,
          (∑ u₁ : Fin (k + 2) → Fin n, ∑ u₂ : Fin (k + 2) → Fin n,
            ((if @takeLeft _ k 2 u₁ = w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
            (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
             if (@takeRight _ (k + 1) 1 u₁) 0 = (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0) *
            ((if @takeLeft _ k 2 u₂ = w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0)) =
          ∑ x : Fin n, homTensor D G (joinTuples w (fun _ => x)) (joinTuples w (fun _ => x)) := by
        intro w
        let mkU (x : Fin n) : Fin (k + 2) → Fin n := joinTuples w (fun _ : Fin 2 => x)
        have hsum_u₁ : ∀ f : (Fin (k + 2) → Fin n) → ℝ,
            (∑ u₁ : Fin (k + 2) → Fin n,
              ((if @takeLeft _ k 2 u₁ = w then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) * f u₁) =
            ∑ x : Fin n, f (mkU x) := by
          intro f
          have hbij : (∑ x : Fin n, f (mkU x)) =
              ∑ u₁ ∈ Finset.univ.filter
                (fun u : Fin (k + 2) → Fin n => @takeLeft _ k 2 u = w ∧
                  (@takeRight _ k 2 u) 0 = (@takeRight _ k 2 u) 1), f u₁ := by
            refine Finset.sum_bij (fun x _ => mkU x) ?_ ?_ ?_ ?_
            · intro x _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkU, takeLeft_joinTuples]
              simp [takeRight, joinTuples]
            · intro x₁ _ x₂ _ heq
              have h := congrFun heq ⟨k, by omega⟩
              simpa [mkU, joinTuples] using h
            · intro u₁ hu₁
              obtain ⟨_, hL, hR⟩ := Finset.mem_filter.mp hu₁
              refine ⟨u₁ ⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
              funext i
              dsimp only [mkU, joinTuples]
              split_ifs with hi
              · rw [← hL]; rfl
              · have hidx : i.val = k ∨ i.val = k + 1 := by omega
                rcases hidx with h0 | h1
                · congr 1; ext; dsimp only; omega
                · have h1' : (⟨k + 1, by omega⟩ : Fin (k + 2)) = i := by ext; dsimp only; omega
                  rw [← h1']; exact hR
            · intro x _; rfl
          rw [hbij, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          by_cases h1 : @takeLeft _ k 2 u₁ = w <;>
            by_cases h2 : (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 <;>
            simp [h1, h2]
        have hpull : (∑ u₁ : Fin (k + 2) → Fin n, ∑ u₂ : Fin (k + 2) → Fin n,
            ((if @takeLeft _ k 2 u₁ = w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
            (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
             if (@takeRight _ (k + 1) 1 u₁) 0 = (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0) *
            ((if @takeLeft _ k 2 u₂ = w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0)) =
            ∑ u₁ : Fin (k + 2) → Fin n,
              ((if @takeLeft _ k 2 u₁ = w then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
              (∑ u₂ : Fin (k + 2) → Fin n,
                (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
                 if (@takeRight _ (k + 1) 1 u₁) 0 = (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0) *
                ((if @takeLeft _ k 2 u₂ = w then (1 : ℝ) else 0) *
                 if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0)) := by
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          ring
        rw [hpull, hsum_u₁]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hcollapse : ∀ u₂ : Fin (k + 2) → Fin n,
            (homTensor D G (@takeLeft _ (k + 1) 1 (mkU x)) (@takeLeft _ (k + 1) 1 u₂) *
             if (@takeRight _ (k + 1) 1 (mkU x)) 0 =
                (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0) *
            ((if @takeLeft _ k 2 u₂ = w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0) =
            if u₂ = mkU x then
              homTensor D G (joinTuples w fun _ => x) (joinTuples w fun _ => x)
            else 0 := by
          intro u₂
          by_cases hu₂ : u₂ = mkU x
          · subst hu₂
            have hL1 : @takeLeft _ (k + 1) 1 (mkU x) = joinTuples w fun _ => x := rfl
            have hR1 : (@takeRight _ (k + 1) 1 (mkU x)) 0 = x := by
              dsimp only [takeRight, mkU, joinTuples]
              have hnot : ¬ (k + 1 < k) := by omega
              simp [hnot]
            have hL2 : @takeLeft _ k 2 (mkU x) = w := takeLeft_joinTuples w _
            have hR2 : (@takeRight _ k 2 (mkU x)) 0 = (@takeRight _ k 2 (mkU x)) 1 := by
              simp [takeRight, mkU, joinTuples]
            simp [hL1, hR1, hL2, hR2]
          · simp only [hu₂, ↓reduceIte]
            by_cases hL : @takeLeft _ k 2 u₂ = w
            · by_cases hR : (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1
              · have hne_x : (@takeRight _ (k + 1) 1 u₂) 0 ≠ x := by
                  intro hxe
                  apply hu₂; funext i
                  dsimp only [mkU, joinTuples]
                  split_ifs with hi
                  · rw [← hL]; rfl
                  · have hk : u₂ ⟨k, by omega⟩ = u₂ ⟨k + 1, by omega⟩ := hR
                    have hidx : i.val = k ∨ i.val = k + 1 := by omega
                    rcases hidx with h0 | h1
                    · have h0' : (⟨k, by omega⟩ : Fin (k + 2)) = i := by ext; dsimp only; omega
                      rw [← h0', hk]; exact hxe
                    · have h1' : (⟨k + 1, by omega⟩ : Fin (k + 2)) = i := by ext; dsimp only; omega
                      rw [← h1']; exact hxe
                have hR1 : (@takeRight _ (k + 1) 1 (mkU x)) 0 = x := by
                  dsimp only [takeRight, mkU, joinTuples]
                  have hnot : ¬ (k + 1 < k) := by omega
                  simp [hnot]
                simp only [hR1, hne_x.symm, ↓reduceIte, mul_zero, zero_mul]
              · simp [hR]
            · simp [hL]
        simp only [hcollapse, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hreord : ∀ w : Fin (k + 0) → Fin n,
          (∑ u₂ : Fin (k + 2) → Fin n,
            (∑ u₁ : Fin (k + 2) → Fin n,
              ((if takeLeft w = @takeLeft _ k 2 u₁ then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
              (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
               if (@takeRight _ (k + 1) 1 u₁) 0 =
                  (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0)) *
            ((if @takeLeft _ k 2 u₂ = takeLeft w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0)) =
          ∑ x : Fin n, homTensor D G (joinTuples w (fun _ => x)) (joinTuples w (fun _ => x)) := by
        intro w
        have htl : takeLeft w = w := rfl
        rw [htl]
        have hswap : (∑ u₂ : Fin (k + 2) → Fin n,
            (∑ u₁ : Fin (k + 2) → Fin n,
              ((if w = @takeLeft _ k 2 u₁ then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
              (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
               if (@takeRight _ (k + 1) 1 u₁) 0 =
                  (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0)) *
            ((if @takeLeft _ k 2 u₂ = w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0)) =
            ∑ u₁ : Fin (k + 2) → Fin n, ∑ u₂ : Fin (k + 2) → Fin n,
              ((if @takeLeft _ k 2 u₁ = w then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
              (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
               if (@takeRight _ (k + 1) 1 u₁) 0 =
                  (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0) *
              ((if @takeLeft _ k 2 u₂ = w then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
          simp only [eq_comm]
        rw [hswap]
        exact hstep w
      have hreord' : (∑ w : Fin (k + 0) → Fin n,
          ∑ u₂ : Fin (k + 2) → Fin n,
            (∑ u₁ : Fin (k + 2) → Fin n,
              ((if takeLeft w = @takeLeft _ k 2 u₁ then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
              (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
               if (@takeRight _ (k + 1) 1 u₁) 0 =
                  (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0)) *
            ((if @takeLeft _ k 2 u₂ = takeLeft w then (1 : ℝ) else 0) *
             if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0)) =
          ∑ w : Fin k → Fin n, ∑ x : Fin n,
            homTensor D G (joinTuples w (fun _ => x)) (joinTuples w (fun _ => x)) :=
        Finset.sum_congr rfl fun w _ => hreord w
      calc (∑ w : Fin (k + 0) → Fin n,
            ∑ u₂ : Fin (k + 2) → Fin n,
              (∑ u₁ : Fin (k + 2) → Fin n,
                ((if takeLeft w = @takeLeft _ k 2 u₁ then (1 : ℝ) else 0) *
                 if (@takeRight _ k 2 u₁) 0 = (@takeRight _ k 2 u₁) 1 then 1 else 0) *
                (homTensor D G (@takeLeft _ (k + 1) 1 u₁) (@takeLeft _ (k + 1) 1 u₂) *
                 if (@takeRight _ (k + 1) 1 u₁) 0 =
                    (@takeRight _ (k + 1) 1 u₂) 0 then 1 else 0)) *
              ((if @takeLeft _ k 2 u₂ = takeLeft w then (1 : ℝ) else 0) *
               if (@takeRight _ k 2 u₂) 0 = (@takeRight _ k 2 u₂) 1 then 1 else 0))
          = ∑ w : Fin k → Fin n, ∑ x : Fin n,
              homTensor D G (joinTuples w (fun _ => x)) (joinTuples w (fun _ => x)) := hreord'
        _ = ∑ p : (Fin k → Fin n) × Fin n,
              homTensor D G (joinTuples p.1 (fun _ => p.2)) (joinTuples p.1 (fun _ => p.2)) :=
              (Fintype.sum_prod_type' _).symm
        _ = ∑ u : Fin (k + 1) → Fin n, homTensor D G u u :=
              Fintype.sum_equiv (equivSnoc k n) _ _ fun p => rfl

/-- Nested planar cups `nestedCups k : PlanarBilabelled 0 (2 * k)` pairing output `i` with `2k - 1 - i`. -/
def PlanarBilabelled.nestedCups : (k : Nat) → PlanarBilabelled 0 (2 * k)
  | 0 => .empty00
  | k + 1 =>
      let inner : PlanarBilabelled (1 + 0) (1 + 2 * k) :=
        .tensor .id1 (PlanarBilabelled.nestedCups k)
      let outer : PlanarBilabelled ((1 + 0) + 1) ((1 + 2 * k) + 1) :=
        .tensor inner .id1
      let mid : PlanarBilabelled 2 (2 * (k + 1)) :=
        .cast (k₁ := (1 + 0) + 1) (l₁ := (1 + 2 * k) + 1) (k₂ := 2) (l₂ := 2 * (k + 1))
          rfl (by omega) outer
      .comp .cup02 mid

/-- Nested planar caps `nestedCaps k : PlanarBilabelled (2 * k) 0` pairing input `i` with `2k - 1 - i`. -/
def PlanarBilabelled.nestedCaps (k : Nat) : PlanarBilabelled (2 * k) 0 :=
  (PlanarBilabelled.nestedCups k).reflectV

/-- Bend all `k` input wires of `D : PlanarBilabelled k k` to the left outputs in reversed order,
producing `bendLeft D : PlanarBilabelled 0 (2 * k)`. -/
def PlanarBilabelled.bendLeft {k : Nat} (D : PlanarBilabelled k k) : PlanarBilabelled 0 (2 * k) :=
  let bot : PlanarBilabelled (2 * k) (2 * k) :=
    .cast (k₁ := k + k) (l₁ := k + k) (k₂ := 2 * k) (l₂ := 2 * k)
      (by omega) (by omega) (.tensor (PlanarBilabelled.idK k) D)
  .comp (PlanarBilabelled.nestedCups k) bot

/-- Unbend the left `k` output wires of `B : PlanarBilabelled 0 (2 * k)` back to inputs in reversed
order, producing `unbendLeft B : PlanarBilabelled k k`. -/
def PlanarBilabelled.unbendLeft {k : Nat} (B : PlanarBilabelled 0 (2 * k)) : PlanarBilabelled k k :=
  let top : PlanarBilabelled k (k + 2 * k) :=
    .cast (k₁ := k + 0) (l₁ := k + 2 * k) (k₂ := k) (l₂ := k + 2 * k)
      (Nat.add_zero k) rfl (.tensor (PlanarBilabelled.idK k) B)
  let bot : PlanarBilabelled (k + 2 * k) k :=
    .cast (k₁ := 2 * k + k) (l₁ := 0 + k) (k₂ := k + 2 * k) (l₂ := k)
      (Nat.add_comm _ _) (Nat.zero_add k)
      (.tensor (PlanarBilabelled.nestedCaps k) (PlanarBilabelled.idK k))
  .comp top bot

/-- Tensor product of magic unitaries `magicTensor U k` with entries
`u (g 0) (h 0) * ... * u (g (k - 1)) (h (k - 1))`. -/
noncomputable def magicTensor {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) :
    (k : Nat) → Matrix (Fin k → Fin n) (Fin k → Fin n) (Hilb →L[ℂ] Hilb)
  | 0 => Matrix.of fun _ _ => 1
  | k + 1 => Matrix.of fun g h =>
      magicTensor U k (takeLeft g) (takeLeft h) *
        U.entry (g ⟨k, Nat.lt_succ_self k⟩) (h ⟨k, Nat.lt_succ_self k⟩)

/-- Splitting equivalence `(Fin k₁ → α) × (Fin k₂ → α) ≃ (Fin (k₁ + k₂) → α)` via
`joinTuples`. -/
def equivSplit (α : Type*) (k₁ k₂ : Nat) :
    (Fin k₁ → α) × (Fin k₂ → α) ≃ (Fin (k₁ + k₂) → α) where
  toFun p := joinTuples p.1 p.2
  invFun u := (takeLeft u, takeRight u)
  left_inv p := Prod.ext (takeLeft_joinTuples p.1 p.2) (takeRight_joinTuples p.1 p.2)
  right_inv u := joinTuples_takeLeft_takeRight u

/-- Concatenating `takeLeft`/`takeRight` tuples factors `magicTensor U (k₁ + k₂)` into the
ordered non-commutative product `magicTensor U k₁ * magicTensor U k₂`. -/
theorem magicTensor_join {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) :
    ∀ (k₁ k₂ : Nat) (g : Fin (k₁ + k₂) → Fin n) (h : Fin (k₁ + k₂) → Fin n),
      magicTensor U (k₁ + k₂) g h =
        magicTensor U k₁ (takeLeft g) (takeLeft h) *
          magicTensor U k₂ (takeRight g) (takeRight h)
  | k₁, 0, g, h => by
      have hg : takeLeft (k₁ := k₁) (k₂ := 0) g = g := rfl
      have hh : takeLeft (k₁ := k₁) (k₂ := 0) h = h := rfl
      simp only [Nat.add_zero, magicTensor, Matrix.of_apply, hg, hh, mul_one]
  | k₁, k₂ + 1, g, h => by
      let g' : Fin ((k₁ + k₂) + 1) → Fin n := g
      let h' : Fin ((k₁ + k₂) + 1) → Fin n := h
      have hsub : takeLeft (k₁ := k₁ + k₂) (k₂ := 1) g' =
          fun i : Fin (k₁ + k₂) => g ⟨i.val, by omega⟩ := rfl
      have hsub_h : takeLeft (k₁ := k₁ + k₂) (k₂ := 1) h' =
          fun i : Fin (k₁ + k₂) => h ⟨i.val, by omega⟩ := rfl
      have ih := magicTensor_join U k₁ k₂
        (fun i : Fin (k₁ + k₂) => g ⟨i.val, by omega⟩)
        (fun i : Fin (k₁ + k₂) => h ⟨i.val, by omega⟩)
      have hL1 : takeLeft (k₁ := k₁) (k₂ := k₂) (fun i : Fin (k₁ + k₂) => g ⟨i.val, by omega⟩) =
          takeLeft (k₁ := k₁) (k₂ := k₂ + 1) g := by
        funext i; rfl
      have hL2 : takeLeft (k₁ := k₁) (k₂ := k₂) (fun i : Fin (k₁ + k₂) => h ⟨i.val, by omega⟩) =
          takeLeft (k₁ := k₁) (k₂ := k₂ + 1) h := by
        funext i; rfl
      have hR1 : takeRight (k₁ := k₁) (k₂ := k₂) (fun i : Fin (k₁ + k₂) => g ⟨i.val, by omega⟩) =
          takeLeft (k₁ := k₂) (k₂ := 1) (takeRight (k₁ := k₁) (k₂ := k₂ + 1) g) := rfl
      have hR2 : takeRight (k₁ := k₁) (k₂ := k₂) (fun i : Fin (k₁ + k₂) => h ⟨i.val, by omega⟩) =
          takeLeft (k₁ := k₂) (k₂ := 1) (takeRight (k₁ := k₁) (k₂ := k₂ + 1) h) := rfl
      have hlast_g : g' ⟨k₁ + k₂, Nat.lt_succ_self _⟩ =
          (takeRight (k₁ := k₁) (k₂ := k₂ + 1) g) ⟨k₂, Nat.lt_succ_self k₂⟩ := by
        simp only [takeRight]; rfl
      have hlast_h : h' ⟨k₁ + k₂, Nat.lt_succ_self _⟩ =
          (takeRight (k₁ := k₁) (k₂ := k₂ + 1) h) ⟨k₂, Nat.lt_succ_self k₂⟩ := by
        simp only [takeRight]; rfl
      change magicTensor U ((k₁ + k₂) + 1) g' h' =
        magicTensor U k₁ (takeLeft g) (takeLeft h) *
          magicTensor U (k₂ + 1) (takeRight g) (takeRight h)
      simp only [magicTensor, Matrix.of_apply, hsub, hsub_h, ih, hL1, hL2, hR1, hR2,
        hlast_g, hlast_h, mul_assoc]

/-- `magicTensor` respects `Fin.cast` reindexing of boundary indices. -/
theorem magicTensor_cast {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n)
    {k₁ k₂ : Nat} (hk : k₁ = k₂) (g h : Fin k₂ → Fin n) :
    magicTensor U k₁ (fun i => g (Fin.cast hk i)) (fun j => h (Fin.cast hk j)) =
      magicTensor U k₂ g h := by
  subst hk
  rfl

/-- Scalar embedding of a real matrix `M` into `(Hilb →L[ℂ] Hilb)` matrices via `r ↦ (r : ℂ) • 1`. -/
noncomputable def scalarOpMatrix {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {α β : Type*} (M : Matrix α β ℝ) :
    Matrix α β (Hilb →L[ℂ] Hilb) :=
  M.map fun r => (r : ℂ) • (1 : Hilb →L[ℂ] Hilb)

/-- Scalar embedding `scalarOpMatrix` preserves matrix multiplication over finite index types. -/
theorem scalarOpMatrix_mul {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    scalarOpMatrix (Hilb := Hilb) (A * B) = scalarOpMatrix A * scalarOpMatrix B := by
  refine Matrix.ext fun i j => ?_
  simp only [scalarOpMatrix, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, smul_mul_smul_comm, mul_one, ← Finset.sum_smul]

/-- `magicTensor U 0` is identically the `1` operator. -/
@[simp] theorem magicTensor_zero {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) (g h : Fin 0 → Fin n) :
    magicTensor U 0 g h = 1 := rfl

/-- `magicTensor U 1` evaluates directly to `U.entry (g 0) (h 0)`. -/
@[simp] theorem magicTensor_one {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) (g h : Fin 1 → Fin n) :
    magicTensor U 1 g h = U.entry (g 0) (h 0) := by
  simp [magicTensor]

/-- `magicTensor U 2` evaluates directly to `U.entry (g 0) (h 0) * U.entry (g 1) (h 1)`. -/
@[simp] theorem magicTensor_two {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) (g h : Fin 2 → Fin n) :
    magicTensor U 2 g h = U.entry (g 0) (h 0) * U.entry (g 1) (h 1) := by
  simp [magicTensor, takeLeft]

/-- Helper for `homTensor_intertwines_magicTensor` on `id1`. -/
private theorem intertwines_id1 {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) (G H : SimpleGraphSpec n) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .id1 G) * magicTensor U 1 =
      magicTensor U 1 * scalarOpMatrix (Hilb := Hilb) (homTensor .id1 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_one,
    Matrix.of_apply]
  have hL : (∑ w : Fin 1 → Fin n,
      (((if g 0 = w 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
        U.entry (w 0) (h 0)) = U.entry (g 0) (h 0) := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro w _ hne
      have h0 : g 0 ≠ w 0 := fun he => hne (funext fun i => by fin_cases i; exact he.symm)
      simp [h0]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hR : (∑ w : Fin 1 → Fin n,
      U.entry (g 0) (w 0) *
        (((if w 0 = h 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) =
      U.entry (g 0) (h 0) := by
    rw [Finset.sum_eq_single h]
    · simp
    · intro w _ hne
      have h0 : w 0 ≠ h 0 := fun he => hne (funext fun i => by fin_cases i; exact he)
      simp [h0]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [hL, hR]

/-- Helper for `homTensor_intertwines_magicTensor` on `edge11`. -/
private theorem intertwines_edge11 {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} {G H : SimpleGraphSpec n} (U : MagicUnitary Hilb n)
    (hcomm : ∀ g h : Fin n,
      (∑ g' : Fin n, if G.adj g g' = true then U.entry g' h else 0) =
      (∑ h' : Fin n, if H.adj h' h = true then U.entry g h' else 0)) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .edge11 G) * magicTensor U 1 =
      magicTensor U 1 * scalarOpMatrix (Hilb := Hilb) (homTensor .edge11 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_one,
    Matrix.of_apply]
  let mk1 (x : Fin n) : Fin 1 → Fin n := fun _ => x
  let eqv : Fin n ≃ (Fin 1 → Fin n) :=
    ⟨mk1, fun w => w 0, fun _ => rfl, fun w => funext fun i => by fin_cases i; rfl⟩
  have hbijL : (∑ w : Fin 1 → Fin n,
      (((if G.adj (g 0) (w 0) = true then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
        U.entry (w 0) (h 0)) =
      ∑ g' : Fin n, if G.adj (g 0) g' = true then U.entry g' (h 0) else 0 := by
    refine Fintype.sum_equiv eqv.symm _ _ fun w => ?_
    change (((if G.adj (g 0) (w 0) = true then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
      U.entry (w 0) (h 0) =
      if G.adj (g 0) (w 0) = true then U.entry (w 0) (h 0) else 0
    cases ha : G.adj (g 0) (w 0) <;> simp
  have hbijR : (∑ w : Fin 1 → Fin n,
      U.entry (g 0) (w 0) *
        (((if H.adj (w 0) (h 0) = true then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) =
      ∑ h' : Fin n, if H.adj h' (h 0) = true then U.entry (g 0) h' else 0 := by
    refine Fintype.sum_equiv eqv.symm _ _ fun w => ?_
    change U.entry (g 0) (w 0) *
      (((if H.adj (w 0) (h 0) = true then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) =
      if H.adj (w 0) (h 0) = true then U.entry (g 0) (w 0) else 0
    cases ha : H.adj (w 0) (h 0) <;> simp
  rw [hbijL, hbijR, hcomm (g 0) (h 0)]

/-- Helper for `homTensor_intertwines_magicTensor` on `unit01`. -/
private theorem intertwines_unit01 {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) (G H : SimpleGraphSpec n) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .unit01 G) * magicTensor U 1 =
      magicTensor U 0 * scalarOpMatrix (Hilb := Hilb) (homTensor .unit01 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_one,
    magicTensor_zero, Matrix.of_apply]
  let mk1 (x : Fin n) : Fin 1 → Fin n := fun _ => x
  let eqv : Fin n ≃ (Fin 1 → Fin n) :=
    ⟨mk1, fun w => w 0, fun _ => rfl, fun w => funext fun i => by fin_cases i; rfl⟩
  have hL : (∑ w : Fin 1 → Fin n,
      ((1 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb) * U.entry (w 0) (h 0)) =
      ∑ g' : Fin n, U.entry g' (h 0) := by
    refine Fintype.sum_equiv eqv.symm _ _ fun w => by simp [eqv, mk1]
  have hR : (∑ w : Fin 0 → Fin n,
      (1 : Hilb →L[ℂ] Hilb) * (((1 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) = 1 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro b _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [hL, U.col_sum (h 0), hR]

/-- Helper for `homTensor_intertwines_magicTensor` on `counit10`. -/
private theorem intertwines_counit10 {Hilb : Type} [NormedAddCommGroup Hilb]
    [InnerProductSpace ℂ Hilb] [CompleteSpace Hilb] {n : Nat}
    (U : MagicUnitary Hilb n) (G H : SimpleGraphSpec n) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .counit10 G) * magicTensor U 0 =
      magicTensor U 1 * scalarOpMatrix (Hilb := Hilb) (homTensor .counit10 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_one,
    magicTensor_zero, Matrix.of_apply]
  let mk1 (x : Fin n) : Fin 1 → Fin n := fun _ => x
  let eqv : Fin n ≃ (Fin 1 → Fin n) :=
    ⟨mk1, fun w => w 0, fun _ => rfl, fun w => funext fun i => by fin_cases i; rfl⟩
  have hL : (∑ w : Fin 0 → Fin n,
      ((1 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb) * (1 : Hilb →L[ℂ] Hilb)) = 1 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp
    · intro b _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hR : (∑ w : Fin 1 → Fin n,
      U.entry (g 0) (w 0) * (((1 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) =
      ∑ h' : Fin n, U.entry (g 0) h' := by
    refine Fintype.sum_equiv eqv.symm _ _ fun w => by simp [eqv, mk1]
  rw [hL, hR, U.row_sum (g 0)]

/-- Helper for `homTensor_intertwines_magicTensor` on `merge21`. -/
private theorem intertwines_merge21 {Hilb : Type} [NormedAddCommGroup Hilb]
    [InnerProductSpace ℂ Hilb] [CompleteSpace Hilb] {n : Nat}
    (U : MagicUnitary Hilb n) (G H : SimpleGraphSpec n) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .merge21 G) * magicTensor U 1 =
      magicTensor U 2 * scalarOpMatrix (Hilb := Hilb) (homTensor .merge21 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_one,
    magicTensor_two, Matrix.of_apply]
  let g0 : Fin 1 → Fin n := fun _ => g 0
  have hL : (∑ w : Fin 1 → Fin n,
      (((if g 0 = w 0 ∧ g 1 = w 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
        U.entry (w 0) (h 0)) =
      if g 0 = g 1 then U.entry (g 0) (h 0) else 0 := by
    by_cases h01 : g 0 = g 1
    · rw [Finset.sum_eq_single g0]
      · simp [g0, h01]
      · intro w _ hne
        have hw : w 0 ≠ g 0 := fun he => hne (funext fun i => by fin_cases i; exact he)
        simp [hw.symm]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · simp only [h01, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hn : ¬ (g 0 = w 0 ∧ g 1 = w 0) := fun ⟨ha, hb⟩ => h01 (ha.trans hb.symm)
      simp [hn]
  let h0w : Fin 2 → Fin n := fun _ => h 0
  have hR : (∑ w : Fin 2 → Fin n,
      (U.entry (g 0) (w 0) * U.entry (g 1) (w 1)) *
        (((if w 0 = h 0 ∧ w 1 = h 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) =
      U.entry (g 0) (h 0) * U.entry (g 1) (h 0) := by
    rw [Finset.sum_eq_single h0w]
    · simp [h0w]
    · intro w _ hne
      have hn : ¬ (w 0 = h 0 ∧ w 1 = h 0) := fun ⟨ha, hb⟩ =>
        hne (funext fun i => by fin_cases i <;> [exact ha; exact hb])
      simp [hn]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [hL, hR]
  by_cases h01 : g 0 = g 1
  · simp [h01, U.idem (g 1) (h 0)]
  · simp [h01, U.col_orthog (h 0) h01]

/-- Helper for `homTensor_intertwines_magicTensor` on `split12`. -/
private theorem intertwines_split12 {Hilb : Type} [NormedAddCommGroup Hilb]
    [InnerProductSpace ℂ Hilb] [CompleteSpace Hilb] {n : Nat}
    (U : MagicUnitary Hilb n) (G H : SimpleGraphSpec n) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .split12 G) * magicTensor U 2 =
      magicTensor U 1 * scalarOpMatrix (Hilb := Hilb) (homTensor .split12 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_one,
    magicTensor_two, Matrix.of_apply]
  let g0w : Fin 2 → Fin n := fun _ => g 0
  have hL : (∑ w : Fin 2 → Fin n,
      (((if g 0 = w 0 ∧ g 0 = w 1 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
        (U.entry (w 0) (h 0) * U.entry (w 1) (h 1))) =
      U.entry (g 0) (h 0) * U.entry (g 0) (h 1) := by
    rw [Finset.sum_eq_single g0w]
    · simp [g0w]
    · intro w _ hne
      have hn : ¬ (g 0 = w 0 ∧ g 0 = w 1) := fun ⟨ha, hb⟩ =>
        hne (funext fun i => by fin_cases i <;> [exact ha.symm; exact hb.symm])
      simp [hn]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  let h0w : Fin 1 → Fin n := fun _ => h 0
  have hR : (∑ w : Fin 1 → Fin n,
      U.entry (g 0) (w 0) *
        (((if w 0 = h 0 ∧ w 0 = h 1 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) =
      if h 0 = h 1 then U.entry (g 0) (h 0) else 0 := by
    by_cases h01 : h 0 = h 1
    · rw [Finset.sum_eq_single h0w]
      · simp [h0w, h01]
      · intro w _ hne
        have hw : w 0 ≠ h 0 := fun he => hne (funext fun i => by fin_cases i; exact he)
        simp [hw]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · simp only [h01, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hn : ¬ (w 0 = h 0 ∧ w 0 = h 1) := fun ⟨ha, hb⟩ => h01 (ha.symm.trans hb)
      simp [hn]
  rw [hL, hR]
  by_cases h01 : h 0 = h 1
  · simp [h01, U.idem (g 0) (h 1)]
  · simp [h01, U.row_orthog (g 0) h01]

/-- Helper for `homTensor_intertwines_magicTensor` on `cup02`. -/
private theorem intertwines_cup02 {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) (G H : SimpleGraphSpec n) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .cup02 G) * magicTensor U 2 =
      magicTensor U 0 * scalarOpMatrix (Hilb := Hilb) (homTensor .cup02 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_zero,
    magicTensor_two, Matrix.of_apply]
  have hL : (∑ w : Fin 2 → Fin n,
      (((if w 0 = w 1 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
        (U.entry (w 0) (h 0) * U.entry (w 1) (h 1))) =
      ∑ x : Fin n, U.entry x (h 0) * U.entry x (h 1) := by
    have hbij : (∑ x : Fin n, U.entry x (h 0) * U.entry x (h 1)) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin 2 → Fin n => w 0 = w 1),
          U.entry (w 0) (h 0) * U.entry (w 1) (h 1) := by
      refine Finset.sum_bij (fun x _ _ => x) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x₁ _ x₂ _ heq; exact congrFun heq 0
      · intro w hw
        obtain ⟨_, h01⟩ := Finset.mem_filter.mp hw
        refine ⟨w 0, Finset.mem_univ _, funext fun i => by fin_cases i <;> [rfl; exact h01]⟩
      · intro x _; rfl
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h01 : w 0 = w 1
    · simp [h01]
    · simp [h01]
  have hR : (∑ w : Fin 0 → Fin n,
      (1 : Hilb →L[ℂ] Hilb) *
        (((if h 0 = h 1 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) =
      if h 0 = h 1 then 1 else 0 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · split_ifs <;> simp
    · intro b _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [hL, hR]
  by_cases h01 : h 0 = h 1
  · simp only [h01, ↓reduceIte, U.idem _ (h 1)]
    exact U.col_sum (h 1)
  · simp only [h01, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ => U.row_orthog x h01

/-- Helper for `homTensor_intertwines_magicTensor` on `cap20`. -/
private theorem intertwines_cap20 {Hilb : Type} [NormedAddCommGroup Hilb] [InnerProductSpace ℂ Hilb]
    [CompleteSpace Hilb] {n : Nat} (U : MagicUnitary Hilb n) (G H : SimpleGraphSpec n) :
    scalarOpMatrix (Hilb := Hilb) (homTensor .cap20 G) * magicTensor U 0 =
      magicTensor U 2 * scalarOpMatrix (Hilb := Hilb) (homTensor .cap20 H) := by
  refine Matrix.ext fun g h => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_zero,
    magicTensor_two, Matrix.of_apply]
  have hL : (∑ w : Fin 0 → Fin n,
      (((if g 0 = g 1 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
        (1 : Hilb →L[ℂ] Hilb)) =
      if g 0 = g 1 then 1 else 0 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · split_ifs <;> simp
    · intro b _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hR : (∑ w : Fin 2 → Fin n,
      (U.entry (g 0) (w 0) * U.entry (g 1) (w 1)) *
        (((if w 0 = w 1 then (1 : ℝ) else 0 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) =
      ∑ x : Fin n, U.entry (g 0) x * U.entry (g 1) x := by
    have hbij : (∑ x : Fin n, U.entry (g 0) x * U.entry (g 1) x) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin 2 → Fin n => w 0 = w 1),
          U.entry (g 0) (w 0) * U.entry (g 1) (w 1) := by
      refine Finset.sum_bij (fun x _ _ => x) ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro x₁ _ x₂ _ heq; exact congrFun heq 0
      · intro w hw
        obtain ⟨_, h01⟩ := Finset.mem_filter.mp hw
        refine ⟨w 0, Finset.mem_univ _, funext fun i => by fin_cases i <;> [rfl; exact h01]⟩
      · intro x _; rfl
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h01 : w 0 = w 1
    · simp [h01]
    · simp [h01]
  rw [hL, hR]
  by_cases h01 : g 0 = g 1
  · simp only [h01, ↓reduceIte, U.idem (g 1)]
    exact (U.row_sum (g 1)).symm
  · simp only [h01, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun x _ => U.col_orthog x h01

/-- Helper for `homTensor_intertwines_magicTensor` on tensor products `tensor D₁ D₂`. -/
private theorem intertwines_tensor {Hilb : Type} [NormedAddCommGroup Hilb]
    [InnerProductSpace ℂ Hilb] [CompleteSpace Hilb] {n k₁ l₁ k₂ l₂ : Nat}
    {G H : SimpleGraphSpec n} (U : MagicUnitary Hilb n)
    (D₁ : PlanarBilabelled k₁ l₁) (D₂ : PlanarBilabelled k₂ l₂)
    (ih₁ : scalarOpMatrix (Hilb := Hilb) (homTensor D₁ G) * magicTensor U l₁ =
      magicTensor U k₁ * scalarOpMatrix (Hilb := Hilb) (homTensor D₁ H))
    (ih₂ : scalarOpMatrix (Hilb := Hilb) (homTensor D₂ G) * magicTensor U l₂ =
      magicTensor U k₂ * scalarOpMatrix (Hilb := Hilb) (homTensor D₂ H)) :
    scalarOpMatrix (Hilb := Hilb) (homTensor (.tensor D₁ D₂) G) * magicTensor U (l₁ + l₂) =
      magicTensor U (k₁ + k₂) * scalarOpMatrix (Hilb := Hilb) (homTensor (.tensor D₁ D₂) H) := by
  refine Matrix.ext fun u v => ?_
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, Matrix.of_apply]
  have heqL : (∑ w,
      ((homTensor D₁ G (takeLeft u) (takeLeft w) *
        homTensor D₂ G (takeRight u) (takeRight w) : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb) *
        magicTensor U (l₁ + l₂) w v) =
      (∑ w₁, (homTensor D₁ G (takeLeft u) w₁ : ℂ) • (1 : Hilb →L[ℂ] Hilb) *
          magicTensor U l₁ w₁ (takeLeft v)) *
        (∑ w₂, (homTensor D₂ G (takeRight u) w₂ : ℂ) • (1 : Hilb →L[ℂ] Hilb) *
          magicTensor U l₂ w₂ (takeRight v)) := by
    rw [← Fintype.sum_equiv (equivSplit (Fin n) l₁ l₂)
      (fun p => ((homTensor D₁ G (takeLeft u) p.1 *
          homTensor D₂ G (takeRight u) p.2 : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb) *
        (magicTensor U l₁ p.1 (takeLeft v) * magicTensor U l₂ p.2 (takeRight v)))
      _ fun p => by
        dsimp only [equivSplit, Equiv.coe_fn_mk]
        rw [magicTensor_join, takeLeft_joinTuples, takeRight_joinTuples]]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    calc (((homTensor D₁ G (takeLeft u) w₁ *
            homTensor D₂ G (takeRight u) w₂ : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) *
          (magicTensor U l₁ w₁ (takeLeft v) * magicTensor U l₂ w₂ (takeRight v))
        = ((homTensor D₁ G (takeLeft u) w₁ : ℂ) *
            (homTensor D₂ G (takeRight u) w₂ : ℂ)) •
            (magicTensor U l₁ w₁ (takeLeft v) * magicTensor U l₂ w₂ (takeRight v)) := by
          rw [Complex.ofReal_mul, smul_mul_assoc, one_mul]
      _ = ((homTensor D₁ G (takeLeft u) w₁ : ℂ) • magicTensor U l₁ w₁ (takeLeft v)) *
            ((homTensor D₂ G (takeRight u) w₂ : ℂ) • magicTensor U l₂ w₂ (takeRight v)) := by
          rw [smul_mul_smul_comm]
      _ = ((homTensor D₁ G (takeLeft u) w₁ : ℂ) • (1 : Hilb →L[ℂ] Hilb) *
            magicTensor U l₁ w₁ (takeLeft v)) *
            ((homTensor D₂ G (takeRight u) w₂ : ℂ) • (1 : Hilb →L[ℂ] Hilb) *
            magicTensor U l₂ w₂ (takeRight v)) := by
          simp only [smul_mul_assoc, one_mul]
  have heqR : (∑ w,
      magicTensor U (k₁ + k₂) u w *
        ((homTensor D₁ H (takeLeft w) (takeLeft v) *
          homTensor D₂ H (takeRight w) (takeRight v) : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb)) =
      (∑ w₁, magicTensor U k₁ (takeLeft u) w₁ *
          ((homTensor D₁ H w₁ (takeLeft v) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) *
        (∑ w₂, magicTensor U k₂ (takeRight u) w₂ *
          ((homTensor D₂ H w₂ (takeRight v) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) := by
    rw [← Fintype.sum_equiv (equivSplit (Fin n) k₁ k₂)
      (fun p => (magicTensor U k₁ (takeLeft u) p.1 * magicTensor U k₂ (takeRight u) p.2) *
        ((homTensor D₁ H p.1 (takeLeft v) *
          homTensor D₂ H p.2 (takeRight v) : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))
      _ fun p => by
        dsimp only [equivSplit, Equiv.coe_fn_mk]
        rw [magicTensor_join, takeLeft_joinTuples, takeRight_joinTuples]]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    calc (magicTensor U k₁ (takeLeft u) w₁ * magicTensor U k₂ (takeRight u) w₂) *
          (((homTensor D₁ H w₁ (takeLeft v) *
            homTensor D₂ H w₂ (takeRight v) : ℝ) : ℂ) • (1 : Hilb →L[ℂ] Hilb))
        = ((homTensor D₁ H w₁ (takeLeft v) : ℂ) *
            (homTensor D₂ H w₂ (takeRight v) : ℂ)) •
            (magicTensor U k₁ (takeLeft u) w₁ * magicTensor U k₂ (takeRight u) w₂) := by
          rw [Complex.ofReal_mul, mul_smul_comm, mul_one]
      _ = ((homTensor D₁ H w₁ (takeLeft v) : ℂ) • magicTensor U k₁ (takeLeft u) w₁) *
            ((homTensor D₂ H w₂ (takeRight v) : ℂ) • magicTensor U k₂ (takeRight u) w₂) := by
          rw [smul_mul_smul_comm]
      _ = (magicTensor U k₁ (takeLeft u) w₁ *
            ((homTensor D₁ H w₁ (takeLeft v) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) *
            (magicTensor U k₂ (takeRight u) w₂ *
            ((homTensor D₂ H w₂ (takeRight v) : ℂ) • (1 : Hilb →L[ℂ] Hilb))) := by
          simp only [mul_smul_comm, mul_one]
  have h1 := congrFun (congrFun ih₁ (takeLeft u)) (takeLeft v)
  have h2 := congrFun (congrFun ih₂ (takeRight u)) (takeRight v)
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply] at h1 h2
  rw [heqL, heqR, h1, h2]

/-- Forward Mančinska–Roberson intertwiner lemma: every Hilbert-space `QuantumIso` witnesses
`M(D, G) U^{(l)} = U^{(k)} M(D, H)` for all planar bilabelled diagrams `D : PlanarBilabelled k l`. -/
theorem homTensor_intertwines_magicTensor {Hilb : Type} [NormedAddCommGroup Hilb]
    [InnerProductSpace ℂ Hilb] [CompleteSpace Hilb] {n : Nat}
    {G H : SimpleGraphSpec n} (U : MagicUnitary Hilb n)
    (hcomm : ∀ g h : Fin n,
      (∑ g' : Fin n, if G.adj g g' = true then U.entry g' h else 0) =
      (∑ h' : Fin n, if H.adj h' h = true then U.entry g h' else 0)) :
    ∀ {k l : Nat} (D : PlanarBilabelled k l),
      scalarOpMatrix (Hilb := Hilb) (homTensor D G) * magicTensor U l =
        magicTensor U k * scalarOpMatrix (Hilb := Hilb) (homTensor D H)
  | _, _, .empty00 => by
      refine Matrix.ext fun u v => ?_
      simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, homTensor, magicTensor_zero,
        Matrix.of_apply]
      rw [Finset.sum_eq_single Fin.elim0
        (fun b _ hne => absurd (funext fun i => Fin.elim0 i) hne)
        (fun ha => absurd (Finset.mem_univ _) ha),
        Finset.sum_eq_single Fin.elim0
        (fun b _ hne => absurd (funext fun i => Fin.elim0 i) hne)
        (fun ha => absurd (Finset.mem_univ _) ha)]
      simp
  | _, _, .id1 => intertwines_id1 U G H
  | _, _, .edge11 => intertwines_edge11 U hcomm
  | _, _, .unit01 => intertwines_unit01 U G H
  | _, _, .counit10 => intertwines_counit10 U G H
  | _, _, .merge21 => intertwines_merge21 U G H
  | _, _, .split12 => intertwines_split12 U G H
  | _, _, .cup02 => intertwines_cup02 U G H
  | _, _, .cap20 => intertwines_cap20 U G H
  | _, _, .tensor D₁ D₂ =>
      intertwines_tensor U D₁ D₂
        (homTensor_intertwines_magicTensor U hcomm D₁)
        (homTensor_intertwines_magicTensor U hcomm D₂)
  | _, _, .comp D₁ D₂ => by
      have ih₁ := homTensor_intertwines_magicTensor U hcomm D₁
      have ih₂ := homTensor_intertwines_magicTensor U hcomm D₂
      simp only [homTensor, scalarOpMatrix_mul]
      calc scalarOpMatrix (homTensor D₁ G) * scalarOpMatrix (homTensor D₂ G) * magicTensor U _
          = scalarOpMatrix (homTensor D₁ G) *
              (scalarOpMatrix (homTensor D₂ G) * magicTensor U _) := Matrix.mul_assoc _ _ _
        _ = scalarOpMatrix (homTensor D₁ G) *
              (magicTensor U _ * scalarOpMatrix (homTensor D₂ H)) := by rw [ih₂]
        _ = (scalarOpMatrix (homTensor D₁ G) * magicTensor U _) *
              scalarOpMatrix (homTensor D₂ H) := (Matrix.mul_assoc _ _ _).symm
        _ = magicTensor U _ * scalarOpMatrix (homTensor D₁ H) *
              scalarOpMatrix (homTensor D₂ H) := by rw [ih₁]
        _ = magicTensor U _ *
              (scalarOpMatrix (homTensor D₁ H) * scalarOpMatrix (homTensor D₂ H)) :=
              Matrix.mul_assoc _ _ _
  | _, _, .cast hk hl D₁ => by
      subst hk; subst hl
      have ih := homTensor_intertwines_magicTensor U hcomm D₁
      have hG : (Matrix.of fun u v => homTensor D₁ G (fun i => u i) (fun j => v j)) =
          homTensor D₁ G := by ext u v; rfl
      have hH : (Matrix.of fun u v => homTensor D₁ H (fun i => u i) (fun j => v j)) =
          homTensor D₁ H := by ext u v; rfl
      simpa [homTensor, hG, hH] using ih

/-- Every `QuantumIso G H` preserves `homTensor D` for every closed planar bilabelled
diagram `D : PlanarBilabelled 0 0`. -/
theorem quantumIso_implies_planar_hom_eq {n : Nat} {G H : SimpleGraphSpec n}
    (q : QuantumIso G H) :
    ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0 := by
  obtain ⟨Hilb, _, _, _, hnt, U, hcomm⟩ := q.exists_magic
  intro D
  have hint := homTensor_intertwines_magicTensor U hcomm D
  have h00 := congrFun (congrFun hint Fin.elim0) Fin.elim0
  simp only [Matrix.mul_apply, scalarOpMatrix, Matrix.map_apply, magicTensor_zero] at h00
  rw [Finset.sum_eq_single Fin.elim0
    (fun b _ hne => absurd (funext fun i => Fin.elim0 i) hne)
    (fun ha => absurd (Finset.mem_univ _) ha),
    Finset.sum_eq_single Fin.elim0
    (fun b _ hne => absurd (funext fun i => Fin.elim0 i) hne)
    (fun ha => absurd (Finset.mem_univ _) ha)] at h00
  simp only [mul_one, one_mul] at h00
  obtain ⟨v, hv⟩ := @exists_ne Hilb hnt 0
  have hv_eq := congrArg (fun T : Hilb →L[ℂ] Hilb => T v) h00
  change ((homTensor D G Fin.elim0 Fin.elim0 : ℝ) : ℂ) • v =
    ((homTensor D H Fin.elim0 Fin.elim0 : ℝ) : ℂ) • v at hv_eq
  exact Complex.ofReal_injective (smul_left_injective ℂ hv hv_eq)

/-- Compiled finite multigraph with explicit vertex equality constraints `eqs` and edges
`edges` over `Fin numV`. -/
structure CompiledDiagram (k l : Nat) where
  /- Number of internal vertices. -/
  numV : Nat
  /- Vertex identification constraints `φ a = φ b`. -/
  eqs : List (Fin numV × Fin numV)
  /- Adjacency constraints `G.adj (φ a) (φ b) = true`. -/
  edges : List (Fin numV × Fin numV)
  /- Left boundary vertex labels. -/
  left : Fin k → Fin numV
  /- Right boundary vertex labels. -/
  right : Fin l → Fin numV

/-- Exact real homomorphism count of `C : CompiledDiagram k l` into `G` pinned at boundaries `(u, v)`. -/
noncomputable def CompiledDiagram.eval {k l n : Nat} (C : CompiledDiagram k l) (G : SimpleGraphSpec n)
    (u : Fin k → Fin n) (v : Fin l → Fin n) : ℝ := by
  classical
  exact ∑ φ : Fin C.numV → Fin n,
    if (∀ i, φ (C.left i) = u i) ∧ (∀ j, φ (C.right j) = v j) ∧
        (∀ eq ∈ C.eqs, φ eq.1 = φ eq.2) ∧
        (∀ e ∈ C.edges, G.adj (φ e.1) (φ e.2) = true) then
      1
    else 0

/-- Embed a vertex of `Fin n₁` into `Fin (n₁ + n₂)` on the left. -/
private def inlV {n₁ n₂ : Nat} (a : Fin n₁) : Fin (n₁ + n₂) :=
  ⟨a.val, by omega⟩

/-- Embed a vertex of `Fin n₂` into `Fin (n₁ + n₂)` on the right. -/
private def inrV {n₁ n₂ : Nat} (b : Fin n₂) : Fin (n₁ + n₂) :=
  ⟨n₁ + b.val, by omega⟩

/-- Structural compiler from planar bilabelled diagrams `PlanarBilabelled k l` to
`CompiledDiagram k l`. -/
def compileDiagram : {k l : Nat} → PlanarBilabelled k l → CompiledDiagram k l
  | _, _, .empty00 =>
      { numV := 0, eqs := [], edges := [], left := Fin.elim0, right := Fin.elim0 }
  | _, _, .id1 =>
      { numV := 1, eqs := [], edges := [], left := fun _ => 0, right := fun _ => 0 }
  | _, _, .edge11 =>
      { numV := 2, eqs := [], edges := [(0, 1)], left := fun _ => 0, right := fun _ => 1 }
  | _, _, .unit01 =>
      { numV := 1, eqs := [], edges := [], left := Fin.elim0, right := fun _ => 0 }
  | _, _, .counit10 =>
      { numV := 1, eqs := [], edges := [], left := fun _ => 0, right := Fin.elim0 }
  | _, _, .merge21 =>
      { numV := 1, eqs := [], edges := [], left := fun _ => 0, right := fun _ => 0 }
  | _, _, .split12 =>
      { numV := 1, eqs := [], edges := [], left := fun _ => 0, right := fun _ => 0 }
  | _, _, .cup02 =>
      { numV := 1, eqs := [], edges := [], left := Fin.elim0, right := fun _ => 0 }
  | _, _, .cap20 =>
      { numV := 1, eqs := [], edges := [], left := fun _ => 0, right := Fin.elim0 }
  | _, _, .tensor (k₁ := k₁) (l₁ := l₁) (k₂ := k₂) (l₂ := l₂) D₁ D₂ =>
      let C₁ := compileDiagram D₁
      let C₂ := compileDiagram D₂
      { numV := C₁.numV + C₂.numV
        eqs := C₁.eqs.map (fun e => (inlV e.1, inlV e.2)) ++
          C₂.eqs.map (fun e => (inrV e.1, inrV e.2))
        edges := C₁.edges.map (fun e => (inlV e.1, inlV e.2)) ++
          C₂.edges.map (fun e => (inrV e.1, inrV e.2))
        left := fun i : Fin (k₁ + k₂) =>
          if h : i.val < k₁ then inlV (C₁.left ⟨i.val, h⟩)
          else inrV (C₂.left ⟨i.val - k₁, by omega⟩)
        right := fun j : Fin (l₁ + l₂) =>
          if h : j.val < l₁ then inlV (C₁.right ⟨j.val, h⟩)
          else inrV (C₂.right ⟨j.val - l₁, by omega⟩) }
  | _, _, .comp (m := m) D₁ D₂ =>
      let C₁ := compileDiagram D₁
      let C₂ := compileDiagram D₂
      { numV := C₁.numV + C₂.numV
        eqs := C₁.eqs.map (fun e => (inlV e.1, inlV e.2)) ++
          C₂.eqs.map (fun e => (inrV e.1, inrV e.2)) ++
          (List.finRange m).map (fun i => (inlV (C₁.right i), inrV (C₂.left i)))
        edges := C₁.edges.map (fun e => (inlV e.1, inlV e.2)) ++
          C₂.edges.map (fun e => (inrV e.1, inrV e.2))
        left := fun i => inlV (C₁.left i)
        right := fun j => inrV (C₂.right j) }
  | _, _, .cast hk hl D₁ =>
      let C₁ := compileDiagram D₁
      { numV := C₁.numV, eqs := C₁.eqs, edges := C₁.edges,
        left := fun i => C₁.left (Fin.cast hk.symm i),
        right := fun j => C₁.right (Fin.cast hl.symm j) }

/-- Equivalence factoring sums over `Fin 1 → α` to `α`. -/
private def equivFin1 {α : Type*} : (Fin 1 → α) ≃ α where
  toFun f := f 0
  invFun a _ := a
  left_inv f := funext fun i => by fin_cases i; rfl
  right_inv _ := rfl

/-- Equivalence factoring sums over `Fin 2 → α` to `α × α`. -/
def equivFin2 {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl

/-- Equivalence splitting `Fin (n₁ + n₂) → α` into `(Fin n₁ → α) × (Fin n₂ → α)`. -/
private def equivFinSplit (α : Type*) (n₁ n₂ : Nat) :
    (Fin (n₁ + n₂) → α) ≃ (Fin n₁ → α) × (Fin n₂ → α) where
  toFun φ := (fun i => φ (inlV i), fun j => φ (inrV j))
  invFun p x := if h : x.val < n₁ then p.1 ⟨x.val, h⟩ else p.2 ⟨x.val - n₁, by omega⟩
  left_inv φ := funext fun x => by
    dsimp only [inlV, inrV]
    by_cases hx : x.val < n₁
    · simp only [hx, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte]
      exact congrArg φ (Fin.ext (by dsimp only; omega))
  right_inv p := Prod.ext
    (funext fun i => by simp only [inlV, i.isLt, ↓reduceDIte])
    (funext fun j => by
      have hnot : ¬ (n₁ + j.val < n₁) := by omega
      simp only [inrV, hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega)))

/-- Auxiliary Boolean-product identity invariant to arbitrary `Decidable` instances. -/
private theorem ite_and_eq_mul_ite {P Q₁ Q₂ : Prop} [Decidable P] [Decidable Q₁] [Decidable Q₂]
    (h : P ↔ Q₁ ∧ Q₂) :
    (if P then (1 : ℝ) else 0) = (if Q₁ then (1 : ℝ) else 0) * (if Q₂ then (1 : ℝ) else 0) := by
  by_cases h1 : Q₁ <;> by_cases h2 : Q₂
  · have hp : P := h.mpr ⟨h1, h2⟩
    simp only [hp, h1, h2, ↓reduceIte, mul_one]
  · have hp : ¬ P := fun x => h2 (h.mp x).2
    simp only [hp, h1, h2, ↓reduceIte, mul_zero]
  · have hp : ¬ P := fun x => h1 (h.mp x).1
    simp only [hp, h1, h2, ↓reduceIte, zero_mul]
  · have hp : ¬ P := fun x => h1 (h.mp x).1
    simp only [hp, h1, h2, ↓reduceIte, zero_mul]

/-- Auxiliary `Bool`-`Prop` indicator cast invariant to `Decidable` instances. -/
private theorem ite_iff_natCast {P : Prop} {b : Bool} [Decidable P] (h : P ↔ b = true) :
    (if P then (1 : ℝ) else 0) = ((if b = true then (1 : Nat) else 0 : Nat) : ℝ) := by
  cases hb : b
  · have np : ¬ P := fun x => by rw [h, hb] at x; cases x
    simp only [np, ↓reduceIte, Bool.false_eq_true, Nat.cast_zero]
  · have hp : P := h.mpr hb
    simp only [hp, ↓reduceIte, Nat.cast_one]

/-- Sum over a `Subtype` expressed as an indicator sum over the ambient finite type. -/
private theorem sum_subtype_eq_sum_ite {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    (∑ x : { a : α // P a }, f x.1) = ∑ a : α, if P a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ => x.1)
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Helper factoring `CompiledDiagram.eval` for `tensor` diagrams. -/
private theorem compiledEval_tensor {n k₁ l₁ k₂ l₂ : Nat} (G : SimpleGraphSpec n)
    (D₁ : PlanarBilabelled k₁ l₁) (D₂ : PlanarBilabelled k₂ l₂)
    (u : Fin (k₁ + k₂) → Fin n) (v : Fin (l₁ + l₂) → Fin n) :
    (compileDiagram (.tensor D₁ D₂)).eval G u v =
      (compileDiagram D₁).eval G (takeLeft u) (takeLeft v) *
        (compileDiagram D₂).eval G (takeRight u) (takeRight v) := by
  classical
  let C₁ := compileDiagram D₁
  let C₂ := compileDiagram D₂
  change (∑ φ : Fin (C₁.numV + C₂.numV) → Fin n,
      if (∀ i : Fin (k₁ + k₂),
            φ (if h : i.val < k₁ then inlV (C₁.left ⟨i.val, h⟩)
              else inrV (C₂.left ⟨i.val - k₁, by omega⟩)) = u i) ∧
          (∀ j : Fin (l₁ + l₂),
            φ (if h : j.val < l₁ then inlV (C₁.right ⟨j.val, h⟩)
              else inrV (C₂.right ⟨j.val - l₁, by omega⟩)) = v j) ∧
          (∀ eq ∈ (C₁.eqs.map (fun e => (inlV e.1, inlV e.2)) ++
              C₂.eqs.map (fun e => (inrV e.1, inrV e.2))), φ eq.1 = φ eq.2) ∧
          (∀ e ∈ (C₁.edges.map (fun e => (inlV e.1, inlV e.2)) ++
              C₂.edges.map (fun e => (inrV e.1, inrV e.2))), G.adj (φ e.1) (φ e.2) = true) then
        (1 : ℝ) else 0) =
    (∑ φ₁ : Fin C₁.numV → Fin n,
      if (∀ i, φ₁ (C₁.left i) = takeLeft u i) ∧ (∀ j, φ₁ (C₁.right j) = takeLeft v j) ∧
          (∀ eq ∈ C₁.eqs, φ₁ eq.1 = φ₁ eq.2) ∧
          (∀ e ∈ C₁.edges, G.adj (φ₁ e.1) (φ₁ e.2) = true) then (1 : ℝ) else 0) *
    (∑ φ₂ : Fin C₂.numV → Fin n,
      if (∀ i, φ₂ (C₂.left i) = takeRight u i) ∧ (∀ j, φ₂ (C₂.right j) = takeRight v j) ∧
          (∀ eq ∈ C₂.eqs, φ₂ eq.1 = φ₂ eq.2) ∧
          (∀ e ∈ C₂.edges, G.adj (φ₂ e.1) (φ₂ e.2) = true) then (1 : ℝ) else 0)
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (equivFinSplit (Fin n) C₁.numV C₂.numV) _ _ fun φ => ?_)
  dsimp only [equivFinSplit, Equiv.coe_fn_mk]
  refine ite_and_eq_mul_ite ?_
  constructor
  · rintro ⟨hl, hr, hq, he⟩
    refine ⟨⟨fun i => by simpa [takeLeft, i.isLt] using hl ⟨i.val, by omega⟩,
        fun j => by simpa [takeLeft, j.isLt] using hr ⟨j.val, by omega⟩,
        fun e hme => hq _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, hme, rfl⟩))),
        fun e hme => he _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, hme, rfl⟩)))⟩,
      ⟨fun i => by
        have hn : ¬ (k₁ + i.val < k₁) := by omega
        simpa [takeRight, hn] using hl ⟨k₁ + i.val, by omega⟩,
       fun j => by
        have hn : ¬ (l₁ + j.val < l₁) := by omega
        simpa [takeRight, hn] using hr ⟨l₁ + j.val, by omega⟩,
       fun e hme => hq _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e, hme, rfl⟩))),
       fun e hme => he _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e, hme, rfl⟩)))⟩⟩
  · rintro ⟨⟨hl1, hr1, hq1, he1⟩, ⟨hl2, hr2, hq2, he2⟩⟩
    refine ⟨fun i => ?_, fun j => ?_, fun eq hmq => ?_, fun e hme => ?_⟩
    · by_cases hi : i.val < k₁
      · simp only [hi, ↓reduceDIte]; exact hl1 ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        have h := hl2 ⟨i.val - k₁, by omega⟩
        dsimp only [takeRight] at h
        rwa [show (⟨k₁ + (i.val - k₁), by omega⟩ : Fin (k₁ + k₂)) = i from
          Fin.ext (by dsimp only; omega)] at h
    · by_cases hj : j.val < l₁
      · simp only [hj, ↓reduceDIte]; exact hr1 ⟨j.val, hj⟩
      · simp only [hj, ↓reduceDIte]
        have h := hr2 ⟨j.val - l₁, by omega⟩
        dsimp only [takeRight] at h
        rwa [show (⟨l₁ + (j.val - l₁), by omega⟩ : Fin (l₁ + l₂)) = j from
          Fin.ext (by dsimp only; omega)] at h
    · rcases List.mem_append.mp hmq with hL | hR
      · rcases List.mem_map.mp hL with ⟨e, heL, rfl⟩; exact hq1 e heL
      · rcases List.mem_map.mp hR with ⟨e, heR, rfl⟩; exact hq2 e heR
    · rcases List.mem_append.mp hme with hL | hR
      · rcases List.mem_map.mp hL with ⟨e, heL, rfl⟩; exact he1 e heL
      · rcases List.mem_map.mp hR with ⟨e, heR, rfl⟩; exact he2 e heR

/-- Helper factoring `CompiledDiagram.eval` for `comp` diagrams. -/
private theorem compiledEval_comp {n k m l : Nat} (G : SimpleGraphSpec n)
    (D₁ : PlanarBilabelled k m) (D₂ : PlanarBilabelled m l)
    (u : Fin k → Fin n) (v : Fin l → Fin n) :
    (compileDiagram (.comp D₁ D₂)).eval G u v =
      ∑ w : Fin m → Fin n, (compileDiagram D₁).eval G u w * (compileDiagram D₂).eval G w v := by
  classical
  let C₁ := compileDiagram D₁
  let C₂ := compileDiagram D₂
  change (∑ φ : Fin (C₁.numV + C₂.numV) → Fin n,
      if (∀ i, φ (inlV (C₁.left i)) = u i) ∧ (∀ j, φ (inrV (C₂.right j)) = v j) ∧
          (∀ eq ∈ (C₁.eqs.map (fun e => (inlV e.1, inlV e.2)) ++
              C₂.eqs.map (fun e => (inrV e.1, inrV e.2)) ++
              (List.finRange m).map (fun i => (inlV (C₁.right i), inrV (C₂.left i)))),
            φ eq.1 = φ eq.2) ∧
          (∀ e ∈ (C₁.edges.map (fun e => (inlV e.1, inlV e.2)) ++
              C₂.edges.map (fun e => (inrV e.1, inrV e.2))), G.adj (φ e.1) (φ e.2) = true) then
        (1 : ℝ) else 0) =
    ∑ w : Fin m → Fin n,
      (∑ φ₁ : Fin C₁.numV → Fin n,
        if (∀ i, φ₁ (C₁.left i) = u i) ∧ (∀ j, φ₁ (C₁.right j) = w j) ∧
            (∀ eq ∈ C₁.eqs, φ₁ eq.1 = φ₁ eq.2) ∧
            (∀ e ∈ C₁.edges, G.adj (φ₁ e.1) (φ₁ e.2) = true) then (1 : ℝ) else 0) *
      (∑ φ₂ : Fin C₂.numV → Fin n,
        if (∀ i, φ₂ (C₂.left i) = w i) ∧ (∀ j, φ₂ (C₂.right j) = v j) ∧
            (∀ eq ∈ C₂.eqs, φ₂ eq.1 = φ₂ eq.2) ∧
            (∀ e ∈ C₂.edges, G.adj (φ₂ e.1) (φ₂ e.2) = true) then (1 : ℝ) else 0)
  let heqv := equivFinSplit (Fin n) C₁.numV C₂.numV
  let eqvFib : ((Fin C₁.numV → Fin n) × (Fin C₂.numV → Fin n)) ≃
      Σ w : Fin m → Fin n,
        { p₁ : Fin C₁.numV → Fin n // ∀ i, p₁ (C₁.right i) = w i } ×
        (Fin C₂.numV → Fin n) :=
    { toFun p := ⟨fun i => p.1 (C₁.right i), (⟨p.1, fun _ => rfl⟩, p.2)⟩
      invFun s := (s.2.1.1, s.2.2)
      left_inv _ := rfl
      right_inv s := by
        rcases s with ⟨w, ⟨p₁, hp₁⟩, p₂⟩
        have hw : (fun i => p₁ (C₁.right i)) = w := funext hp₁
        subst hw; rfl }
  rw [Fintype.sum_equiv (heqv.trans eqvFib) _
    (fun s =>
      (if (∀ i, s.2.1.1 (C₁.left i) = u i) ∧ (∀ j, s.2.1.1 (C₁.right j) = s.1 j) ∧
          (∀ eq ∈ C₁.eqs, s.2.1.1 eq.1 = s.2.1.1 eq.2) ∧
          (∀ e ∈ C₁.edges, G.adj (s.2.1.1 e.1) (s.2.1.1 e.2) = true) then (1 : ℝ) else 0) *
      (if (∀ i, s.2.2 (C₂.left i) = s.1 i) ∧ (∀ j, s.2.2 (C₂.right j) = v j) ∧
          (∀ eq ∈ C₂.eqs, s.2.2 eq.1 = s.2.2 eq.2) ∧
          (∀ e ∈ C₂.edges, G.adj (s.2.2 e.1) (s.2.2 e.2) = true) then (1 : ℝ) else 0))]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    have hmul_eq :
        (∑ x : { p₁ : Fin C₁.numV → Fin n // ∀ j, p₁ (C₁.right j) = w j },
          ∑ y : Fin C₂.numV → Fin n,
            (if (∀ i, x.1 (C₁.left i) = u i) ∧ (∀ j, x.1 (C₁.right j) = w j) ∧
                (∀ eq ∈ C₁.eqs, x.1 eq.1 = x.1 eq.2) ∧
                (∀ e ∈ C₁.edges, G.adj (x.1 e.1) (x.1 e.2) = true) then (1 : ℝ) else 0) *
            (if (∀ i, y (C₂.left i) = w i) ∧ (∀ j, y (C₂.right j) = v j) ∧
                (∀ eq ∈ C₂.eqs, y eq.1 = y eq.2) ∧
                (∀ e ∈ C₂.edges, G.adj (y e.1) (y e.2) = true) then (1 : ℝ) else 0)) =
        (∑ x : { p₁ : Fin C₁.numV → Fin n // ∀ j, p₁ (C₁.right j) = w j },
          if (∀ i, x.1 (C₁.left i) = u i) ∧ (∀ j, x.1 (C₁.right j) = w j) ∧
              (∀ eq ∈ C₁.eqs, x.1 eq.1 = x.1 eq.2) ∧
              (∀ e ∈ C₁.edges, G.adj (x.1 e.1) (x.1 e.2) = true) then (1 : ℝ) else 0) *
        (∑ y : Fin C₂.numV → Fin n,
          if (∀ i, y (C₂.left i) = w i) ∧ (∀ j, y (C₂.right j) = v j) ∧
              (∀ eq ∈ C₂.eqs, y eq.1 = y eq.2) ∧
              (∀ e ∈ C₂.edges, G.adj (y e.1) (y e.2) = true) then (1 : ℝ) else 0) :=
      (Finset.sum_mul_sum _ _ _ _).symm
    rw [hmul_eq]
    refine congrArg (· * _) ?_
    refine (sum_subtype_eq_sum_ite (fun φ : Fin C₁.numV → Fin n => ∀ j, φ (C₁.right j) = w j)
      (fun φ : Fin C₁.numV → Fin n =>
        if (∀ i, φ (C₁.left i) = u i) ∧ (∀ j, φ (C₁.right j) = w j) ∧
          (∀ eq ∈ C₁.eqs, φ eq.1 = φ eq.2) ∧
          (∀ e ∈ C₁.edges, G.adj (φ e.1) (φ e.2) = true) then (1 : ℝ) else 0)).trans ?_
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases hW : ∀ j, φ (C₁.right j) = w j
    · rw [ite_eq_left_iff.mpr fun h => absurd hW h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hW,
        ite_eq_right_iff.mpr fun h => absurd h.2.1 hW]
  · intro φ
    dsimp only [Equiv.trans_apply, heqv, eqvFib, equivFinSplit, Equiv.coe_fn_mk]
    refine ite_and_eq_mul_ite ?_
    constructor
    · rintro ⟨hl, hr, hq, he⟩
      refine ⟨⟨hl, fun _ => rfl,
          fun e hme => hq _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨e, hme, rfl⟩))))),
          fun e hme => he _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e, hme, rfl⟩)))⟩,
        ⟨fun i => (hq _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr
            ⟨i, List.mem_finRange i, rfl⟩)))).symm,
          hr,
          fun e hme => hq _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inr (List.mem_map.mpr ⟨e, hme, rfl⟩))))),
          fun e hme => he _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e, hme, rfl⟩)))⟩⟩
    · rintro ⟨⟨hl, _, hq1, he1⟩, ⟨hglue, hr, hq2, he2⟩⟩
      refine ⟨hl, hr, fun eq hmq => ?_, fun e hme => ?_⟩
      · rcases List.mem_append.mp hmq with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨e, he1', rfl⟩; exact hq1 e he1'
          · rcases List.mem_map.mp h2 with ⟨e, he2', rfl⟩; exact hq2 e he2'
        · rcases List.mem_map.mp h3 with ⟨i, _, rfl⟩; exact (hglue i).symm
      · rcases List.mem_append.mp hme with hL | hR
        · rcases List.mem_map.mp hL with ⟨e, heL, rfl⟩; exact he1 e heL
        · rcases List.mem_map.mp hR with ⟨e, heR, rfl⟩; exact he2 e heR

/-- Helper evaluating any 1-vertex unconstrained compiled diagram over `Fin n`. -/
private theorem eval_one_vertex_eq {k l n : Nat} (G : SimpleGraphSpec n)
    (left : Fin k → Fin 1) (right : Fin l → Fin 1) (u : Fin k → Fin n) (v : Fin l → Fin n) :
    ({ numV := 1, eqs := [], edges := [], left := left, right := right } :
        CompiledDiagram k l).eval G u v =
      ∑ a : Fin n, if (∀ i, a = u i) ∧ (∀ j, a = v j) then (1 : ℝ) else 0 := by
  classical
  refine Fintype.sum_equiv (equivFin1 (α := Fin n)) _ _ fun f => ?_
  have hl : ∀ i : Fin k, left i = 0 := fun i => Fin.eq_zero (left i)
  have hr : ∀ j : Fin l, right j = 0 := fun j => Fin.eq_zero (right j)
  dsimp only [CompiledDiagram.eval]
  simp only [equivFin1, Equiv.coe_fn_mk, hl, hr, List.not_mem_nil, false_implies, implies_true,
    and_true]
  exact if_congr Iff.rfl rfl rfl

/-- Every planar bilabelled diagram `D` evaluates its homomorphism matrix `homTensor D G`
identically to its compiled diagram `(compileDiagram D).eval G`. -/
theorem homTensor_eq_compiledEval {n : Nat} (G : SimpleGraphSpec n) :
    ∀ {k l : Nat} (D : PlanarBilabelled k l) (u : Fin k → Fin n) (v : Fin l → Fin n),
      homTensor D G u v = (compileDiagram D).eval G u v
  | _, _, .empty00, u, v => by
      classical
      change (1 : ℝ) = ∑ φ : Fin 0 → Fin n,
        if (∀ i : Fin 0, φ (Fin.elim0 i) = u i) ∧ (∀ j : Fin 0, φ (Fin.elim0 j) = v j) ∧
            (∀ eq ∈ ([] : List (Fin 0 × Fin 0)), φ eq.1 = φ eq.2) ∧
            (∀ e ∈ ([] : List (Fin 0 × Fin 0)), G.adj (φ e.1) (φ e.2) = true) then 1 else 0
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin n)]
      · simp
      · intro b _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
      · intro ha; exact absurd (Finset.mem_univ _) ha
  | _, _, .id1, u, v => by
      change (if u 0 = v 0 then (1 : ℝ) else 0) = _
      rw [compileDiagram, eval_one_vertex_eq]
      by_cases huv : u 0 = v 0
      · rw [Finset.sum_eq_single (u 0)]
        · simp [huv]
        · intro a _ hne
          simp only [Fin.forall_fin_one]
          have hna : ¬ (a = u 0 ∧ a = v 0) := fun ⟨h1, _⟩ => hne h1
          simp [hna]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [huv, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [Fin.forall_fin_one]
        have hna : ¬ (a = u 0 ∧ a = v 0) := fun ⟨h1, h2⟩ => huv (h1.symm.trans h2)
        simp [hna]
  | _, _, .edge11, u, v => by
      classical
      change (if G.adj (u 0) (v 0) = true then (1 : ℝ) else 0) =
        ∑ φ : Fin 2 → Fin n,
          if (∀ i : Fin 1, φ 0 = u i) ∧ (∀ j : Fin 1, φ 1 = v j) ∧
              (∀ eq ∈ ([] : List (Fin 2 × Fin 2)), φ eq.1 = φ eq.2) ∧
              (∀ e ∈ ([(0, 1)] : List (Fin 2 × Fin 2)), G.adj (φ e.1) (φ e.2) = true) then
            (1 : ℝ) else 0
      rw [eq_comm]
      refine (Fintype.sum_equiv (equivFin2 (α := Fin n)) _
        (fun p : Fin n × Fin n =>
          if p.1 = u 0 ∧ p.2 = v 0 ∧ G.adj p.1 p.2 = true then (1 : ℝ) else 0) fun f => by
          simp only [equivFin2, Equiv.coe_fn_mk, List.not_mem_nil, false_implies, implies_true,
            true_and, List.mem_singleton, forall_eq, Fin.forall_fin_one]
          exact if_congr Iff.rfl rfl rfl).trans ?_
      by_cases huv : G.adj (u 0) (v 0) = true
      · rw [Finset.sum_eq_single (u 0, v 0)]
        · simp [huv]
        · intro p _ hne
          split_ifs with hcond
          · exact absurd (Prod.ext hcond.1 hcond.2.1) hne
          · rfl
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [huv, Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hcond
        · rcases hcond with ⟨h1, h2, hadj⟩
          rw [h1, h2] at hadj
          exact absurd hadj huv
        · rfl
  | _, _, .unit01, u, v => by
      change (1 : ℝ) = _
      rw [compileDiagram, eval_one_vertex_eq]
      rw [Finset.sum_eq_single (v 0)]
      · simp
      · intro a _ hne
        simp only [Fin.forall_fin_one, IsEmpty.forall_iff, true_and]
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
  | _, _, .counit10, u, v => by
      change (1 : ℝ) = _
      rw [compileDiagram, eval_one_vertex_eq]
      rw [Finset.sum_eq_single (u 0)]
      · simp
      · intro a _ hne
        simp only [Fin.forall_fin_one, IsEmpty.forall_iff]
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
  | _, _, .merge21, u, v => by
      change (if u 0 = v 0 ∧ u 1 = v 0 then (1 : ℝ) else 0) = _
      rw [compileDiagram, eval_one_vertex_eq]
      by_cases huv : u 0 = v 0 ∧ u 1 = v 0
      · rw [Finset.sum_eq_single (v 0)]
        · simp [huv.1, huv.2]
        · intro a _ hne
          simp only [Fin.forall_fin_two, Fin.forall_fin_one]
          have hna : ¬ ((a = u 0 ∧ a = u 1) ∧ a = v 0) := fun ⟨_, h⟩ => hne h
          simp [hna]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [huv, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [Fin.forall_fin_two, Fin.forall_fin_one]
        have hna : ¬ ((a = u 0 ∧ a = u 1) ∧ a = v 0) := fun ⟨⟨h1, h2⟩, h3⟩ =>
          huv ⟨h1.symm.trans h3, h2.symm.trans h3⟩
        simp [hna]
  | _, _, .split12, u, v => by
      change (if u 0 = v 0 ∧ u 0 = v 1 then (1 : ℝ) else 0) = _
      rw [compileDiagram, eval_one_vertex_eq]
      by_cases huv : u 0 = v 0 ∧ u 0 = v 1
      · rw [Finset.sum_eq_single (u 0)]
        · simp [huv.1]
        · intro a _ hne
          simp only [Fin.forall_fin_two, Fin.forall_fin_one]
          have hna : ¬ (a = u 0 ∧ (a = v 0 ∧ a = v 1)) := fun ⟨h, _⟩ => hne h
          simp [hna]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [huv, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [Fin.forall_fin_two, Fin.forall_fin_one]
        have hna : ¬ (a = u 0 ∧ (a = v 0 ∧ a = v 1)) := fun ⟨h1, h2, h3⟩ =>
          huv ⟨h1.symm.trans h2, h1.symm.trans h3⟩
        simp [hna]
  | _, _, .cup02, u, v => by
      change (if v 0 = v 1 then (1 : ℝ) else 0) = _
      rw [compileDiagram, eval_one_vertex_eq]
      by_cases h01 : v 0 = v 1
      · rw [Finset.sum_eq_single (v 0)]
        · simp [h01]
        · intro a _ hne
          simp only [Fin.forall_fin_two, IsEmpty.forall_iff]
          have hna : ¬ (a = v 0 ∧ a = v 1) := fun ⟨h1, _⟩ => hne h1
          simp [hna]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [h01, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [Fin.forall_fin_two, IsEmpty.forall_iff]
        have hna : ¬ (a = v 0 ∧ a = v 1) := fun ⟨h1, h2⟩ => h01 (h1.symm.trans h2)
        simp [hna]
  | _, _, .cap20, u, v => by
      change (if u 0 = u 1 then (1 : ℝ) else 0) = _
      rw [compileDiagram, eval_one_vertex_eq]
      by_cases h01 : u 0 = u 1
      · rw [Finset.sum_eq_single (u 0)]
        · simp [h01]
        · intro a _ hne
          simp only [Fin.forall_fin_two, IsEmpty.forall_iff]
          have hna : ¬ (a = u 0 ∧ a = u 1) := fun ⟨h1, _⟩ => hne h1
          simp [hna]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · simp only [h01, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [Fin.forall_fin_two, IsEmpty.forall_iff]
        have hna : ¬ (a = u 0 ∧ a = u 1) := fun ⟨h1, h2⟩ => h01 (h1.symm.trans h2)
        simp [hna]
  | _, _, .tensor D₁ D₂, u, v => by
      simp only [homTensor, Matrix.of_apply, homTensor_eq_compiledEval G D₁,
        homTensor_eq_compiledEval G D₂]
      exact (compiledEval_tensor G D₁ D₂ u v).symm
  | _, _, .comp D₁ D₂, u, v => by
      simp only [homTensor, Matrix.mul_apply, homTensor_eq_compiledEval G D₁,
        homTensor_eq_compiledEval G D₂]
      exact (compiledEval_comp G D₁ D₂ u v).symm
  | _, _, .cast hk hl D₁, u, v => by
      subst hk; subst hl
      change homTensor D₁ G u v = (compileDiagram D₁).eval G u v
      exact homTensor_eq_compiledEval G D₁ u v

/-- A finite simple graph `F : SimpleGraphSpec m` is planar-diagram-representable when some
closed planar bilabelled diagram `D : PlanarBilabelled 0 0` computes `homCount F G` for every `G`. -/
def IsPlanarDiagramGraph {m : Nat} (F : SimpleGraphSpec m) : Prop :=
  ∃ D : PlanarBilabelled 0 0,
    ∀ {n : Nat} (G : SimpleGraphSpec n), homTensor D G Fin.elim0 Fin.elim0 = (homCount F G : ℝ)

/-- Inductive equivalence closure of a finite constraint list `eqs` over `Fin numV`. -/
private inductive EqClosure {numV : Nat} (eqs : List (Fin numV × Fin numV)) :
    Fin numV → Fin numV → Prop where
  | base {a b : Fin numV} : (a, b) ∈ eqs → EqClosure eqs a b
  | refl (a : Fin numV) : EqClosure eqs a a
  | symm {a b : Fin numV} : EqClosure eqs a b → EqClosure eqs b a
  | trans {a b c : Fin numV} : EqClosure eqs a b → EqClosure eqs b c → EqClosure eqs a c

/-- Every closed planar bilabelled diagram `D : PlanarBilabelled 0 0` either vanishes on every
simple graph (when edge constraints collapse into a self-loop) or realizes `homCount F G` for a
simple planar-diagram graph `F`. -/
theorem planarDiagram_zero_or_simpleGraph (D : PlanarBilabelled 0 0) :
    (∀ {n : Nat} (G : SimpleGraphSpec n), homTensor D G Fin.elim0 Fin.elim0 = 0) ∨
    ∃ (m : Nat) (F : SimpleGraphSpec m), IsPlanarDiagramGraph F ∧
      ∀ {n : Nat} (G : SimpleGraphSpec n), homTensor D G Fin.elim0 Fin.elim0 = (homCount F G : ℝ) := by
  classical
  let C := compileDiagram D
  let S : Setoid (Fin C.numV) :=
    ⟨EqClosure C.eqs, ⟨EqClosure.refl, EqClosure.symm, EqClosure.trans⟩⟩
  by_cases hloop : ∃ e ∈ C.edges, EqClosure C.eqs e.1 e.2
  · left
    intro n G
    rw [homTensor_eq_compiledEval G D Fin.elim0 Fin.elim0]
    simp only [CompiledDiagram.eval]
    refine Finset.sum_eq_zero fun φ _ => ?_
    obtain ⟨e, he, hcl⟩ := hloop
    split_ifs with hcond
    · have hfn : ∀ {x y : Fin C.numV}, EqClosure C.eqs x y → φ x = φ y := by
        intro x y hxy
        induction hxy with
        | base hab => exact hcond.2.2.1 _ hab
        | refl _ => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      have hadj := hcond.2.2.2 e he
      rw [hfn hcl, G.irrefl] at hadj
      cases hadj
    · rfl
  · right
    let instFin : Finite (Quotient S) := Finite.of_surjective (Quotient.mk S) Quotient.mk_surjective
    let instFintype : Fintype (Quotient S) := @Fintype.ofFinite _ instFin
    let m := @Fintype.card (Quotient S) instFintype
    let σ : Quotient S ≃ Fin m := @Fintype.equivFin (Quotient S) instFintype
    let qmk (x : Fin C.numV) : Fin m := σ (Quotient.mk S x)
    let F : SimpleGraphSpec m :=
      { adj := fun a b => decide (∃ e ∈ C.edges,
          (qmk e.1 = a ∧ qmk e.2 = b) ∨ (qmk e.1 = b ∧ qmk e.2 = a))
        symm := fun a b => by
          simp only [decide_eq_decide]
          constructor <;> rintro ⟨e, he, h⟩ <;> exact ⟨e, he, h.symm⟩
        irrefl := fun a => by
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro e he hor
          have hq : qmk e.1 = qmk e.2 := by
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact h1.trans h2.symm
            · exact h1.trans h2.symm
          exact hloop ⟨e, he, Quotient.exact (σ.injective hq)⟩ }
    have hcount : ∀ {n : Nat} (G : SimpleGraphSpec n),
        homTensor D G Fin.elim0 Fin.elim0 = (homCount F G : ℝ) := by
      intro n G
      rw [homTensor_eq_compiledEval G D Fin.elim0 Fin.elim0, homCount_eq_sum]
      simp only [CompiledDiagram.eval, IsEmpty.forall_iff, true_and, Nat.cast_sum]
      let agreeV := { φ : Fin C.numV → Fin n // ∀ eq ∈ C.eqs, φ eq.1 = φ eq.2 }
      let heqv : agreeV ≃ (Fin m → Fin n) :=
        { toFun φ a := Quotient.lift φ.1
            (fun x y hxy => by
              change EqClosure C.eqs x y at hxy
              induction hxy with
              | base hab => exact φ.2 _ hab
              | refl _ => rfl
              | symm _ ih => exact ih.symm
              | trans _ _ ih1 ih2 => exact ih1.trans ih2)
            (σ.symm a)
          invFun ψ := ⟨fun x => ψ (qmk x), fun eq heq =>
            congrArg (fun q => ψ (σ q)) (@Quotient.sound _ S _ _ (EqClosure.base heq))⟩
          left_inv φ := Subtype.ext (funext fun x => by simp [qmk, Quotient.lift_mk])
          right_inv ψ := funext fun a => by
            obtain ⟨q, rfl⟩ := σ.surjective a
            refine Quotient.inductionOn q fun x => ?_
            simp [qmk, Quotient.lift_mk] }
      have hsub : (∑ φ : Fin C.numV → Fin n,
          if (∀ eq ∈ C.eqs, φ eq.1 = φ eq.2) ∧
            (∀ e ∈ C.edges, G.adj (φ e.1) (φ e.2) = true) then (1 : ℝ) else 0) =
          ∑ φ : agreeV, if (∀ e ∈ C.edges, G.adj (φ.1 e.1) (φ.1 e.2) = true) then 1 else 0 := by
        rw [eq_comm]
        refine (sum_subtype_eq_sum_ite
          (fun φ : Fin C.numV → Fin n => ∀ eq ∈ C.eqs, φ eq.1 = φ eq.2)
          (fun φ => if ∀ e ∈ C.edges, G.adj (φ e.1) (φ e.2) = true then (1 : ℝ) else 0)).trans ?_
        refine Finset.sum_congr rfl fun φ _ => ?_
        by_cases hp : ∀ eq ∈ C.eqs, φ eq.1 = φ eq.2
        · rw [ite_eq_left_iff.mpr fun h => absurd hp h]
          exact if_congr ⟨fun hq => ⟨hp, hq⟩, fun h => h.2⟩ rfl rfl
        · rw [ite_eq_right_iff.mpr fun h => absurd h hp,
            ite_eq_right_iff.mpr fun h => absurd h.1 hp]
      rw [hsub]
      refine Fintype.sum_equiv heqv _ _ fun φ => ?_
      have hiff : (∀ e ∈ C.edges, G.adj (φ.1 e.1) (φ.1 e.2) = true) ↔
          isGraphHom F G (heqv φ) = true := by
        rw [isGraphHom_iff]
        have hlift : ∀ x, heqv φ (qmk x) = φ.1 x := fun x => by
          show Quotient.lift _ _ (σ.symm (σ (Quotient.mk S x))) = φ.1 x
          simp
        constructor
        · intro hed a b hab
          simp only [F, decide_eq_true_eq] at hab
          rcases hab with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rw [← h1, ← h2, hlift, hlift]; exact hed e he
          · rw [← h1, ← h2, hlift, hlift, G.symm]; exact hed e he
        · intro hom e he
          have hadj : F.adj (qmk e.1) (qmk e.2) = true := by
            simp only [F, decide_eq_true_eq]
            exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
          simpa [hlift] using hom (qmk e.1) (qmk e.2) hadj
      exact ite_iff_natCast hiff
    exact ⟨m, F, ⟨D, hcount⟩, hcount⟩

/-- Equality across all planar bilabelled diagrams `PlanarBilabelled 0 0` is equivalent to
equality of homomorphism counts across all simple planar-diagram-representable graphs `F`. -/
theorem planar_homTensor_eq_iff_simpleGraph_hom_eq {n : Nat} (G H : SimpleGraphSpec n) :
    (∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) ↔
    (∀ (m : Nat) (F : SimpleGraphSpec m), IsPlanarDiagramGraph F → homCount F G = homCount F H) := by
  constructor
  · intro hD m F ⟨D, hF⟩
    have h1 := hD D
    rw [hF G, hF H] at h1
    exact Nat.cast_injective h1
  · intro hF D
    rcases planarDiagram_zero_or_simpleGraph D with hzero | ⟨m, F, hP, hDF⟩
    · rw [hzero G, hzero H]
    · rw [hDF G, hDF H, hF m F hP]


end PNP.QuantumPermGroupPlanarIntertwinerCore
