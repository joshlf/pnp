/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PlanarBilabelledIntertwinerCore
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Quantum Permutation Group `S_n^+`, Planar Tannaka–Krein Intertwiners, & Quantum Isomorphism

This module completes the mechanization of **Laura Mančinska and David E. Roberson**,
*"Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs"*,
*FOCS* 2020 (`doi:10.1109/FOCS46700.2020.00067`, `arXiv:1910.06958v2`), importing Sections 1–3
from `PNP.PlanarBilabelledIntertwinerCore` and establishing the full converse via Choi spectral
positivity and the GNS Haar Hilbert space (`Section 4`):

1. **Planar Bending & Choi Kernel Positivity (`choiKernel_posSemidef`):**
   Proves via `(S ⊗ 1) C = C^2` and Hermitian eigenvalue nonnegativity that every unital,
   transpose-preserving, trace-preserving algebra map over `M_α(ℝ)` induces a positive
   semidefinite Choi matrix.
2. **Tannaka–Krein Isometry, Haar Functional, & GNS Converse (`planar_hom_eq_implies_quantumIso`):**
   Constructs the planar intertwiner isometry `planarVecMap` / `planarMatMap`, the Haar word
   functional `haarWord`, and its GNS completion `HaarGNS`, yielding a magic unitary intertwining
   `A_G` and `A_H`.
3. **Full Mančinska–Roberson Equivalence (`mancinska_roberson_quantum_iso_planar_hom_iff`):**
   `QuantumIso G H ↔ ∀ F, IsPlanarDiagramGraph F → homCount F G = homCount F H`.

## Prior Art & References

- Laura Mančinska and David E. Roberson (2020), *Quantum isomorphism is equivalent to equality
  of homomorphism counts from planar graphs*, *FOCS* 2020 (`doi:10.1109/FOCS46700.2020.00067`).
- Albert Atserias, Laura Mančinska, David E. Roberson, Robert Šámal, Simone Severini, and
  Antonios Varvitsiotis (2019), *Quantum and non-signalling graph isomorphisms*,
  *J. Combin. Theory Ser. B* 136:289–328 (`doi:10.1016/j.jctb.2018.11.002`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MagicSquare.lean`, `FiniteVariable/{CFI,WeisfeilerLeman}.lean`, `TwoProverGame/*`).
-/

namespace PNP.QuantumPermGroupPlanarIntertwinerCore

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore

/-! ## Section 4: Tannaka–Krein Choi Positivity, Haar State, & GNS Converse -/

/-- Index reversal on `Fin k`: `i ↦ k - 1 - i`. -/
def revIdx {k : Nat} (i : Fin k) : Fin k :=
  ⟨k - 1 - i.val, by omega⟩

/-- `revIdx` is an involution on `Fin k`. -/
@[simp] theorem revIdx_revIdx {k : Nat} (i : Fin k) : revIdx (revIdx i) = i := by
  ext; dsimp only [revIdx]; have hi := i.isLt; omega

/-- Reverse a `Fin k`-indexed tuple via `revIdx`. -/
def revTuple {α : Type*} {k : Nat} (u : Fin k → α) : Fin k → α :=
  fun i => u (revIdx i)

/-- `revTuple` is an involution. -/
@[simp] theorem revTuple_revTuple {α : Type*} {k : Nat} (u : Fin k → α) :
    revTuple (revTuple u) = u := by
  funext i; dsimp only [revTuple]; rw [revIdx_revIdx]

/-- Equivalence `Fin k ≃ Fin k` given by `revIdx`. -/
def revFinEquiv (k : Nat) : Fin k ≃ Fin k where
  toFun := revIdx
  invFun := revIdx
  left_inv := revIdx_revIdx
  right_inv := revIdx_revIdx

/-- Horizontal (left-to-right) planar reflection `reflectH D : PlanarBilabelled k l`. -/
def PlanarBilabelled.reflectH : {k l : Nat} → PlanarBilabelled k l → PlanarBilabelled k l
  | _, _, .empty00 => .empty00
  | _, _, .id1 => .id1
  | _, _, .edge11 => .edge11
  | _, _, .unit01 => .unit01
  | _, _, .counit10 => .counit10
  | _, _, .merge21 => .merge21
  | _, _, .split12 => .split12
  | _, _, .cup02 => .cup02
  | _, _, .cap20 => .cap20
  | _, _, .tensor D₁ D₂ =>
      .cast (Nat.add_comm _ _) (Nat.add_comm _ _) (.tensor D₂.reflectH D₁.reflectH)
  | _, _, .comp D₁ D₂ => .comp D₁.reflectH D₂.reflectH
  | _, _, .cast hk hl D₁ => .cast hk hl D₁.reflectH

private theorem revTuple_cast {α : Type*} {k₁ k₂ : Nat} (hk : k₁ = k₂) (u : Fin k₂ → α) :
    (fun i : Fin k₁ => revTuple u (Fin.cast hk i)) = revTuple (fun i : Fin k₁ => u (Fin.cast hk i)) := by
  subst hk; rfl

private theorem revTuple_takeLeft_comm {α : Type*} {k₁ k₂ : Nat} (u : Fin (k₁ + k₂) → α) :
    revTuple (@takeLeft α k₂ k₁ (fun i => u (Fin.cast (Nat.add_comm k₂ k₁) i))) =
      @takeRight α k₁ k₂ (revTuple u) := by
  funext i
  dsimp only [revTuple, takeLeft, takeRight, revIdx, Fin.cast]
  congr 1; ext; dsimp only; omega

private theorem revTuple_takeRight_comm {α : Type*} {k₁ k₂ : Nat} (u : Fin (k₁ + k₂) → α) :
    revTuple (@takeRight α k₂ k₁ (fun i => u (Fin.cast (Nat.add_comm k₂ k₁) i))) =
      @takeLeft α k₁ k₂ (revTuple u) := by
  funext i
  dsimp only [revTuple, takeLeft, takeRight, revIdx, Fin.cast]
  congr 1; ext; dsimp only; omega

/-- Horizontal reflection `reflectH` reverses input and output tuple coordinates of `homTensor`. -/
theorem homTensor_reflectH {n : Nat} (G : SimpleGraphSpec n) :
    ∀ {k l : Nat} (D : PlanarBilabelled k l) (u : Fin k → Fin n) (v : Fin l → Fin n),
      homTensor D.reflectH G u v = homTensor D G (revTuple u) (revTuple v)
  | _, _, .empty00, _, _ => rfl
  | _, _, .id1, u, v => by
      simp [PlanarBilabelled.reflectH, homTensor, revTuple]
  | _, _, .edge11, u, v => by
      simp [PlanarBilabelled.reflectH, homTensor, revTuple]
  | _, _, .unit01, _, _ => rfl
  | _, _, .counit10, _, _ => rfl
  | _, _, .merge21, u, v => by
      have h0 : revIdx (0 : Fin 2) = 1 := rfl
      have h1 : revIdx (1 : Fin 2) = 0 := rfl
      simp [PlanarBilabelled.reflectH, homTensor, revTuple, h0, h1, and_comm]
  | _, _, .split12, u, v => by
      have h0 : revIdx (0 : Fin 2) = 1 := rfl
      have h1 : revIdx (1 : Fin 2) = 0 := rfl
      simp [PlanarBilabelled.reflectH, homTensor, revTuple, h0, h1, and_comm]
  | _, _, .cup02, u, v => by
      have h0 : revIdx (0 : Fin 2) = 1 := rfl
      have h1 : revIdx (1 : Fin 2) = 0 := rfl
      simp [PlanarBilabelled.reflectH, homTensor, revTuple, h0, h1, eq_comm]
  | _, _, .cap20, u, v => by
      have h0 : revIdx (0 : Fin 2) = 1 := rfl
      have h1 : revIdx (1 : Fin 2) = 0 := rfl
      simp [PlanarBilabelled.reflectH, homTensor, revTuple, h0, h1, eq_comm]
  | _, _, .tensor (k₁ := k₁) (l₁ := l₁) (k₂ := k₂) (l₂ := l₂) D₁ D₂, u, v => by
      simp only [PlanarBilabelled.reflectH, homTensor, Matrix.of_apply]
      rw [homTensor_reflectH G D₂, homTensor_reflectH G D₁]
      rw [revTuple_takeLeft_comm u, revTuple_takeRight_comm u,
        revTuple_takeLeft_comm v, revTuple_takeRight_comm v, mul_comm]
  | _, _, .comp (m := m) D₁ D₂, u, v => by
      simp only [PlanarBilabelled.reflectH, homTensor, Matrix.mul_apply]
      let eqv : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
        Equiv.piCongrLeft' (fun _ => Fin n) (revFinEquiv m)
      refine Fintype.sum_equiv eqv _ _ fun w => ?_
      have heqw : eqv w = revTuple w := rfl
      rw [homTensor_reflectH G D₁, homTensor_reflectH G D₂, heqw]
  | _, _, .cast hk hl D₁, u, v => by
      subst hk; subst hl
      exact homTensor_reflectH G D₁ u v

/-- Concatenate two length-`K` tuples into `Fin (2 * K) → α`. -/
def joinTwoK {α : Type*} {K : Nat} (a b : Fin K → α) : Fin (2 * K) → α :=
  fun i => joinTuples a b (Fin.cast (two_mul K) i)

/-- Splitting equivalence `(Fin K → α) × (Fin K → α) ≃ (Fin (2 * K) → α)` via `joinTwoK`. -/
def equivTwoK (α : Type*) (K : Nat) : (Fin K → α) × (Fin K → α) ≃ (Fin (2 * K) → α) where
  toFun p := joinTwoK p.1 p.2
  invFun v :=
    (takeLeft (fun i => v (Fin.cast (two_mul K).symm i)),
      takeRight (fun i => v (Fin.cast (two_mul K).symm i)))
  left_inv p := Prod.ext
    (funext fun i => by simp [joinTwoK, takeLeft, joinTuples, i.isLt])
    (funext fun j => by
      have hn : ¬ (K + j.val < K) := by omega
      simp only [joinTwoK, takeRight, joinTuples, Fin.cast, hn, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega)))
  right_inv v := funext fun i => by
    dsimp only [joinTwoK, joinTuples, takeLeft, takeRight, Fin.cast]
    split_ifs with h
    · rfl
    · exact congrArg v (Fin.ext (by dsimp only; omega))

/-- Exact indicator formula for `homTensor (nestedCups k) G`. -/
theorem homTensor_nestedCups {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (k : Nat) (u : Fin 0 → Fin n) (v : Fin (2 * k) → Fin n),
      homTensor (PlanarBilabelled.nestedCups k) G u v =
        if ∀ i : Fin k, v ⟨i.val, by omega⟩ = v ⟨2 * k - 1 - i.val, by omega⟩ then
          (1 : ℝ)
        else 0
  | 0, _, _ => by
      simp only [PlanarBilabelled.nestedCups, homTensor, Matrix.of_apply, IsEmpty.forall_iff, ↓reduceIte]
  | k + 1, _, v => by
      simp only [PlanarBilabelled.nestedCups, homTensor, Matrix.mul_apply, Matrix.of_apply]
      let vtail : Fin (2 * k) → Fin n := fun j => v ⟨1 + j.val, by omega⟩
      let vlast : Fin n := v ⟨2 * k + 1, by omega⟩
      have ih := homTensor_nestedCups G k Fin.elim0 vtail
      have hsub : ∀ (w : Fin 2 → Fin n),
          homTensor (.tensor (.tensor .id1 (PlanarBilabelled.nestedCups k)) .id1) G
            (fun i => w (Fin.cast rfl i))
            (fun j => v (Fin.cast (by omega) j)) =
          (if w 0 = v 0 then (1 : ℝ) else 0) *
            (homTensor (PlanarBilabelled.nestedCups k) G Fin.elim0 vtail *
              (if w 1 = vlast then (1 : ℝ) else 0)) := by
        intro w
        dsimp only [homTensor, Matrix.of_apply, Fin.cast]
        have hL : (if takeLeft (k₁ := 1) (k₂ := 0) (takeLeft (k₁ := 1 + 0) (k₂ := 1) w) 0 =
              takeLeft (k₁ := 1) (k₂ := 2 * k)
                (takeLeft (k₁ := 1 + 2 * k) (k₂ := 1) fun j => v ⟨j.val, by omega⟩) 0 then
              (1 : ℝ) else 0) = if w 0 = v 0 then (1 : ℝ) else 0 := rfl
        have hM : homTensor (PlanarBilabelled.nestedCups k) G
            (takeRight (k₁ := 1) (k₂ := 0) (takeLeft (k₁ := 1 + 0) (k₂ := 1) w))
            (takeRight (k₁ := 1) (k₂ := 2 * k)
              (takeLeft (k₁ := 1 + 2 * k) (k₂ := 1) fun j => v ⟨j.val, by omega⟩)) =
            homTensor (PlanarBilabelled.nestedCups k) G Fin.elim0 vtail :=
          congrArg₂ (homTensor (PlanarBilabelled.nestedCups k) G)
            (funext fun x => Fin.elim0 x) rfl
        have hR : (if takeRight (k₁ := 1 + 0) (k₂ := 1) w 0 =
              takeRight (k₁ := 1 + 2 * k) (k₂ := 1) (fun j => v ⟨j.val, by omega⟩) 0 then
              (1 : ℝ) else 0) =
            if w 1 = vlast then (1 : ℝ) else 0 :=
          if_congr (Eq.congr rfl (congrArg v (Fin.ext (by dsimp only [takeRight]; omega)))) rfl rfl
        rw [hL, hM, hR, mul_assoc]
      refine (Fintype.sum_equiv (equivFin2 (α := Fin n)) _
        (fun p : Fin n × Fin n =>
          ((if p.1 = p.2 then (1 : ℝ) else 0) *
            ((if p.1 = v 0 then (1 : ℝ) else 0) * (if p.2 = vlast then (1 : ℝ) else 0))) *
            homTensor (PlanarBilabelled.nestedCups k) G Fin.elim0 vtail)
        fun w => by
          change (if w 0 = w 1 then (1 : ℝ) else 0) *
              homTensor (.tensor (.tensor .id1 (PlanarBilabelled.nestedCups k)) .id1) G
                (fun i => w (Fin.cast rfl i)) (fun j => v (Fin.cast (by omega) j)) = _
          rw [hsub w]
          dsimp only [equivFin2, Equiv.coe_fn_mk]
          have hc : homTensor (PlanarBilabelled.nestedCups k) G Fin.elim0 vtail *
              (if w 1 = vlast then (1 : ℝ) else 0) =
              (if w 1 = vlast then (1 : ℝ) else 0) *
              homTensor (PlanarBilabelled.nestedCups k) G Fin.elim0 vtail :=
            mul_comm _ _
          rw [hc, ← mul_assoc, ← mul_assoc]
          simp only [mul_assoc]
          rfl).trans ?_
      rw [← Finset.sum_mul, Fintype.sum_prod_type]
      have hscalar : (∑ x : Fin n, ∑ y : Fin n,
          (if x = y then (1 : ℝ) else 0) *
            ((if x = v 0 then (1 : ℝ) else 0) * (if y = vlast then (1 : ℝ) else 0))) =
          if v 0 = vlast then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single (v 0)]
        · rw [Finset.sum_eq_single (v 0)]
          · by_cases he : v 0 = vlast <;> simp [he]
          · intro y _ hne; simp [Ne.symm hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro x _ hne
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      rw [hscalar, ih]
      by_cases he : v 0 = vlast <;>
        by_cases hall : ∀ i : Fin k, vtail ⟨i.val, by omega⟩ = vtail ⟨2 * k - 1 - i.val, by omega⟩
      · have he' : v 0 = v ⟨2 * (k + 1) - 1, by omega⟩ :=
          he.trans (congrArg v (Fin.ext (by dsimp only; omega)))
        have hbig : ∀ i : Fin (k + 1),
            v ⟨i.val, by omega⟩ = v ⟨2 * (k + 1) - 1 - i.val, by omega⟩ := by
          intro i
          rcases Nat.eq_zero_or_pos i.val with h0 | hpos
          · simpa [h0] using he'
          · have hi := hall ⟨i.val - 1, by omega⟩
            dsimp only [vtail] at hi
            convert hi using 2 <;> exact Fin.ext (by dsimp only; omega)
        simp [he, hall, hbig]
      · have hn : ¬ ∀ i : Fin (k + 1),
            v ⟨i.val, by omega⟩ = v ⟨2 * (k + 1) - 1 - i.val, by omega⟩ := by
          intro hbig; apply hall; intro i
          have h := hbig ⟨i.val + 1, by omega⟩
          convert h using 2 <;> exact Fin.ext (by dsimp only; omega)
        simp [he, hall, hn]
      · have hn : ¬ ∀ i : Fin (k + 1),
            v ⟨i.val, by omega⟩ = v ⟨2 * (k + 1) - 1 - i.val, by omega⟩ := fun hbig => by
          have hb0 := hbig 0
          have hidx1 : (⟨(0 : Fin (k + 1)).val, by omega⟩ : Fin (2 * (k + 1))) = 0 :=
            Fin.ext (by simp)
          have hidx2 : (⟨2 * (k + 1) - 1 - (0 : Fin (k + 1)).val, by omega⟩ :
              Fin (2 * (k + 1))) = ⟨2 * k + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hidx1, hidx2] at hb0
          exact he hb0
        simp [he, hall, hn]
      · have hn : ¬ ∀ i : Fin (k + 1),
            v ⟨i.val, by omega⟩ = v ⟨2 * (k + 1) - 1 - i.val, by omega⟩ := fun hbig => by
          have hb0 := hbig 0
          have hidx1 : (⟨(0 : Fin (k + 1)).val, by omega⟩ : Fin (2 * (k + 1))) = 0 :=
            Fin.ext (by simp)
          have hidx2 : (⟨2 * (k + 1) - 1 - (0 : Fin (k + 1)).val, by omega⟩ :
              Fin (2 * (k + 1))) = ⟨2 * k + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hidx1, hidx2] at hb0
          exact he hb0
        simp [he, hall, hn]

/-- Exact formula for `homTensor (nestedCups k) G Fin.elim0 (joinTwoK a b)`: equals `1` iff `b = revTuple a`. -/
theorem homTensor_nestedCups_joinTwoK {n K : Nat} (G : SimpleGraphSpec n) (a b : Fin K → Fin n) :
    homTensor (PlanarBilabelled.nestedCups K) G Fin.elim0 (joinTwoK a b) =
      if b = revTuple a then (1 : ℝ) else 0 := by
  rw [homTensor_nestedCups]
  refine if_congr ⟨fun h => ?_, fun h i => ?_⟩ rfl rfl
  · funext j
    have hj := j.isLt
    have hi := (h (revIdx j)).symm
    dsimp only [joinTwoK, joinTuples, revTuple, revIdx, Fin.cast] at hi ⊢
    have hlt : K - 1 - j.val < K := by omega
    have hn : ¬ (2 * K - 1 - (K - 1 - j.val) < K) := by omega
    simp only [hlt, hn, ↓reduceDIte] at hi
    exact (congrArg b (Fin.ext (by dsimp only; omega))).trans hi
  · have hi := i.isLt
    dsimp only [joinTwoK, joinTuples, Fin.cast]
    have hlt : i.val < K := hi
    have hn : ¬ (2 * K - 1 - i.val < K) := by omega
    simp only [hlt, hn, ↓reduceDIte]
    rw [h]
    dsimp only [revTuple, revIdx]
    exact congrArg a (Fin.ext (by dsimp only; omega))

private theorem takeLeft_joinTwoK {α : Type*} {K : Nat} (a b : Fin K → α) (h : K + K = 2 * K) :
    takeLeft (k₁ := K) (k₂ := K) (fun i => joinTwoK a b (Fin.cast h i)) = a := by
  funext i; simp [takeLeft, joinTwoK, joinTuples, i.isLt]

private theorem takeRight_joinTwoK {α : Type*} {K : Nat} (a b : Fin K → α) (h : K + K = 2 * K) :
    takeRight (k₁ := K) (k₂ := K) (fun i => joinTwoK a b (Fin.cast h i)) = b := by
  funext j
  have hn : ¬ (K + j.val < K) := by omega
  simp only [takeRight, joinTwoK, joinTuples, Fin.cast, hn, ↓reduceDIte]
  exact congrArg b (Fin.ext (by dsimp only; omega))

/-- Bending left inputs of `D : PlanarBilabelled K K` evaluates `homTensor (bendLeft D) G` at
`joinTwoK (revTuple a) b` to `homTensor D G a b`. -/
theorem homTensor_bendLeft {n K : Nat} (G : SimpleGraphSpec n) (D : PlanarBilabelled K K)
    (a b : Fin K → Fin n) :
    homTensor (PlanarBilabelled.bendLeft D) G Fin.elim0 (joinTwoK (revTuple a) b) =
      homTensor D G a b := by
  dsimp only [PlanarBilabelled.bendLeft, homTensor, Matrix.mul_apply, Matrix.of_apply]
  refine (Fintype.sum_equiv (equivTwoK (Fin n) K).symm _
    (fun p : (Fin K → Fin n) × (Fin K → Fin n) =>
      (if p.2 = revTuple p.1 then (1 : ℝ) else 0) *
        ((if p.1 = revTuple a then (1 : ℝ) else 0) * homTensor D G p.2 b))
    (fun w => ?_)).trans ?_
  · dsimp only [equivTwoK, Equiv.coe_fn_symm_mk]
    let w' : Fin (K + K) → Fin n := fun i => w (Fin.cast (two_mul K).symm i)
    have hjoin : joinTwoK (takeLeft w') (takeRight w') = w :=
      (equivTwoK (Fin n) K).right_inv w
    have hcups := homTensor_nestedCups_joinTwoK G (takeLeft w') (takeRight w')
    rw [hjoin] at hcups
    have hidK : homTensor (PlanarBilabelled.idK K) G
        (takeLeft (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (by omega) i)))
        (takeLeft (k₁ := K) (k₂ := K) (fun i => joinTwoK (revTuple a) b (Fin.cast (by omega) i))) =
        if takeLeft w' = revTuple a then (1 : ℝ) else 0 := by
      have hL1 : takeLeft (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (by omega) i)) = takeLeft w' := rfl
      have hL2 : takeLeft (k₁ := K) (k₂ := K)
          (fun i => joinTwoK (revTuple a) b (Fin.cast (by omega) i)) = revTuple a :=
        takeLeft_joinTwoK (revTuple a) b (by omega)
      rw [hL1, hL2, homTensor_idK, Matrix.one_apply]
    have hD : homTensor D G
        (takeRight (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (by omega) i)))
        (takeRight (k₁ := K) (k₂ := K) (fun i => joinTwoK (revTuple a) b (Fin.cast (by omega) i))) =
        homTensor D G (takeRight w') b := by
      have hR1 : takeRight (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (by omega) i)) =
          takeRight w' :=
        funext fun i => congrArg w (Fin.ext rfl)
      have hR2 : takeRight (k₁ := K) (k₂ := K)
          (fun i => joinTwoK (revTuple a) b (Fin.cast (by omega) i)) = b :=
        takeRight_joinTwoK (revTuple a) b (by omega)
      rw [hR1, hR2]
    change homTensor (PlanarBilabelled.nestedCups K) G Fin.elim0 w *
        (homTensor (PlanarBilabelled.idK K) G
            (takeLeft (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (by omega) i)))
            (takeLeft (k₁ := K) (k₂ := K) (fun i => joinTwoK (revTuple a) b (Fin.cast (by omega) i))) *
          homTensor D G
            (takeRight (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (by omega) i)))
            (takeRight (k₁ := K) (k₂ := K) (fun i => joinTwoK (revTuple a) b (Fin.cast (by omega) i)))) = _
    rw [hcups, hidK, hD]
    rfl
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (revTuple a)]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro p₂ _ hne
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · intro p₁ _ hne
      refine Finset.sum_eq_zero fun p₂ _ => ?_
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha

/-- Unbending the left `K` outputs of `B : PlanarBilabelled 0 (2 * K)` back to inputs satisfies
`homTensor (unbendLeft B) G a b = homTensor B G Fin.elim0 (joinTwoK (revTuple a) b)`. -/
theorem homTensor_unbendLeft {n K : Nat} (G : SimpleGraphSpec n) (B : PlanarBilabelled 0 (2 * K))
    (a b : Fin K → Fin n) :
    homTensor (PlanarBilabelled.unbendLeft B) G a b =
      homTensor B G Fin.elim0 (joinTwoK (revTuple a) b) := by
  dsimp only [PlanarBilabelled.unbendLeft, homTensor, Matrix.mul_apply, Matrix.of_apply]
  let split3 : (Fin (K + 2 * K) → Fin n) ≃
      (Fin K → Fin n) × ((Fin K → Fin n) × (Fin K → Fin n)) :=
    { toFun w :=
        (takeLeft w,
          ((equivTwoK (Fin n) K).symm (takeRight w)))
      invFun t := joinTuples t.1 (joinTwoK t.2.1 t.2.2)
      left_inv w := by
        dsimp only
        exact (congrArg (joinTuples (takeLeft w))
          ((equivTwoK (Fin n) K).apply_symm_apply (takeRight w))).trans
            (joinTuples_takeLeft_takeRight w)
      right_inv t := Prod.ext (takeLeft_joinTuples _ _) (by
        dsimp only
        rw [takeRight_joinTuples]
        exact (equivTwoK (Fin n) K).left_inv t.2) }
  refine (Fintype.sum_equiv split3 _
    (fun t : (Fin K → Fin n) × ((Fin K → Fin n) × (Fin K → Fin n)) =>
      ((if a = t.1 then (1 : ℝ) else 0) *
        homTensor B G Fin.elim0 (joinTwoK t.2.1 t.2.2)) *
        ((if t.2.1 = revTuple t.1 then (1 : ℝ) else 0) *
          (if t.2.2 = b then (1 : ℝ) else 0)))
    (fun w => ?_)).trans ?_
  · dsimp only [split3, Equiv.coe_fn_mk]
    let p := (equivTwoK (Fin n) K).symm (takeRight w)
    have htr : joinTwoK p.1 p.2 = takeRight w := (equivTwoK (Fin n) K).apply_symm_apply _
    have hid1 : homTensor (PlanarBilabelled.idK K) G
        (takeLeft (k₁ := K) (k₂ := 0) (fun i => a (Fin.cast (Nat.add_zero K) i)))
        (takeLeft (k₁ := K) (k₂ := 2 * K) (fun i => w (Fin.cast rfl i))) =
        if a = takeLeft w then (1 : ℝ) else 0 := by
      rw [homTensor_idK, Matrix.one_apply]
      exact if_congr ⟨fun h => funext fun i => by simpa [takeLeft] using congrFun h i,
        fun h => funext fun i => by simpa [takeLeft] using congrFun h i⟩ rfl rfl
    have hbotR : takeRight (k₁ := 2 * K) (k₂ := K)
        (fun i => w (Fin.cast (Nat.add_comm (2 * K) K) i)) = p.2 := by
      funext j
      dsimp only [p, equivTwoK, Equiv.coe_fn_symm_mk, takeRight, Fin.cast]
      exact congrArg w (Fin.ext (by dsimp only; omega))
    have htrB : takeRight (k₁ := 0) (k₂ := K) (fun j => b (Fin.cast (Nat.zero_add K) j)) = b :=
      funext fun j => congrArg b (Fin.ext (by dsimp only [takeRight, Fin.cast]; omega))
    have hid2 : homTensor (PlanarBilabelled.idK K) G
        (takeRight (k₁ := 2 * K) (k₂ := K)
          (fun i => w (Fin.cast (Nat.add_comm (2 * K) K) i)))
        (takeRight (k₁ := 0) (k₂ := K) (fun j => b (Fin.cast (Nat.zero_add K) j))) =
        if p.2 = b then (1 : ℝ) else 0 := by
      rw [homTensor_idK, Matrix.one_apply, hbotR, htrB]
    have hcaps : homTensor (PlanarBilabelled.nestedCaps K) G
        (takeLeft (k₁ := 2 * K) (k₂ := K)
          (fun i => w (Fin.cast (Nat.add_comm (2 * K) K) i)))
        (takeLeft (k₁ := 0) (k₂ := K) (fun j => b (Fin.cast (Nat.zero_add K) j))) =
        if p.1 = revTuple (takeLeft w) then (1 : ℝ) else 0 := by
      dsimp only [PlanarBilabelled.nestedCaps]
      rw [homTensor_reflectV, Matrix.transpose_apply]
      have harg : (takeLeft (k₁ := 2 * K) (k₂ := K)
          (fun i => w (Fin.cast (Nat.add_comm (2 * K) K) i))) =
          joinTwoK (takeLeft w) p.1 := by
        funext i
        dsimp only [joinTwoK, joinTuples, takeLeft, p, equivTwoK, Equiv.coe_fn_symm_mk,
          takeRight, Fin.cast]
        split_ifs with hi
        · rfl
        · exact congrArg w (Fin.ext (by simp; omega))
      have helim : (takeLeft (k₁ := 0) (k₂ := K)
          (fun j => b (Fin.cast (Nat.zero_add K) j))) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [harg, helim]
      exact homTensor_nestedCups_joinTwoK G (takeLeft w) p.1
    have hB : homTensor B G
        (takeRight (k₁ := K) (k₂ := 0) (fun i => a (Fin.cast (Nat.add_zero K) i)))
        (takeRight (k₁ := K) (k₂ := 2 * K) (fun i => w (Fin.cast rfl i))) =
        homTensor B G Fin.elim0 (joinTwoK p.1 p.2) := by
      rw [htr]
      congr 1; exact funext fun i => Fin.elim0 i
    rw [hid1, hB, hcaps, hid2]
  · simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (revTuple a)]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hne; simp [hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · intro x _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · intro x _ hne
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp [Ne.symm hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha

/-- Embed an `α × α` real matrix into `EuclideanSpace ℝ (α × α)` with Frobenius inner product. -/
noncomputable def vecMatEquiv (α : Type*) [Fintype α] :
    Matrix α α ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (α × α) where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Frobenius inner product of `vecMatEquiv α A` and `vecMatEquiv α B` equals `(Aᵀ * B).trace`. -/
theorem inner_vecMatEquiv {α : Type*} [Fintype α] (A B : Matrix α α ℝ) :
    ⟪vecMatEquiv α A, vecMatEquiv α B⟫_ℝ = (Aᵀ * B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    vecMatEquiv, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Left Kronecker lifting `M ⊗ 1` on `Matrix (α × α) (α × α) ℝ`. -/
def kronLeft {α : Type*} [DecidableEq α] (M : Matrix α α ℝ) : Matrix (α × α) (α × α) ℝ :=
  Matrix.of fun p q => if p.2 = q.2 then M p.1 q.1 else 0

/-- Right Kronecker lifting `1 ⊗ N` on `Matrix (α × α) (α × α) ℝ`. -/
def kronRight {α : Type*} [DecidableEq α] (N : Matrix α α ℝ) : Matrix (α × α) (α × α) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then N p.2 q.2 else 0

/-- Left Kronecker lifting preserves matrix multiplication: `(M₁ ⊗ 1) * (M₂ ⊗ 1) = (M₁ * M₂) ⊗ 1`. -/
@[simp] theorem kronLeft_mul_kronLeft {α : Type*} [Fintype α] [DecidableEq α]
    (M₁ M₂ : Matrix α α ℝ) :
    kronLeft M₁ * kronLeft M₂ = kronLeft (M₁ * M₂) := by
  ext p q
  simp only [Matrix.mul_apply, kronLeft, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  by_cases h2 : p.2 = q.2
  · rw [Finset.sum_eq_single p.2]
    · simp [h2]
    · intro r _ hne; simp [hne.symm]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · simp only [h2, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hpr : p.2 = r
    · subst hpr; simp [h2]
    · simp [hpr]

/-- Mixed Kronecker product formula `(M ⊗ 1) * (1 ⊗ N) = M ⊗ N`. -/
@[simp] theorem kronLeft_mul_kronRight {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (N : Matrix α α ℝ) :
    kronLeft M * kronRight N = Matrix.of fun p q => M p.1 q.1 * N p.2 q.2 := by
  ext p q
  simp only [Matrix.mul_apply, kronLeft, kronRight, Matrix.of_apply]
  rw [Finset.sum_eq_single (q.1, p.2)]
  · simp
  · intro r _ hne
    by_cases h1 : p.2 = r.2 <;> by_cases h2 : r.1 = q.1
    · exact absurd (Prod.ext h2 h1.symm : r = (q.1, p.2)) hne
    · simp [h2]
    · simp [h1]
    · simp [h1]
  · intro ha; exact absurd (Finset.mem_univ _) ha

/- Embedded Frobenius Euclidean subspace associated to `U : Submodule ℝ (Matrix α α ℝ)`. -/
private noncomputable abbrev matSubEuclid {α : Type*} [Fintype α]
    (U : Submodule ℝ (Matrix α α ℝ)) : Submodule ℝ (EuclideanSpace ℝ (α × α)) :=
  U.map (vecMatEquiv α).toLinearMap

/- Orthonormal basis element of `U : Submodule ℝ (Matrix α α ℝ)` lifted back to `U`. -/
private noncomputable def basisMat {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℝ (Matrix α α ℝ))
    (s : Fin (Module.finrank ℝ (matSubEuclid U))) : U :=
  let b := stdOrthonormalBasis ℝ (matSubEuclid U)
  ⟨(vecMatEquiv α).symm (b s).1, by
    obtain ⟨A, hAU, hAeq⟩ := Submodule.mem_map.mp (b s).2
    have heq : (vecMatEquiv α).symm (b s).1 = A := by
      rw [← hAeq]; exact (vecMatEquiv α).symm_apply_apply A
    rwa [heq]⟩

private theorem vecMat_basisMat {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℝ (Matrix α α ℝ))
    (s : Fin (Module.finrank ℝ (matSubEuclid U))) :
    vecMatEquiv α (basisMat U s).1 = (stdOrthonormalBasis ℝ (matSubEuclid U) s).1 :=
  (vecMatEquiv α).apply_symm_apply _

private theorem basisMat_repr {α : Type*} [Fintype α] [DecidableEq α]
    (U : Submodule ℝ (Matrix α α ℝ)) (X : U) :
    (∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
      (((basisMat U s).1)ᵀ * X.1).trace • basisMat U s) = X := by
  let b := stdOrthonormalBasis ℝ (matSubEuclid U)
  let xU' : matSubEuclid U := ⟨vecMatEquiv α X.1, Submodule.mem_map.mpr ⟨X.1, X.2, rfl⟩⟩
  have hr := b.sum_repr' xU'
  have hcoeff : ∀ s, ⟪b s, xU'⟫_ℝ = (((basisMat U s).1)ᵀ * X.1).trace := fun s => by
    change ⟪(b s).1, xU'.1⟫_ℝ = _
    rw [← vecMat_basisMat U s]
    exact inner_vecMatEquiv (basisMat U s).1 X.1
  apply Subtype.ext
  have hv := congrArg (fun u : matSubEuclid U => (vecMatEquiv α).symm u.1) hr
  have hL : (vecMatEquiv α).symm
      (∑ s : Fin (Module.finrank ℝ (matSubEuclid U)), ⟪b s, xU'⟫_ℝ • b s).1 =
      ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
        (((basisMat U s).1)ᵀ * X.1).trace • (basisMat U s).1 := by
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Submodule.coe_smul, map_smul, hcoeff s, ← vecMat_basisMat U s,
      (vecMatEquiv α).symm_apply_apply]
  have hR : (∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
      (((basisMat U s).1)ᵀ * X.1).trace • basisMat U s).1 =
      ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
        (((basisMat U s).1)ᵀ * X.1).trace • (basisMat U s).1 := by
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  exact hR.trans (hL.symm.trans hv)

/-- Choi kernel matrix `∑ s, B_s ⊗ Ψ(B_s)` over an orthonormal basis `B_s` of `U`. -/
noncomputable def choiKernel {α : Type*} [Fintype α] [DecidableEq α]
    {U V : Submodule ℝ (Matrix α α ℝ)} (Ψ : U →ₗ[ℝ] V) :
    Matrix (α × α) (α × α) ℝ :=
  Matrix.of fun p q =>
    ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
      (basisMat U s).1 p.1 q.1 * (Ψ (basisMat U s)).1 p.2 q.2

/-- Reproducing identity: contracting the first factor of `choiKernel Ψ` with any `X ∈ U` yields
`Ψ X`. -/
theorem choiKernel_reproduce {α : Type*} [Fintype α] [DecidableEq α]
    {U V : Submodule ℝ (Matrix α α ℝ)} (Ψ : U →ₗ[ℝ] V) (X : U) (j₁ j₂ : α) :
    (∑ i₁ : α, ∑ i₂ : α, X.1 i₁ i₂ * choiKernel Ψ (i₁, j₁) (i₂, j₂)) = (Ψ X).1 j₁ j₂ := by
  dsimp only [choiKernel, Matrix.of_apply]
  let b := stdOrthonormalBasis ℝ (matSubEuclid U)
  have hpull : (∑ i₁ : α, ∑ i₂ : α, X.1 i₁ i₂ *
      ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
        (basisMat U s).1 i₁ i₂ * (Ψ (basisMat U s)).1 j₁ j₂) =
      ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
        (((basisMat U s).1)ᵀ * X.1).trace * (Ψ (basisMat U s)).1 j₁ j₂ := by
    simp_rw [Finset.mul_sum]
    have hswap1 : (∑ i₁ : α, ∑ i₂ : α, ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
          X.1 i₁ i₂ * ((basisMat U s).1 i₁ i₂ * (Ψ (basisMat U s)).1 j₁ j₂)) =
        ∑ i₁ : α, ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)), ∑ i₂ : α,
          X.1 i₁ i₂ * ((basisMat U s).1 i₁ i₂ * (Ψ (basisMat U s)).1 j₁ j₂) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have htr : (((basisMat U s).1)ᵀ * X.1).trace =
        ∑ i₁ : α, ∑ i₂ : α, X.1 i₁ i₂ * (basisMat U s).1 i₁ i₂ := by
      rw [← inner_vecMatEquiv, PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rfl
    rw [htr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ => by ring
  rw [hpull]
  calc (∑ s, (((basisMat U s).1)ᵀ * X.1).trace * (Ψ (basisMat U s)).1 j₁ j₂)
      = (Ψ (∑ s, (((basisMat U s).1)ᵀ * X.1).trace • basisMat U s)).1 j₁ j₂ := by
          rw [map_sum]
          simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ = (Ψ X).1 j₁ j₂ := by rw [basisMat_repr U X]

/-- Every `(j₁, j₂)`-slice `(i₁, i₂) ↦ choiKernel Ψ (i₁, j₁) (i₂, j₂)` lies in the domain
subspace `U`. -/
theorem choiKernel_slice_mem {α : Type*} [Fintype α] [DecidableEq α]
    {U V : Submodule ℝ (Matrix α α ℝ)} (Ψ : U →ₗ[ℝ] V) (j₁ j₂ : α) :
    (Matrix.of fun i₁ i₂ => choiKernel Ψ (i₁, j₁) (i₂, j₂)) ∈ U := by
  have heq : (Matrix.of fun i₁ i₂ => choiKernel Ψ (i₁, j₁) (i₂, j₂)) =
      ∑ s : Fin (Module.finrank ℝ (matSubEuclid U)),
        (Ψ (basisMat U s)).1 j₁ j₂ • (basisMat U s).1 := by
    ext i₁ i₂
    simp only [choiKernel, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem U fun s _ => Submodule.smul_mem U _ (basisMat U s).2

/-- **Choi Kernel Positivity (`choiKernel_posSemidef`):** every unital transpose-preserving
trace-preserving algebra map `Ψ : U →ₗ[ℝ] V` over `M_α(ℝ)` yields a positive semidefinite
Choi kernel `choiKernel Ψ`. -/
theorem choiKernel_posSemidef {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {U V : Submodule ℝ (Matrix α α ℝ)}
    (h1U : (1 : Matrix α α ℝ) ∈ U)
    (hmulU : ∀ A ∈ U, ∀ B ∈ U, A * B ∈ U)
    (htU : ∀ A ∈ U, Aᵀ ∈ U)
    (Ψ : U →ₗ[ℝ] V)
    (hmulΨ : ∀ a b : U, (Ψ ⟨a.1 * b.1, hmulU a.1 a.2 b.1 b.2⟩).1 = (Ψ a).1 * (Ψ b).1)
    (htΨ : ∀ a : U, (Ψ ⟨a.1ᵀ, htU a.1 a.2⟩).1 = ((Ψ a).1)ᵀ)
    (_htrΨ : ∀ a : U, (Ψ a).1.trace = a.1.trace) :
    (choiKernel Ψ).PosSemidef := by
  classical
  let U' := matSubEuclid U
  let b := stdOrthonormalBasis ℝ U'
  let d := Module.finrank ℝ U'
  let toU := basisMat U
  have hB_vec := vecMat_basisMat U
  have hreprU := basisMat_repr U
  have hΨ_repr : ∀ X : U,
      (∑ s : Fin d, (((toU s).1)ᵀ * X.1).trace • (Ψ (toU s)).1) = (Ψ X).1 := by
    intro X
    have h1 := congrArg (fun Y : U => (Ψ Y).1) (hreprU X)
    rw [map_sum] at h1
    simpa only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.map_smul] using h1
  have hchoi_eq : choiKernel Ψ =
      ∑ s : Fin d, kronLeft (toU s).1 * kronRight (Ψ (toU s)).1 := by
    ext p q
    simp only [choiKernel, Matrix.of_apply, Matrix.sum_apply, kronLeft_mul_kronRight]
    rfl
  -- Step 1: Hermiticity / Symmetry `choiKernel Ψ ᵀ = choiKernel Ψ`.
  have hHerm : (choiKernel Ψ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext p q
    change choiKernel Ψ q p = choiKernel Ψ p q
    simp only [choiKernel, Matrix.of_apply]
    let uT (s : Fin d) : U' :=
      ⟨vecMatEquiv α ((toU s).1ᵀ), Submodule.mem_map.mpr ⟨_, htU _ (toU s).2, rfl⟩⟩
    have hT_exp : ∀ s : Fin d, (toU s).1 q.1 p.1 =
        ∑ t : Fin d, ⟪b t, uT s⟫_ℝ * (toU t).1 p.1 q.1 := fun s => by
      have he := congrArg (fun Y : U => Y.1 p.1 q.1) (hreprU ⟨(toU s).1ᵀ, htU _ (toU s).2⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul] at he
      calc (toU s).1 q.1 p.1 = ((toU s).1ᵀ) p.1 q.1 := rfl
        _ = ∑ t, (((toU t).1)ᵀ * (toU s).1ᵀ).trace * (toU t).1 p.1 q.1 := he.symm
        _ = _ := Finset.sum_congr rfl fun t _ => by
            congr 1; exact (inner_vecMatEquiv (toU t).1 ((toU s).1ᵀ)).symm.trans (by
              rw [hB_vec t]; rfl)
    have hΨT_exp : ∀ s : Fin d, (Ψ (toU s)).1 q.2 p.2 =
        ∑ u : Fin d, ⟪b u, uT s⟫_ℝ * (Ψ (toU u)).1 p.2 q.2 := fun s => by
      have he := congrArg (fun M : Matrix α α ℝ => M p.2 q.2)
        (hΨ_repr ⟨(toU s).1ᵀ, htU _ (toU s).2⟩)
      rw [htΨ (toU s)] at he
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
      calc (Ψ (toU s)).1 q.2 p.2 = ((Ψ (toU s)).1ᵀ) p.2 q.2 := rfl
        _ = ∑ u, (((toU u).1)ᵀ * (toU s).1ᵀ).trace * (Ψ (toU u)).1 p.2 q.2 := he.symm
        _ = _ := Finset.sum_congr rfl fun u _ => by
            congr 1; exact (inner_vecMatEquiv (toU u).1 ((toU s).1ᵀ)).symm.trans (by
              rw [hB_vec u]; rfl)
    have hswap_inner : ∀ x s : Fin d, ⟪b x, uT s⟫_ℝ = ⟪uT x, b s⟫_ℝ := fun x s => by
      change ⟪(b x).1, vecMatEquiv α ((toU s).1ᵀ)⟫_ℝ = ⟪vecMatEquiv α ((toU x).1ᵀ), (b s).1⟫_ℝ
      rw [← hB_vec x, ← hB_vec s, inner_vecMatEquiv, inner_vecMatEquiv, Matrix.transpose_transpose,
        ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
    have hT_parseval : ∀ t u : Fin d,
        (∑ s : Fin d, ⟪b t, uT s⟫_ℝ * ⟪b u, uT s⟫_ℝ) = if t = u then (1 : ℝ) else 0 := fun t u => by
      have hp := b.sum_inner_mul_inner (uT t) (uT u)
      have hterm : ∀ s : Fin d, ⟪b t, uT s⟫_ℝ * ⟪b u, uT s⟫_ℝ = ⟪uT t, b s⟫_ℝ * ⟪b s, uT u⟫_ℝ :=
        fun s => by rw [hswap_inner t s]; conv_lhs => rhs; rw [hswap_inner u s, real_inner_comm]
      simp_rw [hterm]
      rw [hp]
      change ⟪vecMatEquiv α ((toU t).1ᵀ), vecMatEquiv α ((toU u).1ᵀ)⟫_ℝ = _
      rw [inner_vecMatEquiv, Matrix.transpose_transpose]
      have h2 := b.inner_eq_ite u t
      change ⟪(b u).1, (b t).1⟫_ℝ = if u = t then 1 else 0 at h2
      rw [← hB_vec u, ← hB_vec t, inner_vecMatEquiv] at h2
      rw [Matrix.trace_mul_comm]
      simpa [eq_comm] using h2
    calc (∑ s, (toU s).1 q.1 p.1 * (Ψ (toU s)).1 q.2 p.2)
        = ∑ s, (∑ t, ⟪b t, uT s⟫_ℝ * (toU t).1 p.1 q.1) *
            (∑ u, ⟪b u, uT s⟫_ℝ * (Ψ (toU u)).1 p.2 q.2) :=
          Finset.sum_congr rfl fun s _ => by rw [hT_exp s, hΨT_exp s]
      _ = ∑ t, ∑ u, (∑ s, ⟪b t, uT s⟫_ℝ * ⟪b u, uT s⟫_ℝ) *
            ((toU t).1 p.1 q.1 * (Ψ (toU u)).1 p.2 q.2) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ t, ∑ u, (if t = u then (1 : ℝ) else 0) * ((toU t).1 p.1 q.1 * (Ψ (toU u)).1 p.2 q.2) :=
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by rw [hT_parseval t u]
      _ = ∑ t, (toU t).1 p.1 q.1 * (Ψ (toU t)).1 p.2 q.2 :=
          Finset.sum_congr rfl fun t _ => by simp
  -- Step 2: Intertwiner `(A ⊗ 1) * C = (1 ⊗ Ψ(A)ᵀ) * C` for all `A ∈ U`.
  have hAlg_inter : ∀ A : U,
      kronLeft A.1 * choiKernel Ψ = kronRight ((Ψ A).1ᵀ) * choiKernel Ψ := by
    intro A
    ext p q
    simp only [Matrix.mul_apply, choiKernel, Matrix.of_apply, kronLeft, kronRight]
    have hL : (∑ r : α × α, (if p.2 = r.2 then A.1 p.1 r.1 else 0) *
        ∑ s : Fin d, (toU s).1 r.1 q.1 * (Ψ (toU s)).1 r.2 q.2) =
        ∑ s : Fin d, (A.1 * (toU s).1) p.1 q.1 * (Ψ (toU s)).1 p.2 q.2 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      have hswap : (∑ x : α, ∑ y : α, (if p.2 = y then A.1 p.1 x else 0) *
          ∑ s, (toU s).1 x q.1 * (Ψ (toU s)).1 y q.2) =
          ∑ x : α, A.1 p.1 x * ∑ s, (toU s).1 x q.1 * (Ψ (toU s)).1 p.2 q.2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single p.2]
        · simp
        · intro y _ hne; simp [Ne.symm hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      rw [hswap]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.mul_apply]
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hR : (∑ r : α × α, (if p.1 = r.1 then ((Ψ A).1ᵀ) p.2 r.2 else 0) *
        ∑ s : Fin d, (toU s).1 r.1 q.1 * (Ψ (toU s)).1 r.2 q.2) =
        ∑ s : Fin d, (toU s).1 p.1 q.1 * (((Ψ A).1ᵀ * (Ψ (toU s)).1) p.2 q.2) := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_eq_single p.1]
      · simp only [↓reduceIte]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Matrix.mul_apply]
        symm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      · intro x _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hL, hR]
    have hA_exp : ∀ s : Fin d, (A.1 * (toU s).1) p.1 q.1 =
        ∑ t : Fin d, (((toU t).1)ᵀ * (A.1 * (toU s).1)).trace * (toU t).1 p.1 q.1 := fun s => by
      have he := congrArg (fun Y : U => Y.1 p.1 q.1)
        (hreprU ⟨A.1 * (toU s).1, hmulU _ A.2 _ (toU s).2⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul] using he.symm
    have hΨ_col : ∀ t : Fin d,
        (∑ s : Fin d, (((toU t).1)ᵀ * (A.1 * (toU s).1)).trace * (Ψ (toU s)).1 p.2 q.2) =
        ((Ψ A).1ᵀ * (Ψ (toU t)).1) p.2 q.2 := fun t => by
      have htr_eq : ∀ s : Fin d, (((toU t).1)ᵀ * (A.1 * (toU s).1)).trace =
          (((toU s).1)ᵀ * (A.1ᵀ * (toU t).1)).trace := fun s => by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
      simp_rw [htr_eq]
      have he := congrArg (fun M : Matrix α α ℝ => M p.2 q.2)
        (hΨ_repr ⟨A.1ᵀ * (toU t).1, hmulU _ (htU _ A.2) _ (toU t).2⟩)
      rw [hmulΨ ⟨A.1ᵀ, htU _ A.2⟩ (toU t), htΨ A] at he
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using he
    calc (∑ s, (A.1 * (toU s).1) p.1 q.1 * (Ψ (toU s)).1 p.2 q.2)
        = ∑ s, (∑ t, (((toU t).1)ᵀ * (A.1 * (toU s).1)).trace * (toU t).1 p.1 q.1) *
            (Ψ (toU s)).1 p.2 q.2 := by
          refine Finset.sum_congr rfl fun s _ => by rw [hA_exp s]
      _ = ∑ t, (toU t).1 p.1 q.1 *
            (∑ s, (((toU t).1)ᵀ * (A.1 * (toU s).1)).trace * (Ψ (toU s)).1 p.2 q.2) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ t, (toU t).1 p.1 q.1 * ((Ψ A).1ᵀ * (Ψ (toU t)).1) p.2 q.2 := by
          refine Finset.sum_congr rfl fun t _ => by rw [hΨ_col t]
  -- Step 3: `S := ∑ s, B_s * B_sᵀ` satisfies `(S ⊗ 1) * C = C * C` and `(S ⊗ 1).PosDef`.
  let S : Matrix α α ℝ := ∑ s : Fin d, (toU s).1 * ((toU s).1)ᵀ
  have hS_semidef : S.PosSemidef := Matrix.posSemidef_sum Finset.univ fun s _ => by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (toU s).1
  have hS_pos : ∀ v : α → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (S *ᵥ v) := by
    intro v hv
    have hnn : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
      simpa using hS_semidef.re_dotProduct_nonneg v
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso
      have hquad : ∀ s : Fin d, 0 ≤ v ⬝ᵥ (((toU s).1 * ((toU s).1)ᵀ) *ᵥ v) := fun s => by
        have hp : ((toU s).1 * ((toU s).1)ᵀ).PosSemidef := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.posSemidef_self_mul_conjTranspose (toU s).1
        simpa using hp.re_dotProduct_nonneg v
      have hsum_eq : (∑ s : Fin d, v ⬝ᵥ (((toU s).1 * ((toU s).1)ᵀ) *ᵥ v)) = 0 := by
        simpa [S, Matrix.sum_mulVec, dotProduct_sum] using heq.symm
      have hall0 : ∀ s : Fin d, v ⬝ᵥ (((toU s).1 * ((toU s).1)ᵀ) *ᵥ v) = 0 := by
        intro s
        exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hquad t).mp hsum_eq s (Finset.mem_univ _)
      have hvec0 : ∀ s : Fin d, ((toU s).1)ᵀ *ᵥ v = 0 := fun s => by
        have hdot : (((toU s).1)ᵀ *ᵥ v) ⬝ᵥ (((toU s).1)ᵀ *ᵥ v) = 0 := by
          have hs := hall0 s
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hs
          exact hs
        funext i
        have hsq : ∑ j, (((toU s).1)ᵀ *ᵥ v) j * (((toU s).1)ᵀ *ᵥ v) j = 0 := hdot
        have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          mul_self_nonneg _).mp hsq i (Finset.mem_univ _)
        exact mul_self_eq_zero.mp hsq0
      have h1_rep := congrArg (fun Y : U => Y.1ᵀ) (hreprU ⟨1, h1U⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.transpose_sum,
        Matrix.transpose_smul, Matrix.transpose_one] at h1_rep
      have hv0 : v = 0 := by
        calc v = (1 : Matrix α α ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = (∑ s : Fin d, (((toU s).1)ᵀ * (1 : Matrix α α ℝ)).trace • ((toU s).1)ᵀ) *ᵥ v := by
              rw [h1_rep]
          _ = ∑ s : Fin d, (((toU s).1)ᵀ * 1).trace • (((toU s).1)ᵀ *ᵥ v) := by
              simp [Matrix.sum_mulVec, Matrix.smul_mulVec]
          _ = 0 := by simp [hvec0]
      exact hv hv0
  have hKronS_pos : ∀ z : α × α → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (kronLeft S *ᵥ z) := by
    intro z hz
    have hsplit : z ⬝ᵥ (kronLeft S *ᵥ z) =
        ∑ j : α, (fun i => z (i, j)) ⬝ᵥ (S *ᵥ fun i => z (i, j)) := by
      simp only [dotProduct, Matrix.mulVec, kronLeft, Matrix.of_apply]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hsplit]
    obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hz
    have hne0 : (fun i => z (i, j₀)) ≠ 0 := fun h => hij (congrFun h i₀)
    have hpos0 : 0 < (fun i => z (i, j₀)) ⬝ᵥ (S *ᵥ fun i => z (i, j₀)) := hS_pos _ hne0
    have hge : ∀ j : α, 0 ≤ (fun i => z (i, j)) ⬝ᵥ (S *ᵥ fun i => z (i, j)) := fun j => by
      simpa using hS_semidef.re_dotProduct_nonneg (fun i => z (i, j))
    exact Finset.sum_pos' (fun j _ => hge j) ⟨j₀, Finset.mem_univ j₀, hpos0⟩
  have hC_sq : kronLeft S * choiKernel Ψ = choiKernel Ψ * choiKernel Ψ := by
    have hkronSum : ∀ (f : Fin d → Matrix α α ℝ),
        kronLeft (∑ s, f s) = ∑ s, kronLeft (f s) := fun f => by
      ext p q
      simp only [kronLeft, Matrix.of_apply, Matrix.sum_apply]
      split_ifs <;> simp
    have hKS : kronLeft S = ∑ s : Fin d, kronLeft ((toU s).1) * kronLeft ((toU s).1ᵀ) := by
      dsimp only [S]
      rw [hkronSum]
      refine Finset.sum_congr rfl fun s _ => (kronLeft_mul_kronLeft _ _).symm
    rw [hKS, Finset.sum_mul]
    conv_rhs => arg 1; rw [hchoi_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hA := hAlg_inter ⟨(toU s).1ᵀ, htU _ (toU s).2⟩
    rw [htΨ (toU s), Matrix.transpose_transpose] at hA
    rw [Matrix.mul_assoc, hA, ← Matrix.mul_assoc]
  -- Step 4: Nonnegative eigenvalues via `hC_sq` and `hHerm.posSemidef_iff_eigenvalues_nonneg`.
  rw [hHerm.posSemidef_iff_eigenvalues_nonneg]
  intro k
  by_contra hneg
  push Not at hneg
  let z : α × α → ℝ := ⇑(hHerm.eigenvectorBasis k)
  let lam : ℝ := hHerm.eigenvalues k
  have hzv : choiKernel Ψ *ᵥ z = lam • z := by
    simpa [z, lam] using hHerm.mulVec_eigenvectorBasis k
  have hz_ne : z ≠ 0 := by
    intro h0
    have hn1 : ‖hHerm.eigenvectorBasis k‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 k
    have hn0 : ‖hHerm.eigenvectorBasis k‖ = 0 := by
      change ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (α × α))‖ = 0
      rw [h0]; simp
    linarith
  have hzz : 0 < z ⬝ᵥ z := by
    have hnorm : (‖hHerm.eigenvectorBasis k‖ ^ 2 : ℝ) = 1 := by
      rw [hHerm.eigenvectorBasis.orthonormal.1 k]; norm_num
    rw [EuclideanSpace.real_norm_sq_eq] at hnorm
    have hsum_eq : z ⬝ᵥ z = ∑ x, (hHerm.eigenvectorBasis k) x ^ 2 := by
      simp only [dotProduct, sq, z]
    rw [hsum_eq, hnorm]
    exact zero_lt_one' ℝ
  have hposS := hKronS_pos z hz_ne
  have heq : z ⬝ᵥ (kronLeft S *ᵥ (choiKernel Ψ *ᵥ z)) =
      z ⬝ᵥ (choiKernel Ψ *ᵥ (choiKernel Ψ *ᵥ z)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC_sq]
  rw [hzv, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    hzv, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at heq
  have hL : lam * (z ⬝ᵥ (kronLeft S *ᵥ z)) < 0 := mul_neg_of_neg_of_pos hneg hposS
  have hR : 0 ≤ lam * (lam * (z ⬝ᵥ z)) := by
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg lam) (le_of_lt hzz)
  linarith

/-! ### Section 4b: Tannaka–Krein Isometry, Haar Functional, & GNS Converse -/

/- General inner-product-preserving linear map between spanned subspaces of finite-dimensional
real Euclidean spaces whose spanning families share pairwise inner products. -/
private noncomputable def spanInnerIsometry
    {E₁ E₂ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (v₁ : ι → E₁) (v₂ : ι → E₂)
    (hinner : ∀ i j, ⟪v₁ i, v₁ j⟫_ℝ = ⟪v₂ i, v₂ j⟫_ℝ) :
    { Φ : Submodule.span ℝ (Set.range v₁) →ₗ[ℝ] Submodule.span ℝ (Set.range v₂) //
      (∀ i, Φ ⟨v₁ i, Submodule.subset_span ⟨i, rfl⟩⟩ = ⟨v₂ i, Submodule.subset_span ⟨i, rfl⟩⟩) ∧
      (∀ x y, ⟪(Φ x).1, (Φ y).1⟫_ℝ = ⟪x.1, y.1⟫_ℝ) } := by
  classical
  let U₁ := Submodule.span ℝ (Set.range v₁)
  let U₂ := Submodule.span ℝ (Set.range v₂)
  let b := stdOrthonormalBasis ℝ U₁
  let d := Module.finrank ℝ U₁
  have hex : ∀ s : Fin d, ∃ c : ι →₀ ℝ, (c.sum fun i r => r • v₁ i) = (b s).1 := fun s =>
    Finsupp.mem_span_range_iff_exists_finsupp.mp (b s).2
  let c : Fin d → ι →₀ ℝ := fun s => Classical.choose (hex s)
  have hc : ∀ s : Fin d, ((c s).sum fun i r => r • v₁ i) = (b s).1 := fun s =>
    Classical.choose_spec (hex s)
  let w : Fin d → U₂ := fun s =>
    ⟨(c s).sum fun i r => r • v₂ i,
      Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hinner_wv : ∀ (s : Fin d) (j : ι), ⟪(w s).1, v₂ j⟫_ℝ = ⟪(b s).1, v₁ j⟫_ℝ := fun s j => by
    rw [← hc s]
    simp only [w, Finsupp.sum, sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner i j]
  have hinner_ww : ∀ s t : Fin d, ⟪(w s).1, (w t).1⟫_ℝ = ⟪(b s).1, (b t).1⟫_ℝ := fun s t => by
    rw [← hc t]
    change ⟪(w s).1, (c t).sum fun j r => r • v₂ j⟫_ℝ = ⟪(b s).1, (c t).sum fun j r => r • v₁ j⟫_ℝ
    simp only [Finsupp.sum, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun j _ => by rw [hinner_wv s j]
  let Φ : U₁ →ₗ[ℝ] U₂ :=
    { toFun := fun x => ∑ s : Fin d, ⟪b s, x⟫_ℝ • w s
      map_add' := fun x y => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [inner_smul_right, mul_smul, Finset.smul_sum] }
  have hisom : ∀ x y : U₁, ⟪(Φ x).1, (Φ y).1⟫_ℝ = ⟪x.1, y.1⟫_ℝ := fun x y => by
    have hparse := b.sum_inner_mul_inner x y
    change ∑ s : Fin d, ⟪x, b s⟫_ℝ * ⟪b s, y⟫_ℝ = ⟪x, y⟫_ℝ at hparse
    have hL : ⟪(Φ x).1, (Φ y).1⟫_ℝ = ∑ s : Fin d, ⟪b s, x⟫_ℝ * ⟪b s, y⟫_ℝ := by
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · have hs1 : ⟪(b s).1, (b s).1⟫_ℝ = 1 := by
          change ⟪b s, b s⟫_ℝ = 1; simpa only [↓reduceIte] using b.inner_eq_ite s s
        rw [hinner_ww s s, hs1, mul_one, mul_comm]
      · intro t _ hne
        have hst : ⟪(b t).1, (b s).1⟫_ℝ = 0 := by
          change ⟪b t, b s⟫_ℝ = 0; simpa only [hne, ↓reduceIte] using b.inner_eq_ite t s
        rw [hinner_ww t s, hst, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hL]
    change _ = ⟪x, y⟫_ℝ
    rw [← hparse]
    exact Finset.sum_congr rfl fun s _ => by rw [real_inner_comm (b s) x]
  have hgen : ∀ i : ι, Φ ⟨v₁ i, Submodule.subset_span ⟨i, rfl⟩⟩ =
      ⟨v₂ i, Submodule.subset_span ⟨i, rfl⟩⟩ := fun i => by
    let xi : U₁ := ⟨v₁ i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hnorm1 : ‖(Φ xi).1‖ ^ 2 = ⟪v₁ i, v₁ i⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hisom xi xi]
    have hnorm2 : ‖v₂ i‖ ^ 2 = ⟪v₁ i, v₁ i⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, hinner i i]
    have hcross : ⟪(Φ xi).1, v₂ i⟫_ℝ = ⟪v₁ i, v₁ i⟫_ℝ := by
      have hparse := b.sum_inner_mul_inner xi xi
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_smul_left,
        RCLike.conj_to_real]
      have hsub : ∀ s : Fin d, ⟪b s, xi⟫_ℝ * ⟪(w s).1, v₂ i⟫_ℝ = ⟪xi, b s⟫_ℝ * ⟪b s, xi⟫_ℝ :=
        fun s => by
          rw [hinner_wv s i, real_inner_comm (b s) xi]
          rfl
      simp_rw [hsub]
      exact hparse
    have hsq0 : ‖(Φ xi).1 - v₂ i‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm1, hnorm2, hcross]; ring
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))
  exact ⟨Φ, hgen, hisom⟩

/- Euclidean vector generated by a planar `(0, m)`-bilabelled diagram `D` evaluated on `G`. -/
private noncomputable def planarVecGen {n : Nat} (m : Nat) (G : SimpleGraphSpec n)
    (D : PlanarBilabelled 0 m) : EuclideanSpace ℝ (Fin m → Fin n) :=
  WithLp.toLp 2 fun v => homTensor D G Fin.elim0 v

/-- Subspace of `EuclideanSpace ℝ (Fin m → Fin n)` spanned by planar `(0, m)` diagrams on `G`. -/
noncomputable def planarVecSub {n : Nat} (m : Nat) (G : SimpleGraphSpec n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m → Fin n)) :=
  Submodule.span ℝ (Set.range (planarVecGen m G))

private theorem planarVecGen_inner {n m : Nat} (G : SimpleGraphSpec n)
    (D₁ D₂ : PlanarBilabelled 0 m) :
    ⟪planarVecGen m G D₁, planarVecGen m G D₂⟫_ℝ =
      homTensor (.comp D₁ D₂.reflectV) G Fin.elim0 Fin.elim0 := by
  rw [PiLp.inner_apply]
  simp only [homTensor, Matrix.mul_apply, homTensor_reflectV, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun v _ => mul_comm _ _

/- Isometry between `planarVecSub m G` and `planarVecSub m H` induced by planar equality `hEq`. -/
private noncomputable def planarVecMap {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (m : Nat) : planarVecSub m G →ₗ[ℝ] planarVecSub m H :=
  (spanInnerIsometry (planarVecGen m G) (planarVecGen m H) fun D₁ D₂ => by
    rw [planarVecGen_inner, planarVecGen_inner, hEq _]).1

private theorem planarVecMap_gen {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (m : Nat) (D : PlanarBilabelled 0 m) :
    (planarVecMap hEq m ⟨planarVecGen m G D, Submodule.subset_span ⟨D, rfl⟩⟩).1 =
      planarVecGen m H D :=
  congrArg Subtype.val ((spanInnerIsometry (planarVecGen m G) (planarVecGen m H) fun D₁ D₂ => by
    rw [planarVecGen_inner, planarVecGen_inner, hEq _]).2.1 D)

/- Linear map on Euclidean vectors induced by right-action of `T : PlanarBilabelled m₁ m₂`. -/
private noncomputable def opOfDiagram {n m₁ m₂ : Nat} (G : SimpleGraphSpec n)
    (T : PlanarBilabelled m₁ m₂) :
    EuclideanSpace ℝ (Fin m₁ → Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₂ → Fin n) where
  toFun x := WithLp.toLp 2 fun v => ∑ u : Fin m₁ → Fin n, homTensor T G u v * x u
  map_add' x y := PiLp.ext fun v => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := PiLp.ext fun v => by simp [Finset.mul_sum, mul_left_comm]

private theorem opOfDiagram_gen {n m₁ m₂ : Nat} (G : SimpleGraphSpec n)
    (T : PlanarBilabelled m₁ m₂) (D : PlanarBilabelled 0 m₁) :
    opOfDiagram G T (planarVecGen m₁ G D) = planarVecGen m₂ G (.comp D T) := by
  refine PiLp.ext fun v => ?_
  simp only [opOfDiagram, LinearMap.coe_mk, AddHom.coe_mk, planarVecGen, homTensor, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ => mul_comm _ _

private theorem opOfDiagram_mem {n m₁ m₂ : Nat} (G : SimpleGraphSpec n)
    (T : PlanarBilabelled m₁ m₂) {x : EuclideanSpace ℝ (Fin m₁ → Fin n)}
    (hx : x ∈ planarVecSub m₁ G) :
    opOfDiagram G T x ∈ planarVecSub m₂ G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, rfl⟩
    rw [opOfDiagram_gen]
    exact Submodule.subset_span ⟨.comp D T, rfl⟩
  · simpa only [map_zero] using (planarVecSub m₂ G).zero_mem
  · intro _ _ _ _ h1 h2; simpa only [map_add] using (planarVecSub m₂ G).add_mem h1 h2
  · intro r _ _ h1; simpa only [map_smul] using (planarVecSub m₂ G).smul_mem r h1

private theorem opOfDiagram_adj {n m₁ m₂ : Nat} (G : SimpleGraphSpec n)
    (T : PlanarBilabelled m₁ m₂) (x : EuclideanSpace ℝ (Fin m₁ → Fin n))
    (y : EuclideanSpace ℝ (Fin m₂ → Fin n)) :
    ⟪opOfDiagram G T x, y⟫_ℝ = ⟪x, opOfDiagram G T.reflectV y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, opOfDiagram, LinearMap.coe_mk,
    AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [homTensor_reflectV, Matrix.transpose_apply]
  ring

private theorem planarVecMap_opOfDiagram {n m₁ m₂ : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (T : PlanarBilabelled m₁ m₂) {x : EuclideanSpace ℝ (Fin m₁ → Fin n)}
    (hx : x ∈ planarVecSub m₁ G) :
    (planarVecMap hEq m₂ ⟨opOfDiagram G T x, opOfDiagram_mem G T hx⟩).1 =
      opOfDiagram H T (planarVecMap hEq m₁ ⟨x, hx⟩).1 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, rfl⟩
    rw [planarVecMap_gen hEq m₁ D, show (⟨opOfDiagram G T (planarVecGen m₁ G D),
        opOfDiagram_mem G T (Submodule.subset_span ⟨D, rfl⟩)⟩ : planarVecSub m₂ G) =
        ⟨planarVecGen m₂ G (.comp D T), Submodule.subset_span ⟨.comp D T, rfl⟩⟩ from
      Subtype.ext (opOfDiagram_gen G T D), planarVecMap_gen hEq m₂ (.comp D T), opOfDiagram_gen]
  · rw [show (⟨opOfDiagram G T 0, opOfDiagram_mem G T (planarVecSub m₁ G).zero_mem⟩ :
        planarVecSub m₂ G) = 0 from Subtype.ext (map_zero _),
      show (⟨0, (planarVecSub m₁ G).zero_mem⟩ : planarVecSub m₁ G) = 0 from rfl,
      map_zero]; simp
  · intro u v hu hv ihu ihv
    rw [show (⟨opOfDiagram G T (u + v),
        opOfDiagram_mem G T ((planarVecSub m₁ G).add_mem hu hv)⟩ : planarVecSub m₂ G) =
        ⟨opOfDiagram G T u, opOfDiagram_mem G T hu⟩ +
          ⟨opOfDiagram G T v, opOfDiagram_mem G T hv⟩ from Subtype.ext (map_add _ _ _),
      show (⟨u + v, (planarVecSub m₁ G).add_mem hu hv⟩ : planarVecSub m₁ G) =
        ⟨u, hu⟩ + ⟨v, hv⟩ from rfl]
    simp only [map_add, Submodule.coe_add, ihu, ihv]
  · intro r u hu ihu
    rw [show (⟨opOfDiagram G T (r • u),
        opOfDiagram_mem G T ((planarVecSub m₁ G).smul_mem r hu)⟩ : planarVecSub m₂ G) =
        r • ⟨opOfDiagram G T u, opOfDiagram_mem G T hu⟩ from Subtype.ext (map_smul _ _ _),
      show (⟨r • u, (planarVecSub m₁ G).smul_mem r hu⟩ : planarVecSub m₁ G) =
        r • ⟨u, hu⟩ from rfl]
    simp only [map_smul, Submodule.coe_smul, ihu]

private theorem starProjection_opOfDiagram {n m₁ m₂ : Nat} (G : SimpleGraphSpec n)
    (T : PlanarBilabelled m₁ m₂) (x : EuclideanSpace ℝ (Fin m₁ → Fin n)) :
    (planarVecSub m₂ G).starProjection (opOfDiagram G T x) =
      opOfDiagram G T ((planarVecSub m₁ G).starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (opOfDiagram_mem G T (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  rw [← map_sub, opOfDiagram_adj]
  exact Submodule.starProjection_inner_eq_zero x _ (opOfDiagram_mem G T.reflectV hw)

/-- Planar matrix subalgebra `planarMatSub K G ⊆ M_{n^K}(ℝ)` spanned by `homTensor D G`
for all `(K, K)`-planar bilabelled diagrams `D`. -/
noncomputable def planarMatSub {n : Nat} (K : Nat) (G : SimpleGraphSpec n) :
    Submodule ℝ (Matrix (Fin K → Fin n) (Fin K → Fin n) ℝ) :=
  Submodule.span ℝ (Set.range fun D : PlanarBilabelled K K => homTensor D G)

private theorem planarMatSub_one {n K : Nat} (G : SimpleGraphSpec n) :
    (1 : Matrix (Fin K → Fin n) (Fin K → Fin n) ℝ) ∈ planarMatSub K G := by
  rw [← homTensor_idK (k := K) G]
  exact Submodule.subset_span ⟨.idK K, rfl⟩

private theorem planarMatSub_mul {n K : Nat} (G : SimpleGraphSpec n)
    {A B : Matrix (Fin K → Fin n) (Fin K → Fin n) ℝ}
    (hA : A ∈ planarMatSub K G) (hB : B ∈ planarMatSub K G) :
    A * B ∈ planarMatSub K G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨D₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨D₂, rfl⟩; exact Submodule.subset_span ⟨.comp D₁ D₂, rfl⟩
    · simp [(planarMatSub K G).zero_mem]
    · intro _ _ _ _ ha hb; simpa [mul_add] using (planarMatSub K G).add_mem ha hb
    · intro r _ _ ha; simpa [Matrix.mul_smul] using (planarMatSub K G).smul_mem r ha
  · simp [(planarMatSub K G).zero_mem]
  · intro _ _ _ _ ha hb; simpa [add_mul] using (planarMatSub K G).add_mem ha hb
  · intro r _ _ ha; simpa [Matrix.smul_mul] using (planarMatSub K G).smul_mem r ha

private theorem planarMatSub_transpose {n K : Nat} (G : SimpleGraphSpec n)
    {A : Matrix (Fin K → Fin n) (Fin K → Fin n) ℝ} (hA : A ∈ planarMatSub K G) :
    Aᵀ ∈ planarMatSub K G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨D, rfl⟩; rw [← homTensor_reflectV]; exact Submodule.subset_span ⟨D.reflectV, rfl⟩
  · simp [(planarMatSub K G).zero_mem]
  · intro _ _ _ _ ha hb; simpa [Matrix.transpose_add] using (planarMatSub K G).add_mem ha hb
  · intro r _ _ ha; simpa [Matrix.transpose_smul] using (planarMatSub K G).smul_mem r ha

private theorem planarMatGen_inner {n K : Nat} (G : SimpleGraphSpec n)
    (D₁ D₂ : PlanarBilabelled K K) :
    ⟪vecMatEquiv (Fin K → Fin n) (homTensor D₁ G),
      vecMatEquiv (Fin K → Fin n) (homTensor D₂ G)⟫_ℝ =
      homTensor (.traceDiagram (.comp D₁.reflectV D₂)) G Fin.elim0 Fin.elim0 := by
  rw [inner_vecMatEquiv, ← homTensor_reflectV, homTensor_traceDiagram]; rfl

private theorem matToEuclid_span_eq {n K : Nat} (G : SimpleGraphSpec n) :
    matSubEuclid (planarMatSub K G) =
      Submodule.span ℝ (Set.range fun D : PlanarBilabelled K K =>
        vecMatEquiv (Fin K → Fin n) (homTensor D G)) := by
  rw [matSubEuclid, planarMatSub, Submodule.map_span]
  congr 1; ext v; simp [Set.mem_image, Set.mem_range]

private noncomputable def matToEuclid {n K : Nat} (G : SimpleGraphSpec n) :
    planarMatSub K G ≃ₗ[ℝ]
      Submodule.span ℝ (Set.range fun D : PlanarBilabelled K K =>
        vecMatEquiv (Fin K → Fin n) (homTensor D G)) where
  toFun A := ⟨vecMatEquiv _ A.1, matToEuclid_span_eq G ▸ Submodule.mem_map.mpr ⟨A.1, A.2, rfl⟩⟩
  invFun v := ⟨(vecMatEquiv _).symm v.1, by
    have hv : v.1 ∈ matSubEuclid (planarMatSub K G) := by
      rw [matToEuclid_span_eq G]; exact v.2
    obtain ⟨A, hA, hAv⟩ := Submodule.mem_map.mp hv
    have heq : (vecMatEquiv _).symm v.1 = A := by
      rw [← hAv]; exact (vecMatEquiv _).symm_apply_apply A
    rwa [heq]⟩
  left_inv A := Subtype.ext ((vecMatEquiv _).symm_apply_apply A.1)
  right_inv v := Subtype.ext ((vecMatEquiv _).apply_symm_apply v.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Unital `*`-transpose-trace algebra isomorphism `planarMatSub K G →ₗ[ℝ] planarMatSub K H`. -/
private noncomputable def planarMatMap {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (K : Nat) : planarMatSub K G →ₗ[ℝ] planarMatSub K H :=
  let vG := fun D : PlanarBilabelled K K => vecMatEquiv (Fin K → Fin n) (homTensor D G)
  let vH := fun D : PlanarBilabelled K K => vecMatEquiv (Fin K → Fin n) (homTensor D H)
  let ΦE := (spanInnerIsometry vG vH fun D₁ D₂ => by
    rw [planarMatGen_inner, planarMatGen_inner, hEq _]).1
  (matToEuclid H).symm.toLinearMap.comp (ΦE.comp (matToEuclid G).toLinearMap)

private theorem planarMatMap_gen {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (K : Nat) (D : PlanarBilabelled K K) :
    (planarMatMap hEq K ⟨homTensor D G, Submodule.subset_span ⟨D, rfl⟩⟩).1 = homTensor D H := by
  dsimp only [planarMatMap, LinearMap.comp_apply, LinearEquiv.coe_coe, matToEuclid,
    LinearEquiv.coe_symm_mk]
  have h1 := (spanInnerIsometry
    (fun D : PlanarBilabelled K K => vecMatEquiv (Fin K → Fin n) (homTensor D G))
    (fun D : PlanarBilabelled K K => vecMatEquiv (Fin K → Fin n) (homTensor D H))
    fun D₁ D₂ => by rw [planarMatGen_inner, planarMatGen_inner, hEq _]).2.1 D
  exact (congrArg (fun z : Submodule.span ℝ (Set.range fun D : PlanarBilabelled K K =>
      vecMatEquiv (Fin K → Fin n) (homTensor D H)) =>
      (vecMatEquiv (Fin K → Fin n)).symm z.1) h1).trans ((vecMatEquiv _).symm_apply_apply _)

private theorem planarMatMap_mul {n K : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (A B : planarMatSub K G) :
    (planarMatMap hEq K ⟨A.1 * B.1, planarMatSub_mul G A.2 B.2⟩).1 =
      (planarMatMap hEq K A).1 * (planarMatMap hEq K B).1 := by
  obtain ⟨a, ha⟩ := A; obtain ⟨b, hb⟩ := B
  have hgen : ∀ D₁ : PlanarBilabelled K K, ∀ y (hy : y ∈ planarMatSub K G),
      (planarMatMap hEq K ⟨homTensor D₁ G * y,
        planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩) hy⟩).1 =
        (planarMatMap hEq K ⟨homTensor D₁ G, Submodule.subset_span ⟨D₁, rfl⟩⟩).1 *
          (planarMatMap hEq K ⟨y, hy⟩).1 := fun D₁ y hy => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨D₂, rfl⟩
      rw [show (⟨homTensor D₁ G * homTensor D₂ G,
          planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩)
            (Submodule.subset_span ⟨D₂, rfl⟩)⟩ : planarMatSub K G) =
          ⟨homTensor (.comp D₁ D₂) G, Submodule.subset_span ⟨.comp D₁ D₂, rfl⟩⟩ from rfl,
        planarMatMap_gen hEq K (.comp D₁ D₂), planarMatMap_gen hEq K D₁,
        planarMatMap_gen hEq K D₂]; rfl
    · rw [show (⟨homTensor D₁ G * 0, planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩)
          (planarMatSub K G).zero_mem⟩ : planarMatSub K G) = 0 from Subtype.ext (mul_zero _),
        show (⟨0, (planarMatSub K G).zero_mem⟩ : planarMatSub K G) = 0 from rfl, map_zero]; simp
    · intro u v hu hv ihu ihv
      rw [show (⟨homTensor D₁ G * (u + v), planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩)
          ((planarMatSub K G).add_mem hu hv)⟩ : planarMatSub K G) =
          ⟨homTensor D₁ G * u, planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩) hu⟩ +
            ⟨homTensor D₁ G * v, planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩) hv⟩ from
          Subtype.ext (mul_add _ _ _),
        show (⟨u + v, (planarMatSub K G).add_mem hu hv⟩ : planarMatSub K G) =
          ⟨u, hu⟩ + ⟨v, hv⟩ from rfl]
      simp only [map_add, Submodule.coe_add, ihu, ihv, mul_add]
    · intro r u hu ihu
      rw [show (⟨homTensor D₁ G * (r • u), planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩)
          ((planarMatSub K G).smul_mem r hu)⟩ : planarMatSub K G) =
          r • ⟨homTensor D₁ G * u, planarMatSub_mul G (Submodule.subset_span ⟨D₁, rfl⟩) hu⟩ from
          Subtype.ext (Matrix.mul_smul _ _ _),
        show (⟨r • u, (planarMatSub K G).smul_mem r hu⟩ : planarMatSub K G) =
          r • ⟨u, hu⟩ from rfl]
      simp only [map_smul, Submodule.coe_smul, ihu, Matrix.mul_smul]
  refine Submodule.span_induction (p := fun x hx =>
    (planarMatMap hEq K ⟨x * b, planarMatSub_mul G hx hb⟩).1 =
      (planarMatMap hEq K ⟨x, hx⟩).1 * (planarMatMap hEq K ⟨b, hb⟩).1) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D₁, rfl⟩; exact hgen D₁ b hb
  · rw [show (⟨0 * b, planarMatSub_mul G (planarMatSub K G).zero_mem hb⟩ :
        planarMatSub K G) = 0 from Subtype.ext (zero_mul _),
      show (⟨0, (planarMatSub K G).zero_mem⟩ : planarMatSub K G) = 0 from rfl, map_zero]; simp
  · intro u v hu hv ihu ihv
    rw [show (⟨(u + v) * b, planarMatSub_mul G ((planarMatSub K G).add_mem hu hv) hb⟩ :
        planarMatSub K G) = ⟨u * b, planarMatSub_mul G hu hb⟩ + ⟨v * b, planarMatSub_mul G hv hb⟩
        from Subtype.ext (add_mul _ _ _),
      show (⟨u + v, (planarMatSub K G).add_mem hu hv⟩ : planarMatSub K G) =
        ⟨u, hu⟩ + ⟨v, hv⟩ from rfl]
    simp only [map_add, Submodule.coe_add, ihu, ihv, add_mul]
  · intro r u hu ihu
    rw [show (⟨(r • u) * b, planarMatSub_mul G ((planarMatSub K G).smul_mem r hu) hb⟩ :
        planarMatSub K G) = r • ⟨u * b, planarMatSub_mul G hu hb⟩ from
        Subtype.ext (Matrix.smul_mul _ _ _),
      show (⟨r • u, (planarMatSub K G).smul_mem r hu⟩ : planarMatSub K G) = r • ⟨u, hu⟩ from rfl]
    simp only [map_smul, Submodule.coe_smul, ihu, Matrix.smul_mul]

private theorem planarMatMap_transpose {n K : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (A : planarMatSub K G) :
    (planarMatMap hEq K ⟨A.1ᵀ, planarMatSub_transpose G A.2⟩).1 = ((planarMatMap hEq K A).1)ᵀ := by
  obtain ⟨a, ha⟩ := A
  refine Submodule.span_induction (p := fun x hx =>
    (planarMatMap hEq K ⟨xᵀ, planarMatSub_transpose G hx⟩).1 =
      ((planarMatMap hEq K ⟨x, hx⟩).1)ᵀ) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, rfl⟩
    rw [show (⟨(homTensor D G)ᵀ, planarMatSub_transpose G (Submodule.subset_span ⟨D, rfl⟩)⟩ :
        planarMatSub K G) = ⟨homTensor D.reflectV G, Submodule.subset_span ⟨D.reflectV, rfl⟩⟩
        from Subtype.ext (homTensor_reflectV D G).symm,
      planarMatMap_gen hEq K D.reflectV, planarMatMap_gen hEq K D, homTensor_reflectV]
  · rw [show (⟨(0 : Matrix _ _ ℝ)ᵀ, planarMatSub_transpose G (planarMatSub K G).zero_mem⟩ :
        planarMatSub K G) = 0 from Subtype.ext Matrix.transpose_zero,
      show (⟨0, (planarMatSub K G).zero_mem⟩ : planarMatSub K G) = 0 from rfl, map_zero]; simp
  · intro u v hu hv ihu ihv
    rw [show (⟨(u + v)ᵀ, planarMatSub_transpose G ((planarMatSub K G).add_mem hu hv)⟩ :
        planarMatSub K G) = ⟨uᵀ, planarMatSub_transpose G hu⟩ + ⟨vᵀ, planarMatSub_transpose G hv⟩
        from Subtype.ext (Matrix.transpose_add _ _),
      show (⟨u + v, (planarMatSub K G).add_mem hu hv⟩ : planarMatSub K G) =
        ⟨u, hu⟩ + ⟨v, hv⟩ from rfl]
    simp only [map_add, Submodule.coe_add, ihu, ihv, Matrix.transpose_add]
  · intro r u hu ihu
    rw [show (⟨(r • u)ᵀ, planarMatSub_transpose G ((planarMatSub K G).smul_mem r hu)⟩ :
        planarMatSub K G) = r • ⟨uᵀ, planarMatSub_transpose G hu⟩ from
        Subtype.ext (Matrix.transpose_smul _ _),
      show (⟨r • u, (planarMatSub K G).smul_mem r hu⟩ : planarMatSub K G) = r • ⟨u, hu⟩ from rfl]
    simp only [map_smul, Submodule.coe_smul, ihu, Matrix.transpose_smul]

private theorem planarMatMap_trace {n K : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (A : planarMatSub K G) : (planarMatMap hEq K A).1.trace = A.1.trace := by
  let vG := fun D : PlanarBilabelled K K => vecMatEquiv (Fin K → Fin n) (homTensor D G)
  let vH := fun D : PlanarBilabelled K K => vecMatEquiv (Fin K → Fin n) (homTensor D H)
  let ΦE := spanInnerIsometry vG vH fun D₁ D₂ => by rw [planarMatGen_inner, planarMatGen_inner, hEq _]
  let I1 : Submodule.span ℝ (Set.range vG) :=
    ⟨vG (.idK K), Submodule.subset_span ⟨.idK K, rfl⟩⟩
  have hI1 : I1.1 = vecMatEquiv (Fin K → Fin n) 1 := by simp [I1, vG, homTensor_idK]
  have hphi_id : (ΦE.1 I1).1 = vecMatEquiv (Fin K → Fin n) 1 := by
    change (ΦE.1 ⟨vG (.idK K), Submodule.subset_span ⟨.idK K, rfl⟩⟩).1 = _
    rw [ΦE.2.1 (.idK K)]; simp [vH, homTensor_idK]
  have hA_eq : vecMatEquiv (Fin K → Fin n) (planarMatMap hEq K A).1 =
      (ΦE.1 (matToEuclid G A)).1 := by
    change vecMatEquiv _ ((vecMatEquiv _).symm (ΦE.1 (matToEuclid G A)).1) = _
    exact (vecMatEquiv _).apply_symm_apply _
  have heq_in := ΦE.2.2 I1 (matToEuclid G A)
  have hL : ⟪(ΦE.1 I1).1, (ΦE.1 (matToEuclid G A)).1⟫_ℝ = (planarMatMap hEq K A).1.trace := by
    rw [hphi_id, ← hA_eq, inner_vecMatEquiv, Matrix.transpose_one, Matrix.one_mul]
  have hR : ⟪I1.1, (matToEuclid G A).1⟫_ℝ = A.1.trace := by
    rw [hI1]
    change ⟪vecMatEquiv _ 1, vecMatEquiv _ A.1⟫_ℝ = A.1.trace
    rw [inner_vecMatEquiv, Matrix.transpose_one, Matrix.one_mul]
  rw [← hL, ← hR]
  exact heq_in

/- Linear bijection identifying `(Fin (2 * K) → Fin n)` vectors with `(Fin K → Fin n) × (Fin K → Fin n)`
matrices via `joinTwoK (revTuple a) b` (realizing `bendLeft` / `unbendLeft`). -/
private noncomputable def vecToMat {n K : Nat} :
    EuclideanSpace ℝ (Fin (2 * K) → Fin n) ≃ₗ[ℝ] Matrix (Fin K → Fin n) (Fin K → Fin n) ℝ where
  toFun x := Matrix.of fun a b => x (joinTwoK (revTuple a) b)
  invFun M := WithLp.toLp 2 fun w =>
    M (revTuple (takeLeft (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (two_mul K).symm i))))
      (takeRight (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (two_mul K).symm i)))
  left_inv x := PiLp.ext fun w => by
    dsimp only
    have hjoin : joinTwoK
        (revTuple (revTuple (takeLeft (k₁ := K) (k₂ := K)
          (fun i => w (Fin.cast (two_mul K).symm i)))))
        (takeRight (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (two_mul K).symm i))) = w := by
      rw [revTuple_revTuple]; exact (equivTwoK (Fin n) K).right_inv w
    exact congrArg (fun z => x z) hjoin
  right_inv M := Matrix.ext fun a b => by
    dsimp only
    let w := joinTwoK (revTuple a) b
    have hL : takeLeft (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (two_mul K).symm i)) = revTuple a :=
      congrArg Prod.fst ((equivTwoK (Fin n) K).left_inv (revTuple a, b))
    have hR : takeRight (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (two_mul K).symm i)) = b :=
      congrArg Prod.snd ((equivTwoK (Fin n) K).left_inv (revTuple a, b))
    change M (revTuple (takeLeft (k₁ := K) (k₂ := K)
      (fun i => w (Fin.cast (two_mul K).symm i))))
      (takeRight (k₁ := K) (k₂ := K) (fun i => w (Fin.cast (two_mul K).symm i))) = M a b
    rw [hL, revTuple_revTuple, hR]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem vecToMat_inner {n K : Nat} (x y : EuclideanSpace ℝ (Fin (2 * K) → Fin n)) :
    ⟪vecMatEquiv (Fin K → Fin n) (vecToMat x),
      vecMatEquiv (Fin K → Fin n) (vecToMat y)⟫_ℝ = ⟪x, y⟫_ℝ := by
  let e1 : (Fin K → Fin n) × (Fin K → Fin n) ≃ (Fin K → Fin n) × (Fin K → Fin n) :=
    Equiv.prodCongr (Equiv.piCongrLeft' (fun _ => Fin n) (revFinEquiv K)) (Equiv.refl _)
  let e : (Fin K → Fin n) × (Fin K → Fin n) ≃ (Fin (2 * K) → Fin n) :=
    e1.trans (equivTwoK (Fin n) K)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv e _ _ fun p => ?_
  change (vecToMat y p.1 p.2) * (vecToMat x p.1 p.2) = y (e p) * x (e p)
  have he : e p = joinTwoK (revTuple p.1) p.2 := rfl
  rw [he]; rfl

private theorem vecToMat_mem_iff {n K : Nat} (G : SimpleGraphSpec n)
    {x : EuclideanSpace ℝ (Fin (2 * K) → Fin n)} :
    x ∈ planarVecSub (2 * K) G ↔ vecToMat x ∈ planarMatSub K G := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨B, rfl⟩
      have heq : vecToMat (planarVecGen (2 * K) G B) = homTensor (.unbendLeft B) G :=
        Matrix.ext fun a b => (homTensor_unbendLeft G B a b).symm
      rw [heq]; exact Submodule.subset_span ⟨.unbendLeft B, rfl⟩
    · simp [(planarMatSub K G).zero_mem]
    · intro _ _ _ _ ha hb; simpa [map_add] using (planarMatSub K G).add_mem ha hb
    · intro r _ _ ha; simpa [map_smul] using (planarMatSub K G).smul_mem r ha
  · intro hx
    have hin : ∀ M, M ∈ planarMatSub K G → vecToMat.symm M ∈ planarVecSub (2 * K) G := fun M hM => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
      · rintro _ ⟨D, rfl⟩
        have heq : vecToMat.symm (homTensor D G) = planarVecGen (2 * K) G (.bendLeft D) :=
          vecToMat.injective (by
            rw [vecToMat.apply_symm_apply]
            exact Matrix.ext fun a b => (homTensor_bendLeft G D a b).symm)
        rw [heq]; exact Submodule.subset_span ⟨.bendLeft D, rfl⟩
      · simp [(planarVecSub (2 * K) G).zero_mem]
      · intro _ _ _ _ ha hb; simpa [map_add] using (planarVecSub (2 * K) G).add_mem ha hb
      · intro r _ _ ha; simpa [map_smul] using (planarVecSub (2 * K) G).smul_mem r ha
    simpa only [LinearEquiv.symm_apply_apply] using hin _ hx

private theorem vecToMat_planarVecMap {n K : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    {x : EuclideanSpace ℝ (Fin (2 * K) → Fin n)} (hx : x ∈ planarVecSub (2 * K) G) :
    vecToMat (planarVecMap hEq (2 * K) ⟨x, hx⟩).1 =
      (planarMatMap hEq K ⟨vecToMat x, (vecToMat_mem_iff G).mp hx⟩).1 := by
  refine Submodule.span_induction (p := fun y hy =>
    vecToMat (planarVecMap hEq (2 * K) ⟨y, hy⟩).1 =
      (planarMatMap hEq K ⟨vecToMat y, (vecToMat_mem_iff G).mp hy⟩).1) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨B, rfl⟩
    rw [planarVecMap_gen hEq (2 * K) B]
    have hL : vecToMat (planarVecGen (2 * K) H B) = homTensor (.unbendLeft B) H :=
      Matrix.ext fun a b => (homTensor_unbendLeft H B a b).symm
    have hR : (⟨vecToMat (planarVecGen (2 * K) G B),
        (vecToMat_mem_iff G).mp (Submodule.subset_span ⟨B, rfl⟩)⟩ : planarMatSub K G) =
        ⟨homTensor (.unbendLeft B) G, Submodule.subset_span ⟨.unbendLeft B, rfl⟩⟩ :=
      Subtype.ext (Matrix.ext fun a b => (homTensor_unbendLeft G B a b).symm)
    rw [hL, hR, planarMatMap_gen hEq K (.unbendLeft B)]
  · rw [show (⟨0, (planarVecSub (2 * K) G).zero_mem⟩ : planarVecSub (2 * K) G) = 0 from rfl,
      show (⟨vecToMat 0, (vecToMat_mem_iff G).mp (planarVecSub (2 * K) G).zero_mem⟩ :
        planarMatSub K G) = 0 from Subtype.ext (map_zero _), map_zero, map_zero]; simp
  · intro u v hu hv ihu ihv
    rw [show (⟨u + v, (planarVecSub (2 * K) G).add_mem hu hv⟩ : planarVecSub (2 * K) G) =
        ⟨u, hu⟩ + ⟨v, hv⟩ from rfl,
      show (⟨vecToMat (u + v), (vecToMat_mem_iff G).mp
        ((planarVecSub (2 * K) G).add_mem hu hv)⟩ : planarMatSub K G) =
        ⟨vecToMat u, (vecToMat_mem_iff G).mp hu⟩ + ⟨vecToMat v, (vecToMat_mem_iff G).mp hv⟩ from
        Subtype.ext (map_add _ _ _)]
    simp only [map_add, Submodule.coe_add, ihu, ihv]
  · intro r u hu ihu
    rw [show (⟨r • u, (planarVecSub (2 * K) G).smul_mem r hu⟩ : planarVecSub (2 * K) G) =
        r • ⟨u, hu⟩ from rfl,
      show (⟨vecToMat (r • u), (vecToMat_mem_iff G).mp
        ((planarVecSub (2 * K) G).smul_mem r hu)⟩ : planarMatSub K G) =
        r • ⟨vecToMat u, (vecToMat_mem_iff G).mp hu⟩ from Subtype.ext (map_smul _ _ _)]
    simp only [map_smul, Submodule.coe_smul, ihu]

private theorem vecToMat_haar_eq_choi {n K : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (g₁ g₂ h₁ h₂ : Fin K → Fin n) :
    ((planarVecMap hEq (2 * K)) ((planarVecSub (2 * K) G).orthogonalProjectionOnto
      (PiLp.single 2 (joinTwoK (revTuple g₁) g₂) 1))).1 (joinTwoK (revTuple h₁) h₂) =
      choiKernel (planarMatMap hEq K) (g₁, h₁) (g₂, h₂) := by
  let U := planarMatSub K G
  let U' := matSubEuclid U
  let E_g : EuclideanSpace ℝ ((Fin K → Fin n) × (Fin K → Fin n)) := PiLp.single 2 (g₁, g₂) (1 : ℝ)
  let pV := (planarVecSub (2 * K) G).orthogonalProjectionOnto
    (PiLp.single 2 (joinTwoK (revTuple g₁) g₂) (1 : ℝ))
  have hpM_mem' : vecMatEquiv (Fin K → Fin n) (vecToMat pV.1) ∈ U' :=
    Submodule.mem_map.mpr ⟨vecToMat pV.1, (vecToMat_mem_iff G).mp pV.2, rfl⟩
  have hproj_eq : vecMatEquiv (Fin K → Fin n) (vecToMat pV.1) = U'.starProjection E_g := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpM_mem' fun w hw => ?_
    obtain ⟨M, hMU, rfl⟩ := Submodule.mem_map.mp hw
    let y : EuclideanSpace ℝ (Fin (2 * K) → Fin n) := vecToMat.symm M
    have hy_mem : y ∈ planarVecSub (2 * K) G :=
      (vecToMat_mem_iff G).mpr (by simpa [y] using hMU)
    have hM_eq : M = vecToMat y := (vecToMat.apply_symm_apply M).symm
    rw [inner_sub_left]
    change ⟪E_g, vecMatEquiv (Fin K → Fin n) M⟫_ℝ -
      ⟪vecMatEquiv (Fin K → Fin n) (vecToMat pV.1), vecMatEquiv (Fin K → Fin n) M⟫_ℝ = 0
    rw [hM_eq, vecToMat_inner]
    have hinner1 : ⟪E_g, vecMatEquiv (Fin K → Fin n) (vecToMat y)⟫_ℝ =
        ⟪PiLp.single 2 (joinTwoK (revTuple g₁) g₂) (1 : ℝ), y⟫_ℝ := by
      rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp only [starRingEnd_apply, star_one, one_mul]
      rfl
    have hinner2 : ⟪PiLp.single 2 (joinTwoK (revTuple g₁) g₂) (1 : ℝ) - pV.1, y⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero _ y hy_mem
    rw [inner_sub_left] at hinner2
    linarith
  let M_g : U := ⟨vecToMat pV.1, (vecToMat_mem_iff G).mp pV.2⟩
  have hL : ((planarVecMap hEq (2 * K)) pV).1 (joinTwoK (revTuple h₁) h₂) =
      (planarMatMap hEq K M_g).1 h₁ h₂ := by
    have hv := congrFun (congrFun (vecToMat_planarVecMap hEq pV.2) h₁) h₂
    have heq : (⟨pV.1, pV.2⟩ : planarVecSub (2 * K) G) = pV := Subtype.eta pV pV.2
    rw [heq] at hv
    change (vecToMat (planarVecMap hEq (2 * K) pV).1) h₁ h₂ = _
    exact hv
  rw [hL, ← choiKernel_reproduce (planarMatMap hEq K) M_g h₁ h₂]
  simp only [choiKernel, Matrix.of_apply, Finset.mul_sum]
  have hswap1 : (∑ i₁, ∑ i₂, ∑ s : Fin (Module.finrank ℝ U'),
        M_g.1 i₁ i₂ * ((basisMat U s).1 i₁ i₂ * (planarMatMap hEq K (basisMat U s)).1 h₁ h₂)) =
      ∑ i₁, ∑ s : Fin (Module.finrank ℝ U'), ∑ i₂,
        M_g.1 i₁ i₂ * ((basisMat U s).1 i₁ i₂ * (planarMatMap hEq K (basisMat U s)).1 h₁ h₂) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcoeff_s : (∑ i₁, ∑ i₂, M_g.1 i₁ i₂ * (basisMat U s).1 i₁ i₂) = (basisMat U s).1 g₁ g₂ := by
    have hinner_b : (∑ i₁, ∑ i₂, M_g.1 i₁ i₂ * (basisMat U s).1 i₁ i₂) =
        ⟪vecMatEquiv (Fin K → Fin n) M_g.1, (stdOrthonormalBasis ℝ U' s).1⟫_ℝ := by
      rw [← vecMat_basisMat U s, PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm]; rfl
    rw [hinner_b]
    change ⟪vecMatEquiv (Fin K → Fin n) (vecToMat pV.1), (stdOrthonormalBasis ℝ U' s).1⟫_ℝ = _
    rw [hproj_eq]
    have horth : ⟪E_g - U'.starProjection E_g, (stdOrthonormalBasis ℝ U' s).1⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero E_g _ (stdOrthonormalBasis ℝ U' s).2
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [← horth, EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_one, one_mul]
    rw [← vecMat_basisMat U s]; rfl
  calc (∑ i₁, ∑ i₂, M_g.1 i₁ i₂ *
        ((basisMat U s).1 i₁ i₂ * (planarMatMap hEq K (basisMat U s)).1 h₁ h₂))
      = (∑ i₁, ∑ i₂, M_g.1 i₁ i₂ * (basisMat U s).1 i₁ i₂) *
          (planarMatMap hEq K (basisMat U s)).1 h₁ h₂ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i₂ _ => by ring
    _ = (basisMat U s).1 g₁ g₂ * (planarMatMap hEq K (basisMat U s)).1 h₁ h₂ := by
          rw [hcoeff_s]

/-- Tuple evaluation of the Haar linear functional at length `m`. -/
noncomputable def haarTuple {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (m : Nat) (g h : Fin m → Fin n) : ℝ :=
  ((planarVecMap hEq m) ((planarVecSub m G).orthogonalProjectionOnto
    (PiLp.single 2 g (1 : ℝ)))).1 h

/-- Haar state `haarWord` on words `List (Fin n × Fin n)` over `{u_{g,h}}`. -/
noncomputable def haarWord {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (w : List (Fin n × Fin n)) : ℝ :=
  haarTuple hEq w.length (fun i => (w.get i).1) (fun i => (w.get i).2)

private theorem haarTuple_cast {n m₁ m₂ : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (hm : m₁ = m₂) (g h : Fin m₁ → Fin n) :
    haarTuple hEq m₁ g h =
      haarTuple hEq m₂ (fun i => g (Fin.cast hm.symm i)) (fun i => h (Fin.cast hm.symm i)) := by
  subst hm; rfl

private theorem haarTuple_intertwine {n m₁ m₂ : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (T : PlanarBilabelled m₁ m₂) (g₁ : Fin m₁ → Fin n) (h₂ : Fin m₂ → Fin n) :
    (∑ g₂ : Fin m₂ → Fin n, homTensor T G g₁ g₂ * haarTuple hEq m₂ g₂ h₂) =
      ∑ h₁ : Fin m₁ → Fin n, haarTuple hEq m₁ g₁ h₁ * homTensor T H h₁ h₂ := by
  have hop : opOfDiagram G T (PiLp.single 2 g₁ (1 : ℝ)) =
      ∑ g₂ : Fin m₂ → Fin n, homTensor T G g₁ g₂ • PiLp.single 2 g₂ (1 : ℝ) := by
    refine PiLp.ext fun v => ?_
    change (∑ u, homTensor T G u v *
      (PiLp.single 2 g₁ (1 : ℝ) : EuclideanSpace ℝ (Fin m₁ → Fin n)).ofLp u) =
      (∑ g₂, homTensor T G g₁ g₂ • PiLp.single 2 g₂ (1 : ℝ)).ofLp v
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single g₁, Finset.sum_eq_single v]
    · simp
    · intro g₂ _ hne; simp [hne.symm]
    · intro ha; exact absurd (Finset.mem_univ _) ha
    · intro u _ hne; simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have h1 : (∑ g₂, homTensor T G g₁ g₂ * haarTuple hEq m₂ g₂ h₂) =
      ((planarVecMap hEq m₂) ((planarVecSub m₂ G).orthogonalProjectionOnto
        (opOfDiagram G T (PiLp.single 2 g₁ (1 : ℝ))))).1 h₂ := by
    rw [hop, map_sum, map_sum]
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul]
    change _ = (∑ g₂, homTensor T G g₁ g₂ • (planarVecMap hEq m₂
      ((planarVecSub m₂ G).orthogonalProjectionOnto (PiLp.single 2 g₂ 1))).1).ofLp h₂
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, haarTuple]
  have hproj_eq : ((planarVecSub m₂ G).orthogonalProjectionOnto
      (opOfDiagram G T (PiLp.single 2 g₁ (1 : ℝ)))).1 =
      opOfDiagram G T ((planarVecSub m₁ G).orthogonalProjectionOnto
        (PiLp.single 2 g₁ (1 : ℝ))).1 :=
    starProjection_opOfDiagram G T _
  have h2 : (planarVecMap hEq m₂ ((planarVecSub m₂ G).orthogonalProjectionOnto
        (opOfDiagram G T (PiLp.single 2 g₁ (1 : ℝ))))).1 =
      opOfDiagram H T (planarVecMap hEq m₁ ((planarVecSub m₁ G).orthogonalProjectionOnto
        (PiLp.single 2 g₁ (1 : ℝ)))).1 := by
    have hs : (planarVecSub m₂ G).orthogonalProjectionOnto
        (opOfDiagram G T (PiLp.single 2 g₁ (1 : ℝ))) =
        ⟨opOfDiagram G T ((planarVecSub m₁ G).orthogonalProjectionOnto
          (PiLp.single 2 g₁ (1 : ℝ))).1,
          opOfDiagram_mem G T (Submodule.starProjection_apply_mem _ _)⟩ := Subtype.ext hproj_eq
    rw [hs, planarVecMap_opOfDiagram hEq T]
  rw [h1, h2]
  simp only [opOfDiagram, LinearMap.coe_mk, AddHom.coe_mk, haarTuple]
  exact Finset.sum_congr rfl fun h₁ _ => mul_comm _ _

private theorem haarWord_nil {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :
    haarWord hEq [] = 1 := by
  have hmem : PiLp.single 2 (Fin.elim0 : Fin 0 → Fin n) (1 : ℝ) ∈ planarVecSub 0 G := by
    have heq : PiLp.single 2 (Fin.elim0 : Fin 0 → Fin n) (1 : ℝ) = planarVecGen 0 G .empty00 := by
      refine PiLp.ext fun v => ?_
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hv; simp [planarVecGen, homTensor]
    rw [heq]; exact Submodule.subset_span ⟨.empty00, rfl⟩
  have heq : (planarVecSub 0 G).orthogonalProjectionOnto
      (PiLp.single 2 (Fin.elim0 : Fin 0 → Fin n) 1) =
      ⟨planarVecGen 0 G .empty00, Submodule.subset_span ⟨.empty00, rfl⟩⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr hmem]
    refine PiLp.ext fun v => ?_
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv; simp [planarVecGen, homTensor]
  dsimp only [haarWord, haarTuple, List.length_nil]
  have hf : (fun i : Fin 0 => (([].get i) : Fin n × Fin n).1) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hf2 : (fun i : Fin 0 => (([].get i) : Fin n × Fin n).2) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  rw [hf, hf2, heq, planarVecMap_gen hEq 0 .empty00]
  simp [planarVecGen, homTensor]

private theorem haarTuple_reverse {n m : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (g h : Fin m → Fin n) :
    haarTuple hEq m (revTuple g) (revTuple h) = haarTuple hEq m g h := by
  let R : EuclideanSpace ℝ (Fin m → Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m → Fin n) :=
    { toFun := fun x => WithLp.toLp 2 fun u => x (revTuple u)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR_adj : ∀ x y, ⟪R x, y⟫_ℝ = ⟪x, R y⟫_ℝ := fun x y => by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    let eqv : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
      Equiv.piCongrLeft' (fun _ => Fin n) (revFinEquiv m)
    refine Fintype.sum_equiv eqv _ _ fun u => ?_
    have hu : eqv u = revTuple u := rfl
    change y u * x (revTuple u) = y (revTuple (eqv u)) * x (eqv u)
    rw [hu, revTuple_revTuple]
  have hR_gen : ∀ (K : SimpleGraphSpec n) D, R (planarVecGen m K D) = planarVecGen m K D.reflectH :=
    fun K D => PiLp.ext fun u => by
      change homTensor D K Fin.elim0 (revTuple u) = homTensor D.reflectH K Fin.elim0 u
      rw [homTensor_reflectH]
      exact congrArg (homTensor D K · (revTuple u)) (funext fun i => Fin.elim0 i)
  have hR_mem : ∀ (K : SimpleGraphSpec n) {x}, x ∈ planarVecSub m K → R x ∈ planarVecSub m K := by
    intro K x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨D, rfl⟩; rw [hR_gen]; exact Submodule.subset_span ⟨D.reflectH, rfl⟩
    · simp [(planarVecSub m K).zero_mem]
    · intro _ _ _ _ ha hb; simpa [map_add] using (planarVecSub m K).add_mem ha hb
    · intro r _ _ ha; simpa [map_smul] using (planarVecSub m K).smul_mem r ha
  have hR_proj : ∀ x, (planarVecSub m G).starProjection (R x) =
      R ((planarVecSub m G).starProjection x) := fun x => by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hR_mem G (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
    rw [← map_sub, hR_adj]
    exact Submodule.starProjection_inner_eq_zero x _ (hR_mem G hw)
  have hR_map : ∀ {x} (hx : x ∈ planarVecSub m G),
      (planarVecMap hEq m ⟨R x, hR_mem G hx⟩).1 = R (planarVecMap hEq m ⟨x, hx⟩).1 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨D, rfl⟩
      rw [planarVecMap_gen hEq m D, hR_gen H D, show (⟨R (planarVecGen m G D),
          hR_mem G (Submodule.subset_span ⟨D, rfl⟩)⟩ : planarVecSub m G) =
          ⟨planarVecGen m G D.reflectH, Submodule.subset_span ⟨D.reflectH, rfl⟩⟩ from
          Subtype.ext (hR_gen G D), planarVecMap_gen hEq m D.reflectH]
    · rw [show (⟨R 0, hR_mem G (planarVecSub m G).zero_mem⟩ : planarVecSub m G) = 0 from
          Subtype.ext (map_zero _),
        show (⟨0, (planarVecSub m G).zero_mem⟩ : planarVecSub m G) = 0 from rfl, map_zero]; simp
    · intro u v hu hv ihu ihv
      rw [show (⟨R (u + v), hR_mem G ((planarVecSub m G).add_mem hu hv)⟩ : planarVecSub m G) =
          ⟨R u, hR_mem G hu⟩ + ⟨R v, hR_mem G hv⟩ from Subtype.ext (map_add _ _ _),
        show (⟨u + v, (planarVecSub m G).add_mem hu hv⟩ : planarVecSub m G) =
          ⟨u, hu⟩ + ⟨v, hv⟩ from rfl]
      simp only [map_add, Submodule.coe_add, ihu, ihv]
    · intro r u hu ihu
      rw [show (⟨R (r • u), hR_mem G ((planarVecSub m G).smul_mem r hu)⟩ : planarVecSub m G) =
          r • ⟨R u, hR_mem G hu⟩ from Subtype.ext (map_smul _ _ _),
        show (⟨r • u, (planarVecSub m G).smul_mem r hu⟩ : planarVecSub m G) =
          r • ⟨u, hu⟩ from rfl]
      simp only [map_smul, Submodule.coe_smul, ihu]
  have hsingle : R (PiLp.single 2 g (1 : ℝ)) = PiLp.single 2 (revTuple g) 1 := by
    refine PiLp.ext fun u => ?_
    change (PiLp.single 2 g (1 : ℝ) : EuclideanSpace ℝ (Fin m → Fin n)).ofLp (revTuple u) =
      (PiLp.single 2 (revTuple g) (1 : ℝ) : EuclideanSpace ℝ (Fin m → Fin n)).ofLp u
    rw [PiLp.single_apply, PiLp.single_apply]
    exact if_congr ⟨fun h => by rw [← h, revTuple_revTuple], fun h => by rw [h, revTuple_revTuple]⟩
      rfl rfl
  have hp : (planarVecSub m G).orthogonalProjectionOnto (PiLp.single 2 (revTuple g) 1) =
      ⟨R ((planarVecSub m G).orthogonalProjectionOnto (PiLp.single 2 g 1)).1,
        hR_mem G (Submodule.starProjection_apply_mem _ _)⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hsingle, hR_proj]
    rfl
  dsimp only [haarTuple]
  rw [hp, hR_map]
  change (planarVecMap hEq m ⟨((planarVecSub m G).orthogonalProjectionOnto (PiLp.single 2 g 1)).1,
    (Submodule.orthogonalProjectionOnto (planarVecSub m G) (PiLp.single 2 g 1)).2⟩).1
      (revTuple (revTuple h)) = _
  rw [revTuple_revTuple]

private theorem haarWord_reverse {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (w : List (Fin n × Fin n)) : haarWord hEq w.reverse = haarWord hEq w := by
  dsimp only [haarWord]
  have hlen : w.reverse.length = w.length := List.length_reverse
  rw [haarTuple_cast hEq hlen]
  have hget : ∀ i : Fin w.length,
      (w.reverse.get (Fin.cast hlen.symm i)) = w.get (revIdx i) := fun i => by
    simp [List.get_eq_getElem, List.getElem_reverse, revIdx]
  have hf1 : (fun i => (w.reverse.get (Fin.cast hlen.symm i)).1) =
      revTuple (fun i => (w.get i).1) := funext fun i => by rw [hget i]; rfl
  have hf2 : (fun i => (w.reverse.get (Fin.cast hlen.symm i)).2) =
      revTuple (fun i => (w.get i).2) := funext fun i => by rw [hget i]; rfl
  rw [hf1, hf2]
  exact haarTuple_reverse hEq _ _

/-- Auxiliary splice of a `(k₁, k₂)` planar diagram at offset `p` with `q` trailing wires. -/
private def spliceDiagram (p q : Nat) {k₁ k₂ : Nat} (T : PlanarBilabelled k₁ k₂) :
    PlanarBilabelled (p + k₁ + q) (p + k₂ + q) :=
  .cast (Nat.add_assoc p k₁ q).symm (Nat.add_assoc p k₂ q).symm
    (.tensor (.idK p) (.tensor T (.idK q)))

private theorem homTensor_spliceDiagram {n p q k₁ k₂ : Nat} (G : SimpleGraphSpec n)
    (T : PlanarBilabelled k₁ k₂) (u₁ : Fin p → Fin n) (u₂ : Fin k₁ → Fin n) (u₃ : Fin q → Fin n)
    (v₁ : Fin p → Fin n) (v₂ : Fin k₂ → Fin n) (v₃ : Fin q → Fin n) :
    homTensor (spliceDiagram p q T) G
        (fun i => joinTuples u₁ (joinTuples u₂ u₃) (Fin.cast (Nat.add_assoc p k₁ q) i))
        (fun j => joinTuples v₁ (joinTuples v₂ v₃) (Fin.cast (Nat.add_assoc p k₂ q) j)) =
      (if u₁ = v₁ then (1 : ℝ) else 0) * homTensor T G u₂ v₂ *
        (if u₃ = v₃ then 1 else 0) := by
  simp only [spliceDiagram, homTensor, Matrix.of_apply, homTensor_idK, Matrix.one_apply]
  have hl : takeLeft (k₁ := p) (k₂ := k₁ + q)
      (fun i => joinTuples u₁ (joinTuples u₂ u₃) (Fin.cast (Nat.add_assoc p k₁ q)
        (Fin.cast (Nat.add_assoc p k₁ q).symm i))) = u₁ := by
    funext i; simp [takeLeft, joinTuples, i.isLt]
  have hr : takeRight (k₁ := p) (k₂ := k₁ + q)
      (fun i => joinTuples u₁ (joinTuples u₂ u₃) (Fin.cast (Nat.add_assoc p k₁ q)
        (Fin.cast (Nat.add_assoc p k₁ q).symm i))) = joinTuples u₂ u₃ := by
    funext j
    have hn : ¬ (p + j.val < p) := by omega
    simp only [takeRight, joinTuples, Fin.cast, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hl' : takeLeft (k₁ := p) (k₂ := k₂ + q)
      (fun j => joinTuples v₁ (joinTuples v₂ v₃) (Fin.cast (Nat.add_assoc p k₂ q)
        (Fin.cast (Nat.add_assoc p k₂ q).symm j))) = v₁ := by
    funext i; simp [takeLeft, joinTuples, i.isLt]
  have hr' : takeRight (k₁ := p) (k₂ := k₂ + q)
      (fun j => joinTuples v₁ (joinTuples v₂ v₃) (Fin.cast (Nat.add_assoc p k₂ q)
        (Fin.cast (Nat.add_assoc p k₂ q).symm j))) = joinTuples v₂ v₃ := by
    funext j
    have hn : ¬ (p + j.val < p) := by omega
    simp only [takeRight, joinTuples, Fin.cast, hn, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hl, hr, hl', hr', takeLeft_joinTuples, takeRight_joinTuples,
    takeLeft_joinTuples, takeRight_joinTuples]
  ring

private def listFst {n : Nat} (l : List (Fin n × Fin n)) : Fin l.length → Fin n := fun i => (l.get i).1
private def listSnd {n : Nat} (l : List (Fin n × Fin n)) : Fin l.length → Fin n := fun i => (l.get i).2

private def join3 {n p k q : Nat}
    (u₁ : Fin p → Fin n) (u₂ : Fin k → Fin n) (u₃ : Fin q → Fin n) : Fin (p + k + q) → Fin n :=
  fun i => joinTuples u₁ (joinTuples u₂ u₃) (Fin.cast (Nat.add_assoc p k q) i)

private def split3L {n p k q : Nat} (u : Fin (p + k + q) → Fin n) : Fin p → Fin n :=
  takeLeft (k₁ := p) (k₂ := k + q) (fun i => u (Fin.cast (Nat.add_assoc p k q).symm i))

private def split3M {n p k q : Nat} (u : Fin (p + k + q) → Fin n) : Fin k → Fin n :=
  takeLeft (k₁ := k) (k₂ := q)
    (takeRight (k₁ := p) (k₂ := k + q) (fun i => u (Fin.cast (Nat.add_assoc p k q).symm i)))

private def split3R {n p k q : Nat} (u : Fin (p + k + q) → Fin n) : Fin q → Fin n :=
  takeRight (k₁ := k) (k₂ := q)
    (takeRight (k₁ := p) (k₂ := k + q) (fun i => u (Fin.cast (Nat.add_assoc p k q).symm i)))

private theorem split3L_join3 {n p k q : Nat}
    (u₁ : Fin p → Fin n) (u₂ : Fin k → Fin n) (u₃ : Fin q → Fin n) :
    split3L (join3 u₁ u₂ u₃) = u₁ := by
  funext i; simp [split3L, join3, takeLeft, joinTuples, i.isLt]

private theorem split3M_join3 {n p k q : Nat}
    (u₁ : Fin p → Fin n) (u₂ : Fin k → Fin n) (u₃ : Fin q → Fin n) :
    split3M (join3 u₁ u₂ u₃) = u₂ := by
  funext j
  have hn : ¬ (p + j.val < p) := by omega
  simp [split3M, join3, takeLeft, takeRight, joinTuples, hn, j.isLt]

private theorem split3R_join3 {n p k q : Nat}
    (u₁ : Fin p → Fin n) (u₂ : Fin k → Fin n) (u₃ : Fin q → Fin n) :
    split3R (join3 u₁ u₂ u₃) = u₃ := by
  funext j
  have hn1 : ¬ (p + (k + j.val) < p) := by omega
  have hn2 : ¬ (k + j.val < k) := by omega
  simp [split3R, join3, takeRight, joinTuples, hn1, hn2]

private theorem join3_split3 {n p k q : Nat} (u : Fin (p + k + q) → Fin n) :
    join3 (split3L u) (split3M u) (split3R u) = u := by
  funext j
  simp only [join3, split3L, split3M, split3R, joinTuples_takeLeft_takeRight]; rfl

private theorem homTensor_spliceDiagram_split3 {n p q k₁ k₂ : Nat} (G : SimpleGraphSpec n)
    (T : PlanarBilabelled k₁ k₂) (u : Fin (p + k₁ + q) → Fin n) (v : Fin (p + k₂ + q) → Fin n) :
    homTensor (spliceDiagram p q T) G u v =
      (if split3L u = split3L v then (1 : ℝ) else 0) * homTensor T G (split3M u) (split3M v) *
        (if split3R u = split3R v then 1 else 0) := by
  have hs := homTensor_spliceDiagram G T (split3L u) (split3M u) (split3R u)
    (split3L v) (split3M v) (split3R v)
  change homTensor (spliceDiagram p q T) G (join3 (split3L u) (split3M u) (split3R u))
    (join3 (split3L v) (split3M v) (split3R v)) = _ at hs
  rwa [join3_split3, join3_split3] at hs

private theorem sum_join3_split3 {n p k q : Nat} (u₁ : Fin p → Fin n) (u₃ : Fin q → Fin n)
    (F : (Fin k → Fin n) → (Fin (p + k + q) → Fin n) → ℝ) :
    (∑ u : Fin (p + k + q) → Fin n,
      (if split3L u = u₁ then (1 : ℝ) else 0) * (if split3R u = u₃ then 1 else 0) *
        F (split3M u) u) =
      ∑ m : Fin k → Fin n, F m (join3 u₁ m u₃) := by
  have hbij : (∑ m : Fin k → Fin n, F m (join3 u₁ m u₃)) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (p + k + q) → Fin n =>
        split3L u = u₁ ∧ split3R u = u₃), F (split3M u) u := by
    refine Finset.sum_bij (fun m _ => join3 u₁ m u₃) ?_ ?_ ?_ ?_
    · intro m _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, split3L_join3 .., split3R_join3 ..⟩
    · intro m₁ _ m₂ _ h; rw [← split3M_join3 u₁ m₁ u₃, h, split3M_join3]
    · intro u hu
      obtain ⟨_, hL, hR⟩ := Finset.mem_filter.mp hu
      exact ⟨split3M u, Finset.mem_univ _, by rw [← hL, ← hR, join3_split3]⟩
    · intro m _; rw [split3M_join3]
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases ha : split3L u = u₁ <;> by_cases hb : split3R u = u₃ <;> simp [ha, hb]

private theorem haarWord_eq_splice {n k : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q r : List (Fin n × Fin n)) (hr : r.length = k)
    (gM hM : Fin k → Fin n)
    (hg : ∀ j : Fin k, (r.get (Fin.cast hr.symm j)).1 = gM j)
    (hh : ∀ j : Fin k, (r.get (Fin.cast hr.symm j)).2 = hM j) :
    haarWord hEq (p ++ r ++ q) = haarTuple hEq (p.length + k + q.length)
      (join3 (listFst p) gM (listFst q))
      (join3 (listSnd p) hM (listSnd q)) := by
  subst hr
  have hlen : (p ++ r ++ q).length = p.length + r.length + q.length := by simp [Nat.add_assoc]
  rw [haarWord, haarTuple_cast hEq hlen]
  congr 1 <;> funext i <;>
    · dsimp only [join3, listFst, listSnd, joinTuples, Fin.cast]
      by_cases h1 : i.val < p.length
      · have hpr : i.val < (p ++ r).length := by simp; omega
        simp only [h1, ↓reduceDIte, List.get_eq_getElem]
        rw [List.getElem_append_left hpr, List.getElem_append_left h1]
      · by_cases h2 : i.val - p.length < r.length
        · have hpr : i.val < (p ++ r).length := by simp; omega
          simp only [h1, h2, ↓reduceDIte, List.get_eq_getElem]
          rw [List.getElem_append_left hpr, List.getElem_append_right (Nat.not_lt.mp h1)]
          first | exact hg ⟨i.val - p.length, h2⟩ | exact hh ⟨i.val - p.length, h2⟩
        · have hpr : (p ++ r).length ≤ i.val := by simp; omega
          simp only [h1, h2, ↓reduceDIte, List.get_eq_getElem]
          rw [List.getElem_append_right hpr]
          simp [List.length_append, Nat.sub_sub]

private theorem haarTuple_intertwine_splice {n k₁ k₂ : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (T : PlanarBilabelled k₁ k₂) (p q : List (Fin n × Fin n))
    (g₁ : Fin k₁ → Fin n) (h₂ : Fin k₂ → Fin n) :
    (∑ g₂ : Fin k₂ → Fin n, homTensor T G g₁ g₂ *
      haarTuple hEq (p.length + k₂ + q.length)
        (join3 (listFst p) g₂ (listFst q)) (join3 (listSnd p) h₂ (listSnd q))) =
      ∑ h₁ : Fin k₁ → Fin n,
        haarTuple hEq (p.length + k₁ + q.length)
          (join3 (listFst p) g₁ (listFst q)) (join3 (listSnd p) h₁ (listSnd q)) *
        homTensor T H h₁ h₂ := by
  have hint := haarTuple_intertwine hEq (spliceDiagram p.length q.length T)
    (join3 (listFst p) g₁ (listFst q)) (join3 (listSnd p) h₂ (listSnd q))
  have hL : (∑ g₂, homTensor (spliceDiagram p.length q.length T) G
          (join3 (listFst p) g₁ (listFst q)) g₂ *
        haarTuple hEq (p.length + k₂ + q.length) g₂ (join3 (listSnd p) h₂ (listSnd q))) =
      ∑ g₂ : Fin k₂ → Fin n, homTensor T G g₁ g₂ *
        haarTuple hEq (p.length + k₂ + q.length)
          (join3 (listFst p) g₂ (listFst q)) (join3 (listSnd p) h₂ (listSnd q)) := by
    have hsp : ∀ g₂, homTensor (spliceDiagram p.length q.length T) G
          (join3 (listFst p) g₁ (listFst q)) g₂ *
          haarTuple hEq (p.length + k₂ + q.length) g₂ (join3 (listSnd p) h₂ (listSnd q)) =
        (if split3L g₂ = listFst p then (1 : ℝ) else 0) *
          (if split3R g₂ = listFst q then 1 else 0) *
          (homTensor T G g₁ (split3M g₂) *
            haarTuple hEq (p.length + k₂ + q.length) g₂ (join3 (listSnd p) h₂ (listSnd q))) :=
      fun g₂ => by
        rw [homTensor_spliceDiagram_split3, split3L_join3, split3M_join3, split3R_join3]
        by_cases hL1 : listFst p = split3L g₂ <;> by_cases hR1 : listFst q = split3R g₂ <;>
          simp [hL1, hR1, eq_comm]
    simp_rw [hsp]
    exact sum_join3_split3 (listFst p) (listFst q) (fun m u =>
      homTensor T G g₁ m * haarTuple hEq (p.length + k₂ + q.length) u (join3 (listSnd p) h₂ (listSnd q)))
  have hR : (∑ h₁, haarTuple hEq (p.length + k₁ + q.length)
          (join3 (listFst p) g₁ (listFst q)) h₁ *
        homTensor (spliceDiagram p.length q.length T) H h₁ (join3 (listSnd p) h₂ (listSnd q))) =
      ∑ h₁ : Fin k₁ → Fin n,
        haarTuple hEq (p.length + k₁ + q.length)
          (join3 (listFst p) g₁ (listFst q)) (join3 (listSnd p) h₁ (listSnd q)) *
        homTensor T H h₁ h₂ := by
    have hsp : ∀ h₁, haarTuple hEq (p.length + k₁ + q.length)
          (join3 (listFst p) g₁ (listFst q)) h₁ *
          homTensor (spliceDiagram p.length q.length T) H h₁ (join3 (listSnd p) h₂ (listSnd q)) =
        (if split3L h₁ = listSnd p then (1 : ℝ) else 0) *
          (if split3R h₁ = listSnd q then 1 else 0) *
          (haarTuple hEq (p.length + k₁ + q.length) (join3 (listFst p) g₁ (listFst q)) h₁ *
            homTensor T H (split3M h₁) h₂) :=
      fun h₁ => by
        rw [homTensor_spliceDiagram_split3, split3L_join3, split3M_join3, split3R_join3]
        ring
    simp_rw [hsp]
    exact sum_join3_split3 (listSnd p) (listSnd q) (fun m u =>
      haarTuple hEq (p.length + k₁ + q.length) (join3 (listFst p) g₁ (listFst q)) u * homTensor T H m h₂)
  rw [hL, hR] at hint; exact hint

private theorem sum_fin0 {α M : Type*} [AddCommMonoid M] [Fintype (Fin 0 → α)]
    (f : (Fin 0 → α) → M) : (∑ g : Fin 0 → α, f g) = f Fin.elim0 :=
  Finset.sum_eq_single Fin.elim0 (fun _ _ hne => absurd (funext fun i => Fin.elim0 i) hne)
    (fun ha => absurd (Finset.mem_univ _) ha)

private theorem sum_fin1 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : (Fin 1 → α) → M) :
    (∑ g : Fin 1 → α, f g) = ∑ x : α, f (fun _ => x) :=
  Fintype.sum_equiv ⟨fun g : Fin 1 → α => g 0, fun x _ => x,
    fun g => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩ _ _ fun g =>
      congrArg f (funext fun i => by fin_cases i; rfl)

private theorem haarWord_splice0 {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q : List (Fin n × Fin n)) :
    haarTuple hEq (p.length + 0 + q.length)
      (join3 (listFst p) Fin.elim0 (listFst q))
      (join3 (listSnd p) Fin.elim0 (listSnd q)) =
      haarWord hEq (p ++ q) := by
  have hs := haarWord_eq_splice hEq p q [] rfl Fin.elim0 Fin.elim0
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  rw [List.append_nil] at hs; exact hs.symm

private theorem haarWord_splice1 {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q : List (Fin n × Fin n)) (g h : Fin n) :
    haarTuple hEq (p.length + 1 + q.length)
      (join3 (listFst p) (fun _ => g) (listFst q))
      (join3 (listSnd p) (fun _ => h) (listSnd q)) =
      haarWord hEq (p ++ [(g, h)] ++ q) :=
  (haarWord_eq_splice hEq p q [(g, h)] rfl (fun _ => g) (fun _ => h)
    (fun j => by fin_cases j; rfl) (fun j => by fin_cases j; rfl)).symm

private theorem haarWord_splice2 {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q : List (Fin n × Fin n)) (a : Fin n × Fin n) :
    haarTuple hEq (p.length + 2 + q.length)
      (join3 (listFst p) (fun _ => a.1) (listFst q))
      (join3 (listSnd p) (fun _ => a.2) (listSnd q)) =
      haarWord hEq (p ++ [a, a] ++ q) :=
  (haarWord_eq_splice hEq p q [a, a] rfl (fun _ => a.1) (fun _ => a.2)
    (fun j => by fin_cases j <;> rfl) (fun j => by fin_cases j <;> rfl)).symm

private theorem haarWord_row_sum {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q : List (Fin n × Fin n)) (g : Fin n) :
    (∑ h : Fin n, haarWord hEq (p ++ [(g, h)] ++ q)) = haarWord hEq (p ++ q) := by
  have hint := haarTuple_intertwine_splice hEq .counit10 p q (fun _ => g) Fin.elim0
  rw [sum_fin0, sum_fin1] at hint
  simp only [homTensor, Matrix.of_apply, one_mul, mul_one] at hint
  rw [haarWord_splice0] at hint
  have hR : (∑ h : Fin n, haarTuple hEq (p.length + 1 + q.length)
      (join3 (listFst p) (fun _ => g) (listFst q)) (join3 (listSnd p) (fun _ => h) (listSnd q))) =
      ∑ h : Fin n, haarWord hEq (p ++ [(g, h)] ++ q) :=
    Finset.sum_congr rfl fun h _ => haarWord_splice1 hEq p q g h
  rw [hR] at hint; exact hint.symm

private theorem haarWord_col_sum {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q : List (Fin n × Fin n)) (h : Fin n) :
    (∑ g : Fin n, haarWord hEq (p ++ [(g, h)] ++ q)) = haarWord hEq (p ++ q) := by
  have hint := haarTuple_intertwine_splice hEq .unit01 p q Fin.elim0 (fun _ => h)
  rw [sum_fin1, sum_fin0] at hint
  simp only [homTensor, Matrix.of_apply, one_mul, mul_one] at hint
  rw [haarWord_splice0] at hint
  have hL : (∑ g : Fin n, haarTuple hEq (p.length + 1 + q.length)
      (join3 (listFst p) (fun _ => g) (listFst q)) (join3 (listSnd p) (fun _ => h) (listSnd q))) =
      ∑ g : Fin n, haarWord hEq (p ++ [(g, h)] ++ q) :=
    Finset.sum_congr rfl fun g _ => haarWord_splice1 hEq p q g h
  rw [hL] at hint; exact hint

private theorem haarWord_idem {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q : List (Fin n × Fin n)) (a : Fin n × Fin n) :
    haarWord hEq (p ++ [a, a] ++ q) = haarWord hEq (p ++ [a] ++ q) := by
  have hint := haarTuple_intertwine_splice hEq .split12 p q (fun _ => a.1) (fun _ => a.2)
  rw [Finset.sum_eq_single (fun _ : Fin 2 => a.1), Finset.sum_eq_single (fun _ : Fin 1 => a.2)] at hint
  · simp only [homTensor, Matrix.of_apply, ↓reduceIte, and_self, one_mul, mul_one] at hint
    rw [haarWord_splice2, haarWord_splice1] at hint; exact hint
  · intro h₁ _ hne; have hx : h₁ 0 ≠ a.2 := fun h => hne (funext fun i => by fin_cases i; exact h)
    simp [homTensor, hx]
  · intro ha; exact absurd (Finset.mem_univ _) ha
  · intro g₂ _ hne
    have hx : ¬ (a.1 = g₂ 0 ∧ a.1 = g₂ 1) := fun ⟨h0, h1⟩ =>
      hne (funext fun i => by fin_cases i; exact h0.symm; exact h1.symm)
    simp [homTensor, hx]
  · intro ha; exact absurd (Finset.mem_univ _) ha

private theorem haarWord_adj_intertwine {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (p q : List (Fin n × Fin n)) (g h : Fin n) :
    (∑ g' : Fin n, if G.adj g g' = true then haarWord hEq (p ++ [(g', h)] ++ q) else 0) =
      ∑ h' : Fin n, if H.adj h' h = true then haarWord hEq (p ++ [(g, h')] ++ q) else 0 := by
  have hint := haarTuple_intertwine_splice hEq .edge11 p q (fun _ => g) (fun _ => h)
  rw [sum_fin1, sum_fin1] at hint
  simp only [homTensor, Matrix.of_apply] at hint
  have hL : (∑ g' : Fin n, (if G.adj g g' = true then (1 : ℝ) else 0) *
      haarTuple hEq (p.length + 1 + q.length)
        (join3 (listFst p) (fun _ => g') (listFst q)) (join3 (listSnd p) (fun _ => h) (listSnd q))) =
      ∑ g' : Fin n, if G.adj g g' = true then haarWord hEq (p ++ [(g', h)] ++ q) else 0 := by
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [haarWord_splice1]; split_ifs <;> simp
  have hR : (∑ h' : Fin n, haarTuple hEq (p.length + 1 + q.length)
      (join3 (listFst p) (fun _ => g) (listFst q)) (join3 (listSnd p) (fun _ => h') (listSnd q)) *
      (if H.adj h' h = true then (1 : ℝ) else 0)) =
      ∑ h' : Fin n, if H.adj h' h = true then haarWord hEq (p ++ [(g, h')] ++ q) else 0 := by
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [haarWord_splice1]; split_ifs <;> simp
  rwa [hL, hR] at hint

private def padPrefix {n : Nat} (a₀ : Fin n) {d : Nat} (f : Fin d → Fin n) :
    List (Fin n × Fin n) :=
  (List.finRange d).map fun i => (a₀, f i)

private theorem padPrefix_cons {n d : Nat} (a₀ x : Fin n) (f : Fin d → Fin n) :
    padPrefix a₀ (Fin.cons x f) = (a₀, x) :: padPrefix a₀ f := by
  simp [padPrefix, List.finRange_succ, Function.comp_def]

private theorem sum_padPrefix_haar {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (a₀ : Fin n) (w₁ w₂ : List (Fin n × Fin n)) :
    ∀ d₁ d₂ : Nat,
      (∑ f₁ : Fin d₁ → Fin n, ∑ f₂ : Fin d₂ → Fin n,
        haarWord hEq ((padPrefix a₀ f₁ ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂))) =
      haarWord hEq (w₁.reverse ++ w₂)
  | 0, 0 => by simp [padPrefix]
  | 0, d₂ + 1 => by
      have ih := sum_padPrefix_haar hEq a₀ w₁ w₂ 0 d₂
      rw [sum_fin0] at ih ⊢
      simp only [padPrefix, List.finRange_zero, List.map_nil, List.nil_append] at ih ⊢
      let split : (Fin (d₂ + 1) → Fin n) ≃ Fin n × (Fin d₂ → Fin n) :=
        ⟨fun f => (f 0, fun j => f j.succ), fun p => Fin.cons p.1 p.2,
          fun f => funext (Fin.cases rfl fun _ => rfl), fun _ => Prod.ext rfl (funext fun _ => rfl)⟩
      rw [← Fintype.sum_equiv split.symm
        (fun p : Fin n × (Fin d₂ → Fin n) =>
          haarWord hEq (w₁.reverse ++ ((a₀, p.1) :: padPrefix a₀ p.2 ++ w₂))) _ fun p => by
          change haarWord hEq (w₁.reverse ++ ((a₀, p.1) :: padPrefix a₀ p.2 ++ w₂)) =
            haarWord hEq (w₁.reverse ++ (padPrefix a₀ (Fin.cons p.1 p.2) ++ w₂))
          rw [padPrefix_cons]]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hstep : ∀ f₂ : Fin d₂ → Fin n,
          (∑ x : Fin n, haarWord hEq (w₁.reverse ++ ((a₀, x) :: padPrefix a₀ f₂ ++ w₂))) =
          haarWord hEq (w₁.reverse ++ (padPrefix a₀ f₂ ++ w₂)) := fun f₂ => by
        simpa [List.append_assoc] using haarWord_row_sum hEq w₁.reverse (padPrefix a₀ f₂ ++ w₂) a₀
      simp_rw [hstep]; exact ih
  | d₁ + 1, d₂ => by
      have ih := sum_padPrefix_haar hEq a₀ w₁ w₂ d₁ d₂
      let split : (Fin (d₁ + 1) → Fin n) ≃ Fin n × (Fin d₁ → Fin n) :=
        ⟨fun f => (f 0, fun j => f j.succ), fun p => Fin.cons p.1 p.2,
          fun f => funext (Fin.cases rfl fun _ => rfl), fun _ => Prod.ext rfl (funext fun _ => rfl)⟩
      rw [← Fintype.sum_equiv split.symm
        (fun p : Fin n × (Fin d₁ → Fin n) => ∑ f₂ : Fin d₂ → Fin n,
          haarWord hEq (((a₀, p.1) :: padPrefix a₀ p.2 ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂)))
        _ fun p => by
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          change haarWord hEq (((a₀, p.1) :: padPrefix a₀ p.2 ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂)) =
            haarWord hEq ((padPrefix a₀ (Fin.cons p.1 p.2) ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂))
          rw [padPrefix_cons]]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [← ih]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      simpa [List.reverse_cons, List.append_assoc] using
        haarWord_row_sum hEq ((padPrefix a₀ f₁ ++ w₁).reverse) (padPrefix a₀ f₂ ++ w₂) a₀

private theorem get_reverse_append_eq {α : Type*} {K : Nat} (l₁ l₂ : List α)
    (hl₁ : l₁.length = K) (hl₂ : l₂.length = K) (hlen : (l₁.reverse ++ l₂).length = 2 * K)
    (i : Fin (2 * K)) :
    (l₁.reverse ++ l₂).get (Fin.cast hlen.symm i) =
      joinTwoK (revTuple (fun j : Fin K => l₁.get (Fin.cast hl₁.symm j)))
        (fun j : Fin K => l₂.get (Fin.cast hl₂.symm j)) i := by
  dsimp only [joinTwoK, joinTuples, revTuple, revIdx, Fin.cast]
  by_cases hi : i.val < K
  · have hrev : i.val < l₁.reverse.length := by simp [hl₁, hi]
    simp only [hi, ↓reduceDIte, List.get_eq_getElem]
    rw [List.getElem_append_left hrev, List.getElem_reverse]
    congr 1; omega
  · have hrev : l₁.reverse.length ≤ i.val := by simp [hl₁]; omega
    simp only [hi, ↓reduceDIte, List.get_eq_getElem]
    rw [List.getElem_append_right hrev]
    congr 1; rw [List.length_reverse, hl₁]

private theorem haarWord_quad_nonneg {n : Nat} (hn : 0 < n) {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (x : List (Fin n × Fin n) →₀ ℂ) :
    0 ≤ (∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support,
      star (x w₁) * x w₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)).re := by
  let a₀ : Fin n := ⟨0, hn⟩
  let K : Nat := x.support.sup List.length
  let mkPair (w : List (Fin n × Fin n)) (hw : w.length ≤ K)
      (f : Fin (K - w.length) → Fin n) : (Fin K → Fin n) × (Fin K → Fin n) :=
    let extW := padPrefix a₀ f ++ w
    have hl : extW.length = K := by simp [extW, padPrefix]; omega
    (fun i => (extW.get (Fin.cast hl.symm i)).1, fun i => (extW.get (Fin.cast hl.symm i)).2)
  have hchoi : ∀ w₁ w₂ (hw₁ : w₁.length ≤ K) (hw₂ : w₂.length ≤ K)
      (f₁ : Fin (K - w₁.length) → Fin n) (f₂ : Fin (K - w₂.length) → Fin n),
      haarWord hEq ((padPrefix a₀ f₁ ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂)) =
        choiKernel (planarMatMap hEq K) (mkPair w₁ hw₁ f₁) (mkPair w₂ hw₂ f₂) := by
    intro w₁ w₂ hw₁ hw₂ f₁ f₂
    let ext₁ := padPrefix a₀ f₁ ++ w₁; let ext₂ := padPrefix a₀ f₂ ++ w₂
    have hl₁ : ext₁.length = K := by simp [ext₁, padPrefix]; omega
    have hl₂ : ext₂.length = K := by simp [ext₂, padPrefix]; omega
    have hlen : (ext₁.reverse ++ ext₂).length = 2 * K := by simp [hl₁, hl₂]; omega
    rw [haarWord, haarTuple_cast hEq hlen]
    have hg : (fun i => ((ext₁.reverse ++ ext₂).get (Fin.cast hlen.symm i)).1) =
        joinTwoK (revTuple (mkPair w₁ hw₁ f₁).1) (mkPair w₂ hw₂ f₂).1 :=
      funext fun i => by
        by_cases hi : i.val < K <;>
          simpa [mkPair, joinTwoK, joinTuples, revTuple, revIdx, ext₁, ext₂, hi] using
            congrArg Prod.fst (get_reverse_append_eq ext₁ ext₂ hl₁ hl₂ hlen i)
    have hh : (fun i => ((ext₁.reverse ++ ext₂).get (Fin.cast hlen.symm i)).2) =
        joinTwoK (revTuple (mkPair w₁ hw₁ f₁).2) (mkPair w₂ hw₂ f₂).2 :=
      funext fun i => by
        by_cases hi : i.val < K <;>
          simpa [mkPair, joinTwoK, joinTuples, revTuple, revIdx, ext₁, ext₂, hi] using
            congrArg Prod.snd (get_reverse_append_eq ext₁ ext₂ hl₁ hl₂ hlen i)
    rw [hg, hh]; exact vecToMat_haar_eq_choi hEq _ _ _ _
  let c : (Fin K → Fin n) × (Fin K → Fin n) → ℂ := fun p =>
    ∑ w ∈ x.support, ∑ f : Fin (K - w.length) → Fin n,
      if h : w.length ≤ K then if mkPair w h f = p then x w else 0 else 0
  have hsum_eq : (∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support,
        star (x w₁) * x w₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) =
      ∑ p : (Fin K → Fin n) × (Fin K → Fin n), ∑ q : (Fin K → Fin n) × (Fin K → Fin n),
        star (c p) * c q * ((choiKernel (planarMatMap hEq K) p q : ℝ) : ℂ) := by
    have hL : (∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support,
          star (x w₁) * x w₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) =
        ∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support, ∑ f₁ : Fin (K - w₁.length) → Fin n,
          ∑ f₂ : Fin (K - w₂.length) → Fin n, star (x w₁) * x w₂ *
            ((haarWord hEq ((padPrefix a₀ f₁ ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      have hs := congrArg (fun r : ℝ => star (x w₁) * x w₂ * (r : ℂ))
        (sum_padPrefix_haar hEq a₀ w₁ w₂ (K - w₁.length) (K - w₂.length))
      simpa [Complex.ofReal_sum, Finset.mul_sum] using hs.symm
    have hR : (∑ p : (Fin K → Fin n) × (Fin K → Fin n),
          ∑ q : (Fin K → Fin n) × (Fin K → Fin n),
          star (c p) * c q * ((choiKernel (planarMatMap hEq K) p q : ℝ) : ℂ)) =
        ∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support, ∑ f₁ : Fin (K - w₁.length) → Fin n,
          ∑ f₂ : Fin (K - w₂.length) → Fin n, star (x w₁) * x w₂ *
            ((haarWord hEq ((padPrefix a₀ f₁ ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂)) : ℝ) : ℂ) := by
      let A (w : List (Fin n × Fin n)) (f : Fin (K - w.length) → Fin n)
          (p : (Fin K → Fin n) × (Fin K → Fin n)) : ℂ :=
        if h : w.length ≤ K then if mkPair w h f = p then x w else 0 else 0
      have hterm : ∀ w₁ ∈ x.support, ∀ w₂ ∈ x.support,
          ∀ (f₁ : Fin (K - w₁.length) → Fin n) (f₂ : Fin (K - w₂.length) → Fin n),
          star (x w₁) * x w₂ *
              ((haarWord hEq ((padPrefix a₀ f₁ ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂)) : ℝ) : ℂ) =
            ∑ p : (Fin K → Fin n) × (Fin K → Fin n), ∑ q : (Fin K → Fin n) × (Fin K → Fin n),
              star (A w₁ f₁ p) * A w₂ f₂ q * ((choiKernel (planarMatMap hEq K) p q : ℝ) : ℂ) := by
        intro w₁ hw₁ w₂ hw₂ f₁ f₂
        have hkw₁ : w₁.length ≤ K := Finset.le_sup hw₁
        have hkw₂ : w₂.length ≤ K := Finset.le_sup hw₂
        rw [Finset.sum_eq_single (mkPair w₁ hkw₁ f₁)]
        · rw [Finset.sum_eq_single (mkPair w₂ hkw₂ f₂)]
          · simp only [A, hkw₁, hkw₂, ↓reduceDIte, ↓reduceIte]
            rw [hchoi w₁ w₂ hkw₁ hkw₂ f₁ f₂]
          · intro q _ hne; simp [A, hkw₁, hkw₂, Ne.symm hne]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · intro p _ hne
          refine Finset.sum_eq_zero fun q _ => by simp [A, hkw₁, Ne.symm hne]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      have hRHS : (∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support, ∑ f₁ : Fin (K - w₁.length) → Fin n,
            ∑ f₂ : Fin (K - w₂.length) → Fin n, star (x w₁) * x w₂ *
              ((haarWord hEq ((padPrefix a₀ f₁ ++ w₁).reverse ++ (padPrefix a₀ f₂ ++ w₂)) : ℝ) : ℂ)) =
          ∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support, ∑ f₁ : Fin (K - w₁.length) → Fin n,
            ∑ f₂ : Fin (K - w₂.length) → Fin n,
              ∑ p : (Fin K → Fin n) × (Fin K → Fin n), ∑ q : (Fin K → Fin n) × (Fin K → Fin n),
                star (A w₁ f₁ p) * A w₂ f₂ q * ((choiKernel (planarMatMap hEq K) p q : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ =>
          Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun f₂ _ =>
            hterm w₁ hw₁ w₂ hw₂ f₁ f₂
      rw [hRHS]
      have hLHS : (∑ p : (Fin K → Fin n) × (Fin K → Fin n),
            ∑ q : (Fin K → Fin n) × (Fin K → Fin n),
            star (c p) * c q * ((choiKernel (planarMatMap hEq K) p q : ℝ) : ℂ)) =
          ∑ p : (Fin K → Fin n) × (Fin K → Fin n), ∑ q : (Fin K → Fin n) × (Fin K → Fin n),
            ∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support, ∑ f₁ : Fin (K - w₁.length) → Fin n,
              ∑ f₂ : Fin (K - w₂.length) → Fin n,
                star (A w₁ f₁ p) * A w₂ f₂ q * ((choiKernel (planarMatMap hEq K) p q : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hcp : c p = ∑ w ∈ x.support, ∑ f : Fin (K - w.length) → Fin n, A w f p := rfl
        have hcq : c q = ∑ w ∈ x.support, ∑ f : Fin (K - w.length) → Fin n, A w f q := rfl
        rw [hcp, hcq, star_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [star_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hLHS]
      have hpull : ∀ (S : Finset (List (Fin n × Fin n)))
          (F : List (Fin n × Fin n) → ((Fin K → Fin n) × (Fin K → Fin n)) →
            ((Fin K → Fin n) × (Fin K → Fin n)) → ℂ),
          (∑ p, ∑ q, ∑ w ∈ S, F w p q) = ∑ w ∈ S, ∑ p, ∑ q, F w p q := fun S F => by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
      rw [hpull]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [hpull]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      have hpullF : ∀ {α : Type} [Fintype α]
          (F : α → ((Fin K → Fin n) × (Fin K → Fin n)) →
            ((Fin K → Fin n) × (Fin K → Fin n)) → ℂ),
          (∑ p, ∑ q, ∑ a : α, F a p q) = ∑ a : α, ∑ p, ∑ q, F a p q := fun F => by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hpullF]
      refine Finset.sum_congr rfl fun f₁ _ => ?_
      exact hpullF _
    exact hL.trans hR.symm
  rw [hsum_eq]
  have : Nonempty (Fin K → Fin n) := ⟨fun _ => a₀⟩
  have hpsd := choiKernel_posSemidef (planarMatSub_one G)
    (fun _ hA _ hB => planarMatSub_mul G hA hB) (fun _ hA => planarMatSub_transpose G hA)
    (planarMatMap hEq K) (planarMatMap_mul hEq)
    (planarMatMap_transpose hEq) (planarMatMap_trace hEq)
  have hre : (∑ p, ∑ q, star (c p) * c q * ((choiKernel (planarMatMap hEq K) p q : ℝ) : ℂ)).re =
      ((fun p => (c p).re) ⬝ᵥ (choiKernel (planarMatMap hEq K) *ᵥ (fun p => (c p).re))) +
      ((fun p => (c p).im) ⬝ᵥ (choiKernel (planarMatMap hEq K) *ᵥ (fun p => (c p).im))) := by
    simp only [Complex.re_sum, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hre]; exact add_nonneg (hpsd.re_dotProduct_nonneg _) (hpsd.re_dotProduct_nonneg _)

/-- GNS pre-inner-product algebra `HaarPre` over the free `*`-algebra of `List (Fin n × Fin n)`. -/
private def HaarPre (n : Nat) (_hn : 0 < n) {G H : SimpleGraphSpec n}
    (_hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :=
  List (Fin n × Fin n) →₀ ℂ

private noncomputable instance instAddCommGroupHaarPre {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0} :
    AddCommGroup (HaarPre n hn hEq) :=
  inferInstanceAs (AddCommGroup (List (Fin n × Fin n) →₀ ℂ))

private noncomputable instance instModuleHaarPre {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0} :
    Module ℂ (HaarPre n hn hEq) :=
  inferInstanceAs (Module ℂ (List (Fin n × Fin n) →₀ ℂ))

@[instance_reducible]
private noncomputable def haarPreCore {n : Nat} (hn : 0 < n) {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :
    PreInnerProductSpace.Core ℂ (HaarPre n hn hEq) where
  inner x y := (x : List (Fin n × Fin n) →₀ ℂ).sum fun w₁ c₁ =>
    (y : List (Fin n × Fin n) →₀ ℂ).sum fun w₂ c₂ =>
      star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)
  conj_inner_symm x y := by
    simp only [Finsupp.sum, map_sum, map_mul, Complex.star_def, starRingEnd_self_apply,
      Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_
    have hr : w₂.reverse ++ w₁ = (w₁.reverse ++ w₂).reverse := by simp
    rw [hr, haarWord_reverse hEq]
    ring
  re_inner_nonneg x := haarWord_quad_nonneg hn hEq x
  add_left x₁ x₂ y := by
    let x₁₀ : List (Fin n × Fin n) →₀ ℂ := x₁
    let x₂₀ : List (Fin n × Fin n) →₀ ℂ := x₂
    let y₀ : List (Fin n × Fin n) →₀ ℂ := y
    change (x₁₀ + x₂₀).sum (fun w₁ c₁ => y₀.sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) =
      x₁₀.sum (fun w₁ c₁ => y₀.sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) +
      x₂₀.sum (fun w₁ c₁ => y₀.sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ))
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])
  smul_left x y c := by
    let x₀ : List (Fin n × Fin n) →₀ ℂ := x
    let y₀ : List (Fin n × Fin n) →₀ ℂ := y
    change (c • x₀).sum (fun w₁ c₁ => y₀.sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) =
      starRingEnd ℂ c * x₀.sum (fun w₁ c₁ => y₀.sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ))
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    simp [Finsupp.sum, Finset.mul_sum, mul_assoc]

private noncomputable instance instSeminormedAddCommGroupHaarPre {n : Nat} {hn : 0 < n}
    {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0} :
    SeminormedAddCommGroup (HaarPre n hn hEq) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := haarPreCore hn hEq)

private noncomputable instance instInnerProductSpaceHaarPre {n : Nat} {hn : 0 < n}
    {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0} :
    InnerProductSpace ℂ (HaarPre n hn hEq) :=
  InnerProductSpace.ofCore (haarPreCore hn hEq)

/-- GNS Hilbert space completion of `HaarPre n hn hEq`. -/
private abbrev HaarGNS (n : Nat) (hn : 0 < n) {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :=
  UniformSpace.Completion (HaarPre n hn hEq)

private theorem haarGNS_nontrivial {n : Nat} (hn : 0 < n) {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :
    Nontrivial (HaarGNS n hn hEq) := by
  let v₀ : HaarPre n hn hEq := Finsupp.single ([] : List (Fin n × Fin n)) (1 : ℂ)
  have hinner : ⟪v₀, v₀⟫_ℂ = 1 := by
    change (Finsupp.single ([] : List (Fin n × Fin n)) (1 : ℂ)).sum (fun w₁ c₁ =>
      (Finsupp.single ([] : List (Fin n × Fin n)) (1 : ℂ)).sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) = 1
    simp [Finsupp.sum_single_index, haarWord_nil]
  have hv_ne : (v₀ : HaarGNS n hn hEq) ≠ 0 := by
    intro h0
    have hn0 : ‖(v₀ : HaarGNS n hn hEq)‖ = 0 := by rw [h0, norm_zero]
    have hsq0 : ‖v₀‖ ^ 2 = 0 := by rw [← UniformSpace.Completion.norm_coe v₀, hn0]; norm_num
    have hin0 : (⟪v₀, v₀⟫_ℂ).re = 0 := by
      have hre := inner_self_eq_norm_sq (𝕜 := ℂ) v₀
      change (⟪v₀, v₀⟫_ℂ).re = ‖v₀‖ ^ 2 at hre
      rw [hre, hsq0]
    rw [hinner] at hin0; norm_num at hin0
  exact ⟨⟨(v₀ : HaarGNS n hn hEq), 0, hv_ne⟩⟩

private noncomputable def haarGenPre {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0}
    (a : Fin n × Fin n) : HaarPre n hn hEq →ₗ[ℂ] HaarPre n hn hEq :=
  Finsupp.lmapDomain ℂ ℂ (fun w => a :: w)

private theorem haarGenPre_inner_eq {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0}
    (a : Fin n × Fin n) (x y : HaarPre n hn hEq) :
    ⟪haarGenPre a x, y⟫_ℂ = ⟪x, haarGenPre a y⟫_ℂ := by
  let x₀ : List (Fin n × Fin n) →₀ ℂ := x
  let y₀ : List (Fin n × Fin n) →₀ ℂ := y
  change (Finsupp.mapDomain (fun w => a :: w) x₀).sum (fun w₁ c₁ =>
      y₀.sum fun w₂ c₂ => star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) =
    x₀.sum (fun w₁ c₁ => (Finsupp.mapDomain (fun w => a :: w) y₀).sum fun w₂ c₂ =>
      star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ))
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  refine Finset.sum_congr rfl fun w₁ _ => ?_; dsimp only
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add])]
  refine Finset.sum_congr rfl fun w₂ _ => ?_; dsimp only
  simp [List.reverse_cons, List.append_assoc]

private theorem haarGenPre_idem_inner {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0}
    (a : Fin n × Fin n) (x y : HaarPre n hn hEq) :
    ⟪haarGenPre a x, haarGenPre a y⟫_ℂ = ⟪x, haarGenPre a y⟫_ℂ := by
  rw [haarGenPre_inner_eq]
  let x₀ : List (Fin n × Fin n) →₀ ℂ := x
  let y₀ : List (Fin n × Fin n) →₀ ℂ := y
  change x₀.sum (fun w₁ c₁ =>
      (Finsupp.mapDomain (fun w => a :: w) (Finsupp.mapDomain (fun w => a :: w) y₀)).sum
        fun w₂ c₂ => star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) =
    x₀.sum (fun w₁ c₁ =>
      (Finsupp.mapDomain (fun w => a :: w) y₀).sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ))
  refine Finset.sum_congr rfl fun w₁ _ => ?_; dsimp only
  conv_lhs =>
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add])]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add])]
  conv_rhs =>
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add])]
  refine Finset.sum_congr rfl fun w₂ _ => ?_; dsimp only
  congr 1; congr 1; simpa [List.append_assoc] using haarWord_idem hEq w₁.reverse w₂ a

private noncomputable def haarGenPreCLM {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0}
    (a : Fin n × Fin n) : HaarPre n hn hEq →L[ℂ] HaarPre n hn hEq :=
  (haarGenPre a).mkContinuous 1 fun x => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hdiff : 0 ≤ ‖x - haarGenPre a x‖ ^ 2 := sq_nonneg _
    have hre1 : (‖x‖ ^ 2 : ℝ) = (⟪x, x⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
    have hre2 : (‖haarGenPre a x‖ ^ 2 : ℝ) = (⟪haarGenPre a x, haarGenPre a x⟫_ℂ).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (haarGenPre a x)).symm
    have hre3 : (‖x - haarGenPre a x‖ ^ 2 : ℝ) = (⟪x - haarGenPre a x, x - haarGenPre a x⟫_ℂ).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (x - haarGenPre a x)).symm
    have heq : ⟪x - haarGenPre a x, x - haarGenPre a x⟫_ℂ =
        ⟪x, x⟫_ℂ - ⟪haarGenPre a x, haarGenPre a x⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, haarGenPre_inner_eq a x x,
        haarGenPre_idem_inner a x x]; ring
    rw [hre3, heq, Complex.sub_re, ← hre1, ← hre2] at hdiff; linarith

private noncomputable def haarGenOp {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (g h : Fin n) : HaarGNS n hn hEq →L[ℂ] HaarGNS n hn hEq :=
  (haarGenPreCLM (g, h)).completion

private theorem haarGenOp_inner {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0)
    (g h : Fin n) (x y : HaarPre n hn hEq) :
    ⟪haarGenOp hEq g h (x : HaarGNS n hn hEq), (y : HaarGNS n hn hEq)⟫_ℂ =
      Finsupp.sum (x : List (Fin n × Fin n) →₀ ℂ) fun w₁ c₁ =>
        Finsupp.sum (y : List (Fin n × Fin n) →₀ ℂ) fun w₂ c₂ =>
          star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ [(g, h)] ++ w₂) : ℝ) : ℂ) := by
  simp only [haarGenOp, ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe]
  change ⟪haarGenPre (g, h) x, y⟫_ℂ = _
  rw [haarGenPre_inner_eq]
  let x₀ : List (Fin n × Fin n) →₀ ℂ := x
  let y₀ : List (Fin n × Fin n) →₀ ℂ := y
  change x₀.sum (fun w₁ c₁ => (Finsupp.mapDomain (fun w => (g, h) :: w) y₀).sum fun w₂ c₂ =>
      star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)) = _
  refine Finset.sum_congr rfl fun w₁ _ => ?_; dsimp only
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add])]
  refine Finset.sum_congr rfl fun w₂ _ => ?_; dsimp only
  simp [List.append_assoc, x₀, y₀]

private theorem haarGNS_clm_eq_of_dense_inner {n : Nat} {hn : 0 < n} {G H : SimpleGraphSpec n}
    {hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0}
    (A B : HaarGNS n hn hEq →L[ℂ] HaarGNS n hn hEq)
    (hinner : ∀ x y : HaarPre n hn hEq,
      ⟪A (x : HaarGNS n hn hEq), (y : HaarGNS n hn hEq)⟫_ℂ =
      ⟪B (x : HaarGNS n hn hEq), (y : HaarGNS n hn hEq)⟫_ℂ) : A = B := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih x =>
      have hperp : ∀ z : HaarGNS n hn hEq,
          ⟪A (x : HaarGNS n hn hEq) - B (x : HaarGNS n hn hEq), z⟫_ℂ = 0 := fun z => by
        induction z using UniformSpace.Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih z => rw [inner_sub_left, hinner x z, sub_self]
      have h0 := hperp (A (x : HaarGNS n hn hEq) - B (x : HaarGNS n hn hEq))
      rwa [inner_self_eq_zero, sub_eq_zero] at h0

private noncomputable def haarMagicUnitary {n : Nat} (hn : 0 < n) {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :
    MagicUnitary (HaarGNS n hn hEq) n where
  entry g h := haarGenOp hEq g h
  selfAdj g h := by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff (haarGenOp hEq g h) (haarGenOp hEq g h)).mpr ?_
    intro x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
        simp only [haarGenOp, ContinuousLinearMap.completion_apply_coe,
          UniformSpace.Completion.inner_coe]
        change ⟪haarGenPre (g, h) x, y⟫_ℂ = ⟪x, haarGenPre (g, h) y⟫_ℂ
        exact haarGenPre_inner_eq (g, h) x y
  idem g h := by
    refine haarGNS_clm_eq_of_dense_inner _ _ fun x y => ?_
    change ⟪haarGenOp hEq g h (haarGenOp hEq g h (x : HaarGNS n hn hEq)), (y : HaarGNS n hn hEq)⟫_ℂ =
      ⟪haarGenOp hEq g h (x : HaarGNS n hn hEq), (y : HaarGNS n hn hEq)⟫_ℂ
    simp only [haarGenOp, ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe]
    change ⟪haarGenPre (g, h) (haarGenPre (g, h) x), y⟫_ℂ = ⟪haarGenPre (g, h) x, y⟫_ℂ
    rw [haarGenPre_inner_eq, haarGenPre_idem_inner]
    exact (haarGenPre_inner_eq (g, h) x y).symm
  row_sum g := by
    refine haarGNS_clm_eq_of_dense_inner _ _ fun x y => ?_
    simp only [sum_apply, sum_inner, haarGenOp_inner, one_apply_eq_self,
      UniformSpace.Completion.inner_coe]
    change (∑ h : Fin n, (x : List (Fin n × Fin n) →₀ ℂ).sum fun w₁ c₁ =>
      (y : List (Fin n × Fin n) →₀ ℂ).sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ [(g, h)] ++ w₂) : ℝ) : ℂ)) =
      (x : List (Fin n × Fin n) →₀ ℂ).sum fun w₁ c₁ =>
        (y : List (Fin n × Fin n) →₀ ℂ).sum fun w₂ c₂ =>
          star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)
    simp_rw [Finsupp.sum, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    exact_mod_cast haarWord_row_sum hEq w₁.reverse w₂ g
  col_sum h := by
    refine haarGNS_clm_eq_of_dense_inner _ _ fun x y => ?_
    simp only [sum_apply, sum_inner, haarGenOp_inner, one_apply_eq_self,
      UniformSpace.Completion.inner_coe]
    change (∑ g : Fin n, (x : List (Fin n × Fin n) →₀ ℂ).sum fun w₁ c₁ =>
      (y : List (Fin n × Fin n) →₀ ℂ).sum fun w₂ c₂ =>
        star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ [(g, h)] ++ w₂) : ℝ) : ℂ)) =
      (x : List (Fin n × Fin n) →₀ ℂ).sum fun w₁ c₁ =>
        (y : List (Fin n × Fin n) →₀ ℂ).sum fun w₂ c₂ =>
          star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ w₂) : ℝ) : ℂ)
    simp_rw [Finsupp.sum, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    exact_mod_cast haarWord_col_sum hEq w₁.reverse w₂ h

private theorem haarMagicUnitary_intertwine {n : Nat} (hn : 0 < n) {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :
    ∀ g h : Fin n,
      (∑ g' : Fin n, if G.adj g g' = true then (haarMagicUnitary hn hEq).entry g' h else 0) =
      (∑ h' : Fin n, if H.adj h' h = true then (haarMagicUnitary hn hEq).entry g h' else 0) := by
  intro g h
  refine haarGNS_clm_eq_of_dense_inner _ _ fun x y => ?_
  simp only [sum_apply, sum_inner]
  let x₀ : List (Fin n × Fin n) →₀ ℂ := x
  let y₀ : List (Fin n × Fin n) →₀ ℂ := y
  have hterm : ∀ (p : Fin n → Prop) [DecidablePred p] (e : Fin n → Fin n × Fin n),
      (∑ t : Fin n, ⟪(if p t then haarGenOp hEq (e t).1 (e t).2 else 0) (x : HaarGNS n hn hEq),
        (y : HaarGNS n hn hEq)⟫_ℂ) =
      Finsupp.sum x₀ fun w₁ c₁ => Finsupp.sum y₀ fun w₂ c₂ =>
        star c₁ * c₂ * ((∑ t : Fin n, if p t then
          haarWord hEq (w₁.reverse ++ [e t] ++ w₂) else 0 : ℝ) : ℂ) := by
    intro p _ e
    have ht : ∀ t, ⟪(if p t then haarGenOp hEq (e t).1 (e t).2 else 0) (x : HaarGNS n hn hEq),
        (y : HaarGNS n hn hEq)⟫_ℂ =
        if p t then Finsupp.sum x₀ fun w₁ c₁ => Finsupp.sum y₀ fun w₂ c₂ =>
          star c₁ * c₂ * ((haarWord hEq (w₁.reverse ++ [e t] ++ w₂) : ℝ) : ℂ) else 0 := fun t => by
      split_ifs <;> simp [haarGenOp_inner, x₀, y₀]
    simp_rw [ht, Finsupp.sum]
    have hmv : ∀ t, (if p t then ∑ w₁ ∈ x₀.support, ∑ w₂ ∈ y₀.support,
        star (x₀ w₁) * y₀ w₂ * ((haarWord hEq (w₁.reverse ++ [e t] ++ w₂) : ℝ) : ℂ) else 0) =
        ∑ w₁ ∈ x₀.support, ∑ w₂ ∈ y₀.support,
          star (x₀ w₁) * y₀ w₂ * ((if p t then haarWord hEq (w₁.reverse ++ [e t] ++ w₂) else 0 : ℝ) : ℂ) :=
      fun t => by split_ifs <;> simp
    simp_rw [hmv, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    rw [← Finset.mul_sum]; simp [Complex.ofReal_sum]
  dsimp only [haarMagicUnitary]
  rw [hterm (fun g' => G.adj g g' = true) (fun g' => (g', h)),
    hterm (fun h' => H.adj h' h = true) (fun h' => (g, h'))]
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
  congr 1; congr 1
  exact_mod_cast haarWord_adj_intertwine hEq w₁.reverse w₂ g h

/-- **Converse Mančinska–Roberson Tannaka–Krein Theorem (`planar_hom_eq_implies_quantumIso`):**
if `G` and `H` have equal homomorphism tensors on all closed planar bilabelled diagrams
`PlanarBilabelled 0 0`, then `G ≅_{qc} H` via the Haar GNS magic unitary (`0 < n`) or trivial
bijection (`n = 0`). -/
theorem planar_hom_eq_implies_quantumIso {n : Nat} {G H : SimpleGraphSpec n}
    (hEq : ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) :
    QuantumIso G H := by
  by_cases hn : n = 0
  · subst hn
    exact graphIso_implies_quantumIso
      ⟨FinBij.id 0, fun u => Fin.elim0 u⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    exact ⟨⟨HaarGNS n hpos hEq, inferInstance, inferInstance, inferInstance,
      haarGNS_nontrivial hpos hEq, haarMagicUnitary hpos hEq, haarMagicUnitary_intertwine hpos hEq⟩⟩

/-- **Mančinska–Roberson Planar Intertwiner Equivalence (`mancinska_roberson_quantum_iso_planar_hom_iff`):**
two graphs are commuting-operator quantum isomorphic `QuantumIso G H` if and only if they have
identical homomorphism counts `homCount F G = homCount F H` from every simple planar-diagram graph
`F` (and identically on all closed planar bilabelled diagrams `PlanarBilabelled 0 0`). -/
theorem mancinska_roberson_quantum_iso_planar_hom_iff {n : Nat} (G H : SimpleGraphSpec n) :
    (QuantumIso G H ↔
      ∀ D : PlanarBilabelled 0 0,
        homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0) ∧
    (QuantumIso G H ↔
      ∀ (m : Nat) (F : SimpleGraphSpec m), IsPlanarDiagramGraph F →
        homCount F G = homCount F H) := by
  have h1 : QuantumIso G H ↔ ∀ D : PlanarBilabelled 0 0,
      homTensor D G Fin.elim0 Fin.elim0 = homTensor D H Fin.elim0 Fin.elim0 :=
    ⟨quantumIso_implies_planar_hom_eq, planar_hom_eq_implies_quantumIso⟩
  exact ⟨h1, h1.trans (planar_homTensor_eq_iff_simpleGraph_hom_eq G H)⟩

end PNP.QuantumPermGroupPlanarIntertwinerCore

