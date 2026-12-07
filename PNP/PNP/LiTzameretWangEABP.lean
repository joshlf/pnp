/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.NonCommutativeFormulaIPSAndEFSim

/-!
# Transparent ZMod 2 Epsilon-ABP Compilation and Subgraph Embeddings

This module constructs the structural epsilon-ABP compiler `ltwEABP` for non-commutative formulas
over `ZMod 2`, relates its homogeneous slices `ltwToHomogSlice` to formal evaluation, and packages
exact block embeddings `EABPEmbed` for bridging compiled circuit wires back to `ltwEABP`.
-/

noncomputable section

namespace PNP.LiTzameretWang

open Classical
open scoped BigOperators
open PNP.NonCommutativeFormulaAndABP

section LTWEABP

/-- In `ZMod 2`, negation is the identity in `NCPoly (ZMod 2) n`. -/
theorem z2_ncPoly_neg_eq_self {n : Nat} (p : NCPoly (ZMod 2) n) : -p = p := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  change -(p.coeff w) = p.coeff w
  have h : ∀ a : ZMod 2, -a = a := by decide
  exact h (p.coeff w)

/-- Exact vertex count of the transparent `ZMod 2` epsilon-ABP compiled from `F`. -/
def ltwVerts {n : Nat} : NCFormula (ZMod 2) n → Nat
  | .const _ => 2
  | .var _ => 2
  | .neg f => ltwVerts f
  | .mul f g => ltwVerts f + ltwVerts g
  | .add f g => 1 + ltwVerts f + ltwVerts g + 1

/-- Every compiled `ZMod 2` `EABP` has at least `2` vertices. -/
lemma two_le_ltwVerts {n : Nat} (F : NCFormula (ZMod 2) n) : 2 ≤ ltwVerts F := by
  induction F with
  | const _ | var _ => simp [ltwVerts]
  | neg _ ih => exact ih
  | mul _ _ _ _ => simp [ltwVerts]; omega
  | add _ _ _ _ => simp [ltwVerts]; omega

/-- Linear vertex bound `ltwVerts F ≤ 2 * F.size`. -/
lemma ltwVerts_le_two_mul_size {n : Nat} (F : NCFormula (ZMod 2) n) :
    ltwVerts F ≤ 2 * F.size := by
  induction F with
  | const _ | var _ => simp [ltwVerts, NCFormula.size]
  | neg _ ih => simp [ltwVerts, NCFormula.size]; omega
  | mul _ _ _ _ => simp [ltwVerts, NCFormula.size]; omega
  | add _ _ _ _ => simp [ltwVerts, NCFormula.size]; omega

/-- Block decomposition `Fin Vf ⊕ Fin Vg` for multiplicative `EABP` composition. -/
def ltwMulBlock {Vf Vg : Nat} (u : Fin (Vf + Vg)) : Fin Vf ⊕ Fin Vg :=
  if hu : u.val < Vf then .inl ⟨u.val, hu⟩ else .inr ⟨u.val - Vf, by omega⟩

/-- `ltwMulBlock` maps left-block indices to `.inl`. -/
@[simp]
lemma ltwMulBlock_inl {Vf Vg : Nat} (a : Fin Vf) :
    ltwMulBlock (⟨a.val, by omega⟩ : Fin (Vf + Vg)) = .inl a := by
  simp [ltwMulBlock, a.isLt]

/-- `ltwMulBlock` maps right-block indices to `.inr`. -/
@[simp]
lemma ltwMulBlock_inr {Vf Vg : Nat} (b : Fin Vg) :
    ltwMulBlock (⟨Vf + b.val, by omega⟩ : Fin (Vf + Vg)) = .inr b := by
  simp only [ltwMulBlock]
  have h : ¬ (Vf + b.val < Vf) := by omega
  simp [h]

private lemma ltwMulBlock_val_inl {Vf Vg : Nat} {u : Fin (Vf + Vg)} {a : Fin Vf}
    (h : ltwMulBlock u = .inl a) : u.val = a.val := by
  by_cases hu : u.val < Vf <;> simp [ltwMulBlock, hu] at h
  cases h; rfl

private lemma ltwMulBlock_val_inr {Vf Vg : Nat} {u : Fin (Vf + Vg)} {b : Fin Vg}
    (h : ltwMulBlock u = .inr b) : u.val = Vf + b.val := by
  by_cases hu : u.val < Vf <;> simp [ltwMulBlock, hu] at h
  cases h; simp; omega

private lemma ltwMulBlock_cases {Vf Vg : Nat} (u : Fin (Vf + Vg)) :
    (∃ a : Fin Vf, u = ⟨a.val, by omega⟩) ∨ (∃ b : Fin Vg, u = ⟨Vf + b.val, by omega⟩) := by
  by_cases hu : u.val < Vf
  · exact Or.inl ⟨⟨u.val, hu⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨u.val - Vf, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Four-block tag for additive `EABP` composition `1 + Vf + Vg + 1`. -/
inductive LtwAddBlock (Vf Vg : Nat) where
  | src
  | inA (a : Fin Vf)
  | inB (b : Fin Vg)
  | snk
  deriving DecidableEq

/-- Decode a vertex of `Fin (1 + Vf + Vg + 1)` into `LtwAddBlock Vf Vg`. -/
def ltwAddBlock {Vf Vg : Nat} (u : Fin (1 + Vf + Vg + 1)) : LtwAddBlock Vf Vg :=
  if _h0 : u.val = 0 then .src
  else if hA : u.val < 1 + Vf then .inA ⟨u.val - 1, by omega⟩
  else if hB : u.val < 1 + Vf + Vg then .inB ⟨u.val - (1 + Vf), by omega⟩
  else .snk

/-- `ltwAddBlock` maps index `0` to `.src`. -/
@[simp]
lemma ltwAddBlock_src {Vf Vg : Nat} :
    ltwAddBlock (⟨0, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .src := by
  simp [ltwAddBlock]

/-- `ltwAddBlock` maps left-subformula indices to `.inA`. -/
@[simp]
lemma ltwAddBlock_inA {Vf Vg : Nat} (a : Fin Vf) :
    ltwAddBlock (⟨1 + a.val, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .inA a := by
  unfold ltwAddBlock
  dsimp only
  split_ifs with h0 hA hB <;> first | (exfalso; omega) | (congr 1; exact Fin.ext (by simp))

/-- `ltwAddBlock` maps right-subformula indices to `.inB`. -/
@[simp]
lemma ltwAddBlock_inB {Vf Vg : Nat} (b : Fin Vg) :
    ltwAddBlock (⟨1 + Vf + b.val, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .inB b := by
  unfold ltwAddBlock
  dsimp only
  split_ifs with h0 hA hB <;> first | (exfalso; omega) | (congr 1; exact Fin.ext (by simp))

/-- `ltwAddBlock` maps the terminal sink index to `.snk`. -/
@[simp]
lemma ltwAddBlock_snk {Vf Vg : Nat} :
    ltwAddBlock (⟨1 + Vf + Vg, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .snk := by
  unfold ltwAddBlock
  dsimp only
  split_ifs with h0 hA hB <;> first | (exfalso; omega) | rfl

private lemma ltwAddBlock_cases {Vf Vg : Nat} (u : Fin (1 + Vf + Vg + 1)) :
    (u = ⟨0, by omega⟩) ∨ (∃ a : Fin Vf, u = ⟨1 + a.val, by omega⟩) ∨
      (∃ b : Fin Vg, u = ⟨1 + Vf + b.val, by omega⟩) ∨ (u = ⟨1 + Vf + Vg, by omega⟩) := by
  by_cases h0 : u.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases hA : u.val < 1 + Vf
    · exact Or.inr (Or.inl ⟨⟨u.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩)
    · by_cases hB : u.val < 1 + Vf + Vg
      · exact Or.inr (Or.inr (Or.inl ⟨⟨u.val - (1 + Vf), by omega⟩, Fin.ext (by simp; omega)⟩))
      · have hsnk : u.val = 1 + Vf + Vg := by omega
        exact Or.inr (Or.inr (Or.inr (Fin.ext hsnk)))

/-- Constant-`c` `EABP` over `ZMod 2`. -/
def ltwEabpConst (n : Nat) (c : ZMod 2) : EABP (ZMod 2) n 2 where
  eps u v := if u.val = 0 ∧ v.val = 1 then c else 0
  lin _ _ _ := 0
  eps_upper u v huv := by split_ifs <;> simp_all
  lin_upper _ _ _ _ := rfl

/-- Variable-`x_i` `EABP` over `ZMod 2`. -/
def ltwEabpVar (n : Nat) (i : Fin n) : EABP (ZMod 2) n 2 where
  eps _ _ := 0
  lin j u v := if j = i ∧ u.val = 0 ∧ v.val = 1 then 1 else 0
  eps_upper _ _ _ := rfl
  lin_upper j u v huv := by split_ifs <;> simp_all

/-- Epsilon transition matrix for multiplicative `EABP` composition. -/
def ltwEabpMulEps {n Vf Vg : Nat} (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg)
    (u v : Fin (Vf + Vg)) : ZMod 2 :=
  match ltwMulBlock u, ltwMulBlock v with
  | .inl a, .inl a' => Ef.eps a a'
  | .inl a, .inr b => if a.val = Vf - 1 ∧ b.val = 0 then 1 else 0
  | .inr _, .inl _ => 0
  | .inr b, .inr b' => Eg.eps b b'

/-- Linear edge matrix for multiplicative `EABP` composition. -/
def ltwEabpMulLin {n Vf Vg : Nat} (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg)
    (i : Fin n) (u v : Fin (Vf + Vg)) : ZMod 2 :=
  match ltwMulBlock u, ltwMulBlock v with
  | .inl a, .inl a' => Ef.lin i a a'
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr b, .inr b' => Eg.lin i b b'

/-- Series product of two `ZMod 2` `EABP`s. -/
def ltwEabpMul {n Vf Vg : Nat} (_hVf : 2 ≤ Vf) (_hVg : 2 ≤ Vg)
    (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg) : EABP (ZMod 2) n (Vf + Vg) where
  eps := ltwEabpMulEps Ef Eg
  lin := ltwEabpMulLin Ef Eg
  eps_upper u v huv := by
    simp only [ltwEabpMulEps]
    cases hu : ltwMulBlock u with
    | inl a =>
      have hau := ltwMulBlock_val_inl hu
      cases hv : ltwMulBlock v with
      | inl a' =>
        have ha'v := ltwMulBlock_val_inl hv
        exact Ef.eps_upper a a' (by omega)
      | inr b =>
        have hbv := ltwMulBlock_val_inr hv
        exfalso; omega
    | inr b =>
      have hbu := ltwMulBlock_val_inr hu
      cases hv : ltwMulBlock v with
      | inl _ => rfl
      | inr b' =>
        have hb'v := ltwMulBlock_val_inr hv
        exact Eg.eps_upper b b' (by omega)
  lin_upper i u v huv := by
    simp only [ltwEabpMulLin]
    cases hu : ltwMulBlock u with
    | inl a =>
      have hau := ltwMulBlock_val_inl hu
      cases hv : ltwMulBlock v with
      | inl a' =>
        have ha'v := ltwMulBlock_val_inl hv
        exact Ef.lin_upper i a a' (by omega)
      | inr _ => rfl
    | inr b =>
      have hbu := ltwMulBlock_val_inr hu
      cases hv : ltwMulBlock v with
      | inl _ => rfl
      | inr b' =>
        have hb'v := ltwMulBlock_val_inr hv
        exact Eg.lin_upper i b b' (by omega)

/-- Epsilon transition matrix for additive `EABP` composition. -/
def ltwEabpAddEps {n Vf Vg : Nat} (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg)
    (u v : Fin (1 + Vf + Vg + 1)) : ZMod 2 :=
  match ltwAddBlock u, ltwAddBlock v with
  | .src, .inA a => if a.val = 0 then 1 else 0
  | .src, .inB b => if b.val = 0 then 1 else 0
  | .inA a, .inA a' => Ef.eps a a'
  | .inA a, .snk => if a.val = Vf - 1 then 1 else 0
  | .inB b, .inB b' => Eg.eps b b'
  | .inB b, .snk => if b.val = Vg - 1 then 1 else 0
  | _, _ => 0

/-- Linear edge matrix for additive `EABP` composition. -/
def ltwEabpAddLin {n Vf Vg : Nat} (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg)
    (i : Fin n) (u v : Fin (1 + Vf + Vg + 1)) : ZMod 2 :=
  match ltwAddBlock u, ltwAddBlock v with
  | .inA a, .inA a' => Ef.lin i a a'
  | .inB b, .inB b' => Eg.lin i b b'
  | _, _ => 0

/-- Parallel sum of two `ZMod 2` `EABP`s. -/
def ltwEabpAdd {n Vf Vg : Nat} (_hVf : 2 ≤ Vf) (_hVg : 2 ≤ Vg)
    (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg) :
    EABP (ZMod 2) n (1 + Vf + Vg + 1) where
  eps := ltwEabpAddEps Ef Eg
  lin := ltwEabpAddLin Ef Eg
  eps_upper u v huv := by
    simp only [ltwEabpAddEps]
    rcases ltwAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl <;>
    rcases ltwAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl <;>
    simp only [ltwAddBlock_src, ltwAddBlock_inA, ltwAddBlock_inB, ltwAddBlock_snk] <;>
    (try dsimp only at huv) <;>
    first
    | rfl
    | exact Ef.eps_upper _ _ (by omega)
    | exact Eg.eps_upper _ _ (by omega)
    | (exfalso; omega)
  lin_upper i u v huv := by
    simp only [ltwEabpAddLin]
    rcases ltwAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl <;>
    rcases ltwAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl <;>
    simp only [ltwAddBlock_src, ltwAddBlock_inA, ltwAddBlock_inB, ltwAddBlock_snk] <;>
    (try dsimp only at huv) <;>
    first
    | rfl
    | exact Ef.lin_upper i _ _ (by omega)
    | exact Eg.lin_upper i _ _ (by omega)

/-- Transparent `EABP` compilation of `F : NCFormula (ZMod 2) n` (`neg` is the identity
since `-1 = 1` over `ZMod 2`). -/
def ltwEABP {n : Nat} : (F : NCFormula (ZMod 2) n) → EABP (ZMod 2) n (ltwVerts F)
  | .const c => ltwEabpConst n c
  | .var i => ltwEabpVar n i
  | .neg f => ltwEABP f
  | .mul f g => ltwEabpMul (two_le_ltwVerts f) (two_le_ltwVerts g) (ltwEABP f) (ltwEABP g)
  | .add f g => ltwEabpAdd (two_le_ltwVerts f) (two_le_ltwVerts g) (ltwEABP f) (ltwEABP g)

private lemma ltwEabpConst_evalFormal (n : Nat) (c : ZMod 2) :
    (ltwEabpConst n c).evalFormal (by omega) = ncC c := by
  let E := ltwEabpConst n c
  let S : Matrix (Fin 2) (Fin 2) (NCPoly (ZMod 2) n) := Matrix.of fun u v =>
    if u = v then 1 else if u.val = 0 ∧ v.val = 1 then ncC c else 0
  have hS : (1 - E.matPoly) * S = 1 := by
    apply EABP.one_sub_mul_eq_one_of_recurrence E.matPoly_strictUpper S
    · intro u; simp [S]
    · intro u v huv
      have hne : u ≠ v := fun h => by subst h; omega
      simp [S, hne]; omega
    · intro u v huv
      have hu0 : u.val = 0 := by omega
      have hv1 : v.val = 1 := by omega
      have hne : u ≠ v := fun h => by subst h; omega
      rw [Fin.sum_univ_two]
      have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
      rw [hu_eq, hv_eq]
      have h00 : E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := E.matPoly_strictUpper _ _ (by simp)
      have h01 : E.matPoly ⟨0, by omega⟩ ⟨1, by omega⟩ = ncC c := by
        simp [E, ltwEabpConst, EABP.matPoly, ncC]
      have hS11 : S ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [S]
      change S ⟨0, by omega⟩ ⟨1, by omega⟩ =
          E.matPoly ⟨0, by omega⟩ 0 * S 0 ⟨1, by omega⟩ + E.matPoly ⟨0, by omega⟩ 1 * S 1 ⟨1, by omega⟩
      have hz0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
      have ho1 : (1 : Fin 2) = ⟨1, by omega⟩ := rfl
      rw [hz0, ho1, h00, zero_mul, zero_add, h01, hS11, mul_one]
      simp [S]
  have hinv := (EABP.eq_invSeries_of_one_sub_mul E.matPoly_strictUpper hS).symm
  show (EABP.invSeries E.matPoly) ⟨0, by omega⟩ ⟨2 - 1, by omega⟩ = ncC c
  rw [hinv]; simp [S]

private lemma ltwEabpVar_evalFormal (n : Nat) (i : Fin n) :
    (ltwEabpVar n i).evalFormal (by omega) = (ncX i : NCPoly (ZMod 2) n) := by
  let E := ltwEabpVar n i
  let S : Matrix (Fin 2) (Fin 2) (NCPoly (ZMod 2) n) := Matrix.of fun u v =>
    if u = v then 1 else if u.val = 0 ∧ v.val = 1 then (ncX i : NCPoly (ZMod 2) n) else 0
  have hS : (1 - E.matPoly) * S = 1 := by
    apply EABP.one_sub_mul_eq_one_of_recurrence E.matPoly_strictUpper S
    · intro u; simp [S]
    · intro u v huv
      have hne : u ≠ v := fun h => by subst h; omega
      simp [S, hne]; omega
    · intro u v huv
      have hu0 : u.val = 0 := by omega
      have hv1 : v.val = 1 := by omega
      have hne : u ≠ v := fun h => by subst h; omega
      have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
      have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
      rw [Fin.sum_univ_two, hu_eq, hv_eq]
      have h00 : E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := E.matPoly_strictUpper _ _ (by simp)
      have h01 : E.matPoly ⟨0, by omega⟩ ⟨1, by omega⟩ = ncX i := by
        simp only [EABP.matPoly, Matrix.of_apply, E, ltwEabpVar]
        rw [map_zero, zero_add, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hS11 : S ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [S]
      have hz0 : (0 : Fin 2) = ⟨0, by omega⟩ := rfl
      have ho1 : (1 : Fin 2) = ⟨1, by omega⟩ := rfl
      change S ⟨0, by omega⟩ ⟨1, by omega⟩ =
          E.matPoly ⟨0, by omega⟩ 0 * S 0 ⟨1, by omega⟩ + E.matPoly ⟨0, by omega⟩ 1 * S 1 ⟨1, by omega⟩
      rw [hz0, ho1, h00, zero_mul, zero_add, h01, hS11, mul_one]
      simp [S]
  have hinv := (EABP.eq_invSeries_of_one_sub_mul E.matPoly_strictUpper hS).symm
  show (EABP.invSeries E.matPoly) ⟨0, by omega⟩ ⟨2 - 1, by omega⟩ = ncX i
  rw [hinv]; simp [S]

private lemma ltw_fin_sum_add_split {α : Type*} [AddCommMonoid α] {a b : Nat} (f : Fin (a + b) → α) :
    (∑ w : Fin (a + b), f w) =
      (∑ u : Fin a, f ⟨u.val, by omega⟩) + (∑ v : Fin b, f ⟨a + v.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.castAdd, Fin.castLE, Fin.natAdd]

private lemma ltw_fin_sum_four_split {α : Type*} [AddCommMonoid α] {Vf Vg : Nat}
    (f : Fin (1 + Vf + Vg + 1) → α) :
    (∑ w : Fin (1 + Vf + Vg + 1), f w) =
      f ⟨0, by omega⟩ + (∑ a : Fin Vf, f ⟨1 + a.val, by omega⟩) +
        (∑ b : Fin Vg, f ⟨1 + Vf + b.val, by omega⟩) + f ⟨1 + Vf + Vg, by omega⟩ := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.sum_univ_one, Fin.castAdd, Fin.castLE, Fin.natAdd, Fin.val_zero, Nat.add_zero]

private def ltwEabpMulInv {n Vf Vg : Nat}
    (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg) (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg)
    (u v : Fin (Vf + Vg)) : NCPoly (ZMod 2) n :=
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  match ltwMulBlock u, ltwMulBlock v with
  | .inl a, .inl a' => Sf a a'
  | .inl a, .inr b => Sf a ⟨Vf - 1, by omega⟩ * Sg ⟨0, by omega⟩ b
  | .inr _, .inl _ => 0
  | .inr b, .inr b' => Sg b b'

private lemma ltwEabpMul_evalFormal {n Vf Vg : Nat}
    (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg) (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg) :
    (ltwEabpMul hVf hVg Ef Eg).evalFormal (by omega) =
      Ef.evalFormal hVf * Eg.evalFormal hVg := by
  let E := ltwEabpMul hVf hVg Ef Eg
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  let S : Matrix (Fin (Vf + Vg)) (Fin (Vf + Vg)) (NCPoly (ZMod 2) n) :=
    Matrix.of (ltwEabpMulInv Ef Eg hVf hVg)
  have hSf_inv := EABP.one_sub_mul_invSeries Ef.matPoly_strictUpper
  have hSg_inv := EABP.one_sub_mul_invSeries Eg.matPoly_strictUpper
  have hSf_rec : ∀ u v : Fin Vf,
      Sf u v = (if u = v then 1 else 0) + ∑ w : Fin Vf, Ef.matPoly u w * Sf w v := by
    intro u v
    have h := congrFun (congrFun hSf_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sf u v - (if u = v then 1 else 0) = _ from by rw [← h]; abel)
  have hSg_rec : ∀ u v : Fin Vg,
      Sg u v = (if u = v then 1 else 0) + ∑ w : Fin Vg, Eg.matPoly u w * Sg w v := by
    intro u v
    have h := congrFun (congrFun hSg_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sg u v - (if u = v then 1 else 0) = _ from by rw [← h]; abel)
  have hmat_AA : ∀ a w : Fin Vf, E.matPoly ⟨a.val, by omega⟩ ⟨w.val, by omega⟩ = Ef.matPoly a w := by
    intro a w; simp [E, ltwEabpMul, ltwEabpMulEps, ltwEabpMulLin, EABP.matPoly]
  have hmat_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      E.matPoly ⟨a.val, by omega⟩ ⟨Vf + b.val, by omega⟩ =
        if a.val = Vf - 1 ∧ b.val = 0 then 1 else 0 := by
    intro a b
    simp only [E, ltwEabpMul, ltwEabpMulEps, ltwEabpMulLin, EABP.matPoly, Matrix.of_apply,
      ltwMulBlock_inl, ltwMulBlock_inr, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      E.matPoly ⟨Vf + b.val, by omega⟩ ⟨a.val, by omega⟩ = 0 := by
    intro b a; simp [E, ltwEabpMul, ltwEabpMulEps, ltwEabpMulLin, EABP.matPoly]
  have hmat_BB : ∀ b w : Fin Vg,
      E.matPoly ⟨Vf + b.val, by omega⟩ ⟨Vf + w.val, by omega⟩ = Eg.matPoly b w := by
    intro b w; simp [E, ltwEabpMul, ltwEabpMulEps, ltwEabpMulLin, EABP.matPoly]
  have hS_AA : ∀ a a' : Fin Vf, S ⟨a.val, by omega⟩ ⟨a'.val, by omega⟩ = Sf a a' := by
    intro a a'; simp only [S, Matrix.of_apply, ltwEabpMulInv, Sf, ltwMulBlock_inl]
  have hS_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      S ⟨a.val, by omega⟩ ⟨Vf + b.val, by omega⟩ = Sf a ⟨Vf - 1, by omega⟩ * Sg ⟨0, by omega⟩ b := by
    intro a b; simp only [S, Matrix.of_apply, ltwEabpMulInv, Sf, Sg, ltwMulBlock_inl, ltwMulBlock_inr]
  have hS_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      S ⟨Vf + b.val, by omega⟩ ⟨a.val, by omega⟩ = 0 := by
    intro b a; simp only [S, Matrix.of_apply, ltwEabpMulInv, ltwMulBlock_inr, ltwMulBlock_inl]
  have hS_BB : ∀ b b' : Fin Vg,
      S ⟨Vf + b.val, by omega⟩ ⟨Vf + b'.val, by omega⟩ = Sg b b' := by
    intro b b'; simp only [S, Matrix.of_apply, ltwEabpMulInv, Sg, ltwMulBlock_inr]
  have hS_mul : (1 - E.matPoly) * S = 1 := by
    apply EABP.one_sub_mul_eq_one_of_recurrence E.matPoly_strictUpper S
    · intro u
      rcases ltwMulBlock_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [hS_AA]; exact EABP.invSeries_diag Ef.matPoly_strictUpper a
      · rw [hS_BB]; exact EABP.invSeries_diag Eg.matPoly_strictUpper b
    · intro u v huv
      rcases ltwMulBlock_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases ltwMulBlock_cases v with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · rw [hS_AA]; exact EABP.invSeries_eq_zero_of_lt Ef.matPoly_strictUpper (by simp at huv; omega)
      · exfalso; simp at huv; omega
      · exact hS_BA b a'
      · rw [hS_BB]; exact EABP.invSeries_eq_zero_of_lt Eg.matPoly_strictUpper (by simp at huv; omega)
    · intro u v huv
      rw [ltw_fin_sum_add_split]
      rcases ltwMulBlock_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases ltwMulBlock_cases v with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · have hB0 : (∑ b : Fin Vg, E.matPoly ⟨a.val, by omega⟩ ⟨Vf + b.val, by omega⟩ *
            S ⟨Vf + b.val, by omega⟩ ⟨a'.val, by omega⟩) = 0 := by
          apply Finset.sum_eq_zero; intro b _
          rw [hS_BA, mul_zero]
        rw [hB0, add_zero, hS_AA]
        simp_rw [hmat_AA, hS_AA]
        have hne : a ≠ a' := fun h => by subst h; simp at huv
        simpa [hne] using hSf_rec a a'
      · have hA : ∑ w : Fin Vf, E.matPoly ⟨a.val, by omega⟩ ⟨w.val, by omega⟩ *
            S ⟨w.val, by omega⟩ ⟨Vf + b'.val, by omega⟩ =
            (∑ w : Fin Vf, Ef.matPoly a w * Sf w ⟨Vf - 1, by omega⟩) * Sg ⟨0, by omega⟩ b' := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hmat_AA, hS_AB, mul_assoc]
        have hB : ∑ w : Fin Vg, E.matPoly ⟨a.val, by omega⟩ ⟨Vf + w.val, by omega⟩ *
            S ⟨Vf + w.val, by omega⟩ ⟨Vf + b'.val, by omega⟩ =
            (if a.val = Vf - 1 then 1 else 0) * Sg ⟨0, by omega⟩ b' := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [hmat_AB, hS_BB]; simp
          · intro w _ hw0
            have hne : w.val ≠ 0 := fun h => hw0 (Fin.ext h)
            rw [hmat_AB, ite_eq_right_iff.mpr (fun h => (hne h.2).elim), zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hS_AB, hA, hB, ← add_mul]
        congr 1
        have hrec := hSf_rec a ⟨Vf - 1, by omega⟩
        by_cases ha : a = ⟨Vf - 1, by omega⟩
        · have hval : a.val = Vf - 1 := congrArg Fin.val ha
          simp only [hval, ↓reduceIte, add_comm]
          simpa [ha] using hrec
        · have hval : a.val ≠ Vf - 1 := fun h => ha (Fin.ext h)
          simp only [hval, ↓reduceIte, add_zero]
          simpa [ha] using hrec
      · exfalso; simp at huv; omega
      · have hA0 : (∑ w : Fin Vf, E.matPoly ⟨Vf + b.val, by omega⟩ ⟨w.val, by omega⟩ *
            S ⟨w.val, by omega⟩ ⟨Vf + b'.val, by omega⟩) = 0 := by
          apply Finset.sum_eq_zero; intro w _
          rw [hmat_BA, zero_mul]
        rw [hA0, zero_add, hS_BB]
        simp_rw [hmat_BB, hS_BB]
        have hne : b ≠ b' := fun h => by subst h; simp at huv
        simpa [hne] using hSg_rec b b'
  have hinv := (EABP.eq_invSeries_of_one_sub_mul E.matPoly_strictUpper hS_mul).symm
  show (EABP.invSeries E.matPoly) ⟨0, by omega⟩ ⟨Vf + Vg - 1, by omega⟩ =
      Ef.evalFormal hVf * Eg.evalFormal hVg
  rw [hinv]
  have h0 : (⟨0, by omega⟩ : Fin (Vf + Vg)) = ⟨(⟨0, by omega⟩ : Fin Vf).val, by omega⟩ := rfl
  have h1 : (⟨Vf + Vg - 1, by omega⟩ : Fin (Vf + Vg)) =
      ⟨Vf + (⟨Vg - 1, by omega⟩ : Fin Vg).val, by dsimp only; omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [h0, h1, hS_AB]
  rfl

private def ltwEabpAddInv {n Vf Vg : Nat}
    (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg) (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg)
    (u v : Fin (1 + Vf + Vg + 1)) : NCPoly (ZMod 2) n :=
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  match ltwAddBlock u, ltwAddBlock v with
  | .src, .src => 1
  | .src, .inA a => Sf ⟨0, by omega⟩ a
  | .src, .inB b => Sg ⟨0, by omega⟩ b
  | .src, .snk => Sf ⟨0, by omega⟩ ⟨Vf - 1, by omega⟩ + Sg ⟨0, by omega⟩ ⟨Vg - 1, by omega⟩
  | .inA a, .inA a' => Sf a a'
  | .inA a, .snk => Sf a ⟨Vf - 1, by omega⟩
  | .inB b, .inB b' => Sg b b'
  | .inB b, .snk => Sg b ⟨Vg - 1, by omega⟩
  | .snk, .snk => 1
  | _, _ => 0

private lemma ltwEabpAdd_evalFormal {n Vf Vg : Nat}
    (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg) (Ef : EABP (ZMod 2) n Vf) (Eg : EABP (ZMod 2) n Vg) :
    (ltwEabpAdd hVf hVg Ef Eg).evalFormal (by omega) =
      Ef.evalFormal hVf + Eg.evalFormal hVg := by
  let E := ltwEabpAdd hVf hVg Ef Eg
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  let S : Matrix (Fin (1 + Vf + Vg + 1)) (Fin (1 + Vf + Vg + 1)) (NCPoly (ZMod 2) n) :=
    Matrix.of (ltwEabpAddInv Ef Eg hVf hVg)
  have hSf_inv := EABP.one_sub_mul_invSeries Ef.matPoly_strictUpper
  have hSg_inv := EABP.one_sub_mul_invSeries Eg.matPoly_strictUpper
  have hSf_rec : ∀ u v : Fin Vf,
      Sf u v = (if u = v then 1 else 0) + ∑ w : Fin Vf, Ef.matPoly u w * Sf w v := by
    intro u v
    have h := congrFun (congrFun hSf_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sf u v - (if u = v then 1 else 0) = _ from by rw [← h]; abel)
  have hSg_rec : ∀ u v : Fin Vg,
      Sg u v = (if u = v then 1 else 0) + ∑ w : Fin Vg, Eg.matPoly u w * Sg w v := by
    intro u v
    have h := congrFun (congrFun hSg_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sg u v - (if u = v then 1 else 0) = _ from by rw [← h]; abel)
  have hmat_00 : E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := E.matPoly_strictUpper _ _ (by simp)
  have hmat_0snk : E.matPoly ⟨0, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = 0 := by
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_src, ltwAddBlock_snk, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hmat_0A : ∀ a : Fin Vf,
      E.matPoly ⟨0, by omega⟩ ⟨1 + a.val, by omega⟩ = if a.val = 0 then 1 else 0 := by
    intro a
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_src, ltwAddBlock_inA, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_0B : ∀ b : Fin Vg,
      E.matPoly ⟨0, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = if b.val = 0 then 1 else 0 := by
    intro b
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_src, ltwAddBlock_inB, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_AA : ∀ a a' : Fin Vf,
      E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + a'.val, by omega⟩ = Ef.matPoly a a' := by
    intro a a'
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_inA]
  have hmat_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = 0 := by
    intro a b
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_inA, ltwAddBlock_inB, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hmat_Asnk : ∀ a : Fin Vf,
      E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = if a.val = Vf - 1 then 1 else 0 := by
    intro a
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_inA, ltwAddBlock_snk, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨1 + a.val, by omega⟩ = 0 := by
    intro b a
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_inB, ltwAddBlock_inA, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hmat_BB : ∀ b b' : Fin Vg,
      E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + b'.val, by omega⟩ = Eg.matPoly b b' := by
    intro b b'
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_inB]
  have hmat_Bsnk : ∀ b : Fin Vg,
      E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = if b.val = Vg - 1 then 1 else 0 := by
    intro b
    simp only [E, ltwEabpAdd, ltwEabpAddEps, ltwEabpAddLin, EABP.matPoly, Matrix.of_apply,
      ltwAddBlock_inB, ltwAddBlock_snk, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hS_00 : S ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_src]
  have hS_0A : ∀ a : Fin Vf, S ⟨0, by omega⟩ ⟨1 + a.val, by omega⟩ = Sf ⟨0, by omega⟩ a := by
    intro a; simp only [S, Matrix.of_apply, ltwEabpAddInv, Sf, ltwAddBlock_src, ltwAddBlock_inA]
  have hS_0B : ∀ b : Fin Vg, S ⟨0, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = Sg ⟨0, by omega⟩ b := by
    intro b; simp only [S, Matrix.of_apply, ltwEabpAddInv, Sg, ltwAddBlock_src, ltwAddBlock_inB]
  have hS_0snk : S ⟨0, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ =
      Sf ⟨0, by omega⟩ ⟨Vf - 1, by omega⟩ + Sg ⟨0, by omega⟩ ⟨Vg - 1, by omega⟩ := by
    simp only [S, Matrix.of_apply, ltwEabpAddInv, Sf, Sg, ltwAddBlock_src, ltwAddBlock_snk]
  have hS_A0 : ∀ a : Fin Vf, S ⟨1 + a.val, by omega⟩ ⟨0, by omega⟩ = 0 := by
    intro a; simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_inA, ltwAddBlock_src]
  have hS_AA : ∀ a a' : Fin Vf, S ⟨1 + a.val, by omega⟩ ⟨1 + a'.val, by omega⟩ = Sf a a' := by
    intro a a'; simp only [S, Matrix.of_apply, ltwEabpAddInv, Sf, ltwAddBlock_inA]
  have hS_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      S ⟨1 + a.val, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = 0 := by
    intro a b; simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_inA, ltwAddBlock_inB]
  have hS_Asnk : ∀ a : Fin Vf,
      S ⟨1 + a.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = Sf a ⟨Vf - 1, by omega⟩ := by
    intro a; simp only [S, Matrix.of_apply, ltwEabpAddInv, Sf, ltwAddBlock_inA, ltwAddBlock_snk]
  have hS_B0 : ∀ b : Fin Vg, S ⟨1 + Vf + b.val, by omega⟩ ⟨0, by omega⟩ = 0 := by
    intro b; simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_inB, ltwAddBlock_src]
  have hS_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      S ⟨1 + Vf + b.val, by omega⟩ ⟨1 + a.val, by omega⟩ = 0 := by
    intro b a; simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_inB, ltwAddBlock_inA]
  have hS_BB : ∀ b b' : Fin Vg,
      S ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + b'.val, by omega⟩ = Sg b b' := by
    intro b b'; simp only [S, Matrix.of_apply, ltwEabpAddInv, Sg, ltwAddBlock_inB]
  have hS_Bsnk : ∀ b : Fin Vg,
      S ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = Sg b ⟨Vg - 1, by omega⟩ := by
    intro b; simp only [S, Matrix.of_apply, ltwEabpAddInv, Sg, ltwAddBlock_inB, ltwAddBlock_snk]
  have hS_snk0 : S ⟨1 + Vf + Vg, by omega⟩ ⟨0, by omega⟩ = 0 := by
    simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_snk, ltwAddBlock_src]
  have hS_snkA : ∀ a : Fin Vf, S ⟨1 + Vf + Vg, by omega⟩ ⟨1 + a.val, by omega⟩ = 0 := by
    intro a; simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_snk, ltwAddBlock_inA]
  have hS_snkB : ∀ b : Fin Vg, S ⟨1 + Vf + Vg, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = 0 := by
    intro b; simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_snk, ltwAddBlock_inB]
  have hS_snksnk : S ⟨1 + Vf + Vg, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = 1 := by
    simp only [S, Matrix.of_apply, ltwEabpAddInv, ltwAddBlock_snk]
  have hS_mul : (1 - E.matPoly) * S = 1 := by
    apply EABP.one_sub_mul_eq_one_of_recurrence E.matPoly_strictUpper S
    · intro u
      rcases ltwAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
      · exact hS_00
      · rw [hS_AA]; exact EABP.invSeries_diag Ef.matPoly_strictUpper a
      · rw [hS_BB]; exact EABP.invSeries_diag Eg.matPoly_strictUpper b
      · exact hS_snksnk
    · intro u v huv
      rcases ltwAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl <;>
      rcases ltwAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
      · simp at huv
      · simp at huv
      · simp at huv
      · simp at huv
      · exact hS_A0 a
      · rw [hS_AA]; exact EABP.invSeries_eq_zero_of_lt Ef.matPoly_strictUpper (by simp at huv; omega)
      · exfalso; simp at huv; omega
      · exfalso; simp at huv; omega
      · exact hS_B0 b
      · exact hS_BA b a'
      · rw [hS_BB]; exact EABP.invSeries_eq_zero_of_lt Eg.matPoly_strictUpper (by simp at huv; omega)
      · exfalso; simp at huv; omega
      · exact hS_snk0
      · exact hS_snkA a'
      · exact hS_snkB b'
      · simp at huv
    · intro u v huv
      rw [ltw_fin_sum_four_split]
      rcases ltwAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
      · have h0_z : E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ * S ⟨0, by omega⟩ v = 0 := by
          rw [hmat_00, zero_mul]
        have hsnk_z : E.matPoly ⟨0, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ *
            S ⟨1 + Vf + Vg, by omega⟩ v = 0 := by
          rw [hmat_0snk, zero_mul]
        have hA_t : (∑ a : Fin Vf, E.matPoly ⟨0, by omega⟩ ⟨1 + a.val, by omega⟩ *
            S ⟨1 + a.val, by omega⟩ v) = S ⟨1 + 0, by omega⟩ v := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [hmat_0A]; simp
          · intro a _ ha0
            have hne : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
            rw [hmat_0A, ite_eq_right_iff.mpr (fun h => (hne h).elim), zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hB_t : (∑ b : Fin Vg, E.matPoly ⟨0, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ *
            S ⟨1 + Vf + b.val, by omega⟩ v) = S ⟨1 + Vf + 0, by omega⟩ v := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [hmat_0B]; simp
          · intro b _ hb0
            have hne : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
            rw [hmat_0B, ite_eq_right_iff.mpr (fun h => (hne h).elim), zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h0_z, zero_add, hA_t, hB_t, hsnk_z, add_zero]
        have hA0_eq : (⟨1 + 0, by omega⟩ : Fin (1 + Vf + Vg + 1)) =
            ⟨1 + (⟨0, by omega⟩ : Fin Vf).val, by dsimp only; omega⟩ := rfl
        have hB0_eq : (⟨1 + Vf + 0, by omega⟩ : Fin (1 + Vf + Vg + 1)) =
            ⟨1 + Vf + (⟨0, by omega⟩ : Fin Vg).val, by dsimp only; omega⟩ := rfl
        rw [hA0_eq, hB0_eq]
        rcases ltwAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
        · simp at huv
        · rw [hS_0A, hS_AA, hS_BA, add_zero]
        · rw [hS_0B, hS_AB, hS_BB, zero_add]
        · rw [hS_0snk, hS_Asnk, hS_Bsnk]
      · have h0_z : E.matPoly ⟨1 + a.val, by omega⟩ ⟨0, by omega⟩ * S ⟨0, by omega⟩ v = 0 := by
          rw [E.matPoly_strictUpper _ _ (by simp), zero_mul]
        have hB_z : (∑ b : Fin Vg, E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ *
            S ⟨1 + Vf + b.val, by omega⟩ v) = 0 := by
          apply Finset.sum_eq_zero; intro b _
          rw [hmat_AB a b, zero_mul]
        rw [h0_z, zero_add, hB_z, add_zero]
        rcases ltwAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
        · simp at huv
        · rw [hS_snkA, mul_zero, add_zero, hS_AA]
          simp_rw [hmat_AA, hS_AA]
          have hne : a ≠ a' := fun h => by subst h; simp at huv
          simpa [hne] using hSf_rec a a'
        · have hA_zero : (∑ w : Fin Vf, E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + w.val, by omega⟩ *
              S ⟨1 + w.val, by omega⟩ ⟨1 + Vf + b'.val, by omega⟩) = 0 := by
            apply Finset.sum_eq_zero; intro w _
            rw [hS_AB, mul_zero]
          rw [hS_AB, hA_zero, zero_add, hS_snkB, mul_zero]
        · rw [hS_Asnk, hmat_Asnk, hS_snksnk, mul_one]
          have hA_eq : (∑ w : Fin Vf, E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + w.val, by omega⟩ *
              S ⟨1 + w.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩) =
              ∑ w : Fin Vf, Ef.matPoly a w * Sf w ⟨Vf - 1, by omega⟩ := by
            refine Finset.sum_congr rfl fun w _ => by rw [hmat_AA, hS_Asnk]
          rw [hA_eq]
          have hrec := hSf_rec a ⟨Vf - 1, by omega⟩
          by_cases ha_last : a = ⟨Vf - 1, by omega⟩
          · have hval : a.val = Vf - 1 := congrArg Fin.val ha_last
            simp only [hval, ↓reduceIte, add_comm]
            simpa [ha_last] using hrec
          · have hval : a.val ≠ Vf - 1 := fun h => ha_last (Fin.ext h)
            simp only [hval, ↓reduceIte, add_zero]
            simpa [ha_last] using hrec
      · have h0_z : E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨0, by omega⟩ *
            S ⟨0, by omega⟩ v = 0 := by
          rw [E.matPoly_strictUpper _ _ (by simp), zero_mul]
        have hA_z : (∑ a : Fin Vf, E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨1 + a.val, by omega⟩ *
            S ⟨1 + a.val, by omega⟩ v) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          rw [hmat_BA b a, zero_mul]
        rw [h0_z, zero_add, hA_z, zero_add]
        rcases ltwAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
        · simp at huv
        · simp at huv; omega
        · rw [hS_snkB, mul_zero, add_zero, hS_BB]
          simp_rw [hmat_BB, hS_BB]
          have hne : b ≠ b' := fun h => by subst h; simp at huv
          simpa [hne] using hSg_rec b b'
        · rw [hS_Bsnk, hmat_Bsnk, hS_snksnk, mul_one]
          have hB_eq : (∑ w : Fin Vg, E.matPoly ⟨1 + Vf + b.val, by omega⟩
              ⟨1 + Vf + w.val, by omega⟩ * S ⟨1 + Vf + w.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩) =
              ∑ w : Fin Vg, Eg.matPoly b w * Sg w ⟨Vg - 1, by omega⟩ := by
            refine Finset.sum_congr rfl fun w _ => by rw [hmat_BB, hS_Bsnk]
          rw [hB_eq]
          have hrec := hSg_rec b ⟨Vg - 1, by omega⟩
          by_cases hb_last : b = ⟨Vg - 1, by omega⟩
          · have hval : b.val = Vg - 1 := congrArg Fin.val hb_last
            simp only [hval, ↓reduceIte, add_comm]
            simpa [hb_last] using hrec
          · have hval : b.val ≠ Vg - 1 := fun h => hb_last (Fin.ext h)
            simp only [hval, ↓reduceIte, add_zero]
            simpa [hb_last] using hrec
      · simp at huv; omega
  have hinv := (EABP.eq_invSeries_of_one_sub_mul E.matPoly_strictUpper hS_mul).symm
  show (EABP.invSeries E.matPoly) ⟨0, by omega⟩ ⟨1 + Vf + Vg + 1 - 1, by omega⟩ =
      Ef.evalFormal hVf + Eg.evalFormal hVg
  rw [hinv]
  exact hS_0snk

/-- Formal semantics of `ltwEABP`: `(ltwEABP F).evalFormal = F.evalFormal`. -/
theorem evalFormal_ltwEABP {n : Nat} (F : NCFormula (ZMod 2) n) :
    (ltwEABP F).evalFormal (two_le_ltwVerts F) = F.evalFormal := by
  induction F with
  | const c => exact ltwEabpConst_evalFormal n c
  | var i => exact ltwEabpVar_evalFormal n i
  | neg f ih =>
    change (ltwEABP f).evalFormal (two_le_ltwVerts f) = -f.evalFormal
    rw [ih, z2_ncPoly_neg_eq_self]
  | mul f g ihf ihg =>
    exact (ltwEabpMul_evalFormal (two_le_ltwVerts f) (two_le_ltwVerts g)
      (ltwEABP f) (ltwEABP g)).trans (by rw [ihf, ihg]; rfl)
  | add f g ihf ihg =>
    exact (ltwEabpAdd_evalFormal (two_le_ltwVerts f) (two_le_ltwVerts g)
      (ltwEABP f) (ltwEABP g)).trans (by rw [ihf, ihg]; rfl)

/-- Homogeneous degree-`k` `NCABP` slice of `ltwEABP F`. -/
def ltwToHomogSlice {n : Nat} (F : NCFormula (ZMod 2) n) (k : Nat) :
    HomogNCABP (ZMod 2) n k (ltwVerts F) :=
  (ltwEABP F).toHomogSlice (two_le_ltwVerts F) k

/-- If `F.evalFormal = 0`, every homogeneous slice `k < ltwVerts F` is formally zero. -/
theorem evalFormal_ltwToHomogSlice_eq_zero {n : Nat} (F : NCFormula (ZMod 2) n)
    (hF : F.evalFormal = 0) (k : Nat) (hk : k < ltwVerts F) :
    (ltwToHomogSlice F k).evalFormal = 0 := by
  have hsum := (ltwEABP F).evalFormal_toHomogSlice_sum (two_le_ltwVerts F)
  rw [evalFormal_ltwEABP F, hF] at hsum
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  change (ltwToHomogSlice F k).evalFormal.coeff w = (0 : NCPoly (ZMod 2) n).coeff w
  simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hw : w.length = k
  · have hc := congrArg (fun p : NCPoly (ZMod 2) n => p.coeff w) hsum
    rw [coeff_finset_sum] at hc
    have hsing : (∑ j ∈ Finset.range (ltwVerts F),
          ((ltwEABP F).toHomogSlice (two_le_ltwVerts F) j).evalFormal.coeff w) =
        (ltwToHomogSlice F k).evalFormal.coeff w :=
      Finset.sum_eq_single k
        (fun j _ hjk =>
          HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ltwToHomogSlice F j) w
            (by rw [hw]; exact Ne.symm hjk))
        (fun hmem => absurd (Finset.mem_range.mpr hk) hmem)
    rw [hsing] at hc
    exact hc
  · exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ltwToHomogSlice F k) w hw

/-- Embedding predicate witnessing that subformula `G`'s `ltwEABP` sits cleanly at `[off, off + ltwVerts G)`
inside `E_top : EABP (ZMod 2) n V_top` with zero incoming edges from outside `G` into `0 < v'`. -/
structure EABPEmbed {n V_top : Nat} (E_top : EABP (ZMod 2) n V_top)
    (G : NCFormula (ZMod 2) n) (off : Nat) (hOff : off + ltwVerts G ≤ V_top) : Prop where
  outsideZero : ∀ (u : Fin V_top) (v' : Fin (ltwVerts G)), 0 < v'.val →
    (u.val < off ∨ off + ltwVerts G ≤ u.val) →
    E_top.eps u ⟨off + v'.val, by omega⟩ = 0 ∧
      ∀ i : Fin n, E_top.lin i u ⟨off + v'.val, by omega⟩ = 0
  epsInside : ∀ u' v' : Fin (ltwVerts G),
    E_top.eps ⟨off + u'.val, by omega⟩ ⟨off + v'.val, by omega⟩ = (ltwEABP G).eps u' v'
  linInside : ∀ (i : Fin n) (u' v' : Fin (ltwVerts G)),
    E_top.lin i ⟨off + u'.val, by omega⟩ ⟨off + v'.val, by omega⟩ = (ltwEABP G).lin i u' v'

/-- Root embedding of `F` at offset `0`. -/
lemma eabpEmbed_root {n : Nat} (F : NCFormula (ZMod 2) n) :
    EABPEmbed (ltwEABP F) F 0 (by omega) where
  outsideZero u _ _ hu := by omega
  epsInside u' v' := by simp
  linInside i u' v' := by simp

/-- Transfer `EABPEmbed` down to `.neg f`. -/
lemma eabpEmbed_neg {n V_top : Nat} {E_top : EABP (ZMod 2) n V_top}
    {f : NCFormula (ZMod 2) n} {off : Nat} {hOff : off + ltwVerts (.neg f) ≤ V_top}
    (h : EABPEmbed E_top (.neg f) off hOff) :
    EABPEmbed E_top f off (by simpa [ltwVerts] using hOff) where
  outsideZero u v' hv hu := h.outsideZero u v' hv (by simpa [ltwVerts] using hu)
  epsInside u' v' := h.epsInside u' v'
  linInside i u' v' := h.linInside i u' v'

/-- Transfer `EABPEmbed` to the left child `f` of `.mul f g`. -/
lemma eabpEmbed_mul_left {n V_top : Nat} {E_top : EABP (ZMod 2) n V_top}
    {f g : NCFormula (ZMod 2) n} {off : Nat} {hOff : off + ltwVerts (.mul f g) ≤ V_top}
    (h : EABPEmbed E_top (.mul f g) off hOff) :
    EABPEmbed E_top f off (by simp only [ltwVerts] at hOff; omega) where
  outsideZero u v' hv hu := by
    have hv' : (⟨v'.val, by simp only [ltwVerts]; omega⟩ : Fin (ltwVerts (.mul f g))).val > 0 := hv
    rcases hu with huL | huR
    · exact h.outsideZero u ⟨v'.val, by simp only [ltwVerts]; omega⟩ hv' (Or.inl huL)
    · by_cases huIn : u.val < off + ltwVerts (.mul f g)
      · exact ⟨E_top.eps_upper u ⟨off + v'.val, by omega⟩ (by dsimp only; omega),
          fun i => E_top.lin_upper i u ⟨off + v'.val, by omega⟩ (by dsimp only; omega)⟩
      · exact h.outsideZero u ⟨v'.val, by simp only [ltwVerts]; omega⟩ hv' (Or.inr (by omega))
  epsInside u' v' := by
    have he := h.epsInside ⟨u'.val, by simp only [ltwVerts]; omega⟩
      ⟨v'.val, by simp only [ltwVerts]; omega⟩
    dsimp only [ltwVerts] at he
    rw [he]
    simp only [ltwEABP, ltwEabpMul, ltwEabpMulEps, ltwMulBlock_inl]
  linInside i u' v' := by
    have hl := h.linInside i ⟨u'.val, by simp only [ltwVerts]; omega⟩
      ⟨v'.val, by simp only [ltwVerts]; omega⟩
    dsimp only [ltwVerts] at hl
    rw [hl]
    simp only [ltwEABP, ltwEabpMul, ltwEabpMulLin, ltwMulBlock_inl]

/-- Transfer `EABPEmbed` to the right child `g` of `.mul f g`. -/
lemma eabpEmbed_mul_right {n V_top : Nat} {E_top : EABP (ZMod 2) n V_top}
    {f g : NCFormula (ZMod 2) n} {off : Nat} {hOff : off + ltwVerts (.mul f g) ≤ V_top}
    (h : EABPEmbed E_top (.mul f g) off hOff) :
    EABPEmbed E_top g (off + ltwVerts f) (by simp only [ltwVerts] at hOff; omega) where
  outsideZero u v' hv hu := by
    simp only [ltwVerts] at hOff
    let Vf := ltwVerts f
    let vg : Fin (ltwVerts (.mul f g)) := ⟨Vf + v'.val, by simp only [ltwVerts]; omega⟩
    have hvg_pos : 0 < vg.val := by simp [vg]; omega
    have hTargetEq : (⟨(off + Vf) + v'.val, by omega⟩ : Fin V_top) =
        ⟨off + vg.val, by dsimp only [vg]; omega⟩ := Fin.ext (by dsimp only [vg]; omega)
    rcases hu with huL | huR
    · by_cases huB : u.val < off
      · rw [hTargetEq]
        exact h.outsideZero u vg hvg_pos (Or.inl huB)
      · let ua : Fin (ltwVerts (.mul f g)) := ⟨u.val - off, by simp only [ltwVerts]; omega⟩
        have huEq : u = ⟨off + ua.val, by dsimp only [ua]; omega⟩ := Fin.ext (by dsimp only [ua]; omega)
        rw [huEq, hTargetEq]
        have he := h.epsInside ua vg
        have hl := fun i => h.linInside i ua vg
        have hua_lt : ua.val < Vf := by dsimp only [ua]; omega
        have huaB : ltwMulBlock (⟨ua.val, by simp only [ltwVerts] at ua; exact ua.isLt⟩ :
            Fin (Vf + ltwVerts g)) = .inl ⟨ua.val, hua_lt⟩ := by
          simp [ltwMulBlock, hua_lt]
        have hvgB : ltwMulBlock (⟨Vf + v'.val, by omega⟩ : Fin (Vf + ltwVerts g)) = .inr v' :=
          ltwMulBlock_inr v'
        have he0 : (ltwEABP (.mul f g)).eps ua vg = 0 := by
          change ltwEabpMulEps (ltwEABP f) (ltwEABP g)
              (⟨ua.val, by simp only [ltwVerts] at ua; exact ua.isLt⟩ : Fin (Vf + ltwVerts g))
              ⟨Vf + v'.val, by omega⟩ = 0
          dsimp only [ltwEabpMulEps]
          rw [huaB, hvgB]
          dsimp only
          split_ifs with h0
          · exfalso; exact absurd h0.2 (Nat.ne_of_gt hv)
          · rfl
        have hl0 : ∀ i, (ltwEABP (.mul f g)).lin i ua vg = 0 := fun i => by
          change ltwEabpMulLin (ltwEABP f) (ltwEABP g) i
              (⟨ua.val, by simp only [ltwVerts] at ua; exact ua.isLt⟩ : Fin (Vf + ltwVerts g))
              ⟨Vf + v'.val, by omega⟩ = 0
          dsimp only [ltwEabpMulLin]
          rw [huaB, hvgB]
        exact ⟨he.trans he0, fun i => (hl i).trans (hl0 i)⟩
    · rw [hTargetEq]
      exact h.outsideZero u vg hvg_pos (Or.inr (by simp only [ltwVerts]; omega))
  epsInside u' v' := by
    simp only [ltwVerts] at hOff
    let uf : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f + u'.val, by simp only [ltwVerts]; omega⟩
    let vf : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f + v'.val, by simp only [ltwVerts]; omega⟩
    have he := h.epsInside uf vf
    have h1 : (⟨off + ltwVerts f + u'.val, by omega⟩ : Fin V_top) =
        ⟨off + uf.val, by dsimp only [uf]; omega⟩ := Fin.ext (by dsimp only [uf]; omega)
    have h2 : (⟨off + ltwVerts f + v'.val, by omega⟩ : Fin V_top) =
        ⟨off + vf.val, by dsimp only [vf]; omega⟩ := Fin.ext (by dsimp only [vf]; omega)
    rw [h1, h2, he]
    dsimp only [ltwVerts, uf, vf]
    simp only [ltwEABP, ltwEabpMul, ltwEabpMulEps, ltwMulBlock_inr]
  linInside i u' v' := by
    simp only [ltwVerts] at hOff
    let uf : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f + u'.val, by simp only [ltwVerts]; omega⟩
    let vf : Fin (ltwVerts (.mul f g)) := ⟨ltwVerts f + v'.val, by simp only [ltwVerts]; omega⟩
    have hl := h.linInside i uf vf
    have h1 : (⟨off + ltwVerts f + u'.val, by omega⟩ : Fin V_top) =
        ⟨off + uf.val, by dsimp only [uf]; omega⟩ := Fin.ext (by dsimp only [uf]; omega)
    have h2 : (⟨off + ltwVerts f + v'.val, by omega⟩ : Fin V_top) =
        ⟨off + vf.val, by dsimp only [vf]; omega⟩ := Fin.ext (by dsimp only [vf]; omega)
    rw [h1, h2, hl]
    dsimp only [ltwVerts, uf, vf]
    simp only [ltwEABP, ltwEabpMul, ltwEabpMulLin, ltwMulBlock_inr]

/-- Transfer `EABPEmbed` to the left child `f` of `.add f g`. -/
lemma eabpEmbed_add_left {n V_top : Nat} {E_top : EABP (ZMod 2) n V_top}
    {f g : NCFormula (ZMod 2) n} {off : Nat} {hOff : off + ltwVerts (.add f g) ≤ V_top}
    (h : EABPEmbed E_top (.add f g) off hOff) :
    EABPEmbed E_top f (off + 1) (by simp only [ltwVerts] at hOff; omega) where
  outsideZero u v' hv hu := by
    simp only [ltwVerts] at hOff
    let va : Fin (ltwVerts (.add f g)) := ⟨1 + v'.val, by simp only [ltwVerts]; omega⟩
    have hva_pos : 0 < va.val := by simp [va]
    have hTargetEq : (⟨(off + 1) + v'.val, by omega⟩ : Fin V_top) =
        ⟨off + va.val, by dsimp only [va]; omega⟩ := Fin.ext (by dsimp only [va]; omega)
    rcases hu with huL | huR
    · by_cases huB : u.val < off
      · rw [hTargetEq]
        exact h.outsideZero u va hva_pos (Or.inl huB)
      · have huEq0 : u = ⟨off + (⟨0, by simp only [ltwVerts]; omega⟩ : Fin (ltwVerts (.add f g))).val,
            by dsimp only; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [huEq0, hTargetEq]
        have he := h.epsInside ⟨0, by simp only [ltwVerts]; omega⟩ va
        have hl := fun i => h.linInside i ⟨0, by simp only [ltwVerts]; omega⟩ va
        have he0 : (ltwEABP (.add f g)).eps ⟨0, by simp only [ltwVerts]; omega⟩ va = 0 := by
          dsimp only [ltwVerts, va]
          simp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps, ltwAddBlock_src, ltwAddBlock_inA]
          split_ifs with h0
          · exfalso; omega
          · rfl
        have hl0 : ∀ i, (ltwEABP (.add f g)).lin i ⟨0, by simp only [ltwVerts]; omega⟩ va = 0 := by
          intro i; dsimp only [ltwVerts, va]
          simp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin, ltwAddBlock_src, ltwAddBlock_inA]
        exact ⟨he.trans he0, fun i => (hl i).trans (hl0 i)⟩
    · by_cases huIn : u.val < off + ltwVerts (.add f g)
      · exact ⟨E_top.eps_upper u ⟨(off + 1) + v'.val, by omega⟩ (by dsimp only; omega),
          fun i => E_top.lin_upper i u ⟨(off + 1) + v'.val, by omega⟩ (by dsimp only; omega)⟩
      · rw [hTargetEq]
        exact h.outsideZero u va hva_pos (Or.inr (by omega))
  epsInside u' v' := by
    simp only [ltwVerts] at hOff
    let ua : Fin (ltwVerts (.add f g)) := ⟨1 + u'.val, by simp only [ltwVerts]; omega⟩
    let va : Fin (ltwVerts (.add f g)) := ⟨1 + v'.val, by simp only [ltwVerts]; omega⟩
    have he := h.epsInside ua va
    have h1 : (⟨off + 1 + u'.val, by omega⟩ : Fin V_top) = ⟨off + ua.val, by dsimp only [ua]; omega⟩ :=
      Fin.ext (by dsimp only [ua]; omega)
    have h2 : (⟨off + 1 + v'.val, by omega⟩ : Fin V_top) = ⟨off + va.val, by dsimp only [va]; omega⟩ :=
      Fin.ext (by dsimp only [va]; omega)
    rw [h1, h2, he]
    dsimp only [ltwVerts, ua, va]
    simp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps, ltwAddBlock_inA]
  linInside i u' v' := by
    simp only [ltwVerts] at hOff
    let ua : Fin (ltwVerts (.add f g)) := ⟨1 + u'.val, by simp only [ltwVerts]; omega⟩
    let va : Fin (ltwVerts (.add f g)) := ⟨1 + v'.val, by simp only [ltwVerts]; omega⟩
    have hl := h.linInside i ua va
    have h1 : (⟨off + 1 + u'.val, by omega⟩ : Fin V_top) = ⟨off + ua.val, by dsimp only [ua]; omega⟩ :=
      Fin.ext (by dsimp only [ua]; omega)
    have h2 : (⟨off + 1 + v'.val, by omega⟩ : Fin V_top) = ⟨off + va.val, by dsimp only [va]; omega⟩ :=
      Fin.ext (by dsimp only [va]; omega)
    rw [h1, h2, hl]
    dsimp only [ltwVerts, ua, va]
    simp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin, ltwAddBlock_inA]

/-- Transfer `EABPEmbed` to the right child `g` of `.add f g`. -/
lemma eabpEmbed_add_right {n V_top : Nat} {E_top : EABP (ZMod 2) n V_top}
    {f g : NCFormula (ZMod 2) n} {off : Nat} {hOff : off + ltwVerts (.add f g) ≤ V_top}
    (h : EABPEmbed E_top (.add f g) off hOff) :
    EABPEmbed E_top g (off + 1 + ltwVerts f) (by simp only [ltwVerts] at hOff; omega) where
  outsideZero u v' hv hu := by
    simp only [ltwVerts] at hOff
    let vb : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + v'.val, by simp only [ltwVerts]; omega⟩
    have hvb_pos : 0 < vb.val := by simp [vb]
    have hTargetEq : (⟨(off + 1 + ltwVerts f) + v'.val, by omega⟩ : Fin V_top) =
        ⟨off + vb.val, by dsimp only [vb]; omega⟩ := Fin.ext (by dsimp only [vb]; omega)
    rcases hu with huL | huR
    · by_cases huB : u.val < off
      · rw [hTargetEq]
        exact h.outsideZero u vb hvb_pos (Or.inl huB)
      · by_cases hu0 : u.val = off
        · have huEq0 : u = ⟨off + (⟨0, by simp only [ltwVerts]; omega⟩ :
              Fin (ltwVerts (.add f g))).val, by dsimp only; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [huEq0, hTargetEq]
          have he := h.epsInside ⟨0, by simp only [ltwVerts]; omega⟩ vb
          have hl := fun i => h.linInside i ⟨0, by simp only [ltwVerts]; omega⟩ vb
          have he0 : (ltwEABP (.add f g)).eps ⟨0, by simp only [ltwVerts]; omega⟩ vb = 0 := by
            dsimp only [ltwVerts, vb]
            simp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps, ltwAddBlock_src, ltwAddBlock_inB]
            split_ifs with h0
            · exfalso; omega
            · rfl
          have hl0 : ∀ i, (ltwEABP (.add f g)).lin i ⟨0, by simp only [ltwVerts]; omega⟩ vb = 0 := by
            intro i; dsimp only [ltwVerts, vb]
            simp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin, ltwAddBlock_src, ltwAddBlock_inB]
          exact ⟨he.trans he0, fun i => (hl i).trans (hl0 i)⟩
        · let a : Fin (ltwVerts f) := ⟨u.val - (off + 1), by omega⟩
          have huEqA : u = ⟨off + (⟨1 + a.val, by simp only [ltwVerts]; dsimp only [a]; omega⟩ :
              Fin (ltwVerts (.add f g))).val, by dsimp only [a]; omega⟩ :=
            Fin.ext (by dsimp only [a]; omega)
          rw [huEqA, hTargetEq]
          have he := h.epsInside ⟨1 + a.val, by simp only [ltwVerts]; dsimp only [a]; omega⟩ vb
          have hl := fun i => h.linInside i
            ⟨1 + a.val, by simp only [ltwVerts]; dsimp only [a]; omega⟩ vb
          have he0 : (ltwEABP (.add f g)).eps
              ⟨1 + a.val, by simp only [ltwVerts]; dsimp only [a]; omega⟩ vb = 0 := by
            dsimp only [ltwVerts, vb]
            simp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps, ltwAddBlock_inA, ltwAddBlock_inB]
          have hl0 : ∀ i, (ltwEABP (.add f g)).lin i
              ⟨1 + a.val, by simp only [ltwVerts]; dsimp only [a]; omega⟩ vb = 0 := fun i => by
            dsimp only [ltwVerts, vb]
            simp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin, ltwAddBlock_inA, ltwAddBlock_inB]
          exact ⟨he.trans he0, fun i => (hl i).trans (hl0 i)⟩
    · by_cases huIn : u.val < off + ltwVerts (.add f g)
      · exact ⟨E_top.eps_upper u ⟨(off + 1 + ltwVerts f) + v'.val, by omega⟩ (by dsimp only; omega),
          fun i => E_top.lin_upper i u ⟨(off + 1 + ltwVerts f) + v'.val, by omega⟩ (by dsimp only; omega)⟩
      · rw [hTargetEq]
        exact h.outsideZero u vb hvb_pos (Or.inr (by omega))
  epsInside u' v' := by
    simp only [ltwVerts] at hOff
    let ub : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + u'.val, by simp only [ltwVerts]; omega⟩
    let vb : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + v'.val, by simp only [ltwVerts]; omega⟩
    have he := h.epsInside ub vb
    have h1 : (⟨off + 1 + ltwVerts f + u'.val, by omega⟩ : Fin V_top) =
        ⟨off + ub.val, by dsimp only [ub]; omega⟩ := Fin.ext (by dsimp only [ub]; omega)
    have h2 : (⟨off + 1 + ltwVerts f + v'.val, by omega⟩ : Fin V_top) =
        ⟨off + vb.val, by dsimp only [vb]; omega⟩ := Fin.ext (by dsimp only [vb]; omega)
    rw [h1, h2, he]
    dsimp only [ltwVerts, ub, vb]
    simp only [ltwEABP, ltwEabpAdd, ltwEabpAddEps, ltwAddBlock_inB]
  linInside i u' v' := by
    simp only [ltwVerts] at hOff
    let ub : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + u'.val, by simp only [ltwVerts]; omega⟩
    let vb : Fin (ltwVerts (.add f g)) := ⟨1 + ltwVerts f + v'.val, by simp only [ltwVerts]; omega⟩
    have hl := h.linInside i ub vb
    have h1 : (⟨off + 1 + ltwVerts f + u'.val, by omega⟩ : Fin V_top) =
        ⟨off + ub.val, by dsimp only [ub]; omega⟩ := Fin.ext (by dsimp only [ub]; omega)
    have h2 : (⟨off + 1 + ltwVerts f + v'.val, by omega⟩ : Fin V_top) =
        ⟨off + vb.val, by dsimp only [vb]; omega⟩ := Fin.ext (by dsimp only [vb]; omega)
    rw [h1, h2, hl]
    dsimp only [ltwVerts, ub, vb]
    simp only [ltwEABP, ltwEabpAdd, ltwEabpAddLin, ltwAddBlock_inB]

end LTWEABP

end PNP.LiTzameretWang

end
