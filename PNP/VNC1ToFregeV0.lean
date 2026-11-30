/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToFregeBFV

/-!
# Cook–Nguyen (2010) Chapter X: `V⁰` Compilation into Logarithmic-Depth `DAGFrege`

This module compiles Cook and Nguyen's base two-sorted bounded arithmetic theory `V⁰` (`V0Proof`
and `V0ExtProof`) into polynomial-size, `O(log n)`-depth `DAGFrege` derivations (`DAGDerives`),
building on `PNP.VNC1ToFregeCore`, `PNP.VNC1ToFregeFormula`, and `PNP.VNC1ToFregeBFV`.

## Main Results

1. **Sequent Combinators (`bformSequent`):**
   - `dag_struct_compile`, `dag_cut_compile`, propositional rules, bounded quantifiers
     (`bAllL`, `bAllR`, `bExL`, `bExR`), and `Σ^B_0`-induction (`ind`).
2. **`V⁰` & `V0ExtProof` Compilation:**
   - **`compileV0ToDAG`** and **`compileV0ExtToDAG`**: every `V0Proof Γ Δ` and `V0ExtProof Γ Δ`
     compiles into logarithmic-depth, polynomial-size `DAGDerives` proofs.
-/

namespace PNP.VNC1ToFregeTranslation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

attribute [local irreducible] cDAGRule

/-- Linear bound `n ≤ B ^ n` for `2 ≤ B`. -/
theorem nat_le_pow_self {B : Nat} (hB : 2 ≤ B) : ∀ n : Nat, n ≤ B ^ n
  | 0 => Nat.zero_le _
  | 1 => by simpa only [Nat.pow_one] using Nat.le_trans (by decide : 1 ≤ 2) hB
  | n + 2 => by
      have ih := nat_le_pow_self hB (n + 1)
      calc n + 2 ≤ 2 * (n + 1) := by omega
        _ ≤ B * B ^ (n + 1) := Nat.mul_le_mul hB ih
        _ = B ^ (n + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]

/-- Absorb `(cDAGRule + 200) * C` into `B ^ (cDAGRulePow + C)` when `2 ≤ B` and `1 ≤ C`. -/
theorem dag_const_rule_pow_le {B eBase C S : Nat} (hB : 2 ≤ B) (_hC : 1 ≤ C) :
    (cDAGRule + 200) * C * (B ^ eBase * S) ≤ B ^ (eBase + cDAGRulePow + C) * S := by
  have hc1 : cDAGRule + 200 ≤ 60000 * (cDAGRule + 2000) := by
    have : 1 ≤ cDAGRule + 2000 := by omega
    calc cDAGRule + 200 ≤ 1 * (cDAGRule + 2000) := by omega
      _ ≤ 60000 * (cDAGRule + 2000) := Nat.mul_le_mul_right _ (by decide)
  have hc : cDAGRule + 200 ≤ B ^ cDAGRulePow := Nat.le_trans hc1 (cDAGRule_le_pow hB)
  have hC_le : C ≤ B ^ C := nat_le_pow_self hB C
  calc (cDAGRule + 200) * C * (B ^ eBase * S)
      ≤ B ^ cDAGRulePow * B ^ C * (B ^ eBase * S) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hC_le)
    _ = B ^ (cDAGRulePow + C) * B ^ eBase * S := by rw [← Nat.pow_add, ← Nat.mul_assoc]
    _ = B ^ (eBase + cDAGRulePow + C) * S := by
        rw [← Nat.pow_add, Nat.add_comm (cDAGRulePow + C), ← Nat.add_assoc]

private theorem env3_bd (A B C : BForm) :
    (∀ φ ∈ ([A, B, C] : List BForm), φ.bDepth ≤ max A.bDepth (max B.bDepth C.bDepth)) ∧
    (∀ φ ∈ ([A, B, C] : List BForm), φ.bSize ≤ A.bSize + B.bSize + C.bSize) := by
  constructor
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl <;> omega
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl <;> omega

private theorem env4_bd (A B C D : BForm) :
    (∀ φ ∈ ([A, B, C, D] : List BForm),
      φ.bDepth ≤ max (max A.bDepth B.bDepth) (max C.bDepth D.bDepth)) ∧
    (∀ φ ∈ ([A, B, C, D] : List BForm),
      φ.bSize ≤ A.bSize + B.bSize + C.bSize + D.bSize) := by
  constructor
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> omega
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl | rfl | rfl <;> omega

/-! ## Section 1: Sequent Bounds & Multi-String `DAGDerives` Compilation of `V⁰` / `V0ExtProof` -/

/-- Maximum logarithmic depth coefficient over a list of `Σ^B_0` formulas. -/
def bformListLogCoeff : List SigmaB0Form → Nat
  | [] => 0
  | φ :: Γ => max φ.bformLogCoeff (bformListLogCoeff Γ)

/-- Maximum constant depth addend over a list of `Σ^B_0` formulas. -/
def bformListDepthConst : List SigmaB0Form → Nat
  | [] => 0
  | φ :: Γ => max φ.bformDepthConst (bformListDepthConst Γ)

/-- Maximum polynomial size exponent over a list of `Σ^B_0` formulas. -/
def bformListSizeExp : List SigmaB0Form → Nat
  | [] => 0
  | φ :: Γ => max φ.bformSizeExp (bformListSizeExp Γ)

/-- Membership monotonicity for `bformListLogCoeff`. -/
theorem bformLogCoeff_le_list {φ : SigmaB0Form} {Γ : List SigmaB0Form} (h : φ ∈ Γ) :
    φ.bformLogCoeff ≤ bformListLogCoeff Γ := by
  induction Γ with
  | nil => cases h
  | cons a Γ ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- Membership monotonicity for `bformListDepthConst`. -/
theorem bformDepthConst_le_list {φ : SigmaB0Form} {Γ : List SigmaB0Form} (h : φ ∈ Γ) :
    φ.bformDepthConst ≤ bformListDepthConst Γ := by
  induction Γ with
  | nil => cases h
  | cons a Γ ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- Membership monotonicity for `bformListSizeExp`. -/
theorem bformSizeExp_le_list {φ : SigmaB0Form} {Γ : List SigmaB0Form} (h : φ ∈ Γ) :
    φ.bformSizeExp ≤ bformListSizeExp Γ := by
  induction Γ with
  | nil => cases h
  | cons a Γ ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

/-- Depth bound for every translated formula in `Γ.map (bformTranslate ρ E)`. -/
theorem bMaxDepth_map_bformTranslate_le {B D S : Nat} (hB : 2 ≤ B)
    {E : Nat → List BForm} (hE : BFormEnvBounded B D S E)
    (ρ : Nat → Nat) (hρ : ∀ x, ρ x ≤ B) (Γ : List SigmaB0Form) :
    bMaxDepth (Γ.map (bformTranslate ρ E)) ≤
      D + bformListLogCoeff Γ * (Nat.log2 B + 1) + bformListDepthConst Γ := by
  rw [bMaxDepth_le_iff]; intro f hf
  obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
  have hD := bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
  have hc := Nat.mul_le_mul_right (Nat.log2 B + 1) (bformLogCoeff_le_list hφ)
  have hd := bformDepthConst_le_list hφ
  omega

/-- Sum-size bound for `Γ.map (bformTranslate ρ E)`. -/
theorem bSumSize_map_bformTranslate_le {B D S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) {E : Nat → List BForm} (hρ : ∀ x, ρ x ≤ B) (hE : BFormEnvBounded B D S E)
    (Γ : List SigmaB0Form) :
    bSumSize (Γ.map (bformTranslate ρ E)) ≤ Γ.length * (B ^ bformListSizeExp Γ * S) := by
  have h := bSumSize_le_length_mul (B ^ bformListSizeExp Γ * S) (Γ.map (bformTranslate ρ E))
    (fun f hf => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
      exact Nat.le_trans (bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE)
        (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (bformSizeExp_le_list hφ))))
  rwa [List.length_map] at h

/-- Balanced `BForm` translation of a two-sorted sequent `Γ ⇒ Δ`. -/
def bformSequent (ρ : Nat → Nat) (E : Nat → List BForm) (Γ Δ : List SigmaB0Form) : BForm :=
  bSeqForm (Γ.map (bformTranslate ρ E)) (Δ.map (bformTranslate ρ E))

/-- Unwrap the left-most formula from `balOr (φ :: Δ)` in a `bSeqForm` derivation. -/
theorem dag_uncons_balOr_R {d s : Nat} {H φ : BForm} {Δ : List BForm}
    (h : DAGDerives d s (.imp H (balOr (φ :: Δ))))
    (hd : max H.bDepth (max φ.bDepth (bMaxDepth Δ) + Nat.log2 (Δ.length + 1) + 2) + 28 ≤ d) :
    DAGDerives d (s + 20000 * (Δ.length + 3) * (Δ.length + 3) * (φ.bSize + bSumSize Δ + 2) +
        90 * H.bSize + 500 * (φ.bSize + bSumSize Δ + 4))
      (.imp H (.or φ (balOr Δ))) := by
  have hc := dag_balOr_cons_iff φ Δ (d := d) (by omega)
  have hmp := dag_iff_mp hc (by
    have hD1 := bDepth_balOr_le (φ :: Δ) (bMaxDepth (φ :: Δ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_balOr_le Δ (bMaxDepth Δ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Δ.length ≤ Nat.log2 (Δ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  have hs := dag_syl h hmp (by
    have hD1 := bDepth_balOr_le (φ :: Δ) (bMaxDepth (φ :: Δ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_balOr_le Δ (bMaxDepth Δ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Δ.length ≤ Nat.log2 (Δ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  refine hs.mono (Nat.le_refl d) ?_
  have hS1 := bSize_balOr_le (φ :: Δ)
  have hS1' : (balOr (φ :: Δ)).bSize ≤ 2 * (φ.bSize + bSumSize Δ) + 1 := by
    simpa [bSumSize] using hS1
  have hS2 := bSize_balOr_le Δ
  simp only [BForm.bSize] at *
  clear hc hmp hs h; omega

/-- Re-wrap the left-most formula into `balOr (φ :: Δ)` in a `bSeqForm` derivation. -/
theorem dag_cons_balOr_R {d s : Nat} {H φ : BForm} {Δ : List BForm}
    (h : DAGDerives d s (.imp H (.or φ (balOr Δ))))
    (hd : max H.bDepth (max φ.bDepth (bMaxDepth Δ) + Nat.log2 (Δ.length + 1) + 2) + 28 ≤ d) :
    DAGDerives d (s + 20000 * (Δ.length + 3) * (Δ.length + 3) * (φ.bSize + bSumSize Δ + 2) +
        90 * H.bSize + 500 * (φ.bSize + bSumSize Δ + 4))
      (.imp H (balOr (φ :: Δ))) := by
  have hc := dag_balOr_cons_iff φ Δ (d := d) (by omega)
  have hmpr := dag_iff_mpr hc (by
    have hD1 := bDepth_balOr_le (φ :: Δ) (bMaxDepth (φ :: Δ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_balOr_le Δ (bMaxDepth Δ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Δ.length ≤ Nat.log2 (Δ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  have hs := dag_syl h hmpr (by
    have hD1 := bDepth_balOr_le (φ :: Δ) (bMaxDepth (φ :: Δ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_balOr_le Δ (bMaxDepth Δ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Δ.length ≤ Nat.log2 (Δ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  refine hs.mono (Nat.le_refl d) ?_
  have hS1 := bSize_balOr_le (φ :: Δ)
  have hS1' : (balOr (φ :: Δ)).bSize ≤ 2 * (φ.bSize + bSumSize Δ) + 1 := by
    simpa [bSumSize] using hS1
  have hS2 := bSize_balOr_le Δ
  simp only [BForm.bSize] at *
  clear hc hmpr hs h; omega

/-- Unwrap the left-most formula from `bBigAnd (φ :: Γ)` in a `bSeqForm` derivation. -/
theorem dag_uncons_bBigAnd_L {d s : Nat} {φ : BForm} {Γ : List BForm} {Q : BForm}
    (h : DAGDerives d s (.imp (bBigAnd (φ :: Γ)) Q))
    (hd : max Q.bDepth (max φ.bDepth (bMaxDepth Γ) + Nat.log2 (Γ.length + 1) + 2) + 28 ≤ d) :
    DAGDerives d (s + 20000 * (Γ.length + 3) * (Γ.length + 3) * (φ.bSize + bSumSize Γ + 2) +
        90 * Q.bSize + 500 * (φ.bSize + bSumSize Γ + 4))
      (.imp (.and φ (bBigAnd Γ)) Q) := by
  have hc := dag_bBigAnd_cons_iff φ Γ (d := d) (by omega)
  have hmpr := dag_iff_mpr hc (by
    have hD1 := bDepth_bBigAnd_le (φ :: Γ) (bMaxDepth (φ :: Γ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_bBigAnd_le Γ (bMaxDepth Γ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Γ.length ≤ Nat.log2 (Γ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  have hs := dag_syl hmpr h (by
    have hD1 := bDepth_bBigAnd_le (φ :: Γ) (bMaxDepth (φ :: Γ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_bBigAnd_le Γ (bMaxDepth Γ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Γ.length ≤ Nat.log2 (Γ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  refine hs.mono (Nat.le_refl d) ?_
  have hS1 := bSize_bBigAnd_le (φ :: Γ)
  have hS1' : (bBigAnd (φ :: Γ)).bSize ≤ 2 * (φ.bSize + bSumSize Γ) + 1 := by
    simpa [bSumSize] using hS1
  have hS2 := bSize_bBigAnd_le Γ
  simp only [BForm.bSize] at *
  clear hc hmpr hs h; omega

/-- Re-wrap the left-most formula into `bBigAnd (φ :: Γ)` in a `bSeqForm` derivation. -/
theorem dag_cons_bBigAnd_L {d s : Nat} {φ : BForm} {Γ : List BForm} {Q : BForm}
    (h : DAGDerives d s (.imp (.and φ (bBigAnd Γ)) Q))
    (hd : max Q.bDepth (max φ.bDepth (bMaxDepth Γ) + Nat.log2 (Γ.length + 1) + 2) + 28 ≤ d) :
    DAGDerives d (s + 20000 * (Γ.length + 3) * (Γ.length + 3) * (φ.bSize + bSumSize Γ + 2) +
        90 * Q.bSize + 500 * (φ.bSize + bSumSize Γ + 4))
      (.imp (bBigAnd (φ :: Γ)) Q) := by
  have hc := dag_bBigAnd_cons_iff φ Γ (d := d) (by omega)
  have hmp := dag_iff_mp hc (by
    have hD1 := bDepth_bBigAnd_le (φ :: Γ) (bMaxDepth (φ :: Γ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_bBigAnd_le Γ (bMaxDepth Γ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Γ.length ≤ Nat.log2 (Γ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  have hs := dag_syl hmp h (by
    have hD1 := bDepth_bBigAnd_le (φ :: Γ) (bMaxDepth (φ :: Γ))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hD2 := bDepth_bBigAnd_le Γ (bMaxDepth Γ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlog : Nat.log2 Γ.length ≤ Nat.log2 (Γ.length + 1) := nat_log2_mono (by omega)
    simp only [List.length_cons, BForm.bDepth, bMaxDepth] at hD1 hD2 ⊢; omega)
  refine hs.mono (Nat.le_refl d) ?_
  have hS1 := bSize_bBigAnd_le (φ :: Γ)
  have hS1' : (bBigAnd (φ :: Γ)).bSize ≤ 2 * (φ.bSize + bSumSize Γ) + 1 := by
    simpa [bSumSize] using hS1
  have hS2 := bSize_bBigAnd_le Γ
  simp only [BForm.bSize] at *
  clear hc hmp hs h; omega

/-- Identity sequent axiom `bSeqForm [φ] [φ]` in `DAGDerives`. -/
theorem dag_seq_ax {d : Nat} (φ : BForm) (hd : φ.bDepth + 4 ≤ d) :
    DAGDerives d (25 * φ.bSize + 20) (bSeqForm [φ] [φ]) := by
  dsimp only [bSeqForm]; rw [bBigAnd.eq_def, balOr.eq_def]; exact dag_id φ hd

/-- Falsum left sequent axiom `bSeqForm [.bot] []`. -/
theorem dag_seq_constFalseL {d : Nat} (hd : 4 ≤ d) :
    DAGDerives d 45 (bSeqForm [.bot] []) := by
  dsimp only [bSeqForm]; rw [bBigAnd.eq_def, balOr.eq_def]
  exact (dag_id .bot (by simp [BForm.bDepth]; omega)).mono (Nat.le_refl d)
    (by simp [BForm.bSize])

/-- Verum right sequent axiom `bSeqForm [] [.top]`. -/
theorem dag_seq_constTrueR {d : Nat} (hd : 4 ≤ d) :
    DAGDerives d 45 (bSeqForm [] [.top]) := by
  dsimp only [bSeqForm]; rw [bBigAnd.eq_def, balOr.eq_def]
  exact (dag_id .top (by simp [BForm.bDepth]; omega)).mono (Nat.le_refl d)
    (by simp [BForm.bSize])

/-- Compile any `DAGDerives` structural/permutational/weakening wrapper for `Σ^B_0` lists. -/
theorem dag_struct_compile {Γ₁ Γ₂ Δ₁ Δ₂ : List SigmaB0Form}
    (hL : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (hR : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ₁ Δ₁)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ₂ Δ₂) := by
  obtain ⟨cD, dC, eP, ih⟩ := h
  let cMax := max cD (max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
    (max (bformListLogCoeff Δ₁) (bformListLogCoeff Δ₂)))
  let dBase := max dC (max (max (bformListDepthConst Γ₁) (bformListDepthConst Γ₂))
    (max (bformListDepthConst Δ₁) (bformListDepthConst Δ₂)))
  let lMax := max (max (Nat.log2 Γ₁.length) (Nat.log2 Γ₂.length))
    (max (Nat.log2 Δ₁.length) (Nat.log2 Δ₂.length))
  let dMax := dBase + lMax + 24
  let eBase := max eP (max (max (bformListSizeExp Γ₁) (bformListSizeExp Γ₂))
    (max (bformListSizeExp Δ₁) (bformListSizeExp Δ₂)))
  let Cst := 4000 * (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4) *
    (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4) *
    (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4)
  refine ⟨cMax, dMax, eBase + Cst + 2, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  have hc0 : cD ≤ cMax := Nat.le_max_left _ _
  have hc1 : bformListLogCoeff Γ₁ ≤ cMax :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hc2 : bformListLogCoeff Γ₂ ≤ cMax :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hc3 : bformListLogCoeff Δ₁ ≤ cMax :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hc4 : bformListLogCoeff Δ₂ ≤ cMax :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hd0 : dC ≤ dMax :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_add_right _ lMax) (Nat.le_add_right _ 24))
  have hd_Base1 : bformListDepthConst Γ₁ ≤ dBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hd_Base2 : bformListDepthConst Γ₂ ≤ dBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hd_Base3 : bformListDepthConst Δ₁ ≤ dBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hd_Base4 : bformListDepthConst Δ₂ ≤ dBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hc_le : D + cD * (Nat.log2 B + 1) + dC ≤ d := by
    have hmul := Nat.mul_le_mul_right (Nat.log2 B + 1) hc0
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hmul D) hd0) hd
  have hder := ih B D S d hB hS ρ E hρ hE hc_le
  have hD_G1 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₁)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc1) D) hd_Base1)
  have hD_G2 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₂)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc2) D) hd_Base2)
  have hD_D1 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ₁)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc3) D) hd_Base3)
  have hD_D2 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ₂)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc4) D) hd_Base4)
  have hD_all : max (max (bMaxDepth (Γ₁.map (bformTranslate ρ E)))
      (bMaxDepth (Γ₂.map (bformTranslate ρ E))))
      (max (bMaxDepth (Δ₁.map (bformTranslate ρ E)))
      (bMaxDepth (Δ₂.map (bformTranslate ρ E)))) ≤
      D + cMax * (Nat.log2 B + 1) + dBase :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hD_G1, hD_G2⟩, Nat.max_le.mpr ⟨hD_D1, hD_D2⟩⟩
  have hd_st : max (max (bMaxDepth (Γ₁.map (bformTranslate ρ E)))
      (bMaxDepth (Γ₂.map (bformTranslate ρ E))))
      (max (bMaxDepth (Δ₁.map (bformTranslate ρ E)))
      (bMaxDepth (Δ₂.map (bformTranslate ρ E)))) +
      max (max (Nat.log2 (Γ₁.map (bformTranslate ρ E)).length)
        (Nat.log2 (Γ₂.map (bformTranslate ρ E)).length))
        (max (Nat.log2 (Δ₁.map (bformTranslate ρ E)).length)
        (Nat.log2 (Δ₂.map (bformTranslate ρ E)).length)) + 24 ≤ d := by
    simp only [List.length_map]
    have hD_le := Nat.add_le_add_right (Nat.add_le_add_right hD_all lMax) 24
    rw [Nat.add_assoc (D + cMax * _) dBase lMax,
      Nat.add_assoc (D + cMax * _) (dBase + lMax) 24] at hD_le
    exact Nat.le_trans hD_le hd
  have hst := dag_struct hder
    (fun f hf => by obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf; exact List.mem_map_of_mem (hL φ hφ))
    (fun f hf => by obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf; exact List.mem_map_of_mem (hR φ hφ))
    hd_st
  refine hst.mono (Nat.le_refl d) ?_
  have hS_G1 := bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ₁
  have hS_G2 := bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ₂
  have hS_D1 := bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ₁
  have hS_D2 := bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ₂
  let M := B ^ eBase * S
  have hB1 : 1 ≤ B := Nat.le_trans (by decide : 1 ≤ 2) hB
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hB1) hS
  have he0 : eP ≤ eBase := Nat.le_max_left _ _
  have he1 : bformListSizeExp Γ₁ ≤ eBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have he2 : bformListSizeExp Γ₂ ≤ eBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have he3 : bformListSizeExp Δ₁ ≤ eBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have he4 : bformListSizeExp Δ₂ ≤ eBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hp1 : B ^ eP * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he0)
  have hpG1 : B ^ bformListSizeExp Γ₁ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he1)
  have hpG2 : B ^ bformListSizeExp Γ₂ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he2)
  have hpD1 : B ^ bformListSizeExp Δ₁ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he3)
  have hpD2 : B ^ bformListSizeExp Δ₂ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he4)
  have hsum_le : bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
      bSumSize (Δ₁.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4 ≤
      (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4) * M := by
    have ha := Nat.le_trans hS_G1 (Nat.mul_le_mul_left _ hpG1)
    have hb := Nat.le_trans hS_G2 (Nat.mul_le_mul_left _ hpG2)
    have hc := Nat.le_trans hS_D1 (Nat.mul_le_mul_left _ hpD1)
    have hd' := Nat.le_trans hS_D2 (Nat.mul_le_mul_left _ hpD2)
    have h4 : 4 ≤ 4 * M := Nat.le_mul_of_pos_right 4 hMpos
    have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd') h4
    simpa only [Nat.add_mul] using hs
  simp only [List.length_map]
  let Nlen := Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4
  have hmul : 4000 * Nlen * Nlen *
      (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
      bSumSize (Δ₁.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4) ≤
      Cst * M := by
    calc 4000 * Nlen * Nlen *
          (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
          bSumSize (Δ₁.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4)
        ≤ 4000 * Nlen * Nlen * (Nlen * M) := Nat.mul_le_mul_left _ hsum_le
      _ = Cst * M := by dsimp only [Cst, Nlen]; rw [← Nat.mul_assoc]
  have hC1 : Cst + 1 ≤ B ^ (Cst + 2) :=
    Nat.le_trans (Nat.le_succ (Cst + 1)) (nat_le_pow_self hB (Cst + 2))
  calc B ^ eP * S + 4000 * Nlen * Nlen *
        (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
        bSumSize (Δ₁.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4)
      ≤ M + Cst * M := Nat.add_le_add hp1 hmul
    _ = (Cst + 1) * M := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ ≤ B ^ (Cst + 2) * (B ^ eBase * S) := Nat.mul_le_mul_right M hC1
    _ = B ^ (eBase + Cst + 2) * S := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (Cst + 2), ← Nat.add_assoc]

/-- Arithmetic size-bound helper for `dag_cut_compile`. -/
private theorem dag_cut_size_helper (s₁ s₂ M G D L Fφ SG SD BG BD : Nat)
    (hL : G + D + 4 ≤ L)
    (hMpos : 1 ≤ M) (hs₁ : s₁ ≤ M) (hs₂ : s₂ ≤ M) (hφ : Fφ ≤ M)
    (hSG : SG ≤ G * M) (hSD : SD ≤ D * M)
    (hBG : BG ≤ 2 * G * M + M) (hBD : BD ≤ 2 * D * M + M) :
    s₁ + 20000 * (D + 3) * (D + 3) * (Fφ + SD + 2) + 90 * BG + 500 * (Fφ + SD + 4) +
      (s₂ + 20000 * (G + 3) * (G + 3) * (Fφ + SG + 2) + 90 * BD + 500 * (Fφ + SG + 4)) +
      (cDAGRule + 20) * (BG + Fφ + BD) + 20 ≤
      (cDAGRule + 200) * (100000 * L * L * L + 200) * M := by
  have h1le : 20000 * (D + 3) * (D + 3) * (Fφ + SD + 2) ≤ 20000 * L * L * (L * M) := by
    have h2m : 2 ≤ 2 * M := Nat.le_mul_of_pos_right 2 hMpos
    have hb : Fφ + SD + 2 ≤ L * M := by
      have hLM : (D + 3) * M ≤ L * M := Nat.mul_le_mul_right M (by omega)
      have h3m : (D + 3) * M = D * M + 3 * M := Nat.add_mul D 3 M
      have h3 : Fφ + SD + 2 ≤ D * M + 3 * M := by omega
      exact Nat.le_trans h3 (h3m ▸ hLM)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) hb
  have h2le : 20000 * (G + 3) * (G + 3) * (Fφ + SG + 2) ≤ 20000 * L * L * (L * M) := by
    have h2m : 2 ≤ 2 * M := Nat.le_mul_of_pos_right 2 hMpos
    have hb : Fφ + SG + 2 ≤ L * M := by
      have hLM : (G + 3) * M ≤ L * M := Nat.mul_le_mul_right M (by omega)
      have h3m : (G + 3) * M = G * M + 3 * M := Nat.add_mul G 3 M
      have h3 : Fφ + SG + 2 ≤ G * M + 3 * M := by omega
      exact Nat.le_trans h3 (h3m ▸ hLM)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) hb
  have hbig : BG + Fφ + BD ≤ 2 * L * M := by
    have hLM : (2 * G + 2 * D + 3) * M ≤ 2 * L * M := Nat.mul_le_mul_right M (by omega)
    have h3 : BG + Fφ + BD ≤ (2 * G + 2 * D + 3) * M := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    exact Nat.le_trans h3 hLM
  have hcd1 : (cDAGRule + 20) * (BG + Fφ + BD) ≤ (cDAGRule + 200) * (2 * L) * M := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) hbig
  have h_small : s₁ + 90 * BG + 500 * (Fφ + SD + 4) +
      (s₂ + 90 * BD + 500 * (Fφ + SG + 4)) + 20 ≤ 4000 * L * M := by
    clear h1le h2le hbig hcd1
    have h4020 : 4020 ≤ 4020 * M := Nat.le_mul_of_pos_right 4020 hMpos
    have h4L : (182 + 680 * G + 680 * D + 1000 + 4020) * M ≤ 4000 * L * M :=
      Nat.mul_le_mul_right M (by omega)
    have hg : 90 * BG + 500 * SG ≤ 680 * G * M + 90 * M := by
      have hbg' : 90 * BG ≤ 180 * G * M + 90 * M := by
        have := Nat.mul_le_mul_left 90 hBG
        calc 90 * BG ≤ 90 * (2 * G * M + M) := this
          _ = 90 * 2 * G * M + 90 * M := by rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
          _ = 180 * G * M + 90 * M := rfl
      have hsg' : 500 * SG ≤ 500 * G * M := by
        have := Nat.mul_le_mul_left 500 hSG; simpa only [Nat.mul_assoc] using this
      have hsum : 180 * G * M + 500 * G * M = 680 * G * M := by
        have h1 : 180 * G * M = 180 * (G * M) := Nat.mul_assoc 180 G M
        have h2 : 500 * G * M = 500 * (G * M) := Nat.mul_assoc 500 G M
        rw [h1, h2, ← Nat.add_mul]
        have h680 : 180 + 500 = 680 := rfl
        rw [h680, ← Nat.mul_assoc]
      omega
    have hd' : 90 * BD + 500 * SD ≤ 680 * D * M + 90 * M := by
      have hbd' : 90 * BD ≤ 180 * D * M + 90 * M := by
        have := Nat.mul_le_mul_left 90 hBD
        calc 90 * BD ≤ 90 * (2 * D * M + M) := this
          _ = 90 * 2 * D * M + 90 * M := by rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
          _ = 180 * D * M + 90 * M := rfl
      have hsd' : 500 * SD ≤ 500 * D * M := by
        have := Nat.mul_le_mul_left 500 hSD; simpa only [Nat.mul_assoc] using this
      have hsum : 180 * D * M + 500 * D * M = 680 * D * M := by
        have h1 : 180 * D * M = 180 * (D * M) := Nat.mul_assoc 180 D M
        have h2 : 500 * D * M = 500 * (D * M) := Nat.mul_assoc 500 D M
        rw [h1, h2, ← Nat.add_mul]
        have h680 : 180 + 500 = 680 := rfl
        rw [h680, ← Nat.mul_assoc]
      omega
    have hff : 1000 * Fφ ≤ 1000 * M := Nat.mul_le_mul_left 1000 hφ
    have hs12 : s₁ + s₂ + 4020 ≤ 2 * M + 4020 * M := by omega
    have hstep := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs12 hff) hg) hd'
    have hlhs : s₁ + 90 * BG + 500 * (Fφ + SD + 4) +
        (s₂ + 90 * BD + 500 * (Fφ + SG + 4)) + 20 =
        (s₁ + s₂ + 4020) + 1000 * Fφ + (90 * BG + 500 * SG) + (90 * BD + 500 * SD) := by
      have hc2 : 500 * (Fφ + SD + 4) = 500 * Fφ + 500 * SD + 2000 := by rw [Nat.mul_add, Nat.mul_add]
      have hc3 : 500 * (Fφ + SG + 4) = 500 * Fφ + 500 * SG + 2000 := by rw [Nat.mul_add, Nat.mul_add]
      have hf2 : 500 * Fφ + 500 * Fφ = 1000 * Fφ := by rw [← Nat.add_mul]
      rw [hc2, hc3]; clear hBG hBD hSG hSD hL h4L hMpos hg hd' h4020 hstep hs12 hff hc2 hc3
      omega
    have h182 : (2 * M + 4020 * M) + 1000 * M + (680 * G * M + 90 * M) + (680 * D * M + 90 * M) =
        (182 + 680 * G + 680 * D + 1000 + 4020) * M := by
      clear hg hd' h4020 hstep hs12 hff hlhs hBG hBD hSG hSD hL h4L hMpos
      simp only [Nat.add_mul]; omega
    rw [hlhs]
    exact Nat.le_trans hstep (Nat.le_trans (le_of_eq h182) h4L)
  have h_all : s₁ + 20000 * (D + 3) * (D + 3) * (Fφ + SD + 2) + 90 * BG + 500 * (Fφ + SD + 4) +
      (s₂ + 20000 * (G + 3) * (G + 3) * (Fφ + SG + 2) + 90 * BD + 500 * (Fφ + SG + 4)) +
      (cDAGRule + 20) * (BG + Fφ + BD) + 20 ≤
      (20000 * L * L * (L * M) + 20000 * L * L * (L * M) + 4000 * L * M) +
        (cDAGRule + 200) * (2 * L) * M := by
    have h12 : 20000 * (D + 3) * (D + 3) * (Fφ + SD + 2) +
        20000 * (G + 3) * (G + 3) * (Fφ + SG + 2) ≤
        20000 * L * L * (L * M) + 20000 * L * L * (L * M) := Nat.add_le_add h1le h2le
    calc s₁ + 20000 * (D + 3) * (D + 3) * (Fφ + SD + 2) + 90 * BG + 500 * (Fφ + SD + 4) +
          (s₂ + 20000 * (G + 3) * (G + 3) * (Fφ + SG + 2) + 90 * BD + 500 * (Fφ + SG + 4)) +
          (cDAGRule + 20) * (BG + Fφ + BD) + 20
        = (s₁ + 90 * BG + 500 * (Fφ + SD + 4) +
            (s₂ + 90 * BD + 500 * (Fφ + SG + 4)) + 20) +
          (20000 * (D + 3) * (D + 3) * (Fφ + SD + 2) +
            20000 * (G + 3) * (G + 3) * (Fφ + SG + 2)) +
          (cDAGRule + 20) * (BG + Fφ + BD) := by ac_rfl
      _ ≤ 4000 * L * M +
            (20000 * L * L * (L * M) + 20000 * L * L * (L * M)) +
            (cDAGRule + 200) * (2 * L) * M :=
          Nat.add_le_add (Nat.add_le_add h_small h12) hcd1
      _ = (20000 * L * L * (L * M) + 20000 * L * L * (L * M) + 4000 * L * M) +
            (cDAGRule + 200) * (2 * L) * M := by ac_rfl
  clear h1le h2le hbig hcd1 h_small hSG hSD hBG hBD hs₁ hs₂ hφ
  have hLpos : 1 ≤ L := by omega
  have hLsum : 20000 * L * L * (L * M) + 20000 * L * L * (L * M) + 4000 * L * M ≤
      (cDAGRule + 200) * (40000 * L * L * L + 4000 * L) * M := by
    have h1 : 20000 * L * L * (L * M) + 20000 * L * L * (L * M) + 4000 * L * M =
        (40000 * L * L * L + 4000 * L) * M := by
      have ha : 20000 * L * L * (L * M) = 20000 * L * L * L * M := (Nat.mul_assoc _ L M).symm
      rw [ha, ← Nat.add_mul, ← Nat.add_mul]
      congr 1
      have hb : 20000 * L * L * L + 20000 * L * L * L = 40000 * L * L * L := by
        have : 20000 * L * L * L = 20000 * (L * L * L) := by simp only [Nat.mul_assoc]
        rw [this, ← Nat.add_mul]
        have h40 : 20000 + 20000 = 40000 := rfl
        rw [h40]; simp only [Nat.mul_assoc]
      rw [hb]
    rw [h1]
    exact Nat.mul_le_mul_right M (Nat.le_mul_of_pos_left _ (by have := cDAGRule_ge_2000; omega))
  have hLL : 4000 * L + 2 * L ≤ 60000 * L * L * L := by
    have h1 : L ≤ L * L := Nat.le_mul_of_pos_right L hLpos
    have h2 : L * L ≤ L * L * L := Nat.le_mul_of_pos_right (L * L) hLpos
    have h3 : 4002 * L ≤ 4002 * (L * L * L) := Nat.mul_le_mul_left 4002 (Nat.le_trans h1 h2)
    have h4 : 4002 * (L * L * L) ≤ 60000 * (L * L * L) := Nat.mul_le_mul_right _ (by decide)
    calc 4000 * L + 2 * L = 4002 * L := (Nat.add_mul 4000 2 L).symm
      _ ≤ 60000 * (L * L * L) := Nat.le_trans h3 h4
      _ = 60000 * L * L * L := by simp only [Nat.mul_assoc]
  have hCge : 40000 * L * L * L + 4000 * L + 2 * L ≤ 100000 * L * L * L + 200 := by
    calc 40000 * L * L * L + 4000 * L + 2 * L
        = 40000 * L * L * L + (4000 * L + 2 * L) := Nat.add_assoc _ _ _
      _ ≤ 40000 * L * L * L + 60000 * L * L * L := Nat.add_le_add_left hLL _
      _ = 100000 * L * L * L := by
          have : 40000 * L * L * L = 40000 * (L * L * L) := by simp only [Nat.mul_assoc]
          have : 60000 * L * L * L = 60000 * (L * L * L) := by simp only [Nat.mul_assoc]
          rw [‹40000 * L * L * L = _›, ‹60000 * L * L * L = _›, ← Nat.add_mul]
          have h100 : 40000 + 60000 = 100000 := rfl
          rw [h100]; simp only [Nat.mul_assoc]
      _ ≤ 100000 * L * L * L + 200 := Nat.le_add_right _ 200
  calc _ ≤ (20000 * L * L * (L * M) + 20000 * L * L * (L * M) + 4000 * L * M) +
          (cDAGRule + 200) * (2 * L) * M := h_all
    _ ≤ (cDAGRule + 200) * (40000 * L * L * L + 4000 * L) * M + (cDAGRule + 200) * (2 * L) * M :=
        Nat.add_le_add_right hLsum _
    _ = (cDAGRule + 200) * (40000 * L * L * L + 4000 * L + 2 * L) * M := by
        rw [← Nat.add_mul, ← Nat.mul_add]
    _ ≤ (cDAGRule + 200) * (100000 * L * L * L + 200) * M :=
        Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hCge)

/-- Compile a `Σ^B_0` cut rule in `bformSequent`. -/
theorem dag_cut_compile (Γ Δ : List SigmaB0Form) (φ : SigmaB0Form)
    (h₁ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (φ :: Δ)))
    (h₂ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (φ :: Γ) Δ)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ Δ) := by
  obtain ⟨c₁, d₁, e₁, ih₁⟩ := h₁
  obtain ⟨c₂, d₂, e₂, ih₂⟩ := h₂
  let cOut := max (max c₁ c₂)
    (max φ.bformLogCoeff (max (bformListLogCoeff Γ) (bformListLogCoeff Δ)))
  let dB := max φ.bformDepthConst (max (bformListDepthConst Γ) (bformListDepthConst Δ))
  let lg := max (Nat.log2 (Γ.length + 1)) (Nat.log2 (Δ.length + 1))
  let dOut := max (max d₁ d₂) dB + lg + 70
  let eBase := max (max e₁ e₂)
    (max φ.bformSizeExp (max (bformListSizeExp Γ) (bformListSizeExp Δ)))
  let L := Γ.length + Δ.length + 4
  let C := 100000 * L * L * L + 200
  refine ⟨cOut, dOut, eBase + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  have hc1 : c₁ ≤ cOut := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hc2 : c₂ ≤ cOut := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hcf : φ.bformLogCoeff ≤ cOut := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hcg : bformListLogCoeff Γ ≤ cOut :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hcd : bformListLogCoeff Δ ≤ cOut :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hd1_le : d₁ ≤ dOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_add_right _ lg) (Nat.le_add_right _ 70))
  have hd2_le : d₂ ≤ dOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_add_right _ lg) (Nat.le_add_right _ 70))
  have h1 := ih₁ B D S d hB hS ρ E hρ hE
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc1) D) hd1_le) hd)
  have h2 := ih₂ B D S d hB hS ρ E hρ hE
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc2) D) hd2_le) hd)
  let Fφ := bformTranslate ρ E φ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  let D_all := D + cOut * (Nat.log2 B + 1) + dB
  have hDφ : Fφ.bDepth ≤ D_all := by
    have h0 := bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
    have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) hcf
    exact Nat.le_trans h0 (Nat.add_le_add (Nat.add_le_add_left hm D) (Nat.le_max_left _ _))
  have hDΓ : bMaxDepth FΓ ≤ D_all := by
    have h0 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
    have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) hcg
    have hb : bformListDepthConst Γ ≤ dB := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    exact Nat.le_trans h0 (Nat.add_le_add (Nat.add_le_add_left hm D) hb)
  have hDΔ : bMaxDepth FΔ ≤ D_all := by
    have h0 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ
    have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) hcd
    have hb : bformListDepthConst Δ ≤ dB := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    exact Nat.le_trans h0 (Nat.add_le_add (Nat.add_le_add_left hm D) hb)
  have hlenΓ : FΓ.length = Γ.length := List.length_map _
  have hlenΔ : FΔ.length = Δ.length := List.length_map _
  have hlogG : Nat.log2 FΓ.length ≤ lg := by
    rw [hlenΓ]; exact Nat.le_trans (nat_log2_mono (Nat.le_succ _)) (Nat.le_max_left _ _)
  have hlogD : Nat.log2 FΔ.length ≤ lg := by
    rw [hlenΔ]; exact Nat.le_trans (nat_log2_mono (Nat.le_succ _)) (Nat.le_max_right _ _)
  have hlogG1 : Nat.log2 (FΓ.length + 1) ≤ lg := by rw [hlenΓ]; exact Nat.le_max_left _ _
  have hlogD1 : Nat.log2 (FΔ.length + 1) ≤ lg := by rw [hlenΔ]; exact Nat.le_max_right _ _
  have hDH : (bBigAnd FΓ).bDepth ≤ D_all + lg + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by rw [Nat.add_comm D_all lg]; exact Nat.add_le_add_right (Nat.add_le_add hlogG hDΓ) 1)
  have hDQ : (balOr FΔ).bDepth ≤ D_all + lg + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by rw [Nat.add_comm D_all lg]; exact Nat.add_le_add_right (Nat.add_le_add hlogD hDΔ) 1)
  have hDall_d : D_all + lg + 70 ≤ d := by
    have h1' : dB ≤ max (max d₁ d₂) dB := Nat.le_max_right _ _
    have h2' : D_all ≤ D + cOut * (Nat.log2 B + 1) + max (max d₁ d₂) dB :=
      Nat.add_le_add_left h1' _
    have h3' := Nat.add_le_add_right (Nat.add_le_add_right h2' lg) 70
    have h4' : D + cOut * (Nat.log2 B + 1) + max (max d₁ d₂) dB + lg + 70 =
        D + cOut * (Nat.log2 B + 1) + dOut := by
      dsimp only [dOut]
      rw [Nat.add_assoc (D + cOut * (Nat.log2 B + 1)),
        Nat.add_assoc (D + cOut * (Nat.log2 B + 1))]
    exact Nat.le_trans h3' (h4' ▸ hd)
  have hd_u1 : max (bBigAnd FΓ).bDepth (max Fφ.bDepth (bMaxDepth FΔ) + Nat.log2 (FΔ.length + 1) + 2) +
      28 ≤ d := by
    have hm1 : (bBigAnd FΓ).bDepth ≤ D_all + lg + 2 := Nat.le_trans hDH (Nat.le_succ _)
    have hm2 : max Fφ.bDepth (bMaxDepth FΔ) + Nat.log2 (FΔ.length + 1) + 2 ≤ D_all + lg + 2 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.max_le.mpr ⟨hDφ, hDΔ⟩) hlogD1) 2
    have htot := Nat.add_le_add_right (Nat.max_le.mpr ⟨hm1, hm2⟩) 28
    exact Nat.le_trans htot (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) hDall_d)
  have hd_u2 : max (balOr FΔ).bDepth (max Fφ.bDepth (bMaxDepth FΓ) + Nat.log2 (FΓ.length + 1) + 2) +
      28 ≤ d := by
    have hm1 : (balOr FΔ).bDepth ≤ D_all + lg + 2 := Nat.le_trans hDQ (Nat.le_succ _)
    have hm2 : max Fφ.bDepth (bMaxDepth FΓ) + Nat.log2 (FΓ.length + 1) + 2 ≤ D_all + lg + 2 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.max_le.mpr ⟨hDφ, hDΓ⟩) hlogG1) 2
    have htot := Nat.add_le_add_right (Nat.max_le.mpr ⟨hm1, hm2⟩) 28
    exact Nat.le_trans htot (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) hDall_d)
  have hd_cut : max (bBigAnd FΓ).bDepth (max Fφ.bDepth (balOr FΔ).bDepth) + 60 ≤ d := by
    have hφ1 : Fφ.bDepth ≤ D_all + lg + 1 :=
      Nat.le_trans hDφ (Nat.le_trans (Nat.le_add_right _ lg) (Nat.le_succ _))
    have htot := Nat.add_le_add_right (Nat.max_le.mpr ⟨hDH, Nat.max_le.mpr ⟨hφ1, hDQ⟩⟩) 60
    exact Nat.le_trans htot (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _) hDall_d)
  have hu1 := dag_uncons_balOr_R (show DAGDerives d (B ^ e₁ * S) (.imp (bBigAnd FΓ) (balOr (Fφ :: FΔ))) from h1) hd_u1
  have hu2 := dag_uncons_bBigAnd_L (show DAGDerives d (B ^ e₂ * S) (.imp (bBigAnd (Fφ :: FΓ)) (balOr FΔ)) from h2) hd_u2
  have hcut := dag_seq_cut_core hu1 hu2 hd_cut
  refine hcut.mono (Nat.le_refl d) ?_
  let M := B ^ eBase * S
  have hB1 : 1 ≤ B := Nat.le_trans (by decide : 1 ≤ 2) hB
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hB1) hS
  have he1 : e₁ ≤ eBase := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have he2 : e₂ ≤ eBase := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hef : φ.bformSizeExp ≤ eBase := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have heg : bformListSizeExp Γ ≤ eBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hed : bformListSizeExp Δ ≤ eBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hS1 : B ^ e₁ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he1)
  have hS2 : B ^ e₂ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he2)
  have hSφ : Fφ.bSize ≤ M :=
    Nat.le_trans (bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 hef))
  have hSΓ : bSumSize FΓ ≤ Γ.length * M :=
    Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 heg)))
  have hSΔ : bSumSize FΔ ≤ Δ.length * M :=
    Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 hed)))
  have hSH := bSize_bBigAnd_le FΓ
  have hSQ := bSize_balOr_le FΔ
  have hSΓ' : bSumSize FΓ ≤ FΓ.length * M := by rw [hlenΓ]; exact hSΓ
  have hSΔ' : bSumSize FΔ ≤ FΔ.length * M := by rw [hlenΔ]; exact hSΔ
  have hBG' : (bBigAnd FΓ).bSize ≤ 2 * FΓ.length * M + M := by
    have h := Nat.mul_le_mul_left 2 hSΓ'; rw [← Nat.mul_assoc] at h
    exact Nat.le_trans hSH (Nat.add_le_add h hMpos)
  have hBD' : (balOr FΔ).bSize ≤ 2 * FΔ.length * M + M := by
    have h := Nat.mul_le_mul_left 2 hSΔ'; rw [← Nat.mul_assoc] at h
    exact Nat.le_trans hSQ (Nat.add_le_add h hMpos)
  have h_raw := dag_cut_size_helper (B ^ e₁ * S) (B ^ e₂ * S) M FΓ.length FΔ.length L
    Fφ.bSize (bSumSize FΓ) (bSumSize FΔ) (bBigAnd FΓ).bSize (balOr FΔ).bSize
    (by dsimp only [L]; rw [hlenΓ, hlenΔ])
    hMpos hS1 hS2 hSφ hSΓ' hSΔ' hBG' hBD'
  have h_fin := dag_const_rule_pow_le (eBase := eBase) (C := C) (S := S) hB
    (Nat.le_trans (by decide : 1 ≤ 200) (Nat.le_add_left 200 _))
  dsimp only [C, M] at h_fin
  exact Nat.le_trans h_raw h_fin

/-- Generic unary propositional rule compiler on `bformSequent`. -/
private theorem dag_unary_prop_compile {Γ₁ Γ₂ Δ₁ Δ₂ : List SigmaB0Form}
    (step : ∀ {d s₁ : Nat} (ρ : Nat → Nat) (E : Nat → List BForm),
      max (max (bMaxDepth (Γ₁.map (bformTranslate ρ E))) (bMaxDepth (Δ₁.map (bformTranslate ρ E))))
        (max (bMaxDepth (Γ₂.map (bformTranslate ρ E))) (bMaxDepth (Δ₂.map (bformTranslate ρ E)))) +
        max (max (Nat.log2 (Γ₁.length + 1)) (Nat.log2 (Γ₂.length + 1)))
          (max (Nat.log2 (Δ₁.length + 1)) (Nat.log2 (Δ₂.length + 1))) + 70 ≤ d →
      DAGDerives d s₁ (bformSequent ρ E Γ₁ Δ₁) →
      DAGDerives d (s₁ + 40000 * (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 5) *
          (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 5) * (cDAGRule + 200) *
          (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
            bSumSize (Γ₂.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4))
        (bformSequent ρ E Γ₂ Δ₂))
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ₁ Δ₁)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ₂ Δ₂) := by
  obtain ⟨c₁, d₁, e₁, ih⟩ := h
  let cOut := max c₁ (max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
    (max (bformListLogCoeff Δ₁) (bformListLogCoeff Δ₂)))
  let dBase := max d₁ (max (max (bformListDepthConst Γ₁) (bformListDepthConst Γ₂))
    (max (bformListDepthConst Δ₁) (bformListDepthConst Δ₂)))
  let lMax := max (max (Nat.log2 (Γ₁.length + 1)) (Nat.log2 (Γ₂.length + 1)))
    (max (Nat.log2 (Δ₁.length + 1)) (Nat.log2 (Δ₂.length + 1)))
  let dOut := dBase + lMax + 70
  let eBase := max e₁ (max (max (bformListSizeExp Γ₁) (bformListSizeExp Γ₂))
    (max (bformListSizeExp Δ₁) (bformListSizeExp Δ₂)))
  let L := Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 5
  let C := 40000 * L * L * (L + 4) + 2
  refine ⟨cOut, dOut, eBase + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  have hc0 : c₁ ≤ cOut := Nat.le_max_left _ _
  have hcG1 : bformListLogCoeff Γ₁ ≤ cOut :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hcG2 : bformListLogCoeff Γ₂ ≤ cOut :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hcD1 : bformListLogCoeff Δ₁ ≤ cOut :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hcD2 : bformListLogCoeff Δ₂ ≤ cOut :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hd0 : d₁ ≤ dOut :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_add_right _ lMax) (Nat.le_add_right _ 70))
  have hd_Base1 : bformListDepthConst Γ₁ ≤ dBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hd_Base2 : bformListDepthConst Γ₂ ≤ dBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hd_Base3 : bformListDepthConst Δ₁ ≤ dBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hd_Base4 : bformListDepthConst Δ₂ ≤ dBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hc1 : D + c₁ * (Nat.log2 B + 1) + d₁ ≤ d :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc0) D) hd0) hd
  have h1 := ih B D S d hB hS ρ E hρ hE hc1
  have hDG1 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₁)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcG1) D) hd_Base1)
  have hDG2 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₂)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcG2) D) hd_Base2)
  have hDD1 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ₁)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcD1) D) hd_Base3)
  have hDD2 := Nat.le_trans (bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ₂)
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcD2) D) hd_Base4)
  have hD_mx := Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hDG1, hDD1⟩, Nat.max_le.mpr ⟨hDG2, hDD2⟩⟩
  have hd_step : max (max (bMaxDepth (Γ₁.map (bformTranslate ρ E)))
      (bMaxDepth (Δ₁.map (bformTranslate ρ E))))
      (max (bMaxDepth (Γ₂.map (bformTranslate ρ E)))
      (bMaxDepth (Δ₂.map (bformTranslate ρ E)))) +
      max (max (Nat.log2 (Γ₁.length + 1)) (Nat.log2 (Γ₂.length + 1)))
        (max (Nat.log2 (Δ₁.length + 1)) (Nat.log2 (Δ₂.length + 1))) + 70 ≤ d := by
    have hD_le := Nat.add_le_add_right (Nat.add_le_add_right hD_mx lMax) 70
    rw [Nat.add_assoc (D + cOut * _) dBase lMax,
      Nat.add_assoc (D + cOut * _) (dBase + lMax) 70] at hD_le
    exact Nat.le_trans hD_le hd
  refine (step ρ E hd_step h1).mono (Nat.le_refl d) ?_
  let M := B ^ eBase * S
  have hB1 : 1 ≤ B := Nat.le_trans (by decide : 1 ≤ 2) hB
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos hB1) hS
  have he0 : e₁ ≤ eBase := Nat.le_max_left _ _
  have heG1 : bformListSizeExp Γ₁ ≤ eBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have heG2 : bformListSizeExp Γ₂ ≤ eBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have heD1 : bformListSizeExp Δ₁ ≤ eBase :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have heD2 : bformListSizeExp Δ₂ ≤ eBase :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hS1 : B ^ e₁ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 he0)
  have hSG1 : bSumSize (Γ₁.map (bformTranslate ρ E)) ≤ Γ₁.length * M :=
    Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ₁)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 heG1)))
  have hSD1 : bSumSize (Δ₁.map (bformTranslate ρ E)) ≤ Δ₁.length * M :=
    Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ₁)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 heD1)))
  have hSG2 : bSumSize (Γ₂.map (bformTranslate ρ E)) ≤ Γ₂.length * M :=
    Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ₂)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 heG2)))
  have hSD2 : bSumSize (Δ₂.map (bformTranslate ρ E)) ≤ Δ₂.length * M :=
    Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ₂)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right hB1 heD2)))
  have hsum : bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
      bSumSize (Γ₂.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4 ≤
      (L + 4) * M := by
    have h4 : 4 ≤ 4 * M := Nat.le_mul_of_pos_right 4 hMpos
    have hs0 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSG1 hSD1) hSG2) hSD2) h4
    have hs1 : bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
        bSumSize (Γ₂.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4 ≤
        (Γ₁.length + Δ₁.length + Γ₂.length + Δ₂.length + 4) * M := by
      simpa only [Nat.add_mul] using hs0
    have hLen : Γ₁.length + Δ₁.length + Γ₂.length + Δ₂.length + 4 ≤ L + 4 := by
      dsimp only [L]
      refine Nat.add_le_add_right ?_ 4
      rw [Nat.add_right_comm Γ₁.length Δ₁.length Γ₂.length,
        Nat.add_assoc (Γ₁.length + Γ₂.length) Δ₁.length Δ₂.length]
      exact Nat.le_add_right _ 5
    exact Nat.le_trans hs1 (Nat.mul_le_mul_right M hLen)
  have hadd : B ^ e₁ * S + 40000 * L * L * (cDAGRule + 200) *
      (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
        bSumSize (Γ₂.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4) ≤
      (cDAGRule + 200) * C * M := by
    have hM1 : M ≤ (cDAGRule + 200) * 1 * M := by
      rw [Nat.mul_one]
      exact Nat.le_mul_of_pos_left M (Nat.le_trans (by decide : 1 ≤ 200) (Nat.le_add_left 200 _))
    have hmul : 40000 * L * L * (cDAGRule + 200) * ((L + 4) * M) =
        (cDAGRule + 200) * (40000 * L * L * (L + 4)) * M := by
      simp only [Nat.mul_assoc]; ac_rfl
    have h1 := Nat.mul_le_mul_left (40000 * L * L * (cDAGRule + 200)) hsum
    have hC1 : 1 + 40000 * L * L * (L + 4) ≤ C := by
      dsimp only [C]; rw [Nat.add_comm 1 _]; exact Nat.add_le_add_left (by decide : 1 ≤ 2) _
    calc B ^ e₁ * S + 40000 * L * L * (cDAGRule + 200) *
          (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
            bSumSize (Γ₂.map (bformTranslate ρ E)) + bSumSize (Δ₂.map (bformTranslate ρ E)) + 4)
        ≤ M + (cDAGRule + 200) * (40000 * L * L * (L + 4)) * M :=
          Nat.add_le_add hS1 (Nat.le_trans h1 (le_of_eq hmul))
      _ ≤ (cDAGRule + 200) * 1 * M + (cDAGRule + 200) * (40000 * L * L * (L + 4)) * M :=
          Nat.add_le_add_right hM1 _
      _ = (cDAGRule + 200) * (1 + 40000 * L * L * (L + 4)) * M := by
          rw [← Nat.add_mul, ← Nat.mul_add]
      _ ≤ (cDAGRule + 200) * C * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hC1)
  have hCpos : 1 ≤ C := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
  exact Nat.le_trans hadd (dag_const_rule_pow_le hB hCpos)

/-- Generic binary propositional rule compiler on `bformSequent`. -/
private theorem dag_binary_prop_compile {Γ₁ Γ₂ Γ₃ Δ₁ Δ₂ Δ₃ : List SigmaB0Form}
    (step : ∀ {d s₁ s₂ : Nat} (ρ : Nat → Nat) (E : Nat → List BForm),
      max (max (bMaxDepth (Γ₁.map (bformTranslate ρ E))) (bMaxDepth (Δ₁.map (bformTranslate ρ E))))
        (max (max (bMaxDepth (Γ₂.map (bformTranslate ρ E))) (bMaxDepth (Δ₂.map (bformTranslate ρ E))))
          (max (bMaxDepth (Γ₃.map (bformTranslate ρ E))) (bMaxDepth (Δ₃.map (bformTranslate ρ E))))) +
        max (max (Nat.log2 (Γ₁.length + 1)) (Nat.log2 (Γ₂.length + 1)))
          (max (Nat.log2 (Γ₃.length + 1))
            (max (Nat.log2 (Δ₁.length + 1)) (max (Nat.log2 (Δ₂.length + 1)) (Nat.log2 (Δ₃.length + 1))))) +
        70 ≤ d →
      DAGDerives d s₁ (bformSequent ρ E Γ₁ Δ₁) →
      DAGDerives d s₂ (bformSequent ρ E Γ₂ Δ₂) →
      DAGDerives d (s₁ + s₂ + 80000 *
          (Γ₁.length + Γ₂.length + Γ₃.length + Δ₁.length + Δ₂.length + Δ₃.length + 6) *
          (Γ₁.length + Γ₂.length + Γ₃.length + Δ₁.length + Δ₂.length + Δ₃.length + 6) *
          (cDAGRule + 200) *
          (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
            bSumSize (Γ₃.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
            bSumSize (Δ₂.map (bformTranslate ρ E)) + bSumSize (Δ₃.map (bformTranslate ρ E)) + 6))
        (bformSequent ρ E Γ₃ Δ₃))
    (h₁ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ₁ Δ₁))
    (h₂ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ₂ Δ₂)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ₃ Δ₃) := by
  obtain ⟨c₁, d₁, e₁, ih₁⟩ := h₁
  obtain ⟨c₂, d₂, e₂, ih₂⟩ := h₂
  let cLists := max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
    (max (bformListLogCoeff Γ₃)
      (max (bformListLogCoeff Δ₁) (max (bformListLogCoeff Δ₂) (bformListLogCoeff Δ₃))))
  let dLists := max (max (bformListDepthConst Γ₁) (bformListDepthConst Γ₂))
    (max (bformListDepthConst Γ₃)
      (max (bformListDepthConst Δ₁) (max (bformListDepthConst Δ₂) (bformListDepthConst Δ₃))))
  let lLists := max (max (Nat.log2 (Γ₁.length + 1)) (Nat.log2 (Γ₂.length + 1)))
    (max (Nat.log2 (Γ₃.length + 1))
      (max (Nat.log2 (Δ₁.length + 1)) (max (Nat.log2 (Δ₂.length + 1)) (Nat.log2 (Δ₃.length + 1)))))
  let eLists := max (max (bformListSizeExp Γ₁) (bformListSizeExp Γ₂))
    (max (bformListSizeExp Γ₃)
      (max (bformListSizeExp Δ₁) (max (bformListSizeExp Δ₂) (bformListSizeExp Δ₃))))
  let cOut := max (max c₁ c₂) cLists
  let dOut := max (max d₁ d₂) dLists + lLists + 70
  let eBase := max (max e₁ e₂) eLists
  let L := Γ₁.length + Γ₂.length + Γ₃.length + Δ₁.length + Δ₂.length + Δ₃.length + 6
  let C := 80000 * L * L * (L + 6) + 4
  refine ⟨cOut, dOut, eBase + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  have h1 := ih₁ B D S d hB hS ρ E hρ hE (by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_trans (Nat.le_max_left c₁ c₂) (Nat.le_max_left (max c₁ c₂) cLists))
    have hd1 : d₁ ≤ max (max d₁ d₂) dLists := Nat.le_trans (Nat.le_max_left d₁ d₂) (Nat.le_max_left _ dLists)
    dsimp only [cOut, dOut] at *
    omega)
  have h2 := ih₂ B D S d hB hS ρ E hρ hE (by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_trans (Nat.le_max_right c₁ c₂) (Nat.le_max_left (max c₁ c₂) cLists))
    have hd2 : d₂ ≤ max (max d₁ d₂) dLists := Nat.le_trans (Nat.le_max_right d₁ d₂) (Nat.le_max_left _ dLists)
    dsimp only [cOut, dOut] at *
    omega)
  have hDG1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₁
  have hDG2 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₂
  have hDG3 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₃
  have hDD1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ₁
  have hDD2 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ₂
  have hDD3 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Δ₃
  have hcG1 : bformListLogCoeff Γ₁ ≤ cOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have hcG2 : bformListLogCoeff Γ₂ ≤ cOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have hcG3 : bformListLogCoeff Γ₃ ≤ cOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have hcD1 : bformListLogCoeff Δ₁ ≤ cOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (Nat.le_max_right _ _)
  have hcD2 : bformListLogCoeff Δ₂ ≤ cOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) (Nat.le_max_right _ _)
  have hcD3 : bformListLogCoeff Δ₃ ≤ cOut :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) (Nat.le_max_right _ _)
  have hdG1 : bformListDepthConst Γ₁ ≤ dLists :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hdG2 : bformListDepthConst Γ₂ ≤ dLists :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hdG3 : bformListDepthConst Γ₃ ≤ dLists :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hdD1 : bformListDepthConst Δ₁ ≤ dLists :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hdD2 : bformListDepthConst Δ₂ ≤ dLists :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hdD3 : bformListDepthConst Δ₃ ≤ dLists :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  let Dbase := D + cOut * (Nat.log2 B + 1) + dLists
  have ha1 : bMaxDepth (Γ₁.map (bformTranslate ρ E)) ≤ Dbase := by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) hcG1; dsimp only [Dbase]; omega
  have ha2 : bMaxDepth (Δ₁.map (bformTranslate ρ E)) ≤ Dbase := by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) hcD1; dsimp only [Dbase]; omega
  have ha3 : bMaxDepth (Γ₂.map (bformTranslate ρ E)) ≤ Dbase := by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) hcG2; dsimp only [Dbase]; omega
  have ha4 : bMaxDepth (Δ₂.map (bformTranslate ρ E)) ≤ Dbase := by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) hcD2; dsimp only [Dbase]; omega
  have ha5 : bMaxDepth (Γ₃.map (bformTranslate ρ E)) ≤ Dbase := by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) hcG3; dsimp only [Dbase]; omega
  have ha6 : bMaxDepth (Δ₃.map (bformTranslate ρ E)) ≤ Dbase := by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) hcD3; dsimp only [Dbase]; omega
  have hd_step : max (max (bMaxDepth (Γ₁.map (bformTranslate ρ E))) (bMaxDepth (Δ₁.map (bformTranslate ρ E))))
      (max (max (bMaxDepth (Γ₂.map (bformTranslate ρ E))) (bMaxDepth (Δ₂.map (bformTranslate ρ E))))
        (max (bMaxDepth (Γ₃.map (bformTranslate ρ E))) (bMaxDepth (Δ₃.map (bformTranslate ρ E))))) +
      lLists + 70 ≤ d := by
    have hmx := Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha1, ha2⟩,
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ha3, ha4⟩, Nat.max_le.mpr ⟨ha5, ha6⟩⟩⟩
    have hdl : dLists ≤ max (max d₁ d₂) dLists := Nat.le_max_right _ _
    dsimp only [Dbase, dOut] at hmx hd
    omega
  refine (step ρ E hd_step h1 h2).mono (Nat.le_refl d) ?_
  let M := B ^ eBase * S
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hS1 : B ^ e₁ * S ≤ M := Nat.mul_le_mul_right S
    (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hS2 : B ^ e₂ * S ≤ M := Nat.mul_le_mul_right S
    (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have heG1 : bformListSizeExp Γ₁ ≤ eBase := Nat.le_trans
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have heG2 : bformListSizeExp Γ₂ ≤ eBase := Nat.le_trans
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have heG3 : bformListSizeExp Γ₃ ≤ eBase := Nat.le_trans
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have heD1 : bformListSizeExp Δ₁ ≤ eBase := Nat.le_trans
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    (Nat.le_max_right _ _)
  have heD2 : bformListSizeExp Δ₂ ≤ eBase := Nat.le_trans
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) (Nat.le_max_right _ _)
  have heD3 : bformListSizeExp Δ₃ ≤ eBase := Nat.le_trans
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) (Nat.le_max_right _ _)
  have hSG1 := Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ₁)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heG1)))
  have hSG2 := Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ₂)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heG2)))
  have hSG3 := Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ₃)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heG3)))
  have hSD1 := Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ₁)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heD1)))
  have hSD2 := Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ₂)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heD2)))
  have hSD3 := Nat.le_trans (bSumSize_map_bformTranslate_le hB hS ρ hρ hE Δ₃)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heD3)))
  have hsum : bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
      bSumSize (Γ₃.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
      bSumSize (Δ₂.map (bformTranslate ρ E)) + bSumSize (Δ₃.map (bformTranslate ρ E)) + 6 ≤
      (L + 6) * M := by
    have h6 : 6 ≤ 6 * M := Nat.le_mul_of_pos_right 6 hMpos
    have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hSG1 hSG2) hSG3) hSD1) hSD2) (Nat.add_le_add hSD3 h6)
    have hLM : Γ₁.length * M + Γ₂.length * M + Γ₃.length * M +
        Δ₁.length * M + Δ₂.length * M + (Δ₃.length * M + 6 * M) = L * M := by
      dsimp only [L]; simp only [Nat.add_mul]; ac_rfl
    have hLadd : L * M ≤ (L + 6) * M := Nat.mul_le_mul_right M (Nat.le_add_right L 6)
    exact Nat.le_trans hs (Nat.le_trans (le_of_eq hLM) hLadd)
  have hadd : B ^ e₁ * S + B ^ e₂ * S + 80000 * L * L * (cDAGRule + 200) *
      (bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
        bSumSize (Γ₃.map (bformTranslate ρ E)) + bSumSize (Δ₁.map (bformTranslate ρ E)) +
        bSumSize (Δ₂.map (bformTranslate ρ E)) + bSumSize (Δ₃.map (bformTranslate ρ E)) + 6) ≤
      (cDAGRule + 200) * C * M := by
    have hM2 : 2 * M ≤ (cDAGRule + 200) * 2 * M :=
      Nat.mul_le_mul_right M (Nat.le_mul_of_pos_left 2 (by have := cDAGRule_ge_2000; omega))
    have hmul : 80000 * L * L * (cDAGRule + 200) * ((L + 6) * M) =
        (cDAGRule + 200) * (80000 * L * L * (L + 6)) * M := by
      simp only [Nat.mul_assoc]; ac_rfl
    have h1 := Nat.mul_le_mul_left (80000 * L * L * (cDAGRule + 200)) hsum
    have hC2 : 2 + 80000 * L * L * (L + 6) ≤ C := by
      dsimp only [C]; generalize 80000 * L * L * (L + 6) = X; omega
    calc B ^ e₁ * S + B ^ e₂ * S + 80000 * L * L * (cDAGRule + 200) * _
        ≤ 2 * M + (cDAGRule + 200) * (80000 * L * L * (L + 6)) * M :=
          Nat.add_le_add (by omega) (Nat.le_trans h1 (le_of_eq hmul))
      _ ≤ (cDAGRule + 200) * 2 * M + (cDAGRule + 200) * (80000 * L * L * (L + 6)) * M :=
          Nat.add_le_add_right hM2 _
      _ = (cDAGRule + 200) * (2 + 80000 * L * L * (L + 6)) * M := by
          rw [← Nat.add_mul, ← Nat.mul_add]
      _ ≤ (cDAGRule + 200) * C * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hC2)
  have hCpos : 1 ≤ C := by dsimp only [C]; omega
  exact Nat.le_trans hadd (dag_const_rule_pow_le hB hCpos)

/-- Size arithmetic helper for unary `uncons`/`core`/`cons` wrappers. -/
private theorem dag_unary_wrap_bound {s₁ A B L S : Nat}
    (_hc : 200 ≤ cDAGRule)
    (h1 : A ≤ (20000 * (L + 3) * (L + 3) + 2000) * (S + 4))
    (h2 : B ≤ (20000 * (L + 3) * (L + 3) + 2000) * (S + 4)) :
    ∀ C₁ C₂ : Nat, C₁ ≤ A → C₂ ≤ B →
      ∀ D : Nat, D ≤ (cDAGRule + 20) * (3 * S + 4) + 20 →
        s₁ + C₁ + D + C₂ ≤
          s₁ + 40000 * (L + 5) * (L + 5) * (cDAGRule + 200) * (S + 4) := by
  intro C₁ C₂ hC1 hC2 D hD
  have hsum : C₁ + D + C₂ ≤ (40000 * (L + 5) * (L + 5) + 4000) * (S + 4) +
      (cDAGRule + 20) * (3 * (S + 4)) + 20 := by
    let Q := 20000 * (L + 3) * (L + 3) + 2000
    have hQ : Q + Q ≤ 40000 * (L + 5) * (L + 5) + 4000 := by
      have h35 : (L + 3) * (L + 3) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul (by omega) (by omega)
      have h40 := Nat.mul_le_mul_left 40000 h35
      have hQ1 : Q + Q = 40000 * ((L + 3) * (L + 3)) + 4000 := by
        dsimp only [Q]; simp only [Nat.mul_assoc]; generalize (L + 3) * (L + 3) = T; omega
      have h45 : 40000 * ((L + 5) * (L + 5)) = 40000 * (L + 5) * (L + 5) := by
        rw [Nat.mul_assoc]
      calc Q + Q = 40000 * ((L + 3) * (L + 3)) + 4000 := hQ1
        _ ≤ 40000 * ((L + 5) * (L + 5)) + 4000 := Nat.add_le_add_right h40 4000
        _ = 40000 * (L + 5) * (L + 5) + 4000 := by rw [h45]
    have ha : (20000 * (L + 3) * (L + 3) + 2000) * (S + 4) +
        (20000 * (L + 3) * (L + 3) + 2000) * (S + 4) ≤
        (40000 * (L + 5) * (L + 5) + 4000) * (S + 4) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (S + 4) hQ
    have hb : 3 * S + 4 ≤ 3 * (S + 4) := by omega
    have := Nat.mul_le_mul_left (cDAGRule + 20) hb
    omega
  have h1s : 1 ≤ S + 4 := by omega
  have h40 : (40000 * (L + 5) * (L + 5) + 4000) * (S + 4) +
      (cDAGRule + 20) * (3 * (S + 4)) + 20 ≤
      40000 * (L + 5) * (L + 5) * (cDAGRule + 200) * (S + 4) := by
    let W := 40000 * (L + 5) * (L + 5)
    have hL25 : 25 ≤ (L + 5) * (L + 5) := Nat.mul_le_mul (by omega : 5 ≤ L + 5) (by omega : 5 ≤ L + 5)
    have hbig : 1000000 ≤ W := by
      dsimp only [W]; rw [Nat.mul_assoc]
      exact Nat.le_trans (by decide : 1000000 ≤ 40000 * 25) (Nat.mul_le_mul_left 40000 hL25)
    have hc200 : 200 ≤ cDAGRule + 200 := by omega
    have h3 : W * 1 + 20 * (cDAGRule + 200) ≤ W * (cDAGRule + 200) := by
      have hsub : 20 * (cDAGRule + 200) ≤ 1000000 * (cDAGRule + 200 - 1) := by
        clear W hL25 hbig; omega
      have hw1 : 1000000 * (cDAGRule + 200 - 1) ≤ W * (cDAGRule + 200 - 1) :=
        Nat.mul_le_mul_right _ hbig
      have hsp : W * (cDAGRule + 200) = W * 1 + W * (cDAGRule + 200 - 1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      rw [hsp]; exact Nat.add_le_add_left (Nat.le_trans hsub hw1) _
    have hcd : W + 4000 + (cDAGRule + 20) * 3 + 20 ≤ W * (cDAGRule + 200) := by
      have h4 : (cDAGRule + 20) * 3 + 4020 ≤ 20 * (cDAGRule + 200) := by
        clear W hL25 hbig h3; omega
      calc W + 4000 + (cDAGRule + 20) * 3 + 20
          = W * 1 + ((cDAGRule + 20) * 3 + 4020) := by rw [Nat.mul_one]; omega
        _ ≤ W * 1 + 20 * (cDAGRule + 200) := Nat.add_le_add_left h4 _
        _ ≤ W * (cDAGRule + 200) := h3
    have h20 : 20 ≤ 20 * (S + 4) := Nat.le_mul_of_pos_right 20 h1s
    calc (W + 4000) * (S + 4) + (cDAGRule + 20) * (3 * (S + 4)) + 20
        ≤ (W + 4000) * (S + 4) + ((cDAGRule + 20) * 3) * (S + 4) + 20 * (S + 4) := by
          rw [← Nat.mul_assoc]; exact Nat.add_le_add_left h20 _
      _ = (W + 4000 + (cDAGRule + 20) * 3 + 20) * (S + 4) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
      _ ≤ W * (cDAGRule + 200) * (S + 4) := Nat.mul_le_mul_right (S + 4) hcd
  clear h1 h2 hC1 hC2 hD h1s
  omega

/-- Helper bound for one `uncons`/`cons` step in unary and binary wrappers. -/
private theorem dag_wrap_term_le {len L a b q S : Nat}
    (hlen : len ≤ L) (ha : a + b + 2 ≤ S + 4) (hq : q ≤ 2 * S + 1) :
    20000 * (len + 3) * (len + 3) * (a + b + 2) + 90 * q + 500 * (a + b + 4) ≤
      (20000 * (L + 3) * (L + 3) + 2000) * (S + 4) := by
  have h1 : 20000 * (len + 3) * (len + 3) * (a + b + 2) ≤
      20000 * (L + 3) * (L + 3) * (S + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 (by omega)) (by omega)) ha
  have h2 : 90 * q + 500 * (a + b + 4) ≤ 2000 * (S + 4) := by clear h1 hlen; omega
  have h3 := Nat.add_le_add h1 h2
  rw [← Nat.add_mul] at h3
  rwa [Nat.add_assoc]

/-- Helper bound for one `uncons`/`cons` step inside `dag_binary_wrap_bound`. -/
private theorem dag_bin_wrap_term_le {len L a b q S : Nat}
    (hlen : len + 3 ≤ L) (ha : a + b + 2 ≤ S + 6) (hq : q ≤ 2 * S + 1) :
    20000 * (len + 3) * (len + 3) * (a + b + 2) + 90 * q + 500 * (a + b + 4) ≤
      (20000 * L * L + 2000) * (S + 6) := by
  have h1 : 20000 * (len + 3) * (len + 3) * (a + b + 2) ≤ 20000 * L * L * (S + 6) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20000 hlen) hlen) ha
  have h2 : 90 * q + 500 * (a + b + 4) ≤ 2000 * (S + 6) := by clear h1 hlen; omega
  have h3 := Nat.add_le_add h1 h2
  rw [← Nat.add_mul] at h3
  rwa [Nat.add_assoc]

/-- Size arithmetic helper for binary `uncons`/`core`/`cons` wrappers. -/
private theorem dag_binary_wrap_bound {s₁ s₂ C₁ C₂ C₃ D L S : Nat}
    (hc : 200 ≤ cDAGRule) (hL : 3 ≤ L)
    (h1 : C₁ ≤ (20000 * L * L + 2000) * (S + 6))
    (h2 : C₂ ≤ (20000 * L * L + 2000) * (S + 6))
    (h3 : C₃ ≤ (20000 * L * L + 2000) * (S + 6))
    (hD : D ≤ (cDAGRule + 20) * (4 * S + 6) + 20) :
    s₁ + C₁ + (s₂ + C₂) + D + C₃ ≤
      s₁ + s₂ + 80000 * L * L * (cDAGRule + 200) * (S + 6) := by
  have hsum : C₁ + C₂ + C₃ + D ≤ (60000 * L * L + 6000) * (S + 6) +
      (cDAGRule + 20) * (4 * (S + 6)) + 20 := by
    let Q := 20000 * L * L + 2000
    have hQ : Q + Q + Q = 60000 * L * L + 6000 := by
      dsimp only [Q]; simp only [Nat.mul_assoc]; generalize L * L = T; omega
    have ha : Q * (S + 6) + Q * (S + 6) + Q * (S + 6) =
        (60000 * L * L + 6000) * (S + 6) := by
      rw [← Nat.add_mul, ← Nat.add_mul, hQ]
    dsimp only [Q] at ha
    have hb : 4 * S + 6 ≤ 4 * (S + 6) := by omega
    have hD2 : D ≤ (cDAGRule + 20) * (4 * (S + 6)) + 20 :=
      Nat.le_trans hD (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) 20)
    clear Q hQ hb hD hL hc
    omega
  have hW : (60000 * L * L + 6000) * (S + 6) + (cDAGRule + 20) * (4 * (S + 6)) + 20 ≤
      80000 * L * L * (cDAGRule + 200) * (S + 6) := by
    let W := 80000 * L * L
    have h9 : 9 ≤ L * L := Nat.mul_le_mul hL hL
    have hbig : 720000 ≤ W := by
      dsimp only [W]; rw [Nat.mul_assoc]
      exact Nat.le_trans (by decide : 720000 ≤ 80000 * 9) (Nat.mul_le_mul_left 80000 h9)
    have hW6 : 60000 * L * L ≤ W := by
      dsimp only [W]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have h3 : W * 1 + 24 * (cDAGRule + 200) ≤ W * (cDAGRule + 200) := by
      have hsub : 24 * (cDAGRule + 200) ≤ 720000 * (cDAGRule + 200 - 1) := by
        clear W h9 hbig hW6; omega
      have hw1 : 720000 * (cDAGRule + 200 - 1) ≤ W * (cDAGRule + 200 - 1) :=
        Nat.mul_le_mul_right _ hbig
      have hsp : W * (cDAGRule + 200) = W * 1 + W * (cDAGRule + 200 - 1) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      rw [hsp]; exact Nat.add_le_add_left (Nat.le_trans hsub hw1) _
    have hcd : 60000 * L * L + 6000 + (cDAGRule + 20) * 4 + 20 ≤ W * (cDAGRule + 200) := by
      have h4 : (cDAGRule + 20) * 4 + 6020 ≤ 24 * (cDAGRule + 200) := by
        clear W h9 hbig hW6 h3; omega
      calc 60000 * L * L + 6000 + (cDAGRule + 20) * 4 + 20
          ≤ W * 1 + ((cDAGRule + 20) * 4 + 6020) := by rw [Nat.mul_one]; omega
        _ ≤ W * 1 + 24 * (cDAGRule + 200) := Nat.add_le_add_left h4 _
        _ ≤ W * (cDAGRule + 200) := h3
    have h1s : 1 ≤ S + 6 := by omega
    have h20 : 20 ≤ 20 * (S + 6) := Nat.le_mul_of_pos_right 20 h1s
    calc (60000 * L * L + 6000) * (S + 6) + (cDAGRule + 20) * (4 * (S + 6)) + 20
        ≤ (60000 * L * L + 6000) * (S + 6) + ((cDAGRule + 20) * 4) * (S + 6) + 20 * (S + 6) := by
          rw [← Nat.mul_assoc]; exact Nat.add_le_add_left h20 _
      _ = (60000 * L * L + 6000 + (cDAGRule + 20) * 4 + 20) * (S + 6) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
      _ ≤ W * (cDAGRule + 200) * (S + 6) := Nat.mul_le_mul_right (S + 6) hcd
  clear h1 h2 h3 hD; omega

/-- Left-associated size arithmetic helper for unary `uncons`/`core`/`cons` wrappers. -/
private theorem dag_unary_wrap_left {s₁ u₁ u₂ u₃ D₁ D₂ c₁ c₂ c₃ L S : Nat}
    (hc : 200 ≤ cDAGRule)
    (hu : u₁ + u₂ + u₃ ≤ (20000 * (L + 3) * (L + 3) + 2000) * (S + 4))
    (hc' : c₁ + c₂ + c₃ ≤ (20000 * (L + 3) * (L + 3) + 2000) * (S + 4))
    (hD : D₁ + D₂ ≤ (cDAGRule + 20) * (3 * S + 4) + 20) :
    s₁ + u₁ + u₂ + u₃ + D₁ + D₂ + c₁ + c₂ + c₃ ≤
      s₁ + 40000 * (L + 5) * (L + 5) * (cDAGRule + 200) * (S + 4) := by
  have hw := dag_unary_wrap_bound (s₁ := s₁) hc (Nat.le_refl _) (Nat.le_refl _)
    (u₁ + u₂ + u₃) (c₁ + c₂ + c₃) hu hc' (D₁ + D₂) hD
  calc s₁ + u₁ + u₂ + u₃ + D₁ + D₂ + c₁ + c₂ + c₃
      = s₁ + (u₁ + u₂ + u₃) + (D₁ + D₂) + (c₁ + c₂ + c₃) := by ac_rfl
    _ ≤ _ := hw

/-- Left-associated size arithmetic helper for binary `uncons`/`core`/`cons` wrappers. -/
private theorem dag_binary_wrap_left {s₁ s₂ u₁ u₂ u₃ v₁ v₂ v₃ D₁ D₂ c₁ c₂ c₃ L S : Nat}
    (hc : 200 ≤ cDAGRule) (hL : 3 ≤ L)
    (hu : u₁ + u₂ + u₃ ≤ (20000 * L * L + 2000) * (S + 6))
    (hv : v₁ + v₂ + v₃ ≤ (20000 * L * L + 2000) * (S + 6))
    (hc' : c₁ + c₂ + c₃ ≤ (20000 * L * L + 2000) * (S + 6))
    (hD : D₁ + D₂ ≤ (cDAGRule + 20) * (4 * S + 6) + 20) :
    s₁ + u₁ + u₂ + u₃ + (s₂ + v₁ + v₂ + v₃) + D₁ + D₂ + c₁ + c₂ + c₃ ≤
      s₁ + s₂ + 80000 * L * L * (cDAGRule + 200) * (S + 6) := by
  have hw := dag_binary_wrap_bound (s₁ := s₁) (s₂ := s₂) hc hL hu hv hc' hD
  calc s₁ + u₁ + u₂ + u₃ + (s₂ + v₁ + v₂ + v₃) + D₁ + D₂ + c₁ + c₂ + c₃
      = s₁ + (u₁ + u₂ + u₃) + (s₂ + (v₁ + v₂ + v₃)) + (D₁ + D₂) + (c₁ + c₂ + c₃) := by ac_rfl
    _ ≤ _ := hw

/-- Exponential bound `4000 * L * L ≤ 2 ^ (4 * L + 20)`. -/
private theorem mul_4000_le_pow : ∀ L : Nat, 4000 * L * L ≤ 2 ^ (4 * L + 20)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih := mul_4000_le_pow (k + 1)
      have h1 : k + 2 ≤ 2 * (k + 1) := by omega
      have hsq : (k + 2) * (k + 2) ≤ 4 * ((k + 1) * (k + 1)) := by
        calc (k + 2) * (k + 2) ≤ (2 * (k + 1)) * (2 * (k + 1)) := Nat.mul_le_mul h1 h1
          _ = 2 * 2 * ((k + 1) * (k + 1)) := by rw [Nat.mul_assoc, Nat.mul_left_comm (k + 1) 2, ← Nat.mul_assoc]
          _ = 4 * ((k + 1) * (k + 1)) := by rfl
      have h4 := Nat.mul_le_mul_left 4000 hsq
      have hleft : 4000 * (k + 2) * (k + 2) ≤ 16 * (4000 * (k + 1) * (k + 1)) := by
        calc 4000 * (k + 2) * (k + 2) = 4000 * ((k + 2) * (k + 2)) := Nat.mul_assoc _ _ _
          _ ≤ 4000 * (4 * ((k + 1) * (k + 1))) := h4
          _ = 16000 * ((k + 1) * (k + 1)) := by rw [← Nat.mul_assoc]
          _ ≤ 64000 * ((k + 1) * (k + 1)) := Nat.mul_le_mul_right _ (by decide)
          _ = 16 * (4000 * (k + 1) * (k + 1)) := by
              rw [Nat.mul_assoc 4000, ← Nat.mul_assoc 16 4000]
      have h24 : 16 * (4000 * (k + 1) * (k + 1)) ≤ 2 ^ 4 * 2 ^ (4 * (k + 1) + 20) :=
        Nat.mul_le_mul (by decide) ih
      have hpow : 2 ^ 4 * 2 ^ (4 * (k + 1) + 20) = 2 ^ (4 * (k + 2) + 20) := by
        rw [← Nat.pow_add]; congr 1; omega
      exact Nat.le_trans hleft (Nat.le_trans h24 (le_of_eq hpow))

private theorem list_all_false_idx {α : Type*} (p : α → Bool) :
    ∀ xs : List α, xs.all p = false → ∃ i : Fin xs.length, p xs[i] = false
  | [], h => by simp at h
  | a :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with ha | hrest
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, ha⟩
      · obtain ⟨j, hjf⟩ := list_all_false_idx p xs hrest
        exact ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, hjf⟩

/-- Arithmetic-only sequent axiom compilation in `DAGDerives`. -/
theorem dag_seq_basicArith_compile {Γ Δ : List SigmaB0Form}
    (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
    (hvalid : ∀ ρ L : Nat → Nat,
      (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satArithAtom ρ L δ = true) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ Δ) := by
  let L := Γ.length + Δ.length + 2
  refine ⟨0, max (Nat.log2 Γ.length) (Nat.log2 Δ.length) + 32, 4 * L + 20,
    fun B D S d hB hS ρ E _ _ hd => ?_⟩
  have hmem_tr : ∀ φ, φ.isArithAtom = true →
      bformTranslate ρ E φ = if satArithAtom ρ (fun U => (E U).length) φ then .top else .bot :=
    fun φ ha => by cases φ <;> simp [SigmaB0Form.isArithAtom] at ha <;> rfl
  have hD_G : bMaxDepth (Γ.map (bformTranslate ρ E)) = 0 := by
    apply Nat.le_antisymm _ (Nat.zero_le _)
    rw [bMaxDepth_le_iff]; intro f hf
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
    rw [hmem_tr φ (hatoms φ (List.mem_append_left _ hφ))]
    cases satArithAtom ρ (fun U => (E U).length) φ <;> rfl
  have hD_D : bMaxDepth (Δ.map (bformTranslate ρ E)) = 0 := by
    apply Nat.le_antisymm _ (Nat.zero_le _)
    rw [bMaxDepth_le_iff]; intro f hf
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
    rw [hmem_tr φ (hatoms φ (List.mem_append_right _ hφ))]
    cases satArithAtom ρ (fun U => (E U).length) φ <;> rfl
  have hS_G : bSumSize (Γ.map (bformTranslate ρ E)) ≤ Γ.length := by
    have h := bSumSize_le_length_mul 1 (Γ.map (bformTranslate ρ E)) (fun f hf => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
      rw [hmem_tr φ (hatoms φ (List.mem_append_left _ hφ))]
      cases satArithAtom ρ (fun U => (E U).length) φ <;> exact Nat.le_refl 1)
    simpa [List.length_map, Nat.mul_one] using h
  have hS_D : bSumSize (Δ.map (bformTranslate ρ E)) ≤ Δ.length := by
    have h := bSumSize_le_length_mul 1 (Δ.map (bformTranslate ρ E)) (fun f hf => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
      rw [hmem_tr φ (hatoms φ (List.mem_append_right _ hφ))]
      cases satArithAtom ρ (fun U => (E U).length) φ <;> exact Nat.le_refl 1)
    simpa [List.length_map, Nat.mul_one] using h
  have hB1 : 1 ≤ B ^ (4 * L + 20) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hsz_pow : 4000 * L * L ≤ B ^ (4 * L + 20) * S :=
    Nat.le_trans (mul_4000_le_pow L)
      (Nat.le_trans (Nat.pow_le_pow_left hB _) (Nat.le_mul_of_pos_right _ hS))
  by_cases hG : Γ.all (fun γ => satArithAtom ρ (fun U => (E U).length) γ) = true
  · have hGall : ∀ γ ∈ Γ, satArithAtom ρ (fun U => (E U).length) γ = true :=
      fun γ hγ => List.all_eq_true.mp hG γ hγ
    obtain ⟨δ, hδ, hδt⟩ := hvalid ρ (fun U => (E U).length) hGall
    obtain ⟨j₀, hj₀, hget⟩ := List.getElem_of_mem hδ
    have hj_len : j₀ < (Δ.map (bformTranslate ρ E)).length := by rw [List.length_map]; exact hj₀
    have htop_eq : (Δ.map (bformTranslate ρ E)).getD j₀ .bot = .top := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj₀,
        Option.map_some, Option.getD_some, hget,
        hmem_tr δ (hatoms δ (List.mem_append_right _ hδ)), hδt]; rfl
    have htop : DAGDerives d 130 (((Δ.map (bformTranslate ρ E)).getD j₀ .bot).iff .top) := by
      rw [htop_eq]
      refine (dag_iff_refl (d := d) .top (by simp [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
      simp [BForm.bSize]
    have hor := dag_balOr_has_top (Δ.map (bformTranslate ρ E)) j₀ hj_len htop (by
      rw [List.length_map, hD_D]; omega)
    have hmpr := dag_iff_mpr hor (by
      have hD2 := bDepth_balOr_le (Δ.map (bformTranslate ρ E)) 0
        (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_D] at this; exact this)
      rw [List.length_map] at hD2; simp only [BForm.bDepth] at hD2 ⊢; omega)
    have htop_G := dag_weaken (bBigAnd (Γ.map (bformTranslate ρ E)))
      (DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1))
      (by
        have hD1 := bDepth_bBigAnd_le (Γ.map (bformTranslate ρ E)) 0
          (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_G] at this; exact this)
        rw [List.length_map] at hD1; simp only [FregeAxiom.formula, BForm.bDepth] at hD1 ⊢; omega)
    refine (dag_syl htop_G hmpr (by
      have hD1 := bDepth_bBigAnd_le (Γ.map (bformTranslate ρ E)) 0
        (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_G] at this; exact this)
      have hD2 := bDepth_balOr_le (Δ.map (bformTranslate ρ E)) 0
        (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_D] at this; exact this)
      rw [List.length_map] at hD1 hD2; simp only [FregeAxiom.formula, BForm.bDepth] at hD1 hD2 ⊢; omega)).mono
      (Nat.le_refl d) ?_
    refine Nat.le_trans ?_ hsz_pow
    have hSG := bSize_bBigAnd_le (Γ.map (bformTranslate ρ E))
    have hSD := bSize_balOr_le (Δ.map (bformTranslate ρ E))
    have hlogD : Nat.log2 Δ.length ≤ Δ.length := Nat.log2_le_self _
    rw [List.length_map]
    have hax_sz : FregeAxiom.axTop.formula.bSize = 1 := rfl
    have htop_sz : BForm.top.bSize = 1 := rfl
    have hGL : Γ.length ≤ L := by dsimp only [L]; omega
    have hDL : Δ.length ≤ L := by dsimp only [L]; omega
    have hlogL : Nat.log2 Δ.length + 2 ≤ L := by dsimp only [L]; omega
    have hm : 600 * (Nat.log2 Δ.length + 2) * (bSumSize (Δ.map (bformTranslate ρ E)) + 1) ≤
        600 * (L * L) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlogL)
        (by omega : bSumSize (Δ.map (bformTranslate ρ E)) + 1 ≤ L)
      simpa only [Nat.mul_assoc] using h
    have hll : L ≤ L * L := Nat.le_mul_of_pos_right L (by dsimp only [L]; omega)
    have hbg_l : (bBigAnd (Γ.map (bformTranslate ρ E))).bSize ≤ 3 * (L * L) := by
      have := Nat.le_trans hSG (by omega : 2 * bSumSize (Γ.map (bformTranslate ρ E)) + 1 ≤ 3 * L)
      exact Nat.le_trans this (Nat.mul_le_mul_left 3 hll)
    have hbo_l : (balOr (Δ.map (bformTranslate ρ E))).bSize ≤ 3 * (L * L) := by
      have := Nat.le_trans hSD (by omega : 2 * bSumSize (Δ.map (bformTranslate ρ E)) + 1 ≤ 3 * L)
      exact Nat.le_trans this (Nat.mul_le_mul_left 3 hll)
    have hsum_l : bSumSize (Δ.map (bformTranslate ρ E)) ≤ L * L := Nat.le_trans (by omega) hll
    have hpos_ll : 1 ≤ L * L := Nat.mul_pos (by dsimp only [L]; omega) (by dsimp only [L]; omega)
    have h40 : 4000 * L * L = 4000 * (L * L) := Nat.mul_assoc 4000 L L
    rw [h40]
    clear hd hD_G hD_D hB1 hsz_pow hGall htop_eq htop hor hmpr htop_G hSG hSD hS_G hS_D hGL hDL hlogL hll h40
    omega
  · have hGf : Γ.all (fun γ => satArithAtom ρ (fun U => (E U).length) γ) = false := by
      cases h : Γ.all _ <;> simp_all
    obtain ⟨⟨i₀, hi₀⟩, hi₀f⟩ := list_all_false_idx _ Γ hGf
    change satArithAtom ρ (fun U => (E U).length) Γ[i₀] = false at hi₀f
    have hi_len : i₀ < (Γ.map (bformTranslate ρ E)).length := by rw [List.length_map]; exact hi₀
    have hbot_eq : (Γ.map (bformTranslate ρ E)).getD i₀ .top = .bot := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi₀,
        Option.map_some, Option.getD_some,
        hmem_tr Γ[i₀] (hatoms Γ[i₀] (List.mem_append_left _ (List.getElem_mem hi₀))), hi₀f]; rfl
    have hbot : DAGDerives d 130 (((Γ.map (bformTranslate ρ E)).getD i₀ .top).iff .bot) := by
      rw [hbot_eq]
      refine (dag_iff_refl (d := d) .bot (by simp [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
      simp [BForm.bSize]
    have hand := dag_bBigAnd_has_bot (Γ.map (bformTranslate ρ E)) i₀ hi_len hbot (by
      rw [List.length_map, hD_G]; omega)
    have hmp := dag_iff_mp hand (by
      have hD1 := bDepth_bBigAnd_le (Γ.map (bformTranslate ρ E)) 0
        (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_G] at this; exact this)
      rw [List.length_map] at hD1; simp only [BForm.bDepth] at hD1 ⊢; omega)
    have hbot_D : DAGDerives d ((balOr (Δ.map (bformTranslate ρ E))).bSize + 2)
        (.imp .bot (balOr (Δ.map (bformTranslate ρ E)))) :=
      DAGDerives.ax (.axBotE (balOr (Δ.map (bformTranslate ρ E)))) (d := d)
        (s := (balOr (Δ.map (bformTranslate ρ E))).bSize + 2)
        (by
          have hD2 := bDepth_balOr_le (Δ.map (bformTranslate ρ E)) 0
            (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_D] at this; exact this)
          rw [List.length_map] at hD2; simp only [FregeAxiom.formula, BForm.bDepth] at hD2 ⊢; omega)
        (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
    refine (dag_syl hmp hbot_D (by
      have hD1 := bDepth_bBigAnd_le (Γ.map (bformTranslate ρ E)) 0
        (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_G] at this; exact this)
      have hD2 := bDepth_balOr_le (Δ.map (bformTranslate ρ E)) 0
        (fun _ hx => by have := bDepth_le_bMaxDepth_of_mem hx; rw [hD_D] at this; exact this)
      rw [List.length_map] at hD1 hD2; simp only [BForm.bDepth] at hD1 hD2 ⊢; omega)).mono
      (Nat.le_refl d) ?_
    refine Nat.le_trans ?_ hsz_pow
    have hSG := bSize_bBigAnd_le (Γ.map (bformTranslate ρ E))
    have hSD := bSize_balOr_le (Δ.map (bformTranslate ρ E))
    have hlogG : Nat.log2 Γ.length ≤ Γ.length := Nat.log2_le_self _
    rw [List.length_map]
    have hbot_sz : BForm.bot.bSize = 1 := rfl
    have hGL : Γ.length ≤ L := by dsimp only [L]; omega
    have hDL : Δ.length ≤ L := by dsimp only [L]; omega
    have hlogL : Nat.log2 Γ.length + 2 ≤ L := by dsimp only [L]; omega
    have hm : 600 * (Nat.log2 Γ.length + 2) * (bSumSize (Γ.map (bformTranslate ρ E)) + 1) ≤
        600 * (L * L) := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlogL)
        (by omega : bSumSize (Γ.map (bformTranslate ρ E)) + 1 ≤ L)
      simpa only [Nat.mul_assoc] using h
    have hll : L ≤ L * L := Nat.le_mul_of_pos_right L (by dsimp only [L]; omega)
    have hbg_l : (bBigAnd (Γ.map (bformTranslate ρ E))).bSize ≤ 3 * (L * L) := by
      have := Nat.le_trans hSG (by omega : 2 * bSumSize (Γ.map (bformTranslate ρ E)) + 1 ≤ 3 * L)
      exact Nat.le_trans this (Nat.mul_le_mul_left 3 hll)
    have hbo_l : (balOr (Δ.map (bformTranslate ρ E))).bSize ≤ 3 * (L * L) := by
      have := Nat.le_trans hSD (by omega : 2 * bSumSize (Δ.map (bformTranslate ρ E)) + 1 ≤ 3 * L)
      exact Nat.le_trans this (Nat.mul_le_mul_left 3 hll)
    have hsum_l : bSumSize (Γ.map (bformTranslate ρ E)) ≤ L * L := Nat.le_trans (by omega) hll
    have hpos_ll : 1 ≤ L * L := Nat.mul_pos (by dsimp only [L]; omega) (by dsimp only [L]; omega)
    have h40 : 4000 * L * L = 4000 * (L * L) := Nat.mul_assoc 4000 L L
    rw [h40]
    clear hd hD_G hD_D hB1 hsz_pow hGf hbot_eq hbot hand hmp hbot_D hSG hSD hS_G hS_D hGL hDL hlogL hll h40
    omega

/-- Membership-lt-length axiom `[.mem t X] ⇒ [.lt t (.len X)]` in `DAGDerives`. -/
theorem dag_seq_basicMemLtLen_compile (t : NumTerm) (X : Nat) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E [.mem t X] [.lt t (.len X)]) := by
  refine ⟨0, 12, 16, fun B D S d hB hS ρ E _ hE hd => ?_⟩
  dsimp only [bformSequent, List.map, bformTranslate, bSeqForm]
  have h8 : 256 ≤ B ^ 8 := by
    have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
  have h16 : 65536 ≤ B ^ 16 := by
    have := Nat.mul_le_mul h8 h8; rw [← Nat.pow_add] at this; exact this
  have h65 : 65536 * S ≤ B ^ 16 * S := Nat.mul_le_mul_right S h16
  have hBig : ∀ ψ : BForm, bBigAnd [ψ] = ψ := fun ψ => by rw [bBigAnd.eq_def]
  have hBal : ∀ ψ : BForm, balOr [ψ] = ψ := fun ψ => by rw [balOr.eq_def]
  rw [hBig, hBal]
  by_cases hlt : t.evalLen ρ (fun U => (E U).length) < (NumTerm.len X).evalLen ρ (fun U => (E U).length)
  · simp only [hlt, decide_true, ↓reduceIte]
    have hlt' : t.evalLen ρ (fun U => (E U).length) < (E X).length := by
      simpa only [NumTerm.evalLen] using hlt
    let memF := (E X).getD (t.evalLen ρ (fun U => (E U).length)) .bot
    have hmem : memF ∈ E X := by
      dsimp only [memF]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact List.getElem_mem hlt'
    have hD1 : memF.bDepth ≤ D := (hE.2 X memF hmem).1
    have hS1 : memF.bSize ≤ S := (hE.2 X memF hmem).2
    refine (dag_weaken memF
      (DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1))
      (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)).mono
      (Nat.le_refl d) ?_
    simp only [FregeAxiom.formula, BForm.bSize]
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hge : (E X).length ≤ t.evalLen ρ (fun U => (E U).length) := by
      simp only [NumTerm.evalLen] at hlt; omega
    have hbot : (E X).getD (t.evalLen ρ (fun U => (E U).length)) .bot = .bot := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    rw [hbot]
    have hbot_ax := dag_seq_ax (d := d) .bot (by simp [BForm.bDepth]; omega)
    dsimp only [bSeqForm] at hbot_ax
    rw [hBig, hBal] at hbot_ax
    refine hbot_ax.mono (Nat.le_refl d) ?_
    have hbs : BForm.bot.bSize = 1 := rfl
    rw [hbs]
    omega

/-- Membership congruence axiom `[.eq t₁ t₂, .mem t₁ X] ⇒ [.mem t₂ X]` in `DAGDerives`. -/
theorem dag_seq_basicMemCong_compile (t₁ t₂ : NumTerm) (X : Nat) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]) := by
  refine ⟨0, 16, 16, fun B D S d hB hS ρ E _ hE hd => ?_⟩
  dsimp only [bformSequent, List.map, bformTranslate, NumTerm.evalLen, bSeqForm]
  have h8 : 256 ≤ B ^ 8 := by
    have := Nat.mul_le_mul (pow4_ge_16 hB) (pow4_ge_16 hB); rw [← Nat.pow_add] at this; exact this
  have h16 : 65536 ≤ B ^ 16 := by
    have := Nat.mul_le_mul h8 h8; rw [← Nat.pow_add] at this; exact this
  have h65 : 65536 * S ≤ B ^ 16 * S := Nat.mul_le_mul_right S h16
  have hb1 := bformEnvBounded_getD hE hS X (t₁.evalLen ρ (fun U => (E U).length))
  have hb2 := bformEnvBounded_getD hE hS X (t₂.evalLen ρ (fun U => (E U).length))
  have hBig2 : ∀ a b : BForm, bBigAnd [a, b] = .and a b := fun a b => by
    rw [bBigAnd.eq_def]; simp [bBigAnd]
  have hBal1 : ∀ a : BForm, balOr [a] = a := fun a => by rw [balOr.eq_def]
  by_cases heq : t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length)
  · rw [beq_iff_eq.mpr heq]; simp only [↓reduceIte]
    rw [heq]
    let A := (E X).getD (t₂.evalLen ρ (fun U => (E U).length)) .bot
    have hAd : A.bDepth ≤ D := hb2.1
    have hAs : A.bSize ≤ S := hb2.2
    rw [hBig2 .top A, hBal1 A]
    exact (DAGDerives.ax (.axAndER .top A) (d := d) (s := 2 * A.bSize + 5)
      (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
      (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mono (Nat.le_refl d) (by omega)
  · have hbf : (t₁.evalLen ρ (fun U => (E U).length) ==
        t₂.evalLen ρ (fun U => (E U).length)) = false := by
      rw [beq_eq_false_iff_ne]; exact heq
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    let A₁ := (E X).getD (t₁.evalLen ρ (fun U => (E U).length)) .bot
    let A₂ := (E X).getD (t₂.evalLen ρ (fun U => (E U).length)) .bot
    have h1d : A₁.bDepth ≤ D := hb1.1
    have h2d : A₂.bDepth ≤ D := hb2.1
    rw [hBig2 .bot A₁, hBal1 A₂]
    have h1 : DAGDerives d (2 * A₁.bSize + 5) (.imp (.and .bot A₁) .bot) :=
      DAGDerives.ax (.axAndEL .bot A₁) (d := d) (s := 2 * A₁.bSize + 5)
        (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
        (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
    have h2 : DAGDerives d (A₂.bSize + 2) (.imp .bot A₂) :=
      DAGDerives.ax (.axBotE A₂) (d := d) (s := A₂.bSize + 2)
        (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
        (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
    refine (dag_syl h1 h2 (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
    simp only [BForm.bSize]
    have h1s : A₁.bSize ≤ S := hb1.2
    have h2s : A₂.bSize ≤ S := hb2.2
    omega

/-- Scalar depth helper for unary `uncons`/`core`/`cons` wrappers. -/
private theorem dag_unary_depth_helper {mG mD dG dD lG lD a lOut d : Nat}
    (h1 : mG ≤ dG + lG + 1) (h2 : mD ≤ dD + lD + 1)
    (hlG : lG ≤ lOut) (hlD : lD ≤ lOut)
    (hd : max dG dD + lOut + 70 ≤ d) (ha : a ≤ max dG dD) :
    max mG (max a dD + lOut + 2) + 28 ≤ d ∧
      max mD (max a dG + lOut + 2) + 28 ≤ d ∧
      max a (max mG mD) + 60 ≤ d := by
  omega

/-- Pure-`Nat` depth helper for negation-left rule on `bformSequent`. -/
private theorem dag_neg_depth_arith {mG mD dG dD lG lD dφ l1 l2 d : Nat}
    (h1 : mG ≤ dG + lG + 1) (h2 : mD ≤ dD + lD + 1)
    (hlG : lG ≤ l1) (hlD : lD ≤ l2)
    (hd : max (max dG (max dφ dD)) (max (max (dφ + 1) dG) dD) + max l1 l2 + 70 ≤ d) :
    max mG (max dφ dD + lD + 2) + 28 ≤ d ∧
      max mD (max dφ dG + lG + 2) + 28 ≤ d ∧
      max mG (max dφ mD) + 60 ≤ d ∧
      max mD (max (dφ + 1) dG + lG + 2) + 28 ≤ d := by
  omega

/-- Pure-`Nat` depth helper for negation-right rule on `bformSequent`. -/
private theorem dag_negR_depth_arith {mG mD dG dD lG lD dφ l1 l2 d : Nat}
    (h1 : mG ≤ dG + lG + 1) (h2 : mD ≤ dD + lD + 1)
    (hlG : lG ≤ l1) (hlD : lD ≤ l2)
    (hd : max (max (max dφ dG) dD) (max dG (max (dφ + 1) dD)) + max l1 l2 + 70 ≤ d) :
    max mD (max dφ dG + lG + 2) + 28 ≤ d ∧
      max mG (max dφ mD) + 60 ≤ d ∧
      max mG (max (dφ + 1) dD + lD + 2) + 28 ≤ d := by
  omega

/-- Pure-`Nat` depth helper for unary `andL` rules on `bformSequent`. -/
private theorem dag_andL_depth_arith {mG mD dG dD lG lD d1 d2 dSelf l1 l2 d : Nat}
    (h1 : mG ≤ dG + lG + 1) (h2 : mD ≤ dD + lD + 1)
    (hself : dSelf ≤ max d1 d2)
    (hlG : lG ≤ l1) (hlD : lD ≤ l2)
    (hd : max (max (max dSelf dG) dD) (max (max (max d1 d2 + 1) dG) dD) + max l1 l2 + 70 ≤ d) :
    max mD (max dSelf dG + lG + 2) + 28 ≤ d ∧
      max (max mG d1) (max d2 mD) + 60 ≤ d ∧
      max mD (max (max d1 d2 + 1) dG + lG + 2) + 28 ≤ d := by
  omega

/-- Pure-`Nat` depth helper for unary `orR` rules on `bformSequent`. -/
private theorem dag_orR_depth_arith {mG mD dG dD lG lD d1 d2 dSelf l1 l2 d : Nat}
    (h1 : mG ≤ dG + lG + 1) (h2 : mD ≤ dD + lD + 1)
    (hself : dSelf ≤ max d1 d2)
    (hlG : lG ≤ l1) (hlD : lD ≤ l2)
    (hd : max (max dG (max dSelf dD)) (max dG (max (max d1 d2 + 1) dD)) + max l1 l2 + 70 ≤ d) :
    max mG (max dSelf dD + lD + 2) + 28 ≤ d ∧
      max (max mG d1) (max d2 mD) + 60 ≤ d ∧
      max mG (max (max d1 d2 + 1) dD + lD + 2) + 28 ≤ d := by
  omega

/-- Pure-`Nat` depth helper for binary `andR` rule on `bformSequent`. -/
private theorem dag_andR_depth_arith {mG mD dG dD lG lD d1 d2 l1 l2 d : Nat}
    (h1 : mG ≤ dG + lG + 1) (h2 : mD ≤ dD + lD + 1)
    (hlG : lG ≤ l1) (hlD : lD ≤ l2)
    (hd : max (max dG (max d1 dD)) (max (max dG (max d2 dD)) (max dG (max (max d1 d2 + 1) dD))) +
      max l1 l2 + 70 ≤ d) :
    max mG (max d1 dD + lD + 2) + 28 ≤ d ∧
      max mG (max d2 dD + lD + 2) + 28 ≤ d ∧
      max (max mG d1) (max d2 mD) + 60 ≤ d ∧
      max mG (max (max d1 d2 + 1) dD + lD + 2) + 28 ≤ d := by
  omega

/-- Pure-`Nat` depth helper for binary `orL` rule on `bformSequent`. -/
private theorem dag_orL_depth_arith {mG mD dG dD lG lD d1 d2 l1 l2 d : Nat}
    (h1 : mG ≤ dG + lG + 1) (h2 : mD ≤ dD + lD + 1)
    (hlG : lG ≤ l1) (hlD : lD ≤ l2)
    (hd : max (max (max d1 dG) dD) (max (max (max d2 dG) dD) (max (max (max d1 d2 + 1) dG) dD)) +
      max l1 l2 + 70 ≤ d) :
    max mD (max d1 dG + lG + 2) + 28 ≤ d ∧
      max mD (max d2 dG + lG + 2) + 28 ≤ d ∧
      max (max mG d1) (max d2 mD) + 60 ≤ d ∧
      max mD (max (max d1 d2 + 1) dG + lG + 2) + 28 ≤ d := by
  omega

/-- Pure-`Nat` size helper for unary `uncons`/`core`/`cons` wrappers (`andL` or `orR` via `isL`). -/
private theorem dag_unary_op_size_arith (isL : Bool) {a b sg sd mbg mbd : Nat}
    (hbg : mbg ≤ 2 * sg + 1) (hbd : mbd ≤ 2 * sd + 1) :
    let S := if isL then a + sg + sd + (a + b + 1 + sg) + sd
      else sg + (a + sd) + sg + (a + b + 1 + sd)
    let sOpp := if isL then sg else sd
    let qMain := if isL then mbd else mbg
    (a + sOpp + 2 ≤ S + 4 ∧ qMain ≤ 2 * S + 1) ∧
      ((a + b + 1) + sOpp + 2 ≤ S + 4 ∧ qMain ≤ 2 * S + 1) ∧
      (cDAGRule + 20) * (mbg + a + b + mbd) + 20 ≤ (cDAGRule + 20) * (3 * S + 4) + 20 := by
  cases isL <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      Nat.add_le_add_right (Nat.mul_le_mul_left (cDAGRule + 20) (by omega)) 20⟩

/-- Pure-`Nat` size helper for binary `uncons`/`core`/`cons` wrappers (`andR` or `orL` via `isR`). -/
private theorem dag_binary_op_size_arith (isR : Bool) {a b sg sd mbg mbd : Nat}
    (hbg : mbg ≤ 2 * sg + 1) (hbd : mbd ≤ 2 * sd + 1) :
    let S := if isR then sg + sg + sg + (a + sd) + (b + sd) + (a + b + 1 + sd)
      else (a + sg) + (b + sg) + (a + b + 1 + sg) + sd + sd + sd
    let sSide := if isR then sd else sg
    let qMain := if isR then mbg else mbd
    (a + sSide + 2 ≤ S + 6 ∧ qMain ≤ 2 * S + 1) ∧
      (b + sSide + 2 ≤ S + 6 ∧ qMain ≤ 2 * S + 1) ∧
      ((a + b + 1) + sSide + 2 ≤ S + 6 ∧ qMain ≤ 2 * S + 1) ∧
      (cDAGRule + 20) * (mbg + a + b + mbd) + 20 ≤ (cDAGRule + 20) * (4 * S + 6) + 20 := by
  cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
      Nat.add_le_add_right (Nat.mul_le_mul_left (cDAGRule + 20) (by omega)) 20⟩

/-- Negation-left rule compiler on `bformSequent`. -/
theorem dag_seq_negL_compile {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (φ :: Δ))) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.neg φ :: Γ) Δ) := by
  refine dag_unary_prop_compile (fun {d _} ρ E hd h1 => ?_) h
  dsimp only [bformSequent] at h1 ⊢
  simp only [List.map_cons, bformTranslate] at h1 ⊢
  let Fφ := bformTranslate ρ E φ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hL_G : Nat.log2 (FΓ.length + 1) ≤
      max (Nat.log2 (Γ.length + 1)) (Nat.log2 ((SigmaB0Form.neg φ :: Γ).length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_max_left _ _
  have hL_D : Nat.log2 (FΔ.length + 1) ≤ max (Nat.log2 ((φ :: Δ).length + 1)) (Nat.log2 (Δ.length + 1)) := by
    rw [hlenD_eq]; exact Nat.le_max_right _ _
  have hd' : max (max (bMaxDepth FΓ) (max Fφ.bDepth (bMaxDepth FΔ)))
      (max (max (Fφ.bDepth + 1) (bMaxDepth FΓ)) (bMaxDepth FΔ)) +
      max (max (Nat.log2 (Γ.length + 1)) (Nat.log2 ((SigmaB0Form.neg φ :: Γ).length + 1)))
        (max (Nat.log2 ((φ :: Δ).length + 1)) (Nat.log2 (Δ.length + 1))) + 70 ≤ d := by
    simpa only [Fφ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_neg_depth_arith hDBG hDBD hL_G hL_D hd'
  have hu := dag_uncons_balOr_R h1 hd_all.1
  have hcore := dag_seq_negL_core hu hd_all.2.2.1
  have hc := dag_cons_bBigAnd_L hcore (by simp only [BForm.bDepth]; exact hd_all.2.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  have hlenG : FΓ.length ≤ Γ.length + (SigmaB0Form.neg φ :: Γ).length + (φ :: Δ).length + Δ.length := by
    rw [hlenG_eq]; omega
  have hlenD : FΔ.length ≤ Γ.length + (SigmaB0Form.neg φ :: Γ).length + (φ :: Δ).length + Δ.length := by
    rw [hlenD_eq]; omega
  let Ssum := bSumSize (Fφ :: FΓ) + bSumSize FΔ + bSumSize (Fφ.neg :: FΓ) + bSumSize FΔ
  have hs1 : Fφ.bSize + bSumSize FΔ + 2 ≤ Ssum + 4 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hs2 : Fφ.neg.bSize + bSumSize FΓ + 2 ≤ Ssum + 4 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hq1 : (bBigAnd FΓ).bSize ≤ 2 * Ssum + 1 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hq2 : (balOr FΔ).bSize ≤ 2 * Ssum + 1 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hb1 := dag_wrap_term_le hlenD hs1 hq1
  have hb2 := dag_wrap_term_le hlenG hs2 hq2
  have hD_bnd : (cDAGRule + 20) * ((bBigAnd FΓ).bSize + Fφ.bSize + (balOr FΔ).bSize) + 20 ≤
      (cDAGRule + 20) * (3 * Ssum + 4) + 20 := by
    refine Nat.add_le_add_right (Nat.mul_le_mul_left (cDAGRule + 20) ?_) 20
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  refine Nat.le_trans (dag_unary_wrap_left (s₁ := _) (by have := cDAGRule_ge_2000; omega) hb1 hb2 hD_bnd) ?_
  dsimp only [Ssum, Fφ, FΓ, FΔ]
  simp only [bSumSize, BForm.bSize]
  exact Nat.le_of_eq (by ac_rfl)

/-- Negation-right rule compiler on `bformSequent`. -/
theorem dag_seq_negR_compile {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (φ :: Γ) Δ)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (.neg φ :: Δ)) := by
  refine dag_unary_prop_compile (fun {d _} ρ E hd h1 => ?_) h
  dsimp only [bformSequent] at h1 ⊢
  simp only [List.map_cons, bformTranslate] at h1 ⊢
  let Fφ := bformTranslate ρ E φ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hL_G : Nat.log2 (FΓ.length + 1) ≤ max (Nat.log2 ((φ :: Γ).length + 1)) (Nat.log2 (Γ.length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_max_right _ _
  have hL_D : Nat.log2 (FΔ.length + 1) ≤
      max (Nat.log2 (Δ.length + 1)) (Nat.log2 ((SigmaB0Form.neg φ :: Δ).length + 1)) := by
    rw [hlenD_eq]; exact Nat.le_max_left _ _
  have hd' : max (max (max Fφ.bDepth (bMaxDepth FΓ)) (bMaxDepth FΔ))
      (max (bMaxDepth FΓ) (max (Fφ.bDepth + 1) (bMaxDepth FΔ))) +
      max (max (Nat.log2 ((φ :: Γ).length + 1)) (Nat.log2 (Γ.length + 1)))
        (max (Nat.log2 (Δ.length + 1)) (Nat.log2 ((SigmaB0Form.neg φ :: Δ).length + 1))) + 70 ≤ d := by
    simpa only [Fφ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_negR_depth_arith hDBG hDBD hL_G hL_D hd'
  have hu := dag_uncons_bBigAnd_L h1 hd_all.1
  have hcore := dag_seq_negR_core hu hd_all.2.1
  have hc := dag_cons_balOr_R hcore (by simp only [BForm.bDepth]; exact hd_all.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  have hlenG : FΓ.length ≤ (φ :: Γ).length + Γ.length + Δ.length + (SigmaB0Form.neg φ :: Δ).length := by
    rw [hlenG_eq]; omega
  have hlenD : FΔ.length ≤ (φ :: Γ).length + Γ.length + Δ.length + (SigmaB0Form.neg φ :: Δ).length := by
    rw [hlenD_eq]; omega
  let Ssum := bSumSize (Fφ :: FΓ) + bSumSize FΔ + bSumSize FΓ + bSumSize (Fφ.neg :: FΔ)
  have hs1 : Fφ.bSize + bSumSize FΓ + 2 ≤ Ssum + 4 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hs2 : Fφ.neg.bSize + bSumSize FΔ + 2 ≤ Ssum + 4 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hq1 : (balOr FΔ).bSize ≤ 2 * Ssum + 1 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hq2 : (bBigAnd FΓ).bSize ≤ 2 * Ssum + 1 := by
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  have hb1 := dag_wrap_term_le hlenG hs1 hq1
  have hb2 := dag_wrap_term_le hlenD hs2 hq2
  have hD_bnd : (cDAGRule + 20) * ((bBigAnd FΓ).bSize + Fφ.bSize + (balOr FΔ).bSize) + 20 ≤
      (cDAGRule + 20) * (3 * Ssum + 4) + 20 := by
    refine Nat.add_le_add_right (Nat.mul_le_mul_left (cDAGRule + 20) ?_) 20
    dsimp only [Ssum, bSumSize, BForm.bSize]; omega
  refine Nat.le_trans (dag_unary_wrap_left (s₁ := _) (by have := cDAGRule_ge_2000; omega) hb1 hb2 hD_bnd) ?_
  dsimp only [Ssum, Fφ, FΓ, FΔ]
  simp only [bSumSize, BForm.bSize]
  exact Nat.le_of_eq (by ac_rfl)

/-- Conjunction-left-1 rule compiler on `bformSequent`. -/
theorem dag_seq_andL1_compile {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (φ :: Γ) Δ)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.and φ ψ :: Γ) Δ) := by
  refine dag_unary_prop_compile (fun {d _} ρ E hd h1 => ?_) h
  dsimp only [bformSequent] at h1 ⊢
  simp only [List.map_cons, bformTranslate] at h1 ⊢
  let Fφ := bformTranslate ρ E φ
  let Fψ := bformTranslate ρ E ψ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hlG : Nat.log2 (FΓ.length + 1) ≤
      max (Nat.log2 ((φ :: Γ).length + 1)) (Nat.log2 ((SigmaB0Form.and φ ψ :: Γ).length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_trans (nat_log2_mono (by simp)) (Nat.le_max_left _ _)
  have hlD : Nat.log2 (FΔ.length + 1) ≤ max (Nat.log2 (Δ.length + 1)) (Nat.log2 (Δ.length + 1)) := by
    rw [hlenD_eq]; exact Nat.le_max_left _ _
  have hd' : max (max (max Fφ.bDepth (bMaxDepth FΓ)) (bMaxDepth FΔ))
      (max (max (max Fφ.bDepth Fψ.bDepth + 1) (bMaxDepth FΓ)) (bMaxDepth FΔ)) +
      max (max (Nat.log2 ((φ :: Γ).length + 1)) (Nat.log2 ((SigmaB0Form.and φ ψ :: Γ).length + 1)))
        (max (Nat.log2 (Δ.length + 1)) (Nat.log2 (Δ.length + 1))) + 70 ≤ d := by
    simpa only [Fφ, Fψ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_andL_depth_arith hDBG hDBD (Nat.le_max_left Fφ.bDepth Fψ.bDepth) hlG hlD hd'
  have hu := dag_uncons_bBigAnd_L h1 hd_all.1
  have hcore := dag_seq_andL1_core hu (B := Fψ) hd_all.2.1
  have hc := dag_cons_bBigAnd_L hcore (by simp only [BForm.bDepth]; exact hd_all.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  have hlenG : FΓ.length ≤ (φ :: Γ).length + (SigmaB0Form.and φ ψ :: Γ).length + Δ.length + Δ.length := by
    rw [hlenG_eq]; simp only [List.length_cons]; omega
  have hsz := dag_unary_op_size_arith true (a := Fφ.bSize) (b := Fψ.bSize) hSBG hSBD
  have hb1 := dag_wrap_term_le hlenG hsz.1.1 hsz.1.2
  have hb2 := dag_wrap_term_le hlenG hsz.2.1.1 hsz.2.1.2
  refine Nat.le_trans (dag_unary_wrap_left (s₁ := _) (by have := cDAGRule_ge_2000; omega) hb1 hb2 hsz.2.2) ?_
  dsimp only [Fφ, Fψ, FΓ, FΔ]
  simp only [bSumSize, BForm.bSize, ↓reduceIte]
  exact Nat.le_refl _

/-- Conjunction-left-2 rule compiler on `bformSequent`. -/
theorem dag_seq_andL2_compile {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (ψ :: Γ) Δ)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.and φ ψ :: Γ) Δ) := by
  refine dag_unary_prop_compile (fun {d _} ρ E hd h1 => ?_) h
  dsimp only [bformSequent] at h1 ⊢
  simp only [List.map_cons, bformTranslate] at h1 ⊢
  let Fφ := bformTranslate ρ E φ
  let Fψ := bformTranslate ρ E ψ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hlG : Nat.log2 (FΓ.length + 1) ≤
      max (Nat.log2 ((ψ :: Γ).length + 1)) (Nat.log2 ((SigmaB0Form.and φ ψ :: Γ).length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_trans (nat_log2_mono (by simp)) (Nat.le_max_left _ _)
  have hlD : Nat.log2 (FΔ.length + 1) ≤ max (Nat.log2 (Δ.length + 1)) (Nat.log2 (Δ.length + 1)) := by
    rw [hlenD_eq]; exact Nat.le_max_left _ _
  have hd' : max (max (max Fψ.bDepth (bMaxDepth FΓ)) (bMaxDepth FΔ))
      (max (max (max Fφ.bDepth Fψ.bDepth + 1) (bMaxDepth FΓ)) (bMaxDepth FΔ)) +
      max (max (Nat.log2 ((ψ :: Γ).length + 1)) (Nat.log2 ((SigmaB0Form.and φ ψ :: Γ).length + 1)))
        (max (Nat.log2 (Δ.length + 1)) (Nat.log2 (Δ.length + 1))) + 70 ≤ d := by
    simpa only [Fφ, Fψ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_andL_depth_arith hDBG hDBD (Nat.le_max_right Fφ.bDepth Fψ.bDepth) hlG hlD hd'
  have hu := dag_uncons_bBigAnd_L h1 hd_all.1
  have hcore := dag_seq_andL2_core hu (A := Fφ) hd_all.2.1
  have hc := dag_cons_bBigAnd_L hcore (by simp only [BForm.bDepth]; exact hd_all.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  have hlenG : FΓ.length ≤ (ψ :: Γ).length + (SigmaB0Form.and φ ψ :: Γ).length + Δ.length + Δ.length := by
    rw [hlenG_eq]; simp only [List.length_cons]; omega
  have hsz := dag_unary_op_size_arith true (a := Fψ.bSize) (b := Fφ.bSize) hSBG hSBD
  rw [Nat.add_comm Fψ.bSize Fφ.bSize] at hsz
  have hb1 := dag_wrap_term_le hlenG hsz.1.1 hsz.1.2
  have hb2 := dag_wrap_term_le hlenG hsz.2.1.1 hsz.2.1.2
  have hD_bnd : (cDAGRule + 20) * ((bBigAnd FΓ).bSize + Fφ.bSize + Fψ.bSize + (balOr FΔ).bSize) + 20 ≤
      (cDAGRule + 20) * (3 * (Fψ.bSize + bSumSize FΓ + bSumSize FΔ +
        (Fφ.bSize + Fψ.bSize + 1 + bSumSize FΓ) + bSumSize FΔ) + 4) + 20 :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hsz.2.2
  refine Nat.le_trans (dag_unary_wrap_left (s₁ := _) (by have := cDAGRule_ge_2000; omega) hb1 hb2 hD_bnd) ?_
  dsimp only [Fφ, Fψ, FΓ, FΔ]
  simp only [bSumSize, BForm.bSize, ↓reduceIte]
  exact Nat.le_refl _

/-- Disjunction-right-1 rule compiler on `bformSequent`. -/
theorem dag_seq_orR1_compile {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (φ :: Δ))) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (.or φ ψ :: Δ)) := by
  refine dag_unary_prop_compile (fun {d _} ρ E hd h1 => ?_) h
  dsimp only [bformSequent] at h1 ⊢
  simp only [List.map_cons, bformTranslate] at h1 ⊢
  let Fφ := bformTranslate ρ E φ
  let Fψ := bformTranslate ρ E ψ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hlG : Nat.log2 (FΓ.length + 1) ≤ max (Nat.log2 (Γ.length + 1)) (Nat.log2 (Γ.length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_max_left _ _
  have hlD : Nat.log2 (FΔ.length + 1) ≤
      max (Nat.log2 ((φ :: Δ).length + 1)) (Nat.log2 ((SigmaB0Form.or φ ψ :: Δ).length + 1)) := by
    rw [hlenD_eq]; exact Nat.le_trans (nat_log2_mono (by simp)) (Nat.le_max_left _ _)
  have hd' : max (max (bMaxDepth FΓ) (max Fφ.bDepth (bMaxDepth FΔ)))
      (max (bMaxDepth FΓ) (max (max Fφ.bDepth Fψ.bDepth + 1) (bMaxDepth FΔ))) +
      max (max (Nat.log2 (Γ.length + 1)) (Nat.log2 (Γ.length + 1)))
        (max (Nat.log2 ((φ :: Δ).length + 1)) (Nat.log2 ((SigmaB0Form.or φ ψ :: Δ).length + 1))) + 70 ≤ d := by
    simpa only [Fφ, Fψ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_orR_depth_arith hDBG hDBD (Nat.le_max_left Fφ.bDepth Fψ.bDepth) hlG hlD hd'
  have hu := dag_uncons_balOr_R h1 hd_all.1
  have hcore := dag_seq_orR1_core hu (B := Fψ) hd_all.2.1
  have hc := dag_cons_balOr_R hcore (by simp only [BForm.bDepth]; exact hd_all.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  have hlenD : FΔ.length ≤ Γ.length + Γ.length + (φ :: Δ).length + (SigmaB0Form.or φ ψ :: Δ).length := by
    rw [hlenD_eq]; simp only [List.length_cons]; omega
  have hsz := dag_unary_op_size_arith false (a := Fφ.bSize) (b := Fψ.bSize) hSBG hSBD
  have hb1 := dag_wrap_term_le hlenD hsz.1.1 hsz.1.2
  have hb2 := dag_wrap_term_le hlenD hsz.2.1.1 hsz.2.1.2
  refine Nat.le_trans (dag_unary_wrap_left (s₁ := _) (by have := cDAGRule_ge_2000; omega) hb1 hb2 hsz.2.2) ?_
  dsimp only [Fφ, Fψ, FΓ, FΔ]
  simp only [bSumSize, BForm.bSize]
  exact Nat.le_refl _

/-- Disjunction-right-2 rule compiler on `bformSequent`. -/
theorem dag_seq_orR2_compile {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (ψ :: Δ))) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (.or φ ψ :: Δ)) := by
  refine dag_unary_prop_compile (fun {d _} ρ E hd h1 => ?_) h
  dsimp only [bformSequent] at h1 ⊢
  simp only [List.map_cons, bformTranslate] at h1 ⊢
  let Fφ := bformTranslate ρ E φ
  let Fψ := bformTranslate ρ E ψ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hlG : Nat.log2 (FΓ.length + 1) ≤ max (Nat.log2 (Γ.length + 1)) (Nat.log2 (Γ.length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_max_left _ _
  have hlD : Nat.log2 (FΔ.length + 1) ≤
      max (Nat.log2 ((ψ :: Δ).length + 1)) (Nat.log2 ((SigmaB0Form.or φ ψ :: Δ).length + 1)) := by
    rw [hlenD_eq]; exact Nat.le_trans (nat_log2_mono (by simp)) (Nat.le_max_left _ _)
  have hd' : max (max (bMaxDepth FΓ) (max Fψ.bDepth (bMaxDepth FΔ)))
      (max (bMaxDepth FΓ) (max (max Fφ.bDepth Fψ.bDepth + 1) (bMaxDepth FΔ))) +
      max (max (Nat.log2 (Γ.length + 1)) (Nat.log2 (Γ.length + 1)))
        (max (Nat.log2 ((ψ :: Δ).length + 1)) (Nat.log2 ((SigmaB0Form.or φ ψ :: Δ).length + 1))) + 70 ≤ d := by
    simpa only [Fφ, Fψ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_orR_depth_arith hDBG hDBD (Nat.le_max_right Fφ.bDepth Fψ.bDepth) hlG hlD hd'
  have hu := dag_uncons_balOr_R h1 hd_all.1
  have hcore := dag_seq_orR2_core hu (A := Fφ) hd_all.2.1
  have hc := dag_cons_balOr_R hcore (by simp only [BForm.bDepth]; exact hd_all.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  have hlenD : FΔ.length ≤ Γ.length + Γ.length + (ψ :: Δ).length + (SigmaB0Form.or φ ψ :: Δ).length := by
    rw [hlenD_eq]; simp only [List.length_cons]; omega
  have hsz := dag_unary_op_size_arith false (a := Fψ.bSize) (b := Fφ.bSize) hSBG hSBD
  rw [Nat.add_comm Fψ.bSize Fφ.bSize] at hsz
  have hb1 := dag_wrap_term_le hlenD hsz.1.1 hsz.1.2
  have hb2 := dag_wrap_term_le hlenD hsz.2.1.1 hsz.2.1.2
  have hD_bnd : (cDAGRule + 20) * ((bBigAnd FΓ).bSize + Fφ.bSize + Fψ.bSize + (balOr FΔ).bSize) + 20 ≤
      (cDAGRule + 20) * (3 * (bSumSize FΓ + (Fψ.bSize + bSumSize FΔ) + bSumSize FΓ +
        (Fφ.bSize + Fψ.bSize + 1 + bSumSize FΔ)) + 4) + 20 :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hsz.2.2
  refine Nat.le_trans (dag_unary_wrap_left (s₁ := _) (by have := cDAGRule_ge_2000; omega) hb1 hb2 hD_bnd) ?_
  dsimp only [Fφ, Fψ, FΓ, FΔ]
  simp only [bSumSize, BForm.bSize]
  exact Nat.le_refl _

/-- Conjunction-right rule compiler on `bformSequent`. -/
theorem dag_seq_andR_compile {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h₁ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (φ :: Δ)))
    (h₂ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (ψ :: Δ))) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (.and φ ψ :: Δ)) := by
  refine dag_binary_prop_compile (fun {d _ _} ρ E hd h1 h2 => ?_) h₁ h₂
  dsimp only [bformSequent] at h1 h2 ⊢
  simp only [List.map_cons, bformTranslate] at h1 h2 ⊢
  let Fφ := bformTranslate ρ E φ
  let Fψ := bformTranslate ρ E ψ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hlG : Nat.log2 (FΓ.length + 1) ≤
      max (Nat.log2 (Γ.length + 1)) (Nat.log2 (Γ.length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_max_left _ _
  have hlD : Nat.log2 (FΔ.length + 1) ≤
      max (Nat.log2 (Γ.length + 1))
        (max (Nat.log2 ((φ :: Δ).length + 1))
          (max (Nat.log2 ((ψ :: Δ).length + 1)) (Nat.log2 ((SigmaB0Form.and φ ψ :: Δ).length + 1)))) := by
    rw [hlenD_eq]; exact Nat.le_trans (nat_log2_mono (by simp))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hd' : max (max (bMaxDepth FΓ) (max Fφ.bDepth (bMaxDepth FΔ)))
      (max (max (bMaxDepth FΓ) (max Fψ.bDepth (bMaxDepth FΔ)))
        (max (bMaxDepth FΓ) (max (max Fφ.bDepth Fψ.bDepth + 1) (bMaxDepth FΔ)))) +
      max (max (Nat.log2 (Γ.length + 1)) (Nat.log2 (Γ.length + 1)))
        (max (Nat.log2 (Γ.length + 1))
          (max (Nat.log2 ((φ :: Δ).length + 1))
            (max (Nat.log2 ((ψ :: Δ).length + 1)) (Nat.log2 ((SigmaB0Form.and φ ψ :: Δ).length + 1))))) +
      70 ≤ d := by
    simpa only [Fφ, Fψ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_andR_depth_arith hDBG hDBD hlG hlD hd'
  have hu1 := dag_uncons_balOr_R h1 hd_all.1
  have hu2 := dag_uncons_balOr_R h2 hd_all.2.1
  have hcore := dag_seq_andR_core hu1 hu2 hd_all.2.2.1
  have hc := dag_cons_balOr_R hcore (by simp only [BForm.bDepth]; exact hd_all.2.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  let L := Γ.length + Γ.length + Γ.length +
    (φ :: Δ).length + (ψ :: Δ).length + (SigmaB0Form.and φ ψ :: Δ).length + 6
  have hlenD : FΔ.length + 3 ≤ L := by dsimp only [L]; simp only [List.length_cons]; rw [hlenD_eq]; omega
  have hsz := dag_binary_op_size_arith true (a := Fφ.bSize) (b := Fψ.bSize) hSBG hSBD
  have hb1 := dag_bin_wrap_term_le hlenD hsz.1.1 hsz.1.2
  have hb2 := dag_bin_wrap_term_le hlenD hsz.2.1.1 hsz.2.1.2
  have hb3 := dag_bin_wrap_term_le hlenD hsz.2.2.1.1 hsz.2.2.1.2
  refine Nat.le_trans (dag_binary_wrap_left (s₁ := _) (s₂ := _) (by have := cDAGRule_ge_2000; omega)
    (by dsimp only [L]; simp only [List.length_cons]; omega) hb1 hb2 hb3 hsz.2.2.2) ?_
  simp only [L, bSumSize, BForm.bSize, Fφ, Fψ, FΓ, FΔ, Nat.add_assoc]
  exact Nat.le_refl _

/-- Disjunction-left rule compiler on `bformSequent`. -/
theorem dag_seq_orL_compile {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h₁ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (φ :: Γ) Δ))
    (h₂ : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (ψ :: Γ) Δ)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.or φ ψ :: Γ) Δ) := by
  refine dag_binary_prop_compile (fun {d _ _} ρ E hd h1 h2 => ?_) h₁ h₂
  dsimp only [bformSequent] at h1 h2 ⊢
  simp only [List.map_cons, bformTranslate] at h1 h2 ⊢
  let Fφ := bformTranslate ρ E φ
  let Fψ := bformTranslate ρ E ψ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDBG : (bBigAnd FΓ).bDepth ≤ bMaxDepth FΓ + Nat.log2 (FΓ.length + 1) + 1 :=
    Nat.le_trans (bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΓ.length ≤ FΓ.length + 1); omega)
  have hDBD : (balOr FΔ).bDepth ≤ bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 1 :=
    Nat.le_trans (bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx))
      (by have := nat_log2_mono (by omega : FΔ.length ≤ FΔ.length + 1); omega)
  have hlenG_eq : FΓ.length = Γ.length := List.length_map _
  have hlenD_eq : FΔ.length = Δ.length := List.length_map _
  have hlG : Nat.log2 (FΓ.length + 1) ≤
      max (Nat.log2 ((φ :: Γ).length + 1)) (Nat.log2 ((ψ :: Γ).length + 1)) := by
    rw [hlenG_eq]; exact Nat.le_trans (nat_log2_mono (by simp)) (Nat.le_max_left _ _)
  have hlD : Nat.log2 (FΔ.length + 1) ≤
      max (Nat.log2 ((SigmaB0Form.or φ ψ :: Γ).length + 1))
        (max (Nat.log2 (Δ.length + 1)) (max (Nat.log2 (Δ.length + 1)) (Nat.log2 (Δ.length + 1)))) := by
    rw [hlenD_eq]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hd' : max (max (max Fφ.bDepth (bMaxDepth FΓ)) (bMaxDepth FΔ))
      (max (max (max Fψ.bDepth (bMaxDepth FΓ)) (bMaxDepth FΔ))
        (max (max (max Fφ.bDepth Fψ.bDepth + 1) (bMaxDepth FΓ)) (bMaxDepth FΔ))) +
      max (max (Nat.log2 ((φ :: Γ).length + 1)) (Nat.log2 ((ψ :: Γ).length + 1)))
        (max (Nat.log2 ((SigmaB0Form.or φ ψ :: Γ).length + 1))
          (max (Nat.log2 (Δ.length + 1)) (max (Nat.log2 (Δ.length + 1)) (Nat.log2 (Δ.length + 1))))) +
      70 ≤ d := by
    simpa only [Fφ, Fψ, FΓ, FΔ, List.map_cons, bMaxDepth, bformTranslate, BForm.bDepth] using hd
  have hd_all := dag_orL_depth_arith hDBG hDBD hlG hlD hd'
  have hu1 := dag_uncons_bBigAnd_L h1 hd_all.1
  have hu2 := dag_uncons_bBigAnd_L h2 hd_all.2.1
  have hcore := dag_seq_orL_core hu1 hu2 hd_all.2.2.1
  have hc := dag_cons_bBigAnd_L hcore (by simp only [BForm.bDepth]; exact hd_all.2.2.2)
  refine hc.mono (Nat.le_refl d) ?_
  have hSBG := bSize_bBigAnd_le FΓ
  have hSBD := bSize_balOr_le FΔ
  let L := (φ :: Γ).length + (ψ :: Γ).length + (SigmaB0Form.or φ ψ :: Γ).length +
    Δ.length + Δ.length + Δ.length + 6
  have hlenG : FΓ.length + 3 ≤ L := by dsimp only [L]; simp only [List.length_cons]; rw [hlenG_eq]; omega
  have hsz := dag_binary_op_size_arith false (a := Fφ.bSize) (b := Fψ.bSize) hSBG hSBD
  have hb1 := dag_bin_wrap_term_le hlenG hsz.1.1 hsz.1.2
  have hb2 := dag_bin_wrap_term_le hlenG hsz.2.1.1 hsz.2.1.2
  have hb3 := dag_bin_wrap_term_le hlenG hsz.2.2.1.1 hsz.2.2.1.2
  refine Nat.le_trans (dag_binary_wrap_left (s₁ := _) (s₂ := _) (by have := cDAGRule_ge_2000; omega)
    (by dsimp only [L]; simp only [List.length_cons]; omega) hb1 hb2 hb3 hsz.2.2.2) ?_
  simp only [L, bSumSize, BForm.bSize, Fφ, Fψ, FΓ, FΔ, Nat.add_assoc]
  exact Nat.le_refl _


/-! ### Bounded Quantifiers, Bounded Induction, and `V⁰` / `V0ExtProof` Compilers -/

/-- Elementary upper bound `Nat.log2 n ≤ n`. -/
theorem nat_log2_le_self_local (n : Nat) : Nat.log2 n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hlt : 2 ^ Nat.log2 n ≤ n := pow2_log2_le (by omega)
    have hl : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_pow_self (by decide : 1 < 2)
    omega

/-- If `.bot ∈ Γ`, then `bSeqForm Γ Δ` is derivable in `DAGDerives`. -/
private theorem dag_bBigAnd_has_bot_seq {d : Nat} {Γ Δ : List BForm} (hmem : .bot ∈ Γ)
    (hd : max (bMaxDepth Γ + Nat.log2 Γ.length + 14)
      (bMaxDepth Δ + Nat.log2 Δ.length + 14) ≤ d) :
    DAGDerives d (600 * (Nat.log2 Γ.length + 2) * (bSumSize Γ + 1) +
      (2 * bSumSize Δ + 3) + 90 * ((2 * bSumSize Γ + 1) + 1 + (2 * bSumSize Δ + 1) + 20) + 130)
      (bSeqForm Γ Δ) := by
  have h1 := dag_bBigAnd_proj (d := d) Γ .bot hmem (by omega)
  have hD := bDepth_balOr_le Δ (bMaxDepth Δ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hlog : Nat.log2 Δ.length ≤ Nat.log2 Δ.length + 1 := Nat.le_succ _
  have h2 := DAGDerives.ax (.axBotE (balOr Δ)) (d := d) (s := (balOr Δ).bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have hDG := bDepth_bBigAnd_le Γ (bMaxDepth Γ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hSG := bSize_bBigAnd_le Γ
  have hSD := bSize_balOr_le Δ
  have hs := dag_syl h1 h2 (by simp only [BForm.bDepth]; omega)
  refine hs.mono (Nat.le_refl d) ?_
  have hbot : BForm.bot.bSize = 1 := rfl
  rw [hbot]; clear h1 h2 hs hDG hD hlog; omega

/-- Pure-`Nat` bound for `dag_bBigAnd_has_bot_seq` when translated from `Γ, Δ`. -/
private theorem dag_bot_mem_pow_le {B S L : Nat} (_hB : 2 ≤ B) (hS : 1 ≤ S)
    {M : Nat} (hM : B ^ 0 * S ≤ M) (hs1 : Nat)
    (hs1_le : hs1 ≤ L * M) (hs2 : Nat) (hs2_le : hs2 ≤ L * M) :
    600 * (Nat.log2 L + 2) * (hs1 + 1) + (2 * hs2 + 3) +
      90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130 ≤
      B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) := by
  have hMpos : 1 ≤ M := Nat.le_trans (by simp; exact hS) hM
  have hlog : Nat.log2 L + 2 ≤ L + 2 := Nat.add_le_add_right (nat_log2_le_self_local L) 2
  have h1 : hs1 + 1 ≤ (L + 1) * M := by
    calc hs1 + 1 ≤ L * M + M := Nat.add_le_add hs1_le hMpos
      _ = (L + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : 600 * (Nat.log2 L + 2) * (hs1 + 1) ≤ 600 * (L + 2) * (L + 2) * M := by
    calc 600 * (Nat.log2 L + 2) * (hs1 + 1)
        ≤ 600 * (L + 2) * ((L + 1) * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlog) h1
      _ ≤ 600 * (L + 2) * ((L + 2) * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M (by omega))
      _ = 600 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
  have h3 : (2 * hs2 + 3) + 90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130 ≤
      1400 * (L + 2) * (L + 2) * M := by
    have hL2ge : 2 ≤ L + 2 := Nat.le_add_left 2 L
    have h4L2 : 4 ≤ (L + 2) * (L + 2) := Nat.mul_le_mul hL2ge hL2ge
    have hL_le : L ≤ (L + 2) * (L + 2) :=
      Nat.le_trans (by omega : L ≤ L + 2) (Nat.le_mul_of_pos_right _ (by omega))
    have h180L : 180 * (L * M) ≤ 180 * (L + 2) * (L + 2) * M := by
      have h' := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 180 hL_le)
      calc 180 * (L * M) = 180 * L * M := by rw [Nat.mul_assoc]
        _ ≤ 180 * ((L + 2) * (L + 2)) * M := h'
        _ = 180 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
    have h182L : 182 * (L * M) ≤ 182 * (L + 2) * (L + 2) * M := by
      have h' := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 182 hL_le)
      calc 182 * (L * M) = 182 * L * M := by rw [Nat.mul_assoc]
        _ ≤ 182 * ((L + 2) * (L + 2)) * M := h'
        _ = 182 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
    have h2500 : 2203 ≤ 1000 * (L + 2) * (L + 2) := by
      have : 4000 ≤ 1000 * ((L + 2) * (L + 2)) := Nat.mul_le_mul_left 1000 h4L2
      calc 2203 ≤ 4000 := by decide
        _ ≤ 1000 * ((L + 2) * (L + 2)) := this
        _ = 1000 * (L + 2) * (L + 2) := by rw [Nat.mul_assoc]
    have h2500M : 2203 ≤ 1000 * (L + 2) * (L + 2) * M :=
      Nat.le_trans (Nat.le_mul_of_pos_right 2203 hMpos) (Nat.mul_le_mul_right M h2500)
    have hstep1 : 180 * hs1 + 182 * hs2 + 2203 ≤ 180 * (L * M) + 182 * (L * M) + 2203 :=
      Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left 180 hs1_le) (Nat.mul_le_mul_left 182 hs2_le)) 2203
    have hstep2 : 180 * (L * M) + 182 * (L * M) + 2203 ≤
        180 * (L + 2) * (L + 2) * M + 182 * (L + 2) * (L + 2) * M +
          1000 * (L + 2) * (L + 2) * M :=
      Nat.add_le_add (Nat.add_le_add h180L h182L) h2500M
    have hcomb : 180 * (L + 2) * (L + 2) * M + 182 * (L + 2) * (L + 2) * M +
        1000 * (L + 2) * (L + 2) * M =
        (180 + 182 + 1000) * ((L + 2) * (L + 2) * M) := by
      simp only [Nat.mul_assoc]; rw [← Nat.add_mul, ← Nat.add_mul]
    have h1400 : (180 + 182 + 1000) * ((L + 2) * (L + 2) * M) ≤
        1400 * (L + 2) * (L + 2) * M := by
      calc (180 + 182 + 1000) * ((L + 2) * (L + 2) * M)
          ≤ 1400 * ((L + 2) * (L + 2) * M) := Nat.mul_le_mul_right _ (by decide)
        _ = 1400 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
    calc (2 * hs2 + 3) + 90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130
        = 180 * hs1 + 182 * hs2 + 2203 := by omega
      _ ≤ 180 * (L * M) + 182 * (L * M) + 2203 := hstep1
      _ ≤ 180 * (L + 2) * (L + 2) * M + 182 * (L + 2) * (L + 2) * M +
          1000 * (L + 2) * (L + 2) * M := hstep2
      _ = (180 + 182 + 1000) * ((L + 2) * (L + 2) * M) := hcomb
      _ ≤ 1400 * (L + 2) * (L + 2) * M := h1400
  have h2000 : 600 * (L + 2) * (L + 2) * M + 1400 * (L + 2) * (L + 2) * M =
      2000 * (L + 2) * (L + 2) * M := by
    simp only [Nat.mul_assoc]; rw [← Nat.add_mul]
  have hpow : 1 ≤ B ^ cDAGRulePow := Nat.pow_pos (by omega : 0 < B)
  have hsum : 600 * (Nat.log2 L + 2) * (hs1 + 1) +
      ((2 * hs2 + 3) + 90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130) ≤
      600 * (L + 2) * (L + 2) * M + 1400 * (L + 2) * (L + 2) * M := Nat.add_le_add h2 h3
  calc 600 * (Nat.log2 L + 2) * (hs1 + 1) + (2 * hs2 + 3) +
        90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130
      = 600 * (Nat.log2 L + 2) * (hs1 + 1) +
        ((2 * hs2 + 3) + 90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130) := by omega
    _ ≤ 600 * (L + 2) * (L + 2) * M + 1400 * (L + 2) * (L + 2) * M := hsum
    _ = 2000 * (L + 2) * (L + 2) * M := h2000
    _ ≤ B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) := Nat.le_mul_of_pos_left _ hpow

/-- Congruence of `NumTerm.evalLen` when updating an unused variable above `t.maxVar`. -/
theorem evalLen_update_above (t : NumTerm) (ρ L : Nat → Nat) (z i : Nat)
    (hz : t.maxVar < z) :
    t.evalLen (updateEnv ρ z i) L = t.evalLen ρ L :=
  evalLen_congr_maxVar _ _ L t fun y hy => by
    simp only [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz), ↓reduceIte]

/-- Congruence of `bformTranslate` when updating an unused variable above `φ.maxVar`. -/
theorem bformTranslate_update_above (E : Nat → List BForm) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (z i : Nat) (hz : φ.maxVar < z) :
    bformTranslate (updateEnv ρ z i) E φ = bformTranslate ρ E φ :=
  bformTranslate_congr_env E φ _ _ fun y hy => by
    simp only [updateEnv, Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz), ↓reduceIte]

/-- Substituting `x ↦ z` under `updateEnv ρ z i` agrees with `updateEnv ρ x i` when `φ.maxVar < z`. -/
theorem bformTranslate_update_fresh_subst (x z i : Nat) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (E : Nat → List BForm) (hz : φ.maxVar < z) :
    bformTranslate (updateEnv ρ z i) E (φ.substNum x (.var z)) =
      bformTranslate (updateEnv ρ x i) E φ := by
  rw [bformTranslate_substNum]
  simp only [NumTerm.evalLen, updateEnv_same]
  refine bformTranslate_congr_env E φ _ _ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp only [updateEnv_same]
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp only [updateEnv, hyx, hyz, ↓reduceIte]

/-- Substituting `x ↦ z + 1` under `updateEnv ρ z i` agrees with `updateEnv ρ x (i + 1)` when `φ.maxVar < z`. -/
theorem bformTranslate_update_fresh_succ (x z i : Nat) (φ : SigmaB0Form)
    (ρ : Nat → Nat) (E : Nat → List BForm) (hz : φ.maxVar < z) :
    bformTranslate (updateEnv ρ z i) E (φ.substNum x (.add (.var z) .one)) =
      bformTranslate (updateEnv ρ x (i + 1)) E φ := by
  rw [bformTranslate_substNum]
  simp only [NumTerm.evalLen, updateEnv_same]
  refine bformTranslate_congr_env E φ _ _ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp only [updateEnv_same]
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp only [updateEnv, hyx, hyz, ↓reduceIte]

/-- Four-atom schema composition for `dag_bAllL_compile`:
`(A → B) → ((B ∧ C → D) → (A ∧ C → D))`. -/
private theorem dag_imp_and_subst_left {d s₁ s₂ : Nat} {A B C D : BForm}
    (h₁ : DAGDerives d s₁ (.imp A B))
    (h₂ : DAGDerives d s₂ (.imp (.and B C) D))
    (hd : max A.bDepth (max B.bDepth (max C.bDepth D.bDepth)) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize + D.bSize) + 20)
      (.imp (.and A C) D) := by
  let s : BSchema :=
    .imp (.imp (.atom 0) (.atom 1))
      (.imp (.imp (.and (.atom 1) (.atom 2)) (.atom 3)) (.imp (.and (.atom 0) (.atom 2)) (.atom 3)))
  have ⟨hbD, hbS⟩ := env4_bd A B C D
  have hS : 1 ≤ A.bSize + B.bSize + C.bSize + D.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A, B, C, D] _ _ d hS hbD hbS (by omega)
  change DAGDerives d _ (.imp (.imp A B) (.imp (.imp (.and B C) D) (.imp (.and A C) D))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Four-atom schema composition for `dag_bExR_compile`:
`(A → B) → ((C → A ∨ D) → (C → B ∨ D))`. -/
private theorem dag_imp_or_subst_right {d s₁ s₂ : Nat} {A B C D : BForm}
    (h₁ : DAGDerives d s₁ (.imp A B))
    (h₂ : DAGDerives d s₂ (.imp C (.or A D)))
    (hd : max A.bDepth (max B.bDepth (max C.bDepth D.bDepth)) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize + D.bSize) + 20)
      (.imp C (.or B D)) := by
  let s : BSchema :=
    .imp (.imp (.atom 0) (.atom 1))
      (.imp (.imp (.atom 2) (.or (.atom 0) (.atom 3))) (.imp (.atom 2) (.or (.atom 1) (.atom 3))))
  have ⟨hbD, hbS⟩ := env4_bd A B C D
  have hS : 1 ≤ A.bSize + B.bSize + C.bSize + D.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A, B, C, D] _ _ d hS hbD hbS (by omega)
  change DAGDerives d _ (.imp (.imp A B) (.imp (.imp C (.or A D)) (.imp C (.or B D)))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Pure-`Nat` size arithmetic for `dag_bAllL_compile` and `dag_bExR_compile`. -/
private theorem dag_quant_proj_size_le {B₁ M L : Nat} (hB1 : 1 ≤ B₁) (hMpos : 1 ≤ M)
    {s₁ sF sFlt sG sD sFs bG bD bFb sP sU sC sS : Nat}
    (hs1 : s₁ ≤ M) (hF : sF ≤ M) (hFlt : sFlt ≤ M)
    (hG : sG ≤ L * M) (hD : sD ≤ L * M) (hFs : sFs ≤ M)
    (hbG : bG ≤ 2 * sG + 1) (hbD : bD ≤ 2 * sD + 1) (hbFb : bFb ≤ 2 * sFs + 1)
    (hsP : sP ≤ 600 * (Nat.log2 B₁ + 2) * (sFs + 1))
    (hsU : sU ≤ 20000 * (L + 3) * (L + 3) * (sF + sG + 2) + 90 * bD + 500 * (sF + sG + 4))
    (hsC : sC ≤ 20000 * (L + 3) * (L + 3) * (bFb + sG + 2) + 90 * bD + 500 * (bFb + sG + 4))
    (hsS : sS ≤ 4000 * (2 * L + 8) * (2 * L + 8) *
      (bFb + sG + (sFlt + bFb + sG) + sD + sD + 4)) :
    s₁ + sU + sP + ((cDAGRule + 20) * (bFb + sF + bG + bD) + 20) + sC + sS ≤
      (cDAGRule + 200) * (400000 * (L + 5) * (L + 5) * (L + 5)) * (B₁ * M) := by
  have hlog : Nat.log2 B₁ + 2 ≤ 2 * B₁ := by
    by_cases h1 : B₁ = 1
    · subst h1; decide
    · have := nat_log2_le_self_local B₁; omega
  let W := B₁ * M
  have hBM_pos : 1 ≤ W := Nat.mul_pos hB1 hMpos
  have hM_le_BM : M ≤ W := Nat.le_mul_of_pos_left M hB1
  have hs1' : s₁ ≤ W := Nat.le_trans hs1 hM_le_BM
  have hF' : sF ≤ W := Nat.le_trans hF hM_le_BM
  have hFlt' : sFlt ≤ W := Nat.le_trans hFlt hM_le_BM
  have hG' : sG ≤ L * W := Nat.le_trans hG (Nat.mul_le_mul_left L hM_le_BM)
  have hD' : sD ≤ L * W := Nat.le_trans hD (Nat.mul_le_mul_left L hM_le_BM)
  have hFs' : sFs ≤ W := Nat.le_trans hFs hM_le_BM
  have hWpos : 1 ≤ W := hBM_pos
  have hbFb' : bFb ≤ 3 * W := by omega
  have hbG' : bG ≤ (2 * L + 1) * W := by
    have h1 : 2 * sG + 1 ≤ 2 * (L * W) + W := Nat.add_le_add (Nat.mul_le_mul_left 2 hG') hWpos
    have h2 : 2 * (L * W) + W = (2 * L + 1) * W := by
      rw [← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans hbG (Nat.le_trans h1 (le_of_eq h2))
  have hbD' : bD ≤ (2 * L + 1) * W := by
    have h1 : 2 * sD + 1 ≤ 2 * (L * W) + W := Nat.add_le_add (Nat.mul_le_mul_left 2 hD') hWpos
    have h2 : 2 * (L * W) + W = (2 * L + 1) * W := by
      rw [← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans hbD (Nat.le_trans h1 (le_of_eq h2))
  have hsFs1 : sFs + 1 ≤ 2 * M := by omega
  have hP' : sP ≤ 2400 * W := by
    calc sP ≤ 600 * (Nat.log2 B₁ + 2) * (sFs + 1) := hsP
      _ ≤ 600 * (2 * B₁) * (2 * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlog) hsFs1
      _ = 2400 * W := by simp only [W, Nat.mul_assoc]; ac_rfl
  let L3 := (L + 3) * (L + 3)
  let L5 := (L + 5) * (L + 5)
  have hL3_pos : 1 ≤ L3 := Nat.mul_pos (by omega) (by omega)
  have hL5_pos : 1 ≤ L5 := Nat.mul_pos (by omega) (by omega)
  have h35 : L3 ≤ L5 := Nat.mul_le_mul (by omega) (by omega)
  have h2L8 : (2 * L + 8) * (2 * L + 8) ≤ 4 * L5 := by
    have heq : (2 * L + 8) * (2 * L + 8) = 4 * ((L + 4) * (L + 4)) := by
      have h2 : 2 * L + 8 = 2 * (L + 4) := by omega
      rw [h2]; calc 2 * (L + 4) * (2 * (L + 4)) = (2 * 2) * ((L + 4) * (L + 4)) := by ac_rfl
        _ = 4 * ((L + 4) * (L + 4)) := rfl
    have h45 : (L + 4) * (L + 4) ≤ L5 := Nat.mul_le_mul (by omega) (by omega)
    rw [heq]; exact Nat.mul_le_mul_left 4 h45
  have hc200 : 2000 ≤ cDAGRule := cDAGRule_ge_2000
  have hc_ge : 1 ≤ cDAGRule + 200 := by omega
  have hsU' : sU ≤ 22000 * (L5 * ((L + 5) * W)) := by
    have h1 : sF + sG + 2 ≤ (L + 5) * W := by
      have : sF + sG + 2 ≤ W + L * W + 2 * W := by omega
      have h2 : W + L * W + 2 * W = (L + 3) * W := by simp only [Nat.add_mul]; omega
      exact Nat.le_trans this (Nat.le_trans (le_of_eq h2) (Nat.mul_le_mul_right W (by omega)))
    have ha : 20000 * L3 * (sF + sG + 2) ≤ 20000 * (L5 * ((L + 5) * W)) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 20000 h35) h1
      simpa only [Nat.mul_assoc] using this
    have hb : 90 * bD ≤ 180 * (L5 * ((L + 5) * W)) := by
      have h90 : 90 * bD ≤ 90 * ((2 * L + 1) * W) := Nat.mul_le_mul_left 90 hbD'
      have h2L : 90 * (2 * L + 1) ≤ 180 * (L + 5) := by omega
      have hle : (90 * (2 * L + 1)) * W ≤ (180 * (L + 5)) * W := Nat.mul_le_mul_right W h2L
      have hL5_one : (180 * (L + 5)) * W ≤ 180 * (L5 * ((L + 5) * W)) := by
        have := Nat.mul_le_mul_left 180 (Nat.mul_le_mul_right ((L + 5) * W) hL5_pos)
        simpa only [Nat.one_mul, Nat.mul_assoc] using this
      calc 90 * bD ≤ (90 * (2 * L + 1)) * W := by simpa only [Nat.mul_assoc] using h90
        _ ≤ (180 * (L + 5)) * W := hle
        _ ≤ 180 * (L5 * ((L + 5) * W)) := hL5_one
    have hc : 500 * (sF + sG + 4) ≤ 1000 * (L5 * ((L + 5) * W)) := by
      have h1' : sF + sG + 4 ≤ (L + 5) * W := by
        have : sF + sG + 4 ≤ W + L * W + 4 * W := by omega
        have h2 : W + L * W + 4 * W = (L + 5) * W := by simp only [Nat.add_mul]; omega
        omega
      have h500 : 500 * (sF + sG + 4) ≤ 500 * ((L + 5) * W) := Nat.mul_le_mul_left 500 h1'
      have h500_le : 500 ≤ 1000 * L5 :=
        Nat.le_trans (by decide : 500 ≤ 1000) (Nat.le_mul_of_pos_right 1000 hL5_pos)
      calc 500 * (sF + sG + 4) ≤ 500 * ((L + 5) * W) := h500
        _ ≤ (1000 * L5) * ((L + 5) * W) := Nat.mul_le_mul_right _ h500_le
        _ = 1000 * (L5 * ((L + 5) * W)) := by rw [Nat.mul_assoc]
    have hsum3 := Nat.add_le_add (Nat.add_le_add ha hb) hc
    have h22 : 20000 * (L5 * ((L + 5) * W)) + 180 * (L5 * ((L + 5) * W)) +
        1000 * (L5 * ((L + 5) * W)) ≤ 22000 * (L5 * ((L + 5) * W)) := by
      have hmul : (20000 + 180 + 1000) * (L5 * ((L + 5) * W)) ≤
          22000 * (L5 * ((L + 5) * W)) := Nat.mul_le_mul_right _ (by decide)
      simpa only [Nat.add_mul] using hmul
    calc sU ≤ 20000 * L3 * (sF + sG + 2) + 90 * bD + 500 * (sF + sG + 4) := by
          simpa only [L3, Nat.mul_assoc] using hsU
      _ ≤ 20000 * (L5 * ((L + 5) * W)) + 180 * (L5 * ((L + 5) * W)) +
          1000 * (L5 * ((L + 5) * W)) := hsum3
      _ ≤ 22000 * (L5 * ((L + 5) * W)) := h22
  have hsC' : sC ≤ 22000 * (L5 * ((L + 5) * W)) := by
    have h1 : bFb + sG + 2 ≤ (L + 5) * W := by
      have : bFb + sG + 2 ≤ 3 * W + L * W + 2 * W := by omega
      have h2 : 3 * W + L * W + 2 * W = (L + 5) * W := by simp only [Nat.add_mul]; omega
      omega
    have ha : 20000 * L3 * (bFb + sG + 2) ≤ 20000 * (L5 * ((L + 5) * W)) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 20000 h35) h1
      simpa only [Nat.mul_assoc] using this
    have hb : 90 * bD ≤ 180 * (L5 * ((L + 5) * W)) := by
      have h90 : 90 * bD ≤ 90 * ((2 * L + 1) * W) := Nat.mul_le_mul_left 90 hbD'
      have h2L : 90 * (2 * L + 1) ≤ 180 * (L + 5) := by omega
      have hle : (90 * (2 * L + 1)) * W ≤ (180 * (L + 5)) * W := Nat.mul_le_mul_right W h2L
      have hL5_one : (180 * (L + 5)) * W ≤ 180 * (L5 * ((L + 5) * W)) := by
        have := Nat.mul_le_mul_left 180 (Nat.mul_le_mul_right ((L + 5) * W) hL5_pos)
        simpa only [Nat.one_mul, Nat.mul_assoc] using this
      calc 90 * bD ≤ (90 * (2 * L + 1)) * W := by simpa only [Nat.mul_assoc] using h90
        _ ≤ (180 * (L + 5)) * W := hle
        _ ≤ 180 * (L5 * ((L + 5) * W)) := hL5_one
    have hc : 500 * (bFb + sG + 4) ≤ 1000 * (L5 * ((L + 5) * W)) := by
      have h1' : bFb + sG + 4 ≤ 2 * ((L + 5) * W) := by
        have : bFb + sG + 4 ≤ 3 * W + L * W + 4 * W := by omega
        have h2 : 3 * W + L * W + 4 * W = (L + 7) * W := by simp only [Nat.add_mul]; omega
        have h3 : (L + 7) * W ≤ (2 * (L + 5)) * W := Nat.mul_le_mul_right W (by omega)
        simpa only [Nat.mul_assoc] using Nat.le_trans this (Nat.le_trans (le_of_eq h2) h3)
      have h500 : 500 * (bFb + sG + 4) ≤ 1000 * ((L + 5) * W) := by
        have h5 := Nat.mul_le_mul_left 500 h1'
        have h1000 : 500 * (2 * ((L + 5) * W)) = 1000 * ((L + 5) * W) := by
          rw [← Nat.mul_assoc]
        exact Nat.le_trans h5 (le_of_eq h1000)
      have h1000_le : 1000 ≤ 1000 * L5 := Nat.le_mul_of_pos_right 1000 hL5_pos
      calc 500 * (bFb + sG + 4) ≤ 1000 * ((L + 5) * W) := h500
        _ ≤ (1000 * L5) * ((L + 5) * W) := Nat.mul_le_mul_right _ h1000_le
        _ = 1000 * (L5 * ((L + 5) * W)) := by rw [Nat.mul_assoc]
    have hsum3 := Nat.add_le_add (Nat.add_le_add ha hb) hc
    have h22 : 20000 * (L5 * ((L + 5) * W)) + 180 * (L5 * ((L + 5) * W)) +
        1000 * (L5 * ((L + 5) * W)) ≤ 22000 * (L5 * ((L + 5) * W)) := by
      have hmul : (20000 + 180 + 1000) * (L5 * ((L + 5) * W)) ≤
          22000 * (L5 * ((L + 5) * W)) := Nat.mul_le_mul_right _ (by decide)
      simpa only [Nat.add_mul] using hmul
    calc sC ≤ 20000 * L3 * (bFb + sG + 2) + 90 * bD + 500 * (bFb + sG + 4) := by
          simpa only [L3, Nat.mul_assoc] using hsC
      _ ≤ 20000 * (L5 * ((L + 5) * W)) + 180 * (L5 * ((L + 5) * W)) +
          1000 * (L5 * ((L + 5) * W)) := hsum3
      _ ≤ 22000 * (L5 * ((L + 5) * W)) := h22
  have hsS' : sS ≤ (cDAGRule + 200) * 160000 * (L5 * ((L + 5) * W)) := by
    have hsum : bFb + sG + (sFlt + bFb + sG) + sD + sD + 4 ≤ 10 * ((L + 5) * W) := by
      have h1 : bFb + sG + (sFlt + bFb + sG) + sD + sD + 4 ≤
          3 * W + L * W + (W + 3 * W + L * W) + L * W + L * W + 4 * W := by omega
      have h4L : L * W + L * W + L * W + L * W = 4 * L * W := by
        have : L * W + L * W + L * W + L * W = (1 + 1 + 1 + 1) * (L * W) := by
          simp only [Nat.add_mul, Nat.one_mul]
        rw [this, show (1 + 1 + 1 + 1 : Nat) = 4 from rfl, Nat.mul_assoc]
      have h11 : 3 * W + W + 3 * W + 4 * W = 11 * W := by
        have h31 : 3 * W + W = 4 * W := by rw [← Nat.add_one_mul 3 W]
        rw [h31, ← Nat.add_mul, ← Nat.add_mul]
      have h2 : 3 * W + L * W + (W + 3 * W + L * W) + L * W + L * W + 4 * W =
          (4 * L + 11) * W := by
        calc 3 * W + L * W + (W + 3 * W + L * W) + L * W + L * W + 4 * W
            = (L * W + L * W + L * W + L * W) + (3 * W + W + 3 * W + 4 * W) := by omega
          _ = 4 * L * W + 11 * W := by rw [h4L, h11]
          _ = (4 * L + 11) * W := by rw [← Nat.add_mul]
      have h3 : (4 * L + 11) * W ≤ (10 * (L + 5)) * W := Nat.mul_le_mul_right W (by omega)
      have h4 : (10 * (L + 5)) * W = 10 * ((L + 5) * W) := Nat.mul_assoc 10 (L + 5) W
      exact Nat.le_trans h1 (Nat.le_trans (le_of_eq h2) (Nat.le_trans h3 (le_of_eq h4)))
    have h4000 : 4000 * (4 * L5) * (10 * ((L + 5) * W)) =
        160000 * (L5 * ((L + 5) * W)) := by
      calc 4000 * (4 * L5) * (10 * ((L + 5) * W))
          = (4000 * 4 * 10) * (L5 * ((L + 5) * W)) := by ac_rfl
        _ = 160000 * (L5 * ((L + 5) * W)) := by rfl
    calc sS ≤ 4000 * (2 * L + 8) * (2 * L + 8) *
            (bFb + sG + (sFlt + bFb + sG) + sD + sD + 4) := hsS
      _ = (4000 * ((2 * L + 8) * (2 * L + 8))) *
            (bFb + sG + (sFlt + bFb + sG) + sD + sD + 4) := by
          simp only [Nat.mul_assoc]
      _ ≤ (4000 * (4 * L5)) * (10 * ((L + 5) * W)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4000 h2L8) hsum
      _ = 160000 * (L5 * ((L + 5) * W)) := h4000
      _ ≤ (cDAGRule + 200) * (160000 * (L5 * ((L + 5) * W))) := Nat.le_mul_of_pos_left _ hc_ge
      _ = (cDAGRule + 200) * 160000 * (L5 * ((L + 5) * W)) := by symm; exact Nat.mul_assoc _ _ _
  have hmid : (cDAGRule + 20) * (bFb + sF + bG + bD) + 20 ≤
      (cDAGRule + 200) * 10 * (L5 * ((L + 5) * W)) := by
    have hsum : bFb + sF + bG + bD ≤ 6 * ((L + 5) * W) := by
      have h1 : bFb + sF + bG + bD ≤ 3 * W + W + (2 * L + 1) * W + (2 * L + 1) * W := by omega
      have h2L : (2 * L + 1) * W = 2 * L * W + W := by rw [Nat.add_mul, Nat.one_mul]
      have h4L : 2 * L * W + 2 * L * W = 4 * L * W := by
        rw [← Nat.add_mul]; congr 1; omega
      have h6 : 3 * W + W + W + W = 6 * W := by
        have : 3 * W + W + W + W = (3 + 1 + 1 + 1) * W := by
          simp only [Nat.add_mul, Nat.one_mul]
        rw [this]
      have h2 : 3 * W + W + (2 * L + 1) * W + (2 * L + 1) * W = (4 * L + 6) * W := by
        rw [h2L]
        calc 3 * W + W + (2 * L * W + W) + (2 * L * W + W)
            = (2 * L * W + 2 * L * W) + (3 * W + W + W + W) := by omega
          _ = 4 * L * W + 6 * W := by rw [h4L, h6]
          _ = (4 * L + 6) * W := by rw [← Nat.add_mul]
      have h3 : (4 * L + 6) * W ≤ (6 * (L + 5)) * W := Nat.mul_le_mul_right W (by omega)
      have h4 : (6 * (L + 5)) * W = 6 * ((L + 5) * W) := Nat.mul_assoc 6 (L + 5) W
      exact Nat.le_trans h1 (Nat.le_trans (le_of_eq h2) (Nat.le_trans h3 (le_of_eq h4)))
    have h20 : 20 ≤ (cDAGRule + 200) * 1 * (L5 * ((L + 5) * W)) := by
      have h1 : 1 ≤ L5 * ((L + 5) * W) := Nat.mul_pos hL5_pos (Nat.mul_pos (by omega) hWpos)
      calc 20 ≤ cDAGRule + 200 := by omega
        _ = (cDAGRule + 200) * 1 * 1 := by omega
        _ ≤ (cDAGRule + 200) * 1 * (L5 * ((L + 5) * W)) := Nat.mul_le_mul_left _ h1
    have hmc : (cDAGRule + 20) * (bFb + sF + bG + bD) ≤
        (cDAGRule + 200) * 6 * (L5 * ((L + 5) * W)) := by
      calc (cDAGRule + 20) * (bFb + sF + bG + bD)
          ≤ (cDAGRule + 200) * (6 * ((L + 5) * W)) := Nat.mul_le_mul (by omega) hsum
        _ = (cDAGRule + 200) * 6 * ((L + 5) * W) := by rw [Nat.mul_assoc]
        _ ≤ (cDAGRule + 200) * 6 * (L5 * ((L + 5) * W)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL5_pos)
    have h61 : (cDAGRule + 200) * 6 * (L5 * ((L + 5) * W)) +
        (cDAGRule + 200) * 1 * (L5 * ((L + 5) * W)) =
        (cDAGRule + 200) * (6 + 1) * (L5 * ((L + 5) * W)) := by
      rw [← Nat.add_mul, ← Nat.mul_add]
    calc (cDAGRule + 20) * (bFb + sF + bG + bD) + 20
        ≤ (cDAGRule + 200) * 6 * (L5 * ((L + 5) * W)) +
          (cDAGRule + 200) * 1 * (L5 * ((L + 5) * W)) := Nat.add_le_add hmc h20
      _ = (cDAGRule + 200) * (6 + 1) * (L5 * ((L + 5) * W)) := h61
      _ ≤ (cDAGRule + 200) * 10 * (L5 * ((L + 5) * W)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide))
  have hL5W : W ≤ L5 * ((L + 5) * W) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left W (Nat.mul_pos hL5_pos (by omega))
  have hs1'' : s₁ ≤ (cDAGRule + 200) * 1 * (L5 * ((L + 5) * W)) := by
    rw [Nat.mul_one]
    exact Nat.le_trans hs1' (Nat.le_trans hL5W (Nat.le_mul_of_pos_left _ hc_ge))
  have hP'' : sP ≤ (cDAGRule + 200) * 2400 * (L5 * ((L + 5) * W)) := by
    rw [Nat.mul_assoc (cDAGRule + 200) 2400]
    exact Nat.le_trans (Nat.le_trans hP' (Nat.mul_le_mul_left 2400 hL5W))
      (Nat.le_mul_of_pos_left _ hc_ge)
  have hsU'' : sU ≤ (cDAGRule + 200) * 22000 * (L5 * ((L + 5) * W)) := by
    rw [Nat.mul_assoc (cDAGRule + 200) 22000]
    exact Nat.le_trans hsU' (Nat.le_mul_of_pos_left _ hc_ge)
  have hsC'' : sC ≤ (cDAGRule + 200) * 22000 * (L5 * ((L + 5) * W)) := by
    rw [Nat.mul_assoc (cDAGRule + 200) 22000]
    exact Nat.le_trans hsC' (Nat.le_mul_of_pos_left _ hc_ge)
  have htot : s₁ + sU + sP + ((cDAGRule + 20) * (bFb + sF + bG + bD) + 20) + sC + sS ≤
      (cDAGRule + 200) * 400000 * (L5 * ((L + 5) * W)) := by
    let T := L5 * ((L + 5) * W)
    have hsum6 : s₁ + sU + sP + ((cDAGRule + 20) * (bFb + sF + bG + bD) + 20) + sC + sS ≤
        (cDAGRule + 200) * 1 * T + (cDAGRule + 200) * 22000 * T +
        (cDAGRule + 200) * 2400 * T + (cDAGRule + 200) * 10 * T +
        (cDAGRule + 200) * 22000 * T + (cDAGRule + 200) * 160000 * T := by
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add hs1'' hsU'') hP'') hmid) hsC'') hsS'
    have hfact : (cDAGRule + 200) * 1 * T + (cDAGRule + 200) * 22000 * T +
        (cDAGRule + 200) * 2400 * T + (cDAGRule + 200) * 10 * T +
        (cDAGRule + 200) * 22000 * T + (cDAGRule + 200) * 160000 * T =
        (cDAGRule + 200) * (1 + 22000 + 2400 + 10 + 22000 + 160000) * T := by
      simp only [← Nat.add_mul]
      simp only [← Nat.mul_add]
    have hle : (cDAGRule + 200) * (1 + 22000 + 2400 + 10 + 22000 + 160000) * T ≤
        (cDAGRule + 200) * 400000 * T :=
      Nat.mul_le_mul_right T (Nat.mul_le_mul_left (cDAGRule + 200) (by decide))
    exact Nat.le_trans hsum6 (Nat.le_trans (le_of_eq hfact) hle)
  refine Nat.le_trans htot (Nat.le_of_eq ?_)
  simp only [L5, W, Nat.mul_assoc]


/-- Bounded depth helper for `Γ.map (bformTranslate ρ E)`. -/
theorem bMaxDepth_map_le_bound {B D S cD dC₀ : Nat} (hB : 2 ≤ B)
    {E : Nat → List BForm} (hE : BFormEnvBounded B D S E) (ρ : Nat → Nat)
    (hρ : ∀ y, ρ y ≤ B) (Γ : List SigmaB0Form)
    (hc : bformListLogCoeff Γ ≤ cD) (hdc : bformListDepthConst Γ ≤ dC₀) :
    bMaxDepth (Γ.map (bformTranslate ρ E)) ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
  have hD := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
  have hmul := Nat.mul_le_mul_right (Nat.log2 B + 1) hc
  omega

/-- Bounded sum-size helper for `Γ.map (bformTranslate ρ E)`. -/
theorem bSumSize_map_le_bound {B D S eBase L : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {E : Nat → List BForm} (hE : BFormEnvBounded B D S E) (ρ : Nat → Nat)
    (hρ : ∀ y, ρ y ≤ B) (Γ : List SigmaB0Form)
    (he : bformListSizeExp Γ ≤ eBase) (hlen : Γ.length ≤ L) :
    bSumSize (Γ.map (bformTranslate ρ E)) ≤ L * (B ^ eBase * S) := by
  have h := bSumSize_map_bformTranslate_le hB hS ρ hρ hE Γ
  have h1 := Nat.le_trans h (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) he)))
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hlen)

/-- Shared falsum-member closing helper for `bAllL` and `bExR` when the index exceeds the bound. -/
private theorem dag_seq_bot_mem_compile {Γ Δ : List SigmaB0Form}
    {B D S d cD dC₀ eBase eb C L : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {E : Nat → List BForm} (hE : BFormEnvBounded B D S E) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hcG : bformListLogCoeff Γ ≤ cD) (hcD : bformListLogCoeff Δ ≤ cD)
    (hdG : bformListDepthConst Γ ≤ dC₀) (hdD : bformListDepthConst Δ ≤ dC₀)
    (heG : bformListSizeExp Γ ≤ eBase) (heD : bformListSizeExp Δ ≤ eBase)
    (hL : Γ.length + Δ.length + 10 ≤ L)
    (hC : 2000 * (L + 2) * (L + 2) ≤ C)
    (hd : D + cD * (Nat.log2 B + 1) + dC₀ + (Γ.length + Δ.length + 10) + 60 ≤ d)
    (hmem : .bot ∈ Γ.map (bformTranslate ρ E)) :
    DAGDerives d (B ^ (eBase + eb + cDAGRulePow + C) * S) (bformSequent ρ E Γ Δ) := by
  have hDG := bMaxDepth_map_le_bound hB hE ρ hρ Γ hcG hdG
  have hDD := bMaxDepth_map_le_bound hB hE ρ hρ Δ hcD hdD
  have hlenG : (Γ.map (bformTranslate ρ E)).length ≤ L := by simp; omega
  have hlenD : (Δ.map (bformTranslate ρ E)).length ≤ L := by simp; omega
  have hlG := nat_log2_mono (by simp; omega :
    (Γ.map (bformTranslate ρ E)).length ≤ Γ.length + Δ.length + 10)
  have hlD := nat_log2_mono (by simp; omega :
    (Δ.map (bformTranslate ρ E)).length ≤ Γ.length + Δ.length + 10)
  have hl0 := nat_log2_le_self_local (Γ.length + Δ.length + 10)
  have hbot := dag_bBigAnd_has_bot_seq (d := d) (Δ := Δ.map (bformTranslate ρ E)) hmem (by omega)
  change DAGDerives d _ (bformSequent ρ E Γ Δ) at hbot
  refine hbot.mono (Nat.le_refl d) ?_
  let M := B ^ eBase * S
  have hsG := bSumSize_map_le_bound hB hS hE ρ hρ Γ heG (by simpa only [List.length_map] using hlenG)
  have hsD := bSumSize_map_le_bound hB hS hE ρ hρ Δ heD (by simpa only [List.length_map] using hlenD)
  have hM_ge : B ^ 0 * S ≤ M := by
    simp only [Nat.pow_zero, Nat.one_mul, M]
    exact Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))
  have hbot_le := dag_bot_mem_pow_le hB hS hM_ge
    (bSumSize (Γ.map (bformTranslate ρ E))) hsG (bSumSize (Δ.map (bformTranslate ρ E))) hsD
  have hC_le : 2000 * (L + 2) * (L + 2) ≤ B ^ C := Nat.le_trans hC (nat_le_pow_self hB C)
  have hpow_le : B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) ≤
      B ^ (eBase + eb + cDAGRulePow + C) * S := by
    calc B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M)
        = (2000 * (L + 2) * (L + 2)) * (B ^ cDAGRulePow * M) := by ac_rfl
      _ ≤ B ^ C * (B ^ cDAGRulePow * M) := Nat.mul_le_mul_right _ hC_le
      _ ≤ B ^ C * (B ^ cDAGRulePow * (B ^ eb * M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left M (Nat.pow_pos (by omega))))
      _ = B ^ (eBase + eb + cDAGRulePow + C) * S := by
          dsimp only [M]; simp only [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
  have hlogG_le : Nat.log2 (Γ.map (bformTranslate ρ E)).length ≤ Nat.log2 L := nat_log2_mono hlenG
  have hlog_mul : 600 * (Nat.log2 (Γ.map (bformTranslate ρ E)).length + 2) *
      (bSumSize (Γ.map (bformTranslate ρ E)) + 1) ≤
      600 * (Nat.log2 L + 2) * (bSumSize (Γ.map (bformTranslate ρ E)) + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 600 (by omega))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hlog_mul _) _) _)
    (Nat.le_trans hbot_le hpow_le)

/-- Pure-`Nat` depth bounds for `dag_bAllL_compile` and `dag_bExR_compile`. -/
private theorem dag_quant_proj_depth_le
    {dFb dFφ dFlt dFG dFD dFs bG bD lG lD lG1 lD1 lFs lGc1 lGc2 lDc1 dBase lMax d : Nat}
    (h1 : dFb ≤ dBase) (h2 : dFφ ≤ dBase) (h3 : dFlt ≤ dBase)
    (h4 : dFG ≤ dBase) (h5 : dFD ≤ dBase)
    (h6 : dFs + lFs ≤ dBase + lMax)
    (hbG : bG ≤ lG + dFG + 1) (hbD : bD ≤ lD + dFD + 1)
    (hlG : lG ≤ lMax) (hlD : lD ≤ lMax) (hlG1 : lG1 ≤ lMax) (hlD1 : lD1 ≤ lMax)
    (hlGc1 : lGc1 ≤ lMax) (hlGc2 : lGc2 ≤ lMax) (hlDc1 : lDc1 ≤ lMax)
    (hd : dBase + lMax + 120 ≤ d) :
    (dFs + lFs + 14 ≤ d) ∧
    (max bD (max dFφ dFG + lG1 + 2) + 28 ≤ d) ∧
    (max bG (max dFφ dFD + lD1 + 2) + 28 ≤ d) ∧
    (max dFb (max dFφ (max bG bD)) + 60 ≤ d) ∧
    (max bD (max dFb dFG + lG1 + 2) + 28 ≤ d) ∧
    (max bG (max dFb dFD + lD1 + 2) + 28 ≤ d) ∧
    (max (max (max dFb dFG) (max dFlt (max dFb dFG))) (max dFD dFD) +
      max (max lGc1 lGc2) (max lD lD) + 24 ≤ d) ∧
    (max (max dFG (max dFlt dFG)) (max (max dFb dFD) (max dFb dFD)) +
      max (max lG lGc1) (max lDc1 lDc1) + 24 ≤ d) := by
  omega

/-- Pure-`Nat` size sum combine + reorder helper for `dag_bAllL_compile` and `dag_bExR_compile`. -/
private theorem dag_quant_proj_combine
    {s1 u1 u2 u3 sP m c1 c2 c3 sS B : Nat}
    (hmain : s1 + (u1 + u2 + u3) + sP + (m + 20) + (c1 + c2 + c3) + sS ≤ B) :
    sP + (s1 + u1 + u2 + u3) + m + 20 + c1 + c2 + c3 + sS ≤ B := by
  omega

/-- Uniform depth and sum-size bounds on `fs = (List.range m).map (bformTranslate (updateEnv ρ x ·) E φ)`
when `m ≤ B ^ eb` (`1 ≤ eb`). -/
theorem bformTranslate_range_bounds {B D S eb cD dC₀ eBase : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (heb : 1 ≤ eb) {E : Nat → List BForm} (hE : BFormEnvBounded B D S E) (ρ : Nat → Nat)
    (hρ : ∀ y, ρ y ≤ B) (x m : Nat) (φ : SigmaB0Form) (hm : m ≤ B ^ eb)
    (hc : eb + (eb + 1) * φ.bformLogCoeff ≤ cD) (hdc : φ.bformDepthConst ≤ dC₀)
    (he : eb + eb * φ.bformSizeExp ≤ eBase) :
    let fs := (List.range m).map fun i => bformTranslate (updateEnv ρ x i) E φ
    (bMaxDepth fs + Nat.log2 fs.length ≤ D + cD * (Nat.log2 B + 1) + dC₀) ∧
      (bSumSize fs ≤ B ^ eBase * S) := by
  intro fs
  let B₁ := B ^ eb
  have hBB1 : B ≤ B₁ := Nat.le_self_pow (by omega) B
  have hE1 : BFormEnvBounded B₁ D S E := hE.mono hBB1 (Nat.le_refl D) (Nat.le_refl S)
  have hlog_eb : Nat.log2 fs.length ≤ eb * (Nat.log2 B + 1) :=
    Nat.le_trans (nat_log2_mono (by simp [fs]; exact hm)) (nat_log2_pow_le B eb)
  have hDfs : bMaxDepth fs ≤ D + (cD - eb) * (Nat.log2 B + 1) + dC₀ := by
    rw [bMaxDepth_le_iff]; intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hilt : i < m := List.mem_range.mp hi
    have hρi : ∀ y, updateEnv ρ x i y ≤ B₁ := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB1
    have hgD := bDepth_bformTranslate_le φ B₁ D S (by omega) (updateEnv ρ x i) E hρi hE1
    have hlogB1 : Nat.log2 B₁ + 1 ≤ (eb + 1) * (Nat.log2 B + 1) := by
      have h1' := nat_log2_pow_le B eb; dsimp only [B₁]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hce' : φ.bformLogCoeff * (eb + 1) ≤ cD - eb := by rw [Nat.mul_comm] at hc; omega
    have hmul : φ.bformLogCoeff * (Nat.log2 B₁ + 1) ≤ (cD - eb) * (Nat.log2 B + 1) :=
      calc φ.bformLogCoeff * (Nat.log2 B₁ + 1)
          ≤ φ.bformLogCoeff * ((eb + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlogB1
        _ = (φ.bformLogCoeff * (eb + 1)) * (Nat.log2 B + 1) := by rw [Nat.mul_assoc]
        _ ≤ (cD - eb) * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ hce'
    omega
  refine ⟨?_, ?_⟩
  · have hce : eb ≤ cD := by omega
    have : (cD - eb) * (Nat.log2 B + 1) + eb * (Nat.log2 B + 1) = cD * (Nat.log2 B + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hce]
    omega
  · have hmemS : ∀ g ∈ fs, g.bSize ≤ B₁ ^ φ.bformSizeExp * S := fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have hilt : i < m := List.mem_range.mp hi
      have hρi : ∀ y, updateEnv ρ x i y ≤ B₁ := fun y => by
        by_cases hy : y = x
        · subst hy; rw [updateEnv_same]; omega
        · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB1
      exact bSize_bformTranslate_le φ B₁ D S (by omega) hS (updateEnv ρ x i) E hρi hE1
    have hsum := bSumSize_le_length_mul (B₁ ^ φ.bformSizeExp * S) fs hmemS
    have hpow : B₁ ^ φ.bformSizeExp = B ^ (eb * φ.bformSizeExp) := (Nat.pow_mul B eb _).symm
    calc bSumSize fs ≤ fs.length * (B₁ ^ φ.bformSizeExp * S) := hsum
      _ ≤ B₁ * (B₁ ^ φ.bformSizeExp * S) := Nat.mul_le_mul_right _ (by simp [fs]; exact hm)
      _ = B ^ (eb + eb * φ.bformSizeExp) * S := by
          dsimp only [B₁]; rw [hpow, ← Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ B ^ eBase * S := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) he)

/-- Bounded universal-left rule compiler on `bformSequent`. -/
theorem dag_bAllL_compile {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hih : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (φ.substNum x s :: Γ) Δ)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.lt s b :: .bAll x b φ :: Γ) Δ) := by
  obtain ⟨cD₁, dC₁, e₁, h1⟩ := hih
  let eb := max 1 b.polyExp
  let Γ' := SigmaB0Form.lt s b :: SigmaB0Form.bAll x b φ :: Γ
  let cD := max (max cD₁ (eb + (eb + 1) * φ.bformLogCoeff))
    (max (bformListLogCoeff (φ.substNum x s :: Γ))
      (max (bformListLogCoeff Γ') (bformListLogCoeff Δ)))
  let dC₀ := max (max dC₁ φ.bformDepthConst)
    (max (bformListDepthConst (φ.substNum x s :: Γ))
      (max (bformListDepthConst Γ') (bformListDepthConst Δ)))
  let dC := dC₀ + (Γ.length + Δ.length + 10) + 120
  let eBase := max (max e₁ (eb + eb * φ.bformSizeExp))
    (max (bformListSizeExp (φ.substNum x s :: Γ))
      (max (bformListSizeExp Γ') (bformListSizeExp Δ)))
  let L := Γ'.length + Δ.length + 10
  let C := 400000 * (L + 5) * (L + 5) * (L + 5)
  have hLpos : 1 ≤ L := by simp [L, Γ']
  have hCpos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  refine ⟨cD, dC, eBase + eb + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  let B₁ := B ^ eb
  have hBB1 : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eb]; omega) B
  have hB1_pos : 1 ≤ B₁ := by omega
  have hE1 : BFormEnvBounded B₁ D S E := hE.mono hBB1 (Nat.le_refl D) (Nat.le_refl S)
  let Fφ := bformTranslate ρ E (φ.substNum x s)
  let Fb := bformTranslate ρ E (.bAll x b φ)
  let Flt := bformTranslate ρ E (.lt s b)
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDF1 := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ (φ.substNum x s :: Γ)
    (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
  have hDFG' := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Γ'
    (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
  have hDFD := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Δ
    (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
  have hlogG : Nat.log2 FΓ.length ≤ Γ.length + Δ.length + 10 := by
    have := nat_log2_le_self_local FΓ.length
    have hlen : FΓ.length = Γ.length := List.length_map _
    omega
  have hlogD : Nat.log2 FΔ.length ≤ Γ.length + Δ.length + 10 := by
    have := nat_log2_le_self_local FΔ.length
    have hlen : FΔ.length = Δ.length := List.length_map _
    omega
  have hDF_max : bMaxDepth (Γ'.map (bformTranslate ρ E)) =
      max Flt.bDepth (max Fb.bDepth (bMaxDepth FΓ)) := by
    simp only [Γ', List.map_cons, bMaxDepth, Flt, Fb, FΓ]
  have hDF1_max : bMaxDepth ((φ.substNum x s :: Γ).map (bformTranslate ρ E)) =
      max Fφ.bDepth (bMaxDepth FΓ) := by
    simp only [List.map_cons, bMaxDepth, Fφ, FΓ]
  let M := B ^ eBase * S
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  let k := s.evalLen ρ (fun U => (E U).length)
  let m := b.evalLen ρ (fun U => (E U).length)
  have hm_le : m ≤ B₁ := Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  by_cases hkm : k < m
  · have hd1 : D + cD₁ * (Nat.log2 B + 1) + dC₁ ≤ d := by
      have : cD₁ ≤ cD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hmul := Nat.mul_le_mul_right (Nat.log2 B + 1) this
      have : dC₁ ≤ dC₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      dsimp only [dC] at hd; omega
    have hp := h1 B D S d hB hS ρ E hρ hE hd1
    dsimp only [bformSequent] at hp; rw [List.map_cons] at hp
    change DAGDerives d (B ^ e₁ * S) (.imp (bBigAnd (Fφ :: FΓ)) (balOr FΔ)) at hp
    let fs := (List.range m).map fun i => bformTranslate (updateEnv ρ x i) E φ
    have hmem : Fφ ∈ fs :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hkm, (bformTranslate_substNum x s E φ ρ).symm⟩
    have ⟨hDfs_log, hSfs⟩ := bformTranslate_range_bounds (cD := cD) (dC₀ := dC₀) (eBase := eBase)
      hB hS (Nat.le_max_left 1 b.polyExp) hE ρ hρ x m φ hm_le
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hDG := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDD := bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDFb : Fb.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Fb.bDepth ≤ bMaxDepth (Γ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have hDFφ : Fφ.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Fφ.bDepth ≤ bMaxDepth ((φ.substNum x s :: Γ).map (bformTranslate ρ E)) := by
        rw [hDF1_max]; omega
      omega
    have hDFG : bMaxDepth FΓ ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : bMaxDepth FΓ ≤ bMaxDepth (Γ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have hDFlt : Flt.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Flt.bDepth ≤ bMaxDepth (Γ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have hlogG1 : Nat.log2 (FΓ.length + 1) ≤ Γ.length + Δ.length + 10 := by
      have := nat_log2_le_self_local (FΓ.length + 1)
      have hlen : FΓ.length = Γ.length := List.length_map _
      omega
    have hlogD1 : Nat.log2 (FΔ.length + 1) ≤ Γ.length + Δ.length + 10 := by
      have := nat_log2_le_self_local (FΔ.length + 1)
      have hlen : FΔ.length = Δ.length := List.length_map _
      omega
    have hlogG2 : Nat.log2 (FΓ.length + 2) ≤ Γ.length + Δ.length + 10 := by
      have := nat_log2_le_self_local (FΓ.length + 2)
      have hlen : FΓ.length = Γ.length := List.length_map _
      omega
    have hhd : D + cD * (Nat.log2 B + 1) + dC₀ + (Γ.length + Δ.length + 10) + 120 ≤ d := by
      dsimp only [dC] at hd; omega
    have hlGc1 : Nat.log2 (Fb :: FΓ).length ≤ Γ.length + Δ.length + 10 := by
      have hl1 := nat_log2_le_self_local (Fb :: FΓ).length
      have hlen : FΓ.length = Γ.length := List.length_map _
      simp only [List.length_cons] at hl1; omega
    have hlGc2 : Nat.log2 (Flt :: Fb :: FΓ).length ≤ Γ.length + Δ.length + 10 := by
      have hl2 := nat_log2_le_self_local (Flt :: Fb :: FΓ).length
      have hlen : FΓ.length = Γ.length := List.length_map _
      simp only [List.length_cons] at hl2; omega
    have hlDc1 : Nat.log2 (Flt :: FΔ).length ≤ Γ.length + Δ.length + 10 := by
      have hl1 := nat_log2_le_self_local (Flt :: FΔ).length
      have hlen : FΔ.length = Δ.length := List.length_map _
      simp only [List.length_cons] at hl1; omega
    have hD_all := dag_quant_proj_depth_le
      (dFb := Fb.bDepth) (dFφ := Fφ.bDepth) (dFlt := Flt.bDepth)
      (dFG := bMaxDepth FΓ) (dFD := bMaxDepth FΔ) (dFs := bMaxDepth fs)
      (bG := (bBigAnd FΓ).bDepth) (bD := (balOr FΔ).bDepth)
      (lG := Nat.log2 FΓ.length) (lD := Nat.log2 FΔ.length)
      (lG1 := Nat.log2 (FΓ.length + 1)) (lD1 := Nat.log2 (FΔ.length + 1)) (lFs := Nat.log2 fs.length)
      (lGc1 := Nat.log2 (Fb :: FΓ).length) (lGc2 := Nat.log2 (Flt :: Fb :: FΓ).length)
      (lDc1 := Nat.log2 (Flt :: FΔ).length)
      (dBase := D + cD * (Nat.log2 B + 1) + dC₀) (lMax := Γ.length + Δ.length + 10) (d := d)
      hDFb hDFφ hDFlt hDFG hDFD (Nat.le_trans hDfs_log (Nat.le_add_right _ _)) hDG hDD hlogG hlogD
      hlogG1 hlogD1 hlGc1 hlGc2 hlDc1 hhd
    have hD_proj : bMaxDepth fs + Nat.log2 fs.length + 14 ≤ d := hD_all.1
    have hD_u : max (balOr FΔ).bDepth (max Fφ.bDepth (bMaxDepth FΓ) + Nat.log2 (FΓ.length + 1) + 2) +
        28 ≤ d := hD_all.2.1
    have hD_s : max Fb.bDepth (max Fφ.bDepth (max (bBigAnd FΓ).bDepth (balOr FΔ).bDepth)) + 60 ≤ d :=
      hD_all.2.2.2.1
    have hD_c : max (balOr FΔ).bDepth (max Fb.bDepth (bMaxDepth FΓ) + Nat.log2 (FΓ.length + 1) + 2) +
        28 ≤ d := hD_all.2.2.2.2.1
    have hD_st : max (max (bMaxDepth (Fb :: FΓ)) (bMaxDepth (Flt :: Fb :: FΓ)))
          (max (bMaxDepth FΔ) (bMaxDepth FΔ)) +
        max (max (Nat.log2 (Fb :: FΓ).length) (Nat.log2 (Flt :: Fb :: FΓ).length))
          (max (Nat.log2 FΔ.length) (Nat.log2 FΔ.length)) + 24 ≤ d := by
      simpa only [bMaxDepth] using hD_all.2.2.2.2.2.2.1
    have hproj := dag_bBigAnd_proj (d := d) fs Fφ hmem hD_proj
    have hu := dag_uncons_bBigAnd_L hp hD_u
    have hs := dag_imp_and_subst_left hproj hu hD_s
    have hc := dag_cons_bBigAnd_L hs hD_c
    have hst := dag_struct hc (Γ₂ := Flt :: Fb :: FΓ) (Δ₂ := FΔ)
      (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx) hD_st
    change DAGDerives d _ (bformSequent ρ E Γ' Δ) at hst
    refine hst.mono (Nat.le_refl d) ?_
    have hs1 : B ^ e₁ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hF : Fφ.bSize ≤ M := Nat.le_trans (bSize_bformTranslate_le (φ.substNum x s) B D S hB hS ρ E hρ hE)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (Nat.le_max_left _ (bformListSizeExp Γ))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))
    have hFlt : Flt.bSize ≤ M := Nat.le_trans (bSize_bformTranslate_le (.lt s b) B D S hB hS ρ E hρ hE)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))
    have hG := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Γ
      (Nat.le_trans (Nat.le_max_right (φ.substNum x s).bformSizeExp _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      (by dsimp only [L, Γ']; simp only [List.length_cons]; omega)
    have hD := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Δ
      (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (by dsimp only [L, Γ']; simp only [List.length_cons]; omega)
    have hlog_fs_B : 600 * (Nat.log2 fs.length + 2) * (bSumSize fs + 1) ≤
        600 * (Nat.log2 B₁ + 2) * (bSumSize fs + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 600
        (Nat.add_le_add_right (nat_log2_mono (by simp [fs]; exact hm_le)) 2))
    have hlen_st : (Fb :: FΓ).length + (Flt :: Fb :: FΓ).length + FΔ.length + FΔ.length + 4 ≤
        2 * L + 8 := by
      simp only [List.length_cons, FΓ, FΔ, List.length_map, L, Γ']; omega
    have hS_st : 4000 * ((Fb :: FΓ).length + (Flt :: Fb :: FΓ).length + FΔ.length + FΔ.length + 4) *
          ((Fb :: FΓ).length + (Flt :: Fb :: FΓ).length + FΔ.length + FΔ.length + 4) *
          (bSumSize (Fb :: FΓ) + bSumSize (Flt :: Fb :: FΓ) + bSumSize FΔ + bSumSize FΔ + 4) ≤
        4000 * (2 * L + 8) * (2 * L + 8) *
          ((bBigAnd fs).bSize + bSumSize FΓ + (Flt.bSize + (bBigAnd fs).bSize + bSumSize FΓ) +
            bSumSize FΔ + bSumSize FΔ + 4) := by
      have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hlen_st) hlen_st
      refine Nat.mul_le_mul hm1 ?_
      dsimp only [bSumSize]
      have hFb_eq : Fb = bBigAnd fs := rfl
      rw [hFb_eq]; omega
    have hC_st : 20000 * (FΓ.length + 3) * (FΓ.length + 3) * (Fb.bSize + bSumSize FΓ + 2) +
          90 * (balOr FΔ).bSize + 500 * (Fb.bSize + bSumSize FΓ + 4) ≤
        20000 * (L + 3) * (L + 3) * ((bBigAnd fs).bSize + bSumSize FΓ + 2) +
          90 * (balOr FΔ).bSize + 500 * ((bBigAnd fs).bSize + bSumSize FΓ + 4) := by
      have hLG : FΓ.length ≤ L := by simp [FΓ, L, Γ']; omega
      have h1' : 20000 * (FΓ.length + 3) * (FΓ.length + 3) ≤ 20000 * (L + 3) * (L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 20000 (Nat.add_le_add_right hLG 3))
          (Nat.add_le_add_right hLG 3)
      have h2' := Nat.mul_le_mul_right ((bBigAnd fs).bSize + bSumSize FΓ + 2) h1'
      change 20000 * (FΓ.length + 3) * (FΓ.length + 3) * ((bBigAnd fs).bSize + bSumSize FΓ + 2) +
          90 * (balOr FΔ).bSize + 500 * ((bBigAnd fs).bSize + bSumSize FΓ + 4) ≤ _
      exact Nat.add_le_add_right (Nat.add_le_add_right h2' _) _
    have hU_st : 20000 * (FΓ.length + 3) * (FΓ.length + 3) * (Fφ.bSize + bSumSize FΓ + 2) +
          90 * (balOr FΔ).bSize + 500 * (Fφ.bSize + bSumSize FΓ + 4) ≤
        20000 * (L + 3) * (L + 3) * (Fφ.bSize + bSumSize FΓ + 2) +
          90 * (balOr FΔ).bSize + 500 * (Fφ.bSize + bSumSize FΓ + 4) := by
      have hLG : FΓ.length ≤ L := by simp [FΓ, L, Γ']; omega
      have h1' : 20000 * (FΓ.length + 3) * (FΓ.length + 3) ≤ 20000 * (L + 3) * (L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 20000 (Nat.add_le_add_right hLG 3))
          (Nat.add_le_add_right hLG 3)
      have h2' := Nat.mul_le_mul_right (Fφ.bSize + bSumSize FΓ + 2) h1'
      exact Nat.add_le_add_right (Nat.add_le_add_right h2' _) _
    have hmain := dag_quant_proj_size_le hB1_pos hMpos hs1 hF hFlt hG hD hSfs
      (bSize_bBigAnd_le FΓ) (bSize_balOr_le FΔ) (bSize_bBigAnd_le fs)
      hlog_fs_B hU_st hC_st hS_st
    have hpow := dag_const_rule_pow_le (S := S) hB hCpos (eBase := eBase + eb)
    have hBM : (cDAGRule + 200) * C * (B₁ * M) = (cDAGRule + 200) * C * (B ^ (eBase + eb) * S) := by
      dsimp only [M, B₁]
      rw [← Nat.mul_assoc (B ^ eb) (B ^ eBase) S, ← Nat.pow_add, Nat.add_comm eb eBase]
    have hfin := Nat.le_trans hmain (Nat.le_trans (le_of_eq hBM) hpow)
    have hfin' := dag_quant_proj_combine hfin
    change _ ≤ B ^ (eBase + eb + cDAGRulePow + C) * S
    have hFb_eq : Fb = bBigAnd fs := rfl
    rw [hFb_eq]
    exact hfin'
  · have hFlt_bot : Flt = .bot := by
      dsimp only [Flt, bformTranslate]
      rw [ite_eq_right_iff]
      exact fun hc => (hkm (of_decide_eq_true hc)).elim
    have hmem : .bot ∈ Γ'.map (bformTranslate ρ E) := by rw [← hFlt_bot]; exact List.mem_cons_self
    refine dag_seq_bot_mem_compile (cD := cD) (dC₀ := dC₀) (eBase := eBase) (eb := eb)
      (C := C) (L := L) hB hS hE ρ hρ
      (by dsimp only [cD, Γ']; omega)
      (by dsimp only [cD]; omega)
      (by dsimp only [dC₀, Γ']; omega)
      (by dsimp only [dC₀]; omega)
      (by dsimp only [eBase, Γ']; omega)
      (by dsimp only [eBase]; omega)
      (Nat.le_refl _)
      (by
        dsimp only [C]
        have hL2 : (L + 2) * (L + 2) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul (by omega) (by omega)
        have h5 : (L + 5) * (L + 5) ≤ (L + 5) * (L + 5) * (L + 5) :=
          Nat.le_mul_of_pos_right _ (by dsimp only [L]; omega)
        calc 2000 * (L + 2) * (L + 2) = 2000 * ((L + 2) * (L + 2)) := by rw [Nat.mul_assoc]
          _ ≤ 2000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_left 2000 (Nat.le_trans hL2 h5)
          _ ≤ 400000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_right _ (by decide)
          _ = 400000 * (L + 5) * (L + 5) * (L + 5) := by simp only [Nat.mul_assoc])
      (by
        dsimp only [dC] at hd
        have hlen : Γ'.length = Γ.length + 2 := rfl
        rw [hlen]; omega)
      hmem

/-- Bounded existential-right rule compiler on `bformSequent`. -/
theorem dag_bExR_compile {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hih : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (φ.substNum x s :: Δ))) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.lt s b :: Γ) (.bEx x b φ :: Δ)) := by
  obtain ⟨cD₁, dC₁, e₁, h1⟩ := hih
  let eb := max 1 b.polyExp
  let Γ' := SigmaB0Form.lt s b :: Γ
  let Δ' := SigmaB0Form.bEx x b φ :: Δ
  let cD := max (max cD₁ (eb + (eb + 1) * φ.bformLogCoeff))
    (max (bformListLogCoeff (φ.substNum x s :: Δ))
      (max (bformListLogCoeff Γ') (bformListLogCoeff Δ')))
  let dC₀ := max (max dC₁ φ.bformDepthConst)
    (max (bformListDepthConst (φ.substNum x s :: Δ))
      (max (bformListDepthConst Γ') (bformListDepthConst Δ')))
  let dC := dC₀ + (Γ.length + Δ.length + 12) + 120
  let eBase := max (max e₁ (eb + eb * φ.bformSizeExp))
    (max (bformListSizeExp (φ.substNum x s :: Δ))
      (max (bformListSizeExp Γ') (bformListSizeExp Δ')))
  let L := Γ.length + Δ.length + 12
  let C := 400000 * (L + 5) * (L + 5) * (L + 5)
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have hCpos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  refine ⟨cD, dC, eBase + eb + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  let B₁ := B ^ eb
  have hBB1 : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eb]; omega) B
  have hB1_pos : 1 ≤ B₁ := by omega
  have hE1 : BFormEnvBounded B₁ D S E := hE.mono hBB1 (Nat.le_refl D) (Nat.le_refl S)
  let Fφ := bformTranslate ρ E (φ.substNum x s)
  let Fb := bformTranslate ρ E (.bEx x b φ)
  let Flt := bformTranslate ρ E (.lt s b)
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  have hDF1 := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ (φ.substNum x s :: Δ)
    (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
  have hDFG' := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Γ'
    (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
  have hDFD' := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Δ'
    (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
  have hlogG : Nat.log2 FΓ.length ≤ L := by
    have := nat_log2_le_self_local FΓ.length; have hlen : FΓ.length = Γ.length := List.length_map _
    dsimp only [L]; omega
  have hlogD : Nat.log2 FΔ.length ≤ L := by
    have := nat_log2_le_self_local FΔ.length; have hlen : FΔ.length = Δ.length := List.length_map _
    dsimp only [L]; omega
  have hDF_max : bMaxDepth (Γ'.map (bformTranslate ρ E)) = max Flt.bDepth (bMaxDepth FΓ) := by
    simp only [Γ', List.map_cons, bMaxDepth, Flt, FΓ]
  have hDFD'_max : bMaxDepth (Δ'.map (bformTranslate ρ E)) = max Fb.bDepth (bMaxDepth FΔ) := by
    simp only [Δ', List.map_cons, bMaxDepth, Fb, FΔ]
  have hDF1_max : bMaxDepth ((φ.substNum x s :: Δ).map (bformTranslate ρ E)) =
      max Fφ.bDepth (bMaxDepth FΔ) := by simp only [List.map_cons, bMaxDepth, Fφ, FΔ]
  let M := B ^ eBase * S
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  let k := s.evalLen ρ (fun U => (E U).length)
  let m := b.evalLen ρ (fun U => (E U).length)
  have hm_le : m ≤ B₁ := Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  by_cases hkm : k < m
  · have hd1 : D + cD₁ * (Nat.log2 B + 1) + dC₁ ≤ d := by
      have : cD₁ ≤ cD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hmul := Nat.mul_le_mul_right (Nat.log2 B + 1) this
      have : dC₁ ≤ dC₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      dsimp only [dC] at hd; omega
    have hp := h1 B D S d hB hS ρ E hρ hE hd1
    dsimp only [bformSequent] at hp; rw [List.map_cons] at hp
    change DAGDerives d (B ^ e₁ * S) (.imp (bBigAnd FΓ) (balOr (Fφ :: FΔ))) at hp
    let fs := (List.range m).map fun i => bformTranslate (updateEnv ρ x i) E φ
    have hmem : Fφ ∈ fs :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hkm, (bformTranslate_substNum x s E φ ρ).symm⟩
    have ⟨hDfs_log, hSfs⟩ := bformTranslate_range_bounds (cD := cD) (dC₀ := dC₀) (eBase := eBase)
      hB hS (Nat.le_max_left 1 b.polyExp) hE ρ hρ x m φ hm_le
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hDG := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDD := bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDFb : Fb.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Fb.bDepth ≤ bMaxDepth (Δ'.map (bformTranslate ρ E)) := by rw [hDFD'_max]; omega
      omega
    have hDFφ : Fφ.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Fφ.bDepth ≤ bMaxDepth ((φ.substNum x s :: Δ).map (bformTranslate ρ E)) := by
        rw [hDF1_max]; omega
      omega
    have hDFG : bMaxDepth FΓ ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : bMaxDepth FΓ ≤ bMaxDepth (Γ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have hDFD : bMaxDepth FΔ ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : bMaxDepth FΔ ≤ bMaxDepth (Δ'.map (bformTranslate ρ E)) := by rw [hDFD'_max]; omega
      omega
    have hDFlt : Flt.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Flt.bDepth ≤ bMaxDepth (Γ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have hlogG1 : Nat.log2 (FΓ.length + 1) ≤ L := by
      have := nat_log2_le_self_local (FΓ.length + 1)
      have hlen : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
    have hlogD1 : Nat.log2 (FΔ.length + 1) ≤ L := by
      have := nat_log2_le_self_local (FΔ.length + 1)
      have hlen : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
    have hlGc1 : Nat.log2 (Flt :: FΓ).length ≤ L := by
      have hl1 := nat_log2_le_self_local (Flt :: FΓ).length
      have hlen : FΓ.length = Γ.length := List.length_map _
      simp only [List.length_cons] at hl1; dsimp only [L]; omega
    have hlDc1 : Nat.log2 (Fb :: FΔ).length ≤ L := by
      have hl1 := nat_log2_le_self_local (Fb :: FΔ).length
      have hlen : FΔ.length = Δ.length := List.length_map _
      simp only [List.length_cons] at hl1; dsimp only [L]; omega
    have hhd : D + cD * (Nat.log2 B + 1) + dC₀ + L + 120 ≤ d := by dsimp only [dC, L] at hd; omega
    have hD_all := dag_quant_proj_depth_le
      (dFb := Fb.bDepth) (dFφ := Fφ.bDepth) (dFlt := Flt.bDepth)
      (dFG := bMaxDepth FΓ) (dFD := bMaxDepth FΔ) (dFs := bMaxDepth fs)
      (bG := (bBigAnd FΓ).bDepth) (bD := (balOr FΔ).bDepth)
      (lG := Nat.log2 FΓ.length) (lD := Nat.log2 FΔ.length)
      (lG1 := Nat.log2 (FΓ.length + 1)) (lD1 := Nat.log2 (FΔ.length + 1)) (lFs := Nat.log2 fs.length)
      (lGc1 := Nat.log2 (Flt :: FΓ).length) (lGc2 := Nat.log2 FΓ.length)
      (lDc1 := Nat.log2 (Fb :: FΔ).length)
      (dBase := D + cD * (Nat.log2 B + 1) + dC₀) (lMax := L) (d := d)
      hDFb hDFφ hDFlt hDFG hDFD (Nat.le_trans hDfs_log (Nat.le_add_right _ _)) hDG hDD hlogG hlogD
      hlogG1 hlogD1 hlGc1 hlogG hlDc1 hhd
    have hD_proj : bMaxDepth fs + Nat.log2 fs.length + 14 ≤ d := hD_all.1
    have hD_u : max (bBigAnd FΓ).bDepth (max Fφ.bDepth (bMaxDepth FΔ) + Nat.log2 (FΔ.length + 1) + 2) +
        28 ≤ d := hD_all.2.2.1
    have hD_s : max Fφ.bDepth (max Fb.bDepth (max (bBigAnd FΓ).bDepth (balOr FΔ).bDepth)) + 60 ≤ d := by
      have := hD_all.2.2.2.1; omega
    have hD_c : max (bBigAnd FΓ).bDepth (max Fb.bDepth (bMaxDepth FΔ) + Nat.log2 (FΔ.length + 1) + 2) +
        28 ≤ d := hD_all.2.2.2.2.2.1
    have hD_st : max (max (bMaxDepth FΓ) (bMaxDepth (Flt :: FΓ)))
          (max (bMaxDepth (Fb :: FΔ)) (bMaxDepth (Fb :: FΔ))) +
        max (max (Nat.log2 FΓ.length) (Nat.log2 (Flt :: FΓ).length))
          (max (Nat.log2 (Fb :: FΔ).length) (Nat.log2 (Fb :: FΔ).length)) + 24 ≤ d := by
      simpa only [bMaxDepth] using hD_all.2.2.2.2.2.2.2
    have hproj := dag_balOr_intro (d := d) fs Fφ hmem hD_proj
    have hu := dag_uncons_balOr_R hp hD_u
    have hs := dag_imp_or_subst_right hproj hu hD_s
    have hc := dag_cons_balOr_R hs hD_c
    have hst := dag_struct hc (Γ₂ := Flt :: FΓ) (Δ₂ := Fb :: FΔ)
      (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx) hD_st
    change DAGDerives d _ (bformSequent ρ E Γ' Δ') at hst
    refine hst.mono (Nat.le_refl d) ?_
    have hs1 : B ^ e₁ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hF : Fφ.bSize ≤ M := Nat.le_trans (bSize_bformTranslate_le (φ.substNum x s) B D S hB hS ρ E hρ hE)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (Nat.le_max_left _ (bformListSizeExp Δ))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))
    have hFlt : Flt.bSize ≤ M := Nat.le_trans (bSize_bformTranslate_le (.lt s b) B D S hB hS ρ E hρ hE)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))
    have hG := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Γ
      (Nat.le_trans (Nat.le_max_right (SigmaB0Form.lt s b).bformSizeExp _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      (by dsimp only [L]; omega)
    have hD := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Δ
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      (by dsimp only [L]; omega)
    have hlog_fs_B : 600 * (Nat.log2 fs.length + 2) * (bSumSize fs + 1) ≤
        600 * (Nat.log2 B₁ + 2) * (bSumSize fs + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 600
        (Nat.add_le_add_right (nat_log2_mono (by simp [fs]; exact hm_le)) 2))
    have hlen_st : FΓ.length + (Flt :: FΓ).length + (Fb :: FΔ).length + (Fb :: FΔ).length + 4 ≤
        2 * L + 8 := by
      simp only [List.length_cons, FΓ, FΔ, List.length_map, L]; omega
    have hS_st : 4000 * (FΓ.length + (Flt :: FΓ).length + (Fb :: FΔ).length + (Fb :: FΔ).length + 4) *
          (FΓ.length + (Flt :: FΓ).length + (Fb :: FΔ).length + (Fb :: FΔ).length + 4) *
          (bSumSize FΓ + bSumSize (Flt :: FΓ) + bSumSize (Fb :: FΔ) + bSumSize (Fb :: FΔ) + 4) ≤
        4000 * (2 * L + 8) * (2 * L + 8) *
          ((balOr fs).bSize + bSumSize FΔ + (Flt.bSize + (balOr fs).bSize + bSumSize FΔ) +
            bSumSize FΓ + bSumSize FΓ + 4) := by
      have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hlen_st) hlen_st
      refine Nat.mul_le_mul hm1 ?_
      dsimp only [bSumSize]
      have hFb_eq : Fb = balOr fs := rfl
      rw [hFb_eq]; omega
    have hC_st : 20000 * (FΔ.length + 3) * (FΔ.length + 3) * (Fb.bSize + bSumSize FΔ + 2) +
          90 * (bBigAnd FΓ).bSize + 500 * (Fb.bSize + bSumSize FΔ + 4) ≤
        20000 * (L + 3) * (L + 3) * ((balOr fs).bSize + bSumSize FΔ + 2) +
          90 * (bBigAnd FΓ).bSize + 500 * ((balOr fs).bSize + bSumSize FΔ + 4) := by
      have hLD : FΔ.length ≤ L := by simp [FΔ, L]; omega
      have h1' : 20000 * (FΔ.length + 3) * (FΔ.length + 3) ≤ 20000 * (L + 3) * (L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 20000 (Nat.add_le_add_right hLD 3))
          (Nat.add_le_add_right hLD 3)
      have h2' := Nat.mul_le_mul_right ((balOr fs).bSize + bSumSize FΔ + 2) h1'
      have hFb_eq : Fb = balOr fs := rfl
      rw [hFb_eq]
      exact Nat.add_le_add_right (Nat.add_le_add_right h2' _) _
    have hU_st : 20000 * (FΔ.length + 3) * (FΔ.length + 3) * (Fφ.bSize + bSumSize FΔ + 2) +
          90 * (bBigAnd FΓ).bSize + 500 * (Fφ.bSize + bSumSize FΔ + 4) ≤
        20000 * (L + 3) * (L + 3) * (Fφ.bSize + bSumSize FΔ + 2) +
          90 * (bBigAnd FΓ).bSize + 500 * (Fφ.bSize + bSumSize FΔ + 4) := by
      have hLD : FΔ.length ≤ L := by simp [FΔ, L]; omega
      have h1' : 20000 * (FΔ.length + 3) * (FΔ.length + 3) ≤ 20000 * (L + 3) * (L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 20000 (Nat.add_le_add_right hLD 3))
          (Nat.add_le_add_right hLD 3)
      have h2' := Nat.mul_le_mul_right (Fφ.bSize + bSumSize FΔ + 2) h1'
      exact Nat.add_le_add_right (Nat.add_le_add_right h2' _) _
    have hmain := dag_quant_proj_size_le hB1_pos hMpos hs1 hF hFlt hD hG hSfs
      (bSize_balOr_le FΔ) (bSize_bBigAnd_le FΓ) (bSize_balOr_le fs)
      hlog_fs_B hU_st hC_st hS_st
    have hpow := dag_const_rule_pow_le (S := S) hB hCpos (eBase := eBase + eb)
    have hBM : (cDAGRule + 200) * C * (B₁ * M) = (cDAGRule + 200) * C * (B ^ (eBase + eb) * S) := by
      dsimp only [M, B₁]
      rw [← Nat.mul_assoc (B ^ eb) (B ^ eBase) S, ← Nat.pow_add, Nat.add_comm eb eBase]
    have hfin := Nat.le_trans hmain (Nat.le_trans (le_of_eq hBM) hpow)
    have hfin' := dag_quant_proj_combine hfin
    change _ ≤ B ^ (eBase + eb + cDAGRulePow + C) * S
    have hFb_eq : Fb = balOr fs := rfl
    have hsz_sum : Fφ.bSize + (balOr fs).bSize + (bBigAnd FΓ).bSize + (balOr FΔ).bSize =
        (balOr fs).bSize + Fφ.bSize + (balOr FΔ).bSize + (bBigAnd FΓ).bSize := by omega
    rw [hFb_eq]
    rw [hsz_sum]
    exact hfin'
  · have hFlt_bot : Flt = .bot := by
      dsimp only [Flt, bformTranslate]
      rw [ite_eq_right_iff]
      exact fun hc => (hkm (of_decide_eq_true hc)).elim
    have hmem : .bot ∈ Γ'.map (bformTranslate ρ E) := by rw [← hFlt_bot]; exact List.mem_cons_self
    refine dag_seq_bot_mem_compile (cD := cD) (dC₀ := dC₀) (eBase := eBase) (eb := eb)
      (C := C) (L := L) hB hS hE ρ hρ
      (by dsimp only [cD, Γ']; omega)
      (by dsimp only [cD, Δ']; omega)
      (by dsimp only [dC₀, Γ']; omega)
      (by dsimp only [dC₀, Δ']; omega)
      (by dsimp only [eBase, Γ']; omega)
      (by dsimp only [eBase, Δ']; omega)
      (by dsimp only [L, Γ', Δ']; simp only [List.length_cons]; omega)
      (by
        dsimp only [C]
        have hL2 : (L + 2) * (L + 2) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul (by omega) (by omega)
        have h5 : (L + 5) * (L + 5) ≤ (L + 5) * (L + 5) * (L + 5) :=
          Nat.le_mul_of_pos_right _ (by dsimp only [L]; omega)
        calc 2000 * (L + 2) * (L + 2) = 2000 * ((L + 2) * (L + 2)) := by rw [Nat.mul_assoc]
          _ ≤ 2000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_left 2000 (Nat.le_trans hL2 h5)
          _ ≤ 400000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_right _ (by decide)
          _ = 400000 * (L + 5) * (L + 5) * (L + 5) := by simp only [Nat.mul_assoc])
      (by
        dsimp only [dC, L] at hd
        have hlen1 : Γ'.length = Γ.length + 1 := rfl
        have hlen2 : Δ'.length = Δ.length + 1 := rfl
        rw [hlen1, hlen2]; omega)
      hmem

/-- Pure-`Nat` helper for `dag_seq_top_mem_compile`. -/
private theorem dag_top_mem_pow_le {B S L : Nat} (_hB : 2 ≤ B) (hS : 1 ≤ S)
    {M : Nat} (hM : B ^ 0 * S ≤ M) {sG sD lD bG bD : Nat}
    (hsG : sG ≤ L * M) (hsD : sD ≤ L * M) (hlD : lD ≤ L)
    (hbG : bG ≤ 2 * sG + 1) (hbD : bD ≤ 2 * sD + 1) :
    (bG + 4 + 1 + (bG + 1 + 1)) + 600 * (lD + 2) * (sD + 1) + 90 * (bG + 1 + bD) + 130 ≤
      B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) := by
  have hMpos : 1 ≤ M := Nat.le_trans (by simp; exact hS) hM
  have h1 : sD + 1 ≤ (L + 1) * M := by
    calc sD + 1 ≤ L * M + M := Nat.add_le_add hsD hMpos
      _ = (L + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : 600 * (lD + 2) * (sD + 1) ≤ 600 * (L + 2) * (L + 2) * M := by
    calc 600 * (lD + 2) * (sD + 1)
        ≤ 600 * (L + 2) * ((L + 1) * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 600 (by omega)) h1
      _ ≤ 600 * (L + 2) * ((L + 2) * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M (by omega))
      _ = 600 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
  have hL_le : L ≤ (L + 2) * (L + 2) :=
    Nat.le_trans (by omega : L ≤ L + 2) (Nat.le_mul_of_pos_right _ (by omega))
  have h4L2 : 4 ≤ (L + 2) * (L + 2) := Nat.mul_le_mul (by omega : 2 ≤ L + 2) (by omega : 2 ≤ L + 2)
  have h184L : 184 * (L * M) ≤ 184 * (L + 2) * (L + 2) * M := by
    calc 184 * (L * M) = 184 * L * M := by rw [Nat.mul_assoc]
      _ ≤ 184 * ((L + 2) * (L + 2)) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 184 hL_le)
      _ = 184 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
  have h180L : 180 * (L * M) ≤ 180 * (L + 2) * (L + 2) * M := by
    calc 180 * (L * M) = 180 * L * M := by rw [Nat.mul_assoc]
      _ ≤ 180 * ((L + 2) * (L + 2)) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 180 hL_le)
      _ = 180 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
  have h2500M : 409 ≤ 1000 * (L + 2) * (L + 2) * M := by
    have h4000 : 409 ≤ 1000 * ((L + 2) * (L + 2)) :=
      Nat.le_trans (by decide : 409 ≤ 1000 * 4) (Nat.mul_le_mul_left 1000 h4L2)
    exact Nat.le_trans (Nat.le_mul_of_pos_right 409 hMpos)
      (Nat.mul_le_mul_right M (by rw [Nat.mul_assoc]; exact h4000))
  have h3 : (bG + 4 + 1 + (bG + 1 + 1)) + 90 * (bG + 1 + bD) + 130 ≤
      1400 * (L + 2) * (L + 2) * M := by
    have h1' : (bG + 4 + 1 + (bG + 1 + 1)) + 90 * (bG + 1 + bD) + 130 =
        92 * bG + 90 * bD + 227 := by omega
    have h2' : 92 * bG + 90 * bD + 227 ≤ 184 * sG + 180 * sD + 409 := by omega
    have h3' : 184 * sG + 180 * sD ≤ 184 * (L * M) + 180 * (L * M) :=
      Nat.add_le_add (Nat.mul_le_mul_left 184 hsG) (Nat.mul_le_mul_left 180 hsD)
    have hlin : (bG + 4 + 1 + (bG + 1 + 1)) + 90 * (bG + 1 + bD) + 130 ≤
        184 * (L * M) + 180 * (L * M) + 409 :=
      Nat.le_trans (le_of_eq h1') (Nat.le_trans h2' (Nat.add_le_add_right h3' 409))
    have hcomb : 184 * (L + 2) * (L + 2) * M + 180 * (L + 2) * (L + 2) * M +
        1000 * (L + 2) * (L + 2) * M ≤ 1400 * (L + 2) * (L + 2) * M := by
      simp only [Nat.mul_assoc]; rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_trans hlin (Nat.le_trans (Nat.add_le_add (Nat.add_le_add h184L h180L) h2500M) hcomb)
  have h2000 : 600 * (L + 2) * (L + 2) * M + 1400 * (L + 2) * (L + 2) * M =
      2000 * (L + 2) * (L + 2) * M := by
    simp only [Nat.mul_assoc]; rw [← Nat.add_mul]
  have hpow : 1 ≤ B ^ cDAGRulePow := Nat.pow_pos (by omega : 0 < B)
  have hsum := Nat.add_le_add h2 h3
  have hrw : (bG + 4 + 1 + (bG + 1 + 1)) + 600 * (lD + 2) * (sD + 1) + 90 * (bG + 1 + bD) + 130 =
      600 * (lD + 2) * (sD + 1) + ((bG + 4 + 1 + (bG + 1 + 1)) + 90 * (bG + 1 + bD) + 130) := by omega
  rw [hrw]
  exact Nat.le_trans hsum (Nat.le_trans (le_of_eq h2000) (Nat.le_mul_of_pos_left _ hpow))

/-- Prep schema for `bAllR`: `((⊤ ∧ A) → (B ∨ C)) → ((A ∧ ¬C) → B)`. -/
theorem dag_bAllR_prep_rule {d s : Nat} {A B C : BForm}
    (h : DAGDerives d s (.imp (.and .top A) (.or B C)))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s + (cDAGRule + 20) * (1 + A.bSize + B.bSize + C.bSize) + 20)
      (.imp (.and A (.neg C)) B) := by
  let sc : BSchema :=
    .imp (.atom 0) (.imp (.imp (.and (.atom 0) (.atom 1)) (.or (.atom 2) (.atom 3)))
      (.imp (.and (.atom 1) (.neg (.atom 3))) (.atom 2)))
  have htop1 : BForm.top.bSize = 1 := rfl
  have ⟨hbD, hbS⟩ := env4_bd .top A B C
  have hS : 1 ≤ BForm.top.bSize + A.bSize + B.bSize + C.bSize := by omega
  have ht := dag_rule4 sc rfl (by decide) (by decide) (by decide) [.top, A, B, C] _ _ d hS hbD hbS
    (by simp only [BForm.bDepth] at hbD ⊢; omega)
  have htop := DAGDerives.ax .axTop (d := d) (s := 1)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega) (by decide)
  change DAGDerives d _ (.imp .top (.imp (.imp (.and .top A) (.or B C)) (.imp (.and A (.neg C)) B))) at ht
  refine ((ht.mp htop).mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Post schema for `bAllR`: `((A ∧ ¬B) → C) → (A → (C ∨ B))`. -/
theorem dag_bAllR_post_rule {d s : Nat} {A B C : BForm}
    (h : DAGDerives d s (.imp (.and A (.neg B)) C))
    (hd : max A.bDepth (max B.bDepth C.bDepth) + 60 ≤ d) :
    DAGDerives d (s + (cDAGRule + 20) * (A.bSize + B.bSize + C.bSize + 1) + 20)
      (.imp A (.or C B)) := by
  let sc : BSchema :=
    .imp (.imp (.and (.atom 0) (.neg (.atom 1))) (.atom 2)) (.imp (.atom 0) (.or (.atom 2) (.atom 1)))
  have htop1 : BForm.top.bSize = 1 := rfl
  have ⟨hbD, hbS⟩ := env4_bd A B C .top
  have hS : 1 ≤ A.bSize + B.bSize + C.bSize + BForm.top.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 sc rfl (by decide) (by decide) (by decide) [A, B, C, .top] _ _ d hS hbD hbS
    (by simp only [BForm.bDepth] at hbD ⊢; omega)
  change DAGDerives d _ (.imp (.imp (.and A (.neg B)) C) (.imp A (.or C B))) at ht
  refine (ht.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Prep schema for `bExL`: `((⊤ ∧ A) → B) → (A → B)`. -/
theorem dag_bExL_prep_rule {d s : Nat} {A B : BForm}
    (h : DAGDerives d s (.imp (.and .top A) B))
    (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s + (cDAGRule + 20) * (1 + A.bSize + B.bSize + 1) + 20) (.imp A B) := by
  let sc : BSchema :=
    .imp (.atom 0) (.imp (.imp (.and (.atom 0) (.atom 1)) (.atom 2)) (.imp (.atom 1) (.atom 2)))
  have htop1 : BForm.top.bSize = 1 := rfl
  have ⟨hbD, hbS⟩ := env4_bd .top A B .top
  have hS : 1 ≤ BForm.top.bSize + A.bSize + B.bSize + BForm.top.bSize := by omega
  have ht := dag_rule4 sc rfl (by decide) (by decide) (by decide) [.top, A, B, .top] _ _ d hS hbD hbS
    (by simp only [BForm.bDepth] at hbD ⊢; omega)
  have htop := DAGDerives.ax .axTop (d := d) (s := 1)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega) (by decide)
  change DAGDerives d _ (.imp .top (.imp (.imp (.and .top A) B) (.imp A B))) at ht
  refine ((ht.mp htop).mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Induction step schema: `(H → (A ∨ R)) → ((A ∧ H) → (B ∨ R)) → (H → (B ∨ R))`. -/
theorem dag_ind_step_rule {d s₁ s₂ : Nat} {H A R B : BForm}
    (h₁ : DAGDerives d s₁ (.imp H (.or A R)))
    (h₂ : DAGDerives d s₂ (.imp (.and A H) (.or B R)))
    (hd : max H.bDepth (max A.bDepth (max R.bDepth B.bDepth)) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + (cDAGRule + 20) * (H.bSize + A.bSize + R.bSize + B.bSize) + 20)
      (.imp H (.or B R)) := by
  let sc : BSchema :=
    .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
      (.imp (.imp (.and (.atom 1) (.atom 0)) (.or (.atom 3) (.atom 2))) (.imp (.atom 0) (.or (.atom 3) (.atom 2))))
  have ⟨hbD, hbS⟩ := env4_bd H A R B
  have hS : 1 ≤ H.bSize + A.bSize + R.bSize + B.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 sc rfl (by decide) (by decide) (by decide) [H, A, R, B] _ _ d hS hbD hbS (by omega)
  change DAGDerives d _ (.imp (.imp H (.or A R)) (.imp (.imp (.and A H) (.or B R)) (.imp H (.or B R)))) at ht
  refine ((ht.mp h₁).mp h₂).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Shared verum-member closing helper when `.top ∈ Δ.map (bformTranslate ρ E)`. -/
theorem dag_seq_top_mem_compile {Γ Δ : List SigmaB0Form}
    {B D S d cD dC₀ eBase eb C L : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {E : Nat → List BForm} (hE : BFormEnvBounded B D S E) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hcG : bformListLogCoeff Γ ≤ cD) (hcD : bformListLogCoeff Δ ≤ cD)
    (hdG : bformListDepthConst Γ ≤ dC₀) (hdD : bformListDepthConst Δ ≤ dC₀)
    (heG : bformListSizeExp Γ ≤ eBase) (heD : bformListSizeExp Δ ≤ eBase)
    (hL : Γ.length + Δ.length + 10 ≤ L)
    (hC : 2000 * (L + 2) * (L + 2) ≤ C)
    (hd : D + cD * (Nat.log2 B + 1) + dC₀ + (Γ.length + Δ.length + 10) + 60 ≤ d)
    (hmem : .top ∈ Δ.map (bformTranslate ρ E)) :
    DAGDerives d (B ^ (eBase + eb + cDAGRulePow + C) * S) (bformSequent ρ E Γ Δ) := by
  have hDG := bMaxDepth_map_le_bound hB hE ρ hρ Γ hcG hdG
  have hDD := bMaxDepth_map_le_bound hB hE ρ hρ Δ hcD hdD
  have hlenG : (Γ.map (bformTranslate ρ E)).length ≤ L := by simp; omega
  have hlenD : (Δ.map (bformTranslate ρ E)).length ≤ L := by simp; omega
  have hlG := nat_log2_mono (by simp; omega :
    (Γ.map (bformTranslate ρ E)).length ≤ Γ.length + Δ.length + 10)
  have hlD := nat_log2_mono (by simp; omega :
    (Δ.map (bformTranslate ρ E)).length ≤ Γ.length + Δ.length + 10)
  have hl0 := nat_log2_le_self_local (Γ.length + Δ.length + 10)
  have hDG' := bDepth_bBigAnd_le (Γ.map (bformTranslate ρ E)) (bMaxDepth (Γ.map (bformTranslate ρ E)))
    (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hDD' := bDepth_balOr_le (Δ.map (bformTranslate ρ E)) (bMaxDepth (Δ.map (bformTranslate ρ E)))
    (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hintr := dag_balOr_intro (d := d) (Δ.map (bformTranslate ρ E)) .top hmem (by omega)
  have hK := (DAGDerives.ax (.axK .top (bBigAnd (Γ.map (bformTranslate ρ E))))
    (d := d) (s := (bBigAnd (Γ.map (bformTranslate ρ E))).bSize + 4)
    (by simp only [FregeAxiom.formula, BForm.bDepth] at *; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)).mp
    (DAGDerives.ax .axTop (d := d) (s := 1)
      (by simp only [FregeAxiom.formula, BForm.bDepth]; omega) (by decide))
  have hsyl := dag_syl hK hintr (by simp only [BForm.bDepth] at *; omega)
  change DAGDerives d _ (bformSequent ρ E Γ Δ) at hsyl
  refine hsyl.mono (Nat.le_refl d) ?_
  let M := B ^ eBase * S
  have hsG := bSumSize_map_le_bound hB hS hE ρ hρ Γ heG (by simpa only [List.length_map] using hlenG)
  have hsD := bSumSize_map_le_bound hB hS hE ρ hρ Δ heD (by simpa only [List.length_map] using hlenD)
  have hM_ge : B ^ 0 * S ≤ M := by
    simp only [Nat.pow_zero, Nat.one_mul, M]; exact Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))
  have htop_le := dag_top_mem_pow_le hB hS hM_ge hsG hsD
    (Nat.le_trans (nat_log2_mono hlenD) (nat_log2_le_self_local L))
    (bSize_bBigAnd_le _) (bSize_balOr_le _)
  have hC_le : 2000 * (L + 2) * (L + 2) ≤ B ^ C := Nat.le_trans hC (nat_le_pow_self hB C)
  have hpow_le : B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) ≤
      B ^ (eBase + eb + cDAGRulePow + C) * S := by
    calc B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M)
        = (2000 * (L + 2) * (L + 2)) * (B ^ cDAGRulePow * M) := by ac_rfl
      _ ≤ B ^ C * (B ^ cDAGRulePow * M) := Nat.mul_le_mul_right _ hC_le
      _ ≤ B ^ C * (B ^ cDAGRulePow * (B ^ eb * M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left M (Nat.pow_pos (by omega))))
      _ = B ^ (eBase + eb + cDAGRulePow + C) * S := by
          dsimp only [M]; simp only [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
  have htop1 : BForm.top.bSize = 1 := rfl
  have htop3 : (.imp (bBigAnd (Γ.map (bformTranslate ρ E))) .top : BForm).bSize =
      (bBigAnd (Γ.map (bformTranslate ρ E))).bSize + 1 + 1 := rfl
  rw [htop1, htop3]
  exact Nat.le_trans htop_le hpow_le
