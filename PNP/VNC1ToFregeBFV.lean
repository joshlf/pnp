/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToFregeFormula

/-!
# Constructive `O(log n)`-Depth `BFV` Witness and Derivation in `DAGFrege`

This module builds the balanced-tree Boolean Formula Value (`BFV`) witness and its internal
`DAGFrege` proof for Cook and Nguyen's (2010, Chapter IX) propositional translation from `VNC¹`
into `O(log n)`-depth polynomial-size Frege (`NC¹`-Frege / `DAGFrege`).

## Main Components

1. **Propositional Schema Congruence (`bformOfPropSchema`, `dag_cong_propSchema`):**
   - Syntactically mirrors `PropSchema.toSigmaB0` inside `BForm`, giving exact equality
     `bformTranslate ρ E (p.toSigmaB0 env) = bformOfPropSchema ... p`.
   - Proves constant-depth, polynomial-size schema congruence `dag_cong_propSchema`.
2. **Constructive `O(log n)`-Depth `BFV` Witness (`bformCompileBFV`, `dag_derives_bfvForm`):**
   - Mirrors `nc1CompileBFV` directly inside `BForm`, unfolding any `BFVSpec` tree over
     `Nat.log2 a + 1` levels using `bformOfPropSchema · bfvGateSchema`.
   - Proves logarithmic depth `D + O(log B)` and polynomial size `B ^ e * S`
     (`bformCompileBFV_bounds`), and constructs explicit polynomial-size `O(log B)`-depth
     `DAGFrege` proofs of `bfvForm spec Y` (`dag_derives_bfvForm`).

All definitions and proofs are constructive and choice-free (`[propext, Quot.sound]`).
-/

namespace PNP.VNC1ToFregeTranslation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

attribute [local irreducible] cDAGRule

/-! ## Section 1: `O(log n)`-Depth `BForm` Witness & `DAGFrege` Derivation of `BFV` -/

/-- Translates a `PropSchema` into `BForm` using the exact same derived-connective expansion as
`PropSchema.toSigmaB0`, so `bformTranslate ρ E (p.toSigmaB0 env)` is syntactically identical to
`bformOfPropSchema (fun k => bformTranslate ρ E (env k)) p`. -/
def bformOfPropSchema (env : Nat → BForm) : PropSchema → BForm
  | .atom i => env i
  | .const b => if b then .top else .bot
  | .neg p => .neg (bformOfPropSchema env p)
  | .and p q => .and (bformOfPropSchema env p) (bformOfPropSchema env q)
  | .or p q => .or (bformOfPropSchema env p) (bformOfPropSchema env q)
  | .imp p q => .or (.neg (bformOfPropSchema env p)) (bformOfPropSchema env q)
  | .iff p q =>
      let a := bformOfPropSchema env p
      let b := bformOfPropSchema env q
      .and (.or (.neg a) b) (.or (.neg b) a)
  | .xorS p q =>
      let a := bformOfPropSchema env p
      let b := bformOfPropSchema env q
      .or (.and a (.neg b)) (.and (.neg a) b)
  | .majS a b c =>
      let x := bformOfPropSchema env a
      let y := bformOfPropSchema env b
      let z := bformOfPropSchema env c
      .or (.and x y) (.and (.or (.and x (.neg y)) (.and (.neg x) y)) z)

/-- Exact syntactic agreement between `bformTranslate` on `PropSchema.toSigmaB0` and
`bformOfPropSchema`. -/
theorem bformTranslate_propSchema (ρ : Nat → Nat) (E : Nat → List BForm)
    (env : Nat → SigmaB0Form) : ∀ p : PropSchema,
      bformTranslate ρ E (p.toSigmaB0 env) =
        bformOfPropSchema (fun k => bformTranslate ρ E (env k)) p
  | .atom _ => rfl
  | .const _ => rfl
  | .neg p => congrArg BForm.neg (bformTranslate_propSchema ρ E env p)
  | .and p q =>
      congrArg₂ BForm.and (bformTranslate_propSchema ρ E env p) (bformTranslate_propSchema ρ E env q)
  | .or p q =>
      congrArg₂ BForm.or (bformTranslate_propSchema ρ E env p) (bformTranslate_propSchema ρ E env q)
  | .imp p q => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.imp, bformTranslate, bformOfPropSchema]
      rw [bformTranslate_propSchema ρ E env p, bformTranslate_propSchema ρ E env q]
  | .iff p q => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.iff, SigmaB0Form.imp, bformTranslate, bformOfPropSchema]
      rw [bformTranslate_propSchema ρ E env p, bformTranslate_propSchema ρ E env q]
  | .xorS p q => by
      dsimp only [PropSchema.toSigmaB0, SigmaB0Form.xorForm, bformTranslate, bformOfPropSchema]
      rw [bformTranslate_propSchema ρ E env p, bformTranslate_propSchema ρ E env q]
  | .majS a b c => by
      dsimp only [PropSchema.toSigmaB0, majForm, SigmaB0Form.xorForm, bformTranslate, bformOfPropSchema]
      rw [bformTranslate_propSchema ρ E env a, bformTranslate_propSchema ρ E env b,
        bformTranslate_propSchema ρ E env c]

/-- Additive depth overhead of `bformOfPropSchema` on `p : PropSchema`. -/
def _root_.PNP.SecondOrderBoundedArith.PropSchema.bDepthPad : PropSchema → Nat
  | .atom _ | .const _ => 0
  | .neg p => p.bDepthPad + 1
  | .and p q | .or p q => max p.bDepthPad q.bDepthPad + 1
  | .imp p q => max p.bDepthPad q.bDepthPad + 2
  | .iff p q | .xorS p q => max p.bDepthPad q.bDepthPad + 3
  | .majS a b c => max (max a.bDepthPad b.bDepthPad) c.bDepthPad + 5

/-- Multiplicative AST size factor of `bformOfPropSchema` on `p : PropSchema`. -/
def _root_.PNP.SecondOrderBoundedArith.PropSchema.bSizeMul : PropSchema → Nat
  | .atom _ | .const _ => 1
  | .neg p => p.bSizeMul + 1
  | .and p q | .or p q => p.bSizeMul + q.bSizeMul + 1
  | .imp p q => p.bSizeMul + q.bSizeMul + 2
  | .iff p q | .xorS p q => 2 * p.bSizeMul + 2 * q.bSizeMul + 5
  | .majS a b c => 3 * a.bSizeMul + 3 * b.bSizeMul + c.bSizeMul + 9

/-- Every `PropSchema` has positive `bSizeMul`. -/
theorem _root_.PNP.SecondOrderBoundedArith.PropSchema.bSizeMul_pos : ∀ p : PropSchema, 1 ≤ p.bSizeMul
  | .atom _ | .const _ => Nat.le_refl 1
  | .neg _ | .and _ _ | .or _ _ | .imp _ _ | .iff _ _ | .xorS _ _ | .majS _ _ _ => by
      dsimp only [PropSchema.bSizeMul]; omega

/-- Depth bound for `bformOfPropSchema`. -/
theorem bDepth_bformOfPropSchema_le (env : Nat → BForm) (D : Nat)
    (hD : ∀ i, (env i).bDepth ≤ D) : ∀ p : PropSchema,
      (bformOfPropSchema env p).bDepth ≤ D + p.bDepthPad
  | .atom i => hD i
  | .const b => by cases b <;> simp [bformOfPropSchema, BForm.bDepth]
  | .neg p => by
      have := bDepth_bformOfPropSchema_le env D hD p
      simp only [bformOfPropSchema, BForm.bDepth, PropSchema.bDepthPad]; omega
  | .and p q | .or p q => by
      have := bDepth_bformOfPropSchema_le env D hD p
      have := bDepth_bformOfPropSchema_le env D hD q
      simp only [bformOfPropSchema, BForm.bDepth, PropSchema.bDepthPad]; omega
  | .imp p q => by
      have := bDepth_bformOfPropSchema_le env D hD p
      have := bDepth_bformOfPropSchema_le env D hD q
      simp only [bformOfPropSchema, BForm.bDepth, PropSchema.bDepthPad]; omega
  | .iff p q | .xorS p q => by
      have := bDepth_bformOfPropSchema_le env D hD p
      have := bDepth_bformOfPropSchema_le env D hD q
      simp only [bformOfPropSchema, BForm.bDepth, PropSchema.bDepthPad]; omega
  | .majS a b c => by
      have := bDepth_bformOfPropSchema_le env D hD a
      have := bDepth_bformOfPropSchema_le env D hD b
      have := bDepth_bformOfPropSchema_le env D hD c
      simp only [bformOfPropSchema, BForm.bDepth, PropSchema.bDepthPad]; omega

/-- Size bound for `bformOfPropSchema`. -/
theorem bSize_bformOfPropSchema_le (env : Nat → BForm) (S : Nat) (hS : 1 ≤ S)
    (hSz : ∀ i, (env i).bSize ≤ S) : ∀ p : PropSchema,
      (bformOfPropSchema env p).bSize ≤ p.bSizeMul * S
  | .atom i => by simpa [bformOfPropSchema, PropSchema.bSizeMul] using hSz i
  | .const b => by cases b <;> simp [bformOfPropSchema, BForm.bSize, PropSchema.bSizeMul, hS]
  | .neg p => by
      have ih := bSize_bformOfPropSchema_le env S hS hSz p
      simp only [bformOfPropSchema, BForm.bSize, PropSchema.bSizeMul, Nat.add_mul, Nat.one_mul]; omega
  | .and p q | .or p q => by
      have ih1 := bSize_bformOfPropSchema_le env S hS hSz p
      have ih2 := bSize_bformOfPropSchema_le env S hS hSz q
      simp only [bformOfPropSchema, BForm.bSize, PropSchema.bSizeMul, Nat.add_mul, Nat.one_mul]; omega
  | .imp p q => by
      have ih1 := bSize_bformOfPropSchema_le env S hS hSz p
      have ih2 := bSize_bformOfPropSchema_le env S hS hSz q
      simp only [bformOfPropSchema, BForm.bSize, PropSchema.bSizeMul, Nat.add_mul]; omega
  | .iff p q | .xorS p q => by
      have ih1 := bSize_bformOfPropSchema_le env S hS hSz p
      have ih2 := bSize_bformOfPropSchema_le env S hS hSz q
      simp only [bformOfPropSchema, BForm.bSize, PropSchema.bSizeMul, Nat.add_mul, Nat.mul_assoc]; omega
  | .majS a b c => by
      have ih1 := bSize_bformOfPropSchema_le env S hS hSz a
      have ih2 := bSize_bformOfPropSchema_le env S hS hSz b
      have ih3 := bSize_bformOfPropSchema_le env S hS hSz c
      simp only [bformOfPropSchema, BForm.bSize, PropSchema.bSizeMul, Nat.add_mul, Nat.mul_assoc]; omega

private theorem propSchema_neg_sz {M R S s₀ a b : Nat} (_hS : 1 ≤ S)
    (ha : a ≤ M * S) (hb : b ≤ M * S) :
    M * s₀ + M * M * (20 * (R + 20) * S + 400) + (R + 20) * (a + b) + 20 ≤
      (M + 1) * s₀ + (M + 1) * (M + 1) * (20 * (R + 20) * S + 400) := by
  let K := 20 * (R + 20) * S + 400
  have hab : a + b ≤ 2 * M * S := by rw [Nat.mul_assoc 2 M S, Nat.two_mul]; omega
  have h1 : (R + 20) * (a + b) ≤ (2 * M) * (20 * (R + 20) * S) := by
    calc (R + 20) * (a + b) ≤ (R + 20) * (2 * M * S) := Nat.mul_le_mul_left _ hab
      _ = (2 * M) * ((R + 20) * S) := by ac_rfl
      _ ≤ (2 * M) * (20 * (R + 20) * S) :=
          Nat.mul_le_mul_left _ (by
            have := Nat.le_mul_of_pos_left ((R + 20) * S) (by decide : 0 < 20)
            simpa only [Nat.mul_assoc] using this)
  have h2a : (2 * M + 1) * K = 2 * M * (20 * (R + 20) * S) + 2 * M * 400 + K := by
    dsimp only [K]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (2 * M)]
  have h2 : (R + 20) * (a + b) + 20 ≤ (2 * M + 1) * K := by dsimp only [K] at h2a ⊢; omega
  have hsq : M * M + (2 * M + 1) = (M + 1) * (M + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hK : M * M * K + (2 * M + 1) * K = (M + 1) * (M + 1) * K := by
    rw [← Nat.add_mul, hsq]
  have hs : M * s₀ ≤ (M + 1) * s₀ := by rw [Nat.add_mul]; omega
  dsimp only [K] at h2 hK; omega

private theorem propSchema_bin_sz {Mp Mq R S s₀ ap bp aq bq : Nat}
    (hap : ap ≤ Mp * S) (hbp : bp ≤ Mp * S) (haq : aq ≤ Mq * S) (hbq : bq ≤ Mq * S) :
    Mp * s₀ + Mp * Mp * (20 * (R + 20) * S + 400) +
      (Mq * s₀ + Mq * Mq * (20 * (R + 20) * S + 400)) +
      (R + 20) * (ap + bp + aq + bq) + 20 ≤
      (Mp + Mq + 1) * s₀ + (Mp + Mq + 1) * (Mp + Mq + 1) * (20 * (R + 20) * S + 400) := by
  let K := 20 * (R + 20) * S + 400
  have h1 : (R + 20) * (ap + bp + aq + bq) ≤ (2 * Mp + 2 * Mq) * (20 * (R + 20) * S) := by
    calc _ ≤ (R + 20) * ((2 * Mp + 2 * Mq) * S) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.two_mul, Nat.two_mul]; omega
      _ = (2 * Mp + 2 * Mq) * ((R + 20) * S) := by ac_rfl
      _ ≤ (2 * Mp + 2 * Mq) * (20 * (R + 20) * S) :=
          Nat.mul_le_mul_left _ (by
            have := Nat.le_mul_of_pos_left ((R + 20) * S) (by decide : 0 < 20)
            simpa only [Nat.mul_assoc] using this)
  have h2a : (2 * Mp + 2 * Mq + 1) * K =
      (2 * Mp + 2 * Mq) * (20 * (R + 20) * S) + (2 * Mp + 2 * Mq) * 400 + K := by
    dsimp only [K]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (2 * Mp + 2 * Mq)]
  have h2 : (R + 20) * (ap + bp + aq + bq) + 20 ≤ (2 * Mp + 2 * Mq + 1) * K := by
    dsimp only [K] at h2a ⊢; omega
  have hsq : Mp * Mp + Mq * Mq + (2 * Mp + 2 * Mq + 1) ≤
      (Mp + Mq + 1) * (Mp + Mq + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have hK := Nat.mul_le_mul_right K hsq
  rw [Nat.add_mul, Nat.add_mul] at hK
  have hs : Mp * s₀ + Mq * s₀ ≤ (Mp + Mq + 1) * s₀ := by
    simp only [Nat.add_mul]; omega
  dsimp only [K] at h2 hK; omega

private theorem propSchema_imp_sz {Mp Mq R S s₀ ap bp aq bq : Nat} (hS : 1 ≤ S)
    (hap : ap ≤ Mp * S) (hbp : bp ≤ Mp * S) (haq : aq ≤ Mq * S) (hbq : bq ≤ Mq * S) :
    Mp * s₀ + Mp * Mp * (20 * (R + 20) * S + 400) + (R + 20) * (ap + bp) + 20 +
      (Mq * s₀ + Mq * Mq * (20 * (R + 20) * S + 400)) +
      (R + 20) * ((ap + 1) + (bp + 1) + aq + bq) + 20 ≤
      (Mp + Mq + 2) * s₀ + (Mp + Mq + 2) * (Mp + Mq + 2) * (20 * (R + 20) * S + 400) := by
  let K := 20 * (R + 20) * S + 400
  have hsum : (ap + bp) + ((ap + 1) + (bp + 1) + aq + bq) ≤
      (4 * Mp + 2 * Mq + 2) * S := by
    simp only [Nat.add_mul, Nat.mul_assoc]; omega
  have h1 : (R + 20) * (ap + bp) + (R + 20) * ((ap + 1) + (bp + 1) + aq + bq) ≤
      (4 * Mp + 2 * Mq + 2) * (20 * (R + 20) * S) := by
    rw [← Nat.mul_add]
    calc _ ≤ (R + 20) * ((4 * Mp + 2 * Mq + 2) * S) := Nat.mul_le_mul_left _ hsum
      _ = (4 * Mp + 2 * Mq + 2) * ((R + 20) * S) := by ac_rfl
      _ ≤ (4 * Mp + 2 * Mq + 2) * (20 * (R + 20) * S) :=
          Nat.mul_le_mul_left _ (by
            have := Nat.le_mul_of_pos_left ((R + 20) * S) (by decide : 0 < 20)
            simpa only [Nat.mul_assoc] using this)
  have h2a : (4 * Mp + 2 * Mq + 4) * K =
      (4 * Mp + 2 * Mq + 2) * (20 * (R + 20) * S) + (4 * Mp + 2 * Mq + 2) * 400 + 2 * K := by
    have : 4 * Mp + 2 * Mq + 4 = (4 * Mp + 2 * Mq + 2) + 2 := by omega
    rw [this, Nat.add_mul]; dsimp only [K]; rw [Nat.mul_add (4 * Mp + 2 * Mq + 2)]
  have hKpos : 400 ≤ K := by dsimp only [K]; omega
  have h2 : (R + 20) * (ap + bp) + 20 + (R + 20) * ((ap + 1) + (bp + 1) + aq + bq) + 20 ≤
      (4 * Mp + 2 * Mq + 4) * K := by omega
  have hsq : Mp * Mp + Mq * Mq + (4 * Mp + 2 * Mq + 4) ≤
      (Mp + Mq + 2) * (Mp + Mq + 2) := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have hK := Nat.mul_le_mul_right K hsq
  rw [Nat.add_mul, Nat.add_mul] at hK
  have hs : Mp * s₀ + Mq * s₀ ≤ (Mp + Mq + 2) * s₀ := by
    simp only [Nat.add_mul]; omega
  dsimp only [K] at h2 hK; omega

private theorem propSchema_iff_sz {Mp Mq R S s₀ ap bp aq bq : Nat} (hS : 1 ≤ S)
    (hap : ap ≤ Mp * S) (hbp : bp ≤ Mp * S) (haq : aq ≤ Mq * S) (hbq : bq ≤ Mq * S) :
    2 * (Mp * s₀ + Mp * Mp * (20 * (R + 20) * S + 400)) +
      2 * (Mq * s₀ + Mq * Mq * (20 * (R + 20) * S + 400)) +
      (R + 20) * (5 * ap + 5 * bp + 5 * aq + 5 * bq + 12) + 100 ≤
      (2 * Mp + 2 * Mq + 5) * s₀ + (2 * Mp + 2 * Mq + 5) * (2 * Mp + 2 * Mq + 5) *
        (20 * (R + 20) * S + 400) := by
  let K := 20 * (R + 20) * S + 400
  have hsum : 5 * ap + 5 * bp + 5 * aq + 5 * bq + 12 ≤ (10 * Mp + 10 * Mq + 15) * S := by
    simp only [Nat.add_mul, Nat.mul_assoc]; omega
  have h1 : (R + 20) * (5 * ap + 5 * bp + 5 * aq + 5 * bq + 12) ≤
      (10 * Mp + 10 * Mq + 15) * (20 * (R + 20) * S) := by
    calc _ ≤ (R + 20) * ((10 * Mp + 10 * Mq + 15) * S) := Nat.mul_le_mul_left _ hsum
      _ = (10 * Mp + 10 * Mq + 15) * ((R + 20) * S) := by ac_rfl
      _ ≤ (10 * Mp + 10 * Mq + 15) * (20 * (R + 20) * S) :=
          Nat.mul_le_mul_left _ (by
            have := Nat.le_mul_of_pos_left ((R + 20) * S) (by decide : 0 < 20)
            simpa only [Nat.mul_assoc] using this)
  have h2a : (10 * Mp + 10 * Mq + 16) * K =
      (10 * Mp + 10 * Mq + 15) * (20 * (R + 20) * S) + (10 * Mp + 10 * Mq + 15) * 400 + K := by
    rw [show 10 * Mp + 10 * Mq + 16 = (10 * Mp + 10 * Mq + 15) + 1 by omega, Nat.add_mul, Nat.one_mul]
    dsimp only [K]; rw [Nat.mul_add (10 * Mp + 10 * Mq + 15)]
  have hKpos : 400 ≤ K := by dsimp only [K]; omega
  have h2 : (R + 20) * (5 * ap + 5 * bp + 5 * aq + 5 * bq + 12) + 100 ≤
      (10 * Mp + 10 * Mq + 16) * K := by omega
  have hsq : 2 * (Mp * Mp) + 2 * (Mq * Mq) + (10 * Mp + 10 * Mq + 16) ≤
      (2 * Mp + 2 * Mq + 5) * (2 * Mp + 2 * Mq + 5) := by
    have hm11 : (2 * Mp) * (2 * Mp) = 4 * (Mp * Mp) :=
      Eq.trans (by ac_rfl : (2 * Mp) * (2 * Mp) = (2 * 2) * (Mp * Mp)) rfl
    have hm22 : (2 * Mq) * (2 * Mq) = 4 * (Mq * Mq) :=
      Eq.trans (by ac_rfl : (2 * Mq) * (2 * Mq) = (2 * 2) * (Mq * Mq)) rfl
    simp only [Nat.add_mul, Nat.mul_add]
    rw [hm11, hm22]; omega
  have hK := Nat.mul_le_mul_right K hsq
  rw [Nat.add_mul, Nat.add_mul] at hK
  have hs : 2 * (Mp * s₀) + 2 * (Mq * s₀) ≤ (2 * Mp + 2 * Mq + 5) * s₀ := by
    simp only [Nat.add_mul, Nat.mul_assoc]; omega
  have hm1 : 2 * (Mp * s₀ + Mp * Mp * K) = 2 * (Mp * s₀) + 2 * (Mp * Mp) * K := by
    rw [Nat.mul_add, ← Nat.mul_assoc 2 (Mp * Mp) K]
  have hm2 : 2 * (Mq * s₀ + Mq * Mq * K) = 2 * (Mq * s₀) + 2 * (Mq * Mq) * K := by
    rw [Nat.mul_add, ← Nat.mul_assoc 2 (Mq * Mq) K]
  dsimp only [K] at h2 hK hm1 hm2 ⊢; omega

private theorem propSchema_maj_sz {M₁ M₂ M₃ R S s₀ x₁ x₂ y₁ y₂ : Nat}
    (_hM1 : 2 ≤ M₁) (_hM2 : 2 ≤ M₂) (hMeq : M₁ + M₂ + 2 = M₃)
    (hx1 : x₁ ≤ M₁ * S) (hx2 : x₂ ≤ M₁ * S) (hy1 : y₁ ≤ M₂ * S) (hy2 : y₂ ≤ M₂ * S) :
    M₁ * s₀ + M₁ * M₁ * (20 * (R + 20) * S + 400) +
      (M₂ * s₀ + M₂ * M₂ * (20 * (R + 20) * S + 400)) +
      (R + 20) * (x₁ + x₂ + y₁ + y₂) + 20 ≤
      M₃ * s₀ + M₃ * M₃ * (20 * (R + 20) * S + 400) := by
  let K := 20 * (R + 20) * S + 400
  have h1 : (R + 20) * (x₁ + x₂ + y₁ + y₂) ≤ (2 * M₁ + 2 * M₂) * (20 * (R + 20) * S) := by
    calc _ ≤ (R + 20) * ((2 * M₁ + 2 * M₂) * S) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.two_mul, Nat.two_mul]; omega
      _ = (2 * M₁ + 2 * M₂) * ((R + 20) * S) := by ac_rfl
      _ ≤ (2 * M₁ + 2 * M₂) * (20 * (R + 20) * S) :=
          Nat.mul_le_mul_left _ (by
            have := Nat.le_mul_of_pos_left ((R + 20) * S) (by decide : 0 < 20)
            simpa only [Nat.mul_assoc] using this)
  have h2a : (2 * M₁ + 2 * M₂ + 1) * K =
      (2 * M₁ + 2 * M₂) * (20 * (R + 20) * S) + (2 * M₁ + 2 * M₂) * 400 + K := by
    dsimp only [K]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add (2 * M₁ + 2 * M₂)]
  have h2 : (R + 20) * (x₁ + x₂ + y₁ + y₂) + 20 ≤ (2 * M₁ + 2 * M₂ + 1) * K := by
    dsimp only [K] at h2a ⊢; omega
  have hsq : M₁ * M₁ + M₂ * M₂ + (2 * M₁ + 2 * M₂ + 1) ≤ M₃ * M₃ := by
    rw [← hMeq]
    have hm1 : M₁ * 2 = 2 * M₁ := Nat.mul_comm M₁ 2
    have hm2 : M₂ * 2 = 2 * M₂ := Nat.mul_comm M₂ 2
    simp only [Nat.add_mul, Nat.mul_add, hm1, hm2]; omega
  have hK := Nat.mul_le_mul_right K hsq
  rw [Nat.add_mul, Nat.add_mul] at hK
  have hs : M₁ * s₀ + M₂ * s₀ ≤ M₃ * s₀ := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right s₀ (by omega)
  dsimp only [K] at h2 hK; omega

private theorem dag_cong_xor_bform {d s₀ R S Mp Mq D : Nat} (hS : 1 ≤ S)
    {p₁ p₂ q₁ q₂ : BForm}
    (hp₁_D : p₁.bDepth ≤ D) (hp₂_D : p₂.bDepth ≤ D)
    (hq₁_D : q₁.bDepth ≤ D) (hq₂_D : q₂.bDepth ≤ D)
    (hp₁_S : p₁.bSize ≤ Mp * S) (hp₂_S : p₂.bSize ≤ Mp * S)
    (hq₁_S : q₁.bSize ≤ Mq * S) (hq₂_S : q₂.bSize ≤ Mq * S)
    (hR_eq : R = cDAGRule)
    (hderP : DAGDerives d (Mp * s₀ + Mp * Mp * (20 * (R + 20) * S + 400)) (p₁.iff p₂))
    (hderQ : DAGDerives d (Mq * s₀ + Mq * Mq * (20 * (R + 20) * S + 400)) (q₁.iff q₂))
    (hd : D + 63 ≤ d) :
    DAGDerives d ((2 * Mp + 2 * Mq + 5) * s₀ + (2 * Mp + 2 * Mq + 5) * (2 * Mp + 2 * Mq + 5) *
        (20 * (R + 20) * S + 400))
      (((p₁.and q₁.neg).or (p₁.neg.and q₁)).iff ((p₂.and q₂.neg).or (p₂.neg.and q₂))) := by
  subst hR_eq
  have hnp := dag_cong_neg hderP (by omega)
  have hnq := dag_cong_neg hderQ (by omega)
  have hL := dag_cong_and hderP hnq (by simp only [BForm.bDepth]; omega)
  have hR := dag_cong_and hnp hderQ (by simp only [BForm.bDepth]; omega)
  refine (dag_cong_or hL hR (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
  have hbd := propSchema_iff_sz (R := cDAGRule) (s₀ := s₀) hS hp₁_S hp₂_S hq₁_S hq₂_S
  have hsum : (cDAGRule + 20) * (q₁.bSize + q₂.bSize) +
      (cDAGRule + 20) * (p₁.bSize + p₂.bSize + (q₁.bSize + 1) + (q₂.bSize + 1)) +
      (cDAGRule + 20) * (p₁.bSize + p₂.bSize) +
      (cDAGRule + 20) * (p₁.bSize + 1 + (p₂.bSize + 1) + q₁.bSize + q₂.bSize) +
      (cDAGRule + 20) * ((p₁.bSize + (q₁.bSize + 1) + 1) + (p₂.bSize + (q₂.bSize + 1) + 1) +
        (p₁.bSize + 1 + q₁.bSize + 1) + (p₂.bSize + 1 + q₂.bSize + 1)) =
      (cDAGRule + 20) * (5 * p₁.bSize + 5 * p₂.bSize + 5 * q₁.bSize + 5 * q₂.bSize + 12) := by
    simp only [← Nat.mul_add]; congr 1; omega
  clear hp₁_D hp₂_D hq₁_D hq₂_D hp₁_S hp₂_S hq₁_S hq₂_S hd hS hL hR hnp hnq hderP hderQ
  simp only [BForm.bSize] at *
  generalize hp₁_sz : p₁.bSize = a1 at hsum hbd ⊢
  generalize hp₂_sz : p₂.bSize = b1 at hsum hbd ⊢
  generalize hq₁_sz : q₁.bSize = a2 at hsum hbd ⊢
  generalize hq₂_sz : q₂.bSize = b2 at hsum hbd ⊢
  omega

/-- Structural congruence lifting through `bformOfPropSchema`: given pointwise equivalences
`env₁ i ↔ env₂ i` in size `s₀`, derives `bformOfPropSchema env₁ p ↔ bformOfPropSchema env₂ p`
in constant depth overhead `p.bDepthPad + 66` and explicit polynomial size. -/
theorem dag_cong_propSchema {d s₀ D S : Nat} {env₁ env₂ : Nat → BForm}
    (hS : 1 ≤ S)
    (hD₁ : ∀ i, (env₁ i).bDepth ≤ D) (hD₂ : ∀ i, (env₂ i).bDepth ≤ D)
    (hS₁ : ∀ i, (env₁ i).bSize ≤ S) (hS₂ : ∀ i, (env₂ i).bSize ≤ S)
    (hpt : ∀ i, DAGDerives d s₀ ((env₁ i).iff (env₂ i))) :
    ∀ p : PropSchema, D + p.bDepthPad + 66 ≤ d →
      DAGDerives d (p.bSizeMul * s₀ +
          p.bSizeMul * p.bSizeMul * (20 * (cDAGRule + 20) * S + 400))
        ((bformOfPropSchema env₁ p).iff (bformOfPropSchema env₂ p))
  | .atom i, _ => by
      refine (hpt i).mono (Nat.le_refl d) ?_
      simp only [PropSchema.bSizeMul, Nat.one_mul]; omega
  | .const b, hd => by
      have hR := cDAGRule_ge_2000
      cases b <;> dsimp only [bformOfPropSchema] <;>
        exact (dag_iff_refl (d := d) _ (by simp [BForm.bDepth]; omega)).mono (Nat.le_refl d)
          (by simp [PropSchema.bSizeMul, BForm.bSize]; generalize cDAGRule = R at hR ⊢; omega)
  | .neg p, hd => by
      have ih := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt p (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have hDp1 := bDepth_bformOfPropSchema_le env₁ D hD₁ p
      have hDp2 := bDepth_bformOfPropSchema_le env₂ D hD₂ p
      have hSp1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ p
      have hSp2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ p
      refine (dag_cong_neg ih (by dsimp only [PropSchema.bDepthPad] at hd; omega)).mono (Nat.le_refl d) ?_
      dsimp only [PropSchema.bSizeMul]
      exact propSchema_neg_sz hS hSp1 hSp2
  | .and p q, hd | .or p q, hd => by
      have ihp := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt p (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have ihq := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt q (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have hDp1 := bDepth_bformOfPropSchema_le env₁ D hD₁ p
      have hDp2 := bDepth_bformOfPropSchema_le env₂ D hD₂ p
      have hDq1 := bDepth_bformOfPropSchema_le env₁ D hD₁ q
      have hDq2 := bDepth_bformOfPropSchema_le env₂ D hD₂ q
      have hSp1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ p
      have hSp2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ p
      have hSq1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ q
      have hSq2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ q
      have hbd := propSchema_bin_sz (R := cDAGRule) (s₀ := s₀) hSp1 hSp2 hSq1 hSq2
      dsimp only [bformOfPropSchema, PropSchema.bSizeMul]
      first
        | exact (dag_cong_and ihp ihq (by dsimp only [PropSchema.bDepthPad] at hd; omega)).mono (Nat.le_refl d) hbd
        | exact (dag_cong_or ihp ihq (by dsimp only [PropSchema.bDepthPad] at hd; omega)).mono (Nat.le_refl d) hbd
  | .imp p q, hd => by
      have ihp := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt p (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have ihq := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt q (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have hDp1 := bDepth_bformOfPropSchema_le env₁ D hD₁ p
      have hDp2 := bDepth_bformOfPropSchema_le env₂ D hD₂ p
      have hDq1 := bDepth_bformOfPropSchema_le env₁ D hD₁ q
      have hDq2 := bDepth_bformOfPropSchema_le env₂ D hD₂ q
      have hSp1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ p
      have hSp2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ p
      have hSq1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ q
      have hSq2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ q
      have hnp := dag_cong_neg ihp (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      refine (dag_cong_or hnp ihq (by simp only [BForm.bDepth]; dsimp only [PropSchema.bDepthPad] at hd; omega)).mono
        (Nat.le_refl d) ?_
      dsimp only [BForm.bSize, PropSchema.bSizeMul]
      have hbd := propSchema_imp_sz (R := cDAGRule) (s₀ := s₀) hS hSp1 hSp2 hSq1 hSq2
      clear hnp ihp ihq; omega
  | .iff p q, hd | .xorS p q, hd => by
      have ihp := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt p (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have ihq := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt q (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have hDp1 := bDepth_bformOfPropSchema_le env₁ D hD₁ p
      have hDp2 := bDepth_bformOfPropSchema_le env₂ D hD₂ p
      have hDq1 := bDepth_bformOfPropSchema_le env₁ D hD₁ q
      have hDq2 := bDepth_bformOfPropSchema_le env₂ D hD₂ q
      have hSp1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ p
      have hSp2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ p
      have hSq1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ q
      have hSq2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ q
      have hnp := dag_cong_neg ihp (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have hnq := dag_cong_neg ihq (by dsimp only [PropSchema.bDepthPad] at hd; omega)
      have hbd := propSchema_iff_sz (R := cDAGRule) (s₀ := s₀) hS hSp1 hSp2 hSq1 hSq2
      dsimp only [bformOfPropSchema, PropSchema.bSizeMul]
      first
        | (have hL := dag_cong_or hnp ihq (by simp only [BForm.bDepth]; dsimp only [PropSchema.bDepthPad] at hd; omega)
           have hR := dag_cong_or hnq ihp (by simp only [BForm.bDepth]; dsimp only [PropSchema.bDepthPad] at hd; omega)
           refine (dag_cong_and hL hR
             (by simp only [BForm.bDepth]; dsimp only [PropSchema.bDepthPad] at hd; omega)).mono (Nat.le_refl d) ?_
           have hsum : (cDAGRule + 20) * ((bformOfPropSchema env₁ p).bSize + (bformOfPropSchema env₂ p).bSize) +
               (cDAGRule + 20) * ((bformOfPropSchema env₁ p).bSize + 1 + ((bformOfPropSchema env₂ p).bSize + 1) +
                 (bformOfPropSchema env₁ q).bSize + (bformOfPropSchema env₂ q).bSize) +
               (cDAGRule + 20) * ((bformOfPropSchema env₁ q).bSize + (bformOfPropSchema env₂ q).bSize) +
               (cDAGRule + 20) * ((bformOfPropSchema env₁ q).bSize + 1 + ((bformOfPropSchema env₂ q).bSize + 1) +
                 (bformOfPropSchema env₁ p).bSize + (bformOfPropSchema env₂ p).bSize) +
               (cDAGRule + 20) * (((bformOfPropSchema env₁ p).bSize + 1 + (bformOfPropSchema env₁ q).bSize + 1) +
                 ((bformOfPropSchema env₂ p).bSize + 1 + (bformOfPropSchema env₂ q).bSize + 1) +
                 ((bformOfPropSchema env₁ q).bSize + 1 + (bformOfPropSchema env₁ p).bSize + 1) +
                 ((bformOfPropSchema env₂ q).bSize + 1 + (bformOfPropSchema env₂ p).bSize + 1)) =
               (cDAGRule + 20) * (5 * (bformOfPropSchema env₁ p).bSize + 5 * (bformOfPropSchema env₂ p).bSize +
                 5 * (bformOfPropSchema env₁ q).bSize + 5 * (bformOfPropSchema env₂ q).bSize + 12) := by
             simp only [← Nat.mul_add]; congr 1; omega
           simp only [BForm.bSize] at *; clear hL hR hnp hnq ihp ihq; omega)
        | (have hL := dag_cong_and ihp hnq (by simp only [BForm.bDepth]; dsimp only [PropSchema.bDepthPad] at hd; omega)
           have hR := dag_cong_and hnp ihq (by simp only [BForm.bDepth]; dsimp only [PropSchema.bDepthPad] at hd; omega)
           refine (dag_cong_or hL hR
             (by simp only [BForm.bDepth]; dsimp only [PropSchema.bDepthPad] at hd; omega)).mono (Nat.le_refl d) ?_
           have hsum : (cDAGRule + 20) * ((bformOfPropSchema env₁ q).bSize + (bformOfPropSchema env₂ q).bSize) +
               (cDAGRule + 20) * ((bformOfPropSchema env₁ p).bSize + (bformOfPropSchema env₂ p).bSize +
                 ((bformOfPropSchema env₁ q).bSize + 1) + ((bformOfPropSchema env₂ q).bSize + 1)) +
               (cDAGRule + 20) * ((bformOfPropSchema env₁ p).bSize + (bformOfPropSchema env₂ p).bSize) +
               (cDAGRule + 20) * ((bformOfPropSchema env₁ p).bSize + 1 + ((bformOfPropSchema env₂ p).bSize + 1) +
                 (bformOfPropSchema env₁ q).bSize + (bformOfPropSchema env₂ q).bSize) +
               (cDAGRule + 20) * (((bformOfPropSchema env₁ p).bSize + ((bformOfPropSchema env₁ q).bSize + 1) + 1) +
                 ((bformOfPropSchema env₂ p).bSize + ((bformOfPropSchema env₂ q).bSize + 1) + 1) +
                 ((bformOfPropSchema env₁ p).bSize + 1 + (bformOfPropSchema env₁ q).bSize + 1) +
                 ((bformOfPropSchema env₂ p).bSize + 1 + (bformOfPropSchema env₂ q).bSize + 1)) =
               (cDAGRule + 20) * (5 * (bformOfPropSchema env₁ p).bSize + 5 * (bformOfPropSchema env₂ p).bSize +
                 5 * (bformOfPropSchema env₁ q).bSize + 5 * (bformOfPropSchema env₂ q).bSize + 12) := by
             simp only [← Nat.mul_add]; congr 1; omega
           simp only [BForm.bSize] at *; clear hL hR hnp hnq ihp ihq; omega)
  | .majS a b c, hd => by
      have hpad := fun (x : PropSchema) => Nat.zero_le x.bDepthPad
      have iha := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt a
        (by dsimp only [PropSchema.bDepthPad] at hd ⊢; omega)
      have ihb := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt b
        (by dsimp only [PropSchema.bDepthPad] at hd ⊢; omega)
      have ihc := dag_cong_propSchema hS hD₁ hD₂ hS₁ hS₂ hpt c
        (by dsimp only [PropSchema.bDepthPad] at hd ⊢; omega)
      have hDa1 := bDepth_bformOfPropSchema_le env₁ D hD₁ a
      have hDa2 := bDepth_bformOfPropSchema_le env₂ D hD₂ a
      have hDb1 := bDepth_bformOfPropSchema_le env₁ D hD₁ b
      have hDb2 := bDepth_bformOfPropSchema_le env₂ D hD₂ b
      have hDc1 := bDepth_bformOfPropSchema_le env₁ D hD₁ c
      have hDc2 := bDepth_bformOfPropSchema_le env₂ D hD₂ c
      have hSa1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ a
      have hSa2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ a
      have hSb1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ b
      have hSb2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ b
      have hSc1 := bSize_bformOfPropSchema_le env₁ S hS hS₁ c
      have hSc2 := bSize_bformOfPropSchema_le env₂ S hS hS₂ c
      let Dab := D + max a.bDepthPad b.bDepthPad
      have h1 := dag_cong_and iha ihb (by dsimp only [PropSchema.bDepthPad] at hd ⊢; omega)
      have h1_sz : (bformOfPropSchema env₁ (.and a b)).bSize ≤ (a.bSizeMul + b.bSizeMul + 1) * S := by
        dsimp only [bformOfPropSchema, BForm.bSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have h1_sz2 : (bformOfPropSchema env₂ (.and a b)).bSize ≤ (a.bSizeMul + b.bSizeMul + 1) * S := by
        dsimp only [bformOfPropSchema, BForm.bSize]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have h1_m := h1.mono (Nat.le_refl d) (propSchema_bin_sz (R := cDAGRule) (s₀ := s₀) hSa1 hSa2 hSb1 hSb2)
      have hxor := dag_cong_xor_bform hS (D := Dab) (by omega) (by omega) (by omega) (by omega)
        hSa1 hSa2 hSb1 hSb2 rfl iha ihb
        (by dsimp only [Dab, PropSchema.bDepthPad] at hd ⊢; omega)
      have hxor_D1 : (((bformOfPropSchema env₁ a).and (bformOfPropSchema env₁ b).neg).or
          ((bformOfPropSchema env₁ a).neg.and (bformOfPropSchema env₁ b))).bDepth ≤ Dab + 3 := by
        simp only [BForm.bDepth, Dab]; omega
      have hxor_D2 : (((bformOfPropSchema env₂ a).and (bformOfPropSchema env₂ b).neg).or
          ((bformOfPropSchema env₂ a).neg.and (bformOfPropSchema env₂ b))).bDepth ≤ Dab + 3 := by
        simp only [BForm.bDepth, Dab]; omega
      have hxor_S1 : (bformOfPropSchema env₁ (.xorS a b)).bSize ≤
          (2 * a.bSizeMul + 2 * b.bSizeMul + 5) * S := by
        simp only [bformOfPropSchema, BForm.bSize, Nat.add_mul, Nat.mul_assoc]; omega
      have hxor_S2 : (bformOfPropSchema env₂ (.xorS a b)).bSize ≤
          (2 * a.bSizeMul + 2 * b.bSizeMul + 5) * S := by
        simp only [bformOfPropSchema, BForm.bSize, Nat.add_mul, Nat.mul_assoc]; omega
      have h2 := dag_cong_and hxor ihc (by
        dsimp only [Dab, PropSchema.bDepthPad] at hd hxor_D1 hxor_D2 ⊢; omega)
      have h1_D1 : ((bformOfPropSchema env₁ a).and (bformOfPropSchema env₁ b)).bDepth ≤ Dab + 1 := by
        simp only [BForm.bDepth, Dab]; omega
      have h1_D2 : ((bformOfPropSchema env₂ a).and (bformOfPropSchema env₂ b)).bDepth ≤ Dab + 1 := by
        simp only [BForm.bDepth, Dab]; omega
      have h2_D1 : (((bformOfPropSchema env₁ a).and (bformOfPropSchema env₁ b).neg).or
          ((bformOfPropSchema env₁ a).neg.and (bformOfPropSchema env₁ b)) |>.and
          (bformOfPropSchema env₁ c)).bDepth ≤ max (Dab + 3) (D + c.bDepthPad) + 1 := by
        simp only [BForm.bDepth]; omega
      have h2_D2 : (((bformOfPropSchema env₂ a).and (bformOfPropSchema env₂ b).neg).or
          ((bformOfPropSchema env₂ a).neg.and (bformOfPropSchema env₂ b)) |>.and
          (bformOfPropSchema env₂ c)).bDepth ≤ max (Dab + 3) (D + c.bDepthPad) + 1 := by
        simp only [BForm.bDepth]; omega
      have h2_m := h2.mono (Nat.le_refl d)
        (propSchema_bin_sz (R := cDAGRule) (s₀ := s₀) hxor_S1 hxor_S2 hSc1 hSc2)
      have h2_S1 : (bformOfPropSchema env₁ (.and (.xorS a b) c)).bSize ≤
          (2 * a.bSizeMul + 2 * b.bSizeMul + 5 + c.bSizeMul + 1) * S := by
        simp only [bformOfPropSchema, BForm.bSize, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hxor_S1 ⊢
        omega
      have h2_S2 : (bformOfPropSchema env₂ (.and (.xorS a b) c)).bSize ≤
          (2 * a.bSizeMul + 2 * b.bSizeMul + 5 + c.bSizeMul + 1) * S := by
        simp only [bformOfPropSchema, BForm.bSize, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hxor_S2 ⊢
        omega
      dsimp only [bformOfPropSchema, PropSchema.bSizeMul] at h1_sz h1_sz2 h2_S1 h2_S2 ⊢
      refine (dag_cong_or h1_m h2_m ?_).mono (Nat.le_refl d) ?_
      · clear iha ihb ihc h1 hxor h2 h1_m h2_m hxor_S1 hxor_S2 h2_S1 h2_S2 h1_sz h1_sz2
          hSa1 hSa2 hSb1 hSb2 hSc1 hSc2 hDa1 hDa2 hDb1 hDb2 hDc1 hDc2 hxor_D1 hxor_D2
        dsimp only [PropSchema.bDepthPad, Dab] at hd h1_D1 h1_D2 h2_D1 h2_D2 ⊢
        omega
      · have hap := a.bSizeMul_pos; have hbp := b.bSizeMul_pos; have hcp := c.bSizeMul_pos
        exact propSchema_maj_sz (by omega) (by omega) (by omega) h1_sz h1_sz2 h2_S1 h2_S2

/-- Instantiates the fixed 3-bit boolean / 4-to-2 CSA gate schema `bfvGateSchema` directly as a
`BForm` matching `bformTranslate ρ E (bfvGateForm ...)`. -/
def bformBfvGate (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : BForm) : BForm :=
  bformOfPropSchema (bformEnvOf [g0, g1, g2, c0, c1, c2, c3, c4, c5, c6]) bfvGateSchema

/-- Exact syntactic agreement between `bformTranslate` of `bfvGateForm` and `bformBfvGate`. -/
theorem bformTranslate_bfvGateForm (ρ : Nat → Nat) (E : Nat → List BForm)
    (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : SigmaB0Form) :
    bformTranslate ρ E (bfvGateForm g0 g1 g2 c0 c1 c2 c3 c4 c5 c6) =
      bformBfvGate
        (bformTranslate ρ E g0) (bformTranslate ρ E g1) (bformTranslate ρ E g2)
        (bformTranslate ρ E c0) (bformTranslate ρ E c1) (bformTranslate ρ E c2)
        (bformTranslate ρ E c3) (bformTranslate ρ E c4) (bformTranslate ρ E c5)
        (bformTranslate ρ E c6) := by
  dsimp only [bfvGateForm, bformBfvGate]
  rw [bformTranslate_propSchema]
  congr 1; funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => rfl

/-- Constant power-of-two exponent absorbing `bfvGateSchema.bSizeMul` per binary tree level. -/
@[irreducible] def cBFVGatePow : Nat :=
  Nat.log2 (bfvGateSchema.bSizeMul + 1) + 1

/-- `bfvGateSchema.bSizeMul ≤ 2 ^ cBFVGatePow`. -/
theorem bfvGateSchema_bSizeMul_le_pow : bfvGateSchema.bSizeMul ≤ 2 ^ cBFVGatePow := by
  have hlt := (Nat.log2_lt (by omega : bfvGateSchema.bSizeMul + 1 ≠ 0)).mp (Nat.lt_succ_self _)
  unfold cBFVGatePow; omega

/-- Unfolds a `BFVSpec` binary tree node `m` over `rem` levels directly into `W` `BForm` trees. -/
def bformBFVNode (spec : BFVSpec) (ρ : Nat → Nat) (E : Nat → List BForm) (a W : Nat) :
    Nat → Nat → List BForm
  | 0, m =>
      if a ≤ m then
        (List.range W).map fun j =>
          bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E spec.leaf
      else List.replicate W .bot
  | rem + 1, m =>
      if a ≤ m then
        (List.range W).map fun j =>
          bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E spec.leaf
      else if 0 < m then
        let left := bformBFVNode spec ρ E a W rem (2 * m)
        let right := bformBFVNode spec ρ E a W rem (2 * m + 1)
        let child := left ++ right
        (List.range W).map fun j =>
          let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
          let tapF (r : Fin 7) : BForm :=
            match (List.range (2 * W)).find? (fun d =>
              satArithOnly (updateEnv ρ' spec.dVar d) (fun U => (E U).length) (spec.sel r)) with
            | none => .bot
            | some d => child.getD d .bot
          bformBfvGate
            (bformTranslate ρ' E spec.g0) (bformTranslate ρ' E spec.g1)
            (bformTranslate ρ' E spec.g2)
            (tapF 0) (tapF 1) (tapF 2) (tapF 3) (tapF 4) (tapF 5) (tapF 6)
      else List.replicate W .bot

/-- Compiles a `BFVSpec` into `2 * a * W` `BForm` formulas of depth `O(log B)` and polynomial size
by unfolding every tree node over `H = Nat.log2 a + 1` levels. -/
def bformCompileBFV (spec : BFVSpec) (ρ : Nat → Nat) (E : Nat → List BForm) : List BForm :=
  let a := spec.aTerm.evalLen ρ (fun U => (E U).length)
  let W := spec.wTerm.evalLen ρ (fun U => (E U).length)
  let H := Nat.log2 a + 1
  ((List.range (2 * a)).map fun m => bformBFVNode spec ρ E a W H m).flatten

/-- Exact length of `bformBFVNode` is always `W`. -/
@[simp] theorem bformBFVNode_length (spec : BFVSpec) (ρ : Nat → Nat) (E : Nat → List BForm)
    (a W : Nat) : ∀ rem m : Nat, (bformBFVNode spec ρ E a W rem m).length = W
  | 0, m => by dsimp only [bformBFVNode]; split <;> simp
  | _ + 1, m => by dsimp only [bformBFVNode]; split <;> [simp; (split <;> simp)]

private theorem flatten_map_fixed_len_bform {α β : Type} (l : List α) (f : α → List β) (w : Nat)
    (hf : ∀ a ∈ l, (f a).length = w) : (l.map f).flatten.length = l.length * w := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        hf a List.mem_cons_self, ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem getElem?_flatten_map_range_bform {β : Type} (n w : Nat) (f : Nat → List β)
    (hf : ∀ i < n, (f i).length = w) (i k : Nat) (hi : i < n) (hk : k < w) :
    GetElem?.getElem? ((List.range n).map f).flatten (i * w + k) = GetElem?.getElem? (f i) k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      have hlen : ((List.range n).map f).flatten.length = n * w := by
        rw [flatten_map_fixed_len_bform (List.range n) f w
          (fun a ha => hf a (Nat.lt_succ_of_lt (List.mem_range.mp ha))), List.length_range]
      by_cases hin : i < n
      · have hlt : i * w + k < ((List.range n).map f).flatten.length := by
          rw [hlen]
          have h1 : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right w hin
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [List.getElem?_append_left hlt]
        exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i hin
      · have hieq : i = n := by omega
        subst hieq
        have hge : ((List.range i).map f).flatten.length ≤ i * w + k := by rw [hlen]; omega
        rw [List.getElem?_append_right hge, hlen, Nat.add_sub_cancel_left]

/-- Exact length of `bformCompileBFV spec ρ E` equals `spec.lenTerm.evalLen ρ L`. -/
@[simp] theorem bformCompileBFV_length (spec : BFVSpec) (ρ : Nat → Nat) (E : Nat → List BForm) :
    (bformCompileBFV spec ρ E).length = spec.lenTerm.evalLen ρ (fun U => (E U).length) := by
  dsimp only [bformCompileBFV, BFVSpec.lenTerm, NumTerm.evalLen]
  rw [flatten_map_fixed_len_bform (List.range _) _ _ (fun _ _ => bformBFVNode_length _ _ _ _ _ _ _),
    List.length_range, Nat.two_mul]

/-- Exact block lookup in `bformCompileBFV`: position `m * W + j` equals entry `j` of
`bformBFVNode spec ρ E a W (Nat.log2 a + 1) m`. -/
theorem bformCompileBFV_getD (spec : BFVSpec) (ρ : Nat → Nat) (E : Nat → List BForm)
    (m j : Nat)
    (hm : m < 2 * spec.aTerm.evalLen ρ (fun U => (E U).length))
    (hj : j < spec.wTerm.evalLen ρ (fun U => (E U).length)) :
    (bformCompileBFV spec ρ E).getD (m * spec.wTerm.evalLen ρ (fun U => (E U).length) + j) .bot =
      (bformBFVNode spec ρ E (spec.aTerm.evalLen ρ (fun U => (E U).length))
        (spec.wTerm.evalLen ρ (fun U => (E U).length))
        (Nat.log2 (spec.aTerm.evalLen ρ (fun U => (E U).length)) + 1) m).getD j .bot := by
  dsimp only [bformCompileBFV]
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatten_map_range_bform _ _ _ (fun _ _ => bformBFVNode_length _ _ _ _ _ _ _) m j hm hj,
    ← List.getD_eq_getElem?_getD]

/-- Fuel independence of `bformBFVNode`: once `a ≤ 2 ^ rem * m` (or `m = 0`), the unfolded `W`-bit
formula block is completely independent of `rem`. -/
theorem bformBFVNode_eq_of_ge (spec : BFVSpec) (ρ : Nat → Nat) (E : Nat → List BForm) (a W : Nat) :
    ∀ (rem₁ rem₂ m : Nat),
      (m = 0 ∨ a ≤ 2 ^ rem₁ * m) → (m = 0 ∨ a ≤ 2 ^ rem₂ * m) →
      bformBFVNode spec ρ E a W rem₁ m = bformBFVNode spec ρ E a W rem₂ m
  | 0, 0, _, _, _ => rfl
  | 0, rem₂ + 1, m, h1, _ => by
      dsimp only [bformBFVNode]
      by_cases ham : a ≤ m
      · simp [ham]
      · have hm0 : m = 0 := by
          rcases h1 with rfl | h
          · rfl
          · simp only [Nat.pow_zero, Nat.one_mul] at h; omega
        subst hm0; simp [ham]
  | rem₁ + 1, 0, m, _, h2 => by
      dsimp only [bformBFVNode]
      by_cases ham : a ≤ m
      · simp [ham]
      · have hm0 : m = 0 := by
          rcases h2 with rfl | h
          · rfl
          · simp only [Nat.pow_zero, Nat.one_mul] at h; omega
        subst hm0; simp [ham]
  | rem₁ + 1, rem₂ + 1, m, h1, h2 => by
      dsimp only [bformBFVNode]
      by_cases ham : a ≤ m
      · simp [ham]
      · by_cases hm0 : 0 < m
        · simp only [ham, ↓reduceIte, hm0]
          have h1' : a ≤ 2 ^ rem₁ * (2 * m) := by
            rcases h1 with rfl | h; · omega
            rw [Nat.pow_succ] at h; calc a ≤ 2 ^ rem₁ * 2 * m := h
              _ = 2 ^ rem₁ * (2 * m) := Nat.mul_assoc _ _ _
          have h2' : a ≤ 2 ^ rem₂ * (2 * m) := by
            rcases h2 with rfl | h; · omega
            rw [Nat.pow_succ] at h; calc a ≤ 2 ^ rem₂ * 2 * m := h
              _ = 2 ^ rem₂ * (2 * m) := Nat.mul_assoc _ _ _
          have hL := bformBFVNode_eq_of_ge spec ρ E a W rem₁ rem₂ (2 * m) (Or.inr h1') (Or.inr h2')
          have hR := bformBFVNode_eq_of_ge spec ρ E a W rem₁ rem₂ (2 * m + 1)
            (Or.inr (Nat.le_trans h1' (Nat.mul_le_mul_left _ (by omega))))
            (Or.inr (Nat.le_trans h2' (Nat.mul_le_mul_left _ (by omega))))
          rw [hL, hR]
        · simp [ham, hm0]

/-- Logarithmic depth and polynomial size bounds for `bformCompileBFV`. -/
theorem bformCompileBFV_bounds (spec : BFVSpec) :
    ∃ (cB dB eL eS : Nat), ∀ (B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ x, ρ x ≤ B) → BFormEnvBounded B D S E →
        (bformCompileBFV spec ρ E).length ≤ B ^ eL ∧
        ∀ f ∈ bformCompileBFV spec ρ E,
          f.bDepth ≤ D + cB * (Nat.log2 B + 1) + dB ∧
          f.bSize ≤ B ^ eS * S := by
  let eA := spec.aTerm.polyExp
  let eW := spec.wTerm.polyExp
  let eM := max (eA + 1) eW
  let cG := max spec.leaf.bformLogCoeff (max spec.g0.bformLogCoeff
    (max spec.g1.bformLogCoeff spec.g2.bformLogCoeff))
  let dG := max spec.leaf.bformDepthConst (max spec.g0.bformDepthConst
    (max spec.g1.bformDepthConst spec.g2.bformDepthConst))
  let kG := max spec.leaf.bformSizeExp (max spec.g0.bformSizeExp
    (max spec.g1.bformSizeExp spec.g2.bformSizeExp))
  let cB := (eM + 1) * cG + bfvGateSchema.bDepthPad * eA
  let dB := dG + bfvGateSchema.bDepthPad
  let eL := eA + eW + 1
  let eS := eM * kG + cBFVGatePow * (eA + 1) + 2
  refine ⟨cB, dB, eL, eS, fun B D S hB hS ρ E hρ hE => ?_⟩
  let a := spec.aTerm.evalLen ρ (fun U => (E U).length)
  let W := spec.wTerm.evalLen ρ (fun U => (E U).length)
  let H := Nat.log2 a + 1
  have ha_le : a ≤ B ^ eA := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 spec.aTerm
  have hW_le : W ≤ B ^ eW := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 spec.wTerm
  have h2a_le : 2 * a ≤ B ^ (eA + 1) := by
    calc 2 * a ≤ B * B ^ eA := Nat.mul_le_mul hB ha_le
      _ = B ^ (eA + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlen_le : (bformCompileBFV spec ρ E).length ≤ B ^ eL := by
    rw [bformCompileBFV_length]
    dsimp only [BFVSpec.lenTerm, NumTerm.evalLen, eL]
    rw [← Nat.two_mul]
    calc 2 * a * W ≤ B ^ (eA + 1) * B ^ eW := Nat.mul_le_mul h2a_le hW_le
      _ = B ^ (eA + eW + 1) := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨hlen_le, fun f hf => ?_⟩
  let Bm := B ^ eM
  have heM_pos : 1 ≤ eM := by dsimp only [eM]; omega
  have hBBm : B ≤ Bm := Nat.le_self_pow (by omega) B
  have hBm2 : 2 ≤ Bm := Nat.le_trans hB hBBm
  have h2aM : 2 * a ≤ Bm := Nat.le_trans h2a_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hWM : W ≤ Bm := Nat.le_trans hW_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  have hlog_Bm : Nat.log2 Bm + 1 ≤ (eM + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B eM; dsimp only [Bm]; rw [Nat.add_mul, Nat.one_mul]; omega
  let Dg := D + (eM + 1) * cG * (Nat.log2 B + 1) + dG
  let Sg := B ^ (eM * kG) * S
  have hSg_pos : 1 ≤ Sg := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hρmj : ∀ m j, m < 2 * a → j < W →
      ∀ y, updateEnv (updateEnv ρ spec.mVar m) spec.jVar j y ≤ Bm := by
    intro m j hm hj y
    by_cases hyj : y = spec.jVar
    · subst hyj; rw [updateEnv_same]; omega
    · rw [updateEnv_ne _ _ hyj]
      by_cases hym : y = spec.mVar
      · subst hym; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hym]; exact Nat.le_trans (hρ y) hBBm
  have hform_ok : ∀ (θ : SigmaB0Form),
      θ.bformLogCoeff ≤ cG → θ.bformDepthConst ≤ dG → θ.bformSizeExp ≤ kG →
      ∀ m j, m < 2 * a → j < W →
        let r := bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E θ
        r.bDepth ≤ Dg ∧ r.bSize ≤ Sg := by
    intro θ hθc hθd hθk m j hm hj
    have hD := bDepth_bformTranslate_le θ Bm D S hBm2 _ E (hρmj m j hm hj)
      (hE.mono hBBm (Nat.le_refl D) (Nat.le_refl S))
    have hDmul : θ.bformLogCoeff * (Nat.log2 Bm + 1) ≤ (eM + 1) * cG * (Nat.log2 B + 1) := by
      calc _ ≤ cG * ((eM + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul hθc hlog_Bm
        _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm cG]
    have hS' := bSize_bformTranslate_le θ Bm D S hBm2 hS _ E (hρmj m j hm hj)
      (hE.mono hBBm (Nat.le_refl D) (Nat.le_refl S))
    rw [show Bm ^ θ.bformSizeExp = B ^ (eM * θ.bformSizeExp) by dsimp only [Bm]; rw [← Nat.pow_mul]] at hS'
    exact ⟨by dsimp only [Dg]; omega,
      Nat.le_trans hS' (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eM hθk)))⟩
  have hnode : ∀ (rem m : Nat), m < 2 * a →
      ∀ g ∈ bformBFVNode spec ρ E a W rem m,
        g.bDepth ≤ Dg + bfvGateSchema.bDepthPad * rem ∧
        g.bSize ≤ (2 ^ cBFVGatePow) ^ rem * Sg := by
    intro rem
    induction rem with
    | zero =>
        intro m hm g hg
        dsimp only [bformBFVNode] at hg
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte] at hg
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          have h := hform_ok spec.leaf (by dsimp only [cG]; omega) (by dsimp only [dG]; omega)
            (by dsimp only [kG]; omega) m j hm (List.mem_range.mp hj)
          simpa using h
        · simp only [ham, ↓reduceIte] at hg
          have := List.eq_of_mem_replicate hg; subst this
          exact ⟨by simp [BForm.bDepth], by simp [BForm.bSize, hSg_pos]⟩
    | succ rem ih =>
        intro m hm g hg
        dsimp only [bformBFVNode] at hg
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte] at hg
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          have h := hform_ok spec.leaf (by dsimp only [cG]; omega) (by dsimp only [dG]; omega)
            (by dsimp only [kG]; omega) m j hm (List.mem_range.mp hj)
          exact ⟨by omega, Nat.le_trans h.2 (Nat.le_mul_of_pos_left Sg (Nat.pow_pos (Nat.pow_pos (by decide))))⟩
        · by_cases hm0 : 0 < m
          · simp only [ham, ↓reduceIte, hm0] at hg
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
            have hjlt : j < W := List.mem_range.mp hj
            have h2m : 2 * m < 2 * a := by omega
            have h2m1 : 2 * m + 1 < 2 * a := by omega
            have hchild : ∀ c ∈ bformBFVNode spec ρ E a W rem (2 * m) ++
                bformBFVNode spec ρ E a W rem (2 * m + 1),
                c.bDepth ≤ Dg + bfvGateSchema.bDepthPad * rem ∧
                c.bSize ≤ (2 ^ cBFVGatePow) ^ rem * Sg := by
              intro c hc
              rcases List.mem_append.mp hc with hL | hR
              · exact ih (2 * m) h2m c hL
              · exact ih (2 * m + 1) h2m1 c hR
            let Dsub := Dg + bfvGateSchema.bDepthPad * rem
            let Ssub := (2 ^ cBFVGatePow) ^ rem * Sg
            have hSsub_pos : 1 ≤ Ssub := Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) hSg_pos
            have hSg_le : Sg ≤ Ssub := Nat.le_mul_of_pos_left Sg (Nat.pow_pos (Nat.pow_pos (by decide)))
            have hg0 := hform_ok spec.g0 (by dsimp only [cG]; omega) (by dsimp only [dG]; omega)
              (by dsimp only [kG]; omega) m j hm hjlt
            have hg1 := hform_ok spec.g1 (by dsimp only [cG]; omega) (by dsimp only [dG]; omega)
              (by dsimp only [kG]; omega) m j hm hjlt
            have hg2 := hform_ok spec.g2 (by dsimp only [cG]; omega) (by dsimp only [dG]; omega)
              (by dsimp only [kG]; omega) m j hm hjlt
            have htap : ∀ r : Fin 7,
                let ch := bformBFVNode spec ρ E a W rem (2 * m) ++ bformBFVNode spec ρ E a W rem (2 * m + 1)
                let t := match (List.range (2 * W)).find? (fun d =>
                  satArithOnly (updateEnv (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) spec.dVar d)
                    (fun U => (E U).length) (spec.sel r)) with
                  | none => BForm.bot | some d => ch.getD d .bot
                t.bDepth ≤ Dsub ∧ t.bSize ≤ Ssub := by
              intro r; dsimp only
              cases hfind : (List.range (2 * W)).find? _ with
              | none => exact ⟨Nat.zero_le _, hSsub_pos⟩
              | some d0 =>
                  by_cases hd0 : d0 < (bformBFVNode spec ρ E a W rem (2 * m) ++
                      bformBFVNode spec ρ E a W rem (2 * m + 1)).length
                  · dsimp only
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd0, Option.getD_some]
                    exact hchild _ (List.getElem_mem hd0)
                  · dsimp only
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
                    exact ⟨Nat.zero_le _, hSsub_pos⟩
            let ch := bformBFVNode spec ρ E a W rem (2 * m) ++ bformBFVNode spec ρ E a W rem (2 * m + 1)
            let tapVal (r : Fin 7) : BForm :=
              match (List.range (2 * W)).find? (fun d =>
                satArithOnly (updateEnv (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) spec.dVar d)
                  (fun U => (E U).length) (spec.sel r)) with
              | none => BForm.bot | some d => ch.getD d .bot
            let env10 := bformEnvOf
              [ bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E spec.g0
              , bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E spec.g1
              , bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E spec.g2
              , tapVal 0, tapVal 1, tapVal 2, tapVal 3, tapVal 4, tapVal 5, tapVal 6 ]
            have henvD : ∀ i, (env10 i).bDepth ≤ Dsub := by
              intro i
              match i with
              | 0 => exact Nat.le_trans hg0.1 (by dsimp only [Dsub]; omega)
              | 1 => exact Nat.le_trans hg1.1 (by dsimp only [Dsub]; omega)
              | 2 => exact Nat.le_trans hg2.1 (by dsimp only [Dsub]; omega)
              | 3 => exact (htap 0).1
              | 4 => exact (htap 1).1
              | 5 => exact (htap 2).1
              | 6 => exact (htap 3).1
              | 7 => exact (htap 4).1
              | 8 => exact (htap 5).1
              | 9 => exact (htap 6).1
              | _ + 10 => exact Nat.zero_le _
            have henvS : ∀ i, (env10 i).bSize ≤ Ssub := by
              intro i
              match i with
              | 0 => exact Nat.le_trans hg0.2 hSg_le
              | 1 => exact Nat.le_trans hg1.2 hSg_le
              | 2 => exact Nat.le_trans hg2.2 hSg_le
              | 3 => exact (htap 0).2
              | 4 => exact (htap 1).2
              | 5 => exact (htap 2).2
              | 6 => exact (htap 3).2
              | 7 => exact (htap 4).2
              | 8 => exact (htap 5).2
              | 9 => exact (htap 6).2
              | _ + 10 => exact hSsub_pos
            have hDgate := bDepth_bformOfPropSchema_le env10 Dsub henvD bfvGateSchema
            have hSgate := bSize_bformOfPropSchema_le env10 Ssub hSsub_pos henvS bfvGateSchema
            refine ⟨?_, ?_⟩
            · dsimp only [bformBfvGate, env10, tapVal, ch, Dsub] at hDgate ⊢
              rw [Nat.mul_add, Nat.mul_one]; omega
            · dsimp only [bformBfvGate, env10, tapVal, ch, Ssub] at hSgate ⊢
              calc _ ≤ bfvGateSchema.bSizeMul * ((2 ^ cBFVGatePow) ^ rem * Sg) := hSgate
                _ ≤ 2 ^ cBFVGatePow * ((2 ^ cBFVGatePow) ^ rem * Sg) :=
                    Nat.mul_le_mul_right _ bfvGateSchema_bSizeMul_le_pow
                _ = (2 ^ cBFVGatePow) ^ (rem + 1) * Sg := by
                    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 ^ cBFVGatePow)]
          · simp only [ham, ↓reduceIte, hm0] at hg
            have := List.eq_of_mem_replicate hg; subst this
            exact ⟨by simp [BForm.bDepth],
              by simp [BForm.bSize]; exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) hSg_pos⟩
  dsimp only [bformCompileBFV] at hf
  obtain ⟨row, hrow, hfrow⟩ := List.mem_flatten.mp hf
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hrow
  have hmlt : m < 2 * a := List.mem_range.mp hm
  have hres := hnode H m hmlt f hfrow
  have hlog_a : Nat.log2 a ≤ eA * (Nat.log2 B + 1) :=
    Nat.le_trans (nat_log2_mono ha_le) (nat_log2_pow_le B eA)
  refine ⟨?_, ?_⟩
  · have h1 : bfvGateSchema.bDepthPad * (Nat.log2 a + 1) ≤
        bfvGateSchema.bDepthPad * eA * (Nat.log2 B + 1) + bfvGateSchema.bDepthPad := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hlog_a) _
    have h2 : cB * (Nat.log2 B + 1) =
        (eM + 1) * cG * (Nat.log2 B + 1) + bfvGateSchema.bDepthPad * eA * (Nat.log2 B + 1) :=
      Nat.add_mul _ _ _
    dsimp only [H, Dg, dB] at hres ⊢; omega
  · have hpow_H : (2 ^ cBFVGatePow) ^ H ≤ B ^ (cBFVGatePow * (eA + 1)) := by
      by_cases ha0 : a = 0
      · have hH : H = 1 := by dsimp only [H]; rw [ha0]; decide
        rw [hH, Nat.pow_one]
        exact Nat.le_trans (Nat.pow_le_pow_left hB _)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      · have h1 := pow_log2_base_le cBFVGatePow (show 1 ≤ a by omega)
        have h2 : 2 ^ cBFVGatePow ≤ B ^ cBFVGatePow := Nat.pow_le_pow_left hB _
        have h3 : a ^ cBFVGatePow ≤ B ^ (cBFVGatePow * eA) := by
          rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left ha_le _
        calc (2 ^ cBFVGatePow) ^ H ≤ 2 ^ cBFVGatePow * a ^ cBFVGatePow := h1
          _ ≤ B ^ cBFVGatePow * B ^ (cBFVGatePow * eA) := Nat.mul_le_mul h2 h3
          _ = B ^ (cBFVGatePow * (eA + 1)) := by
              rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    calc f.bSize ≤ (2 ^ cBFVGatePow) ^ H * Sg := hres.2
      _ ≤ B ^ (cBFVGatePow * (eA + 1)) * (B ^ (eM * kG) * S) := Nat.mul_le_mul_right Sg hpow_H
      _ = B ^ (eM * kG + cBFVGatePow * (eA + 1)) * S := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]
      _ ≤ B ^ eS * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eS]; omega))

/-- Depth and size bounds on a two-formula environment list `[A, B]`. -/
private theorem env_list2_bd_bfv (A B : BForm) :
    (∀ φ ∈ ([A, B] : List BForm), φ.bDepth ≤ max A.bDepth B.bDepth) ∧
    (∀ φ ∈ ([A, B] : List BForm), φ.bSize ≤ A.bSize + B.bSize) := by
  constructor
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> omega
  · intro φ hφ; simp at hφ; rcases hφ with rfl | rfl <;> omega

/-- Constant-size schematic helper: lift `A ↔ B` to the `SigmaB0Form.iff` expansion
`(¬A ∨ B) ∧ (¬B ∨ A)`. -/
private theorem dag_s0_iff_of_bform_iff {d s₁ : Nat} {A B : BForm}
    (h₁ : DAGDerives d s₁ (A.iff B)) (hd : max A.bDepth B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * (A.bSize + B.bSize) + 20)
      (.and (.or (.neg A) B) (.or (.neg B) A)) := by
  let s : BSchema := .imp (.iff (.atom 0) (.atom 1))
    (.and (.or (.neg (.atom 0)) (.atom 1)) (.or (.neg (.atom 1)) (.atom 0)))
  have ⟨hbD, hbS⟩ := env_list2_bd_bfv A B
  have hS : 1 ≤ A.bSize + B.bSize := by have := A.bSize_pos; omega
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (A.iff B) (.and (.or (.neg A) B) (.or (.neg B) A))) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Constant-size schematic helper: `B` implies `¬⊤ ∨ B`. -/
private theorem dag_s0_imp_true {d s₁ : Nat} {B : BForm} (h₁ : DAGDerives d s₁ B)
    (hd : B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * B.bSize + 20) (.or (.neg .top) B) := by
  let s : BSchema := .imp (.atom 0) (.or (.neg .top) (.atom 0))
  have hS : 1 ≤ B.bSize := B.bSize_pos
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [B] B.bDepth B.bSize d hS
    (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _)
    (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _) hd
  change DAGDerives d _ (.imp B (.or (.neg .top) B)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Constant-size schematic helper: `¬⊥ ∨ B` is a tautology. -/
private theorem dag_s0_imp_false {d : Nat} (B : BForm) (hd : B.bDepth + 60 ≤ d) :
    DAGDerives d (cDAGRule * B.bSize) (.or (.neg .bot) B) := by
  let s : BSchema := .or (.neg .bot) (.atom 0)
  have hS : 1 ≤ B.bSize := B.bSize_pos
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [B] B.bDepth B.bSize d hS
    (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _)
    (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _) hd
  exact ht

/-- Constant-size schematic helper: `B` implies `¬(⊤ ∧ ⊤) ∨ B`. -/
private theorem dag_s0_imp_and_tt {d s₁ : Nat} {B : BForm} (h₁ : DAGDerives d s₁ B)
    (hd : B.bDepth + 60 ≤ d) :
    DAGDerives d (s₁ + (cDAGRule + 20) * B.bSize + 20) (.or (.neg (.and .top .top)) B) := by
  let s : BSchema := .imp (.atom 0) (.or (.neg (.and .top .top)) (.atom 0))
  have hS : 1 ≤ B.bSize := B.bSize_pos
  have ht := dag_rule4 s rfl (by decide) (by decide) (by decide) [B] B.bDepth B.bSize d hS
    (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _)
    (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _) hd
  change DAGDerives d _ (.imp B (.or (.neg (.and .top .top)) B)) at ht
  refine (ht.mp h₁).mono (Nat.le_refl d) ?_
  simp only [BForm.bSize, Nat.add_mul]; omega

/-- Constant-size schematic helper: `¬(b₁ ∧ b₂) ∨ B` when either `b₁ = false` or `b₂ = false`. -/
private theorem dag_s0_imp_and_false {d : Nat} (b₁ b₂ : Bool) (hfalse : (b₁ && b₂) = false)
    (B : BForm) (hd : B.bDepth + 60 ≤ d) :
    DAGDerives d (cDAGRule * B.bSize)
      (.or (.neg (.and (if b₁ then .top else .bot) (if b₂ then .top else .bot))) B) := by
  have hS : 1 ≤ B.bSize := B.bSize_pos
  cases b₁ <;> cases b₂
  · let s : BSchema := .or (.neg (.and .bot .bot)) (.atom 0)
    exact dag_rule4 s rfl (by decide) (by decide) (by decide) [B] B.bDepth B.bSize d hS
      (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _)
      (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _) hd
  · let s : BSchema := .or (.neg (.and .bot .top)) (.atom 0)
    exact dag_rule4 s rfl (by decide) (by decide) (by decide) [B] B.bDepth B.bSize d hS
      (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _)
      (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _) hd
  · let s : BSchema := .or (.neg (.and .top .bot)) (.atom 0)
    exact dag_rule4 s rfl (by decide) (by decide) (by decide) [B] B.bDepth B.bSize d hS
      (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _)
      (fun φ hφ => by simp at hφ; subst hφ; exact Nat.le_refl _) hd
  · simp at hfalse

private theorem isArithOnly_freshen (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), isArithOnly φ = true → isArithOnly (φ.freshen ren next).1 = true
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .const _, _, _ => rfl
  | .mem _ _, _, h => by simp [isArithOnly] at h
  | .neg φ, next, h => isArithOnly_freshen ren φ next h
  | .and φ ψ, next, h => by
      dsimp only [SigmaB0Form.freshen, isArithOnly] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨isArithOnly_freshen ren φ next h.1, isArithOnly_freshen ren ψ _ h.2⟩
  | .or φ ψ, next, h => by
      dsimp only [SigmaB0Form.freshen, isArithOnly] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨isArithOnly_freshen ren φ next h.1, isArithOnly_freshen ren ψ _ h.2⟩
  | .bAll x _ φ, next, h => by
      dsimp only [SigmaB0Form.freshen, isArithOnly] at h ⊢
      exact isArithOnly_freshen (updateEnv ren x next) φ (next + 1) h
  | .bEx x _ φ, next, h => by
      dsimp only [SigmaB0Form.freshen, isArithOnly] at h ⊢
      exact isArithOnly_freshen (updateEnv ren x next) φ (next + 1) h

private theorem isArithOnly_substNumRaw (x : Nat) (t : NumTerm) :
    ∀ φ : SigmaB0Form, isArithOnly φ = true → isArithOnly (φ.substNumRaw x t) = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => rfl
  | .mem _ _, h => by simp [isArithOnly] at h
  | .neg φ, h => isArithOnly_substNumRaw x t φ h
  | .and φ ψ, h => by
      dsimp only [SigmaB0Form.substNumRaw, isArithOnly] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨isArithOnly_substNumRaw x t φ h.1, isArithOnly_substNumRaw x t ψ h.2⟩
  | .or φ ψ, h => by
      dsimp only [SigmaB0Form.substNumRaw, isArithOnly] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨isArithOnly_substNumRaw x t φ h.1, isArithOnly_substNumRaw x t ψ h.2⟩
  | .bAll y _ φ, h => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hyx : y = x <;> simp only [hyx, ↓reduceIte, isArithOnly] at h ⊢
      · exact h
      · exact isArithOnly_substNumRaw x t φ h
  | .bEx y _ φ, h => by
      dsimp only [SigmaB0Form.substNumRaw]
      by_cases hyx : y = x <;> simp only [hyx, ↓reduceIte, isArithOnly] at h ⊢
      · exact h
      · exact isArithOnly_substNumRaw x t φ h

private theorem isArithOnly_substNum (x : Nat) (t : NumTerm)
    (φ : SigmaB0Form) (h : isArithOnly φ = true) : isArithOnly (φ.substNum x t) = true :=
  isArithOnly_substNumRaw x t _ (isArithOnly_freshen id φ _ h)

private theorem satArithOnly_substNum (x : Nat) (s : NumTerm) (L : Nat → Nat)
    (φ : SigmaB0Form) (ρ : Nat → Nat) (h : isArithOnly φ = true) :
    satArithOnly ρ L (φ.substNum x s) = satArithOnly (updateEnv ρ x (s.evalLen ρ L)) L φ := by
  have hsub := bformTranslate_substNum x s (fun U => List.replicate (L U) .bot) φ ρ
  have h1 : ∀ θ ρ', isArithOnly θ = true →
      (bformTranslate ρ' (fun U => List.replicate (L U) .bot) θ).bEval (fun _ => false) =
        satArithOnly ρ' L θ := by
    intro θ ρ' hθ
    rw [bEval_bformTranslate_eq_satSigmaB0, satSigmaB0_eq_satArithOnly _ _ _ hθ]
    congr 1; funext U; simp
  have h2 := congrArg (fun f => f.bEval (fun _ => false)) hsub
  rw [h1 _ _ (isArithOnly_substNum x s φ h), h1 _ _ h] at h2
  simpa only [List.length_replicate] using h2

private theorem find?_range_iff {n : Nat} {p : Nat → Bool} {d₀ : Nat} :
    (List.range n).find? p = some d₀ ↔
      d₀ < n ∧ p d₀ = true ∧ ∀ k < d₀, p k = false := by
  induction n generalizing d₀ with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.find?_append]
      cases hprev : (List.range n).find? p with
      | some d1 =>
          dsimp only [Option.or]
          have ⟨h1, h2, h3⟩ := ih.mp hprev
          constructor
          · intro heq; injection heq with hEq; subst hEq; exact ⟨by omega, h2, h3⟩
          · intro ⟨_, hd0, hlt⟩
            by_cases hcmp : d1 = d₀
            · rw [hcmp]
            · by_cases hlt1 : d1 < d₀
              · have := hlt d1 hlt1; rw [h2] at this; cases this
              · have := h3 d₀ (by omega); rw [hd0] at this; cases this
      | none =>
          dsimp only [Option.or]
          simp only [List.find?_cons, List.find?_nil]
          have hnone : ∀ k < n, p k = false := by
            intro k hk
            cases hpk : p k with
            | false => rfl
            | true =>
                have := List.find?_eq_none.mp hprev k (List.mem_range.mpr hk)
                simp [hpk] at this
          cases hpn : p n with
          | true =>
              constructor
              · intro heq; injection heq with hEq; subst hEq; exact ⟨Nat.lt_succ_self n, hpn, hnone⟩
              · intro ⟨_, hd0p, _⟩
                by_cases heq : d₀ = n
                · rw [heq]
                · have := hnone d₀ (by omega); rw [hd0p] at this; cases this
          | false =>
              simp only [reduceCtorEq, false_iff, not_and]
              intro hd0lt hd0p _
              by_cases heq : d₀ = n
              · subst heq; rw [hpn] at hd0p; cases hd0p
              · have := hnone d₀ (by omega); rw [hd0p] at this; cases this

private theorem satArithOnly_congr_env (θ : SigmaB0Form) (ha : isArithOnly θ = true)
    (ρ₁ ρ₂ L : Nat → Nat) (h : ∀ z ≤ θ.maxVar, ρ₁ z = ρ₂ z) :
    satArithOnly ρ₁ L θ = satArithOnly ρ₂ L θ := by
  have h1 : ∀ ρ', (bformTranslate ρ' (fun U => List.replicate (L U) .bot) θ).bEval (fun _ => false) =
      satArithOnly ρ' L θ := fun ρ' => by
    rw [bEval_bformTranslate_eq_satSigmaB0, satSigmaB0_eq_satArithOnly _ _ _ ha]
    congr 1; funext U; simp
  rw [← h1 ρ₁, ← h1 ρ₂, bformTranslate_congr_env _ θ ρ₁ ρ₂ h]

private theorem satArithOnly_updateStr_unused (Y n : Nat) (θ : SigmaB0Form)
    (ha : isArithOnly θ = true) (hfresh : θ.hasStrVar Y = false) (ρ L : Nat → Nat) :
    satArithOnly ρ (updateEnv L Y n) θ = satArithOnly ρ L θ := by
  have h1 : ∀ L', (bformTranslate ρ (fun U => List.replicate (L' U) .bot) θ).bEval (fun _ => false) =
      satArithOnly ρ L' θ := fun L' => by
    rw [bEval_bformTranslate_eq_satSigmaB0, satSigmaB0_eq_satArithOnly _ _ _ ha]
    congr 1; funext U; simp
  have hE : (fun U => List.replicate (updateEnv L Y n U) BForm.bot) =
      updateEnv (fun U => List.replicate (L U) BForm.bot) Y (List.replicate n BForm.bot) := by
    funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
  rw [← h1 (updateEnv L Y n), ← h1 L, hE, bformTranslate_updateStr_unused Y _ _ θ ρ hfresh]

private theorem dag_bBigAnd_top_intro {d s₀ : Nat} (l : List BForm)
    (hpt : ∀ i < l.length, DAGDerives d s₀ (l.getD i .top))
    (hd : bMaxDepth l + Nat.log2 l.length + 45 ≤ d) :
    DAGDerives d (l.length * (s₀ + 20) + (2 * l.length + 1) * 3000 +
        1010 * l.length * bSumSize l + 20) (bBigAnd l) := by
  have himp : ∀ i < l.length, DAGDerives d (s₀ + 4 * bSumSize l + 20) (.imp .top (l.getD i .top)) := fun i hi => by
    have hmem : l.getD i .top ∈ l := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hD := bDepth_le_bMaxDepth_of_mem hmem
    have hS := bSize_le_bSumSize_of_mem hmem
    refine (dag_weaken .top (hpt i hi) ?_).mono (Nat.le_refl d) ?_
    · simp only [BForm.bDepth]; omega
    · simp only [BForm.bSize]; omega
  have hAll := dag_bBigAnd_intro (d := d) .top l himp (by simp only [BForm.bDepth]; omega)
  have htop : DAGDerives d 1 .top :=
    DAGDerives.ax FregeAxiom.axTop (Nat.zero_le d) (Nat.le_refl 1)
  have hbig := bSize_bBigAnd_le l
  refine (hAll.mp htop).mono (Nat.le_refl d) ?_
  have hlen1 : l.length * (s₀ + 4 * bSumSize l + 20) =
      l.length * (s₀ + 20) + 4 * l.length * bSumSize l := by
    calc l.length * (s₀ + 4 * bSumSize l + 20)
        = l.length * ((s₀ + 20) + 4 * bSumSize l) := by congr 1; omega
      _ = l.length * (s₀ + 20) + l.length * (4 * bSumSize l) := Nat.mul_add _ _ _
      _ = l.length * (s₀ + 20) + 4 * l.length * bSumSize l := by congr 1; ac_rfl
  have hlen2 : 2 * bSumSize l ≤ 6 * l.length * bSumSize l := by
    cases l with
    | nil => simp [bSumSize]
    | cons x xs =>
        have hpos : 1 ≤ (x :: xs).length := Nat.succ_pos _
        calc 2 * bSumSize (x :: xs) ≤ 2 * ((x :: xs).length * bSumSize (x :: xs)) :=
              Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hpos)
          _ ≤ 6 * (x :: xs).length * bSumSize (x :: xs) := by
              rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have hcomb : 4 * l.length * bSumSize l + 1000 * l.length * bSumSize l + 2 * bSumSize l ≤
      1010 * l.length * bSumSize l := by
    have : 4 * l.length * bSumSize l + 1000 * l.length * bSumSize l + 6 * l.length * bSumSize l =
        1010 * l.length * bSumSize l := by
      simp only [← Nat.add_mul]
    omega
  simp only [BForm.bSize] at *; omega

private theorem bfv_list_intro_sz {B S eP eF eM k sSum : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (hk : k ≤ B ^ eM) (hsSum : sSum ≤ B ^ eM * (B ^ eF * S)) (he : eF ≤ eP) :
    k * (B ^ eP * S + 20) + (2 * k + 1) * 3000 + 1010 * k * sSum + 20 ≤
      B ^ (eP + 2 * eM + 14) * S := by
  have hpos : 1 ≤ B ^ eP * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hBm_pos : 1 ≤ B ^ eM := Nat.pow_pos (by omega)
  have h4 := pow4_ge_16 hB
  have h8 : 256 ≤ B ^ 8 := by have := Nat.mul_le_mul h4 h4; rw [← Nat.pow_add] at this; exact this
  have h10 : 1024 ≤ B ^ 10 := by
    have h2 : 4 ≤ B ^ 2 := by simpa using Nat.pow_le_pow_left hB 2
    have := Nat.mul_le_mul h8 h2; rw [← Nat.pow_add] at this; exact this
  have h14 : 16384 ≤ B ^ 14 := by have := Nat.mul_le_mul h10 h4; rw [← Nat.pow_add] at this; exact this
  have hP2 : B ^ eM * B ^ eM * (B ^ eP * S) = B ^ (eP + 2 * eM) * S := by
    rw [← Nat.pow_add, Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm eP]
  have h1 : k * (B ^ eP * S + 20) ≤ 21 * (B ^ (eP + 2 * eM) * S) := by
    calc _ ≤ B ^ eM * (21 * (B ^ eP * S)) := Nat.mul_le_mul hk (by omega)
      _ = 21 * (B ^ eM * (B ^ eP * S)) := by ac_rfl
      _ ≤ 21 * (B ^ eM * B ^ eM * (B ^ eP * S)) :=
          Nat.mul_le_mul_left 21 (Nat.mul_le_mul_right _ (Nat.le_mul_self _))
      _ = 21 * (B ^ (eP + 2 * eM) * S) := by rw [hP2]
  have h2 : (2 * k + 1) * 3000 ≤ 9000 * (B ^ (eP + 2 * eM) * S) := by
    have ha : 2 * k + 1 ≤ 3 * B ^ eM := by omega
    have hb : B ^ eM ≤ B ^ (eP + 2 * eM) * S :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hS)
    calc _ ≤ 3 * B ^ eM * 3000 := Nat.mul_le_mul_right 3000 ha
      _ = (3 * 3000) * B ^ eM := by ac_rfl
      _ = 9000 * B ^ eM := rfl
      _ ≤ 9000 * (B ^ (eP + 2 * eM) * S) := Nat.mul_le_mul_left 9000 hb
  have h3 : 1010 * k * sSum ≤ 1010 * (B ^ (eP + 2 * eM) * S) := by
    have hsF : B ^ eF * S ≤ B ^ eP * S := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) he)
    have hs1 : sSum ≤ B ^ eM * (B ^ eP * S) := Nat.le_trans hsSum (Nat.mul_le_mul_left _ hsF)
    calc _ ≤ 1010 * B ^ eM * (B ^ eM * (B ^ eP * S)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 1010 hk) hs1
      _ = 1010 * (B ^ eM * B ^ eM * (B ^ eP * S)) := by ac_rfl
      _ = 1010 * (B ^ (eP + 2 * eM) * S) := by rw [hP2]
  have h4' : 20 ≤ 20 * (B ^ (eP + 2 * eM) * S) :=
    Nat.le_mul_of_pos_right 20 (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
  have htot : 16384 * (B ^ (eP + 2 * eM) * S) ≤ B ^ (eP + 2 * eM + 14) * S := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) h14)
  omega

private theorem bfv_balOr_unique_sz {B S eTerm eAll eM n sSum sT : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (hn : n ≤ B ^ eM) (hsSum : sSum ≤ 5 * (B ^ eM * (B ^ eAll * S)))
    (hsT : sT ≤ B ^ eAll * S) (he : eAll ≤ eTerm) :
    (n + 1) * (B ^ eTerm * S + 400 * (sSum + sT) + 400) +
        (2 * n + 1) * (100 * sT + 100) + 100 * n * sSum +
        600 * (Nat.log2 n + 2) * (sSum + 1) + 160 * (2 * sSum + 1 + sT) + 260 ≤
      B ^ (eTerm + 2 * eM + 16) * S := by
  have hpos : 1 ≤ B ^ eTerm * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hBm_pos : 1 ≤ B ^ eM := Nat.pow_pos (by omega)
  have h4 := pow4_ge_16 hB
  have h8 : 256 ≤ B ^ 8 := by have := Nat.mul_le_mul h4 h4; rw [← Nat.pow_add] at this; exact this
  have h16 : 65536 ≤ B ^ 16 := by have := Nat.mul_le_mul h8 h8; rw [← Nat.pow_add] at this; exact this
  let P := B ^ (eTerm + 2 * eM) * S
  have hPpos : 1 ≤ P := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hP2 : B ^ eM * B ^ eM * (B ^ eTerm * S) = P := by
    dsimp only [P]; rw [← Nat.pow_add, Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm eTerm]
  have hBm_P : B ^ eM * (B ^ eTerm * S) ≤ P :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_self (B ^ eM))) (le_of_eq hP2)
  have hsT' : sT ≤ B ^ eTerm * S :=
    Nat.le_trans hsT (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) he))
  have hsSum' : sSum ≤ 5 * (B ^ eM * (B ^ eTerm * S)) :=
    Nat.le_trans hsSum (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) he))))
  have hn1 : n + 1 ≤ 2 * B ^ eM := by omega
  have h2n1 : 2 * n + 1 ≤ 3 * B ^ eM := by omega
  have h1 : (n + 1) * (B ^ eTerm * S + 400 * (sSum + sT) + 400) ≤ 5602 * P := by
    have hinner : B ^ eTerm * S + 400 * (sSum + sT) + 400 ≤
        801 * (B ^ eTerm * S) + 2000 * (B ^ eM * (B ^ eTerm * S)) := by omega
    calc _ ≤ (2 * B ^ eM) * (801 * (B ^ eTerm * S) + 2000 * (B ^ eM * (B ^ eTerm * S))) :=
          Nat.mul_le_mul hn1 hinner
      _ = (2 * 801) * (B ^ eM * (B ^ eTerm * S)) +
          (2 * 2000) * (B ^ eM * B ^ eM * (B ^ eTerm * S)) := by
          rw [Nat.mul_add (2 * B ^ eM),
            show 2 * B ^ eM * (801 * (B ^ eTerm * S)) = (2 * 801) * (B ^ eM * (B ^ eTerm * S)) by ac_rfl,
            show 2 * B ^ eM * (2000 * (B ^ eM * (B ^ eTerm * S))) =
              (2 * 2000) * (B ^ eM * B ^ eM * (B ^ eTerm * S)) by ac_rfl]
      _ = 1602 * (B ^ eM * (B ^ eTerm * S)) + 4000 * P := by rw [hP2]
      _ ≤ 1602 * P + 4000 * P := Nat.add_le_add_right (Nat.mul_le_mul_left _ hBm_P) _
      _ = 5602 * P := by rw [← Nat.add_mul]
  have h2 : (2 * n + 1) * (100 * sT + 100) ≤ 600 * P := by
    calc _ ≤ (3 * B ^ eM) * (200 * (B ^ eTerm * S)) := Nat.mul_le_mul h2n1 (by omega)
      _ = (3 * 200) * (B ^ eM * (B ^ eTerm * S)) := by ac_rfl
      _ = 600 * (B ^ eM * (B ^ eTerm * S)) := rfl
      _ ≤ 600 * P := Nat.mul_le_mul_left 600 hBm_P
  have h3 : 100 * n * sSum ≤ 500 * P := by
    calc _ ≤ 100 * B ^ eM * (5 * (B ^ eM * (B ^ eTerm * S))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 100 hn) hsSum'
      _ = (100 * 5) * (B ^ eM * B ^ eM * (B ^ eTerm * S)) := by ac_rfl
      _ = 500 * (B ^ eM * B ^ eM * (B ^ eTerm * S)) := rfl
      _ = 500 * P := by rw [hP2]
  have h4' : 600 * (Nat.log2 n + 2) * (sSum + 1) ≤ 8400 * P := by
    have hlg : Nat.log2 n + 2 ≤ 2 * B ^ eM := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp; omega
      · have h1 := Nat.lt_two_pow_self (n := Nat.log2 n)
        have h2 := Nat.log2_self_le (Nat.ne_of_gt hn0)
        omega
    have hs1 : sSum + 1 ≤ 7 * (B ^ eM * (B ^ eTerm * S)) := by
      have : 1 ≤ B ^ eM * (B ^ eTerm * S) := Nat.mul_pos hBm_pos hpos; omega
    calc _ ≤ 600 * (2 * B ^ eM) * (7 * (B ^ eM * (B ^ eTerm * S))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlg) hs1
      _ = (600 * 2 * 7) * (B ^ eM * B ^ eM * (B ^ eTerm * S)) := by ac_rfl
      _ = 8400 * P := by rw [hP2]
  have h5 : 160 * (2 * sSum + 1 + sT) + 260 ≤ 2180 * P := by
    have hbp : B ^ eTerm * S ≤ P :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
    have hinner : 2 * sSum + 1 + sT ≤ 10 * P + 2 * P := by
      have h1' : 2 * sSum ≤ 10 * P :=
        Nat.le_trans (Nat.mul_le_mul_left 2 hsSum') (by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 hBm_P)
      have h3' : sT ≤ P := Nat.le_trans hsT' hbp
      omega
    have h160 := Nat.mul_le_mul_left 160 hinner
    have h260 := Nat.le_mul_of_pos_right 260 hPpos
    calc 160 * (2 * sSum + 1 + sT) + 260
        ≤ 160 * (10 * P + 2 * P) + 260 * P := Nat.add_le_add h160 h260
      _ = (160 * (10 + 2) + 260) * P := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      _ ≤ 2180 * P := Nat.mul_le_mul_right P (by decide)
  have htot : 65536 * P ≤ B ^ (eTerm + 2 * eM + 16) * S := by
    dsimp only [P]; rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) h16)
  have hsum12 := Nat.add_le_add h1 h2
  have hsum123 := Nat.add_le_add hsum12 h3
  have hsum1234 := Nat.add_le_add hsum123 h4'
  have hsum : (n + 1) * (B ^ eTerm * S + 400 * (sSum + sT) + 400) +
      (2 * n + 1) * (100 * sT + 100) + 100 * n * sSum +
      600 * (Nat.log2 n + 2) * (sSum + 1) + 160 * (2 * sSum + 1 + sT) + 260 ≤
      17282 * P := by
    have h12345 := Nat.add_le_add hsum1234 h5
    rw [← Nat.add_assoc _ (160 * (2 * sSum + 1 + sT)) 260] at h12345
    calc _ ≤ 5602 * P + 600 * P + 500 * P + 8400 * P + 2180 * P := h12345
      _ = 17282 * P := by simp only [← Nat.add_mul]
  have h17k : 17282 ≤ 65536 := Nat.le.intro (rfl : 17282 + 48254 = 65536)
  exact Nat.le_trans hsum (Nat.le_trans (Nat.mul_le_mul_right P h17k) htot)

private theorem bfv_cDAGRule_11_40_le {B : Nat} (hB : 2 ≤ B) :
    (cDAGRule + 20) * 11 + 40 ≤ B ^ cDAGRulePow := by
  have h1 : (cDAGRule + 20) * 11 + 40 ≤ 60000 * (cDAGRule + 2000) := by
    generalize cDAGRule = R; omega
  exact Nat.le_trans h1 (cDAGRule_le_pow hB)

private theorem bfv_cDAGRule_8_add_20_le {B : Nat} (hB : 2 ≤ B) :
    (cDAGRule + 20) * 8 ≤ B ^ cDAGRulePow := by
  have h1 : (cDAGRule + 20) * 8 ≤ 60000 * (cDAGRule + 2000) := by
    generalize cDAGRule = R; omega
  exact Nat.le_trans h1 (cDAGRule_le_pow hB)

private theorem bfv_cDAGRule_10_le {B : Nat} (hB : 2 ≤ B) :
    10 * cDAGRule ≤ B ^ cDAGRulePow := by
  have h1 : 10 * cDAGRule ≤ 60000 * (cDAGRule + 2000) := by
    generalize cDAGRule = R; omega
  exact Nat.le_trans h1 (cDAGRule_le_pow hB)

private theorem bfv_cDAGRule_130_le {B e : Nat} (hB : 2 ≤ B) :
    130 ≤ B ^ (cDAGRulePow + e) := by
  have h1 : 130 ≤ 60000 * (cDAGRule + 2000) := by
    have := cDAGRule_ge_2000; generalize cDAGRule = R at this ⊢; omega
  exact Nat.le_trans (Nat.le_trans h1 (cDAGRule_le_pow hB))
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))

private theorem bfv_arith_12_le (R : Nat) : 70 + 12 * (R + 20) + 100 ≤ 60000 * (R + 2000) := by omega
private theorem bfv_arith_4_le (R : Nat) : 1 + 4 * (R + 20) + 20 ≤ 60000 * (R + 2000) := by omega
private theorem bfv_arith_6_le (R : Nat) : 1 + 2 * (R + 20) + 4 * (R + 20) + 40 ≤ 60000 * (R + 2000) := by omega
private theorem bfv_arith_16_le (R : Nat) : 2 + 16 * (R + 20) + 60 ≤ 60000 * (R + 2000) := by omega
private theorem bfv_arith_20_le (R : Nat) : 20 * (R + 20) + 400 ≤ 60000 * (R + 2000) := by omega

private def bfvTapGuardF (spec : BFVSpec) (r : Fin 7) : SigmaB0Form :=
  let d' := max (max spec.mVar (max spec.jVar spec.dVar))
    (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1
  .bAll d' (.var spec.dVar) (.neg ((spec.sel r).substNum spec.dVar (.var d')))

private theorem bfv_foldl_max_le : ∀ (l : List Nat) (x init : Nat), x ∈ l → x ≤ l.foldl max init
  | [], _, _, h => by cases h
  | h :: t, x, init, hx => by
      have hinit : ∀ (l : List Nat) (u : Nat), u ≤ l.foldl max u := fun l => by
        induction l with
        | nil => intro _; exact Nat.le_refl _
        | cons u us ihu => intro v; exact Nat.le_trans (Nat.le_max_left v u) (ihu (max v u))
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.le_trans (Nat.le_max_right init x) (hinit t (max init x))
      · exact bfv_foldl_max_le t x (max init h) ht

@[irreducible] private def bfvTapMaxCoeff (spec : BFVSpec) (Y : Nat) : Nat :=
  ((List.finRange 7).map fun r =>
    max (bfvTapForm spec Y r).bformLogCoeff
      (max (spec.sel r).bformLogCoeff (bfvTapGuardF spec r).bformLogCoeff)).foldl max 0

@[irreducible] private def bfvTapMaxDepth (spec : BFVSpec) (Y : Nat) : Nat :=
  ((List.finRange 7).map fun r =>
    max (bfvTapForm spec Y r).bformDepthConst
      (max (spec.sel r).bformDepthConst (bfvTapGuardF spec r).bformDepthConst)).foldl max 0

@[irreducible] private def bfvTapMaxSizeExp (spec : BFVSpec) (Y : Nat) : Nat :=
  ((List.finRange 7).map fun r =>
    max (bfvTapForm spec Y r).bformSizeExp
      (max (spec.sel r).bformSizeExp (bfvTapGuardF spec r).bformSizeExp)).foldl max 0

private theorem bfvTapMaxCoeff_le (spec : BFVSpec) (Y : Nat) (r : Fin 7) :
    max (bfvTapForm spec Y r).bformLogCoeff
      (max (spec.sel r).bformLogCoeff (bfvTapGuardF spec r).bformLogCoeff) ≤
      bfvTapMaxCoeff spec Y := by
  unfold bfvTapMaxCoeff
  exact bfv_foldl_max_le _ _ 0 (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

private theorem bfvTapMaxDepth_le (spec : BFVSpec) (Y : Nat) (r : Fin 7) :
    max (bfvTapForm spec Y r).bformDepthConst
      (max (spec.sel r).bformDepthConst (bfvTapGuardF spec r).bformDepthConst) ≤
      bfvTapMaxDepth spec Y := by
  unfold bfvTapMaxDepth
  exact bfv_foldl_max_le _ _ 0 (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

private theorem bfvTapMaxSizeExp_le (spec : BFVSpec) (Y : Nat) (r : Fin 7) :
    max (bfvTapForm spec Y r).bformSizeExp
      (max (spec.sel r).bformSizeExp (bfvTapGuardF spec r).bformSizeExp) ≤
      bfvTapMaxSizeExp spec Y := by
  unfold bfvTapMaxSizeExp
  exact bfv_foldl_max_le _ _ 0 (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)

private theorem bfv_tap_iff (spec : BFVSpec) (Y : Nat)
    {B S d eM eAll eTerm eTap D_all W m : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S)
    {ρ' : Nat → Nat} {E E' : Nat → List BForm}
    (h2W_le : 2 * W ≤ B ^ eM)
    (heAll_le : eAll ≤ eTerm) (heTerm_def : eTerm = eAll + cDAGRulePow)
    (heTap_def : eTap = eTerm + 2 * eM + 16)
    (hD_out : D_all + eM * (Nat.log2 B + 1) + 45 ≤ d)
    (hD_s0 : D_all + 80 ≤ d)
    (hlog_2W : Nat.log2 (2 * W) ≤ eM * (Nat.log2 B + 1))
    (hm_ρ' : ρ' spec.mVar = m)
    (hW_ρ' : ∀ d0, spec.wTerm.evalLen (updateEnv ρ' spec.dVar d0) (fun U => (E' U).length) = W)
    (hchild : List BForm)
    (hchild_get : ∀ d0 < 2 * W, (E' Y).getD (2 * m * W + d0) .bot = hchild.getD d0 .bot)
    (hArith_d0 : ∀ (r : Fin 7) (d0 : Nat), d0 < 2 * W →
      let L0 := fun U => (E U).length
      let p := fun k => satArithOnly (updateEnv ρ' spec.dVar k) L0 (spec.sel r)
      DAGDerives d (B ^ eAll * S)
        ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (spec.sel r)).iff (if p d0 then .top else .bot)) ∧
      DAGDerives d (B ^ eAll * S)
        ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (bfvTapGuardF spec r)).iff
          (if (List.range d0).all (fun k => !p k) then .top else .bot)))
    (hItem_bd : ∀ (r : Fin 7) (d0 : Nat), d0 < 2 * W →
      let ρd := updateEnv ρ' spec.dVar d0
      (bformTranslate ρd E' (spec.sel r)).bDepth ≤ D_all ∧
      (bformTranslate ρd E' (spec.sel r)).bSize ≤ B ^ eAll * S ∧
      (bformTranslate ρd E' (bfvTapGuardF spec r)).bDepth ≤ D_all ∧
      (bformTranslate ρd E' (bfvTapGuardF spec r)).bSize ≤ B ^ eAll * S ∧
      ((E' Y).getD (2 * m * W + d0) .bot).bDepth ≤ D_all ∧
      ((E' Y).getD (2 * m * W + d0) .bot).bSize ≤ B ^ eAll * S) :
    ∀ r : Fin 7,
      let tapF := match (List.range (2 * W)).find? (fun d0 =>
          satArithOnly (updateEnv ρ' spec.dVar d0) (fun U => (E U).length) (spec.sel r)) with
        | none => BForm.bot | some d0 => hchild.getD d0 .bot
      DAGDerives d (B ^ eTap * S) (tapF.iff (bformTranslate ρ' E' (bfvTapForm spec Y r))) := by
  intro r
  let S_all := B ^ eAll * S
  have hSall_pos : 1 ≤ S_all := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  let p (d0 : Nat) : Bool :=
    satArithOnly (updateEnv ρ' spec.dVar d0) (fun U => (E U).length) (spec.sel r)
  have htwoW : (NumTerm.add spec.wTerm spec.wTerm).evalLen ρ' (fun U => (E' U).length) = 2 * W := by
    have hW0 : spec.wTerm.evalLen ρ' (fun U => (E' U).length) = W := by
      have h := hW_ρ' (ρ' spec.dVar)
      have hupd : updateEnv ρ' spec.dVar (ρ' spec.dVar) = ρ' := by
        funext x; by_cases hx : x = spec.dVar <;> simp [updateEnv, hx]
      rwa [hupd] at h
    simp only [NumTerm.evalLen, hW0]; omega
  let ts := (List.range (2 * W)).map fun d0 =>
    let ρd := updateEnv ρ' spec.dVar d0
    BForm.and (bformTranslate ρd E' (spec.sel r))
      (.and (bformTranslate ρd E' (bfvTapGuardF spec r)) ((E' Y).getD (2 * m * W + d0) .bot))
  have hts_eq : bformTranslate ρ' E' (bfvTapForm spec Y r) = balOr ts := by
    dsimp only [bfvTapForm, bformTranslate]
    rw [htwoW]; congr 1
    apply List.map_congr_left; intro d0 _
    have hmd : updateEnv ρ' spec.dVar d0 spec.mVar = m := by
      rw [updateEnv_ne _ _ spec.vars_distinct.2.1, hm_ρ']
    have hci : (NumTerm.add (.mul (.add (.var spec.mVar) (.var spec.mVar)) spec.wTerm)
        (.var spec.dVar)).evalLen (updateEnv ρ' spec.dVar d0) (fun U => (E' U).length) =
        2 * m * W + d0 := by
      simp only [NumTerm.evalLen, hmd, hW_ρ' d0, updateEnv_same]; rw [Nat.two_mul]
    rw [hci]; rfl
  have hts_len : ts.length = 2 * W := by simp [ts]
  have hts_D : bMaxDepth ts ≤ D_all + 2 := by
    rw [bMaxDepth_le_iff]; intro g hg
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hg
    have ⟨h1, _, h3, _, h5, _⟩ := hItem_bd r d0 (List.mem_range.mp hd0)
    simp only [BForm.bDepth]; omega
  have hts_S : bSumSize ts ≤ 5 * (B ^ eM * S_all) := by
    have h := bSumSize_le_length_mul (5 * S_all) ts (fun g hg => by
      obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hg
      have ⟨_, h2, _, h4, _, h6⟩ := hItem_bd r d0 (List.mem_range.mp hd0)
      have hp := hSall_pos
      dsimp only [S_all] at hp ⊢
      simp only [BForm.bSize]
      omega)
    rw [hts_len] at h
    calc _ ≤ 2 * W * (5 * S_all) := h
      _ ≤ B ^ eM * (5 * S_all) := Nat.mul_le_mul_right _ h2W_le
      _ = 5 * (B ^ eM * S_all) := by ac_rfl
  have hTerm_bot : ∀ d0 < 2 * W, (p d0 = false ∨ (List.range d0).all (fun k => !p k) = false) →
      DAGDerives d (B ^ eTerm * S) ((ts.getD d0 .bot).iff .bot) := by
    intro d0 hd0 hbad
    have hget : ts.getD d0 .bot = BForm.and (bformTranslate (updateEnv ρ' spec.dVar d0) E' (spec.sel r))
        (.and (bformTranslate (updateEnv ρ' spec.dVar d0) E' (bfvTapGuardF spec r))
          ((E' Y).getD (2 * m * W + d0) .bot)) := by
      dsimp only [ts]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd0,
        Option.map_some, Option.getD_some]
    rw [hget]
    have ⟨h1, h2, h3, h4, h5, h6⟩ := hItem_bd r d0 hd0
    have ⟨ha1, ha2⟩ := hArith_d0 r d0 hd0
    dsimp only at ha1 ha2
    change DAGDerives d S_all ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (spec.sel r)).iff
        (if p d0 then .top else .bot)) at ha1
    change DAGDerives d S_all ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (bfvTapGuardF spec r)).iff
        (if (List.range d0).all (fun k => !p k) then .top else .bot)) at ha2
    have hfin : 60000 * (cDAGRule + 2000) * S_all ≤ B ^ eTerm * S := by
      dsimp only [S_all]; rw [heTerm_def, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (Nat.le_refl (eAll + cDAGRulePow)))
    rcases hbad with hpf | hgf
    · simp only [hpf, Bool.false_eq_true, ↓reduceIte] at ha1
      refine (dag_and_bot_left ha1 (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
      have hsz : (cDAGRule + 20) * ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (spec.sel r)).bSize +
          ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (bfvTapGuardF spec r)).bSize +
            ((E' Y).getD (2 * m * W + d0) .bot).bSize + 1)) ≤ 4 * (cDAGRule + 20) * S_all := by
        calc _ ≤ (cDAGRule + 20) * (4 * S_all) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (cDAGRule + 20) * S_all := by ac_rfl
      have hc : S_all + 4 * (cDAGRule + 20) * S_all + 20 * S_all ≤ 60000 * (cDAGRule + 2000) * S_all := by
        have := Nat.mul_le_mul_right S_all (bfv_arith_4_le cDAGRule)
        simp only [Nat.add_mul, Nat.one_mul] at this; exact this
      have h20 : 20 ≤ 20 * S_all := Nat.le_mul_of_pos_right 20 hSall_pos
      simp only [BForm.bSize] at *; omega
    · simp only [hgf, Bool.false_eq_true, ↓reduceIte] at ha2
      have hinner := dag_and_bot_left ha2 (B := (E' Y).getD (2 * m * W + d0) .bot) (by omega)
      refine (dag_and_bot_right hinner (A := bformTranslate (updateEnv ρ' spec.dVar d0) E' (spec.sel r))
        (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
      have hsz1 : (cDAGRule + 20) * ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (bfvTapGuardF spec r)).bSize +
          ((E' Y).getD (2 * m * W + d0) .bot).bSize) ≤ 2 * (cDAGRule + 20) * S_all := by
        calc _ ≤ (cDAGRule + 20) * (2 * S_all) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (cDAGRule + 20) * S_all := by ac_rfl
      have hsz2 : (cDAGRule + 20) * ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (spec.sel r)).bSize +
          ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (bfvTapGuardF spec r)).bSize +
            ((E' Y).getD (2 * m * W + d0) .bot).bSize + 1)) ≤ 4 * (cDAGRule + 20) * S_all := by
        calc _ ≤ (cDAGRule + 20) * (4 * S_all) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * (cDAGRule + 20) * S_all := by ac_rfl
      have hc : S_all + 2 * (cDAGRule + 20) * S_all + 4 * (cDAGRule + 20) * S_all + 40 * S_all ≤
          60000 * (cDAGRule + 2000) * S_all := by
        have := Nat.mul_le_mul_right S_all (bfv_arith_6_le cDAGRule)
        simp only [Nat.add_mul, Nat.one_mul] at this; exact this
      have h40 : 40 ≤ 40 * S_all := Nat.le_mul_of_pos_right 40 hSall_pos
      simp only [BForm.bSize] at *; omega
  dsimp only; rw [hts_eq]
  cases hfind : (List.range (2 * W)).find? p with
  | none =>
      have hallf : ∀ d0 < ts.length, DAGDerives d (B ^ eTerm * S) ((ts.getD d0 .bot).iff .bot) := by
        intro d0 hd0
        have hd0' : d0 < 2 * W := by rw [hts_len] at hd0; exact hd0
        have hpf : p d0 = false := by
          have hne := List.find?_eq_none.mp hfind d0 (List.mem_range.mpr hd0')
          cases h : p d0
          · rfl
          · exact False.elim (hne h)
        exact hTerm_bot d0 hd0' (Or.inl hpf)
      have hbot := dag_balOr_all_bot ts hallf (by rw [hts_len]; omega)
      have hsym := dag_iff_symm hbot (by
        have hD := bDepth_balOr_le ts _ (bMaxDepth_le_iff.mp hts_D)
        rw [hts_len] at hD; simp only [BForm.bDepth]; omega)
      refine hsym.mono (Nat.le_refl d) ?_
      have hbu := bfv_balOr_unique_sz (sT := 1) hB hS h2W_le hts_S hSall_pos heAll_le
      rw [hts_len] at *
      have h5' : (balOr ts).bSize ≤ 2 * bSumSize ts + 1 := bSize_balOr_le ts
      have hp1 : (2 * W) * (B ^ eTerm * S + 60) ≤ (2 * W + 1) * (B ^ eTerm * S + 400) := by
        calc _ ≤ (2 * W) * (B ^ eTerm * S + 400) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (2 * W + 1) * (B ^ eTerm * S + 400) := Nat.mul_le_mul_right _ (by omega)
      have hp2 : 120 * (2 * W) * bSumSize ts + 100 * bSumSize ts ≤
          (2 * W + 1) * (400 * (bSumSize ts + 1)) + 100 * (2 * W) * bSumSize ts := by
        have hsplit : 120 * (2 * W) * bSumSize ts =
            100 * (2 * W) * bSumSize ts + 20 * (2 * W) * bSumSize ts := by
          rw [show (120 : Nat) = 100 + 20 by rfl, Nat.add_mul, Nat.add_mul]
        have h100 : 100 * bSumSize ts ≤ 100 * (2 * W + 1) * bSumSize ts := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 100 (Nat.le_mul_of_pos_left _ (by omega))
        have h400b : 20 * (2 * W) * bSumSize ts + 100 * (2 * W + 1) * bSumSize ts ≤
            (2 * W + 1) * (400 * (bSumSize ts + 1)) := by
          calc _ ≤ 20 * (2 * W + 1) * bSumSize ts + 100 * (2 * W + 1) * bSumSize ts := by
                refine Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (by omega))) _
            _ = 20 * ((2 * W + 1) * bSumSize ts) + 100 * ((2 * W + 1) * bSumSize ts) := by
                rw [Nat.mul_assoc 20, Nat.mul_assoc 100]
            _ = (20 + 100) * ((2 * W + 1) * bSumSize ts) := (Nat.add_mul _ _ _).symm
            _ = 120 * ((2 * W + 1) * bSumSize ts) := rfl
            _ = (2 * W + 1) * (120 * bSumSize ts) := by ac_rfl
            _ ≤ (2 * W + 1) * (400 * (bSumSize ts + 1)) := Nat.mul_le_mul_left _ (by omega)
        have hrem : 20 * (2 * W) * bSumSize ts + 100 * bSumSize ts ≤
            (2 * W + 1) * (400 * (bSumSize ts + 1)) :=
          Nat.le_trans (Nat.add_le_add_left h100 _) h400b
        calc 120 * (2 * W) * bSumSize ts + 100 * bSumSize ts
            = 100 * (2 * W) * bSumSize ts + (20 * (2 * W) * bSumSize ts + 100 * bSumSize ts) := by
              rw [hsplit, Nat.add_assoc]
          _ ≤ 100 * (2 * W) * bSumSize ts + (2 * W + 1) * (400 * (bSumSize ts + 1)) :=
              Nat.add_le_add_left hrem _
          _ = (2 * W + 1) * (400 * (bSumSize ts + 1)) + 100 * (2 * W) * bSumSize ts := Nat.add_comm _ _
      have hp4 : 160 * ((balOr ts).bSize + BForm.bot.bSize) ≤ 160 * (2 * bSumSize ts + 1 + 1) :=
        Nat.mul_le_mul_left 160 (Nat.add_le_add_right h5' _)
      have hxp : (2 * W + 1) * (B ^ eTerm * S + 400 * (bSumSize ts + 1) + 400) =
          (2 * W + 1) * (B ^ eTerm * S + 400) + (2 * W + 1) * (400 * (bSumSize ts + 1)) := by
        rw [Nat.add_right_comm, Nat.mul_add]
      have hxp2 : (2 * (2 * W) + 1) * 200 ≤ (2 * (2 * W) + 1) * (100 * 1 + 100) := by omega
      have hxp3 : 200 ≤ 600 * (Nat.log2 (2 * W) + 2) * (bSumSize ts + 1) := by
        have hpos600 : 1 ≤ Nat.log2 (2 * W) + 2 := by omega
        have hposS : 1 ≤ bSumSize ts + 1 := by omega
        have h12 : 1200 ≤ 600 * (Nat.log2 (2 * W) + 2) := by
          calc 1200 = 600 * 2 := rfl
            _ ≤ 600 * (Nat.log2 (2 * W) + 2) := Nat.mul_le_mul_left 600 (by omega)
        exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (600 * (Nat.log2 (2 * W) + 2)) hposS)
      rw [heTap_def]
      have hcomb_lem : ∀ (a b c1 c2 d1 e1 a' b' c1' c2' d1' e1' : Nat),
          a ≤ a' → b ≤ b' → c1 + c2 ≤ c1' + c2' → d1 ≤ d1' → e1 ≤ e1' →
          a + b + c1 + c2 + d1 + e1 + 260 ≤ (a' + c1') + b' + c2' + d1' + e1' + 260 := fun
        a b c1 c2 d1 e1 a' b' c1' c2' d1' e1' ha hb hc hd he => by
          have h1 := Nat.add_le_add ha hb
          have h2 : a + b + (c1 + c2) ≤ (a' + c1') + b' + c2' := by
            have h3 := Nat.add_le_add h1 hc
            have hr : (a' + b') + (c1' + c2') = (a' + c1') + b' + c2' := by ac_rfl
            rw [hr] at h3; exact h3
          have h4 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h2 hd) he) 260
          simpa only [Nat.add_assoc] using h4
      have hcomb := hcomb_lem
        ((2 * W) * (B ^ eTerm * S + 60)) ((2 * (2 * W) + 1) * 200)
        (120 * (2 * W) * bSumSize ts) (100 * bSumSize ts) 200
        (160 * ((balOr ts).bSize + BForm.bot.bSize))
        ((2 * W + 1) * (B ^ eTerm * S + 400)) ((2 * (2 * W) + 1) * (100 * 1 + 100))
        ((2 * W + 1) * (400 * (bSumSize ts + 1))) (100 * (2 * W) * bSumSize ts)
        (600 * (Nat.log2 (2 * W) + 2) * (bSumSize ts + 1))
        (160 * (2 * bSumSize ts + 1 + 1))
        hp1 hxp2 hp2 hxp3 hp4
      rw [← hxp] at hcomb
      have hgoal : (2 * W) * (B ^ eTerm * S + 60) + (2 * (2 * W) + 1) * 200 +
            120 * (2 * W) * bSumSize ts + 100 * bSumSize ts + 200 +
            160 * ((balOr ts).bSize + BForm.bot.bSize) + 260 ≤
          B ^ (eTerm + 2 * eM + 16) * S := by
        simpa only [Nat.add_assoc] using Nat.le_trans hcomb (by simpa only [Nat.add_assoc] using hbu)
      exact hgoal
  | some dStar =>
      obtain ⟨hdStar, hpStar, hltStar⟩ := find?_range_iff.mp hfind
      have hguard_true : (List.range dStar).all (fun k => !p k) = true :=
        List.all_eq_true.mpr fun k hk => by rw [hltStar k (List.mem_range.mp hk)]; rfl
      have hgetStar : ts.getD dStar .bot =
          BForm.and (bformTranslate (updateEnv ρ' spec.dVar dStar) E' (spec.sel r))
            (.and (bformTranslate (updateEnv ρ' spec.dVar dStar) E' (bfvTapGuardF spec r))
              ((E' Y).getD (2 * m * W + dStar) .bot)) := by
        dsimp only [ts]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdStar,
          Option.map_some, Option.getD_some]
      have hStar_iff : DAGDerives d (B ^ eTerm * S)
          ((ts.getD dStar .bot).iff (hchild.getD dStar .bot)) := by
        rw [hgetStar, ← hchild_get dStar hdStar]
        have ⟨h1, h2, h3, h4, h5, h6⟩ := hItem_bd r dStar hdStar
        have ⟨ha1, ha2⟩ := hArith_d0 r dStar hdStar
        dsimp only at ha1 ha2
        change DAGDerives d S_all ((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (spec.sel r)).iff
            (if p dStar then .top else .bot)) at ha1
        change DAGDerives d S_all ((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (bfvTapGuardF spec r)).iff
            (if (List.range dStar).all (fun k => !p k) then .top else .bot)) at ha2
        simp only [hpStar, hguard_true, ↓reduceIte] at ha1 ha2
        have hinner := dag_and_top_left ha2 (B := (E' Y).getD (2 * m * W + dStar) .bot) (by omega)
        have houter := dag_and_top_left ha1
          (B := .and (bformTranslate (updateEnv ρ' spec.dVar dStar) E' (bfvTapGuardF spec r))
            ((E' Y).getD (2 * m * W + dStar) .bot))
          (by simp only [BForm.bDepth]; omega)
        refine (dag_iff_trans houter hinner (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
        have hfin : 60000 * (cDAGRule + 2000) * S_all ≤ B ^ eTerm * S := by
          dsimp only [S_all]; rw [heTerm_def, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (Nat.le_refl (eAll + cDAGRulePow)))
        have hsz1 : (cDAGRule + 20) * ((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (spec.sel r)).bSize +
            ((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (bfvTapGuardF spec r)).bSize +
              ((E' Y).getD (2 * m * W + dStar) .bot).bSize + 1)) ≤ 4 * (cDAGRule + 20) * S_all := by
          calc _ ≤ (cDAGRule + 20) * (4 * S_all) := Nat.mul_le_mul_left _ (by omega)
            _ = 4 * (cDAGRule + 20) * S_all := by ac_rfl
        have hsz2 : (cDAGRule + 20) * ((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (bfvTapGuardF spec r)).bSize +
            ((E' Y).getD (2 * m * W + dStar) .bot).bSize) ≤ 2 * (cDAGRule + 20) * S_all := by
          calc _ ≤ (cDAGRule + 20) * (2 * S_all) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * (cDAGRule + 20) * S_all := by ac_rfl
        have hsz3 : (cDAGRule + 20) * (((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (spec.sel r)).bSize +
            ((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (bfvTapGuardF spec r)).bSize +
              ((E' Y).getD (2 * m * W + dStar) .bot).bSize + 1) + 1) +
            ((bformTranslate (updateEnv ρ' spec.dVar dStar) E' (bfvTapGuardF spec r)).bSize +
              ((E' Y).getD (2 * m * W + dStar) .bot).bSize + 1) +
            ((E' Y).getD (2 * m * W + dStar) .bot).bSize) ≤ 10 * (cDAGRule + 20) * S_all := by
          calc _ ≤ (cDAGRule + 20) * (10 * S_all) := Nat.mul_le_mul_left _ (by omega)
            _ = 10 * (cDAGRule + 20) * S_all := by ac_rfl
        have hc : 2 * S_all + 16 * (cDAGRule + 20) * S_all + 60 * S_all ≤
            60000 * (cDAGRule + 2000) * S_all := by
          have := Nat.mul_le_mul_right S_all (bfv_arith_16_le cDAGRule)
          simp only [Nat.add_mul] at this; exact this
        have h60 : 60 ≤ 60 * S_all := Nat.le_mul_of_pos_right 60 hSall_pos
        have hmul16 : 4 * (cDAGRule + 20) * S_all + 2 * (cDAGRule + 20) * S_all +
            10 * (cDAGRule + 20) * S_all = 16 * (cDAGRule + 20) * S_all := by
          simp only [← Nat.add_mul]
        simp only [BForm.bSize] at *; omega
      have hOther_bot : ∀ d0 < ts.length, d0 ≠ dStar →
          DAGDerives d (B ^ eTerm * S) ((ts.getD d0 .bot).iff .bot) := by
        intro d0 hd0 hne
        have hd0' : d0 < 2 * W := by rw [hts_len] at hd0; exact hd0
        by_cases hlt : d0 < dStar
        · exact hTerm_bot d0 hd0' (Or.inl (hltStar d0 hlt))
        · have hgf : (List.range d0).all (fun k => !p k) = false :=
            List.all_eq_false.mpr ⟨dStar, List.mem_range.mpr (by omega), by simp [hpStar]⟩
          exact hTerm_bot d0 hd0' (Or.inr hgf)
      have huniq := dag_balOr_unique_entry ts (hchild.getD dStar .bot) dStar
        (by rw [hts_len]; exact hdStar) hStar_iff hOther_bot (by
          rw [hts_len, ← hchild_get dStar hdStar]
          have := (hItem_bd r dStar hdStar).2.2.2.2.1; omega)
      have hsym := dag_iff_symm huniq (by
        have hD := bDepth_balOr_le ts _ (bMaxDepth_le_iff.mp hts_D); rw [hts_len] at hD
        rw [← hchild_get dStar hdStar]
        have := (hItem_bd r dStar hdStar).2.2.2.2.1; omega)
      refine hsym.mono (Nat.le_refl d) ?_
      have hbu := bfv_balOr_unique_sz (sT := (hchild.getD dStar .bot).bSize) hB hS h2W_le hts_S
        (by rw [← hchild_get dStar hdStar]; exact (hItem_bd r dStar hdStar).2.2.2.2.2) heAll_le
      rw [hts_len] at *
      have h5' : (balOr ts).bSize ≤ 2 * bSumSize ts + 1 := bSize_balOr_le ts
      have hsb : 160 * ((balOr ts).bSize + (hchild.getD dStar .bot).bSize) + 260 ≤
          160 * (2 * bSumSize ts + 1 + (hchild.getD dStar .bot).bSize) + 260 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 160 (Nat.add_le_add_right h5' _)) 260
      have hsum_le :
          (2 * W + 1) * (B ^ eTerm * S + 400 * (bSumSize ts + (hchild.getD dStar .bot).bSize) + 400) +
              (2 * (2 * W) + 1) * (100 * (hchild.getD dStar .bot).bSize + 100) +
              100 * (2 * W) * bSumSize ts +
              600 * (Nat.log2 (2 * W) + 2) * (bSumSize ts + 1) +
              160 * ((balOr ts).bSize + (hchild.getD dStar .bot).bSize) + 260 ≤
            B ^ (eTerm + 2 * eM + 16) * S := by
        rw [Nat.add_assoc _ _ 260]
        exact Nat.le_trans (Nat.add_le_add_left hsb _) (by simpa only [Nat.add_assoc] using hbu)
      rw [heTap_def]; exact hsum_le

/-- Helper for the inner `0 < m ∧ m < a` branch of `dag_derives_bfvForm`: combines congruence
over the 10 gate inputs of `bfvGateSchema` with `dag_s0_iff_of_bform_iff` and
`dag_s0_imp_and_tt`. -/
private theorem bfv_b2_true_branch {B S d D_all eAll eTap : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S)
    {yCell nodeForm g0 g1 g2 : BForm} {tapF tapT : Fin 7 → BForm}
    (hY_gate : yCell = bformBfvGate g0 g1 g2
      (tapF 0) (tapF 1) (tapF 2) (tapF 3) (tapF 4) (tapF 5) (tapF 6))
    (hNode_gate : nodeForm = bformBfvGate g0 g1 g2
      (tapT 0) (tapT 1) (tapT 2) (tapT 3) (tapT 4) (tapT 5) (tapT 6))
    (hg0_D : g0.bDepth ≤ D_all) (hg0_S : g0.bSize ≤ B ^ eAll * S)
    (hg1_D : g1.bDepth ≤ D_all) (hg1_S : g1.bSize ≤ B ^ eAll * S)
    (hg2_D : g2.bDepth ≤ D_all) (hg2_S : g2.bSize ≤ B ^ eAll * S)
    (htapF_bd : ∀ r : Fin 7, (tapF r).bDepth ≤ D_all ∧ (tapF r).bSize ≤ B ^ eAll * S)
    (htapT_bd : ∀ r : Fin 7, (tapT r).bDepth ≤ D_all ∧ (tapT r).bSize ≤ B ^ eAll * S)
    (hY_D : yCell.bDepth ≤ D_all + bfvGateSchema.bDepthPad)
    (hNode_D : nodeForm.bDepth ≤ D_all + bfvGateSchema.bDepthPad)
    (hY_S : yCell.bSize ≤ B ^ (eAll + cBFVGatePow) * S)
    (hNode_S : nodeForm.bSize ≤ B ^ (eAll + cBFVGatePow) * S)
    (hGatePow : bfvGateSchema.bSizeMul ≤ B ^ cBFVGatePow)
    (heAll_tap : eAll ≤ eTap)
    (h130 : 130 * B ^ eAll ≤ B ^ eTap)
    (hD_all60 : D_all + 60 ≤ d)
    (hD_all_gate : D_all + bfvGateSchema.bDepthPad + 66 ≤ d)
    (hD_all_s0 : D_all + bfvGateSchema.bDepthPad + 80 ≤ d)
    (hTap_iff : ∀ r : Fin 7, DAGDerives d (B ^ eTap * S) ((tapF r).iff (tapT r))) :
    DAGDerives d (B ^ (eTap + cDAGRulePow + 2 * cBFVGatePow + 4) * S)
      (BForm.or (BForm.neg (BForm.and .top .top))
        (BForm.and (BForm.or (BForm.neg yCell) nodeForm) (BForm.or (BForm.neg nodeForm) yCell))) := by
  let S_all := B ^ eAll * S
  have hSall_pos : 1 ≤ S_all := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  let env₁ := bformEnvOf [g0, g1, g2,
    tapF 0, tapF 1, tapF 2, tapF 3, tapF 4, tapF 5, tapF 6]
  let env₂ := bformEnvOf [g0, g1, g2,
    tapT 0, tapT 1, tapT 2, tapT 3, tapT 4, tapT 5, tapT 6]
  have hpt_env : ∀ i, DAGDerives d (B ^ eTap * S) ((env₁ i).iff (env₂ i)) := by
    have hrefl : ∀ f : BForm, f.bDepth ≤ D_all → f.bSize ≤ S_all →
        DAGDerives d (B ^ eTap * S) (f.iff f) := fun f hfD hfS => by
      refine (dag_iff_refl (d := d) f (Nat.le_trans (Nat.add_le_add_right hfD 4)
        (Nat.le_trans (Nat.add_le_add_left (by decide) D_all) hD_all60))).mono
        (Nat.le_refl d) ?_
      have h16 := pow4_ge_16 hB
      have h1 : 70 * S_all + 60 ≤ 130 * S_all := by omega
      calc _ ≤ 130 * (B ^ eAll * S) := by omega
        _ = 130 * B ^ eAll * S := (Nat.mul_assoc _ _ _).symm
        _ ≤ B ^ eTap * S := Nat.mul_le_mul_right S h130
    intro i
    match i with
    | 0 => exact hrefl _ hg0_D hg0_S
    | 1 => exact hrefl _ hg1_D hg1_S
    | 2 => exact hrefl _ hg2_D hg2_S
    | 3 => exact hTap_iff 0 | 4 => exact hTap_iff 1 | 5 => exact hTap_iff 2
    | 6 => exact hTap_iff 3 | 7 => exact hTap_iff 4 | 8 => exact hTap_iff 5
    | 9 => exact hTap_iff 6
    | _ + 10 => exact hrefl .bot (Nat.zero_le _) hSall_pos
  have hbot_S : BForm.bot.bSize ≤ S_all := by simp only [BForm.bSize]; exact hSall_pos
  have hgate_iff : DAGDerives d
      (bfvGateSchema.bSizeMul * (B ^ eTap * S) +
        bfvGateSchema.bSizeMul * bfvGateSchema.bSizeMul * (20 * (cDAGRule + 20) * S_all + 400))
      (yCell.iff nodeForm) := by
    rw [hY_gate, hNode_gate]; dsimp only [bformBfvGate]
    exact @dag_cong_propSchema d (B ^ eTap * S) D_all S_all env₁ env₂ hSall_pos
      (fun i => match i with
        | 0 => hg0_D | 1 => hg1_D | 2 => hg2_D
        | 3 => (htapF_bd 0).1 | 4 => (htapF_bd 1).1 | 5 => (htapF_bd 2).1
        | 6 => (htapF_bd 3).1 | 7 => (htapF_bd 4).1 | 8 => (htapF_bd 5).1
        | 9 => (htapF_bd 6).1 | _ + 10 => Nat.zero_le _)
      (fun i => match i with
        | 0 => hg0_D | 1 => hg1_D | 2 => hg2_D
        | 3 => (htapT_bd 0).1 | 4 => (htapT_bd 1).1 | 5 => (htapT_bd 2).1
        | 6 => (htapT_bd 3).1 | 7 => (htapT_bd 4).1 | 8 => (htapT_bd 5).1
        | 9 => (htapT_bd 6).1 | _ + 10 => Nat.zero_le _)
      (fun i => match i with
        | 0 => hg0_S | 1 => hg1_S | 2 => hg2_S
        | 3 => (htapF_bd 0).2 | 4 => (htapF_bd 1).2 | 5 => (htapF_bd 2).2
        | 6 => (htapF_bd 3).2 | 7 => (htapF_bd 4).2 | 8 => (htapF_bd 5).2
        | 9 => (htapF_bd 6).2 | _ + 10 => hbot_S)
      (fun i => match i with
        | 0 => hg0_S | 1 => hg1_S | 2 => hg2_S
        | 3 => (htapT_bd 0).2 | 4 => (htapT_bd 1).2 | 5 => (htapT_bd 2).2
        | 6 => (htapT_bd 3).2 | 7 => (htapT_bd 4).2 | 8 => (htapT_bd 5).2
        | 9 => (htapT_bd 6).2 | _ + 10 => hbot_S)
      hpt_env bfvGateSchema hD_all_gate
  have hs0 := dag_s0_iff_of_bform_iff hgate_iff (by
    have hmx := Nat.max_le.mpr ⟨hY_D, hNode_D⟩
    exact Nat.le_trans (Nat.add_le_add_right hmx 60)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 60 ≤ 80) _) hD_all_s0))
  have himp := dag_s0_imp_and_tt hs0 (by
    simp only [BForm.bDepth]
    have : max yCell.bDepth nodeForm.bDepth ≤ D_all + bfvGateSchema.bDepthPad :=
      Nat.max_le.mpr ⟨hY_D, hNode_D⟩
    exact Nat.le_trans (by omega) hD_all_s0)
  refine himp.mono (Nat.le_refl d) ?_
  let M := bfvGateSchema.bSizeMul
  let P := B ^ (eTap + cDAGRulePow + 2 * cBFVGatePow) * S
  have hPpos : 1 ≤ P := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hM2 : M * M ≤ B ^ (2 * cBFVGatePow) := by
    rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_le_mul hGatePow hGatePow
  have hA1 : M * (B ^ eTap * S) ≤ P := by
    have h1 : M ≤ B ^ (cDAGRulePow + 2 * cBFVGatePow) :=
      Nat.le_trans hGatePow (Nat.pow_le_pow_right (by omega) (by omega))
    calc _ ≤ B ^ (cDAGRulePow + 2 * cBFVGatePow) * (B ^ eTap * S) := Nat.mul_le_mul_right _ h1
      _ = P := by
          dsimp only [P]; rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm _ eTap, ← Nat.add_assoc]
  have hA2 : M * M * (20 * (cDAGRule + 20) * S_all + 400) ≤ P := by
    have h1 : 20 * (cDAGRule + 20) * S_all + 400 ≤ 60000 * (cDAGRule + 2000) * S_all := by
      have := Nat.mul_le_mul_right S_all (bfv_arith_20_le cDAGRule)
      have h400 : 400 ≤ 400 * S_all := Nat.le_mul_of_pos_right 400 hSall_pos
      rw [Nat.add_mul] at this; omega
    have h2 : 60000 * (cDAGRule + 2000) * S_all ≤ B ^ (eTap + cDAGRulePow) * S := by
      dsimp only [S_all]; rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (by omega))
    calc _ ≤ B ^ (2 * cBFVGatePow) * (B ^ (eTap + cDAGRulePow) * S) :=
          Nat.mul_le_mul hM2 (Nat.le_trans h1 h2)
      _ = P := by dsimp only [P]; rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]
  have hA3 : (cDAGRule + 20) * (yCell.bSize + nodeForm.bSize) + 20 +
      ((cDAGRule + 20) * (yCell.bSize + 1 + nodeForm.bSize + 1 +
        (nodeForm.bSize + 1 + yCell.bSize + 1) + 1) + 20) ≤ P := by
    let X := B ^ (eAll + cBFVGatePow) * S
    have hX_pos : 1 ≤ X := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hsum : (yCell.bSize + nodeForm.bSize) +
        (yCell.bSize + 1 + nodeForm.bSize + 1 + (nodeForm.bSize + 1 + yCell.bSize + 1) + 1) ≤ 11 * X := by
      have hy : yCell.bSize ≤ X := hY_S
      have hn : nodeForm.bSize ≤ X := hNode_S
      omega
    have hcomb := Nat.add_le_add_right (Nat.mul_le_mul_left (cDAGRule + 20) hsum) 40
    have hrw : (cDAGRule + 20) * (11 * X) + 40 ≤ ((cDAGRule + 20) * 11 + 40) * X := by
      have h40 : 40 ≤ 40 * X := Nat.le_mul_of_pos_right 40 hX_pos
      calc (cDAGRule + 20) * (11 * X) + 40
          = (cDAGRule + 20) * 11 * X + 40 := by rw [Nat.mul_assoc]
        _ ≤ (cDAGRule + 20) * 11 * X + 40 * X := Nat.add_le_add_left h40 _
        _ = ((cDAGRule + 20) * 11 + 40) * X := (Nat.add_mul _ _ _).symm
    have hpowR : ((cDAGRule + 20) * 11 + 40) * X ≤ P := by
      have h1 := Nat.mul_le_mul_right X (bfv_cDAGRule_11_40_le hB)
      have he_le : eAll + cBFVGatePow + cDAGRulePow ≤ eTap + cDAGRulePow + 2 * cBFVGatePow := by omega
      calc ((cDAGRule + 20) * 11 + 40) * X ≤ B ^ cDAGRulePow * X := h1
        _ = B ^ (eAll + cBFVGatePow + cDAGRulePow) * S := by
            dsimp only [X]; rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm cDAGRulePow]
        _ ≤ P := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) he_le)
    have hmain := Nat.le_trans hcomb (Nat.le_trans hrw hpowR)
    rw [Nat.mul_add (cDAGRule + 20)] at hmain
    rw [show ∀ a b : Nat, a + 20 + (b + 20) = (a + b) + 40 from fun a b => by omega]
    exact hmain
  have h16P : 16 * P ≤ B ^ (eTap + cDAGRulePow + 2 * cBFVGatePow + 4) * S := by
    dsimp only [P]; rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) (pow4_ge_16 hB))
  have h12 := Nat.add_le_add hA1 hA2
  have h123 := Nat.add_le_add h12 hA3
  have h3P : P + P + P ≤ 16 * P := by
    rw [show P + P + P = 3 * P by omega]
    exact Nat.mul_le_mul_right P (by decide)
  have hfinB := Nat.le_trans h123 (Nat.le_trans h3P h16P)
  simp only [BForm.bSize] at hfinB ⊢
  simpa only [Nat.add_assoc] using hfinB

set_option maxHeartbeats 400000 in
/-- **`BFV` Derivation in `O(log B)`-Depth `DAGFrege` (`dag_derives_bfvForm`):**
for any `BFVSpec` with `spec.hasStrVar Y = false`, `bformCompileBFV spec ρ E` witnesses
`bfvForm spec Y` inside `DAGDerives` in logarithmic depth `D + cD * (Nat.log2 B + 1) + dC` and
polynomial size `B ^ eC * S`. -/
theorem dag_derives_bfvForm (spec : BFVSpec) (Y : Nat) (hfresh : spec.hasStrVar Y = false) :
    ∃ (cD dC eC : Nat), ∀ (B D S d : Nat),
      2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ x, ρ x ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eC * S)
          (bformTranslate ρ (updateEnv E Y (bformCompileBFV spec ρ E)) (bfvForm spec Y)) := by
  have hfresh_parts :
      spec.aTerm.hasStrVar Y = false ∧ spec.wTerm.hasStrVar Y = false ∧
      spec.leaf.hasStrVar Y = false ∧ spec.g0.hasStrVar Y = false ∧
      spec.g1.hasStrVar Y = false ∧ spec.g2.hasStrVar Y = false ∧
      ∀ r : Fin 7, (spec.sel r).hasStrVar Y = false := by
    simp only [BFVSpec.hasStrVar, Bool.or_eq_false_iff, List.any_eq_false] at hfresh
    rcases hfresh with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, h4, h5, h6, fun r => ?_⟩
    cases hs : (spec.sel r).hasStrVar Y with
    | false => rfl
    | true => exact absurd hs (h7 r (List.mem_finRange r))
  obtain ⟨cB, dB, eLB, eSB, hBFV⟩ := bformCompileBFV_bounds spec
  let guardF := bfvTapGuardF spec
  have hArithGuard : ∀ r : Fin 7, isArithOnly (guardF r) = true := fun r =>
    isArithOnly_substNum spec.dVar _ (spec.sel r) (spec.sel_arith r)
  have hArith_all : ∃ (cA dA eA : Nat), ∀ (r : Fin 7) (B' d : Nat), 2 ≤ B' →
      ∀ (ρ' : Nat → Nat) (E' : Nat → List BForm),
        (∀ x, ρ' x ≤ B') → (∀ U, (E' U).length ≤ B') →
        cA * (Nat.log2 B' + 1) + dA ≤ d →
        DAGDerives d (B' ^ eA)
          ((bformTranslate ρ' E' (spec.sel r)).iff
            (if satArithOnly ρ' (fun U => (E' U).length) (spec.sel r) then .top else .bot)) ∧
        DAGDerives d (B' ^ eA)
          ((bformTranslate ρ' E' (guardF r)).iff
            (if satArithOnly ρ' (fun U => (E' U).length) (guardF r) then .top else .bot)) := by
    have h1 : ∀ r : Fin 7, ∃ (cA dA eA : Nat), ∀ (B' d : Nat), 2 ≤ B' →
        ∀ (ρ' : Nat → Nat) (E' : Nat → List BForm),
          (∀ x, ρ' x ≤ B') → (∀ U, (E' U).length ≤ B') →
          cA * (Nat.log2 B' + 1) + dA ≤ d →
          DAGDerives d (B' ^ eA)
            ((bformTranslate ρ' E' (spec.sel r)).iff
              (if satArithOnly ρ' (fun U => (E' U).length) (spec.sel r) then .top else .bot)) ∧
          DAGDerives d (B' ^ eA)
            ((bformTranslate ρ' E' (guardF r)).iff
              (if satArithOnly ρ' (fun U => (E' U).length) (guardF r) then .top else .bot)) := by
      intro r
      obtain ⟨c1, d1, e1, hs1⟩ := dag_bformTranslate_arithOnly (spec.sel r) (spec.sel_arith r)
      obtain ⟨c2, d2, e2, hs2⟩ := dag_bformTranslate_arithOnly (guardF r) (hArithGuard r)
      refine ⟨max c1 c2, max d1 d2, max e1 e2, fun B' d hB' ρ' E' hρ' hL' hd => ⟨?_, ?_⟩⟩
      · have := Nat.mul_le_mul_right (Nat.log2 B' + 1) (Nat.le_max_left c1 c2)
        exact (hs1 B' d hB' ρ' E' hρ' hL' (by omega)).mono (Nat.le_refl d)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_left e1 e2))
      · have := Nat.mul_le_mul_right (Nat.log2 B' + 1) (Nat.le_max_right c1 c2)
        exact (hs2 B' d hB' ρ' E' hρ' hL' (by omega)).mono (Nat.le_refl d)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right e1 e2))
    obtain ⟨c0, d0, e0, hf0⟩ := h1 0; obtain ⟨c1, d1, e1, hf1⟩ := h1 1
    obtain ⟨c2, d2, e2, hf2⟩ := h1 2; obtain ⟨c3, d3, e3, hf3⟩ := h1 3
    obtain ⟨c4, d4, e4, hf4⟩ := h1 4; obtain ⟨c5, d5, e5, hf5⟩ := h1 5
    obtain ⟨c6, d6, e6, hf6⟩ := h1 6
    let cA := max c0 (max c1 (max c2 (max c3 (max c4 (max c5 c6)))))
    let dA := max d0 (max d1 (max d2 (max d3 (max d4 (max d5 d6)))))
    let eA := max e0 (max e1 (max e2 (max e3 (max e4 (max e5 e6)))))
    refine ⟨cA, dA, eA, fun r B' d hB' ρ' E' hρ' hL' hd => ?_⟩
    have hlift : ∀ {c d₀ e} {A₁ A₂ : BForm}, c ≤ cA → d₀ ≤ dA → e ≤ eA →
        (c * (Nat.log2 B' + 1) + d₀ ≤ d → DAGDerives d (B' ^ e) A₁ ∧ DAGDerives d (B' ^ e) A₂) →
        DAGDerives d (B' ^ eA) A₁ ∧ DAGDerives d (B' ^ eA) A₂ := fun hc hd₀ he hf => by
      have := Nat.mul_le_mul_right (Nat.log2 B' + 1) hc
      have ⟨a, b⟩ := hf (by omega)
      exact ⟨a.mono (Nat.le_refl d) (Nat.pow_le_pow_right (by omega) he),
             b.mono (Nat.le_refl d) (Nat.pow_le_pow_right (by omega) he)⟩
    fin_cases r
    · exact hlift (by omega) (by omega) (by omega) (hf0 B' d hB' ρ' E' hρ' hL')
    · exact hlift (by omega) (by omega) (by omega) (hf1 B' d hB' ρ' E' hρ' hL')
    · exact hlift (by omega) (by omega) (by omega) (hf2 B' d hB' ρ' E' hρ' hL')
    · exact hlift (by omega) (by omega) (by omega) (hf3 B' d hB' ρ' E' hρ' hL')
    · exact hlift (by omega) (by omega) (by omega) (hf4 B' d hB' ρ' E' hρ' hL')
    · exact hlift (by omega) (by omega) (by omega) (hf5 B' d hB' ρ' E' hρ' hL')
    · exact hlift (by omega) (by omega) (by omega) (hf6 B' d hB' ρ' E' hρ' hL')
  obtain ⟨cA, dA, eA_ar, hArith⟩ := hArith_all
  let eA := spec.aTerm.polyExp
  let eW := spec.wTerm.polyExp
  let eM := max (max (eA + 1) (eW + 1)) eLB
  let cTapMax := bfvTapMaxCoeff spec Y
  let dTapMax := bfvTapMaxDepth spec Y
  let eTapMax := bfvTapMaxSizeExp spec Y
  have hcTap_mem : ∀ r : Fin 7,
      max (bfvTapForm spec Y r).bformLogCoeff (max (spec.sel r).bformLogCoeff (guardF r).bformLogCoeff) ≤
        cTapMax := fun r => bfvTapMaxCoeff_le spec Y r
  have hdTap_mem : ∀ r : Fin 7,
      max (bfvTapForm spec Y r).bformDepthConst (max (spec.sel r).bformDepthConst (guardF r).bformDepthConst) ≤
        dTapMax := fun r => bfvTapMaxDepth_le spec Y r
  have heTap_mem : ∀ r : Fin 7,
      max (bfvTapForm spec Y r).bformSizeExp (max (spec.sel r).bformSizeExp (guardF r).bformSizeExp) ≤
        eTapMax := fun r => bfvTapMaxSizeExp_le spec Y r
  let cFml := max (max cB ((eM + 1) * max cA (max cTapMax
    (max spec.leaf.bformLogCoeff (max spec.g0.bformLogCoeff
      (max spec.g1.bformLogCoeff spec.g2.bformLogCoeff)))))) (eA + eW + 2)
  let dBase := dB + max dA (max dTapMax
    (max spec.leaf.bformDepthConst (max spec.g0.bformDepthConst
      (max spec.g1.bformDepthConst spec.g2.bformDepthConst))))
  let cOut := 2 * cFml + 2 * eM + 4
  let dOut := dBase + bfvGateSchema.bDepthPad + 200
  let eSub := max (max eSB (eM * eA_ar)) (eM * max eTapMax
    (max spec.leaf.bformSizeExp (max spec.g0.bformSizeExp
      (max spec.g1.bformSizeExp spec.g2.bformSizeExp))))
  have hcFml_cB : cB ≤ cFml := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hcFml_cA : (eM + 1) * cA ≤ cFml :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hcFml_cTap : (eM + 1) * cTapMax ≤ cFml :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hcFml_leaf : (eM + 1) * max spec.leaf.bformLogCoeff (max spec.g0.bformLogCoeff
      (max spec.g1.bformLogCoeff spec.g2.bformLogCoeff)) ≤ cFml :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  have hdBase_dB : dB ≤ dBase := Nat.le_add_right _ _
  have hdBase_dA : dB + dA ≤ dBase := Nat.add_le_add_left (Nat.le_max_left _ _) dB
  have hdBase_dTap : dB + dTapMax ≤ dBase :=
    Nat.add_le_add_left (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) dB
  have hdBase_leaf : dB + max spec.leaf.bformDepthConst (max spec.g0.bformDepthConst
      (max spec.g1.bformDepthConst spec.g2.bformDepthConst)) ≤ dBase :=
    Nat.add_le_add_left (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) dB
  have heSub_SB : eSB ≤ eSub := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have heSub_ar : eM * eA_ar ≤ eSub := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have heSub_tap : eM * eTapMax ≤ eSub :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have heSub_leaf : eM * max spec.leaf.bformSizeExp (max spec.g0.bformSizeExp
      (max spec.g1.bformSizeExp spec.g2.bformSizeExp)) ≤ eSub :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  let eAll := eSub + eSB
  let eTerm := eAll + cDAGRulePow
  let eTap := eTerm + 2 * eM + 16
  let eCell := eTap + cDAGRulePow + 2 * cBFVGatePow + 16
  let eRow := eCell + 2 * eM + 14
  let eOut := eRow + 2 * eM + 14
  refine ⟨cOut, dOut, eOut, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  let out := bformCompileBFV spec ρ E
  let E' := updateEnv E Y out
  have hLenE' : (fun U => (E' U).length) = updateEnv (fun U => (E U).length) Y out.length := by
    funext U; by_cases hU : U = Y <;> simp [E', updateEnv, hU]
  let a := spec.aTerm.evalLen ρ (fun U => (E U).length)
  let W := spec.wTerm.evalLen ρ (fun U => (E U).length)
  have ha_E' : spec.aTerm.evalLen ρ (fun U => (E' U).length) = a := by
    rw [hLenE']; exact evalLen_updateStr_unused Y out.length ρ _ spec.aTerm hfresh_parts.1
  have hW_E' : spec.wTerm.evalLen ρ (fun U => (E' U).length) = W := by
    rw [hLenE']; exact evalLen_updateStr_unused Y out.length ρ _ spec.wTerm hfresh_parts.2.1
  obtain ⟨hout_len, hout_bd⟩ := hBFV B D S hB hS ρ E hρ hE
  let Bm := B ^ eM
  have heM_pos : 1 ≤ eM := by dsimp only [eM]; omega
  have hBBm : B ≤ Bm := Nat.le_self_pow (by omega) B
  have hBm2 : 2 ≤ Bm := Nat.le_trans hB hBBm
  have ha_le : a ≤ B ^ eA := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 spec.aTerm
  have hW_le : W ≤ B ^ eW := NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 spec.wTerm
  have h2a_le : 2 * a ≤ Bm := by
    have h1 : 2 * a ≤ B ^ (eA + 1) := by
      calc 2 * a ≤ B * B ^ eA := Nat.mul_le_mul hB ha_le
        _ = B ^ (eA + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have h2W_le : 2 * W ≤ Bm := by
    have h1 : 2 * W ≤ B ^ (eW + 1) := by
      calc 2 * W ≤ B * B ^ eW := Nat.mul_le_mul hB hW_le
        _ = B ^ (eW + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hW_Bm : W ≤ Bm := by omega
  have hout_le_Bm : out.length ≤ Bm :=
    Nat.le_trans hout_len (Nat.pow_le_pow_right (by omega) (by dsimp only [eM]; omega))
  have hE'_bd : BFormEnvBounded Bm (D + cB * (Nat.log2 B + 1) + dB) (B ^ eSB * S) E' :=
    bformEnvBounded_update
      (hE.mono hBBm (by omega) (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))))
      Y out hout_le_Bm hout_bd
  have hlog_Bm : Nat.log2 Bm + 1 ≤ (eM + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B eM; dsimp only [Bm]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hlog_2a : Nat.log2 (2 * a) ≤ eM * (Nat.log2 B + 1) :=
    Nat.le_trans (nat_log2_mono h2a_le) (nat_log2_pow_le B eM)
  have hlog_2W : Nat.log2 (2 * W) ≤ eM * (Nat.log2 B + 1) :=
    Nat.le_trans (nat_log2_mono h2W_le) (nat_log2_pow_le B eM)
  have hlog_W : Nat.log2 W ≤ eM * (Nat.log2 B + 1) :=
    Nat.le_trans (nat_log2_mono hW_Bm) (nat_log2_pow_le B eM)
  let D_all := D + 2 * cFml * (Nat.log2 B + 1) + dBase
  let S_all := B ^ eAll * S
  have hSall_pos : 1 ≤ S_all := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have h2c : 2 * cFml * (Nat.log2 B + 1) = cFml * (Nat.log2 B + 1) + cFml * (Nat.log2 B + 1) := by
    rw [Nat.two_mul, Nat.add_mul]
  have hD_E' : D + cB * (Nat.log2 B + 1) + dB ≤ D_all := by
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) hcFml_cB
    dsimp only [D_all]; omega
  have hD_out : D_all + 2 * eM * (Nat.log2 B + 1) + bfvGateSchema.bDepthPad + 200 ≤ d := by
    have hmul : cOut * (Nat.log2 B + 1) =
        2 * cFml * (Nat.log2 B + 1) + 2 * eM * (Nat.log2 B + 1) + 4 * (Nat.log2 B + 1) := by
      dsimp only [cOut]; simp only [Nat.add_mul]
    dsimp only [D_all, dOut] at *; omega
  have hD_all60 : D_all + 60 ≤ d :=
    Nat.le_trans (by omega : D_all + 60 ≤ D_all + 2 * eM * (Nat.log2 B + 1) + bfvGateSchema.bDepthPad + 200) hD_out
  have hD_all_gate : D_all + bfvGateSchema.bDepthPad + 66 ≤ d :=
    Nat.le_trans (by omega :
        D_all + bfvGateSchema.bDepthPad + 66 ≤ D_all + 2 * eM * (Nat.log2 B + 1) + bfvGateSchema.bDepthPad + 200)
      hD_out
  have hD_all_s0 : D_all + bfvGateSchema.bDepthPad + 80 ≤ d :=
    Nat.le_trans (by omega :
        D_all + bfvGateSchema.bDepthPad + 80 ≤ D_all + 2 * eM * (Nat.log2 B + 1) + bfvGateSchema.bDepthPad + 200)
      hD_out
  have hD_all80 : D_all + 80 ≤ d := Nat.le_trans (by omega) hD_all_s0
  have hD_all_tap : D_all + eM * (Nat.log2 B + 1) + 45 ≤ d := by
    have : 2 * eM * (Nat.log2 B + 1) = eM * (Nat.log2 B + 1) + eM * (Nat.log2 B + 1) := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  have h2eM : 2 * eM * (Nat.log2 B + 1) = eM * (Nat.log2 B + 1) + eM * (Nat.log2 B + 1) := by
    rw [Nat.two_mul, Nat.add_mul]
  let idxTerm := NumTerm.add (.mul (.var spec.mVar) spec.wTerm) (.var spec.jVar)
  let bodyForm := SigmaB0Form.and
    (.imp (.le spec.aTerm (.var spec.mVar)) (.iff (.mem idxTerm Y) spec.leaf))
    (.imp (.and (.lt .zero (.var spec.mVar)) (.lt (.var spec.mVar) spec.aTerm))
      (.iff (.mem idxTerm Y) (bfvNodeForm spec Y)))
  have hCell : ∀ (m j : Nat), m < 2 * a → j < W →
      let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
      DAGDerives d (B ^ eCell * S) (bformTranslate ρ' E' bodyForm) ∧
      (bformTranslate ρ' E' bodyForm).bDepth ≤ D_all + bfvGateSchema.bDepthPad + 10 ∧
      (bformTranslate ρ' E' bodyForm).bSize ≤ B ^ (eAll + cBFVGatePow + 5) * S := by
    intro m j hm hj
    let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
    have ha_ρ' : spec.aTerm.evalLen ρ' (fun U => (E' U).length) = a := by
      rw [← ha_E']
      refine evalLen_congr_maxVar ρ' ρ _ spec.aTerm fun z hz => ?_
      have h1 : z < spec.mVar := lt_of_le_of_lt hz (lt_of_lt_of_le spec.aTerm_fresh (Nat.min_le_left _ _))
      have h2 : z < spec.jVar := lt_of_le_of_lt hz (lt_of_lt_of_le spec.aTerm_fresh
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)))
      simp [ρ', updateEnv, Nat.ne_of_lt h1, Nat.ne_of_lt h2]
    have hW_ρ' : spec.wTerm.evalLen ρ' (fun U => (E' U).length) = W := by
      rw [← hW_E']
      refine evalLen_congr_maxVar ρ' ρ _ spec.wTerm fun z hz => ?_
      have h1 : z < spec.mVar := lt_of_le_of_lt hz (lt_of_lt_of_le spec.wTerm_fresh (Nat.min_le_left _ _))
      have h2 : z < spec.jVar := lt_of_le_of_lt hz (lt_of_lt_of_le spec.wTerm_fresh
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)))
      simp [ρ', updateEnv, Nat.ne_of_lt h1, Nat.ne_of_lt h2]
    have hm_ρ' : ρ' spec.mVar = m := by
      dsimp only [ρ']; rw [updateEnv_ne _ _ spec.vars_distinct.1, updateEnv_same]
    have hj_ρ' : ρ' spec.jVar = j := by dsimp only [ρ']; rw [updateEnv_same]
    have hρ'_le : ∀ x, ρ' x ≤ Bm := fun x => by
      by_cases hxj : x = spec.jVar
      · subst hxj; rw [hj_ρ']; omega
      · by_cases hxm : x = spec.mVar
        · subst hxm; rw [hm_ρ']; omega
        · dsimp only [ρ']; rw [updateEnv_ne _ _ hxj, updateEnv_ne _ _ hxm]
          exact Nat.le_trans (hρ x) hBBm
    have hidx_eval : idxTerm.evalLen ρ' (fun U => (E' U).length) = m * W + j := by
      dsimp only [idxTerm]; simp only [NumTerm.evalLen, hm_ρ', hj_ρ', hW_ρ']
    have hY_get : (E' Y).getD (m * W + j) .bot =
        (bformBFVNode spec ρ E a W (Nat.log2 a + 1) m).getD j .bot := by
      dsimp only [E']; rw [updateEnv_same]
      exact bformCompileBFV_getD spec ρ E m j hm hj
    have hY_bd : ((E' Y).getD (m * W + j) .bot).bDepth ≤ D_all ∧
        ((E' Y).getD (m * W + j) .bot).bSize ≤ S_all := by
      have hg := bformEnvBounded_getD hE'_bd (Nat.mul_pos (Nat.pow_pos (by omega)) hS) Y (m * W + j)
      exact ⟨Nat.le_trans hg.1 hD_E',
        Nat.le_trans hg.2 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eAll]; omega)))⟩
    have hSub_bd : ∀ (θ : SigmaB0Form), θ.hasStrVar Y = false →
        θ.bformLogCoeff ≤ max spec.leaf.bformLogCoeff (max spec.g0.bformLogCoeff
          (max spec.g1.bformLogCoeff spec.g2.bformLogCoeff)) →
        θ.bformDepthConst ≤ max spec.leaf.bformDepthConst (max spec.g0.bformDepthConst
          (max spec.g1.bformDepthConst spec.g2.bformDepthConst)) →
        θ.bformSizeExp ≤ max spec.leaf.bformSizeExp (max spec.g0.bformSizeExp
          (max spec.g1.bformSizeExp spec.g2.bformSizeExp)) →
        bformTranslate ρ' E' θ = bformTranslate ρ' E θ ∧
        (bformTranslate ρ' E' θ).bDepth ≤ D_all ∧
        (bformTranslate ρ' E' θ).bSize ≤ S_all := by
      intro θ hfr hc hdθ heθ
      have heq := bformTranslate_updateStr_unused Y out E θ ρ' hfr
      have hD := bDepth_bformTranslate_le θ Bm D S hBm2 ρ' E hρ'_le
        (hE.mono hBBm (Nat.le_refl D) (Nat.le_refl S))
      have hDm : θ.bformLogCoeff * (Nat.log2 Bm + 1) ≤ cFml * (Nat.log2 B + 1) := by
        calc _ ≤ θ.bformLogCoeff * ((eM + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlog_Bm
          _ = (eM + 1) * θ.bformLogCoeff * (Nat.log2 B + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm θ.bformLogCoeff]
          _ ≤ cFml * (Nat.log2 B + 1) := Nat.mul_le_mul_right _
              (Nat.le_trans (Nat.mul_le_mul_left (eM + 1) hc) hcFml_leaf)
      have hS' := bSize_bformTranslate_le θ Bm D S hBm2 hS ρ' E hρ'_le
        (hE.mono hBBm (Nat.le_refl D) (Nat.le_refl S))
      rw [show Bm ^ θ.bformSizeExp = B ^ (eM * θ.bformSizeExp) by dsimp only [Bm]; rw [← Nat.pow_mul]] at hS'
      refine ⟨heq, by rw [heq]; dsimp only [D_all]; omega, ?_⟩
      rw [heq]
      exact Nat.le_trans hS' (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (Nat.mul_le_mul_left eM heθ) (Nat.le_trans heSub_leaf (by dsimp only [eAll]; omega)))))
    have hleaf_bd := hSub_bd spec.leaf hfresh_parts.2.2.1
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hg0_bd := hSub_bd spec.g0 hfresh_parts.2.2.2.1
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hg1_bd := hSub_bd spec.g1 hfresh_parts.2.2.2.2.1
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    have hg2_bd := hSub_bd spec.g2 hfresh_parts.2.2.2.2.2.1
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    have hTap_bd : ∀ r : Fin 7,
        (bformTranslate ρ' E' (bfvTapForm spec Y r)).bDepth ≤ D_all ∧
        (bformTranslate ρ' E' (bfvTapForm spec Y r)).bSize ≤ S_all := by
      intro r
      have hD := bDepth_bformTranslate_le (bfvTapForm spec Y r) Bm
        (D + cB * (Nat.log2 B + 1) + dB) (B ^ eSB * S) hBm2 ρ' E' hρ'_le hE'_bd
      have hcr : (bfvTapForm spec Y r).bformLogCoeff ≤ cTapMax :=
        Nat.le_trans (Nat.le_max_left _ _) (hcTap_mem r)
      have hdr : (bfvTapForm spec Y r).bformDepthConst ≤ dTapMax :=
        Nat.le_trans (Nat.le_max_left _ _) (hdTap_mem r)
      have her : (bfvTapForm spec Y r).bformSizeExp ≤ eTapMax :=
        Nat.le_trans (Nat.le_max_left _ _) (heTap_mem r)
      have hDm : (bfvTapForm spec Y r).bformLogCoeff * (Nat.log2 Bm + 1) ≤ cFml * (Nat.log2 B + 1) := by
        calc _ ≤ cTapMax * ((eM + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul hcr hlog_Bm
          _ = (eM + 1) * cTapMax * (Nat.log2 B + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm cTapMax]
          _ ≤ cFml * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ hcFml_cTap
      have hDcB : cB * (Nat.log2 B + 1) ≤ cFml * (Nat.log2 B + 1) :=
        Nat.mul_le_mul_right _ hcFml_cB
      have hS' := bSize_bformTranslate_le (bfvTapForm spec Y r) Bm
        (D + cB * (Nat.log2 B + 1) + dB) (B ^ eSB * S) hBm2
        (Nat.mul_pos (Nat.pow_pos (by omega)) hS) ρ' E' hρ'_le hE'_bd
      rw [show Bm ^ (bfvTapForm spec Y r).bformSizeExp =
          B ^ (eM * (bfvTapForm spec Y r).bformSizeExp) by dsimp only [Bm]; rw [← Nat.pow_mul],
        ← Nat.mul_assoc, ← Nat.pow_add] at hS'
      have hpow_le : eM * (bfvTapForm spec Y r).bformSizeExp + eSB ≤ eAll := by
        have := Nat.mul_le_mul_left eM her
        dsimp only [eAll]; omega
      exact ⟨by dsimp only [D_all]; omega,
        Nat.le_trans hS' (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hpow_le))⟩
    have hNode_bd : (bformTranslate ρ' E' (bfvNodeForm spec Y)).bDepth ≤ D_all + bfvGateSchema.bDepthPad ∧
        (bformTranslate ρ' E' (bfvNodeForm spec Y)).bSize ≤ bfvGateSchema.bSizeMul * S_all := by
      dsimp only [bfvNodeForm]
      rw [bformTranslate_bfvGateForm]
      dsimp only [bformBfvGate]
      refine ⟨bDepth_bformOfPropSchema_le _ D_all (fun i => by
        match i with
        | 0 => exact hg0_bd.2.1 | 1 => exact hg1_bd.2.1 | 2 => exact hg2_bd.2.1
        | 3 => exact (hTap_bd 0).1 | 4 => exact (hTap_bd 1).1 | 5 => exact (hTap_bd 2).1
        | 6 => exact (hTap_bd 3).1 | 7 => exact (hTap_bd 4).1 | 8 => exact (hTap_bd 5).1
        | 9 => exact (hTap_bd 6).1 | _ + 10 => exact Nat.zero_le _) bfvGateSchema,
        bSize_bformOfPropSchema_le _ S_all hSall_pos (fun i => by
        match i with
        | 0 => exact hg0_bd.2.2 | 1 => exact hg1_bd.2.2 | 2 => exact hg2_bd.2.2
        | 3 => exact (hTap_bd 0).2 | 4 => exact (hTap_bd 1).2 | 5 => exact (hTap_bd 2).2
        | 6 => exact (hTap_bd 3).2 | 7 => exact (hTap_bd 4).2 | 8 => exact (hTap_bd 5).2
        | 9 => exact (hTap_bd 6).2 | _ + 10 => exact hSall_pos) bfvGateSchema⟩
    have hGatePow : bfvGateSchema.bSizeMul ≤ B ^ cBFVGatePow :=
      Nat.le_trans bfvGateSchema_bSizeMul_le_pow (Nat.pow_le_pow_left hB _)
    have hNode_sz_pow : (bformTranslate ρ' E' (bfvNodeForm spec Y)).bSize ≤ B ^ (eAll + cBFVGatePow) * S := by
      calc (bformTranslate ρ' E' (bfvNodeForm spec Y)).bSize
          ≤ bfvGateSchema.bSizeMul * S_all := hNode_bd.2
        _ ≤ B ^ cBFVGatePow * (B ^ eAll * S) := Nat.mul_le_mul_right S_all hGatePow
        _ = B ^ (eAll + cBFVGatePow) * S := by rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]
    -- Branch 1: `a ≤ m → (Y[m*W+j] ↔ spec.leaf)`.
    let b1Form := bformTranslate ρ' E' (.imp (.le spec.aTerm (.var spec.mVar)) (.iff (.mem idxTerm Y) spec.leaf))
    have hB1 : DAGDerives d (B ^ (eAll + cDAGRulePow) * S) b1Form := by
      dsimp only [b1Form, SigmaB0Form.imp, SigmaB0Form.iff, bformTranslate, NumTerm.evalLen]
      simp only [ha_ρ', hm_ρ', hidx_eval]
      by_cases ham : a ≤ m
      · rw [decide_eq_true ham]; simp only [↓reduceIte]
        have hEq : (E' Y).getD (m * W + j) .bot = bformTranslate ρ' E' spec.leaf := by
          rw [hY_get, hleaf_bd.1]; dsimp only [bformBFVNode]; simp only [ham, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Option.getD_some]
        rw [hEq]
        have hr := dag_iff_refl (d := d) (bformTranslate ρ' E' spec.leaf) (by omega)
        have hs0 := dag_s0_iff_of_bform_iff hr (by omega)
        have himp := dag_s0_imp_true hs0 (by simp only [BForm.bDepth]; omega)
        refine himp.mono (Nat.le_refl d) ?_
        have hstep : 70 * (bformTranslate ρ' E' spec.leaf).bSize + 60 +
            (cDAGRule + 20) * ((bformTranslate ρ' E' spec.leaf).bSize + (bformTranslate ρ' E' spec.leaf).bSize) + 20 +
            (cDAGRule + 20) * (((bformTranslate ρ' E' spec.leaf).bSize + 1 +
              (bformTranslate ρ' E' spec.leaf).bSize + 1) +
              ((bformTranslate ρ' E' spec.leaf).bSize + 1 +
              (bformTranslate ρ' E' spec.leaf).bSize + 1) + 1) + 20 ≤
            60000 * (cDAGRule + 2000) * S_all := by
          have hlS := hleaf_bd.2.2
          have ha : (cDAGRule + 20) * (6 * (bformTranslate ρ' E' spec.leaf).bSize + 5) ≤
              12 * (cDAGRule + 20) * S_all := by
            calc _ ≤ (cDAGRule + 20) * (12 * S_all) := Nat.mul_le_mul_left _ (by omega)
              _ = 12 * (cDAGRule + 20) * S_all := by ac_rfl
          have hb : (cDAGRule + 20) * ((bformTranslate ρ' E' spec.leaf).bSize +
              (bformTranslate ρ' E' spec.leaf).bSize) +
              (cDAGRule + 20) * (((bformTranslate ρ' E' spec.leaf).bSize + 1 +
                (bformTranslate ρ' E' spec.leaf).bSize + 1) +
                ((bformTranslate ρ' E' spec.leaf).bSize + 1 +
                (bformTranslate ρ' E' spec.leaf).bSize + 1) + 1) =
              (cDAGRule + 20) * (6 * (bformTranslate ρ' E' spec.leaf).bSize + 5) := by
            rw [← Nat.mul_add]; congr 1; omega
          have hc : 70 * S_all + 12 * (cDAGRule + 20) * S_all + 100 * S_all ≤
              60000 * (cDAGRule + 2000) * S_all := by
            have := Nat.mul_le_mul_right S_all (bfv_arith_12_le cDAGRule)
            simp only [Nat.add_mul] at this; exact this
          have h100 : 100 ≤ 100 * S_all := Nat.le_mul_of_pos_right 100 hSall_pos
          omega
        have hfin : 60000 * (cDAGRule + 2000) * S_all ≤ B ^ (eAll + cDAGRulePow) * S := by
          dsimp only [S_all]; rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (Nat.le_refl (eAll + cDAGRulePow)))
        simp only [BForm.bSize, Nat.add_assoc] at hstep ⊢
        exact Nat.le_trans hstep hfin
      · rw [decide_eq_false ham]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine (dag_s0_imp_false _ (by simp only [BForm.bDepth]; omega)).mono (Nat.le_refl d) ?_
        have hBsz : ((BForm.and (.or (.neg ((E' Y).getD (m * W + j) .bot)) (bformTranslate ρ' E' spec.leaf))
            (.or (.neg (bformTranslate ρ' E' spec.leaf)) ((E' Y).getD (m * W + j) .bot)))).bSize ≤ 10 * S_all := by
          simp only [BForm.bSize]; have := hY_bd.2; have := hleaf_bd.2.2; omega
        calc _ ≤ cDAGRule * (10 * S_all) := Nat.mul_le_mul_left _ hBsz
          _ = 10 * cDAGRule * S_all := by ac_rfl
          _ ≤ 60000 * (cDAGRule + 2000) * S_all :=
              Nat.mul_le_mul_right S_all (by generalize cDAGRule = R; omega)
          _ ≤ B ^ (eAll + cDAGRulePow) * S := by
              dsimp only [S_all]; rw [← Nat.mul_assoc]
              exact Nat.mul_le_mul_right S (cDAGRule_pow_mul_le hB (Nat.le_refl (eAll + cDAGRulePow)))
    -- Branch 2: `(0 < m ∧ m < a) → (Y[m*W+j] ↔ bfvNodeForm spec Y)`.
    let b2Form := bformTranslate ρ' E'
      (.imp (.and (.lt .zero (.var spec.mVar)) (.lt (.var spec.mVar) spec.aTerm))
        (.iff (.mem idxTerm Y) (bfvNodeForm spec Y)))
    have hB2 : DAGDerives d (B ^ (eTap + cDAGRulePow + 2 * cBFVGatePow + 4) * S) b2Form := by
      dsimp only [b2Form, SigmaB0Form.imp, SigmaB0Form.iff, bformTranslate, NumTerm.evalLen]
      simp only [ha_ρ', hm_ρ', hidx_eval]
      by_cases hint : 0 < m ∧ m < a
      · rcases hint with ⟨hm0, hma⟩
        rw [decide_eq_true hm0, decide_eq_true hma]; simp only [↓reduceIte]
        have ha_ne : a ≠ 0 := by omega
        have ha_lt_pow : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha_ne).mp (Nat.lt_succ_self _)
        have h2m_ge : a ≤ 2 ^ Nat.log2 a * (2 * m) := by
          rw [Nat.pow_succ] at ha_lt_pow
          calc a ≤ 2 ^ Nat.log2 a * 2 := by omega
            _ ≤ 2 ^ Nat.log2 a * (2 * m) := Nat.mul_le_mul_left _ (by omega)
        let left := bformBFVNode spec ρ E a W (Nat.log2 a) (2 * m)
        let right := bformBFVNode spec ρ E a W (Nat.log2 a) (2 * m + 1)
        let child := left ++ right
        have hleft_eq : left = bformBFVNode spec ρ E a W (Nat.log2 a + 1) (2 * m) :=
          bformBFVNode_eq_of_ge spec ρ E a W (Nat.log2 a) (Nat.log2 a + 1) (2 * m) (Or.inr h2m_ge)
            (Or.inr (Nat.le_trans h2m_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))))
        have hright_eq : right = bformBFVNode spec ρ E a W (Nat.log2 a + 1) (2 * m + 1) :=
          bformBFVNode_eq_of_ge spec ρ E a W (Nat.log2 a) (Nat.log2 a + 1) (2 * m + 1)
            (Or.inr (Nat.le_trans h2m_ge (Nat.mul_le_mul_left _ (by omega))))
            (Or.inr (Nat.le_trans h2m_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega))))
        have hchild_get : ∀ d0 < 2 * W, (E' Y).getD (2 * m * W + d0) .bot = child.getD d0 .bot := by
          intro d0 hd0
          dsimp only [E']; rw [updateEnv_same]
          by_cases hdW : d0 < W
          · rw [bformCompileBFV_getD spec ρ E (2 * m) d0 (by omega) hdW, ← hleft_eq]
            dsimp only [child]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
              (by rw [bformBFVNode_length]; exact hdW)]
          · have hdW' : d0 - W < W := by omega
            have hidx_eq : 2 * m * W + d0 = (2 * m + 1) * W + (d0 - W) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hidx_eq, bformCompileBFV_getD spec ρ E (2 * m + 1) (d0 - W) (by omega) hdW', ← hright_eq]
            dsimp only [child]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right
              (by rw [bformBFVNode_length]; omega), bformBFVNode_length]
        -- Equivalence of each tap `r : Fin 7`: `tapF r ↔ bformTranslate ρ' E' (bfvTapForm spec Y r)`.
        let tapF (r : Fin 7) : BForm :=
          match (List.range (2 * W)).find? (fun d0 =>
            satArithOnly (updateEnv ρ' spec.dVar d0) (fun U => (E U).length) (spec.sel r)) with
          | none => .bot
          | some d0 => child.getD d0 .bot
        have hY_gate : (E' Y).getD (m * W + j) .bot =
            bformBfvGate (bformTranslate ρ' E' spec.g0) (bformTranslate ρ' E' spec.g1)
              (bformTranslate ρ' E' spec.g2)
              (tapF 0) (tapF 1) (tapF 2) (tapF 3) (tapF 4) (tapF 5) (tapF 6) := by
          rw [hY_get, hg0_bd.1, hg1_bd.1, hg2_bd.1]
          dsimp only [bformBFVNode]
          have hnam : ¬ a ≤ m := by omega
          simp only [hnam, ↓reduceIte, hm0]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Option.getD_some]
        have hTap_iff : ∀ r : Fin 7,
            DAGDerives d (B ^ eTap * S) ((tapF r).iff (bformTranslate ρ' E' (bfvTapForm spec Y r))) := by
          have hW_d0 : ∀ d0, spec.wTerm.evalLen (updateEnv ρ' spec.dVar d0) (fun U => (E' U).length) = W := by
            intro d0; rw [← hW_ρ']
            refine evalLen_congr_maxVar _ _ _ spec.wTerm fun z hz => ?_
            have hz' : z < spec.dVar := lt_of_le_of_lt hz (lt_of_lt_of_le spec.wTerm_fresh
              (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)))
            simp [updateEnv, Nat.ne_of_lt hz']
          have hρd_le : ∀ d0 < 2 * W, ∀ x, updateEnv ρ' spec.dVar d0 x ≤ Bm := fun d0 hd0 x => by
            by_cases hxd : x = spec.dVar
            · subst hxd; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hxd]; exact hρ'_le x
          have hItem_bd : ∀ (r : Fin 7) (d0 : Nat), d0 < 2 * W →
              let ρd := updateEnv ρ' spec.dVar d0
              (bformTranslate ρd E' (spec.sel r)).bDepth ≤ D_all ∧
              (bformTranslate ρd E' (spec.sel r)).bSize ≤ S_all ∧
              (bformTranslate ρd E' (guardF r)).bDepth ≤ D_all ∧
              (bformTranslate ρd E' (guardF r)).bSize ≤ S_all ∧
              ((E' Y).getD (2 * m * W + d0) .bot).bDepth ≤ D_all ∧
              ((E' Y).getD (2 * m * W + d0) .bot).bSize ≤ S_all := by
            intro r d0 hd0
            have hsel := arithOnly_bDepth_bSize hBm2 (spec.sel r) (spec.sel_arith r) _ E'
              (hρd_le d0 hd0) hE'_bd.1
            have hgrd := arithOnly_bDepth_bSize hBm2 (guardF r) (hArithGuard r) _ E'
              (hρd_le d0 hd0) hE'_bd.1
            have hcell := bformEnvBounded_getD hE'_bd (Nat.mul_pos (Nat.pow_pos (by omega)) hS) Y (2 * m * W + d0)
            have htap_mem : max (bfvTapForm spec Y r).bformLogCoeff
                (max (spec.sel r).bformLogCoeff (guardF r).bformLogCoeff) ≤ cTapMax := hcTap_mem r
            have htap_d : max (bfvTapForm spec Y r).bformDepthConst
                (max (spec.sel r).bformDepthConst (guardF r).bformDepthConst) ≤ dTapMax := hdTap_mem r
            have htap_e : max (bfvTapForm spec Y r).bformSizeExp
                (max (spec.sel r).bformSizeExp (guardF r).bformSizeExp) ≤ eTapMax := heTap_mem r
            have hDm : ∀ c, c ≤ cTapMax → c * (Nat.log2 Bm + 1) ≤ cFml * (Nat.log2 B + 1) := fun c hc => by
              calc _ ≤ cTapMax * ((eM + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul hc hlog_Bm
                _ = (eM + 1) * cTapMax * (Nat.log2 B + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm cTapMax]
                _ ≤ cFml * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ hcFml_cTap
            have hS_pow : ∀ e, e ≤ eTapMax → Bm ^ e ≤ S_all := fun e he => by
              rw [show Bm ^ e = B ^ (eM * e) by dsimp only [Bm]; rw [← Nat.pow_mul]]
              exact Nat.le_trans (Nat.pow_le_pow_right (by omega)
                (by have := Nat.mul_le_mul_left eM he; dsimp only [eAll]; omega))
                (Nat.le_mul_of_pos_right _ hS)
            have _h1 := hDm (spec.sel r).bformLogCoeff
              (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) htap_mem))
            have _h2 := hDm (guardF r).bformLogCoeff
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) htap_mem))
            have hd1 : (spec.sel r).bformDepthConst ≤ dTapMax :=
              Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) htap_d)
            have hd2 : (guardF r).bformDepthConst ≤ dTapMax :=
              Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) htap_d)
            have he1 : (spec.sel r).bformSizeExp ≤ eTapMax :=
              Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) htap_e)
            have he2 : (guardF r).bformSizeExp ≤ eTapMax :=
              Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) htap_e)
            have hDa1 : (spec.sel r).bformLogCoeff * (Nat.log2 Bm + 1) +
                (spec.sel r).bformDepthConst ≤ D_all := by
              have := hdBase_dTap; dsimp only [D_all]; omega
            have hDa2 : (guardF r).bformLogCoeff * (Nat.log2 Bm + 1) +
                (guardF r).bformDepthConst ≤ D_all := by
              have := hdBase_dTap; dsimp only [D_all]; omega
            exact ⟨Nat.le_trans hsel.1 hDa1, Nat.le_trans hsel.2 (hS_pow _ he1),
              Nat.le_trans hgrd.1 hDa2, Nat.le_trans hgrd.2 (hS_pow _ he2),
              Nat.le_trans hcell.1 hD_E',
              Nat.le_trans hcell.2
                (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
                  (Nat.le_trans heSub_SB (Nat.le_add_right _ _))))⟩
          have hArith_d0 : ∀ (r : Fin 7) (d0 : Nat), d0 < 2 * W →
              let L0 := fun U => (E U).length
              let p := fun k => satArithOnly (updateEnv ρ' spec.dVar k) L0 (spec.sel r)
              DAGDerives d S_all
                ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (spec.sel r)).iff (if p d0 then .top else .bot)) ∧
              DAGDerives d S_all
                ((bformTranslate (updateEnv ρ' spec.dVar d0) E' (guardF r)).iff
                  (if (List.range d0).all (fun k => !p k) then .top else .bot)) := by
            intro r d0 hd0
            have hSel_eval : satArithOnly (updateEnv ρ' spec.dVar d0) (fun U => (E' U).length) (spec.sel r) =
                satArithOnly (updateEnv ρ' spec.dVar d0) (fun U => (E U).length) (spec.sel r) := by
              rw [hLenE']
              exact satArithOnly_updateStr_unused Y out.length (spec.sel r)
                (spec.sel_arith r) (hfresh_parts.2.2.2.2.2.2 r) _ _
            have hGuard_eval : satArithOnly (updateEnv ρ' spec.dVar d0) (fun U => (E' U).length) (guardF r) =
                (List.range d0).all (fun k =>
                  !satArithOnly (updateEnv ρ' spec.dVar k) (fun U => (E U).length) (spec.sel r)) := by
              dsimp only [guardF, bfvTapGuardF, satArithOnly]
              simp only [NumTerm.evalLen, updateEnv_same]
              congr 1; funext k
              rw [satArithOnly_substNum spec.dVar _ _ (spec.sel r) _ (spec.sel_arith r)]
              simp only [NumTerm.evalLen, updateEnv_same]
              have hcongr : satArithOnly (updateEnv (updateEnv (updateEnv ρ' spec.dVar d0)
                  (max (max spec.mVar (max spec.jVar spec.dVar))
                    (max spec.wTerm.maxVar (spec.sel r).maxVar) + 1) k) spec.dVar k)
                  (fun U => (E' U).length) (spec.sel r) =
                  satArithOnly (updateEnv ρ' spec.dVar k) (fun U => (E' U).length) (spec.sel r) := by
                refine satArithOnly_congr_env (spec.sel r) (spec.sel_arith r) _ _ _ fun z hz => ?_
                by_cases hzd : z = spec.dVar
                · subst hzd; simp [updateEnv]
                · simp [updateEnv, hzd]; intro _; omega
              rw [hcongr, hLenE', satArithOnly_updateStr_unused Y out.length (spec.sel r)
                (spec.sel_arith r) (hfresh_parts.2.2.2.2.2.2 r) _ _]
            have hDcA : cA * (Nat.log2 Bm + 1) ≤ cFml * (Nat.log2 B + 1) := by
              calc _ ≤ cA * ((eM + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlog_Bm
                _ = (eM + 1) * cA * (Nat.log2 B + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm cA]
                _ ≤ cFml * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ hcFml_cA
            have ⟨ha1, ha2⟩ := hArith r Bm d hBm2 (updateEnv ρ' spec.dVar d0) E' (hρd_le d0 hd0) hE'_bd.1
              (by dsimp only [D_all] at hD_out; omega)
            rw [hSel_eval] at ha1; rw [hGuard_eval] at ha2
            have hpow : Bm ^ eA_ar ≤ S_all := by
              rw [show Bm ^ eA_ar = B ^ (eM * eA_ar) by dsimp only [Bm]; rw [← Nat.pow_mul]]
              exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by dsimp only [eAll]; omega))
                (Nat.le_mul_of_pos_right _ hS)
            exact ⟨ha1.mono (Nat.le_refl d) hpow, ha2.mono (Nat.le_refl d) hpow⟩
          exact bfv_tap_iff spec Y hB hS h2W_le (Nat.le_add_right eAll cDAGRulePow) rfl rfl
            hD_all_tap hD_all80 hlog_2W hm_ρ' hW_d0 child hchild_get hArith_d0 hItem_bd
        -- Combine the 10 inputs of `bfvGateSchema` via `bfv_b2_true_branch`:
        have htapF_bd : ∀ r : Fin 7, (tapF r).bDepth ≤ D_all ∧ (tapF r).bSize ≤ S_all := by
          intro r; dsimp only [tapF]
          cases hf : (List.range (2 * W)).find? _ with
          | none => exact ⟨Nat.zero_le _, hSall_pos⟩
          | some d0 =>
              have ⟨hd0, _, _⟩ := find?_range_iff.mp hf
              dsimp only
              rw [← hchild_get d0 hd0]
              have hc := bformEnvBounded_getD hE'_bd (Nat.mul_pos (Nat.pow_pos (by omega)) hS) Y (2 * m * W + d0)
              exact ⟨Nat.le_trans hc.1 hD_E',
                Nat.le_trans hc.2
                  (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eAll]; omega)))⟩
        have h130_tap : 130 * B ^ eAll ≤ B ^ eTap := by
          have h2 : 130 ≤ B ^ (cDAGRulePow + (2 * eM + 16)) := bfv_cDAGRule_130_le (e := 2 * eM + 16) hB
          dsimp only [eTap, eTerm]
          have := pow_mul_factor_le hB (Nat.le_refl eAll) h2
          rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
        have hNode_gate : bformTranslate ρ' E' (bfvNodeForm spec Y) =
            bformBfvGate (bformTranslate ρ' E' spec.g0) (bformTranslate ρ' E' spec.g1)
              (bformTranslate ρ' E' spec.g2)
              (bformTranslate ρ' E' (bfvTapForm spec Y 0))
              (bformTranslate ρ' E' (bfvTapForm spec Y 1))
              (bformTranslate ρ' E' (bfvTapForm spec Y 2))
              (bformTranslate ρ' E' (bfvTapForm spec Y 3))
              (bformTranslate ρ' E' (bfvTapForm spec Y 4))
              (bformTranslate ρ' E' (bfvTapForm spec Y 5))
              (bformTranslate ρ' E' (bfvTapForm spec Y 6)) := by
          dsimp only [bfvNodeForm]; rw [bformTranslate_bfvGateForm]
        exact bfv_b2_true_branch hB hS hY_gate hNode_gate
          hg0_bd.2.1 hg0_bd.2.2 hg1_bd.2.1 hg1_bd.2.2 hg2_bd.2.1 hg2_bd.2.2
          htapF_bd hTap_bd (Nat.le_trans hY_bd.1 (Nat.le_add_right _ _)) hNode_bd.1
          (Nat.le_trans hY_bd.2 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
            (Nat.le_add_right eAll cBFVGatePow))))
          hNode_sz_pow hGatePow (by dsimp only [eTap, eTerm]; omega) h130_tap
          hD_all60 hD_all_gate hD_all_s0 hTap_iff
      · have hbf : (decide (0 < m) && decide (m < a)) = false := by
          cases h1 : decide (0 < m) <;> cases h2 : decide (m < a) <;>
            (first | rfl | exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hint)
        refine (dag_s0_imp_and_false (decide (0 < m)) (decide (m < a)) hbf _ (by
          have hY_d : ((E' Y).getD (m * W + j) .bot).bDepth ≤ D_all + bfvGateSchema.bDepthPad :=
            Nat.le_trans hY_bd.1 (Nat.le_add_right _ _)
          have hN_d : (bformTranslate ρ' E' (bfvNodeForm spec Y)).bDepth ≤ D_all + bfvGateSchema.bDepthPad :=
            hNode_bd.1
          simp only [BForm.bDepth]
          generalize ((E' Y).getD (m * W + j) .bot).bDepth = dy at hY_d
          generalize (bformTranslate ρ' E' (bfvNodeForm spec Y)).bDepth = dn at hN_d
          have hlt : max (max (dy + 1) dn + 1) (max (dn + 1) dy + 1) + 1 + 60 ≤
              D_all + bfvGateSchema.bDepthPad + 80 := by omega
          exact Nat.le_trans hlt hD_all_s0)).mono (Nat.le_refl d) ?_
        let X := B ^ (eAll + cBFVGatePow) * S
        have hpos' : 1 ≤ X := Nat.mul_pos (Nat.pow_pos (by omega)) hS
        have hY_le : ((E' Y).getD (m * W + j) .bot).bSize ≤ X :=
          Nat.le_trans hY_bd.2 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
            (Nat.le_add_right eAll cBFVGatePow)))
        have hN_le : (bformTranslate ρ' E' (bfvNodeForm spec Y)).bSize ≤ X := hNode_sz_pow
        have hBsz : (BForm.and (.or (.neg ((E' Y).getD (m * W + j) .bot)) (bformTranslate ρ' E' (bfvNodeForm spec Y)))
            (.or (.neg (bformTranslate ρ' E' (bfvNodeForm spec Y))) ((E' Y).getD (m * W + j) .bot))).bSize ≤
            10 * X := by
          simp only [BForm.bSize]
          generalize ((E' Y).getD (m * W + j) .bot).bSize = ay at hY_le
          generalize (bformTranslate ρ' E' (bfvNodeForm spec Y)).bSize = an at hN_le
          omega
        have he_sub : eAll + cBFVGatePow + cDAGRulePow ≤ eTap + cDAGRulePow + 2 * cBFVGatePow + 4 := by
          dsimp only [eTap, eTerm]; omega
        calc _ ≤ cDAGRule * (10 * X) := Nat.mul_le_mul_left _ hBsz
          _ = 10 * cDAGRule * X := by ac_rfl
          _ ≤ B ^ cDAGRulePow * X := Nat.mul_le_mul_right _ (bfv_cDAGRule_10_le hB)
          _ = B ^ (eAll + cBFVGatePow + cDAGRulePow) * S := by
              dsimp only [X]; rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm cDAGRulePow]
          _ ≤ B ^ (eTap + cDAGRulePow + 2 * cBFVGatePow + 4) * S :=
              Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) he_sub)
    -- Combine Branch 1 & Branch 2 with `dag_andI`:
    have hb1_D : b1Form.bDepth ≤ D_all + 8 := by
      dsimp only [b1Form, SigmaB0Form.imp, SigmaB0Form.iff, bformTranslate]
      rw [hidx_eval]
      have hiteD : ∀ b : Bool, (if b = true then BForm.top else BForm.bot).bDepth = 0 := fun b => by
        cases b <;> rfl
      simp only [BForm.bDepth, hiteD]
      have hD1 := hY_bd.1; have hD2 := hleaf_bd.2.1
      generalize ((E' Y).getD (m * W + j) BForm.bot).bDepth = dy at hD1
      generalize (bformTranslate ρ' E' spec.leaf).bDepth = dl at hD2
      omega
    have hb2_D : b2Form.bDepth ≤ D_all + bfvGateSchema.bDepthPad + 9 := by
      dsimp only [b2Form, SigmaB0Form.imp, SigmaB0Form.iff, bformTranslate]
      rw [hidx_eval]
      have hiteD : ∀ b : Bool, (if b = true then BForm.top else BForm.bot).bDepth = 0 := fun b => by
        cases b <;> rfl
      simp only [BForm.bDepth, hiteD]
      have hD1 := hY_bd.1; have hD2 := hNode_bd.1
      generalize ((E' Y).getD (m * W + j) BForm.bot).bDepth = dy at hD1
      generalize (bformTranslate ρ' E' (bfvNodeForm spec Y)).bDepth = dn at hD2
      omega
    have hb1_S : b1Form.bSize ≤ 14 * S_all := by
      dsimp only [b1Form, SigmaB0Form.imp, SigmaB0Form.iff, bformTranslate]
      rw [hidx_eval]
      have hiteS : ∀ b : Bool, (if b = true then BForm.top else BForm.bot).bSize = 1 := fun b => by
        cases b <;> rfl
      simp only [BForm.bSize, hiteS]
      have hS1 := hY_bd.2; have hS2 := hleaf_bd.2.2; have hSp := hSall_pos
      generalize ((E' Y).getD (m * W + j) BForm.bot).bSize = sy at hS1
      generalize (bformTranslate ρ' E' spec.leaf).bSize = sl at hS2
      omega
    have hb2_S : b2Form.bSize ≤ 14 * (B ^ (eAll + cBFVGatePow) * S) := by
      dsimp only [b2Form, SigmaB0Form.imp, SigmaB0Form.iff, bformTranslate]
      rw [hidx_eval]
      have hiteS : ∀ b : Bool, (if b = true then BForm.top else BForm.bot).bSize = 1 := fun b => by
        cases b <;> rfl
      have hY_le : ((E' Y).getD (m * W + j) .bot).bSize ≤ B ^ (eAll + cBFVGatePow) * S :=
        Nat.le_trans hY_bd.2 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (Nat.le_add_right eAll cBFVGatePow)))
      have hpos' : 1 ≤ B ^ (eAll + cBFVGatePow) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      simp only [BForm.bSize, hiteS]
      have hN_le := hNode_sz_pow
      generalize ((E' Y).getD (m * W + j) BForm.bot).bSize = sy at hY_le
      generalize (bformTranslate ρ' E' (bfvNodeForm spec Y)).bSize = sn at hN_le
      generalize B ^ (eAll + cBFVGatePow) * S = SX at hY_le hN_le hpos' ⊢
      omega
    have hbody_eq : bformTranslate ρ' E' bodyForm = BForm.and b1Form b2Form := rfl
    dsimp only
    rw [hbody_eq]
    refine ⟨?_, by simp only [BForm.bDepth]; omega, ?_⟩
    · refine (dag_andI hB1 hB2 (by omega)).mono (Nat.le_refl d) ?_
      let P := B ^ (eTap + cDAGRulePow + 2 * cBFVGatePow + 4) * S
      have hB1_le : B ^ (eAll + cDAGRulePow) * S ≤ P :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eTap, eTerm]; omega))
      have hS_le : 14 * S_all ≤ 14 * P :=
        Nat.mul_le_mul_left 14 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (by dsimp only [eTap, eTerm]; omega)))
      have hS2_le : 14 * (B ^ (eAll + cBFVGatePow) * S) ≤ 14 * P :=
        Nat.mul_le_mul_left 14 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (by dsimp only [eTap, eTerm]; omega)))
      have h16P : 4096 * P ≤ B ^ eCell * S := by
        have h4 := pow4_ge_16 hB
        have h8 : 256 ≤ B ^ 8 := by have := Nat.mul_le_mul h4 h4; rw [← Nat.pow_add] at this; exact this
        have h12 : 4096 ≤ B ^ 12 := by have := Nat.mul_le_mul h8 h4; rw [← Nat.pow_add] at this; exact this
        dsimp only [P]
        rw [show eCell = (eTap + cDAGRulePow + 2 * cBFVGatePow + 4) + 12 by
          simp only [eCell, Nat.add_assoc]]
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) h12)
      have hPpos : 1 ≤ P := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h30 : 30 * (b1Form.bSize + b2Form.bSize) + 20 ≤ 1000 * P := by omega
      omega
    · have hS1_le : S_all ≤ B ^ (eAll + cBFVGatePow) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
      have hpos' : 1 ≤ B ^ (eAll + cBFVGatePow) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h32 : 32 ≤ B ^ 5 := by
        have h4 := pow4_ge_16 hB
        have := Nat.mul_le_mul h4 hB
        rwa [← Nat.pow_succ] at this
      have h32m : 32 * (B ^ (eAll + cBFVGatePow) * S) ≤ B ^ (eAll + cBFVGatePow + 5) * S := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right S (pow_mul_factor_le hB (Nat.le_refl _) h32)
      simp only [BForm.bSize]; omega
  -- Outer assembly: two nested `dag_bBigAnd_top_intro` applications over `j < W` and `m < 2 * a`.
  dsimp only [bfvForm, bformTranslate]
  have h2a_eq : (NumTerm.add spec.aTerm spec.aTerm).evalLen ρ (fun U => (E' U).length) = 2 * a := by
    simp only [NumTerm.evalLen, ha_E']; omega
  rw [h2a_eq]
  let rows := (List.range (2 * a)).map fun m =>
    let ρm := updateEnv ρ spec.mVar m
    bBigAnd ((List.range (spec.wTerm.evalLen ρm (fun U => (E' U).length))).map fun j =>
      bformTranslate (updateEnv ρm spec.jVar j) E' bodyForm)
  have hrows_len : rows.length = 2 * a := by simp [rows]
  have hW_m : ∀ m, spec.wTerm.evalLen (updateEnv ρ spec.mVar m) (fun U => (E' U).length) = W := by
    intro m; rw [← hW_E']
    refine evalLen_congr_maxVar _ _ _ spec.wTerm fun z hz => ?_
    have hz' : z < spec.mVar := lt_of_le_of_lt hz (lt_of_lt_of_le spec.wTerm_fresh (Nat.min_le_left _ _))
    simp [updateEnv, Nat.ne_of_lt hz']
  have hRow : ∀ m < 2 * a,
      DAGDerives d (B ^ eRow * S) (rows.getD m .top) ∧
      (rows.getD m .top).bDepth ≤ D_all + bfvGateSchema.bDepthPad + 10 + Nat.log2 W + 1 ∧
      (rows.getD m .top).bSize ≤ B ^ (eAll + cBFVGatePow + eM + 8) * S := by
    intro m hm
    let row := (List.range W).map fun j =>
      bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E' bodyForm
    have hrow_len : row.length = W := by simp [row]
    have hget : rows.getD m .top = bBigAnd row := by
      dsimp only [rows]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm,
        Option.map_some, Option.getD_some, hW_m m]
    rw [hget]
    have hrow_D : bMaxDepth row ≤ D_all + bfvGateSchema.bDepthPad + 10 := by
      rw [bMaxDepth_le_iff]; intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      exact (hCell m j hm (List.mem_range.mp hj)).2.1
    have hrow_S : bSumSize row ≤ Bm * (B ^ (eAll + cBFVGatePow + 5) * S) := by
      have h := bSumSize_le_length_mul (B ^ (eAll + cBFVGatePow + 5) * S) row (fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        exact (hCell m j hm (List.mem_range.mp hj)).2.2)
      rw [hrow_len] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ hW_Bm)
    have hpt_row : ∀ j < row.length, DAGDerives d (B ^ eCell * S) (row.getD j .top) := by
      intro j hj
      have hjlt : j < W := by rw [hrow_len] at hj; exact hj
      dsimp only [row]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjlt,
        Option.map_some, Option.getD_some]
      exact (hCell m j hm hjlt).1
    refine ⟨(dag_bBigAnd_top_intro row hpt_row (by rw [hrow_len]; omega)).mono (Nat.le_refl d) ?_,
      Nat.le_trans (bDepth_bBigAnd_le row _ (bMaxDepth_le_iff.mp hrow_D)) (by rw [hrow_len]; omega), ?_⟩
    · rw [hrow_len]
      exact bfv_list_intro_sz hB hS hW_Bm hrow_S (by dsimp only [eCell, eTap, eTerm]; omega)
    · have hb := bSize_bBigAnd_le row
      have hpos' : 1 ≤ Bm * (B ^ (eAll + cBFVGatePow + 5) * S) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
      have h1 : 2 * bSumSize row + 1 ≤ 4 * (Bm * (B ^ (eAll + cBFVGatePow + 5) * S)) := by omega
      have h2 : 4 * (Bm * (B ^ (eAll + cBFVGatePow + 5) * S)) ≤ B ^ (eAll + cBFVGatePow + eM + 8) * S := by
        have h3_le : 4 ≤ B ^ 3 := by
          have h2_le : 4 ≤ B ^ 2 := by simpa using Nat.pow_le_pow_left hB 2
          calc 4 ≤ 4 * 2 := by decide
            _ ≤ B ^ 2 * B := Nat.mul_le_mul h2_le hB
            _ = B ^ 3 := by rw [← Nat.pow_succ]
        calc _ = 4 * B ^ (eAll + cBFVGatePow + eM + 5) * S := by
              dsimp only [Bm]
              rw [← Nat.mul_assoc (B ^ eM) (B ^ (eAll + cBFVGatePow + 5)) S, ← Nat.pow_add, ← Nat.mul_assoc,
                show eM + (eAll + cBFVGatePow + 5) = eAll + cBFVGatePow + eM + 5 by omega]
          _ ≤ B ^ 3 * B ^ (eAll + cBFVGatePow + eM + 5) * S :=
              Nat.mul_le_mul_right S (Nat.mul_le_mul_right _ h3_le)
          _ = B ^ (eAll + cBFVGatePow + eM + 8) * S := by
              rw [← Nat.pow_add, Nat.add_comm 3, Nat.add_assoc]
      exact Nat.le_trans hb (Nat.le_trans h1 h2)
  have hrows_D : bMaxDepth rows ≤ D_all + bfvGateSchema.bDepthPad + 10 + Nat.log2 W + 1 := by
    rw [bMaxDepth_le_iff]; intro g hg
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    have hmlt : m < 2 * a := List.mem_range.mp hm
    have hget : rows.getD m .top = bBigAnd ((List.range (spec.wTerm.evalLen (updateEnv ρ spec.mVar m)
        (fun U => (E' U).length))).map fun j =>
        bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E' bodyForm) := by
      dsimp only [rows]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmlt,
        Option.map_some, Option.getD_some]
    rw [← hget]; exact (hRow m hmlt).2.1
  have hrows_S : bSumSize rows ≤ Bm * (B ^ (eAll + cBFVGatePow + eM + 8) * S) := by
    have h := bSumSize_le_length_mul (B ^ (eAll + cBFVGatePow + eM + 8) * S) rows (fun g hg => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
      have hmlt : m < 2 * a := List.mem_range.mp hm
      have hget : rows.getD m .top = bBigAnd ((List.range (spec.wTerm.evalLen (updateEnv ρ spec.mVar m)
          (fun U => (E' U).length))).map fun j =>
          bformTranslate (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) E' bodyForm) := by
        dsimp only [rows]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmlt,
          Option.map_some, Option.getD_some]
      rw [← hget]; exact (hRow m hmlt).2.2)
    rw [hrows_len] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ h2a_le)
  have hD_rows : bMaxDepth rows + Nat.log2 rows.length + 45 ≤ d := by
    rw [hrows_len]
    have h1 : bMaxDepth rows + Nat.log2 (2 * a) + 45 ≤
        (D_all + bfvGateSchema.bDepthPad + 10 + Nat.log2 W + 1) + Nat.log2 (2 * a) + 45 :=
      Nat.add_le_add_right (Nat.add_le_add_right hrows_D _) 45
    have h2 : D_all + bfvGateSchema.bDepthPad + 10 + Nat.log2 W + 1 + Nat.log2 (2 * a) + 45 ≤
        D_all + 2 * eM * (Nat.log2 B + 1) + bfvGateSchema.bDepthPad + 200 := by
      have := hlog_W; have := hlog_2a; have := h2eM
      clear hrows_D hrows_S hRow
      omega
    exact Nat.le_trans h1 (Nat.le_trans h2 hD_out)
  have heRow_le : eAll + cBFVGatePow + eM + 8 ≤ eRow := by
    dsimp only [eRow, eCell, eTap, eTerm]; omega
  exact (dag_bBigAnd_top_intro rows (fun m hm => (hRow m (by rw [hrows_len] at hm; exact hm)).1)
    hD_rows).mono (Nat.le_refl d)
    (by rw [hrows_len]; exact bfv_list_intro_sz hB hS h2a_le hrows_S heRow_le)

end PNP.VNC1ToFregeTranslation

