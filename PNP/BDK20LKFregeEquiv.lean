/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDK20ExtendedBPCore
import PNP.BDK20Depth1LKSimTheorem
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Polynomial Equivalence Between Unrestricted Gentzen `LK` and Live DAG Frege

This module establishes the bidirectional polynomial simulation between the unrestricted Gentzen
sequent calculus `lkCNFSystem` (`PNP.BDK20Depth1LKSimTheorem`) and live DAG Frege
`dagFregeCNFSystem` (`PNP.FregeTreeAndLogDepthEquiv`), together with general simulation composition
lemmas (`psimulates_trans`, `qpsimulates_of_psim_qpsim`, `qpsimulates_of_qpsim_psim`) and reusable
`TreeBDKLK` / `LKBuf` proof-construction combinators used in `PNP.BDK20ExtendedBPFregeSimulationTheorem`.

## Main Results

- `psimulates_trans`, `qpsimulates_of_psim_qpsim`, `qpsimulates_of_qpsim_psim`:
  Closure of polynomial and quasipolynomial simulations under composition.
- `lk_p_simulates_dagFrege : PSimulates lkCNFSystem dagFregeCNFSystem`:
  Polynomial-size translation of live DAG Frege proofs into unrestricted `BDKSepLKProof`.
- `dagFrege_p_simulates_lk : PSimulates dagFregeCNFSystem lkCNFSystem`:
  Polynomial-size translation of unrestricted `BDKSepLKProof` into live `DAGFregeProof`.
-/

set_option autoImplicit false

namespace PNP.BDK20LKFregeEquiv

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates length_lt_cnfSize)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono)
open PNP.KrajicekRLogWPHPUpperBounds (QPSimulates qpsimulates_of_psimulates)
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20Depth1LKSimTheorem
open PNP.BDK20ExtendedBPCore

/-! ## Section 2: Simulation Composition & `LK ≡_p DAGFrege` Bridge -/

/-- Transitivity of polynomial simulation (`PSimulates`). -/
theorem psimulates_trans {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : PSimulates T U) : PSimulates S U := by
  obtain ⟨c₁, k₁, h1⟩ := hST
  obtain ⟨c₂, k₂, h2⟩ := hTU
  refine ⟨c₁ * (c₂ + 1) ^ k₁, (k₂ + 1) * k₁, fun {n cnf} π => ?_⟩
  obtain ⟨p1, hp1⟩ := h2 π
  obtain ⟨p2, hp2⟩ := h1 p1
  refine ⟨p2, ?_⟩
  set Z := U.size π + cnfSize cnf + n + 2
  have hZpos : 1 ≤ Z := by dsimp [Z]; omega
  have hZpow : Z ≤ Z ^ (k₂ + 1) := by
    calc Z = Z ^ 1 := (Nat.pow_one Z).symm
      _ ≤ Z ^ (k₂ + 1) := Nat.pow_le_pow_right hZpos (by omega)
  have hZk2 : Z ^ k₂ ≤ Z ^ (k₂ + 1) := Nat.pow_le_pow_right hZpos (by omega)
  have hsum : T.size p1 + cnfSize cnf + n + 2 ≤ (c₂ + 1) * Z ^ (k₂ + 1) := by
    have hc : c₂ * Z ^ k₂ ≤ c₂ * Z ^ (k₂ + 1) := Nat.mul_le_mul_left c₂ hZk2
    have hr : (c₂ + 1) * Z ^ (k₂ + 1) = c₂ * Z ^ (k₂ + 1) + Z ^ (k₂ + 1) := by ring
    omega
  calc S.size p2 ≤ c₁ * (T.size p1 + cnfSize cnf + n + 2) ^ k₁ := hp2
    _ ≤ c₁ * ((c₂ + 1) * Z ^ (k₂ + 1)) ^ k₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hsum k₁)
    _ = c₁ * (c₂ + 1) ^ k₁ * Z ^ ((k₂ + 1) * k₁) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- Left composition of polynomial and quasipolynomial simulation:
`PSimulates S T → QPSimulates T U → QPSimulates S U`. -/
theorem qpsimulates_of_psim_qpsim {S T U : CNFProofSystem}
    (hST : PSimulates S T) (hTU : QPSimulates T U) : QPSimulates S U := by
  obtain ⟨c₁, k₁, h1⟩ := hST
  obtain ⟨C₂, A₂, deg, hdeg, h2⟩ := hTU
  refine ⟨c₁ * (C₂ + 1) ^ k₁, k₁ * (A₂ + 1), deg, hdeg, fun {n cnf} π => ?_⟩
  obtain ⟨p1, hp1⟩ := h2 π
  obtain ⟨p2, hp2⟩ := h1 p1
  refine ⟨p2, ?_⟩
  set Z := U.size π + cnfSize cnf + n + 2
  set L := ceilLog2 Z + 2
  have hZle : Z ≤ 2 ^ (L ^ deg) := by
    have h1' : Z ≤ 2 ^ ceilLog2 Z := le_two_pow_ceilLog2 Z (by dsimp [Z]; omega)
    have h2' : ceilLog2 Z ≤ L ^ deg := by
      have : L ≤ L ^ deg := by
        calc L = L ^ 1 := (Nat.pow_one L).symm
          _ ≤ L ^ deg := Nat.pow_le_pow_right (by dsimp [L]; omega) hdeg
      dsimp [L] at this ⊢; omega
    exact Nat.le_trans h1' (Nat.pow_le_pow_right (by omega) h2')
  have hE1 : 2 ^ (A₂ * L ^ deg) ≤ 2 ^ ((A₂ + 1) * L ^ deg) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hE2 : 2 ^ (L ^ deg) ≤ 2 ^ ((A₂ + 1) * L ^ deg) :=
    Nat.pow_le_pow_right (by omega) (by have := Nat.le_mul_of_pos_left (L ^ deg) (by omega : 0 < A₂ + 1); exact this)
  have hsum : T.size p1 + cnfSize cnf + n + 2 ≤ (C₂ + 1) * 2 ^ ((A₂ + 1) * L ^ deg) := by
    have hc := Nat.mul_le_mul_left C₂ hE1
    have hr : (C₂ + 1) * 2 ^ ((A₂ + 1) * L ^ deg) =
        C₂ * 2 ^ ((A₂ + 1) * L ^ deg) + 2 ^ ((A₂ + 1) * L ^ deg) := by ring
    omega
  calc S.size p2 ≤ c₁ * (T.size p1 + cnfSize cnf + n + 2) ^ k₁ := hp2
    _ ≤ c₁ * ((C₂ + 1) * 2 ^ ((A₂ + 1) * L ^ deg)) ^ k₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hsum k₁)
    _ = c₁ * (C₂ + 1) ^ k₁ * 2 ^ (k₁ * (A₂ + 1) * L ^ deg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]; congr 2; ring

/-- Right composition of quasipolynomial and polynomial simulation:
`QPSimulates S T → PSimulates T U → QPSimulates S U`. -/
theorem qpsimulates_of_qpsim_psim {S T U : CNFProofSystem}
    (hST : QPSimulates S T) (hTU : PSimulates T U) : QPSimulates S U := by
  obtain ⟨C₁, A₁, deg, hdeg, h1⟩ := hST
  obtain ⟨c₂, k₂, h2⟩ := hTU
  let B := c₂ + k₂ + 4
  refine ⟨C₁, A₁ * B ^ deg, deg, hdeg, fun {n cnf} π => ?_⟩
  obtain ⟨p1, hp1⟩ := h2 π
  obtain ⟨p2, hp2⟩ := h1 p1
  refine ⟨p2, Nat.le_trans hp2 (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) ?_))⟩
  set Z := U.size π + cnfSize cnf + n + 2
  set L := ceilLog2 Z + 2
  set Z₁ := T.size p1 + cnfSize cnf + n + 2
  have hZle : Z ≤ 2 ^ ceilLog2 Z := le_two_pow_ceilLog2 Z (by dsimp [Z]; omega)
  have hZ1 : Z₁ ≤ (c₂ + 1) * Z ^ (k₂ + 1) := by
    have hZpos : 1 ≤ Z := by dsimp [Z]; omega
    have h1' : Z ≤ Z ^ (k₂ + 1) := by
      calc Z = Z ^ 1 := (Nat.pow_one Z).symm
        _ ≤ Z ^ (k₂ + 1) := Nat.pow_le_pow_right hZpos (by omega)
    have h2' : Z ^ k₂ ≤ Z ^ (k₂ + 1) := Nat.pow_le_pow_right hZpos (by omega)
    have hc := Nat.mul_le_mul_left c₂ h2'
    have hr : (c₂ + 1) * Z ^ (k₂ + 1) = c₂ * Z ^ (k₂ + 1) + Z ^ (k₂ + 1) := by ring
    dsimp [Z₁]; omega
  have hc2pow : c₂ + 1 ≤ 2 ^ (c₂ + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hZpow : Z ^ (k₂ + 1) ≤ 2 ^ (ceilLog2 Z * (k₂ + 1)) := by
    calc Z ^ (k₂ + 1) ≤ (2 ^ ceilLog2 Z) ^ (k₂ + 1) := Nat.pow_le_pow_left hZle _
      _ = 2 ^ (ceilLog2 Z * (k₂ + 1)) := (Nat.pow_mul 2 _ _).symm
  have hZ1pow : Z₁ ≤ 2 ^ ((c₂ + 1) + ceilLog2 Z * (k₂ + 1)) := by
    rw [Nat.pow_add]; exact Nat.le_trans hZ1 (Nat.mul_le_mul hc2pow hZpow)
  have hceil : ceilLog2 Z₁ ≤ (c₂ + 1) + ceilLog2 Z * (k₂ + 1) := by
    have hmono := ceilLog2_mono Z₁ (2 ^ ((c₂ + 1) + ceilLog2 Z * (k₂ + 1))) hZ1pow
    have hpow : ∀ m, ceilLog2 (2 ^ m) ≤ m := by
      intro m; induction m with
      | zero => simp [ceilLog2]
      | succ k ihk =>
          have hpos : 2 ≤ 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
          have heq : 2 ^ (k + 1) = (2 ^ (k + 1) - 2) + 2 := by omega
          rw [heq, ceilLog2]
          have hdiv : (2 ^ (k + 1) - 2 + 3) / 2 = 2 ^ k := by
            rw [Nat.pow_succ]; omega
          rw [hdiv]; omega
    exact Nat.le_trans hmono (hpow _)
  have hL1 : ceilLog2 Z₁ + 2 ≤ B * L := by
    have h1' : ceilLog2 Z * (k₂ + 1) ≤ L * (k₂ + 1) := Nat.mul_le_mul_right _ (by dsimp [L]; omega)
    have h2' : c₂ + 3 ≤ (c₂ + 3) * L := Nat.le_mul_of_pos_right _ (by dsimp [L]; omega)
    have hr : B * L = (c₂ + 3) * L + L * (k₂ + 1) := by dsimp [B]; ring
    omega
  calc A₁ * (ceilLog2 Z₁ + 2) ^ deg ≤ A₁ * (B * L) ^ deg :=
      Nat.mul_le_mul_left A₁ (Nat.pow_le_pow_left hL1 deg)
    _ = A₁ * B ^ deg * L ^ deg := by rw [Nat.mul_pow, Nat.mul_assoc]

/-! ### Part 2A: `LK` Polynomially Simulates `DAGFrege` (`lk_p_simulates_dagFrege`) -/

/-- Translate a `BForm` into a `BDKLKForm n` using De Morgan negation and `φ → ψ := ¬φ ∨ ψ`. -/
def bformToLK (n : Nat) : BForm → BDKLKForm n
  | .var k => if h : k < n then .atom ⟨⟨k, h⟩, true⟩ else .const false
  | .bot => .const false
  | .top => .const true
  | .neg φ => (bformToLK n φ).neg
  | .and φ ψ => .and (bformToLK n φ) (bformToLK n ψ)
  | .or φ ψ => .or (bformToLK n φ) (bformToLK n ψ)
  | .imp φ ψ => .or (bformToLK n φ).neg (bformToLK n ψ)

/-- Linear size bound `(bformToLK n φ).size ≤ φ.bSize`. -/
theorem bformToLK_size_le (n : Nat) : ∀ φ : BForm, (bformToLK n φ).size ≤ φ.bSize
  | .var k => by dsimp only [bformToLK]; split <;> simp [BDKLKForm.size, BForm.bSize]
  | .bot | .top => by simp [bformToLK, BDKLKForm.size, BForm.bSize]
  | .neg φ => by
      have := bformToLK_size_le n φ
      simp only [bformToLK, BDKLKForm.size_neg, BForm.bSize]; omega
  | .and φ ψ | .or φ ψ => by
      have := bformToLK_size_le n φ; have := bformToLK_size_le n ψ
      simp only [bformToLK, BDKLKForm.size, BForm.bSize]; omega
  | .imp φ ψ => by
      have := bformToLK_size_le n φ; have := bformToLK_size_le n ψ
      simp only [bformToLK, BDKLKForm.size, BDKLKForm.size_neg, BForm.bSize]; omega

/-- `bformToLK` maps `litToBForm l` identically to `.atom l`. -/
theorem bformToLK_litToBForm {n : Nat} (l : Lit n) : bformToLK n (litToBForm l) = .atom l := by
  cases l with | mk v s =>
  cases s <;> simp [litToBForm, bformToLK, v.isLt, BDKLKForm.neg, negLit]

private theorem bdkLKForm_neg_neg {n : Nat} : ∀ A : BDKLKForm n, A.neg.neg = A
  | .const b => by cases b <;> rfl
  | .atom p => by simp [BDKLKForm.neg, negLit]
  | .and A B => by simp [BDKLKForm.neg, bdkLKForm_neg_neg A, bdkLKForm_neg_neg B]
  | .or A B => by simp [BDKLKForm.neg, bdkLKForm_neg_neg A, bdkLKForm_neg_neg B]

private theorem treeLK_bin_arith {a b g d sA sB : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : sA ≤ 3 * a * (2 * a + (b + g) + d + 2))
    (hB : sB ≤ 3 * b * (2 * b + (a + g) + d + 2)) :
    (sA + (a + (a + b + 1) + g + d + 1)) + (sB + (b + (a + b + 1) + g + d + 1)) +
      ((a + b + 1) + (a + b + 1) + g + d + 1) ≤
      3 * (a + b + 1) * (2 * (a + b + 1) + g + d + 2) := by
  nlinarith

/-- Cut-free `TreeBDKLK` derivation of excluded middle `Γ ⟹ A, A.neg, Δ`. -/
def treeLK_em {n : Nat} : BDKLKForm n → List (BDKLKForm n) → List (BDKLKForm n) → TreeBDKLK n
  | .const false, Γ, Δ => .axTrue ⟨Γ, .const false :: .const true :: Δ⟩
  | .const true, Γ, Δ => .axTrue ⟨Γ, .const true :: .const false :: Δ⟩
  | .atom p, Γ, Δ => .axEM p ⟨Γ, .atom p :: .atom (negLit p) :: Δ⟩
  | .and A B, Γ, Δ =>
      .andR (.orR (treeLK_em A Γ (B.neg :: Δ)) A.neg B.neg ⟨Γ, A :: .or A.neg B.neg :: Δ⟩)
            (.orR (treeLK_em B Γ (A.neg :: Δ)) A.neg B.neg ⟨Γ, B :: .or A.neg B.neg :: Δ⟩)
            A B ⟨Γ, .and A B :: .or A.neg B.neg :: Δ⟩
  | .or A B, Γ, Δ =>
      .andR (.orR (treeLK_em A Γ (B :: Δ)) A B ⟨Γ, .or A B :: A.neg :: Δ⟩)
            (.orR (treeLK_em B Γ (A :: Δ)) A B ⟨Γ, .or A B :: B.neg :: Δ⟩)
            A.neg B.neg ⟨Γ, .or A B :: .and A.neg B.neg :: Δ⟩

/-- Validity, sequent, and quadratic size bound for `treeLK_em`. -/
theorem treeLK_em_spec {n : Nat} :
    ∀ (A : BDKLKForm n) (Γ Δ : List (BDKLKForm n)),
      (treeLK_em A Γ Δ).isValid = true ∧ (treeLK_em A Γ Δ).sequent = ⟨Γ, A :: A.neg :: Δ⟩ ∧
      (treeLK_em A Γ Δ).size ≤ 3 * A.size * (2 * A.size + (Γ.map BDKLKForm.size).sum +
        (Δ.map BDKLKForm.size).sum + 2) := by
  intro A; induction A with
  | const b =>
      intro Γ Δ; cases b <;> exact ⟨by simp [treeLK_em, TreeBDKLK.isValid], rfl, by
        simp [treeLK_em, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]; omega⟩
  | atom p =>
      intro Γ Δ; exact ⟨by simp [treeLK_em, TreeBDKLK.isValid], rfl, by
        simp [treeLK_em, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]; omega⟩
  | and A B ihA ihB =>
      intro Γ Δ; obtain ⟨hvA, hsA, hzA⟩ := ihA Γ (B.neg :: Δ); obtain ⟨hvB, hsB, hzB⟩ := ihB Γ (A.neg :: Δ)
      refine ⟨TreeBDKLK.isValid_andR
        (TreeBDKLK.isValid_orR hvA (by simp) (by rw [hsA]; exact fun _ h => h)
          (by rw [hsA]; intro Y hY; simp only [List.mem_cons] at hY ⊢; tauto))
        (TreeBDKLK.isValid_orR hvB (by simp) (by rw [hsB]; exact fun _ h => h)
          (by rw [hsB]; intro Y hY; simp only [List.mem_cons] at hY ⊢; tauto))
        List.mem_cons_self (fun _ h => h) (fun Y hY => by simp only [TreeBDKLK.sequent, List.mem_cons] at hY ⊢; tauto)
        (fun _ h => h) (fun Y hY => by simp only [TreeBDKLK.sequent, List.mem_cons] at hY ⊢; tauto), rfl, ?_⟩
      simp only [treeLK_em, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size,
        BDKLKForm.size_neg] at hzA hzB ⊢
      have := A.size_pos; have := B.size_pos; nlinarith
  | or A B ihA ihB =>
      intro Γ Δ; obtain ⟨hvA, hsA, hzA⟩ := ihA Γ (B :: Δ); obtain ⟨hvB, hsB, hzB⟩ := ihB Γ (A :: Δ)
      refine ⟨TreeBDKLK.isValid_andR
        (TreeBDKLK.isValid_orR hvA List.mem_cons_self (by rw [hsA]; exact fun _ h => h)
          (by rw [hsA]; intro Y hY; simp only [List.mem_cons] at hY ⊢; tauto))
        (TreeBDKLK.isValid_orR hvB List.mem_cons_self (by rw [hsB]; exact fun _ h => h)
          (by rw [hsB]; intro Y hY; simp only [List.mem_cons] at hY ⊢; tauto))
        (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ h => h)
        (fun Y hY => by simp only [TreeBDKLK.sequent, List.mem_cons] at hY ⊢; tauto)
        (fun _ h => h) (fun Y hY => by simp only [TreeBDKLK.sequent, List.mem_cons] at hY ⊢; tauto), rfl, ?_⟩
      simp only [treeLK_em, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size,
        BDKLKForm.size_neg] at hzA hzB ⊢
      have := A.size_pos; have := B.size_pos; nlinarith

/-- Cut-free `TreeBDKLK` derivation of contradiction `A, A.neg, Γ ⟹ Δ`. -/
def treeLK_contra {n : Nat} : BDKLKForm n → List (BDKLKForm n) → List (BDKLKForm n) → TreeBDKLK n
  | .const false, Γ, Δ => .axFalse ⟨.const false :: .const true :: Γ, Δ⟩
  | .const true, Γ, Δ => .axFalse ⟨.const true :: .const false :: Γ, Δ⟩
  | .atom p, Γ, Δ => .axContra p ⟨.atom p :: .atom (negLit p) :: Γ, Δ⟩
  | .and A B, Γ, Δ =>
      .orL (.andL (treeLK_contra A (B :: Γ) Δ) A B ⟨.and A B :: A.neg :: Γ, Δ⟩)
           (.andL (treeLK_contra B (A :: Γ) Δ) A B ⟨.and A B :: B.neg :: Γ, Δ⟩)
           A.neg B.neg ⟨.and A B :: .or A.neg B.neg :: Γ, Δ⟩
  | .or A B, Γ, Δ =>
      .orL (.andL (treeLK_contra A (B.neg :: Γ) Δ) A.neg B.neg ⟨A :: .and A.neg B.neg :: Γ, Δ⟩)
           (.andL (treeLK_contra B (A.neg :: Γ) Δ) A.neg B.neg ⟨B :: .and A.neg B.neg :: Γ, Δ⟩)
           A B ⟨.or A B :: .and A.neg B.neg :: Γ, Δ⟩

/-- Validity, sequent, and quadratic size bound for `treeLK_contra`. -/
theorem treeLK_contra_spec {n : Nat} :
    ∀ (A : BDKLKForm n) (Γ Δ : List (BDKLKForm n)),
      (treeLK_contra A Γ Δ).isValid = true ∧ (treeLK_contra A Γ Δ).sequent = ⟨A :: A.neg :: Γ, Δ⟩ ∧
      (treeLK_contra A Γ Δ).size ≤ 3 * A.size * (2 * A.size + (Γ.map BDKLKForm.size).sum +
        (Δ.map BDKLKForm.size).sum + 2) := by
  intro A; induction A with
  | const b =>
      intro Γ Δ; cases b <;> exact ⟨by simp [treeLK_contra, TreeBDKLK.isValid], rfl, by
        simp [treeLK_contra, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]; omega⟩
  | atom p =>
      intro Γ Δ; exact ⟨by simp [treeLK_contra, TreeBDKLK.isValid], rfl, by
        simp [treeLK_contra, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]; omega⟩
  | and A B ihA ihB =>
      intro Γ Δ; obtain ⟨hvA, hsA, hzA⟩ := ihA (B :: Γ) Δ; obtain ⟨hvB, hsB, hzB⟩ := ihB (A :: Γ) Δ
      refine ⟨TreeBDKLK.isValid_orL
        (TreeBDKLK.isValid_andL hvA List.mem_cons_self
          (by rw [hsA]; intro X hX; simp only [List.mem_cons] at hX ⊢; tauto) (by rw [hsA]; exact fun _ h => h))
        (TreeBDKLK.isValid_andL hvB List.mem_cons_self
          (by rw [hsB]; intro X hX; simp only [List.mem_cons] at hX ⊢; tauto) (by rw [hsB]; exact fun _ h => h))
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun X hX => by simp only [TreeBDKLK.sequent, List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
        (fun X hX => by simp only [TreeBDKLK.sequent, List.mem_cons] at hX ⊢; tauto) (fun _ h => h), rfl, ?_⟩
      simp only [treeLK_contra, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size,
        BDKLKForm.size_neg] at hzA hzB ⊢
      have := treeLK_bin_arith A.size_pos B.size_pos (by omega : (treeLK_contra A (B :: Γ) Δ).size ≤ _)
        (by omega : (treeLK_contra B (A :: Γ) Δ).size ≤ _); omega
  | or A B ihA ihB =>
      intro Γ Δ; obtain ⟨hvA, hsA, hzA⟩ := ihA (B.neg :: Γ) Δ; obtain ⟨hvB, hsB, hzB⟩ := ihB (A.neg :: Γ) Δ
      refine ⟨TreeBDKLK.isValid_orL
        (TreeBDKLK.isValid_andL hvA (by simp)
          (by rw [hsA]; intro X hX; simp only [List.mem_cons] at hX ⊢; tauto) (by rw [hsA]; exact fun _ h => h))
        (TreeBDKLK.isValid_andL hvB (by simp)
          (by rw [hsB]; intro X hX; simp only [List.mem_cons] at hX ⊢; tauto) (by rw [hsB]; exact fun _ h => h))
        List.mem_cons_self (fun X hX => by simp only [TreeBDKLK.sequent, List.mem_cons] at hX ⊢; tauto)
        (fun _ h => h) (fun X hX => by simp only [TreeBDKLK.sequent, List.mem_cons] at hX ⊢; tauto)
        (fun _ h => h), rfl, ?_⟩
      simp only [treeLK_contra, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size,
        BDKLKForm.size_neg] at hzA hzB ⊢
      have := treeLK_bin_arith A.size_pos B.size_pos (by omega : (treeLK_contra A (B.neg :: Γ) Δ).size ≤ _)
        (by omega : (treeLK_contra B (A.neg :: Γ) Δ).size ≤ _); omega

/-- Cut-free `TreeBDKLK` derivation of identity `A, Γ ⟹ A, Δ`. -/
def treeLK_id {n : Nat} : BDKLKForm n → List (BDKLKForm n) → List (BDKLKForm n) → TreeBDKLK n
  | .const false, Γ, Δ => .axFalse ⟨.const false :: Γ, .const false :: Δ⟩
  | .const true, Γ, Δ => .axTrue ⟨.const true :: Γ, .const true :: Δ⟩
  | .atom p, Γ, Δ => .axId p ⟨.atom p :: Γ, .atom p :: Δ⟩
  | .and A B, Γ, Δ =>
      .andR (.andL (treeLK_id A (B :: Γ) Δ) A B ⟨.and A B :: Γ, A :: Δ⟩)
            (.andL (treeLK_id B (A :: Γ) Δ) A B ⟨.and A B :: Γ, B :: Δ⟩)
            A B ⟨.and A B :: Γ, .and A B :: Δ⟩
  | .or A B, Γ, Δ =>
      .orL (.orR (treeLK_id A Γ (B :: Δ)) A B ⟨A :: Γ, .or A B :: Δ⟩)
           (.orR (treeLK_id B Γ (A :: Δ)) A B ⟨B :: Γ, .or A B :: Δ⟩)
           A B ⟨.or A B :: Γ, .or A B :: Δ⟩

/-- Validity, sequent, and quadratic size bound for `treeLK_id`. -/
theorem treeLK_id_spec {n : Nat} :
    ∀ (A : BDKLKForm n) (Γ Δ : List (BDKLKForm n)),
      (treeLK_id A Γ Δ).isValid = true ∧ (treeLK_id A Γ Δ).sequent = ⟨A :: Γ, A :: Δ⟩ ∧
      (treeLK_id A Γ Δ).size ≤ 3 * A.size * (2 * A.size + (Γ.map BDKLKForm.size).sum +
        (Δ.map BDKLKForm.size).sum + 2) := by
  intro A; induction A with
  | const b =>
      intro Γ Δ; cases b <;> exact ⟨by simp [treeLK_id, TreeBDKLK.isValid], rfl, by
        simp [treeLK_id, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]; omega⟩
  | atom p =>
      intro Γ Δ; exact ⟨by simp [treeLK_id, TreeBDKLK.isValid], rfl, by
        simp [treeLK_id, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]; omega⟩
  | and A B ihA ihB =>
      intro Γ Δ; obtain ⟨hvA, hsA, hzA⟩ := ihA (B :: Γ) Δ; obtain ⟨hvB, hsB, hzB⟩ := ihB (A :: Γ) Δ
      refine ⟨TreeBDKLK.isValid_andR
        (TreeBDKLK.isValid_andL hvA List.mem_cons_self
          (by rw [hsA]; intro X hX; simp only [List.mem_cons] at hX ⊢; tauto) (by rw [hsA]; exact fun _ h => h))
        (TreeBDKLK.isValid_andL hvB List.mem_cons_self
          (by rw [hsB]; intro X hX; simp only [List.mem_cons] at hX ⊢; tauto) (by rw [hsB]; exact fun _ h => h))
        List.mem_cons_self (fun _ h => h)
        (fun Y hY => by simp only [TreeBDKLK.sequent, List.mem_cons] at hY ⊢; tauto)
        (fun _ h => h) (fun Y hY => by simp only [TreeBDKLK.sequent, List.mem_cons] at hY ⊢; tauto), rfl, ?_⟩
      simp only [treeLK_id, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size] at hzA hzB ⊢
      have := treeLK_bin_arith A.size_pos B.size_pos (by omega : (treeLK_id A (B :: Γ) Δ).size ≤ _)
        (by omega : (treeLK_id B (A :: Γ) Δ).size ≤ _); omega
  | or A B ihA ihB =>
      intro Γ Δ; obtain ⟨hvA, hsA, hzA⟩ := ihA Γ (B :: Δ); obtain ⟨hvB, hsB, hzB⟩ := ihB Γ (A :: Δ)
      refine ⟨TreeBDKLK.isValid_orL
        (TreeBDKLK.isValid_orR hvA List.mem_cons_self (by rw [hsA]; exact fun _ h => h)
          (by rw [hsA]; intro Y hY; simp only [List.mem_cons] at hY ⊢; tauto))
        (TreeBDKLK.isValid_orR hvB List.mem_cons_self (by rw [hsB]; exact fun _ h => h)
          (by rw [hsB]; intro Y hY; simp only [List.mem_cons] at hY ⊢; tauto))
        List.mem_cons_self (fun X hX => by simp only [TreeBDKLK.sequent, List.mem_cons] at hX ⊢; tauto)
        (fun _ h => h) (fun X hX => by simp only [TreeBDKLK.sequent, List.mem_cons] at hX ⊢; tauto)
        (fun _ h => h), rfl, ?_⟩
      simp only [treeLK_id, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size] at hzA hzB ⊢
      have := A.size_pos; have := B.size_pos; nlinarith

private theorem treeLK_orR3 {n : Nat} (X Y Z W : BDKLKForm n) (t : TreeBDKLK n)
    (hv : t.isValid = true) (hs : t.sequent = ⟨[], [X, Y, Z, W]⟩) :
    ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.sequent = ⟨[], [.or X (.or Y (.or Z W))]⟩ ∧
      t'.size = t.size + 3 * X.size + 3 * Y.size + 3 * Z.size + 3 * W.size + 9 := by
  let t1 := TreeBDKLK.orR t Z W ⟨[], [X, Y, .or Z W]⟩
  have hv1 : t1.isValid = true := TreeBDKLK.isValid_orR hv (by simp)
    (by rw [hs]; intro _ h; cases h)
    (by rw [hs]; intro U hU; simp only [List.mem_cons, List.not_mem_nil] at hU ⊢; tauto)
  let t2 := TreeBDKLK.orR t1 Y (.or Z W) ⟨[], [X, .or Y (.or Z W)]⟩
  have hv2 : t2.isValid = true := TreeBDKLK.isValid_orR hv1 (by simp) (fun _ h => by cases h)
    (fun U hU => by simp only [t1, TreeBDKLK.sequent, List.mem_cons, List.not_mem_nil] at hU ⊢; tauto)
  let t3 := TreeBDKLK.orR t2 X (.or Y (.or Z W)) ⟨[], [.or X (.or Y (.or Z W))]⟩
  have hv3 : t3.isValid = true := TreeBDKLK.isValid_orR hv2 List.mem_cons_self
    (fun _ h => by cases h)
    (fun U hU => by simp only [t2, TreeBDKLK.sequent, List.mem_cons, List.not_mem_nil] at hU ⊢; tauto)
  refine ⟨t3, hv3, rfl, ?_⟩
  simp only [t3, t2, t1, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BDKLKForm.size]; omega

private theorem fregeBasis_to_treeLK_axS (n : Nat) (φ ψ χ : BForm) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧
      t.sequent = ⟨[], [bformToLK n (FregeAxiom.axS φ ψ χ).formula]⟩ ∧
      t.size ≤ 40 * ((FregeAxiom.axS φ ψ χ).formula.bSize + 1) ^ 2 := by
  let A := bformToLK n φ; let B := bformToLK n ψ; let C := bformToLK n χ
  have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ; have hC := bformToLK_size_le n χ
  obtain ⟨hvA, hsA, hzA⟩ := treeLK_em_spec A [] []; obtain ⟨hvB, hsB, hzB⟩ := treeLK_em_spec B [] []
  obtain ⟨hvC, hsC, hzC⟩ := treeLK_em_spec C [] []
  let tAB := TreeBDKLK.andR (treeLK_em A [] []) (treeLK_em B [] []) A B.neg
    ⟨[], [B, .and A B.neg, A.neg, C]⟩
  have hvtAB : tAB.isValid = true := TreeBDKLK.isValid_andR hvA hvB (by simp)
    (by rw [hsA]; intro _ h; cases h)
    (by rw [hsA]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
    (by rw [hsB]; intro _ h; cases h)
    (by rw [hsB]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
  let tBC := TreeBDKLK.andR tAB (treeLK_em C [] []) B C.neg
    ⟨[], [.and B C.neg, .and A B.neg, A.neg, C]⟩
  have hvtBC : tBC.isValid = true := TreeBDKLK.isValid_andR hvtAB hvC List.mem_cons_self
    (fun _ h => by cases h)
    (fun Z hZ => by simp only [tAB, TreeBDKLK.sequent, List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
    (by rw [hsC]; intro _ h; cases h)
    (by rw [hsC]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
  let tABC := TreeBDKLK.andR (treeLK_em A [] []) tBC A (.and B C.neg)
    ⟨[], [.and A (.and B C.neg), .and A B.neg, A.neg, C]⟩
  have hvtABC : tABC.isValid = true := TreeBDKLK.isValid_andR hvA hvtBC List.mem_cons_self
    (by rw [hsA]; intro _ h; cases h)
    (by rw [hsA]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
    (fun _ h => by cases h)
    (fun Z hZ => by simp only [tBC, TreeBDKLK.sequent, List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
  obtain ⟨t, hv, hs, hz⟩ := treeLK_orR3 (.and A (.and B C.neg)) (.and A B.neg) A.neg C tABC hvtABC rfl
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hs]; simp [FregeAxiom.formula, bformToLK, BDKLKForm.neg, bdkLKForm_neg_neg, A, B, C]
  · simp only [tABC, tBC, tAB, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, BDKLKForm.size, BDKLKForm.size_neg, FregeAxiom.formula,
      BForm.bSize] at hzA hzB hzC hz ⊢; nlinarith

private theorem fregeBasis_to_treeLK_axOrE (n : Nat) (φ ψ χ : BForm) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧
      t.sequent = ⟨[], [bformToLK n (FregeAxiom.axOrE φ ψ χ).formula]⟩ ∧
      t.size ≤ 40 * ((FregeAxiom.axOrE φ ψ χ).formula.bSize + 1) ^ 2 := by
  let A := bformToLK n φ; let B := bformToLK n ψ; let C := bformToLK n χ
  have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ; have hC := bformToLK_size_le n χ
  obtain ⟨hvA, hsA, hzA⟩ := treeLK_em_spec A [] []; obtain ⟨hvB, hsB, hzB⟩ := treeLK_em_spec B [] []
  obtain ⟨hvC, hsC, hzC⟩ := treeLK_em_spec C [] []
  let tBC := TreeBDKLK.andR (treeLK_em B [] []) (treeLK_em C [] []) B C.neg
    ⟨[], [.and B C.neg, B.neg, C]⟩
  have hvtBC : tBC.isValid = true := TreeBDKLK.isValid_andR hvB hvC List.mem_cons_self
    (by rw [hsB]; intro _ h; cases h)
    (by rw [hsB]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
    (by rw [hsC]; intro _ h; cases h)
    (by rw [hsC]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
  let tAB := TreeBDKLK.andR (treeLK_em A [] []) tBC A.neg B.neg
    ⟨[], [A, .and B C.neg, .and A.neg B.neg, C]⟩
  have hvtAB : tAB.isValid = true := TreeBDKLK.isValid_andR hvA hvtBC (by simp)
    (by rw [hsA]; intro _ h; cases h)
    (by rw [hsA]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
    (fun _ h => by cases h)
    (fun Z hZ => by simp only [tBC, TreeBDKLK.sequent, List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
  let tAC := TreeBDKLK.andR tAB (treeLK_em C [] []) A C.neg
    ⟨[], [.and A C.neg, .and B C.neg, .and A.neg B.neg, C]⟩
  have hvtAC : tAC.isValid = true := TreeBDKLK.isValid_andR hvtAB hvC List.mem_cons_self
    (fun _ h => by cases h)
    (fun Z hZ => by simp only [tAB, TreeBDKLK.sequent, List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
    (by rw [hsC]; intro _ h; cases h)
    (by rw [hsC]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
  obtain ⟨t, hv, hs, hz⟩ :=
    treeLK_orR3 (.and A C.neg) (.and B C.neg) (.and A.neg B.neg) C tAC hvtAC rfl
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hs]; simp [FregeAxiom.formula, bformToLK, BDKLKForm.neg, bdkLKForm_neg_neg, A, B, C]
  · simp only [tAC, tAB, tBC, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, BDKLKForm.size, BDKLKForm.size_neg, FregeAxiom.formula,
      BForm.bSize] at hzA hzB hzC hz ⊢; nlinarith

/-- Helper: prove every one of the 13 Hilbert Frege basis schemas in `TreeBDKLK` with quadratic
size in `a.formula.bSize`. -/
private theorem fregeBasis_to_treeLK (n : Nat) (a : FregeAxiom) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧ t.sequent = ⟨[], [bformToLK n a.formula]⟩ ∧
      t.size ≤ 40 * (a.formula.bSize + 1) ^ 2 := by
  have h1or : ∀ (X Y : BDKLKForm n) (t : TreeBDKLK n), t.isValid = true → t.sequent = ⟨[], [X, Y]⟩ →
      (TreeBDKLK.orR t X Y ⟨[], [.or X Y]⟩).isValid = true := fun X Y t hv hs =>
    TreeBDKLK.isValid_orR hv List.mem_cons_self (by rw [hs]; intro _ h; cases h)
      (by rw [hs]; intro Z hZ; simp only [List.mem_cons] at hZ ⊢; tauto)
  have mk2OrR : ∀ (E X Y W : BDKLKForm n),
      (E = X ∨ E = Y ∨ E = W) → (E.neg = X ∨ E.neg = Y ∨ E.neg = W) →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.sequent = ⟨[], [.or W (.or X Y)]⟩ ∧
        t.size ≤ 3 * E.size * (2 * E.size + 2) + 2 * (W.size + X.size + Y.size) + 6 := by
    intro E X Y W hE hEn; obtain ⟨hv, hs, hz⟩ := treeLK_em_spec E [] []
    let t1 := TreeBDKLK.orR (treeLK_em E [] []) X Y ⟨[], [W, .or X Y]⟩
    refine ⟨.orR t1 W (.or X Y) ⟨[], [.or W (.or X Y)]⟩,
      h1or _ _ _ (TreeBDKLK.isValid_orR hv (by simp) (by rw [hs]; intro _ h; cases h)
        (by rw [hs]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢
            rcases hZ with rfl | rfl | ⟨⟩ <;> tauto)) rfl, rfl, ?_⟩
    simp [t1, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size] at hz ⊢; omega
  have mk2OrL : ∀ (E X Y W : BDKLKForm n),
      (E = X ∨ E = Y ∨ E = W) → (E.neg = X ∨ E.neg = Y ∨ E.neg = W) →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.sequent = ⟨[], [.or (.or X Y) W]⟩ ∧
        t.size ≤ 3 * E.size * (2 * E.size + 2) + 2 * (W.size + X.size + Y.size) + 6 := by
    intro E X Y W hE hEn; obtain ⟨hv, hs, hz⟩ := treeLK_em_spec E [] []
    let t1 := TreeBDKLK.orR (treeLK_em E [] []) X Y ⟨[], [.or X Y, W]⟩
    refine ⟨.orR t1 (.or X Y) W ⟨[], [.or (.or X Y) W]⟩,
      h1or _ _ _ (TreeBDKLK.isValid_orR hv List.mem_cons_self (by rw [hs]; intro _ h; cases h)
        (by rw [hs]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢
            rcases hZ with rfl | rfl | ⟨⟩ <;> tauto)) rfl, rfl, ?_⟩
    simp [t1, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size] at hz ⊢; omega
  cases a with
  | axTop => exact ⟨.axTrue ⟨[], [.const true]⟩, by simp [TreeBDKLK.isValid], rfl,
      by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size, FregeAxiom.formula, BForm.bSize]⟩
  | axBotE φ =>
      let A := bformToLK n φ; have hA := bformToLK_size_le n φ
      refine ⟨.orR (.axTrue ⟨[], [.const true, A]⟩) (.const true) A ⟨[], [.or (.const true) A]⟩,
        h1or _ _ _ (by simp [TreeBDKLK.isValid]) rfl, rfl, ?_⟩
      simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size, FregeAxiom.formula, BForm.bSize] at hA ⊢
      nlinarith
  | axDNE φ =>
      let A := bformToLK n φ; have hA := bformToLK_size_le n φ
      obtain ⟨hve, hse, hze⟩ := treeLK_em_spec A [] []
      let t0 := TreeBDKLK.struct (treeLK_em A [] []) ⟨[], [A.neg, A]⟩
      refine ⟨.orR t0 A.neg A ⟨[], [.or A.neg A]⟩, h1or _ _ _ (TreeBDKLK.isValid_struct hve
        (by rw [hse]; exact fun _ h => h)
        (by rw [hse]; intro Y hY; simp only [List.mem_cons] at hY ⊢; tauto)) rfl,
        by simp [TreeBDKLK.sequent, FregeAxiom.formula, bformToLK, bdkLKForm_neg_neg, A], ?_⟩
      simp [t0, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size, BDKLKForm.size_neg,
        FregeAxiom.formula, BForm.bSize] at hA hze ⊢; nlinarith
  | axNegI φ =>
      let A := bformToLK n φ; have hA := bformToLK_size_le n φ
      obtain ⟨hve, hse, hze⟩ := treeLK_em_spec A [] []
      let t1 := TreeBDKLK.andR (treeLK_em A [] []) (.axTrue ⟨[], [.const true, A.neg]⟩) A
        (.const true) ⟨[], [.and A (.const true), A.neg]⟩
      refine ⟨.orR t1 (.and A (.const true)) A.neg ⟨[], [.or (.and A (.const true)) A.neg]⟩,
        h1or _ _ _ (TreeBDKLK.isValid_andR hve (by simp [TreeBDKLK.isValid]) List.mem_cons_self
          (by rw [hse]; intro _ h; cases h)
          (by rw [hse]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
          (fun _ h => by cases h)
          (fun Z hZ => by simp only [TreeBDKLK.sequent, List.mem_cons, List.not_mem_nil] at hZ ⊢
                          tauto)) rfl,
        by simp [TreeBDKLK.sequent, FregeAxiom.formula, bformToLK, BDKLKForm.neg,
          bdkLKForm_neg_neg, A], ?_⟩
      simp [t1, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size, BDKLKForm.size_neg,
        FregeAxiom.formula, BForm.bSize] at hA hze ⊢; nlinarith
  | axNegE φ =>
      let A := bformToLK n φ; have hA := bformToLK_size_le n φ
      obtain ⟨t, hv, hs, hz⟩ := mk2OrR A A.neg (.const false) A (Or.inr (Or.inr rfl)) (Or.inl rfl)
      refine ⟨t, hv, by rw [hs]; simp [FregeAxiom.formula, bformToLK, bdkLKForm_neg_neg, A], ?_⟩
      simp [BDKLKForm.size, BDKLKForm.size_neg, FregeAxiom.formula, BForm.bSize] at hA hz ⊢; nlinarith
  | axK φ ψ =>
      let A := bformToLK n φ; let B := bformToLK n ψ
      have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ
      obtain ⟨t, hv, hs, hz⟩ := mk2OrR A B.neg A A.neg (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      exact ⟨t, hv, hs,
        by simp [BDKLKForm.size_neg, FregeAxiom.formula, BForm.bSize] at hA hB hz ⊢; nlinarith⟩
  | axAndEL φ ψ =>
      let A := bformToLK n φ; let B := bformToLK n ψ
      have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ
      obtain ⟨t, hv, hs, hz⟩ := mk2OrL A A.neg B.neg A (Or.inr (Or.inr rfl)) (Or.inl rfl)
      exact ⟨t, hv, hs,
        by simp [BDKLKForm.size_neg, FregeAxiom.formula, BForm.bSize] at hA hB hz ⊢; nlinarith⟩
  | axAndER φ ψ =>
      let A := bformToLK n φ; let B := bformToLK n ψ
      have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ
      obtain ⟨t, hv, hs, hz⟩ := mk2OrL B A.neg B.neg B (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
      exact ⟨t, hv, hs,
        by simp [BDKLKForm.size_neg, FregeAxiom.formula, BForm.bSize] at hA hB hz ⊢; nlinarith⟩
  | axOrIL φ ψ =>
      let A := bformToLK n φ; let B := bformToLK n ψ
      have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ
      obtain ⟨t, hv, hs, hz⟩ := mk2OrR A A B A.neg (Or.inl rfl) (Or.inr (Or.inr rfl))
      exact ⟨t, hv, hs,
        by simp [BDKLKForm.size_neg, FregeAxiom.formula, BForm.bSize] at hA hB hz ⊢; nlinarith⟩
  | axOrIR φ ψ =>
      let A := bformToLK n φ; let B := bformToLK n ψ
      have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ
      obtain ⟨t, hv, hs, hz⟩ := mk2OrR B A B B.neg (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      exact ⟨t, hv, hs,
        by simp [BDKLKForm.size_neg, FregeAxiom.formula, BForm.bSize] at hA hB hz ⊢; nlinarith⟩
  | axAndI φ ψ =>
      let A := bformToLK n φ; let B := bformToLK n ψ
      have hA := bformToLK_size_le n φ; have hB := bformToLK_size_le n ψ
      obtain ⟨hvA, hsA, hzA⟩ := treeLK_em_spec A [] []; obtain ⟨hvB, hsB, hzB⟩ := treeLK_em_spec B [] []
      let t1 := TreeBDKLK.andR (treeLK_em A [] []) (treeLK_em B [] []) A B
        ⟨[], [A.neg, B.neg, .and A B]⟩
      have hvt1 : t1.isValid = true := TreeBDKLK.isValid_andR hvA hvB (by simp)
        (by rw [hsA]; intro _ h; cases h)
        (by rw [hsA]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
        (by rw [hsB]; intro _ h; cases h)
        (by rw [hsB]; intro Z hZ; simp only [List.mem_cons, List.not_mem_nil] at hZ ⊢; tauto)
      let t2 := TreeBDKLK.orR t1 B.neg (.and A B) ⟨[], [A.neg, .or B.neg (.and A B)]⟩
      refine ⟨.orR t2 A.neg (.or B.neg (.and A B)) ⟨[], [.or A.neg (.or B.neg (.and A B))]⟩,
        h1or _ _ _ (TreeBDKLK.isValid_orR hvt1 (by simp) (fun _ h => by cases h)
          (fun Z hZ => by simp only [t1, TreeBDKLK.sequent, List.mem_cons,
            List.not_mem_nil] at hZ ⊢; tauto)) rfl, rfl, ?_⟩
      simp [t2, t1, TreeBDKLK.size, BDKSeq.size, BDKLKForm.size, BDKLKForm.size_neg,
        FregeAxiom.formula, BForm.bSize] at hA hB hzA hzB ⊢; nlinarith
  | axS φ ψ χ => exact fregeBasis_to_treeLK_axS n φ ψ χ
  | axOrE φ ψ χ => exact fregeBasis_to_treeLK_axOrE n φ ψ χ

/-- Linear size bound for balanced disjunctions `balOr`. -/
private theorem balOr_bSize_le : ∀ ys : List BForm, (balOr ys).bSize ≤ 2 * (ys.map BForm.bSize).sum + 1 := by
  have hne : ∀ ys : List BForm, ys ≠ [] → (balOr ys).bSize + 1 ≤ 2 * (ys.map BForm.bSize).sum := by
    intro ys
    induction hyl : ys.length using Nat.strongRecOn generalizing ys with
    | ind k ihk =>
        intro hny
        cases ys with
        | nil => exact absurd rfl hny
        | cons x xs' =>
            cases xs' with
            | nil => have := x.bSize_pos; simp [balOr]; omega
            | cons y ys' =>
                let z := x :: y :: ys'
                have h1 : (z.take (z.length / 2)).length < k := by
                  rw [← hyl, List.length_take]; dsimp [z]; omega
                have h2 : (z.drop (z.length / 2)).length < k := by
                  rw [← hyl, List.length_drop]; dsimp [z]; omega
                have hn1 : z.take (z.length / 2) ≠ [] := by
                  intro h; have := congrArg List.length h
                  rw [List.length_take] at this; dsimp [z] at this; omega
                have hn2 : z.drop (z.length / 2) ≠ [] := by
                  intro h; have := congrArg List.length h
                  rw [List.length_drop] at this; dsimp [z] at this; omega
                have ih1 := ihk _ h1 _ rfl hn1; have ih2 := ihk _ h2 _ rfl hn2
                have hs : ((z.take (z.length / 2)).map BForm.bSize).sum +
                    ((z.drop (z.length / 2)).map BForm.bSize).sum = (z.map BForm.bSize).sum := by
                  rw [← List.sum_append, ← List.map_append, List.take_append_drop]
                rw [balOr.eq_def]; dsimp only [BForm.bSize]
                change (balOr (z.take (z.length / 2))).bSize +
                  (balOr (z.drop (z.length / 2))).bSize + 1 + 1 ≤ 2 * (z.map BForm.bSize).sum
                omega
  intro ys; cases ys with
  | nil => simp [balOr, BForm.bSize]
  | cons x xs => have := hne (x :: xs) (List.cons_ne_nil _ _); omega

private theorem clause_litToBForm_sum_le {n : Nat} :
    ∀ C : Clause n, ((C.map litToBForm).map BForm.bSize).sum ≤ 2 * C.length
  | [] => by simp
  | l :: ls => by
      have hl : (litToBForm l).bSize ≤ 2 := by dsimp only [litToBForm]; cases l.sign <;> simp [BForm.bSize]
      have hls := clause_litToBForm_sum_le ls
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem clauseToBalBForm_bSize_le {n : Nat} (C : Clause n) :
    (clauseToBalBForm C).bSize ≤ 4 * C.length + 1 := by
  have h1 := balOr_bSize_le (C.map litToBForm); have h2 := clause_litToBForm_sum_le C
  dsimp only [clauseToBalBForm]; omega

/-- Helper: in `TreeBDKLK`, `bformToLK n φ ⟹ bformToLK n (balOr xs)` whenever `φ ∈ xs`. -/
private theorem treeLK_mem_balOr (n : Nat) :
    ∀ (xs : List BForm) (φ : BForm), φ ∈ xs →
      ∃ t : TreeBDKLK n, t.isValid = true ∧
        t.sequent = ⟨[bformToLK n φ], [bformToLK n (balOr xs)]⟩ ∧
        t.size ≤ 20 * (xs.length + 1) * ((xs.map BForm.bSize).sum + 2) ^ 2 := by
  intro xs
  induction hlen : xs.length using Nat.strongRecOn generalizing xs with
  | ind m ih =>
      intro φ hφ
      cases xs with
      | nil => cases hφ
      | cons a rest =>
          cases rest with
          | nil =>
              obtain rfl := List.mem_singleton.mp hφ
              obtain ⟨hvi, hsi, hzi⟩ := treeLK_id_spec (bformToLK n φ) [] []
              have hφsz := bformToLK_size_le n φ
              refine ⟨treeLK_id (bformToLK n φ) [] [], hvi, by simpa [balOr] using hsi, ?_⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero] at hzi ⊢; nlinarith
          | cons b tl =>
              let l := a :: b :: tl; let half := l.length / 2
              have hlt1 : (l.take half).length < m := by
                rw [← hlen, List.length_take]; dsimp [l, half]; omega
              have hlt2 : (l.drop half).length < m := by
                rw [← hlen, List.length_drop]; dsimp [l, half]; omega
              have hsplit : l = l.take half ++ l.drop half := (List.take_append_drop half l).symm
              have hsumEq : ((l.take half).map BForm.bSize).sum +
                  ((l.drop half).map BForm.bSize).sum = (l.map BForm.bSize).sum := by
                rw [← List.sum_append, ← List.map_append, ← hsplit]
              have hbal : balOr l = .or (balOr (l.take half)) (balOr (l.drop half)) := by
                rw [balOr.eq_def]
              have hφle : φ.bSize ≤ (l.map BForm.bSize).sum :=
                nat_le_sum_of_mem (List.mem_map_of_mem hφ)
              have hφlk := bformToLK_size_le n φ; have hbalLk := bformToLK_size_le n (balOr l)
              have hbalL := balOr_bSize_le l
              have hlin : 20 * (l.length + 1) * ((l.map BForm.bSize).sum + 2) ^ 2 =
                  20 * l.length * ((l.map BForm.bSize).sum + 2) ^ 2 +
                  20 * ((l.map BForm.bSize).sum + 2) ^ 2 := by ring
              have hφl : φ ∈ l.take half ++ l.drop half := by rw [← hsplit]; exact hφ
              rcases List.mem_append.mp hφl with hL | hR
              · obtain ⟨t1, hv1, hs1, hz1⟩ := ih _ hlt1 (l.take half) rfl φ hL
                let t := TreeBDKLK.orR t1 (bformToLK n (balOr (l.take half)))
                  (bformToLK n (balOr (l.drop half))) ⟨[bformToLK n φ], [bformToLK n (balOr l)]⟩
                refine ⟨t, TreeBDKLK.isValid_orR hv1
                  (by rw [hbal]; exact List.mem_cons_self)
                  (by rw [hs1]; intro _ h; exact h)
                  (by rw [hs1]; intro Y hY
                      obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self), rfl, ?_⟩
                have h3' := Nat.le_trans hz1 (Nat.mul_le_mul
                  (Nat.mul_le_mul_left 20 (show (l.take half).length + 1 ≤ l.length by
                    rw [List.length_take]; dsimp [l, half]; omega))
                  (Nat.pow_le_pow_left (show ((l.take half).map BForm.bSize).sum + 2 ≤
                    (l.map BForm.bSize).sum + 2 by omega) 2))
                simp only [t, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, Nat.add_zero] at h3' ⊢
                rw [← hlen]; change t1.size + ((bformToLK n φ).size + (bformToLK n (balOr l)).size + 1) ≤
                  20 * (l.length + 1) * ((l.map BForm.bSize).sum + 2) ^ 2
                rw [hlin]; nlinarith
              · obtain ⟨t1, hv1, hs1, hz1⟩ := ih _ hlt2 (l.drop half) rfl φ hR
                let t := TreeBDKLK.orR t1 (bformToLK n (balOr (l.take half)))
                  (bformToLK n (balOr (l.drop half))) ⟨[bformToLK n φ], [bformToLK n (balOr l)]⟩
                refine ⟨t, TreeBDKLK.isValid_orR hv1
                  (by rw [hbal]; exact List.mem_cons_self)
                  (by rw [hs1]; intro _ h; exact h)
                  (by rw [hs1]; intro Y hY
                      obtain rfl := List.mem_singleton.mp hY
                      exact List.mem_cons_of_mem _ List.mem_cons_self), rfl, ?_⟩
                have h3' := Nat.le_trans hz1 (Nat.mul_le_mul
                  (Nat.mul_le_mul_left 20 (show (l.drop half).length + 1 ≤ l.length by
                    rw [List.length_drop]; dsimp [l, half]; omega))
                  (Nat.pow_le_pow_left (show ((l.drop half).map BForm.bSize).sum + 2 ≤
                    (l.map BForm.bSize).sum + 2 by omega) 2))
                simp only [t, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, Nat.add_zero] at h3' ⊢
                rw [← hlen]; change t1.size + ((bformToLK n φ).size + (bformToLK n (balOr l)).size + 1) ≤
                  20 * (l.length + 1) * ((l.map BForm.bSize).sum + 2) ^ 2
                rw [hlin]; nlinarith

/-- Helper: in `TreeBDKLK`, `clauseToBDKLK C ⟹ bformToLK n (clauseToBalBForm C)`. -/
private theorem treeLK_clause_to_bal {n : Nat} (C : Clause n) :
    ∃ t : TreeBDKLK n, t.isValid = true ∧
      t.sequent = ⟨[clauseToBDKLK C], [bformToLK n (clauseToBalBForm C)]⟩ ∧
      t.size ≤ 200 * (C.length + 1) ^ 4 := by
  have hballk : (bformToLK n (clauseToBalBForm C)).size ≤ 4 * C.length + 1 :=
    Nat.le_trans (bformToLK_size_le n _) (clauseToBalBForm_bSize_le C)
  have hC13 : C.length + 1 ≤ (C.length + 1) ^ 3 := by
    calc C.length + 1 = (C.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (C.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have haux : ∀ (D : Clause n), D.length ≤ C.length → (∀ p ∈ D, p ∈ C) →
      ∃ t : TreeBDKLK n, t.isValid = true ∧
        t.sequent = ⟨[clauseToBDKLK D], [bformToLK n (clauseToBalBForm C)]⟩ ∧
        t.size ≤ 190 * (D.length + 1) * (C.length + 1) ^ 3 := by
    intro D; induction D with
    | nil =>
        intro _ _
        refine ⟨.axFalse ⟨[.const false], [bformToLK n (clauseToBalBForm C)]⟩,
          by simp [TreeBDKLK.isValid], rfl, ?_⟩
        simp only [TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, BDKLKForm.size, List.length_nil]; omega
    | cons p ps ih =>
        intro hDlen hsub
        have hCsum := clause_litToBForm_sum_le C
        obtain ⟨tp, hvp, hsp, hzp⟩ := treeLK_mem_balOr n (C.map litToBForm) (litToBForm p)
          (List.mem_map_of_mem (hsub p List.mem_cons_self))
        rw [bformToLK_litToBForm] at hsp
        have hzp' : tp.size ≤ 180 * (C.length + 1) ^ 3 := by
          rw [List.length_map] at hzp
          have h2 := Nat.le_trans hzp (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (show ((C.map litToBForm).map BForm.bSize).sum + 2 ≤
              2 * (C.length + 1) by omega) 2))
          have hr : 20 * (C.length + 1) * (2 * (C.length + 1)) ^ 2 = 80 * (C.length + 1) ^ 3 := by ring
          omega
        cases ps with
        | nil => exact ⟨tp, hvp, hsp, by simp only [List.length_singleton]; omega⟩
        | cons q qs =>
            obtain ⟨tr, hvr, hsr, hzr⟩ := ih (by simp only [List.length_cons] at hDlen ⊢; omega)
              (fun r hr => hsub r (List.mem_cons_of_mem _ hr))
            have hcl : clauseToBDKLK (p :: q :: qs) = .or (.atom p) (clauseToBDKLK (q :: qs)) := by
              simp [clauseToBDKLK, lkOrList]
            let t := TreeBDKLK.orL tp tr (.atom p) (clauseToBDKLK (q :: qs))
              ⟨[clauseToBDKLK (p :: q :: qs)], [bformToLK n (clauseToBalBForm C)]⟩
            refine ⟨t, TreeBDKLK.isValid_orL hvp hvr (by rw [hcl]; exact List.mem_cons_self)
              (by rw [hsp]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
              (by rw [hsp]; intro _ h; exact h)
              (by rw [hsr]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
              (by rw [hsr]; intro _ h; exact h), rfl, ?_⟩
            have hCs := size_clauseToBDKLK_le (p :: q :: qs)
            simp only [t, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, Nat.add_zero, List.length_cons] at hDlen hzr hCs ⊢
            have hr : 190 * (qs.length + 1 + 1 + 1) * (C.length + 1) ^ 3 =
                190 * (qs.length + 1 + 1) * (C.length + 1) ^ 3 + 190 * (C.length + 1) ^ 3 := by ring
            omega
  obtain ⟨t, hv, hs, hz⟩ := haux C (Nat.le_refl _) (fun _ h => h)
  have hr : 190 * (C.length + 1) * (C.length + 1) ^ 3 = 190 * (C.length + 1) ^ 4 := by ring
  exact ⟨t, hv, hs, by omega⟩

private theorem forestLeaves_length_balAndForest (L : List BForm) :
    (forestLeaves (balAndForest L)).length = L.length := by
  have hpt : ∀ (t : BalTree) (F : BalForest),
      (forestLeaves (forestPushTree t F)).length = t.leaves.length + (forestLeaves F).length := by
    intro t F; induction F generalizing t with
    | nil => simp [forestPushTree, forestLeaves]
    | cons s rest ih =>
        cases s with
        | none => simp [forestPushTree, forestLeaves]
        | some u =>
            simp only [forestPushTree, forestLeaves, List.length_append, ih (.node u t),
              BalTree.leaves]; omega
  have haux : ∀ (acc : BalForest) (xs : List BForm),
      (forestLeaves (xs.foldl (fun F x => forestPush x F) acc)).length =
        (forestLeaves acc).length + xs.length := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp
    | cons x rest ih =>
        rw [List.foldl_cons, ih]
        dsimp only [forestPush]; rw [hpt]
        simp only [BalTree.leaves, List.length_cons, List.length_nil]; omega
  simpa [balAndForest, forestLeaves] using haux [] L

private theorem nat_log2_le_self (k : Nat) : Nat.log2 k ≤ k := by
  by_cases h0 : k = 0
  · subst h0; decide
  · have h1 := Nat.log2_self_le h0
    have h2 : Nat.log2 k < 2 ^ Nat.log2 k := Nat.lt_two_pow_self
    omega

/-- The number of clauses in a CNF is bounded by its `cnfSize`. -/
theorem cnf_length_le_cnfSize {n : Nat} : ∀ xs : List (Clause n), xs.length ≤ cnfSize xs
  | [] => by simp [cnfSize]
  | _ :: xs => by have := cnf_length_le_cnfSize xs; simp only [cnfSize, List.length_cons]; omega

private theorem cnf_balBForm_sum_le {n : Nat} :
    ∀ xs : List (Clause n), ((xs.map clauseToBalBForm).map BForm.bSize).sum ≤ 4 * cnfSize xs
  | [] => by simp [cnfSize]
  | C :: Cs => by
      have := clauseToBalBForm_bSize_le C; have := cnf_balBForm_sum_le Cs
      simp only [List.map_cons, List.sum_cons, cnfSize]; omega

private theorem balTree_leaves_pos : ∀ t : BalTree, 1 ≤ t.leaves.length
  | .leaf _ => by simp [BalTree.leaves]
  | .node l _ => by have := balTree_leaves_pos l; simp only [BalTree.leaves, List.length_append]; omega

/-- Every `TreeBDKLK` satisfies the trivial formula predicate `fun _ => true`. -/
theorem treeBDKLK_allForm_true {n : Nat} :
    ∀ t : TreeBDKLK n, t.allForm (fun _ => true) = true := by
  intro t; induction t <;> simp [TreeBDKLK.allForm, BDKSeq.allForm, *]

/-- Push any valid `BDKSepLKStep` onto an unrestricted `LKBuf`. -/
theorem lkBuf_push_any {n : Nat} (b : LKBuf n (fun _ => true)) (s : BDKSepLKStep n)
    (hv : s.isValid (b.steps.map BDKSepLKStep.sequent) = true) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt idx = some s.sequent ∧ b'.size = b.size + s.sequent.size BDKLKForm.size := by
  have hall : s.sequent.allForm (fun _ => true) = true := by simp [BDKSeq.allForm]
  exact ⟨b.push s hv hall, b.steps.length, fun _ _ hk => b.push_old s hv hall hk,
    b.push_new s hv hall, b.push_size s hv hall⟩

/-- Push a valid `TreeBDKLK` derivation onto an unrestricted `LKBuf`. -/
theorem lkBuf_pushTree_any {n : Nat} (b : LKBuf n (fun _ => true)) (t : TreeBDKLK n)
    (hv : t.isValid = true) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt idx = some t.sequent ∧ b'.size = b.size + t.size := by
  have hall := treeBDKLK_allForm_true t
  exact ⟨b.pushTree t hv hall, (b.pushTree t hv hall).steps.length - 1,
    fun _ _ hk => b.pushTree_old t hv hall hk, b.pushTree_new t hv hall, b.pushTree_size t hv hall⟩

/-- Derive `Γ ⟹ A ∧ B` from `Γ ⟹ A` and `Γ ⟹ B` in an unrestricted `LKBuf`. -/
theorem lkBuf_push_andR1 {n : Nat} (b : LKBuf n (fun _ => true)) (i₁ i₂ : Nat)
    (Γ : List (BDKLKForm n)) (A B : BDKLKForm n)
    (h1 : b.seqAt i₁ = some ⟨Γ, [A]⟩) (h2 : b.seqAt i₂ = some ⟨Γ, [B]⟩) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt idx = some ⟨Γ, [.and A B]⟩ ∧
      b'.size = b.size + (Γ.map BDKLKForm.size).sum + A.size + B.size + 2 := by
  have hv : (BDKSepLKStep.andR i₁ i₂ A B ⟨Γ, [.and A B]⟩).isValid
      (b.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at h1 h2
    simp only [BDKSepLKStep.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq,
      listSubBool_eq_true_iff]
    exact ⟨⟨⟨⟨List.mem_cons_self, fun _ h => h⟩,
      fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self⟩,
      fun _ h => h⟩,
      fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self⟩
  obtain ⟨b', idx, ho, hs, hz⟩ := lkBuf_push_any b _ hv
  refine ⟨b', idx, ho, hs, ?_⟩
  simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, BDKLKForm.size] at hz; omega

/-- Push a valid `cut` step onto an unrestricted `LKBuf`. -/
theorem lkBuf_push_cut {n : Nat} (b : LKBuf n (fun _ => true)) (i₁ i₂ : Nat)
    (A : BDKLKForm n) (S₁ S₂ S : BDKSeq (BDKLKForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (ha1 : ∀ X ∈ S₁.ant, X ∈ S.ant) (hs1 : ∀ Y ∈ S₁.suc, Y = A ∨ Y ∈ S.suc)
    (ha2 : ∀ X ∈ S₂.ant, X = A ∨ X ∈ S.ant) (hs2 : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.seqAt idx = some S ∧ b'.size = b.size + S.size BDKLKForm.size := by
  have hv : (BDKSepLKStep.cut i₁ i₂ A S).isValid (b.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at h1 h2
    simp only [BDKSepLKStep.isValid, h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨⟨⟨ha1, fun Y hY => List.mem_cons.mpr (hs1 Y hY)⟩,
      fun X hX => List.mem_cons.mpr (ha2 X hX)⟩, hs2⟩
  exact lkBuf_push_any b _ hv

/-- Package an unrestricted `LKBuf` containing `goal` as a `BDKSepLKProof goal`. -/
def lkBuf_toProof {n : Nat} {goal : BDKSeq (BDKLKForm n)}
    (b : LKBuf n (fun _ => true)) {idx : Nat} (hidx : b.seqAt idx = some goal) :
    BDKSepLKProof goal :=
  let hv : (BDKSepLKStep.struct idx goal).isValid (b.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hidx
    simp only [BDKSepLKStep.isValid, hidx, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b' := b.push (.struct idx goal) hv (by simp [BDKSeq.allForm])
  { steps := b'.steps, valid := b'.valid,
    nonempty := by simp [b', LKBuf.push],
    last_eq := by simp [b', LKBuf.push, BDKSepLKStep.sequent] }

/-- Exact size of `lkBuf_toProof`. -/
theorem lkBuf_toProof_size {n : Nat} {goal : BDKSeq (BDKLKForm n)}
    (b : LKBuf n (fun _ => true)) {idx : Nat} (hidx : b.seqAt idx = some goal) :
    (lkBuf_toProof b hidx).size = b.size + goal.size BDKLKForm.size := by
  dsimp only [lkBuf_toProof, BDKSepLKProof.size]
  exact b.push_size _ _ _

/-- Helper: in `LKBuf`, derive `cnf.map clauseToBDKLK ⟹ bformToLK n (cnfToBalBForm cnf)` in
polynomial size. -/
private theorem lkBuf_cnf_to_balBForm {n : Nat} (cnf : CNF n)
    (b : LKBuf n (fun _ => true)) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt idx = some ⟨cnf.map clauseToBDKLK, [bformToLK n (cnfToBalBForm cnf)]⟩ ∧
      b'.size ≤ b.size + 1200 * (cnfSize cnf + 2) ^ 5 := by
  let Γ := cnf.map clauseToBDKLK
  have hΓsz : (Γ.map BDKLKForm.size).sum ≤ 2 * cnfSize cnf := by
    have := cnfLKSeq_size_le cnf
    simp only [cnfLKSeq, BDKSeq.size, List.map_nil, List.sum_nil] at this; dsimp only [Γ]; omega
  have hS14 : cnfSize cnf + 1 ≤ (cnfSize cnf + 1) ^ 4 := by
    calc cnfSize cnf + 1 = (cnfSize cnf + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (cnfSize cnf + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hTree : ∀ (t : BalTree), (∀ φ ∈ t.leaves, φ ∈ cnf.map clauseToBalBForm) →
      ∀ (b₀ : LKBuf n (fun _ => true)),
        ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
          (∀ k S, b₀.seqAt k = some S → b'.seqAt k = some S) ∧
          b'.seqAt idx = some ⟨Γ, [bformToLK n t.toForm]⟩ ∧
          b'.size ≤ b₀.size + (2 * t.leaves.length - 1) *
            (220 * (cnfSize cnf + 1) ^ 4 + 2 * t.leafSizeSum + 4) := by
    intro t; induction t with
    | leaf φ =>
        intro hmem b₀
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp (hmem φ List.mem_cons_self)
        have hClen : C.length + 1 ≤ cnfSize cnf := length_lt_cnfSize hC
        obtain ⟨t0, hv0, hs0, hz0⟩ := treeLK_clause_to_bal C
        let tr := TreeBDKLK.struct t0 ⟨Γ, [bformToLK n (clauseToBalBForm C)]⟩
        have hv : tr.isValid = true := TreeBDKLK.isValid_struct hv0
          (by rw [hs0]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_map_of_mem hC)
          (by rw [hs0]; intro _ h; exact h)
        obtain ⟨b', idx, ho, hs, hz⟩ := lkBuf_pushTree_any b₀ tr hv
        refine ⟨b', idx, ho, hs, ?_⟩
        have hbal := Nat.le_trans (bformToLK_size_le n _) (clauseToBalBForm_bSize_le C)
        have hp4 : (C.length + 1) ^ 4 ≤ (cnfSize cnf + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        simp only [tr, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero, BalTree.leaves, List.length_singleton] at hz ⊢; omega
    | node l r ihl ihr =>
        intro hmem b₀
        obtain ⟨b1, il, h1o, h1s, h1z⟩ := ihl (fun φ hφ => hmem φ (List.mem_append_left _ hφ)) b₀
        obtain ⟨b2, ir, h2o, h2s, h2z⟩ := ihr (fun φ hφ => hmem φ (List.mem_append_right _ hφ)) b1
        obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_andR1 b2 il ir Γ _ _ (h2o _ _ h1s) h2s
        refine ⟨b3, idx, fun _ _ hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3s, ?_⟩
        have htsz := Nat.le_trans (bformToLK_size_le n (BalTree.node l r).toForm)
          (BalTree.node l r).toForm_bSize_le
        have hlpos := balTree_leaves_pos l; have hrpos := balTree_leaves_pos r
        set M := 220 * (cnfSize cnf + 1) ^ 4 + 2 * (BalTree.node l r).leafSizeSum + 4
        have h1' := Nat.le_trans h1z (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (show 220 * (cnfSize cnf + 1) ^ 4 + 2 * l.leafSizeSum + 4 ≤ M by
            simp only [M, BalTree.leafSizeSum]; omega)) _)
        have h2' := Nat.le_trans h2z (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (show 220 * (cnfSize cnf + 1) ^ 4 + 2 * r.leafSizeSum + 4 ≤ M by
            simp only [M, BalTree.leafSizeSum]; omega)) _)
        have hcomb : (2 * l.leaves.length - 1) * M + (2 * r.leaves.length - 1) * M + M =
            (2 * (l.leaves.length + r.leaves.length) - 1) * M := by
          have : (2 * l.leaves.length - 1) + (2 * r.leaves.length - 1) + 1 =
              2 * (l.leaves.length + r.leaves.length) - 1 := by omega
          rw [← this]; ring
        simp only [BalTree.toForm, bformToLK, BDKLKForm.size] at htsz
        simp only [BalTree.leaves, List.length_append]
        rw [← hcomb]; dsimp only [M] at h1' h2' ⊢; omega
  have hForest : ∀ (F : BalForest), (∀ φ ∈ forestLeaves F, φ ∈ cnf.map clauseToBalBForm) →
      ∀ (b₀ : LKBuf n (fun _ => true)),
        ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
          (∀ k S, b₀.seqAt k = some S → b'.seqAt k = some S) ∧
          b'.seqAt idx = some ⟨Γ, [bformToLK n (forestForm F)]⟩ ∧
          b'.size ≤ b₀.size + (2 * (forestLeaves F).length + F.length + 1) *
            (220 * (cnfSize cnf + 1) ^ 4 + 2 * forestLeafSizeSum F + 4) := by
    intro F; induction F with
    | nil =>
        intro _ b₀
        obtain ⟨b', idx, ho, hs, hz⟩ := lkBuf_push_any b₀
          (.axTrue ⟨Γ, [.const true]⟩) (by simp [BDKSepLKStep.isValid])
        refine ⟨b', idx, ho, hs, ?_⟩
        simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, BDKLKForm.size, forestLeaves, List.length_nil, forestLeafSizeSum] at hz ⊢
        omega
    | cons slot rest ih =>
        intro hmem b₀; cases slot with
        | none =>
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := ih hmem b₀
            exact ⟨b1, i1, h1o, h1s, Nat.le_trans h1z (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ (by simp [forestLeaves])) _)⟩
        | some t =>
            obtain ⟨b1, it, h1o, h1s, h1z⟩ := hTree t (fun φ hφ => hmem φ (List.mem_append_left _ hφ)) b₀
            obtain ⟨b2, ir, h2o, h2s, h2z⟩ := ih (fun φ hφ => hmem φ (List.mem_append_right _ hφ)) b1
            obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_andR1 b2 it ir Γ _ _ (h2o _ _ h1s) h2s
            refine ⟨b3, idx, fun _ _ hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3s, ?_⟩
            have hfsz : (bformToLK n t.toForm).size + (bformToLK n (forestForm rest)).size + 1 ≤
                2 * forestLeafSizeSum (some t :: rest) + 2 := by
              have h1 := bformToLK_size_le n (forestForm (some t :: rest))
              have h2 := bSize_forestForm_le (some t :: rest)
              simp only [forestForm, bformToLK, BDKLKForm.size] at h1 h2; omega
            set M := 220 * (cnfSize cnf + 1) ^ 4 + 2 * forestLeafSizeSum (some t :: rest) + 4
            have h1' := Nat.le_trans h1z (Nat.add_le_add_left (Nat.mul_le_mul_left _
              (show 220 * (cnfSize cnf + 1) ^ 4 + 2 * t.leafSizeSum + 4 ≤ M by
                simp only [M, forestLeafSizeSum]; omega)) _)
            have h2' := Nat.le_trans h2z (Nat.add_le_add_left (Nat.mul_le_mul_left _
              (show 220 * (cnfSize cnf + 1) ^ 4 + 2 * forestLeafSizeSum rest + 4 ≤ M by
                simp only [M, forestLeafSizeSum]; omega)) _)
            have htpos := balTree_leaves_pos t
            have hcomb : (2 * t.leaves.length - 1) * M +
                (2 * (forestLeaves rest).length + rest.length + 1) * M + M ≤
                (2 * (t.leaves.length + (forestLeaves rest).length) + (rest.length + 1) + 1) * M := by
              calc _ = ((2 * t.leaves.length - 1) +
                    (2 * (forestLeaves rest).length + rest.length + 1) + 1) * M := by ring
                _ ≤ _ := Nat.mul_le_mul_right M (by omega)
            simp only [forestLeaves, List.length_append, List.length_cons]
            have hcur : (Γ.map BDKLKForm.size).sum + (bformToLK n t.toForm).size +
                (bformToLK n (forestForm rest)).size + 2 ≤ M := by dsimp only [M]; omega
            have htot : b3.size ≤ b₀.size + ((2 * t.leaves.length - 1) * M +
                (2 * (forestLeaves rest).length + rest.length + 1) * M + M) := by omega
            exact Nat.le_trans htot (Nat.add_le_add_left hcomb _)
  have hinv := balAndForest_invariants (cnf.map clauseToBalBForm)
  obtain ⟨b', idx, ho, hs, hz⟩ := hForest (balAndForest (cnf.map clauseToBalBForm))
    (fun φ hφ => (hinv.2.2.2.2 φ).mp hφ) b
  refine ⟨b', idx, ho, hs, ?_⟩
  have hFlen : (balAndForest (cnf.map clauseToBalBForm)).length ≤ cnf.length + 1 := by
    have h1 := forestLength_le_log2 _ hinv.2.1; rw [hinv.2.2.1, List.length_map] at h1
    have := nat_log2_le_self cnf.length; omega
  have hLlen : (forestLeaves (balAndForest (cnf.map clauseToBalBForm))).length = cnf.length := by
    rw [forestLeaves_length_balAndForest, List.length_map]
  have hCnfLen := cnf_length_le_cnfSize cnf; have hSumLe := cnf_balBForm_sum_le cnf
  rw [hLlen, hinv.2.2.2.1] at hz
  have hM : 220 * (cnfSize cnf + 1) ^ 4 + 2 * ((cnf.map clauseToBalBForm).map BForm.bSize).sum + 4 ≤
      300 * (cnfSize cnf + 2) ^ 4 := by
    have hpow : (cnfSize cnf + 1) ^ 4 ≤ (cnfSize cnf + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h1 : cnfSize cnf + 2 ≤ (cnfSize cnf + 2) ^ 4 :=
      (Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hmul := Nat.mul_le_mul
    (show 2 * cnf.length + (balAndForest (cnf.map clauseToBalBForm)).length + 1 ≤
      4 * (cnfSize cnf + 2) by omega) hM
  have hr : 4 * (cnfSize cnf + 2) * (300 * (cnfSize cnf + 2) ^ 4) =
      1200 * (cnfSize cnf + 2) ^ 5 := by ring
  omega

/-- **`LK` polynomially simulates `DAGFrege` (`lk_p_simulates_dagFrege`):** Every DAG Frege
refutation of `cnf` translates into an unrestricted `BDKSepLKProof (cnfLKSeq cnf)` of polynomial
size. -/
theorem lk_p_simulates_dagFrege : PSimulates lkCNFSystem dagFregeCNFSystem := by
  refine ⟨2000, 5, fun {n cnf} π => ?_⟩
  have hSim : ∀ (k : Nat) (hk : k ≤ π.steps.length),
      ∃ (b : LKBuf n (fun _ => true)) (idxMap : Nat → Nat),
        (∀ i (hi : i < k), b.seqAt (idxMap i) =
          some ⟨[], [bformToLK n (π.steps[i]'(Nat.lt_of_lt_of_le hi hk)).formula]⟩) ∧
        b.size ≤ 50 * k * (π.dagSize + 2) ^ 2 := by
    intro k; induction k with
    | zero =>
        intro _; exact ⟨{ steps := [], valid := rfl, allP := rfl }, fun _ => 0,
          fun _ h => absurd h (Nat.not_lt_zero _), by simp [LKBuf.size]⟩
    | succ k ih =>
        intro hk; obtain ⟨b, idxMap, hMap, hbz⟩ := ih (by omega)
        set s := π.steps[k]'(by omega); have hsv := π.valid k (by omega)
        have hssz : s.formula.bSize ≤ π.dagSize := π.line_bSize_le_dagSize (by omega)
        have hstep : ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
            (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
            b'.seqAt idx = some ⟨[], [bformToLK n s.formula]⟩ ∧
            b'.size ≤ b.size + 50 * (π.dagSize + 2) ^ 2 := by
          cases hsdef : s with
          | ax a =>
              obtain ⟨t, hvt, hst, hzt⟩ := fregeBasis_to_treeLK n a
              have hasz : a.formula.bSize ≤ π.dagSize := by simpa [hsdef, DAGStep.formula] using hssz
              obtain ⟨b', idx, ho, hs, hz⟩ := lkBuf_pushTree_any b t hvt
              rw [hst] at hs; refine ⟨b', idx, ho, hs, ?_⟩
              have := Nat.pow_le_pow_left (show a.formula.bSize + 1 ≤ π.dagSize + 2 by omega) 2; omega
          | mp i j concl =>
              have hsv' : s.isValid ((π.steps.take k).map DAGStep.formula) = true := hsv
              rw [hsdef] at hsv'; dsimp only [DAGStep.isValid] at hsv'
              cases hi : getElem? ((π.steps.take k).map DAGStep.formula) i with
              | none => rw [hi] at hsv'; cases hsv'
              | some fi =>
                  cases fi with
                  | var _ | bot | top | neg _ | and _ _ | or _ _ => rw [hi] at hsv'; cases hsv'
                  | imp ant c =>
                      cases hj : getElem? ((π.steps.take k).map DAGStep.formula) j with
                      | none => rw [hi, hj] at hsv'; cases hsv'
                      | some fj =>
                          rw [hi, hj] at hsv'; simp only [decide_eq_true_eq] at hsv'
                          obtain ⟨rfl, rfl⟩ := hsv'
                          have hil : i < k := by
                            by_contra hge
                            rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
                          have hjl : j < k := by
                            by_contra hge
                            rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
                          have hfi : (π.steps[i]'(by omega)).formula = .imp ant c := by
                            rw [List.getElem?_map, List.getElem?_take_of_lt hil,
                              List.getElem?_eq_getElem (by omega)] at hi; simpa using hi
                          have hfj : (π.steps[j]'(by omega)).formula = ant := by
                            rw [List.getElem?_map, List.getElem?_take_of_lt hjl,
                              List.getElem?_eq_getElem (by omega)] at hj; simpa using hj
                          have hseqI := hMap i hil; rw [hfi] at hseqI
                          have hseqJ := hMap j hjl; rw [hfj] at hseqJ
                          have hantSz : ant.bSize ≤ π.dagSize := by
                            have := π.line_bSize_le_dagSize (k := j) (by omega); rwa [hfj] at this
                          have hconclSz : c.bSize ≤ π.dagSize := by
                            simpa [hsdef, DAGStep.formula] using hssz
                          let A := bformToLK n ant; let B := bformToLK n c
                          have hAl := bformToLK_size_le n ant; have hBl := bformToLK_size_le n c
                          obtain ⟨hvc, hsc, hzc⟩ := treeLK_contra_spec A [] []
                          obtain ⟨b1, j1, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b _ hvc
                          rw [hsc] at h1s
                          obtain ⟨b2, j2, h2o, h2s, h2z⟩ := lkBuf_push_cut b1 (idxMap j) j1 A _ _
                            ⟨[A.neg], []⟩ (h1o _ _ hseqJ) h1s (fun _ h => by cases h)
                            (fun _ h => Or.inl (List.mem_singleton.mp h))
                            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
                            (fun _ h => by cases h)
                          obtain ⟨hvi, hsi, hzi⟩ := treeLK_id_spec B [] []
                          obtain ⟨b3, j3, h3o, h3s, h3z⟩ := lkBuf_pushTree_any b2 _ hvi
                          rw [hsi] at h3s
                          have hv4 : (BDKSepLKStep.orL j2 j3 A.neg B ⟨[.or A.neg B], [B]⟩).isValid
                              (b3.steps.map BDKSepLKStep.sequent) = true := by
                            have h23 := h3o _ _ h2s; dsimp only [LKBuf.seqAt] at h23 h3s
                            simp only [BDKSepLKStep.isValid, h23, h3s, Bool.and_eq_true,
                              decide_eq_true_eq, listSubBool_eq_true_iff]
                            exact ⟨⟨⟨⟨List.mem_cons_self,
                              fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self⟩,
                              fun _ h => by cases h⟩,
                              fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self⟩,
                              fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self⟩
                          obtain ⟨b4, j4, h4o, h4s, h4z⟩ := lkBuf_push_any b3 _ hv4
                          obtain ⟨b5, j5, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 (idxMap i) j4 (.or A.neg B)
                            _ _ ⟨[], [B]⟩ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hseqI)))) h4s
                            (fun _ h => by cases h) (fun _ h => Or.inl (List.mem_singleton.mp h))
                            (fun _ h => Or.inl (List.mem_singleton.mp h)) (fun _ h => h)
                          refine ⟨b5, j5,
                            fun _ _ hm => h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm)))), h5s, ?_⟩
                          simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil,
                            List.sum_cons, List.sum_nil, Nat.add_zero, BDKLKForm.size,
                            BDKLKForm.size_neg] at hzc hzi h1z h2z h3z h4z h5z; nlinarith
        obtain ⟨b', idx, hold, hseq, hsz⟩ := hstep
        refine ⟨b', fun i => if i = k then idx else idxMap i, fun i hi => ?_, ?_⟩
        · by_cases heq : i = k
          · subst heq; simp only [↓reduceIte]; exact hseq
          · simp only [heq, ↓reduceIte]; exact hold _ _ (hMap i (by omega))
        · have hr : 50 * (k + 1) * (π.dagSize + 2) ^ 2 =
              50 * k * (π.dagSize + 2) ^ 2 + 50 * (π.dagSize + 2) ^ 2 := by ring
          omega
  obtain ⟨b1, idxMap, hMap, hb1z⟩ := hSim π.steps.length (Nat.le_refl _)
  have hpos := list_length_pos_of_ne_nil π.nonempty
  have hlast : b1.seqAt (idxMap (π.steps.length - 1)) =
      some ⟨[], [(bformToLK n (cnfToBalBForm cnf)).neg]⟩ := by
    have h1 := hMap (π.steps.length - 1) (by omega)
    have h2 : (π.steps[π.steps.length - 1]'(by omega)).formula = .neg (cnfToBalBForm cnf) := by
      rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]
    rwa [h2] at h1
  obtain ⟨b2, iCnf, h2o, h2s, h2z⟩ := lkBuf_cnf_to_balBForm cnf b1
  let C := bformToLK n (cnfToBalBForm cnf)
  obtain ⟨hvc, hsc, hzc⟩ := treeLK_contra_spec C [] []
  obtain ⟨b3, j3, h3o, h3s, h3z⟩ := lkBuf_pushTree_any b2 _ hvc; rw [hsc] at h3s
  obtain ⟨b4, j4, h4o, h4s, h4z⟩ := lkBuf_push_cut b3 iCnf j3 C _ _
    ⟨C.neg :: cnf.map clauseToBDKLK, []⟩ (h3o _ _ h2s) h3s
    (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => Or.inl (List.mem_singleton.mp h))
    (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => by cases h)
  obtain ⟨b5, j5, _, h5s, h5z⟩ := lkBuf_push_cut b4 (idxMap (π.steps.length - 1)) j4 C.neg _ _
    (cnfLKSeq cnf) (h4o _ _ (h3o _ _ (h2o _ _ hlast))) h4s (fun _ h => by cases h)
    (fun _ h => Or.inl (List.mem_singleton.mp h))
    (fun X hX => by simp only [List.mem_cons, cnfLKSeq] at hX ⊢; tauto) (fun _ h => by cases h)
  refine ⟨lkBuf_toProof b5 h5s, ?_⟩
  dsimp only [lkCNFSystem, dagFregeCNFSystem]; rw [lkBuf_toProof_size b5 h5s]
  have hlenLe := π.length_le_dagSize
  have hCsz : C.size ≤ π.dagSize := by
    have h1 := π.line_bSize_le_dagSize (k := π.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq] at h1
    have h2 := bformToLK_size_le n (cnfToBalBForm cnf)
    dsimp only [BForm.bSize] at h1; dsimp only [C]; omega
  have hΓsz := cnfLKSeq_size_le cnf
  set Z := π.dagSize + cnfSize cnf + n + 2
  have hZpos : 1 ≤ Z := by dsimp [Z]; omega
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  have hZ3 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZpos (by omega)
  have hZ4 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZpos (by omega)
  have hZ5 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZpos (by omega)
  have hb1' : b1.size ≤ 50 * Z ^ 3 := by
    have h1 := Nat.mul_le_mul (show 50 * π.steps.length ≤ 50 * Z by omega)
      (Nat.pow_le_pow_left (show π.dagSize + 2 ≤ Z by omega) 2)
    have hr : 50 * Z * Z ^ 2 = 50 * Z ^ 3 := by ring
    omega
  have hb2' : b2.size ≤ b1.size + 1200 * Z ^ 5 := by
    have := Nat.pow_le_pow_left (show cnfSize cnf + 2 ≤ Z by omega) 5; omega
  have hzc' : (treeLK_contra C [] []).size ≤ 12 * Z ^ 2 := by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hzc
    have hCZ : C.size ≤ Z := by dsimp [Z]; omega
    nlinarith
  simp only [cnfLKSeq, BDKSeq.size, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, BDKLKForm.size_neg] at h4z h5z hΓsz ⊢
  omega

/-! ### Part 2B: `DAGFrege` Polynomially Simulates `LK` (`dagFrege_p_simulates_lk`) -/

/-- Translate a `BDKLKForm n` into a `BForm`. -/
def lkToBForm {n : Nat} : BDKLKForm n → BForm
  | .const false => .bot
  | .const true => .top
  | .atom p => litToBForm p
  | .and A B => .and (lkToBForm A) (lkToBForm B)
  | .or A B => .or (lkToBForm A) (lkToBForm B)

private theorem lkToBForm_bSize_le {n : Nat} : ∀ A : BDKLKForm n, (lkToBForm A).bSize ≤ 2 * A.size
  | .const false | .const true => by simp [lkToBForm, BForm.bSize, BDKLKForm.size]
  | .atom p => by dsimp only [lkToBForm, litToBForm, BDKLKForm.size]; cases p.sign <;> simp [BForm.bSize]
  | .and A B | .or A B => by
      have := lkToBForm_bSize_le A; have := lkToBForm_bSize_le B
      simp only [lkToBForm, BForm.bSize, BDKLKForm.size]; omega

/-- Right-associated conjunction of a list of `BForm`s. -/
def listAnd : List BForm → BForm
  | [] => .top
  | x :: xs => .and x (listAnd xs)

/-- Right-associated disjunction of a list of `BForm`s. -/
def listOr : List BForm → BForm
  | [] => .bot
  | x :: xs => .or x (listOr xs)

/-- Implicational translation `⋀ Γ → ⋁ Δ` of a `BDKSeq (BDKLKForm n)` into `BForm`. -/
def seqToBForm {n : Nat} (S : BDKSeq (BDKLKForm n)) : BForm :=
  .imp (listAnd (S.ant.map lkToBForm)) (listOr (S.suc.map lkToBForm))

private theorem listAnd_bSize_le : ∀ xs : List BForm, (listAnd xs).bSize ≤ (xs.map BForm.bSize).sum + xs.length + 1
  | [] => by simp [listAnd, BForm.bSize]
  | x :: xs => by have := listAnd_bSize_le xs; simp [listAnd, BForm.bSize]; omega

private theorem listOr_bSize_le : ∀ xs : List BForm, (listOr xs).bSize ≤ (xs.map BForm.bSize).sum + xs.length + 1
  | [] => by simp [listOr, BForm.bSize]
  | x :: xs => by have := listOr_bSize_le xs; simp [listOr, BForm.bSize]; omega

private theorem map_lkToBForm_sum_le {n : Nat} :
    ∀ xs : List (BDKLKForm n), ((xs.map lkToBForm).map BForm.bSize).sum + xs.length ≤
      3 * (xs.map BDKLKForm.size).sum
  | [] => by simp
  | x :: xs => by
      have h1 := lkToBForm_bSize_le x; have h2 := x.size_pos; have h3 := map_lkToBForm_sum_le xs
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem seqToBForm_bSize_le {n : Nat} (S : BDKSeq (BDKLKForm n)) :
    (seqToBForm S).bSize ≤ 3 * S.size BDKLKForm.size + 3 := by
  have ha := listAnd_bSize_le (S.ant.map lkToBForm)
  have hs := listOr_bSize_le (S.suc.map lkToBForm)
  have hma := map_lkToBForm_sum_le S.ant; have hms := map_lkToBForm_sum_le S.suc
  rw [List.length_map] at ha hs
  simp only [seqToBForm, BForm.bSize, BDKSeq.size]; omega

private theorem tfListAndProj : ∀ (xs : List BForm) (φ : BForm), φ ∈ xs →
    ∃ π : TreeFregeProof (.imp (listAnd xs) φ), π.treeSize ≤ 30 * (xs.length + 1) * ((listAnd xs).bSize + 2) := by
  intro xs; induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
      intro φ hφ
      by_cases heq : φ = x
      · subst heq
        refine ⟨.ax (.axAndEL φ (listAnd rest)), ?_⟩
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, listAnd, BForm.bSize, List.length_cons]
        have := φ.bSize_pos; nlinarith
      · have hmem : φ ∈ rest := (List.mem_cons.mp hφ).resolve_left heq
        obtain ⟨π, hsz⟩ := ih φ hmem
        refine ⟨tfSyl (.ax (.axAndER x (listAnd rest))) π, ?_⟩
        have h1 := tfSyl_size (.ax (.axAndER x (listAnd rest))) π
        have hφle : φ.bSize ≤ (listAnd rest).bSize := by
          have : ∀ ys : List BForm, φ ∈ ys → φ.bSize ≤ (listAnd ys).bSize := by
            intro ys hy; induction ys with
            | nil => cases hy
            | cons a as iha =>
                rcases List.mem_cons.mp hy with rfl | ht
                · simp only [listAnd, BForm.bSize]; omega
                · have := iha ht; simp only [listAnd, BForm.bSize]; omega
          exact this rest hmem
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, listAnd, BForm.bSize, List.length_cons] at h1 ⊢
        nlinarith

private theorem tfListOrInj : ∀ (xs : List BForm) (φ : BForm), φ ∈ xs →
    ∃ π : TreeFregeProof (.imp φ (listOr xs)), π.treeSize ≤ 30 * (xs.length + 1) * ((listOr xs).bSize + 2) := by
  intro xs; induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
      intro φ hφ
      by_cases heq : φ = x
      · subst heq
        refine ⟨.ax (.axOrIL φ (listOr rest)), ?_⟩
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, listOr, BForm.bSize, List.length_cons]
        have := φ.bSize_pos; nlinarith
      · have hmem : φ ∈ rest := (List.mem_cons.mp hφ).resolve_left heq
        obtain ⟨π, hsz⟩ := ih φ hmem
        refine ⟨tfSyl π (.ax (.axOrIR x (listOr rest))), ?_⟩
        have h1 := tfSyl_size π (.ax (.axOrIR x (listOr rest)))
        have hφle : φ.bSize ≤ (listOr rest).bSize := by
          have : ∀ ys : List BForm, φ ∈ ys → φ.bSize ≤ (listOr ys).bSize := by
            intro ys hy; induction ys with
            | nil => cases hy
            | cons a as iha =>
                rcases List.mem_cons.mp hy with rfl | ht
                · simp only [listOr, BForm.bSize]; omega
                · have := iha ht; simp only [listOr, BForm.bSize]; omega
          exact this rest hmem
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, listOr, BForm.bSize, List.length_cons] at h1 ⊢
        nlinarith

private theorem tfListAndGen (G : BForm) : ∀ (xs : List BForm) (B : Nat),
    (∀ φ ∈ xs, ∃ π : TreeFregeProof (.imp G φ), π.treeSize ≤ B) →
    ∃ π : TreeFregeProof (.imp G (listAnd xs)),
      π.treeSize ≤ (xs.length + 1) * (B + 60 * (G.bSize + (listAnd xs).bSize + 2)) := by
  intro xs; induction xs with
  | nil =>
      intro B _; refine ⟨tfWeaken G (.ax .axTop), ?_⟩
      have := tfWeaken_size G (.ax .axTop)
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, listAnd, BForm.bSize, List.length_nil] at this ⊢
      omega
  | cons x rest ih =>
      intro B hB
      obtain ⟨πx, hzx⟩ := hB x List.mem_cons_self
      obtain ⟨πr, hzr⟩ := ih B (fun φ hφ => hB φ (List.mem_cons_of_mem _ hφ))
      refine ⟨tfAndI_under πx πr, ?_⟩
      have h1 := tfAndI_under_size πx πr
      have h2 := Nat.le_trans hzr (Nat.mul_le_mul_left _
        (show B + 60 * (G.bSize + (listAnd rest).bSize + 2) ≤
          B + 60 * (G.bSize + (listAnd (x :: rest)).bSize + 2) by
          simp only [listAnd, BForm.bSize]; omega))
      simp only [listAnd, BForm.bSize, List.length_cons, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega

private theorem tfListOrGen (Q : BForm) : ∀ (xs : List BForm) (B : Nat),
    (∀ φ ∈ xs, ∃ π : TreeFregeProof (.imp φ Q), π.treeSize ≤ B) →
    ∃ π : TreeFregeProof (.imp (listOr xs) Q),
      π.treeSize ≤ (xs.length + 1) * (B + 20 * ((listOr xs).bSize + Q.bSize + 2)) := by
  intro xs; induction xs with
  | nil =>
      intro B _; refine ⟨.ax (.axBotE Q), ?_⟩
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, listOr, BForm.bSize, List.length_nil]; omega
  | cons x rest ih =>
      intro B hB
      obtain ⟨πx, hzx⟩ := hB x List.mem_cons_self
      obtain ⟨πr, hzr⟩ := ih B (fun φ hφ => hB φ (List.mem_cons_of_mem _ hφ))
      refine ⟨tfOrE πx πr, ?_⟩
      have h1 := tfOrE_size πx πr
      have h2 := Nat.le_trans hzr (Nat.mul_le_mul_left _
        (show B + 20 * ((listOr rest).bSize + Q.bSize + 2) ≤
          B + 20 * ((listOr (x :: rest)).bSize + Q.bSize + 2) by
          simp only [listOr, BForm.bSize]; omega))
      simp only [listOr, BForm.bSize, List.length_cons, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega

private theorem tfImpCong {P Q P' Q' : BForm}
    (hP : TreeFregeProof (.imp P' P)) (hQ : TreeFregeProof (.imp Q Q')) :
    ∃ π : TreeFregeProof (.imp (.imp P Q) (.imp P' Q')),
      π.treeSize ≤ hP.treeSize + hQ.treeSize + 200 * (P.bSize + Q.bSize + P'.bSize + Q'.bSize + 5) := by
  let h1 := tfMP_under (.ax (.axAndEL (.imp P Q) P')) (tfSyl (.ax (.axAndER (.imp P Q) P')) hP)
  refine ⟨tfCurry (tfSyl h1 hQ), ?_⟩
  have s1 := tfCurry_size (tfSyl h1 hQ); have s2 := tfSyl_size h1 hQ
  have s3 := tfMP_under_size (.ax (.axAndEL (.imp P Q) P')) (tfSyl (.ax (.axAndER (.imp P Q) P')) hP)
  have s4 := tfSyl_size (.ax (.axAndER (.imp P Q) P')) hP
  simp only [h1, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at s1 s2 s3 s4 ⊢; omega

private theorem tfCutCombinator (A₁ B₁ A₂ B₂ A B X : BForm)
    (hA1 : TreeFregeProof (.imp A A₁)) (hB1 : TreeFregeProof (.imp B₁ (.or X B)))
    (hA2 : TreeFregeProof (.imp (.and X A) A₂)) (hB2 : TreeFregeProof (.imp B₂ B)) :
    ∃ π : TreeFregeProof (.imp (.imp A₁ B₁) (.imp (.imp A₂ B₂) (.imp A B))),
      π.treeSize ≤ hA1.treeSize + hB1.treeSize + hA2.treeSize + hB2.treeSize +
        600 * (A₁.bSize + B₁.bSize + A₂.bSize + B₂.bSize + A.bSize + B.bSize + X.bSize + 10) := by
  let H1 := BForm.imp A₁ B₁; let H2 := BForm.imp A₂ B₂; let G := BForm.and (.and H1 H2) A
  let pH1 : TreeFregeProof (.imp G H1) := tfSyl (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndEL H1 H2))
  let pH2 : TreeFregeProof (.imp G H2) := tfSyl (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndER H1 H2))
  let pA : TreeFregeProof (.imp G A) := .ax (.axAndER (.and H1 H2) A)
  let pB1 := tfMP_under pH1 (tfSyl pA hA1)
  let pOr : TreeFregeProof (.imp G (.or X B)) := tfSyl pB1 hB1
  let q1 := tfSyl (.ax (.axAndEL G X)) pH2
  let q2 := tfAndI_under (.ax (.axAndER G X)) (tfSyl (.ax (.axAndEL G X)) pA)
  let q3 := tfMP_under q1 (tfSyl q2 hA2)
  let pXB : TreeFregeProof (.imp G (.imp X B)) := tfCurry (tfSyl q3 hB2)
  let pOrB' : TreeFregeProof (.imp G (.imp (.or X B) B)) :=
    tfMP_under (tfSyl pXB (.ax (.axOrE X B B))) (tfWeaken G (tfId B))
  let pFin := tfCurry (tfCurry (tfMP_under pOrB' pOr))
  refine ⟨pFin, ?_⟩
  have s0 := tfCurry_size (tfCurry (tfMP_under pOrB' pOr))
  have s1 := tfCurry_size (tfMP_under pOrB' pOr); have s2 := tfMP_under_size pOrB' pOr
  have s3 := tfMP_under_size (tfSyl pXB (.ax (.axOrE X B B))) (tfWeaken G (tfId B))
  have s4 := tfSyl_size pXB (.ax (.axOrE X B B)); have s5 := tfWeaken_size G (tfId B)
  have s6 := tfId_size B; have s7 := tfCurry_size (tfSyl q3 hB2); have s8 := tfSyl_size q3 hB2
  have s9 := tfMP_under_size q1 (tfSyl q2 hA2); have s10 := tfSyl_size (.ax (.axAndEL G X)) pH2
  have s11 := tfSyl_size q2 hA2
  have s12 := tfAndI_under_size (.ax (.axAndER G X)) (tfSyl (.ax (.axAndEL G X)) pA)
  have s13 := tfSyl_size (.ax (.axAndEL G X)) pA; have s14 := tfSyl_size pB1 hB1
  have s15 := tfMP_under_size pH1 (tfSyl pA hA1); have s16 := tfSyl_size pA hA1
  have s17 := tfSyl_size (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndEL H1 H2))
  have s18 := tfSyl_size (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndER H1 H2))
  simp only [pOrB', pXB, q3, q2, q1, pOr, pB1, pH1, pH2, pA, G, H1, H2,
    TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
  simp only [pFin, pOrB', pXB, q3, q2, q1, pOr, pB1, pH1, pH2, pA, G, H1, H2,
    TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at s10 s11 s12 s13 s14 s15 s16 s17 s18 ⊢
  omega

private theorem tfAndRCombinator (A X Y R : BForm) (hXY : TreeFregeProof (.imp (.and X Y) R)) :
    ∃ π : TreeFregeProof (.imp (.imp A (.or X R)) (.imp (.imp A (.or Y R)) (.imp A R))),
      π.treeSize ≤ hXY.treeSize + 1500 * (A.bSize + X.bSize + Y.bSize + R.bSize + 10) := by
  let h1 := tfCurry hXY
  let h2 := tfMP_under (tfSyl h1 (.ax (.axOrE Y R R))) (tfWeaken X (tfId R))
  let h3 := tfOrE h2 (.ax (.axK R (.or Y R)))
  let H1 := BForm.imp A (.or X R); let H2 := BForm.imp A (.or Y R); let G := BForm.and (.and H1 H2) A
  let pH1 : TreeFregeProof (.imp G H1) := tfSyl (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndEL H1 H2))
  let pH2 : TreeFregeProof (.imp G H2) := tfSyl (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndER H1 H2))
  let pA : TreeFregeProof (.imp G A) := .ax (.axAndER (.and H1 H2) A)
  let pOut := tfMP_under (tfSyl (tfMP_under pH1 pA) h3) (tfMP_under pH2 pA)
  refine ⟨tfCurry (tfCurry pOut), ?_⟩
  have s0 := tfCurry_size (tfCurry pOut); have s1 := tfCurry_size pOut
  have s2 := tfMP_under_size (tfSyl (tfMP_under pH1 pA) h3) (tfMP_under pH2 pA)
  have s3 := tfSyl_size (tfMP_under pH1 pA) h3; have s4 := tfMP_under_size pH1 pA
  have s5 := tfMP_under_size pH2 pA
  have s6 := tfSyl_size (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndEL H1 H2))
  have s7 := tfSyl_size (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndER H1 H2))
  have s8 := tfOrE_size h2 (.ax (.axK R (.or Y R)))
  have s9 := tfMP_under_size (tfSyl h1 (.ax (.axOrE Y R R))) (tfWeaken X (tfId R))
  have s10 := tfSyl_size h1 (.ax (.axOrE Y R R)); have s11 := tfCurry_size hXY
  have s12 := tfWeaken_size X (tfId R); have s13 := tfId_size R
  simp only [pOut, pH1, pH2, pA, h3, h2, h1, G, H1, H2, TreeFregeProof.treeSize,
    FregeAxiom.formula, BForm.bSize] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 ⊢
  omega

private theorem tfOrLCombinator (A X Y R : BForm) (hXY : TreeFregeProof (.imp A (.or X Y))) :
    ∃ π : TreeFregeProof (.imp (.imp (.and X A) R) (.imp (.imp (.and Y A) R) (.imp A R))),
      π.treeSize ≤ hXY.treeSize + 3000 * (A.bSize + X.bSize + Y.bSize + R.bSize + 10) := by
  let H1 := BForm.imp (.and X A) R; let H2 := BForm.imp (.and Y A) R
  let G := BForm.and (.and H1 H2) A
  let pH1 : TreeFregeProof (.imp G H1) := tfSyl (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndEL H1 H2))
  let pH2 : TreeFregeProof (.imp G H2) := tfSyl (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndER H1 H2))
  let pA : TreeFregeProof (.imp G A) := .ax (.axAndER (.and H1 H2) A)
  let qX := tfAndI_under (.ax (.axAndER G X)) (tfSyl (.ax (.axAndEL G X)) pA)
  let qY := tfAndI_under (.ax (.axAndER G Y)) (tfSyl (.ax (.axAndEL G Y)) pA)
  let pXR := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL G X)) pH1) qX)
  let pYR := tfCurry (tfMP_under (tfSyl (.ax (.axAndEL G Y)) pH2) qY)
  let pOrR := tfMP_under (tfSyl pXR (.ax (.axOrE X Y R))) pYR
  let pOut := tfMP_under pOrR (tfSyl pA hXY)
  refine ⟨tfCurry (tfCurry pOut), ?_⟩
  have s0 := tfCurry_size (tfCurry pOut); have s1 := tfCurry_size pOut
  have s2 := tfMP_under_size pOrR (tfSyl pA hXY); have s3 := tfSyl_size pA hXY
  have s4 := tfMP_under_size (tfSyl pXR (.ax (.axOrE X Y R))) pYR
  have s5 := tfSyl_size pXR (.ax (.axOrE X Y R))
  have s6 := tfCurry_size (tfMP_under (tfSyl (.ax (.axAndEL G X)) pH1) qX)
  have s7 := tfMP_under_size (tfSyl (.ax (.axAndEL G X)) pH1) qX
  have s8 := tfSyl_size (.ax (.axAndEL G X)) pH1
  have s9 := tfAndI_under_size (.ax (.axAndER G X)) (tfSyl (.ax (.axAndEL G X)) pA)
  have s10 := tfSyl_size (.ax (.axAndEL G X)) pA
  have s11 := tfCurry_size (tfMP_under (tfSyl (.ax (.axAndEL G Y)) pH2) qY)
  have s12 := tfMP_under_size (tfSyl (.ax (.axAndEL G Y)) pH2) qY
  have s13 := tfSyl_size (.ax (.axAndEL G Y)) pH2
  have s14 := tfAndI_under_size (.ax (.axAndER G Y)) (tfSyl (.ax (.axAndEL G Y)) pA)
  have s15 := tfSyl_size (.ax (.axAndEL G Y)) pA
  have s16 := tfSyl_size (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndEL H1 H2))
  have s17 := tfSyl_size (.ax (.axAndEL (.and H1 H2) A)) (.ax (.axAndER H1 H2))
  simp only [pOut, pOrR, pXR, pYR, qX, qY, pH1, pH2, pA, G, H1, H2, TreeFregeProof.treeSize,
    FregeAxiom.formula, BForm.bSize] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
  simp only [pOut, pOrR, pXR, pYR, qX, qY, pH1, pH2, pA, G, H1, H2, TreeFregeProof.treeSize,
    FregeAxiom.formula, BForm.bSize] at s10 s11 s12 s13 s14 s15 s16 s17 ⊢
  omega

/-- Helper: in `TreeFregeProof`, `litToBForm p → lkToBForm (clauseToBDKLK C)` when `p ∈ C`. -/
private theorem tfLitToClause {n : Nat} : ∀ (C : Clause n) (p : Lit n), p ∈ C →
    ∃ π : TreeFregeProof (.imp (litToBForm p) (lkToBForm (clauseToBDKLK C))),
      π.treeSize ≤ 60 * (C.length + 1) ^ 2 := by
  intro C; induction C with
  | nil => intro _ h; cases h
  | cons q qs ih =>
      intro p hp
      cases qs with
      | nil =>
          obtain rfl := List.mem_singleton.mp hp
          have h1 := tfId_size (litToBForm p)
          have h2 : (litToBForm p).bSize ≤ 2 := by dsimp [litToBForm]; cases p.sign <;> simp [BForm.bSize]
          exact ⟨tfId (litToBForm p), Nat.le_trans h1 (by simp only [List.length_singleton]; omega)⟩
      | cons r rs =>
          have hcl : clauseToBDKLK (q :: r :: rs) = .or (.atom q) (clauseToBDKLK (r :: rs)) := by
            simp [clauseToBDKLK, lkOrList]
          have hszR : (lkToBForm (clauseToBDKLK (r :: rs))).bSize ≤ 4 * (r :: rs).length + 2 := by
            have := lkToBForm_bSize_le (clauseToBDKLK (r :: rs))
            have := size_clauseToBDKLK_le (r :: rs); omega
          have hqsz : (litToBForm q).bSize ≤ 2 := by dsimp [litToBForm]; cases q.sign <;> simp [BForm.bSize]
          have hpsz : (litToBForm p).bSize ≤ 2 := by dsimp [litToBForm]; cases p.sign <;> simp [BForm.bSize]
          rcases List.mem_cons.mp hp with rfl | hrest
          · rw [hcl]; dsimp only [lkToBForm]
            refine ⟨.ax (.axOrIL (litToBForm p) (lkToBForm (clauseToBDKLK (r :: rs)))), ?_⟩
            simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize,
              List.length_cons] at hszR hqsz ⊢; nlinarith
          · obtain ⟨π, hsz⟩ := ih p hrest
            rw [hcl]; dsimp only [lkToBForm]
            refine ⟨tfSyl π (.ax (.axOrIR (litToBForm q) (lkToBForm (clauseToBDKLK (r :: rs))))), ?_⟩
            have h1 := tfSyl_size π (.ax (.axOrIR (litToBForm q) (lkToBForm (clauseToBDKLK (r :: rs)))))
            simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, List.length_cons] at h1 hszR hsz ⊢
            have hr : 60 * (rs.length + 1 + 1 + 1) ^ 2 =
                60 * (rs.length + 1 + 1) ^ 2 + 120 * rs.length + 300 := by ring
            omega

/-- Helper: in `TreeFregeProof`, `clauseToBalBForm C → lkToBForm (clauseToBDKLK C)`. -/
private theorem tfBalOrToClause {n : Nat} (C : Clause n) :
    ∃ π : TreeFregeProof (.imp (clauseToBalBForm C) (lkToBForm (clauseToBDKLK C))),
      π.treeSize ≤ 250 * (C.length + 1) ^ 3 := by
  have hQsz : (lkToBForm (clauseToBDKLK C)).bSize ≤ 4 * C.length + 2 := by
    have := lkToBForm_bSize_le (clauseToBDKLK C); have := size_clauseToBDKLK_le C; omega
  have haux : ∀ (xs : List BForm), 1 ≤ xs.length → xs.length ≤ C.length →
      (∀ φ ∈ xs, ∃ p ∈ C, φ = litToBForm p) →
      ∃ π : TreeFregeProof (.imp (balOr xs) (lkToBForm (clauseToBDKLK C))),
        π.treeSize ≤ (2 * xs.length - 1) * (120 * (C.length + 1) ^ 2) := by
    intro xs
    induction hlen : xs.length using Nat.strongRecOn generalizing xs with
    | ind m ih =>
        intro hpos hle hxs
        cases xs with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons a rest =>
            cases rest with
            | nil =>
                obtain ⟨p, hp, rfl⟩ := hxs a List.mem_cons_self
                obtain ⟨π, hsz⟩ := tfLitToClause C p hp
                have hb : balOr [litToBForm p] = litToBForm p := by rw [balOr.eq_def]
                rw [hb, ← hlen]
                exact ⟨π, by simp only [List.length_singleton]; nlinarith⟩
            | cons b tl =>
                let l := a :: b :: tl; let half := l.length / 2
                have hll : l.length ≤ C.length := by rw [hlen]; exact hle
                have hlt1 : (l.take half).length < m := by rw [← hlen, List.length_take]; dsimp [l, half]; omega
                have hlt2 : (l.drop half).length < m := by rw [← hlen, List.length_drop]; dsimp [l, half]; omega
                have hp1 : 1 ≤ (l.take half).length := by rw [List.length_take]; dsimp [l, half]; omega
                have hp2 : 1 ≤ (l.drop half).length := by rw [List.length_drop]; dsimp [l, half]; omega
                have hsp : l = l.take half ++ l.drop half := (List.take_append_drop half l).symm
                have hxsL : ∀ φ ∈ l.take half, ∃ p ∈ C, φ = litToBForm p := fun φ hφ =>
                  hxs φ (by show φ ∈ l; rw [hsp]; exact List.mem_append_left _ hφ)
                have hxsR : ∀ φ ∈ l.drop half, ∃ p ∈ C, φ = litToBForm p := fun φ hφ =>
                  hxs φ (by show φ ∈ l; rw [hsp]; exact List.mem_append_right _ hφ)
                obtain ⟨π1, hz1⟩ := ih _ hlt1 (l.take half) rfl hp1
                  (by rw [List.length_take]; omega) hxsL
                obtain ⟨π2, hz2⟩ := ih _ hlt2 (l.drop half) rfl hp2
                  (by rw [List.length_drop]; omega) hxsR
                have hbal : balOr l = .or (balOr (l.take half)) (balOr (l.drop half)) := by rw [balOr.eq_def]
                rw [← hlen]
                change ∃ π : TreeFregeProof (.imp (balOr l) (lkToBForm (clauseToBDKLK C))),
                  π.treeSize ≤ (2 * l.length - 1) * (120 * (C.length + 1) ^ 2)
                rw [hbal]
                refine ⟨tfOrE π1 π2, ?_⟩
                have hs := tfOrE_size π1 π2
                have hlen12 : (l.take half).length + (l.drop half).length = l.length := by
                  rw [← List.length_append, ← hsp]
                have hsum : ∀ ys : List BForm, (∀ φ ∈ ys, ∃ p ∈ C, φ = litToBForm p) →
                    (balOr ys).bSize ≤ 4 * ys.length + 1 := by
                  intro ys hys; have h1 := balOr_bSize_le ys
                  have h2 : (ys.map BForm.bSize).sum ≤ 2 * ys.length := by
                    clear h1; induction ys with
                    | nil => simp
                    | cons y yr ihy =>
                        obtain ⟨p, _, rfl⟩ := hys y List.mem_cons_self
                        have hp : (litToBForm p).bSize ≤ 2 := by dsimp [litToBForm]; cases p.sign <;> simp [BForm.bSize]
                        have hr := ihy (fun φ hφ => hys φ (List.mem_cons_of_mem _ hφ))
                        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
                  omega
                have hb1 := hsum (l.take half) hxsL
                have hb2 := hsum (l.drop half) hxsR
                set M := 120 * (C.length + 1) ^ 2
                have hcomb : (2 * (l.take half).length - 1) * M + (2 * (l.drop half).length - 1) * M + M =
                    (2 * l.length - 1) * M := by
                  have : (2 * (l.take half).length - 1) + (2 * (l.drop half).length - 1) + 1 =
                      2 * l.length - 1 := by omega
                  rw [← this]; ring
                have hextra : 6 * (balOr (l.take half)).bSize + 6 * (balOr (l.drop half)).bSize +
                    8 * (lkToBForm (clauseToBDKLK C)).bSize + 15 ≤ M := by
                  dsimp only [M]; nlinarith
                rw [← hcomb]; omega
  cases C with
  | nil =>
      have h1 : clauseToBalBForm ([] : Clause n) = .bot := by
        dsimp only [clauseToBalBForm, List.map_nil]; rw [balOr.eq_def]; rfl
      have h2 : lkToBForm (clauseToBDKLK ([] : Clause n)) = .bot := rfl
      rw [h1, h2]
      exact ⟨.ax (.axBotE .bot), by simp [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]⟩
  | cons p ps =>
      obtain ⟨π, hsz⟩ := haux ((p :: ps).map litToBForm) (by simp) (by simp)
        (fun φ hφ => by obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hφ; exact ⟨l, hl, rfl⟩)
      refine ⟨π, ?_⟩
      rw [List.length_map] at hsz
      have h1 : (2 * (p :: ps).length - 1) * (120 * ((p :: ps).length + 1) ^ 2) ≤
          2 * ((p :: ps).length + 1) * (120 * ((p :: ps).length + 1) ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hr : 2 * ((p :: ps).length + 1) * (120 * ((p :: ps).length + 1) ^ 2) =
          240 * ((p :: ps).length + 1) ^ 3 := by ring
      dsimp only [clauseToBalBForm] at hsz ⊢; omega

private theorem bSize_le_listOr_of_mem {φ : BForm} :
    ∀ {ys : List BForm}, φ ∈ ys → φ.bSize ≤ (listOr ys).bSize
  | [], h => by cases h
  | a :: as, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · simp only [listOr, BForm.bSize]; omega
      · have := bSize_le_listOr_of_mem ht; simp only [listOr, BForm.bSize]; omega

private theorem bSize_le_listAnd_of_mem {φ : BForm} :
    ∀ {ys : List BForm}, φ ∈ ys → φ.bSize ≤ (listAnd ys).bSize
  | [], h => by cases h
  | a :: as, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · simp only [listAnd, BForm.bSize]; omega
      · have := bSize_le_listAnd_of_mem ht; simp only [listAnd, BForm.bSize]; omega

private theorem dagApply1 (B : DAGBuilder) (i : Nat) {P Q : BForm}
    (hi : getElem? (B.steps.map DAGStep.formula) i = some P) (π : TreeFregeProof (.imp P Q)) :
    ∃ (B' : DAGBuilder) (idx : Nat),
      (∀ (k : Nat) (ψ : BForm), getElem? (B.steps.map DAGStep.formula) k = some ψ →
        getElem? (B'.steps.map DAGStep.formula) k = some ψ) ∧
      getElem? (B'.steps.map DAGStep.formula) idx = some Q ∧
      B'.size = B.size + π.treeSize + Q.bSize := by
  let r1 := B.embedTree π
  have h1 : ∀ (k : Nat) (ψ : BForm), getElem? (B.steps.map DAGStep.formula) k = some ψ →
      getElem? (r1.1.steps.map DAGStep.formula) k = some ψ := by
    intro k ψ hk; dsimp only [r1, DAGBuilder.embedTree, DAGBuilder.appendProof]
    rw [List.map_append]; exact getElem?_append_preserve _ _ hk
  let r2 := r1.1.pushMP r1.2 i P Q (B.embedTree_getElem? π) (h1 i P hi)
  refine ⟨r2.1, r2.2, fun k ψ hk => ?_, r1.1.pushMP_getElem? _ _ _ _ _ _, ?_⟩
  · dsimp only [r2, DAGBuilder.pushMP]; rw [List.map_append]
    exact getElem?_append_preserve _ _ (h1 k ψ hk)
  · have hs : r2.1.size = r1.1.size + Q.bSize := by
      simp [r2, DAGBuilder.pushMP, DAGBuilder.size, DAGStep.formula]
    rw [hs, B.embedTree_size]

private theorem dagApply2 (B : DAGBuilder) (i₁ i₂ : Nat) {P₁ P₂ Q : BForm}
    (h1 : getElem? (B.steps.map DAGStep.formula) i₁ = some P₁)
    (h2 : getElem? (B.steps.map DAGStep.formula) i₂ = some P₂)
    (π : TreeFregeProof (.imp P₁ (.imp P₂ Q))) :
    ∃ (B' : DAGBuilder) (idx : Nat),
      (∀ (k : Nat) (ψ : BForm), getElem? (B.steps.map DAGStep.formula) k = some ψ →
        getElem? (B'.steps.map DAGStep.formula) k = some ψ) ∧
      getElem? (B'.steps.map DAGStep.formula) idx = some Q ∧
      B'.size = B.size + π.treeSize + (BForm.imp P₂ Q).bSize + Q.bSize := by
  obtain ⟨B1, j1, ho1, hs1, hz1⟩ := dagApply1 B i₁ h1 π
  let r := B1.pushMP j1 i₂ P₂ Q hs1 (ho1 i₂ P₂ h2)
  refine ⟨r.1, r.2, fun k ψ hk => ?_, B1.pushMP_getElem? _ _ _ _ _ _, ?_⟩
  · dsimp only [r, DAGBuilder.pushMP]; rw [List.map_append]
    exact getElem?_append_preserve _ _ (ho1 k ψ hk)
  · have hs : r.1.size = B1.size + Q.bSize := by
      simp [r, DAGBuilder.pushMP, DAGBuilder.size, DAGStep.formula]
    rw [hs, hz1]

private theorem lkSeq_bSize_bounds {n : Nat} (M : Nat) (S : BDKSeq (BDKLKForm n))
    (hSM : S.size BDKLKForm.size ≤ M) :
    (listAnd (S.ant.map lkToBForm)).bSize ≤ 3 * M + 1 ∧
    (listOr (S.suc.map lkToBForm)).bSize ≤ 3 * M + 1 ∧
    S.ant.length ≤ M ∧ S.suc.length ≤ M := by
  have ha := listAnd_bSize_le (S.ant.map lkToBForm); have hs := listOr_bSize_le (S.suc.map lkToBForm)
  have hma := map_lkToBForm_sum_le S.ant; have hms := map_lkToBForm_sum_le S.suc
  rw [List.length_map] at ha hs
  have hlen : ∀ xs : List (BDKLKForm n), xs.length ≤ (xs.map BDKLKForm.size).sum := by
    intro xs; induction xs with | nil => simp | cons x xr ih => have := x.size_pos; simp; omega
  have h1 := hlen S.ant; have h2 := hlen S.suc; simp only [BDKSeq.size] at hSM; omega

private theorem tfSeqSubA {n : Nat} (M : Nat) (S₁ S₂ : BDKSeq (BDKLKForm n))
    (h1 : S₁.size BDKLKForm.size ≤ M) (h2 : S₂.size BDKLKForm.size ≤ M)
    (hsub : ∀ X ∈ S₁.ant, X ∈ S₂.ant) :
    ∃ π : TreeFregeProof (.imp (listAnd (S₂.ant.map lkToBForm)) (listAnd (S₁.ant.map lkToBForm))),
      π.treeSize ≤ 500 * (M + 2) ^ 3 := by
  obtain ⟨hA1, _, hlA1, _⟩ := lkSeq_bSize_bounds M S₁ h1
  obtain ⟨hA2, _, hlA2, _⟩ := lkSeq_bSize_bounds M S₂ h2
  obtain ⟨π, hsz⟩ := tfListAndGen (listAnd (S₂.ant.map lkToBForm)) (S₁.ant.map lkToBForm)
    (30 * (M + 1) * (3 * M + 3)) (fun φ hφ => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hφ
      obtain ⟨πp, hzp⟩ := tfListAndProj (S₂.ant.map lkToBForm) (lkToBForm X)
        (List.mem_map_of_mem (hsub X hX))
      rw [List.length_map] at hzp; exact ⟨πp, by nlinarith⟩)
  rw [List.length_map] at hsz; refine ⟨π, ?_⟩
  have := Nat.mul_le_mul (show S₁.ant.length + 1 ≤ M + 2 by omega)
    (show 30 * (M + 1) * (3 * M + 3) + 60 * ((listAnd (S₂.ant.map lkToBForm)).bSize +
      (listAnd (S₁.ant.map lkToBForm)).bSize + 2) ≤ 450 * (M + 2) ^ 2 by nlinarith)
  have hr : (M + 2) * (450 * (M + 2) ^ 2) = 450 * (M + 2) ^ 3 := by ring
  omega

private theorem tfSeqSubS {n : Nat} (M : Nat) (S₁ S₂ : BDKSeq (BDKLKForm n))
    (h1 : S₁.size BDKLKForm.size ≤ M) (h2 : S₂.size BDKLKForm.size ≤ M)
    (hsub : ∀ Y ∈ S₁.suc, Y ∈ S₂.suc) :
    ∃ π : TreeFregeProof (.imp (listOr (S₁.suc.map lkToBForm)) (listOr (S₂.suc.map lkToBForm))),
      π.treeSize ≤ 500 * (M + 2) ^ 3 := by
  obtain ⟨_, hS1, _, hlS1⟩ := lkSeq_bSize_bounds M S₁ h1
  obtain ⟨_, hS2, _, hlS2⟩ := lkSeq_bSize_bounds M S₂ h2
  obtain ⟨π, hsz⟩ := tfListOrGen (listOr (S₂.suc.map lkToBForm)) (S₁.suc.map lkToBForm)
    (30 * (M + 1) * (3 * M + 3)) (fun φ hφ => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hφ
      obtain ⟨πi, hzi⟩ := tfListOrInj (S₂.suc.map lkToBForm) (lkToBForm Y)
        (List.mem_map_of_mem (hsub Y hY))
      rw [List.length_map] at hzi; exact ⟨πi, by nlinarith⟩)
  rw [List.length_map] at hsz; refine ⟨π, ?_⟩
  have := Nat.mul_le_mul (show S₁.suc.length + 1 ≤ M + 2 by omega)
    (show 30 * (M + 1) * (3 * M + 3) + 20 * ((listOr (S₁.suc.map lkToBForm)).bSize +
      (listOr (S₂.suc.map lkToBForm)).bSize + 2) ≤ 450 * (M + 2) ^ 2 by nlinarith)
  have hr : (M + 2) * (450 * (M + 2) ^ 2) = 450 * (M + 2) ^ 3 := by ring
  omega

private theorem tfSeqOrLift {n : Nat} (M : Nat) (Z : BDKLKForm n) (S₀ S : BDKSeq (BDKLKForm n))
    (hZ : (lkToBForm Z).bSize ≤ 2 * M) (hM0 : S₀.size BDKLKForm.size ≤ M)
    (hMS : S.size BDKLKForm.size ≤ M) (hsub : ∀ W ∈ S₀.suc, W = Z ∨ W ∈ S.suc) :
    ∃ π : TreeFregeProof (.imp (listOr (S₀.suc.map lkToBForm))
      (.or (lkToBForm Z) (listOr (S.suc.map lkToBForm)))), π.treeSize ≤ 600 * (M + 2) ^ 3 := by
  obtain ⟨_, hS0, _, hlS0⟩ := lkSeq_bSize_bounds M S₀ hM0
  obtain ⟨_, hS, _, hlS⟩ := lkSeq_bSize_bounds M S hMS
  obtain ⟨π, hz⟩ := tfListOrGen (.or (lkToBForm Z) (listOr (S.suc.map lkToBForm)))
    (S₀.suc.map lkToBForm) (30 * (M + 1) * (3 * M + 3) + 20 * (5 * M + 10)) (fun φ hφ => by
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hφ
      rcases hsub W hW with rfl | hWs
      · refine ⟨.ax (.axOrIL (lkToBForm W) (listOr (S.suc.map lkToBForm))), ?_⟩
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; nlinarith
      · obtain ⟨πi, hzi⟩ := tfListOrInj (S.suc.map lkToBForm) (lkToBForm W) (List.mem_map_of_mem hWs)
        rw [List.length_map] at hzi
        refine ⟨tfSyl πi (.ax (.axOrIR (lkToBForm Z) (listOr (S.suc.map lkToBForm)))), ?_⟩
        have hsy := tfSyl_size πi (.ax (.axOrIR (lkToBForm Z) (listOr (S.suc.map lkToBForm))))
        have hWle := bSize_le_listOr_of_mem (List.mem_map_of_mem (f := lkToBForm) hWs)
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at hsy; nlinarith)
  rw [List.length_map] at hz; refine ⟨π, ?_⟩
  have := Nat.mul_le_mul (show S₀.suc.length + 1 ≤ M + 2 by omega)
    (show 30 * (M + 1) * (3 * M + 3) + 20 * (5 * M + 10) +
      20 * ((listOr (S₀.suc.map lkToBForm)).bSize +
        (BForm.or (lkToBForm Z) (listOr (S.suc.map lkToBForm))).bSize + 2) ≤
      600 * (M + 2) ^ 2 by simp only [BForm.bSize]; nlinarith)
  have hr : (M + 2) * (600 * (M + 2) ^ 2) = 600 * (M + 2) ^ 3 := by ring
  omega

private theorem tfSeqAndLift {n : Nat} (M : Nat) (Z : BDKLKForm n) (S₀ S : BDKSeq (BDKLKForm n))
    (hZ : (lkToBForm Z).bSize ≤ 2 * M) (hM0 : S₀.size BDKLKForm.size ≤ M)
    (hMS : S.size BDKLKForm.size ≤ M) (hsub : ∀ W ∈ S₀.ant, W = Z ∨ W ∈ S.ant) :
    ∃ π : TreeFregeProof (.imp (.and (lkToBForm Z) (listAnd (S.ant.map lkToBForm)))
      (listAnd (S₀.ant.map lkToBForm))), π.treeSize ≤ 900 * (M + 2) ^ 3 := by
  obtain ⟨hA0, _, hlA0, _⟩ := lkSeq_bSize_bounds M S₀ hM0
  obtain ⟨hA, _, hlA, _⟩ := lkSeq_bSize_bounds M S hMS
  obtain ⟨π, hz⟩ := tfListAndGen (.and (lkToBForm Z) (listAnd (S.ant.map lkToBForm)))
    (S₀.ant.map lkToBForm) (30 * (M + 1) * (3 * M + 3) + 20 * (5 * M + 10)) (fun φ hφ => by
      obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hφ
      rcases hsub W hW with rfl | hWa
      · refine ⟨.ax (.axAndEL (lkToBForm W) (listAnd (S.ant.map lkToBForm))), ?_⟩
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; nlinarith
      · obtain ⟨πp, hzp⟩ := tfListAndProj (S.ant.map lkToBForm) (lkToBForm W) (List.mem_map_of_mem hWa)
        rw [List.length_map] at hzp
        refine ⟨tfSyl (.ax (.axAndER (lkToBForm Z) (listAnd (S.ant.map lkToBForm)))) πp, ?_⟩
        have hsy := tfSyl_size (.ax (.axAndER (lkToBForm Z) (listAnd (S.ant.map lkToBForm)))) πp
        have hWle := bSize_le_listAnd_of_mem (List.mem_map_of_mem (f := lkToBForm) hWa)
        simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at hsy; nlinarith)
  rw [List.length_map] at hz; refine ⟨π, ?_⟩
  have := Nat.mul_le_mul (show S₀.ant.length + 1 ≤ M + 2 by omega)
    (show 30 * (M + 1) * (3 * M + 3) + 20 * (5 * M + 10) +
      60 * ((BForm.and (lkToBForm Z) (listAnd (S.ant.map lkToBForm))).bSize +
        (listAnd (S₀.ant.map lkToBForm)).bSize + 2) ≤
      900 * (M + 2) ^ 2 by simp only [BForm.bSize]; nlinarith)
  have hr : (M + 2) * (900 * (M + 2) ^ 2) = 900 * (M + 2) ^ 3 := by ring
  omega

/-- Helper: simulate one valid `BDKSepLKStep` inside `DAGBuilder`. -/
private theorem sim_lk_step_to_dagFrege {n : Nat} (prev : List (BDKSeq (BDKLKForm n)))
    (s : BDKSepLKStep n) (hv : s.isValid prev = true) (B : DAGBuilder) (idxMap : Nat → Nat)
    (hMap : ∀ i S, prev[i]? = some S →
      getElem? (B.steps.map DAGStep.formula) (idxMap i) = some (seqToBForm S))
    (M : Nat) (hMs : s.sequent.size BDKLKForm.size ≤ M)
    (hMp : ∀ S ∈ prev, S.size BDKLKForm.size ≤ M) :
    ∃ (B' : DAGBuilder) (idx : Nat),
      (∀ (k : Nat) (φ : BForm), getElem? (B.steps.map DAGStep.formula) k = some φ →
        getElem? (B'.steps.map DAGStep.formula) k = some φ) ∧
      getElem? (B'.steps.map DAGStep.formula) idx = some (seqToBForm s.sequent) ∧
      B'.size ≤ B.size + 20000 * (M + 2) ^ 3 := by
  have hM23 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM12 : 2 * (M + 2) ≤ (M + 2) ^ 2 := by nlinarith
  have h4M3 : 4 * (M + 2) ≤ (M + 2) ^ 3 := by nlinarith
  have hQuad : ∀ a b : Nat, a ≤ M → b ≤ 3 * M + 1 → 30 * (a + 1) * (b + 2) ≤ 90 * (M + 2) ^ 2 := by
    intro a b ha hb; nlinarith
  have hEmbed : ∀ (B0 : DAGBuilder) {φ : BForm} (π : TreeFregeProof φ),
      ∀ (k : Nat) (ψ : BForm), getElem? (B0.steps.map DAGStep.formula) k = some ψ →
        getElem? ((B0.embedTree π).1.steps.map DAGStep.formula) k = some ψ := by
    intro B0 φ π k ψ hk
    dsimp only [DAGBuilder.embedTree, DAGBuilder.appendProof]; rw [List.map_append]
    exact getElem?_append_preserve _ _ hk
  have hXYle : ∀ {xs : List (BDKLKForm n)} {X Y : BDKLKForm n} {f : BDKLKForm n → BDKLKForm n → BDKLKForm n},
      (∀ A B, (f A B).size = A.size + B.size + 1) → f X Y ∈ xs →
      (xs.map BDKLKForm.size).sum ≤ M → (lkToBForm X).bSize + (lkToBForm Y).bSize ≤ 2 * M := by
    intro xs X Y f hf hm hsum
    have := lkToBForm_bSize_le X; have := lkToBForm_bSize_le Y
    have h3 := nat_le_sum_of_mem (List.mem_map_of_mem (f := BDKLKForm.size) hm)
    rw [hf] at h3; omega
  cases s with
  | axId p S =>
      dsimp only [BDKSepLKStep.sequent] at hMs ⊢
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hA, hS, hlA, hlS⟩ := lkSeq_bSize_bounds M S hMs
      obtain ⟨π1, hz1⟩ := tfListAndProj (S.ant.map lkToBForm) (litToBForm p)
        (List.mem_map.mpr ⟨.atom p, hv.1, rfl⟩)
      obtain ⟨π2, hz2⟩ := tfListOrInj (S.suc.map lkToBForm) (litToBForm p)
        (List.mem_map.mpr ⟨.atom p, hv.2, rfl⟩)
      let π := tfSyl π1 π2; let r := B.embedTree π
      refine ⟨r.1, r.2, hEmbed B π, B.embedTree_getElem? π, ?_⟩
      dsimp only [r, π]; rw [B.embedTree_size]; have hs := tfSyl_size π1 π2
      have hp : (litToBForm p).bSize ≤ 2 := by dsimp [litToBForm]; cases p.sign <;> simp [BForm.bSize]
      rw [List.length_map] at hz1 hz2
      have := hQuad _ _ hlA hA; have := hQuad _ _ hlS hS; omega
  | axEM p S =>
      dsimp only [BDKSepLKStep.sequent] at hMs ⊢
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hA, hS, _, hlS⟩ := lkSeq_bSize_bounds M S hMs
      obtain ⟨π1, hz1⟩ := tfListOrInj (S.suc.map lkToBForm) (litToBForm p)
        (List.mem_map.mpr ⟨.atom p, hv.1, rfl⟩)
      obtain ⟨π2, hz2⟩ := tfListOrInj (S.suc.map lkToBForm) (litToBForm (negLit p))
        (List.mem_map.mpr ⟨.atom (negLit p), hv.2, rfl⟩)
      rw [List.length_map] at hz1 hz2; have hq := hQuad _ _ hlS hS
      have h1' : π1.treeSize ≤ 90 * (M + 2) ^ 2 := Nat.le_trans hz1 hq
      have h2' : π2.treeSize ≤ 90 * (M + 2) ^ 2 := Nat.le_trans hz2 hq
      clear hz1 hz2 hq
      have hcase : ∃ πc : TreeFregeProof (listOr (S.suc.map lkToBForm)),
          πc.treeSize ≤ 4000 * (M + 2) ^ 2 := by
        cases hps : p.sign
        · have h1 : litToBForm p = .neg (.var p.var.val) := by simp [litToBForm, hps]
          have h2 : litToBForm (negLit p) = .var p.var.val := by simp [litToBForm, negLit, hps]
          revert π1 h1'; rw [h1]; intro π1 h1'; revert π2 h2'; rw [h2]; intro π2 h2'
          exact ⟨tfCaseSplit π2 π1, by have := tfCaseSplit_size π2 π1; simp only [BForm.bSize] at this; omega⟩
        · have h1 : litToBForm p = .var p.var.val := by simp [litToBForm, hps]
          have h2 : litToBForm (negLit p) = .neg (.var p.var.val) := by simp [litToBForm, negLit, hps]
          revert π1 h1'; rw [h1]; intro π1 h1'; revert π2 h2'; rw [h2]; intro π2 h2'
          exact ⟨tfCaseSplit π1 π2, by have := tfCaseSplit_size π1 π2; simp only [BForm.bSize] at this; omega⟩
      obtain ⟨πc, hzc⟩ := hcase
      let π := tfWeaken (listAnd (S.ant.map lkToBForm)) πc; let r := B.embedTree π
      refine ⟨r.1, r.2, hEmbed B π, B.embedTree_getElem? π, ?_⟩
      dsimp only [r, π]; rw [B.embedTree_size]
      have := tfWeaken_size (listAnd (S.ant.map lkToBForm)) πc; omega
  | axContra p S =>
      dsimp only [BDKSepLKStep.sequent] at hMs ⊢
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hA, hS, hlA, _⟩ := lkSeq_bSize_bounds M S hMs
      obtain ⟨π1, hz1⟩ := tfListAndProj (S.ant.map lkToBForm) (litToBForm p)
        (List.mem_map.mpr ⟨.atom p, hv.1, rfl⟩)
      obtain ⟨π2, hz2⟩ := tfListAndProj (S.ant.map lkToBForm) (litToBForm (negLit p))
        (List.mem_map.mpr ⟨.atom (negLit p), hv.2, rfl⟩)
      rw [List.length_map] at hz1 hz2; have hq := hQuad _ _ hlA hA
      have h1' : π1.treeSize ≤ 90 * (M + 2) ^ 2 := Nat.le_trans hz1 hq
      have h2' : π2.treeSize ≤ 90 * (M + 2) ^ 2 := Nat.le_trans hz2 hq
      clear hz1 hz2 hq
      have hcontra : ∃ π : TreeFregeProof (seqToBForm S), π.treeSize ≤ 4000 * (M + 2) ^ 2 := by
        cases hps : p.sign
        · have h1 : litToBForm p = .neg (.var p.var.val) := by simp [litToBForm, hps]
          have h2 : litToBForm (negLit p) = .var p.var.val := by simp [litToBForm, negLit, hps]
          revert π1 h1'; rw [h1]; intro π1 h1'; revert π2 h2'; rw [h2]; intro π2 h2'
          let nf := tfNegExFalso (.var p.var.val) (listOr (S.suc.map lkToBForm))
          refine ⟨tfMP_under (tfSyl π1 nf) π2, ?_⟩
          have s1 := tfMP_under_size (tfSyl π1 nf) π2; have s2 := tfSyl_size π1 nf
          have s3 := tfNegExFalso_size (.var p.var.val) (listOr (S.suc.map lkToBForm))
          dsimp only [seqToBForm, nf] at s1 s2 s3 ⊢; simp only [BForm.bSize] at s1 s2 s3; omega
        · have h1 : litToBForm p = .var p.var.val := by simp [litToBForm, hps]
          have h2 : litToBForm (negLit p) = .neg (.var p.var.val) := by simp [litToBForm, negLit, hps]
          revert π1 h1'; rw [h1]; intro π1 h1'; revert π2 h2'; rw [h2]; intro π2 h2'
          let nf := tfNegExFalso (.var p.var.val) (listOr (S.suc.map lkToBForm))
          refine ⟨tfMP_under (tfSyl π2 nf) π1, ?_⟩
          have s1 := tfMP_under_size (tfSyl π2 nf) π1; have s2 := tfSyl_size π2 nf
          have s3 := tfNegExFalso_size (.var p.var.val) (listOr (S.suc.map lkToBForm))
          dsimp only [seqToBForm, nf] at s1 s2 s3 ⊢; simp only [BForm.bSize] at s1 s2 s3; omega
      obtain ⟨π, hz⟩ := hcontra; let r := B.embedTree π
      exact ⟨r.1, r.2, hEmbed B π, B.embedTree_getElem? π, by dsimp only [r]; rw [B.embedTree_size]; omega⟩
  | axFalse S =>
      dsimp only [BDKSepLKStep.sequent] at hMs ⊢
      simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
      obtain ⟨hA, hS, hlA, _⟩ := lkSeq_bSize_bounds M S hMs
      obtain ⟨π1, hz1⟩ := tfListAndProj (S.ant.map lkToBForm) .bot (List.mem_map.mpr ⟨.const false, hv, rfl⟩)
      let π := tfSyl π1 (.ax (.axBotE (listOr (S.suc.map lkToBForm)))); let r := B.embedTree π
      refine ⟨r.1, r.2, hEmbed B π, B.embedTree_getElem? π, ?_⟩
      dsimp only [r, π]; rw [B.embedTree_size]; rw [List.length_map] at hz1
      have hsy := tfSyl_size π1 (.ax (.axBotE (listOr (S.suc.map lkToBForm))))
      have hq := hQuad _ _ hlA hA
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at hsy; omega
  | axTrue S =>
      dsimp only [BDKSepLKStep.sequent] at hMs ⊢
      simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
      obtain ⟨hA, hS, _, hlS⟩ := lkSeq_bSize_bounds M S hMs
      obtain ⟨π1, hz1⟩ := tfListOrInj (S.suc.map lkToBForm) .top (List.mem_map.mpr ⟨.const true, hv, rfl⟩)
      let π := tfWeaken (listAnd (S.ant.map lkToBForm)) (.mp π1 (.ax .axTop)); let r := B.embedTree π
      refine ⟨r.1, r.2, hEmbed B π, B.embedTree_getElem? π, ?_⟩
      dsimp only [r, π]; rw [B.embedTree_size]; rw [List.length_map] at hz1
      have hwk := tfWeaken_size (listAnd (S.ant.map lkToBForm)) (.mp π1 (.ax .axTop))
      have hq := hQuad _ _ hlS hS
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at hwk; omega
  | struct i S =>
      dsimp only [BDKSepLKStep.sequent, BDKSepLKStep.isValid] at hMs hv ⊢
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      have hM1 := hMp S₁ (List.mem_of_getElem? h1)
      obtain ⟨hA1, hS1, _, _⟩ := lkSeq_bSize_bounds M S₁ hM1
      obtain ⟨hA, hS, _, _⟩ := lkSeq_bSize_bounds M S hMs
      obtain ⟨πA, hzA⟩ := tfSeqSubA M S₁ S hM1 hMs hv.1
      obtain ⟨πS, hzS⟩ := tfSeqSubS M S₁ S hM1 hMs hv.2
      obtain ⟨πC, hzC⟩ := tfImpCong πA πS
      obtain ⟨B', idx, ho, hs, hz⟩ := dagApply1 B (idxMap i) (hMap i S₁ h1) πC
      have hSsz := seqToBForm_bSize_le S
      exact ⟨B', idx, ho, hs, by dsimp only [seqToBForm] at hSsz hz; omega⟩
  | cut i₁ i₂ X S =>
      dsimp only [BDKSepLKStep.sequent, BDKSepLKStep.isValid] at hMs hv ⊢
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      have hM1 := hMp S₁ (List.mem_of_getElem? h1); have hM2 := hMp S₂ (List.mem_of_getElem? h2)
      obtain ⟨hA1, hS1, _, _⟩ := lkSeq_bSize_bounds M S₁ hM1
      obtain ⟨hA2, hS2, _, _⟩ := lkSeq_bSize_bounds M S₂ hM2
      obtain ⟨hA, hS, _, _⟩ := lkSeq_bSize_bounds M S hMs
      by_cases hXin : X ∈ S₁.suc
      · have hXsz : (lkToBForm X).bSize ≤ 2 * M := by
          have := lkToBForm_bSize_le X
          have := nat_le_sum_of_mem (List.mem_map_of_mem (f := BDKLKForm.size) hXin)
          simp only [BDKSeq.size] at hM1; omega
        obtain ⟨πA1, hzA1⟩ := tfSeqSubA M S₁ S hM1 hMs hv.1.1.1
        obtain ⟨πB1, hzB1⟩ := tfSeqOrLift M X S₁ S hXsz hM1 hMs (fun W hW => List.mem_cons.mp (hv.1.1.2 W hW))
        obtain ⟨πA2, hzA2⟩ := tfSeqAndLift M X S₂ S hXsz hM2 hMs (fun W hW => List.mem_cons.mp (hv.1.2 W hW))
        obtain ⟨πB2, hzB2⟩ := tfSeqSubS M S₂ S hM2 hMs hv.2
        obtain ⟨πC, hzC⟩ := tfCutCombinator _ _ _ _ _ _ (lkToBForm X) πA1 πB1 πA2 πB2
        obtain ⟨B', idx, ho, hs, hz⟩ := dagApply2 B (idxMap i₁) (idxMap i₂) (hMap i₁ S₁ h1) (hMap i₂ S₂ h2) πC
        have hSsz := seqToBForm_bSize_le S; have hS2sz := seqToBForm_bSize_le S₂
        exact ⟨B', idx, ho, hs, by dsimp only [seqToBForm] at hSsz hS2sz hz; simp only [BForm.bSize] at hz; omega⟩
      · obtain ⟨πA, hzA⟩ := tfSeqSubA M S₁ S hM1 hMs hv.1.1.1
        obtain ⟨πS, hzS⟩ := tfSeqSubS M S₁ S hM1 hMs (fun Y hY =>
          (List.mem_cons.mp (hv.1.1.2 Y hY)).resolve_left (fun h => hXin (h ▸ hY)))
        obtain ⟨πC, hzC⟩ := tfImpCong πA πS
        obtain ⟨B', idx, ho, hs, hz⟩ := dagApply1 B (idxMap i₁) (hMap i₁ S₁ h1) πC
        have hSsz := seqToBForm_bSize_le S
        exact ⟨B', idx, ho, hs, by dsimp only [seqToBForm] at hSsz hz; omega⟩
  | andL i X Y S =>
      dsimp only [BDKSepLKStep.sequent, BDKSepLKStep.isValid] at hMs hv ⊢
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hM1 := hMp S₁ (List.mem_of_getElem? h1)
      obtain ⟨hA1, hS1, hlA1, _⟩ := lkSeq_bSize_bounds M S₁ hM1
      obtain ⟨hA, hS, hlA, _⟩ := lkSeq_bSize_bounds M S hMs
      have hXYsz : (lkToBForm X).bSize + (lkToBForm Y).bSize ≤ 2 * M :=
        hXYle (f := BDKLKForm.and) (fun _ _ => rfl) hv.1.1 (by simp only [BDKSeq.size] at hMs; omega)
      obtain ⟨πXY, hzXY⟩ := tfListAndProj (S.ant.map lkToBForm) (.and (lkToBForm X) (lkToBForm Y))
        (List.mem_map.mpr ⟨.and X Y, hv.1.1, rfl⟩)
      rw [List.length_map] at hzXY; have hq := hQuad _ _ hlA hA
      obtain ⟨πA, hzA⟩ := tfListAndGen (listAnd (S.ant.map lkToBForm)) (S₁.ant.map lkToBForm)
        (90 * (M + 2) ^ 2 + 80 * (M + 2)) (fun φ hφ => by
          obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hφ
          rcases List.mem_cons.mp (hv.1.2 Z hZ) with rfl | hZ'
          · refine ⟨tfSyl πXY (.ax (.axAndEL (lkToBForm Z) (lkToBForm Y))), ?_⟩
            have := tfSyl_size πXY (.ax (.axAndEL (lkToBForm Z) (lkToBForm Y)))
            simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
          · rcases List.mem_cons.mp hZ' with rfl | hZa
            · refine ⟨tfSyl πXY (.ax (.axAndER (lkToBForm X) (lkToBForm Z))), ?_⟩
              have := tfSyl_size πXY (.ax (.axAndER (lkToBForm X) (lkToBForm Z)))
              simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
            · obtain ⟨πp, hzp⟩ := tfListAndProj (S.ant.map lkToBForm) (lkToBForm Z) (List.mem_map_of_mem hZa)
              rw [List.length_map] at hzp; exact ⟨πp, by omega⟩)
      obtain ⟨πS, hzS⟩ := tfSeqSubS M S₁ S hM1 hMs hv.2; obtain ⟨πC, hzC⟩ := tfImpCong πA πS
      obtain ⟨B', idx, ho, hs, hz⟩ := dagApply1 B (idxMap i) (hMap i S₁ h1) πC
      rw [List.length_map] at hzA
      have h1' : πA.treeSize ≤ 600 * (M + 2) ^ 3 := by
        have := Nat.mul_le_mul (show S₁.ant.length + 1 ≤ M + 2 by omega)
          (show 90 * (M + 2) ^ 2 + 80 * (M + 2) + 60 * ((listAnd (S.ant.map lkToBForm)).bSize +
            (listAnd (S₁.ant.map lkToBForm)).bSize + 2) ≤ 600 * (M + 2) ^ 2 by omega)
        have hr : (M + 2) * (600 * (M + 2) ^ 2) = 600 * (M + 2) ^ 3 := by ring
        omega
      have hSsz := seqToBForm_bSize_le S
      exact ⟨B', idx, ho, hs, by dsimp only [seqToBForm] at hSsz hz; omega⟩
  | orR i X Y S =>
      dsimp only [BDKSepLKStep.sequent, BDKSepLKStep.isValid] at hMs hv ⊢
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hM1 := hMp S₁ (List.mem_of_getElem? h1)
      obtain ⟨hA1, hS1, _, hlS1⟩ := lkSeq_bSize_bounds M S₁ hM1
      obtain ⟨hA, hS, _, hlS⟩ := lkSeq_bSize_bounds M S hMs
      have hXYsz : (lkToBForm X).bSize + (lkToBForm Y).bSize ≤ 2 * M :=
        hXYle (f := BDKLKForm.or) (fun _ _ => rfl) hv.1.1 (by simp only [BDKSeq.size] at hMs; omega)
      obtain ⟨πXY, hzXY⟩ := tfListOrInj (S.suc.map lkToBForm) (.or (lkToBForm X) (lkToBForm Y))
        (List.mem_map.mpr ⟨.or X Y, hv.1.1, rfl⟩)
      rw [List.length_map] at hzXY; have hq := hQuad _ _ hlS hS
      obtain ⟨πA, hzA⟩ := tfSeqSubA M S₁ S hM1 hMs hv.1.2
      obtain ⟨πS, hzS⟩ := tfListOrGen (listOr (S.suc.map lkToBForm)) (S₁.suc.map lkToBForm)
        (90 * (M + 2) ^ 2 + 80 * (M + 2)) (fun φ hφ => by
          obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hφ
          rcases List.mem_cons.mp (hv.2 Z hZ) with rfl | hZ'
          · refine ⟨tfSyl (.ax (.axOrIL (lkToBForm Z) (lkToBForm Y))) πXY, ?_⟩
            have := tfSyl_size (.ax (.axOrIL (lkToBForm Z) (lkToBForm Y))) πXY
            simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
          · rcases List.mem_cons.mp hZ' with rfl | hZs
            · refine ⟨tfSyl (.ax (.axOrIR (lkToBForm X) (lkToBForm Z))) πXY, ?_⟩
              have := tfSyl_size (.ax (.axOrIR (lkToBForm X) (lkToBForm Z))) πXY
              simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at this; omega
            · obtain ⟨πi, hzi⟩ := tfListOrInj (S.suc.map lkToBForm) (lkToBForm Z) (List.mem_map_of_mem hZs)
              rw [List.length_map] at hzi; exact ⟨πi, by omega⟩)
      obtain ⟨πC, hzC⟩ := tfImpCong πA πS
      obtain ⟨B', idx, ho, hs, hz⟩ := dagApply1 B (idxMap i) (hMap i S₁ h1) πC
      rw [List.length_map] at hzS
      have h1' : πS.treeSize ≤ 600 * (M + 2) ^ 3 := by
        have := Nat.mul_le_mul (show S₁.suc.length + 1 ≤ M + 2 by omega)
          (show 90 * (M + 2) ^ 2 + 80 * (M + 2) + 20 * ((listOr (S₁.suc.map lkToBForm)).bSize +
            (listOr (S.suc.map lkToBForm)).bSize + 2) ≤ 600 * (M + 2) ^ 2 by omega)
        have hr : (M + 2) * (600 * (M + 2) ^ 2) = 600 * (M + 2) ^ 3 := by ring
        omega
      have hSsz := seqToBForm_bSize_le S
      exact ⟨B', idx, ho, hs, by dsimp only [seqToBForm] at hSsz hz; omega⟩
  | andR i₁ i₂ X Y S =>
      dsimp only [BDKSepLKStep.sequent, BDKSepLKStep.isValid] at hMs hv ⊢
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hM1 := hMp S₁ (List.mem_of_getElem? h1); have hM2 := hMp S₂ (List.mem_of_getElem? h2)
      obtain ⟨hA1, hS1, _, _⟩ := lkSeq_bSize_bounds M S₁ hM1
      obtain ⟨hA2, hS2, _, _⟩ := lkSeq_bSize_bounds M S₂ hM2
      obtain ⟨hA, hS, _, hlS⟩ := lkSeq_bSize_bounds M S hMs
      have hXYsz : (lkToBForm X).bSize + (lkToBForm Y).bSize ≤ 2 * M :=
        hXYle (f := BDKLKForm.and) (fun _ _ => rfl) hv.1.1.1.1 (by simp only [BDKSeq.size] at hMs; omega)
      obtain ⟨πA1, hzA1⟩ := tfSeqSubA M S₁ S hM1 hMs hv.1.1.1.2
      obtain ⟨πA2, hzA2⟩ := tfSeqSubA M S₂ S hM2 hMs hv.1.2
      obtain ⟨πB1, hzB1⟩ := tfSeqOrLift M X S₁ S (by omega) hM1 hMs (fun W hW => List.mem_cons.mp (hv.1.1.2 W hW))
      obtain ⟨πB2, hzB2⟩ := tfSeqOrLift M Y S₂ S (by omega) hM2 hMs (fun W hW => List.mem_cons.mp (hv.2 W hW))
      obtain ⟨πC1, hzC1⟩ := tfImpCong πA1 πB1; obtain ⟨πC2, hzC2⟩ := tfImpCong πA2 πB2
      obtain ⟨πXY, hzXY⟩ := tfListOrInj (S.suc.map lkToBForm) (.and (lkToBForm X) (lkToBForm Y))
        (List.mem_map.mpr ⟨.and X Y, hv.1.1.1.1, rfl⟩)
      rw [List.length_map] at hzXY; have := hQuad _ _ hlS hS
      obtain ⟨πComb, hzComb⟩ := tfAndRCombinator (listAnd (S.ant.map lkToBForm))
        (lkToBForm X) (lkToBForm Y) (listOr (S.suc.map lkToBForm)) πXY
      obtain ⟨B1, j1, ho1, hs1, hz1⟩ := dagApply1 B (idxMap i₁) (hMap i₁ S₁ h1) πC1
      obtain ⟨B2, j2, ho2, hs2, hz2⟩ := dagApply1 B1 (idxMap i₂) (ho1 _ _ (hMap i₂ S₂ h2)) πC2
      obtain ⟨B3, idx, ho3, hs3, hz3⟩ := dagApply2 B2 j1 j2 (ho2 _ _ hs1) hs2 πComb
      have hSsz := seqToBForm_bSize_le S
      refine ⟨B3, idx, fun k φ hk => ho3 k φ (ho2 k φ (ho1 k φ hk)), hs3, ?_⟩
      dsimp only [seqToBForm] at hSsz hz1 hz2 hz3; simp only [BForm.bSize] at hz1 hz2 hz3 hzC1 hzC2; omega
  | orL i₁ i₂ X Y S =>
      dsimp only [BDKSepLKStep.sequent, BDKSepLKStep.isValid] at hMs hv ⊢
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hM1 := hMp S₁ (List.mem_of_getElem? h1); have hM2 := hMp S₂ (List.mem_of_getElem? h2)
      obtain ⟨hA1, hS1, _, _⟩ := lkSeq_bSize_bounds M S₁ hM1
      obtain ⟨hA2, hS2, _, _⟩ := lkSeq_bSize_bounds M S₂ hM2
      obtain ⟨hA, hS, hlA, _⟩ := lkSeq_bSize_bounds M S hMs
      have hXYsz : (lkToBForm X).bSize + (lkToBForm Y).bSize ≤ 2 * M :=
        hXYle (f := BDKLKForm.or) (fun _ _ => rfl) hv.1.1.1.1 (by simp only [BDKSeq.size] at hMs; omega)
      obtain ⟨πA1, hzA1⟩ := tfSeqAndLift M X S₁ S (by omega) hM1 hMs (fun W hW => List.mem_cons.mp (hv.1.1.1.2 W hW))
      obtain ⟨πA2, hzA2⟩ := tfSeqAndLift M Y S₂ S (by omega) hM2 hMs (fun W hW => List.mem_cons.mp (hv.1.2 W hW))
      obtain ⟨πB1, hzB1⟩ := tfSeqSubS M S₁ S hM1 hMs hv.1.1.2
      obtain ⟨πB2, hzB2⟩ := tfSeqSubS M S₂ S hM2 hMs hv.2
      obtain ⟨πC1, hzC1⟩ := tfImpCong πA1 πB1; obtain ⟨πC2, hzC2⟩ := tfImpCong πA2 πB2
      obtain ⟨πXY, hzXY⟩ := tfListAndProj (S.ant.map lkToBForm) (.or (lkToBForm X) (lkToBForm Y))
        (List.mem_map.mpr ⟨.or X Y, hv.1.1.1.1, rfl⟩)
      rw [List.length_map] at hzXY; have := hQuad _ _ hlA hA
      obtain ⟨πComb, hzComb⟩ := tfOrLCombinator (listAnd (S.ant.map lkToBForm))
        (lkToBForm X) (lkToBForm Y) (listOr (S.suc.map lkToBForm)) πXY
      obtain ⟨B1, j1, ho1, hs1, hz1⟩ := dagApply1 B (idxMap i₁) (hMap i₁ S₁ h1) πC1
      obtain ⟨B2, j2, ho2, hs2, hz2⟩ := dagApply1 B1 (idxMap i₂) (ho1 _ _ (hMap i₂ S₂ h2)) πC2
      obtain ⟨B3, idx, ho3, hs3, hz3⟩ := dagApply2 B2 j1 j2 (ho2 _ _ hs1) hs2 πComb
      have hSsz := seqToBForm_bSize_le S
      refine ⟨B3, idx, fun k φ hk => ho3 k φ (ho2 k φ (ho1 k φ hk)), hs3, ?_⟩
      dsimp only [seqToBForm] at hSsz hz1 hz2 hz3; simp only [BForm.bSize] at hz1 hz2 hz3 hzC1 hzC2; omega

/-- **`DAGFrege` polynomially simulates `LK` (`dagFrege_p_simulates_lk`):** Every unrestricted
`BDKSepLKProof (cnfLKSeq cnf)` translates into a `DAGFregeProof (.neg (cnfToBalBForm cnf))` of
polynomial size. -/
theorem dagFrege_p_simulates_lk : PSimulates dagFregeCNFSystem lkCNFSystem := by
  refine ⟨50000, 5, fun {n cnf} π => ?_⟩
  let M := π.size
  have hStepLe : ∀ s ∈ π.steps, s.sequent.size BDKLKForm.size ≤ M := fun s hs =>
    nat_le_sum_of_mem (List.mem_map_of_mem hs)
  have hSim : ∀ (prev : List (BDKSeq (BDKLKForm n))) (ss : List (BDKSepLKStep n)),
      bdkLKStepsValid prev ss = true →
      (∀ S ∈ prev, S.size BDKLKForm.size ≤ M) → (∀ s ∈ ss, s.sequent.size BDKLKForm.size ≤ M) →
      ∀ (B : DAGBuilder) (idxMap : Nat → Nat),
        (∀ i S, prev[i]? = some S →
          getElem? (B.steps.map DAGStep.formula) (idxMap i) = some (seqToBForm S)) →
        ∃ (B' : DAGBuilder) (idxMap' : Nat → Nat),
          (∀ i S, getElem? (prev ++ ss.map BDKSepLKStep.sequent) i = some S →
            getElem? (B'.steps.map DAGStep.formula) (idxMap' i) = some (seqToBForm S)) ∧
          B'.size ≤ B.size + ss.length * (20000 * (M + 2) ^ 3) := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro _ _ _ B idxMap hM; exact ⟨B, idxMap, by simpa using hM, by simp⟩
    | cons s rest ih =>
        intro hv hp hs B idxMap hM; simp only [bdkLKStepsValid, Bool.and_eq_true] at hv
        obtain ⟨B1, idx1, h1o, h1s, h1z⟩ := sim_lk_step_to_dagFrege prev s hv.1 B idxMap hM M
          (hs s List.mem_cons_self) hp
        let idxMap1 : Nat → Nat := fun i => if i = prev.length then idx1 else idxMap i
        have hM1 : ∀ i S, getElem? (prev ++ [s.sequent]) i = some S →
            getElem? (B1.steps.map DAGStep.formula) (idxMap1 i) = some (seqToBForm S) := by
          intro i S hi; by_cases heq : i = prev.length
          · subst heq; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi; cases hi
            simpa [idxMap1] using h1s
          · have hlt : i < prev.length := by
              by_contra hge
              rw [List.getElem?_append_right (by omega),
                List.getElem?_eq_none (show [s.sequent].length ≤ i - prev.length by simp; omega)] at hi
              cases hi
            rw [List.getElem?_append_left hlt] at hi
            simpa [idxMap1, heq] using h1o _ _ (hM i S hi)
        obtain ⟨B2, idxMap2, hM2, h2z⟩ := ih (prev ++ [s.sequent]) hv.2
          (fun S hS => by
            rcases List.mem_append.mp hS with h1 | h2
            · exact hp S h1
            · obtain rfl := List.mem_singleton.mp h2; exact hs s List.mem_cons_self)
          (fun t ht => hs t (List.mem_cons_of_mem _ ht)) B1 idxMap1 hM1
        refine ⟨B2, idxMap2, by simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hM2, ?_⟩
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨B1, idxMap, hMap, hB1z⟩ := hSim [] π.steps π.valid (fun _ h => by cases h) hStepLe
    DAGBuilder.empty (fun _ => 0) (fun _ _ h => by simp at h)
  have hpos := list_length_pos_of_ne_nil π.nonempty
  have hlast : getElem? (B1.steps.map DAGStep.formula) (idxMap (π.steps.length - 1)) =
      some (seqToBForm (cnfLKSeq cnf)) := by
    have hg : getElem? (π.steps.map BDKSepLKStep.sequent) (π.steps.length - 1) =
        some (cnfLKSeq cnf) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
        ← List.getLast_eq_getElem π.nonempty, π.last_eq]
    exact hMap (π.steps.length - 1) (cnfLKSeq cnf) (by simpa using hg)
  let F := balAndForest (cnf.map clauseToBalBForm)
  have hinv := balAndForest_invariants (cnf.map clauseToBalBForm)
  have hCnfLen := cnf_length_le_cnfSize cnf
  have hFsz : (cnfToBalBForm cnf).bSize ≤ 8 * cnfSize cnf + 1 := by
    have h1 := bSize_forestForm_le F; rw [hinv.2.2.2.1] at h1
    have h2 := cnf_balBForm_sum_le cnf; dsimp only [cnfToBalBForm, balAnd, F] at h1 ⊢; omega
  have hFlen : F.length ≤ cnfSize cnf + 1 := by
    have h1 := forestLength_le_log2 F hinv.2.1; rw [hinv.2.2.1, List.length_map] at h1
    have := nat_log2_le_self cnf.length; omega
  obtain ⟨πCnf, hzCnf⟩ := tfListAndGen (cnfToBalBForm cnf) ((cnf.map clauseToBDKLK).map lkToBForm)
    (1200 * (cnfSize cnf + 2) ^ 3) (fun φ hφ => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hφ; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
      have hClen : C.length + 1 ≤ cnfSize cnf := length_lt_cnfSize hC
      have hmemF : clauseToBalBForm C ∈ forestLeaves F := (hinv.2.2.2.2 _).mpr (List.mem_map_of_mem hC)
      let πproj := tfForestProj F (clauseToBalBForm C) hmemF
      have hzproj := tfForestProj_size 0 F (clauseToBalBForm C) hinv.1 hmemF
      obtain ⟨πcl, hzcl⟩ := tfBalOrToClause C; refine ⟨tfSyl πproj πcl, ?_⟩
      have hsy := tfSyl_size πproj πcl; have hcbal := clauseToBalBForm_bSize_le C
      have hclk : (lkToBForm (clauseToBDKLK C)).bSize ≤ 4 * C.length + 2 := by
        have := lkToBForm_bSize_le (clauseToBDKLK C); have := size_clauseToBDKLK_le C; omega
      have h1 : (C.length + 1) ^ 3 ≤ (cnfSize cnf + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hsq : (cnfSize cnf + 2) ^ 2 ≤ (cnfSize cnf + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have hlin : cnfSize cnf + 2 ≤ (cnfSize cnf + 2) ^ 2 := by nlinarith
      have hpj : πproj.treeSize ≤ 700 * (cnfSize cnf + 2) ^ 2 := by
        dsimp only [πproj, F, cnfToBalBForm, balAnd] at hzproj hFlen hFsz ⊢; nlinarith
      dsimp only [cnfToBalBForm, balAnd, F] at hFsz hsy ⊢; omega)
  let A_ant := listAnd ((cnf.map clauseToBDKLK).map lkToBForm)
  let qCnf := tfMP_under (.ax (.axAndEL (.imp A_ant .bot) (cnfToBalBForm cnf)))
    (tfSyl (.ax (.axAndER (.imp A_ant .bot) (cnfToBalBForm cnf))) πCnf)
  let πBridge : TreeFregeProof (.imp (.imp A_ant .bot) (.neg (cnfToBalBForm cnf))) :=
    tfMP_under (tfWeaken (.imp A_ant .bot) (.ax (.axNegI (cnfToBalBForm cnf)))) (tfCurry qCnf)
  let r1 := B1.embedTree πBridge
  have hlast1 : getElem? (r1.1.steps.map DAGStep.formula) (idxMap (π.steps.length - 1)) =
      some (.imp A_ant .bot) := by
    dsimp only [r1, DAGBuilder.embedTree, DAGBuilder.appendProof]; rw [List.map_append]
    exact getElem?_append_preserve _ _ hlast
  let r2 := r1.1.pushMP r1.2 (idxMap (π.steps.length - 1)) (.imp A_ant .bot)
    (.neg (cnfToBalBForm cnf)) (B1.embedTree_getElem? πBridge) hlast1
  refine ⟨r2.1.toProof (by simp [r2, DAGBuilder.pushMP])
    (by simp [r2, DAGBuilder.pushMP, DAGStep.formula]), ?_⟩
  dsimp only [dagFregeCNFSystem, lkCNFSystem, DAGFregeProof.dagSize, DAGFregeProof.lines,
    DAGBuilder.toProof]
  change r2.1.size ≤ 50000 * (π.size + cnfSize cnf + n + 2) ^ 5
  have hPushSz : r2.1.size = r1.1.size + (BForm.neg (cnfToBalBForm cnf)).bSize := by
    simp [r2, DAGBuilder.pushMP, DAGBuilder.size, DAGStep.formula]
  rw [hPushSz]; dsimp only [r1]; rw [B1.embedTree_size]
  have hlenLe : π.steps.length ≤ π.size := by
    have : ∀ ss : List (BDKSepLKStep n), ss.length ≤ (ss.map (fun s => s.sequent.size BDKLKForm.size)).sum := by
      intro ss; induction ss with
      | nil => simp
      | cons s _ ih =>
          have h1 : 1 ≤ s.sequent.size BDKLKForm.size := by simp [BDKSeq.size]
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact this π.steps
  have hAntSz : A_ant.bSize ≤ 6 * cnfSize cnf + 2 := by
    have h1 := listAnd_bSize_le ((cnf.map clauseToBDKLK).map lkToBForm)
    have h2 := map_lkToBForm_sum_le (cnf.map clauseToBDKLK)
    have h3 := cnfLKSeq_size_le cnf; rw [List.length_map] at h1
    simp only [cnfLKSeq, BDKSeq.size, List.map_nil, List.sum_nil] at h3; dsimp only [A_ant]; omega
  have hBrSz : πBridge.treeSize ≤ πCnf.treeSize + 600 * (A_ant.bSize + (cnfToBalBForm cnf).bSize + 5) := by
    have s1 := tfMP_under_size (tfWeaken (.imp A_ant .bot) (.ax (.axNegI (cnfToBalBForm cnf)))) (tfCurry qCnf)
    have s2 := tfWeaken_size (.imp A_ant .bot) (.ax (.axNegI (cnfToBalBForm cnf)))
    have s3 := tfCurry_size qCnf
    have s4 := tfMP_under_size (.ax (.axAndEL (.imp A_ant .bot) (cnfToBalBForm cnf)))
      (tfSyl (.ax (.axAndER (.imp A_ant .bot) (cnfToBalBForm cnf))) πCnf)
    have s6 := tfSyl_size (.ax (.axAndER (.imp A_ant .bot) (cnfToBalBForm cnf))) πCnf
    simp only [πBridge, qCnf, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at s1 s2 s3 s4 s6 ⊢
    dsimp only [A_ant] at s1 s2 s3 s4 s6 ⊢; omega
  set Z := π.size + cnfSize cnf + n + 2
  have hZpos : 1 ≤ Z := by dsimp [Z]; omega
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  have hZ3 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right hZpos (by omega)
  have hZ4 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZpos (by omega)
  have hZ5 : Z ^ 4 ≤ Z ^ 5 := Nat.pow_le_pow_right hZpos (by omega)
  have h2Z : 2 ≤ Z := by dsimp [Z]; omega
  have h4Z : 4 * Z ≤ Z ^ 3 := by nlinarith
  have hB1' : B1.size ≤ 20000 * Z ^ 4 := by
    have he0 : DAGBuilder.empty.size = 0 := rfl; rw [he0, Nat.zero_add] at hB1z
    have h1 := Nat.mul_le_mul (show π.steps.length ≤ Z by omega)
      (Nat.mul_le_mul_left 20000 (Nat.pow_le_pow_left (show M + 2 ≤ Z by dsimp [M, Z]; omega) 3))
    have hr : Z * (20000 * Z ^ 3) = 20000 * Z ^ 4 := by ring
    omega
  have hCnf' : πCnf.treeSize ≤ 2000 * Z ^ 4 := by
    rw [List.length_map, List.length_map] at hzCnf
    have h1 := Nat.mul_le_mul (show cnf.length + 1 ≤ Z by omega)
      (show 1200 * (cnfSize cnf + 2) ^ 3 + 60 * ((cnfToBalBForm cnf).bSize + A_ant.bSize + 2) ≤ 2000 * Z ^ 3 by
        have := Nat.pow_le_pow_left (show cnfSize cnf + 2 ≤ Z by omega) 3; omega)
    have hr : Z * (2000 * Z ^ 3) = 2000 * Z ^ 4 := by ring
    dsimp only [A_ant] at h1; omega
  simp only [BForm.bSize]; omega



/-! ## Section 4: Generic `LKBuf` Combinators & Dyadic Reachability in `LK` -/

/-- Boundary-crossing vertex pairs `(a, b)` with `mid ≤ a ≤ u` and `v ≤ b < mid`. -/
def dyMidPairs (mid u v : Nat) : List (Nat × Nat) :=
  (List.range (u - mid + 1)).flatMap fun da =>
    (List.range (mid - v)).map fun db => (mid + da, v + db)

private theorem mem_dyMidPairs {mid u v a b : Nat} (hvm : v ≤ mid) (hmu : mid ≤ u) :
    (a, b) ∈ dyMidPairs mid u v ↔ mid ≤ a ∧ a ≤ u ∧ v ≤ b ∧ b < mid := by
  simp only [dyMidPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨da, hda, db, hdb, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨a - mid, by omega, b - v, by omega, by omega, by omega⟩

private theorem dyMidPairs_length (mid u v : Nat) :
    (dyMidPairs mid u v).length = (u - mid + 1) * (mid - v) := by
  dsimp only [dyMidPairs]
  have haux : ∀ (xs : List Nat) (m : Nat),
      (xs.flatMap (fun da => (List.range m).map (fun db => (mid + da, v + db)))).length =
        xs.length * m := by
    intro xs m; induction xs with
    | nil => simp
    | cons _ _ ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
          List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega
  rw [haux, List.length_range]

/-- Dyadic interval-bisection reachability formula `dyReach edge k base u v` (Savitch / Buss 2015 /
Buss–Das–Knop §6.2 Eq. (22)) over `[base, base + 2^k)`. -/
def dyReach {n : Nat} (edge : Nat → Nat → BDKLKForm n) :
    Nat → Nat → Nat → Nat → BDKLKForm n
  | 0, _, u, v => if u = v then .const true else .const false
  | k + 1, base, u, v =>
      if u < v then .const false
      else if u = v then .const true
      else
        let mid := base + 2 ^ k
        if u < mid then dyReach edge k base u v
        else if mid ≤ v then dyReach edge k mid u v
        else lkOrList ((dyMidPairs mid u v).map fun ab =>
          .and (dyReach edge k mid u ab.1) (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v)))

/-- Reflexive dyadic reachability `dyReach edge k base u u` simplifies to `.const true`. -/
theorem dyReach_self {n : Nat} (edge : Nat → Nat → BDKLKForm n) (k base u : Nat) :
    dyReach edge k base u u = .const true := by
  cases k <;> simp [dyReach]

private theorem dyReach_lt_mid {n : Nat} (edge : Nat → Nat → BDKLKForm n) (k base u v : Nat)
    (hvu : v ≤ u) (hum : u < base + 2 ^ k) :
    dyReach edge (k + 1) base u v = dyReach edge k base u v := by
  by_cases huv : u = v
  · subst huv; rw [dyReach_self, dyReach_self]
  · simp [dyReach, show ¬(u < v) by omega, huv, hum]

private theorem dyReach_ge_mid {n : Nat} (edge : Nat → Nat → BDKLKForm n) (k base u v : Nat)
    (hvu : v ≤ u) (hmv : base + 2 ^ k ≤ v) :
    dyReach edge (k + 1) base u v = dyReach edge k (base + 2 ^ k) u v := by
  by_cases huv : u = v
  · subst huv; rw [dyReach_self, dyReach_self]
  · simp [dyReach, show ¬(u < v) by omega, huv, show ¬(u < base + 2 ^ k) by omega, hmv]

private theorem dyReach_cross {n : Nat} (edge : Nat → Nat → BDKLKForm n) (k base u v : Nat)
    (hvm : v < base + 2 ^ k) (hmu : base + 2 ^ k ≤ u) :
    dyReach edge (k + 1) base u v = lkOrList ((dyMidPairs (base + 2 ^ k) u v).map fun ab =>
      .and (dyReach edge k (base + 2 ^ k) u ab.1) (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v))) := by
  simp [dyReach, show ¬(u < v) by omega, show u ≠ v by omega,
    show ¬(u < base + 2 ^ k) by omega, show ¬(base + 2 ^ k ≤ v) by omega]

private theorem lkOrList_size_le_uniform {n : Nat} (S : Nat) :
    ∀ xs : List (BDKLKForm n), (∀ x ∈ xs, x.size ≤ S) →
      (lkOrList xs).size ≤ xs.length * (S + 1) + 1
  | [], _ => by simp [lkOrList, BDKLKForm.size]
  | [x], h => by
      have hx := h x List.mem_cons_self
      simp only [lkOrList, List.length_singleton, Nat.one_mul]; omega
  | x :: y :: rest, h => by
      have hx := h x List.mem_cons_self
      have hr := lkOrList_size_le_uniform S (y :: rest) (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp only [lkOrList, BDKLKForm.size, List.length_cons, Nat.add_mul, Nat.one_mul] at hr ⊢
      omega

/-- Quasipolynomial formula-size bound for `dyReach`: `(dyReach edge k base u v).size ≤ B ^ k`
where `B = 8 * (M + 1) ^ 2 + 8` whenever `u ≤ M` and all edge formulas have size `1`. -/
theorem dyReach_size_le {n : Nat} {edge : Nat → Nat → BDKLKForm n}
    (hedge : ∀ a b, (edge a b).size = 1) (M : Nat) :
    ∀ (k base u v : Nat), u ≤ M → (dyReach edge k base u v).size ≤ (8 * (M + 1) ^ 2 + 8) ^ k
  | 0, _, u, v, _ => by dsimp only [dyReach]; split <;> simp [BDKLKForm.size]
  | k + 1, base, u, v, huM => by
      set B := 8 * (M + 1) ^ 2 + 8
      have hBge : 8 ≤ B := by dsimp [B]; omega
      have hBkPos : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
      have hBkLe : B ^ k ≤ B ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [dyReach]
      split
      · simp only [BDKLKForm.size]; exact Nat.one_le_pow _ _ (by omega)
      · split
        · simp only [BDKLKForm.size]; exact Nat.one_le_pow _ _ (by omega)
        · split
          · exact Nat.le_trans (dyReach_size_le hedge M k base u v huM) hBkLe
          · split
            · exact Nat.le_trans (dyReach_size_le hedge M k (base + 2 ^ k) u v huM) hBkLe
            · rename_i hlt hne hnotlt hnotle
              have hmidu : base + 2 ^ k ≤ u := by omega
              have hvmid : v < base + 2 ^ k := by omega
              have hterm : ∀ x ∈ (dyMidPairs (base + 2 ^ k) u v).map (fun ab =>
                  BDKLKForm.and (dyReach edge k (base + 2 ^ k) u ab.1)
                    (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v))),
                  x.size ≤ 2 * B ^ k + 3 := by
                intro x hx; obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hx
                have hmem := (mem_dyMidPairs (by omega) hmidu).mp hab
                have h1 := dyReach_size_le hedge M k (base + 2 ^ k) u a huM
                have h2 := dyReach_size_le hedge M k base b v (by omega)
                have h3 := hedge a b
                simp only [BDKLKForm.size]; dsimp only [B] at h1 h2 ⊢; omega
              have hor := lkOrList_size_le_uniform (2 * B ^ k + 3) _ hterm
              rw [List.length_map, dyMidPairs_length] at hor
              have hlen : (u - (base + 2 ^ k) + 1) * (base + 2 ^ k - v) ≤ (M + 1) ^ 2 := by
                have h1 : u - (base + 2 ^ k) + 1 ≤ M + 1 := by omega
                have h2 : base + 2 ^ k - v ≤ M + 1 := by omega
                have := Nat.mul_le_mul h1 h2; simpa [Nat.pow_two] using this
              have h1 := Nat.mul_le_mul hlen (show 2 * B ^ k + 3 + 1 ≤ 6 * B ^ k by omega)
              have h2 : (M + 1) ^ 2 * (6 * B ^ k) + 1 ≤ B ^ (k + 1) := by
                conv_rhs => rw [Nat.pow_succ, Nat.mul_comm]
                have hBeq : B = 8 * (M + 1) ^ 2 + 8 := rfl
                have h6 : (M + 1) ^ 2 * (6 * B ^ k) = 6 * (M + 1) ^ 2 * B ^ k := by ring
                have h8 : B * B ^ k = 8 * (M + 1) ^ 2 * B ^ k + 8 * B ^ k := by
                  conv_lhs => rw [hBeq]
                  ring
                have hle : 6 * (M + 1) ^ 2 * B ^ k ≤ 8 * (M + 1) ^ 2 * B ^ k :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              exact Nat.le_trans hor (Nat.le_trans (Nat.add_le_add_right h1 1) h2)

/-- Base polynomial factor `100 * (M + 2) ^ 4` for dyadic reachability proof-size bounds. -/
def reachBase (M : Nat) : Nat := 100 * (M + 2) ^ 4

/-- Lower bound `1600 ≤ reachBase M`. -/
theorem reachBase_ge (M : Nat) : 1600 ≤ reachBase M := by
  dsimp only [reachBase]
  have h1 : 16 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_left (show 2 ≤ M + 2 by omega) 4
  omega

private theorem reachBase_gt_B (M : Nat) : 8 * (M + 1) ^ 2 + 8 ≤ reachBase M := by
  dsimp only [reachBase]
  have h16 : 16 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_left (show 2 ≤ M + 2 by omega) 4
  have : (M + 1) ^ 2 ≤ (M + 2) ^ 4 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- Monotonicity of powers of `reachBase M`. -/
theorem reachBase_pow_mono (M : Nat) {a c : Nat} (h : a ≤ c) :
    reachBase M ^ a ≤ reachBase M ^ c :=
  Nat.pow_le_pow_right (by have := reachBase_ge M; omega) h

/-- Positivity `1 ≤ reachBase M ^ k`. -/
theorem reachBase_pow_pos (M k : Nat) : 1 ≤ reachBase M ^ k :=
  Nat.one_le_pow k (reachBase M) (by have := reachBase_ge M; omega)

/-- Multiplicative step bound `1600 * reachBase M ^ a ≤ reachBase M ^ c` for `a + 1 ≤ c`. -/
theorem reachBase_pow_step_le (M a c : Nat) (h : a + 1 ≤ c) :
    1600 * reachBase M ^ a ≤ reachBase M ^ c := by
  have h1 := Nat.mul_le_mul_right (reachBase M ^ a) (reachBase_ge M)
  have h2 : reachBase M * reachBase M ^ a = reachBase M ^ (a + 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
  exact Nat.le_trans h1 (by rw [h2]; exact reachBase_pow_mono M h)

/-- Quadratic upper bound `3 * a * b ≤ 24 * c ^ 2` when `a ≤ c` and `b ≤ 8 * c`. -/
theorem mul3_le_sq {a b c : Nat} (ha : a ≤ c) (hb : b ≤ 8 * c) :
    3 * a * b ≤ 24 * c ^ 2 := by
  have h1 : 3 * a * b ≤ 3 * c * (8 * c) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) hb
  have h2 : 3 * c * (8 * c) = 24 * c ^ 2 := by ring
  omega

/-- Linear upper bound `20 * (M + 2) ≤ reachBase M`. -/
theorem reachBase_M_le (M : Nat) : 20 * (M + 2) ≤ reachBase M := by
  dsimp only [reachBase]
  have : M + 2 ≤ (M + 2) ^ 4 :=
    (Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- Formula-size bound `(dyReach edge k base u v).size ≤ reachBase M ^ k` for `u ≤ M`. -/
theorem dyReach_size_le_reachBase {n : Nat} {edge : Nat → Nat → BDKLKForm n}
    (hedge : ∀ a b, (edge a b).size = 1) (M k base u v : Nat) (huM : u ≤ M) :
    (dyReach edge k base u v).size ≤ reachBase M ^ k :=
  Nat.le_trans (dyReach_size_le hedge M k base u v huM)
    (Nat.pow_le_pow_left (reachBase_gt_B M) k)

private theorem reachBase_M_mul_le (M k : Nat) :
    M * (reachBase M ^ (k + 1) + 2) ≤ reachBase M ^ (2 * k + 2) := by
  have hpos := reachBase_pow_pos M (k + 1)
  have hsq : reachBase M ^ (k + 1) * reachBase M ^ (k + 1) = reachBase M ^ (2 * k + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hge := reachBase_ge M
  have h3 : reachBase M ^ (k + 1) + 2 ≤ 3 * reachBase M ^ (k + 1) := by omega
  have h4 : 3 * M ≤ reachBase M ^ (k + 1) := by
    have : 3 * M ≤ reachBase M := by have := reachBase_M_le M; omega
    exact Nat.le_trans this (Nat.le_trans (Nat.pow_one _).symm.le (reachBase_pow_mono M (by omega)))
  have h5 := Nat.mul_le_mul_left M h3
  have h6 : M * (3 * reachBase M ^ (k + 1)) = (3 * M) * reachBase M ^ (k + 1) := by ring
  have h7 := Nat.mul_le_mul_right (reachBase M ^ (k + 1)) h4
  omega

/-! ### Part 2.3: `LKBuf` Combinators & Two-Way Dyadic Reachability Derivations -/

private theorem mem_size_le_lkOrList {n : Nat} :
    ∀ {xs : List (BDKLKForm n)} {X : BDKLKForm n}, X ∈ xs → X.size ≤ (lkOrList xs).size
  | [], _, h => by cases h
  | [_], _, h => by obtain rfl := List.mem_singleton.mp h; simp [lkOrList]
  | _ :: y :: ys, _, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · simp [lkOrList, BDKLKForm.size]; omega
      · have := mem_size_le_lkOrList ht; simp [lkOrList, BDKLKForm.size]; omega

private theorem treeLK_orList_intro {n : Nat} :
    ∀ (xs : List (BDKLKForm n)) (X : BDKLKForm n), X ∈ xs →
      ∃ t : TreeBDKLK n, t.isValid = true ∧ t.sequent = ⟨[X], [lkOrList xs]⟩ ∧
        t.size ≤ 6 * ((lkOrList xs).size + 1) ^ 2
  | [], _, h => by cases h
  | [a], X, h => by
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨hv, hs, hz⟩ := treeLK_id_spec X [] []
      refine ⟨treeLK_id X [] [], hv, hs, ?_⟩
      simp only [lkOrList, List.map_nil, List.sum_nil, Nat.add_zero] at hz ⊢; nlinarith
  | a :: b :: rest, X, h => by
      have heq : lkOrList (a :: b :: rest) = .or a (lkOrList (b :: rest)) := rfl
      have hposA := a.size_pos; have hposR := (lkOrList (b :: rest)).size_pos
      rcases List.mem_cons.mp h with rfl | hrest
      · obtain ⟨hv, hs, hz⟩ := treeLK_id_spec X [] []
        let t := TreeBDKLK.orR (treeLK_id X [] []) X (lkOrList (b :: rest))
          ⟨[X], [.or X (lkOrList (b :: rest))]⟩
        refine ⟨t, TreeBDKLK.isValid_orR hv List.mem_cons_self
          (by rw [hs]; exact fun _ h => h)
          (by rw [hs]; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self),
          rfl, ?_⟩
        simp only [t, heq, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, BDKLKForm.size] at hz ⊢; nlinarith
      · obtain ⟨t1, hv1, hs1, hz1⟩ := treeLK_orList_intro (b :: rest) X hrest
        have hXle : X.size ≤ (lkOrList (b :: rest)).size := mem_size_le_lkOrList hrest
        let t := TreeBDKLK.orR t1 a (lkOrList (b :: rest)) ⟨[X], [.or a (lkOrList (b :: rest))]⟩
        refine ⟨t, TreeBDKLK.isValid_orR hv1 List.mem_cons_self
          (by rw [hs1]; exact fun _ h => h)
          (by rw [hs1]; intro Y hY; obtain rfl := List.mem_singleton.mp hY
              exact List.mem_cons_of_mem _ List.mem_cons_self), rfl, ?_⟩
        simp only [t, heq, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, BDKLKForm.size] at hz1 ⊢; nlinarith

/-- Append a valid structural (`struct`) step to an `LKBuf`. -/
theorem lkBuf_push_struct {n : Nat} (b : LKBuf n (fun _ => true)) (i : Nat)
    (S₁ S : BDKSeq (BDKLKForm n)) (hi : b.seqAt i = some S₁)
    (ha : ∀ X ∈ S₁.ant, X ∈ S.ant) (hs : ∀ Y ∈ S₁.suc, Y ∈ S.suc) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.seqAt idx = some S ∧ b'.size = b.size + S.size BDKLKForm.size := by
  have hv : (BDKSepLKStep.struct i S).isValid (b.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hi
    simp only [BDKSepLKStep.isValid, hi, Bool.and_eq_true, listSubBool_eq_true_iff]
    exact ⟨ha, hs⟩
  exact lkBuf_push_any b _ hv

/-- Append a valid left-conjunction (`andL`) step to an `LKBuf`. -/
theorem lkBuf_push_andL {n : Nat} (b : LKBuf n (fun _ => true)) (i : Nat)
    (A B : BDKLKForm n) (S₁ S : BDKSeq (BDKLKForm n)) (hi : b.seqAt i = some S₁)
    (hm : .and A B ∈ S.ant) (ha : ∀ X ∈ S₁.ant, X = A ∨ X = B ∨ X ∈ S.ant)
    (hs : ∀ Y ∈ S₁.suc, Y ∈ S.suc) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.seqAt idx = some S ∧ b'.size = b.size + S.size BDKLKForm.size := by
  have hv : (BDKSepLKStep.andL i A B S).isValid (b.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hi
    simp only [BDKSepLKStep.isValid, hi, Bool.and_eq_true, decide_eq_true_eq,
      listSubBool_eq_true_iff]
    exact ⟨⟨hm, fun X hX => by rcases ha X hX with rfl | rfl | h <;> simp [*]⟩, hs⟩
  exact lkBuf_push_any b _ hv

/-- Append a valid left-disjunction (`orL`) step to an `LKBuf`. -/
theorem lkBuf_push_orL {n : Nat} (b : LKBuf n (fun _ => true)) (i₁ i₂ : Nat)
    (A B : BDKLKForm n) (S₁ S₂ S : BDKSeq (BDKLKForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂) (hm : .or A B ∈ S.ant)
    (ha1 : ∀ X ∈ S₁.ant, X = A ∨ X ∈ S.ant) (hs1 : ∀ Y ∈ S₁.suc, Y ∈ S.suc)
    (ha2 : ∀ X ∈ S₂.ant, X = B ∨ X ∈ S.ant) (hs2 : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.seqAt idx = some S ∧ b'.size = b.size + S.size BDKLKForm.size := by
  have hv : (BDKSepLKStep.orL i₁ i₂ A B S).isValid (b.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at h1 h2
    simp only [BDKSepLKStep.isValid, h1, h2, Bool.and_eq_true, decide_eq_true_eq,
      listSubBool_eq_true_iff]
    exact ⟨⟨⟨⟨hm, fun X hX => List.mem_cons.mpr (ha1 X hX)⟩, hs1⟩,
      fun X hX => List.mem_cons.mpr (ha2 X hX)⟩, hs2⟩
  exact lkBuf_push_any b _ hv

private theorem lkBuf_orList_elim {n : Nat} (Γ Δ : List (BDKLKForm n)) (B : Nat) :
    ∀ (xs : List (BDKLKForm n)) (b : LKBuf n (fun _ => true)),
      (∀ X ∈ xs, ∀ b₀ : LKBuf n (fun _ => true),
        ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
          (∀ k S, b₀.seqAt k = some S → b'.seqAt k = some S) ∧
          b'.seqAt idx = some ⟨X :: Γ, Δ⟩ ∧ b'.size ≤ b₀.size + B) →
      ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
        (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.seqAt idx = some ⟨lkOrList xs :: Γ, Δ⟩ ∧
        b'.size ≤ b.size + (xs.length + 1) *
          (B + (lkOrList xs).size + (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 2)
  | [], b, _ => by
      obtain ⟨b', idx, ho, hs, hz⟩ := lkBuf_push_any b
        (.axFalse ⟨.const false :: Γ, Δ⟩) (by simp [BDKSepLKStep.isValid])
      refine ⟨b', idx, ho, hs, ?_⟩
      simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.sum_cons, lkOrList,
        BDKLKForm.size, List.length_nil, Nat.zero_add, Nat.one_mul] at hz ⊢; omega
  | [x], b, hbr => by
      obtain ⟨b', idx, ho, hs, hz⟩ := hbr x List.mem_cons_self b
      refine ⟨b', idx, ho, hs, ?_⟩
      simp only [lkOrList, List.length_singleton]; omega
  | x :: y :: rest, b, hbr => by
      obtain ⟨b1, i1, h1o, h1s, h1z⟩ := hbr x List.mem_cons_self b
      obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_orList_elim Γ Δ B (y :: rest) b1
        (fun Z hZ => hbr Z (List.mem_cons_of_mem _ hZ))
      have heq : lkOrList (x :: y :: rest) = .or x (lkOrList (y :: rest)) := rfl
      obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_orL b2 i1 i2 x (lkOrList (y :: rest)) _ _
        ⟨.or x (lkOrList (y :: rest)) :: Γ, Δ⟩ (h2o _ _ h1s) h2s List.mem_cons_self
        (fun Z hZ => by
          rcases List.mem_cons.mp hZ with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h))
        (fun _ h => h)
        (fun Z hZ => by
          rcases List.mem_cons.mp hZ with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ h))
        (fun _ h => h)
      refine ⟨b3, idx, fun _ _ hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), by rwa [heq], ?_⟩
      have hmon : (lkOrList (y :: rest)).size ≤ (lkOrList (x :: y :: rest)).size := by
        rw [heq]; simp only [BDKLKForm.size]; omega
      set W := B + (lkOrList (x :: y :: rest)).size + (Γ.map BDKLKForm.size).sum +
        (Δ.map BDKLKForm.size).sum + 2
      have hWle : B + (lkOrList (y :: rest)).size + (Γ.map BDKLKForm.size).sum +
          (Δ.map BDKLKForm.size).sum + 2 ≤ W := by dsimp [W]; omega
      have h2' := Nat.le_trans h2z (Nat.add_le_add_left (Nat.mul_le_mul_left _ hWle) _)
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
        Nat.one_mul] at h3z h2' ⊢
      rw [← heq] at h3z; dsimp only [W] at h2' ⊢; omega

/-- Iteratively cut a prefix list `ys` from the succedent of a buffered `LK` sequent. -/
theorem lkBuf_cut_list {n : Nat} (Γ Δ : List (BDKLKForm n)) (B : Nat) :
    ∀ (ys : List (BDKLKForm n)) (b : LKBuf n (fun _ => true)) (i₀ : Nat),
      b.seqAt i₀ = some ⟨Γ, ys ++ Δ⟩ →
      (∀ Y ∈ ys, ∀ b₀ : LKBuf n (fun _ => true),
        ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
          (∀ k S, b₀.seqAt k = some S → b'.seqAt k = some S) ∧
          b'.seqAt idx = some ⟨Y :: Γ, Δ⟩ ∧ b'.size ≤ b₀.size + B) →
      ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
        (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.seqAt idx = some ⟨Γ, Δ⟩ ∧
        b'.size ≤ b.size + ys.length *
          (B + (Γ.map BDKLKForm.size).sum + (ys.map BDKLKForm.size).sum +
            (Δ.map BDKLKForm.size).sum + 2)
  | [], b, i₀, hi₀, _ => ⟨b, i₀, fun _ _ h => h, by simpa using hi₀, by simp⟩
  | y :: yr, b, i₀, hi₀, hbr => by
      obtain ⟨b1, j1, h1o, h1s, h1z⟩ := hbr y List.mem_cons_self b
      obtain ⟨b2, j2, h2o, h2s, h2z⟩ := lkBuf_push_cut b1 i₀ j1 y _ _ ⟨Γ, yr ++ Δ⟩
        (h1o _ _ hi₀) h1s (fun _ h => h)
        (fun Z hZ => by rcases List.mem_cons.mp hZ with rfl | h; exact Or.inl rfl; exact Or.inr h)
        (fun Z hZ => List.mem_cons.mp hZ) (fun Z hZ => List.mem_append_right _ hZ)
      obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_cut_list Γ Δ B yr b2 j2 h2s
        (fun Z hZ => hbr Z (List.mem_cons_of_mem _ hZ))
      refine ⟨b3, idx, fun _ _ hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3s, ?_⟩
      set W := B + (Γ.map BDKLKForm.size).sum + ((y :: yr).map BDKLKForm.size).sum +
        (Δ.map BDKLKForm.size).sum + 2
      have hWle : B + (Γ.map BDKLKForm.size).sum + (yr.map BDKLKForm.size).sum +
          (Δ.map BDKLKForm.size).sum + 2 ≤ W := by
        dsimp [W]; simp only [List.map_cons, List.sum_cons]; omega
      have h3' := Nat.le_trans h3z (Nat.add_le_add_left (Nat.mul_le_mul_left _ hWle) _)
      simp only [BDKSeq.size, List.map_append, List.sum_append, List.length_cons, Nat.add_mul,
        Nat.one_mul] at h2z h3' ⊢
      dsimp only [W] at h3' ⊢; simp only [List.map_cons, List.sum_cons] at h3' ⊢; omega

/-- Helper: derive `⟨[A, B, C], [.and A (.and B C)]⟩` in `LKBuf`. -/
private theorem lkBuf_and3_intro {n : Nat} (b : LKBuf n (fun _ => true)) (A B C : BDKLKForm n) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt idx = some ⟨[A, B, C], [.and A (.and B C)]⟩ ∧
      b'.size ≤ b.size + 12 * (A.size + B.size + C.size + 3) ^ 2 := by
  let Γ := [A, B, C]
  obtain ⟨hvA, hsA, hzA⟩ := treeLK_id_spec A [B, C] []
  obtain ⟨b1, iA, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b _ hvA; rw [hsA] at h1s
  obtain ⟨hvB, hsB, hzB⟩ := treeLK_id_spec B [A, C] []
  obtain ⟨b2, iB0, h2o, h2s, h2z⟩ := lkBuf_pushTree_any b1 _ hvB; rw [hsB] at h2s
  obtain ⟨b3, iB, h3o, h3s, h3z⟩ := lkBuf_push_struct b2 iB0 _ ⟨Γ, [B]⟩ h2s
    (fun X hX => by simp only [Γ, List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
  obtain ⟨hvC, hsC, hzC⟩ := treeLK_id_spec C [A, B] []
  obtain ⟨b4, iC0, h4o, h4s, h4z⟩ := lkBuf_pushTree_any b3 _ hvC; rw [hsC] at h4s
  obtain ⟨b5, iC, h5o, h5s, h5z⟩ := lkBuf_push_struct b4 iC0 _ ⟨Γ, [C]⟩ h4s
    (fun X hX => by simp only [Γ, List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
  obtain ⟨b6, iBC, h6o, h6s, h6z⟩ := lkBuf_push_andR1 b5 iB iC Γ B C
    (h5o _ _ (h4o _ _ h3s)) h5s
  obtain ⟨b7, idx, h7o, h7s, h7z⟩ := lkBuf_push_andR1 b6 iA iBC Γ A (.and B C)
    (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ h1s))))) h6s
  refine ⟨b7, idx, fun _ _ hk =>
    h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hk)))))), h7s, ?_⟩
  simp only [Γ, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, BDKLKForm.size] at hzA hzB hzC h1z h2z h3z h4z h5z h6z h7z ⊢
  nlinarith

/-- Swap the first two elements in a list membership proof. -/
theorem mem_swap2 {α : Type} {a b : α} {xs : List α} {x : α} (h : x ∈ a :: b :: xs) :
    x ∈ b :: a :: xs := by
  rcases List.mem_cons.mp h with rfl | h1
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)

/-- Destructure membership in a two-element list prefix `a :: b :: xs`. -/
theorem mem_cons_or2 {α : Type} {a b : α} {xs : List α} {x : α} (h : x ∈ a :: b :: xs) :
    x = a ∨ x = b ∨ x ∈ xs := by
  rcases List.mem_cons.mp h with rfl | h1
  · exact Or.inl rfl
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h2)

/-- Extract the second element of `a :: b :: xs` as the left disjunct. -/
theorem mem_cons_or_swap {α : Type} {a b : α} {xs : List α} {x : α} (h : x ∈ a :: b :: xs) :
    x = b ∨ x ∈ a :: xs := by
  rcases List.mem_cons.mp h with rfl | h1
  · exact Or.inr List.mem_cons_self
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Forward step-introduction recurrence for `dyReach` in `LKBuf`:
`edge u w, dyReach k base w v ⟹ dyReach k base u v` in quasipolynomial size `≤ R ^ (2 * k + 2)`. -/
theorem lk_dyReach_step_intro {n : Nat} {edge : Nat → Nat → BDKLKForm n}
    (hedge : ∀ a b, (edge a b).size = 1) (M : Nat) :
    ∀ (k base u v w : Nat), base ≤ v → v ≤ w → w < u → u < base + 2 ^ k → u ≤ M →
      ∀ b : LKBuf n (fun _ => true),
        ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
          (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
          b'.seqAt idx = some ⟨[edge u w, dyReach edge k base w v], [dyReach edge k base u v]⟩ ∧
          b'.size ≤ b.size + reachBase M ^ (2 * k + 2)
  | 0, base, u, v, w, hbv, hvw, hwu, hub, _, _ => by simp at hub; omega
  | k + 1, base, u, v, w, hbv, hvw, hwu, hub, huM, b => by
      have hRge : 1600 ≤ reachBase M := reachBase_ge M
      have hSz : ∀ b0 u0 v0, u0 ≤ M → (dyReach edge k b0 u0 v0).size ≤ reachBase M ^ k :=
        fun b0 u0 v0 hu0 => dyReach_size_le_reachBase hedge M k b0 u0 v0 hu0
      have hSz1 : ∀ b0 u0 v0, u0 ≤ M → (dyReach edge (k + 1) b0 u0 v0).size ≤ reachBase M ^ (k + 1) :=
        fun b0 u0 v0 hu0 => dyReach_size_le_reachBase hedge M (k + 1) b0 u0 v0 hu0
      set mid := base + 2 ^ k
      have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      by_cases hum : u < mid
      · rw [dyReach_lt_mid edge k base u v (by omega) hum,
            dyReach_lt_mid edge k base w v hvw (by omega)]
        obtain ⟨b', idx, ho, hs, hz⟩ := lk_dyReach_step_intro hedge M k base u v w hbv hvw hwu hum huM b
        exact ⟨b', idx, ho, hs, Nat.le_trans hz (Nat.add_le_add_left (reachBase_pow_mono M (by omega)) _)⟩
      · by_cases hmv : mid ≤ v
        · rw [dyReach_ge_mid edge k base u v (by omega) hmv,
              dyReach_ge_mid edge k base w v hvw hmv]
          obtain ⟨b', idx, ho, hs, hz⟩ := lk_dyReach_step_intro hedge M k mid u v w hmv hvw hwu
            (by dsimp [mid]; omega) huM b
          exact ⟨b', idx, ho, hs, Nat.le_trans hz (Nat.add_le_add_left (reachBase_pow_mono M (by omega)) _)⟩
        · -- Crossing case: `v < mid ≤ u`
          have heU := dyReach_cross edge k base u v (by omega) (by omega)
          by_cases hwm : w < mid
          · -- Subcase `w < mid`: `(u, w)` is directly in `dyMidPairs mid u v`!
            have heW := dyReach_lt_mid edge k base w v hvw hwm
            let term := BDKLKForm.and (dyReach edge k mid u u)
              (.and (edge u w) (dyReach edge k base w v))
            have hmem : term ∈ (dyMidPairs mid u v).map (fun ab =>
                BDKLKForm.and (dyReach edge k mid u ab.1)
                  (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v))) :=
              List.mem_map.mpr ⟨(u, w), (mem_dyMidPairs (by omega) (by omega)).mpr
                ⟨by omega, Nat.le_refl _, hvw, hwm⟩, rfl⟩
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_and3_intro b (dyReach edge k mid u u)
              (edge u w) (dyReach edge k base w v)
            obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_any b1
              (.axTrue ⟨[], [dyReach edge k mid u u]⟩)
              (by rw [dyReach_self]; simp [BDKSepLKStep.isValid])
            obtain ⟨b3, i3, h3o, h3s, h3z⟩ := lkBuf_push_cut b2 i2 i1 (dyReach edge k mid u u) _ _
              ⟨[edge u w, dyReach edge k base w v], [term]⟩ h2s (h2o _ _ h1s)
              (fun _ h => by cases h) (fun _ h => Or.inl (List.mem_singleton.mp h))
              (fun _ h => List.mem_cons.mp h) (fun _ h => h)
            obtain ⟨tOr, hvOr, hsOr, hzOr⟩ := treeLK_orList_intro _ term hmem
            obtain ⟨b4, i4, h4o, h4s, h4z⟩ := lkBuf_pushTree_any b3 tOr hvOr; rw [hsOr] at h4s
            obtain ⟨b5, idx, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 i3 i4 term _ _
              ⟨[edge u w, dyReach edge (k + 1) base w v], [dyReach edge (k + 1) base u v]⟩
              (h4o _ _ h3s) h4s (by rw [heW]; exact fun _ h => h)
              (fun _ h => Or.inl (List.mem_singleton.mp h))
              (fun _ h => Or.inl (List.mem_singleton.mp h))
              (by rw [heU]; exact fun _ h => h)
            refine ⟨b5, idx, fun _ _ hm => h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm)))), h5s, ?_⟩
            have hsu := hSz1 base u v huM; have hsw := hSz1 base w v (by omega)
            have hsw0 := hSz base w v (by omega); have hew := hedge u w
            have hsuu : (dyReach edge k mid u u).size = 1 := by rw [dyReach_self]; rfl
            have hr1 : reachBase M ^ (k + 1) * reachBase M ^ (k + 1) = reachBase M ^ (2 * k + 2) := by
              rw [← Nat.pow_add]; congr 1; omega
            have hr2 : reachBase M ^ (2 * k + 2) * reachBase M ^ 2 = reachBase M ^ (2 * (k + 1) + 2) := by
              rw [← Nat.pow_add]; congr 1
            have hRk1 : 1 ≤ reachBase M ^ (k + 1) := reachBase_pow_pos M (k + 1)
            have hRk2 : reachBase M ^ (k + 1) ≤ reachBase M ^ (2 * k + 2) := reachBase_pow_mono M (by omega)
            have hRk3 : reachBase M ^ k ≤ reachBase M ^ (k + 1) := reachBase_pow_mono M (by omega)
            rw [← heU] at hzOr
            simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, Nat.add_zero, term, BDKLKForm.size, hew, hsuu] at h1z h2z h3z
            simp only [BDKSeq.size, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, Nat.add_zero, hew] at h4z h5z hzOr ⊢
            have h1z' : b1.size ≤ b.size + 12 * (6 * reachBase M ^ (k + 1)) ^ 2 :=
              Nat.le_trans h1z (Nat.add_le_add_left (Nat.mul_le_mul_left 12
                (Nat.pow_le_pow_left (by omega) 2)) _)
            have hzOr' : tOr.size ≤ 6 * (2 * reachBase M ^ (k + 1)) ^ 2 :=
              Nat.le_trans hzOr (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
            have hsq1 : 12 * (6 * reachBase M ^ (k + 1)) ^ 2 = 432 * reachBase M ^ (2 * k + 2) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]; ring
            have hsq2 : 6 * (2 * reachBase M ^ (k + 1)) ^ 2 = 24 * reachBase M ^ (2 * k + 2) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]; ring
            have hR2 : 1600 * reachBase M ^ (2 * k + 2) ≤ reachBase M ^ (2 * (k + 1) + 2) :=
              reachBase_pow_step_le M (2 * k + 2) (2 * (k + 1) + 2) (by omega)
            omega
          · -- Subcase `mid ≤ w`: apply `lkBuf_orList_elim` to `dyReach (k+1) base w v`!
            have heW := dyReach_cross edge k base w v (by omega) (by omega)
            rw [heW]
            have hBr : ∀ X ∈ (dyMidPairs mid w v).map (fun ab =>
                BDKLKForm.and (dyReach edge k mid w ab.1)
                  (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v))),
                ∀ b₀ : LKBuf n (fun _ => true),
                  ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
                    (∀ m S, b₀.seqAt m = some S → b'.seqAt m = some S) ∧
                    b'.seqAt idx = some ⟨[X, edge u w], [dyReach edge (k + 1) base u v]⟩ ∧
                    b'.size ≤ b₀.size + 500 * reachBase M ^ (2 * k + 2) := by
              intro X hX b₀
              obtain ⟨⟨a, c⟩, hac, rfl⟩ := List.mem_map.mp hX
              have hmem := (mem_dyMidPairs (by omega) (by omega)).mp hac
              obtain ⟨b1, jIH, h1o, h1s, h1z⟩ := lk_dyReach_step_intro hedge M k mid u a w
                hmem.1 hmem.2.1 hwu (by dsimp [mid]; omega) huM b₀
              let termU := BDKLKForm.and (dyReach edge k mid u a)
                (.and (edge a c) (dyReach edge k base c v))
              have hmemU : termU ∈ (dyMidPairs mid u v).map (fun ab =>
                  BDKLKForm.and (dyReach edge k mid u ab.1)
                    (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v))) :=
                List.mem_map.mpr ⟨(a, c), (mem_dyMidPairs (by omega) (by omega)).mpr
                  ⟨hmem.1, by omega, hmem.2.2.1, hmem.2.2.2⟩, rfl⟩
              obtain ⟨b2, j3, h2o, h2s, h2z⟩ := lkBuf_and3_intro b1
                (dyReach edge k mid u a) (edge a c) (dyReach edge k base c v)
              obtain ⟨tOr, hvOr, hsOr, hzOr⟩ := treeLK_orList_intro _ termU hmemU
              obtain ⟨b3, jOr, h3o, h3s, h3z⟩ := lkBuf_pushTree_any b2 tOr hvOr; rw [hsOr] at h3s
              obtain ⟨b4, jU, h4o, h4s, h4z⟩ := lkBuf_push_cut b3 j3 jOr termU _ _
                ⟨[dyReach edge k mid u a, edge a c, dyReach edge k base c v],
                  [dyReach edge (k + 1) base u v]⟩
                (h3o _ _ h2s) h3s (fun _ h => h) (fun _ h => Or.inl (List.mem_singleton.mp h))
                (fun _ h => Or.inl (List.mem_singleton.mp h)) (by rw [heU]; exact fun _ h => h)
              obtain ⟨b5, jC, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 jIH jU (dyReach edge k mid u a) _ _
                ⟨[edge u w, dyReach edge k mid w a, edge a c, dyReach edge k base c v],
                  [dyReach edge (k + 1) base u v]⟩
                (h4o _ _ (h3o _ _ (h2o _ _ h1s))) h4s
                (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                               · exact List.mem_cons_self
                               · obtain rfl := List.mem_singleton.mp h1
                                 exact List.mem_cons_of_mem _ List.mem_cons_self)
                (fun _ h => Or.inl (List.mem_singleton.mp h))
                (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                               · exact Or.inl rfl
                               · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)))
                (fun _ h => h)
              obtain ⟨b6, jA1, h6o, h6s, h6z⟩ := lkBuf_push_andL b5 jC (edge a c)
                (dyReach edge k base c v) _
                ⟨[edge u w, dyReach edge k mid w a, .and (edge a c) (dyReach edge k base c v)],
                  [dyReach edge (k + 1) base u v]⟩ h5s (by simp)
                (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                               · exact Or.inr (Or.inr List.mem_cons_self)
                               · rcases List.mem_cons.mp h1 with rfl | h2
                                 · exact Or.inr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
                                 · rcases List.mem_cons.mp h2 with rfl | h3
                                   · exact Or.inl rfl
                                   · obtain rfl := List.mem_singleton.mp h3; exact Or.inr (Or.inl rfl))
                (fun _ h => h)
              obtain ⟨b7, idx, h7o, h7s, h7z⟩ := lkBuf_push_andL b6 jA1 (dyReach edge k mid w a)
                (.and (edge a c) (dyReach edge k base c v)) _
                ⟨[.and (dyReach edge k mid w a) (.and (edge a c) (dyReach edge k base c v)), edge u w],
                  [dyReach edge (k + 1) base u v]⟩ h6s List.mem_cons_self
                (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                               · exact Or.inr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
                               · rcases List.mem_cons.mp h1 with rfl | h2
                                 · exact Or.inl rfl
                                 · obtain rfl := List.mem_singleton.mp h2; exact Or.inr (Or.inl rfl))
                (fun _ h => h)
              refine ⟨b7, idx, fun _ _ hm =>
                h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm)))))), h7s, ?_⟩
              have hs1 := hSz1 base u v huM; have hs2 := hSz mid u a huM
              have hs3 := hSz mid w a (by omega); have hs4 := hSz base c v (by omega)
              have he1 := hedge u w; have he2 := hedge a c
              have hRk1 : 1 ≤ reachBase M ^ (k + 1) := reachBase_pow_pos M (k + 1)
              have hRkk : reachBase M ^ k ≤ reachBase M ^ (k + 1) := reachBase_pow_mono M (by omega)
              have hRk2 : reachBase M ^ (k + 1) ≤ reachBase M ^ (2 * k + 2) :=
                reachBase_pow_mono M (by omega)
              have hRsq : reachBase M ^ (k + 1) * reachBase M ^ (k + 1) =
                  reachBase M ^ (2 * k + 2) := by rw [← Nat.pow_add]; congr 1; omega
              rw [← heU] at hzOr
              simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero, BDKLKForm.size, he1, he2] at h2z h3z h4z h5z h6z h7z hzOr ⊢
              have h2z' : b2.size ≤ b1.size + 12 * (6 * reachBase M ^ (k + 1)) ^ 2 :=
                Nat.le_trans h2z (Nat.add_le_add_left (Nat.mul_le_mul_left 12
                  (Nat.pow_le_pow_left (by omega) 2)) _)
              have hzOr' : tOr.size ≤ 6 * (2 * reachBase M ^ (k + 1)) ^ 2 :=
                Nat.le_trans hzOr (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
              have hsq1 : 12 * (6 * reachBase M ^ (k + 1)) ^ 2 = 432 * reachBase M ^ (2 * k + 2) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]; ring
              have hsq2 : 6 * (2 * reachBase M ^ (k + 1)) ^ 2 = 24 * reachBase M ^ (2 * k + 2) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]; ring
              omega
            obtain ⟨b1, jE, h1o, h1s, h1z⟩ := lkBuf_orList_elim [edge u w]
              [dyReach edge (k + 1) base u v] (500 * reachBase M ^ (2 * k + 2)) _ b hBr
            obtain ⟨b2, idx, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 jE _
              ⟨[edge u w, dyReach edge (k + 1) base w v], [dyReach edge (k + 1) base u v]⟩ h1s
              (by rw [heW]; exact fun _ h => mem_swap2 h) (fun _ h => h)
            refine ⟨b2, idx, fun _ _ hm => h2o _ _ (h1o _ _ hm), by rwa [← heW], ?_⟩
            rw [List.length_map, dyMidPairs_length] at h1z
            have hplen : (w - mid + 1) * (mid - v) ≤ (M + 1) ^ 2 := by
              have := Nat.mul_le_mul (show w - mid + 1 ≤ M + 1 by omega)
                (show mid - v ≤ M + 1 by omega)
              simpa [Nat.pow_two] using this
            have hsu := hSz1 base u v huM; have hsw := hSz1 base w v (by omega)
            have hew := hedge u w
            have hRk2 : reachBase M ^ (k + 1) ≤ reachBase M ^ (2 * k + 2) :=
              reachBase_pow_mono M (by omega)
            have hRk1 : 1 ≤ reachBase M ^ (2 * k + 2) := reachBase_pow_pos M (2 * k + 2)
            have hM2R : 510 * ((M + 1) ^ 2 + 1) ≤ 15 * reachBase M := by
              dsimp only [reachBase]
              have h16 : 16 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_left (show 2 ≤ M + 2 by omega) 4
              have : (M + 1) ^ 2 ≤ (M + 2) ^ 4 :=
                Nat.le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) (by omega))
              omega
            rw [← heW] at h1z
            simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero, hew] at h1z h2z ⊢
            have hStep1 : ((w - mid + 1) * (mid - v) + 1) *
                (500 * reachBase M ^ (2 * k + 2) + (dyReach edge (k + 1) base w v).size + 1 +
                  (dyReach edge (k + 1) base u v).size + 2) ≤
                15 * reachBase M * reachBase M ^ (2 * k + 2) := by
              have ha := Nat.mul_le_mul (show (w - mid + 1) * (mid - v) + 1 ≤ (M + 1) ^ 2 + 1 by omega)
                (show 500 * reachBase M ^ (2 * k + 2) + (dyReach edge (k + 1) base w v).size + 1 +
                  (dyReach edge (k + 1) base u v).size + 2 ≤ 510 * reachBase M ^ (2 * k + 2) by omega)
              have hb : ((M + 1) ^ 2 + 1) * (510 * reachBase M ^ (2 * k + 2)) =
                  (510 * ((M + 1) ^ 2 + 1)) * reachBase M ^ (2 * k + 2) := by ring
              exact Nat.le_trans ha (by rw [hb]; exact Nat.mul_le_mul_right _ hM2R)
            have hRmul : 15 * reachBase M * reachBase M ^ (2 * k + 2) +
                5 * reachBase M ^ (2 * k + 2) ≤ reachBase M ^ (2 * (k + 1) + 2) := by
              have hr : reachBase M ^ (2 * (k + 1) + 2) =
                  reachBase M ^ 2 * reachBase M ^ (2 * k + 2) := by
                rw [← Nat.pow_add]; congr 1; omega
              have h16 : 15 * reachBase M + 5 ≤ reachBase M ^ 2 := by nlinarith only [hRge]
              rw [hr]
              have : 15 * reachBase M * reachBase M ^ (2 * k + 2) +
                  5 * reachBase M ^ (2 * k + 2) =
                  (15 * reachBase M + 5) * reachBase M ^ (2 * k + 2) := by ring
              rw [this]; exact Nat.mul_le_mul_right _ h16
            omega

/-- Helper for `lk_dyReach_step_elim`: single `w`-cut branch in the crossing case. -/
private theorem lk_dyReach_elim_w_step {n : Nat} {edge : Nat → Nat → BDKLKForm n}
    (hedge : ∀ a b, (edge a b).size = 1) (M k base u v a c w : Nat)
    (huM : u ≤ M) (hvm : v < base + 2 ^ k) (hma : base + 2 ^ k ≤ a) (haw : a ≤ w) (hwu : w < u)
    (hvc : v ≤ c) (hcm : c < base + 2 ^ k) (b' : LKBuf n (fun _ => true)) :
    let mid := base + 2 ^ k
    let goalSuc := (List.range (u - v)).map (fun dw =>
      BDKLKForm.and (edge u (v + dw)) (dyReach edge (k + 1) base (v + dw) v))
    let Γc := [edge a c, dyReach edge k base c v, dyReach edge k mid u a]
    ∃ (b'' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b'.seqAt m = some S → b''.seqAt m = some S) ∧
      b''.seqAt idx = some ⟨.and (edge u w) (dyReach edge k mid w a) :: Γc, goalSuc⟩ ∧
      b''.size ≤ b'.size + 600 * reachBase M ^ (2 * k + 2) := by
  intro mid goalSuc Γc
  have hSz : ∀ b0 u0 v0, u0 ≤ M → (dyReach edge k b0 u0 v0).size ≤ reachBase M ^ k :=
    fun b0 u0 v0 hu0 => dyReach_size_le_reachBase hedge M k b0 u0 v0 hu0
  have hSz1 : ∀ b0 u0 v0, u0 ≤ M → (dyReach edge (k + 1) b0 u0 v0).size ≤ reachBase M ^ (k + 1) :=
    fun b0 u0 v0 hu0 => dyReach_size_le_reachBase hedge M (k + 1) b0 u0 v0 hu0
  have hGoalSum : (goalSuc.map BDKLKForm.size).sum ≤ M * (reachBase M ^ (k + 1) + 2) := by
    have hsum : ∀ (r : Nat), r ≤ u - v →
        (((List.range r).map (fun dw =>
          BDKLKForm.and (edge u (v + dw)) (dyReach edge (k + 1) base (v + dw) v))).map
          BDKLKForm.size).sum ≤ r * (reachBase M ^ (k + 1) + 2) := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r ih =>
          intro hr; rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
          have h1 := ih (by omega); have h2 := hSz1 base (v + r) v (by omega)
          have h3 := hedge u (v + r)
          simp only [List.map_singleton, List.sum_singleton, BDKLKForm.size, h3,
            Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans (hsum (u - v) (Nat.le_refl _)) (Nat.mul_le_mul_right _ (by omega))
  have heW := dyReach_cross edge k base w v hvm (by omega)
  let termW := BDKLKForm.and (dyReach edge k mid w a) (.and (edge a c) (dyReach edge k base c v))
  have hmemW : termW ∈ (dyMidPairs mid w v).map (fun ab =>
      BDKLKForm.and (dyReach edge k mid w ab.1)
        (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v))) :=
    List.mem_map.mpr ⟨(a, c), (mem_dyMidPairs (by omega) (by omega)).mpr ⟨hma, haw, hvc, hcm⟩, rfl⟩
  obtain ⟨ba, ia, hao, has, haz⟩ := lkBuf_and3_intro b'
    (dyReach edge k mid w a) (edge a c) (dyReach edge k base c v)
  obtain ⟨tOr, hvOr, hsOr, hzOr⟩ := treeLK_orList_intro _ termW hmemW
  obtain ⟨bb, ib, hbo, hbs, hbz⟩ := lkBuf_pushTree_any ba tOr hvOr; rw [hsOr] at hbs
  obtain ⟨bc, ic, hco, hcs, hcz⟩ := lkBuf_push_cut bb ia ib termW _ _
    ⟨edge u w :: dyReach edge k mid w a :: Γc, [dyReach edge (k + 1) base w v]⟩
    (hbo _ _ has) hbs
    (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                   · exact List.mem_cons_of_mem _ List.mem_cons_self
                   · rcases List.mem_cons.mp h1 with rfl | h2
                     · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                     · obtain rfl := List.mem_singleton.mp h2
                       exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                         (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun _ h => Or.inl (List.mem_singleton.mp h))
    (fun _ h => Or.inl (List.mem_singleton.mp h)) (by rw [heW]; exact fun _ h => h)
  obtain ⟨hvE, hsE, hzE⟩ := treeLK_id_spec (edge u w) (dyReach edge k mid w a :: Γc) []
  obtain ⟨bd, idE, hdo, hds, hdz⟩ := lkBuf_pushTree_any bc _ hvE; rw [hsE] at hds
  obtain ⟨be, ie, heo, hes, hez⟩ := lkBuf_push_andR1 bd idE ic
    (edge u w :: dyReach edge k mid w a :: Γc) (edge u w)
    (dyReach edge (k + 1) base w v) hds (hdo _ _ hcs)
  obtain ⟨bf, iff, hfo, hfs, hfz⟩ := lkBuf_push_andL be ie (edge u w) (dyReach edge k mid w a) _
    ⟨.and (edge u w) (dyReach edge k mid w a) :: Γc, goalSuc⟩ hes List.mem_cons_self
    (fun _ h => by rcases mem_cons_or2 h with rfl | rfl | h1
                   · exact Or.inl rfl
                   · exact Or.inr (Or.inl rfl)
                   · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h1)))
    (fun Z hZ => by
      obtain rfl := List.mem_singleton.mp hZ
      exact List.mem_map.mpr ⟨w - v, List.mem_range.mpr (by omega), by
        have hwv : v + (w - v) = w := by omega
        rw [hwv]⟩)
  refine ⟨bf, iff, fun _ _ hm => hfo _ _ (heo _ _ (hdo _ _ (hco _ _ (hbo _ _ (hao _ _ hm))))), hfs, ?_⟩
  have hs1 := hSz1 base w v (by omega); have hs2 := hSz mid w a (by omega)
  have hs3 := hSz base c v (by omega); have hs4 := hSz mid u a huM
  have he1 := hedge u w; have he2 := hedge a c
  have hRk1 : 1 ≤ reachBase M ^ (k + 1) := reachBase_pow_pos M (k + 1)
  have hRkk : reachBase M ^ k ≤ reachBase M ^ (k + 1) := reachBase_pow_mono M (by omega)
  have hRk2 : reachBase M ^ (k + 1) ≤ reachBase M ^ (2 * k + 2) := reachBase_pow_mono M (by omega)
  have hRsq : reachBase M ^ (k + 1) * reachBase M ^ (k + 1) = reachBase M ^ (2 * k + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hMR : M * (reachBase M ^ (k + 1) + 2) ≤ reachBase M ^ (2 * k + 2) := reachBase_M_mul_le M k
  rw [← heW] at hzOr
  simp only [Γc, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, he1, he2] at haz hbz hcz hdz
  simp only [Γc, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, BDKLKForm.size, he1, he2] at hez hfz hzOr hzE ⊢
  have haz' : ba.size ≤ b'.size + 12 * (6 * reachBase M ^ (k + 1)) ^ 2 :=
    Nat.le_trans haz (Nat.add_le_add_left (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega) 2)) _)
  have hzOr' : tOr.size ≤ 6 * (2 * reachBase M ^ (k + 1)) ^ 2 :=
    Nat.le_trans hzOr (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
  have hzE' := Nat.le_trans hzE (mul3_le_sq (c := reachBase M ^ (k + 1)) (by omega) (by omega))
  have hsq1 : 12 * (6 * reachBase M ^ (k + 1)) ^ 2 = 432 * reachBase M ^ (2 * k + 2) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]; ring
  have hsq2 : 6 * (2 * reachBase M ^ (k + 1)) ^ 2 = 24 * reachBase M ^ (2 * k + 2) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]; ring
  have hsq3 : 24 * (reachBase M ^ (k + 1)) ^ 2 = 24 * reachBase M ^ (2 * k + 2) := by
    rw [← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
  omega

/-- Backward step-elimination recurrence for `dyReach` in `LKBuf`:
`dyReach k base u v ⟹ { edge u w ∧ dyReach k base w v | v ≤ w < u }` in quasipolynomial size
`≤ R ^ (2 * k + 2)`. -/
theorem lk_dyReach_step_elim {n : Nat} {edge : Nat → Nat → BDKLKForm n}
    (hedge : ∀ a b, (edge a b).size = 1) (M : Nat) :
    ∀ (k base u v : Nat), base ≤ v → v < u → u < base + 2 ^ k → u ≤ M →
      ∀ b : LKBuf n (fun _ => true),
        ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
          (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
          b'.seqAt idx = some ⟨[dyReach edge k base u v],
            (List.range (u - v)).map (fun dw =>
              .and (edge u (v + dw)) (dyReach edge k base (v + dw) v))⟩ ∧
          b'.size ≤ b.size + reachBase M ^ (2 * k + 2)
  | 0, base, u, v, hbv, hvu, hub, _, _ => by simp at hub; omega
  | k + 1, base, u, v, hbv, hvu, hub, huM, b => by
      have hRge : 1600 ≤ reachBase M := reachBase_ge M
      have hSz : ∀ b0 u0 v0, u0 ≤ M → (dyReach edge k b0 u0 v0).size ≤ reachBase M ^ k :=
        fun b0 u0 v0 hu0 => dyReach_size_le_reachBase hedge M k b0 u0 v0 hu0
      have hSz1 : ∀ b0 u0 v0, u0 ≤ M → (dyReach edge (k + 1) b0 u0 v0).size ≤ reachBase M ^ (k + 1) :=
        fun b0 u0 v0 hu0 => dyReach_size_le_reachBase hedge M (k + 1) b0 u0 v0 hu0
      set mid := base + 2 ^ k
      have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      let goalSuc := (List.range (u - v)).map (fun dw =>
        BDKLKForm.and (edge u (v + dw)) (dyReach edge (k + 1) base (v + dw) v))
      have hGoalSum : (goalSuc.map BDKLKForm.size).sum ≤ M * (reachBase M ^ (k + 1) + 2) := by
        have hsum : ∀ (r : Nat), r ≤ u - v →
            (((List.range r).map (fun dw =>
              BDKLKForm.and (edge u (v + dw)) (dyReach edge (k + 1) base (v + dw) v))).map
              BDKLKForm.size).sum ≤ r * (reachBase M ^ (k + 1) + 2) := by
          intro r; induction r with
          | zero => intro _; simp
          | succ r ih =>
              intro hr
              rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
              have h1 := ih (by omega); have h2 := hSz1 base (v + r) v (by omega)
              have h3 := hedge u (v + r)
              simp only [List.map_singleton, List.sum_singleton, BDKLKForm.size, h3,
                Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans (hsum (u - v) (Nat.le_refl _)) (Nat.mul_le_mul_right _ (by omega))
      by_cases hum : u < mid
      · have hEqSuc : goalSuc = (List.range (u - v)).map (fun dw =>
            .and (edge u (v + dw)) (dyReach edge k base (v + dw) v)) := by
          apply List.map_congr_left; intro dw hdw; rw [List.mem_range] at hdw
          congr 1; exact dyReach_lt_mid edge k base (v + dw) v (by omega) (by omega)
        rw [dyReach_lt_mid edge k base u v (by omega) hum,
            show (List.range (u - v)).map _ = goalSuc from rfl, hEqSuc]
        obtain ⟨b', idx, ho, hs, hz⟩ := lk_dyReach_step_elim hedge M k base u v hbv hvu hum huM b
        exact ⟨b', idx, ho, hs, Nat.le_trans hz (Nat.add_le_add_left (reachBase_pow_mono M (by omega)) _)⟩
      · by_cases hmv : mid ≤ v
        · have hEqSuc : goalSuc = (List.range (u - v)).map (fun dw =>
              .and (edge u (v + dw)) (dyReach edge k mid (v + dw) v)) := by
            apply List.map_congr_left; intro dw hdw; rw [List.mem_range] at hdw
            congr 1; exact dyReach_ge_mid edge k base (v + dw) v (by omega) hmv
          rw [dyReach_ge_mid edge k base u v (by omega) hmv,
              show (List.range (u - v)).map _ = goalSuc from rfl, hEqSuc]
          obtain ⟨b', idx, ho, hs, hz⟩ := lk_dyReach_step_elim hedge M k mid u v hmv hvu
            (by dsimp [mid]; omega) huM b
          exact ⟨b', idx, ho, hs, Nat.le_trans hz (Nat.add_le_add_left (reachBase_pow_mono M (by omega)) _)⟩
        · -- Crossing case: `v < mid ≤ u`
          have heU := dyReach_cross edge k base u v (by omega) (by omega)
          rw [heU]
          have hBr : ∀ X ∈ (dyMidPairs mid u v).map (fun ab =>
              BDKLKForm.and (dyReach edge k mid u ab.1)
                (.and (edge ab.1 ab.2) (dyReach edge k base ab.2 v))),
              ∀ b₀ : LKBuf n (fun _ => true),
                ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
                  (∀ m S, b₀.seqAt m = some S → b'.seqAt m = some S) ∧
                  b'.seqAt idx = some ⟨[X], goalSuc⟩ ∧
                  b'.size ≤ b₀.size + 700 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) := by
            intro X hX b₀
            obtain ⟨⟨a, c⟩, hac, rfl⟩ := List.mem_map.mp hX
            have hmem := (mem_dyMidPairs (by omega) (by omega)).mp hac
            by_cases hau : a = u
            · -- Direct crossing step `a = u`
              subst a
              have heC := dyReach_lt_mid edge k base c v hmem.2.2.1 hmem.2.2.2
              let target := BDKLKForm.and (edge u c) (dyReach edge k base c v)
              obtain ⟨hvId, hsId, hzId⟩ := treeLK_id_spec target [] []
              obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b₀ _ hvId; rw [hsId] at h1s
              obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_andL b1 i1 (dyReach edge k mid u u) target _
                ⟨[.and (dyReach edge k mid u u) target], goalSuc⟩ h1s List.mem_cons_self
                (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact Or.inr (Or.inl rfl))
                (fun Y hY => by
                  obtain rfl := List.mem_singleton.mp hY
                  exact List.mem_map.mpr ⟨c - v, List.mem_range.mpr (by omega), by
                    have hcv : v + (c - v) = c := by omega
                    rw [hcv, heC]⟩)
              refine ⟨b2, i2, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
              have hsc := hSz base c v (by omega); have hec := hedge u c
              have hsuu : (dyReach edge k mid u u).size = 1 := by rw [dyReach_self]; rfl
              have hRk1 : 1 ≤ reachBase M ^ (k + 1) := reachBase_pow_pos M (k + 1)
              have hRkk : reachBase M ^ k ≤ reachBase M ^ (k + 1) := reachBase_pow_mono M (by omega)
              have hRk2 : reachBase M ^ (k + 1) ≤ reachBase M ^ (2 * k + 2) :=
                reachBase_pow_mono M (by omega)
              have hRsq : reachBase M ^ (k + 1) * reachBase M ^ (k + 1) =
                  reachBase M ^ (2 * k + 2) := by rw [← Nat.pow_add]; congr 1; omega
              have hMR : M * (reachBase M ^ (k + 1) + 2) ≤ reachBase M ^ (2 * k + 2) :=
                reachBase_M_mul_le M k
              simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                Nat.add_zero, target, BDKLKForm.size, hec, hsuu] at hzId h1z h2z ⊢
              have hzId' := Nat.le_trans hzId (mul3_le_sq (c := 3 * reachBase M ^ (k + 1)) (by omega) (by omega))
              have hsq : 24 * (3 * reachBase M ^ (k + 1)) ^ 2 = 216 * reachBase M ^ (2 * k + 2) := by
                rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]; ring
              have hM2 : 1 ≤ (M + 2) ^ 2 := Nat.one_le_pow 2 (M + 2) (by omega)
              have h700 : 700 * reachBase M ^ (2 * k + 2) ≤
                  700 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) := by
                have := Nat.mul_le_mul_left 700 hM2
                have := Nat.mul_le_mul_right (reachBase M ^ (2 * k + 2)) this; omega
              omega
            · -- Recursive case `a < u`
              obtain ⟨b1, iIH, h1o, h1s, h1z⟩ := lk_dyReach_step_elim hedge M k mid u a
                hmem.1 (by omega) (by dsimp [mid]; omega) huM b₀
              let ys := (List.range (u - a)).map (fun dw =>
                BDKLKForm.and (edge u (a + dw)) (dyReach edge k mid (a + dw) a))
              let Γc := [edge a c, dyReach edge k base c v, dyReach edge k mid u a]
              obtain ⟨b2, iW, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 iIH _ ⟨Γc, ys ++ goalSuc⟩ h1s
                (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; simp [Γc])
                (fun Y hY => List.mem_append_left _ hY)
              obtain ⟨b3, iCut, h3o, h3s, h3z⟩ := lkBuf_cut_list Γc goalSuc (600 * reachBase M ^ (2 * k + 2))
                ys b2 iW h2s (fun Y hY b' => by
                  obtain ⟨dw, hdw, rfl⟩ := List.mem_map.mp hY; rw [List.mem_range] at hdw
                  exact lk_dyReach_elim_w_step hedge M k base u v a c (a + dw) huM
                    (by omega) hmem.1 (by omega) (by omega) hmem.2.2.1 hmem.2.2.2 b')
              obtain ⟨b4, iA1, h4o, h4s, h4z⟩ := lkBuf_push_andL b3 iCut (edge a c)
                (dyReach edge k base c v) _
                ⟨[.and (edge a c) (dyReach edge k base c v), dyReach edge k mid u a], goalSuc⟩
                h3s List.mem_cons_self
                (fun _ h => by rcases mem_cons_or2 h with rfl | rfl | h1
                               · exact Or.inl rfl
                               · exact Or.inr (Or.inl rfl)
                               · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h1))) (fun _ h => h)
              obtain ⟨b5, idx, h5o, h5s, h5z⟩ := lkBuf_push_andL b4 iA1 (dyReach edge k mid u a)
                (.and (edge a c) (dyReach edge k base c v)) _
                ⟨[.and (dyReach edge k mid u a) (.and (edge a c) (dyReach edge k base c v))],
                  goalSuc⟩ h4s List.mem_cons_self
                (fun _ h => by rcases List.mem_cons.mp h with rfl | h1
                               · exact Or.inr (Or.inl rfl)
                               · obtain rfl := List.mem_singleton.mp h1; exact Or.inl rfl)
                (fun _ h => h)
              refine ⟨b5, idx, fun _ _ hm =>
                h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm)))), h5s, ?_⟩
              have hysLen : ys.length ≤ M := by simp only [ys, List.length_map, List.length_range]; omega
              have hysSum : (ys.map BDKLKForm.size).sum ≤ M * (reachBase M ^ k + 2) := by
                have hsum : ∀ (r : Nat), r ≤ u - a →
                    (((List.range r).map (fun dw =>
                      BDKLKForm.and (edge u (a + dw)) (dyReach edge k mid (a + dw) a))).map
                      BDKLKForm.size).sum ≤ r * (reachBase M ^ k + 2) := by
                  intro r; induction r with
                  | zero => intro _; simp
                  | succ r ih =>
                      intro hr
                      rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
                      have h1 := ih (by omega); have h2 := hSz mid (a + r) a (by omega)
                      have h3 := hedge u (a + r)
                      simp only [List.map_singleton, List.sum_singleton, BDKLKForm.size, h3,
                        Nat.add_mul, Nat.one_mul]; omega
                exact Nat.le_trans (hsum (u - a) (Nat.le_refl _)) (Nat.mul_le_mul_right _ (by omega))
              have hs1 := hSz mid u a huM; have hs2 := hSz base c v (by omega); have hec := hedge a c
              have hRk1 : 1 ≤ reachBase M ^ (k + 1) := reachBase_pow_pos M (k + 1)
              have hRkk : reachBase M ^ k ≤ reachBase M ^ (k + 1) := reachBase_pow_mono M (by omega)
              have hRk2 : reachBase M ^ (k + 1) ≤ reachBase M ^ (2 * k + 2) :=
                reachBase_pow_mono M (by omega)
              have hMR : M * (reachBase M ^ (k + 1) + 2) ≤ reachBase M ^ (2 * k + 2) :=
                reachBase_M_mul_le M k
              have hysM : M * (reachBase M ^ k + 2) ≤ reachBase M ^ (2 * k + 2) :=
                Nat.le_trans (Nat.mul_le_mul_left M (by omega)) hMR
              simp only [Γc, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, Nat.add_zero, List.map_append, List.sum_append, BDKLKForm.size,
                hec] at h2z h3z h4z h5z ⊢
              have h3b : ys.length * (600 * reachBase M ^ (2 * k + 2) +
                  (1 + ((dyReach edge k base c v).size + (dyReach edge k mid u a).size)) +
                  (ys.map BDKLKForm.size).sum + (goalSuc.map BDKLKForm.size).sum + 2) ≤
                  610 * M * reachBase M ^ (2 * k + 2) := by
                have ha := Nat.mul_le_mul hysLen (show 600 * reachBase M ^ (2 * k + 2) +
                  (1 + ((dyReach edge k base c v).size + (dyReach edge k mid u a).size)) +
                  (ys.map BDKLKForm.size).sum + (goalSuc.map BDKLKForm.size).sum + 2 ≤
                  610 * reachBase M ^ (2 * k + 2) by omega)
                have hr : M * (610 * reachBase M ^ (2 * k + 2)) =
                    610 * M * reachBase M ^ (2 * k + 2) := by ring
                omega
              have hMsq : 610 * M + 30 ≤ 700 * (M + 2) ^ 2 := by
                have h1 : M + 2 ≤ (M + 2) ^ 2 :=
                  (Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
                have h2 : 4 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (show 2 ≤ M + 2 by omega) 2
                omega
              have hMmul : (610 * M + 30) * reachBase M ^ (2 * k + 2) ≤
                  700 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) :=
                Nat.mul_le_mul_right _ hMsq
              have hsplit : (610 * M + 30) * reachBase M ^ (2 * k + 2) =
                  610 * M * reachBase M ^ (2 * k + 2) + 30 * reachBase M ^ (2 * k + 2) := by ring
              omega
          obtain ⟨b1, idx, ho, hs, hz⟩ := lkBuf_orList_elim [] goalSuc
            (700 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2)) _ b hBr
          refine ⟨b1, idx, ho, hs, ?_⟩
          rw [List.length_map, dyMidPairs_length] at hz
          have hplen : (u - mid + 1) * (mid - v) ≤ (M + 1) ^ 2 := by
            have := Nat.mul_le_mul (show u - mid + 1 ≤ M + 1 by omega)
              (show mid - v ≤ M + 1 by omega)
            simpa [Nat.pow_two] using this
          have hsu := hSz1 base u v huM
          have hRk2 : reachBase M ^ (k + 1) ≤ reachBase M ^ (2 * k + 2) :=
            reachBase_pow_mono M (by omega)
          have hRk1 : 1 ≤ reachBase M ^ (2 * k + 2) := reachBase_pow_pos M (2 * k + 2)
          have hMR : M * (reachBase M ^ (k + 1) + 2) ≤ reachBase M ^ (2 * k + 2) :=
            reachBase_M_mul_le M k
          rw [← heU] at hz
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hz
          have hStep1 : ((u - mid + 1) * (mid - v) + 1) *
              (700 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) + (dyReach edge (k + 1) base u v).size +
                (goalSuc.map BDKLKForm.size).sum + 2) ≤
              reachBase M ^ 2 * reachBase M ^ (2 * k + 2) := by
            have hM12 : (M + 1) ^ 2 + 1 ≤ 2 * (M + 2) ^ 2 := by
              have h1 : (M + 1) ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have h2 : 1 ≤ (M + 2) ^ 2 := Nat.one_le_pow 2 (M + 2) (by omega)
              omega
            have hM2p : 1 ≤ (M + 2) ^ 2 := Nat.one_le_pow 2 (M + 2) (by omega)
            have h10 : 10 * reachBase M ^ (2 * k + 2) ≤
                10 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) := by
              have := Nat.mul_le_mul_left 10 hM2p
              have := Nat.mul_le_mul_right (reachBase M ^ (2 * k + 2)) this; omega
            have h710 : 700 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) +
                10 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) =
                710 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) := by ring
            have ha := Nat.mul_le_mul (show (u - mid + 1) * (mid - v) + 1 ≤ 2 * (M + 2) ^ 2 by omega)
              (show 700 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) +
                (dyReach edge (k + 1) base u v).size + (goalSuc.map BDKLKForm.size).sum + 2 ≤
                710 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2) by omega)
            have hb : 2 * (M + 2) ^ 2 * (710 * (M + 2) ^ 2 * reachBase M ^ (2 * k + 2)) =
                1420 * (M + 2) ^ 4 * reachBase M ^ (2 * k + 2) := by ring
            have hc : 1420 * (M + 2) ^ 4 ≤ reachBase M ^ 2 := by
              have h1 : 1420 * (M + 2) ^ 4 ≤ 15 * reachBase M := by dsimp only [reachBase]; omega
              have h2 : 15 * reachBase M ≤ reachBase M ^ 2 := by nlinarith only [hRge]
              omega
            exact Nat.le_trans ha (by rw [hb]; exact Nat.mul_le_mul_right _ hc)
          have hRmul : reachBase M ^ 2 * reachBase M ^ (2 * k + 2) =
              reachBase M ^ (2 * (k + 1) + 2) := by rw [← Nat.pow_add]; congr 1; omega
          omega

end PNP.BDK20LKFregeEquiv
