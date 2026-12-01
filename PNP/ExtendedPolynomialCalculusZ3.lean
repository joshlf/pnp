/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ExtendedPolynomialCalculusBridge
import PNP.BoundaryExpanderKCNFCore

/-!
# Balanced `ZMod 3` Frege Engine for `expanderMod3CNF`

This helper module constructs polynomial-size `EFProof` refutations of `expanderMod3CNF n` via
balanced binary summation trees over dual-rail `ZMod 3` encodings (`z3BalSum`, `Z3Schemas`,
`z3Emit*`), keeping module sizes strictly below the `3,500`-line threshold.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedPolynomialCalculus

open PNP.SATCertificate hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore

/-- Disjunction abbreviation `¬A → B` over `FregeFormula`. -/
def fregeOr {N : Nat} (A B : FregeFormula N) : FregeFormula N := A.neg.imp B

/-- Dual-rail `𝔽₃` variable/wire encoding `(u, v) : FregeFormula N × FregeFormula N`. -/
abbrev Z3Pair (N : Nat) : Type := FregeFormula N × FregeFormula N

/-- Maximum AST formula size across both rails of a `Z3Pair`. -/
def z3PairMax {N : Nat} (P : Z3Pair N) : Nat := max P.1.formSize P.2.formSize

/-- First output rail formula for balanced `ZMod 3` pair addition. -/
def z3Add1 {N : Nat} (a1 a2 b1 b2 : FregeFormula N) : FregeFormula N :=
  fregeOr (fregeOr (fregeAnd (fregeAnd a1.neg a2.neg) b1) (fregeAnd (fregeAnd b1.neg b2.neg) a1))
    (fregeAnd a2 b2)

/-- Second output rail formula for balanced `ZMod 3` pair addition. -/
def z3Add2 {N : Nat} (a1 a2 b1 b2 : FregeFormula N) : FregeFormula N :=
  fregeOr (fregeOr (fregeAnd (fregeAnd a1.neg a2.neg) b2) (fregeAnd (fregeAnd b1.neg b2.neg) a2))
    (fregeAnd a1 b1)

/-- Dual-rail `ZMod 3` addition `A + B` on `Z3Pair`. -/
def z3Add {N : Nat} (A B : Z3Pair N) : Z3Pair N :=
  (z3Add1 A.1 A.2 B.1 B.2, z3Add2 A.1 A.2 B.1 B.2)

private theorem z3Add_max_le {N : Nat} (A B : Z3Pair N) :
    z3PairMax (z3Add A B) ≤ 4 * z3PairMax A + 4 * z3PairMax B + 39 := by
  dsimp only [z3PairMax, z3Add, z3Add1, z3Add2, fregeOr, fregeAnd, FregeFormula.neg, FregeFormula.formSize]
  omega

/-- Dual-rail exclusion guard `¬(A.1 ∧ A.2)` ensuring a well-formed `ZMod 3` pair. -/
def z3Valid {N : Nat} (A : Z3Pair N) : FregeFormula N := (fregeAnd A.1 A.2).neg

/-- Dual-rail equivalence formula `(A.1 ↔ B.1) ∧ (A.2 ↔ B.2)`. -/
def z3Eq {N : Nat} (A B : Z3Pair N) : FregeFormula N :=
  fregeAnd (fregeIff A.1 B.1) (fregeIff A.2 B.2)

/-- Dual-rail encoding of constant `t : ZMod 3`. -/
def z3Const {N : Nat} (t : ZMod 3) : Z3Pair N :=
  if t = 0 then (.falsum, .falsum) else if t = 1 then (fregeTop, .falsum) else (.falsum, fregeTop)

/-- Dual-rail `ZMod 3` negation swapping `(a₁, a₂) ↦ (a₂, a₁)`. -/
def z3Neg {N : Nat} (A : Z3Pair N) : Z3Pair N := (A.2, A.1)

/-- Dual-rail state predicate asserting `(u, v)` represents `t : ZMod 3`. -/
def z3H {N : Nat} (t : ZMod 3) (u v : FregeFormula N) : FregeFormula N :=
  if t = 0 then fregeAnd u.neg v.neg else if t = 1 then fregeAnd u v.neg else fregeAnd u.neg v

/-- AST formula-size upper bound on `z3Valid A`. -/
theorem z3Valid_formSize {N : Nat} (A : Z3Pair N) :
    (z3Valid A).formSize ≤ 2 * z3PairMax A + 7 := by
  dsimp only [z3Valid, z3PairMax, fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega

/-- AST formula-size upper bound on `z3Eq A B`. -/
theorem z3Eq_formSize {N : Nat} (A B : Z3Pair N) :
    (z3Eq A B).formSize ≤ 4 * z3PairMax A + 4 * z3PairMax B + 30 := by
  dsimp only [z3Eq, z3PairMax, fregeIff, fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega

/-- Upper bound `z3PairMax (z3Const t) ≤ 3`. -/
theorem z3Const_max_le {N : Nat} (t : ZMod 3) : z3PairMax (z3Const (N := N) t) ≤ 3 := by
  dsimp only [z3Const, z3PairMax]
  split_ifs <;> simp [fregeTop, FregeFormula.neg, FregeFormula.formSize]

private theorem z3H_formSize {N : Nat} (t : ZMod 3) (u v : FregeFormula N) :
    (z3H t u v).formSize ≤ u.formSize + v.formSize + 9 := by
  dsimp only [z3H]
  split_ifs <;> simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize] <;> omega

private theorem z3_evensOdds_length {α : Type} (xs : List α) :
    (z2_evensOdds xs).1.length + (z2_evensOdds xs).2.length = xs.length ∧
    (z2_evensOdds xs).2.length ≤ (z2_evensOdds xs).1.length ∧
    (z2_evensOdds xs).1.length ≤ (z2_evensOdds xs).2.length + 1 := by
  induction xs with
  | nil => simp [z2_evensOdds]
  | cons _ _ ih => dsimp only [z2_evensOdds] at ih ⊢; simp only [List.length_cons]; omega

private theorem z3_evensOdds_mem {α : Type} (xs : List α) :
    (∀ f ∈ (z2_evensOdds xs).1, f ∈ xs) ∧ (∀ f ∈ (z2_evensOdds xs).2, f ∈ xs) := by
  induction xs with
  | nil => simp [z2_evensOdds]
  | cons _ _ ih =>
      dsimp only [z2_evensOdds]
      refine ⟨fun f hf => ?_, fun f hf => ?_⟩
      · rcases List.mem_cons.mp hf with rfl | h2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2 f h2)
      · exact List.mem_cons_of_mem _ (ih.1 f hf)

/-- Balanced binary `ZMod 3` summation tree over a list of `Z3Pair`s. -/
def z3BalSum {N : Nat} (xs : List (Z3Pair N)) : Z3Pair N :=
  match xs with
  | [] => (.falsum, .falsum)
  | [A] => A
  | A :: B :: rest =>
      let p := z2_evensOdds (B :: rest)
      z3Add (z3BalSum (A :: p.2)) (z3BalSum p.1)
termination_by xs.length
decreasing_by
  all_goals
    have h := z3_evensOdds_length (B :: rest)
    simp only [List.length_cons] at h ⊢; omega

private theorem z3_quart_arith (m1 m2 : Nat) (hpos2 : 1 ≤ m2)
    (hdiff1 : m1 ≤ m2 + 1) (hdiff2 : m2 ≤ m1) :
    4 * (m1 ^ 4 + 1) + 4 * (m2 ^ 4 + 1) + 1 ≤ (m1 + m2) ^ 4 + 1 := by
  have hz : m2 = 1 ∨ m2 = 2 ∨ 3 ≤ m2 := by omega
  rcases hz with rfl | rfl | hm2
  · rcases (by omega : m1 = 1 ∨ m1 = 2) with rfl | rfl <;> decide
  · rcases (by omega : m1 = 2 ∨ m1 = 3) with rfl | rfl <;> decide
  · have hm1_ub : m1 ^ 4 ≤ m2 ^ 4 + 4 * m2 ^ 3 + 6 * m2 ^ 2 + 4 * m2 + 1 := by
      have hp : m1 ^ 4 ≤ (m2 + 1) ^ 4 := Nat.pow_le_pow_left hdiff1 4
      have he : (m2 + 1) ^ 4 = m2 ^ 4 + 4 * m2 ^ 3 + 6 * m2 ^ 2 + 4 * m2 + 1 := by ring
      omega
    have hc1 : m2 ^ 4 ≤ m1 * m2 ^ 3 := by
      have : m2 * m2 ^ 3 ≤ m1 * m2 ^ 3 := Nat.mul_le_mul_right (m2 ^ 3) hdiff2
      have : m2 ^ 4 = m2 * m2 ^ 3 := by ring
      omega
    have hc2 : m2 ^ 4 ≤ m1 ^ 2 * m2 ^ 2 := by
      have : m2 ^ 2 * m2 ^ 2 ≤ m1 ^ 2 * m2 ^ 2 :=
        Nat.mul_le_mul_right (m2 ^ 2) (Nat.pow_le_pow_left hdiff2 2)
      have : m2 ^ 4 = m2 ^ 2 * m2 ^ 2 := by ring
      omega
    have hc3 : m2 ^ 4 ≤ m1 ^ 3 * m2 := by
      have : m2 ^ 3 * m2 ≤ m1 ^ 3 * m2 :=
        Nat.mul_le_mul_right m2 (Nat.pow_le_pow_left hdiff2 3)
      have : m2 ^ 4 = m2 ^ 3 * m2 := by ring
      omega
    have h2sq : 9 ≤ m2 ^ 2 := by
      have : 9 ≤ m2 * m2 := Nat.mul_le_mul hm2 hm2
      have : m2 ^ 2 = m2 * m2 := by ring
      omega
    have h2cu : 27 ≤ m2 ^ 3 := by
      have : 27 ≤ m2 * m2 ^ 2 := Nat.mul_le_mul hm2 h2sq
      have : m2 ^ 3 = m2 * m2 ^ 2 := by ring
      omega
    have h2qt : 81 ≤ m2 ^ 4 := by
      have : 81 ≤ m2 * m2 ^ 3 := Nat.mul_le_mul hm2 h2cu
      have : m2 ^ 4 = m2 * m2 ^ 3 := by ring
      omega
    have h_c3 : 12 * m2 ^ 3 ≤ 4 * m2 ^ 4 := by
      have : 3 * m2 ^ 3 ≤ m2 * m2 ^ 3 := Nat.mul_le_mul_right (m2 ^ 3) hm2
      have : m2 * m2 ^ 3 = m2 ^ 4 := by ring
      omega
    have h_c2 : 18 * m2 ^ 2 ≤ 2 * m2 ^ 4 := by
      have : 9 * m2 ^ 2 ≤ m2 ^ 2 * m2 ^ 2 := Nat.mul_le_mul_right (m2 ^ 2) h2sq
      have : m2 ^ 2 * m2 ^ 2 = m2 ^ 4 := by ring
      omega
    have h_c1 : 12 * m2 ≤ m2 ^ 4 := by
      have : 12 * m2 ≤ m2 ^ 3 * m2 := Nat.mul_le_mul_right m2 (by omega)
      have : m2 ^ 3 * m2 = m2 ^ 4 := by ring
      omega
    have hexp : (m1 + m2) ^ 4 = m1 ^ 4 + 4 * (m1 ^ 3 * m2) + 6 * (m1 ^ 2 * m2 ^ 2) +
        4 * (m1 * m2 ^ 3) + m2 ^ 4 := by ring
    omega

/-- Quartic AST size bound on balanced `z3BalSum` trees. -/
theorem z3BalSum_max_le {N : Nat} :
    ∀ (k : Nat) (xs : List (Z3Pair N)) (B : Nat),
      xs.length ≤ k → (∀ P ∈ xs, z3PairMax P ≤ B) →
      z3PairMax (z3BalSum xs) ≤ (B + 40) * (xs.length ^ 4 + 1)
  | _, [], _, _, _ => by simp [z3BalSum, z3PairMax, FregeFormula.formSize]
  | _, [A], B, _, hxs => by
      have hA := hxs A List.mem_cons_self
      simp only [z3BalSum, List.length_singleton, Nat.one_pow]; nlinarith
  | 0, _ :: _ :: _, _, hk, _ => by simp at hk
  | k + 1, A :: B0 :: rest, B, hk, hxs => by
      let p := z2_evensOdds (B0 :: rest); have hp := z3_evensOdds_length (B0 :: rest)
      change p.1.length + p.2.length = (B0 :: rest).length ∧ p.2.length ≤ p.1.length ∧
        p.1.length ≤ p.2.length + 1 at hp
      have hmem := z3_evensOdds_mem (B0 :: rest)
      have hL_len : (A :: p.2).length ≤ k := by simp only [List.length_cons] at hk hp ⊢; omega
      have hR_len : p.1.length ≤ k := by simp only [List.length_cons] at hk hp; omega
      have ihL := z3BalSum_max_le k (A :: p.2) B hL_len fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hxs A List.mem_cons_self)
          fun h => hxs P (List.mem_cons_of_mem _ (hmem.2 P h))
      have ihR := z3BalSum_max_le k p.1 B hR_len fun P hp1 =>
        hxs P (List.mem_cons_of_mem _ (hmem.1 P hp1))
      rw [show z3BalSum (A :: B0 :: rest) = z3Add (z3BalSum (A :: p.2)) (z3BalSum p.1) by
        rw [z3BalSum]]
      have hadd := z3Add_max_le (z3BalSum (A :: p.2)) (z3BalSum p.1)
      let m1 := (A :: p.2).length; let m2 := p.1.length
      have hm12 : m1 + m2 = (A :: B0 :: rest).length := by
        dsimp only [m1, m2]; simp only [List.length_cons] at hp ⊢; omega
      have hpos2 : 1 ≤ m2 := by dsimp only [m2]; simp only [List.length_cons] at hp; omega
      have hdiff1 : m1 ≤ m2 + 1 := by dsimp only [m1, m2]; simp only [List.length_cons] at hp ⊢; omega
      have hdiff2 : m2 ≤ m1 := by dsimp only [m1, m2]; simp only [List.length_cons] at hp ⊢; omega
      have hquart := z3_quart_arith m1 m2 hpos2 hdiff1 hdiff2
      change z3PairMax (z3Add (z3BalSum (A :: p.2)) (z3BalSum p.1)) ≤
        (B + 40) * ((A :: B0 :: rest).length ^ 4 + 1)
      rw [← hm12]
      have hL_bd : z3PairMax (z3BalSum (A :: p.2)) ≤ (B + 40) * (m1 ^ 4 + 1) := ihL
      have hR_bd : z3PairMax (z3BalSum p.1) ≤ (B + 40) * (m2 ^ 4 + 1) := ihR
      have hstep : (B + 40) * (4 * (m1 ^ 4 + 1) + 4 * (m2 ^ 4 + 1)) + 39 ≤
          (B + 40) * (4 * (m1 ^ 4 + 1) + 4 * (m2 ^ 4 + 1) + 1) := by
        have hmul : (B + 40) * (4 * (m1 ^ 4 + 1) + 4 * (m2 ^ 4 + 1) + 1) =
            (B + 40) * (4 * (m1 ^ 4 + 1) + 4 * (m2 ^ 4 + 1)) + (B + 40) := by ring
        omega
      calc z3PairMax (z3Add (z3BalSum (A :: p.2)) (z3BalSum p.1))
          ≤ 4 * z3PairMax (z3BalSum (A :: p.2)) + 4 * z3PairMax (z3BalSum p.1) + 39 := hadd
        _ ≤ 4 * ((B + 40) * (m1 ^ 4 + 1)) + 4 * ((B + 40) * (m2 ^ 4 + 1)) + 39 := by omega
        _ = (B + 40) * (4 * (m1 ^ 4 + 1) + 4 * (m2 ^ 4 + 1)) + 39 := by ring
        _ ≤ (B + 40) * (4 * (m1 ^ 4 + 1) + 4 * (m2 ^ 4 + 1) + 1) := hstep
        _ ≤ (B + 40) * ((m1 + m2) ^ 4 + 1) := Nat.mul_le_mul_left _ hquart

/-- Four-argument Frege substitution map. -/
def z3_sigma4 {N : Nat} (a b c d : FregeFormula N) : Fin 4 → FregeFormula N
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private def z3_sigma6 {N : Nat} (a b c d e f : FregeFormula N) : Fin 6 → FregeFormula N
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f

private theorem z3_sigma4_bd {N : Nat} {a b c d : FregeFormula N} {B : Nat}
    (ha : a.formSize ≤ B) (hb : b.formSize ≤ B) (hc : c.formSize ≤ B) (hd : d.formSize ≤ B) :
    ∀ i : Fin 4, (z3_sigma4 a b c d i).formSize ≤ B := fun i => by
  rcases i with ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption

private theorem z3_sigma6_bd {N : Nat} {a b c d e f : FregeFormula N} {B : Nat}
    (ha : a.formSize ≤ B) (hb : b.formSize ≤ B) (hc : c.formSize ≤ B)
    (hd : d.formSize ≤ B) (he : e.formSize ≤ B) (hf : f.formSize ≤ B) :
    ∀ i : Fin 6, (z3_sigma6 a b c d e f i).formSize ≤ B := fun i => by
  rcases i with ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Collection of closed tautological Frege schemas with uniform length/size bounds `L, M`
for dual-rail `ZMod 3` arithmetic and row-split elimination. -/
structure Z3Schemas where
  L : Nat
  M : Nat
  L_pos : 1 ≤ L
  M_pos : 1 ≤ M
  exclToValid : ClosedFregeSchema 2 (((fv 0).neg.neg.imp (fv 1).neg).imp (z3Valid (fv 0, fv 1)))
  eqRefl : ClosedFregeSchema 2 (z3Eq (fv 0, fv 1) (fv 0, fv 1))
  eqSymm : ClosedFregeSchema 4 ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp (z3Eq (fv 2, fv 3) (fv 0, fv 1)))
  eqTrans : ClosedFregeSchema 6
    ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp ((z3Eq (fv 2, fv 3) (fv 4, fv 5)).imp (z3Eq (fv 0, fv 1) (fv 4, fv 5))))
  addValid : ClosedFregeSchema 4
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp (z3Valid (z3Add (fv 0, fv 1) (fv 2, fv 3)))))
  addCongrL : ClosedFregeSchema 6
    ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp
      (z3Eq (z3Add (fv 0, fv 1) (fv 4, fv 5)) (z3Add (fv 2, fv 3) (fv 4, fv 5))))
  addCongrR : ClosedFregeSchema 6
    ((z3Eq (fv 2, fv 3) (fv 4, fv 5)).imp
      (z3Eq (z3Add (fv 0, fv 1) (fv 2, fv 3)) (z3Add (fv 0, fv 1) (fv 4, fv 5))))
  addZeroR : ClosedFregeSchema 2
    ((z3Valid (fv 0, fv 1)).imp (z3Eq (fv 0, fv 1) (z3Add (fv 0, fv 1) (.falsum, .falsum))))
  addZeroL : ClosedFregeSchema 2
    ((z3Valid (fv 0, fv 1)).imp (z3Eq (z3Add (.falsum, .falsum) (fv 0, fv 1)) (fv 0, fv 1)))
  addAssoc : ClosedFregeSchema 6
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp ((z3Valid (fv 4, fv 5)).imp
      (z3Eq (z3Add (z3Add (fv 0, fv 1) (fv 2, fv 3)) (fv 4, fv 5))
        (z3Add (fv 0, fv 1) (z3Add (fv 2, fv 3) (fv 4, fv 5)))))))
  consStep : ClosedFregeSchema 6
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp ((z3Valid (fv 4, fv 5)).imp
      (z3Eq (z3Add (z3Add (fv 0, fv 1) (fv 4, fv 5)) (fv 2, fv 3))
        (z3Add (fv 0, fv 1) (z3Add (fv 2, fv 3) (fv 4, fv 5)))))))
  swap3 : ClosedFregeSchema 6
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp ((z3Valid (fv 4, fv 5)).imp
      (z3Eq (z3Add (fv 0, fv 1) (z3Add (fv 2, fv 3) (fv 4, fv 5)))
        (z3Add (fv 2, fv 3) (z3Add (fv 0, fv 1) (fv 4, fv 5)))))))
  negValid : ClosedFregeSchema 2 ((z3Valid (fv 0, fv 1)).imp (z3Valid (fv 1, fv 0)))
  negCongr : ClosedFregeSchema 4
    ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp (z3Eq (fv 1, fv 0) (fv 3, fv 2)))
  negAdd : ClosedFregeSchema 4
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp
      (z3Eq (z3Neg (z3Add (fv 0, fv 1) (fv 2, fv 3)))
        (z3Add (z3Neg (fv 0, fv 1)) (z3Neg (fv 2, fv 3))))))
  negCancel : ClosedFregeSchema 2
    ((z3Valid (fv 0, fv 1)).imp (z3Eq (z3Add (fv 0, fv 1) (fv 1, fv 0)) (.falsum, .falsum)))
  tripleCancel : ClosedFregeSchema 2
    ((z3Valid (fv 0, fv 1)).imp
      (z3Eq (z3Add (fv 0, fv 1) (z3Add (fv 0, fv 1) (fv 0, fv 1))) (.falsum, .falsum)))
  constValid : (t : ZMod 3) → ClosedFregeSchema 0 (z3Valid (z3Const t))
  constAdd : (t₁ t₂ : ZMod 3) →
    ClosedFregeSchema 0 (z3Eq (z3Add (z3Const t₁) (z3Const t₂)) (z3Const (t₁ + t₂)))
  constNeg : (t : ZMod 3) → ClosedFregeSchema 0 (z3Eq (z3Neg (z3Const t)) (z3Const (-t)))
  caseSplitP : ClosedFregeSchema 4
    ((z3Valid (fv 1, fv 2)).imp
      (((fregeAnd (fv 0) (z3H 0 (fv 1) (fv 2))).imp (fv 3)).imp
        (((fregeAnd (fv 0) (z3H 1 (fv 1) (fv 2))).imp (fv 3)).imp
          (((fregeAnd (fv 0) (z3H 2 (fv 1) (fv 2))).imp (fv 3)).imp ((fv 0).imp (fv 3))))))
  stripL0 : ClosedFregeSchema 4
    (((fv 0).imp ((fv 1).neg.imp ((fv 2).neg.imp (fv 3)))).imp
      ((fregeAnd (fv 0) (z3H 0 (fv 1) (fv 2))).imp (fv 3)))
  stripL1 : ClosedFregeSchema 4
    (((fv 0).imp ((fv 1).neg.neg.imp (fv 3))).imp
      ((fregeAnd (fv 0) (z3H 1 (fv 1) (fv 2))).imp (fv 3)))
  stripL2 : ClosedFregeSchema 4
    (((fv 0).imp ((fv 2).neg.neg.imp (fv 3))).imp
      ((fregeAnd (fv 0) (z3H 2 (fv 1) (fv 2))).imp (fv 3)))
  constOfH : (t : ZMod 3) → ClosedFregeSchema 3
    ((fregeAnd (fv 0) (z3H t (fv 1) (fv 2))).imp (z3Eq (fv 1, fv 2) (z3Const t)))
  oneNeZero : ClosedFregeSchema 0 ((z3Eq (z3Const 1) (z3Const 0)).imp .falsum)
  guardElim : ClosedFregeSchema 1 (((fv 0).imp .falsum).imp (((fv 0).neg.imp .falsum).imp .falsum))
  guard2Adj : ClosedFregeSchema 2 (((fv 0).neg.neg.imp (fv 1)).imp ((fv 0).imp (fv 1)))
  impExFalso : ClosedFregeSchema 2 (((fv 0).imp .falsum).imp ((fv 0).imp (fv 1)))
  impTrans : ClosedFregeSchema 3
    (((fv 0).imp (fv 1)).imp (((fv 1).imp (fv 2)).imp ((fv 0).imp (fv 2))))
  andProjL : ClosedFregeSchema 2 ((fregeAnd (fv 0) (fv 1)).imp (fv 0))
  peel0 : ClosedFregeSchema 3
    ((z3Eq (fv 0, fv 1) (z3Const 0)).imp (((fv 0).neg.imp ((fv 1).neg.imp (fv 2))).imp (fv 2)))
  peel1 : ClosedFregeSchema 3
    ((z3Eq (fv 0, fv 1) (z3Const 1)).imp (((fv 0).neg.neg.imp (fv 2)).imp (fv 2)))
  peel2 : ClosedFregeSchema 3
    ((z3Eq (fv 0, fv 1) (z3Const 2)).imp (((fv 1).neg.neg.imp (fv 2)).imp (fv 2)))
  exclToValid_bd : Z2Bd exclToValid L M
  eqRefl_bd : Z2Bd eqRefl L M
  eqSymm_bd : Z2Bd eqSymm L M
  eqTrans_bd : Z2Bd eqTrans L M
  addValid_bd : Z2Bd addValid L M
  addCongrL_bd : Z2Bd addCongrL L M
  addCongrR_bd : Z2Bd addCongrR L M
  addZeroR_bd : Z2Bd addZeroR L M
  addZeroL_bd : Z2Bd addZeroL L M
  addAssoc_bd : Z2Bd addAssoc L M
  consStep_bd : Z2Bd consStep L M
  swap3_bd : Z2Bd swap3 L M
  negValid_bd : Z2Bd negValid L M
  negCongr_bd : Z2Bd negCongr L M
  negAdd_bd : Z2Bd negAdd L M
  negCancel_bd : Z2Bd negCancel L M
  tripleCancel_bd : Z2Bd tripleCancel L M
  constValid_bd : ∀ t, Z2Bd (constValid t) L M
  constAdd_bd : ∀ t₁ t₂, Z2Bd (constAdd t₁ t₂) L M
  constNeg_bd : ∀ t, Z2Bd (constNeg t) L M
  caseSplitP_bd : Z2Bd caseSplitP L M
  stripL0_bd : Z2Bd stripL0 L M
  stripL1_bd : Z2Bd stripL1 L M
  stripL2_bd : Z2Bd stripL2 L M
  constOfH_bd : ∀ t, Z2Bd (constOfH t) L M
  oneNeZero_bd : Z2Bd oneNeZero L M
  guardElim_bd : Z2Bd guardElim L M
  guard2Adj_bd : Z2Bd guard2Adj L M
  impExFalso_bd : Z2Bd impExFalso L M
  impTrans_bd : Z2Bd impTrans L M
  andProjL_bd : Z2Bd andProjL L M
  peel0_bd : Z2Bd peel0 L M
  peel1_bd : Z2Bd peel1 L M
  peel2_bd : Z2Bd peel2 L M

private theorem z3_mem_sum_le {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ xs.sum
  | [], h => nomatch h
  | _ :: _, h => (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_add_right _ _)
      (fun h' => le_trans (z3_mem_sum_le h') (Nat.le_add_left _ _))

/-- Constructive existence proof of `Z3Schemas` via closed tautological `FregeSchema` compilation. -/
theorem z3Schemas_exists : ∃ _S : Z3Schemas, True := by
  obtain ⟨s1, l1, m1, h1⟩ := z2_ts 2 (((fv 0).neg.neg.imp (fv 1).neg).imp (z3Valid (fv 0, fv 1))) rfl
  obtain ⟨s2, l2, m2, h2⟩ := z2_ts 2 (z3Eq (fv 0, fv 1) (fv 0, fv 1)) rfl
  obtain ⟨s3, l3, m3, h3⟩ :=
    z2_ts 4 ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp (z3Eq (fv 2, fv 3) (fv 0, fv 1))) rfl
  obtain ⟨s4, l4, m4, h4⟩ := z2_ts 6
    ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp
      ((z3Eq (fv 2, fv 3) (fv 4, fv 5)).imp (z3Eq (fv 0, fv 1) (fv 4, fv 5)))) rfl
  obtain ⟨s5, l5, m5, h5⟩ := z2_ts 4
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp (z3Valid (z3Add (fv 0, fv 1) (fv 2, fv 3))))) rfl
  obtain ⟨s6, l6, m6, h6⟩ := z2_ts 6
    ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp
      (z3Eq (z3Add (fv 0, fv 1) (fv 4, fv 5)) (z3Add (fv 2, fv 3) (fv 4, fv 5)))) rfl
  obtain ⟨s7, l7, m7, h7⟩ := z2_ts 6
    ((z3Eq (fv 2, fv 3) (fv 4, fv 5)).imp
      (z3Eq (z3Add (fv 0, fv 1) (fv 2, fv 3)) (z3Add (fv 0, fv 1) (fv 4, fv 5)))) rfl
  obtain ⟨s8, l8, m8, h8⟩ :=
    z2_ts 2 ((z3Valid (fv 0, fv 1)).imp (z3Eq (fv 0, fv 1) (z3Add (fv 0, fv 1) (.falsum, .falsum)))) rfl
  obtain ⟨s9, l9, m9, h9⟩ :=
    z2_ts 2 ((z3Valid (fv 0, fv 1)).imp (z3Eq (z3Add (.falsum, .falsum) (fv 0, fv 1)) (fv 0, fv 1))) rfl
  obtain ⟨s10, l10, m10, h10⟩ := z2_ts 6
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp ((z3Valid (fv 4, fv 5)).imp
      (z3Eq (z3Add (z3Add (fv 0, fv 1) (fv 2, fv 3)) (fv 4, fv 5))
        (z3Add (fv 0, fv 1) (z3Add (fv 2, fv 3) (fv 4, fv 5))))))) rfl
  obtain ⟨s11, l11, m11, h11⟩ := z2_ts 6
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp ((z3Valid (fv 4, fv 5)).imp
      (z3Eq (z3Add (z3Add (fv 0, fv 1) (fv 4, fv 5)) (fv 2, fv 3))
        (z3Add (fv 0, fv 1) (z3Add (fv 2, fv 3) (fv 4, fv 5))))))) rfl
  obtain ⟨s12, l12, m12, h12⟩ := z2_ts 6
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp ((z3Valid (fv 4, fv 5)).imp
      (z3Eq (z3Add (fv 0, fv 1) (z3Add (fv 2, fv 3) (fv 4, fv 5)))
        (z3Add (fv 2, fv 3) (z3Add (fv 0, fv 1) (fv 4, fv 5))))))) rfl
  obtain ⟨s13, l13, m13, h13⟩ := z2_ts 2 ((z3Valid (fv 0, fv 1)).imp (z3Valid (fv 1, fv 0))) rfl
  obtain ⟨s14, l14, m14, h14⟩ :=
    z2_ts 4 ((z3Eq (fv 0, fv 1) (fv 2, fv 3)).imp (z3Eq (fv 1, fv 0) (fv 3, fv 2))) rfl
  obtain ⟨s15, l15, m15, h15⟩ := z2_ts 4
    ((z3Valid (fv 0, fv 1)).imp ((z3Valid (fv 2, fv 3)).imp
      (z3Eq (z3Neg (z3Add (fv 0, fv 1) (fv 2, fv 3)))
        (z3Add (z3Neg (fv 0, fv 1)) (z3Neg (fv 2, fv 3)))))) rfl
  obtain ⟨s16, l16, m16, h16⟩ :=
    z2_ts 2 ((z3Valid (fv 0, fv 1)).imp (z3Eq (z3Add (fv 0, fv 1) (fv 1, fv 0)) (.falsum, .falsum))) rfl
  obtain ⟨s17, l17, m17, h17⟩ := z2_ts 2
    ((z3Valid (fv 0, fv 1)).imp
      (z3Eq (z3Add (fv 0, fv 1) (z3Add (fv 0, fv 1) (fv 0, fv 1))) (.falsum, .falsum))) rfl
  obtain ⟨sv0, lv0, mv0, hv0⟩ := z2_ts 0 (z3Valid (z3Const 0)) rfl
  obtain ⟨sv1, lv1, mv1, hv1⟩ := z2_ts 0 (z3Valid (z3Const 1)) rfl
  obtain ⟨sv2, lv2, mv2, hv2⟩ := z2_ts 0 (z3Valid (z3Const 2)) rfl
  obtain ⟨sa00, la00, ma00, ha00⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 0) (z3Const 0)) (z3Const (0 + 0))) rfl
  obtain ⟨sa01, la01, ma01, ha01⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 0) (z3Const 1)) (z3Const (0 + 1))) rfl
  obtain ⟨sa02, la02, ma02, ha02⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 0) (z3Const 2)) (z3Const (0 + 2))) rfl
  obtain ⟨sa10, la10, ma10, ha10⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 1) (z3Const 0)) (z3Const (1 + 0))) rfl
  obtain ⟨sa11, la11, ma11, ha11⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 1) (z3Const 1)) (z3Const (1 + 1))) rfl
  obtain ⟨sa12, la12, ma12, ha12⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 1) (z3Const 2)) (z3Const (1 + 2))) rfl
  obtain ⟨sa20, la20, ma20, ha20⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 2) (z3Const 0)) (z3Const (2 + 0))) rfl
  obtain ⟨sa21, la21, ma21, ha21⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 2) (z3Const 1)) (z3Const (2 + 1))) rfl
  obtain ⟨sa22, la22, ma22, ha22⟩ := z2_ts 0 (z3Eq (z3Add (z3Const 2) (z3Const 2)) (z3Const (2 + 2))) rfl
  obtain ⟨sn0, ln0, mn0, hn0⟩ := z2_ts 0 (z3Eq (z3Neg (z3Const 0)) (z3Const (-0))) rfl
  obtain ⟨sn1, ln1, mn1, hn1⟩ := z2_ts 0 (z3Eq (z3Neg (z3Const 1)) (z3Const (-1))) rfl
  obtain ⟨sn2, ln2, mn2, hn2⟩ := z2_ts 0 (z3Eq (z3Neg (z3Const 2)) (z3Const (-2))) rfl
  obtain ⟨s18, l18, m18, h18⟩ := z2_ts 4
    ((z3Valid (fv 1, fv 2)).imp
      (((fregeAnd (fv 0) (z3H 0 (fv 1) (fv 2))).imp (fv 3)).imp
        (((fregeAnd (fv 0) (z3H 1 (fv 1) (fv 2))).imp (fv 3)).imp
          (((fregeAnd (fv 0) (z3H 2 (fv 1) (fv 2))).imp (fv 3)).imp ((fv 0).imp (fv 3)))))) rfl
  obtain ⟨s19, l19, m19, h19⟩ := z2_ts 4
    (((fv 0).imp ((fv 1).neg.imp ((fv 2).neg.imp (fv 3)))).imp
      ((fregeAnd (fv 0) (z3H 0 (fv 1) (fv 2))).imp (fv 3))) rfl
  obtain ⟨s20, l20, m20, h20⟩ := z2_ts 4
    (((fv 0).imp ((fv 1).neg.neg.imp (fv 3))).imp
      ((fregeAnd (fv 0) (z3H 1 (fv 1) (fv 2))).imp (fv 3))) rfl
  obtain ⟨s21, l21, m21, h21⟩ := z2_ts 4
    (((fv 0).imp ((fv 2).neg.neg.imp (fv 3))).imp
      ((fregeAnd (fv 0) (z3H 2 (fv 1) (fv 2))).imp (fv 3))) rfl
  obtain ⟨sh0, lh0, mh0, hh0⟩ :=
    z2_ts 3 ((fregeAnd (fv 0) (z3H 0 (fv 1) (fv 2))).imp (z3Eq (fv 1, fv 2) (z3Const 0))) rfl
  obtain ⟨sh1, lh1, mh1, hh1⟩ :=
    z2_ts 3 ((fregeAnd (fv 0) (z3H 1 (fv 1) (fv 2))).imp (z3Eq (fv 1, fv 2) (z3Const 1))) rfl
  obtain ⟨sh2, lh2, mh2, hh2⟩ :=
    z2_ts 3 ((fregeAnd (fv 0) (z3H 2 (fv 1) (fv 2))).imp (z3Eq (fv 1, fv 2) (z3Const 2))) rfl
  obtain ⟨s22, l22, m22, h22⟩ := z2_ts 0 ((z3Eq (z3Const 1) (z3Const 0)).imp .falsum) rfl
  obtain ⟨s23, l23, m23, h23⟩ :=
    z2_ts 1 (((fv 0).imp .falsum).imp (((fv 0).neg.imp .falsum).imp .falsum)) rfl
  obtain ⟨s24, l24, m24, h24⟩ := z2_ts 2 (((fv 0).neg.neg.imp (fv 1)).imp ((fv 0).imp (fv 1))) rfl
  obtain ⟨s25, l25, m25, h25⟩ := z2_ts 2 (((fv 0).imp .falsum).imp ((fv 0).imp (fv 1))) rfl
  obtain ⟨s26, l26, m26, h26⟩ :=
    z2_ts 3 (((fv 0).imp (fv 1)).imp (((fv 1).imp (fv 2)).imp ((fv 0).imp (fv 2)))) rfl
  obtain ⟨s27, l27, m27, h27⟩ := z2_ts 2 ((fregeAnd (fv 0) (fv 1)).imp (fv 0)) rfl
  obtain ⟨s28, l28, m28, h28⟩ :=
    z2_ts 3 ((z3Eq (fv 0, fv 1) (z3Const 0)).imp (((fv 0).neg.imp ((fv 1).neg.imp (fv 2))).imp (fv 2))) rfl
  obtain ⟨s29, l29, m29, h29⟩ :=
    z2_ts 3 ((z3Eq (fv 0, fv 1) (z3Const 1)).imp (((fv 0).neg.neg.imp (fv 2)).imp (fv 2))) rfl
  obtain ⟨s30, l30, m30, h30⟩ :=
    z2_ts 3 ((z3Eq (fv 0, fv 1) (z3Const 2)).imp (((fv 1).neg.neg.imp (fv 2)).imp (fv 2))) rfl
  let lsA : List Nat := [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17]
  let lsB : List Nat := [lv0, lv1, lv2, la00, la01, la02, la10, la11, la12, la20, la21, la22, ln0, ln1, ln2]
  let lsC : List Nat := [l18, l19, l20, l21, lh0, lh1, lh2, l22, l23, l24, l25, l26, l27, l28, l29, l30]
  let msA : List Nat := [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17]
  let msB : List Nat := [mv0, mv1, mv2, ma00, ma01, ma02, ma10, ma11, ma12, ma20, ma21, ma22, mn0, mn1, mn2]
  let msC : List Nat := [m18, m19, m20, m21, mh0, mh1, mh2, m22, m23, m24, m25, m26, m27, m28, m29, m30]
  let L := lsA.sum + lsB.sum + lsC.sum + 1
  let M := msA.sum + msB.sum + msC.sum + 1
  have mkA : ∀ {k} {φ : FregeFormula k} {s : ClosedFregeSchema k φ} {l m : Nat},
      Z2Bd s l m → l ∈ lsA → m ∈ msA → Z2Bd s L M := fun h hl hm =>
    ⟨le_trans h.1 (le_trans (z3_mem_sum_le hl) (by omega)),
      fun χ hχ => le_trans (h.2 χ hχ) (le_trans (z3_mem_sum_le hm) (by omega))⟩
  have mkB : ∀ {k} {φ : FregeFormula k} {s : ClosedFregeSchema k φ} {l m : Nat},
      Z2Bd s l m → l ∈ lsB → m ∈ msB → Z2Bd s L M := fun h hl hm =>
    ⟨le_trans h.1 (le_trans (z3_mem_sum_le hl) (by omega)),
      fun χ hχ => le_trans (h.2 χ hχ) (le_trans (z3_mem_sum_le hm) (by omega))⟩
  have mkC : ∀ {k} {φ : FregeFormula k} {s : ClosedFregeSchema k φ} {l m : Nat},
      Z2Bd s l m → l ∈ lsC → m ∈ msC → Z2Bd s L M := fun h hl hm =>
    ⟨le_trans h.1 (le_trans (z3_mem_sum_le hl) (by omega)),
      fun χ hχ => le_trans (h.2 χ hχ) (le_trans (z3_mem_sum_le hm) (by omega))⟩
  have hz3 : ∀ t : ZMod 3, t ≠ 0 → t ≠ 1 → t = 2 := by decide
  let mkCV : (t : ZMod 3) → ClosedFregeSchema 0 (z3Valid (z3Const t)) := fun t =>
    if h0 : t = 0 then h0 ▸ sv0 else if h1' : t = 1 then h1' ▸ sv1 else (hz3 t h0 h1') ▸ sv2
  let mkCN : (t : ZMod 3) → ClosedFregeSchema 0 (z3Eq (z3Neg (z3Const t)) (z3Const (-t))) := fun t =>
    if h0 : t = 0 then h0 ▸ sn0 else if h1' : t = 1 then h1' ▸ sn1 else (hz3 t h0 h1') ▸ sn2
  let mkCH : (t : ZMod 3) → ClosedFregeSchema 3
      ((fregeAnd (fv 0) (z3H t (fv 1) (fv 2))).imp (z3Eq (fv 1, fv 2) (z3Const t))) := fun t =>
    if h0 : t = 0 then h0 ▸ sh0 else if h1' : t = 1 then h1' ▸ sh1 else (hz3 t h0 h1') ▸ sh2
  let mkCA : (t₁ t₂ : ZMod 3) →
      ClosedFregeSchema 0 (z3Eq (z3Add (z3Const t₁) (z3Const t₂)) (z3Const (t₁ + t₂))) := fun t₁ t₂ =>
    if h10 : t₁ = 0 then h10 ▸ (if h20 : t₂ = 0 then h20 ▸ sa00
      else if h21 : t₂ = 1 then h21 ▸ sa01 else (hz3 t₂ h20 h21) ▸ sa02)
    else if h11 : t₁ = 1 then h11 ▸ (if h20 : t₂ = 0 then h20 ▸ sa10
      else if h21 : t₂ = 1 then h21 ▸ sa11 else (hz3 t₂ h20 h21) ▸ sa12)
    else (hz3 t₁ h10 h11) ▸ (if h20 : t₂ = 0 then h20 ▸ sa20
      else if h21 : t₂ = 1 then h21 ▸ sa21 else (hz3 t₂ h20 h21) ▸ sa22)
  exact ⟨{
    L := L, M := M, L_pos := Nat.succ_pos _, M_pos := Nat.succ_pos _,
    exclToValid := s1, eqRefl := s2, eqSymm := s3, eqTrans := s4, addValid := s5,
    addCongrL := s6, addCongrR := s7, addZeroR := s8, addZeroL := s9, addAssoc := s10,
    consStep := s11, swap3 := s12, negValid := s13, negCongr := s14, negAdd := s15,
    negCancel := s16, tripleCancel := s17, constValid := mkCV, constAdd := mkCA, constNeg := mkCN,
    caseSplitP := s18, stripL0 := s19, stripL1 := s20, stripL2 := s21, constOfH := mkCH,
    oneNeZero := s22, guardElim := s23, guard2Adj := s24, impExFalso := s25,
    impTrans := s26, andProjL := s27, peel0 := s28, peel1 := s29, peel2 := s30,
    exclToValid_bd := mkA h1 (by simp [lsA]) (by simp [msA]),
    eqRefl_bd := mkA h2 (by simp [lsA]) (by simp [msA]),
    eqSymm_bd := mkA h3 (by simp [lsA]) (by simp [msA]),
    eqTrans_bd := mkA h4 (by simp [lsA]) (by simp [msA]),
    addValid_bd := mkA h5 (by simp [lsA]) (by simp [msA]),
    addCongrL_bd := mkA h6 (by simp [lsA]) (by simp [msA]),
    addCongrR_bd := mkA h7 (by simp [lsA]) (by simp [msA]),
    addZeroR_bd := mkA h8 (by simp [lsA]) (by simp [msA]),
    addZeroL_bd := mkA h9 (by simp [lsA]) (by simp [msA]),
    addAssoc_bd := mkA h10 (by simp [lsA]) (by simp [msA]),
    consStep_bd := mkA h11 (by simp [lsA]) (by simp [msA]),
    swap3_bd := mkA h12 (by simp [lsA]) (by simp [msA]),
    negValid_bd := mkA h13 (by simp [lsA]) (by simp [msA]),
    negCongr_bd := mkA h14 (by simp [lsA]) (by simp [msA]),
    negAdd_bd := mkA h15 (by simp [lsA]) (by simp [msA]),
    negCancel_bd := mkA h16 (by simp [lsA]) (by simp [msA]),
    tripleCancel_bd := mkA h17 (by simp [lsA]) (by simp [msA]),
    constValid_bd := fun t => by
      dsimp only [mkCV]
      split_ifs with h0 h1'
      · subst h0; exact mkB hv0 (by simp [lsB]) (by simp [msB])
      · subst h1'; exact mkB hv1 (by simp [lsB]) (by simp [msB])
      · have h2' := hz3 t h0 h1'; subst h2'; exact mkB hv2 (by simp [lsB]) (by simp [msB]),
    constAdd_bd := fun t₁ t₂ => by
      dsimp only [mkCA]; split_ifs with h10 h20 h21 h11 h20' h21' h20'' h21''
      · subst h10; subst h20; exact mkB ha00 (by simp [lsB]) (by simp [msB])
      · subst h10; subst h21; exact mkB ha01 (by simp [lsB]) (by simp [msB])
      · subst h10; have h22 := hz3 t₂ h20 h21; subst h22; exact mkB ha02 (by simp [lsB]) (by simp [msB])
      · subst h11; subst h20'; exact mkB ha10 (by simp [lsB]) (by simp [msB])
      · subst h11; subst h21'; exact mkB ha11 (by simp [lsB]) (by simp [msB])
      · subst h11; have h22 := hz3 t₂ h20' h21'; subst h22; exact mkB ha12 (by simp [lsB]) (by simp [msB])
      · have h12 := hz3 t₁ h10 h11; subst h12; subst h20''; exact mkB ha20 (by simp [lsB]) (by simp [msB])
      · have h12 := hz3 t₁ h10 h11; subst h12; subst h21''; exact mkB ha21 (by simp [lsB]) (by simp [msB])
      · have h12 := hz3 t₁ h10 h11; subst h12; have h22 := hz3 t₂ h20'' h21''; subst h22
        exact mkB ha22 (by simp [lsB]) (by simp [msB]),
    constNeg_bd := fun t => by
      dsimp only [mkCN]
      split_ifs with h0 h1'
      · subst h0; exact mkB hn0 (by simp [lsB]) (by simp [msB])
      · subst h1'; exact mkB hn1 (by simp [lsB]) (by simp [msB])
      · have h2' := hz3 t h0 h1'; subst h2'; exact mkB hn2 (by simp [lsB]) (by simp [msB]),
    caseSplitP_bd := mkC h18 (by simp [lsC]) (by simp [msC]),
    stripL0_bd := mkC h19 (by simp [lsC]) (by simp [msC]),
    stripL1_bd := mkC h20 (by simp [lsC]) (by simp [msC]),
    stripL2_bd := mkC h21 (by simp [lsC]) (by simp [msC]),
    constOfH_bd := fun t => by
      dsimp only [mkCH]
      split_ifs with h0 h1'
      · subst h0; exact mkC hh0 (by simp [lsC]) (by simp [msC])
      · subst h1'; exact mkC hh1 (by simp [lsC]) (by simp [msC])
      · have h2' := hz3 t h0 h1'; subst h2'; exact mkC hh2 (by simp [lsC]) (by simp [msC]),
    oneNeZero_bd := mkC h22 (by simp [lsC]) (by simp [msC]),
    guardElim_bd := mkC h23 (by simp [lsC]) (by simp [msC]),
    guard2Adj_bd := mkC h24 (by simp [lsC]) (by simp [msC]),
    impExFalso_bd := mkC h25 (by simp [lsC]) (by simp [msC]),
    impTrans_bd := mkC h26 (by simp [lsC]) (by simp [msC]),
    andProjL_bd := mkC h27 (by simp [lsC]) (by simp [msC]),
    peel0_bd := mkC h28 (by simp [lsC]) (by simp [msC]),
    peel1_bd := mkC h29 (by simp [lsC]) (by simp [msC]),
    peel2_bd := mkC h30 (by simp [lsC]) (by simp [msC]) }, trivial⟩

/-- Negation preserves `z3PairMax`. -/
theorem z3_pairMax_comm {N : Nat} (A : Z3Pair N) : z3PairMax (z3Neg A) = z3PairMax A := by
  dsimp only [z3PairMax, z3Neg]; exact Nat.max_comm A.2.formSize A.1.formSize

/-- `z3Const 0` reduces definitionally to `(.falsum, .falsum)`. -/
theorem z3_const_zero {N : Nat} :
    z3Const (N := N) 0 = (.falsum, .falsum) := by simp [z3Const]

private theorem z3_subst_falsum {N M : Nat} (σ : Fin N → FregeFormula M) :
    substFormula σ .falsum = .falsum := rfl

private theorem z3_subst_imp {N M : Nat} (σ : Fin N → FregeFormula M) (a b : FregeFormula N) :
    substFormula σ (a.imp b) = (substFormula σ a).imp (substFormula σ b) := rfl

private theorem z3_subst_const1 {K : Nat} (t : ZMod 3) :
    substFormula (Fin.elim0 : Fin 0 → FregeFormula K) (z3Const (N := 0) t).1 =
      (z3Const (N := K) t).1 := by
  dsimp only [z3Const, fregeTop]; split_ifs <;> rfl

private theorem z3_subst_const2 {K : Nat} (t : ZMod 3) :
    substFormula (Fin.elim0 : Fin 0 → FregeFormula K) (z3Const (N := 0) t).2 =
      (z3Const (N := K) t).2 := by
  dsimp only [z3Const, fregeTop]; split_ifs <;> rfl

private theorem z3_subst_constValid {K : Nat} (t : ZMod 3) :
    substFormula (Fin.elim0 : Fin 0 → FregeFormula K) (z3Valid (z3Const (N := 0) t)) =
      z3Valid (z3Const (N := K) t) := by
  simp only [z3Valid, fregeAnd, FregeFormula.neg, z3_subst_imp, z3_subst_falsum,
    z3_subst_const1, z3_subst_const2]

private theorem z3_subst_constAdd {K : Nat} (t1 t2 : ZMod 3) :
    substFormula (Fin.elim0 : Fin 0 → FregeFormula K)
        (z3Eq (z3Add (z3Const (N := 0) t1) (z3Const (N := 0) t2)) (z3Const (N := 0) (t1 + t2))) =
      z3Eq (z3Add (z3Const (N := K) t1) (z3Const (N := K) t2)) (z3Const (N := K) (t1 + t2)) := by
  simp only [z3Eq, z3Add, z3Add1, z3Add2, fregeIff, fregeOr, fregeAnd, FregeFormula.neg,
    z3_subst_imp, z3_subst_falsum, z3_subst_const1, z3_subst_const2]

/-- Substitution equality for `constNeg t`. -/
theorem z3_subst_constNeg {K : Nat} (t : ZMod 3) :
    substFormula (Fin.elim0 : Fin 0 → FregeFormula K)
        (z3Eq (z3Neg (z3Const (N := 0) t)) (z3Const (N := 0) (-t))) =
      z3Eq (z3Neg (z3Const (N := K) t)) (z3Const (N := K) (-t)) := by
  simp only [z3Eq, z3Neg, fregeIff, fregeAnd, FregeFormula.neg, z3_subst_imp, z3_subst_falsum,
    z3_subst_const1, z3_subst_const2]

/-- Substitution equality for `oneNeZero`. -/
theorem z3_subst_oneNeZero {K : Nat} :
    substFormula (Fin.elim0 : Fin 0 → FregeFormula K)
        ((z3Eq (z3Const (N := 0) 1) (z3Const (N := 0) 0)).imp .falsum) =
      ((z3Eq (z3Const (N := K) 1) (z3Const (N := K) 0)).imp .falsum) := by
  simp only [z3Eq, fregeIff, fregeAnd, FregeFormula.neg, z3_subst_imp, z3_subst_falsum,
    z3_subst_const1, z3_subst_const2]

/-- Two-argument Frege substitution map. -/
def z3_sigma2 {N : Nat} (a b : FregeFormula N) : Fin 2 → FregeFormula N
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b

/-- AST size bound for `z3_sigma2` from `z3PairMax A ≤ B`. -/
theorem z3_sigma2_bd {N : Nat} {A : Z3Pair N} {B : Nat} (hA : z3PairMax A ≤ B) :
    ∀ i, (z3_sigma2 A.1 A.2 i).formSize ≤ B
  | ⟨0, _⟩ => le_trans (le_max_left _ _) hA
  | ⟨1, _⟩ => le_trans (le_max_right _ _) hA

/-- Cast an `EFBuilder.HasLine` witness across a formula equality. -/
theorem z3_hasLine_cast {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} {b : EFBuilder hyps extDefs} {i : Nat}
    {φ ψ : FregeFormula (N + m)} (h : φ = ψ) (hi : b.HasLine i φ) : b.HasLine i ψ :=
  h ▸ hi

/-- AST size bound for `z3_sigma4` on two `Z3Pair`s. -/
theorem z3_sigma4_pair {N : Nat} {A B : Z3Pair N} {Bσ : Nat}
    (hA : z3PairMax A ≤ Bσ) (hB : z3PairMax B ≤ Bσ) :
    ∀ i, (z3_sigma4 A.1 A.2 B.1 B.2 i).formSize ≤ Bσ :=
  z3_sigma4_bd (le_trans (le_max_left _ _) hA) (le_trans (le_max_right _ _) hA)
    (le_trans (le_max_left _ _) hB) (le_trans (le_max_right _ _) hB)

private theorem z3_sigma6_pair {N : Nat} {A B C : Z3Pair N} {Bσ : Nat}
    (hA : z3PairMax A ≤ Bσ) (hB : z3PairMax B ≤ Bσ) (hC : z3PairMax C ≤ Bσ) :
    ∀ i, (z3_sigma6 A.1 A.2 B.1 B.2 C.1 C.2 i).formSize ≤ Bσ :=
  z3_sigma6_bd (le_trans (le_max_left _ _) hA) (le_trans (le_max_right _ _) hA)
    (le_trans (le_max_left _ _) hB) (le_trans (le_max_right _ _) hB)
    (le_trans (le_max_left _ _) hC) (le_trans (le_max_right _ _) hC)

private theorem z3_liftFormula_zero {N : Nat} :
    ∀ φ : FregeFormula N, liftFormula 0 φ = φ
  | .var _ => rfl
  | .falsum => rfl
  | .imp a b => by simp only [liftFormula, z3_liftFormula_zero a, z3_liftFormula_zero b]

/-- Exhaustive 3-way case split on `ZMod 3`. -/
theorem z3_zmod3_cases (t : ZMod 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
    revert t; decide
  exact ht

/-- Dual-rail variable pair `(.var (mod3VarU j), .var (mod3VarV j))` for column `j`. -/
def z3Col {n : Nat} (j : Fin n) : Z3Pair (2 * n) :=
  (.var (PNP.BoundaryExpanderKCNFCore.mod3VarU j), .var (PNP.BoundaryExpanderKCNFCore.mod3VarV j))

/-- Column variable pair `z3Col j` has `z3PairMax = 1`. -/
theorem z3Col_max {n : Nat} (j : Fin n) : z3PairMax (z3Col j) = 1 := rfl

private theorem z3_evensOdds_perm {α : Type} :
    ∀ (xs : List α), ((z2_evensOdds xs).1 ++ (z2_evensOdds xs).2).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => by
      dsimp only [z2_evensOdds]
      exact ((List.Perm.cons x List.perm_append_comm).trans
        ((z3_evensOdds_perm xs).cons x))

private theorem z3_evensOdds_sum_zmod3 {α : Type} (f : α → ZMod 3) (A B : α) (rest : List α) :
    let p := z2_evensOdds (B :: rest)
    ((A :: p.2).map f).sum + (p.1.map f).sum = ((A :: B :: rest).map f).sum := by
  dsimp only
  have hp : ((z2_evensOdds (B :: rest)).1 ++ (z2_evensOdds (B :: rest)).2).Perm (B :: rest) :=
    z3_evensOdds_perm (B :: rest)
  have hp' : ((A :: (z2_evensOdds (B :: rest)).2) ++ (z2_evensOdds (B :: rest)).1).Perm
      (A :: B :: rest) :=
    (List.Perm.cons A List.perm_append_comm).trans (hp.cons A)
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
  rw [add_assoc]
  have h1 : (List.map f (z2_evensOdds (B :: rest)).2).sum + (List.map f (z2_evensOdds (B :: rest)).1).sum =
      (List.map f (B :: rest)).sum := by
    have hp2 : ((z2_evensOdds (B :: rest)).2 ++ (z2_evensOdds (B :: rest)).1).Perm (B :: rest) :=
      List.perm_append_comm.trans hp
    rw [← List.sum_append, ← List.map_append]
    exact (hp2.map f).sum_eq
  rw [h1, List.map_cons, List.sum_cons]

/-- Uniform AST-size context bundling base, substitution, and line-size bounds `(B0, Mlen, Bσ, Bline)`. -/
structure Z3Ctx (SM B0 Mlen Bσ Bline : Nat) : Prop where
  sm_pos : 1 ≤ SM
  b0_ge3 : 3 ≤ B0
  bp_le : 50 * ((B0 + 40) * (Mlen ^ 4 + 1)) + 500 ≤ Bσ
  bline_le : 20 * SM * (1 + Bσ) + 50000 ≤ Bline

/-- Derives `SM * (1 + Bσ) ≤ Bline` from `Z3Ctx`. -/
theorem Z3Ctx.mσ {SM B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) : SM * (1 + Bσ) ≤ Bline := by
  have := hc.bline_le; have := hc.sm_pos; nlinarith

/-- Derives `(B0 + 40) * (Mlen ^ 4 + 1) ≤ Bσ` from `Z3Ctx`. -/
theorem Z3Ctx.bp_le_bσ {SM B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) : (B0 + 40) * (Mlen ^ 4 + 1) ≤ Bσ := by
  have := hc.bp_le; omega

/-- Upper bound `B0 ≤ (B0 + 40) * (Mlen ^ 4 + 1)`. -/
theorem Z3Ctx.b0_le_bp {B0 Mlen : Nat} : B0 ≤ (B0 + 40) * (Mlen ^ 4 + 1) := by
  have h1 : 1 ≤ Mlen ^ 4 + 1 := Nat.succ_pos _
  nlinarith

private theorem Z3Ctx.bal_le {SM B0 Mlen Bσ Bline N : Nat}
    (_hc : Z3Ctx SM B0 Mlen Bσ Bline) (xs : List (Z3Pair N)) (hlen : xs.length ≤ Mlen)
    (hxs : ∀ P ∈ xs, z3PairMax P ≤ B0) :
    z3PairMax (z3BalSum xs) ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
  le_trans (z3BalSum_max_le xs.length xs B0 le_rfl hxs)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left hlen 4) 1))

/-- Substitution bound `z3PairMax (z3BalSum xs) ≤ Bσ` within `Z3Ctx`. -/
theorem Z3Ctx.bal_le_bσ {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) (xs : List (Z3Pair N)) (hlen : xs.length ≤ Mlen)
    (hxs : ∀ P ∈ xs, z3PairMax P ≤ B0) : z3PairMax (z3BalSum xs) ≤ Bσ :=
  le_trans (hc.bal_le xs hlen hxs) hc.bp_le_bσ

private theorem Z3Ctx.valid_le {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A : Z3Pair N} (hA : z3PairMax A ≤ Bσ) :
    (z3Valid A).formSize ≤ Bline := by
  have h1 := z3Valid_formSize A; have h2 := hc.bline_le; have h3 := hc.sm_pos; nlinarith

private theorem Z3Ctx.valid_ten_le {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A : Z3Pair N} (hA : z3PairMax A ≤ B0) :
    10 * (z3Valid A).formSize + 10 ≤ Bline := by
  have h1 := z3Valid_formSize A; have h2 := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen)
  have h3 := hc.bp_le; have h4 := hc.bline_le; have h5 := hc.sm_pos; nlinarith

private theorem Z3Ctx.eq_ten_le {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A B : Z3Pair N}
    (hA : z3PairMax A ≤ B0) (hB : z3PairMax B ≤ B0) :
    10 * (z3Eq A B).formSize + 10 ≤ Bline := by
  have h1 := z3Eq_formSize A B; have h2 := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen)
  have h3 := hc.bp_le; have h4 := hc.bline_le; have h5 := hc.sm_pos; nlinarith

/-- AST line-size bound `(z3Eq A B).formSize ≤ Bline` when `A, B` are bounded by `Bσ`. -/
theorem Z3Ctx.eq_le {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A B : Z3Pair N}
    (hA : z3PairMax A ≤ Bσ) (hB : z3PairMax B ≤ Bσ) :
    (z3Eq A B).formSize ≤ Bline := by
  have h1 := z3Eq_formSize A B; have h2 := hc.bline_le; have h3 := hc.sm_pos; nlinarith

/-- Substitution bound for `z3Const t` against the `Z3Ctx` threshold `(B0 + 40) * (Mlen ^ 4 + 1)`. -/
theorem Z3Ctx.const_le_bp {B0 Mlen : Nat} (t : ZMod 3) {N : Nat} :
    z3PairMax (z3Const (N := N) t) ≤ (B0 + 40) * (Mlen ^ 4 + 1) := by
  have h := z3Const_max_le (N := N) t
  have h1 : 1 ≤ Mlen ^ 4 + 1 := Nat.succ_pos _
  nlinarith

private theorem Z3Ctx.add_le_bσ {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A B : Z3Pair N}
    (hA : z3PairMax A ≤ (B0 + 40) * (Mlen ^ 4 + 1))
    (hB : z3PairMax B ≤ (B0 + 40) * (Mlen ^ 4 + 1)) :
    z3PairMax (z3Add A B) ≤ Bσ := by
  have := z3Add_max_le A B; have := hc.bp_le; omega

private theorem Z3Ctx.addL_le_bσ {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A B C : Z3Pair N}
    (hA : z3PairMax A ≤ (B0 + 40) * (Mlen ^ 4 + 1))
    (hB : z3PairMax B ≤ (B0 + 40) * (Mlen ^ 4 + 1))
    (hC : z3PairMax C ≤ (B0 + 40) * (Mlen ^ 4 + 1)) :
    z3PairMax (z3Add (z3Add A B) C) ≤ Bσ := by
  have := z3Add_max_le (z3Add A B) C; have := z3Add_max_le A B; have := hc.bp_le; omega

private theorem Z3Ctx.addR_le_bσ {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A B C : Z3Pair N}
    (hA : z3PairMax A ≤ (B0 + 40) * (Mlen ^ 4 + 1))
    (hB : z3PairMax B ≤ (B0 + 40) * (Mlen ^ 4 + 1))
    (hC : z3PairMax C ≤ (B0 + 40) * (Mlen ^ 4 + 1)) :
    z3PairMax (z3Add A (z3Add B C)) ≤ Bσ := by
  have := z3Add_max_le A (z3Add B C); have := z3Add_max_le B C; have := hc.bp_le; omega

private theorem Z3Ctx.neg_le_bσ {SM B0 Mlen Bσ Bline N : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) {A : Z3Pair N}
    (hA : z3PairMax A ≤ (B0 + 40) * (Mlen ^ 4 + 1)) :
    z3PairMax (z3Neg A) ≤ Bσ := by
  rw [z3_pairMax_comm]; exact le_trans hA hc.bp_le_bσ

private noncomputable def z3StepId {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {Bline : Nat}
    (hb : z2_efMaxForm b Bline) (φ : FregeFormula (N + m))
    (hφ : 10 * φ.formSize + 10 ≤ Bline) : Z2StepOut b 5 Bline (φ.imp φ) :=
  have h1 : (φ.imp ((φ.imp φ).imp φ)).formSize ≤ Bline := by simp only [FregeFormula.formSize]; omega
  have h2 : ((φ.imp (((φ.imp φ).imp φ))).imp ((φ.imp (φ.imp φ)).imp (φ.imp φ))).formSize ≤
      Bline := by
    simp only [FregeFormula.formSize]; omega
  have h3 : ((φ.imp (φ.imp φ)).imp (φ.imp φ)).formSize ≤ Bline := by
    simp only [FregeFormula.formSize]; omega
  have h4 : (φ.imp (φ.imp φ)).formSize ≤ Bline := by simp only [FregeFormula.formSize]; omega
  have h5 : (φ.imp φ).formSize ≤ Bline := by simp only [FregeFormula.formSize]; omega
  let s1 := z2StepAxK b hb φ (φ.imp φ) h1
  let s2 := z2StepAxS s1.out s1.maxF φ (φ.imp φ) φ h2
  let s3 := z2StepMP s2.out s2.maxF (s1.out.lines.length - 1) (s2.out.lines.length - 1)
    (s2.mono _ _ s1.last) s2.last h3
  let s4 := z2StepAxK s3.out s3.maxF φ φ h4
  let s5 := z2StepMP s4.out s4.maxF (s4.out.lines.length - 1) (s3.out.lines.length - 1)
    s4.last (s4.mono _ _ s3.last) h5
  { out := s5.out
    lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt (Nat.lt_trans s4.lt s5.lt)))
    up := by have := s1.up; have := s2.up; have := s3.up; have := s4.up; have := s5.up; omega
    maxF := s5.maxF
    mono := fun i χ hi => s5.mono i χ (s4.mono i χ (s3.mono i χ (s2.mono i χ (s1.mono i χ hi))))
    last := s5.last }

private noncomputable def z3StepRepeat {N m : Nat} {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs) {Bline : Nat}
    (hb : z2_efMaxForm b Bline) (φ : FregeFormula (N + m)) (iφ : Nat) (hi : b.HasLine iφ φ)
    (hφ : 10 * φ.formSize + 10 ≤ Bline) : Z2StepOut b 6 Bline φ :=
  let s1 := z3StepId b hb φ hφ
  let s2 := z2StepMP s1.out s1.maxF iφ (s1.out.lines.length - 1) (s1.mono iφ _ hi) s1.last
    (by omega)
  { out := s2.out
    lt := Nat.lt_trans s1.lt s2.lt
    up := by have := s1.up; have := s2.up; omega
    maxF := s2.maxF
    mono := fun i χ h => s2.mono i χ (s1.mono i χ h)
    last := s2.last }

/-- Emit symmetry step deriving `z3Eq B A` from `z3Eq A B`. -/
noncomputable def z3EmitEqSymm (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    (hb : z2_efMaxForm b Bline) (A B : Z3Pair (N + m))
    (hA : z3PairMax A ≤ Bσ) (hB : z3PairMax B ≤ Bσ)
    (iEq : Nat) (hEq : b.HasLine iEq (z3Eq A B)) : Z2StepOut b (S.L + 1) Bline (z3Eq B A) :=
  z2StepCast (z2StepMP1 b S.eqSymm (z3_sigma4 A.1 A.2 B.1 B.2) iEq hEq S.eqSymm_bd.1
    S.eqSymm_bd.2 (z3_sigma4_pair hA hB) hb le_rfl hc.mσ) le_rfl rfl

/-- Emit transitivity step deriving `z3Eq A C` from `z3Eq A B` and `z3Eq B C`. -/
noncomputable def z3EmitEqTrans (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    (hb : z2_efMaxForm b Bline) (A B C : Z3Pair (N + m))
    (hA : z3PairMax A ≤ Bσ) (hB : z3PairMax B ≤ Bσ) (hC : z3PairMax C ≤ Bσ)
    (i1 i2 : Nat) (h1 : b.HasLine i1 (z3Eq A B)) (h2 : b.HasLine i2 (z3Eq B C)) :
    Z2StepOut b (S.L + 2) Bline (z3Eq A C) :=
  z2StepCast (z2StepMP2 b S.eqTrans (z3_sigma6 A.1 A.2 B.1 B.2 C.1 C.2) i1 i2 h1 h2
    S.eqTrans_bd.1 S.eqTrans_bd.2 (z3_sigma6_pair hA hB hC) hb le_rfl hc.mσ) le_rfl rfl

private noncomputable def z3EmitAddCongrL (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    (hb : z2_efMaxForm b Bline) (A1 A2 B : Z3Pair (N + m))
    (hA1 : z3PairMax A1 ≤ Bσ) (hA2 : z3PairMax A2 ≤ Bσ) (hB : z3PairMax B ≤ Bσ)
    (iEq : Nat) (hEq : b.HasLine iEq (z3Eq A1 A2)) :
    Z2StepOut b (S.L + 1) Bline (z3Eq (z3Add A1 B) (z3Add A2 B)) :=
  z2StepCast (z2StepMP1 b S.addCongrL (z3_sigma6 A1.1 A1.2 A2.1 A2.2 B.1 B.2) iEq hEq
    S.addCongrL_bd.1 S.addCongrL_bd.2 (z3_sigma6_pair hA1 hA2 hB) hb le_rfl hc.mσ) le_rfl rfl

private noncomputable def z3EmitAddCongrR (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    (hb : z2_efMaxForm b Bline) (A B1 B2 : Z3Pair (N + m))
    (hA : z3PairMax A ≤ Bσ) (hB1 : z3PairMax B1 ≤ Bσ) (hB2 : z3PairMax B2 ≤ Bσ)
    (iEq : Nat) (hEq : b.HasLine iEq (z3Eq B1 B2)) :
    Z2StepOut b (S.L + 1) Bline (z3Eq (z3Add A B1) (z3Add A B2)) :=
  z2StepCast (z2StepMP1 b S.addCongrR (z3_sigma6 A.1 A.2 B1.1 B1.2 B2.1 B2.2) iEq hEq
    S.addCongrR_bd.1 S.addCongrR_bd.2 (z3_sigma6_pair hA hB1 hB2) hb le_rfl hc.mσ) le_rfl rfl

/-- Binary-tree step bound `(2 * max 1 n - 1) * C`. -/
def z3TreeBd (C n : Nat) : Nat := (2 * max 1 n - 1) * C

/-- `z3TreeBd C 0 = C`. -/
theorem z3TreeBd_zero (C : Nat) : z3TreeBd C 0 = C := by simp [z3TreeBd]
/-- `z3TreeBd C 1 = C`. -/
theorem z3TreeBd_one (C : Nat) : z3TreeBd C 1 = C := by simp [z3TreeBd]

private theorem z3TreeBd_pos (C n : Nat) (hn : 1 ≤ n) : z3TreeBd C n = (2 * n - 1) * C := by
  dsimp only [z3TreeBd]; rw [max_eq_right hn]

private theorem z3TreeBd_split {C a b K : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : K ≤ C) :
    z3TreeBd C a + z3TreeBd C b + K ≤ z3TreeBd C (a + b) := by
  rw [z3TreeBd_pos C a ha, z3TreeBd_pos C b hb, z3TreeBd_pos C (a + b) (by omega)]
  have h1 : (2 * a - 1) + (2 * b - 1) + 1 = 2 * (a + b) - 1 := by omega
  have h2 : (2 * a - 1) * C + (2 * b - 1) * C + C = (2 * (a + b) - 1) * C := by
    calc (2 * a - 1) * C + (2 * b - 1) * C + C
        = ((2 * a - 1) + (2 * b - 1) + 1) * C := by ring
      _ = (2 * (a + b) - 1) * C := by rw [h1]
  omega

private theorem z3TreeBd_le_two_add_one (C n : Nat) : z3TreeBd C n ≤ (2 * n + 1) * C := by
  dsimp only [z3TreeBd]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [max_eq_right hpos]; have := Nat.sub_le (2 * n) 1; nlinarith

/-- Composes two cumulative line-length bounds `a1 ≤ b0 + c1` and `a2 ≤ a1 + c2`. -/
theorem z3_up_step {b0 a1 a2 c1 c2 rhs : Nat} (h1 : a1 ≤ b0 + c1)
    (h2 : a2 ≤ a1 + c2) (hr : b0 + (c1 + c2) ≤ rhs) : a2 ≤ rhs :=
  Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_right h1 c2)
    (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc b0 c1 c2)) hr))

private theorem z3_cons_arith {L p1 p2 n : Nat} (hp1 : 1 ≤ p1) (hsum : p1 + p2 = n)
    (h2p2 : 2 * p2 ≤ n) :
    (4 * p2 + 1) * (10 * (L + 6)) + (L + 1) + z3TreeBd (L + 6) p1 + z3TreeBd (L + 6) p2 +
      (L + 3) + (L + 2) ≤ (4 * n + 1) * (10 * (L + 6)) := by
  have hbd1 : z3TreeBd (L + 6) p1 ≤ 2 * p1 * (L + 6) := by
    rw [z3TreeBd_pos _ _ hp1]; have := Nat.sub_le (2 * p1) 1; nlinarith
  have hbd2 := z3TreeBd_le_two_add_one (L + 6) p2
  have hc_eq : (4 * p2 + 1) * (10 * (L + 6)) ≤ (2 * n + 1) * (10 * (L + 6)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hl6 : 1 ≤ L + 6 := by omega
  have hrem : (L + 1) + 2 * p1 * (L + 6) + (2 * p2 + 1) * (L + 6) + (L + 3) + (L + 2) ≤
      2 * n * (10 * (L + 6)) := by
    nlinarith
  nlinarith

private theorem z3_erase_arith {L k ys er idx : Nat} (hL : 1 ≤ L) (her : er ≤ ys)
    (_hidx : idx ≤ k) :
    (4 * ys + 1) * (10 * (L + 6)) + (k + 1) * ((12 * ys + 1) * (10 * (L + 6))) + (L + 1) +
      (L + 2) + z3TreeBd (L + 6) er + (L + 3) + (L + 2) + (4 * er + 1) * (10 * (L + 6)) +
      (L + 1) + (L + 1) + (L + 2) ≤
      (k + 1 + 1) * ((12 * (ys + 1) + 1) * (10 * (L + 6))) := by
  have hbd : z3TreeBd (L + 6) er ≤ (2 * ys + 1) * (L + 6) :=
    le_trans (z3TreeBd_le_two_add_one _ _) (Nat.mul_le_mul_right _ (by omega))
  have hmul1 : (k + 1) * ((12 * ys + 1) * (10 * (L + 6))) ≤
      (k + 1) * ((12 * (ys + 1) + 1) * (10 * (L + 6))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hmul2 : (4 * ys + 1) * (10 * (L + 6)) + (4 * er + 1) * (10 * (L + 6)) +
      (2 * ys + 1) * (L + 6) + 8 * (L + 6) ≤ (12 * (ys + 1) + 1) * (10 * (L + 6)) := by
    nlinarith
  have hmul3 : (k + 1 + 1) * ((12 * (ys + 1) + 1) * (10 * (L + 6))) =
      (k + 1) * ((12 * (ys + 1) + 1) * (10 * (L + 6))) +
        (12 * (ys + 1) + 1) * (10 * (L + 6)) := by ring
  omega

private theorem z3_perm_arith {L xs idx ys : Nat} (hL : 1 ≤ L) (hy : ys = xs + 1)
    (hidx : idx + 1 ≤ xs + 1) :
    (4 * xs + 1) * (10 * (L + 6)) + 20 * (xs + 1) ^ 3 * (10 * (L + 6)) + (L + 1) +
      (idx + 1) * ((12 * ys + 1) * (10 * (L + 6))) + (L + 1) + (L + 2) + (L + 2) ≤
      20 * (xs + 1 + 1) ^ 3 * (10 * (L + 6)) := by
  subst hy
  have her_le : (idx + 1) * ((12 * (xs + 1) + 1) * (10 * (L + 6))) ≤
      (xs + 1) * ((12 * (xs + 1) + 1) * (10 * (L + 6))) := Nat.mul_le_mul_right _ hidx
  have hcube : 20 * (xs + 1) ^ 3 + (4 * xs + 1) + (xs + 1) * (12 * (xs + 1) + 1) + 1 ≤
      20 * (xs + 1 + 1) ^ 3 := by nlinarith
  nlinarith

private theorem z3_append0_arith {L ys : Nat} (hL : 1 ≤ L) :
    z3TreeBd (L + 6) ys + (L + 1) ≤ (0 + 1) * ((12 * (0 + ys) + 1) * (10 * (L + 6))) := by
  have hbd := z3TreeBd_le_two_add_one (L + 6) ys
  nlinarith

private theorem z3_append_arith {L xs ys : Nat} (hL : 1 ≤ L) :
    (4 * xs + 1) * (10 * (L + 6)) + (L + 1) + z3TreeBd (L + 6) xs + z3TreeBd (L + 6) ys +
      (L + 3) + (xs + 1) * ((12 * (xs + ys) + 1) * (10 * (L + 6))) + (L + 1) +
      (4 * (xs + ys) + 1) * (10 * (L + 6)) + (L + 1) + (L + 2) + (L + 2) + (L + 2) ≤
      (xs + 1 + 1) * ((12 * (xs + 1 + ys) + 1) * (10 * (L + 6))) := by
  have hbd1 := z3TreeBd_le_two_add_one (L + 6) xs
  have hbd2 := z3TreeBd_le_two_add_one (L + 6) ys
  have hrec : (xs + 1) * ((12 * (xs + ys) + 1) * (10 * (L + 6))) ≤
      (xs + 1) * ((12 * (xs + 1 + ys) + 1) * (10 * (L + 6))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have htail : (4 * xs + 1) * (10 * (L + 6)) + (2 * xs + 1) * (L + 6) +
      (2 * ys + 1) * (L + 6) + (4 * (xs + ys) + 1) * (10 * (L + 6)) + 10 * (L + 6) ≤
      (12 * (xs + 1 + ys) + 1) * (10 * (L + 6)) := by nlinarith
  have hmul : (xs + 1 + 1) * ((12 * (xs + 1 + ys) + 1) * (10 * (L + 6))) =
      (xs + 1) * ((12 * (xs + 1 + ys) + 1) * (10 * (L + 6))) +
        (12 * (xs + 1 + ys) + 1) * (10 * (L + 6)) := by ring
  omega

private theorem z3_flatten_arith {L Mlen flL flR a b' : Nat} (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hb : 1 ≤ b') (hflL : flL ≤ Mlen) (hflLR : flL + flR ≤ Mlen) :
    z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (L + 6))) a +
      z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (L + 6))) b' + (L + 1) + (L + 1) +
      (flL + 1) * ((12 * (flL + flR) + 1) * (10 * (L + 6))) + (L + 2) + (L + 2) ≤
      z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (L + 6))) (a + b') := by
  have hm1 : (flL + 1) * (12 * (flL + flR) + 1) ≤ (Mlen + 1) * (12 * Mlen + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (Mlen + 1) * (12 * Mlen + 1) ≤ 13 * (Mlen + 1) ^ 2 := by nlinarith
  have hm12 := Nat.mul_le_mul_right (10 * (L + 6)) (le_trans hm1 hm2)
  have hm_assoc : (flL + 1) * ((12 * (flL + flR) + 1) * (10 * (L + 6))) ≤
      13 * (Mlen + 1) ^ 2 * (10 * (L + 6)) := by simpa only [Nat.mul_assoc] using hm12
  have h1 : 1 ≤ (Mlen + 1) ^ 2 := by nlinarith
  have h4 : 4 * L + 6 ≤ (Mlen + 1) ^ 2 * (10 * (L + 6)) := by nlinarith
  have h14 : 13 * (Mlen + 1) ^ 2 * (10 * (L + 6)) + (Mlen + 1) ^ 2 * (10 * (L + 6)) =
      14 * (Mlen + 1) ^ 2 * (10 * (L + 6)) := by ring
  have hm3 : (flL + 1) * ((12 * (flL + flR) + 1) * (10 * (L + 6))) + (L + 1) + (L + 1) +
      (L + 2) + (L + 2) ≤ 14 * (Mlen + 1) ^ 2 * (10 * (L + 6)) := by omega
  have hsp := z3TreeBd_split (C := 14 * (Mlen + 1) ^ 2 * (10 * (L + 6))) ha hb hm3
  omega

private theorem z3_mapNeg_arith {L a b' n : Nat} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b')
    (hsum : a + b' = n) :
    z3TreeBd (L + 6) a + z3TreeBd (L + 6) b' + 10 * (a ^ 2 + 1) * (L + 6) +
      10 * (b' ^ 2 + 1) * (L + 6) + (L + 2) + (L + 1) + (L + 1) + (L + 2) + (L + 2) ≤
      10 * (n ^ 2 + 1) * (L + 6) := by
  subst hsum
  have h1 : z3TreeBd (L + 6) a ≤ (2 * a) * (L + 6) := by
    rw [z3TreeBd_pos (L + 6) a ha1]
    exact Nat.mul_le_mul_right _ (Nat.sub_le (2 * a) 1)
  have h2 : z3TreeBd (L + 6) b' ≤ (2 * b') * (L + 6) := by
    rw [z3TreeBd_pos (L + 6) b' hb1]
    exact Nat.mul_le_mul_right _ (Nat.sub_le (2 * b') 1)
  have h3 : (L + 2) + (L + 1) + (L + 1) + (L + 2) + (L + 2) ≤ 5 * (L + 6) := by omega
  have hab1 : a + b' ≤ a * b' + 1 := by
    have : (a - 1) * (b' - 1) ≥ 0 := Nat.zero_le _; nlinarith
  have hab2 : 18 ≤ 18 * (a * b') := Nat.le_mul_of_pos_right 18 (Nat.mul_pos ha1 hb1)
  have hex : (a + b') ^ 2 = a ^ 2 + 2 * (a * b') + b' ^ 2 := by ring
  have halg : 2 * a + 2 * b' + 10 * (a ^ 2 + 1) + 10 * (b' ^ 2 + 1) + 5 ≤
      10 * ((a + b') ^ 2 + 1) := by
    nlinarith only [hab1, hab2, hex]
  have hm := Nat.mul_le_mul_right (L + 6) halg
  calc z3TreeBd (L + 6) a + z3TreeBd (L + 6) b' + 10 * (a ^ 2 + 1) * (L + 6) +
        10 * (b' ^ 2 + 1) * (L + 6) + (L + 2) + (L + 1) + (L + 1) + (L + 2) + (L + 2)
      ≤ 2 * a * (L + 6) + 2 * b' * (L + 6) + 10 * (a ^ 2 + 1) * (L + 6) +
          10 * (b' ^ 2 + 1) * (L + 6) + 5 * (L + 6) := by linarith only [h1, h2, h3]
    _ = (2 * a + 2 * b' + 10 * (a ^ 2 + 1) + 10 * (b' ^ 2 + 1) + 5) * (L + 6) := by ring
    _ ≤ (10 * ((a + b') ^ 2 + 1)) * (L + 6) := hm
    _ = 10 * ((a + b') ^ 2 + 1) * (L + 6) := rfl

private noncomputable def z3EmitBalValid (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (fuel : Nat) (xs : List (Z3Pair (N + m))) (b : EFBuilder hyps extDefs),
      xs.length ≤ fuel → z2_efMaxForm b Bline →
      xs.length ≤ Mlen → (∀ P ∈ xs, z3PairMax P ≤ B0) →
      (∀ P ∈ xs, ∃ i, b.HasLine i (z3Valid P)) →
      Z2StepOut b (z3TreeBd (S.L + 6) xs.length) Bline (z3Valid (z3BalSum xs))
  | _, [], b, _, hb, _, _, _ =>
      z2StepCast (z2StepSch b (S.constValid 0) Fin.elim0 (S.constValid_bd 0).1
        (S.constValid_bd 0).2 (fun i => Fin.elim0 i) hb le_rfl hc.mσ)
        (by rw [List.length_nil, z3TreeBd_zero]; omega)
        (by rw [z3_subst_constValid, z3_const_zero, z3BalSum])
  | _, [A], b, _, hb, _, hB0, hval =>
      let iA := Classical.choose (hval A List.mem_cons_self)
      let hiA : b.HasLine iA (z3Valid A) := Classical.choose_spec (hval A List.mem_cons_self)
      have hfit := hc.valid_ten_le (hB0 A List.mem_cons_self)
      z2StepCast (z3StepRepeat b hb (z3Valid A) iA hiA hfit)
        (by rw [List.length_singleton, z3TreeBd_one]; omega) (by rw [z3BalSum])
  | 0, _ :: _ :: _, _, hk, _, _, _, _ => absurd hk (by simp)
  | k + 1, A :: B0' :: rest, b, hk, hb, hMlen, hB0, hval =>
      let p := z2_evensOdds (B0' :: rest)
      have hp : p.1.length + p.2.length = (B0' :: rest).length ∧
          p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1 := z3_evensOdds_length _
      have hmem := z3_evensOdds_mem (B0' :: rest)
      have hL_len : (A :: p.2).length ≤ k := by simp only [List.length_cons] at hk hp ⊢; omega
      have hR_len : p.1.length ≤ k := by simp only [List.length_cons] at hk hp; omega
      have hL_mlen : (A :: p.2).length ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      have hR_mlen : p.1.length ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      have hL_b0 : ∀ P ∈ A :: p.2, z3PairMax P ≤ B0 := fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hB0 A List.mem_cons_self)
          fun h => hB0 P (List.mem_cons_of_mem _ (hmem.2 P h))
      have hR_b0 : ∀ P ∈ p.1, z3PairMax P ≤ B0 := fun P hP => hB0 P (List.mem_cons_of_mem _ (hmem.1 P hP))
      let sL := z3EmitBalValid S hc k (A :: p.2) b hL_len hb hL_mlen hL_b0 fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hval A List.mem_cons_self)
          fun h => hval P (List.mem_cons_of_mem _ (hmem.2 P h))
      let sR := z3EmitBalValid S hc k p.1 sL.out hR_len sL.maxF hR_mlen hR_b0 fun P hP =>
        let w := hval P (List.mem_cons_of_mem _ (hmem.1 P hP))
        ⟨Classical.choose w, sL.mono _ _ (Classical.choose_spec w)⟩
      let L := z3BalSum (A :: p.2); let R := z3BalSum p.1
      have hL_bd : z3PairMax L ≤ Bσ := hc.bal_le_bσ (A :: p.2) hL_mlen hL_b0
      have hR_bd : z3PairMax R ≤ Bσ := hc.bal_le_bσ p.1 hR_mlen hR_b0
      let sAdd := z2StepMP2 sR.out S.addValid (z3_sigma4 L.1 L.2 R.1 R.2)
        (sL.out.lines.length - 1) (sR.out.lines.length - 1) (sR.mono _ _ sL.last) sR.last
        S.addValid_bd.1 S.addValid_bd.2 (z3_sigma4_pair hL_bd hR_bd) sR.maxF le_rfl hc.mσ
      have hsum : (A :: p.2).length + p.1.length = (A :: B0' :: rest).length := by
        simp only [List.length_cons] at hp ⊢; omega
      have hup : z3TreeBd (S.L + 6) (A :: p.2).length + z3TreeBd (S.L + 6) p.1.length + (S.L + 2) ≤
          z3TreeBd (S.L + 6) (A :: B0' :: rest).length := by
        rw [← hsum]
        exact z3TreeBd_split (by simp : 1 ≤ (A :: p.2).length)
          (by simp only [List.length_cons] at hp; omega : 1 ≤ p.1.length) (by omega)
      { out := sAdd.out, lt := Nat.lt_trans sL.lt (Nat.lt_trans sR.lt sAdd.lt),
        up := z3_up_step (z3_up_step sL.up sR.up le_rfl) sAdd.up (Nat.add_le_add_left hup _),
        maxF := sAdd.maxF, mono := fun i χ hi => sAdd.mono i χ (sR.mono i χ (sL.mono i χ hi)),
        last := by rw [show z3BalSum (A :: B0' :: rest) = z3Add L R by rw [z3BalSum]]; exact sAdd.last }

private noncomputable def z3EmitConsAux (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (fuel : Nat) (ys : List (Z3Pair (N + m))) (A : Z3Pair (N + m)) (b : EFBuilder hyps extDefs),
      ys.length ≤ fuel → z2_efMaxForm b Bline → ys.length + 1 ≤ Mlen → z3PairMax A ≤ B0 →
      (∀ P ∈ ys, z3PairMax P ≤ B0) → (∃ i, b.HasLine i (z3Valid A)) →
      (∀ P ∈ ys, ∃ i, b.HasLine i (z3Valid P)) →
      Z2StepOut b ((4 * ys.length + 1) * (10 * (S.L + 6))) Bline
        (z3Eq (z3BalSum (A :: ys)) (z3Add A (z3BalSum ys)))
  | _, [], A, b, _, hb, hMlen, hA0, _, hvalA, _ =>
      have hA_bσ : z3PairMax A ≤ Bσ := le_trans (le_trans hA0 Z3Ctx.b0_le_bp) hc.bp_le_bσ
      z2StepCast (z2StepMP1 b S.addZeroR (z3_sigma2 A.1 A.2) (Classical.choose hvalA)
        (Classical.choose_spec hvalA) S.addZeroR_bd.1 S.addZeroR_bd.2 (z3_sigma2_bd hA_bσ) hb le_rfl hc.mσ)
        (by simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.one_mul]; omega)
        (by rw [show z3BalSum [A] = A by rw [z3BalSum],
              show z3BalSum ([] : List (Z3Pair (N + m))) = (.falsum, .falsum) by rw [z3BalSum]]; rfl)
  | _, [B], A, b, _, hb, hMlen, hA0, hB0, _, _ =>
      let AB := z3Add A B
      have hA_bp : z3PairMax A ≤ (B0 + 40) * (Mlen ^ 4 + 1) := le_trans hA0 Z3Ctx.b0_le_bp
      have hB_bp : z3PairMax B ≤ (B0 + 40) * (Mlen ^ 4 + 1) := le_trans (hB0 B List.mem_cons_self) Z3Ctx.b0_le_bp
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 AB.1 AB.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd (hc.add_le_bσ hA_bp hB_bp)) hb le_rfl hc.mσ)
        (by simp only [List.length_singleton]; omega)
        (by have heq : z3BalSum [A, B] = z3Add A B := by rw [z3BalSum]; simp [z2_evensOdds, z3BalSum]
            rw [heq, show z3BalSum [B] = B by rw [z3BalSum]]; rfl)
  | 0, _ :: _ :: _, _, _, hk, _, _, _, _, _, _ => absurd hk (by simp)
  | k + 1, B :: C :: rest, A, b, hk, hb, hMlen, hA0, hB0, hvalA, hvalYs =>
      let p := z2_evensOdds (B :: C :: rest)
      have hp : p.1.length + p.2.length = (B :: C :: rest).length ∧
          p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1 := z3_evensOdds_length _
      have hmem := z3_evensOdds_mem (B :: C :: rest)
      have hp2_len : p.2.length ≤ k := by simp only [List.length_cons] at hk hp ⊢; omega
      have hp2_mlen : p.2.length + 1 ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      have hp1_mlen : p.1.length ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      have hp2_b0 : ∀ P ∈ p.2, z3PairMax P ≤ B0 := fun P hP => hB0 P (hmem.2 P hP)
      have hp1_b0 : ∀ P ∈ p.1, z3PairMax P ≤ B0 := fun P hP => hB0 P (hmem.1 P hP)
      let sRec := z3EmitConsAux S hc k p.2 A b hp2_len hb hp2_mlen hA0 hp2_b0 hvalA
        fun P hP => hvalYs P (hmem.2 P hP)
      let P1 := z3BalSum p.1; let P2 := z3BalSum p.2
      let Ap2 := z3BalSum (A :: p.2); let AddAp2 := z3Add A P2
      have hA_bp : z3PairMax A ≤ (B0 + 40) * (Mlen ^ 4 + 1) := le_trans hA0 Z3Ctx.b0_le_bp
      have hP1_bp := hc.bal_le p.1 hp1_mlen hp1_b0; have hP2_bp := hc.bal_le p.2 (by omega) hp2_b0
      have hAp2_bp := hc.bal_le (A :: p.2) hp2_mlen fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hA0) fun h => hp2_b0 P h
      have hA_bσ := le_trans hA_bp hc.bp_le_bσ; have hP1_bσ := le_trans hP1_bp hc.bp_le_bσ
      have hP2_bσ := le_trans hP2_bp hc.bp_le_bσ; have hAp2_bσ := le_trans hAp2_bp hc.bp_le_bσ
      let sCg := z3EmitAddCongrL S hc sRec.out sRec.maxF Ap2 AddAp2 P1
        hAp2_bσ (hc.add_le_bσ hA_bp hP2_bp) hP1_bσ (sRec.out.lines.length - 1) sRec.last
      let sV1 := z3EmitBalValid S hc p.1.length p.1 sCg.out le_rfl sCg.maxF hp1_mlen hp1_b0
        fun P hP => let w := hvalYs P (hmem.1 P hP)
          ⟨Classical.choose w, sCg.mono _ _ (sRec.mono _ _ (Classical.choose_spec w))⟩
      let sV2 := z3EmitBalValid S hc p.2.length p.2 sV1.out le_rfl sV1.maxF (by omega) hp2_b0
        fun P hP => let w := hvalYs P (hmem.2 P hP)
          ⟨Classical.choose w, sV1.mono _ _ (sCg.mono _ _ (sRec.mono _ _ (Classical.choose_spec w)))⟩
      let sStep := z2StepMP3 sV2.out S.consStep (z3_sigma6 A.1 A.2 P1.1 P1.2 P2.1 P2.2)
        (Classical.choose hvalA) (sV1.out.lines.length - 1) (sV2.out.lines.length - 1)
        (sV2.mono _ _ (sV1.mono _ _ (sCg.mono _ _ (sRec.mono _ _ (Classical.choose_spec hvalA)))))
        (sV2.mono _ _ sV1.last) sV2.last S.consStep_bd.1 S.consStep_bd.2
        (z3_sigma6_pair hA_bσ hP1_bσ hP2_bσ) sV2.maxF le_rfl hc.mσ
      let sTr := z3EmitEqTrans S hc sStep.out sStep.maxF
        (z3Add Ap2 P1) (z3Add AddAp2 P1) (z3Add A (z3Add P1 P2))
        (hc.add_le_bσ hAp2_bp hP1_bp) (hc.addL_le_bσ hA_bp hP2_bp hP1_bp)
        (hc.addR_le_bσ hA_bp hP1_bp hP2_bp) (sCg.out.lines.length - 1) (sStep.out.lines.length - 1)
        (sStep.mono _ _ (sV2.mono _ _ (sV1.mono _ _ sCg.last))) sStep.last
      have hup : (4 * p.2.length + 1) * (10 * (S.L + 6)) + (S.L + 1) +
          z3TreeBd (S.L + 6) p.1.length + z3TreeBd (S.L + 6) p.2.length +
          (S.L + 3) + (S.L + 2) ≤ (4 * (B :: C :: rest).length + 1) * (10 * (S.L + 6)) :=
        z3_cons_arith (by simp only [List.length_cons] at hp; omega)
          (by simp only [List.length_cons] at hp ⊢; omega)
          (by simp only [List.length_cons] at hp ⊢; omega)
      { out := sTr.out
        lt := Nat.lt_trans sRec.lt (Nat.lt_trans sCg.lt (Nat.lt_trans sV1.lt
          (Nat.lt_trans sV2.lt (Nat.lt_trans sStep.lt sTr.lt))))
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step sRec.up sCg.up le_rfl)
          sV1.up le_rfl) sV2.up le_rfl) sStep.up le_rfl) sTr.up (Nat.add_le_add_left hup _)
        maxF := sTr.maxF
        mono := fun i χ hi => sTr.mono i χ (sStep.mono i χ (sV2.mono i χ
          (sV1.mono i χ (sCg.mono i χ (sRec.mono i χ hi)))))
        last := by
          have h1 : z3BalSum (A :: B :: C :: rest) = z3Add Ap2 P1 := by rw [z3BalSum]
          have h2 : z3BalSum (B :: C :: rest) = z3Add P1 P2 := by
            let q := z2_evensOdds (C :: rest)
            have hpq1 : p.1 = B :: q.2 := rfl
            have hpq2 : p.2 = q.1 := rfl
            dsimp only [P1, P2]; rw [hpq1, hpq2]; rw [z3BalSum]
          rw [h1, h2]; exact sTr.last }

private noncomputable def z3EmitCons (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (b : EFBuilder hyps extDefs)
    (hb : z2_efMaxForm b Bline) (A : Z3Pair (N + m)) (ys : List (Z3Pair (N + m)))
    (hMlen : ys.length + 1 ≤ Mlen) (hA0 : z3PairMax A ≤ B0) (hYs0 : ∀ P ∈ ys, z3PairMax P ≤ B0)
    (hvalA : ∃ i, b.HasLine i (z3Valid A)) (hvalYs : ∀ P ∈ ys, ∃ i, b.HasLine i (z3Valid P)) :
    Z2StepOut b ((4 * ys.length + 1) * (10 * (S.L + 6))) Bline
      (z3Eq (z3BalSum (A :: ys)) (z3Add A (z3BalSum ys))) :=
  z3EmitConsAux S hc ys.length ys A b le_rfl hb hMlen hA0 hYs0 hvalA hvalYs

private noncomputable def z3EmitEraseAt (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (xs : List (Z3Pair (N + m))) (i : Nat) (hi : i < xs.length) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → xs.length ≤ Mlen → (∀ P ∈ xs, z3PairMax P ≤ B0) →
      (∀ P ∈ xs, ∃ idx, b.HasLine idx (z3Valid P)) →
      Z2StepOut b ((i + 1) * ((12 * xs.length + 1) * (10 * (S.L + 6)))) Bline
        (z3Eq (z3BalSum xs) (z3Add (xs[i]'hi) (z3BalSum (xs.eraseIdx i))))
  | [], _, hi, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: ys, 0, _, b, hb, hMlen, hB0, hval =>
      z2StepCast
        (z3EmitCons S hc b hb x ys hMlen (hB0 x List.mem_cons_self)
          (fun P hP => hB0 P (List.mem_cons_of_mem _ hP))
          (hval x List.mem_cons_self) (fun P hP => hval P (List.mem_cons_of_mem _ hP)))
        (by rw [List.length_cons, Nat.zero_add, Nat.one_mul]
            exact Nat.mul_le_mul_right _ (by omega))
        rfl
  | x :: ys, k + 1, hk, b, hb, hMlen, hB0, hval =>
      have hk' : k < ys.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hk
      have hYs_mlen : ys.length ≤ Mlen := by simp only [List.length_cons] at hMlen; omega
      have hYs_b0 : ∀ P ∈ ys, z3PairMax P ≤ B0 := fun P hP => hB0 P (List.mem_cons_of_mem _ hP)
      have hEr_b0 : ∀ P ∈ ys.eraseIdx k, z3PairMax P ≤ B0 :=
        fun P hP => hYs_b0 P (List.mem_of_mem_eraseIdx hP)
      have hEr_mlen : (ys.eraseIdx k).length + 1 ≤ Mlen := by
        rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun h => absurd hk' h)]
        simp only [List.length_cons] at hMlen; omega
      let yk := ys[k]'hk'
      let er := z3BalSum (ys.eraseIdx k)
      have hX_bp : z3PairMax x ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        le_trans (hB0 x List.mem_cons_self) Z3Ctx.b0_le_bp
      have hYk_bp : z3PairMax yk ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        le_trans (hYs_b0 yk (List.getElem_mem hk')) Z3Ctx.b0_le_bp
      have hYs_bp : z3PairMax (z3BalSum ys) ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        hc.bal_le ys hYs_mlen hYs_b0
      have hEr_bp : z3PairMax er ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        hc.bal_le (ys.eraseIdx k) (by omega) hEr_b0
      have hX_bσ : z3PairMax x ≤ Bσ := le_trans hX_bp hc.bp_le_bσ
      have hYk_bσ : z3PairMax yk ≤ Bσ := le_trans hYk_bp hc.bp_le_bσ
      have hYs_bσ : z3PairMax (z3BalSum ys) ≤ Bσ := le_trans hYs_bp hc.bp_le_bσ
      have hEr_bσ : z3PairMax er ≤ Bσ := le_trans hEr_bp hc.bp_le_bσ
      have hXer_bp : z3PairMax (z3BalSum (x :: ys.eraseIdx k)) ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        hc.bal_le (x :: ys.eraseIdx k) hEr_mlen fun P hP =>
          (List.mem_cons.mp hP).elim (fun h => h ▸ hB0 x List.mem_cons_self) (fun h => hEr_b0 P h)
      have hXys_bσ : z3PairMax (z3BalSum (x :: ys)) ≤ Bσ :=
        hc.bal_le_bσ (x :: ys) hMlen hB0
      have hXer_bσ : z3PairMax (z3BalSum (x :: ys.eraseIdx k)) ≤ Bσ :=
        le_trans hXer_bp hc.bp_le_bσ
      have hA_xy_bσ : z3PairMax (z3Add x (z3BalSum ys)) ≤ Bσ := by
        have := z3Add_max_le x (z3BalSum ys); have := hc.bp_le; omega
      have hA_ykEr_bσ : z3PairMax (z3Add yk er) ≤ Bσ := by
        have := z3Add_max_le yk er; have := hc.bp_le; omega
      have hA_xYkEr_bσ : z3PairMax (z3Add x (z3Add yk er)) ≤ Bσ := by
        have := z3Add_max_le x (z3Add yk er); have := z3Add_max_le yk er; have := hc.bp_le; omega
      have hA_xEr_bσ : z3PairMax (z3Add x er) ≤ Bσ := by
        have := z3Add_max_le x er; have := hc.bp_le; omega
      have hA_ykXEr_bσ : z3PairMax (z3Add yk (z3Add x er)) ≤ Bσ := by
        have := z3Add_max_le yk (z3Add x er); have := z3Add_max_le x er; have := hc.bp_le; omega
      have hA_ykXer_bσ : z3PairMax (z3Add yk (z3BalSum (x :: ys.eraseIdx k))) ≤ Bσ := by
        have := z3Add_max_le yk (z3BalSum (x :: ys.eraseIdx k)); have := hc.bp_le; omega
      let s1 := z3EmitCons S hc b hb x ys hMlen (hB0 x List.mem_cons_self) hYs_b0
        (hval x List.mem_cons_self) (fun P hP => hval P (List.mem_cons_of_mem _ hP))
      let s2 := z3EmitEraseAt S hc ys k hk' s1.out s1.maxF hYs_mlen hYs_b0
        fun P hP => let w := hval P (List.mem_cons_of_mem _ hP)
                    ⟨Classical.choose w, s1.mono _ _ (Classical.choose_spec w)⟩
      let s3 := z3EmitAddCongrR S hc s2.out s2.maxF x (z3BalSum ys) (z3Add yk er)
        hX_bσ hYs_bσ hA_ykEr_bσ (s2.out.lines.length - 1) s2.last
      let s4 := z3EmitEqTrans S hc s3.out s3.maxF
        (z3BalSum (x :: ys)) (z3Add x (z3BalSum ys)) (z3Add x (z3Add yk er))
        hXys_bσ hA_xy_bσ hA_xYkEr_bσ (s1.out.lines.length - 1) (s3.out.lines.length - 1)
        (s3.mono _ _ (s2.mono _ _ s1.last)) s3.last
      let sVEr := z3EmitBalValid S hc (ys.eraseIdx k).length (ys.eraseIdx k) s4.out le_rfl s4.maxF
        (by omega) hEr_b0 fun P hP =>
          let w := hval P (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hP))
          ⟨Classical.choose w, s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ (Classical.choose_spec w))))⟩
      let wX := hval x List.mem_cons_self
      let wYk := hval yk (List.mem_cons_of_mem _ (List.getElem_mem hk'))
      have hiX : sVEr.out.HasLine (Classical.choose wX) (z3Valid x) :=
        sVEr.mono _ _ (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ (Classical.choose_spec wX)))))
      have hiYk : sVEr.out.HasLine (Classical.choose wYk) (z3Valid yk) :=
        sVEr.mono _ _ (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ (Classical.choose_spec wYk)))))
      let sSw := z2StepMP3 sVEr.out S.swap3 (z3_sigma6 x.1 x.2 yk.1 yk.2 er.1 er.2)
        (Classical.choose wX) (Classical.choose wYk) (sVEr.out.lines.length - 1)
        hiX hiYk sVEr.last S.swap3_bd.1 S.swap3_bd.2
        (z3_sigma6_pair hX_bσ hYk_bσ hEr_bσ) sVEr.maxF le_rfl hc.mσ
      let s5 := z3EmitEqTrans S hc sSw.out sSw.maxF
        (z3BalSum (x :: ys)) (z3Add x (z3Add yk er)) (z3Add yk (z3Add x er))
        hXys_bσ hA_xYkEr_bσ hA_ykXEr_bσ (s4.out.lines.length - 1) (sSw.out.lines.length - 1)
        (sSw.mono _ _ (sVEr.mono _ _ s4.last)) sSw.last
      let sC2 := z3EmitCons S hc s5.out s5.maxF x (ys.eraseIdx k) hEr_mlen
        (hB0 x List.mem_cons_self) hEr_b0
        ⟨Classical.choose wX, s5.mono _ _ (sSw.mono _ _ hiX)⟩
        fun P hP => let w := hval P (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hP))
          ⟨Classical.choose w, s5.mono _ _ (sSw.mono _ _ (sVEr.mono _ _
            (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ (Classical.choose_spec w)))))))⟩
      let sSy := z3EmitEqSymm S hc sC2.out sC2.maxF
        (z3BalSum (x :: ys.eraseIdx k)) (z3Add x er) hXer_bσ hA_xEr_bσ (sC2.out.lines.length - 1) sC2.last
      let sCgR := z3EmitAddCongrR S hc sSy.out sSy.maxF yk (z3Add x er)
        (z3BalSum (x :: ys.eraseIdx k)) hYk_bσ hA_xEr_bσ hXer_bσ (sSy.out.lines.length - 1) sSy.last
      let sFin := z3EmitEqTrans S hc sCgR.out sCgR.maxF
        (z3BalSum (x :: ys)) (z3Add yk (z3Add x er)) (z3Add yk (z3BalSum (x :: ys.eraseIdx k)))
        hXys_bσ hA_ykXEr_bσ hA_ykXer_bσ (s5.out.lines.length - 1) (sCgR.out.lines.length - 1)
        (sCgR.mono _ _ (sSy.mono _ _ (sC2.mono _ _ s5.last))) sCgR.last
      have hup : (4 * ys.length + 1) * (10 * (S.L + 6)) +
          (k + 1) * ((12 * ys.length + 1) * (10 * (S.L + 6))) + (S.L + 1) + (S.L + 2) +
          z3TreeBd (S.L + 6) (ys.eraseIdx k).length + (S.L + 3) + (S.L + 2) +
          (4 * (ys.eraseIdx k).length + 1) * (10 * (S.L + 6)) + (S.L + 1) + (S.L + 1) +
          (S.L + 2) ≤ (k + 1 + 1) * ((12 * (x :: ys).length + 1) * (10 * (S.L + 6))) := by
        rw [show (x :: ys).length = ys.length + 1 from rfl]
        exact z3_erase_arith S.L_pos
          (by rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun h => absurd hk' h)]; omega) le_rfl
      { out := sFin.out,
        lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt (Nat.lt_trans s4.lt
          (Nat.lt_trans sVEr.lt (Nat.lt_trans sSw.lt (Nat.lt_trans s5.lt (Nat.lt_trans sC2.lt
            (Nat.lt_trans sSy.lt (Nat.lt_trans sCgR.lt sFin.lt))))))))),
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step
          (z3_up_step (z3_up_step (z3_up_step s1.up s2.up le_rfl) s3.up le_rfl) s4.up le_rfl)
          sVEr.up le_rfl) sSw.up le_rfl) s5.up le_rfl) sC2.up le_rfl) sSy.up le_rfl)
          sCgR.up le_rfl) sFin.up (Nat.add_le_add_left hup _),
        maxF := sFin.maxF,
        mono := fun i χ hi => sFin.mono i χ (sCgR.mono i χ (sSy.mono i χ (sC2.mono i χ
          (s5.mono i χ (sSw.mono i χ (sVEr.mono i χ (s4.mono i χ (s3.mono i χ (s2.mono i χ
            (s1.mono i χ hi)))))))))),
        last := sFin.last }

private theorem z3_perm_erase {α : Type} :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), (l[k]'hk :: l.eraseIdx k).Perm l
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Perm.refl _
  | a :: as, k + 1, hk =>
      have hk' : k < as.length := by simpa using hk
      (List.Perm.swap a (as[k]'hk') (as.eraseIdx k)).trans ((z3_perm_erase as k hk').cons a)

/-- Emit a Frege proof equating `z3BalSum xs` and `z3BalSum ys` for permuted lists `xs.Perm ys`. -/
noncomputable def z3EmitPermList (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (xs ys : List (Z3Pair (N + m))), xs.Perm ys → ∀ (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → xs.length ≤ Mlen → (∀ P ∈ xs, z3PairMax P ≤ B0) →
      (∀ P ∈ xs, ∃ idx, b.HasLine idx (z3Valid P)) →
      Z2StepOut b (20 * (xs.length + 1) ^ 3 * (10 * (S.L + 6))) Bline
        (z3Eq (z3BalSum xs) (z3BalSum ys))
  | [], ys, hp, b, hb, _, _, _ =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by have : z3PairMax z = 1 := rfl; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by simp only [List.length_nil]
            calc S.L ≤ 10 * (S.L + 6) := by omega
              _ ≤ 20 * 1 ^ 3 * (10 * (S.L + 6)) := Nat.le_mul_of_pos_left _ (by decide))
        (by obtain rfl := hp.symm.eq_nil; rw [z3BalSum]; rfl)
  | x :: xs', ys, hp, b, hb, hMlen, hB0, hval =>
      let idx := ys.idxOf x
      have hk : idx < ys.length := List.idxOf_lt_length_of_mem (hp.mem_iff.mp List.mem_cons_self)
      have hxk : ys[idx]'hk = x := List.getElem_idxOf hk
      have hp_rest : xs'.Perm (ys.eraseIdx idx) := (List.perm_cons x).mp
        (hp.trans (by rw [← hxk]; exact (z3_perm_erase ys idx hk).symm))
      have hXs'_mlen : xs'.length ≤ Mlen := by simp only [List.length_cons] at hMlen; omega
      have hXs'_b0 : ∀ P ∈ xs', z3PairMax P ≤ B0 := fun P hP => hB0 P (List.mem_cons_of_mem _ hP)
      have hYs_mlen : ys.length ≤ Mlen := by rw [← hp.length_eq]; exact hMlen
      have hYs_b0 : ∀ P ∈ ys, z3PairMax P ≤ B0 := fun P hP => hB0 P (hp.mem_iff.mpr hP)
      have hX_bp : z3PairMax x ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        le_trans (hB0 x List.mem_cons_self) Z3Ctx.b0_le_bp
      have hXs'_bp := hc.bal_le xs' hXs'_mlen hXs'_b0
      have hEr_bp := hc.bal_le (ys.eraseIdx idx) (by rw [← hp_rest.length_eq]; exact hXs'_mlen)
        (fun P hP => hYs_b0 P (List.mem_of_mem_eraseIdx hP))
      have hX_bσ := le_trans hX_bp hc.bp_le_bσ; have hXs'_bσ := le_trans hXs'_bp hc.bp_le_bσ
      have hEr_bσ := le_trans hEr_bp hc.bp_le_bσ
      have hXxs'_bσ := hc.bal_le_bσ (x :: xs') hMlen hB0
      have hYs_bσ := hc.bal_le_bσ ys hYs_mlen hYs_b0
      let sCons := z3EmitCons S hc b hb x xs' hMlen (hB0 x List.mem_cons_self) hXs'_b0
        (hval x List.mem_cons_self) (fun P hP => hval P (List.mem_cons_of_mem _ hP))
      let sRec := z3EmitPermList S hc xs' (ys.eraseIdx idx) hp_rest sCons.out sCons.maxF
        hXs'_mlen hXs'_b0 fun P hP =>
          let w := hval P (List.mem_cons_of_mem _ hP); ⟨Classical.choose w, sCons.mono _ _ (Classical.choose_spec w)⟩
      let sCg := z3EmitAddCongrR S hc sRec.out sRec.maxF x (z3BalSum xs')
        (z3BalSum (ys.eraseIdx idx)) hX_bσ hXs'_bσ hEr_bσ (sRec.out.lines.length - 1) sRec.last
      let sEr := z3EmitEraseAt S hc ys idx hk sCg.out sCg.maxF hYs_mlen hYs_b0 fun P hP =>
        let w := hval P (hp.mem_iff.mpr hP)
        ⟨Classical.choose w, sCg.mono _ _ (sRec.mono _ _ (sCons.mono _ _ (Classical.choose_spec w)))⟩
      let sErS := z3EmitEqSymm S hc sEr.out sEr.maxF (z3BalSum ys)
        (z3Add x (z3BalSum (ys.eraseIdx idx))) hYs_bσ (hc.add_le_bσ hX_bp hEr_bp)
        (sEr.out.lines.length - 1) (by simpa only [hxk] using sEr.last)
      let sTr1 := z3EmitEqTrans S hc sErS.out sErS.maxF
        (z3BalSum (x :: xs')) (z3Add x (z3BalSum xs')) (z3Add x (z3BalSum (ys.eraseIdx idx)))
        hXxs'_bσ (hc.add_le_bσ hX_bp hXs'_bp) (hc.add_le_bσ hX_bp hEr_bp)
        (sCons.out.lines.length - 1) (sCg.out.lines.length - 1)
        (sErS.mono _ _ (sEr.mono _ _ (sCg.mono _ _ (sRec.mono _ _ sCons.last))))
        (sErS.mono _ _ (sEr.mono _ _ sCg.last))
      let sTr2 := z3EmitEqTrans S hc sTr1.out sTr1.maxF
        (z3BalSum (x :: xs')) (z3Add x (z3BalSum (ys.eraseIdx idx))) (z3BalSum ys)
        hXxs'_bσ (hc.add_le_bσ hX_bp hEr_bp) hYs_bσ (sTr1.out.lines.length - 1)
        (sErS.out.lines.length - 1) sTr1.last (sTr1.mono _ _ sErS.last)
      have hup : (4 * xs'.length + 1) * (10 * (S.L + 6)) +
          20 * (xs'.length + 1) ^ 3 * (10 * (S.L + 6)) + (S.L + 1) +
          (idx + 1) * ((12 * ys.length + 1) * (10 * (S.L + 6))) + (S.L + 1) + (S.L + 2) +
          (S.L + 2) ≤ 20 * ((x :: xs').length + 1) ^ 3 * (10 * (S.L + 6)) :=
        z3_perm_arith S.L_pos (by rw [← hp.length_eq]; rfl)
          (by have := hp.length_eq; simp only [List.length_cons] at this; omega)
      { out := sTr2.out, lt := Nat.lt_trans sCons.lt (Nat.lt_trans sRec.lt (Nat.lt_trans sCg.lt
          (Nat.lt_trans sEr.lt (Nat.lt_trans sErS.lt (Nat.lt_trans sTr1.lt sTr2.lt))))),
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step
          sCons.up sRec.up le_rfl) sCg.up le_rfl) sEr.up le_rfl) sErS.up le_rfl)
          sTr1.up le_rfl) sTr2.up (Nat.add_le_add_left hup _),
        maxF := sTr2.maxF, mono := fun i χ hi => sTr2.mono i χ (sTr1.mono i χ (sErS.mono i χ
          (sEr.mono i χ (sCg.mono i χ (sRec.mono i χ (sCons.mono i χ hi)))))), last := sTr2.last }

private noncomputable def z3EmitAppend (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (xs ys : List (Z3Pair (N + m))) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → xs.length + ys.length ≤ Mlen →
      (∀ P ∈ xs, z3PairMax P ≤ B0) → (∀ P ∈ ys, z3PairMax P ≤ B0) →
      (∀ P ∈ xs, ∃ idx, b.HasLine idx (z3Valid P)) →
      (∀ P ∈ ys, ∃ idx, b.HasLine idx (z3Valid P)) →
      Z2StepOut b ((xs.length + 1) * ((12 * (xs.length + ys.length) + 1) * (10 * (S.L + 6))))
        Bline (z3Eq (z3Add (z3BalSum xs) (z3BalSum ys)) (z3BalSum (xs ++ ys)))
  | [], ys, b, hb, hMlen, _, hYs0, _, hvalYs =>
      let sV := z3EmitBalValid S hc ys.length ys b le_rfl hb (by omega) hYs0 hvalYs
      have hYs_bσ := hc.bal_le_bσ ys (by omega) hYs0
      let sZ := z2StepMP1 sV.out S.addZeroL (z3_sigma2 (z3BalSum ys).1 (z3BalSum ys).2)
        (sV.out.lines.length - 1) sV.last S.addZeroL_bd.1 S.addZeroL_bd.2
        (z3_sigma2_bd hYs_bσ) sV.maxF le_rfl hc.mσ
      have hup : z3TreeBd (S.L + 6) ys.length + (S.L + 1) ≤
          (0 + 1) * ((12 * (0 + ys.length) + 1) * (10 * (S.L + 6))) :=
        z3_append0_arith S.L_pos
      { out := sZ.out, lt := Nat.lt_trans sV.lt sZ.lt,
        up := z3_up_step sV.up sZ.up (Nat.add_le_add_left hup _),
        maxF := sZ.maxF, mono := fun i χ hi => sZ.mono i χ (sV.mono i χ hi),
        last := by
          rw [show z3BalSum ([] : List (Z3Pair (N + m))) = (.falsum, .falsum) by rw [z3BalSum],
            List.nil_append]; exact sZ.last }
  | x :: xs', ys, b, hb, hMlen, hXs0, hYs0, hvalXs, hvalYs =>
      have hX_b0 := hXs0 x List.mem_cons_self
      have hXs'_b0 : ∀ P ∈ xs', z3PairMax P ≤ B0 := fun P hP => hXs0 P (List.mem_cons_of_mem _ hP)
      have hXs'Ys_mlen : xs'.length + ys.length ≤ Mlen := by simp only [List.length_cons] at hMlen; omega
      have hXys_mlen : (xs' ++ ys).length + 1 ≤ Mlen := by
        rw [List.length_append]; simp only [List.length_cons] at hMlen; omega
      have hXys_b0 : ∀ P ∈ xs' ++ ys, z3PairMax P ≤ B0 :=
        fun P hP => (List.mem_append.mp hP).elim (fun h => hXs'_b0 P h) (fun h => hYs0 P h)
      have hX_bp := le_trans hX_b0 (Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen))
      have hXs'_bp := hc.bal_le xs' (by omega) hXs'_b0; have hYs_bp := hc.bal_le ys (by omega) hYs0
      have hXxs'_bp := hc.bal_le (x :: xs') (Nat.le_of_add_right_le hMlen) hXs0
      have hXs'Ys_bp := hc.bal_le (xs' ++ ys) (by rw [List.length_append]; omega) hXys_b0
      have hAll_bp := hc.bal_le (x :: xs' ++ ys) hXys_mlen fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hX_b0) (fun h => hXys_b0 P h)
      have hX_bσ := le_trans hX_bp hc.bp_le_bσ; have hXs'_bσ := le_trans hXs'_bp hc.bp_le_bσ
      have hYs_bσ := le_trans hYs_bp hc.bp_le_bσ; have hXs'Ys_bσ := le_trans hXs'Ys_bp hc.bp_le_bσ
      let sC1 := z3EmitCons S hc b hb x xs' (Nat.le_of_add_right_le hMlen) hX_b0 hXs'_b0
        (hvalXs x List.mem_cons_self) (fun P hP => hvalXs P (List.mem_cons_of_mem _ hP))
      let sCgL := z3EmitAddCongrL S hc sC1.out sC1.maxF (z3BalSum (x :: xs'))
        (z3Add x (z3BalSum xs')) (z3BalSum ys) (le_trans hXxs'_bp hc.bp_le_bσ)
        (hc.add_le_bσ hX_bp hXs'_bp) hYs_bσ (sC1.out.lines.length - 1) sC1.last
      let sV1 := z3EmitBalValid S hc xs'.length xs' sCgL.out le_rfl sCgL.maxF (by omega) hXs'_b0
        fun P hP => let w := hvalXs P (List.mem_cons_of_mem _ hP)
          ⟨Classical.choose w, sCgL.mono _ _ (sC1.mono _ _ (Classical.choose_spec w))⟩
      let sV2 := z3EmitBalValid S hc ys.length ys sV1.out le_rfl sV1.maxF (by omega) hYs0
        fun P hP => let w := hvalYs P hP
          ⟨Classical.choose w, sV1.mono _ _ (sCgL.mono _ _ (sC1.mono _ _ (Classical.choose_spec w)))⟩
      let wX := hvalXs x List.mem_cons_self
      have hiX : sV2.out.HasLine (Classical.choose wX) (z3Valid x) :=
        sV2.mono _ _ (sV1.mono _ _ (sCgL.mono _ _ (sC1.mono _ _ (Classical.choose_spec wX))))
      let sAs := z2StepMP3 sV2.out S.addAssoc
        (z3_sigma6 x.1 x.2 (z3BalSum xs').1 (z3BalSum xs').2 (z3BalSum ys).1 (z3BalSum ys).2)
        (Classical.choose wX) (sV1.out.lines.length - 1) (sV2.out.lines.length - 1)
        hiX (sV2.mono _ _ sV1.last) sV2.last S.addAssoc_bd.1 S.addAssoc_bd.2
        (z3_sigma6_pair hX_bσ hXs'_bσ hYs_bσ) sV2.maxF le_rfl hc.mσ
      let sRec := z3EmitAppend S hc xs' ys sAs.out sAs.maxF hXs'Ys_mlen hXs'_b0 hYs0
        (fun P hP => let w := hvalXs P (List.mem_cons_of_mem _ hP)
          ⟨Classical.choose w, sAs.mono _ _ (sV2.mono _ _ (sV1.mono _ _
            (sCgL.mono _ _ (sC1.mono _ _ (Classical.choose_spec w)))))⟩)
        (fun P hP => let w := hvalYs P hP
          ⟨Classical.choose w, sAs.mono _ _ (sV2.mono _ _ (sV1.mono _ _
            (sCgL.mono _ _ (sC1.mono _ _ (Classical.choose_spec w)))))⟩)
      let sCgR := z3EmitAddCongrR S hc sRec.out sRec.maxF x (z3Add (z3BalSum xs') (z3BalSum ys))
        (z3BalSum (xs' ++ ys)) hX_bσ (hc.add_le_bσ hXs'_bp hYs_bp) hXs'Ys_bσ
        (sRec.out.lines.length - 1) sRec.last
      let sC2 := z3EmitCons S hc sCgR.out sCgR.maxF x (xs' ++ ys) hXys_mlen hX_b0 hXys_b0
        ⟨Classical.choose wX, sCgR.mono _ _ (sRec.mono _ _ (sAs.mono _ _ hiX))⟩
        fun P hP => (List.mem_append.mp hP).elim
          (fun h1 => let w := hvalXs P (List.mem_cons_of_mem _ h1)
                     ⟨Classical.choose w, sCgR.mono _ _ (sRec.mono _ _ (sAs.mono _ _
                       (sV2.mono _ _ (sV1.mono _ _ (sCgL.mono _ _ (sC1.mono _ _ (Classical.choose_spec w)))))))⟩)
          (fun h2 => let w := hvalYs P h2
                     ⟨Classical.choose w, sCgR.mono _ _ (sRec.mono _ _ (sAs.mono _ _
                       (sV2.mono _ _ (sV1.mono _ _ (sCgL.mono _ _ (sC1.mono _ _ (Classical.choose_spec w)))))))⟩)
      let sC2S := z3EmitEqSymm S hc sC2.out sC2.maxF (z3BalSum (x :: xs' ++ ys))
        (z3Add x (z3BalSum (xs' ++ ys))) (le_trans hAll_bp hc.bp_le_bσ)
        (hc.add_le_bσ hX_bp hXs'Ys_bp) (sC2.out.lines.length - 1) sC2.last
      let sTr1 := z3EmitEqTrans S hc sC2S.out sC2S.maxF
        (z3Add (z3BalSum (x :: xs')) (z3BalSum ys))
        (z3Add (z3Add x (z3BalSum xs')) (z3BalSum ys))
        (z3Add x (z3Add (z3BalSum xs') (z3BalSum ys)))
        (hc.add_le_bσ hXxs'_bp hYs_bp) (hc.addL_le_bσ hX_bp hXs'_bp hYs_bp) (hc.addR_le_bσ hX_bp hXs'_bp hYs_bp)
        (sCgL.out.lines.length - 1) (sAs.out.lines.length - 1)
        (sC2S.mono _ _ (sC2.mono _ _ (sCgR.mono _ _ (sRec.mono _ _ (sAs.mono _ _
          (sV2.mono _ _ (sV1.mono _ _ sCgL.last)))))))
        (sC2S.mono _ _ (sC2.mono _ _ (sCgR.mono _ _ (sRec.mono _ _ sAs.last))))
      let sTr2 := z3EmitEqTrans S hc sTr1.out sTr1.maxF
        (z3Add (z3BalSum (x :: xs')) (z3BalSum ys))
        (z3Add x (z3Add (z3BalSum xs') (z3BalSum ys)))
        (z3Add x (z3BalSum (xs' ++ ys)))
        (hc.add_le_bσ hXxs'_bp hYs_bp) (hc.addR_le_bσ hX_bp hXs'_bp hYs_bp) (hc.add_le_bσ hX_bp hXs'Ys_bp)
        (sTr1.out.lines.length - 1) (sCgR.out.lines.length - 1)
        sTr1.last (sTr1.mono _ _ (sC2S.mono _ _ (sC2.mono _ _ sCgR.last)))
      let sTr3 := z3EmitEqTrans S hc sTr2.out sTr2.maxF
        (z3Add (z3BalSum (x :: xs')) (z3BalSum ys))
        (z3Add x (z3BalSum (xs' ++ ys)))
        (z3BalSum (x :: xs' ++ ys))
        (hc.add_le_bσ hXxs'_bp hYs_bp) (hc.add_le_bσ hX_bp hXs'Ys_bp) (le_trans hAll_bp hc.bp_le_bσ)
        (sTr2.out.lines.length - 1) (sC2S.out.lines.length - 1)
        sTr2.last (sTr2.mono _ _ (sTr1.mono _ _ sC2S.last))
      have hup : (4 * xs'.length + 1) * (10 * (S.L + 6)) + (S.L + 1) +
          z3TreeBd (S.L + 6) xs'.length + z3TreeBd (S.L + 6) ys.length + (S.L + 3) +
          (xs'.length + 1) * ((12 * (xs'.length + ys.length) + 1) * (10 * (S.L + 6))) +
          (S.L + 1) + (4 * (xs' ++ ys).length + 1) * (10 * (S.L + 6)) +
          (S.L + 1) + (S.L + 2) + (S.L + 2) + (S.L + 2) ≤
          ((x :: xs').length + 1) * ((12 * ((x :: xs').length + ys.length) + 1) * (10 * (S.L + 6))) := by
        rw [show (x :: xs').length = xs'.length + 1 from rfl, List.length_append]
        exact z3_append_arith S.L_pos
      { out := sTr3.out
        lt := Nat.lt_trans sC1.lt (Nat.lt_trans sCgL.lt (Nat.lt_trans sV1.lt (Nat.lt_trans sV2.lt
          (Nat.lt_trans sAs.lt (Nat.lt_trans sRec.lt (Nat.lt_trans sCgR.lt (Nat.lt_trans sC2.lt
            (Nat.lt_trans sC2S.lt (Nat.lt_trans sTr1.lt (Nat.lt_trans sTr2.lt sTr3.lt))))))))))
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step
          (z3_up_step (z3_up_step (z3_up_step (z3_up_step sC1.up sCgL.up le_rfl) sV1.up le_rfl)
          sV2.up le_rfl) sAs.up le_rfl) sRec.up le_rfl) sCgR.up le_rfl) sC2.up le_rfl)
          sC2S.up le_rfl) sTr1.up le_rfl) sTr2.up le_rfl) sTr3.up (Nat.add_le_add_left hup _)
        maxF := sTr3.maxF
        mono := fun i χ hi => sTr3.mono i χ (sTr2.mono i χ (sTr1.mono i χ (sC2S.mono i χ
          (sC2.mono i χ (sCgR.mono i χ (sRec.mono i χ (sAs.mono i χ (sV2.mono i χ
            (sV1.mono i χ (sCgL.mono i χ (sC1.mono i χ hi)))))))))))
        last := z3_hasLine_cast (by rw [List.cons_append]) sTr3.last }

/-- Emit a Frege proof lifting pointwise list congruences `z3Eq xs[k] ys[k]` to `z3Eq (z3BalSum xs) (z3BalSum ys)`. -/
noncomputable def z3EmitBalCongr (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (fuel : Nat) (xs ys : List (Z3Pair (N + m))) (b : EFBuilder hyps extDefs),
      xs.length ≤ fuel → z2_efMaxForm b Bline →
      (hlen : xs.length = ys.length) → xs.length ≤ Mlen →
      (∀ P ∈ xs, z3PairMax P ≤ B0) → (∀ Q ∈ ys, z3PairMax Q ≤ B0) →
      (∀ (k : Nat) (hk : k < xs.length),
        ∃ idx, b.HasLine idx (z3Eq (xs[k]'hk) (ys[k]'(hlen ▸ hk)))) →
      Z2StepOut b (z3TreeBd (4 * (S.L + 6)) xs.length) Bline (z3Eq (z3BalSum xs) (z3BalSum ys))
  | _, [], [], b, _, hb, _, _, _, _, _ =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by have : z3PairMax z = 1 := rfl; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by rw [List.length_nil, z3TreeBd_zero]; omega) (by rw [z3BalSum]; rfl)
  | _, [], _ :: _, _, _, _, hlen, _, _, _, _ => absurd hlen (by simp)
  | _, _ :: _, [], _, _, _, hlen, _, _, _, _ => absurd hlen (by simp)
  | _, [A], [B], b, _, hb, _, _, hA0, hB0, heq =>
      let w := heq 0 (by simp)
      have hsz := hc.eq_ten_le (hA0 A List.mem_cons_self) (hB0 B List.mem_cons_self)
      z2StepCast (z3StepRepeat b hb (z3Eq A B) (Classical.choose w) (Classical.choose_spec w) hsz)
        (by rw [List.length_singleton, z3TreeBd_one]; omega) (by rw [z3BalSum, z3BalSum])
  | _, [_], _ :: _ :: _, _, _, _, hlen, _, _, _, _ => absurd hlen (by simp)
  | _, _ :: _ :: _, [_], _, _, _, hlen, _, _, _, _ => absurd hlen (by simp)
  | 0, _ :: _ :: _, _ :: _ :: _, _, hk, _, _, _, _, _, _ => absurd hk (by simp)
  | k + 1, A1 :: B1 :: r1, A2 :: B2 :: r2, b, hk, hb, hlen, hMlen, hXs0, hYs0, heq =>
      let p1 := z2_evensOdds (B1 :: r1)
      let p2 := z2_evensOdds (B2 :: r2)
      have hp1 : p1.1.length + p1.2.length = (B1 :: r1).length ∧
          p1.2.length ≤ p1.1.length ∧ p1.1.length ≤ p1.2.length + 1 := z3_evensOdds_length _
      have hm1 := z3_evensOdds_mem (B1 :: r1); have hm2 := z3_evensOdds_mem (B2 :: r2)
      have hlen12 : p1.1.length = p2.1.length ∧ p1.2.length = p2.2.length ∧
          ∀ l₁ l₂ : List (Z3Pair (N + m)), l₁.length = l₂.length →
            (z2_evensOdds l₁).1.length = (z2_evensOdds l₂).1.length ∧
            (z2_evensOdds l₁).2.length = (z2_evensOdds l₂).2.length := by
        have haux : ∀ (l1 l2 : List (Z3Pair (N + m))), l1.length = l2.length →
            (z2_evensOdds l1).1.length = (z2_evensOdds l2).1.length ∧
            (z2_evensOdds l1).2.length = (z2_evensOdds l2).2.length := by
          intro l1
          induction l1 with
          | nil => intro l2 hl; cases l2 with | nil => exact ⟨rfl, rfl⟩ | cons => simp at hl
          | cons a as ih =>
              intro l2 hl
              cases l2 with
              | nil => simp at hl
              | cons b bs =>
                  have := ih bs (by simpa using hl)
                  dsimp only [z2_evensOdds]; simp [this.1, this.2]
        have := haux (B1 :: r1) (B2 :: r2) (by simp only [List.length_cons] at hlen ⊢; omega)
        exact ⟨this.1, this.2, haux⟩
      have hL_len : (A1 :: p1.2).length ≤ k := by simp only [List.length_cons] at hk hp1 ⊢; omega
      have hR_len : p1.1.length ≤ k := by simp only [List.length_cons] at hk hp1; omega
      have hL_mlen : (A1 :: p1.2).length ≤ Mlen := by simp only [List.length_cons] at hMlen hp1 ⊢; omega
      have hR_mlen : p1.1.length ≤ Mlen := by simp only [List.length_cons] at hMlen hp1; omega
      have hL1_b0 : ∀ P ∈ A1 :: p1.2, z3PairMax P ≤ B0 := fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hXs0 A1 List.mem_cons_self)
          fun h => hXs0 P (List.mem_cons_of_mem _ (hm1.2 P h))
      have hL2_b0 : ∀ P ∈ A2 :: p2.2, z3PairMax P ≤ B0 := fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hYs0 A2 List.mem_cons_self)
          fun h => hYs0 P (List.mem_cons_of_mem _ (hm2.2 P h))
      have hR1_b0 : ∀ P ∈ p1.1, z3PairMax P ≤ B0 := fun P hP =>
        hXs0 P (List.mem_cons_of_mem _ (hm1.1 P hP))
      have hR2_b0 : ∀ P ∈ p2.1, z3PairMax P ≤ B0 := fun P hP =>
        hYs0 P (List.mem_cons_of_mem _ (hm2.1 P hP))
      -- Indexed correspondence for evensOdds:
      have hEO_get : ∀ (l1 l2 : List (Z3Pair (N + m))) (hl : l1.length = l2.length),
          (∀ u (hu : u < (z2_evensOdds l1).1.length),
            ∃ v, ∃ hv : v < l1.length,
              (z2_evensOdds l1).1[u]'hu = l1[v]'hv ∧
              (z2_evensOdds l2).1[u]'(by rw [← (hlen12.2.2 l1 l2 hl).1]; exact hu) = l2[v]'(by omega)) ∧
          (∀ u (hu : u < (z2_evensOdds l1).2.length),
            ∃ v, ∃ hv : v < l1.length,
              (z2_evensOdds l1).2[u]'hu = l1[v]'hv ∧
              (z2_evensOdds l2).2[u]'(by rw [← (hlen12.2.2 l1 l2 hl).2]; exact hu) = l2[v]'(by omega)) := by
        intro l1
        induction l1 with
        | nil =>
            intro l2 hl
            cases l2 with
            | nil => exact ⟨fun _ hu => by simp [z2_evensOdds] at hu, fun _ hu => by simp [z2_evensOdds] at hu⟩
            | cons => simp at hl
        | cons a as ih =>
            intro l2 hl
            cases l2 with
            | nil => simp at hl
            | cons c cs =>
                obtain ⟨ih1, ih2⟩ := ih cs (by simpa using hl)
                refine ⟨fun u hu => ?_, fun u hu => ?_⟩
                · cases u with
                  | zero => exact ⟨0, by simp, rfl, rfl⟩
                  | succ u' =>
                      have hu' : u' < (z2_evensOdds as).2.length := by simpa [z2_evensOdds] using hu
                      obtain ⟨v, hv, h1, h2⟩ := ih2 u' hu'
                      exact ⟨v + 1, Nat.succ_lt_succ hv, by simpa [z2_evensOdds] using h1,
                        by simpa [z2_evensOdds] using h2⟩
                · have hu' : u < (z2_evensOdds as).1.length := by simpa [z2_evensOdds] using hu
                  obtain ⟨v, hv, h1, h2⟩ := ih1 u hu'
                  exact ⟨v + 1, Nat.succ_lt_succ hv, by simpa [z2_evensOdds] using h1,
                    by simpa [z2_evensOdds] using h2⟩
      have hEO := hEO_get (B1 :: r1) (B2 :: r2) (by simp only [List.length_cons] at hlen ⊢; omega)
      let sL := z3EmitBalCongr S hc k (A1 :: p1.2) (A2 :: p2.2) b hL_len hb
        (by simp [hlen12.2.1]) hL_mlen hL1_b0 hL2_b0 fun u hu => by
          cases u with
          | zero => exact heq 0 (by simp)
          | succ u' =>
              have hu' : u' < p1.2.length := by simpa using hu
              obtain ⟨v, hv, h1, h2⟩ := hEO.2 u' hu'
              obtain ⟨idx, hidx⟩ := heq (v + 1) (Nat.succ_lt_succ hv)
              let b1r1 := B1 :: r1; let b2r2 := B2 :: r2
              have hv2 : v < b2r2.length := by
                dsimp only [b2r2]; simp only [List.length_cons] at hlen hv ⊢; omega
              have hidx' : b.HasLine idx (z3Eq (b1r1[v]'hv) (b2r2[v]'hv2)) := hidx
              have hc : b.HasLine idx (z3Eq (p1.2[u']'hu')
                  (p2.2[u']'(by rw [← hlen12.2.1]; exact hu'))) :=
                z3_hasLine_cast (congrArg₂ z3Eq h1.symm h2.symm) hidx'
              exact ⟨idx, hc⟩
      let sR := z3EmitBalCongr S hc k p1.1 p2.1 sL.out hR_len sL.maxF hlen12.1 hR_mlen hR1_b0 hR2_b0
        fun u hu => by
          obtain ⟨v, hv, h1, h2⟩ := hEO.1 u hu
          obtain ⟨idx, hidx⟩ := heq (v + 1) (Nat.succ_lt_succ hv)
          let b1r1 := B1 :: r1; let b2r2 := B2 :: r2
          have hv2 : v < b2r2.length := by
            dsimp only [b2r2]; simp only [List.length_cons] at hlen hv ⊢; omega
          have hidx' : b.HasLine idx (z3Eq (b1r1[v]'hv) (b2r2[v]'hv2)) := hidx
          exact ⟨idx, sL.mono _ _ (z3_hasLine_cast (congrArg₂ z3Eq h1.symm h2.symm) hidx')⟩
      let L1 := z3BalSum (A1 :: p1.2); let L2 := z3BalSum (A2 :: p2.2)
      let R1 := z3BalSum p1.1; let R2 := z3BalSum p2.1
      have hL2_mlen : (A2 :: p2.2).length ≤ Mlen := by
        simp only [List.length_cons, ← hlen12.2.1]; exact hL_mlen
      have hR2_mlen : p2.1.length ≤ Mlen := by rw [← hlen12.1]; exact hR_mlen
      have hL1_bp := hc.bal_le (A1 :: p1.2) hL_mlen hL1_b0
      have hL2_bp := hc.bal_le (A2 :: p2.2) hL2_mlen hL2_b0
      have hR1_bp := hc.bal_le p1.1 hR_mlen hR1_b0
      have hR2_bp := hc.bal_le p2.1 hR2_mlen hR2_b0
      have hL1_bσ := le_trans hL1_bp hc.bp_le_bσ; have hL2_bσ := le_trans hL2_bp hc.bp_le_bσ
      have hR1_bσ := le_trans hR1_bp hc.bp_le_bσ; have hR2_bσ := le_trans hR2_bp hc.bp_le_bσ
      have hAdd1_bσ : z3PairMax (z3Add L1 R1) ≤ Bσ := hc.add_le_bσ hL1_bp hR1_bp
      have hAdd2_bσ : z3PairMax (z3Add L2 R1) ≤ Bσ := hc.add_le_bσ hL2_bp hR1_bp
      have hAdd3_bσ : z3PairMax (z3Add L2 R2) ≤ Bσ := hc.add_le_bσ hL2_bp hR2_bp
      let sCg1 := z3EmitAddCongrL S hc sR.out sR.maxF L1 L2 R1 hL1_bσ hL2_bσ hR1_bσ
        (sL.out.lines.length - 1) (sR.mono _ _ sL.last)
      let sCg2 := z3EmitAddCongrR S hc sCg1.out sCg1.maxF L2 R1 R2 hL2_bσ hR1_bσ hR2_bσ
        (sR.out.lines.length - 1) (sCg1.mono _ _ sR.last)
      let sTr := z3EmitEqTrans S hc sCg2.out sCg2.maxF (z3Add L1 R1) (z3Add L2 R1) (z3Add L2 R2)
        hAdd1_bσ hAdd2_bσ hAdd3_bσ (sCg1.out.lines.length - 1) (sCg2.out.lines.length - 1)
        (sCg2.mono _ _ sCg1.last) sCg2.last
      have hsum : (A1 :: p1.2).length + p1.1.length = (A1 :: B1 :: r1).length := by
        simp only [List.length_cons] at hp1 ⊢; omega
      have hup : z3TreeBd (4 * (S.L + 6)) (A1 :: p1.2).length +
          z3TreeBd (4 * (S.L + 6)) p1.1.length + ((S.L + 1) + (S.L + 1) + (S.L + 2)) ≤
          z3TreeBd (4 * (S.L + 6)) (A1 :: B1 :: r1).length := by
        rw [← hsum]
        exact z3TreeBd_split (by simp : 1 ≤ (A1 :: p1.2).length)
          (by simp only [List.length_cons] at hp1; omega : 1 ≤ p1.1.length) (by omega)
      have hup' : z3TreeBd (4 * (S.L + 6)) (A1 :: p1.2).length +
          z3TreeBd (4 * (S.L + 6)) p1.1.length + (S.L + 1) + (S.L + 1) + (S.L + 2) ≤
          z3TreeBd (4 * (S.L + 6)) (A1 :: B1 :: r1).length := by linarith only [hup]
      { out := sTr.out
        lt := Nat.lt_trans sL.lt (Nat.lt_trans sR.lt (Nat.lt_trans sCg1.lt (Nat.lt_trans sCg2.lt sTr.lt)))
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step sL.up sR.up le_rfl) sCg1.up le_rfl)
          sCg2.up le_rfl) sTr.up (Nat.add_le_add_left hup' _)
        maxF := sTr.maxF
        mono := fun i χ hi => sTr.mono i χ (sCg2.mono i χ (sCg1.mono i χ (sR.mono i χ (sL.mono i χ hi))))
        last := by
          have e1 : z3BalSum (A1 :: B1 :: r1) = z3Add L1 R1 := by rw [z3BalSum]
          have e2 : z3BalSum (A2 :: B2 :: r2) = z3Add L2 R2 := by rw [z3BalSum]
          rw [e1, e2]; exact sTr.last }

/-- Emit a Frege proof evaluating `z3BalSum (ts.map z3Const)` to `z3Const ts.sum`. -/
noncomputable def z3EmitBalConstEval (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (fuel : Nat) (ts : List (ZMod 3)) (b : EFBuilder hyps extDefs),
      ts.length ≤ fuel → ts.length ≤ Mlen → z2_efMaxForm b Bline →
      Z2StepOut b (z3TreeBd (6 * (S.L + 6)) ts.length) Bline
        (z3Eq (z3BalSum (ts.map z3Const)) (z3Const ts.sum))
  | _, [], b, _, _, hb =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by have : z3PairMax z = 1 := rfl; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by rw [List.length_nil, z3TreeBd_zero]; omega)
        (by simp only [List.map_nil, List.sum_nil, z3_const_zero]; rw [z3BalSum]; rfl)
  | _, [t], b, _, _, hb =>
      have ht : z3PairMax (z3Const (N := N + m) t) ≤ Bσ := le_trans (Z3Ctx.const_le_bp t) hc.bp_le_bσ
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 (z3Const t).1 (z3Const t).2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd ht) hb le_rfl hc.mσ)
        (by rw [List.length_singleton, z3TreeBd_one]; omega)
        (by simp only [List.map_singleton, List.sum_singleton]; rw [z3BalSum]; rfl)
  | 0, _ :: _ :: _, _, hk, _, _ => absurd hk (by simp)
  | k + 1, t1 :: t2 :: rest, b, hk, hMlen, hb =>
      let p := z2_evensOdds (t2 :: rest)
      have hp : p.1.length + p.2.length = (t2 :: rest).length ∧
          p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1 := z3_evensOdds_length _
      have hL_len : (t1 :: p.2).length ≤ k := by simp only [List.length_cons] at hk hp ⊢; omega
      have hR_len : p.1.length ≤ k := by simp only [List.length_cons] at hk hp; omega
      have hL_m : (t1 :: p.2).length ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      have hR_m : p.1.length ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      let sL := z3EmitBalConstEval S hc k (t1 :: p.2) b hL_len hL_m hb
      let sR := z3EmitBalConstEval S hc k p.1 sL.out hR_len hR_m sL.maxF
      let s1 := (t1 :: p.2).sum; let s2 := p.1.sum
      let L := z3BalSum ((t1 :: p.2).map z3Const); let R := z3BalSum (p.1.map z3Const)
      have hc0 : ∀ l : List (ZMod 3), ∀ P ∈ l.map (z3Const (N := N + m)), z3PairMax P ≤ B0 := fun l P hP => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hP; exact le_trans (z3Const_max_le u) hc.b0_ge3
      have hL_bp : z3PairMax L ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        hc.bal_le ((t1 :: p.2).map z3Const) (by rw [List.length_map]; exact hL_m) (hc0 _)
      have hR_bp : z3PairMax R ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
        hc.bal_le (p.1.map z3Const) (by rw [List.length_map]; exact hR_m) (hc0 _)
      have hL_bσ := le_trans hL_bp hc.bp_le_bσ; have hR_bσ := le_trans hR_bp hc.bp_le_bσ
      have hs1_bσ : z3PairMax (z3Const (N := N + m) s1) ≤ Bσ := le_trans (Z3Ctx.const_le_bp s1) hc.bp_le_bσ
      have hs2_bσ : z3PairMax (z3Const (N := N + m) s2) ≤ Bσ := le_trans (Z3Ctx.const_le_bp s2) hc.bp_le_bσ
      have hs12_bσ : z3PairMax (z3Const (N := N + m) (s1 + s2)) ≤ Bσ :=
        le_trans (Z3Ctx.const_le_bp (s1 + s2)) hc.bp_le_bσ
      let sCg1 := z3EmitAddCongrL S hc sR.out sR.maxF L (z3Const s1) R hL_bσ hs1_bσ hR_bσ
        (sL.out.lines.length - 1) (sR.mono _ _ sL.last)
      let sCg2 := z3EmitAddCongrR S hc sCg1.out sCg1.maxF (z3Const s1) R (z3Const s2) hs1_bσ hR_bσ hs2_bσ
        (sR.out.lines.length - 1) (sCg1.mono _ _ sR.last)
      let sTr1 := z3EmitEqTrans S hc sCg2.out sCg2.maxF (z3Add L R) (z3Add (z3Const s1) R)
        (z3Add (z3Const s1) (z3Const s2)) (hc.add_le_bσ hL_bp hR_bp)
        (hc.add_le_bσ (Z3Ctx.const_le_bp s1) hR_bp)
        (hc.add_le_bσ (Z3Ctx.const_le_bp s1) (Z3Ctx.const_le_bp s2))
        (sCg1.out.lines.length - 1) (sCg2.out.lines.length - 1)
        (sCg2.mono _ _ sCg1.last) sCg2.last
      let sCA := z2StepCast (z2StepSch sTr1.out (S.constAdd s1 s2) Fin.elim0
        (S.constAdd_bd s1 s2).1 (S.constAdd_bd s1 s2).2 (fun i => Fin.elim0 i) sTr1.maxF le_rfl hc.mσ)
        le_rfl (z3_subst_constAdd s1 s2)
      let sTr2 := z3EmitEqTrans S hc sCA.out sCA.maxF (z3Add L R)
        (z3Add (z3Const s1) (z3Const s2)) (z3Const (s1 + s2))
        (hc.add_le_bσ hL_bp hR_bp) (hc.add_le_bσ (Z3Ctx.const_le_bp s1) (Z3Ctx.const_le_bp s2)) hs12_bσ
        (sTr1.out.lines.length - 1) (sCA.out.lines.length - 1) (sCA.mono _ _ sTr1.last) sCA.last
      have hsum : (t1 :: p.2).length + p.1.length = (t1 :: t2 :: rest).length := by
        simp only [List.length_cons] at hp ⊢; omega
      have hup : z3TreeBd (6 * (S.L + 6)) (t1 :: p.2).length +
          z3TreeBd (6 * (S.L + 6)) p.1.length +
          ((S.L + 1) + (S.L + 1) + (S.L + 2) + S.L + (S.L + 2)) ≤
          z3TreeBd (6 * (S.L + 6)) (t1 :: t2 :: rest).length := by
        rw [← hsum]
        exact z3TreeBd_split (by simp : 1 ≤ (t1 :: p.2).length)
          (by simp only [List.length_cons] at hp; omega : 1 ≤ p.1.length) (by omega)
      have hup' : z3TreeBd (6 * (S.L + 6)) (t1 :: p.2).length +
          z3TreeBd (6 * (S.L + 6)) p.1.length + (S.L + 1) + (S.L + 1) + (S.L + 2) + S.L + (S.L + 2) ≤
          z3TreeBd (6 * (S.L + 6)) (t1 :: t2 :: rest).length := by
        linarith only [hup]
      { out := sTr2.out
        lt := Nat.lt_trans sL.lt (Nat.lt_trans sR.lt (Nat.lt_trans sCg1.lt
          (Nat.lt_trans sCg2.lt (Nat.lt_trans sTr1.lt (Nat.lt_trans sCA.lt sTr2.lt)))))
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step
          sL.up sR.up le_rfl) sCg1.up le_rfl) sCg2.up le_rfl) sTr1.up le_rfl) sCA.up le_rfl)
          sTr2.up (Nat.add_le_add_left hup' _)
        maxF := sTr2.maxF
        mono := fun i χ hi => sTr2.mono i χ (sCA.mono i χ (sTr1.mono i χ
          (sCg2.mono i χ (sCg1.mono i χ (sR.mono i χ (sL.mono i χ hi))))))
        last := by
          have haux : ∀ (l : List (ZMod 3)),
              (z2_evensOdds (l.map (z3Const (N := N + m)))).1 = (z2_evensOdds l).1.map z3Const ∧
              (z2_evensOdds (l.map (z3Const (N := N + m)))).2 = (z2_evensOdds l).2.map z3Const := by
            intro l; induction l with
            | nil => exact ⟨rfl, rfl⟩
            | cons u us ih =>
                rw [List.map_cons, z2_evensOdds, z2_evensOdds]
                exact ⟨congrArg (z3Const u :: ·) ih.2, ih.1⟩
          have hm := haux (t2 :: rest)
          have heq1 : z3BalSum ((t1 :: t2 :: rest).map (z3Const (N := N + m))) = z3Add L R := by
            simp only [List.map_cons] at hm ⊢
            rw [z3BalSum]; dsimp only [L, R]; rw [hm.1, hm.2]; rfl
          have heq2 : s1 + s2 = (t1 :: t2 :: rest).sum := by
            have := z3_evensOdds_sum_zmod3 id t1 t2 rest
            simpa only [List.map_id] using this
          exact z3_hasLine_cast (by rw [heq1, ← heq2]) sTr2.last }

private theorem z3_evensOdds_map {α β : Type} (f : α → β) :
    ∀ l : List α,
      (z2_evensOdds (l.map f)).1 = (z2_evensOdds l).1.map f ∧
      (z2_evensOdds (l.map f)).2 = (z2_evensOdds l).2.map f
  | [] => ⟨rfl, rfl⟩
  | x :: xs => by
      have ih := z3_evensOdds_map f xs
      rw [List.map_cons, z2_evensOdds, z2_evensOdds]
      exact ⟨congrArg (f x :: ·) ih.2, ih.1⟩

/-- Emit a Frege proof distributing `z3Neg` across a balanced `z3BalSum`. -/
noncomputable def z3EmitMapNeg (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (fuel : Nat) (xs : List (Z3Pair (N + m))) (b : EFBuilder hyps extDefs),
      xs.length ≤ fuel → xs.length ≤ Mlen → z2_efMaxForm b Bline →
      (∀ P ∈ xs, z3PairMax P ≤ B0) → (∀ P ∈ xs, ∃ idx, b.HasLine idx (z3Valid P)) →
      Z2StepOut b (10 * (xs.length ^ 2 + 1) * (S.L + 6)) Bline
        (z3Eq (z3Neg (z3BalSum xs)) (z3BalSum (xs.map z3Neg)))
  | _, [], b, _, _, hb, _, _ =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by have : z3PairMax z = 1 := rfl; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by simp only [List.length_nil, Nat.zero_pow (by decide : 0 < 2)]; omega)
        (by rw [List.map_nil, z3BalSum]; rfl)
  | _, [A], b, _, _, hb, hA0, _ =>
      have hA_bσ : z3PairMax (z3Neg A) ≤ Bσ := hc.neg_le_bσ (le_trans (hA0 A List.mem_cons_self) Z3Ctx.b0_le_bp)
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 A.2 A.1) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hA_bσ) hb le_rfl hc.mσ)
        (by simp only [List.length_singleton, Nat.one_pow]; omega)
        (by simp only [List.map_singleton]; rw [z3BalSum, z3BalSum]; rfl)
  | 0, _ :: _ :: _, _, hk, _, _, _, _ => absurd hk (by simp)
  | k + 1, A :: B0' :: rest, b, hk, hMlen, hb, hXs0, hval =>
      let p := z2_evensOdds (B0' :: rest)
      have hp : p.1.length + p.2.length = (B0' :: rest).length ∧
          p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1 := z3_evensOdds_length _
      have hm := z3_evensOdds_mem (B0' :: rest)
      have hL_len : (A :: p.2).length ≤ k := by simp only [List.length_cons] at hk hp ⊢; omega
      have hR_len : p.1.length ≤ k := by simp only [List.length_cons] at hk hp; omega
      have hL_m : (A :: p.2).length ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      have hR_m : p.1.length ≤ Mlen := by simp only [List.length_cons] at hMlen hp ⊢; omega
      have hL_b0 : ∀ P ∈ A :: p.2, z3PairMax P ≤ B0 := fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hXs0 A List.mem_cons_self)
          fun h => hXs0 P (List.mem_cons_of_mem _ (hm.2 P h))
      have hR_b0 : ∀ P ∈ p.1, z3PairMax P ≤ B0 := fun P hP => hXs0 P (List.mem_cons_of_mem _ (hm.1 P hP))
      let sVL := z3EmitBalValid S hc k (A :: p.2) b hL_len hb hL_m hL_b0 fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => h ▸ hval A List.mem_cons_self)
          fun h => hval P (List.mem_cons_of_mem _ (hm.2 P h))
      let sVR := z3EmitBalValid S hc k p.1 sVL.out hR_len sVL.maxF hR_m hR_b0 fun P hP =>
        let w := hval P (List.mem_cons_of_mem _ (hm.1 P hP))
        ⟨Classical.choose w, sVL.mono _ _ (Classical.choose_spec w)⟩
      let sL := z3EmitMapNeg S hc k (A :: p.2) sVR.out hL_len hL_m sVR.maxF hL_b0 fun P hP =>
        (List.mem_cons.mp hP).elim (fun h => let w := hval A List.mem_cons_self; ⟨Classical.choose w,
            sVR.mono _ _ (sVL.mono _ _ (by rw [h]; exact Classical.choose_spec w))⟩)
          fun h => let w := hval P (List.mem_cons_of_mem _ (hm.2 P h)); ⟨Classical.choose w,
            sVR.mono _ _ (sVL.mono _ _ (Classical.choose_spec w))⟩
      let sR := z3EmitMapNeg S hc k p.1 sL.out hR_len hR_m sL.maxF hR_b0 fun P hP =>
        let w := hval P (List.mem_cons_of_mem _ (hm.1 P hP)); ⟨Classical.choose w,
          sL.mono _ _ (sVR.mono _ _ (sVL.mono _ _ (Classical.choose_spec w)))⟩
      let L := z3BalSum (A :: p.2); let R := z3BalSum p.1
      let NL := z3BalSum ((A :: p.2).map z3Neg); let NR := z3BalSum (p.1.map z3Neg)
      have hL_bp := hc.bal_le (A :: p.2) hL_m hL_b0; have hR_bp := hc.bal_le p.1 hR_m hR_b0
      have hNL_bp : z3PairMax NL ≤ (B0 + 40) * (Mlen ^ 4 + 1) := hc.bal_le ((A :: p.2).map z3Neg)
        (by rw [List.length_map]; exact hL_m) fun P hP => by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP; rw [z3_pairMax_comm]; exact hL_b0 Q hQ
      have hNR_bp : z3PairMax NR ≤ (B0 + 40) * (Mlen ^ 4 + 1) := hc.bal_le (p.1.map z3Neg)
        (by rw [List.length_map]; exact hR_m) fun P hP => by
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP; rw [z3_pairMax_comm]; exact hR_b0 Q hQ
      have hL_bσ := le_trans hL_bp hc.bp_le_bσ; have hR_bσ := le_trans hR_bp hc.bp_le_bσ
      have hNL_bσ := le_trans hNL_bp hc.bp_le_bσ; have hNR_bσ := le_trans hNR_bp hc.bp_le_bσ
      let sNA := z2StepMP2 sR.out S.negAdd (z3_sigma4 L.1 L.2 R.1 R.2)
        (sVL.out.lines.length - 1) (sVR.out.lines.length - 1)
        (sR.mono _ _ (sL.mono _ _ (sVR.mono _ _ sVL.last))) (sR.mono _ _ (sL.mono _ _ sVR.last))
        S.negAdd_bd.1 S.negAdd_bd.2 (z3_sigma4_pair hL_bσ hR_bσ) sR.maxF le_rfl hc.mσ
      let sC1 := z3EmitAddCongrL S hc sNA.out sNA.maxF (z3Neg L) NL (z3Neg R)
        (hc.neg_le_bσ hL_bp) hNL_bσ (hc.neg_le_bσ hR_bp)
        (sL.out.lines.length - 1) (sNA.mono _ _ (sR.mono _ _ sL.last))
      let sC2 := z3EmitAddCongrR S hc sC1.out sC1.maxF NL (z3Neg R) NR
        hNL_bσ (hc.neg_le_bσ hR_bp) hNR_bσ
        (sR.out.lines.length - 1) (sC1.mono _ _ (sNA.mono _ _ sR.last))
      have hLR_bp : z3PairMax (z3Add L R) ≤ (B0 + 40) * (Mlen ^ 4 + 1) := by
        have h := hc.bal_le (A :: B0' :: rest) hMlen hXs0
        rwa [z3BalSum] at h
      let sT1 := z3EmitEqTrans S hc sC2.out sC2.maxF (z3Neg (z3Add L R)) (z3Add (z3Neg L) (z3Neg R))
        (z3Add NL (z3Neg R)) (hc.neg_le_bσ hLR_bp)
        (hc.add_le_bσ (le_trans (by rw [z3_pairMax_comm]; exact hL_bp) le_rfl)
          (by rw [z3_pairMax_comm]; exact hR_bp))
        (hc.add_le_bσ hNL_bp (by rw [z3_pairMax_comm]; exact hR_bp))
        (sNA.out.lines.length - 1) (sC1.out.lines.length - 1)
        (sC2.mono _ _ (sC1.mono _ _ sNA.last)) (sC2.mono _ _ sC1.last)
      let sT2 := z3EmitEqTrans S hc sT1.out sT1.maxF (z3Neg (z3Add L R)) (z3Add NL (z3Neg R)) (z3Add NL NR)
        (hc.neg_le_bσ hLR_bp)
        (hc.add_le_bσ hNL_bp (by rw [z3_pairMax_comm]; exact hR_bp)) (hc.add_le_bσ hNL_bp hNR_bp)
        (sT1.out.lines.length - 1) (sC2.out.lines.length - 1) sT1.last (sT1.mono _ _ sC2.last)
      have ha1 : 1 ≤ (A :: p.2).length := by simp
      have hb1 : 1 ≤ p.1.length := by simp only [List.length_cons] at hp; omega
      have hsum : (A :: p.2).length + p.1.length = (A :: B0' :: rest).length := by
        simp only [List.length_cons] at hp ⊢; omega
      have hup : z3TreeBd (S.L + 6) (A :: p.2).length + z3TreeBd (S.L + 6) p.1.length +
          10 * ((A :: p.2).length ^ 2 + 1) * (S.L + 6) +
          10 * (p.1.length ^ 2 + 1) * (S.L + 6) +
          (S.L + 2) + (S.L + 1) + (S.L + 1) + (S.L + 2) + (S.L + 2) ≤
          10 * ((A :: B0' :: rest).length ^ 2 + 1) * (S.L + 6) :=
        z3_mapNeg_arith ha1 hb1 hsum
      { out := sT2.out
        lt := Nat.lt_trans sVL.lt (Nat.lt_trans sVR.lt (Nat.lt_trans sL.lt (Nat.lt_trans sR.lt
          (Nat.lt_trans sNA.lt (Nat.lt_trans sC1.lt (Nat.lt_trans sC2.lt (Nat.lt_trans sT1.lt sT2.lt)))))))
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step
          (z3_up_step sVL.up sVR.up le_rfl) sL.up le_rfl) sR.up le_rfl) sNA.up le_rfl)
          sC1.up le_rfl) sC2.up le_rfl) sT1.up le_rfl) sT2.up (Nat.add_le_add_left hup _)
        maxF := sT2.maxF
        mono := fun i χ hi => sT2.mono i χ (sT1.mono i χ (sC2.mono i χ (sC1.mono i χ
          (sNA.mono i χ (sR.mono i χ (sL.mono i χ (sVR.mono i χ (sVL.mono i χ hi))))))))
        last := by
          have e1 : z3BalSum (A :: B0' :: rest) = z3Add L R := by rw [z3BalSum]
          have e2 : z3BalSum ((A :: B0' :: rest).map z3Neg) = z3Add NL NR := by
            have hm := z3_evensOdds_map (z3Neg (N := N + m)) (B0' :: rest)
            simp only [List.map_cons] at hm ⊢
            rw [z3BalSum]; dsimp only [NL, NR]; rw [hm.1, hm.2]; rfl
          rw [e1, e2]; exact sT2.last }

/-- Balanced list-flattening helper matching `z3EmitFlatten`. -/
def z3BalFlatten {α : Type} (blocks : List (List α)) : List α :=
  match blocks with
  | [] => []
  | [xs] => xs
  | xs :: ys :: rest =>
      let p := z2_evensOdds (ys :: rest)
      z3BalFlatten (xs :: p.2) ++ z3BalFlatten p.1
termination_by blocks.length
decreasing_by
  all_goals
    have h := z3_evensOdds_length (ys :: rest)
    simp only [List.length_cons] at h ⊢; omega

/-- `z3BalFlatten blocks` is a permutation of `blocks.flatten`. -/
theorem z3BalFlatten_perm {α : Type} :
    ∀ (k : Nat) (blocks : List (List α)), blocks.length ≤ k →
      (z3BalFlatten blocks).Perm blocks.flatten
  | _, [], _ => by simp [z3BalFlatten]
  | _, [xs], _ => by simp [z3BalFlatten]
  | 0, _ :: _ :: _, hk => absurd hk (by simp)
  | k + 1, xs :: ys :: rest, hk => by
      let p := z2_evensOdds (ys :: rest); have hp := z3_evensOdds_length (ys :: rest)
      have hp_perm := z3_evensOdds_perm (ys :: rest)
      have hL : (xs :: p.2).length ≤ k := by
        dsimp only [p] at *; simp only [List.length_cons] at hk hp ⊢; omega
      have hR : p.1.length ≤ k := by
        dsimp only [p] at *; simp only [List.length_cons] at hk hp; omega
      have ihL := z3BalFlatten_perm k (xs :: p.2) hL
      have ihR := z3BalFlatten_perm k p.1 hR
      have heq : z3BalFlatten (xs :: ys :: rest) = z3BalFlatten (xs :: p.2) ++ z3BalFlatten p.1 := by
        rw [z3BalFlatten]
      rw [heq]
      refine (ihL.append ihR).trans ?_
      simp only [List.flatten_cons, List.append_assoc]
      refine List.Perm.append_left xs ?_
      have hfp : (p.2 ++ p.1).flatten.Perm (ys :: rest).flatten :=
        List.Perm.flatten (List.perm_append_comm.trans hp_perm)
      simpa only [List.flatten_append, List.flatten_cons] using hfp

/-- Emit a Frege proof equating `z3BalSum (blocks.map z3BalSum)` with `z3BalSum (z3BalFlatten blocks)`. -/
noncomputable def z3EmitFlatten (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (fuel : Nat) (blocks : List (List (Z3Pair (N + m)))) (b : EFBuilder hyps extDefs),
      blocks.length ≤ fuel → z2_efMaxForm b Bline →
      blocks.length ≤ Mlen → blocks.flatten.length ≤ Mlen →
      (∀ xs ∈ blocks, ∀ P ∈ xs, z3PairMax P ≤ B0) →
      (∀ xs ∈ blocks, z3PairMax (z3BalSum xs) ≤ B0) →
      (∀ xs ∈ blocks, ∀ P ∈ xs, ∃ idx, b.HasLine idx (z3Valid P)) →
      Z2StepOut b (z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) blocks.length) Bline
        (z3Eq (z3BalSum (blocks.map z3BalSum)) (z3BalSum (z3BalFlatten blocks)))
  | _, [], b, _, hb, _, _, _, _, _ =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by have : z3PairMax z = 1 := rfl; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by rw [List.length_nil, z3TreeBd_zero]
            have : S.L ≤ 10 * (S.L + 6) := by omega
            exact le_trans this (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))))
        (by rw [List.map_nil, z3BalFlatten, z3BalSum]; rfl)
  | _, [xs], b, _, hb, _, _, _, hBs, _ =>
      have hxs : z3PairMax (z3BalSum xs) ≤ Bσ :=
        le_trans (hBs xs List.mem_cons_self) (le_trans Z3Ctx.b0_le_bp hc.bp_le_bσ)
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 (z3BalSum xs).1 (z3BalSum xs).2) S.eqRefl_bd.1
        S.eqRefl_bd.2 (z3_sigma2_bd hxs) hb le_rfl hc.mσ)
        (by rw [List.length_singleton, z3TreeBd_one]
            have : S.L ≤ 10 * (S.L + 6) := by omega
            exact le_trans this (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))))
        (by simp only [List.map_singleton, z3BalFlatten]; rw [z3BalSum]; rfl)
  | 0, _ :: _ :: _, _, hk, _, _, _, _, _, _ => absurd hk (by simp)
  | k + 1, xs :: ys :: rest, b, hk, hb, hBM, hMlen, hB0, hBs, hval =>
      let p := z2_evensOdds (ys :: rest)
      have hp : p.1.length + p.2.length = (ys :: rest).length ∧
          p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1 := z3_evensOdds_length _
      have hm := z3_evensOdds_mem (ys :: rest)
      have hL_len : (xs :: p.2).length ≤ k := by simp only [List.length_cons] at hk hp ⊢; omega
      have hR_len : p.1.length ≤ k := by simp only [List.length_cons] at hk hp; omega
      have hL_bm : (xs :: p.2).length ≤ Mlen := by simp only [List.length_cons] at hBM hp ⊢; omega
      have hR_bm : p.1.length ≤ Mlen := by simp only [List.length_cons] at hBM hp; omega
      have hfl_perm : (p.1 ++ p.2).flatten.Perm (ys :: rest).flatten :=
        List.Perm.flatten (z3_evensOdds_perm (ys :: rest))
      have hfl_sum : p.1.flatten.length + p.2.flatten.length = (ys :: rest).flatten.length := by
        rw [← List.length_append, ← List.flatten_append]; exact hfl_perm.length_eq
      have hL_fl : (xs :: p.2).flatten.length ≤ Mlen := by
        have := hfl_sum; simp only [List.flatten_cons, List.length_append] at this hMlen ⊢; omega
      have hR_fl : p.1.flatten.length ≤ Mlen := by
        have := hfl_sum; simp only [List.flatten_cons, List.length_append] at this hMlen; omega
      have hL_b0 : ∀ zs ∈ xs :: p.2, ∀ P ∈ zs, z3PairMax P ≤ B0 := fun zs hzs P hP =>
        (List.mem_cons.mp hzs).elim (fun h => hB0 xs List.mem_cons_self P (h ▸ hP))
          fun h => hB0 zs (List.mem_cons_of_mem _ (hm.2 zs h)) P hP
      have hR_b0 : ∀ zs ∈ p.1, ∀ P ∈ zs, z3PairMax P ≤ B0 := fun zs hzs P hP =>
        hB0 zs (List.mem_cons_of_mem _ (hm.1 zs hzs)) P hP
      have hL_bs : ∀ zs ∈ xs :: p.2, z3PairMax (z3BalSum zs) ≤ B0 := fun zs hzs =>
        (List.mem_cons.mp hzs).elim (fun h => h ▸ hBs xs List.mem_cons_self)
          fun h => hBs zs (List.mem_cons_of_mem _ (hm.2 zs h))
      have hR_bs : ∀ zs ∈ p.1, z3PairMax (z3BalSum zs) ≤ B0 := fun zs hzs =>
        hBs zs (List.mem_cons_of_mem _ (hm.1 zs hzs))
      let sL := z3EmitFlatten S hc k (xs :: p.2) b hL_len hb hL_bm hL_fl hL_b0 hL_bs
        fun zs hzs P hP => (List.mem_cons.mp hzs).elim
          (fun h => hval xs List.mem_cons_self P (h ▸ hP))
          fun h => hval zs (List.mem_cons_of_mem _ (hm.2 zs h)) P hP
      let sR := z3EmitFlatten S hc k p.1 sL.out hR_len sL.maxF hR_bm hR_fl hR_b0 hR_bs
        fun zs hzs P hP => let w := hval zs (List.mem_cons_of_mem _ (hm.1 zs hzs)) P hP
          ⟨Classical.choose w, sL.mono _ _ (Classical.choose_spec w)⟩
      let flL := z3BalFlatten (xs :: p.2); let flR := z3BalFlatten p.1
      have hpL := z3BalFlatten_perm (xs :: p.2).length (xs :: p.2) le_rfl
      have hpR := z3BalFlatten_perm p.1.length p.1 le_rfl
      have hflL_m : flL.length ≤ Mlen := by rw [hpL.length_eq]; exact hL_fl
      have hflR_m : flR.length ≤ Mlen := by rw [hpR.length_eq]; exact hR_fl
      have hflLR_m : flL.length + flR.length ≤ Mlen := by
        rw [hpL.length_eq, hpR.length_eq]
        have := hfl_sum; simp only [List.flatten_cons, List.length_append] at this hMlen ⊢; omega
      have hflL_b0 : ∀ P ∈ flL, z3PairMax P ≤ B0 := fun P hP => by
        obtain ⟨zs, hzs, hPzs⟩ := List.mem_flatten.mp (hpL.mem_iff.mp hP); exact hL_b0 zs hzs P hPzs
      have hflR_b0 : ∀ P ∈ flR, z3PairMax P ≤ B0 := fun P hP => by
        obtain ⟨zs, hzs, hPzs⟩ := List.mem_flatten.mp (hpR.mem_iff.mp hP); exact hR_b0 zs hzs P hPzs
      have hflL_val : ∀ P ∈ flL, ∃ idx, sR.out.HasLine idx (z3Valid P) := fun P hP => by
        obtain ⟨zs, hzs, hPzs⟩ := List.mem_flatten.mp (hpL.mem_iff.mp hP)
        have w := (List.mem_cons.mp hzs).elim (fun h => hval xs List.mem_cons_self P (h ▸ hPzs))
          (fun h => hval zs (List.mem_cons_of_mem _ (hm.2 zs h)) P hPzs)
        exact ⟨Classical.choose w, sR.mono _ _ (sL.mono _ _ (Classical.choose_spec w))⟩
      have hflR_val : ∀ P ∈ flR, ∃ idx, sR.out.HasLine idx (z3Valid P) := fun P hP => by
        obtain ⟨zs, hzs, hPzs⟩ := List.mem_flatten.mp (hpR.mem_iff.mp hP)
        have w := hval zs (List.mem_cons_of_mem _ (hm.1 zs hzs)) P hPzs
        exact ⟨Classical.choose w, sR.mono _ _ (sL.mono _ _ (Classical.choose_spec w))⟩
      let bL := z3BalSum ((xs :: p.2).map z3BalSum); let bR := z3BalSum (p.1.map z3BalSum)
      let fL := z3BalSum flL; let fR := z3BalSum flR
      have hbL_bp := hc.bal_le ((xs :: p.2).map z3BalSum) (by rw [List.length_map]; exact hL_bm)
        (fun Q hQ => by obtain ⟨zs, hzs, rfl⟩ := List.mem_map.mp hQ; exact hL_bs zs hzs)
      have hbR_bp := hc.bal_le (p.1.map z3BalSum) (by rw [List.length_map]; exact hR_bm)
        (fun Q hQ => by obtain ⟨zs, hzs, rfl⟩ := List.mem_map.mp hQ; exact hR_bs zs hzs)
      have hfL_bp := hc.bal_le flL hflL_m hflL_b0
      have hfR_bp := hc.bal_le flR hflR_m hflR_b0
      have hbL_bσ := le_trans hbL_bp hc.bp_le_bσ; have hbR_bσ := le_trans hbR_bp hc.bp_le_bσ
      have hfL_bσ := le_trans hfL_bp hc.bp_le_bσ; have hfR_bσ := le_trans hfR_bp hc.bp_le_bσ
      have hfLR_bσ := hc.bal_le_bσ (flL ++ flR) (by rw [List.length_append]; exact hflLR_m)
        fun P hP => (List.mem_append.mp hP).elim (fun h => hflL_b0 P h) (fun h => hflR_b0 P h)
      let sCg1 := z3EmitAddCongrL S hc sR.out sR.maxF bL fL bR hbL_bσ hfL_bσ hbR_bσ
        (sL.out.lines.length - 1) (sR.mono _ _ sL.last)
      let sCg2 := z3EmitAddCongrR S hc sCg1.out sCg1.maxF fL bR fR hfL_bσ hbR_bσ hfR_bσ
        (sR.out.lines.length - 1) (sCg1.mono _ _ sR.last)
      let sApp := z3EmitAppend S hc flL flR sCg2.out sCg2.maxF hflLR_m hflL_b0 hflR_b0
        (fun P hP => let w := hflL_val P hP; ⟨Classical.choose w,
          sCg2.mono _ _ (sCg1.mono _ _ (Classical.choose_spec w))⟩)
        (fun P hP => let w := hflR_val P hP; ⟨Classical.choose w,
          sCg2.mono _ _ (sCg1.mono _ _ (Classical.choose_spec w))⟩)
      let sT1 := z3EmitEqTrans S hc sApp.out sApp.maxF (z3Add bL bR) (z3Add fL bR) (z3Add fL fR)
        (hc.add_le_bσ hbL_bp hbR_bp) (hc.add_le_bσ hfL_bp hbR_bp) (hc.add_le_bσ hfL_bp hfR_bp)
        (sCg1.out.lines.length - 1) (sCg2.out.lines.length - 1)
        (sApp.mono _ _ (sCg2.mono _ _ sCg1.last)) (sApp.mono _ _ sCg2.last)
      let sT2 := z3EmitEqTrans S hc sT1.out sT1.maxF (z3Add bL bR) (z3Add fL fR)
        (z3BalSum (flL ++ flR)) (hc.add_le_bσ hbL_bp hbR_bp) (hc.add_le_bσ hfL_bp hfR_bp)
        hfLR_bσ (sT1.out.lines.length - 1) (sApp.out.lines.length - 1) sT1.last (sT1.mono _ _ sApp.last)
      have hup : z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) (xs :: p.2).length +
          z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) p.1.length + (S.L + 1) + (S.L + 1) +
          (flL.length + 1) * ((12 * (flL.length + flR.length) + 1) * (10 * (S.L + 6))) +
          (S.L + 2) + (S.L + 2) ≤
          z3TreeBd (14 * (Mlen + 1) ^ 2 * (10 * (S.L + 6))) (xs :: ys :: rest).length := by
        have hsum : (xs :: p.2).length + p.1.length = (xs :: ys :: rest).length := by
          simp only [List.length_cons] at hp ⊢; omega
        rw [← hsum]
        exact z3_flatten_arith S.L_pos (by simp) (by simp only [List.length_cons] at hp; omega)
          hflL_m hflLR_m
      { out := sT2.out
        lt := Nat.lt_trans sL.lt (Nat.lt_trans sR.lt (Nat.lt_trans sCg1.lt
          (Nat.lt_trans sCg2.lt (Nat.lt_trans sApp.lt (Nat.lt_trans sT1.lt sT2.lt)))))
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step
          sL.up sR.up le_rfl) sCg1.up le_rfl) sCg2.up le_rfl) sApp.up le_rfl)
          sT1.up le_rfl) sT2.up (Nat.add_le_add_left hup _)
        maxF := sT2.maxF
        mono := fun i χ hi => sT2.mono i χ (sT1.mono i χ (sApp.mono i χ (sCg2.mono i χ
          (sCg1.mono i χ (sR.mono i χ (sL.mono i χ hi))))))
        last := by
          have e1 : z3BalSum ((xs :: ys :: rest).map z3BalSum) = z3Add bL bR := by
            have hmp := z3_evensOdds_map (z3BalSum (N := N + m)) (ys :: rest)
            simp only [List.map_cons]; rw [z3BalSum]; dsimp only [bL, bR]
            rw [← List.map_cons, hmp.1, hmp.2]; rfl
          have e2 : z3BalFlatten (xs :: ys :: rest) = flL ++ flR := by rw [z3BalFlatten]
          rw [e1, e2]; exact sT2.last }

private noncomputable def z3EmitCancelPrefix (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (hd tl : List (Z3Pair (N + m)))
    (b : EFBuilder hyps extDefs) (hb : z2_efMaxForm b Bline)
    (hLen : hd.length + tl.length ≤ Mlen) (hHd0 : ∀ P ∈ hd, z3PairMax P ≤ B0)
    (hTl0 : ∀ P ∈ tl, z3PairMax P ≤ B0) (hValHd : ∀ P ∈ hd, ∃ idx, b.HasLine idx (z3Valid P))
    (hValTl : ∀ P ∈ tl, ∃ idx, b.HasLine idx (z3Valid P)) (iHd iTl : Nat)
    (hEqHd : b.HasLine iHd (z3Eq (z3BalSum hd) (.falsum, .falsum)))
    (hEqTl : b.HasLine iTl (z3Eq (z3BalSum tl) (.falsum, .falsum))) :
    Z2StepOut b ((hd.length + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6)))) Bline
      (z3Eq (z3BalSum (hd ++ tl)) (.falsum, .falsum)) :=
  let z : Z3Pair (N + m) := (.falsum, .falsum)
  have hz_bp : z3PairMax z ≤ (B0 + 40) * (Mlen ^ 4 + 1) := by
    have : z3PairMax z = 1 := rfl; have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen)
    have := hc.b0_ge3; omega
  have hHd_bp := hc.bal_le hd (Nat.le_of_add_right_le hLen) hHd0
  have hTl_bp := hc.bal_le tl (Nat.le_of_add_left_le hLen) hTl0
  have hAll_bp := hc.bal_le (hd ++ tl) (by rw [List.length_append]; exact hLen)
    fun P hP => (List.mem_append.mp hP).elim (fun h => hHd0 P h) (fun h => hTl0 P h)
  have hz_bσ := le_trans hz_bp hc.bp_le_bσ; have hHd_bσ := le_trans hHd_bp hc.bp_le_bσ
  have hTl_bσ := le_trans hTl_bp hc.bp_le_bσ; have hAll_bσ := le_trans hAll_bp hc.bp_le_bσ
  let sApp := z3EmitAppend S hc hd tl b hb hLen hHd0 hTl0 hValHd hValTl
  let sAppS := z3EmitEqSymm S hc sApp.out sApp.maxF (z3Add (z3BalSum hd) (z3BalSum tl))
    (z3BalSum (hd ++ tl)) (hc.add_le_bσ hHd_bp hTl_bp) hAll_bσ (sApp.out.lines.length - 1) sApp.last
  let sCgL := z3EmitAddCongrL S hc sAppS.out sAppS.maxF (z3BalSum hd) z (z3BalSum tl)
    hHd_bσ hz_bσ hTl_bσ iHd (sAppS.mono _ _ (sApp.mono _ _ hEqHd))
  let sVtl := z3EmitBalValid S hc tl.length tl sCgL.out le_rfl sCgL.maxF (by omega) hTl0
    fun P hP => let w := hValTl P hP
      ⟨Classical.choose w, sCgL.mono _ _ (sAppS.mono _ _ (sApp.mono _ _ (Classical.choose_spec w)))⟩
  let sZL := z2StepMP1 sVtl.out S.addZeroL (z3_sigma2 (z3BalSum tl).1 (z3BalSum tl).2)
    (sVtl.out.lines.length - 1) sVtl.last S.addZeroL_bd.1 S.addZeroL_bd.2
    (z3_sigma2_bd hTl_bσ) sVtl.maxF le_rfl hc.mσ
  let sT1 := z3EmitEqTrans S hc sZL.out sZL.maxF (z3BalSum (hd ++ tl))
    (z3Add (z3BalSum hd) (z3BalSum tl)) (z3Add z (z3BalSum tl))
    hAll_bσ (hc.add_le_bσ hHd_bp hTl_bp) (hc.add_le_bσ hz_bp hTl_bp)
    (sAppS.out.lines.length - 1) (sCgL.out.lines.length - 1)
    (sZL.mono _ _ (sVtl.mono _ _ (sCgL.mono _ _ sAppS.last))) (sZL.mono _ _ (sVtl.mono _ _ sCgL.last))
  let sT2 := z3EmitEqTrans S hc sT1.out sT1.maxF (z3BalSum (hd ++ tl))
    (z3Add z (z3BalSum tl)) (z3BalSum tl) hAll_bσ (hc.add_le_bσ hz_bp hTl_bp) hTl_bσ
    (sT1.out.lines.length - 1) (sZL.out.lines.length - 1) sT1.last (sT1.mono _ _ sZL.last)
  let sT3 := z3EmitEqTrans S hc sT2.out sT2.maxF (z3BalSum (hd ++ tl)) (z3BalSum tl) z
    hAll_bσ hTl_bσ hz_bσ (sT2.out.lines.length - 1) iTl sT2.last
    (sT2.mono _ _ (sT1.mono _ _ (sZL.mono _ _ (sVtl.mono _ _ (sCgL.mono _ _ (sAppS.mono _ _ (sApp.mono _ _ hEqTl)))))))
  have hup1 : (hd.length + 1) * ((12 * (hd.length + tl.length) + 1) * (10 * (S.L + 6))) ≤
      (hd.length + 1) * ((12 * Mlen + 1) * (10 * (S.L + 6))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have hup2 : z3TreeBd (S.L + 6) tl.length ≤ (2 * Mlen + 1) * (S.L + 6) := by
    dsimp only [z3TreeBd]; exact Nat.mul_le_mul_right _ (by omega)
  have hup3 : (2 * Mlen + 1) * (S.L + 6) + (S.L + 1) + (S.L + 1) + (S.L + 1) +
      (S.L + 2) + (S.L + 2) + (S.L + 2) ≤ (12 * Mlen + 1) * (10 * (S.L + 6)) := by
    have h1 : (2 * Mlen + 10) ≤ (12 * Mlen + 1) * 10 := by omega
    have h2 := Nat.mul_le_mul_right (S.L + 6) h1
    have h3 : (2 * Mlen + 10) * (S.L + 6) = (2 * Mlen + 1) * (S.L + 6) + 9 * (S.L + 6) := by ring
    have h4 : (12 * Mlen + 1) * 10 * (S.L + 6) = (12 * Mlen + 1) * (10 * (S.L + 6)) := by ring
    omega
  have hup4 : (hd.length + 1) * ((12 * Mlen + 1) * (10 * (S.L + 6))) +
      (12 * Mlen + 1) * (10 * (S.L + 6)) =
      (hd.length + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by ring
  have hup : (hd.length + 1) * ((12 * (hd.length + tl.length) + 1) * (10 * (S.L + 6))) +
      (S.L + 1) + (S.L + 1) + z3TreeBd (S.L + 6) tl.length +
      (S.L + 1) + (S.L + 2) + (S.L + 2) + (S.L + 2) ≤
      (hd.length + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by
    linarith only [hup1, hup2, hup3, hup4]
  { out := sT3.out
    lt := Nat.lt_trans sApp.lt (Nat.lt_trans sAppS.lt (Nat.lt_trans sCgL.lt (Nat.lt_trans sVtl.lt
      (Nat.lt_trans sZL.lt (Nat.lt_trans sT1.lt (Nat.lt_trans sT2.lt sT3.lt))))))
    up := z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step (z3_up_step
      sApp.up sAppS.up le_rfl) sCgL.up le_rfl) sVtl.up le_rfl) sZL.up le_rfl)
      sT1.up le_rfl) sT2.up le_rfl) sT3.up (Nat.add_le_add_left hup _)
    maxF := sT3.maxF
    mono := fun i χ hi => sT3.mono i χ (sT2.mono i χ (sT1.mono i χ (sZL.mono i χ
      (sVtl.mono i χ (sCgL.mono i χ (sAppS.mono i χ (sApp.mono i χ hi)))))))
    last := sT3.last }

private noncomputable def z3EmitZero (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} :
    ∀ (k : Nat) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → k ≤ Mlen →
      Z2StepOut b ((k + 1) * (4 * ((12 * Mlen + 1) * (10 * (S.L + 6))))) Bline
        (z3Eq (z3BalSum (List.replicate k ((.falsum, .falsum) : Z3Pair (N + m)))) (.falsum, .falsum))
  | 0, b, hb, _ =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by
        have : z3PairMax z = 1 := rfl
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by have := Nat.le_mul_of_pos_left (10 * (S.L + 6)) (by omega : 0 < 4 * (12 * Mlen + 1))
            have h1 : S.L ≤ 10 * (S.L + 6) := by omega
            have h2 : 4 * ((12 * Mlen + 1) * (10 * (S.L + 6))) =
                4 * (12 * Mlen + 1) * (10 * (S.L + 6)) := by ring
            omega) (by rw [List.replicate_zero, z3BalSum]; rfl)
  | k + 1, b, hb, hMlen =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz0 : z3PairMax z ≤ B0 := by have : z3PairMax z = 1 := rfl; have := hc.b0_ge3; omega
      have hzσ : z3PairMax z ≤ Bσ := le_trans hz0 (le_trans Z3Ctx.b0_le_bp hc.bp_le_bσ)
      let sRec := z3EmitZero S hc k b hb (by omega)
      let sVz := z2StepCast (z2StepSch sRec.out (S.constValid 0) Fin.elim0 (S.constValid_bd 0).1
        (S.constValid_bd 0).2 (fun i => Fin.elim0 i) sRec.maxF le_rfl hc.mσ)
        le_rfl (by rw [z3_subst_constValid, z3_const_zero])
      let sEq := z2StepSch sVz.out S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hzσ) sVz.maxF le_rfl hc.mσ
      let sCp := z3EmitCancelPrefix S hc [z] (List.replicate k z) sEq.out sEq.maxF
        (by rw [List.length_singleton, List.length_replicate]; omega)
        (fun P hP => by rw [List.mem_singleton.mp hP]; exact hz0)
        (fun P hP => by rw [(List.mem_replicate.mp hP).2]; exact hz0)
        (fun P hP => ⟨sVz.out.lines.length - 1, sEq.mono _ _ (by rw [List.mem_singleton.mp hP]; exact sVz.last)⟩)
        (fun P hP => ⟨sVz.out.lines.length - 1, sEq.mono _ _ (by rw [(List.mem_replicate.mp hP).2]; exact sVz.last)⟩)
        (sEq.out.lines.length - 1) (sRec.out.lines.length - 1)
        (z3_hasLine_cast (by rw [z3BalSum]; rfl) sEq.last) (sEq.mono _ _ (sVz.mono _ _ sRec.last))
      have hup : S.L + S.L + 3 * ((12 * Mlen + 1) * (10 * (S.L + 6))) ≤
          4 * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by
        have : S.L + S.L ≤ (12 * Mlen + 1) * (10 * (S.L + 6)) := by
          have := Nat.le_mul_of_pos_left (10 * (S.L + 6)) (by omega : 0 < 12 * Mlen + 1); omega
        omega
      have hup_all : (k + 1) * (4 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) + S.L + S.L +
          ((List.singleton z).length + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) ≤
          (k + 1 + 1) * (4 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) := by
        rw [show (List.singleton z).length = 1 from rfl]
        have hsucc : (k + 1 + 1) * (4 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) =
            (k + 1) * (4 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) +
              4 * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by ring
        linarith only [hup, hsucc]
      { out := sCp.out
        lt := Nat.lt_trans sRec.lt (Nat.lt_trans sVz.lt (Nat.lt_trans sEq.lt sCp.lt))
        up := z3_up_step (z3_up_step (z3_up_step sRec.up sVz.up le_rfl) sEq.up le_rfl)
          sCp.up (Nat.add_le_add_left hup_all _)
        maxF := sCp.maxF
        mono := fun i χ hi => sCp.mono i χ (sEq.mono i χ (sVz.mono i χ (sRec.mono i χ hi)))
        last := z3_hasLine_cast (by rw [List.replicate_succ, List.singleton_append]) sCp.last }

/-- Canonical list of `m` cancelling pairs `[P, z3Neg P, ...]`. -/
def z3PairsList {N : Nat} (P : Z3Pair N) : Nat → List (Z3Pair N)
  | 0 => []
  | m + 1 => P :: z3Neg P :: z3PairsList P m

/-- Length of `z3PairsList P m` equals `2 * m`. -/
theorem z3PairsList_length {N : Nat} (P : Z3Pair N) (m : Nat) :
    (z3PairsList P m).length = 2 * m := by
  induction m with | zero => rfl | succ m ih => simp [z3PairsList, ih]; omega

/-- Every entry in `z3PairsList P m` is `P` or `z3Neg P`. -/
theorem z3PairsList_mem {N : Nat} (P : Z3Pair N) :
    ∀ (m : Nat) {Q : Z3Pair N}, Q ∈ z3PairsList P m → Q = P ∨ Q = z3Neg P
  | 0, _, h => nomatch h
  | m + 1, _, h => by
      rcases List.mem_cons.mp h with rfl | h1
      · exact Or.inl rfl
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr rfl
        · exact z3PairsList_mem P m h2

/-- Emit a Frege proof cancelling `z3PairsList P k` to `(.falsum, .falsum)`. -/
noncomputable def z3EmitPairs (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (P : Z3Pair (N + m)) (hP0 : z3PairMax P ≤ B0) :
    ∀ (k : Nat) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → 2 * k ≤ Mlen → (∃ idx, b.HasLine idx (z3Valid P)) →
      Z2StepOut b ((k + 1) * (5 * ((12 * Mlen + 1) * (10 * (S.L + 6))))) Bline
        (z3Eq (z3BalSum (z3PairsList P k)) (.falsum, .falsum))
  | 0, b, hb, _, _ =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by
        have : z3PairMax z = 1 := rfl
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by have := Nat.le_mul_of_pos_left (10 * (S.L + 6)) (by omega : 0 < 5 * (12 * Mlen + 1))
            have h1 : S.L ≤ 10 * (S.L + 6) := by omega
            have h2 : 5 * ((12 * Mlen + 1) * (10 * (S.L + 6))) =
                5 * (12 * Mlen + 1) * (10 * (S.L + 6)) := by ring
            omega) (by rw [z3PairsList, z3BalSum]; rfl)
  | k + 1, b, hb, hMlen, hvP =>
      let NP := z3Neg P; let rest := z3PairsList P k
      have hNP0 : z3PairMax NP ≤ B0 := by rw [z3_pairMax_comm]; exact hP0
      have hP_bσ : z3PairMax P ≤ Bσ := le_trans hP0 (le_trans Z3Ctx.b0_le_bp hc.bp_le_bσ)
      let sRec := z3EmitPairs S hc P hP0 k b hb (by omega) hvP
      let iP := Classical.choose hvP
      let sVNP := z2StepMP1 sRec.out S.negValid (z3_sigma2 P.1 P.2) iP
        (sRec.mono _ _ (Classical.choose_spec hvP)) S.negValid_bd.1 S.negValid_bd.2
        (z3_sigma2_bd hP_bσ) sRec.maxF le_rfl hc.mσ
      let sNC := z2StepMP1 sVNP.out S.negCancel (z3_sigma2 P.1 P.2) iP
        (sVNP.mono _ _ (sRec.mono _ _ (Classical.choose_spec hvP))) S.negCancel_bd.1 S.negCancel_bd.2
        (z3_sigma2_bd hP_bσ) sVNP.maxF le_rfl hc.mσ
      have hHd : ∀ Q ∈ [P, NP], z3PairMax Q ≤ B0 := fun Q hQ => by
        rcases List.mem_cons.mp hQ with rfl | h1
        · exact hP0
        · rw [List.mem_singleton.mp h1]; exact hNP0
      have hTl : ∀ Q ∈ rest, z3PairMax Q ≤ B0 := fun Q hQ =>
        (z3PairsList_mem P k hQ).elim (fun h => h ▸ hP0) (fun h => h ▸ hNP0)
      have hv : ∀ {Q} (h : Q = P ∨ Q = NP), ∃ idx, sNC.out.HasLine idx (z3Valid Q)
        | _, Or.inl rfl => ⟨iP, sNC.mono _ _ (sVNP.mono _ _ (sRec.mono _ _ (Classical.choose_spec hvP)))⟩
        | _, Or.inr rfl => ⟨sVNP.out.lines.length - 1, sNC.mono _ _ sVNP.last⟩
      let sCp := z3EmitCancelPrefix S hc [P, NP] rest sNC.out sNC.maxF
        (by rw [show ([P, NP] : List (Z3Pair (N + m))).length = 2 from rfl,
              show rest.length = 2 * k from z3PairsList_length P k]; omega) hHd hTl
        (fun Q hQ => hv (by
          rcases List.mem_cons.mp hQ with rfl | h1
          · exact Or.inl rfl
          · exact Or.inr (List.mem_singleton.mp h1)))
        (fun Q hQ => hv (z3PairsList_mem P k hQ))
        (sNC.out.lines.length - 1) (sRec.out.lines.length - 1)
        (by rw [show z3BalSum [P, NP] = z3Add P NP by rw [z3BalSum]; simp [z2_evensOdds, z3BalSum]]
            exact sNC.last)
        (sNC.mono _ _ (sVNP.mono _ _ sRec.last))
      have hup : (S.L + 1) + (S.L + 1) + 4 * ((12 * Mlen + 1) * (10 * (S.L + 6))) ≤
          5 * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by
        have : (S.L + 1) + (S.L + 1) ≤ (12 * Mlen + 1) * (10 * (S.L + 6)) := by
          have := Nat.le_mul_of_pos_left (10 * (S.L + 6)) (by omega : 0 < 12 * Mlen + 1); omega
        omega
      have hup_all : (k + 1) * (5 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) +
          (S.L + 1) + (S.L + 1) + ([P, NP].length + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) ≤
          (k + 1 + 1) * (5 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) := by
        rw [show ([P, NP] : List (Z3Pair (N + m))).length = 2 from rfl]
        have hsucc : (k + 1 + 1) * (5 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) =
            (k + 1) * (5 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) +
              5 * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by ring
        linarith only [hup, hsucc]
      { out := sCp.out
        lt := Nat.lt_trans sRec.lt (Nat.lt_trans sVNP.lt (Nat.lt_trans sNC.lt sCp.lt))
        up := z3_up_step (z3_up_step (z3_up_step sRec.up sVNP.up le_rfl) sNC.up le_rfl)
          sCp.up (Nat.add_le_add_left hup_all _)
        maxF := sCp.maxF
        mono := fun i χ hi => sCp.mono i χ (sNC.mono i χ (sVNP.mono i χ (sRec.mono i χ hi)))
        last := sCp.last }

/-- Canonical list of `m` cancelling triples `[P, P, P, ...]`. -/
def z3TriplesList {N : Nat} (P : Z3Pair N) : Nat → List (Z3Pair N)
  | 0 => []
  | m + 1 => P :: P :: P :: z3TriplesList P m

/-- Length of `z3TriplesList P m` equals `3 * m`. -/
theorem z3TriplesList_length {N : Nat} (P : Z3Pair N) (m : Nat) :
    (z3TriplesList P m).length = 3 * m := by
  induction m with | zero => rfl | succ m ih => simp [z3TriplesList, ih]; omega

/-- Every entry in `z3TriplesList P m` equals `P`. -/
theorem z3TriplesList_mem {N : Nat} (P : Z3Pair N) :
    ∀ (m : Nat) {Q : Z3Pair N}, Q ∈ z3TriplesList P m → Q = P
  | 0, _, h => nomatch h
  | m + 1, _, h => by
      rcases List.mem_cons.mp h with rfl | h1
      · rfl
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rfl
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rfl
          · exact z3TriplesList_mem P m h3

/-- Emit a Frege proof cancelling `z3TriplesList P k` to `(.falsum, .falsum)`. -/
noncomputable def z3EmitTriples (S : Z3Schemas) {N m B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula N)}
    {extDefs : List (FregeFormula (N + m))} (P : Z3Pair (N + m)) (hP0 : z3PairMax P ≤ B0) :
    ∀ (k : Nat) (b : EFBuilder hyps extDefs),
      z2_efMaxForm b Bline → 3 * k ≤ Mlen → (∃ idx, b.HasLine idx (z3Valid P)) →
      Z2StepOut b ((k + 1) * (6 * ((12 * Mlen + 1) * (10 * (S.L + 6))))) Bline
        (z3Eq (z3BalSum (z3TriplesList P k)) (.falsum, .falsum))
  | 0, b, hb, _, _ =>
      let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz : z3PairMax z ≤ Bσ := by
        have : z3PairMax z = 1 := rfl
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      z2StepCast (z2StepSch b S.eqRefl (z3_sigma2 z.1 z.2) S.eqRefl_bd.1 S.eqRefl_bd.2
        (z3_sigma2_bd hz) hb le_rfl hc.mσ)
        (by have := Nat.le_mul_of_pos_left (10 * (S.L + 6)) (by omega : 0 < 6 * (12 * Mlen + 1))
            have h1 : S.L ≤ 10 * (S.L + 6) := by omega
            have h2 : 6 * ((12 * Mlen + 1) * (10 * (S.L + 6))) =
                6 * (12 * Mlen + 1) * (10 * (S.L + 6)) := by ring
            omega) (by rw [z3TriplesList, z3BalSum]; rfl)
  | k + 1, b, hb, hMlen, hvP =>
      let rest := z3TriplesList P k; let z : Z3Pair (N + m) := (.falsum, .falsum)
      have hz_bp : z3PairMax z ≤ (B0 + 40) * (Mlen ^ 4 + 1) := by
        have : z3PairMax z = 1 := rfl
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; omega
      have hP_bp : z3PairMax P ≤ (B0 + 40) * (Mlen ^ 4 + 1) := le_trans hP0 Z3Ctx.b0_le_bp
      have hP_bσ := le_trans hP_bp hc.bp_le_bσ
      let sRec := z3EmitTriples S hc P hP0 k b hb (by omega) hvP
      let iP := Classical.choose hvP
      have hiP : sRec.out.HasLine iP (z3Valid P) := sRec.mono _ _ (Classical.choose_spec hvP)
      let sAs := z2StepMP3 sRec.out S.addAssoc (z3_sigma6 P.1 P.2 P.1 P.2 P.1 P.2)
        iP iP iP hiP hiP hiP S.addAssoc_bd.1 S.addAssoc_bd.2 (z3_sigma6_pair hP_bσ hP_bσ hP_bσ)
        sRec.maxF le_rfl hc.mσ
      let sTC := z2StepMP1 sAs.out S.tripleCancel (z3_sigma2 P.1 P.2) iP (sAs.mono _ _ hiP)
        S.tripleCancel_bd.1 S.tripleCancel_bd.2 (z3_sigma2_bd hP_bσ) sAs.maxF le_rfl hc.mσ
      let sTr := z3EmitEqTrans S hc sTC.out sTC.maxF (z3Add (z3Add P P) P) (z3Add P (z3Add P P)) z
        (hc.addL_le_bσ hP_bp hP_bp hP_bp) (hc.addR_le_bσ hP_bp hP_bp hP_bp) (le_trans hz_bp hc.bp_le_bσ)
        (sAs.out.lines.length - 1) (sTC.out.lines.length - 1) (sTC.mono _ _ sAs.last) sTC.last
      let sCp := z3EmitCancelPrefix S hc [P, P, P] rest sTr.out sTr.maxF
        (by rw [show ([P, P, P] : List (Z3Pair (N + m))).length = 3 from rfl,
              show rest.length = 3 * k from z3TriplesList_length P k]; omega)
        (fun Q hQ => by
          rcases List.mem_cons.mp hQ with rfl | h1
          · exact hP0
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hP0
            · rw [List.mem_singleton.mp h2]; exact hP0)
        (fun Q hQ => (z3TriplesList_mem P k hQ) ▸ hP0)
        (fun Q hQ => ⟨iP, sTr.mono _ _ (sTC.mono _ _ (sAs.mono _ _ (by
          rcases List.mem_cons.mp hQ with rfl | h1; exact hiP
          rcases List.mem_cons.mp h1 with rfl | h2; exact hiP
          rw [List.mem_singleton.mp h2]; exact hiP)))⟩)
        (fun Q hQ => ⟨iP, sTr.mono _ _ (sTC.mono _ _ (sAs.mono _ _ ((z3TriplesList_mem P k hQ) ▸ hiP)))⟩)
        (sTr.out.lines.length - 1) (sRec.out.lines.length - 1)
        (by rw [show z3BalSum [P, P, P] = z3Add (z3Add P P) P by
              rw [z3BalSum]; simp [z2_evensOdds, z3BalSum]]
            exact sTr.last)
        (sTr.mono _ _ (sTC.mono _ _ (sAs.mono _ _ sRec.last)))
      have hup : (S.L + 3) + (S.L + 1) + (S.L + 2) + 5 * ((12 * Mlen + 1) * (10 * (S.L + 6))) ≤
          6 * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by
        have : (S.L + 3) + (S.L + 1) + (S.L + 2) ≤ (12 * Mlen + 1) * (10 * (S.L + 6)) := by
          have := Nat.le_mul_of_pos_left (10 * (S.L + 6)) (by omega : 0 < 12 * Mlen + 1); omega
        omega
      have hup_all : (k + 1) * (6 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) +
          (S.L + 3) + (S.L + 1) + (S.L + 2) +
          ([P, P, P].length + 2) * ((12 * Mlen + 1) * (10 * (S.L + 6))) ≤
          (k + 1 + 1) * (6 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) := by
        rw [show ([P, P, P] : List (Z3Pair (N + m))).length = 3 from rfl]
        have hsucc : (k + 1 + 1) * (6 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) =
            (k + 1) * (6 * ((12 * Mlen + 1) * (10 * (S.L + 6)))) +
              6 * ((12 * Mlen + 1) * (10 * (S.L + 6))) := by ring
        linarith only [hup, hsucc]
      { out := sCp.out
        lt := Nat.lt_trans sRec.lt (Nat.lt_trans sAs.lt (Nat.lt_trans sTC.lt (Nat.lt_trans sTr.lt sCp.lt)))
        up := z3_up_step (z3_up_step (z3_up_step (z3_up_step sRec.up sAs.up le_rfl)
          sTC.up le_rfl) sTr.up le_rfl) sCp.up (Nat.add_le_add_left hup_all _)
        maxF := sCp.maxF
        mono := fun i χ hi => sCp.mono i χ (sTr.mono i χ (sTC.mono i χ (sAs.mono i χ (sRec.mono i χ hi))))
        last := sCp.last }

private def z3_sigma3 {N : Nat} (a b c : FregeFormula N) : Fin 3 → FregeFormula N
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

private theorem z3_sigma3_bd {N : Nat} {a b c : FregeFormula N} {B : Nat}
    (ha : a.formSize ≤ B) (hb : b.formSize ≤ B) (hc : c.formSize ≤ B) :
    ∀ i : Fin 3, (z3_sigma3 a b c i).formSize ≤ B := fun i => by
  rcases i with ⟨i, hi⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> assumption

private theorem z3_subst_constOfH {K : Nat} (t : ZMod 3) (a u v : FregeFormula K) :
    substFormula (z3_sigma3 a u v)
        ((fregeAnd (fv 0) (z3H t (fv 1) (fv 2))).imp (z3Eq (fv 1, fv 2) (z3Const t))) =
      (fregeAnd a (z3H t u v)).imp (z3Eq (u, v) (z3Const t)) := by
  rcases z3_zmod3_cases t with rfl | rfl | rfl <;>
    simp only [z3H, z3Eq, z3Const, fregeIff, fregeAnd, fregeTop, FregeFormula.neg,
      substFormula, z3_sigma3, fv, Fin.isValue] <;>
    rfl

private theorem z3_subst_peel0 {K : Nat} (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C)
        ((z3Eq (fv 0, fv 1) (z3Const 0)).imp (((fv 0).neg.imp ((fv 1).neg.imp (fv 2))).imp (fv 2))) =
      (z3Eq (u, v) (z3Const 0)).imp ((u.neg.imp (v.neg.imp C)).imp C) := by
  simp only [z3Eq, z3Const, fregeIff, fregeAnd, fregeTop, FregeFormula.neg,
    substFormula, z3_sigma3, fv, Fin.isValue]; rfl

private theorem z3_subst_peel1 {K : Nat} (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C)
        ((z3Eq (fv 0, fv 1) (z3Const 1)).imp (((fv 0).neg.neg.imp (fv 2)).imp (fv 2))) =
      (z3Eq (u, v) (z3Const 1)).imp ((u.neg.neg.imp C).imp C) := by
  simp only [z3Eq, z3Const, fregeIff, fregeAnd, fregeTop, FregeFormula.neg,
    substFormula, z3_sigma3, fv, Fin.isValue]; rfl

private theorem z3_subst_peel2 {K : Nat} (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C)
        ((z3Eq (fv 0, fv 1) (z3Const 2)).imp (((fv 1).neg.neg.imp (fv 2)).imp (fv 2))) =
      (z3Eq (u, v) (z3Const 2)).imp ((v.neg.neg.imp C).imp C) := by
  simp only [z3Eq, z3Const, fregeIff, fregeAnd, fregeTop, FregeFormula.neg,
    substFormula, z3_sigma3, fv, Fin.isValue]; rfl

private theorem z3_efRun_mem_aux {N m : Nat} (extDefs : List (FregeFormula (N + m)))
    {φ : FregeFormula (N + m)} :
    ∀ (steps : List (EFStep N m)) (acc : List (FregeFormula (N + m))),
      φ ∈ acc → φ ∈ efRun extDefs acc steps
  | [], _, h => h
  | s :: rest, acc, h =>
      z3_efRun_mem_aux extDefs rest (acc ++ [s.formula extDefs acc])
        (List.mem_append_left _ h)

private noncomputable def z3GuardReplayLoop {N : Nat} {hyps₁ hyps₂ : List (FregeFormula N)}
    (A : FregeFormula (N + 0)) (Hbd Bmax Bline : Nat) (hHbd : 3 ≤ Hbd)
    (b0 : EFBuilder hyps₂ ([] : List (FregeFormula (N + 0))))
    (emitHyp : ∀ (b' : EFBuilder hyps₂ ([] : List (FregeFormula (N + 0)))),
      z2_efMaxForm b' Bline → (∀ i χ, b0.HasLine i χ → b'.HasLine i χ) →
      ∀ (φ : FregeFormula N), φ ∈ hyps₁ →
      Z2StepOut b' Hbd Bline (A.imp (liftFormula 0 φ))) :
    ∀ (steps : List (EFStep N 0)) (acc : List (FregeFormula (N + 0))),
      efStepsValid hyps₁ [] acc steps = true →
      (∀ ψ ∈ efRun ([] : List (FregeFormula (N + 0))) acc steps, ψ.formSize ≤ Bmax) →
      3 * A.formSize + 4 * Bmax + 10 ≤ Bline →
      ∀ (b : EFBuilder hyps₂ ([] : List (FregeFormula (N + 0)))), z2_efMaxForm b Bline →
      (∀ i χ, b0.HasLine i χ → b.HasLine i χ) →
      ∀ (lineMap : Nat → Nat), (∀ k (hk : k < acc.length), b.HasLine (lineMap k) (A.imp (acc[k]'hk))) →
      { p : EFBuilder hyps₂ ([] : List (FregeFormula (N + 0))) × (Nat → Nat) //
        b.lines.length ≤ p.1.lines.length ∧
        p.1.lines.length ≤ b.lines.length + steps.length * Hbd ∧
        z2_efMaxForm p.1 Bline ∧
        (∀ i χ, b.HasLine i χ → p.1.HasLine i χ) ∧
        (∀ k (hk : k < (efRun ([] : List (FregeFormula (N + 0))) acc steps).length),
          p.1.HasLine (p.2 k)
            (A.imp (GetElem.getElem (efRun ([] : List (FregeFormula (N + 0))) acc steps) k hk))) }
  | [], acc, _, _, _, b, hb, _, lineMap, hMap =>
      ⟨(b, lineMap), le_rfl, by simp, hb, fun _ _ hi => hi, hMap⟩
  | s :: rest, acc, hval, hBmax, hBl, b, hb, hMono, lineMap, hMap =>
      let ψ := s.formula [] acc
      have hval2 : s.isValid hyps₁ [] acc = true ∧
          efStepsValid hyps₁ [] (acc ++ [ψ]) rest = true := by
        simpa only [efStepsValid, Bool.and_eq_true] using hval
      have hψ_mem : ψ ∈ efRun ([] : List (FregeFormula (N + 0))) acc (s :: rest) :=
        z3_efRun_mem_aux [] rest (acc ++ [ψ]) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have hψ_sz : ψ.formSize ≤ Bmax := hBmax ψ hψ_mem
      have hpushAx : ∀ (sNew : EFStep N 0),
          sNew.isValid hyps₂ [] b.lines = true → sNew.formula [] b.lines = ψ →
          Z2StepOut b Hbd Bline (A.imp ψ) := fun sNew hNew hfNew =>
        let s1 := z2StepPushRaw b hb sNew hNew hfNew (by omega)
        let s2 := z2StepPushRaw s1.out s1.maxF (.axK ψ A) rfl rfl
          (by dsimp only [EFStep.formula]; simp only [FregeFormula.formSize]; omega)
        let s3 := z2StepMP s2.out s2.maxF (s1.out.lines.length - 1) (s2.out.lines.length - 1)
          (s2.mono _ _ s1.last) s2.last (by simp only [FregeFormula.formSize]; omega)
        { out := s3.out, lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt s3.lt),
          up := by have := s1.up; have := s2.up; have := s3.up; omega,
          maxF := s3.maxF,
          mono := fun i χ hi => s3.mono i χ (s2.mono i χ (s1.mono i χ hi)),
          last := s3.last }
      let stepOut : Z2StepOut b Hbd Bline (A.imp ψ) :=
        match hs : s with
        | .hyp φ =>
            have hmem : φ ∈ hyps₁ := of_decide_eq_true hval2.1
            have hψ_eq : ψ = liftFormula 0 φ := by dsimp only [ψ]; rw [hs]; rfl
            z2StepCast (emitHyp b hb hMono φ hmem) le_rfl (by rw [hψ_eq])
        | .axK α β =>
            have hψ_eq : ψ = α.imp (β.imp α) := by dsimp only [ψ]; rw [hs]; rfl
            hpushAx (.axK α β) rfl (by rw [hψ_eq]; rfl)
        | .axS α β γ =>
            have hψ_eq : ψ = (α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ)) := by
              dsimp only [ψ]; rw [hs]; rfl
            hpushAx (.axS α β γ) rfl (by rw [hψ_eq]; rfl)
        | .axDN α =>
            have hψ_eq : ψ = α.neg.neg.imp α := by dsimp only [ψ]; rw [hs]; rfl
            hpushAx (.axDN α) rfl (by rw [hψ_eq]; rfl)
        | .extFwd i => absurd (by
            have hv := hval2.1
            simp only [EFStep.isValid, List.length_nil, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.1) (Nat.not_lt_zero i)
        | .extBwd i => absurd (by
            have hv := hval2.1
            simp only [EFStep.isValid, List.length_nil, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.1) (Nat.not_lt_zero i)
        | .mp i j => by
            have hv := hval2.1
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hi : i < acc.length := hv.1.1
            have hj : j < acc.length := hv.1.2
            have hdi : acc.getD i .falsum = acc[i]'hi := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            have hdj_eq : acc[j]'hj = (acc[i]'hi).imp ψ := by
              have hv2 := hv.2
              have hdj : acc.getD j .falsum = acc[j]'hj := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              dsimp only [ψ]; rw [hs, EFStep.formula, hdj]; rw [hdj] at hv2
              cases hjf : acc[j]'hj with
              | var _ => rw [hjf] at hv2; cases hv2
              | falsum => rw [hjf] at hv2; cases hv2
              | imp α β => rw [hjf, hdi, decide_eq_true_eq] at hv2; rw [hv2]
            have hi_sz : (acc[i]'hi).formSize ≤ Bmax :=
              hBmax _ (z3_efRun_mem_aux [] (EFStep.mp i j :: rest) acc (List.getElem_mem hi))
            have hLi : b.HasLine (lineMap i) (A.imp (acc[i]'hi)) := hMap i hi
            have hLj : b.HasLine (lineMap j) (A.imp ((acc[i]'hi).imp ψ)) := by
              have h := hMap j hj; rwa [hdj_eq] at h
            let s1 := z2StepPushRaw b hb (.axS A (acc[i]'hi) ψ) rfl rfl
              (by dsimp only [EFStep.formula]; simp only [FregeFormula.formSize]; omega)
            let s2 := z2StepMP s1.out s1.maxF (lineMap j) (s1.out.lines.length - 1)
              (s1.mono _ _ hLj) s1.last (by simp only [FregeFormula.formSize]; omega)
            let s3 := z2StepMP s2.out s2.maxF (lineMap i) (s2.out.lines.length - 1)
              (s2.mono _ _ (s1.mono _ _ hLi)) s2.last (by simp only [FregeFormula.formSize]; omega)
            exact ({
              out := s3.out
              lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt s3.lt)
              up := by have := s1.up; have := s2.up; have := s3.up; omega
              maxF := s3.maxF
              mono := fun u χ hu => s3.mono u χ (s2.mono u χ (s1.mono u χ hu))
              last := s3.last } : Z2StepOut b Hbd Bline (A.imp ψ))
      let acc' := acc ++ [ψ]
      let lineMap' := fun k => if k = acc.length then stepOut.out.lines.length - 1 else lineMap k
      have hMap' : ∀ k (hk : k < acc'.length),
          stepOut.out.HasLine (lineMap' k) (A.imp (acc'[k]'hk)) := fun k hk => by
        by_cases hlt : k < acc.length
        · have hne : k ≠ acc.length := by omega
          simp only [acc', lineMap', hne, ↓reduceIte, List.getElem_append_left hlt]
          exact stepOut.mono _ _ (hMap k hlt)
        · simp only [acc', List.length_append, List.length_singleton] at hk
          have hkeq : k = acc.length := by omega
          subst hkeq
          simp only [acc', lineMap', ↓reduceIte, List.getElem_append_right (le_refl _),
            Nat.sub_self, List.getElem_cons_zero]
          exact stepOut.last
      let recRes := z3GuardReplayLoop A Hbd Bmax Bline hHbd b0 emitHyp rest acc' hval2.2
        (by simpa only [efRun] using hBmax) hBl stepOut.out stepOut.maxF
        (fun i χ hi => stepOut.mono i χ (hMono i χ hi)) lineMap' hMap'
      ⟨recRes.1,
        le_trans (le_of_lt stepOut.lt) recRes.2.1,
        by have h1 := stepOut.up; have h2 := recRes.2.2.1
           simp only [List.length_cons, Nat.succ_mul]; omega,
        recRes.2.2.2.1,
        fun i χ hi => recRes.2.2.2.2.1 i χ (stepOut.mono i χ hi),
        fun k hk => by
          have hr := recRes.2.2.2.2.2 k (by simpa only [efRun, acc', ψ] using hk)
          simpa only [efRun, acc', ψ] using hr⟩

private noncomputable def z3GuardReplay {N : Nat} {hyps₁ hyps₂ : List (FregeFormula N)}
    (bLeaf : EFBuilder hyps₁ ([] : List (FregeFormula (N + 0)))) (Bleaf : Nat)
    (hbLeaf : z2_efMaxForm bLeaf Bleaf) (hne : bLeaf.steps ≠ [])
    {goal : FregeFormula (N + 0)} (hlast : bLeaf.HasLine (bLeaf.lines.length - 1) goal)
    {Bline : Nat} (b : EFBuilder hyps₂ ([] : List (FregeFormula (N + 0)))) (hb : z2_efMaxForm b Bline)
    (A : FregeFormula (N + 0)) (Hbd : Nat) (hHbd : 3 ≤ Hbd)
    (hBl : 10 * A.formSize + 10 * Bleaf + 20 ≤ Bline)
    (emitHyp : ∀ (b' : EFBuilder hyps₂ ([] : List (FregeFormula (N + 0)))),
      z2_efMaxForm b' Bline → (∀ i χ, b.HasLine i χ → b'.HasLine i χ) →
      ∀ (φ : FregeFormula N), φ ∈ hyps₁ →
      Z2StepOut b' Hbd Bline (A.imp (liftFormula 0 φ))) :
    Z2StepOut b (bLeaf.steps.length * Hbd + 6) Bline (A.imp goal) :=
  have hBmax : ∀ ψ ∈ efRun ([] : List (FregeFormula (N + 0))) [] bLeaf.steps, ψ.formSize ≤ Bleaf :=
    fun ψ hψ => hbLeaf ψ (bLeaf.lines_eq.symm ▸ hψ)
  let loop := z3GuardReplayLoop A Hbd Bleaf Bline hHbd b emitHyp bLeaf.steps [] bLeaf.valid hBmax
    (by omega) b hb (fun _ _ hi => hi) (fun _ => 0) (fun _ hk => absurd hk (Nat.not_lt_zero _))
  have hlt : bLeaf.lines.length - 1 < (efRun ([] : List (FregeFormula (N + 0))) [] bLeaf.steps).length := by
    rw [← bLeaf.lines_eq, bLeaf.lines_length]
    exact Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne) zero_lt_one
  have heq : GetElem.getElem (efRun ([] : List (FregeFormula (N + 0))) [] bLeaf.steps)
      (bLeaf.lines.length - 1) hlt = goal := by
    have h : (efRun ([] : List (FregeFormula (N + 0))) [] bLeaf.steps).getD
        (bLeaf.lines.length - 1) .falsum = goal := by
      rw [← bLeaf.lines_eq]; exact hlast.2
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] using h
  have hl := loop.2.2.2.2.2 (bLeaf.lines.length - 1) hlt
  have hres : loop.1.1.HasLine (loop.1.2 (bLeaf.lines.length - 1)) (A.imp goal) := by
    rwa [heq] at hl
  have hgoal_le : goal.formSize ≤ Bleaf := hBmax goal (heq ▸ List.getElem_mem hlt)
  let sRep := z3StepRepeat loop.1.1 loop.2.2.2.1 (A.imp goal) (loop.1.2 (bLeaf.lines.length - 1)) hres
    (by simp only [FregeFormula.formSize]; omega)
  { out := sRep.out
    lt := Nat.lt_of_le_of_lt loop.2.1 sRep.lt
    up := by have := loop.2.2.1; have := sRep.up; omega
    maxF := sRep.maxF
    mono := fun i χ hi => sRep.mono i χ (loop.2.2.2.2.1 i χ hi)
    last := sRep.last }

private noncomputable def z3StepWeak {N : Nat} {hyps : List (FregeFormula N)}
    (b : EFBuilder hyps ([] : List (FregeFormula (N + 0)))) {Bline : Nat}
    (hb : z2_efMaxForm b Bline) (A ψ : FregeFormula (N + 0)) (i : Nat) (hi : b.HasLine i ψ)
    (hsz : 2 * ψ.formSize + A.formSize + 4 ≤ Bline) : Z2StepOut b 2 Bline (A.imp ψ) :=
  let s1 := z2StepAxK b hb ψ A (by simp only [FregeFormula.formSize]; omega)
  let s2 := z2StepMP s1.out s1.maxF i (s1.out.lines.length - 1) (s1.mono i _ hi) s1.last
    (by simp only [FregeFormula.formSize]; omega)
  { out := s2.out, lt := Nat.lt_trans s1.lt s2.lt,
    up := by have := s1.up; have := s2.up; omega,
    maxF := s2.maxF, mono := fun u χ hu => s2.mono u χ (s1.mono u χ hu), last := s2.last }

private noncomputable def z3EmitHypList {N : Nat} {hyps : List (FregeFormula N)} {B : Nat} :
    ∀ (hs : List (FregeFormula N)) (b : EFBuilder hyps ([] : List (FregeFormula (N + 0)))),
      z2_efMaxForm b B → (∀ φ ∈ hs, φ ∈ hyps) → (∀ φ ∈ hs, φ.formSize ≤ B) →
      { p : EFBuilder hyps ([] : List (FregeFormula (N + 0))) //
        p.lines.length ≤ b.lines.length + hs.length ∧ z2_efMaxForm p B ∧
        (∀ i χ, b.HasLine i χ → p.HasLine i χ) ∧
        (∀ φ ∈ hs, ∃ idx, p.HasLine idx (liftFormula 0 φ)) }
  | [], b, hb, _, _ => ⟨b, by simp, hb, fun _ _ h => h, fun _ h => nomatch h⟩
  | φ :: rest, b, hb, hmem, hsz =>
      let s1 := z2StepHyp b hb φ (hmem φ List.mem_cons_self)
        (by rw [z3_liftFormula_zero]; exact hsz φ List.mem_cons_self)
      let sRec := z3EmitHypList rest s1.out s1.maxF (fun ψ hψ => hmem ψ (List.mem_cons_of_mem _ hψ))
        (fun ψ hψ => hsz ψ (List.mem_cons_of_mem _ hψ))
      ⟨sRec.1, by have := s1.up; have := sRec.2.1; simp only [List.length_cons]; omega,
        sRec.2.2.1, fun i χ hi => sRec.2.2.2.1 i χ (s1.mono i χ hi),
        fun ψ hψ => (List.mem_cons.mp hψ).elim
          (fun h => ⟨s1.out.lines.length - 1, sRec.2.2.2.1 _ _ (h ▸ s1.last)⟩)
          (fun h => sRec.2.2.2.2 ψ h)⟩

private noncomputable def z3EmitColValid (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline)
    (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))))
    (hb : z2_efMaxForm b Bline) (j : Fin n) :
    Z2StepOut b (3 * S.L + 4) Bline (z3Valid (z3Col j)) :=
  have hn0 : n ≠ 0 := by omega
  have hcl_mem : mod3ExclClause j ∈ expanderMod3CNF n := by
    simp only [expanderMod3CNF, hn0, ↓reduceIte, mod3LinearSystemCNF]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have hhyp : clauseToFrege (mod3ExclClause j) ∈ (expanderMod3CNF n).map clauseToFrege :=
    List.mem_map.mpr ⟨_, hcl_mem, rfl⟩
  let u := (z3Col j).1; let v := (z3Col j).2
  have hsz_u : u.formSize ≤ Bσ := le_trans (by simp [u, z3Col, FregeFormula.formSize]; have := hc.b0_ge3; omega)
    (le_trans Z3Ctx.b0_le_bp hc.bp_le_bσ)
  have hsz_v : v.formSize ≤ Bσ := le_trans (by simp [v, z3Col, FregeFormula.formSize]; have := hc.b0_ge3; omega)
    (le_trans Z3Ctx.b0_le_bp hc.bp_le_bσ)
  have hsz_bot : (FregeFormula.falsum : FregeFormula (2 * n + 0)).formSize ≤ Bσ :=
    le_trans (by simp [FregeFormula.formSize]; have := hc.b0_ge3; omega)
      (le_trans Z3Ctx.b0_le_bp hc.bp_le_bσ)
  have hcol_le : z3PairMax (z3Col j) ≤ Bσ := by
    have := z3Col_max j; have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
  let sH := z2StepCast (z2StepHyp b hb (clauseToFrege (mod3ExclClause j)) hhyp
    (by rw [z3_liftFormula_zero]; have := hc.bline_le; have := hc.sm_pos; have := hc.bp_le
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3
        simp [mod3ExclClause, clauseToFrege, litToFrege, FregeFormula.neg, FregeFormula.formSize]
        nlinarith))
    le_rfl (z3_liftFormula_zero _)
  let sG := z2StepSch sH.out S.guard2Adj (z3_sigma2 v .falsum) S.guard2Adj_bd.1 S.guard2Adj_bd.2
    (z3_sigma2_bd (A := (v, .falsum)) (max_le hsz_v hsz_bot)) sH.maxF le_rfl hc.mσ
  let sTr := z2StepMP2 sG.out S.impTrans (z3_sigma3 u.neg.neg (v.neg.neg.imp .falsum) v.neg)
    (sH.out.lines.length - 1) (sG.out.lines.length - 1) (sG.mono _ _ sH.last) sG.last
    S.impTrans_bd.1 S.impTrans_bd.2
    (z3_sigma3_bd
      (by simp [u, z3Col, FregeFormula.neg, FregeFormula.formSize]
          have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen)
          have := hc.b0_ge3; have := hc.bp_le; omega)
      (by simp [v, z3Col, FregeFormula.neg, FregeFormula.formSize]
          have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen)
          have := hc.b0_ge3; have := hc.bp_le; omega)
      (by simp [v, z3Col, FregeFormula.neg, FregeFormula.formSize]
          have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen)
          have := hc.b0_ge3; have := hc.bp_le; omega))
    sG.maxF le_rfl hc.mσ
  let sV := z2StepMP1 sTr.out S.exclToValid (z3_sigma2 u v) (sTr.out.lines.length - 1)
    sTr.last S.exclToValid_bd.1 S.exclToValid_bd.2 (z3_sigma2_bd hcol_le) sTr.maxF le_rfl hc.mσ
  { out := sV.out, lt := Nat.lt_trans sH.lt (Nat.lt_trans sG.lt (Nat.lt_trans sTr.lt sV.lt)),
    up := by have h1 := sH.up; have h2 := sG.up; have h3 := sTr.up; have h4 := sV.up; omega,
    maxF := sV.maxF, mono := fun i χ hi => sV.mono i χ (sTr.mono i χ (sG.mono i χ (sH.mono i χ hi))),
    last := sV.last }

/-- Emit dual-rail validity guards `z3Valid (z3Col j)` for every column `j ∈ js`. -/
noncomputable def z3EmitAllColsValid (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline) :
    ∀ (js : List (Fin n))
      (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0)))),
      z2_efMaxForm b Bline →
      { p : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))) //
        p.lines.length ≤ b.lines.length + js.length * (3 * S.L + 4) ∧ z2_efMaxForm p Bline ∧
        (∀ i χ, b.HasLine i χ → p.HasLine i χ) ∧
        (∀ j ∈ js, ∃ idx, p.HasLine idx (z3Valid (z3Col j))) }
  | [], b, hb => ⟨b, by simp, hb, fun _ _ h => h, fun _ h => nomatch h⟩
  | j :: js, b, hb =>
      let s1 := z3EmitColValid S hn hc b hb j
      let sRec := z3EmitAllColsValid S hn hc js s1.out s1.maxF
      ⟨sRec.1, by
          have h1 := s1.up; have h2 := sRec.2.1
          have hm : (j :: js).length * (3 * S.L + 4) = js.length * (3 * S.L + 4) + (3 * S.L + 4) := by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega,
        sRec.2.2.1, fun i χ hi => sRec.2.2.2.1 i χ (s1.mono i χ hi),
        fun k hk => (List.mem_cons.mp hk).elim
          (fun h => ⟨s1.out.lines.length - 1, sRec.2.2.2.1 _ _ (h ▸ s1.last)⟩)
          (fun h => sRec.2.2.2.2 k h)⟩

private theorem z3_subst_eqConst {K : Nat} (t : ZMod 3) (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C) (z3Eq (fv 0, fv 1) (z3Const t)) = z3Eq (u, v) (z3Const t) := by
  rcases z3_zmod3_cases t with rfl | rfl | rfl <;>
    simp only [z3Eq, z3Const, fregeIff, fregeAnd, fregeTop, FregeFormula.neg,
      substFormula, z3_sigma3, fv, Fin.isValue] <;> rfl

private theorem z3_subst_peel0_ant2 {K : Nat} (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C) ((fv 0).neg.imp ((fv 1).neg.imp (fv 2))) =
      u.neg.imp (v.neg.imp C) := by
  simp only [FregeFormula.neg, substFormula, z3_sigma3, fv, Fin.isValue]

private theorem z3_subst_peel1_ant2 {K : Nat} (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C) ((fv 0).neg.neg.imp (fv 2)) = u.neg.neg.imp C := by
  simp only [FregeFormula.neg, substFormula, z3_sigma3, fv, Fin.isValue]

private theorem z3_subst_peel2_ant2 {K : Nat} (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C) ((fv 1).neg.neg.imp (fv 2)) = v.neg.neg.imp C := by
  simp only [FregeFormula.neg, substFormula, z3_sigma3, fv, Fin.isValue]

private theorem z3_subst_fv2 {K : Nat} (u v C : FregeFormula K) :
    substFormula (z3_sigma3 u v C) (fv 2) = C := by
  simp only [substFormula, z3_sigma3, fv, Fin.isValue]

private theorem z3_clause_formSize_le {N : Nat} :
    ∀ cl : List (PNP.PigeonholeTreeResolution.Lit N), (clauseToFrege cl).formSize ≤ 6 * cl.length + 1
  | [] => by simp [clauseToFrege, FregeFormula.formSize]
  | l :: ls => by
      have hl : (litToFrege l).formSize ≤ 3 := by
        dsimp only [litToFrege]; split_ifs <;> simp [FregeFormula.neg, FregeFormula.formSize]
      have ih := z3_clause_formSize_le ls
      simp only [clauseToFrege, FregeFormula.neg, FregeFormula.formSize, List.length_cons]; omega

private noncomputable def z3PeelTuple (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula (2 * n))} :
    ∀ (chosen : List (Fin n × ZMod 3))
      (b : EFBuilder hyps ([] : List (FregeFormula (2 * n + 0)))),
      z2_efMaxForm b Bline → chosen.length ≤ 8 →
      (∀ p ∈ chosen, ∃ idx, b.HasLine idx (z3Eq (z3Col p.1) (z3Const p.2))) →
      ∀ (iCl : Nat),
      b.HasLine iCl (clauseToFrege (forbidMod3TupleClause (chosen.map Prod.fst) (chosen.map Prod.snd))) →
      Z2StepOut b ((chosen.length + 1) * (S.L + 6)) Bline .falsum
  | [], b, hb, _, _, iCl, hCl =>
      z2StepCast (z3StepRepeat b hb .falsum iCl hCl (by
        simp [FregeFormula.formSize]; have := hc.bline_le; have := hc.sm_pos
        have := hc.bp_le; have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; nlinarith))
        (by simp) rfl
  | (j, t) :: rest, b, hb, hlen, hEqs, iCl, hCl =>
      let C := clauseToFrege (forbidMod3TupleClause (rest.map Prod.fst) (rest.map Prod.snd))
      have hC_sz : C.formSize ≤ Bσ := by
        have hlen_c : (forbidMod3TupleClause (rest.map Prod.fst) (rest.map Prod.snd)).length ≤ 16 := by
          have aux : ∀ (l1 : List (Fin n)) (l2 : List (ZMod 3)), l2.length = l1.length →
              (forbidMod3TupleClause l1 l2).length ≤ 2 * l1.length := by
            intro l1; induction l1 with
            | nil => intro l2 _; simp [forbidMod3TupleClause]
            | cons a as iha =>
                intro l2 hl; cases l2 with | nil => simp at hl | cons b bs =>
                  simp only [forbidMod3TupleClause, List.length_append, List.length_cons]
                  have hs1 : (forbidMod3StateLits a b).length ≤ 2 := by
                    dsimp only [forbidMod3StateLits]; split_ifs <;> simp
                  have := iha bs (by simpa using hl); omega
          have := aux (rest.map Prod.fst) (rest.map Prod.snd) (by simp)
          simp only [List.length_map] at this; simp only [List.length_cons] at hlen; omega
        have h1 : C.formSize ≤ 6 * (forbidMod3TupleClause (rest.map Prod.fst) (rest.map Prod.snd)).length + 1 :=
          z3_clause_formSize_le _
        have h2 : C.formSize ≤ 100 := by omega
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      have hcol_sz : (z3Col j).1.formSize ≤ Bσ ∧ (z3Col j).2.formSize ≤ Bσ := by
        simp [z3Col, FregeFormula.formSize]
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      let wEq := hEqs (j, t) List.mem_cons_self
      let sStep : Z2StepOut b (S.L + 2) Bline C :=
        if h0 : t = 0 then
          let s := z2StepMP2 b S.peel0 (z3_sigma3 (z3Col j).1 (z3Col j).2 C)
            (Classical.choose wEq) iCl
            (by rw [z3_subst_eqConst]; subst h0; exact Classical.choose_spec wEq)
            (by rw [z3_subst_peel0_ant2]; subst h0
                simpa [z3Col, forbidMod3TupleClause, forbidMod3StateLits, clauseToFrege, litToFrege,
                  FregeFormula.neg, C] using hCl)
            S.peel0_bd.1 S.peel0_bd.2 (z3_sigma3_bd hcol_sz.1 hcol_sz.2 hC_sz) hb le_rfl hc.mσ
          z2StepCast s le_rfl (z3_subst_fv2 _ _ _)
        else if h1 : t = 1 then
          let s := z2StepMP2 b S.peel1 (z3_sigma3 (z3Col j).1 (z3Col j).2 C)
            (Classical.choose wEq) iCl
            (by rw [z3_subst_eqConst]; subst h1; exact Classical.choose_spec wEq)
            (by rw [z3_subst_peel1_ant2]; subst h1
                simpa [z3Col, forbidMod3TupleClause, forbidMod3StateLits, clauseToFrege, litToFrege,
                  FregeFormula.neg, C] using hCl)
            S.peel1_bd.1 S.peel1_bd.2 (z3_sigma3_bd hcol_sz.1 hcol_sz.2 hC_sz) hb le_rfl hc.mσ
          z2StepCast s le_rfl (z3_subst_fv2 _ _ _)
        else
          have h2 : t = 2 := by
            have := z3_zmod3_cases t
            rcases this with e | e | e <;> [exact absurd e h0; exact absurd e h1; exact e]
          let s := z2StepMP2 b S.peel2 (z3_sigma3 (z3Col j).1 (z3Col j).2 C)
            (Classical.choose wEq) iCl
            (by rw [z3_subst_eqConst]; subst h2; exact Classical.choose_spec wEq)
            (by rw [z3_subst_peel2_ant2]; subst h2
                simpa [z3Col, forbidMod3TupleClause, forbidMod3StateLits,
                  show ((2 : ZMod 3) = 0) ↔ False by decide,
                  show ((2 : ZMod 3) = 1) ↔ False by decide,
                  clauseToFrege, litToFrege, FregeFormula.neg, C] using hCl)
            S.peel2_bd.1 S.peel2_bd.2 (z3_sigma3_bd hcol_sz.1 hcol_sz.2 hC_sz) hb le_rfl hc.mσ
          z2StepCast s le_rfl (z3_subst_fv2 _ _ _)
      let sRec := z3PeelTuple S hc rest sStep.out sStep.maxF (by simp only [List.length_cons] at hlen; omega)
        (fun p hp =>
          let w := hEqs p (List.mem_cons_of_mem _ hp)
          ⟨Classical.choose w, sStep.mono _ _ (Classical.choose_spec w)⟩)
        (sStep.out.lines.length - 1) sStep.last
      { out := sRec.out, lt := Nat.lt_trans sStep.lt sRec.lt,
        up := by
          have h1 := sStep.up; have h2 := sRec.up
          have hmul : (((j, t) :: rest).length + 1) * (S.L + 6) =
              (rest.length + 1) * (S.L + 6) + (S.L + 6) := by
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
          omega,
        maxF := sRec.maxF, mono := fun i χ hi => sRec.mono i χ (sStep.mono i χ hi), last := sRec.last }

private noncomputable def z3LiftEqList (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula (2 * n))}
    (A At : FregeFormula (2 * n + 0)) (H : FregeFormula (2 * n + 0))
    (hAt : At = fregeAnd A H) (hAsz : A.formSize ≤ 200) (hHsz : H.formSize ≤ 20) :
    ∀ (ps : List (Fin n × ZMod 3)) (b : EFBuilder hyps ([] : List (FregeFormula (2 * n + 0)))),
      z2_efMaxForm b Bline → (∀ p ∈ ps, ∃ idx, b.HasLine idx (A.imp (z3Eq (z3Col p.1) (z3Const p.2)))) →
      { p : EFBuilder hyps ([] : List (FregeFormula (2 * n + 0))) //
        b.lines.length ≤ p.lines.length ∧
        p.lines.length ≤ b.lines.length + ps.length * (2 * S.L + 2) ∧ z2_efMaxForm p Bline ∧
        (∀ i χ, b.HasLine i χ → p.HasLine i χ) ∧
        (∀ q ∈ ps, ∃ idx, p.HasLine idx (At.imp (z3Eq (z3Col q.1) (z3Const q.2)))) }
  | [], b, hb, _ => ⟨b, le_rfl, by simp, hb, fun _ _ h => h, fun _ h => nomatch h⟩
  | q :: qs, b, hb, hEqs =>
      have hA_bσ : A.formSize ≤ Bσ := by
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      have hH_bσ : H.formSize ≤ Bσ := by
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      have hAt_bσ : At.formSize ≤ Bσ := by
        rw [hAt]; simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize]
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      have hEq_bσ : (z3Eq (z3Col q.1) (z3Const q.2)).formSize ≤ Bσ := by
        have := z3Eq_formSize (z3Col q.1) (z3Const (N := 2 * n + 0) q.2)
        have := z3Col_max q.1; have := z3Const_max_le (N := 2 * n + 0) q.2
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
      let sPr := z2StepSch b S.andProjL (z3_sigma2 A H) S.andProjL_bd.1 S.andProjL_bd.2
        (z3_sigma2_bd (A := (A, H)) (max_le hA_bσ hH_bσ)) hb le_rfl hc.mσ
      let wq := hEqs q List.mem_cons_self
      let sTr := z2StepMP2 sPr.out S.impTrans (z3_sigma3 At A (z3Eq (z3Col q.1) (z3Const q.2)))
        (sPr.out.lines.length - 1) (Classical.choose wq) (by rw [hAt]; exact sPr.last)
        (sPr.mono _ _ (Classical.choose_spec wq)) S.impTrans_bd.1 S.impTrans_bd.2
        (z3_sigma3_bd hAt_bσ hA_bσ hEq_bσ) sPr.maxF le_rfl hc.mσ
      let sRec := z3LiftEqList S hc A At H hAt hAsz hHsz qs sTr.out sTr.maxF
        fun p hp => let w := hEqs p (List.mem_cons_of_mem _ hp)
          ⟨Classical.choose w, sTr.mono _ _ (sPr.mono _ _ (Classical.choose_spec w))⟩
      ⟨sRec.1,
        le_trans (le_trans (le_of_lt sPr.lt) (le_of_lt sTr.lt)) sRec.2.1,
        by have h1 := sPr.up; have h2 := sTr.up; have h3 := sRec.2.2.1
           simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
        sRec.2.2.2.1, fun i χ hi => sRec.2.2.2.2.1 i χ (sTr.mono i χ (sPr.mono i χ hi)),
        fun p hp => (List.mem_cons.mp hp).elim
          (fun h => ⟨sTr.out.lines.length - 1, sRec.2.2.2.2.1 _ _ (h ▸ sTr.last)⟩)
          (fun h => sRec.2.2.2.2.2 p h)⟩

private theorem z3_subst_caseSplitP {K : Nat} (A u v R : FregeFormula K) :
    substFormula (z3_sigma4 A u v R)
        ((z3Valid (fv 1, fv 2)).imp
          (((fregeAnd (fv 0) (z3H 0 (fv 1) (fv 2))).imp (fv 3)).imp
            (((fregeAnd (fv 0) (z3H 1 (fv 1) (fv 2))).imp (fv 3)).imp
              (((fregeAnd (fv 0) (z3H 2 (fv 1) (fv 2))).imp (fv 3)).imp ((fv 0).imp (fv 3)))))) =
      (z3Valid (u, v)).imp
        (((fregeAnd A (z3H 0 u v)).imp R).imp
          (((fregeAnd A (z3H 1 u v)).imp R).imp
            (((fregeAnd A (z3H 2 u v)).imp R).imp (A.imp R)))) := by
  simp only [z3Valid, z3Eq, z3Const, fregeTop, z3H,
    show ((0 : ZMod 3) = 0) ↔ True by decide,
    show ((1 : ZMod 3) = 0) ↔ False by decide,
    show ((2 : ZMod 3) = 0) ↔ False by decide,
    show ((2 : ZMod 3) = 1) ↔ False by decide,
    ↓reduceIte, fregeAnd, FregeFormula.neg, substFormula, z3_sigma4, fv, Fin.isValue]

private noncomputable def z3StepCaseSplit (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hc : Z3Ctx S.M B0 Mlen Bσ Bline) {hyps : List (FregeFormula (2 * n))}
    (b : EFBuilder hyps ([] : List (FregeFormula (2 * n + 0)))) (hb : z2_efMaxForm b Bline)
    (A R : FregeFormula (2 * n + 0)) (j : Fin n)
    (_hAsz : A.formSize ≤ 200) (hRsz : R.formSize ≤ Bσ)
    (iV i0 i1 i2 : Nat)
    (hV : b.HasLine iV (z3Valid (z3Col j)))
    (h0 : b.HasLine i0 ((fregeAnd A (z3H 0 (z3Col j).1 (z3Col j).2)).imp R))
    (h1 : b.HasLine i1 ((fregeAnd A (z3H 1 (z3Col j).1 (z3Col j).2)).imp R))
    (h2 : b.HasLine i2 ((fregeAnd A (z3H 2 (z3Col j).1 (z3Col j).2)).imp R)) :
    Z2StepOut b (S.L + 4) Bline (A.imp R) :=
  have hBσ : A.formSize ≤ Bσ ∧ (z3Col j).1.formSize ≤ Bσ ∧ (z3Col j).2.formSize ≤ Bσ ∧ R.formSize ≤ Bσ := by
    have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le
    simp [z3Col, FregeFormula.formSize]; omega
  let s0 := z2StepCast (z2StepSch b S.caseSplitP (z3_sigma4 A (z3Col j).1 (z3Col j).2 R)
    S.caseSplitP_bd.1 S.caseSplitP_bd.2
    (z3_sigma4_bd hBσ.1 hBσ.2.1 hBσ.2.2.1 hBσ.2.2.2) hb le_rfl hc.mσ)
    le_rfl (z3_subst_caseSplitP A (z3Col j).1 (z3Col j).2 R)
  have hsz_ok : ∀ φ : FregeFormula (2 * n + 0),
      φ.formSize ≤ 10 * (A.formSize + R.formSize + 200) → φ.formSize ≤ Bline := fun φ hφ => by
    have := hc.bline_le; have := hc.sm_pos; have := hc.bp_le
    have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; nlinarith
  have hH0 := z3H_formSize (0 : ZMod 3) (z3Col j).1 (z3Col j).2
  have hH1 := z3H_formSize (1 : ZMod 3) (z3Col j).1 (z3Col j).2
  have hH2 := z3H_formSize (2 : ZMod 3) (z3Col j).1 (z3Col j).2
  have huv : (z3Col j).1.formSize = 1 ∧ (z3Col j).2.formSize = 1 := by simp [z3Col, FregeFormula.formSize]
  let s1 := z2StepMP s0.out s0.maxF iV (s0.out.lines.length - 1) (s0.mono _ _ hV) s0.last
    (hsz_ok _ (by simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega))
  let s2 := z2StepMP s1.out s1.maxF i0 (s1.out.lines.length - 1) (s1.mono _ _ (s0.mono _ _ h0)) s1.last
    (hsz_ok _ (by simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega))
  let s3 := z2StepMP s2.out s2.maxF i1 (s2.out.lines.length - 1) (s2.mono _ _ (s1.mono _ _ (s0.mono _ _ h1))) s2.last
    (hsz_ok _ (by simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega))
  let s4 := z2StepMP s3.out s3.maxF i2 (s3.out.lines.length - 1)
    (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ (s0.mono _ _ h2)))) s3.last
    (hsz_ok _ (by simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega))
  { out := s4.out, lt := Nat.lt_trans s0.lt (Nat.lt_trans s1.lt (Nat.lt_trans s2.lt (Nat.lt_trans s3.lt s4.lt))),
    up := by have := s0.up; have := s1.up; have := s2.up; have := s3.up; have := s4.up; omega,
    maxF := s4.maxF, mono := fun i χ hi => s4.mono i χ (s3.mono i χ (s2.mono i χ (s1.mono i χ (s0.mono i χ hi)))),
    last := s4.last }

private theorem z3_leaf_ctx_arith {SM B0 Mlen Bσ Bline A_sz sz : Nat}
    (hc : Z3Ctx SM B0 Mlen Bσ Bline) (hB0 : 200 ≤ B0) (hMlen : 16 ≤ Mlen) (hAsz : A_sz ≤ 150)
    (hsz : sz ≤ 2000) :
    let Bσ_l := 50 * ((30 + 40) * (8 ^ 4 + 1)) + 500
    let B_l := 20 * SM * (1 + Bσ_l) + 50000
    10 * A_sz + 10 * B_l + 20 ≤ Bline ∧ 10 * sz + 10 ≤ Bline := by
  intro Bσ_l B_l
  have h1 := hc.bline_le; have h2 := hc.bp_le; have h3 := hc.sm_pos
  have hm4 : 16 ^ 4 ≤ Mlen ^ 4 := Nat.pow_le_pow_left hMlen 4
  have h16_4 : (16 : Nat) ^ 4 = 65536 := by decide
  have hBσ_lb : 786444500 ≤ Bσ := by
    have hmul : 240 * 65537 ≤ (B0 + 40) * (Mlen ^ 4 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hBσ_l_val : Bσ_l = 14340000 := by dsimp only [Bσ_l]; decide
  have hBl_eq : 10 * B_l = 2868000200 * SM + 500000 := by
    dsimp only [B_l]; rw [hBσ_l_val]; ring
  have hBline1 : 15728890020 * SM + 50000 ≤ Bline := by
    have hmul := Nat.mul_le_mul_left (20 * SM) (by omega : 786444501 ≤ 1 + Bσ)
    have hlin : 20 * SM * 786444501 = 15728890020 * SM := by ring
    omega
  have hpure : ∀ a s b : Nat, 1 ≤ s → a ≤ 150 → 15728890020 * s + 50000 ≤ b →
      10 * a + (2868000200 * s + 500000) + 20 ≤ b := fun a s b hs ha hb =>
    calc 10 * a + (2868000200 * s + 500000) + 20
        = (10 * a + 20 + 500000) + 2868000200 * s := by ring
      _ ≤ 501520 + 2868000200 * s := Nat.add_le_add_right (by omega) _
      _ ≤ 12860889820 * s + 2868000200 * s :=
          Nat.add_le_add_right (le_trans (by decide) (Nat.mul_le_mul_left 12860889820 hs)) _
      _ = 15728890020 * s := by ring
      _ ≤ 15728890020 * s + 50000 := Nat.le_add_right _ _
      _ ≤ b := hb
  have hpure2 : ∀ s z b : Nat, 1 ≤ s → z ≤ 2000 → 15728890020 * s + 50000 ≤ b →
      10 * z + 10 ≤ b := fun _ z b _ hz hb =>
    le_trans (by omega : 10 * z + 10 ≤ 50000) (le_trans (Nat.le_add_left _ _) hb)
  constructor
  · rw [hBl_eq]; exact hpure A_sz SM Bline h3 hAsz hBline1
  · exact hpure2 SM sz Bline h3 hsz hBline1

private noncomputable def z3Find? {α : Type} (P : α → Prop) :
    ∀ (xs : List α), (∃ x ∈ xs, P x) → { x : α // x ∈ xs ∧ P x }
  | [], h => False.elim (by obtain ⟨_, hx, _⟩ := h; exact List.not_mem_nil hx)
  | x :: xs, h => by
      classical
      by_cases hx : P x
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have h' : ∃ y ∈ xs, P y := by
          obtain ⟨y, hy, hPy⟩ := h
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd hPy hx
          · exact ⟨y, hy', hPy⟩
        have r := z3Find? P xs h'
        exact ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

private noncomputable def z3EmitRowLeaf (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline) (hB0 : 200 ≤ B0) (hMlen : 16 ≤ Mlen)
    (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))))
    (hb : z2_efMaxForm b Bline) (i : Fin (2 * n)) (chosen : List (Fin n × ZMod 3))
    (hvs : chosen.map Prod.fst = rowSupport (explicitExpanderMat n) i)
    (hlen8 : chosen.length ≤ 8) (A : FregeFormula (2 * n + 0)) (hAsz : A.formSize ≤ 150)
    (hValCols : ∀ j : Fin n, ∃ idx, b.HasLine idx (z3Valid (z3Col j)))
    (hEqs : ∀ p ∈ chosen, ∃ idx, b.HasLine idx (A.imp (z3Eq (z3Col p.1) (z3Const p.2)))) :
    Z2StepOut b (1000 * (S.L + 6)) Bline
      (A.imp (z3Eq (z3BalSum ((rowSupport (explicitExpanderMat n) i).map z3Col))
        (z3Const (expanderMod3RHS n i)))) :=
  let vs := rowSupport (explicitExpanderMat n) i
  let τ := chosen.map Prod.snd
  let rhs := expanderMod3RHS n i
  let R := z3Eq (z3BalSum (vs.map z3Col)) (z3Const rhs)
  let B0_l := 30; let Mlen_l := 8
  let Bσ_l := 50 * ((B0_l + 40) * (Mlen_l ^ 4 + 1)) + 500
  let B_l := 20 * S.M * (1 + Bσ_l) + 50000
  have hcL : Z3Ctx S.M B0_l Mlen_l Bσ_l B_l := ⟨S.M_pos, by omega, le_rfl, le_rfl⟩
  have hB_l_bl : 10 * A.formSize + 10 * B_l + 20 ≤ Bline :=
    (z3_leaf_ctx_arith hc hB0 hMlen hAsz (sz := 0) (Nat.zero_le _)).1
  have hLine_wrap : ∀ sz, sz ≤ 2000 → 10 * sz + 10 ≤ Bline := fun _ hsz =>
    (z3_leaf_ctx_arith hc hB0 hMlen hAsz hsz).2
  if hsum : τ.sum = rhs then
    let eqHyps := chosen.map fun p => z3Eq (z3Col p.1) (z3Const p.2)
    let valHyps := vs.map fun j => z3Valid (z3Col j)
    let leafHyps := eqHyps ++ valHyps
    let b0 : EFBuilder leafHyps ([] : List (FregeFormula (2 * n + 0))) := EFBuilder.empty leafHyps []
    let sHyps := z3EmitHypList leafHyps b0 (fun _ h => nomatch h) (fun _ h => h) fun φ hφ => by
      rcases List.mem_append.mp hφ with heq | hval
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp heq
        have := z3Eq_formSize (z3Col p.1) (z3Const (N := 2 * n + 0) p.2)
        have := z3Col_max p.1; have := z3Const_max_le (N := 2 * n + 0) p.2
        dsimp only [B_l, Bσ_l, B0_l, Mlen_l]; omega
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hval
        have := z3Valid_formSize (z3Col j); have := z3Col_max j
        dsimp only [B_l, Bσ_l, B0_l, Mlen_l]; omega
    have hτ_len : τ.length = vs.length := by dsimp only [τ, vs]; rw [← hvs]; simp
    have hvs_len : vs.length ≤ Mlen_l := by dsimp only [vs]; rw [← hvs, List.length_map]; exact hlen8
    have hvs_b0 : ∀ P ∈ vs.map z3Col, z3PairMax P ≤ B0_l := fun P hP => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP; rw [z3Col_max]; omega
    have hτ_b0 : ∀ P ∈ τ.map (z3Const (N := 2 * n + 0)), z3PairMax P ≤ B0_l := fun P hP => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hP; exact le_trans (z3Const_max_le t) (by omega)
    have hvs_eq_ch : vs.length = chosen.length := by
      dsimp only [vs]; rw [← hvs, List.length_map]
    let sCg := z3EmitBalCongr S hcL chosen.length (vs.map z3Col) (τ.map z3Const) sHyps.1
      (by simp [hvs_eq_ch]) sHyps.2.2.1 (by simp [hτ_len, hvs_eq_ch])
      (by simp [hvs_len]) hvs_b0 hτ_b0
      fun k hk => by
        have hk_vs : k < vs.length := by rw [List.length_map] at hk; exact hk
        have hk_ch : k < chosen.length := hvs_eq_ch ▸ hk_vs
        have hmem_k : chosen[k]'hk_ch ∈ chosen := List.getElem_mem hk_ch
        have h_in : z3Eq (z3Col (chosen[k]'hk_ch).1) (z3Const (chosen[k]'hk_ch).2) ∈ leafHyps :=
          List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem_k, rfl⟩)
        obtain ⟨idx, hidx⟩ := sHyps.2.2.2.2 _ h_in
        rw [z3_liftFormula_zero] at hidx
        have h_el : vs[k]'hk_vs = (chosen[k]'hk_ch).1 := by
          let fstCh := chosen.map Prod.fst
          have hget : fstCh[k]'(by dsimp only [fstCh]; rw [List.length_map]; exact hk_ch) =
              vs[k]'hk_vs :=
            List.getElem_of_eq hvs (by rw [List.length_map]; exact hk_ch)
          rw [← hget, List.getElem_map]
        refine ⟨idx, z3_hasLine_cast (Eq.symm (by
          rw [List.getElem_map (f := z3Col), h_el]
          dsimp only [τ]
          rw [List.getElem_map (f := z3Const), List.getElem_map (f := Prod.snd)])) hidx⟩
    let sCE := z3EmitBalConstEval S hcL τ.length τ sCg.out le_rfl (by omega) sCg.maxF
    let sTr := z3EmitEqTrans S hcL sCE.out sCE.maxF (z3BalSum (vs.map z3Col))
      (z3BalSum (τ.map z3Const)) (z3Const τ.sum)
      (hcL.bal_le_bσ _ (by simp [hvs_len]) hvs_b0)
      (hcL.bal_le_bσ _ (by rw [List.length_map]; omega) hτ_b0)
      (le_trans (Z3Ctx.const_le_bp _) hcL.bp_le_bσ)
      (sCg.out.lines.length - 1) (sCE.out.lines.length - 1)
      (sCE.mono _ _ sCg.last) sCE.last
    have hLeafSteps : sTr.out.steps.length ≤ 156 * (S.L + 6) := by
      have := sHyps.2.1; have := sCg.up; have := sCE.up; have := sTr.up
      have hb0_len : b0.lines.length = 0 := by rw [b0.lines_length]; rfl
      have hlen_l : leafHyps.length ≤ 16 := by simp [leafHyps, eqHyps, valHyps, ← hvs]; omega
      have htb1 : z3TreeBd (4 * (S.L + 6)) (vs.map z3Col).length ≤ 60 * (S.L + 6) := by
        rw [List.length_map]; dsimp only [z3TreeBd]
        have := Nat.mul_le_mul_right (4 * (S.L + 6)) (by omega : 2 * max 1 vs.length - 1 ≤ 15)
        nlinarith [S.L_pos]
      have htb2 : z3TreeBd (6 * (S.L + 6)) τ.length ≤ 90 * (S.L + 6) := by
        dsimp only [z3TreeBd]
        have := Nat.mul_le_mul_right (6 * (S.L + 6)) (by omega : 2 * max 1 τ.length - 1 ≤ 15)
        nlinarith [S.L_pos]
      rw [← sTr.out.lines_length]; omega
    let sRep := z3GuardReplay sTr.out B_l sTr.maxF
      (fun hnil => by have := sTr.lt; rw [sTr.out.lines_length, hnil, List.length_nil] at this; omega)
      (z3_hasLine_cast (by rw [hsum]) sTr.last) b hb A 6 (by omega) hB_l_bl
      fun b' hb' hMono φ hφ => by
        rw [z3_liftFormula_zero]
        by_cases hInEq : φ ∈ eqHyps
        · have r := z3Find? (fun p => z3Eq (z3Col p.1) (z3Const p.2) = φ) chosen
            (List.mem_map.mp hInEq)
          let w := hEqs r.1 r.2.1
          exact z2StepCast (z3StepRepeat b' hb' (A.imp φ) (Classical.choose w)
            (z3_hasLine_cast (congrArg (A.imp ·) r.2.2) (hMono _ _ (Classical.choose_spec w)))
            (by have := hLine_wrap (A.formSize + φ.formSize + 1) (by
                  have := z3Eq_formSize (z3Col r.1.1) (z3Const (N := 2 * n + 0) r.1.2)
                  have := z3Col_max r.1.1; have := z3Const_max_le (N := 2 * n + 0) r.1.2
                  rw [← r.2.2]; omega)
                simp only [FregeFormula.formSize]; omega)) (by omega) rfl
        · have hInVal : φ ∈ valHyps := (List.mem_append.mp hφ).resolve_left hInEq
          have r := z3Find? (fun j => z3Valid (z3Col j) = φ) vs (List.mem_map.mp hInVal)
          let w := hValCols r.1
          exact z2StepCast (z3StepWeak b' hb' A φ (Classical.choose w)
            (z3_hasLine_cast r.2.2 (hMono _ _ (Classical.choose_spec w)))
            (by have := hLine_wrap (A.formSize + φ.formSize + 1) (by
                  have := z3Valid_formSize (z3Col r.1); have := z3Col_max r.1; rw [← r.2.2]; omega)
                omega)) (by omega) rfl
    z2StepCast sRep (by have := sRep.up; omega) rfl
  else
    let c := forbidMod3TupleClause vs τ
    have hcl_mem : c ∈ expanderMod3CNF n := by
      have hn0 : n ≠ 0 := by omega
      simp only [expanderMod3CNF, hn0, ↓reduceIte, mod3LinearSystemCNF]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
      dsimp only [mod3RowClauses]
      refine List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨(mem_allZMod3Tuples_iff τ).mpr ?_,
        decide_eq_true hsum⟩, rfl⟩
      dsimp only [τ, vs]; rw [← hvs]; simp
    have hc_hyp : clauseToFrege c ∈ (expanderMod3CNF n).map clauseToFrege :=
      List.mem_map.mpr ⟨c, hcl_mem, rfl⟩
    let leafHyps := clauseToFrege c :: chosen.map fun p => z3Eq (z3Col p.1) (z3Const p.2)
    let b0 : EFBuilder leafHyps ([] : List (FregeFormula (2 * n + 0))) := EFBuilder.empty leafHyps []
    have hc_fs : (clauseToFrege c).formSize ≤ 100 := by
      have hnd : vs.Nodup := rowSupport_nodup _ i
      have hvs_len : vs.length = chosen.length := by dsimp only [vs]; rw [← hvs, List.length_map]
      have hl : τ.length = vs.length := by dsimp only [τ]; rw [List.length_map, hvs_len]
      have hc_len : c.length ≤ 16 := le_trans (forbidMod3TupleClause_spec hnd hl).2.1 (by omega)
      exact le_trans (z3_clause_formSize_le c) (by omega)
    let sHyps := z3EmitHypList leafHyps b0 (fun _ h => nomatch h) (fun _ h => h) fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | htl
      · dsimp only [B_l, Bσ_l, B0_l, Mlen_l]; omega
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp htl
        have := z3Eq_formSize (z3Col p.1) (z3Const (N := 2 * n + 0) p.2)
        have := z3Col_max p.1; have := z3Const_max_le (N := 2 * n + 0) p.2
        dsimp only [B_l, Bσ_l, B0_l, Mlen_l]; omega
    have hCl_idx : ∃ idx, sHyps.1.HasLine idx (clauseToFrege c) := by
      obtain ⟨idx, hidx⟩ := sHyps.2.2.2.2 _ List.mem_cons_self
      rw [z3_liftFormula_zero] at hidx; exact ⟨idx, hidx⟩
    let sPeel := z3PeelTuple S hcL chosen sHyps.1 sHyps.2.2.1 hlen8
      (fun p hp => by
        obtain ⟨idx, hidx⟩ := sHyps.2.2.2.2 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
        rw [z3_liftFormula_zero] at hidx; exact ⟨idx, hidx⟩)
      (Classical.choose hCl_idx)
      (z3_hasLine_cast (by dsimp only [c, vs, τ]; rw [← hvs]) (Classical.choose_spec hCl_idx))
    have hLeafSteps : sPeel.out.steps.length ≤ 25 * (S.L + 6) := by
      have := sHyps.2.1; have := sPeel.up
      have hb0_len : b0.lines.length = 0 := by rw [b0.lines_length]; rfl
      have hlen_l : leafHyps.length ≤ 9 := by simp [leafHyps]; omega
      have hcm : (chosen.length + 1) * (S.L + 6) ≤ 9 * (S.L + 6) := Nat.mul_le_mul_right _ (by omega)
      rw [← sPeel.out.lines_length]; omega
    let sRep := z3GuardReplay sPeel.out B_l sPeel.maxF
      (fun hnil => by have := sPeel.lt; rw [sPeel.out.lines_length, hnil, List.length_nil] at this; omega)
      sPeel.last b hb A 6 (by omega) hB_l_bl
      fun b' hb' hMono φ hφ => by
        rw [z3_liftFormula_zero]
        by_cases hEqC : φ = clauseToFrege c
        · subst hEqC
          let s1 := z2StepHyp b' hb' (clauseToFrege c) hc_hyp
            (by rw [z3_liftFormula_zero]; have := hLine_wrap _ (le_trans hc_fs (by decide)); omega)
          let s2 := z3StepWeak s1.out s1.maxF A (clauseToFrege c) (s1.out.lines.length - 1)
            (z3_hasLine_cast (z3_liftFormula_zero _) s1.last)
            (by have := hLine_wrap _ (le_trans hc_fs (by decide)); omega)
          exact {
            out := s2.out
            lt := Nat.lt_trans s1.lt s2.lt
            up := (by have := s1.up; have := s2.up; omega)
            maxF := s2.maxF
            mono := fun u χ hu => s2.mono u χ (s1.mono u χ hu)
            last := s2.last
          }
        · have hInEq : φ ∈ chosen.map fun p => z3Eq (z3Col p.1) (z3Const p.2) :=
            (List.mem_cons.mp hφ).resolve_left hEqC
          have r := z3Find? (fun p => z3Eq (z3Col p.1) (z3Const p.2) = φ) chosen
            (List.mem_map.mp hInEq)
          let w := hEqs r.1 r.2.1
          exact z2StepCast (z3StepRepeat b' hb' (A.imp φ) (Classical.choose w)
            (z3_hasLine_cast (congrArg (A.imp ·) r.2.2) (hMono _ _ (Classical.choose_spec w)))
            (by have := hLine_wrap (A.formSize + φ.formSize + 1) (by
                  have := z3Eq_formSize (z3Col r.1.1) (z3Const (N := 2 * n + 0) r.1.2)
                  have := z3Col_max r.1.1; have := z3Const_max_le (N := 2 * n + 0) r.1.2
                  rw [← r.2.2]; omega)
                simp only [FregeFormula.formSize]; omega)) (by omega) rfl
    have hA_bσ : A.formSize ≤ Bσ := by
      have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
    have hR_bσ : R.formSize ≤ Bσ := by
      have h1 := z3Eq_formSize (z3BalSum (vs.map z3Col)) (z3Const (N := 2 * n + 0) rhs)
      have hbal := hc.bal_le (vs.map z3Col) (by dsimp only [vs]; rw [List.length_map, ← hvs, List.length_map]; omega)
        (fun P hP => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hP; rw [z3Col_max]; omega)
      have h2 := hc.bp_le; have h3 := Z3Ctx.const_le_bp (B0 := B0) (Mlen := Mlen) (N := 2 * n + 0) rhs
      dsimp only [R]; omega
    let sEx := z2StepMP1 sRep.out S.impExFalso (z3_sigma2 A R) (sRep.out.lines.length - 1) sRep.last
      S.impExFalso_bd.1 S.impExFalso_bd.2 (z3_sigma2_bd (A := (A, R)) (max_le hA_bσ hR_bσ))
      sRep.maxF le_rfl hc.mσ
    { out := sEx.out, lt := Nat.lt_trans sRep.lt sEx.lt,
      up := (by have := sRep.up; have := sEx.up; omega),
      maxF := sEx.maxF, mono := fun u χ hu => sEx.mono u χ (sRep.mono u χ hu),
      last := sEx.last }

private theorem z3_rowSplit_arith (SL k : Nat) :
    3 * (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) + (SL + 4) ≤
      (3 ^ (k + 1) * 2 - 1) * (1000 * (SL + 6)) := by
  have hp1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have heq : 3 * (3 ^ k * 2 - 1) + 2 = 3 ^ (k + 1) * 2 - 1 := by
    have : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
    omega
  have h52 : 3 * (16 * (SL + 1) + SL) + (SL + 4) ≤ 2 * (1000 * (SL + 6)) := by omega
  calc 3 * (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) + (SL + 4)
      = 3 * (3 ^ k * 2 - 1) * (1000 * (SL + 6)) + (3 * (16 * (SL + 1) + SL) + (SL + 4)) := by ring
    _ ≤ 3 * (3 ^ k * 2 - 1) * (1000 * (SL + 6)) + 2 * (1000 * (SL + 6)) := Nat.add_le_add_left h52 _
    _ = (3 * (3 ^ k * 2 - 1) + 2) * (1000 * (SL + 6)) := by ring
    _ = (3 ^ (k + 1) * 2 - 1) * (1000 * (SL + 6)) := by rw [heq]

private theorem z3_rowSplit_arith3 (SL k : Nat) :
    (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) +
      (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) +
      (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) + (SL + 4) ≤
      (3 ^ (k + 1) * 2 - 1) * (1000 * (SL + 6)) := by
  calc (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) +
        (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) +
        (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) + (SL + 4)
      = 3 * (16 * (SL + 1) + SL + (3 ^ k * 2 - 1) * (1000 * (SL + 6))) + (SL + 4) := by ring
    _ ≤ (3 ^ (k + 1) * 2 - 1) * (1000 * (SL + 6)) := z3_rowSplit_arith SL k

private noncomputable def z3EmitRowSplitGo (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline) (hB0 : 200 ≤ B0) (hMlen : 16 ≤ Mlen)
    (i : Fin (2 * n)) :
    ∀ (rem : List (Fin n)) (chosen : List (Fin n × ZMod 3)) (A : FregeFormula (2 * n + 0))
      (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0)))),
      chosen.map Prod.fst ++ rem = rowSupport (explicitExpanderMat n) i →
      chosen.length + rem.length ≤ 8 → A.formSize ≤ 3 + chosen.length * 16 →
      z2_efMaxForm b Bline →
      (∀ j : Fin n, ∃ idx, b.HasLine idx (z3Valid (z3Col j))) →
      (∀ p ∈ chosen, ∃ idx, b.HasLine idx (A.imp (z3Eq (z3Col p.1) (z3Const p.2)))) →
      Z2StepOut b ((3 ^ rem.length * 2 - 1) * (1000 * (S.L + 6))) Bline
        (A.imp (z3Eq (z3BalSum ((rowSupport (explicitExpanderMat n) i).map z3Col))
          (z3Const (expanderMod3RHS n i))))
  | [], chosen, A, b, hvs, hlen, hAsz, hb, hValCols, hEqs =>
      z2StepCast (z3EmitRowLeaf S hn hc hB0 hMlen b hb i chosen (by simpa using hvs)
        (by simp at hlen; exact hlen) A (by omega) hValCols hEqs) (by simp) rfl
  | j :: rest, chosen, A, b, hvs, hlen, hAsz, hb, hValCols, hEqs =>
      let u := (z3Col j).1; let v := (z3Col j).2
      let branch : ∀ (t : ZMod 3)
          (bCur : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0)))),
          z2_efMaxForm bCur Bline →
          (∀ k : Fin n, ∃ idx, bCur.HasLine idx (z3Valid (z3Col k))) →
          (∀ p ∈ chosen, ∃ idx, bCur.HasLine idx (A.imp (z3Eq (z3Col p.1) (z3Const p.2)))) →
          Z2StepOut bCur (16 * (S.L + 1) + S.L + (3 ^ rest.length * 2 - 1) * (1000 * (S.L + 6))) Bline
            ((fregeAnd A (z3H t u v)).imp
              (z3Eq (z3BalSum ((rowSupport (explicitExpanderMat n) i).map z3Col))
                (z3Const (expanderMod3RHS n i)))) := fun t bCur hbCur hVC hEC =>
        have hHsz : (z3H t u v).formSize ≤ 11 := by
          have := z3H_formSize t u v; dsimp only [u, v, z3Col, FregeFormula.formSize] at this ⊢; omega
        have hAt_sz : (fregeAnd A (z3H t u v)).formSize ≤ 3 + (chosen ++ [(j, t)]).length * 16 := by
          simp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize, List.length_append,
            List.length_singleton]; omega
        let sL := z3LiftEqList S hc A (fregeAnd A (z3H t u v)) (z3H t u v) rfl (by omega)
          (by omega) chosen bCur hbCur hEC
        have hA_bσ : A.formSize ≤ Bσ := by
          have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
        have huv_bσ : u.formSize ≤ Bσ ∧ v.formSize ≤ Bσ := by
          simp [u, v, z3Col, FregeFormula.formSize]
          have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; have := hc.bp_le; omega
        let sC := z2StepCast (z2StepSch sL.1 (S.constOfH t) (z3_sigma3 A u v)
          (S.constOfH_bd t).1 (S.constOfH_bd t).2 (z3_sigma3_bd hA_bσ huv_bσ.1 huv_bσ.2)
          sL.2.2.2.1 le_rfl hc.mσ) le_rfl (z3_subst_constOfH t A u v)
        let sR := z3EmitRowSplitGo S hn hc hB0 hMlen i rest (chosen ++ [(j, t)])
          (fregeAnd A (z3H t u v)) sC.out
          (by simpa [List.append_assoc] using hvs)
          (by rw [List.length_append, List.length_singleton]
              have hlen' : chosen.length + (rest.length + 1) ≤ 8 := hlen
              omega)
          hAt_sz sC.maxF
          (fun k => let w := hVC k; ⟨Classical.choose w, sC.mono _ _ (sL.2.2.2.2.1 _ _ (Classical.choose_spec w))⟩)
          (fun p hp => by
            rcases List.mem_append.mp hp with hp0 | hp1
            · obtain ⟨idx, hidx⟩ := sL.2.2.2.2.2 p hp0
              exact ⟨idx, sC.mono _ _ hidx⟩
            · rw [List.mem_singleton.mp hp1]
              exact ⟨sC.out.lines.length - 1, sC.last⟩)
        { out := sR.out, lt := Nat.lt_of_le_of_lt (le_trans sL.2.1 sC.lt.le) sR.lt
          up := (by
            have h1 := sL.2.2.1; have h2 := sC.up; have h3 := sR.up
            have hch : chosen.length ≤ 8 := by simp only [List.length_cons] at hlen; omega
            have hml : chosen.length * (2 * S.L + 2) ≤ 16 * (S.L + 1) := by nlinarith
            omega),
          maxF := sR.maxF, mono := fun a χ ha => sR.mono a χ (sC.mono a χ (sL.2.2.2.2.1 a χ ha)), last := sR.last }
      let s0 := branch 0 b hb hValCols hEqs
      let s1 := branch 1 s0.out s0.maxF
        (fun k => let w := hValCols k; ⟨Classical.choose w, s0.mono _ _ (Classical.choose_spec w)⟩)
        (fun p hp => let w := hEqs p hp; ⟨Classical.choose w, s0.mono _ _ (Classical.choose_spec w)⟩)
      let s2 := branch 2 s1.out s1.maxF
        (fun k => let w := hValCols k; ⟨Classical.choose w, s1.mono _ _ (s0.mono _ _ (Classical.choose_spec w))⟩)
        (fun p hp => let w := hEqs p hp; ⟨Classical.choose w, s1.mono _ _ (s0.mono _ _ (Classical.choose_spec w))⟩)
      let wVj := hValCols j
      have hRsz : (z3Eq (z3BalSum ((rowSupport (explicitExpanderMat n) i).map z3Col))
          (z3Const (expanderMod3RHS n i))).formSize ≤ Bσ := by
        have hlen_r : (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
          have : (chosen.map Prod.fst ++ j :: rest).length ≤ 8 := by
            simp only [List.length_append, List.length_map, List.length_cons] at hlen ⊢; exact hlen
          rwa [hvs] at this
        have hbal := hc.bal_le ((rowSupport (explicitExpanderMat n) i).map z3Col)
          (by rw [List.length_map]; exact le_trans hlen_r (by omega))
          (fun P hP => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hP; rw [z3Col_max]; omega)
        have h1 := z3Eq_formSize (z3BalSum ((rowSupport (explicitExpanderMat n) i).map z3Col))
          (z3Const (N := 2 * n + 0) (expanderMod3RHS n i))
        have h2 := hc.bp_le; have h3 := Z3Ctx.const_le_bp (B0 := B0) (Mlen := Mlen) (N := 2 * n + 0)
          (expanderMod3RHS n i)
        omega
      let sCS := z3StepCaseSplit S hc s2.out s2.maxF A _ j (by omega) hRsz
        (Classical.choose wVj) (s0.out.lines.length - 1) (s1.out.lines.length - 1) (s2.out.lines.length - 1)
        (s2.mono _ _ (s1.mono _ _ (s0.mono _ _ (Classical.choose_spec wVj))))
        (s2.mono _ _ (s1.mono _ _ s0.last)) (s2.mono _ _ s1.last) s2.last
      { out := sCS.out
        lt := Nat.lt_trans s0.lt (Nat.lt_trans s1.lt (Nat.lt_trans s2.lt sCS.lt))
        up := z3_up_step (z3_up_step (z3_up_step s0.up s1.up le_rfl) s2.up le_rfl) sCS.up
          (Nat.add_le_add_left (by simpa only [List.length_cons] using z3_rowSplit_arith3 S.L rest.length) _)
        maxF := sCS.maxF
        mono := fun a χ ha => sCS.mono a χ (s2.mono a χ (s1.mono a χ (s0.mono a χ ha)))
        last := sCS.last }

/-- Emit balanced row-sum equation `z3BalSum ((rowSupport _ i).map z3Col) = expanderMod3RHS n i`
for row `i` of `expanderMod3CNF n`. -/
noncomputable def z3EmitRowEq (S : Z3Schemas) {n B0 Mlen Bσ Bline : Nat}
    (hn : 1 ≤ n) (hc : Z3Ctx S.M B0 Mlen Bσ Bline) (hB0 : 200 ≤ B0) (hMlen : 16 ≤ Mlen)
    (b : EFBuilder ((expanderMod3CNF n).map clauseToFrege) ([] : List (FregeFormula (2 * n + 0))))
    (hb : z2_efMaxForm b Bline) (i : Fin (2 * n))
    (hValCols : ∀ j : Fin n, ∃ idx, b.HasLine idx (z3Valid (z3Col j))) :
    Z2StepOut b (15000000 * (S.L + 6)) Bline
      (z3Eq (z3BalSum ((rowSupport (explicitExpanderMat n) i).map z3Col))
        (z3Const (expanderMod3RHS n i))) :=
  have hwt8 : (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
    by_cases hn8 : 8 ≤ n
    · exact explicitExpanderMat_rowWeight_le_8 n hn8 i
    · have := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
      dsimp only [rowSupport]; rw [List.length_finRange] at this; omega
  let sTop := z3StepId b hb (.falsum : FregeFormula (2 * n + 0))
    (by simp [FregeFormula.formSize]; have := hc.bline_le; have := hc.sm_pos; have := hc.bp_le
        have := Z3Ctx.b0_le_bp (B0 := B0) (Mlen := Mlen); have := hc.b0_ge3; nlinarith)
  let sSp := z3EmitRowSplitGo S hn hc hB0 hMlen i (rowSupport (explicitExpanderMat n) i) [] fregeTop
    sTop.out rfl (by simpa using hwt8) (by simp [fregeTop, FregeFormula.formSize]) sTop.maxF
    (fun j => let w := hValCols j; ⟨Classical.choose w, sTop.mono _ _ (Classical.choose_spec w)⟩)
    (fun _ h => nomatch h)
  let sMP := z2StepMP sSp.out sSp.maxF (sTop.out.lines.length - 1) (sSp.out.lines.length - 1)
    (sSp.mono _ _ sTop.last) sSp.last
    (hc.eq_le (hc.bal_le_bσ _ (by rw [List.length_map]; exact le_trans hwt8 (by omega))
      (fun P hP => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hP; rw [z3Col_max]; omega))
      (le_trans (Z3Ctx.const_le_bp _) hc.bp_le_bσ))
  have hpow8 : (3 ^ (rowSupport (explicitExpanderMat n) i).length * 2 - 1) ≤ 14000 := by
    have : 3 ^ (rowSupport (explicitExpanderMat n) i).length ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) hwt8
    have : (3 : Nat) ^ 8 = 6561 := by decide
    omega
  { out := sMP.out, lt := Nat.lt_trans sTop.lt (Nat.lt_trans sSp.lt sMP.lt),
    up := z3_up_step (z3_up_step sTop.up sSp.up le_rfl) sMP.up
      (Nat.add_le_add_left (by nlinarith [S.L_pos, hpow8]) _),
    maxF := sMP.maxF, mono := fun a χ ha => sMP.mono a χ (sSp.mono a χ (sTop.mono a χ ha)), last := sMP.last }

end PNP.ExtendedPolynomialCalculus
