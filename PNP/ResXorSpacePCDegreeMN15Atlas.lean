/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ResXorDLOAndOrderingLowerBounds
import PNP.ResXorSpoilerDuplicatorWidthSpace
import PNP.SokolovSplitExpanderAndMN15Core
import PNP.DAGResolutionVerifier
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis

/-!
# `[GK18]` `PC_{𝔽₂}` Degree Compiler, `FPHP_{n+1}^n` Linear `Res(⊕)` Space, & `GOR '24` Atlas

Formalizes Gryaznov–Ovcharov–Riazanov Section 4.1 (*ACM Trans. Comput. Theory*,
`doi:10.1145/3675415`; `arXiv:2404.08370v2`, `doi:10.48550/arXiv.2404.08370`) together with
the clocked `Type 0` Cook–Reckhow / `BinaryMachine` bridge and Peano-isolated synthesis:

1. **In-House `[GK18]` Compiler `Res(⊕) → PC_{𝔽₂}` (Theorem 4.8):** Constructively translates
   every `DAGResXorProof cnf` of width `w` into a `PCProof (ZMod 2)` refutation of degree at most
   `w + 1`, with zero external citations (`gk18_dagResXor_to_pcF2`).
2. **Polynomial-Calculus Degree to `Res(⊕)` Space (`Corollary 4.9`):** For any `r`-CNF formula
   `cnf`, every `PC_{𝔽₂}` degree lower bound `W` forces `W - r - 2 ≤ ResXorSemSpace` and
   `W - r - 2 ≤ ResXorSpace` (`cor_4_9_resXorSpace_ge_pcF2_deg`).
3. **Explicit `Ω(n)` `Res(⊕)` Space for Sparse & Dense `FPHP_{n+1}^n` (`Theorem 4.14`):**
   Instantiates live `SokolovSplitExpanderAndMN15Core.mn15_thm_4_10` over `ZMod 2` (`r = 12`,
   degree `≥ n / 80000 + 1`) to obtain `n / 80000 - 13 ≤ ResXorSpace` on
   `graphFPHPCNF (explicitBoundaryGraph n hn')` and lifts the bound via `resXorSemSpace_zeroRestrict`
   to dense `OntoAndBijectivePHPCore.fphpCNF n` for all `n ≥ 80000`.
4. **Clocked `Type 0` Verifiers, Unconditional Atlas, & Peano-Isolated Capstone:** Connects
   `dagResSystem` / `dagResVerifier`, `CorePolyTimeFn ↔ BMPolyTimeFn`, `CoNP_Q4_Model`, the
   Peano-free `GOR '24` atlas (`gor24_peano_free_unconditional_atlas`), and the Peano-isolated
   four-barrier capstone (`gor24_barrier_and_completeness_capstone`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResXorSpacePCDegreeMN15Atlas

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ResXorLinearAlgebraCore
open PNP.ResXorExtensibleSpaceCore
open PNP.ResXorDLOAndOrderingLowerBounds
open PNP.ResXorSpoilerDuplicatorWidthSpace
open PNP.AlgebraicProofCore
open PNP.SokolovSplitExpanderAndMN15Core

/-! ## Section 1: In-House `[GK18]` Compiler `Res(⊕) → PC_{𝔽₂}` (`GOR '24` Theorem 4.8) -/

section GK18Compiler

/-! ### Part 1A: Characteristic-`2` Polynomial Algebra and `linClausePoly` -/

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private theorem mvpoly_add_self {n : Nat} (p : MvPolynomial (Fin n) (ZMod 2)) : p + p = 0 := by
  have h : p + p = (2 : ZMod 2) • p := (two_smul (ZMod 2) p).symm
  rw [h, show (2 : ZMod 2) = 0 from rfl, zero_smul]

private theorem mvpoly_neg_eq_self {n : Nat} (p : MvPolynomial (Fin n) (ZMod 2)) : -p = p :=
  (add_eq_zero_iff_eq_neg.mp (mvpoly_add_self p)).symm

private theorem mvpoly_sub_eq_add {n : Nat} (p q : MvPolynomial (Fin n) (ZMod 2)) :
    p - q = p + q := by
  rw [sub_eq_add_neg, mvpoly_neg_eq_self q]

private theorem mvpoly_add_sq {n : Nat} (p q : MvPolynomial (Fin n) (ZMod 2)) :
    (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  calc
    (p + q) ^ 2 = p ^ 2 + (p * q + p * q) + q ^ 2 := by ring
    _ = p ^ 2 + 0 + q ^ 2 := by rw [mvpoly_add_self]
    _ = p ^ 2 + q ^ 2 := by rw [add_zero]

private theorem polyDeg_zero {R : Type} [CommRing R] {n : Nat} :
    polyDeg (0 : MvPolynomial (Fin n) R) = 0 := by
  simp [polyDeg]

private theorem polyDeg_one {R : Type} [CommRing R] {n : Nat} :
    polyDeg (1 : MvPolynomial (Fin n) R) = 0 := by
  simp [polyDeg]

private theorem polyDeg_add_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_mul_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_smul_le {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) : polyDeg (a • p) ≤ polyDeg p := by
  rw [Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add]; exact le_rfl)

private theorem polyDeg_boolAxiom {n : Nat} (i : Fin n) :
    polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ≤ 2 := by
  rw [sub_eq_add_neg]
  refine le_trans (polyDeg_add_le _ _) (max_le ?_ ?_)
  · have h2 : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 2 * 1 :=
      le_trans (MvPolynomial.totalDegree_pow _ 2) (Nat.mul_le_mul_left 2 (polyDeg_X_le i))
    exact h2
  · rw [polyDeg_neg]
    exact le_trans (polyDeg_X_le i) (by decide)

-- Polynomial representation of the Boolean partial sum over `xs : List (Fin n)` of linear form `v`.
private noncomputable def listFormPoly {n : Nat} (xs : List (Fin n)) (v : F2Vec n) :
    MvPolynomial (Fin n) (ZMod 2) :=
  xs.foldr (fun i acc => if v i then MvPolynomial.X i + acc else acc) 0

/-- Linear form polynomial `∑_{v i = true} X_i` over `ZMod 2`. -/
noncomputable def linFormPoly {n : Nat} (v : F2Vec n) : MvPolynomial (Fin n) (ZMod 2) :=
  listFormPoly (List.finRange n) v

/-- Affine polynomial encoding `linFormPoly l.vec + (if l.rhs then 1 else 0)` of `l : LinLit n`,
vanishing on Boolean assignments `x : Fin n → ZMod 2` iff `l` is satisfied. -/
noncomputable def linLitPoly {n : Nat} (l : LinLit n) : MvPolynomial (Fin n) (ZMod 2) :=
  linFormPoly l.vec + if l.rhs then 1 else 0

/-- Clause polynomial encoding `(C.map linLitPoly).prod` over `ZMod 2`. -/
noncomputable def linClausePoly {n : Nat} (C : LinClause n) : MvPolynomial (Fin n) (ZMod 2) :=
  (C.map linLitPoly).prod

private theorem listFormPoly_deg_le {n : Nat} :
    ∀ (xs : List (Fin n)) (v : F2Vec n), polyDeg (listFormPoly xs v) ≤ 1
  | [], _ => by simp [listFormPoly, polyDeg]
  | i :: is, v => by
      dsimp only [listFormPoly, List.foldr_cons]
      split_ifs
      · exact le_trans (polyDeg_add_le _ _) (max_le (polyDeg_X_le i) (listFormPoly_deg_le is v))
      · exact listFormPoly_deg_le is v

private theorem listFormPoly_add {n : Nat} :
    ∀ (xs : List (Fin n)) (u v : F2Vec n),
      listFormPoly xs (f2Add u v) = listFormPoly xs u + listFormPoly xs v
  | [], _, _ => by simp [listFormPoly]
  | i :: is, u, v => by
      have ih := listFormPoly_add is u v
      change (if f2Add u v i = true then MvPolynomial.X i + listFormPoly is (f2Add u v)
            else listFormPoly is (f2Add u v)) =
          (if u i = true then MvPolynomial.X i + listFormPoly is u else listFormPoly is u) +
          (if v i = true then MvPolynomial.X i + listFormPoly is v else listFormPoly is v)
      rw [ih]
      dsimp only [f2Add]
      by_cases hu : u i = true <;> by_cases hv : v i = true
      · simp only [hu, hv, Bool.xor_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        calc
          listFormPoly is u + listFormPoly is v =
              (MvPolynomial.X i + MvPolynomial.X i) + (listFormPoly is u + listFormPoly is v) := by
            rw [mvpoly_add_self, zero_add]
          _ = (MvPolynomial.X i + listFormPoly is u) + (MvPolynomial.X i + listFormPoly is v) := by
            ring
      · have hvf : v i = false := Bool.eq_false_iff.mpr hv
        simp only [hu, hvf, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
        ring
      · have huf : u i = false := Bool.eq_false_iff.mpr hu
        simp only [huf, hv, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
        ring
      · have huf : u i = false := Bool.eq_false_iff.mpr hu
        have hvf : v i = false := Bool.eq_false_iff.mpr hv
        simp only [huf, hvf, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]

private theorem listFormPoly_zero {n : Nat} :
    ∀ xs : List (Fin n), listFormPoly xs (f2Zero n) = 0
  | [] => rfl
  | _ :: is => listFormPoly_zero is

private theorem listFormPoly_unit {n : Nat} :
    ∀ (xs : List (Fin n)) (_hnd : xs.Nodup) (j : Fin n),
      (j ∈ xs → listFormPoly xs (f2Unit n j) = MvPolynomial.X j) ∧
      (j ∉ xs → listFormPoly xs (f2Unit n j) = 0)
  | [], _, j => ⟨fun h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | i :: is, hnd, j => by
      obtain ⟨hi_nin, his_nd⟩ := List.nodup_cons.mp hnd
      have ih := listFormPoly_unit is his_nd j
      change (j ∈ i :: is → (if f2Unit n j i = true then MvPolynomial.X i + listFormPoly is (f2Unit n j)
            else listFormPoly is (f2Unit n j)) = MvPolynomial.X j) ∧
          (j ∉ i :: is → (if f2Unit n j i = true then MvPolynomial.X i + listFormPoly is (f2Unit n j)
            else listFormPoly is (f2Unit n j)) = 0)
      by_cases hij : i = j
      · subst hij
        have hf : f2Unit n i i = true := by dsimp only [f2Unit]; exact decide_eq_true rfl
        rw [hf]
        simp only [↓reduceIte]
        rw [ih.2 hi_nin, add_zero]
        exact ⟨fun _ => rfl, fun hbad => False.elim (hbad List.mem_cons_self)⟩
      · have hf : f2Unit n j i = false := by dsimp only [f2Unit]; exact decide_eq_false hij
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro hmem
          rcases List.mem_cons.mp hmem with rfl | hjis
          · exact False.elim (hij rfl)
          · exact ih.1 hjis
        · intro hnot
          exact ih.2 fun hm => hnot (List.mem_cons_of_mem _ hm)

private theorem linFormPoly_add {n : Nat} (u v : F2Vec n) :
    linFormPoly (f2Add u v) = linFormPoly u + linFormPoly v :=
  listFormPoly_add (List.finRange n) u v

private theorem linFormPoly_zero {n : Nat} :
    linFormPoly (f2Zero n) = 0 :=
  listFormPoly_zero (List.finRange n)

private theorem linFormPoly_unit {n : Nat} (j : Fin n) :
    linFormPoly (f2Unit n j) = MvPolynomial.X j :=
  (listFormPoly_unit (List.finRange n) (List.nodup_finRange n) j).1 (List.mem_finRange j)

/-- Total polynomial degree of `linFormPoly v` is at most `1`. -/
theorem polyDeg_linFormPoly_le {n : Nat} (v : F2Vec n) : polyDeg (linFormPoly v) ≤ 1 :=
  listFormPoly_deg_le (List.finRange n) v

/-- Total polynomial degree of `linLitPoly l` is at most `1`. -/
theorem polyDeg_linLitPoly_le {n : Nat} (l : LinLit n) : polyDeg (linLitPoly l) ≤ 1 := by
  dsimp only [linLitPoly]
  refine le_trans (polyDeg_add_le _ _) (max_le (polyDeg_linFormPoly_le l.vec) ?_)
  split_ifs
  · rw [polyDeg_one]; exact Nat.zero_le 1
  · rw [polyDeg_zero]; exact Nat.zero_le 1

/-- Total polynomial degree of `linClausePoly C` is at most `C.length`. -/
theorem polyDeg_linClausePoly_le {n : Nat} (C : LinClause n) : polyDeg (linClausePoly C) ≤ C.length := by
  dsimp only [linClausePoly]
  induction C with
  | nil => simp [polyDeg]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hl := polyDeg_linLitPoly_le l
      exact le_trans (polyDeg_mul_le _ _) (by omega)

/-- Exact equality `linLitPoly (litToLinLit l) = litPoly (ZMod 2) l`. -/
theorem linLitPoly_litToLinLit {n : Nat} (l : Lit n) :
    linLitPoly (litToLinLit l) = litPoly (ZMod 2) l := by
  rcases l with ⟨v, b⟩
  cases b
  · simp [linLitPoly, litToLinLit, linFormPoly_unit, litPoly]
  · simp [linLitPoly, litToLinLit, linFormPoly_unit, litPoly, mvpoly_sub_eq_add, add_comm]

/-- Exact equality `linClausePoly (clauseToLinClause C) = clausePoly (ZMod 2) C`. -/
theorem linClausePoly_clauseToLinClause {n : Nat} (C : Clause n) :
    linClausePoly (clauseToLinClause C) = clausePoly (ZMod 2) C := by
  dsimp only [linClausePoly, clauseToLinClause, clausePoly]
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => linLitPoly_litToLinLit l

/-- Negating a linear literal adds `1` in `ZMod 2`: `linLitPoly l.neg = linLitPoly l + 1`. -/
theorem linLitPoly_neg {n : Nat} (l : LinLit n) :
    linLitPoly l.neg = linLitPoly l + 1 := by
  dsimp only [linLitPoly, LinLit.neg]
  cases l.rhs
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [add_assoc, mvpoly_add_self (1 : MvPolynomial (Fin n) (ZMod 2)), add_zero]

/-- Adding two linear literals sums their polynomials in `ZMod 2`. -/
theorem linLitPoly_add {n : Nat} (l₁ l₂ : LinLit n) :
    linLitPoly (l₁.add l₂) = linLitPoly l₁ + linLitPoly l₂ := by
  dsimp only [linLitPoly, LinLit.add]
  rw [linFormPoly_add]
  cases l₁.rhs <;> cases l₂.rhs
  · change linFormPoly l₁.vec + linFormPoly l₂.vec + 0 =
        (linFormPoly l₁.vec + 0) + (linFormPoly l₂.vec + 0)
    ring
  · change linFormPoly l₁.vec + linFormPoly l₂.vec + 1 =
        (linFormPoly l₁.vec + 0) + (linFormPoly l₂.vec + 1)
    ring
  · change linFormPoly l₁.vec + linFormPoly l₂.vec + 1 =
        (linFormPoly l₁.vec + 1) + (linFormPoly l₂.vec + 0)
    ring
  · change linFormPoly l₁.vec + linFormPoly l₂.vec + 0 =
        (linFormPoly l₁.vec + 1) + (linFormPoly l₂.vec + 1)
    rw [add_zero]
    calc
      linFormPoly l₁.vec + linFormPoly l₂.vec =
          linFormPoly l₁.vec + linFormPoly l₂.vec + (1 + 1) := by
        rw [mvpoly_add_self (1 : MvPolynomial (Fin n) (ZMod 2)), add_zero]
      _ = (linFormPoly l₁.vec + 1) + (linFormPoly l₂.vec + 1) := by ring

/-- Polynomial of `linNegSum S` equals the sum of negated literal polynomials `∑_{d ∈ S} linLitPoly d.neg`. -/
theorem linLitPoly_linNegSum {n : Nat} (S : LinClause n) :
    linLitPoly (linNegSum S) = (S.map fun d => linLitPoly d.neg).sum := by
  induction S with
  | nil => simp [linNegSum, linLitPoly, linFormPoly_zero]
  | cons d ds ih =>
      simp only [linNegSum, linLitPoly_add, ih, List.map_cons, List.sum_cons, add_comm]

private theorem linClausePoly_perm {n : Nat} {C₁ C₂ : LinClause n} (h : C₁.Perm C₂) :
    linClausePoly C₁ = linClausePoly C₂ :=
  (h.map linLitPoly).prod_eq

private theorem linClausePoly_erase {n : Nat} {d : LinLit n} {C : LinClause n} (hd : d ∈ C) :
    linClausePoly C = linLitPoly d * linClausePoly (C.erase d) := by
  have hp : C.Perm (d :: C.erase d) := List.perm_cons_erase hd
  rw [linClausePoly_perm hp]
  rfl

private noncomputable def listBoolXor {n : Nat} (xs : List (Fin n)) (v : F2Vec n) :
    MvPolynomial (Fin n) (ZMod 2) :=
  xs.foldr (fun i acc => if v i then (MvPolynomial.X i ^ 2 - MvPolynomial.X i) + acc else acc) 0

private theorem listBoolXor_deg_le {n : Nat} :
    ∀ (xs : List (Fin n)) (v : F2Vec n), polyDeg (listBoolXor xs v) ≤ 2
  | [], _ => by simp [listBoolXor, polyDeg]
  | i :: is, v => by
      dsimp only [listBoolXor, List.foldr_cons]
      split_ifs
      · exact le_trans (polyDeg_add_le _ _)
          (max_le (polyDeg_boolAxiom i) (listBoolXor_deg_le is v))
      · exact listBoolXor_deg_le is v

private theorem listFormPoly_sq_add_self {n : Nat} :
    ∀ (xs : List (Fin n)) (v : F2Vec n),
      listFormPoly xs v ^ 2 + listFormPoly xs v = listBoolXor xs v
  | [], _ => by simp [listFormPoly, listBoolXor]
  | i :: is, v => by
      have ih := listFormPoly_sq_add_self is v
      change (if v i = true then MvPolynomial.X i + listFormPoly is v else listFormPoly is v) ^ 2 +
            (if v i = true then MvPolynomial.X i + listFormPoly is v else listFormPoly is v) =
          (if v i = true then (MvPolynomial.X i ^ 2 - MvPolynomial.X i) + listBoolXor is v
            else listBoolXor is v)
      split_ifs
      · rw [mvpoly_add_sq, ← ih, mvpoly_sub_eq_add (MvPolynomial.X i ^ 2)]
        ring
      · exact ih

private theorem linLitPoly_mul_neg_eq {n : Nat} (l : LinLit n) :
    linLitPoly l * linLitPoly l.neg = listBoolXor (List.finRange n) l.vec := by
  rw [linLitPoly_neg]
  have hsq : linLitPoly l * (linLitPoly l + 1) =
      linFormPoly l.vec ^ 2 + linFormPoly l.vec := by
    dsimp only [linLitPoly]
    cases l.rhs
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; ring
    · simp only [↓reduceIte]
      calc
        (linFormPoly l.vec + 1) * (linFormPoly l.vec + 1 + 1) =
            (linFormPoly l.vec + 1) * linFormPoly l.vec := by
          rw [add_assoc (linFormPoly l.vec) 1 1, mvpoly_add_self, add_zero]
        _ = linFormPoly l.vec ^ 2 + linFormPoly l.vec := by ring
  rw [hsq]
  exact listFormPoly_sq_add_self (List.finRange n) l.vec

private theorem linLitPoly_sq_eq {n : Nat} (l : LinLit n) :
    linLitPoly l * linLitPoly l = linLitPoly l + listBoolXor (List.finRange n) l.vec := by
  rw [← linLitPoly_mul_neg_eq, linLitPoly_neg]
  calc
    linLitPoly l * linLitPoly l =
        linLitPoly l * linLitPoly l + (linLitPoly l + linLitPoly l) := by
      rw [mvpoly_add_self, add_zero]
    _ = linLitPoly l + linLitPoly l * (linLitPoly l + 1) := by ring

/-! ### Part 1B: Degree-Bounded `PCProof (ZMod 2)` Builder Infrastructure -/

private theorem pcLinesAux_length {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (acc : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)),
      (pcLinesAux axioms acc steps).length = acc.length + steps.length
  | acc, [] => by simp [pcLinesAux]
  | acc, s :: ss => by
      dsimp only [pcLinesAux]
      rw [pcLinesAux_length axioms (acc ++ [pcEvalStep axioms acc s]) ss]
      simp [List.length_cons]; omega

private theorem pcLinesAux_append {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (s₁ s₂ : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [List.cons_append, pcLinesAux]
      exact ih (acc ++ [pcEvalStep axioms acc s])

private theorem pcLines_append_single {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) (s : PCStep R n) :
    pcLines axioms (steps ++ [s]) =
      pcLines axioms steps ++ [pcEvalStep axioms (pcLines axioms steps) s] := by
  dsimp only [pcLines]
  rw [pcLinesAux_append]
  rfl

private theorem pcLines_length {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) :
    (pcLines axioms steps).length = steps.length := by
  dsimp only [pcLines]
  rw [pcLinesAux_length axioms [] steps, List.length_nil, Nat.zero_add]

private theorem list_getD_eq_of_getElem? {α : Type} {xs : List α} {idx : Nat} {a d : α}
    (h : xs[idx]? = some a) : xs.getD idx d = a := by
  have hlt : idx < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

@[simp] private noncomputable def pcLine? {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) (i : Nat) :
    Option (MvPolynomial (Fin n) R) :=
  let ls := pcLines axioms steps
  ls[i]?

@[simp] private def listAt? {α : Type} (xs : List α) (i : Nat) : Option α :=
  xs[i]?

private theorem list_getD_eq_of_pcLine? {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {steps : List (PCStep R n)} {idx : Nat}
    {a d : MvPolynomial (Fin n) R} (h : pcLine? axioms steps idx = some a) :
    (pcLines axioms steps).getD idx d = a :=
  list_getD_eq_of_getElem? h

/-- Degree-bounded prefix of a `PCProof` over `ZMod 2`. -/
private structure PCBuild {n : Nat} (axioms : List (MvPolynomial (Fin n) (ZMod 2))) (D : Nat) where
  steps : List (PCStep (ZMod 2) n)
  deg_le : ∀ p ∈ pcLines axioms steps, polyDeg p ≤ D

private noncomputable def PCBuild.empty {n : Nat}
    (axioms : List (MvPolynomial (Fin n) (ZMod 2))) (D : Nat) : PCBuild axioms D :=
  ⟨[], fun _ h => by cases h⟩

private noncomputable def PCBuild.lift {n D₁ D₂ : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (h : D₁ ≤ D₂) (b : PCBuild axioms D₁) :
    PCBuild axioms D₂ :=
  ⟨b.steps, fun p hp => le_trans (b.deg_le p hp) h⟩

private noncomputable def PCBuild.push {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (b : PCBuild axioms D)
    (s : PCStep (ZMod 2) n)
    (hdeg : polyDeg (pcEvalStep axioms (pcLines axioms b.steps) s) ≤ D) :
    { p : PCBuild axioms D × Nat //
      p.1.steps = b.steps ++ [s] ∧
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms p.1.steps i = some q) ∧
      pcLine? axioms p.1.steps p.2 =
        some (pcEvalStep axioms (pcLines axioms b.steps) s) } := by
  let q := pcEvalStep axioms (pcLines axioms b.steps) s
  let steps' := b.steps ++ [s]
  have hlines' : pcLines axioms steps' = pcLines axioms b.steps ++ [q] :=
    pcLines_append_single axioms b.steps s
  have hdeg' : ∀ p ∈ pcLines axioms steps', polyDeg p ≤ D := by
    intro p hp
    rw [hlines'] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact b.deg_le p h1
    · rcases List.mem_singleton.mp h2 with rfl
      exact hdeg
  refine ⟨(⟨steps', hdeg'⟩, b.steps.length), rfl, fun i r hi => ?_, ?_⟩
  · dsimp only [pcLine?] at hi ⊢
    rw [hlines']
    have hlt : i < (pcLines axioms b.steps).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
      cases hi
    rw [List.getElem?_append_left hlt]
    exact hi
  · dsimp only [pcLine?]
    rw [hlines']
    have hlen : (pcLines axioms b.steps).length = b.steps.length :=
      pcLines_length axioms b.steps
    rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self]
    rfl

private noncomputable def pcPushZero {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (b : PCBuild axioms D) :
    { p : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms p.1.steps i = some q) ∧
      pcLine? axioms p.1.steps p.2 = some 0 } := by
  have hev : pcEvalStep axioms (pcLines axioms b.steps) (.lincomb (0 : ZMod 2) 0 0 0) = 0 := by
    simp [pcEvalStep]
  obtain ⟨⟨b', idx⟩, _, hpres, hget⟩ :=
    b.push (.lincomb 0 0 0 0) (by rw [hev, polyDeg_zero]; exact Nat.zero_le D)
  exact ⟨(b', idx), hpres, by rw [hev] at hget; exact hget⟩

private noncomputable def pcPushAdd {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (b : PCBuild axioms D)
    {i₁ i₂ : Nat} {p₁ p₂ : MvPolynomial (Fin n) (ZMod 2)}
    (h1 : pcLine? axioms b.steps i₁ = some p₁)
    (h2 : pcLine? axioms b.steps i₂ = some p₂)
    (hdeg : polyDeg (p₁ + p₂) ≤ D) :
    { p : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms p.1.steps i = some q) ∧
      pcLine? axioms p.1.steps p.2 = some (p₁ + p₂) } := by
  have hev : pcEvalStep axioms (pcLines axioms b.steps) (.lincomb (1 : ZMod 2) i₁ 1 i₂) = p₁ + p₂ := by
    dsimp only [pcEvalStep]
    rw [list_getD_eq_of_pcLine? h1, list_getD_eq_of_pcLine? h2, one_smul, one_smul]
  obtain ⟨⟨b', idx⟩, _, hpres, hget⟩ := b.push (.lincomb 1 i₁ 1 i₂) (by rw [hev]; exact hdeg)
  exact ⟨(b', idx), hpres, by rw [hev] at hget; exact hget⟩

private noncomputable def pcPushAxiom {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (b : PCBuild axioms D)
    (j : Nat) (hj : j < axioms.length) (hdeg : polyDeg axioms[j] ≤ D) :
    { p : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms p.1.steps i = some q) ∧
      pcLine? axioms p.1.steps p.2 = some axioms[j] } := by
  have hev : pcEvalStep axioms (pcLines axioms b.steps) (.axiomStep j) = axioms[j] := by
    dsimp only [pcEvalStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  obtain ⟨⟨b', idx⟩, _, hpres, hget⟩ := b.push (.axiomStep j) (by rw [hev]; exact hdeg)
  exact ⟨(b', idx), hpres, by rw [hev] at hget; exact hget⟩

private noncomputable def pcMulListForm {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} :
    ∀ (xs : List (Fin n)) (v : F2Vec n) (b : PCBuild axioms D)
      (pIdx : Nat) (p : MvPolynomial (Fin n) (ZMod 2)),
      pcLine? axioms b.steps pIdx = some p →
      (p = 0 ∨ polyDeg p + 1 ≤ D) →
      { r : PCBuild axioms D × Nat //
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2 = some (listFormPoly xs v * p) }
  | [], v, b, _, p, _, _ => by
      obtain ⟨r, hpres, hget⟩ := pcPushZero b
      exact ⟨r, hpres, by simpa [listFormPoly] using hget⟩
  | i :: is, v, b, pIdx, p, hp, hdeg => by
      obtain ⟨⟨b1, accIdx⟩, hpres1, hget1⟩ := pcMulListForm is v b pIdx p hp hdeg
      by_cases hvi : v i = true
      · have hp1 := hpres1 pIdx p hp
        have hmul_ev : pcEvalStep axioms (pcLines axioms b1.steps) (.mulVar pIdx i) =
            MvPolynomial.X i * p := by
          dsimp only [pcEvalStep]
          rw [list_getD_eq_of_pcLine? hp1]
        have hmul_deg : polyDeg (MvPolynomial.X i * p) ≤ D := by
          rcases hdeg with rfl | hdp
          · simp [polyDeg_zero]
          · have hxi : polyDeg (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ≤ 1 := polyDeg_X_le i
            have hm := polyDeg_mul_le (MvPolynomial.X i) p
            omega
        obtain ⟨⟨b2, mulIdx⟩, _, hpres2, hget2⟩ := b1.push (.mulVar pIdx i) (by rw [hmul_ev]; exact hmul_deg)
        have hget2' : pcLine? axioms b2.steps mulIdx = some (MvPolynomial.X i * p) := by
          rw [hmul_ev] at hget2; exact hget2
        have hget1' := hpres2 accIdx _ hget1
        have hsum_deg : polyDeg (MvPolynomial.X i * p + listFormPoly is v * p) ≤ D := by
          rcases hdeg with rfl | hdp
          · simp [polyDeg_zero]
          · have hlf := listFormPoly_deg_le is v
            have hm := polyDeg_mul_le (listFormPoly is v) p
            exact le_trans (polyDeg_add_le _ _) (max_le hmul_deg (by omega))
        obtain ⟨⟨b3, outIdx⟩, hpres3, hget3⟩ := pcPushAdd b2 hget2' hget1' hsum_deg
        have heq : MvPolynomial.X i * p + listFormPoly is v * p = listFormPoly (i :: is) v * p := by
          dsimp only [listFormPoly, List.foldr_cons]
          rw [hvi]
          simp only [↓reduceIte]
          ring
        rw [heq] at hget3
        exact ⟨(b3, outIdx), fun j q hq => hpres3 j q (hpres2 j q (hpres1 j q hq)), hget3⟩
      · have hvf : v i = false := Bool.eq_false_iff.mpr hvi
        have heq : listFormPoly (i :: is) v * p = listFormPoly is v * p := by
          dsimp only [listFormPoly, List.foldr_cons]; rw [hvf]; rfl
        rw [heq]
        exact ⟨(b1, accIdx), hpres1, hget1⟩

private noncomputable def pcMulLinLit {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (b : PCBuild axioms D)
    (l : LinLit n) (pIdx : Nat) (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : pcLine? axioms b.steps pIdx = some p)
    (hdeg : p = 0 ∨ polyDeg p + 1 ≤ D) :
    { r : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2 = some (linLitPoly l * p) } := by
  obtain ⟨⟨b1, fIdx⟩, hpres1, hget1⟩ := pcMulListForm (List.finRange n) l.vec b pIdx p hp hdeg
  have hget1' : pcLine? axioms b1.steps fIdx = some (linFormPoly l.vec * p) := hget1
  by_cases hr : l.rhs = true
  · have hp1 := hpres1 pIdx p hp
    have hsum_deg : polyDeg (linFormPoly l.vec * p + p) ≤ D := by
      rcases hdeg with rfl | hdp
      · simp [polyDeg_zero]
      · have hlf := polyDeg_linFormPoly_le l.vec
        have hm := polyDeg_mul_le (linFormPoly l.vec) p
        exact le_trans (polyDeg_add_le _ _) (max_le (by omega) (by omega))
    obtain ⟨⟨b2, outIdx⟩, hpres2, hget2⟩ := pcPushAdd b1 hget1' hp1 hsum_deg
    have heq : linFormPoly l.vec * p + p = linLitPoly l * p := by
      dsimp only [linLitPoly]; rw [hr]; simp only [↓reduceIte]; ring
    rw [heq] at hget2
    exact ⟨(b2, outIdx), fun i q hq => hpres2 i q (hpres1 i q hq), hget2⟩
  · have hrf : l.rhs = false := Bool.eq_false_iff.mpr hr
    have heq : linFormPoly l.vec * p = linLitPoly l * p := by
      dsimp only [linLitPoly]; rw [hrf]; simp
    rw [heq] at hget1'
    exact ⟨(b1, fIdx), hpres1, hget1'⟩

private noncomputable def pcMulLinClause {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} :
    ∀ (L : LinClause n) (b : PCBuild axioms D)
      (pIdx : Nat) (p : MvPolynomial (Fin n) (ZMod 2)),
      pcLine? axioms b.steps pIdx = some p →
      (p = 0 ∨ polyDeg p + L.length ≤ D) →
      { r : PCBuild axioms D × Nat //
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2 = some (linClausePoly L * p) }
  | [], b, pIdx, p, hp, _ =>
      ⟨(b, pIdx), fun _ _ hq => hq, by simpa [linClausePoly] using hp⟩
  | l :: ls, b, pIdx, p, hp, hdeg => by
      have hdeg1 : p = 0 ∨ polyDeg p + 1 ≤ D := by
        rcases hdeg with rfl | hdp
        · exact Or.inl rfl
        · exact Or.inr (by simp only [List.length_cons] at hdp; omega)
      obtain ⟨⟨b1, p1Idx⟩, hpres1, hget1⟩ := pcMulLinLit b l pIdx p hp hdeg1
      have hdeg2 : linLitPoly l * p = 0 ∨ polyDeg (linLitPoly l * p) + ls.length ≤ D := by
        rcases hdeg with rfl | hdp
        · exact Or.inl (by simp)
        · exact Or.inr (by
            have hl := polyDeg_linLitPoly_le l
            have hm := polyDeg_mul_le (linLitPoly l) p
            simp only [List.length_cons] at hdp
            omega)
      obtain ⟨⟨b2, outIdx⟩, hpres2, hget2⟩ := pcMulLinClause ls b1 p1Idx (linLitPoly l * p) hget1 hdeg2
      have heq : linClausePoly ls * (linLitPoly l * p) = linClausePoly (l :: ls) * p := by
        dsimp only [linClausePoly]
        rw [List.map_cons, List.prod_cons]
        ring
      rw [heq] at hget2
      exact ⟨(b2, outIdx), fun i q hq => hpres2 i q (hpres1 i q hq), hget2⟩

private noncomputable def pcBuildListBoolXor {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} :
    ∀ (xs : List (Fin n)) (v : F2Vec n) (b : PCBuild axioms D),
      (v ≠ f2Zero n → 2 ≤ D) →
      { r : PCBuild axioms D × Nat //
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2 = some (listBoolXor xs v) ∧
        (listBoolXor xs v = 0 ∨ polyDeg (listBoolXor xs v) ≤ 2) }
  | [], _, b, _ => by
      obtain ⟨⟨b', idx⟩, hpres, hget⟩ := pcPushZero b
      exact ⟨(b', idx), hpres, by simpa [listBoolXor] using hget, Or.inl rfl⟩
  | i :: is, v, b, h2D => by
      by_cases hvi : v i = true
      · have hne0 : v ≠ f2Zero n := fun heq => by
          have hv0 : v i = false := by rw [heq]; rfl
          rw [hv0] at hvi; cases hvi
        have h2 : 2 ≤ D := h2D hne0
        obtain ⟨⟨b1, accIdx⟩, hpres1, hget1, _⟩ := pcBuildListBoolXor is v b h2D
        have hbool_ev : pcEvalStep axioms (pcLines axioms b1.steps) (.boolStep i) =
            MvPolynomial.X i ^ 2 - MvPolynomial.X i := rfl
        obtain ⟨⟨b2, bIdx⟩, _, hpres2, hget2⟩ :=
          b1.push (.boolStep i) (le_trans (polyDeg_boolAxiom i) h2)
        have hget2' : pcLine? axioms b2.steps bIdx =
            some (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
          rw [hbool_ev] at hget2; exact hget2
        have hget1' := hpres2 accIdx _ hget1
        have hsum_deg : polyDeg ((MvPolynomial.X i ^ 2 - MvPolynomial.X i) + listBoolXor is v) ≤ D :=
          le_trans (polyDeg_add_le _ _)
            (max_le (le_trans (polyDeg_boolAxiom i) h2) (le_trans (listBoolXor_deg_le is v) h2))
        obtain ⟨⟨b3, outIdx⟩, hpres3, hget3⟩ := pcPushAdd b2 hget2' hget1' hsum_deg
        have heq : (MvPolynomial.X i ^ 2 - MvPolynomial.X i) + listBoolXor is v =
            listBoolXor (i :: is) v := by
          dsimp only [listBoolXor, List.foldr_cons]; rw [hvi]; rfl
        rw [heq] at hget3
        exact ⟨(b3, outIdx), fun j q hq => hpres3 j q (hpres2 j q (hpres1 j q hq)),
          hget3, Or.inr (listBoolXor_deg_le (i :: is) v)⟩
      · have hvf : v i = false := Bool.eq_false_iff.mpr hvi
        obtain ⟨⟨b1, outIdx⟩, hpres1, hget1, hord⟩ := pcBuildListBoolXor is v b h2D
        have heq : listBoolXor (i :: is) v = listBoolXor is v := by
          dsimp only [listBoolXor, List.foldr_cons]; rw [hvf]; rfl
        rw [← heq] at hget1 hord
        exact ⟨(b1, outIdx), hpres1, hget1, hord⟩

private noncomputable def pcBuildQ {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (l : LinLit n) (b : PCBuild axioms D)
    (h2D : l.vec ≠ f2Zero n → 2 ≤ D) :
    { r : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2 = some (linLitPoly l * linLitPoly l.neg) ∧
      (linLitPoly l * linLitPoly l.neg = 0 ∨ polyDeg (linLitPoly l * linLitPoly l.neg) ≤ 2) } := by
  obtain ⟨⟨b', idx⟩, hpres, hget, hord⟩ := pcBuildListBoolXor (List.finRange n) l.vec b h2D
  rw [← linLitPoly_mul_neg_eq l] at hget hord
  exact ⟨(b', idx), hpres, hget, hord⟩

private noncomputable def pcMulQClause {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (b : PCBuild axioms D)
    (d : LinLit n) (L : LinClause n)
    (hD : d.vec ≠ f2Zero n → 2 + L.length ≤ D) :
    { r : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2 =
        some (linClausePoly L * (linLitPoly d * linLitPoly d.neg)) } := by
  obtain ⟨⟨b1, qIdx⟩, hpres1, hget1, hord⟩ :=
    pcBuildQ d b (fun hne => Nat.le_trans (Nat.le_add_right 2 L.length) (hD hne))
  have hdeg : linLitPoly d * linLitPoly d.neg = 0 ∨
      polyDeg (linLitPoly d * linLitPoly d.neg) + L.length ≤ D := by
    by_cases hv : d.vec = f2Zero n
    · left
      rw [linLitPoly_mul_neg_eq, hv]
      have hz : ∀ xs : List (Fin n), listBoolXor xs (f2Zero n) = 0 := fun xs => by
        induction xs with
        | nil => rfl
        | cons _ _ ih => exact ih
      exact hz (List.finRange n)
    · right
      rcases hord with h0 | hd
      · rw [h0, polyDeg_zero]; have := hD hv; omega
      · exact Nat.le_trans (Nat.add_le_add_right hd L.length) (hD hv)
  obtain ⟨⟨b2, outIdx⟩, hpres2, hget2⟩ :=
    pcMulLinClause L b1 qIdx (linLitPoly d * linLitPoly d.neg) hget1 hdeg
  exact ⟨(b2, outIdx), fun i q hq => hpres2 i q (hpres1 i q hq), hget2⟩

/-! ### Part 1C: Tautology, Duplicate Collapse, Weakening (`weaken`), and Resolution (`resolve`) -/

private noncomputable def pcCompileTautSum {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C : LinClause n) :
    ∀ (S : LinClause n) (b : PCBuild axioms D),
      (∀ d ∈ S, d ∈ C) →
      C.length + 1 ≤ D →
      { r : PCBuild axioms D × Nat //
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2 =
          some ((S.map fun d => linLitPoly d.neg * linClausePoly C).sum) }
  | [], b, _, _ => by
      obtain ⟨r, hpres, hget⟩ := pcPushZero b
      exact ⟨r, hpres, by simpa using hget⟩
  | d :: ds, b, hsub, hCD => by
      have hdC : d ∈ C := hsub d List.mem_cons_self
      have hlenC : 1 ≤ C.length := List.length_pos_of_mem hdC
      have heLen : (C.erase d).length + 1 = C.length := by
        have hp := (List.perm_cons_erase hdC).length_eq
        simp only [List.length_cons] at hp
        omega
      have hQ : d.vec ≠ f2Zero n → 2 + (C.erase d).length ≤ D := fun _ => by omega
      obtain ⟨⟨b1, tIdx⟩, hpres1, hget1⟩ := pcMulQClause b d (C.erase d) hQ
      have hfact : linClausePoly (C.erase d) * (linLitPoly d * linLitPoly d.neg) =
          linLitPoly d.neg * linClausePoly C := by
        rw [linClausePoly_erase hdC]; ring
      rw [hfact] at hget1
      obtain ⟨⟨b2, restIdx⟩, hpres2, hget2⟩ :=
        pcCompileTautSum C ds b1 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hCD
      have hget1' := hpres2 tIdx _ hget1
      have hsum_deg : polyDeg (linLitPoly d.neg * linClausePoly C +
          (ds.map fun e => linLitPoly e.neg * linClausePoly C).sum) ≤ D := by
        have hfold : ∀ ts : LinClause n,
            polyDeg (ts.map fun e => linLitPoly e.neg * linClausePoly C).sum ≤ C.length + 1 := by
          intro ts
          induction ts with
          | nil => simp [polyDeg_zero]
          | cons e es ih =>
              simp only [List.map_cons, List.sum_cons]
              refine le_trans (polyDeg_add_le _ _) (max_le ?_ ih)
              have h1 := polyDeg_linLitPoly_le e.neg
              have h2 := polyDeg_linClausePoly_le C
              have h3 := polyDeg_mul_le (linLitPoly e.neg) (linClausePoly C)
              omega
        have hd_deg : polyDeg (linLitPoly d.neg * linClausePoly C) ≤ C.length + 1 := by
          have h1 := polyDeg_linLitPoly_le d.neg
          have h2 := polyDeg_linClausePoly_le C
          have h3 := polyDeg_mul_le (linLitPoly d.neg) (linClausePoly C)
          omega
        exact le_trans (polyDeg_add_le _ _) (max_le (le_trans hd_deg hCD) (le_trans (hfold ds) hCD))
      obtain ⟨⟨b3, outIdx⟩, hpres3, hget3⟩ := pcPushAdd b2 hget1' hget2 hsum_deg
      exact ⟨(b3, outIdx), fun i q hq => hpres3 i q (hpres2 i q (hpres1 i q hq)),
        by simpa [List.map_cons, List.sum_cons] using hget3⟩

private noncomputable def pcCompileTaut {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C S : LinClause n)
    (ht : isLinTautCert C S = true) (b : PCBuild axioms D) (hCD : C.length + 1 ≤ D) :
    { r : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2 = some (linClausePoly C) } := by
  have hsub : ∀ d ∈ S, d ∈ C := fun d hd => by
    dsimp only [isLinTautCert] at ht
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).1 d hd)
  have hsum : linNegSum S = ⟨f2Zero n, true⟩ := by
    dsimp only [isLinTautCert] at ht
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
  have hsum1 : (S.map fun d => linLitPoly d.neg).sum = 1 := by
    rw [← linLitPoly_linNegSum, hsum]
    simp [linLitPoly, linFormPoly_zero]
  have hid : (S.map fun d => linLitPoly d.neg * linClausePoly C).sum = linClausePoly C := by
    have hmul_sum : ∀ ts : LinClause n,
        (ts.map fun d => linLitPoly d.neg * linClausePoly C).sum =
          (ts.map fun d => linLitPoly d.neg).sum * linClausePoly C := fun ts => by
      induction ts with
      | nil => simp
      | cons d ds ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmul_sum S, hsum1, one_mul]
  obtain ⟨r, hpres, hget⟩ := pcCompileTautSum C S b hsub hCD
  rw [hid] at hget
  exact ⟨r, hpres, hget⟩

private theorem list_count_add_one_of_mem {α : Type} [DecidableEq α] (x : α)
    (xs : List α) (hx : x ∈ xs) : 1 ≤ xs.count x :=
  Nat.succ_le_of_lt (List.count_pos_iff.mpr hx)

private theorem list_append_cons_perm {α : Type} (x : α) (xs ys : List α) :
    (xs ++ x :: ys).Perm (x :: (xs ++ ys)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (List.Perm.cons a ih).trans (List.Perm.swap x a (as ++ ys))

private noncomputable def pcCollapseLoop {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} :
    ∀ (todo done : LinClause n) (b : PCBuild axioms D)
      (idx : Nat),
      done.Nodup →
      done.length + todo.length ≤ D →
      pcLine? axioms b.steps idx = some (linClausePoly (done ++ todo)) →
      { r : PCBuild axioms D × Nat × LinClause n //
        r.2.2.Nodup ∧
        (∀ e : LinLit n, e ∈ r.2.2 ↔ e ∈ done ++ todo) ∧
        r.2.2.length ≤ done.length + todo.length ∧
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2.1 = some (linClausePoly r.2.2) }
  | [], done, b, idx, hnd, hlen, hget =>
      ⟨(b, idx, done), hnd, fun e => by simp, by simp, fun _ _ h => h, by simpa using hget⟩
  | d :: rest, done, b, idx, hnd, hlen, hget => by
      by_cases hdin : d ∈ done ++ rest
      · let rem := done ++ rest
        have hd_rem : d ∈ rem := hdin
        have hlen_rem : rem.length = done.length + rest.length := List.length_append
        have hlen_er : (rem.erase d).length + 1 = rem.length := by
          have hp := (List.perm_cons_erase hd_rem).length_eq
          simp only [List.length_cons] at hp
          omega
        have hQ : d.vec ≠ f2Zero n → 2 + (rem.erase d).length ≤ D := fun _ => by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨⟨b1, errIdx⟩, hpres1, hget1⟩ := pcMulQClause b d (rem.erase d) hQ
        have hidx1 := hpres1 idx _ hget
        have hperm : (done ++ d :: rest).Perm (d :: rem) :=
          list_append_cons_perm d done rest
        have hid1 : linClausePoly (done ++ d :: rest) =
            linLitPoly d * linLitPoly d * linClausePoly (rem.erase d) := by
          rw [linClausePoly_perm hperm, show linClausePoly (d :: rem) = linLitPoly d * linClausePoly rem from rfl,
            linClausePoly_erase hd_rem]
          ring
        have hsum_eq : linClausePoly (done ++ d :: rest) +
            linClausePoly (rem.erase d) * (linLitPoly d * linLitPoly d.neg) =
            linClausePoly rem := by
          rw [hid1, linLitPoly_sq_eq d, linClausePoly_erase hd_rem]
          calc
            (linLitPoly d + listBoolXor (List.finRange n) d.vec) * linClausePoly (rem.erase d) +
                linClausePoly (rem.erase d) * (linLitPoly d * linLitPoly d.neg) =
                linLitPoly d * linClausePoly (rem.erase d) +
                  (listBoolXor (List.finRange n) d.vec * linClausePoly (rem.erase d) +
                    listBoolXor (List.finRange n) d.vec * linClausePoly (rem.erase d)) := by
              rw [linLitPoly_mul_neg_eq d]; ring
            _ = linLitPoly d * linClausePoly (rem.erase d) := by
              rw [mvpoly_add_self, add_zero]
        have hdeg_rem : polyDeg (linClausePoly (done ++ d :: rest) +
            linClausePoly (rem.erase d) * (linLitPoly d * linLitPoly d.neg)) ≤ D := by
          rw [hsum_eq]
          exact le_trans (polyDeg_linClausePoly_le rem) (by
            simp only [hlen_rem, List.length_cons] at hlen ⊢; omega)
        obtain ⟨⟨b2, newIdx⟩, hpres2, hget2⟩ := pcPushAdd b1 hidx1 hget1 hdeg_rem
        rw [hsum_eq] at hget2
        obtain ⟨⟨bf, fIdx, U⟩, hUnd, hUmem, hUlen, hpresf, hgetf⟩ :=
          pcCollapseLoop rest done b2 newIdx hnd (by simp only [List.length_cons] at hlen; omega) hget2
        refine ⟨(bf, fIdx, U), hUnd, fun e => ?_, le_trans hUlen (by simp),
          fun i q hq => hpresf i q (hpres2 i q (hpres1 i q hq)), hgetf⟩
        rw [hUmem e]
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (h1 | h2)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · rintro (h1 | rfl | h2)
          · exact Or.inl h1
          · exact List.mem_append.mp hd_rem
          · exact Or.inr h2
      · have hd_not_done : d ∉ done := fun h => hdin (List.mem_append_left _ h)
        have hperm : (done ++ d :: rest).Perm ((done ++ [d]) ++ rest) := by
          rw [List.append_assoc]
          exact List.Perm.refl _
        have hget' : pcLine? axioms b.steps idx = some (linClausePoly ((done ++ [d]) ++ rest)) := by
          rw [← linClausePoly_perm hperm]; exact hget
        have hnd' : (done ++ [d]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton d, fun a ha b hb heq => by
            subst heq; rcases List.mem_singleton.mp hb with rfl; exact hd_not_done ha⟩
        obtain ⟨⟨bf, fIdx, U⟩, hUnd, hUmem, hUlen, hpresf, hgetf⟩ :=
          pcCollapseLoop rest (done ++ [d]) b idx hnd'
            (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
            hget'
        dsimp only at hUnd hUmem hUlen hgetf
        refine ⟨(bf, fIdx, U), hUnd, fun e => ?_,
          le_trans hUlen (by
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega),
          hpresf, hgetf⟩
        rw [hUmem e]
        constructor <;> intro hm
        · exact hperm.symm.mem_iff.mp hm
        · exact hperm.mem_iff.mp hm

/-! ### Part 1D: Multilinear `weaken` Compiler over `List (Finset (Fin m))` -/

private noncomputable def evalY {n m : Nat} (C : LinClause n) (h : C.length = m)
    (M : Finset (Fin m)) : MvPolynomial (Fin n) (ZMod 2) :=
  ∏ j ∈ M, linLitPoly (C[j.val]'(h ▸ j.isLt))

private noncomputable def evalML {n m : Nat} (C : LinClause n) (h : C.length = m)
    (PL : List (Finset (Fin m))) : MvPolynomial (Fin n) (ZMod 2) :=
  (PL.map (evalY C h)).sum

private theorem evalY_empty {n m : Nat} (C : LinClause n) (h : C.length = m) :
    evalY C h ∅ = 1 := by
  simp [evalY]

private theorem evalY_univ {n m : Nat} (C : LinClause n) (h : C.length = m) :
    evalY C h (Finset.univ : Finset (Fin m)) = linClausePoly C := by
  subst h
  dsimp only [evalY, linClausePoly]
  induction C with
  | nil => simp
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      congr 1

private theorem evalY_deg_le {n m : Nat} (C : LinClause n) (h : C.length = m) (M : Finset (Fin m)) :
    polyDeg (evalY C h M) ≤ M.card := by
  classical
  dsimp only [evalY]
  induction M using Finset.induction with
  | empty => simp [polyDeg_one]
  | @insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
      have ih' : polyDeg (∏ x ∈ S, linLitPoly (C[x.val]'(h ▸ x.isLt))) ≤ S.card := ih
      have h1 := polyDeg_linLitPoly_le (C[j.val]'(h ▸ j.isLt))
      have h2 := polyDeg_mul_le (linLitPoly (C[j.val]'(h ▸ j.isLt)))
        (∏ x ∈ S, linLitPoly (C[x.val]'(h ▸ x.isLt)))
      omega

private theorem evalML_deg_le {n m : Nat} (C : LinClause n) (h : C.length = m)
    (PL : List (Finset (Fin m))) (d : Nat) (hd : ∀ M ∈ PL, M.card ≤ d) :
    polyDeg (evalML C h PL) ≤ d := by
  dsimp only [evalML]
  induction PL with
  | nil => simp [polyDeg_zero]
  | cons M Ms ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (polyDeg_add_le _ _)
        (max_le (le_trans (evalY_deg_le C h M) (hd M List.mem_cons_self))
          (ih fun M' hM' => hd M' (List.mem_cons_of_mem _ hM')))

private theorem evalY_mul_var {n m : Nat} (C : LinClause n) (h : C.length = m)
    (j : Fin m) (M : Finset (Fin m)) :
    linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalY C h M =
      evalY C h (insert j M) +
        if j ∈ M then
          evalY C h (M.erase j) *
            (linLitPoly (C[j.val]'(h ▸ j.isLt)) * linLitPoly (C[j.val]'(h ▸ j.isLt)).neg)
        else 0 := by
  by_cases hj : j ∈ M
  · simp only [hj, ↓reduceIte, Finset.insert_eq_of_mem hj]
    have hprod : evalY C h M = linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalY C h (M.erase j) := by
      dsimp only [evalY]
      exact (Finset.mul_prod_erase M _ hj).symm
    rw [hprod]
    calc
      linLitPoly (C[j.val]'(h ▸ j.isLt)) *
          (linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalY C h (M.erase j)) =
          (linLitPoly (C[j.val]'(h ▸ j.isLt)) * linLitPoly (C[j.val]'(h ▸ j.isLt))) *
            evalY C h (M.erase j) := by ring
      _ = (linLitPoly (C[j.val]'(h ▸ j.isLt)) + listBoolXor (List.finRange n)
            (C[j.val]'(h ▸ j.isLt)).vec) * evalY C h (M.erase j) := by
          rw [linLitPoly_sq_eq]
      _ = linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalY C h (M.erase j) +
            evalY C h (M.erase j) *
              (linLitPoly (C[j.val]'(h ▸ j.isLt)) * linLitPoly (C[j.val]'(h ▸ j.isLt)).neg) := by
          rw [linLitPoly_mul_neg_eq]; ring
  · simp only [hj, Bool.false_eq_true, ↓reduceIte, add_zero]
    dsimp only [evalY]
    exact (Finset.prod_insert hj).symm

private def findLitFin {n : Nat} : ∀ (C : LinClause n) (d : LinLit n),
    d ∈ C → { j : Fin C.length // C[j.val]'j.isLt = d }
  | [], _, hd => False.elim (List.not_mem_nil hd)
  | x :: xs, d, hd =>
      if hx : x = d then
        ⟨⟨0, Nat.zero_lt_succ _⟩, hx⟩
      else
        let r := findLitFin xs d (by
          rcases List.mem_cons.mp hd with rfl | hm
          · exact False.elim (hx rfl)
          · exact hm)
        ⟨⟨r.1.val + 1, Nat.succ_lt_succ r.1.isLt⟩, r.2⟩

private def findLitFinH {n m : Nat} (C : LinClause n) (h : C.length = m) (d : LinLit n)
    (hd : d ∈ C) : { j : Fin m // C[j.val]'(h ▸ j.isLt) = d } :=
  let r := findLitFin C d hd
  ⟨⟨r.1.val, h ▸ r.1.isLt⟩, r.2⟩

private noncomputable def pcBuildEvalY {n m D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C : LinClause n) (h : C.length = m)
    (b : PCBuild axioms D) (startIdx : Nat) (startPoly : MvPolynomial (Fin n) (ZMod 2))
    (hs : pcLine? axioms b.steps startIdx = some startPoly)
    (M : Finset (Fin m)) (hdeg : startPoly = 0 ∨ polyDeg startPoly + M.card ≤ D) :
    { r : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2 = some (evalY C h M * startPoly) } := by
  let L : LinClause n := M.toList.map fun j => C[j.val]'(h ▸ j.isLt)
  have hLlen : L.length = M.card := by simp [L]
  have hLprod : linClausePoly L = evalY C h M := by
    dsimp only [linClausePoly, L, evalY, Finset.toList]
    rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rfl
  obtain ⟨r, hpres, hget⟩ := pcMulLinClause L b startIdx startPoly hs (by rwa [hLlen])
  rw [hLprod] at hget
  exact ⟨r, hpres, hget⟩

private theorem evalML_mul_var_err {n m : Nat} (C : LinClause n) (h : C.length = m)
    (j : Fin m) :
    ∀ PL : List (Finset (Fin m)),
      linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalML C h PL +
          ((PL.filter fun M => decide (j ∈ M)).map fun M =>
            evalY C h (M.erase j) *
              (linLitPoly (C[j.val]'(h ▸ j.isLt)) * linLitPoly (C[j.val]'(h ▸ j.isLt)).neg)).sum =
        evalML C h (PL.map fun M => insert j M)
  | [] => by simp [evalML]
  | M :: Ms => by
      have ih := evalML_mul_var_err C h j Ms
      dsimp only [evalML] at ih ⊢
      rw [List.map_cons, List.sum_cons, List.filter_cons, List.map_cons, List.map_cons, List.sum_cons]
      let y := linLitPoly (C[j.val]'(h ▸ j.isLt))
      let q := y * (linLitPoly (C[j.val]'(h ▸ j.isLt)).neg)
      let restSum : MvPolynomial (Fin n) (ZMod 2) :=
        ((Ms.filter fun M => decide (j ∈ M)).map fun M => evalY C h (M.erase j) * q).sum
      by_cases hj : j ∈ M
      · simp only [decide_eq_true hj, ↓reduceIte, List.map_cons, List.sum_cons]
        have hstep : y * evalY C h M = evalY C h (insert j M) + evalY C h (M.erase j) * q := by
          simpa [y, q, hj] using evalY_mul_var C h j M
        have h1 : y * (evalY C h M + (Ms.map (evalY C h)).sum) +
            (evalY C h (M.erase j) * q + restSum) =
            (y * evalY C h M + (y * (Ms.map (evalY C h)).sum + restSum)) +
              evalY C h (M.erase j) * q := by ring
        rw [h1, hstep]
        have ih' : y * (Ms.map (evalY C h)).sum + restSum =
            ((Ms.map fun M => insert j M).map (evalY C h)).sum := by
          simpa [y, q, restSum, List.map_map] using ih
        have h2 : (evalY C h (insert j M) + evalY C h (M.erase j) * q +
              (y * (Ms.map (evalY C h)).sum + restSum)) + evalY C h (M.erase j) * q =
            evalY C h (insert j M) + (evalY C h (M.erase j) * q + evalY C h (M.erase j) * q) +
              (y * (Ms.map (evalY C h)).sum + restSum) := by ring
        rw [h2, mvpoly_add_self, add_zero, ih']
      · simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte]
        have hstep : y * evalY C h M = evalY C h (insert j M) := by
          simpa [y, hj] using evalY_mul_var C h j M
        have h1 : y * (evalY C h M + (Ms.map (evalY C h)).sum) + restSum =
            y * evalY C h M + (y * (Ms.map (evalY C h)).sum + restSum) := by ring
        have ih' : y * (Ms.map (evalY C h)).sum + restSum =
            ((Ms.map fun M => insert j M).map (evalY C h)).sum := by
          simpa [y, q, restSum, List.map_map] using ih
        rw [h1, hstep, ih']

private noncomputable def pcBuildMulVarErrSum {n m D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C : LinClause n) (h : C.length = m)
    (j : Fin m) (tail : LinClause n) :
    ∀ (sub : List (Finset (Fin m))) (b : PCBuild axioms D),
      (∀ M ∈ sub, j ∈ M ∧ (M.erase j).card + tail.length + 2 ≤ D) →
      { r : PCBuild axioms D × Nat //
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2 =
          some ((sub.map fun M =>
            evalY C h (M.erase j) *
              (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
                linLitPoly (C[j.val]'(h ▸ j.isLt)).neg) *
              linClausePoly tail).sum) }
  | [], b, _ => by
      obtain ⟨r, hpres, hget⟩ := pcPushZero b
      exact ⟨r, hpres, by simpa using hget⟩
  | M :: Ms, b, hsub => by
      let d := C[j.val]'(h ▸ j.isLt)
      have hmM := hsub M List.mem_cons_self
      have h2Q : d.vec ≠ f2Zero n → 2 ≤ D := fun _ => by omega
      obtain ⟨⟨b1, qIdx⟩, hpres1, hget1, hord⟩ := pcBuildQ d b h2Q
      have hdegM : linLitPoly d * linLitPoly d.neg = 0 ∨
          polyDeg (linLitPoly d * linLitPoly d.neg) + (M.erase j).card ≤ D := by
        rcases hord with h0 | hd
        · exact Or.inl h0
        · exact Or.inr (by omega)
      obtain ⟨⟨b2, ymIdx⟩, hpres2, hget2⟩ :=
        pcBuildEvalY C h b1 qIdx (linLitPoly d * linLitPoly d.neg) hget1 (M.erase j) hdegM
      have hdegT : evalY C h (M.erase j) * (linLitPoly d * linLitPoly d.neg) = 0 ∨
          polyDeg (evalY C h (M.erase j) * (linLitPoly d * linLitPoly d.neg)) + tail.length ≤ D := by
        rcases hord with h0 | hd
        · exact Or.inl (by rw [h0, mul_zero])
        · right
          have hy := evalY_deg_le C h (M.erase j)
          have hpm := le_trans (polyDeg_mul_le (evalY C h (M.erase j))
            (linLitPoly d * linLitPoly d.neg)) (Nat.add_le_add hy hd)
          omega
      obtain ⟨⟨b3, termIdx⟩, hpres3, hget3⟩ :=
        pcMulLinClause tail b2 ymIdx (evalY C h (M.erase j) * (linLitPoly d * linLitPoly d.neg))
          hget2 hdegT
      have hterm_eq : linClausePoly tail * (evalY C h (M.erase j) *
            (linLitPoly d * linLitPoly d.neg)) =
          evalY C h (M.erase j) * (linLitPoly d * linLitPoly d.neg) * linClausePoly tail := by
        ring
      rw [hterm_eq] at hget3
      obtain ⟨⟨b4, restIdx⟩, hpres4, hget4⟩ :=
        pcBuildMulVarErrSum C h j tail Ms b3 (fun M' hM' => hsub M' (List.mem_cons_of_mem _ hM'))
      have hget3' := hpres4 termIdx _ hget3
      have hsum_deg : polyDeg (evalY C h (M.erase j) * (linLitPoly d * linLitPoly d.neg) *
            linClausePoly tail +
          (Ms.map fun M' => evalY C h (M'.erase j) *
            (linLitPoly d * linLitPoly d.neg) * linClausePoly tail).sum) ≤ D := by
        have htermDeg : ∀ N ∈ (M :: Ms),
            polyDeg (evalY C h (N.erase j) * (linLitPoly d * linLitPoly d.neg) *
              linClausePoly tail) ≤ D := fun N hN => by
          have hNbound := hsub N hN
          rcases hord with h0 | hd
          · rw [h0, mul_zero, zero_mul, polyDeg_zero]; exact Nat.zero_le D
          · have hy := evalY_deg_le C h (N.erase j)
            have ht := polyDeg_linClausePoly_le tail
            have hm1 := le_trans (polyDeg_mul_le (evalY C h (N.erase j))
              (linLitPoly d * linLitPoly d.neg)) (Nat.add_le_add hy hd)
            have hm2 := le_trans (polyDeg_mul_le _ (linClausePoly tail)) (Nat.add_le_add hm1 ht)
            omega
        have hfoldDeg : ∀ xs : List (Finset (Fin m)),
            (∀ N ∈ xs, polyDeg (evalY C h (N.erase j) *
              (linLitPoly d * linLitPoly d.neg) * linClausePoly tail) ≤ D) →
            polyDeg (xs.map fun N => evalY C h (N.erase j) *
              (linLitPoly d * linLitPoly d.neg) * linClausePoly tail).sum ≤ D := fun xs hxs => by
          induction xs with
          | nil => simp [polyDeg_zero]
          | cons N Ns ih =>
              simp only [List.map_cons, List.sum_cons]
              exact le_trans (polyDeg_add_le _ _)
                (max_le (hxs N List.mem_cons_self) (ih fun N' hN' => hxs N' (List.mem_cons_of_mem _ hN')))
        exact le_trans (polyDeg_add_le _ _)
          (max_le (htermDeg M List.mem_cons_self)
            (hfoldDeg Ms fun N hN => htermDeg N (List.mem_cons_of_mem _ hN)))
      obtain ⟨⟨b5, outIdx⟩, hpres5, hget5⟩ := pcPushAdd b4 hget3' hget4 hsum_deg
      exact ⟨(b5, outIdx),
        fun i q hq => hpres5 i q (hpres4 i q (hpres3 i q (hpres2 i q (hpres1 i q hq)))),
        by simpa [List.map_cons, List.sum_cons] using hget5⟩

private theorem zmod2_natCast_eq_ite (k : Nat) :
    (k : ZMod 2) = if k % 2 = 1 then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have h1 : (k + 1) % 2 = 1 := by omega
        simp [hk0, h1]
      · have h0 : (k + 1) % 2 ≠ 1 := by omega
        simp [hk1, h0, zmod2_add_self]

private theorem linNegSum_poly_sum {n : Nat} :
    ∀ ts : LinClause n,
      (ts.map fun d => linLitPoly d.neg).sum =
        (ts.map fun d => linLitPoly d).sum +
          (ts.length : ZMod 2) • (1 : MvPolynomial (Fin n) (ZMod 2))
  | [] => by simp
  | d :: ds => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul]
      rw [linLitPoly_neg d, linNegSum_poly_sum ds]
      ring

private theorem poly_weaken_step_alg {R : Type} [CommRing R] (A B M S T y E : R)
    (h : y * A * T + E = M * T) :
    A * (y + S) * T + B * T + E = A * S * T + (B + M) * T := by
  calc
    A * (y + S) * T + B * T + E = A * S * T + B * T + (y * A * T + E) := by ring
    _ = A * S * T + B * T + M * T := by rw [h]
    _ = A * S * T + (B + M) * T := by ring

private theorem pcWeakenStep3a_lit_poly {n : Nat} (e : LinLit n) (S_e : LinClause n)
    (hSeSum : linNegSum S_e = e.neg) :
    linLitPoly e = (if decide ((S_e.length + 1) % 2 = 1) then 1 else 0) +
      (S_e.map fun d => linLitPoly d).sum := by
  have h1 : linLitPoly e + 1 = (S_e.map fun d => linLitPoly d.neg).sum := by
    rw [← linLitPoly_neg e, ← hSeSum, linLitPoly_linNegSum]
  have h2 : (S_e.map fun d => linLitPoly d.neg).sum =
      (S_e.map fun d => linLitPoly d).sum +
        (S_e.length : ZMod 2) • (1 : MvPolynomial (Fin n) (ZMod 2)) :=
    linNegSum_poly_sum S_e
  have h3 : linLitPoly e = (1 + (S_e.length : ZMod 2) • (1 : MvPolynomial (Fin n) (ZMod 2))) +
      (S_e.map fun d => linLitPoly d).sum := by
    calc
      linLitPoly e = linLitPoly e + (1 + 1) := by rw [mvpoly_add_self, add_zero]
      _ = (linLitPoly e + 1) + 1 := by ring
      _ = (S_e.map fun d => linLitPoly d).sum + (S_e.length : ZMod 2) • 1 + 1 := by rw [h1, h2]
      _ = (1 + (S_e.length : ZMod 2) • 1) + (S_e.map fun d => linLitPoly d).sum := by ring
  have hpar : (1 + (S_e.length : ZMod 2) • (1 : MvPolynomial (Fin n) (ZMod 2))) =
      if decide ((S_e.length + 1) % 2 = 1) then 1 else 0 := by
    rw [zmod2_natCast_eq_ite S_e.length]
    rcases Nat.mod_two_eq_zero_or_one S_e.length with hev | hod
    · have h1m : (S_e.length + 1) % 2 = 1 := by omega
      simp [hev, h1m]
    · have h0m : (S_e.length + 1) % 2 ≠ 1 := by omega
      simp [hod, h0m, mvpoly_add_self]
  rw [h3, hpar]

private theorem pcWeakenStep3a_alg {n m : Nat} (C : LinClause n) (h : C.length = m)
    (j : Fin m) (d : LinLit n) (ds tail : LinClause n)
    (PL PL_acc : List (Finset (Fin m))) (sub : List (Finset (Fin m)))
    (PL_next : List (Finset (Fin m)))
    (hPLnext : evalML C h PL_next =
      evalML C h PL_acc + evalML C h (PL.map fun M => insert j M))
    (hjEq : C[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm) = d)
    (heq_mul : (linLitPoly (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)) * evalML C h PL) *
        linClausePoly tail +
      (sub.map fun M => evalY C h (M.erase j) *
        (linLitPoly (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)) *
          linLitPoly (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)).neg) *
        linClausePoly tail).sum =
      evalML C h (PL.map fun M => insert j M) * linClausePoly tail) :
    evalML C h PL * ((d :: ds).map fun x => linLitPoly x).sum * linClausePoly tail +
        evalML C h PL_acc * linClausePoly tail +
      (sub.map fun M => evalY C h (M.erase j) *
        (linLitPoly (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)) *
          linLitPoly (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)).neg) *
        linClausePoly tail).sum =
      evalML C h PL * (ds.map fun x => linLitPoly x).sum * linClausePoly tail +
        evalML C h PL_next * linClausePoly tail := by
  have hds : ((d :: ds).map fun x => linLitPoly x).sum =
      linLitPoly d + (ds.map fun x => linLitPoly x).sum := by
    simp only [List.map_cons, List.sum_cons]
  have hy_eq : linLitPoly (C[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)) = linLitPoly d :=
    congrArg linLitPoly hjEq
  rw [hPLnext, hds]
  refine poly_weaken_step_alg _ _ _ _ _ _ _ ?_
  rw [← hy_eq]
  exact heq_mul

private noncomputable def pcWeakenStep3a_aux {n m D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C : LinClause n) (h : C.length = m)
    (k : Nat) (tail : LinClause n)
    (PL : List (Finset (Fin m))) (hPL : ∀ M ∈ PL, M.card ≤ k) (hD : k + 1 + tail.length ≤ D) :
    ∀ (rem : LinClause n), (∀ d ∈ rem, d ∈ C) →
      ∀ (b0 : PCBuild axioms D) (accIdx : Nat) (PL_acc : List (Finset (Fin m))),
        (∀ M ∈ PL_acc, M.card ≤ k + 1) →
        pcLine? axioms b0.steps accIdx =
          some (evalML C h PL * (rem.map fun d => linLitPoly d).sum * linClausePoly tail +
            evalML C h PL_acc * linClausePoly tail) →
        { r : PCBuild axioms D × Nat × List (Finset (Fin m)) //
          (∀ M ∈ r.2.2, M.card ≤ k + 1) ∧
          r.2.2.length % 2 = (PL_acc.length + rem.length * PL.length) % 2 ∧
          (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
            pcLine? axioms b0.steps i = some q →
            pcLine? axioms r.1.steps i = some q) ∧
          pcLine? axioms r.1.steps r.2.1 = some (evalML C h r.2.2 * linClausePoly tail) }
  | [], _, b0, accIdx, PL_acc, hacc, hget0 =>
      ⟨(b0, accIdx, PL_acc), hacc, by simp, fun _ _ qh => qh, by simpa using hget0⟩
  | d :: ds, hsub, b0, accIdx, PL_acc, hacc, hget0 => by
      obtain ⟨j, hjEq⟩ := findLitFinH C h d (hsub d List.mem_cons_self)
      let sub := PL.filter fun M => decide (j ∈ M)
      have hsubBnd : ∀ M ∈ sub, j ∈ M ∧ (M.erase j).card + tail.length + 2 ≤ D := fun M hM => by
        have hm1 := List.mem_filter.mp hM
        have hjM : j ∈ M := of_decide_eq_true hm1.2
        have hmCard := hPL M hm1.1
        have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨j, hjM⟩
        have her : (M.erase j).card = M.card - 1 := Finset.card_erase_of_mem hjM
        exact ⟨hjM, by omega⟩
      obtain ⟨⟨b1, errIdx⟩, hpres1, hget1⟩ := pcBuildMulVarErrSum C h j tail sub b0 hsubBnd
      have hget0' := hpres1 accIdx _ hget0
      have heq_mul : (linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalML C h PL) * linClausePoly tail +
          (sub.map fun M => evalY C h (M.erase j) *
            (linLitPoly (C[j.val]'(h ▸ j.isLt)) * linLitPoly (C[j.val]'(h ▸ j.isLt)).neg) *
            linClausePoly tail).sum =
          evalML C h (PL.map fun M => insert j M) * linClausePoly tail := by
        have hs := evalML_mul_var_err C h j PL
        have hm1 : (sub.map fun M => evalY C h (M.erase j) *
              (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
                linLitPoly (C[j.val]'(h ▸ j.isLt)).neg) * linClausePoly tail).sum =
            ((sub.map fun M => evalY C h (M.erase j) *
              (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
                linLitPoly (C[j.val]'(h ▸ j.isLt)).neg)).sum) * linClausePoly tail := by
          induction sub with
          | nil => simp
          | cons M Ms ihm => simp only [List.map_cons, List.sum_cons, ihm]; ring
        rw [hm1, ← add_mul, hs]
      let PL_next := PL_acc ++ PL.map (fun M => insert j M)
      have hnext_card : ∀ M ∈ PL_next, M.card ≤ k + 1 := fun M hM => by
        rcases List.mem_append.mp hM with h1 | h2
        · exact hacc M h1
        · obtain ⟨M₀, hM₀, rfl⟩ := List.mem_map.mp h2
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (hPL M₀ hM₀))
      have hPLnext : evalML C h PL_next =
          evalML C h PL_acc + evalML C h (PL.map (fun M => insert j M)) := by
        simp only [PL_next, evalML, List.map_append, List.sum_append]
      have hstep_poly := pcWeakenStep3a_alg C h j d ds tail PL PL_acc sub PL_next hPLnext hjEq heq_mul
      have hsum_deg : polyDeg (evalML C h PL * ((d :: ds).map fun x => linLitPoly x).sum *
            linClausePoly tail + evalML C h PL_acc * linClausePoly tail +
          (sub.map fun M => evalY C h (M.erase j) *
            (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
              linLitPoly (C[j.val]'(h ▸ j.isLt)).neg) * linClausePoly tail).sum) ≤ D := by
        rw [hstep_poly]
        refine le_trans (polyDeg_add_le _ _) (max_le ?_ ?_)
        · have hfoldDeg : ∀ xs : LinClause n, polyDeg (xs.map fun x => linLitPoly x).sum ≤ 1 := fun xs => by
            induction xs with
            | nil => simp [polyDeg_zero]
            | cons x xs ihx =>
                simp only [List.map_cons, List.sum_cons]
                exact le_trans (polyDeg_add_le _ _) (max_le (polyDeg_linLitPoly_le x) ihx)
          have hp1 := evalML_deg_le C h PL k hPL
          have hp2 := hfoldDeg ds
          have hp3 := polyDeg_linClausePoly_le tail
          exact le_trans (polyDeg_mul_le _ _)
            (le_trans (Nat.add_le_add (le_trans (polyDeg_mul_le _ _) (Nat.add_le_add hp1 hp2)) hp3) hD)
        · exact le_trans (polyDeg_mul_le _ _)
            (le_trans (Nat.add_le_add (evalML_deg_le C h PL_next (k + 1) hnext_card)
              (polyDeg_linClausePoly_le tail)) hD)
      obtain ⟨⟨b2, accIdx2⟩, hpres2, hget2⟩ := pcPushAdd b1 hget0' hget1 hsum_deg
      rw [hstep_poly] at hget2
      obtain ⟨⟨bf, fIdx, PL_f⟩, hPLf, hparf, hpresf, hgetf⟩ :=
        pcWeakenStep3a_aux C h k tail PL hPL hD ds
          (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) b2 accIdx2 PL_next hnext_card hget2
      refine ⟨(bf, fIdx, PL_f), hPLf, ?_,
        fun i q hq => hpresf i q (hpres2 i q (hpres1 i q hq)), hgetf⟩
      rw [hparf]
      simp only [PL_next, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
      congr 1; omega

private noncomputable def pcWeakenStep3a {n m D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C : LinClause n) (h : C.length = m)
    (k : Nat) (e : LinLit n) (tail : LinClause n)
    (PL : List (Finset (Fin m))) (hPL : ∀ M ∈ PL, M.card ≤ k)
    (S_e : LinClause n) (hSeSub : ∀ d ∈ S_e, d ∈ C) (hSeSum : linNegSum S_e = e.neg)
    (hD : k + 1 + tail.length ≤ D)
    (b : PCBuild axioms D) (curIdx : Nat)
    (hcur : pcLine? axioms b.steps curIdx =
      some (evalML C h PL * linClausePoly (e :: tail))) :
    { r : PCBuild axioms D × Nat × List (Finset (Fin m)) //
      (∀ M ∈ r.2.2, M.card ≤ k + 1) ∧
      r.2.2.length % 2 = PL.length % 2 ∧
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2.1 = some (evalML C h r.2.2 * linClausePoly tail) } := by
  let constFlag : Bool := decide ((S_e.length + 1) % 2 = 1)
  have he_poly := pcWeakenStep3a_lit_poly e S_e hSeSum
  by_cases hcf : constFlag = true
  · have he_simp : linLitPoly e = 1 + (S_e.map fun d => linLitPoly d).sum := by
      have hcf' : decide ((S_e.length + 1) % 2 = 1) = true := hcf
      rw [he_poly, hcf']; simp
    have hcur_eq : evalML C h PL * linClausePoly (e :: tail) =
        evalML C h PL * (S_e.map fun d => linLitPoly d).sum * linClausePoly tail +
          evalML C h PL * linClausePoly tail := by
      dsimp only [linClausePoly]
      rw [List.map_cons, List.prod_cons, he_simp]
      ring
    have hcur' := hcur
    rw [hcur_eq] at hcur'
    obtain ⟨⟨bf, fIdx, PL_f⟩, hPLf, hparf, hpresf, hgetf⟩ :=
      pcWeakenStep3a_aux C h k tail PL hPL hD S_e hSeSub b curIdx PL
        (fun M hM => Nat.le_succ_of_le (hPL M hM)) hcur'
    dsimp only at hPLf hparf hpresf hgetf
    refine ⟨(bf, fIdx, PL_f), hPLf, ?_, hpresf, hgetf⟩
    rw [hparf]
    have heven : S_e.length % 2 = 0 := by
      simp only [constFlag, decide_eq_true_eq] at hcf
      omega
    rw [Nat.add_mod, Nat.mul_mod, heven, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  · have hcf0 : constFlag = false := Bool.eq_false_iff.mpr hcf
    have he_simp : linLitPoly e = (S_e.map fun d => linLitPoly d).sum := by
      have hcf' : decide ((S_e.length + 1) % 2 = 1) = false := hcf0
      rw [he_poly, hcf']; simp
    have hcur_eq : evalML C h PL * linClausePoly (e :: tail) =
        evalML C h PL * (S_e.map fun d => linLitPoly d).sum * linClausePoly tail +
          evalML C h ([] : List (Finset (Fin m))) * linClausePoly tail := by
      dsimp only [linClausePoly, evalML]
      rw [List.map_cons, List.prod_cons, List.map_nil, List.sum_nil, he_simp]
      ring
    have hcur' := hcur
    rw [hcur_eq] at hcur'
    obtain ⟨⟨bf, fIdx, PL_f⟩, hPLf, hparf, hpresf, hgetf⟩ :=
      pcWeakenStep3a_aux C h k tail PL hPL hD S_e hSeSub b curIdx []
        (fun _ hm => by cases hm) hcur'
    dsimp only at hPLf hparf hpresf hgetf
    refine ⟨(bf, fIdx, PL_f), hPLf, ?_, hpresf, hgetf⟩
    rw [hparf]
    have hodd : S_e.length % 2 = 1 := by
      simp only [constFlag, decide_eq_false_iff_not] at hcf0
      omega
    simp only [List.length_nil, Nat.zero_add]
    rw [Nat.mul_mod, hodd, Nat.one_mul, Nat.mod_mod]

private noncomputable def pcWeakenPhase3a {n m D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C : LinClause n) (h : C.length = m) :
    ∀ (todo : LinClause n) (k : Nat) (PL : List (Finset (Fin m)))
      (b : PCBuild axioms D) (curIdx : Nat),
      (∀ M ∈ PL, M.card ≤ k) →
      PL.length % 2 = 1 →
      (∀ e ∈ todo, ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg) →
      k + todo.length ≤ D →
      pcLine? axioms b.steps curIdx = some (evalML C h PL * linClausePoly todo) →
      { r : PCBuild axioms D × Nat × List (Finset (Fin m)) //
        r.2.2.length % 2 = 1 ∧
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2.1 = some (evalML C h r.2.2) }
  | [], _, PL, b, curIdx, _, hodd, _, _, hcur =>
      ⟨(b, curIdx, PL), hodd, fun _ _ h => h, by simpa [linClausePoly] using hcur⟩
  | e :: tail, k, PL, b, curIdx, hPL, hodd, htodo, hkD, hcur => by
      classical
      have hex := htodo e List.mem_cons_self
      let S_e := Classical.choose hex
      have hSe := Classical.choose_spec hex
      have hk1 : k + 1 + tail.length ≤ D := by simp only [List.length_cons] at hkD; omega
      obtain ⟨⟨b1, idx1, PL1⟩, hPL1, hodd1, hpres1, hget1⟩ :=
        pcWeakenStep3a C h k e tail PL hPL S_e hSe.1 hSe.2 hk1 b curIdx hcur
      obtain ⟨⟨bf, idxf, PLf⟩, hoddf, hpresf, hgetf⟩ :=
        pcWeakenPhase3a C h tail (k + 1) PL1 b1 idx1 hPL1 (hodd1.trans hodd)
          (fun x hx => htodo x (List.mem_cons_of_mem _ hx)) hk1 hget1
      exact ⟨(bf, idxf, PLf), hoddf, fun i q hq => hpresf i q (hpres1 i q hq), hgetf⟩

private noncomputable def pcWeakenPhase3b {n m D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C : LinClause n) (h : C.length = m) :
    ∀ (js : List (Fin m)) (done : List (Fin m)) (PL : List (Finset (Fin m)))
      (b : PCBuild axioms D) (curIdx : Nat),
      (∀ j ∈ done, ∀ M ∈ PL, j ∈ M) →
      PL.length % 2 = 1 →
      m + 1 ≤ D →
      pcLine? axioms b.steps curIdx = some (evalML C h PL) →
      { r : PCBuild axioms D × Nat × List (Finset (Fin m)) //
        (∀ j ∈ done ++ js, ∀ M ∈ r.2.2, j ∈ M) ∧
        r.2.2.length % 2 = 1 ∧
        (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
          pcLine? axioms b.steps i = some q →
          pcLine? axioms r.1.steps i = some q) ∧
        pcLine? axioms r.1.steps r.2.1 = some (evalML C h r.2.2) }
  | [], done, PL, b, curIdx, hdone, hodd, _, hcur =>
      ⟨(b, curIdx, PL), by simpa using hdone, hodd, fun _ _ h => h, hcur⟩
  | j :: js, done, PL, b, curIdx, hdone, hodd, hmD, hcur => by
      have hdegML : evalML C h PL = 0 ∨ polyDeg (evalML C h PL) + 1 ≤ D :=
        Or.inr (by
          have hd : ∀ M ∈ PL, M.card ≤ m := fun M _ => by
            simpa using Finset.card_le_univ M
          have hml := evalML_deg_le C h PL m hd
          omega)
      obtain ⟨⟨b1, mulIdx⟩, hpres1, hget1⟩ :=
        pcMulLinLit b (C[j.val]'(h ▸ j.isLt)) curIdx (evalML C h PL) hcur hdegML
      let sub := PL.filter fun M => decide (j ∈ M)
      have hsubBnd : ∀ M ∈ sub, j ∈ M ∧ (M.erase j).card + ([] : LinClause n).length + 2 ≤ D :=
        fun M hM => by
          have hm1 := List.mem_filter.mp hM
          have hjM : j ∈ M := of_decide_eq_true hm1.2
          have hmu : M.card ≤ m := by simpa using Finset.card_le_univ M
          have hpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨j, hjM⟩
          have her : (M.erase j).card = M.card - 1 := Finset.card_erase_of_mem hjM
          simp only [List.length_nil, Nat.add_zero]
          exact ⟨hjM, by omega⟩
      obtain ⟨⟨b2, errIdx⟩, hpres2, hget2⟩ := pcBuildMulVarErrSum C h j [] sub b1 hsubBnd
      have hmul1 := hpres2 mulIdx _ hget1
      have heq_err : (sub.map fun M => evalY C h (M.erase j) *
            (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
              linLitPoly (C[j.val]'(h ▸ j.isLt)).neg) *
            linClausePoly ([] : LinClause n)).sum =
          (sub.map fun M => evalY C h (M.erase j) *
            (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
              linLitPoly (C[j.val]'(h ▸ j.isLt)).neg)).sum := by
        simp [linClausePoly]
      rw [heq_err] at hget2
      let PL1 := PL.map (insert j)
      have heq_step : linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalML C h PL +
          (sub.map fun M => evalY C h (M.erase j) *
            (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
              linLitPoly (C[j.val]'(h ▸ j.isLt)).neg)).sum = evalML C h PL1 :=
        evalML_mul_var_err C h j PL
      have hdeg_step : polyDeg (linLitPoly (C[j.val]'(h ▸ j.isLt)) * evalML C h PL +
          (sub.map fun M => evalY C h (M.erase j) *
            (linLitPoly (C[j.val]'(h ▸ j.isLt)) *
              linLitPoly (C[j.val]'(h ▸ j.isLt)).neg)).sum) ≤ D := by
        rw [heq_step]
        have hd : ∀ M ∈ PL1, M.card ≤ m := fun M _ => by simpa using Finset.card_le_univ M
        exact le_trans (evalML_deg_le C h PL1 m hd) (by omega)
      obtain ⟨⟨b3, stepIdx⟩, hpres3, hget3⟩ := pcPushAdd b2 hmul1 hget2 hdeg_step
      rw [heq_step] at hget3
      have hdone1 : ∀ j' ∈ done ++ [j], ∀ M ∈ PL1, j' ∈ M := fun j' hj' M hM => by
        obtain ⟨M₀, hM0, rfl⟩ := List.mem_map.mp hM
        rcases List.mem_append.mp hj' with hd | hs
        · exact Finset.mem_insert_of_mem (hdone j' hd M₀ hM0)
        · rcases List.mem_singleton.mp hs with rfl
          exact Finset.mem_insert_self _ _
      have hodd1 : PL1.length % 2 = 1 := by simpa [PL1] using hodd
      obtain ⟨⟨bf, fIdx, PLf⟩, hdonef, hoddf, hpresf, hgetf⟩ :=
        pcWeakenPhase3b C h js (done ++ [j]) PL1 b3 stepIdx hdone1 hodd1 hmD hget3
      refine ⟨(bf, fIdx, PLf), ?_, hoddf,
        fun i q hq => hpresf i q (hpres3 i q (hpres2 i q (hpres1 i q hq))), hgetf⟩
      simpa [List.append_assoc] using hdonef

private noncomputable def pcCompileWeaken {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))} (C₀ C : LinClause n)
    (W : List (LinLit n × LinClause n)) (hw : isLinWeakenCert C₀ C W = true)
    (b : PCBuild axioms D) (c0Idx : Nat)
    (hc0 : pcLine? axioms b.steps c0Idx = some (linClausePoly C₀))
    (hD0 : C₀.length ≤ D) (hD : C.length + 1 ≤ D) :
    { r : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2 = some (linClausePoly C) } := by
  have hcert : ∀ e ∈ C₀, ∃ S : LinClause n, (∀ d ∈ S, d ∈ C) ∧ linNegSum S = e.neg := by
    intro e he
    dsimp only [isLinWeakenCert] at hw
    obtain ⟨⟨e', S⟩, _, hmem⟩ := List.any_eq_true.mp (List.all_eq_true.mp hw e he)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hmem
    refine ⟨S, hmem.1.2, hmem.2⟩
  have hstart : pcLine? axioms b.steps c0Idx =
      some (evalML C rfl [∅] * linClausePoly C₀) := by
    simpa [evalML, evalY_empty] using hc0
  obtain ⟨⟨b1, idx1, Q⟩, hQodd, hpres1, hget1⟩ :=
    pcWeakenPhase3a C rfl C₀ 0 [∅] b c0Idx (fun M hM => by
        rcases List.mem_singleton.mp hM with rfl; exact Nat.zero_le _)
      rfl hcert (by simpa using hD0) hstart
  obtain ⟨⟨b2, idx2, Pf⟩, hdonef, hoddf, hpres2, hget2⟩ :=
    pcWeakenPhase3b C rfl (List.finRange C.length) [] Q b1 idx1 (fun _ h => by cases h)
      hQodd hD hget1
  have hall_univ : ∀ M ∈ Pf, M = (Finset.univ : Finset (Fin C.length)) := fun M hM => by
    apply Finset.eq_univ_iff_forall.mpr
    intro j
    exact hdonef j (by simp) M hM
  have heval_eq : evalML C rfl Pf = linClausePoly C := by
    have hsum_const : ∀ xs : List (Finset (Fin C.length)),
        (∀ M ∈ xs, M = Finset.univ) →
        evalML C rfl xs = (xs.length : ZMod 2) • linClausePoly C := fun xs hxs => by
      induction xs with
      | nil => simp [evalML]
      | cons M Ms ih =>
          have hM := hxs M List.mem_cons_self
          have hMs := ih fun M' hM' => hxs M' (List.mem_cons_of_mem _ hM')
          simp only [evalML, List.map_cons, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one, add_smul, one_smul] at hMs ⊢
          rw [hM, evalY_univ, hMs, add_comm]
    rw [hsum_const Pf hall_univ]
    have h1 : (Pf.length : ZMod 2) = 1 := by
      rw [← Nat.div_add_mod Pf.length 2, hoddf]
      push_cast
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, zero_mul, zero_add]
    rw [h1, one_smul]
  rw [heval_eq] at hget2
  exact ⟨(b2, idx2), fun i q hq => hpres2 i q (hpres1 i q hq), hget2⟩

/-! ### Part 1E: Resolution (`resolve`) and Full `DAGResXorProof` → `PCProof (ZMod 2)` Compiler -/

private def listDiff {α : Type} [DecidableEq α] : List α → List α → List α
  | [], _ => []
  | x :: xs, ys =>
      if x ∈ ys then listDiff xs (ys.erase x)
      else x :: listDiff xs ys

private theorem listDiff_perm {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), (∀ y ∈ ys, ys.count y ≤ xs.count y) →
      xs.Perm (ys ++ listDiff xs ys)
  | [], ys, hcnt => by
      have hnil : ys = [] := by
        cases ys with
        | nil => rfl
        | cons y _ => have h := hcnt y List.mem_cons_self; simp at h
      subst hnil; simp [listDiff]
  | x :: xs, ys, hcnt => by
      dsimp only [listDiff]
      by_cases hx : x ∈ ys
      · simp only [hx, ↓reduceIte]
        have hcnt' : ∀ y ∈ ys.erase x, (ys.erase x).count y ≤ xs.count y := by
          intro y hy
          have hxy := hcnt y (List.mem_of_mem_erase hy)
          by_cases heq : y = x
          · subst heq
            rw [List.count_erase_self]
            simp only [List.count_cons_self] at hxy
            omega
          · rw [List.count_erase_of_ne heq]
            rw [List.count_cons] at hxy
            simp only [beq_eq_false_iff_ne.mpr (Ne.symm heq), ↓reduceIte, Nat.add_zero] at hxy
            exact hxy
        have ih := listDiff_perm xs (ys.erase x) hcnt'
        have hpy : ys.Perm (x :: ys.erase x) := List.perm_cons_erase hx
        exact List.Perm.trans (List.Perm.cons x ih)
          (List.Perm.append_right (listDiff xs (ys.erase x)) hpy.symm)
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        have hcnt' : ∀ y ∈ ys, ys.count y ≤ xs.count y := by
          intro y hy
          have hne : x ≠ y := fun h => hx (h ▸ hy)
          have hxy := hcnt y hy
          rw [List.count_cons_of_ne hne] at hxy
          exact hxy
        have ih := listDiff_perm xs ys hcnt'
        exact List.Perm.trans (List.Perm.cons x ih) List.perm_middle.symm

private theorem listDiff_length_add {α : Type} [DecidableEq α] (xs ys : List α)
    (hcnt : ∀ y ∈ ys, ys.count y ≤ xs.count y) :
    ys.length + (listDiff xs ys).length = xs.length := by
  have hp := (listDiff_perm xs ys hcnt).length_eq
  rw [List.length_append] at hp
  exact hp.symm

private theorem mem_erase_ne_of_nodup {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (hnd : xs.Nodup) (hx : x ∈ xs.erase y) : x ≠ y := by
  rintro rfl
  have hc1 : xs.count x ≤ 1 := List.nodup_iff_count_le_one.mp hnd x
  have hc2 : (xs.erase x).count x = xs.count x - 1 := List.count_erase_self
  have hpos : 0 < (xs.erase x).count x := List.count_pos_iff.mpr hx
  omega

private noncomputable def pcCompileResolve {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) (ZMod 2))}
    (l : LinLit n) {C₁ C₂ : LinClause n} (C : LinClause n)
    (hl1 : l ∈ C₁) (hl2 : l.neg ∈ C₂)
    (hs1 : ∀ e ∈ C₁, e = l ∨ e ∈ C) (hs2 : ∀ e ∈ C₂, e = l.neg ∨ e ∈ C)
    (b : PCBuild axioms D) (i1 i2 : Nat)
    (hget1 : pcLine? axioms b.steps i1 = some (linClausePoly C₁))
    (hget2 : pcLine? axioms b.steps i2 = some (linClausePoly C₂))
    (hD1 : C₁.length ≤ D) (hD2 : C₂.length ≤ D) (hD : C.length + 1 ≤ D) :
    { r : PCBuild axioms D × Nat //
      (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
        pcLine? axioms b.steps i = some q →
        pcLine? axioms r.1.steps i = some q) ∧
      pcLine? axioms r.1.steps r.2 = some (linClausePoly C) } := by
  have hc1' : pcLine? axioms b.steps i1 = some (linClausePoly ([] ++ C₁)) := hget1
  obtain ⟨⟨b1, u1Idx, U₁⟩, hU1nd, hU1mem, hU1len, hpres1, hgetU1⟩ :=
    pcCollapseLoop C₁ [] b i1 List.nodup_nil (by simpa using hD1) hc1'
  dsimp only at hU1nd hU1mem hU1len hgetU1
  have hget2' := hpres1 i2 _ hget2
  have hc2' : pcLine? axioms b1.steps i2 = some (linClausePoly ([] ++ C₂)) := hget2'
  obtain ⟨⟨b2, u2Idx, U₂⟩, hU2nd, hU2mem, hU2len, hpres2, hgetU2⟩ :=
    pcCollapseLoop C₂ [] b1 i2 List.nodup_nil (by simpa using hD2) hc2'
  dsimp only at hU2nd hU2mem hU2len hgetU2
  have hgetU1' := hpres2 u1Idx _ hgetU1
  let Cnd := C.dedup
  have hCnd_nd : Cnd.Nodup := List.nodup_dedup C
  have hCnd_len : Cnd.length ≤ C.length := (List.dedup_sublist C).length_le
  have hl_U1 : l ∈ U₁ := (hU1mem l).mpr hl1
  have hln_U2 : l.neg ∈ U₂ := (hU2mem l.neg).mpr hl2
  let R₁ := U₁.erase l
  let R₂ := U₂.erase l.neg
  have hR1nd : R₁.Nodup := hU1nd.erase l
  have hR2nd : R₂.Nodup := hU2nd.erase l.neg
  have hR1sub : ∀ e ∈ R₁, e ∈ Cnd := fun e he => by
    have heU1 := List.mem_of_mem_erase he
    have hne : e ≠ l := mem_erase_ne_of_nodup hU1nd he
    rcases hs1 e ((hU1mem e).mp heU1) with rfl | heC
    · exact False.elim (hne rfl)
    · exact List.mem_dedup.mpr heC
  have hR2sub : ∀ e ∈ R₂, e ∈ Cnd := fun e he => by
    have heU2 := List.mem_of_mem_erase he
    have hne : e ≠ l.neg := mem_erase_ne_of_nodup hU2nd he
    rcases hs2 e ((hU2mem e).mp heU2) with rfl | heC
    · exact False.elim (hne rfl)
    · exact List.mem_dedup.mpr heC
  let miss₁ := listDiff Cnd R₁
  let miss₂ := listDiff Cnd R₂
  have hcnt1 : ∀ y ∈ R₁, R₁.count y ≤ Cnd.count y := fun y hy => by
    have h1 := List.nodup_iff_count_le_one.mp hR1nd y
    have h2 := list_count_add_one_of_mem y Cnd (hR1sub y hy)
    omega
  have hcnt2 : ∀ y ∈ R₂, R₂.count y ≤ Cnd.count y := fun y hy => by
    have h1 := List.nodup_iff_count_le_one.mp hR2nd y
    have h2 := list_count_add_one_of_mem y Cnd (hR2sub y hy)
    omega
  have hperm1 : Cnd.Perm (R₁ ++ miss₁) := listDiff_perm Cnd R₁ hcnt1
  have hperm2 : Cnd.Perm (R₂ ++ miss₂) := listDiff_perm Cnd R₂ hcnt2
  have hlen1 : R₁.length + miss₁.length = Cnd.length := listDiff_length_add Cnd R₁ hcnt1
  have hlen2 : R₂.length + miss₂.length = Cnd.length := listDiff_length_add Cnd R₂ hcnt2
  have hdegU1 : linClausePoly U₁ = 0 ∨ polyDeg (linClausePoly U₁) + miss₁.length ≤ D := by
    right
    have h1 : U₁.length = R₁.length + 1 := by
      have hp := (List.perm_cons_erase hl_U1).length_eq
      simpa [R₁] using hp
    have h2 := polyDeg_linClausePoly_le U₁
    omega
  obtain ⟨⟨b3, m1Idx⟩, hpres3, hget3⟩ :=
    pcMulLinClause miss₁ b2 u1Idx (linClausePoly U₁) hgetU1' hdegU1
  have hm1_eq : linClausePoly miss₁ * linClausePoly U₁ = linLitPoly l * linClausePoly Cnd := by
    rw [linClausePoly_perm hperm1, linClausePoly_erase hl_U1]
    change linClausePoly miss₁ * (linLitPoly l * linClausePoly R₁) =
      linLitPoly l * (linClausePoly (R₁ ++ miss₁))
    have happ : linClausePoly (R₁ ++ miss₁) = linClausePoly R₁ * linClausePoly miss₁ := by
      simp [linClausePoly, List.map_append, List.prod_append]
    rw [happ]; ring
  rw [hm1_eq] at hget3
  have hgetU2' := hpres3 u2Idx _ hgetU2
  have hdegU2 : linClausePoly U₂ = 0 ∨ polyDeg (linClausePoly U₂) + miss₂.length ≤ D := by
    right
    have h1 : U₂.length = R₂.length + 1 := by
      have hp := (List.perm_cons_erase hln_U2).length_eq
      simpa [R₂] using hp
    have h2 := polyDeg_linClausePoly_le U₂
    omega
  obtain ⟨⟨b4, m2Idx⟩, hpres4, hget4⟩ :=
    pcMulLinClause miss₂ b3 u2Idx (linClausePoly U₂) hgetU2' hdegU2
  have hm2_eq : linClausePoly miss₂ * linClausePoly U₂ = linLitPoly l.neg * linClausePoly Cnd := by
    rw [linClausePoly_perm hperm2, linClausePoly_erase hln_U2]
    change linClausePoly miss₂ * (linLitPoly l.neg * linClausePoly R₂) =
      linLitPoly l.neg * (linClausePoly (R₂ ++ miss₂))
    have happ : linClausePoly (R₂ ++ miss₂) = linClausePoly R₂ * linClausePoly miss₂ := by
      simp [linClausePoly, List.map_append, List.prod_append]
    rw [happ]; ring
  rw [hm2_eq] at hget4
  have hget3' := hpres4 m1Idx _ hget3
  have hadd_eq : linLitPoly l * linClausePoly Cnd + linLitPoly l.neg * linClausePoly Cnd =
      linClausePoly Cnd := by
    rw [linLitPoly_neg l]
    calc
      linLitPoly l * linClausePoly Cnd + (linLitPoly l + 1) * linClausePoly Cnd =
          (linLitPoly l * linClausePoly Cnd + linLitPoly l * linClausePoly Cnd) + linClausePoly Cnd := by
        ring
      _ = 0 + linClausePoly Cnd := by rw [mvpoly_add_self]
      _ = linClausePoly Cnd := zero_add _
  have hdeg_cnd : polyDeg (linLitPoly l * linClausePoly Cnd +
      linLitPoly l.neg * linClausePoly Cnd) ≤ D := by
    rw [hadd_eq]
    exact le_trans (polyDeg_linClausePoly_le Cnd) (by omega)
  obtain ⟨⟨b5, cndIdx⟩, hpres5, hget5⟩ := pcPushAdd b4 hget3' hget4 hdeg_cnd
  rw [hadd_eq] at hget5
  let dups := listDiff C Cnd
  have hcntC : ∀ y ∈ Cnd, Cnd.count y ≤ C.count y := fun y hy => by
    have h1 := List.nodup_iff_count_le_one.mp hCnd_nd y
    have h2 := list_count_add_one_of_mem y C ((List.dedup_sublist C).mem hy)
    omega
  have hpermC : C.Perm (Cnd ++ dups) := listDiff_perm C Cnd hcntC
  have hlenC : Cnd.length + dups.length = C.length := listDiff_length_add C Cnd hcntC
  have hdeg_dups : linClausePoly Cnd = 0 ∨ polyDeg (linClausePoly Cnd) + dups.length ≤ D :=
    Or.inr (by have hpc := polyDeg_linClausePoly_le Cnd; omega)
  obtain ⟨⟨bf, outIdx⟩, hpresf, hgetf⟩ :=
    pcMulLinClause dups b5 cndIdx (linClausePoly Cnd) hget5 hdeg_dups
  have hdup_eq : linClausePoly dups * linClausePoly Cnd = linClausePoly C := by
    rw [linClausePoly_perm hpermC]
    simp [linClausePoly, List.map_append, List.prod_append, mul_comm]
  rw [hdup_eq] at hgetf
  exact ⟨(bf, outIdx), fun i q hq => hpresf i q (hpres5 i q (hpres4 i q (hpres3 i q (hpres2 i q (hpres1 i q hq))))),
    hgetf⟩

private noncomputable def pcCompileSteps {n D : Nat} {cnf : CNF n}
    (axioms : List (MvPolynomial (Fin n) (ZMod 2)))
    (hax : axioms = cnf.map (clausePoly (ZMod 2))) :
    ∀ (steps : List (DAGResXorStep n)) (prev : List (LinClause n))
      (b : PCBuild axioms D) (idxMap : Nat → Nat),
      dagResXorStepsValid cnf prev steps = true →
      (∀ C ∈ prev, C.length ≤ D) →
      (∀ s ∈ steps, s.clause.length + 1 ≤ D) →
      (∀ (i : Nat) (C : LinClause n), prev[i]? = some C →
        pcLine? axioms b.steps (idxMap i) = some (linClausePoly C)) →
      { r : PCBuild axioms D × (Nat → Nat) //
        (∀ (i : Nat) (C : LinClause n),
          listAt? (prev ++ steps.map DAGResXorStep.clause) i = some C →
          pcLine? axioms r.1.steps (r.2 i) = some (linClausePoly C)) }
  | [], prev, b, idxMap, _, _, _, hmap =>
      ⟨(b, idxMap), fun i C hi => hmap i C (by simpa [listAt?] using hi)⟩
  | s :: rest, prev, b, idxMap, hval, hprevD, hstepsD, hmap => by
      dsimp only [dagResXorStepsValid] at hval
      obtain ⟨hsVal, hrestVal⟩ := Bool.and_eq_true_iff.mp hval
      have hsD : s.clause.length + 1 ≤ D := hstepsD s List.mem_cons_self
      have hstep : { r : PCBuild axioms D × Nat //
          (∀ (i : Nat) (q : MvPolynomial (Fin n) (ZMod 2)),
            pcLine? axioms b.steps i = some q →
            pcLine? axioms r.1.steps i = some q) ∧
          pcLine? axioms r.1.steps r.2 = some (linClausePoly s.clause) } := by
        cases s with
        | axiomClause C =>
            have hC : C ∈ cnf := of_decide_eq_true hsVal
            have hex : ∃ j : Nat, ∃ hj : j < cnf.length, cnf[j]'hj = C := by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC
              exact ⟨j, hj, rfl⟩
            let j := Classical.choose hex
            have hj_spec := Classical.choose_spec hex
            have hj_ax : j < axioms.length := by rw [hax, List.length_map]; exact hj_spec.1
            have hax_eq : axioms[j]'hj_ax = linClausePoly (clauseToLinClause C) := by
              rw [linClausePoly_clauseToLinClause]
              have hcj : cnf[j]'hj_spec.1 = C := hj_spec.2
              subst hax
              simp [hcj]
            have hdeg : polyDeg (axioms[j]'hj_ax) ≤ D := by
              rw [hax_eq]
              exact le_trans (polyDeg_linClausePoly_le _) (by
                dsimp only [DAGResXorStep.clause] at hsD; omega)
            obtain ⟨r, hpres, hget⟩ := pcPushAxiom b j hj_ax hdeg
            rw [hax_eq] at hget
            exact ⟨r, hpres, hget⟩
        | taut C S =>
            exact pcCompileTaut C S hsVal b hsD
        | weaken idx C W =>
            dsimp only [DAGResXorStep.isValid] at hsVal
            cases hprev : prev[idx]? with
            | none => rw [hprev] at hsVal; cases hsVal
            | some C₀ =>
                rw [hprev] at hsVal
                have hC0len : C₀.length ≤ D := hprevD C₀ (List.mem_of_getElem? hprev)
                exact pcCompileWeaken C₀ C W hsVal b (idxMap idx) (hmap idx C₀ hprev) hC0len hsD
        | resolve l iL iR C =>
            dsimp only [DAGResXorStep.isValid] at hsVal
            cases hL : prev[iL]? with
            | none => rw [hL] at hsVal; cases hsVal
            | some C₁ =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hsVal; cases hsVal
                | some C₂ =>
                    rw [hL, hR] at hsVal
                    obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.mp hsVal
                    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h123
                    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
                    have hl1 : l ∈ C₁ := of_decide_eq_true h1
                    have hl2 : l.neg ∈ C₂ := of_decide_eq_true h2
                    have hc1 : ∀ e ∈ C₁, e = l ∨ e ∈ C := fun e he => by
                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h3 e he) with heq | hm
                      · exact Or.inl (of_decide_eq_true heq)
                      · exact Or.inr (of_decide_eq_true hm)
                    have hc2 : ∀ e ∈ C₂, e = l.neg ∨ e ∈ C := fun e he => by
                      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 e he) with heq | hm
                      · exact Or.inl (of_decide_eq_true heq)
                      · exact Or.inr (of_decide_eq_true hm)
                    exact pcCompileResolve l C hl1 hl2 hc1 hc2 b (idxMap iL) (idxMap iR)
                      (hmap iL C₁ hL) (hmap iR C₂ hR)
                      (hprevD C₁ (List.mem_of_getElem? hL))
                      (hprevD C₂ (List.mem_of_getElem? hR)) hsD
      obtain ⟨⟨b1, sIdx⟩, hpres1, hget1⟩ := hstep
      let idxMap' : Nat → Nat := fun i => if i = prev.length then sIdx else idxMap i
      have hmap' : ∀ (i : Nat) (C : LinClause n), listAt? (prev ++ [s.clause]) i = some C →
          pcLine? axioms b1.steps (idxMap' i) = some (linClausePoly C) := by
        intro i C hi
        dsimp only [idxMap', listAt?] at hi ⊢
        by_cases hip : i < prev.length
        · have hne : i ≠ prev.length := by omega
          simp only [hne, ↓reduceIte]
          rw [List.getElem?_append_left hip] at hi
          exact hpres1 (idxMap i) _ (hmap i C hi)
        · have hieq : i = prev.length := by
            by_contra hne
            have hge : prev.length + 1 ≤ i := by omega
            rw [List.getElem?_eq_none (by simpa using hge)] at hi
            cases hi
          subst hieq
          simp only [↓reduceIte]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at hi
          obtain rfl := Option.some.inj hi
          exact hget1
      have hprevD' : ∀ C ∈ prev ++ [s.clause], C.length ≤ D := fun C hC => by
        rcases List.mem_append.mp hC with h1 | h2
        · exact hprevD C h1
        · rcases List.mem_singleton.mp h2 with rfl; omega
      obtain ⟨⟨bf, idxMapf⟩, hmapf⟩ :=
        pcCompileSteps axioms hax rest (prev ++ [s.clause]) b1 idxMap' hrestVal hprevD'
          (fun t ht => hstepsD t (List.mem_cons_of_mem _ ht))
          (fun i C hi => hmap' i C hi)
      refine ⟨(bf, idxMapf), fun i C hi => ?_⟩
      apply hmapf i C
      simpa [listAt?, List.append_assoc] using hi

private theorem foldl_max_le_of_all {α : Type} (f : α → Nat) (xs : List α)
    (init bound : Nat) (hinit : init ≤ bound) (hall : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun m x => max m (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      exact ih (max init (f x)) (max_le hinit (hall x List.mem_cons_self))
        (fun y hy => hall y (List.mem_cons_of_mem _ hy))

/-- **In-House `[GK18]` Theorem (`GOR '24` Theorem 4.8):** Every `DAGResXorProof cnf` compiles
constructively into a `PCProof (ZMod 2)` refutation of `cnf.map (clausePoly (ZMod 2))` of
polynomial-calculus degree at most `π.width + 1` (zero external algebraic black-boxes). -/
theorem gk18_dagResXor_to_pcF2 {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf) :
    ∃ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), π_pc.deg ≤ π.width + 1 := by
  let D := π.width + 1
  have hstepsD : ∀ s ∈ π.steps, s.clause.length + 1 ≤ D := fun s hs =>
    Nat.succ_le_succ (dagResXorProof_step_width_le π hs)
  obtain ⟨⟨b, idxMap⟩, hmap⟩ := pcCompileSteps (cnf.map (clausePoly (ZMod 2))) rfl π.steps []
    (PCBuild.empty _ D) (fun _ => 0) π.valid (fun _ h => by cases h) hstepsD
    (fun i _ h => by cases h)
  have hlastIdx : π.steps.length - 1 < (π.steps.map DAGResXorStep.clause).length := by
    rw [List.length_map]
    exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
  have hgetNil : listAt? (([] : List (LinClause n)) ++ π.steps.map DAGResXorStep.clause)
      (π.steps.length - 1) = some ([] : LinClause n) := by
    dsimp only [listAt?]
    rw [List.nil_append, List.getElem?_eq_getElem hlastIdx, List.getElem_map,
      ← List.getLast_eq_getElem π.nonempty, π.last_nil]
  have hpcOne := hmap (π.steps.length - 1) [] hgetNil
  have h1eq : linClausePoly ([] : LinClause n) = 1 := rfl
  rw [h1eq] at hpcOne
  have hfinEv : pcEvalStep (cnf.map (clausePoly (ZMod 2)))
      (pcLines (cnf.map (clausePoly (ZMod 2))) b.steps)
      (.lincomb (1 : ZMod 2) (idxMap (π.steps.length - 1)) 0 0) = 1 := by
    dsimp only [pcEvalStep]
    rw [list_getD_eq_of_pcLine? hpcOne, one_smul, zero_smul, add_zero]
  obtain ⟨⟨bf, fIdx⟩, hbf_eq, _, _⟩ :=
    b.push (.lincomb 1 (idxMap (π.steps.length - 1)) 0 0) (by rw [hfinEv, polyDeg_one]; exact Nat.zero_le _)
  have hlastOne : (pcLines (cnf.map (clausePoly (ZMod 2))) bf.steps).getLast? = some 1 := by
    rw [hbf_eq, pcLines_append_single]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hfinEv]
  refine ⟨⟨bf.steps, hlastOne⟩, ?_⟩
  dsimp only [PCProof.deg]
  exact foldl_max_le_of_all id _ 0 D (Nat.zero_le D) fun d hd => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact bf.deg_le p hp

/-- **Width-Tree Form of `[GK18]` (`GOR '24` Theorem 4.8):** Every width-`w` `Res(⊕)` refutation
tree of `cnfToLinCNF cnf` yields a `PCProof (ZMod 2)` refutation of degree at most `w + 1`. -/
theorem gk18_widthTree_to_pcF2 {n : Nat} {cnf : CNF n} {w : Nat}
    (t : WidthResXorTree (cnfToLinCNF cnf) w []) :
    ∃ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), π_pc.deg ≤ w + 1 := by
  obtain ⟨δ, hδ⟩ := widthResXorTree_to_dagProof t
  obtain ⟨π_pc, hdeg⟩ := gk18_dagResXor_to_pcF2 δ
  exact ⟨π_pc, le_trans hdeg (Nat.succ_le_succ hδ)⟩

end GK18Compiler

/-! ## Section 2: `GOR '24` Corollary 4.9 & Theorem 4.14 (`graphFPHPCNF` & Dense `fphpCNF n`) -/

section DegreeToSpaceAndMN15

/-- Any `PC_{𝔽₂}` degree lower bound `W` forces every `DAGResXorProof cnf` to have width
at least `W - 1`, refutes `DerivableWidth (cnfToLinCNF cnf) w []` whenever `w + 1 < W`, and
forces `W - 1 ≤ minResXorWidth cnf` when `cnf.Unsatisfiable`. -/
theorem gk18_minResXorWidth_ge_pcF2_deg {n : Nat} {cnf : CNF n} {W : Nat}
    (hpc : ∀ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), W ≤ π_pc.deg) :
    (∀ δ : DAGResXorProof cnf, W - 1 ≤ δ.width) ∧
    (∀ w : Nat, w + 1 < W → ¬ DerivableWidth (cnfToLinCNF cnf) w []) ∧
    (cnf.Unsatisfiable → W - 1 ≤ minResXorWidth cnf) := by
  refine ⟨fun δ => ?_, fun w hw ⟨t⟩ => ?_, fun hunsat => ?_⟩
  · obtain ⟨π_pc, hdeg⟩ := gk18_dagResXor_to_pcF2 δ
    have hW := hpc π_pc
    omega
  · obtain ⟨π_pc, hdeg⟩ := gk18_widthTree_to_pcF2 t
    have hW := hpc π_pc
    omega
  · have hsat : PNP.SATCertificate.satWord
        (PNP.SATCertificate.encodeFormula (CNF.toFormula cnf)) = false := by
      rw [PNP.SATCertificate.satWord_encodeFormula]
      exact (CNF.unsat_iff_sat_false cnf).mp hunsat
    obtain ⟨pf, hpf⟩ := PNP.DAGResolutionVerifier.dagResVerifier.complete_unsat hsat
    obtain ⟨π₀, _⟩ := PNP.DAGResolutionVerifier.dagResVerifier_accepts_cnf_sound hpf
    obtain ⟨δ₀, _⟩ := dagRes_to_dagResXor π₀
    have hne : { k : Nat | ∃ δ : DAGResXorProof cnf, δ.width ≤ k }.Nonempty :=
      ⟨δ₀.width, δ₀, le_rfl⟩
    have hmem : minResXorWidth cnf ∈ { k : Nat | ∃ δ : DAGResXorProof cnf, δ.width ≤ k } :=
      Nat.sInf_mem hne
    obtain ⟨δ, hδ⟩ := hmem
    obtain ⟨π_pc, hdeg⟩ := gk18_dagResXor_to_pcF2 δ
    have hW := hpc π_pc
    omega

/-- **`GOR '24` Corollary 4.9 (`Space_{Res(⊕)}(φ) ≥ Deg_{𝔽₂}(φ) - r - 2`):**
For any `r`-CNF formula `cnf`, if every `PC_{𝔽₂}` refutation of `cnf` has degree at least `W`,
then every semantic and certified blackboard `Res(⊕)` refutation of `cnf` uses clause space at
least `W - r - 2`. -/
theorem cor_4_9_resXorSpace_ge_pcF2_deg {n : Nat} {cnf : CNF n} {r W : Nat}
    (hr : IsCNFWidth r cnf)
    (hpc : ∀ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), W ≤ π_pc.deg) :
    (∀ π : ResXorSemSpaceProof cnf, W - r - 2 ≤ resXorSemClauseSpace π) ∧
    (∀ π : ResXorSpaceProof cnf, W - r - 2 ≤ resXorClauseSpace π) := by
  by_cases hW2 : W < 2
  · have hz : W - r - 2 = 0 := by omega
    rw [hz]
    exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · have h2W : 2 ≤ W := Nat.le_of_not_lt hW2
    have hnoref := (gk18_minResXorWidth_ge_pcF2_deg hpc).2.1 (W - 2) (by omega)
    have hsubEq : W - r - 2 = (W - 2) - r := by omega
    rw [hsubEq]
    exact ⟨fun π => resXorSem_space_ge_width_cutoff hr hnoref π,
      fun π => resXor_space_ge_width_cutoff hr hnoref π⟩

/-- **`GOR '24` Theorem 4.14 (`FPHP(G)`, Sparse Constant-Width Expander):**
For every `n ≥ 80000`, `G := explicitBoundaryGraph n hn'` yields an unsatisfiable `12`-CNF
`graphFPHPCNF G` with `≤ 12 * (n + 1)` variables whose `Res(⊕)` width is `≥ n / 80000` and whose
semantic and certified blackboard `Res(⊕)` clause space is at least `n / 80000 - 13`. -/
theorem thm_4_14_graphFPHP_resXorSpace_lb {n : Nat} (hn : 80000 ≤ n) :
    let hn' : 1000 ≤ n := by omega
    let G := explicitBoundaryGraph n hn'
    (graphFPHPCNF G).Unsatisfiable ∧
    IsCNFWidth 12 (graphFPHPCNF G) ∧
    G.numEdges ≤ 12 * (n + 1) ∧
    n / 80000 ≤ minResXorWidth (graphFPHPCNF G) ∧
    (∀ π : ResXorSemSpaceProof (graphFPHPCNF G), n / 80000 - 13 ≤ resXorSemClauseSpace π) ∧
    (∀ π : ResXorSpaceProof (graphFPHPCNF G), n / 80000 - 13 ≤ resXorClauseSpace π) := by
  intro hn' G
  obtain ⟨hunsat, hml, hnumE, hPC, _⟩ := mn15_thm_4_10 (ZMod 2) hn
  have hr12 : IsCNFWidth 12 (graphFPHPCNF G) := fun C hC =>
    le_trans (PNP.PCRMultilinearizationCore.length_le_cnfMaxLen hC) hml
  have hw := (gk18_minResXorWidth_ge_pcF2_deg hPC).2.2 hunsat
  have hsp := cor_4_9_resXorSpace_ge_pcF2_deg hr12 hPC
  have hsubEq1 : n / 80000 + 1 - 1 = n / 80000 := by omega
  have hsubEq2 : n / 80000 + 1 - 12 - 2 = n / 80000 - 13 := by omega
  rw [hsubEq1] at hw
  rw [hsubEq2] at hsp
  exact ⟨hunsat, hr12, hnumE, hw, hsp.1, hsp.2⟩

/-- Zero-restriction map from dense `fphpCNF n` variables `Fin ((n + 1) * n)` onto sparse
`graphFPHPCNF G` edge variables `Option (Fin G.numEdges)`. -/
def fphpGraphZeroRestrictMap {n : Nat}
    (G : PNP.OntoAndBijectivePHPCore.BipartitePHPGraph (n + 1) n) :
    Fin ((n + 1) * n) → Option (Fin G.numEdges) :=
  fun v => G.edgeOf (decodePhpVar n v).1 (decodePhpVar n v).2

private theorem foldr_xor_ite_single_nat {a b : Nat} (r : Fin a → Option (Fin b))
    (v : Fin a) (j : Fin b) :
    ∀ (xs : List (Fin a)), xs.Nodup →
      (v ∈ xs → (xs.foldr (fun i acc =>
        if r i == some j then xor ((f2Unit a v) i) acc else acc) false) =
        match r v with | some e => f2Unit b e j | none => false) ∧
      (v ∉ xs → (xs.foldr (fun i acc =>
        if r i == some j then xor ((f2Unit a v) i) acc else acc) false) = false)
  | [], _ => ⟨fun h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | x :: xs, hnd => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      have ih := foldr_xor_ite_single_nat r v j xs hxs_nd
      dsimp only [List.foldr_cons]
      by_cases hxv : x = v
      · subst hxv
        have hf : (f2Unit a x) x = true := by simp [f2Unit]
        rw [hf, ih.2 hx_nin]
        constructor
        · intro _
          cases hrx : r x with
          | none => simp
          | some e =>
              dsimp only [f2Unit]
              by_cases hej : e = j
              · subst hej; simp
              · have hne : j ≠ e := Ne.symm hej
                simp [hej, hne]
        · intro hbad; exact False.elim (hbad List.mem_cons_self)
      · have hf : (f2Unit a v) x = false := by
          dsimp only [f2Unit]
          have hne : v ≠ x := Ne.symm hxv
          simp [hxv, hne]
        rw [hf]
        have hstep : (if r x == some j then xor false
              (xs.foldr (fun i acc =>
                if r i == some j then xor (f2Unit a v i) acc else acc) false)
            else xs.foldr (fun i acc =>
              if r i == some j then xor (f2Unit a v i) acc else acc) false) =
            xs.foldr (fun i acc =>
              if r i == some j then xor (f2Unit a v i) acc else acc) false := by
          split_ifs <;> simp
        rw [hstep]
        constructor
        · intro hm
          rcases List.mem_cons.mp hm with rfl | hxs
          · exact False.elim (hxv rfl)
          · exact ih.1 hxs
        · intro hnot
          exact ih.2 fun hm => hnot (List.mem_cons_of_mem _ hm)

private theorem linLitZeroRestrict_unit_some {a b : Nat} (r : Fin a → Option (Fin b))
    {v : Fin a} {e : Fin b} (hv : r v = some e) (sgn : Bool) :
    linLitZeroRestrict r (litToLinLit ⟨v, sgn⟩) = litToLinLit ⟨e, sgn⟩ := by
  dsimp only [linLitZeroRestrict, litToLinLit]
  congr 1
  funext j
  have h := (foldr_xor_ite_single_nat r v j (List.finRange a) (List.nodup_finRange a)).1
    (List.mem_finRange v)
  rw [hv] at h
  exact h

private theorem linLitZeroRestrict_unit_none {a b : Nat} (r : Fin a → Option (Fin b))
    {v : Fin a} (hv : r v = none) (sgn : Bool) :
    linLitZeroRestrict r (litToLinLit ⟨v, sgn⟩) = ⟨f2Zero b, sgn⟩ := by
  dsimp only [linLitZeroRestrict, litToLinLit]
  congr 1
  funext j
  have h := (foldr_xor_ite_single_nat r v j (List.finRange a) (List.nodup_finRange a)).1
    (List.mem_finRange v)
  rw [hv] at h
  exact h

private theorem mem_pairwiseNegClauses_either {m : Nat} {u v : Fin m} (hne : u ≠ v) :
    ∀ {xs : List (Fin m)}, u ∈ xs → v ∈ xs →
      [⟨u, false⟩, ⟨v, false⟩] ∈ PNP.OntoAndBijectivePHPCore.pairwiseNegClauses xs ∨
      [⟨v, false⟩, ⟨u, false⟩] ∈ PNP.OntoAndBijectivePHPCore.pairwiseNegClauses xs
  | [], hu, _ => by cases hu
  | w :: ws, hu, hv => by
      dsimp only [PNP.OntoAndBijectivePHPCore.pairwiseNegClauses]
      rcases List.mem_cons.mp hu with rfl | hu' <;>
        rcases List.mem_cons.mp hv with rfl | hv'
      · exact False.elim (hne rfl)
      · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv', rfl⟩))
      · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu', rfl⟩))
      · rcases mem_pairwiseNegClauses_either hne hu' hv' with h1 | h2
        · exact Or.inl (List.mem_append_right _ h1)
        · exact Or.inr (List.mem_append_right _ h2)

private theorem linClauseZeroRestrict_fphp_pair {n : Nat}
    (G : PNP.OntoAndBijectivePHPCore.BipartitePHPGraph (n + 1) n)
    (v₁ v₂ : Fin ((n + 1) * n))
    (hr_some : ∀ e₁ e₂ : Fin G.numEdges,
      fphpGraphZeroRestrictMap G v₁ = some e₁ →
      fphpGraphZeroRestrictMap G v₂ = some e₂ →
      e₁ ≠ e₂ ∧ ∃ D ∈ graphFPHPCNF G,
        ([⟨e₁, false⟩, ⟨e₂, false⟩] : Clause G.numEdges).toFinset = D.toFinset) :
    (∀ a : F2Vec G.numEdges,
      (linClauseZeroRestrict (fphpGraphZeroRestrictMap G)
        (clauseToLinClause [⟨v₁, false⟩, ⟨v₂, false⟩])).eval a = true) ∨
    (∃ D ∈ graphFPHPCNF G,
      (linClauseZeroRestrict (fphpGraphZeroRestrictMap G)
        (clauseToLinClause [⟨v₁, false⟩, ⟨v₂, false⟩])).toFinset =
      (clauseToLinClause D).toFinset) := by
  let r : Fin ((n + 1) * n) → Option (Fin G.numEdges) := fphpGraphZeroRestrictMap G
  cases hr1 : r v₁ with
  | none =>
      left; intro a
      rw [linClauseZeroRestrict_eval, eval_clauseToLinClause]
      have hr1' : fphpGraphZeroRestrictMap G v₁ = none := hr1
      simp only [Clause.eval, List.any_cons, Lit.eval, pullbackZero, hr1', beq_self_eq_true, Bool.true_or]
  | some e₁ =>
      cases hr2 : r v₂ with
      | none =>
          left; intro a
          rw [linClauseZeroRestrict_eval, eval_clauseToLinClause]
          have hr2' : fphpGraphZeroRestrictMap G v₂ = none := hr2
          simp only [Clause.eval, List.any_cons, Lit.eval, pullbackZero, hr2', beq_self_eq_true,
            Bool.true_or, Bool.or_true]
      | some e₂ =>
          right
          obtain ⟨_, D, hD, hset⟩ := hr_some e₁ e₂ hr1 hr2
          refine ⟨D, hD, ?_⟩
          have hl1 := linLitZeroRestrict_unit_some r hr1 false
          have hl2 := linLitZeroRestrict_unit_some r hr2 false
          have hne1 : litToLinLit ⟨e₁, false⟩ ≠ ⟨f2Zero G.numEdges, true⟩ := by
            intro h; cases (congrArg LinLit.rhs h)
          have hne2 : litToLinLit ⟨e₂, false⟩ ≠ ⟨f2Zero G.numEdges, true⟩ := by
            intro h; cases (congrArg LinLit.rhs h)
          have hLHS : (linClauseZeroRestrict r (clauseToLinClause [⟨v₁, false⟩, ⟨v₂, false⟩])).toFinset =
              (clauseToLinClause [⟨e₁, false⟩, ⟨e₂, false⟩]).toFinset := by
            simp only [linClauseZeroRestrict, clauseToLinClause, List.map_cons, List.map_nil,
              hl1, hl2, List.filter_cons, decide_eq_true hne1, decide_eq_true hne2, ↓reduceIte,
              List.filter_nil]
          rw [hLHS]
          ext e
          simp only [clauseToLinClause, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨l, hl, rfl⟩
            have hlD : l ∈ D := List.mem_toFinset.mp (hset ▸ List.mem_toFinset.mpr hl)
            exact ⟨l, hlD, rfl⟩
          · rintro ⟨l, hl, rfl⟩
            have hlP : l ∈ ([⟨e₁, false⟩, ⟨e₂, false⟩] : Clause G.numEdges) :=
              List.mem_toFinset.mp (hset.symm ▸ List.mem_toFinset.mpr hl)
            exact ⟨l, hlP, rfl⟩

/-- **`GOR '24` Theorem 4.14 (Dense `FPHP_{n+1}^n`):** Embedding `explicitBoundaryGraph n hn'`
inside complete `FPHP_{n+1}^n` (`OntoAndBijectivePHPCore.fphpCNF n`) via `resXorSemSpace_zeroRestrict`
gives `n / 80000 - 13 ≤ resXorSemClauseSpace π` and `n / 80000 - 13 ≤ resXorClauseSpace π` for all
`n ≥ 80000`. -/
theorem thm_4_14_dense_fphp_resXorSpace_lb {n : Nat} (hn : 80000 ≤ n) :
    (∀ π : ResXorSemSpaceProof (PNP.OntoAndBijectivePHPCore.fphpCNF n),
      n / 80000 - 13 ≤ resXorSemClauseSpace π) ∧
    (∀ π : ResXorSpaceProof (PNP.OntoAndBijectivePHPCore.fphpCNF n),
      n / 80000 - 13 ≤ resXorClauseSpace π) := by
  have hn' : 1000 ≤ n := by omega
  let G : PNP.OntoAndBijectivePHPCore.BipartitePHPGraph (n + 1) n := explicitBoundaryGraph n hn'
  let r : Fin ((n + 1) * n) → Option (Fin G.numEdges) := fphpGraphZeroRestrictMap G
  have hr_phpVar : ∀ (i : Fin (n + 1)) (j : Fin n), r (phpVar n i j) = G.edgeOf i j := by
    intro i j
    dsimp only [r, fphpGraphZeroRestrictMap]
    have hinj := phpVar_inj (phpVar_decodePhpVar n (phpVar n i j))
    rw [hinj.1, hinj.2]
  have hmap : ∀ C ∈ PNP.OntoAndBijectivePHPCore.fphpCNF n,
      (∀ a : F2Vec G.numEdges, (linClauseZeroRestrict r (clauseToLinClause C)).eval a = true) ∨
      (∃ D ∈ graphFPHPCNF G,
        (linClauseZeroRestrict r (clauseToLinClause C)).toFinset =
          (clauseToLinClause D).toFinset) := by
    intro C hC
    rcases List.mem_append.mp hC with hphp | hfunc
    · rcases List.mem_append.mp hphp with htot | hinj
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
        right
        let D : Clause G.numEdges := (G.pigeonEdges i).map fun e => ⟨e, true⟩
        have hD : D ∈ graphFPHPCNF G := List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
        refine ⟨D, hD, ?_⟩
        ext ell
        simp only [linClauseZeroRestrict, clauseToLinClause, phpTotalityClause, List.mem_toFinset,
          List.mem_filter, List.mem_map, decide_eq_true_eq, D]
        constructor
        · rintro ⟨⟨e0, ⟨l, ⟨j, _, rfl⟩, rfl⟩, rfl⟩, hne0⟩
          cases hrj : r (phpVar n i j) with
          | none =>
              rw [linLitZeroRestrict_unit_none r hrj true] at hne0
              exact absurd rfl hne0
          | some e =>
              rw [linLitZeroRestrict_unit_some r hrj true]
              have he_edge : G.edgeOf i j = some e := by rwa [← hr_phpVar i j]
              have hsrc : G.src e = i := ((G.edgeOf_some_iff i j e).mp he_edge).1
              exact ⟨⟨e, true⟩, ⟨e, (G.mem_pigeonEdges_iff i e).mpr hsrc, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
          have hsrc : G.src e = i := (G.mem_pigeonEdges_iff i e).mp he
          have he_edge : G.edgeOf i (G.dst e) = some e := (G.edgeOf_some_iff i (G.dst e) e).mpr ⟨hsrc, rfl⟩
          have hr_ed : r (phpVar n i (G.dst e)) = some e := by rwa [hr_phpVar i (G.dst e)]
          have hne0 : litToLinLit (⟨e, true⟩ : Lit G.numEdges) ≠ ⟨f2Zero G.numEdges, true⟩ := by
            intro h
            have h0 := congrFun (congrArg LinLit.vec h) e
            simp [litToLinLit, f2Unit, f2Zero] at h0
          refine ⟨⟨litToLinLit ⟨phpVar n i (G.dst e), true⟩,
            ⟨⟨phpVar n i (G.dst e), true⟩, ⟨G.dst e, List.mem_finRange _, rfl⟩, rfl⟩,
            linLitZeroRestrict_unit_some r hr_ed true⟩, hne0⟩
      · obtain ⟨i₁, _, hm1⟩ := List.mem_flatMap.mp hinj
        obtain ⟨i₂, hi2, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm2
        have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi2).2
        have hi12 : i₁ ≠ i₂ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        dsimp only [phpInjectivityClause]
        refine linClauseZeroRestrict_fphp_pair G (phpVar n i₁ j) (phpVar n i₂ j) ?_
        intro e₁ e₂ hr1 hr2
        have he1 : G.edgeOf i₁ j = some e₁ := by rwa [← hr_phpVar i₁ j]
        have he2 : G.edgeOf i₂ j = some e₂ := by rwa [← hr_phpVar i₂ j]
        have hs1 := ((G.edgeOf_some_iff i₁ j e₁).mp he1).1
        have hd1 := ((G.edgeOf_some_iff i₁ j e₁).mp he1).2
        have hs2 := ((G.edgeOf_some_iff i₂ j e₂).mp he2).1
        have hd2 := ((G.edgeOf_some_iff i₂ j e₂).mp he2).2
        have hne_e : e₁ ≠ e₂ := fun h => hi12 (by rw [← hs1, ← hs2, h])
        refine ⟨hne_e, ?_⟩
        rcases mem_pairwiseNegClauses_either hne_e
            ((G.mem_holeEdges_iff j e₁).mpr hd1) ((G.mem_holeEdges_iff j e₂).mpr hd2) with hA | hB
        · refine ⟨_, List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hA⟩)), rfl⟩
        · refine ⟨_, List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hB⟩)), ?_⟩
          ext x; simp [or_comm]
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfunc
      obtain ⟨j₁, _, hj1⟩ := List.mem_flatMap.mp hi
      obtain ⟨j₂, hj2, rfl⟩ := List.mem_map.mp hj1
      have hlt : j₁.val < j₂.val := of_decide_eq_true (List.mem_filter.mp hj2).2
      have hj12 : j₁ ≠ j₂ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      dsimp only [PNP.AC0FregeTseitinCore.pigeonFuncClause]
      refine linClauseZeroRestrict_fphp_pair G (phpVar n i j₁) (phpVar n i j₂) ?_
      intro e₁ e₂ hr1 hr2
      have he1 : G.edgeOf i j₁ = some e₁ := by rwa [← hr_phpVar i j₁]
      have he2 : G.edgeOf i j₂ = some e₂ := by rwa [← hr_phpVar i j₂]
      have hs1 := ((G.edgeOf_some_iff i j₁ e₁).mp he1).1
      have hd1 := ((G.edgeOf_some_iff i j₁ e₁).mp he1).2
      have hs2 := ((G.edgeOf_some_iff i j₂ e₂).mp he2).1
      have hd2 := ((G.edgeOf_some_iff i j₂ e₂).mp he2).2
      have hne_e : e₁ ≠ e₂ := fun h => hj12 (by rw [← hd1, ← hd2, h])
      refine ⟨hne_e, ?_⟩
      rcases mem_pairwiseNegClauses_either hne_e
          ((G.mem_pigeonEdges_iff i e₁).mpr hs1) ((G.mem_pigeonEdges_iff i e₂).mpr hs2) with hA | hB
      · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hA⟩), rfl⟩
      · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hB⟩), ?_⟩
        ext x; simp [or_comm]
  have hG_lb := (thm_4_14_graphFPHP_resXorSpace_lb hn).2.2.2.2.1
  constructor
  · intro π
    obtain ⟨π', hle⟩ := resXorSemSpace_zeroRestrict r hmap π
    exact le_trans (hG_lb π') hle
  · intro π
    obtain ⟨π', hsp⟩ := resXorSpace_to_semSpace π
    rw [← hsp]
    obtain ⟨π'', hle⟩ := resXorSemSpace_zeroRestrict r hmap π'
    exact le_trans (hG_lb π'') hle

end DegreeToSpaceAndMN15

/-! ## Section 3: Clocked `Type 0` Bridge, Unconditional Atlas, & Peano-Isolated Capstone -/

section Type0AndAtlas

/-- **Clocked `Type 0` Cook–Reckhow / `BinaryMachine` Bridge:**
Connects `CorePolyTimeFn ↔ BMPolyTimeFn`, the concrete clocked `DAG-Res` system and verifier
(`dagResSystem` / `dagResVerifier`), `DAGResProof → DAGResXorProof → PC_{𝔽₂}`, the linear
`DAG-Res` width obstruction on sparse `FPHP_{n+1}^n`, and Krajíček–Pudlák optimality
(`IsOptimalProofSystem U → CoNP_Q4_Model`). -/
theorem gor24_clocked_type0_width_and_poly_bridge :
    (∀ f : List Bool → List Bool,
      PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔ PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
    (∀ {n : Nat} {cnf : CNF n} {pf : List Bool},
      PNP.DAGResolutionVerifier.dagResVerifier.accepts
        (PNP.SATCertificate.encodeFormula (CNF.toFormula cnf)) pf = true →
      ∃ δ : DAGResXorProof cnf, δ.size ≤ pf.length ∧
        ∃ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), π_pc.deg ≤ δ.width + 1) ∧
    (∀ {n : Nat} (hn : 80000 ≤ n) {pf : List Bool},
      let hn' : 1000 ≤ n := by omega
      let G := explicitBoundaryGraph n hn'
      PNP.DAGResolutionVerifier.dagResVerifier.accepts
        (PNP.SATCertificate.encodeFormula (CNF.toFormula (graphFPHPCNF G))) pf = true →
      ∃ δ : DAGResXorProof (graphFPHPCNF G), δ.size ≤ pf.length ∧ n / 80000 ≤ δ.width) ∧
    (∀ U : PNP.OptimalProofSystems.CookReckhowVerifier,
      PNP.OptimalProofSystems.IsOptimalProofSystem U →
      PNP.OptimalProofSystems.CoNP_Q4_Model) := by
  refine ⟨PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn, ?_, ?_,
    PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4⟩
  · intro n cnf pf hacc
    obtain ⟨π, hsz⟩ := PNP.DAGResolutionVerifier.dagResVerifier_accepts_cnf_sound hacc
    obtain ⟨δ, hδsz⟩ := dagRes_to_dagResXor π
    obtain ⟨π_pc, hdeg⟩ := gk18_dagResXor_to_pcF2 δ
    exact ⟨δ, hδsz ▸ hsz, π_pc, hdeg⟩
  · intro n hn pf hn' G hacc
    obtain ⟨π, hsz⟩ := PNP.DAGResolutionVerifier.dagResVerifier_accepts_cnf_sound hacc
    obtain ⟨δ, hδsz⟩ := dagRes_to_dagResXor π
    have hPC := (mn15_thm_4_10 (ZMod 2) hn).2.2.2.1
    have hw := (gk18_minResXorWidth_ge_pcF2_deg hPC).1 δ
    exact ⟨δ, hδsz ▸ hsz, by omega⟩

/-- **Peano-Free Unconditional `GOR '24` Atlas (`Thms 3.1/3.2`, `3.4`, `3.6`, `3.9`, `4.7`, `4.8`,
`Cor 4.9`, `Thm 4.14`, & Clocked `Type 0`):** Unites the complete Gryaznov–Ovcharov–Riazanov
theory across Modules 1–4 with zero `Peano` consistency assumptions:
1. `m`-extensibility exponential tree-`Res(⊕)` size (`2 ^ m`) & linear blackboard clause space (`m`);
2. `PHP_n^m` (`2 ^ (n - 1)` / `n - 1` LB) paired with the tight `n + 3` blackboard space UB;
3. `Ordering_n` (`n ≥ 3`) & repaired `DLO_n` (`n ≥ 6`) exponential tree-size & linear space LBs;
4. Spoiler–Duplicator `Space_{Res(⊕)} ≥ Width_{Res(⊕)} - r - 1` for semantic & certified space;
5. In-house `[GK18]` `PC_{𝔽₂}` compiler (`Deg ≤ Width + 1`), `Cor 4.9` (`Space ≥ Deg - r - 2`),
   and `Thm 4.14` (`n / 80000 - 13 ≤ Space_{Res(⊕)}` for sparse `graphFPHPCNF` & dense `fphpCNF`);
6. Clocked `Type 0` Cook–Reckhow / `BinaryMachine` & `CoNP_Q4_Model` bridges. -/
theorem gor24_peano_free_unconditional_atlas :
    -- (1) Extensibility Theorems 3.1 & 3.2:
    (∀ {n m : Nat} {φ F : CNF n}, IsMExtensible φ F m →
      (∀ π : TreeResXorProof φ, 2 ^ m ≤ π.leaves ∧ 2 ^ m ≤ π.size) ∧
      (∀ π : ResXorSemSpaceProof φ, m ≤ resXorSemClauseSpace π) ∧
      (∀ π : ResXorSpaceProof φ, m ≤ resXorClauseSpace π)) ∧
    -- (2) PHP_n^m Theorem 3.4 + tight n + 3 space UB:
    ((∀ m n : Nat,
        (∀ π : TreeResXorProof (phpMN_CNF m n), 2 ^ (n - 1) ≤ π.leaves ∧ 2 ^ (n - 1) ≤ π.size) ∧
        (∀ π : ResXorSemSpaceProof (phpMN_CNF m n), n - 1 ≤ resXorSemClauseSpace π) ∧
        (∀ π : ResXorSpaceProof (phpMN_CNF m n), n - 1 ≤ resXorClauseSpace π)) ∧
      (∀ m n : Nat, n + 1 ≤ m →
        ∃ π : ResXorSpaceProof (phpMN_CNF m n), resXorClauseSpace π ≤ n + 3)) ∧
    -- (3) Ordering_n (Thm 3.6) & repaired DLO_n (Thm 3.9):
    ((∀ n : Nat,
        (∀ π : TreeResXorProof (orderingCNF n), 2 ^ (n - 2) ≤ π.leaves ∧ 2 ^ (n - 2) ≤ π.size) ∧
        (∀ π : ResXorSemSpaceProof (orderingCNF n), n - 2 ≤ resXorSemClauseSpace π) ∧
        (∀ π : ResXorSpaceProof (orderingCNF n), n - 2 ≤ resXorClauseSpace π)) ∧
      (∀ n : Nat,
        (∀ π : TreeResXorProof (dloCNF n),
          2 ^ ((n - 3) / 3) ≤ π.leaves ∧ 2 ^ ((n - 3) / 3) ≤ π.size) ∧
        (∀ π : ResXorSemSpaceProof (dloCNF n), (n - 3) / 3 ≤ resXorSemClauseSpace π) ∧
        (∀ π : ResXorSpaceProof (dloCNF n), (n - 3) / 3 ≤ resXorClauseSpace π))) ∧
    -- (4) Spoiler–Duplicator Space ≥ Width - r - 1 (Thm 4.7):
    (∀ {n r : Nat} {cnf : CNF n}, IsCNFWidth r cnf →
      (∀ π : ResXorSemSpaceProof cnf, minResXorWidth cnf - r - 1 ≤ resXorSemClauseSpace π) ∧
      (∀ π : ResXorSpaceProof cnf, minResXorWidth cnf - r - 1 ≤ resXorClauseSpace π)) ∧
    -- (5) In-house [GK18] (Thm 4.8) & Cor 4.9:
    ((∀ {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf),
        ∃ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), π_pc.deg ≤ π.width + 1) ∧
      (∀ {n r W : Nat} {cnf : CNF n}, IsCNFWidth r cnf →
        (∀ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), W ≤ π_pc.deg) →
        (∀ π : ResXorSemSpaceProof cnf, W - r - 2 ≤ resXorSemClauseSpace π) ∧
        (∀ π : ResXorSpaceProof cnf, W - r - 2 ≤ resXorClauseSpace π))) ∧
    -- (6) Theorem 4.14 (sparse & dense FPHP_{n+1}^n linear space LB):
    (∀ {n : Nat} (hn : 80000 ≤ n),
      (∀ π : ResXorSpaceProof (graphFPHPCNF (explicitBoundaryGraph n (by omega))),
        n / 80000 - 13 ≤ resXorClauseSpace π) ∧
      (∀ π : ResXorSemSpaceProof (PNP.OntoAndBijectivePHPCore.fphpCNF n),
        n / 80000 - 13 ≤ resXorSemClauseSpace π) ∧
      (∀ π : ResXorSpaceProof (PNP.OntoAndBijectivePHPCore.fphpCNF n),
        n / 80000 - 13 ≤ resXorClauseSpace π)) ∧
    -- (7) Clocked Type 0 Cook–Reckhow & BinaryMachine bridge:
    (∀ f : List Bool → List Bool,
      PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔ PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
    (∀ U : PNP.OptimalProofSystems.CookReckhowVerifier,
      PNP.OptimalProofSystems.IsOptimalProofSystem U →
      PNP.OptimalProofSystems.CoNP_Q4_Model) := by
  refine ⟨fun hExt => ⟨extensible_treeResXor_lb hExt,
      extensible_resXorSemSpace_lb hExt,
      extensible_resXorSpace_lb hExt⟩,
   ⟨phpMN_treeResXor_and_space_lb, fun _ _ hmn => phpMN_resXorSpace_ub hmn⟩,
   ⟨orderingCNF_treeResXor_and_space_lb, dloCNF_treeResXor_and_space_lb⟩,
   fun hr => ⟨resXorSem_space_ge_width_sub_r_sub_one hr,
     resXor_space_ge_width_sub_r_sub_one hr⟩,
   ⟨fun π => gk18_dagResXor_to_pcF2 π,
    fun hr hpc => cor_4_9_resXorSpace_ge_pcF2_deg hr hpc⟩,
   fun hn => ⟨(thm_4_14_graphFPHP_resXorSpace_lb hn).2.2.2.2.2,
     (thm_4_14_dense_fphp_resXorSpace_lb hn).1,
     (thm_4_14_dense_fphp_resXorSpace_lb hn).2⟩,
   PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn,
   PNP.OptimalProofSystems.optimal_proofSystem_implies_coNP_Q4⟩

/-- **Peano-Isolated Capstone (`gor24_barrier_and_completeness_capstone`):**
Unites the Peano-free unconditional `GOR '24` atlas (`gor24_peano_free_unconditional_atlas`)
and `gor24_clocked_type0_width_and_poly_bridge` with `GrandBarrierSynthesis`
(`four_barrier_and_escape_route_synthesis`) and the Gödel II soundness-unprovability barrier
(`OptimalProofSystems.consistency_switched_verifier_unprovable_soundness`) under an explicit
isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` hypothesis. -/
theorem gor24_barrier_and_completeness_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (hn : 80000 ≤ n),
      (∀ π : ResXorSpaceProof (graphFPHPCNF (explicitBoundaryGraph n (by omega))),
        n / 80000 - 13 ≤ resXorClauseSpace π) ∧
      (∀ π : ResXorSpaceProof (PNP.OntoAndBijectivePHPCore.fphpCNF n),
        n / 80000 - 13 ≤ resXorClauseSpace π)) ∧
    (∀ {n r : Nat} {cnf : CNF n}, IsCNFWidth r cnf →
      ∀ π : ResXorSpaceProof cnf, minResXorWidth cnf - r - 1 ≤ resXorClauseSpace π) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGResXorProof cnf),
      ∃ π_pc : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))), π_pc.deg ≤ π.width + 1) ∧
    (∀ f : List Bool → List Bool,
      PNP.HeytingFPBinaryBridge.CorePolyTimeFn f ↔ PNP.HeytingFPBinaryBridge.BMPolyTimeFn f) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OptimalProofSystems.switchedSoundnessSentence)) :=
  ⟨fun hn => ⟨(gor24_peano_free_unconditional_atlas.2.2.2.2.2.1 hn).1,
      (gor24_peano_free_unconditional_atlas.2.2.2.2.2.1 hn).2.2⟩,
   fun hr π => (gor24_peano_free_unconditional_atlas.2.2.2.1 hr).2 π,
   fun π => gk18_dagResXor_to_pcF2 π,
   gor24_clocked_type0_width_and_poly_bridge.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
    PNP.OptimalProofSystems.consistency_switched_verifier_unprovable_soundness⟩⟩

end Type0AndAtlas

end PNP.ResXorSpacePCDegreeMN15Atlas
