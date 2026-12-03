/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.Nisan91ExactRankCharCore

/-!
# Exponential Non-Commutative ABP & Formula Lower Bounds for Palindrome, Det, and Perm

This module establishes the two centerpiece unconditional exponential lower bounds of Noam Nisan's
*STOC 1991* paper (*Lower bounds for non-commutative computation*, pp. 410–418) over **every**
field `F` (arbitrary characteristic):

1. **Palindrome Exact Rank `n^m` & Commutative vs. Non-Commutative Separation (`Section 1`):**
   - Defines the degree-`2m` non-commutative palindrome polynomial
     `ncPal F n m = ∑_{w : Fin m → Fin n} w ++ w.reverse`.
   - Proves that `nisanMat (ncPal F n m) (2 * m) m` is a permutation matrix of size `n^m × n^m`,
     yielding the exact rank identity `nisan91_pal_exact_rank`:
     `(nisanMat (ncPal F n m) (2 * m) m).rank = n ^ m`.
   - Deduces that every `NCABP` computing `ncPal F n m` has size `≥ n ^ m` (`≥ 2 ^ m` for
     `n ≥ 2`) and every `NCFormula` has size `≥ n ^ m / (2 * m + 1)`.
   - Proves that the commutative image `ncToMvPoly (ncPal F n m)` in `MvPolynomial (Fin n) F`
     equals `(∑_i X_i^2)^m`, computed by an explicit commutative algebraic formula
     `commPalFormula F n m` of size `≤ m * (4 * n + 2) + 1`, establishing an unconditional
     exponential separation between commutative and non-commutative formulas and ABPs
     (`nisan91_pal_comm_vs_noncomm_sep`).

2. **Exact `2^n` Lower Bound & Matching Subset-DP Upper Bound for Non-Commutative Determinant
   and Permanent Over Every Field `F` (`Section 2`):**
   - Defines the row-ordered non-commutative determinant `ncDet F n` and permanent `ncPerm F n`
     on `n × n` matrix variables `Fin (n * n)`, unified via the inversion-weighted polynomial
     `ncWeightPerm F n ε` (`ε = 1` gives `ncPerm`, `ε = -1` gives `ncDet`).
   - For every `k ≤ n`, exhibits the explicit `C(n, k) × C(n, k)` diagonal submatrix indexed by
     canonical sorted `k`-element column subsets `S ⊆ Fin n` and their complements `Sᶜ`
     (literally the `C(n, k) × C(n, k)` identity matrix for `ncPerm`, and a `±1`-diagonal matrix
     squaring to `1` for `ncDet`), proving `(nisanMat f n k).rank ≥ Nat.choose n k`.
   - Constructively builds the matching subset-DP layered `NCABP` `subsetDPABP F n ε` of layer-`k`
     width `Nat.choose n k` and total size `2 ^ n`, proving simultaneously:
     * exact rank `(nisanMat f n k).rank = Nat.choose n k` for every `k ≤ n`,
     * exact minimum ABP size `minNCABPSize F n f = 2 ^ n` (matched by `subsetDPABP`),
     * unconditional `NCFormula` lower bound `2 ^ n ≤ (n + 1) * φ.size` (`2^n / (n + 1) ≤ φ.size`)
       for both `ncDet F n` and `ncPerm F n` over **every** field `F`
       (`nisan91_det_perm_exact_abp_lb`).
-/

namespace PNP.Nisan91ExpDetPermLowerBoundTheorem

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.Nisan91ExactRankCharCore

/-! ## Section 1: Palindrome Lower Bound & Commutative vs. Non-Commutative Separation -/

/-- The degree-`2m` non-commutative palindrome polynomial `∑_{w : Fin m → Fin n} w ++ w.reverse`. -/
noncomputable def ncPal (F : Type*) [Semiring F] (n m : Nat) : NCPoly F n :=
  ∑ w : Fin m → Fin n, ncMonomial (List.ofFn w ++ (List.ofFn w).reverse) 1

/-- `ncPal F n m` is homogeneous of degree `2 * m`. -/
theorem ncPal_isHomog (F : Type*) [Semiring F] (n m : Nat) :
    IsHomogNCPoly (2 * m) (ncPal F n m) := by
  apply isHomogNCPoly_sum
  intro w _
  have h := isHomogNCPoly_ncMonomial (List.ofFn w ++ (List.ofFn w).reverse) (1 : F)
  have hlen : (List.ofFn w ++ (List.ofFn w).reverse).length = 2 * m := by
    simp; omega
  rwa [hlen] at h

/-- Word-reversal equivalence `(Fin m → Fin n) ≃ (Fin (2 * m - m) → Fin n)`. -/
def revWordEquiv (n m : Nat) : (Fin m → Fin n) ≃ (Fin (2 * m - m) → Fin n) where
  toFun u j := u (Fin.cast (by omega) j).rev
  invFun v i := v (Fin.cast (by omega) i.rev)
  left_inv u := by
    funext i
    simp
  right_inv v := by
    funext j
    dsimp only
    congr 1
    apply Fin.ext
    simp

/-- `List.ofFn (revWordEquiv n m u) = (List.ofFn u).reverse`. -/
theorem list_ofFn_revWordEquiv (n m : Nat) (u : Fin m → Fin n) :
    List.ofFn (revWordEquiv n m u) = (List.ofFn u).reverse := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, revWordEquiv,
      Equiv.coe_fn_mk, Fin.rev]
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- Permuting columns of `nisanMat (ncPal F n m) (2 * m) m` by `revWordEquiv n m` yields the
exact `n^m × n^m` identity matrix. -/
theorem nisanMat_ncPal_submatrix_eq_one (F : Type*) [Semiring F] (n m : Nat) :
    (nisanMat (ncPal F n m) (2 * m) m).submatrix id (revWordEquiv n m) = 1 := by
  ext u u'
  simp only [Matrix.submatrix_apply, id_eq, nisanMat, ncPal, ncCoeff_sum, Matrix.one_apply,
    list_ofFn_revWordEquiv]
  by_cases huu' : u = u'
  · subst huu'
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu
      rw [ncCoeff_ncMonomial]
      have hne : List.ofFn w ++ (List.ofFn w).reverse ≠ List.ofFn u ++ (List.ofFn u).reverse := by
        intro heq
        have hlen : (List.ofFn w).length = (List.ofFn u).length := by simp
        have hl := (List.append_inj heq hlen).1
        apply hwu
        funext i
        have := congrArg (fun l => l[i.val]?) hl
        simp [i.isLt] at this
        exact this
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [huu', ↓reduceIte]
    apply Finset.sum_eq_zero
    intro w _
    rw [ncCoeff_ncMonomial]
    have hne : List.ofFn w ++ (List.ofFn w).reverse ≠ List.ofFn u ++ (List.ofFn u').reverse := by
      intro heq
      have hlen : (List.ofFn w).length = (List.ofFn u).length := by simp
      have ⟨hl, hr⟩ := List.append_inj heq hlen
      have hwu : w = u := by
        funext i
        have := congrArg (fun l => l[i.val]?) hl
        simp [i.isLt] at this
        exact this
      subst hwu
      have hrev := congrArg List.reverse hr
      simp only [List.reverse_reverse] at hrev
      apply huu'
      funext i
      have := congrArg (fun l => l[i.val]?) hrev
      simp [i.isLt] at this
      exact this
    simp [hne]

/-- **Palindrome Exact Rank Theorem (`nisan91_pal_exact_rank`):**
Over every field `F` and all `n, m : Nat`, the middle Nisan matrix of `ncPal F n m` has exact
rank `n ^ m`. -/
theorem nisan91_pal_exact_rank (F : Type*) [Field F] (n m : Nat) :
    (nisanMat (ncPal F n m) (2 * m) m).rank = n ^ m := by
  have hsub :
      ((nisanMat (ncPal F n m) (2 * m) m).submatrix (Equiv.refl _) (revWordEquiv n m)).rank =
        (nisanMat (ncPal F n m) (2 * m) m).rank :=
    Matrix.rank_submatrix (nisanMat (ncPal F n m) (2 * m) m) (Equiv.refl _) (revWordEquiv n m)
  rw [← hsub]
  have h1 : (nisanMat (ncPal F n m) (2 * m) m).submatrix (Equiv.refl _) (revWordEquiv n m) = 1 :=
    nisanMat_ncPal_submatrix_eq_one F n m
  rw [h1, Matrix.rank_one]
  simp

/-- Every layered `NCABP` computing `ncPal F n m` has middle layer width `≥ n ^ m` and total size
`≥ n ^ m`. -/
theorem nisan91_pal_abp_lb {F : Type*} [Field F] {n m : Nat}
    (B : NCABP F n (2 * m)) (hB : B.evalPoly = ncPal F n m) :
    n ^ m ≤ B.width ⟨m, by omega⟩ ∧ n ^ m ≤ B.totalSize := by
  have hw : n ^ m ≤ B.width ⟨m, by omega⟩ := by
    rw [← nisan91_pal_exact_rank F n m]
    exact nisan91_abp_width_ge_rank B hB ⟨m, by omega⟩
  refine ⟨hw, ?_⟩
  exact hw.trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨m, by omega⟩ : Fin (2 * m + 1))))

/-- Every non-commutative algebraic formula computing `ncPal F n m` satisfies
`n ^ m ≤ (2 * m + 1) * φ.size`. -/
theorem nisan91_pal_formula_lb {F : Type*} [Field F] {n m : Nat}
    (φ : NCFormula F n) (hφ : φ.eval = ncPal F n m) :
    n ^ m ≤ (2 * m + 1) * φ.size := by
  obtain ⟨B, hBeval, hBsz⟩ := ncFormula_to_ncABP_of_isHomog φ hφ (ncPal_isHomog F n m)
  exact (nisan91_pal_abp_lb B hBeval).2.trans hBsz

/-- Helper: in any commutative monoid, reversing a list preserves its product. -/
private theorem list_prod_reverse {M : Type*} [CommMonoid M] :
    ∀ l : List M, l.reverse.prod = l.prod
  | [] => rfl
  | a :: t => by
      rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
        list_prod_reverse t, mul_comm]

/-- Helper: product of `List.ofFn f` equals `∏ i, f i`. -/
private theorem list_prod_ofFn {M : Type*} [CommMonoid M] :
    ∀ {m : Nat} (f : Fin m → M), (List.ofFn f).prod = ∏ i : Fin m, f i
  | 0, _ => rfl
  | m + 1, f => by
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_prod_ofFn]

/-- **Commutative Image of `ncPal` (`ncToMvPoly_ncPal`):**
Abelianizing `ncPal F n m` into `MvPolynomial (Fin n) F` collapses the `n^m` palindrome words
into `(∑ i : Fin n, X i ^ 2) ^ m`. -/
theorem ncToMvPoly_ncPal (F : Type*) [CommSemiring F] (n m : Nat) :
    ncToMvPoly (ncPal F n m) =
      (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2) ^ m := by
  rw [ncPal, map_sum]
  have hterm : ∀ w : Fin m → Fin n,
      ncToMvPoly (ncMonomial (List.ofFn w ++ (List.ofFn w).reverse) (1 : F)) =
        ∏ j : Fin m, (MvPolynomial.X (w j) : MvPolynomial (Fin n) F) ^ 2 := by
    intro w
    rw [ncToMvPoly_ncMonomial, map_one, one_mul, List.map_append, List.prod_append,
      List.map_reverse, list_prod_reverse]
    have hof : (List.ofFn w).map (MvPolynomial.X (R := F)) =
        List.ofFn (fun j => MvPolynomial.X (w j)) := by
      rw [List.map_ofFn]; rfl
    rw [hof, list_prod_ofFn, ← Finset.prod_mul_distrib]
    congr 1; funext j
    ring
  simp_rw [hterm]
  have hps := Fintype.prod_sum
    (fun (_ : Fin m) (i : Fin n) => (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2)
  simpa [Finset.prod_const] using hps.symm

/-- Binary commutative algebraic formulas evaluating into `MvPolynomial (Fin n) F`. -/
inductive CommFormula (F : Type*) (n : Nat) : Type _
  | const (c : F) : CommFormula F n
  | var (i : Fin n) : CommFormula F n
  | add (φ ψ : CommFormula F n) : CommFormula F n
  | mul (φ ψ : CommFormula F n) : CommFormula F n

/-- Node count (size) of a commutative algebraic formula. -/
def CommFormula.size {F : Type*} {n : Nat} : CommFormula F n → Nat
  | .const _ => 1
  | .var _ => 1
  | .add φ ψ => φ.size + ψ.size + 1
  | .mul φ ψ => φ.size + ψ.size + 1

/-- Multivariate polynomial computed by a commutative algebraic formula. -/
noncomputable def CommFormula.eval {F : Type*} [CommSemiring F] {n : Nat} :
    CommFormula F n → MvPolynomial (Fin n) F
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .add φ ψ => φ.eval + ψ.eval
  | .mul φ ψ => φ.eval * ψ.eval

/-- Commutative formula for the partial sum of squares `∑_{i < k} X_i^2`. -/
def sumSqPrefixFormula (F : Type*) [Zero F] {n : Nat} :
    (k : Nat) → (hk : k ≤ n) → CommFormula F n
  | 0, _ => .const 0
  | k + 1, hk =>
      .add (sumSqPrefixFormula F k (Nat.le_of_succ_le hk))
        (.mul (.var ⟨k, hk⟩) (.var ⟨k, hk⟩))

/-- Size bound for `sumSqPrefixFormula`: `size ≤ 4 * k + 1`. -/
theorem sumSqPrefixFormula_size (F : Type*) [Zero F] {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n), (sumSqPrefixFormula F k hk).size = 4 * k + 1
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [sumSqPrefixFormula, CommFormula.size, sumSqPrefixFormula_size F k _]
      omega

/-- Semantics of `sumSqPrefixFormula`: evaluates to `∑ i : Fin k, X ⟨i.val, _⟩ ^ 2`. -/
theorem sumSqPrefixFormula_eval (F : Type*) [CommSemiring F] {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n),
      (sumSqPrefixFormula F k hk).eval =
        ∑ i : Fin k, (MvPolynomial.X ⟨i.val, by omega⟩ : MvPolynomial (Fin n) F) ^ 2
  | 0, _ => by simp [sumSqPrefixFormula, CommFormula.eval]
  | k + 1, hk => by
      rw [sumSqPrefixFormula, CommFormula.eval, sumSqPrefixFormula_eval F k _,
        Fin.sum_univ_castSucc]
      simp [CommFormula.eval, sq]

/-- Repeated-product commutative formula computing `φ.eval ^ m`. -/
def powCommFormula {F : Type*} [One F] {n : Nat} (φ : CommFormula F n) : Nat → CommFormula F n
  | 0 => .const 1
  | m + 1 => .mul φ (powCommFormula φ m)

/-- Size of `powCommFormula φ m` equals `m * (φ.size + 1) + 1`. -/
theorem powCommFormula_size {F : Type*} [One F] {n : Nat} (φ : CommFormula F n) :
    ∀ m : Nat, (powCommFormula φ m).size = m * (φ.size + 1) + 1
  | 0 => by simp [powCommFormula, CommFormula.size]
  | m + 1 => by
      simp only [powCommFormula, CommFormula.size, powCommFormula_size φ m]
      ring

/-- Semantics of `powCommFormula φ m`: evaluates to `φ.eval ^ m`. -/
theorem powCommFormula_eval {F : Type*} [CommSemiring F] {n : Nat} (φ : CommFormula F n) :
    ∀ m : Nat, (powCommFormula φ m).eval = φ.eval ^ m
  | 0 => by simp [powCommFormula, CommFormula.eval]
  | m + 1 => by
      rw [powCommFormula, CommFormula.eval, powCommFormula_eval φ m, pow_succ']

/-- Explicit `O(m · n)`-size commutative formula computing the abelianized palindrome polynomial
`(∑ i : Fin n, X_i^2)^m`. -/
def commPalFormula (F : Type*) [Zero F] [One F] (n m : Nat) : CommFormula F n :=
  powCommFormula (sumSqPrefixFormula F n (le_refl n)) m

/-- `commPalFormula F n m` computes `ncToMvPoly (ncPal F n m)`. -/
theorem commPalFormula_eval (F : Type*) [CommSemiring F] (n m : Nat) :
    (commPalFormula F n m).eval = ncToMvPoly (ncPal F n m) := by
  rw [commPalFormula, powCommFormula_eval, sumSqPrefixFormula_eval, ncToMvPoly_ncPal]

/-- `commPalFormula F n m` has size `m * (4 * n + 2) + 1`. -/
theorem commPalFormula_size (F : Type*) [Zero F] [One F] (n m : Nat) :
    (commPalFormula F n m).size = m * (4 * n + 2) + 1 := by
  rw [commPalFormula, powCommFormula_size, sumSqPrefixFormula_size]

/-- **Exponential Commutative vs. Non-Commutative Separation (`nisan91_pal_comm_vs_noncomm_sep`):**
Over every field `F` and all `n, m : Nat`:
1. `(nisanMat (ncPal F n m) (2 * m) m).rank = n ^ m`;
2. every `NCABP F n (2 * m)` computing `ncPal F n m` has layer-`m` width `≥ n ^ m` and
   total size `≥ n ^ m` (hence `≥ 2 ^ m` when `2 ≤ n`);
3. every `NCFormula F n` computing `ncPal F n m` satisfies `n ^ m ≤ (2 * m + 1) * φ.size`;
4. yet the commutative image `ncToMvPoly (ncPal F n m)` equals `(∑ i, X_i^2)^m` and is computed
   by `commPalFormula F n m` of size `m * (4 * n + 2) + 1` (`O(m · n)`). -/
theorem nisan91_pal_comm_vs_noncomm_sep (F : Type*) [Field F] (n m : Nat) :
    (nisanMat (ncPal F n m) (2 * m) m).rank = n ^ m ∧
    (∀ B : NCABP F n (2 * m), B.evalPoly = ncPal F n m →
      n ^ m ≤ B.width ⟨m, by omega⟩ ∧ n ^ m ≤ B.totalSize) ∧
    (∀ φ : NCFormula F n, φ.eval = ncPal F n m → n ^ m ≤ (2 * m + 1) * φ.size) ∧
    ncToMvPoly (ncPal F n m) =
      (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ 2) ^ m ∧
    (∃ ψ : CommFormula F n,
      ψ.eval = ncToMvPoly (ncPal F n m) ∧ ψ.size ≤ m * (4 * n + 2) + 1) :=
  ⟨nisan91_pal_exact_rank F n m,
   fun B hB => nisan91_pal_abp_lb B hB,
   fun φ hφ => nisan91_pal_formula_lb φ hφ,
   ncToMvPoly_ncPal F n m,
   ⟨commPalFormula F n m, commPalFormula_eval F n m, le_of_eq (commPalFormula_size F n m)⟩⟩

/-! ## Section 2: Non-Commutative Determinant & Permanent Exact `2^n` Bounds -/

/-- Row-major matrix variable encoding `(r, c) ↦ r * n + c` in `Fin (n * n)`. -/
def matVarIdx (n : Nat) (r c : Fin n) : Fin (n * n) :=
  ⟨r.val * n + c.val, by
    have hr := r.isLt
    have hc := c.isLt
    calc
      r.val * n + c.val < r.val * n + n := Nat.add_lt_add_left hc _
      _ = (r.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hr⟩

/-- `matVarIdx n` is injective on pairs `(r, c) : Fin n × Fin n`. -/
theorem matVarIdx_injective (n : Nat) {r₁ c₁ r₂ c₂ : Fin n}
    (h : matVarIdx n r₁ c₁ = matVarIdx n r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hval : r₁.val * n + c₁.val = r₂.val * n + c₂.val := congrArg Fin.val h
  have hc₁ := c₁.isLt
  have hc₂ := c₂.isLt
  have hr : r₁.val = r₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (r₁.val + 1) * n ≤ r₂.val * n := Nat.mul_le_mul_right n hlt
      nlinarith
    · have hstep : (r₂.val + 1) * n ≤ r₁.val * n := Nat.mul_le_mul_right n hgt
      nlinarith
  have hc : c₁.val = c₂.val := by nlinarith
  exact ⟨Fin.ext hr, Fin.ext hc⟩

/-- Row-ordered length-`n` word `(0, σ 0), (1, σ 1), …, (n - 1, σ (n - 1))` for `σ ∈ S_n`. -/
def permWord (n : Nat) (σ : Equiv.Perm (Fin n)) : Fin n → Fin (n * n) :=
  fun r => matVarIdx n r (σ r)

/-- `permWord n` is injective on `Equiv.Perm (Fin n)`. -/
theorem permWord_injective (n : Nat) : Function.Injective (permWord n) := by
  intro σ τ h
  ext r
  have hr := congrFun h r
  exact congrArg Fin.val (matVarIdx_injective n hr).2

/-- `List.ofFn (permWord n σ)` uniquely determines `σ`. -/
theorem list_ofFn_permWord_injective (n : Nat) {σ τ : Equiv.Perm (Fin n)}
    (h : List.ofFn (permWord n σ) = List.ofFn (permWord n τ)) : σ = τ := by
  apply permWord_injective n
  funext r
  have := congrArg (fun l => l[r.val]?) h
  simp [r.isLt] at this
  exact this

/-- Inversion weight `∏_{i < j} (if σ i < σ j then 1 else ε)` of a permutation `σ ∈ S_n`. -/
def invWeight {F : Type*} [CommSemiring F] {n : Nat} (ε : F) (σ : Equiv.Perm (Fin n)) : F :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : F) else ε)

/-- At `ε = 1`, `invWeight 1 σ = 1`. -/
@[simp] theorem invWeight_one {F : Type*} [CommSemiring F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) : invWeight (1 : F) σ = 1 := by
  simp [invWeight]

/-- At `ε = -1`, `invWeight (-1) σ = ((Equiv.Perm.sign σ : ℤ) : F)`. -/
theorem invWeight_neg_one {F : Type*} [CommRing F] {n : Nat}
    (σ : Equiv.Perm (Fin n)) :
    invWeight (-1 : F) σ = ((Equiv.Perm.sign σ : ℤ) : F) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp only [invWeight, Units.coe_prod, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

/-- Whenever `ε * ε = 1`, every inversion weight satisfies `invWeight ε σ * invWeight ε σ = 1`. -/
theorem invWeight_mul_self {F : Type*} [CommSemiring F] {n : Nat} {ε : F}
    (hε : ε * ε = 1) (σ : Equiv.Perm (Fin n)) :
    invWeight ε σ * invWeight ε σ = 1 := by
  unfold invWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split_ifs <;> simp [hε]

/-- Unified inversion-weighted non-commutative permanent polynomial `ncWeightPerm F n ε`:
specializes to `ncPerm F n` at `ε = 1` and `ncDet F n` at `ε = -1`. -/
noncomputable def ncWeightPerm (F : Type*) [CommSemiring F] (n : Nat) (ε : F) :
    NCPoly F (n * n) :=
  ∑ σ : Equiv.Perm (Fin n), ncMonomial (List.ofFn (permWord n σ)) (invWeight ε σ)

/-- **Non-Commutative Permanent (`ncPerm F n`):**
Row-ordered permanent `∑_{σ ∈ S_n} x_{0, σ(0)} x_{1, σ(1)} … x_{n-1, σ(n-1)}`. -/
noncomputable def ncPerm (F : Type*) [Semiring F] (n : Nat) : NCPoly F (n * n) :=
  ∑ σ : Equiv.Perm (Fin n), ncMonomial (List.ofFn (permWord n σ)) 1

/-- **Non-Commutative Determinant (`ncDet F n`):**
Row-ordered determinant `∑_{σ ∈ S_n} sign(σ) · x_{0, σ(0)} x_{1, σ(1)} … x_{n-1, σ(n-1)}`. -/
noncomputable def ncDet (F : Type*) [Ring F] (n : Nat) : NCPoly F (n * n) :=
  ∑ σ : Equiv.Perm (Fin n),
    ncMonomial (List.ofFn (permWord n σ)) ((Equiv.Perm.sign σ : ℤ) : F)

/-- `ncWeightPerm F n 1 = ncPerm F n`. -/
theorem ncWeightPerm_one (F : Type*) [CommSemiring F] (n : Nat) :
    ncWeightPerm F n 1 = ncPerm F n := by
  simp [ncWeightPerm, ncPerm]

/-- `ncWeightPerm F n (-1) = ncDet F n`. -/
theorem ncWeightPerm_neg_one (F : Type*) [CommRing F] (n : Nat) :
    ncWeightPerm F n (-1) = ncDet F n := by
  simp [ncWeightPerm, ncDet, invWeight_neg_one]

/-- `ncWeightPerm F n ε` is homogeneous of degree `n`. -/
theorem ncWeightPerm_isHomog (F : Type*) [CommSemiring F] (n : Nat) (ε : F) :
    IsHomogNCPoly n (ncWeightPerm F n ε) := by
  apply isHomogNCPoly_sum
  intro σ _
  have h := isHomogNCPoly_ncMonomial (List.ofFn (permWord n σ)) (invWeight ε σ)
  simpa using h

/-- `ncPerm F n` is homogeneous of degree `n`. -/
theorem ncPerm_isHomog (F : Type*) [Semiring F] (n : Nat) :
    IsHomogNCPoly n (ncPerm F n) := by
  apply isHomogNCPoly_sum
  intro σ _
  have h := isHomogNCPoly_ncMonomial (List.ofFn (permWord n σ)) (1 : F)
  simpa using h

/-- `ncDet F n` is homogeneous of degree `n`. -/
theorem ncDet_isHomog (F : Type*) [Ring F] (n : Nat) :
    IsHomogNCPoly n (ncDet F n) := by
  apply isHomogNCPoly_sum
  intro σ _
  have h := isHomogNCPoly_ncMonomial (List.ofFn (permWord n σ)) ((Equiv.Perm.sign σ : ℤ) : F)
  simpa using h

/-- Coefficient of `List.ofFn (permWord n σ)` in `ncWeightPerm F n ε` equals `invWeight ε σ`. -/
theorem ncCoeff_ncWeightPerm_permWord {F : Type*} [CommSemiring F] {n : Nat}
    (ε : F) (σ : Equiv.Perm (Fin n)) :
    ncCoeff (List.ofFn (permWord n σ)) (ncWeightPerm F n ε) = invWeight ε σ := by
  rw [ncWeightPerm, ncCoeff_sum, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτσ
    rw [ncCoeff_ncMonomial]
    have hne : List.ofFn (permWord n τ) ≠ List.ofFn (permWord n σ) := fun heq =>
      hτσ (list_ofFn_permWord_injective n heq)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Coefficient of any word not equal to `List.ofFn (permWord n σ)` in `ncWeightPerm F n ε`
is `0`. -/
theorem ncCoeff_ncWeightPerm_eq_zero {F : Type*} [CommSemiring F] {n : Nat}
    (ε : F) {w : List (Fin (n * n))}
    (h : ∀ σ : Equiv.Perm (Fin n), List.ofFn (permWord n σ) ≠ w) :
    ncCoeff w (ncWeightPerm F n ε) = 0 := by
  rw [ncWeightPerm, ncCoeff_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [ncCoeff_ncMonomial]
  simp [h σ]

/-! ### Subsection 2.1: Explicit `C(n, k) × C(n, k)` Submatrix Rank Lower Bound -/

/-- Type of `k`-element column subsets of `Fin n`. -/
abbrev SubsetCard (n k : Nat) : Type := { S : Finset (Fin n) // S.card = k }

/-- Equivalence between `SubsetCard n k` and `(Finset.univ : Finset (Fin n)).powersetCard k`. -/
def subsetCardEquivPowersetCard (n k : Nat) :
    SubsetCard n k ≃ { S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k }
  where
  toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cardinality of `SubsetCard n k` equals `Nat.choose n k`. -/
theorem card_subsetCard (n k : Nat) : Fintype.card (SubsetCard n k) = Nat.choose n k := by
  rw [Fintype.card_congr (subsetCardEquivPowersetCard n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Complement cardinality `Sᶜ.card = n - k` for `S : SubsetCard n k`. -/
theorem compl_card_subsetCard {n k : Nat} (S : SubsetCard n k) : S.1ᶜ.card = n - k := by
  rw [Finset.card_compl, Fintype.card_fin, S.2]

/-- Canonical sorted prefix word of length `k` for a `k`-element column subset `S`. -/
def subsetRowWord {n k : Nat} (hk : k ≤ n) (S : SubsetCard n k) : Fin k → Fin (n * n) :=
  fun i => matVarIdx n ⟨i.val, by omega⟩ (S.1.orderEmbOfFin S.2 i)

/-- Canonical sorted suffix word of length `n - k` for the complement `Sᶜ` of `S`. -/
def subsetColWord {n k : Nat} (hk : k ≤ n) (S : SubsetCard n k) : Fin (n - k) → Fin (n * n) :=
  fun j => matVarIdx n ⟨k + j.val, by omega⟩ (S.1ᶜ.orderEmbOfFin (compl_card_subsetCard S) j)

/-- Canonical permutation visiting `S` in increasing order during rows `0, …, k - 1`, then `Sᶜ`
in increasing order during rows `k, …, n - 1`. -/
noncomputable def subsetCanonPerm {n k : Nat} (hk : k ≤ n) (S : SubsetCard n k) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun r : Fin n =>
      if hr : r.val < k then S.1.orderEmbOfFin S.2 ⟨r.val, hr⟩
      else S.1ᶜ.orderEmbOfFin (compl_card_subsetCard S) ⟨r.val - k, by omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro r₁ r₂ heq
      dsimp only at heq
      by_cases h₁ : r₁.val < k <;> by_cases h₂ : r₂.val < k
      · simp only [h₁, h₂, ↓reduceDIte] at heq
        have hi := (S.1.orderEmbOfFin S.2).injective heq
        have hval := congrArg Fin.val hi
        dsimp at hval
        exact Fin.ext hval
      · simp only [h₁, h₂, ↓reduceDIte] at heq
        have hm1 : S.1.orderEmbOfFin S.2 ⟨r₁.val, h₁⟩ ∈ S.1 := Finset.orderEmbOfFin_mem _ _ _
        have hm2 : S.1ᶜ.orderEmbOfFin (compl_card_subsetCard S) ⟨r₂.val - k, by omega⟩ ∈ S.1ᶜ :=
          Finset.orderEmbOfFin_mem _ _ _
        rw [← heq, Finset.mem_compl] at hm2
        exact absurd hm1 hm2
      · simp only [h₁, h₂, ↓reduceDIte] at heq
        have hm1 : S.1ᶜ.orderEmbOfFin (compl_card_subsetCard S) ⟨r₁.val - k, by omega⟩ ∈ S.1ᶜ :=
          Finset.orderEmbOfFin_mem _ _ _
        have hm2 : S.1.orderEmbOfFin S.2 ⟨r₂.val, h₂⟩ ∈ S.1 := Finset.orderEmbOfFin_mem _ _ _
        rw [heq, Finset.mem_compl] at hm1
        exact absurd hm2 hm1
      · simp only [h₁, h₂, ↓reduceDIte] at heq
        have hi := (S.1ᶜ.orderEmbOfFin (compl_card_subsetCard S)).injective heq
        have hval := congrArg Fin.val hi
        dsimp at hval
        exact Fin.ext (by omega)))

/-- Concatenating `subsetRowWord hk S` and `subsetColWord hk S` equals
`List.ofFn (permWord n (subsetCanonPerm hk S))`. -/
theorem subsetRowWord_append_subsetColWord_self {n k : Nat} (hk : k ≤ n) (S : SubsetCard n k) :
    List.ofFn (subsetRowWord hk S) ++ List.ofFn (subsetColWord hk S) =
      List.ofFn (permWord n (subsetCanonPerm hk S)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, subsetRowWord,
      subsetColWord, permWord, subsetCanonPerm, Equiv.ofBijective_apply]
    split_ifs with hi
    · rfl
    · congr 1
      apply Fin.ext
      dsimp
      omega

/-- When `S ≠ T`, `List.ofFn (subsetRowWord hk S) ++ List.ofFn (subsetColWord hk T)` is never
equal to `List.ofFn (permWord n σ)` for any `σ ∈ S_n`. -/
theorem subsetRowWord_append_subsetColWord_ne {n k : Nat} (hk : k ≤ n)
    {S T : SubsetCard n k} (hne : S ≠ T) (σ : Equiv.Perm (Fin n)) :
    List.ofFn (permWord n σ) ≠
      List.ofFn (subsetRowWord hk S) ++ List.ofFn (subsetColWord hk T) := by
  intro heq
  have hnotSub : ¬ S.1 ⊆ T.1 := by
    intro hsub
    apply hne
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, T.2]))
  rw [Finset.not_subset] at hnotSub
  obtain ⟨x, hxS, hxnotT⟩ := hnotSub
  have hxTc : x ∈ T.1ᶜ := Finset.mem_compl.mpr hxnotT
  have hxS_range : x ∈ Set.range (S.1.orderEmbOfFin S.2) := by
    rw [Finset.range_orderEmbOfFin]; exact hxS
  have hxTc_range : x ∈ Set.range (T.1ᶜ.orderEmbOfFin (compl_card_subsetCard T)) := by
    rw [Finset.range_orderEmbOfFin]; exact hxTc
  obtain ⟨i, hi⟩ := hxS_range
  obtain ⟨j, hj⟩ := hxTc_range
  have hleft := congrArg (fun l => l[i.val]?) heq
  have hlt1 : i.val < n := by omega
  have hlt2 : i.val < k + (n - k) := by omega
  simp only [List.getElem?_eq_getElem, List.length_ofFn, List.length_append, hlt1, hlt2,
    List.getElem_ofFn, List.getElem_append, i.isLt, ↓reduceDIte, Option.some.injEq] at hleft
  have hsig1 : σ ⟨i.val, hlt1⟩ = x := by
    have := (matVarIdx_injective n hleft).2
    rw [this, hi]
  have hright := congrArg (fun l => l[k + j.val]?) heq
  have hlt3 : k + j.val < n := by omega
  have hlt4 : k + j.val < k + (n - k) := by omega
  have hnotlt : ¬ (k + j.val < k) := by omega
  simp only [List.getElem?_eq_getElem, List.length_ofFn, List.length_append, hlt3, hlt4,
    List.getElem_ofFn, List.getElem_append, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left,
    Option.some.injEq] at hright
  have hsig2 : σ ⟨k + j.val, hlt3⟩ = x := by
    have := (matVarIdx_injective n hright).2
    rw [this, hj]
  have heqIdx : (⟨i.val, hlt1⟩ : Fin n) = ⟨k + j.val, hlt3⟩ :=
    σ.injective (hsig1.trans hsig2.symm)
  have hval := congrArg Fin.val heqIdx
  dsimp at hval
  omega

/-- **Explicit Diagonal Submatrix Theorem (`nisanMat_ncWeightPerm_submatrix_eq_diagonal`):**
Restricting `nisanMat (ncWeightPerm F n ε) n k` to the `C(n, k)` canonical sorted row/column
words yields `Matrix.diagonal (fun S => invWeight ε (subsetCanonPerm hk S))` (literally the
`C(n, k) × C(n, k)` identity matrix `1` for `ncPerm`, and a `±1`-diagonal matrix for `ncDet`). -/
theorem nisanMat_ncWeightPerm_submatrix_eq_diagonal (F : Type*) [CommSemiring F]
    {n k : Nat} (hk : k ≤ n) (ε : F) :
    (nisanMat (ncWeightPerm F n ε) n k).submatrix (subsetRowWord hk) (subsetColWord hk) =
      Matrix.diagonal (fun S : SubsetCard n k => invWeight ε (subsetCanonPerm hk S)) := by
  ext S T
  simp only [Matrix.submatrix_apply, nisanMat, Matrix.diagonal_apply]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    rw [subsetRowWord_append_subsetColWord_self hk S, ncCoeff_ncWeightPerm_permWord]
  · simp only [hST, ↓reduceIte]
    exact ncCoeff_ncWeightPerm_eq_zero ε (subsetRowWord_append_subsetColWord_ne hk hST)

/-- For `ncPerm F n`, the canonical `C(n, k) × C(n, k)` submatrix is literally the identity matrix. -/
theorem nisanMat_ncPerm_submatrix_eq_one (F : Type*) [CommSemiring F] {n k : Nat} (hk : k ≤ n) :
    (nisanMat (ncPerm F n) n k).submatrix (subsetRowWord hk) (subsetColWord hk) = 1 := by
  rw [← ncWeightPerm_one F n, nisanMat_ncWeightPerm_submatrix_eq_diagonal]
  ext S T
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- **Rank Lower Bound for `ncWeightPerm` (`nisanMat_ncWeightPerm_rank_ge`):**
Whenever `ε * ε = 1` (covering both `ncPerm` at `ε = 1` and `ncDet` at `ε = -1`), over every
field `F` and every `k ≤ n`, `Nat.choose n k ≤ (nisanMat (ncWeightPerm F n ε) n k).rank`. -/
theorem nisanMat_ncWeightPerm_rank_ge (F : Type*) [Field F] {n k : Nat} (hk : k ≤ n)
    {ε : F} (hε : ε * ε = 1) :
    Nat.choose n k ≤ (nisanMat (ncWeightPerm F n ε) n k).rank := by
  let D := (nisanMat (ncWeightPerm F n ε) n k).submatrix (subsetRowWord hk) (subsetColWord hk)
  have hDsq : D * D = 1 := by
    have hdiag := nisanMat_ncWeightPerm_submatrix_eq_diagonal F hk ε
    change D = _ at hdiag
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext S T
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact invWeight_mul_self hε (subsetCanonPerm hk S)
    · rfl
  calc
    Nat.choose n k
      = Fintype.card (SubsetCard n k) := (card_subsetCard n k).symm
    _ = (1 : Matrix (SubsetCard n k) (SubsetCard n k) F).rank := (Matrix.rank_one).symm
    _ = (D * D).rank := by rw [hDsq]
    _ ≤ D.rank := Matrix.rank_mul_le_left D D
    _ ≤ (nisanMat (ncWeightPerm F n ε) n k).rank :=
        Matrix.rank_submatrix_le (nisanMat (ncWeightPerm F n ε) n k) _ _

/-! ### Subsection 2.2: Matching Subset-DP `NCABP` Upper Bound (`width k = C(n, k)`, `size = 2^n`) -/

/-- Chosen enumeration `SubsetCard n k ≃ Fin (Nat.choose n k)`. -/
noncomputable def subsetEquiv (n k : Nat) : SubsetCard n k ≃ Fin (Nat.choose n k) :=
  Fintype.equivFinOfCardEq (card_subsetCard n k)

/-- Prefix inversion weight `∏_{i < j < k} (if f i < f j then 1 else ε)` of a partial column
assignment `f : Fin k → Fin n`. -/
def prefixInvWeight {F : Type*} [CommSemiring F] {n k : Nat} (ε : F) (f : Fin k → Fin n) : F :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (if f i < f j then (1 : F) else ε)

/-- Appending column `c ∉ image f` multiplies `prefixInvWeight` by
`ε ^ #{x ∈ image f | c < x}`. -/
private theorem prefixInvWeight_snoc {F : Type*} [CommSemiring F] {n k : Nat}
    (ε : F) {f : Fin k → Fin n} (hf : Function.Injective f) {c : Fin n}
    (hc : c ∉ Finset.univ.image f) :
    prefixInvWeight ε (Fin.snoc (α := fun _ => Fin n) f c) =
      prefixInvWeight ε f * ε ^ ((Finset.univ.image f).filter (fun x => c < x)).card := by
  let g : Fin (k + 1) → Fin n := Fin.snoc f c
  change prefixInvWeight ε g = _
  unfold prefixInvWeight
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j ∈ Finset.Ioi (Fin.last k),
      if g (Fin.last k) < g j then (1 : F) else ε) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact absurd (Fin.le_last j) (not_le.mpr hj)
  rw [hlast, mul_one]
  have hsplit : ∀ i : Fin k,
      (∏ j ∈ Finset.Ioi i.castSucc,
        if g i.castSucc < g j then (1 : F) else ε) =
      (∏ j ∈ Finset.Ioi i, if f i < f j then (1 : F) else ε) *
        (if f i < c then (1 : F) else ε) := by
    intro i
    let s : Finset (Fin (k + 1)) := (Finset.Ioi i).map Fin.castSuccEmb
    have hmem : Fin.last k ∉ s := by
      simp [s]
    have heqSet : Finset.Ioi i.castSucc = insert (Fin.last k) s := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, s]
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.castSucc_lt_last]
      · intro r
        have hne : r.castSucc ≠ Fin.last k := Fin.castSucc_ne_last r
        simp only [hne, false_or]
        constructor
        · intro hlt; exact ⟨r, hlt, rfl⟩
        · rintro ⟨r', hr', heq⟩
          have : r' = r := Fin.castSucc_injective k heq
          subst this; exact hr'
    rw [heqSet, Finset.prod_insert hmem, mul_comm, Finset.prod_map]
    simp [g, Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  have hcard :
      (Finset.univ.filter (fun i : Fin k => ¬ f i < c)).card =
        ((Finset.univ.image f).filter (fun x => c < x)).card := by
    have himg : (Finset.univ.filter (fun i : Fin k => ¬ f i < c)).image f =
        (Finset.univ.image f).filter (fun x => c < x) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hnotlt, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        have hne : f i ≠ c := fun h => hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      · rintro ⟨⟨i, rfl⟩, hlt⟩
        exact ⟨i, not_lt.mpr (le_of_lt hlt), rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hf]
  rw [← hcard]
  have hprod :
      (∏ i : Fin k, if f i < c then (1 : F) else ε) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin k => ¬ f i < c), ε := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => f i < c)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin k => f i < c),
        if f i < c then (1 : F) else ε) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [Finset.mem_filter] at hi
      simp [hi.2]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ f i < c),
        if f i < c then (1 : F) else ε) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin k => ¬ f i < c), ε := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_filter] at hi
      simp [hi.2]
    rw [h1, one_mul, h2]
  rw [hprod, Finset.prod_const]

/-- **Subset-DP Layered `NCABP` (`subsetDPABP F n ε`):**
Constructs an explicit layered `NCABP F (n * n) n` of exact layer-`k` width `Nat.choose n k`
and total size `2 ^ n` computing `ncWeightPerm F n ε` (hence both `ncPerm F n` and `ncDet F n`). -/
noncomputable def subsetDPABP (F : Type*) [CommSemiring F] (n : Nat) (ε : F) :
    NCABP F (n * n) n where
  width k := Nat.choose n k.val
  init := fun _ => 1
  final := fun _ => 1
  edge k hk v :=
    Matrix.of fun p q =>
      let S := (subsetEquiv n k).symm p
      let T := (subsetEquiv n (k + 1)).symm q
      ∑ c : Fin n,
        if v = matVarIdx n ⟨k, hk⟩ c ∧ c ∉ S.1 ∧ T.1 = insert c S.1 then
          ε ^ (S.1.filter (fun x => c < x)).card
        else 0

/-- Layer-`k` width of `subsetDPABP F n ε` is `Nat.choose n k.val`. -/
@[simp] theorem subsetDPABP_width (F : Type*) [CommSemiring F] (n : Nat) (ε : F)
    (k : Fin (n + 1)) :
    (subsetDPABP F n ε).width k = Nat.choose n k.val := rfl

/-- Total size of `subsetDPABP F n ε` equals `2 ^ n`. -/
theorem subsetDPABP_totalSize (F : Type*) [CommSemiring F] (n : Nat) (ε : F) :
    (subsetDPABP F n ε).totalSize = 2 ^ n := by
  unfold NCABP.totalSize subsetDPABP
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose n k) (n + 1), Nat.sum_range_choose]

/-- Key `prefixVec` invariant of `subsetDPABP F n ε`: for every `k ≤ n`, prefix word
`u : Fin k → Fin (n * n)`, and `k`-subset `S : SubsetCard n k`:
- if `u` matches an injective column tuple `f : Fin k → Fin n` with `image f = S.1`, then
  `(subsetDPABP F n ε).prefixVec k hk u (subsetEquiv n k S) = prefixInvWeight ε f`;
- otherwise `(subsetDPABP F n ε).prefixVec k hk u (subsetEquiv n k S) = 0`. -/
private theorem subsetDPABP_prefixVec_spec (F : Type*) [CommSemiring F] (n : Nat) (ε : F) :
    ∀ (k : Nat) (hk : k ≤ n) (u : Fin k → Fin (n * n)) (S : SubsetCard n k),
      (∀ (f : Fin k → Fin n), Function.Injective f →
        (∀ i : Fin k, u i = matVarIdx n ⟨i.val, by omega⟩ (f i)) →
        Finset.univ.image f = S.1 →
        (subsetDPABP F n ε).prefixVec k hk u (subsetEquiv n k S) = prefixInvWeight ε f) ∧
      ((¬ ∃ f : Fin k → Fin n, Function.Injective f ∧
        (∀ i : Fin k, u i = matVarIdx n ⟨i.val, by omega⟩ (f i)) ∧
        Finset.univ.image f = S.1) →
        (subsetDPABP F n ε).prefixVec k hk u (subsetEquiv n k S) = 0)
  | 0, _, u, S => by
      have hpre : (subsetDPABP F n ε).prefixVec 0 (Nat.zero_le n) u (subsetEquiv n 0 S) = 1 := by
        rw [NCABP.prefixVec, NCABP.evalPrefix, Matrix.vecMul_one]
        rfl
      constructor
      · intro f _ _ _
        rw [hpre]
        simp [prefixInvWeight]
      · intro hno
        exfalso
        apply hno
        refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, IsEmpty.exists_iff, false_iff]
        have hS0 : S.1 = ∅ := Finset.card_eq_zero.mp S.2
        rw [hS0]
        exact Finset.notMem_empty x
  | k + 1, hk, u, T => by
      let u' : Fin k → Fin (n * n) := fun i => u i.castSucc
      let v : Fin (n * n) := u ⟨k, Nat.lt_succ_self k⟩
      have hstep :
          (subsetDPABP F n ε).prefixVec (k + 1) hk u (subsetEquiv n (k + 1) T) =
          ∑ S : SubsetCard n k,
            (subsetDPABP F n ε).prefixVec k (Nat.le_of_succ_le hk) u' (subsetEquiv n k S) *
              ∑ c : Fin n,
                if v = matVarIdx n ⟨k, hk⟩ c ∧ c ∉ S.1 ∧ T.1 = insert c S.1 then
                  ε ^ (S.1.filter (fun x => c < x)).card
                else 0 := by
        unfold NCABP.prefixVec
        rw [NCABP.evalPrefix, ← Matrix.vecMul_vecMul]
        change ∑ p : Fin (Nat.choose n k),
            (subsetDPABP F n ε).prefixVec k (Nat.le_of_succ_le hk) u' p *
              (subsetDPABP F n ε).edge k hk v p (subsetEquiv n (k + 1) T) = _
        rw [← (subsetEquiv n k).sum_comp]
        congr 1; funext S
        congr 1
        simp [subsetDPABP]
      constructor
      · intro f hf hu himg
        let f' : Fin k → Fin n := fun i => f i.castSucc
        let c0 : Fin n := f ⟨k, Nat.lt_succ_self k⟩
        have hf' : Function.Injective f' := fun i j hij =>
          Fin.castSucc_injective k (hf hij)
        have hc0_not_in : c0 ∉ Finset.univ.image f' := by
          intro hmem
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          have heq : i.castSucc = ⟨k, Nat.lt_succ_self k⟩ := hf hi
          have hval := congrArg Fin.val heq
          dsimp at hval
          have := i.isLt
          omega
        have hS0_card : (Finset.univ.image f').card = k := by
          rw [Finset.card_image_of_injective _ hf', Finset.card_univ, Fintype.card_fin]
        let S0 : SubsetCard n k := ⟨Finset.univ.image f', hS0_card⟩
        have hT0 : T.1 = insert c0 S0.1 := by
          rw [← himg]
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, S0]
          constructor
          · rintro ⟨j, rfl⟩
            refine Fin.lastCases ?_ ?_ j
            · left; rfl
            · intro i; right; exact ⟨i, rfl⟩
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
            · exact ⟨i.castSucc, rfl⟩
        have hv0 : v = matVarIdx n ⟨k, hk⟩ c0 := hu ⟨k, Nat.lt_succ_self k⟩
        have hu' : ∀ i : Fin k, u' i = matVarIdx n ⟨i.val, by omega⟩ (f' i) := fun i =>
          hu i.castSucc
        have hsnoc : Fin.snoc (α := fun _ => Fin n) f' c0 = f := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp [c0]; rfl
          · intro i; simp [f']
        rw [hstep, Finset.sum_eq_single S0]
        · rw [Finset.sum_eq_single c0]
          · have hcond : v = matVarIdx n ⟨k, hk⟩ c0 ∧ c0 ∉ S0.1 ∧ T.1 = insert c0 S0.1 :=
              ⟨hv0, hc0_not_in, hT0⟩
            have hih := (subsetDPABP_prefixVec_spec F n ε k (Nat.le_of_succ_le hk) u' S0).1
              f' hf' hu' rfl
            rw [hih, ← hsnoc, prefixInvWeight_snoc ε hf' hc0_not_in]
            simp [hcond, S0]
          · intro c _ hcne
            have hnot : ¬ (v = matVarIdx n ⟨k, hk⟩ c ∧ c ∉ S0.1 ∧ T.1 = insert c S0.1) := by
              rintro ⟨hvc, _, _⟩
              exact hcne (matVarIdx_injective n (hv0.symm.trans hvc)).2.symm
            simp [hnot]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro S _ hSne
          have hinner :
              (∑ c : Fin n,
                if v = matVarIdx n ⟨k, hk⟩ c ∧ c ∉ S.1 ∧ T.1 = insert c S.1 then
                  ε ^ (S.1.filter (fun x => c < x)).card
                else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro c _
            have hnot : ¬ (v = matVarIdx n ⟨k, hk⟩ c ∧ c ∉ S.1 ∧ T.1 = insert c S.1) := by
              rintro ⟨hvc, hcnotS, hTins⟩
              have hceq : c = c0 := (matVarIdx_injective n (hv0.symm.trans hvc)).2.symm
              subst hceq
              apply hSne
              apply Subtype.ext
              have h1 := congrArg (fun A => A.erase c0) (hTins.symm.trans hT0)
              rw [Finset.erase_insert hcnotS, Finset.erase_insert hc0_not_in] at h1
              exact h1
            simp [hnot]
          rw [hinner, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro hno
        rw [hstep]
        apply Finset.sum_eq_zero
        intro S _
        by_cases hpre0 :
            (subsetDPABP F n ε).prefixVec k (Nat.le_of_succ_le hk) u' (subsetEquiv n k S) = 0
        · rw [hpre0, zero_mul]
        · have hex : ∃ f' : Fin k → Fin n, Function.Injective f' ∧
              (∀ i : Fin k, u' i = matVarIdx n ⟨i.val, by omega⟩ (f' i)) ∧
              Finset.univ.image f' = S.1 := by
            by_contra hnone
            exact hpre0 ((subsetDPABP_prefixVec_spec F n ε k (Nat.le_of_succ_le hk) u' S).2 hnone)
          obtain ⟨f', hf', hu', himg'⟩ := hex
          have hinner :
              (∑ c : Fin n,
                if v = matVarIdx n ⟨k, hk⟩ c ∧ c ∉ S.1 ∧ T.1 = insert c S.1 then
                  ε ^ (S.1.filter (fun x => c < x)).card
                else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro c _
            have hnot : ¬ (v = matVarIdx n ⟨k, hk⟩ c ∧ c ∉ S.1 ∧ T.1 = insert c S.1) := by
              rintro ⟨hvc, hcnotS, hTins⟩
              apply hno
              refine ⟨Fin.snoc (α := fun _ => Fin n) f' c, ?_, ?_, ?_⟩
              · intro i j
                refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
                · intro _; rfl
                · intro r hij
                  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                  exfalso; apply hcnotS
                  rw [← himg', Finset.mem_image]
                  exact ⟨r, Finset.mem_univ _, hij.symm⟩
                · intro r hij
                  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                  exfalso; apply hcnotS
                  rw [← himg', Finset.mem_image]
                  exact ⟨r, Finset.mem_univ _, hij⟩
                · intro r₁ r₂ hij
                  simp only [Fin.snoc_castSucc] at hij
                  exact congrArg Fin.castSucc (hf' hij)
              · intro j
                refine Fin.lastCases ?_ ?_ j
                · simp only [Fin.snoc_last]; exact hvc
                · intro i; simp only [Fin.snoc_castSucc]; exact hu' i
              · rw [hTins, ← himg']
                ext x
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨j, rfl⟩
                  refine Fin.lastCases ?_ ?_ j
                  · left; simp
                  · intro i; right; exact ⟨i, by simp⟩
                · rintro (rfl | ⟨i, rfl⟩)
                  · exact ⟨Fin.last k, by simp⟩
                  · exact ⟨i.castSucc, by simp⟩
            simp [hnot]
          rw [hinner, mul_zero]

/-- `subsetDPABP F n ε` computes `ncWeightPerm F n ε` identically. -/
theorem subsetDPABP_evalPoly (F : Type*) [CommSemiring F] (n : Nat) (ε : F) :
    (subsetDPABP F n ε).evalPoly = ncWeightPerm F n ε := by
  apply eq_of_isHomog_of_ncCoeff_ofFn (subsetDPABP F n ε).evalPoly_isHomog
    (ncWeightPerm_isHomog F n ε)
  intro w
  rw [NCABP.ncCoeff_evalPoly_ofFn]
  let Suniv : SubsetCard n n := ⟨Finset.univ, by simp⟩
  have heval :
      (subsetDPABP F n ε).evalWordCoeff w =
        (subsetDPABP F n ε).prefixVec n (le_refl n) w (subsetEquiv n n Suniv) := by
    unfold NCABP.evalWordCoeff NCABP.prefixVec
    rw [Matrix.dotProduct_mulVec]
    change ∑ p : Fin (Nat.choose n n),
        (subsetDPABP F n ε).prefixVec n (le_refl n) w p * (1 : F) = _
    rw [← (subsetEquiv n n).sum_comp, Finset.sum_eq_single Suniv]
    · simp; rfl
    · intro S _ hSne
      exfalso; apply hSne; apply Subtype.ext
      exact Finset.eq_univ_of_card S.1 (by simp [S.2])
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heval]
  by_cases hex : ∃ σ : Equiv.Perm (Fin n), w = permWord n σ
  · obtain ⟨σ, rfl⟩ := hex
    rw [ncCoeff_ncWeightPerm_permWord]
    have hspec := (subsetDPABP_prefixVec_spec F n ε n (le_refl n) (permWord n σ) Suniv).1
      σ σ.injective (fun _ => rfl) (by ext x; simp [Suniv])
    rw [hspec]
    rfl
  · have hzero : ncCoeff (List.ofFn w) (ncWeightPerm F n ε) = 0 := by
      apply ncCoeff_ncWeightPerm_eq_zero ε
      intro σ hlist
      apply hex
      refine ⟨σ, ?_⟩
      funext r
      have := congrArg (fun l => l[r.val]?) hlist
      simp [r.isLt] at this
      exact this.symm
    rw [hzero]
    apply (subsetDPABP_prefixVec_spec F n ε n (le_refl n) w Suniv).2
    rintro ⟨f, hf, huf, _⟩
    apply hex
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    refine ⟨σ, ?_⟩
    funext r
    exact huf r

/-! ### Subsection 2.3: Exact Rank `C(n, k)` and Exact `2^n` Bounds for `ncDet` & `ncPerm` -/

/-- **Exact Layer-`k` Rank Identity for `ncWeightPerm` (`nisanMat_ncWeightPerm_exact_rank`):**
Over every field `F`, whenever `ε * ε = 1` and `k ≤ n`,
`(nisanMat (ncWeightPerm F n ε) n k).rank = Nat.choose n k`. -/
theorem nisanMat_ncWeightPerm_exact_rank (F : Type*) [Field F] {n k : Nat} (hk : k ≤ n)
    {ε : F} (hε : ε * ε = 1) :
    (nisanMat (ncWeightPerm F n ε) n k).rank = Nat.choose n k := by
  apply le_antisymm
  · exact nisan91_abp_width_ge_rank (subsetDPABP F n ε) (subsetDPABP_evalPoly F n ε)
      ⟨k, Nat.lt_succ_of_le hk⟩
  · exact nisanMat_ncWeightPerm_rank_ge F hk hε

/-- Exact layer-`k` Nisan rank of the non-commutative permanent equals `Nat.choose n k` over
every field `F`. -/
theorem nisanMat_ncPerm_exact_rank (F : Type*) [Field F] {n k : Nat} (hk : k ≤ n) :
    (nisanMat (ncPerm F n) n k).rank = Nat.choose n k := by
  rw [← ncWeightPerm_one F n]
  exact nisanMat_ncWeightPerm_exact_rank F hk (one_mul 1)

/-- Exact layer-`k` Nisan rank of the non-commutative determinant equals `Nat.choose n k` over
every field `F`. -/
theorem nisanMat_ncDet_exact_rank (F : Type*) [Field F] {n k : Nat} (hk : k ≤ n) :
    (nisanMat (ncDet F n) n k).rank = Nat.choose n k := by
  rw [← ncWeightPerm_neg_one F n]
  exact nisanMat_ncWeightPerm_exact_rank F hk (by ring)

/-- Exact minimum layered `NCABP` size of `ncPerm F n` is `2 ^ n` over every field `F`. -/
theorem minNCABPSize_ncPerm (F : Type*) [Field F] (n : Nat) :
    minNCABPSize F n (ncPerm F n) = 2 ^ n := by
  rw [minNCABPSize_eq_sum_ranks F (ncPerm_isHomog F n)]
  have hsum :
      (∑ k : Fin (n + 1), (nisanMat (ncPerm F n) n k.val).rank) =
        ∑ k : Fin (n + 1), Nat.choose n k.val := by
    congr 1; funext k
    exact nisanMat_ncPerm_exact_rank F (Nat.le_of_lt_succ k.isLt)
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k => Nat.choose n k) (n + 1), Nat.sum_range_choose]

/-- Exact minimum layered `NCABP` size of `ncDet F n` is `2 ^ n` over every field `F`. -/
theorem minNCABPSize_ncDet (F : Type*) [Field F] (n : Nat) :
    minNCABPSize F n (ncDet F n) = 2 ^ n := by
  rw [minNCABPSize_eq_sum_ranks F (ncDet_isHomog F n)]
  have hsum :
      (∑ k : Fin (n + 1), (nisanMat (ncDet F n) n k.val).rank) =
        ∑ k : Fin (n + 1), Nat.choose n k.val := by
    congr 1; funext k
    exact nisanMat_ncDet_exact_rank F (Nat.le_of_lt_succ k.isLt)
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k => Nat.choose n k) (n + 1), Nat.sum_range_choose]

/-- **Nisan's Exact `2^n` Lower Bound & Matching Upper Bound for Non-Commutative Determinant
and Permanent (`nisan91_det_perm_exact_abp_lb`):**
Over **every** field `F` (arbitrary characteristic) and every `n : Nat`:
1. For every `k ≤ n`, `(nisanMat (ncDet F n) n k).rank = Nat.choose n k` and
   `(nisanMat (ncPerm F n) n k).rank = Nat.choose n k`;
2. Every layered `NCABP F (n * n) n` computing `ncDet F n` (resp. `ncPerm F n`) has total size
   `≥ 2 ^ n`, and `minNCABPSize F n (ncDet F n) = 2 ^ n` (resp. `minNCABPSize F n (ncPerm F n) = 2 ^ n`);
3. Explicitly matching subset-DP `NCABP`s `subsetDPABP F n (-1)` and `subsetDPABP F n 1` compute
   `ncDet F n` and `ncPerm F n` with exact total size `= 2 ^ n`;
4. Every non-commutative algebraic formula `φ : NCFormula F (n * n)` computing `ncDet F n` or
   `ncPerm F n` satisfies `2 ^ n ≤ (n + 1) * φ.size` (hence `2 ^ n / (n + 1) ≤ φ.size`). -/
theorem nisan91_det_perm_exact_abp_lb (F : Type*) [Field F] (n : Nat) :
    (∀ k : Nat, k ≤ n →
      (nisanMat (ncDet F n) n k).rank = Nat.choose n k ∧
      (nisanMat (ncPerm F n) n k).rank = Nat.choose n k) ∧
    (∀ B : NCABP F (n * n) n, B.evalPoly = ncDet F n → 2 ^ n ≤ B.totalSize) ∧
    (∀ B : NCABP F (n * n) n, B.evalPoly = ncPerm F n → 2 ^ n ≤ B.totalSize) ∧
    (∃ Bdet : NCABP F (n * n) n, Bdet.evalPoly = ncDet F n ∧ Bdet.totalSize = 2 ^ n) ∧
    (∃ Bperm : NCABP F (n * n) n, Bperm.evalPoly = ncPerm F n ∧ Bperm.totalSize = 2 ^ n) ∧
    (minNCABPSize F n (ncDet F n) = 2 ^ n ∧ minNCABPSize F n (ncPerm F n) = 2 ^ n) ∧
    (∀ φ : NCFormula F (n * n), φ.eval = ncDet F n →
      2 ^ n ≤ (n + 1) * φ.size ∧ 2 ^ n / (n + 1) ≤ φ.size) ∧
    (∀ φ : NCFormula F (n * n), φ.eval = ncPerm F n →
      2 ^ n ≤ (n + 1) * φ.size ∧ 2 ^ n / (n + 1) ≤ φ.size) := by
  have hsumDet : (∑ k : Fin (n + 1), (nisanMat (ncDet F n) n k.val).rank) = 2 ^ n := by
    rw [← minNCABPSize_eq_sum_ranks F (ncDet_isHomog F n), minNCABPSize_ncDet]
  have hsumPerm : (∑ k : Fin (n + 1), (nisanMat (ncPerm F n) n k.val).rank) = 2 ^ n := by
    rw [← minNCABPSize_eq_sum_ranks F (ncPerm_isHomog F n), minNCABPSize_ncPerm]
  refine ⟨fun k hk => ⟨nisanMat_ncDet_exact_rank F hk, nisanMat_ncPerm_exact_rank F hk⟩,
    fun B hB => hsumDet ▸ nisan91_abp_size_ge_sum_ranks B hB,
    fun B hB => hsumPerm ▸ nisan91_abp_size_ge_sum_ranks B hB,
    ⟨subsetDPABP F n (-1), by rw [subsetDPABP_evalPoly, ncWeightPerm_neg_one],
      subsetDPABP_totalSize F n (-1)⟩,
    ⟨subsetDPABP F n 1, by rw [subsetDPABP_evalPoly, ncWeightPerm_one],
      subsetDPABP_totalSize F n 1⟩,
    ⟨minNCABPSize_ncDet F n, minNCABPSize_ncPerm F n⟩,
    fun φ hφ => ?_,
    fun φ hφ => ?_⟩
  · have hmul : 2 ^ n ≤ (n + 1) * φ.size :=
      hsumDet ▸ nisan91_formula_size_ge_sum_ranks φ hφ (ncDet_isHomog F n)
    exact ⟨hmul, Nat.div_le_of_le_mul hmul⟩
  · have hmul : 2 ^ n ≤ (n + 1) * φ.size :=
      hsumPerm ▸ nisan91_formula_size_ge_sum_ranks φ hφ (ncPerm_isHomog F n)
    exact ⟨hmul, Nat.div_le_of_le_mul hmul⟩

end PNP.Nisan91ExpDetPermLowerBoundTheorem
