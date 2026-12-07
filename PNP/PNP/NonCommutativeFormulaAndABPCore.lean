/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Non-Commutative Formulas, Homogeneous ABPs, and Abelianization

This module develops the core algebra and compilation infrastructure for non-commutative
arithmetic formulas (`NCFormula`) and layered homogeneous non-commutative algebraic branching
programs (`HomogNCABP`) over commutative rings:

* `NCMonomial n` and `NCPoly R n`: words over `Fin n` and the non-commutative polynomial ring
  `R⟨x_0, …, x_{n-1}⟩ := MonoidAlgebra R (FreeMonoid (Fin n))`.
* `abelianize`: the canonical `R`-algebra homomorphism `NCPoly R n →+* MvPolynomial (Fin n) R`,
  together with an explicit sorting witness (`abelianize_eq_zero_iff_exists_commSum`) proving
  `ker_abelianize_eq_commutatorIdeal : TwoSidedIdeal.ker abelianize = commutatorIdeal R n`.
* `NCFormula R n`: explicit non-commutative arithmetic formulas with syntactic degree `synDeg`,
  formal polynomial semantics `evalFormal`, commutative semantics `evalComm`, and pointwise
  ring/Boolean evaluations `evalPoint` and `evalBool`.
* `EABP R n` and `HomogNCABP R n d W`: strictly upper-triangular epsilon-ABPs (inverted via
  finite Neumann series `invSeries`) and layered homogeneous non-commutative ABPs.
* `ncFormulaToHomogSlice` and `ncFormulaToHomogNCABP`: polynomial-size compilation from any
  `NCFormula R n` to homogeneous slices and a single homogeneous ABP over `n + 1` variables,
  preserving formal zero-equivalence (`evalFormal_ncFormulaToHomogNCABP_eq_zero_iff`) and
  point evaluation (`evalPoint_ncFormulaToHomogNCABP`).

## Prior art and references

Non-commutative algebraic circuits and ABPs over general semirings have also been formalized
in `cslib-community/cslib-frontier`
(`CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/{ABP,Circuit,Nisan,Palindrome}.lean`
and `HittingSet/NoncommABP.lean`), focusing on Nisan's theorem, palindrome lower bounds, and
hitting sets. The present module builds the self-contained formalization tailored to commutator
ideals, white-box Raz–Shpilka deterministic PIT (Raz–Shpilka 2005), determinant/identity proofs
(Hrubeš–Tzameret 2015), and non-commutative formula IPS (Li–Tzameret–Wang 2013/2018).
-/

namespace PNP.NonCommutativeFormulaAndABP

open scoped BigOperators Matrix

/-! ### 1. Non-Commutative Monomials, Polynomials, and Abelianization -/

/-- Non-commutative monomials in `n` indeterminates, represented as words over `Fin n`. -/
abbrev NCMonomial (n : Nat) : Type := FreeMonoid (Fin n)

/-- Computable decidable equality on `NCMonomial n` inherited from `List (Fin n)`. -/
instance instDecidableEqNCMonomial {n : Nat} : DecidableEq (NCMonomial n) :=
  inferInstanceAs (DecidableEq (List (Fin n)))

/-- The non-commutative polynomial ring `R⟨x_0, …, x_{n-1}⟩` over a ring `R`. -/
abbrev NCPoly (R : Type*) [Semiring R] (n : Nat) : Type _ :=
  MonoidAlgebra R (NCMonomial n)

section Polynomials

/-- Embed a scalar `c : R` as a constant polynomial in `NCPoly R n`. -/
noncomputable def ncC {R : Type*} [CommSemiring R] {n : Nat} : R →+* NCPoly R n :=
  algebraMap R (NCPoly R n)

/-- The `i`-th non-commutative indeterminate `x_i` in `NCPoly R n`. -/
noncomputable def ncX {R : Type*} [Semiring R] {n : Nat} (i : Fin n) : NCPoly R n :=
  MonoidAlgebra.single (FreeMonoid.of i) 1

/-- Every constant polynomial commutes with every element of `NCPoly R n`. -/
lemma commute_ncC {R : Type*} [CommSemiring R] {n : Nat} (c : R) (p : NCPoly R n) :
    Commute (ncC c) p :=
  Algebra.commutes c p

/-- `ncC` agrees with `MonoidAlgebra.single 1`. -/
lemma ncC_eq_single {R : Type*} [CommSemiring R] {n : Nat} (c : R) :
    (ncC c : NCPoly R n) = MonoidAlgebra.single (1 : NCMonomial n) c := by
  simp [ncC, MonoidAlgebra.coe_algebraMap]

/-- Multiplying a scalar by a unit monomial yields a scaled monomial. -/
lemma ncC_mul_single {R : Type*} [CommSemiring R] {n : Nat} (c : R) (m : NCMonomial n) :
    (ncC c : NCPoly R n) * MonoidAlgebra.single m 1 = MonoidAlgebra.single m c := by
  rw [ncC_eq_single, MonoidAlgebra.single_mul_single, one_mul, mul_one]

/-- Powers of a single variable equal `MonoidAlgebra.single ((FreeMonoid.of i) ^ m) 1`. -/
lemma ncX_pow_eq_single {R : Type*} [Semiring R] {n : Nat} (i : Fin n) (m : Nat) :
    (ncX i : NCPoly R n) ^ m = MonoidAlgebra.single ((FreeMonoid.of i) ^ m) 1 := by
  induction m with
  | zero => simp [MonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih, ncX, MonoidAlgebra.single_mul_single, one_mul]

/-- Coefficient extraction for `MonoidAlgebra.single w c` at `m`. -/
@[simp]
lemma coeff_single_apply {R : Type*} [Semiring R] {n : Nat}
    (w m : NCMonomial n) (c : R) :
    (MonoidAlgebra.single w c : NCPoly R n).coeff m = if w = m then c else 0 := by
  rw [MonoidAlgebra.coeff_single]
  by_cases h : w = m
  · simp [h]
  · simp [h, Ne.symm h]

/-- Coefficient extraction distributes over finite sums in `NCPoly R n`. -/
lemma coeff_finset_sum {R : Type*} [Semiring R] {n : Nat} {ι : Type*} (s : Finset ι)
    (f : ι → NCPoly R n) (m : NCMonomial n) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Lift a variable assignment `v : Fin n → A` into an `R`-algebra homomorphism `NCPoly R n →ₐ[R] A`. -/
noncomputable def evalNCPolyAlg {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {n : Nat} (v : Fin n → A) : NCPoly R n →ₐ[R] A :=
  MonoidAlgebra.lift R A (NCMonomial n) (FreeMonoid.lift v)

/-- Evaluating a constant polynomial under `evalNCPolyAlg` yields its `algebraMap` image. -/
@[simp]
lemma evalNCPolyAlg_ncC {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {n : Nat} (v : Fin n → A) (c : R) :
    evalNCPolyAlg v (ncC c) = algebraMap R A c :=
  AlgHom.commutes _ c

/-- Evaluating `ncX i` under `evalNCPolyAlg v` yields `v i`. -/
@[simp]
lemma evalNCPolyAlg_ncX {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {n : Nat} (v : Fin n → A) (i : Fin n) :
    evalNCPolyAlg v (ncX i : NCPoly R n) = v i := by
  rw [evalNCPolyAlg, ncX, MonoidAlgebra.lift_single, FreeMonoid.lift_eval_of, one_smul]

/-- Rename indeterminates of an `NCPoly R n` along `f : Fin n → Fin m`. -/
noncomputable def renameNCPoly {R : Type*} [CommSemiring R] {n m : Nat} (f : Fin n → Fin m) :
    NCPoly R n →ₐ[R] NCPoly R m :=
  evalNCPolyAlg (fun i => ncX (f i))

/-- Renaming variables preserves scalar constants `ncC c`. -/
@[simp]
lemma renameNCPoly_ncC {R : Type*} [CommSemiring R] {n m : Nat} (f : Fin n → Fin m) (c : R) :
    renameNCPoly f (ncC c) = ncC c :=
  AlgHom.commutes _ c

/-- Renaming variables maps `ncX i` to `ncX (f i)`. -/
@[simp]
lemma renameNCPoly_ncX {R : Type*} [CommSemiring R] {n m : Nat} (f : Fin n → Fin m) (i : Fin n) :
    renameNCPoly f (ncX i : NCPoly R n) = ncX (f i) :=
  evalNCPolyAlg_ncX _ i

/-- Multiplicative homomorphism embedding monomials into `NCPoly R m` with unit coefficient. -/
noncomputable def singleOneHom (R : Type*) [Semiring R] (m : Nat) :
    NCMonomial m →* NCPoly R m where
  toFun w := MonoidAlgebra.single w 1
  map_one' := rfl
  map_mul' u v := by simp [MonoidAlgebra.single_mul_single]

/-- Action of `renameNCPoly f` on a single monomial `MonoidAlgebra.single w c`. -/
lemma renameNCPoly_single {R : Type*} [CommSemiring R] {n m : Nat} (f : Fin n → Fin m)
    (w : NCMonomial n) (c : R) :
    renameNCPoly f (MonoidAlgebra.single w c) =
      MonoidAlgebra.single (FreeMonoid.map f w) c := by
  have hhom : FreeMonoid.lift (fun i => (ncX (f i) : NCPoly R m)) =
      (singleOneHom R m).comp (FreeMonoid.map f) := by
    apply FreeMonoid.hom_eq
    intro i
    simp [singleOneHom, ncX]
  simp only [renameNCPoly, evalNCPolyAlg, MonoidAlgebra.lift_single, hhom]
  simp only [MonoidHom.comp_apply, singleOneHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Algebra.smul_def]
  exact ncC_mul_single c (FreeMonoid.map f w)

/-- Evaluating `renameNCPoly f p` at `v` equals evaluating `p` at `v ∘ f`. -/
lemma evalNCPolyAlg_renameNCPoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {n m : Nat} (f : Fin n → Fin m) (v : Fin m → A) (p : NCPoly R n) :
    evalNCPolyAlg v (renameNCPoly f p) = evalNCPolyAlg (fun i => v (f i)) p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [map_add, iha, ihb]
  | single w c =>
    rw [renameNCPoly_single, evalNCPolyAlg, evalNCPolyAlg, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single]
    congr 1
    induction w using FreeMonoid.recOn with
    | one => simp
    | of_mul i xs ih =>
      have hmap : FreeMonoid.map f (FreeMonoid.of i * xs) =
          FreeMonoid.of (f i) * FreeMonoid.map f xs :=
        MonoidHom.map_mul (FreeMonoid.map f) _ _
      rw [hmap, map_mul, map_mul]
      change FreeMonoid.lift v (FreeMonoid.of (f i)) * FreeMonoid.lift v (FreeMonoid.map f xs) =
          FreeMonoid.lift (fun i => v (f i)) (FreeMonoid.of i) *
            FreeMonoid.lift (fun i => v (f i)) xs
      rw [FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, ih]

/-- Injectivity of `renameNCPoly Fin.castSucc` on monomial coefficients. -/
lemma coeff_renameNCPoly_castSucc_single_eq {R : Type*} [CommSemiring R] {n : Nat}
    (p : NCPoly R n) (w : NCMonomial n) :
    (renameNCPoly Fin.castSucc p).coeff (FreeMonoid.map Fin.castSucc w) = p.coeff w := by
  have hp_sum : p = ∑ m ∈ p.coeff.support, MonoidAlgebra.single m (p.coeff m) := by
    have := MonoidAlgebra.sum_coeff_single p
    simpa [Finsupp.sum] using this.symm
  conv_lhs => rw [hp_sum, map_sum]
  simp_rw [renameNCPoly_single]
  rw [coeff_finset_sum]
  by_cases hw : w ∈ p.coeff.support
  · rw [Finset.sum_eq_single w]
    · simp
    · intro m _ hm
      have hne : FreeMonoid.map (Fin.castSucc : Fin n → Fin (n + 1)) m ≠
          FreeMonoid.map Fin.castSucc w := by
        intro h
        apply hm
        exact FreeMonoid.toList.injective
          ((List.map_injective_iff.mpr (Fin.castSucc_injective n))
            (congrArg FreeMonoid.toList h))
      simp [hne]
    · intro h; exact (h hw).elim
  · rw [Finsupp.notMem_support_iff.mp hw]
    apply Finset.sum_eq_zero
    intro m _
    have hne : FreeMonoid.map (Fin.castSucc : Fin n → Fin (n + 1)) m ≠
        FreeMonoid.map Fin.castSucc w := by
      intro h
      apply hw
      have hmw : m = w := FreeMonoid.toList.injective
        ((List.map_injective_iff.mpr (Fin.castSucc_injective n))
          (congrArg FreeMonoid.toList h))
      rwa [← hmw]
    simp [hne]

/-- The abelianization `R`-algebra homomorphism `NCPoly R n →ₐ[R] MvPolynomial (Fin n) R`. -/
noncomputable def abelianizeAlg {R : Type*} [CommSemiring R] {n : Nat} :
    NCPoly R n →ₐ[R] MvPolynomial (Fin n) R :=
  evalNCPolyAlg MvPolynomial.X

/-- The abelianization ring homomorphism `NCPoly R n →+* MvPolynomial (Fin n) R`. -/
noncomputable def abelianize {R : Type*} [CommSemiring R] {n : Nat} :
    NCPoly R n →+* MvPolynomial (Fin n) R :=
  abelianizeAlg.toRingHom

/-- Abelianization preserves scalar constants `ncC c`. -/
@[simp]
lemma abelianize_ncC {R : Type*} [CommSemiring R] {n : Nat} (c : R) :
    abelianize (ncC c : NCPoly R n) = MvPolynomial.C c := by
  simp [abelianize, abelianizeAlg]

/-- Abelianization sends `ncX i` to commutative indeterminate `MvPolynomial.X i`. -/
@[simp]
lemma abelianize_ncX {R : Type*} [CommSemiring R] {n : Nat} (i : Fin n) :
    abelianize (ncX i : NCPoly R n) = MvPolynomial.X i :=
  evalNCPolyAlg_ncX _ i

end Polynomials

/-! ### 2. Commutator Ideal and Kernel of Abelianization -/

section CommutatorIdeal

/-- Explicit commutator term `u * (x_i x_j - x_j x_i) * v` witness. -/
abbrev CommWitness (R : Type*) [Semiring R] (n : Nat) : Type _ :=
  NCPoly R n × Fin n × Fin n × NCPoly R n

/-- Evaluate a `CommWitness` to `u * (x_i x_j - x_j x_i) * v` in `NCPoly R n`. -/
noncomputable def evalCommWitness {R : Type*} [Ring R] {n : Nat} :
    CommWitness R n → NCPoly R n
  | (u, i, j, v) => u * (ncX i * ncX j - ncX j * ncX i) * v

/-- Evaluate a list of commutator witnesses by summing `evalCommWitness`. -/
noncomputable def sumCommWitnesses {R : Type*} [Ring R] {n : Nat}
    (L : List (CommWitness R n)) : NCPoly R n :=
  (L.map evalCommWitness).sum

private lemma sumCommWitnesses_append {R : Type*} [Ring R] {n : Nat}
    (L₁ L₂ : List (CommWitness R n)) :
    sumCommWitnesses (L₁ ++ L₂) = sumCommWitnesses L₁ + sumCommWitnesses L₂ := by
  simp [sumCommWitnesses, List.map_append, List.sum_append]

private lemma sumCommWitnesses_mul_left {R : Type*} [Ring R] {n : Nat}
    (p : NCPoly R n) (L : List (CommWitness R n)) :
    p * sumCommWitnesses L =
      sumCommWitnesses (L.map fun (u, i, j, v) => (p * u, i, j, v)) := by
  induction L with
  | nil => simp [sumCommWitnesses]
  | cons hd tl ih =>
    rcases hd with ⟨u, i, j, v⟩
    simp only [sumCommWitnesses, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih, evalCommWitness, evalCommWitness, mul_assoc, mul_assoc, mul_assoc]

private lemma exists_commSum_finset_sum {R : Type*} [Ring R] {n : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → NCPoly R n)
    (hf : ∀ k ∈ s, ∃ L : List (CommWitness R n), f k = sumCommWitnesses L) :
    ∃ L : List (CommWitness R n), (∑ k ∈ s, f k) = sumCommWitnesses L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [sumCommWitnesses]⟩
  | insert a s ha ih =>
    rcases hf a (Finset.mem_insert_self a s) with ⟨La, hLa⟩
    rcases ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)) with ⟨Ls, hLs⟩
    refine ⟨La ++ Ls, ?_⟩
    rw [Finset.sum_insert ha, hLa, hLs, sumCommWitnesses_append]

/-- Insert an index `a : Fin n` into a list of indices in nondecreasing order. -/
def insertWord {n : Nat} (a : Fin n) : List (Fin n) → List (Fin n)
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertWord a bs

/-- Sort a word of indices into nondecreasing canonical order via insertion sort. -/
def sortWord {n : Nat} : List (Fin n) → List (Fin n)
  | [] => []
  | a :: ws => insertWord a (sortWord ws)

/-- Count exponent multiplicities of each variable `i : Fin n` in a word. -/
noncomputable def listToExponents {n : Nat} : List (Fin n) → (Fin n →₀ Nat)
  | [] => 0
  | a :: ws => Finsupp.single a 1 + listToExponents ws

private lemma mem_insertWord {n : Nat} {a c : Fin n} {bs : List (Fin n)}
    (hc : c ∈ insertWord a bs) : c = a ∨ c ∈ bs := by
  induction bs with
  | nil =>
    simp only [insertWord, List.mem_singleton] at hc
    exact Or.inl hc
  | cons d ds ih =>
    simp only [insertWord] at hc
    split_ifs at hc with had
    · rcases List.mem_cons.mp hc with rfl | hcd
      · exact Or.inl rfl
      · exact Or.inr hcd
    · rcases List.mem_cons.mp hc with rfl | hcd
      · exact Or.inr List.mem_cons_self
      · rcases ih hcd with rfl | hcds
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem d hcds)

private lemma insertWord_pairwise {n : Nat} (a : Fin n) {bs : List (Fin n)}
    (hbs : bs.Pairwise (· ≤ ·)) : (insertWord a bs).Pairwise (· ≤ ·) := by
  induction bs with
  | nil => simp [insertWord]
  | cons b bs ih =>
    simp only [insertWord]
    split_ifs with hab
    · refine List.pairwise_cons.mpr ⟨?_, hbs⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcb
      · exact hab
      · exact le_trans hab ((List.pairwise_cons.mp hbs).1 c hcb)
    · have htail := (List.pairwise_cons.mp hbs).2
      refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
      intro c hc
      rcases mem_insertWord hc with rfl | hcb
      · exact le_of_not_ge hab
      · exact (List.pairwise_cons.mp hbs).1 c hcb

private lemma sortWord_pairwise {n : Nat} (w : List (Fin n)) :
    (sortWord w).Pairwise (· ≤ ·) := by
  induction w with
  | nil => simp [sortWord]
  | cons a ws ih => exact insertWord_pairwise a ih

private lemma listToExponents_insertWord {n : Nat} (a : Fin n) (bs : List (Fin n)) :
    listToExponents (insertWord a bs) = Finsupp.single a 1 + listToExponents bs := by
  induction bs with
  | nil => simp [insertWord, listToExponents]
  | cons b bs ih =>
    simp only [insertWord]
    split_ifs with hab
    · rfl
    · simp only [listToExponents, ih]
      abel

private lemma listToExponents_sortWord {n : Nat} (w : List (Fin n)) :
    listToExponents (sortWord w) = listToExponents w := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [sortWord, listToExponents, listToExponents_insertWord, ih]

private lemma listToExponents_apply_pos_iff {n : Nat} (w : List (Fin n)) (a : Fin n) :
    0 < listToExponents w a ↔ a ∈ w := by
  induction w with
  | nil => simp [listToExponents]
  | cons b bs ih =>
    simp only [listToExponents, Finsupp.add_apply, Finsupp.single_apply, List.mem_cons]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba, Ne.symm hba, ih]

private lemma sorted_eq_of_listToExponents_eq {n : Nat} {s₁ s₂ : List (Fin n)}
    (hs₁ : s₁.Pairwise (· ≤ ·)) (hs₂ : s₂.Pairwise (· ≤ ·))
    (he : listToExponents s₁ = listToExponents s₂) : s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons b t₂ =>
      exfalso
      have h0 : listToExponents (b :: t₂) b = 0 := by
        simpa [listToExponents] using congrFun (congrArg DFunLike.coe he.symm) b
      have hpos : 0 < listToExponents (b :: t₂) b :=
        (listToExponents_apply_pos_iff (b :: t₂) b).mpr List.mem_cons_self
      omega
  | cons a t₁ ih =>
    cases s₂ with
    | nil =>
      exfalso
      have h0 : listToExponents (a :: t₁) a = 0 := by
        simpa [listToExponents] using congrFun (congrArg DFunLike.coe he) a
      have hpos : 0 < listToExponents (a :: t₁) a :=
        (listToExponents_apply_pos_iff (a :: t₁) a).mpr List.mem_cons_self
      omega
    | cons b t₂ =>
      have ha_mem : a ∈ b :: t₂ := by
        rw [← listToExponents_apply_pos_iff, ← he, listToExponents_apply_pos_iff]
        exact List.mem_cons_self
      have hb_mem : b ∈ a :: t₁ := by
        rw [← listToExponents_apply_pos_iff, he, listToExponents_apply_pos_iff]
        exact List.mem_cons_self
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha_tail
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs₂).1 a ha_tail
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb_tail
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs₁).1 b hb_tail
      have h_eq : a = b := le_antisymm hab hba
      subst h_eq
      have htail_exp : listToExponents t₁ = listToExponents t₂ := by
        simp only [listToExponents] at he
        exact add_left_cancel he
      congr 1
      exact ih (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2 htail_exp

private lemma single_ofList_cons {R : Type*} [Semiring R] {n : Nat}
    (a : Fin n) (ws : List (Fin n)) :
    (MonoidAlgebra.single (FreeMonoid.ofList (a :: ws)) (1 : R) : NCPoly R n) =
      ncX a * MonoidAlgebra.single (FreeMonoid.ofList ws) 1 := by
  have hword : FreeMonoid.ofList (a :: ws) = FreeMonoid.of a * FreeMonoid.ofList ws := rfl
  rw [hword, ← one_mul (1 : R), ← MonoidAlgebra.single_mul_single, one_mul]
  rfl

private lemma insertWord_comm_diff {R : Type*} [Ring R] {n : Nat}
    (a : Fin n) (bs : List (Fin n)) :
    ∃ L : List (CommWitness R n),
      (MonoidAlgebra.single (FreeMonoid.ofList (a :: bs)) (1 : R) : NCPoly R n) -
        MonoidAlgebra.single (FreeMonoid.ofList (insertWord a bs)) 1 = sumCommWitnesses L := by
  induction bs with
  | nil => exact ⟨[], by simp [insertWord, sumCommWitnesses]⟩
  | cons b bs ih =>
    simp only [insertWord]
    split_ifs with hab
    · exact ⟨[], by simp [sumCommWitnesses]⟩
    · rcases ih with ⟨Ltail, hLtail⟩
      refine ⟨(1, a, b, MonoidAlgebra.single (FreeMonoid.ofList bs) 1) ::
        Ltail.map (fun (u, i, j, v) => (ncX b * u, i, j, v)), ?_⟩
      have hstep :
          (MonoidAlgebra.single (FreeMonoid.ofList (a :: b :: bs)) (1 : R) : NCPoly R n) -
            MonoidAlgebra.single (FreeMonoid.ofList (b :: a :: bs)) 1 =
            evalCommWitness (1, a, b, MonoidAlgebra.single (FreeMonoid.ofList bs) 1) := by
        rw [single_ofList_cons a (b :: bs), single_ofList_cons b (a :: bs),
          single_ofList_cons b bs, single_ofList_cons a bs]
        simp only [evalCommWitness, one_mul, sub_mul, mul_assoc]
      have htail :
          (MonoidAlgebra.single (FreeMonoid.ofList (b :: a :: bs)) (1 : R) : NCPoly R n) -
            MonoidAlgebra.single (FreeMonoid.ofList (b :: insertWord a bs)) 1 =
            sumCommWitnesses (Ltail.map fun (u, i, j, v) => (ncX b * u, i, j, v)) := by
        rw [single_ofList_cons b (a :: bs), single_ofList_cons b (insertWord a bs),
          ← mul_sub, hLtail, sumCommWitnesses_mul_left]
      calc
        (MonoidAlgebra.single (FreeMonoid.ofList (a :: b :: bs)) (1 : R) : NCPoly R n) -
            MonoidAlgebra.single (FreeMonoid.ofList (b :: insertWord a bs)) 1
          = (MonoidAlgebra.single (FreeMonoid.ofList (a :: b :: bs)) 1 -
              MonoidAlgebra.single (FreeMonoid.ofList (b :: a :: bs)) 1) +
            (MonoidAlgebra.single (FreeMonoid.ofList (b :: a :: bs)) 1 -
              MonoidAlgebra.single (FreeMonoid.ofList (b :: insertWord a bs)) 1) := by
            abel
        _ = evalCommWitness (1, a, b, MonoidAlgebra.single (FreeMonoid.ofList bs) 1) +
            sumCommWitnesses (Ltail.map fun (u, i, j, v) => (ncX b * u, i, j, v)) := by
            rw [hstep, htail]
        _ = sumCommWitnesses _ := by simp [sumCommWitnesses]

private lemma sortWord_comm_diff {R : Type*} [Ring R] {n : Nat} (w : List (Fin n)) :
    ∃ L : List (CommWitness R n),
      (MonoidAlgebra.single (FreeMonoid.ofList w) (1 : R) : NCPoly R n) -
        MonoidAlgebra.single (FreeMonoid.ofList (sortWord w)) 1 = sumCommWitnesses L := by
  induction w with
  | nil => exact ⟨[], by simp [sortWord, sumCommWitnesses]⟩
  | cons a ws ih =>
    rcases ih with ⟨L₁, hL₁⟩
    rcases insertWord_comm_diff (R := R) a (sortWord ws) with ⟨L₂, hL₂⟩
    refine ⟨L₁.map (fun (u, i, j, v) => (ncX a * u, i, j, v)) ++ L₂, ?_⟩
    simp only [sortWord]
    rw [sumCommWitnesses_append, ← sumCommWitnesses_mul_left, ← hL₁, ← hL₂]
    rw [single_ofList_cons a ws, single_ofList_cons a (sortWord ws), mul_sub]
    abel

private lemma abelianize_single {R : Type*} [CommSemiring R] {n : Nat}
    (w : NCMonomial n) (c : R) :
    abelianize (MonoidAlgebra.single w c : NCPoly R n) =
      MvPolynomial.monomial (listToExponents w.toList) c := by
  have hlift : FreeMonoid.lift (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) w =
      MvPolynomial.monomial (listToExponents w.toList) 1 := by
    induction w using FreeMonoid.recOn with
    | one =>
      simp only [FreeMonoid.toList_one, listToExponents, map_one]
      rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
    | of_mul i xs ih =>
      have hlist : (FreeMonoid.of i * xs).toList = i :: xs.toList := rfl
      rw [map_mul, FreeMonoid.lift_eval_of, ih, hlist, listToExponents]
      have hX : (MvPolynomial.X i : MvPolynomial (Fin n) R) =
          MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
      rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
  change abelianizeAlg (MonoidAlgebra.single w c) = _
  simp only [abelianizeAlg, evalNCPolyAlg, MonoidAlgebra.lift_single, hlift]
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]

/-- Every element in the kernel of `abelianize` is a finite sum of commutator terms
`u * (x_i x_j - x_j x_i) * v`, and conversely every such sum abelianizes to zero. -/
theorem abelianize_eq_zero_iff_exists_commSum {R : Type*} [CommRing R] {n : Nat}
    (p : NCPoly R n) :
    abelianize p = 0 ↔ ∃ L : List (CommWitness R n), p = sumCommWitnesses L := by
  constructor
  · intro hp
    let s : NCMonomial n → NCMonomial n := fun w => FreeMonoid.ofList (sortWord w.toList)
    let q : NCPoly R n := ∑ m ∈ p.coeff.support, MonoidAlgebra.single (s m) (p.coeff m)
    have hp_sum : p = ∑ m ∈ p.coeff.support, MonoidAlgebra.single m (p.coeff m) := by
      have := MonoidAlgebra.sum_coeff_single p
      simpa [Finsupp.sum] using this.symm
    have hdiff : ∃ L : List (CommWitness R n), p - q = sumCommWitnesses L := by
      rw [hp_sum, ← Finset.sum_sub_distrib]
      apply exists_commSum_finset_sum
      intro m _
      rcases sortWord_comm_diff (R := R) m.toList with ⟨Lm, hLm⟩
      refine ⟨Lm.map (fun (u, i, j, v) => (ncC (p.coeff m) * u, i, j, v)), ?_⟩
      rw [← sumCommWitnesses_mul_left, ← hLm, mul_sub, ncC_mul_single, ncC_mul_single]
      rfl
    have hab_coeff : ∀ e : Fin n →₀ Nat,
        (abelianize p).coeff e =
          ∑ m ∈ p.coeff.support,
            if listToExponents m.toList = e then p.coeff m else 0 := by
      intro e
      conv_lhs => rw [hp_sum, map_sum]
      simp only [abelianize_single, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      classical
      rw [MvPolynomial.coeff_monomial]
    have hq_zero : q = 0 := by
      apply MonoidAlgebra.ext
      apply Finsupp.ext
      intro w
      change q.coeff w = (0 : NCPoly R n).coeff w
      simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      rw [coeff_finset_sum]
      simp only [coeff_single_apply]
      by_cases hw : w.toList.Pairwise (· ≤ ·)
      · have hcongr : ∀ m ∈ p.coeff.support,
            (if s m = w then p.coeff m else 0) =
              (if listToExponents m.toList = listToExponents w.toList then p.coeff m else 0) := by
          intro m _
          have hs_pair : (s m).toList.Pairwise (· ≤ ·) := sortWord_pairwise m.toList
          have hiff : s m = w ↔ listToExponents m.toList = listToExponents w.toList := by
            constructor
            · intro heq
              rw [← listToExponents_sortWord m.toList]
              exact congrArg (fun x : NCMonomial n => listToExponents x.toList) heq
            · intro hexp
              have hexp' : listToExponents (s m).toList = listToExponents w.toList := by
                simpa [s, listToExponents_sortWord] using hexp
              have hlist := sorted_eq_of_listToExponents_eq hs_pair hw hexp'
              exact FreeMonoid.toList.injective hlist
          by_cases h : s m = w
          · simp [h, hiff.mp h]
          · simp [h, mt hiff.mpr h]
        rw [Finset.sum_congr rfl hcongr, ← hab_coeff (listToExponents w.toList), hp]
        simp
      · apply Finset.sum_eq_zero
        intro m _
        have hne : s m ≠ w := by
          intro heq
          apply hw
          rw [← heq]
          exact sortWord_pairwise m.toList
        simp [hne]
    rcases hdiff with ⟨L, hL⟩
    rw [hq_zero, sub_zero] at hL
    exact ⟨L, hL⟩
  · rintro ⟨L, rfl⟩
    induction L with
    | nil => simp [sumCommWitnesses]
    | cons hd tl ih =>
      rcases hd with ⟨u, i, j, v⟩
      change abelianize (evalCommWitness (u, i, j, v) + sumCommWitnesses tl) = 0
      rw [map_add, ih, add_zero]
      simp only [evalCommWitness, map_mul, map_sub, abelianize_ncX]
      rw [mul_comm (MvPolynomial.X i) (MvPolynomial.X j), sub_self, mul_zero, zero_mul]

/-- The set of quadratic commutator generators `x_i x_j - x_j x_i`. -/
noncomputable def commutatorGens (R : Type*) [Ring R] (n : Nat) : Set (NCPoly R n) :=
  { p | ∃ i j : Fin n, p = ncX i * ncX j - ncX j * ncX i }

/-- The two-sided commutator ideal generated by all `x_i x_j - x_j x_i` in `NCPoly R n`. -/
noncomputable def commutatorIdeal (R : Type*) [Ring R] (n : Nat) : TwoSidedIdeal (NCPoly R n) :=
  TwoSidedIdeal.span (commutatorGens R n)

/-- The kernel of `abelianize` equals the two-sided commutator ideal generated by `x_i x_j - x_j x_i`. -/
theorem ker_abelianize_eq_commutatorIdeal {R : Type*} [CommRing R] {n : Nat} :
    TwoSidedIdeal.ker (abelianize : NCPoly R n →+* MvPolynomial (Fin n) R) =
      commutatorIdeal R n := by
  apply le_antisymm
  · intro p hp
    rw [TwoSidedIdeal.mem_ker] at hp
    rcases (abelianize_eq_zero_iff_exists_commSum p).mp hp with ⟨L, rfl⟩
    clear hp
    induction L with
    | nil => exact TwoSidedIdeal.zero_mem _
    | cons hd tl ih =>
      rcases hd with ⟨u, i, j, v⟩
      simp only [sumCommWitnesses, List.map_cons, List.sum_cons]
      refine TwoSidedIdeal.add_mem _ ?_ ih
      apply TwoSidedIdeal.mul_mem_right
      apply TwoSidedIdeal.mul_mem_left
      exact TwoSidedIdeal.subset_span ⟨i, j, rfl⟩
  · rw [commutatorIdeal, TwoSidedIdeal.span_le]
    rintro p ⟨i, j, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, map_mul, map_mul,
      abelianize_ncX, abelianize_ncX, mul_comm, sub_self]

end CommutatorIdeal

/-! ### 3. Non-Commutative Arithmetic Formulas (`NCFormula`) -/

/-- Non-commutative arithmetic formulas over a ring `R` in `n` indeterminates. -/
inductive NCFormula (R : Type*) (n : Nat) : Type _ where
  -- Scalar constant leaf.
  | const (c : R) : NCFormula R n
  -- Input indeterminate leaf `x_i`.
  | var (i : Fin n) : NCFormula R n
  -- Addition gate.
  | add (f g : NCFormula R n) : NCFormula R n
  -- Negation gate.
  | neg (f : NCFormula R n) : NCFormula R n
  -- Ordered non-commutative multiplication gate `f * g`.
  | mul (f g : NCFormula R n) : NCFormula R n
  deriving DecidableEq, Repr

namespace NCFormula

/-- Constant zero formula. -/
def zero {R : Type*} [Zero R] {n : Nat} : NCFormula R n := const 0

/-- Constant unit formula. -/
def one {R : Type*} [One R] {n : Nat} : NCFormula R n := const 1

/-- Derived subtraction gate `f - g := f + (-g)`. -/
def sub {R : Type*} {n : Nat} (f g : NCFormula R n) : NCFormula R n := add f (neg g)

/-- Scalar multiplication helper `c * f`. -/
def smul {R : Type*} {n : Nat} (c : R) (f : NCFormula R n) : NCFormula R n :=
  mul (const c) f

/-- Syntactic gate count of a non-commutative formula. -/
def size {R : Type*} {n : Nat} : NCFormula R n → Nat
  | const _ => 1
  | var _ => 1
  | add f g => f.size + g.size + 1
  | neg f => f.size + 1
  | mul f g => f.size + g.size + 1

/-- Every formula has `size ≥ 1`. -/
lemma size_pos {R : Type*} {n : Nat} (F : NCFormula R n) : 0 < F.size := by
  cases F <;> simp [size]

/-- Syntactic formal degree upper bound of a non-commutative formula. -/
def synDeg {R : Type*} {n : Nat} : NCFormula R n → Nat
  | const _ => 0
  | var _ => 1
  | add f g => max f.synDeg g.synDeg
  | neg f => f.synDeg
  | mul f g => f.synDeg + g.synDeg

/-- Syntactic degree never exceeds syntactic formula size. -/
lemma synDeg_le_size {R : Type*} {n : Nat} (F : NCFormula R n) : F.synDeg ≤ F.size := by
  induction F with
  | const _ => simp [synDeg, size]
  | var _ => simp [synDeg, size]
  | add f g ihf ihg => simp [synDeg, size]; omega
  | neg f ihf => simp [synDeg, size]; omega
  | mul f g ihf ihg => simp [synDeg, size]; omega

/-- Rename variables of a formula along `σ : Fin n → Fin m`. -/
def mapVars {R : Type*} {n m : Nat} (σ : Fin n → Fin m) : NCFormula R n → NCFormula R m
  | const c => const c
  | var i => var (σ i)
  | add f g => add (f.mapVars σ) (g.mapVars σ)
  | neg f => neg (f.mapVars σ)
  | mul f g => mul (f.mapVars σ) (g.mapVars σ)

/-- Mapping variables preserves syntactic formula size. -/
@[simp]
lemma size_mapVars {R : Type*} {n m : Nat} (σ : Fin n → Fin m) (F : NCFormula R n) :
    (F.mapVars σ).size = F.size := by
  induction F with
  | const _ | var _ => rfl
  | add _ _ ihf ihg | mul _ _ ihf ihg => simp [mapVars, size, ihf, ihg]
  | neg _ ih => simp [mapVars, size, ih]

/-- Build a sequential sum of a list of formulas. -/
def listSum {R : Type*} [Zero R] {n : Nat} : List (NCFormula R n) → NCFormula R n
  | [] => const 0
  | [x] => x
  | x :: xs => add x (listSum xs)

/-- Build a sequential product of a list of formulas. -/
def listProd {R : Type*} [One R] {n : Nat} : List (NCFormula R n) → NCFormula R n
  | [] => const 1
  | [x] => x
  | x :: xs => mul x (listProd xs)

/-- Formal non-commutative polynomial semantics in `NCPoly R n`. -/
noncomputable def evalFormal {R : Type*} [CommRing R] {n : Nat} :
    NCFormula R n → NCPoly R n
  | const c => ncC c
  | var i => ncX i
  | add f g => f.evalFormal + g.evalFormal
  | neg f => -f.evalFormal
  | mul f g => f.evalFormal * g.evalFormal

/-- Commutative polynomial semantics in `MvPolynomial (Fin n) R`. -/
noncomputable def evalComm {R : Type*} [CommRing R] {n : Nat} :
    NCFormula R n → MvPolynomial (Fin n) R
  | const c => MvPolynomial.C c
  | var i => MvPolynomial.X i
  | add f g => f.evalComm + g.evalComm
  | neg f => -f.evalComm
  | mul f g => f.evalComm * g.evalComm

/-- Pointwise evaluation in the base ring `R` under `v : Fin n → R`. -/
def evalPoint {R : Type*} [Ring R] {n : Nat} : NCFormula R n → (Fin n → R) → R
  | const c, _ => c
  | var i, v => v i
  | add f g, v => f.evalPoint v + g.evalPoint v
  | neg f, v => -f.evalPoint v
  | mul f g, v => f.evalPoint v * g.evalPoint v

/-- Boolean-point evaluation using `0, 1 : R`. -/
def evalBool {R : Type*} [Ring R] {n : Nat} (F : NCFormula R n) (b : Fin n → Bool) : R :=
  F.evalPoint (fun i => if b i then 1 else 0)

/-- Formal evaluation of `NCFormula.zero` is `0`. -/
@[simp]
lemma evalFormal_zero {R : Type*} [CommRing R] {n : Nat} :
    (zero : NCFormula R n).evalFormal = 0 := by
  simp [zero, evalFormal]

/-- Formal evaluation of `NCFormula.one` is `1`. -/
@[simp]
lemma evalFormal_one {R : Type*} [CommRing R] {n : Nat} :
    (one : NCFormula R n).evalFormal = 1 := by
  simp [one, evalFormal]

/-- Formal evaluation of `NCFormula.sub f g` is `f.evalFormal - g.evalFormal`. -/
@[simp]
lemma evalFormal_sub {R : Type*} [CommRing R] {n : Nat} (f g : NCFormula R n) :
    (sub f g).evalFormal = f.evalFormal - g.evalFormal := by
  simp [sub, evalFormal, sub_eq_add_neg]

/-- Formal evaluation of `NCFormula.smul c f` is `ncC c * f.evalFormal`. -/
@[simp]
lemma evalFormal_smul {R : Type*} [CommRing R] {n : Nat} (c : R) (f : NCFormula R n) :
    (smul c f).evalFormal = ncC c * f.evalFormal := rfl

/-- Point evaluation of `NCFormula.zero` is `0`. -/
@[simp]
lemma evalPoint_zero {R : Type*} [Ring R] {n : Nat} (v : Fin n → R) :
    (zero : NCFormula R n).evalPoint v = 0 := rfl

/-- Point evaluation of `NCFormula.one` is `1`. -/
@[simp]
lemma evalPoint_one {R : Type*} [Ring R] {n : Nat} (v : Fin n → R) :
    (one : NCFormula R n).evalPoint v = 1 := rfl

/-- Point evaluation of `NCFormula.sub f g` is `f.evalPoint v - g.evalPoint v`. -/
@[simp]
lemma evalPoint_sub {R : Type*} [Ring R] {n : Nat} (f g : NCFormula R n) (v : Fin n → R) :
    (sub f g).evalPoint v = f.evalPoint v - g.evalPoint v := by
  simp [sub, evalPoint, sub_eq_add_neg]

/-- Point evaluation of `NCFormula.smul c f` is `c * f.evalPoint v`. -/
@[simp]
lemma evalPoint_smul {R : Type*} [Ring R] {n : Nat} (c : R) (f : NCFormula R n) (v : Fin n → R) :
    (smul c f).evalPoint v = c * f.evalPoint v := rfl

/-- Point evaluation of `NCFormula.listSum xs` equals the sum of pointwise evaluations. -/
@[simp]
lemma evalPoint_listSum {R : Type*} [Ring R] {n : Nat} (xs : List (NCFormula R n)) (v : Fin n → R) :
    (listSum xs).evalPoint v = (xs.map (fun F => F.evalPoint v)).sum := by
  induction xs with
  | nil => simp [listSum, evalPoint]
  | cons a tl ih =>
    cases tl with
    | nil => simp [listSum]
    | cons b tl' => simp [listSum, evalPoint, ih]

/-- Formal evaluation of `NCFormula.listSum xs` equals the sum of formal evaluations. -/
@[simp]
lemma evalFormal_listSum {R : Type*} [CommRing R] {n : Nat} (xs : List (NCFormula R n)) :
    (listSum xs).evalFormal = (xs.map evalFormal).sum := by
  induction xs with
  | nil => simp [listSum, evalFormal]
  | cons a tl ih =>
    cases tl with
    | nil => simp [listSum]
    | cons b tl' => simp [listSum, evalFormal, ih]

/-- Formal evaluation of `NCFormula.listProd xs` equals the ordered product of formal evaluations. -/
@[simp]
lemma evalFormal_listProd {R : Type*} [CommRing R] {n : Nat} (xs : List (NCFormula R n)) :
    (listProd xs).evalFormal = (xs.map evalFormal).prod := by
  induction xs with
  | nil => simp [listProd, evalFormal]
  | cons a tl ih =>
    cases tl with
    | nil => simp [listProd]
    | cons b tl' => simp [listProd, evalFormal, ih]

/-- Point evaluation of `NCFormula.listProd xs` equals the product of pointwise evaluations. -/
@[simp]
lemma evalPoint_listProd {R : Type*} [Ring R] {n : Nat} (xs : List (NCFormula R n)) (v : Fin n → R) :
    (listProd xs).evalPoint v = (xs.map (fun F => F.evalPoint v)).prod := by
  induction xs with
  | nil => simp [listProd, evalPoint]
  | cons a tl ih =>
    cases tl with
    | nil => simp [listProd]
    | cons b tl' => simp [listProd, evalPoint, ih]

/-- Abelianizing the formal non-commutative semantics gives the commutative polynomial semantics. -/
@[simp]
theorem abelianize_evalFormal {R : Type*} [CommRing R] {n : Nat} (F : NCFormula R n) :
    abelianize F.evalFormal = F.evalComm := by
  induction F with
  | const c => simp [evalFormal, evalComm]
  | var i => simp [evalFormal, evalComm]
  | add f g ihf ihg => simp [evalFormal, evalComm, ihf, ihg]
  | neg f ih => simp [evalFormal, evalComm, ih]
  | mul f g ihf ihg => simp [evalFormal, evalComm, ihf, ihg]

/-- Evaluating the formal non-commutative polynomial at `v : Fin n → R` agrees with `evalPoint`. -/
@[simp]
theorem evalNCPolyAlg_evalFormal {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) (v : Fin n → R) :
    evalNCPolyAlg v F.evalFormal = F.evalPoint v := by
  induction F with
  | const c => simp [evalFormal, evalPoint]
  | var i => simp [evalFormal, evalPoint, evalNCPolyAlg_ncX]
  | add f g ihf ihg => simp [evalFormal, evalPoint, ihf, ihg]
  | neg f ih => simp [evalFormal, evalPoint, ih]
  | mul f g ihf ihg => simp [evalFormal, evalPoint, ihf, ihg]

/-- Evaluating the commutative polynomial `F.evalComm` at `v` agrees with `evalPoint`. -/
@[simp]
theorem mvEval_evalComm {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) (v : Fin n → R) :
    MvPolynomial.eval v F.evalComm = F.evalPoint v := by
  induction F with
  | const c => simp [evalComm, evalPoint]
  | var i => simp [evalComm, evalPoint]
  | add f g ihf ihg => simp [evalComm, evalPoint, ihf, ihg]
  | neg f ih => simp [evalComm, evalPoint, ih]
  | mul f g ihf ihg => simp [evalComm, evalPoint, ihf, ihg]

/-- Renaming variables commutes with `evalFormal`. -/
@[simp]
theorem evalFormal_mapVars {R : Type*} [CommRing R] {n m : Nat}
    (σ : Fin n → Fin m) (F : NCFormula R n) :
    (F.mapVars σ).evalFormal = renameNCPoly σ F.evalFormal := by
  induction F with
  | const c => simp [mapVars, evalFormal]
  | var i => simp [mapVars, evalFormal, renameNCPoly_ncX]
  | add f g ihf ihg => simp [mapVars, evalFormal, ihf, ihg]
  | neg f ih => simp [mapVars, evalFormal, ih]
  | mul f g ihf ihg => simp [mapVars, evalFormal, ihf, ihg]

/-- Renaming variables commutes with `evalPoint`. -/
@[simp]
theorem evalPoint_mapVars {R : Type*} [Ring R] {n m : Nat}
    (σ : Fin n → Fin m) (F : NCFormula R n) (v : Fin m → R) :
    (F.mapVars σ).evalPoint v = F.evalPoint (fun i => v (σ i)) := by
  induction F with
  | const _ | var _ => rfl
  | add f g ihf ihg => simp [mapVars, evalPoint, ihf, ihg]
  | neg f ih => simp [mapVars, evalPoint, ih]
  | mul f g ihf ihg => simp [mapVars, evalPoint, ihf, ihg]

/-- Any monomial exceeding the syntactic degree `F.synDeg` has zero coefficient in `F.evalFormal`. -/
theorem coeff_evalFormal_eq_zero_of_synDeg_lt {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) :
    ∀ w : NCMonomial n, F.synDeg < w.length → F.evalFormal.coeff w = 0 := by
  induction F with
  | const c =>
    intro w hw
    simp only [evalFormal, ncC_eq_single, coeff_single_apply, synDeg] at hw ⊢
    split_ifs with heq
    · subst heq; simp at hw
    · rfl
  | var i =>
    intro w hw
    simp only [evalFormal, ncX, coeff_single_apply, synDeg] at hw ⊢
    split_ifs with heq
    · subst heq; simp at hw
    · rfl
  | add f g ihf ihg =>
    intro w hw
    simp only [evalFormal, MonoidAlgebra.coeff_add, Finsupp.add_apply, synDeg] at hw ⊢
    rw [ihf w (lt_of_le_of_lt (le_max_left _ _) hw),
      ihg w (lt_of_le_of_lt (le_max_right _ _) hw), add_zero]
  | neg f ih =>
    intro w hw
    simp only [evalFormal, MonoidAlgebra.coeff_neg, Finsupp.neg_apply, synDeg] at hw ⊢
    rw [ih w hw, neg_zero]
  | mul f g ihf ihg =>
    intro w hw
    simp only [evalFormal, MonoidAlgebra.coeff_mul, synDeg, Finsupp.sum] at hw ⊢
    classical
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with huv
    · rw [← huv, FreeMonoid.length_mul] at hw
      by_cases hfu : f.synDeg < u.length
      · rw [ihf u hfu, zero_mul]
      · have hgv : g.synDeg < v.length := by omega
        rw [ihg v hgv, mul_zero]
    · rfl

/-- Size bound for `listSum`: bounded by sum of element sizes plus length. -/
lemma size_listSum_le {R : Type*} [Zero R] {n : Nat} (xs : List (NCFormula R n)) :
    (listSum xs).size ≤ (xs.map size).sum + xs.length + 1 := by
  induction xs with
  | nil => simp [listSum, size]
  | cons a tl ih =>
    cases tl with
    | nil => simp [listSum]; omega
    | cons b tl' =>
      simp only [listSum, size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- Size bound for `listProd`: bounded by sum of element sizes plus length. -/
lemma size_listProd_le {R : Type*} [One R] {n : Nat} (xs : List (NCFormula R n)) :
    (listProd xs).size ≤ (xs.map size).sum + xs.length + 1 := by
  induction xs with
  | nil => simp [listProd, size]
  | cons a tl ih =>
    cases tl with
    | nil => simp [listProd]; omega
    | cons b tl' =>
      simp only [listProd, size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

end NCFormula

/-! ### 4. Layered Homogeneous Non-Commutative ABPs (`HomogNCABP`) -/

/-- A layered homogeneous non-commutative algebraic branching program (`HomogNCABP`) of
homogeneous degree `d` and layer width `W` over `R` in `n` variables. -/
structure HomogNCABP (R : Type*) (n d W : Nat) : Type _ where
  -- Initial weight vector at layer `0`.
  startVec : Fin W → R
  -- Transition weight matrix `layerWeight t i u v` from node `u` to node `v` on `x_i`.
  layerWeight : Fin d → Fin n → Fin W → Fin W → R
  -- Final acceptance weight vector at layer `d`.
  acceptVec : Fin W → R

namespace HomogNCABP

/-- Single-step row propagation for a fixed layer matrix `M : Fin W → Fin W → R`. -/
def stepRow {R : Type*} [Semiring R] {W : Nat} (M : Fin W → Fin W → R) (w : Fin W → R) :
    Fin W → R :=
  fun v => ∑ u : Fin W, w u * M u v

/-- Dot product of two width-`W` vectors. -/
def dotVec {R : Type*} [Semiring R] {W : Nat} (a b : Fin W → R) : R :=
  ∑ u : Fin W, a u * b u

/-- Formal non-commutative polynomial vector at layer `t ≤ d` of a `HomogNCABP`. -/
noncomputable def stateFormal {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) : (t : Nat) → t ≤ d → (Fin W → NCPoly R n)
  | 0, _ => fun v => ncC (A.startVec v)
  | t + 1, ht =>
    let prev := A.stateFormal t (Nat.le_of_succ_le ht)
    fun v => ∑ i : Fin n, (∑ u : Fin W, prev u * ncC (A.layerWeight ⟨t, ht⟩ i u v)) * ncX i

/-- Formal non-commutative polynomial computed by a `HomogNCABP`. -/
noncomputable def evalFormal {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) : NCPoly R n :=
  ∑ v : Fin W, A.stateFormal d le_rfl v * ncC (A.acceptVec v)

/-- Pointwise vector propagation at layer `t ≤ d` under `x : Fin n → R`. -/
def statePoint {R : Type*} [Ring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (x : Fin n → R) : (t : Nat) → t ≤ d → (Fin W → R)
  | 0, _ => A.startVec
  | t + 1, ht =>
    let prev := A.statePoint x t (Nat.le_of_succ_le ht)
    fun v => ∑ i : Fin n, (∑ u : Fin W, prev u * A.layerWeight ⟨t, ht⟩ i u v) * x i

/-- Pointwise evaluation of a `HomogNCABP` under `x : Fin n → R`. -/
def evalPoint {R : Type*} [Ring R] {n d W : Nat}
    (A : HomogNCABP R n d W) (x : Fin n → R) : R :=
  dotVec (A.statePoint x d le_rfl) A.acceptVec

/-- Evaluating `A.evalFormal` at `x : Fin n → R` equals `A.evalPoint x`. -/
@[simp]
theorem evalNCPolyAlg_evalFormal {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (x : Fin n → R) :
    evalNCPolyAlg x A.evalFormal = A.evalPoint x := by
  have hstate : ∀ (t : Nat) (ht : t ≤ d) (v : Fin W),
      evalNCPolyAlg x (A.stateFormal t ht v) = A.statePoint x t ht v := by
    intro t
    induction t with
    | zero =>
      intro ht v
      simp [stateFormal, statePoint]
    | succ t ih =>
      intro ht v
      simp only [stateFormal, statePoint, map_sum, map_mul, evalNCPolyAlg_ncC,
        evalNCPolyAlg_ncX, Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih]
  simp only [evalFormal, evalPoint, dotVec, map_sum, map_mul, evalNCPolyAlg_ncC,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact Finset.sum_congr rfl fun v _ => congrArg (· * A.acceptVec v) (hstate d le_rfl v)

/-- Every monomial in the support of `A.stateFormal t ht v` has exact length `t`. -/
theorem coeff_stateFormal_eq_zero_of_length_ne {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) :
    ∀ (t : Nat) (ht : t ≤ d) (v : Fin W) (w : NCMonomial n),
      w.length ≠ t → (A.stateFormal t ht v).coeff w = 0 := by
  intro t
  induction t with
  | zero =>
    intro ht v w hw
    simp only [stateFormal, ncC_eq_single]
    rw [coeff_single_apply]
    split_ifs with heq
    · exfalso; subst heq; simp at hw
    · rfl
  | succ t ih =>
    intro ht v w hw
    simp only [stateFormal]
    rw [coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hmul_sum :
        (∑ u : Fin W, A.stateFormal t (Nat.le_of_succ_le ht) u *
          ncC (A.layerWeight ⟨t, ht⟩ i u v)) * ncX i =
          ∑ u : Fin W, A.stateFormal t (Nat.le_of_succ_le ht) u *
            (ncC (A.layerWeight ⟨t, ht⟩ i u v) * ncX i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
    rw [hmul_sum, coeff_finset_sum]
    apply Finset.sum_eq_zero
    intro u _
    rw [ncC_eq_single, ncX, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    by_cases hlen : ∃ u' : NCMonomial n, w = u' * FreeMonoid.of i
    · rcases hlen with ⟨u', rfl⟩
      have hu'_len : u'.length ≠ t := by
        intro h
        apply hw
        simp [h]
      have huniq : ∀ m' ∈ (A.stateFormal t (Nat.le_of_succ_le ht) u).coeff.support,
          m' * FreeMonoid.of i = u' * FreeMonoid.of i ↔ m' = u' := by
        intro m' _
        exact mul_left_inj (FreeMonoid.of i)
      rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul u' huniq]
      rw [ih (Nat.le_of_succ_le ht) u u' hu'_len, zero_mul]
    · have hne : ∀ d' : NCMonomial n, d' * FreeMonoid.of i ≠ w := by
        intro d' h
        exact hlen ⟨d', h.symm⟩
      exact MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ hne

/-- Monomial coefficient recurrence for `stateFormal`: appending `x_i` applies `stepRow`
for transition matrix `A.layerWeight ⟨t, ht⟩ i`. -/
@[simp]
theorem coeff_stateFormal_mul_of {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (t : Nat) (ht : t < d)
    (w : NCMonomial n) (i : Fin n) (v : Fin W) :
    (A.stateFormal (t + 1) ht v).coeff (w * FreeMonoid.of i) =
      stepRow (A.layerWeight ⟨t, ht⟩ i)
        (fun u => (A.stateFormal t (Nat.le_of_succ_le ht) u).coeff w) v := by
  simp only [stateFormal, stepRow]
  rw [coeff_finset_sum]
  have hsingle : ∀ i' : Fin n, i' ≠ i →
      ((∑ u : Fin W, A.stateFormal t (Nat.le_of_succ_le ht) u *
        ncC (A.layerWeight ⟨t, ht⟩ i' u v)) * ncX i').coeff (w * FreeMonoid.of i) = 0 := by
    intro i' hi'
    rw [ncX]
    apply MonoidAlgebra.coeff_mul_single_of_forall_mul_ne
    intro d' hd'
    have hlast : (d' * FreeMonoid.of i').toList.getLast? =
        (w * FreeMonoid.of i).toList.getLast? := congrArg (fun x => x.toList.getLast?) hd'
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.getLast?_append_of_ne_nil _
      (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at hlast
    exact hi' hlast
  rw [Finset.sum_eq_single i (fun i' _ hi' => hsingle i' hi') (fun h => by simp at h)]
  rw [Finset.sum_mul, coeff_finset_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_assoc, ncC_eq_single, ncX, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  refine MonoidAlgebra.coeff_mul_single_eq_coeff_mul w fun m' _ => ?_
  exact mul_left_inj (FreeMonoid.of i)

/-- Initial coefficient of `A.stateFormal 0` at the empty word `1`. -/
@[simp]
theorem coeff_stateFormal_zero_one {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (ht : 0 ≤ d) (v : Fin W) :
    (A.stateFormal 0 ht v).coeff 1 = A.startVec v := by
  simp [stateFormal, ncC_eq_single]

/-- Every coefficient of `A.evalFormal` is the dot product of `stateFormal d` coefficients
with `acceptVec`. -/
@[simp]
theorem coeff_evalFormal {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (w : NCMonomial n) :
    A.evalFormal.coeff w =
      dotVec (fun v => (A.stateFormal d le_rfl v).coeff w) A.acceptVec := by
  simp only [evalFormal, dotVec]
  rw [coeff_finset_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ncC_eq_single]
  refine MonoidAlgebra.coeff_mul_single_eq_coeff_mul w fun m' _ => ?_
  simp

/-- Every monomial in the support of `A.evalFormal` has exact length `d`. -/
lemma coeff_evalFormal_eq_zero_of_length_ne {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) (w : NCMonomial n) (hw : w.length ≠ d) :
    A.evalFormal.coeff w = 0 := by
  rw [coeff_evalFormal]
  simp only [dotVec]
  apply Finset.sum_eq_zero
  intro v _
  rw [coeff_stateFormal_eq_zero_of_length_ne A d le_rfl v w hw, zero_mul]

/-- A `HomogNCABP` computes the zero formal polynomial iff every length-`d` state vector
is orthogonal to `acceptVec`. -/
theorem evalFormal_eq_zero_iff_state_dot {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) :
    A.evalFormal = 0 ↔
      ∀ w : NCMonomial n, w.length = d →
        dotVec (fun v => (A.stateFormal d le_rfl v).coeff w) A.acceptVec = 0 := by
  constructor
  · intro h w _
    rw [← coeff_evalFormal, h]
    simp
  · intro h
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    change A.evalFormal.coeff w = (0 : NCPoly R n).coeff w
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hlen : w.length = d
    · rw [coeff_evalFormal]
      exact h w hlen
    · exact coeff_evalFormal_eq_zero_of_length_ne A w hlen

/-- Right-pad a degree-`k` homogeneous ABP with `d - k` layers of the homogenizing variable
`x_{pad} = Fin.last n` along the identity matrix, producing a degree-`d` homogeneous ABP over
`Fin (n + 1)`. -/
def rightPad {R : Type*} [Ring R] {n k d W : Nat} (_hk : k ≤ d)
    (A : HomogNCABP R n k W) : HomogNCABP R (n + 1) d W where
  startVec := A.startVec
  layerWeight t i u v :=
    if ht : t.val < k then
      if hi : i.val < n then A.layerWeight ⟨t.val, ht⟩ ⟨i.val, hi⟩ u v else 0
    else
      if i = Fin.last n ∧ u = v then 1 else 0
  acceptVec := A.acceptVec

/-- Direct sum of a family of `m` degree-`d` width-`W` ABPs into a single degree-`d` ABP of
width `m * W`. -/
def directSum {R : Type*} [Ring R] {n d m W : Nat}
    (B : Fin m → HomogNCABP R n d W) : HomogNCABP R n d (m * W) where
  startVec p :=
    let idx : Fin m × Fin W := finProdFinEquiv.symm p
    (B idx.1).startVec idx.2
  layerWeight t i p q :=
    let ip : Fin m × Fin W := finProdFinEquiv.symm p
    let iq : Fin m × Fin W := finProdFinEquiv.symm q
    if ip.1 = iq.1 then (B ip.1).layerWeight t i ip.2 iq.2 else 0
  acceptVec p :=
    let idx : Fin m × Fin W := finProdFinEquiv.symm p
    (B idx.1).acceptVec idx.2

/-- State vector invariance under `directSum`: block `(idx.1, idx.2)` matches `(B idx.1)`. -/
lemma stateFormal_directSum {R : Type*} [CommRing R] {n d m W : Nat}
    (B : Fin m → HomogNCABP R n d W) (t : Nat) (ht : t ≤ d) (p : Fin (m * W)) :
    (directSum B).stateFormal t ht p =
      (B (finProdFinEquiv.symm p).1).stateFormal t ht (finProdFinEquiv.symm p).2 := by
  induction t generalizing p with
  | zero =>
    simp [HomogNCABP.stateFormal, directSum]
  | succ t ih =>
    simp only [HomogNCABP.stateFormal]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    let g : Fin (m * W) → NCPoly R n := fun q =>
      (directSum B).stateFormal t (Nat.le_of_succ_le ht) q *
        ncC ((directSum B).layerWeight ⟨t, ht⟩ i q p)
    change (∑ q : Fin (m * W), g q) = _
    rw [← Fintype.sum_equiv finProdFinEquiv (fun x => g (finProdFinEquiv x)) g (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hzero : ∀ a : Fin m, a ≠ (finProdFinEquiv.symm p).1 →
        (∑ b : Fin W, g (finProdFinEquiv (a, b))) = 0 := by
      intro a ha
      apply Finset.sum_eq_zero
      intro b _
      have hlayer : (directSum B).layerWeight ⟨t, ht⟩ i (finProdFinEquiv (a, b)) p = 0 := by
        simp only [directSum, finProdFinEquiv.symm_apply_apply]
        have ha' : a ≠ p.divNat := ha
        simp [ha']
      dsimp only [g]
      rw [hlayer, map_zero, mul_zero]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm p).1
      (fun a _ ha => hzero a ha) (fun h => by simp at h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [g, ih (Nat.le_of_succ_le ht) (finProdFinEquiv ((finProdFinEquiv.symm p).1, b)),
      finProdFinEquiv.symm_apply_apply]
    change _ * ncC (if (finProdFinEquiv.symm (finProdFinEquiv ((finProdFinEquiv.symm p).1, b))).1 =
        (finProdFinEquiv.symm p).1 then
        (B (finProdFinEquiv.symm (finProdFinEquiv ((finProdFinEquiv.symm p).1, b))).1).layerWeight
          ⟨t, ht⟩ i (finProdFinEquiv.symm (finProdFinEquiv ((finProdFinEquiv.symm p).1, b))).2
          (finProdFinEquiv.symm p).2 else 0) = _
    simp [finProdFinEquiv.symm_apply_apply]

/-- The formal polynomial of a `directSum` equals the sum of the component formal polynomials. -/
@[simp]
theorem evalFormal_directSum {R : Type*} [CommRing R] {n d m W : Nat}
    (B : Fin m → HomogNCABP R n d W) :
    (directSum B).evalFormal = ∑ k : Fin m, (B k).evalFormal := by
  let g : Fin (m * W) → NCPoly R n := fun p =>
    (directSum B).stateFormal d le_rfl p * ncC ((directSum B).acceptVec p)
  change (∑ p : Fin (m * W), g p) = ∑ k : Fin m, (B k).evalFormal
  rw [← Fintype.sum_equiv finProdFinEquiv (fun x => g (finProdFinEquiv x)) g (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [g, stateFormal_directSum, finProdFinEquiv.symm_apply_apply]
  change _ * ncC ((B (finProdFinEquiv.symm (finProdFinEquiv (k, v))).1).acceptVec
    (finProdFinEquiv.symm (finProdFinEquiv (k, v))).2) = _
  simp [finProdFinEquiv.symm_apply_apply]

private lemma stateFormal_cast {R : Type*} [CommRing R] {n d W : Nat}
    (A : HomogNCABP R n d W) {t₁ t₂ : Nat} (heq : t₁ = t₂)
    (h₁ : t₁ ≤ d) (h₂ : t₂ ≤ d) (v : Fin W) :
    A.stateFormal t₁ h₁ v = A.stateFormal t₂ h₂ v := by
  subst heq
  rfl

/-- Formal evaluation of `rightPad`: lifts indeterminates via `Fin.castSucc` and right-multiplies
by `(ncX (Fin.last n)) ^ (d - k)`. -/
theorem evalFormal_rightPad {R : Type*} [CommRing R] {n k d W : Nat}
    (hk : k ≤ d) (A : HomogNCABP R n k W) :
    (A.rightPad hk).evalFormal =
      renameNCPoly Fin.castSucc A.evalFormal * (ncX (Fin.last n)) ^ (d - k) := by
  have hprefix : ∀ (t : Nat) (ht : t ≤ k) (htd : t ≤ d) (v : Fin W),
      (A.rightPad hk).stateFormal t htd v = renameNCPoly Fin.castSucc (A.stateFormal t ht v) := by
    intro t
    induction t with
    | zero =>
      intro ht htd v
      simp [HomogNCABP.stateFormal, rightPad]
    | succ t ih =>
      intro ht htd v
      simp only [HomogNCABP.stateFormal, map_sum, map_mul, renameNCPoly_ncC, renameNCPoly_ncX]
      have hlast_zero :
          (∑ u : Fin W,
            (A.rightPad hk).stateFormal t (Nat.le_of_succ_le htd) u *
              ncC ((A.rightPad hk).layerWeight ⟨t, htd⟩ (Fin.last n) u v)) *
            ncX (Fin.last n) = 0 := by
        have hz : ∀ u : Fin W, (A.rightPad hk).layerWeight ⟨t, htd⟩ (Fin.last n) u v = 0 := by
          intro u
          have htk : t < k := ht
          simp [rightPad, htk]
        simp [hz, ncC]
      rw [Fin.sum_univ_castSucc, hlast_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih (Nat.le_of_succ_le ht) (Nat.le_of_succ_le htd) u]
      have htk : t < k := ht
      simp [rightPad, htk]
  have htail : ∀ (m : Nat) (hm : k + m ≤ d) (v : Fin W),
      (A.rightPad hk).stateFormal (k + m) hm v =
        renameNCPoly Fin.castSucc (A.stateFormal k le_rfl v) * (ncX (Fin.last n)) ^ m := by
    intro m
    induction m with
    | zero =>
      intro hm v
      simpa using hprefix k le_rfl hm v
    | succ m ih =>
      intro hm v
      change (A.rightPad hk).stateFormal ((k + m) + 1) hm v = _
      simp only [HomogNCABP.stateFormal]
      have hnot : ¬ (k + m < k) := by omega
      have hnonlast : ∀ i : Fin n,
          (∑ u : Fin W,
            (A.rightPad hk).stateFormal (k + m) (Nat.le_of_succ_le hm) u *
              ncC ((A.rightPad hk).layerWeight ⟨k + m, hm⟩ (Fin.castSucc i) u v)) *
            ncX (Fin.castSucc i) = 0 := by
        intro i
        have hne : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_ne_last i
        have hz : ∀ u : Fin W,
            (A.rightPad hk).layerWeight ⟨k + m, hm⟩ (Fin.castSucc i) u v = 0 := by
          intro u
          simp [rightPad, hnot, hne]
        simp [hz, ncC]
      rw [Fin.sum_univ_castSucc]
      have hsum0 : (∑ i : Fin n,
          (∑ u : Fin W,
            (A.rightPad hk).stateFormal (k + m) (Nat.le_of_succ_le hm) u *
              ncC ((A.rightPad hk).layerWeight ⟨k + m, hm⟩ (Fin.castSucc i) u v)) *
            ncX (Fin.castSucc i)) = 0 := Finset.sum_eq_zero fun i _ => hnonlast i
      rw [hsum0, zero_add]
      have hdiag : ∀ u : Fin W,
          (A.rightPad hk).layerWeight ⟨k + m, hm⟩ (Fin.last n) u v =
            if u = v then 1 else 0 := by
        intro u
        simp [rightPad, hnot]
      have hstep :
          (∑ u : Fin W,
            (A.rightPad hk).stateFormal (k + m) (Nat.le_of_succ_le hm) u *
              ncC (if u = v then (1 : R) else 0)) =
            (A.rightPad hk).stateFormal (k + m) (Nat.le_of_succ_le hm) v := by
        rw [Finset.sum_eq_single v
          (fun u _ hu => by simp [hu])
          (fun h => by simp at h)]
        simp
      simp_rw [hdiag]
      rw [hstep, ih (Nat.le_of_succ_le hm) v, pow_succ, mul_assoc]
  have hend : ∀ v : Fin W,
      (A.rightPad hk).stateFormal d le_rfl v =
        renameNCPoly Fin.castSucc (A.stateFormal k le_rfl v) * (ncX (Fin.last n)) ^ (d - k) := by
    intro v
    rw [stateFormal_cast (A.rightPad hk) (Nat.add_sub_of_le hk).symm le_rfl (by omega) v]
    exact htail (d - k) (by omega) v
  simp only [HomogNCABP.evalFormal, map_sum, map_mul, renameNCPoly_ncC]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv_acc : (A.rightPad hk).acceptVec v = A.acceptVec v := rfl
  change (A.rightPad hk).stateFormal d le_rfl v * ncC ((A.rightPad hk).acceptVec v) = _
  rw [hv_acc, hend v, mul_assoc, mul_assoc]
  congr 1
  exact (commute_ncC (A.acceptVec v) ((ncX (Fin.last n)) ^ (d - k))).eq.symm

end HomogNCABP

/-! ### 5. Strictly Upper-Triangular Epsilon-ABPs (`EABP`) -/

/-- A strictly upper-triangular epsilon-ABP on `V` vertices (`0` = source, `V - 1` = sink). -/
structure EABP (R : Type*) [Zero R] (n V : Nat) : Type _ where
  -- Constant (epsilon) edge weights `eps u v`, nonzero only for `u < v`.
  eps : Fin V → Fin V → R
  -- Variable `x_i` edge weights `lin i u v`, nonzero only for `u < v`.
  lin : Fin n → Fin V → Fin V → R
  -- Strict upper-triangularity of epsilon edges.
  eps_upper : ∀ u v : Fin V, v.val ≤ u.val → eps u v = 0
  -- Strict upper-triangularity of variable edges.
  lin_upper : ∀ (i : Fin n) (u v : Fin V), v.val ≤ u.val → lin i u v = 0

namespace EABP

/-- Matrix entry predicate for strictly upper-triangular `V × V` matrices over any semiring. -/
def IsStrictUpper {α : Type*} [Zero α] {V : Nat} (M : Matrix (Fin V) (Fin V) α) : Prop :=
  ∀ u v : Fin V, v.val ≤ u.val → M u v = 0

/-- A strictly upper-triangular matrix raised to the `k`-th power vanishes whenever `v < u + k`. -/
lemma pow_eq_zero_of_lt {α : Type*} [Semiring α] {V : Nat} {M : Matrix (Fin V) (Fin V) α}
    (hM : IsStrictUpper M) :
    ∀ (k : Nat) (u v : Fin V), v.val < u.val + k → (M ^ k) u v = 0 := by
  intro k
  induction k with
  | zero =>
    intro u v huv
    have hne : u ≠ v := fun h => by subst h; omega
    simp [hne]
  | succ k ih =>
    intro u v huv
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hwu : w.val < u.val + k
    · rw [ih u w hwu, zero_mul]
    · have hvw : v.val ≤ w.val := by omega
      rw [hM w v hvw, mul_zero]

/-- Any strictly upper-triangular `V × V` matrix satisfies `M ^ V = 0`. -/
theorem pow_size_eq_zero {α : Type*} [Semiring α] {V : Nat} {M : Matrix (Fin V) (Fin V) α}
    (hM : IsStrictUpper M) : M ^ V = 0 := by
  ext u v
  exact pow_eq_zero_of_lt hM V u v (by omega)

/-- Product of an upper-triangular (`u ≤ v`) matrix and a strictly upper-triangular (`u < v`) matrix
is strictly upper-triangular. -/
lemma upper_mul_strictUpper {α : Type*} [Semiring α] {V : Nat}
    {A B : Matrix (Fin V) (Fin V) α}
    (hA : ∀ u v : Fin V, v.val < u.val → A u v = 0)
    (hB : IsStrictUpper B) : IsStrictUpper (A * B) := by
  intro u v huv
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hwu : w.val < u.val
  · rw [hA u w hwu, zero_mul]
  · rw [hB w v (by omega), mul_zero]

/-- Finite Neumann inverse series `∑_{k < V} M^k` of a strictly upper-triangular matrix `M`. -/
def invSeries {α : Type*} [Semiring α] {V : Nat} (M : Matrix (Fin V) (Fin V) α) :
    Matrix (Fin V) (Fin V) α :=
  ∑ k ∈ Finset.range V, M ^ k

/-- Any entry `(invSeries M) u v` vanishes below the diagonal (`v < u`). -/
lemma invSeries_eq_zero_of_lt {α : Type*} [Semiring α] {V : Nat}
    {M : Matrix (Fin V) (Fin V) α} (hM : IsStrictUpper M)
    {u v : Fin V} (huv : v.val < u.val) : invSeries M u v = 0 := by
  simp only [invSeries, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  exact pow_eq_zero_of_lt hM k u v (by omega)

private lemma finset_range_sub_shift {α : Type*} [AddCommGroup α] (f : Nat → α) (N : Nat) :
    (∑ k ∈ Finset.range N, f k) - ∑ k ∈ Finset.range N, f (k + 1) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    calc
      (∑ k ∈ Finset.range N, f k + f N) - (∑ k ∈ Finset.range N, f (k + 1) + f (N + 1))
        = (∑ k ∈ Finset.range N, f k - ∑ k ∈ Finset.range N, f (k + 1)) +
            (f N - f (N + 1)) := by abel
      _ = (f 0 - f N) + (f N - f (N + 1)) := by rw [ih]
      _ = f 0 - f (N + 1) := by abel

/-- Left inverse identity `(1 - M) * invSeries M = 1`. -/
theorem one_sub_mul_invSeries {α : Type*} [Ring α] {V : Nat}
    {M : Matrix (Fin V) (Fin V) α} (hM : IsStrictUpper M) :
    (1 - M) * invSeries M = 1 := by
  rw [invSeries, sub_mul, one_mul, Matrix.mul_sum]
  have hshift :
      ∑ k ∈ Finset.range V, M * M ^ k = ∑ k ∈ Finset.range V, M ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ => (pow_succ' M k).symm
  rw [hshift, finset_range_sub_shift (fun k => M ^ k) V, pow_zero, pow_size_eq_zero hM, sub_zero]

/-- Right inverse identity `invSeries M * (1 - M) = 1`. -/
theorem invSeries_mul_one_sub {α : Type*} [Ring α] {V : Nat}
    {M : Matrix (Fin V) (Fin V) α} (hM : IsStrictUpper M) :
    invSeries M * (1 - M) = 1 := by
  rw [invSeries, mul_sub, mul_one, Matrix.sum_mul]
  have hshift :
      ∑ k ∈ Finset.range V, M ^ k * M = ∑ k ∈ Finset.range V, M ^ (k + 1) :=
    Finset.sum_congr rfl fun k _ => (pow_succ M k).symm
  rw [hshift, finset_range_sub_shift (fun k => M ^ k) V, pow_zero, pow_size_eq_zero hM, sub_zero]

/-- Uniqueness of solutions to `(1 - M) * S = 1`: `S = invSeries M`. -/
theorem eq_invSeries_of_one_sub_mul {α : Type*} [Ring α] {V : Nat}
    {M S : Matrix (Fin V) (Fin V) α} (hM : IsStrictUpper M)
    (hS : (1 - M) * S = 1) : S = invSeries M := by
  calc
    S = 1 * S := (one_mul S).symm
    _ = (invSeries M * (1 - M)) * S := by rw [invSeries_mul_one_sub hM]
    _ = invSeries M * ((1 - M) * S) := Matrix.mul_assoc _ _ _
    _ = invSeries M * 1 := by rw [hS]
    _ = invSeries M := Matrix.mul_one _

/-- Any `S = invSeries M` satisfies the diagonal identity `S u u = 1`. -/
lemma invSeries_diag {α : Type*} [Ring α] {V : Nat}
    {M : Matrix (Fin V) (Fin V) α} (hM : IsStrictUpper M) (u : Fin V) :
    invSeries M u u = 1 := by
  have h := congrFun (congrFun (one_sub_mul_invSeries hM) u) u
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
  simp only [↓reduceIte] at h
  have hz : ∑ w : Fin V, M u w * invSeries M w u = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    by_cases hwu : w.val ≤ u.val
    · rw [hM u w hwu, zero_mul]
    · rw [invSeries_eq_zero_of_lt hM (by omega), mul_zero]
  simpa [hz] using h

/-- Sufficient entrywise recurrence implying `(1 - M) * S = 1` for strictly upper-triangular `M`. -/
lemma one_sub_mul_eq_one_of_recurrence {α : Type*} [Ring α] {V : Nat}
    {M : Matrix (Fin V) (Fin V) α} (hM : IsStrictUpper M) (S : Matrix (Fin V) (Fin V) α)
    (hdiag : ∀ u : Fin V, S u u = 1)
    (hbelow : ∀ u v : Fin V, v.val < u.val → S u v = 0)
    (hstep : ∀ u v : Fin V, u.val < v.val → S u v = ∑ w : Fin V, M u w * S w v) :
    (1 - M) * S = 1 := by
  ext u v
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy u.val v.val with huv | huv | huv
  · have hne : u ≠ v := Fin.ne_of_val_ne (Nat.ne_of_lt huv)
    simp only [hne, ↓reduceIte]
    rw [hstep u v huv, sub_self]
  · have hueqv : u = v := Fin.ext huv
    subst hueqv
    have hzero : ∑ w : Fin V, M u w * S w u = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      by_cases hwu : w.val ≤ u.val
      · rw [hM u w hwu, zero_mul]
      · rw [hbelow w u (by omega), mul_zero]
    simp only [↓reduceIte, hdiag u, hzero, sub_zero]
  · have hne : u ≠ v := Fin.ne_of_val_ne (Nat.ne_of_gt huv)
    simp only [hne, ↓reduceIte, hbelow u v huv, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hwu : w.val ≤ u.val
    · rw [hM u w hwu, zero_mul]
    · rw [hbelow w v (by omega), mul_zero]

/-- Non-commutative polynomial edge matrix `M_0 + ∑_i M_i x_i` of an `EABP`. -/
noncomputable def matPoly {R : Type*} [CommRing R] {n V : Nat} (E : EABP R n V) :
    Matrix (Fin V) (Fin V) (NCPoly R n) :=
  Matrix.of fun u v => ncC (E.eps u v) + ∑ i : Fin n, ncC (E.lin i u v) * ncX i

/-- `E.matPoly` is strictly upper-triangular. -/
lemma matPoly_strictUpper {R : Type*} [CommRing R] {n V : Nat} (E : EABP R n V) :
    IsStrictUpper E.matPoly := by
  intro u v huv
  simp only [matPoly, Matrix.of_apply, E.eps_upper u v huv, map_zero, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  simp [E.lin_upper i u v huv]

/-- Formal non-commutative polynomial computed by an `EABP` from source `0` to sink `V - 1`. -/
noncomputable def evalFormal {R : Type*} [CommRing R] {n V : Nat} (E : EABP R n V)
    (hV : 2 ≤ V) : NCPoly R n :=
  invSeries E.matPoly ⟨0, by omega⟩ ⟨V - 1, by omega⟩

/-- Constant epsilon-matrix `eps` over `R`. -/
def epsMat {R : Type*} [Zero R] {n V : Nat} (E : EABP R n V) : Matrix (Fin V) (Fin V) R :=
  Matrix.of E.eps

/-- `E.epsMat` is strictly upper-triangular. -/
lemma epsMat_strictUpper {R : Type*} [Zero R] {n V : Nat} (E : EABP R n V) :
    IsStrictUpper E.epsMat :=
  E.eps_upper

/-- Compile an `EABP` on `V ≥ 2` vertices into its degree-`k` homogeneous ABP slice of width `V`. -/
def toHomogSlice {R : Type*} [Ring R] {n V : Nat} (E : EABP R n V) (hV : 2 ≤ V)
    (k : Nat) : HomogNCABP R n k V :=
  let C0 : Matrix (Fin V) (Fin V) R := invSeries E.epsMat
  { startVec := fun q => if q.val = 0 then (1 : R) else 0
    layerWeight := fun _ i u v => (C0 * Matrix.of (E.lin i)) u v
    acceptVec := fun q => C0 q ⟨V - 1, by omega⟩ }

/-- The homogeneous degree-`k` slice polynomials of `E` sum over `k < V` to `E.evalFormal hV`. -/
theorem evalFormal_toHomogSlice_sum {R : Type*} [CommRing R] {n V : Nat}
    (E : EABP R n V) (hV : 2 ≤ V) :
    (∑ k ∈ Finset.range V, (E.toHomogSlice hV k).evalFormal) = E.evalFormal hV := by
  let C0 : Matrix (Fin V) (Fin V) R := invSeries E.epsMat
  let Tpoly : Matrix (Fin V) (Fin V) (NCPoly R n) :=
    Matrix.of fun u v => ∑ i : Fin n, ncC ((C0 * Matrix.of (E.lin i)) u v) * ncX i
  let linPoly : Matrix (Fin V) (Fin V) (NCPoly R n) :=
    Matrix.of fun u v => ∑ i : Fin n, ncC (E.lin i u v) * ncX i
  have hT_eq : Tpoly = C0.map ncC * linPoly := by
    apply Matrix.ext
    intro u v
    simp only [Tpoly, linPoly, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    calc
      ∑ i : Fin n, ncC (∑ k : Fin V, C0 u k * E.lin i k v) * ncX i
        = ∑ i : Fin n, ∑ k : Fin V, ncC (C0 u k * E.lin i k v) * ncX i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul]
      _ = ∑ k : Fin V, ∑ i : Fin n, ncC (C0 u k * E.lin i k v) * ncX i := Finset.sum_comm
      _ = ∑ k : Fin V, ncC (C0 u k) * ∑ i : Fin n, ncC (E.lin i k v) * ncX i := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc, ← map_mul]
  have hT_upper : IsStrictUpper Tpoly := by
    intro u v huv
    simp only [Tpoly, Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hmul_upper : IsStrictUpper (C0 * Matrix.of (E.lin i)) :=
      upper_mul_strictUpper (fun a b hab => invSeries_eq_zero_of_lt E.epsMat_strictUpper hab)
        (E.lin_upper i)
    simp [hmul_upper u v huv]
  have hmat_split : E.matPoly = E.epsMat.map ncC + linPoly := by
    ext u v
    rfl
  have hC0_inv : (1 - E.epsMat.map (ncC (n := n))) * C0.map (ncC (n := n)) = 1 := by
    have h1 : (1 - E.epsMat) * C0 = 1 := one_sub_mul_invSeries E.epsMat_strictUpper
    have h2 := congrArg (fun M : Matrix (Fin V) (Fin V) R => M.map (ncC (n := n))) h1
    simpa [Matrix.map_mul, Matrix.map_sub, Matrix.map_one] using h2
  have hprod_inv : (1 - E.matPoly) * (invSeries Tpoly * C0.map ncC) = 1 := by
    have hfactor : 1 - E.matPoly = (1 - E.epsMat.map ncC) * (1 - Tpoly) := by
      rw [hmat_split, mul_sub, mul_one, hT_eq]
      calc
        1 - (E.epsMat.map ncC + linPoly) = (1 - E.epsMat.map ncC) - linPoly := by abel
        _ = (1 - E.epsMat.map ncC) - ((1 - E.epsMat.map ncC) * C0.map ncC) * linPoly := by
            rw [hC0_inv, one_mul]
        _ = (1 - E.epsMat.map ncC) - (1 - E.epsMat.map ncC) * (C0.map ncC * linPoly) := by
            rw [Matrix.mul_assoc]
    rw [hfactor, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Tpoly) (invSeries Tpoly) _,
      one_sub_mul_invSeries hT_upper, one_mul, hC0_inv]
  have hseries : invSeries E.matPoly = invSeries Tpoly * C0.map ncC :=
    (eq_invSeries_of_one_sub_mul E.matPoly_strictUpper hprod_inv).symm
  have hstate : ∀ (k t : Nat) (ht : t ≤ k) (v : Fin V),
      (E.toHomogSlice hV k).stateFormal t ht v = (Tpoly ^ t) ⟨0, by omega⟩ v := by
    intro k t
    induction t with
    | zero =>
      intro ht v
      simp only [HomogNCABP.stateFormal, toHomogSlice, pow_zero, Matrix.one_apply]
      by_cases hv0 : v.val = 0
      · have hv_eq : (⟨0, by omega⟩ : Fin V) = v := Fin.ext hv0.symm
        simp [hv0, hv_eq]
      · have hv_ne : (⟨0, by omega⟩ : Fin V) ≠ v := fun h => hv0 (congrArg Fin.val h.symm)
        simp [hv0, hv_ne]
    | succ t ih =>
      intro ht v
      rw [pow_succ, Matrix.mul_apply]
      change ∑ i : Fin n, (∑ u : Fin V, (E.toHomogSlice hV k).stateFormal t
          (Nat.le_of_succ_le ht) u * ncC ((C0 * Matrix.of (E.lin i)) u v)) * ncX i = _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [Tpoly, Matrix.of_apply]
      rw [ih (Nat.le_of_succ_le ht) u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc]
  have heval_k : ∀ k : Nat,
      (E.toHomogSlice hV k).evalFormal =
        (Tpoly ^ k * C0.map (ncC (n := n))) ⟨0, by omega⟩ ⟨V - 1, by omega⟩ := by
    intro k
    simp only [HomogNCABP.evalFormal, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hstate k k le_rfl v]
    rfl
  simp_rw [heval_k]
  rw [← Matrix.sum_apply, ← Matrix.sum_mul]
  have hinv_def : invSeries Tpoly = ∑ k ∈ Finset.range V, Tpoly ^ k := rfl
  rw [← hinv_def, ← hseries]
  rfl

end EABP

/-! ### 6. Compilation of `NCFormula` to `EABP`, Slices, and `HomogNCABP` -/

/-- Exact vertex count of the compiled strictly upper-triangular `EABP` for `F : NCFormula R n`. -/
def ncFormulaVerts {R : Type*} {n : Nat} : NCFormula R n → Nat
  | .const _ => 2
  | .var _ => 2
  | .add f g => 1 + ncFormulaVerts f + ncFormulaVerts g + 1
  | .neg f => ncFormulaVerts f
  | .mul f g => ncFormulaVerts f + ncFormulaVerts g

/-- Every compiled `EABP` has at least `2` vertices. -/
lemma two_le_ncFormulaVerts {R : Type*} {n : Nat} (F : NCFormula R n) : 2 ≤ ncFormulaVerts F := by
  induction F with
  | const _ | var _ => simp [ncFormulaVerts]
  | add _ _ _ _ => simp [ncFormulaVerts]; omega
  | neg _ ih => exact ih
  | mul _ _ _ _ => simp [ncFormulaVerts]; omega

/-- Syntactic degree is strictly smaller than `ncFormulaVerts F`. -/
lemma synDeg_lt_ncFormulaVerts {R : Type*} {n : Nat} (F : NCFormula R n) :
    F.synDeg < ncFormulaVerts F := by
  induction F with
  | const _ => simp [NCFormula.synDeg, ncFormulaVerts]
  | var _ => simp [NCFormula.synDeg, ncFormulaVerts]
  | add f g ihf ihg => simp [NCFormula.synDeg, ncFormulaVerts]; omega
  | neg f ih => simp [NCFormula.synDeg, ncFormulaVerts]; exact ih
  | mul f g ihf ihg => simp [NCFormula.synDeg, ncFormulaVerts]; omega

/-- Linear upper bound `ncFormulaVerts F ≤ 2 * F.size`. -/
lemma ncFormulaVerts_le_two_mul_size {R : Type*} {n : Nat} (F : NCFormula R n) :
    ncFormulaVerts F ≤ 2 * F.size := by
  induction F with
  | const _ | var _ => simp [ncFormulaVerts, NCFormula.size]
  | add f g ihf ihg => simp [ncFormulaVerts, NCFormula.size]; omega
  | neg f ih => simp [ncFormulaVerts, NCFormula.size]; omega
  | mul f g ihf ihg => simp [ncFormulaVerts, NCFormula.size]; omega

private def eabpConst {R : Type*} [Ring R] (n : Nat) (c : R) : EABP R n 2 where
  eps u v := if u.val = 0 ∧ v.val = 1 then c else 0
  lin _ _ _ := 0
  eps_upper u v huv := by split_ifs <;> simp_all
  lin_upper _ _ _ _ := rfl

private def eabpVar {R : Type*} [Ring R] (n : Nat) (i : Fin n) : EABP R n 2 where
  eps _ _ := 0
  lin j u v := if j = i ∧ u.val = 0 ∧ v.val = 1 then 1 else 0
  eps_upper _ _ _ := rfl
  lin_upper j u v huv := by split_ifs <;> simp_all

private def eabpNeg {R : Type*} [Ring R] {n V : Nat} (E : EABP R n V) : EABP R n V where
  eps u v := if u.val = 0 then -E.eps u v else E.eps u v
  lin i u v := if u.val = 0 then -E.lin i u v else E.lin i u v
  eps_upper u v huv := by split_ifs <;> simp [E.eps_upper u v huv]
  lin_upper i u v huv := by split_ifs <;> simp [E.lin_upper i u v huv]

private def toMulBlock {Vf Vg : Nat} (u : Fin (Vf + Vg)) : Fin Vf ⊕ Fin Vg :=
  if hu : u.val < Vf then .inl ⟨u.val, hu⟩ else .inr ⟨u.val - Vf, by omega⟩

@[simp]
private lemma toMulBlock_inl {Vf Vg : Nat} (a : Fin Vf) :
    toMulBlock (⟨a.val, by omega⟩ : Fin (Vf + Vg)) = .inl a := by
  simp [toMulBlock, a.isLt]

@[simp]
private lemma toMulBlock_inr {Vf Vg : Nat} (b : Fin Vg) :
    toMulBlock (⟨Vf + b.val, by omega⟩ : Fin (Vf + Vg)) = .inr b := by
  simp only [toMulBlock]
  have h : ¬ (Vf + b.val < Vf) := by omega
  simp [h]

private lemma toMulBlock_val_inl {Vf Vg : Nat} {u : Fin (Vf + Vg)} {a : Fin Vf}
    (h : toMulBlock u = .inl a) : u.val = a.val := by
  unfold toMulBlock at h
  split_ifs at h
  simp only [Sum.inl.injEq] at h
  subst h; rfl

private lemma toMulBlock_val_inr {Vf Vg : Nat} {u : Fin (Vf + Vg)} {b : Fin Vg}
    (h : toMulBlock u = .inr b) : u.val = Vf + b.val := by
  unfold toMulBlock at h
  split_ifs at h with hu
  simp only [Sum.inr.injEq] at h
  subst h; simp; omega

private def eabpMulEps {R : Type*} [Ring R] {n Vf Vg : Nat}
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) (u v : Fin (Vf + Vg)) : R :=
  match toMulBlock u, toMulBlock v with
  | .inl a, .inl a' => Ef.eps a a'
  | .inl a, .inr b => if a.val = Vf - 1 ∧ b.val = 0 then 1 else 0
  | .inr _, .inl _ => 0
  | .inr b, .inr b' => Eg.eps b b'

private def eabpMulLin {R : Type*} [Ring R] {n Vf Vg : Nat}
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) (i : Fin n) (u v : Fin (Vf + Vg)) : R :=
  match toMulBlock u, toMulBlock v with
  | .inl a, .inl a' => Ef.lin i a a'
  | .inr b, .inr b' => Eg.lin i b b'
  | _, _ => 0

private def eabpMul {R : Type*} [Ring R] {n Vf Vg : Nat} (_hVf : 2 ≤ Vf) (_hVg : 2 ≤ Vg)
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) : EABP R n (Vf + Vg) where
  eps := eabpMulEps Ef Eg
  lin := eabpMulLin Ef Eg
  eps_upper u v huv := by
    simp only [eabpMulEps]
    cases hu : toMulBlock u with
    | inl a =>
      have hau := toMulBlock_val_inl hu
      cases hv : toMulBlock v with
      | inl a' =>
        have ha'v := toMulBlock_val_inl hv
        exact Ef.eps_upper a a' (by omega)
      | inr b =>
        have hbv := toMulBlock_val_inr hv
        exfalso; omega
    | inr b =>
      have hbu := toMulBlock_val_inr hu
      cases hv : toMulBlock v with
      | inl a' => rfl
      | inr b' =>
        have hb'v := toMulBlock_val_inr hv
        exact Eg.eps_upper b b' (by omega)
  lin_upper i u v huv := by
    simp only [eabpMulLin]
    cases hu : toMulBlock u with
    | inl a =>
      have hau := toMulBlock_val_inl hu
      cases hv : toMulBlock v with
      | inl a' =>
        have ha'v := toMulBlock_val_inl hv
        exact Ef.lin_upper i a a' (by omega)
      | inr b => rfl
    | inr b =>
      have hbu := toMulBlock_val_inr hu
      cases hv : toMulBlock v with
      | inl a' => rfl
      | inr b' =>
        have hb'v := toMulBlock_val_inr hv
        exact Eg.lin_upper i b b' (by omega)

private inductive AddBlock (Vf Vg : Nat) : Type
  | src : AddBlock Vf Vg
  | inA (a : Fin Vf) : AddBlock Vf Vg
  | inB (b : Fin Vg) : AddBlock Vf Vg
  | snk : AddBlock Vf Vg

private def toAddBlock {Vf Vg : Nat} (u : Fin (1 + Vf + Vg + 1)) : AddBlock Vf Vg :=
  if _ : u.val = 0 then .src
  else if hA : u.val < 1 + Vf then .inA ⟨u.val - 1, by omega⟩
  else if hB : u.val < 1 + Vf + Vg then .inB ⟨u.val - (1 + Vf), by omega⟩
  else .snk

@[simp]
private lemma toAddBlock_src {Vf Vg : Nat} :
    toAddBlock (⟨0, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .src := by
  simp [toAddBlock]

@[simp]
private lemma toAddBlock_zero {Vf Vg : Nat} :
    toAddBlock (0 : Fin (1 + Vf + Vg + 1)) = .src :=
  toAddBlock_src

@[simp]
private lemma toAddBlock_inA {Vf Vg : Nat} (a : Fin Vf) :
    toAddBlock (⟨1 + a.val, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .inA a := by
  have ha : a.val < Vf := a.isLt
  unfold toAddBlock
  dsimp only
  split_ifs with h0 hA hB
  · exfalso; omega
  · congr 1; exact Fin.ext (by simp)
  · exfalso; omega
  · exfalso; omega

@[simp]
private lemma toAddBlock_inB {Vf Vg : Nat} (b : Fin Vg) :
    toAddBlock (⟨1 + Vf + b.val, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .inB b := by
  have hb : b.val < Vg := b.isLt
  unfold toAddBlock
  dsimp only
  split_ifs with h0 hA hB
  · exfalso; omega
  · exfalso; omega
  · congr 1; exact Fin.ext (by simp)
  · exfalso; omega

@[simp]
private lemma toAddBlock_snk {Vf Vg : Nat} :
    toAddBlock (⟨1 + Vf + Vg, by omega⟩ : Fin (1 + Vf + Vg + 1)) = .snk := by
  unfold toAddBlock
  dsimp only
  split_ifs with h0 hA hB
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · rfl

private lemma toAddBlock_cases {Vf Vg : Nat} (u : Fin (1 + Vf + Vg + 1)) :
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

private def eabpAddEps {R : Type*} [Ring R] {n Vf Vg : Nat}
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) (u v : Fin (1 + Vf + Vg + 1)) : R :=
  match toAddBlock u, toAddBlock v with
  | .src, .inA a => if a.val = 0 then 1 else 0
  | .src, .inB b => if b.val = 0 then 1 else 0
  | .inA a, .inA a' => Ef.eps a a'
  | .inA a, .snk => if a.val = Vf - 1 then 1 else 0
  | .inB b, .inB b' => Eg.eps b b'
  | .inB b, .snk => if b.val = Vg - 1 then 1 else 0
  | _, _ => 0

private def eabpAddLin {R : Type*} [Ring R] {n Vf Vg : Nat}
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) (i : Fin n) (u v : Fin (1 + Vf + Vg + 1)) : R :=
  match toAddBlock u, toAddBlock v with
  | .inA a, .inA a' => Ef.lin i a a'
  | .inB b, .inB b' => Eg.lin i b b'
  | _, _ => 0

private def eabpAdd {R : Type*} [Ring R] {n Vf Vg : Nat} (_hVf : 2 ≤ Vf) (_hVg : 2 ≤ Vg)
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) : EABP R n (1 + Vf + Vg + 1) where
  eps := eabpAddEps Ef Eg
  lin := eabpAddLin Ef Eg
  eps_upper u v huv := by
    simp only [eabpAddEps]
    rcases toAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl <;>
    rcases toAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl <;>
    simp only [toAddBlock_src, toAddBlock_inA, toAddBlock_inB, toAddBlock_snk] <;>
    (try dsimp only at huv) <;>
    first
    | rfl
    | exact Ef.eps_upper _ _ (by omega)
    | exact Eg.eps_upper _ _ (by omega)
    | (exfalso; omega)
  lin_upper i u v huv := by
    simp only [eabpAddLin]
    rcases toAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl <;>
    rcases toAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl <;>
    simp only [toAddBlock_src, toAddBlock_inA, toAddBlock_inB, toAddBlock_snk] <;>
    (try dsimp only at huv) <;>
    first
    | rfl
    | exact Ef.lin_upper i _ _ (by omega)
    | exact Eg.lin_upper i _ _ (by omega)

/-- Compile any non-commutative formula `F : NCFormula R n` into a strictly upper-triangular
epsilon-ABP of size `ncFormulaVerts F ≤ 2 * F.size`. -/
def ncFormulaToEABP {R : Type*} [Ring R] {n : Nat} :
    (F : NCFormula R n) → EABP R n (ncFormulaVerts F)
  | .const c => eabpConst n c
  | .var i => eabpVar n i
  | .neg f => eabpNeg (ncFormulaToEABP f)
  | .mul f g =>
    eabpMul (two_le_ncFormulaVerts f) (two_le_ncFormulaVerts g)
      (ncFormulaToEABP f) (ncFormulaToEABP g)
  | .add f g =>
    eabpAdd (two_le_ncFormulaVerts f) (two_le_ncFormulaVerts g)
      (ncFormulaToEABP f) (ncFormulaToEABP g)

private lemma eabpConst_evalFormal {R : Type*} [CommRing R] (n : Nat) (c : R) :
    (eabpConst (R := R) n c).evalFormal (by omega) = ncC c := by
  let E := eabpConst (R := R) n c
  let S : Matrix (Fin 2) (Fin 2) (NCPoly R n) := Matrix.of fun u v =>
    if u = v then 1 else if u.val = 0 ∧ v.val = 1 then ncC c else 0
  have hS : (1 - E.matPoly) * S = 1 := by
    apply EABP.one_sub_mul_eq_one_of_recurrence E.matPoly_strictUpper S
    · intro u; simp [S]
    · intro u v huv
      have hne : u ≠ v := fun h => by subst h; omega
      simp [S, hne]
      omega
    · intro u v huv
      have hu0 : u.val = 0 := by omega
      have hv1 : v.val = 1 := by omega
      have hne : u ≠ v := fun h => by subst h; omega
      have hfin : (∑ w : Fin 2, E.matPoly u w * S w v) =
          E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ * S ⟨0, by omega⟩ ⟨1, by omega⟩ +
          E.matPoly ⟨0, by omega⟩ ⟨1, by omega⟩ * S ⟨1, by omega⟩ ⟨1, by omega⟩ := by
        rw [Fin.sum_univ_two]
        have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
        rw [hu_eq, hv_eq]
        rfl
      rw [hfin]
      have h00 : E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 :=
        E.matPoly_strictUpper _ _ (by simp)
      have h01 : E.matPoly ⟨0, by omega⟩ ⟨1, by omega⟩ = ncC c := by
        simp [E, eabpConst, EABP.matPoly, ncC]
      have hS11 : S ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [S]
      rw [h00, zero_mul, zero_add, h01, hS11, mul_one]
      simp only [S, Matrix.of_apply, hne, ↓reduceIte, hu0, hv1, and_self]
  have hinv := (EABP.eq_invSeries_of_one_sub_mul E.matPoly_strictUpper hS).symm
  show (EABP.invSeries E.matPoly) ⟨0, by omega⟩ ⟨2 - 1, by omega⟩ = ncC c
  rw [hinv]
  simp [S]

private lemma eabpVar_evalFormal {R : Type*} [CommRing R] (n : Nat) (i : Fin n) :
    (eabpVar (R := R) n i).evalFormal (by omega) = (ncX i : NCPoly R n) := by
  let E := eabpVar (R := R) n i
  let S : Matrix (Fin 2) (Fin 2) (NCPoly R n) := Matrix.of fun u v =>
    if u = v then 1 else if u.val = 0 ∧ v.val = 1 then (ncX i : NCPoly R n) else 0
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
      have hfin : (∑ w : Fin 2, E.matPoly u w * S w v) =
          E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ * S ⟨0, by omega⟩ ⟨1, by omega⟩ +
          E.matPoly ⟨0, by omega⟩ ⟨1, by omega⟩ * S ⟨1, by omega⟩ ⟨1, by omega⟩ := by
        rw [Fin.sum_univ_two]
        have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
        have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv1
        rw [hu_eq, hv_eq]
        rfl
      rw [hfin]
      have h00 : E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 :=
        E.matPoly_strictUpper _ _ (by simp)
      have h01 : E.matPoly ⟨0, by omega⟩ ⟨1, by omega⟩ = ncX i := by
        simp only [EABP.matPoly, Matrix.of_apply, E, eabpVar]
        rw [map_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hS11 : S ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by simp [S]
      rw [h00, zero_mul, zero_add, h01, hS11, mul_one]
      simp only [S, Matrix.of_apply, hne, ↓reduceIte, hu0, hv1, and_self]
  have hinv := (EABP.eq_invSeries_of_one_sub_mul E.matPoly_strictUpper hS).symm
  show (EABP.invSeries E.matPoly) ⟨0, by omega⟩ ⟨2 - 1, by omega⟩ = ncX i
  rw [hinv]
  simp [S]

private lemma eabpNeg_evalFormal {R : Type*} [CommRing R] {n V : Nat}
    (E : EABP R n V) (hV : 2 ≤ V) :
    (eabpNeg E).evalFormal hV = -E.evalFormal hV := by
  let D : Matrix (Fin V) (Fin V) (NCPoly R n) :=
    Matrix.diagonal fun u => if u.val = 0 then (-1 : NCPoly R n) else 1
  have hD_sq : D * D = 1 := by
    ext u v
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; by_cases hu0 : u.val = 0 <;> simp [hu0]
    · simp [huv]
  have hconj : (eabpNeg E).matPoly = D * E.matPoly * D := by
    apply Matrix.ext
    intro u v
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, EABP.matPoly, Matrix.of_apply, eabpNeg]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte, mul_neg, mul_one]
      have hz_eps : E.eps u v = 0 := E.eps_upper u v (by omega)
      have hz_lin : ∀ i, E.lin i u v = 0 := fun i => E.lin_upper i u v (by omega)
      by_cases hu0 : u.val = 0 <;> simp [hu0, hz_eps, hz_lin, ncC]
    · simp only [hv0, ↓reduceIte, mul_one]
      by_cases hu0 : u.val = 0
      · simp [hu0, map_neg, Finset.sum_neg_distrib, add_comm]
      · simp [hu0]
  have hS : (1 - (eabpNeg E).matPoly) * (D * EABP.invSeries E.matPoly * D) = 1 := by
    rw [hconj]
    have h1 : 1 - D * E.matPoly * D = D * (1 - E.matPoly) * D := by
      rw [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_assoc, hD_sq]
    rw [h1]
    calc
      (D * (1 - E.matPoly) * D) * (D * EABP.invSeries E.matPoly * D)
        = D * (1 - E.matPoly) * (D * D) * EABP.invSeries E.matPoly * D := by
            simp [Matrix.mul_assoc]
      _ = D * ((1 - E.matPoly) * EABP.invSeries E.matPoly) * D := by
            rw [hD_sq]; simp [Matrix.mul_assoc]
      _ = D * 1 * D := by rw [EABP.one_sub_mul_invSeries E.matPoly_strictUpper]
      _ = 1 := by rw [Matrix.mul_one, hD_sq]
  have hinv := (EABP.eq_invSeries_of_one_sub_mul (eabpNeg E).matPoly_strictUpper hS).symm
  show (EABP.invSeries (eabpNeg E).matPoly) ⟨0, by omega⟩ ⟨V - 1, by omega⟩ =
      -E.evalFormal hV
  rw [hinv]
  simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hlast : (V - 1 : Nat) ≠ 0 := by omega
  simp [hlast, EABP.evalFormal]

private lemma fin_sum_add_split {α : Type*} [AddCommMonoid α] {a b : Nat} (f : Fin (a + b) → α) :
    (∑ w : Fin (a + b), f w) =
      (∑ u : Fin a, f ⟨u.val, by omega⟩) + (∑ v : Fin b, f ⟨a + v.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.castAdd, Fin.castLE, Fin.natAdd]

private lemma toMulBlock_cases {Vf Vg : Nat} (u : Fin (Vf + Vg)) :
    (∃ a : Fin Vf, u = ⟨a.val, by omega⟩) ∨ (∃ b : Fin Vg, u = ⟨Vf + b.val, by omega⟩) := by
  by_cases hu : u.val < Vf
  · exact Or.inl ⟨⟨u.val, hu⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨u.val - Vf, by omega⟩, Fin.ext (by simp; omega)⟩

private noncomputable def eabpMulInv {R : Type*} [CommRing R] {n Vf Vg : Nat}
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg)
    (u v : Fin (Vf + Vg)) : NCPoly R n :=
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  match toMulBlock u, toMulBlock v with
  | .inl a, .inl a' => Sf a a'
  | .inl a, .inr b => Sf a ⟨Vf - 1, by omega⟩ * Sg ⟨0, by omega⟩ b
  | .inr _, .inl _ => 0
  | .inr b, .inr b' => Sg b b'

private lemma eabpMul_evalFormal {R : Type*} [CommRing R] {n Vf Vg : Nat}
    (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg) (Ef : EABP R n Vf) (Eg : EABP R n Vg) :
    (eabpMul hVf hVg Ef Eg).evalFormal (by omega) =
      Ef.evalFormal hVf * Eg.evalFormal hVg := by
  let E := eabpMul hVf hVg Ef Eg
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  let S : Matrix (Fin (Vf + Vg)) (Fin (Vf + Vg)) (NCPoly R n) :=
    Matrix.of (eabpMulInv Ef Eg hVf hVg)
  have hSf_inv := EABP.one_sub_mul_invSeries Ef.matPoly_strictUpper
  have hSg_inv := EABP.one_sub_mul_invSeries Eg.matPoly_strictUpper
  have hSf_rec : ∀ u v : Fin Vf,
      Sf u v = (if u = v then 1 else 0) + ∑ w : Fin Vf, Ef.matPoly u w * Sf w v := by
    intro u v
    have h := congrFun (congrFun hSf_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sf u v - (if u = v then 1 else 0) = _ from
      by rw [← h]; abel)
  have hSg_rec : ∀ u v : Fin Vg,
      Sg u v = (if u = v then 1 else 0) + ∑ w : Fin Vg, Eg.matPoly u w * Sg w v := by
    intro u v
    have h := congrFun (congrFun hSg_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sg u v - (if u = v then 1 else 0) = _ from
      by rw [← h]; abel)
  have hmat_AA : ∀ a w : Fin Vf, E.matPoly ⟨a.val, by omega⟩ ⟨w.val, by omega⟩ = Ef.matPoly a w := by
    intro a w; simp [E, eabpMul, eabpMulEps, eabpMulLin, EABP.matPoly]
  have hmat_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      E.matPoly ⟨a.val, by omega⟩ ⟨Vf + b.val, by omega⟩ =
        if a.val = Vf - 1 ∧ b.val = 0 then 1 else 0 := by
    intro a b
    simp only [E, eabpMul, eabpMulEps, eabpMulLin, EABP.matPoly, Matrix.of_apply,
      toMulBlock_inl, toMulBlock_inr, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      E.matPoly ⟨Vf + b.val, by omega⟩ ⟨a.val, by omega⟩ = 0 := by
    intro b a; simp [E, eabpMul, eabpMulEps, eabpMulLin, EABP.matPoly]
  have hmat_BB : ∀ b w : Fin Vg,
      E.matPoly ⟨Vf + b.val, by omega⟩ ⟨Vf + w.val, by omega⟩ = Eg.matPoly b w := by
    intro b w; simp [E, eabpMul, eabpMulEps, eabpMulLin, EABP.matPoly]
  have hS_AA : ∀ a a' : Fin Vf, S ⟨a.val, by omega⟩ ⟨a'.val, by omega⟩ = Sf a a' := by
    intro a a'; simp [S, eabpMulInv, Sf]
  have hS_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      S ⟨a.val, by omega⟩ ⟨Vf + b.val, by omega⟩ = Sf a ⟨Vf - 1, by omega⟩ * Sg ⟨0, by omega⟩ b := by
    intro a b; simp [S, eabpMulInv, Sf, Sg]
  have hS_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      S ⟨Vf + b.val, by omega⟩ ⟨a.val, by omega⟩ = 0 := by
    intro b a; simp [S, eabpMulInv]
  have hS_BB : ∀ b b' : Fin Vg,
      S ⟨Vf + b.val, by omega⟩ ⟨Vf + b'.val, by omega⟩ = Sg b b' := by
    intro b b'; simp [S, eabpMulInv, Sg]
  have hS_mul : (1 - E.matPoly) * S = 1 := by
    apply EABP.one_sub_mul_eq_one_of_recurrence E.matPoly_strictUpper S
    · intro u
      rcases toMulBlock_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [hS_AA]; exact EABP.invSeries_diag Ef.matPoly_strictUpper a
      · rw [hS_BB]; exact EABP.invSeries_diag Eg.matPoly_strictUpper b
    · intro u v huv
      rcases toMulBlock_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases toMulBlock_cases v with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · rw [hS_AA]; exact EABP.invSeries_eq_zero_of_lt Ef.matPoly_strictUpper (by simp at huv; omega)
      · exfalso; simp at huv; omega
      · exact hS_BA b a'
      · rw [hS_BB]; exact EABP.invSeries_eq_zero_of_lt Eg.matPoly_strictUpper (by simp at huv; omega)
    · intro u v huv
      rw [fin_sum_add_split]
      rcases toMulBlock_cases u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases toMulBlock_cases v with ⟨a', rfl⟩ | ⟨b', rfl⟩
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
          · rw [hmat_AB, hS_BB]
            simp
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
      ⟨Vf + (⟨Vg - 1, by omega⟩ : Fin Vg).val, by omega⟩ := Fin.ext (by simp; omega)
  rw [h0, h1, hS_AB]
  rfl

private lemma fin_sum_four_split {α : Type*} [AddCommMonoid α] {Vf Vg : Nat}
    (f : Fin (1 + Vf + Vg + 1) → α) :
    (∑ w : Fin (1 + Vf + Vg + 1), f w) =
      f ⟨0, by omega⟩ + (∑ u : Fin Vf, f ⟨1 + u.val, by omega⟩) +
        (∑ v : Fin Vg, f ⟨1 + Vf + v.val, by omega⟩) + f ⟨1 + Vf + Vg, by omega⟩ := by
  let f' : Fin (1 + (Vf + Vg) + 1) → α := fun w => f ⟨w.val, by omega⟩
  have heq : (∑ w : Fin (1 + Vf + Vg + 1), f w) = ∑ w : Fin (1 + (Vf + Vg) + 1), f' w := by
    let e : Fin (1 + (Vf + Vg) + 1) ≃ Fin (1 + Vf + Vg + 1) := finCongr (by omega)
    exact (Fintype.sum_equiv e f' f (fun _ => rfl)).symm
  have h1 : (∑ w : Fin (1 + (Vf + Vg) + 1), f' w) =
      (∑ w : Fin (1 + (Vf + Vg)), f' w.castSucc) + f' (Fin.last _) :=
    Fin.sum_univ_castSucc f'
  have h2 : (∑ w : Fin (1 + (Vf + Vg)), f' w.castSucc) =
      f ⟨0, by omega⟩ + ∑ w : Fin (Vf + Vg), f ⟨1 + w.val, by omega⟩ := by
    rw [Fin.sum_univ_add (f := fun w : Fin (1 + (Vf + Vg)) => f' w.castSucc), Fin.sum_univ_one]
    rfl
  have h3 : (∑ w : Fin (Vf + Vg), f ⟨1 + w.val, by omega⟩) =
      (∑ u : Fin Vf, f ⟨1 + u.val, by omega⟩) +
        (∑ v : Fin Vg, f ⟨1 + Vf + v.val, by omega⟩) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_assoc]
  have hlast : f' (Fin.last _) = f ⟨1 + Vf + Vg, by omega⟩ := by
    dsimp only [f', Fin.val_last]
    congr 1
    exact Fin.ext (by simp; omega)
  rw [heq, h1, h2, h3, hlast]
  abel

private noncomputable def eabpAddInv {R : Type*} [CommRing R] {n Vf Vg : Nat}
    (Ef : EABP R n Vf) (Eg : EABP R n Vg) (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg)
    (u v : Fin (1 + Vf + Vg + 1)) : NCPoly R n :=
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  match toAddBlock u, toAddBlock v with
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

private lemma eabpAdd_evalFormal {R : Type*} [CommRing R] {n Vf Vg : Nat}
    (hVf : 2 ≤ Vf) (hVg : 2 ≤ Vg) (Ef : EABP R n Vf) (Eg : EABP R n Vg) :
    (eabpAdd hVf hVg Ef Eg).evalFormal (by omega) =
      Ef.evalFormal hVf + Eg.evalFormal hVg := by
  let E := eabpAdd hVf hVg Ef Eg
  let Sf := EABP.invSeries Ef.matPoly
  let Sg := EABP.invSeries Eg.matPoly
  let S : Matrix (Fin (1 + Vf + Vg + 1)) (Fin (1 + Vf + Vg + 1)) (NCPoly R n) :=
    Matrix.of (eabpAddInv Ef Eg hVf hVg)
  have hSf_inv := EABP.one_sub_mul_invSeries Ef.matPoly_strictUpper
  have hSg_inv := EABP.one_sub_mul_invSeries Eg.matPoly_strictUpper
  have hSf_rec : ∀ u v : Fin Vf,
      Sf u v = (if u = v then 1 else 0) + ∑ w : Fin Vf, Ef.matPoly u w * Sf w v := by
    intro u v
    have h := congrFun (congrFun hSf_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sf u v - (if u = v then 1 else 0) = _ from
      by rw [← h]; abel)
  have hSg_rec : ∀ u v : Fin Vg,
      Sg u v = (if u = v then 1 else 0) + ∑ w : Fin Vg, Eg.matPoly u w * Sg w v := by
    intro u v
    have h := congrFun (congrFun hSg_inv u) v
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply] at h
    exact eq_add_of_sub_eq' (show Sg u v - (if u = v then 1 else 0) = _ from
      by rw [← h]; abel)
  have hmat_00 : E.matPoly ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    simp [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly]
  have hmat_0A : ∀ a : Fin Vf,
      E.matPoly ⟨0, by omega⟩ ⟨1 + a.val, by omega⟩ = if a.val = 0 then 1 else 0 := by
    intro a
    simp only [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly, Matrix.of_apply,
      toAddBlock_src, toAddBlock_inA, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_0B : ∀ b : Fin Vg,
      E.matPoly ⟨0, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = if b.val = 0 then 1 else 0 := by
    intro b
    simp only [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly, Matrix.of_apply,
      toAddBlock_src, toAddBlock_inB, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_0snk : E.matPoly ⟨0, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = 0 := by
    simp [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly]
  have hmat_AA : ∀ a w : Fin Vf,
      E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + w.val, by omega⟩ = Ef.matPoly a w := by
    intro a w
    simp [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly]
  have hmat_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = 0 := by
    intro a b
    simp [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly]
  have hmat_Asnk : ∀ a : Fin Vf,
      E.matPoly ⟨1 + a.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ =
        if a.val = Vf - 1 then 1 else 0 := by
    intro a
    simp only [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly, Matrix.of_apply,
      toAddBlock_inA, toAddBlock_snk, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hmat_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨1 + a.val, by omega⟩ = 0 := by
    intro b a
    simp [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly]
  have hmat_BB : ∀ b w : Fin Vg,
      E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + w.val, by omega⟩ = Eg.matPoly b w := by
    intro b w
    simp [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly]
  have hmat_Bsnk : ∀ b : Fin Vg,
      E.matPoly ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ =
        if b.val = Vg - 1 then 1 else 0 := by
    intro b
    simp only [E, eabpAdd, eabpAddEps, eabpAddLin, EABP.matPoly, Matrix.of_apply,
      toAddBlock_inB, toAddBlock_snk, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    split_ifs <;> simp
  have hS_00 : S ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    simp [S, eabpAddInv]
  have hS_0A : ∀ a : Fin Vf, S ⟨0, by omega⟩ ⟨1 + a.val, by omega⟩ = Sf ⟨0, by omega⟩ a := by
    intro a; simp [S, eabpAddInv, Sf]
  have hS_0B : ∀ b : Fin Vg, S ⟨0, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = Sg ⟨0, by omega⟩ b := by
    intro b; simp [S, eabpAddInv, Sg]
  have hS_0snk : S ⟨0, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ =
      Sf ⟨0, by omega⟩ ⟨Vf - 1, by omega⟩ + Sg ⟨0, by omega⟩ ⟨Vg - 1, by omega⟩ := by
    simp [S, eabpAddInv, Sf, Sg]
  have hS_A0 : ∀ a : Fin Vf, S ⟨1 + a.val, by omega⟩ ⟨0, by omega⟩ = 0 := by
    intro a; simp [S, eabpAddInv]
  have hS_AA : ∀ a a' : Fin Vf, S ⟨1 + a.val, by omega⟩ ⟨1 + a'.val, by omega⟩ = Sf a a' := by
    intro a a'; simp [S, eabpAddInv, Sf]
  have hS_AB : ∀ (a : Fin Vf) (b : Fin Vg),
      S ⟨1 + a.val, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = 0 := by
    intro a b; simp [S, eabpAddInv]
  have hS_Asnk : ∀ a : Fin Vf,
      S ⟨1 + a.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = Sf a ⟨Vf - 1, by omega⟩ := by
    intro a; simp [S, eabpAddInv, Sf]
  have hS_B0 : ∀ b : Fin Vg, S ⟨1 + Vf + b.val, by omega⟩ ⟨0, by omega⟩ = 0 := by
    intro b; simp [S, eabpAddInv]
  have hS_BA : ∀ (b : Fin Vg) (a : Fin Vf),
      S ⟨1 + Vf + b.val, by omega⟩ ⟨1 + a.val, by omega⟩ = 0 := by
    intro b a; simp [S, eabpAddInv]
  have hS_BB : ∀ b b' : Fin Vg,
      S ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + b'.val, by omega⟩ = Sg b b' := by
    intro b b'; simp [S, eabpAddInv, Sg]
  have hS_Bsnk : ∀ b : Fin Vg,
      S ⟨1 + Vf + b.val, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = Sg b ⟨Vg - 1, by omega⟩ := by
    intro b; simp [S, eabpAddInv, Sg]
  have hS_snk0 : S ⟨1 + Vf + Vg, by omega⟩ ⟨0, by omega⟩ = 0 := by
    simp [S, eabpAddInv]
  have hS_snkA : ∀ a : Fin Vf, S ⟨1 + Vf + Vg, by omega⟩ ⟨1 + a.val, by omega⟩ = 0 := by
    intro a; simp [S, eabpAddInv]
  have hS_snkB : ∀ b : Fin Vg, S ⟨1 + Vf + Vg, by omega⟩ ⟨1 + Vf + b.val, by omega⟩ = 0 := by
    intro b; simp [S, eabpAddInv]
  have hS_snksnk : S ⟨1 + Vf + Vg, by omega⟩ ⟨1 + Vf + Vg, by omega⟩ = 1 := by
    simp [S, eabpAddInv]
  have hS_mul : (1 - E.matPoly) * S = 1 := by
    apply EABP.one_sub_mul_eq_one_of_recurrence E.matPoly_strictUpper S
    · intro u
      rcases toAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
      · exact hS_00
      · rw [hS_AA]; exact EABP.invSeries_diag Ef.matPoly_strictUpper a
      · rw [hS_BB]; exact EABP.invSeries_diag Eg.matPoly_strictUpper b
      · exact hS_snksnk
    · intro u v huv
      rcases toAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl <;>
      rcases toAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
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
      rw [fin_sum_four_split]
      rcases toAddBlock_cases u with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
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
            S ⟨1 + Vf + b.val, by omega⟩ v) =
            S ⟨1 + Vf + 0, by omega⟩ v := by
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
        rcases toAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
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
        rcases toAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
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
        rcases toAddBlock_cases v with rfl | ⟨a', rfl⟩ | ⟨b', rfl⟩ | rfl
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

/-- Formal semantics correctness of `ncFormulaToEABP`: the compiled epsilon-ABP computes `F.evalFormal`. -/
theorem evalFormal_ncFormulaToEABP {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) :
    (ncFormulaToEABP F).evalFormal (two_le_ncFormulaVerts F) = F.evalFormal := by
  induction F with
  | const c => exact eabpConst_evalFormal n c
  | var i => exact eabpVar_evalFormal n i
  | neg f ih =>
    exact (eabpNeg_evalFormal (ncFormulaToEABP f) (two_le_ncFormulaVerts f)).trans
      (by rw [ih]; rfl)
  | mul f g ihf ihg =>
    exact (eabpMul_evalFormal (two_le_ncFormulaVerts f) (two_le_ncFormulaVerts g)
      (ncFormulaToEABP f) (ncFormulaToEABP g)).trans (by rw [ihf, ihg]; rfl)
  | add f g ihf ihg =>
    exact (eabpAdd_evalFormal (two_le_ncFormulaVerts f) (two_le_ncFormulaVerts g)
      (ncFormulaToEABP f) (ncFormulaToEABP g)).trans (by rw [ihf, ihg]; rfl)

/-- Compile `F : NCFormula R n` into its homogeneous degree-`k` slice `HomogNCABP`. -/
def ncFormulaToHomogSlice {R : Type*} [Ring R] {n : Nat} (F : NCFormula R n) (k : Nat) :
    HomogNCABP R n k (ncFormulaVerts F) :=
  (ncFormulaToEABP F).toHomogSlice (two_le_ncFormulaVerts F) k

private lemma coeff_ncFormulaToHomogSlice_eq {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) (k : Nat) (hk : k < ncFormulaVerts F)
    (w : NCMonomial n) (hw : w.length = k) :
    (ncFormulaToHomogSlice F k).evalFormal.coeff w = F.evalFormal.coeff w := by
  have hsum := (ncFormulaToEABP F).evalFormal_toHomogSlice_sum (two_le_ncFormulaVerts F)
  rw [evalFormal_ncFormulaToEABP F] at hsum
  have hsum' : (∑ j ∈ Finset.range (ncFormulaVerts F), (ncFormulaToHomogSlice F j).evalFormal) =
      F.evalFormal := hsum
  rw [← hsum', coeff_finset_sum]
  symm
  rw [Finset.sum_eq_single k]
  · intro j _ hjk
    exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ncFormulaToHomogSlice F j) w
      (by rw [hw]; exact Ne.symm hjk)
  · intro hk_not
    exfalso
    exact hk_not (Finset.mem_range.mpr hk)

/-- Any homogeneous slice strictly above `F.synDeg` computes the zero formal polynomial. -/
theorem evalFormal_ncFormulaToHomogSlice_eq_zero_of_gt {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) (k : Nat) (hk1 : F.synDeg < k) (hk2 : k < ncFormulaVerts F) :
    (ncFormulaToHomogSlice F k).evalFormal = 0 := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro w
  change (ncFormulaToHomogSlice F k).evalFormal.coeff w = (0 : NCPoly R n).coeff w
  simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hw : w.length = k
  · rw [coeff_ncFormulaToHomogSlice_eq F k hk2 w hw]
    exact NCFormula.coeff_evalFormal_eq_zero_of_synDeg_lt F w (by omega)
  · exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ncFormulaToHomogSlice F k) w hw

/-- Summing homogeneous slices up to `F.synDeg` yields `F.evalFormal`. -/
theorem evalFormal_ncFormulaToHomogSlice_sum {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) :
    (∑ k ∈ Finset.range (F.synDeg + 1), (ncFormulaToHomogSlice F k).evalFormal) =
      F.evalFormal := by
  have hV := (ncFormulaToEABP F).evalFormal_toHomogSlice_sum (two_le_ncFormulaVerts F)
  rw [evalFormal_ncFormulaToEABP F] at hV
  have hV' : (∑ k ∈ Finset.range (ncFormulaVerts F), (ncFormulaToHomogSlice F k).evalFormal) =
      F.evalFormal := hV
  have hlt : F.synDeg + 1 ≤ ncFormulaVerts F := synDeg_lt_ncFormulaVerts F
  rw [← hV']
  apply Finset.sum_subset (Finset.range_mono hlt)
  intro k hkV hk_not
  rw [Finset.mem_range] at hkV hk_not
  exact evalFormal_ncFormulaToHomogSlice_eq_zero_of_gt F k (by omega) hkV

/-- `F.evalFormal = 0` iff every homogeneous slice of degree `k ≤ F.synDeg` is formally zero. -/
theorem evalFormal_ncFormulaToHomogSlice_eq_zero_iff {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) :
    F.evalFormal = 0 ↔ ∀ k ≤ F.synDeg, (ncFormulaToHomogSlice F k).evalFormal = 0 := by
  constructor
  · intro hF k hk
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    change (ncFormulaToHomogSlice F k).evalFormal.coeff w = (0 : NCPoly R n).coeff w
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hw : w.length = k
    · have hkV : k < ncFormulaVerts F := lt_of_le_of_lt hk (synDeg_lt_ncFormulaVerts F)
      rw [coeff_ncFormulaToHomogSlice_eq F k hkV w hw, hF]
      simp
    · exact HomogNCABP.coeff_evalFormal_eq_zero_of_length_ne (ncFormulaToHomogSlice F k) w hw
  · intro hk
    rw [← evalFormal_ncFormulaToHomogSlice_sum F]
    apply Finset.sum_eq_zero
    intro k hkr
    exact hk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr))

/-- Compile an arbitrary `F : NCFormula R n` into a single homogeneous ABP over `n + 1` variables
of degree `F.synDeg` and width `(F.synDeg + 1) * ncFormulaVerts F ≤ 2 * (F.size + 1) * F.size`. -/
def ncFormulaToHomogNCABP {R : Type*} [Ring R] {n : Nat} (F : NCFormula R n) :
    HomogNCABP R (n + 1) F.synDeg ((F.synDeg + 1) * ncFormulaVerts F) :=
  HomogNCABP.directSum fun k : Fin (F.synDeg + 1) =>
    (ncFormulaToHomogSlice F k.val).rightPad (Nat.lt_succ_iff.mp k.isLt)

/-- Formal polynomial expansion of `ncFormulaToHomogNCABP F` across degree slices. -/
theorem evalFormal_ncFormulaToHomogNCABP {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) :
    (ncFormulaToHomogNCABP F).evalFormal =
      ∑ k : Fin (F.synDeg + 1),
        renameNCPoly Fin.castSucc (ncFormulaToHomogSlice F k.val).evalFormal *
          (ncX (Fin.last n)) ^ (F.synDeg - k.val) := by
  simp only [ncFormulaToHomogNCABP, HomogNCABP.evalFormal_directSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact HomogNCABP.evalFormal_rightPad (Nat.lt_succ_iff.mp k.isLt) _

private lemma count_last_map_castSucc {n : Nat} (w : List (Fin n)) :
    (w.map Fin.castSucc).count (Fin.last n) = 0 := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    simp [ih]

private lemma count_last_pow_last {n m : Nat} :
    ((FreeMonoid.of (Fin.last n)) ^ m).toList.count (Fin.last n) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, FreeMonoid.toList_mul, List.count_append, ih]
    simp

private lemma coeff_renameCastSucc_mul_lastPow {R : Type*} [CommRing R] {n : Nat}
    (p : NCPoly R n) (m m' : Nat) (w : NCMonomial n) :
    (renameNCPoly Fin.castSucc p * (ncX (Fin.last n)) ^ m).coeff
        (FreeMonoid.map Fin.castSucc w * (FreeMonoid.of (Fin.last n)) ^ m') =
      if m = m' then p.coeff w else 0 := by
  have hp_sum : p = ∑ u ∈ p.coeff.support, MonoidAlgebra.single u (p.coeff u) := by
    have := MonoidAlgebra.sum_coeff_single p
    simpa [Finsupp.sum] using this.symm
  conv_lhs => rw [hp_sum, map_sum, Finset.sum_mul]
  rw [coeff_finset_sum]
  have hterm : ∀ u : NCMonomial n,
      (renameNCPoly Fin.castSucc (MonoidAlgebra.single u (p.coeff u)) *
        (ncX (Fin.last n)) ^ m).coeff
          (FreeMonoid.map Fin.castSucc w * (FreeMonoid.of (Fin.last n)) ^ m') =
        if m = m' ∧ u = w then p.coeff u else 0 := by
    intro u
    rw [renameNCPoly_single, ncX_pow_eq_single, MonoidAlgebra.single_mul_single, mul_one,
      coeff_single_apply]
    have heq : FreeMonoid.map Fin.castSucc u * (FreeMonoid.of (Fin.last n)) ^ m =
        FreeMonoid.map Fin.castSucc w * (FreeMonoid.of (Fin.last n)) ^ m' ↔ m = m' ∧ u = w := by
      constructor
      · intro h
        have hcnt := congrArg (fun x : NCMonomial (n + 1) => x.toList.count (Fin.last n)) h
        simp only [FreeMonoid.toList_mul, List.count_append,
          show (FreeMonoid.map Fin.castSucc u).toList = u.toList.map Fin.castSucc from rfl,
          show (FreeMonoid.map Fin.castSucc w).toList = w.toList.map Fin.castSucc from rfl,
          count_last_map_castSucc, zero_add, count_last_pow_last] at hcnt
        subst hcnt
        refine ⟨rfl, ?_⟩
        exact FreeMonoid.toList.injective
          ((List.map_injective_iff.mpr (Fin.castSucc_injective n))
            (congrArg FreeMonoid.toList (mul_right_cancel h)))
      · rintro ⟨rfl, rfl⟩
        rfl
    by_cases h1 : FreeMonoid.map Fin.castSucc u * (FreeMonoid.of (Fin.last n)) ^ m =
        FreeMonoid.map Fin.castSucc w * (FreeMonoid.of (Fin.last n)) ^ m'
    · simp only [↓reduceIte, heq.mp h1, true_and]
    · simp only [h1, ↓reduceIte, mt heq.mpr h1]
  simp_rw [hterm]
  by_cases hmm : m = m'
  · simp only [hmm, ↓reduceIte, true_and]
    by_cases hw : w ∈ p.coeff.support
    · rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact (h hw).elim
    · rw [Finsupp.notMem_support_iff.mp hw]
      apply Finset.sum_eq_zero
      intro u hu
      have hne : u ≠ w := fun h => hw (h ▸ hu)
      simp [hne]
  · simp [hmm]

/-- A formula `F : NCFormula R n` is formally zero iff its compiled single homogeneous ABP
`ncFormulaToHomogNCABP F` is formally zero. -/
theorem evalFormal_ncFormulaToHomogNCABP_eq_zero_iff {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) :
    (ncFormulaToHomogNCABP F).evalFormal = 0 ↔ F.evalFormal = 0 := by
  rw [evalFormal_ncFormulaToHomogSlice_eq_zero_iff]
  constructor
  · intro hA k hk
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro w
    change (ncFormulaToHomogSlice F k).evalFormal.coeff w = (0 : NCPoly R n).coeff w
    simp only [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    let kf : Fin (F.synDeg + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    let M : NCMonomial (n + 1) :=
      FreeMonoid.map Fin.castSucc w * (FreeMonoid.of (Fin.last n)) ^ (F.synDeg - k)
    have hA_coeff : (ncFormulaToHomogNCABP F).evalFormal.coeff M = 0 := by
      rw [hA]
      rfl
    dsimp only [M] at hA_coeff
    rw [evalFormal_ncFormulaToHomogNCABP, coeff_finset_sum] at hA_coeff
    simp_rw [coeff_renameCastSucc_mul_lastPow] at hA_coeff
    have hsum_single :
        (∑ k' : Fin (F.synDeg + 1),
          if F.synDeg - k'.val = F.synDeg - k then
            (ncFormulaToHomogSlice F k'.val).evalFormal.coeff w
          else 0) = (ncFormulaToHomogSlice F k).evalFormal.coeff w := by
      rw [Finset.sum_eq_single kf]
      · simp [kf]
      · intro k' _ hk'
        have hne : F.synDeg - k'.val ≠ F.synDeg - k := by
          have hk'le : k'.val ≤ F.synDeg := Nat.lt_succ_iff.mp k'.isLt
          have hkle : kf.val ≤ F.synDeg := hk
          have hkf_val : kf.val = k := rfl
          intro heq
          apply hk'
          exact Fin.ext (by omega)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_single] at hA_coeff
    exact hA_coeff
  · intro hk
    rw [evalFormal_ncFormulaToHomogNCABP]
    apply Finset.sum_eq_zero
    intro k _
    rw [hk k.val (Nat.lt_succ_iff.mp k.isLt), map_zero, zero_mul]

/-- Point evaluation of `ncFormulaToHomogNCABP F` with homogenizing coordinate set to `1`
agrees with `F.evalPoint x`. -/
theorem evalPoint_ncFormulaToHomogNCABP {R : Type*} [CommRing R] {n : Nat}
    (F : NCFormula R n) (x : Fin n → R) :
    (ncFormulaToHomogNCABP F).evalPoint (Fin.snoc x 1) = F.evalPoint x := by
  rw [← HomogNCABP.evalNCPolyAlg_evalFormal, evalFormal_ncFormulaToHomogNCABP, map_sum]
  have hterm : ∀ k : Fin (F.synDeg + 1),
      evalNCPolyAlg (Fin.snoc x 1)
        (renameNCPoly Fin.castSucc (ncFormulaToHomogSlice F k.val).evalFormal *
          (ncX (Fin.last n)) ^ (F.synDeg - k.val)) =
        evalNCPolyAlg x (ncFormulaToHomogSlice F k.val).evalFormal := by
    intro k
    rw [map_mul, map_pow, evalNCPolyAlg_ncX, evalNCPolyAlg_renameNCPoly]
    have hsnoc_cast : (fun i : Fin n => Fin.snoc (α := fun _ => R) x 1 (Fin.castSucc i)) = x := by
      ext i; exact Fin.snoc_castSucc (α := fun _ => R) (1 : R) x i
    rw [hsnoc_cast, Fin.snoc_last, one_pow, mul_one]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k =>
    evalNCPolyAlg x (ncFormulaToHomogSlice F k).evalFormal), ← map_sum,
    evalFormal_ncFormulaToHomogSlice_sum, NCFormula.evalNCPolyAlg_evalFormal]

/-- Polynomial width bound for `ncFormulaToHomogNCABP F`. -/
theorem ncFormulaToHomogNCABP_width_le {R : Type*} {n : Nat} (F : NCFormula R n) :
    (F.synDeg + 1) * ncFormulaVerts F ≤ 2 * (F.size + 1) * F.size := by
  have h1 : F.synDeg + 1 ≤ F.size + 1 := Nat.succ_le_succ F.synDeg_le_size
  have h2 : ncFormulaVerts F ≤ 2 * F.size := ncFormulaVerts_le_two_mul_size F
  calc
    (F.synDeg + 1) * ncFormulaVerts F ≤ (F.size + 1) * (2 * F.size) :=
      Nat.mul_le_mul h1 h2
    _ = 2 * (F.size + 1) * F.size := by ring

end PNP.NonCommutativeFormulaAndABP
